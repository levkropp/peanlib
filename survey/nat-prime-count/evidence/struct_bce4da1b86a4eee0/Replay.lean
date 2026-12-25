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
s 24
= 23 25
imp 26 8
all 27
imp 28 8
s 4
+ 30 2
v n3
* 22 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n4
* 2 34
+ 40 4
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 1
+ 49 2
= 50 12
imp 51 8
all 52
imp 53 8
* 4 2
= 55 32
imp 56 8
all 57
imp 58 8
= 2 1
imp 60 8
= 2 12
imp 61 62
imp 59 63
all 64
imp 65 8
imp 54 66
imp 67 8
s 30
+ 69 2
s 22
* 71 32
s 72
= 70 73
imp 74 8
all 75
imp 76 8
* 2 73
+ 78 30
= 39 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 77 84
imp 85 8
imp 68 86
imp 68 8
= 31 73
imp 89 8
all 90
imp 91 8
+ 78 4
= 39 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 92 98
imp 99 8
imp 88 100
imp 101 8
imp 87 102
imp 103 8
imp 48 104
imp 29 105
all 106
all 107
s 32
+ 109 2
s 39
s 111
* 112 4
s 113
= 110 114
imp 115 8
all 116
imp 117 8
* 2 114
+ 119 32
= 12 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 108 128
imp 129 8
imp 130 8
imp 21 131
imp 132 8
imp 133 8
all 134
imp 135 8
imp 136 8
all 137
imp 138 8
= 2 0
imp 139 140
all 141
+ 4 2
= 143 1
imp 144 8
all 145
imp 146 8
imp 142 147
imp 147 142
imp 149 8
imp 148 150
imp 151 8
all 152"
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
imp 173 108
all 216
all 217
= 7 17
imp 219 89
all 220
imp 221 89
imp 200 222
all 223
all 224
imp 186 89
imp 226 204
all 227
all 228
+ 51 1
* 51 5
s 231
= 230 232
imp 233 89
all 234
imp 235 89
* 1 232
+ 237 0
= 17 238
imp 239 89
all 240
imp 241 89
imp 242 89
imp 236 243
imp 244 89
= 169 0
imp 246 89
all 247
imp 248 89
* 168 112
s 250
= 7 251
imp 252 89
all 253
imp 254 89
* 1 251
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
s 51
+ 265 1
= 266 17
imp 267 89
all 268
imp 269 89
= 59 112
imp 271 89
all 272
imp 273 89
= 1 51
imp 275 89
= 1 17
imp 276 277
imp 274 278
all 279
imp 280 89
imp 270 281
imp 282 89
s 6
+ 284 1
s 168
* 286 112
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 6
= 127 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 283 301
imp 283 89
= 7 288
imp 304 89
all 305
imp 306 89
+ 293 5
= 127 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 307 313
imp 314 89
imp 303 315
imp 316 89
imp 302 317
imp 318 89
imp 264 319
imp 249 320
all 321
all 322
imp 245 89
imp 323 324
imp 325 89
imp 326 89
imp 245 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
= 230 6
imp 336 89
all 337
imp 338 89
all 339
= 230 17
imp 341 89
all 342
imp 343 89
= 230 5
imp 345 89
all 346
imp 347 89
= 230 69
imp 349 89
all 350
imp 351 89
imp 348 352
imp 344 353
all 354
all 355
* 112 1
= 357 17
imp 358 89
all 359
imp 360 89
= 357 69
imp 362 89
all 363
imp 364 89
imp 361 365
all 366
all 367
all 368
= 25 69
imp 370 89
all 371
imp 372 89
imp 348 373
all 374
all 375
= 8 112
imp 377 89
all 378
imp 379 89
= 59 17
imp 381 89
all 382
imp 383 89
imp 380 384
imp 348 385
all 386
imp 121 89
imp 387 388
imp 389 89
imp 390 89
imp 348 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
s 112
= 7 399
imp 400 89
all 401
imp 402 89
* 399 1
+ 404 5
= 405 17
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 412 89
all 413
imp 414 89
all 415
all 416
* 251 1
+ 418 5
= 419 127
imp 420 89
all 421
imp 422 89
imp 423 89
imp 255 424
imp 425 89
imp 426 264
all 427
all 428
all 429
all 430
imp 264 89
all 432
imp 433 89
all 434
all 435
all 436
imp 348 197
all 438
* 5 5
* 5 440
s 441
= 58 442
imp 443 89
all 444
imp 445 89
imp 348 446
all 447
* 112 17
* 449 59
* 148 70
= 450 451
all 452
all 453
all 454
all 455
= 230 127
imp 457 89
all 458
imp 459 89
= 8 127
imp 461 89
all 462
imp 463 89
v n5
= 59 465
imp 466 89
all 467
imp 468 89
imp 464 469
imp 348 470
all 471
= 25 112
imp 473 89
all 474
imp 475 89
* 168 465
s 477
* 478 5
* 399 465
s 480
* 481 1
s 482
= 479 483
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 222 490
imp 476 491
imp 472 492
imp 460 493
all 494
all 495
all 496
all 497
s 70
* 5 499
+ 500 1
* 17 501
s 502
s 69
* 504 499
= 503 505
all 506
all 507
all 508
imp 204 274
imp 348 510
all 511
= 7 112
imp 513 89
all 514
imp 515 89
* 6 127
s 517
* 518 1
* 399 127
s 520
* 521 17
s 522
= 519 523
imp 524 89
all 525
imp 526 89
imp 516 527
all 528
imp 529 89
all 530
imp 531 89
imp 512 532
imp 344 533
all 534
all 535
s 404
+ 449 5
* 537 538
+ 17 539
* 1 538
+ 541 17
* 542 399
+ 543 5
= 540 544
all 545
all 546
all 547
all 548
= 169 521
imp 550 89
all 551
imp 552 89
* 1 521
+ 554 17
= 465 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
* 521 1
= 563 5
imp 564 89
all 565
imp 566 89
+ 465 5
= 568 555
imp 569 89
all 570
imp 571 89
imp 572 89
imp 553 573
imp 574 89
imp 567 575
imp 562 576
all 577
all 578
all 579
all 580
all 581
= 230 112
imp 583 89
all 584
imp 585 89
= 59 127
imp 587 89
all 588
imp 589 89
imp 380 590
imp 348 591
all 592
= 5 555
imp 594 89
all 595
imp 596 89
imp 597 89
imp 553 598
imp 599 89
= 169 465
imp 601 89
all 602
imp 603 89
v n6
* 168 605
s 606
= 7 607
imp 608 89
all 609
imp 610 89
v n7
* 1 607
+ 613 5
= 612 614
imp 615 89
all 616
imp 617 89
imp 618 89
imp 611 619
imp 620 89
= 112 614
imp 622 89
all 623
imp 624 89
imp 625 89
imp 611 626
imp 627 89
imp 621 628
imp 604 629
all 630
all 631
imp 632 89
imp 600 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 380 638
imp 593 639
imp 586 640
all 641
all 642
all 643
all 644
imp 264 464
all 646
all 647
all 648
all 649
s 127
+ 651 1
s 465
= 652 653
imp 654 89
all 655
imp 656 89
* 651 5
+ 658 112
= 659 465
* 651 1
+ 661 17
= 662 465
imp 663 204
imp 660 664
imp 657 665
all 666
all 667
all 668
all 669
all 670
all 671
= 169 399
imp 673 89
all 674
imp 675 89
+ 404 17
= 677 127
imp 678 89
all 679
imp 680 89
imp 681 89
imp 676 682
imp 683 89
= 405 127
imp 685 89
all 686
imp 687 89
imp 688 89
imp 403 689
imp 690 89
imp 691 104
imp 684 692
all 693
all 694
all 695
all 696
imp 264 426
all 698
all 699
all 700
all 701
= 7 521
imp 703 89
all 704
imp 705 89
+ 554 5
= 465 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 706 712
imp 713 89
imp 714 104
imp 562 715
all 716
all 717
all 718
all 719
all 720
= 128 5
imp 722 89
all 723
imp 724 89
* 168 127
s 726
= 7 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 5
= 112 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
imp 621 740
imp 604 741
all 742
all 743
imp 744 89
all 745
imp 746 89
imp 725 747
imp 387 748
imp 348 749
all 750
all 751
all 752
all 753
+ 399 1
s 658
= 755 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 112
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
= 169 605
imp 770 89
all 771
imp 772 89
* 168 612
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n8
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 264
imp 773 790
all 791
all 792
imp 793 89
imp 769 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
all 802
all 803
all 804
all 805
* 168 780
s 807
= 7 808
imp 809 89
all 810
imp 811 89
v n9
* 1 808
+ 814 5
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 812 820
imp 821 89
imp 822 621
imp 604 823
all 824
all 825
= 169 112
imp 827 89
all 828
imp 829 89
= 465 733
imp 831 89
all 832
imp 833 89
imp 834 89
imp 731 835
imp 836 89
imp 837 621
imp 830 838
imp 826 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
imp 773 320
all 848
all 849
imp 769 89
imp 850 851
imp 852 89
imp 853 89
imp 245 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 605
= 169 863
imp 864 89
all 865
imp 866 89
imp 867 320
all 868
all 869
s 651
* 871 5
s 872
= 755 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 112
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
imp 886 89
imp 870 887
imp 888 89
imp 889 89
imp 245 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 303 898
imp 862 899
all 900
all 901
s 399
+ 903 1
= 904 873
imp 905 89
all 906
imp 907 89
+ 878 399
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 916 89
imp 870 917
imp 918 89
imp 919 89
imp 245 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 283 928
imp 862 929
all 930
all 931
imp 862 89
all 933
imp 934 89
all 935
= 755 232
imp 937 89
all 938
imp 939 89
+ 237 112
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 89
imp 323 949
imp 950 89
imp 951 89
imp 245 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 191
all 961
= 169 612
imp 963 89
all 964
imp 965 89
imp 966 320
all 967
all 968
* 653 5
s 970
= 755 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 112
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 969 985
imp 986 89
imp 987 89
imp 245 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
= 266 112
imp 997 89
all 998
imp 999 89
= 1 112
imp 276 1001
imp 590 1002
all 1003
imp 1004 89
imp 1000 1005
imp 1006 89
imp 1007 194
imp 1007 89
imp 1009 104
imp 1010 89
imp 1008 1011
imp 1012 89
imp 1013 89
imp 996 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 898 1019
all 1020
all 1021
= 652 971
imp 1023 89
all 1024
imp 1025 89
+ 976 127
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 1034 89
imp 969 1035
imp 1036 89
imp 1037 89
imp 245 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 996 104
imp 1046 1047
all 1048
all 1049
all 1050
s 612
= 169 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 320
all 1057
all 1058
s 653
* 1060 5
s 1061
= 755 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 112
= 17 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
imp 1075 89
imp 1059 1076
imp 1077 89
imp 1078 89
imp 245 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 1 6
imp 1007 1088
= 1 5
imp 1009 1090
imp 1091 89
imp 1089 1092
imp 1093 89
imp 1087 1094
imp 1046 1095
all 1096
all 1097
all 1098
imp 1087 108
imp 1046 1100
all 1101
all 1102
all 1103
= 169 780
imp 1105 89
all 1106
imp 1107 89
imp 1108 320
all 1109
all 1110
* 863 5
s 1112
= 652 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 127
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 89
imp 1111 1127
imp 1128 89
imp 1129 89
imp 245 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
+ 780 612
= 169 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 320
all 1144
all 1145
+ 605 465
s 1147
* 1148 5
s 1149
= 755 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 112
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1146 1164
imp 1165 89
imp 1166 89
imp 245 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 108
imp 1138 1176
all 1177
all 1178
all 1179
all 1180
imp 996 108
imp 1138 1182
all 1183
all 1184
imp 108 1185
all 1186
all 1187
* 0 0
+ 1189 1
= 1190 0
imp 1191 89
all 1192
imp 1193 89
* 51 51
= 230 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
s 440
+ 1203 1
* 6 6
= 1204 1205
imp 1206 89
all 1207
imp 1208 89
all 1209
+ 440 1
= 1211 440
imp 1212 89
all 1213
imp 1214 89
imp 1209 89
imp 1215 1216
imp 1217 89
all 1218
= 1211 17
imp 1220 89
all 1221
imp 1222 89
= 169 1205
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1223 1228
imp 1229 89
= 1211 399
imp 1231 89
all 1232
imp 1233 89
= 904 1205
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1234 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1230 1244
all 1245
all 1246
imp 1230 89
all 1248
imp 1249 89
all 1250
= 70 5
imp 1252 89
all 1253
imp 1254 89
= 5 51
imp 1256 89
= 266 5
imp 1258 89
all 1259
imp 1260 89
imp 276 1090
imp 384 1262
all 1263
imp 1264 89
imp 1261 1265
imp 1266 89
imp 1267 89
imp 187 1268
imp 1257 1269
imp 1255 1270
all 1271
all 1272
imp 186 1268
imp 270 1274
imp 1255 1275
all 1276
all 1277
= 652 112
imp 1279 89
all 1280
imp 1281 89
s 146
+ 1283 1
= 1284 148
imp 1285 89
all 1286
imp 1287 89
imp 108 1288
imp 344 1289
imp 1282 1290
all 1291
all 1292
all 1293
all 1294
= 7 440
imp 1296 89
all 1297
imp 1298 89
imp 1261 1299
all 1300
imp 1230 222
imp 270 1302
all 1303
all 1304
all 1302
imp 1261 1306
all 1307
imp 1090 89
imp 1309 89
imp 276 1310
imp 1311 89
imp 1312 89
imp 384 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1268 1318
imp 1261 1319
all 1320
= 48 5
imp 1322 89
all 1323
imp 1324 89
imp 1325 191
all 1326
= 5 0
imp 1328 89
imp 192 1329
imp 1255 1330
all 1331
all 1332
imp 192 108
imp 1255 1334
all 1335
all 1336
imp 222 89
imp 1261 1338
imp 1339 89
imp 1340 89
imp 384 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1268 1346
imp 1261 1347
all 1348
* 17 17
+ 1350 1
= 1351 112
imp 1352 89
all 1353
imp 1354 89
= 1211 112
imp 1356 89
all 1357
imp 1358 89
= 755 1205
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1359 1364
imp 1365 89
imp 1366 108
imp 1355 1367
all 1368
all 1369
all 1370
all 1367
imp 384 89
imp 1372 1373
imp 1261 1374
all 1375
imp 1376 89
imp 1261 1377
imp 1378 89
imp 1267 1379
imp 1379 1267
imp 1381 89
imp 1380 1382
imp 1383 89
all 1384
imp 274 89
imp 204 1386
imp 1261 1387
all 1388
imp 1389 283
imp 1227 1390
imp 270 1391
all 1392
all 1393
= 266 265
imp 1395 89
all 1396
imp 1397 89
= 59 265
imp 1399 89
all 1400
imp 1401 89
= 1 265
imp 276 1403
imp 1402 1404
all 1405
imp 1406 89
imp 1398 1407
imp 1408 89
imp 862 191
all 1410
= 8 265
imp 1412 89
all 1413
imp 1414 89
imp 1411 1415
imp 1415 1411
imp 1417 89
imp 1416 1418
imp 1419 89
all 1420
= 8 51
imp 1422 89
all 1423
imp 1424 89
imp 898 191
all 1426
imp 1425 1427
imp 1427 1425
hyp
= 7 265
imp 1431 89
all 1432
imp 1433 89
spec 217 1 1430
spec 216 51 1435
imp 1427 1434
imp 1434 1427
imp 1438 89
imp 1437 1439
spec 1420 193 1430
mp 1437 1430 1430
intro 1442
intro 1443
mp 1440 1441 1444
intro 1445
dne 1446
mp 1427 1447 1430
mp 1434 1436 1448
intro 1449
mp 1429 1430 1450
mp 1438 1430 1430
intro 1452
intro 1453
mp 1440 1441 1454
intro 1455
dne 1456
spec 175 1 1430
spec 174 51 1458
mp 1425 1459 1430
mp 1434 1457 1460
intro 1461
mp 1428 1451 1462
intro 1463
gen 1464
intro 1465
s 265
+ 1467 1
= 1468 5
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1473 1415
spec 228 265 1430
spec 1474 1 1475
spec 935 1 1430
= 230 0
imp 1478 89
all 1479
imp 1480 89
spec 181 0 1430
= 169 1467
imp 1483 89
all 1484
imp 1485 89
imp 1486 320
all 1487
all 1488
s 1467
* 1490 5
s 1491
= 266 1492
imp 1493 89
all 1494
imp 1495 89
* 1 1492
+ 1497 51
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1496 1503
imp 1504 89
imp 1505 89
imp 1489 1506
imp 1507 89
imp 1508 89
imp 245 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 996 348
imp 1517 1518
= 652 1492
imp 1520 89
all 1521
imp 1522 89
+ 1497 127
= 17 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1523 1529
imp 1530 89
imp 1531 89
imp 1489 1532
imp 1533 89
imp 1534 89
imp 245 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 755 1113
imp 1544 89
all 1545
imp 1546 89
+ 1118 112
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 1111 1556
imp 1557 89
imp 1558 89
imp 245 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 108
imp 1543 1568
all 1569
= 1468 17
imp 1571 89
all 1572
imp 1573 89
imp 1543 1182
all 1575
all 1576
imp 1472 1577
spec 1187 1467 1430
spec 1578 5 1579
mp 1574 1580 1430
spec 1570 51 1581
spec 1519 1 1582
= 169 265
imp 1584 89
all 1585
imp 1586 89
imp 1587 320
all 1588
all 1589
* 1467 5
s 1591
= 230 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 0
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1590 1606
imp 1607 89
imp 1608 89
imp 245 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
= 755 1592
imp 1618 89
all 1619
imp 1620 89
+ 1597 112
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1590 1630
imp 1631 89
imp 1632 89
imp 245 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
= 904 1492
imp 1642 89
all 1643
imp 1644 89
+ 1497 399
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 89
imp 1489 1654
imp 1655 89
imp 1656 89
imp 245 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1409 1665
imp 1641 1666
spec 931 265 1430
spec 1667 0 1668
= 266 51
imp 1670 89
all 1671
imp 1672 89
= 59 51
imp 1674 89
all 1675
imp 1676 89
imp 276 275
imp 1677 1678
all 1679
imp 1680 89
imp 1673 1681
imp 1682 89
imp 1683 89
= 169 51
imp 1685 89
all 1686
imp 1687 89
imp 1688 320
all 1689
all 1690
* 265 5
s 1692
= 230 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 0
= 17 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
imp 1706 89
imp 1691 1707
imp 1708 89
imp 1709 89
imp 245 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
= 755 1693
imp 1719 89
all 1720
imp 1721 89
+ 1698 112
= 17 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
imp 1730 89
imp 1691 1731
imp 1732 89
imp 1733 89
imp 245 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1684 1641
imp 1742 1743
spec 901 51 1430
spec 1744 0 1745
= 266 0
imp 1747 89
all 1748
imp 1749 89
= 59 0
imp 1751 89
all 1752
imp 1753 89
imp 276 191
imp 1754 1755
all 1756
imp 1757 89
imp 1750 1758
imp 1759 89
imp 1760 89
imp 1761 1742
imp 960 1762
spec 901 0 1430
spec 1763 0 1764
mp 335 1765 1430
spec 181 51 1430
= 2 51
imp 1768 89
all 1769
imp 1770 89
imp 97 1261
imp 1750 1772
imp 108 1261
imp 270 1774
all 1775
spec 125 265 1430
spec 1776 0 1777
spec 1773 51 1778
mp 1750 1430 1430
intro 1780
intro 1781
mp 1759 1430 1782
intro 1783
dne 1784
mp 1750 1779 1785
spec 97 51 1430
mp 1771 1786 1787
mp 1673 1767 1788
intro 1789
mp 1761 1766 1790
mp 1718 1746 1791
mp 1673 1430 1430
intro 1793
intro 1794
mp 1682 1430 1795
intro 1796
dne 1797
mp 1673 1767 1798
intro 1799
mp 1684 1792 1800
mp 1617 1669 1801
mp 1409 1802 1430
mp 1517 1583 1803
mp 862 1804 1430
subst 348 1 0 1430 1805
mp 1481 1482 1806
intro 1807
imp 996 191
spec 1809 1 1430
mp 862 1810 1430
mp 191 1808 1811
mp 89 1430 1812
intro 1813
gen 1814
mp 934 1477 1815
intro 1816
dne 1817
intro 1818
mp 1473 1476 1819
intro 1820
mp 1416 1430 1821
= 8 0
imp 1823 89
all 1824
imp 1825 89
spec 214 1 1430
spec 213 0 1827
imp 1641 108
imp 1046 1829
imp 1138 1829
all 1831
= 25 265
imp 1833 89
all 1834
imp 1835 89
= 169 813
imp 1837 89
all 1838
imp 1839 89
imp 1840 320
all 1841
all 1842
* 1052 5
s 1844
= 652 1845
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
imp 1843 1859
imp 1860 89
imp 1861 89
imp 245 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 1182
all 1871
all 1872
imp 121 1873
spec 1187 5 1430
spec 1874 265 1875
mp 1836 1876 1430
spec 1832 1 1877
spec 1830 0 1878
mp 862 1879 1430
mp 1617 1880 1801
mp 1826 1828 1881
spec 97 1 1430
mp 97 1882 1883
intro 1884
gen 1885
intro 1886
mp 1417 1822 1887
intro 1888
gen 1889
mp 1421 1466 1890
intro 1891
imp 1402 89
imp 1425 1893
imp 1261 1894
all 1895
* 265 265
= 1468 1897
imp 1898 89
all 1899
imp 1900 89
= 1468 1205
imp 1902 89
all 1903
imp 1904 89
imp 204 1893
imp 1261 1906
all 1907
imp 1908 1409
imp 1905 1909
imp 1398 1910
spec 1393 265 1430
spec 1911 51 1912
+ 265 0
= 1914 265
spec 1396 0 1430
= 1914 1
+ 51 51
= 1 1918
= 1918 1
+ 51 0
s 1921
= 1922 193
add0 51
law 1924
refl 1922
law 1926
subst 1923 1921 51 1925 1927
addS 51 0
law 1929
subst 1920 1922 265 1928 1930
refl 1918
law 1932
subst 1919 1918 265 1931 1933
refl 265
law 1935
subst 1403 265 1918 1934 1936
+ 1918 0
add0 1918
law 1939
+ 1 0
= 1914 1941
refl 1914
law 1943
subst 1942 265 1918 1934 1944
subst 1917 1938 1918 1940 1945
subst 1917 1918 265 1937 1946
mp 1915 1916 1947
intro 1948
mp 1398 1913 1949
+ 1467 51
= 1951 1897
spec 1899 51 1430
= 1951 1
+ 51 1918
+ 51 1955
= 1 1897
= 1897 1
* 1918 1918
= 1959 1
+ 1918 1918
+ 1918 1
+ 51 230
= 1962 1963
+ 51 5
+ 1965 1
+ 51 8
= 1966 1967
all 1968
spec 23 51 1430
spec 1969 51 1970
spec 1964 1918 1971
* 51 1918
+ 1973 1973
= 1974 1
+ 1918 1973
= 1976 1962
= 1973 1
+ 1195 1195
= 1979 1
+ 51 1195
= 1981 230
spec 56 51 1430
refl 1981
law 1984
subst 1982 1195 51 1983 1985
+ 1 1195
= 1979 1987
refl 1979
law 1989
subst 1988 1195 51 1983 1990
subst 1980 1981 1918 1986 1991
* 51 230
+ 1195 55
= 1993 1994
* 51 8
+ 231 55
= 1996 1997
all 1998
spec 74 51 1430
spec 1999 51 2000
spec 1995 51 2001
subst 1978 1979 1918 1992 2002
refl 1976
law 2004
subst 1977 1973 1918 2003 2005
+ 1 1973
= 1974 2007
refl 1974
law 2009
subst 2008 1973 1918 2003 2010
subst 1975 1976 1961 2006 2011
* 1918 1
+ 55 55
= 2013 2014
* 1965 1
+ 55 59
= 2016 2017
all 2018
spec 80 51 1430
spec 2019 51 2020
spec 2015 1918 2021
subst 1960 1974 1961 2012 2022
subst 1960 1961 1956 1972 2023
* 1918 265
= 2025 2013
refl 2025
law 2027
subst 2026 265 1918 1934 2028
* 1 265
= 1897 2030
refl 1897
law 2032
subst 2031 265 1918 1934 2033
subst 1958 2025 1959 2029 2034
subst 1958 1959 1956 2024 2035
subst 1957 1897 1956 2036 2033
+ 1955 51
= 2038 1
+ 1918 51
+ 51 2040
= 2041 230
spec 1964 51 1971
refl 2041
law 2044
subst 2042 2040 1955 2043 2045
+ 1955 1
+ 51 1962
= 2047 2048
spec 1969 1918 1970
spec 2049 51 2050
subst 2039 2041 1956 2046 2051
+ 1 51
= 1951 2053
= 1467 1
s 1918
= 1 2040
= 2040 1
s 1938
= 2059 193
refl 2059
law 2061
subst 2060 1938 1918 1940 2062
addS 1918 0
law 2064
subst 2058 2059 2056 2063 2065
refl 2040
law 2067
subst 2057 2040 2056 2066 2068
= 1467 193
refl 1467
law 2071
subst 2070 265 1918 1934 2072
subst 2055 2056 2040 2069 2073
subst 2055 2040 1955 2043 2074
refl 1951
law 2076
subst 2054 1467 1955 2075 2077
subst 1954 2038 1956 2052 2078
subst 1954 1956 1897 2037 2079
mp 1952 1953 2080
intro 2081
mp 1901 1950 2082
spec 1776 1 1777
spec 1775 51 2084
mp 1261 2085 1430
mp 1425 2086 1430
mp 1673 1767 2087
intro 2088
intro 2089
intro 2090
gen 2091
mp 1896 2083 2092
mp 1409 1892 2093
intro 2094
= 1211 127
imp 2096 89
all 2097
imp 2098 89
= 652 1205
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2099 2104
imp 2105 89
imp 2106 108
all 2107
imp 2108 1386
imp 1261 2109
all 2110
imp 2111 89
imp 270 2112
imp 2113 89
imp 283 2114
imp 2114 283
imp 2116 89
imp 2115 2117
spec 1384 5 1430
mp 2116 1430 1430
intro 2120
intro 2121
mp 2118 2119 2122
intro 2123
dne 2124
mp 270 1430 1430
imp 590 89
imp 380 2127
imp 1261 2128
spec 2129 1 1430
mp 1261 2130 1430
= 755 5
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2136 380
spec 228 5 1430
spec 2137 1 2138
imp 2106 89
all 2140
spec 1250 17 1430
= 652 127
imp 2143 89
all 2144
imp 2145 89
spec 181 112 1430
* 399 399
+ 2148 1
= 2149 127
imp 2150 89
all 2151
imp 2152 89
= 652 2148
imp 2154 89
all 2155
imp 2156 89
+ 653 1
* 651 651
= 2158 2159
imp 2160 89
all 2161
imp 2162 89
+ 2159 1
= 2164 5
imp 2165 89
all 2166
imp 2167 89
= 2158 5
imp 2169 89
all 2170
imp 2171 89
imp 2168 2172
imp 2163 2173
+ 863 1
= 2175 17
imp 2176 89
all 2177
imp 2178 89
= 2175 5
imp 2180 89
all 2181
imp 2182 89
imp 108 2183
imp 2179 2184
all 2185
* 168 168
spec 125 399 1430
spec 2186 2187 2188
spec 2174 112 2189
mp 2157 2190 1430
= 2149 440
imp 2192 89
all 2193
imp 2194 89
= 2164 1350
imp 2196 89
all 2197
imp 2198 89
= 1351 5
imp 2200 89
all 2201
imp 2202 89
imp 2203 2168
imp 2199 2204
* 653 653
+ 2206 1
= 2207 17
imp 2208 89
all 2209
imp 2210 89
= 2207 5
imp 2212 89
all 2213
imp 2214 89
imp 108 2215
imp 2211 2216
all 2217
* 1 1
spec 125 2187 1430
spec 2218 2219 2220
spec 2205 112 2221
= 652 17
imp 2223 89
all 2224
imp 2225 89
= 652 5
imp 2227 89
all 2228
imp 2229 89
= 2164 69
imp 2231 89
all 2232
imp 2233 89
imp 2230 2234
imp 2226 2235
= 2158 112
imp 2237 89
all 2238
imp 2239 89
* 653 17
+ 2241 1
= 2242 148
imp 2243 89
all 2244
imp 2245 89
imp 108 2246
imp 2240 2247
all 2248
= 2175 112
imp 2250 89
all 2251
imp 2252 89
* 863 17
+ 2254 1
= 2255 148
imp 2256 89
all 2257
imp 2258 89
imp 108 2259
imp 2253 2260
all 2261
all 2262
spec 157 168 1430
spec 2263 1 2264
spec 2249 168 2265
spec 2236 1 2266
= 755 17
imp 2268 89
all 2269
imp 2270 89
imp 121 2230
imp 1282 2272
= 2158 17
imp 2274 89
all 2275
imp 2276 89
imp 108 2172
imp 2277 2278
all 2279
spec 125 168 1430
spec 2280 5 2281
spec 2273 1 2282
mp 2271 2283 1430
= 1211 465
imp 2285 89
all 2286
imp 2287 89
= 2158 1205
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2288 2293
imp 2294 89
imp 2295 121
spec 2296 1 1430
mp 2106 2297 1430
mp 108 2284 2298
mp 2135 2267 2299
mp 2135 2300 2299
mp 2195 2222 2301
mp 2099 1430 1430
intro 2303
intro 2304
mp 2105 1430 2305
intro 2306
dne 2307
mp 2099 2302 2308
mp 2153 2191 2309
mp 2146 2147 2310
mp 89 1430 2311
intro 2312
gen 2313
mp 2141 2142 2314
intro 2315
dne 2316
intro 2317
mp 226 2139 2318
mp 204 2131 2319
mp 274 2320 1430
intro 2321
intro 2322
intro 2323
gen 2324
mp 2111 2126 2325
intro 2326
mp 2114 2125 2327
intro 2328
intro 2329
intro 2330
gen 2331
gen 2332
mp 1394 2095 2333
intro 2334
mp 1261 1430 1430
intro 2336
intro 2337
mp 1266 1430 2338
intro 2339
dne 2340
mp 1261 1430 2341
imp 1366 89
all 2343
spec 1250 5 1430
= 70 112
imp 2346 89
all 2347
imp 2348 89
= 357 5
imp 2350 89
all 2351
imp 2352 89
imp 2135 1268
imp 1000 2354
imp 2353 2355
spec 1277 5 1430
spec 2356 17 2357
mp 2349 2358 1430
mp 270 2359 1430
= 755 168
imp 2361 89
all 2362
imp 2363 89
imp 186 2135
imp 2364 2365
imp 108 2230
imp 2226 2367
all 2368
spec 125 6 1430
spec 2369 193 2370
spec 2366 17 2371
= 755 6
imp 2373 89
all 2374
imp 2375 89
imp 121 2376
spec 175 5 1430
spec 2377 1 2378
imp 2106 121
spec 2380 1 1430
mp 1366 2381 1430
mp 108 2379 2382
mp 173 2372 2383
= 7 127
imp 2385 89
all 2386
imp 2387 89
imp 2106 2388
spec 1307 17 1430
mp 1000 1430 1430
intro 2391
intro 2392
mp 1006 1430 2393
intro 2394
dne 2395
mp 1000 2390 2396
spec 2389 1 2397
mp 1366 2398 1430
mp 516 2384 2399
mp 830 2360 2400
mp 1007 2401 1430
mp 89 1430 2402
intro 2403
gen 2404
mp 2344 2345 2405
intro 2406
dne 2407
intro 2408
intro 2409
intro 2410
gen 2411
mp 1376 2342 2412
intro 2413
intro 2414
mp 1380 1430 2415
spec 1348 1 1430
mp 1261 2417 1430
mp 1268 2418 1430
imp 2295 108
all 2420
imp 2421 2127
imp 1261 2422
spec 2423 1 1430
= 51 1
imp 2425 89
imp 2426 1261
imp 348 2427
spec 210 51 1430
spec 2428 1 2429
= 0 1
imp 2431 89
imp 2432 348
imp 97 2433
spec 210 0 1430
spec 2434 1 2435
mp 97 2436 1883
= 17 0
imp 2438 89
spec 1332 1 1430
spec 1331 17 2440
= 64 17
spec 272 5 1430
* 5 17
= 2444 1
= 1 69
* 1 17
= 70 2447
spec 66 5 1430
spec 2448 1 2449
refl 59
law 2451
subst 2446 59 64 2450 2452
subst 2445 59 17 1430 2453
mp 2442 2443 2454
intro 2455
mp 274 2441 2456
= 0 17
imp 348 2432
spec 189 0 1430
spec 2459 17 2460
= 230 265
imp 2462 89
all 2463
imp 2464 89
imp 1261 348
imp 2465 2466
imp 108 348
imp 344 2468
all 2469
spec 125 51 1430
spec 2470 265 2471
spec 2467 17 2472
spec 102 51 1430
mp 2465 2473 2474
mp 1000 2475 1430
mp 586 2461 2476
refl 17
law 2478
subst 1001 17 0 1430 2479
mp 2458 2477 2480
intro 2481
mp 2439 2457 2482
refl 0
law 2484
subst 191 0 1 1430 2485
mp 191 2483 2486
intro 2487
mp 2432 2437 2488
mp 348 2430 2489
= 5 17
= 17 1
imp 2492 89
imp 2135 2493
spec 189 5 1430
spec 2494 17 2495
mp 830 2496 1430
= 70 17
refl 1
law 2499
subst 1090 1 51 1430 2500
spec 53 5 1430
subst 2498 51 1 2501 2502
subst 2446 59 5 2503 2452
subst 2492 59 17 1430 2504
mp 2491 2497 2505
intro 2506
refl 51
law 2508
subst 275 51 1 1430 2509
mp 275 2507 2510
intro 2511
mp 2426 2490 2512
mp 1261 2424 2513
= 1351 127
imp 2515 89
all 2516
imp 2517 89
* 112 112
+ 2519 1
= 2520 465
imp 2521 89
all 2522
imp 2523 89
imp 2524 2296
= 1351 605
imp 2526 89
all 2527
imp 2528 89
= 1211 605
imp 2530 89
all 2531
imp 2532 89
= 2175 1205
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2533 2538
imp 2539 89
imp 2540 108
imp 2529 2541
all 2542
spec 1370 112 1430
spec 2543 5 2544
spec 2525 1 2545
+ 449 1
= 2547 127
imp 2548 89
all 2549
imp 2550 89
= 1351 449
imp 2552 89
all 2553
imp 2554 89
* 127 112
= 2520 2556
imp 2557 89
all 2558
imp 2559 89
+ 2556 1
= 2561 5
imp 2562 89
all 2563
imp 2564 89
= 2520 5
imp 2566 89
all 2567
imp 2568 89
imp 2565 2569
imp 2560 2570
* 127 127
+ 2572 1
= 2573 17
imp 2574 89
all 2575
imp 2576 89
= 2573 5
imp 2578 89
all 2579
imp 2580 89
imp 108 2581
imp 2577 2582
all 2583
spec 125 440 1430
spec 2584 69 2585
spec 2571 112 2586
= 25 17
imp 2588 89
all 2589
imp 2590 89
= 113 127
imp 2592 89
all 2593
imp 2594 89
* 127 5
= 2520 2596
imp 2597 89
all 2598
imp 2599 89
imp 121 2600
imp 2595 2601
= 128 465
imp 2603 89
all 2604
imp 2605 89
* 465 5
= 147 2607
imp 2608 89
all 2609
imp 2610 89
imp 108 2611
imp 2606 2612
all 2613
+ 465 1
= 2615 112
imp 2616 89
all 2617
imp 2618 89
* 465 17
+ 2620 1
= 2621 148
imp 2622 89
all 2623
imp 2624 89
imp 108 2625
imp 2619 2626
all 2627
all 2628
spec 157 5 1430
spec 2629 17 2630
spec 2614 5 2631
spec 2602 5 2632
imp 117 89
imp 725 89
imp 2635 464
spec 206 17 1430
spec 2636 5 2637
mp 2634 2638 1430
mp 476 2633 2639
spec 92 5 1430
mp 2591 2640 2641
mp 2555 2587 2642
= 69 112
= 449 1
imp 2645 2565
spec 110 69 1430
spec 2646 112 2647
mp 2644 2648 1430
mp 2551 2643 2649
mp 2518 2546 2650
mp 2106 2651 1430
intro 2652
gen 2653
mp 2108 2514 2654
mp 274 2655 2456
mp 89 1430 2656
intro 2657
all 2380
spec 2423 5 1430
mp 270 2660 1430
= 2520 127
imp 2662 89
all 2663
imp 2664 89
= 2573 465
imp 2666 89
all 2667
imp 2668 89
imp 2295 725
imp 2669 2670
spec 2543 17 2544
spec 2671 1 2672
= 2520 449
imp 2674 89
all 2675
imp 2676 89
= 2573 2556
imp 2678 89
all 2679
imp 2680 89
imp 2565 2581
imp 2681 2682
* 465 465
+ 2684 1
= 2685 17
imp 2686 89
all 2687
imp 2688 89
= 2685 5
imp 2690 89
all 2691
imp 2692 89
imp 108 2693
imp 2689 2694
all 2695
spec 125 1350 1430
spec 2696 69 2697
spec 2683 112 2698
= 113 112
imp 2700 89
all 2701
imp 2702 89
= 128 127
imp 2704 89
all 2705
imp 2706 89
= 2573 2596
imp 2708 89
all 2709
imp 2710 89
imp 725 2711
imp 2707 2712
= 2615 465
imp 2714 89
all 2715
imp 2716 89
= 2621 2607
imp 2718 89
all 2719
imp 2720 89
imp 108 2721
imp 2717 2722
all 2723
+ 605 1
= 2725 112
imp 2726 89
all 2727
imp 2728 89
* 605 17
+ 2730 1
= 2731 148
imp 2732 89
all 2733
imp 2734 89
imp 108 2735
imp 2729 2736
all 2737
all 2738
spec 157 17 1430
spec 2739 17 2740
spec 2724 17 2741
spec 2713 5 2742
spec 92 17 1430
mp 2703 2743 2744
mp 117 2745 1430
mp 2677 2699 2746
mp 2551 2747 2649
mp 2665 2673 2748
mp 2106 2749 1430
intro 2750
gen 2751
mp 2659 2661 2752
mp 2349 2753 1430
mp 89 1430 2754
intro 2755
mp 200 2658 2756
intro 2757
dne 2758
mp 89 1430 2759
intro 2760
gen 2761
mp 383 1430 2762
intro 2763
dne 2764
intro 2765
mp 222 1430 1430
intro 2767
intro 2768
mp 1339 1430 2769
intro 2770
dne 2771
mp 222 2766 2772
intro 2773
mp 1339 1430 2338
intro 2775
dne 2776
mp 1261 2774 2777
intro 2778
mp 1340 1430 1430
intro 2780
intro 2781
mp 1342 1430 2782
intro 2783
dne 2784
mp 1340 2779 2785
intro 2786
mp 384 1430 1430
intro 2788
intro 2789
mp 1342 1430 2790
intro 2791
dne 2792
mp 384 2787 2793
intro 2794
mp 1343 2795 1430
mp 89 1430 2796
intro 2797
gen 2798
mp 1345 2419 2799
intro 2800
dne 2801
intro 2802
dne 2803
intro 2804
mp 1376 1430 1430
intro 2806
intro 2807
mp 1378 1430 2808
intro 2809
dne 2810
mp 1376 2805 2811
intro 2812
mp 1378 1430 2338
intro 2814
dne 2815
mp 1261 2813 2816
intro 2817
mp 1379 2818 1430
intro 2819
mp 1381 2416 2820
intro 2821
gen 2822
mp 1385 2335 2823
intro 2824
spec 228 1 1430
spec 227 5 2826
= 755 112
imp 2828 89
all 2829
imp 2830 89
spec 181 17 1430
+ 1205 1
= 2833 112
imp 2834 89
all 2835
imp 2836 89
= 652 2187
imp 2838 89
all 2839
imp 2840 89
+ 2187 1
= 2842 5
imp 2843 89
all 2844
imp 2845 89
imp 2846 2230
imp 2841 2847
* 193 193
spec 2280 2849 2281
spec 2848 17 2850
mp 1363 1430 1430
intro 2852
intro 2853
mp 1365 1430 2854
intro 2855
dne 2856
mp 1363 2851 2857
= 2833 1350
imp 2859 89
all 2860
imp 2861 89
= 2842 2519
imp 2863 89
all 2864
imp 2865 89
imp 2569 2846
imp 2866 2867
= 2149 17
imp 2869 89
all 2870
imp 2871 89
= 2149 5
imp 2873 89
all 2874
imp 2875 89
imp 108 2876
imp 2872 2877
all 2878
spec 125 2849 1430
spec 2879 440 2880
spec 2868 17 2881
= 2842 148
imp 2883 89
all 2884
imp 2885 89
imp 186 2886
imp 830 2887
= 755 127
imp 2889 89
all 2890
imp 2891 89
* 399 17
+ 2893 1
= 2894 2596
imp 2895 89
all 2896
imp 2897 89
imp 108 2898
imp 2892 2899
all 2900
* 651 17
+ 2902 1
= 2903 148
imp 2904 89
all 2905
imp 2906 89
imp 108 2907
imp 1282 2908
all 2909
all 2910
spec 157 193 1430
spec 2911 5 2912
spec 2901 193 2913
spec 2888 5 2914
mp 222 2915 1430
mp 222 2916 1430
mp 2862 2882 2917
mp 1355 2918 1430
mp 2837 2858 2919
mp 2831 2832 2920
intro 2921
mp 1338 2827 2922
intro 2923
intro 2924
gen 2925
gen 2926
gen 2927
mp 1371 2825 2928
intro 2929
spec 1320 1 1430
mp 1261 2931 1430
mp 1268 2932 1430
imp 516 89
imp 1261 2934
imp 2935 89
imp 2936 89
imp 274 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
spec 2940 1 1430
spec 1331 5 2440
mp 384 2944 1430
= 0 5
spec 2459 5 2460
spec 2467 5 2472
mp 2465 2948 2474
mp 270 2949 1430
mp 344 2947 2950
refl 5
law 2952
subst 277 5 0 1430 2953
mp 2946 2951 2954
intro 2955
mp 1329 2945 2956
mp 191 2957 2486
intro 2958
mp 2432 2437 2959
mp 348 2430 2960
mp 275 1430 2510
intro 2962
mp 2426 2961 2963
mp 1261 1430 2964
spec 210 1 1430
spec 209 5 2966
spec 1336 1 1430
spec 1335 5 2968
mp 384 2969 1430
mp 1329 2970 2956
mp 204 2967 2971
mp 1309 2972 1430
mp 222 2965 2973
intro 2974
mp 1340 2788 2975
intro 2976
mp 1343 2943 2977
intro 2978
intro 2979
mp 1309 1430 1430
intro 2981
intro 2982
mp 1311 1430 2983
intro 2984
dne 2985
mp 1309 2980 2986
intro 2987
mp 276 1430 1430
intro 2989
intro 2990
mp 1311 1430 2991
intro 2992
dne 2993
mp 276 2988 2994
intro 2995
mp 1312 1430 1430
intro 2997
intro 2998
mp 1314 1430 2999
intro 3000
dne 3001
mp 1312 2996 3002
intro 3003
mp 1314 1430 2790
intro 3005
dne 3006
mp 384 3004 3007
intro 3008
mp 1315 3009 1430
mp 2942 1430 3010
intro 3011
gen 3012
mp 1317 2933 3013
intro 3014
dne 3015
intro 3016
intro 3017
gen 3018
mp 1349 2930 3019
intro 3020
+ 148 1
= 3022 17
imp 3023 89
all 3024
imp 3025 89
= 113 148
imp 3027 89
all 3028
imp 3029 89
= 128 146
imp 3031 89
all 3032
imp 3033 89
= 147 5
imp 3035 89
all 3036
imp 3037 89
imp 3038 725
imp 3034 3039
= 2615 17
imp 3041 89
all 3042
imp 3043 89
= 2615 5
imp 3045 89
all 3046
imp 3047 89
imp 108 3048
imp 3044 3049
all 3050
spec 125 17 1430
spec 3051 70 3052
spec 3040 5 3053
= 128 2596
imp 3055 89
all 3056
imp 3057 89
imp 348 3058
spec 375 17 1430
spec 3059 1 3060
mp 191 1430 2486
intro 3062
mp 2432 2437 3063
mp 348 3061 3064
mp 3030 3054 3065
= 148 1
imp 3067 3038
spec 110 70 1430
spec 3068 5 3069
mp 1252 3070 1430
mp 3026 3066 3071
intro 3072
* 17 0
mul0 17
law 3075
= 148 357
refl 70
law 3078
subst 3077 1 0 1430 3079
subst 3067 3074 0 3076 3080
= 1 148
subst 3082 70 5 1430 3079
subst 2492 70 0 3081 3083
mp 1328 1430 3084
intro 3085
mp 192 3073 3086
mp 117 1430 3087
intro 3088
gen 3089
mp 1254 1430 3090
intro 3091
dne 3092
intro 3093
intro 3094
gen 3095
gen 3096
mp 1337 3021 3097
intro 3098
spec 1326 1 1430
subst 384 5 0 1430 1430
mp 1325 3100 3101
mp 191 1430 3102
intro 3103
intro 3104
intro 3105
gen 3106
gen 3107
mp 1333 3099 3108
intro 3109
spec 49 1 1430
* 0 5
= 1 3112
refl 48
law 3114
subst 3113 48 5 1430 3115
subst 2492 48 0 3111 3116
mp 1328 1430 3117
intro 3118
gen 3119
mp 1324 1430 3120
intro 3121
dne 3122
intro 3123
gen 3124
mp 1327 3110 3125
intro 3126
imp 277 89
imp 3128 89
imp 276 3129
imp 3130 89
imp 3131 89
imp 274 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
spec 3135 1 1430
mp 1309 2989 1430
intro 3139
mp 1312 2788 3140
intro 3141
mp 1315 3138 3142
intro 3143
mp 3137 1430 3144
intro 3145
dne 3146
intro 3147
intro 3148
gen 3149
mp 1264 2336 3150
intro 3151
mp 1267 1430 3152
intro 3153
dne 3154
intro 3155
intro 3156
gen 3157
mp 1321 3127 3158
intro 3159
imp 1366 516
imp 1000 3161
spec 1304 5 1430
spec 3162 1 3163
mp 270 3164 1430
mp 1230 3165 1430
intro 3166
gen 3167
intro 3168
gen 3169
mp 1308 3160 3170
intro 3171
imp 388 516
spec 224 5 1430
spec 3173 1 3174
= 169 17
imp 3176 89
all 3177
imp 3178 89
spec 181 5 1430
= 1351 17
imp 3181 89
all 3182
imp 3183 89
= 169 1350
imp 3185 89
all 3186
imp 3187 89
= 755 2519
imp 3189 89
all 3190
imp 3191 89
imp 2569 2135
imp 3192 3193
spec 2369 440 2370
spec 3194 5 3195
spec 1300 5 1430
mp 270 3197 1430
mp 3188 3196 3198
= 1351 440
imp 3200 89
all 3201
imp 3202 89
= 2520 1350
imp 3204 89
all 3205
imp 3206 89
imp 2203 2569
imp 3207 3208
spec 2584 2219 2585
spec 3209 5 3210
= 2520 69
imp 3212 89
all 3213
imp 3214 89
imp 121 3215
imp 117 3216
spec 2629 1 2630
spec 155 5 3218
spec 3217 1 3219
mp 108 3220 1430
mp 108 3221 1430
mp 3203 3211 3222
mp 1223 1430 1430
intro 3224
intro 3225
mp 1229 1430 3226
intro 3227
dne 3228
mp 1223 3223 3229
mp 3184 3199 3230
mp 3179 3180 3231
intro 3232
mp 200 3175 3233
intro 3234
intro 3235
gen 3236
gen 3237
mp 1305 3172 3238
intro 3239
+ 232 1
= 3241 440
imp 3242 89
all 3243
imp 3244 89
= 7 232
imp 3246 89
all 3247
imp 3248 89
* 51 17
s 3250
= 169 3251
imp 3252 89
all 3253
imp 3254 89
+ 3251 1
= 3256 5
imp 3257 89
all 3258
imp 3259 89
imp 3260 186
imp 3255 3261
imp 108 2135
imp 2271 3263
all 3264
s 55
spec 125 193 1430
spec 3265 3266 3267
spec 3262 2219 3268
= 193 3266
= 6 1
imp 3271 186
spec 110 193 1430
spec 3272 3266 3273
= 1 232
= 232 1
spec 15 1 1430
spec 14 51 3277
+ 5 51
= 1 3279
= 3279 1
s 1941
+ 5 0
s 3283
= 3284 193
add0 1
law 3286
refl 3282
law 3288
subst 3285 1941 1 3287 3289
addS 1 0
law 3291
subst 3281 3282 193 3290 3292
refl 2053
law 3294
subst 3280 2053 193 3293 3295
= 232 193
spec 56 1 1430
refl 3266
law 3299
subst 3297 55 1 3298 3300
subst 3276 193 2053 3296 3301
subst 3276 2053 230 3278 3302
subst 3275 3266 230 3303 3300
subst 3271 2053 230 3278 3296
subst 3271 230 3266 3304 3305
mp 3270 3274 3306
mp 3249 3269 3307
= 3256 1350
imp 3309 89
all 3310
imp 3311 89
imp 2203 3260
imp 3312 3313
* 51 112
s 3315
+ 3316 1
= 3317 17
imp 3318 89
all 3319
imp 3320 89
= 3317 5
imp 3322 89
all 3323
imp 3324 89
imp 108 3325
imp 3321 3326
all 3327
spec 125 3266 1430
spec 3328 2219 3329
spec 3314 2219 3330
= 3256 69
imp 3332 89
all 3333
imp 3334 89
imp 108 3335
imp 344 3336
imp 270 3337
= 3256 148
imp 3339 89
all 3340
imp 3341 89
imp 108 3342
imp 344 3343
imp 1000 3344
all 3345
all 3346
spec 1294 51 1430
spec 3347 1 3348
spec 3346 1 3349
spec 3338 1 3350
mp 1261 3351 1430
spec 2467 1 2472
mp 2465 3353 2474
mp 1261 3354 1430
mp 348 3352 3355
spec 92 1 1430
mp 92 3356 3357
mp 3245 3331 3358
= 2219 2219
= 440 1
imp 3361 2203
spec 110 2219 1430
spec 3362 2219 3363
refl 2219
law 3365
mp 3360 3364 3366
mp 1215 3359 3367
mp 3245 3308 3368
intro 3369
gen 3370
mp 1301 3240 3371
intro 3372
= 1284 2902
imp 3374 89
all 3375
imp 3376 89
* 465 112
s 3378
+ 3379 1
* 653 112
= 3380 3381
imp 3382 89
all 3383
imp 3384 89
+ 3381 1
= 3386 5
imp 3387 89
all 3388
imp 3389 89
= 3380 5
imp 3391 89
all 3392
imp 3393 89
imp 3390 3394
imp 3385 3395
* 605 127
s 3397
+ 3398 1
= 3399 17
imp 3400 89
all 3401
imp 3402 89
= 3399 5
imp 3404 89
all 3405
imp 3406 89
imp 108 3407
imp 3403 3408
all 3409
* 399 5
s 148
spec 125 3412 1430
spec 3410 3411 3413
spec 3396 70 3414
+ 146 51
+ 3416 1
= 3417 2902
imp 3418 89
all 3419
imp 3420 89
= 1284 3416
imp 3422 89
all 3423
imp 3424 89
+ 3378 51
= 3380 3426
imp 3427 89
all 3428
imp 3429 89
+ 3426 1
= 3431 5
imp 3432 89
all 3433
imp 3434 89
imp 3435 3394
imp 3430 3436
+ 148 51
spec 3410 3438 3413
spec 3437 3411 3439
= 3412 3438
= 1283 1
imp 3442 3394
spec 110 3412 1430
spec 3443 3438 3444
* 5 112
+ 51 3446
= 1 3416
= 3416 1
+ 3446 51
* 17 127
+ 3451 1
+ 1 3451
= 3452 3453
spec 15 3446 1430
spec 3454 51 3455
= 3416 2053
* 127 1
* 1 127
= 3458 3459
spec 66 112 1430
spec 3460 5 3461
refl 3438
law 3463
subst 3457 148 3446 3462 3464
subst 3449 3450 3447 3456 3465
subst 3448 3438 3447 3466 3464
s 3446
+ 3451 51
= 1 3469
= 3469 1
+ 3446 0
s 3472
+ 3451 0
s 3474
= 3475 193
add0 3446
law 3477
refl 3473
law 3479
subst 3476 3472 3446 3478 3480
addS 3446 0
law 3482
subst 3471 3473 3468 3481 3483
refl 3450
law 3485
subst 3470 3450 3468 3484 3486
= 1283 193
refl 3412
law 3489
subst 3488 148 3446 3462 3490
subst 3442 3468 3450 3487 3491
subst 3442 3450 3447 3456 3492
subst 3442 3447 3438 3467 3493
mp 3441 3445 3494
mp 3425 3440 3495
+ 146 17
+ 3497 1
= 3498 2902
imp 3499 89
all 3500
imp 3501 89
= 3417 3497
imp 3503 89
all 3504
imp 3505 89
+ 3378 112
= 3431 3507
imp 3508 89
all 3509
imp 3510 89
+ 3507 1
= 3512 5
imp 3513 89
all 3514
imp 3515 89
imp 3516 3435
imp 3511 3517
+ 3397 51
+ 3519 1
= 3520 17
imp 3521 89
all 3522
imp 3523 89
= 3520 5
imp 3525 89
all 3526
imp 3527 89
imp 108 3528
imp 3524 3529
all 3530
+ 148 5
spec 125 3438 1430
spec 3531 3532 3533
spec 3518 3411 3534
= 147 146
imp 3536 89
all 3537
imp 3538 89
+ 3378 1
= 3540 3378
imp 3541 89
all 3542
imp 3543 89
+ 3378 5
= 3431 3545
imp 3546 89
all 3547
imp 3548 89
imp 348 3549
imp 3544 3550
+ 3397 1
= 3552 3397
imp 3553 89
all 3554
imp 3555 89
+ 3397 17
+ 3557 1
+ 3397 5
= 3558 3559
imp 3560 89
all 3561
imp 3562 89
imp 108 3563
imp 3556 3564
all 3565
* 612 465
+ 3567 1
= 3568 112
imp 3569 89
all 3570
imp 3571 89
+ 3567 17
+ 3573 1
= 3574 135
imp 3575 89
all 3576
imp 3577 89
imp 108 3578
imp 3572 3579
all 3580
all 3581
spec 144 148 1430
spec 3582 148 3583
spec 3566 51 3584
spec 3551 5 3585
spec 92 148 1430
mp 3539 3586 3587
mp 344 3588 1430
mp 3506 3535 3589
= 3532 3411
= 3497 1
imp 3592 3516
spec 110 3532 1430
spec 3593 3411 3594
+ 5 3446
= 1 2902
= 2902 1
+ 51 112
* 3599 5
+ 51 127
* 3601 17
= 3602 1
+ 231 148
+ 3250 146
= 3605 1
+ 5 148
+ 17 146
= 3608 25
refl 3607
law 3610
subst 3609 148 3446 3462 3611
+ 1 146
= 3605 3613
spec 56 5 1430
refl 3604
law 3616
subst 3614 231 5 3615 3617
subst 3606 3607 3596 3612 3618
* 3601 1
+ 55 3458
= 3620 3621
spec 2019 112 2020
spec 3622 5 3623
subst 3603 3604 3596 3619 3624
= 2902 2447
= 651 1
+ 112 51
+ 1 127
= 128 3629
spec 15 112 1430
spec 3630 51 3631
+ 127 51
= 1 3633
= 3633 1
+ 112 0
s 3636
+ 127 0
s 3638
= 3639 193
add0 112
law 3641
refl 3637
law 3643
subst 3640 3636 112 3642 3644
addS 112 0
law 3646
subst 3635 3637 399 3645 3647
refl 3628
law 3649
subst 3634 3628 399 3648 3650
subst 3627 3628 3599 3632 3651
refl 3411
law 3653
subst 3626 399 3599 3652 3654
subst 3598 3600 3596 3625 3655
subst 3597 3411 3596 3656 3654
+ 3446 5
spec 3454 5 3455
= 3497 42
refl 3532
law 3661
subst 3660 148 3446 3462 3662
subst 3592 3658 3596 3659 3663
subst 3592 3596 3411 3657 3664
mp 3591 3595 3665
mp 3502 3590 3666
mp 3421 3496 3667
mp 3377 3415 3668
= 2158 127
imp 3670 89
all 3671
imp 3672 89
= 3386 2596
imp 3674 89
all 3675
imp 3676 89
imp 121 3677
imp 3673 3678
= 2175 465
imp 3680 89
all 3681
imp 3682 89
= 2255 2607
imp 3684 89
all 3685
imp 3686 89
imp 108 3687
imp 3683 3688
all 3689
+ 1052 1
= 3691 112
imp 3692 89
all 3693
imp 3694 89
* 1052 17
+ 3696 1
= 3697 148
imp 3698 89
all 3699
imp 3700 89
imp 108 3701
imp 3695 3702
all 3703
all 3704
spec 157 399 1430
spec 3705 17 3706
spec 3690 5 3707
spec 3679 1 3708
mp 1282 3709 1430
mp 108 3710 1430
mp 2907 3669 3711
intro 3712
intro 3713
intro 3714
gen 3715
gen 3716
gen 3717
gen 3718
mp 1295 3373 3719
intro 3720
= 17 51
imp 3722 89
imp 2493 1268
imp 3723 3724
imp 2353 3725
spec 1272 5 1430
spec 3726 1 3727
mp 1255 3728 1430
= 51 5
imp 1261 2426
spec 189 51 1430
spec 3731 5 3732
mp 270 3733 1430
subst 277 5 51 1430 2953
mp 3730 3734 3735
intro 3736
mp 1257 3729 3737
spec 2494 1 2495
mp 186 3739 1430
mp 187 3738 3740
intro 3741
intro 3742
intro 3743
gen 3744
gen 3745
mp 1278 3721 3746
intro 3747
mp 1264 1430 1430
intro 3749
intro 3750
mp 1266 1430 3751
intro 3752
dne 3753
spec 1263 5 3754
mp 1255 3755 1430
mp 1257 3756 1430
mp 104 1430 3757
intro 3758
intro 3759
intro 3760
intro 3761
gen 3762
gen 3763
mp 1273 3748 3764
intro 3765
= 1211 168
imp 3767 89
all 3768
imp 3769 89
+ 286 1
= 3771 1205
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 1250 3781
all 3782
= 1211 0
imp 3784 89
all 3785
imp 3786 89
= 230 1205
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3787 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
ind 1250
spec 3795 0 1430
mp 1202 3799 1430
intro 3800
mp 3797 3798 3801
= 1211 651
imp 3803 89
all 3804
imp 3805 89
+ 871 1
= 3807 1205
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 1366 3817
spec 1246 5 1430
spec 3818 1 3819
mp 1230 3820 1430
mp 1244 1430 3821
intro 3822
gen 3823
mp 1249 1430 3824
intro 3825
dne 3826
intro 3827
gen 3828
mp 3783 3802 3829
mp 1251 3766 3830
intro 3831
= 2833 168
imp 3833 89
all 3834
imp 3835 89
* 284 284
= 3771 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
spec 1242 193 1430
* 286 286
= 7 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 2846 3851
imp 3852 89
= 8 2187
imp 3854 89
all 3855
imp 3856 89
= 1205 1
imp 3857 3858
imp 2846 3859
spec 214 2849 1430
spec 3860 6 3861
= 904 5
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
= 8 399
imp 3868 89
all 3869
imp 3870 89
imp 3867 3871
spec 228 6 1430
spec 3872 2849 3873
mp 3776 3874 1430
mp 3836 3862 3875
mp 1227 1430 1430
intro 3877
intro 3878
mp 1229 1430 3879
intro 3880
dne 3881
mp 1227 3876 3882
spec 1218 193 1430
subst 3853 2849 6 3883 3884
mp 3844 3845 3885
intro 3886
mp 1244 1430 3887
intro 3888
spec 1242 1 1430
= 25 168
imp 3891 89
all 3892
imp 3893 89
imp 121 2203
imp 1355 3895
= 2520 17
imp 3897 89
all 3898
imp 3899 89
imp 108 2569
imp 3900 3901
all 3902
spec 125 2219 1430
spec 3903 5 3904
spec 3896 6 3905
mp 1223 3906 3229
spec 102 5 1430
mp 3894 3907 3908
mp 3770 1430 3909
mp 3775 3910 1430
intro 3911
mp 3778 3890 3912
intro 3913
mp 1244 1430 3914
intro 3915
mp 3776 3889 3916
intro 3917
dne 3918
intro 3919
gen 3920
gen 3921
mp 1247 3832 3922
intro 3923
spec 92 2219 1430
mp 1215 1430 3925
spec 1209 1 1430
mp 1209 3926 3927
intro 3928
gen 3929
mp 1219 3924 3930
intro 3931
s 2219
+ 1 1
+ 3933 3934
= 3935 2849
spec 1207 3934 1430
+ 5 5
+ 1203 3938
= 3939 1
+ 1 2219
+ 1 3941
+ 51 3942
= 1 1205
* 230 230
* 1965 1965
= 3946 1
+ 230 3941
spec 1969 1 1970
spec 1968 3941 3949
* 1 230
+ 1993 3951
* 51 1965
* 5 1965
+ 3953 3954
= 3955 1
+ 230 3951
+ 1965 3954
= 3958 1966
= 3954 1
+ 52 2219
* 5 51
+ 3962 440
+ 1 440
= 3963 3964
spec 53 1 1430
refl 3961
law 3967
subst 3965 52 1 3966 3968
* 5 230
+ 3962 59
= 3970 3971
spec 74 1 1430
spec 73 51 3973
spec 3972 1 3974
subst 3960 3961 3941 3969 3975
refl 3957
law 3977
subst 3959 3951 3941 3976 3978
+ 1 3954
= 3955 3980
= 3953 1
+ 1195 231
= 3983 1
+ 51 55
+ 51 231
= 3986 230
refl 3985
law 3988
subst 3987 55 1 3298 3989
+ 1 231
= 3983 3991
refl 1994
law 3993
subst 3992 1195 51 1983 3994
subst 3984 3985 230 3990 3995
spec 1995 1 2001
subst 3982 1994 230 3996 3997
refl 3952
law 3999
subst 3981 1993 230 3998 4000
subst 3956 3957 3948 3979 4001
spec 2019 1 2020
spec 2018 230 4003
subst 3947 3952 3948 4002 4004
subst 3947 3948 3943 3950 4005
* 230 193
* 1965 6
= 4008 2016
refl 4007
law 4010
subst 4009 193 230 3305 4011
* 1 6
= 1205 4013
refl 2849
law 4015
subst 4014 193 230 3305 4016
subst 3858 4007 3945 4012 4017
subst 3858 3945 3943 4006 4018
subst 3944 2849 3943 4019 4016
+ 51 2219
+ 4021 3934
+ 51 440
+ 4023 3938
= 4024 1
+ 2219 3934
+ 51 4026
+ 440 3938
+ 51 4028
= 4029 230
= 4028 1
+ 2219 1
+ 1 4032
+ 440 5
+ 5 4034
= 4035 8
= 1211 3964
spec 15 2219 1430
spec 4037 1 4038
refl 4033
law 4040
subst 4036 4032 3941 4039 4041
+ 440 8
+ 5 1211
= 4043 4044
+ 1350 8
+ 5 1351
= 4046 4047
all 4048
spec 34 2219 1430
spec 4049 1 4050
spec 4045 1 4051
subst 4031 4033 3942 4042 4052
refl 4027
law 4054
subst 4030 4026 3942 4053 4055
+ 4023 1
+ 51 1211
= 4057 4058
spec 1969 2219 1970
spec 4059 3934 4060
subst 4025 4027 3943 4056 4061
+ 1 3938
= 3939 4063
= 1203 1
+ 2219 51
spec 4037 51 4038
+ 440 51
= 1 4068
= 4068 1
+ 2219 0
s 4071
+ 440 0
s 4073
= 4074 193
add0 2219
law 4076
refl 4072
law 4078
subst 4075 4071 2219 4077 4079
addS 2219 0
law 4081
subst 4070 4072 3933 4080 4082
refl 4066
law 4084
subst 4069 4066 3933 4083 4085
subst 4065 4066 4021 4067 4086
refl 3935
law 4088
subst 4064 3933 4021 4087 4089
subst 3940 4022 3943 4062 4090
subst 3940 3943 2849 4020 4091
mp 3936 3937 4092
intro 4093
gen 4094
mp 1210 3932 4095
intro 4096
+ 1189 0
= 4098 0
spec 1192 0 1430
= 4098 1
+ 0 0
add0 0
law 4103
= 4098 1941
mul0 0
law 4106
refl 4098
law 4108
subst 4105 1189 0 4107 4109
subst 4101 4102 0 4104 4110
mp 4099 4100 4111
intro 4112
mp 1194 1430 4113
= 1921 1195
spec 1197 0 1430
= 1921 1
= 1 1195
refl 1195
law 4119
subst 4118 1195 51 1983 4120
subst 4117 51 1195 4121 1925
mp 4115 4116 4122
intro 4123
mp 1199 4114 4124
intro 4125
mp 1202 4097 4126
intro 4127
+ 813 465
= 169 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 320
all 4134
all 4135
+ 612 112
s 4137
* 4138 5
s 4139
= 652 4140
imp 4141 89
all 4142
imp 4143 89
* 1 4140
+ 4145 127
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4144 4151
imp 4152 89
imp 4153 89
imp 4136 4154
imp 4155 89
imp 4156 89
imp 245 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
= 2158 1845
imp 4166 89
all 4167
imp 4168 89
+ 1850 465
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4169 4175
imp 4176 89
imp 4177 89
imp 1843 4178
imp 4179 89
imp 4180 89
imp 245 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
v n10
= 169 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 320
all 4195
all 4196
s 780
* 4198 5
s 4199
= 2175 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 605
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
imp 4213 89
imp 4197 4214
imp 4215 89
imp 4216 89
imp 245 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
+ 4190 605
= 169 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 320
all 4231
all 4232
+ 780 127
s 4234
* 4235 5
s 4236
= 755 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 112
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
imp 4250 89
imp 4233 4251
imp 4252 89
imp 4253 89
imp 245 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 725
imp 4225 4263
v n11
= 169 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 320
all 4270
all 4271
s 813
* 4273 5
s 4274
= 652 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 127
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 89
imp 4272 4289
imp 4290 89
imp 4291 89
imp 245 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
+ 4265 612
= 169 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 320
all 4306
all 4307
s 4129
* 4309 5
s 4310
= 755 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 112
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4308 4325
imp 4326 89
imp 4327 89
imp 245 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 108
imp 4300 4337
all 4338
v n12
= 169 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 320
all 4345
all 4346
s 4190
* 4348 5
s 4349
= 652 4350
imp 4351 89
all 4352
imp 4353 89
* 1 4350
+ 4355 127
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4354 4361
imp 4362 89
imp 4363 89
imp 4347 4364
imp 4365 89
imp 4366 89
imp 245 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
+ 4340 612
= 169 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 320
all 4381
all 4382
+ 4190 465
s 4384
* 4385 5
s 4386
= 755 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 112
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 4400 89
imp 4383 4401
imp 4402 89
imp 4403 89
imp 245 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 108
imp 4375 4413
all 4414
all 4415
spec 1180 127 1430
spec 4416 1 4417
spec 4339 17 4418
spec 4264 5 4419
mp 4189 4420 1430
imp 604 320
all 4422
all 4423
s 3411
= 2158 4425
imp 4426 89
all 4427
imp 4428 89
* 1 4425
+ 4430 465
= 17 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4429 4436
imp 4437 89
imp 4438 89
imp 4424 4439
imp 4440 89
imp 4441 89
imp 245 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
= 1 568
refl 128
law 4452
subst 4451 128 112 1430 4453
subst 4450 112 128 4454 1430
mp 4165 4421 4455
mp 117 1430 4456
intro 4457
gen 4458
mp 131 1430 4459
intro 4460
dne 4461
intro 4462
intro 4463
gen 4464
gen 4465
intro 4466
gen 4467
gen 4468
mp 1188 4128 4469
intro 4470
+ 780 1052
= 169 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 320
all 4477
all 4478
+ 605 653
s 4480
* 4481 5
s 4482
= 755 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 112
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
imp 4496 89
imp 4479 4497
imp 4498 89
imp 4499 89
imp 245 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 108
imp 1138 4509
all 4510
all 4511
imp 1179 4512
all 4513
+ 612 0
= 169 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 320
all 4520
all 4521
+ 465 0
s 4523
* 4524 5
s 4525
= 755 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 112
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
imp 4539 89
imp 4522 4540
imp 4541 89
imp 4542 89
imp 245 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 108
imp 1046 4552
all 4553
all 4554
ind 1179
imp 2492 121
spec 110 5 1430
spec 4557 1 4558
= 2158 1113
imp 4560 89
all 4561
imp 4562 89
+ 1118 465
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4571 89
imp 1111 4572
imp 4573 89
imp 4574 89
imp 245 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 1567 2492
imp 4583 4584
= 755 1845
imp 4586 89
all 4587
imp 4588 89
+ 1850 112
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4589 4595
imp 4596 89
imp 4597 89
imp 1843 4598
imp 4599 89
imp 4600 89
imp 245 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 104
imp 1870 4610
all 4611
spec 1050 17 1430
spec 4612 5 4613
spec 4585 1 4614
mp 1046 4615 1430
= 652 4425
imp 4617 89
all 4618
imp 4619 89
+ 4430 127
= 17 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4620 4626
imp 4627 89
imp 4628 89
imp 4424 4629
imp 4630 89
imp 4631 89
imp 245 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
+ 17 0
add0 17
law 4642
subst 4640 4641 17 4643 1430
mp 996 4616 4644
mp 104 4559 4645
intro 4646
intro 4647
gen 4648
gen 4649
mp 4555 4556 4650
+ 813 780
= 169 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 320
all 4657
all 4658
+ 612 605
s 4660
* 4661 5
s 4662
= 755 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 112
= 17 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
imp 4676 89
imp 4659 4677
imp 4678 89
imp 4679 89
imp 245 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
+ 112 17
spec 935 4691 1430
= 128 17
imp 4693 89
all 4694
imp 4695 89
imp 108 725
imp 4696 4697
spec 3051 1 3052
spec 4698 5 4699
+ 4190 813
= 169 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 320
all 4706
all 4707
s 1139
* 4709 5
s 4710
= 755 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 112
= 17 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
imp 4724 89
imp 4708 4725
imp 4726 89
imp 4727 89
imp 245 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 725
imp 4225 4737
+ 4265 4190
= 169 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 320
all 4744
all 4745
s 4652
* 4747 5
s 4748
= 755 4749
imp 4750 89
all 4751
imp 4752 89
* 1 4749
+ 4754 112
= 17 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4753 4760
imp 4761 89
imp 4762 89
imp 4746 4763
imp 4764 89
imp 4765 89
imp 245 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 108
imp 4300 4775
all 4776
spec 4777 17 1430
spec 4738 1 4778
mp 4189 4779 1430
mp 4688 4780 1430
mp 121 4700 4781
= 169 4747
imp 4783 89
all 4784
imp 4785 89
imp 4786 320
all 4787
all 4788
s 4661
* 4790 5
s 4791
= 652 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 127
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
imp 4805 89
imp 4789 4806
imp 4807 89
imp 4808 89
imp 245 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 652 4711
imp 4818 89
all 4819
imp 4820 89
+ 4716 127
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 4708 4830
imp 4831 89
imp 4832 89
imp 245 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
s 4701
= 169 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 320
all 4847
all 4848
s 4709
* 4850 5
s 4851
= 755 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 112
= 17 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
imp 4865 89
imp 4849 4866
imp 4867 89
imp 4868 89
imp 245 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 108
imp 4841 4878
= 652 4749
imp 4880 89
all 4881
imp 4882 89
+ 4754 127
= 17 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4883 4889
imp 4890 89
imp 4891 89
imp 4746 4892
imp 4893 89
imp 4894 89
imp 245 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
s 4739
= 169 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 320
all 4909
all 4910
s 4747
* 4912 5
s 4913
= 755 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 112
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
imp 4927 89
imp 4911 4928
imp 4929 89
imp 4930 89
imp 245 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 108
imp 4903 4940
all 4941
+ 127 112
spec 1103 4943 1430
spec 4942 1 4944
spec 4879 5 4945
mp 4688 4946 1430
+ 127 399
s 4943
+ 465 651
= 4950 1
+ 112 127
+ 51 4952
+ 465 127
s 4954
= 1 4955
= 4955 1
+ 4952 51
+ 127 465
+ 4959 51
= 4960 1
+ 112 3601
+ 127 230
+ 51 128
= 4963 4964
+ 465 8
+ 5 2615
= 4966 4967
all 4968
spec 34 112 1430
spec 4969 51 4970
spec 4965 127 4971
+ 112 3633
+ 465 51
+ 127 4974
= 4975 128
+ 1 465
= 2615 4977
spec 15 127 1430
spec 4978 51 4979
refl 4973
law 4981
subst 4976 3633 3601 4980 4982
+ 4959 1
+ 127 2615
= 4984 4985
+ 568 1
= 4987 4966
all 4988
spec 23 112 1430
spec 4989 127 4990
spec 4986 51 4991
subst 4961 4973 4962 4983 4992
subst 4961 4962 4953 4972 4993
s 4952
= 1 4960
+ 4952 0
s 4997
+ 4959 0
s 4999
= 5000 193
add0 4952
law 5002
refl 4998
law 5004
subst 5001 4997 4952 5003 5005
addS 4952 0
law 5007
subst 4961 4998 4995 5006 5008
refl 4958
law 5010
subst 4996 4958 4995 5009 5011
= 4955 193
spec 4978 112 4979
refl 4949
law 5015
subst 5013 4943 4952 5014 5016
subst 4957 4995 4958 5012 5017
subst 4957 4958 4953 4994 5018
subst 4956 4949 4953 5019 5016
+ 127 3599
+ 465 3601
= 5022 1
+ 51 4943
+ 51 4954
= 5025 230
refl 5024
law 5027
subst 5026 4943 4952 5014 5028
+ 465 230
+ 51 2615
= 5030 5031
+ 605 8
+ 5 2725
= 5033 5034
all 5035
spec 34 127 1430
spec 5036 51 5037
spec 5032 112 5038
subst 5023 5024 4953 5029 5039
= 4950 2615
refl 4948
law 5042
subst 5041 399 3599 3652 5043
subst 4951 5021 4953 5040 5044
subst 4951 4953 4949 5020 5045
subst 4450 4948 4949 5046 1430
mp 4817 4947 5047
mp 204 4782 5048
mp 117 1430 5049
intro 5050
gen 5051
mp 4690 4692 5052
intro 5053
dne 5054
intro 5055
intro 5056
gen 5057
gen 5058
intro 5059
gen 5060
mp 4514 4651 5061
gen 5062
mp 1181 4471 5063
intro 5064
= 169 4198
imp 5066 89
all 5067
imp 5068 89
imp 5069 320
all 5070
all 5071
s 863
* 5073 5
s 5074
= 755 5075
imp 5076 89
all 5077
imp 5078 89
* 1 5075
+ 5080 112
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5079 5086
imp 5087 89
imp 5088 89
imp 5072 5089
imp 5090 89
imp 5091 89
imp 245 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
= 266 127
imp 5101 89
all 5102
imp 5103 89
= 1 127
imp 276 5105
imp 469 5106
all 5107
imp 5108 89
imp 5104 5109
imp 5110 89
= 1 168
imp 5111 5112
imp 5111 89
imp 5114 277
imp 5115 89
imp 5113 5116
imp 5117 89
imp 5100 5118
imp 4583 5119
= 169 4273
imp 5121 89
all 5122
imp 5123 89
imp 5124 320
all 5125
all 5126
s 1052
* 5128 5
s 5129
= 755 5130
imp 5131 89
all 5132
imp 5133 89
* 1 5130
+ 5135 112
= 17 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5134 5141
imp 5142 89
imp 5143 89
imp 5127 5144
imp 5145 89
imp 5146 89
imp 245 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
= 266 465
imp 5156 89
all 5157
imp 5158 89
= 59 605
imp 5160 89
all 5161
imp 5162 89
= 1 465
imp 276 5164
imp 5163 5165
all 5166
imp 5167 89
imp 5159 5168
imp 5169 89
imp 5170 1088
imp 5170 89
imp 5172 1090
imp 5173 89
imp 5171 5174
imp 5175 89
imp 5155 5176
imp 1870 5177
all 5178
spec 1098 17 1430
spec 5179 5 5180
spec 5120 1 5181
mp 1046 5182 1430
mp 1087 5183 1430
mp 1091 1430 1430
intro 5185
intro 5186
mp 1093 5184 5187
intro 5188
dne 5189
mp 1009 5190 1430
subst 1090 1 5 5191 2500
mp 104 4559 5192
mp 108 1430 5193
intro 5194
= 113 399
imp 5196 89
all 5197
imp 5198 89
imp 2135 121
imp 5199 5200
all 4698
spec 125 5 1430
spec 5202 6 5203
spec 5201 1 5204
mp 3894 5205 3908
= 168 1
imp 5207 2135
spec 110 6 1430
spec 5208 1 5209
mp 1089 1430 1430
intro 5211
intro 5212
mp 1093 5184 5213
intro 5214
dne 5215
mp 1007 5216 1430
subst 1090 1 6 5217 2500
mp 3271 5210 5218
mp 186 5206 5219
mp 108 1430 5220
intro 5221
mp 1009 5195 5222
intro 5223
dne 5224
intro 5225
intro 5226
gen 5227
gen 5228
gen 5229
mp 1104 5065 5230
intro 5231
= 3807 1062
imp 5233 89
all 5234
imp 5235 89
+ 1067 651
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 5244 89
imp 1059 5245
imp 5246 89
imp 5247 89
imp 245 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
= 652 5075
imp 5257 89
all 5258
imp 5259 89
+ 5080 127
= 17 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5260 5266
imp 5267 89
imp 5268 89
imp 5072 5269
imp 5270 89
imp 5271 89
imp 245 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5100 104
imp 5280 5281
= 652 5130
imp 5283 89
all 5284
imp 5285 89
+ 5135 127
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 5127 5295
imp 5296 89
imp 5297 89
imp 245 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5155 104
imp 5306 5307
all 5308
spec 1050 168 1430
spec 5309 1 5310
spec 5282 6 5311
mp 1087 5312 1430
= 904 5075
imp 5314 89
all 5315
imp 5316 89
+ 5080 399
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 5325 89
imp 5072 5326
imp 5327 89
imp 5328 89
imp 245 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5111 5337
imp 1567 5338
spec 931 17 1430
spec 5339 5 5340
mp 1046 5341 1430
mp 1007 5342 1430
mp 5256 5313 5343
intro 5344
mp 1089 1430 5345
= 652 1062
imp 5347 89
all 5348
imp 5349 89
+ 1067 127
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
imp 1059 5359
imp 5360 89
imp 5361 89
imp 245 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
spec 5282 5 5311
mp 1087 5371 1430
imp 5114 5100
imp 1567 5373
spec 901 17 1430
spec 5374 5 5375
mp 1046 5376 1430
mp 1009 5377 1430
mp 5370 5372 5378
intro 5379
mp 1091 5346 5380
intro 5381
intro 5382
intro 5383
gen 5384
gen 5385
gen 5386
mp 1099 5232 5387
intro 5388
imp 1087 104
imp 5370 5390
all 5391
all 5392
imp 1050 5393
all 5394
= 652 232
imp 5396 89
all 5397
imp 5398 89
+ 237 127
= 17 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
imp 5407 89
imp 323 5408
imp 5409 89
imp 5410 89
imp 245 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 960 104
imp 5419 5420
all 5421
all 5422
ind 1050
spec 961 1 1430
mp 960 5425 1430
subst 1090 1 0 5426 2500
spec 961 5 1430
mp 5419 5428 1430
subst 2492 0 1 5427 5429
intro 5430
intro 5431
gen 5432
gen 5433
mp 5423 5424 5434
= 17 193
imp 5111 5436
imp 5114 2492
imp 5438 89
imp 5437 5439
imp 5440 89
imp 5441 89
imp 1567 5442
imp 5443 89
imp 5444 89
all 5445
imp 5170 194
imp 5172 104
imp 5448 89
imp 5447 5449
imp 5450 89
imp 5451 89
imp 4609 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5100 5457
spec 1021 17 1430
spec 5458 5 5459
mp 5370 5460 1430
imp 5170 5436
imp 5172 2492
imp 5463 89
imp 5462 5464
imp 5465 89
imp 5466 89
imp 4609 5467
imp 5468 89
imp 5469 89
all 5470
= 755 4200
imp 5472 89
all 5473
imp 5474 89
+ 4205 112
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 89
imp 4197 5484
imp 5485 89
imp 5486 89
imp 245 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
= 266 605
imp 5496 89
all 5497
imp 5498 89
= 59 612
imp 5500 89
all 5501
imp 5502 89
= 1 605
imp 276 5504
imp 5503 5505
all 5506
imp 5507 89
imp 5499 5508
imp 5509 89
imp 5510 194
imp 5510 89
imp 5512 104
imp 5513 89
imp 5511 5514
imp 5515 89
imp 5516 89
imp 5495 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5155 5522
spec 1021 112 1430
spec 5523 5 5524
mp 5280 5525 1430
= 112 17
= 127 1
mp 5463 1430 1430
intro 5529
intro 5530
mp 5465 1430 5531
intro 5532
dne 5533
mp 5172 5534 1430
subst 1001 17 1 5535 2479
= 2158 4200
imp 5537 89
all 5538
imp 5539 89
+ 4205 465
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
imp 5548 89
imp 4197 5549
imp 5550 89
imp 5551 89
imp 245 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5495 2492
imp 5560 5561
= 755 4275
imp 5563 89
all 5564
imp 5565 89
+ 4280 112
= 17 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5566 5572
imp 5573 89
imp 5574 89
imp 4272 5575
imp 5576 89
imp 5577 89
imp 245 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 104
imp 4300 5587
all 5588
spec 5589 5 1430
spec 5562 1 5590
mp 1870 5591 1430
mp 4609 5592 1430
subst 2492 1 17 5536 5593
= 112 6
imp 5170 5595
= 112 5
imp 5172 5597
imp 5598 89
imp 5596 5599
mp 5598 1430 1430
intro 5601
intro 5602
mp 5600 1430 5603
intro 5604
dne 5605
mp 5172 5606 1430
subst 5528 5 17 5594 5607
mp 5527 1430 5608
intro 5609
mp 5462 1430 1430
intro 5611
intro 5612
mp 5465 1430 5613
intro 5614
dne 5615
mp 5170 5616 1430
subst 1001 17 193 5617 2479
= 168 193
refl 6
law 5620
subst 5619 5 1 5593 5621
subst 5207 193 17 5618 5622
mp 5596 1430 1430
intro 5624
intro 5625
mp 5600 1430 5626
intro 5627
dne 5628
mp 5170 5629 1430
subst 5528 6 17 5623 5630
mp 5527 1430 5631
intro 5632
mp 5172 5610 5633
intro 5634
dne 5635
intro 5636
mp 5466 1430 1430
intro 5638
intro 5639
mp 5468 1430 5640
intro 5641
dne 5642
mp 5466 5637 5643
intro 5644
mp 4609 1430 1430
intro 5646
intro 5647
mp 5468 1430 5648
intro 5649
dne 5650
mp 4609 5645 5651
intro 5652
mp 5469 5653 1430
mp 5527 1430 5654
intro 5655
gen 5656
mp 5471 5526 5657
intro 5658
dne 5659
intro 5660
mp 5441 1430 1430
intro 5662
intro 5663
mp 5443 1430 5664
intro 5665
dne 5666
mp 5441 5661 5667
intro 5668
mp 1567 1430 1430
intro 5670
intro 5671
mp 5443 1430 5672
intro 5673
dne 5674
mp 1567 5669 5675
intro 5676
mp 5444 5677 1430
mp 37 1430 5678
intro 5679
gen 5680
mp 5446 5461 5681
intro 5682
dne 5683
intro 5684
intro 5685
gen 5686
gen 5687
intro 5688
gen 5689
mp 5395 5435 5690
mp 1051 5389 5691
intro 5692
imp 5446 89
= 112 193
imp 5170 5695
= 112 1
imp 5172 5697
imp 5698 89
imp 5696 5699
imp 5700 89
imp 5701 89
imp 4609 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
s 2241
= 7 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 5
= 112 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
all 5722
= 465 257
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 255 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
all 5733
spec 436 5 1430
spec 5734 1 5735
spec 434 112 5736
= 127 193
imp 5510 5738
imp 5512 5528
imp 5740 89
imp 5739 5741
imp 5742 89
imp 5743 89
imp 5495 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
spec 5747 1 1430
= 127 238
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 236 5755
imp 5756 89
= 605 257
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 255 5762
imp 5763 89
= 605 294
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 292 5769
imp 5770 89
imp 283 5771
= 605 308
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 307 5777
imp 5778 89
imp 303 5779
imp 5780 89
imp 5772 5781
imp 5782 89
imp 5764 5783
imp 1108 5784
all 5785
all 5786
= 169 1113
imp 5788 89
all 5789
imp 5790 89
+ 1118 17
= 127 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5791 5797
imp 5798 89
imp 5799 89
imp 5787 5800
imp 5801 89
imp 5802 89
imp 5757 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
spec 4607 17 1430
= 230 3251
imp 5810 89
all 5811
imp 5812 89
* 1 3251
+ 5814 0
= 112 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5813 5820
imp 5821 89
* 286 127
s 5823
= 285 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 6
= 465 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 283 5837
= 7 5824
imp 5839 89
all 5840
imp 5841 89
+ 5829 5
= 465 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
imp 303 5850
imp 5851 89
imp 5838 5852
imp 5853 89
imp 837 5854
imp 966 5855
all 5856
all 5857
imp 5858 5722
imp 5859 89
imp 5860 89
imp 5822 5861
imp 5862 89
spec 5806 5 1430
mp 5822 1430 1430
= 755 4198
imp 5866 89
all 5867
imp 5868 89
= 7 481
imp 5870 89
all 5871
imp 5872 89
* 1 481
+ 5874 5
= 605 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5873 5880
imp 5881 89
* 903 465
s 5883
= 285 5884
imp 5885 89
all 5886
imp 5887 89
* 1 5884
+ 5889 6
= 605 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5888 5895
imp 5896 89
imp 1007 5897
= 7 5884
imp 5899 89
all 5900
imp 5901 89
+ 5889 5
= 605 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5902 5908
imp 5909 89
imp 1009 5910
imp 5911 89
imp 5898 5912
imp 5913 89
imp 5882 5914
imp 5869 5915
* 286 605
s 5917
= 285 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 6
= 612 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
imp 283 5931
= 7 5918
imp 5933 89
all 5934
imp 5935 89
+ 5923 5
= 612 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5936 5942
imp 5943 89
imp 303 5944
imp 5945 89
imp 5932 5946
imp 5947 89
imp 621 5948
imp 5124 5949
all 5950
spec 5951 5 1430
spec 5916 1 5952
+ 612 1
= 5954 1052
imp 5955 89
all 5956
imp 5957 89
= 755 780
imp 5959 89
all 5960
imp 5961 89
+ 780 1
= 5963 5
imp 5964 89
all 5965
imp 5966 89
imp 5967 2135
imp 5962 5968
spec 2369 605 2370
spec 5969 863 5970
mp 966 5971 1430
spec 102 605 1430
mp 5958 5972 5973
mp 1056 5953 5974
mp 837 5975 1430
intro 5976
intro 5977
gen 5978
gen 5979
mp 5858 1430 5980
mp 5721 5981 1430
intro 5982
mp 5860 5865 5983
intro 5984
mp 5863 5864 5985
intro 5986
mp 5808 5809 5987
intro 5988
mp 4609 1430 5989
* 1060 17
s 5991
= 285 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 6
= 112 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
= 652 5992
imp 6006 89
all 6007
imp 6008 89
+ 5997 127
= 112 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
* 5073 112
s 6018
= 2158 6019
imp 6020 89
all 6021
imp 6022 89
* 1 6019
+ 6024 465
= 127 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
= 7 6019
imp 6033 89
all 6034
imp 6035 89
+ 6024 5
= 127 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6036 6042
imp 6043 89
imp 6044 5528
imp 6032 6045
* 5128 127
s 6047
= 169 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 17
= 465 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
= 7 6048
imp 6062 89
all 6063
imp 6064 89
+ 6053 5
= 465 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
imp 6073 104
imp 6061 6074
all 6075
= 169 481
imp 6077 89
all 6078
imp 6079 89
+ 5874 17
= 605 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 5882 104
imp 6088 6089
all 6090
all 6091
= 612 555
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 553 6097
imp 6098 89
= 612 707
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 706 6104
imp 6105 89
imp 6106 104
imp 6099 6107
all 6108
all 6109
all 6110
spec 720 17 1430
spec 6111 5 6112
spec 6092 651 6113
spec 6076 112 6114
spec 6046 193 6115
mp 6017 6116 1430
imp 5170 6005
= 7 5992
imp 6119 89
all 6120
imp 6121 89
+ 5997 5
= 112 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6122 6128
imp 6129 89
imp 5172 6130
imp 6131 89
imp 6118 6132
= 2158 653
imp 6134 89
all 6135
imp 6136 89
= 2175 863
imp 6138 89
all 6139
imp 6140 89
* 863 112
s 6142
= 7 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 5
= 127 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
= 285 6019
imp 6157 89
all 6158
imp 6159 89
+ 6024 6
= 127 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6160 6166
imp 6167 89
imp 5510 6168
imp 5512 6044
imp 6170 89
imp 6169 6171
imp 6172 89
imp 6156 6173
imp 6141 6174
imp 1056 5855
all 6176
spec 6177 127 1430
spec 6175 1 6178
spec 92 651 1430
mp 6137 6179 6180
mp 5721 6181 1430
mp 6118 1430 1430
intro 6183
intro 6184
mp 6133 6182 6185
intro 6186
dne 6187
mp 5170 6188 1430
mp 6005 6117 6189
intro 6190
mp 5696 1430 6191
spec 6046 1 6115
mp 6017 6193 1430
mp 6131 1430 1430
intro 6195
intro 6196
mp 6133 6182 6197
intro 6198
dne 6199
mp 5172 6200 1430
mp 6130 6194 6201
intro 6202
mp 5698 6192 6203
intro 6204
mp 5701 5990 6205
intro 6206
mp 5704 5750 6207
intro 6208
mp 5749 1430 6209
intro 6210
gen 6211
mp 5723 5737 6212
intro 6213
dne 6214
intro 6215
mp 886 1430 1430
intro 6217
intro 6218
mp 888 1430 6219
intro 6220
dne 6221
mp 886 6216 6222
intro 6223
mp 870 1430 1430
intro 6225
intro 6226
mp 888 1430 6227
intro 6228
dne 6229
mp 870 6224 6230
intro 6231
mp 889 1430 1430
intro 6233
intro 6234
mp 891 1430 6235
intro 6236
dne 6237
mp 889 6232 6238
intro 6239
mp 245 1430 1430
intro 6241
intro 6242
mp 891 1430 6243
intro 6244
dne 6245
mp 245 6240 6246
intro 6247
mp 892 6248 1430
mp 5707 1430 6249
intro 6250
gen 6251
mp 894 1430 6252
intro 6253
dne 6254
mp 5694 1430 6255
intro 6256
gen 6257
mp 897 1430 6258
intro 6259
dne 6260
intro 6261
gen 6262
gen 6263
mp 1022 5693 6264
intro 6265
= 652 3251
imp 6267 89
all 6268
imp 6269 89
+ 5814 127
= 112 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
= 7 3251
imp 6279 89
all 6280
imp 6281 89
+ 5814 5
= 112 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 5697
imp 6278 6291
= 169 3316
imp 6293 89
all 6294
imp 6295 89
* 1 3316
+ 6297 17
= 127 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6296 6303
imp 6304 89
= 7 3316
imp 6306 89
all 6307
imp 6308 89
+ 6297 5
= 127 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
imp 6317 104
imp 6305 6318
all 6319
= 605 555
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 553 6325
imp 6326 89
= 605 707
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 706 6332
imp 6333 89
imp 6334 104
imp 6327 6335
all 6336
all 6337
all 6338
spec 720 5 1430
spec 6339 1 6340
spec 718 0 6341
spec 6320 17 6342
spec 6292 0 6343
mp 948 6344 1430
mp 245 6345 1430
intro 6346
mp 948 1430 1430
intro 6348
intro 6349
mp 950 1430 6350
intro 6351
dne 6352
mp 948 6347 6353
intro 6354
mp 323 1430 1430
intro 6356
intro 6357
mp 950 1430 6358
intro 6359
dne 6360
mp 323 6355 6361
intro 6362
mp 951 1430 1430
intro 6364
intro 6365
mp 953 1430 6366
intro 6367
dne 6368
mp 951 6363 6369
intro 6370
mp 953 1430 6243
intro 6372
dne 6373
mp 245 6371 6374
intro 6375
mp 954 6376 1430
mp 2438 1430 6377
intro 6378
gen 6379
mp 956 1430 6380
intro 6381
dne 6382
mp 1328 1430 6383
intro 6384
gen 6385
mp 959 1430 6386
intro 6387
dne 6388
intro 6389
gen 6390
mp 962 6266 6391
intro 6392
imp 898 89
all 6394
imp 6395 89
imp 935 6396
all 6397
imp 960 89
all 6399
imp 6400 89
ind 935
spec 6399 0 1430
mp 335 6403 1430
intro 6404
mp 6401 6402 6405
imp 1087 89
all 6407
imp 6408 89
spec 6407 1 1430
imp 1009 1087
imp 996 6411
spec 901 5 1430
spec 6412 1 6413
mp 862 6414 1430
mp 303 6415 1430
mp 898 6410 6416
intro 6417
mp 6409 1430 6418
intro 6419
spec 6407 193 1430
= 904 1062
imp 6422 89
all 6423
imp 6424 89
+ 1067 399
= 17 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6425 6431
imp 6432 89
imp 6433 89
imp 1059 6434
imp 6435 89
imp 6436 89
imp 245 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 1007 6445
imp 996 6446
spec 931 5 1430
spec 6447 1 6448
mp 862 6449 1430
mp 283 6450 1430
mp 928 6421 6451
intro 6452
mp 6409 1430 6453
intro 6454
mp 303 6420 6455
intro 6456
dne 6457
mp 6409 1430 6458
intro 6459
gen 6460
mp 934 1430 6461
intro 6462
dne 6463
intro 6464
gen 6465
mp 6398 6406 6466
mp 936 6393 6467
intro 6468
+ 1060 1
= 6470 5075
imp 6471 89
all 6472
imp 6473 89
+ 5080 653
= 17 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6474 6480
imp 6481 89
imp 6482 89
imp 5072 6483
imp 6484 89
imp 6485 89
imp 245 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
= 7 478
imp 6495 89
all 6496
imp 6497 89
* 1 478
+ 6499 5
= 605 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6498 6505
imp 6506 89
imp 6507 264
imp 5069 6508
all 6509
all 6510
imp 6511 89
imp 6482 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 621 264
imp 5124 6520
all 6521
all 6522
imp 6523 89
imp 5143 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
= 813 782
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 779 6537
imp 6538 89
imp 6539 264
imp 773 6540
all 6541
all 6542
imp 6543 89
imp 769 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
all 6552
all 6553
spec 805 5 1430
spec 6554 1 6555
spec 803 399 6556
spec 6532 168 6557
+ 5073 1
= 6559 5130
imp 6560 89
all 6561
imp 6562 89
+ 5135 863
= 17 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
imp 5127 6572
imp 6573 89
imp 6574 89
imp 245 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
= 169 4348
imp 6584 89
all 6585
imp 6586 89
imp 6587 320
all 6588
all 6589
+ 5128 1
s 4198
* 6592 5
s 6593
= 6591 6594
imp 6595 89
all 6596
imp 6597 89
* 1 6594
+ 6599 1052
= 17 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6598 6605
imp 6606 89
imp 6607 89
imp 6590 6608
imp 6609 89
imp 6610 89
imp 245 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 5510 6482
= 2158 5075
imp 6621 89
all 6622
imp 6623 89
+ 5080 465
= 17 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6624 6630
imp 6631 89
imp 5512 6632
imp 6633 89
imp 6620 6634
imp 6635 89
= 112 238
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 236 6641
imp 6642 89
= 465 294
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 292 6648
imp 6649 89
imp 283 6650
= 465 308
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 307 6656
imp 6657 89
imp 303 6658
imp 6659 89
imp 6651 6660
imp 6661 89
imp 5730 6662
imp 5124 6663
all 6664
all 6665
= 112 6564
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6563 6671
imp 6672 89
imp 6673 89
imp 6666 6674
imp 6675 89
imp 6676 89
imp 6643 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
spec 6617 5 1430
spec 6680 1 1430
= 230 3316
imp 6685 89
all 6686
imp 6687 89
+ 6297 0
= 127 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6688 6694
imp 6695 89
= 230 863
imp 6697 89
all 6698
imp 6699 89
= 230 1052
imp 6701 89
all 6702
imp 6703 89
* 51 127
s 6705
= 7 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 5
= 465 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
imp 6719 6290
imp 6704 6720
spec 6510 0 1430
spec 6721 0 6722
spec 339 465 1430
mp 6700 6723 6724
mp 6696 6725 1430
mp 245 1430 6726
= 5 612
imp 6728 89
* 286 465
s 6730
= 285 6731
imp 6732 89
all 6733
imp 6734 89
* 1 6731
+ 6736 6
= 605 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6735 6742
imp 6743 89
= 3771 4198
imp 6745 89
all 6746
imp 6747 89
= 904 4273
imp 6749 89
all 6750
imp 6751 89
* 903 605
s 6753
= 7 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 5
= 612 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
* 903 127
s 6768
= 7 6769
imp 6770 89
all 6771
imp 6772 89
* 1 6769
+ 6774 5
= 465 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6773 6780
imp 6781 89
imp 6767 6782
imp 6752 6783
imp 789 6507
imp 6587 6785
all 6786
spec 6787 6 1430
spec 6784 193 6788
= 904 6
imp 6790 89
all 6791
imp 6792 89
imp 2135 6793
spec 175 6 1430
spec 6794 612 6795
mp 1108 6796 1430
mp 6748 6789 6797
imp 283 6744
= 7 6731
imp 6800 89
all 6801
imp 6802 89
+ 6736 5
= 605 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6803 6809
imp 6810 89
imp 303 6811
imp 6812 89
imp 6799 6813
= 755 813
imp 6815 89
all 6816
imp 6817 89
* 399 605
s 6819
= 7 6820
imp 6821 89
all 6822
imp 6823 89
* 1 6820
+ 6825 5
= 612 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6824 6831
imp 6832 89
= 285 6754
imp 6834 89
all 6835
imp 6836 89
+ 6759 6
= 612 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6837 6843
imp 6844 89
imp 1007 6845
imp 1009 6767
imp 6847 89
imp 6846 6848
imp 6849 89
imp 6833 6850
imp 6818 6851
* 286 612
s 6853
= 285 6854
imp 6855 89
all 6856
imp 6857 89
* 1 6854
+ 6859 6
= 780 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 6858 6865
imp 6866 89
imp 283 6867
= 7 6854
imp 6869 89
all 6870
imp 6871 89
+ 6859 5
= 780 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 303 6880
imp 6881 89
imp 6868 6882
imp 6883 89
imp 789 6884
imp 4194 6885
all 6886
spec 6887 5 1430
spec 6852 1 6888
mp 1108 6889 1430
all 6787
s 4265
= 169 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 823
all 6897
all 6898
= 755 4273
imp 6900 89
all 6901
imp 6902 89
imp 714 6833
imp 6903 6904
imp 6899 6905
s 4340
= 169 6907
imp 6908 89
all 6909
imp 6910 89
* 168 813
s 6912
= 7 6913
imp 6914 89
all 6915
imp 6916 89
* 1 6913
+ 6918 5
= 4190 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6917 6924
imp 6925 89
imp 6926 789
imp 6911 6927
all 6928
all 6929
imp 6507 789
imp 6587 6931
imp 6930 6932
all 6933
* 168 4190
s 6935
= 7 6936
imp 6937 89
all 6938
imp 6939 89
* 1 6936
+ 6941 5
= 4265 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6940 6947
imp 6948 89
imp 6949 822
imp 604 6950
all 6951
all 6952
imp 621 822
imp 830 6954
imp 6953 6955
all 6956
all 6957
* 168 4265
s 6959
= 7 6960
imp 6961 89
all 6962
imp 6963 89
* 1 6960
+ 6965 5
= 4340 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
= 4190 614
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 611 6978
imp 6979 89
imp 6973 6980
imp 604 6981
all 6982
all 6983
= 780 733
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 731 6989
imp 6990 89
imp 6991 6926
imp 830 6992
imp 6984 6993
all 6994
all 6995
all 6996
* 168 4340
s 6998
= 7 6999
imp 7000 89
all 7001
imp 7002 89
v n13
* 1 6999
+ 7005 5
= 7004 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7003 7011
imp 7012 89
imp 7013 621
imp 604 7014
all 7015
all 7016
imp 837 6949
imp 830 7018
imp 7017 7019
all 7020
all 7021
all 7022
all 7023
v n14
= 7025 815
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 812 7030
imp 7031 89
imp 7032 621
imp 604 7033
all 7034
all 7035
= 4340 614
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 611 7041
imp 7042 89
imp 837 7043
imp 830 7044
imp 7036 7045
all 7046
all 7047
all 7048
all 7049
all 7050
spec 846 465 1430
spec 7051 127 7052
spec 7024 112 7053
spec 6997 17 7054
spec 6958 1052 7055
spec 6934 5 7056
spec 6906 1 7057
mp 6891 7058 1430
mp 5069 7059 1430
mp 264 7060 1430
mp 6507 6890 7061
mp 6799 1430 1430
intro 7063
intro 7064
mp 6814 7062 7065
intro 7066
dne 7067
mp 283 7068 1430
mp 6744 6798 7069
intro 7070
mp 302 1430 7071
spec 6784 1 6788
mp 6748 7073 6797
mp 6812 1430 1430
intro 7075
intro 7076
mp 6814 7062 7077
intro 7078
dne 7079
mp 303 7080 1430
mp 6811 7074 7081
intro 7082
mp 316 7072 7083
intro 7084
intro 7085
= 25 780
imp 7087 89
all 7088
imp 7089 89
imp 2493 2135
imp 121 7091
spec 210 5 1430
spec 7092 612 7093
imp 2376 121
spec 217 5 1430
spec 7095 612 7096
mp 5069 7097 1430
mp 7090 7094 7098
mp 6729 7099 1430
mp 1108 7086 7100
mp 319 1430 7101
intro 7102
* 284 127
s 7104
= 3771 7105
imp 7106 89
all 7107
imp 7108 89
* 1 7105
+ 7110 168
= 465 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7109 7116
imp 7117 89
imp 1267 7118
= 169 7105
imp 7120 89
all 7121
imp 7122 89
+ 7110 17
= 465 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7123 7129
imp 7130 89
imp 1268 7131
imp 7132 89
imp 7119 7133
imp 7134 89
subst 277 5 612 1430 2953
= 266 813
imp 7137 89
all 7138
imp 7139 89
= 59 4190
imp 7141 89
all 7142
imp 7143 89
= 1 813
imp 276 7145
imp 7144 7146
all 7147
imp 7148 89
imp 7140 7149
imp 7150 89
s 4273
* 7152 127
s 7153
= 285 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 6
= 465 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
imp 7151 7167
imp 7151 89
= 7 7154
imp 7170 89
all 7171
imp 7172 89
+ 7159 5
= 465 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7173 7179
imp 7180 89
imp 7169 7181
imp 7182 89
imp 7168 7183
imp 7184 89
* 4198 112
s 7186
= 7 7187
imp 7188 89
all 7189
imp 7190 89
* 1 7187
+ 7192 5
= 127 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7191 7198
imp 7199 89
= 3691 7187
imp 7201 89
all 7202
imp 7203 89
+ 7192 612
= 127 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
+ 4198 1
* 4273 127
s 7214
= 7213 7215
imp 7216 89
all 7217
imp 7218 89
* 1 7215
+ 7220 780
= 465 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
= 7 7215
imp 7229 89
all 7230
imp 7231 89
+ 7220 5
= 465 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7232 7238
imp 7239 89
= 612 1
imp 7240 7241
imp 7228 7242
* 4348 465
s 7244
= 169 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 17
= 605 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
= 7 7245
imp 7259 89
all 7260
imp 7261 89
+ 7250 5
= 605 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
imp 7270 104
imp 7258 7271
all 7272
= 169 6820
imp 7274 89
all 7275
imp 7276 89
+ 6825 17
= 612 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 6833 104
imp 7285 7286
all 7287
all 7288
= 780 555
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 553 7294
imp 7295 89
= 780 707
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 706 7301
imp 7302 89
imp 7303 104
imp 7296 7304
all 7305
all 7306
all 7307
spec 720 112 1430
spec 7308 17 7309
spec 7289 612 7310
spec 7273 605 7311
spec 7243 1 7312
* 4198 465
s 7314
= 3691 7315
imp 7316 89
all 7317
imp 7318 89
* 1 7315
+ 7320 612
= 605 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
= 7213 4198
imp 7329 89
all 7330
imp 7331 89
+ 4273 1
= 7333 4273
imp 7334 89
all 7335
imp 7336 89
* 4273 605
s 7338
= 7 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 5
= 612 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 7352 7240
imp 7337 7353
spec 6787 612 1430
spec 7354 605 7355
spec 92 1052 1430
mp 7332 7356 7357
mp 7328 7358 1430
mp 7212 7313 7359
= 169 518
imp 7361 89
all 7362
imp 7363 89
* 1 518
+ 7365 17
= 465 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7364 7371
imp 7372 89
subst 7373 5 612 1430 1430
mp 7200 7360 7374
subst 7185 605 1 7375 1430
subst 7135 612 5 7136 7376
mp 319 1430 7377
intro 7378
mp 6729 7103 7379
intro 7380
dne 7381
intro 7382
intro 7383
gen 7384
gen 7385
mp 5072 1430 7386
mp 6482 7387 1430
intro 7388
mp 6485 6727 7389
intro 7390
mp 6488 6684 7391
intro 7392
mp 6682 6683 7393
intro 7394
intro 7395
intro 1430
mp 6620 1430 7397
mp 5510 1430 1430
intro 7399
dne 7400
intro 7401
mp 6633 7398 7402
intro 7403
mp 6636 7396 7404
intro 7405
mp 6511 1430 1430
intro 7407
intro 7408
mp 6513 1430 7409
intro 7410
dne 7411
mp 6511 7406 7412
intro 7413
mp 6482 1430 1430
intro 7415
intro 7416
mp 6513 1430 7417
intro 7418
dne 7419
mp 6482 7414 7420
intro 7421
mp 6514 7422 1430
mp 6619 1430 7423
intro 7424
gen 7425
mp 6516 1430 7426
intro 7427
dne 7428
mp 6583 1430 7429
intro 7430
gen 7431
mp 6519 6558 7432
intro 7433
dne 7434
intro 7435
mp 769 1430 1430
intro 7437
intro 7438
mp 852 1430 7439
intro 7440
dne 7441
mp 769 7436 7442
intro 7443
mp 850 1430 1430
intro 7445
intro 7446
mp 852 1430 7447
intro 7448
dne 7449
mp 850 7444 7450
intro 7451
mp 853 1430 1430
intro 7453
intro 7454
mp 855 1430 7455
intro 7456
dne 7457
mp 853 7452 7458
intro 7459
mp 855 1430 6243
intro 7461
dne 7462
mp 245 7460 7463
intro 7464
mp 856 7465 1430
mp 6494 1430 7466
intro 7467
gen 7468
mp 858 1430 7469
intro 7470
dne 7471
mp 5256 1430 7472
intro 7473
gen 7474
mp 861 1430 7475
intro 7476
dne 7477
intro 7478
intro 7479
gen 7480
gen 7481
mp 932 6469 7482
intro 7483
imp 6632 89
imp 5072 7485
imp 7486 89
imp 7487 89
imp 245 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 6632 6512
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
spec 6532 17 6557
= 2175 5130
imp 7505 89
all 7506
imp 7507 89
+ 5135 605
= 17 7509
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 7508 7514
imp 7515 89
imp 7516 89
imp 5127 7517
imp 7518 89
imp 7519 89
imp 245 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
= 3691 6594
imp 7529 89
all 7530
imp 7531 89
+ 6599 612
= 17 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
imp 7540 89
imp 6590 7541
imp 7542 89
imp 7543 89
imp 245 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
= 112 7509
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7508 7557
imp 7558 89
imp 7559 89
imp 6666 7560
imp 7561 89
imp 7562 89
imp 6643 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
spec 7550 5 1430
spec 7566 1 1430
mp 6632 7387 1430
intro 7571
mp 7487 6727 7572
intro 7573
mp 7490 7570 7574
intro 7575
mp 7568 7569 7576
intro 7577
intro 7578
mp 6620 1430 7402
mp 6633 7580 7397
intro 7581
mp 6636 7579 7582
intro 7583
mp 7497 1430 7409
intro 7585
dne 7586
mp 6511 7584 7587
intro 7588
mp 6632 1430 1430
intro 7590
intro 7591
mp 7497 1430 7592
intro 7593
dne 7594
mp 6632 7589 7595
intro 7596
mp 7498 7597 1430
mp 7552 1430 7598
intro 7599
gen 7600
mp 7500 1430 7601
intro 7602
dne 7603
mp 7528 1430 7604
intro 7605
gen 7606
mp 7503 7504 7607
intro 7608
dne 7609
intro 7610
mp 769 7611 7442
intro 7612
mp 850 7613 7450
intro 7614
mp 853 7615 7458
intro 7616
mp 245 7617 7463
intro 7618
mp 856 7619 1430
mp 7496 1430 7620
intro 7621
gen 7622
mp 858 1430 7623
intro 7624
dne 7625
mp 5370 1430 7626
intro 7627
gen 7628
mp 861 1430 7629
intro 7630
dne 7631
intro 7632
intro 7633
gen 7634
gen 7635
mp 902 7484 7636
intro 7637
* 399 612
s 7639
= 7 7640
imp 7641 89
all 7642
imp 7643 89
* 1 7640
+ 7645 5
= 780 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7644 7651
imp 7652 89
imp 7653 89
all 7654
imp 822 89
all 7656
imp 7657 89
= 4190 257
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 255 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
all 7668
spec 436 605 1430
spec 7669 465 7670
spec 7658 5 7671
= 169 7640
imp 7673 89
all 7674
imp 7675 89
+ 7645 17
= 780 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
* 651 780
s 7685
= 7 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 5
= 813 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
* 651 605
s 7700
= 169 7701
imp 7702 89
all 7703
imp 7704 89
* 1 7701
+ 7706 17
= 612 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
= 7 7701
imp 7715 89
all 7716
imp 7717 89
+ 7706 5
= 612 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
imp 7726 104
imp 7714 7727
* 653 612
s 7729
= 169 7730
imp 7731 89
all 7732
imp 7733 89
* 1 7730
+ 7735 17
= 780 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7734 7741
imp 7742 89
= 7 7730
imp 7744 89
all 7745
imp 7746 89
+ 7735 5
= 780 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7747 7753
imp 7754 89
imp 7755 104
imp 7743 7756
all 7757
* 399 780
s 7759
= 169 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 17
= 813 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
= 7 7760
imp 7774 89
all 7775
imp 7776 89
+ 7765 5
= 813 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7777 7783
imp 7784 89
imp 7785 104
imp 7773 7786
all 7787
all 7788
= 4190 555
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 553 7794
imp 7795 89
= 4190 707
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 706 7801
imp 7802 89
imp 7803 104
imp 7796 7804
all 7805
all 7806
all 7807
spec 720 465 1430
spec 7808 127 7809
spec 7789 17 7810
spec 7758 1 7811
spec 7728 5 7812
= 652 465
imp 7814 89
all 7815
imp 7816 89
imp 7699 7726
imp 7817 7818
imp 773 6927
all 7820
spec 7821 17 1430
spec 7819 1 7822
mp 2892 7823 1430
mp 7653 7824 1430
mp 5882 7813 7825
mp 6088 7826 1430
subst 7699 1 5 7827 1430
mp 7684 1430 7828
intro 7829
gen 7830
mp 7655 7672 7831
intro 7832
dne 7833
intro 7834
intro 7835
intro 7836
gen 7837
gen 7838
gen 7839
gen 7840
gen 7841
gen 7842
gen 7843
mp 847 7638 7844
intro 7845
imp 464 384
imp 348 7847
all 7848
+ 465 17
+ 7850 1
= 7851 5
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7849 7856
imp 7857 89
imp 7858 89
imp 348 7859
imp 7860 89
imp 7861 89
all 7862
+ 605 112
+ 7864 1
= 7865 5
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 387 7870
imp 7871 89
imp 7872 89
imp 348 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
spec 397 113 1430
spec 7878 5 7879
imp 822 264
imp 966 7881
all 7882
all 7883
imp 7884 89
imp 1034 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 789 740
imp 773 7894
all 7895
all 7896
imp 7897 89
all 7898
= 8 465
imp 7900 89
all 7901
imp 7902 89
imp 7903 384
imp 348 7904
all 7905
= 2725 5
imp 7907 89
all 7908
imp 7909 89
imp 822 740
imp 966 7911
all 7912
all 7913
imp 7914 89
all 7915
imp 7916 89
imp 7910 7917
imp 7906 7918
imp 348 7919
= 5954 5
imp 7921 89
all 7922
imp 7923 89
imp 6926 740
imp 604 7925
all 7926
all 7927
imp 7928 89
all 7929
imp 7930 89
imp 7924 7931
imp 387 7932
imp 348 7933
all 7934
= 4265 614
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 611 7940
imp 7941 89
imp 7942 740
imp 604 7943
all 7944
all 7945
imp 7946 89
all 7947
imp 7948 89
imp 5967 7949
imp 387 7950
imp 348 7951
all 7952
all 7953
spec 753 127 1430
spec 7954 112 7955
spec 7935 17 7956
spec 7920 1 7957
mp 348 7958 1430
mp 7849 7959 1430
= 2615 7850
imp 7961 89
all 7962
imp 7963 89
= 2725 7864
imp 7965 89
all 7966
imp 7967 89
imp 7869 7910
imp 7968 7969
= 5954 17
imp 7971 89
all 7972
imp 7973 89
imp 108 7924
imp 7974 7975
all 7976
+ 127 5
spec 125 127 1430
spec 7977 7978 7979
spec 7970 1 7980
= 7978 7978
spec 7962 5 1430
refl 7978
law 7984
mp 7982 7983 7985
intro 7986
mp 7964 7981 7987
mp 7855 7988 1430
mp 3048 7960 7989
imp 6926 264
imp 1108 7991
all 7992
all 7993
imp 7994 89
imp 4571 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
s 3381
= 652 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 127
= 5 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
= 127 6500
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 6498 8022
imp 8023 89
= 112 6500
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 6498 8029
imp 8030 89
imp 8024 8031
imp 966 8032
all 8033
all 8034
imp 8035 89
imp 8017 8036
imp 8037 89
imp 8038 89
all 8039
imp 7903 274
imp 348 8041
all 8042
= 8 605
imp 8044 89
all 8045
imp 8046 89
imp 8047 590
imp 348 8048
all 8049
* 863 127
s 8051
= 169 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 17
= 5 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
= 465 614
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 611 8070
imp 8071 89
imp 8072 628
imp 1108 8073
all 8074
all 8075
imp 8076 89
imp 8065 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 380 8082
imp 8050 8083
imp 586 8084
imp 380 469
imp 348 8086
all 8087
= 5 6081
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 6080 8093
imp 8094 89
= 605 782
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 779 8100
imp 8101 89
= 112 782
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 779 8107
imp 8108 89
imp 8102 8109
imp 604 8110
all 8111
all 8112
imp 8113 89
imp 8095 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 464 8119
imp 8088 8120
imp 460 8121
all 8122
spec 644 1 1430
spec 643 5 8124
spec 8123 112 8125
spec 8085 17 8126
mp 344 8127 1430
mp 8043 8128 1430
= 7865 17
imp 8130 89
all 8131
imp 8132 89
= 113 7864
imp 8134 89
all 8135
imp 8136 89
+ 612 127
= 128 8138
imp 8139 89
all 8140
imp 8141 89
+ 8138 1
= 8143 5
imp 8144 89
all 8145
imp 8146 89
imp 8147 725
imp 8142 8148
spec 3051 7850 3052
spec 8149 5 8150
+ 17 465
= 8152 7850
spec 8135 465 1430
+ 1 112
= 113 8155
spec 15 17 1430
spec 8156 465 8157
mp 8153 8154 8158
intro 8159
mp 8137 8151 8160
mp 8133 8161 1430
mp 117 8129 8162
= 2175 1845
imp 8164 89
all 8165
imp 8166 89
+ 1850 605
= 17 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 6949 264
imp 1840 8176
all 8177
all 8178
imp 8179 89
imp 8175 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
spec 8186 1 1430
imp 822 8031
imp 966 8190
all 8191
all 8192
imp 8193 89
imp 8017 8194
imp 8195 89
spec 7998 17 1430
mp 8017 1430 1430
= 465 6826
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 6824 8203
imp 8204 89
= 127 6826
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 6824 8210
imp 8211 89
imp 8205 8212
imp 5962 8213
= 465 782
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 779 8219
imp 8220 89
imp 8102 8221
imp 1840 8222
all 8223
spec 8224 5 1430
spec 8214 1 8225
mp 966 8226 1430
* 399 813
s 8228
= 7 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 5
= 4190 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
imp 8242 8205
imp 5962 8243
imp 6949 8102
imp 1840 8245
all 8246
spec 8247 5 1430
spec 8244 1 8248
mp 966 8249 1430
mp 822 8250 1430
mp 8024 8227 8251
intro 8252
intro 8253
gen 8254
gen 8255
mp 8193 8198 8256
intro 8257
mp 8196 8197 8258
intro 8259
mp 8000 8189 8260
intro 8261
intro 8262
mp 8035 1430 1430
intro 8264
intro 8265
mp 8037 1430 8266
intro 8267
dne 8268
mp 8035 8263 8269
intro 8270
intro 8198
intro 8272
mp 8037 1430 8273
intro 8274
dne 8275
mp 8017 8271 8276
intro 8277
mp 8038 8278 1430
mp 8188 1430 8279
intro 8280
gen 8281
mp 8040 8163 8282
intro 8283
dne 8284
mp 8003 1430 8285
intro 8286
gen 8287
mp 7899 7990 8288
intro 8289
dne 8290
intro 8291
mp 7855 1430 1430
intro 8293
intro 8294
mp 7857 1430 8295
intro 8296
dne 8297
mp 7855 8292 8298
intro 8299
mp 7849 1430 1430
intro 8301
intro 8302
mp 7857 1430 8303
intro 8304
dne 8305
mp 7849 8300 8306
intro 8307
mp 7858 1430 1430
intro 8309
intro 8310
mp 7860 1430 8311
intro 8312
dne 8313
mp 7858 8308 8314
intro 8315
mp 348 1430 1430
intro 8317
intro 8318
mp 7860 1430 8319
intro 8320
dne 8321
mp 348 8316 8322
intro 8323
mp 7861 8324 1430
mp 7893 1430 8325
intro 8326
gen 8327
mp 7863 7880 8328
intro 8329
dne 8330
gen 8331
gen 8332
gen 8333
gen 8334
mp 806 7846 8335
intro 8336
= 169 127
imp 8338 89
all 8339
imp 8340 89
imp 789 8031
imp 8341 8342
all 8343
all 8344
imp 8345 89
all 8346
imp 8347 89
imp 380 8348
all 8349
spec 8349 5 1430
mp 2591 8351 2641
intro 8352
= 169 651
imp 8354 89
all 8355
imp 8356 89
imp 8357 8342
all 8358
all 8359
imp 8360 89
all 8361
imp 8362 89
imp 516 8363
imp 8349 8364
all 8365
= 2 17
imp 8367 89
all 8368
imp 8369 89
imp 249 741
all 8371
all 8372
imp 8373 89
all 8374
imp 8375 89
imp 8370 8376
ind 8349
= 0 257
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 255 8383
imp 8384 89
imp 6507 8385
imp 249 8386
all 8387
all 8388
spec 8374 0 1430
= 755 0
imp 8391 89
all 8392
imp 8393 89
imp 97 2135
imp 8394 8395
spec 2369 0 2370
spec 8396 5 8397
mp 249 8398 1430
spec 97 5 1430
mp 8370 8399 8400
mp 3179 3180 8401
intro 8402
dne 8403
intro 8404
intro 8405
gen 8406
gen 8407
mp 8389 8390 8408
intro 8409
intro 8410
mp 8377 8378 8411
mp 380 1430 1430
= 169 653
imp 8414 89
all 8415
imp 8416 89
imp 822 628
imp 8417 8418
all 8419
all 8420
imp 8421 89
all 8422
imp 8423 89
imp 6833 89
all 8425
imp 789 89
all 8427
imp 8428 89
= 813 257
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 255 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
all 8439
spec 436 465 1430
spec 8440 127 8441
spec 8429 5 8442
imp 6926 8109
imp 867 8444
all 8445
all 8446
imp 8447 89
all 8448
imp 8449 89
* 651 465
s 8451
= 169 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 17
= 5 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
imp 8221 8109
imp 773 8466
all 8467
all 8468
imp 8469 89
imp 8465 8470
imp 8471 89
imp 8472 89
all 8473
= 230 465
imp 8475 89
all 8476
imp 8477 89
imp 7903 5163
imp 348 8479
all 8480
* 653 605
s 8482
= 169 8483
imp 8484 89
all 8485
imp 8486 89
* 1 8483
+ 8488 17
= 5 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 8487 8494
imp 8495 89
= 605 815
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 812 8501
imp 8502 89
= 112 815
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 812 8508
imp 8509 89
imp 8503 8510
imp 966 8511
all 8512
all 8513
imp 8514 89
imp 8496 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 7903 8520
imp 8481 8521
imp 8478 8522
= 230 605
imp 8524 89
all 8525
imp 8526 89
imp 380 5503
imp 348 8528
all 8529
= 5 7677
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 7676 8535
imp 8536 89
= 612 6919
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 6917 8542
imp 8543 89
= 112 6919
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 6917 8549
imp 8550 89
imp 8544 8551
imp 604 8552
all 8553
all 8554
imp 8555 89
imp 8537 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8047 8561
imp 8530 8562
imp 8527 8563
all 8564
= 780 614
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 611 8570
imp 8571 89
imp 8572 628
imp 604 8573
all 8574
all 8575
imp 8576 89
imp 600 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 380 8582
imp 593 8583
imp 586 8584
all 8585
all 8586
spec 644 5 1430
spec 8587 112 8588
spec 8565 17 8589
spec 8523 1 8590
mp 460 8591 1430
= 8 612
imp 8593 89
all 8594
imp 8595 89
imp 8596 5163
imp 348 8597
spec 8598 1 1430
mp 348 8599 1430
= 128 605
imp 8601 89
all 8602
imp 8603 89
= 25 465
imp 8605 89
all 8606
imp 8607 89
imp 3048 108
imp 8608 8609
spec 125 1 1430
spec 124 112 8611
spec 8610 465 8612
mp 464 8613 1430
mp 8604 8614 1430
mp 8047 8600 8615
intro 8616
intro 8617
gen 8618
mp 472 8592 8619
= 5954 127
imp 8621 89
all 8622
imp 8623 89
imp 5967 108
imp 7090 8625
spec 124 605 8611
spec 8626 112 8627
* 651 612
s 8629
= 7 8630
imp 8631 89
all 8632
imp 8633 89
* 1 8630
+ 8635 5
= 780 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8634 8641
imp 8642 89
= 8 780
imp 8644 89
all 8645
imp 8646 89
imp 8643 8647
= 8 813
imp 8649 89
all 8650
imp 8651 89
imp 822 8652
all 8653
= 8 4190
imp 8655 89
all 8656
imp 8657 89
imp 7665 8658
all 8659
all 8660
spec 649 605 1430
spec 8661 465 8662
spec 8654 17 8663
spec 8648 1 8664
mp 6833 8665 1430
mp 8596 8628 8666
mp 8624 8667 1430
mp 464 8620 8668
imp 6949 8510
imp 1056 8670
all 8671
all 8672
imp 8673 89
all 8674
imp 8675 89
spec 8674 1 1430
= 5 465
imp 8678 89
= 755 612
imp 8680 89
all 8681
imp 8682 89
= 605 7778
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 7777 8688
imp 8689 89
= 127 7778
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 7777 8695
imp 8696 89
imp 8690 8697
imp 8683 8698
= 465 6919
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 6917 8704
imp 8705 89
imp 8544 8706
imp 1108 8707
all 8708
spec 8709 5 1430
spec 8699 1 8710
mp 773 8711 1430
* 399 4190
s 8713
= 7 8714
imp 8715 89
all 8716
imp 8717 89
* 1 8714
+ 8719 5
= 4265 8720
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8718 8725
imp 8726 89
imp 8727 8690
imp 8683 8728
imp 6973 8544
imp 1108 8730
all 8731
spec 8732 5 1430
spec 8729 1 8733
mp 773 8734 1430
mp 6926 8735 1430
mp 8221 8712 8736
intro 8737
= 25 605
imp 8739 89
all 8740
imp 8741 89
spec 7092 465 7093
spec 7095 465 7096
mp 867 8744 1430
mp 8742 8743 8745
mp 8679 8746 1430
mp 773 8738 8747
mp 8109 1430 8748
intro 8749
* 6 780
s 8751
= 169 8752
imp 8753 89
all 8754
imp 8755 89
* 1 8752
+ 8757 17
= 127 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8756 8763
imp 8764 89
subst 277 5 465 1430 2953
* 863 813
s 8767
= 7 8768
imp 8769 89
all 8770
imp 8771 89
* 1 8768
+ 8773 5
= 4190 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8772 8779
imp 8780 89
* 1052 780
s 8782
= 7 8783
imp 8784 89
all 8785
imp 8786 89
* 1 8783
+ 8788 5
= 127 8789
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8787 8794
imp 8795 89
= 652 8768
imp 8797 89
all 8798
imp 8799 89
+ 8773 127
= 4190 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8800 8806
imp 8807 89
* 1052 4190
s 8809
= 2158 8810
imp 8811 89
all 8812
imp 8813 89
* 1 8810
+ 8815 465
= 4265 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8814 8821
imp 8822 89
= 7 8810
imp 8824 89
all 8825
imp 8826 89
+ 8815 5
= 4265 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8827 8833
imp 8834 89
imp 8835 5528
imp 8823 8836
* 4198 4265
s 8838
= 169 8839
imp 8840 89
all 8841
imp 8842 89
* 1 8839
+ 8844 17
= 4340 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8843 8850
imp 8851 89
= 7 8839
imp 8853 89
all 8854
imp 8855 89
+ 8844 5
= 4340 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 104
imp 8852 8865
all 8866
* 399 4340
s 8868
= 169 8869
imp 8870 89
all 8871
imp 8872 89
* 1 8869
+ 8874 17
= 7004 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8873 8880
imp 8881 89
= 7 8869
imp 8883 89
all 8884
imp 8885 89
+ 8874 5
= 7004 8887
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
imp 8886 8892
imp 8893 89
imp 8894 104
imp 8882 8895
all 8896
all 8897
= 7025 555
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 553 8903
imp 8904 89
= 7025 707
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 706 8910
imp 8911 89
imp 8912 104
imp 8905 8913
all 8914
all 8915
all 8916
spec 720 813 1430
spec 8917 780 8918
spec 8898 465 8919
spec 8867 112 8920
spec 8837 1 8921
mp 8808 8922 1430
mp 8781 8923 1430
subst 8796 112 1 8924 1430
intro 8925
* 6 4190
s 8927
= 169 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 17
= 4265 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
refl 465
law 8942
subst 5504 465 5 8766 8943
subst 8941 5 465 8944 1430
mp 8781 8926 8945
subst 8765 465 5 8766 8946
mp 8109 1430 8947
intro 8948
mp 8679 8750 8949
intro 8950
dne 8951
intro 8952
intro 8953
gen 8954
gen 8955
mp 8447 8677 8956
intro 8957
intro 8958
mp 8469 1430 1430
intro 8960
intro 8961
mp 8471 1430 8962
intro 8963
dne 8964
mp 8469 8959 8965
intro 8966
mp 8465 1430 1430
intro 8968
intro 8969
mp 8471 1430 8970
intro 8971
dne 8972
mp 8465 8967 8973
intro 8974
mp 8472 8975 1430
mp 8676 1430 8976
intro 8977
gen 8978
mp 8474 8669 8979
intro 8980
dne 8981
mp 8450 1430 8982
intro 8983
gen 8984
mp 8426 8443 8985
intro 8986
dne 8987
mp 8424 1430 8988
intro 8989
gen 8990
mp 8347 8413 8991
intro 8992
dne 8993
intro 8994
imp 186 108
imp 3894 8996
spec 124 193 8611
spec 8997 17 8998
spec 102 1 1430
mp 102 8999 9000
mp 516 9001 1430
mp 380 8995 9002
intro 9003
intro 9004
gen 9005
mp 8366 8412 9006
mp 8350 8353 9007
intro 9008
intro 9009
intro 9010
gen 9011
gen 9012
gen 9013
gen 9014
mp 754 8337 9015
intro 9016
+ 563 5
= 9018 465
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 706 9023
imp 9024 89
+ 563 17
= 9026 465
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 553 9031
imp 9032 89
= 755 8452
imp 9034 89
all 9035
imp 9036 89
* 8452 1
+ 9038 112
= 9039 605
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9037 9044
imp 9045 89
= 7 8452
imp 9047 89
all 9048
imp 9049 89
+ 9038 5
= 9051 605
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9050 9056
imp 9057 89
imp 9058 2492
imp 9046 9059
* 8483 1
+ 9061 17
= 9062 612
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 8487 9067
imp 9068 89
= 7 8483
imp 9070 89
all 9071
imp 9072 89
+ 9061 5
= 9074 612
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9073 9079
imp 9080 89
imp 9081 104
imp 9069 9082
all 9083
= 677 780
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 676 9089
imp 9090 89
= 405 780
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 403 9096
imp 9097 89
imp 9098 104
imp 9091 9099
all 9100
all 9101
spec 696 127 1430
spec 9102 250 9103
spec 9084 5 9104
spec 9060 1 9105
+ 8457 5
= 605 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9050 9112
imp 9113 89
imp 9114 9058
* 607 1
+ 9116 5
= 9117 612
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 611 9122
imp 9123 89
imp 621 9124
all 9125
= 780 257
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
imp 255 9131
imp 9132 89
= 419 780
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 255 9138
imp 9139 89
imp 9133 9140
all 9141
all 9142
spec 701 127 1430
spec 9143 112 9144
spec 9126 17 9145
spec 9115 5 9146
mp 562 9147 1430
mp 9033 9106 9148
spec 9115 1 9146
mp 714 9150 1430
mp 9025 9149 9151
intro 9152
intro 9153
gen 9154
gen 9155
gen 9156
gen 9157
gen 9158
mp 721 9017 9159
intro 9160
mp 255 1430 1430
intro 9162
intro 9163
mp 263 1430 9164
intro 9165
dne 9166
mp 255 1430 9167
mp 261 1430 1430
intro 9169
intro 9170
mp 263 1430 9171
intro 9172
dne 9173
spec 9028 1 1430
* 521 5
+ 9176 17
= 9177 1
refl 127
law 9179
subst 5164 127 257 1430 9180
= 9177 42
= 563 554
spec 66 251 1430
spec 9183 1 9184
refl 419
law 9186
subst 9182 418 256 9185 9187
subst 9178 257 127 9181 9188
mp 420 9175 9189
intro 9190
mp 9030 1430 9191
intro 9192
gen 9193
mp 260 9174 9194
intro 9195
dne 9196
mp 423 9168 9197
intro 9198
intro 9199
gen 9200
gen 9201
gen 9202
gen 9203
mp 702 9161 9204
intro 9205
imp 663 89
all 9207
+ 658 17
= 659 9209
= 3629 8155
= 127 112
imp 9211 9212
= 4977 13
= 465 5
imp 9214 9215
all 9216
spec 46 112 1430
spec 9217 17 9218
spec 9213 658 9219
+ 2241 127
= 9221 1
= 605 1
* 653 1
+ 9224 112
+ 2241 112
= 9225 9226
imp 380 2492
imp 121 9228
spec 214 5 1430
spec 9229 1 9230
= 755 653
imp 9232 89
all 9233
imp 9234 89
= 652 863
imp 9236 89
all 9237
imp 9238 89
+ 970 112
= 9240 605
+ 9224 127
= 9242 605
imp 9243 204
imp 9241 9244
imp 9239 9245
= 2158 1052
imp 9247 89
all 9248
imp 9249 89
+ 1112 127
= 9251 612
* 863 1
+ 9253 465
= 9254 612
imp 9255 204
imp 9252 9256
imp 9250 9257
all 9258
= 2175 4198
imp 9260 89
all 9261
imp 9262 89
+ 1844 465
= 9264 780
* 1052 1
+ 9266 17
= 9267 780
imp 9268 204
imp 9265 9269
imp 9263 9270
all 9271
all 9272
= 652 4273
imp 9274 89
all 9275
imp 9276 89
+ 4199 112
= 9278 813
* 4198 1
+ 9280 17
= 9281 813
imp 9282 204
imp 9279 9283
imp 9277 9284
all 9285
all 9286
all 9287
= 659 4190
= 662 4190
imp 9290 204
imp 9289 9291
imp 657 9292
all 9293
all 9294
all 9295
all 9296
spec 671 465 1430
spec 9297 127 9298
spec 9288 17 9299
spec 9273 112 9300
spec 9259 1 9301
spec 9246 5 9302
mp 9235 9303 1430
mp 663 9304 1430
mp 660 9305 1430
mp 108 9231 9306
= 2158 863
imp 9308 89
all 9309
imp 9310 89
= 9221 605
= 9225 605
imp 9313 380
imp 9312 9314
imp 9311 9315
= 2175 1052
imp 9317 89
all 9318
imp 9319 89
+ 1112 465
= 9321 612
+ 9253 127
= 9323 612
imp 9324 204
imp 9322 9325
imp 9320 9326
all 9327
= 3691 4198
imp 9329 89
all 9330
imp 9331 89
+ 1844 605
= 9333 780
imp 9334 9269
imp 9332 9335
all 9336
all 9337
spec 9288 112 9299
spec 9338 17 9339
spec 9328 5 9340
spec 9316 1 9341
mp 657 9342 1430
mp 660 9343 1430
mp 663 9344 1430
mp 204 9307 9345
subst 277 5 1 9346 2953
subst 1090 1 5 9347 2500
refl 9209
law 9349
subst 9227 5 1 9348 9350
= 1 9240
refl 662
law 9353
subst 9352 662 465 1430 9354
subst 9223 662 9209 9351 9355
subst 9222 465 9209 9356 1430
mp 9210 9220 9357
mp 5527 1430 9358
intro 9359
gen 9360
mp 9208 1430 9361
intro 9362
dne 9363
mp 37 1430 9364
intro 9365
gen 9366
mp 680 1430 9367
intro 9368
dne 9369
intro 9370
mp 688 1430 1430
intro 9372
intro 9373
mp 690 1430 9374
intro 9375
dne 9376
mp 688 9371 9377
intro 9378
mp 403 1430 1430
intro 9380
intro 9381
mp 690 1430 9382
intro 9383
dne 9384
mp 403 9379 9385
intro 9386
mp 691 9387 1430
intro 9388
mp 681 1430 1430
intro 9390
intro 9391
mp 683 1430 9392
intro 9393
dne 9394
mp 681 9389 9395
intro 9396
mp 676 1430 1430
intro 9398
intro 9399
mp 683 1430 9400
intro 9401
dne 9402
mp 676 9397 9403
intro 9404
mp 684 9405 1430
intro 9406
intro 9407
gen 9408
gen 9409
gen 9410
gen 9411
mp 697 9206 9412
intro 9413
s 9221
+ 9415 1
= 9416 9221
imp 9417 89
all 9418
imp 9419 89
spec 181 659 1430
+ 9240 1
= 9422 9221
imp 9423 89
all 9424
imp 9425 89
= 9416 9240
imp 9427 89
all 9428
imp 9429 89
+ 6142 465
s 9431
+ 9432 1
+ 2254 127
= 9433 9434
imp 9435 89
all 9436
imp 9437 89
+ 9434 1
= 9439 5
imp 9440 89
all 9441
imp 9442 89
= 9433 5
imp 9444 89
all 9445
imp 9446 89
imp 9443 9447
imp 9438 9448
* 1052 127
+ 9450 605
s 9451
+ 9452 1
= 9453 17
imp 9454 89
all 9455
imp 9456 89
= 9453 5
imp 9458 89
all 9459
imp 9460 89
imp 108 9461
imp 9457 9462
all 9463
s 659
spec 125 9465 1430
spec 9464 662 9466
spec 9449 659 9467
+ 2241 653
+ 9469 1
= 9470 9240
imp 9471 89
all 9472
imp 9473 89
= 9416 9469
imp 9475 89
all 9476
imp 9477 89
+ 6142 863
= 9433 9479
imp 9480 89
all 9481
imp 9482 89
+ 9479 1
= 9484 5
imp 9485 89
all 9486
imp 9487 89
imp 9488 9447
imp 9483 9489
+ 658 651
spec 9464 9491 9466
spec 9490 662 9492
+ 2241 651
+ 9494 1
= 9495 9469
imp 9496 89
all 9497
imp 9498 89
= 9416 9494
imp 9500 89
all 9501
imp 9502 89
+ 6142 653
= 9433 9504
imp 9505 89
all 9506
imp 9507 89
+ 9504 1
= 9509 5
imp 9510 89
all 9511
imp 9512 89
imp 9513 9447
imp 9508 9514
+ 658 399
spec 9464 9516 9466
spec 9515 9491 9517
= 9465 9516
= 9415 1
imp 9520 9447
spec 110 9465 1430
spec 9521 9516 9522
= 1 9494
addS 658 112
law 9525
refl 9516
law 9527
subst 9524 9516 9465 9526 9528
mp 9519 9523 9529
mp 9503 9518 9530
= 2242 2241
imp 9532 89
all 9533
imp 9534 89
+ 6142 1
= 9536 6142
imp 9537 89
all 9538
imp 9539 89
+ 6142 5
= 9509 9541
imp 9542 89
all 9543
imp 9544 89
imp 2172 9545
imp 9540 9546
+ 9450 1
= 9548 9450
imp 9549 89
all 9550
imp 9551 89
+ 9450 17
+ 9553 1
+ 9450 5
= 9554 9555
imp 9556 89
all 9557
imp 9558 89
imp 108 9559
imp 9552 9560
all 9561
+ 7314 1
= 9563 112
imp 9564 89
all 9565
imp 9566 89
+ 7314 17
+ 9568 1
= 9569 135
imp 9570 89
all 9571
imp 9572 89
imp 108 9573
imp 9567 9574
all 9575
all 9576
spec 144 658 1430
spec 9577 658 9578
spec 9562 399 9579
spec 9547 651 9580
spec 92 658 1430
mp 9535 9581 9582
mp 657 9583 1430
mp 9499 9531 9584
mp 9478 9493 9585
+ 970 1
= 9587 9240
imp 9588 89
all 9589
imp 9590 89
= 9470 970
imp 9592 89
all 9593
imp 9594 89
= 9484 2254
imp 9596 89
all 9597
imp 9598 89
= 2255 5
imp 9600 89
all 9601
imp 9602 89
imp 9603 9488
imp 9599 9604
+ 9450 1052
+ 9606 1
= 9607 17
imp 9608 89
all 9609
imp 9610 89
= 9607 5
imp 9612 89
all 9613
imp 9614 89
imp 108 9615
imp 9611 9616
all 9617
spec 125 9491 1430
spec 9618 661 9619
spec 9605 662 9620
* 653 168
+ 9622 1
= 9623 970
imp 9624 89
all 9625
imp 9626 89
= 9470 9622
imp 9628 89
all 9629
imp 9630 89
* 863 399
= 9484 9632
imp 9633 89
all 9634
imp 9635 89
+ 9632 1
= 9637 5
imp 9638 89
all 9639
imp 9640 89
imp 9641 9488
imp 9636 9642
* 651 6
spec 9618 9644 9619
spec 9643 661 9645
= 9491 9644
= 9469 1
imp 9648 9488
spec 110 9491 1430
spec 9649 9644 9650
= 1 9622
mulS 651 5
law 9653
refl 9644
law 9655
subst 9652 9644 9491 9654 9656
mp 9647 9651 9657
mp 9631 9646 9658
= 9637 1112
imp 9660 89
all 9661
imp 9662 89
imp 2135 9663
imp 6141 9664
= 3691 1052
imp 9666 89
all 9667
imp 9668 89
= 3697 1844
imp 9670 89
all 9671
imp 9672 89
imp 108 9673
imp 9669 9674
all 9675
= 7213 112
imp 9677 89
all 9678
imp 9679 89
* 4198 17
+ 9681 1
= 9682 148
imp 9683 89
all 9684
imp 9685 89
imp 108 9686
imp 9680 9687
all 9688
all 9689
spec 157 651 1430
spec 9690 651 9691
spec 9676 6 9692
spec 9665 1 9693
mp 6137 9694 6180
mp 186 9695 1430
mp 9627 9659 9696
mp 9595 9621 9697
= 662 662
spec 9589 17 1430
mp 9699 9700 9354
intro 9701
mp 9591 9698 9702
mp 9474 9586 9703
mp 9430 9468 9704
= 662 659
= 9240 1
imp 9707 9443
spec 110 662 1430
spec 9708 659 9709
= 1 9221
refl 659
law 9712
subst 9711 659 465 1430 9713
subst 9707 465 659 9714 1430
mp 9706 9710 9715
mp 9426 9705 9716
mp 9420 9421 9717
intro 9718
imp 204 89
spec 224 1 1430
spec 223 5 9721
mp 9720 9722 1430
mp 186 9719 9723
intro 9724
dne 9725
intro 9726
intro 9727
intro 9728
gen 9729
gen 9730
gen 9731
gen 9732
gen 9733
gen 9734
mp 672 9414 9735
intro 9736
+ 5 256
= 9738 127
spec 8606 256 1430
* 5 521
+ 17 9741
= 9742 1
= 25 42
spec 15 5 1430
spec 9744 256 9745
subst 9743 257 127 9181 9746
mp 9739 9740 9747
intro 9748
mp 8608 1430 9749
intro 9750
gen 9751
mp 260 9174 9752
intro 9753
dne 9754
intro 9755
gen 9756
gen 9757
gen 9758
gen 9759
mp 650 9737 9760
intro 9761
* 6 465
s 9763
* 9764 1
* 8452 17
s 9766
= 9765 9767
imp 9768 89
all 9769
imp 9770 89
imp 2388 9771
all 9772
imp 9773 89
all 9774
imp 204 469
imp 348 9776
all 9777
* 6 605
s 9779
* 9780 1
* 6820 17
s 9782
= 9781 9783
imp 9784 89
all 9785
imp 9786 89
imp 516 9787
all 9788
imp 9789 89
all 9790
imp 9791 89
imp 9778 9792
imp 460 9793
spec 535 17 1430
spec 9794 5 9795
mp 586 9796 1430
mp 593 9797 1430
+ 8457 112
= 5 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9037 9804
imp 9805 89
imp 789 8109
imp 773 9807
all 9808
all 9809
imp 9810 89
imp 9806 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
s 9176
* 520 465
+ 9818 17
* 9817 9819
+ 465 9820
= 9821 555
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 553 9826
imp 9827 89
* 8483 112
s 9829
* 8482 612
+ 9831 127
* 9830 9832
+ 612 9833
= 9834 614
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 611 9839
imp 9840 89
imp 621 9841
imp 604 9842
all 9843
all 9844
imp 9845 89
imp 9828 9846
imp 9847 89
s 418
* 250 127
+ 9850 5
* 9849 9851
+ 127 9852
spec 9814 9853 1430
= 25 520
imp 9855 89
all 9856
imp 9857 89
spec 2377 250 2378
= 128 520
imp 9860 89
all 9861
imp 9862 89
= 25 127
imp 9864 89
all 9865
imp 9866 89
= 113 465
imp 9868 89
all 9869
imp 9870 89
imp 3048 121
imp 9871 9872
spec 5202 112 5203
spec 9873 250 9874
mp 9867 9875 1430
+ 6705 1
= 9877 520
imp 9878 89
all 9879
imp 9880 89
= 128 6705
imp 9882 89
all 9883
imp 9884 89
* 51 465
= 2615 9886
imp 9887 89
all 9888
imp 9889 89
+ 9886 1
= 9891 5
imp 9892 89
all 9893
imp 9894 89
imp 9895 3048
imp 9890 9896
= 2725 17
imp 9898 89
all 9899
imp 9900 89
imp 108 7910
imp 9901 9902
all 9903
spec 125 112 1430
spec 9904 3315 9905
spec 9897 250 9906
= 112 3315
imp 5528 3048
spec 110 112 1430
spec 9909 3315 9910
= 1 6705
spec 56 112 1430
refl 3315
law 9914
subst 9912 3315 112 9913 9915
mp 9908 9911 9916
mp 9885 9907 9917
= 230 399
imp 9919 89
all 9920
imp 9921 89
= 230 651
imp 9923 89
all 9924
imp 9925 89
= 9891 658
imp 9927 89
all 9928
imp 9929 89
imp 3048 9930
imp 9926 9931
= 230 653
imp 9933 89
all 9934
imp 9935 89
+ 3250 1
= 9937 970
imp 9938 89
all 9939
imp 9940 89
imp 108 9941
imp 9936 9942
all 9943
= 9937 148
imp 9945 89
all 9946
imp 9947 89
imp 108 9948
imp 586 9949
all 9950
all 9951
spec 157 51 1430
spec 9952 168 9953
spec 9944 112 9954
spec 9932 112 9955
spec 339 17 1430
mp 9922 9956 9957
spec 92 112 1430
mp 2707 9958 9959
mp 9881 9918 9960
mp 9863 9876 9961
mp 9858 9859 9962
mp 553 1430 9963
* 1 9851
+ 9965 127
* 9966 251
+ 9967 5
= 9853 9968
spec 9823 9966 1430
s 563
* 9971 9819
+ 465 9972
* 1 9819
+ 9974 465
* 9975 521
+ 9976 17
= 9973 9977
s 9038
* 8451 605
+ 9980 5
* 9979 9981
+ 605 9982
* 1 9981
+ 9984 605
* 9985 8452
+ 9986 5
= 9983 9987
all 9988
s 9061
* 8482 17
+ 9991 5
* 9990 9992
+ 17 9993
* 1 9992
+ 9995 17
* 9996 8483
+ 9997 5
= 9994 9998
all 9999
all 10000
spec 548 250 1430
spec 10001 127 10002
spec 9989 5 10003
spec 9978 1 10004
mp 9969 9970 10005
intro 10006
mp 9825 9964 10007
intro 10008
mp 9828 1430 10009
= 9116 9833
imp 10011 89
all 10012
imp 10013 89
* 7640 1
= 10015 5
imp 10016 89
all 10017
imp 10018 89
+ 780 5
= 10020 7677
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 7676 10025
imp 10026 89
imp 10019 10027
imp 7684 10028
+ 9980 112
* 9767 10030
= 169 7686
imp 10032 89
all 10033
imp 10034 89
+ 7691 17
= 813 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10035 10041
imp 10042 89
* 7686 1
= 10044 5
imp 10045 89
all 10046
imp 10047 89
+ 813 5
= 10049 10036
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10035 10054
imp 10055 89
imp 10048 10056
imp 10043 10057
all 10058
= 169 8229
imp 10060 89
all 10061
imp 10062 89
+ 8234 17
= 4190 10064
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
imp 10063 10069
imp 10070 89
* 8229 1
= 10072 5
imp 10073 89
all 10074
imp 10075 89
+ 4190 5
= 10077 10064
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10063 10082
imp 10083 89
imp 10076 10084
imp 10071 10085
all 10086
all 10087
= 4265 555
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 553 10093
imp 10094 89
+ 4265 5
= 10096 555
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 553 10101
imp 10102 89
imp 567 10103
imp 10095 10104
all 10105
all 10106
all 10107
spec 581 605 1430
spec 10108 465 10109
spec 10088 5 10110
spec 10059 1 10111
spec 10029 10031 10112
mp 621 10113 1430
= 9116 9830
imp 10115 89
all 10116
imp 10117 89
* 863 612
s 10119
* 10120 127
s 10121
= 10015 10122
imp 10123 89
all 10124
imp 10125 89
* 10122 5
= 10015 10127
imp 10128 89
all 10129
imp 10130 89
imp 10126 10131
= 10044 17
imp 10133 89
all 10134
imp 10135 89
= 10044 69
imp 10137 89
all 10138
imp 10139 89
imp 10136 10140
all 10141
spec 368 9764 1430
spec 10142 9767 10143
spec 10132 10030 10144
= 7 605
imp 10146 89
all 10147
imp 10148 89
* 6 612
s 10150
* 10151 1
= 10152 10122
imp 10153 89
all 10154
imp 10155 89
imp 10149 10156
spec 10157 5 1430
mp 604 10158 1430
mp 10118 10145 10159
mp 10014 10114 10160
intro 10161
intro 10162
gen 10163
gen 10164
mp 9845 10010 10165
intro 10166
mp 9848 9854 10167
intro 10168
mp 9816 1430 10169
intro 10170
gen 10171
mp 9775 9798 10172
intro 10173
dne 10174
intro 10175
intro 10176
intro 10177
gen 10178
gen 10179
gen 10180
gen 10181
mp 645 9762 10182
intro 10183
mp 553 1430 1430
intro 10185
intro 10186
mp 561 1430 10187
intro 10188
dne 10189
mp 553 1430 10190
mp 559 1430 1430
intro 10192
intro 10193
mp 561 1430 10194
intro 10195
dne 10196
+ 605 17
= 10198 9799
imp 10199 89
all 10200
imp 10201 89
= 9038 17
imp 10203 89
all 10204
+ 8488 127
= 4137 10206
imp 10207 89
all 10208
imp 10209 89
* 8 8452
+ 10211 112
= 10198 10212
spec 10208 8 1430
* 18 8483
+ 10215 127
= 8155 10216
* 5 8452
+ 10218 112
= 1 612
refl 605
law 10221
subst 10220 605 10219 1430 10222
* 17 8483
+ 10224 127
+ 10225 1
= 10226 10216
* 8483 5
= 1 10228
refl 9038
law 10230
subst 10229 9038 17 1430 10231
subst 1001 17 9038 10232 2479
+ 10225 10228
= 10234 1
* 127 465
* 1 10236
* 1 465
* 5 10236
* 5 465
+ 10240 112
+ 10239 10241
+ 5 10242
+ 10238 10243
+ 10237 10244
+ 1 10245
= 1 10216
= 10216 1
+ 10239 10240
+ 5 10249
+ 10238 10250
+ 10237 10251
+ 1 10252
+ 10253 112
* 465 605
* 5 10255
* 5 605
* 17 10255
* 17 605
+ 10258 10259
+ 17 10260
+ 10257 10261
+ 10256 10262
+ 5 10263
+ 10264 127
= 10265 1
+ 10252 112
+ 1 10267
+ 10263 127
+ 5 10269
= 10270 8
= 10269 1
+ 10251 112
+ 10237 10273
+ 10262 127
+ 10256 10275
+ 10256 1
= 10276 10277
= 10275 1
+ 10250 112
+ 10238 10280
+ 10261 127
+ 10257 10282
+ 10257 1
= 10283 10284
= 10282 1
+ 10249 112
+ 5 10287
+ 10260 127
+ 17 10289
= 10290 25
+ 10260 1
+ 10259 1
+ 10258 10293
= 10292 10294
* 605 612
* 112 10296
+ 10297 5
+ 10298 1
+ 10297 8
= 10299 10300
all 10301
spec 23 10239 1430
spec 10302 10240 10303
spec 10295 112 10304
refl 10288
law 10306
subst 10291 10287 10242 10305 10307
+ 10261 1
+ 17 10292
= 10309 10310
+ 112 8
= 159 10312
all 10313
spec 23 5 1430
spec 10314 10249 10315
spec 10311 112 10316
subst 10286 10288 10243 10308 10317
refl 10281
law 10319
subst 10285 10280 10243 10318 10320
+ 10262 1
+ 10257 10309
= 10322 10323
* 17 612
+ 10325 5
+ 10326 1
+ 10325 8
= 10327 10328
all 10329
spec 23 10238 1430
spec 10330 10250 10331
spec 10324 112 10332
subst 10279 10281 10244 10321 10333
refl 10274
law 10335
subst 10278 10273 10244 10334 10336
+ 10263 1
+ 10256 10322
= 10338 10339
* 17 10296
+ 10341 5
+ 10342 1
+ 10341 8
= 10343 10344
all 10345
spec 23 10237 1430
spec 10346 10251 10347
spec 10340 112 10348
subst 10272 10274 10245 10337 10349
refl 10268
law 10351
subst 10271 10267 10245 10350 10352
+ 10264 1
+ 5 10338
= 10354 10355
spec 23 1 1430
spec 22 10252 10357
spec 10356 112 10358
subst 10266 10268 10246 10353 10359
= 10216 3629
= 10215 1
+ 10236 465
+ 51 10363
* 13 10364
+ 5 17
+ 10255 605
+ 51 10367
* 10366 10368
= 10369 1
+ 10237 10238
+ 1 10371
+ 10372 10250
+ 10256 10257
+ 5 10374
+ 10375 10261
= 10376 1
+ 10371 10250
+ 1 10378
+ 10374 10261
+ 5 10380
= 10381 8
+ 10374 1
+ 10256 10284
= 10383 10384
spec 10346 10238 10347
spec 10385 10250 10386
refl 10379
law 10388
subst 10382 10378 10252 10387 10389
+ 10375 1
+ 5 10383
= 10391 10392
spec 22 10371 10357
spec 10393 10250 10394
subst 10377 10379 10253 10390 10395
* 1 10364
* 5 10364
+ 10397 10398
* 5 10368
* 17 10368
+ 10400 10401
= 10402 1
+ 10372 10398
+ 10375 10401
= 10405 10391
= 10401 1
* 5 10363
+ 3962 10408
* 17 51
* 17 10367
+ 10410 10411
= 10412 1
+ 5 10408
+ 17 10411
= 10415 25
+ 10255 1
* 17 10417
+ 10258 70
= 10418 10419
* 112 8
+ 148 357
= 10421 10422
all 10423
spec 74 5 1430
spec 10424 10236 10425
spec 10420 465 10426
refl 10414
law 10428
subst 10416 10408 10249 10427 10429
+ 1 10411
= 10412 10431
refl 10409
law 10433
subst 10432 3962 5 2502 10434
subst 10413 10414 10250 10430 10435
* 17 230
+ 10410 70
= 10437 10438
spec 10424 51 10425
spec 10439 10363 10440
subst 10407 10409 10250 10436 10441
refl 10404
law 10443
subst 10406 10398 10250 10442 10444
+ 1 10401
= 10402 10446
= 10400 1
* 1 10363
+ 52 10449
* 5 10367
+ 3962 10451
= 10452 1
+ 1 10449
+ 5 10451
= 10455 8
* 5 10417
+ 10256 59
= 10457 10458
spec 73 10236 3973
spec 10459 465 10460
refl 10454
law 10462
subst 10456 10449 10371 10461 10463
+ 1 10451
= 10452 10465
refl 10450
law 10467
subst 10466 52 1 3966 10468
subst 10453 10454 10372 10464 10469
spec 3972 10363 3974
subst 10448 10450 10372 10470 10471
refl 10399
law 10473
subst 10447 10397 10372 10472 10474
subst 10403 10404 10373 10445 10475
* 10366 1
+ 59 70
= 10477 10478
spec 80 1 1430
spec 79 5 10480
spec 10479 10364 10481
subst 10370 10399 10373 10476 10482
subst 10370 10373 10253 10396 10483
* 13 8452
* 10366 8483
= 10486 10477
= 8483 1
+ 10363 51
+ 10367 51
= 10490 1
+ 51 465
+ 10236 10492
+ 10255 230
+ 51 10417
= 10494 10495
+ 10296 8
+ 10296 1
+ 5 10498
= 10497 10499
all 10500
spec 34 10236 1430
spec 10501 51 10502
spec 10496 465 10503
+ 10236 4974
+ 605 51
+ 10255 10506
= 10507 10417
+ 1 605
= 2725 10509
spec 15 465 1430
spec 10510 51 10511
refl 10505
law 10513
subst 10508 4974 10492 10512 10514
+ 10367 1
+ 10255 2725
= 10516 10517
+ 10296 5
+ 10519 1
= 10520 10497
all 10521
spec 23 10236 1430
spec 10522 465 10523
spec 10518 51 10524
subst 10491 10505 10493 10515 10525
subst 10491 10493 10364 10504 10526
s 10363
= 1 10490
+ 10363 0
s 10530
+ 10367 0
s 10532
= 10533 193
add0 10363
law 10535
refl 10531
law 10537
subst 10534 10530 10363 10536 10538
addS 10363 0
law 10540
subst 10491 10531 10528 10539 10541
refl 10489
law 10543
subst 10529 10489 10528 10542 10544
= 8483 193
= 8482 1
* 3601 465
* 10492 605
= 10549 1
+ 465 10236
spec 10510 10236 10511
+ 9886 10236
* 51 605
+ 10554 10255
+ 1 10255
= 10555 10556
spec 56 465 1430
refl 10553
law 10559
subst 10557 9886 465 10558 10560
* 10492 1
* 465 1
+ 55 10563
= 10562 10564
spec 2019 127 2020
spec 10565 465 10566
subst 10550 10553 10551 10561 10567
subst 10550 10551 10363 10552 10568
* 1 605
= 8482 10570
= 653 1
= 1 4974
= 4974 1
= 4524 193
add0 127
law 10576
refl 3639
law 10578
subst 10575 3638 127 10577 10579
addS 127 0
law 10581
subst 10574 3639 651 10580 10582
refl 3633
law 10584
subst 10573 3633 651 10583 10585
subst 10572 3633 3601 4980 10586
refl 8451
law 10588
subst 10571 651 3601 10587 10589
subst 10547 10548 10363 10569 10590
refl 8452
law 10592
subst 10546 8451 10363 10591 10593
subst 10488 10528 10489 10545 10594
subst 10488 10489 10364 10527 10595
refl 10485
law 10597
subst 10487 8452 10364 10596 10598
= 10215 8488
spec 9744 1 9745
refl 10211
law 10602
subst 10600 8 13 10601 10603
subst 10362 10485 10365 10599 10604
subst 10362 10365 10253 10484 10605
refl 10212
law 10607
subst 10361 10211 10253 10606 10608
subst 10248 10254 10246 10360 10609
subst 10247 10212 10246 10610 10608
+ 10243 10372
+ 10259 127
+ 10258 10613
+ 17 10614
+ 10615 10375
= 10616 1
+ 10238 10242
+ 10237 10618
+ 1 10619
+ 5 10620
+ 10257 10614
+ 10256 10622
+ 5 10623
+ 17 10624
= 10625 1
+ 5 10619
+ 1 10627
+ 17 10623
+ 5 10629
= 10630 8
= 10629 1
+ 5 10618
+ 10237 10633
+ 17 10622
+ 10256 10635
= 10636 10277
+ 17 10284
+ 10257 25
= 10638 10639
+ 5 113
= 10312 10641
all 10642
spec 34 5 1430
spec 10643 10238 10644
spec 10640 10242 10645
refl 10634
law 10647
subst 10637 10633 10244 10646 10648
+ 17 10277
+ 10256 25
= 10650 10651
spec 10643 10237 10644
spec 10652 10618 10653
subst 10632 10634 10245 10649 10654
refl 10628
law 10656
subst 10631 10627 10245 10655 10657
spec 10643 1 10644
spec 32 10619 10659
subst 10626 10628 10246 10658 10660
+ 10242 10372
+ 5 10662
+ 10614 10375
+ 17 10664
= 10665 25
= 10664 1
+ 10238 10241
+ 10237 10668
+ 1 10669
+ 10239 10670
+ 10257 10613
+ 10256 10672
+ 5 10673
+ 10258 10674
= 10675 1
+ 10239 10669
+ 1 10677
+ 10258 10673
+ 5 10679
= 10680 8
= 10679 1
+ 10239 10668
+ 10237 10683
+ 10258 10672
+ 10256 10685
= 10686 10277
+ 10258 10284
+ 10258 1
+ 10257 10689
= 10688 10690
+ 10297 1
+ 5 10692
= 10300 10693
all 10694
spec 34 10239 1430
spec 10695 10238 10696
spec 10691 10241 10697
refl 10684
law 10699
subst 10687 10683 10618 10698 10700
+ 10258 10277
+ 10256 10689
= 10702 10703
spec 10695 10237 10696
spec 10704 10668 10705
subst 10682 10684 10619 10701 10706
refl 10678
law 10708
subst 10681 10677 10619 10707 10709
+ 10258 8
+ 5 10689
= 10711 10712
spec 10695 1 10696
spec 10713 10669 10714
subst 10676 10678 10620 10710 10715
+ 10241 10372
+ 10239 10717
+ 10613 10375
+ 10258 10719
= 10720 10689
= 10719 1
+ 10238 112
+ 10237 10723
+ 1 10724
+ 10240 10725
+ 10257 127
+ 10256 10727
+ 5 10728
+ 10259 10729
= 10730 1
+ 10240 10724
+ 1 10732
+ 10259 10728
+ 5 10734
= 10735 8
= 10734 1
+ 10240 10723
+ 10237 10738
+ 10259 10727
+ 10256 10740
= 10741 10277
+ 10259 10284
+ 10257 10293
= 10743 10744
* 112 612
+ 10746 8
+ 10746 1
+ 5 10748
= 10747 10749
all 10750
spec 34 10240 1430
spec 10751 10238 10752
spec 10745 112 10753
refl 10739
law 10755
subst 10742 10738 10668 10754 10756
+ 10259 10277
+ 10256 10293
= 10758 10759
spec 10751 10237 10752
spec 10760 10723 10761
subst 10737 10739 10669 10757 10762
refl 10733
law 10764
subst 10736 10732 10669 10763 10765
+ 10259 8
+ 5 10293
= 10767 10768
spec 10751 1 10752
spec 10769 10724 10770
subst 10731 10733 10670 10766 10771
+ 112 10372
+ 10240 10773
+ 127 10375
+ 10259 10775
= 10776 10293
= 10775 1
+ 112 10371
+ 1 10779
+ 127 10374
+ 5 10781
= 10782 8
= 10781 1
+ 112 10238
+ 10237 10785
+ 127 10257
+ 10256 10787
= 10788 10277
spec 3630 10238 3631
refl 10786
law 10791
subst 10789 10785 10723 10790 10792
+ 127 10277
+ 10256 128
= 10794 10795
spec 4969 10237 4970
spec 10796 10238 10797
subst 10784 10786 10724 10793 10798
refl 10780
law 10800
subst 10783 10779 10724 10799 10801
+ 127 8
+ 5 128
= 10803 10804
spec 4969 1 4970
spec 10805 10371 10806
subst 10778 10780 10725 10802 10807
refl 10774
law 10809
subst 10777 10773 10725 10808 10810
+ 10613 1
+ 10259 128
= 10812 10813
+ 10746 5
+ 10815 1
= 10816 10747
all 10817
spec 23 10240 1430
spec 10818 112 10819
spec 10814 10372 10820
subst 10722 10774 10726 10811 10821
subst 10722 10726 10670 10772 10822
refl 10718
law 10824
subst 10721 10717 10670 10823 10825
+ 10614 1
+ 10258 10812
= 10827 10828
spec 10302 10241 10303
spec 10829 10372 10830
subst 10667 10718 10671 10826 10831
subst 10667 10671 10620 10716 10832
refl 10663
law 10834
subst 10666 10662 10620 10833 10835
+ 10615 1
+ 17 10827
= 10837 10838
spec 10314 10242 10315
spec 10839 10372 10840
subst 10617 10663 10621 10836 10841
subst 10617 10621 10246 10661 10842
+ 10243 9038
+ 10615 10228
= 10845 10837
= 10228 1
* 10364 1
* 10368 5
= 10849 1
* 10363 1
+ 55 10851
* 10367 5
+ 231 10853
= 10854 1
+ 1 10851
+ 5 10853
= 10857 8
= 10853 1
* 10236 1
+ 10860 10563
* 10255 5
* 605 5
+ 10862 10863
= 10864 1
+ 10237 10563
+ 10256 10863
= 10867 10277
* 605 1
= 10869 10570
spec 66 465 1430
spec 10870 1 10871
refl 10866
law 10873
subst 10868 10563 10238 10872 10874
+ 1 10863
= 10864 10876
= 10862 1
* 127 10238
* 465 10257
= 10880 1
* 3459 465
* 10240 1
* 5 10563
= 10883 10884
spec 86 1 1430
spec 85 127 10886
spec 10885 465 10887
* 3458 465
* 2607 605
= 10890 10570
= 10563 10238
spec 66 127 1430
spec 10892 1 10893
refl 10889
law 10895
subst 10891 3458 3459 10894 10896
= 1 10890
* 2607 1
* 465 59
= 10899 10900
* 10863 1
* 605 59
= 10902 10903
all 10904
spec 86 127 1430
spec 10905 1 10906
spec 10901 465 10907
subst 10898 10889 10879 10908 10896
subst 10881 10889 10882 10897 10909
subst 10881 10882 10237 10888 10910
* 127 10563
* 465 10863
= 10913 10563
refl 10912
law 10915
subst 10914 10563 10238 10872 10916
* 10255 1
* 465 10869
= 10918 10919
spec 10905 465 10906
spec 10920 1 10921
subst 10878 10912 10879 10917 10922
subst 10878 10879 10237 10911 10923
refl 10861
law 10925
subst 10877 10860 10237 10924 10926
subst 10865 10866 10371 10875 10927
* 10367 1
+ 10918 10869
= 10929 10930
* 10519 1
* 10296 1
+ 10933 59
= 10932 10934
all 10935
spec 80 10236 1430
spec 10936 465 10937
spec 10931 1 10938
subst 10859 10861 10371 10928 10939
refl 10856
law 10941
subst 10858 10851 10371 10940 10942
+ 1 10853
= 10854 10944
refl 10852
law 10946
subst 10945 55 1 3298 10947
subst 10855 10856 10372 10943 10948
* 10368 1
+ 55 10929
= 10950 10951
spec 2019 10363 2020
spec 10952 1 10953
subst 10850 10852 10372 10949 10954
= 10228 64
subst 10956 8452 10364 10596 10231
subst 10847 10848 10372 10955 10957
refl 10844
law 10959
subst 10846 9038 10372 10958 10960
+ 1 10228
= 10234 10962
= 10225 1
= 10225 3629
= 10224 1
= 10224 70
refl 10218
law 10968
subst 10967 8452 10364 10596 10969
subst 10966 10398 10250 10442 10970
refl 10219
law 10972
subst 10965 10218 10250 10971 10973
subst 10964 10280 10243 10318 10974
+ 10219 9038
refl 10976
law 10977
subst 10963 10219 10243 10975 10978
subst 10235 10844 10612 10961 10979
subst 10235 10612 10246 10843 10980
subst 10235 10246 10212 10611 10981
subst 10227 9038 17 10233 10982
subst 10217 10219 605 10223 10983
mp 10213 10214 10984
intro 10985
mp 10210 1430 10986
intro 10987
gen 10988
mp 10205 1430 10989
intro 10990
dne 10991
mp 10202 1430 10992
intro 10993
gen 10994
mp 558 10197 10995
intro 10996
dne 10997
mp 572 10191 10998
intro 10999
intro 11000
intro 11001
gen 11002
gen 11003
gen 11004
gen 11005
gen 11006
mp 582 10184 11007
intro 11008
+ 2556 17
* 756 11010
+ 112 11011
= 11012 1
* 1 3446
* 17 112
* 1 11015
* 17 2519
* 1 11017
+ 17 11015
+ 5 11019
+ 11018 11020
+ 11016 11021
+ 11014 11022
+ 64 11023
* 5 11010
+ 11025 112
* 11026 651
+ 11027 17
= 1 11028
= 11028 1
+ 11018 11019
+ 11016 11031
+ 11014 11032
+ 64 11033
+ 11034 5
* 5 3451
* 112 127
* 5 11037
* 112 2572
* 5 11039
+ 112 11037
+ 11040 11041
+ 11038 11042
+ 11036 11043
+ 2444 11044
+ 11045 17
= 11046 1
+ 11033 5
+ 64 11048
+ 11044 17
+ 2444 11050
+ 2444 1
= 11051 11052
= 11050 1
+ 11032 5
+ 11014 11055
+ 11043 17
+ 11036 11057
+ 11036 1
= 11058 11059
= 11057 1
+ 11031 5
+ 11016 11062
+ 11042 17
+ 11038 11064
+ 11038 1
= 11065 11066
= 11064 1
+ 11019 5
+ 11018 11069
+ 11041 17
+ 11040 11071
+ 11040 1
= 11072 11073
= 11071 1
+ 5 11015
+ 17 11076
+ 112 25
+ 17 113
= 11078 11079
all 10805
spec 34 17 1430
spec 11081 5 11082
spec 11080 11015 11083
+ 11015 5
+ 17 11085
+ 11037 17
+ 112 11087
= 11088 113
+ 11037 1
+ 1 11037
= 11090 11091
spec 15 11015 1430
spec 11092 5 11093
refl 11086
law 11095
subst 11089 11085 11076 11094 11096
+ 11041 1
+ 112 11090
= 11098 11099
+ 7978 1
= 11101 10803
all 11102
spec 23 17 1430
spec 11103 11015 11104
spec 11100 5 11105
subst 11075 11086 11077 11097 11106
subst 11075 11077 11020 11084 11107
refl 11070
law 11109
subst 11074 11069 11020 11108 11110
+ 11042 1
+ 11040 11098
= 11112 11113
* 127 2684
* 17 11115
+ 11116 5
+ 11117 1
+ 11116 8
= 11118 11119
all 11120
spec 23 11018 1430
spec 11121 11019 11122
spec 11114 5 11123
subst 11068 11070 11021 11111 11124
refl 11063
law 11126
subst 11067 11062 11021 11125 11127
+ 11043 1
+ 11038 11112
= 11129 11130
* 17 10236
+ 11132 5
+ 11133 1
+ 11132 8
= 11134 11135
all 11136
spec 23 11016 1430
spec 11137 11031 11138
spec 11131 5 11139
subst 11061 11063 11022 11128 11140
refl 11056
law 11142
subst 11060 11055 11022 11141 11143
+ 11044 1
+ 11036 11129
= 11145 11146
* 112 465
* 17 11148
+ 11149 5
+ 11150 1
+ 11149 8
= 11151 11152
all 11153
spec 23 11014 1430
spec 11154 11032 11155
spec 11147 5 11156
subst 11054 11056 11023 11144 11157
refl 11049
law 11159
subst 11053 11048 11023 11158 11160
+ 11045 1
+ 2444 11145
= 11162 11163
+ 11085 1
+ 11015 8
= 11165 11166
all 11167
spec 23 64 1430
spec 11168 11033 11169
spec 11164 5 11170
subst 11047 11049 11024 11161 11171
= 11028 42
= 11027 1
+ 11016 17
+ 64 11175
* 11176 3599
+ 11038 112
+ 2444 11178
* 11179 3601
= 11180 1
+ 64 11014
+ 11182 11032
+ 2444 11036
+ 11184 1
+ 2444 11059
= 11185 11186
spec 11168 11014 11169
spec 11187 11032 11188
* 64 3599
* 11175 3599
+ 11190 11191
* 2444 3601
* 11178 3601
+ 11193 11194
= 11195 1
+ 11182 11191
+ 11184 11194
= 11198 11185
= 11194 1
+ 11016 11018
+ 11201 11019
+ 11038 11040
+ 11203 1
+ 11038 11073
= 11204 11205
spec 11137 11018 11138
spec 11206 11019 11207
* 11016 3599
* 17 3599
+ 11209 11210
* 11038 3601
* 112 3601
+ 11212 11213
= 11214 1
+ 11201 11210
+ 11203 11213
= 11217 11204
= 11213 1
+ 10410 11015
* 112 51
+ 11221 11037
= 11222 11091
spec 53 17 1430
refl 11220
law 11225
subst 11223 10410 17 11224 11226
* 112 230
+ 11221 357
= 11228 11229
* 127 8
+ 2596 3458
= 11231 11232
all 11233
spec 74 17 1430
spec 11234 51 11235
spec 11230 112 11236
subst 11219 11220 11019 11227 11237
refl 11216
law 11239
subst 11218 11210 11019 11238 11240
+ 1 11213
= 11214 11242
= 11212 1
* 11016 51
* 11016 112
+ 11245 11246
* 11038 51
* 11038 127
+ 11248 11249
= 11250 1
+ 11016 11246
+ 11038 11249
= 11253 11066
= 11249 1
* 11015 112
* 1 11256
* 11037 127
* 5 11258
= 11259 59
* 11037 1
* 112 3458
= 11261 11262
* 2596 1
* 127 59
= 11264 11265
all 11266
spec 86 17 1430
spec 11267 112 11268
spec 11263 112 11269
refl 11257
law 11271
subst 11260 11256 11017 11270 11272
* 11038 1
* 5 11261
= 11274 11275
spec 85 11015 10886
spec 11276 112 11277
subst 11255 11257 11018 11273 11278
refl 11252
law 11280
subst 11254 11246 11018 11279 11281
+ 1 11249
= 11250 11283
spec 53 11016 1430
refl 11247
law 11286
subst 11284 11245 11016 11285 11287
subst 11251 11252 11201 11282 11288
* 11038 230
+ 11248 11274
= 11290 11291
* 11132 8
* 11132 5
* 11132 1
+ 11294 11295
= 11293 11296
all 11297
spec 74 11016 1430
spec 11298 51 11299
spec 11292 112 11300
subst 11244 11247 11201 11289 11301
refl 11211
law 11303
subst 11243 11209 11201 11302 11304
subst 11215 11216 11202 11241 11305
* 11178 1
+ 11274 357
= 11307 11308
* 11133 1
+ 11295 59
= 11310 11311
all 11312
spec 80 11016 1430
spec 11313 17 11314
spec 11309 3599 11315
subst 11200 11211 11202 11306 11316
subst 11200 11202 11032 11208 11317
refl 11197
law 11319
subst 11199 11191 11032 11318 11320
+ 1 11194
= 11195 11322
= 11193 1
* 64 51
* 64 112
+ 11325 11326
* 2444 51
* 2444 127
+ 11328 11329
= 11330 1
+ 64 11326
+ 2444 11329
= 11333 11052
* 2444 1
* 5 70
= 11335 11336
spec 85 5 10886
spec 11337 112 11338
refl 11332
law 11340
subst 11334 11326 11014 11339 11341
+ 1 11329
= 11330 11343
spec 53 64 1430
refl 11327
law 11346
subst 11344 11325 64 11345 11347
subst 11331 11332 11182 11342 11348
* 2444 230
+ 11328 11335
= 11350 11351
* 11015 8
* 11015 5
* 11015 1
+ 11354 11355
= 11353 11356
all 11357
spec 74 64 1430
spec 11358 51 11359
spec 11352 112 11360
subst 11324 11327 11182 11349 11361
refl 11192
law 11363
subst 11323 11190 11182 11362 11364
subst 11196 11197 11183 11321 11365
* 11179 1
+ 11335 11307
= 11367 11368
* 11085 1
+ 11355 59
= 11370 11371
all 11372
spec 80 64 1430
spec 11373 11175 11374
spec 11369 3599 11375
subst 11181 11192 11183 11366 11376
subst 11181 11183 11034 11189 11377
* 11176 399
* 11179 651
= 11380 11367
refl 11379
law 11382
subst 11381 399 3599 3652 11383
* 1 651
= 11027 11385
= 11026 1
+ 64 11016
+ 11388 17
+ 2444 11038
+ 11390 1
+ 2444 11066
= 11391 11392
spec 11168 11016 11169
spec 11393 17 11394
= 11026 8155
= 11025 1
* 1 11076
* 5 25
+ 2444 59
= 11399 11400
spec 73 5 3973
spec 11401 11015 11402
= 11025 59
= 11010 1
= 11010 42
spec 3460 17 3461
refl 538
law 11408
subst 11406 449 11015 11407 11409
subst 11405 11085 11076 11094 11410
refl 541
law 11412
subst 11404 538 11076 11411 11413
subst 11397 11398 11388 11403 11414
refl 542
law 11416
subst 11396 541 11388 11415 11417
subst 11387 11389 11176 11395 11418
refl 543
law 11420
subst 11386 542 11176 11419 11421
subst 11174 11379 11177 11384 11422
subst 11174 11177 11034 11378 11423
refl 544
law 11425
subst 11173 543 11034 11424 11426
subst 11030 11035 11024 11172 11427
subst 11029 544 11024 11428 11426
+ 11018 11076
+ 11016 11430
+ 11014 11431
+ 64 11432
+ 17 11433
+ 17 11037
+ 11040 11435
+ 11038 11436
+ 11036 11437
+ 2444 11438
+ 112 11439
= 11440 1
+ 17 11432
+ 64 11442
+ 112 11438
+ 2444 11444
= 11445 11052
= 11444 1
+ 17 11431
+ 11014 11448
+ 112 11437
+ 11036 11450
= 11451 11059
= 11450 1
+ 17 11430
+ 11016 11454
+ 112 11436
+ 11038 11456
= 11457 11066
= 11456 1
+ 11018 11077
+ 112 11435
+ 11040 11461
= 11462 11073
refl 11460
law 11464
subst 11463 11077 11020 11084 11465
+ 112 11073
+ 11040 113
= 11467 11468
spec 11081 11018 11082
spec 11469 11076 11470
subst 11459 11460 11021 11466 11471
refl 11455
law 11473
subst 11458 11454 11021 11472 11474
+ 112 11066
+ 11038 113
= 11476 11477
spec 11081 11016 11082
spec 11478 11430 11479
subst 11453 11455 11022 11475 11480
refl 11449
law 11482
subst 11452 11448 11022 11481 11483
+ 112 11059
+ 11036 113
= 11485 11486
spec 11081 11014 11082
spec 11487 11431 11488
subst 11447 11449 11023 11484 11489
refl 11443
law 11491
subst 11446 11442 11023 11490 11492
+ 112 11052
+ 2444 113
= 11494 11495
spec 11081 64 11082
spec 11496 11432 11497
subst 11441 11443 11024 11493 11498
= 11012 113
= 11011 1
* 1 112
+ 1 11502
+ 51 11503
* 11504 11076
* 5 127
+ 5 11506
+ 51 11507
* 11508 11435
= 11509 1
+ 11014 11201
+ 64 11511
+ 11076 11512
+ 11036 11203
+ 2444 11514
+ 11435 11515
= 11516 1
+ 11018 11015
+ 11016 11518
+ 11014 11519
+ 64 11520
+ 5 11521
+ 11040 11037
+ 11038 11523
+ 11036 11524
+ 2444 11525
+ 17 11526
= 11527 1
+ 5 11520
+ 64 11529
+ 17 11525
+ 2444 11531
= 11532 11052
= 11531 1
+ 5 11519
+ 11014 11535
+ 17 11524
+ 11036 11537
= 11538 11059
= 11537 1
+ 5 11518
+ 11016 11541
+ 17 11523
+ 11038 11543
= 11544 11066
+ 17 11073
+ 11040 25
= 11546 11547
spec 10643 11018 10644
spec 11548 11015 11549
refl 11542
law 11551
subst 11545 11541 11430 11550 11552
+ 17 11066
+ 11038 25
= 11554 11555
spec 10643 11016 10644
spec 11556 11518 11557
subst 11540 11542 11431 11553 11558
refl 11536
law 11560
subst 11539 11535 11431 11559 11561
+ 17 11059
+ 11036 25
= 11563 11564
spec 10643 11014 10644
spec 11565 11519 11566
subst 11534 11536 11432 11562 11567
refl 11530
law 11569
subst 11533 11529 11432 11568 11570
+ 17 11052
+ 2444 25
= 11572 11573
spec 10643 64 10644
spec 11574 11520 11575
subst 11528 11530 11433 11571 11576
+ 11015 11512
+ 5 11578
+ 11037 11515
+ 17 11580
= 11581 25
= 11580 1
+ 11015 11511
+ 64 11584
+ 11037 11514
+ 2444 11586
= 11587 11052
= 11586 1
+ 11015 11201
+ 11014 11590
+ 11037 11203
+ 11036 11592
= 11593 11059
= 11592 1
+ 11015 11018
+ 11016 11596
+ 11037 11040
+ 11038 11598
= 11599 11066
spec 11092 11018 11093
refl 11597
law 11602
subst 11600 11596 11518 11601 11603
+ 11037 11066
+ 11038 11090
= 11605 11606
+ 10236 8
+ 10236 1
+ 5 11609
= 11608 11610
all 11611
spec 34 11015 1430
spec 11612 11016 11613
spec 11607 11018 11614
subst 11595 11597 11519 11604 11615
refl 11591
law 11617
subst 11594 11590 11519 11616 11618
+ 11037 11059
+ 11036 11090
= 11620 11621
spec 11612 11014 11613
spec 11622 11201 11623
subst 11589 11591 11520 11619 11624
refl 11585
law 11626
subst 11588 11584 11520 11625 11627
+ 11037 11052
+ 2444 11090
= 11629 11630
spec 11612 64 11613
spec 11631 11511 11632
subst 11583 11585 11521 11628 11633
refl 11579
law 11635
subst 11582 11578 11521 11634 11636
+ 11435 1
+ 17 11090
= 11638 11639
spec 10314 11015 10315
spec 11640 11512 11641
subst 11517 11579 11522 11637 11642
subst 11517 11522 11433 11577 11643
* 51 11076
* 11503 11076
+ 11645 11646
* 51 11435
* 11507 11435
+ 11648 11649
= 11650 1
+ 11076 11646
+ 11435 11649
= 11653 11638
= 11649 1
+ 11014 11018
+ 11388 11656
+ 11036 11040
+ 11390 11658
= 11659 1
+ 11016 11656
+ 64 11661
+ 11038 11658
+ 2444 11663
= 11664 11052
+ 11038 11059
+ 11036 11066
= 11666 11667
+ 11132 1
+ 5 11669
= 11135 11670
all 11671
spec 34 11016 1430
spec 11672 11014 11673
spec 11668 11018 11674
refl 11662
law 11676
subst 11665 11661 11511 11675 11677
spec 11393 11656 11394
subst 11660 11662 11512 11678 11679
* 11502 11076
+ 11398 11681
* 5 11435
* 11506 11435
+ 11683 11684
= 11685 1
+ 11388 11681
+ 11390 11684
= 11688 11391
= 11684 1
* 11502 5
* 11502 11015
+ 11691 11692
* 11506 17
* 11506 11037
+ 11694 11695
= 11696 1
+ 11014 11692
+ 11036 11695
= 11699 11059
= 11695 1
* 112 11015
* 1 11702
* 127 11037
* 5 11704
= 11705 59
= 11704 1
* 449 112
* 2556 127
= 11709 3459
refl 11708
law 11711
subst 11710 449 11015 11407 11712
= 1 11709
* 2556 1
* 127 357
= 11715 11716
all 10901
spec 86 112 1430
spec 11718 17 11719
spec 11717 112 11720
subst 11714 11708 11702 11721 11712
subst 11707 11708 11256 11713 11722
subst 11707 11256 11017 11270 11723
refl 11703
law 11725
subst 11706 11702 11017 11724 11726
* 11506 1
* 5 3458
= 11728 11729
spec 85 112 10886
spec 11730 11015 11731
subst 11701 11703 11018 11727 11732
refl 11698
law 11734
subst 11700 11692 11018 11733 11735
+ 1 11695
= 11696 11737
= 11694 1
* 1 148
* 5 146
= 11741 59
refl 11740
law 11743
subst 11742 148 3446 3462 11744
spec 11730 5 11731
subst 11739 11740 11014 11745 11746
refl 11693
law 11748
subst 11738 11691 11014 11747 11749
subst 11697 11698 11656 11736 11750
* 11506 25
+ 11694 11728
= 11752 11753
* 17 465
* 11755 8
* 11755 5
* 11755 1
+ 11757 11758
= 11756 11759
all 11760
spec 74 11502 1430
spec 11761 5 11762
spec 11754 11015 11763
subst 11690 11693 11656 11751 11764
refl 11687
law 11766
subst 11689 11681 11656 11765 11767
+ 1 11684
= 11685 11769
refl 11682
law 11771
subst 11770 11398 11388 11403 11772
subst 11686 11687 11657 11768 11773
* 11507 1
+ 59 11728
= 11775 11776
spec 79 11502 10480
spec 11777 11076 11778
subst 11655 11682 11657 11774 11779
subst 11655 11657 11512 11680 11780
refl 11652
law 11782
subst 11654 11646 11512 11781 11783
+ 1 11649
= 11650 11785
= 11648 1
* 51 11015
+ 231 11788
* 51 11037
+ 3250 11790
= 11791 1
+ 5 11788
+ 17 11790
= 11794 25
spec 56 11015 1430
refl 11793
law 11797
subst 11795 11788 11015 11796 11798
+ 1 11790
= 11791 11800
refl 11789
law 11802
subst 11801 231 5 3615 11803
subst 11792 11793 11076 11799 11804
* 51 25
+ 3250 55
= 11806 11807
spec 1999 5 2000
spec 11808 11015 11809
subst 11787 11789 11076 11805 11810
refl 11647
law 11812
subst 11786 11645 11076 11811 11813
subst 11651 11652 11513 11784 11814
* 11508 1
+ 55 11775
= 11816 11817
spec 2019 11503 2020
spec 11818 11076 11819
subst 11510 11647 11513 11815 11820
subst 11510 11513 11433 11644 11821
* 11504 538
* 11508 11010
= 11824 11816
refl 11823
law 11826
subst 11825 538 11076 11411 11827
* 1 11010
= 11011 11829
= 756 1
+ 11503 51
+ 11507 51
= 11833 1
+ 51 11502
+ 1 11835
+ 5 230
= 11837 1967
spec 34 1 1430
spec 33 51 11839
spec 11838 11502 11840
+ 11502 51
+ 1 11842
+ 11506 51
+ 5 11844
= 11845 8
+ 11506 1
+ 1 11506
= 11847 11848
spec 15 11502 1430
spec 11849 51 11850
refl 11843
law 11852
subst 11846 11842 11835 11851 11853
+ 11507 1
+ 5 11847
= 11855 11856
spec 22 11502 10357
spec 11857 51 11858
subst 11834 11843 11836 11854 11859
subst 11834 11836 11504 11841 11860
s 11503
= 1 11833
+ 11503 0
s 11864
+ 11507 0
s 11866
= 11867 193
add0 11503
law 11869
refl 11865
law 11871
subst 11868 11864 11503 11870 11872
addS 11503 0
law 11874
subst 11834 11865 11862 11873 11875
refl 11832
law 11877
subst 11863 11832 11862 11876 11878
= 756 193
= 658 1
* 3599 1
* 3601 5
= 11883 1
+ 55 357
+ 231 2596
= 11886 1
+ 1 357
+ 5 2596
= 11889 8
spec 3460 1 3461
refl 11888
law 11892
subst 11890 357 11502 11891 11893
+ 1 2596
= 11886 11895
refl 11885
law 11897
subst 11896 55 1 3298 11898
subst 11887 11888 11503 11894 11899
spec 3622 1 3623
subst 11884 11885 11503 11900 11901
= 658 64
refl 404
law 11904
subst 11903 399 3599 3652 11905
subst 11881 11882 11503 11902 11906
refl 537
law 11908
subst 11880 404 11503 11907 11909
subst 11831 11862 11832 11879 11910
subst 11831 11832 11504 11861 11911
refl 539
law 11913
subst 11830 537 11504 11912 11914
subst 11501 11823 11505 11828 11915
subst 11501 11505 11433 11822 11916
refl 540
law 11918
subst 11500 539 11433 11917 11919
subst 11013 11434 11024 11499 11920
subst 11013 11024 544 11429 11921
gen 11922
gen 11923
gen 11924
gen 11925
mp 549 11009 11926
intro 11927
imp 516 9771
all 11929
imp 11930 89
all 11931
imp 11932 89
imp 204 11933
all 11934
spec 11934 1 1430
mp 92 11936 3357
intro 11937
imp 403 9771
all 11939
imp 11940 89
all 11941
imp 11942 89
imp 222 11943
imp 11934 11944
all 11945
= 7 0
imp 11947 89
all 11948
imp 11949 89
imp 11950 527
all 11951
imp 11952 89
all 11953
imp 11954 89
imp 97 11955
ind 11934
* 6 112
s 11958
* 11959 1
* 251 0
s 11961
= 11960 11962
imp 11963 89
all 11964
imp 11965 89
imp 11950 11966
all 11967
spec 11953 0 1430
spec 181 1 1430
imp 97 186
imp 249 11971
spec 3265 0 3267
spec 11972 1 11973
mp 11950 11974 1430
mp 97 11975 1883
mp 180 11970 11976
intro 11977
dne 11978
intro 11979
gen 11980
mp 11968 11969 11981
intro 11982
intro 11983
mp 11956 11957 11984
spec 8997 5 8998
mp 102 11986 9000
mp 222 11987 1430
mp 204 1430 11988
= 7 651
imp 11990 89
all 11991
imp 11992 89
* 8483 17
s 11994
= 9781 11995
imp 11996 89
all 11997
imp 11998 89
imp 11993 11999
all 12000
imp 12001 89
all 12002
imp 12003 89
* 481 5
= 12005 9979
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
* 607 5
= 12012 9990
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 2388 12019
imp 2707 12020
imp 8481 12021
imp 8478 12022
imp 8047 5503
imp 348 12024
all 12025
* 775 5
s 10015
= 12027 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 222 12035
imp 8608 12036
imp 12026 12037
imp 8527 12038
all 12039
= 230 612
imp 12041 89
all 12042
imp 12043 89
= 59 780
imp 12045 89
all 12046
imp 12047 89
imp 464 12048
imp 348 12049
all 12050
* 808 5
* 7760 1
s 12053
= 12052 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 222 12061
imp 476 12062
imp 12051 12063
imp 12044 12064
all 12065
all 12066
spec 497 112 1430
spec 12067 17 12068
spec 12040 17 12069
spec 12023 5 12070
mp 460 12071 1430
mp 472 12072 1430
mp 2703 12073 2744
mp 830 12074 1430
= 7 653
imp 12076 89
all 12077
imp 12078 89
* 10120 17
s 12080
= 10152 12081
imp 12082 89
all 12083
imp 12084 89
imp 12079 12085
all 12086
imp 12087 89
all 12088
imp 12089 89
= 7 863
imp 12091 89
all 12092
imp 12093 89
* 8752 1
* 8783 17
s 12096
= 12095 12097
imp 12098 89
all 12099
imp 12100 89
imp 12094 12101
all 12102
imp 12103 89
all 12104
imp 12105 89
* 127 12081
+ 12107 17
* 10120 12108
s 12109
= 10152 12110
imp 12111 89
all 12112
imp 12113 89
imp 12079 12114
all 12115
* 17 9979
+ 12117 1
spec 12104 12118 1430
* 808 1
= 12120 5
imp 12121 89
all 12122
imp 12123 89
s 10228
* 9830 12125
* 112 12125
+ 12127 5
* 8483 12128
s 12129
= 1 12110
* 10120 1
s 12132
* 127 12133
+ 12134 1
* 10120 12135
s 12136
* 10122 12133
= 12137 12138
* 8783 1
s 12140
* 5 12141
+ 12142 1
* 8783 12143
s 12144
* 8783 5
s 12146
* 12147 12141
= 12145 12148
all 12149
spec 508 8483 1430
spec 12150 112 12151
spec 12139 5 12152
refl 12130
law 12154
subst 12131 12130 12126 12153 12155
imp 5105 89
* 10122 12081
= 10152 12158
imp 12159 89
all 12160
imp 12161 89
* 8783 465
s 12163
= 12120 12164
imp 12165 89
all 12166
imp 12167 89
* 12164 5
= 12120 12169
imp 12170 89
all 12171
imp 12172 89
imp 12168 12173
= 10072 17
imp 12175 89
all 12176
imp 12177 89
= 10072 69
imp 12179 89
all 12180
imp 12181 89
imp 12178 12182
all 12183
* 193 605
s 12185
spec 368 12186 1430
spec 12184 9830 12187
spec 12174 12125 12188
= 7 465
imp 12190 89
all 12191
imp 12192 89
= 12095 12164
imp 12194 89
all 12195
imp 12196 89
imp 10149 12197
spec 12198 1 1430
spec 209 127 2966
spec 216 127 1435
mp 12079 12201 1430
mp 7903 12200 12202
mp 12157 12203 1430
mp 12193 12199 12204
mp 10156 12189 12205
mp 12162 1430 12206
intro 12207
* 8783 112
s 12209
* 12164 12210
= 12095 12211
imp 12212 89
all 12213
imp 12214 89
subst 1090 1 127 1430 2500
* 863 780
s 12217
* 12218 1
= 12219 5
imp 12220 89
all 12221
imp 12222 89
* 12125 9830
= 1 12158
* 10122 1
* 1 10122
= 12226 12227
spec 66 9830 1430
spec 12228 12125 12229
refl 12126
law 12231
subst 12225 12126 12224 12230 12232
* 7730 1
= 12234 12081
imp 12235 89
all 12236
imp 12237 89
= 12219 12210
imp 12239 89
all 12240
imp 12241 89
* 12210 5
= 12219 12243
imp 12244 89
all 12245
imp 12246 89
imp 12242 12247
* 1052 813
s 12249
* 12250 1
= 12251 17
imp 12252 89
all 12253
imp 12254 89
= 12251 69
imp 12256 89
all 12257
imp 12258 89
imp 12255 12259
all 12260
spec 368 7701 1430
spec 12261 12125 12262
spec 12248 9830 12263
* 7701 17
= 12265 12125
spec 12236 17 1430
mp 12266 12267 1430
intro 12268
mp 12238 12264 12269
subst 12223 12224 12126 12233 12270
subst 12215 127 1 12216 12271
mp 12162 1430 12272
intro 12273
mp 12157 12208 12274
intro 12275
dne 12276
subst 12124 12126 12130 12156 12277
intro 12278
gen 12279
mp 12116 12119 12280
intro 12281
mp 12106 1430 12282
intro 12283
gen 12284
mp 12008 1430 12285
intro 12286
dne 12287
mp 12090 1430 12288
intro 12289
gen 12290
mp 12011 12075 12291
intro 12292
dne 12293
mp 12004 1430 12294
intro 12295
gen 12296
mp 11932 11989 12297
intro 12298
dne 12299
intro 12300
intro 12301
gen 12302
mp 11946 11985 12303
mp 11935 11938 12304
intro 12305
intro 12306
gen 12307
gen 12308
mp 536 11928 12309
intro 12310
* 17 3412
+ 12312 5
* 112 12313
s 12314
= 12315 1
* 5 1350
* 1 12317
+ 2447 2444
+ 12318 12319
+ 51 12320
s 449
* 12322 3412
= 1 12323
= 12323 1
+ 51 2444
+ 51 2447
* 12326 12327
+ 51 11015
* 12329 3447
= 12330 1
+ 12318 2444
+ 12327 12332
* 5 11017
+ 12334 11015
+ 3447 12335
= 12336 1
+ 2447 12332
+ 51 12338
+ 3446 12335
+ 51 12340
= 12341 230
+ 12334 1
+ 3446 12343
+ 3446 1
+ 12334 12345
= 12344 12346
+ 3451 8
+ 5 3452
= 12348 12349
all 12350
spec 34 2447 1430
spec 12351 12318 12352
spec 12347 2444 12353
refl 12339
law 12355
subst 12342 12338 12320 12354 12356
+ 3447 1
+ 51 12345
= 12358 12359
spec 1969 2447 1970
spec 12360 12332 12361
subst 12337 12339 12321 12357 12362
* 51 12327
* 2444 12327
+ 12364 12365
* 51 3447
* 11015 3447
+ 12367 12368
= 12369 1
+ 12327 12365
+ 3447 12368
= 12372 12358
= 12368 1
+ 2444 12318
+ 11015 1
+ 1 11015
= 12376 12377
spec 15 2444 1430
spec 12378 12318 12379
* 2444 2447
+ 11328 12381
* 11015 51
* 11015 3446
+ 12383 12384
= 12385 1
+ 2444 12381
+ 11015 12384
= 12388 12376
= 12384 1
* 1 1350
* 5 12391
* 5 2519
* 17 12393
= 12394 1
* 64 1350
spec 11337 1350 11338
* 59 1350
* 69 2519
* 1 2519
= 12399 12400
refl 12398
law 12402
subst 12401 59 64 2450 12403
= 1 12399
* 148 1
* 112 59
= 12406 12407
all 12408
spec 86 5 1430
spec 12409 1 12410
spec 84 1350 12411
subst 12405 12398 12392 12412 12403
subst 12395 12398 12396 12404 12413
subst 12395 12396 12318 12397 12414
* 17 2447
* 5 12416
* 112 3446
* 17 12418
= 12419 70
= 12418 1
* 2447 17
* 3446 1
* 5 357
= 12423 12424
spec 85 17 10886
spec 12425 17 12426
* 70 17
* 148 112
= 12429 11502
= 357 11502
spec 66 17 1430
spec 12431 1 12432
refl 12428
law 12434
subst 12430 70 2447 12433 12435
= 1 12429
spec 11267 1 11268
spec 12408 17 12438
subst 12437 12428 12416 12439 12435
subst 12421 12428 12422 12436 12440
subst 12421 12422 12391 12427 12441
refl 12417
law 12443
subst 12420 12416 12391 12442 12444
* 17 357
= 11355 12446
spec 12409 17 12410
spec 12447 2447 12448
subst 12390 12417 12392 12445 12449
subst 12390 12392 12318 12415 12450
refl 12387
law 12452
subst 12389 12381 12318 12451 12453
+ 1 12384
= 12385 12455
spec 53 2444 1430
refl 12382
law 12458
subst 12456 11328 2444 12457 12459
subst 12386 12387 12375 12454 12460
* 11015 230
+ 12383 11355
= 12462 12463
* 11037 8
* 11037 5
+ 12466 11261
= 12465 12467
all 12468
spec 74 2444 1430
spec 12469 51 12470
spec 12464 2447 12471
subst 12374 12382 12375 12461 12472
subst 12374 12375 12332 12380 12473
refl 12371
law 12475
subst 12373 12365 12332 12474 12476
+ 1 12368
= 12369 12478
= 12367 1
* 51 2447
+ 1195 12481
* 51 3446
+ 1195 12483
= 12484 1
+ 51 12481
+ 51 12483
= 12487 230
spec 56 2447 1430
refl 12486
law 12490
subst 12488 12481 2447 12489 12491
+ 1 12483
= 12484 12493
refl 12482
law 12495
subst 12494 1195 51 1983 12496
subst 12485 12486 12327 12492 12497
spec 1995 2447 2001
subst 12480 12482 12327 12498 12499
refl 12366
law 12501
subst 12479 12364 12327 12500 12502
subst 12370 12371 12333 12477 12503
* 12329 1
+ 55 11355
= 12505 12506
spec 2019 2444 2020
spec 12507 12327 12508
subst 12331 12366 12333 12504 12509
subst 12331 12333 12321 12363 12510
* 12326 499
* 12329 3412
= 12513 12505
= 3412 1
+ 2447 51
+ 1 3446
= 12345 12517
spec 15 2447 1430
spec 12518 51 12519
s 2447
= 1 3450
= 3450 1
+ 2447 0
s 12524
= 3473 193
add0 2447
law 12527
refl 12525
law 12529
subst 12526 12524 2447 12528 12530
addS 2447 0
law 12532
subst 12523 12525 12521 12531 12533
refl 12516
law 12535
subst 12522 12516 12521 12534 12536
= 3412 193
refl 499
law 12539
subst 12538 70 2447 12433 12540
subst 12515 12521 12516 12537 12541
subst 12515 12516 12327 12520 12542
refl 12512
law 12544
subst 12514 499 12327 12543 12545
* 1 3412
= 12323 12547
= 12322 1
+ 2444 51
spec 12378 51 12379
s 2444
+ 11015 51
= 1 12553
= 12553 1
+ 2444 0
s 12556
+ 11015 0
s 12558
= 12559 193
add0 2444
law 12561
refl 12557
law 12563
subst 12560 12556 2444 12562 12564
addS 2444 0
law 12566
subst 12555 12557 12552 12565 12567
refl 12550
law 12569
subst 12554 12550 12552 12568 12570
= 12322 193
spec 12431 5 12432
refl 504
law 12574
subst 12572 69 2444 12573 12575
subst 12549 12552 12550 12571 12576
subst 12549 12550 12326 12551 12577
refl 505
law 12579
subst 12548 504 12326 12578 12580
subst 12325 12512 12328 12546 12581
subst 12325 12328 12321 12511 12582
subst 12324 505 12321 12583 12580
+ 12320 51
+ 3446 11015
+ 12334 12586
+ 12587 51
= 12588 1
+ 51 12319
+ 12318 12590
+ 12334 230
+ 51 12343
= 12592 12593
* 17 11039
+ 12595 8
+ 12595 1
+ 5 12597
= 12596 12598
all 12599
spec 34 12318 1430
spec 12600 51 12601
spec 12594 12319 12602
+ 12319 51
+ 12318 12604
+ 12586 51
+ 12334 12606
= 12607 12343
= 12606 1
+ 2447 12326
+ 3446 230
= 12611 12359
spec 12351 51 12352
spec 12612 2444 12613
+ 2447 12550
+ 3446 12553
= 12616 12345
refl 12615
law 12618
subst 12617 12550 12326 12551 12619
+ 12586 1
+ 3446 12376
= 12621 12622
+ 3451 5
+ 12624 1
= 12625 12348
all 12626
spec 23 2447 1430
spec 12627 2444 12628
spec 12623 51 12629
subst 12609 12615 12610 12620 12630
subst 12609 12610 12590 12614 12631
refl 12605
law 12633
subst 12608 12604 12590 12632 12634
+ 12587 1
+ 12334 12621
= 12636 12637
+ 12595 5
+ 12639 1
= 12640 12596
all 12641
spec 23 12318 1430
spec 12642 12319 12643
spec 12638 51 12644
subst 12589 12605 12591 12635 12645
subst 12589 12591 12321 12603 12646
s 12320
= 1 12588
+ 12320 0
s 12650
+ 12587 0
s 12652
= 12653 193
add0 12320
law 12655
refl 12651
law 12657
subst 12654 12650 12320 12656 12658
addS 12320 0
law 12660
subst 12589 12651 12648 12659 12661
refl 12585
law 12663
subst 12649 12585 12648 12662 12664
= 12315 193
= 12314 1
* 1 2444
+ 12668 5
+ 1 12669
* 17 12670
* 5 11015
+ 12672 17
+ 5 12673
* 112 12674
= 12675 1
* 17 12669
+ 70 12677
* 112 12673
+ 148 12679
= 12680 1
+ 2447 12677
+ 3446 12679
= 12683 12345
= 12679 1
* 17 12668
+ 12686 69
* 112 12672
+ 12688 449
= 12689 1
+ 12318 69
+ 12334 449
= 12692 12343
refl 12691
law 12694
subst 12693 69 2444 12573 12695
+ 1 449
= 12689 12697
= 12688 1
* 17 2444
* 1 12700
* 5 11702
= 12702 59
= 11702 1
* 2444 17
spec 12447 17 12448
* 69 17
= 11708 11502
refl 12707
law 12709
subst 12708 69 2444 12573 12710
= 1 11708
* 449 1
* 112 70
= 12713 12714
spec 11267 5 11268
spec 12715 17 12716
subst 12712 12707 12700 12717 12710
subst 12704 12707 12705 12711 12718
subst 12704 12705 12317 12706 12719
refl 12701
law 12721
subst 12703 12700 12317 12720 12722
* 2447 2444
spec 12425 2444 12426
* 70 2444
* 148 11015
= 12727 11016
refl 12726
law 12729
subst 12728 70 2447 12433 12730
= 1 12727
spec 12408 2444 12438
subst 12732 12726 12686 12733 12730
subst 12699 12726 12724 12731 12734
subst 12699 12724 12701 12725 12735
subst 12699 12701 12318 12723 12736
refl 12687
law 12738
subst 12698 12686 12318 12737 12739
subst 12690 12691 12332 12696 12740
+ 12672 1
* 112 12742
+ 12688 357
= 12743 12744
spec 11234 12668 11235
spec 12745 5 12746
subst 12685 12687 12332 12741 12747
refl 12682
law 12749
subst 12684 12677 12332 12748 12750
+ 1 12679
= 12680 12752
refl 12678
law 12754
subst 12753 70 2447 12433 12755
subst 12681 12682 12338 12751 12756
spec 11234 1 11235
spec 10423 12669 12758
subst 12676 12678 12338 12757 12759
subst 12676 12338 12320 12354 12760
= 12314 357
= 12313 1
+ 12669 1
+ 12673 5
= 12765 1
+ 12668 13
+ 12672 8
+ 5 12742
= 12768 12769
* 17 11037
+ 12771 8
+ 12771 1
+ 5 12773
= 12772 12774
all 12775
spec 34 12668 1430
spec 12776 1 12777
spec 12770 5 12778
+ 12668 8
+ 12672 18
= 12781 12742
refl 12780
law 12783
subst 12782 8 13 10601 12784
+ 12673 1
+ 12672 25
= 12786 12787
+ 12771 5
+ 12789 1
= 12790 12772
all 12791
spec 23 12668 1430
spec 12792 5 12793
spec 12788 1 12794
subst 12766 12780 12767 12785 12795
subst 12766 12767 12670 12779 12796
= 12313 13
= 12312 1
* 5 12327
* 17 3447
= 12801 1
+ 5 12668
spec 9744 12668 9745
* 5 2447
+ 3962 12805
* 17 3446
+ 10410 12807
= 12808 1
+ 5 12805
+ 17 12807
= 12811 25
= 12807 1
* 64 17
spec 11337 17 11338
* 59 17
* 69 112
= 12817 11502
refl 12816
law 12819
subst 12818 59 64 2450 12820
= 1 12817
spec 84 17 12411
subst 12822 12816 12805 12823 12820
subst 12813 12816 12814 12821 12824
subst 12813 12814 12668 12815 12825
refl 12810
law 12827
subst 12812 12805 12668 12826 12828
+ 1 12807
= 12808 12830
refl 12806
law 12832
subst 12831 3962 5 2502 12833
subst 12809 12810 12803 12829 12834
spec 10439 2447 10440
subst 12802 12806 12803 12835 12836
subst 12802 12803 12669 12804 12837
= 12312 70
refl 500
law 12840
subst 12839 499 12327 12543 12841
subst 12799 12800 12669 12838 12842
refl 501
law 12844
subst 12798 500 12669 12843 12845
subst 12763 12764 12670 12797 12846
refl 502
law 12848
subst 12762 501 12670 12847 12849
subst 12667 12671 12320 12761 12850
refl 503
law 12852
subst 12666 502 12320 12851 12853
subst 12316 12648 12585 12665 12854
subst 12316 12585 12321 12647 12855
subst 12316 12321 505 12584 12856
gen 12857
gen 12858
gen 12859
mp 509 12311 12860
intro 12861
* 6820 5
* 7701 1
s 12864
= 12863 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
= 58 465
imp 12873 89
all 12874
spec 8480 193 1430
spec 339 1 1430
mp 339 12876 12877
imp 725 186
imp 8341 12879
spec 3265 17 3267
spec 12880 112 12881
+ 193 5
= 12883 17
spec 514 5 1430
+ 6 17
= 12886 1
+ 51 13
+ 168 5
= 1 12889
= 12889 1
+ 51 17
+ 12892 5
= 12893 1
+ 51 18
= 12895 230
refl 1967
law 12897
subst 12896 8 13 10601 12898
+ 12892 1
+ 51 25
= 12900 12901
spec 1969 5 1970
spec 12902 1 12903
subst 12894 1967 12888 12899 12904
= 12889 13
spec 9744 51 9745
+ 17 51
= 1 12908
= 12908 1
s 4641
= 12911 193
add0 5
law 12913
refl 3284
law 12915
subst 12912 3283 5 12914 12916
addS 5 0
law 12918
subst 12910 3284 6 12917 12919
refl 3279
law 12921
subst 12909 3279 6 12920 12922
subst 5207 3279 1965 12907 12923
refl 7
law 12925
subst 12906 6 1965 12924 12926
subst 12891 1966 12888 12905 12927
subst 12890 7 12888 12928 12926
+ 230 5
spec 1968 5 3949
= 12886 42
refl 12883
law 12933
subst 12932 193 230 3305 12934
subst 12887 12930 12888 12931 12935
subst 12887 12888 7 12929 12936
subst 12887 7 17 1430 12937
mp 12884 12885 12938
intro 12939
mp 516 12882 12940
mp 2595 12941 1430
mp 2388 12878 12942
* 8630 5
s 12234
= 12944 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
* 6820 1
* 6819 6819
* 6819 12954
s 12955
= 12953 12956
imp 12957 89
all 12958
= 230 6819
imp 12960 89
all 12961
imp 12962 89
spec 447 477 1430
= 230 658
imp 12965 89
all 12966
imp 12967 89
imp 348 12968
imp 9926 12969
spec 355 168 1430
spec 12970 465 12971
mp 9922 12972 9957
mp 8527 12973 1430
mp 12963 12964 12974
* 653 780
s 12976
* 12977 5
s 12219
= 12978 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
* 651 8629
* 2902 12987
+ 12988 5
* 8630 12989
= 12990 12945
imp 12991 89
all 12992
imp 12993 89
* 399 6819
* 3411 12995
+ 12996 1
spec 12984 12997 1430
* 6820 12997
* 7701 12996
s 13000
= 12999 13001
spec 12992 12996 1430
= 12990 1
* 6820 12996
+ 13005 12953
* 8630 12988
+ 13007 12944
= 13008 1
+ 13005 12956
* 8629 8629
* 8629 13011
s 13012
+ 13007 13013
= 13014 1
* 606 12996
s 13016
+ 13005 13017
* 7639 12988
s 13019
+ 13007 13020
= 13021 1
+ 6820 606
* 13023 12996
s 13024
+ 8630 7639
* 13026 12988
s 13027
* 1 12988
s 13029
= 13028 13030
= 1 7730
= 7730 1
+ 399 168
* 13034 605
s 13035
+ 651 399
* 13037 612
s 13038
= 13039 1
+ 6819 606
s 13041
= 1 13026
+ 8630 1
+ 8629 1
s 13045
= 13044 13046
spec 11 6819 1430
spec 13047 606 13048
refl 13023
law 13050
subst 13043 13023 13042 13049 13051
= 13039 193
* 13037 1
+ 661 404
= 13054 13055
+ 653 5
* 13057 1
+ 9224 59
= 13058 13059
all 13060
spec 80 399 1430
spec 13061 168 13062
spec 13056 605 13063
refl 13036
law 13065
subst 13053 13035 13041 13064 13066
subst 13040 13042 13023 13052 13067
* 1 612
s 13069
= 7730 13070
+ 399 17
s 13072
= 1 13037
addS 399 17
law 13075
refl 13034
law 13077
subst 13074 13034 13073 13076 13078
= 653 193
+ 651 112
= 1 13081
refl 13072
law 13083
subst 13082 13072 127 1430 13084
refl 651
law 13086
subst 13080 127 13072 13085 13087
subst 10572 13073 13034 13079 13088
refl 7701
law 13090
subst 13071 651 13034 13089 13091
subst 13033 13036 13023 13068 13092
subst 13032 7701 13023 13093 13091
refl 13025
law 13095
subst 13031 13023 7701 13094 13096
+ 13005 13016
s 13098
+ 13007 13019
s 13100
= 13101 193
= 1 13027
* 13026 1
* 8630 1
* 7639 1
+ 13105 13106
= 13104 13107
+ 12977 5
* 13109 1
* 12977 1
+ 13111 59
= 13110 13112
all 13113
spec 80 6820 1430
spec 13114 606 13115
spec 13108 12996 13116
refl 13024
law 13118
subst 13103 13024 13098 13117 13119
refl 13099
law 13121
subst 13102 13098 13024 13120 13122
addS 13005 13016
law 13124
subst 13022 13099 13025 13123 13125
subst 13022 13025 13001 13097 13126
+ 13007 193
= 13014 13128
= 1 13019
= 13019 1
* 168 3411
* 605 12995
* 13132 13133
* 612 12987
* 1 13135
= 13136 13012
* 399 2902
= 1 13138
= 13138 1
* 168 5
* 399 13141
* 651 2893
= 13143 661
refl 13142
law 13145
subst 13144 13141 605 1430 13146
+ 12672 3446
+ 2444 13148
+ 5 13149
= 1 13143
= 13143 1
+ 5 2444
* 3599 13153
* 3601 11019
= 13155 1
+ 13153 13148
+ 11019 1
+ 17 12376
= 13158 13159
spec 10314 2444 10315
spec 13160 13148 13161
* 51 13153
* 112 13153
+ 13163 13164
* 51 11019
* 127 11019
+ 13166 13167
= 13168 1
+ 13153 13164
+ 11019 13167
= 13171 13158
= 13167 1
+ 3446 12672
spec 3454 12672 3455
* 112 2444
+ 148 13176
* 127 11015
+ 146 13178
= 13179 1
+ 3446 13176
+ 3451 13178
= 13182 3452
= 13178 1
* 5 449
* 17 2556
= 13186 70
refl 13185
law 13188
subst 13187 449 11015 11407 13189
* 3446 17
* 3451 1
* 17 3458
= 13192 13193
spec 12409 112 12410
spec 13194 17 13195
* 148 17
* 146 112
= 13198 11502
refl 13197
law 13200
subst 13199 148 3446 3462 13201
= 1 13198
* 146 1
* 127 70
= 13204 13205
spec 11718 5 11719
spec 13206 17 13207
subst 13203 13197 13176 13208 13201
subst 13184 13197 13191 13202 13209
subst 13184 13191 13185 13196 13210
subst 13184 13185 12672 13190 13211
refl 13181
law 13213
subst 13183 13176 12672 13212 13214
+ 1 13178
= 13179 13216
refl 13177
law 13218
subst 13217 148 3446 3462 13219
subst 13180 13181 13174 13215 13220
* 127 25
+ 146 3458
= 13222 13223
* 465 8
+ 2607 10563
= 13225 13226
all 13227
spec 74 112 1430
spec 13228 5 13229
spec 13224 2444 13230
subst 13173 13177 13174 13221 13231
subst 13173 13174 13148 13175 13232
refl 13170
law 13234
subst 13172 13164 13148 13233 13235
+ 1 13167
= 13168 13237
= 13166 1
* 51 2444
+ 231 13240
+ 3250 11788
= 13242 1
+ 5 13240
+ 17 11788
= 13245 25
spec 56 2444 1430
refl 13244
law 13248
subst 13246 13240 2444 13247 13249
+ 1 11788
= 13242 13251
refl 13241
law 13253
subst 13252 231 5 3615 13254
subst 13243 13244 13153 13250 13255
spec 11808 2444 11809
subst 13239 13241 13153 13256 13257
refl 13165
law 13259
subst 13238 13163 13153 13258 13260
subst 13169 13170 13157 13236 13261
spec 3622 13153 3623
subst 13156 13165 13157 13262 13263
subst 13156 13157 13150 13162 13264
* 3599 13141
* 3601 2893
= 13267 3620
= 2893 1
* 12892 5
* 3599 17
= 13271 1
+ 231 69
+ 3250 449
= 13274 1
+ 5 69
+ 17 449
= 13277 25
refl 13276
law 13279
subst 13278 69 2444 12573 13280
= 13274 12697
refl 13273
law 13283
subst 13282 231 5 3615 13284
subst 13275 13276 13153 13281 13285
= 11882 11885
spec 2019 17 2020
spec 13287 5 13288
subst 13272 13273 13153 13286 13289
= 2893 2447
= 399 1
spec 8156 51 8157
= 1 3628
= 3628 1
= 3637 193
refl 12911
law 13297
subst 13296 4641 17 4643 13298
addS 17 0
law 13300
subst 13295 12911 168 13299 13301
refl 12908
law 13303
subst 13294 12908 168 13302 13304
subst 13292 12908 12892 13293 13305
refl 13141
law 13307
subst 13291 168 12892 13306 13308
subst 13269 13270 13153 13290 13309
refl 13266
law 13311
subst 13268 13141 13153 13310 13312
* 1 2893
= 13143 13314
subst 13315 399 3599 3652 13146
subst 13152 13266 13154 13313 13316
subst 13152 13154 13150 13265 13317
subst 13151 13142 13150 13318 13146
* 12892 3596
+ 17 3451
* 3599 13321
= 13322 1
+ 2444 12672
+ 3596 13324
+ 11015 12771
+ 13321 13326
= 13327 1
+ 3446 13324
+ 5 13329
+ 3451 13326
+ 17 13331
= 13332 25
= 13331 1
+ 2444 13174
+ 3451 12771
+ 11015 13336
= 13337 12376
refl 13335
law 13339
subst 13338 13174 13148 13175 13340
+ 3451 12376
+ 11015 3452
= 13342 13343
+ 11148 8
+ 11148 1
+ 5 13346
= 13345 13347
all 13348
spec 34 3446 1430
spec 13349 2444 13350
spec 13344 12672 13351
subst 13334 13335 13149 13341 13352
refl 13330
law 13354
subst 13333 13329 13149 13353 13355
+ 13321 1
+ 17 3452
= 13357 13358
spec 10314 3446 10315
spec 13359 13324 13360
subst 13328 13330 13150 13356 13361
* 51 3596
* 17 3596
+ 13363 13364
* 51 13321
* 112 13321
+ 13366 13367
= 13368 1
+ 3596 13364
+ 13321 13367
= 13371 13357
= 13367 1
+ 69 12807
* 112 3451
+ 449 13375
= 13376 1
+ 2444 12807
+ 11015 13375
= 13379 12376
= 13375 1
* 2444 112
spec 12447 112 12448
* 449 127
= 13384 3459
refl 12817
law 13386
subst 13385 69 2444 12573 13387
= 1 13384
spec 12715 112 12716
subst 13389 12817 12807 13390 13387
subst 13381 12817 13382 13388 13391
subst 13381 13382 12672 13383 13392
refl 13378
law 13394
subst 13380 12807 12672 13393 13395
+ 1 13375
= 13376 13397
refl 13374
law 13399
subst 13398 69 2444 12573 13400
subst 13377 13378 13324 13396 13401
* 112 25
+ 449 357
= 13403 13404
spec 11234 5 11235
spec 13405 3446 13406
subst 13373 13374 13324 13402 13407
refl 13370
law 13409
subst 13372 13364 13324 13408 13410
+ 1 13367
= 13368 13412
= 13366 1
+ 231 12483
* 51 3451
+ 3250 13416
= 13417 1
+ 5 12483
+ 17 13416
= 13420 25
spec 56 3446 1430
refl 13419
law 13423
subst 13421 12483 3446 13422 13424
+ 1 13416
= 13417 13426
refl 13415
law 13428
subst 13427 231 5 3615 13429
subst 13418 13419 3596 13425 13430
spec 11808 3446 11809
subst 13414 13415 3596 13431 13432
refl 13365
law 13434
subst 13413 13363 3596 13433 13435
subst 13369 13370 13325 13411 13436
spec 13287 3596 13288
subst 13323 13365 13325 13437 13438
subst 13323 13325 13150 13362 13439
* 12892 3411
* 3599 2902
= 13442 11882
refl 13441
law 13444
subst 13443 3411 3596 3656 13445
* 1 2902
= 13138 13447
refl 13132
law 13449
subst 13448 168 12892 13306 13450
subst 13140 13441 13320 13446 13451
subst 13140 13320 13150 13440 13452
subst 13140 13150 13142 13319 13453
subst 13140 13142 6819 13147 13454
subst 13139 13132 6819 13455 13450
* 8629 1
= 13457 13012
= 1 13135
= 13135 1
* 605 399
* 13461 6819
* 612 651
* 13463 8629
* 1 8629
= 13464 13465
* 612 1
= 13467 13069
spec 66 605 1430
spec 13468 399 13469
refl 13462
law 13471
subst 13466 13461 6819 13470 13472
= 1 13464
* 13463 1
* 612 661
= 13475 13476
* 780 5
* 13478 1
* 780 59
= 13479 13480
all 13481
spec 86 605 1430
spec 13482 399 13483
spec 13477 6819 13484
subst 13474 13462 13133 13485 13472
subst 13460 13462 12954 13473 13486
refl 13133
law 13488
subst 13459 13133 12954 13487 13489
refl 12955
law 13491
subst 13458 12954 13133 13490 13492
subst 13137 6819 13132 13456 13493
* 2902 1
* 7639 13495
* 13138 13467
= 13496 13497
* 7685 59
* 780 1
* 658 13500
= 13499 13501
all 13502
* 2241 59
* 970 70
= 13504 13505
all 13506
all 13507
spec 455 168 1430
spec 13508 605 13509
spec 13503 3411 13510
spec 13498 12995 13511
subst 13131 13134 12955 13494 13512
refl 13016
law 13514
subst 13130 13016 12955 13513 13515
refl 13010
law 13517
subst 13129 12955 13016 13516 13518
subst 13015 13018 13001 13127 13519
+ 13007 1
= 13008 13521
refl 13006
law 13523
subst 13522 12953 12956 1430 13524
subst 13009 13010 13001 13520 13525
+ 12988 1
* 8630 13527
+ 13007 13105
= 13528 13529
* 12977 8
+ 12978 13111
= 13531 13532
all 13533
spec 74 6820 1430
spec 13534 12996 13535
spec 13530 1 13536
subst 13004 13006 13001 13526 13537
mp 13002 13003 13538
intro 13539
mp 12994 12998 13540
intro 13541
mp 12986 1430 13542
intro 13543
gen 13544
mp 12959 12975 13545
intro 13546
dne 13547
mp 12952 1430 13548
intro 13549
gen 13550
mp 12875 12943 13551
intro 13552
dne 13553
mp 12872 1430 13554
intro 13555
gen 13556
mp 221 1430 13557
intro 13558
dne 13559
intro 13560
intro 13561
intro 13562
intro 13563
gen 13564
gen 13565
gen 13566
gen 13567
mp 498 12862 13568
intro 13569
* 2556 69
= 13571 1
* 112 83
* 112 69
* 127 13574
= 13575 1
* 112 11336
* 146 148
= 1 13578
spec 13206 70 13207
refl 451
law 13581
subst 13579 451 13577 13580 13582
= 13575 3458
= 13574 1
* 17 148
= 1 13586
= 13586 1
= 13586 70
refl 11336
law 13590
subst 13589 70 2447 12433 13591
subst 13588 12805 12668 12826 13592
subst 13587 11336 12668 13593 13591
* 17 64
= 13176 1
* 1 69
= 13185 59
refl 13597
law 13599
subst 13598 69 2444 12573 13600
* 2447 5
spec 12425 5 12426
* 70 5
= 13197 2447
refl 13604
law 13606
subst 13605 70 2447 12433 13607
= 1 13197
spec 12408 5 12438
subst 13609 13604 13595 13610 13607
subst 13596 13604 13602 13608 13611
subst 13596 13602 13597 13603 13612
subst 13596 13597 12668 13601 13613
= 13574 357
refl 83
law 13616
subst 13615 59 64 2450 13617
subst 13585 13595 12668 13614 13618
subst 13585 12668 11336 13594 13619
refl 13573
law 13621
subst 13584 83 11336 13620 13622
subst 13576 13577 451 13583 13623
spec 11717 59 11720
subst 13572 13573 451 13624 13625
gen 13626
gen 13627
gen 13628
gen 13629
mp 456 13570 13630
intro 13631
spec 438 1 1430
mp 348 13633 1430
* 168 1
* 17 1350
s 13636
= 13635 13637
imp 13638 89
all 13639
imp 13640 89
s 59
* 6 13642
= 13643 442
spec 13639 13642 1430
s 64
* 193 13646
* 1 2219
s 13648
= 13647 13649
subst 277 5 193 1430 2953
* 6 5
s 13652
* 284 13653
= 13654 1
+ 2219 13648
+ 2219 13656
+ 2219 13657
+ 1 13658
+ 1 13659
+ 1 13660
+ 51 13661
+ 51 13662
* 193 2849
s 13664
* 6 1205
s 13666
= 1 13667
= 13667 1
+ 13662 51
+ 440 441
+ 440 13671
+ 440 13672
+ 5 13673
+ 5 13674
+ 5 13675
+ 51 13676
+ 13677 51
= 13678 1
+ 13661 51
+ 51 13680
+ 13676 51
+ 51 13682
= 13683 230
= 13682 1
+ 51 13660
+ 1 13686
spec 11838 13660 11840
+ 13660 51
+ 1 13689
+ 13675 51
+ 5 13691
= 13692 8
= 13691 1
+ 51 13659
+ 1 13695
spec 11838 13659 11840
+ 13659 51
+ 1 13698
+ 13674 51
+ 5 13700
= 13701 8
= 13700 1
+ 51 13658
+ 1 13704
spec 11838 13658 11840
+ 13658 51
+ 1 13707
+ 13673 51
+ 5 13709
= 13710 8
= 13709 1
+ 51 13657
+ 2219 13713
+ 440 230
= 13715 4058
spec 4049 51 4050
spec 13716 13657 13717
+ 13657 51
+ 2219 13719
+ 13672 51
+ 440 13721
= 13722 1211
= 13721 1
+ 51 13656
+ 2219 13725
spec 13716 13656 13717
+ 13656 51
+ 2219 13728
+ 13671 51
+ 440 13730
= 13731 1211
= 13730 1
+ 51 13648
+ 2219 13734
spec 13716 13648 13717
+ 13648 51
+ 2219 13737
+ 441 51
+ 440 13739
= 13740 1211
+ 441 1
+ 1 441
= 13742 13743
spec 15 13648 1430
spec 13744 51 13745
refl 13738
law 13747
subst 13741 13737 13734 13746 13748
+ 13671 1
+ 440 13742
= 13750 13751
+ 1350 5
+ 13753 1
= 13754 4046
all 13755
spec 23 2219 1430
spec 13756 13648 13757
spec 13752 51 13758
subst 13733 13738 13735 13749 13759
subst 13733 13735 13725 13736 13760
refl 13729
law 13762
subst 13732 13728 13725 13761 13763
+ 13672 1
+ 440 13750
= 13765 13766
spec 13756 13656 13757
spec 13767 51 13768
subst 13724 13729 13726 13764 13769
subst 13724 13726 13713 13727 13770
refl 13720
law 13772
subst 13723 13719 13713 13771 13773
+ 13673 1
+ 440 13765
= 13775 13776
spec 13756 13657 13757
spec 13777 51 13778
subst 13712 13720 13714 13774 13779
subst 13712 13714 13704 13718 13780
refl 13708
law 13782
subst 13711 13707 13704 13781 13783
+ 13674 1
+ 5 13775
= 13785 13786
spec 22 13658 10357
spec 13787 51 13788
subst 13703 13708 13705 13784 13789
subst 13703 13705 13695 13706 13790
refl 13699
law 13792
subst 13702 13698 13695 13791 13793
+ 13675 1
+ 5 13785
= 13795 13796
spec 22 13659 10357
spec 13797 51 13798
subst 13694 13699 13696 13794 13799
subst 13694 13696 13686 13697 13800
refl 13690
law 13802
subst 13693 13689 13686 13801 13803
+ 13676 1
+ 5 13795
= 13805 13806
spec 22 13660 10357
spec 13807 51 13808
subst 13685 13690 13687 13804 13809
subst 13685 13687 13662 13688 13810
refl 13681
law 13812
subst 13684 13680 13662 13811 13813
+ 13677 1
+ 51 13805
= 13815 13816
spec 1969 13661 1970
spec 13817 51 13818
subst 13679 13681 13663 13814 13819
s 13662
= 1 13678
+ 13662 0
s 13823
+ 13677 0
s 13825
= 13826 193
add0 13662
law 13828
refl 13824
law 13830
subst 13827 13823 13662 13829 13831
addS 13662 0
law 13833
subst 13679 13824 13821 13832 13834
refl 13670
law 13836
subst 13822 13670 13821 13835 13837
= 13667 193
= 13666 1
* 230 3943
+ 5 440
+ 5 13842
+ 51 13843
* 1965 13844
= 13845 1
+ 1 13657
+ 3943 13847
+ 5 13672
+ 13844 13849
= 13850 1
+ 3942 13847
+ 51 13852
+ 13843 13849
+ 51 13854
= 13855 230
= 13854 1
+ 3941 13847
+ 1 13858
+ 13842 13849
+ 5 13860
= 13861 8
= 13860 1
+ 2219 13847
+ 1 13864
+ 440 13849
+ 5 13866
= 13867 8
spec 4045 13657 4051
refl 13865
law 13870
subst 13868 13864 13659 13869 13871
+ 13842 1
= 13873 4044
spec 22 2219 10357
spec 13874 13847 13875
subst 13863 13865 13660 13872 13876
refl 13859
law 13878
subst 13862 13858 13660 13877 13879
+ 13843 1
+ 5 13873
= 13881 13882
spec 22 3941 10357
spec 13883 13847 13884
subst 13857 13859 13661 13880 13885
refl 13853
law 13887
subst 13856 13852 13661 13886 13888
+ 13844 1
+ 51 13881
= 13890 13891
spec 1969 3942 1970
spec 13892 13847 13893
subst 13851 13853 13662 13889 13894
* 51 3943
* 1 3943
+ 13896 13897
* 51 13844
* 5 13844
+ 13899 13900
= 13901 1
+ 3943 13897
+ 13844 13900
= 13904 13890
= 13900 1
* 1 3942
+ 52 13907
* 5 13843
+ 3962 13909
= 13910 1
+ 1 13907
+ 5 13909
= 13913 8
= 13909 1
* 1 3941
+ 2219 13916
* 5 13842
+ 440 13918
= 13919 1211
* 5 8
+ 440 59
= 13921 13922
spec 73 1 3973
spec 13923 2219 13924
refl 13917
law 13926
subst 13920 13916 13656 13925 13927
spec 13923 3941 13924
subst 13915 13917 13657 13928 13929
refl 13912
law 13931
subst 13914 13907 13657 13930 13932
+ 1 13909
= 13910 13934
refl 13908
law 13936
subst 13935 52 1 3966 13937
subst 13911 13912 13847 13933 13938
spec 3972 3942 3974
subst 13906 13908 13847 13939 13940
refl 13903
law 13942
subst 13905 13897 13847 13941 13943
+ 1 13900
= 13901 13945
= 13899 1
* 51 3942
+ 1195 13948
* 51 13843
+ 1195 13950
= 13951 1
+ 51 13948
+ 51 13950
= 13954 230
= 13950 1
* 51 3941
+ 55 13957
* 51 13842
+ 231 13959
= 13960 1
+ 1 13957
+ 5 13959
= 13963 8
= 13959 1
* 51 2219
+ 55 13966
* 51 440
+ 231 13968
= 13969 1
+ 1 13966
+ 5 13968
= 13972 8
spec 56 2219 1430
refl 13971
law 13975
subst 13973 13966 2219 13974 13976
+ 1 13968
= 13969 13978
refl 13967
law 13980
subst 13979 55 1 3298 13981
subst 13970 13971 3941 13977 13982
spec 1999 1 2000
spec 1998 2219 13984
subst 13965 13967 3941 13983 13985
refl 13962
law 13987
subst 13964 13957 3941 13986 13988
+ 1 13959
= 13960 13990
refl 13958
law 13992
subst 13991 55 1 3298 13993
subst 13961 13962 3942 13989 13994
spec 1998 3941 13984
subst 13956 13958 3942 13995 13996
refl 13953
law 13998
subst 13955 13948 3942 13997 13999
+ 1 13950
= 13951 14001
refl 13949
law 14003
subst 14002 1195 51 1983 14004
subst 13952 13953 3943 14000 14005
spec 1995 3942 2001
subst 13947 13949 3943 14006 14007
refl 13898
law 14009
subst 13946 13896 3943 14008 14010
subst 13902 13903 13848 13944 14011
spec 2018 3943 4003
subst 13846 13898 13848 14012 14013
subst 13846 13848 13662 13895 14014
* 230 2849
* 1965 1205
= 14017 2016
refl 14016
law 14019
subst 14018 2849 3943 4019 14020
* 1 1205
= 13666 14022
refl 13664
law 14024
subst 14023 193 230 3305 14025
subst 13840 14016 13841 14021 14026
subst 13840 13841 13662 14015 14027
refl 13665
law 14029
subst 13839 13664 13662 14028 14030
subst 13669 13821 13670 13838 14031
subst 13669 13670 13663 13820 14032
subst 13668 13665 13663 14033 14030
+ 51 3941
* 1963 14035
+ 51 1965
+ 51 13842
* 14037 14038
= 14039 1
+ 1 13847
+ 51 14041
+ 14035 14042
+ 5 13849
+ 51 14044
+ 14038 14045
= 14046 1
+ 3941 14042
+ 51 14048
+ 13842 14045
+ 51 14050
= 14051 230
= 14050 1
+ 2219 14042
+ 1 14054
+ 440 14045
+ 5 14056
= 14057 8
= 14056 1
+ 2219 14041
+ 51 14060
+ 440 14044
+ 51 14062
= 14063 230
= 14062 1
spec 4045 13847 4051
subst 14065 13865 13660 13872 14066
refl 14061
law 14068
subst 14064 14060 13660 14067 14069
spec 13716 14041 13717
subst 14059 14061 13686 14070 14071
refl 14055
law 14073
subst 14058 14054 13686 14072 14074
spec 13874 14042 13875
subst 14053 14055 13687 14075 14076
subst 14053 13687 13662 13688 14077
refl 14049
law 14079
subst 14052 14048 13662 14078 14080
+ 14038 1
+ 51 13873
= 14082 14083
spec 1969 3941 1970
spec 14084 14042 14085
subst 14047 14049 13663 14081 14086
* 51 14035
* 230 14035
+ 14088 14089
* 51 14038
* 1965 14038
+ 14091 14092
= 14093 1
+ 14035 14089
+ 14038 14092
= 14096 14082
= 14092 1
+ 1 13656
+ 14035 14099
+ 5 13671
+ 14038 14101
= 14102 1
+ 3941 14099
+ 51 14104
+ 13842 14101
+ 51 14106
= 14107 230
= 14106 1
+ 2219 14099
+ 1 14110
+ 440 14101
+ 5 14112
= 14113 8
spec 4045 13656 4051
refl 14111
law 14116
subst 14114 14110 13847 14115 14117
spec 13874 14099 13875
subst 14109 14111 14041 14118 14119
refl 14105
law 14121
subst 14108 14104 14041 14120 14122
spec 14084 14099 14085
subst 14103 14105 14042 14123 14124
* 1 14035
+ 14088 14126
* 5 14038
+ 14091 14128
= 14129 1
+ 14035 14126
+ 14038 14128
= 14132 14082
= 14128 1
+ 52 13916
+ 3962 13918
= 14136 1
+ 1 13916
+ 5 13918
= 14139 8
refl 14138
law 14141
subst 14140 13916 13656 13925 14142
+ 1 13918
= 14136 14144
refl 14135
law 14146
subst 14145 52 1 3966 14147
subst 14137 14138 14099 14143 14148
spec 3972 3941 3974
subst 14134 14135 14099 14149 14150
refl 14131
law 14152
subst 14133 14126 14099 14151 14153
+ 1 14128
= 14129 14155
= 14091 1
+ 1195 13957
+ 1195 13959
= 14159 1
+ 51 13957
+ 51 13959
= 14162 230
refl 14161
law 14164
subst 14163 13957 3941 13986 14165
= 14159 13990
refl 14158
law 14168
subst 14167 1195 51 1983 14169
subst 14160 14161 14035 14166 14170
spec 1995 3941 2001
subst 14157 14158 14035 14171 14172
refl 14127
law 14174
subst 14156 14088 14035 14173 14175
subst 14130 14131 14100 14154 14176
spec 2018 14035 4003
subst 14098 14127 14100 14177 14178
subst 14098 14100 14042 14125 14179
refl 14095
law 14181
subst 14097 14089 14042 14180 14182
+ 1 14092
= 14093 14184
refl 14090
law 14186
subst 14185 14088 14035 14173 14187
subst 14094 14095 14043 14183 14188
* 14037 1
+ 55 2016
= 14190 14191
spec 2019 230 2020
spec 14192 14035 14193
subst 14040 14090 14043 14189 14194
subst 14040 14043 13663 14087 14195
* 193 1
s 14197
* 1963 14198
* 14037 13653
= 14200 14190
= 13653 1
+ 3941 51
+ 13842 51
= 14204 1
+ 1 4021
spec 11838 2219 11840
+ 1 4066
+ 5 4068
= 14209 8
refl 14208
law 14211
subst 14210 4066 4021 4067 14212
spec 13874 51 13875
subst 14205 14208 14206 14213 14214
subst 14205 14206 14035 14207 14215
s 3941
= 1 14204
+ 3941 0
s 14219
+ 13842 0
s 14221
= 14222 193
add0 3941
law 14224
refl 14220
law 14226
subst 14223 14219 3941 14225 14227
addS 3941 0
law 14229
subst 14205 14220 14217 14228 14230
refl 14203
law 14232
subst 14218 14203 14217 14231 14233
= 13653 193
= 13652 1
* 230 1
* 1965 5
= 14238 1
+ 55 2219
+ 231 440
= 14241 3964
refl 14240
law 14243
subst 14242 55 1 3298 14244
spec 2018 1 4003
subst 14239 14240 3941 14245 14246
= 13652 64
refl 14197
law 14249
subst 14248 193 230 3305 14250
subst 14236 14237 3941 14247 14251
refl 14198
law 14253
subst 14235 14197 3941 14252 14254
subst 14202 14217 14203 14234 14255
subst 14202 14203 14035 14216 14256
refl 14199
law 14258
subst 14201 14198 14035 14257 14259
* 1 13653
= 13654 14261
s 193
= 284 1
+ 230 51
+ 1965 51
= 14266 1
+ 51 2053
+ 51 3279
= 14269 230
refl 14268
law 14271
subst 14270 2053 230 3278 14272
spec 1968 51 3949
subst 14267 14268 1963 14273 14274
s 230
= 1 14266
+ 230 0
s 14278
+ 1965 0
s 14280
= 14281 193
add0 230
law 14283
refl 14279
law 14285
subst 14282 14278 230 14284 14286
addS 230 0
law 14288
subst 14267 14279 14276 14287 14289
refl 14265
law 14291
subst 14277 14265 14276 14290 14292
= 284 193
refl 14263
law 14295
subst 14294 193 230 3305 14296
subst 14264 14276 14265 14293 14297
subst 14264 14265 1963 14275 14298
* 14263 14198
refl 14300
law 14301
subst 14262 14263 1963 14299 14302
subst 13655 14199 14036 14260 14303
subst 13655 14036 13663 14196 14304
subst 13655 13663 13665 14034 14305
subst 13650 193 5 13651 14306
mp 13644 13645 14307
intro 14308
mp 13641 1430 14309
intro 14310
gen 14311
mp 196 13634 14312
intro 14313
dne 14314
intro 14315
gen 14316
mp 448 13632 14317
intro 14318
spec 198 1 1430
spec 2459 1 2460
mp 348 14321 1430
subst 1090 1 0 1430 2500
mp 2431 14322 14323
intro 14324
mp 192 14320 14325
intro 14326
gen 14327
mp 439 14319 14328
intro 14329
imp 426 89
all 14331
= 9018 17
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 706 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
* 193 5
spec 416 14343 1430
spec 14342 17 14344
imp 714 89
all 14346
imp 14347 89
spec 14346 1 1430
imp 9025 714
* 478 1
+ 14351 5
= 14352 605
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 6498 14357
imp 14358 89
imp 14359 6507
all 14360
= 419 612
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 255 14366
imp 14367 89
= 612 257
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 255 14373
imp 14374 89
imp 14368 14375
all 14376
all 14377
spec 430 112 1430
spec 14378 17 14379
spec 14361 5 14380
spec 14350 1 14381
mp 426 14382 1430
mp 264 14349 14383
intro 14384
mp 14348 1430 14385
intro 14386
gen 14387
mp 14332 14345 14388
intro 14389
dne 14390
gen 14391
gen 14392
gen 14393
mp 437 14330 14394
intro 14395
mp 425 1430 9164
intro 14397
dne 14398
mp 255 1430 14399
mp 423 1430 1430
intro 14401
intro 14402
mp 425 1430 14403
intro 14404
dne 14405
spec 557 1 1430
= 465 1
= 1 9177
subst 14409 419 127 1430 9187
subst 14408 419 257 9188 14410
mp 258 14407 14411
intro 14412
mp 559 1430 14413
intro 14414
gen 14415
mp 422 14406 14416
intro 14417
dne 14418
mp 261 14400 14419
intro 14420
intro 14421
gen 14422
gen 14423
gen 14424
gen 14425
mp 431 14396 14426
intro 14427
= 405 168
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 403 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 415 14438
all 14439
= 7 168
imp 14441 89
all 14442
imp 14443 89
+ 13635 5
= 14445 0
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 14444 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
ind 415
+ 58 0
= 14457 0
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 339 14462
imp 14463 89
spec 14453 0 1430
mp 339 1430 12877
* 193 0
+ 14467 0
= 14468 0
spec 14459 0 1430
* 6 0
+ 14471 0
= 14472 1
mul0 193
law 14474
add0 14467
law 14476
subst 14473 14467 0 14475 14477
mp 14469 14470 14478
intro 14479
mp 14461 14466 14480
intro 14481
mp 14464 14465 14482
intro 14483
mp 14455 14456 14484
+ 661 5
= 14486 399
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 11993 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
mp 409 1430 1430
intro 14497
intro 14498
mp 411 1430 14499
intro 14500
dne 14501
+ 9224 5
= 14503 651
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 12079 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
= 6 399
imp 14514 89
= 3771 651
imp 14516 89
all 14517
imp 14518 89
+ 661 168
= 14520 399
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14519 14525
imp 14526 89
spec 14511 6 1430
imp 5207 89
imp 14529 3866
imp 2135 14530
spec 210 6 1430
spec 14531 399 14532
mp 8357 14533 1430
mp 14515 14534 1430
mp 14519 1430 14535
+ 404 6
= 14537 168
spec 14522 1 1430
+ 658 168
= 14540 1
s 405
s 9209
= 14543 193
refl 14542
law 14545
subst 14544 405 17 1430 14546
addS 404 5
law 14548
subst 14541 14542 168 14547 14549
mp 14538 14539 14550
intro 14551
mp 14524 14536 14552
intro 14553
mp 14527 14528 14554
intro 14555
mp 14513 1430 14556
intro 14557
+ 661 0
= 14559 399
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 9926 14564
imp 14565 89
spec 14511 0 1430
spec 339 112 1430
mp 9926 1430 14568
* 399 193
+ 14570 0
= 14571 168
spec 14561 193 1430
+ 9644 0
= 14574 1
+ 404 399
= 9491 1
+ 64 1
+ 64 168
= 14578 14579
= 1 651
subst 5112 6 399 1430 5621
refl 399
law 14583
subst 14581 399 6 14582 14584
+ 58 6
refl 14586
law 14587
subst 14580 6 399 14585 14588
subst 14577 14537 168 14550 14589
mulS 399 1
law 14591
add0 14570
law 14593
subst 14575 14570 14576 14592 14594
subst 14575 14576 168 14590 14595
mp 14572 14573 14596
intro 14597
mp 14563 14569 14598
intro 14599
mp 14566 14567 14600
intro 14601
mp 14513 1430 14602
intro 14603
mp 14515 14558 14604
intro 14605
dne 14606
mp 14513 1430 14607
intro 14608
gen 14609
mp 408 14502 14610
intro 14611
dne 14612
intro 14613
mp 411 1430 9382
intro 14615
dne 14616
mp 403 14614 14617
mp 14496 1430 14618
intro 14619
gen 14620
mp 414 1430 14621
intro 14622
dne 14623
intro 14624
gen 14625
mp 14440 14485 14626
gen 14627
mp 417 14428 14628
intro 14629
imp 3871 384
imp 348 14631
all 14632
imp 14633 388
imp 14634 89
imp 14635 89
imp 348 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 396 14641
all 14642
imp 1826 384
imp 348 14644
all 14645
imp 14646 200
imp 14647 89
imp 14648 89
imp 348 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
ind 396
= 59 168
imp 14656 89
all 14657
imp 14658 89
imp 1826 14659
imp 348 14660
all 14661
imp 102 89
imp 14662 14663
imp 14664 89
imp 14665 89
imp 339 14666
imp 14667 89
spec 14652 193 1430
spec 2470 1 2471
spec 2469 0 14670
mp 348 14671 1430
mp 1826 14672 1430
mp 1481 1482 14673
intro 14674
dne 14675
intro 14676
intro 14677
gen 14678
mp 14662 1430 14679
mp 102 14680 9000
intro 14681
mp 14665 14466 14682
intro 14683
mp 14668 14669 14684
intro 14685
mp 14654 14655 14686
= 8 651
imp 14688 89
all 14689
imp 14690 89
imp 14691 384
imp 348 14692
all 14693
imp 14694 2635
imp 14695 89
imp 14696 89
imp 348 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
* 5 168
= 230 14703
imp 14704 89
all 14705
imp 14706 89
* 17 399
= 59 14708
imp 14709 89
all 14710
imp 14711 89
imp 3871 14712
imp 348 14713
all 14714
= 113 14703
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14715 14720
imp 14721 89
imp 14722 89
imp 14707 14723
imp 14724 89
spec 14700 4013 1430
= 230 168
imp 14727 89
all 14728
imp 14729 89
spec 355 1 1430
spec 354 6 14731
mp 348 14732 1430
spec 339 5 1430
mp 14730 14733 14734
mp 14707 1430 14735
imp 5112 89
= 70 148
imp 14738 89
all 14739
imp 14740 89
imp 2349 14741
spec 368 1 1430
spec 367 5 14743
spec 14742 168 14744
imp 464 274
imp 348 14746
spec 14747 1 1430
mp 348 14748 1430
spec 216 17 1435
spec 209 168 2966
mp 3871 14751 1430
mp 14737 14752 1430
mp 403 14750 14753
mp 380 14749 14754
mp 384 14745 14755
mp 14712 1430 14756
intro 14757
= 64 14703
spec 14710 5 1430
= 2447 14708
subst 1090 1 168 1430 2500
* 1 399
= 404 14763
spec 66 168 1430
spec 14764 5 14765
subst 14761 168 1 14762 14766
mp 14759 14760 14767
intro 14768
mp 14712 1430 14769
intro 14770
mp 14737 14758 14771
intro 14772
dne 14773
intro 14774
intro 14775
gen 14776
mp 14715 1430 14777
= 8 14703
imp 14779 89
all 14780
imp 14781 89
spec 4698 4013 4699
mp 121 14783 1430
spec 375 1 1430
spec 374 6 14785
mp 14730 14786 14734
mp 14782 14784 14787
mp 14719 14778 14788
intro 14789
mp 14722 14736 14790
intro 14791
mp 14725 14726 14792
intro 14793
intro 14794
mp 121 1430 1430
intro 14796
intro 14797
mp 389 1430 14798
intro 14799
dne 14800
mp 121 14795 14801
intro 14802
mp 387 1430 1430
intro 14804
intro 14805
mp 389 1430 14806
intro 14807
dne 14808
mp 387 14803 14809
intro 14810
mp 390 1430 1430
intro 14812
intro 14813
mp 392 1430 14814
intro 14815
dne 14816
mp 390 14811 14817
intro 14818
mp 392 1430 8319
intro 14820
dne 14821
mp 348 14819 14822
intro 14823
mp 393 14824 1430
mp 14702 1430 14825
intro 14826
gen 14827
mp 395 1430 14828
intro 14829
dne 14830
intro 14831
gen 14832
mp 14643 14687 14833
gen 14834
mp 398 14630 14835
intro 14836
+ 10410 1
= 14838 69
imp 14839 89
all 14840
imp 14841 89
= 25 10410
imp 14843 89
all 14844
imp 14845 89
= 113 11221
imp 14847 89
all 14848
imp 14849 89
+ 11221 1
= 14851 5
imp 14852 89
all 14853
imp 14854 89
imp 14855 121
imp 14850 14856
spec 5202 3962 5203
spec 14857 59 14858
= 5 3962
spec 4557 3962 4558
= 1 10410
refl 3962
law 14863
subst 14862 3962 5 2502 14864
mp 14860 14861 14865
mp 14846 14859 14866
= 14851 148
imp 14868 89
all 14869
imp 14870 89
imp 348 14871
imp 2703 14872
= 147 2596
imp 14874 89
all 14875
imp 14876 89
imp 108 14877
imp 2707 14878
all 14879
spec 2629 5 2630
spec 14880 51 14881
spec 14873 1 14882
mp 2591 14883 2641
mp 348 14884 1430
mp 14842 14867 14885
intro 14886
gen 14887
gen 14888
mp 376 14837 14889
intro 14890
= 3458 449
imp 14892 89
all 14893
imp 14894 89
* 112 64
= 14896 69
spec 14893 64 1430
* 127 2444
= 14899 1
* 357 5
* 2596 17
= 14902 2447
refl 14901
law 14904
subst 14903 357 17 1430 14905
= 1 14902
spec 11718 1 11719
spec 11266 5 14908
subst 14907 14901 14896 14909 14905
subst 14900 14901 69 14906 14910
mp 14897 14898 14911
intro 14912
mp 14895 1430 14913
intro 14914
gen 14915
mp 360 1430 14916
intro 14917
dne 14918
intro 14919
gen 14920
gen 14921
gen 14922
mp 369 14891 14923
intro 14924
+ 1195 1
= 14926 69
imp 14927 89
all 14928
imp 14929 89
= 14926 5
imp 14931 89
all 14932
imp 14933 89
imp 14934 348
imp 1199 14935
spec 2470 1195 2471
spec 14936 59 14937
= 51 1195
imp 2425 348
spec 110 51 1430
spec 14940 1195 14941
mp 14939 14942 4121
mp 1199 14938 14943
= 14926 148
imp 14945 89
all 14946
imp 14947 89
imp 348 14948
imp 586 14949
= 9937 2596
imp 14951 89
all 14952
imp 14953 89
imp 108 14954
imp 460 14955
all 14956
spec 9952 5 9953
spec 14957 51 14958
spec 14950 1 14959
mp 344 14960 1430
mp 348 14961 1430
mp 14930 14944 14962
intro 14963
intro 14964
gen 14965
gen 14966
mp 356 14925 14967
intro 14968
imp 97 339
spec 175 0 1430
spec 14970 1 14971
mp 97 14972 1883
gen 14973
mp 340 14969 14974
intro 14975
= 0 238
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 236 14981
imp 14982 89
= 0 294
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 292 14988
imp 14989 89
imp 283 14990
= 0 308
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
imp 307 14996
imp 14997 89
imp 303 14998
imp 14999 89
imp 14991 15000
imp 15001 89
imp 8385 15002
imp 249 15003
all 15004
all 15005
imp 14983 89
imp 15006 15007
imp 15008 89
imp 15009 89
imp 14983 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
spec 333 0 1430
* 51 0
s 15017
= 230 15018
imp 15019 89
all 15020
imp 15021 89
* 1 15018
+ 15023 0
= 0 15024
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
imp 15022 15029
imp 15030 89
* 168 0
s 15032
= 7 15033
imp 15034 89
all 15035
imp 15036 89
* 1 15033
+ 15038 5
= 0 15039
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 15037 15044
imp 15045 89
* 286 0
s 15047
= 285 15048
imp 15049 89
all 15050
imp 15051 89
* 1 15048
+ 15053 6
= 0 15054
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 15052 15059
imp 15060 89
imp 283 15061
= 7 15048
imp 15063 89
all 15064
imp 15065 89
+ 15053 5
= 0 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15066 15072
imp 15073 89
imp 303 15074
imp 15075 89
imp 15062 15076
imp 15077 89
imp 15046 15078
imp 249 15079
all 15080
all 15081
imp 15031 89
imp 15082 15083
imp 15084 89
imp 15085 89
imp 15031 15086
imp 15087 89
spec 15013 0 1430
= 1921 15018
spec 15020 0 1430
= 1 15018
= 15018 193
mul0 51
law 15094
refl 15018
law 15096
subst 15093 15017 0 15095 15097
subst 15092 15018 51 15098 15097
subst 4117 51 15018 15099 1925
mp 15090 15091 15100
intro 15101
mp 15022 1430 15102
* 0 15018
+ 15104 0
= 0 15105
spec 15026 0 1430
= 1 15105
= 15105 1
= 15105 1941
= 15104 1
* 0 51
spec 49 51 1430
= 15104 48
refl 15104
law 15115
subst 15114 15018 51 15098 15116
subst 15111 15112 0 15113 15117
refl 15105
law 15119
subst 15110 15104 0 15118 15120
subst 15109 4102 0 4104 15121
subst 15108 15105 0 15122 15120
mp 15106 15107 15123
intro 15124
mp 15028 15103 15125
intro 15126
mp 15031 1430 15127
mp 15082 1430 8408
mp 15031 15129 15127
intro 15130
mp 15085 15128 15131
intro 15132
mp 15088 15089 15133
intro 15134
mp 15015 15016 15135
intro 15136
mp 335 14976 15137
intro 15138
mp 186 1430 9723
intro 15140
dne 15141
intro 15142
gen 15143
gen 15144
mp 229 15139 15145
intro 15146
imp 388 380
spec 206 5 1430
spec 15148 1 15149
mp 200 15150 1430
mp 204 2967 15151
subst 1090 1 5 1430 2500
mp 104 4559 15153
mp 108 1430 15154
intro 15155
mp 1309 15152 15156
intro 15157
gen 15158
gen 15159
mp 225 15147 15160
intro 15161
+ 12908 1
= 15163 3279
imp 15164 89
all 15165
imp 15166 89
= 11101 18
imp 15168 89
all 15169
imp 15170 89
imp 15171 4696
all 15172
spec 166 5 1430
spec 15173 1 15174
spec 164 51 15175
= 169 3279
imp 15177 89
all 15178
imp 15179 89
= 15163 168
imp 15181 89
all 15182
imp 15183 89
+ 3628 1
= 15185 399
imp 15186 89
all 15187
imp 15188 89
= 15185 5
imp 15190 89
all 15191
imp 15192 89
imp 2135 15193
imp 15189 15194
+ 3633 1
= 15196 17
imp 15197 89
all 15198
imp 15199 89
= 15196 5
imp 15201 89
all 15202
imp 15203 89
imp 108 15204
imp 15200 15205
all 15206
spec 125 3279 1430
spec 15207 6 15208
spec 15195 2053 15209
= 3279 6
imp 12910 15193
spec 110 3279 1430
spec 15212 6 15213
subst 5112 6 1965 12924 5621
subst 12910 1965 6 15215 12907
mp 15211 15214 15216
mp 15184 15210 15217
= 7 3279
imp 15219 89
all 15220
imp 15221 89
spec 2366 2053 2371
mp 173 15223 1430
= 193 2053
spec 3272 2053 3273
subst 3280 2053 230 3278 3295
subst 3271 230 2053 15227 3305
mp 15225 15226 15228
mp 15222 15224 15229
mp 15180 15218 15230
mp 15167 15176 15231
intro 15232
gen 15233
gen 15234
mp 218 15162 15235
intro 15236
spec 2369 1 2370
spec 3264 5 15238
spec 7092 1 7093
mp 108 15240 1430
mp 187 15241 1430
mp 186 15239 15242
mp 204 15243 1430
mp 3179 3180 15244
intro 15245
dne 15246
intro 15247
intro 15248
gen 15249
gen 15250
mp 215 15237 15251
intro 15252
mp 192 14320 1430
spec 1280 1 1430
+ 651 5
= 15256 1
= 1 133
refl 135
law 15259
subst 15258 135 17 1430 15260
subst 1001 17 135 15261 2479
= 15256 128
+ 51 8155
+ 112 193
+ 127 6
= 1 15266
= 15266 1
+ 112 230
+ 127 1965
= 15270 1
+ 51 113
+ 51 7978
= 15273 230
spec 3630 1 3631
refl 15272
law 15276
subst 15274 113 8155 15275 15277
spec 4965 1 4971
subst 15271 15272 15264 15278 15279
= 15266 128
refl 15265
law 15282
subst 15281 193 230 3305 15283
subst 15268 15269 15264 15280 15284
subst 15267 15265 15264 15285 15283
+ 3599 1
+ 3601 5
= 15288 1
+ 3601 1
= 15290 4964
spec 1969 112 1970
spec 15291 1 15292
subst 15289 15272 15264 15278 15293
= 15256 13
refl 755
law 15296
subst 15295 399 3599 3652 15297
subst 15257 15287 15264 15294 15298
subst 15257 15264 15265 15286 15299
subst 15263 193 5 13651 15300
subst 15257 135 17 15262 15301
mp 2268 15255 15302
intro 15303
mp 1282 1430 15304
intro 15305
gen 15306
mp 196 15254 15307
intro 15308
dne 15309
mp 2271 1430 15310
intro 15311
= 112 113
= 1 3636
refl 4641
law 15315
subst 15314 4641 17 4643 15316
subst 15313 0 1 14323 15317
subst 5697 25 5 1430 15318
mp 37 1430 15319
intro 15320
dne 15321
mp 2271 1430 15322
intro 15323
mp 192 15312 15324
intro 15325
dne 15326
mp 2271 1430 15327
intro 15328
gen 15329
mp 107 1430 15330
intro 15331
dne 15332
intro 15333
intro 15334
gen 15335
gen 15336
mp 211 15253 15337
intro 15338
= 8 168
imp 15340 89
all 15341
imp 15342 89
imp 226 15343
all 15344
imp 206 15345
all 15346
imp 97 89
imp 15348 1826
all 15349
ind 206
mp 97 1430 1883
intro 15352
dne 15353
intro 15354
gen 15355
mp 15350 15351 15356
= 25 399
imp 15358 89
all 15359
imp 15360 89
spec 174 17 1458
spec 2636 1 1430
= 652 6
imp 15364 89
all 15365
imp 15366 89
imp 725 15367
spec 175 17 1430
spec 15368 1 15369
mp 121 15370 1430
subst 2230 193 5 13651 15371
mp 2271 1430 15372
intro 15373
mp 388 15363 15374
mp 380 15362 15375
subst 14691 193 5 13651 15376
mp 15361 1430 15377
intro 15378
gen 15379
mp 196 15254 15380
intro 15381
dne 15382
mp 15343 1430 15383
intro 15384
spec 97 6 1430
subst 3871 0 1 14323 15386
mp 15343 1430 15387
intro 15388
mp 192 15385 15389
intro 15390
dne 15391
intro 15392
gen 15393
intro 15394
gen 15395
mp 15347 15357 15396
mp 207 15339 15397
intro 15398
= 193 0
imp 15400 89
= 6 193
imp 15402 89
all 15403
imp 15404 89
imp 15401 15405
imp 198 15406
all 15407
= 0 0
imp 15409 89
= 0 193
imp 15411 89
all 15412
imp 15413 89
imp 15410 15414
ind 198
mp 15409 1430 2485
intro 15417
dne 15418
intro 15419
mp 15415 15416 15420
= 193 193
spec 15403 1 1430
refl 193
law 15424
mp 15422 15423 15425
intro 15426
intro 15427
intro 15428
gen 15429
mp 15408 15421 15430
mp 199 15399 15431
intro 15432
mp 186 15239 1430
spec 110 1 1430
spec 109 5 15435
subst 277 5 1 1430 2953
mp 1090 15436 15437
mp 204 15434 15438
mp 3179 3180 15439
intro 15440
intro 15441
gen 15442
gen 15443
mp 190 15433 15444
intro 15445
nz 1
law 15447
+ 5 193
= 15449 3283
+ 1 6
= 15451 1941
= 6 0
imp 15452 15453
+ 1 168
= 15455 13
= 168 5
imp 15456 15457
all 15458
spec 46 193 1430
spec 15459 0 15460
spec 15454 5 15461
+ 17 6
= 15463 1
= 1 4641
refl 3283
law 15466
subst 15465 3283 5 12914 15467
subst 12891 5 3283 15468 1430
+ 17 1965
= 15470 1
+ 17 230
= 15472 12901
spec 10643 51 10644
spec 15473 1 15474
subst 15471 1967 12888 12899 15475
= 15463 25
refl 15449
law 15478
subst 15477 193 230 3305 15479
subst 15464 11837 12888 15476 15480
subst 15464 12888 7 12929 15481
subst 15464 7 3283 15469 15482
mp 15450 15462 15483
mp 15400 15448 15484
mp 89 1430 15485
intro 15486
gen 15487
mp 179 1430 15488
intro 15489
dne 15490
intro 15491
gen 15492
mp 182 15446 15493
intro 15494
spec 2362 1 1430
+ 399 5
= 15497 193
= 1 135
refl 25
law 15500
subst 15499 25 5 1430 15501
subst 277 5 25 15502 2953
= 15497 1
+ 51 42
s 25
s 135
= 1 15507
= 15507 1
+ 42 51
+ 5 112
+ 15511 51
= 15512 1
+ 1 12892
spec 11838 17 11840
+ 1 12908
+ 5 3628
= 15517 8
refl 15516
law 15519
subst 15518 12908 12892 13293 15520
+ 15511 1
= 15522 10641
spec 22 17 10357
spec 15523 51 15524
subst 15513 15516 15514 15521 15525
subst 15513 15514 15505 15515 15526
s 42
= 1 15512
+ 42 0
s 15530
+ 15511 0
s 15532
= 15533 193
add0 42
law 15535
refl 15531
law 15537
subst 15534 15530 42 15536 15538
addS 42 0
law 15540
subst 15513 15531 15528 15539 15541
refl 15510
law 15543
subst 15529 15510 15528 15542 15544
= 15507 193
spec 8156 1 8157
refl 15506
law 15548
subst 15546 25 42 15547 15549
subst 15509 15528 15510 15545 15550
subst 15509 15510 15505 15527 15551
subst 15508 15506 15505 15552 15549
+ 3599 5
= 15554 1
+ 51 135
= 15556 230
refl 12901
law 15558
subst 15557 25 42 15547 15559
= 15287 15272
spec 1969 17 1970
spec 15561 1 15562
subst 15555 12901 15505 15560 15563
= 15497 13
refl 169
law 15566
subst 15565 168 12892 13306 15567
subst 15504 12900 15505 15564 15568
subst 15504 15505 15506 15553 15569
subst 15498 25 5 15503 15570
mp 170 15496 15571
intro 15572
mp 2364 1430 15573
intro 15574
gen 15575
mp 107 1430 15576
intro 15577
dne 15578
intro 15579
gen 15580
gen 15581
mp 176 15495 15582
intro 15583
spec 130 1 1430
+ 113 5
= 15586 18
= 11101 113
= 7978 112
imp 15588 15589
= 7851 8
= 7850 5
imp 15591 15592
all 15593
spec 40 113 1430
spec 15594 17 15595
spec 15590 5 15596
+ 7978 17
= 15598 1
+ 1 15511
+ 133 5
= 1 15601
= 15601 1
+ 17 127
+ 15604 5
= 15605 1
+ 5 8155
spec 32 112 10659
+ 17 7978
= 15609 25
refl 10641
law 15611
subst 15610 113 8155 15275 15612
+ 15604 1
+ 17 128
= 15614 15615
spec 10314 112 10315
spec 15616 1 15617
subst 15606 10641 15607 15613 15618
subst 15606 15607 15600 15608 15619
= 15601 13
spec 3630 5 3631
refl 159
law 15623
subst 15621 135 15511 15622 15624
subst 15603 15522 15600 15620 15625
subst 15602 159 15600 15626 15624
+ 8155 5
+ 5 127
+ 15629 17
= 15630 1
+ 1 135
+ 5 133
= 15633 8
refl 15632
law 15635
subst 15634 135 15511 15622 15636
+ 15629 1
= 15638 10804
spec 22 112 10357
spec 15639 5 15640
subst 15631 15632 15600 15637 15641
= 15598 42
refl 15586
law 15644
subst 15643 113 8155 15275 15645
subst 15599 15628 15600 15642 15646
subst 15599 15600 159 15627 15647
subst 15599 159 18 1430 15648
mp 15587 15597 15649
mp 114 15585 15650
intro 15651
mp 132 1430 15652
intro 15653
gen 15654
mp 162 1430 15655
intro 15656
dne 15657
intro 15658
gen 15659
gen 15660
gen 15661
mp 167 15584 15662
intro 15663
= 3540 146
imp 15665 89
all 15666
imp 15667 89
= 3552 3378
imp 15669 89
all 15670
imp 15671 89
+ 3446 3458
+ 3378 15673
= 15674 146
spec 15670 15673 1430
+ 3451 64
+ 3397 15677
= 15678 11502
= 1 10198
refl 568
law 15681
subst 15680 568 127 1430 15682
subst 5164 127 568 15683 9180
* 10198 5
+ 3451 15685
+ 3397 15686
* 10198 1
= 15687 15688
= 1 7978
refl 113
law 15691
subst 15690 113 17 1430 15692
subst 1001 17 113 15693 2479
= 15687 1
+ 3446 11148
+ 10238 15696
+ 64 15697
* 568 113
* 10198 7978
= 1 15700
= 15700 1
+ 5 465
* 15703 8155
+ 17 605
* 15705 15629
= 15706 1
+ 64 3446
+ 10238 11148
+ 15708 15709
+ 2444 3451
* 127 605
+ 10257 15712
+ 15711 15713
= 15714 1
+ 3446 15709
+ 64 15716
+ 3451 15713
+ 2444 15718
= 15719 11052
+ 3451 10284
+ 10257 3452
= 15721 15722
spec 13349 10238 13350
spec 15723 11148 15724
refl 15717
law 15726
subst 15720 15716 15697 15725 15727
+ 15711 1
+ 2444 3452
= 15729 15730
spec 11168 3446 11169
spec 15731 15709 15732
subst 15715 15717 15698 15728 15733
* 5 8155
* 465 8155
+ 15735 15736
* 17 15629
* 605 15629
+ 15738 15739
= 15740 1
+ 15708 15736
+ 15711 15739
= 15743 15729
= 15739 1
+ 10563 3378
+ 10863 3397
= 15747 1
+ 10238 3378
+ 10257 3397
= 15750 10284
spec 10870 112 10871
refl 15749
law 15753
subst 15751 3378 11148 15752 15754
+ 1 3397
= 15747 15756
refl 15746
law 15758
subst 15757 10563 10238 10872 15759
subst 15748 15749 15709 15755 15760
* 605 8
+ 10863 10869
= 15762 15763
* 612 8
* 612 5
+ 15766 13467
= 15765 15767
all 15768
spec 74 465 1430
spec 15769 1 15770
spec 15764 112 15771
subst 15745 15746 15709 15761 15772
refl 15742
law 15774
subst 15744 15736 15709 15773 15775
+ 1 15739
= 15740 15777
= 15738 1
+ 59 3446
+ 69 3451
= 15781 3453
refl 15780
law 15783
subst 15782 59 64 2450 15784
spec 10424 1 10425
spec 72 112 15786
subst 15779 15780 15708 15785 15787
refl 15737
law 15789
subst 15778 15735 15708 15788 15790
subst 15741 15742 15710 15776 15791
* 15705 1
+ 70 10869
= 15793 15794
* 135 1
+ 357 59
= 15796 15797
all 15798
spec 80 5 1430
spec 15799 465 15800
spec 15795 8155 15801
subst 15707 15737 15710 15792 15802
subst 15707 15710 15698 15734 15803
* 15703 113
* 15705 7978
= 15806 15793
refl 15805
law 15808
subst 15807 113 8155 15275 15809
* 1 7978
= 15700 15811
spec 10510 5 10511
refl 15699
law 15814
subst 15812 568 15703 15813 15815
subst 15702 15805 15704 15810 15816
subst 15702 15704 15698 15804 15817
subst 15701 15699 15698 15818 15815
+ 10238 3446
+ 64 15820
+ 11148 15821
+ 10257 3451
+ 2444 15823
+ 15712 15824
= 15825 1
+ 11148 15820
+ 64 15827
+ 15712 15823
+ 2444 15829
= 15830 11052
= 15829 1
+ 11148 3446
+ 10238 15833
+ 15712 3451
+ 10257 15835
= 15836 10284
+ 15712 1
+ 1 15712
= 15838 15839
spec 15 11148 1430
spec 15840 3446 15841
refl 15834
law 15843
subst 15837 15833 15696 15842 15844
+ 15712 10284
+ 10257 15838
= 15846 15847
* 465 612
+ 15849 8
+ 15849 1
+ 5 15851
= 15850 15852
all 15853
spec 34 11148 1430
spec 15854 10238 15855
spec 15848 3446 15856
subst 15832 15834 15697 15845 15857
refl 15828
law 15859
subst 15831 15827 15697 15858 15860
+ 15712 11052
+ 2444 15838
= 15862 15863
spec 15854 64 15855
spec 15864 15820 15865
subst 15826 15828 15698 15861 15866
* 568 1
+ 3446 15868
+ 11148 15869
+ 15712 15686
= 15871 15838
= 15686 1
+ 64 10238
+ 3446 15874
+ 2444 10257
+ 3451 15876
= 15877 1
+ 3446 10238
+ 64 15879
+ 3451 10257
+ 2444 15881
= 15882 11052
spec 3454 10238 3455
refl 15880
law 15885
subst 15883 15879 15820 15884 15886
+ 3451 11052
= 15888 15730
spec 13349 64 13350
spec 15889 10238 15890
subst 15878 15880 15821 15887 15891
= 15686 3452
= 15685 1
* 15703 1
* 15705 5
= 15896 1
+ 59 10563
+ 69 10863
= 15899 1
+ 64 10563
+ 2444 10863
= 15902 11052
refl 15901
law 15904
subst 15903 10563 10238 10872 15905
= 15899 10876
refl 15898
law 15908
subst 15907 59 64 2450 15909
subst 15900 15901 15874 15906 15910
spec 15795 1 15801
subst 15897 15898 15874 15911 15912
= 15685 64
refl 15868
law 15915
subst 15914 568 15703 15813 15916
subst 15894 15895 15874 15913 15917
refl 15869
law 15919
subst 15893 15868 15874 15918 15920
subst 15873 15875 15821 15892 15921
refl 15870
law 15923
subst 15872 15869 15821 15922 15924
+ 1 15686
= 15687 15926
+ 3378 15869
refl 15928
law 15929
subst 15927 3378 11148 15752 15930
subst 15695 15870 15822 15925 15931
subst 15695 15822 15698 15867 15932
subst 15695 15698 15699 15819 15933
subst 15689 113 17 15694 15934
subst 15679 568 127 15684 15935
mp 15675 15676 15936
intro 15937
mp 15672 1430 15938
intro 15939
gen 15940
mp 116 1430 15941
intro 15942
dne 15943
mp 15668 1430 15944
intro 15945
gen 15946
mp 131 1430 15947
intro 15948
dne 15949
intro 15950
intro 15951
gen 15952
gen 15953
gen 15954
gen 15955
mp 158 15664 15956
intro 15957
+ 465 112
+ 15959 1
= 15960 133
imp 15961 89
all 15962
imp 15963 89
+ 605 127
+ 15965 1
= 15966 15959
imp 15967 89
all 15968
imp 15969 89
+ 15959 8
= 15971 133
spec 15968 8 1430
+ 15965 18
= 15974 8155
+ 10198 1
= 15974 15976
= 15974 1
+ 112 465
+ 5 15979
+ 1 15980
+ 568 113
+ 10198 7978
= 1 15983
= 15983 1
+ 15703 8155
+ 15705 15629
= 15987 1
+ 1 15979
+ 5 15989
spec 32 15979 10659
+ 465 8155
+ 5 15992
+ 605 15629
+ 17 15994
= 15995 25
= 15994 1
+ 1 15959
+ 5 15965
= 15999 8
spec 10510 112 10511
refl 15998
law 16002
subst 16000 15959 15979 16001 16003
+ 612 8
+ 5 5954
= 16005 16006
all 16007
spec 34 465 1430
spec 16008 1 16009
spec 5035 112 16010
subst 15997 15998 15989 16004 16011
refl 15993
law 16013
subst 15996 15992 15989 16012 16014
+ 15705 1
+ 17 2725
= 16016 16017
spec 10314 465 10315
spec 16018 8155 16019
subst 15988 15993 15990 16015 16020
subst 15988 15990 15981 15991 16021
+ 15703 113
+ 15705 7978
= 16024 16016
refl 16023
law 16026
subst 16025 113 8155 15275 16027
+ 1 7978
= 15983 16029
refl 15982
law 16031
subst 16030 568 15703 15813 16032
subst 15985 16023 15986 16028 16033
subst 15985 15986 15981 16022 16034
subst 15984 15982 15981 16035 16032
+ 15979 13
+ 127 605
+ 16038 10366
= 16039 1
+ 1 15703
+ 112 16041
+ 5 15705
+ 127 16043
= 16044 1
+ 112 15703
+ 1 16046
+ 127 15705
+ 5 16048
= 16049 8
+ 127 25
= 16051 15615
spec 4969 5 4970
spec 16052 465 16053
refl 16047
law 16055
subst 16050 16046 15980 16054 16056
spec 10805 15703 10806
subst 16045 16047 15981 16057 16058
+ 465 13
+ 112 16060
+ 605 10366
+ 127 16062
= 16063 128
= 16062 1
+ 1 568
+ 5 10198
= 16067 8
refl 16066
law 16069
subst 16068 568 15703 15813 16070
spec 5035 5 16010
subst 16065 16066 16041 16071 16072
refl 16061
law 16074
subst 16064 16060 16041 16073 16075
+ 16038 1
+ 127 2725
= 16077 16078
spec 4989 465 4990
spec 16079 13 16080
subst 16040 16061 16042 16076 16081
subst 16040 16042 15981 16059 16082
+ 15979 8
+ 16038 18
= 16085 16077
refl 16084
law 16087
subst 16086 8 13 10601 16088
+ 1 18
= 15974 16090
refl 15971
law 16092
subst 16091 15959 15979 16001 16093
subst 15978 16084 16037 16089 16094
subst 15978 16037 15981 16083 16095
subst 15978 15981 15982 16036 16096
subst 15977 113 17 15694 16097
subst 15975 568 127 15684 16098
mp 15972 15973 16099
intro 16100
mp 15970 1430 16101
intro 16102
gen 16103
mp 116 1430 16104
intro 16105
dne 16106
mp 15964 1430 16107
intro 16108
gen 16109
mp 131 1430 16110
intro 16111
dne 16112
intro 16113
intro 16114
gen 16115
gen 16116
gen 16117
gen 16118
mp 145 15958 16119
intro 16120
= 10803 17
spec 2617 8 1430
+ 465 18
= 16124 1
= 16124 13
= 1 7850
subst 16127 7978 112 1430 7985
refl 112
law 16129
subst 5105 112 7978 16128 16130
+ 1 15629
+ 7850 5
= 1 16133
= 16133 1
+ 8152 5
= 16136 1
+ 5 3629
spec 32 127 10659
+ 17 568
= 16140 25
spec 4978 1 4979
refl 10804
law 16143
subst 16141 128 3629 16142 16144
+ 8152 1
+ 17 2615
= 16146 16147
spec 10314 127 10315
spec 16148 1 16149
subst 16137 10804 16138 16145 16150
subst 16137 16138 16132 16139 16151
= 16133 13
spec 4978 5 4979
refl 11101
law 16155
subst 16153 7978 15629 16154 16156
subst 16135 15638 16132 16152 16157
subst 16134 11101 16132 16158 16156
+ 127 13
+ 465 10366
= 16161 1
+ 5 7850
= 16163 8
refl 16029
law 16165
subst 16164 7978 15629 16154 16166
spec 5036 1 5037
spec 4968 5 16168
subst 16162 16029 16132 16167 16169
= 16124 2615
refl 10803
law 16172
subst 16171 8 13 10601 16173
subst 16125 16160 16132 16170 16174
subst 16125 16132 11101 16159 16175
subst 16126 7978 112 16131 16176
subst 16125 113 17 15694 16177
mp 16122 16123 16178
intro 16179
mp 2619 1430 16180
intro 16181
gen 16182
mp 116 1430 16183
intro 16184
dne 16185
mp 4696 1430 16186
intro 16187
gen 16188
mp 116 1430 16189
intro 16190
dne 16191
intro 16192
intro 16193
gen 16194
gen 16195
gen 16196
mp 126 16121 16197
intro 16198
= 3283 1
spec 106 0 1430
= 4641 1
subst 16202 5 1 1430 12914
mp 16200 16201 16203
intro 16204
intro 16205
gen 16206
gen 16207
mp 111 16199 16208
intro 16209
= 2053 193
spec 100 51 1430
subst 1088 193 230 3305 15425
subst 3281 230 193 16213 3278
mp 16211 16212 16214
intro 16215
gen 16216
mp 103 16210 16217
intro 16218
spec 95 1 1430
spec 3 1 1430
mp 3 16220 16221
intro 16222
gen 16223
mp 98 16219 16224
intro 16225
= 1941 1
spec 90 0 1430
mp 16227 16228 3287
intro 16229
gen 16230
mp 93 16226 16231
intro 16232
* 69 193
* 5 193
* 17 16235
= 16234 16236
imp 84 16237
all 16238
* 59 0
* 1 0
* 5 16241
= 16240 16242
ind 84
* 69 0
= 16245 1
* 5 0
= 3074 70
= 1 16247
mul0 1
law 16250
refl 16241
law 16252
subst 16249 16241 0 16251 16253
refl 16247
law 16255
subst 16248 0 16241 16254 16256
= 1 3074
mul0 5
law 16259
subst 16258 16247 0 16260 16256
subst 2431 16247 16242 16257 16261
mul0 59
law 16263
subst 16246 0 16242 16262 16264
mp 16243 16244 16265
* 449 6
= 16267 1
+ 82 69
* 449 5
+ 16270 449
= 16271 1
+ 83 69
+ 13574 449
= 16274 1
+ 59 5
* 17 16276
+ 69 17
* 112 16278
= 16279 357
* 17 6
= 1 16281
mulS 5 1
law 16283
refl 16235
law 16285
subst 16282 16235 16276 16284 16286
refl 16277
law 16288
subst 16280 16276 16235 16287 16289
= 1 16279
+ 69 1
* 112 16292
+ 13574 357
= 16293 16294
spec 11234 59 11235
spec 16295 5 16296
subst 16291 16277 16273 16297 16289
subst 16275 16277 16236 16290 16298
= 16271 12697
refl 16269
law 16301
subst 16300 82 83 1430 16302
subst 16272 16273 16236 16299 16303
mulS 69 1
law 16305
subst 16268 16269 16236 16304 16306
intro 16307
gen 16308
mp 16239 16266 16309
gen 16310
gen 16311
mp 87 16233 16312
intro 16313
* 4691 5
= 16315 1
* 1 18
* 5 4691
= 16318 1
+ 2447 64
+ 3446 2444
= 16321 1
+ 70 64
+ 148 2444
= 16324 3022
spec 66 1 1430
spec 65 5 16326
refl 16323
law 16328
subst 16325 64 59 16327 16329
+ 1 2444
= 16321 16331
spec 65 17 16326
refl 16320
law 16334
subst 16332 2447 70 16333 16335
subst 16322 16323 77 16330 16336
* 5 113
+ 3446 59
= 16338 16339
spec 73 17 3973
spec 16340 5 16341
subst 16319 16320 77 16337 16342
* 4691 1
* 1 4691
= 16344 16345
spec 66 18 1430
spec 16346 1 16347
subst 16316 16317 77 16343 16348
gen 16349
gen 16350
gen 16351
mp 81 16314 16352
intro 16353
* 17 15449
* 17 193
+ 69 16356
= 16355 16357
imp 72 16358
all 16359
* 5 1941
+ 59 16247
= 16361 16362
ind 72
* 17 3283
= 16365 1
= 69 1
+ 59 0
+ 69 0
= 16369 16292
refl 16368
law 16371
subst 16370 0 16247 16261 16372
= 1 16369
add0 59
law 16375
subst 16374 16368 59 16376 16372
subst 16367 16368 16362 16373 16377
= 16365 70
refl 16361
law 16380
subst 16379 1941 1 3287 16381
subst 16366 59 16362 16378 16382
mp 16363 16364 16383
* 112 15463
= 16385 1
* 17 9
s 18
* 112 16388
= 16389 1
+ 68 17
* 112 18
+ 16392 112
= 16393 1
+ 71 17
+ 449 148
+ 16396 112
= 16397 1
+ 70 17
+ 69 16399
+ 148 112
+ 449 16401
= 16402 2547
* 112 6
= 1 16404
mulS 17 1
law 16406
refl 16356
law 16408
subst 16405 16356 16399 16407 16409
refl 16400
law 16411
subst 16403 16399 16356 16410 16412
+ 16396 1
+ 449 3022
= 16414 16415
+ 2556 5
+ 16417 1
+ 2556 8
= 16418 16419
all 16420
spec 23 69 1430
spec 16421 70 16422
spec 16416 17 16423
subst 16398 16400 16357 16413 16424
= 16393 8155
refl 16391
law 16427
subst 16426 68 71 1430 16428
subst 16394 16395 16357 16425 16429
mulS 17 8
law 16431
subst 16390 16391 16357 16430 16432
= 16385 357
addS 5 1
law 16435
refl 16355
law 16437
subst 16434 15449 9 16436 16438
subst 16386 16387 16357 16433 16439
intro 16440
gen 16441
mp 16360 16384 16442
gen 16443
gen 16444
mp 75 16354 16445
intro 16446
= 16235 14343
imp 65 16448
all 16449
= 16241 48
ind 65
= 16247 1
subst 3113 48 0 3111 3115
subst 16453 0 48 16454 16251
mp 16451 16452 16455
= 16281 1
= 16278 1
+ 64 5
* 6 17
= 1 16460
spec 62 1 1430
spec 61 5 16462
refl 14343
law 16464
subst 16461 14343 16459 16463 16465
= 16278 42
refl 16276
law 16468
subst 16467 59 64 1430 16469
subst 16458 16459 14343 16466 16470
subst 16457 16276 14343 16471 16284
intro 16472
gen 16473
mp 16450 16456 16474
gen 16475
mp 67 16447 16476
intro 16477
* 6 193
+ 16235 193
= 16479 16480
imp 61 16481
all 16482
+ 16241 0
= 14467 16484
ind 61
= 14471 1
+ 16247 0
= 1 16488
add0 16241
law 16490
refl 16484
law 16492
subst 16489 16484 16241 16491 16493
subst 2431 16241 16484 16494 16254
subst 16487 0 16484 16495 14475
mp 16485 16486 16496
* 168 6
= 16498 1
+ 13141 168
= 16500 1
+ 60 6
+ 69 5
+ 16503 168
= 16504 1
+ 60 5
s 16506
+ 16503 17
s 16508
= 16509 1
+ 16276 1
s 16511
+ 16278 5
s 16513
= 16514 1
+ 16276 193
+ 16278 6
= 16517 15451
refl 16516
law 16519
subst 16518 16276 16235 16287 16520
= 1 16517
addS 16276 1
law 16523
subst 16522 16516 16512 16524 16520
subst 16515 16516 16480 16521 16525
= 16509 193
+ 16503 1
+ 16292 5
= 16528 16529
+ 538 1
+ 2547 5
= 16531 16532
all 16533
spec 29 59 1430
spec 16534 1 16535
spec 16530 5 16536
refl 16507
law 16538
subst 16527 16506 16511 16537 16539
subst 16510 16512 16480 16526 16540
addS 60 5
law 16542
subst 16505 16507 16480 16541 16543
= 16500 15455
subst 16545 58 60 1430 14588
subst 16501 16502 16480 16544 16546
mulS 6 1
law 16548
subst 16499 14586 16480 16547 16549
intro 16550
gen 16551
mp 16483 16497 16552
gen 16553
mp 63 16478 16554
intro 16555
* 51 193
= 16557 193
imp 56 16558
all 16559
= 15017 0
ind 56
mp 16561 16562 15095
* 51 6
= 16564 1
+ 55 51
+ 231 51
= 16567 1
+ 55 0
s 16569
+ 231 0
s 16571
= 16572 1
subst 3297 55 1 1430 3300
= 16572 193
add0 55
law 16576
refl 16570
law 16578
subst 16575 16569 55 16577 16579
subst 16573 3266 193 16574 16580
addS 55 0
law 16582
subst 16568 16570 193 16581 16583
mulS 51 1
law 16585
subst 16565 16566 193 16584 16586
intro 16587
gen 16588
mp 16560 16563 16589
mp 57 16556 16590
intro 16591
= 3962 1
+ 16241 1
+ 16247 5
= 16595 1
= 16595 13
refl 16594
law 16598
subst 16597 16241 0 16251 16599
subst 16596 2 1 16221 16600
mulS 1 0
law 16602
subst 16593 16594 1 16601 16603
gen 16604
mp 54 16592 16605
intro 16606
* 0 193
= 16608 0
imp 49 16609
all 16610
= 1189 0
ind 49
mp 16612 16613 4107
* 0 6
= 16615 1
+ 48 0
+ 3112 0
= 16618 1
add0 48
law 16620
subst 16619 48 0 1430 16621
mulS 0 1
law 16623
subst 16616 16617 0 16622 16624
intro 16625
gen 16626
mp 16611 16614 16627
mp 50 16607 16628
intro 16629
= 113 25
imp 16631 5527
= 128 8
= 127 5
imp 16633 16634
all 16635
spec 40 17 1430
spec 16636 5 16637
spec 16632 1 16638
= 135 1
= 15511 1
spec 14 5 3277
subst 16641 13 8 16642 1430
subst 16640 42 8 16643 15547
mp 36 16639 16644
intro 16645
gen 16646
gen 16647
gen 16648
mp 47 16630 16649
intro 16650
+ 17 193
= 16652 15449
imp 16653 37
imp 38 16654
all 16655
= 3283 1941
imp 16657 104
ind 38
subst 16202 1941 1 3287 1430
subst 2492 3283 1 16660 15468
intro 16661
mp 16658 16659 16662
= 15506 9
inj 25 8
law 16665
+ 112 6
= 16667 1
subst 16668 15449 9 16436 1430
= 1 16667
addS 17 1
law 16671
refl 16652
law 16673
subst 16670 16652 15506 16672 16674
subst 15509 16652 9 16669 16675
mp 16664 16666 16676
mp 36 1430 16677
intro 16678
intro 16679
gen 16680
mp 16656 16663 16681
gen 16682
gen 16683
mp 41 16651 16684
intro 16685
+ 112 18
= 16687 1
+ 4691 5
= 16689 1
+ 10366 1
+ 17 112
+ 16692 1
= 16693 11079
spec 10314 17 10315
spec 16694 1 16695
= 16689 13
spec 8156 5 8157
refl 19
law 16699
subst 16697 18 10366 16698 16700
subst 16690 16691 31 16696 16701
= 1 16689
+ 4691 1
= 16704 11078
spec 11103 5 11104
spec 16705 1 16706
subst 16703 19 20 16707 16700
subst 16688 19 31 16702 16708
gen 16709
gen 16710
gen 16711
mp 35 16686 16712
intro 16713
+ 17 13
+ 135 17
= 1 16716
spec 11103 1 11104
spec 10313 5 16718
refl 26
law 16720
subst 16717 26 16715 16719 16721
= 16687 113
refl 20
law 16724
subst 16723 8 13 10601 16725
subst 16688 16715 26 16722 16726
subst 16690 20 26 16727 16707
gen 16728
gen 16729
gen 16730
mp 30 16714 16731
intro 16732
+ 18 193
+ 17 15449
= 16734 16735
imp 21 16736
all 16737
+ 8 0
+ 5 1941
= 16739 16740
ind 21
+ 18 0
= 16743 1
= 18 25
= 1 3283
refl 1941
law 16747
subst 16746 1941 1 3287 16748
refl 8
law 16750
subst 16745 1 1941 16749 16751
add0 8
law 16753
subst 16744 8 16740 16752 16754
mp 16741 16742 16755
+ 4691 6
= 16757 1
s 19
s 16689
= 16760 1
s 20
s 16687
= 16763 1
+ 17 9
+ 112 16388
= 16766 113
= 1 15463
subst 16768 15449 9 16436 15479
refl 16765
law 16770
subst 16767 9 15449 16769 16771
= 1 16766
addS 17 8
law 16774
subst 16773 16765 16762 16775 16771
subst 16764 16765 16735 16772 16776
= 16760 193
refl 16759
law 16779
subst 16778 19 20 1430 16780
subst 16761 16762 16735 16777 16781
addS 18 1
law 16783
subst 16758 16759 16735 16782 16784
intro 16785
gen 16786
mp 16738 16756 16787
gen 16788
gen 16789
mp 24 16733 16790
intro 16791
= 15449 12883
imp 14 16793
all 16794
= 1941 2
ind 14
+ 0 5
= 1 16798
refl 2
law 16800
subst 16799 2 1 16221 16801
subst 16200 1 2 16802 3287
mp 16796 16797 16803
= 16388 1
s 13
= 1 12886
spec 11 1 1430
spec 10 5 16808
subst 16807 12883 16806 16809 12934
= 16388 193
refl 9
law 16812
subst 16811 8 13 1430 16813
subst 16805 16806 12883 16810 16814
subst 15464 9 12883 16815 16436
intro 16816
gen 16817
mp 16795 16804 16818
gen 16819
mp 16 16792 16820
intro 16821
+ 6 193
s 15449
= 16823 16824
imp 10 16825
all 16826
+ 193 0
= 16828 3282
ind 10
+ 6 0
= 16831 1
subst 15402 1 1941 16749 15425
add0 193
law 16834
subst 16832 193 3282 16833 16835
mp 16829 16830 16836
+ 168 6
= 16838 1
s 7
s 12889
= 16841 1
s 9
s 16388
= 16844 193
refl 16843
law 16846
subst 16845 9 15449 16769 16847
= 16841 193
refl 16840
law 16850
subst 16849 7 9 1430 16851
subst 16842 16843 16824 16848 16852
addS 6 1
law 16854
subst 16839 16840 16824 16853 16855
intro 16856
gen 16857
mp 16827 16837 16858
gen 16859
mp 12 16822 16860
intro 16861
+ 0 193
= 16863 193
imp 3 16864
all 16865
= 4102 0
ind 3
mp 16867 16868 4104
+ 0 6
= 16870 1
s 2
s 16798
= 16873 193
refl 16872
law 16875
subst 16874 2 1 1430 16876
addS 0 1
law 16878
subst 16871 16872 193 16877 16879
intro 16880
gen 16881
mp 16866 16869 16882
mp 4 16862 16883"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 14
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 14 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False)) → ((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ 0)) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (n1 = 0))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0)))) ∧ ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ 0))) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (n1 = 0)))))) :=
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
