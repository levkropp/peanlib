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
s 29
= 28 30
imp 31 5
all 32
imp 33 5
s 3
+ 35 1
v n3
* 27 37
s 38
= 36 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 3
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
s 10
+ 54 1
= 55 0
imp 56 5
all 57
imp 58 5
* 3 1
= 60 37
imp 61 5
all 62
imp 63 5
= 1 10
imp 65 5
= 1 0
imp 66 67
imp 64 68
all 69
imp 70 5
imp 59 71
imp 72 5
s 35
+ 74 1
s 27
* 76 37
s 77
= 75 78
imp 79 5
all 80
imp 81 5
* 1 78
+ 83 35
= 44 84
imp 85 5
all 86
imp 87 5
imp 88 5
imp 82 89
imp 90 5
imp 73 91
imp 73 5
= 36 78
imp 94 5
all 95
imp 96 5
+ 83 3
= 44 98
imp 99 5
all 100
imp 101 5
imp 102 5
imp 97 103
imp 104 5
imp 93 105
imp 106 5
imp 92 107
imp 108 5
imp 53 109
imp 34 110
all 111
all 112
s 44
+ 114 1
v n6
s 116
s 117
* 118 3
s 119
= 115 120
imp 121 5
all 122
imp 123 5
* 1 120
+ 125 44
= 0 126
imp 127 5
all 128
imp 129 5
imp 130 5
imp 124 131
imp 132 5
imp 133 5
imp 113 134
imp 135 5
imp 136 5
imp 26 137
imp 138 5
imp 139 5
all 140
imp 141 5
imp 142 5
all 143
imp 144 5
v n7
s 146
= 28 147
imp 148 5
all 149
imp 150 5
imp 151 110
all 152
all 153
s 37
+ 155 1
v n5
s 157
s 158
* 159 3
s 160
= 156 161
imp 162 5
all 163
imp 164 5
* 1 161
+ 166 37
= 0 167
imp 168 5
all 169
imp 170 5
imp 171 5
imp 165 172
imp 173 5
imp 174 5
imp 154 175
imp 176 5
imp 177 5
imp 26 178
imp 179 5
imp 180 5
all 181
imp 182 5
imp 183 5
all 184
imp 185 5
imp 186 8
imp 145 187
all 188
all 189
imp 8 190
all 191
all 192"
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
imp 546 108
imp 1134 1178
all 1179
all 1180
imp 108 1181
all 1182
all 1183
s 927
= 169 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 416
all 1190
all 1191
s 476
* 1193 5
s 1194
= 224 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 127
= 17 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1208 89
imp 1192 1209
imp 1210 89
imp 1211 89
imp 356 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
s 960
= 169 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 416
all 1226
all 1227
+ 226 1
s 1048
* 1230 5
s 1231
= 1229 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 225
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1228 1246
imp 1247 89
imp 1248 89
imp 356 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
= 420 1195
imp 1258 89
all 1259
imp 1260 89
+ 1200 112
= 17 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1261 1267
imp 1268 89
imp 1269 89
imp 1192 1270
imp 1271 89
imp 1272 89
imp 356 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 121
imp 1257 1282
v n10
s 1284
= 169 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 416
all 1290
all 1291
s 1185
* 1293 5
s 1294
= 224 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 127
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1292 1309
imp 1310 89
imp 1311 89
imp 356 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 420 1232
imp 1321 89
all 1322
imp 1323 89
+ 1237 112
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 1332 89
imp 1228 1333
imp 1334 89
imp 1335 89
imp 356 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 108
imp 1320 1345
all 1346
= 224 246
imp 1348 89
all 1349
imp 1350 89
= 1229 5
imp 1352 89
all 1353
imp 1354 89
v n11
s 1356
= 169 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 416
all 1362
all 1363
s 1221
* 1365 5
s 1366
= 224 1367
imp 1368 89
all 1369
imp 1370 89
* 1 1367
+ 1372 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1371 1378
imp 1379 89
imp 1380 89
imp 1364 1381
imp 1382 89
imp 1383 89
imp 356 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 1178
all 1393
all 1394
imp 1355 1395
hyp
spec 1183 246 1397
spec 1396 168 1398
+ 225 1
= 1400 5
imp 1401 89
all 1402
imp 1403 89
= 1229 6
imp 1405 89
all 1406
imp 1407 89
imp 1404 1408
spec 175 112 1397
spec 1409 17 1410
mp 132 1411 1397
mp 1351 1399 1412
spec 1347 5 1413
spec 1283 1 1414
mp 1220 1415 1397
mp 1083 1416 1397
intro 1417
intro 1418
gen 1419
gen 1420
intro 1421
gen 1422
gen 1423
intro 1424
+ 960 225
= 169 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 416
all 1431
all 1432
+ 512 112
s 1434
* 1435 5
s 1436
= 224 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 127
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1450 89
imp 1433 1451
imp 1452 89
imp 1453 89
imp 356 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
= 169 960
imp 1463 89
all 1464
imp 1465 89
imp 1466 416
all 1467
all 1468
* 1048 5
s 1470
= 1229 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 225
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
imp 1484 89
imp 1469 1485
imp 1486 89
imp 1487 89
imp 356 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
= 169 1284
imp 1497 89
all 1498
imp 1499 89
imp 1500 416
all 1501
all 1502
+ 476 1
* 1185 5
s 1505
= 1504 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 475
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1519 89
imp 1503 1520
imp 1521 89
imp 1522 89
imp 356 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
+ 1284 475
= 169 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 416
all 1537
all 1538
+ 927 127
s 1540
* 1541 5
s 1542
= 420 1543
imp 1544 89
all 1545
imp 1546 89
* 1 1543
+ 1548 112
= 17 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1547 1554
imp 1555 89
imp 1556 89
imp 1539 1557
imp 1558 89
imp 1559 89
imp 356 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 873
imp 1531 1569
= 169 1356
imp 1571 89
all 1572
imp 1573 89
imp 1574 416
all 1575
all 1576
* 1221 5
s 1578
= 224 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 127
= 17 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
imp 1592 89
imp 1577 1593
imp 1594 89
imp 1595 89
imp 356 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
+ 1356 512
= 169 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 416
all 1610
all 1611
s 1426
* 1613 5
s 1614
= 420 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 112
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
imp 1628 89
imp 1612 1629
imp 1630 89
imp 1631 89
imp 356 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 108
imp 1604 1641
all 1642
v n12
= 169 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 416
all 1649
all 1650
* 1285 5
s 1652
= 224 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 127
= 17 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
imp 1666 89
imp 1651 1667
imp 1668 89
imp 1669 89
imp 356 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
+ 1644 512
= 169 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 416
all 1684
all 1685
+ 1284 225
s 1687
* 1688 5
s 1689
= 420 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 112
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
imp 1703 89
imp 1686 1704
imp 1705 89
imp 1706 89
imp 356 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 108
imp 1678 1716
all 1717
all 1718
spec 1176 127 1397
spec 1719 1 1720
spec 1643 17 1721
spec 1570 5 1722
mp 1496 1723 1397
imp 825 416
all 1725
all 1726
* 246 5
s 1728
= 1229 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 225
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
imp 1742 89
imp 1727 1743
imp 1744 89
imp 1745 89
imp 356 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
= 1 793
refl 128
law 1756
subst 1755 128 112 1397 1757
subst 1754 112 128 1758 1397
mp 1462 1724 1759
mp 117 1397 1760
intro 1761
gen 1762
mp 131 1397 1763
intro 1764
dne 1765
intro 1766
intro 1767
gen 1768
gen 1769
intro 1770
gen 1771
gen 1772
mp 1184 1425 1773
intro 1774
+ 927 1048
= 169 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 416
all 1781
all 1782
+ 475 226
s 1784
* 1785 5
s 1786
= 420 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 112
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1783 1801
imp 1802 89
imp 1803 89
imp 356 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 108
imp 1134 1813
all 1814
all 1815
imp 1175 1816
all 1817
+ 512 0
= 169 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 416
all 1824
all 1825
+ 225 0
s 1827
* 1828 5
s 1829
= 420 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 112
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
imp 1843 89
imp 1826 1844
imp 1845 89
imp 1846 89
imp 356 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 108
imp 600 1856
all 1857
all 1858
ind 1175
= 17 1
imp 1861 121
spec 110 5 1397
spec 1862 1 1863
= 1229 1109
imp 1865 89
all 1866
imp 1867 89
+ 1114 225
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 1876 89
imp 1107 1877
imp 1878 89
imp 1879 89
imp 356 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 420 1109
imp 1889 89
all 1890
imp 1891 89
+ 1114 112
= 17 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1900 89
imp 1107 1901
imp 1902 89
imp 1903 89
imp 356 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 1861
imp 1888 1913
= 224 1471
imp 1915 89
all 1916
imp 1917 89
+ 1476 127
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 89
imp 1469 1927
imp 1928 89
imp 1929 89
imp 356 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 420 1471
imp 1939 89
all 1940
imp 1941 89
+ 1476 112
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
imp 1950 89
imp 1469 1951
imp 1952 89
imp 1953 89
imp 356 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 104
imp 1938 1963
all 1964
spec 604 17 1397
spec 1965 5 1966
spec 1914 1 1967
mp 600 1968 1397
= 224 1729
imp 1970 89
all 1971
imp 1972 89
+ 1734 127
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
imp 1981 89
imp 1727 1982
imp 1983 89
imp 1984 89
imp 356 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
+ 17 0
add0 17
law 1995
subst 1993 1994 17 1996 1397
mp 546 1969 1997
mp 104 1864 1998
intro 1999
intro 2000
gen 2001
gen 2002
mp 1859 1860 2003
+ 960 927
= 169 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 416
all 2010
all 2011
+ 512 475
s 2013
* 2014 5
s 2015
= 420 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 112
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2012 2030
imp 2031 89
imp 2032 89
imp 356 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
+ 112 17
spec 1046 2044 1397
= 128 17
imp 2046 89
all 2047
imp 2048 89
imp 108 873
imp 2049 2050
= 1400 17
imp 2052 89
all 2053
imp 2054 89
imp 108 1404
imp 2055 2056
all 2057
spec 125 17 1397
spec 2058 1 2059
spec 2051 5 2060
+ 1284 960
= 169 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 416
all 2067
all 2068
s 1135
* 2070 5
s 2071
= 420 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 112
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 2069 2086
imp 2087 89
imp 2088 89
imp 356 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 873
imp 1531 2098
+ 1356 1284
= 169 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 416
all 2105
all 2106
s 2005
* 2108 5
s 2109
= 420 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 112
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 89
imp 2107 2124
imp 2125 89
imp 2126 89
imp 356 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 108
imp 1604 2136
all 2137
spec 2138 17 1397
spec 2099 1 2139
mp 1496 2140 1397
mp 2041 2141 1397
mp 121 2061 2142
= 169 2108
imp 2144 89
all 2145
imp 2146 89
imp 2147 416
all 2148
all 2149
s 2014
* 2151 5
s 2152
= 224 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 127
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
imp 2166 89
imp 2150 2167
imp 2168 89
imp 2169 89
imp 356 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
= 224 2072
imp 2179 89
all 2180
imp 2181 89
+ 2077 127
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2182 2188
imp 2189 89
imp 2190 89
imp 2069 2191
imp 2192 89
imp 2193 89
imp 356 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
s 2062
= 169 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 416
all 2208
all 2209
s 2070
* 2211 5
s 2212
= 420 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 112
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 89
imp 2210 2227
imp 2228 89
imp 2229 89
imp 356 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 108
imp 2202 2239
= 224 2110
imp 2241 89
all 2242
imp 2243 89
+ 2115 127
= 17 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2244 2250
imp 2251 89
imp 2252 89
imp 2107 2253
imp 2254 89
imp 2255 89
imp 356 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
s 2100
= 169 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 416
all 2270
all 2271
s 2108
* 2273 5
s 2274
= 420 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 112
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
imp 2288 89
imp 2272 2289
imp 2290 89
imp 2291 89
imp 356 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 108
imp 2264 2301
all 2302
+ 127 112
spec 1099 2304 1397
spec 2303 1 2305
spec 2240 5 2306
mp 2041 2307 1397
+ 127 246
s 2304
+ 225 223
= 2311 1
+ 112 127
+ 51 2313
+ 225 127
s 2315
= 1 2316
= 2316 1
+ 2313 51
+ 127 225
+ 2320 51
= 2321 1
+ 51 127
+ 112 2323
+ 127 341
+ 51 128
= 2325 2326
+ 225 8
+ 5 1400
= 2328 2329
all 2330
spec 34 112 1397
spec 2331 51 2332
spec 2327 127 2333
+ 127 51
+ 112 2335
+ 225 51
+ 127 2337
= 2338 128
+ 1 225
= 1400 2340
spec 15 127 1397
spec 2341 51 2342
refl 2336
law 2344
subst 2339 2335 2323 2343 2345
+ 2320 1
+ 127 1400
= 2347 2348
+ 793 1
= 2350 2328
all 2351
spec 23 112 1397
spec 2352 127 2353
spec 2349 51 2354
subst 2322 2336 2324 2346 2355
subst 2322 2324 2314 2334 2356
s 2313
= 1 2321
+ 2313 0
s 2360
+ 2320 0
s 2362
= 2363 193
add0 2313
law 2365
refl 2361
law 2367
subst 2364 2360 2313 2366 2368
addS 2313 0
law 2370
subst 2322 2361 2358 2369 2371
refl 2319
law 2373
subst 2359 2319 2358 2372 2374
= 2316 193
spec 2341 112 2342
refl 2310
law 2378
subst 2376 2304 2313 2377 2379
subst 2318 2358 2319 2375 2380
subst 2318 2319 2314 2357 2381
subst 2317 2310 2314 2382 2379
+ 51 112
+ 127 2384
+ 225 2323
= 2386 1
+ 51 2304
+ 51 2315
= 2389 341
refl 2388
law 2391
subst 2390 2304 2313 2377 2392
+ 225 341
+ 51 1400
= 2394 2395
+ 475 8
+ 475 1
+ 5 2398
= 2397 2399
all 2400
spec 34 127 1397
spec 2401 51 2402
spec 2396 112 2403
subst 2387 2388 2314 2393 2404
= 2311 1400
= 223 1
+ 112 51
+ 1 127
= 128 2409
spec 15 112 1397
spec 2410 51 2411
= 1 2335
= 2335 1
+ 112 0
s 2415
+ 127 0
s 2417
= 2418 193
add0 112
law 2420
refl 2416
law 2422
subst 2419 2415 112 2421 2423
addS 112 0
law 2425
subst 2414 2416 246 2424 2426
refl 2408
law 2428
subst 2413 2408 246 2427 2429
subst 2407 2408 2384 2412 2430
refl 2309
law 2432
subst 2406 246 2384 2431 2433
subst 2312 2385 2314 2405 2434
subst 2312 2314 2310 2383 2435
subst 1754 2309 2310 2436 1397
mp 2178 2308 2437
mp 204 2143 2438
mp 117 1397 2439
intro 2440
gen 2441
mp 2043 2045 2442
intro 2443
dne 2444
intro 2445
intro 2446
gen 2447
gen 2448
intro 2449
gen 2450
mp 1818 2004 2451
gen 2452
mp 1177 1775 2453
intro 2454
= 362 127
imp 2456 89
all 2457
imp 2458 89
= 1 127
imp 372 2460
imp 709 2461
all 2462
imp 2463 89
imp 2459 2464
imp 2465 89
= 1 168
imp 2466 2467
imp 2466 89
imp 2469 373
imp 2470 89
imp 2468 2471
imp 2472 89
imp 1281 2473
imp 1888 2474
= 362 225
imp 2476 89
all 2477
imp 2478 89
= 59 475
imp 2480 89
all 2481
imp 2482 89
= 1 225
imp 372 2484
imp 2483 2485
all 2486
imp 2487 89
imp 2479 2488
imp 2489 89
imp 2490 1084
imp 2490 89
imp 2492 1086
imp 2493 89
imp 2491 2494
imp 2495 89
imp 1344 2496
imp 1938 2497
all 2498
spec 1094 17 1397
spec 2499 5 2500
spec 2475 1 2501
mp 600 2502 1397
mp 1083 2503 1397
mp 1087 1397 1397
intro 2505
intro 2506
mp 1089 2504 2507
intro 2508
dne 2509
mp 563 2510 1397
refl 1
law 2512
subst 1086 1 5 2511 2513
mp 104 1864 2514
mp 108 1397 2515
intro 2516
= 25 168
imp 2518 89
all 2519
imp 2520 89
= 113 246
imp 2522 89
all 2523
imp 2524 89
= 420 5
imp 2526 89
all 2527
imp 2528 89
imp 2529 121
imp 2525 2530
all 2051
spec 125 5 1397
spec 2532 6 2533
spec 2531 1 2534
spec 102 5 1397
mp 2521 2535 2536
= 6 1
= 168 1
imp 2539 2529
spec 110 6 1397
spec 2540 1 2541
mp 1085 1397 1397
intro 2543
intro 2544
mp 1089 2504 2545
intro 2546
dne 2547
mp 561 2548 1397
subst 1086 1 6 2549 2513
mp 2538 2542 2550
mp 186 2537 2551
mp 108 1397 2552
intro 2553
mp 563 2517 2554
intro 2555
dne 2556
intro 2557
intro 2558
gen 2559
gen 2560
gen 2561
mp 1100 2455 2562
intro 2563
+ 484 1
= 2565 1058
imp 2566 89
all 2567
imp 2568 89
+ 1063 223
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 1055 2578
imp 2579 89
imp 2580 89
imp 356 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 1281 104
imp 1220 2590
= 224 1232
imp 2592 89
all 2593
imp 2594 89
+ 1237 127
= 17 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
imp 2603 89
imp 1228 2604
imp 2605 89
imp 2606 89
imp 356 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 1344 104
imp 2615 2616
all 2617
spec 604 168 1397
spec 2618 1 2619
spec 2591 6 2620
mp 1083 2621 1397
= 1015 1195
imp 2623 89
all 2624
imp 2625 89
+ 1200 246
= 17 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2626 2632
imp 2633 89
imp 2634 89
imp 1192 2635
imp 2636 89
imp 2637 89
imp 356 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2466 2646
imp 1912 2647
spec 1042 17 1397
spec 2648 5 2649
mp 600 2650 1397
mp 561 2651 1397
mp 2589 2622 2652
intro 2653
mp 1085 1397 2654
= 224 1058
imp 2656 89
all 2657
imp 2658 89
+ 1063 127
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2659 2665
imp 2666 89
imp 2667 89
imp 1055 2668
imp 2669 89
imp 2670 89
imp 356 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
spec 2591 5 2620
mp 1083 2680 1397
imp 2469 1281
imp 1912 2682
spec 1012 17 1397
spec 2683 5 2684
mp 600 2685 1397
mp 563 2686 1397
mp 2679 2681 2687
intro 2688
mp 1087 2655 2689
intro 2690
intro 2691
intro 2692
gen 2693
gen 2694
gen 2695
mp 1095 2564 2696
intro 2697
imp 511 89
all 2699
imp 2700 89
imp 1046 2701
all 2702
imp 444 89
all 2704
imp 2705 89
ind 1046
spec 2704 0 1397
mp 617 2708 1397
intro 2709
mp 2706 2707 2710
imp 1083 89
all 2712
imp 2713 89
spec 2712 1 1397
imp 563 1083
imp 546 2716
spec 1012 5 1397
spec 2717 1 2718
mp 1009 2719 1397
mp 399 2720 1397
mp 511 2715 2721
intro 2722
mp 2714 1397 2723
intro 2724
spec 2712 193 1397
= 1015 1058
imp 2727 89
all 2728
imp 2729 89
+ 1063 246
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2737 89
imp 2738 89
imp 1055 2739
imp 2740 89
imp 2741 89
imp 356 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 561 2750
imp 546 2751
spec 1042 5 1397
spec 2752 1 2753
mp 1009 2754 1397
mp 379 2755 1397
mp 1039 2726 2756
intro 2757
mp 2714 1397 2758
intro 2759
mp 399 2725 2760
intro 2761
dne 2762
mp 2714 1397 2763
intro 2764
gen 2765
mp 1045 1397 2766
intro 2767
dne 2768
intro 2769
gen 2770
mp 2703 2711 2771
mp 1047 2698 2772
intro 2773
+ 1056 1
= 2775 1195
imp 2776 89
all 2777
imp 2778 89
+ 1200 226
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
imp 1192 2788
imp 2789 89
imp 2790 89
imp 356 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
= 7 718
imp 2800 89
all 2801
imp 2802 89
* 1 718
+ 2804 5
= 475 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 292
imp 1189 2813
all 2814
all 2815
imp 2816 89
imp 2787 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 840 292
imp 1225 2825
all 2826
all 2827
imp 2828 89
imp 1332 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
= 960 929
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 926 2842
imp 2843 89
imp 2844 292
imp 920 2845
all 2846
all 2847
imp 2848 89
imp 916 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
all 2857
all 2858
spec 952 5 1397
spec 2859 1 2860
spec 950 246 2861
spec 2837 168 2862
+ 1193 1
= 2864 1232
imp 2865 89
all 2866
imp 2867 89
+ 1237 476
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
imp 2876 89
imp 1228 2877
imp 2878 89
imp 2879 89
imp 356 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
+ 1230 1
= 2889 1295
imp 2890 89
all 2891
imp 2892 89
+ 1300 1048
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 1292 2902
imp 2903 89
imp 2904 89
imp 356 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
= 362 475
imp 2914 89
all 2915
imp 2916 89
= 59 512
imp 2918 89
all 2919
imp 2920 89
= 1 475
imp 372 2922
imp 2921 2923
all 2924
imp 2925 89
imp 2917 2926
imp 2927 89
imp 2928 2787
imp 2928 89
= 1229 1195
imp 2931 89
all 2932
imp 2933 89
+ 1200 225
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
imp 2930 2942
imp 2943 89
imp 2929 2944
imp 2945 89
= 112 349
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 347 2951
imp 2952 89
= 225 285
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 283 2958
imp 2959 89
= 225 390
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 388 2965
imp 2966 89
imp 379 2967
= 225 404
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 403 2973
imp 2974 89
imp 399 2975
imp 2976 89
imp 2968 2977
imp 2978 89
imp 2960 2979
imp 1225 2980
all 2981
all 2982
= 112 2869
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2868 2988
imp 2989 89
imp 2990 89
imp 2983 2991
imp 2992 89
imp 2993 89
imp 2953 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
spec 2911 5 1397
spec 2997 1 1397
* 51 112
s 3002
= 341 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 0
= 127 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
= 341 476
imp 3017 89
all 3018
imp 3019 89
= 341 1048
imp 3021 89
all 3022
imp 3023 89
* 51 127
s 3025
= 7 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 5
= 225 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
* 51 17
s 3040
= 7 3041
imp 3042 89
all 3043
imp 3044 89
* 1 3041
+ 3046 5
= 112 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 3045 3052
imp 3053 89
imp 3039 3054
imp 3024 3055
spec 2815 0 1397
spec 3056 0 3057
spec 450 225 1397
mp 3020 3058 3059
mp 3016 3060 1397
mp 356 1397 3061
= 5 512
imp 3063 89
* 382 225
s 3065
= 381 3066
imp 3067 89
all 3068
imp 3069 89
* 1 3066
+ 3071 6
= 475 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3070 3077
imp 3078 89
+ 382 1
= 3080 1185
imp 3081 89
all 3082
imp 3083 89
= 1015 1221
imp 3085 89
all 3086
imp 3087 89
* 1014 475
s 3089
= 7 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 5
= 512 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
* 1014 127
s 3104
= 7 3105
imp 3106 89
all 3107
imp 3108 89
* 1 3105
+ 3110 5
= 225 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
imp 3103 3118
imp 3088 3119
imp 936 2812
imp 1289 3121
all 3122
spec 3123 6 1397
spec 3120 193 3124
= 1015 6
imp 3126 89
all 3127
imp 3128 89
imp 2529 3129
spec 175 6 1397
spec 3130 512 3131
mp 1104 3132 1397
mp 3084 3125 3133
imp 379 3079
= 7 3066
imp 3136 89
all 3137
imp 3138 89
+ 3071 5
= 475 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
imp 399 3147
imp 3148 89
imp 3135 3149
= 420 960
imp 3151 89
all 3152
imp 3153 89
* 246 475
s 3155
= 7 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 5
= 512 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
= 381 3090
imp 3170 89
all 3171
imp 3172 89
+ 3095 6
= 512 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3173 3179
imp 3180 89
imp 561 3181
imp 563 3103
imp 3183 89
imp 3182 3184
imp 3185 89
imp 3169 3186
imp 3154 3187
* 382 512
s 3189
= 381 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 6
= 927 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
imp 379 3203
= 7 3190
imp 3205 89
all 3206
imp 3207 89
+ 3195 5
= 927 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 399 3216
imp 3217 89
imp 3204 3218
imp 3219 89
imp 936 3220
imp 1500 3221
all 3222
spec 3223 5 1397
spec 3188 1 3224
mp 1104 3225 1397
all 3123
imp 1361 970
all 3228
all 3229
= 420 1221
imp 3231 89
all 3232
imp 3233 89
imp 333 3169
imp 3234 3235
imp 3230 3236
s 1644
= 169 3238
imp 3239 89
all 3240
imp 3241 89
* 168 960
s 3243
= 7 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 5
= 1284 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
imp 3257 936
imp 3242 3258
all 3259
all 3260
imp 2812 936
imp 1289 3262
imp 3261 3263
all 3264
* 168 1284
s 3266
= 7 3267
imp 3268 89
all 3269
imp 3270 89
* 1 3267
+ 3272 5
= 1356 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3271 3278
imp 3279 89
imp 3280 969
imp 825 3281
all 3282
all 3283
imp 840 969
imp 977 3285
imp 3284 3286
all 3287
all 3288
* 168 1356
s 3290
= 7 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 5
= 1644 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
= 1284 833
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 831 3309
imp 3310 89
imp 3304 3311
imp 825 3312
all 3313
all 3314
= 927 881
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 879 3320
imp 3321 89
imp 3322 3257
imp 977 3323
imp 3315 3324
all 3325
all 3326
all 3327
* 168 1644
s 3329
= 7 3330
imp 3331 89
all 3332
imp 3333 89
v n13
* 1 3330
+ 3336 5
= 3335 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3334 3342
imp 3343 89
imp 3344 840
imp 825 3345
all 3346
all 3347
imp 984 3280
imp 977 3349
imp 3348 3350
all 3351
all 3352
all 3353
all 3354
v n14
= 3356 962
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 959 3361
imp 3362 89
imp 3363 840
imp 825 3364
all 3365
all 3366
= 1644 833
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 831 3372
imp 3373 89
imp 984 3374
imp 977 3375
imp 3367 3376
all 3377
all 3378
all 3379
all 3380
all 3381
spec 993 225 1397
spec 3382 127 3383
spec 3355 112 3384
spec 3328 17 3385
spec 3289 1048 3386
spec 3265 5 3387
spec 3237 1 3388
mp 3227 3389 1397
mp 1189 3390 1397
mp 292 3391 1397
mp 2812 3226 3392
mp 3135 1397 1397
intro 3394
intro 3395
mp 3150 3393 3396
intro 3397
dne 3398
mp 379 3399 1397
mp 3079 3134 3400
intro 3401
mp 398 1397 3402
spec 3120 1 3124
mp 3084 3404 3133
mp 3148 1397 1397
intro 3406
intro 3407
mp 3150 3393 3408
intro 3409
dne 3410
mp 399 3411 1397
mp 3147 3405 3412
intro 3413
mp 412 3403 3414
intro 3415
intro 3416
= 25 927
imp 3418 89
all 3419
imp 3420 89
imp 1861 89
imp 3422 2529
imp 121 3423
spec 210 5 1397
spec 3424 512 3425
= 420 6
imp 3427 89
all 3428
imp 3429 89
imp 3430 121
spec 648 5 1397
spec 3431 512 3432
mp 1189 3433 1397
mp 3421 3426 3434
mp 3064 3435 1397
mp 1104 3417 3436
mp 415 1397 3437
intro 3438
= 362 5
imp 3440 89
all 3441
imp 3442 89
imp 372 1086
imp 664 3444
all 3445
imp 3446 89
imp 3443 3447
imp 3448 89
* 380 127
s 3450
= 3080 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 168
= 225 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
imp 3449 3464
imp 3449 89
= 169 3451
imp 3467 89
all 3468
imp 3469 89
+ 3456 17
= 225 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3466 3478
imp 3479 89
imp 3465 3480
imp 3481 89
refl 5
law 3483
subst 373 5 512 1397 3484
= 362 960
imp 3486 89
all 3487
imp 3488 89
= 59 1284
imp 3490 89
all 3491
imp 3492 89
= 1 960
imp 372 3494
imp 3493 3495
all 3496
imp 3497 89
imp 3489 3498
imp 3499 89
* 1365 127
s 3501
= 381 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 6
= 225 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
imp 3500 3515
imp 3500 89
= 7 3502
imp 3518 89
all 3519
imp 3520 89
+ 3507 5
= 225 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3521 3527
imp 3528 89
imp 3517 3529
imp 3530 89
imp 3516 3531
imp 3532 89
* 1185 112
s 3534
= 7 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 5
= 127 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
+ 1048 1
= 3549 3535
imp 3550 89
all 3551
imp 3552 89
+ 3540 512
= 127 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
+ 1185 1
* 1221 127
s 3563
= 3562 3564
imp 3565 89
all 3566
imp 3567 89
* 1 3564
+ 3569 927
= 225 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3568 3575
imp 3576 89
= 7 3564
imp 3578 89
all 3579
imp 3580 89
+ 3569 5
= 225 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
= 512 1
imp 3589 3590
imp 3577 3591
* 1285 225
s 3593
= 169 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 17
= 475 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
= 7 3594
imp 3608 89
all 3609
imp 3610 89
+ 3599 5
= 475 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
imp 3619 104
imp 3607 3620
all 3621
= 169 3156
imp 3623 89
all 3624
imp 3625 89
+ 3161 17
= 512 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 3169 104
imp 3634 3635
all 3636
all 3637
= 927 314
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 312 3643
imp 3644 89
= 927 326
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 325 3650
imp 3651 89
imp 3652 104
imp 3645 3653
all 3654
all 3655
all 3656
spec 339 112 1397
spec 3657 17 3658
spec 3638 512 3659
spec 3622 475 3660
spec 3592 1 3661
* 1185 225
s 3663
= 3549 3664
imp 3665 89
all 3666
imp 3667 89
* 1 3664
+ 3669 512
= 475 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 3668 3675
imp 3676 89
= 3562 1185
imp 3678 89
all 3679
imp 3680 89
+ 1221 1
= 3682 1221
imp 3683 89
all 3684
imp 3685 89
* 1221 475
s 3687
= 7 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 5
= 512 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
imp 3701 3589
imp 3686 3702
spec 3123 512 1397
spec 3703 475 3704
spec 92 1048 1397
mp 3681 3705 3706
mp 3677 3707 1397
mp 3561 3662 3708
= 169 758
imp 3710 89
all 3711
imp 3712 89
* 1 758
+ 3714 17
= 225 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
subst 3722 5 512 1397 1397
mp 3548 3709 3723
subst 3533 475 1 3724 1397
subst 3482 512 5 3485 3725
mp 415 1397 3726
intro 3727
mp 3064 3439 3728
intro 3729
dne 3730
intro 3731
intro 3732
gen 3733
gen 3734
mp 1192 1397 3735
mp 2787 3736 1397
intro 3737
mp 2790 3062 3738
intro 3739
mp 2793 3001 3740
intro 3741
mp 2999 3000 3742
intro 3743
intro 3744
intro 1397
mp 2929 1397 3746
mp 2928 1397 1397
intro 3748
dne 3749
intro 3750
mp 2943 3747 3751
intro 3752
mp 2946 3745 3753
intro 3754
mp 2816 1397 1397
intro 3756
intro 3757
mp 2818 1397 3758
intro 3759
dne 3760
mp 2816 3755 3761
intro 3762
mp 2787 1397 1397
intro 3764
intro 3765
mp 2818 1397 3766
intro 3767
dne 3768
mp 2787 3763 3769
intro 3770
mp 2819 3771 1397
mp 2913 1397 3772
intro 3773
gen 3774
mp 2821 1397 3775
intro 3776
dne 3777
mp 2888 1397 3778
intro 3779
gen 3780
mp 2824 2863 3781
intro 3782
dne 3783
intro 3784
mp 916 1397 1397
intro 3786
intro 3787
mp 999 1397 3788
intro 3789
dne 3790
mp 916 3785 3791
intro 3792
mp 997 1397 1397
intro 3794
intro 3795
mp 999 1397 3796
intro 3797
dne 3798
mp 997 3793 3799
intro 3800
mp 1000 1397 1397
intro 3802
intro 3803
mp 1002 1397 3804
intro 3805
dne 3806
mp 1000 3801 3807
intro 3808
mp 356 1397 1397
intro 3810
intro 3811
mp 1002 1397 3812
intro 3813
dne 3814
mp 356 3809 3815
intro 3816
mp 1003 3817 1397
mp 2799 1397 3818
intro 3819
gen 3820
mp 1005 1397 3821
intro 3822
dne 3823
mp 2589 1397 3824
intro 3825
gen 3826
mp 1008 1397 3827
intro 3828
dne 3829
intro 3830
intro 3831
gen 3832
gen 3833
mp 1043 2774 3834
intro 3835
imp 2942 89
imp 1192 3837
imp 3838 89
imp 3839 89
imp 356 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 2942 2817
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
spec 2837 17 2862
= 1504 1232
imp 3857 89
all 3858
imp 3859 89
+ 1237 475
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
imp 3868 89
imp 1228 3869
imp 3870 89
imp 3871 89
imp 356 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
= 3549 1295
imp 3881 89
all 3882
imp 3883 89
+ 1300 512
= 17 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3884 3890
imp 3891 89
imp 3892 89
imp 1292 3893
imp 3894 89
imp 3895 89
imp 356 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
= 112 3861
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3860 3909
imp 3910 89
imp 3911 89
imp 2983 3912
imp 3913 89
imp 3914 89
imp 2953 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
spec 3902 5 1397
spec 3918 1 1397
mp 2942 3736 1397
intro 3923
mp 3839 3062 3924
intro 3925
mp 3842 3922 3926
intro 3927
mp 3920 3921 3928
intro 3929
intro 3930
mp 2929 1397 3751
mp 2943 3932 3746
intro 3933
mp 2946 3931 3934
intro 3935
mp 3849 1397 3758
intro 3937
dne 3938
mp 2816 3936 3939
intro 3940
mp 2942 1397 1397
intro 3942
intro 3943
mp 3849 1397 3944
intro 3945
dne 3946
mp 2942 3941 3947
intro 3948
mp 3850 3949 1397
mp 3904 1397 3950
intro 3951
gen 3952
mp 3852 1397 3953
intro 3954
dne 3955
mp 3880 1397 3956
intro 3957
gen 3958
mp 3855 3856 3959
intro 3960
dne 3961
intro 3962
mp 916 3963 3791
intro 3964
mp 997 3965 3799
intro 3966
mp 1000 3967 3807
intro 3968
mp 356 3969 3815
intro 3970
mp 1003 3971 1397
mp 3848 1397 3972
intro 3973
gen 3974
mp 1005 1397 3975
intro 3976
dne 3977
mp 2679 1397 3978
intro 3979
gen 3980
mp 1008 1397 3981
intro 3982
dne 3983
intro 3984
intro 3985
gen 3986
gen 3987
mp 1013 3836 3988
intro 3989
* 246 512
s 3991
= 7 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 5
= 927 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
imp 4005 89
all 4006
imp 969 89
all 4008
imp 4009 89
= 1284 285
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 283 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
all 4020
spec 473 475 1397
spec 4021 225 4022
spec 4010 5 4023
= 169 3992
imp 4025 89
all 4026
imp 4027 89
+ 3997 17
= 927 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4028 4034
imp 4035 89
* 223 927
s 4037
= 7 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 5
= 960 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
= 169 721
imp 4052 89
all 4053
imp 4054 89
* 1 721
+ 4056 17
= 475 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
= 7 721
imp 4065 89
all 4066
imp 4067 89
+ 4056 5
= 475 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
* 223 475
s 4077
= 169 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 17
= 512 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
= 7 4078
imp 4092 89
all 4093
imp 4094 89
+ 4083 5
= 512 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4095 4101
imp 4102 89
imp 4103 104
imp 4091 4104
* 226 512
s 4106
= 169 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 17
= 927 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
= 7 4107
imp 4121 89
all 4122
imp 4123 89
+ 4112 5
= 927 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 104
imp 4120 4133
all 4134
* 246 927
s 4136
= 169 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 17
= 960 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
= 7 4137
imp 4151 89
all 4152
imp 4153 89
+ 4142 5
= 960 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
imp 4162 104
imp 4150 4163
all 4164
all 4165
= 1284 314
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 312 4171
imp 4172 89
= 1284 326
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 325 4178
imp 4179 89
imp 4180 104
imp 4173 4181
all 4182
all 4183
all 4184
spec 339 225 1397
spec 4185 127 4186
spec 4166 17 4187
spec 4135 1 4188
spec 4105 5 4189
= 420 127
imp 4191 89
all 4192
imp 4193 89
= 224 225
imp 4195 89
all 4196
imp 4197 89
imp 4051 4103
imp 4198 4199
imp 920 3258
all 4201
spec 4202 17 1397
spec 4200 1 4203
mp 4194 4204 1397
mp 4005 4205 1397
mp 4076 4190 4206
mp 4064 4207 1397
subst 4051 1 5 4208 1397
mp 4036 1397 4209
intro 4210
gen 4211
mp 4007 4024 4212
intro 4213
dne 4214
intro 4215
intro 4216
intro 4217
gen 4218
gen 4219
gen 4220
gen 4221
gen 4222
gen 4223
gen 4224
mp 994 3990 4225
intro 4226
imp 705 664
imp 625 4228
all 4229
+ 225 17
+ 4231 1
= 4232 5
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 89
imp 625 4240
imp 4241 89
imp 4242 89
all 4243
+ 475 112
+ 4245 1
= 4246 5
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 667 4251
imp 4252 89
imp 4253 89
imp 625 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
spec 677 113 1397
spec 4259 5 4260
imp 969 292
imp 516 4262
all 4263
all 4264
imp 4265 89
imp 588 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 936 888
imp 920 4275
all 4276
all 4277
imp 4278 89
all 4279
= 8 225
imp 4281 89
all 4282
imp 4283 89
imp 4284 664
imp 625 4285
all 4286
= 2398 5
imp 4288 89
all 4289
imp 4290 89
imp 969 888
imp 516 4292
all 4293
all 4294
imp 4295 89
all 4296
imp 4297 89
imp 4291 4298
imp 4287 4299
imp 625 4300
+ 512 1
= 4302 5
imp 4303 89
all 4304
imp 4305 89
imp 3257 888
imp 825 4307
all 4308
all 4309
imp 4310 89
all 4311
imp 4312 89
imp 4306 4313
imp 667 4314
imp 625 4315
all 4316
+ 927 1
= 4318 5
imp 4319 89
all 4320
imp 4321 89
= 1356 833
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 831 4327
imp 4328 89
imp 4329 888
imp 825 4330
all 4331
all 4332
imp 4333 89
all 4334
imp 4335 89
imp 4322 4336
imp 667 4337
imp 625 4338
all 4339
all 4340
spec 901 127 1397
spec 4341 112 4342
spec 4317 17 4343
spec 4301 1 4344
mp 625 4345 1397
mp 4230 4346 1397
= 1400 4231
imp 4348 89
all 4349
imp 4350 89
= 2398 4245
imp 4352 89
all 4353
imp 4354 89
imp 4250 4291
imp 4355 4356
= 4302 17
imp 4358 89
all 4359
imp 4360 89
imp 108 4306
imp 4361 4362
all 4363
+ 127 5
spec 125 127 1397
spec 4364 4365 4366
spec 4357 1 4367
= 4365 4365
spec 4349 5 1397
refl 4365
law 4371
mp 4369 4370 4372
intro 4373
mp 4351 4368 4374
mp 4236 4375 1397
mp 1404 4347 4376
imp 3257 292
imp 1104 4378
all 4379
all 4380
imp 4381 89
imp 1876 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
* 226 112
s 4391
= 224 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 127
= 5 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
= 127 2805
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 2803 4410
imp 4411 89
= 112 2805
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 2803 4417
imp 4418 89
imp 4412 4419
imp 516 4420
all 4421
all 4422
imp 4423 89
imp 4405 4424
imp 4425 89
imp 4426 89
all 4427
imp 4284 370
imp 625 4429
all 4430
= 8 475
imp 4432 89
all 4433
imp 4434 89
imp 4435 554
imp 625 4436
all 4437
* 476 127
s 4439
= 169 4440
imp 4441 89
all 4442
imp 4443 89
* 1 4440
+ 4445 17
= 5 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4444 4451
imp 4452 89
= 225 833
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 831 4458
imp 4459 89
imp 4460 847
imp 1104 4461
all 4462
all 4463
imp 4464 89
imp 4453 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 660 4470
imp 4438 4471
imp 811 4472
imp 660 709
imp 625 4474
all 4475
= 5 4057
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4055 4481
imp 4482 89
= 475 929
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 926 4488
imp 4489 89
= 112 929
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 926 4495
imp 4496 89
imp 4490 4497
imp 825 4498
all 4499
all 4500
imp 4501 89
imp 4483 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 705 4507
imp 4476 4508
imp 701 4509
all 4510
spec 863 1 1397
spec 862 5 4512
spec 4511 112 4513
spec 4473 17 4514
mp 621 4515 1397
mp 4431 4516 1397
= 4246 17
imp 4518 89
all 4519
imp 4520 89
= 113 4245
imp 4522 89
all 4523
imp 4524 89
+ 512 127
= 128 4526
imp 4527 89
all 4528
imp 4529 89
+ 4526 1
= 4531 5
imp 4532 89
all 4533
imp 4534 89
imp 4535 873
imp 4530 4536
spec 2058 4231 2059
spec 4537 5 4538
+ 17 225
= 4540 4231
spec 4523 225 1397
+ 1 112
= 113 4543
spec 15 17 1397
spec 4544 225 4545
mp 4541 4542 4546
intro 4547
mp 4525 4539 4548
mp 4521 4549 1397
mp 117 4517 4550
= 1504 1471
imp 4552 89
all 4553
imp 4554 89
+ 1476 475
= 17 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
imp 3280 292
imp 1466 4564
all 4565
all 4566
imp 4567 89
imp 4563 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
spec 4574 1 1397
imp 969 4419
imp 516 4578
all 4579
all 4580
imp 4581 89
imp 4405 4582
imp 4583 89
spec 4385 17 1397
mp 4405 1397 1397
= 420 927
imp 4587 89
all 4588
imp 4589 89
= 225 3162
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 3160 4595
imp 4596 89
= 127 3162
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 3160 4602
imp 4603 89
imp 4597 4604
imp 4590 4605
= 225 929
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 926 4611
imp 4612 89
imp 4490 4613
imp 1466 4614
all 4615
spec 4616 5 1397
spec 4606 1 4617
mp 516 4618 1397
* 246 960
s 4620
= 7 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 5
= 1284 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
imp 4634 4597
imp 4590 4635
imp 3280 4490
imp 1466 4637
all 4638
spec 4639 5 1397
spec 4636 1 4640
mp 516 4641 1397
mp 969 4642 1397
mp 4412 4619 4643
intro 4644
intro 4645
gen 4646
gen 4647
mp 4581 4586 4648
intro 4649
mp 4584 4585 4650
intro 4651
mp 4387 4577 4652
intro 4653
intro 4654
mp 4423 1397 1397
intro 4656
intro 4657
mp 4425 1397 4658
intro 4659
dne 4660
mp 4423 4655 4661
intro 4662
intro 4586
intro 4664
mp 4425 1397 4665
intro 4666
dne 4667
mp 4405 4663 4668
intro 4669
mp 4426 4670 1397
mp 4576 1397 4671
intro 4672
gen 4673
mp 4428 4551 4674
intro 4675
dne 4676
mp 4390 1397 4677
intro 4678
gen 4679
mp 4280 4377 4680
intro 4681
dne 4682
intro 4683
mp 4236 1397 1397
intro 4685
intro 4686
mp 4238 1397 4687
intro 4688
dne 4689
mp 4236 4684 4690
intro 4691
mp 4230 1397 1397
intro 4693
intro 4694
mp 4238 1397 4695
intro 4696
dne 4697
mp 4230 4692 4698
intro 4699
mp 4239 1397 1397
intro 4701
intro 4702
mp 4241 1397 4703
intro 4704
dne 4705
mp 4239 4700 4706
intro 4707
mp 625 1397 1397
intro 4709
intro 4710
mp 4241 1397 4711
intro 4712
dne 4713
mp 625 4708 4714
intro 4715
mp 4242 4716 1397
mp 4274 1397 4717
intro 4718
gen 4719
mp 4244 4261 4720
intro 4721
dne 4722
gen 4723
gen 4724
gen 4725
gen 4726
mp 953 4227 4727
intro 4728
= 169 127
imp 4730 89
all 4731
imp 4732 89
imp 936 4419
imp 4733 4734
all 4735
all 4736
imp 4737 89
all 4738
imp 4739 89
imp 660 4740
all 4741
= 25 17
imp 4743 89
all 4744
imp 4745 89
spec 4741 5 1397
spec 92 5 1397
mp 4746 4747 4748
intro 4749
= 169 223
imp 4751 89
all 4752
imp 4753 89
imp 4754 4734
all 4755
all 4756
imp 4757 89
all 4758
imp 4759 89
imp 756 4760
imp 4741 4761
all 4762
= 2 17
imp 4764 89
all 4765
imp 4766 89
imp 360 889
all 4768
all 4769
imp 4770 89
all 4771
imp 4772 89
imp 4767 4773
ind 4741
= 0 285
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 283 4780
imp 4781 89
imp 2812 4782
imp 360 4783
all 4784
all 4785
spec 4771 0 1397
= 169 17
imp 4788 89
all 4789
imp 4790 89
spec 181 5 1397
= 420 0
imp 4793 89
all 4794
imp 4795 89
imp 97 2529
imp 4796 4797
= 224 17
imp 4799 89
all 4800
imp 4801 89
= 224 5
imp 4803 89
all 4804
imp 4805 89
imp 108 4806
imp 4802 4807
all 4808
spec 125 6 1397
spec 4809 0 4810
spec 4798 5 4811
mp 360 4812 1397
spec 97 5 1397
mp 4767 4813 4814
mp 4791 4792 4815
intro 4816
dne 4817
intro 4818
intro 4819
gen 4820
gen 4821
mp 4786 4787 4822
intro 4823
intro 4824
mp 4774 4775 4825
mp 660 1397 1397
= 169 226
imp 4828 89
all 4829
imp 4830 89
imp 969 847
imp 4831 4832
all 4833
all 4834
imp 4835 89
all 4836
imp 4837 89
imp 3169 89
all 4839
imp 936 89
all 4841
imp 4842 89
= 960 285
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 283 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
all 4853
spec 473 225 1397
spec 4854 127 4855
spec 4843 5 4856
imp 3257 4497
imp 480 4858
all 4859
all 4860
imp 4861 89
all 4862
imp 4863 89
* 223 225
s 4865
= 169 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 17
= 5 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4613 4497
imp 920 4880
all 4881
all 4882
imp 4883 89
imp 4879 4884
imp 4885 89
imp 4886 89
all 4887
= 341 225
imp 4889 89
all 4890
imp 4891 89
imp 4284 2483
imp 625 4893
all 4894
* 226 475
s 4896
= 169 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 17
= 5 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
= 475 962
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 959 4915
imp 4916 89
= 112 962
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 959 4922
imp 4923 89
imp 4917 4924
imp 516 4925
all 4926
all 4927
imp 4928 89
imp 4910 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4284 4934
imp 4895 4935
imp 4892 4936
= 341 475
imp 4938 89
all 4939
imp 4940 89
imp 660 2921
imp 625 4942
all 4943
= 5 4029
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4028 4949
imp 4950 89
= 512 3250
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 3248 4956
imp 4957 89
= 112 3250
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 3248 4963
imp 4964 89
imp 4958 4965
imp 825 4966
all 4967
all 4968
imp 4969 89
imp 4951 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4435 4975
imp 4944 4976
imp 4941 4977
all 4978
= 927 833
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 831 4984
imp 4985 89
imp 4986 847
imp 825 4987
all 4988
all 4989
imp 4990 89
imp 821 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 660 4996
imp 814 4997
imp 811 4998
all 4999
all 5000
spec 863 5 1397
spec 5001 112 5002
spec 4979 17 5003
spec 4937 1 5004
mp 701 5005 1397
= 8 512
imp 5007 89
all 5008
imp 5009 89
imp 5010 2483
imp 625 5011
spec 5012 1 1397
mp 625 5013 1397
= 128 475
imp 5015 89
all 5016
imp 5017 89
= 25 225
imp 5019 89
all 5020
imp 5021 89
imp 1404 108
imp 5022 5023
spec 125 1 1397
spec 124 112 5025
spec 5024 225 5026
mp 705 5027 1397
mp 5018 5028 1397
mp 4435 5014 5029
intro 5030
intro 5031
gen 5032
mp 712 5006 5033
= 4302 127
imp 5035 89
all 5036
imp 5037 89
imp 4322 108
imp 3421 5039
spec 124 475 5025
spec 5040 112 5041
* 223 512
s 5043
= 7 5044
imp 5045 89
all 5046
imp 5047 89
* 1 5044
+ 5049 5
= 927 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5048 5055
imp 5056 89
= 8 927
imp 5058 89
all 5059
imp 5060 89
imp 5057 5061
= 8 960
imp 5063 89
all 5064
imp 5065 89
imp 969 5066
all 5067
= 8 1284
imp 5069 89
all 5070
imp 5071 89
imp 4017 5072
all 5073
all 5074
spec 868 475 1397
spec 5075 225 5076
spec 5068 17 5077
spec 5062 1 5078
mp 3169 5079 1397
mp 5010 5042 5080
mp 5038 5081 1397
mp 705 5034 5082
imp 3280 4924
imp 1052 5084
all 5085
all 5086
imp 5087 89
all 5088
imp 5089 89
spec 5088 1 1397
= 5 225
imp 5092 89
= 420 512
imp 5094 89
all 5095
imp 5096 89
= 475 4155
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 4154 5102
imp 5103 89
= 127 4155
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 4154 5109
imp 5110 89
imp 5104 5111
imp 5097 5112
= 225 3250
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 3248 5118
imp 5119 89
imp 4958 5120
imp 1104 5121
all 5122
spec 5123 5 1397
spec 5113 1 5124
mp 920 5125 1397
* 246 1284
s 5127
= 7 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 5
= 1356 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
imp 5141 5104
imp 5097 5142
imp 3304 4958
imp 1104 5144
all 5145
spec 5146 5 1397
spec 5143 1 5147
mp 920 5148 1397
mp 3257 5149 1397
mp 4613 5126 5150
intro 5151
= 25 475
imp 5153 89
all 5154
imp 5155 89
spec 3424 225 3425
spec 3431 225 3432
mp 480 5158 1397
mp 5156 5157 5159
mp 5093 5160 1397
mp 920 5152 5161
mp 4497 1397 5162
intro 5163
* 6 927
s 5165
= 169 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 17
= 127 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
subst 373 5 225 1397 3484
* 476 960
s 5181
= 7 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 5
= 1284 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
* 1048 927
s 5196
= 7 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 5
= 127 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
= 224 5182
imp 5211 89
all 5212
imp 5213 89
+ 5187 127
= 1284 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5214 5220
imp 5221 89
* 1048 1284
s 5223
= 1229 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 225
= 1356 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
= 7 5224
imp 5238 89
all 5239
imp 5240 89
+ 5229 5
= 1356 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
= 127 1
imp 5249 5250
imp 5237 5251
* 1185 1356
s 5253
= 169 5254
imp 5255 89
all 5256
imp 5257 89
* 1 5254
+ 5259 17
= 1644 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5258 5265
imp 5266 89
= 7 5254
imp 5268 89
all 5269
imp 5270 89
+ 5259 5
= 1644 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
imp 5279 104
imp 5267 5280
all 5281
* 246 1644
s 5283
= 169 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 17
= 3335 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
= 7 5284
imp 5298 89
all 5299
imp 5300 89
+ 5289 5
= 3335 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5301 5307
imp 5308 89
imp 5309 104
imp 5297 5310
all 5311
all 5312
= 3356 314
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 312 5318
imp 5319 89
= 3356 326
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 325 5325
imp 5326 89
imp 5327 104
imp 5320 5328
all 5329
all 5330
all 5331
spec 339 960 1397
spec 5332 927 5333
spec 5313 225 5334
spec 5282 112 5335
spec 5252 1 5336
mp 5222 5337 1397
mp 5195 5338 1397
subst 5210 112 1 5339 1397
intro 5340
* 6 1284
s 5342
= 169 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 17
= 1356 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
refl 225
law 5357
subst 2922 225 5 5180 5358
subst 5356 5 225 5359 1397
mp 5195 5341 5360
subst 5179 225 5 5180 5361
mp 4497 1397 5362
intro 5363
mp 5093 5164 5364
intro 5365
dne 5366
intro 5367
intro 5368
gen 5369
gen 5370
mp 4861 5091 5371
intro 5372
intro 5373
mp 4883 1397 1397
intro 5375
intro 5376
mp 4885 1397 5377
intro 5378
dne 5379
mp 4883 5374 5380
intro 5381
mp 4879 1397 1397
intro 5383
intro 5384
mp 4885 1397 5385
intro 5386
dne 5387
mp 4879 5382 5388
intro 5389
mp 4886 5390 1397
mp 5090 1397 5391
intro 5392
gen 5393
mp 4888 5083 5394
intro 5395
dne 5396
mp 4864 1397 5397
intro 5398
gen 5399
mp 4840 4857 5400
intro 5401
dne 5402
mp 4838 1397 5403
intro 5404
gen 5405
mp 4739 4827 5406
intro 5407
dne 5408
intro 5409
imp 186 108
imp 2521 5411
spec 124 193 5025
spec 5412 17 5413
spec 102 1 1397
mp 102 5414 5415
mp 756 5416 1397
mp 660 5410 5417
intro 5418
intro 5419
gen 5420
mp 4763 4826 5421
mp 4742 4750 5422
intro 5423
intro 5424
intro 5425
gen 5426
gen 5427
gen 5428
gen 5429
mp 902 4729 5430
intro 5431
mp 289 1397 1397
intro 5433
intro 5434
mp 291 1397 5435
intro 5436
dne 5437
+ 5 284
= 5439 127
spec 5020 284 1397
* 5 308
+ 17 5442
= 5443 1
refl 127
law 5445
subst 2484 127 285 1397 5446
= 25 42
spec 15 5 1397
spec 5448 284 5449
subst 5444 285 127 5447 5450
mp 5440 5441 5451
intro 5452
mp 5022 1397 5453
intro 5454
gen 5455
mp 288 5438 5456
intro 5457
dne 5458
intro 5459
gen 5460
gen 5461
gen 5462
gen 5463
mp 869 5432 5464
intro 5465
= 7 127
imp 5467 89
all 5468
imp 5469 89
* 6 225
s 5471
* 5472 1
* 4866 17
s 5474
= 5473 5475
imp 5476 89
all 5477
imp 5478 89
imp 5470 5479
all 5480
imp 5481 89
all 5482
imp 204 709
imp 625 5484
all 5485
* 6 475
s 5487
* 5488 1
* 3156 17
s 5490
= 5489 5491
imp 5492 89
all 5493
imp 5494 89
imp 756 5495
all 5496
imp 5497 89
all 5498
imp 5499 89
imp 5486 5500
imp 701 5501
spec 773 17 1397
spec 5502 5 5503
mp 811 5504 1397
mp 814 5505 1397
= 420 4866
imp 5507 89
all 5508
imp 5509 89
+ 4871 112
= 5 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5510 5516
imp 5517 89
imp 936 4497
imp 920 5519
all 5520
all 5521
imp 5522 89
imp 5518 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
* 308 5
s 5529
* 307 225
+ 5531 17
* 5530 5532
+ 225 5533
= 5534 314
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 312 5539
imp 5540 89
* 4897 112
s 5542
* 4896 512
+ 5544 127
* 5543 5545
+ 512 5546
= 5547 833
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 831 5552
imp 5553 89
imp 840 5554
imp 825 5555
all 5556
all 5557
imp 5558 89
imp 5541 5559
imp 5560 89
s 293
* 278 127
+ 5563 5
* 5562 5564
+ 127 5565
spec 5526 5566 1397
= 25 307
imp 5568 89
all 5569
imp 5570 89
imp 121 3430
spec 175 5 1397
spec 5572 278 5573
= 128 307
imp 5575 89
all 5576
imp 5577 89
= 25 127
imp 5579 89
all 5580
imp 5581 89
= 113 225
imp 5583 89
all 5584
imp 5585 89
imp 1404 121
imp 5586 5587
spec 2532 112 2533
spec 5588 278 5589
mp 5582 5590 1397
+ 3025 1
= 5592 307
imp 5593 89
all 5594
imp 5595 89
= 128 3025
imp 5597 89
all 5598
imp 5599 89
* 51 225
= 1400 5601
imp 5602 89
all 5603
imp 5604 89
+ 5601 1
= 5606 5
imp 5607 89
all 5608
imp 5609 89
imp 5610 1404
imp 5605 5611
= 2398 17
imp 5613 89
all 5614
imp 5615 89
imp 108 4291
imp 5616 5617
all 5618
spec 125 112 1397
spec 5619 3002 5620
spec 5612 278 5621
= 112 3002
imp 5250 1404
spec 110 112 1397
spec 5624 3002 5625
= 1 3025
spec 56 112 1397
refl 3002
law 5629
subst 5627 3002 112 5628 5630
mp 5623 5626 5631
mp 5600 5622 5632
= 128 127
imp 5634 89
all 5635
imp 5636 89
= 341 246
imp 5638 89
all 5639
imp 5640 89
= 341 223
imp 5642 89
all 5643
imp 5644 89
= 5606 231
imp 5646 89
all 5647
imp 5648 89
imp 1404 5649
imp 5645 5650
= 341 226
imp 5652 89
all 5653
imp 5654 89
+ 3040 1
= 5656 520
imp 5657 89
all 5658
imp 5659 89
imp 108 5660
imp 5655 5661
all 5662
= 5656 148
imp 5664 89
all 5665
imp 5666 89
imp 108 5667
imp 811 5668
all 5669
all 5670
spec 157 51 1397
spec 5671 168 5672
spec 5663 112 5673
spec 5651 112 5674
spec 450 17 1397
mp 5641 5675 5676
spec 92 112 1397
mp 5637 5677 5678
mp 5596 5633 5679
mp 5578 5591 5680
mp 5571 5574 5681
mp 312 1397 5682
* 1 5564
+ 5684 127
* 5685 279
+ 5686 5
= 5566 5687
spec 5536 5685 1397
s 788
* 5690 5532
+ 225 5691
* 1 5532
+ 5693 225
* 5694 308
+ 5695 17
= 5692 5696
* 4866 1
s 5698
* 4865 475
+ 5700 5
* 5699 5701
+ 475 5702
* 1 5701
+ 5704 475
* 5705 4866
+ 5706 5
= 5703 5707
all 5708
* 4897 1
s 5710
* 4896 17
+ 5712 5
* 5711 5713
+ 17 5714
* 1 5713
+ 5716 17
* 5717 4897
+ 5718 5
= 5715 5719
all 5720
all 5721
spec 786 278 1397
spec 5722 127 5723
spec 5709 5 5724
spec 5697 1 5725
mp 5688 5689 5726
intro 5727
mp 5538 5683 5728
intro 5729
mp 5541 1397 5730
* 827 1
= 5732 5546
imp 5733 89
all 5734
imp 5735 89
* 3992 1
= 5737 5
imp 5738 89
all 5739
imp 5740 89
+ 927 5
= 5742 4029
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 4028 5747
imp 5748 89
imp 5741 5749
imp 4036 5750
+ 5700 112
* 5475 5752
= 169 4038
imp 5754 89
all 5755
imp 5756 89
+ 4043 17
= 960 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5757 5763
imp 5764 89
* 4038 1
= 5766 5
imp 5767 89
all 5768
imp 5769 89
+ 960 5
= 5771 5758
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5757 5776
imp 5777 89
imp 5770 5778
imp 5765 5779
all 5780
= 169 4621
imp 5782 89
all 5783
imp 5784 89
+ 4626 17
= 1284 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5785 5791
imp 5792 89
* 4621 1
= 5794 5
imp 5795 89
all 5796
imp 5797 89
+ 1284 5
= 5799 5786
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5785 5804
imp 5805 89
imp 5798 5806
imp 5793 5807
all 5808
all 5809
= 1356 314
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 312 5815
imp 5816 89
+ 1356 5
= 5818 314
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 312 5823
imp 5824 89
imp 792 5825
imp 5817 5826
all 5827
all 5828
all 5829
spec 806 475 1397
spec 5830 225 5831
spec 5810 5 5832
spec 5781 1 5833
spec 5751 5753 5834
mp 840 5835 1397
= 5732 5543
imp 5837 89
all 5838
imp 5839 89
* 476 512
s 5841
* 5842 127
s 5843
= 5737 5844
imp 5845 89
all 5846
imp 5847 89
* 5844 5
= 5737 5849
imp 5850 89
all 5851
imp 5852 89
imp 5848 5853
= 5766 17
imp 5855 89
all 5856
imp 5857 89
= 5766 69
imp 5859 89
all 5860
imp 5861 89
imp 5858 5862
all 5863
spec 645 5472 1397
spec 5864 5475 5865
spec 5854 5752 5866
= 7 475
imp 5868 89
all 5869
imp 5870 89
* 6 512
s 5872
* 5873 1
= 5874 5844
imp 5875 89
all 5876
imp 5877 89
imp 5871 5878
spec 5879 5 1397
mp 825 5880 1397
mp 5840 5867 5881
mp 5736 5836 5882
intro 5883
intro 5884
gen 5885
gen 5886
mp 5558 5731 5887
intro 5888
mp 5561 5567 5889
intro 5890
mp 5528 1397 5891
intro 5892
gen 5893
mp 5483 5506 5894
intro 5895
dne 5896
intro 5897
intro 5898
intro 5899
gen 5900
gen 5901
gen 5902
gen 5903
mp 864 5466 5904
intro 5905
mp 312 1397 1397
intro 5907
intro 5908
mp 320 1397 5909
intro 5910
dne 5911
mp 312 1397 5912
mp 318 1397 1397
intro 5914
intro 5915
mp 320 1397 5916
intro 5917
dne 5918
+ 475 17
= 5920 5511
imp 5921 89
all 5922
imp 5923 89
= 5698 17
imp 5925 89
all 5926
+ 4902 127
= 1434 5928
imp 5929 89
all 5930
imp 5931 89
* 8 4866
+ 5933 112
= 5920 5934
spec 5930 8 1397
* 18 4897
+ 5937 127
= 4543 5938
* 5 4866
+ 5940 112
= 1 512
refl 475
law 5943
subst 5942 475 5941 1397 5944
* 17 4897
+ 5946 127
+ 5947 1
= 5948 5938
* 4897 5
= 1 5950
refl 5698
law 5952
subst 5951 5698 17 1397 5953
refl 17
law 5955
subst 555 17 5698 5954 5956
+ 5947 5950
= 5958 1
* 127 225
* 1 5960
* 1 225
* 5 5960
* 5 225
+ 5964 112
+ 5963 5965
+ 5 5966
+ 5962 5967
+ 5961 5968
+ 1 5969
= 1 5938
= 5938 1
+ 5963 5964
+ 5 5973
+ 5962 5974
+ 5961 5975
+ 1 5976
+ 5977 112
* 225 475
* 5 5979
* 5 475
* 17 5979
* 17 475
+ 5982 5983
+ 17 5984
+ 5981 5985
+ 5980 5986
+ 5 5987
+ 5988 127
= 5989 1
+ 5976 112
+ 1 5991
+ 5987 127
+ 5 5993
= 5994 8
= 5993 1
+ 5975 112
+ 5961 5997
+ 5986 127
+ 5980 5999
+ 5980 1
= 6000 6001
= 5999 1
+ 5974 112
+ 5962 6004
+ 5985 127
+ 5981 6006
+ 5981 1
= 6007 6008
= 6006 1
+ 5973 112
+ 5 6011
+ 5984 127
+ 17 6013
= 6014 25
+ 5984 1
+ 5983 1
+ 5982 6017
= 6016 6018
* 475 512
* 112 6020
+ 6021 5
+ 6022 1
+ 6021 8
= 6023 6024
all 6025
spec 23 5963 1397
spec 6026 5964 6027
spec 6019 112 6028
refl 6012
law 6030
subst 6015 6011 5966 6029 6031
+ 5985 1
+ 17 6016
= 6033 6034
+ 112 8
= 159 6036
all 6037
spec 23 5 1397
spec 6038 5973 6039
spec 6035 112 6040
subst 6010 6012 5967 6032 6041
refl 6005
law 6043
subst 6009 6004 5967 6042 6044
+ 5986 1
+ 5981 6033
= 6046 6047
* 17 512
+ 6049 5
+ 6050 1
+ 6049 8
= 6051 6052
all 6053
spec 23 5962 1397
spec 6054 5974 6055
spec 6048 112 6056
subst 6003 6005 5968 6045 6057
refl 5998
law 6059
subst 6002 5997 5968 6058 6060
+ 5987 1
+ 5980 6046
= 6062 6063
* 17 6020
+ 6065 5
+ 6066 1
+ 6065 8
= 6067 6068
all 6069
spec 23 5961 1397
spec 6070 5975 6071
spec 6064 112 6072
subst 5996 5998 5969 6061 6073
refl 5992
law 6075
subst 5995 5991 5969 6074 6076
+ 5988 1
+ 5 6062
= 6078 6079
spec 23 1 1397
spec 22 5976 6081
spec 6080 112 6082
subst 5990 5992 5970 6077 6083
= 5938 2409
= 5937 1
+ 5960 225
+ 51 6087
* 13 6088
+ 5 17
+ 5979 475
+ 51 6091
* 6090 6092
= 6093 1
+ 5961 5962
+ 1 6095
+ 6096 5974
+ 5980 5981
+ 5 6098
+ 6099 5985
= 6100 1
+ 6095 5974
+ 1 6102
+ 6098 5985
+ 5 6104
= 6105 8
+ 6098 1
+ 5980 6008
= 6107 6108
spec 6070 5962 6071
spec 6109 5974 6110
refl 6103
law 6112
subst 6106 6102 5976 6111 6113
+ 6099 1
+ 5 6107
= 6115 6116
spec 22 6095 6081
spec 6117 5974 6118
subst 6101 6103 5977 6114 6119
* 1 6088
* 5 6088
+ 6121 6122
* 5 6092
* 17 6092
+ 6124 6125
= 6126 1
+ 6096 6122
+ 6099 6125
= 6129 6115
= 6125 1
* 5 51
* 5 6087
+ 6132 6133
* 17 51
* 17 6091
+ 6135 6136
= 6137 1
+ 5 6133
+ 17 6136
= 6140 25
+ 5979 1
* 17 6142
+ 5982 70
= 6143 6144
* 112 8
+ 148 634
= 6146 6147
all 6148
spec 74 5 1397
spec 6149 5960 6150
spec 6145 225 6151
refl 6139
law 6153
subst 6141 6133 5973 6152 6154
+ 1 6136
= 6137 6156
spec 53 5 1397
refl 6134
law 6159
subst 6157 6132 5 6158 6160
subst 6138 6139 5974 6155 6161
* 17 341
+ 6135 70
= 6163 6164
spec 6149 51 6150
spec 6165 6087 6166
subst 6131 6134 5974 6162 6167
refl 6128
law 6169
subst 6130 6122 5974 6168 6170
+ 1 6125
= 6126 6172
= 6124 1
* 1 6087
+ 52 6175
* 5 6091
+ 6132 6177
= 6178 1
+ 1 6175
+ 5 6177
= 6181 8
* 5 6142
+ 5980 59
= 6183 6184
spec 74 1 1397
spec 73 5960 6186
spec 6185 225 6187
refl 6180
law 6189
subst 6182 6175 6095 6188 6190
+ 1 6177
= 6178 6192
spec 53 1 1397
refl 6176
law 6195
subst 6193 52 1 6194 6196
subst 6179 6180 6096 6191 6197
* 5 341
+ 6132 59
= 6199 6200
spec 73 51 6186
spec 6201 6087 6202
subst 6174 6176 6096 6198 6203
refl 6123
law 6205
subst 6173 6121 6096 6204 6206
subst 6127 6128 6097 6171 6207
* 6090 1
+ 59 70
= 6209 6210
spec 80 1 1397
spec 79 5 6212
spec 6211 6088 6213
subst 6094 6123 6097 6208 6214
subst 6094 6097 5977 6120 6215
* 13 4866
* 6090 4897
= 6218 6209
= 4897 1
+ 6087 51
+ 6091 51
= 6222 1
+ 51 225
+ 5960 6224
+ 5979 341
+ 51 6142
= 6226 6227
+ 6020 8
+ 6020 1
+ 5 6230
= 6229 6231
all 6232
spec 34 5960 1397
spec 6233 51 6234
spec 6228 225 6235
+ 5960 2337
+ 475 51
+ 5979 6238
= 6239 6142
+ 1 475
= 2398 6241
spec 15 225 1397
spec 6242 51 6243
refl 6237
law 6245
subst 6240 2337 6224 6244 6246
+ 6091 1
+ 5979 2398
= 6248 6249
+ 6020 5
+ 6251 1
= 6252 6229
all 6253
spec 23 5960 1397
spec 6254 225 6255
spec 6250 51 6256
subst 6223 6237 6225 6247 6257
subst 6223 6225 6088 6236 6258
s 6087
= 1 6222
+ 6087 0
s 6262
+ 6091 0
s 6264
= 6265 193
add0 6087
law 6267
refl 6263
law 6269
subst 6266 6262 6087 6268 6270
addS 6087 0
law 6272
subst 6223 6263 6260 6271 6273
refl 6221
law 6275
subst 6261 6221 6260 6274 6276
= 4897 193
= 4896 1
* 2323 225
* 6224 475
= 6281 1
+ 225 5960
spec 6242 5960 6243
+ 5601 5960
* 51 475
+ 6286 5979
+ 1 5979
= 6287 6288
spec 56 225 1397
refl 6285
law 6291
subst 6289 5601 225 6290 6292
* 6224 1
* 225 1
+ 55 6295
= 6294 6296
+ 51 5
* 6298 1
+ 55 59
= 6299 6300
all 6301
spec 80 51 1397
spec 6302 127 6303
spec 6297 225 6304
subst 6282 6285 6283 6293 6305
subst 6282 6283 6087 6284 6306
* 1 475
= 4896 6308
= 226 1
= 1 2337
= 2337 1
= 1828 193
add0 127
law 6314
refl 2418
law 6316
subst 6313 2417 127 6315 6317
addS 127 0
law 6319
subst 6312 2418 223 6318 6320
refl 2335
law 6322
subst 6311 2335 223 6321 6323
subst 6310 2335 2323 2343 6324
refl 4865
law 6326
subst 6309 223 2323 6325 6327
subst 6279 6280 6087 6307 6328
refl 4866
law 6330
subst 6278 4865 6087 6329 6331
subst 6220 6260 6221 6277 6332
subst 6220 6221 6088 6259 6333
refl 6217
law 6335
subst 6219 4866 6088 6334 6336
= 5937 4902
spec 5448 1 5449
refl 5933
law 6340
subst 6338 8 13 6339 6341
subst 6086 6217 6089 6337 6342
subst 6086 6089 5977 6216 6343
refl 5934
law 6345
subst 6085 5933 5977 6344 6346
subst 5972 5978 5970 6084 6347
subst 5971 5934 5970 6348 6346
+ 5967 6096
+ 5983 127
+ 5982 6351
+ 17 6352
+ 6353 6099
= 6354 1
+ 5962 5966
+ 5961 6356
+ 1 6357
+ 5 6358
+ 5981 6352
+ 5980 6360
+ 5 6361
+ 17 6362
= 6363 1
+ 5 6357
+ 1 6365
+ 17 6361
+ 5 6367
= 6368 8
= 6367 1
+ 5 6356
+ 5961 6371
+ 17 6360
+ 5980 6373
= 6374 6001
+ 17 6008
+ 5981 25
= 6376 6377
+ 5 113
= 6036 6379
all 6380
spec 34 5 1397
spec 6381 5962 6382
spec 6378 5966 6383
refl 6372
law 6385
subst 6375 6371 5968 6384 6386
+ 17 6001
+ 5980 25
= 6388 6389
spec 6381 5961 6382
spec 6390 6356 6391
subst 6370 6372 5969 6387 6392
refl 6366
law 6394
subst 6369 6365 5969 6393 6395
spec 6381 1 6382
spec 32 6357 6397
subst 6364 6366 5970 6396 6398
+ 5966 6096
+ 5 6400
+ 6352 6099
+ 17 6402
= 6403 25
= 6402 1
+ 5962 5965
+ 5961 6406
+ 1 6407
+ 5963 6408
+ 5981 6351
+ 5980 6410
+ 5 6411
+ 5982 6412
= 6413 1
+ 5963 6407
+ 1 6415
+ 5982 6411
+ 5 6417
= 6418 8
= 6417 1
+ 5963 6406
+ 5961 6421
+ 5982 6410
+ 5980 6423
= 6424 6001
+ 5982 6008
+ 5982 1
+ 5981 6427
= 6426 6428
+ 6021 1
+ 5 6430
= 6024 6431
all 6432
spec 34 5963 1397
spec 6433 5962 6434
spec 6429 5965 6435
refl 6422
law 6437
subst 6425 6421 6356 6436 6438
+ 5982 6001
+ 5980 6427
= 6440 6441
spec 6433 5961 6434
spec 6442 6406 6443
subst 6420 6422 6357 6439 6444
refl 6416
law 6446
subst 6419 6415 6357 6445 6447
+ 5982 8
+ 5 6427
= 6449 6450
spec 6433 1 6434
spec 6451 6407 6452
subst 6414 6416 6358 6448 6453
+ 5965 6096
+ 5963 6455
+ 6351 6099
+ 5982 6457
= 6458 6427
= 6457 1
+ 5962 112
+ 5961 6461
+ 1 6462
+ 5964 6463
+ 5981 127
+ 5980 6465
+ 5 6466
+ 5983 6467
= 6468 1
+ 5964 6462
+ 1 6470
+ 5983 6466
+ 5 6472
= 6473 8
= 6472 1
+ 5964 6461
+ 5961 6476
+ 5983 6465
+ 5980 6478
= 6479 6001
+ 5983 6008
+ 5981 6017
= 6481 6482
* 112 512
+ 6484 8
+ 6484 1
+ 5 6486
= 6485 6487
all 6488
spec 34 5964 1397
spec 6489 5962 6490
spec 6483 112 6491
refl 6477
law 6493
subst 6480 6476 6406 6492 6494
+ 5983 6001
+ 5980 6017
= 6496 6497
spec 6489 5961 6490
spec 6498 6461 6499
subst 6475 6477 6407 6495 6500
refl 6471
law 6502
subst 6474 6470 6407 6501 6503
+ 5983 8
+ 5 6017
= 6505 6506
spec 6489 1 6490
spec 6507 6462 6508
subst 6469 6471 6408 6504 6509
+ 112 6096
+ 5964 6511
+ 127 6099
+ 5983 6513
= 6514 6017
= 6513 1
+ 112 6095
+ 1 6517
+ 127 6098
+ 5 6519
= 6520 8
= 6519 1
+ 112 5962
+ 5961 6523
+ 127 5981
+ 5980 6525
= 6526 6001
spec 2410 5962 2411
refl 6524
law 6529
subst 6527 6523 6461 6528 6530
+ 127 6001
+ 5980 128
= 6532 6533
spec 2331 5961 2332
spec 6534 5962 6535
subst 6522 6524 6462 6531 6536
refl 6518
law 6538
subst 6521 6517 6462 6537 6539
+ 127 8
+ 5 128
= 6541 6542
spec 2331 1 2332
spec 6543 6095 6544
subst 6516 6518 6463 6540 6545
refl 6512
law 6547
subst 6515 6511 6463 6546 6548
+ 6351 1
+ 5983 128
= 6550 6551
+ 6484 5
+ 6553 1
= 6554 6485
all 6555
spec 23 5964 1397
spec 6556 112 6557
spec 6552 6096 6558
subst 6460 6512 6464 6549 6559
subst 6460 6464 6408 6510 6560
refl 6456
law 6562
subst 6459 6455 6408 6561 6563
+ 6352 1
+ 5982 6550
= 6565 6566
spec 6026 5965 6027
spec 6567 6096 6568
subst 6405 6456 6409 6564 6569
subst 6405 6409 6358 6454 6570
refl 6401
law 6572
subst 6404 6400 6358 6571 6573
+ 6353 1
+ 17 6565
= 6575 6576
spec 6038 5966 6039
spec 6577 6096 6578
subst 6355 6401 6359 6574 6579
subst 6355 6359 5970 6399 6580
+ 5967 5698
+ 6353 5950
= 6583 6575
= 5950 1
* 6088 1
* 6092 5
= 6587 1
* 6087 1
+ 55 6589
* 6091 5
+ 342 6591
= 6592 1
+ 1 6589
+ 5 6591
= 6595 8
= 6591 1
* 5960 1
+ 6598 6295
* 5979 5
* 475 5
+ 6600 6601
= 6602 1
+ 5961 6295
+ 5980 6601
= 6605 6001
* 475 1
= 6607 6308
spec 66 225 1397
spec 6608 1 6609
refl 6604
law 6611
subst 6606 6295 5962 6610 6612
+ 1 6601
= 6602 6614
= 6600 1
* 127 5962
* 225 5981
= 6618 1
* 1 127
* 6620 225
* 5964 1
* 5 6295
= 6622 6623
spec 86 1 1397
spec 85 127 6625
spec 6624 225 6626
* 127 1
* 6628 225
* 225 5
* 6630 475
= 6631 6308
= 6295 5962
spec 66 127 1397
spec 6633 1 6634
refl 6629
law 6636
subst 6632 6628 6620 6635 6637
= 1 6631
* 6630 1
* 225 59
= 6640 6641
* 6601 1
* 475 59
= 6643 6644
all 6645
spec 86 127 1397
spec 6646 1 6647
spec 6642 225 6648
subst 6639 6629 6617 6649 6637
subst 6619 6629 6621 6638 6650
subst 6619 6621 5961 6627 6651
* 127 6295
* 225 6601
= 6654 6295
refl 6653
law 6656
subst 6655 6295 5962 6610 6657
* 5979 1
* 225 6607
= 6659 6660
spec 6646 225 6647
spec 6661 1 6662
subst 6616 6653 6617 6658 6663
subst 6616 6617 5961 6652 6664
refl 6599
law 6666
subst 6615 6598 5961 6665 6667
subst 6603 6604 6095 6613 6668
* 6091 1
+ 6659 6607
= 6670 6671
* 6251 1
* 6020 1
+ 6674 59
= 6673 6675
all 6676
spec 80 5960 1397
spec 6677 225 6678
spec 6672 1 6679
subst 6597 6599 6095 6669 6680
refl 6594
law 6682
subst 6596 6589 6095 6681 6683
+ 1 6591
= 6592 6685
spec 56 1 1397
refl 6590
law 6688
subst 6686 55 1 6687 6689
subst 6593 6594 6096 6684 6690
* 6092 1
+ 55 6670
= 6692 6693
spec 6302 6087 6303
spec 6694 1 6695
subst 6588 6590 6096 6691 6696
= 5950 64
subst 6698 4866 6088 6334 5953
subst 6585 6586 6096 6697 6699
refl 6582
law 6701
subst 6584 5698 6096 6700 6702
+ 1 5950
= 5958 6704
= 5947 1
= 5947 2409
= 5946 1
= 5946 70
refl 5940
law 6710
subst 6709 4866 6088 6334 6711
subst 6708 6122 5974 6168 6712
refl 5941
law 6714
subst 6707 5940 5974 6713 6715
subst 6706 6004 5967 6042 6716
+ 5941 5698
refl 6718
law 6719
subst 6705 5941 5967 6717 6720
subst 5959 6582 6350 6703 6721
subst 5959 6350 5970 6581 6722
subst 5959 5970 5934 6349 6723
subst 5949 5698 17 5957 6724
subst 5939 5941 475 5945 6725
mp 5935 5936 6726
intro 6727
mp 5932 1397 6728
intro 6729
gen 6730
mp 5927 1397 6731
intro 6732
dne 6733
mp 5924 1397 6734
intro 6735
gen 6736
mp 317 5919 6737
intro 6738
dne 6739
mp 797 5913 6740
intro 6741
intro 6742
intro 6743
gen 6744
gen 6745
gen 6746
gen 6747
gen 6748
mp 807 5906 6749
intro 6750
* 127 112
+ 6752 17
* 903 6753
+ 112 6754
= 6755 1
* 5 112
* 1 6757
* 17 112
* 1 6759
* 112 112
* 17 6761
* 1 6762
+ 17 6759
+ 5 6764
+ 6763 6765
+ 6760 6766
+ 6758 6767
+ 64 6768
* 5 6753
+ 6770 112
* 6771 223
+ 6772 17
= 1 6773
= 6773 1
+ 6763 6764
+ 6760 6776
+ 6758 6777
+ 64 6778
+ 6779 5
* 5 17
* 17 127
* 5 6782
* 112 127
* 5 6784
* 127 127
* 112 6786
* 5 6787
+ 112 6784
+ 6788 6789
+ 6785 6790
+ 6783 6791
+ 6781 6792
+ 6793 17
= 6794 1
+ 6778 5
+ 64 6796
+ 6792 17
+ 6781 6798
+ 6781 1
= 6799 6800
= 6798 1
+ 6777 5
+ 6758 6803
+ 6791 17
+ 6783 6805
+ 6783 1
= 6806 6807
= 6805 1
+ 6776 5
+ 6760 6810
+ 6790 17
+ 6785 6812
+ 6785 1
= 6813 6814
= 6812 1
+ 6764 5
+ 6763 6817
+ 6789 17
+ 6788 6819
+ 6788 1
= 6820 6821
= 6819 1
+ 5 6759
+ 17 6824
+ 112 25
+ 17 113
= 6826 6827
all 6543
spec 34 17 1397
spec 6829 5 6830
spec 6828 6759 6831
+ 6759 5
+ 17 6833
+ 6784 17
+ 112 6835
= 6836 113
+ 6784 1
+ 1 6784
= 6838 6839
spec 15 6759 1397
spec 6840 5 6841
refl 6834
law 6843
subst 6837 6833 6824 6842 6844
+ 6789 1
+ 112 6838
= 6846 6847
+ 4365 1
= 6849 6541
all 6850
spec 23 17 1397
spec 6851 6759 6852
spec 6848 5 6853
subst 6823 6834 6825 6845 6854
subst 6823 6825 6765 6832 6855
refl 6818
law 6857
subst 6822 6817 6765 6856 6858
+ 6790 1
+ 6788 6846
= 6860 6861
* 225 225
* 127 6863
* 17 6864
+ 6865 5
+ 6866 1
+ 6865 8
= 6867 6868
all 6869
spec 23 6763 1397
spec 6870 6764 6871
spec 6862 5 6872
subst 6816 6818 6766 6859 6873
refl 6811
law 6875
subst 6815 6810 6766 6874 6876
+ 6791 1
+ 6785 6860
= 6878 6879
* 17 5960
+ 6881 5
+ 6882 1
+ 6881 8
= 6883 6884
all 6885
spec 23 6760 1397
spec 6886 6776 6887
spec 6880 5 6888
subst 6809 6811 6767 6877 6889
refl 6804
law 6891
subst 6808 6803 6767 6890 6892
+ 6792 1
+ 6783 6878
= 6894 6895
* 112 225
* 17 6897
+ 6898 5
+ 6899 1
+ 6898 8
= 6900 6901
all 6902
spec 23 6758 1397
spec 6903 6777 6904
spec 6896 5 6905
subst 6802 6804 6768 6893 6906
refl 6797
law 6908
subst 6801 6796 6768 6907 6909
+ 6793 1
+ 6781 6894
= 6911 6912
+ 6833 1
+ 6759 8
= 6914 6915
all 6916
spec 23 64 1397
spec 6917 6778 6918
spec 6913 5 6919
subst 6795 6797 6769 6910 6920
= 6773 42
= 6772 1
+ 6760 17
+ 64 6924
* 6925 2384
+ 6785 112
+ 6781 6927
* 6928 2323
= 6929 1
+ 64 6758
+ 6931 6777
+ 6781 6783
+ 6933 1
+ 6781 6807
= 6934 6935
spec 6917 6758 6918
spec 6936 6777 6937
* 64 2384
* 6924 2384
+ 6939 6940
* 6781 2323
* 6927 2323
+ 6942 6943
= 6944 1
+ 6931 6940
+ 6933 6943
= 6947 6934
= 6943 1
+ 6760 6763
+ 6950 6764
+ 6785 6788
+ 6952 1
+ 6785 6821
= 6953 6954
spec 6886 6763 6887
spec 6955 6764 6956
* 6760 2384
* 17 2384
+ 6958 6959
* 6785 2323
* 112 2323
+ 6961 6962
= 6963 1
+ 6950 6959
+ 6952 6962
= 6966 6953
= 6962 1
+ 6135 6759
* 112 51
+ 6970 6784
= 6971 6839
spec 53 17 1397
refl 6969
law 6974
subst 6972 6135 17 6973 6975
* 112 341
+ 6970 634
= 6977 6978
* 127 8
* 127 5
+ 6981 6628
= 6980 6982
all 6983
spec 74 17 1397
spec 6984 51 6985
spec 6979 112 6986
subst 6968 6969 6764 6976 6987
refl 6965
law 6989
subst 6967 6959 6764 6988 6990
+ 1 6962
= 6963 6992
= 6961 1
* 6760 51
* 6760 112
+ 6995 6996
* 6785 51
* 6785 127
+ 6998 6999
= 7000 1
+ 6760 6996
+ 6785 6999
= 7003 6814
= 6999 1
* 6759 112
* 1 7006
* 6784 127
* 5 7008
= 7009 59
* 6784 1
* 112 6628
= 7011 7012
* 6981 1
* 127 59
= 7014 7015
all 7016
spec 86 17 1397
spec 7017 112 7018
spec 7013 112 7019
refl 7007
law 7021
subst 7010 7006 6762 7020 7022
* 6785 1
* 5 7011
= 7024 7025
spec 85 6759 6625
spec 7026 112 7027
subst 7005 7007 6763 7023 7028
refl 7002
law 7030
subst 7004 6996 6763 7029 7031
+ 1 6999
= 7000 7033
spec 53 6760 1397
refl 6997
law 7036
subst 7034 6995 6760 7035 7037
subst 7001 7002 6950 7032 7038
* 6785 341
+ 6998 7024
= 7040 7041
* 6881 8
* 6881 5
* 6881 1
+ 7044 7045
= 7043 7046
all 7047
spec 74 6760 1397
spec 7048 51 7049
spec 7042 112 7050
subst 6994 6997 6950 7039 7051
refl 6960
law 7053
subst 6993 6958 6950 7052 7054
subst 6964 6965 6951 6991 7055
* 6927 1
+ 7024 634
= 7057 7058
* 6882 1
+ 7045 59
= 7060 7061
all 7062
spec 80 6760 1397
spec 7063 17 7064
spec 7059 2384 7065
subst 6949 6960 6951 7056 7066
subst 6949 6951 6777 6957 7067
refl 6946
law 7069
subst 6948 6940 6777 7068 7070
+ 1 6943
= 6944 7072
= 6942 1
* 64 51
* 64 112
+ 7075 7076
* 6781 51
* 6781 127
+ 7078 7079
= 7080 1
+ 64 7076
+ 6781 7079
= 7083 6800
* 6781 1
* 5 70
= 7085 7086
spec 85 5 6625
spec 7087 112 7088
refl 7082
law 7090
subst 7084 7076 6758 7089 7091
+ 1 7079
= 7080 7093
spec 53 64 1397
refl 7077
law 7096
subst 7094 7075 64 7095 7097
subst 7081 7082 6931 7092 7098
* 6781 341
+ 7078 7085
= 7100 7101
* 6759 8
* 6759 5
* 6759 1
+ 7104 7105
= 7103 7106
all 7107
spec 74 64 1397
spec 7108 51 7109
spec 7102 112 7110
subst 7074 7077 6931 7099 7111
refl 6941
law 7113
subst 7073 6939 6931 7112 7114
subst 6945 6946 6932 7071 7115
* 6928 1
+ 7085 7057
= 7117 7118
* 6833 1
+ 7105 59
= 7120 7121
all 7122
spec 80 64 1397
spec 7123 6924 7124
spec 7119 2384 7125
subst 6930 6941 6932 7116 7126
subst 6930 6932 6779 6938 7127
* 6925 246
* 6928 223
= 7130 7117
refl 7129
law 7132
subst 7131 246 2384 2431 7133
* 1 223
= 6772 7135
= 6771 1
+ 64 6760
+ 7138 17
+ 6781 6785
+ 7140 1
+ 6781 6814
= 7141 7142
spec 6917 6760 6918
spec 7143 17 7144
= 6771 4543
= 6770 1
* 1 6824
* 5 25
+ 6781 59
= 7149 7150
spec 73 5 6186
spec 7151 6759 7152
= 6770 59
= 6753 1
= 6753 42
= 6628 6620
spec 66 112 1397
spec 7157 17 7158
refl 776
law 7160
subst 7156 690 6759 7159 7161
subst 7155 6833 6824 6842 7162
refl 779
law 7164
subst 7154 776 6824 7163 7165
subst 7147 7148 7138 7153 7166
refl 780
law 7168
subst 7146 779 7138 7167 7169
subst 7137 7139 6925 7145 7170
refl 781
law 7172
subst 7136 780 6925 7171 7173
subst 6923 7129 6926 7134 7174
subst 6923 6926 6779 7128 7175
refl 782
law 7177
subst 6922 781 6779 7176 7178
subst 6775 6780 6769 6921 7179
subst 6774 782 6769 7180 7178
+ 6763 6824
+ 6760 7182
+ 6758 7183
+ 64 7184
+ 17 7185
+ 17 6784
+ 6788 7187
+ 6785 7188
+ 6783 7189
+ 6781 7190
+ 112 7191
= 7192 1
+ 17 7184
+ 64 7194
+ 112 7190
+ 6781 7196
= 7197 6800
= 7196 1
+ 17 7183
+ 6758 7200
+ 112 7189
+ 6783 7202
= 7203 6807
= 7202 1
+ 17 7182
+ 6760 7206
+ 112 7188
+ 6785 7208
= 7209 6814
= 7208 1
+ 6763 6825
+ 112 7187
+ 6788 7213
= 7214 6821
refl 7212
law 7216
subst 7215 6825 6765 6832 7217
+ 112 6821
+ 6788 113
= 7219 7220
spec 6829 6763 6830
spec 7221 6824 7222
subst 7211 7212 6766 7218 7223
refl 7207
law 7225
subst 7210 7206 6766 7224 7226
+ 112 6814
+ 6785 113
= 7228 7229
spec 6829 6760 6830
spec 7230 7182 7231
subst 7205 7207 6767 7227 7232
refl 7201
law 7234
subst 7204 7200 6767 7233 7235
+ 112 6807
+ 6783 113
= 7237 7238
spec 6829 6758 6830
spec 7239 7183 7240
subst 7199 7201 6768 7236 7241
refl 7195
law 7243
subst 7198 7194 6768 7242 7244
+ 112 6800
+ 6781 113
= 7246 7247
spec 6829 64 6830
spec 7248 7184 7249
subst 7193 7195 6769 7245 7250
= 6755 113
= 6754 1
* 1 112
+ 1 7254
+ 51 7255
* 7256 6824
* 5 127
+ 5 7258
+ 51 7259
* 7260 7187
= 7261 1
+ 6758 6950
+ 64 7263
+ 6824 7264
+ 6783 6952
+ 6781 7266
+ 7187 7267
= 7268 1
+ 6763 6759
+ 6760 7270
+ 6758 7271
+ 64 7272
+ 5 7273
+ 6788 6784
+ 6785 7275
+ 6783 7276
+ 6781 7277
+ 17 7278
= 7279 1
+ 5 7272
+ 64 7281
+ 17 7277
+ 6781 7283
= 7284 6800
= 7283 1
+ 5 7271
+ 6758 7287
+ 17 7276
+ 6783 7289
= 7290 6807
= 7289 1
+ 5 7270
+ 6760 7293
+ 17 7275
+ 6785 7295
= 7296 6814
+ 17 6821
+ 6788 25
= 7298 7299
spec 6381 6763 6382
spec 7300 6759 7301
refl 7294
law 7303
subst 7297 7293 7182 7302 7304
+ 17 6814
+ 6785 25
= 7306 7307
spec 6381 6760 6382
spec 7308 7270 7309
subst 7292 7294 7183 7305 7310
refl 7288
law 7312
subst 7291 7287 7183 7311 7313
+ 17 6807
+ 6783 25
= 7315 7316
spec 6381 6758 6382
spec 7317 7271 7318
subst 7286 7288 7184 7314 7319
refl 7282
law 7321
subst 7285 7281 7184 7320 7322
+ 17 6800
+ 6781 25
= 7324 7325
spec 6381 64 6382
spec 7326 7272 7327
subst 7280 7282 7185 7323 7328
+ 6759 7264
+ 5 7330
+ 6784 7267
+ 17 7332
= 7333 25
= 7332 1
+ 6759 7263
+ 64 7336
+ 6784 7266
+ 6781 7338
= 7339 6800
= 7338 1
+ 6759 6950
+ 6758 7342
+ 6784 6952
+ 6783 7344
= 7345 6807
= 7344 1
+ 6759 6763
+ 6760 7348
+ 6784 6788
+ 6785 7350
= 7351 6814
spec 6840 6763 6841
refl 7349
law 7354
subst 7352 7348 7270 7353 7355
+ 6784 6814
+ 6785 6838
= 7357 7358
+ 5960 8
+ 5960 1
+ 5 7361
= 7360 7362
all 7363
spec 34 6759 1397
spec 7364 6760 7365
spec 7359 6763 7366
subst 7347 7349 7271 7356 7367
refl 7343
law 7369
subst 7346 7342 7271 7368 7370
+ 6784 6807
+ 6783 6838
= 7372 7373
spec 7364 6758 7365
spec 7374 6950 7375
subst 7341 7343 7272 7371 7376
refl 7337
law 7378
subst 7340 7336 7272 7377 7379
+ 6784 6800
+ 6781 6838
= 7381 7382
spec 7364 64 7365
spec 7383 7263 7384
subst 7335 7337 7273 7380 7385
refl 7331
law 7387
subst 7334 7330 7273 7386 7388
+ 7187 1
+ 17 6838
= 7390 7391
spec 6038 6759 6039
spec 7392 7264 7393
subst 7269 7331 7274 7389 7394
subst 7269 7274 7185 7329 7395
* 51 6824
* 7255 6824
+ 7397 7398
* 51 7187
* 7259 7187
+ 7400 7401
= 7402 1
+ 6824 7398
+ 7187 7401
= 7405 7390
= 7401 1
+ 6758 6763
+ 7138 7408
+ 6783 6788
+ 7140 7410
= 7411 1
+ 6760 7408
+ 64 7413
+ 6785 7410
+ 6781 7415
= 7416 6800
+ 6785 6807
+ 6783 6814
= 7418 7419
+ 6881 1
+ 5 7421
= 6884 7422
all 7423
spec 34 6760 1397
spec 7424 6758 7425
spec 7420 6763 7426
refl 7414
law 7428
subst 7417 7413 7263 7427 7429
spec 7143 7408 7144
subst 7412 7414 7264 7430 7431
* 7254 6824
+ 7148 7433
* 5 7187
* 7258 7187
+ 7435 7436
= 7437 1
+ 7138 7433
+ 7140 7436
= 7440 7141
= 7436 1
* 7254 5
* 7254 6759
+ 7443 7444
* 7258 17
* 7258 6784
+ 7446 7447
= 7448 1
+ 6758 7444
+ 6783 7447
= 7451 6807
= 7447 1
* 112 6759
* 1 7454
* 127 6784
* 5 7456
= 7457 59
= 7456 1
* 690 112
* 6752 127
= 7461 6620
refl 7460
law 7463
subst 7462 690 6759 7159 7464
= 1 7461
* 6752 1
* 127 634
= 7467 7468
all 6642
spec 86 112 1397
spec 7470 17 7471
spec 7469 112 7472
subst 7466 7460 7454 7473 7464
subst 7459 7460 7006 7465 7474
subst 7459 7006 6762 7020 7475
refl 7455
law 7477
subst 7458 7454 6762 7476 7478
* 7258 1
* 5 6628
= 7480 7481
spec 85 112 6625
spec 7482 6759 7483
subst 7453 7455 6763 7479 7484
refl 7450
law 7486
subst 7452 7444 6763 7485 7487
+ 1 7447
= 7448 7489
= 7446 1
* 1 148
* 5 146
= 7493 59
spec 7157 5 7158
refl 7492
law 7496
subst 7494 148 6757 7495 7497
spec 7482 5 7483
subst 7491 7492 6758 7498 7499
refl 7445
law 7501
subst 7490 7443 6758 7500 7502
subst 7449 7450 7408 7488 7503
* 7258 25
+ 7446 7480
= 7505 7506
* 17 225
* 7508 8
* 7508 5
* 7508 1
+ 7510 7511
= 7509 7512
all 7513
spec 74 7254 1397
spec 7514 5 7515
spec 7507 6759 7516
subst 7442 7445 7408 7504 7517
refl 7439
law 7519
subst 7441 7433 7408 7518 7520
+ 1 7436
= 7437 7522
refl 7434
law 7524
subst 7523 7148 7138 7153 7525
subst 7438 7439 7409 7521 7526
* 7259 1
+ 59 7480
= 7528 7529
spec 79 7254 6212
spec 7530 6824 7531
subst 7407 7434 7409 7527 7532
subst 7407 7409 7264 7432 7533
refl 7404
law 7535
subst 7406 7398 7264 7534 7536
+ 1 7401
= 7402 7538
= 7400 1
* 51 6759
+ 342 7541
* 51 6784
+ 3040 7543
= 7544 1
+ 5 7541
+ 17 7543
= 7547 25
spec 56 6759 1397
refl 7546
law 7550
subst 7548 7541 6759 7549 7551
+ 1 7543
= 7544 7553
spec 56 5 1397
refl 7542
law 7556
subst 7554 342 5 7555 7557
subst 7545 7546 6824 7552 7558
* 51 25
+ 3040 55
= 7560 7561
* 51 8
+ 342 55
= 7563 7564
all 7565
spec 74 51 1397
spec 7566 5 7567
spec 7562 6759 7568
subst 7540 7542 6824 7559 7569
refl 7399
law 7571
subst 7539 7397 6824 7570 7572
subst 7403 7404 7265 7537 7573
* 7260 1
+ 55 7528
= 7575 7576
spec 6302 7255 6303
spec 7577 6824 7578
subst 7262 7399 7265 7574 7579
subst 7262 7265 7185 7396 7580
* 7256 776
* 7260 6753
= 7583 7575
refl 7582
law 7585
subst 7584 776 6824 7163 7586
* 1 6753
= 6754 7588
= 903 1
+ 7255 51
+ 7259 51
= 7592 1
+ 51 7254
+ 1 7594
+ 5 341
+ 51 8
= 7596 7597
spec 34 1 1397
spec 33 51 7599
spec 7598 7254 7600
+ 7254 51
+ 1 7602
+ 7258 51
+ 5 7604
= 7605 8
+ 7258 1
+ 1 7258
= 7607 7608
spec 15 7254 1397
spec 7609 51 7610
refl 7603
law 7612
subst 7606 7602 7594 7611 7613
+ 7259 1
+ 5 7607
= 7615 7616
spec 22 7254 6081
spec 7617 51 7618
subst 7593 7603 7595 7614 7619
subst 7593 7595 7256 7601 7620
s 7255
= 1 7592
+ 7255 0
s 7624
+ 7259 0
s 7626
= 7627 193
add0 7255
law 7629
refl 7625
law 7631
subst 7628 7624 7255 7630 7632
addS 7255 0
law 7634
subst 7593 7625 7622 7633 7635
refl 7591
law 7637
subst 7623 7591 7622 7636 7638
= 903 193
= 231 1
* 2384 1
* 2323 5
= 7643 1
+ 55 634
+ 342 6981
= 7646 1
+ 1 634
+ 5 6981
= 7649 8
spec 7157 1 7158
refl 7648
law 7652
subst 7650 634 7254 7651 7653
+ 1 6981
= 7646 7655
refl 7645
law 7657
subst 7656 55 1 6687 7658
subst 7647 7648 7255 7654 7659
* 2323 1
+ 55 6628
= 7661 7662
spec 6302 112 6303
spec 7663 1 7664
subst 7644 7645 7255 7660 7665
= 231 64
refl 251
law 7668
subst 7667 246 2384 2431 7669
subst 7641 7642 7255 7666 7670
refl 775
law 7672
subst 7640 251 7255 7671 7673
subst 7590 7622 7591 7639 7674
subst 7590 7591 7256 7621 7675
refl 777
law 7677
subst 7589 775 7256 7676 7678
subst 7253 7582 7257 7587 7679
subst 7253 7257 7185 7581 7680
refl 778
law 7682
subst 7252 777 7185 7681 7683
subst 6756 7186 6769 7251 7684
subst 6756 6769 782 7181 7685
gen 7686
gen 7687
gen 7688
gen 7689
mp 787 6751 7690
intro 7691
imp 756 5479
all 7693
imp 7694 89
all 7695
imp 7696 89
imp 204 7697
all 7698
spec 7698 1 1397
spec 92 1 1397
mp 92 7700 7701
intro 7702
imp 263 5479
all 7704
imp 7705 89
all 7706
imp 7707 89
imp 219 7708
imp 7698 7709
all 7710
= 7 0
imp 7712 89
all 7713
imp 7714 89
imp 7715 765
all 7716
imp 7717 89
all 7718
imp 7719 89
imp 97 7720
ind 7698
* 6 112
s 7723
* 7724 1
* 279 0
s 7726
= 7725 7727
imp 7728 89
all 7729
imp 7730 89
imp 7715 7731
all 7732
spec 7718 0 1397
spec 181 1 1397
imp 97 186
imp 360 7736
= 420 17
imp 7738 89
all 7739
imp 7740 89
imp 108 2529
imp 7741 7742
all 7743
spec 125 193 1397
spec 7744 0 7745
spec 7737 1 7746
mp 7715 7747 1397
spec 97 1 1397
mp 97 7748 7749
mp 180 7735 7750
intro 7751
dne 7752
intro 7753
gen 7754
mp 7733 7734 7755
intro 7756
intro 7757
mp 7721 7722 7758
spec 5412 5 5413
mp 102 7760 5415
mp 219 7761 1397
mp 204 1397 7762
= 7 223
imp 7764 89
all 7765
imp 7766 89
* 4897 17
s 7768
= 5489 7769
imp 7770 89
all 7771
imp 7772 89
imp 7767 7773
all 7774
imp 7775 89
all 7776
imp 7777 89
* 721 5
= 7779 5699
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
= 113 112
imp 7786 89
all 7787
imp 7788 89
* 827 5
= 7790 5711
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 5470 7797
imp 5637 7798
imp 4895 7799
imp 4892 7800
imp 4435 2921
imp 625 7802
all 7803
* 922 5
s 5737
= 7805 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 219 7813
imp 5022 7814
imp 7804 7815
imp 4941 7816
all 7817
= 341 512
imp 7819 89
all 7820
imp 7821 89
= 59 927
imp 7823 89
all 7824
imp 7825 89
imp 705 7826
imp 625 7827
all 7828
* 955 5
* 4137 1
s 7831
= 7830 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 219 7839
imp 716 7840
imp 7829 7841
imp 7822 7842
all 7843
all 7844
spec 737 112 1397
spec 7845 17 7846
spec 7818 17 7847
spec 7801 5 7848
mp 701 7849 1397
mp 712 7850 1397
spec 92 17 1397
mp 7789 7851 7852
mp 977 7853 1397
= 7 226
imp 7855 89
all 7856
imp 7857 89
* 5842 17
s 7859
= 5874 7860
imp 7861 89
all 7862
imp 7863 89
imp 7858 7864
all 7865
imp 7866 89
all 7867
imp 7868 89
= 7 476
imp 7870 89
all 7871
imp 7872 89
* 5166 1
* 5197 17
s 7875
= 7874 7876
imp 7877 89
all 7878
imp 7879 89
imp 7873 7880
all 7881
imp 7882 89
all 7883
imp 7884 89
* 127 7860
+ 7886 17
* 5842 7887
s 7888
= 5874 7889
imp 7890 89
all 7891
imp 7892 89
imp 7858 7893
all 7894
* 17 5699
+ 7896 1
spec 7883 7897 1397
* 955 1
= 7899 5
imp 7900 89
all 7901
imp 7902 89
s 5950
* 5543 7904
* 112 7904
+ 7906 5
* 4897 7907
s 7908
= 1 7889
* 5842 1
s 7911
* 127 7912
+ 7913 1
* 5842 7914
s 7915
* 5844 7912
= 7916 7917
* 5197 1
s 7919
* 5 7920
+ 7921 1
* 5197 7922
s 7923
* 5197 5
s 7925
* 7926 7920
= 7924 7927
all 7928
spec 748 4897 1397
spec 7929 112 7930
spec 7918 5 7931
refl 7909
law 7933
subst 7910 7909 7905 7932 7934
imp 2460 89
* 5844 7860
= 5874 7937
imp 7938 89
all 7939
imp 7940 89
* 5197 225
s 7942
= 7899 7943
imp 7944 89
all 7945
imp 7946 89
* 7943 5
= 7899 7948
imp 7949 89
all 7950
imp 7951 89
imp 7947 7952
= 5794 17
imp 7954 89
all 7955
imp 7956 89
= 5794 69
imp 7958 89
all 7959
imp 7960 89
imp 7957 7961
all 7962
* 193 475
s 7964
spec 645 7965 1397
spec 7963 5543 7966
spec 7953 7904 7967
= 7 225
imp 7969 89
all 7970
imp 7971 89
= 7874 7943
imp 7973 89
all 7974
imp 7975 89
imp 5871 7976
spec 7977 1 1397
spec 210 1 1397
spec 209 127 7979
spec 648 1 1397
spec 647 127 7981
mp 7858 7982 1397
mp 4284 7980 7983
mp 7936 7984 1397
mp 7972 7978 7985
mp 5878 7968 7986
mp 7941 1397 7987
intro 7988
* 5197 112
s 7990
* 7943 7991
= 7874 7992
imp 7993 89
all 7994
imp 7995 89
subst 1086 1 127 1397 2513
* 476 927
s 7998
* 7999 1
= 8000 5
imp 8001 89
all 8002
imp 8003 89
* 7904 5543
= 1 7937
* 5844 1
* 1 5844
= 8007 8008
spec 66 5543 1397
spec 8009 7904 8010
refl 7905
law 8012
subst 8006 7905 8005 8011 8013
* 4107 1
= 8015 7860
imp 8016 89
all 8017
imp 8018 89
= 8000 7991
imp 8020 89
all 8021
imp 8022 89
* 7991 5
= 8000 8024
imp 8025 89
all 8026
imp 8027 89
imp 8023 8028
* 1048 960
s 8030
* 8031 1
= 8032 17
imp 8033 89
all 8034
imp 8035 89
= 8032 69
imp 8037 89
all 8038
imp 8039 89
imp 8036 8040
all 8041
spec 645 4078 1397
spec 8042 7904 8043
spec 8029 5543 8044
* 4078 17
= 8046 7904
spec 8017 17 1397
mp 8047 8048 1397
intro 8049
mp 8019 8045 8050
subst 8004 8005 7905 8014 8051
subst 7996 127 1 7997 8052
mp 7941 1397 8053
intro 8054
mp 7936 7989 8055
intro 8056
dne 8057
subst 7903 7905 7909 7935 8058
intro 8059
gen 8060
mp 7895 7898 8061
intro 8062
mp 7885 1397 8063
intro 8064
gen 8065
mp 7782 1397 8066
intro 8067
dne 8068
mp 7869 1397 8069
intro 8070
gen 8071
mp 7785 7854 8072
intro 8073
dne 8074
mp 7778 1397 8075
intro 8076
gen 8077
mp 7696 7763 8078
intro 8079
dne 8080
intro 8081
intro 8082
gen 8083
mp 7711 7759 8084
mp 7699 7703 8085
intro 8086
intro 8087
gen 8088
gen 8089
mp 774 7692 8090
intro 8091
s 148
* 17 8093
+ 8094 5
* 112 8095
s 8096
= 8097 1
* 17 17
* 5 8099
* 1 8100
* 1 17
+ 8102 6781
+ 8101 8103
+ 51 8104
s 690
* 8106 8093
= 1 8107
= 8107 1
+ 51 6781
+ 51 8102
* 8110 8111
+ 51 6759
+ 51 6757
* 8113 8114
= 8115 1
+ 8101 6781
+ 8111 8117
* 5 6762
+ 8119 6759
+ 8114 8120
= 8121 1
+ 8102 8117
+ 51 8123
+ 6757 8120
+ 51 8125
= 8126 341
+ 8119 1
+ 6757 8128
+ 6757 1
+ 8119 8130
= 8129 8131
+ 6782 8
+ 6782 1
+ 5 8134
= 8133 8135
all 8136
spec 34 8102 1397
spec 8137 8101 8138
spec 8132 6781 8139
refl 8124
law 8141
subst 8127 8123 8104 8140 8142
+ 8114 1
+ 51 8130
= 8144 8145
+ 6298 1
= 8147 7597
all 8148
spec 23 51 1397
spec 8149 8102 8150
spec 8146 8117 8151
subst 8122 8124 8105 8143 8152
* 51 8111
* 6781 8111
+ 8154 8155
* 51 8114
* 6759 8114
+ 8157 8158
= 8159 1
+ 8111 8155
+ 8114 8158
= 8162 8144
= 8158 1
+ 6781 8101
+ 6759 1
+ 1 6759
= 8166 8167
spec 15 6781 1397
spec 8168 8101 8169
* 6781 8102
+ 7078 8171
* 6759 51
* 6759 6757
+ 8173 8174
= 8175 1
+ 6781 8171
+ 6759 8174
= 8178 8166
= 8174 1
* 1 8099
* 5 8181
* 5 6761
* 17 8183
= 8184 1
* 64 8099
spec 7087 8099 7088
* 59 8099
* 69 6761
* 1 6761
= 8189 8190
= 70 8102
spec 66 5 1397
spec 8192 1 8193
refl 8188
law 8195
subst 8191 59 64 8194 8196
= 1 8189
* 148 1
* 112 59
= 8199 8200
all 8201
spec 86 5 1397
spec 8202 1 8203
spec 84 8099 8204
subst 8198 8188 8182 8205 8196
subst 8185 8188 8186 8197 8206
subst 8185 8186 8101 8187 8207
* 17 8102
* 5 8209
* 112 6757
* 17 8211
= 8212 70
= 8211 1
* 8102 17
* 6757 1
* 5 634
= 8216 8217
spec 85 17 6625
spec 8218 17 8219
* 70 17
* 148 112
= 8222 7254
= 634 7254
spec 66 17 1397
spec 8224 1 8225
refl 8221
law 8227
subst 8223 70 8102 8226 8228
= 1 8222
spec 7017 1 7018
spec 8201 17 8231
subst 8230 8221 8209 8232 8228
subst 8214 8221 8215 8229 8233
subst 8214 8215 8181 8220 8234
refl 8210
law 8236
subst 8213 8209 8181 8235 8237
* 17 634
= 7105 8239
spec 8202 17 8203
spec 8240 8102 8241
subst 8180 8210 8182 8238 8242
subst 8180 8182 8101 8208 8243
refl 8177
law 8245
subst 8179 8171 8101 8244 8246
+ 1 8174
= 8175 8248
spec 53 6781 1397
refl 8172
law 8251
subst 8249 7078 6781 8250 8252
subst 8176 8177 8165 8247 8253
* 6759 341
+ 8173 7105
= 8255 8256
* 6784 8
* 6784 5
+ 8259 7011
= 8258 8260
all 8261
spec 74 6781 1397
spec 8262 51 8263
spec 8257 8102 8264
subst 8164 8172 8165 8254 8265
subst 8164 8165 8117 8170 8266
refl 8161
law 8268
subst 8163 8155 8117 8267 8269
+ 1 8158
= 8159 8271
= 8157 1
* 51 51
* 51 8102
+ 8274 8275
* 51 6757
+ 8274 8277
= 8278 1
+ 51 8275
+ 51 8277
= 8281 341
spec 56 8102 1397
refl 8280
law 8284
subst 8282 8275 8102 8283 8285
+ 1 8277
= 8278 8287
spec 56 51 1397
refl 8276
law 8290
subst 8288 8274 51 8289 8291
subst 8279 8280 8111 8286 8292
* 51 341
+ 8274 55
= 8294 8295
spec 7566 51 7567
spec 8296 8102 8297
subst 8273 8276 8111 8293 8298
refl 8156
law 8300
subst 8272 8154 8111 8299 8301
subst 8160 8161 8118 8270 8302
* 8113 1
+ 55 7105
= 8304 8305
spec 6302 6781 6303
spec 8306 8111 8307
subst 8116 8156 8118 8303 8308
subst 8116 8118 8105 8153 8309
* 8110 739
* 8113 8093
= 8312 8304
= 8093 1
+ 8102 51
+ 1 6757
= 8130 8316
spec 15 8102 1397
spec 8317 51 8318
s 8102
+ 6757 51
= 1 8321
= 8321 1
+ 8102 0
s 8324
+ 6757 0
s 8326
= 8327 193
add0 8102
law 8329
refl 8325
law 8331
subst 8328 8324 8102 8330 8332
addS 8102 0
law 8334
subst 8323 8325 8320 8333 8335
refl 8315
law 8337
subst 8322 8315 8320 8336 8338
= 8093 193
refl 739
law 8341
subst 8340 70 8102 8226 8342
subst 8314 8320 8315 8339 8343
subst 8314 8315 8111 8319 8344
refl 8311
law 8346
subst 8313 739 8111 8345 8347
* 1 8093
= 8107 8349
= 8106 1
+ 6781 51
spec 8168 51 8169
s 6781
+ 6759 51
= 1 8355
= 8355 1
+ 6781 0
s 8358
+ 6759 0
s 8360
= 8361 193
add0 6781
law 8363
refl 8359
law 8365
subst 8362 8358 6781 8364 8366
addS 6781 0
law 8368
subst 8357 8359 8354 8367 8369
refl 8352
law 8371
subst 8356 8352 8354 8370 8372
= 8106 193
spec 8224 5 8225
refl 744
law 8376
subst 8374 69 6781 8375 8377
subst 8351 8354 8352 8373 8378
subst 8351 8352 8110 8353 8379
refl 745
law 8381
subst 8350 744 8110 8380 8382
subst 8109 8311 8112 8348 8383
subst 8109 8112 8105 8310 8384
subst 8108 745 8105 8385 8382
+ 8104 51
+ 6757 6759
+ 8119 8388
+ 8389 51
= 8390 1
+ 51 8103
+ 8101 8392
+ 8119 341
+ 51 8128
= 8394 8395
* 17 6787
+ 8397 8
+ 8397 1
+ 5 8399
= 8398 8400
all 8401
spec 34 8101 1397
spec 8402 51 8403
spec 8396 8103 8404
+ 8103 51
+ 8101 8406
+ 8388 51
+ 8119 8408
= 8409 8128
= 8408 1
+ 8102 8110
+ 6757 341
= 8413 8145
spec 8137 51 8138
spec 8414 6781 8415
+ 8102 8352
+ 6757 8355
= 8418 8130
refl 8417
law 8420
subst 8419 8352 8110 8353 8421
+ 8388 1
+ 6757 8166
= 8423 8424
+ 6782 5
+ 8426 1
= 8427 8133
all 8428
spec 23 8102 1397
spec 8429 6781 8430
spec 8425 51 8431
subst 8411 8417 8412 8422 8432
subst 8411 8412 8392 8416 8433
refl 8407
law 8435
subst 8410 8406 8392 8434 8436
+ 8389 1
+ 8119 8423
= 8438 8439
+ 8397 5
+ 8441 1
= 8442 8398
all 8443
spec 23 8101 1397
spec 8444 8103 8445
spec 8440 51 8446
subst 8391 8407 8393 8437 8447
subst 8391 8393 8105 8405 8448
s 8104
= 1 8390
+ 8104 0
s 8452
+ 8389 0
s 8454
= 8455 193
add0 8104
law 8457
refl 8453
law 8459
subst 8456 8452 8104 8458 8460
addS 8104 0
law 8462
subst 8391 8453 8450 8461 8463
refl 8387
law 8465
subst 8451 8387 8450 8464 8466
= 8097 193
= 8096 1
* 1 6781
+ 8470 5
+ 1 8471
* 17 8472
* 5 6759
+ 8474 17
+ 5 8475
* 112 8476
= 8477 1
* 17 8471
+ 70 8479
* 112 8475
+ 148 8481
= 8482 1
+ 8102 8479
+ 6757 8481
= 8485 8130
= 8481 1
* 17 8470
+ 8488 69
* 112 8474
+ 8490 690
= 8491 1
+ 8101 69
+ 8119 690
= 8494 8128
refl 8493
law 8496
subst 8495 69 6781 8375 8497
+ 1 690
= 8491 8499
= 8490 1
* 17 6781
* 1 8502
* 5 7454
= 8504 59
= 7454 1
* 6781 17
spec 8240 17 8241
* 69 17
= 7460 7254
refl 8509
law 8511
subst 8510 69 6781 8375 8512
= 1 7460
* 690 1
* 112 70
= 8515 8516
spec 7017 5 7018
spec 8517 17 8518
subst 8514 8509 8502 8519 8512
subst 8506 8509 8507 8513 8520
subst 8506 8507 8100 8508 8521
refl 8503
law 8523
subst 8505 8502 8100 8522 8524
* 8102 6781
spec 8218 6781 8219
* 70 6781
* 148 6759
= 8529 6760
refl 8528
law 8531
subst 8530 70 8102 8226 8532
= 1 8529
spec 8201 6781 8231
subst 8534 8528 8488 8535 8532
subst 8501 8528 8526 8533 8536
subst 8501 8526 8503 8527 8537
subst 8501 8503 8101 8525 8538
refl 8489
law 8540
subst 8500 8488 8101 8539 8541
subst 8492 8493 8117 8498 8542
+ 8474 1
* 112 8544
+ 8490 634
= 8545 8546
spec 6984 8470 6985
spec 8547 5 8548
subst 8487 8489 8117 8543 8549
refl 8484
law 8551
subst 8486 8479 8117 8550 8552
+ 1 8481
= 8482 8554
refl 8480
law 8556
subst 8555 70 8102 8226 8557
subst 8483 8484 8123 8553 8558
spec 6984 1 6985
spec 6148 8471 8560
subst 8478 8480 8123 8559 8561
subst 8478 8123 8104 8140 8562
= 8096 634
= 8095 1
+ 8471 1
+ 8475 5
= 8567 1
+ 8470 13
+ 8474 8
+ 5 8544
= 8570 8571
* 17 6784
+ 8573 8
+ 8573 1
+ 5 8575
= 8574 8576
all 8577
spec 34 8470 1397
spec 8578 1 8579
spec 8572 5 8580
+ 8470 8
+ 8474 18
= 8583 8544
refl 8582
law 8585
subst 8584 8 13 6339 8586
+ 8475 1
+ 8474 25
= 8588 8589
+ 8573 5
+ 8591 1
= 8592 8574
all 8593
spec 23 8470 1397
spec 8594 5 8595
spec 8590 1 8596
subst 8568 8582 8569 8587 8597
subst 8568 8569 8472 8581 8598
= 8095 13
= 8094 1
* 5 8111
* 17 8114
= 8603 1
+ 5 8470
spec 5448 8470 5449
* 5 8102
+ 6132 8607
* 17 6757
+ 6135 8609
= 8610 1
+ 5 8607
+ 17 8609
= 8613 25
= 8609 1
* 64 17
spec 7087 17 7088
* 59 17
* 69 112
= 8619 7254
refl 8618
law 8621
subst 8620 59 64 8194 8622
= 1 8619
spec 84 17 8204
subst 8624 8618 8607 8625 8622
subst 8615 8618 8616 8623 8626
subst 8615 8616 8470 8617 8627
refl 8612
law 8629
subst 8614 8607 8470 8628 8630
+ 1 8609
= 8610 8632
refl 8608
law 8634
subst 8633 6132 5 6158 8635
subst 8611 8612 8605 8631 8636
spec 6165 8102 6166
subst 8604 8608 8605 8637 8638
subst 8604 8605 8471 8606 8639
= 8094 70
refl 740
law 8642
subst 8641 739 8111 8345 8643
subst 8601 8602 8471 8640 8644
refl 741
law 8646
subst 8600 740 8471 8645 8647
subst 8565 8566 8472 8599 8648
refl 742
law 8650
subst 8564 741 8472 8649 8651
subst 8469 8473 8104 8563 8652
refl 743
law 8654
subst 8468 742 8104 8653 8655
subst 8098 8450 8387 8467 8656
subst 8098 8387 8105 8449 8657
subst 8098 8105 745 8386 8658
gen 8659
gen 8660
gen 8661
mp 749 8092 8662
intro 8663
* 3156 5
* 4078 1
s 8666
= 8665 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
= 58 225
imp 8675 89
all 8676
spec 4894 193 1397
spec 450 1 1397
mp 450 8678 8679
= 113 127
imp 8681 89
all 8682
imp 8683 89
imp 873 186
imp 4733 8685
spec 7744 17 7745
spec 8686 112 8687
+ 193 5
= 8689 17
spec 754 5 1397
+ 6 17
= 8692 1
+ 51 13
+ 168 5
= 1 8695
= 8695 1
+ 51 17
+ 8698 5
= 8699 1
+ 51 18
= 8701 341
refl 7597
law 8703
subst 8702 8 13 6339 8704
+ 8698 1
+ 51 25
= 8706 8707
spec 8149 5 8150
spec 8708 1 8709
subst 8700 7597 8694 8705 8710
= 8695 13
+ 5 51
spec 5448 51 5449
+ 17 51
= 1 8715
= 8715 1
+ 5 0
s 8718
s 1994
= 8720 193
add0 5
law 8722
refl 8719
law 8724
subst 8721 8718 5 8723 8725
addS 5 0
law 8727
subst 8717 8719 6 8726 8728
refl 8713
law 8730
subst 8716 8713 6 8729 8731
subst 2539 8713 6298 8714 8732
refl 7
law 8734
subst 8712 6 6298 8733 8735
subst 8697 8147 8694 8711 8736
subst 8696 7 8694 8737 8735
+ 341 5
spec 8149 1 8150
spec 8148 5 8740
= 8692 42
+ 1 51
spec 15 1 1397
spec 14 51 8744
= 1 8713
= 8713 1
+ 1 0
s 8748
= 8719 193
add0 1
law 8751
refl 8749
law 8753
subst 8750 8748 1 8752 8754
addS 1 0
law 8756
subst 8747 8749 193 8755 8757
refl 8743
law 8759
subst 8746 8743 193 8758 8760
subst 2538 8743 341 8745 8761
refl 8689
law 8763
subst 8742 193 341 8762 8764
subst 8693 8739 8694 8741 8765
subst 8693 8694 7 8738 8766
subst 8693 7 17 1397 8767
mp 8690 8691 8768
intro 8769
mp 756 8688 8770
mp 8684 8771 1397
mp 5470 8680 8772
* 5044 5
s 8015
= 8774 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
* 3156 1
* 3155 3155
* 3155 8784
s 8785
= 8783 8786
imp 8787 89
all 8788
= 341 3155
imp 8790 89
all 8791
imp 8792 89
spec 688 717 1397
= 341 231
imp 8795 89
all 8796
imp 8797 89
imp 625 8798
imp 5645 8799
spec 632 168 1397
spec 8800 225 8801
mp 5641 8802 5676
mp 4941 8803 1397
mp 8793 8794 8804
* 226 927
s 8806
* 8807 5
s 8000
= 8808 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
* 223 17
* 223 5043
* 8817 8818
+ 8819 5
* 5044 8820
= 8821 8775
imp 8822 89
all 8823
imp 8824 89
* 246 3155
* 1728 8826
+ 8827 1
spec 8814 8828 1397
* 3156 8828
* 4078 8827
s 8831
= 8830 8832
spec 8823 8827 1397
= 8821 1
* 3156 8827
+ 8836 8783
* 5044 8819
+ 8838 8774
= 8839 1
+ 8836 8786
* 5043 5043
* 5043 8842
s 8843
+ 8838 8844
= 8845 1
* 826 8827
s 8847
+ 8836 8848
* 3991 8819
s 8850
+ 8838 8851
= 8852 1
+ 3156 826
* 8854 8827
s 8855
+ 5044 3991
* 8857 8819
s 8858
* 1 8819
s 8860
= 8859 8861
= 1 4107
= 4107 1
+ 246 168
* 8865 475
s 8866
+ 223 246
* 8868 512
s 8869
= 8870 1
+ 3155 826
s 8872
= 1 8857
+ 5044 1
+ 5043 1
s 8876
= 8875 8877
spec 11 3155 1397
spec 8878 826 8879
refl 8854
law 8881
subst 8874 8854 8873 8880 8882
= 8870 193
* 8868 1
+ 234 251
= 8885 8886
+ 226 5
* 8888 1
* 226 1
+ 8890 59
= 8889 8891
all 8892
spec 80 246 1397
spec 8893 168 8894
spec 8887 475 8895
refl 8867
law 8897
subst 8884 8866 8872 8896 8898
subst 8871 8873 8854 8883 8899
* 1 512
s 8901
= 4107 8902
+ 246 17
s 8904
= 1 8868
addS 246 17
law 8907
refl 8865
law 8909
subst 8906 8865 8905 8908 8910
= 226 193
+ 223 112
= 1 8913
refl 8904
law 8915
subst 8914 8904 127 1397 8916
refl 223
law 8918
subst 8912 127 8904 8917 8919
subst 6310 8905 8865 8911 8920
refl 4078
law 8922
subst 8903 223 8865 8921 8923
subst 8864 8867 8854 8900 8924
subst 8863 4078 8854 8925 8923
refl 8856
law 8927
subst 8862 8854 4078 8926 8928
+ 8836 8847
s 8930
+ 8838 8850
s 8932
= 8933 193
= 1 8858
* 8857 1
* 5044 1
* 3991 1
+ 8937 8938
= 8936 8939
+ 8807 5
* 8941 1
* 8807 1
+ 8943 59
= 8942 8944
all 8945
spec 80 3156 1397
spec 8946 826 8947
spec 8940 8827 8948
refl 8855
law 8950
subst 8935 8855 8930 8949 8951
refl 8931
law 8953
subst 8934 8930 8855 8952 8954
addS 8836 8847
law 8956
subst 8853 8931 8856 8955 8957
subst 8853 8856 8832 8929 8958
+ 8838 193
= 8845 8960
= 1 8850
= 8850 1
* 168 1728
* 475 8826
* 8964 8965
* 512 8818
* 1 8967
= 8968 8843
* 246 8817
= 1 8970
= 8970 1
* 168 5
* 246 8973
* 246 17
* 223 8975
= 8976 234
refl 8974
law 8978
subst 8977 8973 475 1397 8979
+ 8474 6757
+ 6781 8981
+ 5 8982
= 1 8976
= 8976 1
+ 5 6781
* 2384 8986
* 2323 6764
= 8988 1
+ 8986 8981
+ 6764 1
+ 17 8166
= 8991 8992
spec 6038 6781 6039
spec 8993 8981 8994
* 51 8986
* 112 8986
+ 8996 8997
* 51 6764
* 127 6764
+ 8999 9000
= 9001 1
+ 8986 8997
+ 6764 9000
= 9004 8991
= 9000 1
+ 6757 8474
+ 1 6782
= 8134 9008
spec 15 6757 1397
spec 9009 8474 9010
* 112 6781
+ 148 9012
* 127 6759
+ 146 9014
= 9015 1
+ 6757 9012
+ 6782 9014
= 9018 8134
= 9014 1
* 5 690
* 17 6752
= 9022 70
refl 9021
law 9024
subst 9023 690 6759 7159 9025
* 6757 17
* 6782 1
* 17 6628
= 9028 9029
spec 8202 112 8203
spec 9030 17 9031
* 148 17
* 146 112
= 9034 7254
refl 9033
law 9036
subst 9035 148 6757 7495 9037
= 1 9034
* 146 1
* 127 70
= 9040 9041
spec 7470 5 7471
spec 9042 17 9043
subst 9039 9033 9012 9044 9037
subst 9020 9033 9027 9038 9045
subst 9020 9027 9021 9032 9046
subst 9020 9021 8474 9026 9047
refl 9017
law 9049
subst 9019 9012 8474 9048 9050
+ 1 9014
= 9015 9052
refl 9013
law 9054
subst 9053 148 6757 7495 9055
subst 9016 9017 9007 9051 9056
* 127 25
+ 146 6628
= 9058 9059
* 225 8
+ 6630 6295
= 9061 9062
all 9063
spec 74 112 1397
spec 9064 5 9065
spec 9060 6781 9066
subst 9006 9013 9007 9057 9067
subst 9006 9007 8981 9011 9068
refl 9003
law 9070
subst 9005 8997 8981 9069 9071
+ 1 9000
= 9001 9073
= 8999 1
* 51 6781
+ 342 9076
+ 3040 7541
= 9078 1
+ 5 9076
+ 17 7541
= 9081 25
spec 56 6781 1397
refl 9080
law 9084
subst 9082 9076 6781 9083 9085
+ 1 7541
= 9078 9087
refl 9077
law 9089
subst 9088 342 5 7555 9090
subst 9079 9080 8986 9086 9091
spec 7562 6781 7568
subst 9075 9077 8986 9092 9093
refl 8998
law 9095
subst 9074 8996 8986 9094 9096
subst 9002 9003 8990 9072 9097
spec 7663 8986 7664
subst 8989 8998 8990 9098 9099
subst 8989 8990 8983 8995 9100
* 2384 8973
* 2323 8975
= 9103 7661
= 8975 1
* 8698 5
* 2384 17
= 9107 1
+ 342 69
+ 3040 690
= 9110 1
+ 5 69
+ 17 690
= 9113 25
refl 9112
law 9115
subst 9114 69 6781 8375 9116
= 9110 8499
refl 9109
law 9119
subst 9118 342 5 7555 9120
subst 9111 9112 8986 9117 9121
= 7642 7645
spec 6302 17 6303
spec 9123 5 9124
subst 9108 9109 8986 9122 9125
= 8975 8102
= 246 1
spec 4544 51 4545
= 1 2408
= 2408 1
= 2416 193
refl 8720
law 9133
subst 9132 1994 17 1996 9134
addS 17 0
law 9136
subst 9131 8720 168 9135 9137
refl 8715
law 9139
subst 9130 8715 168 9138 9140
subst 9128 8715 8698 9129 9141
refl 8973
law 9143
subst 9127 168 8698 9142 9144
subst 9105 9106 8986 9126 9145
refl 9102
law 9147
subst 9104 8973 8986 9146 9148
* 1 8975
= 8976 9150
subst 9151 246 2384 2431 8979
subst 8985 9102 8987 9149 9152
subst 8985 8987 8983 9101 9153
subst 8984 8974 8983 9154 8979
+ 5 6757
* 8698 9156
+ 17 6782
* 2384 9158
= 9159 1
+ 6781 8474
+ 9156 9161
+ 6759 8573
+ 9158 9163
= 9164 1
+ 6757 9161
+ 5 9166
+ 6782 9163
+ 17 9168
= 9169 25
= 9168 1
+ 6781 9007
+ 6782 8573
+ 6759 9173
= 9174 8166
refl 9172
law 9176
subst 9175 9007 8981 9011 9177
+ 6782 8166
+ 6759 8134
= 9179 9180
+ 6897 8
+ 6897 1
+ 5 9183
= 9182 9184
all 9185
spec 34 6757 1397
spec 9186 6781 9187
spec 9181 8474 9188
subst 9171 9172 8982 9178 9189
refl 9167
law 9191
subst 9170 9166 8982 9190 9192
+ 9158 1
+ 17 8134
= 9194 9195
spec 6038 6757 6039
spec 9196 9161 9197
subst 9165 9167 8983 9193 9198
* 51 9156
* 17 9156
+ 9200 9201
* 51 9158
* 112 9158
+ 9203 9204
= 9205 1
+ 9156 9201
+ 9158 9204
= 9208 9194
= 9204 1
+ 69 8609
* 112 6782
+ 690 9212
= 9213 1
+ 6781 8609
+ 6759 9212
= 9216 8166
= 9212 1
* 6781 112
spec 8240 112 8241
* 690 127
= 9221 6620
refl 8619
law 9223
subst 9222 69 6781 8375 9224
= 1 9221
spec 8517 112 8518
subst 9226 8619 8609 9227 9224
subst 9218 8619 9219 9225 9228
subst 9218 9219 8474 9220 9229
refl 9215
law 9231
subst 9217 8609 8474 9230 9232
+ 1 9212
= 9213 9234
refl 9211
law 9236
subst 9235 69 6781 8375 9237
subst 9214 9215 9161 9233 9238
* 112 25
+ 690 634
= 9240 9241
spec 6984 5 6985
spec 9242 6757 9243
subst 9210 9211 9161 9239 9244
refl 9207
law 9246
subst 9209 9201 9161 9245 9247
+ 1 9204
= 9205 9249
= 9203 1
+ 342 8277
* 51 6782
+ 3040 9253
= 9254 1
+ 5 8277
+ 17 9253
= 9257 25
spec 56 6757 1397
refl 9256
law 9260
subst 9258 8277 6757 9259 9261
+ 1 9253
= 9254 9263
refl 9252
law 9265
subst 9264 342 5 7555 9266
subst 9255 9256 9156 9262 9267
spec 7562 6757 7568
subst 9251 9252 9156 9268 9269
refl 9202
law 9271
subst 9250 9200 9156 9270 9272
subst 9206 9207 9162 9248 9273
spec 9123 9156 9124
subst 9160 9202 9162 9274 9275
subst 9160 9162 8983 9199 9276
* 8698 1728
* 2384 8817
= 9279 7642
= 8817 1
* 2384 5
* 2323 17
= 9283 1
+ 342 148
+ 3040 146
= 9286 1
+ 5 148
+ 17 146
= 9289 25
refl 9288
law 9291
subst 9290 148 6757 7495 9292
+ 1 146
= 9286 9294
refl 9285
law 9296
subst 9295 342 5 7555 9297
subst 9287 9288 9156 9293 9298
spec 7663 5 7664
subst 9284 9285 9156 9299 9300
= 8817 8102
refl 1728
law 9303
subst 9302 246 2384 2431 9304
subst 9281 9282 9156 9301 9305
refl 9278
law 9307
subst 9280 1728 9156 9306 9308
* 1 8817
= 8970 9310
refl 8964
law 9312
subst 9311 168 8698 9142 9313
subst 8972 9278 9157 9309 9314
subst 8972 9157 8983 9277 9315
subst 8972 8983 8974 9155 9316
subst 8972 8974 3155 8980 9317
subst 8971 8964 3155 9318 9313
* 5043 1
= 9320 8843
= 1 8967
= 8967 1
* 475 246
* 9324 3155
* 512 223
* 9326 5043
* 1 5043
= 9327 9328
* 512 1
= 9330 8901
spec 66 475 1397
spec 9331 246 9332
refl 9325
law 9334
subst 9329 9324 3155 9333 9335
= 1 9327
* 9326 1
* 512 234
= 9338 9339
* 927 5
* 9341 1
* 927 59
= 9342 9343
all 9344
spec 86 475 1397
spec 9345 246 9346
spec 9340 3155 9347
subst 9337 9325 8965 9348 9335
subst 9323 9325 8784 9336 9349
refl 8965
law 9351
subst 9322 8965 8784 9350 9352
refl 8785
law 9354
subst 9321 8784 8965 9353 9355
subst 8969 3155 8964 9319 9356
* 8817 1
* 3991 9358
* 8970 9330
= 9359 9360
* 4037 59
* 927 1
* 231 9363
= 9362 9364
all 9365
* 226 17
* 9367 59
* 520 70
= 9368 9369
all 9370
all 9371
spec 696 168 1397
spec 9372 475 9373
spec 9366 1728 9374
spec 9361 8826 9375
subst 8963 8966 8785 9357 9376
refl 8847
law 9378
subst 8962 8847 8785 9377 9379
refl 8841
law 9381
subst 8961 8785 8847 9380 9382
subst 8846 8849 8832 8959 9383
+ 8838 1
= 8839 9385
refl 8837
law 9387
subst 9386 8783 8786 1397 9388
subst 8840 8841 8832 9384 9389
+ 8819 1
* 5044 9391
+ 8838 8937
= 9392 9393
* 8807 8
+ 8808 8943
= 9395 9396
all 9397
spec 74 3156 1397
spec 9398 8827 9399
spec 9394 1 9400
subst 8835 8837 8832 9390 9401
mp 8833 8834 9402
intro 9403
mp 8825 8829 9404
intro 9405
mp 8816 1397 9406
intro 9407
gen 9408
mp 8789 8805 9409
intro 9410
dne 9411
mp 8782 1397 9412
intro 9413
gen 9414
mp 8677 8773 9415
intro 9416
dne 9417
mp 8674 1397 9418
intro 9419
gen 9420
mp 218 1397 9421
intro 9422
dne 9423
intro 9424
intro 9425
intro 9426
intro 9427
gen 9428
gen 9429
gen 9430
gen 9431
mp 738 8664 9432
intro 9433
* 6752 69
= 9435 1
* 112 83
* 112 69
* 127 9438
= 9439 1
* 112 7086
* 146 148
= 1 9442
spec 9042 70 9043
refl 692
law 9445
subst 9443 692 9441 9444 9446
= 9439 6628
= 9438 1
* 17 148
= 1 9450
= 9450 1
= 9450 70
refl 7086
law 9454
subst 9453 70 8102 8226 9455
subst 9452 8607 8470 8628 9456
subst 9451 7086 8470 9457 9455
* 17 64
= 9012 1
* 1 69
= 9021 59
refl 9461
law 9463
subst 9462 69 6781 8375 9464
* 8102 5
spec 8218 5 8219
* 70 5
= 9033 8102
refl 9468
law 9470
subst 9469 70 8102 8226 9471
= 1 9033
spec 8201 5 8231
subst 9473 9468 9459 9474 9471
subst 9460 9468 9466 9472 9475
subst 9460 9466 9461 9467 9476
subst 9460 9461 8470 9465 9477
= 9438 634
refl 83
law 9480
subst 9479 59 64 8194 9481
subst 9449 9459 8470 9478 9482
subst 9449 8470 7086 9458 9483
refl 9437
law 9485
subst 9448 83 7086 9484 9486
subst 9440 9441 692 9447 9487
spec 7469 59 7472
subst 9436 9437 692 9488 9489
gen 9490
gen 9491
gen 9492
gen 9493
mp 697 9434 9494
intro 9495
spec 679 1 1397
mp 625 9497 1397
* 168 1
* 17 8099
s 9500
= 9499 9501
imp 9502 89
all 9503
imp 9504 89
s 59
* 6 9506
= 9507 683
spec 9503 9506 1397
s 64
* 193 9510
* 1 1
* 1 9512
s 9513
= 9511 9514
subst 373 5 193 1397 3484
* 6 5
s 9517
* 380 9518
= 9519 1
+ 9512 9513
+ 9512 9521
+ 9512 9522
+ 1 9523
+ 1 9524
+ 1 9525
+ 51 9526
+ 51 9527
* 193 193
* 193 9529
s 9530
* 6 6
* 6 9532
s 9533
= 1 9534
= 9534 1
+ 9527 51
+ 681 682
+ 681 9538
+ 681 9539
+ 5 9540
+ 5 9541
+ 5 9542
+ 51 9543
+ 9544 51
= 9545 1
+ 9526 51
+ 51 9547
+ 9543 51
+ 51 9549
= 9550 341
= 9549 1
+ 51 9525
+ 1 9553
spec 7598 9525 7600
+ 9525 51
+ 1 9556
+ 9542 51
+ 5 9558
= 9559 8
= 9558 1
+ 51 9524
+ 1 9562
spec 7598 9524 7600
+ 9524 51
+ 1 9565
+ 9541 51
+ 5 9567
= 9568 8
= 9567 1
+ 51 9523
+ 1 9571
spec 7598 9523 7600
+ 9523 51
+ 1 9574
+ 9540 51
+ 5 9576
= 9577 8
= 9576 1
+ 51 9522
+ 9512 9580
+ 681 341
+ 681 1
+ 51 9583
= 9582 9584
+ 8099 8
+ 8099 1
+ 5 9587
= 9586 9588
all 9589
spec 34 9512 1397
spec 9590 51 9591
spec 9585 9522 9592
+ 9522 51
+ 9512 9594
+ 9539 51
+ 681 9596
= 9597 9583
= 9596 1
+ 51 9521
+ 9512 9600
spec 9585 9521 9592
+ 9521 51
+ 9512 9603
+ 9538 51
+ 681 9605
= 9606 9583
= 9605 1
+ 51 9513
+ 9512 9609
spec 9585 9513 9592
+ 9513 51
+ 9512 9612
+ 682 51
+ 681 9614
= 9615 9583
+ 682 1
+ 1 682
= 9617 9618
spec 15 9513 1397
spec 9619 51 9620
refl 9613
law 9622
subst 9616 9612 9609 9621 9623
+ 9538 1
+ 681 9617
= 9625 9626
+ 8099 5
+ 9628 1
= 9629 9586
all 9630
spec 23 9512 1397
spec 9631 9513 9632
spec 9627 51 9633
subst 9608 9613 9610 9624 9634
subst 9608 9610 9600 9611 9635
refl 9604
law 9637
subst 9607 9603 9600 9636 9638
+ 9539 1
+ 681 9625
= 9640 9641
spec 9631 9521 9632
spec 9642 51 9643
subst 9599 9604 9601 9639 9644
subst 9599 9601 9580 9602 9645
refl 9595
law 9647
subst 9598 9594 9580 9646 9648
+ 9540 1
+ 681 9640
= 9650 9651
spec 9631 9522 9632
spec 9652 51 9653
subst 9579 9595 9581 9649 9654
subst 9579 9581 9571 9593 9655
refl 9575
law 9657
subst 9578 9574 9571 9656 9658
+ 9541 1
+ 5 9650
= 9660 9661
spec 22 9523 6081
spec 9662 51 9663
subst 9570 9575 9572 9659 9664
subst 9570 9572 9562 9573 9665
refl 9566
law 9667
subst 9569 9565 9562 9666 9668
+ 9542 1
+ 5 9660
= 9670 9671
spec 22 9524 6081
spec 9672 51 9673
subst 9561 9566 9563 9669 9674
subst 9561 9563 9553 9564 9675
refl 9557
law 9677
subst 9560 9556 9553 9676 9678
+ 9543 1
+ 5 9670
= 9680 9681
spec 22 9525 6081
spec 9682 51 9683
subst 9552 9557 9554 9679 9684
subst 9552 9554 9527 9555 9685
refl 9548
law 9687
subst 9551 9547 9527 9686 9688
+ 9544 1
+ 51 9680
= 9690 9691
spec 8149 9526 8150
spec 9692 51 9693
subst 9546 9548 9528 9689 9694
s 9527
= 1 9545
+ 9527 0
s 9698
+ 9544 0
s 9700
= 9701 193
add0 9527
law 9703
refl 9699
law 9705
subst 9702 9698 9527 9704 9706
addS 9527 0
law 9708
subst 9546 9699 9696 9707 9709
refl 9537
law 9711
subst 9697 9537 9696 9710 9712
= 9534 193
= 9533 1
+ 1 9512
+ 1 9716
+ 51 9717
* 341 9718
+ 5 681
+ 5 9720
+ 51 9721
* 6298 9722
= 9723 1
+ 1 9522
+ 9718 9725
+ 5 9539
+ 9722 9727
= 9728 1
+ 9717 9725
+ 51 9730
+ 9721 9727
+ 51 9732
= 9733 341
= 9732 1
+ 9716 9725
+ 1 9736
+ 9720 9727
+ 5 9738
= 9739 8
= 9738 1
+ 9512 9725
+ 1 9742
+ 681 9727
+ 5 9744
= 9745 8
+ 681 8
+ 5 9583
= 9747 9748
spec 9590 1 9591
spec 9749 9522 9750
refl 9743
law 9752
subst 9746 9742 9524 9751 9753
+ 9720 1
= 9755 9748
spec 22 9512 6081
spec 9756 9725 9757
subst 9741 9743 9525 9754 9758
refl 9737
law 9760
subst 9740 9736 9525 9759 9761
+ 9721 1
+ 5 9755
= 9763 9764
spec 22 9716 6081
spec 9765 9725 9766
subst 9735 9737 9526 9762 9767
refl 9731
law 9769
subst 9734 9730 9526 9768 9770
+ 9722 1
+ 51 9763
= 9772 9773
spec 8149 9717 8150
spec 9774 9725 9775
subst 9729 9731 9527 9771 9776
* 51 9718
* 1 9718
+ 9778 9779
* 51 9722
* 5 9722
+ 9781 9782
= 9783 1
+ 9718 9779
+ 9722 9782
= 9786 9772
= 9782 1
* 1 9717
+ 52 9789
* 5 9721
+ 6132 9791
= 9792 1
+ 1 9789
+ 5 9791
= 9795 8
= 9791 1
* 1 9716
+ 9512 9798
* 5 9720
+ 681 9800
= 9801 9583
* 5 8
+ 681 59
= 9803 9804
spec 73 1 6186
spec 9805 9512 9806
refl 9799
law 9808
subst 9802 9798 9521 9807 9809
spec 9805 9716 9806
subst 9797 9799 9522 9810 9811
refl 9794
law 9813
subst 9796 9789 9522 9812 9814
+ 1 9791
= 9792 9816
refl 9790
law 9818
subst 9817 52 1 6194 9819
subst 9793 9794 9725 9815 9820
spec 6201 9717 6202
subst 9788 9790 9725 9821 9822
refl 9785
law 9824
subst 9787 9779 9725 9823 9825
+ 1 9782
= 9783 9827
= 9781 1
* 51 9717
+ 8274 9830
* 51 9721
+ 8274 9832
= 9833 1
+ 51 9830
+ 51 9832
= 9836 341
= 9832 1
* 51 9716
+ 55 9839
* 51 9720
+ 342 9841
= 9842 1
+ 1 9839
+ 5 9841
= 9845 8
= 9841 1
* 51 9512
+ 55 9848
* 51 681
+ 342 9850
= 9851 1
+ 1 9848
+ 5 9850
= 9854 8
spec 56 9512 1397
refl 9853
law 9857
subst 9855 9848 9512 9856 9858
+ 1 9850
= 9851 9860
refl 9849
law 9862
subst 9861 55 1 6687 9863
subst 9852 9853 9716 9859 9864
spec 7566 1 7567
spec 7565 9512 9866
subst 9847 9849 9716 9865 9867
refl 9844
law 9869
subst 9846 9839 9716 9868 9870
+ 1 9841
= 9842 9872
refl 9840
law 9874
subst 9873 55 1 6687 9875
subst 9843 9844 9717 9871 9876
spec 7565 9716 9866
subst 9838 9840 9717 9877 9878
refl 9835
law 9880
subst 9837 9830 9717 9879 9881
+ 1 9832
= 9833 9883
refl 9831
law 9885
subst 9884 8274 51 8289 9886
subst 9834 9835 9718 9882 9887
spec 8296 9717 8297
subst 9829 9831 9718 9888 9889
refl 9780
law 9891
subst 9828 9778 9718 9890 9892
subst 9784 9785 9726 9826 9893
spec 6302 1 6303
spec 6301 9718 9895
subst 9724 9780 9726 9894 9896
subst 9724 9726 9527 9777 9897
* 341 9529
* 6298 9532
= 9900 6299
= 9532 1
* 341 341
* 6298 6298
= 9904 1
+ 341 9716
spec 8148 9716 8740
* 1 341
+ 8294 9908
* 51 6298
* 5 6298
+ 9910 9911
= 9912 1
+ 341 9908
+ 6298 9911
= 9915 8147
= 9911 1
+ 52 9512
+ 6132 681
+ 1 681
= 9919 9920
refl 9918
law 9922
subst 9921 52 1 6194 9923
spec 6201 1 6202
subst 9917 9918 9716 9924 9925
refl 9914
law 9927
subst 9916 9908 9716 9926 9928
+ 1 9911
= 9912 9930
= 9910 1
+ 8274 342
= 9933 1
+ 51 55
+ 51 342
= 9936 341
refl 9935
law 9938
subst 9937 55 1 6687 9939
+ 1 342
= 9933 9941
refl 8295
law 9943
subst 9942 8274 51 8289 9944
subst 9934 9935 341 9940 9945
spec 8296 1 8297
subst 9932 8295 341 9946 9947
refl 9909
law 9949
subst 9931 8294 341 9948 9950
subst 9913 9914 9906 9929 9951
spec 6301 341 9895
subst 9905 9909 9906 9952 9953
subst 9905 9906 9718 9907 9954
* 341 193
* 6298 6
= 9957 6299
refl 9956
law 9959
subst 9958 193 341 8762 9960
* 1 6
= 9532 9962
refl 9529
law 9964
subst 9963 193 341 8762 9965
subst 9902 9956 9903 9961 9966
subst 9902 9903 9718 9955 9967
refl 9899
law 9969
subst 9901 9529 9718 9968 9970
* 1 9532
= 9533 9972
refl 9530
law 9974
subst 9973 193 341 8762 9975
subst 9715 9899 9719 9971 9976
subst 9715 9719 9527 9898 9977
refl 9531
law 9979
subst 9714 9530 9527 9978 9980
subst 9536 9696 9537 9713 9981
subst 9536 9537 9528 9695 9982
subst 9535 9531 9528 9983 9980
+ 51 341
+ 51 9716
* 9985 9986
+ 51 6298
+ 51 9720
* 9988 9989
= 9990 1
+ 1 9725
+ 51 9992
+ 9986 9993
+ 5 9727
+ 51 9995
+ 9989 9996
= 9997 1
+ 9716 9993
+ 51 9999
+ 9720 9996
+ 51 10001
= 10002 341
= 10001 1
+ 9512 9993
+ 1 10005
+ 681 9996
+ 5 10007
= 10008 8
= 10007 1
+ 9512 9992
+ 51 10011
+ 681 9995
+ 51 10013
= 10014 341
= 10013 1
spec 9749 9725 9750
subst 10016 9743 9525 9754 10017
refl 10012
law 10019
subst 10015 10011 9525 10018 10020
spec 9585 9992 9592
subst 10010 10012 9553 10021 10022
refl 10006
law 10024
subst 10009 10005 9553 10023 10025
spec 9756 9993 9757
subst 10004 10006 9554 10026 10027
subst 10004 9554 9527 9555 10028
refl 10000
law 10030
subst 10003 9999 9527 10029 10031
+ 9989 1
+ 51 9755
= 10033 10034
spec 8149 9716 8150
spec 10035 9993 10036
subst 9998 10000 9528 10032 10037
* 51 9986
* 341 9986
+ 10039 10040
* 51 9989
* 6298 9989
+ 10042 10043
= 10044 1
+ 9986 10040
+ 9989 10043
= 10047 10033
= 10043 1
+ 1 9521
+ 9986 10050
+ 5 9538
+ 9989 10052
= 10053 1
+ 9716 10050
+ 51 10055
+ 9720 10052
+ 51 10057
= 10058 341
= 10057 1
+ 9512 10050
+ 1 10061
+ 681 10052
+ 5 10063
= 10064 8
spec 9749 9521 9750
refl 10062
law 10067
subst 10065 10061 9725 10066 10068
spec 9756 10050 9757
subst 10060 10062 9992 10069 10070
refl 10056
law 10072
subst 10059 10055 9992 10071 10073
spec 10035 10050 10036
subst 10054 10056 9993 10074 10075
* 1 9986
+ 10039 10077
* 5 9989
+ 10042 10079
= 10080 1
+ 9986 10077
+ 9989 10079
= 10083 10033
= 10079 1
+ 52 9798
+ 6132 9800
= 10087 1
+ 1 9798
+ 5 9800
= 10090 8
refl 10089
law 10092
subst 10091 9798 9521 9807 10093
+ 1 9800
= 10087 10095
refl 10086
law 10097
subst 10096 52 1 6194 10098
subst 10088 10089 10050 10094 10099
spec 6201 9716 6202
subst 10085 10086 10050 10100 10101
refl 10082
law 10103
subst 10084 10077 10050 10102 10104
+ 1 10079
= 10080 10106
= 10042 1
+ 8274 9839
+ 8274 9841
= 10110 1
+ 51 9839
+ 51 9841
= 10113 341
refl 10112
law 10115
subst 10114 9839 9716 9868 10116
= 10110 9872
refl 10109
law 10119
subst 10118 8274 51 8289 10120
subst 10111 10112 9986 10117 10121
spec 8296 9716 8297
subst 10108 10109 9986 10122 10123
refl 10078
law 10125
subst 10107 10039 9986 10124 10126
subst 10081 10082 10051 10105 10127
spec 6301 9986 9895
subst 10049 10078 10051 10128 10129
subst 10049 10051 9993 10076 10130
refl 10046
law 10132
subst 10048 10040 9993 10131 10133
+ 1 10043
= 10044 10135
refl 10041
law 10137
subst 10136 10039 9986 10124 10138
subst 10045 10046 9994 10134 10139
* 9988 1
+ 55 6299
= 10141 10142
spec 6302 341 6303
spec 10143 9986 10144
subst 9991 10041 9994 10140 10145
subst 9991 9994 9528 10038 10146
* 193 1
s 10148
* 9985 10149
* 9988 9518
= 10151 10141
= 9518 1
+ 9716 51
+ 9720 51
= 10155 1
+ 51 9512
+ 1 10157
spec 7598 9512 7600
+ 9512 51
+ 1 10160
+ 681 51
+ 5 10162
= 10163 8
= 9583 9920
spec 15 9512 1397
spec 10165 51 10166
refl 10161
law 10168
subst 10164 10160 10157 10167 10169
spec 9756 51 9757
subst 10156 10161 10158 10170 10171
subst 10156 10158 9986 10159 10172
s 9716
= 1 10155
+ 9716 0
s 10176
+ 9720 0
s 10178
= 10179 193
add0 9716
law 10181
refl 10177
law 10183
subst 10180 10176 9716 10182 10184
addS 9716 0
law 10186
subst 10156 10177 10174 10185 10187
refl 10154
law 10189
subst 10175 10154 10174 10188 10190
= 9518 193
= 9517 1
* 341 1
* 6298 5
= 10195 1
+ 55 9512
+ 342 681
= 10198 9920
refl 10197
law 10200
subst 10199 55 1 6687 10201
spec 6301 1 9895
subst 10196 10197 9716 10202 10203
= 9517 64
refl 10148
law 10206
subst 10205 193 341 8762 10207
subst 10193 10194 9716 10204 10208
refl 10149
law 10210
subst 10192 10148 9716 10209 10211
subst 10153 10174 10154 10191 10212
subst 10153 10154 9986 10173 10213
refl 10150
law 10215
subst 10152 10149 9986 10214 10216
* 1 9518
= 9519 10218
s 193
= 380 1
+ 341 51
+ 6298 51
= 10223 1
+ 51 8743
+ 51 8713
= 10226 341
refl 10225
law 10228
subst 10227 8743 341 8745 10229
spec 8148 51 8740
subst 10224 10225 9985 10230 10231
s 341
= 1 10223
+ 341 0
s 10235
+ 6298 0
s 10237
= 10238 193
add0 341
law 10240
refl 10236
law 10242
subst 10239 10235 341 10241 10243
addS 341 0
law 10245
subst 10224 10236 10233 10244 10246
refl 10222
law 10248
subst 10234 10222 10233 10247 10249
= 380 193
refl 10220
law 10252
subst 10251 193 341 8762 10253
subst 10221 10233 10222 10250 10254
subst 10221 10222 9985 10232 10255
* 10220 10149
refl 10257
law 10258
subst 10219 10220 9985 10256 10259
subst 9520 10150 9987 10217 10260
subst 9520 9987 9528 10147 10261
subst 9520 9528 9531 9984 10262
subst 9515 193 5 9516 10263
mp 9508 9509 10264
intro 10265
mp 9505 1397 10266
intro 10267
gen 10268
mp 196 9498 10269
intro 10270
dne 10271
intro 10272
gen 10273
mp 689 9496 10274
intro 10275
spec 198 1 1397
= 0 1
imp 10278 89
imp 625 10279
spec 189 0 1397
spec 10280 1 10281
mp 625 10282 1397
subst 1086 1 0 1397 2513
mp 10278 10283 10284
intro 10285
mp 192 10277 10286
intro 10287
gen 10288
mp 680 10276 10289
intro 10290
= 8 246
imp 10292 89
all 10293
imp 10294 89
imp 10295 664
imp 625 10296
all 10297
imp 10298 668
imp 10299 89
imp 10300 89
imp 625 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 676 10306
all 10307
= 8 0
imp 10309 89
all 10310
imp 10311 89
imp 10312 664
imp 625 10313
all 10314
imp 10315 200
imp 10316 89
imp 10317 89
imp 625 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
ind 676
= 59 168
imp 10325 89
all 10326
imp 10327 89
imp 10312 10328
imp 625 10329
all 10330
imp 102 89
imp 10331 10332
imp 10333 89
imp 10334 89
imp 450 10335
imp 10336 89
spec 10321 193 1397
mp 450 1397 8679
= 341 0
imp 10340 89
all 10341
imp 10342 89
spec 181 0 1397
imp 108 625
imp 621 10345
all 10346
spec 125 51 1397
spec 10347 1 10348
spec 10346 0 10349
mp 625 10350 1397
mp 10312 10351 1397
mp 10343 10344 10352
intro 10353
dne 10354
intro 10355
intro 10356
gen 10357
mp 10331 1397 10358
mp 102 10359 5415
intro 10360
mp 10334 10339 10361
intro 10362
mp 10337 10338 10363
intro 10364
mp 10323 10324 10365
= 8 223
imp 10367 89
all 10368
imp 10369 89
imp 10370 664
imp 625 10371
all 10372
imp 873 89
imp 10373 10374
imp 10375 89
imp 10376 89
imp 625 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
* 5 168
= 341 10383
imp 10384 89
all 10385
imp 10386 89
* 17 246
= 59 10388
imp 10389 89
all 10390
imp 10391 89
imp 10295 10392
imp 625 10393
all 10394
= 113 10383
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10395 10400
imp 10401 89
imp 10402 89
imp 10387 10403
imp 10404 89
spec 10380 9962 1397
= 341 168
imp 10407 89
all 10408
imp 10409 89
spec 632 1 1397
spec 631 6 10411
mp 625 10412 1397
spec 450 5 1397
mp 10410 10413 10414
mp 10387 1397 10415
imp 2467 89
= 70 112
imp 10418 89
all 10419
imp 10420 89
= 70 148
imp 10422 89
all 10423
imp 10424 89
imp 10421 10425
spec 645 1 1397
spec 644 5 10427
spec 10426 168 10428
imp 705 370
imp 625 10430
spec 10431 1 1397
mp 625 10432 1397
spec 647 17 7981
spec 209 168 7979
mp 10295 10435 1397
mp 10417 10436 1397
mp 263 10434 10437
mp 660 10433 10438
mp 664 10429 10439
mp 10392 1397 10440
intro 10441
= 64 10383
spec 10390 5 1397
= 8102 10388
subst 1086 1 168 1397 2513
* 1 246
= 251 10447
spec 66 168 1397
spec 10448 5 10449
subst 10445 168 1 10446 10450
mp 10443 10444 10451
intro 10452
mp 10392 1397 10453
intro 10454
mp 10417 10442 10455
intro 10456
dne 10457
intro 10458
intro 10459
gen 10460
mp 10395 1397 10461
= 8 10383
imp 10463 89
all 10464
imp 10465 89
spec 2051 9962 2060
mp 121 10467 1397
spec 655 1 1397
spec 654 6 10469
mp 10410 10470 10414
mp 10466 10468 10471
mp 10399 10462 10472
intro 10473
mp 10402 10416 10474
intro 10475
mp 10405 10406 10476
intro 10477
intro 10478
mp 121 1397 1397
intro 10480
intro 10481
mp 669 1397 10482
intro 10483
dne 10484
mp 121 10479 10485
intro 10486
mp 667 1397 1397
intro 10488
intro 10489
mp 669 1397 10490
intro 10491
dne 10492
mp 667 10487 10493
intro 10494
mp 670 1397 1397
intro 10496
intro 10497
mp 672 1397 10498
intro 10499
dne 10500
mp 670 10495 10501
intro 10502
mp 672 1397 4711
intro 10504
dne 10505
mp 625 10503 10506
intro 10507
mp 673 10508 1397
mp 10382 1397 10509
intro 10510
gen 10511
mp 675 1397 10512
intro 10513
dne 10514
intro 10515
gen 10516
mp 10308 10366 10517
gen 10518
mp 678 10291 10519
intro 10520
+ 6135 1
= 10522 69
imp 10523 89
all 10524
imp 10525 89
= 25 6135
imp 10527 89
all 10528
imp 10529 89
= 113 6970
imp 10531 89
all 10532
imp 10533 89
+ 6970 1
= 10535 5
imp 10536 89
all 10537
imp 10538 89
imp 10539 121
imp 10534 10540
spec 2532 6132 2533
spec 10541 59 10542
= 5 6132
spec 1862 6132 1863
= 1 6135
refl 6132
law 10547
subst 10546 6132 5 6158 10548
mp 10544 10545 10549
mp 10530 10543 10550
= 10535 148
imp 10552 89
all 10553
imp 10554 89
imp 625 10555
imp 7789 10556
= 147 6981
imp 10558 89
all 10559
imp 10560 89
imp 108 10561
imp 5637 10562
all 10563
= 1400 112
imp 10565 89
all 10566
imp 10567 89
* 225 17
+ 10569 1
= 10570 148
imp 10571 89
all 10572
imp 10573 89
imp 108 10574
imp 10568 10575
all 10576
all 10577
spec 157 5 1397
spec 10578 5 10579
spec 10564 51 10580
spec 10557 1 10581
mp 4746 10582 4748
mp 625 10583 1397
mp 10526 10551 10584
intro 10585
gen 10586
gen 10587
mp 656 10521 10588
intro 10589
+ 8715 1
= 10591 8713
imp 10592 89
all 10593
imp 10594 89
= 6849 18
imp 10596 89
all 10597
imp 10598 89
imp 10599 2049
all 10600
spec 166 5 1397
spec 10601 1 10602
spec 164 51 10603
= 169 8713
imp 10605 89
all 10606
imp 10607 89
= 10591 168
imp 10609 89
all 10610
imp 10611 89
+ 2408 1
= 10613 246
imp 10614 89
all 10615
imp 10616 89
= 10613 5
imp 10618 89
all 10619
imp 10620 89
imp 2529 10621
imp 10617 10622
+ 2335 1
= 10624 17
imp 10625 89
all 10626
imp 10627 89
= 10624 5
imp 10629 89
all 10630
imp 10631 89
imp 108 10632
imp 10628 10633
all 10634
spec 125 8713 1397
spec 10635 6 10636
spec 10623 8743 10637
= 8713 6
imp 8717 10621
spec 110 8713 1397
spec 10640 6 10641
refl 6
law 10643
subst 2467 6 6298 8733 10644
subst 8717 6298 6 10645 8714
mp 10639 10642 10646
mp 10612 10638 10647
= 7 8713
imp 10649 89
all 10650
imp 10651 89
= 420 168
imp 10653 89
all 10654
imp 10655 89
imp 186 2529
imp 10656 10657
spec 4809 193 4810
spec 10658 8743 10659
mp 173 10660 1397
= 193 8743
imp 2538 186
spec 110 193 1397
spec 10663 8743 10664
subst 8746 8743 341 8745 8760
subst 2538 341 8743 10666 8762
mp 10662 10665 10667
mp 10652 10661 10668
mp 10608 10648 10669
mp 10595 10604 10670
intro 10671
gen 10672
gen 10673
mp 649 10590 10674
intro 10675
= 6628 690
imp 10677 89
all 10678
imp 10679 89
* 112 64
= 10681 69
spec 10678 64 1397
* 127 6781
= 10684 1
* 634 5
* 6981 17
= 10687 8102
refl 10686
law 10689
subst 10688 634 17 1397 10690
= 1 10687
spec 7470 1 7471
spec 7016 5 10693
subst 10692 10686 10681 10694 10690
subst 10685 10686 69 10691 10695
mp 10682 10683 10696
intro 10697
mp 10680 1397 10698
intro 10699
gen 10700
mp 637 1397 10701
intro 10702
dne 10703
intro 10704
gen 10705
gen 10706
gen 10707
mp 646 10676 10708
intro 10709
+ 8274 1
= 10711 69
imp 10712 89
all 10713
imp 10714 89
= 341 8274
imp 10716 89
all 10717
imp 10718 89
= 10711 5
imp 10720 89
all 10721
imp 10722 89
imp 10723 625
imp 10719 10724
spec 10347 8274 10348
spec 10725 59 10726
= 51 8274
= 51 1
imp 10729 625
spec 110 51 1397
spec 10730 8274 10731
= 1 8274
refl 8274
law 10734
subst 10733 8274 51 8289 10735
mp 10728 10732 10736
mp 10719 10727 10737
= 10711 148
imp 10739 89
all 10740
imp 10741 89
imp 625 10742
imp 811 10743
= 5656 6981
imp 10745 89
all 10746
imp 10747 89
imp 108 10748
imp 701 10749
all 10750
spec 5671 5 5672
spec 10751 51 10752
spec 10744 1 10753
mp 621 10754 1397
mp 625 10755 1397
mp 10715 10738 10756
intro 10757
intro 10758
gen 10759
gen 10760
mp 633 10710 10761
intro 10762
= 0 349
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 347 10768
imp 10769 89
= 0 390
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 388 10775
imp 10776 89
imp 379 10777
= 0 404
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 403 10783
imp 10784 89
imp 399 10785
imp 10786 89
imp 10778 10787
imp 10788 89
imp 4782 10789
imp 360 10790
all 10791
all 10792
imp 10770 89
imp 10793 10794
imp 10795 89
imp 10796 89
imp 10770 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
spec 615 0 1397
* 51 0
s 10804
= 341 10805
imp 10806 89
all 10807
imp 10808 89
* 1 10805
+ 10810 0
= 0 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10809 10816
imp 10817 89
* 168 0
s 10819
= 7 10820
imp 10821 89
all 10822
imp 10823 89
* 1 10820
+ 10825 5
= 0 10826
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 10824 10831
imp 10832 89
* 382 0
s 10834
= 381 10835
imp 10836 89
all 10837
imp 10838 89
* 1 10835
+ 10840 6
= 0 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10839 10846
imp 10847 89
imp 379 10848
= 7 10835
imp 10850 89
all 10851
imp 10852 89
+ 10840 5
= 0 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 10853 10859
imp 10860 89
imp 399 10861
imp 10862 89
imp 10849 10863
imp 10864 89
imp 10833 10865
imp 360 10866
all 10867
all 10868
imp 10818 89
imp 10869 10870
imp 10871 89
imp 10872 89
imp 10818 10873
imp 10874 89
spec 10800 0 1397
+ 51 0
= 10877 10805
spec 10807 0 1397
= 10877 1
= 1 10805
= 10805 193
mul0 51
law 10883
refl 10805
law 10885
subst 10882 10804 0 10884 10886
subst 10881 10805 51 10887 10886
add0 51
law 10889
subst 10880 51 10805 10888 10890
mp 10878 10879 10891
intro 10892
mp 10809 1397 10893
* 0 10805
+ 10895 0
= 0 10896
spec 10813 0 1397
= 1 10896
= 10896 1
+ 0 0
add0 0
law 10902
= 10896 8748
= 10895 1
* 0 51
spec 49 51 1397
= 10895 48
refl 10895
law 10909
subst 10908 10805 51 10887 10910
subst 10905 10906 0 10907 10911
refl 10896
law 10913
subst 10904 10895 0 10912 10914
subst 10900 10901 0 10903 10915
subst 10899 10896 0 10916 10914
mp 10897 10898 10917
intro 10918
mp 10815 10894 10919
intro 10920
mp 10818 1397 10921
mp 10869 1397 4822
mp 10818 10923 10921
intro 10924
mp 10872 10922 10925
intro 10926
mp 10875 10876 10927
intro 10928
mp 10802 10803 10929
intro 10930
mp 617 10763 10931
intro 10932
imp 1083 104
imp 2679 10934
all 10935
all 10936
imp 604 10937
all 10938
= 224 343
imp 10940 89
all 10941
imp 10942 89
+ 348 127
= 17 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10943 10949
imp 10950 89
imp 10951 89
imp 419 10952
imp 10953 89
imp 10954 89
imp 356 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 444 104
imp 10963 10964
all 10965
all 10966
ind 604
spec 445 1 1397
mp 444 10969 1397
subst 1086 1 0 10970 2513
spec 445 5 1397
mp 10963 10972 1397
subst 1861 0 1 10971 10973
intro 10974
intro 10975
gen 10976
gen 10977
mp 10967 10968 10978
= 17 193
imp 2466 10980
imp 2469 1861
imp 10982 89
imp 10981 10983
imp 10984 89
imp 10985 89
imp 1912 10986
imp 10987 89
imp 10988 89
all 10989
imp 2490 194
imp 2492 104
imp 10992 89
imp 10991 10993
imp 10994 89
imp 10995 89
imp 1962 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 1281 11001
spec 575 17 1397
spec 11002 5 11003
mp 2679 11004 1397
imp 2490 10980
imp 2492 1861
imp 11007 89
imp 11006 11008
imp 11009 89
imp 11010 89
imp 1962 11011
imp 11012 89
imp 11013 89
all 11014
= 420 1506
imp 11016 89
all 11017
imp 11018 89
+ 1511 112
= 17 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 11019 11025
imp 11026 89
imp 11027 89
imp 1503 11028
imp 11029 89
imp 11030 89
imp 356 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 2928 194
imp 2930 104
imp 11041 89
imp 11040 11042
imp 11043 89
imp 11044 89
imp 11039 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 1344 11050
spec 575 112 1397
spec 11051 5 11052
mp 1220 11053 1397
= 112 17
mp 11007 1397 1397
intro 11056
intro 11057
mp 11009 1397 11058
intro 11059
dne 11060
mp 2492 11061 1397
subst 555 17 1 11062 5956
= 1229 1506
imp 11064 89
all 11065
imp 11066 89
+ 1511 225
= 17 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11067 11073
imp 11074 89
imp 11075 89
imp 1503 11076
imp 11077 89
imp 11078 89
imp 356 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11039 1861
imp 11087 11088
= 420 1579
imp 11090 89
all 11091
imp 11092 89
+ 1584 112
= 17 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 11093 11099
imp 11100 89
imp 11101 89
imp 1577 11102
imp 11103 89
imp 11104 89
imp 356 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 104
imp 1604 11114
all 11115
spec 11116 5 1397
spec 11089 1 11117
mp 1938 11118 1397
mp 1962 11119 1397
subst 1861 1 17 11063 11120
= 112 6
imp 2490 11122
= 112 5
imp 2492 11124
imp 11125 89
imp 11123 11126
mp 11125 1397 1397
intro 11128
intro 11129
mp 11127 1397 11130
intro 11131
dne 11132
mp 2492 11133 1397
subst 5250 5 17 11121 11134
mp 11055 1397 11135
intro 11136
mp 11006 1397 1397
intro 11138
intro 11139
mp 11009 1397 11140
intro 11141
dne 11142
mp 2490 11143 1397
subst 555 17 193 11144 5956
= 168 193
subst 11146 5 1 11120 10644
subst 2539 193 17 11145 11147
mp 11123 1397 1397
intro 11149
intro 11150
mp 11127 1397 11151
intro 11152
dne 11153
mp 2490 11154 1397
subst 5250 6 17 11148 11155
mp 11055 1397 11156
intro 11157
mp 2492 11137 11158
intro 11159
dne 11160
intro 11161
mp 11010 1397 1397
intro 11163
intro 11164
mp 11012 1397 11165
intro 11166
dne 11167
mp 11010 11162 11168
intro 11169
mp 1962 1397 1397
intro 11171
intro 11172
mp 11012 1397 11173
intro 11174
dne 11175
mp 1962 11170 11176
intro 11177
mp 11013 11178 1397
mp 11055 1397 11179
intro 11180
gen 11181
mp 11015 11054 11182
intro 11183
dne 11184
intro 11185
mp 10985 1397 1397
intro 11187
intro 11188
mp 10987 1397 11189
intro 11190
dne 11191
mp 10985 11186 11192
intro 11193
mp 1912 1397 1397
intro 11195
intro 11196
mp 10987 1397 11197
intro 11198
dne 11199
mp 1912 11194 11200
intro 11201
mp 10988 11202 1397
mp 37 1397 11203
intro 11204
gen 11205
mp 10990 11005 11206
intro 11207
dne 11208
intro 11209
intro 11210
gen 11211
gen 11212
intro 11213
gen 11214
mp 10939 10979 11215
mp 605 10933 11216
intro 11217
imp 10990 89
= 112 193
imp 2490 11220
= 112 1
imp 2492 11222
imp 11223 89
imp 11221 11224
imp 11225 89
imp 11226 89
imp 1962 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
s 9367
= 7 11233
imp 11234 89
all 11235
imp 11236 89
* 1 11233
+ 11238 5
= 112 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11237 11244
imp 11245 89
imp 11246 89
all 11247
imp 2960 89
all 11249
imp 11250 89
all 11251
spec 473 5 1397
spec 11252 1 11253
spec 471 112 11254
= 127 193
imp 2928 11256
imp 2930 5250
imp 11258 89
imp 11257 11259
imp 11260 89
imp 11261 89
imp 11039 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
spec 11265 1 1397
= 127 349
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 347 11273
imp 11274 89
= 475 285
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 283 11280
imp 11281 89
= 475 390
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 388 11287
imp 11288 89
imp 379 11289
= 475 404
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 403 11295
imp 11296 89
imp 399 11297
imp 11298 89
imp 11290 11299
imp 11300 89
imp 11282 11301
imp 1104 11302
all 11303
all 11304
= 169 1109
imp 11306 89
all 11307
imp 11308 89
+ 1114 17
= 127 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11309 11315
imp 11316 89
imp 11317 89
imp 11305 11318
imp 11319 89
imp 11320 89
imp 11275 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
spec 1960 17 1397
= 341 3041
imp 11328 89
all 11329
imp 11330 89
+ 3046 0
= 112 11332
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 11331 11337
imp 11338 89
* 382 127
s 11340
= 381 11341
imp 11342 89
all 11343
imp 11344 89
* 1 11341
+ 11346 6
= 225 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11345 11352
imp 11353 89
imp 379 11354
= 7 11341
imp 11356 89
all 11357
imp 11358 89
+ 11346 5
= 225 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11359 11365
imp 11366 89
imp 399 11367
imp 11368 89
imp 11355 11369
imp 11370 89
imp 984 11371
imp 516 11372
all 11373
all 11374
imp 11375 11247
imp 11376 89
imp 11377 89
imp 11339 11378
imp 11379 89
spec 11324 5 1397
mp 11339 1397 1397
= 420 1185
imp 11383 89
all 11384
imp 11385 89
* 1014 225
s 11387
= 381 11388
imp 11389 89
all 11390
imp 11391 89
* 1 11388
+ 11393 6
= 475 11394
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 11392 11399
imp 11400 89
imp 561 11401
= 7 11388
imp 11403 89
all 11404
imp 11405 89
+ 11393 5
= 475 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11406 11412
imp 11413 89
imp 563 11414
imp 11415 89
imp 11402 11416
imp 11417 89
imp 4076 11418
imp 11386 11419
* 382 475
s 11421
= 381 11422
imp 11423 89
all 11424
imp 11425 89
* 1 11422
+ 11427 6
= 512 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11426 11433
imp 11434 89
imp 379 11435
= 7 11422
imp 11437 89
all 11438
imp 11439 89
+ 11427 5
= 512 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
imp 399 11448
imp 11449 89
imp 11436 11450
imp 11451 89
imp 840 11452
imp 1225 11453
all 11454
spec 11455 5 1397
spec 11420 1 11456
= 4302 1048
imp 11458 89
all 11459
imp 11460 89
imp 4322 2529
imp 4590 11462
spec 4809 475 4810
spec 11463 476 11464
mp 516 11465 1397
spec 102 475 1397
mp 11461 11466 11467
mp 1052 11457 11468
mp 984 11469 1397
intro 11470
intro 11471
gen 11472
gen 11473
mp 11375 1397 11474
mp 11246 11475 1397
intro 11476
mp 11377 11382 11477
intro 11478
mp 11380 11381 11479
intro 11480
mp 11326 11327 11481
intro 11482
mp 1962 1397 11483
* 1056 17
s 11485
= 381 11486
imp 11487 89
all 11488
imp 11489 89
* 1 11486
+ 11491 6
= 112 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11490 11497
imp 11498 89
= 224 11486
imp 11500 89
all 11501
imp 11502 89
+ 11491 127
= 112 11504
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 11503 11509
imp 11510 89
* 1193 112
s 11512
= 1229 11513
imp 11514 89
all 11515
imp 11516 89
* 1 11513
+ 11518 225
= 127 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11517 11524
imp 11525 89
= 7 11513
imp 11527 89
all 11528
imp 11529 89
+ 11518 5
= 127 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 11530 11536
imp 11537 89
imp 11538 5250
imp 11526 11539
* 1230 127
s 11541
= 169 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 17
= 225 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
= 7 11542
imp 11556 89
all 11557
imp 11558 89
+ 11547 5
= 225 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 104
imp 11555 11568
all 11569
imp 4076 104
imp 4064 11571
all 11572
all 11573
= 512 314
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 312 11579
imp 11580 89
= 512 326
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 325 11586
imp 11587 89
imp 11588 104
imp 11581 11589
all 11590
all 11591
all 11592
spec 339 17 1397
spec 11593 5 11594
spec 11574 223 11595
spec 11570 112 11596
spec 11540 193 11597
mp 11511 11598 1397
imp 2490 11499
= 7 11486
imp 11601 89
all 11602
imp 11603 89
+ 11491 5
= 112 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 11604 11610
imp 11611 89
imp 2492 11612
imp 11613 89
imp 11600 11614
= 1229 226
imp 11616 89
all 11617
imp 11618 89
= 1504 476
imp 11620 89
all 11621
imp 11622 89
* 476 112
s 11624
= 7 11625
imp 11626 89
all 11627
imp 11628 89
* 1 11625
+ 11630 5
= 127 11631
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
imp 11629 11636
imp 11637 89
= 381 11513
imp 11639 89
all 11640
imp 11641 89
+ 11518 6
= 127 11643
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 11642 11648
imp 11649 89
imp 2928 11650
imp 2930 11538
imp 11652 89
imp 11651 11653
imp 11654 89
imp 11638 11655
imp 11623 11656
imp 1052 11372
all 11658
spec 11659 127 1397
spec 11657 1 11660
spec 92 223 1397
mp 11619 11661 11662
mp 11246 11663 1397
mp 11600 1397 1397
intro 11665
intro 11666
mp 11615 11664 11667
intro 11668
dne 11669
mp 2490 11670 1397
mp 11499 11599 11671
intro 11672
mp 11221 1397 11673
spec 11540 1 11597
mp 11511 11675 1397
mp 11613 1397 1397
intro 11677
intro 11678
mp 11615 11664 11679
intro 11680
dne 11681
mp 2492 11682 1397
mp 11612 11676 11683
intro 11684
mp 11223 11674 11685
intro 11686
mp 11226 11484 11687
intro 11688
mp 11229 11268 11689
intro 11690
mp 11267 1397 11691
intro 11692
gen 11693
mp 11248 11255 11694
intro 11695
dne 11696
intro 11697
mp 499 1397 1397
intro 11699
intro 11700
mp 501 1397 11701
intro 11702
dne 11703
mp 499 11698 11704
intro 11705
mp 483 1397 1397
intro 11707
intro 11708
mp 501 1397 11709
intro 11710
dne 11711
mp 483 11706 11712
intro 11713
mp 502 1397 1397
intro 11715
intro 11716
mp 504 1397 11717
intro 11718
dne 11719
mp 502 11714 11720
intro 11721
mp 504 1397 3812
intro 11723
dne 11724
mp 356 11722 11725
intro 11726
mp 505 11727 1397
mp 11232 1397 11728
intro 11729
gen 11730
mp 507 1397 11731
intro 11732
dne 11733
mp 11219 1397 11734
intro 11735
gen 11736
mp 510 1397 11737
intro 11738
dne 11739
intro 11740
gen 11741
gen 11742
mp 576 11218 11743
intro 11744
imp 301 89
all 11746
+ 788 5
= 11748 17
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 325 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
* 193 5
spec 462 11759 1397
spec 11758 17 11760
imp 333 89
all 11762
imp 11763 89
spec 11762 1 1397
= 11748 225
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 325 11770
imp 11771 89
imp 11772 333
* 718 1
+ 11774 5
= 11775 475
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 2803 11780
imp 11781 89
imp 11782 2812
all 11783
= 294 512
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 283 11789
imp 11790 89
= 512 285
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 283 11796
imp 11797 89
imp 11791 11798
all 11799
all 11800
spec 467 112 1397
spec 11801 17 11802
spec 11784 5 11803
spec 11773 1 11804
mp 301 11805 1397
mp 292 11765 11806
intro 11807
mp 11764 1397 11808
intro 11809
gen 11810
mp 11747 11761 11811
intro 11812
dne 11813
gen 11814
gen 11815
gen 11816
mp 474 11745 11817
intro 11818
mp 283 1397 1397
intro 11820
intro 11821
mp 300 1397 11822
intro 11823
dne 11824
mp 283 1397 11825
mp 298 1397 1397
intro 11827
intro 11828
mp 300 1397 11829
intro 11830
dne 11831
spec 316 1 1397
= 225 1
+ 5529 17
= 11835 42
= 788 313
spec 66 279 1397
spec 11837 1 11838
refl 294
law 11840
subst 11836 293 284 11839 11841
= 1 11835
subst 11843 294 127 1397 11841
subst 11834 294 285 11842 11844
mp 286 11833 11845
intro 11846
mp 318 1397 11847
intro 11848
gen 11849
mp 297 11832 11850
intro 11851
dne 11852
mp 289 11826 11853
intro 11854
intro 11855
gen 11856
gen 11857
gen 11858
gen 11859
mp 468 11819 11860
intro 11861
= 264 168
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 263 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 461 11872
all 11873
= 7 168
imp 11875 89
all 11876
imp 11877 89
+ 9499 5
= 11879 0
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 11878 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
ind 461
+ 58 0
= 11891 0
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 450 11896
imp 11897 89
spec 11887 0 1397
* 193 0
+ 11900 0
= 11901 0
spec 11893 0 1397
* 6 0
+ 11904 0
= 11905 1
mul0 193
law 11907
add0 11900
law 11909
subst 11906 11900 0 11908 11910
mp 11902 11903 11911
intro 11912
mp 11895 10339 11913
intro 11914
mp 11898 11899 11915
intro 11916
mp 11889 11890 11917
+ 234 5
= 11919 246
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 7767 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
mp 455 1397 1397
intro 11930
intro 11931
mp 457 1397 11932
intro 11933
dne 11934
+ 8890 5
= 11936 223
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 7858 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
= 6 246
imp 11947 89
= 3080 223
imp 11949 89
all 11950
imp 11951 89
+ 234 168
= 11953 246
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
spec 11944 6 1397
imp 2539 89
= 1015 5
imp 11963 89
all 11964
imp 11965 89
imp 11962 11966
imp 2529 11967
spec 210 6 1397
spec 11968 246 11969
mp 4754 11970 1397
mp 11948 11971 1397
mp 11952 1397 11972
+ 251 6
= 11974 168
spec 11955 1 1397
+ 231 168
= 11977 1
s 264
+ 231 17
s 11980
= 11981 193
refl 11979
law 11983
subst 11982 264 17 1397 11984
addS 251 5
law 11986
subst 11978 11979 168 11985 11987
mp 11975 11976 11988
intro 11989
mp 11957 11973 11990
intro 11991
mp 11960 11961 11992
intro 11993
mp 11946 1397 11994
intro 11995
+ 234 0
= 11997 246
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 5645 12002
imp 12003 89
spec 11944 0 1397
spec 450 112 1397
mp 5645 1397 12006
* 246 193
+ 12008 0
= 12009 168
spec 11999 193 1397
* 223 6
+ 12012 0
= 12013 1
+ 251 246
+ 231 223
= 12016 1
+ 64 1
+ 64 168
= 12018 12019
= 1 223
subst 2467 6 246 1397 10644
refl 246
law 12023
subst 12021 246 6 12022 12024
+ 58 6
refl 12026
law 12027
subst 12020 6 246 12025 12028
subst 12017 11974 168 11988 12029
mulS 246 1
law 12031
add0 12008
law 12033
subst 12014 12008 12015 12032 12034
subst 12014 12015 168 12030 12035
mp 12010 12011 12036
intro 12037
mp 12001 12007 12038
intro 12039
mp 12004 12005 12040
intro 12041
mp 11946 1397 12042
intro 12043
mp 11948 11996 12044
intro 12045
dne 12046
mp 11946 1397 12047
intro 12048
gen 12049
mp 454 11935 12050
intro 12051
dne 12052
intro 12053
mp 263 1397 1397
intro 12055
intro 12056
mp 457 1397 12057
intro 12058
dne 12059
mp 263 12054 12060
mp 11929 1397 12061
intro 12062
gen 12063
mp 460 1397 12064
intro 12065
dne 12066
intro 12067
gen 12068
mp 11874 11918 12069
gen 12070
mp 463 11862 12071
intro 12072
imp 97 450
spec 175 0 1397
spec 12074 1 12075
mp 97 12076 7749
gen 12077
mp 451 12073 12078
intro 12079
= 5 0
= 17 0
= 224 3041
imp 12083 89
all 12084
imp 12085 89
+ 3046 127
= 112 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 12086 12092
imp 12093 89
imp 3054 11222
imp 12094 12095
= 169 3003
imp 12097 89
all 12098
imp 12099 89
+ 3008 17
= 127 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12100 12106
imp 12107 89
= 7 3003
imp 12109 89
all 12110
imp 12111 89
+ 3008 5
= 127 12113
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 12112 12118
imp 12119 89
imp 12120 104
imp 12108 12121
all 12122
= 475 314
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 312 12128
imp 12129 89
= 475 326
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 325 12135
imp 12136 89
imp 12137 104
imp 12130 12138
all 12139
all 12140
all 12141
spec 339 5 1397
spec 12142 1 12143
spec 337 0 12144
spec 12123 17 12145
spec 12096 0 12146
mp 432 12147 1397
mp 356 12148 1397
intro 12149
mp 432 1397 1397
intro 12151
intro 12152
mp 434 1397 12153
intro 12154
dne 12155
mp 432 12150 12156
intro 12157
mp 419 1397 1397
intro 12159
intro 12160
mp 434 1397 12161
intro 12162
dne 12163
mp 419 12158 12164
intro 12165
mp 435 1397 1397
intro 12167
intro 12168
mp 437 1397 12169
intro 12170
dne 12171
mp 435 12166 12172
intro 12173
mp 437 1397 3812
intro 12175
dne 12176
mp 356 12174 12177
intro 12178
mp 438 12179 1397
mp 12082 1397 12180
intro 12181
gen 12182
mp 440 1397 12183
intro 12184
dne 12185
mp 12081 1397 12186
intro 12187
gen 12188
mp 443 1397 12189
intro 12190
dne 12191
intro 12192
gen 12193
mp 446 12080 12194
intro 12195
+ 788 17
= 12197 225
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 312 12202
imp 12203 89
+ 5698 112
= 12205 475
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 5510 12210
imp 12211 89
= 7 4866
imp 12213 89
all 12214
imp 12215 89
+ 5698 5
= 12217 475
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12216 12222
imp 12223 89
imp 12224 1861
imp 12212 12225
+ 5710 17
= 12227 512
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 4901 12232
imp 12233 89
= 7 4897
imp 12235 89
all 12236
imp 12237 89
+ 5710 5
= 12239 512
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12238 12244
imp 12245 89
imp 12246 104
imp 12234 12247
all 12248
= 252 927
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 250 12254
imp 12255 89
= 264 927
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
imp 263 12261
imp 12262 89
imp 12263 104
imp 12256 12264
all 12265
all 12266
spec 276 127 1397
spec 12267 278 12268
spec 12249 5 12269
spec 12226 1 12270
+ 4871 5
= 475 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12216 12277
imp 12278 89
imp 12279 12224
+ 5732 5
= 12281 512
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 831 12286
imp 12287 89
imp 840 12288
all 12289
= 927 285
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 283 12295
imp 12296 89
= 294 927
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 283 12302
imp 12303 89
imp 12297 12304
all 12305
all 12306
spec 305 127 1397
spec 12307 112 12308
spec 12290 17 12309
spec 12280 5 12310
mp 321 12311 1397
mp 12204 12271 12312
spec 12280 1 12310
mp 333 12314 1397
mp 11772 12313 12315
intro 12316
intro 12317
gen 12318
gen 12319
gen 12320
gen 12321
gen 12322
mp 340 12196 12323
intro 12324
mp 291 1397 11822
intro 12326
dne 12327
mp 283 1397 12328
spec 12199 1 1397
= 11835 1
subst 12331 285 127 5447 11842
mp 295 12330 12332
intro 12333
mp 12201 1397 12334
intro 12335
gen 12336
mp 288 5438 12337
intro 12338
dne 12339
mp 298 12329 12340
intro 12341
intro 12342
gen 12343
gen 12344
gen 12345
gen 12346
mp 306 12325 12347
intro 12348
imp 236 89
all 12350
= 232 11980
= 2409 4543
= 127 112
imp 12353 12354
= 2340 13
= 225 5
imp 12356 12357
all 12358
spec 46 112 1397
spec 12359 17 12360
spec 12355 231 12361
+ 9367 127
= 12363 1
= 475 1
+ 8890 112
+ 9367 112
= 12366 12367
imp 660 1861
imp 121 12369
spec 214 5 1397
spec 12370 1 12371
= 420 226
imp 12373 89
all 12374
imp 12375 89
= 224 476
imp 12377 89
all 12378
imp 12379 89
+ 520 112
= 12381 475
+ 8890 127
= 12383 475
imp 12384 204
imp 12382 12385
imp 12380 12386
= 1229 1048
imp 12388 89
all 12389
imp 12390 89
+ 1108 127
= 12392 512
* 476 1
+ 12394 225
= 12395 512
imp 12396 204
imp 12393 12397
imp 12391 12398
all 12399
= 1504 1185
imp 12401 89
all 12402
imp 12403 89
+ 1470 225
= 12405 927
* 1048 1
+ 12407 17
= 12408 927
imp 12409 204
imp 12406 12410
imp 12404 12411
all 12412
all 12413
= 224 1221
imp 12415 89
all 12416
imp 12417 89
+ 1505 112
= 12419 960
* 1185 1
+ 12421 17
= 12422 960
imp 12423 204
imp 12420 12424
imp 12418 12425
all 12426
all 12427
all 12428
= 232 1284
= 235 1284
imp 12431 204
imp 12430 12432
imp 230 12433
all 12434
all 12435
all 12436
all 12437
spec 244 225 1397
spec 12438 127 12439
spec 12429 17 12440
spec 12414 112 12441
spec 12400 1 12442
spec 12387 5 12443
mp 12376 12444 1397
mp 236 12445 1397
mp 233 12446 1397
mp 108 12372 12447
= 1229 476
imp 12449 89
all 12450
imp 12451 89
= 12363 475
= 12366 475
imp 12454 660
imp 12453 12455
imp 12452 12456
= 1504 1048
imp 12458 89
all 12459
imp 12460 89
+ 1108 225
= 12462 512
+ 12394 127
= 12464 512
imp 12465 204
imp 12463 12466
imp 12461 12467
all 12468
= 3549 1185
imp 12470 89
all 12471
imp 12472 89
+ 1470 475
= 12474 927
imp 12475 12410
imp 12473 12476
all 12477
all 12478
spec 12429 112 12440
spec 12479 17 12480
spec 12469 5 12481
spec 12457 1 12482
mp 230 12483 1397
mp 233 12484 1397
mp 236 12485 1397
mp 204 12448 12486
subst 373 5 1 12487 3484
subst 1086 1 5 12488 2513
refl 11980
law 12490
subst 12368 5 1 12489 12491
= 1 12381
refl 235
law 12494
subst 12493 235 225 1397 12495
subst 12365 235 11980 12492 12496
subst 12364 225 11980 12497 1397
mp 12352 12362 12498
mp 11055 1397 12499
intro 12500
gen 12501
mp 12351 1397 12502
intro 12503
dne 12504
mp 37 1397 12505
intro 12506
gen 12507
mp 255 1397 12508
intro 12509
dne 12510
intro 12511
mp 268 1397 1397
intro 12513
intro 12514
mp 270 1397 12515
intro 12516
dne 12517
mp 268 12512 12518
intro 12519
mp 270 1397 12057
intro 12521
dne 12522
mp 263 12520 12523
intro 12524
mp 271 12525 1397
intro 12526
mp 256 1397 1397
intro 12528
intro 12529
mp 258 1397 12530
intro 12531
dne 12532
mp 256 12527 12533
intro 12534
mp 250 1397 1397
intro 12536
intro 12537
mp 258 1397 12538
intro 12539
dne 12540
mp 250 12535 12541
intro 12542
mp 259 12543 1397
intro 12544
intro 12545
gen 12546
gen 12547
gen 12548
gen 12549
mp 277 12349 12550
intro 12551
s 12363
+ 12553 1
= 12554 12363
imp 12555 89
all 12556
imp 12557 89
spec 181 232 1397
+ 12381 1
= 12560 12363
imp 12561 89
all 12562
imp 12563 89
= 12554 12381
imp 12565 89
all 12566
imp 12567 89
+ 11624 225
s 12569
+ 12570 1
* 476 17
+ 12572 127
= 12571 12573
imp 12574 89
all 12575
imp 12576 89
+ 12573 1
= 12578 5
imp 12579 89
all 12580
imp 12581 89
= 12571 5
imp 12583 89
all 12584
imp 12585 89
imp 12582 12586
imp 12577 12587
* 1048 127
+ 12589 475
s 12590
+ 12591 1
= 12592 17
imp 12593 89
all 12594
imp 12595 89
= 12592 5
imp 12597 89
all 12598
imp 12599 89
imp 108 12600
imp 12596 12601
all 12602
s 232
spec 125 12604 1397
spec 12603 235 12605
spec 12588 232 12606
+ 9367 226
+ 12608 1
= 12609 12381
imp 12610 89
all 12611
imp 12612 89
= 12554 12608
imp 12614 89
all 12615
imp 12616 89
+ 11624 476
= 12571 12618
imp 12619 89
all 12620
imp 12621 89
+ 12618 1
= 12623 5
imp 12624 89
all 12625
imp 12626 89
imp 12627 12586
imp 12622 12628
spec 12603 12016 12605
spec 12629 235 12630
+ 9367 223
+ 12632 1
= 12633 12608
imp 12634 89
all 12635
imp 12636 89
= 12554 12632
imp 12638 89
all 12639
imp 12640 89
+ 11624 226
= 12571 12642
imp 12643 89
all 12644
imp 12645 89
+ 12642 1
= 12647 5
imp 12648 89
all 12649
imp 12650 89
imp 12651 12586
imp 12646 12652
+ 231 246
spec 12603 12654 12605
spec 12653 12016 12655
= 12604 12654
= 12553 1
imp 12658 12586
spec 110 12604 1397
spec 12659 12654 12660
= 1 12632
addS 231 112
law 12663
refl 12654
law 12665
subst 12662 12654 12604 12664 12666
mp 12657 12661 12667
mp 12641 12656 12668
+ 9367 1
= 12670 9367
imp 12671 89
all 12672
imp 12673 89
+ 11624 1
= 12675 11624
imp 12676 89
all 12677
imp 12678 89
+ 11624 5
= 12647 12680
imp 12681 89
all 12682
imp 12683 89
imp 1355 12684
imp 12679 12685
+ 12589 1
= 12687 12589
imp 12688 89
all 12689
imp 12690 89
+ 12589 17
+ 12692 1
+ 12589 5
= 12693 12694
imp 12695 89
all 12696
imp 12697 89
imp 108 12698
imp 12691 12699
all 12700
+ 3663 1
= 12702 112
imp 12703 89
all 12704
imp 12705 89
+ 3663 17
+ 12707 1
= 12708 135
imp 12709 89
all 12710
imp 12711 89
imp 108 12712
imp 12706 12713
all 12714
all 12715
spec 144 231 1397
spec 12716 231 12717
spec 12701 246 12718
spec 12686 223 12719
spec 92 231 1397
mp 12674 12720 12721
mp 230 12722 1397
mp 12637 12669 12723
mp 12617 12631 12724
+ 520 1
= 12726 12381
imp 12727 89
all 12728
imp 12729 89
= 12609 520
imp 12731 89
all 12732
imp 12733 89
= 12623 12572
imp 12735 89
all 12736
imp 12737 89
+ 12572 1
= 12739 5
imp 12740 89
all 12741
imp 12742 89
imp 12743 12627
imp 12738 12744
+ 12589 1048
+ 12746 1
= 12747 17
imp 12748 89
all 12749
imp 12750 89
= 12747 5
imp 12752 89
all 12753
imp 12754 89
imp 108 12755
imp 12751 12756
all 12757
spec 125 12016 1397
spec 12758 234 12759
spec 12745 235 12760
* 226 168
+ 12762 1
= 12763 520
imp 12764 89
all 12765
imp 12766 89
= 12609 12762
imp 12768 89
all 12769
imp 12770 89
* 476 246
= 12623 12772
imp 12773 89
all 12774
imp 12775 89
+ 12772 1
= 12777 5
imp 12778 89
all 12779
imp 12780 89
imp 12781 12627
imp 12776 12782
spec 12758 12012 12759
spec 12783 234 12784
= 12016 12012
= 12608 1
imp 12787 12627
spec 110 12016 1397
spec 12788 12012 12789
= 1 12762
mulS 223 5
law 12792
refl 12012
law 12794
subst 12791 12012 12016 12793 12795
mp 12786 12790 12796
mp 12771 12785 12797
= 12777 1108
imp 12799 89
all 12800
imp 12801 89
imp 2529 12802
imp 11623 12803
= 3549 1048
imp 12805 89
all 12806
imp 12807 89
* 1048 17
+ 12809 1
= 12810 1470
imp 12811 89
all 12812
imp 12813 89
imp 108 12814
imp 12808 12815
all 12816
= 3562 112
imp 12818 89
all 12819
imp 12820 89
* 1185 17
+ 12822 1
= 12823 148
imp 12824 89
all 12825
imp 12826 89
imp 108 12827
imp 12821 12828
all 12829
all 12830
spec 157 223 1397
spec 12831 223 12832
spec 12817 6 12833
spec 12804 1 12834
mp 11619 12835 11662
mp 186 12836 1397
mp 12767 12798 12837
mp 12734 12761 12838
= 235 235
spec 12728 17 1397
mp 12840 12841 12495
intro 12842
mp 12730 12839 12843
mp 12613 12725 12844
mp 12568 12607 12845
= 235 232
= 12381 1
imp 12848 12582
spec 110 235 1397
spec 12849 232 12850
= 1 12363
refl 232
law 12853
subst 12852 232 225 1397 12854
subst 12848 225 232 12855 1397
mp 12847 12851 12856
mp 12564 12846 12857
mp 12558 12559 12858
intro 12859
imp 204 89
spec 221 1 1397
spec 220 5 12862
mp 12861 12863 1397
mp 186 12860 12864
intro 12865
dne 12866
intro 12867
intro 12868
intro 12869
gen 12870
gen 12871
gen 12872
gen 12873
gen 12874
gen 12875
mp 245 12552 12876
intro 12877
imp 1086 89
spec 209 5 7979
imp 668 660
spec 206 5 1397
spec 12881 1 12882
mp 200 12883 1397
mp 204 12880 12884
subst 1086 1 5 1397 2513
mp 104 1864 12886
mp 108 1397 12887
intro 12888
mp 12879 12885 12889
intro 12890
gen 12891
gen 12892
mp 222 12878 12893
intro 12894
spec 4809 1 4810
spec 7743 5 12896
spec 3424 1 3425
mp 108 12898 1397
mp 187 12899 1397
mp 186 12897 12900
mp 204 12901 1397
mp 4791 4792 12902
intro 12903
dne 12904
intro 12905
intro 12906
gen 12907
gen 12908
mp 215 12895 12909
intro 12910
mp 192 10277 1397
= 224 112
imp 12913 89
all 12914
imp 12915 89
spec 12914 1 1397
+ 223 5
= 12918 1
= 1 133
refl 135
law 12921
subst 12920 135 17 1397 12922
subst 555 17 135 12923 5956
= 12918 128
+ 51 4543
+ 112 193
+ 127 6
= 1 12928
= 12928 1
+ 112 341
+ 127 6298
= 12932 1
+ 51 113
+ 51 4365
= 12935 341
spec 2410 1 2411
refl 12934
law 12938
subst 12936 113 4543 12937 12939
spec 2327 1 2333
subst 12933 12934 12926 12940 12941
= 12928 128
refl 12927
law 12944
subst 12943 193 341 8762 12945
subst 12930 12931 12926 12942 12946
subst 12929 12927 12926 12947 12945
+ 2384 1
+ 2323 5
= 12950 1
+ 2323 1
= 12952 2326
spec 8149 112 8150
spec 12953 1 12954
subst 12951 12934 12926 12940 12955
= 12918 13
refl 420
law 12958
subst 12957 246 2384 2431 12959
subst 12919 12949 12926 12956 12960
subst 12919 12926 12927 12948 12961
subst 12925 193 5 9516 12962
subst 12919 135 17 12924 12963
mp 7738 12917 12964
intro 12965
mp 12916 1397 12966
intro 12967
gen 12968
mp 196 12912 12969
intro 12970
dne 12971
mp 7741 1397 12972
intro 12973
= 112 113
= 1 2415
refl 1994
law 12977
subst 12976 1994 17 1996 12978
subst 12975 0 1 10284 12979
subst 11222 25 5 1397 12980
mp 37 1397 12981
intro 12982
dne 12983
mp 7741 1397 12984
intro 12985
mp 192 12974 12986
intro 12987
dne 12988
mp 7741 1397 12989
intro 12990
gen 12991
mp 107 1397 12992
intro 12993
dne 12994
intro 12995
intro 12996
gen 12997
gen 12998
mp 211 12911 12999
intro 13000
imp 186 89
= 8 168
imp 13003 89
all 13004
imp 13005 89
imp 13002 13006
all 13007
imp 206 13008
all 13009
imp 97 89
imp 13011 10312
all 13012
ind 206
mp 97 1397 7749
intro 13015
dne 13016
intro 13017
gen 13018
mp 13013 13014 13019
= 25 246
imp 13021 89
all 13022
imp 13023 89
spec 175 1 1397
spec 174 17 13025
imp 10374 705
spec 13027 1 1397
= 224 6
imp 13029 89
all 13030
imp 13031 89
imp 873 13032
spec 175 17 1397
spec 13033 1 13034
mp 121 13035 1397
subst 4806 193 5 9516 13036
mp 7741 1397 13037
intro 13038
mp 668 13028 13039
mp 660 13026 13040
subst 10370 193 5 9516 13041
mp 13024 1397 13042
intro 13043
gen 13044
mp 196 12912 13045
intro 13046
dne 13047
mp 13006 1397 13048
intro 13049
spec 97 6 1397
subst 10295 0 1 10284 13051
mp 13006 1397 13052
intro 13053
mp 192 13050 13054
intro 13055
dne 13056
intro 13057
gen 13058
intro 13059
gen 13060
mp 13010 13020 13061
mp 207 13001 13062
intro 13063
= 193 0
imp 13065 89
= 6 193
imp 13067 89
all 13068
imp 13069 89
imp 13066 13070
imp 198 13071
all 13072
= 0 0
imp 13074 89
= 0 193
imp 13076 89
all 13077
imp 13078 89
imp 13075 13079
ind 198
refl 0
law 13082
mp 13074 1397 13083
intro 13084
dne 13085
intro 13086
mp 13080 13081 13087
= 193 193
spec 13068 1 1397
refl 193
law 13091
mp 13089 13090 13092
intro 13093
intro 13094
intro 13095
gen 13096
mp 13073 13088 13097
mp 199 13064 13098
intro 13099
mp 186 12897 1397
spec 110 1 1397
spec 109 5 13102
subst 373 5 1 1397 3484
mp 1086 13103 13104
mp 204 13101 13105
mp 4791 4792 13106
intro 13107
intro 13108
gen 13109
gen 13110
mp 190 13100 13111
intro 13112
nz 1
law 13114
+ 5 193
= 13116 8718
+ 1 6
= 13118 8748
= 6 0
imp 13119 13120
+ 1 168
= 13122 13
= 168 5
imp 13123 13124
all 13125
spec 46 193 1397
spec 13126 0 13127
spec 13121 5 13128
+ 17 6
= 13130 1
= 1 1994
refl 8718
law 13133
subst 13132 8718 5 8723 13134
subst 8697 5 8718 13135 1397
+ 17 6298
= 13137 1
+ 17 341
= 13139 8707
spec 6381 51 6382
spec 13140 1 13141
subst 13138 7597 8694 8705 13142
= 13130 25
refl 13116
law 13145
subst 13144 193 341 8762 13146
subst 13131 7596 8694 13143 13147
subst 13131 8694 7 8738 13148
subst 13131 7 8718 13136 13149
mp 13117 13129 13150
mp 13065 13115 13151
mp 89 1397 13152
intro 13153
gen 13154
mp 179 1397 13155
intro 13156
dne 13157
intro 13158
gen 13159
mp 182 13113 13160
intro 13161
spec 10654 1 1397
+ 246 5
= 13164 193
= 1 135
refl 25
law 13167
subst 13166 25 5 1397 13168
subst 373 5 25 13169 3484
= 13164 1
+ 51 42
s 25
s 135
= 1 13174
= 13174 1
+ 42 51
+ 5 112
+ 13178 51
= 13179 1
+ 1 8698
spec 7598 17 7600
+ 1 8715
+ 5 2408
= 13184 8
refl 13183
law 13186
subst 13185 8715 8698 9129 13187
+ 13178 1
= 13189 6379
spec 22 17 6081
spec 13190 51 13191
subst 13180 13183 13181 13188 13192
subst 13180 13181 13172 13182 13193
s 42
= 1 13179
+ 42 0
s 13197
+ 13178 0
s 13199
= 13200 193
add0 42
law 13202
refl 13198
law 13204
subst 13201 13197 42 13203 13205
addS 42 0
law 13207
subst 13180 13198 13195 13206 13208
refl 13177
law 13210
subst 13196 13177 13195 13209 13211
= 13174 193
spec 4544 1 4545
refl 13173
law 13215
subst 13213 25 42 13214 13216
subst 13176 13195 13177 13212 13217
subst 13176 13177 13172 13194 13218
subst 13175 13173 13172 13219 13216
+ 2384 5
= 13221 1
+ 51 135
= 13223 341
refl 8707
law 13225
subst 13224 25 42 13214 13226
= 12949 12934
spec 8149 17 8150
spec 13228 1 13229
subst 13222 8707 13172 13227 13230
= 13164 13
refl 169
law 13233
subst 13232 168 8698 9142 13234
subst 13171 8706 13172 13231 13235
subst 13171 13172 13173 13220 13236
subst 13165 25 5 13170 13237
mp 170 13163 13238
intro 13239
mp 10656 1397 13240
intro 13241
gen 13242
mp 107 1397 13243
intro 13244
dne 13245
intro 13246
gen 13247
gen 13248
mp 176 13162 13249
intro 13250
spec 130 1 1397
+ 113 5
= 13253 18
= 6849 113
= 4365 112
imp 13255 13256
= 4232 8
= 4231 5
imp 13258 13259
all 13260
spec 40 113 1397
spec 13261 17 13262
spec 13257 5 13263
+ 4365 17
= 13265 1
+ 1 13178
+ 133 5
= 1 13268
= 13268 1
+ 17 127
+ 13271 5
= 13272 1
+ 5 4543
spec 32 112 6397
+ 17 4365
= 13276 25
refl 6379
law 13278
subst 13277 113 4543 12937 13279
+ 13271 1
+ 17 128
= 13281 13282
spec 6038 112 6039
spec 13283 1 13284
subst 13273 6379 13274 13280 13285
subst 13273 13274 13267 13275 13286
= 13268 13
spec 2410 5 2411
refl 159
law 13290
subst 13288 135 13178 13289 13291
subst 13270 13189 13267 13287 13292
subst 13269 159 13267 13293 13291
+ 4543 5
+ 5 127
+ 13296 17
= 13297 1
+ 1 135
+ 5 133
= 13300 8
refl 13299
law 13302
subst 13301 135 13178 13289 13303
+ 13296 1
= 13305 6542
spec 22 112 6081
spec 13306 5 13307
subst 13298 13299 13267 13304 13308
= 13265 42
refl 13253
law 13311
subst 13310 113 4543 12937 13312
subst 13266 13295 13267 13309 13313
subst 13266 13267 159 13294 13314
subst 13266 159 18 1397 13315
mp 13254 13264 13316
mp 114 13252 13317
intro 13318
mp 132 1397 13319
intro 13320
gen 13321
mp 162 1397 13322
intro 13323
dne 13324
intro 13325
gen 13326
gen 13327
gen 13328
mp 167 13251 13329
intro 13330
* 225 112
+ 13332 1
= 13333 146
imp 13334 89
all 13335
imp 13336 89
* 475 127
+ 13338 1
= 13339 13332
imp 13340 89
all 13341
imp 13342 89
+ 6757 6628
+ 13332 13344
= 13345 146
spec 13341 13344 1397
+ 6782 64
+ 13338 13348
= 13349 7254
= 1 5920
refl 793
law 13352
subst 13351 793 127 1397 13353
subst 2484 127 793 13354 5446
* 5920 5
+ 6782 13356
+ 13338 13357
* 5920 1
= 13358 13359
= 1 4365
refl 113
law 13362
subst 13361 113 17 1397 13363
subst 555 17 113 13364 5956
= 13358 1
+ 6757 6897
+ 5962 13367
+ 64 13368
* 793 113
* 5920 4365
= 1 13371
= 13371 1
+ 5 225
* 13374 4543
+ 17 475
* 13376 13296
= 13377 1
+ 64 6757
+ 5962 6897
+ 13379 13380
+ 6781 6782
* 127 475
+ 5981 13383
+ 13382 13384
= 13385 1
+ 6757 13380
+ 64 13387
+ 6782 13384
+ 6781 13389
= 13390 6800
+ 6782 6008
+ 5981 8134
= 13392 13393
spec 9186 5962 9187
spec 13394 6897 13395
refl 13388
law 13397
subst 13391 13387 13368 13396 13398
+ 13382 1
+ 6781 8134
= 13400 13401
spec 6917 6757 6918
spec 13402 13380 13403
subst 13386 13388 13369 13399 13404
* 5 4543
* 225 4543
+ 13406 13407
* 17 13296
* 475 13296
+ 13409 13410
= 13411 1
+ 13379 13407
+ 13382 13410
= 13414 13400
= 13410 1
+ 6295 13332
+ 6601 13338
= 13418 1
+ 5962 13332
+ 5981 13338
= 13421 6008
spec 6608 112 6609
refl 13420
law 13424
subst 13422 13332 6897 13423 13425
+ 1 13338
= 13418 13427
refl 13417
law 13429
subst 13428 6295 5962 6610 13430
subst 13419 13420 13380 13426 13431
* 475 8
+ 6601 6607
= 13433 13434
* 512 8
* 512 5
+ 13437 9330
= 13436 13438
all 13439
spec 74 225 1397
spec 13440 1 13441
spec 13435 112 13442
subst 13416 13417 13380 13432 13443
refl 13413
law 13445
subst 13415 13407 13380 13444 13446
+ 1 13410
= 13411 13448
= 13409 1
+ 59 6757
+ 69 6782
= 13452 9008
refl 13451
law 13454
subst 13453 59 64 8194 13455
spec 6149 1 6150
spec 72 112 13457
subst 13450 13451 13379 13456 13458
refl 13408
law 13460
subst 13449 13406 13379 13459 13461
subst 13412 13413 13381 13447 13462
* 13376 1
+ 70 6607
= 13464 13465
* 135 1
+ 634 59
= 13467 13468
all 13469
spec 80 5 1397
spec 13470 225 13471
spec 13466 4543 13472
subst 13378 13408 13381 13463 13473
subst 13378 13381 13369 13405 13474
* 13374 113
* 13376 4365
= 13477 13464
refl 13476
law 13479
subst 13478 113 4543 12937 13480
* 1 4365
= 13371 13482
spec 6242 5 6243
refl 13370
law 13485
subst 13483 793 13374 13484 13486
subst 13373 13476 13375 13481 13487
subst 13373 13375 13369 13475 13488
subst 13372 13370 13369 13489 13486
+ 5962 6757
+ 64 13491
+ 6897 13492
+ 5981 6782
+ 6781 13494
+ 13383 13495
= 13496 1
+ 6897 13491
+ 64 13498
+ 13383 13494
+ 6781 13500
= 13501 6800
= 13500 1
+ 6897 6757
+ 5962 13504
+ 13383 6782
+ 5981 13506
= 13507 6008
+ 13383 1
+ 1 13383
= 13509 13510
spec 15 6897 1397
spec 13511 6757 13512
refl 13505
law 13514
subst 13508 13504 13367 13513 13515
+ 13383 6008
+ 5981 13509
= 13517 13518
* 225 512
+ 13520 8
+ 13520 1
+ 5 13522
= 13521 13523
all 13524
spec 34 6897 1397
spec 13525 5962 13526
spec 13519 6757 13527
subst 13503 13505 13368 13516 13528
refl 13499
law 13530
subst 13502 13498 13368 13529 13531
+ 13383 6800
+ 6781 13509
= 13533 13534
spec 13525 64 13526
spec 13535 13491 13536
subst 13497 13499 13369 13532 13537
* 793 1
+ 6757 13539
+ 6897 13540
+ 13383 13357
= 13542 13509
= 13357 1
+ 64 5962
+ 6757 13545
+ 6781 5981
+ 6782 13547
= 13548 1
+ 6757 5962
+ 64 13550
+ 6782 5981
+ 6781 13552
= 13553 6800
spec 9009 5962 9010
refl 13551
law 13556
subst 13554 13550 13491 13555 13557
+ 6782 6800
= 13559 13401
spec 9186 64 9187
spec 13560 5962 13561
subst 13549 13551 13492 13558 13562
= 13357 8134
= 13356 1
* 13374 1
* 13376 5
= 13567 1
+ 59 6295
+ 69 6601
= 13570 1
+ 64 6295
+ 6781 6601
= 13573 6800
refl 13572
law 13575
subst 13574 6295 5962 6610 13576
= 13570 6614
refl 13569
law 13579
subst 13578 59 64 8194 13580
subst 13571 13572 13545 13577 13581
spec 13466 1 13472
subst 13568 13569 13545 13582 13583
= 13356 64
refl 13539
law 13586
subst 13585 793 13374 13484 13587
subst 13565 13566 13545 13584 13588
refl 13540
law 13590
subst 13564 13539 13545 13589 13591
subst 13544 13546 13492 13563 13592
refl 13541
law 13594
subst 13543 13540 13492 13593 13595
+ 1 13357
= 13358 13597
+ 13332 13540
refl 13599
law 13600
subst 13598 13332 6897 13423 13601
subst 13366 13541 13493 13596 13602
subst 13366 13493 13369 13538 13603
subst 13366 13369 13370 13490 13604
subst 13360 113 17 13365 13605
subst 13350 793 127 13355 13606
mp 13346 13347 13607
intro 13608
mp 13343 1397 13609
intro 13610
gen 13611
mp 116 1397 13612
intro 13613
dne 13614
mp 13337 1397 13615
intro 13616
gen 13617
mp 131 1397 13618
intro 13619
dne 13620
intro 13621
intro 13622
gen 13623
gen 13624
gen 13625
gen 13626
mp 158 13331 13627
intro 13628
+ 225 112
+ 13630 1
= 13631 133
imp 13632 89
all 13633
imp 13634 89
+ 475 127
+ 13636 1
= 13637 13630
imp 13638 89
all 13639
imp 13640 89
+ 13630 8
= 13642 133
spec 13639 8 1397
+ 13636 18
= 13645 4543
+ 5920 1
= 13645 13647
= 13645 1
+ 112 225
+ 5 13650
+ 1 13651
+ 793 113
+ 5920 4365
= 1 13654
= 13654 1
+ 13374 4543
+ 13376 13296
= 13658 1
+ 1 13650
+ 5 13660
spec 32 13650 6397
+ 225 4543
+ 5 13663
+ 475 13296
+ 17 13665
= 13666 25
= 13665 1
+ 1 13630
+ 5 13636
= 13670 8
spec 6242 112 6243
refl 13669
law 13673
subst 13671 13630 13650 13672 13674
+ 512 8
+ 5 4302
= 13676 13677
all 13678
spec 34 225 1397
spec 13679 1 13680
spec 2400 112 13681
subst 13668 13669 13660 13675 13682
refl 13664
law 13684
subst 13667 13663 13660 13683 13685
+ 13376 1
+ 17 2398
= 13687 13688
spec 6038 225 6039
spec 13689 4543 13690
subst 13659 13664 13661 13686 13691
subst 13659 13661 13652 13662 13692
+ 13374 113
+ 13376 4365
= 13695 13687
refl 13694
law 13697
subst 13696 113 4543 12937 13698
+ 1 4365
= 13654 13700
refl 13653
law 13702
subst 13701 793 13374 13484 13703
subst 13656 13694 13657 13699 13704
subst 13656 13657 13652 13693 13705
subst 13655 13653 13652 13706 13703
+ 13650 13
+ 127 475
+ 13709 6090
= 13710 1
+ 1 13374
+ 112 13712
+ 5 13376
+ 127 13714
= 13715 1
+ 112 13374
+ 1 13717
+ 127 13376
+ 5 13719
= 13720 8
+ 127 25
= 13722 13282
spec 2331 5 2332
spec 13723 225 13724
refl 13718
law 13726
subst 13721 13717 13651 13725 13727
spec 6543 13374 6544
subst 13716 13718 13652 13728 13729
+ 225 13
+ 112 13731
+ 475 6090
+ 127 13733
= 13734 128
= 13733 1
+ 1 793
+ 5 5920
= 13738 8
refl 13737
law 13740
subst 13739 793 13374 13484 13741
spec 2400 5 13681
subst 13736 13737 13712 13742 13743
refl 13732
law 13745
subst 13735 13731 13712 13744 13746
+ 13709 1
+ 127 2398
= 13748 13749
spec 2352 225 2353
spec 13750 13 13751
subst 13711 13732 13713 13747 13752
subst 13711 13713 13652 13730 13753
+ 13650 8
+ 13709 18
= 13756 13748
refl 13755
law 13758
subst 13757 8 13 6339 13759
+ 1 18
= 13645 13761
refl 13642
law 13763
subst 13762 13630 13650 13672 13764
subst 13649 13755 13708 13760 13765
subst 13649 13708 13652 13754 13766
subst 13649 13652 13653 13707 13767
subst 13648 113 17 13365 13768
subst 13646 793 127 13355 13769
mp 13643 13644 13770
intro 13771
mp 13641 1397 13772
intro 13773
gen 13774
mp 116 1397 13775
intro 13776
dne 13777
mp 13635 1397 13778
intro 13779
gen 13780
mp 131 1397 13781
intro 13782
dne 13783
intro 13784
intro 13785
gen 13786
gen 13787
gen 13788
gen 13789
mp 145 13629 13790
intro 13791
= 6541 17
spec 10566 8 1397
+ 225 18
= 13795 1
= 13795 13
= 1 4231
subst 13798 4365 112 1397 4372
refl 112
law 13800
subst 2460 112 4365 13799 13801
+ 1 13296
+ 4231 5
= 1 13804
= 13804 1
+ 4540 5
= 13807 1
+ 5 2409
spec 32 127 6397
+ 17 793
= 13811 25
spec 2341 1 2342
refl 6542
law 13814
subst 13812 128 2409 13813 13815
+ 4540 1
+ 17 1400
= 13817 13818
spec 6038 127 6039
spec 13819 1 13820
subst 13808 6542 13809 13816 13821
subst 13808 13809 13803 13810 13822
= 13804 13
spec 2341 5 2342
refl 6849
law 13826
subst 13824 4365 13296 13825 13827
subst 13806 13305 13803 13823 13828
subst 13805 6849 13803 13829 13827
+ 127 13
+ 225 6090
= 13832 1
+ 5 4231
= 13834 8
refl 13700
law 13836
subst 13835 4365 13296 13825 13837
spec 2401 1 2402
spec 2330 5 13839
subst 13833 13700 13803 13838 13840
= 13795 1400
refl 6541
law 13843
subst 13842 8 13 6339 13844
subst 13796 13831 13803 13841 13845
subst 13796 13803 6849 13830 13846
subst 13797 4365 112 13802 13847
subst 13796 113 17 13365 13848
mp 13793 13794 13849
intro 13850
mp 10568 1397 13851
intro 13852
gen 13853
mp 116 1397 13854
intro 13855
dne 13856
mp 2049 1397 13857
intro 13858
gen 13859
mp 116 1397 13860
intro 13861
dne 13862
intro 13863
intro 13864
gen 13865
gen 13866
gen 13867
mp 126 13792 13868
intro 13869
= 8718 1
spec 106 0 1397
= 1994 1
subst 13873 5 1 1397 8723
mp 13871 13872 13874
intro 13875
intro 13876
gen 13877
gen 13878
mp 111 13870 13879
intro 13880
= 8743 193
spec 100 51 1397
subst 1084 193 341 8762 13092
subst 8747 341 193 13884 8745
mp 13882 13883 13885
intro 13886
gen 13887
mp 103 13881 13888
intro 13889
spec 95 1 1397
spec 3 1 1397
mp 3 13891 13892
intro 13893
gen 13894
mp 98 13890 13895
intro 13896
= 8748 1
spec 90 0 1397
mp 13898 13899 8752
intro 13900
gen 13901
mp 93 13897 13902
intro 13903
* 69 193
* 5 193
* 17 13906
= 13905 13907
imp 84 13908
all 13909
* 59 0
* 1 0
* 5 13912
= 13911 13913
ind 84
* 69 0
= 13916 1
* 5 0
* 17 0
= 13919 70
= 1 13918
mul0 1
law 13922
refl 13912
law 13924
subst 13921 13912 0 13923 13925
refl 13918
law 13927
subst 13920 0 13912 13926 13928
= 1 13919
mul0 5
law 13931
subst 13930 13918 0 13932 13928
subst 10278 13918 13913 13929 13933
mul0 59
law 13935
subst 13917 0 13913 13934 13936
mp 13914 13915 13937
* 690 6
= 13939 1
+ 82 69
* 690 5
+ 13942 690
= 13943 1
+ 83 69
+ 9438 690
= 13946 1
+ 59 5
* 17 13948
+ 69 17
* 112 13950
= 13951 634
* 17 6
= 1 13953
mulS 5 1
law 13955
refl 13906
law 13957
subst 13954 13906 13948 13956 13958
refl 13949
law 13960
subst 13952 13948 13906 13959 13961
= 1 13951
+ 69 1
* 112 13964
+ 9438 634
= 13965 13966
spec 6984 59 6985
spec 13967 5 13968
subst 13963 13949 13945 13969 13961
subst 13947 13949 13907 13962 13970
= 13943 8499
refl 13941
law 13973
subst 13972 82 83 1397 13974
subst 13944 13945 13907 13971 13975
mulS 69 1
law 13977
subst 13940 13941 13907 13976 13978
intro 13979
gen 13980
mp 13910 13938 13981
gen 13982
gen 13983
mp 87 13904 13984
intro 13985
* 2044 5
= 13987 1
* 1 18
* 5 2044
= 13990 1
+ 8102 64
+ 6757 6781
= 13993 1
+ 70 64
+ 148 6781
+ 148 1
= 13996 13997
spec 66 1 1397
spec 65 5 13999
refl 13995
law 14001
subst 13998 64 59 14000 14002
+ 1 6781
= 13993 14004
spec 65 17 13999
refl 13992
law 14007
subst 14005 8102 70 14006 14008
subst 13994 13995 77 14003 14009
* 5 113
+ 6757 59
= 14011 14012
spec 73 17 6186
spec 14013 5 14014
subst 13991 13992 77 14010 14015
* 2044 1
* 1 2044
= 14017 14018
spec 66 18 1397
spec 14019 1 14020
subst 13988 13989 77 14016 14021
gen 14022
gen 14023
gen 14024
mp 81 13986 14025
intro 14026
* 17 13116
* 17 193
+ 69 14029
= 14028 14030
imp 72 14031
all 14032
* 5 8748
+ 59 13918
= 14034 14035
ind 72
* 17 8718
= 14038 1
= 69 1
+ 59 0
+ 69 0
= 14042 13964
refl 14041
law 14044
subst 14043 0 13918 13933 14045
= 1 14042
add0 59
law 14048
subst 14047 14041 59 14049 14045
subst 14040 14041 14035 14046 14050
= 14038 70
refl 14034
law 14053
subst 14052 8748 1 8752 14054
subst 14039 59 14035 14051 14055
mp 14036 14037 14056
* 112 13130
= 14058 1
* 17 9
s 18
* 112 14061
= 14062 1
+ 68 17
* 112 18
+ 14065 112
= 14066 1
+ 71 17
+ 690 148
+ 14069 112
= 14070 1
+ 70 17
+ 69 14072
+ 148 112
+ 690 14074
+ 690 1
= 14075 14076
* 112 6
= 1 14078
mulS 17 1
law 14080
refl 14029
law 14082
subst 14079 14029 14072 14081 14083
refl 14073
law 14085
subst 14077 14072 14029 14084 14086
+ 14069 1
+ 690 13997
= 14088 14089
+ 6752 5
+ 14091 1
+ 6752 8
= 14092 14093
all 14094
spec 23 69 1397
spec 14095 70 14096
spec 14090 17 14097
subst 14071 14073 14030 14087 14098
= 14066 4543
refl 14064
law 14101
subst 14100 68 71 1397 14102
subst 14067 14068 14030 14099 14103
mulS 17 8
law 14105
subst 14063 14064 14030 14104 14106
= 14058 634
addS 5 1
law 14109
refl 14028
law 14111
subst 14108 13116 9 14110 14112
subst 14059 14060 14030 14107 14113
intro 14114
gen 14115
mp 14033 14057 14116
gen 14117
gen 14118
mp 75 14027 14119
intro 14120
= 13906 11759
imp 65 14122
all 14123
= 13912 48
ind 65
= 13918 1
* 0 5
= 1 14128
spec 49 1 1397
refl 48
law 14131
subst 14129 48 0 14130 14132
subst 14127 0 48 14133 13923
mp 14125 14126 14134
= 13953 1
= 13950 1
+ 64 5
* 6 17
= 1 14139
spec 62 1 1397
spec 61 5 14141
refl 11759
law 14143
subst 14140 11759 14138 14142 14144
= 13950 42
refl 13948
law 14147
subst 14146 59 64 1397 14148
subst 14137 14138 11759 14145 14149
subst 14136 13948 11759 14150 13956
intro 14151
gen 14152
mp 14124 14135 14153
gen 14154
mp 67 14121 14155
intro 14156
* 6 193
+ 13906 193
= 14158 14159
imp 61 14160
all 14161
+ 13912 0
= 11900 14163
ind 61
= 11904 1
+ 13918 0
= 1 14167
add0 13912
law 14169
refl 14163
law 14171
subst 14168 14163 13912 14170 14172
subst 10278 13912 14163 14173 13926
subst 14166 0 14163 14174 11908
mp 14164 14165 14175
* 168 6
= 14177 1
+ 8973 168
= 14179 1
+ 60 6
+ 69 5
+ 14182 168
= 14183 1
+ 60 5
s 14185
+ 14182 17
s 14187
= 14188 1
+ 13948 1
s 14190
+ 13950 5
s 14192
= 14193 1
+ 13948 193
+ 13950 6
= 14196 13118
refl 14195
law 14198
subst 14197 13948 13906 13959 14199
= 1 14196
addS 13948 1
law 14202
subst 14201 14195 14191 14203 14199
subst 14194 14195 14159 14200 14204
= 14188 193
+ 14182 1
+ 13964 5
= 14207 14208
+ 776 1
+ 14076 5
= 14210 14211
all 14212
spec 29 59 1397
spec 14213 1 14214
spec 14209 5 14215
refl 14186
law 14217
subst 14206 14185 14190 14216 14218
subst 14189 14191 14159 14205 14219
addS 60 5
law 14221
subst 14184 14186 14159 14220 14222
= 14179 13122
subst 14224 58 60 1397 12028
subst 14180 14181 14159 14223 14225
mulS 6 1
law 14227
subst 14178 12026 14159 14226 14228
intro 14229
gen 14230
mp 14162 14176 14231
gen 14232
mp 63 14157 14233
intro 14234
* 51 193
= 14236 193
imp 56 14237
all 14238
= 10804 0
ind 56
mp 14240 14241 10884
* 51 6
= 14243 1
+ 55 51
+ 342 51
= 14246 1
+ 55 0
s 14248
+ 342 0
s 14250
= 14251 1
s 55
= 343 193
refl 14253
law 14255
subst 14254 55 1 1397 14256
= 14251 193
add0 55
law 14259
refl 14249
law 14261
subst 14258 14248 55 14260 14262
subst 14252 14253 193 14257 14263
addS 55 0
law 14265
subst 14247 14249 193 14264 14266
mulS 51 1
law 14268
subst 14244 14245 193 14267 14269
intro 14270
gen 14271
mp 14239 14242 14272
mp 57 14235 14273
intro 14274
= 6132 1
+ 13912 1
+ 13918 5
= 14278 1
= 14278 13
refl 14277
law 14281
subst 14280 13912 0 13923 14282
subst 14279 2 1 13892 14283
mulS 1 0
law 14285
subst 14276 14277 1 14284 14286
gen 14287
mp 54 14275 14288
intro 14289
* 0 193
= 14291 0
imp 49 14292
all 14293
* 0 0
= 14295 0
ind 49
mul0 0
law 14298
mp 14296 14297 14299
* 0 6
= 14301 1
+ 48 0
+ 14128 0
= 14304 1
add0 48
law 14306
subst 14305 48 0 1397 14307
mulS 0 1
law 14309
subst 14302 14303 0 14308 14310
intro 14311
gen 14312
mp 14294 14300 14313
mp 50 14290 14314
intro 14315
= 113 25
imp 14317 11055
= 128 8
= 127 5
imp 14319 14320
all 14321
spec 40 17 1397
spec 14322 5 14323
spec 14318 1 14324
= 135 1
= 13178 1
spec 14 5 8744
subst 14327 13 8 14328 1397
subst 14326 42 8 14329 13214
mp 36 14325 14330
intro 14331
gen 14332
gen 14333
gen 14334
mp 47 14316 14335
intro 14336
+ 17 193
= 14338 13116
imp 14339 37
imp 38 14340
all 14341
= 8718 8748
imp 14343 104
ind 38
subst 13873 8748 1 8752 1397
subst 1861 8718 1 14346 13135
intro 14347
mp 14344 14345 14348
= 13173 9
inj 25 8
law 14351
+ 112 6
= 14353 1
subst 14354 13116 9 14110 1397
= 1 14353
addS 17 1
law 14357
refl 14338
law 14359
subst 14356 14338 13173 14358 14360
subst 13176 14338 9 14355 14361
mp 14350 14352 14362
mp 36 1397 14363
intro 14364
intro 14365
gen 14366
mp 14342 14349 14367
gen 14368
gen 14369
mp 41 14337 14370
intro 14371
+ 112 18
= 14373 1
+ 2044 5
= 14375 1
+ 6090 1
+ 17 112
+ 14378 1
= 14379 6827
spec 6038 17 6039
spec 14380 1 14381
= 14375 13
spec 4544 5 4545
refl 19
law 14385
subst 14383 18 6090 14384 14386
subst 14376 14377 31 14382 14387
= 1 14375
+ 2044 1
= 14390 6826
spec 6851 5 6852
spec 14391 1 14392
subst 14389 19 20 14393 14386
subst 14374 19 31 14388 14394
gen 14395
gen 14396
gen 14397
mp 35 14372 14398
intro 14399
+ 17 13
+ 135 17
= 1 14402
spec 6851 1 6852
spec 6037 5 14404
refl 26
law 14406
subst 14403 26 14401 14405 14407
= 14373 113
refl 20
law 14410
subst 14409 8 13 6339 14411
subst 14374 14401 26 14408 14412
subst 14376 20 26 14413 14393
gen 14414
gen 14415
gen 14416
mp 30 14400 14417
intro 14418
+ 18 193
+ 17 13116
= 14420 14421
imp 21 14422
all 14423
+ 8 0
+ 5 8748
= 14425 14426
ind 21
+ 18 0
= 14429 1
= 18 25
= 1 8718
refl 8748
law 14433
subst 14432 8748 1 8752 14434
refl 8
law 14436
subst 14431 1 8748 14435 14437
add0 8
law 14439
subst 14430 8 14426 14438 14440
mp 14427 14428 14441
+ 2044 6
= 14443 1
s 19
s 14375
= 14446 1
s 20
s 14373
= 14449 1
+ 17 9
+ 112 14061
= 14452 113
= 1 13130
subst 14454 13116 9 14110 13146
refl 14451
law 14456
subst 14453 9 13116 14455 14457
= 1 14452
addS 17 8
law 14460
subst 14459 14451 14448 14461 14457
subst 14450 14451 14421 14458 14462
= 14446 193
refl 14445
law 14465
subst 14464 19 20 1397 14466
subst 14447 14448 14421 14463 14467
addS 18 1
law 14469
subst 14444 14445 14421 14468 14470
intro 14471
gen 14472
mp 14424 14442 14473
gen 14474
gen 14475
mp 24 14419 14476
intro 14477
= 13116 8689
imp 14 14479
all 14480
= 8748 2
ind 14
+ 0 5
= 1 14484
refl 2
law 14486
subst 14485 2 1 13892 14487
subst 13871 1 2 14488 8752
mp 14482 14483 14489
= 14061 1
s 13
= 1 8692
spec 11 1 1397
spec 10 5 14494
subst 14493 8689 14492 14495 8764
= 14061 193
refl 9
law 14498
subst 14497 8 13 1397 14499
subst 14491 14492 8689 14496 14500
subst 13131 9 8689 14501 14110
intro 14502
gen 14503
mp 14481 14490 14504
gen 14505
mp 16 14478 14506
intro 14507
+ 6 193
s 13116
= 14509 14510
imp 10 14511
all 14512
+ 193 0
= 14514 8749
ind 10
+ 6 0
= 14517 1
subst 13067 1 8748 14435 13092
add0 193
law 14520
subst 14518 193 8749 14519 14521
mp 14515 14516 14522
+ 168 6
= 14524 1
s 7
s 8695
= 14527 1
s 9
s 14061
= 14530 193
refl 14529
law 14532
subst 14531 9 13116 14455 14533
= 14527 193
refl 14526
law 14536
subst 14535 7 9 1397 14537
subst 14528 14529 14510 14534 14538
addS 6 1
law 14540
subst 14525 14526 14510 14539 14541
intro 14542
gen 14543
mp 14513 14523 14544
gen 14545
mp 12 14508 14546
intro 14547
+ 0 193
= 14549 193
imp 3 14550
all 14551
= 10901 0
ind 3
mp 14553 14554 10903
+ 0 6
= 14556 1
s 2
s 14484
= 14559 193
refl 14558
law 14561
subst 14560 2 1 1397 14562
addS 0 1
law 14564
subst 14557 14558 193 14563 14565
intro 14566
gen 14567
mp 14552 14555 14568
mp 4 14548 14569"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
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
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
