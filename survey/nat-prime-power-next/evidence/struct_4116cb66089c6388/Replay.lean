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
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n7
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n8
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
s 5
+ 91 3
v n5
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 5
= 33 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 90 110
imp 111 7
imp 112 7
imp 42 113
imp 114 7
imp 115 7
all 116
imp 117 7
imp 118 7
all 119
imp 120 7
* 33 3
= 122 11
imp 123 7
all 124
imp 125 7
imp 121 126
all 127
+ 11 3
= 129 5
imp 130 7
all 131
imp 132 7
v n6
= 44 134
imp 135 7
all 136
imp 137 7
v n9
* 11 139
s 140
+ 141 3
= 142 73
imp 143 7
all 144
imp 145 7
+ 78 140
= 13 147
imp 148 7
all 149
imp 150 7
imp 151 7
imp 146 152
imp 153 7
imp 66 154
imp 138 155
all 156
all 157
s 13
* 159 11
s 160
= 92 161
imp 162 7
all 163
imp 164 7
* 3 161
+ 166 5
= 33 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 174 7
imp 158 175
imp 176 7
imp 177 7
imp 42 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
= 33 3
imp 186 187
all 188
imp 189 7
imp 133 190
imp 191 7
imp 192 7
all 193
imp 194 7
imp 128 195
imp 195 128
imp 197 7
imp 196 198
imp 199 7
imp 26 200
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
imp 207 123
imp 927 928
all 929
all 930
= 48 5
imp 932 89
all 933
imp 934 89
imp 935 206
all 936
imp 371 119
imp 927 938
all 939
all 940
= 59 51
imp 942 89
all 943
imp 944 89
= 1 51
imp 945 946
all 947
* 5 599
s 949
+ 950 1
= 951 288
imp 952 89
all 953
imp 954 89
+ 293 949
= 142 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 955 961
imp 962 89
imp 281 963
imp 266 964
all 965
all 966
= 752 249
imp 968 89
all 969
imp 970 89
+ 254 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 971 977
imp 978 89
imp 979 89
imp 967 980
imp 981 89
imp 982 89
imp 262 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 946
all 992
all 993
= 247 5
imp 995 89
all 996
imp 997 89
imp 946 89
= 1 5
imp 999 1000
imp 371 1001
all 1002
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
imp 1000 89
imp 1008 89
imp 999 1009
imp 1010 89
imp 1011 89
imp 371 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1007 1017
imp 998 1018
all 1019
= 5 0
imp 1021 89
imp 207 1022
imp 927 1023
all 1024
all 1025
imp 466 89
imp 998 1027
imp 1028 89
imp 1029 89
imp 371 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1007 1035
imp 998 1036
all 1037
= 341 5
imp 1039 89
all 1040
imp 1041 89
imp 927 1042
imp 345 1043
all 1044
all 1045
all 1046
* 0 0
+ 1048 1
= 1049 0
imp 1050 89
all 1051
imp 1052 89
* 51 51
= 319 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
imp 201 89
imp 1062 219
all 1063
all 1064
s 427
+ 1066 1
* 6 6
= 1067 1068
imp 1069 89
all 1070
imp 1071 89
all 1072
+ 427 1
= 1074 427
imp 1075 89
all 1076
imp 1077 89
imp 1072 89
imp 1078 1079
imp 1080 89
all 1081
= 1074 17
imp 1083 89
all 1084
imp 1085 89
= 184 1068
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1086 1091
imp 1092 89
= 1074 386
imp 1094 89
all 1095
imp 1096 89
s 386
+ 1098 1
= 1099 1068
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1093 1109
all 1110
all 1111
imp 1093 89
all 1113
imp 1114 89
all 1115
= 5 51
imp 1117 89
imp 202 1007
imp 1118 1119
imp 927 1120
all 1121
all 1122
= 247 17
imp 1124 89
all 1125
imp 1126 89
imp 201 1007
imp 1127 1128
imp 927 1129
all 1130
all 1131
= 649 127
imp 1133 89
all 1134
imp 1135 89
s 161
+ 1137 1
= 1138 163
imp 1139 89
all 1140
imp 1141 89
imp 123 1142
imp 328 1143
imp 1136 1144
all 1145
all 1146
all 1147
all 1148
= 7 427
imp 1150 89
all 1151
imp 1152 89
imp 998 1153
all 1154
imp 1093 466
imp 1127 1156
all 1157
all 1158
all 1156
imp 998 1160
all 1161
* 17 17
+ 1163 1
= 1164 127
imp 1165 89
all 1166
imp 1167 89
= 1074 127
imp 1169 89
all 1170
imp 1171 89
= 752 1068
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1172 1177
imp 1178 89
imp 1179 123
imp 1168 1180
all 1181
all 1182
all 1183
all 1180
imp 371 89
imp 1185 1186
imp 998 1187
all 1188
imp 1189 89
imp 998 1190
imp 1191 89
imp 1006 1192
imp 1192 1006
imp 1194 89
imp 1193 1195
imp 1196 89
all 1197
imp 503 89
imp 219 1199
imp 998 1200
all 1201
= 1 17
imp 999 1203
imp 503 1204
all 1205
imp 1206 89
imp 1127 1207
imp 1208 89
imp 1202 1209
imp 1090 1210
imp 1127 1211
all 1212
all 1213
= 247 246
imp 1215 89
all 1216
imp 1217 89
= 59 246
imp 1219 89
all 1220
imp 1221 89
= 1 246
imp 999 1223
imp 1222 1224
all 1225
imp 1226 89
imp 1218 1227
imp 1228 89
imp 1006 1186
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 999 1234
all 1235
imp 927 119
imp 119 927
imp 1238 89
imp 1237 1239
imp 1240 89
imp 1006 1241
imp 1209 1242
all 1243
all 1244
imp 231 89
all 1246
imp 1247 89
imp 1248 206
all 1249
imp 371 371
imp 102 1251
all 1252
imp 1253 89
imp 92 1254
imp 1255 89
imp 1256 89
imp 102 1257
imp 1258 89
all 1259
+ 69 1
= 1261 127
imp 1262 89
imp 510 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 332 1271
all 1272
all 1273
= 17 0
= 1 127
imp 1275 1276
+ 341 5
= 1278 142
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 510 1283
imp 1284 89
imp 580 1285
imp 1286 89
imp 1277 1287
imp 1288 89
imp 1265 1289
all 1290
all 1291
all 1292
all 1293
imp 1021 1203
+ 70 5
= 1296 127
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 466 1301
imp 1302 89
imp 328 1303
imp 1304 89
imp 1295 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
all 1310
all 1311
imp 503 371
imp 584 1313
all 1314
imp 1315 89
imp 371 1316
imp 1317 89
imp 1318 89
imp 503 1319
imp 1320 89
imp 584 371
imp 503 1322
all 1323
imp 1324 89
imp 503 1325
imp 1326 89
imp 1327 89
imp 371 1328
imp 1329 89
imp 1321 1330
all 1331
all 1332
all 1333
= 341 18
imp 1335 89
all 1336
imp 1337 89
imp 1338 1042
imp 345 1339
all 1340
all 1341
all 1342
imp 1338 345
imp 1042 1344
all 1345
all 1346
all 1347
+ 17 163
+ 0 341
= 1349 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 927
all 1358
all 1359
* 282 5
+ 142 1361
* 282 1
+ 127 1363
= 1362 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
+ 127 1361
+ 17 1363
= 1372 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
= 1362 1373
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1380 1387
imp 1371 1388
all 1389
all 1390
all 1391
all 1392
* 142 5
+ 127 1394
* 142 1
+ 17 1396
= 1395 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
+ 17 1394
+ 127 1396
= 1405 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1404 1413
all 1414
all 1415
all 1416
= 1396 127
imp 1418 89
all 1419
imp 1420 89
imp 1404 1380
imp 1421 1422
all 1423
all 1424
all 1425
all 1426
imp 927 1357
all 1428
all 1429
imp 455 371
imp 584 1431
all 1432
imp 1433 89
imp 584 1434
imp 1435 89
imp 1436 89
imp 503 1437
imp 1438 89
imp 503 1431
all 1440
imp 1441 89
imp 584 1442
imp 1443 89
imp 1444 89
imp 371 1445
imp 1446 89
imp 1439 1447
imp 1371 1448
all 1449
all 1450
all 1451
all 1452
imp 1275 1021
= 7 142
imp 1455 89
all 1456
imp 1457 89
+ 436 1
= 1459 142
imp 1460 89
imp 1458 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 580 1466
imp 1467 89
imp 1454 1468
imp 1469 89
imp 1265 1470
all 1471
all 1472
all 1473
all 1474
imp 1021 206
imp 328 1268
imp 1477 89
imp 1476 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
all 1483
all 1484
= 752 282
imp 1486 89
all 1487
imp 1488 89
* 142 127
+ 1490 17
= 1491 282
imp 1492 89
imp 1489 1493
imp 1494 89
= 7 282
imp 1496 89
all 1497
imp 1498 89
+ 1394 1
= 1500 282
imp 1501 89
imp 1499 1502
imp 1503 89
= 127 5
= 17 1
imp 1506 89
imp 1505 1507
imp 1508 89
imp 1504 1509
imp 1495 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
imp 1289 1265
imp 1470 1518
imp 580 1519
all 1520
all 1521
all 1522
all 1523
imp 1289 1262
imp 1470 1525
all 1526
all 1527
all 1528
all 1529
+ 142 341
= 1349 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1307 1538
all 1539
all 1540
all 1541
= 127 0
= 5 17
imp 1543 1544
= 184 142
imp 1546 89
all 1547
imp 1548 89
+ 1396 17
= 1550 127
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 447 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 455 1322
all 1562
imp 1563 89
imp 503 1564
imp 1565 89
imp 1566 89
imp 584 1567
imp 1568 89
imp 1447 1569
imp 1561 1570
all 1571
all 1572
all 1573
all 1574
imp 1321 89
all 1576
imp 1577 89
imp 462 1578
all 1579
all 1580
all 1581
all 1578
all 1583
* 436 1
= 1585 163
imp 1586 89
all 1587
imp 1588 89
imp 927 1589
all 1590
all 1591
all 1592
imp 1275 89
imp 1589 927
imp 1594 1595
all 1596
all 1597
all 1598
= 341 282
imp 1600 89
all 1601
imp 1602 89
= 341 142
imp 1604 89
all 1605
imp 1606 89
= 59 599
imp 1608 89
all 1609
imp 1610 89
imp 455 584
imp 1611 1612
all 1613
imp 1614 89
imp 1607 1615
imp 1616 89
imp 1617 89
imp 1603 1618
imp 1619 89
* 17 282
= 59 1621
imp 1622 89
all 1623
imp 1624 89
* 17 142
= 59 1626
imp 1627 89
all 1628
imp 1629 89
* 17 127
= 59 1631
imp 1632 89
all 1633
imp 1634 89
imp 1630 1635
imp 1625 1636
imp 1620 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1238
all 1644
imp 371 946
imp 503 1646
all 1647
= 55 17
imp 1649 89
all 1650
imp 1651 89
imp 371 945
imp 503 1653
all 1654
imp 1655 89
imp 97 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1648 1661
all 1662
all 1663
imp 503 946
imp 371 1665
all 1666
= 59 436
imp 1668 89
all 1669
imp 1670 89
imp 1671 503
imp 503 1671
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1667 1676
all 1677
all 1678
all 1679
imp 584 946
imp 371 1681
all 1682
imp 1671 371
imp 371 1671
imp 1685 89
imp 1684 1686
imp 1687 89
imp 1683 1688
all 1689
all 1690
all 1691
= 247 127
imp 1693 89
all 1694
imp 1695 89
imp 999 1276
imp 584 1697
all 1698
imp 1699 89
imp 1696 1700
imp 1701 89
imp 345 89
imp 1703 1042
imp 349 1704
imp 1704 349
imp 1706 89
imp 1705 1707
imp 1708 89
imp 1702 1709
all 1710
all 1711
all 1712
= 752 889
imp 1714 89
all 1715
imp 1716 89
+ 894 127
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
imp 883 1726
imp 1727 89
imp 1728 89
imp 262 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
= 184 606
imp 1738 89
all 1739
imp 1740 89
* 5 777
s 1742
+ 1743 1
= 1744 288
imp 1745 89
all 1746
imp 1747 89
+ 293 1742
= 142 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1748 1754
imp 1755 89
imp 281 1756
imp 1741 1757
all 1758
all 1759
* 650 5
s 1761
= 752 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 127
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1760 1776
imp 1777 89
imp 1778 89
imp 262 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
* 1 127
= 5 1788
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1737 1795
all 1796
all 1797
all 1798
= 649 1762
imp 1800 89
all 1801
imp 1802 89
+ 1767 142
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1803 1809
imp 1810 89
imp 1811 89
imp 1760 1812
imp 1813 89
imp 1814 89
imp 262 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1787 119
imp 1823 1824
all 1825
all 1826
all 1827
all 1828
s 606
= 184 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 1757
all 1835
all 1836
s 650
* 1838 5
s 1839
= 752 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 127
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1837 1854
imp 1855 89
imp 1856 89
imp 262 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
* 5 127
= 1 1866
imp 1865 1867
imp 1823 1868
all 1869
all 1870
all 1871
all 1872
= 1396 5
imp 1874 89
all 1875
imp 1876 89
imp 1877 1421
imp 875 1878
all 1879
all 1880
imp 1209 1881
all 1882
all 1883
v n10
* 5 1885
s 1886
+ 1887 1
= 1888 288
imp 1889 89
all 1890
imp 1891 89
+ 293 1886
= 142 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 281 1900
imp 770 1901
all 1902
all 1903
imp 1904 864
imp 1905 89
imp 1906 89
imp 262 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 127 1
imp 1915 1916
all 1917
imp 1918 89
imp 451 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 927 1924
imp 1787 1925
all 1926
all 1927
all 1928
imp 1006 1929
all 1930
* 5 810
s 1932
+ 1933 1
= 1934 288
imp 1935 89
all 1936
imp 1937 89
+ 293 1932
= 142 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 281 1946
imp 770 1947
all 1948
all 1949
imp 1950 864
imp 1951 89
imp 1952 89
imp 262 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
+ 777 599
= 184 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 1947
all 1967
all 1968
* 282 127
s 1970
+ 1971 1
+ 599 142
s 1973
* 1974 5
s 1975
= 1972 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1970
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1969 1990
imp 1991 89
imp 1992 89
imp 262 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1961 2001
all 2002
all 2003
imp 875 2004
all 2005
all 2006
all 2007
= 184 777
imp 2009 89
all 2010
imp 2011 89
imp 2012 1947
all 2013
all 2014
* 876 5
s 2016
= 649 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 142
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
imp 2030 89
imp 2015 2031
imp 2032 89
imp 2033 89
imp 262 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1741 1947
all 2043
all 2044
imp 2045 1776
imp 2046 89
imp 2047 89
imp 262 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 927
imp 2042 2057
imp 147 2058
all 2059
all 2060
all 2061
all 2062
all 2063
imp 1961 1506
all 2065
imp 2066 89
imp 367 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 1787 927
all 2073
imp 2072 2074
imp 2074 2072
hyp
imp 1787 89
all 2078
imp 1961 89
all 2080
imp 2081 89
spec 922 17 2077
spec 2082 5 2083
= 752 2017
imp 2085 89
all 2086
imp 2087 89
+ 2022 127
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2088 2094
imp 2095 89
imp 2096 89
imp 2015 2097
imp 2098 89
imp 2099 89
imp 262 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
= 8 282
imp 2109 89
all 2110
imp 2111 89
v n11
* 5 2113
s 2114
+ 2115 1
= 2116 288
imp 2117 89
all 2118
imp 2119 89
+ 293 2114
= 142 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2120 2126
imp 2127 89
imp 281 2128
imp 770 2129
all 2130
all 2131
imp 2132 864
imp 2133 89
imp 2134 89
imp 262 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 142 1
imp 2143 2144
all 2145
imp 2146 89
imp 2112 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 1042 2152
imp 2108 2153
= 184 810
imp 2155 89
all 2156
imp 2157 89
imp 2158 1901
all 2159
all 2160
* 1830 5
s 2162
= 752 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 127
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
imp 2161 2177
imp 2178 89
imp 2179 89
imp 262 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
= 8 599
imp 2189 89
all 2190
imp 2191 89
v n12
* 5 2193
s 2194
+ 2195 1
= 2196 288
imp 2197 89
all 2198
imp 2199 89
+ 293 2194
= 142 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 281 2208
imp 770 2209
all 2210
all 2211
imp 2212 864
imp 2213 89
imp 2214 89
imp 262 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 1916
all 2224
imp 2225 89
imp 2192 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 927 2231
imp 2188 2232
all 2233
imp 1741 2129
all 2235
all 2236
imp 2237 1776
imp 2238 89
imp 2239 89
imp 262 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
v n13
* 5 2249
s 2250
+ 2251 1
= 2252 288
imp 2253 89
all 2254
imp 2255 89
+ 293 2250
= 142 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 281 2264
imp 770 2265
all 2266
all 2267
imp 2268 864
imp 2269 89
imp 2270 89
imp 262 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 1916
all 2280
imp 2281 89
imp 451 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 927 2287
imp 2248 2288
all 2289
all 2290
= 247 142
imp 2292 89
all 2293
imp 2294 89
= 1 142
imp 999 2296
imp 455 2297
all 2298
imp 2299 89
imp 2295 2300
imp 2301 89
spec 1930 127 2077
mp 2302 2303 2077
spec 2291 17 2304
spec 2234 5 2305
spec 2154 1 2306
mp 1787 2307 2077
imp 2108 1042
spec 2309 1 2077
mp 1787 2310 2077
mp 927 2308 2311
mp 1924 2077 2312
intro 2313
gen 2314
mp 2079 2084 2315
intro 2316
dne 2317
intro 2318
mp 2076 2077 2319
imp 1915 89
all 2321
imp 2143 89
all 2323
imp 2324 89
spec 922 142 2077
spec 2325 1 2326
imp 2248 2144
spec 2328 1 2077
mp 1915 2329 2077
refl 127
law 2331
subst 2296 127 1 2330 2332
+ 650 1
= 2334 2163
imp 2335 89
all 2336
imp 2337 89
+ 2168 282
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2346 89
imp 2161 2347
imp 2348 89
imp 2349 89
imp 262 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
= 25 282
imp 2359 89
all 2360
imp 2361 89
= 128 599
imp 2363 89
all 2364
imp 2365 89
imp 2237 1812
imp 2367 89
imp 2368 89
imp 262 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
= 184 1885
imp 2378 89
all 2379
imp 2380 89
imp 2381 2129
all 2382
all 2383
s 777
* 2385 5
s 2386
= 752 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 127
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 2400 89
imp 2384 2401
imp 2402 89
imp 2403 89
imp 262 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 927
imp 2377 2413
imp 2366 2414
= 143 606
imp 2416 89
all 2417
imp 2418 89
imp 2012 2209
all 2420
all 2421
imp 2422 2031
imp 2423 89
imp 2424 89
imp 262 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 184 2113
imp 2434 89
all 2435
imp 2436 89
imp 2437 2209
all 2438
all 2439
s 810
* 2441 5
s 2442
= 752 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 127
= 17 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
imp 2456 89
imp 2440 2457
imp 2458 89
imp 2459 89
imp 262 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 927
imp 2433 2469
imp 2419 2470
all 2471
+ 282 1
= 2473 127
imp 2474 89
all 2475
imp 2476 89
imp 2158 2265
all 2478
all 2479
= 649 2163
imp 2481 89
all 2482
imp 2483 89
+ 2168 142
= 17 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 2492 89
imp 2480 2493
imp 2494 89
imp 2495 89
imp 262 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 1741 2265
all 2505
all 2506
imp 2507 1776
imp 2508 89
imp 2509 89
imp 262 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 927
imp 2504 2519
imp 2477 2520
all 2521
all 2522
v n14
* 5 2524
s 2525
+ 2526 1
= 2527 288
imp 2528 89
all 2529
imp 2530 89
+ 293 2525
= 142 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 281 2539
imp 2012 2540
all 2541
all 2542
imp 2543 2031
imp 2544 89
imp 2545 89
imp 262 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 1741 2540
all 2555
all 2556
imp 2557 1776
imp 2558 89
imp 2559 89
imp 262 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 927
imp 2554 2569
imp 147 2570
all 2571
all 2572
all 2573
spec 2063 282 2077
spec 2574 5 2575
spec 2523 142 2576
spec 2472 1 2577
spec 2415 17 2578
mp 2362 2579 2077
mp 1915 2580 2077
mp 2358 2581 2077
subst 584 1 127 2333 2582
mp 1421 2077 2583
intro 2584
gen 2585
mp 2322 2327 2586
intro 2587
dne 2588
intro 2589
mp 1918 2077 2077
intro 2591
intro 2592
mp 1920 2077 2593
intro 2594
dne 2595
mp 1918 2590 2596
intro 2597
mp 451 2077 2077
intro 2599
intro 2600
mp 1920 2077 2601
intro 2602
dne 2603
mp 451 2598 2604
intro 2605
mp 1921 2606 2077
mp 345 2077 2607
intro 2608
gen 2609
mp 1923 2077 2610
intro 2611
dne 2612
intro 2613
gen 2614
intro 2615
mp 2075 2320 2616
intro 2617
intro 2618
gen 2619
gen 2620
gen 2621
intro 2622
imp 2223 89
all 2624
imp 2625 89
spec 922 282 2077
spec 2626 1 2627
= 1363 5
imp 2629 89
all 2630
imp 2631 89
imp 2158 2129
all 2633
all 2634
imp 2635 2347
imp 2636 89
imp 2637 89
imp 262 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
* 599 127
s 2647
+ 2648 1
= 2649 2163
imp 2650 89
all 2651
imp 2652 89
+ 2168 2647
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
imp 2635 2662
imp 2663 89
imp 2664 89
imp 262 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2381 2209
all 2674
all 2675
* 606 142
s 2677
+ 2678 1
= 2679 2387
imp 2680 89
all 2681
imp 2682 89
+ 2392 2677
= 17 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 2691 89
imp 2676 2692
imp 2693 89
imp 2694 89
imp 262 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2676 2401
imp 2704 89
imp 2705 89
imp 262 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
= 1394 1
imp 2714 2715
imp 2703 2716
imp 2437 2265
all 2718
all 2719
= 649 2443
imp 2721 89
all 2722
imp 2723 89
+ 2448 142
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 2732 89
imp 2720 2733
imp 2734 89
imp 2735 89
imp 262 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2720 2457
imp 2745 89
imp 2746 89
imp 262 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 119
imp 2744 2756
all 2757
imp 2557 1812
imp 2759 89
imp 2760 89
imp 262 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2568 119
imp 2769 2770
all 2771
all 2772
spec 1828 599 2077
spec 2773 142 2774
spec 2758 341 2775
spec 2717 17 2776
imp 598 2209
all 2778
all 2779
* 386 5
s 2781
= 2679 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 2677
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2780 2796
imp 2797 89
imp 2798 89
imp 262 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 1741 2209
all 2808
all 2809
imp 2810 1776
imp 2811 89
imp 2812 89
imp 262 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
+ 2113 606
= 184 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 2209
all 2827
all 2828
* 606 127
s 2830
+ 2831 1
+ 810 282
s 2833
* 2834 5
s 2835
= 2832 2836
imp 2837 89
all 2838
imp 2839 89
* 1 2836
+ 2841 2830
= 17 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
imp 2849 89
imp 2829 2850
imp 2851 89
imp 2852 89
imp 262 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2821 2861
+ 2193 599
= 184 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 2265
all 2868
all 2869
* 777 127
s 2871
+ 2872 1
+ 1885 142
s 2874
* 2875 5
s 2876
= 2873 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 2871
= 17 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
imp 2890 89
imp 2870 2891
imp 2892 89
imp 2893 89
imp 262 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2279 2902
all 2903
+ 876 1
= 2905 2387
imp 2906 89
all 2907
imp 2908 89
+ 2392 599
= 17 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 2917 89
imp 2384 2918
imp 2919 89
imp 2920 89
imp 262 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 770 2540
all 2930
all 2931
imp 2932 864
imp 2933 89
imp 2934 89
imp 262 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
+ 2249 599
= 184 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 2540
all 2949
all 2950
+ 2113 142
s 2952
* 2953 5
s 2954
= 1972 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 1970
= 17 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
imp 2968 89
imp 2951 2969
imp 2970 89
imp 2971 89
imp 262 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2943 2980
all 2981
all 2982
imp 2468 2983
v n15
* 5 2985
s 2986
+ 2987 1
= 2988 288
imp 2989 89
all 2990
imp 2991 89
+ 293 2986
= 142 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2992 2998
imp 2999 89
imp 281 3000
imp 770 3001
all 3002
all 3003
imp 3004 864
imp 3005 89
imp 3006 89
imp 262 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 1966 3001
all 3016
all 3017
imp 3018 1990
imp 3019 89
imp 3020 89
imp 262 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3015 3029
all 3030
all 3031
imp 2279 3032
all 3033
spec 2007 599 2077
spec 3034 282 3035
spec 2984 127 3036
mp 2929 3037 2077
spec 2904 5 3038
spec 2862 1 3039
mp 2143 3040 2077
subst 2807 562 142 2077 3041
mp 2673 2777 3042
mp 2646 3043 2077
= 341 341
= 1396 1394
imp 3046 89
spec 3047 1 2077
refl 341
law 3049
mp 3045 3048 3050
intro 3051
subst 2632 341 17 3044 3052
mp 1421 2077 3053
intro 3054
gen 3055
mp 2324 2628 3056
intro 3057
dne 3058
mp 345 2077 3059
intro 3060
gen 3061
mp 146 2077 3062
intro 3063
dne 3064
intro 3065
intro 3066
intro 3067
gen 3068
gen 3069
gen 3070
gen 3071
gen 3072
mp 2064 2623 3073
intro 3074
imp 880 1947
all 3076
all 3077
imp 3078 1726
imp 3079 89
imp 3080 89
imp 262 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
+ 777 876
= 184 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 1947
all 3095
all 3096
+ 599 648
s 3098
* 3099 5
s 3100
= 1972 3101
imp 3102 89
all 3103
imp 3104 89
* 1 3101
+ 3106 1970
= 17 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
imp 3114 89
imp 3097 3115
imp 3116 89
imp 3117 89
imp 262 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3089 3126
all 3127
imp 2003 3128
all 3129
imp 266 1757
all 3131
all 3132
imp 3133 980
imp 3134 89
imp 3135 89
imp 262 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
+ 606 0
= 184 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 1757
all 3150
all 3151
s 1490
+ 3153 1
+ 282 0
s 3155
* 3156 5
s 3157
= 3154 3158
imp 3159 89
all 3160
imp 3161 89
* 1 3158
+ 3163 1490
= 17 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3162 3169
imp 3170 89
imp 3171 89
imp 3152 3172
imp 3173 89
imp 3174 89
imp 262 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3144 3183
all 3184
ind 2003
+ 777 0
= 184 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 1947
all 3192
all 3193
+ 599 0
s 3195
* 3196 5
s 3197
= 752 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
imp 3211 89
imp 3194 3212
imp 3213 89
imp 3214 89
imp 262 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 1 69
= 70 17
imp 266 1947
all 3226
all 3227
imp 3228 980
imp 3229 89
imp 3230 89
imp 262 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 946
spec 993 127 2077
spec 3240 1 3241
mp 3144 3242 2077
refl 1
law 3244
subst 1000 1 51 3243 3245
spec 53 5 2077
subst 3225 51 1 3246 3247
refl 59
law 3249
subst 3224 59 5 3248 3250
imp 598 1947
all 3252
all 3253
= 2334 2782
imp 3255 89
all 3256
imp 3257 89
+ 2787 282
= 17 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3258 3264
imp 3265 89
imp 3266 89
imp 3254 3267
imp 3268 89
imp 3269 89
imp 262 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
+ 17 0
+ 127 0
= 1 3280
add0 17
law 3282
refl 3279
law 3284
subst 3281 3279 17 3283 3285
subst 3278 17 3279 3286 2077
subst 3223 5 59 3251 3287
intro 3288
gen 3289
mp 3185 3186 3290
imp 1741 1901
all 3292
all 3293
imp 3294 1776
imp 3295 89
imp 3296 89
imp 262 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
* 1 282
= 5 3306
imp 3307 89
imp 3305 3308
imp 3309 89
imp 3310 89
all 3311
imp 1834 1901
all 3313
all 3314
imp 3315 1854
imp 3316 89
imp 3317 89
imp 262 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 2012 2129
all 3327
all 3328
imp 3329 2097
imp 3330 89
imp 3331 89
imp 262 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
* 1 599
= 5 3341
imp 3342 89
imp 3340 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3326 3348
imp 880 2129
all 3350
all 3351
imp 3352 1726
imp 3353 89
imp 3354 89
imp 262 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
* 1 606
= 5 3364
imp 3365 89
imp 2821 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3363 3371
all 3372
spec 1798 142 2077
spec 3373 5 3374
spec 3349 1 3375
mp 3089 3376 2077
+ 810 1830
= 184 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 1901
all 3383
all 3384
* 599 142
s 3386
+ 3387 1
+ 606 650
s 3389
* 3390 5
s 3391
= 3388 3392
imp 3393 89
all 3394
imp 3395 89
* 1 3392
+ 3397 3386
= 17 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
imp 3405 89
imp 3385 3406
imp 3407 89
imp 3408 89
imp 262 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
+ 1885 2385
= 184 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 2129
all 3423
all 3424
s 3090
* 3426 5
s 3427
= 752 3428
imp 3429 89
all 3430
imp 3431 89
* 1 3428
+ 3433 127
= 17 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
imp 3441 89
imp 3425 3442
imp 3443 89
imp 3444 89
imp 262 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
* 341 282
* 1394 599
= 3455 1
* 127 3306
* 142 949
= 3458 1396
refl 5
law 3460
subst 1203 5 3306 2077 3461
refl 3457
law 3463
subst 3459 3306 5 3462 3464
* 1 884
= 1 3458
= 3458 1
* 1788 282
* 5 142
* 3470 1
* 5 1396
= 3471 3472
spec 86 1 2077
spec 85 127 3474
spec 3473 282 3475
= 3455 3341
* 1 142
= 1396 3478
spec 66 127 2077
spec 3479 1 3480
refl 3454
law 3482
subst 3477 341 1788 3481 3483
= 1 3455
* 1394 1
* 142 59
= 3486 3487
* 1361 1
* 282 59
= 3489 3490
all 3491
spec 86 127 2077
spec 3492 1 3493
spec 3488 282 3494
subst 3485 3454 3457 3495 3483
subst 3468 3454 3469 3484 3496
subst 3468 3469 3466 3476 3497
subst 3467 3457 3466 3498 3464
subst 3456 3469 3466 3476 3484
subst 3456 3466 3457 3499 3500
subst 3456 3457 163 3465 3501
imp 598 2129
all 3503
all 3504
* 2677 810
s 3506
+ 3507 1
= 3508 2782
imp 3509 89
all 3510
imp 3511 89
+ 2787 3506
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 89
imp 3505 3521
imp 3522 89
imp 3523 89
imp 262 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
s 148
+ 142 183
+ 282 127
s 3535
= 3536 1
+ 17 142
+ 51 3538
+ 282 386
= 1 3540
= 3540 1
+ 51 17
+ 142 3543
+ 51 127
+ 282 3545
= 3546 1
+ 51 148
+ 51 3535
= 3549 319
+ 1 282
= 2473 3551
spec 15 142 2077
spec 3552 17 3553
refl 3548
law 3555
subst 3550 148 3538 3554 3556
+ 282 319
+ 51 2473
= 3558 3559
+ 599 8
+ 599 1
+ 5 3562
= 3561 3563
all 3564
spec 34 142 2077
spec 3565 51 3566
spec 3560 17 3567
subst 3547 3548 3539 3557 3568
= 3540 2473
= 386 1
+ 17 51
+ 1 127
= 128 3573
spec 15 17 2077
spec 3574 51 3575
+ 127 51
= 1 3577
= 3577 1
s 3279
s 3280
= 3581 208
refl 3580
law 3583
subst 3582 3279 17 3283 3584
addS 17 0
law 3586
subst 3579 3580 183 3585 3587
refl 3572
law 3589
subst 3578 3572 183 3588 3590
subst 3571 3572 3543 3576 3591
refl 3534
law 3593
subst 3570 183 3543 3592 3594
subst 3542 3544 3539 3569 3595
subst 3541 3534 3539 3596 3594
+ 3538 51
+ 127 282
+ 3599 51
= 3600 1
+ 51 142
+ 17 3602
+ 127 319
+ 51 128
= 3604 3605
+ 142 8
+ 5 143
= 3607 3608
all 3609
spec 34 17 2077
spec 3610 51 3611
spec 3606 142 3612
+ 142 51
+ 17 3614
+ 282 51
+ 127 3616
= 3617 128
spec 3552 51 3553
refl 3615
law 3620
subst 3618 3614 3602 3619 3621
+ 3599 1
+ 127 2473
= 3623 3624
+ 142 5
+ 3626 1
= 3627 3607
all 3628
spec 23 17 2077
spec 3629 142 3630
spec 3625 51 3631
subst 3601 3615 3603 3622 3632
subst 3601 3603 3539 3613 3633
s 3538
= 1 3600
+ 3538 0
s 3637
+ 3599 0
s 3639
= 3640 208
add0 3538
law 3642
refl 3638
law 3644
subst 3641 3637 3538 3643 3645
addS 3538 0
law 3647
subst 3601 3638 3635 3646 3648
refl 3598
law 3650
subst 3636 3598 3635 3649 3651
= 3536 208
refl 3533
law 3654
subst 3653 148 3538 3554 3655
subst 3537 3635 3598 3652 3656
subst 3537 3598 3539 3634 3657
subst 3537 3539 3534 3597 3658
+ 810 606
= 184 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 1901
all 3665
all 3666
+ 606 282
s 3668
* 3669 5
s 3670
= 2649 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 2647
= 17 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
imp 3684 89
imp 3667 3685
imp 3686 89
imp 3687 89
imp 262 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
+ 1885 777
= 184 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 2129
all 3702
all 3703
s 1962
* 3705 5
s 3706
= 752 3707
imp 3708 89
all 3709
imp 3710 89
* 1 3707
+ 3712 127
= 17 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3711 3718
imp 3719 89
imp 3720 89
imp 3704 3721
imp 3722 89
imp 3723 89
imp 262 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
s 3697
= 184 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 2129
all 3738
all 3739
* 127 810
s 3741
+ 3742 1
s 3705
* 3744 5
s 3745
= 3743 3746
imp 3747 89
all 3748
imp 3749 89
* 1 3746
+ 3751 3741
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3750 3757
imp 3758 89
imp 3759 89
imp 3740 3760
imp 3761 89
imp 3762 89
imp 262 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3732 3771
imp 880 2209
all 3773
all 3774
* 127 1885
s 3776
+ 3777 1
= 3778 889
imp 3779 89
all 3780
imp 3781 89
+ 894 3776
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
imp 3790 89
imp 3775 3791
imp 3792 89
imp 3793 89
imp 262 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 2223 3802
all 3803
spec 917 282 2077
spec 3804 148 3805
spec 3772 341 3806
= 2832 3707
imp 3808 89
all 3809
imp 3810 89
+ 3712 2830
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3811 3817
imp 3818 89
imp 3819 89
imp 3704 3820
imp 3821 89
imp 3822 89
imp 262 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3340 3831
spec 3832 1 2077
mp 3305 3833 2077
mp 3696 3807 3834
subst 3532 3533 3534 3659 3835
subst 3453 3454 163 3502 3836
intro 3837
mp 3307 2077 2077
intro 3839
intro 3840
mp 3309 2077 3841
intro 3842
dne 3843
mp 3307 3838 3844
intro 3845
mp 3305 2077 2077
intro 3847
intro 3848
mp 3309 2077 3849
intro 3850
dne 3851
mp 3305 3846 3852
intro 3853
mp 3310 3854 2077
mp 3417 2077 3855
intro 3856
gen 3857
mp 3312 3377 3858
intro 3859
dne 3860
intro 3861
gen 3862
intro 3863
gen 3864
mp 3130 3291 3865
intro 3866
gen 3867
gen 3868
gen 3869
mp 2008 3075 3870
intro 3871
= 8 648
imp 3873 89
all 3874
imp 3875 89
imp 3876 1919
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 927 3881
imp 1865 3882
all 3883
all 3884
imp 1928 3885
all 3886
imp 266 860
all 3888
all 3889
imp 3890 980
imp 3891 89
imp 3892 89
imp 262 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 1961 1916
all 3902
imp 3903 89
imp 1248 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 927 3909
imp 3901 3910
all 3911
all 3912
ind 1928
= 2 0
imp 3915 89
all 3916
imp 3917 89
imp 3144 1506
all 3919
imp 3920 89
imp 3918 3921
imp 3922 89
spec 3907 0 2077
spec 112 0 2077
mp 3918 2077 3925
subst 1916 51 1 3246 2077
intro 3927
gen 3928
mp 3920 3926 3929
intro 3930
mp 3923 3924 3931
intro 3932
intro 3933
= 70 51
imp 3935 89
all 3936
imp 3937 89
spec 947 5 2077
imp 3144 946
spec 993 17 2077
spec 3940 1 3941
mp 3901 3942 2077
subst 1042 1 51 3943 2077
mp 3938 3939 3944
mp 1117 3934 3945
intro 3946
intro 3947
gen 3948
gen 3949
mp 3913 3914 3950
imp 1006 1199
imp 3952 89
imp 3953 89
all 3954
spec 1235 5 2077
mp 1118 3956 2077
= 8 650
imp 3958 89
all 3959
imp 3960 89
imp 3961 2147
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
= 1363 127
imp 3967 89
all 3968
imp 455 2296
imp 2296 455
imp 3971 89
imp 3970 3972
= 247 282
imp 3974 89
all 3975
imp 3976 89
= 1 282
imp 999 3978
imp 1611 3979
all 3980
imp 3981 89
imp 3977 3982
imp 3983 89
spec 1244 1 2077
spec 1243 142 3985
mp 1006 3986 2077
mp 3984 3987 2077
mp 3970 2077 2077
intro 3989
intro 3990
mp 3973 3988 3991
intro 3992
dne 3993
= 184 2385
imp 3995 89
all 3996
imp 3997 89
imp 3998 1947
all 3999
all 4000
s 876
* 4002 5
s 4003
= 649 4004
imp 4005 89
all 4006
imp 4007 89
* 1 4004
+ 4009 142
= 17 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
imp 4017 89
imp 4001 4018
imp 4019 89
imp 4020 89
imp 262 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
= 184 2441
imp 4030 89
all 4031
imp 4032 89
imp 4033 1901
all 4034
all 4035
s 1830
* 4037 5
s 4038
= 752 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 127
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 89
imp 4036 4053
imp 4054 89
imp 4055 89
imp 262 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
= 70 599
imp 4065 89
all 4066
imp 4067 89
imp 927 4068
imp 4064 4069
= 341 606
imp 4071 89
all 4072
imp 4073 89
imp 1042 4074
imp 2143 4075
all 4076
spec 1883 1 2077
spec 1882 142 4078
mp 1006 4079 2077
spec 4077 386 4080
spec 4070 5 4081
mp 4029 4082 2077
= 70 142
imp 4084 89
all 4085
imp 4086 89
imp 1877 927
imp 4087 4088
spec 1046 1 2077
spec 1045 17 4090
spec 4089 5 4091
mp 503 4092 2077
mp 345 4093 2077
mp 371 4083 4094
mp 455 3994 4095
subst 584 1 142 4096 2077
= 8 876
imp 4098 89
all 4099
imp 4100 89
= 282 1
imp 2223 4102
all 4103
imp 4104 89
imp 4101 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 2412 89
all 4111
spec 2626 142 2627
= 8 1830
imp 4114 89
all 4115
imp 4116 89
= 599 1
imp 2279 4118
all 4119
imp 4120 89
imp 4117 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
= 8 606
imp 4127 89
all 4128
imp 4129 89
imp 4130 2282
imp 4131 89
imp 4132 89
all 4133
= 8 777
imp 4135 89
all 4136
imp 4137 89
imp 2943 2144
all 4139
imp 4140 89
imp 4138 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 1042 4146
imp 2468 4147
= 184 2193
imp 4149 89
all 4150
imp 4151 89
imp 4152 2265
all 4153
all 4154
s 1885
* 4156 5
s 4157
= 752 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 127
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 4171 89
imp 4155 4172
imp 4173 89
imp 4174 89
imp 262 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
= 8 810
imp 4184 89
all 4185
imp 4186 89
imp 3015 1916
all 4188
imp 4189 89
imp 4187 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 927 4195
imp 4183 4196
all 4197
spec 4198 5 2077
spec 4148 1 4199
mp 2412 4200 2077
= 1363 142
imp 4202 89
all 4203
spec 343 1 2077
= 777 208
imp 4206 89
all 4207
= 606 0
imp 4209 89
spec 213 606 2077
= 0 606
= 319 777
imp 4213 89
all 4214
imp 4215 89
= 0 1
imp 4217 89
imp 332 4218
spec 204 0 2077
spec 4219 606 4220
= 247 777
imp 4222 89
all 4223
imp 4224 89
= 319 246
imp 4226 89
all 4227
imp 4228 89
imp 998 332
imp 4229 4230
imp 123 332
imp 328 4232
all 4233
spec 140 51 2077
spec 4234 246 4235
spec 4231 606 4236
spec 117 51 2077
mp 4229 4237 4238
= 59 810
imp 4240 89
all 4241
imp 4242 89
= 1 777
imp 999 4244
imp 4243 4245
all 4246
imp 4247 89
imp 4225 4248
mp 4225 2077 2077
intro 4250
intro 4251
mp 4249 2077 4252
intro 4253
dne 4254
mp 4225 4239 4255
mp 4216 4221 4256
refl 606
law 4258
subst 4244 606 0 2077 4259
mp 4212 4257 4260
intro 4261
mp 4210 4211 4262
= 163 17
* 163 208
= 4265 235
* 161 208
* 127 208
= 4267 4268
= 161 127
imp 4269 4270
* 1970 208
= 4272 236
= 1970 5
imp 4273 4274
all 4275
spec 244 163 2077
spec 4276 17 4277
spec 4271 1 4278
* 161 1
= 4280 341
* 161 810
= 4282 1
* 2871 5
* 17 777
* 810 142
* 4286 17
= 4287 1
* 599 5
* 606 17
= 4290 1
s 2193
= 184 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 2265
all 4297
all 4298
+ 2385 1
s 4156
* 4301 5
s 4302
= 4300 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 777
= 17 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
imp 4316 89
imp 4299 4317
imp 4318 89
imp 4319 89
imp 262 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
= 2334 4158
imp 4329 89
all 4330
imp 4331 89
+ 4163 282
= 17 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 4340 89
imp 4155 4341
imp 4342 89
imp 4343 89
imp 262 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
= 184 2249
imp 4353 89
all 4354
imp 4355 89
imp 4356 2540
all 4357
all 4358
s 2113
* 4360 5
s 4361
= 2905 4362
imp 4363 89
all 4364
imp 4365 89
* 1 4362
+ 4367 599
= 17 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4366 4373
imp 4374 89
imp 4375 89
imp 4359 4376
imp 4377 89
imp 4378 89
imp 262 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
s 2249
= 184 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 2540
all 4393
all 4394
s 4360
* 4396 5
s 4397
= 752 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 127
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
imp 4411 89
imp 4395 4412
imp 4413 89
imp 4414 89
imp 262 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
= 1 3741
imp 4423 4424
imp 4387 4425
= 184 2524
imp 4427 89
all 4428
imp 4429 89
imp 4430 3001
all 4431
all 4432
* 4292 5
s 4434
= 649 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 142
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
imp 4448 89
imp 4433 4449
imp 4450 89
imp 4451 89
imp 262 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
s 2524
= 184 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 3001
all 4466
all 4467
s 4292
* 4469 5
s 4470
= 752 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 127
= 17 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4484 89
imp 4468 4485
imp 4486 89
imp 4487 89
imp 262 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
= 1 1886
imp 4496 4497
imp 4460 4498
all 4499
v n16
* 5 4501
s 4502
+ 4503 1
= 4504 288
imp 4505 89
all 4506
imp 4507 89
+ 293 4502
= 142 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 281 4516
imp 1741 4517
all 4518
all 4519
imp 4520 1812
imp 4521 89
imp 4522 89
imp 262 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 1834 4517
all 4532
all 4533
imp 4534 1854
imp 4535 89
imp 4536 89
imp 262 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
= 1 2114
imp 4545 4546
imp 4531 4547
all 4548
all 4549
spec 1872 777 2077
spec 4550 606 4551
spec 4500 17 4552
spec 4426 282 4553
mp 4352 4554 2077
mp 4328 4555 2077
subst 4291 282 4285 4556 2077
* 1 17
= 4287 4558
refl 4284
law 4560
subst 4559 2871 599 2077 4561
subst 4288 4289 4285 4557 4562
* 127 777
* 5 4564
= 1 4287
* 4564 5
* 142 810
* 4568 17
= 4569 1
* 127 1742
* 17 810
* 142 4572
= 4573 1
* 1866 777
* 1626 1
* 17 1396
= 4576 4577
* 163 1
* 127 59
= 4579 4580
all 4581
spec 86 5 2077
spec 4582 127 4583
spec 4578 777 4584
* 163 777
* 1 810
= 4282 4587
spec 3479 5 3480
refl 4586
law 4590
subst 4588 163 1866 4589 4591
= 1 4282
* 142 70
= 4280 4594
spec 3492 5 3493
spec 4595 777 4596
subst 4593 4586 4571 4597 4591
subst 4574 4586 4575 4592 4598
subst 4574 4575 4565 4585 4599
* 777 5
* 127 4601
* 810 17
* 142 4603
= 4604 1396
* 810 1
= 4606 4587
spec 66 777 2077
spec 4607 5 4608
refl 4602
law 4610
subst 4605 4601 1742 4609 4611
* 4568 1
* 142 4606
= 4613 4614
spec 3492 777 3493
spec 4615 5 4616
subst 4570 4602 4571 4612 4617
subst 4570 4571 4565 4600 4618
spec 4607 127 4608
subst 4559 2871 4564 4620 4561
subst 4288 4567 4565 4619 4621
subst 4566 4284 4565 4622 4561
subst 4283 4575 4565 4585 4592
subst 4283 4565 4284 4623 4624
subst 4283 4284 4285 4563 4625
subst 4281 777 208 2077 4626
mp 4266 4279 4627
mp 4264 2077 4628
intro 4629
gen 4630
mp 4208 4263 4631
intro 4632
dne 4633
mp 924 4205 4634
intro 4635
mp 345 2077 4636
intro 4637
gen 4638
mp 4204 2077 4639
intro 4640
dne 4641
mp 927 4201 4642
= 8 2385
imp 4644 89
all 4645
imp 4646 89
= 606 1
imp 2943 4648
all 4649
imp 4650 89
imp 4647 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
= 7 1830
imp 4657 89
all 4658
imp 4659 89
imp 880 2265
all 4661
all 4662
imp 4663 1726
imp 4664 89
imp 4665 89
imp 262 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 4118
all 4675
imp 4676 89
imp 4660 4677
imp 4678 89
spec 4654 208 2077
spec 190 1 2077
spec 189 599 4681
mp 4130 4682 2077
mp 4660 2077 4683
imp 2568 89
all 4685
imp 3015 89
all 4687
imp 4688 89
spec 922 777 2077
spec 4689 5 4690
= 606 5
= 777 1
* 1885 282
= 4694 1
* 1885 5
= 4696 1
imp 1834 2540
all 4698
all 4699
= 649 1840
imp 4701 89
all 4702
imp 4703 89
+ 1845 142
= 17 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 89
imp 4700 4713
imp 4714 89
imp 4715 89
imp 262 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 2012 3001
all 4725
all 4726
imp 4727 2031
imp 4728 89
imp 4729 89
imp 262 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 3998 3001
all 4739
all 4740
= 752 4004
imp 4742 89
all 4743
imp 4744 89
+ 4009 127
= 17 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
imp 4745 4751
imp 4752 89
imp 4753 89
imp 4741 4754
imp 4755 89
imp 4756 89
imp 262 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 4497
imp 4738 4766
imp 2158 4517
all 4768
all 4769
imp 4770 2493
imp 4771 89
imp 4772 89
imp 262 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4033 4517
all 4782
all 4783
imp 4784 4053
imp 4785 89
imp 4786 89
imp 262 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 4546
imp 4781 4796
all 4797
v n17
* 5 4799
s 4800
+ 4801 1
= 4802 288
imp 4803 89
all 4804
imp 4805 89
+ 293 4800
= 142 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 281 4814
imp 1741 4815
all 4816
all 4817
imp 4818 1812
imp 4819 89
imp 4820 89
imp 262 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 1834 4815
all 4830
all 4831
imp 4832 1854
imp 4833 89
imp 4834 89
imp 262 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
= 1 2194
imp 4843 4844
imp 4829 4845
all 4846
all 4847
spec 1872 810 2077
spec 4848 17 4849
spec 4798 1 4850
spec 4767 5 4851
mp 2568 4852 2077
mp 4724 4853 2077
subst 1203 5 4587 4854 3461
* 1885 1
* 1 1885
= 4856 4857
spec 66 810 2077
spec 4858 1 4859
subst 4697 4587 5 4855 4860
= 4694 4856
imp 4727 2097
imp 4863 89
imp 4864 89
imp 262 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 4102
spec 4874 1 2077
mp 2568 4875 2077
refl 4286
law 4877
subst 4862 142 1 4876 4878
subst 4695 4606 5 4861 4879
= 1 4694
subst 4881 4286 606 2077 4878
subst 4693 4286 5 4880 4882
mp 4692 2077 4883
intro 4884
gen 4885
mp 4686 4691 4886
intro 4887
dne 4888
intro 4889
gen 4890
mp 4676 4684 4891
intro 4892
mp 4679 4680 4893
intro 4894
intro 4895
mp 2281 2077 2077
intro 4897
intro 4898
mp 4131 2077 4899
intro 4900
dne 4901
mp 2281 4896 4902
intro 4903
mp 4130 2077 2077
intro 4905
intro 4906
mp 4131 2077 4907
intro 4908
dne 4909
mp 4130 4904 4910
intro 4911
mp 4132 4912 2077
mp 4656 2077 4913
intro 4914
gen 4915
mp 4134 4643 4916
intro 4917
dne 4918
mp 4126 2077 4919
intro 4920
gen 4921
mp 4112 4113 4922
intro 4923
dne 4924
mp 4110 2077 4925
intro 4926
gen 4927
mp 3969 4097 4928
intro 4929
dne 4930
intro 4931
mp 503 2077 2077
intro 4933
intro 4934
mp 3952 2077 4935
intro 4936
dne 4937
mp 503 4932 4938
intro 4939
mp 1006 2077 2077
intro 4941
intro 4942
mp 3952 2077 4943
intro 4944
dne 4945
mp 1006 4940 4946
intro 4947
mp 3953 4948 2077
mp 3966 2077 4949
intro 4950
gen 4951
mp 3955 3957 4952
intro 4953
dne 4954
mp 3881 2077 4955
intro 4956
= 2 386
imp 4958 89
all 4959
imp 4960 89
imp 3239 1506
all 4962
imp 4963 89
imp 4961 4964
imp 4965 89
spec 3879 0 2077
spec 112 183 2077
mp 4961 2077 4968
imp 266 1901
all 4970
all 4971
imp 4972 980
imp 4973 89
imp 4974 89
imp 262 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 946
spec 993 142 2077
spec 4984 1 4985
mp 3239 4986 2077
subst 1000 1 51 4987 3245
subst 1916 51 1 4988 2077
intro 4989
gen 4990
mp 4963 4969 4991
intro 4992
mp 4966 4967 4993
intro 4994
mp 3881 2077 4995
intro 4996
mp 1118 4957 4997
intro 4998
dne 4999
intro 5000
intro 5001
gen 5002
gen 5003
intro 5004
gen 5005
mp 3887 3951 5006
intro 5007
gen 5008
mp 1931 3872 5009
intro 5010
imp 1737 1878
all 5012
imp 1880 5013
all 5014
imp 1042 345
imp 991 5016
all 5017
ind 1880
= 17 51
= 247 51
imp 5021 89
all 5022
imp 5023 89
spec 196 51 2077
mp 1696 2077 2077
intro 5026
intro 5027
mp 1701 2077 5028
intro 5029
dne 5030
subst 998 17 51 2077 5031
mp 5024 5025 5032
intro 5033
= 341 51
imp 5035 89
all 5036
imp 5037 89
spec 947 17 2077
imp 3901 946
spec 993 5 2077
spec 5040 1 5041
mp 991 5042 2077
subst 1877 1 51 5043 2077
mp 5038 5039 5044
mp 5020 5034 5045
intro 5046
dne 5047
intro 5048
intro 5049
gen 5050
mp 5018 5019 5051
imp 4204 89
imp 5053 89
imp 2632 89
= 1363 3470
imp 5056 89
all 5057
imp 5058 89
imp 5055 5053
imp 5059 5060
imp 5060 5059
imp 5062 89
imp 5061 5063
= 247 599
imp 5065 89
all 5066
imp 5067 89
= 59 606
imp 5069 89
all 5070
imp 5071 89
= 1 599
imp 999 5073
imp 5072 5074
all 5075
imp 5076 89
imp 5068 5077
imp 5078 89
* 599 1
= 5080 69
imp 5081 89
all 5082
imp 5083 89
= 5080 17
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
= 5080 5
imp 5090 89
all 5091
imp 5092 89
imp 5089 5093
imp 5084 5094
imp 5094 5084
imp 5096 89
imp 5095 5097
imp 5098 89
imp 5079 5099
= 247 606
imp 5101 89
all 5102
imp 5103 89
= 59 777
imp 5105 89
all 5106
imp 5107 89
= 1 606
imp 999 5109
imp 5108 5110
all 5111
imp 5112 89
imp 5104 5113
imp 5114 89
* 606 1
= 5116 69
imp 5117 89
all 5118
imp 5119 89
= 5116 17
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
= 5116 5
imp 5126 89
all 5127
imp 5128 89
imp 5125 5129
imp 5120 5130
imp 5130 5120
imp 5132 89
imp 5131 5133
imp 5134 89
imp 5115 5135
all 5136
spec 1712 142 2077
spec 5137 1 5138
spec 5100 127 5139
mp 3984 5140 2077
mp 5061 2077 2077
intro 5142
intro 5143
mp 5064 5141 5144
intro 5145
dne 5146
imp 1837 4713
imp 5148 89
imp 5149 89
imp 262 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 4001 4754
imp 5159 89
imp 5160 89
imp 262 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 1 3470
imp 5169 5170
imp 2042 5171
imp 2161 2493
imp 5173 89
imp 5174 89
imp 262 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
= 1 283
imp 4064 5184
imp 5183 5185
all 5186
imp 1834 2129
all 5188
all 5189
imp 5190 1854
imp 5191 89
imp 5192 89
imp 262 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
= 1 949
imp 5201 5202
imp 2377 5203
all 5204
all 5205
spec 1872 127 2077
spec 5206 17 5207
spec 5187 1 5208
spec 5172 5 5209
mp 1787 5210 2077
mp 5158 5211 2077
subst 5093 5 1788 5212 2077
mp 5059 5147 5213
= 5080 282
imp 5215 89
all 5216
imp 5217 89
imp 5093 5218
imp 2108 5219
spec 5220 1 2077
mp 1787 5221 2077
mp 2632 5222 2077
mp 5053 2077 5223
intro 5224
mp 5055 5214 5225
mp 5053 2077 5226
intro 5227
mp 5053 2077 2077
intro 5229
mp 5054 5228 5230
intro 5231
dne 5232
mp 5053 2077 5233
intro 5234
gen 5235
mp 2079 2084 5236
intro 5237
dne 5238
intro 5239
intro 5240
gen 5241
intro 5242
gen 5243
mp 5015 5052 5244
intro 5245
gen 5246
gen 5247
mp 1884 5011 5248
intro 5249
* 142 599
s 5251
+ 5252 1
= 5253 1840
imp 5254 89
all 5255
imp 5256 89
+ 1845 5251
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 1837 5266
imp 5267 89
imp 5268 89
imp 262 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5169 119
imp 4029 5278
= 649 4039
imp 5280 89
all 5281
imp 5282 89
+ 4044 142
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 89
imp 4036 5292
imp 5293 89
imp 5294 89
imp 262 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 4064 119
imp 5303 5304
all 5305
imp 2248 119
imp 2377 5307
all 5308
all 5309
spec 1828 127 2077
spec 5310 183 5311
spec 5306 1 5312
spec 5279 1866 5313
mp 1865 5314 2077
* 127 606
s 5316
+ 5317 1
= 5318 4004
imp 5319 89
all 5320
imp 5321 89
+ 4009 5316
= 17 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 89
imp 4001 5331
imp 5332 89
imp 5333 89
imp 262 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 2108 5342
imp 880 1901
all 5344
all 5345
s 4564
+ 5347 1
= 5348 889
imp 5349 89
all 5350
imp 5351 89
+ 894 4564
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 89
imp 5346 5361
imp 5362 89
imp 5363 89
imp 262 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 1915 5372
all 5373
spec 917 127 2077
spec 5374 17 5375
spec 5343 5 5376
mp 1823 5377 2077
mp 5277 5315 5378
intro 5379
intro 5380
gen 5381
gen 5382
gen 5383
gen 5384
mp 1873 5250 5385
intro 5386
imp 1865 119
imp 5158 5388
all 5389
all 5390
imp 1827 5391
all 5392
= 649 249
imp 5394 89
all 5395
imp 5396 89
+ 254 142
= 17 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
imp 5405 89
imp 3890 5406
imp 5407 89
imp 5408 89
imp 262 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 3901 119
imp 5417 5418
all 5419
all 5420
ind 1827
subst 1000 1 51 3943 3245
spec 3940 5 3941
mp 5417 5424 2077
subst 1506 51 1 5423 5425
intro 5426
intro 5427
gen 5428
gen 5429
mp 5421 5422 5430
= 17 3478
imp 5432 89
imp 2108 5433
imp 5434 89
imp 5435 89
all 5436
imp 2188 3308
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5169 5442
imp 5346 1726
imp 5444 89
imp 5445 89
imp 262 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 2248 3343
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5454 5459
all 5460
spec 1798 127 2077
spec 5461 17 5462
spec 5443 5 5463
mp 5158 5464 2077
= 17 3306
imp 5466 89
imp 2188 5467
imp 5468 89
imp 5469 89
all 5470
imp 2412 3343
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 4064 5476
spec 3373 127 3374
spec 5477 5 5478
mp 4029 5479 2077
= 127 17
* 17 599
= 5482 1
mp 5466 2077 2077
intro 5484
intro 5485
mp 5468 2077 5486
intro 5487
dne 5488
refl 17
law 5490
subst 1276 17 3306 5489 5491
= 5482 3341
= 2334 2387
imp 5494 89
all 5495
imp 5496 89
+ 2392 282
= 17 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
imp 5505 89
imp 2384 5506
imp 5507 89
imp 5508 89
imp 262 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 2412 1506
imp 5517 5518
imp 2440 2733
imp 5520 89
imp 5521 89
imp 262 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 2468 119
imp 5530 5531
all 5532
spec 5533 5 2077
spec 5519 1 5534
= 127 283
imp 5536 89
imp 5183 5537
mp 5183 2077 2077
intro 5539
intro 5540
mp 5538 2077 5541
intro 5542
dne 5543
mp 5183 5535 5544
mp 2188 2077 2077
intro 5546
intro 5547
mp 5468 2077 5548
intro 5549
dne 5550
mp 2188 5545 5551
refl 283
law 5553
subst 5493 5 1 5552 5554
subst 5483 3306 17 5492 5555
mp 5536 2077 2077
intro 5557
intro 5558
mp 5538 2077 5559
intro 5560
dne 5561
subst 2144 283 17 5556 5562
mp 5481 2077 5563
intro 5564
gen 5565
mp 5471 5480 5566
intro 5567
dne 5568
mp 37 2077 5569
intro 5570
gen 5571
mp 5437 5465 5572
intro 5573
dne 5574
intro 5575
intro 5576
gen 5577
gen 5578
intro 5579
gen 5580
mp 5393 5431 5581
gen 5582
mp 1829 5387 5583
intro 5584
imp 5437 89
= 127 3306
imp 5587 89
imp 2188 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
* 650 17
s 5594
= 7 5595
imp 5596 89
all 5597
imp 5598 89
* 1 5595
+ 5600 5
= 127 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 89
all 5609
= 282 274
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 272 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
all 5620
spec 423 5 2077
spec 5621 1 5622
spec 421 127 5623
= 142 3341
imp 5625 89
imp 2412 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
spec 5629 1 2077
= 142 255
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 253 5637
imp 5638 89
= 599 274
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 272 5644
imp 5645 89
= 599 1939
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 1938 5651
imp 5652 89
imp 5646 5653
imp 2012 5654
all 5655
all 5656
= 184 2017
imp 5658 89
all 5659
imp 5660 89
+ 2022 17
= 142 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5661 5667
imp 5668 89
imp 5669 89
imp 5657 5670
imp 5671 89
imp 5672 89
imp 5639 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
spec 2186 17 2077
* 51 17
s 5680
= 247 5681
imp 5682 89
all 5683
imp 5684 89
* 1 5681
+ 5686 51
= 127 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5685 5692
imp 5693 89
* 286 142
s 5695
= 1744 5696
imp 5697 89
all 5698
imp 5699 89
* 1 5696
+ 5701 1742
= 282 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5700 5707
imp 5708 89
imp 834 5709
imp 1741 5710
all 5711
all 5712
imp 5713 5609
imp 5714 89
imp 5715 89
imp 5694 5716
imp 5717 89
spec 5676 5 2077
mp 5694 2077 2077
= 752 2385
imp 5721 89
all 5722
imp 5723 89
= 7 471
imp 5725 89
all 5726
imp 5727 89
* 1 471
+ 5729 5
= 599 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5728 5735
imp 5736 89
* 1098 282
s 5738
= 1934 5739
imp 5740 89
all 5741
imp 5742 89
* 1 5739
+ 5744 1932
= 599 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5743 5750
imp 5751 89
imp 5737 5752
imp 5724 5753
* 286 599
s 5755
= 1888 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 1886
= 606 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
imp 615 5769
imp 4033 5770
all 5771
spec 5772 5 2077
spec 5754 1 5773
+ 606 1
= 5775 1830
imp 5776 89
all 5777
imp 5778 89
= 752 777
imp 5780 89
all 5781
imp 5782 89
+ 777 1
= 5784 5
imp 5785 89
all 5786
imp 5787 89
= 752 5
imp 5789 89
all 5790
imp 5791 89
imp 5788 5792
imp 5783 5793
= 649 17
imp 5795 89
all 5796
imp 5797 89
= 649 5
imp 5799 89
all 5800
imp 5801 89
imp 123 5802
imp 5798 5803
all 5804
spec 140 6 2077
spec 5805 599 5806
spec 5794 876 5807
mp 1741 5808 2077
spec 117 599 2077
mp 5779 5809 5810
mp 1834 5774 5811
mp 834 5812 2077
intro 5813
intro 5814
gen 5815
gen 5816
mp 5713 2077 5817
mp 5608 5818 2077
intro 5819
mp 5715 5720 5820
intro 5821
mp 5718 5719 5822
intro 5823
mp 5678 5679 5824
intro 5825
mp 2188 2077 5826
* 1838 17
s 5828
= 951 5829
imp 5830 89
all 5831
imp 5832 89
* 1 5829
+ 5834 949
= 127 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
= 649 5829
imp 5843 89
all 5844
imp 5845 89
+ 5834 142
= 127 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5846 5852
imp 5853 89
* 4002 127
s 5855
= 2334 5856
imp 5857 89
all 5858
imp 5859 89
* 1 5856
+ 5861 282
= 142 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
= 7 5856
imp 5870 89
all 5871
imp 5872 89
+ 5861 5
= 142 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
imp 5881 2144
imp 5869 5882
* 4037 142
s 5884
= 184 5885
imp 5886 89
all 5887
imp 5888 89
* 1 5885
+ 5890 17
= 282 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5889 5896
imp 5897 89
= 7 5885
imp 5899 89
all 5900
imp 5901 89
+ 5890 5
= 282 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5902 5908
imp 5909 89
imp 5910 119
imp 5898 5911
all 5912
= 184 471
imp 5914 89
all 5915
imp 5916 89
+ 5729 17
= 599 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5917 5923
imp 5924 89
imp 5737 119
imp 5925 5926
all 5927
all 5928
= 606 549
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 547 5934
imp 5935 89
= 606 704
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 703 5941
imp 5942 89
imp 5943 119
imp 5936 5944
all 5945
all 5946
all 5947
spec 717 17 2077
spec 5948 5 5949
spec 5929 648 5950
spec 5913 127 5951
spec 5883 3306 5952
mp 5854 5953 2077
= 2334 650
imp 5955 89
all 5956
imp 5957 89
= 2905 876
imp 5959 89
all 5960
imp 5961 89
* 876 127
s 5963
= 7 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 5
= 142 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
= 847 5856
imp 5978 89
all 5979
imp 5980 89
+ 5861 845
= 142 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5977 5989
imp 5962 5990
imp 1834 5710
all 5992
spec 5993 142 2077
spec 5991 1 5994
spec 107 648 2077
mp 5958 5995 5996
mp 5608 5997 2077
mp 5842 5954 5998
mp 5587 5827 5999
intro 6000
mp 5590 5632 6001
intro 6002
mp 5631 2077 6003
intro 6004
gen 6005
mp 5610 5624 6006
intro 6007
dne 6008
intro 6009
mp 1725 2077 2077
intro 6011
intro 6012
mp 1727 2077 6013
intro 6014
dne 6015
mp 1725 6010 6016
intro 6017
mp 883 2077 2077
intro 6019
intro 6020
mp 1727 2077 6021
intro 6022
dne 6023
mp 883 6018 6024
intro 6025
mp 1728 2077 2077
intro 6027
intro 6028
mp 1730 2077 6029
intro 6030
dne 6031
mp 1728 6026 6032
intro 6033
mp 262 2077 2077
intro 6035
intro 6036
mp 1730 2077 6037
intro 6038
dne 6039
mp 262 6034 6040
intro 6041
mp 1731 6042 2077
mp 5593 2077 6043
intro 6044
gen 6045
mp 1733 2077 6046
intro 6047
dne 6048
mp 5586 2077 6049
intro 6050
gen 6051
mp 1736 2077 6052
intro 6053
dne 6054
intro 6055
gen 6056
gen 6057
gen 6058
mp 1799 5585 6059
intro 6060
imp 349 1042
imp 1042 349
imp 6063 89
imp 6062 6064
imp 584 1665
all 6066
imp 455 946
imp 371 6068
all 6069
= 59 161
imp 6071 89
all 6072
imp 6073 89
imp 6074 371
imp 371 6074
imp 6076 89
imp 6075 6077
imp 6078 89
imp 6070 6079
all 6080
spec 1691 5 2077
spec 6081 1 6082
spec 1689 17 6083
mp 2299 2077 2077
intro 6085
intro 6086
mp 2301 2077 6087
intro 6088
dne 6089
spec 2298 1 6090
mp 584 6091 2077
mp 999 6092 2077
subst 584 1 127 6093 2077
mp 1421 2077 6094
intro 6095
dne 6096
intro 6097
intro 6098
gen 6099
mp 6067 6084 6100
mp 6062 2077 2077
intro 6102
intro 6103
mp 6065 6101 6104
intro 6105
dne 6106
mp 349 6107 2077
intro 6108
intro 6109
mp 1705 2077 6110
= 70 4558
spec 66 5 2077
spec 6112 1 6113
subst 3224 59 64 6114 3250
= 1396 17
imp 6116 89
all 6117
imp 6118 89
= 1396 69
imp 6120 89
all 6121
imp 6122 89
imp 6119 6123
= 1363 17
imp 6125 89
all 6126
imp 6127 89
= 1363 69
imp 6129 89
all 6130
imp 6131 89
imp 6128 6132
all 6133
spec 352 17 2077
spec 6134 1 6135
spec 6124 5 6136
mp 1703 2077 2077
mp 1042 6137 6138
subst 1877 64 59 6115 6139
mp 349 2077 6140
intro 6141
= 1396 163
imp 6143 89
all 6144
imp 6145 89
imp 1421 6146
spec 6134 5 6135
spec 6147 1 6148
mp 345 6149 2077
mp 349 2077 6150
intro 6151
mp 1703 6142 6152
intro 6153
dne 6154
intro 6155
mp 1706 6111 6156
intro 6157
intro 6158
gen 6159
gen 6160
gen 6161
mp 1713 6061 6162
intro 6163
imp 1635 371
imp 371 1635
imp 6166 89
imp 6165 6167
* 127 142
= 59 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 503
imp 503 6173
imp 6175 89
imp 6174 6176
imp 6177 89
imp 6070 6178
imp 6074 584
imp 584 6074
imp 6181 89
imp 6180 6182
imp 6183 89
imp 1667 6184
all 6185
spec 1679 5 2077
spec 6186 17 6187
spec 6179 1 6188
mp 1683 6189 2077
mp 6165 2077 2077
intro 6191
intro 6192
mp 6168 6190 6193
intro 6194
dne 6195
* 5 17
= 341 1788
spec 66 17 2077
spec 6198 5 6199
subst 927 69 6197 6200 2077
mp 1635 6196 6201
intro 6202
mp 1684 2077 6203
= 1 436
refl 69
law 6206
subst 6205 69 6197 6200 6207
= 70 127
imp 6209 89
all 6210
imp 6211 89
= 70 163
imp 6213 89
all 6214
imp 6215 89
imp 6212 6216
spec 352 1 2077
spec 351 5 6218
spec 6217 17 6219
mp 371 6220 2077
subst 927 6197 69 6208 6221
intro 6222
mp 1685 6204 6223
intro 6224
intro 6225
gen 6226
gen 6227
gen 6228
mp 1692 6164 6229
intro 6230
* 17 51
spec 53 17 2077
= 59 163
imp 6234 89
all 6235
imp 6236 89
imp 503 945
imp 371 6238
all 6239
imp 6240 89
imp 1652 6241
imp 6242 89
imp 6243 89
imp 97 6244
imp 6245 89
= 55 127
imp 6247 89
all 6248
imp 6249 89
imp 584 945
imp 503 6251
all 6252
imp 6253 89
imp 6250 6254
imp 6255 89
imp 6256 89
imp 1652 6257
imp 6258 89
= 59 1490
imp 6260 89
all 6261
imp 6262 89
* 142 51
= 59 6264
imp 6265 89
all 6266
imp 6267 89
imp 6263 6268
imp 6074 6269
imp 6259 6270
= 55 142
imp 6272 89
all 6273
imp 6274 89
imp 455 945
imp 584 6276
all 6277
imp 6278 89
imp 6275 6279
imp 6280 89
imp 6281 89
imp 6250 6282
imp 6283 89
= 59 6232
imp 6285 89
all 6286
imp 6287 89
imp 1630 6288
imp 1635 6289
imp 6284 6290
all 6291
imp 1611 584
imp 455 6293
all 6294
imp 6295 89
imp 1603 6296
imp 6297 89
imp 6298 89
imp 1607 6299
imp 6300 89
imp 1625 1635
imp 1630 6302
imp 6301 6303
all 6304
all 6305
spec 1642 1 2077
spec 1641 5 6307
spec 6306 51 6308
spec 6292 17 6309
spec 6271 1 6310
spec 1663 1 2077
spec 1662 5 6312
mp 1667 6313 2077
mp 6246 6311 6314
= 4558 70
spec 6235 17 2077
= 1 163
spec 6198 1 6199
refl 70
law 6320
subst 6318 70 4558 6319 6321
mp 6316 6317 6322
intro 6323
mp 6237 6315 6324
mp 1671 6325 2077
subst 927 6232 17 6233 6326
intro 6327
mp 1672 2077 6328
= 70 1394
imp 6330 89
all 6331
imp 6332 89
imp 4087 6333
spec 351 17 6218
spec 6334 5 6335
mp 503 6336 2077
intro 6337
mp 1673 6329 6338
intro 6339
intro 6340
gen 6341
gen 6342
gen 6343
mp 1680 6231 6344
intro 6345
spec 97 5 2077
mp 1652 2077 6347
spec 97 1 2077
mp 97 2077 6349
spec 1644 1 2077
spec 1238 51 6351
spec 6066 1 2077
mp 503 6353 2077
mp 371 6354 2077
mp 946 6352 6355
intro 6356
intro 6357
gen 6358
mp 1655 6350 6359
intro 6360
mp 1658 6348 6361
intro 6362
intro 6363
gen 6364
gen 6365
mp 1664 6346 6366
intro 6367
spec 92 5 2077
subst 1042 5 1 2077 6369
intro 6370
gen 6371
gen 6372
mp 1645 6368 6373
intro 6374
* 127 599
= 59 6376
imp 6377 89
all 6378
imp 6379 89
= 59 884
imp 6381 89
all 6382
imp 6383 89
* 142 606
= 59 6385
imp 6386 89
all 6387
imp 6388 89
= 59 5251
imp 6390 89
all 6391
imp 6392 89
imp 6393 371
imp 6389 6394
all 6395
imp 6396 89
imp 6384 6397
imp 6398 89
imp 6399 89
imp 6380 6400
imp 6401 89
imp 6402 89
all 6403
* 282 777
= 59 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 1313
all 6410
imp 6411 89
imp 371 6412
imp 6413 89
imp 6414 89
imp 6389 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
spec 1583 3470 2077
spec 6420 1866 6421
= 70 6169
imp 6423 89
all 6424
imp 6425 89
= 341 884
imp 6427 89
all 6428
imp 6429 89
= 341 6376
imp 6431 89
all 6432
imp 6433 89
mp 6399 2077 2077
intro 6435
intro 6436
mp 6401 2077 6437
intro 6438
dne 6439
mp 6396 2077 2077
intro 6441
intro 6442
mp 6398 6440 6443
intro 6444
dne 6445
spec 6395 17 6446
= 1621 1621
spec 6432 282 2077
refl 1621
law 6450
mp 6448 6449 6451
intro 6452
mp 6434 6447 6453
= 1626 1626
spec 6428 142 2077
refl 1626
law 6457
mp 6455 6456 6458
intro 6459
mp 6430 6454 6460
* 142 282
= 341 6462
imp 6463 89
all 6464
imp 6465 89
= 70 6462
imp 6467 89
all 6468
imp 6469 89
imp 1042 1877
imp 1421 6471
imp 927 2632
imp 6128 6473
all 6474
spec 1046 17 2077
spec 6475 5 6476
spec 6472 6169 6477
= 341 5251
imp 6479 89
all 6480
imp 6481 89
= 341 6385
imp 6483 89
all 6484
imp 6485 89
* 282 606
= 59 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 503
imp 6409 6492
= 70 5251
imp 6494 89
all 6495
imp 6496 89
all 6493
imp 6498 89
imp 6497 6499
= 70 6385
imp 6501 89
all 6502
imp 6503 89
imp 6500 89
imp 6505 89
imp 6504 6506
mp 6505 2077 2077
intro 6508
intro 6509
mp 6507 2077 6510
intro 6511
dne 6512
mp 6498 2077 2077
intro 6514
intro 6515
mp 6500 6513 6516
intro 6517
dne 6518
spec 6493 17 6519
mp 6486 6520 2077
mp 6482 6521 2077
mp 345 6478 6522
* 282 599
= 59 6524
imp 6525 89
all 6526
imp 6527 89
* 282 17
* 6529 1
= 6530 1361
imp 6531 89
all 6532
imp 6533 89
imp 927 6534
* 599 17
* 6536 1
= 6537 4289
imp 6538 89
all 6539
imp 6540 89
imp 927 6541
all 6542
spec 1592 127 2077
spec 6543 1 6544
spec 6535 142 6545
imp 5072 1611
imp 5108 6547
= 1363 599
imp 6549 89
all 6550
imp 6551 89
all 6548
imp 6553 89
imp 6552 6554
= 1363 606
imp 6556 89
all 6557
imp 6558 89
imp 6555 89
imp 6560 89
imp 6559 6561
mp 6560 2077 2077
intro 6563
intro 6564
mp 6562 2077 6565
intro 6566
dne 6567
mp 6553 2077 2077
intro 6569
intro 6570
mp 6555 6568 6571
intro 6572
dne 6573
spec 6548 1 6574
= 3486 6385
imp 6576 89
all 6577
imp 6578 89
imp 1543 89
= 142 0
imp 6581 89
imp 6534 927
imp 6582 6583
= 282 0
imp 6585 89
imp 6541 927
imp 6586 6587
all 6588
spec 1598 127 2077
spec 6589 1 6590
spec 6584 599 6591
mp 6580 6592 2077
= 1 1394
subst 6594 341 5 2077 3050
mp 6504 2077 2077
intro 6596
intro 6597
mp 6507 2077 6598
intro 6599
dne 6600
subst 6409 5 341 6595 6601
mp 6579 6593 6602
mp 5072 6575 6603
= 3486 5251
imp 6605 89
all 6606
imp 6607 89
spec 6584 282 6591
mp 6580 6609 2077
mp 6497 2077 2077
intro 6611
intro 6612
mp 6500 6513 6613
intro 6614
dne 6615
subst 6491 5 341 6595 6616
mp 6608 6610 6617
mp 1611 6604 6618
mp 455 6546 6619
subst 6528 341 5 2077 6620
mp 6470 6523 6621
mp 6466 2077 6622
intro 6623
gen 6624
mp 1041 6461 6625
intro 6626
dne 6627
mp 6426 2077 6628
intro 6629
gen 6630
mp 6404 6422 6631
intro 6632
dne 6633
mp 1635 2077 6634
intro 6635
= 1 1631
= 1788 0
subst 1203 5 0 2077 3461
spec 49 17 2077
subst 6638 0 5 6639 6640
refl 6197
law 6642
subst 6637 6197 0 6641 6643
spec 102 1 2077
subst 927 0 6197 6644 6645
mp 1635 2077 6646
intro 6647
mp 1022 6636 6648
intro 6649
dne 6650
intro 6651
intro 6652
intro 6653
gen 6654
gen 6655
gen 6656
gen 6657
gen 6658
mp 1643 6375 6659
intro 6660
= 142 208
imp 6662 89
all 6663
spec 213 127 2077
mp 6580 6665 2077
* 161 282
= 6667 1
* 1490 5
* 282 142
* 6670 17
= 6671 1
= 1363 3306
spec 66 142 2077
spec 6673 17 6674
subst 6672 161 1626 6675 2077
* 5 6169
= 1 6671
* 6169 5
* 6462 17
= 6680 1
* 127 3470
* 142 1621
= 6683 1
* 1866 142
spec 4578 142 4584
* 163 142
= 6667 3306
refl 6687
law 6689
subst 6688 163 1866 4589 6690
= 1 6667
spec 4595 142 4596
subst 6692 6687 6682 6693 6690
subst 6684 6687 6685 6691 6694
subst 6684 6685 6677 6686 6695
* 127 1394
* 142 6529
= 6698 1396
spec 6673 5 6674
refl 6697
law 6701
subst 6699 1394 3470 6700 6702
* 6462 1
* 142 1363
= 6704 6705
spec 3492 142 3493
spec 6706 5 6707
subst 6681 6697 6682 6703 6708
subst 6681 6682 6677 6696 6709
= 6671 4558
spec 6673 127 6674
refl 6669
law 6713
subst 6711 1490 6169 6712 6714
subst 6672 6679 6677 6710 6715
subst 6678 6669 6677 6716 6714
subst 6668 6685 6677 6686 6691
subst 6668 6677 6669 6717 6718
subst 6668 6669 1626 6676 6719
subst 4281 142 208 2077 6720
mp 4266 4279 6721
mp 4264 2077 6722
intro 6723
gen 6724
mp 6664 6666 6725
intro 6726
dne 6727
mp 924 4205 6728
intro 6729
mp 345 2077 6730
intro 6731
gen 6732
mp 1588 2077 6733
intro 6734
dne 6735
intro 6736
intro 6737
gen 6738
gen 6739
gen 6740
mp 1599 6661 6741
intro 6742
* 1490 1
= 6744 161
imp 6745 89
all 6746
imp 6747 89
spec 6746 1 2077
= 6669 1
* 127 70
* 142 163
= 6752 1396
refl 6751
law 6754
subst 6753 70 5 2077 6755
* 1 1631
= 1 6752
= 6752 1
* 127 4558
* 142 1866
= 6761 1
* 1 436
* 5 1490
= 6764 59
spec 3479 17 3480
refl 6763
law 6767
subst 6765 436 1631 6766 6768
* 1788 17
spec 3473 17 3475
* 341 17
* 1394 127
= 6773 1788
refl 6772
law 6775
subst 6774 341 1788 3481 6776
= 1 6773
spec 3488 17 3494
subst 6778 6772 6760 6779 6776
subst 6762 6772 6770 6777 6780
subst 6762 6770 6763 6771 6781
subst 6762 6763 6757 6769 6782
subst 6753 70 4558 6319 6755
subst 6759 6760 6757 6783 6784
subst 6758 6751 6757 6785 6755
* 1631 1
= 6679 1
* 17 1788
= 6682 1
* 4558 127
* 1866 1
* 5 341
= 6792 6793
spec 85 17 3474
spec 6794 127 6795
* 70 127
= 6687 3478
refl 6797
law 6799
subst 6798 70 4558 6319 6800
= 1 6687
all 3488
spec 86 17 2077
spec 6803 1 6804
spec 4581 127 6805
subst 6802 6797 6789 6806 6800
subst 6790 6797 6791 6801 6807
subst 6790 6791 6757 6796 6808
* 17 341
= 6697 341
refl 6810
law 6812
subst 6811 341 1788 3481 6813
* 6169 1
* 127 1396
= 6815 6816
spec 6803 127 6804
spec 6817 1 6818
subst 6788 6810 6789 6814 6819
subst 6788 6789 6757 6809 6820
= 6669 64
refl 1585
law 6823
subst 6822 436 1631 6766 6824
subst 6750 6787 6757 6821 6825
subst 6750 6757 6751 6786 6826
subst 6750 6751 163 6756 6827
mp 1586 6749 6828
intro 6829
mp 6748 2077 6830
intro 6831
gen 6832
mp 926 2077 6833
intro 6834
dne 6835
intro 6836
gen 6837
gen 6838
gen 6839
mp 1593 6743 6840
intro 6841
= 25 17
imp 6843 89
all 6844
imp 6845 89
= 128 127
imp 6847 89
all 6848
imp 6849 89
imp 455 1313
all 6851
imp 6852 89
imp 371 6853
imp 6854 89
imp 6855 89
imp 584 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6850 6861
= 25 142
imp 6863 89
all 6864
imp 6865 89
imp 6866 1578
all 6867
spec 1581 5 2077
spec 6868 5 6869
spec 6862 1 6870
spec 107 5 2077
mp 6846 6871 6872
gen 6873
gen 6874
mp 1584 6842 6875
intro 6876
= 25 386
imp 6878 89
all 6879
imp 6880 89
imp 6881 1578
all 6882
all 6883
imp 1581 6884
all 6885
= 25 0
imp 6887 89
all 6888
imp 6889 89
imp 6890 1578
all 6891
all 6892
ind 1581
imp 503 1251
all 6895
imp 6896 89
imp 92 6897
imp 6898 89
imp 6899 89
imp 371 6900
imp 6901 89
spec 1576 1 2077
imp 3225 89
all 6904
imp 6905 89
imp 503 503
imp 371 6907
all 6908
imp 6909 89
imp 6906 6910
imp 6911 89
imp 6912 89
imp 927 6913
imp 6914 89
spec 1249 5 2077
mp 6890 6916 2077
subst 1203 5 0 6917 3461
spec 1259 1 2077
subst 6915 0 5 6918 6919
mp 6902 6903 6920
intro 6921
intro 6922
gen 6923
gen 6924
mp 6893 6894 6925
imp 1275 1000
= 1278 17
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 510 6932
imp 6933 89
imp 580 6934
imp 6935 89
imp 6927 6936
imp 6937 89
imp 6938 89
all 6939
spec 1311 1 2077
spec 1310 5 6941
imp 1569 89
all 6943
imp 6944 89
imp 1447 89
all 6946
imp 2362 1578
= 25 599
imp 6949 89
all 6950
imp 6951 89
imp 6952 1578
all 6953
spec 6954 1 2077
spec 6948 17 6955
= 7 648
imp 6957 89
all 6958
imp 6959 89
spec 355 1 2077
spec 354 127 6961
= 128 648
imp 6963 89
all 6964
imp 6965 89
imp 722 201
imp 1549 6967
= 752 17
imp 6969 89
all 6970
imp 6971 89
imp 123 5792
imp 6972 6973
all 6974
spec 140 208 2077
spec 6975 17 6976
spec 6968 386 6977
mp 6935 2077 2077
intro 6979
intro 6980
mp 6937 2077 6981
intro 6982
dne 6983
= 0 17
imp 6985 89
= 2 127
imp 6987 89
all 6988
imp 6989 89
imp 4218 332
imp 112 6991
spec 225 0 2077
spec 6992 17 6993
spec 112 17 2077
mp 6990 6994 6995
refl 0
law 6997
subst 206 0 17 2077 6998
mp 1275 2077 6999
intro 7000
mp 6986 6996 7001
mp 580 6984 7002
mp 510 2077 2077
intro 7004
intro 7005
mp 6933 7003 7006
intro 7007
dne 7008
mp 510 6978 7009
mp 6966 7010 2077
mp 6960 6962 7011
mp 451 6956 7012
imp 1611 1431
all 7014
imp 7015 89
imp 584 7016
imp 7017 89
imp 7018 89
imp 455 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
spec 7022 1 2077
= 17 127
imp 6581 7026
= 319 282
imp 7028 89
all 7029
imp 7030 89
+ 1363 127
= 7032 142
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 1489 7037
imp 7038 89
imp 7031 7039
imp 7040 89
imp 7027 7041
imp 7042 89
imp 1611 371
imp 584 7044
all 7045
imp 7046 89
imp 455 7047
imp 7048 89
imp 7049 89
imp 503 7050
imp 7051 89
imp 7052 7021
imp 7043 7053
= 5 142
imp 6585 7055
= 319 599
imp 7057 89
all 7058
imp 7059 89
+ 5080 17
= 7061 282
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 770 7066
imp 7067 89
imp 7060 7068
imp 7069 89
imp 7056 7070
imp 7071 89
imp 5072 371
imp 503 7073
all 7074
imp 7075 89
imp 1611 7076
imp 7077 89
imp 7078 89
imp 371 7079
imp 7080 89
imp 5072 7044
all 7082
imp 7083 89
imp 455 7084
imp 7085 89
imp 7086 89
imp 1611 7087
imp 7088 89
imp 7081 7089
imp 7072 7090
all 7091
= 599 0
imp 7093 1544
= 319 606
imp 7095 89
all 7096
imp 7097 89
+ 5116 17
= 7099 127
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 1741 7104
imp 7105 89
imp 7098 7106
imp 7107 89
imp 7094 7108
imp 7109 89
imp 5108 371
imp 503 7111
all 7112
imp 7113 89
imp 5072 7114
imp 7115 89
imp 7116 89
imp 371 7117
imp 7118 89
imp 5108 1322
all 7120
imp 7121 89
imp 503 7122
imp 7123 89
imp 7124 89
imp 5072 7125
imp 7126 89
imp 7119 7127
imp 7110 7128
all 7129
all 7130
spec 1574 127 2077
spec 7131 17 7132
spec 7092 5 7133
spec 7054 1 7134
mp 1561 7135 2077
mp 1447 7136 2077
mp 1569 7025 7137
intro 7138
mp 7024 2077 7139
intro 7140
gen 7141
mp 6947 7013 7142
intro 7143
dne 7144
mp 6945 2077 7145
intro 7146
gen 7147
mp 6940 6942 7148
intro 7149
dne 7150
mp 1578 2077 7151
intro 7152
subst 6915 0 5 6639 6919
mp 6902 6903 7154
intro 7155
mp 1578 2077 7156
intro 7157
mp 1022 7153 7158
intro 7159
dne 7160
intro 7161
gen 7162
gen 7163
intro 7164
gen 7165
mp 6886 6926 7166
mp 1582 6877 7167
intro 7168
imp 455 7044
all 7170
imp 7171 89
imp 455 7172
imp 7173 89
imp 7174 89
imp 584 7175
imp 7176 89
imp 7177 7021
imp 1611 1313
all 7179
imp 7180 89
imp 371 7181
imp 7182 89
imp 7183 89
imp 455 7184
imp 7185 89
imp 503 7044
all 7187
imp 7188 89
imp 455 7189
imp 7190 89
imp 7191 89
imp 371 7192
imp 7193 89
imp 7186 7194
all 7195
spec 1333 17 2077
spec 7196 127 7197
spec 7178 1 7198
+ 142 1363
= 1372 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
+ 142 4289
+ 282 5080
= 7208 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7052 7177
imp 7216 7217
* 606 5
+ 282 7219
+ 127 5116
= 7220 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 455 7073
all 7229
imp 7230 89
imp 1611 7231
imp 7232 89
imp 7233 89
imp 584 7234
imp 7235 89
imp 7236 7081
imp 7228 7237
all 7238
+ 142 4601
* 777 1
+ 127 7241
= 7240 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 584 7111
all 7250
imp 7251 89
imp 5072 7252
imp 7253 89
imp 7254 89
imp 503 7255
imp 7256 89
imp 7257 7119
imp 7249 7258
all 7259
all 7260
spec 1452 127 2077
spec 7261 5 7262
spec 7239 17 7263
spec 7218 1 7264
imp 6581 1276
+ 1363 5
= 7267 142
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 1499 7272
imp 7273 89
imp 7031 7274
imp 7275 89
imp 7266 7276
imp 7277 89
+ 17 4289
= 7279 7209
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7278 7286
imp 1021 2296
= 1296 282
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 466 7293
imp 7294 89
imp 328 7295
imp 7296 89
imp 7288 7297
imp 7298 89
+ 599 341
= 1349 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7299 7307
all 7308
spec 1541 17 2077
spec 7309 127 7310
spec 7287 5 7311
mp 1561 7312 2077
mp 7207 7265 7313
mp 1447 7314 2077
mp 1439 7199 7315
intro 7316
intro 7317
gen 7318
gen 7319
gen 7320
gen 7321
mp 1575 7169 7322
intro 7323
imp 1275 206
+ 163 1
= 7326 142
imp 7327 89
imp 1458 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 580 7333
imp 7334 89
imp 7325 7335
imp 7336 89
imp 7337 89
all 7338
= 1261 282
imp 7340 89
imp 510 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 328 7346
imp 7347 89
imp 1476 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
spec 1484 17 2077
spec 7353 5 7354
+ 282 1396
= 1395 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
spec 7361 1 2077
+ 5 70
* 17 0
+ 127 7366
= 7365 7367
spec 1533 0 2077
= 1349 1
+ 163 17
= 7371 1
* 127 0
+ 142 7373
= 1 7374
= 7374 1
add0 127
law 7377
= 7374 143
mul0 17
law 7380
refl 7367
law 7382
subst 7379 7366 0 7381 7383
subst 7376 3280 127 7378 7384
subst 7375 7367 127 7385 7383
= 5 127
imp 1275 7387
+ 341 17
= 7389 142
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 827 7394
imp 7395 89
imp 580 7396
imp 7397 89
imp 7388 7398
imp 7399 89
imp 1543 1021
= 162 282
imp 7402 89
imp 1499 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 447 7408
imp 7409 89
imp 7401 7410
imp 7411 89
imp 1543 2296
+ 1396 5
= 7414 282
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 1458 7419
imp 7420 89
imp 447 7421
imp 7422 89
imp 7413 7423
imp 7424 89
imp 7425 7327
imp 7412 7426
imp 6581 1021
= 7 599
imp 7429 89
all 7430
imp 7431 89
+ 6529 1
= 7433 599
imp 7434 89
imp 7432 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7031 7440
imp 7441 89
imp 7428 7442
imp 7443 89
imp 6581 3978
= 7267 599
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 1499 7450
imp 7451 89
imp 7031 7452
imp 7453 89
imp 7445 7454
imp 7455 89
imp 7456 1501
imp 7444 7457
all 7458
= 1459 606
imp 7460 89
imp 1458 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 580 7466
imp 7467 89
imp 1454 7468
imp 7469 89
imp 1275 5073
= 1278 606
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 510 7476
imp 7477 89
imp 580 7478
imp 7479 89
imp 7471 7480
imp 7481 89
= 1261 599
imp 7482 7483
imp 7470 7484
all 7485
all 7486
spec 1529 127 2077
spec 7487 17 7488
spec 7459 1 7489
spec 7427 5 7490
mp 7337 7491 2077
mp 7400 7492 2077
subst 7372 127 7367 7386 7493
+ 4558 5
= 1 7371
= 7371 42
refl 1296
law 7498
subst 7497 70 4558 6319 7499
subst 7496 1296 7495 7500 7499
+ 5 4558
= 25 42
spec 15 5 2077
spec 7503 4558 7504
= 1349 25
refl 7365
law 7507
subst 7506 70 4558 6319 7508
subst 7370 7502 7495 7505 7509
subst 7370 7495 1296 7501 7510
subst 7370 1296 7367 7494 7511
mp 7368 7369 7512
intro 7513
mp 1535 7364 7514
intro 7515
mp 7363 2077 7516
intro 7517
gen 7518
mp 7339 7355 7519
intro 7520
dne 7521
intro 7522
gen 7523
gen 7524
gen 7525
mp 1542 7324 7526
intro 7527
imp 1543 1275
+ 1490 1
= 7530 282
imp 7531 89
imp 1499 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 447 7537
imp 7538 89
imp 7529 7539
imp 7540 89
imp 7425 1463
imp 7541 7542
imp 447 7543
imp 7456 1504
imp 7444 7545
imp 7031 7546
all 7547
imp 7483 89
imp 510 7549
imp 7550 89
imp 7482 7551
imp 7470 7552
imp 580 7553
all 7554
all 7555
spec 1523 127 2077
spec 7556 17 7557
spec 7548 5 7558
spec 7544 1 7559
mp 580 7560 7002
mp 1470 7561 2077
mp 1289 7562 2077
mp 1262 2077 2077
intro 7564
intro 7565
mp 1264 7563 7566
intro 7567
dne 7568
mp 1262 2077 7569
intro 7570
= 532 1
mp 1277 2077 2077
intro 7573
intro 7574
mp 1288 2077 7575
intro 7576
dne 7577
mp 1275 7578 2077
spec 3 1 2077
= 532 13
= 436 1
* 0 5
spec 49 5 2077
= 436 4558
subst 7585 17 0 2077 6207
subst 7582 7583 0 7584 7586
refl 1261
law 7588
subst 7581 69 0 7587 7589
subst 7572 2 1 7580 7590
subst 7572 1 127 7579 7591
mp 1262 2077 7592
intro 7593
mp 1594 7571 7594
intro 7595
dne 7596
intro 7597
intro 7598
gen 7599
gen 7600
gen 7601
gen 7602
mp 1530 7528 7603
intro 7604
mp 1467 2077 2077
intro 7606
intro 7607
mp 1469 2077 7608
intro 7609
dne 7610
mp 580 7611 2077
= 532 142
imp 7613 89
imp 1549 7614
imp 7615 89
= 1550 282
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 1549 7621
imp 7622 89
imp 1489 7618
imp 7624 89
+ 6670 1
= 7626 599
imp 7627 89
imp 7432 7628
imp 7629 89
imp 1544 89
imp 1916 7631
+ 1490 5
= 7633 282
imp 7634 89
imp 598 7635
imp 7636 89
= 752 599
imp 7638 89
all 7639
imp 7640 89
+ 6670 17
= 7642 599
imp 7643 89
imp 7641 7644
imp 7645 89
+ 1361 1
= 7647 599
imp 7648 89
imp 7432 7649
imp 7650 89
= 142 5
imp 7652 1507
imp 7653 89
imp 7651 7654
imp 7646 7655
= 649 606
imp 7657 89
all 7658
imp 7659 89
* 599 282
+ 7661 127
= 7662 606
imp 7663 89
imp 7660 7664
imp 7665 89
= 7 606
imp 7667 89
all 7668
imp 7669 89
+ 4289 1
= 7671 606
imp 7672 89
imp 7670 7673
imp 7674 89
= 282 5
imp 1916 89
imp 7676 7677
imp 7678 89
imp 7675 7679
imp 7666 7680
all 7681
* 606 599
+ 7683 17
= 7684 777
imp 7685 89
imp 5783 7686
imp 7687 89
= 7 777
imp 7689 89
all 7690
imp 7691 89
+ 7219 1
= 7693 777
imp 7694 89
imp 7692 7695
imp 7696 89
= 599 5
imp 7698 1507
imp 7699 89
imp 7697 7700
imp 7688 7701
all 7702
all 7703
= 752 810
imp 7705 89
all 7706
imp 7707 89
+ 2871 17
= 7709 810
imp 7710 89
imp 7708 7711
imp 7712 89
= 7 810
imp 7714 89
all 7715
imp 7716 89
+ 4601 1
= 7718 810
imp 7719 89
imp 7717 7720
imp 7721 89
imp 7722 1509
imp 7713 7723
all 7724
all 7725
all 7726
= 1491 1885
imp 7728 89
imp 1489 7729
imp 7730 89
= 1500 1885
imp 7732 89
imp 1499 7733
imp 7734 89
imp 7735 1509
imp 7731 7736
all 7737
all 7738
all 7739
all 7740
spec 1516 282 2077
spec 7741 142 7742
spec 7727 127 7743
spec 7704 5 7744
spec 7682 1 7745
spec 7656 17 7746
mp 7637 7747 2077
mp 7625 7748 2077
mp 1544 2077 2077
intro 7750
intro 7751
mp 7632 7749 7752
intro 7753
dne 7754
subst 7630 5 17 7755 2077
intro 7756
mp 1489 2077 2077
mp 7617 7758 2077
intro 7759
mp 7625 7757 7760
mp 1495 2077 7761
intro 7762
gen 7763
mp 7619 2077 7764
intro 7765
dne 7766
intro 7767
mp 7620 2077 2077
intro 7769
intro 7770
mp 7622 2077 7771
intro 7772
dne 7773
mp 7620 7768 7774
intro 7775
mp 1549 2077 2077
intro 7777
intro 7778
mp 7622 2077 7779
intro 7780
dne 7781
mp 1549 7776 7782
intro 7783
imp 1543 7055
imp 447 7623
imp 7786 89
imp 7785 7787
mp 7786 2077 2077
intro 7789
intro 7790
mp 7788 2077 7791
intro 7792
dne 7793
mp 447 7794 2077
mp 7623 7784 7795
intro 7796
mp 1460 2077 2077
intro 7798
intro 7799
mp 1462 2077 7800
intro 7801
dne 7802
mp 1460 7797 7803
intro 7804
mp 1458 2077 2077
intro 7806
intro 7807
mp 1462 2077 7808
intro 7809
dne 7810
mp 1458 7805 7811
intro 7812
mp 1463 7813 2077
mp 7616 2077 7814
intro 7815
gen 7816
mp 1465 7612 7817
intro 7818
dne 7819
intro 7820
intro 7821
intro 7822
gen 7823
gen 7824
gen 7825
gen 7826
mp 1524 7605 7827
intro 7828
= 282 208
imp 7830 89
all 7831
spec 425 142 2077
= 319 386
imp 7834 89
all 7835
imp 7836 89
= 319 648
imp 7838 89
all 7839
imp 7840 89
imp 5802 332
imp 7841 7842
spec 4234 183 4235
spec 7843 142 7844
imp 112 323
spec 190 0 2077
spec 7846 17 7847
mp 6990 7848 6995
mp 7837 7845 7849
intro 7758
intro 7851
mp 1494 2077 7852
intro 7853
dne 7854
mp 1489 7850 7855
mp 7031 7833 7856
= 142 17
imp 1505 89
imp 7858 7859
imp 7860 89
= 649 6
imp 7862 89
all 7863
imp 7864 89
* 208 142
+ 7866 127
= 7867 599
imp 7868 89
imp 7865 7869
imp 7870 89
* 208 17
+ 7872 5
= 7873 599
imp 7874 89
imp 188 7875
imp 7876 89
= 128 282
imp 7878 89
all 7879
imp 7880 89
= 3562 5
imp 7882 89
all 7883
imp 7884 89
imp 2192 4102
imp 7885 7886
spec 229 142 2077
spec 7887 17 7888
= 752 183
imp 7890 89
all 7891
imp 7892 89
* 6 127
+ 7894 17
= 7895 606
+ 58 142
= 7897 606
imp 7898 451
imp 7896 7899
imp 7893 7900
= 649 386
imp 7902 89
all 7903
imp 7904 89
* 183 5
+ 7906 127
= 7907 777
* 183 1
+ 7909 282
= 7910 777
imp 7911 219
imp 7908 7912
imp 7905 7913
all 7914
= 2334 648
imp 7916 89
all 7917
imp 7918 89
+ 2781 142
= 7920 810
= 674 810
imp 7922 219
imp 7921 7923
imp 7919 7924
all 7925
all 7926
= 656 1885
= 659 1885
imp 7929 219
imp 7928 7930
imp 654 7931
all 7932
all 7933
all 7934
= 656 2113
= 659 2113
imp 7937 219
imp 7936 7938
imp 654 7939
all 7940
all 7941
all 7942
all 7943
spec 668 599 2077
spec 7944 1 7945
spec 7935 5 7946
spec 7927 127 7947
spec 7915 17 7948
spec 7901 142 7949
mp 188 7950 2077
mp 7874 7951 2077
mp 7868 7952 2077
mp 2477 7889 7953
= 2334 183
imp 7955 89
all 7956
imp 7957 89
* 6 282
+ 7959 142
= 7960 606
+ 58 17
= 7962 606
imp 7963 2192
imp 7961 7964
imp 7958 7965
= 2905 386
imp 7967 89
all 7968
imp 7969 89
+ 7906 282
= 7971 777
+ 7909 127
= 7973 777
imp 7974 219
imp 7972 7975
imp 7970 7976
all 7977
+ 1830 1
= 7979 648
imp 7980 89
all 7981
imp 7982 89
+ 2781 599
= 7984 810
imp 7985 7923
imp 7983 7986
all 7987
all 7988
spec 7935 127 7946
spec 7989 5 7990
spec 7978 142 7991
spec 7966 17 7992
mp 7865 7993 2077
mp 7868 7994 2077
mp 7874 7995 2077
mp 7881 7954 7996
mp 7858 2077 7997
+ 7866 5
= 7867 7999
+ 1 142
= 8001 42
imp 8002 7858
= 3551 13
imp 8004 7676
all 8005
spec 46 127 2077
spec 8006 5 8007
spec 8003 7866 8008
= 7960 1
= 7895 7962
refl 142
law 8012
subst 3978 142 17 7997 8013
refl 7873
law 8015
subst 8011 17 142 8014 8016
= 1 7895
subst 8018 7873 599 2077 8016
subst 4648 7873 7999 8017 8019
subst 8010 599 7999 8020 2077
mp 8000 8009 8021
mp 1505 7998 8022
intro 8023
intro 8024
mp 7874 2077 2077
intro 8026
intro 8027
mp 7876 2077 8028
intro 8029
dne 8030
mp 7874 8025 8031
intro 8032
mp 188 2077 2077
intro 8034
intro 8035
mp 7876 2077 8036
intro 8037
dne 8038
mp 188 8033 8039
intro 8040
+ 1788 17
= 8042 606
imp 8043 89
imp 5792 8044
imp 8045 89
subst 8046 282 208 2077 2077
mp 7877 8041 8047
intro 8048
mp 7868 2077 2077
intro 8050
intro 8051
mp 7870 2077 8052
intro 8053
dne 8054
mp 7868 8049 8055
intro 8056
mp 7865 2077 2077
intro 8058
intro 8059
mp 7870 2077 8060
intro 8061
dne 8062
mp 7865 8057 8063
intro 8064
= 2334 5
imp 8066 89
all 8067
imp 8068 89
+ 3306 142
= 8070 606
imp 8071 89
imp 8069 8072
imp 8073 89
subst 8074 282 208 2077 2077
mp 7871 8065 8075
mp 7861 2077 8076
intro 8077
gen 8078
mp 7832 7857 8079
intro 8080
dne 8081
intro 8082
intro 8083
gen 8084
gen 8085
gen 8086
gen 8087
gen 8088
gen 8089
mp 1517 7829 8090
intro 8091
= 1261 142
imp 8093 89
imp 510 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 332 8102
spec 1273 5 2077
spec 8103 1 8104
spec 6992 1 6993
spec 112 1 2077
mp 112 8106 8107
subst 206 0 1 2077 6998
mp 206 2077 8109
intro 8110
mp 4218 8108 8111
mp 332 8105 8112
imp 7339 89
imp 1543 206
imp 1504 89
all 8116
imp 8117 89
imp 447 8118
imp 8119 89
imp 8115 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
spec 8123 5 2077
imp 1463 7541
imp 1504 7444
all 8128
imp 7551 7470
all 8130
all 8131
spec 1474 127 2077
spec 8132 17 8133
spec 8129 5 8134
spec 8127 1 8135
mp 1265 8136 2077
mp 1470 8126 8137
intro 8138
mp 8125 2077 8139
intro 8140
gen 8141
mp 1267 2077 8142
intro 8143
dne 8144
mp 8114 2077 8145
intro 8146
gen 8147
mp 1270 8113 8148
intro 8149
dne 8150
mp 1483 2077 8151
intro 8152
= 0 0
imp 206 8154
* 5 0
+ 8156 1
= 8157 17
imp 8158 89
imp 466 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 332 8164
imp 8165 89
imp 8155 8166
imp 8167 89
spec 1481 0 2077
intro 6998
mp 8155 2077 8170
spec 4219 1 4220
mp 332 8172 2077
subst 1000 1 0 2077 3245
mp 4217 8173 8174
intro 8175
dne 8176
intro 8177
mp 8165 8171 8178
intro 8179
mp 8168 8169 8180
intro 8181
mp 1483 2077 8182
intro 8183
mp 207 8153 8184
intro 8185
dne 8186
gen 8187
gen 8188
mp 1485 8092 8189
intro 8190
spec 4219 17 4220
= 319 183
imp 8193 89
all 8194
imp 8195 89
imp 201 332
imp 8196 8197
spec 4234 208 4235
spec 8198 17 8199
spec 7846 1 7847
mp 112 8201 8107
mp 323 8200 8202
mp 1264 2077 7006
intro 8204
dne 8205
mp 510 8203 8206
mp 580 8192 8207
subst 1276 17 0 2077 5491
mp 6985 8208 8209
intro 8210
dne 8211
intro 8212
mp 1454 2077 8213
spec 1464 1 2077
mp 1265 8215 2077
intro 8216
intro 8217
mp 1467 8214 8218
intro 8219
intro 8220
gen 8221
gen 8222
gen 8223
gen 8224
mp 1475 8191 8225
intro 8226
+ 127 69
+ 0 70
= 8228 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
spec 1359 1 2077
spec 1358 5 8237
+ 142 69
= 8239 8229
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
+ 142 70
= 8228 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
+ 142 163
+ 282 341
= 8255 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
+ 282 163
+ 17 341
= 8264 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
= 8255 8265
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8272 8279
imp 8263 8280
+ 282 1394
= 8282 1406
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
= 8282 1397
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 1404 8296
imp 8289 8297
all 8298
spec 1392 1 2077
spec 1391 5 8300
spec 8299 17 8301
spec 8281 0 8302
+ 127 70
= 8239 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
= 1349 8256
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8272 8318
spec 1416 1 2077
spec 1415 17 8320
spec 8319 5 8321
= 70 282
imp 8323 89
all 8324
imp 8325 89
+ 282 4289
+ 17 5080
= 8327 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 8272
imp 8326 8336
= 341 599
imp 8338 89
all 8339
imp 8340 89
+ 127 7219
+ 17 5116
= 8342 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 1404
imp 8341 8351
all 8352
spec 1426 1 2077
spec 1425 127 8354
spec 8353 17 8355
spec 8337 5 8356
mp 1436 2077 2077
intro 8358
intro 8359
mp 1438 2077 8360
intro 8361
dne 8362
mp 584 2077 2077
intro 8364
intro 8365
mp 1435 8363 8366
intro 8367
dne 8368
mp 584 8357 8369
mp 1371 8370 2077
mp 8311 8322 8371
mp 8254 8303 8372
spec 1429 1 2077
spec 1428 17 8374
mp 1438 2077 4935
intro 8376
dne 8377
mp 503 8375 8378
mp 8246 8373 8379
mp 8236 8238 8380
mp 371 2077 8381
mp 584 2077 8369
imp 1611 503
imp 455 8384
all 8385
imp 8386 89
imp 8326 8387
imp 8388 89
imp 8389 89
imp 4087 8390
mp 8389 2077 2077
intro 8392
intro 8393
mp 8391 2077 8394
intro 8395
dne 8396
mp 8386 2077 2077
intro 8398
intro 8399
mp 8388 8397 8400
intro 8401
dne 8402
spec 8385 1 8403
+ 282 69
= 8405 8229
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
spec 1358 127 8237
= 8405 8247
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
+ 599 163
= 8421 8256
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
= 8421 8265
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8272 8435
imp 8428 8436
+ 606 1394
= 8438 1406
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
= 8438 1397
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 1404 8452
imp 8445 8453
all 8454
spec 1391 127 8300
spec 8455 17 8456
spec 8437 0 8457
+ 282 70
= 8239 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
spec 8319 127 8321
= 7220 8343
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 8272
imp 4068 8475
+ 127 4601
+ 17 7241
= 8477 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 1404
imp 4074 8486
all 8487
spec 1425 142 8354
spec 8488 17 8489
spec 8476 127 8490
mp 455 8491 2077
+ 142 5080
= 8327 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
+ 599 7219
= 8501 8343
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
+ 17 7219
+ 599 5116
= 8509 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8508 8517
+ 17 4601
= 8519 7242
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8485 8526
all 8527
spec 1416 142 2077
spec 8528 127 8529
spec 8518 17 8530
mp 8500 8531 2077
mp 7216 8492 8532
mp 8466 8467 8533
mp 8420 8458 8534
mp 503 8375 2077
mp 8246 8535 8536
mp 8412 8413 8537
mp 584 8404 8538
mp 455 8539 2077
intro 8540
intro 8541
gen 8542
mp 1441 8383 8543
intro 8544
mp 1444 8382 8545
intro 8546
intro 8547
intro 8548
gen 8549
gen 8550
gen 8551
gen 8552
mp 1453 8227 8553
intro 8554
+ 0 1396
= 1395 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
+ 17 7373
= 8564 1350
imp 8565 89
all 8566
imp 8567 89
spec 8561 0 2077
+ 5 7366
= 8570 8229
spec 8566 1 2077
= 8564 1
= 163 1
+ 0 163
= 1 8575
= 8575 1
+ 0 4558
spec 3 4558 2077
= 8575 2
refl 8229
law 8581
subst 8580 70 4558 6319 8582
subst 8577 8578 4558 8579 8583
subst 8576 8229 4558 8584 8582
subst 8574 4558 8229 8585 6319
subst 6318 70 5 2077 6321
subst 1506 70 8229 8586 8587
+ 5 0
add0 5
law 8590
= 8564 25
refl 8570
law 8593
subst 8592 7366 0 7381 8594
subst 8573 8589 5 8591 8595
subst 8573 5 8229 8588 8596
mp 8571 8572 8597
intro 8598
mp 8568 8569 8599
intro 8600
mp 8563 2077 8601
intro 8602
gen 8603
mp 926 2077 8604
intro 8605
dne 8606
intro 8607
gen 8608
gen 8609
mp 1430 8555 8610
intro 8611
+ 127 5080
= 7208 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
+ 142 5116
= 7220 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
+ 599 4601
+ 282 7241
= 8629 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
* 606 436
+ 282 8638
= 8639 8621
imp 8640 89
all 8641
imp 8642 89
spec 8635 69 2077
* 599 69
+ 142 8645
* 599 70
+ 127 8647
= 8646 8648
spec 8641 70 2077
= 8639 1
* 6536 5
+ 142 8652
* 2830 17
+ 282 8654
= 8655 1
+ 282 6536
= 8657 1
= 7208 1
+ 127 6537
* 2830 5
+ 142 8661
= 8662 1
* 1 5482
+ 8664 127
* 606 163
+ 142 8666
= 1 8667
= 8667 1
+ 127 8664
= 143 8001
spec 15 127 2077
spec 8671 8664 8672
= 8667 143
= 8666 1
* 599 4558
* 606 1866
= 8677 1
* 1 6536
* 5 2830
= 8680 59
= 5116 3364
spec 66 599 2077
spec 8682 17 8683
refl 8679
law 8685
subst 8681 6536 5482 8684 8686
* 3341 17
* 845 1
* 5 5116
= 8689 8690
spec 85 599 3474
spec 8691 17 8692
* 5080 17
* 7219 127
= 8695 1788
spec 8682 1 8683
refl 8694
law 8698
subst 8696 5080 3341 8697 8699
= 1 8695
* 7219 1
* 606 59
= 8702 8703
* 4601 1
* 777 59
= 8705 8706
all 8707
spec 86 599 2077
spec 8708 1 8709
spec 8704 17 8710
subst 8701 8694 8676 8711 8699
subst 8678 8694 8688 8700 8712
subst 8678 8688 8679 8693 8713
subst 8678 8679 8664 8687 8714
= 8666 5116
refl 8647
law 8717
subst 8716 70 4558 6319 8718
subst 8675 8676 8664 8715 8719
refl 8648
law 8721
subst 8674 8647 8664 8720 8722
subst 8669 8670 8665 8673 8723
subst 8668 8648 8665 8724 8722
= 8662 143
= 8661 1
* 5482 1
* 5316 5
= 8729 1
* 17 3341
* 127 845
= 8732 1
* 4558 599
spec 6794 599 6795
* 70 599
* 163 606
= 8737 3364
refl 8736
law 8739
subst 8738 70 4558 6319 8740
= 1 8737
spec 4581 599 6805
subst 8742 8736 8731 8743 8740
subst 8733 8736 8734 8741 8744
subst 8733 8734 8664 8735 8745
* 17 5080
* 127 7219
= 8748 341
refl 8747
law 8750
subst 8749 5080 3341 8697 8751
* 5316 1
* 127 5116
= 8753 8754
spec 6803 599 6804
spec 8755 1 8756
subst 8730 8747 8731 8752 8757
subst 8730 8731 8664 8746 8758
= 8661 64
refl 6537
law 8761
subst 8760 6536 5482 8684 8762
subst 8727 8728 8664 8759 8763
refl 8660
law 8765
subst 8726 6537 8664 8764 8766
subst 8663 8670 8665 8673 8767
subst 8663 8665 8648 8725 8768
+ 142 64
= 7208 8770
= 1 2830
refl 6536
law 8773
subst 8772 6536 282 2077 8774
refl 1364
law 8776
subst 8771 282 6536 8775 8777
subst 8659 8660 8648 8769 8778
subst 8658 1364 8648 8779 2077
+ 282 4558
= 8655 8781
refl 8653
law 8783
subst 8782 6536 282 2077 8784
subst 8656 1362 8648 8780 8785
* 5 5482
+ 8787 142
= 1 8655
+ 142 8787
spec 3552 8787 3553
= 8655 2473
= 8654 1
* 5482 5
* 5316 17
= 8795 1
* 17 949
* 17 606
* 127 8798
= 8799 1
* 6197 599
= 6787 6810
spec 4582 17 4583
spec 8802 599 8803
* 69 599
* 436 606
= 8806 3364
refl 8805
law 8808
subst 8807 69 6197 6200 8809
= 1 8806
= 1585 6751
spec 6803 5 6804
spec 8812 599 8813
subst 8811 8805 8797 8814 8809
subst 8800 8805 8801 8810 8815
subst 8800 8801 8787 8804 8816
* 17 4289
* 127 4290
= 8819 341
spec 8682 5 8683
refl 8818
law 8822
subst 8820 4289 949 8821 8823
spec 8755 5 8756
subst 8796 8818 8797 8824 8825
subst 8796 8797 8787 8817 8826
= 8654 4558
refl 8652
law 8829
subst 8828 6536 5482 8684 8830
subst 8793 8794 8787 8827 8831
subst 8792 8652 8787 8832 8784
subst 8656 8790 8788 8791 8833
subst 8789 8653 8788 8834 8784
= 8639 2473
= 8638 1
* 599 6197
* 606 1631
= 8839 1
* 5 6536
* 17 2830
= 8842 70
refl 8841
law 8844
subst 8843 6536 5482 8684 8845
* 949 17
* 8798 1
* 17 5116
= 8848 8849
spec 4582 599 4583
spec 8850 17 8851
* 4289 17
* 4290 127
= 8854 1788
refl 8853
law 8856
subst 8855 4289 949 8821 8857
= 1 8854
* 4290 1
* 606 70
= 8860 8861
spec 8708 5 8709
spec 8862 17 8863
subst 8859 8853 8838 8864 8857
subst 8840 8853 8847 8858 8865
subst 8840 8847 8841 8852 8866
subst 8840 8841 8787 8846 8867
= 8638 5116
refl 8645
law 8870
subst 8869 69 6197 6200 8871
subst 8837 8838 8787 8868 8872
refl 8646
law 8874
subst 8836 8645 8787 8873 8875
subst 8651 8790 8788 8791 8876
subst 8651 8788 8653 8835 8877
subst 8651 8653 8648 8786 8878
mp 8649 8650 8879
intro 8880
mp 8643 8644 8881
intro 8882
mp 8637 2077 8883
intro 8884
gen 8885
mp 1367 2077 8886
intro 8887
dne 8888
mp 8628 2077 8889
intro 8890
gen 8891
mp 1370 2077 8892
intro 8893
dne 8894
mp 8620 2077 8895
intro 8896
gen 8897
mp 1420 2077 8898
intro 8899
dne 8900
intro 8901
intro 8902
gen 8903
gen 8904
gen 8905
gen 8906
mp 1427 8612 8907
intro 8908
spec 7214 1 2077
= 1397 1395
spec 7202 5 2077
+ 142 6529
= 1 8913
refl 1395
law 8915
subst 8914 1395 1397 2077 8916
mp 8911 8912 8917
intro 8918
mp 7204 8910 8919
intro 8920
mp 7216 2077 8921
intro 8922
gen 8923
mp 1400 2077 8924
intro 8925
dne 8926
mp 7207 2077 8927
intro 8928
gen 8929
mp 1403 2077 8930
intro 8931
dne 8932
intro 8933
gen 8934
gen 8935
gen 8936
mp 1417 8909 8937
intro 8938
= 8327 8613
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
= 8501 8621
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
+ 606 4601
= 8954 8630
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
* 810 5
+ 777 8962
+ 599 4606
= 8963 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
* 777 148
+ 606 8972
= 8973 8630
imp 8974 89
all 8975
imp 8976 89
spec 8969 150 2077
* 606 150
+ 599 8979
* 606 25
+ 142 8981
= 8980 8982
spec 8975 25 2077
= 8973 1
+ 599 2830
+ 8986 7219
* 777 142
+ 606 8988
* 777 17
+ 8989 8990
= 8991 1
+ 282 4290
+ 8993 7219
+ 599 2871
+ 8995 8990
= 8996 1
+ 7220 4290
+ 599 8990
+ 8999 2871
= 9000 1
+ 8621 4290
+ 282 4601
+ 9003 2871
= 9004 1
+ 8798 142
+ 3364 9006
* 777 150
+ 282 9008
= 1 9009
= 9009 1
+ 3364 8798
+ 142 9012
+ 1742 4564
+ 282 9014
= 9015 1
+ 142 8798
+ 3364 9017
+ 282 4564
+ 1742 9019
+ 1742 1
= 9020 9021
spec 3552 8798 3553
refl 9018
law 9024
subst 9022 9017 9006 9023 9025
+ 282 9021
+ 1742 2473
= 9027 9028
spec 3565 3364 3566
spec 9029 8798 9030
subst 9016 9018 9007 9026 9031
= 9009 2473
= 9008 1
* 606 42
+ 5 127
* 777 9036
= 9037 1
+ 5116 4290
+ 4601 2871
= 9040 1
+ 3364 4290
+ 1742 2871
= 9043 9021
* 1 777
= 7241 9045
spec 66 606 2077
spec 9046 17 9047
refl 9042
law 9049
subst 9044 4290 8798 9048 9050
+ 1 2871
= 9040 9052
spec 9046 1 9047
refl 9039
law 9055
subst 9053 5116 3364 9054 9056
subst 9041 9042 9012 9051 9057
* 777 8
+ 4601 7241
= 9059 9060
* 810 8
+ 8962 4606
= 9062 9063
all 9064
spec 74 606 2077
spec 9065 1 9066
spec 9061 17 9067
subst 9038 9039 9012 9058 9068
= 9008 7241
spec 3574 1 3575
refl 8981
law 9072
subst 9070 25 42 9071 9073
subst 9034 9035 9012 9069 9074
refl 8982
law 9076
subst 9033 8981 9012 9075 9077
subst 9011 9013 9007 9032 9078
subst 9010 8982 9007 9079 9077
+ 3364 142
+ 9081 8798
+ 1742 282
+ 9083 4564
= 9084 1
+ 9083 1
= 9086 9028
+ 4572 5
+ 9088 1
+ 4572 8
= 9089 9090
all 9091
spec 23 3364 2077
spec 9092 142 9093
spec 9087 8798 9094
subst 9085 9018 9007 9026 9095
+ 9081 4290
+ 9083 2871
= 9098 9086
refl 9097
law 9100
subst 9099 4290 8798 9048 9101
= 9004 9052
= 9003 1
+ 142 3364
spec 3552 3364 3553
= 9003 2473
refl 8621
law 9108
subst 9107 5116 3364 9054 9109
subst 9104 9105 9081 9106 9110
refl 9002
law 9112
subst 9103 8621 9081 9111 9113
subst 9005 9097 9082 9102 9114
subst 9005 9082 9007 9096 9115
subst 9005 9007 8982 9080 9116
= 9000 9052
refl 8998
law 9119
subst 9118 7220 8621 2077 9120
subst 9001 9002 8982 9117 9121
+ 8798 282
+ 845 9123
= 1 9000
+ 845 282
+ 9126 8798
+ 4285 599
+ 9128 4564
= 9129 1
+ 282 8798
+ 845 9131
+ 599 4564
+ 4285 9133
+ 4285 1
= 9134 9135
+ 1 599
= 3562 9137
spec 15 282 2077
spec 9138 8798 9139
refl 9132
law 9141
subst 9136 9131 9123 9140 9142
+ 9128 1
+ 4285 3562
= 9144 9145
+ 3741 5
+ 9147 1
+ 3741 8
= 9148 9149
all 9150
spec 23 845 2077
spec 9151 282 9152
spec 9146 8798 9153
subst 9130 9132 9124 9143 9154
+ 9126 4290
+ 9128 2871
= 9157 9144
refl 9156
law 9159
subst 9158 4290 8798 9048 9160
= 8999 1
+ 282 845
spec 9138 845 9139
= 8999 3562
spec 9046 5 9047
refl 7220
law 9167
subst 9165 7219 845 9166 9168
subst 9162 9163 9126 9164 9169
subst 9118 7220 9126 9170 9120
subst 9001 9156 9127 9161 9171
subst 9001 9127 9124 9155 9172
subst 9125 8998 9124 9173 9120
+ 9123 845
+ 4564 599
+ 9176 4285
= 9177 1
+ 8798 9126
+ 4564 9135
+ 4564 1
+ 4285 9181
= 9180 9182
+ 4568 8
+ 4568 1
+ 5 9185
= 9184 9186
all 9187
spec 34 8798 2077
spec 9188 845 9189
spec 9183 282 9190
+ 8798 9163
+ 599 4285
+ 4564 9193
= 9194 9181
refl 9192
law 9196
subst 9195 9163 9126 9164 9197
+ 9176 1
+ 4564 3562
= 9199 9200
+ 4568 5
+ 9202 1
= 9203 9184
all 9204
spec 23 8798 2077
spec 9205 282 9206
spec 9201 845 9207
subst 9178 9192 9179 9198 9208
subst 9178 9179 9124 9191 9209
+ 9123 7219
+ 9176 8990
= 9212 9199
refl 9211
law 9214
subst 9213 7219 845 9166 9215
+ 1 8990
= 8996 9217
= 8995 1
= 8995 3562
refl 8993
law 9221
subst 9220 4290 8798 9048 9222
subst 9219 9131 9123 9140 9223
refl 8994
law 9225
subst 9218 8993 9123 9224 9226
subst 8997 9211 9175 9216 9227
subst 8997 9175 9124 9210 9228
subst 8997 9124 8998 9174 9229
subst 8997 8998 8982 9122 9230
= 8991 9217
refl 8987
law 9233
subst 9232 8986 8993 2077 9234
subst 8992 8994 8982 9231 9235
+ 5316 599
+ 845 9237
= 1 8991
+ 9237 845
* 142 777
+ 9241 606
+ 9242 4285
= 9243 1
+ 845 599
+ 5316 9245
+ 9241 9135
+ 9241 1
+ 4285 9248
= 9247 9249
* 282 810
+ 9251 8
+ 9251 1
+ 5 9253
= 9252 9254
all 9255
spec 34 5316 2077
spec 9256 845 9257
spec 9250 599 9258
+ 599 845
+ 5316 9260
+ 606 4285
+ 9241 9262
= 9263 9248
+ 1 606
= 5775 9265
spec 15 599 2077
spec 9266 845 9267
refl 9261
law 9269
subst 9264 9260 9245 9268 9270
+ 9242 1
+ 9241 5775
= 9272 9273
+ 9251 5
+ 9275 1
= 9276 9252
all 9277
spec 23 5316 2077
spec 9278 599 9279
spec 9274 845 9280
subst 9244 9261 9246 9271 9281
subst 9244 9246 9238 9259 9282
+ 9237 7219
+ 9242 8990
= 9285 9272
refl 9284
law 9287
subst 9286 7219 845 9166 9288
= 8989 1
+ 599 5316
spec 9266 5316 9267
= 8989 5775
spec 9046 127 9047
refl 8986
law 9295
subst 9293 2830 5316 9294 9296
subst 9290 9291 9237 9292 9297
subst 9232 8986 9237 9298 9234
subst 8992 9284 9240 9289 9299
subst 8992 9240 9238 9283 9300
subst 9239 8987 9238 9301 9234
+ 845 5316
+ 599 9303
+ 4285 9241
+ 606 9305
= 9306 1
+ 845 9291
+ 606 9241
+ 4285 9309
= 9310 9135
refl 9308
law 9312
subst 9311 9291 9237 9292 9313
+ 606 9135
+ 4285 5775
= 9315 9316
+ 777 8
+ 5 5784
= 9318 9319
all 9320
spec 34 599 2077
spec 9321 845 9322
spec 9317 5316 9323
subst 9307 9308 9238 9314 9324
= 8973 5775
= 8972 1
* 606 9036
* 777 3538
= 9329 1
+ 7219 2830
+ 8990 8988
= 9332 1
+ 845 2830
+ 4285 8988
= 9335 9135
refl 9334
law 9337
subst 9336 2830 5316 9294 9338
+ 1 8988
= 9332 9340
refl 9331
law 9342
subst 9341 7219 845 9166 9343
subst 9333 9334 9303 9339 9344
* 777 25
+ 8990 7241
= 9346 9347
spec 9065 5 9066
spec 9348 127 9349
subst 9330 9331 9303 9345 9350
= 8972 7241
spec 8671 5 8672
refl 8979
law 9354
subst 9352 150 9036 9353 9355
subst 9327 9328 9303 9351 9356
refl 8980
law 9358
subst 9326 8979 9303 9357 9359
subst 8985 9304 9238 9325 9360
subst 8985 9238 8987 9302 9361
subst 8985 8987 8982 9236 9362
mp 8983 8984 9363
intro 9364
mp 8977 8978 9365
intro 9366
mp 8971 2077 9367
intro 9368
gen 9369
mp 8624 2077 9370
intro 9371
dne 9372
mp 8961 2077 9373
intro 9374
gen 9375
mp 8627 2077 9376
intro 9377
dne 9378
mp 8953 2077 9379
intro 9380
gen 9381
mp 1367 2077 9382
intro 9383
dne 9384
mp 8946 2077 9385
intro 9386
gen 9387
mp 1370 2077 9388
intro 9389
dne 9390
intro 9391
intro 9392
gen 9393
gen 9394
gen 9395
gen 9396
mp 1393 8939 9397
intro 9398
+ 127 161
= 1396 9400
imp 9401 89
all 9402
imp 9403 89
= 1396 161
imp 9405 89
all 9406
imp 9407 89
= 1363 3626
imp 9409 89
all 9410
imp 9411 89
imp 9412 5053
imp 2632 9413
= 5080 18
imp 9415 89
all 9416
imp 9417 89
imp 9418 5088
imp 5093 9419
all 9420
spec 1347 127 2077
spec 9421 17 9422
spec 9414 163 9423
= 163 163
spec 9406 5 2077
refl 163
law 9427
mp 9425 9426 9428
intro 9429
mp 9408 9424 9430
= 341 1349
spec 9402 1 2077
= 1 9400
refl 1349
law 9435
subst 9434 1349 1350 2077 9436
+ 0 1394
= 1 9438
= 9438 1
+ 0 1788
spec 3 1788 2077
= 9438 2
refl 1350
law 9444
subst 9443 341 1788 3481 9445
subst 9440 9441 1788 9442 9446
subst 9439 1350 1788 9447 9445
subst 2715 1788 1350 9448 3481
subst 2715 1350 1349 9437 9449
mp 9432 9433 9450
intro 9451
mp 9404 9431 9452
mp 1421 2077 9453
intro 9454
gen 9455
mp 1353 2077 9456
intro 9457
dne 9458
mp 345 2077 9459
intro 9460
gen 9461
mp 1356 2077 9462
intro 9463
dne 9464
intro 9465
gen 9466
gen 9467
mp 1360 9399 9468
intro 9469
+ 5 17
= 341 9471
imp 9472 89
all 9473
imp 9474 89
= 1396 18
imp 9476 89
all 9477
imp 9478 89
imp 9479 1877
imp 6119 9480
= 1363 18
imp 9482 89
all 9483
imp 9484 89
imp 9485 2632
imp 6128 9486
all 9487
spec 1342 17 2077
spec 9488 1 9489
spec 9481 5 9490
mp 1042 9491 2077
spec 7503 1 7504
subst 1877 8 13 9493 2077
mp 9475 9492 9494
intro 9495
intro 9496
gen 9497
gen 9498
gen 9499
mp 1348 9470 9500
intro 9501
+ 127 17
= 1396 9503
imp 9504 89
all 9505
imp 3969 89
+ 142 127
+ 9508 1
= 9509 142
imp 9510 89
all 9511
imp 9512 89
spec 102 142 2077
subst 5093 0 17 8209 9514
intro 9515
= 128 0
imp 9517 89
all 9518
imp 9519 89
spec 1249 17 2077
+ 127 142
+ 9522 1
+ 0 142
= 9523 9524
imp 9525 89
all 9526
imp 9527 89
+ 0 5
= 3627 9529
imp 9530 89
all 9531
imp 9532 89
= 143 0
imp 9534 89
all 9535
imp 9536 89
imp 9533 9537
+ 562 1
= 9539 18
imp 9540 89
all 9541
imp 9542 89
= 2473 17
imp 9544 89
all 9545
imp 9546 89
imp 9543 9547
all 9548
spec 181 17 2077
spec 9549 0 9550
spec 9538 127 9551
= 9509 9524
imp 9553 89
all 9554
imp 9555 89
= 9523 9508
imp 9557 89
all 9558
imp 9559 89
+ 142 282
+ 9561 1
+ 282 142
= 9562 9563
imp 9564 89
all 9565
imp 9566 89
+ 9563 1
= 9568 5
imp 9569 89
all 9570
imp 9571 89
= 9562 5
imp 9573 89
all 9574
imp 9575 89
imp 9572 9576
imp 9567 9577
+ 0 127
+ 282 599
+ 9580 1
= 9581 17
imp 9582 89
all 9583
imp 9584 89
= 9581 5
imp 9586 89
all 9587
imp 9588 89
imp 123 9589
imp 9585 9590
all 9591
+ 17 127
spec 140 9593 2077
spec 9592 9503 9594
spec 9578 9579 9595
= 9593 9503
= 9522 1
imp 9598 9576
spec 125 9593 2077
spec 9599 9503 9600
= 1 9508
spec 8671 17 8672
refl 9503
law 9604
subst 9602 9503 9593 9603 9605
mp 9597 9601 9606
mp 9560 9596 9607
= 143 9524
imp 9609 89
all 9610
imp 9611 89
= 9568 282
imp 9613 89
all 9614
imp 9615 89
= 2473 5
imp 9617 89
all 9618
imp 9619 89
imp 9620 9572
imp 9616 9621
+ 599 282
+ 9623 1
= 9624 17
imp 9625 89
all 9626
imp 9627 89
= 9624 5
imp 9629 89
all 9630
imp 9631 89
imp 123 9632
imp 9628 9633
all 9634
spec 140 9503 2077
spec 9635 127 9636
spec 9622 9579 9637
mp 9513 9638 2077
= 127 9579
imp 2144 9620
spec 125 127 2077
spec 9641 9579 9642
= 1 9524
spec 3 127 2077
refl 9579
law 9646
subst 9644 9579 127 9645 9647
mp 9640 9643 9648
mp 9612 9639 9649
mp 9556 9608 9650
mp 9528 9552 9651
mp 9520 9521 9652
mp 1275 9516 9653
intro 9654
= 7647 142
imp 9656 89
all 9657
imp 9658 89
= 9509 1361
imp 9660 89
all 9661
imp 9662 89
= 9568 6536
imp 9664 89
all 9665
imp 9666 89
+ 6536 1
= 9668 5
imp 9669 89
all 9670
imp 9671 89
imp 9672 9572
imp 9667 9673
spec 9635 1396 9636
spec 9674 127 9675
= 9503 1396
= 9508 1
imp 9678 9572
spec 125 9503 2077
spec 9679 1396 9680
= 1 1361
refl 1396
law 9683
subst 9682 1396 9503 2077 9684
mp 9677 9681 9685
mp 9663 9676 9686
= 7433 142
imp 9688 89
all 9689
imp 9690 89
= 7647 6529
imp 9692 89
all 9693
imp 9694 89
= 9668 2647
imp 9696 89
all 9697
imp 9698 89
+ 2647 1
= 9700 5
imp 9701 89
all 9702
imp 9703 89
imp 9704 9672
imp 9699 9705
+ 2830 1
= 9707 17
imp 9708 89
all 9709
imp 9710 89
= 9707 5
imp 9712 89
all 9713
imp 9714 89
imp 123 9715
imp 9711 9716
all 9717
spec 140 1396 2077
spec 9718 1394 9719
spec 9706 127 9720
= 2473 282
imp 9722 89
all 9723
imp 9724 89
= 3562 599
imp 9726 89
all 9727
imp 9728 89
= 9668 4289
imp 9730 89
all 9731
imp 9732 89
imp 123 9733
imp 9729 9734
= 5775 606
imp 9736 89
all 9737
imp 9738 89
+ 4290 1
= 9740 7219
imp 9741 89
all 9742
imp 9743 89
imp 123 9744
imp 9739 9745
all 9746
= 5784 127
imp 9748 89
all 9749
imp 9750 89
+ 8990 1
= 9752 163
imp 9753 89
all 9754
imp 9755 89
imp 123 9756
imp 9751 9757
all 9758
all 9759
spec 172 142 2077
spec 9760 142 9761
spec 9747 1 9762
spec 9735 5 9763
spec 107 142 2077
mp 9725 9764 9765
imp 375 367
spec 221 5 2077
spec 9767 1 9768
mp 215 9769 2077
mp 219 9766 9770
mp 9695 9721 9771
= 1394 127
= 6529 1
imp 9774 9704
spec 125 1394 2077
spec 9775 127 9776
mp 9773 9777 2077
mp 9691 9772 9778
mp 9659 9687 9779
mp 9513 9655 9780
mp 9507 2077 9781
intro 9782
= 5080 142
imp 9784 89
all 9785
imp 9786 89
spec 9785 1 2077
= 7200 9508
+ 1 4289
= 9790 8001
= 4289 142
imp 9791 9792
+ 1 4290
= 9794 13
= 4290 5
imp 9795 9796
all 9797
spec 46 1363 2077
spec 9798 127 9799
spec 9793 142 9800
= 8327 1
+ 6529 1363
+ 2647 4289
= 9804 1
* 282 25
* 599 150
= 9807 1
= 9807 5080
refl 9806
law 9810
subst 9809 25 5 2077 9811
subst 9808 1361 9508 2077 9812
= 1 9807
* 599 128
+ 2647 5080
= 9815 9816
* 606 8
+ 7219 5116
= 9818 9819
all 9820
spec 74 282 2077
spec 9821 17 9822
spec 9817 1 9823
subst 9814 9806 9803 9824 9811
subst 9805 9806 9508 9813 9825
= 8327 9790
= 1 2647
refl 6529
law 9829
subst 9828 6529 142 2077 9830
refl 7200
law 9832
subst 9827 142 6529 9831 9833
subst 9802 9803 9508 9826 9834
mp 9789 9801 9835
mp 3967 9788 9836
intro 9837
mp 9787 2077 9838
intro 9839
gen 9840
mp 122 2077 9841
intro 9842
dne 9843
mp 9507 2077 9844
intro 9845
mp 215 9783 9846
intro 9847
dne 9848
mp 9507 2077 9849
intro 9850
gen 9851
mp 9506 2077 9852
intro 9853
dne 9854
mp 6119 2077 9855
intro 9856
gen 9857
mp 344 2077 9858
intro 9859
dne 9860
intro 9861
intro 9862
gen 9863
gen 9864
gen 9865
mp 1343 9502 9866
intro 9867
mp 1318 2077 2077
intro 9869
intro 9870
mp 1320 2077 9871
intro 9872
dne 9873
mp 371 2077 2077
intro 9875
intro 9876
mp 1317 9874 9877
intro 9878
dne 9879
mp 371 2077 9880
mp 1320 2077 4935
intro 9882
dne 9883
mp 503 2077 9884
imp 584 503
imp 455 9886
all 9887
imp 9888 89
imp 6212 9889
imp 9890 89
imp 9891 89
imp 4087 9892
mp 9891 2077 2077
intro 9894
intro 9895
mp 9893 2077 9896
intro 9897
dne 9898
mp 9888 2077 2077
intro 9900
intro 9901
mp 9890 9899 9902
intro 9903
dne 9904
spec 9887 1 9905
mp 584 9906 2077
mp 503 9907 2077
intro 9908
intro 9909
gen 9910
mp 1324 9885 9911
intro 9912
mp 1327 9881 9913
intro 9914
intro 9915
gen 9916
gen 9917
gen 9918
mp 1334 9868 9919
intro 9920
imp 1289 89
all 9922
imp 9923 89
imp 7425 89
all 9925
imp 9926 89
spec 9925 1 2077
imp 1463 7425
imp 1504 7456
all 9930
imp 7551 7482
all 9932
all 9933
spec 1293 127 2077
spec 9934 17 9935
spec 9931 5 9936
spec 9929 1 9937
mp 1265 9938 2077
mp 1289 9928 9939
intro 9940
mp 9927 2077 9941
intro 9942
gen 9943
mp 1267 2077 9944
intro 9945
dne 9946
mp 9924 2077 9947
intro 9948
gen 9949
mp 1270 8113 9950
intro 9951
dne 9952
mp 1310 2077 9953
intro 9954
= 5 5
imp 206 9956
+ 59 17
= 9958 17
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 201 9963
imp 9964 89
imp 332 9965
imp 9966 89
imp 9957 9967
imp 9968 89
spec 1308 5 2077
intro 3461
mp 9957 2077 9971
mp 9966 9972 8178
intro 9973
mp 9969 9970 9974
intro 9975
mp 1310 2077 9976
intro 9977
mp 207 9955 9978
intro 9979
dne 9980
gen 9981
gen 9982
mp 1312 9921 9983
intro 9984
mp 1277 2077 8213
mp 510 2077 8206
spec 1280 5 2077
mp 1264 2077 7566
intro 9989
dne 9990
mp 1262 9988 9991
intro 9992
mp 1282 9987 9993
intro 9994
intro 9995
mp 1286 9986 9996
intro 9997
intro 9998
gen 9999
gen 10000
gen 10001
gen 10002
mp 1294 9985 10003
intro 10004
spec 425 1 2077
mp 332 10006 2077
imp 7333 89
all 10008
imp 10009 89
imp 7346 89
all 10011
imp 10012 89
subst 1203 5 208 2077 3461
= 7 183
imp 10015 89
all 10016
imp 10017 89
+ 7909 5
= 10019 142
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10018 10024
imp 10025 89
imp 10026 89
all 10027
spec 403 1 2077
spec 402 17 10029
+ 2781 1
= 10031 282
imp 10032 89
imp 6960 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
= 7 650
imp 10042 89
all 10043
imp 10044 89
+ 655 1
= 10046 599
imp 10047 89
imp 10045 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
spec 10054 1 2077
imp 673 10021
imp 10058 89
spec 10036 5 2077
mp 673 2077 2077
mp 10020 10061 2077
intro 10062
mp 10059 10060 10063
intro 10064
mp 10038 10057 10065
intro 10066
mp 10056 2077 10067
intro 10068
gen 10069
mp 10022 2077 10070
intro 10071
dne 10072
intro 10073
mp 10023 2077 2077
intro 10075
intro 10076
mp 10025 2077 10077
intro 10078
dne 10079
mp 10023 10074 10080
intro 10081
mp 10018 2077 2077
intro 10083
intro 10084
mp 10025 2077 10085
intro 10086
dne 10087
mp 10018 10082 10088
intro 10089
mp 10026 10090 2077
mp 10041 2077 10091
intro 10092
gen 10093
mp 10028 10030 10094
intro 10095
dne 10096
subst 10013 208 5 10014 10097
mp 10010 2077 10098
intro 10099
gen 10100
mp 211 10007 10101
intro 10102
dne 10103
intro 10104
gen 10105
gen 10106
mp 1274 10005 10107
intro 10108
mp 102 2077 6645
spec 92 1 2077
mp 92 2077 10111
intro 2077
intro 10113
gen 10114
mp 1253 10112 10115
intro 10116
mp 1256 10110 10117
intro 10118
gen 10119
mp 1260 10109 10120
intro 10121
spec 229 1 2077
spec 228 0 10123
mp 1248 10124 2077
mp 112 10125 8107
intro 10126
gen 10127
mp 1250 10122 10128
intro 10129
mp 1003 2077 2077
intro 10131
intro 10132
mp 1005 2077 10133
intro 10134
dne 10135
spec 1002 5 10136
mp 927 10137 2077
= 51 5
= 51 1
imp 10140 89
imp 998 10141
spec 204 51 2077
spec 10142 5 10143
mp 1127 2077 2077
intro 10145
intro 10146
mp 1208 2077 10147
intro 10148
dne 10149
mp 1127 10144 10150
subst 1203 5 51 2077 3461
mp 10139 10151 10152
intro 10153
mp 1118 10138 10154
intro 10155
mp 1237 2077 10156
mp 1238 10157 6371
intro 10158
intro 10159
intro 10160
gen 10161
gen 10162
mp 1245 10130 10163
intro 10164
imp 466 1235
all 10166
all 10167
= 7 6
imp 10169 89
all 10170
imp 10171 89
imp 10018 1235
spec 10167 208 2077
spec 10173 1 10174
spec 107 208 2077
mp 10172 10175 10176
gen 10177
intro 10178
all 10173
imp 10167 10180
all 10181
= 7 0
imp 10183 89
all 10184
imp 10185 89
imp 10186 1235
all 10187
ind 10167
spec 196 1 2077
imp 112 201
imp 266 10191
spec 6975 0 6976
spec 10192 1 10193
mp 10186 10194 2077
mp 112 10195 8107
mp 195 10190 10196
intro 10197
dne 10198
intro 10199
gen 10200
mp 10188 10189 10201
spec 1037 1 2077
imp 10141 998
imp 332 10204
spec 225 51 2077
spec 10205 1 10206
mp 332 10207 8112
refl 51
law 10209
subst 946 51 1 2077 10210
mp 946 2077 10211
intro 10212
mp 10141 10208 10213
mp 998 10203 10214
mp 1007 10215 2077
imp 3955 89
imp 510 1235
spec 10218 1 2077
mp 466 10219 2077
spec 10142 1 10143
mp 998 10221 2077
subst 1000 1 51 2077 3245
mp 10140 10222 10223
intro 10224
mp 999 10220 10225
imp 584 89
imp 1006 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
spec 10230 1 2077
imp 1042 927
imp 6212 10234
spec 1045 5 4090
spec 10235 17 10236
mp 371 10237 2077
mp 6212 10238 2077
mp 503 4941 10239
intro 10240
mp 3953 10233 10241
intro 10242
intro 10243
mp 1230 2077 9877
intro 10245
dne 10246
mp 371 10244 10247
intro 10248
mp 1230 2077 4943
intro 10250
dne 10251
mp 1006 10249 10252
intro 10253
mp 1231 10254 2077
mp 10232 2077 10255
intro 10256
gen 10257
mp 1233 10226 10258
intro 10259
dne 10260
intro 10261
mp 466 2077 2077
intro 10263
intro 10264
mp 1028 2077 10265
intro 10266
dne 10267
mp 466 10262 10268
intro 10269
mp 998 2077 2077
intro 10271
intro 10272
mp 1028 2077 10273
intro 10274
dne 10275
mp 998 10270 10276
intro 10277
mp 1029 2077 2077
intro 10279
intro 10280
mp 1031 2077 10281
intro 10282
dne 10283
mp 1029 10278 10284
intro 10285
mp 1031 2077 9877
intro 10287
dne 10288
mp 371 10286 10289
intro 10290
mp 1032 10291 2077
mp 10217 2077 10292
intro 10293
gen 10294
mp 1034 10216 10295
intro 10296
dne 10297
mp 1234 2077 10298
intro 10299
imp 92 89
imp 1006 10301
imp 10302 89
spec 1232 1 2077
mp 92 4941 10111
intro 10305
mp 10303 10304 10306
intro 10307
mp 1234 2077 10308
intro 10309
mp 1007 10300 10310
intro 10311
dne 10312
mp 1234 2077 10313
intro 10314
* 246 1
= 10316 5
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 1229 10321
imp 10322 89
spec 1232 246 2077
mp 1229 2077 2077
spec 102 246 2077
subst 10320 0 1 8174 10326
mp 10320 10325 10327
intro 10328
mp 10323 10324 10329
intro 10330
mp 1234 2077 10331
intro 10332
mp 207 10315 10333
intro 10334
dne 10335
intro 10336
intro 10337
imp 1458 1235
spec 10339 1 2077
imp 136 201
imp 827 10341
spec 6975 5 6976
spec 10342 17 10343
mp 466 10344 2077
= 752 6
imp 10346 89
all 10347
imp 10348 89
imp 10349 136
spec 355 5 2077
spec 10350 17 10351
mp 673 10352 2077
mp 462 10345 10353
mp 510 10340 10354
intro 10355
gen 10356
mp 10167 10338 10357
intro 10358
gen 10359
intro 10360
gen 10361
mp 10182 10202 10362
mp 10168 10179 10363
mp 1236 10165 10364
intro 10365
= 8 51
imp 10367 89
all 10368
imp 10369 89
imp 1222 89
imp 10370 10371
imp 998 10372
all 10373
s 246
+ 10375 1
* 246 246
= 10376 10377
imp 10378 89
all 10379
imp 10380 89
= 10376 1068
imp 10382 89
all 10383
imp 10384 89
imp 219 10371
imp 998 10386
all 10387
imp 10388 1229
imp 10385 10389
imp 1218 10390
spec 1213 246 2077
spec 10391 51 10392
+ 246 0
= 10394 246
spec 1216 0 2077
= 10394 1
+ 51 51
= 1 10398
= 10398 1
+ 51 0
s 10401
= 10402 208
add0 51
law 10404
refl 10402
law 10406
subst 10403 10401 51 10405 10407
addS 51 0
law 10409
subst 10400 10402 246 10408 10410
refl 10398
law 10412
subst 10399 10398 246 10411 10413
refl 246
law 10415
subst 1223 246 10398 10414 10416
+ 10398 0
add0 10398
law 10419
+ 1 0
= 10394 10421
refl 10394
law 10423
subst 10422 246 10398 10414 10424
subst 10397 10418 10398 10420 10425
subst 10397 10398 246 10417 10426
mp 10395 10396 10427
intro 10428
mp 1218 10393 10429
+ 10375 51
= 10431 10377
spec 10379 51 2077
= 10431 1
+ 51 10398
+ 51 10435
= 1 10377
= 10377 1
* 10398 10398
= 10439 1
+ 10398 10398
+ 10398 1
+ 51 319
= 10442 10443
+ 51 5
+ 10445 1
+ 51 8
= 10446 10447
all 10448
spec 23 51 2077
spec 10449 51 10450
spec 10444 10398 10451
* 51 10398
+ 10453 10453
= 10454 1
+ 10398 10453
= 10456 10442
= 10453 1
+ 1054 1054
= 10459 1
+ 51 1054
= 10461 319
spec 56 51 2077
refl 10461
law 10464
subst 10462 1054 51 10463 10465
+ 1 1054
= 10459 10467
refl 10459
law 10469
subst 10468 1054 51 10463 10470
subst 10460 10461 10398 10466 10471
* 51 319
+ 1054 55
= 10473 10474
* 51 8
+ 248 55
= 10476 10477
all 10478
spec 74 51 2077
spec 10479 51 10480
spec 10475 51 10481
subst 10458 10459 10398 10472 10482
refl 10456
law 10484
subst 10457 10453 10398 10483 10485
+ 1 10453
= 10454 10487
refl 10454
law 10489
subst 10488 10453 10398 10483 10490
subst 10455 10456 10441 10486 10491
* 10398 1
+ 55 55
= 10493 10494
* 10445 1
+ 55 59
= 10496 10497
all 10498
spec 80 51 2077
spec 10499 51 10500
spec 10495 10398 10501
subst 10440 10454 10441 10492 10502
subst 10440 10441 10436 10452 10503
* 10398 246
= 10505 10493
refl 10505
law 10507
subst 10506 246 10398 10414 10508
* 1 246
= 10377 10510
refl 10377
law 10512
subst 10511 246 10398 10414 10513
subst 10438 10505 10439 10509 10514
subst 10438 10439 10436 10504 10515
subst 10437 10377 10436 10516 10513
+ 10435 51
= 10518 1
+ 10398 51
+ 51 10520
= 10521 319
spec 10444 51 10451
refl 10521
law 10524
subst 10522 10520 10435 10523 10525
+ 10435 1
+ 51 10442
= 10527 10528
spec 10449 10398 10450
spec 10529 51 10530
subst 10519 10521 10436 10526 10531
+ 1 51
= 10431 10533
= 10375 1
s 10398
= 1 10520
= 10520 1
s 10418
= 10539 208
refl 10539
law 10541
subst 10540 10418 10398 10420 10542
addS 10398 0
law 10544
subst 10538 10539 10536 10543 10545
refl 10520
law 10547
subst 10537 10520 10536 10546 10548
= 10375 208
refl 10375
law 10551
subst 10550 246 10398 10414 10552
subst 10535 10536 10520 10549 10553
subst 10535 10520 10435 10523 10554
refl 10431
law 10556
subst 10534 10375 10435 10555 10557
subst 10434 10518 10436 10532 10558
subst 10434 10436 10377 10517 10559
mp 10432 10433 10560
intro 10561
mp 10381 10430 10562
imp 123 998
imp 1127 10564
all 10565
spec 140 246 2077
spec 10566 1 10567
spec 10565 51 10568
mp 998 10569 2077
mp 10370 10570 2077
mp 5024 5025 10571
intro 10572
intro 10573
intro 10574
gen 10575
mp 10374 10563 10576
mp 1229 10366 10577
intro 10578
= 1074 142
imp 10580 89
all 10581
imp 10582 89
= 649 1068
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10583 10588
imp 10589 89
imp 10590 123
all 10591
imp 10592 1199
imp 998 10593
all 10594
imp 10595 89
imp 1127 10596
imp 10597 89
imp 1209 10598
imp 10598 1209
imp 10600 89
imp 10599 10601
spec 1197 5 2077
mp 10600 2077 2077
intro 10604
intro 10605
mp 10602 10603 10606
intro 10607
dne 10608
imp 367 10227
imp 998 10610
spec 10611 1 2077
mp 998 10612 2077
imp 5792 89
imp 10614 367
spec 1064 5 2077
spec 10615 1 10616
imp 10590 89
all 10618
spec 1115 17 2077
= 649 142
imp 10621 89
all 10622
imp 10623 89
spec 196 127 2077
* 386 386
+ 10626 1
= 10627 142
imp 10628 89
all 10629
imp 10630 89
= 649 10626
imp 10632 89
all 10633
imp 10634 89
* 648 648
= 2334 10636
imp 10637 89
all 10638
imp 10639 89
+ 10636 1
= 10641 5
imp 10642 89
all 10643
imp 10644 89
imp 10645 8069
imp 10640 10646
= 2905 17
imp 10648 89
all 10649
imp 10650 89
= 2905 5
imp 10652 89
all 10653
imp 10654 89
imp 123 10655
imp 10651 10656
all 10657
* 183 183
spec 140 386 2077
spec 10658 10659 10660
spec 10647 127 10661
mp 10635 10662 2077
= 10627 427
imp 10664 89
all 10665
imp 10666 89
= 10641 1163
imp 10668 89
all 10669
imp 10670 89
= 1164 5
imp 10672 89
all 10673
imp 10674 89
imp 10675 10645
imp 10671 10676
* 650 650
+ 10678 1
= 10679 17
imp 10680 89
all 10681
imp 10682 89
= 10679 5
imp 10684 89
all 10685
imp 10686 89
imp 123 10687
imp 10683 10688
all 10689
* 1 1
spec 140 10659 2077
spec 10690 10691 10692
spec 10677 127 10693
= 10641 69
imp 10695 89
all 10696
imp 10697 89
imp 5802 10698
imp 5798 10699
= 2334 127
imp 10701 89
all 10702
imp 10703 89
+ 5594 1
= 10705 163
imp 10706 89
all 10707
imp 10708 89
imp 123 10709
imp 10704 10710
all 10711
= 2905 127
imp 10713 89
all 10714
imp 10715 89
* 876 17
+ 10717 1
= 10718 163
imp 10719 89
all 10720
imp 10721 89
imp 123 10722
imp 10716 10723
all 10724
all 10725
spec 172 183 2077
spec 10726 1 10727
spec 10712 183 10728
spec 10700 1 10729
imp 136 5802
imp 1136 10731
= 2334 17
imp 10733 89
all 10734
imp 10735 89
imp 123 8069
imp 10736 10737
all 10738
spec 140 183 2077
spec 10739 5 10740
spec 10732 1 10741
mp 6972 10742 2077
= 1074 282
imp 10744 89
all 10745
imp 10746 89
= 2334 1068
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10747 10752
imp 10753 89
imp 10754 136
spec 10755 1 2077
mp 10590 10756 2077
mp 123 10743 10757
mp 5792 10730 10758
mp 5792 10759 10758
mp 10667 10694 10760
mp 10583 2077 2077
intro 10762
intro 10763
mp 10589 2077 10764
intro 10765
dne 10766
mp 10583 10761 10767
mp 10631 10663 10768
mp 10624 10625 10769
mp 89 2077 10770
intro 10771
gen 10772
mp 10619 10620 10773
intro 10774
dne 10775
intro 10776
mp 1062 10617 10777
mp 219 10613 10778
mp 503 10779 2077
intro 10780
intro 10781
intro 10782
gen 10783
mp 10595 10145 10784
intro 10785
mp 10598 10609 10786
intro 10787
intro 10788
intro 10789
gen 10790
gen 10791
mp 1214 10579 10792
intro 10793
mp 1005 2077 10273
intro 10795
dne 10796
mp 998 2077 10797
imp 1179 89
all 10799
spec 1115 5 2077
imp 5792 1007
imp 1696 10802
imp 1042 10803
spec 1131 5 2077
spec 10804 17 10805
mp 6212 10806 2077
mp 1127 10807 2077
imp 201 5792
imp 7893 10809
spec 5805 208 5806
spec 10810 17 10811
imp 136 10349
spec 190 5 2077
spec 10813 1 10814
imp 10590 136
spec 10816 1 2077
mp 1179 10817 2077
mp 123 10815 10818
mp 188 10812 10819
imp 10590 1458
spec 1161 17 2077
mp 1696 10822 5031
spec 10821 1 10823
mp 1179 10824 2077
mp 510 10820 10825
mp 827 10808 10826
mp 1702 10827 2077
mp 89 2077 10828
intro 10829
gen 10830
mp 10800 10801 10831
intro 10832
dne 10833
intro 10834
intro 10835
intro 10836
gen 10837
mp 1189 10798 10838
intro 10839
intro 10840
mp 1193 2077 10841
mp 998 10203 2077
mp 1007 10843 2077
imp 10754 123
all 10845
imp 10846 10227
imp 998 10847
spec 10848 1 2077
spec 1025 1 2077
spec 1024 17 10850
= 64 17
spec 501 5 2077
= 6197 1
subst 10854 59 17 2077 6115
mp 10852 10853 10855
intro 10856
mp 503 10851 10857
spec 4231 17 4236
mp 4229 10859 4238
mp 1696 10860 2077
mp 580 8192 10861
mp 6985 10862 8209
intro 10863
mp 1594 10858 10864
mp 206 10865 8109
intro 10866
mp 4218 8108 10867
mp 332 10207 10868
imp 5792 1507
spec 204 5 2077
spec 10870 17 10871
mp 827 10872 2077
subst 3225 51 1 10223 3247
subst 3224 59 5 10874 3250
subst 1506 59 17 2077 10875
mp 1544 10873 10876
intro 10877
mp 946 10878 10211
intro 10879
mp 10141 10869 10880
mp 998 10849 10881
= 1164 142
imp 10883 89
all 10884
imp 10885 89
* 127 127
+ 10887 1
= 10888 282
imp 10889 89
all 10890
imp 10891 89
imp 10892 10755
= 1164 599
imp 10894 89
all 10895
imp 10896 89
= 1074 599
imp 10898 89
all 10899
imp 10900 89
= 2905 1068
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10901 10906
imp 10907 89
imp 10908 123
imp 10897 10909
all 10910
spec 1183 127 2077
spec 10911 5 10912
spec 10893 1 10913
all 1461
imp 10915 89
= 1164 436
imp 10917 89
all 10918
imp 10919 89
= 10888 1490
imp 10921 89
all 10922
imp 10923 89
= 7530 5
imp 10925 89
all 10926
imp 10927 89
= 10888 5
imp 10929 89
all 10930
imp 10931 89
imp 10928 10932
imp 10924 10933
* 142 142
+ 10935 1
= 10936 17
imp 10937 89
all 10938
imp 10939 89
= 10936 5
imp 10941 89
all 10942
imp 10943 89
imp 123 10944
imp 10940 10945
all 10946
spec 140 427 2077
spec 10947 69 10948
spec 10934 127 10949
= 128 142
imp 10951 89
all 10952
imp 10953 89
= 10888 1394
imp 10955 89
all 10956
imp 10957 89
imp 136 10958
imp 10954 10959
= 143 282
imp 10961 89
all 10962
imp 10963 89
= 162 1361
imp 10965 89
all 10966
imp 10967 89
imp 123 10968
imp 10964 10969
all 10970
= 7433 163
imp 10972 89
all 10973
imp 10974 89
imp 123 10975
imp 2477 10976
all 10977
all 10978
spec 172 5 2077
spec 10979 17 10980
spec 10971 5 10981
spec 10960 5 10982
imp 132 89
imp 722 89
imp 10985 451
spec 221 17 2077
spec 10986 5 10987
mp 10984 10988 2077
mp 462 10983 10989
mp 6846 10990 6872
mp 10920 10950 10991
= 69 127
imp 7582 10928
spec 125 69 2077
spec 10994 127 10995
mp 10993 10996 2077
mp 10916 10992 10997
mp 10886 10914 10998
mp 10590 10999 2077
intro 11000
gen 11001
mp 10592 10882 11002
mp 503 11003 10857
mp 89 2077 11004
intro 11005
all 10816
spec 10848 5 2077
mp 1127 11008 2077
= 10888 142
imp 11010 89
all 11011
imp 11012 89
= 10936 282
imp 11014 89
all 11015
imp 11016 89
imp 10754 722
imp 11017 11018
spec 10911 17 10912
spec 11019 1 11020
= 10888 436
imp 11022 89
all 11023
imp 11024 89
= 10936 1490
imp 11026 89
all 11027
imp 11028 89
imp 10928 10944
imp 11029 11030
* 282 282
+ 11032 1
= 11033 17
imp 11034 89
all 11035
imp 11036 89
= 11033 5
imp 11038 89
all 11039
imp 11040 89
imp 123 11041
imp 11037 11042
all 11043
spec 140 1163 2077
spec 11044 69 11045
spec 11031 127 11046
= 143 142
imp 11048 89
all 11049
imp 11050 89
= 10936 1394
imp 11052 89
all 11053
imp 11054 89
imp 722 11055
imp 11051 11056
= 7433 1361
imp 11058 89
all 11059
imp 11060 89
imp 123 11061
imp 9725 11062
all 11063
= 3562 127
imp 11065 89
all 11066
imp 11067 89
= 9668 163
imp 11069 89
all 11070
imp 11071 89
imp 123 11072
imp 11068 11073
all 11074
all 11075
spec 172 17 2077
spec 11076 17 11077
spec 11064 17 11078
spec 11057 5 11079
spec 107 17 2077
mp 6850 11080 11081
mp 132 11082 2077
mp 11025 11047 11083
mp 10916 11084 10997
mp 11013 11021 11085
mp 10590 11086 2077
intro 11087
gen 11088
mp 11007 11009 11089
mp 6212 11090 2077
mp 89 2077 11091
intro 11092
mp 215 11006 11093
intro 11094
dne 11095
mp 89 2077 11096
intro 11097
gen 11098
mp 370 2077 11099
intro 11100
dne 11101
intro 11102
mp 466 11103 10268
intro 11104
mp 998 11105 10276
intro 11106
mp 1029 11107 10284
intro 11108
mp 371 11109 10289
intro 11110
mp 1032 11111 2077
mp 89 2077 11112
intro 11113
gen 11114
mp 1034 10844 11115
intro 11116
dne 11117
intro 11118
dne 11119
intro 11120
mp 1189 2077 2077
intro 11122
intro 11123
mp 1191 2077 11124
intro 11125
dne 11126
mp 1189 11121 11127
intro 11128
mp 1191 2077 10273
intro 11130
dne 11131
mp 998 11129 11132
intro 11133
mp 1192 11134 2077
intro 11135
mp 1194 10842 11136
intro 11137
gen 11138
mp 1198 10794 11139
intro 11140
spec 1064 1 2077
spec 1063 5 11142
= 752 127
imp 11144 89
all 11145
imp 11146 89
spec 196 17 2077
+ 1068 1
= 11149 127
imp 11150 89
all 11151
imp 11152 89
= 649 10659
imp 11154 89
all 11155
imp 11156 89
+ 10659 1
= 11158 5
imp 11159 89
all 11160
imp 11161 89
imp 11162 5802
imp 11157 11163
* 208 208
spec 10739 11165 10740
spec 11164 17 11166
mp 1176 2077 2077
intro 11168
intro 11169
mp 1178 2077 11170
intro 11171
dne 11172
mp 1176 11167 11173
= 11149 1163
imp 11175 89
all 11176
imp 11177 89
= 11158 10887
imp 11179 89
all 11180
imp 11181 89
imp 10932 11162
imp 11182 11183
= 10627 17
imp 11185 89
all 11186
imp 11187 89
= 10627 5
imp 11189 89
all 11190
imp 11191 89
imp 123 11192
imp 11188 11193
all 11194
spec 140 11165 2077
spec 11195 427 11196
spec 11184 17 11197
= 11158 163
imp 11199 89
all 11200
imp 11201 89
imp 201 11202
imp 827 11203
= 752 142
imp 11205 89
all 11206
imp 11207 89
* 386 17
+ 11209 1
= 11210 1394
imp 11211 89
all 11212
imp 11213 89
imp 123 11214
imp 11208 11215
all 11216
* 648 17
+ 11218 1
= 11219 163
imp 11220 89
all 11221
imp 11222 89
imp 123 11223
imp 1136 11224
all 11225
all 11226
spec 172 208 2077
spec 11227 5 11228
spec 11217 208 11229
spec 11204 5 11230
mp 466 11231 2077
mp 466 11232 2077
mp 11178 11198 11233
mp 1168 11234 2077
mp 11153 11174 11235
mp 11147 11148 11236
intro 11237
mp 1027 11143 11238
intro 11239
intro 11240
gen 11241
gen 11242
gen 11243
mp 1184 11141 11244
intro 11245
imp 1179 510
imp 1696 11247
spec 1158 5 2077
spec 11248 1 11249
mp 1127 11250 2077
mp 1093 11251 2077
intro 11252
gen 11253
intro 11254
gen 11255
mp 1162 11246 11256
intro 11257
imp 375 510
spec 646 5 2077
spec 11259 1 11260
= 184 17
imp 11262 89
all 11263
imp 11264 89
spec 196 5 2077
= 1164 17
imp 11267 89
all 11268
imp 11269 89
= 184 1163
imp 11271 89
all 11272
imp 11273 89
= 752 10887
imp 11275 89
all 11276
imp 11277 89
imp 10932 5792
imp 11278 11279
spec 5805 427 5806
spec 11280 5 11281
spec 1154 5 2077
mp 1127 11283 2077
mp 11274 11282 11284
= 1164 427
imp 11286 89
all 11287
imp 11288 89
= 10888 1163
imp 11290 89
all 11291
imp 11292 89
imp 10675 10932
imp 11293 11294
spec 10947 10691 10948
spec 11295 5 11296
= 10888 69
imp 11298 89
all 11299
imp 11300 89
imp 136 11301
imp 132 11302
spec 10979 1 10980
spec 170 5 11304
spec 11303 1 11305
mp 123 11306 2077
mp 123 11307 2077
mp 11289 11297 11308
mp 1086 2077 2077
intro 11310
intro 11311
mp 1092 2077 11312
intro 11313
dne 11314
mp 1086 11309 11315
mp 11270 11285 11316
mp 11265 11266 11317
intro 11318
mp 215 11261 11319
intro 11320
intro 11321
gen 11322
gen 11323
mp 1159 11258 11324
intro 11325
+ 249 1
= 11327 427
imp 11328 89
all 11329
imp 11330 89
= 7 249
imp 11332 89
all 11333
imp 11334 89
= 184 5681
imp 11336 89
all 11337
imp 11338 89
+ 5681 1
= 11340 5
imp 11341 89
all 11342
imp 11343 89
imp 11344 201
imp 11339 11345
s 55
spec 6975 11347 6976
spec 11346 10691 11348
= 208 11347
= 6 1
imp 11351 201
spec 125 208 2077
spec 11352 11347 11353
= 1 249
= 249 1
spec 15 1 2077
spec 14 51 11357
+ 5 51
= 1 11359
= 11359 1
s 10421
s 8589
= 11363 208
add0 1
law 11365
refl 11362
law 11367
subst 11364 10421 1 11366 11368
addS 1 0
law 11370
subst 11361 11362 208 11369 11371
refl 10533
law 11373
subst 11360 10533 208 11372 11374
= 249 208
spec 56 1 2077
refl 11347
law 11378
subst 11376 55 1 11377 11379
subst 11356 208 10533 11375 11380
subst 11356 10533 319 11358 11381
subst 11355 11347 319 11382 11379
subst 11351 10533 319 11358 11375
subst 11351 319 11347 11383 11384
mp 11350 11354 11385
mp 11335 11349 11386
= 11340 1163
imp 11388 89
all 11389
imp 11390 89
imp 10675 11344
imp 11391 11392
* 51 127
s 11394
+ 11395 1
= 11396 17
imp 11397 89
all 11398
imp 11399 89
= 11396 5
imp 11401 89
all 11402
imp 11403 89
imp 123 11404
imp 11400 11405
all 11406
spec 140 11347 2077
spec 11407 10691 11408
spec 11393 10691 11409
= 11340 69
imp 11411 89
all 11412
imp 11413 89
imp 123 11414
imp 328 11415
imp 1127 11416
= 11340 163
imp 11418 89
all 11419
imp 11420 89
imp 123 11421
imp 328 11422
imp 1696 11423
all 11424
all 11425
spec 1148 51 2077
spec 11426 1 11427
spec 11425 1 11428
spec 11417 1 11429
mp 998 11430 2077
spec 4231 1 4236
mp 4229 11432 4238
mp 998 11433 2077
mp 332 11431 11434
spec 107 1 2077
mp 107 11435 11436
mp 11331 11410 11437
= 10691 10691
= 427 1
imp 11440 10675
spec 125 10691 2077
spec 11441 10691 11442
refl 10691
law 11444
mp 11439 11443 11445
mp 1078 11438 11446
mp 11331 11387 11447
intro 11448
gen 11449
mp 1155 11326 11450
intro 11451
= 1138 11218
imp 11453 89
all 11454
imp 11455 89
* 650 127
= 1972 11457
imp 11458 89
all 11459
imp 11460 89
+ 11457 1
= 11462 5
imp 11463 89
all 11464
imp 11465 89
= 1972 5
imp 11467 89
all 11468
imp 11469 89
imp 11466 11470
imp 11461 11471
= 3388 17
imp 11473 89
all 11474
imp 11475 89
= 3388 5
imp 11477 89
all 11478
imp 11479 89
imp 123 11480
imp 11476 11481
all 11482
s 163
spec 140 11484 2077
spec 11483 2781 11485
spec 11472 70 11486
+ 161 51
+ 11488 1
= 11489 11218
imp 11490 89
all 11491
imp 11492 89
= 1138 11488
imp 11494 89
all 11495
imp 11496 89
+ 1970 51
= 1972 11498
imp 11499 89
all 11500
imp 11501 89
+ 11498 1
= 11503 5
imp 11504 89
all 11505
imp 11506 89
imp 11507 11470
imp 11502 11508
+ 163 51
spec 11483 11510 11485
spec 11509 2781 11511
= 11484 11510
= 1137 1
imp 11514 11470
spec 125 11484 2077
spec 11515 11510 11516
+ 51 1866
= 1 11488
= 11488 1
+ 1866 51
+ 1626 1
+ 1 1626
= 11522 11523
spec 15 1866 2077
spec 11524 51 11525
= 11488 10533
refl 11510
law 11528
subst 11527 163 1866 4589 11529
subst 11520 11521 11518 11526 11530
subst 11519 11510 11518 11531 11529
s 1866
+ 1626 51
= 1 11534
= 11534 1
+ 1866 0
s 11537
+ 1626 0
s 11539
= 11540 208
add0 1866
law 11542
refl 11538
law 11544
subst 11541 11537 1866 11543 11545
addS 1866 0
law 11547
subst 11536 11538 11533 11546 11548
refl 11521
law 11550
subst 11535 11521 11533 11549 11551
= 1137 208
refl 11484
law 11554
subst 11553 163 1866 4589 11555
subst 11514 11533 11521 11552 11556
subst 11514 11521 11518 11526 11557
subst 11514 11518 11510 11532 11558
mp 11513 11517 11559
mp 11497 11512 11560
+ 161 17
+ 11562 1
= 11563 11218
imp 11564 89
all 11565
imp 11566 89
= 11489 11562
imp 11568 89
all 11569
imp 11570 89
+ 1970 127
= 11503 11572
imp 11573 89
all 11574
imp 11575 89
+ 11572 1
= 11577 5
imp 11578 89
all 11579
imp 11580 89
imp 11581 11507
imp 11576 11582
+ 3386 51
+ 11584 1
= 11585 17
imp 11586 89
all 11587
imp 11588 89
= 11585 5
imp 11590 89
all 11591
imp 11592 89
imp 123 11593
imp 11589 11594
all 11595
+ 163 5
spec 140 11510 2077
spec 11596 11597 11598
spec 11583 2781 11599
= 162 161
imp 11601 89
all 11602
imp 11603 89
+ 1970 1
= 11605 1970
imp 11606 89
all 11607
imp 11608 89
+ 1970 5
= 11503 11610
imp 11611 89
all 11612
imp 11613 89
imp 332 11614
imp 11609 11615
+ 3386 1
= 11617 3386
imp 11618 89
all 11619
imp 11620 89
+ 3386 17
+ 11622 1
+ 3386 5
= 11623 11624
imp 11625 89
all 11626
imp 11627 89
imp 123 11628
imp 11621 11629
all 11630
* 606 282
+ 11632 1
= 11633 127
imp 11634 89
all 11635
imp 11636 89
+ 11632 17
+ 11638 1
= 11639 150
imp 11640 89
all 11641
imp 11642 89
imp 123 11643
imp 11637 11644
all 11645
all 11646
spec 159 163 2077
spec 11647 163 11648
spec 11631 51 11649
spec 11616 5 11650
spec 107 163 2077
mp 11604 11651 11652
mp 328 11653 2077
mp 11571 11600 11654
= 11597 2781
= 11562 1
imp 11657 11581
spec 125 11597 2077
spec 11658 2781 11659
+ 5 1866
= 1 11218
= 11218 1
* 3545 5
* 3602 17
= 11665 1
+ 248 163
+ 5680 161
= 11668 1
+ 5 163
+ 17 161
= 11671 25
refl 11670
law 11673
subst 11672 163 1866 4589 11674
+ 1 161
= 11668 11676
spec 56 5 2077
refl 11667
law 11679
subst 11677 248 5 11678 11680
subst 11669 11670 11661 11675 11681
* 3602 1
+ 55 1396
= 11683 11684
spec 10499 127 10500
spec 11685 5 11686
subst 11666 11667 11661 11682 11687
= 11218 4558
= 648 1
spec 8671 51 8672
= 1 3614
= 3614 1
+ 142 0
s 11694
= 11695 208
refl 3581
law 11697
subst 11696 3280 127 7378 11698
addS 127 0
law 11700
subst 11693 3581 386 11699 11701
refl 3577
law 11703
subst 11692 3577 386 11702 11704
subst 11690 3577 3545 11691 11705
refl 2781
law 11707
subst 11689 386 3545 11706 11708
subst 11663 11664 11661 11688 11709
subst 11662 2781 11661 11710 11708
+ 1866 5
spec 11524 5 11525
= 11562 42
refl 11597
law 11715
subst 11714 163 1866 4589 11716
subst 11657 11712 11661 11713 11717
subst 11657 11661 2781 11711 11718
mp 11656 11660 11719
mp 11567 11655 11720
mp 11493 11561 11721
mp 11456 11487 11722
= 2334 142
imp 11724 89
all 11725
imp 11726 89
= 11462 1394
imp 11728 89
all 11729
imp 11730 89
imp 136 11731
imp 11727 11732
= 2905 282
imp 11734 89
all 11735
imp 11736 89
= 10718 1361
imp 11738 89
all 11739
imp 11740 89
imp 123 11741
imp 11737 11742
all 11743
= 7979 127
imp 11745 89
all 11746
imp 11747 89
* 1830 17
+ 11749 1
= 11750 163
imp 11751 89
all 11752
imp 11753 89
imp 123 11754
imp 11748 11755
all 11756
all 11757
spec 172 386 2077
spec 11758 17 11759
spec 11744 5 11760
spec 11733 1 11761
mp 1136 11762 2077
mp 123 11763 2077
mp 11223 11723 11764
intro 11765
intro 11766
intro 11767
gen 11768
gen 11769
gen 11770
gen 11771
mp 1149 11452 11772
intro 11773
imp 5020 89
imp 1507 1007
imp 11775 11776
imp 1042 11777
spec 1122 5 2077
spec 11778 1 11779
mp 927 11780 2077
mp 1127 10144 2077
mp 10139 11782 10152
intro 11783
mp 1118 11781 11784
spec 10870 1 10871
mp 201 11786 2077
mp 202 11785 11787
intro 11788
intro 11789
intro 11790
gen 11791
gen 11792
mp 1132 11774 11793
intro 11794
mp 1118 10138 2077
mp 119 2077 11796
intro 11797
intro 11798
intro 11799
intro 11800
gen 11801
gen 11802
mp 1123 11795 11803
intro 11804
= 1074 183
imp 11806 89
all 11807
imp 11808 89
+ 286 1
= 11810 1068
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 11809 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 1115 11820
all 11821
= 1074 0
imp 11823 89
all 11824
imp 11825 89
= 319 1068
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11826 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
ind 1115
spec 11834 0 2077
mp 1061 11838 2077
intro 11839
mp 11836 11837 11840
= 1074 648
imp 11842 89
all 11843
imp 11844 89
+ 887 1
= 11846 1068
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 11845 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 1179 11856
spec 1111 5 2077
spec 11857 1 11858
mp 1093 11859 2077
mp 1109 2077 11860
intro 11861
gen 11862
mp 1114 2077 11863
intro 11864
dne 11865
intro 11866
gen 11867
mp 11822 11841 11868
mp 1116 11805 11869
intro 11870
= 11149 183
imp 11872 89
all 11873
imp 11874 89
s 6
* 11876 11876
= 11810 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11875 11882
imp 11883 89
spec 1107 208 2077
* 286 286
= 7 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11162 11891
imp 11892 89
= 8 10659
imp 11894 89
all 11895
imp 11896 89
= 1068 1
imp 11897 11898
imp 11162 11899
spec 229 11165 2077
spec 11900 6 11901
= 1099 5
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
= 8 386
imp 11908 89
all 11909
imp 11910 89
imp 11907 11911
spec 1064 6 2077
spec 11912 11165 11913
mp 11815 11914 2077
mp 11875 11902 11915
mp 1090 2077 2077
intro 11917
intro 11918
mp 1092 2077 11919
intro 11920
dne 11921
mp 1090 11916 11922
spec 1081 208 2077
subst 11893 11165 6 11923 11924
mp 11884 11885 11925
intro 11926
mp 1109 2077 11927
intro 11928
spec 1107 1 2077
= 25 183
imp 11931 89
all 11932
imp 11933 89
imp 136 10675
imp 1168 11935
= 10888 17
imp 11937 89
all 11938
imp 11939 89
imp 123 10932
imp 11940 11941
all 11942
spec 140 10691 2077
spec 11943 5 11944
spec 11936 6 11945
mp 1086 11946 11315
spec 117 5 2077
mp 11934 11947 11948
mp 11809 2077 11949
mp 11814 11950 2077
intro 11951
mp 11817 11930 11952
intro 11953
mp 1109 2077 11954
intro 11955
mp 11815 11929 11956
intro 11957
dne 11958
intro 11959
gen 11960
gen 11961
mp 1112 11871 11962
intro 11963
spec 107 10691 2077
mp 1078 2077 11965
spec 1072 1 2077
mp 1072 11966 11967
intro 11968
gen 11969
mp 1082 11964 11970
intro 11971
s 10691
+ 1 1
+ 11973 11974
= 11975 11165
spec 1070 11974 2077
+ 5 5
+ 1066 11978
= 11979 1
+ 1 10691
+ 1 11981
+ 51 11982
= 1 1068
* 319 319
* 10445 10445
= 11986 1
+ 319 11981
spec 10449 1 10450
spec 10448 11981 11989
* 1 319
+ 10473 11991
* 51 10445
* 5 10445
+ 11993 11994
= 11995 1
+ 319 11991
+ 10445 11994
= 11998 10446
= 11994 1
+ 52 10691
* 5 51
+ 12002 427
+ 1 427
= 12003 12004
spec 53 1 2077
refl 12001
law 12007
subst 12005 52 1 12006 12008
* 5 319
+ 12002 59
= 12010 12011
spec 74 1 2077
spec 73 51 12013
spec 12012 1 12014
subst 12000 12001 11981 12009 12015
refl 11997
law 12017
subst 11999 11991 11981 12016 12018
+ 1 11994
= 11995 12020
= 11993 1
+ 1054 248
= 12023 1
+ 51 55
+ 51 248
= 12026 319
refl 12025
law 12028
subst 12027 55 1 11377 12029
+ 1 248
= 12023 12031
refl 10474
law 12033
subst 12032 1054 51 10463 12034
subst 12024 12025 319 12030 12035
spec 10475 1 10481
subst 12022 10474 319 12036 12037
refl 11992
law 12039
subst 12021 10473 319 12038 12040
subst 11996 11997 11988 12019 12041
spec 10499 1 10500
spec 10498 319 12043
subst 11987 11992 11988 12042 12044
subst 11987 11988 11983 11990 12045
* 319 208
* 10445 6
= 12048 10496
refl 12047
law 12050
subst 12049 208 319 11384 12051
* 1 6
= 1068 12053
refl 11165
law 12055
subst 12054 208 319 11384 12056
subst 11898 12047 11985 12052 12057
subst 11898 11985 11983 12046 12058
subst 11984 11165 11983 12059 12056
+ 51 10691
+ 12061 11974
+ 51 427
+ 12063 11978
= 12064 1
+ 10691 11974
+ 51 12066
+ 427 11978
+ 51 12068
= 12069 319
= 12068 1
+ 10691 1
+ 1 12072
+ 427 5
+ 5 12074
= 12075 8
= 1074 12004
spec 15 10691 2077
spec 12077 1 12078
refl 12073
law 12080
subst 12076 12072 11981 12079 12081
+ 427 8
+ 5 1074
= 12083 12084
+ 1163 8
+ 5 1164
= 12086 12087
all 12088
spec 34 10691 2077
spec 12089 1 12090
spec 12085 1 12091
subst 12071 12073 11982 12082 12092
refl 12067
law 12094
subst 12070 12066 11982 12093 12095
+ 12063 1
+ 51 1074
= 12097 12098
spec 10449 10691 10450
spec 12099 11974 12100
subst 12065 12067 11983 12096 12101
+ 1 11978
= 11979 12103
= 1066 1
+ 10691 51
spec 12077 51 12078
+ 427 51
= 1 12108
= 12108 1
+ 10691 0
s 12111
+ 427 0
s 12113
= 12114 208
add0 10691
law 12116
refl 12112
law 12118
subst 12115 12111 10691 12117 12119
addS 10691 0
law 12121
subst 12110 12112 11973 12120 12122
refl 12106
law 12124
subst 12109 12106 11973 12123 12125
subst 12105 12106 12061 12107 12126
refl 11975
law 12128
subst 12104 11973 12061 12127 12129
subst 11980 12062 11983 12102 12130
subst 11980 11983 11165 12060 12131
mp 11976 11977 12132
intro 12133
gen 12134
mp 1073 11972 12135
intro 12136
imp 219 89
spec 646 1 2077
spec 645 5 12139
mp 12138 12140 2077
mp 201 2077 12141
intro 12142
dne 12143
intro 12144
gen 12145
gen 12146
mp 1065 12137 12147
intro 12148
+ 1048 0
= 12150 0
spec 1051 0 2077
= 12150 1
+ 0 0
add0 0
law 12155
= 12150 10421
mul0 0
law 12158
refl 12150
law 12160
subst 12157 1048 0 12159 12161
subst 12153 12154 0 12156 12162
mp 12151 12152 12163
intro 12164
mp 1053 2077 12165
= 10401 1054
spec 1056 0 2077
= 10401 1
= 1 1054
refl 1054
law 12171
subst 12170 1054 51 10463 12172
subst 12169 51 1054 12173 10405
mp 12167 12168 12174
intro 12175
mp 1058 12166 12176
intro 12177
mp 1061 12149 12178
intro 12179
= 3487 17
spec 3968 59 2077
* 282 69
= 12183 1
* 6529 5
= 12185 1
= 12185 64
refl 3486
law 12188
subst 12187 1394 127 2077 12189
subst 12186 341 17 2077 12190
= 1 12185
* 282 70
= 6530 12193
* 4289 1
* 599 59
= 12195 12196
all 12197
spec 86 142 2077
spec 12198 5 12199
spec 12194 1 12200
subst 12192 3486 3487 12201 12189
subst 12184 3486 17 12191 12202
mp 12181 12182 12203
intro 12204
mp 9507 2077 12205
intro 12206
gen 12207
mp 344 2077 12208
intro 12209
dne 12210
mp 6119 2077 12211
intro 12212
gen 12213
mp 344 2077 12214
intro 12215
dne 12216
intro 12217
intro 12218
gen 12219
gen 12220
gen 12221
mp 1047 12180 12222
intro 12223
spec 1019 1 2077
mp 998 12225 2077
mp 1007 12226 2077
imp 510 89
imp 998 12228
imp 12229 89
imp 12230 89
imp 503 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
spec 12234 1 2077
spec 1024 5 10850
mp 371 12238 2077
= 0 5
spec 4219 5 4220
spec 4231 5 4236
mp 4229 12242 4238
mp 1127 12243 2077
mp 328 12241 12244
mp 12240 12245 6639
intro 12246
mp 1022 12239 12247
mp 206 12248 8109
intro 12249
mp 4218 8108 12250
mp 332 10207 12251
mp 10141 12252 10213
mp 998 2077 12253
spec 225 1 2077
spec 224 5 12255
spec 930 1 2077
spec 929 5 12257
mp 371 12258 2077
mp 1022 12259 12247
mp 219 12256 12260
mp 1008 12261 2077
mp 466 12254 12262
intro 12263
mp 1029 9875 12264
intro 12265
mp 1032 12237 12266
intro 12267
intro 12268
mp 1008 2077 2077
intro 12270
intro 12271
mp 1010 2077 12272
intro 12273
dne 12274
mp 1008 12269 12275
intro 12276
mp 999 2077 2077
intro 12278
intro 12279
mp 1010 2077 12280
intro 12281
dne 12282
mp 999 12277 12283
intro 12284
mp 1011 2077 2077
intro 12286
intro 12287
mp 1013 2077 12288
intro 12289
dne 12290
mp 1011 12285 12291
intro 12292
mp 1013 2077 9877
intro 12294
dne 12295
mp 371 12293 12296
intro 12297
mp 1014 12298 2077
mp 12236 2077 12299
intro 12300
gen 12301
mp 1016 12227 12302
intro 12303
dne 12304
intro 12305
intro 12306
gen 12307
mp 1038 12224 12308
intro 12309
spec 936 1 2077
subst 371 5 0 2077 2077
mp 935 12311 12312
mp 206 2077 12313
intro 12314
intro 12315
intro 12316
gen 12317
gen 12318
mp 1026 12310 12319
intro 12320
imp 1203 89
imp 12322 89
imp 999 12323
imp 12324 89
imp 12325 89
imp 503 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
spec 12329 1 2077
mp 1008 12278 2077
intro 12333
mp 1011 9875 12334
intro 12335
mp 1014 12332 12336
intro 12337
mp 12331 2077 12338
intro 12339
dne 12340
intro 12341
intro 12342
gen 12343
mp 1003 10271 12344
intro 12345
mp 1006 2077 12346
intro 12347
dne 12348
intro 12349
intro 12350
gen 12351
mp 1020 12321 12352
intro 12353
= 649 5681
imp 12355 89
all 12356
imp 12357 89
+ 5686 142
= 127 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12358 12364
imp 12365 89
= 7 5681
imp 12367 89
all 12368
imp 12369 89
+ 5686 5
= 127 12371
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 12370 12376
imp 12377 89
imp 12378 1916
imp 12366 12379
= 184 11395
imp 12381 89
all 12382
imp 12383 89
* 1 11395
+ 12385 17
= 142 12386
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12384 12391
imp 12392 89
= 7 11395
imp 12394 89
all 12395
imp 12396 89
+ 12385 5
= 142 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12397 12403
imp 12404 89
imp 12405 119
imp 12393 12406
all 12407
= 599 549
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 547 12413
imp 12414 89
= 599 704
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 703 12420
imp 12421 89
imp 12422 119
imp 12415 12423
all 12424
all 12425
all 12426
spec 717 5 2077
spec 12427 1 12428
spec 715 0 12429
spec 12408 17 12430
spec 12380 51 12431
mp 979 12432 2077
mp 262 12433 2077
intro 12434
mp 979 2077 2077
intro 12436
intro 12437
mp 981 2077 12438
intro 12439
dne 12440
mp 979 12435 12441
intro 12442
mp 967 2077 2077
intro 12444
intro 12445
mp 981 2077 12446
intro 12447
dne 12448
mp 967 12443 12449
intro 12450
mp 982 2077 2077
intro 12452
intro 12453
mp 984 2077 12454
intro 12455
dne 12456
mp 982 12451 12457
intro 12458
mp 984 2077 6037
intro 12460
dne 12461
mp 262 12459 12462
intro 12463
mp 985 12464 2077
mp 5020 2077 12465
intro 12466
gen 12467
mp 987 2077 12468
intro 12469
dne 12470
mp 1117 2077 12471
intro 12472
gen 12473
mp 990 2077 12474
intro 12475
dne 12476
intro 12477
gen 12478
gen 12479
mp 994 12354 12480
intro 12481
spec 940 1 2077
spec 939 51 12483
mp 945 12484 2077
mp 97 12485 6349
intro 12486
gen 12487
mp 948 12482 12488
intro 12489
imp 367 1506
imp 136 12491
spec 229 5 2077
spec 12492 1 12493
imp 207 136
imp 1042 12495
spec 930 5 2077
spec 12496 1 12497
mp 927 12498 2077
mp 207 12499 2077
mp 123 12494 12500
mp 1022 12259 2077
mp 219 12501 12502
mp 119 2077 12503
intro 12504
subst 119 0 5 6639 2077
intro 12506
= 48 17
imp 12508 89
all 12509
imp 12510 89
spec 936 5 2077
subst 503 1 0 2077 2077
mp 12511 12512 12513
mp 1021 12507 12514
subst 1000 1 5 12515 3245
mp 119 2077 12516
intro 12517
mp 207 12505 12518
intro 12519
dne 12520
mp 119 2077 12521
intro 12522
subst 1506 0 1 8174 2077
intro 12524
mp 206 12525 12313
mp 119 2077 12526
intro 12527
mp 1022 12523 12528
intro 12529
dne 12530
intro 12531
intro 12532
gen 12533
gen 12534
mp 941 12490 12535
intro 12536
spec 49 1 2077
= 1 7583
refl 48
law 12540
subst 12539 48 5 2077 12541
subst 1506 48 0 12538 12542
mp 1021 2077 12543
intro 12544
gen 12545
mp 934 2077 12546
intro 12547
dne 12548
intro 12549
gen 12550
mp 937 12537 12551
intro 12552
= 7326 17
imp 12554 89
all 12555
imp 12556 89
= 128 163
imp 12558 89
all 12559
imp 12560 89
= 143 161
imp 12562 89
all 12563
imp 12564 89
= 162 5
imp 12566 89
all 12567
imp 12568 89
imp 12569 722
imp 12565 12570
imp 123 9620
imp 9547 12572
all 12573
spec 140 17 2077
spec 12574 70 12575
spec 12571 5 12576
= 143 1394
imp 12578 89
all 12579
imp 12580 89
imp 332 12581
spec 362 17 2077
spec 12582 1 12583
mp 332 12584 8112
mp 12561 12577 12585
imp 8574 12569
spec 125 70 2077
spec 12587 5 12588
mp 924 12589 2077
mp 12557 12586 12590
intro 12591
= 163 341
subst 12593 1 0 2077 6321
subst 8574 7366 0 7381 12594
subst 1506 70 0 12595 8587
mp 1021 2077 12596
intro 12597
mp 207 12592 12598
mp 132 2077 12599
intro 12600
gen 12601
mp 926 2077 12602
intro 12603
dne 12604
intro 12605
intro 12606
gen 12607
gen 12608
mp 931 12553 12609
intro 12610
imp 1737 89
all 12612
imp 12613 89
imp 921 12614
all 12615
imp 991 89
all 12617
imp 12618 89
ind 921
spec 12617 51 2077
spec 317 1 2077
mp 317 12621 12622
intro 12623
mp 12619 12620 12624
imp 1865 89
all 12626
imp 12627 89
spec 12626 4558 2077
s 6376
+ 12630 1
= 12631 1840
imp 12632 89
all 12633
imp 12634 89
+ 1845 6376
= 17 12636
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 12635 12641
imp 12642 89
imp 12643 89
imp 1837 12644
imp 12645 89
imp 12646 89
imp 262 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 1787 12655
= 5318 889
imp 12657 89
all 12658
imp 12659 89
+ 894 5316
= 17 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 12660 12666
imp 12667 89
imp 12668 89
imp 3078 12669
imp 12670 89
imp 12671 89
imp 262 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 1961 12680
all 12681
spec 917 17 2077
spec 12682 5 12683
spec 12656 1 12684
mp 875 12685 2077
mp 914 12629 12686
intro 12687
mp 12628 2077 12688
intro 12689
gen 12690
mp 920 2077 12691
intro 12692
dne 12693
intro 12694
gen 12695
mp 12616 12625 12696
gen 12697
mp 923 12611 12698
intro 12699
s 6487
+ 12701 1
= 12702 4004
imp 12703 89
all 12704
imp 12705 89
+ 4009 6487
= 17 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12706 12712
imp 12713 89
imp 12714 89
imp 4001 12715
imp 12716 89
imp 12717 89
imp 262 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
= 7 468
imp 12727 89
all 12728
imp 12729 89
* 1 468
+ 12731 5
= 599 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 12730 12737
imp 12738 89
imp 12739 281
imp 3998 12740
all 12741
all 12742
imp 12743 89
imp 12714 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 615 281
imp 4033 12752
all 12753
all 12754
imp 12755 89
imp 4052 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
= 810 779
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
imp 776 12769
imp 12770 89
imp 12771 281
imp 770 12772
all 12773
all 12774
imp 12775 89
imp 766 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
all 12784
all 12785
spec 802 5 2077
spec 12786 1 12787
spec 800 386 12788
spec 12764 1626 12789
* 599 777
s 12791
+ 12792 1
= 12793 4039
imp 12794 89
all 12795
imp 12796 89
+ 4044 12791
= 17 12798
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 12797 12803
imp 12804 89
imp 12805 89
imp 4036 12806
imp 12807 89
imp 12808 89
imp 262 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
= 184 4156
imp 12818 89
all 12819
imp 12820 89
imp 12821 2129
all 12822
all 12823
* 606 810
s 12825
+ 12826 1
s 2385
* 12828 5
s 12829
= 12827 12830
imp 12831 89
all 12832
imp 12833 89
* 1 12830
+ 12835 12825
= 17 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12834 12841
imp 12842 89
imp 12843 89
imp 12824 12844
imp 12845 89
imp 12846 89
imp 262 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
= 127 255
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 253 12860
imp 12861 89
= 282 1893
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 1892 12867
imp 12868 89
imp 5617 12869
imp 4033 12870
all 12871
all 12872
= 127 12798
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12797 12878
imp 12879 89
imp 12880 89
imp 12873 12881
imp 12882 89
imp 12883 89
imp 12862 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
spec 12853 5 2077
spec 12887 1 2077
= 247 11395
imp 12892 89
all 12893
imp 12894 89
+ 12385 51
= 142 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12895 12901
imp 12902 89
= 319 876
imp 12904 89
all 12905
imp 12906 89
= 319 1830
imp 12908 89
all 12909
imp 12910 89
* 51 142
s 12912
= 7 12913
imp 12914 89
all 12915
imp 12916 89
* 1 12913
+ 12918 5
= 282 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12917 12924
imp 12925 89
imp 12926 12378
imp 12911 12927
spec 12742 0 2077
spec 12928 51 12929
spec 323 282 2077
mp 12907 12930 12931
mp 12903 12932 2077
mp 262 2077 12933
= 5 606
imp 12935 89
* 286 282
s 12937
= 1934 12938
imp 12939 89
all 12940
imp 12941 89
* 1 12938
+ 12943 1932
= 599 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12942 12949
imp 12950 89
= 11810 2385
imp 12952 89
all 12953
imp 12954 89
= 1099 2441
imp 12956 89
all 12957
imp 12958 89
* 1098 599
s 12960
= 7 12961
imp 12962 89
all 12963
imp 12964 89
* 1 12961
+ 12966 5
= 606 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12965 12972
imp 12973 89
* 1098 142
s 12975
= 7 12976
imp 12977 89
all 12978
imp 12979 89
* 1 12976
+ 12981 5
= 282 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
imp 12974 12989
imp 12959 12990
imp 786 12739
imp 12821 12992
all 12993
spec 12994 6 2077
spec 12991 9045 12995
= 1099 6
imp 12997 89
all 12998
imp 12999 89
imp 5792 13000
spec 190 6 2077
spec 13001 606 13002
mp 2012 13003 2077
mp 12955 12996 13004
* 386 599
s 13006
= 7 13007
imp 13008 89
all 13009
imp 13010 89
* 1 13007
+ 13012 5
= 606 13013
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
imp 13011 13018
imp 13019 89
= 1888 12961
imp 13021 89
all 13022
imp 13023 89
+ 12966 1886
= 606 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13024 13030
imp 13031 89
imp 13020 13032
imp 7708 13033
* 286 606
s 13035
= 2116 13036
imp 13037 89
all 13038
imp 13039 89
* 1 13036
+ 13041 2114
= 777 13042
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 13040 13047
imp 13048 89
imp 786 13049
imp 2381 13050
all 13051
spec 13052 5 2077
spec 13034 1 13053
mp 2012 13054 2077
all 12994
= 184 4360
imp 13057 89
all 13058
imp 13059 89
imp 13060 820
all 13061
all 13062
= 752 2441
imp 13064 89
all 13065
imp 13066 89
imp 711 13020
imp 13067 13068
imp 13063 13069
* 183 810
s 13071
= 7 13072
imp 13073 89
all 13074
imp 13075 89
* 1 13072
+ 13077 5
= 1885 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13076 13083
imp 13084 89
imp 13085 786
imp 4296 13086
all 13087
all 13088
imp 12739 786
imp 12821 13090
imp 13089 13091
all 13092
* 183 1885
s 13094
= 7 13095
imp 13096 89
all 13097
imp 13098 89
* 1 13095
+ 13100 5
= 2113 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 13099 13106
imp 13107 89
imp 13108 819
imp 598 13109
all 13110
all 13111
imp 615 819
imp 827 13113
imp 13112 13114
all 13115
all 13116
* 183 2113
s 13118
= 7 13119
imp 13120 89
all 13121
imp 13122 89
* 1 13119
+ 13124 5
= 2193 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13123 13130
imp 13131 89
= 1885 608
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
imp 605 13137
imp 13138 89
imp 13132 13139
imp 598 13140
all 13141
all 13142
= 777 730
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
imp 728 13148
imp 13149 89
imp 13150 13085
imp 827 13151
imp 13143 13152
all 13153
all 13154
all 13155
* 183 2193
s 13157
= 7 13158
imp 13159 89
all 13160
imp 13161 89
* 1 13158
+ 13163 5
= 2249 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13162 13169
imp 13170 89
imp 13171 615
imp 598 13172
all 13173
all 13174
imp 834 13108
imp 827 13176
imp 13175 13177
all 13178
all 13179
all 13180
all 13181
= 2524 812
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 809 13187
imp 13188 89
imp 13189 615
imp 598 13190
all 13191
all 13192
= 2193 608
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
imp 605 13198
imp 13199 89
imp 834 13200
imp 827 13201
imp 13193 13202
all 13203
all 13204
all 13205
all 13206
all 13207
spec 843 282 2077
spec 13208 142 13209
spec 13182 127 13210
spec 13156 17 13211
spec 13117 1830 13212
spec 13093 5 13213
spec 13070 1 13214
mp 13056 13215 2077
mp 3998 13216 2077
mp 281 13217 2077
mp 12739 13055 13218
mp 12951 13005 13219
intro 13220
= 25 777
imp 13222 89
all 13223
imp 13224 89
imp 1507 5792
imp 136 13226
spec 225 5 2077
spec 13227 606 13228
spec 10350 606 10351
mp 3998 13230 2077
mp 13225 13229 13231
mp 12936 13232 2077
mp 2012 13221 13233
mp 1946 2077 13234
intro 13235
* 17 1885
s 13237
+ 13238 1
* 11876 142
s 13240
= 13239 13241
imp 13242 89
all 13243
imp 13244 89
* 1 13241
+ 13246 13237
= 282 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13245 13252
imp 13253 89
subst 1203 5 606 2077 3461
s 2441
* 13256 142
s 13257
= 1888 13258
imp 13259 89
all 13260
imp 13261 89
* 1 13258
+ 13263 1886
= 282 13264
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 13262 13269
imp 13270 89
* 2385 127
s 13272
= 7 13273
imp 13274 89
all 13275
imp 13276 89
* 1 13273
+ 13278 5
= 142 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13277 13284
imp 13285 89
= 7979 13273
imp 13287 89
all 13288
imp 13289 89
+ 13278 606
= 142 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13290 13296
imp 13297 89
* 2441 142
s 13299
= 4300 13300
imp 13301 89
all 13302
imp 13303 89
* 1 13300
+ 13305 777
= 282 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13304 13311
imp 13312 89
= 7 13300
imp 13314 89
all 13315
imp 13316 89
+ 13305 5
= 282 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 13325 4648
imp 13313 13326
* 4156 282
s 13328
= 184 13329
imp 13330 89
all 13331
imp 13332 89
* 1 13329
+ 13334 17
= 599 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 13333 13340
imp 13341 89
= 7 13329
imp 13343 89
all 13344
imp 13345 89
+ 13334 5
= 599 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13346 13352
imp 13353 89
imp 13354 119
imp 13342 13355
all 13356
= 184 13007
imp 13358 89
all 13359
imp 13360 89
+ 13012 17
= 606 13362
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 13361 13367
imp 13368 89
imp 13020 119
imp 13369 13370
all 13371
all 13372
= 777 549
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 547 13378
imp 13379 89
= 777 704
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 703 13385
imp 13386 89
imp 13387 119
imp 13380 13388
all 13389
all 13390
all 13391
spec 717 127 2077
spec 13392 17 13393
spec 13373 606 13394
spec 13357 599 13395
spec 13327 1 13396
* 2385 282
s 13398
= 7979 13399
imp 13400 89
all 13401
imp 13402 89
* 1 13399
+ 13404 606
= 599 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13403 13410
imp 13411 89
= 4300 2385
imp 13413 89
all 13414
imp 13415 89
+ 2441 1
= 13417 2441
imp 13418 89
all 13419
imp 13420 89
* 2441 599
s 13422
= 7 13423
imp 13424 89
all 13425
imp 13426 89
* 1 13423
+ 13428 5
= 606 13429
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13427 13434
imp 13435 89
imp 13436 13325
imp 13421 13437
spec 12994 606 2077
spec 13438 599 13439
spec 107 1830 2077
mp 13416 13440 13441
mp 13412 13442 2077
mp 13298 13397 13443
= 184 512
imp 13445 89
all 13446
imp 13447 89
* 1 512
+ 13449 17
= 282 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13448 13455
imp 13456 89
subst 13457 5 606 2077 2077
mp 13286 13444 13458
subst 13271 599 1 13459 2077
subst 13254 606 5 13255 13460
mp 1946 2077 13461
intro 13462
mp 12936 13236 13463
intro 13464
dne 13465
intro 13466
intro 13467
gen 13468
gen 13469
mp 4001 2077 13470
mp 12714 13471 2077
intro 13472
mp 12717 12934 13473
intro 13474
mp 12720 12891 13475
intro 13476
mp 12889 12890 13477
intro 13478
intro 13479
mp 12743 2077 2077
intro 13481
intro 13482
mp 12745 2077 13483
intro 13484
dne 13485
mp 12743 13480 13486
intro 13487
mp 12714 2077 2077
intro 13489
intro 13490
mp 12745 2077 13491
intro 13492
dne 13493
mp 12714 13488 13494
intro 13495
mp 12746 13496 2077
mp 12855 2077 13497
intro 13498
gen 13499
mp 12748 2077 13500
intro 13501
dne 13502
mp 12817 2077 13503
intro 13504
gen 13505
mp 12751 12790 13506
intro 13507
dne 13508
intro 13509
mp 766 2077 2077
intro 13511
intro 13512
mp 865 2077 13513
intro 13514
dne 13515
mp 766 13510 13516
intro 13517
mp 863 2077 2077
intro 13519
intro 13520
mp 865 2077 13521
intro 13522
dne 13523
mp 863 13518 13524
intro 13525
mp 866 2077 2077
intro 13527
intro 13528
mp 868 2077 13529
intro 13530
dne 13531
mp 866 13526 13532
intro 13533
mp 868 2077 6037
intro 13535
dne 13536
mp 262 13534 13537
intro 13538
mp 869 13539 2077
mp 12726 2077 13540
intro 13541
gen 13542
mp 871 2077 13543
intro 13544
dne 13545
mp 5277 2077 13546
intro 13547
gen 13548
mp 874 2077 13549
intro 13550
dne 13551
intro 13552
gen 13553
gen 13554
gen 13555
mp 918 12700 13556
intro 13557
* 386 606
s 13559
= 7 13560
imp 13561 89
all 13562
imp 13563 89
* 1 13560
+ 13565 5
= 777 13566
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 13564 13571
imp 13572 89
imp 13573 89
all 13574
imp 819 89
all 13576
imp 13577 89
= 1885 274
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 272 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
all 13588
spec 423 599 2077
spec 13589 282 13590
spec 13578 5 13591
= 184 13560
imp 13593 89
all 13594
imp 13595 89
+ 13565 17
= 777 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13596 13602
imp 13603 89
* 648 777
s 13605
= 7 13606
imp 13607 89
all 13608
imp 13609 89
* 1 13606
+ 13611 5
= 810 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13610 13617
imp 13618 89
* 648 599
s 13620
= 184 13621
imp 13622 89
all 13623
imp 13624 89
* 1 13621
+ 13626 17
= 606 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13625 13632
imp 13633 89
= 7 13621
imp 13635 89
all 13636
imp 13637 89
+ 13626 5
= 606 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13638 13644
imp 13645 89
imp 13646 119
imp 13634 13647
* 650 606
s 13649
= 184 13650
imp 13651 89
all 13652
imp 13653 89
* 1 13650
+ 13655 17
= 777 13656
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 13654 13661
imp 13662 89
= 7 13650
imp 13664 89
all 13665
imp 13666 89
+ 13655 5
= 777 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13667 13673
imp 13674 89
imp 13675 119
imp 13663 13676
all 13677
* 386 777
s 13679
= 184 13680
imp 13681 89
all 13682
imp 13683 89
* 1 13680
+ 13685 17
= 810 13686
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13684 13691
imp 13692 89
= 7 13680
imp 13694 89
all 13695
imp 13696 89
+ 13685 5
= 810 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 13697 13703
imp 13704 89
imp 13705 119
imp 13693 13706
all 13707
all 13708
= 1885 549
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 547 13714
imp 13715 89
= 1885 704
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 703 13721
imp 13722 89
imp 13723 119
imp 13716 13724
all 13725
all 13726
all 13727
spec 717 282 2077
spec 13728 142 13729
spec 13709 17 13730
spec 13678 1 13731
spec 13648 5 13732
= 649 282
imp 13734 89
all 13735
imp 13736 89
imp 13619 13646
imp 13737 13738
imp 770 13086
all 13740
spec 13741 17 2077
spec 13739 1 13742
mp 11208 13743 2077
mp 13573 13744 2077
mp 5737 13733 13745
mp 5925 13746 2077
subst 13619 1 5 13747 2077
mp 13604 2077 13748
intro 13749
gen 13750
mp 13575 13592 13751
intro 13752
dne 13753
intro 13754
intro 13755
intro 13756
gen 13757
gen 13758
gen 13759
gen 13760
gen 13761
gen 13762
gen 13763
mp 844 13558 13764
intro 13765
imp 451 371
imp 332 13767
all 13768
+ 282 17
+ 13770 1
= 13771 5
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13769 13776
imp 13777 89
imp 13778 89
imp 332 13779
imp 13780 89
imp 13781 89
all 13782
+ 599 127
+ 13784 1
= 13785 5
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 374 13790
imp 13791 89
imp 13792 89
imp 332 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
spec 384 128 2077
spec 13798 5 13799
imp 819 281
imp 1741 13801
all 13802
all 13803
imp 13804 89
imp 1811 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 786 737
imp 770 13814
all 13815
all 13816
imp 13817 89
all 13818
imp 2112 371
imp 332 13820
all 13821
imp 819 737
imp 1741 13823
all 13824
all 13825
imp 13826 89
all 13827
imp 13828 89
imp 7885 13829
imp 13822 13830
imp 332 13831
= 5775 5
imp 13833 89
all 13834
imp 13835 89
imp 13085 737
imp 598 13837
all 13838
all 13839
imp 13840 89
all 13841
imp 13842 89
imp 13836 13843
imp 374 13844
imp 332 13845
all 13846
= 2113 608
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 605 13852
imp 13853 89
imp 13854 737
imp 598 13855
all 13856
all 13857
imp 13858 89
all 13859
imp 13860 89
imp 5788 13861
imp 374 13862
imp 332 13863
all 13864
all 13865
spec 750 142 2077
spec 13866 127 13867
spec 13847 17 13868
spec 13832 1 13869
mp 332 13870 2077
mp 13769 13871 2077
= 2473 13770
imp 13873 89
all 13874
imp 13875 89
= 3562 13784
imp 13877 89
all 13878
imp 13879 89
imp 13789 7885
imp 13880 13881
= 5775 17
imp 13883 89
all 13884
imp 13885 89
imp 123 13836
imp 13886 13887
all 13888
spec 140 142 2077
spec 13889 3626 13890
spec 13882 1 13891
= 3626 3626
spec 13874 5 2077
refl 3626
law 13895
mp 13893 13894 13896
intro 13897
mp 13876 13892 13898
mp 13775 13899 2077
mp 9620 13872 13900
= 2334 2017
imp 13902 89
all 13903
imp 13904 89
+ 2022 282
= 17 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13905 13911
imp 13912 89
imp 13085 281
imp 2012 13914
all 13915
all 13916
imp 13917 89
imp 13913 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
s 11457
= 649 13927
imp 13928 89
all 13929
imp 13930 89
* 1 13927
+ 13932 142
= 5 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13931 13938
imp 13939 89
= 142 12732
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 12730 13945
imp 13946 89
= 127 12732
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 12730 13952
imp 13953 89
imp 13947 13954
imp 1741 13955
all 13956
all 13957
imp 13958 89
imp 13940 13959
imp 13960 89
imp 13961 89
all 13962
imp 2112 503
imp 332 13964
all 13965
imp 2192 584
imp 332 13967
all 13968
* 876 142
s 13970
= 184 13971
imp 13972 89
all 13973
imp 13974 89
* 1 13971
+ 13976 17
= 5 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13975 13982
imp 13983 89
= 282 608
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 605 13989
imp 13990 89
imp 13991 622
imp 2012 13992
all 13993
all 13994
imp 13995 89
imp 13984 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 367 14001
imp 13969 14002
imp 580 14003
imp 367 455
imp 332 14005
all 14006
= 5 5918
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 5917 14012
imp 14013 89
= 599 779
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 776 14019
imp 14020 89
= 127 779
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 776 14026
imp 14027 89
imp 14021 14028
imp 598 14029
all 14030
all 14031
imp 14032 89
imp 14014 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 451 14038
imp 14007 14039
imp 447 14040
all 14041
spec 638 1 2077
spec 637 5 14043
spec 14042 127 14044
spec 14004 17 14045
mp 328 14046 2077
mp 13966 14047 2077
= 13785 17
imp 14049 89
all 14050
imp 14051 89
= 128 13784
imp 14053 89
all 14054
imp 14055 89
+ 606 142
= 143 14057
imp 14058 89
all 14059
imp 14060 89
+ 14057 1
= 14062 5
imp 14063 89
all 14064
imp 14065 89
imp 14066 722
imp 14061 14067
spec 12574 13770 12575
spec 14068 5 14069
+ 17 282
= 14071 13770
spec 14054 282 2077
spec 3574 282 3575
mp 14072 14073 14074
intro 14075
mp 14056 14070 14076
mp 14052 14077 2077
mp 132 14048 14078
= 2905 2163
imp 14080 89
all 14081
imp 14082 89
+ 2168 599
= 17 14084
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 14083 14089
imp 14090 89
imp 13108 281
imp 2158 14092
all 14093
all 14094
imp 14095 89
imp 14091 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
spec 14102 1 2077
imp 819 13954
imp 1741 14106
all 14107
all 14108
imp 14109 89
imp 13940 14110
imp 14111 89
spec 13921 17 2077
mp 13940 2077 2077
= 282 13013
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 13011 14119
imp 14120 89
= 142 13013
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 13011 14126
imp 14127 89
imp 14121 14128
imp 5783 14129
= 282 779
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 776 14135
imp 14136 89
imp 14021 14137
imp 2158 14138
all 14139
spec 14140 5 2077
spec 14130 1 14141
mp 1741 14142 2077
* 386 810
s 14144
= 7 14145
imp 14146 89
all 14147
imp 14148 89
* 1 14145
+ 14150 5
= 1885 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14149 14156
imp 14157 89
imp 14158 14121
imp 5783 14159
imp 13108 14021
imp 2158 14161
all 14162
spec 14163 5 2077
spec 14160 1 14164
mp 1741 14165 2077
mp 819 14166 2077
mp 13947 14143 14167
intro 14168
intro 14169
gen 14170
gen 14171
mp 14109 14114 14172
intro 14173
mp 14112 14113 14174
intro 14175
mp 13923 14105 14176
intro 14177
intro 14178
mp 13958 2077 2077
intro 14180
intro 14181
mp 13960 2077 14182
intro 14183
dne 14184
mp 13958 14179 14185
intro 14186
intro 14114
intro 14188
mp 13960 2077 14189
intro 14190
dne 14191
mp 13940 14187 14192
intro 14193
mp 13961 14194 2077
mp 14104 2077 14195
intro 14196
gen 14197
mp 13963 14079 14198
intro 14199
dne 14200
mp 13926 2077 14201
intro 14202
gen 14203
mp 13819 13901 14204
intro 14205
dne 14206
intro 14207
mp 13775 2077 2077
intro 14209
intro 14210
mp 13777 2077 14211
intro 14212
dne 14213
mp 13775 14208 14214
intro 14215
mp 13769 2077 2077
intro 14217
intro 14218
mp 13777 2077 14219
intro 14220
dne 14221
mp 13769 14216 14222
intro 14223
mp 13778 2077 2077
intro 14225
intro 14226
mp 13780 2077 14227
intro 14228
dne 14229
mp 13778 14224 14230
intro 14231
mp 332 2077 2077
intro 14233
intro 14234
mp 13780 2077 14235
intro 14236
dne 14237
mp 332 14232 14238
intro 14239
mp 13781 14240 2077
mp 13813 2077 14241
intro 14242
gen 14243
mp 13783 13800 14244
intro 14245
dne 14246
gen 14247
gen 14248
gen 14249
gen 14250
mp 803 13766 14251
intro 14252
imp 786 13954
imp 1549 14254
all 14255
all 14256
imp 14257 89
all 14258
imp 14259 89
imp 367 14260
all 14261
spec 14261 5 2077
mp 6846 14263 6872
intro 14264
= 184 648
imp 14266 89
all 14267
imp 14268 89
imp 14269 14254
all 14270
all 14271
imp 14272 89
all 14273
imp 14274 89
imp 510 14275
imp 14261 14276
all 14277
= 2 17
imp 14279 89
all 14280
imp 14281 89
imp 266 738
all 14283
all 14284
imp 14285 89
all 14286
imp 14287 89
imp 14282 14288
ind 14261
= 0 274
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 272 14295
imp 14296 89
imp 12739 14297
imp 266 14298
all 14299
all 14300
spec 14286 0 2077
= 752 0
imp 14303 89
all 14304
imp 14305 89
imp 112 5792
imp 14306 14307
spec 5805 0 5806
spec 14308 5 14309
mp 266 14310 2077
spec 112 5 2077
mp 14282 14311 14312
mp 11265 11266 14313
intro 14314
dne 14315
intro 14316
intro 14317
gen 14318
gen 14319
mp 14301 14302 14320
intro 14321
intro 14322
mp 14289 14290 14323
mp 367 2077 2077
= 184 650
imp 14326 89
all 14327
imp 14328 89
imp 819 622
imp 14329 14330
all 14331
all 14332
imp 14333 89
all 14334
imp 14335 89
imp 13020 89
all 14337
imp 786 89
all 14339
imp 14340 89
= 810 274
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 272 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
all 14351
spec 423 282 2077
spec 14352 142 14353
spec 14341 5 14354
imp 13085 14028
imp 880 14356
all 14357
all 14358
imp 14359 89
all 14360
imp 14361 89
* 648 282
s 14363
= 184 14364
imp 14365 89
all 14366
imp 14367 89
* 1 14364
+ 14369 17
= 5 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 14368 14375
imp 14376 89
imp 14137 14028
imp 770 14378
all 14379
all 14380
imp 14381 89
imp 14377 14382
imp 14383 89
imp 14384 89
all 14385
imp 2112 1611
imp 332 14387
all 14388
* 650 599
s 14390
= 184 14391
imp 14392 89
all 14393
imp 14394 89
* 1 14391
+ 14396 17
= 5 14397
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 14395 14402
imp 14403 89
= 599 812
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 809 14409
imp 14410 89
= 127 812
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 809 14416
imp 14417 89
imp 14411 14418
imp 1741 14419
all 14420
all 14421
imp 14422 89
imp 14404 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 2112 14428
imp 14389 14429
imp 7031 14430
imp 367 5072
imp 332 14432
all 14433
= 5 13597
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 13596 14439
imp 14440 89
= 606 13078
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 13076 14446
imp 14447 89
= 127 13078
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 13076 14453
imp 14454 89
imp 14448 14455
imp 598 14456
all 14457
all 14458
imp 14459 89
imp 14441 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 2192 14465
imp 14434 14466
imp 7060 14467
all 14468
= 777 608
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 605 14474
imp 14475 89
imp 14476 622
imp 598 14477
all 14478
all 14479
imp 14480 89
imp 594 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 367 14486
imp 587 14487
imp 580 14488
all 14489
all 14490
spec 638 5 2077
spec 14491 127 14492
spec 14469 17 14493
spec 14431 1 14494
mp 447 14495 2077
imp 4130 1611
imp 332 14497
spec 14498 1 2077
mp 332 14499 2077
= 143 599
imp 14501 89
all 14502
imp 14503 89
imp 9620 123
imp 2362 14505
spec 140 1 2077
spec 139 127 14507
spec 14506 282 14508
mp 451 14509 2077
mp 14504 14510 2077
mp 2192 14500 14511
intro 14512
intro 14513
gen 14514
mp 458 14496 14515
= 5775 142
imp 14517 89
all 14518
imp 14519 89
imp 5788 123
imp 13225 14521
spec 139 599 14507
spec 14522 127 14523
* 648 606
s 14525
= 7 14526
imp 14527 89
all 14528
imp 14529 89
* 1 14526
+ 14531 5
= 777 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14530 14537
imp 14538 89
imp 14539 4138
imp 819 4187
all 14541
= 8 1885
imp 14543 89
all 14544
imp 14545 89
imp 13585 14546
all 14547
all 14548
spec 643 599 2077
spec 14549 282 14550
spec 14542 17 14551
spec 14540 1 14552
mp 13020 14553 2077
mp 4130 14524 14554
mp 14520 14555 2077
mp 451 14516 14556
imp 13108 14418
imp 1834 14558
all 14559
all 14560
imp 14561 89
all 14562
imp 14563 89
spec 14562 1 2077
= 5 282
imp 14566 89
= 752 606
imp 14568 89
all 14569
imp 14570 89
= 599 13698
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 13697 14576
imp 14577 89
= 142 13698
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 13697 14583
imp 14584 89
imp 14578 14585
imp 14571 14586
= 282 13078
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 13076 14592
imp 14593 89
imp 14448 14594
imp 2012 14595
all 14596
spec 14597 5 2077
spec 14587 1 14598
mp 770 14599 2077
* 386 1885
s 14601
= 7 14602
imp 14603 89
all 14604
imp 14605 89
* 1 14602
+ 14607 5
= 2113 14608
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14606 14613
imp 14614 89
imp 14615 14578
imp 14571 14616
imp 13132 14448
imp 2012 14618
all 14619
spec 14620 5 2077
spec 14617 1 14621
mp 770 14622 2077
mp 13085 14623 2077
mp 14137 14600 14624
intro 14625
spec 13227 282 13228
spec 10350 282 10351
mp 880 14628 2077
mp 6952 14627 14629
mp 14567 14630 2077
mp 770 14626 14631
mp 14028 2077 14632
intro 14633
* 6 777
s 14635
= 184 14636
imp 14637 89
all 14638
imp 14639 89
* 1 14636
+ 14641 17
= 142 14642
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
imp 14640 14647
imp 14648 89
subst 1203 5 282 2077 3461
* 876 810
s 14651
= 7 14652
imp 14653 89
all 14654
imp 14655 89
* 1 14652
+ 14657 5
= 1885 14658
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 14656 14663
imp 14664 89
* 1830 777
s 14666
= 7 14667
imp 14668 89
all 14669
imp 14670 89
* 1 14667
+ 14672 5
= 142 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14671 14678
imp 14679 89
= 649 14652
imp 14681 89
all 14682
imp 14683 89
+ 14657 142
= 1885 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14684 14690
imp 14691 89
* 1830 1885
s 14693
= 2334 14694
imp 14695 89
all 14696
imp 14697 89
* 1 14694
+ 14699 282
= 2113 14700
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14698 14705
imp 14706 89
= 7 14694
imp 14708 89
all 14709
imp 14710 89
+ 14699 5
= 2113 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 2144
imp 14707 14720
* 2385 2113
s 14722
= 184 14723
imp 14724 89
all 14725
imp 14726 89
* 1 14723
+ 14728 17
= 2193 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14727 14734
imp 14735 89
= 7 14723
imp 14737 89
all 14738
imp 14739 89
+ 14728 5
= 2193 14741
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 14740 14746
imp 14747 89
imp 14748 119
imp 14736 14749
all 14750
* 386 2193
s 14752
= 184 14753
imp 14754 89
all 14755
imp 14756 89
* 1 14753
+ 14758 17
= 2249 14759
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 14757 14764
imp 14765 89
= 7 14753
imp 14767 89
all 14768
imp 14769 89
+ 14758 5
= 2249 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 14770 14776
imp 14777 89
imp 14778 119
imp 14766 14779
all 14780
all 14781
= 2524 549
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 547 14787
imp 14788 89
= 2524 704
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 703 14794
imp 14795 89
imp 14796 119
imp 14789 14797
all 14798
all 14799
all 14800
spec 717 810 2077
spec 14801 777 14802
spec 14782 282 14803
spec 14751 127 14804
spec 14721 1 14805
mp 14692 14806 2077
mp 14665 14807 2077
subst 14680 127 1 14808 2077
intro 14809
* 6 1885
s 14811
= 184 14812
imp 14813 89
all 14814
imp 14815 89
* 1 14812
+ 14817 17
= 2113 14818
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 14816 14823
imp 14824 89
refl 282
law 14826
subst 5073 282 5 14650 14827
subst 14825 5 282 14828 2077
mp 14665 14810 14829
subst 14649 282 5 14650 14830
mp 14028 2077 14831
intro 14832
mp 14567 14634 14833
intro 14834
dne 14835
intro 14836
intro 14837
gen 14838
gen 14839
mp 14359 14565 14840
intro 14841
intro 14842
mp 14381 2077 2077
intro 14844
intro 14845
mp 14383 2077 14846
intro 14847
dne 14848
mp 14381 14843 14849
intro 14850
mp 14377 2077 2077
intro 14852
intro 14853
mp 14383 2077 14854
intro 14855
dne 14856
mp 14377 14851 14857
intro 14858
mp 14384 14859 2077
mp 14564 2077 14860
intro 14861
gen 14862
mp 14386 14557 14863
intro 14864
dne 14865
mp 14362 2077 14866
intro 14867
gen 14868
mp 14338 14355 14869
intro 14870
dne 14871
mp 14336 2077 14872
intro 14873
gen 14874
mp 14259 14325 14875
intro 14876
dne 14877
intro 14878
imp 201 123
imp 11934 14880
spec 139 208 14507
spec 14881 17 14882
spec 117 1 2077
mp 117 14883 14884
mp 510 14885 2077
mp 367 14879 14886
intro 14887
intro 14888
gen 14889
mp 14278 14324 14890
mp 14262 14265 14891
intro 14892
intro 14893
intro 14894
gen 14895
gen 14896
gen 14897
gen 14898
mp 751 14253 14899
intro 14900
+ 557 5
= 14902 282
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 703 14907
imp 14908 89
+ 557 17
= 14910 282
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 547 14915
imp 14916 89
= 752 14364
imp 14918 89
all 14919
imp 14920 89
* 14364 1
+ 14922 127
= 14923 599
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 14921 14928
imp 14929 89
= 7 14364
imp 14931 89
all 14932
imp 14933 89
+ 14922 5
= 14935 599
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14934 14940
imp 14941 89
imp 14942 1506
imp 14930 14943
* 14391 1
+ 14945 17
= 14946 606
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14395 14951
imp 14952 89
= 7 14391
imp 14954 89
all 14955
imp 14956 89
+ 14945 5
= 14958 606
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14957 14963
imp 14964 89
imp 14965 119
imp 14953 14966
all 14967
= 674 777
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 673 14973
imp 14974 89
= 392 777
imp 14976 89
all 14977
imp 14978 89
imp 14979 89
imp 390 14980
imp 14981 89
imp 14982 119
imp 14975 14983
all 14984
all 14985
spec 693 142 2077
spec 14986 267 14987
spec 14968 5 14988
spec 14944 1 14989
+ 14369 5
= 599 14991
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
imp 14934 14996
imp 14997 89
imp 14998 14942
* 601 1
+ 15000 5
= 15001 606
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 605 15006
imp 15007 89
imp 615 15008
all 15009
= 777 274
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 272 15015
imp 15016 89
= 406 777
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 272 15022
imp 15023 89
imp 15017 15024
all 15025
all 15026
spec 698 142 2077
spec 15027 127 15028
spec 15010 17 15029
spec 14999 5 15030
mp 556 15031 2077
mp 14917 14990 15032
spec 14999 1 15030
mp 711 15034 2077
mp 14909 15033 15035
intro 15036
intro 15037
gen 15038
gen 15039
gen 15040
gen 15041
gen 15042
mp 718 14901 15043
intro 15044
mp 272 2077 2077
intro 15046
intro 15047
mp 280 2077 15048
intro 15049
dne 15050
mp 272 2077 15051
mp 278 2077 2077
intro 15053
intro 15054
mp 280 2077 15055
intro 15056
dne 15057
spec 14912 1 2077
* 515 5
+ 15060 17
= 15061 1
subst 3978 142 274 2077 8013
= 15061 42
= 557 548
spec 66 268 2077
spec 15065 1 15066
refl 406
law 15068
subst 15064 405 273 15067 15069
subst 15062 274 142 15063 15070
mp 407 15059 15071
intro 15072
mp 14914 2077 15073
intro 15074
gen 15075
mp 277 15058 15076
intro 15077
dne 15078
mp 410 15052 15079
intro 15080
intro 15081
gen 15082
gen 15083
gen 15084
gen 15085
mp 699 15045 15086
intro 15087
imp 660 89
all 15089
+ 655 17
= 656 15091
= 8001 3573
= 142 127
imp 15093 15094
spec 8006 17 8007
spec 15095 655 15096
+ 5594 142
= 15098 1
* 650 1
+ 15100 127
+ 5594 127
= 15101 15102
= 752 650
imp 15104 89
all 15105
imp 15106 89
= 649 876
imp 15108 89
all 15109
imp 15110 89
+ 1761 127
= 15112 599
+ 15100 142
= 15114 599
imp 15115 219
imp 15113 15116
imp 15111 15117
= 2334 1830
imp 15119 89
all 15120
imp 15121 89
+ 2016 142
= 15123 606
* 876 1
+ 15125 282
= 15126 606
imp 15127 219
imp 15124 15128
imp 15122 15129
all 15130
= 2905 2385
imp 15132 89
all 15133
imp 15134 89
+ 2162 282
= 15136 777
* 1830 1
+ 15138 17
= 15139 777
imp 15140 219
imp 15137 15141
imp 15135 15142
all 15143
all 15144
= 649 2441
imp 15146 89
all 15147
imp 15148 89
+ 2386 127
= 15150 810
* 2385 1
+ 15152 17
= 15153 810
imp 15154 219
imp 15151 15155
imp 15149 15156
all 15157
all 15158
all 15159
all 7935
spec 668 282 2077
spec 15161 142 15162
spec 15160 17 15163
spec 15145 127 15164
spec 15131 1 15165
spec 15118 5 15166
mp 15107 15167 2077
mp 660 15168 2077
mp 657 15169 2077
mp 123 12494 15170
= 2334 876
imp 15172 89
all 15173
imp 15174 89
= 15098 599
= 15101 599
imp 15177 367
imp 15176 15178
imp 15175 15179
= 2905 1830
imp 15181 89
all 15182
imp 15183 89
+ 2016 282
= 15185 606
+ 15125 142
= 15187 606
imp 15188 219
imp 15186 15189
imp 15184 15190
all 15191
= 7979 2385
imp 15193 89
all 15194
imp 15195 89
+ 2162 599
= 15197 777
imp 15198 15141
imp 15196 15199
all 15200
all 15201
spec 15160 127 15163
spec 15202 17 15203
spec 15192 5 15204
spec 15180 1 15205
mp 654 15206 2077
mp 657 15207 2077
mp 660 15208 2077
mp 219 15171 15209
subst 1203 5 1 15210 3461
subst 1000 1 5 15211 3245
refl 15091
law 15213
subst 15103 5 1 15212 15214
= 1 15112
refl 659
law 15217
subst 15216 659 282 2077 15218
subst 4118 659 15091 15215 15219
subst 15099 282 15091 15220 2077
mp 15092 15097 15221
mp 5481 2077 15222
intro 15223
gen 15224
mp 15090 2077 15225
intro 15226
dne 15227
mp 37 2077 15228
intro 15229
gen 15230
mp 677 2077 15231
intro 15232
dne 15233
intro 15234
mp 685 2077 2077
intro 15236
intro 15237
mp 687 2077 15238
intro 15239
dne 15240
mp 685 15235 15241
intro 15242
mp 390 2077 2077
intro 15244
intro 15245
mp 687 2077 15246
intro 15247
dne 15248
mp 390 15243 15249
intro 15250
mp 688 15251 2077
intro 15252
mp 678 2077 2077
intro 15254
intro 15255
mp 680 2077 15256
intro 15257
dne 15258
mp 678 15253 15259
intro 15260
intro 10061
intro 15262
mp 680 2077 15263
intro 15264
dne 15265
mp 673 15261 15266
intro 15267
mp 681 15268 2077
intro 15269
intro 15270
gen 15271
gen 15272
gen 15273
gen 15274
mp 694 15088 15275
intro 15276
s 15098
+ 15278 1
= 15279 15098
imp 15280 89
all 15281
imp 15282 89
spec 196 656 2077
+ 15112 1
= 15285 15098
imp 15286 89
all 15287
imp 15288 89
= 15279 15112
imp 15290 89
all 15291
imp 15292 89
+ 5963 282
s 15294
+ 15295 1
+ 10717 142
= 15296 15297
imp 15298 89
all 15299
imp 15300 89
+ 15297 1
= 15302 5
imp 15303 89
all 15304
imp 15305 89
= 15296 5
imp 15307 89
all 15308
imp 15309 89
imp 15306 15310
imp 15301 15311
* 1830 142
+ 15313 599
s 15314
+ 15315 1
= 15316 17
imp 15317 89
all 15318
imp 15319 89
= 15316 5
imp 15321 89
all 15322
imp 15323 89
imp 123 15324
imp 15320 15325
all 15326
s 656
spec 140 15328 2077
spec 15327 659 15329
spec 15312 656 15330
+ 5594 650
+ 15332 1
= 15333 15112
imp 15334 89
all 15335
imp 15336 89
= 15279 15332
imp 15338 89
all 15339
imp 15340 89
+ 5963 876
= 15296 15342
imp 15343 89
all 15344
imp 15345 89
+ 15342 1
= 15347 5
imp 15348 89
all 15349
imp 15350 89
imp 15351 15310
imp 15346 15352
+ 655 648
spec 15327 15354 15329
spec 15353 659 15355
+ 5594 648
+ 15357 1
= 15358 15332
imp 15359 89
all 15360
imp 15361 89
= 15279 15357
imp 15363 89
all 15364
imp 15365 89
+ 5963 650
= 15296 15367
imp 15368 89
all 15369
imp 15370 89
+ 15367 1
= 15372 5
imp 15373 89
all 15374
imp 15375 89
imp 15376 15310
imp 15371 15377
+ 655 386
spec 15327 15379 15329
spec 15378 15354 15380
= 15328 15379
= 15278 1
imp 15383 15310
spec 125 15328 2077
spec 15384 15379 15385
= 1 15357
addS 655 127
law 15388
refl 15379
law 15390
subst 15387 15379 15328 15389 15391
mp 15382 15386 15392
mp 15366 15381 15393
= 10705 5594
imp 15395 89
all 15396
imp 15397 89
+ 5963 1
= 15399 5963
imp 15400 89
all 15401
imp 15402 89
+ 5963 5
= 15372 15404
imp 15405 89
all 15406
imp 15407 89
imp 8069 15408
imp 15403 15409
+ 15313 1
= 15411 15313
imp 15412 89
all 15413
imp 15414 89
+ 15313 17
+ 15416 1
+ 15313 5
= 15417 15418
imp 15419 89
all 15420
imp 15421 89
imp 123 15422
imp 15415 15423
all 15424
+ 13398 1
= 15426 127
imp 15427 89
all 15428
imp 15429 89
+ 13398 17
+ 15431 1
= 15432 150
imp 15433 89
all 15434
imp 15435 89
imp 123 15436
imp 15430 15437
all 15438
all 15439
spec 159 655 2077
spec 15440 655 15441
spec 15425 386 15442
spec 15410 648 15443
spec 107 655 2077
mp 15398 15444 15445
mp 654 15446 2077
mp 15362 15394 15447
mp 15341 15356 15448
+ 1761 1
= 15450 15112
imp 15451 89
all 15452
imp 15453 89
= 15333 1761
imp 15455 89
all 15456
imp 15457 89
= 15347 10717
imp 15459 89
all 15460
imp 15461 89
= 10718 5
imp 15463 89
all 15464
imp 15465 89
imp 15466 15351
imp 15462 15467
+ 15313 1830
+ 15469 1
= 15470 17
imp 15471 89
all 15472
imp 15473 89
= 15470 5
imp 15475 89
all 15476
imp 15477 89
imp 123 15478
imp 15474 15479
all 15480
spec 140 15354 2077
spec 15481 658 15482
spec 15468 659 15483
* 650 183
+ 15485 1
= 15486 1761
imp 15487 89
all 15488
imp 15489 89
= 15333 15485
imp 15491 89
all 15492
imp 15493 89
* 876 386
= 15347 15495
imp 15496 89
all 15497
imp 15498 89
+ 15495 1
= 15500 5
imp 15501 89
all 15502
imp 15503 89
imp 15504 15351
imp 15499 15505
* 648 6
spec 15481 15507 15482
spec 15506 658 15508
= 15354 15507
= 15332 1
imp 15511 15351
spec 125 15354 2077
spec 15512 15507 15513
= 1 15485
mulS 648 5
law 15516
refl 15507
law 15518
subst 15515 15507 15354 15517 15519
mp 15510 15514 15520
mp 15494 15509 15521
= 15500 2016
imp 15523 89
all 15524
imp 15525 89
imp 5792 15526
imp 5962 15527
= 7979 1830
imp 15529 89
all 15530
imp 15531 89
= 11750 2162
imp 15533 89
all 15534
imp 15535 89
imp 123 15536
imp 15532 15537
all 15538
= 4300 127
imp 15540 89
all 15541
imp 15542 89
* 2385 17
+ 15544 1
= 15545 163
imp 15546 89
all 15547
imp 15548 89
imp 123 15549
imp 15543 15550
all 15551
all 15552
spec 172 648 2077
spec 15553 648 15554
spec 15539 6 15555
spec 15528 1 15556
mp 5958 15557 5996
mp 201 15558 2077
mp 15490 15522 15559
mp 15458 15484 15560
= 659 659
spec 15452 17 2077
mp 15562 15563 15218
intro 15564
mp 15454 15561 15565
mp 15337 15449 15566
mp 15293 15331 15567
= 659 656
= 15112 1
imp 15570 15306
spec 125 659 2077
spec 15571 656 15572
= 1 15098
refl 656
law 15575
subst 15574 656 282 2077 15576
subst 15570 282 656 15577 2077
mp 15569 15573 15578
mp 15289 15568 15579
mp 15283 15284 15580
intro 15581
mp 201 15582 12141
intro 15583
dne 15584
intro 15585
intro 15586
intro 15587
gen 15588
gen 15589
gen 15590
gen 15591
gen 15592
gen 15593
mp 669 15277 15594
intro 15595
mp 219 12256 9770
imp 1506 136
spec 125 5 2077
spec 15598 1 15599
subst 1000 1 5 2077 3245
mp 119 15600 15601
mp 123 2077 15602
intro 15603
mp 1008 15597 15604
intro 15605
gen 15606
gen 15607
mp 647 15596 15608
intro 15609
+ 5 273
= 15611 142
spec 2360 273 2077
* 5 515
+ 17 15614
= 15615 1
spec 7503 273 7504
subst 15616 274 142 15063 15617
mp 15612 15613 15618
intro 15619
mp 2362 2077 15620
intro 15621
gen 15622
mp 277 15058 15623
intro 15624
dne 15625
intro 15626
gen 15627
gen 15628
gen 15629
gen 15630
mp 644 15610 15631
intro 15632
s 7959
* 15634 1
* 14364 17
s 15636
= 15635 15637
imp 15638 89
all 15639
imp 15640 89
imp 1458 15641
all 15642
imp 15643 89
all 15644
imp 219 455
imp 332 15646
all 15647
* 6 599
s 15649
* 15650 1
* 13007 17
s 15652
= 15651 15653
imp 15654 89
all 15655
imp 15656 89
imp 510 15657
all 15658
imp 15659 89
all 15660
imp 15661 89
imp 15648 15662
imp 447 15663
spec 529 17 2077
spec 15664 5 15665
mp 580 15666 2077
mp 587 15667 2077
+ 14369 127
= 5 15669
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 14921 15674
imp 15675 89
imp 786 14028
imp 770 15677
all 15678
all 15679
imp 15680 89
imp 15676 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
s 15060
* 514 282
+ 15688 17
* 15687 15689
+ 282 15690
= 15691 549
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 547 15696
imp 15697 89
* 14391 127
s 15699
* 14390 606
+ 15701 142
* 15700 15702
+ 606 15703
= 15704 608
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 605 15709
imp 15710 89
imp 615 15711
imp 598 15712
all 15713
all 15714
imp 15715 89
imp 15698 15716
imp 15717 89
s 405
* 267 142
+ 15720 5
* 15719 15721
+ 142 15722
spec 15684 15723 2077
= 25 514
imp 15725 89
all 15726
imp 15727 89
spec 10813 267 10814
= 143 514
imp 15730 89
all 15731
imp 15732 89
imp 9620 136
imp 7881 15734
= 143 17
imp 15736 89
all 15737
imp 15738 89
imp 123 722
imp 15739 15740
all 15741
spec 140 5 2077
spec 15742 127 15743
spec 15735 267 15744
mp 6866 15745 2077
+ 12912 1
= 15747 514
imp 15748 89
all 15749
imp 15750 89
= 143 12912
imp 15752 89
all 15753
imp 15754 89
* 51 282
= 2473 15756
imp 15757 89
all 15758
imp 15759 89
+ 15756 1
= 15761 5
imp 15762 89
all 15763
imp 15764 89
imp 15765 9620
imp 15760 15766
= 3562 17
imp 15768 89
all 15769
imp 15770 89
imp 123 7885
imp 15771 15772
all 15773
spec 140 127 2077
spec 15774 11394 15775
spec 15767 267 15776
= 127 11394
spec 9641 11394 9642
= 1 12912
spec 56 127 2077
refl 11394
law 15782
subst 15780 11394 127 15781 15783
mp 15778 15779 15784
mp 15755 15777 15785
= 15761 655
imp 15787 89
all 15788
imp 15789 89
imp 9620 15790
imp 7841 15791
= 319 650
imp 15793 89
all 15794
imp 15795 89
+ 5680 1
= 15797 1761
imp 15798 89
all 15799
imp 15800 89
imp 123 15801
imp 15796 15802
all 15803
= 15797 163
imp 15805 89
all 15806
imp 15807 89
imp 123 15808
imp 580 15809
all 15810
all 15811
spec 172 51 2077
spec 15812 183 15813
spec 15804 127 15814
spec 15792 127 15815
spec 323 17 2077
mp 7837 15816 15817
spec 107 127 2077
mp 11051 15818 15819
mp 15751 15786 15820
mp 15733 15746 15821
mp 15728 15729 15822
mp 547 2077 15823
* 1 15721
+ 15825 142
* 15826 268
+ 15827 5
= 15723 15828
spec 15693 15826 2077
s 557
* 15831 15689
+ 282 15832
* 1 15689
+ 15834 282
* 15835 515
+ 15836 17
= 15833 15837
s 14922
* 14363 599
+ 15840 5
* 15839 15841
+ 599 15842
* 1 15841
+ 15844 599
* 15845 14364
+ 15846 5
= 15843 15847
all 15848
s 14945
* 14390 17
+ 15851 5
* 15850 15852
+ 17 15853
* 1 15852
+ 15855 17
* 15856 14391
+ 15857 5
= 15854 15858
all 15859
all 15860
spec 542 267 2077
spec 15861 142 15862
spec 15849 5 15863
spec 15838 1 15864
mp 15829 15830 15865
intro 15866
mp 15695 15824 15867
intro 15868
mp 15698 2077 15869
= 15000 15703
imp 15871 89
all 15872
imp 15873 89
* 13560 1
= 15875 5
imp 15876 89
all 15877
imp 15878 89
+ 777 5
= 15880 13597
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 13596 15885
imp 15886 89
imp 15879 15887
imp 13604 15888
+ 15840 127
* 15637 15890
= 184 13606
imp 15892 89
all 15893
imp 15894 89
+ 13611 17
= 810 15896
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15895 15901
imp 15902 89
* 13606 1
= 15904 5
imp 15905 89
all 15906
imp 15907 89
+ 810 5
= 15909 15896
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15895 15914
imp 15915 89
imp 15908 15916
imp 15903 15917
all 15918
= 184 14145
imp 15920 89
all 15921
imp 15922 89
+ 14150 17
= 1885 15924
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 15923 15929
imp 15930 89
* 14145 1
= 15932 5
imp 15933 89
all 15934
imp 15935 89
+ 1885 5
= 15937 15924
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 15923 15942
imp 15943 89
imp 15936 15944
imp 15931 15945
all 15946
all 15947
= 2113 549
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 547 15953
imp 15954 89
+ 2113 5
= 15956 549
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
imp 547 15961
imp 15962 89
imp 561 15963
imp 15955 15964
all 15965
all 15966
all 15967
spec 575 599 2077
spec 15968 282 15969
spec 15948 5 15970
spec 15919 1 15971
spec 15889 15891 15972
mp 615 15973 2077
= 15000 15700
imp 15975 89
all 15976
imp 15977 89
* 876 606
s 15979
* 15980 142
s 15981
= 15875 15982
imp 15983 89
all 15984
imp 15985 89
* 15982 5
= 15875 15987
imp 15988 89
all 15989
imp 15990 89
imp 15986 15991
= 15904 17
imp 15993 89
all 15994
imp 15995 89
= 15904 69
imp 15997 89
all 15998
imp 15999 89
imp 15996 16000
all 16001
spec 352 15634 2077
spec 16002 15637 16003
spec 15992 15890 16004
* 6 606
s 16006
* 16007 1
= 16008 15982
imp 16009 89
all 16010
imp 16011 89
imp 7432 16012
spec 16013 5 2077
mp 598 16014 2077
mp 15978 16005 16015
mp 15874 15974 16016
intro 16017
intro 16018
gen 16019
gen 16020
mp 15715 15870 16021
intro 16022
mp 15718 15724 16023
intro 16024
mp 15686 2077 16025
intro 16026
gen 16027
mp 15645 15668 16028
intro 16029
dne 16030
intro 16031
intro 16032
intro 16033
gen 16034
gen 16035
gen 16036
gen 16037
mp 639 15633 16038
intro 16039
mp 547 2077 2077
intro 16041
intro 16042
mp 555 2077 16043
intro 16044
dne 16045
mp 547 2077 16046
mp 553 2077 2077
intro 16048
intro 16049
mp 555 2077 16050
intro 16051
dne 16052
+ 599 17
= 16054 15669
imp 16055 89
all 16056
imp 16057 89
= 14922 17
imp 16059 89
all 16060
+ 606 127
+ 14396 142
= 16062 16063
imp 16064 89
all 16065
imp 16066 89
* 8 14364
+ 16068 127
= 16054 16069
spec 16065 8 2077
* 18 14391
+ 16072 142
= 3573 16073
* 5 14364
+ 16075 127
refl 599
law 16077
subst 5109 599 16076 2077 16078
* 17 14391
+ 16080 142
+ 16081 1
= 16082 16073
* 14391 5
= 1 16084
refl 14922
law 16086
subst 16085 14922 17 2077 16087
subst 1276 17 14922 16088 5491
+ 16081 16084
= 16090 1
* 1 6462
* 5 6462
+ 283 127
+ 16093 16094
+ 5 16095
+ 3306 16096
+ 16092 16097
+ 1 16098
= 1 16073
= 16073 1
+ 16093 283
+ 5 16102
+ 3306 16103
+ 16092 16104
+ 1 16105
+ 16106 127
* 5 6524
* 17 6524
+ 16109 5482
+ 17 16110
+ 949 16111
+ 16108 16112
+ 5 16113
+ 16114 142
= 16115 1
+ 16105 127
+ 1 16117
+ 16113 142
+ 5 16119
= 16120 8
= 16119 1
+ 16104 127
+ 16092 16123
+ 16112 142
+ 16108 16125
+ 16108 1
= 16126 16127
= 16125 1
+ 16103 127
+ 3306 16130
+ 16111 142
+ 949 16132
+ 949 1
= 16133 16134
= 16132 1
+ 16102 127
+ 5 16137
+ 16110 142
+ 17 16139
= 16140 25
+ 16110 1
+ 5482 1
+ 16109 16143
= 16142 16144
* 599 606
* 127 16146
+ 16147 5
+ 16148 1
+ 16147 8
= 16149 16150
all 16151
spec 23 16093 2077
spec 16152 283 16153
spec 16145 127 16154
refl 16138
law 16156
subst 16141 16137 16095 16155 16157
+ 16111 1
+ 17 16142
= 16159 16160
+ 127 8
= 174 16162
all 16163
spec 23 5 2077
spec 16164 16102 16165
spec 16161 127 16166
subst 16136 16138 16096 16158 16167
refl 16131
law 16169
subst 16135 16130 16096 16168 16170
+ 16112 1
+ 949 16159
= 16172 16173
+ 8798 5
+ 16175 1
+ 8798 8
= 16176 16177
all 16178
spec 23 3306 2077
spec 16179 16103 16180
spec 16174 127 16181
subst 16129 16131 16097 16171 16182
refl 16124
law 16184
subst 16128 16123 16097 16183 16185
+ 16113 1
+ 16108 16172
= 16187 16188
* 17 16146
+ 16190 5
+ 16191 1
+ 16190 8
= 16192 16193
all 16194
spec 23 16092 2077
spec 16195 16104 16196
spec 16189 127 16197
subst 16122 16124 16098 16186 16198
refl 16118
law 16200
subst 16121 16117 16098 16199 16201
+ 16114 1
+ 5 16187
= 16203 16204
spec 23 1 2077
spec 22 16105 16206
spec 16205 127 16207
subst 16116 16118 16099 16202 16208
= 16073 8001
= 16072 1
+ 6462 282
+ 51 16212
* 13 16213
+ 6524 599
+ 51 16215
* 9471 16216
= 16217 1
+ 16092 3306
+ 1 16219
+ 16220 16103
+ 16108 949
+ 5 16222
+ 16223 16111
= 16224 1
+ 16219 16103
+ 1 16226
+ 16222 16111
+ 5 16228
= 16229 8
+ 16222 1
+ 16108 16134
= 16231 16232
spec 16195 3306 16196
spec 16233 16103 16234
refl 16227
law 16236
subst 16230 16226 16105 16235 16237
+ 16223 1
+ 5 16231
= 16239 16240
spec 22 16219 16206
spec 16241 16103 16242
subst 16225 16227 16106 16238 16243
* 1 16213
* 5 16213
+ 16245 16246
* 5 16216
* 17 16216
+ 16248 16249
= 16250 1
+ 16220 16246
+ 16223 16249
= 16253 16239
= 16249 1
* 5 16212
+ 12002 16256
* 17 16215
+ 6232 16258
= 16259 1
+ 5 16256
+ 17 16258
= 16262 25
+ 6524 1
* 17 16264
+ 16109 70
= 16265 16266
* 127 8
+ 163 341
= 16268 16269
all 16270
spec 74 5 2077
spec 16271 6462 16272
spec 16267 282 16273
refl 16261
law 16275
subst 16263 16256 16102 16274 16276
+ 1 16258
= 16259 16278
refl 16257
law 16280
subst 16279 12002 5 3247 16281
subst 16260 16261 16103 16277 16282
* 17 319
+ 6232 70
= 16284 16285
spec 16271 51 16272
spec 16286 16212 16287
subst 16255 16257 16103 16283 16288
refl 16252
law 16290
subst 16254 16246 16103 16289 16291
+ 1 16249
= 16250 16293
= 16248 1
* 1 16212
+ 52 16296
* 5 16215
+ 12002 16298
= 16299 1
+ 1 16296
+ 5 16298
= 16302 8
* 5 16264
+ 16108 59
= 16304 16305
spec 73 6462 12013
spec 16306 282 16307
refl 16301
law 16309
subst 16303 16296 16219 16308 16310
+ 1 16298
= 16299 16312
refl 16297
law 16314
subst 16313 52 1 12006 16315
subst 16300 16301 16220 16311 16316
spec 12012 16212 12014
subst 16295 16297 16220 16317 16318
refl 16247
law 16320
subst 16294 16245 16220 16319 16321
subst 16251 16252 16221 16292 16322
* 9471 1
+ 59 70
= 16324 16325
spec 80 1 2077
spec 79 5 16327
spec 16326 16213 16328
subst 16218 16247 16221 16323 16329
subst 16218 16221 16106 16244 16330
* 13 14364
* 9471 14391
= 16333 16324
= 14391 1
+ 16212 51
+ 16215 51
= 16337 1
+ 51 282
+ 6462 16339
+ 6524 319
+ 51 16264
= 16341 16342
+ 16146 8
+ 16146 1
+ 5 16345
= 16344 16346
all 16347
spec 34 6462 2077
spec 16348 51 16349
spec 16343 282 16350
+ 6462 3616
+ 599 51
+ 6524 16353
= 16354 16264
spec 9138 51 9139
refl 16352
law 16357
subst 16355 3616 16339 16356 16358
+ 16215 1
+ 6524 3562
= 16360 16361
+ 16146 5
+ 16363 1
= 16364 16344
all 16365
spec 23 6462 2077
spec 16366 282 16367
spec 16362 51 16368
subst 16338 16352 16340 16359 16369
subst 16338 16340 16213 16351 16370
s 16212
= 1 16337
+ 16212 0
s 16374
+ 16215 0
s 16376
= 16377 208
add0 16212
law 16379
refl 16375
law 16381
subst 16378 16374 16212 16380 16382
addS 16212 0
law 16384
subst 16338 16375 16372 16383 16385
refl 16336
law 16387
subst 16373 16336 16372 16386 16388
= 14391 208
= 14390 1
* 3602 282
* 16339 599
= 16393 1
+ 282 6462
spec 9138 6462 9139
+ 15756 6462
* 51 599
+ 16398 6524
+ 1 6524
= 16399 16400
spec 56 282 2077
refl 16397
law 16403
subst 16401 15756 282 16402 16404
* 16339 1
+ 55 1363
= 16406 16407
spec 10499 142 10500
spec 16408 282 16409
subst 16394 16397 16395 16405 16410
subst 16394 16395 16212 16396 16411
= 14390 3341
= 650 1
= 1 3616
= 3616 1
= 3156 208
add0 142
law 16418
refl 11695
law 16420
subst 16417 11694 142 16419 16421
addS 142 0
law 16423
subst 16416 11695 648 16422 16424
refl 3614
law 16426
subst 16415 3614 648 16425 16427
subst 16414 3614 3602 3619 16428
refl 14363
law 16430
subst 16413 648 3602 16429 16431
subst 16391 16392 16212 16412 16432
refl 14364
law 16434
subst 16390 14363 16212 16433 16435
subst 16335 16372 16336 16389 16436
subst 16335 16336 16213 16371 16437
refl 16332
law 16439
subst 16334 14364 16213 16438 16440
= 16072 14396
refl 16068
law 16443
subst 16442 8 13 9493 16444
subst 16211 16332 16214 16441 16445
subst 16211 16214 16106 16331 16446
refl 16069
law 16448
subst 16210 16068 16106 16447 16449
subst 16101 16107 16099 16209 16450
subst 16100 16069 16099 16451 16449
+ 16096 16220
+ 5482 142
+ 16109 16454
+ 17 16455
+ 16456 16223
= 16457 1
+ 3306 16095
+ 16092 16459
+ 1 16460
+ 5 16461
+ 949 16455
+ 16108 16463
+ 5 16464
+ 17 16465
= 16466 1
+ 5 16460
+ 1 16468
+ 17 16464
+ 5 16470
= 16471 8
= 16470 1
+ 5 16459
+ 16092 16474
+ 17 16463
+ 16108 16476
= 16477 16127
+ 17 16134
+ 949 25
= 16479 16480
+ 5 128
= 16162 16482
all 16483
spec 34 5 2077
spec 16484 3306 16485
spec 16481 16095 16486
refl 16475
law 16488
subst 16478 16474 16097 16487 16489
+ 17 16127
+ 16108 25
= 16491 16492
spec 16484 16092 16485
spec 16493 16459 16494
subst 16473 16475 16098 16490 16495
refl 16469
law 16497
subst 16472 16468 16098 16496 16498
spec 16484 1 16485
spec 32 16460 16500
subst 16467 16469 16099 16499 16501
+ 16095 16220
+ 5 16503
+ 16455 16223
+ 17 16505
= 16506 25
= 16505 1
+ 3306 16094
+ 16092 16509
+ 1 16510
+ 16093 16511
+ 949 16454
+ 16108 16513
+ 5 16514
+ 16109 16515
= 16516 1
+ 16093 16510
+ 1 16518
+ 16109 16514
+ 5 16520
= 16521 8
= 16520 1
+ 16093 16509
+ 16092 16524
+ 16109 16513
+ 16108 16526
= 16527 16127
+ 16109 16134
+ 16109 1
+ 949 16530
= 16529 16531
+ 16147 1
+ 5 16533
= 16150 16534
all 16535
spec 34 16093 2077
spec 16536 3306 16537
spec 16532 16094 16538
refl 16525
law 16540
subst 16528 16524 16459 16539 16541
+ 16109 16127
+ 16108 16530
= 16543 16544
spec 16536 16092 16537
spec 16545 16509 16546
subst 16523 16525 16460 16542 16547
refl 16519
law 16549
subst 16522 16518 16460 16548 16550
+ 16109 8
+ 5 16530
= 16552 16553
spec 16536 1 16537
spec 16554 16510 16555
subst 16517 16519 16461 16551 16556
+ 16094 16220
+ 16093 16558
+ 16454 16223
+ 16109 16560
= 16561 16530
= 16560 1
+ 3306 127
+ 16092 16564
+ 1 16565
+ 283 16566
+ 949 142
+ 16108 16568
+ 5 16569
+ 5482 16570
= 16571 1
+ 283 16565
+ 1 16573
+ 5482 16569
+ 5 16575
= 16576 8
= 16575 1
+ 283 16564
+ 16092 16579
+ 5482 16568
+ 16108 16581
= 16582 16127
+ 5482 16134
+ 949 16143
= 16584 16585
+ 5316 8
+ 5316 1
+ 5 16588
= 16587 16589
all 16590
spec 34 283 2077
spec 16591 3306 16592
spec 16586 127 16593
refl 16580
law 16595
subst 16583 16579 16509 16594 16596
+ 5482 16127
+ 16108 16143
= 16598 16599
spec 16591 16092 16592
spec 16600 16564 16601
subst 16578 16580 16510 16597 16602
refl 16574
law 16604
subst 16577 16573 16510 16603 16605
+ 5482 8
+ 5 16143
= 16607 16608
spec 16591 1 16592
spec 16609 16565 16610
subst 16572 16574 16511 16606 16611
+ 127 16220
+ 283 16613
+ 142 16223
+ 5482 16615
= 16616 16143
= 16615 1
+ 127 16219
+ 1 16619
+ 142 16222
+ 5 16621
= 16622 8
= 16621 1
+ 127 3306
+ 16092 16625
+ 142 949
+ 16108 16627
= 16628 16127
spec 8671 3306 8672
refl 16626
law 16631
subst 16629 16625 16564 16630 16632
+ 142 16127
+ 16108 143
= 16634 16635
+ 282 8
+ 5 2473
= 16637 16638
all 16639
spec 34 127 2077
spec 16640 16092 16641
spec 16636 3306 16642
subst 16624 16626 16565 16633 16643
refl 16620
law 16645
subst 16623 16619 16565 16644 16646
spec 16640 1 16641
spec 3609 16219 16648
subst 16618 16620 16566 16647 16649
refl 16614
law 16651
subst 16617 16613 16566 16650 16652
+ 16454 1
+ 5482 143
= 16654 16655
+ 5316 5
+ 16657 1
= 16658 16587
all 16659
spec 23 283 2077
spec 16660 127 16661
spec 16656 16220 16662
subst 16563 16614 16567 16653 16663
subst 16563 16567 16511 16612 16664
refl 16559
law 16666
subst 16562 16558 16511 16665 16667
+ 16455 1
+ 16109 16654
= 16669 16670
spec 16152 16094 16153
spec 16671 16220 16672
subst 16508 16559 16512 16668 16673
subst 16508 16512 16461 16557 16674
refl 16504
law 16676
subst 16507 16503 16461 16675 16677
+ 16456 1
+ 17 16669
= 16679 16680
spec 16164 16095 16165
spec 16681 16220 16682
subst 16458 16504 16462 16678 16683
subst 16458 16462 16099 16502 16684
+ 16096 14922
+ 16456 16084
= 16687 16679
= 16084 1
* 16213 1
* 16216 5
= 16691 1
* 16212 1
+ 55 16693
* 16215 5
+ 248 16695
= 16696 1
+ 1 16693
+ 5 16695
= 16699 8
= 16695 1
+ 6704 1363
* 6524 5
+ 16703 4289
= 16704 1
+ 16092 1363
+ 16108 4289
= 16707 16127
= 5080 3341
spec 66 282 2077
spec 16709 1 16710
refl 16706
law 16712
subst 16708 1363 3306 16711 16713
= 16704 9790
= 16703 1
* 142 3306
* 282 949
= 16718 1
* 3478 282
* 283 1
* 5 1363
= 16721 16722
spec 85 142 3474
spec 16723 282 16724
* 1396 282
* 1361 599
= 16727 3341
spec 6673 1 6674
refl 16726
law 16730
subst 16728 1396 3478 16729 16731
= 1 16727
spec 12198 1 12199
spec 3491 282 16734
subst 16733 16726 16717 16735 16731
subst 16719 16726 16720 16732 16736
subst 16719 16720 16092 16725 16737
* 282 4289
= 16739 1363
refl 6705
law 16741
subst 16740 1363 3306 16711 16742
* 6524 1
* 282 5080
= 16744 16745
spec 12198 282 12199
spec 16746 1 16747
subst 16716 6705 16717 16743 16748
subst 16716 16717 16092 16738 16749
refl 16702
law 16751
subst 16715 6704 16092 16750 16752
subst 16705 16706 16219 16714 16753
* 16215 1
+ 16744 5080
= 16755 16756
* 16363 1
* 16146 1
+ 16759 59
= 16758 16760
all 16761
spec 80 6462 2077
spec 16762 282 16763
spec 16757 1 16764
subst 16701 16702 16219 16754 16765
refl 16698
law 16767
subst 16700 16693 16219 16766 16768
+ 1 16695
= 16696 16770
refl 16694
law 16772
subst 16771 55 1 11377 16773
subst 16697 16698 16220 16769 16774
* 16216 1
+ 55 16755
= 16776 16777
spec 10499 16212 10500
spec 16778 1 16779
subst 16692 16694 16220 16775 16780
= 16084 64
subst 16782 14364 16213 16438 16087
subst 16689 16690 16220 16781 16783
refl 16686
law 16785
subst 16688 14922 16220 16784 16786
+ 1 16084
= 16090 16788
= 16081 1
= 16081 8001
= 16080 1
= 16080 70
refl 16075
law 16794
subst 16793 14364 16213 16438 16795
subst 16792 16246 16103 16289 16796
refl 16076
law 16798
subst 16791 16075 16103 16797 16799
subst 16790 16130 16096 16168 16800
+ 16076 14922
refl 16802
law 16803
subst 16789 16076 16096 16801 16804
subst 16091 16686 16453 16787 16805
subst 16091 16453 16099 16685 16806
subst 16091 16099 16069 16452 16807
subst 16083 14922 17 16089 16808
subst 16074 16076 599 16079 16809
mp 16070 16071 16810
intro 16811
mp 16067 2077 16812
intro 16813
gen 16814
mp 16061 2077 16815
intro 16816
dne 16817
mp 16058 2077 16818
intro 16819
gen 16820
mp 552 16053 16821
intro 16822
dne 16823
mp 566 16047 16824
intro 16825
intro 16826
intro 16827
gen 16828
gen 16829
gen 16830
gen 16831
gen 16832
mp 576 16040 16833
intro 16834
* 753 1491
+ 127 16836
= 16837 1
* 1 1866
* 17 10887
* 1 16840
+ 17 1631
+ 5 16842
+ 16841 16843
+ 6757 16844
+ 16839 16845
+ 64 16846
* 5 1491
+ 16848 127
* 16849 648
+ 16850 17
= 1 16851
= 16851 1
+ 16841 16842
+ 6757 16854
+ 16839 16855
+ 64 16856
+ 16857 5
* 5 1626
* 127 10935
* 5 16860
+ 127 6169
+ 16861 16862
+ 6677 16863
+ 16859 16864
+ 6197 16865
+ 16866 17
= 16867 1
+ 16856 5
+ 64 16869
+ 16865 17
+ 6197 16871
+ 6197 1
= 16872 16873
= 16871 1
+ 16855 5
+ 16839 16876
+ 16864 17
+ 16859 16878
+ 16859 1
= 16879 16880
= 16878 1
+ 16854 5
+ 6757 16883
+ 16863 17
+ 6677 16885
+ 6677 1
= 16886 16887
= 16885 1
+ 16842 5
+ 16841 16890
+ 16862 17
+ 16861 16892
+ 16861 1
= 16893 16894
= 16892 1
+ 5 1631
+ 17 16897
+ 127 25
+ 17 128
= 16899 16900
spec 3610 5 3611
spec 16901 1631 16902
+ 1631 5
+ 17 16904
+ 6169 17
+ 127 16906
= 16907 128
+ 6169 1
+ 1 6169
= 16909 16910
spec 15 1631 2077
spec 16911 5 16912
refl 16905
law 16914
subst 16908 16904 16897 16913 16915
+ 16862 1
+ 127 16909
= 16917 16918
spec 3629 1631 3630
spec 16919 5 16920
subst 16896 16905 16898 16916 16921
subst 16896 16898 16843 16903 16922
refl 16891
law 16924
subst 16895 16890 16843 16923 16925
+ 16863 1
+ 16861 16917
= 16927 16928
* 142 11032
* 17 16930
+ 16931 5
+ 16932 1
+ 16931 8
= 16933 16934
all 16935
spec 23 16841 2077
spec 16936 16842 16937
spec 16929 5 16938
subst 16889 16891 16844 16926 16939
refl 16884
law 16941
subst 16888 16883 16844 16940 16942
+ 16864 1
+ 6677 16927
= 16944 16945
* 17 6462
+ 16947 5
+ 16948 1
+ 16947 8
= 16949 16950
all 16951
spec 23 6757 2077
spec 16952 16854 16953
spec 16946 5 16954
subst 16882 16884 16845 16943 16955
refl 16877
law 16957
subst 16881 16876 16845 16956 16958
+ 16865 1
+ 16859 16944
= 16960 16961
* 17 884
+ 16963 5
+ 16964 1
+ 16963 8
= 16965 16966
all 16967
spec 23 16839 2077
spec 16968 16855 16969
spec 16962 5 16970
subst 16875 16877 16846 16959 16971
refl 16870
law 16973
subst 16874 16869 16846 16972 16974
+ 16866 1
+ 6197 16960
= 16976 16977
+ 16904 1
+ 1631 8
= 16979 16980
all 16981
spec 23 64 2077
spec 16982 16856 16983
spec 16978 5 16984
subst 16868 16870 16847 16975 16985
= 16851 42
= 16850 1
+ 6757 17
+ 64 16989
* 16990 3545
+ 6677 127
+ 6197 16992
* 16993 3602
= 16994 1
+ 64 16839
+ 16996 16855
+ 6197 16859
+ 16998 1
+ 6197 16880
= 16999 17000
spec 16982 16839 16983
spec 17001 16855 17002
* 64 3545
* 16989 3545
+ 17004 17005
* 6197 3602
* 16992 3602
+ 17007 17008
= 17009 1
+ 16996 17005
+ 16998 17008
= 17012 16999
= 17008 1
+ 6757 16841
+ 17015 16842
+ 6677 16861
+ 17017 1
+ 6677 16894
= 17018 17019
spec 16952 16841 16953
spec 17020 16842 17021
* 6757 3545
* 17 3545
+ 17023 17024
* 6677 3602
* 127 3602
+ 17026 17027
= 17028 1
+ 17015 17024
+ 17017 17027
= 17031 17018
= 17027 1
+ 6232 1631
* 127 51
+ 17035 6169
= 17036 16910
refl 17034
law 17038
subst 17037 6232 17 6233 17039
* 127 319
+ 17035 341
= 17041 17042
* 142 8
+ 1394 1396
= 17044 17045
all 17046
spec 74 17 2077
spec 17047 51 17048
spec 17043 127 17049
subst 17033 17034 16842 17040 17050
refl 17030
law 17052
subst 17032 17024 16842 17051 17053
+ 1 17027
= 17028 17055
= 17026 1
* 6757 51
* 6757 127
+ 17058 17059
* 6677 51
* 6677 142
+ 17061 17062
= 17063 1
+ 6757 17059
+ 6677 17062
= 17066 16887
= 17062 1
* 1631 127
* 1 17069
* 6169 142
* 5 17071
= 17072 59
spec 6817 127 6818
refl 17070
law 17075
subst 17073 17069 16840 17074 17076
* 6677 1
* 5 6815
= 17078 17079
spec 85 1631 3474
spec 17080 127 17081
subst 17068 17070 16841 17077 17082
refl 17065
law 17084
subst 17067 17059 16841 17083 17085
+ 1 17062
= 17063 17087
spec 53 6757 2077
refl 17060
law 17090
subst 17088 17058 6757 17089 17091
subst 17064 17065 17015 17086 17092
* 6677 319
+ 17061 17078
= 17094 17095
* 16947 8
* 16947 5
* 16947 1
+ 17098 17099
= 17097 17100
all 17101
spec 74 6757 2077
spec 17102 51 17103
spec 17096 127 17104
subst 17057 17060 17015 17093 17105
refl 17025
law 17107
subst 17056 17023 17015 17106 17108
subst 17029 17030 17016 17054 17109
* 16992 1
+ 17078 341
= 17111 17112
* 16948 1
+ 17099 59
= 17114 17115
all 17116
spec 80 6757 2077
spec 17117 17 17118
spec 17113 3545 17119
subst 17014 17025 17016 17110 17120
subst 17014 17016 16855 17022 17121
refl 17011
law 17123
subst 17013 17005 16855 17122 17124
+ 1 17008
= 17009 17126
= 17007 1
* 64 51
* 64 127
+ 17129 17130
* 6197 51
* 6197 142
+ 17132 17133
= 17134 1
+ 64 17130
+ 6197 17133
= 17137 16873
* 6197 1
* 5 70
= 17139 17140
spec 85 5 3474
spec 17141 127 17142
refl 17136
law 17144
subst 17138 17130 16839 17143 17145
+ 1 17133
= 17134 17147
spec 53 64 2077
refl 17131
law 17150
subst 17148 17129 64 17149 17151
subst 17135 17136 16996 17146 17152
* 6197 319
+ 17132 17139
= 17154 17155
* 1631 8
* 1631 5
+ 17158 6787
= 17157 17159
all 17160
spec 74 64 2077
spec 17161 51 17162
spec 17156 127 17163
subst 17128 17131 16996 17153 17164
refl 17006
law 17166
subst 17127 17004 16996 17165 17167
subst 17010 17011 16997 17125 17168
* 16993 1
+ 17139 17111
= 17170 17171
* 16904 1
+ 6787 59
= 17173 17174
all 17175
spec 80 64 2077
spec 17176 16989 17177
spec 17172 3545 17178
subst 16995 17006 16997 17169 17179
subst 16995 16997 16857 17003 17180
* 16990 386
* 16993 648
= 17183 17170
refl 17182
law 17185
subst 17184 386 3545 11706 17186
* 1 648
= 16850 17188
= 16849 1
+ 64 6757
+ 17191 17
+ 6197 6677
+ 17193 1
+ 6197 16887
= 17194 17195
spec 16982 6757 16983
spec 17196 17 17197
= 16849 3573
= 16848 1
* 1 16897
* 5 25
+ 6197 59
= 17202 17203
spec 73 5 12013
spec 17204 1631 17205
= 16848 59
= 1491 1
= 1491 42
refl 532
law 17210
subst 17209 436 1631 6766 17211
subst 17208 16904 16897 16913 17212
refl 535
law 17214
subst 17207 532 16897 17213 17215
subst 17200 17201 17191 17206 17216
refl 536
law 17218
subst 17199 535 17191 17217 17219
subst 17190 17192 16990 17198 17220
refl 537
law 17222
subst 17189 536 16990 17221 17223
subst 16988 17182 16991 17187 17224
subst 16988 16991 16857 17181 17225
refl 538
law 17227
subst 16987 537 16857 17226 17228
subst 16853 16858 16847 16986 17229
subst 16852 538 16847 17230 17228
+ 16841 16897
+ 6757 17232
+ 16839 17233
+ 64 17234
+ 17 17235
+ 17 6169
+ 16861 17237
+ 6677 17238
+ 16859 17239
+ 6197 17240
+ 127 17241
= 17242 1
+ 17 17234
+ 64 17244
+ 127 17240
+ 6197 17246
= 17247 16873
= 17246 1
+ 17 17233
+ 16839 17250
+ 127 17239
+ 16859 17252
= 17253 16880
= 17252 1
+ 17 17232
+ 6757 17256
+ 127 17238
+ 6677 17258
= 17259 16887
= 17258 1
+ 16841 16898
+ 127 17237
+ 16861 17263
= 17264 16894
refl 17262
law 17266
subst 17265 16898 16843 16903 17267
+ 127 16894
+ 16861 128
= 17269 17270
spec 3610 16841 3611
spec 17271 16897 17272
subst 17261 17262 16844 17268 17273
refl 17257
law 17275
subst 17260 17256 16844 17274 17276
+ 127 16887
+ 6677 128
= 17278 17279
spec 3610 6757 3611
spec 17280 17232 17281
subst 17255 17257 16845 17277 17282
refl 17251
law 17284
subst 17254 17250 16845 17283 17285
+ 127 16880
+ 16859 128
= 17287 17288
spec 3610 16839 3611
spec 17289 17233 17290
subst 17249 17251 16846 17286 17291
refl 17245
law 17293
subst 17248 17244 16846 17292 17294
+ 127 16873
+ 6197 128
= 17296 17297
spec 3610 64 3611
spec 17298 17234 17299
subst 17243 17245 16847 17295 17300
= 16837 128
= 16836 1
+ 1 1788
+ 51 17304
* 17305 16897
+ 5 3470
+ 51 17307
* 17308 17237
= 17309 1
+ 16839 17015
+ 64 17311
+ 16897 17312
+ 16859 17017
+ 6197 17314
+ 17237 17315
= 17316 1
+ 16841 1631
+ 6757 17318
+ 16839 17319
+ 64 17320
+ 5 17321
+ 16861 6169
+ 6677 17323
+ 16859 17324
+ 6197 17325
+ 17 17326
= 17327 1
+ 5 17320
+ 64 17329
+ 17 17325
+ 6197 17331
= 17332 16873
= 17331 1
+ 5 17319
+ 16839 17335
+ 17 17324
+ 16859 17337
= 17338 16880
= 17337 1
+ 5 17318
+ 6757 17341
+ 17 17323
+ 6677 17343
= 17344 16887
+ 17 16894
+ 16861 25
= 17346 17347
spec 16484 16841 16485
spec 17348 1631 17349
refl 17342
law 17351
subst 17345 17341 17232 17350 17352
+ 17 16887
+ 6677 25
= 17354 17355
spec 16484 6757 16485
spec 17356 17318 17357
subst 17340 17342 17233 17353 17358
refl 17336
law 17360
subst 17339 17335 17233 17359 17361
+ 17 16880
+ 16859 25
= 17363 17364
spec 16484 16839 16485
spec 17365 17319 17366
subst 17334 17336 17234 17362 17367
refl 17330
law 17369
subst 17333 17329 17234 17368 17370
+ 17 16873
+ 6197 25
= 17372 17373
spec 16484 64 16485
spec 17374 17320 17375
subst 17328 17330 17235 17371 17376
+ 1631 17312
+ 5 17378
+ 6169 17315
+ 17 17380
= 17381 25
= 17380 1
+ 1631 17311
+ 64 17384
+ 6169 17314
+ 6197 17386
= 17387 16873
= 17386 1
+ 1631 17015
+ 16839 17390
+ 6169 17017
+ 16859 17392
= 17393 16880
= 17392 1
+ 1631 16841
+ 6757 17396
+ 6169 16861
+ 6677 17398
= 17399 16887
spec 16911 16841 16912
refl 17397
law 17402
subst 17400 17396 17318 17401 17403
+ 6169 16887
+ 6677 16909
= 17405 17406
+ 6462 8
+ 6462 1
+ 5 17409
= 17408 17410
all 17411
spec 34 1631 2077
spec 17412 6757 17413
spec 17407 16841 17414
subst 17395 17397 17319 17404 17415
refl 17391
law 17417
subst 17394 17390 17319 17416 17418
+ 6169 16880
+ 16859 16909
= 17420 17421
spec 17412 16839 17413
spec 17422 17015 17423
subst 17389 17391 17320 17419 17424
refl 17385
law 17426
subst 17388 17384 17320 17425 17427
+ 6169 16873
+ 6197 16909
= 17429 17430
spec 17412 64 17413
spec 17431 17311 17432
subst 17383 17385 17321 17428 17433
refl 17379
law 17435
subst 17382 17378 17321 17434 17436
+ 17237 1
+ 17 16909
= 17438 17439
spec 16164 1631 16165
spec 17440 17312 17441
subst 17317 17379 17322 17437 17442
subst 17317 17322 17235 17377 17443
* 51 16897
* 17304 16897
+ 17445 17446
* 51 17237
* 17307 17237
+ 17448 17449
= 17450 1
+ 16897 17446
+ 17237 17449
= 17453 17438
= 17449 1
+ 16839 16841
+ 17191 17456
+ 16859 16861
+ 17193 17458
= 17459 1
+ 6757 17456
+ 64 17461
+ 6677 17458
+ 6197 17463
= 17464 16873
+ 6677 16880
+ 16859 16887
= 17466 17467
+ 16947 1
+ 5 17469
= 16950 17470
all 17471
spec 34 6757 2077
spec 17472 16839 17473
spec 17468 16841 17474
refl 17462
law 17476
subst 17465 17461 17311 17475 17477
spec 17196 17456 17197
subst 17460 17462 17312 17478 17479
* 1788 16897
+ 17201 17481
* 5 17237
* 3470 17237
+ 17483 17484
= 17485 1
+ 17191 17481
+ 17193 17484
= 17488 17194
= 17484 1
* 1788 5
* 1788 1631
+ 17491 17492
* 3470 17
* 3470 6169
+ 17494 17495
= 17496 1
+ 16839 17492
+ 16859 17495
= 17499 16880
= 17495 1
* 127 1631
* 1 17502
* 142 6169
* 5 17504
= 17505 59
= 17504 1
* 436 127
* 1490 142
= 17509 3478
refl 17508
law 17511
subst 17510 436 1631 6766 17512
= 1 17509
* 142 341
= 6744 17515
spec 3492 17 3493
spec 17516 127 17517
subst 17514 17508 17502 17518 17512
subst 17507 17508 17069 17513 17519
subst 17507 17069 16840 17074 17520
refl 17503
law 17522
subst 17506 17502 16840 17521 17523
spec 3473 1631 3475
subst 17501 17503 16841 17524 17525
refl 17498
law 17527
subst 17500 17492 16841 17526 17528
+ 1 17495
= 17496 17530
= 17494 1
* 1 163
* 5 161
= 17534 59
refl 17533
law 17536
subst 17535 163 1866 4589 17537
spec 3473 5 3475
subst 17532 17533 16839 17538 17539
refl 17493
law 17541
subst 17531 17491 16839 17540 17542
subst 17497 17498 17456 17529 17543
* 3470 25
+ 17494 3471
= 17545 17546
* 1621 8
* 1621 5
* 1621 1
+ 17549 17550
= 17548 17551
all 17552
spec 74 1788 2077
spec 17553 5 17554
spec 17547 1631 17555
subst 17490 17493 17456 17544 17556
refl 17487
law 17558
subst 17489 17481 17456 17557 17559
+ 1 17484
= 17485 17561
refl 17482
law 17563
subst 17562 17201 17191 17206 17564
subst 17486 17487 17457 17560 17565
* 17307 1
+ 59 3471
= 17567 17568
spec 79 1788 16327
spec 17569 16897 17570
subst 17455 17482 17457 17566 17571
subst 17455 17457 17312 17480 17572
refl 17452
law 17574
subst 17454 17446 17312 17573 17575
+ 1 17449
= 17450 17577
= 17448 1
* 51 1631
+ 248 17580
* 51 6169
+ 5680 17582
= 17583 1
+ 5 17580
+ 17 17582
= 17586 25
spec 56 1631 2077
refl 17585
law 17589
subst 17587 17580 1631 17588 17590
+ 1 17582
= 17583 17592
refl 17581
law 17594
subst 17593 248 5 11678 17595
subst 17584 17585 16897 17591 17596
* 51 25
+ 5680 55
= 17598 17599
spec 10479 5 10480
spec 17600 1631 17601
subst 17579 17581 16897 17597 17602
refl 17447
law 17604
subst 17578 17445 16897 17603 17605
subst 17451 17452 17313 17576 17606
* 17308 1
+ 55 17567
= 17608 17609
spec 10499 17304 10500
spec 17610 16897 17611
subst 17310 17447 17313 17607 17612
subst 17310 17313 17235 17444 17613
* 17305 532
* 17308 1491
= 17616 17608
refl 17615
law 17618
subst 17617 532 16897 17213 17619
* 1 1491
= 16836 17621
= 753 1
+ 17304 51
+ 17307 51
= 17625 1
+ 51 1788
+ 1 17627
+ 5 319
= 17629 10447
spec 34 1 2077
spec 33 51 17631
spec 17630 1788 17632
+ 1788 51
+ 1 17634
+ 3470 51
+ 5 17636
= 17637 8
+ 3470 1
+ 1 3470
= 17639 17640
spec 15 1788 2077
spec 17641 51 17642
refl 17635
law 17644
subst 17638 17634 17627 17643 17645
+ 17307 1
+ 5 17639
= 17647 17648
spec 22 1788 16206
spec 17649 51 17650
subst 17626 17635 17628 17646 17651
subst 17626 17628 17305 17633 17652
s 17304
= 1 17625
+ 17304 0
s 17656
+ 17307 0
s 17658
= 17659 208
add0 17304
law 17661
refl 17657
law 17663
subst 17660 17656 17304 17662 17664
addS 17304 0
law 17666
subst 17626 17657 17654 17665 17667
refl 17624
law 17669
subst 17655 17624 17654 17668 17670
= 753 208
= 655 1
* 3545 1
* 3602 5
= 17675 1
+ 55 341
+ 248 1394
= 17678 1
+ 1 341
+ 5 1394
= 17681 8
refl 17680
law 17683
subst 17682 341 1788 3481 17684
+ 1 1394
= 17678 17686
refl 17677
law 17688
subst 17687 55 1 11377 17689
subst 17679 17680 17304 17685 17690
spec 11685 1 11686
subst 17676 17677 17304 17691 17692
= 655 64
refl 391
law 17695
subst 17694 386 3545 11706 17696
subst 17673 17674 17304 17693 17697
refl 531
law 17699
subst 17672 391 17304 17698 17700
subst 17623 17654 17624 17671 17701
subst 17623 17624 17305 17653 17702
refl 533
law 17704
subst 17622 531 17305 17703 17705
subst 17303 17615 17306 17620 17706
subst 17303 17306 17235 17614 17707
refl 534
law 17709
subst 17302 533 17235 17708 17710
subst 16838 17236 16847 17301 17711
subst 16838 16847 538 17231 17712
gen 17713
gen 17714
gen 17715
gen 17716
mp 543 16835 17717
intro 17718
imp 510 15641
all 17720
imp 17721 89
all 17722
imp 17723 89
imp 219 17724
all 17725
spec 17725 1 2077
mp 107 17727 11436
intro 17728
imp 390 15641
all 17730
imp 17731 89
all 17732
imp 17733 89
imp 466 17734
imp 17725 17735
all 17736
imp 10186 521
all 17738
imp 17739 89
all 17740
imp 17741 89
imp 112 17742
ind 17725
s 7894
* 17745 1
* 268 0
s 17747
= 17746 17748
imp 17749 89
all 17750
imp 17751 89
imp 10186 17752
all 17753
spec 17740 0 2077
mp 17754 17755 10201
intro 17756
intro 17757
mp 17743 17744 17758
spec 14881 5 14882
mp 117 17760 14884
mp 466 17761 2077
mp 219 2077 17762
* 14391 17
s 17764
= 15651 17765
imp 17766 89
all 17767
imp 17768 89
imp 6960 17769
all 17770
imp 17771 89
all 17772
imp 17773 89
* 471 5
= 17775 15839
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
* 601 5
= 17782 15850
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 1458 17789
imp 11051 17790
imp 14389 17791
imp 7031 17792
imp 2192 5072
imp 332 17794
all 17795
* 772 5
s 15875
= 17797 17798
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 466 17805
imp 2362 17806
imp 17796 17807
imp 7060 17808
all 17809
imp 451 5108
imp 332 17811
all 17812
* 805 5
* 13680 1
s 17815
= 17814 17816
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 466 17823
imp 462 17824
imp 17813 17825
imp 7098 17826
all 17827
all 17828
spec 487 127 2077
spec 17829 17 17830
spec 17810 17 17831
spec 17793 5 17832
mp 447 17833 2077
mp 458 17834 2077
mp 6850 17835 11081
mp 827 17836 2077
* 15980 17
s 17838
= 16008 17839
imp 17840 89
all 17841
imp 17842 89
imp 10045 17843
all 17844
imp 17845 89
all 17846
imp 17847 89
= 7 876
imp 17849 89
all 17850
imp 17851 89
* 14636 1
* 14667 17
s 17854
= 17853 17855
imp 17856 89
all 17857
imp 17858 89
imp 17852 17859
all 17860
imp 17861 89
all 17862
imp 17863 89
* 142 17839
+ 17865 17
* 15980 17866
s 17867
= 16008 17868
imp 17869 89
all 17870
imp 17871 89
imp 10045 17872
all 17873
* 17 15839
+ 17875 1
spec 17862 17876 2077
* 805 1
= 17878 5
imp 17879 89
all 17880
imp 17881 89
s 16084
* 15700 17883
* 127 17883
+ 17885 5
* 14391 17886
s 17887
= 1 17868
* 15980 1
s 17890
* 142 17891
+ 17892 1
* 15980 17893
s 17894
* 15982 17891
= 17895 17896
* 14667 1
s 17898
* 5 17899
+ 17900 1
* 14667 17901
s 17902
* 14667 5
s 17904
* 17905 17899
= 17903 17906
all 17907
spec 498 14391 2077
spec 17908 127 17909
spec 17897 5 17910
refl 17888
law 17912
subst 17889 17888 17884 17911 17913
imp 2296 89
* 15982 17839
= 16008 17916
imp 17917 89
all 17918
imp 17919 89
* 14667 282
s 17921
= 17878 17922
imp 17923 89
all 17924
imp 17925 89
* 17922 5
= 17878 17927
imp 17928 89
all 17929
imp 17930 89
imp 17926 17931
= 15932 17
imp 17933 89
all 17934
imp 17935 89
= 15932 69
imp 17937 89
all 17938
imp 17939 89
imp 17936 17940
all 17941
* 208 599
s 17943
spec 352 17944 2077
spec 17942 15700 17945
spec 17932 17883 17946
= 17853 17922
imp 17948 89
all 17949
imp 17950 89
imp 7432 17951
spec 17952 1 2077
spec 224 142 12255
spec 354 142 6961
mp 10045 17955 2077
mp 2112 17954 17956
mp 17915 17957 2077
mp 1499 17953 17958
mp 16012 17947 17959
mp 17920 2077 17960
intro 17961
* 14667 127
s 17963
* 17922 17964
= 17853 17965
imp 17966 89
all 17967
imp 17968 89
subst 1000 1 142 2077 3245
* 876 777
s 17971
* 17972 1
= 17973 5
imp 17974 89
all 17975
imp 17976 89
* 17883 15700
= 1 17916
* 15982 1
* 1 15982
= 17980 17981
spec 66 15700 2077
spec 17982 17883 17983
refl 17884
law 17985
subst 17979 17884 17978 17984 17986
* 13650 1
= 17988 17839
imp 17989 89
all 17990
imp 17991 89
= 17973 17964
imp 17993 89
all 17994
imp 17995 89
* 17964 5
= 17973 17997
imp 17998 89
all 17999
imp 18000 89
imp 17996 18001
* 1830 810
s 18003
* 18004 1
= 18005 17
imp 18006 89
all 18007
imp 18008 89
= 18005 69
imp 18010 89
all 18011
imp 18012 89
imp 18009 18013
all 18014
spec 352 13621 2077
spec 18015 17883 18016
spec 18002 15700 18017
* 13621 17
= 18019 17883
spec 17990 17 2077
mp 18020 18021 2077
intro 18022
mp 17992 18018 18023
subst 17977 17978 17884 17987 18024
subst 17969 142 1 17970 18025
mp 17920 2077 18026
intro 18027
mp 17915 17962 18028
intro 18029
dne 18030
subst 17882 17884 17888 17914 18031
intro 18032
gen 18033
mp 17874 17877 18034
intro 18035
mp 17864 2077 18036
intro 18037
gen 18038
mp 17778 2077 18039
intro 18040
dne 18041
mp 17848 2077 18042
intro 18043
gen 18044
mp 17781 17837 18045
intro 18046
dne 18047
mp 17774 2077 18048
intro 18049
gen 18050
mp 17723 17763 18051
intro 18052
dne 18053
intro 18054
intro 18055
gen 18056
mp 17737 17759 18057
mp 17726 17729 18058
intro 18059
intro 18060
gen 18061
gen 18062
mp 530 17719 18063
intro 18064
* 17 11484
+ 18066 5
* 127 18067
s 18068
= 18069 1
* 5 1163
* 1 18071
+ 4558 6197
+ 18072 18073
+ 51 18074
s 436
* 18076 11484
= 1 18077
= 18077 1
+ 51 6197
+ 51 4558
* 18080 18081
+ 51 1631
* 18083 11518
= 18084 1
+ 18072 6197
+ 18081 18086
* 5 16840
+ 18088 1631
+ 11518 18089
= 18090 1
+ 4558 18086
+ 51 18092
+ 1866 18089
+ 51 18094
= 18095 319
+ 18088 1
+ 1866 18097
+ 1866 1
+ 18088 18099
= 18098 18100
+ 1626 8
+ 5 11522
= 18102 18103
all 18104
spec 34 4558 2077
spec 18105 18072 18106
spec 18101 6197 18107
refl 18093
law 18109
subst 18096 18092 18074 18108 18110
+ 11518 1
+ 51 18099
= 18112 18113
spec 10449 4558 10450
spec 18114 18086 18115
subst 18091 18093 18075 18111 18116
* 51 18081
* 6197 18081
+ 18118 18119
* 51 11518
* 1631 11518
+ 18121 18122
= 18123 1
+ 18081 18119
+ 11518 18122
= 18126 18112
= 18122 1
+ 6197 18072
+ 1631 1
+ 1 1631
= 18130 18131
spec 15 6197 2077
spec 18132 18072 18133
* 6197 4558
+ 17132 18135
* 1631 51
* 1631 1866
+ 18137 18138
= 18139 1
+ 6197 18135
+ 1631 18138
= 18142 18130
= 18138 1
* 1 1163
* 5 18145
* 5 10887
* 17 18147
= 18148 1
* 64 1163
spec 17141 1163 17142
* 59 1163
* 69 10887
* 1 10887
= 18153 18154
refl 18152
law 18156
subst 18155 59 64 6114 18157
= 1 18153
spec 4582 1 4583
spec 84 1163 18160
subst 18159 18152 18146 18161 18157
subst 18149 18152 18150 18158 18162
subst 18149 18150 18072 18151 18163
* 17 4558
* 5 18165
* 127 1866
* 17 18167
= 18168 70
= 18167 1
* 4558 17
spec 6794 17 6795
* 70 17
* 163 127
= 18174 1788
refl 18173
law 18176
subst 18175 70 4558 6319 18177
= 1 18174
spec 4581 17 6805
subst 18179 18173 18165 18180 18177
subst 18170 18173 18171 18178 18181
subst 18170 18171 18145 18172 18182
refl 18166
law 18184
subst 18169 18165 18145 18183 18185
spec 8802 4558 8803
subst 18144 18166 18146 18186 18187
subst 18144 18146 18072 18164 18188
refl 18141
law 18190
subst 18143 18135 18072 18189 18191
+ 1 18138
= 18139 18193
spec 53 6197 2077
refl 18136
law 18196
subst 18194 17132 6197 18195 18197
subst 18140 18141 18129 18192 18198
* 1631 319
+ 18137 6787
= 18200 18201
* 6169 8
+ 6679 6815
= 18203 18204
all 18205
spec 74 6197 2077
spec 18206 51 18207
spec 18202 4558 18208
subst 18128 18136 18129 18199 18209
subst 18128 18129 18086 18134 18210
refl 18125
law 18212
subst 18127 18119 18086 18211 18213
+ 1 18122
= 18123 18215
= 18121 1
* 51 4558
+ 1054 18218
* 51 1866
+ 1054 18220
= 18221 1
+ 51 18218
+ 51 18220
= 18224 319
spec 56 4558 2077
refl 18223
law 18227
subst 18225 18218 4558 18226 18228
+ 1 18220
= 18221 18230
refl 18219
law 18232
subst 18231 1054 51 10463 18233
subst 18222 18223 18081 18229 18234
spec 10475 4558 10481
subst 18217 18219 18081 18235 18236
refl 18120
law 18238
subst 18216 18118 18081 18237 18239
subst 18124 18125 18087 18214 18240
* 18083 1
+ 55 6787
= 18242 18243
spec 10499 6197 10500
spec 18244 18081 18245
subst 18085 18120 18087 18241 18246
subst 18085 18087 18075 18117 18247
* 18080 489
* 18083 11484
= 18250 18242
= 11484 1
+ 4558 51
+ 1 1866
= 18099 18254
spec 15 4558 2077
spec 18255 51 18256
s 4558
= 1 11521
= 11521 1
+ 4558 0
s 18261
= 11538 208
add0 4558
law 18264
refl 18262
law 18266
subst 18263 18261 4558 18265 18267
addS 4558 0
law 18269
subst 18260 18262 18258 18268 18270
refl 18253
law 18272
subst 18259 18253 18258 18271 18273
= 11484 208
refl 489
law 18276
subst 18275 70 4558 6319 18277
subst 18252 18258 18253 18274 18278
subst 18252 18253 18081 18257 18279
refl 18249
law 18281
subst 18251 489 18081 18280 18282
* 1 11484
= 18077 18284
= 18076 1
+ 6197 51
spec 18132 51 18133
s 6197
+ 1631 51
= 1 18290
= 18290 1
+ 6197 0
s 18293
+ 1631 0
s 18295
= 18296 208
add0 6197
law 18298
refl 18294
law 18300
subst 18297 18293 6197 18299 18301
addS 6197 0
law 18303
subst 18292 18294 18289 18302 18304
refl 18287
law 18306
subst 18291 18287 18289 18305 18307
= 18076 208
refl 494
law 18310
subst 18309 69 6197 6200 18311
subst 18286 18289 18287 18308 18312
subst 18286 18287 18080 18288 18313
refl 495
law 18315
subst 18285 494 18080 18314 18316
subst 18079 18249 18082 18283 18317
subst 18079 18082 18075 18248 18318
subst 18078 495 18075 18319 18316
+ 18074 51
+ 1866 1631
+ 18088 18322
+ 18323 51
= 18324 1
+ 51 18073
+ 18072 18326
+ 18088 319
+ 51 18097
= 18328 18329
* 17 16860
+ 18331 8
+ 18331 1
+ 5 18333
= 18332 18334
all 18335
spec 34 18072 2077
spec 18336 51 18337
spec 18330 18073 18338
+ 18073 51
+ 18072 18340
+ 18322 51
+ 18088 18342
= 18343 18097
= 18342 1
+ 4558 18080
+ 1866 319
= 18347 18113
spec 18105 51 18106
spec 18348 6197 18349
+ 4558 18287
+ 1866 18290
= 18352 18099
refl 18351
law 18354
subst 18353 18287 18080 18288 18355
+ 18322 1
+ 1866 18130
= 18357 18358
+ 1626 5
+ 18360 1
= 18361 18102
all 18362
spec 23 4558 2077
spec 18363 6197 18364
spec 18359 51 18365
subst 18345 18351 18346 18356 18366
subst 18345 18346 18326 18350 18367
refl 18341
law 18369
subst 18344 18340 18326 18368 18370
+ 18323 1
+ 18088 18357
= 18372 18373
+ 18331 5
+ 18375 1
= 18376 18332
all 18377
spec 23 18072 2077
spec 18378 18073 18379
spec 18374 51 18380
subst 18325 18341 18327 18371 18381
subst 18325 18327 18075 18339 18382
s 18074
= 1 18324
+ 18074 0
s 18386
+ 18323 0
s 18388
= 18389 208
add0 18074
law 18391
refl 18387
law 18393
subst 18390 18386 18074 18392 18394
addS 18074 0
law 18396
subst 18325 18387 18384 18395 18397
refl 18321
law 18399
subst 18385 18321 18384 18398 18400
= 18069 208
= 18068 1
* 1 6197
+ 18404 5
+ 1 18405
* 17 18406
* 5 1631
+ 18408 17
+ 5 18409
* 127 18410
= 18411 1
* 17 18405
+ 70 18413
* 127 18409
+ 163 18415
= 18416 1
+ 4558 18413
+ 1866 18415
= 18419 18099
= 18415 1
* 17 18404
+ 18422 69
* 127 18408
+ 18424 436
= 18425 1
+ 18072 69
+ 18088 436
= 18428 18097
refl 18427
law 18430
subst 18429 69 6197 6200 18431
+ 1 436
= 18425 18433
= 18424 1
* 17 6197
* 1 18436
* 5 17502
= 18438 59
= 17502 1
* 6197 17
spec 8802 17 8803
* 69 17
= 17508 1788
refl 18443
law 18445
subst 18444 69 6197 6200 18446
= 1 17508
spec 8812 17 8813
subst 18448 18443 18436 18449 18446
subst 18440 18443 18441 18447 18450
subst 18440 18441 18071 18442 18451
refl 18437
law 18453
subst 18439 18436 18071 18452 18454
* 4558 6197
spec 6794 6197 6795
* 70 6197
* 163 1631
= 18459 6757
refl 18458
law 18461
subst 18460 70 4558 6319 18462
= 1 18459
spec 4581 6197 6805
subst 18464 18458 18422 18465 18462
subst 18435 18458 18456 18463 18466
subst 18435 18456 18437 18457 18467
subst 18435 18437 18072 18455 18468
refl 18423
law 18470
subst 18434 18422 18072 18469 18471
subst 18426 18427 18086 18432 18472
+ 18408 1
* 127 18474
+ 18424 341
= 18475 18476
spec 17047 18404 17048
spec 18477 5 18478
subst 18421 18423 18086 18473 18479
refl 18418
law 18481
subst 18420 18413 18086 18480 18482
+ 1 18415
= 18416 18484
refl 18414
law 18486
subst 18485 70 4558 6319 18487
subst 18417 18418 18092 18483 18488
spec 17047 1 17048
spec 16270 18405 18490
subst 18412 18414 18092 18489 18491
subst 18412 18092 18074 18108 18492
= 18068 341
= 18067 1
+ 18405 1
+ 18409 5
= 18497 1
+ 18404 13
+ 18408 8
+ 5 18474
= 18500 18501
* 17 6169
+ 18503 8
+ 18503 1
+ 5 18505
= 18504 18506
all 18507
spec 34 18404 2077
spec 18508 1 18509
spec 18502 5 18510
+ 18404 8
+ 18408 18
= 18513 18474
refl 18512
law 18515
subst 18514 8 13 9493 18516
+ 18409 1
+ 18408 25
= 18518 18519
+ 18503 5
+ 18521 1
= 18522 18504
all 18523
spec 23 18404 2077
spec 18524 5 18525
spec 18520 1 18526
subst 18498 18512 18499 18517 18527
subst 18498 18499 18406 18511 18528
= 18067 13
= 18066 1
* 5 18081
* 17 11518
= 18533 1
+ 5 18404
spec 7503 18404 7504
* 5 4558
+ 12002 18537
* 17 1866
+ 6232 18539
= 18540 1
+ 5 18537
+ 17 18539
= 18543 25
= 18539 1
* 64 17
spec 17141 17 17142
* 59 17
* 69 127
= 18549 1788
refl 18548
law 18551
subst 18550 59 64 6114 18552
= 1 18549
spec 84 17 18160
subst 18554 18548 18537 18555 18552
subst 18545 18548 18546 18553 18556
subst 18545 18546 18404 18547 18557
refl 18542
law 18559
subst 18544 18537 18404 18558 18560
+ 1 18539
= 18540 18562
refl 18538
law 18564
subst 18563 12002 5 3247 18565
subst 18541 18542 18535 18561 18566
spec 16286 4558 16287
subst 18534 18538 18535 18567 18568
subst 18534 18535 18405 18536 18569
= 18066 70
refl 490
law 18572
subst 18571 489 18081 18280 18573
subst 18531 18532 18405 18570 18574
refl 491
law 18576
subst 18530 490 18405 18575 18577
subst 18495 18496 18406 18529 18578
refl 492
law 18580
subst 18494 491 18406 18579 18581
subst 18403 18407 18074 18493 18582
refl 493
law 18584
subst 18402 492 18074 18583 18585
subst 18070 18384 18321 18401 18586
subst 18070 18321 18075 18383 18587
subst 18070 18075 495 18320 18588
gen 18589
gen 18590
gen 18591
mp 499 18065 18592
intro 18593
* 13007 5
* 13621 1
s 18596
= 18595 18597
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
= 58 282
imp 18605 89
all 18606
spec 14388 208 2077
spec 323 1 2077
mp 323 18608 18609
spec 6968 127 6977
+ 208 5
= 18612 17
spec 508 5 2077
+ 6 17
= 18615 1
+ 51 13
+ 183 5
= 1 18618
= 18618 1
+ 3543 5
= 18621 1
+ 51 18
= 18623 319
refl 10447
law 18625
subst 18624 8 13 9493 18626
+ 3543 1
+ 51 25
= 18628 18629
spec 10449 5 10450
spec 18630 1 18631
subst 18622 10447 18617 18627 18632
= 18618 13
= 183 1
spec 7503 51 7504
= 1 3572
= 3572 1
= 3580 208
refl 11363
law 18640
subst 18639 8589 5 8591 18641
addS 5 0
law 18643
subst 18638 11363 6 18642 18644
refl 11359
law 18646
subst 18637 11359 6 18645 18647
subst 18635 11359 10445 18636 18648
refl 7
law 18650
subst 18634 6 10445 18649 18651
subst 18620 10446 18617 18633 18652
subst 18619 7 18617 18653 18651
+ 319 5
spec 10448 5 11989
= 18615 42
refl 18612
law 18658
subst 18657 208 319 11384 18659
subst 18616 18655 18617 18656 18660
subst 18616 18617 7 18654 18661
subst 18616 7 17 2077 18662
mp 18613 18614 18663
intro 18664
mp 510 18611 18665
mp 10954 18666 2077
mp 1458 18610 18667
* 14526 5
s 17988
= 18669 18670
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
* 13007 1
* 13006 13006
* 13006 18679
s 18680
= 18678 18681
imp 18682 89
all 18683
= 319 13006
imp 18685 89
all 18686
imp 18687 89
spec 434 467 2077
= 319 655
imp 18690 89
all 18691
imp 18692 89
imp 332 18693
imp 7841 18694
spec 339 183 2077
spec 18695 282 18696
mp 7837 18697 15817
mp 7060 18698 2077
mp 18688 18689 18699
* 650 777
s 18701
* 18702 5
s 17973
= 18703 18704
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
* 648 14525
* 11218 18712
+ 18713 5
* 14526 18714
= 18715 18670
imp 18716 89
all 18717
imp 18718 89
* 386 13006
* 2781 18720
+ 18721 1
spec 18709 18722 2077
* 13007 18722
* 13621 18721
s 18725
= 18724 18726
spec 18717 18721 2077
= 18715 1
* 13007 18721
+ 18730 18678
* 14526 18713
+ 18732 18669
= 18733 1
+ 18730 18681
* 14525 14525
* 14525 18736
s 18737
+ 18732 18738
= 18739 1
* 600 18721
s 18741
+ 18730 18742
* 13559 18713
s 18744
+ 18732 18745
= 18746 1
+ 13007 600
* 18748 18721
s 18749
+ 14526 13559
* 18751 18713
s 18752
* 1 18713
s 18754
= 18753 18755
= 1 13650
= 13650 1
+ 386 183
* 18759 599
s 18760
+ 648 386
* 18762 606
s 18763
= 18764 1
+ 13006 600
s 18766
= 1 18751
+ 14526 1
+ 14525 1
s 18770
= 18769 18771
spec 11 13006 2077
spec 18772 600 18773
refl 18748
law 18775
subst 18768 18748 18767 18774 18776
= 18764 208
* 18762 1
+ 658 391
= 18779 18780
+ 650 5
* 18782 1
+ 15100 59
= 18783 18784
all 18785
spec 80 386 2077
spec 18786 183 18787
spec 18781 599 18788
refl 18761
law 18790
subst 18778 18760 18766 18789 18791
subst 18765 18767 18748 18777 18792
s 3364
= 13650 18794
+ 386 17
s 18796
= 1 18762
addS 386 17
law 18799
refl 18759
law 18801
subst 18798 18759 18797 18800 18802
= 650 208
+ 648 127
= 1 18805
refl 18796
law 18807
subst 18806 18796 142 2077 18808
refl 648
law 18810
subst 18804 142 18796 18809 18811
subst 16414 18797 18759 18803 18812
refl 13621
law 18814
subst 18795 648 18759 18813 18815
subst 18758 18761 18748 18793 18816
subst 18757 13621 18748 18817 18815
refl 18750
law 18819
subst 18756 18748 13621 18818 18820
+ 18730 18741
s 18822
+ 18732 18744
s 18824
= 18825 208
= 1 18752
* 18751 1
* 14526 1
* 13559 1
+ 18829 18830
= 18828 18831
+ 18702 5
* 18833 1
* 18702 1
+ 18835 59
= 18834 18836
all 18837
spec 80 13007 2077
spec 18838 600 18839
spec 18832 18721 18840
refl 18749
law 18842
subst 18827 18749 18822 18841 18843
refl 18823
law 18845
subst 18826 18822 18749 18844 18846
addS 18730 18741
law 18848
subst 18747 18823 18750 18847 18849
subst 18747 18750 18726 18821 18850
+ 18732 208
= 18739 18852
= 1 18744
= 18744 1
* 183 2781
* 599 18720
* 18856 18857
* 606 18712
* 1 18859
= 18860 18737
* 386 11218
= 1 18862
= 18862 1
* 386 7906
* 648 11209
= 18866 658
refl 18865
law 18868
subst 18867 7906 599 2077 18869
+ 18408 1866
+ 6197 18871
+ 5 18872
= 1 18866
= 18866 1
+ 5 6197
* 3545 18876
* 3602 16842
= 18878 1
+ 18876 18871
+ 16842 1
+ 17 18130
= 18881 18882
spec 16164 6197 16165
spec 18883 18871 18884
* 51 18876
* 127 18876
+ 18886 18887
* 51 16842
* 142 16842
+ 18889 18890
= 18891 1
+ 18876 18887
+ 16842 18890
= 18894 18881
= 18890 1
+ 1866 18408
spec 11524 18408 11525
* 127 6197
+ 163 18899
* 142 1631
+ 161 18901
= 18902 1
+ 1866 18899
+ 1626 18901
= 18905 11522
= 18901 1
* 5 436
* 17 1490
= 18909 70
refl 18908
law 18911
subst 18910 436 1631 6766 18912
* 1866 17
spec 4578 17 4584
* 163 17
* 161 127
= 18917 1788
refl 18916
law 18919
subst 18918 163 1866 4589 18920
= 1 18917
spec 4595 17 4596
subst 18922 18916 18899 18923 18920
subst 18907 18916 18914 18921 18924
subst 18907 18914 18908 18915 18925
subst 18907 18908 18408 18913 18926
refl 18904
law 18928
subst 18906 18899 18408 18927 18929
+ 1 18901
= 18902 18931
refl 18900
law 18933
subst 18932 163 1866 4589 18934
subst 18903 18904 18897 18930 18935
* 142 25
+ 161 1396
= 18937 18938
* 282 8
+ 1361 1363
= 18940 18941
all 18942
spec 74 127 2077
spec 18943 5 18944
spec 18939 6197 18945
subst 18896 18900 18897 18936 18946
subst 18896 18897 18871 18898 18947
refl 18893
law 18949
subst 18895 18887 18871 18948 18950
+ 1 18890
= 18891 18952
= 18889 1
* 51 6197
+ 248 18955
+ 5680 17580
= 18957 1
+ 5 18955
+ 17 17580
= 18960 25
spec 56 6197 2077
refl 18959
law 18963
subst 18961 18955 6197 18962 18964
+ 1 17580
= 18957 18966
refl 18956
law 18968
subst 18967 248 5 11678 18969
subst 18958 18959 18876 18965 18970
spec 17600 6197 17601
subst 18954 18956 18876 18971 18972
refl 18888
law 18974
subst 18953 18886 18876 18973 18975
subst 18892 18893 18880 18951 18976
spec 11685 18876 11686
subst 18879 18888 18880 18977 18978
subst 18879 18880 18873 18885 18979
* 3545 7906
* 3602 11209
= 18982 11683
= 11209 1
* 3543 5
* 3545 17
= 18986 1
+ 248 69
+ 5680 436
= 18989 1
+ 5 69
+ 17 436
= 18992 25
refl 18991
law 18994
subst 18993 69 6197 6200 18995
= 18989 18433
refl 18988
law 18998
subst 18997 248 5 11678 18999
subst 18990 18991 18876 18996 19000
= 17674 17677
spec 10499 17 10500
spec 19002 5 19003
subst 18987 18988 18876 19001 19004
= 11209 4558
refl 7906
law 19007
subst 19006 183 3543 3592 19008
subst 18984 18985 18876 19005 19009
refl 18981
law 19011
subst 18983 7906 18876 19010 19012
* 1 11209
= 18866 19014
subst 19015 386 3545 11706 18869
subst 18875 18981 18877 19013 19016
subst 18875 18877 18873 18980 19017
subst 18874 18865 18873 19018 18869
* 3543 11661
+ 17 1626
* 3545 19021
= 19022 1
+ 6197 18408
+ 11661 19024
+ 1631 18503
+ 19021 19026
= 19027 1
+ 1866 19024
+ 5 19029
+ 1626 19026
+ 17 19031
= 19032 25
= 19031 1
+ 6197 18897
+ 1626 18503
+ 1631 19036
= 19037 18130
refl 19035
law 19039
subst 19038 18897 18871 18898 19040
+ 1626 18130
+ 1631 11522
= 19042 19043
+ 884 8
+ 884 1
+ 5 19046
= 19045 19047
all 19048
spec 34 1866 2077
spec 19049 6197 19050
spec 19044 18408 19051
subst 19034 19035 18872 19041 19052
refl 19030
law 19054
subst 19033 19029 18872 19053 19055
+ 19021 1
+ 17 11522
= 19057 19058
spec 16164 1866 16165
spec 19059 19024 19060
subst 19028 19030 18873 19056 19061
* 51 11661
* 17 11661
+ 19063 19064
* 51 19021
* 127 19021
+ 19066 19067
= 19068 1
+ 11661 19064
+ 19021 19067
= 19071 19057
= 19067 1
+ 69 18539
* 127 1626
+ 436 19075
= 19076 1
+ 6197 18539
+ 1631 19075
= 19079 18130
= 19075 1
* 6197 127
spec 8802 127 8803
* 436 142
= 19084 3478
refl 18549
law 19086
subst 19085 69 6197 6200 19087
= 1 19084
spec 8812 127 8813
subst 19089 18549 18539 19090 19087
subst 19081 18549 19082 19088 19091
subst 19081 19082 18408 19083 19092
refl 19078
law 19094
subst 19080 18539 18408 19093 19095
+ 1 19075
= 19076 19097
refl 19074
law 19099
subst 19098 69 6197 6200 19100
subst 19077 19078 19024 19096 19101
* 127 25
+ 436 341
= 19103 19104
spec 17047 5 17048
spec 19105 1866 19106
subst 19073 19074 19024 19102 19107
refl 19070
law 19109
subst 19072 19064 19024 19108 19110
+ 1 19067
= 19068 19112
= 19066 1
+ 248 18220
* 51 1626
+ 5680 19116
= 19117 1
+ 5 18220
+ 17 19116
= 19120 25
spec 56 1866 2077
refl 19119
law 19123
subst 19121 18220 1866 19122 19124
+ 1 19116
= 19117 19126
refl 19115
law 19128
subst 19127 248 5 11678 19129
subst 19118 19119 11661 19125 19130
spec 17600 1866 17601
subst 19114 19115 11661 19131 19132
refl 19065
law 19134
subst 19113 19063 11661 19133 19135
subst 19069 19070 19025 19111 19136
spec 19002 11661 19003
subst 19023 19065 19025 19137 19138
subst 19023 19025 18873 19062 19139
* 3543 2781
* 3545 11218
= 19142 17674
refl 19141
law 19144
subst 19143 2781 11661 11710 19145
* 1 11218
= 18862 19147
refl 18856
law 19149
subst 19148 183 3543 3592 19150
subst 18864 19141 19020 19146 19151
subst 18864 19020 18873 19140 19152
subst 18864 18873 18865 19019 19153
subst 18864 18865 13006 18870 19154
subst 18863 18856 13006 19155 19150
* 14525 1
= 19157 18737
= 1 18859
= 18859 1
* 599 386
* 19161 13006
* 606 648
* 19163 14525
* 1 14525
= 19164 19165
spec 8682 386 8683
refl 19162
law 19168
subst 19166 19161 13006 19167 19169
= 1 19164
* 19163 1
* 606 658
= 19172 19173
spec 8708 386 8709
spec 19174 13006 19175
subst 19171 19162 18857 19176 19169
subst 19160 19162 18679 19170 19177
refl 18857
law 19179
subst 19159 18857 18679 19178 19180
refl 18680
law 19182
subst 19158 18679 18857 19181 19183
subst 18861 13006 18856 19156 19184
* 11218 1
* 13559 19186
* 18862 5116
= 19187 19188
* 13605 59
* 655 7241
= 19190 19191
all 19192
* 5594 59
* 1761 70
= 19194 19195
all 19196
all 19197
spec 442 183 2077
spec 19198 599 19199
spec 19193 2781 19200
spec 19189 18720 19201
subst 18855 18858 18680 19185 19202
refl 18741
law 19204
subst 18854 18741 18680 19203 19205
refl 18735
law 19207
subst 18853 18680 18741 19206 19208
subst 18740 18743 18726 18851 19209
+ 18732 1
= 18733 19211
refl 18731
law 19213
subst 19212 18678 18681 2077 19214
subst 18734 18735 18726 19210 19215
+ 18713 1
* 14526 19217
+ 18732 18829
= 19218 19219
* 18702 8
+ 18703 18835
= 19221 19222
all 19223
spec 74 13007 2077
spec 19224 18721 19225
spec 19220 1 19226
subst 18729 18731 18726 19216 19227
mp 18727 18728 19228
intro 19229
mp 18719 18723 19230
intro 19231
mp 18711 2077 19232
intro 19233
gen 19234
mp 18684 18700 19235
intro 19236
dne 19237
mp 18677 2077 19238
intro 19239
gen 19240
mp 18607 18668 19241
intro 19242
dne 19243
mp 18604 2077 19244
intro 19245
gen 19246
mp 465 2077 19247
intro 19248
dne 19249
intro 19250
intro 19251
intro 19252
intro 19253
gen 19254
gen 19255
gen 19256
gen 19257
mp 488 18594 19258
intro 19259
* 1490 69
= 19261 1
* 127 83
* 127 69
* 142 19264
= 19265 1
* 127 17140
* 161 163
= 1 19268
spec 4595 70 4596
refl 438
law 19271
subst 19269 438 19267 19270 19272
= 19265 1396
= 19264 1
* 17 163
= 1 19276
= 19276 1
= 19276 70
refl 17140
law 19280
subst 19279 70 4558 6319 19281
subst 19278 18537 18404 18558 19282
subst 19277 17140 18404 19283 19281
* 17 64
= 18899 1
* 1 69
= 18908 59
refl 19287
law 19289
subst 19288 69 6197 6200 19290
* 4558 5
spec 6794 5 6795
* 70 5
= 18916 4558
refl 19294
law 19296
subst 19295 70 4558 6319 19297
= 1 18916
spec 4581 5 6805
subst 19299 19294 19285 19300 19297
subst 19286 19294 19292 19298 19301
subst 19286 19292 19287 19293 19302
subst 19286 19287 18404 19291 19303
= 19264 341
refl 83
law 19306
subst 19305 59 64 6114 19307
subst 19275 19285 18404 19304 19308
subst 19275 18404 17140 19284 19309
refl 19263
law 19311
subst 19274 83 17140 19310 19312
subst 19266 19267 438 19273 19313
spec 17516 59 17517
subst 19262 19263 438 19314 19315
gen 19316
gen 19317
gen 19318
gen 19319
mp 443 19260 19320
intro 19321
* 17 1163
s 19323
= 7909 19324
imp 19325 89
all 19326
imp 19327 89
s 59
* 6 19329
= 19330 429
spec 19326 19329 2077
s 64
* 208 19333
* 1 10691
s 19335
= 19334 19336
* 6 5
s 19338
* 11876 19339
= 19340 1
+ 10691 19335
+ 10691 19342
+ 10691 19343
+ 1 19344
+ 1 19345
+ 1 19346
+ 51 19347
+ 51 19348
* 208 11165
s 19350
* 6 1068
s 19352
= 1 19353
= 19353 1
+ 19348 51
+ 427 428
+ 427 19357
+ 427 19358
+ 5 19359
+ 5 19360
+ 5 19361
+ 51 19362
+ 19363 51
= 19364 1
+ 19347 51
+ 51 19366
+ 19362 51
+ 51 19368
= 19369 319
= 19368 1
+ 51 19346
+ 1 19372
spec 17630 19346 17632
+ 19346 51
+ 1 19375
+ 19361 51
+ 5 19377
= 19378 8
= 19377 1
+ 51 19345
+ 1 19381
spec 17630 19345 17632
+ 19345 51
+ 1 19384
+ 19360 51
+ 5 19386
= 19387 8
= 19386 1
+ 51 19344
+ 1 19390
spec 17630 19344 17632
+ 19344 51
+ 1 19393
+ 19359 51
+ 5 19395
= 19396 8
= 19395 1
+ 51 19343
+ 10691 19399
+ 427 319
= 19401 12098
spec 12089 51 12090
spec 19402 19343 19403
+ 19343 51
+ 10691 19405
+ 19358 51
+ 427 19407
= 19408 1074
= 19407 1
+ 51 19342
+ 10691 19411
spec 19402 19342 19403
+ 19342 51
+ 10691 19414
+ 19357 51
+ 427 19416
= 19417 1074
= 19416 1
+ 51 19335
+ 10691 19420
spec 19402 19335 19403
+ 19335 51
+ 10691 19423
+ 428 51
+ 427 19425
= 19426 1074
+ 428 1
+ 1 428
= 19428 19429
spec 15 19335 2077
spec 19430 51 19431
refl 19424
law 19433
subst 19427 19423 19420 19432 19434
+ 19357 1
+ 427 19428
= 19436 19437
+ 1163 5
+ 19439 1
= 19440 12086
all 19441
spec 23 10691 2077
spec 19442 19335 19443
spec 19438 51 19444
subst 19419 19424 19421 19435 19445
subst 19419 19421 19411 19422 19446
refl 19415
law 19448
subst 19418 19414 19411 19447 19449
+ 19358 1
+ 427 19436
= 19451 19452
spec 19442 19342 19443
spec 19453 51 19454
subst 19410 19415 19412 19450 19455
subst 19410 19412 19399 19413 19456
refl 19406
law 19458
subst 19409 19405 19399 19457 19459
+ 19359 1
+ 427 19451
= 19461 19462
spec 19442 19343 19443
spec 19463 51 19464
subst 19398 19406 19400 19460 19465
subst 19398 19400 19390 19404 19466
refl 19394
law 19468
subst 19397 19393 19390 19467 19469
+ 19360 1
+ 5 19461
= 19471 19472
spec 22 19344 16206
spec 19473 51 19474
subst 19389 19394 19391 19470 19475
subst 19389 19391 19381 19392 19476
refl 19385
law 19478
subst 19388 19384 19381 19477 19479
+ 19361 1
+ 5 19471
= 19481 19482
spec 22 19345 16206
spec 19483 51 19484
subst 19380 19385 19382 19480 19485
subst 19380 19382 19372 19383 19486
refl 19376
law 19488
subst 19379 19375 19372 19487 19489
+ 19362 1
+ 5 19481
= 19491 19492
spec 22 19346 16206
spec 19493 51 19494
subst 19371 19376 19373 19490 19495
subst 19371 19373 19348 19374 19496
refl 19367
law 19498
subst 19370 19366 19348 19497 19499
+ 19363 1
+ 51 19491
= 19501 19502
spec 10449 19347 10450
spec 19503 51 19504
subst 19365 19367 19349 19500 19505
s 19348
= 1 19364
+ 19348 0
s 19509
+ 19363 0
s 19511
= 19512 208
add0 19348
law 19514
refl 19510
law 19516
subst 19513 19509 19348 19515 19517
addS 19348 0
law 19519
subst 19365 19510 19507 19518 19520
refl 19356
law 19522
subst 19508 19356 19507 19521 19523
= 19353 208
= 19352 1
* 319 11983
+ 5 427
+ 5 19528
+ 51 19529
* 10445 19530
= 19531 1
+ 1 19343
+ 11983 19533
+ 5 19358
+ 19530 19535
= 19536 1
+ 11982 19533
+ 51 19538
+ 19529 19535
+ 51 19540
= 19541 319
= 19540 1
+ 11981 19533
+ 1 19544
+ 19528 19535
+ 5 19546
= 19547 8
= 19546 1
+ 10691 19533
+ 1 19550
+ 427 19535
+ 5 19552
= 19553 8
spec 12085 19343 12091
refl 19551
law 19556
subst 19554 19550 19345 19555 19557
+ 19528 1
= 19559 12084
spec 22 10691 16206
spec 19560 19533 19561
subst 19549 19551 19346 19558 19562
refl 19545
law 19564
subst 19548 19544 19346 19563 19565
+ 19529 1
+ 5 19559
= 19567 19568
spec 22 11981 16206
spec 19569 19533 19570
subst 19543 19545 19347 19566 19571
refl 19539
law 19573
subst 19542 19538 19347 19572 19574
+ 19530 1
+ 51 19567
= 19576 19577
spec 10449 11982 10450
spec 19578 19533 19579
subst 19537 19539 19348 19575 19580
* 51 11983
* 1 11983
+ 19582 19583
* 51 19530
* 5 19530
+ 19585 19586
= 19587 1
+ 11983 19583
+ 19530 19586
= 19590 19576
= 19586 1
* 1 11982
+ 52 19593
* 5 19529
+ 12002 19595
= 19596 1
+ 1 19593
+ 5 19595
= 19599 8
= 19595 1
* 1 11981
+ 10691 19602
* 5 19528
+ 427 19604
= 19605 1074
* 5 8
+ 427 59
= 19607 19608
spec 73 1 12013
spec 19609 10691 19610
refl 19603
law 19612
subst 19606 19602 19342 19611 19613
spec 19609 11981 19610
subst 19601 19603 19343 19614 19615
refl 19598
law 19617
subst 19600 19593 19343 19616 19618
+ 1 19595
= 19596 19620
refl 19594
law 19622
subst 19621 52 1 12006 19623
subst 19597 19598 19533 19619 19624
spec 12012 11982 12014
subst 19592 19594 19533 19625 19626
refl 19589
law 19628
subst 19591 19583 19533 19627 19629
+ 1 19586
= 19587 19631
= 19585 1
* 51 11982
+ 1054 19634
* 51 19529
+ 1054 19636
= 19637 1
+ 51 19634
+ 51 19636
= 19640 319
= 19636 1
* 51 11981
+ 55 19643
* 51 19528
+ 248 19645
= 19646 1
+ 1 19643
+ 5 19645
= 19649 8
= 19645 1
* 51 10691
+ 55 19652
* 51 427
+ 248 19654
= 19655 1
+ 1 19652
+ 5 19654
= 19658 8
spec 56 10691 2077
refl 19657
law 19661
subst 19659 19652 10691 19660 19662
+ 1 19654
= 19655 19664
refl 19653
law 19666
subst 19665 55 1 11377 19667
subst 19656 19657 11981 19663 19668
spec 10479 1 10480
spec 10478 10691 19670
subst 19651 19653 11981 19669 19671
refl 19648
law 19673
subst 19650 19643 11981 19672 19674
+ 1 19645
= 19646 19676
refl 19644
law 19678
subst 19677 55 1 11377 19679
subst 19647 19648 11982 19675 19680
spec 10478 11981 19670
subst 19642 19644 11982 19681 19682
refl 19639
law 19684
subst 19641 19634 11982 19683 19685
+ 1 19636
= 19637 19687
refl 19635
law 19689
subst 19688 1054 51 10463 19690
subst 19638 19639 11983 19686 19691
spec 10475 11982 10481
subst 19633 19635 11983 19692 19693
refl 19584
law 19695
subst 19632 19582 11983 19694 19696
subst 19588 19589 19534 19630 19697
spec 10498 11983 12043
subst 19532 19584 19534 19698 19699
subst 19532 19534 19348 19581 19700
* 319 11165
* 10445 1068
= 19703 10496
refl 19702
law 19705
subst 19704 11165 11983 12059 19706
* 1 1068
= 19352 19708
refl 19350
law 19710
subst 19709 208 319 11384 19711
subst 19526 19702 19527 19707 19712
subst 19526 19527 19348 19701 19713
refl 19351
law 19715
subst 19525 19350 19348 19714 19716
subst 19355 19507 19356 19524 19717
subst 19355 19356 19349 19506 19718
subst 19354 19351 19349 19719 19716
+ 51 11981
* 10443 19721
+ 51 10445
+ 51 19528
* 19723 19724
= 19725 1
+ 1 19533
+ 51 19727
+ 19721 19728
+ 5 19535
+ 51 19730
+ 19724 19731
= 19732 1
+ 11981 19728
+ 51 19734
+ 19528 19731
+ 51 19736
= 19737 319
= 19736 1
+ 10691 19728
+ 1 19740
+ 427 19731
+ 5 19742
= 19743 8
= 19742 1
+ 10691 19727
+ 51 19746
+ 427 19730
+ 51 19748
= 19749 319
= 19748 1
spec 12085 19533 12091
subst 19751 19551 19346 19558 19752
refl 19747
law 19754
subst 19750 19746 19346 19753 19755
spec 19402 19727 19403
subst 19745 19747 19372 19756 19757
refl 19741
law 19759
subst 19744 19740 19372 19758 19760
spec 19560 19728 19561
subst 19739 19741 19373 19761 19762
subst 19739 19373 19348 19374 19763
refl 19735
law 19765
subst 19738 19734 19348 19764 19766
+ 19724 1
+ 51 19559
= 19768 19769
spec 10449 11981 10450
spec 19770 19728 19771
subst 19733 19735 19349 19767 19772
* 51 19721
* 319 19721
+ 19774 19775
* 51 19724
* 10445 19724
+ 19777 19778
= 19779 1
+ 19721 19775
+ 19724 19778
= 19782 19768
= 19778 1
+ 1 19342
+ 19721 19785
+ 5 19357
+ 19724 19787
= 19788 1
+ 11981 19785
+ 51 19790
+ 19528 19787
+ 51 19792
= 19793 319
= 19792 1
+ 10691 19785
+ 1 19796
+ 427 19787
+ 5 19798
= 19799 8
spec 12085 19342 12091
refl 19797
law 19802
subst 19800 19796 19533 19801 19803
spec 19560 19785 19561
subst 19795 19797 19727 19804 19805
refl 19791
law 19807
subst 19794 19790 19727 19806 19808
spec 19770 19785 19771
subst 19789 19791 19728 19809 19810
* 1 19721
+ 19774 19812
* 5 19724
+ 19777 19814
= 19815 1
+ 19721 19812
+ 19724 19814
= 19818 19768
= 19814 1
+ 52 19602
+ 12002 19604
= 19822 1
+ 1 19602
+ 5 19604
= 19825 8
refl 19824
law 19827
subst 19826 19602 19342 19611 19828
+ 1 19604
= 19822 19830
refl 19821
law 19832
subst 19831 52 1 12006 19833
subst 19823 19824 19785 19829 19834
spec 12012 11981 12014
subst 19820 19821 19785 19835 19836
refl 19817
law 19838
subst 19819 19812 19785 19837 19839
+ 1 19814
= 19815 19841
= 19777 1
+ 1054 19643
+ 1054 19645
= 19845 1
+ 51 19643
+ 51 19645
= 19848 319
refl 19847
law 19850
subst 19849 19643 11981 19672 19851
= 19845 19676
refl 19844
law 19854
subst 19853 1054 51 10463 19855
subst 19846 19847 19721 19852 19856
spec 10475 11981 10481
subst 19843 19844 19721 19857 19858
refl 19813
law 19860
subst 19842 19774 19721 19859 19861
subst 19816 19817 19786 19840 19862
spec 10498 19721 12043
subst 19784 19813 19786 19863 19864
subst 19784 19786 19728 19811 19865
refl 19781
law 19867
subst 19783 19775 19728 19866 19868
+ 1 19778
= 19779 19870
refl 19776
law 19872
subst 19871 19774 19721 19859 19873
subst 19780 19781 19729 19869 19874
* 19723 1
+ 55 10496
= 19876 19877
spec 10499 319 10500
spec 19878 19721 19879
subst 19726 19776 19729 19875 19880
subst 19726 19729 19349 19773 19881
* 208 1
s 19883
* 10443 19884
* 19723 19339
= 19886 19876
= 19339 1
+ 11981 51
+ 19528 51
= 19890 1
+ 1 12061
spec 17630 10691 17632
+ 1 12106
+ 5 12108
= 19895 8
refl 19894
law 19897
subst 19896 12106 12061 12107 19898
spec 19560 51 19561
subst 19891 19894 19892 19899 19900
subst 19891 19892 19721 19893 19901
s 11981
= 1 19890
+ 11981 0
s 19905
+ 19528 0
s 19907
= 19908 208
add0 11981
law 19910
refl 19906
law 19912
subst 19909 19905 11981 19911 19913
addS 11981 0
law 19915
subst 19891 19906 19903 19914 19916
refl 19889
law 19918
subst 19904 19889 19903 19917 19919
= 19339 208
= 19338 1
* 319 1
* 10445 5
= 19924 1
+ 55 10691
+ 248 427
= 19927 12004
refl 19926
law 19929
subst 19928 55 1 11377 19930
spec 10498 1 12043
subst 19925 19926 11981 19931 19932
= 19338 64
refl 19883
law 19935
subst 19934 208 319 11384 19936
subst 19922 19923 11981 19933 19937
refl 19884
law 19939
subst 19921 19883 11981 19938 19940
subst 19888 19903 19889 19920 19941
subst 19888 19889 19721 19902 19942
refl 19885
law 19944
subst 19887 19884 19721 19943 19945
* 1 19339
= 19340 19947
s 208
= 11876 1
+ 319 51
+ 10445 51
= 19952 1
+ 51 10533
+ 51 11359
= 19955 319
refl 19954
law 19957
subst 19956 10533 319 11358 19958
spec 10448 51 11989
subst 19953 19954 10443 19959 19960
s 319
= 1 19952
+ 319 0
s 19964
+ 10445 0
s 19966
= 19967 208
add0 319
law 19969
refl 19965
law 19971
subst 19968 19964 319 19970 19972
addS 319 0
law 19974
subst 19953 19965 19962 19973 19975
refl 19951
law 19977
subst 19963 19951 19962 19976 19978
= 11876 208
refl 19949
law 19981
subst 19980 208 319 11384 19982
subst 19950 19962 19951 19979 19983
subst 19950 19951 10443 19961 19984
* 19949 19884
refl 19986
law 19987
subst 19948 19949 10443 19985 19988
subst 19341 19885 19722 19946 19989
subst 19341 19722 19349 19882 19990
subst 19341 19349 19351 19720 19991
subst 19337 208 5 10014 19992
mp 19331 19332 19993
intro 19994
mp 19328 2077 19995
intro 19996
gen 19997
mp 211 10007 19998
intro 19999
dne 20000
intro 20001
gen 20002
mp 435 19322 20003
intro 20004
spec 213 1 2077
mp 207 20006 8176
intro 20007
gen 20008
mp 426 20005 20009
intro 20010
imp 413 89
all 20012
= 14902 17
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
imp 703 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
* 208 5
spec 403 20024 2077
spec 20023 17 20025
imp 711 89
all 20027
imp 20028 89
spec 20027 1 2077
imp 14909 711
* 468 1
+ 20032 5
= 20033 599
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 12730 20038
imp 20039 89
imp 20040 12739
all 20041
= 406 606
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
imp 272 20047
imp 20048 89
= 606 274
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 272 20054
imp 20055 89
imp 20049 20056
all 20057
all 20058
spec 417 127 2077
spec 20059 17 20060
spec 20042 5 20061
spec 20031 1 20062
mp 413 20063 2077
mp 281 20030 20064
intro 20065
mp 20029 2077 20066
intro 20067
gen 20068
mp 20013 20026 20069
intro 20070
dne 20071
gen 20072
gen 20073
gen 20074
mp 424 20011 20075
intro 20076
mp 412 2077 15048
intro 20078
dne 20079
mp 272 2077 20080
mp 410 2077 2077
intro 20082
intro 20083
mp 412 2077 20084
intro 20085
dne 20086
spec 551 1 2077
= 1 15061
subst 20089 406 142 2077 15069
subst 4102 406 274 15070 20090
mp 275 20088 20091
intro 20092
mp 553 2077 20093
intro 20094
gen 20095
mp 409 20087 20096
intro 20097
dne 20098
mp 278 20081 20099
intro 20100
intro 20101
gen 20102
gen 20103
gen 20104
gen 20105
mp 418 20077 20106
intro 20107
= 392 183
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
imp 390 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 402 20118
all 20119
= 10019 0
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
imp 10018 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
ind 402
+ 58 0
= 20132 0
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
imp 323 20137
imp 20138 89
spec 20128 0 2077
mp 323 2077 18609
* 208 0
+ 20142 0
= 20143 0
spec 20134 0 2077
* 6 0
+ 20146 0
= 20147 1
mul0 208
law 20149
add0 20142
law 20151
subst 20148 20142 0 20150 20152
mp 20144 20145 20153
intro 20154
mp 20136 20141 20155
intro 20156
mp 20139 20140 20157
intro 20158
mp 20130 20131 20159
+ 658 5
= 20161 386
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
imp 6960 20166
imp 20167 89
imp 20168 89
all 20169
imp 20170 89
mp 396 2077 2077
intro 20172
intro 20173
mp 398 2077 20174
intro 20175
dne 20176
+ 15100 5
= 20178 648
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
imp 10045 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
= 6 386
imp 20189 89
= 11810 648
imp 20191 89
all 20192
imp 20193 89
+ 658 183
= 20195 386
imp 20196 89
all 20197
imp 20198 89
imp 20199 89
imp 20194 20200
imp 20201 89
spec 20186 6 2077
imp 18635 89
imp 20204 11906
imp 5792 20205
spec 225 6 2077
spec 20206 386 20207
mp 14269 20208 2077
mp 20190 20209 2077
mp 20194 2077 20210
+ 391 6
= 20212 183
spec 20197 1 2077
+ 655 183
= 20215 1
s 392
s 15091
= 20218 208
refl 20217
law 20220
subst 20219 392 17 2077 20221
addS 391 5
law 20223
subst 20216 20217 183 20222 20224
mp 20213 20214 20225
intro 20226
mp 20199 20211 20227
intro 20228
mp 20202 20203 20229
intro 20230
mp 20188 2077 20231
intro 20232
+ 658 0
= 20234 386
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 7841 20239
imp 20240 89
spec 20186 0 2077
spec 323 127 2077
mp 7841 2077 20243
* 386 208
+ 20245 0
= 20246 183
spec 20236 208 2077
+ 15507 0
= 20249 1
+ 391 386
= 15354 1
+ 64 1
+ 64 183
= 20253 20254
= 1 648
= 1 183
refl 6
law 20258
subst 20257 6 386 2077 20259
refl 386
law 20261
subst 20256 386 6 20260 20262
+ 58 6
refl 20264
law 20265
subst 20255 6 386 20263 20266
subst 20252 20212 183 20225 20267
mulS 386 1
law 20269
add0 20245
law 20271
subst 20250 20245 20251 20270 20272
subst 20250 20251 183 20268 20273
mp 20247 20248 20274
intro 20275
mp 20238 20244 20276
intro 20277
mp 20241 20242 20278
intro 20279
mp 20188 2077 20280
intro 20281
mp 20190 20233 20282
intro 20283
dne 20284
mp 20188 2077 20285
intro 20286
gen 20287
mp 395 20177 20288
intro 20289
dne 20290
intro 20291
mp 398 2077 15246
intro 20293
dne 20294
mp 390 20292 20295
mp 20171 2077 20296
intro 20297
gen 20298
mp 401 2077 20299
intro 20300
dne 20301
intro 20302
gen 20303
mp 20120 20160 20304
gen 20305
mp 404 20108 20306
intro 20307
imp 11911 371
imp 332 20309
all 20310
imp 20311 375
imp 20312 89
imp 20313 89
imp 332 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 383 20319
all 20320
imp 1248 371
imp 332 20322
all 20323
imp 20324 215
imp 20325 89
imp 20326 89
imp 332 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
ind 383
= 59 183
imp 20334 89
all 20335
imp 20336 89
imp 1248 20337
imp 332 20338
all 20339
imp 117 89
imp 20340 20341
imp 20342 89
imp 20343 89
imp 323 20344
imp 20345 89
spec 20330 208 2077
= 319 0
imp 20348 89
all 20349
imp 20350 89
spec 196 0 2077
spec 4234 1 4235
spec 4233 0 20353
mp 332 20354 2077
mp 1248 20355 2077
mp 20351 20352 20356
intro 20357
dne 20358
intro 20359
intro 20360
gen 20361
mp 20340 2077 20362
mp 117 20363 14884
intro 20364
mp 20343 20141 20365
intro 20366
mp 20346 20347 20367
intro 20368
mp 20332 20333 20369
imp 3876 371
imp 332 20371
all 20372
imp 20373 10985
imp 20374 89
imp 20375 89
imp 332 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
* 5 183
= 319 20382
imp 20383 89
all 20384
imp 20385 89
* 17 386
= 59 20387
imp 20388 89
all 20389
imp 20390 89
imp 11911 20391
imp 332 20392
all 20393
= 128 20382
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 20394 20399
imp 20400 89
imp 20401 89
imp 20386 20402
imp 20403 89
spec 20379 12053 2077
spec 339 1 2077
spec 338 6 20406
mp 332 20407 2077
spec 323 5 2077
mp 8196 20408 20409
mp 20386 2077 20410
imp 20257 89
spec 6217 183 6219
imp 451 503
imp 332 20414
spec 20415 1 2077
mp 332 20416 2077
spec 354 17 6961
spec 224 183 12255
mp 11911 20419 2077
mp 20412 20420 2077
mp 390 20418 20421
mp 367 20417 20422
mp 371 20413 20423
mp 20391 2077 20424
intro 20425
= 64 20382
spec 20389 5 2077
= 4558 20387
subst 1000 1 183 2077 3245
* 1 386
= 391 20431
spec 66 183 2077
spec 20432 5 20433
subst 20429 183 1 20430 20434
mp 20427 20428 20435
intro 20436
mp 20391 2077 20437
intro 20438
mp 20412 20426 20439
intro 20440
dne 20441
intro 20442
intro 20443
gen 20444
mp 20394 2077 20445
= 8 20382
imp 20447 89
all 20448
imp 20449 89
spec 12574 1 12575
spec 15741 12053 20451
mp 136 20452 2077
spec 362 1 2077
spec 361 6 20454
mp 8196 20455 20409
mp 20450 20453 20456
mp 20398 20446 20457
intro 20458
mp 20401 20411 20459
intro 20460
mp 20404 20405 20461
intro 20462
intro 20463
mp 136 2077 2077
intro 20465
intro 20466
mp 376 2077 20467
intro 20468
dne 20469
mp 136 20464 20470
intro 20471
mp 374 2077 2077
intro 20473
intro 20474
mp 376 2077 20475
intro 20476
dne 20477
mp 374 20472 20478
intro 20479
mp 377 2077 2077
intro 20481
intro 20482
mp 379 2077 20483
intro 20484
dne 20485
mp 377 20480 20486
intro 20487
mp 379 2077 14235
intro 20489
dne 20490
mp 332 20488 20491
intro 20492
mp 380 20493 2077
mp 20381 2077 20494
intro 20495
gen 20496
mp 382 2077 20497
intro 20498
dne 20499
intro 20500
gen 20501
mp 20321 20370 20502
gen 20503
mp 385 20308 20504
intro 20505
+ 6232 1
= 20507 69
imp 20508 89
all 20509
imp 20510 89
= 25 6232
imp 20512 89
all 20513
imp 20514 89
= 128 17035
imp 20516 89
all 20517
imp 20518 89
+ 17035 1
= 20520 5
imp 20521 89
all 20522
imp 20523 89
imp 20524 136
imp 20519 20525
spec 15742 12002 15743
spec 20526 59 20527
= 5 12002
spec 15598 12002 15599
= 1 6232
refl 12002
law 20532
subst 20531 12002 5 3247 20533
mp 20529 20530 20534
mp 20515 20528 20535
= 20520 163
imp 20537 89
all 20538
imp 20539 89
imp 332 20540
imp 6850 20541
= 162 1394
imp 20543 89
all 20544
imp 20545 89
imp 123 20546
imp 11051 20547
all 20548
spec 10979 5 10980
spec 20549 51 20550
spec 20542 1 20551
mp 6846 20552 6872
mp 332 20553 2077
mp 20511 20536 20554
intro 20555
gen 20556
gen 20557
mp 363 20506 20558
intro 20559
+ 3572 1
= 20561 11359
imp 20562 89
all 20563
imp 20564 89
= 3627 18
imp 20566 89
all 20567
imp 20568 89
imp 20569 15739
all 20570
spec 181 5 2077
spec 20571 1 20572
spec 179 51 20573
= 184 11359
imp 20575 89
all 20576
imp 20577 89
= 20561 183
imp 20579 89
all 20580
imp 20581 89
+ 3577 1
= 20583 386
imp 20584 89
all 20585
imp 20586 89
= 20583 5
imp 20588 89
all 20589
imp 20590 89
imp 5792 20591
imp 20587 20592
+ 3614 1
= 20594 17
imp 20595 89
all 20596
imp 20597 89
= 20594 5
imp 20599 89
all 20600
imp 20601 89
imp 123 20602
imp 20598 20603
all 20604
spec 140 11359 2077
spec 20605 6 20606
spec 20593 10533 20607
= 11359 6
imp 18638 20591
spec 125 11359 2077
spec 20610 6 20611
subst 20257 6 10445 18649 20259
subst 18638 10445 6 20613 18636
mp 20609 20612 20614
mp 20582 20608 20615
= 7 11359
imp 20617 89
all 20618
imp 20619 89
spec 10810 10533 10811
mp 188 20621 2077
= 208 10533
spec 11352 10533 11353
subst 11360 10533 319 11358 11374
subst 11351 319 10533 20625 11384
mp 20623 20624 20626
mp 20620 20622 20627
mp 20578 20616 20628
mp 20565 20574 20629
intro 20630
gen 20631
gen 20632
mp 356 20560 20633
intro 20634
= 1396 436
imp 20636 89
all 20637
imp 20638 89
* 127 64
= 20640 69
spec 20637 64 2077
* 142 6197
= 20643 1
* 341 5
* 1394 17
= 20646 4558
refl 20645
law 20648
subst 20647 341 17 2077 20649
= 1 20646
spec 3488 5 3494
subst 20651 20645 20640 20652 20649
subst 20644 20645 69 20650 20653
mp 20641 20642 20654
intro 20655
mp 20639 2077 20656
intro 20657
gen 20658
mp 344 2077 20659
intro 20660
dne 20661
intro 20662
gen 20663
gen 20664
gen 20665
mp 353 20635 20666
intro 20667
+ 1054 1
= 20669 69
imp 20670 89
all 20671
imp 20672 89
= 20669 5
imp 20674 89
all 20675
imp 20676 89
imp 20677 332
imp 1058 20678
spec 4234 1054 4235
spec 20679 59 20680
= 51 1054
imp 10140 332
spec 125 51 2077
spec 20683 1054 20684
mp 20682 20685 12173
mp 1058 20681 20686
= 20669 163
imp 20688 89
all 20689
imp 20690 89
imp 332 20691
imp 580 20692
= 15797 1394
imp 20694 89
all 20695
imp 20696 89
imp 123 20697
imp 447 20698
all 20699
spec 15812 5 15813
spec 20700 51 20701
spec 20693 1 20702
mp 328 20703 2077
mp 332 20704 2077
mp 20673 20687 20705
intro 20706
intro 20707
gen 20708
gen 20709
mp 340 20668 20710
intro 20711
gen 8202
mp 324 20712 20713
intro 20714
= 51 255
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 253 20720
imp 20721 89
= 51 274
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 272 20727
imp 20728 89
s 3470
+ 20730 1
= 20731 288
imp 20732 89
all 20733
imp 20734 89
+ 293 3470
= 51 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20735 20741
imp 20742 89
imp 20729 20743
imp 266 20744
all 20745
all 20746
imp 20722 89
imp 20747 20748
imp 20749 89
imp 20750 89
imp 20722 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
spec 315 51 2077
s 1054
= 247 20758
imp 20759 89
all 20760
imp 20761 89
* 1 20758
+ 20763 51
= 51 20764
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 20762 20769
imp 20770 89
* 183 51
s 20772
= 7 20773
imp 20774 89
all 20775
imp 20776 89
* 1 20773
+ 20778 5
= 51 20779
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
imp 20777 20784
imp 20785 89
+ 11533 1
* 286 51
s 20788
= 20787 20789
imp 20790 89
all 20791
imp 20792 89
* 1 20789
+ 20794 1866
= 51 20795
imp 20796 89
all 20797
imp 20798 89
imp 20799 89
imp 20793 20800
imp 20801 89
imp 20786 20802
imp 266 20803
all 20804
all 20805
imp 20771 89
imp 20806 20807
imp 20808 89
imp 20809 89
imp 20771 20810
imp 20811 89
spec 20754 51 2077
= 10394 20758
spec 20760 0 2077
= 1 20758
= 20758 1
= 20758 208
refl 20758
law 20819
subst 20818 1054 51 10463 20820
subst 20817 246 10398 10414 20821
subst 20816 20758 10398 20822 20820
subst 10397 10398 20758 20823 10426
mp 20814 20815 20824
intro 20825
mp 20762 2077 20826
* 0 20758
+ 20828 51
= 51 20829
spec 20766 0 2077
= 1 20829
= 20829 1
+ 0 51
spec 3 51 2077
= 20829 10533
= 20828 1
* 0 10398
spec 49 10398 2077
= 20828 48
refl 20828
law 20841
subst 20840 20758 10398 20822 20842
subst 20837 20838 0 20839 20843
refl 20829
law 20845
subst 20836 20828 0 20844 20846
subst 20833 20834 51 20835 20847
subst 20832 20829 51 20848 20846
mp 20830 20831 20849
intro 20850
mp 20768 20827 20851
intro 20852
mp 20771 2077 20853
mp 20806 2077 14320
mp 20771 20855 20853
intro 20856
mp 20809 20854 20857
intro 20858
mp 20812 20813 20859
intro 20860
mp 20756 20757 20861
intro 20862
gen 20863
mp 318 20715 20864
intro 20865
= 236 235
= 235 4268
imp 20868 7026
imp 10954 20869
= 4268 236
imp 20871 1505
imp 15739 20872
all 20873
spec 241 5 2077
spec 20874 17 20875
spec 20870 1 20876
mp 462 20877 10989
* 127 6
= 1 20879
refl 235
law 20881
subst 20880 235 236 2077 20882
mp 20867 20878 20883
subst 1203 5 17 20884 3461
mp 37 2077 20885
intro 20886
= 4268 235
imp 20888 5481
imp 147 20889
* 142 208
= 20891 236
imp 20892 7652
imp 9547 20893
all 20894
spec 241 17 2077
spec 20895 5 20896
spec 20890 1 20897
mp 132 20898 2077
mp 237 20899 2077
mp 37 2077 20900
intro 20901
mp 10984 20887 20902
intro 20903
dne 20904
intro 20905
gen 20906
gen 20907
gen 20908
mp 245 20866 20909
intro 20910
= 12053 0
= 142 143
= 1 11694
refl 3280
law 20915
subst 20914 3280 127 7378 20916
subst 20913 0 1 8174 20917
subst 2144 128 17 2077 20918
intro 20919
= 20253 0
= 16873 0
imp 20922 206
spec 233 64 2077
spec 20923 1 20924
+ 6197 5
= 20926 1
= 1 20382
mulS 1 5
law 20929
refl 12053
law 20931
subst 20928 12053 20253 20930 20932
subst 20927 12053 0 2077 20933
mp 20921 20925 20934
mp 206 20920 20935
intro 20936
+ 20879 12053
+ 20879 0
= 20938 20939
+ 1 20382
= 20941 10421
= 20382 0
imp 20942 20943
+ 1 20387
= 20945 13
= 20387 5
imp 20946 20947
all 20948
spec 46 12053 2077
spec 20949 0 20950
spec 20944 20879 20951
* 142 183
+ 20953 20382
= 20954 1
* 128 6
* 3626 183
= 20957 1
* 17 6
* 127 183
= 20960 1
+ 20953 0
= 1 20962
add0 20879
law 20964
refl 20939
law 20966
subst 20963 20939 20879 20965 20967
= 1 20953
refl 20879
law 20970
subst 20969 20879 20959 2077 20971
subst 20961 20879 20939 20968 20972
* 1 183
= 20957 20974
refl 20956
law 20976
subst 20975 128 17 2077 20977
subst 20958 20959 20939 20973 20978
+ 1866 127
+ 64 20980
+ 1 20981
= 1 20957
* 3573 10445
+ 5 142
* 20985 3543
= 20986 1
+ 1 64
+ 20988 20980
+ 18876 1
+ 5 16873
= 20990 20991
spec 22 64 16206
spec 20992 20980 20993
* 1 10445
* 127 10445
+ 20995 20996
* 5 3543
* 142 3543
+ 20998 20999
= 21000 1
+ 20988 20996
+ 18876 20999
= 21003 20990
= 20999 1
+ 127 1866
spec 8671 1866 8672
+ 17035 163
+ 6264 161
= 21009 1
+ 127 163
+ 142 161
= 21012 143
refl 21011
law 21014
subst 21013 163 1866 4589 21015
= 21009 11676
spec 53 127 2077
refl 21008
law 21019
subst 21017 17035 127 21018 21020
subst 21010 21011 21006 21016 21021
* 142 319
+ 6264 1396
= 21023 21024
spec 18943 51 18944
spec 21025 5 21026
subst 21005 21008 21006 21022 21027
subst 21005 21006 20980 21007 21028
refl 21002
law 21030
subst 21004 20996 20980 21029 21031
+ 1 20999
= 21000 21033
= 20998 1
+ 52 64
+ 12002 6197
+ 1 6197
= 21037 21038
refl 21036
law 21040
subst 21039 52 1 12006 21041
spec 12012 5 12014
subst 21035 21036 20988 21042 21043
refl 20997
law 21045
subst 21034 20995 20988 21044 21046
subst 21001 21002 20989 21032 21047
* 20985 1
+ 59 1396
= 21049 21050
spec 79 127 16327
spec 21051 10445 21052
subst 20987 20997 20989 21048 21053
subst 20987 20989 20982 20994 21054
* 3573 6
* 20985 183
= 21057 21049
refl 21056
law 21059
subst 21058 6 10445 18649 21060
spec 8671 1 8672
subst 20975 128 3573 21062 20977
subst 20958 21056 20984 21061 21063
subst 20958 20984 20982 21055 21064
subst 20983 20956 20982 21065 20977
+ 20980 20988
+ 1626 142
+ 21068 18876
= 21069 1
+ 64 127
+ 1 21071
+ 1866 21072
+ 6197 142
+ 5 21074
+ 1626 21075
= 21076 1
+ 1866 21071
+ 1 21078
+ 1626 21074
+ 5 21080
= 21081 8
+ 1626 16873
+ 6197 11522
= 21083 21084
spec 19049 64 19050
spec 21085 127 21086
refl 21079
law 21088
subst 21082 21078 20981 21087 21089
spec 19049 1 19050
spec 18104 21071 21091
subst 21077 21079 20982 21090 21092
+ 127 20988
+ 1866 21094
+ 142 18876
+ 1626 21096
= 21097 11522
= 21096 1
+ 127 64
+ 1 21100
+ 142 6197
+ 5 21102
= 21103 8
spec 8671 64 8672
refl 21101
law 21106
subst 21104 21100 21071 21105 21107
spec 3609 64 16648
subst 21099 21101 21072 21108 21109
refl 21095
law 21111
subst 21098 21094 21072 21110 21112
+ 21068 1
+ 1626 143
= 21114 21115
+ 884 5
+ 21117 1
= 21118 19045
all 21119
spec 23 1866 2077
spec 21120 127 21121
spec 21116 20988 21122
subst 21070 21095 21073 21113 21123
subst 21070 21073 20982 21093 21124
+ 20980 12053
+ 21068 20382
= 21127 21114
= 20382 1
= 20382 59
subst 21130 6 10445 18649 20932
subst 21129 20995 20988 21044 21131
refl 21126
law 21133
subst 21128 12053 20988 21132 21134
= 20954 20941
= 20953 1
= 20953 1396
subst 21138 6 10445 18649 20971
subst 21137 20996 20980 21029 21139
refl 20938
law 21141
subst 21136 20879 20980 21140 21142
subst 20955 21126 21067 21135 21143
subst 20955 21067 20982 21125 21144
subst 20955 20982 20956 21066 21145
subst 20955 20956 20939 20979 21146
mp 20940 20952 21147
mp 20912 20937 21148
mp 5481 2077 21149
intro 21150
gen 21151
mp 131 2077 21152
intro 21153
dne 21154
intro 21155
intro 21156
gen 21157
gen 21158
gen 21159
mp 242 20911 21160
intro 21161
+ 5 208
= 21163 0
= 208 0
imp 21164 21165
imp 232 21166
all 21167
= 10421 0
imp 21169 8154
ind 232
mp 21170 21171 8170
= 9 0
nz 8
law 21174
s 18
= 21176 1
+ 17 6
= 1 21178
addS 5 1
law 21180
refl 21163
law 21182
subst 21179 21163 9 21181 21183
subst 21177 21163 0 2077 21184
mp 21173 21175 21185
intro 21186
dne 21187
intro 21188
intro 21189
gen 21190
mp 21168 21172 21191
gen 21192
mp 234 21162 21193
intro 21194
spec 5805 1 5806
spec 6974 5 21196
spec 13227 1 13228
mp 123 21198 2077
mp 202 21199 2077
mp 201 21197 21200
mp 219 21201 2077
mp 11265 11266 21202
intro 21203
dne 21204
intro 21205
intro 21206
gen 21207
gen 21208
mp 230 21195 21209
intro 21210
mp 207 20006 2077
spec 1134 1 2077
+ 648 5
= 21214 1
= 1 148
refl 150
law 21217
subst 21216 150 17 2077 21218
subst 1276 17 150 21219 5491
= 21214 143
+ 51 3573
+ 127 208
+ 142 6
= 1 21224
= 21224 1
+ 142 10445
= 21227 1
+ 51 3626
= 21229 319
refl 3605
law 21231
subst 21230 128 3573 21062 21232
+ 142 319
+ 51 143
= 21234 21235
spec 16640 51 16641
spec 21236 1 21237
subst 21228 3605 21222 21233 21238
= 21224 143
refl 21223
law 21241
subst 21240 208 319 11384 21242
subst 21226 3604 21222 21239 21243
subst 21225 21223 21222 21244 21242
+ 3545 1
+ 3602 5
= 21247 1
+ 3602 1
= 21249 21235
spec 10449 127 10450
spec 21250 1 21251
subst 21248 3605 21222 21233 21252
= 21214 13
refl 752
law 21255
subst 21254 386 3545 11706 21256
subst 21215 21246 21222 21253 21257
subst 21215 21222 21223 21245 21258
subst 21221 208 5 10014 21259
subst 21215 150 17 21220 21260
mp 6969 21213 21261
intro 21262
mp 1136 2077 21263
intro 21264
gen 21265
mp 211 21212 21266
intro 21267
dne 21268
mp 6972 2077 21269
intro 21270
= 127 128
subst 21272 0 1 8174 3286
subst 1916 25 5 2077 21273
mp 37 2077 21274
intro 21275
dne 21276
mp 6972 2077 21277
intro 21278
mp 207 21271 21279
intro 21280
dne 21281
mp 6972 2077 21282
intro 21283
gen 21284
mp 122 2077 21285
intro 21286
dne 21287
intro 21288
intro 21289
gen 21290
gen 21291
mp 226 21211 21292
intro 21293
= 8 183
imp 21295 89
all 21296
imp 21297 89
imp 1062 21298
all 21299
imp 221 21300
all 21301
imp 112 89
imp 21303 1248
all 21304
ind 221
mp 112 2077 8107
intro 21307
dne 21308
intro 21309
gen 21310
mp 21305 21306 21311
spec 189 17 4681
spec 10986 1 2077
imp 722 7865
spec 190 17 2077
spec 21315 1 21316
mp 136 21317 2077
subst 5802 208 5 10014 21318
mp 6972 2077 21319
intro 21320
mp 375 21314 21321
mp 367 21313 21322
subst 3876 208 5 10014 21323
mp 6881 2077 21324
intro 21325
gen 21326
mp 211 21212 21327
intro 21328
dne 21329
mp 21298 2077 21330
intro 21331
spec 112 6 2077
subst 11911 0 1 8174 21333
mp 21298 2077 21334
intro 21335
mp 207 21332 21336
intro 21337
dne 21338
intro 21339
gen 21340
intro 21341
gen 21342
mp 21302 21312 21343
mp 222 21294 21344
intro 21345
imp 21165 89
= 6 208
imp 21348 89
all 21349
imp 21350 89
imp 21347 21351
imp 213 21352
all 21353
imp 8154 89
= 0 208
imp 21356 89
all 21357
imp 21358 89
imp 21355 21359
ind 213
mp 8154 2077 6998
intro 21362
dne 21363
intro 21364
mp 21360 21361 21365
= 208 208
spec 21349 1 2077
refl 208
law 21369
mp 21367 21368 21370
intro 21371
intro 21372
intro 21373
gen 21374
mp 21354 21366 21375
mp 214 21346 21376
intro 21377
mp 201 21197 2077
spec 125 1 2077
spec 124 5 21380
subst 1203 5 1 2077 3461
mp 1000 21381 21382
mp 219 21379 21383
mp 11265 11266 21384
intro 21385
intro 21386
gen 21387
gen 21388
mp 205 21378 21389
intro 21390
nz 1
law 21392
= 21163 8589
+ 1 6
= 21395 10421
= 6 0
imp 21396 21397
+ 1 183
= 21399 13
= 183 5
imp 21400 21401
all 21402
spec 46 208 2077
spec 21403 0 21404
spec 21398 5 21405
= 21178 1
= 1 3279
refl 8589
law 21409
subst 21408 8589 5 8591 21410
subst 18620 5 8589 21411 2077
+ 17 10445
= 21413 1
+ 17 319
= 21415 18629
spec 16484 51 16485
spec 21416 1 21417
subst 21414 10447 18617 18627 21418
= 21178 25
subst 21420 208 319 11384 21183
subst 21407 17629 18617 21419 21421
subst 21407 18617 7 18654 21422
subst 21407 7 8589 21412 21423
mp 21394 21406 21424
mp 21165 21393 21425
mp 89 2077 21426
intro 21427
gen 21428
mp 194 2077 21429
intro 21430
dne 21431
intro 21432
gen 21433
mp 197 21391 21434
intro 21435
spec 7891 1 2077
+ 386 5
= 21438 208
= 1 150
refl 25
law 21441
subst 21440 25 5 2077 21442
subst 1203 5 25 21443 3461
= 21438 1
+ 51 42
s 25
s 150
= 1 21448
= 21448 1
+ 42 51
+ 9036 51
= 21452 1
+ 1 3543
spec 17630 17 17632
+ 1 3572
+ 5 3577
= 21457 8
refl 21456
law 21459
subst 21458 3572 3543 3576 21460
+ 9036 1
= 21462 16482
spec 22 17 16206
spec 21463 51 21464
subst 21453 21456 21454 21461 21465
subst 21453 21454 21446 21455 21466
s 42
= 1 21452
+ 42 0
s 21470
+ 9036 0
s 21472
= 21473 208
add0 42
law 21475
refl 21471
law 21477
subst 21474 21470 42 21476 21478
addS 42 0
law 21480
subst 21453 21471 21468 21479 21481
refl 21451
law 21483
subst 21469 21451 21468 21482 21484
= 21448 208
refl 21447
law 21487
subst 21486 25 42 9071 21488
subst 21450 21468 21451 21485 21489
subst 21450 21451 21446 21467 21490
subst 21449 21447 21446 21491 21488
+ 3545 5
= 21493 1
+ 51 150
= 21495 319
refl 18629
law 21497
subst 21496 25 42 9071 21498
= 21246 3605
spec 10449 17 10450
spec 21500 1 21501
subst 21494 18629 21446 21499 21502
= 21438 13
refl 184
law 21505
subst 21504 183 3543 3592 21506
subst 21445 18628 21446 21503 21507
subst 21445 21446 21447 21492 21508
subst 21439 25 5 21444 21509
mp 185 21437 21510
intro 21511
mp 7893 2077 21512
intro 21513
gen 21514
mp 122 2077 21515
intro 21516
dne 21517
intro 21518
gen 21519
gen 21520
mp 191 21436 21521
intro 21522
spec 145 1 2077
+ 128 5
= 21525 18
= 3627 128
= 3626 127
imp 21527 21528
= 13771 8
= 13770 5
imp 21530 21531
all 21532
spec 40 128 2077
spec 21533 17 21534
spec 21529 5 21535
+ 3626 17
= 21537 1
+ 1 9036
+ 148 5
= 1 21540
= 21540 1
+ 3538 5
= 21543 1
+ 5 3573
spec 32 127 16500
+ 17 3626
= 21547 25
refl 16482
law 21549
subst 21548 128 3573 21062 21550
+ 3538 1
+ 17 143
= 21552 21553
spec 16164 127 16165
spec 21554 1 21555
subst 21544 16482 21545 21551 21556
subst 21544 21545 21539 21546 21557
= 21540 13
refl 174
law 21560
subst 21559 150 9036 9353 21561
subst 21542 21462 21539 21558 21562
subst 21541 174 21539 21563 21561
+ 3573 5
+ 20985 17
= 21566 1
+ 1 150
+ 5 148
= 21569 8
refl 21568
law 21571
subst 21570 150 9036 9353 21572
+ 20985 1
= 21574 3608
spec 22 127 16206
spec 21575 5 21576
subst 21567 21568 21539 21573 21577
= 21537 42
refl 21525
law 21580
subst 21579 128 3573 21062 21581
subst 21538 21565 21539 21578 21582
subst 21538 21539 174 21564 21583
subst 21538 174 18 2077 21584
mp 21526 21536 21585
mp 129 21524 21586
intro 21587
mp 147 2077 21588
intro 21589
gen 21590
mp 177 2077 21591
intro 21592
dne 21593
intro 21594
gen 21595
gen 21596
gen 21597
mp 182 21523 21598
intro 21599
= 11605 161
imp 21601 89
all 21602
imp 21603 89
= 11617 1970
imp 21605 89
all 21606
imp 21607 89
+ 1866 1396
+ 1970 21609
= 21610 161
spec 21606 21609 2077
+ 1626 64
+ 3386 21613
= 21614 1788
= 1 16054
refl 562
law 21617
subst 21616 562 142 2077 21618
subst 3978 142 562 21619 8013
* 16054 5
+ 1626 21621
+ 3386 21622
* 16054 1
= 21623 21624
= 1 3626
refl 128
law 21627
subst 21626 128 17 2077 21628
subst 1276 17 128 21629 5491
= 21623 1
+ 1866 884
+ 3306 21632
+ 64 21633
* 562 128
* 16054 3626
= 1 21636
= 21636 1
+ 5 282
* 21639 3573
+ 17 599
* 21641 20985
= 21642 1
+ 64 1866
+ 3306 884
+ 21644 21645
+ 6197 1626
+ 949 5251
+ 21647 21648
= 21649 1
+ 1866 21645
+ 64 21651
+ 1626 21648
+ 6197 21653
= 21654 16873
+ 1626 16134
+ 949 11522
= 21656 21657
spec 19049 3306 19050
spec 21658 884 21659
refl 21652
law 21661
subst 21655 21651 21633 21660 21662
+ 21647 1
= 21664 21084
spec 16982 1866 16983
spec 21665 21645 21666
subst 21650 21652 21634 21663 21667
* 5 3573
* 282 3573
+ 21669 21670
* 17 20985
* 599 20985
+ 21672 21673
= 21674 1
+ 21644 21670
+ 21647 21673
= 21677 21664
= 21673 1
+ 1363 1970
+ 4289 3386
= 21681 1
+ 3306 1970
+ 949 3386
= 21684 16134
spec 16709 127 16710
refl 21683
law 21687
subst 21685 1970 884 21686 21688
+ 1 3386
= 21681 21690
refl 21680
law 21692
subst 21691 1363 3306 16711 21693
subst 21682 21683 21645 21689 21694
* 599 8
+ 4289 5080
= 21696 21697
spec 9821 1 9822
spec 21698 127 21699
subst 21679 21680 21645 21695 21700
refl 21676
law 21702
subst 21678 21670 21645 21701 21703
+ 1 21673
= 21674 21705
= 21672 1
+ 59 1866
+ 69 1626
= 21709 11523
refl 21708
law 21711
subst 21710 59 64 6114 21712
spec 16271 1 16272
spec 72 127 21714
subst 21707 21708 21644 21713 21715
refl 21671
law 21717
subst 21706 21669 21644 21716 21718
subst 21675 21676 21646 21704 21719
* 21641 1
+ 70 5080
= 21721 21722
* 150 1
+ 341 59
= 21724 21725
all 21726
spec 80 5 2077
spec 21727 282 21728
spec 21723 3573 21729
subst 21643 21671 21646 21720 21730
subst 21643 21646 21634 21668 21731
* 21639 128
* 21641 3626
= 21734 21721
refl 21733
law 21736
subst 21735 128 3573 21062 21737
* 1 3626
= 21636 21739
spec 9138 5 9139
refl 21635
law 21742
subst 21740 562 21639 21741 21743
subst 21638 21733 21640 21738 21744
subst 21638 21640 21634 21732 21745
subst 21637 21635 21634 21746 21743
+ 3306 1866
+ 64 21748
+ 884 21749
+ 949 1626
+ 6197 21751
+ 5251 21752
= 21753 1
+ 884 21748
+ 64 21755
+ 5251 21751
+ 6197 21757
= 21758 16873
= 21757 1
+ 884 1866
+ 3306 21761
+ 5251 1626
+ 949 21763
= 21764 16134
+ 5251 1
+ 1 5251
= 21766 21767
spec 15 884 2077
spec 21768 1866 21769
refl 21762
law 21771
subst 21765 21761 21632 21770 21772
+ 5251 16134
+ 949 21766
= 21774 21775
+ 6487 8
+ 6487 1
+ 5 21778
= 21777 21779
all 21780
spec 34 884 2077
spec 21781 3306 21782
spec 21776 1866 21783
subst 21760 21762 21633 21773 21784
refl 21756
law 21786
subst 21759 21755 21633 21785 21787
+ 5251 16873
+ 6197 21766
= 21789 21790
spec 21781 64 21782
spec 21791 21748 21792
subst 21754 21756 21634 21788 21793
* 562 1
+ 1866 21795
+ 884 21796
+ 5251 21622
= 21798 21766
= 21622 1
+ 64 3306
+ 1866 21801
+ 6197 949
+ 1626 21803
= 21804 1
+ 1866 3306
+ 64 21806
+ 1626 949
+ 6197 21808
= 21809 16873
spec 11524 3306 11525
refl 21807
law 21812
subst 21810 21806 21748 21811 21813
spec 21085 3306 21086
subst 21805 21807 21749 21814 21815
= 21622 11522
= 21621 1
* 21639 1
* 21641 5
= 21820 1
+ 59 1363
+ 69 4289
= 21823 1
+ 64 1363
+ 6197 4289
= 21826 16873
refl 21825
law 21828
subst 21827 1363 3306 16711 21829
= 21823 9790
refl 21822
law 21832
subst 21831 59 64 6114 21833
subst 21824 21825 21801 21830 21834
spec 21723 1 21729
subst 21821 21822 21801 21835 21836
= 21621 64
refl 21795
law 21839
subst 21838 562 21639 21741 21840
subst 21818 21819 21801 21837 21841
refl 21796
law 21843
subst 21817 21795 21801 21842 21844
subst 21800 21802 21749 21816 21845
refl 21797
law 21847
subst 21799 21796 21749 21846 21848
+ 1 21622
= 21623 21850
+ 1970 21796
refl 21852
law 21853
subst 21851 1970 884 21686 21854
subst 21631 21797 21750 21849 21855
subst 21631 21750 21634 21794 21856
subst 21631 21634 21635 21747 21857
subst 21625 128 17 21630 21858
subst 21615 562 142 21620 21859
mp 21611 21612 21860
intro 21861
mp 21608 2077 21862
intro 21863
gen 21864
mp 131 2077 21865
intro 21866
dne 21867
mp 21604 2077 21868
intro 21869
gen 21870
mp 146 2077 21871
intro 21872
dne 21873
intro 21874
intro 21875
gen 21876
gen 21877
gen 21878
gen 21879
mp 173 21600 21880
intro 21881
+ 3535 1
= 21883 148
imp 21884 89
all 21885
imp 21886 89
+ 1973 1
= 21888 3535
imp 21889 89
all 21890
imp 21891 89
+ 3535 8
= 21893 148
spec 21890 8 2077
+ 1973 18
= 21896 3573
+ 16054 1
= 21896 21898
= 21896 1
+ 5 3599
+ 1 21901
+ 562 128
+ 16054 3626
= 1 21904
= 21904 1
+ 21639 3573
+ 21641 20985
= 21908 1
+ 1 3599
+ 5 21910
spec 32 3599 16500
+ 282 3573
+ 5 21913
+ 599 20985
+ 17 21915
= 21916 25
= 21915 1
+ 1 3535
+ 5 1973
= 21920 8
spec 9138 127 9139
refl 21919
law 21923
subst 21921 3535 3599 21922 21924
+ 606 8
+ 5 5775
= 21926 21927
all 21928
spec 34 282 2077
spec 21929 1 21930
spec 3564 127 21931
subst 21918 21919 21910 21925 21932
refl 21914
law 21934
subst 21917 21913 21910 21933 21935
+ 21641 1
+ 17 3562
= 21937 21938
spec 16164 282 16165
spec 21939 3573 21940
subst 21909 21914 21911 21936 21941
subst 21909 21911 21902 21912 21942
+ 21639 128
+ 21641 3626
= 21945 21937
refl 21944
law 21947
subst 21946 128 3573 21062 21948
+ 1 3626
= 21904 21950
refl 21903
law 21952
subst 21951 562 21639 21741 21953
subst 21906 21944 21907 21949 21954
subst 21906 21907 21902 21943 21955
subst 21905 21903 21902 21956 21953
+ 3599 13
+ 142 599
+ 21959 9471
= 21960 1
+ 1 21639
+ 127 21962
+ 5 21641
+ 142 21964
= 21965 1
+ 127 21639
+ 1 21967
+ 142 21641
+ 5 21969
= 21970 8
+ 142 25
= 21972 21553
spec 16640 5 16641
spec 21973 282 21974
refl 21968
law 21976
subst 21971 21967 21901 21975 21977
spec 3609 21639 16648
subst 21966 21968 21902 21978 21979
+ 282 13
+ 127 21981
+ 599 9471
+ 142 21983
= 21984 143
= 21983 1
+ 1 562
+ 5 16054
= 21988 8
refl 21987
law 21990
subst 21989 562 21639 21741 21991
spec 3564 5 21931
subst 21986 21987 21962 21992 21993
refl 21982
law 21995
subst 21985 21981 21962 21994 21996
+ 21959 1
+ 142 3562
= 21998 21999
= 9539 16637
all 22001
spec 23 127 2077
spec 22002 282 22003
spec 22000 13 22004
subst 21961 21982 21963 21997 22005
subst 21961 21963 21902 21980 22006
+ 3599 8
+ 21959 18
= 22009 21998
refl 22008
law 22011
subst 22010 8 13 9493 22012
+ 1 18
= 21896 22014
refl 21893
law 22016
subst 22015 3535 3599 21922 22017
subst 21900 22008 21958 22013 22018
subst 21900 21958 21902 22007 22019
subst 21900 21902 21903 21957 22020
subst 21899 128 17 21630 22021
subst 21897 562 142 21620 22022
mp 21894 21895 22023
intro 22024
mp 21892 2077 22025
intro 22026
gen 22027
mp 131 2077 22028
intro 22029
dne 22030
mp 21887 2077 22031
intro 22032
gen 22033
mp 146 2077 22034
intro 22035
dne 22036
intro 22037
intro 22038
gen 22039
gen 22040
gen 22041
gen 22042
mp 160 21882 22043
intro 22044
= 3607 17
spec 2475 8 2077
+ 282 18
= 22048 1
= 22048 13
= 1 13770
subst 22051 3626 127 2077 13896
subst 2296 127 3626 22052 2332
+ 1 20985
+ 13770 5
= 1 22055
= 22055 1
+ 14071 5
= 22058 1
+ 5 8001
spec 32 142 16500
+ 17 562
= 22062 25
spec 3552 1 3553
refl 3608
law 22065
subst 22063 143 8001 22064 22066
+ 14071 1
+ 17 2473
= 22068 22069
spec 16164 142 16165
spec 22070 1 22071
subst 22059 3608 22060 22067 22072
subst 22059 22060 22054 22061 22073
= 22055 13
spec 3552 5 3553
refl 3627
law 22077
subst 22075 3626 20985 22076 22078
subst 22057 21574 22054 22074 22079
subst 22056 3627 22054 22080 22078
+ 142 13
+ 282 9471
= 22083 1
+ 5 13770
= 22085 8
refl 21950
law 22087
subst 22086 3626 20985 22076 22088
spec 3565 1 3566
spec 16639 5 22090
subst 22084 21950 22054 22089 22091
= 22048 2473
refl 3607
law 22094
subst 22093 8 13 9493 22095
subst 22049 22082 22054 22092 22096
subst 22049 22054 3627 22081 22097
subst 22050 3626 127 22053 22098
subst 22049 128 17 21630 22099
mp 22046 22047 22100
intro 22101
mp 2477 2077 22102
intro 22103
gen 22104
mp 131 2077 22105
intro 22106
dne 22107
mp 15739 2077 22108
intro 22109
gen 22110
mp 131 2077 22111
intro 22112
dne 22113
intro 22114
intro 22115
gen 22116
gen 22117
gen 22118
mp 141 22045 22119
intro 22120
= 8589 1
spec 121 0 2077
= 3279 1
subst 22124 5 1 2077 8591
mp 22122 22123 22125
intro 22126
intro 22127
gen 22128
gen 22129
mp 126 22121 22130
intro 22131
= 10533 208
spec 115 51 2077
= 1 6
subst 22135 208 319 11384 21370
subst 11361 319 208 22136 11358
mp 22133 22134 22137
intro 22138
gen 22139
mp 118 22132 22140
intro 22141
spec 110 1 2077
mp 3 22143 7580
intro 22144
gen 22145
mp 113 22142 22146
intro 22147
= 10421 1
spec 105 0 2077
mp 22149 22150 11366
intro 22151
gen 22152
mp 108 22148 22153
intro 22154
* 1 0
= 22156 0
spec 100 0 2077
mul0 1
law 22159
mp 22157 22158 22160
intro 22161
gen 22162
mp 103 22155 22163
intro 22164
spec 95 1 2077
mp 56 22166 11377
intro 22167
gen 22168
mp 98 22165 22169
intro 22170
spec 90 51 2077
mp 53 22172 12006
intro 22173
gen 22174
mp 93 22171 22175
intro 22176
* 69 208
* 17 236
= 22178 22179
imp 84 22180
all 22181
* 59 0
* 5 22156
= 22183 22184
ind 84
* 69 0
= 22187 1
= 7366 70
= 1 8156
refl 22156
law 22191
subst 22190 22156 0 22160 22192
refl 8156
law 22194
subst 22189 0 22156 22193 22195
= 1 7366
mul0 5
law 22198
subst 22197 8156 0 22199 22195
subst 4217 8156 22184 22196 22200
mul0 59
law 22202
subst 22188 0 22184 22201 22203
mp 22185 22186 22204
* 436 6
= 22206 1
+ 82 69
* 436 5
+ 22209 436
= 22210 1
+ 83 69
+ 19264 436
= 22213 1
+ 59 5
* 17 22215
+ 69 17
* 127 22217
= 22218 341
= 1 20959
mulS 5 1
law 22221
refl 236
law 22223
subst 22220 236 22215 22222 22224
refl 22216
law 22226
subst 22219 22215 236 22225 22227
= 1 22218
* 127 1261
+ 19264 341
= 22230 22231
spec 17047 59 17048
spec 22232 5 22233
subst 22229 22216 22212 22234 22227
subst 22214 22216 22179 22228 22235
= 22210 18433
refl 22208
law 22238
subst 22237 82 83 2077 22239
subst 22211 22212 22179 22236 22240
mulS 69 1
law 22242
subst 22207 22208 22179 22241 22243
intro 22244
gen 22245
mp 22182 22205 22246
gen 22247
gen 22248
mp 87 22177 22249
intro 22250
* 9503 5
= 22252 1
* 1 18
* 5 9503
= 22255 1
+ 4558 64
+ 1866 6197
= 22258 1
+ 70 64
+ 163 6197
= 22261 7326
spec 66 1 2077
spec 65 5 22263
refl 22260
law 22265
subst 22262 64 59 22264 22266
= 22258 21038
spec 65 17 22263
refl 22257
law 22270
subst 22268 4558 70 22269 22271
subst 22259 22260 77 22267 22272
* 5 128
+ 1866 59
= 22274 22275
spec 73 17 12013
spec 22276 5 22277
subst 22256 22257 77 22273 22278
* 9503 1
* 1 9503
= 22280 22281
spec 66 18 2077
spec 22282 1 22283
subst 22253 22254 77 22279 22284
gen 22285
gen 22286
gen 22287
mp 81 22251 22288
intro 22289
* 17 21163
+ 69 235
= 22291 22292
imp 72 22293
all 22294
* 5 10421
+ 59 8156
= 22296 22297
ind 72
* 17 8589
= 22300 1
= 69 1
+ 59 0
+ 69 0
= 22304 1261
refl 22303
law 22306
subst 22305 0 8156 22200 22307
= 1 22304
add0 59
law 22310
subst 22309 22303 59 22311 22307
subst 22302 22303 22297 22308 22312
= 22300 70
refl 22296
law 22315
subst 22314 10421 1 11366 22316
subst 22301 59 22297 22313 22317
mp 22298 22299 22318
* 127 21178
= 22320 1
* 17 9
* 127 21176
= 22323 1
+ 68 17
* 127 18
+ 22326 127
= 22327 1
+ 71 17
+ 436 163
+ 22330 127
= 22331 1
+ 70 17
+ 69 22333
+ 163 127
+ 436 22335
= 22336 1459
mulS 17 1
law 22338
subst 20880 235 22333 22339 20882
refl 22334
law 22341
subst 22337 22333 235 22340 22342
+ 22330 1
+ 436 7326
= 22344 22345
+ 7633 1
+ 1490 8
= 22347 22348
all 22349
spec 23 69 2077
spec 22350 70 22351
spec 22346 17 22352
subst 22332 22334 22292 22343 22353
= 22327 3573
refl 22325
law 22356
subst 22355 68 71 2077 22357
subst 22328 22329 22292 22354 22358
mulS 17 8
law 22360
subst 22324 22325 22292 22359 22361
= 22320 341
refl 22291
law 22364
subst 22363 21163 9 21181 22365
subst 22321 22322 22292 22362 22366
intro 22367
gen 22368
mp 22295 22319 22369
gen 22370
gen 22371
mp 75 22290 22372
intro 22373
= 236 20024
imp 65 22375
all 22376
= 22156 48
ind 65
= 8156 1
subst 12539 48 0 12538 12541
subst 22380 0 48 22381 22160
mp 22378 22379 22382
= 20959 1
= 22217 1
+ 64 5
* 6 17
= 1 22387
spec 62 1 2077
spec 61 5 22389
refl 20024
law 22391
subst 22388 20024 22386 22390 22392
= 22217 42
refl 22215
law 22395
subst 22394 59 64 2077 22396
subst 22385 22386 20024 22393 22397
subst 22384 22215 20024 22398 22222
intro 22399
gen 22400
mp 22377 22383 22401
gen 22402
mp 67 22374 22403
intro 22404
* 6 208
+ 236 208
= 22406 22407
imp 61 22408
all 22409
+ 22156 0
= 20142 22411
ind 61
= 20146 1
+ 8156 0
= 1 22415
add0 22156
law 22417
refl 22411
law 22419
subst 22416 22411 22156 22418 22420
subst 4217 22156 22411 22421 22193
subst 22414 0 22411 22422 20150
mp 22412 22413 22423
* 183 6
= 22425 1
+ 7906 183
= 22427 1
+ 60 6
+ 69 5
+ 22430 183
= 22431 1
+ 60 5
s 22433
+ 22430 17
s 22435
= 22436 1
+ 22215 1
s 22438
+ 22217 5
s 22440
= 22441 1
+ 22215 208
+ 22217 6
= 22444 21395
refl 22443
law 22446
subst 22445 22215 236 22225 22447
= 1 22444
addS 22215 1
law 22450
subst 22449 22443 22439 22451 22447
subst 22442 22443 22407 22448 22452
= 22436 208
+ 22430 1
+ 1261 5
= 22455 22456
+ 532 1
+ 1459 5
= 22458 22459
all 22460
spec 29 59 2077
spec 22461 1 22462
spec 22457 5 22463
refl 22434
law 22465
subst 22454 22433 22438 22464 22466
subst 22437 22439 22407 22453 22467
addS 60 5
law 22469
subst 22432 22434 22407 22468 22470
= 22427 21399
subst 22472 58 60 2077 20266
subst 22428 22429 22407 22471 22473
mulS 6 1
law 22475
subst 22426 20264 22407 22474 22476
intro 22477
gen 22478
mp 22410 22424 22479
gen 22480
mp 63 22405 22481
intro 22482
* 51 208
= 22484 208
imp 56 22485
all 22486
* 51 0
= 22488 0
ind 56
mul0 51
law 22491
mp 22489 22490 22492
* 51 6
= 22494 1
+ 55 51
+ 248 51
= 22497 1
+ 55 0
s 22499
+ 248 0
s 22501
= 22502 1
subst 11376 55 1 2077 11379
= 22502 208
add0 55
law 22506
refl 22500
law 22508
subst 22505 22499 55 22507 22509
subst 22503 11347 208 22504 22510
addS 55 0
law 22512
subst 22498 22500 208 22511 22513
mulS 51 1
law 22515
subst 22495 22496 208 22514 22516
intro 22517
gen 22518
mp 22487 22493 22519
mp 57 22483 22520
intro 22521
= 12002 1
+ 22156 1
+ 8156 5
= 22525 1
= 22525 13
refl 22524
law 22528
subst 22527 22156 0 22160 22529
subst 22526 2 1 7580 22530
mulS 1 0
law 22532
subst 22523 22524 1 22531 22533
gen 22534
mp 54 22522 22535
intro 22536
* 0 208
= 22538 0
imp 49 22539
all 22540
= 1048 0
ind 49
mp 22542 22543 12159
* 0 6
= 22545 1
+ 48 0
+ 7583 0
= 22548 1
add0 48
law 22550
subst 22549 48 0 2077 22551
mulS 0 1
law 22553
subst 22546 22547 0 22552 22554
intro 22555
gen 22556
mp 22541 22544 22557
mp 50 22537 22558
intro 22559
= 128 25
imp 22561 5481
= 143 8
imp 22563 7652
all 22564
spec 40 17 2077
spec 22565 5 22566
spec 22562 1 22567
= 150 1
= 9036 1
spec 14 5 11357
subst 22570 13 8 22571 2077
subst 22569 42 8 22572 9071
mp 36 22568 22573
intro 22574
gen 22575
gen 22576
gen 22577
mp 47 22560 22578
intro 22579
+ 17 208
= 22581 21163
imp 22582 37
imp 38 22583
all 22584
= 8589 10421
imp 22586 119
ind 38
subst 22124 10421 1 11366 2077
subst 1506 8589 1 22589 21411
intro 22590
mp 22587 22588 22591
= 21447 9
inj 25 8
law 22594
+ 127 6
= 22596 1
subst 22597 21163 9 21181 2077
= 1 22596
addS 17 1
law 22600
refl 22581
law 22602
subst 22599 22581 21447 22601 22603
subst 21450 22581 9 22598 22604
mp 22593 22595 22605
mp 36 2077 22606
intro 22607
intro 22608
gen 22609
mp 22585 22592 22610
gen 22611
gen 22612
mp 41 22580 22613
intro 22614
+ 127 18
= 22616 1
+ 9503 5
= 22618 1
+ 9471 1
+ 9593 1
= 22621 16900
spec 16164 17 16165
spec 22622 1 22623
= 22618 13
spec 3574 5 3575
refl 19
law 22627
subst 22625 18 9471 22626 22628
subst 22619 22620 31 22624 22629
= 1 22618
+ 9503 1
= 22632 16899
spec 3629 5 3630
spec 22633 1 22634
subst 22631 19 20 22635 22628
subst 22617 19 31 22630 22636
gen 22637
gen 22638
gen 22639
mp 35 22615 22640
intro 22641
+ 17 13
+ 150 17
= 1 22644
spec 3629 1 3630
spec 16163 5 22646
refl 26
law 22648
subst 22645 26 22643 22647 22649
= 22616 128
refl 20
law 22652
subst 22651 8 13 9493 22653
subst 22617 22643 26 22650 22654
subst 22619 20 26 22655 22635
gen 22656
gen 22657
gen 22658
mp 30 22642 22659
intro 22660
+ 18 208
+ 17 21163
= 22662 22663
imp 21 22664
all 22665
+ 8 0
+ 5 10421
= 22667 22668
ind 21
+ 18 0
= 22671 1
= 18 25
= 1 8589
refl 10421
law 22675
subst 22674 10421 1 11366 22676
refl 8
law 22678
subst 22673 1 10421 22677 22679
add0 8
law 22681
subst 22672 8 22668 22680 22682
mp 22669 22670 22683
+ 9503 6
= 22685 1
s 19
s 22618
= 22688 1
s 20
s 22616
= 22691 1
+ 17 9
+ 127 21176
= 22694 128
refl 22693
law 22696
subst 22695 9 21163 21184 22697
= 1 22694
addS 17 8
law 22700
subst 22699 22693 22690 22701 22697
subst 22692 22693 22663 22698 22702
= 22688 208
refl 22687
law 22705
subst 22704 19 20 2077 22706
subst 22689 22690 22663 22703 22707
addS 18 1
law 22709
subst 22686 22687 22663 22708 22710
intro 22711
gen 22712
mp 22666 22684 22713
gen 22714
gen 22715
mp 24 22661 22716
intro 22717
= 21163 18612
imp 14 22719
all 22720
= 10421 2
ind 14
= 1 9529
refl 2
law 22725
subst 22724 2 1 7580 22726
subst 22122 1 2 22727 11366
mp 22722 22723 22728
s 13
= 1 18615
spec 11 1 2077
spec 10 5 22732
subst 22731 18612 22730 22733 18659
= 21176 208
refl 9
law 22736
subst 22735 8 13 2077 22737
subst 21177 22730 18612 22734 22738
subst 21407 9 18612 22739 21181
intro 22740
gen 22741
mp 22721 22729 22742
gen 22743
mp 16 22718 22744
intro 22745
+ 6 208
s 21163
= 22747 22748
imp 10 22749
all 22750
+ 208 0
= 22752 11362
ind 10
+ 6 0
= 22755 1
subst 21348 1 10421 22677 21370
add0 208
law 22758
subst 22756 208 11362 22757 22759
mp 22753 22754 22760
+ 183 6
= 22762 1
s 7
s 18618
= 22765 1
s 9
s 21176
= 22768 208
refl 22767
law 22770
subst 22769 9 21163 21184 22771
= 22765 208
refl 22764
law 22774
subst 22773 7 9 2077 22775
subst 22766 22767 22748 22772 22776
addS 6 1
law 22778
subst 22763 22764 22748 22777 22779
intro 22780
gen 22781
mp 22751 22761 22782
gen 22783
mp 12 22746 22784
intro 22785
+ 0 208
= 22787 208
imp 3 22788
all 22789
= 12154 0
ind 3
mp 22791 22792 12156
+ 0 6
= 22794 1
s 2
s 9529
= 22797 208
refl 22796
law 22799
subst 22798 2 1 2077 22800
addS 0 1
law 22802
subst 22795 22796 208 22801 22803
intro 22804
gen 22805
mp 22790 22793 22806
mp 4 22786 22807"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 13 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False))) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 * n4) = n3)))) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4)))))) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 * n4) = n3)))))))))) :=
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
