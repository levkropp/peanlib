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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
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
v n3
* 43 52
s 53
= 51 54
imp 55 7
all 56
imp 57 7
v n4
* 3 54
+ 60 11
= 59 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 58 66
imp 67 7
v n10
* 11 69
s 70
+ 71 3
s 43
* 73 52
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 3 75
+ 80 70
= 59 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
imp 68 88
imp 49 89
all 90
all 91
s 52
+ 93 3
s 5
* 95 11
s 96
= 94 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 52
= 33 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 92 111
imp 112 7
imp 113 7
imp 42 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
= 12 5
imp 123 7
all 124
imp 125 7
imp 122 126
all 127
= 44 13
imp 129 7
all 130
imp 131 7
imp 132 89
all 133
all 134
s 59
* 136 11
s 137
= 94 138
imp 139 7
all 140
imp 141 7
* 3 138
+ 143 52
= 33 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
imp 151 7
imp 135 152
imp 153 7
imp 154 7
imp 42 155
imp 156 7
imp 157 7
all 158
imp 159 7
imp 160 7
all 161
imp 162 7
= 12 59
imp 164 7
all 165
imp 166 7
imp 163 167
all 168
+ 45 13
+ 170 1
= 44 171
imp 172 7
all 173
imp 174 7
imp 175 89
all 176
all 177
+ 5 59
+ 179 1
s 180
* 181 11
s 182
= 94 183
imp 184 7
all 185
imp 186 7
* 3 183
+ 188 52
= 33 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 187 194
imp 195 7
imp 196 7
imp 178 197
imp 198 7
imp 199 7
imp 42 200
imp 201 7
imp 202 7
all 203
imp 204 7
imp 205 7
all 206
imp 207 7
* 5 59
= 12 209
imp 210 7
all 211
imp 212 7
imp 208 213
all 214
+ 45 1
= 44 216
imp 217 7
all 218
imp 219 7
imp 220 89
all 221
all 222
+ 5 1
s 224
* 225 11
s 226
= 94 227
imp 228 7
all 229
imp 230 7
* 3 227
+ 232 52
= 33 233
imp 234 7
all 235
imp 236 7
imp 237 7
imp 231 238
imp 239 7
imp 240 7
imp 223 241
imp 242 7
imp 243 7
imp 42 244
imp 245 7
imp 246 7
all 247
imp 248 7
imp 249 7
all 250
imp 251 7
imp 252 126
all 253
imp 254 7
+ 13 1
= 44 256
imp 257 7
all 258
imp 259 7
imp 260 89
all 261
all 262
+ 59 1
s 264
* 265 11
s 266
= 94 267
imp 268 7
all 269
imp 270 7
* 3 267
+ 272 52
= 33 273
imp 274 7
all 275
imp 276 7
imp 277 7
imp 271 278
imp 279 7
imp 280 7
imp 263 281
imp 282 7
imp 283 7
imp 42 284
imp 285 7
imp 286 7
all 287
imp 288 7
imp 289 7
all 290
imp 291 7
imp 292 167
all 293
imp 255 294
imp 215 295
imp 169 296
imp 128 297
imp 26 298
all 299
all 300
all 301
all 302
all 303"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
* 51 5
s 251
= 250 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 51
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 184 0
imp 266 89
all 267
imp 268 89
* 183 127
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 142 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
* 5 285
s 286
+ 287 1
s 183
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 142 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
imp 265 89
imp 308 309
imp 310 89
imp 311 89
imp 265 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
s 142
+ 322 1
= 323 127
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 17
imp 329 89
all 330
imp 331 89
s 161
+ 333 1
= 334 163
imp 335 89
all 336
imp 337 89
imp 123 338
imp 332 339
imp 327 340
all 341
all 342
all 343
all 344
= 7 17
imp 346 89
all 347
imp 348 89
imp 215 349
all 350
all 351
= 328 6
imp 353 89
all 354
imp 355 89
all 356
= 328 5
imp 358 89
all 359
imp 360 89
= 328 69
imp 362 89
all 363
imp 364 89
imp 361 365
imp 332 366
all 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 69
imp 375 89
all 376
imp 377 89
imp 374 378
all 379
all 380
all 381
= 25 69
imp 383 89
all 384
imp 385 89
imp 361 386
all 387
all 388
= 8 127
imp 390 89
all 391
imp 392 89
= 59 17
imp 394 89
all 395
imp 396 89
imp 393 397
imp 361 398
all 399
imp 136 89
imp 400 401
imp 402 89
imp 403 89
imp 361 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
* 271 1
+ 431 5
= 432 142
imp 433 89
all 434
imp 435 89
imp 436 89
imp 275 437
imp 438 89
imp 439 284
all 440
all 441
all 442
all 443
imp 284 89
all 445
imp 446 89
all 447
all 448
all 449
imp 361 212
all 451
* 5 5
* 5 453
s 454
= 58 455
imp 456 89
all 457
imp 458 89
imp 361 459
all 460
* 127 17
* 462 59
* 163 70
= 463 464
all 465
all 466
all 467
all 468
= 328 142
imp 470 89
all 471
imp 472 89
= 8 142
imp 474 89
all 475
imp 476 89
= 59 285
imp 478 89
all 479
imp 480 89
imp 477 481
imp 361 482
all 483
= 25 127
imp 485 89
all 486
imp 487 89
* 183 285
s 489
* 490 5
* 412 285
s 492
* 493 1
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 349 502
imp 488 503
imp 484 504
imp 473 505
all 506
all 507
all 508
all 509
s 70
* 5 511
+ 512 1
* 17 513
s 514
s 69
* 516 511
= 515 517
all 518
all 519
all 520
= 59 127
imp 522 89
all 523
imp 524 89
imp 219 525
imp 361 526
all 527
= 7 127
imp 529 89
all 530
imp 531 89
* 6 142
s 533
* 534 1
* 412 142
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 532 543
all 544
imp 545 89
all 546
imp 547 89
imp 528 548
imp 332 549
all 550
all 551
s 417
+ 462 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 412
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 184 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 285 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 285 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 328 127
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 393 606
imp 361 607
all 608
= 5 571
imp 610 89
all 611
imp 612 89
imp 613 89
imp 569 614
imp 615 89
= 184 285
imp 617 89
all 618
imp 619 89
v n6
* 183 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n7
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
= 127 630
imp 638 89
all 639
imp 640 89
imp 641 89
imp 627 642
imp 643 89
imp 637 644
imp 620 645
all 646
all 647
imp 648 89
imp 616 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 393 654
imp 609 655
imp 602 656
all 657
all 658
all 659
all 660
imp 284 477
all 662
all 663
all 664
all 665
s 285
= 323 667
imp 668 89
all 669
imp 670 89
* 322 5
+ 672 127
= 673 285
* 322 1
+ 675 17
= 676 285
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 412
imp 687 89
all 688
imp 689 89
+ 417 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 418 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 416 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 284 439
all 712
all 713
all 714
all 715
= 7 537
imp 717 89
all 718
imp 719 89
+ 570 5
= 285 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 578 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 637 754
imp 620 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 400 762
imp 361 763
all 764
all 765
all 766
all 767
+ 412 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 621
imp 784 89
all 785
imp 786 89
* 183 628
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 284
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 183 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 637
imp 620 837
all 838
all 839
= 184 127
imp 841 89
all 842
imp 843 89
= 285 747
imp 845 89
all 846
imp 847 89
imp 848 89
imp 745 849
imp 850 89
imp 851 637
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 628
s 862
+ 863 1
= 864 291
imp 865 89
all 866
imp 867 89
+ 296 862
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 284 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 265 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 621
= 184 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 127 285
s 901
+ 902 1
s 322
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 265 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
= 143 51
imp 936 89
all 937
imp 938 89
= 5 0
imp 939 940
= 17 0
imp 942 940
= 184 628
imp 944 89
all 945
imp 946 89
* 5 827
s 948
+ 949 1
= 950 291
imp 951 89
all 952
imp 953 89
+ 296 948
= 142 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 284 962
imp 947 963
all 964
all 965
* 667 5
s 967
= 769 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 127
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 981 89
imp 966 982
imp 983 89
imp 984 89
imp 265 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 64 127
imp 994 89
imp 993 995
imp 996 89
imp 997 89
all 998
imp 999 89
= 250 142
imp 1001 89
all 1002
imp 1003 89
imp 942 89
* 142 1
= 1006 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1004 1012
imp 1013 89
imp 1000 1014
imp 1015 89
imp 1016 89
imp 943 1017
imp 1018 89
imp 1019 89
imp 941 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
all 1028
all 1029
imp 892 89
all 1031
imp 1032 89
all 1033
all 1034
= 70 5
imp 1036 89
all 1037
imp 1038 89
= 370 5
imp 1040 89
all 1041
imp 1042 89
imp 1039 1043
imp 374 1044
all 1045
all 1046
all 1047
* 5 621
s 1049
+ 1050 1
= 1051 291
imp 1052 89
all 1053
imp 1054 89
+ 296 1049
= 142 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 284 1063
imp 269 1064
all 1065
all 1066
= 769 252
imp 1068 89
all 1069
imp 1070 89
+ 257 127
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 1067 1080
imp 1081 89
imp 1082 89
imp 265 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
all 1093
all 1094
= 769 906
imp 1096 89
all 1097
imp 1098 89
+ 911 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 89
imp 900 1108
imp 1109 89
imp 1110 89
imp 265 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
* 5 794
s 1120
+ 1121 1
= 1122 291
imp 1123 89
all 1124
imp 1125 89
+ 296 1120
= 142 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 284 1134
imp 947 1135
all 1136
all 1137
imp 1138 982
imp 1139 89
imp 1140 89
imp 265 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
* 1 127
= 5 1150
imp 1151 89
imp 1149 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1119 1157
all 1158
all 1159
all 1160
= 323 968
imp 1162 89
all 1163
imp 1164 89
+ 973 142
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 1173 89
imp 1138 1174
imp 1175 89
imp 1176 89
imp 265 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1149 119
imp 1185 1186
all 1187
all 1188
all 1189
all 1190
imp 787 963
all 1192
all 1193
imp 1194 881
imp 1195 89
imp 1196 89
imp 265 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
+ 794 621
= 184 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 963
all 1211
all 1212
* 285 127
s 1214
+ 1215 1
+ 621 142
s 1217
* 1218 5
s 1219
= 1216 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 1214
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1233 89
imp 1213 1234
imp 1235 89
imp 1236 89
imp 265 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1205 1245
all 1246
all 1247
imp 892 1248
all 1249
all 1250
all 1251
= 184 794
imp 1253 89
all 1254
imp 1255 89
imp 1256 963
all 1257
all 1258
* 893 5
s 1260
= 323 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 142
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1259 1275
imp 1276 89
imp 1277 89
imp 265 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 993 1039
imp 1286 1287
imp 147 1288
all 1289
all 1290
all 1291
all 1292
all 1293
* 462 1
= 1295 163
imp 1296 89
all 1297
imp 1298 89
imp 1299 1039
imp 1005 1300
all 1301
all 1302
all 1303
= 250 285
imp 1305 89
all 1306
imp 1307 89
v n10
* 5 1309
s 1310
+ 1311 1
= 1312 291
imp 1313 89
all 1314
imp 1315 89
+ 296 1310
= 142 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 284 1324
imp 947 1325
all 1326
all 1327
imp 1328 982
imp 1329 89
imp 1330 89
imp 265 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 994
all 1340
* 285 1
= 1342 5
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
= 184 827
imp 1348 89
all 1349
imp 1350 89
imp 1351 1325
all 1352
all 1353
s 628
* 1355 5
s 1356
= 769 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 1370 89
imp 1354 1371
imp 1372 89
imp 1373 89
imp 265 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 606
all 1383
= 143 17
imp 1385 89
all 1386
imp 1387 89
imp 1384 1388
imp 1388 1384
imp 1390 89
imp 1389 1391
imp 1392 89
imp 1347 1393
imp 1341 1394
imp 1005 1395
imp 1308 1396
all 1397
all 1398
all 1399
all 1400
all 1401
+ 285 1
= 1403 51
imp 1404 89
all 1405
imp 1406 89
imp 1407 942
= 127 0
imp 1409 942
imp 1256 1325
all 1411
all 1412
= 769 1261
imp 1414 89
all 1415
imp 1416 89
+ 1266 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 265 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
* 1 17
= 1438 142
imp 1439 89
imp 1437 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1409 89
= 1342 17
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1446 1451
imp 1308 1452
imp 1453 89
imp 1445 1454
imp 1455 89
imp 1456 89
imp 1410 1457
imp 1458 89
imp 1459 89
imp 1408 1460
imp 1461 89
imp 993 994
imp 1462 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1463
imp 1022 1470
all 1471
all 1472
all 1473
all 1474
imp 1022 1013
all 1476
all 1477
all 1478
all 1479
= 250 127
imp 1481 89
all 1482
imp 1483 89
imp 1149 397
all 1485
imp 1407 940
imp 1339 995
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1005 1347
imp 1308 1493
imp 1494 89
imp 1492 1495
imp 1496 89
imp 1497 89
imp 943 1498
imp 1499 89
imp 1500 89
imp 1487 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 136
all 1507
imp 1486 1508
imp 1508 1486
imp 1510 89
imp 1509 1511
imp 1512 89
imp 207 1513
imp 1484 1514
all 1515
all 1516
all 1517
imp 993 606
all 1519
imp 1022 1520
all 1521
all 1522
all 1523
all 1524
= 128 51
imp 1526 89
all 1527
imp 1528 89
imp 1529 940
= 0 0
imp 1531 940
= 64 0
imp 1533 89
imp 1149 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1531 89
imp 1043 89
imp 1540 1541
imp 1484 1542
imp 1543 89
imp 1539 1544
imp 1545 89
imp 1546 89
imp 1532 1547
imp 1548 89
imp 1549 89
imp 1530 1550
imp 1551 89
imp 1552 940
all 1553
all 1554
all 1555
imp 1022 941
all 1557
all 1558
all 1559
all 1560
+ 621 1
= 1562 51
imp 1563 89
all 1564
imp 1565 89
imp 1566 1409
= 142 0
imp 1568 1409
v n11
* 5 1570
s 1571
+ 1572 1
= 1573 291
imp 1574 89
all 1575
imp 1576 89
+ 296 1571
= 142 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 284 1585
imp 1351 1586
all 1587
all 1588
imp 1589 1371
imp 1590 89
imp 1591 89
imp 265 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
= 1150 285
imp 1601 89
imp 1600 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
= 250 621
imp 1608 89
all 1609
imp 1610 89
imp 1568 89
* 621 1
= 1613 127
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1611 1619
imp 1620 89
imp 1607 1621
imp 1622 89
imp 1623 89
imp 1569 1624
imp 1625 89
imp 1626 89
imp 1567 1627
imp 1628 89
imp 1566 940
imp 1568 940
imp 947 1586
all 1632
all 1633
imp 1634 982
imp 1635 89
imp 1636 89
imp 265 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
= 64 285
imp 1646 89
imp 1645 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 1613 5
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1612 1657
imp 1611 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1631 1663
imp 1664 89
imp 1665 89
imp 1630 1666
imp 1667 89
= 127 5
imp 1668 1669
imp 1629 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
= 64 142
imp 1678 89
imp 1437 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1446 1347
imp 1308 1685
imp 1686 89
imp 1684 1687
imp 1688 89
imp 1689 89
imp 1410 1690
imp 1691 89
imp 1692 89
imp 1408 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1409 940
imp 1339 1679
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 1687
imp 1705 89
imp 1706 89
imp 1699 1707
imp 1708 89
imp 1709 89
imp 1487 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 119
imp 1698 1716
all 1717
all 1718
all 1719
all 1720
imp 1668 89
all 1722
imp 1723 89
= 1 17
imp 1724 1725
all 1726
imp 1022 1727
all 1728
all 1729
all 1730
all 1731
imp 231 89
all 1733
imp 1734 89
imp 1735 206
all 1736
imp 397 397
imp 102 1738
all 1739
imp 1740 89
imp 92 1741
imp 1742 89
imp 1743 89
imp 102 1744
imp 1745 89
all 1746
+ 69 1
= 1748 127
imp 1749 89
imp 532 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 361 1758
all 1759
all 1760
= 1 127
imp 942 1762
+ 370 5
= 1764 142
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 532 1769
imp 1770 89
imp 602 1771
imp 1772 89
imp 1763 1773
imp 1774 89
imp 1752 1775
all 1776
all 1777
all 1778
all 1779
imp 940 1725
+ 70 5
= 1782 127
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 349 1787
imp 1788 89
imp 332 1789
imp 1790 89
imp 1781 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
all 1796
all 1797
imp 525 397
imp 606 1799
all 1800
imp 1801 89
imp 397 1802
imp 1803 89
imp 1804 89
imp 525 1805
imp 1806 89
imp 606 397
imp 525 1808
all 1809
imp 1810 89
imp 525 1811
imp 1812 89
imp 1813 89
imp 397 1814
imp 1815 89
imp 1807 1816
all 1817
all 1818
all 1819
= 370 18
imp 1821 89
all 1822
imp 1823 89
imp 1824 1043
imp 374 1825
all 1826
all 1827
all 1828
imp 1824 374
imp 1043 1830
all 1831
all 1832
all 1833
+ 17 163
+ 0 370
= 1835 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 1039
all 1844
all 1845
* 285 5
+ 142 1847
+ 127 1342
= 1848 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
+ 127 1847
+ 17 1342
= 1857 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
= 1848 1858
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1865 1872
imp 1856 1873
all 1874
all 1875
all 1876
all 1877
* 142 5
+ 127 1879
+ 17 1006
= 1880 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
+ 17 1879
+ 127 1006
= 1889 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1888 1897
all 1898
all 1899
all 1900
= 1006 127
imp 1902 89
all 1903
imp 1904 89
imp 1888 1865
imp 1905 1906
all 1907
all 1908
all 1909
all 1910
imp 1039 1843
all 1912
all 1913
imp 481 397
imp 606 1915
all 1916
imp 1917 89
imp 606 1918
imp 1919 89
imp 1920 89
imp 525 1921
imp 1922 89
imp 525 1915
all 1924
imp 1925 89
imp 606 1926
imp 1927 89
imp 1928 89
imp 397 1929
imp 1930 89
imp 1923 1931
imp 1856 1932
all 1933
all 1934
all 1935
all 1936
= 7 142
imp 1938 89
all 1939
imp 1940 89
+ 462 1
= 1942 142
imp 1943 89
imp 1941 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 602 1949
imp 1950 89
imp 943 1951
imp 1952 89
imp 1752 1953
all 1954
all 1955
all 1956
all 1957
imp 940 206
imp 332 1755
imp 1960 89
imp 1959 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
all 1966
all 1967
= 769 285
imp 1969 89
all 1970
imp 1971 89
* 142 127
+ 1973 17
= 1974 285
imp 1975 89
imp 1972 1976
imp 1977 89
= 7 285
imp 1979 89
all 1980
imp 1981 89
+ 1879 1
= 1983 285
imp 1984 89
imp 1982 1985
imp 1986 89
= 17 1
imp 1988 89
imp 1669 1989
imp 1990 89
imp 1987 1991
imp 1978 1992
all 1993
all 1994
all 1995
all 1996
all 1997
all 1998
imp 1775 1752
imp 1953 2000
imp 602 2001
all 2002
all 2003
all 2004
all 2005
imp 1775 1749
imp 1953 2007
all 2008
all 2009
all 2010
all 2011
+ 142 370
= 1835 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 1793 2020
all 2021
all 2022
all 2023
= 5 17
imp 1409 2025
= 184 142
imp 2027 89
all 2028
imp 2029 89
+ 1006 17
= 2031 127
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 473 2038
imp 2039 89
imp 2026 2040
imp 2041 89
imp 481 1808
all 2043
imp 2044 89
imp 525 2045
imp 2046 89
imp 2047 89
imp 606 2048
imp 2049 89
imp 1931 2050
imp 2042 2051
all 2052
all 2053
all 2054
all 2055
imp 1807 89
all 2057
imp 2058 89
imp 488 2059
all 2060
all 2061
all 2062
all 2059
all 2064
imp 1039 1299
all 2066
all 2067
all 2068
= 370 285
imp 2070 89
all 2071
imp 2072 89
= 370 142
imp 2074 89
all 2075
imp 2076 89
= 59 621
imp 2078 89
all 2079
imp 2080 89
imp 481 606
imp 2081 2082
all 2083
imp 2084 89
imp 2077 2085
imp 2086 89
imp 2087 89
imp 2073 2088
imp 2089 89
* 17 285
= 59 2091
imp 2092 89
all 2093
imp 2094 89
* 17 142
= 59 2096
imp 2097 89
all 2098
imp 2099 89
* 17 127
= 59 2101
imp 2102 89
all 2103
imp 2104 89
imp 2100 2105
imp 2095 2106
imp 2090 2107
all 2108
all 2109
all 2110
all 2111
all 2112
imp 119 1039
all 2114
all 2115
imp 397 1092
imp 525 2117
all 2118
= 55 17
imp 2120 89
all 2121
imp 2122 89
= 59 51
imp 2124 89
all 2125
imp 2126 89
imp 397 2127
imp 525 2128
all 2129
imp 2130 89
imp 97 2131
imp 2132 89
imp 2133 89
imp 2123 2134
imp 2135 89
imp 2119 2136
all 2137
all 2138
imp 525 1092
imp 397 2140
all 2141
= 59 462
imp 2143 89
all 2144
imp 2145 89
imp 2146 525
imp 525 2146
imp 2148 89
imp 2147 2149
imp 2150 89
imp 2142 2151
all 2152
all 2153
all 2154
imp 606 1092
imp 397 2156
all 2157
imp 2146 397
imp 397 2146
imp 2160 89
imp 2159 2161
imp 2162 89
imp 2158 2163
all 2164
all 2165
all 2166
imp 1092 89
imp 2168 1762
imp 606 2169
all 2170
imp 2171 89
imp 1484 2172
imp 2173 89
imp 374 89
imp 378 89
imp 1541 2176
imp 2175 2177
imp 2174 2178
all 2179
all 2180
all 2181
= 250 628
imp 2183 89
all 2184
imp 2185 89
= 59 794
imp 2187 89
all 2188
imp 2189 89
= 1 628
imp 2168 2191
imp 2190 2192
all 2193
imp 2194 89
imp 2186 2195
imp 2196 89
= 285 0
imp 2198 89
+ 628 1
= 2200 51
imp 2201 89
all 2202
imp 2203 89
imp 2204 1409
imp 2198 1409
v n12
* 5 2207
s 2208
+ 2209 1
= 2210 291
imp 2211 89
all 2212
imp 2213 89
+ 296 2208
= 142 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
imp 284 2222
imp 1351 2223
all 2224
all 2225
imp 2226 1371
imp 2227 89
imp 2228 89
imp 265 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
= 1438 621
imp 2238 89
imp 2237 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
* 628 1
= 2245 17
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2199 2250
imp 2186 2251
imp 2252 89
imp 2244 2253
imp 2254 89
imp 2255 89
imp 2206 2256
imp 2257 89
imp 2258 89
imp 2205 2259
imp 2260 89
imp 2204 942
imp 1568 942
imp 1256 2223
all 2264
all 2265
imp 2266 1426
imp 2267 89
imp 2268 89
imp 265 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 1647
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
= 2245 5
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 1612 2287
imp 2186 2288
imp 2289 89
imp 2282 2290
imp 2291 89
imp 2292 89
imp 2263 2293
imp 2294 89
imp 2295 89
imp 2262 2296
imp 2297 89
+ 127 17
= 2299 0
imp 2204 2300
* 285 142
= 2302 0
imp 2303 2300
+ 827 794
= 184 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 2223
all 2310
all 2311
+ 628 621
s 2313
* 2314 5
s 2315
= 769 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 127
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
imp 2329 89
imp 2312 2330
imp 2331 89
imp 2332 89
imp 265 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
* 1 69
* 621 285
= 2342 2343
imp 2344 89
imp 2341 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2303 89
= 2245 69
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2351 2356
imp 2186 2357
imp 2358 89
imp 2350 2359
imp 2360 89
imp 2361 89
imp 2304 2362
imp 2363 89
imp 2364 89
imp 2301 2365
imp 2366 89
imp 2298 2367
imp 2261 2368
imp 1612 2369
imp 2199 2370
imp 2197 2371
all 2372
all 2373
all 2374
all 2375
all 2376
all 2377
all 2378
imp 940 89
imp 2303 1409
= 64 2343
imp 2382 89
imp 2237 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2351 2287
imp 2186 2389
imp 2390 89
imp 2388 2391
imp 2392 89
imp 2393 89
imp 2381 2394
imp 2395 89
imp 2396 89
imp 2205 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2198 942
= 64 621
imp 2404 89
imp 2277 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2199 2287
imp 2186 2411
imp 2412 89
imp 2410 2413
imp 2414 89
imp 2415 89
imp 2403 2416
imp 2417 89
imp 2418 89
imp 2262 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2204 940
imp 947 2223
all 2426
all 2427
imp 2428 982
imp 2429 89
imp 2430 89
imp 265 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 1647
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 2290
imp 2445 89
imp 2446 89
imp 1631 2447
imp 2448 89
imp 2449 89
imp 2425 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
= 17 8
imp 2455 2456
imp 2424 2457
imp 2402 2458
all 2459
all 2460
all 2461
imp 207 2462
imp 2380 2463
imp 2174 2464
all 2465
all 2466
all 2467
imp 201 89
imp 2469 219
all 2470
all 2471
+ 628 51
= 184 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 1325
all 2478
all 2479
+ 285 51
s 2481
* 2482 5
s 2483
= 769 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 127
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 89
imp 2480 2498
imp 2499 89
imp 2500 89
imp 265 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 481
all 2510
imp 2511 89
+ 621 51
= 184 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 1325
all 2518
all 2519
+ 142 51
s 2521
* 2522 5
s 2523
= 769 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 127
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
imp 2537 89
imp 2520 2538
imp 2539 89
imp 2540 89
imp 265 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 606
all 2550
imp 2512 2551
hyp
imp 2198 940
imp 2439 2405
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 2413
imp 2560 89
imp 2561 89
imp 2554 2562
imp 2563 89
imp 2564 89
imp 2425 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
+ 794 1
= 2573 51
imp 2574 89
all 2575
imp 2576 89
imp 2577 940
v n13
* 5 2579
s 2580
+ 2581 1
= 2582 291
imp 2583 89
all 2584
imp 2585 89
+ 296 2580
= 142 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
imp 284 2594
imp 947 2595
all 2596
all 2597
imp 2598 982
imp 2599 89
imp 2600 89
imp 265 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 995
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
= 250 794
imp 2615 89
all 2616
imp 2617 89
* 794 1
= 2619 5
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 1005 2624
imp 2618 2625
imp 2626 89
imp 2614 2627
imp 2628 89
imp 2629 89
imp 943 2630
imp 2631 89
imp 2632 89
imp 2578 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
spec 1029 142 2553
spec 2641 127 2642
imp 2477 1586
all 2644
all 2645
imp 2646 2498
imp 2647 89
imp 2648 89
imp 265 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 481
all 2658
imp 2609 2405
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2199 2624
imp 2618 2665
imp 2666 89
imp 2664 2667
imp 2668 89
imp 2669 89
imp 2554 2670
imp 2671 89
imp 2672 89
imp 2578 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
+ 827 1
= 2681 51
imp 2682 89
all 2683
imp 2684 89
imp 2685 940
v n14
* 5 2687
s 2688
+ 2689 1
= 2690 291
imp 2691 89
all 2692
imp 2693 89
+ 296 2688
= 142 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 284 2702
imp 947 2703
all 2704
all 2705
imp 2706 982
imp 2707 89
imp 2708 89
imp 265 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 995
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
= 250 827
imp 2723 89
all 2724
imp 2725 89
* 827 1
= 2727 5
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 1005 2732
imp 2726 2733
imp 2734 89
imp 2722 2735
imp 2736 89
imp 2737 89
imp 943 2738
imp 2739 89
imp 2740 89
imp 2686 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
spec 1029 285 2553
spec 2749 127 2750
+ 794 51
= 184 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 2223
all 2757
all 2758
s 2513
* 2760 5
s 2761
= 769 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 127
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
imp 2775 89
imp 2759 2776
imp 2777 89
imp 2778 89
imp 265 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 2081
all 2788
* 628 621
= 2790 0
imp 2791 940
* 794 628
= 64 2793
imp 2794 89
imp 2717 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2791 89
imp 2801 2732
imp 2726 2802
imp 2803 89
imp 2800 2804
imp 2805 89
imp 2806 89
imp 2792 2807
imp 2808 89
imp 2809 89
imp 2686 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
+ 1309 1
= 2818 51
imp 2819 89
all 2820
imp 2821 89
imp 2822 940
v n15
* 5 2824
s 2825
+ 2826 1
= 2827 291
imp 2828 89
all 2829
imp 2830 89
+ 296 2825
= 142 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
imp 284 2839
imp 947 2840
all 2841
all 2842
imp 2843 982
imp 2844 89
imp 2845 89
imp 265 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 995
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
= 250 1309
imp 2860 89
all 2861
imp 2862 89
* 1309 1
= 2864 5
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 1005 2869
imp 2863 2870
imp 2871 89
imp 2859 2872
imp 2873 89
imp 2874 89
imp 943 2875
imp 2876 89
imp 2877 89
imp 2823 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
spec 1029 621 2553
spec 2886 2302 2887
+ 827 51
= 184 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 2595
all 2894
all 2895
s 2473
* 2897 5
s 2898
= 769 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 127
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2896 2913
imp 2914 89
imp 2915 89
imp 265 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
= 59 628
imp 2925 89
all 2926
imp 2927 89
imp 2924 2928
all 2929
= 628 0
imp 2931 940
= 64 794
imp 2933 89
imp 2854 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2931 89
imp 2940 2869
imp 2863 2941
imp 2942 89
imp 2939 2943
imp 2944 89
imp 2945 89
imp 2932 2946
imp 2947 89
imp 2948 89
imp 2823 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
+ 2481 1
= 2955 5
imp 2956 89
all 2957
imp 2958 89
imp 2954 2959
all 2960
imp 2930 2961
imp 2961 2930
imp 2963 89
imp 2962 2964
+ 1309 51
= 184 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 2703
all 2971
all 2972
s 2752
* 2974 5
s 2975
= 769 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 127
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
imp 2989 89
imp 2973 2990
imp 2991 89
imp 2992 89
imp 265 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 397
all 3002
+ 1570 1
= 3004 51
imp 3005 89
all 3006
imp 3007 89
imp 3008 940
v n16
* 5 3010
s 3011
+ 3012 1
= 3013 291
imp 3014 89
all 3015
imp 3016 89
+ 296 3011
= 142 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 284 3025
imp 947 3026
all 3027
all 3028
imp 3029 982
imp 3030 89
imp 3031 89
imp 265 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 995
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
= 250 1570
imp 3046 89
all 3047
imp 3048 89
* 1570 1
= 3050 5
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 1005 3055
imp 3049 3056
imp 3057 89
imp 3045 3058
imp 3059 89
imp 3060 89
imp 943 3061
imp 3062 89
imp 3063 89
imp 3009 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
+ 2513 1
= 3070 5
imp 3071 89
all 3072
imp 3073 89
imp 3069 3074
all 3075
imp 3003 3076
imp 3076 3003
imp 3078 89
imp 3077 3079
imp 3080 89
imp 207 3081
imp 2726 3082
imp 2854 397
all 3084
+ 2207 1
= 3086 51
imp 3087 89
all 3088
imp 3089 89
imp 3090 940
v n17
* 5 3092
s 3093
+ 3094 1
= 3095 291
imp 3096 89
all 3097
imp 3098 89
+ 296 3093
= 142 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
imp 284 3107
imp 947 3108
all 3109
all 3110
imp 3111 982
imp 3112 89
imp 3113 89
imp 265 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 995
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
= 250 2207
imp 3128 89
all 3129
imp 3130 89
* 2207 1
= 3132 5
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 1005 3137
imp 3131 3138
imp 3139 89
imp 3127 3140
imp 3141 89
imp 3142 89
imp 943 3143
imp 3144 89
imp 3145 89
imp 3091 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 136
all 3152
imp 3085 3153
imp 3153 3085
imp 3155 89
imp 3154 3156
imp 3157 89
imp 207 3158
imp 2863 3159
all 3160
+ 127 51
spec 1517 628 2553
spec 3161 3162 3163
spec 3083 285 3164
= 59 827
imp 3166 89
all 3167
imp 3168 89
= 1 794
imp 2168 3170
imp 3169 3171
all 3172
imp 3173 89
imp 2618 3174
mp 2618 2553 2553
intro 3176
intro 3177
mp 3175 2553 3178
intro 3179
dne 3180
mp 2618 3165 3181
mp 2199 3182 2553
mp 2963 2553 2553
intro 3184
intro 3185
mp 2965 3183 3186
intro 3187
dne 3188
imp 2822 1409
imp 2931 1409
imp 1351 2840
all 3192
all 3193
imp 3194 1371
imp 3195 89
imp 3196 89
imp 265 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 2934
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 2943
imp 3211 89
imp 3212 89
imp 3191 3213
imp 3214 89
imp 3215 89
imp 3190 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3008 1568
= 794 0
imp 3223 1568
= 184 1309
imp 3225 89
all 3226
imp 3227 89
imp 3228 3026
all 3229
all 3230
s 794
* 3232 5
s 3233
= 769 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 127
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3231 3248
imp 3249 89
imp 3250 89
imp 265 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
= 64 827
imp 3260 89
imp 3259 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3223 89
imp 3267 3055
imp 3049 3268
imp 3269 89
imp 3266 3270
imp 3271 89
imp 3272 89
imp 3224 3273
imp 3274 89
imp 3275 89
imp 3222 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3223 940
imp 3040 3261
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 3270
imp 3288 89
imp 3289 89
imp 3282 3290
imp 3291 89
imp 3292 89
imp 3009 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
= 127 1
imp 3298 3299
imp 3281 3300
imp 3090 942
= 827 0
imp 3303 942
imp 1256 3108
all 3305
all 3306
imp 3307 1426
imp 3308 89
imp 3309 89
imp 265 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 64 1309
imp 3319 89
imp 3318 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3303 89
imp 3326 3137
imp 3131 3327
imp 3328 89
imp 3325 3329
imp 3330 89
imp 3331 89
imp 3304 3332
imp 3333 89
imp 3334 89
imp 3302 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3303 940
imp 3122 3320
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 3329
imp 3347 89
imp 3348 89
imp 3341 3349
imp 3350 89
imp 3351 89
imp 3091 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 119
imp 3340 3358
all 3359
+ 2579 1
= 3361 51
imp 3362 89
all 3363
imp 3364 89
imp 3365 942
v n18
* 5 3367
s 3368
+ 3369 1
= 3370 291
imp 3371 89
all 3372
imp 3373 89
+ 296 3368
= 142 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 284 3382
imp 1256 3383
all 3384
all 3385
imp 3386 1426
imp 3387 89
imp 3388 89
imp 265 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 1679
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
= 250 2579
imp 3403 89
all 3404
imp 3405 89
* 2579 1
= 3407 5
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 1446 3412
imp 3406 3413
imp 3414 89
imp 3402 3415
imp 3416 89
imp 3417 89
imp 1410 3418
imp 3419 89
imp 3420 89
imp 3366 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3365 940
imp 947 3383
all 3428
all 3429
imp 3430 982
imp 3431 89
imp 3432 89
imp 265 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 1679
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 3415
imp 3447 89
imp 3448 89
imp 1699 3449
imp 3450 89
imp 3451 89
imp 3427 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 119
imp 3426 3458
all 3459
all 3460
spec 1720 794 2553
spec 3461 621 3462
spec 3360 17 3463
spec 3301 1 3464
mp 3221 3465 2553
mp 2954 3466 2553
+ 621 285
s 3468
+ 3469 1
= 3470 3468
imp 3471 89
all 3472
imp 3473 89
+ 285 142
spec 196 3475 2553
= 25 3468
imp 3477 89
all 3478
imp 3479 89
= 3470 17
imp 3481 89
all 3482
imp 3483 89
+ 2314 1
= 3485 127
imp 3486 89
all 3487
imp 3488 89
= 3485 5
imp 3490 89
all 3491
imp 3492 89
imp 136 3493
imp 3489 3494
+ 794 628
s 3496
+ 3497 1
= 3498 17
imp 3499 89
all 3500
imp 3501 89
= 3498 5
imp 3503 89
all 3504
imp 3505 89
imp 123 3506
imp 3502 3507
all 3508
s 3475
spec 140 3510 2553
spec 3509 5 3511
spec 3495 3475 3512
+ 3475 51
+ 3468 51
= 3515 1
+ 142 285
+ 51 3517
= 1 3469
= 3469 1
+ 3517 51
+ 285 621
+ 3522 51
= 3523 1
+ 51 285
+ 142 3525
+ 285 328
+ 51 1403
= 3527 3528
+ 621 8
+ 5 1562
= 3530 3531
all 3532
spec 34 142 2553
spec 3533 51 3534
spec 3529 285 3535
+ 142 2481
+ 285 2513
= 3538 1403
+ 1 621
= 1562 3540
spec 15 285 2553
spec 3541 51 3542
refl 3537
law 3544
subst 3539 2481 3525 3543 3545
+ 3522 1
+ 285 1562
= 3547 3548
+ 621 5
+ 3550 1
= 3551 3530
all 3552
spec 23 142 2553
spec 3553 285 3554
spec 3549 51 3555
subst 3524 3537 3526 3546 3556
subst 3524 3526 3518 3536 3557
s 3517
= 1 3523
+ 3517 0
s 3561
+ 3522 0
s 3563
= 3564 208
add0 3517
law 3566
refl 3562
law 3568
subst 3565 3561 3517 3567 3569
addS 3517 0
law 3571
subst 3524 3562 3559 3570 3572
refl 3521
law 3574
subst 3560 3521 3559 3573 3575
= 3469 208
spec 3541 142 3542
refl 3510
law 3579
subst 3577 3475 3517 3578 3580
subst 3520 3559 3521 3576 3581
subst 3520 3521 3518 3558 3582
subst 3519 3510 3518 3583 3580
+ 1 51
= 3515 3585
refl 3514
law 3587
subst 3586 3475 3517 3578 3588
subst 3516 3521 3518 3558 3589
subst 3516 3518 3510 3584 3590
imp 2822 942
= 2793 0
imp 3593 942
imp 1256 2840
all 3595
all 3596
imp 3597 1426
imp 3598 89
imp 3599 89
imp 265 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
* 827 794
= 64 3609
imp 3610 89
imp 3608 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3593 89
imp 3617 2869
imp 2863 3618
imp 3619 89
imp 3616 3620
imp 3621 89
imp 3622 89
imp 3594 3623
imp 3624 89
imp 3625 89
imp 3592 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
= 3609 0
imp 3632 940
* 1309 827
= 64 3634
imp 3635 89
imp 3040 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3632 89
imp 3642 3055
imp 3049 3643
imp 3644 89
imp 3641 3645
imp 3646 89
imp 3647 89
imp 3633 3648
imp 3649 89
imp 3650 89
imp 3009 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
+ 2313 51
+ 3657 1
= 3658 5
imp 3659 89
all 3660
imp 3661 89
imp 3656 3662
+ 1570 1309
+ 3664 51
= 184 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 2703
all 3670
all 3671
+ 2305 51
s 3673
* 3674 5
s 3675
= 769 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 127
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 89
imp 3672 3690
imp 3691 89
imp 3692 89
imp 265 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 59 3609
imp 3702 89
all 3703
imp 3704 89
imp 3701 3705
all 3706
all 3663
imp 3707 3708
imp 3708 3707
imp 3710 89
imp 3709 3711
+ 2207 1570
+ 3713 51
= 184 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 2840
all 3719
all 3720
+ 1309 827
+ 3722 51
s 3723
* 3724 5
s 3725
= 769 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 127
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 3721 3740
imp 3741 89
imp 3742 89
imp 265 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 397
all 3752
+ 3496 51
+ 3754 1
= 3755 5
imp 3756 89
all 3757
imp 3758 89
imp 3151 3759
all 3760
imp 3753 3761
imp 3761 3753
imp 3763 89
imp 3762 3764
imp 3765 89
imp 207 3766
imp 2863 3767
imp 3040 397
all 3769
imp 3441 995
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 1005 3412
imp 3406 3776
imp 3777 89
imp 3775 3778
imp 3779 89
imp 3780 89
imp 943 3781
imp 3782 89
imp 3783 89
imp 3427 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 136
all 3790
imp 3770 3791
imp 3791 3770
imp 3793 89
imp 3792 3794
imp 3795 89
imp 207 3796
imp 3049 3797
all 3798
spec 1517 794 2553
spec 3799 3514 3800
spec 3768 2790 3801
= 59 1309
imp 3803 89
all 3804
imp 3805 89
= 1 827
imp 2168 3807
imp 3806 3808
all 3809
imp 3810 89
imp 2726 3811
mp 2726 2553 2553
intro 3813
intro 3814
mp 3812 2553 3815
intro 3816
dne 3817
mp 2726 3802 3818
= 0 2790
= 328 2793
imp 3821 89
all 3822
imp 3823 89
= 0 1
imp 3825 89
imp 361 3826
spec 204 0 2553
spec 3827 2790 3828
= 328 628
imp 3830 89
all 3831
imp 3832 89
= 328 794
imp 3834 89
all 3835
imp 3836 89
= 328 827
imp 3838 89
all 3839
imp 3840 89
* 827 5
= 328 3842
imp 3843 89
all 3844
imp 3845 89
imp 361 3846
imp 3841 3847
spec 368 628 2553
spec 3848 621 3849
= 0 628
imp 3851 89
= 2 794
imp 3853 89
all 3854
imp 3855 89
imp 3826 361
imp 112 3857
spec 225 0 2553
spec 3858 628 3859
spec 112 628 2553
mp 3856 3860 3861
refl 0
law 3863
subst 206 0 628 2553 3864
mp 2931 2553 3865
intro 3866
mp 3852 3862 3867
mp 3837 3850 3868
= 0 621
imp 3870 89
= 2 628
imp 3872 89
all 3873
imp 3874 89
spec 3858 621 3859
spec 112 621 2553
mp 3875 3876 3877
= 621 0
subst 206 0 621 2553 3864
mp 3879 2553 3880
intro 3881
mp 3871 3878 3882
mp 3833 3869 3883
mp 3824 3829 3884
= 1 2793
refl 2790
law 3887
subst 3886 2790 0 2553 3888
mp 3820 3885 3889
intro 3890
mp 2801 3819 3891
mp 3709 2553 2553
intro 3893
intro 3894
mp 3712 3892 3895
intro 3896
dne 3897
mp 3707 3898 2553
spec 3663 5 3899
mp 3631 3900 2553
subst 393 3514 3510 3591 3901
mp 3484 3513 3902
= 8 2313
imp 3904 89
all 3905
imp 3906 89
imp 2822 1568
imp 3228 2840
all 3909
all 3910
imp 3911 3248
imp 3912 89
imp 3913 89
imp 265 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 3261
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3267 2869
imp 2863 3928
imp 3929 89
imp 3927 3930
imp 3931 89
imp 3932 89
imp 3224 3933
imp 3934 89
imp 3935 89
imp 3908 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3008 1409
imp 3632 1409
imp 1351 3026
all 3944
all 3945
imp 3946 1371
imp 3947 89
imp 3948 89
imp 265 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 3636
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 3645
imp 3963 89
imp 3964 89
imp 3943 3965
imp 3966 89
imp 3967 89
imp 3942 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3008 2198
imp 3303 2198
= 184 1570
imp 3976 89
all 3977
imp 3978 89
imp 3979 3026
all 3980
all 3981
s 827
* 3983 5
s 3984
= 769 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 127
= 17 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
imp 3998 89
imp 3982 3999
imp 4000 89
imp 4001 89
imp 265 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 3320
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3326 3055
imp 3049 4016
imp 4017 89
imp 4015 4018
imp 4019 89
imp 4020 89
imp 3975 4021
imp 4022 89
imp 4023 89
imp 3974 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
= 17 143
imp 3298 4030
imp 4029 4031
imp 3973 4032
imp 3090 1568
= 3634 0
imp 4035 1568
imp 3228 3108
all 4037
all 4038
imp 4039 3248
imp 4040 89
imp 4041 89
imp 265 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
* 1570 1309
= 64 4051
imp 4052 89
imp 4050 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4035 89
imp 4059 3137
imp 3131 4060
imp 4061 89
imp 4058 4062
imp 4063 89
imp 4064 89
imp 4036 4065
imp 4066 89
imp 4067 89
imp 4034 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
= 1309 0
imp 4074 942
= 64 1570
imp 4076 89
imp 3318 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4074 89
imp 4083 3137
imp 3131 4084
imp 4085 89
imp 4082 4086
imp 4087 89
imp 4088 89
imp 4075 4089
imp 4090 89
imp 4091 89
imp 3302 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
= 127 8
imp 3357 4098
imp 4097 4099
imp 4073 4100
all 4101
imp 3365 1409
= 4051 0
imp 4104 1409
imp 1351 3383
all 4106
all 4107
imp 4108 1371
imp 4109 89
imp 4110 89
imp 265 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
* 2207 1570
= 64 4120
imp 4121 89
imp 4119 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4104 89
imp 4128 3412
imp 3406 4129
imp 4130 89
imp 4127 4131
imp 4132 89
imp 4133 89
imp 4105 4134
imp 4135 89
imp 4136 89
imp 4103 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 1570 0
imp 4143 942
= 64 2207
imp 4145 89
imp 3397 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4143 89
imp 4152 3412
imp 3406 4153
imp 4154 89
imp 4151 4155
imp 4156 89
imp 4157 89
imp 4144 4158
imp 4159 89
imp 4160 89
imp 3366 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4074 940
imp 3441 4077
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4083 3412
imp 3406 4173
imp 4174 89
imp 4172 4175
imp 4176 89
imp 4177 89
imp 4167 4178
imp 4179 89
imp 4180 89
imp 3427 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 2456
imp 4166 4187
imp 4142 4188
all 4189
all 4190
imp 3879 89
imp 3812 89
= 59 1570
imp 4194 89
all 4195
imp 4196 89
= 1 1309
imp 2168 4198
imp 4197 4199
all 4200
imp 4201 89
imp 2863 4202
imp 4203 89
+ 2687 1
= 4205 51
imp 4206 89
all 4207
imp 4208 89
imp 4209 1409
* 2207 142
= 4211 0
imp 4212 1409
v n19
* 5 4214
s 4215
+ 4216 1
= 4217 291
imp 4218 89
all 4219
imp 4220 89
+ 296 4215
= 142 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
imp 284 4229
imp 1351 4230
all 4231
all 4232
imp 4233 1371
imp 4234 89
imp 4235 89
imp 265 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
* 2579 285
= 64 4245
imp 4246 89
imp 4244 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
= 250 2687
imp 4253 89
all 4254
imp 4255 89
imp 4212 89
* 2687 1
= 4258 5
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4257 4263
imp 4256 4264
imp 4265 89
imp 4252 4266
imp 4267 89
imp 4268 89
imp 4213 4269
imp 4270 89
imp 4271 89
imp 4210 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4209 942
= 2207 0
imp 4279 942
imp 1256 4230
all 4281
all 4282
imp 4283 1426
imp 4284 89
imp 4285 89
imp 265 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
= 64 2579
imp 4295 89
imp 4294 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4279 89
imp 4302 4263
imp 4256 4303
imp 4304 89
imp 4301 4305
imp 4306 89
imp 4307 89
imp 4280 4308
imp 4309 89
imp 4310 89
imp 4278 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4209 940
imp 947 4230
all 4318
all 4319
imp 4320 982
imp 4321 89
imp 4322 89
imp 265 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 1647
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 1612 4263
imp 4256 4337
imp 4338 89
imp 4336 4339
imp 4340 89
imp 4341 89
imp 1631 4342
imp 4343 89
imp 4344 89
imp 4317 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 2456
imp 4316 4351
imp 4277 4352
all 4353
all 4354
all 4355
imp 207 4356
imp 3267 4357
imp 4204 4358
= 59 2207
imp 4360 89
all 4361
imp 4362 89
= 1 1570
imp 2168 4364
imp 4363 4365
all 4366
imp 4367 89
imp 3049 4368
imp 4369 89
+ 2824 1
= 4371 51
imp 4372 89
all 4373
imp 4374 89
imp 4375 1409
v n20
* 5 4377
s 4378
+ 4379 1
= 4380 291
imp 4381 89
all 4382
imp 4383 89
+ 296 4378
= 142 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 284 4392
imp 1351 4393
all 4394
all 4395
imp 4396 1371
imp 4397 89
imp 4398 89
imp 265 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 2383
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
= 250 2824
imp 4413 89
all 4414
imp 4415 89
* 2824 1
= 4417 5
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 2351 4422
imp 4416 4423
imp 4424 89
imp 4412 4425
imp 4426 89
imp 4427 89
imp 2381 4428
imp 4429 89
imp 4430 89
imp 4376 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4375 942
imp 1256 4393
all 4438
all 4439
imp 4440 1426
imp 4441 89
imp 4442 89
imp 265 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 2405
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 2199 4422
imp 4416 4457
imp 4458 89
imp 4456 4459
imp 4460 89
imp 4461 89
imp 2403 4462
imp 4463 89
imp 4464 89
imp 4437 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4375 940
imp 947 4393
all 4472
all 4473
imp 4474 982
imp 4475 89
imp 4476 89
imp 265 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 1647
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 1612 4422
imp 4416 4491
imp 4492 89
imp 4490 4493
imp 4494 89
imp 4495 89
imp 1631 4496
imp 4497 89
imp 4498 89
imp 4471 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 2456
imp 4470 4505
imp 4436 4506
all 4507
all 4508
all 4509
imp 207 4510
imp 2380 4511
imp 4370 4512
all 4513
spec 2467 794 2553
spec 4514 628 4515
spec 4359 621 4516
mp 4193 4517 2553
mp 2940 4518 2553
mp 4192 4519 2553
spec 4191 5 4520
spec 4102 127 4521
spec 4033 17 4522
mp 3631 4523 2553
mp 3941 4524 2553
mp 3221 4525 2553
refl 5
law 4527
subst 1725 5 2299 4526 4528
= 128 285
imp 4530 89
all 4531
imp 4532 89
= 143 621
imp 4534 89
all 4535
imp 4536 89
= 1403 628
imp 4538 89
all 4539
imp 4540 89
+ 3475 1
+ 628 5
= 4542 4543
imp 4544 89
all 4545
imp 4546 89
imp 739 4547
imp 4541 4548
= 1562 794
imp 4550 89
all 4551
imp 4552 89
+ 621 17
+ 4554 1
+ 794 5
= 4555 4556
imp 4557 89
all 4558
imp 4559 89
imp 123 4560
imp 4553 4561
all 4562
= 2200 127
imp 4564 89
all 4565
imp 4566 89
+ 628 17
+ 4568 1
= 4569 150
imp 4570 89
all 4571
imp 4572 89
imp 123 4573
imp 4567 4574
all 4575
all 4576
spec 159 127 2553
spec 4577 285 4578
spec 4563 17 4579
spec 4549 142 4580
+ 893 1
= 4582 142
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
+ 1355 1
= 4588 5
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
= 8 628
imp 4594 89
all 4595
imp 4596 89
imp 4593 4597
spec 2471 285 2553
spec 4598 127 4599
+ 1570 51
= 184 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 2703
all 4606
all 4607
s 2889
* 4609 5
s 4610
= 769 4611
imp 4612 89
all 4613
imp 4614 89
* 1 4611
+ 4616 127
= 17 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4615 4622
imp 4623 89
imp 4624 89
imp 4608 4625
imp 4626 89
imp 4627 89
imp 265 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 3169
all 4637
imp 3040 3320
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 4018
imp 4644 89
imp 4645 89
imp 3341 4646
imp 4647 89
imp 4648 89
imp 3009 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
+ 2473 1
= 4655 5
imp 4656 89
all 4657
imp 4658 89
imp 4654 4659
all 4660
imp 4638 4661
imp 4661 4638
imp 4663 89
imp 4662 4664
+ 2207 51
= 184 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 2840
all 4671
all 4672
s 2966
* 4674 5
s 4675
= 769 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 127
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
imp 4689 89
imp 4673 4690
imp 4691 89
imp 4692 89
imp 265 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 397
all 4702
+ 2752 1
= 4704 5
imp 4705 89
all 4706
imp 4707 89
imp 3151 4708
all 4709
imp 4703 4710
imp 4710 4703
imp 4712 89
imp 4711 4713
imp 4714 89
imp 207 4715
imp 2863 4716
spec 3799 2481 3800
spec 4717 628 4718
mp 2726 4719 3818
mp 2940 4720 2553
mp 4663 2553 2553
intro 4722
intro 4723
mp 4665 4721 4724
intro 4725
dne 4726
imp 3090 3879
imp 4074 3879
= 184 2207
imp 4730 89
all 4731
imp 4732 89
imp 4733 3108
all 4734
all 4735
s 1309
* 4737 5
s 4738
= 769 4739
imp 4740 89
all 4741
imp 4742 89
* 1 4739
+ 4744 127
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4743 4750
imp 4751 89
imp 4752 89
imp 4736 4753
imp 4754 89
imp 4755 89
imp 265 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 4077
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 4086
imp 4770 89
imp 4771 89
imp 4729 4772
imp 4773 89
imp 4774 89
imp 4728 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 3122 4077
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 4086
imp 4786 89
imp 4787 89
imp 4167 4788
imp 4789 89
imp 4790 89
imp 3091 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
= 285 1
imp 4796 4797
imp 4780 4798
imp 4143 940
imp 3441 4146
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 4155
imp 4806 89
imp 4807 89
imp 4800 4808
imp 4809 89
imp 4810 89
imp 3427 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 119
imp 4166 4817
all 4818
imp 4294 1679
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 1446 4263
imp 4256 4825
imp 4826 89
imp 4824 4827
imp 4828 89
imp 4829 89
imp 1410 4830
imp 4831 89
imp 4832 89
imp 4278 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4331 1679
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 4827
imp 4844 89
imp 4845 89
imp 1699 4846
imp 4847 89
imp 4848 89
imp 4317 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 119
imp 4838 4855
all 4856
all 4857
spec 1720 827 2553
spec 4858 794 4859
spec 4819 142 4860
spec 4799 1 4861
mp 4029 4862 2553
mp 4654 4863 2553
= 8 621
imp 4865 89
all 4866
imp 4867 89
= 1355 1
+ 51 621
= 1 2473
+ 1 628
= 2200 4872
spec 15 621 2553
spec 4873 51 4874
refl 2513
law 4876
subst 4871 2513 4870 4875 4877
= 2473 1
+ 621 0
s 4880
+ 628 0
s 4882
= 4883 208
add0 621
law 4885
refl 4881
law 4887
subst 4884 4880 621 4886 4888
addS 621 0
law 4890
subst 4879 4881 893 4889 4891
subst 4871 2513 893 4892 4877
subst 4869 2513 4870 4875 4893
subst 4869 4870 2513 4878 4894
subst 4868 893 2513 4895 2553
subst 4708 142 1 4864 4896
intro 4897
gen 4898
mp 4661 4727 4899
mp 4638 2553 4900
intro 4901
mp 4587 4600 4902
mp 4537 4581 4903
= 769 667
imp 4905 89
all 4906
imp 4907 89
= 323 6
imp 4909 89
all 4910
imp 4911 89
imp 4912 739
spec 247 17 2553
spec 4913 142 4914
= 323 5
imp 4916 89
all 4917
imp 4918 89
= 2481 1
+ 51 142
= 1 667
= 667 1
+ 1 285
= 1403 4924
spec 15 142 2553
spec 4925 51 4926
= 1 2481
+ 142 0
s 4929
+ 285 0
s 4931
= 4932 208
add0 142
law 4934
refl 4930
law 4936
subst 4933 4929 142 4935 4937
addS 142 0
law 4939
subst 4920 4930 322 4938 4940
refl 2521
law 4942
subst 4928 2521 322 4941 4943
subst 4923 2521 4921 4927 4944
refl 322
law 4946
subst 4922 322 4921 4945 4947
subst 4920 4921 322 4948 4927
= 2955 127
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 3074 89
= 7 2513
imp 4956 89
all 4957
imp 4958 89
imp 4955 4959
spec 351 2521 2553
spec 4960 17 4961
mp 4954 4962 2553
subst 4919 2521 322 4949 4963
mp 4908 4915 4964
mp 4533 4904 4965
subst 3907 2299 5 4529 4966
mp 3480 3903 4967
mp 3474 3476 4968
intro 4969
dne 4970
subst 3074 17 1 3467 4971
intro 4972
gen 4973
mp 2961 3189 4974
mp 2930 2553 4975
intro 4976
gen 4977
mp 2817 2888 4978
intro 4979
dne 4980
mp 2789 2553 4981
intro 4982
gen 4983
mp 2680 2751 4984
intro 4985
dne 4986
mp 2659 2553 4987
intro 4988
gen 4989
mp 2572 2643 4990
intro 4991
dne 4992
intro 4993
mp 2552 2553 4994
intro 4995
= 1 142
refl 127
law 4998
subst 4997 127 0 2553 4999
* 1 0
= 5001 0
spec 100 0 2553
mul0 1
law 5004
mp 5002 5003 5005
intro 5006
subst 1039 0 127 5000 5007
intro 5008
gen 5009
intro 5010
mp 2552 2553 5011
intro 5012
mp 1005 4996 5013
intro 5014
dne 5015
mp 2552 2553 5016
intro 5017
= 1 285
refl 142
law 5020
subst 5019 142 0 2553 5021
subst 1039 0 142 5022 5007
intro 5023
gen 5024
mp 2511 2553 5025
intro 5026
dne 5027
intro 5028
mp 2552 2553 5029
intro 5030
mp 1446 5018 5031
intro 5032
dne 5033
intro 5034
intro 5035
intro 5036
intro 5037
gen 5038
gen 5039
gen 5040
gen 5041
gen 5042
intro 5043
imp 219 89
spec 351 1 2553
spec 350 5 5046
mp 5045 5047 2553
mp 201 2553 5048
intro 5049
dne 5050
intro 5051
gen 5052
gen 5053
mp 2472 5044 5054
intro 5055
= 127 18
imp 2577 942
imp 1256 2595
all 5059
all 5060
imp 5061 1426
imp 5062 89
imp 5063 89
imp 265 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 2405
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 2667
imp 5078 89
imp 5079 89
imp 2403 5080
imp 5081 89
imp 5082 89
imp 5058 5083
imp 5084 89
imp 5085 89
all 5086
= 142 2299
imp 2685 2198
imp 2791 2198
imp 3979 2703
all 5091
all 5092
imp 5093 3999
imp 5094 89
imp 5095 89
imp 265 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 2795
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 2804
imp 5110 89
imp 5111 89
imp 5090 5112
imp 5113 89
imp 5114 89
imp 5089 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 3593 940
imp 2854 3611
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 3620
imp 5127 89
imp 5128 89
imp 5121 5129
imp 5130 89
imp 5131 89
imp 2823 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
+ 142 127
= 1 5138
imp 5137 5139
imp 2577 2300
= 2343 0
imp 5142 2300
imp 2309 2595
all 5144
all 5145
imp 5146 2330
imp 5147 89
imp 5148 89
imp 265 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
= 2342 2790
imp 5158 89
imp 5157 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5142 89
= 2619 69
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5165 5170
imp 2618 5171
imp 5172 89
imp 5164 5173
imp 5174 89
imp 5175 89
imp 5143 5176
imp 5177 89
imp 5178 89
imp 5141 5179
imp 5180 89
= 5138 0
imp 2685 5182
imp 2791 5182
= 184 3722
imp 5185 89
all 5186
imp 5187 89
imp 5188 2703
all 5189
all 5190
* 3497 5
s 5192
= 769 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 127
= 17 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
imp 5206 89
imp 5191 5207
imp 5208 89
imp 5209 89
imp 265 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 2795
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 2804
imp 5224 89
imp 5225 89
imp 5184 5226
imp 5227 89
imp 5228 89
imp 5183 5229
imp 5230 89
= 1 3475
imp 3656 5232
all 5233
imp 5231 5234
imp 4035 940
imp 3122 4053
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 4062
imp 5242 89
imp 5243 89
imp 5236 5244
imp 5245 89
imp 5246 89
imp 3091 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 1725
all 5253
imp 5134 5254
all 5255
imp 3441 1647
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 1612 3412
imp 3406 5262
imp 5263 89
imp 5261 5264
imp 5265 89
imp 5266 89
imp 1631 5267
imp 5268 89
imp 5269 89
imp 3427 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 1725
all 5276
imp 3066 5277
all 5278
all 5279
spec 1731 628 2553
spec 5280 2343 5281
spec 5256 2299 5282
spec 5235 59 5283
imp 2577 1409
imp 3879 1409
imp 1351 2595
all 5287
all 5288
imp 5289 1371
imp 5290 89
imp 5291 89
imp 265 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 1438 628
imp 5301 89
imp 5300 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
= 2619 17
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 4192 5312
imp 2618 5313
imp 5314 89
imp 5307 5315
imp 5316 89
imp 5317 89
imp 5286 5318
imp 5319 89
imp 5320 89
imp 5285 5321
imp 5322 89
imp 3175 89
imp 2685 1568
imp 2931 1568
imp 3228 2703
all 5327
all 5328
imp 5329 3248
imp 5330 89
imp 5331 89
imp 265 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
= 1150 794
imp 5341 89
imp 5340 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
= 2727 127
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 2940 5352
imp 2726 5353
imp 5354 89
imp 5347 5355
imp 5356 89
imp 5357 89
imp 5326 5358
imp 5359 89
imp 5360 89
imp 5325 5361
imp 5362 89
imp 2685 1409
imp 1351 2703
all 5365
all 5366
imp 5367 1371
imp 5368 89
imp 5369 89
imp 265 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
= 64 628
imp 5379 89
imp 5378 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 4192 2732
imp 2726 5386
imp 5387 89
imp 5385 5388
imp 5389 89
imp 5390 89
imp 5286 5391
imp 5392 89
imp 5393 89
imp 5364 5394
imp 5395 89
* 1 163
= 5397 2793
imp 5398 89
imp 5218 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 2727 163
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 2801 5409
imp 2726 5410
imp 5411 89
imp 5404 5412
imp 5413 89
imp 5414 89
imp 5184 5415
imp 5416 89
imp 5417 89
imp 5183 5418
imp 5419 89
imp 5396 5420
imp 5363 5421
imp 4192 5422
imp 2940 5423
imp 4193 5424
imp 2822 2198
imp 3223 2198
imp 3979 2840
all 5428
all 5429
imp 5430 3999
imp 5431 89
imp 5432 89
imp 265 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
= 1438 827
imp 5442 89
imp 5441 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
= 2864 17
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 3267 5453
imp 2863 5454
imp 5455 89
imp 5448 5456
imp 5457 89
imp 5458 89
imp 5427 5459
imp 5460 89
imp 5461 89
imp 5426 5462
imp 5463 89
imp 3922 2934
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 2943
imp 5470 89
imp 5471 89
imp 5326 5472
imp 5473 89
imp 5474 89
imp 3908 5475
imp 5476 89
= 3475 0
imp 2822 5478
imp 3593 5478
= 184 3664
imp 5481 89
all 5482
imp 5483 89
imp 5484 2840
all 5485
all 5486
s 2305
* 5488 5
s 5489
= 769 5490
imp 5491 89
all 5492
imp 5493 89
* 1 5490
+ 5495 127
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5494 5501
imp 5502 89
imp 5503 89
imp 5487 5504
imp 5505 89
imp 5506 89
imp 265 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
= 2342 3609
imp 5516 89
imp 5515 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
= 2864 69
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 3617 5527
imp 2863 5528
imp 5529 89
imp 5522 5530
imp 5531 89
imp 5532 89
imp 5480 5533
imp 5534 89
imp 5535 89
imp 5479 5536
imp 5537 89
imp 5477 5538
imp 5464 5539
imp 2940 5540
imp 3267 5541
imp 4204 5542
all 5543
imp 3008 3879
imp 3303 3879
imp 4733 3026
all 5547
all 5548
imp 5549 4753
imp 5550 89
imp 5551 89
imp 265 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
= 1438 1309
imp 5561 89
imp 5560 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
= 3050 17
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 3326 5572
imp 3049 5573
imp 5574 89
imp 5567 5575
imp 5576 89
imp 5577 89
imp 5546 5578
imp 5579 89
imp 5580 89
imp 5545 5581
imp 5582 89
imp 3008 942
imp 3223 942
imp 1256 3026
all 5586
all 5587
imp 5588 1426
imp 5589 89
imp 5590 89
imp 265 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 3261
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 3270
imp 5605 89
imp 5606 89
imp 5585 5607
imp 5608 89
imp 5609 89
imp 5584 5610
imp 5611 89
= 4554 0
imp 3008 5613
imp 3632 5613
+ 2207 794
= 184 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 3026
all 5621
all 5622
+ 1309 621
s 5624
* 5625 5
s 5626
= 769 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 127
= 17 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
imp 5640 89
imp 5623 5641
imp 5642 89
imp 5643 89
imp 265 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
= 2342 3634
imp 5653 89
imp 5652 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
= 3050 69
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 3642 5664
imp 3049 5665
imp 5666 89
imp 5659 5667
imp 5668 89
imp 5669 89
imp 5615 5670
imp 5671 89
imp 5672 89
imp 5614 5673
imp 5674 89
imp 5612 5675
imp 5583 5676
imp 3267 5677
imp 3326 5678
imp 4370 5679
all 5680
all 5681
= 59 2579
imp 5683 89
all 5684
imp 5685 89
= 1 2207
imp 2168 5687
imp 5686 5688
all 5689
imp 5690 89
imp 3131 5691
imp 5692 89
imp 3090 1409
imp 4074 1409
imp 1351 3108
all 5696
all 5697
imp 5698 1371
imp 5699 89
imp 5700 89
imp 265 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
= 1438 1570
imp 5710 89
imp 5709 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
= 3132 17
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 4083 5721
imp 3131 5722
imp 5723 89
imp 5716 5724
imp 5725 89
imp 5726 89
imp 5695 5727
imp 5728 89
imp 5729 89
imp 5694 5730
imp 5731 89
imp 3090 2300
imp 4035 2300
imp 2309 3108
all 5735
all 5736
imp 5737 2330
imp 5738 89
imp 5739 89
imp 265 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
= 2342 4051
imp 5749 89
imp 5748 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
= 3132 69
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 4059 5760
imp 3131 5761
imp 5762 89
imp 5755 5763
imp 5764 89
imp 5765 89
imp 5734 5766
imp 5767 89
imp 5768 89
imp 5733 5769
imp 5770 89
imp 3337 5771
imp 5732 5772
imp 3326 5773
imp 4083 5774
imp 5693 5775
all 5776
all 5777
all 5778
= 59 2687
imp 5780 89
all 5781
imp 5782 89
= 1 2579
imp 2168 5784
imp 5783 5785
all 5786
imp 5787 89
imp 3406 5788
imp 5789 89
imp 4143 1409
= 1438 2207
imp 5792 89
imp 4119 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
= 3407 17
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 4152 5803
imp 3406 5804
imp 5805 89
imp 5798 5806
imp 5807 89
imp 5808 89
imp 5791 5809
imp 5810 89
imp 5811 89
imp 4103 5812
imp 5813 89
imp 3397 1647
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 5264
imp 5820 89
imp 5821 89
imp 2263 5822
imp 5823 89
imp 5824 89
imp 3366 5825
imp 5826 89
imp 3365 2300
* 1570 142
= 5829 0
imp 5830 2300
imp 2309 3383
all 5832
all 5833
imp 5834 2330
imp 5835 89
imp 5836 89
imp 265 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
* 2207 285
= 2342 5846
imp 5847 89
imp 5845 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5830 89
= 3407 69
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5854 5859
imp 3406 5860
imp 5861 89
imp 5853 5862
imp 5863 89
imp 5864 89
imp 5831 5865
imp 5866 89
imp 5867 89
imp 5828 5868
imp 5869 89
imp 5827 5870
imp 5814 5871
imp 1612 5872
imp 4152 5873
imp 5790 5874
all 5875
all 5876
all 5877
all 5878
= 59 2824
imp 5880 89
all 5881
imp 5882 89
= 1 2687
imp 2168 5884
imp 5883 5885
all 5886
imp 5887 89
imp 4256 5888
imp 5889 89
imp 4244 2239
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
= 4258 17
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 2199 5900
imp 4256 5901
imp 5902 89
imp 5895 5903
imp 5904 89
imp 5905 89
imp 2206 5906
imp 5907 89
imp 5908 89
imp 4210 5909
imp 5910 89
imp 4294 1647
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 4339
imp 5917 89
imp 5918 89
imp 2263 5919
imp 5920 89
imp 5921 89
imp 4278 5922
imp 5923 89
imp 4209 2300
imp 2309 4230
all 5926
all 5927
imp 5928 2330
imp 5929 89
imp 5930 89
imp 265 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 2345
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
= 4258 69
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 2351 5949
imp 4256 5950
imp 5951 89
imp 5944 5952
imp 5953 89
imp 5954 89
imp 2304 5955
imp 5956 89
imp 5957 89
imp 5925 5958
imp 5959 89
imp 5924 5960
imp 5911 5961
imp 1612 5962
imp 2199 5963
imp 5890 5964
all 5965
all 5966
all 5967
all 5968
all 5969
spec 2378 628 2553
spec 5970 621 5971
spec 5879 285 5972
spec 5779 127 5973
spec 5682 17 5974
spec 5544 5 5975
spec 5425 1 5976
mp 5324 5977 2553
mp 4192 5978 2553
mp 2199 5979 2553
mp 5323 5980 2553
mp 5085 5981 2553
mp 5181 5284 5982
spec 5140 142 5983
mp 5120 5984 2553
mp 5088 2553 5985
intro 5986
gen 5987
mp 5087 2553 5988
intro 5989
dne 5990
mp 5057 2553 5991
intro 5992
gen 5993
mp 2423 2553 5994
intro 5995
dne 5996
intro 5997
intro 5998
intro 5999
gen 6000
gen 6001
gen 6002
intro 6003
intro 6004
intro 6005
gen 6006
gen 6007
gen 6008
mp 2468 5056 6009
intro 6010
imp 2577 5182
imp 5142 5182
imp 5188 2595
all 6014
all 6015
imp 6016 5207
imp 6017 89
imp 6018 89
imp 265 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
* 1 462
= 6028 2790
imp 6029 89
imp 6027 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
= 2619 462
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 5165 6040
imp 2618 6041
imp 6042 89
imp 6035 6043
imp 6044 89
imp 6045 89
imp 6013 6046
imp 6047 89
imp 6048 89
imp 6012 6049
imp 6050 89
imp 5300 2239
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 2199 5312
imp 2618 6057
imp 6058 89
imp 6056 6059
imp 6060 89
imp 6061 89
imp 2206 6062
imp 6063 89
imp 6064 89
imp 5285 6065
imp 6066 89
imp 2685 5478
imp 2791 5478
imp 5484 2703
all 6070
all 6071
imp 6072 5504
imp 6073 89
imp 6074 89
imp 265 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
* 1 1973
= 6084 2793
imp 6085 89
imp 6083 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
= 2727 1973
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 2801 6096
imp 2726 6097
imp 6098 89
imp 6091 6099
imp 6100 89
imp 6101 89
imp 6069 6102
imp 6103 89
imp 6104 89
imp 6068 6105
imp 6106 89
= 250 51
imp 6108 89
all 6109
imp 6110 89
spec 196 51 2553
= 2818 5
imp 6113 89
all 6114
imp 6115 89
= 250 5
imp 6117 89
all 6118
imp 6119 89
imp 6116 6120
imp 2863 6121
= 250 17
imp 6123 89
all 6124
imp 6125 89
imp 123 6120
imp 6126 6127
all 6128
spec 140 249 2553
spec 6129 794 6130
spec 6122 51 6131
mp 2726 6132 3818
mp 2685 6133 2553
mp 6111 6112 6134
intro 6135
dne 6136
intro 6137
mp 6068 2553 6138
mp 2791 3891 2553
intro 6140
dne 6141
intro 6142
mp 6069 2553 6143
s 1973
+ 6145 1
= 6146 5193
imp 6147 89
all 6148
imp 6149 89
+ 5198 1973
= 17 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 6158 89
imp 6016 6159
imp 6160 89
imp 6161 89
imp 265 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
* 59 462
= 6171 2790
imp 6172 89
imp 6170 6173
imp 6174 89
spec 6089 59 2553
= 1216 5490
imp 6177 89
all 6178
imp 6179 89
+ 5495 1214
= 17 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6180 6186
imp 6187 89
imp 6188 89
imp 6072 6189
imp 6190 89
imp 6191 89
imp 265 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 5340 6200
imp 787 2840
all 6202
all 6203
imp 6204 881
imp 6205 89
imp 6206 89
imp 265 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
+ 2207 621
= 184 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 2840
all 6221
all 6222
* 621 127
s 6224
+ 6225 1
+ 1309 142
s 6227
* 6228 5
s 6229
= 6226 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 6224
= 17 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
imp 6243 89
imp 6223 6244
imp 6245 89
imp 6246 89
imp 265 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6215 6255
all 6256
imp 3228 2595
all 6258
all 6259
= 323 3234
imp 6261 89
all 6262
imp 6263 89
+ 3239 142
= 17 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6264 6270
imp 6271 89
imp 6272 89
imp 6260 6273
imp 6274 89
imp 6275 89
imp 265 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 787 3026
all 6285
all 6286
imp 6287 881
imp 6288 89
imp 6289 89
imp 265 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
+ 2579 621
= 184 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 3026
all 6304
all 6305
+ 1570 142
s 6307
* 6308 5
s 6309
= 1216 6310
imp 6311 89
all 6312
imp 6313 89
* 1 6310
+ 6315 1214
= 17 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6314 6321
imp 6322 89
imp 6323 89
imp 6306 6324
imp 6325 89
imp 6326 89
imp 265 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6298 6335
all 6336
all 6337
imp 5104 6338
imp 787 3108
all 6340
all 6341
imp 6342 881
imp 6343 89
imp 6344 89
imp 265 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 1210 3108
all 6354
all 6355
imp 6356 1234
imp 6357 89
imp 6358 89
imp 265 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6353 6367
all 6368
all 6369
imp 6215 6370
all 6371
spec 1251 794 2553
spec 6372 285 6373
spec 6339 5 6374
mp 6284 6375 2553
spec 6257 142 6376
spec 6201 1 6377
mp 5300 6378 2553
mp 6170 2553 6379
* 69 1973
= 6381 1
* 5 127
* 6383 1438
* 2096 6383
= 6385 1
* 628 1438
* 794 6383
= 6388 2619
refl 6387
law 6390
subst 6389 1438 621 2553 6391
* 1 6383
= 6385 6393
refl 6384
law 6395
subst 6394 6383 628 2553 6396
subst 6386 6387 2790 6392 6397
* 5 2101
* 1 6399
= 1 6385
* 1 2101
* 5 6402
* 127 142
* 5 6404
* 17 6405
= 6406 1
* 64 2101
* 5 17
* 6409 1
* 5 70
= 6410 6411
spec 86 1 2553
spec 85 5 6413
spec 6412 2101 6414
* 59 2101
* 69 6404
* 1 6404
= 6417 6418
= 70 1438
spec 66 5 2553
spec 6420 1 6421
refl 6416
law 6423
subst 6419 59 64 6422 6424
= 1 6417
* 163 1
* 127 59
= 6427 6428
all 6429
spec 86 5 2553
spec 6430 1 6431
spec 84 2101 6432
subst 6426 6416 6403 6433 6424
subst 6407 6416 6408 6425 6434
subst 6407 6408 6400 6415 6435
* 127 1438
* 5 6437
* 142 6383
* 17 6439
= 6440 70
= 6439 1
* 5 1973
= 6443 59
* 1 142
= 1006 6445
spec 66 127 2553
spec 6446 17 6447
refl 6028
law 6449
subst 6444 462 2101 6448 6450
* 1150 17
* 5 142
* 6453 1
* 5 1006
= 6454 6455
spec 85 127 6413
spec 6456 17 6457
* 370 17
* 1879 127
= 6460 1150
spec 6446 1 6447
refl 6459
law 6463
subst 6461 370 1150 6462 6464
= 1 6460
* 1879 1
* 142 59
= 6467 6468
* 1847 1
* 285 59
= 6470 6471
all 6472
spec 86 127 2553
spec 6473 1 6474
spec 6469 17 6475
subst 6466 6459 6437 6476 6464
subst 6442 6459 6452 6465 6477
subst 6442 6452 6028 6458 6478
subst 6442 6028 6402 6451 6479
refl 6438
law 6481
subst 6441 6437 6402 6480 6482
* 2096 1
* 17 1006
= 6484 6485
spec 6430 127 6431
spec 6486 1438 6487
subst 6386 6438 6403 6483 6488
subst 6386 6403 6400 6436 6489
subst 6401 6384 6400 6490 6396
* 64 462
* 6409 1973
= 6493 6410
refl 6492
law 6495
subst 6494 462 2101 6448 6496
= 6381 6084
refl 6171
law 6499
subst 6498 59 64 6422 6500
subst 6382 6492 6408 6497 6501
subst 6382 6408 6400 6415 6502
subst 6382 6400 6384 6491 6503
subst 6382 6384 2790 6398 6504
mp 6172 6380 6505
intro 6506
mp 6175 6176 6507
intro 6508
mp 6091 2553 6509
= 2727 142
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
= 2864 285
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
= 2864 1847
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 2869 6525
imp 6520 6526
imp 4204 6527
imp 3055 5664
imp 5572 6529
imp 4370 6530
all 6531
spec 2181 794 2553
spec 6532 127 6533
spec 6528 17 6534
mp 4193 6535 2553
imp 2931 2198
= 6445 794
imp 6538 89
imp 5104 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 2940 6515
imp 2726 6545
imp 6546 89
imp 6544 6547
imp 6548 89
imp 6549 89
imp 6537 6550
imp 6551 89
imp 6552 89
imp 5089 6553
imp 6554 89
imp 2822 3879
imp 3223 3879
imp 4733 2840
all 6558
all 6559
imp 6560 4753
imp 6561 89
imp 6562 89
imp 265 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 3261
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 3930
imp 6577 89
imp 6578 89
imp 6557 6579
imp 6580 89
imp 6581 89
imp 6556 6582
imp 6583 89
imp 6584 3929
imp 4651 4017
all 6586
imp 3148 3139
all 6588
all 6589
spec 1479 794 2553
spec 6590 628 6591
spec 6587 285 6592
spec 6585 127 6593
mp 6555 6594 2553
mp 2726 6595 3818
mp 2940 6596 2553
mp 6515 6536 6597
imp 3879 1568
= 1150 628
imp 6600 89
imp 5340 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 4192 5352
imp 2726 6607
imp 6608 89
imp 6606 6609
imp 6610 89
imp 6611 89
imp 6599 6612
imp 6613 89
imp 6614 89
imp 5325 6615
imp 6616 89
imp 5441 2934
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 2943
imp 6623 89
imp 6624 89
imp 6537 6625
imp 6626 89
imp 6627 89
imp 5426 6628
imp 6629 89
imp 6630 2942
imp 3295 3269
all 6632
spec 6590 621 6591
spec 6633 142 6634
spec 6631 17 6635
mp 6617 6636 2553
mp 2726 6637 3818
mp 4192 6638 2553
mp 5352 6598 6639
intro 6640
intro 6641
mp 6098 6510 6642
intro 6643
mp 6101 6144 6644
intro 6645
mp 6104 6139 6646
intro 6647
intro 6648
mp 2238 2553 2553
intro 6650
intro 6651
mp 6052 2553 6652
intro 6653
dne 6654
mp 2238 6649 6655
intro 6656
mp 5300 2553 2553
intro 6658
intro 6659
mp 6052 2553 6660
intro 6661
dne 6662
mp 5300 6657 6663
intro 6664
mp 6053 6665 2553
mp 6107 2553 6666
intro 6667
gen 6668
mp 6055 2553 6669
intro 6670
dne 6671
intro 6672
mp 6058 2553 2553
intro 6674
intro 6675
mp 6060 2553 6676
intro 6677
dne 6678
mp 6058 6673 6679
intro 6680
mp 6056 2553 2553
intro 6682
intro 6683
mp 6060 2553 6684
intro 6685
dne 6686
mp 6056 6681 6687
intro 6688
mp 6061 2553 2553
intro 6690
intro 6691
mp 6063 2553 6692
intro 6693
dne 6694
mp 6061 6689 6695
intro 6696
mp 2206 2553 2553
intro 6698
intro 6699
mp 6063 2553 6700
intro 6701
dne 6702
mp 2206 6697 6703
intro 6704
mp 6064 2553 2553
intro 6706
intro 6707
mp 6066 2553 6708
intro 6709
dne 6710
mp 6064 6705 6711
intro 6712
mp 5285 2553 2553
intro 6714
intro 6715
mp 6066 2553 6716
intro 6717
dne 6718
mp 5285 6713 6719
intro 6720
mp 6067 6721 2553
intro 6722
mp 2240 2553 6652
intro 6724
dne 6725
mp 2238 6723 6726
intro 6727
mp 2237 2553 2553
intro 6729
intro 6730
mp 2240 2553 6731
intro 6732
dne 6733
mp 2237 6728 6734
intro 6735
mp 2241 6736 2553
mp 6051 2553 6737
intro 6738
gen 6739
mp 2243 2553 6740
intro 6741
dne 6742
intro 6743
mp 2252 2553 2553
intro 6745
intro 6746
mp 2254 2553 6747
intro 6748
dne 6749
mp 2252 6744 6750
intro 6751
mp 2244 2553 2553
intro 6753
intro 6754
mp 2254 2553 6755
intro 6756
dne 6757
mp 2244 6752 6758
intro 6759
mp 2255 2553 2553
intro 6761
intro 6762
mp 2257 2553 6763
intro 6764
dne 6765
mp 2255 6760 6766
intro 6767
mp 2257 2553 6700
intro 6769
dne 6770
mp 2206 6768 6771
intro 6772
mp 2258 2553 2553
intro 6774
intro 6775
mp 2260 2553 6776
intro 6777
dne 6778
mp 2258 6773 6779
intro 6780
mp 2205 2553 2553
intro 6782
intro 6783
mp 2260 2553 6784
intro 6785
dne 6786
mp 2205 6781 6787
intro 6788
mp 2261 6789 2553
intro 6790
intro 6791
intro 6792
intro 6793
intro 6794
gen 6795
gen 6796
gen 6797
gen 6798
gen 6799
gen 6800
gen 6801
mp 2379 6011 6802
intro 6803
imp 378 1043
imp 1043 378
imp 6806 89
imp 6805 6807
imp 606 2140
all 6809
imp 481 1092
imp 397 6811
all 6812
= 59 161
imp 6814 89
all 6815
imp 6816 89
imp 6817 397
imp 397 6817
imp 6819 89
imp 6818 6820
imp 6821 89
imp 6813 6822
all 6823
spec 2166 5 2553
spec 6824 1 6825
spec 2164 17 6826
imp 2168 4997
imp 481 6828
all 6829
imp 6830 89
imp 1004 6831
mp 6830 2553 2553
intro 6833
intro 6834
mp 6832 2553 6835
intro 6836
dne 6837
spec 6829 1 6838
mp 606 6839 2553
mp 2168 6840 2553
subst 606 1 127 6841 2553
mp 1905 2553 6842
intro 6843
dne 6844
intro 6845
intro 6846
gen 6847
mp 6810 6827 6848
mp 6805 2553 2553
intro 6850
intro 6851
mp 6808 6849 6852
intro 6853
dne 6854
mp 378 6855 2553
mp 1043 2553 6856
intro 6857
intro 6858
intro 6859
intro 6860
gen 6861
gen 6862
gen 6863
mp 2182 6804 6864
intro 6865
imp 2105 397
imp 397 2105
imp 6868 89
imp 6867 6869
= 59 6404
imp 6871 89
all 6872
imp 6873 89
imp 6874 525
imp 525 6874
imp 6876 89
imp 6875 6877
imp 6878 89
imp 6813 6879
imp 6817 606
imp 606 6817
imp 6882 89
imp 6881 6883
imp 6884 89
imp 2142 6885
all 6886
spec 2154 5 2553
spec 6887 17 6888
spec 6880 1 6889
mp 2158 6890 2553
mp 6867 2553 2553
intro 6892
intro 6893
mp 6870 6891 6894
intro 6895
dne 6896
= 370 1150
spec 66 17 2553
spec 6898 5 6899
subst 1039 69 6409 6900 2553
mp 2105 6897 6901
intro 6902
mp 2159 2553 6903
= 1 462
refl 69
law 6906
subst 6905 69 6409 6900 6907
= 70 127
imp 6909 89
all 6910
imp 6911 89
= 70 163
imp 6913 89
all 6914
imp 6915 89
imp 6912 6916
spec 381 1 2553
spec 380 5 6918
spec 6917 17 6919
mp 397 6920 2553
subst 1039 6409 69 6908 6921
intro 6922
mp 2160 6904 6923
intro 6924
intro 6925
gen 6926
gen 6927
gen 6928
mp 2167 6866 6929
intro 6930
* 17 51
spec 53 17 2553
= 59 163
imp 6934 89
all 6935
imp 6936 89
imp 525 2127
imp 397 6938
all 6939
imp 6940 89
imp 2123 6941
imp 6942 89
imp 6943 89
imp 97 6944
imp 6945 89
= 55 127
imp 6947 89
all 6948
imp 6949 89
imp 606 2127
imp 525 6951
all 6952
imp 6953 89
imp 6950 6954
imp 6955 89
imp 6956 89
imp 2123 6957
imp 6958 89
= 59 1973
imp 6960 89
all 6961
imp 6962 89
* 142 51
= 59 6964
imp 6965 89
all 6966
imp 6967 89
imp 6963 6968
imp 6817 6969
imp 6959 6970
= 55 142
imp 6972 89
all 6973
imp 6974 89
imp 481 2127
imp 606 6976
all 6977
imp 6978 89
imp 6975 6979
imp 6980 89
imp 6981 89
imp 6950 6982
imp 6983 89
= 59 6932
imp 6985 89
all 6986
imp 6987 89
imp 2100 6988
imp 2105 6989
imp 6984 6990
all 6991
imp 2081 606
imp 481 6993
all 6994
imp 6995 89
imp 2073 6996
imp 6997 89
imp 6998 89
imp 2077 6999
imp 7000 89
imp 2095 2105
imp 2100 7002
imp 7001 7003
all 7004
all 7005
spec 2112 1 2553
spec 2111 5 7007
spec 7006 51 7008
spec 6992 17 7009
spec 6971 1 7010
spec 2138 1 2553
spec 2137 5 7012
mp 2142 7013 2553
mp 6946 7011 7014
= 1438 70
spec 6935 17 2553
= 1 163
spec 6898 1 6899
refl 70
law 7020
subst 7018 70 1438 7019 7021
mp 7016 7017 7022
intro 7023
mp 6937 7015 7024
mp 2146 7025 2553
subst 1039 6932 17 6933 7026
intro 7027
mp 2147 2553 7028
= 70 142
imp 7030 89
all 7031
imp 7032 89
= 70 1879
imp 7034 89
all 7035
imp 7036 89
imp 7033 7037
spec 380 17 6918
spec 7038 5 7039
mp 525 7040 2553
intro 7041
mp 2148 7029 7042
intro 7043
intro 7044
gen 7045
gen 7046
gen 7047
mp 2155 6931 7048
intro 7049
spec 97 5 2553
mp 2123 2553 7051
spec 97 1 2553
mp 97 2553 7053
spec 2115 1 2553
spec 2114 51 7055
spec 6809 1 2553
mp 525 7057 2553
mp 397 7058 2553
mp 1092 7056 7059
intro 7060
intro 7061
gen 7062
mp 2130 7054 7063
intro 7064
mp 2133 7052 7065
intro 7066
intro 7067
gen 7068
gen 7069
mp 2139 7050 7070
intro 7071
spec 92 5 2553
subst 1043 5 1 2553 7073
intro 7074
gen 7075
gen 7076
mp 2116 7072 7077
intro 7078
* 127 621
= 59 7080
imp 7081 89
all 7082
imp 7083 89
= 59 901
imp 7085 89
all 7086
imp 7087 89
* 142 628
= 59 7089
imp 7090 89
all 7091
imp 7092 89
* 142 621
= 59 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 397
imp 7093 7099
all 7100
imp 7101 89
imp 7088 7102
imp 7103 89
imp 7104 89
imp 7084 7105
imp 7106 89
imp 7107 89
all 7108
* 285 794
= 59 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 1799
all 7115
imp 7116 89
imp 397 7117
imp 7118 89
imp 7119 89
imp 7093 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
spec 2064 6453 2553
spec 7125 6383 7126
= 70 6404
imp 7128 89
all 7129
imp 7130 89
= 370 901
imp 7132 89
all 7133
imp 7134 89
= 370 7080
imp 7136 89
all 7137
imp 7138 89
mp 7104 2553 2553
intro 7140
intro 7141
mp 7106 2553 7142
intro 7143
dne 7144
mp 7101 2553 2553
intro 7146
intro 7147
mp 7103 7145 7148
intro 7149
dne 7150
spec 7100 17 7151
= 2091 2091
spec 7137 285 2553
refl 2091
law 7155
mp 7153 7154 7156
intro 7157
mp 7139 7152 7158
= 2096 2096
spec 7133 142 2553
refl 2096
law 7162
mp 7160 7161 7163
intro 7164
mp 7135 7159 7165
* 142 285
= 370 7167
imp 7168 89
all 7169
imp 7170 89
= 70 7167
imp 7172 89
all 7173
imp 7174 89
imp 1043 1010
imp 1905 7176
imp 1039 1346
imp 1450 7178
all 7179
spec 1047 17 2553
spec 7180 5 7181
spec 7177 6404 7182
= 370 7094
imp 7184 89
all 7185
imp 7186 89
= 370 7089
imp 7188 89
all 7189
imp 7190 89
* 285 628
= 59 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 525
imp 7114 7197
= 70 7094
imp 7199 89
all 7200
imp 7201 89
all 7198
imp 7203 89
imp 7202 7204
= 70 7089
imp 7206 89
all 7207
imp 7208 89
imp 7205 89
imp 7210 89
imp 7209 7211
mp 7210 2553 2553
intro 7213
intro 7214
mp 7212 2553 7215
intro 7216
dne 7217
mp 7203 2553 2553
intro 7219
intro 7220
mp 7205 7218 7221
intro 7222
dne 7223
spec 7198 17 7224
mp 7191 7225 2553
mp 7187 7226 2553
mp 374 7183 7227
* 285 621
= 59 7229
imp 7230 89
all 7231
imp 7232 89
* 285 17
* 7234 1
= 7235 1847
imp 7236 89
all 7237
imp 7238 89
imp 1039 7239
* 621 17
* 7241 1
* 621 5
= 7242 7243
imp 7244 89
all 7245
imp 7246 89
imp 1039 7247
all 7248
spec 2068 127 2553
spec 7249 1 7250
spec 7240 142 7251
imp 2928 2081
imp 2190 7253
= 1342 621
imp 7255 89
all 7256
imp 7257 89
all 7254
imp 7259 89
imp 7258 7260
= 1342 628
imp 7262 89
all 7263
imp 7264 89
imp 7261 89
imp 7266 89
imp 7265 7267
mp 7266 2553 2553
intro 7269
intro 7270
mp 7268 2553 7271
intro 7272
dne 7273
mp 7259 2553 2553
intro 7275
intro 7276
mp 7261 7274 7277
intro 7278
dne 7279
spec 7254 1 7280
= 6467 7089
imp 7282 89
all 7283
imp 7284 89
imp 7239 1039
imp 1612 7286
imp 7247 1039
imp 2199 7288
all 7289
spec 1303 127 2553
spec 7290 1 7291
spec 7287 621 7292
mp 1446 7293 2553
= 1 1879
refl 370
law 7296
subst 7295 370 5 2553 7297
mp 7209 2553 2553
intro 7299
intro 7300
mp 7212 2553 7301
intro 7302
dne 7303
subst 7114 5 370 7298 7304
mp 7285 7294 7305
mp 2928 7281 7306
= 6467 7094
imp 7308 89
all 7309
imp 7310 89
spec 7287 285 7292
mp 1446 7312 2553
mp 7202 2553 2553
intro 7314
intro 7315
mp 7205 7218 7316
intro 7317
dne 7318
subst 7196 5 370 7298 7319
mp 7311 7313 7320
mp 2081 7307 7321
mp 481 7252 7322
subst 7233 370 5 2553 7323
mp 7175 7228 7324
mp 7171 2553 7325
intro 7326
gen 7327
mp 1042 7166 7328
intro 7329
dne 7330
mp 7131 2553 7331
intro 7332
gen 7333
mp 7109 7127 7334
intro 7335
dne 7336
mp 2105 2553 7337
intro 7338
= 1 2101
= 1150 0
subst 1725 5 0 2553 4528
spec 49 17 2553
subst 7341 0 5 7342 7343
refl 6409
law 7345
subst 7340 6409 0 7344 7346
spec 102 1 2553
subst 1039 0 6409 7347 7348
mp 2105 2553 7349
intro 7350
mp 2380 7339 7351
intro 7352
dne 7353
intro 7354
intro 7355
intro 7356
gen 7357
gen 7358
gen 7359
gen 7360
gen 7361
mp 2113 7079 7362
intro 7363
* 1973 1
= 7365 161
imp 7366 89
all 7367
imp 7368 89
spec 7367 1 2553
* 1973 5
= 7371 1
* 127 70
* 142 163
= 7374 1006
refl 7373
law 7376
subst 7375 70 5 2553 7377
= 1 7374
= 7374 1
subst 7375 70 1438 7019 7377
subst 7380 6437 6402 6480 7381
subst 7379 7373 6402 7382 7377
* 2101 1
* 6404 5
= 7385 1
* 17 1150
* 127 6453
= 7388 1
* 1438 127
* 6383 1
* 5 370
= 7391 7392
spec 85 17 6413
spec 7393 127 7394
* 70 127
* 163 142
= 7397 6445
refl 7396
law 7399
subst 7398 70 1438 7019 7400
= 1 7397
all 6469
spec 86 17 2553
spec 7403 1 7404
spec 6429 127 7405
subst 7402 7396 7387 7406 7400
subst 7389 7396 7390 7401 7407
subst 7389 7390 6402 7395 7408
* 17 370
* 127 1879
= 7411 370
refl 7410
law 7413
subst 7412 370 1150 6462 7414
* 6404 1
* 127 1006
= 7416 7417
spec 7403 127 7404
spec 7418 1 7419
subst 7386 7410 7387 7415 7420
subst 7386 7387 6402 7409 7421
= 7371 64
refl 1295
law 7424
subst 7423 462 2101 6448 7425
subst 7372 7384 6402 7422 7426
subst 7372 6402 7373 7383 7427
subst 7372 7373 163 7378 7428
mp 1296 7370 7429
intro 7430
mp 7369 2553 7431
intro 7432
gen 7433
mp 1038 2553 7434
intro 7435
dne 7436
intro 7437
gen 7438
gen 7439
gen 7440
mp 2069 7364 7441
intro 7442
= 25 17
imp 7444 89
all 7445
imp 7446 89
= 128 127
imp 7448 89
all 7449
imp 7450 89
imp 481 1799
all 7452
imp 7453 89
imp 397 7454
imp 7455 89
imp 7456 89
imp 606 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7451 7462
= 25 142
imp 7464 89
all 7465
imp 7466 89
imp 7467 2059
all 7468
spec 2062 5 2553
spec 7469 5 7470
spec 7463 1 7471
spec 107 5 2553
mp 7447 7472 7473
gen 7474
gen 7475
mp 2065 7443 7476
intro 7477
= 25 412
imp 7479 89
all 7480
imp 7481 89
imp 7482 2059
all 7483
all 7484
imp 2062 7485
all 7486
= 25 0
imp 7488 89
all 7489
imp 7490 89
imp 7491 2059
all 7492
all 7493
ind 2062
imp 525 1738
all 7496
imp 7497 89
imp 92 7498
imp 7499 89
imp 7500 89
imp 397 7501
imp 7502 89
spec 2057 1 2553
= 70 17
imp 7505 89
all 7506
imp 7507 89
imp 525 525
imp 397 7509
all 7510
imp 7511 89
imp 7508 7512
imp 7513 89
imp 7514 89
imp 1039 7515
imp 7516 89
spec 1736 5 2553
mp 7491 7518 2553
subst 1725 5 0 7519 4528
spec 1746 1 2553
subst 7517 0 5 7520 7521
mp 7503 7504 7522
intro 7523
intro 7524
gen 7525
gen 7526
mp 7494 7495 7527
= 1 5
imp 942 7529
= 1764 17
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 532 7535
imp 7536 89
imp 602 7537
imp 7538 89
imp 7530 7539
imp 7540 89
imp 7541 89
all 7542
spec 1797 1 2553
spec 1796 5 7544
imp 2050 89
all 7546
imp 7547 89
imp 1931 89
all 7549
= 25 285
imp 7551 89
all 7552
imp 7553 89
imp 7554 2059
= 25 621
imp 7556 89
all 7557
imp 7558 89
imp 7559 2059
all 7560
spec 7561 1 2553
spec 7555 17 7562
= 7 322
imp 7564 89
all 7565
imp 7566 89
spec 247 1 2553
spec 246 127 7568
= 128 322
imp 7570 89
all 7571
imp 7572 89
imp 739 201
imp 2030 7574
= 769 17
imp 7576 89
all 7577
imp 7578 89
= 769 5
imp 7580 89
all 7581
imp 7582 89
imp 123 7583
imp 7579 7584
all 7585
spec 140 208 2553
spec 7586 17 7587
spec 7575 412 7588
mp 7538 2553 2553
intro 7590
intro 7591
mp 7540 2553 7592
intro 7593
dne 7594
= 0 17
imp 7596 89
= 2 127
imp 7598 89
all 7599
imp 7600 89
spec 3858 17 3859
spec 112 17 2553
mp 7601 7602 7603
subst 206 0 17 2553 3864
mp 942 2553 7605
intro 7606
mp 7597 7604 7607
mp 602 7595 7608
mp 532 2553 2553
intro 7610
intro 7611
mp 7536 7609 7612
intro 7613
dne 7614
mp 532 7589 7615
mp 7573 7616 2553
mp 7567 7569 7617
mp 477 7563 7618
imp 2081 1915
all 7620
imp 7621 89
imp 606 7622
imp 7623 89
imp 7624 89
imp 481 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
spec 7628 1 2553
= 17 127
imp 1568 7632
= 328 285
imp 7634 89
all 7635
imp 7636 89
+ 1342 127
= 7638 142
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 1972 7643
imp 7644 89
imp 7637 7645
imp 7646 89
imp 7633 7647
imp 7648 89
imp 2081 397
imp 606 7650
all 7651
imp 7652 89
imp 481 7653
imp 7654 89
imp 7655 89
imp 525 7656
imp 7657 89
imp 7658 7627
imp 7649 7659
= 5 142
imp 2198 7661
= 328 621
imp 7663 89
all 7664
imp 7665 89
+ 1613 17
= 7667 285
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 787 7672
imp 7673 89
imp 7666 7674
imp 7675 89
imp 7662 7676
imp 7677 89
imp 2928 397
imp 525 7679
all 7680
imp 7681 89
imp 2081 7682
imp 7683 89
imp 7684 89
imp 397 7685
imp 7686 89
imp 2928 7650
all 7688
imp 7689 89
imp 481 7690
imp 7691 89
imp 7692 89
imp 2081 7693
imp 7694 89
imp 7687 7695
imp 7678 7696
all 7697
imp 3879 2025
+ 2245 17
= 7700 127
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 947 7705
imp 7706 89
imp 3833 7707
imp 7708 89
imp 7699 7709
imp 7710 89
imp 2190 397
imp 525 7712
all 7713
imp 7714 89
imp 2928 7715
imp 7716 89
imp 7717 89
imp 397 7718
imp 7719 89
imp 2190 1808
all 7721
imp 7722 89
imp 525 7723
imp 7724 89
imp 7725 89
imp 2928 7726
imp 7727 89
imp 7720 7728
imp 7711 7729
all 7730
all 7731
spec 2055 127 2553
spec 7732 17 7733
spec 7698 5 7734
spec 7660 1 7735
mp 2042 7736 2553
mp 1931 7737 2553
mp 2050 7631 7738
intro 7739
mp 7630 2553 7740
intro 7741
gen 7742
mp 7550 7619 7743
intro 7744
dne 7745
mp 7548 2553 7746
intro 7747
gen 7748
mp 7543 7545 7749
intro 7750
dne 7751
mp 2059 2553 7752
intro 7753
subst 7517 0 5 7342 7521
mp 7503 7504 7755
intro 7756
mp 2059 2553 7757
intro 7758
mp 2380 7754 7759
intro 7760
dne 7761
intro 7762
gen 7763
gen 7764
intro 7765
gen 7766
mp 7487 7528 7767
mp 2063 7478 7768
intro 7769
imp 481 7650
all 7771
imp 7772 89
imp 481 7773
imp 7774 89
imp 7775 89
imp 606 7776
imp 7777 89
imp 7778 7627
imp 2081 1799
all 7780
imp 7781 89
imp 397 7782
imp 7783 89
imp 7784 89
imp 481 7785
imp 7786 89
imp 525 7650
all 7788
imp 7789 89
imp 481 7790
imp 7791 89
imp 7792 89
imp 397 7793
imp 7794 89
imp 7787 7795
all 7796
spec 1819 17 2553
spec 7797 127 7798
spec 7779 1 7799
+ 142 1342
= 1857 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
+ 142 7243
+ 285 1613
= 7809 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7658 7778
imp 7817 7818
* 628 5
+ 285 7820
+ 127 2245
= 7821 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 481 7679
all 7830
imp 7831 89
imp 2081 7832
imp 7833 89
imp 7834 89
imp 606 7835
imp 7836 89
imp 7837 7687
imp 7829 7838
all 7839
* 794 5
+ 142 7841
+ 127 2619
= 7842 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 606 7712
all 7851
imp 7852 89
imp 2928 7853
imp 7854 89
imp 7855 89
imp 525 7856
imp 7857 89
imp 7858 7720
imp 7850 7859
all 7860
all 7861
spec 1936 127 2553
spec 7862 5 7863
spec 7840 17 7864
spec 7819 1 7865
imp 1568 1762
+ 1342 5
= 7868 142
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 1982 7873
imp 7874 89
imp 7637 7875
imp 7876 89
imp 7867 7877
imp 7878 89
+ 17 7243
= 7880 7810
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7879 7887
imp 940 4997
= 1782 285
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 349 7894
imp 7895 89
imp 332 7896
imp 7897 89
imp 7889 7898
imp 7899 89
+ 621 370
= 1835 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7900 7908
all 7909
spec 2023 17 2553
spec 7910 127 7911
spec 7888 5 7912
mp 2042 7913 2553
mp 7808 7866 7914
mp 1931 7915 2553
mp 1923 7800 7916
intro 7917
intro 7918
gen 7919
gen 7920
gen 7921
gen 7922
mp 2056 7770 7923
intro 7924
imp 942 206
+ 163 1
= 7927 142
imp 7928 89
imp 1941 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 602 7934
imp 7935 89
imp 7926 7936
imp 7937 89
imp 7938 89
all 7939
= 1748 285
imp 7941 89
imp 532 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 332 7947
imp 7948 89
imp 1959 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
spec 1967 17 2553
spec 7954 5 7955
+ 285 1006
= 1880 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
spec 7962 1 2553
+ 5 70
* 17 0
+ 127 7967
= 7966 7968
spec 2015 0 2553
= 1835 1
+ 163 17
= 7972 1
* 127 0
+ 142 7974
= 1 7975
= 7975 1
+ 127 0
add0 127
law 7979
= 7975 143
mul0 17
law 7982
refl 7968
law 7984
subst 7981 7967 0 7983 7985
subst 7977 7978 127 7980 7986
subst 7976 7968 127 7987 7985
= 5 127
imp 942 7989
+ 370 17
= 7991 142
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 844 7996
imp 7997 89
imp 602 7998
imp 7999 89
imp 7990 8000
imp 8001 89
= 162 285
imp 8003 89
imp 1982 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 473 8009
imp 8010 89
imp 1699 8011
imp 8012 89
imp 1409 4997
+ 1006 5
= 8015 285
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 1941 8020
imp 8021 89
imp 473 8022
imp 8023 89
imp 8014 8024
imp 8025 89
imp 8026 7928
imp 8013 8027
= 7 621
imp 8029 89
all 8030
imp 8031 89
+ 7234 1
= 8033 621
imp 8034 89
imp 8032 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 7637 8040
imp 8041 89
imp 1631 8042
imp 8043 89
imp 1568 5019
= 7868 621
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 1982 8050
imp 8051 89
imp 7637 8052
imp 8053 89
imp 8045 8054
imp 8055 89
imp 8056 1984
imp 8044 8057
all 8058
= 1942 628
imp 8060 89
imp 1941 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 602 8066
imp 8067 89
imp 943 8068
imp 8069 89
= 1 621
imp 942 8071
= 1764 628
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 532 8077
imp 8078 89
imp 602 8079
imp 8080 89
imp 8072 8081
imp 8082 89
= 1748 621
imp 8083 8084
imp 8070 8085
all 8086
all 8087
spec 2011 127 2553
spec 8088 17 8089
spec 8059 1 8090
spec 8028 5 8091
mp 7938 8092 2553
mp 8002 8093 2553
subst 7973 127 7968 7988 8094
+ 1438 5
= 1 7972
= 7972 42
refl 1782
law 8099
subst 8098 70 1438 7019 8100
subst 8097 1782 8096 8101 8100
+ 5 1438
= 25 42
spec 15 5 2553
spec 8104 1438 8105
= 1835 25
refl 7966
law 8108
subst 8107 70 1438 7019 8109
subst 7971 8103 8096 8106 8110
subst 7971 8096 1782 8102 8111
subst 7971 1782 7968 8095 8112
mp 7969 7970 8113
intro 8114
mp 2017 7965 8115
intro 8116
mp 7964 2553 8117
intro 8118
gen 8119
mp 7940 7956 8120
intro 8121
dne 8122
intro 8123
gen 8124
gen 8125
gen 8126
mp 2024 7925 8127
intro 8128
+ 1973 1
= 8130 285
imp 8131 89
imp 1982 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 473 8137
imp 8138 89
imp 1410 8139
imp 8140 89
imp 8026 1946
imp 8141 8142
imp 473 8143
imp 8056 1987
imp 8044 8145
imp 7637 8146
all 8147
imp 8084 89
imp 532 8149
imp 8150 89
imp 8083 8151
imp 8070 8152
imp 602 8153
all 8154
all 8155
spec 2005 127 2553
spec 8156 17 8157
spec 8148 5 8158
spec 8144 1 8159
mp 602 8160 7608
mp 1953 8161 2553
mp 1775 8162 2553
mp 1749 2553 2553
intro 8164
intro 8165
mp 1751 8163 8166
intro 8167
dne 8168
mp 1749 2553 8169
intro 8170
= 554 1
mp 1763 2553 2553
intro 8173
intro 8174
mp 1774 2553 8175
intro 8176
dne 8177
mp 942 8178 2553
spec 3 1 2553
= 554 13
= 462 1
* 0 5
spec 49 5 2553
= 462 1438
subst 8185 17 0 2553 6907
subst 8182 8183 0 8184 8186
refl 1748
law 8188
subst 8181 69 0 8187 8189
subst 8172 2 1 8180 8190
subst 8172 1 127 8179 8191
mp 1749 2553 8192
intro 8193
mp 1005 8171 8194
intro 8195
dne 8196
intro 8197
intro 8198
gen 8199
gen 8200
gen 8201
gen 8202
mp 2012 8129 8203
intro 8204
mp 1950 2553 2553
intro 8206
intro 8207
mp 1952 2553 8208
intro 8209
dne 8210
mp 602 8211 2553
= 554 142
imp 8213 89
imp 2030 8214
imp 8215 89
= 2031 285
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 2030 8221
imp 8222 89
imp 1972 8218
imp 8224 89
+ 2302 1
= 8226 621
imp 8227 89
imp 8032 8228
imp 8229 89
imp 2025 89
imp 3299 8231
+ 1973 5
= 8233 285
imp 8234 89
imp 620 8235
imp 8236 89
= 769 621
imp 8238 89
all 8239
imp 8240 89
+ 2302 17
= 8242 621
imp 8243 89
imp 8241 8244
imp 8245 89
+ 1847 1
= 8247 621
imp 8248 89
imp 8032 8249
imp 8250 89
= 142 5
imp 8252 1989
imp 8253 89
imp 8251 8254
imp 8246 8255
= 323 628
imp 8257 89
all 8258
imp 8259 89
+ 2343 127
= 8261 628
imp 8262 89
imp 8260 8263
imp 8264 89
= 7 628
imp 8266 89
all 8267
imp 8268 89
+ 7243 1
= 8270 628
imp 8271 89
imp 8269 8272
imp 8273 89
= 285 5
imp 3299 89
imp 8275 8276
imp 8277 89
imp 8274 8278
imp 8265 8279
all 8280
= 769 794
imp 8282 89
all 8283
imp 8284 89
+ 2790 17
= 8286 794
imp 8287 89
imp 8285 8288
imp 8289 89
= 7 794
imp 8291 89
all 8292
imp 8293 89
+ 7820 1
= 8295 794
imp 8296 89
imp 8294 8297
imp 8298 89
= 621 5
imp 8300 1989
imp 8301 89
imp 8299 8302
imp 8290 8303
all 8304
all 8305
= 769 827
imp 8307 89
all 8308
imp 8309 89
* 794 127
+ 8311 17
= 8312 827
imp 8313 89
imp 8310 8314
imp 8315 89
= 7 827
imp 8317 89
all 8318
imp 8319 89
+ 7841 1
= 8321 827
imp 8322 89
imp 8320 8323
imp 8324 89
imp 8325 1991
imp 8316 8326
all 8327
all 8328
all 8329
= 1974 1309
imp 8331 89
imp 1972 8332
imp 8333 89
= 1983 1309
imp 8335 89
imp 1982 8336
imp 8337 89
imp 8338 1991
imp 8334 8339
all 8340
all 8341
all 8342
all 8343
spec 1998 285 2553
spec 8344 142 8345
spec 8330 127 8346
spec 8306 5 8347
spec 8281 1 8348
spec 8256 17 8349
mp 8237 8350 2553
mp 8225 8351 2553
mp 2025 2553 2553
intro 8353
intro 8354
mp 8232 8352 8355
intro 8356
dne 8357
subst 8230 5 17 8358 2553
intro 8359
mp 1972 2553 2553
mp 8217 8361 2553
intro 8362
mp 8225 8360 8363
mp 1978 2553 8364
intro 8365
gen 8366
mp 8219 2553 8367
intro 8368
dne 8369
intro 8370
mp 8220 2553 2553
intro 8372
intro 8373
mp 8222 2553 8374
intro 8375
dne 8376
mp 8220 8371 8377
intro 8378
mp 2030 2553 2553
intro 8380
intro 8381
mp 8222 2553 8382
intro 8383
dne 8384
mp 2030 8379 8385
intro 8386
imp 1409 7661
imp 473 8223
imp 8389 89
imp 8388 8390
mp 8389 2553 2553
intro 8392
intro 8393
mp 8391 2553 8394
intro 8395
dne 8396
mp 473 8397 2553
mp 8223 8387 8398
intro 8399
mp 1943 2553 2553
intro 8401
intro 8402
mp 1945 2553 8403
intro 8404
dne 8405
mp 1943 8400 8406
intro 8407
mp 1941 2553 2553
intro 8409
intro 8410
mp 1945 2553 8411
intro 8412
dne 8413
mp 1941 8408 8414
intro 8415
mp 1946 8416 2553
mp 8216 2553 8417
intro 8418
gen 8419
mp 1948 8212 8420
intro 8421
dne 8422
intro 8423
intro 8424
intro 8425
gen 8426
gen 8427
gen 8428
gen 8429
mp 2006 8205 8430
intro 8431
= 285 208
imp 8433 89
all 8434
spec 451 142 2553
= 328 412
imp 8437 89
all 8438
imp 8439 89
= 328 322
imp 8441 89
all 8442
imp 8443 89
imp 4919 361
imp 8444 8445
imp 123 361
imp 332 8447
all 8448
spec 140 51 2553
spec 8449 183 8450
spec 8446 142 8451
imp 112 356
spec 190 0 2553
spec 8453 17 8454
mp 7601 8455 7603
mp 8440 8452 8456
intro 8361
intro 8458
mp 1977 2553 8459
intro 8460
dne 8461
mp 1972 8457 8462
mp 7637 8436 8463
= 142 17
imp 1669 89
imp 8465 8466
imp 8467 89
* 208 142
+ 8469 127
= 8470 621
imp 8471 89
imp 4912 8472
imp 8473 89
* 208 17
+ 8475 5
= 8476 621
imp 8477 89
imp 188 8478
imp 8479 89
= 1403 127
imp 8481 89
all 8482
imp 8483 89
= 1562 5
imp 8485 89
all 8486
imp 8487 89
imp 4868 4797
imp 8488 8489
spec 229 142 2553
spec 8490 17 8491
= 769 183
imp 8493 89
all 8494
imp 8495 89
* 6 127
+ 8497 17
= 8498 628
+ 58 142
= 8500 628
imp 8501 477
imp 8499 8502
imp 8496 8503
= 323 412
imp 8505 89
all 8506
imp 8507 89
* 183 5
+ 8509 127
= 8510 794
* 183 1
+ 8512 285
= 8513 794
imp 8514 219
imp 8511 8515
imp 8508 8516
all 8517
+ 667 1
= 8519 322
imp 8520 89
all 8521
imp 8522 89
* 412 5
+ 8524 142
= 8525 827
= 691 827
imp 8527 219
imp 8526 8528
imp 8523 8529
all 8530
all 8531
= 673 1309
= 676 1309
imp 8534 219
imp 8533 8535
imp 671 8536
all 8537
all 8538
all 8539
= 673 1570
= 676 1570
imp 8542 219
imp 8541 8543
imp 671 8544
all 8545
all 8546
all 8547
all 8548
spec 685 621 2553
spec 8549 1 8550
spec 8540 5 8551
spec 8532 127 8552
spec 8518 17 8553
spec 8504 142 8554
mp 188 8555 2553
mp 8477 8556 2553
mp 8471 8557 2553
mp 8484 8492 8558
= 8519 183
imp 8560 89
all 8561
imp 8562 89
* 6 285
+ 8564 142
= 8565 628
+ 58 17
= 8567 628
imp 8568 4868
imp 8566 8569
imp 8563 8570
= 4582 412
imp 8572 89
all 8573
imp 8574 89
+ 8509 285
= 8576 794
+ 8512 127
= 8578 794
imp 8579 219
imp 8577 8580
imp 8575 8581
all 8582
= 4588 322
imp 8584 89
all 8585
imp 8586 89
+ 8524 621
= 8588 827
imp 8589 8528
imp 8587 8590
all 8591
all 8592
spec 8540 127 8551
spec 8593 5 8594
spec 8583 142 8595
spec 8571 17 8596
mp 4912 8597 2553
mp 8471 8598 2553
mp 8477 8599 2553
mp 4533 8559 8600
mp 8465 2553 8601
+ 8469 5
= 8470 8603
+ 1 142
= 8605 42
imp 8606 8465
= 4924 13
imp 8608 8275
all 8609
spec 46 127 2553
spec 8610 5 8611
spec 8607 8469 8612
= 8565 1
= 628 1
= 8498 8567
subst 5019 142 17 8601 5021
refl 8476
law 8618
subst 8616 17 142 8617 8619
= 1 8498
subst 8621 8476 621 2553 8619
subst 8615 8476 8603 8620 8622
subst 8614 621 8603 8623 2553
mp 8604 8613 8624
mp 1669 8602 8625
intro 8626
intro 8627
mp 8477 2553 2553
intro 8629
intro 8630
mp 8479 2553 8631
intro 8632
dne 8633
mp 8477 8628 8634
intro 8635
mp 188 2553 2553
intro 8637
intro 8638
mp 8479 2553 8639
intro 8640
dne 8641
mp 188 8636 8642
intro 8643
+ 1150 17
= 8645 628
imp 8646 89
imp 7583 8647
imp 8648 89
subst 8649 285 208 2553 2553
mp 8480 8644 8650
intro 8651
mp 8471 2553 2553
intro 8653
intro 8654
mp 8473 2553 8655
intro 8656
dne 8657
mp 8471 8652 8658
intro 8659
mp 4912 2553 2553
intro 8661
intro 8662
mp 8473 2553 8663
intro 8664
dne 8665
mp 4912 8660 8666
intro 8667
= 8519 5
imp 8669 89
all 8670
imp 8671 89
* 1 285
+ 8673 142
= 8674 628
imp 8675 89
imp 8672 8676
imp 8677 89
subst 8678 285 208 2553 2553
mp 8474 8668 8679
mp 8468 2553 8680
intro 8681
gen 8682
mp 8435 8464 8683
intro 8684
dne 8685
intro 8686
intro 8687
gen 8688
gen 8689
gen 8690
gen 8691
gen 8692
gen 8693
mp 1999 8432 8694
intro 8695
= 1748 142
imp 8697 89
imp 532 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 361 8706
spec 1760 5 2553
spec 8707 1 8708
spec 3858 1 3859
spec 112 1 2553
mp 112 8710 8711
subst 206 0 1 2553 3864
mp 206 2553 8713
intro 8714
mp 3826 8712 8715
mp 361 8709 8716
imp 7940 89
imp 1409 206
imp 1987 89
all 8720
imp 8721 89
imp 473 8722
imp 8723 89
imp 8719 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
spec 8727 5 2553
imp 1946 8141
imp 1987 8044
all 8732
imp 8151 8070
all 8734
all 8735
spec 1957 127 2553
spec 8736 17 8737
spec 8733 5 8738
spec 8731 1 8739
mp 1752 8740 2553
mp 1953 8730 8741
intro 8742
mp 8729 2553 8743
intro 8744
gen 8745
mp 1754 2553 8746
intro 8747
dne 8748
mp 8718 2553 8749
intro 8750
gen 8751
mp 1757 8717 8752
intro 8753
dne 8754
mp 1966 2553 8755
intro 8756
imp 206 1531
* 5 0
+ 8759 1
= 8760 17
imp 8761 89
imp 349 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 361 8767
imp 8768 89
imp 8758 8769
imp 8770 89
spec 1964 0 2553
intro 3864
mp 8758 2553 8773
spec 3827 1 3828
mp 361 8775 2553
refl 1
law 8777
subst 7529 1 0 2553 8778
mp 3825 8776 8779
intro 8780
dne 8781
intro 8782
mp 8768 8774 8783
intro 8784
mp 8771 8772 8785
intro 8786
mp 1966 2553 8787
intro 8788
mp 207 8757 8789
intro 8790
dne 8791
gen 8792
gen 8793
mp 1968 8696 8794
intro 8795
spec 3827 17 3828
= 328 183
imp 8798 89
all 8799
imp 8800 89
imp 201 361
imp 8801 8802
spec 8449 208 8450
spec 8803 17 8804
spec 8453 1 8454
mp 112 8806 8711
mp 356 8805 8807
mp 1751 2553 7612
intro 8809
dne 8810
mp 532 8808 8811
mp 602 8797 8812
refl 17
law 8814
subst 1762 17 0 2553 8815
mp 7596 8813 8816
intro 8817
dne 8818
intro 8819
mp 943 2553 8820
spec 1947 1 2553
mp 1752 8822 2553
intro 8823
intro 8824
mp 1950 8821 8825
intro 8826
intro 8827
gen 8828
gen 8829
gen 8830
gen 8831
mp 1958 8796 8832
intro 8833
+ 127 69
+ 0 70
= 8835 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
spec 1845 1 2553
spec 1844 5 8844
+ 142 69
= 8846 8836
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
+ 142 70
= 8835 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
+ 142 163
+ 285 370
= 8862 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
+ 285 163
+ 17 370
= 8871 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
= 8862 8872
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8879 8886
imp 8870 8887
+ 285 1879
= 8889 1890
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
= 8889 1881
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 1888 8903
imp 8896 8904
all 8905
spec 1877 1 2553
spec 1876 5 8907
spec 8906 17 8908
spec 8888 0 8909
+ 127 70
= 8846 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
= 1835 8863
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8879 8925
spec 1900 1 2553
spec 1899 17 8927
spec 8926 5 8928
= 70 285
imp 8930 89
all 8931
imp 8932 89
+ 285 7243
+ 17 1613
= 8934 8935
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 8879
imp 8933 8943
= 370 621
imp 8945 89
all 8946
imp 8947 89
+ 127 7820
+ 17 2245
= 8949 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 1888
imp 8948 8958
all 8959
spec 1910 1 2553
spec 1909 127 8961
spec 8960 17 8962
spec 8944 5 8963
mp 1920 2553 2553
intro 8965
intro 8966
mp 1922 2553 8967
intro 8968
dne 8969
mp 606 2553 2553
intro 8971
intro 8972
mp 1919 8970 8973
intro 8974
dne 8975
mp 606 8964 8976
mp 1856 8977 2553
mp 8918 8929 8978
mp 8861 8910 8979
spec 1913 1 2553
spec 1912 17 8981
mp 525 2553 2553
intro 8983
intro 8984
mp 1922 2553 8985
intro 8986
dne 8987
mp 525 8982 8988
mp 8853 8980 8989
mp 8843 8845 8990
mp 397 2553 8991
mp 606 2553 8976
imp 2081 525
imp 481 8994
all 8995
imp 8996 89
imp 8933 8997
imp 8998 89
imp 8999 89
imp 7033 9000
mp 8999 2553 2553
intro 9002
intro 9003
mp 9001 2553 9004
intro 9005
dne 9006
mp 8996 2553 2553
intro 9008
intro 9009
mp 8998 9007 9010
intro 9011
dne 9012
spec 8995 1 9013
+ 285 69
= 9015 8836
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
spec 1844 127 8844
= 9015 8854
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
+ 621 163
= 9031 8863
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
= 9031 8872
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 8879 9045
imp 9038 9046
+ 628 1879
= 9048 1890
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
= 9048 1881
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 1888 9062
imp 9055 9063
all 9064
spec 1876 127 8907
spec 9065 17 9066
spec 9047 0 9067
+ 285 70
= 8846 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
spec 8926 127 8928
= 70 621
imp 9078 89
all 9079
imp 9080 89
= 7821 8950
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 8879
imp 9081 9089
= 370 628
imp 9091 89
all 9092
imp 9093 89
+ 127 7841
+ 17 2619
= 9095 9096
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 1888
imp 9094 9104
all 9105
spec 1909 142 8961
spec 9106 17 9107
spec 9090 127 9108
mp 481 9109 2553
+ 142 1613
= 8934 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
+ 621 7820
= 9119 8950
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
+ 17 7820
+ 621 2245
= 9127 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9126 9135
+ 17 7841
= 9137 7843
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9103 9144
all 9145
spec 1900 142 2553
spec 9146 127 9147
spec 9136 17 9148
mp 9118 9149 2553
mp 7817 9110 9150
mp 9076 9077 9151
mp 9030 9068 9152
mp 525 8982 2553
mp 8853 9153 9154
mp 9022 9023 9155
mp 606 9014 9156
mp 481 9157 2553
intro 9158
intro 9159
gen 9160
mp 1925 8993 9161
intro 9162
mp 1928 8992 9163
intro 9164
intro 9165
intro 9166
gen 9167
gen 9168
gen 9169
gen 9170
mp 1937 8834 9171
intro 9172
+ 0 1006
= 1880 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
+ 17 7974
= 9182 1836
imp 9183 89
all 9184
imp 9185 89
spec 9179 0 2553
+ 5 7967
= 9188 8836
spec 9184 1 2553
= 9182 1
= 163 1
+ 0 163
= 1 9193
= 9193 1
+ 0 1438
spec 3 1438 2553
= 9193 2
refl 8836
law 9199
subst 9198 70 1438 7019 9200
subst 9195 9196 1438 9197 9201
subst 9194 8836 1438 9202 9200
subst 9192 1438 8836 9203 7019
subst 7018 70 5 2553 7021
subst 1988 70 8836 9204 9205
+ 5 0
add0 5
law 9208
= 9182 25
refl 9188
law 9211
subst 9210 7967 0 7983 9212
subst 9191 9207 5 9209 9213
subst 9191 5 8836 9206 9214
mp 9189 9190 9215
intro 9216
mp 9186 9187 9217
intro 9218
mp 9181 2553 9219
intro 9220
gen 9221
mp 1038 2553 9222
intro 9223
dne 9224
intro 9225
gen 9226
gen 9227
mp 1914 9173 9228
intro 9229
+ 127 1613
= 7809 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
+ 142 2245
= 7821 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
+ 621 7841
+ 285 2619
= 9247 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
* 628 462
+ 285 9256
= 9257 9239
imp 9258 89
all 9259
imp 9260 89
spec 9253 69 2553
* 621 69
+ 142 9263
* 621 70
+ 127 9265
= 9264 9266
spec 9259 70 2553
= 9257 1
* 7241 5
+ 142 9270
* 628 127
* 9272 17
+ 285 9273
= 9274 1
+ 285 7241
= 9276 1
= 7809 1
+ 127 7242
* 9272 5
+ 142 9280
= 9281 1
* 17 621
* 1 9283
+ 9284 127
* 628 163
+ 142 9286
= 1 9287
= 9287 1
+ 127 9284
= 143 8605
spec 15 127 2553
spec 9291 9284 9292
= 9287 143
= 9286 1
* 621 1438
* 628 6383
= 9297 1
* 1 7241
* 5 9272
= 9300 59
* 1 628
= 2245 9302
spec 66 621 2553
spec 9303 17 9304
refl 9299
law 9306
subst 9301 7241 9283 9305 9307
* 1 621
* 9309 17
* 862 1
* 5 2245
= 9311 9312
spec 85 621 6413
spec 9313 17 9314
* 1613 17
* 7820 127
= 9317 1150
spec 9303 1 9304
refl 9316
law 9320
subst 9318 1613 9309 9319 9321
= 1 9317
* 7820 1
* 628 59
= 9324 9325
* 7841 1
* 794 59
= 9327 9328
all 9329
spec 86 621 2553
spec 9330 1 9331
spec 9326 17 9332
subst 9323 9316 9296 9333 9321
subst 9298 9316 9310 9322 9334
subst 9298 9310 9299 9315 9335
subst 9298 9299 9284 9308 9336
= 9286 2245
refl 9265
law 9339
subst 9338 70 1438 7019 9340
subst 9295 9296 9284 9337 9341
refl 9266
law 9343
subst 9294 9265 9284 9342 9344
subst 9289 9290 9285 9293 9345
subst 9288 9266 9285 9346 9344
= 9281 143
= 9280 1
* 9283 1
* 127 628
* 9351 5
= 9352 1
* 17 9309
* 127 862
= 9355 1
* 1438 621
spec 7393 621 7394
* 70 621
* 163 628
= 9360 9302
refl 9359
law 9362
subst 9361 70 1438 7019 9363
= 1 9360
spec 6429 621 7405
subst 9365 9359 9354 9366 9363
subst 9356 9359 9357 9364 9367
subst 9356 9357 9284 9358 9368
* 17 1613
* 127 7820
= 9371 370
refl 9370
law 9373
subst 9372 1613 9309 9319 9374
* 9351 1
* 127 2245
= 9376 9377
spec 7403 621 7404
spec 9378 1 9379
subst 9353 9370 9354 9375 9380
subst 9353 9354 9284 9369 9381
= 9280 64
refl 7242
law 9384
subst 9383 7241 9283 9305 9385
subst 9349 9350 9284 9382 9386
refl 9279
law 9388
subst 9348 7242 9284 9387 9389
subst 9282 9290 9285 9293 9390
subst 9282 9285 9266 9347 9391
+ 142 64
= 7809 9393
= 1 9272
refl 7241
law 9396
subst 9395 7241 285 2553 9397
refl 1849
law 9399
subst 9394 285 7241 9398 9400
subst 9278 9279 9266 9392 9401
subst 9277 1849 9266 9402 2553
+ 285 1438
= 9274 9404
refl 9271
law 9406
subst 9405 7241 285 2553 9407
subst 9275 1848 9266 9403 9408
* 5 9283
+ 9410 142
= 1 9274
+ 142 9410
spec 4925 9410 4926
= 9274 1403
= 9273 1
* 9283 5
* 9351 17
= 9418 1
* 17 1049
* 17 628
* 127 9421
= 9422 1
* 6409 621
= 7384 7410
spec 6430 17 6431
spec 9425 621 9426
* 69 621
* 462 628
= 9429 9302
refl 9428
law 9431
subst 9430 69 6409 6900 9432
= 1 9429
= 1295 7373
spec 7403 5 7404
spec 9435 621 9436
subst 9434 9428 9420 9437 9432
subst 9423 9428 9424 9433 9438
subst 9423 9424 9410 9427 9439
* 17 7243
* 628 17
* 127 9442
= 9443 370
spec 9303 5 9304
refl 9441
law 9446
subst 9444 7243 1049 9445 9447
spec 9378 5 9379
subst 9419 9441 9420 9448 9449
subst 9419 9420 9410 9440 9450
= 9273 1438
refl 9270
law 9453
subst 9452 7241 9283 9305 9454
subst 9416 9417 9410 9451 9455
subst 9415 9270 9410 9456 9407
subst 9275 9413 9411 9414 9457
subst 9412 9271 9411 9458 9407
= 9257 1403
= 9256 1
* 621 6409
* 628 2101
= 9463 1
* 5 7241
* 17 9272
= 9466 70
refl 9465
law 9468
subst 9467 7241 9283 9305 9469
* 1049 17
* 9421 1
* 17 2245
= 9472 9473
spec 6430 621 6431
spec 9474 17 9475
* 7243 17
* 9442 127
= 9478 1150
refl 9477
law 9480
subst 9479 7243 1049 9445 9481
= 1 9478
* 9442 1
* 628 70
= 9484 9485
spec 9330 5 9331
spec 9486 17 9487
subst 9483 9477 9462 9488 9481
subst 9464 9477 9471 9482 9489
subst 9464 9471 9465 9476 9490
subst 9464 9465 9410 9470 9491
= 9256 2245
refl 9263
law 9494
subst 9493 69 6409 6900 9495
subst 9461 9462 9410 9492 9496
refl 9264
law 9498
subst 9460 9263 9410 9497 9499
subst 9269 9413 9411 9414 9500
subst 9269 9411 9271 9459 9501
subst 9269 9271 9266 9409 9502
mp 9267 9268 9503
intro 9504
mp 9261 9262 9505
intro 9506
mp 9255 2553 9507
intro 9508
gen 9509
mp 1852 2553 9510
intro 9511
dne 9512
mp 9246 2553 9513
intro 9514
gen 9515
mp 1855 2553 9516
intro 9517
dne 9518
mp 9238 2553 9519
intro 9520
gen 9521
mp 1904 2553 9522
intro 9523
dne 9524
intro 9525
intro 9526
gen 9527
gen 9528
gen 9529
gen 9530
mp 1911 9230 9531
intro 9532
spec 7815 1 2553
= 1881 1880
spec 7803 5 2553
+ 142 7234
= 1 9537
refl 1880
law 9539
subst 9538 1880 1881 2553 9540
mp 9535 9536 9541
intro 9542
mp 7805 9534 9543
intro 9544
mp 7817 2553 9545
intro 9546
gen 9547
mp 1884 2553 9548
intro 9549
dne 9550
mp 7808 2553 9551
intro 9552
gen 9553
mp 1887 2553 9554
intro 9555
dne 9556
intro 9557
gen 9558
gen 9559
gen 9560
mp 1901 9533 9561
intro 9562
= 8934 9231
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
= 9119 9239
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
+ 628 7841
= 9578 9248
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
+ 794 3842
+ 621 2727
= 9586 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
* 794 148
+ 628 9595
= 9596 9248
imp 9597 89
all 9598
imp 9599 89
spec 9592 150 2553
* 628 150
+ 621 9602
* 628 25
+ 142 9604
= 9603 9605
spec 9598 25 2553
= 9596 1
+ 621 9272
+ 9609 7820
* 794 142
+ 628 9611
* 794 17
+ 9612 9613
= 9614 1
+ 285 9442
+ 9616 7820
+ 621 8311
+ 9618 9613
= 9619 1
+ 7821 9442
+ 621 9613
+ 9622 8311
= 9623 1
+ 9239 9442
+ 285 7841
+ 9626 8311
= 9627 1
+ 9421 142
+ 9302 9629
* 794 150
+ 285 9631
= 1 9632
= 9632 1
+ 9302 9421
+ 142 9635
* 127 794
+ 1120 9637
+ 285 9638
= 9639 1
+ 142 9421
+ 9302 9641
+ 285 9637
+ 1120 9643
+ 1120 1
= 9644 9645
spec 4925 9421 4926
refl 9642
law 9648
subst 9646 9641 9629 9647 9649
+ 285 9645
+ 1120 1403
= 9651 9652
spec 3533 9302 3534
spec 9653 9421 9654
subst 9640 9642 9630 9650 9655
= 9632 1403
= 9631 1
* 628 42
+ 5 127
* 794 9660
= 9661 1
+ 2245 9442
+ 7841 8311
= 9664 1
+ 9302 9442
+ 1120 8311
= 9667 9645
* 1 794
= 2619 9669
spec 66 628 2553
spec 9670 17 9671
refl 9666
law 9673
subst 9668 9442 9421 9672 9674
+ 1 8311
= 9664 9676
spec 9670 1 9671
refl 9663
law 9679
subst 9677 2245 9302 9678 9680
subst 9665 9666 9635 9675 9681
* 794 8
+ 7841 2619
= 9683 9684
* 827 8
+ 3842 2727
= 9686 9687
all 9688
spec 74 628 2553
spec 9689 1 9690
spec 9685 17 9691
subst 9662 9663 9635 9682 9692
= 9631 2619
+ 1 127
= 128 9695
spec 15 17 2553
spec 9696 1 9697
refl 9604
law 9699
subst 9694 25 42 9698 9700
subst 9658 9659 9635 9693 9701
refl 9605
law 9703
subst 9657 9604 9635 9702 9704
subst 9634 9636 9630 9656 9705
subst 9633 9605 9630 9706 9704
+ 9302 142
+ 9708 9421
+ 1120 285
+ 9710 9637
= 9711 1
+ 9710 1
= 9713 9652
* 17 827
+ 9715 5
+ 9716 1
+ 9715 8
= 9717 9718
all 9719
spec 23 9302 2553
spec 9720 142 9721
spec 9714 9421 9722
subst 9712 9642 9630 9650 9723
+ 9708 9442
+ 9710 8311
= 9726 9713
refl 9725
law 9728
subst 9727 9442 9421 9672 9729
= 9627 9676
= 9626 1
+ 142 9302
spec 4925 9302 4926
= 9626 1403
refl 9239
law 9736
subst 9735 2245 9302 9678 9737
subst 9732 9733 9708 9734 9738
refl 9625
law 9740
subst 9731 9239 9708 9739 9741
subst 9628 9725 9709 9730 9742
subst 9628 9709 9630 9724 9743
subst 9628 9630 9605 9707 9744
= 9623 9676
refl 9621
law 9747
subst 9746 7821 9239 2553 9748
subst 9624 9625 9605 9745 9749
+ 9421 285
+ 862 9751
= 1 9623
+ 862 285
+ 9754 9421
* 17 794
+ 9756 621
+ 9757 9637
= 9758 1
+ 285 9421
+ 862 9760
+ 621 9637
+ 9756 9762
+ 9756 1
= 9763 9764
spec 3541 9421 3542
refl 9761
law 9767
subst 9765 9760 9751 9766 9768
+ 9757 1
+ 9756 1562
= 9770 9771
* 127 827
+ 9773 5
+ 9774 1
+ 9773 8
= 9775 9776
all 9777
spec 23 862 2553
spec 9778 285 9779
spec 9772 9421 9780
subst 9759 9761 9752 9769 9781
+ 9754 9442
+ 9757 8311
= 9784 9770
refl 9783
law 9786
subst 9785 9442 9421 9672 9787
= 9622 1
+ 285 862
spec 3541 862 3542
= 9622 1562
spec 9670 5 9671
refl 7821
law 9794
subst 9792 7820 862 9793 9795
subst 9789 9790 9754 9791 9796
subst 9746 7821 9754 9797 9748
subst 9624 9783 9755 9788 9798
subst 9624 9755 9752 9782 9799
subst 9753 9621 9752 9800 9748
+ 9751 862
+ 9637 621
+ 9803 9756
= 9804 1
+ 9421 9754
+ 9637 9764
+ 9637 1
+ 9756 9808
= 9807 9809
* 142 827
+ 9811 8
+ 9811 1
+ 5 9813
= 9812 9814
all 9815
spec 34 9421 2553
spec 9816 862 9817
spec 9810 285 9818
+ 9421 9790
+ 621 9756
+ 9637 9821
= 9822 9808
refl 9820
law 9824
subst 9823 9790 9754 9791 9825
+ 9803 1
+ 9637 1562
= 9827 9828
+ 9811 5
+ 9830 1
= 9831 9812
all 9832
spec 23 9421 2553
spec 9833 285 9834
spec 9829 862 9835
subst 9805 9820 9806 9826 9836
subst 9805 9806 9752 9819 9837
+ 9751 7820
+ 9803 9613
= 9840 9827
refl 9839
law 9842
subst 9841 7820 862 9793 9843
+ 1 9613
= 9619 9845
= 9618 1
= 9618 1562
refl 9616
law 9849
subst 9848 9442 9421 9672 9850
subst 9847 9760 9751 9766 9851
refl 9617
law 9853
subst 9846 9616 9751 9852 9854
subst 9620 9839 9802 9844 9855
subst 9620 9802 9752 9838 9856
subst 9620 9752 9621 9801 9857
subst 9620 9621 9605 9750 9858
= 9614 9845
refl 9610
law 9861
subst 9860 9609 9616 2553 9862
subst 9615 9617 9605 9859 9863
+ 9351 621
+ 862 9865
= 1 9614
+ 9865 862
* 142 794
+ 9869 628
+ 9870 9756
= 9871 1
+ 862 621
+ 9351 9873
+ 9869 9764
+ 9869 1
+ 9756 9876
= 9875 9877
* 285 827
+ 9879 8
+ 9879 1
+ 5 9881
= 9880 9882
all 9883
spec 34 9351 2553
spec 9884 862 9885
spec 9878 621 9886
+ 621 862
+ 9351 9888
+ 628 9756
+ 9869 9890
= 9891 9876
spec 4873 862 4874
refl 9889
law 9894
subst 9892 9888 9873 9893 9895
+ 9870 1
+ 9869 2200
= 9897 9898
+ 9879 5
+ 9900 1
= 9901 9880
all 9902
spec 23 9351 2553
spec 9903 621 9904
spec 9899 862 9905
subst 9872 9889 9874 9896 9906
subst 9872 9874 9866 9887 9907
+ 9865 7820
+ 9870 9613
= 9910 9897
refl 9909
law 9912
subst 9911 7820 862 9793 9913
= 9612 1
+ 621 9351
spec 4873 9351 4874
= 9612 2200
spec 9670 127 9671
refl 9609
law 9920
subst 9918 9272 9351 9919 9921
subst 9915 9916 9865 9917 9922
subst 9860 9609 9865 9923 9862
subst 9615 9909 9868 9914 9924
subst 9615 9868 9866 9908 9925
subst 9867 9610 9866 9926 9862
+ 862 9351
+ 621 9928
+ 9756 9869
+ 628 9930
= 9931 1
+ 862 9916
+ 628 9869
+ 9756 9934
= 9935 9764
refl 9933
law 9937
subst 9936 9916 9865 9917 9938
+ 628 9764
+ 9756 2200
= 9940 9941
+ 794 8
+ 5 2573
= 9943 9944
all 9945
spec 34 621 2553
spec 9946 862 9947
spec 9942 9351 9948
subst 9932 9933 9866 9939 9949
= 9596 2200
= 9595 1
* 628 9660
+ 17 142
* 794 9954
= 9955 1
+ 7820 9272
+ 9613 9611
= 9958 1
+ 862 9272
+ 9756 9611
= 9961 9764
refl 9960
law 9963
subst 9962 9272 9351 9919 9964
+ 1 9611
= 9958 9966
refl 9957
law 9968
subst 9967 7820 862 9793 9969
subst 9959 9960 9928 9965 9970
* 794 25
+ 9613 2619
= 9972 9973
spec 9689 5 9690
spec 9974 127 9975
subst 9956 9957 9928 9971 9976
= 9595 2619
spec 9291 5 9292
refl 9602
law 9980
subst 9978 150 9660 9979 9981
subst 9952 9953 9928 9977 9982
refl 9603
law 9984
subst 9951 9602 9928 9983 9985
subst 9608 9929 9866 9950 9986
subst 9608 9866 9610 9927 9987
subst 9608 9610 9605 9864 9988
mp 9606 9607 9989
intro 9990
mp 9600 9601 9991
intro 9992
mp 9594 2553 9993
intro 9994
gen 9995
mp 9242 2553 9996
intro 9997
dne 9998
mp 9585 2553 9999
intro 10000
gen 10001
mp 9245 2553 10002
intro 10003
dne 10004
mp 9577 2553 10005
intro 10006
gen 10007
mp 1852 2553 10008
intro 10009
dne 10010
mp 9570 2553 10011
intro 10012
gen 10013
mp 1855 2553 10014
intro 10015
dne 10016
intro 10017
intro 10018
gen 10019
gen 10020
gen 10021
gen 10022
mp 1878 9563 10023
intro 10024
+ 127 161
= 1006 10026
imp 10027 89
all 10028
imp 10029 89
= 1006 161
imp 10031 89
all 10032
imp 10033 89
+ 142 5
= 1342 10035
imp 10036 89
all 10037
imp 10038 89
= 1342 142
imp 10040 89
all 10041
imp 10042 89
imp 10039 10043
imp 1346 10044
= 1613 18
imp 10046 89
all 10047
imp 10048 89
= 1613 17
imp 10050 89
all 10051
imp 10052 89
imp 10049 10053
imp 1656 10054
all 10055
spec 1833 127 2553
spec 10056 17 10057
spec 10045 163 10058
= 163 163
spec 10032 5 2553
refl 163
law 10062
mp 10060 10061 10063
intro 10064
mp 10034 10059 10065
= 370 1835
spec 10028 1 2553
= 1879 1
= 1 10026
refl 1835
law 10071
subst 10070 1835 1836 2553 10072
+ 0 1879
= 1 10074
= 10074 1
+ 0 1150
spec 3 1150 2553
= 10074 2
refl 1836
law 10080
subst 10079 370 1150 6462 10081
subst 10076 10077 1150 10078 10082
subst 10075 1836 1150 10083 10081
subst 10069 1150 1836 10084 6462
subst 10069 1836 1835 10073 10085
mp 10067 10068 10086
intro 10087
mp 10030 10066 10088
mp 1905 2553 10089
intro 10090
gen 10091
mp 1839 2553 10092
intro 10093
dne 10094
mp 374 2553 10095
intro 10096
gen 10097
mp 1842 2553 10098
intro 10099
dne 10100
intro 10101
gen 10102
gen 10103
mp 1846 10025 10104
intro 10105
+ 5 17
= 370 10107
imp 10108 89
all 10109
imp 10110 89
= 1006 17
imp 10112 89
all 10113
imp 10114 89
= 1006 18
imp 10116 89
all 10117
imp 10118 89
imp 10119 1010
imp 10115 10120
= 1342 18
imp 10122 89
all 10123
imp 10124 89
imp 10125 1346
imp 1450 10126
all 10127
spec 1828 17 2553
spec 10128 1 10129
spec 10121 5 10130
mp 1043 10131 2553
spec 8104 1 8105
subst 1010 8 13 10133 2553
mp 10111 10132 10134
intro 10135
intro 10136
gen 10137
gen 10138
gen 10139
mp 1834 10106 10140
intro 10141
= 1006 2299
imp 10143 89
all 10144
= 1342 127
imp 10146 89
all 10147
imp 10148 89
+ 5138 1
= 10150 142
imp 10151 89
all 10152
imp 10153 89
spec 102 142 2553
subst 1656 0 17 8816 10155
intro 10156
= 128 0
imp 10158 89
all 10159
imp 10160 89
spec 1736 17 2553
+ 127 142
+ 10163 1
+ 0 142
= 10164 10165
imp 10166 89
all 10167
imp 10168 89
+ 10035 1
+ 0 5
= 10170 10171
imp 10172 89
all 10173
imp 10174 89
= 143 0
imp 10176 89
all 10177
imp 10178 89
imp 10175 10179
+ 584 1
= 10181 18
imp 10182 89
all 10183
imp 10184 89
= 1403 17
imp 10186 89
all 10187
imp 10188 89
imp 10185 10189
all 10190
spec 181 17 2553
spec 10191 0 10192
spec 10180 127 10193
= 10150 10165
imp 10195 89
all 10196
imp 10197 89
= 10164 5138
imp 10199 89
all 10200
imp 10201 89
+ 3517 1
= 10203 3475
imp 10204 89
all 10205
imp 10206 89
= 4542 5
imp 10208 89
all 10209
imp 10210 89
= 10203 5
imp 10212 89
all 10213
imp 10214 89
imp 10211 10215
imp 10207 10216
+ 0 127
= 3547 17
imp 10219 89
all 10220
imp 10221 89
= 3547 5
imp 10223 89
all 10224
imp 10225 89
imp 123 10226
imp 10222 10227
all 10228
+ 17 127
spec 140 10230 2553
spec 10229 2299 10231
spec 10217 10218 10232
= 10230 2299
= 10163 1
imp 10235 10215
spec 125 10230 2553
spec 10236 2299 10237
spec 9291 17 9292
refl 2299
law 10240
subst 5139 2299 10230 10239 10241
mp 10234 10238 10242
mp 10202 10233 10243
= 143 10165
imp 10245 89
all 10246
imp 10247 89
= 4542 285
imp 10249 89
all 10250
imp 10251 89
= 1403 5
imp 10253 89
all 10254
imp 10255 89
imp 10256 10211
imp 10252 10257
+ 3468 1
= 10259 17
imp 10260 89
all 10261
imp 10262 89
= 10259 5
imp 10264 89
all 10265
imp 10266 89
imp 123 10267
imp 10263 10268
all 10269
spec 140 2299 2553
spec 10270 127 10271
spec 10258 10218 10272
mp 10154 10273 2553
= 127 10218
= 142 1
imp 10276 10256
spec 125 127 2553
spec 10277 10218 10278
= 1 10165
spec 3 127 2553
refl 10218
law 10282
subst 10280 10218 127 10281 10283
mp 10275 10279 10284
mp 10248 10274 10285
mp 10198 10244 10286
mp 10169 10194 10287
mp 10161 10162 10288
mp 942 10157 10289
intro 10290
= 8247 142
imp 10292 89
all 10293
imp 10294 89
= 10150 1847
imp 10296 89
all 10297
imp 10298 89
= 4542 7241
imp 10300 89
all 10301
imp 10302 89
+ 7241 1
= 10304 5
imp 10305 89
all 10306
imp 10307 89
imp 10308 10211
imp 10303 10309
spec 10270 1006 10271
spec 10310 127 10311
= 2299 1006
= 5138 1
imp 10314 10211
spec 125 2299 2553
spec 10315 1006 10316
= 1 1847
refl 1006
law 10319
subst 10318 1006 2299 2553 10320
mp 10313 10317 10321
mp 10299 10312 10322
= 8033 142
imp 10324 89
all 10325
imp 10326 89
= 8247 7234
imp 10328 89
all 10329
imp 10330 89
= 10304 6224
imp 10332 89
all 10333
imp 10334 89
+ 6224 1
= 10336 5
imp 10337 89
all 10338
imp 10339 89
imp 10340 10308
imp 10335 10341
+ 9272 1
= 10343 17
imp 10344 89
all 10345
imp 10346 89
= 10343 5
imp 10348 89
all 10349
imp 10350 89
imp 123 10351
imp 10347 10352
all 10353
spec 140 1006 2553
spec 10354 1879 10355
spec 10342 127 10356
= 1403 285
imp 10358 89
all 10359
imp 10360 89
= 1562 621
imp 10362 89
all 10363
imp 10364 89
= 10304 7243
imp 10366 89
all 10367
imp 10368 89
imp 123 10369
imp 10365 10370
= 2200 628
imp 10372 89
all 10373
imp 10374 89
+ 9442 1
= 10376 7820
imp 10377 89
all 10378
imp 10379 89
imp 123 10380
imp 10375 10381
all 10382
= 2573 127
imp 10384 89
all 10385
imp 10386 89
+ 9613 1
= 10388 163
imp 10389 89
all 10390
imp 10391 89
imp 123 10392
imp 10387 10393
all 10394
all 10395
spec 172 142 2553
spec 10396 142 10397
spec 10383 1 10398
spec 10371 5 10399
spec 107 142 2553
mp 10361 10400 10401
imp 401 393
spec 221 5 2553
spec 10403 1 10404
mp 215 10405 2553
mp 219 10402 10406
mp 10331 10357 10407
= 1879 127
= 7234 1
imp 10410 10340
spec 125 1879 2553
spec 10411 127 10412
mp 10409 10413 2553
mp 10327 10408 10414
mp 10295 10323 10415
mp 10154 10291 10416
mp 10149 2553 10417
intro 10418
= 1613 142
imp 10420 89
all 10421
imp 10422 89
spec 10421 1 2553
= 7801 5138
+ 1 7243
= 10426 8605
= 7243 142
imp 10427 10428
+ 1 9442
= 10430 13
= 9442 5
imp 10431 10432
all 10433
spec 46 1342 2553
spec 10434 127 10435
spec 10429 142 10436
= 8934 1
+ 7234 1342
+ 6224 7243
= 10440 1
* 285 25
* 621 150
= 10443 1
= 10443 1613
refl 10442
law 10446
subst 10445 25 5 2553 10447
subst 10444 1847 5138 2553 10448
= 1 10443
* 621 128
+ 6224 1613
= 10451 10452
* 628 8
+ 7820 2245
= 10454 10455
all 10456
spec 74 285 2553
spec 10457 17 10458
spec 10453 1 10459
subst 10450 10442 10439 10460 10447
subst 10441 10442 5138 10449 10461
= 8934 10426
= 1 6224
refl 7234
law 10465
subst 10464 7234 142 2553 10466
refl 7801
law 10468
subst 10463 142 7234 10467 10469
subst 10438 10439 5138 10462 10470
mp 10425 10437 10471
mp 10146 10424 10472
intro 10473
mp 10423 2553 10474
intro 10475
gen 10476
mp 122 2553 10477
intro 10478
dne 10479
mp 10149 2553 10480
intro 10481
mp 215 10419 10482
intro 10483
dne 10484
mp 10149 2553 10485
intro 10486
gen 10487
mp 10145 2553 10488
intro 10489
dne 10490
mp 10115 2553 10491
intro 10492
gen 10493
mp 373 2553 10494
intro 10495
dne 10496
intro 10497
intro 10498
gen 10499
gen 10500
gen 10501
mp 1829 10142 10502
intro 10503
mp 1804 2553 2553
intro 10505
intro 10506
mp 1806 2553 10507
intro 10508
dne 10509
mp 397 2553 2553
intro 10511
intro 10512
mp 1803 10510 10513
intro 10514
dne 10515
mp 397 2553 10516
mp 1806 2553 8985
intro 10518
dne 10519
mp 525 2553 10520
imp 606 525
imp 481 10522
all 10523
imp 10524 89
imp 6912 10525
imp 10526 89
imp 10527 89
imp 7033 10528
mp 10527 2553 2553
intro 10530
intro 10531
mp 10529 2553 10532
intro 10533
dne 10534
mp 10524 2553 2553
intro 10536
intro 10537
mp 10526 10535 10538
intro 10539
dne 10540
spec 10523 1 10541
mp 606 10542 2553
mp 525 10543 2553
intro 10544
intro 10545
gen 10546
mp 1810 10521 10547
intro 10548
mp 1813 10517 10549
intro 10550
intro 10551
gen 10552
gen 10553
gen 10554
mp 1820 10504 10555
intro 10556
imp 1775 89
all 10558
imp 10559 89
imp 8026 89
all 10561
imp 10562 89
spec 10561 1 2553
imp 1946 8026
imp 1987 8056
all 10566
imp 8151 8083
all 10568
all 10569
spec 1779 127 2553
spec 10570 17 10571
spec 10567 5 10572
spec 10565 1 10573
mp 1752 10574 2553
mp 1775 10564 10575
intro 10576
mp 10563 2553 10577
intro 10578
gen 10579
mp 1754 2553 10580
intro 10581
dne 10582
mp 10560 2553 10583
intro 10584
gen 10585
mp 1757 8717 10586
intro 10587
dne 10588
mp 1796 2553 10589
intro 10590
= 5 5
imp 206 10592
+ 59 17
= 10594 17
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 201 10599
imp 10600 89
imp 361 10601
imp 10602 89
imp 10593 10603
imp 10604 89
spec 1794 5 2553
intro 4528
mp 10593 2553 10607
mp 10602 10608 8783
intro 10609
mp 10605 10606 10610
intro 10611
mp 1796 2553 10612
intro 10613
mp 207 10591 10614
intro 10615
dne 10616
gen 10617
gen 10618
mp 1798 10557 10619
intro 10620
mp 1763 2553 8820
mp 532 2553 8811
spec 1766 5 2553
mp 1751 2553 8166
intro 10625
dne 10626
mp 1749 10624 10627
intro 10628
mp 1768 10623 10629
intro 10630
intro 10631
mp 1772 10622 10632
intro 10633
intro 10634
gen 10635
gen 10636
gen 10637
gen 10638
mp 1780 10621 10639
intro 10640
spec 451 1 2553
mp 361 10642 2553
imp 7934 89
all 10644
imp 10645 89
imp 7947 89
all 10647
imp 10648 89
subst 1725 5 208 2553 4528
= 7 183
imp 10651 89
all 10652
imp 10653 89
+ 8512 5
= 10655 142
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10654 10660
imp 10661 89
imp 10662 89
all 10663
spec 429 1 2553
spec 428 17 10665
+ 8524 1
= 10667 285
imp 10668 89
imp 7567 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
= 7 667
imp 10678 89
all 10679
imp 10680 89
+ 672 1
= 10682 621
imp 10683 89
imp 10681 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
spec 10690 1 2553
imp 690 10657
imp 10694 89
spec 10672 5 2553
mp 690 2553 2553
mp 10656 10697 2553
intro 10698
mp 10695 10696 10699
intro 10700
mp 10674 10693 10701
intro 10702
mp 10692 2553 10703
intro 10704
gen 10705
mp 10658 2553 10706
intro 10707
dne 10708
intro 10709
mp 10659 2553 2553
intro 10711
intro 10712
mp 10661 2553 10713
intro 10714
dne 10715
mp 10659 10710 10716
intro 10717
mp 10654 2553 2553
intro 10719
intro 10720
mp 10661 2553 10721
intro 10722
dne 10723
mp 10654 10718 10724
intro 10725
mp 10662 10726 2553
mp 10677 2553 10727
intro 10728
gen 10729
mp 10664 10666 10730
intro 10731
dne 10732
subst 10649 208 5 10650 10733
mp 10646 2553 10734
intro 10735
gen 10736
mp 211 10643 10737
intro 10738
dne 10739
intro 10740
gen 10741
gen 10742
mp 1761 10641 10743
intro 10744
mp 102 2553 7348
spec 92 1 2553
mp 92 2553 10747
intro 2553
intro 10749
gen 10750
mp 1740 10748 10751
intro 10752
mp 1743 10746 10753
intro 10754
gen 10755
mp 1747 10745 10756
intro 10757
spec 229 1 2553
spec 228 0 10759
mp 1735 10760 2553
mp 112 10761 8711
intro 10762
gen 10763
mp 1737 10758 10764
intro 10765
imp 2277 2239
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 2253
imp 10772 89
imp 10773 89
imp 2403 10774
imp 10775 89
imp 10776 89
imp 2262 10777
imp 10778 89
imp 2204 1568
imp 2198 1568
imp 3228 2223
all 10782
all 10783
imp 10784 3248
imp 10785 89
imp 10786 89
imp 265 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 2405
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 2413
imp 10801 89
imp 10802 89
imp 10781 10803
imp 10804 89
imp 10805 89
imp 10780 10806
imp 10807 89
= 17 142
imp 10808 10809
imp 10779 10810
imp 5300 6601
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
= 2619 127
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 4192 10821
imp 2618 10822
imp 10823 89
imp 10816 10824
imp 10825 89
imp 10826 89
imp 5286 10827
imp 10828 89
imp 10829 89
imp 5285 10830
imp 10831 89
imp 3879 940
imp 2609 5380
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 4192 2624
imp 2618 10839
imp 10840 89
imp 10838 10841
imp 10842 89
imp 10843 89
imp 10833 10844
imp 10845 89
imp 10846 89
imp 2578 10847
imp 10848 89
imp 10849 1669
imp 10832 10850
all 10851
imp 2717 2934
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 2940 2732
imp 2726 10858
imp 10859 89
imp 10857 10860
imp 10861 89
imp 10862 89
imp 2932 10863
imp 10864 89
imp 10865 89
imp 2686 10866
imp 10867 89
imp 10868 8252
imp 5363 10869
all 10870
all 10871
imp 3223 1409
= 1150 827
imp 10874 89
imp 3205 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
= 2864 127
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 3267 10885
imp 2863 10886
imp 10887 89
imp 10880 10888
imp 10889 89
imp 10890 89
imp 10873 10891
imp 10892 89
imp 10893 89
imp 3190 10894
imp 10895 89
imp 2854 3261
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 3930
imp 10902 89
imp 10903 89
imp 3282 10904
imp 10905 89
imp 10906 89
imp 2823 10907
imp 10908 89
imp 10909 1669
imp 10896 10910
all 10911
all 10912
all 10913
imp 3957 1602
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
= 3050 127
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 1612 10924
imp 3049 10925
imp 10926 89
imp 10919 10927
imp 10928 89
imp 10929 89
imp 1569 10930
imp 10931 89
imp 10932 89
imp 3942 10933
imp 10934 89
imp 3040 1647
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 1612 3055
imp 3049 10941
imp 10942 89
imp 10940 10943
imp 10944 89
imp 10945 89
imp 1631 10946
imp 10947 89
imp 10948 89
imp 3009 10949
imp 10950 89
imp 10951 1669
imp 10935 10952
all 10953
all 10954
all 10955
all 10956
spec 1676 285 2553
spec 10957 142 10958
spec 10914 5 10959
spec 10872 1 10960
spec 10852 127 10961
spec 10811 17 10962
mp 1668 10963 2553
mp 1629 10964 2553
mp 7989 2553 10965
intro 10966
gen 10967
mp 1723 2553 10968
intro 10969
dne 10970
intro 10971
gen 10972
intro 10973
gen 10974
gen 10975
gen 10976
gen 10977
mp 1732 10766 10978
intro 10979
imp 1566 942
imp 1256 1586
all 10982
all 10983
imp 10984 1426
imp 10985 89
imp 10986 89
imp 265 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 1647
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 1660
imp 11001 89
imp 11002 89
imp 2263 11003
imp 11004 89
imp 11005 89
imp 10981 11006
imp 11007 89
imp 11008 89
all 11009
= 127 17
= 1438 285
imp 11012 89
imp 1600 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 10053 89
imp 1612 11019
imp 1611 11020
imp 11021 89
imp 11018 11022
imp 11023 89
imp 11024 89
imp 1569 11025
imp 11026 89
imp 11027 89
imp 1567 11028
imp 11029 89
= 1150 621
imp 11031 89
imp 10795 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
= 2245 127
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 2199 11042
imp 2186 11043
imp 11044 89
imp 11037 11045
imp 11046 89
imp 11047 89
imp 10781 11048
imp 11049 89
imp 11050 89
imp 10780 11051
imp 11052 89
imp 2237 2405
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 2413
imp 11059 89
imp 11060 89
imp 2206 11061
imp 11062 89
imp 11063 89
imp 2205 11064
imp 11065 89
= 142 127
imp 11066 11067
imp 11053 11068
imp 2577 2198
imp 3879 2198
imp 3979 2595
all 11072
all 11073
imp 11074 3999
imp 11075 89
imp 11076 89
imp 265 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
= 6445 628
imp 11086 89
imp 11085 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
= 2619 142
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 4192 11097
imp 2618 11098
imp 11099 89
imp 11092 11100
imp 11101 89
imp 11102 89
imp 11071 11103
imp 11104 89
imp 11105 89
imp 11070 11106
imp 11107 89
imp 10849 8275
imp 11108 11109
all 11110
imp 2685 3879
imp 2931 3879
imp 4733 2703
all 11114
all 11115
imp 11116 4753
imp 11117 89
imp 11118 89
imp 265 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 5342
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 5355
imp 11133 89
imp 11134 89
imp 11113 11135
imp 11136 89
imp 11137 89
imp 11112 11138
imp 11139 89
imp 10868 8300
imp 11140 11141
all 11142
all 11143
spec 10914 127 10959
spec 11144 5 11145
spec 11111 17 11146
spec 11069 1 11147
mp 11030 11148 2553
mp 11008 11149 2553
mp 11011 2553 11150
intro 11151
gen 11152
mp 11010 2553 11153
intro 11154
dne 11155
mp 37 2553 11156
intro 11157
gen 11158
mp 1697 2553 11159
intro 11160
dne 11161
intro 11162
intro 11163
gen 11164
gen 11165
gen 11166
gen 11167
mp 1721 10980 11168
intro 11169
imp 1566 89
= 8 285
imp 11172 89
all 11173
imp 11174 89
imp 11175 10276
imp 10256 11176
spec 229 127 2553
spec 11177 5 11178
imp 1600 2081
all 11180
imp 11181 1388
imp 1388 11181
imp 11183 89
imp 11182 11184
imp 1645 1646
all 11186
imp 2277 2404
all 11188
imp 10795 2928
all 11190
imp 11191 8484
imp 8484 11191
imp 11193 89
imp 11192 11194
imp 11195 89
imp 2287 11196
imp 11189 11197
imp 2199 11198
imp 2186 11199
imp 2609 5379
all 11201
imp 11085 2190
all 11203
= 1562 17
imp 11205 89
all 11206
imp 11207 89
imp 11204 11208
imp 11208 11204
imp 11210 89
imp 11209 11211
imp 11212 89
imp 2624 11213
imp 11202 11214
imp 4192 11215
imp 2618 11216
all 11217
imp 2717 994
all 11219
imp 11127 606
all 11221
= 2200 17
imp 11223 89
all 11224
imp 11225 89
imp 11222 11226
imp 11226 11222
imp 11228 89
imp 11227 11229
imp 11230 89
imp 2732 11231
imp 11220 11232
imp 1005 11233
imp 2726 11234
all 11235
all 11236
imp 2854 994
all 11238
imp 3205 606
all 11240
imp 11241 1388
imp 1388 11241
imp 11243 89
imp 11242 11244
imp 11245 89
imp 2869 11246
imp 11239 11247
imp 1005 11248
imp 2863 11249
all 11250
all 11251
all 11252
spec 1401 285 2553
spec 11253 127 11254
spec 11237 142 11255
spec 11218 5 11256
spec 11200 1 11257
= 2200 5
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11263 8269
spec 351 285 2553
spec 11264 51 11265
mp 11171 11266 2553
mp 1611 11258 11267
mp 1612 11268 2553
imp 2421 11189
imp 10849 11202
all 11271
imp 2743 11220
all 11273
all 11274
spec 1474 285 2553
spec 11275 142 11276
spec 11272 5 11277
spec 11270 1 11278
mp 1668 11279 2553
mp 11187 11269 11280
imp 2421 2412
imp 10849 10840
all 11283
imp 2743 2734
all 11285
all 11286
spec 1479 285 2553
spec 11287 142 11288
spec 11284 5 11289
spec 11282 1 11290
mp 1668 11291 2553
mp 1611 11292 11267
mp 1612 11293 2553
mp 1657 11281 11294
mp 11182 2553 2553
intro 11296
intro 11297
mp 11185 11295 11298
intro 11299
dne 11300
imp 10808 11191
imp 2609 2190
all 11303
imp 10849 11304
all 11305
imp 2717 606
all 11307
imp 2743 11308
all 11309
all 11310
spec 1524 285 2553
spec 11311 142 11312
spec 11306 127 11313
spec 11302 17 11314
mp 1629 11315 2553
mp 11181 11301 11316
mp 1388 11179 11317
imp 1645 2081
all 11319
imp 11320 7467
imp 7467 11320
imp 11322 89
imp 11321 11323
imp 1600 1601
all 11325
imp 10795 2404
all 11327
imp 2277 2928
all 11329
imp 11330 4533
imp 4533 11330
imp 11332 89
imp 11331 11333
imp 11334 89
imp 2287 11335
imp 11328 11336
imp 2199 11337
imp 2186 11338
imp 5300 2190
all 11340
imp 11341 1388
imp 1388 11341
imp 11343 89
imp 11342 11344
imp 11345 89
imp 2624 11346
imp 11202 11347
imp 4192 11348
imp 2618 11349
all 11350
imp 5340 606
all 11352
imp 11353 10189
imp 10189 11353
imp 11355 89
imp 11354 11356
imp 11357 89
imp 2732 11358
imp 11220 11359
imp 1005 11360
imp 2726 11361
all 11362
all 11363
spec 11253 5 11254
spec 11364 142 11365
spec 11351 127 11366
spec 11339 17 11367
mp 1611 11368 11267
mp 1612 11369 2553
imp 10808 11328
spec 11272 127 11277
spec 11371 17 11372
mp 1629 11373 2553
mp 11326 11370 11374
imp 10808 2412
spec 11284 127 11289
spec 11376 17 11377
mp 1629 11378 2553
mp 1611 11379 11267
mp 1612 11380 2553
mp 1618 11375 11381
mp 11321 2553 2553
intro 11383
intro 11384
mp 11324 11382 11385
intro 11386
dne 11387
imp 2421 11330
spec 11306 5 11313
spec 11389 1 11390
mp 1668 11391 2553
mp 11320 11388 11392
mp 7467 11318 11393
mp 1669 2553 11394
intro 11395
imp 1645 1534
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 1540 1657
imp 1611 11402
imp 11403 89
imp 11401 11404
imp 11405 89
imp 11406 89
imp 1532 11407
imp 11408 89
imp 11409 89
imp 1630 11410
imp 11411 89
imp 1531 942
imp 2277 1534
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 1540 2287
imp 2186 11419
imp 11420 89
imp 11418 11421
imp 11422 89
imp 11423 89
imp 11413 11424
imp 11425 89
imp 11426 89
imp 2262 11427
imp 11428 89
imp 11429 942
imp 2609 1534
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 1540 2624
imp 2618 11436
imp 11437 89
imp 11435 11438
imp 11439 89
imp 11440 89
imp 1532 11441
imp 11442 89
imp 11443 89
imp 2578 11444
imp 11445 89
imp 11446 940
all 11447
spec 1555 285 2553
spec 11448 5 11449
spec 11430 1 11450
imp 206 942
= 1438 5
imp 11453 89
imp 2277 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 207 2250
imp 2186 11460
imp 11461 89
imp 11459 11462
imp 11463 89
imp 11464 89
imp 11452 11465
imp 11466 89
imp 11467 89
imp 2262 11468
imp 11469 89
subst 11470 142 0 2553 2553
mp 11412 11451 11471
subst 1725 5 0 11472 4528
imp 1531 1409
imp 7341 89
imp 1600 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 1540 1618
imp 1611 11481
imp 11482 89
imp 11480 11483
imp 11484 89
imp 11485 89
imp 11474 11486
imp 11487 89
imp 11488 89
imp 1567 11489
imp 11490 89
imp 1531 1568
imp 10795 1534
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 11421
imp 11498 89
imp 11499 89
imp 11492 11500
imp 11501 89
imp 11502 89
imp 10780 11503
imp 11504 89
imp 11505 1568
spec 11448 127 11449
spec 11506 17 11507
imp 206 1568
= 6445 5
imp 11510 89
imp 10795 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
= 2245 142
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
imp 207 11521
imp 2186 11522
imp 11523 89
imp 11516 11524
imp 11525 89
imp 11526 89
imp 11509 11527
imp 11528 89
imp 11529 89
imp 10780 11530
imp 11531 89
subst 11532 142 0 2553 2553
mp 11491 11508 11533
subst 10276 0 5 11473 11534
mp 1669 2553 11535
intro 11536
mp 1612 11396 11537
intro 11538
dne 11539
mp 1669 2553 11540
intro 11541
imp 2421 2262
imp 10849 2578
all 11544
imp 2743 2686
all 11546
all 11547
spec 1560 285 2553
spec 11548 142 11549
spec 11545 5 11550
spec 11543 1 11551
mp 1668 11552 2553
mp 1566 11553 2553
subst 1725 5 0 11554 4528
imp 10808 10780
spec 11545 127 11550
spec 11556 17 11557
mp 1629 11558 2553
mp 1566 11559 2553
subst 10276 0 5 11555 11560
mp 1669 2553 11561
intro 11562
mp 11171 11542 11563
intro 11564
dne 11565
intro 11566
intro 11567
gen 11568
gen 11569
gen 11570
gen 11571
gen 11572
gen 11573
mp 1677 11170 11574
intro 11575
mp 939 2553 2553
intro 11577
mp 1013 2553 2553
intro 11579
intro 11580
mp 1015 2553 11581
intro 11582
dne 11583
mp 1013 11578 11584
intro 11585
mp 1000 2553 2553
intro 11587
intro 11588
mp 1015 2553 11589
intro 11590
dne 11591
mp 1000 11586 11592
intro 11593
mp 1016 2553 2553
intro 11595
intro 11596
mp 1018 2553 11597
intro 11598
dne 11599
mp 1016 11594 11600
intro 11601
mp 943 2553 2553
intro 11603
intro 11604
mp 1018 2553 11605
intro 11606
dne 11607
mp 943 11602 11608
intro 11609
mp 1019 2553 2553
intro 11611
intro 11612
mp 1021 2553 11613
intro 11614
dne 11615
mp 1019 11610 11616
intro 11617
mp 941 2553 2553
intro 11619
intro 11620
mp 1021 2553 11621
intro 11622
dne 11623
mp 941 11618 11624
intro 11625
mp 1022 11626 2553
intro 11627
intro 11628
gen 11629
gen 11630
gen 11631
gen 11632
mp 1561 11576 11633
intro 11634
mp 1531 2553 3864
intro 11636
mp 1543 2553 2553
intro 11638
intro 11639
mp 1545 2553 11640
intro 11641
dne 11642
mp 1543 11637 11643
intro 11644
mp 1539 2553 2553
intro 11646
intro 11647
mp 1545 2553 11648
intro 11649
dne 11650
mp 1539 11645 11651
intro 11652
mp 1546 2553 2553
intro 11654
intro 11655
mp 1548 2553 11656
intro 11657
dne 11658
mp 1546 11653 11659
intro 11660
mp 1532 2553 2553
intro 11662
intro 11663
mp 1548 2553 11664
intro 11665
dne 11666
mp 1532 11661 11667
intro 11668
mp 1549 2553 2553
intro 11670
intro 11671
mp 1551 2553 11672
intro 11673
dne 11674
mp 1549 11669 11675
intro 11676
mp 1530 2553 2553
intro 11678
intro 11679
mp 1551 2553 11680
intro 11681
dne 11682
mp 1530 11677 11683
intro 11684
mp 1552 11685 2553
intro 11686
gen 11687
gen 11688
gen 11689
mp 1556 11635 11690
intro 11691
spec 604 5 2553
imp 1437 1439
imp 1629 11694
imp 10795 2239
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 2253
imp 11701 89
imp 11702 89
imp 10781 11703
imp 11704 89
imp 11705 89
imp 10780 11706
imp 11707 89
imp 1600 1646
imp 11708 11709
all 11710
imp 3879 942
imp 5072 5302
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 5315
imp 11718 89
imp 11719 89
imp 11712 11720
imp 11721 89
imp 11722 89
imp 5058 11723
imp 11724 89
imp 2439 2404
imp 11725 11726
all 11727
all 11728
imp 2685 942
imp 1256 2703
all 11731
all 11732
imp 11733 1426
imp 11734 89
imp 11735 89
imp 265 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 1440
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
= 2727 17
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 1446 11754
imp 2726 11755
imp 11756 89
imp 11749 11757
imp 11758 89
imp 11759 89
imp 1410 11760
imp 11761 89
imp 11762 89
imp 11730 11763
imp 11764 89
imp 2609 994
imp 11765 11766
all 11767
all 11768
all 11769
spec 1468 142 2553
spec 11770 127 11771
spec 11729 17 11772
spec 11711 5 11773
spec 11695 1 11774
mp 1462 11775 2553
mp 993 11776 2553
mp 994 11693 11777
intro 11778
intro 11779
gen 11780
intro 11781
gen 11782
gen 11783
gen 11784
gen 11785
mp 1525 11692 11786
intro 11787
imp 10995 1678
all 11789
imp 3228 1586
all 11791
all 11792
imp 11793 3248
imp 11794 89
imp 11795 89
imp 265 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 481
all 11805
imp 11806 8484
imp 8484 11806
imp 11808 89
imp 11807 11809
imp 11810 89
imp 1657 11811
imp 11790 11812
imp 1446 11813
imp 1611 11814
imp 2439 1646
all 11816
imp 3979 2223
all 11818
all 11819
imp 11820 3999
imp 11821 89
imp 11822 89
imp 265 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 2081
all 11832
imp 11833 11208
imp 11208 11833
imp 11835 89
imp 11834 11836
imp 11837 89
imp 2287 11838
imp 11817 11839
imp 1612 11840
imp 2186 11841
all 11842
all 11766
imp 4733 2595
all 11845
all 11846
imp 11847 4753
imp 11848 89
imp 11849 89
imp 265 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 11858 606
all 11859
imp 11860 11226
imp 11226 11860
imp 11862 89
imp 11861 11863
imp 11864 89
imp 2624 11865
imp 11844 11866
imp 1005 11867
imp 2618 11868
all 11869
all 11870
imp 5378 606
all 11872
imp 11873 1388
imp 1388 11873
imp 11875 89
imp 11874 11876
imp 11877 89
imp 2732 11878
imp 11220 11879
imp 1005 11880
imp 2726 11881
all 11882
all 11883
all 11884
spec 1401 142 2553
spec 11885 127 11886
spec 11871 17 11887
spec 11843 5 11888
spec 11815 1 11889
mp 1308 11890 2553
mp 1005 11891 2553
imp 10995 1679
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 1446 1657
imp 1611 11898
imp 11899 89
imp 11897 11900
imp 11901 89
imp 11902 89
imp 1410 11903
imp 11904 89
imp 11905 89
imp 10981 11906
imp 11907 89
imp 11908 11790
imp 2452 11817
all 11910
imp 2635 11844
all 11912
all 11913
spec 1474 142 2553
spec 11914 17 11915
spec 11911 5 11916
spec 11909 1 11917
mp 1503 11918 2553
mp 1341 11892 11919
imp 11908 11899
imp 2452 2289
all 11922
imp 2635 2626
all 11924
all 11925
spec 1479 142 2553
spec 11926 17 11927
spec 11923 5 11928
spec 11921 1 11929
mp 1503 11930 2553
mp 1308 11931 2553
mp 1005 11932 2553
mp 1347 11920 11933
mp 1389 2553 2553
intro 11935
intro 11936
mp 1392 11934 11937
intro 11938
dne 11939
mp 1384 11940 2553
mp 1388 2553 11941
intro 11942
gen 11943
mp 1505 2553 11944
intro 11945
dne 11946
intro 11947
gen 11948
intro 11949
mp 1509 2553 11950
imp 1506 89
all 11952
imp 1645 995
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 1005 1657
imp 1611 11959
imp 11960 89
imp 11958 11961
imp 11962 89
imp 11963 89
imp 943 11964
imp 11965 89
imp 11966 89
imp 1630 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
spec 1029 17 2553
spec 11975 1 11976
imp 1259 1426
imp 11978 89
imp 11979 89
imp 265 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 525
all 11989
mp 1390 2553 2553
intro 11991
intro 11992
mp 1392 11934 11993
intro 11994
dne 11995
imp 11908 89
all 11997
imp 11998 89
imp 2455 10256
spec 12000 5 2553
spec 11997 1 2553
mp 1503 12002 2553
intro 12003
mp 11999 12001 12004
mp 1388 11996 12005
mp 1384 2553 12006
intro 12007
gen 12008
mp 1505 2553 12009
intro 12010
dne 12011
mp 11990 2553 12012
intro 12013
gen 12014
mp 11953 11977 12015
intro 12016
dne 12017
intro 12018
mp 1510 11951 12019
intro 12020
intro 12021
intro 12022
gen 12023
gen 12024
gen 12025
mp 1518 11788 12026
intro 12027
mp 1004 2553 2553
mp 1005 12029 2553
intro 12030
mp 1013 12031 11584
intro 12032
mp 1000 12033 11592
intro 12034
mp 1016 12035 11600
intro 12036
mp 943 12037 11608
intro 12038
mp 1019 12039 11616
intro 12040
mp 941 12041 11624
intro 12042
mp 1022 12043 2553
intro 12044
intro 12045
intro 12046
gen 12047
gen 12048
gen 12049
gen 12050
mp 1480 12028 12051
intro 12052
intro 11777
gen 12054
intro 12055
gen 12056
gen 12057
gen 12058
gen 12059
mp 1475 12053 12060
intro 12061
= 6409 142
imp 1413 1275
imp 12064 89
imp 12065 89
imp 265 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
= 323 1357
imp 12075 89
all 12076
imp 12077 89
+ 1362 142
= 17 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12078 12084
imp 12085 89
imp 12086 89
imp 1589 12087
imp 12088 89
imp 12089 89
imp 265 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 1600 119
imp 12098 12099
imp 10784 6273
imp 12101 89
imp 12102 89
imp 265 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 10795 119
imp 12111 12112
all 12113
imp 2598 1174
imp 12115 89
imp 12116 89
imp 265 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 2609 119
imp 12125 12126
all 12127
all 12128
spec 1190 285 2553
spec 12129 127 12130
spec 12114 1 12131
spec 12100 5 12132
mp 1437 12133 2553
mp 12074 12134 2553
subst 1601 1 5 12135 2553
intro 12136
mp 1439 2553 2553
intro 12138
intro 12139
mp 1441 2553 12140
intro 12141
dne 12142
mp 1439 12137 12143
intro 12144
mp 1437 2553 2553
intro 12146
intro 12147
mp 1441 2553 12148
intro 12149
dne 12150
mp 1437 12145 12151
intro 12152
mp 1442 12153 2553
mp 12063 2553 12154
intro 12155
gen 12156
mp 1444 2553 12157
intro 12158
dne 12159
intro 12160
mp 1453 2553 2553
intro 12162
intro 12163
mp 1455 2553 12164
intro 12165
dne 12166
mp 1453 12161 12167
intro 12168
mp 1445 2553 2553
intro 12170
intro 12171
mp 1455 2553 12172
intro 12173
dne 12174
mp 1445 12169 12175
intro 12176
mp 1456 2553 2553
intro 12178
intro 12179
mp 1458 2553 12180
intro 12181
dne 12182
mp 1456 12177 12183
intro 12184
mp 1410 2553 2553
intro 12186
intro 12187
mp 1458 2553 12188
intro 12189
dne 12190
mp 1410 12185 12191
intro 12192
mp 1459 2553 2553
intro 12194
intro 12195
mp 1461 2553 12196
intro 12197
dne 12198
mp 1459 12193 12199
intro 12200
mp 1408 2553 2553
intro 12202
intro 12203
mp 1461 2553 12204
intro 12205
dne 12206
mp 1408 12201 12207
intro 12208
mp 1462 12209 2553
intro 12210
intro 12211
gen 12212
gen 12213
gen 12214
gen 12215
gen 12216
mp 1469 12062 12217
intro 12218
imp 1339 89
all 12220
imp 787 1586
all 12222
all 12223
imp 12224 881
imp 12225 89
imp 12226 89
imp 265 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
spec 1034 142 2553
spec 12238 5 12239
imp 11804 89
all 12241
imp 787 2223
all 12243
all 12244
imp 12245 881
imp 12246 89
imp 12247 89
imp 265 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
spec 1034 285 2553
spec 12259 142 12260
= 9472 285
imp 12262 89
all 12263
imp 12264 89
= 9472 2101
imp 12266 89
all 12267
imp 12268 89
* 9637 1
= 12270 163
imp 12271 89
all 12272
imp 12273 89
imp 12274 2623
imp 1005 12275
* 161 1
= 12277 1879
imp 12278 89
all 12279
imp 12280 89
imp 12281 1039
imp 1446 12282
all 12283
spec 1303 5 2553
spec 12284 621 12285
spec 12276 17 12286
subst 7340 6409 142 2553 7346
subst 4797 6409 0 7344 12288
mp 1568 2553 12289
intro 12290
mp 2380 12287 12291
= 12270 5
imp 12293 89
all 12294
imp 12295 89
subst 12296 142 6409 12288 2553
mp 12269 12292 12297
mp 11041 2553 12298
intro 12299
= 9472 5
imp 12301 89
all 12302
imp 12303 89
= 12270 17
imp 12305 89
all 12306
imp 12307 89
imp 1039 12296
imp 12308 12309
* 9811 1
= 12311 17
imp 12312 89
all 12313
imp 12314 89
= 12311 5
imp 12316 89
all 12317
imp 12318 89
imp 1039 12319
imp 12315 12320
all 12321
spec 1047 1049 2553
spec 12322 1 12323
spec 12310 142 12324
= 184 3232
imp 12326 89
all 12327
imp 12328 89
imp 12329 1586
all 12330
all 12331
s 9811
+ 12333 1
s 893
* 12335 5
s 12336
= 12334 12337
imp 12338 89
all 12339
imp 12340 89
* 1 12337
+ 12342 9811
= 17 12343
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 12341 12348
imp 12349 89
imp 12350 89
imp 12332 12351
imp 12352 89
imp 12353 89
imp 265 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
= 323 621
imp 12363 89
all 12364
imp 12365 89
= 8519 628
imp 12367 89
all 12368
imp 12369 89
= 184 3983
imp 12371 89
all 12372
imp 12373 89
imp 12374 2223
all 12375
all 12376
* 285 1309
s 12378
+ 12379 1
s 1355
* 12381 5
s 12382
= 12380 12383
imp 12384 89
all 12385
imp 12386 89
* 1 12383
+ 12388 12378
= 17 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
imp 12396 89
imp 12377 12397
imp 12398 89
imp 12399 89
imp 265 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 11831 12296
imp 12408 12409
imp 12370 12410
= 4582 794
imp 12412 89
all 12413
imp 12414 89
= 184 4737
imp 12416 89
all 12417
imp 12418 89
imp 12419 2595
all 12420
all 12421
s 3232
* 12423 5
s 12424
= 323 12425
imp 12426 89
all 12427
imp 12428 89
* 1 12425
+ 12430 142
= 17 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12429 12436
imp 12437 89
imp 12438 89
imp 12422 12439
imp 12440 89
imp 12441 89
imp 265 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 11858 1039
imp 12450 12451
imp 12415 12452
all 12453
= 4588 127
imp 12455 89
all 12456
imp 12457 89
s 1570
= 184 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 2703
all 12464
all 12465
s 3983
* 12467 5
s 12468
= 323 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 142
= 17 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
imp 12482 89
imp 12466 12483
imp 12484 89
imp 12485 89
imp 265 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 2717 1039
imp 12494 12495
imp 12458 12496
all 12497
all 12498
imp 3597 1275
imp 12500 89
imp 12501 89
imp 265 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 2854 1039
imp 12510 12511
imp 147 12512
all 12513
all 12514
all 12515
spec 1293 621 2553
spec 12516 412 12517
spec 12499 285 12518
spec 12454 1049 12519
spec 12411 1 12520
= 1562 142
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
spec 11264 127 11265
mp 12526 12527 2553
mp 12366 12521 12528
imp 10984 1275
imp 12530 89
imp 12531 89
imp 265 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
* 127 1309
s 12541
+ 12542 1
= 12543 12383
imp 12544 89
all 12545
imp 12546 89
+ 12388 12541
= 17 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12547 12553
imp 12554 89
imp 12555 89
imp 12377 12556
imp 12557 89
imp 12558 89
imp 265 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 2237 12567
imp 787 2595
all 12569
all 12570
imp 12571 881
imp 12572 89
imp 12573 89
imp 265 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 897 2595
all 12583
all 12584
* 127 1570
s 12586
+ 12587 1
= 12588 906
imp 12589 89
all 12590
imp 12591 89
+ 911 12586
= 17 12593
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 12592 12598
imp 12599 89
imp 12600 89
imp 12585 12601
imp 12602 89
imp 12603 89
imp 265 12604
imp 12605 89
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12582 12612
all 12613
spec 934 621 2553
spec 12614 127 12615
spec 12568 5 12616
mp 12540 12617 2553
mp 12362 12529 12618
mp 11804 12619 2553
mp 12304 12325 12620
spec 11832 1 2553
mp 11804 12622 2553
mp 481 12621 12623
mp 12265 12300 12624
intro 12625
imp 2237 1601
spec 12627 5 2553
mp 12540 12628 2553
mp 12063 12626 12629
mp 89 2553 12630
intro 12631
gen 12632
mp 12242 12261 12633
intro 12634
dne 12635
mp 89 2553 12636
intro 12637
gen 12638
mp 12221 12240 12639
intro 12640
dne 12641
intro 12642
dne 12643
intro 12644
mp 1389 2553 12645
imp 10995 89
all 12647
spec 12259 17 12260
imp 1039 1010
imp 10115 12650
all 12651
spec 1047 5 2553
spec 12652 1 12653
spec 1045 142 12654
imp 11793 6273
imp 12656 89
imp 12657 89
imp 265 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
= 2200 285
imp 12667 89
all 12668
imp 12669 89
= 8519 3985
imp 12671 89
all 12672
imp 12673 89
+ 3990 285
= 17 12675
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 12674 12680
imp 12681 89
imp 12682 89
imp 11820 12683
imp 12684 89
imp 12685 89
imp 265 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 2237 1043
imp 12694 12695
imp 12670 12696
= 2573 621
imp 12698 89
all 12699
imp 12700 89
= 323 4739
imp 12702 89
all 12703
imp 12704 89
+ 4744 142
= 17 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12705 12711
imp 12712 89
imp 12713 89
imp 11847 12714
imp 12715 89
imp 12716 89
imp 265 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 6260 3248
imp 12726 89
imp 12727 89
imp 265 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 1039
imp 12725 12737
imp 12701 12738
all 12739
= 2681 127
imp 12741 89
all 12742
imp 12743 89
= 184 2579
imp 12745 89
all 12746
imp 12747 89
imp 12748 2703
all 12749
all 12750
* 12459 5
s 12752
= 323 12753
imp 12754 89
all 12755
imp 12756 89
* 1 12753
+ 12758 142
= 17 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12757 12764
imp 12765 89
imp 12766 89
imp 12751 12767
imp 12768 89
imp 12769 89
imp 265 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 12495
imp 12744 12779
all 12780
all 12781
spec 12516 285 12517
spec 12782 127 12783
spec 12740 5 12784
spec 12697 1 12785
mp 12525 12786 2553
mp 12666 12787 2553
mp 10995 12788 2553
mp 1039 12655 12789
spec 479 17 2553
spec 12627 1 2553
mp 10995 12792 2553
mp 1439 12791 12793
intro 12794
mp 481 12790 12795
mp 8933 2553 12796
intro 12797
gen 12798
mp 12648 12649 12799
intro 12800
dne 12801
intro 12802
gen 12803
intro 12804
mp 1390 12646 12805
intro 12806
intro 12807
intro 12808
intro 12809
intro 12810
gen 12811
gen 12812
gen 12813
gen 12814
gen 12815
mp 1402 12219 12816
intro 12817
spec 372 1 2553
= 142 208
imp 12820 89
all 12821
spec 213 127 2553
mp 1446 12823 2553
= 163 17
* 163 208
= 12826 235
* 161 208
* 127 208
= 12828 12829
= 161 127
imp 12830 12831
* 1214 208
= 12833 236
= 1214 5
imp 12834 12835
all 12836
spec 244 163 2553
spec 12837 17 12838
spec 12832 1 12839
= 12277 370
* 161 285
= 12842 1
* 2302 17
= 12844 1
= 1342 8673
spec 66 142 2553
spec 12846 17 12847
subst 12845 161 2096 12848 2553
= 1 12844
* 7167 17
= 12851 1
* 142 2091
= 12853 1
* 6383 142
spec 6486 142 6487
= 12842 8673
spec 6446 5 6447
refl 7397
law 12859
subst 12857 163 6383 12858 12860
= 1 12842
* 142 70
= 12277 12863
spec 6473 5 6474
spec 12864 142 12865
subst 12862 7397 7388 12866 12860
subst 12854 7397 12855 12861 12867
subst 12854 12855 6405 12856 12868
* 142 7234
= 12870 1006
spec 12846 5 12847
refl 7411
law 12873
subst 12871 1879 6453 12872 12874
* 7167 1
* 142 1342
= 12876 12877
spec 6473 142 6474
spec 12878 5 12879
subst 12852 7411 7388 12875 12880
subst 12852 7388 6405 12869 12881
= 12844 1438
spec 12846 127 12847
refl 7371
law 12885
subst 12883 1973 6404 12884 12886
subst 12845 7385 6405 12882 12887
subst 12850 7371 6405 12888 12886
subst 12843 12855 6405 12856 12861
subst 12843 6405 7371 12889 12890
subst 12843 7371 2096 12849 12891
subst 12841 142 208 2553 12892
mp 12827 12840 12893
mp 12825 2553 12894
intro 12895
gen 12896
mp 12822 12824 12897
intro 12898
dne 12899
mp 1036 12819 12900
intro 12901
mp 374 2553 12902
intro 12903
gen 12904
mp 1298 2553 12905
intro 12906
dne 12907
intro 12908
intro 12909
gen 12910
gen 12911
gen 12912
mp 1304 12818 12913
intro 12914
spec 12259 1 12260
= 8519 1357
imp 12917 89
all 12918
imp 12919 89
+ 1362 285
= 17 12921
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 12920 12926
imp 12927 89
imp 12928 89
imp 1589 12929
imp 12930 89
imp 12931 89
imp 265 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
= 6226 1357
imp 12941 89
all 12942
imp 12943 89
+ 1362 6224
= 17 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12944 12950
imp 12951 89
imp 12952 89
imp 1589 12953
imp 12954 89
imp 12955 89
imp 265 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
* 628 142
s 12965
+ 12966 1
= 12967 3234
imp 12968 89
all 12969
imp 12970 89
+ 3239 12965
= 17 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12971 12977
imp 12978 89
imp 12979 89
imp 10784 12980
imp 12981 89
imp 12982 89
imp 265 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 10795 10069
imp 12991 12992
= 323 3985
imp 12994 89
all 12995
imp 12996 89
+ 3990 142
= 17 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12997 13003
imp 13004 89
imp 13005 89
imp 11074 13006
imp 13007 89
imp 13008 89
imp 265 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 11085 119
imp 13017 13018
all 13019
imp 2706 1174
imp 13021 89
imp 13022 89
imp 265 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 2717 119
imp 13031 13032
all 13033
all 13034
spec 1190 621 2553
spec 13035 142 13036
spec 13020 370 13037
spec 12993 17 13038
imp 620 2223
all 13040
all 13041
s 8524
= 12967 13043
imp 13044 89
all 13045
imp 13046 89
* 1 13043
+ 13048 12965
= 17 13049
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 13047 13054
imp 13055 89
imp 13056 89
imp 13042 13057
imp 13058 89
imp 13059 89
imp 265 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
+ 1570 628
= 184 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 2223
all 13074
all 13075
s 9272
+ 13077 1
+ 827 285
s 13079
* 13080 5
s 13081
= 13078 13082
imp 13083 89
all 13084
imp 13085 89
* 1 13082
+ 13087 9272
= 17 13088
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
imp 13086 13093
imp 13094 89
imp 13095 89
imp 13076 13096
imp 13097 89
imp 13098 89
imp 265 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 2439 13107
imp 6220 2595
all 13109
all 13110
s 8311
+ 13112 1
= 13113 6230
imp 13114 89
all 13115
imp 13116 89
+ 6235 8311
= 17 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13117 13123
imp 13124 89
imp 13125 89
imp 13111 13126
imp 13127 89
imp 13128 89
imp 265 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 12582 13137
all 13138
= 4582 3234
imp 13140 89
all 13141
imp 13142 89
+ 3239 621
= 17 13144
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 13143 13149
imp 13150 89
imp 13151 89
imp 11793 13152
imp 13153 89
imp 13154 89
imp 265 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 787 2703
all 13164
all 13165
imp 13166 881
imp 13167 89
imp 13168 89
imp 265 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 6303 2703
all 13178
all 13179
imp 13180 6324
imp 13181 89
imp 13182 89
imp 265 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13177 13191
all 13192
all 13193
imp 11831 13194
imp 1210 2840
all 13196
all 13197
imp 13198 1234
imp 13199 89
imp 13200 89
imp 265 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
imp 6215 13209
all 13210
all 13211
imp 12582 13212
all 13213
spec 1251 621 2553
spec 13214 285 13215
spec 13195 127 13216
mp 13163 13217 2553
spec 13139 5 13218
spec 13108 1 13219
mp 12235 13220 2553
subst 13068 584 142 2553 13221
mp 12964 13039 13222
mp 12940 13223 2553
= 370 370
= 1006 1879
imp 13226 89
spec 13227 1 2553
mp 13225 13228 7297
intro 13229
subst 1346 370 17 13224 13230
mp 1905 2553 13231
intro 13232
gen 13233
mp 12237 12916 13234
intro 13235
dne 13236
mp 374 2553 13237
intro 13238
gen 13239
mp 146 2553 13240
intro 13241
dne 13242
intro 13243
intro 13244
intro 13245
gen 13246
gen 13247
gen 13248
gen 13249
gen 13250
mp 1294 12915 13251
intro 13252
imp 897 963
all 13254
all 13255
imp 13256 1108
imp 13257 89
imp 13258 89
imp 265 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
+ 794 893
= 184 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 963
all 13273
all 13274
+ 621 322
s 13276
* 13277 5
s 13278
= 1216 13279
imp 13280 89
all 13281
imp 13282 89
* 1 13279
+ 13284 1214
= 17 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13283 13290
imp 13291 89
imp 13292 89
imp 13275 13293
imp 13294 89
imp 13295 89
imp 265 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13267 13304
all 13305
imp 1247 13306
all 13307
imp 269 1135
all 13309
all 13310
imp 13311 1080
imp 13312 89
imp 13313 89
imp 265 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
= 184 4882
imp 13323 89
all 13324
imp 13325 89
imp 13326 1135
all 13327
all 13328
* 4932 5
s 13330
= 6146 13331
imp 13332 89
all 13333
imp 13334 89
* 1 13331
+ 13336 1973
= 17 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13335 13342
imp 13343 89
imp 13344 89
imp 13329 13345
imp 13346 89
imp 13347 89
imp 265 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 13322 13356
all 13357
ind 1247
+ 794 0
= 184 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 963
all 13365
all 13366
* 4881 5
s 13368
= 769 13369
imp 13370 89
all 13371
imp 13372 89
* 1 13369
+ 13374 127
= 17 13375
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 13373 13380
imp 13381 89
imp 13382 89
imp 13367 13383
imp 13384 89
imp 13385 89
imp 265 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
= 1 69
imp 269 963
all 13396
all 13397
imp 13398 1080
imp 13399 89
imp 13400 89
imp 265 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 1092
spec 1094 127 2553
spec 13410 1 13411
mp 13322 13412 2553
subst 7529 1 51 13413 8778
spec 53 5 2553
subst 7505 51 1 13414 13415
refl 59
law 13417
subst 13395 59 5 13416 13418
imp 620 963
all 13420
all 13421
= 8519 13043
imp 13423 89
all 13424
imp 13425 89
+ 13048 285
= 17 13427
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13426 13432
imp 13433 89
imp 13434 89
imp 13422 13435
imp 13436 89
imp 13437 89
imp 265 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
+ 17 0
= 1 7978
add0 17
law 13449
refl 13447
law 13451
subst 13448 13447 17 13450 13452
subst 13446 17 13447 13453 2553
subst 13394 5 59 13419 13454
intro 13455
gen 13456
mp 13358 13359 13457
= 5 8673
imp 13459 89
imp 1339 13460
imp 13461 89
imp 13462 89
all 13463
= 184 1355
imp 13465 89
all 13466
imp 13467 89
imp 13468 1325
all 13469
all 13470
s 667
* 13472 5
s 13473
= 769 13474
imp 13475 89
all 13476
imp 13477 89
* 1 13474
+ 13479 127
= 17 13480
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 13478 13485
imp 13486 89
imp 13487 89
imp 13471 13488
imp 13489 89
imp 13490 89
imp 265 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
= 5 9309
imp 13500 89
imp 10995 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13499 13506
imp 897 1586
all 13508
all 13509
imp 13510 1108
imp 13511 89
imp 13512 89
imp 265 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
= 5 9302
imp 13522 89
imp 2439 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13521 13528
all 13529
spec 1160 142 2553
spec 13530 5 13531
spec 13507 1 13532
mp 13267 13533 2553
+ 827 1355
= 184 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 1325
all 13540
all 13541
* 621 142
s 13543
+ 13544 1
+ 628 667
s 13546
* 13547 5
s 13548
= 13545 13549
imp 13550 89
all 13551
imp 13552 89
* 1 13549
+ 13554 13543
= 17 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13553 13560
imp 13561 89
imp 13562 89
imp 13542 13563
imp 13564 89
imp 13565 89
imp 265 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
+ 1309 3232
= 184 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 1586
all 13580
all 13581
s 13268
* 13583 5
s 13584
= 769 13585
imp 13586 89
all 13587
imp 13588 89
* 1 13585
+ 13590 127
= 17 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13589 13596
imp 13597 89
imp 13598 89
imp 13582 13599
imp 13600 89
imp 13601 89
imp 265 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
* 370 285
* 1879 621
= 13612 1
* 127 8673
* 142 1049
= 13615 1006
subst 1725 5 8673 2553 4528
refl 13614
law 13618
subst 13616 8673 5 13617 13619
* 1 901
= 1 13615
= 13615 1
* 1150 285
spec 6456 285 6457
= 13612 9309
refl 13611
law 13627
subst 13626 370 1150 6462 13628
= 1 13612
spec 6469 285 6475
subst 13630 13611 13614 13631 13628
subst 13623 13611 13624 13629 13632
subst 13623 13624 13621 13625 13633
subst 13622 13614 13621 13634 13619
subst 13613 13624 13621 13625 13629
subst 13613 13621 13614 13635 13636
subst 13613 13614 163 13620 13637
imp 620 1586
all 13639
all 13640
* 12965 827
s 13642
+ 13643 1
= 13644 13043
imp 13645 89
all 13646
imp 13647 89
+ 13048 13642
= 17 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13648 13654
imp 13655 89
imp 13656 89
imp 13641 13657
imp 13658 89
imp 13659 89
imp 265 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
s 148
+ 142 183
+ 285 127
s 13671
= 13672 1
+ 51 9954
+ 285 412
= 1 13675
= 13675 1
+ 51 17
+ 142 13678
+ 51 127
+ 285 13680
= 13681 1
+ 51 148
+ 51 13671
= 13684 328
spec 4925 17 4926
refl 13683
law 13687
subst 13685 148 9954 13686 13688
spec 3529 17 3535
subst 13682 13683 13674 13689 13690
= 13675 1403
= 412 1
+ 17 51
spec 9696 51 9697
= 1 3162
= 3162 1
s 13447
s 7978
= 13699 208
refl 13698
law 13701
subst 13700 13447 17 13450 13702
addS 17 0
law 13704
subst 13697 13698 183 13703 13705
refl 13694
law 13707
subst 13696 13694 183 13706 13708
subst 13693 13694 13678 13695 13709
refl 13670
law 13711
subst 13692 183 13678 13710 13712
subst 13677 13679 13674 13691 13713
subst 13676 13670 13674 13714 13712
+ 9954 51
+ 127 285
+ 13717 51
= 13718 1
+ 17 4921
+ 127 328
+ 51 128
= 13721 13722
+ 142 8
+ 5 143
= 13724 13725
all 13726
spec 34 17 2553
spec 13727 51 13728
spec 13723 142 13729
+ 17 2521
+ 127 2481
= 13732 128
refl 13731
law 13734
subst 13733 2521 4921 4927 13735
+ 13717 1
+ 127 1403
= 13737 13738
= 10170 13724
all 13740
spec 23 17 2553
spec 13741 142 13742
spec 13739 51 13743
subst 13719 13731 13720 13736 13744
subst 13719 13720 13674 13730 13745
s 9954
= 1 13718
+ 9954 0
s 13749
+ 13717 0
s 13751
= 13752 208
add0 9954
law 13754
refl 13750
law 13756
subst 13753 13749 9954 13755 13757
addS 9954 0
law 13759
subst 13719 13750 13747 13758 13760
refl 13716
law 13762
subst 13748 13716 13747 13761 13763
= 13672 208
refl 13669
law 13766
subst 13765 148 9954 13686 13767
subst 13673 13747 13716 13764 13768
subst 13673 13716 13674 13746 13769
subst 13673 13674 13670 13715 13770
+ 827 628
= 184 13772
imp 13773 89
all 13774
imp 13775 89
imp 13776 1325
all 13777
all 13778
+ 628 285
s 13780
* 13781 5
s 13782
= 6226 13783
imp 13784 89
all 13785
imp 13786 89
* 1 13783
+ 13788 6224
= 17 13789
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 13787 13794
imp 13795 89
imp 13796 89
imp 13779 13797
imp 13798 89
imp 13799 89
imp 265 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
+ 1309 794
= 184 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 1586
all 13814
all 13815
s 1206
* 13817 5
s 13818
= 769 13819
imp 13820 89
all 13821
imp 13822 89
* 1 13819
+ 13824 127
= 17 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13823 13830
imp 13831 89
imp 13832 89
imp 13816 13833
imp 13834 89
imp 13835 89
imp 265 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
s 13809
= 184 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 1586
all 13850
all 13851
s 9773
+ 13853 1
s 13817
* 13855 5
s 13856
= 13854 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 9773
= 17 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
imp 13870 89
imp 13852 13871
imp 13872 89
imp 13873 89
imp 265 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13844 13882
imp 897 2223
all 13884
all 13885
= 12543 906
imp 13887 89
all 13888
imp 13889 89
+ 911 12541
= 17 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13890 13896
imp 13897 89
imp 13898 89
imp 13886 13899
imp 13900 89
imp 13901 89
imp 265 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 12256 13910
all 13911
spec 934 285 2553
spec 13912 148 13913
spec 13883 370 13914
= 13078 13819
imp 13916 89
all 13917
imp 13918 89
+ 13824 9272
= 17 13920
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 13919 13925
imp 13926 89
imp 13927 89
imp 13816 13928
imp 13929 89
imp 13930 89
imp 265 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 10995 13939
spec 13940 1 2553
mp 1339 13941 2553
mp 13808 13915 13942
subst 13668 13669 13670 13771 13943
subst 13610 13611 163 13638 13944
intro 13945
mp 13459 2553 2553
intro 13947
intro 13948
mp 13461 2553 13949
intro 13950
dne 13951
mp 13459 13946 13952
intro 13953
mp 1339 2553 2553
intro 13955
intro 13956
mp 13461 2553 13957
intro 13958
dne 13959
mp 1339 13954 13960
intro 13961
mp 13462 13962 2553
mp 13574 2553 13963
intro 13964
gen 13965
mp 13464 13534 13966
intro 13967
dne 13968
intro 13969
gen 13970
intro 13971
gen 13972
mp 13308 13458 13973
intro 13974
gen 13975
gen 13976
gen 13977
mp 1252 13253 13978
intro 13979
imp 13468 1135
all 13981
all 13982
= 323 13474
imp 13984 89
all 13985
imp 13986 89
+ 13479 142
= 17 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
imp 13995 89
imp 13983 13996
imp 13997 89
imp 13998 89
imp 265 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 13983 13488
imp 14008 89
imp 14009 89
imp 265 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 119
imp 14007 14019
all 14020
all 14021
imp 1189 14022
all 14023
imp 269 877
all 14025
all 14026
= 323 252
imp 14028 89
all 14029
imp 14030 89
+ 257 142
= 17 14032
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 14031 14037
imp 14038 89
imp 14039 89
imp 14027 14040
imp 14041 89
imp 14042 89
imp 265 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14027 1080
imp 14052 89
imp 14053 89
imp 265 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 119
imp 14051 14063
all 14064
all 14065
ind 1189
imp 13322 1092
spec 1094 17 2553
spec 14068 1 14069
mp 14062 14070 2553
subst 7529 1 51 14071 8778
spec 14068 5 14069
mp 14051 14073 2553
subst 1988 51 1 14072 14074
intro 14075
intro 14076
gen 14077
gen 14078
mp 14066 14067 14079
= 17 6445
imp 14081 89
imp 11988 14082
imp 14083 89
imp 14084 89
all 14085
imp 12329 963
all 14087
all 14088
= 769 12337
imp 14090 89
all 14091
imp 14092 89
+ 12342 127
= 17 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14093 14099
imp 14100 89
imp 14101 89
imp 14089 14102
imp 14103 89
imp 14104 89
imp 265 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 1382 13460
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14113 14118
imp 897 1325
all 14120
all 14121
imp 14122 1108
imp 14123 89
imp 14124 89
imp 265 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 1645 13501
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14133 14138
all 14139
spec 1160 127 2553
spec 14140 17 14141
spec 14119 5 14142
mp 14007 14143 2553
= 17 8673
imp 14145 89
imp 1382 14146
imp 14147 89
imp 14148 89
all 14149
= 323 12337
imp 14151 89
all 14152
imp 14153 89
+ 12342 142
= 17 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14154 14160
imp 14161 89
imp 14162 89
imp 14089 14163
imp 14164 89
imp 14165 89
imp 265 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 12374 1325
all 14175
all 14176
= 769 12383
imp 14178 89
all 14179
imp 14180 89
+ 12388 127
= 17 14182
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 14181 14187
imp 14188 89
imp 14189 89
imp 14177 14190
imp 14191 89
imp 14192 89
imp 265 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 11804 13501
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14201 14206
spec 13530 127 13531
spec 14207 5 14208
mp 14174 14209 2553
= 9283 1
mp 14145 2553 2553
intro 14212
intro 14213
mp 14147 2553 14214
intro 14215
dne 14216
subst 1762 17 8673 14217 8815
= 9283 9309
imp 1354 12087
imp 14220 89
imp 14221 89
imp 265 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
= 8519 3234
imp 14231 89
all 14232
imp 14233 89
+ 3239 285
= 17 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 14234 14240
imp 14241 89
imp 14242 89
imp 11793 14243
imp 14244 89
imp 14245 89
imp 265 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 11804 1988
imp 14254 14255
imp 11820 13006
imp 14257 89
imp 14258 89
imp 265 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 11831 119
imp 14267 14268
all 14269
spec 14270 5 2553
spec 14256 1 14271
= 127 286
imp 14273 89
imp 14230 14274
mp 14230 2553 2553
intro 14276
intro 14277
mp 14275 2553 14278
intro 14279
dne 14280
mp 14230 14272 14281
mp 1382 2553 2553
intro 14283
intro 14284
mp 14147 2553 14285
intro 14286
dne 14287
mp 1382 14282 14288
refl 286
law 14290
subst 14219 5 1 14289 14291
subst 14211 8673 17 14218 14292
mp 14273 2553 2553
intro 14294
intro 14295
mp 14275 2553 14296
intro 14297
dne 14298
subst 10276 286 17 14293 14299
mp 11011 2553 14300
intro 14301
gen 14302
mp 14150 14210 14303
intro 14304
dne 14305
mp 37 2553 14306
intro 14307
gen 14308
mp 14086 14144 14309
intro 14310
dne 14311
intro 14312
intro 14313
gen 14314
gen 14315
intro 14316
gen 14317
mp 14024 14080 14318
gen 14319
mp 1191 13980 14320
intro 14321
imp 14086 89
= 127 8673
imp 14324 89
imp 1382 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
* 667 17
s 14331
= 7 14332
imp 14333 89
all 14334
imp 14335 89
* 1 14332
+ 14337 5
= 127 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14336 14343
imp 14344 89
imp 14345 89
all 14346
= 285 277
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 275 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
all 14357
spec 449 5 2553
spec 14358 1 14359
spec 447 127 14360
= 142 9309
imp 14362 89
imp 11804 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
spec 14366 1 2553
= 142 258
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 256 14374
imp 14375 89
= 621 277
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 275 14381
imp 14382 89
= 621 955
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
imp 954 14388
imp 14389 89
imp 14383 14390
imp 1256 14391
all 14392
all 14393
= 184 1261
imp 14395 89
all 14396
imp 14397 89
+ 1266 17
= 142 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
imp 14406 89
imp 14394 14407
imp 14408 89
imp 14409 89
imp 14376 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
spec 1380 17 2553
* 51 17
s 14417
= 250 14418
imp 14419 89
all 14420
imp 14421 89
* 1 14418
+ 14423 51
= 127 14424
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
imp 14422 14429
imp 14430 89
* 289 142
s 14432
= 1122 14433
imp 14434 89
all 14435
imp 14436 89
* 1 14433
+ 14438 1120
= 285 14439
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 14437 14444
imp 14445 89
imp 851 14446
imp 947 14447
all 14448
all 14449
imp 14450 14346
imp 14451 89
imp 14452 89
imp 14431 14453
imp 14454 89
spec 14413 5 2553
mp 14431 2553 2553
= 769 3232
imp 14458 89
all 14459
imp 14460 89
= 7 493
imp 14462 89
all 14463
imp 14464 89
* 1 493
+ 14466 5
= 621 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14465 14472
imp 14473 89
s 412
* 14475 285
s 14476
= 950 14477
imp 14478 89
all 14479
imp 14480 89
* 1 14477
+ 14482 948
= 621 14483
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 14481 14488
imp 14489 89
imp 14474 14490
imp 14461 14491
* 289 621
s 14493
= 1312 14494
imp 14495 89
all 14496
imp 14497 89
* 1 14494
+ 14499 1310
= 628 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14498 14505
imp 14506 89
imp 637 14507
imp 12374 14508
all 14509
spec 14510 5 2553
spec 14492 1 14511
= 2200 1355
imp 14513 89
all 14514
imp 14515 89
= 2573 5
imp 14517 89
all 14518
imp 14519 89
imp 14520 7583
imp 8285 14521
= 323 17
imp 14523 89
all 14524
imp 14525 89
imp 123 4919
imp 14526 14527
all 14528
spec 140 6 2553
spec 14529 621 14530
spec 14522 893 14531
mp 947 14532 2553
spec 117 621 2553
mp 14516 14533 14534
mp 13468 14512 14535
mp 851 14536 2553
intro 14537
intro 14538
gen 14539
gen 14540
mp 14450 2553 14541
mp 14345 14542 2553
intro 14543
mp 14452 14457 14544
intro 14545
mp 14455 14456 14546
intro 14547
mp 14415 14416 14548
intro 14549
mp 1382 2553 14550
* 13472 17
s 14552
= 1051 14553
imp 14554 89
all 14555
imp 14556 89
* 1 14553
+ 14558 1049
= 127 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14557 14564
imp 14565 89
= 323 14553
imp 14567 89
all 14568
imp 14569 89
+ 14558 142
= 127 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
* 12335 127
s 14579
= 8519 14580
imp 14581 89
all 14582
imp 14583 89
* 1 14580
+ 14585 285
= 142 14586
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 14584 14591
imp 14592 89
= 7 14580
imp 14594 89
all 14595
imp 14596 89
+ 14585 5
= 142 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14597 14603
imp 14604 89
imp 14605 10276
imp 14593 14606
* 12381 142
s 14608
= 184 14609
imp 14610 89
all 14611
imp 14612 89
* 1 14609
+ 14614 17
= 285 14615
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
imp 14613 14620
imp 14621 89
= 7 14609
imp 14623 89
all 14624
imp 14625 89
+ 14614 5
= 285 14627
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 14626 14632
imp 14633 89
imp 14634 119
imp 14622 14635
all 14636
= 184 493
imp 14638 89
all 14639
imp 14640 89
+ 14466 17
= 621 14642
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
imp 14641 14647
imp 14648 89
imp 14474 119
imp 14649 14650
all 14651
all 14652
= 628 571
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 569 14658
imp 14659 89
= 628 721
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 720 14665
imp 14666 89
imp 14667 119
imp 14660 14668
all 14669
all 14670
all 14671
spec 734 17 2553
spec 14672 5 14673
spec 14653 322 14674
spec 14637 127 14675
spec 14607 8673 14676
mp 14578 14677 2553
= 8519 667
imp 14679 89
all 14680
imp 14681 89
= 4582 893
imp 14683 89
all 14684
imp 14685 89
* 893 127
s 14687
= 7 14688
imp 14689 89
all 14690
imp 14691 89
* 1 14688
+ 14693 5
= 142 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14692 14699
imp 14700 89
= 864 14580
imp 14702 89
all 14703
imp 14704 89
+ 14585 862
= 142 14706
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 14705 14711
imp 14712 89
imp 14701 14713
imp 14686 14714
imp 13468 14447
all 14716
spec 14717 142 2553
spec 14715 1 14718
spec 107 322 2553
mp 14682 14719 14720
mp 14345 14721 2553
mp 14566 14678 14722
mp 14324 14551 14723
intro 14724
mp 14327 14369 14725
intro 14726
mp 14368 2553 14727
intro 14728
gen 14729
mp 14347 14361 14730
intro 14731
dne 14732
intro 14733
mp 1107 2553 2553
intro 14735
intro 14736
mp 1109 2553 14737
intro 14738
dne 14739
mp 1107 14734 14740
intro 14741
mp 900 2553 2553
intro 14743
intro 14744
mp 1109 2553 14745
intro 14746
dne 14747
mp 900 14742 14748
intro 14749
mp 1110 2553 2553
intro 14751
intro 14752
mp 1112 2553 14753
intro 14754
dne 14755
mp 1110 14750 14756
intro 14757
mp 265 2553 2553
intro 14759
intro 14760
mp 1112 2553 14761
intro 14762
dne 14763
mp 265 14758 14764
intro 14765
mp 1113 14766 2553
mp 14330 2553 14767
intro 14768
gen 14769
mp 1115 2553 14770
intro 14771
dne 14772
mp 14323 2553 14773
intro 14774
gen 14775
mp 1118 2553 14776
intro 14777
dne 14778
intro 14779
gen 14780
gen 14781
gen 14782
mp 1161 14322 14783
intro 14784
= 5 51
= 17 51
= 323 14418
imp 14788 89
all 14789
imp 14790 89
+ 14423 142
= 127 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14791 14797
imp 14798 89
= 7 14418
imp 14800 89
all 14801
imp 14802 89
+ 14423 5
= 127 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14803 14809
imp 14810 89
imp 14811 3299
imp 14799 14812
* 51 127
s 14814
= 184 14815
imp 14816 89
all 14817
imp 14818 89
* 1 14815
+ 14820 17
= 142 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 14819 14826
imp 14827 89
= 7 14815
imp 14829 89
all 14830
imp 14831 89
+ 14820 5
= 142 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14832 14838
imp 14839 89
imp 14840 119
imp 14828 14841
all 14842
= 621 571
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 569 14848
imp 14849 89
= 621 721
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 720 14855
imp 14856 89
imp 14857 119
imp 14850 14858
all 14859
all 14860
all 14861
spec 734 5 2553
spec 14862 1 14863
spec 732 0 14864
spec 14843 17 14865
spec 14813 51 14866
mp 1079 14867 2553
mp 265 14868 2553
intro 14869
mp 1079 2553 2553
intro 14871
intro 14872
mp 1081 2553 14873
intro 14874
dne 14875
mp 1079 14870 14876
intro 14877
mp 1067 2553 2553
intro 14879
intro 14880
mp 1081 2553 14881
intro 14882
dne 14883
mp 1067 14878 14884
intro 14885
mp 1082 2553 2553
intro 14887
intro 14888
mp 1084 2553 14889
intro 14890
dne 14891
mp 1082 14886 14892
intro 14893
mp 1084 2553 14761
intro 14895
dne 14896
mp 265 14894 14897
intro 14898
mp 1085 14899 2553
mp 14787 2553 14900
intro 14901
gen 14902
mp 1087 2553 14903
intro 14904
dne 14905
mp 14786 2553 14906
intro 14907
gen 14908
mp 1090 2553 14909
intro 14910
dne 14911
intro 14912
gen 14913
gen 14914
mp 1095 14785 14915
intro 14916
= 6468 17
spec 10147 59 2553
* 285 69
= 14920 1
* 7234 5
= 14922 1
= 14922 64
refl 6467
law 14925
subst 14924 1879 127 2553 14926
subst 14923 370 17 2553 14927
= 1 14922
* 285 70
= 7235 14930
* 7243 1
* 621 59
= 14932 14933
all 14934
spec 86 142 2553
spec 14935 5 14936
spec 14931 1 14937
subst 14929 6467 6468 14938 14926
subst 14921 6467 17 14928 14939
mp 14918 14919 14940
intro 14941
mp 10149 2553 14942
intro 14943
gen 14944
mp 373 2553 14945
intro 14946
dne 14947
mp 10115 2553 14948
intro 14949
gen 14950
mp 373 2553 14951
intro 14952
dne 14953
intro 14954
intro 14955
gen 14956
gen 14957
gen 14958
mp 1048 14917 14959
intro 14960
imp 1119 89
all 14962
imp 14963 89
imp 1033 14964
all 14965
imp 1091 89
all 14967
imp 14968 89
ind 1033
spec 14967 51 2553
spec 320 1 2553
mp 320 14971 14972
intro 14973
mp 14969 14970 14974
imp 14018 89
all 14976
imp 14977 89
spec 14976 1438 2553
s 7080
+ 14980 1
= 14981 13474
imp 14982 89
all 14983
imp 14984 89
+ 13479 7080
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14985 14991
imp 14992 89
imp 14993 89
imp 13983 14994
imp 14995 89
imp 14996 89
imp 265 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 1149 15005
s 9351
+ 15007 1
= 15008 906
imp 15009 89
all 15010
imp 15011 89
+ 911 9351
= 17 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15012 15018
imp 15019 89
imp 15020 89
imp 13256 15021
imp 15022 89
imp 15023 89
imp 265 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 1205 15032
all 15033
spec 934 17 2553
spec 15034 5 15035
spec 15006 1 15036
mp 892 15037 2553
mp 931 14979 15038
intro 15039
mp 14978 2553 15040
intro 15041
gen 15042
mp 1032 2553 15043
intro 15044
dne 15045
intro 15046
gen 15047
mp 14966 14975 15048
gen 15049
mp 1035 14961 15050
intro 15051
imp 11953 89
spec 1029 5 2553
spec 15053 1 15054
imp 1715 89
all 15056
imp 15057 89
imp 1724 89
all 15059
imp 15060 89
spec 15059 5 2553
spec 1696 1 2553
mp 1022 15063 2553
intro 15064
mp 1698 15062 15065
intro 15066
mp 15061 2553 15067
intro 15068
gen 15069
mp 1024 2553 15070
intro 15071
dne 15072
mp 15058 2553 15073
intro 15074
gen 15075
mp 1027 15055 15076
intro 15077
dne 15078
gen 15079
gen 15080
mp 1030 15052 15081
intro 15082
imp 349 15053
all 15084
all 15085
= 7 6
imp 15087 89
all 15088
imp 15089 89
imp 10654 15053
imp 349 11975
all 15092
spec 15093 208 2553
spec 15091 1 15094
spec 107 208 2553
mp 15090 15095 15096
gen 15097
intro 15098
all 15091
imp 15085 15100
all 15101
= 7 0
imp 15103 89
all 15104
imp 15105 89
imp 15106 1028
all 15107
ind 15085
spec 196 1 2553
imp 112 201
imp 269 15111
spec 7586 0 7587
spec 15112 1 15113
mp 15106 15114 2553
mp 112 15115 8711
mp 195 15110 15116
intro 15117
dne 15118
intro 15119
gen 15120
mp 15108 15109 15121
imp 1529 89
imp 939 1531
imp 940 1531
= 64 17
imp 15126 89
imp 13409 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 2380 1011
imp 1004 15133
imp 15134 89
imp 15132 15135
imp 15136 89
imp 15137 89
imp 15125 15138
imp 15139 89
imp 15140 89
imp 15124 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
spec 11952 0 2553
imp 1529 1531
= 64 5
imp 15149 89
imp 13322 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 207 1541
imp 1484 15156
imp 15157 89
imp 15155 15158
imp 15159 89
imp 15160 89
imp 8758 15161
imp 15162 89
imp 15163 89
imp 15148 15164
imp 15165 89
spec 15144 1 2553
mp 15148 2553 8773
imp 14027 309
imp 15169 89
imp 15170 89
imp 265 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 56 89
imp 15179 15180
imp 15181 89
spec 15153 51 2553
spec 320 17 2553
mp 15179 2553 15184
spec 56 1 2553
mp 56 15185 15186
intro 15187
mp 15182 15183 15188
intro 15189
mp 15155 2553 15190
mp 15157 15191 10750
intro 15192
mp 15160 8774 15193
intro 15194
mp 15163 15168 15195
intro 15196
mp 15166 15167 15197
intro 15198
mp 15146 15147 15199
intro 15200
mp 15053 2553 15201
intro 15202
imp 1645 1679
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 11900
imp 15209 89
imp 15210 89
imp 1699 15211
imp 15212 89
imp 15213 89
imp 1630 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 2439 995
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 1005 2287
imp 2186 15228
imp 15229 89
imp 15227 15230
imp 15231 89
imp 15232 89
imp 943 15233
imp 15234 89
imp 15235 89
imp 2425 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 532 15244
spec 15245 1 2553
+ 252 1
= 15247 17
imp 15248 89
all 15249
imp 15250 89
= 7 252
imp 15252 89
all 15253
imp 15254 89
= 184 14418
imp 15256 89
all 15257
imp 15258 89
+ 14418 1
= 15260 5
imp 15261 89
all 15262
imp 15263 89
imp 15264 201
imp 15259 15265
s 55
spec 7586 15267 7587
spec 15266 5 15268
= 208 15267
= 6 1
imp 15271 201
spec 125 208 2553
spec 15272 15267 15273
= 1 252
= 252 1
spec 15 1 2553
spec 14 51 15277
+ 5 51
= 1 15279
= 15279 1
+ 1 0
s 15282
s 9207
= 15284 208
add0 1
law 15286
refl 15283
law 15288
subst 15285 15282 1 15287 15289
addS 1 0
law 15291
subst 15281 15283 208 15290 15292
refl 3585
law 15294
subst 15280 3585 208 15293 15295
= 252 208
refl 15267
law 15298
subst 15297 55 1 15186 15299
subst 15276 208 3585 15296 15300
subst 15276 3585 328 15278 15301
subst 15275 15267 328 15302 15299
subst 15271 3585 328 15278 15296
subst 15271 328 15267 15303 15304
mp 15270 15274 15305
mp 15255 15269 15306
= 1983 17
imp 15308 89
all 15309
imp 15310 89
= 15247 1879
imp 15312 89
all 15313
imp 15314 89
= 15260 7234
imp 15316 89
all 15317
imp 15318 89
= 8033 5
imp 15320 89
all 15321
imp 15322 89
imp 15323 15264
imp 15319 15324
+ 14815 1
= 15326 17
imp 15327 89
all 15328
imp 15329 89
= 15326 5
imp 15331 89
all 15332
imp 15333 89
imp 123 15334
imp 15330 15335
all 15336
spec 140 15267 2553
spec 15337 370 15338
spec 15325 5 15339
= 15260 1847
imp 15341 89
all 15342
imp 15343 89
imp 123 15344
imp 332 15345
imp 1308 15346
= 15260 7243
imp 15348 89
all 15349
imp 15350 89
imp 123 15351
imp 332 15352
imp 1611 15353
all 15354
= 15260 163
imp 15356 89
all 15357
imp 15358 89
imp 123 15359
imp 332 15360
imp 1484 15361
all 15362
all 15363
spec 344 51 2553
spec 15364 127 15365
spec 15355 1 15366
spec 15347 1 15367
imp 939 89
imp 10256 89
imp 15370 1982
spec 351 127 2553
spec 15371 51 15372
mp 15369 15373 2553
mp 1004 15368 15374
= 1006 0
mul0 127
law 15377
subst 15376 0 1 8779 15378
subst 1988 370 0 15379 7298
mp 940 2553 15380
intro 15381
mp 206 15382 8713
intro 15383
mp 3826 8712 15384
mp 361 15375 15385
spec 107 1 2553
mp 107 15386 15387
mp 15315 15340 15388
imp 10069 15323
spec 125 370 2553
spec 15390 5 15391
mp 1040 15392 2553
mp 15311 15389 15393
mp 15251 15307 15394
mp 349 15246 15395
imp 2455 89
all 15397
imp 15398 89
imp 2680 89
imp 2717 5380
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 5388
imp 15406 89
imp 15407 89
imp 10833 15408
imp 15409 89
imp 15410 89
imp 2686 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
= 412 0
imp 2577 15420
imp 2198 15420
imp 12374 2595
all 15423
all 15424
imp 15425 14190
imp 15426 89
imp 15427 89
imp 265 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
imp 15436 2405
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15441 2667
imp 15442 89
imp 15443 89
imp 15422 15444
imp 15445 89
imp 15446 89
imp 15421 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
spec 15417 183 2553
= 183 0
imp 2204 15454
imp 1568 15454
imp 12329 2223
all 15457
all 15458
imp 15459 14102
imp 15460 89
imp 15461 89
imp 265 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 15470 11013
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
imp 1612 2250
imp 2186 15476
imp 15477 89
imp 15475 15478
imp 15479 89
imp 15480 89
imp 15456 15481
imp 15482 89
imp 15483 89
imp 15455 15484
imp 15485 89
spec 15450 5 2553
mp 2204 2553 2553
intro 15488
dne 15489
intro 15490
mp 15455 2553 15491
mp 1568 2553 2553
intro 15493
dne 15494
intro 15495
mp 15456 2553 15496
imp 13468 1586
all 15498
all 15499
= 13854 13474
imp 15501 89
all 15502
imp 15503 89
+ 13479 9773
= 17 15505
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 15504 15510
imp 15511 89
imp 15512 89
imp 15500 15513
imp 15514 89
imp 15515 89
imp 265 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
* 9309 5
= 15525 142
imp 15526 89
imp 15524 15527
imp 15528 89
spec 15473 9309 2553
= 12543 12337
imp 15531 89
all 15532
imp 15533 89
+ 12342 12541
= 17 15535
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
imp 15534 15540
imp 15541 89
imp 15542 89
imp 15459 15543
imp 15544 89
imp 15545 89
imp 265 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 2277 15554
spec 12614 17 12615
spec 15555 1 15556
mp 1645 15557 2553
mp 15524 2553 15558
* 862 17
= 15560 1
* 621 64
* 628 6409
= 15563 1
= 15563 2245
refl 15562
law 15566
subst 15565 64 127 2553 15567
subst 15564 6224 142 2553 15568
* 1 1049
= 1 15563
* 1 7243
* 5 9442
= 15573 59
refl 15572
law 15575
subst 15574 7243 1049 9445 15576
spec 9313 5 9314
* 1613 5
* 7820 17
= 15580 1438
refl 15579
law 15582
subst 15581 1613 9309 9319 15583
= 1 15580
spec 9326 5 9332
subst 15585 15579 15562 15586 15583
subst 15564 15579 15525 15584 15587
subst 15564 15525 15572 15578 15588
subst 15564 15572 15570 15577 15589
subst 15571 15562 15570 15590 15567
subst 15561 15572 15570 15577 15578
subst 15561 15570 15562 15591 15592
subst 15561 15562 142 15569 15593
mp 15526 15559 15594
intro 15595
mp 15529 15530 15596
intro 15597
mp 15475 2553 15598
mp 2186 2553 2553
= 2245 0
mul0 621
law 15602
subst 15601 0 127 5000 15603
= 1 12965
refl 6224
law 15606
subst 15605 6224 142 2553 15607
subst 4797 6224 0 15604 15608
mp 1568 2553 15609
intro 15610
mp 1446 15600 15611
intro 15612
intro 15613
mp 15477 15599 15614
intro 15615
mp 15480 15497 15616
intro 15617
mp 15483 15492 15618
intro 15619
mp 15486 15487 15620
intro 15621
mp 15452 15453 15622
intro 15623
intro 15624
mp 994 2553 2553
intro 15626
intro 15627
mp 11954 2553 15628
intro 15629
dne 15630
mp 994 15625 15631
intro 15632
mp 1645 2553 2553
intro 15634
intro 15635
mp 11954 2553 15636
intro 15637
dne 15638
mp 1645 15633 15639
intro 15640
mp 11955 15641 2553
mp 15419 2553 15642
intro 15643
gen 15644
mp 11957 2553 15645
intro 15646
dne 15647
intro 15648
mp 11960 2553 2553
intro 15650
intro 15651
mp 11962 2553 15652
intro 15653
dne 15654
mp 11960 15649 15655
intro 15656
mp 11958 2553 2553
intro 15658
intro 15659
mp 11962 2553 15660
intro 15661
dne 15662
mp 11958 15657 15663
intro 15664
mp 11963 2553 2553
intro 15666
intro 15667
mp 11965 2553 15668
intro 15669
dne 15670
mp 11963 15665 15671
intro 15672
mp 11965 2553 11605
intro 15674
dne 15675
mp 943 15673 15676
intro 15677
mp 11966 2553 2553
intro 15679
intro 15680
mp 11968 2553 15681
intro 15682
dne 15683
mp 11966 15678 15684
intro 15685
mp 1630 2553 2553
intro 15687
intro 15688
mp 11968 2553 15689
intro 15690
dne 15691
mp 1630 15686 15692
intro 15693
mp 11969 15694 2553
mp 15400 2553 15695
intro 15696
gen 15697
mp 11971 2553 15698
intro 15699
dne 15700
mp 15399 2553 15701
intro 15702
gen 15703
mp 11974 15396 15704
intro 15705
dne 15706
mp 15222 2553 15707
intro 15708
gen 15709
mp 1042 2553 15710
intro 15711
dne 15712
mp 15053 2553 15713
intro 15714
mp 1541 15203 15715
intro 15716
dne 15717
mp 15053 2553 15718
intro 15719
mp 206 2553 2553
intro 15721
dne 15722
intro 15723
intro 15724
mp 15157 15191 15725
intro 15726
mp 15160 8774 15727
intro 15728
mp 15163 15168 15729
intro 15730
mp 15166 15167 15731
intro 15732
mp 15146 15147 15733
intro 15734
mp 15053 2553 15735
intro 15736
mp 207 15720 15737
intro 15738
dne 15739
mp 15053 2553 15740
intro 15741
imp 739 6120
imp 1004 15743
spec 6129 17 6130
spec 15744 51 15745
mp 1484 15746 2553
mp 1529 15747 2553
mp 6111 6112 15748
intro 15749
dne 15750
intro 15751
intro 15752
mp 15157 15191 15753
intro 15754
mp 15160 8774 15755
intro 15756
mp 15163 15168 15757
intro 15758
mp 15166 15167 15759
intro 15760
mp 15146 15147 15761
intro 15762
mp 15053 2553 15763
intro 15764
mp 15123 15742 15765
intro 15766
dne 15767
intro 15768
imp 1941 15244
spec 15770 1 2553
imp 136 201
imp 844 15772
spec 7586 5 7587
spec 15773 17 15774
mp 349 15775 2553
= 769 6
imp 15777 89
all 15778
imp 15779 89
imp 15780 136
spec 247 5 2553
spec 15781 17 15782
mp 690 15783 2553
mp 488 15776 15784
mp 532 15771 15785
intro 15786
gen 15787
mp 15093 15769 15788
intro 15789
gen 15790
intro 15791
gen 15792
mp 15102 15122 15793
mp 15086 15099 15794
gen 15795
mp 1030 15083 15796
intro 15797
s 7094
+ 15799 1
= 15800 13474
imp 15801 89
all 15802
imp 15803 89
+ 13479 7094
= 17 15805
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 15804 15810
imp 15811 89
imp 15812 89
imp 13983 15813
imp 15814 89
imp 15815 89
imp 265 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
s 7192
+ 15825 1
= 15826 12337
imp 15827 89
all 15828
imp 15829 89
+ 12342 7192
= 17 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15830 15836
imp 15837 89
imp 15838 89
imp 14089 15839
imp 15840 89
imp 15841 89
imp 265 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
= 7 490
imp 15851 89
all 15852
imp 15853 89
* 1 490
+ 15855 5
= 621 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15854 15861
imp 15862 89
imp 15863 284
imp 12329 15864
all 15865
all 15866
imp 15867 89
imp 15838 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 637 284
imp 12374 15876
all 15877
all 15878
imp 15879 89
imp 14189 15880
imp 15881 89
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
= 827 796
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 793 15893
imp 15894 89
imp 15895 284
imp 787 15896
all 15897
all 15898
imp 15899 89
imp 783 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
all 15908
all 15909
spec 819 5 2553
spec 15910 1 15911
spec 817 412 15912
spec 15888 2096 15913
* 621 794
s 15915
+ 15916 1
= 15917 12383
imp 15918 89
all 15919
imp 15920 89
+ 12388 15915
= 17 15922
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 15921 15927
imp 15928 89
imp 15929 89
imp 14177 15930
imp 15931 89
imp 15932 89
imp 265 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 12419 1586
all 15942
all 15943
* 628 827
s 15945
+ 15946 1
= 15947 12425
imp 15948 89
all 15949
imp 15950 89
+ 12430 15945
= 17 15952
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 15951 15957
imp 15958 89
imp 15959 89
imp 15944 15960
imp 15961 89
imp 15962 89
imp 265 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
= 127 258
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
imp 256 15976
imp 15977 89
= 285 1317
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 1316 15983
imp 15984 89
imp 14354 15985
imp 12374 15986
all 15987
all 15988
= 127 15922
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
imp 15921 15994
imp 15995 89
imp 15996 89
imp 15989 15997
imp 15998 89
imp 15999 89
imp 15978 16000
imp 16001 89
imp 16002 89
all 16003
imp 16004 89
spec 15969 5 2553
spec 16003 1 2553
= 250 14815
imp 16008 89
all 16009
imp 16010 89
+ 14820 51
= 142 16012
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
imp 16011 16017
imp 16018 89
= 328 893
imp 16020 89
all 16021
imp 16022 89
= 328 1355
imp 16024 89
all 16025
imp 16026 89
* 51 142
s 16028
= 7 16029
imp 16030 89
all 16031
imp 16032 89
* 1 16029
+ 16034 5
= 285 16035
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 16033 16040
imp 16041 89
imp 16042 14811
imp 16027 16043
spec 15866 0 2553
spec 16044 51 16045
spec 356 285 2553
mp 16023 16046 16047
mp 16019 16048 2553
mp 265 2553 16049
= 5 628
imp 16051 89
* 289 285
s 16053
= 950 16054
imp 16055 89
all 16056
imp 16057 89
* 1 16054
+ 16059 948
= 621 16060
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 16058 16065
imp 16066 89
+ 289 1
= 16068 3232
imp 16069 89
all 16070
imp 16071 89
+ 14475 1
= 16073 3983
imp 16074 89
all 16075
imp 16076 89
* 14475 621
s 16078
= 7 16079
imp 16080 89
all 16081
imp 16082 89
* 1 16079
+ 16084 5
= 628 16085
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 16083 16090
imp 16091 89
* 14475 142
s 16093
= 7 16094
imp 16095 89
all 16096
imp 16097 89
* 1 16094
+ 16099 5
= 285 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 16098 16105
imp 16106 89
imp 16092 16107
imp 16077 16108
imp 803 15863
imp 12419 16110
all 16111
spec 16112 6 2553
spec 16109 9669 16113
= 16073 6
imp 16115 89
all 16116
imp 16117 89
imp 7583 16118
spec 190 6 2553
spec 16119 628 16120
mp 1256 16121 2553
mp 16072 16114 16122
* 412 621
s 16124
= 7 16125
imp 16126 89
all 16127
imp 16128 89
* 1 16125
+ 16130 5
= 628 16131
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 16129 16136
imp 16137 89
= 1312 16079
imp 16139 89
all 16140
imp 16141 89
+ 16084 1310
= 628 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16142 16148
imp 16149 89
imp 16138 16150
imp 8310 16151
* 289 628
s 16153
= 1573 16154
imp 16155 89
all 16156
imp 16157 89
* 1 16154
+ 16159 1571
= 794 16160
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 16158 16165
imp 16166 89
imp 803 16167
imp 3228 16168
all 16169
spec 16170 5 2553
spec 16152 1 16171
mp 1256 16172 2553
all 16112
imp 12463 837
all 16175
all 16176
= 769 3983
imp 16178 89
all 16179
imp 16180 89
imp 728 16138
imp 16181 16182
imp 16177 16183
s 2207
= 184 16185
imp 16186 89
all 16187
imp 16188 89
* 183 827
s 16190
= 7 16191
imp 16192 89
all 16193
imp 16194 89
* 1 16191
+ 16196 5
= 1309 16197
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 16195 16202
imp 16203 89
imp 16204 803
imp 16189 16205
all 16206
all 16207
imp 15863 803
imp 12419 16209
imp 16208 16210
all 16211
* 183 1309
s 16213
= 7 16214
imp 16215 89
all 16216
imp 16217 89
* 1 16214
+ 16219 5
= 1570 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 16218 16225
imp 16226 89
imp 16227 836
imp 620 16228
all 16229
all 16230
imp 637 836
imp 844 16232
imp 16231 16233
all 16234
all 16235
* 183 1570
s 16237
= 7 16238
imp 16239 89
all 16240
imp 16241 89
* 1 16238
+ 16243 5
= 2207 16244
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16242 16249
imp 16250 89
= 1309 630
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
imp 627 16256
imp 16257 89
imp 16251 16258
imp 620 16259
all 16260
all 16261
= 794 747
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 745 16267
imp 16268 89
imp 16269 16204
imp 844 16270
imp 16262 16271
all 16272
all 16273
all 16274
* 183 2207
s 16276
= 7 16277
imp 16278 89
all 16279
imp 16280 89
* 1 16277
+ 16282 5
= 2579 16283
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 16281 16288
imp 16289 89
imp 16290 637
imp 620 16291
all 16292
all 16293
imp 851 16227
imp 844 16295
imp 16294 16296
all 16297
all 16298
all 16299
all 16300
= 2687 829
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 826 16306
imp 16307 89
imp 16308 637
imp 620 16309
all 16310
all 16311
= 2207 630
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 627 16317
imp 16318 89
imp 851 16319
imp 844 16320
imp 16312 16321
all 16322
all 16323
all 16324
all 16325
all 16326
spec 860 285 2553
spec 16327 142 16328
spec 16301 127 16329
spec 16275 17 16330
spec 16236 1355 16331
spec 16212 5 16332
spec 16184 1 16333
mp 16174 16334 2553
mp 12329 16335 2553
mp 284 16336 2553
mp 15863 16173 16337
mp 16067 16123 16338
intro 16339
= 25 794
imp 16341 89
all 16342
imp 16343 89
imp 1989 7583
imp 136 16345
spec 225 5 2553
spec 16346 628 16347
spec 15781 628 15782
mp 12329 16349 2553
mp 16344 16348 16350
mp 16052 16351 2553
mp 1256 16340 16352
mp 962 2553 16353
intro 16354
* 17 1309
s 16356
+ 16357 1
s 6
* 16359 142
s 16360
= 16358 16361
imp 16362 89
all 16363
imp 16364 89
* 1 16361
+ 16366 16356
= 285 16367
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
imp 16365 16372
imp 16373 89
subst 1725 5 628 2553 4528
* 12467 142
s 16376
= 1312 16377
imp 16378 89
all 16379
imp 16380 89
* 1 16377
+ 16382 1310
= 285 16383
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 16381 16388
imp 16389 89
* 3232 127
s 16391
= 7 16392
imp 16393 89
all 16394
imp 16395 89
* 1 16392
+ 16397 5
= 142 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 16396 16403
imp 16404 89
= 4588 16392
imp 16406 89
all 16407
imp 16408 89
+ 16397 628
= 142 16410
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16409 16415
imp 16416 89
+ 3232 1
* 3983 142
s 16419
= 16418 16420
imp 16421 89
all 16422
imp 16423 89
* 1 16420
+ 16425 794
= 285 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16424 16431
imp 16432 89
= 7 16420
imp 16434 89
all 16435
imp 16436 89
+ 16425 5
= 285 16438
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 16437 16443
imp 16444 89
imp 16445 8615
imp 16433 16446
* 4737 285
s 16448
= 184 16449
imp 16450 89
all 16451
imp 16452 89
* 1 16449
+ 16454 17
= 621 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16453 16460
imp 16461 89
= 7 16449
imp 16463 89
all 16464
imp 16465 89
+ 16454 5
= 621 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16466 16472
imp 16473 89
imp 16474 119
imp 16462 16475
all 16476
= 184 16125
imp 16478 89
all 16479
imp 16480 89
+ 16130 17
= 628 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16481 16487
imp 16488 89
imp 16138 119
imp 16489 16490
all 16491
all 16492
= 794 571
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
imp 569 16498
imp 16499 89
= 794 721
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 720 16505
imp 16506 89
imp 16507 119
imp 16500 16508
all 16509
all 16510
all 16511
spec 734 127 2553
spec 16512 17 16513
spec 16493 628 16514
spec 16477 621 16515
spec 16447 1 16516
* 3232 285
s 16518
= 4588 16519
imp 16520 89
all 16521
imp 16522 89
* 1 16519
+ 16524 628
= 621 16525
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 16523 16530
imp 16531 89
= 16418 3232
imp 16533 89
all 16534
imp 16535 89
+ 3983 1
= 16537 3983
imp 16538 89
all 16539
imp 16540 89
* 3983 621
s 16542
= 7 16543
imp 16544 89
all 16545
imp 16546 89
* 1 16543
+ 16548 5
= 628 16549
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
imp 16556 16445
imp 16541 16557
spec 16112 628 2553
spec 16558 621 16559
spec 107 1355 2553
mp 16536 16560 16561
mp 16532 16562 2553
mp 16417 16517 16563
= 184 534
imp 16565 89
all 16566
imp 16567 89
* 1 534
+ 16569 17
= 285 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 16568 16575
imp 16576 89
subst 16577 5 628 2553 2553
mp 16405 16564 16578
subst 16390 621 1 16579 2553
subst 16374 628 5 16375 16580
mp 962 2553 16581
intro 16582
mp 16052 16355 16583
intro 16584
dne 16585
intro 16586
intro 16587
gen 16588
gen 16589
mp 14089 2553 16590
mp 15838 16591 2553
intro 16592
mp 15841 16050 16593
intro 16594
mp 15844 16007 16595
intro 16596
mp 16005 16006 16597
intro 16598
intro 16599
mp 15867 2553 2553
intro 16601
intro 16602
mp 15869 2553 16603
intro 16604
dne 16605
mp 15867 16600 16606
intro 16607
mp 15838 2553 2553
intro 16609
intro 16610
mp 15869 2553 16611
intro 16612
dne 16613
mp 15838 16608 16614
intro 16615
mp 15870 16616 2553
mp 15971 2553 16617
intro 16618
gen 16619
mp 15872 2553 16620
intro 16621
dne 16622
mp 15941 2553 16623
intro 16624
gen 16625
mp 15875 15914 16626
intro 16627
dne 16628
intro 16629
mp 783 2553 2553
intro 16631
intro 16632
mp 882 2553 16633
intro 16634
dne 16635
mp 783 16630 16636
intro 16637
mp 880 2553 2553
intro 16639
intro 16640
mp 882 2553 16641
intro 16642
dne 16643
mp 880 16638 16644
intro 16645
mp 883 2553 2553
intro 16647
intro 16648
mp 885 2553 16649
intro 16650
dne 16651
mp 883 16646 16652
intro 16653
mp 885 2553 14761
intro 16655
dne 16656
mp 265 16654 16657
intro 16658
mp 886 16659 2553
mp 15850 2553 16660
intro 16661
gen 16662
mp 888 2553 16663
intro 16664
dne 16665
mp 15824 2553 16666
intro 16667
gen 16668
mp 891 2553 16669
intro 16670
dne 16671
intro 16672
gen 16673
gen 16674
gen 16675
mp 935 15798 16676
intro 16677
* 412 628
s 16679
= 7 16680
imp 16681 89
all 16682
imp 16683 89
* 1 16680
+ 16685 5
= 794 16686
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16684 16691
imp 16692 89
imp 16693 89
all 16694
imp 836 89
all 16696
imp 16697 89
= 1309 277
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
imp 275 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
all 16708
spec 449 621 2553
spec 16709 285 16710
spec 16698 5 16711
= 184 16680
imp 16713 89
all 16714
imp 16715 89
+ 16685 17
= 794 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16716 16722
imp 16723 89
* 322 794
s 16725
= 7 16726
imp 16727 89
all 16728
imp 16729 89
* 1 16726
+ 16731 5
= 827 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16730 16737
imp 16738 89
* 322 621
s 16740
= 184 16741
imp 16742 89
all 16743
imp 16744 89
* 1 16741
+ 16746 17
= 628 16747
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
imp 16745 16752
imp 16753 89
= 7 16741
imp 16755 89
all 16756
imp 16757 89
+ 16746 5
= 628 16759
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 16758 16764
imp 16765 89
imp 16766 119
imp 16754 16767
* 667 628
s 16769
= 184 16770
imp 16771 89
all 16772
imp 16773 89
* 1 16770
+ 16775 17
= 794 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16774 16781
imp 16782 89
= 7 16770
imp 16784 89
all 16785
imp 16786 89
+ 16775 5
= 794 16788
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 16787 16793
imp 16794 89
imp 16795 119
imp 16783 16796
all 16797
* 412 794
s 16799
= 184 16800
imp 16801 89
all 16802
imp 16803 89
* 1 16800
+ 16805 17
= 827 16806
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
imp 16804 16811
imp 16812 89
= 7 16800
imp 16814 89
all 16815
imp 16816 89
+ 16805 5
= 827 16818
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 16817 16823
imp 16824 89
imp 16825 119
imp 16813 16826
all 16827
all 16828
= 1309 571
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 569 16834
imp 16835 89
= 1309 721
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 720 16841
imp 16842 89
imp 16843 119
imp 16836 16844
all 16845
all 16846
all 16847
spec 734 285 2553
spec 16848 142 16849
spec 16829 17 16850
spec 16798 1 16851
spec 16768 5 16852
= 769 142
imp 16854 89
all 16855
imp 16856 89
= 323 285
imp 16858 89
all 16859
imp 16860 89
imp 16739 16766
imp 16861 16862
imp 787 16205
all 16864
spec 16865 17 2553
spec 16863 1 16866
mp 16857 16867 2553
mp 16693 16868 2553
mp 14474 16853 16869
mp 14649 16870 2553
subst 16739 1 5 16871 2553
mp 16724 2553 16872
intro 16873
gen 16874
mp 16695 16712 16875
intro 16876
dne 16877
intro 16878
intro 16879
intro 16880
gen 16881
gen 16882
gen 16883
gen 16884
gen 16885
gen 16886
gen 16887
mp 861 16678 16888
intro 16889
imp 477 397
imp 361 16891
all 16892
+ 285 17
+ 16894 1
= 16895 5
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16893 16900
imp 16901 89
imp 16902 89
imp 361 16903
imp 16904 89
imp 16905 89
all 16906
+ 621 127
+ 16908 1
= 16909 5
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 400 16914
imp 16915 89
imp 16916 89
imp 361 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
spec 410 128 2553
spec 16922 5 16923
imp 836 284
imp 947 16925
all 16926
all 16927
imp 16928 89
imp 1173 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 803 754
imp 787 16938
all 16939
all 16940
imp 16941 89
all 16942
imp 11175 397
imp 361 16944
all 16945
imp 836 754
imp 947 16947
all 16948
all 16949
imp 16950 89
all 16951
imp 16952 89
imp 8488 16953
imp 16946 16954
imp 361 16955
imp 16204 754
imp 620 16957
all 16958
all 16959
imp 16960 89
all 16961
imp 16962 89
imp 11262 16963
imp 400 16964
imp 361 16965
all 16966
= 1570 630
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 627 16972
imp 16973 89
imp 16974 754
imp 620 16975
all 16976
all 16977
imp 16978 89
all 16979
imp 16980 89
imp 14520 16981
imp 400 16982
imp 361 16983
all 16984
all 16985
spec 767 142 2553
spec 16986 127 16987
spec 16967 17 16988
spec 16956 1 16989
mp 361 16990 2553
mp 16893 16991 2553
= 1403 16894
imp 16993 89
all 16994
imp 16995 89
= 1562 16908
imp 16997 89
all 16998
imp 16999 89
imp 16913 8488
imp 17000 17001
imp 123 11262
imp 11226 17003
all 17004
spec 140 142 2553
spec 17005 10035 17006
spec 17002 1 17007
= 10035 10035
spec 16994 5 2553
refl 10035
law 17011
mp 17009 17010 17012
intro 17013
mp 16996 17008 17014
mp 16899 17015 2553
mp 10256 16992 17016
= 8519 1261
imp 17018 89
all 17019
imp 17020 89
+ 1266 285
= 17 17022
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17021 17027
imp 17028 89
imp 16204 284
imp 1256 17030
all 17031
all 17032
imp 17033 89
imp 17029 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
* 667 127
s 17043
= 323 17044
imp 17045 89
all 17046
imp 17047 89
* 1 17044
+ 17049 142
= 5 17050
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 17048 17055
imp 17056 89
= 142 15856
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 15854 17062
imp 17063 89
= 127 15856
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
imp 15854 17069
imp 17070 89
imp 17064 17071
imp 947 17072
all 17073
all 17074
imp 17075 89
imp 17057 17076
imp 17077 89
imp 17078 89
all 17079
imp 11175 525
imp 361 17081
all 17082
imp 4868 606
imp 361 17084
all 17085
* 893 142
s 17087
= 184 17088
imp 17089 89
all 17090
imp 17091 89
* 1 17088
+ 17093 17
= 5 17094
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
imp 17092 17099
imp 17100 89
= 285 630
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 627 17106
imp 17107 89
imp 17108 644
imp 1256 17109
all 17110
all 17111
imp 17112 89
imp 17101 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 393 17118
imp 17086 17119
imp 602 17120
imp 393 481
imp 361 17122
all 17123
= 5 14642
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
imp 14641 17129
imp 17130 89
= 621 796
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 793 17136
imp 17137 89
= 127 796
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 793 17143
imp 17144 89
imp 17138 17145
imp 620 17146
all 17147
all 17148
imp 17149 89
imp 17131 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 477 17155
imp 17124 17156
imp 473 17157
all 17158
spec 660 1 2553
spec 659 5 17160
spec 17159 127 17161
spec 17121 17 17162
mp 332 17163 2553
mp 17083 17164 2553
= 16909 17
imp 17166 89
all 17167
imp 17168 89
= 128 16908
imp 17170 89
all 17171
imp 17172 89
+ 628 142
= 143 17174
imp 17175 89
all 17176
imp 17177 89
+ 17174 1
= 17179 5
imp 17180 89
all 17181
imp 17182 89
imp 17183 739
imp 17178 17184
imp 123 10256
imp 10189 17186
all 17187
spec 140 17 2553
spec 17188 16894 17189
spec 17185 5 17190
+ 17 285
= 17192 16894
spec 17171 285 2553
spec 9696 285 9697
mp 17193 17194 17195
intro 17196
mp 17173 17191 17197
mp 17169 17198 2553
mp 132 17165 17199
= 4582 1357
imp 17201 89
all 17202
imp 17203 89
+ 1362 621
= 17 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
imp 17204 17210
imp 17211 89
imp 16227 284
imp 1351 17213
all 17214
all 17215
imp 17216 89
imp 17212 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
spec 17223 1 2553
imp 836 17071
imp 947 17227
all 17228
all 17229
imp 17230 89
imp 17057 17231
imp 17232 89
spec 17037 17 2553
mp 17057 2553 2553
= 285 16131
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 16129 17240
imp 17241 89
= 142 16131
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
imp 16129 17247
imp 17248 89
imp 17242 17249
imp 8285 17250
= 285 796
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 793 17256
imp 17257 89
imp 17138 17258
imp 1351 17259
all 17260
spec 17261 5 2553
spec 17251 1 17262
mp 947 17263 2553
* 412 827
s 17265
= 7 17266
imp 17267 89
all 17268
imp 17269 89
* 1 17266
+ 17271 5
= 1309 17272
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
imp 17270 17277
imp 17278 89
imp 17279 17242
imp 8285 17280
imp 16227 17138
imp 1351 17282
all 17283
spec 17284 5 2553
spec 17281 1 17285
mp 947 17286 2553
mp 836 17287 2553
mp 17064 17264 17288
intro 17289
intro 17290
gen 17291
gen 17292
mp 17230 17235 17293
intro 17294
mp 17233 17234 17295
intro 17296
mp 17039 17226 17297
intro 17298
intro 17299
mp 17075 2553 2553
intro 17301
intro 17302
mp 17077 2553 17303
intro 17304
dne 17305
mp 17075 17300 17306
intro 17307
intro 17235
intro 17309
mp 17077 2553 17310
intro 17311
dne 17312
mp 17057 17308 17313
intro 17314
mp 17078 17315 2553
mp 17225 2553 17316
intro 17317
gen 17318
mp 17080 17200 17319
intro 17320
dne 17321
mp 17042 2553 17322
intro 17323
gen 17324
mp 16943 17017 17325
intro 17326
dne 17327
intro 17328
mp 16899 2553 2553
intro 17330
intro 17331
mp 16901 2553 17332
intro 17333
dne 17334
mp 16899 17329 17335
intro 17336
mp 16893 2553 2553
intro 17338
intro 17339
mp 16901 2553 17340
intro 17341
dne 17342
mp 16893 17337 17343
intro 17344
mp 16902 2553 2553
intro 17346
intro 17347
mp 16904 2553 17348
intro 17349
dne 17350
mp 16902 17345 17351
intro 17352
mp 361 2553 2553
intro 17354
intro 17355
mp 16904 2553 17356
intro 17357
dne 17358
mp 361 17353 17359
intro 17360
mp 16905 17361 2553
mp 16937 2553 17362
intro 17363
gen 17364
mp 16907 16924 17365
intro 17366
dne 17367
gen 17368
gen 17369
gen 17370
gen 17371
mp 820 16890 17372
intro 17373
imp 803 17071
imp 2030 17375
all 17376
all 17377
imp 17378 89
all 17379
imp 17380 89
imp 393 17381
all 17382
spec 17382 5 2553
mp 7447 17384 7473
intro 17385
= 184 322
imp 17387 89
all 17388
imp 17389 89
imp 17390 17375
all 17391
all 17392
imp 17393 89
all 17394
imp 17395 89
imp 532 17396
imp 17382 17397
all 17398
= 2 17
imp 17400 89
all 17401
imp 17402 89
imp 269 755
all 17404
all 17405
imp 17406 89
all 17407
imp 17408 89
imp 17403 17409
ind 17382
= 0 277
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 275 17416
imp 17417 89
imp 15863 17418
imp 269 17419
all 17420
all 17421
spec 17407 0 2553
= 184 17
imp 17424 89
all 17425
imp 17426 89
spec 196 5 2553
= 769 0
imp 17429 89
all 17430
imp 17431 89
imp 112 7583
imp 17432 17433
spec 14529 0 14530
spec 17434 5 17435
mp 269 17436 2553
spec 112 5 2553
mp 17403 17437 17438
mp 17427 17428 17439
intro 17440
dne 17441
intro 17442
intro 17443
gen 17444
gen 17445
mp 17422 17423 17446
intro 17447
intro 17448
mp 17410 17411 17449
mp 393 2553 2553
= 184 667
imp 17452 89
all 17453
imp 17454 89
imp 836 644
imp 17455 17456
all 17457
all 17458
imp 17459 89
all 17460
imp 17461 89
imp 16138 89
all 17463
imp 803 89
all 17465
imp 17466 89
= 827 277
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
imp 275 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
all 17477
spec 449 285 2553
spec 17478 142 17479
spec 17467 5 17480
imp 16204 17145
imp 897 17482
all 17483
all 17484
imp 17485 89
all 17486
imp 17487 89
* 322 285
s 17489
= 184 17490
imp 17491 89
all 17492
imp 17493 89
* 1 17490
+ 17495 17
= 5 17496
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 17494 17501
imp 17502 89
imp 17258 17145
imp 787 17504
all 17505
all 17506
imp 17507 89
imp 17503 17508
imp 17509 89
imp 17510 89
all 17511
imp 11175 2081
imp 361 17513
all 17514
* 667 621
s 17516
= 184 17517
imp 17518 89
all 17519
imp 17520 89
* 1 17517
+ 17522 17
= 5 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17521 17528
imp 17529 89
= 621 829
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 826 17535
imp 17536 89
= 127 829
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 826 17542
imp 17543 89
imp 17537 17544
imp 947 17545
all 17546
all 17547
imp 17548 89
imp 17530 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
imp 11175 17554
imp 17515 17555
imp 7637 17556
imp 393 2928
imp 361 17558
all 17559
= 5 16717
imp 17561 89
all 17562
imp 17563 89
imp 17564 89
imp 16716 17565
imp 17566 89
= 628 16197
imp 17568 89
all 17569
imp 17570 89
imp 17571 89
imp 16195 17572
imp 17573 89
= 127 16197
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
imp 16195 17579
imp 17580 89
imp 17574 17581
imp 620 17582
all 17583
all 17584
imp 17585 89
imp 17567 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 4868 17591
imp 17560 17592
imp 7666 17593
all 17594
= 794 630
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
imp 627 17600
imp 17601 89
imp 17602 644
imp 620 17603
all 17604
all 17605
imp 17606 89
imp 616 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 393 17612
imp 609 17613
imp 602 17614
all 17615
all 17616
spec 660 5 2553
spec 17617 127 17618
spec 17595 17 17619
spec 17557 1 17620
mp 473 17621 2553
imp 4597 2081
imp 361 17623
spec 17624 1 2553
mp 361 17625 2553
imp 10256 123
imp 7554 17627
spec 140 1 2553
spec 139 127 17629
spec 17628 285 17630
mp 477 17631 2553
mp 4537 17632 2553
mp 4868 17626 17633
intro 17634
intro 17635
gen 17636
mp 484 17622 17637
= 2200 142
imp 17639 89
all 17640
imp 17641 89
imp 14520 123
imp 16344 17643
spec 139 621 17629
spec 17644 127 17645
* 322 628
s 17647
= 7 17648
imp 17649 89
all 17650
imp 17651 89
* 1 17648
+ 17653 5
= 794 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17652 17659
imp 17660 89
= 8 794
imp 17662 89
all 17663
imp 17664 89
imp 17661 17665
= 8 827
imp 17667 89
all 17668
imp 17669 89
imp 836 17670
all 17671
= 8 1309
imp 17673 89
all 17674
imp 17675 89
imp 16705 17676
all 17677
all 17678
spec 665 621 2553
spec 17679 285 17680
spec 17672 17 17681
spec 17666 1 17682
mp 16138 17683 2553
mp 4597 17646 17684
mp 17642 17685 2553
mp 477 17638 17686
imp 16227 17544
imp 13468 17688
all 17689
all 17690
imp 17691 89
all 17692
imp 17693 89
spec 17692 1 2553
= 5 285
imp 17696 89
= 769 628
imp 17698 89
all 17699
imp 17700 89
= 621 16818
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 16817 17706
imp 17707 89
= 142 16818
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 16817 17713
imp 17714 89
imp 17708 17715
imp 17701 17716
= 285 16197
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 16195 17722
imp 17723 89
imp 17574 17724
imp 1256 17725
all 17726
spec 17727 5 2553
spec 17717 1 17728
mp 787 17729 2553
* 412 1309
s 17731
= 7 17732
imp 17733 89
all 17734
imp 17735 89
* 1 17732
+ 17737 5
= 1570 17738
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 17736 17743
imp 17744 89
imp 17745 17708
imp 17701 17746
imp 16251 17574
imp 1256 17748
all 17749
spec 17750 5 2553
spec 17747 1 17751
mp 787 17752 2553
mp 16204 17753 2553
mp 17258 17730 17754
intro 17755
spec 16346 285 16347
spec 15781 285 15782
mp 897 17758 2553
mp 7559 17757 17759
mp 17697 17760 2553
mp 787 17756 17761
mp 17145 2553 17762
intro 17763
* 6 794
s 17765
= 184 17766
imp 17767 89
all 17768
imp 17769 89
* 1 17766
+ 17771 17
= 142 17772
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 17770 17777
imp 17778 89
subst 1725 5 285 2553 4528
* 893 827
s 17781
= 7 17782
imp 17783 89
all 17784
imp 17785 89
* 1 17782
+ 17787 5
= 1309 17788
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17786 17793
imp 17794 89
* 1355 794
s 17796
= 7 17797
imp 17798 89
all 17799
imp 17800 89
* 1 17797
+ 17802 5
= 142 17803
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
imp 17801 17808
imp 17809 89
= 323 17782
imp 17811 89
all 17812
imp 17813 89
+ 17787 142
= 1309 17815
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
imp 17814 17820
imp 17821 89
* 1355 1309
s 17823
= 8519 17824
imp 17825 89
all 17826
imp 17827 89
* 1 17824
+ 17829 285
= 1570 17830
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 17828 17835
imp 17836 89
= 7 17824
imp 17838 89
all 17839
imp 17840 89
+ 17829 5
= 1570 17842
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
imp 17841 17847
imp 17848 89
imp 17849 10276
imp 17837 17850
* 3232 1570
s 17852
= 184 17853
imp 17854 89
all 17855
imp 17856 89
* 1 17853
+ 17858 17
= 2207 17859
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 17857 17864
imp 17865 89
= 7 17853
imp 17867 89
all 17868
imp 17869 89
+ 17858 5
= 2207 17871
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
imp 17870 17876
imp 17877 89
imp 17878 119
imp 17866 17879
all 17880
* 412 2207
s 17882
= 184 17883
imp 17884 89
all 17885
imp 17886 89
* 1 17883
+ 17888 17
= 2579 17889
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
imp 17887 17894
imp 17895 89
= 7 17883
imp 17897 89
all 17898
imp 17899 89
+ 17888 5
= 2579 17901
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 17900 17906
imp 17907 89
imp 17908 119
imp 17896 17909
all 17910
all 17911
= 2687 571
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 569 17917
imp 17918 89
= 2687 721
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 720 17924
imp 17925 89
imp 17926 119
imp 17919 17927
all 17928
all 17929
all 17930
spec 734 827 2553
spec 17931 794 17932
spec 17912 285 17933
spec 17881 127 17934
spec 17851 1 17935
mp 17822 17936 2553
mp 17795 17937 2553
subst 17810 127 1 17938 2553
intro 17939
* 6 1309
s 17941
= 184 17942
imp 17943 89
all 17944
imp 17945 89
* 1 17942
+ 17947 17
= 1570 17948
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
imp 17946 17953
imp 17954 89
refl 285
law 17956
subst 8071 285 5 17780 17957
subst 17955 5 285 17958 2553
mp 17795 17940 17959
subst 17779 285 5 17780 17960
mp 17145 2553 17961
intro 17962
mp 17697 17764 17963
intro 17964
dne 17965
intro 17966
intro 17967
gen 17968
gen 17969
mp 17485 17695 17970
intro 17971
intro 17972
mp 17507 2553 2553
intro 17974
intro 17975
mp 17509 2553 17976
intro 17977
dne 17978
mp 17507 17973 17979
intro 17980
mp 17503 2553 2553
intro 17982
intro 17983
mp 17509 2553 17984
intro 17985
dne 17986
mp 17503 17981 17987
intro 17988
mp 17510 17989 2553
mp 17694 2553 17990
intro 17991
gen 17992
mp 17512 17687 17993
intro 17994
dne 17995
mp 17488 2553 17996
intro 17997
gen 17998
mp 17464 17481 17999
intro 18000
dne 18001
mp 17462 2553 18002
intro 18003
gen 18004
mp 17380 17451 18005
intro 18006
dne 18007
intro 18008
= 25 183
imp 18010 89
all 18011
imp 18012 89
imp 201 123
imp 18013 18014
spec 139 208 17629
spec 18015 17 18016
spec 117 1 2553
mp 117 18017 18018
mp 532 18019 2553
mp 393 18009 18020
intro 18021
intro 18022
gen 18023
mp 17399 17450 18024
mp 17383 17386 18025
intro 18026
intro 18027
intro 18028
gen 18029
gen 18030
gen 18031
gen 18032
mp 768 17374 18033
intro 18034
+ 579 5
= 18036 285
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
imp 720 18041
imp 18042 89
+ 579 17
= 18044 285
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 569 18049
imp 18050 89
= 769 17490
imp 18052 89
all 18053
imp 18054 89
* 17490 1
+ 18056 127
= 18057 621
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18055 18062
imp 18063 89
= 7 17490
imp 18065 89
all 18066
imp 18067 89
+ 18056 5
= 18069 621
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
imp 18068 18074
imp 18075 89
imp 18076 1988
imp 18064 18077
* 17517 1
+ 18079 17
= 18080 628
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 17521 18085
imp 18086 89
= 7 17517
imp 18088 89
all 18089
imp 18090 89
+ 18079 5
= 18092 628
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
imp 18091 18097
imp 18098 89
imp 18099 119
imp 18087 18100
all 18101
= 691 794
imp 18103 89
all 18104
imp 18105 89
imp 18106 89
imp 690 18107
imp 18108 89
= 418 794
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
imp 416 18114
imp 18115 89
imp 18116 119
imp 18109 18117
all 18118
all 18119
spec 710 142 2553
spec 18120 270 18121
spec 18102 5 18122
spec 18078 1 18123
+ 17495 5
= 621 18125
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 18068 18130
imp 18131 89
imp 18132 18076
* 623 1
+ 18134 5
= 18135 628
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
imp 627 18140
imp 18141 89
imp 637 18142
all 18143
= 794 277
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 275 18149
imp 18150 89
= 432 794
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 275 18156
imp 18157 89
imp 18151 18158
all 18159
all 18160
spec 715 142 2553
spec 18161 127 18162
spec 18144 17 18163
spec 18133 5 18164
mp 578 18165 2553
mp 18051 18124 18166
spec 18133 1 18164
mp 728 18168 2553
mp 18043 18167 18169
intro 18170
intro 18171
gen 18172
gen 18173
gen 18174
gen 18175
gen 18176
mp 735 18035 18177
intro 18178
mp 275 2553 2553
intro 18180
intro 18181
mp 283 2553 18182
intro 18183
dne 18184
mp 275 2553 18185
mp 281 2553 2553
intro 18187
intro 18188
mp 283 2553 18189
intro 18190
dne 18191
spec 18046 1 2553
* 537 5
+ 18194 17
= 18195 1
subst 5019 142 277 2553 5021
= 18195 42
= 579 570
spec 66 271 2553
spec 18199 1 18200
refl 432
law 18202
subst 18198 431 276 18201 18203
subst 18196 277 142 18197 18204
mp 433 18193 18205
intro 18206
mp 18048 2553 18207
intro 18208
gen 18209
mp 280 18192 18210
intro 18211
dne 18212
mp 436 18186 18213
intro 18214
intro 18215
gen 18216
gen 18217
gen 18218
gen 18219
mp 716 18179 18220
intro 18221
imp 677 89
all 18223
+ 672 17
= 673 18225
= 8605 9695
imp 18227 11067
spec 8610 17 8611
spec 18228 672 18229
+ 14331 142
= 18231 1
= 621 1
* 667 1
+ 18234 127
+ 14331 127
= 18235 18236
imp 393 1988
imp 136 18238
spec 229 5 2553
spec 18239 1 18240
= 323 893
imp 18242 89
all 18243
imp 18244 89
+ 967 127
= 18246 621
+ 18234 142
= 18248 621
imp 18249 219
imp 18247 18250
imp 18245 18251
= 8519 1355
imp 18253 89
all 18254
imp 18255 89
+ 1260 142
= 18257 628
* 893 1
+ 18259 285
= 18260 628
imp 18261 219
imp 18258 18262
imp 18256 18263
all 18264
= 4582 3232
imp 18266 89
all 18267
imp 18268 89
+ 1356 285
= 18270 794
* 1355 1
+ 18272 17
= 18273 794
imp 18274 219
imp 18271 18275
imp 18269 18276
all 18277
all 18278
= 323 3983
imp 18280 89
all 18281
imp 18282 89
+ 3233 127
= 18284 827
* 3232 1
+ 18286 17
= 18287 827
imp 18288 219
imp 18285 18289
imp 18283 18290
all 18291
all 18292
all 18293
all 8540
spec 685 285 2553
spec 18295 142 18296
spec 18294 17 18297
spec 18279 127 18298
spec 18265 1 18299
spec 18252 5 18300
mp 4908 18301 2553
mp 677 18302 2553
mp 674 18303 2553
mp 123 18241 18304
= 8519 893
imp 18306 89
all 18307
imp 18308 89
= 18231 621
= 18235 621
imp 18311 393
imp 18310 18312
imp 18309 18313
= 4582 1355
imp 18315 89
all 18316
imp 18317 89
+ 1260 285
= 18319 628
+ 18259 142
= 18321 628
imp 18322 219
imp 18320 18323
imp 18318 18324
all 18325
= 4588 3232
imp 18327 89
all 18328
imp 18329 89
+ 1356 621
= 18331 794
imp 18332 18275
imp 18330 18333
all 18334
all 18335
spec 18294 127 18297
spec 18336 17 18337
spec 18326 5 18338
spec 18314 1 18339
mp 671 18340 2553
mp 674 18341 2553
mp 677 18342 2553
mp 219 18305 18343
subst 1725 5 1 18344 4528
subst 7529 1 5 18345 8778
refl 18225
law 18347
subst 18237 5 1 18346 18348
= 1 18246
refl 676
law 18351
subst 18350 676 285 2553 18352
subst 18233 676 18225 18349 18353
subst 18232 285 18225 18354 2553
mp 18226 18230 18355
mp 11011 2553 18356
intro 18357
gen 18358
mp 18224 2553 18359
intro 18360
dne 18361
mp 37 2553 18362
intro 18363
gen 18364
mp 694 2553 18365
intro 18366
dne 18367
intro 18368
mp 702 2553 2553
intro 18370
intro 18371
mp 704 2553 18372
intro 18373
dne 18374
mp 702 18369 18375
intro 18376
mp 416 2553 2553
intro 18378
intro 18379
mp 704 2553 18380
intro 18381
dne 18382
mp 416 18377 18383
intro 18384
mp 705 18385 2553
intro 18386
mp 695 2553 2553
intro 18388
intro 18389
mp 697 2553 18390
intro 18391
dne 18392
mp 695 18387 18393
intro 18394
intro 10697
intro 18396
mp 697 2553 18397
intro 18398
dne 18399
mp 690 18395 18400
intro 18401
mp 698 18402 2553
intro 18403
intro 18404
gen 18405
gen 18406
gen 18407
gen 18408
mp 711 18222 18409
intro 18410
s 18231
+ 18412 1
= 18413 18231
imp 18414 89
all 18415
imp 18416 89
spec 196 673 2553
+ 18246 1
= 18419 18231
imp 18420 89
all 18421
imp 18422 89
= 18413 18246
imp 18424 89
all 18425
imp 18426 89
+ 14687 285
s 18428
+ 18429 1
* 893 17
+ 18431 142
= 18430 18432
imp 18433 89
all 18434
imp 18435 89
+ 18432 1
= 18437 5
imp 18438 89
all 18439
imp 18440 89
= 18430 5
imp 18442 89
all 18443
imp 18444 89
imp 18441 18445
imp 18436 18446
* 1355 142
+ 18448 621
s 18449
+ 18450 1
= 18451 17
imp 18452 89
all 18453
imp 18454 89
= 18451 5
imp 18456 89
all 18457
imp 18458 89
imp 123 18459
imp 18455 18460
all 18461
s 673
spec 140 18463 2553
spec 18462 676 18464
spec 18447 673 18465
+ 14331 667
+ 18467 1
= 18468 18246
imp 18469 89
all 18470
imp 18471 89
= 18413 18467
imp 18473 89
all 18474
imp 18475 89
+ 14687 893
= 18430 18477
imp 18478 89
all 18479
imp 18480 89
+ 18477 1
= 18482 5
imp 18483 89
all 18484
imp 18485 89
imp 18486 18445
imp 18481 18487
+ 672 322
spec 18462 18489 18464
spec 18488 676 18490
+ 14331 322
+ 18492 1
= 18493 18467
imp 18494 89
all 18495
imp 18496 89
= 18413 18492
imp 18498 89
all 18499
imp 18500 89
+ 14687 667
= 18430 18502
imp 18503 89
all 18504
imp 18505 89
+ 18502 1
= 18507 5
imp 18508 89
all 18509
imp 18510 89
imp 18511 18445
imp 18506 18512
+ 672 412
spec 18462 18514 18464
spec 18513 18489 18515
= 18463 18514
= 18412 1
imp 18518 18445
spec 125 18463 2553
spec 18519 18514 18520
= 1 18492
addS 672 127
law 18523
refl 18514
law 18525
subst 18522 18514 18463 18524 18526
mp 18517 18521 18527
mp 18501 18516 18528
+ 14331 1
= 18530 14331
imp 18531 89
all 18532
imp 18533 89
+ 14687 1
= 18535 14687
imp 18536 89
all 18537
imp 18538 89
+ 14687 5
= 18507 18540
imp 18541 89
all 18542
imp 18543 89
imp 8672 18544
imp 18539 18545
+ 18448 1
= 18547 18448
imp 18548 89
all 18549
imp 18550 89
+ 18448 17
+ 18552 1
+ 18448 5
= 18553 18554
imp 18555 89
all 18556
imp 18557 89
imp 123 18558
imp 18551 18559
all 18560
+ 16518 1
= 18562 127
imp 18563 89
all 18564
imp 18565 89
+ 16518 17
+ 18567 1
= 18568 150
imp 18569 89
all 18570
imp 18571 89
imp 123 18572
imp 18566 18573
all 18574
all 18575
spec 159 672 2553
spec 18576 672 18577
spec 18561 412 18578
spec 18546 322 18579
spec 107 672 2553
mp 18534 18580 18581
mp 671 18582 2553
mp 18497 18529 18583
mp 18476 18491 18584
+ 967 1
= 18586 18246
imp 18587 89
all 18588
imp 18589 89
= 18468 967
imp 18591 89
all 18592
imp 18593 89
= 18482 18431
imp 18595 89
all 18596
imp 18597 89
+ 18431 1
= 18599 5
imp 18600 89
all 18601
imp 18602 89
imp 18603 18486
imp 18598 18604
+ 18448 1355
+ 18606 1
= 18607 17
imp 18608 89
all 18609
imp 18610 89
= 18607 5
imp 18612 89
all 18613
imp 18614 89
imp 123 18615
imp 18611 18616
all 18617
spec 140 18489 2553
spec 18618 675 18619
spec 18605 676 18620
* 667 183
+ 18622 1
= 18623 967
imp 18624 89
all 18625
imp 18626 89
= 18468 18622
imp 18628 89
all 18629
imp 18630 89
* 893 412
= 18482 18632
imp 18633 89
all 18634
imp 18635 89
+ 18632 1
= 18637 5
imp 18638 89
all 18639
imp 18640 89
imp 18641 18486
imp 18636 18642
* 322 6
spec 18618 18644 18619
spec 18643 675 18645
= 18489 18644
= 18467 1
imp 18648 18486
spec 125 18489 2553
spec 18649 18644 18650
= 1 18622
mulS 322 5
law 18653
refl 18644
law 18655
subst 18652 18644 18489 18654 18656
mp 18647 18651 18657
mp 18631 18646 18658
= 18637 1260
imp 18660 89
all 18661
imp 18662 89
imp 7583 18663
imp 14686 18664
= 4588 1355
imp 18666 89
all 18667
imp 18668 89
* 1355 17
+ 18670 1
= 18671 1356
imp 18672 89
all 18673
imp 18674 89
imp 123 18675
imp 18669 18676
all 18677
= 16418 127
imp 18679 89
all 18680
imp 18681 89
* 3232 17
+ 18683 1
= 18684 163
imp 18685 89
all 18686
imp 18687 89
imp 123 18688
imp 18682 18689
all 18690
all 18691
spec 172 322 2553
spec 18692 322 18693
spec 18678 6 18694
spec 18665 1 18695
mp 14682 18696 14720
mp 201 18697 2553
mp 18627 18659 18698
mp 18594 18621 18699
= 676 676
spec 18588 17 2553
mp 18701 18702 18352
intro 18703
mp 18590 18700 18704
mp 18472 18585 18705
mp 18427 18466 18706
= 676 673
= 18246 1
imp 18709 18441
spec 125 676 2553
spec 18710 673 18711
= 1 18231
refl 673
law 18714
subst 18713 673 285 2553 18715
subst 18709 285 673 18716 2553
mp 18708 18712 18717
mp 18423 18707 18718
mp 18417 18418 18719
intro 18720
mp 201 18721 5048
intro 18722
dne 18723
intro 18724
intro 18725
intro 18726
gen 18727
gen 18728
gen 18729
gen 18730
gen 18731
gen 18732
mp 686 18411 18733
intro 18734
+ 5 276
= 18736 142
spec 7552 276 2553
* 5 537
+ 17 18739
= 18740 1
spec 8104 276 8105
subst 18741 277 142 18197 18742
mp 18737 18738 18743
intro 18744
mp 7554 2553 18745
intro 18746
gen 18747
mp 280 18192 18748
intro 18749
dne 18750
intro 18751
gen 18752
gen 18753
gen 18754
gen 18755
mp 666 18735 18756
intro 18757
s 8564
* 18759 1
* 17490 17
s 18761
= 18760 18762
imp 18763 89
all 18764
imp 18765 89
imp 1941 18766
all 18767
imp 18768 89
all 18769
imp 219 481
imp 361 18771
all 18772
* 6 621
s 18774
* 18775 1
* 16125 17
s 18777
= 18776 18778
imp 18779 89
all 18780
imp 18781 89
imp 532 18782
all 18783
imp 18784 89
all 18785
imp 18786 89
imp 18773 18787
imp 473 18788
spec 551 17 2553
spec 18789 5 18790
mp 602 18791 2553
mp 609 18792 2553
+ 17495 127
= 5 18794
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 18055 18799
imp 18800 89
imp 803 17145
imp 787 18802
all 18803
all 18804
imp 18805 89
imp 18801 18806
imp 18807 89
imp 18808 89
all 18809
imp 18810 89
s 18194
* 536 285
+ 18813 17
* 18812 18814
+ 285 18815
= 18816 571
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 569 18821
imp 18822 89
* 17517 127
s 18824
* 17516 628
+ 18826 142
* 18825 18827
+ 628 18828
= 18829 630
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 627 18834
imp 18835 89
imp 637 18836
imp 620 18837
all 18838
all 18839
imp 18840 89
imp 18823 18841
imp 18842 89
s 431
* 270 142
+ 18845 5
* 18844 18846
+ 142 18847
spec 18809 18848 2553
= 25 536
imp 18850 89
all 18851
imp 18852 89
imp 136 15780
spec 190 5 2553
spec 18854 270 18855
= 143 536
imp 18857 89
all 18858
imp 18859 89
imp 10256 136
imp 4533 18861
imp 123 739
imp 1388 18863
all 18864
spec 140 5 2553
spec 18865 127 18866
spec 18862 270 18867
mp 7467 18868 2553
+ 16028 1
= 18870 536
imp 18871 89
all 18872
imp 18873 89
= 143 16028
imp 18875 89
all 18876
imp 18877 89
* 51 285
= 1403 18879
imp 18880 89
all 18881
imp 18882 89
+ 18879 1
= 18884 5
imp 18885 89
all 18886
imp 18887 89
imp 18888 10256
imp 18883 18889
imp 123 8488
imp 11208 18891
all 18892
spec 140 127 2553
spec 18893 14814 18894
spec 18890 270 18895
= 127 14814
spec 10277 14814 10278
= 1 16028
spec 56 127 2553
refl 14814
law 18901
subst 18899 14814 127 18900 18902
mp 18897 18898 18903
mp 18878 18896 18904
= 143 142
imp 18906 89
all 18907
imp 18908 89
= 18884 672
imp 18910 89
all 18911
imp 18912 89
imp 10256 18913
imp 8444 18914
= 328 667
imp 18916 89
all 18917
imp 18918 89
+ 14417 1
= 18920 967
imp 18921 89
all 18922
imp 18923 89
imp 123 18924
imp 18919 18925
all 18926
= 18920 163
imp 18928 89
all 18929
imp 18930 89
imp 123 18931
imp 602 18932
all 18933
all 18934
spec 172 51 2553
spec 18935 183 18936
spec 18927 127 18937
spec 18915 127 18938
spec 356 17 2553
mp 8440 18939 18940
spec 107 127 2553
mp 18909 18941 18942
mp 18874 18905 18943
mp 18860 18869 18944
mp 18853 18856 18945
mp 569 2553 18946
* 1 18846
+ 18948 142
* 18949 271
+ 18950 5
= 18848 18951
spec 18818 18949 2553
s 579
* 18954 18814
+ 285 18955
* 1 18814
+ 18957 285
* 18958 537
+ 18959 17
= 18956 18960
s 18056
* 17489 621
+ 18963 5
* 18962 18964
+ 621 18965
* 1 18964
+ 18967 621
* 18968 17490
+ 18969 5
= 18966 18970
all 18971
s 18079
* 17516 17
+ 18974 5
* 18973 18975
+ 17 18976
* 1 18975
+ 18978 17
* 18979 17517
+ 18980 5
= 18977 18981
all 18982
all 18983
spec 564 270 2553
spec 18984 142 18985
spec 18972 5 18986
spec 18961 1 18987
mp 18952 18953 18988
intro 18989
mp 18820 18947 18990
intro 18991
mp 18823 2553 18992
= 18134 18828
imp 18994 89
all 18995
imp 18996 89
* 16680 1
= 18998 5
imp 18999 89
all 19000
imp 19001 89
= 4556 16717
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
imp 16716 19007
imp 19008 89
imp 19002 19009
imp 16724 19010
+ 18963 127
* 18762 19012
= 184 16726
imp 19014 89
all 19015
imp 19016 89
+ 16731 17
= 827 19018
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
imp 19017 19023
imp 19024 89
* 16726 1
= 19026 5
imp 19027 89
all 19028
imp 19029 89
+ 827 5
= 19031 19018
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
imp 19017 19036
imp 19037 89
imp 19030 19038
imp 19025 19039
all 19040
= 184 17266
imp 19042 89
all 19043
imp 19044 89
+ 17271 17
= 1309 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 19045 19051
imp 19052 89
* 17266 1
= 19054 5
imp 19055 89
all 19056
imp 19057 89
+ 1309 5
= 19059 19046
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 19045 19064
imp 19065 89
imp 19058 19066
imp 19053 19067
all 19068
all 19069
= 1570 571
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
imp 569 19075
imp 19076 89
+ 1570 5
= 19078 571
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
imp 569 19083
imp 19084 89
imp 583 19085
imp 19077 19086
all 19087
all 19088
all 19089
spec 597 621 2553
spec 19090 285 19091
spec 19070 5 19092
spec 19041 1 19093
spec 19011 19013 19094
mp 637 19095 2553
= 18134 18825
imp 19097 89
all 19098
imp 19099 89
* 893 628
s 19101
* 19102 142
s 19103
= 18998 19104
imp 19105 89
all 19106
imp 19107 89
* 19104 5
= 18998 19109
imp 19110 89
all 19111
imp 19112 89
imp 19108 19113
= 19026 17
imp 19115 89
all 19116
imp 19117 89
= 19026 69
imp 19119 89
all 19120
imp 19121 89
imp 19118 19122
all 19123
spec 381 18759 2553
spec 19124 18762 19125
spec 19114 19012 19126
* 6 628
s 19128
* 19129 1
= 19130 19104
imp 19131 89
all 19132
imp 19133 89
imp 8032 19134
spec 19135 5 2553
mp 620 19136 2553
mp 19100 19127 19137
mp 18997 19096 19138
intro 19139
intro 19140
gen 19141
gen 19142
mp 18840 18993 19143
intro 19144
mp 18843 18849 19145
intro 19146
mp 18811 2553 19147
intro 19148
gen 19149
mp 18770 18793 19150
intro 19151
dne 19152
intro 19153
intro 19154
intro 19155
gen 19156
gen 19157
gen 19158
gen 19159
mp 661 18758 19160
intro 19161
mp 569 2553 2553
intro 19163
intro 19164
mp 577 2553 19165
intro 19166
dne 19167
mp 569 2553 19168
mp 575 2553 2553
intro 19170
intro 19171
mp 577 2553 19172
intro 19173
dne 19174
= 4554 18794
imp 19176 89
all 19177
imp 19178 89
= 18056 17
imp 19180 89
all 19181
+ 628 127
+ 17522 142
= 19183 19184
imp 19185 89
all 19186
imp 19187 89
* 8 17490
+ 19189 127
= 4554 19190
spec 19186 8 2553
* 18 17517
+ 19193 142
= 9695 19194
* 5 17490
+ 19196 127
refl 621
law 19198
subst 2191 621 19197 2553 19199
* 17 17517
+ 19201 142
+ 19202 1
= 19203 19194
* 17517 5
= 1 19205
refl 18056
law 19207
subst 19206 18056 17 2553 19208
subst 1762 17 18056 19209 8815
+ 19202 19205
= 19211 1
* 1 7167
* 5 7167
+ 286 127
+ 19214 19215
+ 5 19216
+ 8673 19217
+ 19213 19218
+ 1 19219
= 1 19194
= 19194 1
+ 19214 286
+ 5 19223
+ 8673 19224
+ 19213 19225
+ 1 19226
+ 19227 127
* 5 7229
* 17 7229
+ 19230 9283
+ 17 19231
+ 1049 19232
+ 19229 19233
+ 5 19234
+ 19235 142
= 19236 1
+ 19226 127
+ 1 19238
+ 19234 142
+ 5 19240
= 19241 8
= 19240 1
+ 19225 127
+ 19213 19244
+ 19233 142
+ 19229 19246
+ 19229 1
= 19247 19248
= 19246 1
+ 19224 127
+ 8673 19251
+ 19232 142
+ 1049 19253
+ 1049 1
= 19254 19255
= 19253 1
+ 19223 127
+ 5 19258
+ 19231 142
+ 17 19260
= 19261 25
+ 19231 1
+ 9283 1
+ 19230 19264
= 19263 19265
* 621 628
* 127 19267
+ 19268 5
+ 19269 1
+ 19268 8
= 19270 19271
all 19272
spec 23 19214 2553
spec 19273 286 19274
spec 19266 127 19275
refl 19259
law 19277
subst 19262 19258 19216 19276 19278
+ 19232 1
+ 17 19263
= 19280 19281
+ 127 8
= 174 19283
all 19284
spec 23 5 2553
spec 19285 19223 19286
spec 19282 127 19287
subst 19257 19259 19217 19279 19288
refl 19252
law 19290
subst 19256 19251 19217 19289 19291
+ 19233 1
+ 1049 19280
= 19293 19294
+ 9421 5
+ 19296 1
+ 9421 8
= 19297 19298
all 19299
spec 23 8673 2553
spec 19300 19224 19301
spec 19295 127 19302
subst 19250 19252 19218 19292 19303
refl 19245
law 19305
subst 19249 19244 19218 19304 19306
+ 19234 1
+ 19229 19293
= 19308 19309
* 17 19267
+ 19311 5
+ 19312 1
+ 19311 8
= 19313 19314
all 19315
spec 23 19213 2553
spec 19316 19225 19317
spec 19310 127 19318
subst 19243 19245 19219 19307 19319
refl 19239
law 19321
subst 19242 19238 19219 19320 19322
+ 19235 1
+ 5 19308
= 19324 19325
spec 23 1 2553
spec 22 19226 19327
spec 19326 127 19328
subst 19237 19239 19220 19323 19329
= 19194 8605
= 19193 1
+ 7167 285
+ 51 19333
* 13 19334
+ 7229 621
+ 51 19336
* 10107 19337
= 19338 1
+ 19213 8673
+ 1 19340
+ 19341 19224
+ 19229 1049
+ 5 19343
+ 19344 19232
= 19345 1
+ 19340 19224
+ 1 19347
+ 19343 19232
+ 5 19349
= 19350 8
+ 19343 1
+ 19229 19255
= 19352 19353
spec 19316 8673 19317
spec 19354 19224 19355
refl 19348
law 19357
subst 19351 19347 19226 19356 19358
+ 19344 1
+ 5 19352
= 19360 19361
spec 22 19340 19327
spec 19362 19224 19363
subst 19346 19348 19227 19359 19364
* 1 19334
* 5 19334
+ 19366 19367
* 5 19337
* 17 19337
+ 19369 19370
= 19371 1
+ 19341 19367
+ 19344 19370
= 19374 19360
= 19370 1
* 5 51
* 5 19333
+ 19377 19378
* 17 19336
+ 6932 19380
= 19381 1
+ 5 19378
+ 17 19380
= 19384 25
+ 7229 1
* 17 19386
+ 19230 70
= 19387 19388
* 127 8
+ 163 370
= 19390 19391
all 19392
spec 74 5 2553
spec 19393 7167 19394
spec 19389 285 19395
refl 19383
law 19397
subst 19385 19378 19223 19396 19398
+ 1 19380
= 19381 19400
refl 19379
law 19402
subst 19401 19377 5 13415 19403
subst 19382 19383 19224 19399 19404
* 17 328
+ 6932 70
= 19406 19407
spec 19393 51 19394
spec 19408 19333 19409
subst 19376 19379 19224 19405 19410
refl 19373
law 19412
subst 19375 19367 19224 19411 19413
+ 1 19370
= 19371 19415
= 19369 1
* 1 19333
+ 52 19418
* 5 19336
+ 19377 19420
= 19421 1
+ 1 19418
+ 5 19420
= 19424 8
* 5 19386
+ 19229 59
= 19426 19427
spec 74 1 2553
spec 73 7167 19429
spec 19428 285 19430
refl 19423
law 19432
subst 19425 19418 19340 19431 19433
+ 1 19420
= 19421 19435
spec 53 1 2553
refl 19419
law 19438
subst 19436 52 1 19437 19439
subst 19422 19423 19341 19434 19440
* 5 328
+ 19377 59
= 19442 19443
spec 73 51 19429
spec 19444 19333 19445
subst 19417 19419 19341 19441 19446
refl 19368
law 19448
subst 19416 19366 19341 19447 19449
subst 19372 19373 19342 19414 19450
* 10107 1
+ 59 70
= 19452 19453
spec 80 1 2553
spec 79 5 19455
spec 19454 19334 19456
subst 19339 19368 19342 19451 19457
subst 19339 19342 19227 19365 19458
* 13 17490
* 10107 17517
= 19461 19452
= 17517 1
+ 19333 51
+ 19336 51
= 19465 1
+ 7167 3525
+ 7229 328
+ 51 19386
= 19468 19469
+ 19267 8
+ 19267 1
+ 5 19472
= 19471 19473
all 19474
spec 34 7167 2553
spec 19475 51 19476
spec 19470 285 19477
+ 7167 2481
+ 7229 2513
= 19480 19386
refl 19479
law 19482
subst 19481 2481 3525 3543 19483
+ 19336 1
+ 7229 1562
= 19485 19486
+ 19267 5
+ 19488 1
= 19489 19471
all 19490
spec 23 7167 2553
spec 19491 285 19492
spec 19487 51 19493
subst 19466 19479 19467 19484 19494
subst 19466 19467 19334 19478 19495
s 19333
= 1 19465
+ 19333 0
s 19499
+ 19336 0
s 19501
= 19502 208
add0 19333
law 19504
refl 19500
law 19506
subst 19503 19499 19333 19505 19507
addS 19333 0
law 19509
subst 19466 19500 19497 19508 19510
refl 19464
law 19512
subst 19498 19464 19497 19511 19513
= 17517 208
= 17516 1
* 4921 285
* 3525 621
= 19518 1
+ 285 7167
spec 3541 7167 3542
+ 18879 7167
* 51 621
+ 19523 7229
+ 1 7229
= 19524 19525
spec 56 285 2553
refl 19522
law 19528
subst 19526 18879 285 19527 19529
* 3525 1
+ 55 1342
= 19531 19532
+ 51 5
* 19534 1
+ 55 59
= 19535 19536
all 19537
spec 80 51 2553
spec 19538 142 19539
spec 19533 285 19540
subst 19519 19522 19520 19530 19541
subst 19519 19520 19333 19521 19542
= 17516 9309
refl 17489
law 19545
subst 19544 322 4921 4945 19546
subst 19516 19517 19333 19543 19547
refl 17490
law 19549
subst 19515 17489 19333 19548 19550
subst 19463 19497 19464 19514 19551
subst 19463 19464 19334 19496 19552
refl 19460
law 19554
subst 19462 17490 19334 19553 19555
= 19193 17522
refl 19189
law 19558
subst 19557 8 13 10133 19559
subst 19332 19460 19335 19556 19560
subst 19332 19335 19227 19459 19561
refl 19190
law 19563
subst 19331 19189 19227 19562 19564
subst 19222 19228 19220 19330 19565
subst 19221 19190 19220 19566 19564
+ 19217 19341
+ 9283 142
+ 19230 19569
+ 17 19570
+ 19571 19344
= 19572 1
+ 8673 19216
+ 19213 19574
+ 1 19575
+ 5 19576
+ 1049 19570
+ 19229 19578
+ 5 19579
+ 17 19580
= 19581 1
+ 5 19575
+ 1 19583
+ 17 19579
+ 5 19585
= 19586 8
= 19585 1
+ 5 19574
+ 19213 19589
+ 17 19578
+ 19229 19591
= 19592 19248
+ 17 19255
+ 1049 25
= 19594 19595
+ 5 128
= 19283 19597
all 19598
spec 34 5 2553
spec 19599 8673 19600
spec 19596 19216 19601
refl 19590
law 19603
subst 19593 19589 19218 19602 19604
+ 17 19248
+ 19229 25
= 19606 19607
spec 19599 19213 19600
spec 19608 19574 19609
subst 19588 19590 19219 19605 19610
refl 19584
law 19612
subst 19587 19583 19219 19611 19613
spec 19599 1 19600
spec 32 19575 19615
subst 19582 19584 19220 19614 19616
+ 19216 19341
+ 5 19618
+ 19570 19344
+ 17 19620
= 19621 25
= 19620 1
+ 8673 19215
+ 19213 19624
+ 1 19625
+ 19214 19626
+ 1049 19569
+ 19229 19628
+ 5 19629
+ 19230 19630
= 19631 1
+ 19214 19625
+ 1 19633
+ 19230 19629
+ 5 19635
= 19636 8
= 19635 1
+ 19214 19624
+ 19213 19639
+ 19230 19628
+ 19229 19641
= 19642 19248
+ 19230 19255
+ 19230 1
+ 1049 19645
= 19644 19646
+ 19268 1
+ 5 19648
= 19271 19649
all 19650
spec 34 19214 2553
spec 19651 8673 19652
spec 19647 19215 19653
refl 19640
law 19655
subst 19643 19639 19574 19654 19656
+ 19230 19248
+ 19229 19645
= 19658 19659
spec 19651 19213 19652
spec 19660 19624 19661
subst 19638 19640 19575 19657 19662
refl 19634
law 19664
subst 19637 19633 19575 19663 19665
+ 19230 8
+ 5 19645
= 19667 19668
spec 19651 1 19652
spec 19669 19625 19670
subst 19632 19634 19576 19666 19671
+ 19215 19341
+ 19214 19673
+ 19569 19344
+ 19230 19675
= 19676 19645
= 19675 1
+ 8673 127
+ 19213 19679
+ 1 19680
+ 286 19681
+ 1049 142
+ 19229 19683
+ 5 19684
+ 9283 19685
= 19686 1
+ 286 19680
+ 1 19688
+ 9283 19684
+ 5 19690
= 19691 8
= 19690 1
+ 286 19679
+ 19213 19694
+ 9283 19683
+ 19229 19696
= 19697 19248
+ 9283 19255
+ 1049 19264
= 19699 19700
+ 9351 8
+ 9351 1
+ 5 19703
= 19702 19704
all 19705
spec 34 286 2553
spec 19706 8673 19707
spec 19701 127 19708
refl 19695
law 19710
subst 19698 19694 19624 19709 19711
+ 9283 19248
+ 19229 19264
= 19713 19714
spec 19706 19213 19707
spec 19715 19679 19716
subst 19693 19695 19625 19712 19717
refl 19689
law 19719
subst 19692 19688 19625 19718 19720
+ 9283 8
+ 5 19264
= 19722 19723
spec 19706 1 19707
spec 19724 19680 19725
subst 19687 19689 19626 19721 19726
+ 127 19341
+ 286 19728
+ 142 19344
+ 9283 19730
= 19731 19264
= 19730 1
+ 127 19340
+ 1 19734
+ 142 19343
+ 5 19736
= 19737 8
= 19736 1
+ 127 8673
+ 19213 19740
+ 142 1049
+ 19229 19742
= 19743 19248
spec 9291 8673 9292
refl 19741
law 19746
subst 19744 19740 19679 19745 19747
+ 142 19248
+ 19229 143
= 19749 19750
+ 285 8
+ 5 1403
= 19752 19753
all 19754
spec 34 127 2553
spec 19755 19213 19756
spec 19751 8673 19757
subst 19739 19741 19680 19748 19758
refl 19735
law 19760
subst 19738 19734 19680 19759 19761
spec 19755 1 19756
spec 13726 19340 19763
subst 19733 19735 19681 19762 19764
refl 19729
law 19766
subst 19732 19728 19681 19765 19767
+ 19569 1
+ 9283 143
= 19769 19770
+ 9351 5
+ 19772 1
= 19773 19702
all 19774
spec 23 286 2553
spec 19775 127 19776
spec 19771 19341 19777
subst 19678 19729 19682 19768 19778
subst 19678 19682 19626 19727 19779
refl 19674
law 19781
subst 19677 19673 19626 19780 19782
+ 19570 1
+ 19230 19769
= 19784 19785
spec 19273 19215 19274
spec 19786 19341 19787
subst 19623 19674 19627 19783 19788
subst 19623 19627 19576 19672 19789
refl 19619
law 19791
subst 19622 19618 19576 19790 19792
+ 19571 1
+ 17 19784
= 19794 19795
spec 19285 19216 19286
spec 19796 19341 19797
subst 19573 19619 19577 19793 19798
subst 19573 19577 19220 19617 19799
+ 19217 18056
+ 19571 19205
= 19802 19794
= 19205 1
* 19334 1
* 19337 5
= 19806 1
* 19333 1
+ 55 19808
* 19336 5
+ 251 19810
= 19811 1
+ 1 19808
+ 5 19810
= 19814 8
= 19810 1
+ 12876 1342
* 7229 5
+ 19818 7243
= 19819 1
+ 19213 1342
+ 19229 7243
= 19822 19248
= 1613 9309
spec 66 285 2553
spec 19824 1 19825
refl 19821
law 19827
subst 19823 1342 8673 19826 19828
= 19819 10426
= 19818 1
* 142 8673
* 285 1049
= 19833 1
* 6445 285
* 286 1
* 5 1342
= 19836 19837
spec 85 142 6413
spec 19838 285 19839
* 1006 285
* 1847 621
= 19842 9309
spec 12846 1 12847
refl 19841
law 19845
subst 19843 1006 6445 19844 19846
= 1 19842
spec 14935 1 14936
spec 6472 285 19849
subst 19848 19841 19832 19850 19846
subst 19834 19841 19835 19847 19851
subst 19834 19835 19213 19840 19852
* 285 7243
= 19854 1342
refl 12877
law 19856
subst 19855 1342 8673 19826 19857
* 7229 1
* 285 1613
= 19859 19860
spec 14935 285 14936
spec 19861 1 19862
subst 19831 12877 19832 19858 19863
subst 19831 19832 19213 19853 19864
refl 19817
law 19866
subst 19830 12876 19213 19865 19867
subst 19820 19821 19340 19829 19868
* 19336 1
+ 19859 1613
= 19870 19871
* 19488 1
* 19267 1
+ 19874 59
= 19873 19875
all 19876
spec 80 7167 2553
spec 19877 285 19878
spec 19872 1 19879
subst 19816 19817 19340 19869 19880
refl 19813
law 19882
subst 19815 19808 19340 19881 19883
+ 1 19810
= 19811 19885
refl 19809
law 19887
subst 19886 55 1 15186 19888
subst 19812 19813 19341 19884 19889
* 19337 1
+ 55 19870
= 19891 19892
spec 19538 19333 19539
spec 19893 1 19894
subst 19807 19809 19341 19890 19895
= 19205 64
subst 19897 17490 19334 19553 19208
subst 19804 19805 19341 19896 19898
refl 19801
law 19900
subst 19803 18056 19341 19899 19901
+ 1 19205
= 19211 19903
= 19202 1
= 19202 8605
= 19201 1
= 19201 70
refl 19196
law 19909
subst 19908 17490 19334 19553 19910
subst 19907 19367 19224 19411 19911
refl 19197
law 19913
subst 19906 19196 19224 19912 19914
subst 19905 19251 19217 19289 19915
+ 19197 18056
refl 19917
law 19918
subst 19904 19197 19217 19916 19919
subst 19212 19801 19568 19902 19920
subst 19212 19568 19220 19800 19921
subst 19212 19220 19190 19567 19922
subst 19204 18056 17 19210 19923
subst 19195 19197 621 19200 19924
mp 19191 19192 19925
intro 19926
mp 19188 2553 19927
intro 19928
gen 19929
mp 19182 2553 19930
intro 19931
dne 19932
mp 19179 2553 19933
intro 19934
gen 19935
mp 574 19175 19936
intro 19937
dne 19938
mp 588 19169 19939
intro 19940
intro 19941
intro 19942
gen 19943
gen 19944
gen 19945
gen 19946
gen 19947
mp 598 19162 19948
intro 19949
* 770 1974
+ 127 19951
= 19952 1
* 127 127
* 17 19954
* 1 19955
+ 17 2101
+ 5 19957
+ 19956 19958
+ 6402 19959
+ 6393 19960
+ 64 19961
* 5 1974
+ 19963 127
* 19964 322
+ 19965 17
= 1 19966
= 19966 1
+ 19956 19957
+ 6402 19969
+ 6393 19970
+ 64 19971
+ 19972 5
* 5 2096
* 142 142
* 127 19975
* 5 19976
+ 127 6404
+ 19977 19978
+ 6405 19979
+ 19974 19980
+ 6409 19981
+ 19982 17
= 19983 1
+ 19971 5
+ 64 19985
+ 19981 17
+ 6409 19987
+ 6409 1
= 19988 19989
= 19987 1
+ 19970 5
+ 6393 19992
+ 19980 17
+ 19974 19994
+ 19974 1
= 19995 19996
= 19994 1
+ 19969 5
+ 6402 19999
+ 19979 17
+ 6405 20001
+ 6405 1
= 20002 20003
= 20001 1
+ 19957 5
+ 19956 20006
+ 19978 17
+ 19977 20008
+ 19977 1
= 20009 20010
= 20008 1
+ 5 2101
+ 17 20013
+ 127 25
+ 17 128
= 20015 20016
spec 13727 5 13728
spec 20017 2101 20018
+ 2101 5
+ 17 20020
+ 6404 17
+ 127 20022
= 20023 128
+ 6404 1
+ 1 6404
= 20025 20026
spec 15 2101 2553
spec 20027 5 20028
refl 20021
law 20030
subst 20024 20020 20013 20029 20031
+ 19978 1
+ 127 20025
= 20033 20034
spec 13741 2101 13742
spec 20035 5 20036
subst 20012 20021 20014 20032 20037
subst 20012 20014 19958 20019 20038
refl 20007
law 20040
subst 20011 20006 19958 20039 20041
+ 19979 1
+ 19977 20033
= 20043 20044
* 285 285
* 142 20046
* 17 20047
+ 20048 5
+ 20049 1
+ 20048 8
= 20050 20051
all 20052
spec 23 19956 2553
spec 20053 19957 20054
spec 20045 5 20055
subst 20005 20007 19959 20042 20056
refl 20000
law 20058
subst 20004 19999 19959 20057 20059
+ 19980 1
+ 6405 20043
= 20061 20062
* 17 7167
+ 20064 5
+ 20065 1
+ 20064 8
= 20066 20067
all 20068
spec 23 6402 2553
spec 20069 19969 20070
spec 20063 5 20071
subst 19998 20000 19960 20060 20072
refl 19993
law 20074
subst 19997 19992 19960 20073 20075
+ 19981 1
+ 19974 20061
= 20077 20078
* 17 901
+ 20080 5
+ 20081 1
+ 20080 8
= 20082 20083
all 20084
spec 23 6393 2553
spec 20085 19970 20086
spec 20079 5 20087
subst 19991 19993 19961 20076 20088
refl 19986
law 20090
subst 19990 19985 19961 20089 20091
+ 19982 1
+ 6409 20077
= 20093 20094
+ 20020 1
+ 2101 8
= 20096 20097
all 20098
spec 23 64 2553
spec 20099 19971 20100
spec 20095 5 20101
subst 19984 19986 19962 20092 20102
= 19966 42
= 19965 1
+ 6402 17
+ 64 20106
* 20107 13680
+ 6405 127
+ 6409 20109
* 20110 4921
= 20111 1
+ 64 6393
+ 20113 19970
+ 6409 19974
+ 20115 1
+ 6409 19996
= 20116 20117
spec 20099 6393 20100
spec 20118 19970 20119
* 64 13680
* 20106 13680
+ 20121 20122
* 6409 4921
* 20109 4921
+ 20124 20125
= 20126 1
+ 20113 20122
+ 20115 20125
= 20129 20116
= 20125 1
+ 6402 19956
+ 20132 19957
+ 6405 19977
+ 20134 1
+ 6405 20010
= 20135 20136
spec 20069 19956 20070
spec 20137 19957 20138
* 6402 13680
* 17 13680
+ 20140 20141
* 6405 4921
* 127 4921
+ 20143 20144
= 20145 1
+ 20132 20141
+ 20134 20144
= 20148 20135
= 20144 1
+ 6932 2101
* 127 51
+ 20152 6404
= 20153 20026
refl 20151
law 20155
subst 20154 6932 17 6933 20156
* 127 328
+ 20152 370
= 20158 20159
* 142 8
+ 1879 1006
= 20161 20162
all 20163
spec 74 17 2553
spec 20164 51 20165
spec 20160 127 20166
subst 20150 20151 19957 20157 20167
refl 20147
law 20169
subst 20149 20141 19957 20168 20170
+ 1 20144
= 20145 20172
= 20143 1
* 6402 51
* 6402 127
+ 20175 20176
* 6405 51
* 6405 142
+ 20178 20179
= 20180 1
+ 6402 20176
+ 6405 20179
= 20183 20003
= 20179 1
* 2101 127
* 1 20186
* 6404 142
* 5 20188
= 20189 59
spec 7418 127 7419
refl 20187
law 20192
subst 20190 20186 19955 20191 20193
* 6405 1
* 5 7416
= 20195 20196
spec 85 2101 6413
spec 20197 127 20198
subst 20185 20187 19956 20194 20199
refl 20182
law 20201
subst 20184 20176 19956 20200 20202
+ 1 20179
= 20180 20204
spec 53 6402 2553
refl 20177
law 20207
subst 20205 20175 6402 20206 20208
subst 20181 20182 20132 20203 20209
* 6405 328
+ 20178 20195
= 20211 20212
* 20064 8
* 20064 5
* 20064 1
+ 20215 20216
= 20214 20217
all 20218
spec 74 6402 2553
spec 20219 51 20220
spec 20213 127 20221
subst 20174 20177 20132 20210 20222
refl 20142
law 20224
subst 20173 20140 20132 20223 20225
subst 20146 20147 20133 20171 20226
* 20109 1
+ 20195 370
= 20228 20229
* 20065 1
+ 20216 59
= 20231 20232
all 20233
spec 80 6402 2553
spec 20234 17 20235
spec 20230 13680 20236
subst 20131 20142 20133 20227 20237
subst 20131 20133 19970 20139 20238
refl 20128
law 20240
subst 20130 20122 19970 20239 20241
+ 1 20125
= 20126 20243
= 20124 1
* 64 51
* 64 127
+ 20246 20247
* 6409 51
* 6409 142
+ 20249 20250
= 20251 1
+ 64 20247
+ 6409 20250
= 20254 19989
spec 6412 127 6414
refl 20253
law 20257
subst 20255 20247 6393 20256 20258
+ 1 20250
= 20251 20260
spec 53 64 2553
refl 20248
law 20263
subst 20261 20246 64 20262 20264
subst 20252 20253 20113 20259 20265
* 6409 328
+ 20249 6410
= 20267 20268
* 2101 8
* 2101 5
+ 20271 7384
= 20270 20272
all 20273
spec 74 64 2553
spec 20274 51 20275
spec 20269 127 20276
subst 20245 20248 20113 20266 20277
refl 20123
law 20279
subst 20244 20121 20113 20278 20280
subst 20127 20128 20114 20242 20281
* 20110 1
+ 6410 20228
= 20283 20284
* 20020 1
+ 7384 59
= 20286 20287
all 20288
spec 80 64 2553
spec 20289 20106 20290
spec 20285 13680 20291
subst 20112 20123 20114 20282 20292
subst 20112 20114 19972 20120 20293
* 20107 412
* 20110 322
= 20296 20283
= 322 1
spec 9291 51 9292
= 1 2521
= 2521 1
= 4930 208
refl 13699
law 20303
subst 20302 7978 127 7980 20304
addS 127 0
law 20306
subst 20301 13699 412 20305 20307
refl 3162
law 20309
subst 20300 3162 412 20308 20310
subst 20298 3162 13680 20299 20311
refl 20295
law 20313
subst 20297 412 13680 20312 20314
* 1 322
= 19965 20316
= 19964 1
+ 64 6402
+ 20319 17
+ 6409 6405
+ 20321 1
+ 6409 20003
= 20322 20323
spec 20099 6402 20100
spec 20324 17 20325
= 19964 9695
= 19963 1
* 1 20013
* 5 25
+ 6409 59
= 20330 20331
spec 73 5 19429
spec 20332 2101 20333
= 19963 59
= 1974 1
= 1974 42
refl 554
law 20338
subst 20337 462 2101 6448 20339
subst 20336 20020 20013 20029 20340
refl 557
law 20342
subst 20335 554 20013 20341 20343
subst 20328 20329 20319 20334 20344
refl 558
law 20346
subst 20327 557 20319 20345 20347
subst 20318 20320 20107 20326 20348
refl 559
law 20350
subst 20317 558 20107 20349 20351
subst 20105 20295 20108 20315 20352
subst 20105 20108 19972 20294 20353
refl 560
law 20355
subst 20104 559 19972 20354 20356
subst 19968 19973 19962 20103 20357
subst 19967 560 19962 20358 20356
+ 19956 20013
+ 6402 20360
+ 6393 20361
+ 64 20362
+ 17 20363
+ 17 6404
+ 19977 20365
+ 6405 20366
+ 19974 20367
+ 6409 20368
+ 127 20369
= 20370 1
+ 17 20362
+ 64 20372
+ 127 20368
+ 6409 20374
= 20375 19989
= 20374 1
+ 17 20361
+ 6393 20378
+ 127 20367
+ 19974 20380
= 20381 19996
= 20380 1
+ 17 20360
+ 6402 20384
+ 127 20366
+ 6405 20386
= 20387 20003
= 20386 1
+ 19956 20014
+ 127 20365
+ 19977 20391
= 20392 20010
refl 20390
law 20394
subst 20393 20014 19958 20019 20395
+ 127 20010
+ 19977 128
= 20397 20398
spec 13727 19956 13728
spec 20399 20013 20400
subst 20389 20390 19959 20396 20401
refl 20385
law 20403
subst 20388 20384 19959 20402 20404
+ 127 20003
+ 6405 128
= 20406 20407
spec 13727 6402 13728
spec 20408 20360 20409
subst 20383 20385 19960 20405 20410
refl 20379
law 20412
subst 20382 20378 19960 20411 20413
+ 127 19996
+ 19974 128
= 20415 20416
spec 13727 6393 13728
spec 20417 20361 20418
subst 20377 20379 19961 20414 20419
refl 20373
law 20421
subst 20376 20372 19961 20420 20422
+ 127 19989
+ 6409 128
= 20424 20425
spec 13727 64 13728
spec 20426 20362 20427
subst 20371 20373 19962 20423 20428
= 19952 128
= 19951 1
+ 1 1150
+ 51 20432
* 20433 20013
+ 5 6453
+ 51 20435
* 20436 20365
= 20437 1
+ 6393 20132
+ 64 20439
+ 20013 20440
+ 19974 20134
+ 6409 20442
+ 20365 20443
= 20444 1
+ 19956 2101
+ 6402 20446
+ 6393 20447
+ 64 20448
+ 5 20449
+ 19977 6404
+ 6405 20451
+ 19974 20452
+ 6409 20453
+ 17 20454
= 20455 1
+ 5 20448
+ 64 20457
+ 17 20453
+ 6409 20459
= 20460 19989
= 20459 1
+ 5 20447
+ 6393 20463
+ 17 20452
+ 19974 20465
= 20466 19996
= 20465 1
+ 5 20446
+ 6402 20469
+ 17 20451
+ 6405 20471
= 20472 20003
+ 17 20010
+ 19977 25
= 20474 20475
spec 19599 19956 19600
spec 20476 2101 20477
refl 20470
law 20479
subst 20473 20469 20360 20478 20480
+ 17 20003
+ 6405 25
= 20482 20483
spec 19599 6402 19600
spec 20484 20446 20485
subst 20468 20470 20361 20481 20486
refl 20464
law 20488
subst 20467 20463 20361 20487 20489
+ 17 19996
+ 19974 25
= 20491 20492
spec 19599 6393 19600
spec 20493 20447 20494
subst 20462 20464 20362 20490 20495
refl 20458
law 20497
subst 20461 20457 20362 20496 20498
+ 17 19989
+ 6409 25
= 20500 20501
spec 19599 64 19600
spec 20502 20448 20503
subst 20456 20458 20363 20499 20504
+ 2101 20440
+ 5 20506
+ 6404 20443
+ 17 20508
= 20509 25
= 20508 1
+ 2101 20439
+ 64 20512
+ 6404 20442
+ 6409 20514
= 20515 19989
= 20514 1
+ 2101 20132
+ 6393 20518
+ 6404 20134
+ 19974 20520
= 20521 19996
= 20520 1
+ 2101 19956
+ 6402 20524
+ 6404 19977
+ 6405 20526
= 20527 20003
spec 20027 19956 20028
refl 20525
law 20530
subst 20528 20524 20446 20529 20531
+ 6404 20003
+ 6405 20025
= 20533 20534
+ 7167 8
+ 7167 1
+ 5 20537
= 20536 20538
all 20539
spec 34 2101 2553
spec 20540 6402 20541
spec 20535 19956 20542
subst 20523 20525 20447 20532 20543
refl 20519
law 20545
subst 20522 20518 20447 20544 20546
+ 6404 19996
+ 19974 20025
= 20548 20549
spec 20540 6393 20541
spec 20550 20132 20551
subst 20517 20519 20448 20547 20552
refl 20513
law 20554
subst 20516 20512 20448 20553 20555
+ 6404 19989
+ 6409 20025
= 20557 20558
spec 20540 64 20541
spec 20559 20439 20560
subst 20511 20513 20449 20556 20561
refl 20507
law 20563
subst 20510 20506 20449 20562 20564
+ 20365 1
+ 17 20025
= 20566 20567
spec 19285 2101 19286
spec 20568 20440 20569
subst 20445 20507 20450 20565 20570
subst 20445 20450 20363 20505 20571
* 51 20013
* 20432 20013
+ 20573 20574
* 51 20365
* 20435 20365
+ 20576 20577
= 20578 1
+ 20013 20574
+ 20365 20577
= 20581 20566
= 20577 1
+ 6393 19956
+ 20319 20584
+ 19974 19977
+ 20321 20586
= 20587 1
+ 6402 20584
+ 64 20589
+ 6405 20586
+ 6409 20591
= 20592 19989
+ 6405 19996
+ 19974 20003
= 20594 20595
+ 20064 1
+ 5 20597
= 20067 20598
all 20599
spec 34 6402 2553
spec 20600 6393 20601
spec 20596 19956 20602
refl 20590
law 20604
subst 20593 20589 20439 20603 20605
spec 20324 20584 20325
subst 20588 20590 20440 20606 20607
* 1150 20013
+ 20329 20609
* 5 20365
* 6453 20365
+ 20611 20612
= 20613 1
+ 20319 20609
+ 20321 20612
= 20616 20322
= 20612 1
* 1150 5
* 1150 2101
+ 20619 20620
* 6453 17
* 6453 6404
+ 20622 20623
= 20624 1
+ 6393 20620
+ 19974 20623
= 20627 19996
= 20623 1
* 127 2101
* 1 20630
* 142 6404
* 5 20632
= 20633 59
= 20632 1
* 462 127
* 1973 142
= 20637 6445
refl 20636
law 20639
subst 20638 462 2101 6448 20640
= 1 20637
* 142 370
= 7365 20643
spec 6473 17 6474
spec 20644 127 20645
subst 20642 20636 20630 20646 20640
subst 20635 20636 20186 20641 20647
subst 20635 20186 19955 20191 20648
refl 20631
law 20650
subst 20634 20630 19955 20649 20651
spec 6456 2101 6457
subst 20629 20631 19956 20652 20653
refl 20626
law 20655
subst 20628 20620 19956 20654 20656
+ 1 20623
= 20624 20658
= 20622 1
* 5 161
= 20661 59
refl 5397
law 20663
subst 20662 163 6383 12858 20664
spec 6456 5 6457
subst 20660 5397 6393 20665 20666
refl 20621
law 20668
subst 20659 20619 6393 20667 20669
subst 20625 20626 20584 20657 20670
* 6453 25
+ 20622 6454
= 20672 20673
* 2091 8
* 2091 5
* 2091 1
+ 20676 20677
= 20675 20678
all 20679
spec 74 1150 2553
spec 20680 5 20681
spec 20674 2101 20682
subst 20618 20621 20584 20671 20683
refl 20615
law 20685
subst 20617 20609 20584 20684 20686
+ 1 20612
= 20613 20688
refl 20610
law 20690
subst 20689 20329 20319 20334 20691
subst 20614 20615 20585 20687 20692
* 20435 1
+ 59 6454
= 20694 20695
spec 79 1150 19455
spec 20696 20013 20697
subst 20583 20610 20585 20693 20698
subst 20583 20585 20440 20608 20699
refl 20580
law 20701
subst 20582 20574 20440 20700 20702
+ 1 20577
= 20578 20704
= 20576 1
* 51 2101
+ 251 20707
* 51 6404
+ 14417 20709
= 20710 1
+ 5 20707
+ 17 20709
= 20713 25
spec 56 2101 2553
refl 20712
law 20716
subst 20714 20707 2101 20715 20717
+ 1 20709
= 20710 20719
spec 56 5 2553
refl 20708
law 20722
subst 20720 251 5 20721 20723
subst 20711 20712 20013 20718 20724
* 51 25
+ 14417 55
= 20726 20727
* 51 8
+ 251 55
= 20729 20730
all 20731
spec 74 51 2553
spec 20732 5 20733
spec 20728 2101 20734
subst 20706 20708 20013 20725 20735
refl 20575
law 20737
subst 20705 20573 20013 20736 20738
subst 20579 20580 20441 20703 20739
* 20436 1
+ 55 20694
= 20741 20742
spec 19538 20432 19539
spec 20743 20013 20744
subst 20438 20575 20441 20740 20745
subst 20438 20441 20363 20572 20746
* 20433 554
* 20436 1974
= 20749 20741
refl 20748
law 20751
subst 20750 554 20013 20341 20752
* 1 1974
= 19951 20754
= 770 1
+ 20432 51
+ 20435 51
= 20758 1
+ 51 1150
+ 1 20760
+ 5 328
+ 51 8
= 20762 20763
spec 34 1 2553
spec 33 51 20765
spec 20764 1150 20766
+ 1150 51
+ 1 20768
+ 6453 51
+ 5 20770
= 20771 8
+ 6453 1
+ 1 6453
= 20773 20774
spec 15 1150 2553
spec 20775 51 20776
refl 20769
law 20778
subst 20772 20768 20760 20777 20779
+ 20435 1
+ 5 20773
= 20781 20782
spec 22 1150 19327
spec 20783 51 20784
subst 20759 20769 20761 20780 20785
subst 20759 20761 20433 20767 20786
s 20432
= 1 20758
+ 20432 0
s 20790
+ 20435 0
s 20792
= 20793 208
add0 20432
law 20795
refl 20791
law 20797
subst 20794 20790 20432 20796 20798
addS 20432 0
law 20800
subst 20759 20791 20788 20799 20801
refl 20757
law 20803
subst 20789 20757 20788 20802 20804
= 770 208
= 672 1
* 13680 1
* 4921 5
= 20809 1
+ 55 370
+ 251 1879
= 20812 1
+ 1 370
+ 5 1879
= 20815 8
refl 20814
law 20817
subst 20816 370 1150 6462 20818
+ 1 1879
= 20812 20820
refl 20811
law 20822
subst 20821 55 1 15186 20823
subst 20813 20814 20432 20819 20824
* 4921 1
+ 55 1006
= 20826 20827
spec 19538 127 19539
spec 20828 1 20829
subst 20810 20811 20432 20825 20830
= 672 64
refl 417
law 20833
subst 20832 412 13680 20312 20834
subst 20807 20808 20432 20831 20835
refl 553
law 20837
subst 20806 417 20432 20836 20838
subst 20756 20788 20757 20805 20839
subst 20756 20757 20433 20787 20840
refl 555
law 20842
subst 20755 553 20433 20841 20843
subst 20431 20748 20434 20753 20844
subst 20431 20434 20363 20747 20845
refl 556
law 20847
subst 20430 555 20363 20846 20848
subst 19953 20364 19962 20429 20849
subst 19953 19962 560 20359 20850
gen 20851
gen 20852
gen 20853
gen 20854
mp 565 19950 20855
intro 20856
imp 532 18766
all 20858
imp 20859 89
all 20860
imp 20861 89
imp 219 20862
all 20863
spec 20863 1 2553
mp 107 20865 15387
intro 20866
imp 416 18766
all 20868
imp 20869 89
all 20870
imp 20871 89
imp 349 20872
imp 20863 20873
all 20874
imp 15106 543
all 20876
imp 20877 89
all 20878
imp 20879 89
imp 112 20880
ind 20863
s 8497
* 20883 1
* 271 0
s 20885
= 20884 20886
imp 20887 89
all 20888
imp 20889 89
imp 15106 20890
all 20891
spec 20878 0 2553
mp 20892 20893 15121
intro 20894
intro 20895
mp 20881 20882 20896
spec 18015 5 18016
mp 117 20898 18018
mp 349 20899 2553
mp 219 2553 20900
* 17517 17
s 20902
= 18776 20903
imp 20904 89
all 20905
imp 20906 89
imp 7567 20907
all 20908
imp 20909 89
all 20910
imp 20911 89
* 493 5
= 20913 18962
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
all 20918
* 623 5
= 20920 18973
imp 20921 89
all 20922
imp 20923 89
imp 20924 89
all 20925
imp 20926 89
imp 1941 20927
imp 18909 20928
imp 17515 20929
imp 7637 20930
imp 4868 2928
imp 361 20932
all 20933
* 789 5
s 18998
= 20935 20936
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 349 20943
imp 7554 20944
imp 20934 20945
imp 7666 20946
all 20947
imp 477 2190
imp 361 20949
all 20950
* 822 5
* 16800 1
s 20953
= 20952 20954
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
imp 349 20961
imp 488 20962
imp 20951 20963
imp 3833 20964
all 20965
all 20966
spec 509 127 2553
spec 20967 17 20968
spec 20948 17 20969
spec 20931 5 20970
mp 473 20971 2553
mp 484 20972 2553
spec 107 17 2553
mp 7451 20973 20974
mp 844 20975 2553
* 19102 17
s 20977
= 19130 20978
imp 20979 89
all 20980
imp 20981 89
imp 10681 20982
all 20983
imp 20984 89
all 20985
imp 20986 89
= 7 893
imp 20988 89
all 20989
imp 20990 89
* 17766 1
* 17797 17
s 20993
= 20992 20994
imp 20995 89
all 20996
imp 20997 89
imp 20991 20998
all 20999
imp 21000 89
all 21001
imp 21002 89
* 142 20978
+ 21004 17
* 19102 21005
s 21006
= 19130 21007
imp 21008 89
all 21009
imp 21010 89
imp 10681 21011
all 21012
* 17 18962
+ 21014 1
spec 21001 21015 2553
* 822 1
= 21017 5
imp 21018 89
all 21019
imp 21020 89
s 19205
* 18825 21022
* 127 21022
+ 21024 5
* 17517 21025
s 21026
= 1 21007
* 19102 1
s 21029
* 142 21030
+ 21031 1
* 19102 21032
s 21033
* 19104 21030
= 21034 21035
* 17797 1
s 21037
* 5 21038
+ 21039 1
* 17797 21040
s 21041
* 17797 5
s 21043
* 21044 21038
= 21042 21045
all 21046
spec 520 17517 2553
spec 21047 127 21048
spec 21036 5 21049
refl 21027
law 21051
subst 21028 21027 21023 21050 21052
imp 4997 89
* 19104 20978
= 19130 21055
imp 21056 89
all 21057
imp 21058 89
* 17797 285
s 21060
= 21017 21061
imp 21062 89
all 21063
imp 21064 89
* 21061 5
= 21017 21066
imp 21067 89
all 21068
imp 21069 89
imp 21065 21070
= 19054 17
imp 21072 89
all 21073
imp 21074 89
= 19054 69
imp 21076 89
all 21077
imp 21078 89
imp 21075 21079
all 21080
* 208 621
s 21082
spec 381 21083 2553
spec 21081 18825 21084
spec 21071 21022 21085
= 20992 21061
imp 21087 89
all 21088
imp 21089 89
imp 8032 21090
spec 21091 1 2553
spec 225 1 2553
spec 224 142 21093
spec 246 142 7568
mp 10681 21095 2553
mp 11175 21094 21096
mp 21054 21097 2553
mp 1982 21092 21098
mp 19134 21086 21099
mp 21059 2553 21100
intro 21101
* 17797 127
s 21103
* 21061 21104
= 20992 21105
imp 21106 89
all 21107
imp 21108 89
subst 7529 1 142 2553 8778
* 893 794
s 21111
* 21112 1
= 21113 5
imp 21114 89
all 21115
imp 21116 89
* 21022 18825
= 1 21055
* 19104 1
* 1 19104
= 21120 21121
spec 66 18825 2553
spec 21122 21022 21123
refl 21023
law 21125
subst 21119 21023 21118 21124 21126
* 16770 1
= 21128 20978
imp 21129 89
all 21130
imp 21131 89
= 21113 21104
imp 21133 89
all 21134
imp 21135 89
* 21104 5
= 21113 21137
imp 21138 89
all 21139
imp 21140 89
imp 21136 21141
* 1355 827
s 21143
* 21144 1
= 21145 17
imp 21146 89
all 21147
imp 21148 89
= 21145 69
imp 21150 89
all 21151
imp 21152 89
imp 21149 21153
all 21154
spec 381 16741 2553
spec 21155 21022 21156
spec 21142 18825 21157
* 16741 17
= 21159 21022
spec 21130 17 2553
mp 21160 21161 2553
intro 21162
mp 21132 21158 21163
subst 21117 21118 21023 21127 21164
subst 21109 142 1 21110 21165
mp 21059 2553 21166
intro 21167
mp 21054 21102 21168
intro 21169
dne 21170
subst 21021 21023 21027 21053 21171
intro 21172
gen 21173
mp 21013 21016 21174
intro 21175
mp 21003 2553 21176
intro 21177
gen 21178
mp 20916 2553 21179
intro 21180
dne 21181
mp 20987 2553 21182
intro 21183
gen 21184
mp 20919 20976 21185
intro 21186
dne 21187
mp 20912 2553 21188
intro 21189
gen 21190
mp 20861 20901 21191
intro 21192
dne 21193
intro 21194
intro 21195
gen 21196
mp 20875 20897 21197
mp 20864 20867 21198
intro 21199
intro 21200
gen 21201
gen 21202
mp 552 20857 21203
intro 21204
s 163
* 17 21206
+ 21207 5
* 127 21208
s 21209
= 21210 1
* 17 17
* 5 21212
* 1 21213
+ 1438 6409
+ 21214 21215
+ 51 21216
s 462
* 21218 21206
= 1 21219
= 21219 1
+ 51 6409
+ 51 1438
* 21222 21223
+ 51 2101
+ 51 6383
* 21225 21226
= 21227 1
+ 21214 6409
+ 21223 21229
* 5 19955
+ 21231 2101
+ 21226 21232
= 21233 1
+ 1438 21229
+ 51 21235
+ 6383 21232
+ 51 21237
= 21238 328
+ 21231 1
+ 6383 21240
+ 6383 1
+ 21231 21242
= 21241 21243
+ 2096 8
+ 2096 1
+ 5 21246
= 21245 21247
all 21248
spec 34 1438 2553
spec 21249 21214 21250
spec 21244 6409 21251
refl 21236
law 21253
subst 21239 21235 21216 21252 21254
+ 21226 1
+ 51 21242
= 21256 21257
+ 19534 1
= 21259 20763
all 21260
spec 23 51 2553
spec 21261 1438 21262
spec 21258 21229 21263
subst 21234 21236 21217 21255 21264
* 51 21223
* 6409 21223
+ 21266 21267
* 51 21226
* 2101 21226
+ 21269 21270
= 21271 1
+ 21223 21267
+ 21226 21270
= 21274 21256
= 21270 1
+ 6409 21214
+ 2101 1
+ 1 2101
= 21278 21279
spec 15 6409 2553
spec 21280 21214 21281
* 6409 1438
+ 20249 21283
* 2101 51
* 2101 6383
+ 21285 21286
= 21287 1
+ 6409 21283
+ 2101 21286
= 21290 21278
= 21286 1
* 1 21212
* 5 21293
* 5 19954
* 17 21295
= 21296 1
* 64 21212
spec 6412 21212 6414
* 59 21212
* 69 19954
* 1 19954
= 21301 21302
refl 21300
law 21304
subst 21303 59 64 6422 21305
= 1 21301
spec 84 21212 6432
subst 21307 21300 21294 21308 21305
subst 21297 21300 21298 21306 21309
subst 21297 21298 21214 21299 21310
* 17 1438
* 5 21312
* 127 6383
* 17 21314
= 21315 70
= 21314 1
* 1438 17
spec 7393 17 7394
* 70 17
* 163 127
= 21321 1150
refl 21320
law 21323
subst 21322 70 1438 7019 21324
= 1 21321
spec 6429 17 7405
subst 21326 21320 21312 21327 21324
subst 21317 21320 21318 21325 21328
subst 21317 21318 21293 21319 21329
refl 21313
law 21331
subst 21316 21312 21293 21330 21332
spec 9425 1438 9426
subst 21292 21313 21294 21333 21334
subst 21292 21294 21214 21311 21335
refl 21289
law 21337
subst 21291 21283 21214 21336 21338
+ 1 21286
= 21287 21340
spec 53 6409 2553
refl 21284
law 21343
subst 21341 20249 6409 21342 21344
subst 21288 21289 21277 21339 21345
* 2101 328
+ 21285 7384
= 21347 21348
* 6404 8
+ 7385 7416
= 21350 21351
all 21352
spec 74 6409 2553
spec 21353 51 21354
spec 21349 1438 21355
subst 21276 21284 21277 21346 21356
subst 21276 21277 21229 21282 21357
refl 21273
law 21359
subst 21275 21267 21229 21358 21360
+ 1 21270
= 21271 21362
= 21269 1
* 51 51
* 51 1438
+ 21365 21366
* 51 6383
+ 21365 21368
= 21369 1
+ 51 21366
+ 51 21368
= 21372 328
spec 56 1438 2553
refl 21371
law 21375
subst 21373 21366 1438 21374 21376
+ 1 21368
= 21369 21378
spec 56 51 2553
refl 21367
law 21381
subst 21379 21365 51 21380 21382
subst 21370 21371 21223 21377 21383
* 51 328
+ 21365 55
= 21385 21386
spec 20732 51 20733
spec 21387 1438 21388
subst 21364 21367 21223 21384 21389
refl 21268
law 21391
subst 21363 21266 21223 21390 21392
subst 21272 21273 21230 21361 21393
* 21225 1
+ 55 7384
= 21395 21396
spec 19538 6409 19539
spec 21397 21223 21398
subst 21228 21268 21230 21394 21399
subst 21228 21230 21217 21265 21400
* 21222 511
* 21225 21206
= 21403 21395
= 21206 1
+ 1438 51
+ 1 6383
= 21242 21407
spec 15 1438 2553
spec 21408 51 21409
s 1438
+ 6383 51
= 1 21412
= 21412 1
+ 1438 0
s 21415
+ 6383 0
s 21417
= 21418 208
add0 1438
law 21420
refl 21416
law 21422
subst 21419 21415 1438 21421 21423
addS 1438 0
law 21425
subst 21414 21416 21411 21424 21426
refl 21406
law 21428
subst 21413 21406 21411 21427 21429
= 21206 208
refl 511
law 21432
subst 21431 70 1438 7019 21433
subst 21405 21411 21406 21430 21434
subst 21405 21406 21223 21410 21435
refl 21402
law 21437
subst 21404 511 21223 21436 21438
* 1 21206
= 21219 21440
= 21218 1
+ 6409 51
spec 21280 51 21281
s 6409
+ 2101 51
= 1 21446
= 21446 1
+ 6409 0
s 21449
+ 2101 0
s 21451
= 21452 208
add0 6409
law 21454
refl 21450
law 21456
subst 21453 21449 6409 21455 21457
addS 6409 0
law 21459
subst 21448 21450 21445 21458 21460
refl 21443
law 21462
subst 21447 21443 21445 21461 21463
= 21218 208
refl 516
law 21466
subst 21465 69 6409 6900 21467
subst 21442 21445 21443 21464 21468
subst 21442 21443 21222 21444 21469
refl 517
law 21471
subst 21441 516 21222 21470 21472
subst 21221 21402 21224 21439 21473
subst 21221 21224 21217 21401 21474
subst 21220 517 21217 21475 21472
+ 21216 51
+ 6383 2101
+ 21231 21478
+ 21479 51
= 21480 1
+ 51 21215
+ 21214 21482
+ 21231 328
+ 51 21240
= 21484 21485
* 17 19976
+ 21487 8
+ 21487 1
+ 5 21489
= 21488 21490
all 21491
spec 34 21214 2553
spec 21492 51 21493
spec 21486 21215 21494
+ 21215 51
+ 21214 21496
+ 21478 51
+ 21231 21498
= 21499 21240
= 21498 1
+ 1438 21222
+ 6383 328
= 21503 21257
spec 21249 51 21250
spec 21504 6409 21505
+ 1438 21443
+ 6383 21446
= 21508 21242
refl 21507
law 21510
subst 21509 21443 21222 21444 21511
+ 21478 1
+ 6383 21278
= 21513 21514
+ 2096 5
+ 21516 1
= 21517 21245
all 21518
spec 23 1438 2553
spec 21519 6409 21520
spec 21515 51 21521
subst 21501 21507 21502 21512 21522
subst 21501 21502 21482 21506 21523
refl 21497
law 21525
subst 21500 21496 21482 21524 21526
+ 21479 1
+ 21231 21513
= 21528 21529
+ 21487 5
+ 21531 1
= 21532 21488
all 21533
spec 23 21214 2553
spec 21534 21215 21535
spec 21530 51 21536
subst 21481 21497 21483 21527 21537
subst 21481 21483 21217 21495 21538
s 21216
= 1 21480
+ 21216 0
s 21542
+ 21479 0
s 21544
= 21545 208
add0 21216
law 21547
refl 21543
law 21549
subst 21546 21542 21216 21548 21550
addS 21216 0
law 21552
subst 21481 21543 21540 21551 21553
refl 21477
law 21555
subst 21541 21477 21540 21554 21556
= 21210 208
= 21209 1
* 1 6409
+ 21560 5
+ 1 21561
* 17 21562
+ 6399 17
+ 5 21564
* 127 21565
= 21566 1
* 17 21561
+ 70 21568
* 127 21564
+ 163 21570
= 21571 1
+ 1438 21568
+ 6383 21570
= 21574 21242
= 21570 1
* 17 21560
+ 21577 69
* 127 6399
+ 21579 462
= 21580 1
+ 21214 69
+ 21231 462
= 21583 21240
refl 21582
law 21585
subst 21584 69 6409 6900 21586
+ 1 462
= 21580 21588
= 21579 1
* 17 6409
* 1 21591
* 5 20630
= 21593 59
= 20630 1
* 6409 17
spec 9425 17 9426
* 69 17
= 20636 1150
refl 21598
law 21600
subst 21599 69 6409 6900 21601
= 1 20636
spec 9435 17 9436
subst 21603 21598 21591 21604 21601
subst 21595 21598 21596 21602 21605
subst 21595 21596 21213 21597 21606
refl 21592
law 21608
subst 21594 21591 21213 21607 21609
* 1438 6409
spec 7393 6409 7394
* 70 6409
* 163 2101
= 21614 6402
refl 21613
law 21616
subst 21615 70 1438 7019 21617
= 1 21614
spec 6429 6409 7405
subst 21619 21613 21577 21620 21617
subst 21590 21613 21611 21618 21621
subst 21590 21611 21592 21612 21622
subst 21590 21592 21214 21610 21623
refl 21578
law 21625
subst 21589 21577 21214 21624 21626
subst 21581 21582 21229 21587 21627
+ 6399 1
* 127 21629
+ 21579 370
= 21630 21631
spec 20164 21560 20165
spec 21632 5 21633
subst 21576 21578 21229 21628 21634
refl 21573
law 21636
subst 21575 21568 21229 21635 21637
+ 1 21570
= 21571 21639
refl 21569
law 21641
subst 21640 70 1438 7019 21642
subst 21572 21573 21235 21638 21643
spec 20164 1 20165
spec 19392 21561 21645
subst 21567 21569 21235 21644 21646
subst 21567 21235 21216 21252 21647
= 21209 370
= 21208 1
+ 21561 1
+ 21564 5
= 21652 1
+ 21560 13
+ 6399 8
+ 5 21629
= 21655 21656
* 17 6404
+ 21658 8
+ 21658 1
+ 5 21660
= 21659 21661
all 21662
spec 34 21560 2553
spec 21663 1 21664
spec 21657 5 21665
+ 21560 8
+ 6399 18
= 21668 21629
refl 21667
law 21670
subst 21669 8 13 10133 21671
+ 21564 1
+ 6399 25
= 21673 21674
+ 21658 5
+ 21676 1
= 21677 21659
all 21678
spec 23 21560 2553
spec 21679 5 21680
spec 21675 1 21681
subst 21653 21667 21654 21672 21682
subst 21653 21654 21562 21666 21683
= 21208 13
= 21207 1
* 5 21223
* 17 21226
= 21688 1
+ 5 21560
spec 8104 21560 8105
* 5 1438
+ 19377 21692
* 17 6383
+ 6932 21694
= 21695 1
+ 5 21692
+ 17 21694
= 21698 25
= 21694 1
* 64 17
spec 6412 17 6414
* 59 17
* 69 127
= 21704 1150
refl 21703
law 21706
subst 21705 59 64 6422 21707
= 1 21704
spec 84 17 6432
subst 21709 21703 21692 21710 21707
subst 21700 21703 21701 21708 21711
subst 21700 21701 21560 21702 21712
refl 21697
law 21714
subst 21699 21692 21560 21713 21715
+ 1 21694
= 21695 21717
refl 21693
law 21719
subst 21718 19377 5 13415 21720
subst 21696 21697 21690 21716 21721
spec 19408 1438 19409
subst 21689 21693 21690 21722 21723
subst 21689 21690 21561 21691 21724
= 21207 70
refl 512
law 21727
subst 21726 511 21223 21436 21728
subst 21686 21687 21561 21725 21729
refl 513
law 21731
subst 21685 512 21561 21730 21732
subst 21650 21651 21562 21684 21733
refl 514
law 21735
subst 21649 513 21562 21734 21736
subst 21559 21563 21216 21648 21737
refl 515
law 21739
subst 21558 514 21216 21738 21740
subst 21211 21540 21477 21557 21741
subst 21211 21477 21217 21539 21742
subst 21211 21217 517 21476 21743
gen 21744
gen 21745
gen 21746
mp 521 21205 21747
intro 21748
* 16125 5
* 16741 1
s 21751
= 21750 21752
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
= 58 285
imp 21760 89
all 21761
spec 17514 208 2553
spec 356 1 2553
mp 356 21763 21764
= 128 142
imp 21766 89
all 21767
imp 21768 89
spec 7575 127 7588
+ 208 5
= 21771 17
spec 530 5 2553
+ 6 17
= 21774 1
+ 51 13
+ 183 5
= 1 21777
= 21777 1
+ 13678 5
= 21780 1
+ 51 18
= 21782 328
refl 20763
law 21784
subst 21783 8 13 10133 21785
+ 13678 1
+ 51 25
= 21787 21788
spec 21261 5 21262
spec 21789 1 21790
subst 21781 20763 21776 21786 21791
= 21777 13
= 183 1
spec 8104 51 8105
= 1 13694
= 13694 1
= 13698 208
refl 15284
law 21799
subst 21798 9207 5 9209 21800
addS 5 0
law 21802
subst 21797 15284 6 21801 21803
refl 15279
law 21805
subst 21796 15279 6 21804 21806
subst 21794 15279 19534 21795 21807
refl 7
law 21809
subst 21793 6 19534 21808 21810
subst 21779 21259 21776 21792 21811
subst 21778 7 21776 21812 21810
+ 328 5
spec 21261 1 21262
spec 21260 5 21815
= 21774 42
refl 21771
law 21818
subst 21817 208 328 15304 21819
subst 21775 21814 21776 21816 21820
subst 21775 21776 7 21813 21821
subst 21775 7 17 2553 21822
mp 21772 21773 21823
intro 21824
mp 532 21770 21825
mp 21769 21826 2553
mp 1941 21765 21827
* 17648 5
s 21128
= 21829 21830
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
all 21835
imp 21836 89
* 16125 1
* 16124 16124
* 16124 21839
s 21840
= 21838 21841
imp 21842 89
all 21843
= 328 16124
imp 21845 89
all 21846
imp 21847 89
spec 460 489 2553
= 328 672
imp 21850 89
all 21851
imp 21852 89
imp 361 21853
imp 8444 21854
spec 368 183 2553
spec 21855 285 21856
mp 8440 21857 18940
mp 7666 21858 2553
mp 21848 21849 21859
* 667 794
s 21861
* 21862 5
s 21113
= 21863 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
* 322 17
* 322 17647
* 21872 21873
+ 21874 5
* 17648 21875
= 21876 21830
imp 21877 89
all 21878
imp 21879 89
* 412 16124
* 8524 21881
+ 21882 1
spec 21869 21883 2553
* 16125 21883
* 16741 21882
s 21886
= 21885 21887
spec 21878 21882 2553
= 21876 1
* 16125 21882
+ 21891 21838
* 17648 21874
+ 21893 21829
= 21894 1
+ 21891 21841
* 17647 17647
* 17647 21897
s 21898
+ 21893 21899
= 21900 1
* 622 21882
s 21902
+ 21891 21903
* 16679 21874
s 21905
+ 21893 21906
= 21907 1
+ 16125 622
* 21909 21882
s 21910
+ 17648 16679
* 21912 21874
s 21913
* 1 21874
s 21915
= 21914 21916
= 1 16770
= 16770 1
+ 412 183
* 21920 621
s 21921
+ 322 412
* 21923 628
s 21924
= 21925 1
+ 16124 622
s 21927
= 1 21912
+ 17648 1
+ 17647 1
s 21931
= 21930 21932
spec 11 16124 2553
spec 21933 622 21934
refl 21909
law 21936
subst 21929 21909 21928 21935 21937
= 21925 208
* 21923 1
+ 675 417
= 21940 21941
+ 667 5
* 21943 1
+ 18234 59
= 21944 21945
all 21946
spec 80 412 2553
spec 21947 183 21948
spec 21942 621 21949
refl 21922
law 21951
subst 21939 21921 21927 21950 21952
subst 21926 21928 21909 21938 21953
s 9302
= 16770 21955
+ 412 17
s 21957
= 1 21923
addS 412 17
law 21960
refl 21920
law 21962
subst 21959 21920 21958 21961 21963
= 667 208
+ 322 127
= 1 21966
refl 21957
law 21968
subst 21967 21957 142 2553 21969
subst 21965 142 21957 21970 4947
subst 4923 21958 21920 21964 21971
refl 16741
law 21973
subst 21956 322 21920 21972 21974
subst 21919 21922 21909 21954 21975
subst 21918 16741 21909 21976 21974
refl 21911
law 21978
subst 21917 21909 16741 21977 21979
+ 21891 21902
s 21981
+ 21893 21905
s 21983
= 21984 208
= 1 21913
* 21912 1
* 17648 1
* 16679 1
+ 21988 21989
= 21987 21990
+ 21862 5
* 21992 1
* 21862 1
+ 21994 59
= 21993 21995
all 21996
spec 80 16125 2553
spec 21997 622 21998
spec 21991 21882 21999
refl 21910
law 22001
subst 21986 21910 21981 22000 22002
refl 21982
law 22004
subst 21985 21981 21910 22003 22005
addS 21891 21902
law 22007
subst 21908 21982 21911 22006 22008
subst 21908 21911 21887 21980 22009
+ 21893 208
= 21900 22011
= 1 21905
= 21905 1
* 183 8524
* 621 21881
* 22015 22016
* 628 21873
* 1 22018
= 22019 21898
* 412 21872
= 1 22021
= 22021 1
* 412 8509
* 412 17
* 322 22025
= 22026 675
refl 22024
law 22028
subst 22027 8509 621 2553 22029
+ 6399 6383
+ 6409 22031
+ 5 22032
= 1 22026
= 22026 1
+ 5 6409
* 13680 22036
* 4921 19957
= 22038 1
+ 22036 22031
+ 19957 1
+ 17 21278
= 22041 22042
spec 19285 6409 19286
spec 22043 22031 22044
* 51 22036
* 127 22036
+ 22046 22047
* 51 19957
* 142 19957
+ 22049 22050
= 22051 1
+ 22036 22047
+ 19957 22050
= 22054 22041
= 22050 1
+ 6383 6399
+ 1 2096
= 21246 22058
spec 15 6383 2553
spec 22059 6399 22060
* 127 6409
+ 163 22062
* 142 2101
+ 161 22064
= 22065 1
+ 6383 22062
+ 2096 22064
= 22068 21246
= 22064 1
* 5 462
* 17 1973
= 22072 70
refl 22071
law 22074
subst 22073 462 2101 6448 22075
* 6383 17
spec 6486 17 6487
* 163 17
* 161 127
= 22080 1150
refl 22079
law 22082
subst 22081 163 6383 12858 22083
= 1 22080
spec 12864 17 12865
subst 22085 22079 22062 22086 22083
subst 22070 22079 22077 22084 22087
subst 22070 22077 22071 22078 22088
subst 22070 22071 6399 22076 22089
refl 22067
law 22091
subst 22069 22062 6399 22090 22092
+ 1 22064
= 22065 22094
refl 22063
law 22096
subst 22095 163 6383 12858 22097
subst 22066 22067 22057 22093 22098
* 142 25
+ 161 1006
= 22100 22101
* 285 8
+ 1847 1342
= 22103 22104
all 22105
spec 74 127 2553
spec 22106 5 22107
spec 22102 6409 22108
subst 22056 22063 22057 22099 22109
subst 22056 22057 22031 22061 22110
refl 22053
law 22112
subst 22055 22047 22031 22111 22113
+ 1 22050
= 22051 22115
= 22049 1
* 51 6409
+ 251 22118
+ 14417 20707
= 22120 1
+ 5 22118
+ 17 20707
= 22123 25
spec 56 6409 2553
refl 22122
law 22126
subst 22124 22118 6409 22125 22127
+ 1 20707
= 22120 22129
refl 22119
law 22131
subst 22130 251 5 20721 22132
subst 22121 22122 22036 22128 22133
spec 20728 6409 20734
subst 22117 22119 22036 22134 22135
refl 22048
law 22137
subst 22116 22046 22036 22136 22138
subst 22052 22053 22040 22114 22139
spec 20828 22036 20829
subst 22039 22048 22040 22140 22141
subst 22039 22040 22033 22045 22142
* 13680 8509
* 4921 22025
= 22145 20826
= 22025 1
* 13678 5
* 13680 17
= 22149 1
+ 251 69
+ 14417 462
= 22152 1
+ 5 69
+ 17 462
= 22155 25
refl 22154
law 22157
subst 22156 69 6409 6900 22158
= 22152 21588
refl 22151
law 22161
subst 22160 251 5 20721 22162
subst 22153 22154 22036 22159 22163
= 20808 20811
spec 19538 17 19539
spec 22165 5 22166
subst 22150 22151 22036 22164 22167
= 22025 1438
refl 8509
law 22170
subst 22169 183 13678 13710 22171
subst 22147 22148 22036 22168 22172
refl 22144
law 22174
subst 22146 8509 22036 22173 22175
* 1 22025
= 22026 22177
subst 22178 412 13680 20312 22029
subst 22035 22144 22037 22176 22179
subst 22035 22037 22033 22143 22180
subst 22034 22024 22033 22181 22029
+ 5 6383
* 13678 22183
+ 17 2096
* 13680 22185
= 22186 1
+ 6409 6399
+ 22183 22188
+ 2101 21658
+ 22185 22190
= 22191 1
+ 6383 22188
+ 5 22193
+ 2096 22190
+ 17 22195
= 22196 25
= 22195 1
+ 6409 22057
+ 2096 21658
+ 2101 22200
= 22201 21278
refl 22199
law 22203
subst 22202 22057 22031 22061 22204
+ 2096 21278
+ 2101 21246
= 22206 22207
+ 901 8
+ 901 1
+ 5 22210
= 22209 22211
all 22212
spec 34 6383 2553
spec 22213 6409 22214
spec 22208 6399 22215
subst 22198 22199 22032 22205 22216
refl 22194
law 22218
subst 22197 22193 22032 22217 22219
+ 22185 1
+ 17 21246
= 22221 22222
spec 19285 6383 19286
spec 22223 22188 22224
subst 22192 22194 22033 22220 22225
* 51 22183
* 17 22183
+ 22227 22228
* 51 22185
* 127 22185
+ 22230 22231
= 22232 1
+ 22183 22228
+ 22185 22231
= 22235 22221
= 22231 1
+ 69 21694
* 127 2096
+ 462 22239
= 22240 1
+ 6409 21694
+ 2101 22239
= 22243 21278
= 22239 1
* 6409 127
spec 9425 127 9426
* 462 142
= 22248 6445
refl 21704
law 22250
subst 22249 69 6409 6900 22251
= 1 22248
spec 9435 127 9436
subst 22253 21704 21694 22254 22251
subst 22245 21704 22246 22252 22255
subst 22245 22246 6399 22247 22256
refl 22242
law 22258
subst 22244 21694 6399 22257 22259
+ 1 22239
= 22240 22261
refl 22238
law 22263
subst 22262 69 6409 6900 22264
subst 22241 22242 22188 22260 22265
* 127 25
+ 462 370
= 22267 22268
spec 20164 5 20165
spec 22269 6383 22270
subst 22237 22238 22188 22266 22271
refl 22234
law 22273
subst 22236 22228 22188 22272 22274
+ 1 22231
= 22232 22276
= 22230 1
+ 251 21368
* 51 2096
+ 14417 22280
= 22281 1
+ 5 21368
+ 17 22280
= 22284 25
spec 56 6383 2553
refl 22283
law 22287
subst 22285 21368 6383 22286 22288
+ 1 22280
= 22281 22290
refl 22279
law 22292
subst 22291 251 5 20721 22293
subst 22282 22283 22183 22289 22294
spec 20728 6383 20734
subst 22278 22279 22183 22295 22296
refl 22229
law 22298
subst 22277 22227 22183 22297 22299
subst 22233 22234 22189 22275 22300
spec 22165 22183 22166
subst 22187 22229 22189 22301 22302
subst 22187 22189 22033 22226 22303
* 13678 8524
* 13680 21872
= 22306 20808
= 21872 1
* 13680 5
* 4921 17
= 22310 1
+ 251 163
+ 14417 161
= 22313 1
+ 5 163
+ 17 161
= 22316 25
refl 22315
law 22318
subst 22317 163 6383 12858 22319
+ 1 161
= 22313 22321
refl 22312
law 22323
subst 22322 251 5 20721 22324
subst 22314 22315 22183 22320 22325
spec 20828 5 20829
subst 22311 22312 22183 22326 22327
= 21872 1438
refl 8524
law 22330
subst 22329 412 13680 20312 22331
subst 22308 22309 22183 22328 22332
refl 22305
law 22334
subst 22307 8524 22183 22333 22335
* 1 21872
= 22021 22337
refl 22015
law 22339
subst 22338 183 13678 13710 22340
subst 22023 22305 22184 22336 22341
subst 22023 22184 22033 22304 22342
subst 22023 22033 22024 22182 22343
subst 22023 22024 16124 22030 22344
subst 22022 22015 16124 22345 22340
* 17647 1
= 22347 21898
= 1 22018
= 22018 1
* 621 412
* 22351 16124
* 628 322
* 22353 17647
* 1 17647
= 22354 22355
spec 9303 412 9304
refl 22352
law 22358
subst 22356 22351 16124 22357 22359
= 1 22354
* 22353 1
* 628 675
= 22362 22363
spec 9330 412 9331
spec 22364 16124 22365
subst 22361 22352 22016 22366 22359
subst 22350 22352 21839 22360 22367
refl 22016
law 22369
subst 22349 22016 21839 22368 22370
refl 21840
law 22372
subst 22348 21839 22016 22371 22373
subst 22020 16124 22015 22346 22374
* 21872 1
* 16679 22376
* 22021 2245
= 22377 22378
* 16725 59
* 672 2619
= 22380 22381
all 22382
* 14331 59
* 967 70
= 22384 22385
all 22386
all 22387
spec 468 183 2553
spec 22388 621 22389
spec 22383 8524 22390
spec 22379 21881 22391
subst 22014 22017 21840 22375 22392
refl 21902
law 22394
subst 22013 21902 21840 22393 22395
refl 21896
law 22397
subst 22012 21840 21902 22396 22398
subst 21901 21904 21887 22010 22399
+ 21893 1
= 21894 22401
refl 21892
law 22403
subst 22402 21838 21841 2553 22404
subst 21895 21896 21887 22400 22405
+ 21874 1
* 17648 22407
+ 21893 21988
= 22408 22409
* 21862 8
+ 21863 21994
= 22411 22412
all 22413
spec 74 16125 2553
spec 22414 21882 22415
spec 22410 1 22416
subst 21890 21892 21887 22406 22417
mp 21888 21889 22418
intro 22419
mp 21880 21884 22420
intro 22421
mp 21871 2553 22422
intro 22423
gen 22424
mp 21844 21860 22425
intro 22426
dne 22427
mp 21837 2553 22428
intro 22429
gen 22430
mp 21762 21828 22431
intro 22432
dne 22433
mp 21759 2553 22434
intro 22435
gen 22436
mp 348 2553 22437
intro 22438
dne 22439
intro 22440
intro 22441
intro 22442
intro 22443
gen 22444
gen 22445
gen 22446
gen 22447
mp 510 21749 22448
intro 22449
* 1973 69
= 22451 1
* 127 83
* 127 69
* 142 22454
= 22455 1
* 127 6411
* 161 163
= 1 22458
spec 12864 70 12865
refl 464
law 22461
subst 22459 464 22457 22460 22462
= 22455 1006
= 22454 1
* 17 163
= 1 22466
= 22466 1
= 22466 70
refl 6411
law 22470
subst 22469 70 1438 7019 22471
subst 22468 21692 21560 21713 22472
subst 22467 6411 21560 22473 22471
* 17 64
= 22062 1
= 22071 59
refl 2342
law 22478
subst 22477 69 6409 6900 22479
* 1438 5
spec 7393 5 7394
* 70 5
= 22079 1438
refl 22483
law 22485
subst 22484 70 1438 7019 22486
= 1 22079
spec 6429 5 7405
subst 22488 22483 22475 22489 22486
subst 22476 22483 22481 22487 22490
subst 22476 22481 2342 22482 22491
subst 22476 2342 21560 22480 22492
= 22454 370
refl 83
law 22495
subst 22494 59 64 6422 22496
subst 22465 22475 21560 22493 22497
subst 22465 21560 6411 22474 22498
refl 22453
law 22500
subst 22464 83 6411 22499 22501
subst 22456 22457 464 22463 22502
spec 20644 59 20645
subst 22452 22453 464 22503 22504
gen 22505
gen 22506
gen 22507
gen 22508
mp 469 22450 22509
intro 22510
* 17 21212
s 22512
= 8512 22513
imp 22514 89
all 22515
imp 22516 89
s 59
* 6 22518
= 22519 455
spec 22515 22518 2553
s 64
* 208 22522
* 1 1
* 1 22524
s 22525
= 22523 22526
* 6 5
s 22528
* 16359 22529
= 22530 1
+ 22524 22525
+ 22524 22532
+ 22524 22533
+ 1 22534
+ 1 22535
+ 1 22536
+ 51 22537
+ 51 22538
* 208 208
* 208 22540
s 22541
* 6 6
* 6 22543
s 22544
= 1 22545
= 22545 1
+ 22538 51
+ 453 454
+ 453 22549
+ 453 22550
+ 5 22551
+ 5 22552
+ 5 22553
+ 51 22554
+ 22555 51
= 22556 1
+ 22537 51
+ 51 22558
+ 22554 51
+ 51 22560
= 22561 328
= 22560 1
+ 51 22536
+ 1 22564
spec 20764 22536 20766
+ 22536 51
+ 1 22567
+ 22553 51
+ 5 22569
= 22570 8
= 22569 1
+ 51 22535
+ 1 22573
spec 20764 22535 20766
+ 22535 51
+ 1 22576
+ 22552 51
+ 5 22578
= 22579 8
= 22578 1
+ 51 22534
+ 1 22582
spec 20764 22534 20766
+ 22534 51
+ 1 22585
+ 22551 51
+ 5 22587
= 22588 8
= 22587 1
+ 51 22533
+ 22524 22591
+ 453 328
+ 453 1
+ 51 22594
= 22593 22595
+ 21212 8
+ 21212 1
+ 5 22598
= 22597 22599
all 22600
spec 34 22524 2553
spec 22601 51 22602
spec 22596 22533 22603
+ 22533 51
+ 22524 22605
+ 22550 51
+ 453 22607
= 22608 22594
= 22607 1
+ 51 22532
+ 22524 22611
spec 22596 22532 22603
+ 22532 51
+ 22524 22614
+ 22549 51
+ 453 22616
= 22617 22594
= 22616 1
+ 51 22525
+ 22524 22620
spec 22596 22525 22603
+ 22525 51
+ 22524 22623
+ 454 51
+ 453 22625
= 22626 22594
+ 454 1
+ 1 454
= 22628 22629
spec 15 22525 2553
spec 22630 51 22631
refl 22624
law 22633
subst 22627 22623 22620 22632 22634
+ 22549 1
+ 453 22628
= 22636 22637
+ 21212 5
+ 22639 1
= 22640 22597
all 22641
spec 23 22524 2553
spec 22642 22525 22643
spec 22638 51 22644
subst 22619 22624 22621 22635 22645
subst 22619 22621 22611 22622 22646
refl 22615
law 22648
subst 22618 22614 22611 22647 22649
+ 22550 1
+ 453 22636
= 22651 22652
spec 22642 22532 22643
spec 22653 51 22654
subst 22610 22615 22612 22650 22655
subst 22610 22612 22591 22613 22656
refl 22606
law 22658
subst 22609 22605 22591 22657 22659
+ 22551 1
+ 453 22651
= 22661 22662
spec 22642 22533 22643
spec 22663 51 22664
subst 22590 22606 22592 22660 22665
subst 22590 22592 22582 22604 22666
refl 22586
law 22668
subst 22589 22585 22582 22667 22669
+ 22552 1
+ 5 22661
= 22671 22672
spec 22 22534 19327
spec 22673 51 22674
subst 22581 22586 22583 22670 22675
subst 22581 22583 22573 22584 22676
refl 22577
law 22678
subst 22580 22576 22573 22677 22679
+ 22553 1
+ 5 22671
= 22681 22682
spec 22 22535 19327
spec 22683 51 22684
subst 22572 22577 22574 22680 22685
subst 22572 22574 22564 22575 22686
refl 22568
law 22688
subst 22571 22567 22564 22687 22689
+ 22554 1
+ 5 22681
= 22691 22692
spec 22 22536 19327
spec 22693 51 22694
subst 22563 22568 22565 22690 22695
subst 22563 22565 22538 22566 22696
refl 22559
law 22698
subst 22562 22558 22538 22697 22699
+ 22555 1
+ 51 22691
= 22701 22702
spec 21261 22537 21262
spec 22703 51 22704
subst 22557 22559 22539 22700 22705
s 22538
= 1 22556
+ 22538 0
s 22709
+ 22555 0
s 22711
= 22712 208
add0 22538
law 22714
refl 22710
law 22716
subst 22713 22709 22538 22715 22717
addS 22538 0
law 22719
subst 22557 22710 22707 22718 22720
refl 22548
law 22722
subst 22708 22548 22707 22721 22723
= 22545 208
= 22544 1
+ 1 22524
+ 1 22727
+ 51 22728
* 328 22729
+ 5 453
+ 5 22731
+ 51 22732
* 19534 22733
= 22734 1
+ 1 22533
+ 22729 22736
+ 5 22550
+ 22733 22738
= 22739 1
+ 22728 22736
+ 51 22741
+ 22732 22738
+ 51 22743
= 22744 328
= 22743 1
+ 22727 22736
+ 1 22747
+ 22731 22738
+ 5 22749
= 22750 8
= 22749 1
+ 22524 22736
+ 1 22753
+ 453 22738
+ 5 22755
= 22756 8
+ 453 8
+ 5 22594
= 22758 22759
spec 22601 1 22602
spec 22760 22533 22761
refl 22754
law 22763
subst 22757 22753 22535 22762 22764
+ 22731 1
= 22766 22759
spec 22 22524 19327
spec 22767 22736 22768
subst 22752 22754 22536 22765 22769
refl 22748
law 22771
subst 22751 22747 22536 22770 22772
+ 22732 1
+ 5 22766
= 22774 22775
spec 22 22727 19327
spec 22776 22736 22777
subst 22746 22748 22537 22773 22778
refl 22742
law 22780
subst 22745 22741 22537 22779 22781
+ 22733 1
+ 51 22774
= 22783 22784
spec 21261 22728 21262
spec 22785 22736 22786
subst 22740 22742 22538 22782 22787
* 51 22729
* 1 22729
+ 22789 22790
* 51 22733
* 5 22733
+ 22792 22793
= 22794 1
+ 22729 22790
+ 22733 22793
= 22797 22783
= 22793 1
* 1 22728
+ 52 22800
* 5 22732
+ 19377 22802
= 22803 1
+ 1 22800
+ 5 22802
= 22806 8
= 22802 1
* 1 22727
+ 22524 22809
* 5 22731
+ 453 22811
= 22812 22594
* 5 8
+ 453 59
= 22814 22815
spec 73 1 19429
spec 22816 22524 22817
refl 22810
law 22819
subst 22813 22809 22532 22818 22820
spec 22816 22727 22817
subst 22808 22810 22533 22821 22822
refl 22805
law 22824
subst 22807 22800 22533 22823 22825
+ 1 22802
= 22803 22827
refl 22801
law 22829
subst 22828 52 1 19437 22830
subst 22804 22805 22736 22826 22831
spec 19444 22728 19445
subst 22799 22801 22736 22832 22833
refl 22796
law 22835
subst 22798 22790 22736 22834 22836
+ 1 22793
= 22794 22838
= 22792 1
* 51 22728
+ 21365 22841
* 51 22732
+ 21365 22843
= 22844 1
+ 51 22841
+ 51 22843
= 22847 328
= 22843 1
* 51 22727
+ 55 22850
* 51 22731
+ 251 22852
= 22853 1
+ 1 22850
+ 5 22852
= 22856 8
= 22852 1
* 51 22524
+ 55 22859
* 51 453
+ 251 22861
= 22862 1
+ 1 22859
+ 5 22861
= 22865 8
spec 56 22524 2553
refl 22864
law 22868
subst 22866 22859 22524 22867 22869
+ 1 22861
= 22862 22871
refl 22860
law 22873
subst 22872 55 1 15186 22874
subst 22863 22864 22727 22870 22875
spec 20732 1 20733
spec 20731 22524 22877
subst 22858 22860 22727 22876 22878
refl 22855
law 22880
subst 22857 22850 22727 22879 22881
+ 1 22852
= 22853 22883
refl 22851
law 22885
subst 22884 55 1 15186 22886
subst 22854 22855 22728 22882 22887
spec 20731 22727 22877
subst 22849 22851 22728 22888 22889
refl 22846
law 22891
subst 22848 22841 22728 22890 22892
+ 1 22843
= 22844 22894
refl 22842
law 22896
subst 22895 21365 51 21380 22897
subst 22845 22846 22729 22893 22898
spec 21387 22728 21388
subst 22840 22842 22729 22899 22900
refl 22791
law 22902
subst 22839 22789 22729 22901 22903
subst 22795 22796 22737 22837 22904
spec 19538 1 19539
spec 19537 22729 22906
subst 22735 22791 22737 22905 22907
subst 22735 22737 22538 22788 22908
* 328 22540
* 19534 22543
= 22911 19535
= 22543 1
* 328 328
* 19534 19534
= 22915 1
+ 328 22727
spec 21260 22727 21815
* 1 328
+ 21385 22919
* 51 19534
* 5 19534
+ 22921 22922
= 22923 1
+ 328 22919
+ 19534 22922
= 22926 21259
= 22922 1
+ 52 22524
+ 19377 453
+ 1 453
= 22930 22931
refl 22929
law 22933
subst 22932 52 1 19437 22934
spec 19444 1 19445
subst 22928 22929 22727 22935 22936
refl 22925
law 22938
subst 22927 22919 22727 22937 22939
+ 1 22922
= 22923 22941
= 22921 1
+ 21365 251
= 22944 1
+ 51 55
+ 51 251
= 22947 328
refl 22946
law 22949
subst 22948 55 1 15186 22950
+ 1 251
= 22944 22952
refl 21386
law 22954
subst 22953 21365 51 21380 22955
subst 22945 22946 328 22951 22956
spec 21387 1 21388
subst 22943 21386 328 22957 22958
refl 22920
law 22960
subst 22942 21385 328 22959 22961
subst 22924 22925 22917 22940 22962
spec 19537 328 22906
subst 22916 22920 22917 22963 22964
subst 22916 22917 22729 22918 22965
* 328 208
* 19534 6
= 22968 19535
refl 22967
law 22970
subst 22969 208 328 15304 22971
* 1 6
= 22543 22973
refl 22540
law 22975
subst 22974 208 328 15304 22976
subst 22913 22967 22914 22972 22977
subst 22913 22914 22729 22966 22978
refl 22910
law 22980
subst 22912 22540 22729 22979 22981
* 1 22543
= 22544 22983
refl 22541
law 22985
subst 22984 208 328 15304 22986
subst 22726 22910 22730 22982 22987
subst 22726 22730 22538 22909 22988
refl 22542
law 22990
subst 22725 22541 22538 22989 22991
subst 22547 22707 22548 22724 22992
subst 22547 22548 22539 22706 22993
subst 22546 22542 22539 22994 22991
+ 51 328
+ 51 22727
* 22996 22997
+ 51 19534
+ 51 22731
* 22999 23000
= 23001 1
+ 1 22736
+ 51 23003
+ 22997 23004
+ 5 22738
+ 51 23006
+ 23000 23007
= 23008 1
+ 22727 23004
+ 51 23010
+ 22731 23007
+ 51 23012
= 23013 328
= 23012 1
+ 22524 23004
+ 1 23016
+ 453 23007
+ 5 23018
= 23019 8
= 23018 1
+ 22524 23003
+ 51 23022
+ 453 23006
+ 51 23024
= 23025 328
= 23024 1
spec 22760 22736 22761
subst 23027 22754 22536 22765 23028
refl 23023
law 23030
subst 23026 23022 22536 23029 23031
spec 22596 23003 22603
subst 23021 23023 22564 23032 23033
refl 23017
law 23035
subst 23020 23016 22564 23034 23036
spec 22767 23004 22768
subst 23015 23017 22565 23037 23038
subst 23015 22565 22538 22566 23039
refl 23011
law 23041
subst 23014 23010 22538 23040 23042
+ 23000 1
+ 51 22766
= 23044 23045
spec 21261 22727 21262
spec 23046 23004 23047
subst 23009 23011 22539 23043 23048
* 51 22997
* 328 22997
+ 23050 23051
* 51 23000
* 19534 23000
+ 23053 23054
= 23055 1
+ 22997 23051
+ 23000 23054
= 23058 23044
= 23054 1
+ 1 22532
+ 22997 23061
+ 5 22549
+ 23000 23063
= 23064 1
+ 22727 23061
+ 51 23066
+ 22731 23063
+ 51 23068
= 23069 328
= 23068 1
+ 22524 23061
+ 1 23072
+ 453 23063
+ 5 23074
= 23075 8
spec 22760 22532 22761
refl 23073
law 23078
subst 23076 23072 22736 23077 23079
spec 22767 23061 22768
subst 23071 23073 23003 23080 23081
refl 23067
law 23083
subst 23070 23066 23003 23082 23084
spec 23046 23061 23047
subst 23065 23067 23004 23085 23086
* 1 22997
+ 23050 23088
* 5 23000
+ 23053 23090
= 23091 1
+ 22997 23088
+ 23000 23090
= 23094 23044
= 23090 1
+ 52 22809
+ 19377 22811
= 23098 1
+ 1 22809
+ 5 22811
= 23101 8
refl 23100
law 23103
subst 23102 22809 22532 22818 23104
+ 1 22811
= 23098 23106
refl 23097
law 23108
subst 23107 52 1 19437 23109
subst 23099 23100 23061 23105 23110
spec 19444 22727 19445
subst 23096 23097 23061 23111 23112
refl 23093
law 23114
subst 23095 23088 23061 23113 23115
+ 1 23090
= 23091 23117
= 23053 1
+ 21365 22850
+ 21365 22852
= 23121 1
+ 51 22850
+ 51 22852
= 23124 328
refl 23123
law 23126
subst 23125 22850 22727 22879 23127
= 23121 22883
refl 23120
law 23130
subst 23129 21365 51 21380 23131
subst 23122 23123 22997 23128 23132
spec 21387 22727 21388
subst 23119 23120 22997 23133 23134
refl 23089
law 23136
subst 23118 23050 22997 23135 23137
subst 23092 23093 23062 23116 23138
spec 19537 22997 22906
subst 23060 23089 23062 23139 23140
subst 23060 23062 23004 23087 23141
refl 23057
law 23143
subst 23059 23051 23004 23142 23144
+ 1 23054
= 23055 23146
refl 23052
law 23148
subst 23147 23050 22997 23135 23149
subst 23056 23057 23005 23145 23150
* 22999 1
+ 55 19535
= 23152 23153
spec 19538 328 19539
spec 23154 22997 23155
subst 23002 23052 23005 23151 23156
subst 23002 23005 22539 23049 23157
* 208 1
s 23159
* 22996 23160
* 22999 22529
= 23162 23152
= 22529 1
+ 22727 51
+ 22731 51
= 23166 1
+ 51 22524
+ 1 23168
spec 20764 22524 20766
+ 22524 51
+ 1 23171
+ 453 51
+ 5 23173
= 23174 8
= 22594 22931
spec 15 22524 2553
spec 23176 51 23177
refl 23172
law 23179
subst 23175 23171 23168 23178 23180
spec 22767 51 22768
subst 23167 23172 23169 23181 23182
subst 23167 23169 22997 23170 23183
s 22727
= 1 23166
+ 22727 0
s 23187
+ 22731 0
s 23189
= 23190 208
add0 22727
law 23192
refl 23188
law 23194
subst 23191 23187 22727 23193 23195
addS 22727 0
law 23197
subst 23167 23188 23185 23196 23198
refl 23165
law 23200
subst 23186 23165 23185 23199 23201
= 22529 208
= 22528 1
* 328 1
* 19534 5
= 23206 1
+ 55 22524
+ 251 453
= 23209 22931
refl 23208
law 23211
subst 23210 55 1 15186 23212
spec 19537 1 22906
subst 23207 23208 22727 23213 23214
= 22528 64
refl 23159
law 23217
subst 23216 208 328 15304 23218
subst 23204 23205 22727 23215 23219
refl 23160
law 23221
subst 23203 23159 22727 23220 23222
subst 23164 23185 23165 23202 23223
subst 23164 23165 22997 23184 23224
refl 23161
law 23226
subst 23163 23160 22997 23225 23227
* 1 22529
= 22530 23229
s 208
= 16359 1
+ 328 51
+ 19534 51
= 23234 1
+ 51 3585
+ 51 15279
= 23237 328
refl 23236
law 23239
subst 23238 3585 328 15278 23240
spec 21260 51 21815
subst 23235 23236 22996 23241 23242
s 328
= 1 23234
+ 328 0
s 23246
+ 19534 0
s 23248
= 23249 208
add0 328
law 23251
refl 23247
law 23253
subst 23250 23246 328 23252 23254
addS 328 0
law 23256
subst 23235 23247 23244 23255 23257
refl 23233
law 23259
subst 23245 23233 23244 23258 23260
= 16359 208
refl 23231
law 23263
subst 23262 208 328 15304 23264
subst 23232 23244 23233 23261 23265
subst 23232 23233 22996 23243 23266
* 23231 23160
refl 23268
law 23269
subst 23230 23231 22996 23267 23270
subst 22531 23161 22998 23228 23271
subst 22531 22998 22539 23158 23272
subst 22531 22539 22542 22995 23273
subst 22527 208 5 10650 23274
mp 22520 22521 23275
intro 23276
mp 22517 2553 23277
intro 23278
gen 23279
mp 211 10643 23280
intro 23281
dne 23282
intro 23283
gen 23284
mp 461 22511 23285
intro 23286
spec 213 1 2553
mp 207 23288 8781
intro 23289
gen 23290
mp 452 23287 23291
intro 23292
imp 439 89
all 23294
= 18036 17
imp 23296 89
all 23297
imp 23298 89
imp 23299 89
imp 720 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
* 208 5
spec 429 23306 2553
spec 23305 17 23307
imp 728 89
all 23309
imp 23310 89
spec 23309 1 2553
imp 18043 728
* 490 1
+ 23314 5
= 23315 621
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
imp 15854 23320
imp 23321 89
imp 23322 15863
all 23323
= 432 628
imp 23325 89
all 23326
imp 23327 89
imp 23328 89
imp 275 23329
imp 23330 89
= 628 277
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
imp 275 23336
imp 23337 89
imp 23331 23338
all 23339
all 23340
spec 443 127 2553
spec 23341 17 23342
spec 23324 5 23343
spec 23313 1 23344
mp 439 23345 2553
mp 284 23312 23346
intro 23347
mp 23311 2553 23348
intro 23349
gen 23350
mp 23295 23308 23351
intro 23352
dne 23353
gen 23354
gen 23355
gen 23356
mp 450 23293 23357
intro 23358
mp 438 2553 18182
intro 23360
dne 23361
mp 275 2553 23362
mp 436 2553 2553
intro 23364
intro 23365
mp 438 2553 23366
intro 23367
dne 23368
spec 573 1 2553
= 1 18195
subst 23371 432 142 2553 18203
subst 4797 432 277 18204 23372
mp 278 23370 23373
intro 23374
mp 575 2553 23375
intro 23376
gen 23377
mp 435 23369 23378
intro 23379
dne 23380
mp 281 23363 23381
intro 23382
intro 23383
gen 23384
gen 23385
gen 23386
gen 23387
mp 444 23359 23388
intro 23389
= 418 183
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
imp 416 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 428 23400
all 23401
= 10655 0
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
imp 10654 23407
imp 23408 89
imp 23409 89
all 23410
imp 23411 89
ind 428
+ 58 0
= 23414 0
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
imp 356 23419
imp 23420 89
spec 23410 0 2553
mp 356 2553 21764
* 208 0
+ 23424 0
= 23425 0
spec 23416 0 2553
* 6 0
+ 23428 0
= 23429 1
mul0 208
law 23431
add0 23424
law 23433
subst 23430 23424 0 23432 23434
mp 23426 23427 23435
intro 23436
mp 23418 23423 23437
intro 23438
mp 23421 23422 23439
intro 23440
mp 23412 23413 23441
+ 675 5
= 23443 412
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
imp 7567 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
mp 422 2553 2553
intro 23454
intro 23455
mp 424 2553 23456
intro 23457
dne 23458
+ 18234 5
= 23460 322
imp 23461 89
all 23462
imp 23463 89
imp 23464 89
imp 10681 23465
imp 23466 89
imp 23467 89
all 23468
imp 23469 89
= 6 412
imp 23471 89
= 16068 322
imp 23473 89
all 23474
imp 23475 89
+ 675 183
= 23477 412
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
imp 23476 23482
imp 23483 89
spec 23468 6 2553
imp 21794 89
= 16073 5
imp 23487 89
all 23488
imp 23489 89
imp 23486 23490
imp 7583 23491
spec 225 6 2553
spec 23492 412 23493
mp 17390 23494 2553
mp 23472 23495 2553
mp 23476 2553 23496
+ 417 6
= 23498 183
spec 23479 1 2553
+ 672 183
= 23501 1
s 418
s 18225
= 23504 208
refl 23503
law 23506
subst 23505 418 17 2553 23507
addS 417 5
law 23509
subst 23502 23503 183 23508 23510
mp 23499 23500 23511
intro 23512
mp 23481 23497 23513
intro 23514
mp 23484 23485 23515
intro 23516
mp 23470 2553 23517
intro 23518
+ 675 0
= 23520 412
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
imp 8444 23525
imp 23526 89
spec 23468 0 2553
spec 356 127 2553
mp 8444 2553 23529
* 412 208
+ 23531 0
= 23532 183
spec 23522 208 2553
+ 18644 0
= 23535 1
+ 417 412
= 18489 1
+ 64 1
+ 64 183
= 23539 23540
= 1 322
= 1 183
refl 6
law 23544
subst 23543 6 412 2553 23545
refl 412
law 23547
subst 23542 412 6 23546 23548
+ 58 6
refl 23550
law 23551
subst 23541 6 412 23549 23552
subst 23538 23498 183 23511 23553
mulS 412 1
law 23555
add0 23531
law 23557
subst 23536 23531 23537 23556 23558
subst 23536 23537 183 23554 23559
mp 23533 23534 23560
intro 23561
mp 23524 23530 23562
intro 23563
mp 23527 23528 23564
intro 23565
mp 23470 2553 23566
intro 23567
mp 23472 23519 23568
intro 23569
dne 23570
mp 23470 2553 23571
intro 23572
gen 23573
mp 421 23459 23574
intro 23575
dne 23576
intro 23577
mp 424 2553 18380
intro 23579
dne 23580
mp 416 23578 23581
mp 23453 2553 23582
intro 23583
gen 23584
mp 427 2553 23585
intro 23586
dne 23587
intro 23588
gen 23589
mp 23402 23442 23590
gen 23591
mp 430 23390 23592
intro 23593
= 8 412
imp 23595 89
all 23596
imp 23597 89
imp 23598 397
imp 361 23599
all 23600
imp 23601 401
imp 23602 89
imp 23603 89
imp 361 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 409 23609
all 23610
imp 1735 397
imp 361 23612
all 23613
imp 23614 215
imp 23615 89
imp 23616 89
imp 361 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
ind 409
= 59 183
imp 23624 89
all 23625
imp 23626 89
imp 1735 23627
imp 361 23628
all 23629
imp 117 89
imp 23630 23631
imp 23632 89
imp 23633 89
imp 356 23634
imp 23635 89
spec 23620 208 2553
= 328 0
imp 23638 89
all 23639
imp 23640 89
spec 196 0 2553
spec 8449 1 8450
spec 8448 0 23643
mp 361 23644 2553
mp 1735 23645 2553
mp 23641 23642 23646
intro 23647
dne 23648
intro 23649
intro 23650
gen 23651
mp 23630 2553 23652
mp 117 23653 18018
intro 23654
mp 23633 23423 23655
intro 23656
mp 23636 23637 23657
intro 23658
mp 23622 23623 23659
= 8 322
imp 23661 89
all 23662
imp 23663 89
imp 23664 397
imp 361 23665
all 23666
imp 739 89
imp 23667 23668
imp 23669 89
imp 23670 89
imp 361 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
* 5 183
= 328 23677
imp 23678 89
all 23679
imp 23680 89
* 17 412
= 59 23682
imp 23683 89
all 23684
imp 23685 89
imp 23598 23686
imp 361 23687
all 23688
= 128 23677
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
imp 23689 23694
imp 23695 89
imp 23696 89
imp 23681 23697
imp 23698 89
spec 23674 22973 2553
spec 368 1 2553
spec 367 6 23701
mp 361 23702 2553
spec 356 5 2553
mp 8801 23703 23704
mp 23681 2553 23705
imp 23543 89
spec 6917 183 6919
imp 477 525
imp 361 23709
spec 23710 1 2553
mp 361 23711 2553
spec 246 17 7568
spec 224 183 21093
mp 23598 23714 2553
mp 23707 23715 2553
mp 416 23713 23716
mp 393 23712 23717
mp 397 23708 23718
mp 23686 2553 23719
intro 23720
= 64 23677
spec 23684 5 2553
= 1438 23682
subst 7529 1 183 2553 8778
* 1 412
= 417 23726
spec 66 183 2553
spec 23727 5 23728
subst 23724 183 1 23725 23729
mp 23722 23723 23730
intro 23731
mp 23686 2553 23732
intro 23733
mp 23707 23721 23734
intro 23735
dne 23736
intro 23737
intro 23738
gen 23739
mp 23689 2553 23740
= 8 23677
imp 23742 89
all 23743
imp 23744 89
spec 17188 1 17189
spec 18864 22973 23746
mp 136 23747 2553
spec 388 1 2553
spec 387 6 23749
mp 8801 23750 23704
mp 23745 23748 23751
mp 23693 23741 23752
intro 23753
mp 23696 23706 23754
intro 23755
mp 23699 23700 23756
intro 23757
intro 23758
mp 136 2553 2553
intro 23760
intro 23761
mp 402 2553 23762
intro 23763
dne 23764
mp 136 23759 23765
intro 23766
mp 400 2553 2553
intro 23768
intro 23769
mp 402 2553 23770
intro 23771
dne 23772
mp 400 23767 23773
intro 23774
mp 403 2553 2553
intro 23776
intro 23777
mp 405 2553 23778
intro 23779
dne 23780
mp 403 23775 23781
intro 23782
mp 405 2553 17356
intro 23784
dne 23785
mp 361 23783 23786
intro 23787
mp 406 23788 2553
mp 23676 2553 23789
intro 23790
gen 23791
mp 408 2553 23792
intro 23793
dne 23794
intro 23795
gen 23796
mp 23611 23660 23797
gen 23798
mp 411 23594 23799
intro 23800
+ 6932 1
= 23802 69
imp 23803 89
all 23804
imp 23805 89
= 25 6932
imp 23807 89
all 23808
imp 23809 89
= 128 20152
imp 23811 89
all 23812
imp 23813 89
+ 20152 1
= 23815 5
imp 23816 89
all 23817
imp 23818 89
imp 23819 136
imp 23814 23820
spec 18865 19377 18866
spec 23821 59 23822
= 5 19377
imp 1988 136
spec 125 5 2553
spec 23825 19377 23826
= 1 6932
refl 19377
law 23829
subst 23828 19377 5 13415 23830
mp 23824 23827 23831
mp 23810 23823 23832
= 23815 163
imp 23834 89
all 23835
imp 23836 89
imp 361 23837
imp 7451 23838
= 162 1879
imp 23840 89
all 23841
imp 23842 89
imp 123 23843
imp 18909 23844
all 23845
= 8033 163
imp 23847 89
all 23848
imp 23849 89
imp 123 23850
imp 8484 23851
all 23852
all 23853
spec 172 5 2553
spec 23854 5 23855
spec 23846 51 23856
spec 23839 1 23857
mp 7447 23858 7473
mp 361 23859 2553
mp 23806 23833 23860
intro 23861
gen 23862
gen 23863
mp 389 23801 23864
intro 23865
= 1006 462
imp 23867 89
all 23868
imp 23869 89
* 127 64
= 23871 69
spec 23868 64 2553
* 142 6409
= 23874 1
* 370 5
* 1879 17
= 23877 1438
refl 23876
law 23879
subst 23878 370 17 2553 23880
= 1 23877
spec 6469 5 6475
subst 23882 23876 23871 23883 23880
subst 23875 23876 69 23881 23884
mp 23872 23873 23885
intro 23886
mp 23870 2553 23887
intro 23888
gen 23889
mp 373 2553 23890
intro 23891
dne 23892
intro 23893
gen 23894
gen 23895
gen 23896
mp 382 23866 23897
intro 23898
+ 21365 1
= 23900 69
imp 23901 89
all 23902
imp 23903 89
= 328 21365
imp 23905 89
all 23906
imp 23907 89
= 23900 5
imp 23909 89
all 23910
imp 23911 89
imp 23912 361
imp 23908 23913
spec 8449 21365 8450
spec 23914 59 23915
= 51 21365
= 51 1
imp 23918 361
spec 125 51 2553
spec 23919 21365 23920
= 1 21365
refl 21365
law 23923
subst 23922 21365 51 21380 23924
mp 23917 23921 23925
mp 23908 23916 23926
= 23900 163
imp 23928 89
all 23929
imp 23930 89
imp 361 23931
imp 602 23932
= 18920 1879
imp 23934 89
all 23935
imp 23936 89
imp 123 23937
imp 473 23938
all 23939
spec 18935 5 18936
spec 23940 51 23941
spec 23933 1 23942
mp 332 23943 2553
mp 361 23944 2553
mp 23904 23927 23945
intro 23946
intro 23947
gen 23948
gen 23949
mp 369 23899 23950
intro 23951
gen 8807
mp 357 23952 23953
intro 23954
imp 7529 89
spec 224 5 21093
mp 219 23957 10406
spec 23825 1 23826
subst 7529 1 5 2553 8778
mp 119 23959 23960
mp 123 2553 23961
intro 23962
mp 23956 23958 23963
intro 23964
gen 23965
gen 23966
mp 352 23955 23967
intro 23968
+ 21872 1
= 23970 163
imp 23971 89
all 23972
imp 23973 89
= 334 21872
imp 23975 89
all 23976
imp 23977 89
= 1216 17043
imp 23979 89
all 23980
imp 23981 89
+ 17043 1
= 23983 5
imp 23984 89
all 23985
imp 23986 89
= 1216 5
imp 23988 89
all 23989
imp 23990 89
imp 23987 23991
imp 23982 23992
= 13545 17
imp 23994 89
all 23995
imp 23996 89
= 13545 5
imp 23998 89
all 23999
imp 24000 89
imp 123 24001
imp 23997 24002
all 24003
spec 140 21206 2553
spec 24004 8524 24005
spec 23993 70 24006
+ 161 51
+ 24008 1
= 24009 21872
imp 24010 89
all 24011
imp 24012 89
= 334 24008
imp 24014 89
all 24015
imp 24016 89
+ 1214 51
= 1216 24018
imp 24019 89
all 24020
imp 24021 89
+ 24018 1
= 24023 5
imp 24024 89
all 24025
imp 24026 89
imp 24027 23991
imp 24022 24028
+ 163 51
spec 24004 24030 24005
spec 24029 8524 24031
= 21206 24030
= 333 1
imp 24034 23991
spec 125 21206 2553
spec 24035 24030 24036
= 1 24008
= 24008 1
spec 22059 51 22060
= 24008 3585
refl 24030
law 24042
subst 24041 163 6383 12858 24043
subst 24039 21412 21226 24040 24044
subst 24038 24030 21226 24045 24043
s 6383
+ 2096 51
= 1 24048
= 24048 1
+ 2096 0
s 24051
= 24052 208
add0 6383
law 24054
refl 21418
law 24056
subst 24053 21417 6383 24055 24057
addS 6383 0
law 24059
subst 24050 21418 24047 24058 24060
refl 21412
law 24062
subst 24049 21412 24047 24061 24063
= 333 208
refl 21206
law 24066
subst 24065 163 6383 12858 24067
subst 24034 24047 21412 24064 24068
subst 24034 21412 21226 24040 24069
subst 24034 21226 24030 24046 24070
mp 24033 24037 24071
mp 24017 24032 24072
+ 161 17
+ 24074 1
= 24075 21872
imp 24076 89
all 24077
imp 24078 89
= 24009 24074
imp 24080 89
all 24081
imp 24082 89
+ 1214 127
= 24023 24084
imp 24085 89
all 24086
imp 24087 89
+ 24084 1
= 24089 5
imp 24090 89
all 24091
imp 24092 89
imp 24093 24027
imp 24088 24094
+ 13543 51
+ 24096 1
= 24097 17
imp 24098 89
all 24099
imp 24100 89
= 24097 5
imp 24102 89
all 24103
imp 24104 89
imp 123 24105
imp 24101 24106
all 24107
+ 163 5
spec 140 24030 2553
spec 24108 24109 24110
spec 24095 8524 24111
= 162 161
imp 24113 89
all 24114
imp 24115 89
+ 1214 1
= 24117 1214
imp 24118 89
all 24119
imp 24120 89
+ 1214 5
= 24023 24122
imp 24123 89
all 24124
imp 24125 89
imp 361 24126
imp 24121 24127
+ 13543 1
= 24129 13543
imp 24130 89
all 24131
imp 24132 89
+ 13543 17
+ 24134 1
+ 13543 5
= 24135 24136
imp 24137 89
all 24138
imp 24139 89
imp 123 24140
imp 24133 24141
all 24142
* 628 285
+ 24144 1
= 24145 127
imp 24146 89
all 24147
imp 24148 89
+ 24144 17
+ 24150 1
= 24151 150
imp 24152 89
all 24153
imp 24154 89
imp 123 24155
imp 24149 24156
all 24157
all 24158
spec 159 163 2553
spec 24159 163 24160
spec 24143 51 24161
spec 24128 5 24162
spec 107 163 2553
mp 24116 24163 24164
mp 332 24165 2553
mp 24083 24112 24166
= 24109 8524
= 24074 1
imp 24169 24093
spec 125 24109 2553
spec 24170 8524 24171
= 1 21872
subst 24173 8524 22183 22333 22331
+ 6383 5
spec 22059 5 22060
= 24074 42
refl 24109
law 24178
subst 24177 163 6383 12858 24179
subst 24169 24175 22183 24176 24180
subst 24169 22183 8524 24174 24181
mp 24168 24172 24182
mp 24079 24167 24183
mp 24013 24073 24184
mp 23978 24007 24185
= 8519 142
imp 24187 89
all 24188
imp 24189 89
= 23983 1879
imp 24191 89
all 24192
imp 24193 89
imp 136 24194
imp 24190 24195
= 4582 285
imp 24197 89
all 24198
imp 24199 89
= 18599 1847
imp 24201 89
all 24202
imp 24203 89
imp 123 24204
imp 24200 24205
all 24206
= 18671 163
imp 24208 89
all 24209
imp 24210 89
imp 123 24211
imp 12458 24212
all 24213
all 24214
spec 172 412 2553
spec 24215 17 24216
spec 24207 5 24217
spec 24196 1 24218
mp 327 24219 2553
mp 123 24220 2553
mp 23974 24186 24221
intro 24222
intro 24223
intro 24224
gen 24225
gen 24226
gen 24227
gen 24228
mp 345 23969 24229
intro 24230
= 51 258
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
imp 256 24236
imp 24237 89
= 51 277
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
imp 275 24243
imp 24244 89
s 6453
+ 24246 1
= 24247 291
imp 24248 89
all 24249
imp 24250 89
+ 296 6453
= 51 24252
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
imp 24251 24257
imp 24258 89
imp 24245 24259
imp 269 24260
all 24261
all 24262
imp 24238 89
imp 24263 24264
imp 24265 89
imp 24266 89
imp 24238 24267
imp 24268 89
imp 24269 89
all 24270
imp 24271 89
spec 318 51 2553
s 21365
= 250 24274
imp 24275 89
all 24276
imp 24277 89
* 1 24274
+ 24279 51
= 51 24280
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
imp 24278 24285
imp 24286 89
* 183 51
s 24288
= 7 24289
imp 24290 89
all 24291
imp 24292 89
* 1 24289
+ 24294 5
= 51 24295
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 24293 24300
imp 24301 89
+ 24047 1
* 289 51
s 24304
= 24303 24305
imp 24306 89
all 24307
imp 24308 89
* 1 24305
+ 24310 6383
= 51 24311
imp 24312 89
all 24313
imp 24314 89
imp 24315 89
imp 24309 24316
imp 24317 89
imp 24302 24318
imp 269 24319
all 24320
all 24321
imp 24287 89
imp 24322 24323
imp 24324 89
imp 24325 89
imp 24287 24326
imp 24327 89
spec 24270 51 2553
+ 249 0
= 24330 24274
spec 24276 0 2553
= 24330 1
+ 51 51
= 1 24274
= 24274 1
= 1 24334
= 24334 1
+ 51 0
s 24339
= 24340 208
add0 51
law 24342
refl 24340
law 24344
subst 24341 24339 51 24343 24345
addS 51 0
law 24347
subst 24338 24340 249 24346 24348
refl 24334
law 24350
subst 24337 24334 249 24349 24351
= 24274 208
refl 24274
law 24354
subst 24353 21365 51 21380 24355
subst 24336 249 24334 24352 24356
subst 24335 24274 24334 24357 24355
+ 24334 0
add0 24334
law 24360
= 24330 15282
refl 24330
law 24363
subst 24362 249 24334 24352 24364
subst 24333 24359 24334 24361 24365
subst 24333 24334 24274 24358 24366
mp 24331 24332 24367
intro 24368
mp 24278 2553 24369
* 0 24274
+ 24371 51
= 51 24372
spec 24282 0 2553
= 1 24372
= 24372 1
+ 0 51
spec 3 51 2553
= 24372 3585
= 24371 1
* 0 24334
spec 49 24334 2553
= 24371 48
refl 24371
law 24384
subst 24383 24274 24334 24357 24385
subst 24380 24381 0 24382 24386
refl 24372
law 24388
subst 24379 24371 0 24387 24389
subst 24376 24377 51 24378 24390
subst 24375 24372 51 24391 24389
mp 24373 24374 24392
intro 24393
mp 24284 24370 24394
intro 24395
mp 24287 2553 24396
mp 24322 2553 17446
mp 24287 24398 24396
intro 24399
mp 24325 24397 24400
intro 24401
mp 24328 24329 24402
intro 24403
mp 24272 24273 24404
intro 24405
gen 24406
mp 321 24231 24407
intro 24408
+ 13694 1
= 24410 15279
imp 24411 89
all 24412
imp 24413 89
= 10170 18
imp 24415 89
all 24416
imp 24417 89
imp 24418 1388
all 24419
spec 181 5 2553
spec 24420 1 24421
spec 179 51 24422
= 184 15279
imp 24424 89
all 24425
imp 24426 89
= 24410 183
imp 24428 89
all 24429
imp 24430 89
+ 3162 1
= 24432 412
imp 24433 89
all 24434
imp 24435 89
= 24432 5
imp 24437 89
all 24438
imp 24439 89
imp 7583 24440
imp 24436 24441
+ 2521 1
= 24443 17
imp 24444 89
all 24445
imp 24446 89
= 24443 5
imp 24448 89
all 24449
imp 24450 89
imp 123 24451
imp 24447 24452
all 24453
spec 140 15279 2553
spec 24454 6 24455
spec 24442 3585 24456
= 15279 6
imp 21797 24440
spec 125 15279 2553
spec 24459 6 24460
subst 23543 6 19534 21808 23545
subst 21797 19534 6 24462 21795
mp 24458 24461 24463
mp 24431 24457 24464
= 7 15279
imp 24466 89
all 24467
imp 24468 89
imp 201 7583
imp 8496 24470
spec 14529 208 14530
spec 24471 3585 24472
mp 188 24473 2553
= 208 3585
spec 15272 3585 15273
subst 15280 3585 328 15278 15295
subst 15271 328 3585 24477 15304
mp 24475 24476 24478
mp 24469 24474 24479
mp 24427 24465 24480
mp 24414 24423 24481
intro 24482
gen 24483
gen 24484
mp 248 24409 24485
intro 24486
imp 132 89
= 236 235
= 235 12829
imp 24490 7632
imp 21769 24491
= 12829 236
imp 24493 1669
imp 1388 24494
all 24495
spec 241 5 2553
spec 24496 17 24497
spec 24492 1 24498
imp 23668 477
spec 221 17 2553
spec 24500 5 24501
mp 24488 24502 2553
mp 488 24499 24503
* 127 6
= 1 24505
refl 235
law 24507
subst 24506 235 236 2553 24508
mp 24489 24504 24509
subst 1725 5 17 24510 4528
mp 37 2553 24511
intro 24512
= 12829 235
imp 24514 11011
imp 147 24515
* 142 208
= 24517 236
imp 24518 8252
imp 10189 24519
all 24520
spec 241 17 2553
spec 24521 5 24522
spec 24516 1 24523
mp 132 24524 2553
mp 237 24525 2553
mp 37 2553 24526
intro 24527
mp 24488 24513 24528
intro 24529
dne 24530
intro 24531
gen 24532
gen 24533
gen 24534
mp 245 24487 24535
intro 24536
= 22973 0
= 142 143
= 1 4929
refl 7978
law 24541
subst 24540 7978 127 7980 24542
subst 24539 0 1 8779 24543
subst 10276 128 17 2553 24544
intro 24545
= 23539 0
= 19989 0
imp 24548 206
spec 233 64 2553
spec 24549 1 24550
+ 6409 5
= 24552 1
= 1 23677
mulS 1 5
law 24555
refl 22973
law 24557
subst 24554 22973 23539 24556 24558
subst 24553 22973 0 2553 24559
mp 24547 24551 24560
mp 206 24546 24561
intro 24562
+ 24505 22973
+ 24505 0
= 24564 24565
+ 1 23677
= 24567 15282
= 23677 0
imp 24568 24569
+ 1 23682
= 24571 13
= 23682 5
imp 24572 24573
all 24574
spec 46 22973 2553
spec 24575 0 24576
spec 24570 24505 24577
* 142 183
+ 24579 23677
= 24580 1
* 128 6
* 10035 183
= 24583 1
* 17 6
* 127 183
= 24586 1
+ 24579 0
= 1 24588
add0 24505
law 24590
refl 24565
law 24592
subst 24589 24565 24505 24591 24593
= 1 24579
refl 24505
law 24596
subst 24595 24505 24585 2553 24597
subst 24587 24505 24565 24594 24598
* 1 183
= 24583 24600
refl 24582
law 24602
subst 24601 128 17 2553 24603
subst 24584 24585 24565 24599 24604
+ 6383 127
+ 64 24606
+ 1 24607
= 1 24583
* 9695 19534
+ 5 142
* 24611 13678
= 24612 1
+ 1 64
+ 24614 24606
+ 22036 1
+ 5 19989
= 24616 24617
spec 22 64 19327
spec 24618 24606 24619
* 1 19534
* 127 19534
+ 24621 24622
* 5 13678
* 142 13678
+ 24624 24625
= 24626 1
+ 24614 24622
+ 22036 24625
= 24629 24616
= 24625 1
+ 127 6383
spec 9291 6383 9292
+ 20152 163
+ 6964 161
= 24635 1
+ 127 163
+ 142 161
= 24638 143
refl 24637
law 24640
subst 24639 163 6383 12858 24641
= 24635 22321
spec 53 127 2553
refl 24634
law 24645
subst 24643 20152 127 24644 24646
subst 24636 24637 24632 24642 24647
* 142 328
+ 6964 1006
= 24649 24650
spec 22106 51 22107
spec 24651 5 24652
subst 24631 24634 24632 24648 24653
subst 24631 24632 24606 24633 24654
refl 24628
law 24656
subst 24630 24622 24606 24655 24657
+ 1 24625
= 24626 24659
= 24624 1
+ 52 64
+ 19377 6409
+ 1 6409
= 24663 24664
refl 24662
law 24666
subst 24665 52 1 19437 24667
spec 19444 5 19445
subst 24661 24662 24614 24668 24669
refl 24623
law 24671
subst 24660 24621 24614 24670 24672
subst 24627 24628 24615 24658 24673
* 24611 1
+ 59 1006
= 24675 24676
spec 79 127 19455
spec 24677 19534 24678
subst 24613 24623 24615 24674 24679
subst 24613 24615 24608 24620 24680
* 9695 6
* 24611 183
= 24683 24675
refl 24682
law 24685
subst 24684 6 19534 21808 24686
spec 9291 1 9292
subst 24601 128 9695 24688 24603
subst 24584 24682 24610 24687 24689
subst 24584 24610 24608 24681 24690
subst 24609 24582 24608 24691 24603
+ 24606 24614
+ 2096 142
+ 24694 22036
= 24695 1
+ 64 127
+ 1 24697
+ 6383 24698
+ 6409 142
+ 5 24700
+ 2096 24701
= 24702 1
+ 6383 24697
+ 1 24704
+ 2096 24700
+ 5 24706
= 24707 8
+ 2096 19989
+ 6409 21246
= 24709 24710
spec 22213 64 22214
spec 24711 127 24712
refl 24705
law 24714
subst 24708 24704 24607 24713 24715
spec 22213 1 22214
spec 21248 24697 24717
subst 24703 24705 24608 24716 24718
+ 127 24614
+ 6383 24720
+ 142 22036
+ 2096 24722
= 24723 21246
= 24722 1
+ 127 64
+ 1 24726
+ 142 6409
+ 5 24728
= 24729 8
spec 9291 64 9292
refl 24727
law 24732
subst 24730 24726 24697 24731 24733
spec 13726 64 19763
subst 24725 24727 24698 24734 24735
refl 24721
law 24737
subst 24724 24720 24698 24736 24738
+ 24694 1
+ 2096 143
= 24740 24741
+ 901 5
+ 24743 1
= 24744 22209
all 24745
spec 23 6383 2553
spec 24746 127 24747
spec 24742 24614 24748
subst 24696 24721 24699 24739 24749
subst 24696 24699 24608 24719 24750
+ 24606 22973
+ 24694 23677
= 24753 24740
= 23677 1
= 23677 59
subst 24756 6 19534 21808 24558
subst 24755 24621 24614 24670 24757
refl 24752
law 24759
subst 24754 22973 24614 24758 24760
= 24580 24567
= 24579 1
= 24579 1006
subst 24764 6 19534 21808 24597
subst 24763 24622 24606 24655 24765
refl 24564
law 24767
subst 24762 24505 24606 24766 24768
subst 24581 24752 24693 24761 24769
subst 24581 24693 24608 24751 24770
subst 24581 24608 24582 24692 24771
subst 24581 24582 24565 24605 24772
mp 24566 24578 24773
mp 24538 24563 24774
mp 11011 2553 24775
intro 24776
gen 24777
mp 131 2553 24778
intro 24779
dne 24780
intro 24781
intro 24782
gen 24783
gen 24784
gen 24785
mp 242 24537 24786
intro 24787
+ 5 208
= 24789 0
= 208 0
imp 24790 24791
imp 232 24792
all 24793
= 15282 0
imp 24795 1531
ind 232
mp 24796 24797 8773
= 9 0
nz 8
law 24800
s 18
= 24802 1
+ 17 6
= 1 24804
addS 5 1
law 24806
refl 24789
law 24808
subst 24805 24789 9 24807 24809
subst 24803 24789 0 2553 24810
mp 24799 24801 24811
intro 24812
dne 24813
intro 24814
intro 24815
gen 24816
mp 24794 24798 24817
gen 24818
mp 234 24788 24819
intro 24820
spec 14529 1 14530
spec 7585 5 24822
spec 16346 1 16347
mp 123 24824 2553
mp 202 24825 2553
mp 201 24823 24826
mp 219 24827 2553
mp 17427 17428 24828
intro 24829
dne 24830
intro 24831
intro 24832
gen 24833
gen 24834
mp 230 24821 24835
intro 24836
mp 207 23288 2553
spec 325 1 2553
+ 322 5
= 24840 1
= 1 148
refl 150
law 24843
subst 24842 150 17 2553 24844
subst 1762 17 150 24845 8815
= 24840 143
+ 51 9695
+ 127 208
+ 142 6
= 1 24850
= 24850 1
+ 142 19534
= 24853 1
+ 51 10035
= 24855 328
refl 13722
law 24857
subst 24856 128 9695 24688 24858
+ 142 328
+ 51 143
= 24860 24861
spec 19755 51 19756
spec 24862 1 24863
subst 24854 13722 24848 24859 24864
= 24850 143
refl 24849
law 24867
subst 24866 208 328 15304 24868
subst 24852 13721 24848 24865 24869
subst 24851 24849 24848 24870 24868
+ 13680 1
+ 4921 5
= 24873 1
+ 4921 1
= 24875 24861
spec 21261 127 21262
spec 24876 1 24877
subst 24874 13722 24848 24859 24878
= 24840 13
refl 769
law 24881
subst 24880 412 13680 20312 24882
subst 24841 24872 24848 24879 24883
subst 24841 24848 24849 24871 24884
subst 24847 208 5 10650 24885
subst 24841 150 17 24846 24886
mp 7576 24839 24887
intro 24888
mp 327 2553 24889
intro 24890
gen 24891
mp 211 24838 24892
intro 24893
dne 24894
mp 7579 2553 24895
intro 24896
= 127 128
subst 24898 0 1 8779 13453
subst 3299 25 5 2553 24899
mp 37 2553 24900
intro 24901
dne 24902
mp 7579 2553 24903
intro 24904
mp 207 24897 24905
intro 24906
dne 24907
mp 7579 2553 24908
intro 24909
gen 24910
mp 122 2553 24911
intro 24912
dne 24913
intro 24914
intro 24915
gen 24916
gen 24917
mp 226 24837 24918
intro 24919
= 8 183
imp 24921 89
all 24922
imp 24923 89
imp 2469 24924
all 24925
imp 221 24926
all 24927
imp 112 89
imp 24929 1735
all 24930
ind 221
mp 112 2553 8711
intro 24933
dne 24934
intro 24935
gen 24936
mp 24931 24932 24937
spec 190 1 2553
spec 189 17 24939
spec 24500 1 2553
imp 739 4912
spec 190 17 2553
spec 24942 1 24943
mp 136 24944 2553
subst 4919 208 5 10650 24945
mp 7579 2553 24946
intro 24947
mp 401 24941 24948
mp 393 24940 24949
subst 23664 208 5 10650 24950
mp 7482 2553 24951
intro 24952
gen 24953
mp 211 24838 24954
intro 24955
dne 24956
mp 24924 2553 24957
intro 24958
spec 112 6 2553
subst 23598 0 1 8779 24960
mp 24924 2553 24961
intro 24962
mp 207 24959 24963
intro 24964
dne 24965
intro 24966
gen 24967
intro 24968
gen 24969
mp 24928 24938 24970
mp 222 24920 24971
intro 24972
imp 24791 89
= 6 208
imp 24975 89
all 24976
imp 24977 89
imp 24974 24978
imp 213 24979
all 24980
= 0 208
imp 24982 89
all 24983
imp 24984 89
imp 1540 24985
ind 213
dne 11637
intro 24988
mp 24986 24987 24989
= 208 208
spec 24976 1 2553
refl 208
law 24993
mp 24991 24992 24994
intro 24995
intro 24996
intro 24997
gen 24998
mp 24981 24990 24999
mp 214 24973 25000
intro 25001
mp 201 24823 2553
spec 125 1 2553
spec 124 5 25004
subst 1725 5 1 2553 4528
mp 7529 25005 25006
mp 219 25003 25007
mp 17427 17428 25008
intro 25009
intro 25010
gen 25011
gen 25012
mp 205 25002 25013
intro 25014
nz 1
law 25016
= 24789 9207
+ 1 6
= 25019 15282
= 6 0
imp 25020 25021
+ 1 183
= 25023 13
= 183 5
imp 25024 25025
all 25026
spec 46 208 2553
spec 25027 0 25028
spec 25022 5 25029
= 24804 1
= 1 13447
refl 9207
law 25033
subst 25032 9207 5 9209 25034
subst 21779 5 9207 25035 2553
+ 17 19534
= 25037 1
+ 17 328
= 25039 21788
spec 19599 51 19600
spec 25040 1 25041
subst 25038 20763 21776 21786 25042
= 24804 25
subst 25044 208 328 15304 24809
subst 25031 20762 21776 25043 25045
subst 25031 21776 7 21813 25046
subst 25031 7 9207 25036 25047
mp 25018 25030 25048
mp 24791 25017 25049
mp 89 2553 25050
intro 25051
gen 25052
mp 194 2553 25053
intro 25054
dne 25055
intro 25056
gen 25057
mp 197 25015 25058
intro 25059
spec 8494 1 2553
+ 412 5
= 25062 208
= 1 150
refl 25
law 25065
subst 25064 25 5 2553 25066
subst 1725 5 25 25067 4528
= 25062 1
+ 51 42
s 25
s 150
= 1 25072
= 25072 1
+ 42 51
+ 9660 51
= 25076 1
+ 1 13678
spec 20764 17 20766
+ 1 13694
+ 5 3162
= 25081 8
refl 25080
law 25083
subst 25082 13694 13678 13695 25084
+ 9660 1
= 25086 19597
spec 22 17 19327
spec 25087 51 25088
subst 25077 25080 25078 25085 25089
subst 25077 25078 25070 25079 25090
s 42
= 1 25076
+ 42 0
s 25094
+ 9660 0
s 25096
= 25097 208
add0 42
law 25099
refl 25095
law 25101
subst 25098 25094 42 25100 25102
addS 42 0
law 25104
subst 25077 25095 25092 25103 25105
refl 25075
law 25107
subst 25093 25075 25092 25106 25108
= 25072 208
refl 25071
law 25111
subst 25110 25 42 9698 25112
subst 25074 25092 25075 25109 25113
subst 25074 25075 25070 25091 25114
subst 25073 25071 25070 25115 25112
+ 13680 5
= 25117 1
+ 51 150
= 25119 328
refl 21788
law 25121
subst 25120 25 42 9698 25122
= 24872 13722
spec 21261 17 21262
spec 25124 1 25125
subst 25118 21788 25070 25123 25126
= 25062 13
refl 184
law 25129
subst 25128 183 13678 13710 25130
subst 25069 21787 25070 25127 25131
subst 25069 25070 25071 25116 25132
subst 25063 25 5 25068 25133
mp 185 25061 25134
intro 25135
mp 8496 2553 25136
intro 25137
gen 25138
mp 122 2553 25139
intro 25140
dne 25141
intro 25142
gen 25143
gen 25144
mp 191 25060 25145
intro 25146
spec 145 1 2553
+ 128 5
= 25149 18
= 10170 128
= 10035 127
imp 25151 25152
= 16895 8
= 16894 5
imp 25154 25155
all 25156
spec 40 128 2553
spec 25157 17 25158
spec 25153 5 25159
+ 10035 17
= 25161 1
+ 1 9660
+ 148 5
= 1 25164
= 25164 1
+ 9954 5
= 25167 1
+ 5 9695
spec 32 127 19615
+ 17 10035
= 25171 25
refl 19597
law 25173
subst 25172 128 9695 24688 25174
+ 9954 1
+ 17 143
= 25176 25177
spec 19285 127 19286
spec 25178 1 25179
subst 25168 19597 25169 25175 25180
subst 25168 25169 25163 25170 25181
= 25164 13
refl 174
law 25184
subst 25183 150 9660 9979 25185
subst 25166 25086 25163 25182 25186
subst 25165 174 25163 25187 25185
+ 9695 5
+ 24611 17
= 25190 1
+ 1 150
+ 5 148
= 25193 8
refl 25192
law 25195
subst 25194 150 9660 9979 25196
+ 24611 1
= 25198 13725
spec 22 127 19327
spec 25199 5 25200
subst 25191 25192 25163 25197 25201
= 25161 42
refl 25149
law 25204
subst 25203 128 9695 24688 25205
subst 25162 25189 25163 25202 25206
subst 25162 25163 174 25188 25207
subst 25162 174 18 2553 25208
mp 25150 25160 25209
mp 129 25148 25210
intro 25211
mp 147 2553 25212
intro 25213
gen 25214
mp 177 2553 25215
intro 25216
dne 25217
intro 25218
gen 25219
gen 25220
gen 25221
mp 182 25147 25222
intro 25223
= 24117 161
imp 25225 89
all 25226
imp 25227 89
= 24129 1214
imp 25229 89
all 25230
imp 25231 89
+ 6383 1006
+ 1214 25233
= 25234 161
spec 25230 25233 2553
+ 2096 64
+ 13543 25237
= 25238 1150
= 1 4554
refl 584
law 25241
subst 25240 584 142 2553 25242
subst 5019 142 584 25243 5021
* 4554 5
+ 2096 25245
+ 13543 25246
* 4554 1
= 25247 25248
= 1 10035
refl 128
law 25251
subst 25250 128 17 2553 25252
subst 1762 17 128 25253 8815
= 25247 1
+ 6383 901
+ 8673 25256
+ 64 25257
* 584 128
* 4554 10035
= 1 25260
= 25260 1
+ 5 285
* 25263 9695
+ 17 621
* 25265 24611
= 25266 1
+ 64 6383
+ 8673 901
+ 25268 25269
+ 6409 2096
+ 1049 7094
+ 25271 25272
= 25273 1
+ 6383 25269
+ 64 25275
+ 2096 25272
+ 6409 25277
= 25278 19989
+ 2096 19255
+ 1049 21246
= 25280 25281
spec 22213 8673 22214
spec 25282 901 25283
refl 25276
law 25285
subst 25279 25275 25257 25284 25286
+ 25271 1
= 25288 24710
spec 20099 6383 20100
spec 25289 25269 25290
subst 25274 25276 25258 25287 25291
* 5 9695
* 285 9695
+ 25293 25294
* 17 24611
* 621 24611
+ 25296 25297
= 25298 1
+ 25268 25294
+ 25271 25297
= 25301 25288
= 25297 1
+ 1342 1214
+ 7243 13543
= 25305 1
+ 8673 1214
+ 1049 13543
= 25308 19255
spec 19824 127 19825
refl 25307
law 25311
subst 25309 1214 901 25310 25312
+ 1 13543
= 25305 25314
refl 25304
law 25316
subst 25315 1342 8673 19826 25317
subst 25306 25307 25269 25313 25318
* 621 8
+ 7243 1613
= 25320 25321
spec 10457 1 10458
spec 25322 127 25323
subst 25303 25304 25269 25319 25324
refl 25300
law 25326
subst 25302 25294 25269 25325 25327
+ 1 25297
= 25298 25329
= 25296 1
+ 59 6383
+ 69 2096
= 25333 22058
refl 25332
law 25335
subst 25334 59 64 6422 25336
spec 19393 1 19394
spec 72 127 25338
subst 25331 25332 25268 25337 25339
refl 25295
law 25341
subst 25330 25293 25268 25340 25342
subst 25299 25300 25270 25328 25343
* 25265 1
+ 70 1613
= 25345 25346
* 150 1
+ 370 59
= 25348 25349
all 25350
spec 80 5 2553
spec 25351 285 25352
spec 25347 9695 25353
subst 25267 25295 25270 25344 25354
subst 25267 25270 25258 25292 25355
* 25263 128
* 25265 10035
= 25358 25345
refl 25357
law 25360
subst 25359 128 9695 24688 25361
* 1 10035
= 25260 25363
spec 3541 5 3542
refl 25259
law 25366
subst 25364 584 25263 25365 25367
subst 25262 25357 25264 25362 25368
subst 25262 25264 25258 25356 25369
subst 25261 25259 25258 25370 25367
+ 8673 6383
+ 64 25372
+ 901 25373
+ 1049 2096
+ 6409 25375
+ 7094 25376
= 25377 1
+ 901 25372
+ 64 25379
+ 7094 25375
+ 6409 25381
= 25382 19989
= 25381 1
+ 901 6383
+ 8673 25385
+ 7094 2096
+ 1049 25387
= 25388 19255
+ 7094 1
+ 1 7094
= 25390 25391
spec 15 901 2553
spec 25392 6383 25393
refl 25386
law 25395
subst 25389 25385 25256 25394 25396
+ 7094 19255
+ 1049 25390
= 25398 25399
+ 7192 8
+ 7192 1
+ 5 25402
= 25401 25403
all 25404
spec 34 901 2553
spec 25405 8673 25406
spec 25400 6383 25407
subst 25384 25386 25257 25397 25408
refl 25380
law 25410
subst 25383 25379 25257 25409 25411
+ 7094 19989
+ 6409 25390
= 25413 25414
spec 25405 64 25406
spec 25415 25372 25416
subst 25378 25380 25258 25412 25417
* 584 1
+ 6383 25419
+ 901 25420
+ 7094 25246
= 25422 25390
= 25246 1
+ 64 8673
+ 6383 25425
+ 6409 1049
+ 2096 25427
= 25428 1
+ 6383 8673
+ 64 25430
+ 2096 1049
+ 6409 25432
= 25433 19989
spec 22059 8673 22060
refl 25431
law 25436
subst 25434 25430 25372 25435 25437
spec 24711 8673 24712
subst 25429 25431 25373 25438 25439
= 25246 21246
= 25245 1
* 25263 1
* 25265 5
= 25444 1
+ 59 1342
+ 69 7243
= 25447 1
+ 64 1342
+ 6409 7243
= 25450 19989
refl 25449
law 25452
subst 25451 1342 8673 19826 25453
= 25447 10426
refl 25446
law 25456
subst 25455 59 64 6422 25457
subst 25448 25449 25425 25454 25458
spec 25347 1 25353
subst 25445 25446 25425 25459 25460
= 25245 64
refl 25419
law 25463
subst 25462 584 25263 25365 25464
subst 25442 25443 25425 25461 25465
refl 25420
law 25467
subst 25441 25419 25425 25466 25468
subst 25424 25426 25373 25440 25469
refl 25421
law 25471
subst 25423 25420 25373 25470 25472
+ 1 25246
= 25247 25474
+ 1214 25420
refl 25476
law 25477
subst 25475 1214 901 25310 25478
subst 25255 25421 25374 25473 25479
subst 25255 25374 25258 25418 25480
subst 25255 25258 25259 25371 25481
subst 25249 128 17 25254 25482
subst 25239 584 142 25244 25483
mp 25235 25236 25484
intro 25485
mp 25232 2553 25486
intro 25487
gen 25488
mp 131 2553 25489
intro 25490
dne 25491
mp 25228 2553 25492
intro 25493
gen 25494
mp 146 2553 25495
intro 25496
dne 25497
intro 25498
intro 25499
gen 25500
gen 25501
gen 25502
gen 25503
mp 173 25224 25504
intro 25505
+ 13671 1
= 25507 148
imp 25508 89
all 25509
imp 25510 89
+ 1217 1
= 25512 13671
imp 25513 89
all 25514
imp 25515 89
+ 13671 8
= 25517 148
spec 25514 8 2553
+ 1217 18
= 25520 9695
= 25520 4555
= 25520 1
+ 5 13717
+ 1 25524
+ 584 128
+ 4554 10035
= 1 25527
= 25527 1
+ 25263 9695
+ 25265 24611
= 25531 1
+ 1 13717
+ 5 25533
spec 32 13717 19615
+ 285 9695
+ 5 25536
+ 621 24611
+ 17 25538
= 25539 25
= 25538 1
+ 1 13671
+ 5 1217
= 25543 8
spec 3541 127 3542
refl 25542
law 25546
subst 25544 13671 13717 25545 25547
+ 628 8
+ 5 2200
= 25549 25550
all 25551
spec 34 285 2553
spec 25552 1 25553
spec 3532 127 25554
subst 25541 25542 25533 25548 25555
refl 25537
law 25557
subst 25540 25536 25533 25556 25558
+ 25265 1
+ 17 1562
= 25560 25561
spec 19285 285 19286
spec 25562 9695 25563
subst 25532 25537 25534 25559 25564
subst 25532 25534 25525 25535 25565
+ 25263 128
+ 25265 10035
= 25568 25560
refl 25567
law 25570
subst 25569 128 9695 24688 25571
+ 1 10035
= 25527 25573
refl 25526
law 25575
subst 25574 584 25263 25365 25576
subst 25529 25567 25530 25572 25577
subst 25529 25530 25525 25566 25578
subst 25528 25526 25525 25579 25576
+ 13717 13
+ 142 621
+ 25582 10107
= 25583 1
+ 1 25263
+ 127 25585
+ 5 25265
+ 142 25587
= 25588 1
+ 127 25263
+ 1 25590
+ 142 25265
+ 5 25592
= 25593 8
+ 142 25
= 25595 25177
spec 19755 5 19756
spec 25596 285 25597
refl 25591
law 25599
subst 25594 25590 25524 25598 25600
spec 13726 25263 19763
subst 25589 25591 25525 25601 25602
+ 285 13
+ 127 25604
+ 621 10107
+ 142 25606
= 25607 143
= 25606 1
+ 1 584
+ 5 4554
= 25611 8
refl 25610
law 25613
subst 25612 584 25263 25365 25614
spec 3532 5 25554
subst 25609 25610 25585 25615 25616
refl 25605
law 25618
subst 25608 25604 25585 25617 25619
+ 25582 1
+ 142 1562
= 25621 25622
= 10181 19752
all 25624
spec 23 127 2553
spec 25625 285 25626
spec 25623 13 25627
subst 25584 25605 25586 25620 25628
subst 25584 25586 25525 25603 25629
+ 13717 8
+ 25582 18
= 25632 25621
refl 25631
law 25634
subst 25633 8 13 10133 25635
+ 1 18
= 25520 25637
refl 25517
law 25639
subst 25638 13671 13717 25545 25640
subst 25523 25631 25581 25636 25641
subst 25523 25581 25525 25630 25642
subst 25523 25525 25526 25580 25643
subst 25522 128 17 25254 25644
subst 25521 584 142 25244 25645
mp 25518 25519 25646
intro 25647
mp 25516 2553 25648
intro 25649
gen 25650
mp 131 2553 25651
intro 25652
dne 25653
mp 25511 2553 25654
intro 25655
gen 25656
mp 146 2553 25657
intro 25658
dne 25659
intro 25660
intro 25661
gen 25662
gen 25663
gen 25664
gen 25665
mp 160 25506 25666
intro 25667
= 13724 17
spec 8482 8 2553
+ 285 18
= 25671 1
= 25671 13
= 1 16894
subst 25674 10035 127 2553 17012
subst 4997 127 10035 25675 4999
+ 1 24611
+ 16894 5
= 1 25678
= 25678 1
+ 17192 5
= 25681 1
+ 5 8605
spec 32 142 19615
+ 17 584
= 25685 25
spec 4925 1 4926
refl 13725
law 25688
subst 25686 143 8605 25687 25689
+ 17192 1
+ 17 1403
= 25691 25692
spec 19285 142 19286
spec 25693 1 25694
subst 25682 13725 25683 25690 25695
subst 25682 25683 25677 25684 25696
= 25678 13
spec 4925 5 4926
refl 10170
law 25700
subst 25698 10035 24611 25699 25701
subst 25680 25198 25677 25697 25702
subst 25679 10170 25677 25703 25701
+ 142 13
+ 285 10107
= 25706 1
+ 5 16894
= 25708 8
refl 25573
law 25710
subst 25709 10035 24611 25699 25711
spec 3533 1 3534
spec 19754 5 25713
subst 25707 25573 25677 25712 25714
= 25671 1403
refl 13724
law 25717
subst 25716 8 13 10133 25718
subst 25672 25705 25677 25715 25719
subst 25672 25677 10170 25704 25720
subst 25673 10035 127 25676 25721
subst 25672 128 17 25254 25722
mp 25669 25670 25723
intro 25724
mp 8484 2553 25725
intro 25726
gen 25727
mp 131 2553 25728
intro 25729
dne 25730
mp 1388 2553 25731
intro 25732
gen 25733
mp 131 2553 25734
intro 25735
dne 25736
intro 25737
intro 25738
gen 25739
gen 25740
gen 25741
mp 141 25668 25742
intro 25743
= 9207 1
spec 121 0 2553
= 13447 1
subst 25747 5 1 2553 9209
mp 25745 25746 25748
intro 25749
intro 25750
gen 25751
gen 25752
mp 126 25744 25753
intro 25754
= 3585 208
spec 115 51 2553
= 1 6
subst 25758 208 328 15304 24994
subst 15281 328 208 25759 15278
mp 25756 25757 25760
intro 25761
gen 25762
mp 118 25755 25763
intro 25764
spec 110 1 2553
mp 3 25766 8180
intro 25767
gen 25768
mp 113 25765 25769
intro 25770
= 15282 1
spec 105 0 2553
mp 25772 25773 15287
intro 25774
gen 25775
mp 108 25771 25776
intro 25777
gen 5007
mp 103 25778 25779
intro 25780
spec 95 1 2553
mp 56 25782 15186
intro 25783
gen 25784
mp 98 25781 25785
intro 25786
spec 90 51 2553
mp 53 25788 19437
intro 25789
gen 25790
mp 93 25787 25791
intro 25792
* 69 208
* 17 236
= 25794 25795
imp 84 25796
all 25797
* 59 0
* 5 5001
= 25799 25800
ind 84
* 69 0
= 25803 1
= 7967 70
= 1 8759
refl 5001
law 25807
subst 25806 5001 0 5005 25808
refl 8759
law 25810
subst 25805 0 5001 25809 25811
= 1 7967
mul0 5
law 25814
subst 25813 8759 0 25815 25811
subst 3825 8759 25800 25812 25816
mul0 59
law 25818
subst 25804 0 25800 25817 25819
mp 25801 25802 25820
* 462 6
= 25822 1
+ 82 69
* 462 5
+ 25825 462
= 25826 1
+ 83 69
+ 22454 462
= 25829 1
+ 59 5
* 17 25831
+ 69 17
* 127 25833
= 25834 370
= 1 24585
mulS 5 1
law 25837
refl 236
law 25839
subst 25836 236 25831 25838 25840
refl 25832
law 25842
subst 25835 25831 236 25841 25843
= 1 25834
* 127 1748
+ 22454 370
= 25846 25847
spec 20164 59 20165
spec 25848 5 25849
subst 25845 25832 25828 25850 25843
subst 25830 25832 25795 25844 25851
= 25826 21588
refl 25824
law 25854
subst 25853 82 83 2553 25855
subst 25827 25828 25795 25852 25856
mulS 69 1
law 25858
subst 25823 25824 25795 25857 25859
intro 25860
gen 25861
mp 25798 25821 25862
gen 25863
gen 25864
mp 87 25793 25865
intro 25866
* 2299 5
= 25868 1
* 1 18
* 5 2299
= 25871 1
+ 1438 64
+ 6383 6409
= 25874 1
+ 70 64
+ 163 6409
= 25877 7927
spec 66 1 2553
spec 65 5 25879
refl 25876
law 25881
subst 25878 64 59 25880 25882
= 25874 24664
spec 65 17 25879
refl 25873
law 25886
subst 25884 1438 70 25885 25887
subst 25875 25876 77 25883 25888
* 5 128
+ 6383 59
= 25890 25891
spec 73 17 19429
spec 25892 5 25893
subst 25872 25873 77 25889 25894
* 2299 1
* 1 2299
= 25896 25897
spec 66 18 2553
spec 25898 1 25899
subst 25869 25870 77 25895 25900
gen 25901
gen 25902
gen 25903
mp 81 25867 25904
intro 25905
* 17 24789
+ 69 235
= 25907 25908
imp 72 25909
all 25910
* 5 15282
+ 59 8759
= 25912 25913
ind 72
* 17 9207
= 25916 1
= 69 1
+ 59 0
+ 69 0
= 25920 1748
refl 25919
law 25922
subst 25921 0 8759 25816 25923
= 1 25920
add0 59
law 25926
subst 25925 25919 59 25927 25923
subst 25918 25919 25913 25924 25928
= 25916 70
refl 25912
law 25931
subst 25930 15282 1 15287 25932
subst 25917 59 25913 25929 25933
mp 25914 25915 25934
* 127 24804
= 25936 1
* 17 9
* 127 24802
= 25939 1
+ 68 17
* 127 18
+ 25942 127
= 25943 1
+ 71 17
+ 462 163
+ 25946 127
= 25947 1
+ 70 17
+ 69 25949
+ 163 127
+ 462 25951
= 25952 1942
mulS 17 1
law 25954
subst 24506 235 25949 25955 24508
refl 25950
law 25957
subst 25953 25949 235 25956 25958
+ 25946 1
+ 462 7927
= 25960 25961
+ 8233 1
+ 1973 8
= 25963 25964
all 25965
spec 23 69 2553
spec 25966 70 25967
spec 25962 17 25968
subst 25948 25950 25908 25959 25969
= 25943 9695
refl 25941
law 25972
subst 25971 68 71 2553 25973
subst 25944 25945 25908 25970 25974
mulS 17 8
law 25976
subst 25940 25941 25908 25975 25977
= 25936 370
refl 25907
law 25980
subst 25979 24789 9 24807 25981
subst 25937 25938 25908 25978 25982
intro 25983
gen 25984
mp 25911 25935 25985
gen 25986
gen 25987
mp 75 25906 25988
intro 25989
= 236 23306
imp 65 25991
all 25992
= 5001 48
ind 65
= 8759 1
= 1 8183
spec 49 1 2553
refl 48
law 25999
subst 25997 48 0 25998 26000
subst 25996 0 48 26001 5005
mp 25994 25995 26002
= 24585 1
= 25833 1
+ 64 5
* 6 17
= 1 26007
spec 62 1 2553
spec 61 5 26009
refl 23306
law 26011
subst 26008 23306 26006 26010 26012
= 25833 42
refl 25831
law 26015
subst 26014 59 64 2553 26016
subst 26005 26006 23306 26013 26017
subst 26004 25831 23306 26018 25838
intro 26019
gen 26020
mp 25993 26003 26021
gen 26022
mp 67 25990 26023
intro 26024
* 6 208
+ 236 208
= 26026 26027
imp 61 26028
all 26029
+ 5001 0
= 23424 26031
ind 61
= 23428 1
+ 8759 0
= 1 26035
add0 5001
law 26037
refl 26031
law 26039
subst 26036 26031 5001 26038 26040
subst 3825 5001 26031 26041 25809
subst 26034 0 26031 26042 23432
mp 26032 26033 26043
* 183 6
= 26045 1
+ 8509 183
= 26047 1
+ 60 6
+ 69 5
+ 26050 183
= 26051 1
+ 60 5
s 26053
+ 26050 17
s 26055
= 26056 1
+ 25831 1
s 26058
+ 25833 5
s 26060
= 26061 1
+ 25831 208
+ 25833 6
= 26064 25019
refl 26063
law 26066
subst 26065 25831 236 25841 26067
= 1 26064
addS 25831 1
law 26070
subst 26069 26063 26059 26071 26067
subst 26062 26063 26027 26068 26072
= 26056 208
+ 26050 1
+ 1748 5
= 26075 26076
+ 554 1
+ 1942 5
= 26078 26079
all 26080
spec 29 59 2553
spec 26081 1 26082
spec 26077 5 26083
refl 26054
law 26085
subst 26074 26053 26058 26084 26086
subst 26057 26059 26027 26073 26087
addS 60 5
law 26089
subst 26052 26054 26027 26088 26090
= 26047 25023
subst 26092 58 60 2553 23552
subst 26048 26049 26027 26091 26093
mulS 6 1
law 26095
subst 26046 23550 26027 26094 26096
intro 26097
gen 26098
mp 26030 26044 26099
gen 26100
mp 63 26025 26101
intro 26102
* 51 208
= 26104 208
imp 56 26105
all 26106
* 51 0
= 26108 0
ind 56
mul0 51
law 26111
mp 26109 26110 26112
* 51 6
= 26114 1
+ 55 51
+ 251 51
= 26117 1
+ 55 0
s 26119
+ 251 0
s 26121
= 26122 1
subst 15297 55 1 2553 15299
= 26122 208
add0 55
law 26126
refl 26120
law 26128
subst 26125 26119 55 26127 26129
subst 26123 15267 208 26124 26130
addS 55 0
law 26132
subst 26118 26120 208 26131 26133
mulS 51 1
law 26135
subst 26115 26116 208 26134 26136
intro 26137
gen 26138
mp 26107 26113 26139
mp 57 26103 26140
intro 26141
= 19377 1
+ 5001 1
+ 8759 5
= 26145 1
= 26145 13
refl 26144
law 26148
subst 26147 5001 0 5005 26149
subst 26146 2 1 8180 26150
mulS 1 0
law 26152
subst 26143 26144 1 26151 26153
gen 26154
mp 54 26142 26155
intro 26156
* 0 208
= 26158 0
imp 49 26159
all 26160
* 0 0
= 26162 0
ind 49
mul0 0
law 26165
mp 26163 26164 26166
* 0 6
= 26168 1
+ 48 0
+ 8183 0
= 26171 1
add0 48
law 26173
subst 26172 48 0 2553 26174
mulS 0 1
law 26176
subst 26169 26170 0 26175 26177
intro 26178
gen 26179
mp 26161 26167 26180
mp 50 26157 26181
intro 26182
= 128 25
imp 26184 11011
= 143 8
imp 26186 8252
all 26187
spec 40 17 2553
spec 26188 5 26189
spec 26185 1 26190
= 150 1
= 9660 1
spec 14 5 15277
subst 26193 13 8 26194 2553
subst 26192 42 8 26195 9698
mp 36 26191 26196
intro 26197
gen 26198
gen 26199
gen 26200
mp 47 26183 26201
intro 26202
+ 17 208
= 26204 24789
imp 26205 37
imp 38 26206
all 26207
= 9207 15282
imp 26209 119
ind 38
subst 25747 15282 1 15287 2553
subst 1988 9207 1 26212 25035
intro 26213
mp 26210 26211 26214
= 25071 9
inj 25 8
law 26217
+ 127 6
= 26219 1
subst 26220 24789 9 24807 2553
= 1 26219
addS 17 1
law 26223
refl 26204
law 26225
subst 26222 26204 25071 26224 26226
subst 25074 26204 9 26221 26227
mp 26216 26218 26228
mp 36 2553 26229
intro 26230
intro 26231
gen 26232
mp 26208 26215 26233
gen 26234
gen 26235
mp 41 26203 26236
intro 26237
+ 127 18
= 26239 1
+ 2299 5
= 26241 1
+ 10107 1
+ 10230 1
= 26244 20016
spec 19285 17 19286
spec 26245 1 26246
= 26241 13
spec 9696 5 9697
refl 19
law 26250
subst 26248 18 10107 26249 26251
subst 26242 26243 31 26247 26252
= 1 26241
+ 2299 1
= 26255 20015
spec 13741 5 13742
spec 26256 1 26257
subst 26254 19 20 26258 26251
subst 26240 19 31 26253 26259
gen 26260
gen 26261
gen 26262
mp 35 26238 26263
intro 26264
+ 17 13
+ 150 17
= 1 26267
spec 13741 1 13742
spec 19284 5 26269
refl 26
law 26271
subst 26268 26 26266 26270 26272
= 26239 128
refl 20
law 26275
subst 26274 8 13 10133 26276
subst 26240 26266 26 26273 26277
subst 26242 20 26 26278 26258
gen 26279
gen 26280
gen 26281
mp 30 26265 26282
intro 26283
+ 18 208
+ 17 24789
= 26285 26286
imp 21 26287
all 26288
+ 8 0
+ 5 15282
= 26290 26291
ind 21
+ 18 0
= 26294 1
= 18 25
= 1 9207
refl 15282
law 26298
subst 26297 15282 1 15287 26299
refl 8
law 26301
subst 26296 1 15282 26300 26302
add0 8
law 26304
subst 26295 8 26291 26303 26305
mp 26292 26293 26306
+ 2299 6
= 26308 1
s 19
s 26241
= 26311 1
s 20
s 26239
= 26314 1
+ 17 9
+ 127 24802
= 26317 128
refl 26316
law 26319
subst 26318 9 24789 24810 26320
= 1 26317
addS 17 8
law 26323
subst 26322 26316 26313 26324 26320
subst 26315 26316 26286 26321 26325
= 26311 208
refl 26310
law 26328
subst 26327 19 20 2553 26329
subst 26312 26313 26286 26326 26330
addS 18 1
law 26332
subst 26309 26310 26286 26331 26333
intro 26334
gen 26335
mp 26289 26307 26336
gen 26337
gen 26338
mp 24 26284 26339
intro 26340
= 24789 21771
imp 14 26342
all 26343
= 15282 2
ind 14
= 1 10171
refl 2
law 26348
subst 26347 2 1 8180 26349
subst 25745 1 2 26350 15287
mp 26345 26346 26351
s 13
= 1 21774
spec 11 1 2553
spec 10 5 26355
subst 26354 21771 26353 26356 21819
= 24802 208
refl 9
law 26359
subst 26358 8 13 2553 26360
subst 24803 26353 21771 26357 26361
subst 25031 9 21771 26362 24807
intro 26363
gen 26364
mp 26344 26352 26365
gen 26366
mp 16 26341 26367
intro 26368
+ 6 208
s 24789
= 26370 26371
imp 10 26372
all 26373
+ 208 0
= 26375 15283
ind 10
+ 6 0
= 26378 1
subst 24975 1 15282 26300 24994
add0 208
law 26381
subst 26379 208 15283 26380 26382
mp 26376 26377 26383
+ 183 6
= 26385 1
s 7
s 21777
= 26388 1
s 9
s 24802
= 26391 208
refl 26390
law 26393
subst 26392 9 24789 24810 26394
= 26388 208
refl 26387
law 26397
subst 26396 7 9 2553 26398
subst 26389 26390 26371 26395 26399
addS 6 1
law 26401
subst 26386 26387 26371 26400 26402
intro 26403
gen 26404
mp 26374 26384 26405
gen 26406
mp 12 26369 26407
intro 26408
+ 0 208
= 26410 208
imp 3 26411
all 26412
+ 0 0
= 26414 0
ind 3
add0 0
law 26417
mp 26415 26416 26418
+ 0 6
= 26420 1
s 2
s 10171
= 26423 208
refl 26422
law 26425
subst 26424 2 1 2553 26426
addS 0 1
law 26428
subst 26421 26422 208 26427 26429
intro 26430
gen 26431
mp 26413 26419 26432
mp 4 26409 26433"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 12
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 12 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 2 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((n3 + n4) + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ ((n3 + n4) + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((n3 + n4) + (Nat.succ 0))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = (n1 * n2)) → False)) → False))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n3 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False))) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n4 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n4 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n4 + (Nat.succ 0))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 * n6) = n1)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 * n6) = n2)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((n3 + n4) + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ ((n3 + n4) + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((n3 + n4) + (Nat.succ 0))) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 * n6) = (n1 * n2))))) → (((∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n3 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 * n6) = n1)))) → False) → (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n4 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n4 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n4 + (Nat.succ 0))) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 * n6) = n2)))))))))))))) :=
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
