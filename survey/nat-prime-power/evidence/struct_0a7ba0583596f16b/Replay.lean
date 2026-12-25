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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 1 5
s 11
= 4 12
imp 13 7
all 14
imp 15 7
v n2
* 3 12
+ 18 1
= 17 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 16 24
imp 25 7
s 17
+ 27 3
v n6
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 5
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n7
* 5 53
s 54
+ 55 3
s 27
* 57 36
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 33 73
all 74
all 75
s 36
+ 77 3
s 43
* 79 5
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 36
= 17 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 94 7
imp 76 95
imp 96 7
imp 97 7
imp 26 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
* 5 3
= 107 17
imp 108 7
all 109
imp 110 7
= 3 1
imp 112 7
= 3 5
imp 113 114
imp 111 115
all 116
imp 117 7
imp 10 118
imp 119 7
imp 106 120
all 121
imp 122 7
imp 10 123
all 124
all 125"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 619 112
imp 898 89
all 899
imp 900 89
s 146
+ 902 1
= 903 148
imp 904 89
all 905
imp 906 89
imp 108 907
imp 298 908
imp 901 909
all 910
all 911
all 912
all 913
* 5 569
s 915
+ 916 1
= 917 258
imp 918 89
all 919
imp 920 89
+ 263 915
= 127 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 251 929
imp 236 930
all 931
all 932
= 722 219
imp 934 89
all 935
imp 936 89
+ 224 112
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 945 89
imp 933 946
imp 947 89
imp 948 89
imp 232 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
= 1 51
imp 957 958
all 959
all 960
= 722 859
imp 962 89
all 963
imp 964 89
+ 864 112
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 973 89
imp 853 974
imp 975 89
imp 976 89
imp 232 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 982 89
all 983
imp 984 89
= 169 576
imp 986 89
all 987
imp 988 89
* 5 747
s 990
+ 991 1
= 992 258
imp 993 89
all 994
imp 995 89
+ 263 990
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 251 1004
imp 989 1005
all 1006
all 1007
* 620 5
s 1009
= 722 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 112
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1008 1024
imp 1025 89
imp 1026 89
imp 232 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
* 1 112
= 5 1036
imp 1037 89
imp 1035 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 985 1043
all 1044
all 1045
all 1046
imp 845 302
all 1048
all 1049
imp 302 1050
all 1051
= 70 5
imp 1053 89
all 1054
imp 1055 89
imp 192 108
imp 1056 1057
all 1058
all 1059
= 619 1010
imp 1061 89
all 1062
imp 1063 89
+ 1015 127
= 17 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1064 1070
imp 1071 89
imp 1072 89
imp 1008 1073
imp 1074 89
imp 1075 89
imp 232 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1035 104
imp 1084 1085
all 1086
all 1087
all 1088
all 1089
* 5 780
s 1091
+ 1092 1
= 1093 258
imp 1094 89
all 1095
imp 1096 89
+ 263 1091
= 127 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 251 1105
imp 740 1106
all 1107
all 1108
imp 1109 834
imp 1110 89
imp 1111 89
imp 232 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
+ 747 569
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 1106
all 1126
all 1127
* 252 112
s 1129
+ 1130 1
+ 569 127
s 1132
* 1133 5
s 1134
= 1131 1135
imp 1136 89
all 1137
imp 1138 89
* 1 1135
+ 1140 1129
= 17 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1148 89
imp 1128 1149
imp 1150 89
imp 1151 89
imp 232 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1120 1160
all 1161
all 1162
imp 845 1163
all 1164
all 1165
all 1166
= 169 747
imp 1168 89
all 1169
imp 1170 89
imp 1171 1106
all 1172
all 1173
* 846 5
s 1175
= 619 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 127
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1174 1190
imp 1191 89
imp 1192 89
imp 232 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 989 1106
all 1202
all 1203
imp 1204 1024
imp 1205 89
imp 1206 89
imp 232 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 1056
imp 1201 1216
imp 132 1217
all 1218
all 1219
all 1220
all 1221
all 1222
= 289 252
imp 1224 89
all 1225
imp 1226 89
imp 1215 108
imp 1201 1228
imp 132 1229
imp 1227 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 217 252
imp 1237 89
all 1238
imp 1239 89
imp 1215 186
imp 1201 1241
imp 901 1242
imp 1240 1243
all 1244
all 1245
all 1246
all 1247
all 1248
= 169 51
imp 1250 89
all 1251
imp 1252 89
imp 1253 272
all 1254
all 1255
* 216 5
s 1257
= 722 1258
imp 1259 89
all 1260
imp 1261 89
* 1 1258
+ 1263 112
= 17 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1262 1269
imp 1270 89
imp 1271 89
imp 1256 1272
imp 1273 89
imp 1274 89
imp 232 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
all 1283
= 217 51
imp 1285 89
all 1286
imp 1287 89
= 59 51
imp 1289 89
all 1290
imp 1291 89
imp 958 89
imp 1293 958
imp 1292 1294
all 1295
imp 1296 89
imp 1288 1297
imp 1298 89
imp 1299 89
* 5 51
s 1301
+ 1302 1
= 1303 258
imp 1304 89
all 1305
imp 1306 89
+ 263 1301
= 127 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 251 1315
imp 568 1316
all 1317
all 1318
* 356 5
s 1320
= 217 1321
imp 1322 89
all 1323
imp 1324 89
* 1 1321
+ 1326 51
= 17 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1325 1332
imp 1333 89
imp 1334 89
imp 1319 1335
imp 1336 89
imp 1337 89
imp 232 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
all 1346
= 217 0
imp 1348 89
all 1349
imp 1350 89
= 59 0
imp 1352 89
all 1353
imp 1354 89
imp 1293 191
imp 1355 1356
all 1357
imp 1358 89
imp 1351 1359
imp 1360 89
imp 1361 89
* 5 0
s 1363
+ 1364 1
= 1365 258
imp 1366 89
all 1367
imp 1368 89
+ 263 1363
= 127 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 251 1377
imp 850 1378
all 1379
all 1380
imp 1381 974
imp 1382 89
imp 1383 89
imp 232 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 191
all 1393
all 1394
= 217 5
imp 1396 89
all 1397
imp 1398 89
= 1 5
imp 1293 1400
imp 341 1401
all 1402
imp 1403 89
imp 1399 1404
imp 1405 89
= 5 51
imp 1406 1407
imp 845 1408
all 1409
all 1410
all 1411
imp 845 1406
all 1413
imp 1414 958
all 1415
all 1416
imp 1414 89
imp 1293 1418
all 1419
all 1420
imp 1399 1418
all 1422
all 1423
imp 740 1005
all 1425
all 1426
imp 1427 834
imp 1428 89
imp 1429 89
imp 232 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 1406
all 1439
imp 1440 89
imp 1399 1441
hyp
spec 1423 5 1443
spec 1442 1 1444
mp 1399 1445 1443
mp 1414 1446 1443
intro 1447
intro 1448
gen 1449
gen 1450
intro 1451
imp 1293 1441
spec 1420 5 1443
spec 1453 1 1454
spec 181 51 1443
subst 1399 1 51 1443 1443
mp 1288 1456 1457
intro 1458
mp 1293 1455 1459
intro 1460
gen 1461
gen 1462
mp 1424 1452 1463
intro 1464
imp 1440 958
spec 1416 5 1443
spec 1466 1 1467
mp 1414 1468 1443
mp 958 1443 1469
intro 1470
intro 1471
gen 1472
gen 1473
mp 1421 1465 1474
intro 1475
imp 1438 89
all 1477
imp 1478 89
spec 892 5 1443
spec 1479 1 1480
= 17 51
imp 1406 1482
imp 1035 1483
imp 1120 1408
all 1485
spec 1411 17 1443
spec 1486 5 1487
spec 1484 1 1488
mp 845 1489 1443
imp 1035 1406
spec 1491 1 1443
mp 845 1492 1443
mp 1406 1490 1493
mp 1407 1443 1494
intro 1495
gen 1496
mp 890 1481 1497
intro 1498
dne 1499
intro 1500
gen 1501
gen 1502
mp 1417 1476 1503
intro 1504
= 5 0
imp 1506 89
= 17 0
imp 1508 89
imp 1482 89
= 25 51
imp 1511 89
all 1512
imp 1513 89
= 17 1
imp 337 1515
imp 121 1516
spec 214 5 1443
spec 1517 51 1518
= 217 17
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1399 89
= 8 51
imp 1526 89
all 1527
imp 1528 89
imp 1525 1529
spec 896 51 1443
spec 1530 5 1531
= 722 112
imp 1533 89
all 1534
imp 1535 89
spec 181 17 1443
= 722 5
imp 1538 89
all 1539
imp 1540 89
= 619 17
imp 1542 89
all 1543
imp 1544 89
= 619 5
imp 1546 89
all 1547
imp 1548 89
imp 108 1549
imp 1545 1550
+ 620 1
= 1552 17
imp 1553 89
all 1554
imp 1555 89
= 1552 5
imp 1557 89
all 1558
imp 1559 89
imp 108 1560
imp 1556 1561
all 1562
spec 125 168 1443
spec 1563 1 1564
spec 1551 17 1565
imp 1253 830
all 1567
all 1568
= 1552 1258
imp 1570 89
all 1571
imp 1572 89
+ 1263 252
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 89
imp 1569 1582
imp 1583 89
imp 1584 89
imp 232 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 217 112
imp 1594 89
all 1595
imp 1596 89
= 217 127
imp 1598 89
all 1599
imp 1600 89
imp 1253 1005
all 1602
all 1603
+ 846 1
= 1605 1258
imp 1606 89
all 1607
imp 1608 89
+ 1263 569
= 17 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1609 1615
imp 1616 89
imp 1617 89
imp 1604 1618
imp 1619 89
imp 1620 89
imp 232 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1035 1549
imp 1629 1630
imp 1597 1631
imp 1601 1632
imp 1253 1106
all 1634
all 1635
= 619 1258
imp 1637 89
all 1638
imp 1639 89
+ 1263 127
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 1648 89
imp 1636 1649
imp 1650 89
imp 1651 89
imp 232 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
= 722 1176
imp 1661 89
all 1662
imp 1663 89
+ 1181 112
= 17 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
imp 1672 89
imp 1174 1673
imp 1674 89
imp 1675 89
imp 232 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 186
imp 1660 1685
imp 1601 1686
imp 1240 1687
all 1688
= 217 569
imp 1690 89
all 1691
imp 1692 89
v n10
* 5 1694
s 1695
+ 1696 1
= 1697 258
imp 1698 89
all 1699
imp 1700 89
+ 263 1695
= 127 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 251 1709
imp 1253 1710
all 1711
all 1712
imp 1713 1649
imp 1714 89
imp 1715 89
imp 232 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 989 1710
all 1725
all 1726
imp 1727 1024
imp 1728 89
imp 1729 89
imp 232 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 186
imp 1724 1739
imp 1597 1740
imp 1693 1741
all 1742
all 1743
= 217 576
imp 1745 89
all 1746
imp 1747 89
v n11
* 5 1749
s 1750
+ 1751 1
= 1752 258
imp 1753 89
all 1754
imp 1755 89
+ 263 1750
= 127 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 251 1764
imp 1171 1765
all 1766
all 1767
imp 1768 1190
imp 1769 89
imp 1770 89
imp 232 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 989 1765
all 1780
all 1781
imp 1782 1024
imp 1783 89
imp 1784 89
imp 232 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 186
imp 1779 1794
imp 901 1795
imp 1748 1796
all 1797
all 1798
all 1799
spec 1248 17 1443
spec 1800 51 1801
spec 1744 5 1802
spec 1689 17 1803
spec 1633 1 1804
= 51 17
imp 1806 89
= 51 1
imp 1808 89
imp 1809 1399
imp 302 1810
spec 210 51 1443
spec 1811 17 1812
= 0 17
imp 1814 89
= 2 112
imp 1816 89
all 1817
imp 1818 89
= 0 1
imp 1820 89
imp 1821 302
imp 97 1822
spec 210 0 1443
spec 1823 17 1824
spec 97 17 1443
mp 1819 1825 1826
refl 0
law 1828
subst 191 0 17 1443 1829
mp 1508 1443 1830
intro 1831
mp 1815 1827 1832
mp 550 1813 1833
refl 51
law 1835
subst 958 51 17 1443 1836
mp 1482 1443 1837
intro 1838
mp 1807 1834 1839
mp 1597 1805 1840
mp 1523 1841 1443
spec 1283 17 1443
mp 1593 1842 1843
mp 845 1844 1443
mp 1541 1566 1845
= 1 17
spec 110 1 1443
spec 109 17 1848
= 1 112
= 311 5
imp 1851 89
all 1852
imp 1853 89
mp 1403 1443 1443
intro 1855
intro 1856
mp 1405 1443 1857
intro 1858
dne 1859
spec 1402 17 1860
* 127 1
= 1862 5
imp 1863 89
all 1864
imp 1865 89
imp 1035 1866
imp 1629 1867
imp 550 1868
imp 1684 1056
imp 1660 1870
imp 417 1871
all 1872
imp 1738 1056
imp 1724 1874
imp 550 1875
all 1876
all 1877
imp 1793 1056
imp 1779 1879
imp 132 1880
all 1881
all 1882
all 1883
spec 1222 17 1443
spec 1884 51 1885
spec 1878 5 1886
spec 1873 17 1887
spec 1869 1 1888
= 0 5
imp 1890 89
= 2 17
imp 1892 89
all 1893
imp 1894 89
spec 1823 5 1824
spec 97 5 1443
mp 1895 1896 1897
subst 191 0 5 1443 1829
mp 1506 1443 1899
intro 1900
mp 1891 1898 1901
mp 298 1889 1902
mp 1593 1903 1843
mp 845 1904 1443
mp 1854 1861 1905
imp 1399 1809
spec 189 51 1443
spec 1907 17 1908
mp 1597 1909 1840
refl 17
law 1911
subst 1850 17 51 1443 1912
mp 1806 1910 1913
intro 1914
mp 1510 1906 1915
subst 1850 17 1 1916 1912
mp 1847 1849 1917
mp 337 1846 1918
mp 1536 1537 1919
intro 1920
mp 1524 1532 1921
mp 1514 1519 1922
mp 298 1923 1902
mp 1407 1443 1924
intro 1925
= 217 723
imp 1927 89
all 1928
imp 1929 89
+ 728 51
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 833 1939
imp 1940 89
imp 1941 89
imp 232 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1684 104
imp 1201 1951
all 1952
imp 1727 1073
imp 1954 89
imp 1955 89
imp 232 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1738 104
imp 1964 1965
all 1966
all 1967
spec 1089 17 1443
spec 1968 5 1969
spec 1953 1 1970
spec 1086 51 1971
mp 845 1972 1443
imp 989 272
all 1974
all 1975
= 217 1010
imp 1977 89
all 1978
imp 1979 89
+ 1015 51
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
imp 1976 1989
imp 1990 89
imp 1991 89
imp 232 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
spec 1346 5 1443
subst 2000 51 17 1913 2001
mp 1950 1973 2002
subst 1406 1 51 2003 1443
mp 1299 1443 2004
intro 2005
dne 2006
mp 1407 1443 2007
intro 2008
mp 1510 1926 2009
intro 2010
dne 2011
mp 1407 1443 2012
intro 2013
= 17 193
imp 2015 89
all 2016
spec 395 5 1443
mp 298 2018 1902
= 169 620
imp 2020 89
all 2021
imp 2022 89
imp 2023 1378
all 2024
all 2025
s 356
* 2027 5
s 2028
= 619 2029
imp 2030 89
all 2031
imp 2032 89
* 1 2029
+ 2034 127
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2033 2040
imp 2041 89
imp 2042 89
imp 2026 2043
imp 2044 89
imp 2045 89
imp 232 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
spec 1394 1 1443
spec 1393 5 2055
imp 850 272
all 2057
all 2058
= 1552 859
imp 2060 89
all 2061
imp 2062 89
+ 864 252
= 17 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2063 2069
imp 2070 89
imp 2071 89
imp 2059 2072
imp 2073 89
imp 2074 89
imp 232 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 568 1106
all 2084
all 2085
= 1552 1321
imp 2087 89
all 2088
imp 2089 89
+ 1326 252
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 2098 89
imp 2086 2099
imp 2100 89
imp 2101 89
imp 232 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
subst 2110 17 193 1443 1443
subst 2083 112 0 1443 2111
mp 2054 2056 2112
subst 1406 5 0 2113 1443
mp 1361 1443 2114
mp 89 1443 2115
intro 2116
gen 2117
mp 2017 2019 2118
intro 2119
dne 2120
intro 2121
dne 2122
mp 1407 1443 2123
intro 2124
mp 1509 2014 2125
intro 2126
dne 2127
mp 1407 1443 2128
intro 2129
imp 236 830
all 2131
all 2132
imp 2133 946
imp 2134 89
imp 2135 89
imp 232 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 236 1005
all 2145
all 2146
imp 2147 946
imp 2148 89
imp 2149 89
imp 232 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 958
spec 960 17 1443
spec 2159 1 2160
imp 568 1005
all 2162
all 2163
= 619 1321
imp 2165 89
all 2166
imp 2167 89
+ 1326 127
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 89
imp 2164 2177
imp 2178 89
imp 2179 89
imp 232 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
subst 2188 5 0 1443 1443
mp 2144 2161 2189
subst 1406 1 51 2190 1443
mp 1299 1443 2191
intro 2192
dne 2193
mp 1407 1443 2194
intro 2195
mp 1507 2130 2196
intro 2197
dne 2198
intro 2199
intro 2200
gen 2201
gen 2202
gen 2203
mp 1412 1505 2204
intro 2205
imp 989 1378
all 2207
all 2208
imp 2209 1024
imp 2210 89
imp 2211 89
imp 232 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
* 1 0
= 5 2221
imp 2222 89
imp 2220 2223
imp 2224 89
imp 2225 89
all 2226
s 576
= 169 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 1378
all 2233
all 2234
s 620
* 2236 5
s 2237
= 722 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 112
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2235 2252
imp 2253 89
imp 2254 89
imp 232 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 1171 1378
all 2264
all 2265
imp 2266 1673
imp 2267 89
imp 2268 89
imp 232 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 2223
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2263 2282
imp 2227 89
imp 1392 2284
all 2285
spec 1046 0 1443
spec 2286 5 2287
spec 2283 1 2288
mp 1392 2289 1443
mul0 1
law 2291
subst 1515 2221 0 2292 1443
intro 2293
mp 2222 1443 1443
intro 2295
intro 2296
mp 2224 1443 2297
intro 2298
dne 2299
mp 2222 2294 2300
intro 2301
mp 2220 1443 1443
intro 2303
intro 2304
mp 2224 1443 2305
intro 2306
dne 2307
mp 2220 2302 2308
intro 2309
mp 2225 2310 1443
mp 1506 1443 2311
intro 2312
gen 2313
mp 2227 2290 2314
intro 2315
dne 2316
intro 2317
gen 2318
gen 2319
mp 1395 2206 2320
intro 2321
= 2 51
imp 2323 89
all 2324
imp 2325 89
imp 97 1399
imp 1351 2327
imp 108 1399
imp 1523 2329
all 2330
spec 125 216 1443
spec 2331 0 2332
spec 2328 51 2333
mp 1351 1443 1443
intro 2335
intro 2336
mp 1360 1443 2337
intro 2338
dne 2339
mp 1351 2334 2340
spec 97 51 1443
mp 2326 2341 2342
mp 1288 1456 2343
intro 2344
mp 1362 2322 2345
intro 2346
imp 2023 1316
all 2348
all 2349
= 217 2029
imp 2351 89
all 2352
imp 2353 89
+ 2034 51
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2362 89
imp 2350 2363
imp 2364 89
imp 2365 89
imp 232 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 1346 2374
all 2375
imp 236 1316
all 2377
all 2378
imp 2379 276
imp 2380 89
imp 2381 89
imp 232 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
ind 1346
spec 287 51 1443
mp 2390 2391 2392
imp 850 1316
all 2394
all 2395
imp 2396 974
imp 2397 89
imp 2398 89
imp 232 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
* 51 51
spec 56 51 1443
imp 740 1316
all 2410
all 2411
imp 2412 834
imp 2413 89
imp 2414 89
imp 232 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
* 112 51
s 2424
+ 2425 1
= 2426 859
imp 2427 89
all 2428
imp 2429 89
+ 864 2424
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
imp 2396 2439
imp 2440 89
imp 2441 89
imp 232 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2423 2450
all 2451
spec 887 51 1443
spec 2452 1 2453
spec 2451 51 2454
mp 1346 2455 1443
subst 2407 2408 51 2409 2456
intro 2457
gen 2458
mp 2376 2393 2459
mp 1347 2347 2460
intro 2461
mp 1288 1443 1443
intro 2463
intro 2464
mp 1298 1443 2465
intro 2466
dne 2467
mp 1288 1456 2468
intro 2469
mp 1300 2462 2470
intro 2471
imp 1253 930
all 2473
all 2474
imp 2475 1272
imp 2476 89
imp 2477 89
imp 232 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
spec 56 1 1443
* 112 127
s 2488
+ 2489 1
= 2490 1258
imp 2491 89
all 2492
imp 2493 89
+ 1263 2488
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2501 89
imp 2502 89
imp 2475 2503
imp 2504 89
imp 2505 89
imp 232 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 957 2514
spec 887 1 1443
spec 886 0 2516
spec 2515 51 2517
spec 287 1 1443
mp 287 2518 2519
subst 2486 55 1 2487 2520
gen 2521
mp 1284 2472 2522
intro 2523
* 17 252
+ 2525 1
= 2526 5
imp 2527 89
all 2528
imp 2529 89
= 169 2525
imp 2531 89
all 2532
imp 2533 89
* 112 569
= 722 2535
imp 2536 89
all 2537
imp 2538 89
+ 2535 1
= 2540 5
imp 2541 89
all 2542
imp 2543 89
imp 2544 1541
imp 2539 2545
all 1551
* 5 127
spec 125 6 1443
spec 2547 2548 2549
spec 2546 1 2550
* 51 17
s 2552
+ 2553 1
= 2554 2525
imp 2555 89
all 2556
imp 2557 89
= 169 2553
imp 2559 89
all 2560
imp 2561 89
* 51 112
s 2563
= 722 2564
imp 2565 89
all 2566
imp 2567 89
+ 2564 1
= 2569 5
imp 2570 89
all 2571
imp 2572 89
imp 2573 1541
imp 2568 2574
spec 2547 219 2549
spec 2575 2548 2576
= 6 219
= 168 1
imp 2579 1541
spec 110 6 1443
spec 2580 219 2581
+ 51 5
= 1 2553
= 2553 1
+ 5 51
= 25 42
spec 15 5 1443
spec 2587 51 2588
+ 17 51
= 1 2590
= 2590 1
+ 5 0
s 2593
+ 17 0
s 2595
= 2596 193
add0 5
law 2598
refl 2594
law 2600
subst 2597 2593 5 2599 2601
addS 5 0
law 2603
subst 2592 2594 6 2602 2604
refl 2586
law 2606
subst 2591 2586 6 2605 2607
= 2553 193
spec 56 5 1443
refl 219
law 2611
subst 2609 218 5 2610 2612
subst 2585 6 2586 2608 2613
subst 2585 2586 2583 2589 2614
subst 2584 219 2583 2615 2612
subst 2579 2586 2583 2589 2608
subst 2579 2583 219 2616 2617
mp 2578 2582 2618
mp 2562 2577 2619
* 252 17
+ 2621 1
= 2622 2525
imp 2623 89
all 2624
imp 2625 89
= 2554 2621
imp 2627 89
all 2628
imp 2629 89
* 569 112
= 2569 2631
imp 2632 89
all 2633
imp 2634 89
+ 2631 1
= 2636 5
imp 2637 89
all 2638
imp 2639 89
imp 2640 2573
imp 2635 2641
* 51 127
s 2643
+ 2644 1
= 2645 17
imp 2646 89
all 2647
imp 2648 89
= 2645 5
imp 2650 89
all 2651
imp 2652 89
imp 108 2653
imp 2649 2654
all 2655
* 127 5
spec 125 219 1443
spec 2656 2657 2658
spec 2642 2548 2659
= 25 17
imp 2661 89
all 2662
imp 2663 89
* 569 5
= 2569 2665
imp 2666 89
all 2667
imp 2668 89
imp 121 2669
imp 550 2670
imp 1693 2671
* 576 5
= 2554 2673
imp 2674 89
all 2675
imp 2676 89
imp 108 2677
imp 298 2678
imp 1748 2679
all 2680
= 2554 148
imp 2682 89
all 2683
imp 2684 89
imp 108 2685
imp 298 2686
imp 1597 2687
all 2688
all 2689
spec 913 51 1443
spec 2690 127 2691
spec 2681 5 2692
spec 2672 5 2693
mp 1240 2694 1443
= 169 780
imp 2696 89
all 2697
imp 2698 89
imp 2699 1710
all 2700
all 2701
* 2228 5
s 2703
= 722 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 112
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2702 2718
imp 2719 89
imp 2720 89
imp 232 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 302
imp 740 1765
all 2731
all 2732
imp 2733 834
imp 2734 89
imp 2735 89
imp 232 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 302
all 2745
spec 1051 127 1443
= 289 216
imp 2748 89
all 2749
imp 2750 89
imp 1399 302
imp 2751 2752
imp 108 302
imp 298 2754
all 2755
spec 125 51 1443
spec 2756 216 2757
spec 2753 127 2758
spec 102 51 1443
mp 2751 2759 2760
mp 1240 2761 1443
mp 1227 2747 2762
spec 2746 112 2763
spec 2730 5 2764
mp 1201 2765 1443
mp 298 2695 2766
spec 92 5 1443
mp 2664 2767 2768
mp 2630 2660 2769
= 2657 2548
= 2621 1
imp 2772 2640
spec 110 2657 1443
spec 2773 2548 2774
* 252 1
* 1 252
= 2776 2777
spec 66 127 1443
spec 2778 5 2779
mp 2771 2775 2780
mp 2626 2770 2781
mp 2558 2620 2782
mp 2534 2551 2783
s 747
= 169 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 1106
all 2790
all 2791
* 127 576
s 2793
+ 2794 1
s 846
* 2796 5
s 2797
= 2795 2798
imp 2799 89
all 2800
imp 2801 89
* 1 2798
+ 2803 2793
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2802 2809
imp 2810 89
imp 2811 89
imp 2792 2812
imp 2813 89
imp 2814 89
imp 232 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 289 569
imp 2824 89
all 2825
imp 2826 89
= 1552 127
imp 2828 89
all 2829
imp 2830 89
s 780
= 169 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 1710
all 2837
all 2838
* 252 747
s 2840
+ 2841 1
s 2228
* 2843 5
s 2844
= 2842 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 2840
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
imp 2858 89
imp 2839 2859
imp 2860 89
imp 2861 89
imp 232 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 1171 1710
all 2871
all 2872
imp 2873 1673
imp 2874 89
imp 2875 89
imp 232 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 2544
imp 2870 2885
imp 2831 2886
imp 2827 2887
= 289 576
imp 2889 89
all 2890
imp 2891 89
= 1605 252
imp 2893 89
all 2894
imp 2895 89
s 1694
= 169 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 1765
all 2902
all 2903
s 2785
* 2905 5
s 2906
= 619 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 127
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 89
imp 2904 2921
imp 2922 89
imp 2923 89
imp 232 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2699 1765
all 2933
all 2934
imp 2935 2718
imp 2936 89
imp 2937 89
imp 232 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 108
imp 2932 2947
imp 2896 2948
imp 2892 2949
all 2950
= 289 747
imp 2952 89
all 2953
imp 2954 89
+ 2228 1
= 2956 112
imp 2957 89
all 2958
imp 2959 89
s 1749
= 169 2961
imp 2962 89
all 2963
imp 2964 89
v n12
* 5 2966
s 2967
+ 2968 1
= 2969 258
imp 2970 89
all 2971
imp 2972 89
+ 263 2967
= 127 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2973 2979
imp 2980 89
imp 251 2981
imp 2965 2982
all 2983
all 2984
s 2832
* 2986 5
s 2987
= 619 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 127
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2985 3002
imp 3003 89
imp 3004 89
imp 232 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 989 2982
all 3014
all 3015
imp 3016 1024
imp 3017 89
imp 3018 89
imp 232 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 108
imp 3013 3028
imp 2960 3029
imp 2955 3030
all 3031
all 3032
= 289 780
imp 3034 89
all 3035
imp 3036 89
v n13
* 5 3038
s 3039
+ 3040 1
= 3041 258
imp 3042 89
all 3043
imp 3044 89
+ 263 3039
= 127 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 251 3053
imp 1171 3054
all 3055
all 3056
imp 3057 1190
imp 3058 89
imp 3059 89
imp 232 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 989 3054
all 3069
all 3070
imp 3071 1024
imp 3072 89
imp 3073 89
imp 232 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 108
imp 3068 3083
imp 132 3084
imp 3037 3085
all 3086
all 3087
all 3088
spec 1235 127 1443
spec 3089 356 3090
spec 3033 17 3091
spec 2951 2548 3092
spec 2888 1 3093
mp 1227 3094 2762
mp 901 3095 1443
* 112 747
s 3097
+ 3098 1
= 3099 2845
imp 3100 89
all 3101
imp 3102 89
+ 2850 3097
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 2839 3112
imp 3113 89
imp 3114 89
imp 232 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 2729 3123
imp 850 1765
all 3125
all 3126
* 112 780
s 3128
+ 3129 1
= 3130 859
imp 3131 89
all 3132
imp 3133 89
+ 864 3128
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 3127 3143
imp 3144 89
imp 3145 89
imp 232 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 2744 3154
all 3155
spec 887 127 1443
spec 3156 112 3157
spec 3124 5 3158
mp 1201 3159 1443
mp 2823 3096 3160
mp 1215 3161 1443
mp 2530 2784 3162
intro 3163
intro 3164
intro 3165
intro 3166
gen 3167
gen 3168
gen 3169
gen 3170
gen 3171
mp 1249 2524 3172
intro 3173
imp 192 121
imp 1854 3175
spec 1059 5 1443
spec 3176 1 3177
+ 252 1
= 3179 127
imp 3180 89
all 3181
imp 3182 89
= 1552 2704
imp 3184 89
all 3185
imp 3186 89
+ 2709 252
= 17 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
imp 3195 89
imp 2702 3196
imp 3197 89
imp 3198 89
imp 232 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 2884 1854
imp 3207 3208
imp 3183 3209
+ 569 1
= 3211 252
imp 3212 89
all 3213
imp 3214 89
= 169 1694
imp 3216 89
all 3217
imp 3218 89
imp 3219 1765
all 3220
all 3221
* 2785 5
s 3223
= 619 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 127
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 3222 3238
imp 3239 89
imp 3240 89
imp 232 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 2946 1056
imp 3249 3250
imp 3215 3251
all 3252
+ 576 1
= 3254 112
imp 3255 89
all 3256
imp 3257 89
= 169 1749
imp 3259 89
all 3260
imp 3261 89
imp 3262 2982
all 3263
all 3264
* 2832 5
s 3266
= 619 3267
imp 3268 89
all 3269
imp 3270 89
* 1 3267
+ 3272 127
= 17 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3271 3278
imp 3279 89
imp 3280 89
imp 3265 3281
imp 3282 89
imp 3283 89
imp 232 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3027 1056
imp 3292 3293
imp 3258 3294
all 3295
all 3296
imp 3082 1056
imp 3068 3298
imp 132 3299
all 3300
all 3301
all 3302
spec 1222 127 1443
spec 3303 112 3304
spec 3297 17 3305
spec 3253 5 3306
spec 3210 1 3307
mp 132 3308 1443
mp 1201 3309 1443
mp 1215 3310 1443
mp 1056 3178 3311
imp 302 1821
spec 189 0 1443
spec 3313 1 3314
imp 2884 302
mp 1227 2747 1443
spec 2746 17 3317
spec 3316 1 3318
mp 1215 3319 1443
mp 302 3315 3320
refl 1
law 3322
subst 1400 1 0 1443 3323
mp 1820 3321 3324
intro 3325
mp 192 3312 3326
intro 3327
intro 3328
intro 3329
intro 3330
gen 3331
gen 3332
gen 3333
gen 3334
gen 3335
mp 1236 3174 3336
intro 3337
imp 2744 89
all 3339
imp 740 2982
all 3341
all 3342
imp 3343 834
imp 3344 89
imp 3345 89
imp 232 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
spec 892 252 1443
spec 3357 1 3358
= 1862 112
imp 3360 89
all 3361
imp 3362 89
= 2776 5
imp 3364 89
all 3365
imp 3366 89
imp 2935 3196
imp 3368 89
imp 3369 89
imp 232 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
s 2631
+ 3379 1
= 3380 2704
imp 3381 89
all 3382
imp 3383 89
+ 2709 2631
= 17 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3384 3390
imp 3391 89
imp 3392 89
imp 2935 3393
imp 3394 89
imp 3395 89
imp 232 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3219 2982
all 3405
all 3406
* 576 127
s 3408
+ 3409 1
= 3410 3224
imp 3411 89
all 3412
imp 3413 89
+ 3229 3408
= 17 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 3422 89
imp 3407 3423
imp 3424 89
imp 3425 89
imp 232 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
= 722 3224
imp 3435 89
all 3436
imp 3437 89
+ 3229 112
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 89
imp 3407 3447
imp 3448 89
imp 3449 89
imp 232 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 2657 1
imp 3458 3459
imp 3434 3460
imp 3262 3054
all 3462
all 3463
imp 3464 3281
imp 3465 89
imp 3466 89
imp 232 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
= 722 3267
imp 3476 89
all 3477
imp 3478 89
+ 3272 112
= 17 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3479 3485
imp 3486 89
imp 3487 89
imp 3464 3488
imp 3489 89
imp 3490 89
imp 232 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 104
imp 3475 3500
all 3501
v n14
* 5 3503
s 3504
+ 3505 1
= 3506 258
imp 3507 89
all 3508
imp 3509 89
+ 263 3504
= 127 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 251 3518
imp 989 3519
all 3520
all 3521
imp 3522 1073
imp 3523 89
imp 3524 89
imp 232 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3522 1024
imp 3534 89
imp 3535 89
imp 232 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 104
imp 3533 3545
all 3546
all 3547
spec 1089 569 1443
spec 3548 127 3549
spec 3502 311 3550
spec 3461 17 3551
imp 568 2982
all 3553
all 3554
= 3410 1321
imp 3556 89
all 3557
imp 3558 89
+ 1326 3408
= 17 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3559 3565
imp 3566 89
imp 3567 89
imp 3555 3568
imp 3569 89
imp 3570 89
imp 232 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
+ 1749 576
= 169 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 2982
all 3585
all 3586
* 576 112
s 3588
+ 3589 1
+ 780 252
s 3591
* 3592 5
s 3593
= 3590 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 3588
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 89
imp 3587 3608
imp 3609 89
imp 3610 89
imp 232 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3027 3619
imp 740 3054
all 3621
all 3622
imp 3623 834
imp 3624 89
imp 3625 89
imp 232 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
+ 2966 569
= 169 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 3054
all 3640
all 3641
* 747 112
s 3643
+ 3644 1
+ 1694 127
s 3646
* 3647 5
s 3648
= 3645 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 3643
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 3642 3663
imp 3664 89
imp 3665 89
imp 232 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3634 3674
all 3675
= 1605 3224
imp 3677 89
all 3678
imp 3679 89
+ 3229 569
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3688 89
imp 3222 3689
imp 3690 89
imp 3691 89
imp 232 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3265 3488
imp 3701 89
imp 3702 89
imp 232 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 740 3519
all 3712
all 3713
imp 3714 834
imp 3715 89
imp 3716 89
imp 232 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
+ 3038 569
= 169 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 3519
all 3731
all 3732
+ 1749 127
s 3734
* 3735 5
s 3736
= 1131 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 1129
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3733 3751
imp 3752 89
imp 3753 89
imp 232 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3725 3762
all 3763
all 3764
imp 3711 3765
v n15
* 5 3767
s 3768
+ 3769 1
= 3770 258
imp 3771 89
all 3772
imp 3773 89
+ 263 3768
= 127 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 251 3782
imp 740 3783
all 3784
all 3785
imp 3786 834
imp 3787 89
imp 3788 89
imp 232 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 1125 3783
all 3798
all 3799
imp 3800 1149
imp 3801 89
imp 3802 89
imp 232 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3797 3811
all 3812
all 3813
imp 3634 3814
all 3815
spec 1166 569 1443
spec 3816 252 3817
spec 3766 112 3818
mp 3700 3819 1443
spec 3676 5 3820
spec 3620 1 3821
mp 2744 3822 1443
subst 3579 532 127 1443 3823
mp 3404 3552 3824
mp 3378 3825 1443
= 311 311
= 1862 2657
imp 3828 89
spec 3829 1 1443
refl 311
law 3831
mp 3827 3830 3832
intro 3833
subst 3367 311 17 3826 3834
mp 3363 1443 3835
intro 3836
gen 3837
mp 3340 3359 3838
intro 3839
dne 3840
mp 315 1443 3841
intro 3842
gen 3843
mp 131 1443 3844
intro 3845
dne 3846
intro 3847
intro 3848
intro 3849
gen 3850
gen 3851
gen 3852
gen 3853
gen 3854
mp 1223 3338 3855
intro 3856
imp 850 1106
all 3858
all 3859
imp 3860 974
imp 3861 89
imp 3862 89
imp 232 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
+ 747 846
= 169 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 1106
all 3877
all 3878
+ 569 618
s 3880
* 3881 5
s 3882
= 1131 3883
imp 3884 89
all 3885
imp 3886 89
* 1 3883
+ 3888 1129
= 17 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
imp 3896 89
imp 3879 3897
imp 3898 89
imp 3899 89
imp 232 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3871 3908
all 3909
imp 1162 3910
all 3911
+ 576 0
= 169 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 1005
all 3918
all 3919
* 127 112
s 3921
+ 3922 1
+ 252 0
s 3924
* 3925 5
s 3926
= 3923 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 3921
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
imp 3940 89
imp 3920 3941
imp 3942 89
imp 3943 89
imp 232 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 2158 3952
all 3953
ind 1162
+ 747 0
= 169 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 1106
all 3961
all 3962
+ 569 0
s 3964
* 3965 5
s 3966
= 722 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 112
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3963 3981
imp 3982 89
imp 3983 89
imp 232 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
= 1 69
= 70 17
imp 236 1106
all 3995
all 3996
imp 3997 946
imp 3998 89
imp 3999 89
imp 232 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 958
spec 960 112 1443
spec 4009 1 4010
mp 2158 4011 1443
subst 1400 1 51 4012 3323
spec 53 5 1443
subst 3994 51 1 4013 4014
refl 59
law 4016
subst 3993 59 5 4015 4017
+ 112 0
= 1 4019
add0 17
law 4021
refl 2595
law 4023
subst 4020 2595 17 4022 4024
subst 2110 17 2595 4025 1443
subst 3992 5 59 4018 4026
intro 4027
gen 4028
mp 3954 3955 4029
= 5 2777
imp 4031 89
imp 1738 4032
imp 4033 89
imp 4034 89
all 4035
imp 2232 1710
all 4037
all 4038
imp 4039 2252
imp 4040 89
imp 4041 89
imp 232 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 1768 1673
imp 4051 89
imp 4052 89
imp 232 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
* 1 569
= 5 4062
imp 4063 89
imp 4061 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4050 4069
imp 3127 974
imp 4071 89
imp 4072 89
imp 232 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
* 1 576
= 5 4082
imp 4083 89
imp 3027 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4081 4089
all 4090
spec 1046 127 1443
spec 4091 5 4092
spec 4070 1 4093
mp 3871 4094 1443
+ 780 2228
= 169 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 1710
all 4101
all 4102
* 569 127
s 4104
+ 4105 1
+ 576 620
s 4107
* 4108 5
s 4109
= 4106 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 4104
= 17 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
imp 4123 89
imp 4103 4124
imp 4125 89
imp 4126 89
imp 232 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
+ 1694 2785
= 169 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 1765
all 4141
all 4142
s 3872
* 4144 5
s 4145
= 722 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 112
= 17 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
imp 4159 89
imp 4143 4160
imp 4161 89
imp 4162 89
imp 232 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
* 311 252
* 2657 569
= 4173 1
* 112 2777
* 127 915
= 4176 1862
refl 5
law 4178
subst 1847 5 2777 1443 4179
refl 4175
law 4181
subst 4177 2777 5 4180 4182
* 1 854
= 1 4176
= 4176 1
* 1036 252
* 2548 1
* 5 1862
= 4188 4189
spec 86 1 1443
spec 85 112 4191
spec 4190 252 4192
= 4173 4062
* 1 127
= 1862 4195
spec 66 112 1443
spec 4196 1 4197
refl 4172
law 4199
subst 4194 311 1036 4198 4200
= 1 4173
* 2657 1
* 127 59
= 4203 4204
* 252 5
* 4206 1
* 252 59
= 4207 4208
all 4209
spec 86 112 1443
spec 4210 1 4211
spec 4205 252 4212
subst 4202 4172 4175 4213 4200
subst 4186 4172 4187 4201 4214
subst 4186 4187 4184 4193 4215
subst 4185 4175 4184 4216 4182
subst 4174 4187 4184 4193 4201
subst 4174 4184 4175 4217 4218
subst 4174 4175 148 4183 4219
imp 568 1765
all 4221
all 4222
* 3408 780
s 4224
+ 4225 1
= 4226 1321
imp 4227 89
all 4228
imp 4229 89
+ 1326 4224
= 17 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 4238 89
imp 4223 4239
imp 4240 89
imp 4241 89
imp 232 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
s 133
+ 127 168
+ 252 112
s 4253
= 4254 1
+ 17 127
+ 51 4256
+ 252 356
= 1 4258
= 4258 1
+ 51 17
+ 127 4261
+ 51 112
+ 252 4263
= 4264 1
+ 51 133
+ 51 4253
= 4267 289
+ 1 252
= 3179 4269
spec 15 127 1443
spec 4270 17 4271
refl 4266
law 4273
subst 4268 133 4256 4272 4274
+ 252 289
+ 51 3179
= 4276 4277
+ 569 8
+ 5 3211
= 4279 4280
all 4281
spec 34 127 1443
spec 4282 51 4283
spec 4278 17 4284
subst 4265 4266 4257 4275 4285
= 4258 3179
= 356 1
+ 1 112
= 113 4289
spec 15 17 1443
spec 4290 51 4291
+ 112 51
= 1 4293
= 4293 1
s 4019
= 4296 193
refl 2596
law 4298
subst 4297 2595 17 4022 4299
addS 17 0
law 4301
subst 4295 2596 168 4300 4302
refl 2590
law 4304
subst 4294 2590 168 4303 4305
subst 4288 2590 4261 4292 4306
refl 4252
law 4308
subst 4287 168 4261 4307 4309
subst 4260 4262 4257 4286 4310
subst 4259 4252 4257 4311 4309
+ 4256 51
+ 112 252
+ 4314 51
= 4315 1
+ 51 127
+ 17 4317
+ 112 289
+ 51 113
= 4319 4320
+ 127 8
+ 5 128
= 4322 4323
all 4324
spec 34 17 1443
spec 4325 51 4326
spec 4321 127 4327
+ 127 51
+ 17 4329
+ 252 51
+ 112 4331
= 4332 113
spec 4270 51 4271
refl 4330
law 4335
subst 4333 4329 4317 4334 4336
+ 4314 1
+ 112 3179
= 4338 4339
+ 127 5
+ 4341 1
= 4342 4322
all 4343
spec 23 17 1443
spec 4344 127 4345
spec 4340 51 4346
subst 4316 4330 4318 4337 4347
subst 4316 4318 4257 4328 4348
s 4256
= 1 4315
+ 4256 0
s 4352
+ 4314 0
s 4354
= 4355 193
add0 4256
law 4357
refl 4353
law 4359
subst 4356 4352 4256 4358 4360
addS 4256 0
law 4362
subst 4316 4353 4350 4361 4363
refl 4313
law 4365
subst 4351 4313 4350 4364 4366
= 4254 193
refl 4251
law 4369
subst 4368 133 4256 4272 4370
subst 4255 4350 4313 4367 4371
subst 4255 4313 4257 4349 4372
subst 4255 4257 4252 4312 4373
+ 780 576
= 169 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 1710
all 4380
all 4381
+ 576 252
s 4383
* 4384 5
s 4385
= 3380 4386
imp 4387 89
all 4388
imp 4389 89
* 1 4386
+ 4391 2631
= 17 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4390 4397
imp 4398 89
imp 4399 89
imp 4382 4400
imp 4401 89
imp 4402 89
imp 232 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
+ 1694 747
= 169 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 1765
all 4417
all 4418
s 1121
* 4420 5
s 4421
= 722 4422
imp 4423 89
all 4424
imp 4425 89
* 1 4422
+ 4427 112
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4426 4433
imp 4434 89
imp 4435 89
imp 4419 4436
imp 4437 89
imp 4438 89
imp 232 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
s 4412
= 169 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 1765
all 4453
all 4454
s 4420
* 4456 5
s 4457
= 3130 4458
imp 4459 89
all 4460
imp 4461 89
* 1 4458
+ 4463 3128
= 17 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4462 4469
imp 4470 89
imp 4471 89
imp 4455 4472
imp 4473 89
imp 4474 89
imp 232 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4447 4483
imp 850 2982
all 4485
all 4486
* 112 1694
s 4488
+ 4489 1
= 4490 859
imp 4491 89
all 4492
imp 4493 89
+ 864 4488
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 4487 4503
imp 4504 89
imp 4505 89
imp 232 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 3354 4514
all 4515
spec 887 252 1443
spec 4516 133 4517
spec 4484 311 4518
= 3590 4422
imp 4520 89
all 4521
imp 4522 89
+ 4427 3588
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4523 4529
imp 4530 89
imp 4531 89
imp 4419 4532
imp 4533 89
imp 4534 89
imp 232 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4061 4543
spec 4544 1 1443
mp 1738 4545 1443
mp 4411 4519 4546
subst 4250 4251 4252 4374 4547
subst 4171 4172 148 4220 4548
intro 4549
mp 4031 1443 1443
intro 4551
intro 4552
mp 4033 1443 4553
intro 4554
dne 4555
mp 4031 4550 4556
intro 4557
mp 1738 1443 1443
intro 4559
intro 4560
mp 4033 1443 4561
intro 4562
dne 4563
mp 1738 4558 4564
intro 4565
mp 4034 4566 1443
mp 4135 1443 4567
intro 4568
gen 4569
mp 4036 4095 4570
intro 4571
dne 4572
intro 4573
gen 4574
intro 4575
gen 4576
mp 3912 4030 4577
intro 4578
gen 4579
gen 4580
gen 4581
mp 1167 3857 4582
intro 4583
imp 2232 1005
all 4585
all 4586
= 619 2238
imp 4588 89
all 4589
imp 4590 89
+ 2243 127
= 17 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4591 4597
imp 4598 89
imp 4599 89
imp 4587 4600
imp 4601 89
imp 4602 89
imp 232 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4587 2252
imp 4612 89
imp 4613 89
imp 232 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 104
imp 4611 4623
all 4624
all 4625
imp 1088 4626
all 4627
= 619 219
imp 4629 89
all 4630
imp 4631 89
+ 224 127
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 2133 4641
imp 4642 89
imp 4643 89
imp 232 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 2144 104
imp 4652 4653
all 4654
all 4655
ind 1088
mp 2144 2161 1443
subst 1400 1 51 4658 3323
spec 2159 5 2160
mp 4652 4660 1443
subst 1515 51 1 4659 4661
intro 4662
intro 4663
gen 4664
gen 4665
mp 4656 4657 4666
= 17 4195
imp 4668 89
imp 1684 4669
imp 4670 89
imp 4671 89
all 4672
= 722 2798
imp 4674 89
all 4675
imp 4676 89
+ 2803 112
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
imp 2792 4686
imp 4687 89
imp 4688 89
imp 232 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 2729 4032
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4697 4702
imp 850 1710
all 4704
all 4705
imp 4706 974
imp 4707 89
imp 4708 89
imp 232 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 1793 4064
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4717 4722
all 4723
spec 1046 112 1443
spec 4724 17 4725
spec 4703 5 4726
mp 4611 4727 1443
= 17 2777
imp 4729 89
imp 2729 4730
imp 4731 89
imp 4732 89
all 4733
= 619 2798
imp 4735 89
all 4736
imp 4737 89
+ 2803 127
= 17 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4738 4744
imp 4745 89
imp 4746 89
imp 2792 4747
imp 4748 89
imp 4749 89
imp 232 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
= 722 2845
imp 4759 89
all 4760
imp 4761 89
+ 2850 112
= 17 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4762 4768
imp 4769 89
imp 4770 89
imp 2839 4771
imp 4772 89
imp 4773 89
imp 232 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 3222 3447
imp 4783 89
imp 4784 89
imp 232 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 4064
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4782 4798
spec 4091 112 4092
spec 4799 5 4800
mp 4758 4801 1443
= 112 17
= 127 1
* 17 569
= 4805 1
mp 4729 1443 1443
intro 4807
intro 4808
mp 4731 1443 4809
intro 4810
dne 4811
subst 1850 17 2777 4812 1912
= 4805 4062
= 619 2704
imp 4815 89
all 4816
imp 4817 89
+ 2709 127
= 17 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4818 4824
imp 4825 89
imp 4826 89
imp 2702 4827
imp 4828 89
imp 4829 89
imp 232 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
= 1552 3224
imp 4839 89
all 4840
imp 4841 89
+ 3229 252
= 17 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 89
imp 3222 4851
imp 4852 89
imp 4853 89
imp 232 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4793 1515
imp 4862 4863
imp 3711 104
imp 3292 4865
all 4866
spec 4867 5 1443
spec 4864 1 4868
= 112 253
imp 4870 89
imp 4838 4871
mp 4838 1443 1443
intro 4873
intro 4874
mp 4872 1443 4875
intro 4876
dne 4877
mp 4838 4869 4878
mp 2729 1443 1443
intro 4880
intro 4881
mp 4731 1443 4882
intro 4883
dne 4884
mp 2729 4879 4885
refl 253
law 4887
subst 4814 5 1 4886 4888
subst 4806 2777 17 4813 4889
mp 4870 1443 1443
intro 4891
intro 4892
mp 4872 1443 4893
intro 4894
dne 4895
subst 4804 253 17 4890 4896
mp 4803 1443 4897
intro 4898
gen 4899
mp 4734 4802 4900
intro 4901
dne 4902
mp 37 1443 4903
intro 4904
gen 4905
mp 4673 4728 4906
intro 4907
dne 4908
intro 4909
intro 4910
gen 4911
gen 4912
intro 4913
gen 4914
mp 4628 4667 4915
gen 4916
mp 1090 4584 4917
intro 4918
+ 148 1
= 4920 17
imp 4921 89
all 4922
imp 4923 89
= 113 148
imp 4925 89
all 4926
imp 4927 89
= 128 146
imp 4929 89
all 4930
imp 4931 89
= 147 5
imp 4933 89
all 4934
imp 4935 89
imp 4936 692
imp 4932 4937
= 3179 17
imp 4939 89
all 4940
imp 4941 89
= 3179 5
imp 4943 89
all 4944
imp 4945 89
imp 108 4946
imp 4942 4947
all 4948
spec 125 17 1443
spec 4949 70 4950
spec 4938 5 4951
= 128 2657
imp 4953 89
all 4954
imp 4955 89
imp 302 4956
spec 332 17 1443
spec 4957 1 4958
spec 1823 1 1824
spec 97 1 1443
mp 97 4960 4961
subst 191 0 1 1443 1829
mp 191 1443 4963
intro 4964
mp 1821 4962 4965
mp 302 4959 4966
mp 4928 4952 4967
= 148 1
imp 4969 4936
spec 110 70 1443
spec 4970 5 4971
mp 1053 4972 1443
mp 4924 4968 4973
intro 4974
* 17 0
mul0 17
law 4977
= 148 311
refl 70
law 4980
subst 4979 1 0 1443 4981
subst 4969 4976 0 4978 4982
= 1 148
subst 4984 70 5 1443 4981
subst 1515 70 0 4983 4985
mp 1506 1443 4986
intro 4987
mp 192 4975 4988
mp 117 1443 4989
intro 4990
gen 4991
mp 1055 1443 4992
intro 4993
dne 4994
intro 4995
intro 4996
gen 4997
gen 4998
mp 1060 4919 4999
intro 5000
imp 985 302
all 5002
imp 1049 5003
all 5004
imp 957 302
all 5006
ind 1049
imp 2144 958
spec 960 5 1443
spec 5009 1 5010
mp 957 5011 1443
subst 1400 1 51 5012 3323
spec 92 51 1443
subst 302 51 1 5013 5014
intro 5015
gen 5016
mp 5007 5008 5017
= 5 4195
imp 5019 89
imp 1684 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 4622 5025
imp 4036 89
imp 3871 5027
all 5028
spec 1046 17 1443
spec 5029 5 5030
spec 5026 1 5031
mp 985 5032 1443
mp 1037 1443 1443
intro 5034
intro 5035
mp 1039 1443 5036
intro 5037
dne 5038
subst 1847 5 1036 5039 4179
spec 309 1 1443
spec 308 112 5041
imp 1684 302
spec 5043 1 1443
mp 1035 1443 1443
intro 5045
intro 5046
mp 1039 1443 5047
intro 5048
dne 5049
mp 1035 5044 5050
mp 302 5042 5051
mp 417 5052 1443
subst 302 1036 5 5040 5053
mp 298 1443 5054
intro 5055
gen 5056
mp 1042 5033 5057
intro 5058
dne 5059
intro 5060
gen 5061
intro 5062
gen 5063
mp 5005 5018 5064
intro 5065
gen 5066
mp 1052 5001 5067
intro 5068
imp 4673 89
= 112 2777
imp 5071 89
imp 2729 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
* 620 17
s 5078
= 7 5079
imp 5080 89
all 5081
imp 5082 89
* 1 5079
+ 5084 5
= 112 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5083 5090
imp 5091 89
imp 5092 89
all 5093
= 252 244
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 242 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
all 5104
spec 393 5 1443
spec 5105 1 5106
spec 391 112 5107
= 127 4062
imp 5109 89
imp 4793 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
spec 5113 1 1443
= 127 225
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 223 5121
imp 5122 89
= 569 244
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 242 5128
imp 5129 89
= 569 1098
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 1097 5135
imp 5136 89
imp 5130 5137
imp 1171 5138
all 5139
all 5140
= 169 1176
imp 5142 89
all 5143
imp 5144 89
+ 1181 17
= 127 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
imp 5141 5154
imp 5155 89
imp 5156 89
imp 5123 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
spec 2727 17 1443
= 217 2553
imp 5164 89
all 5165
imp 5166 89
* 1 2553
+ 5168 51
= 112 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
* 256 127
s 5177
= 992 5178
imp 5179 89
all 5180
imp 5181 89
* 1 5178
+ 5183 990
= 252 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5182 5189
imp 5190 89
imp 804 5191
imp 989 5192
all 5193
all 5194
imp 5195 5093
imp 5196 89
imp 5197 89
imp 5176 5198
imp 5199 89
spec 5160 5 1443
mp 5176 1443 1443
= 722 2785
imp 5203 89
all 5204
imp 5205 89
= 7 441
imp 5207 89
all 5208
imp 5209 89
* 1 441
+ 5211 5
= 569 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5210 5217
imp 5218 89
* 2027 252
s 5220
= 1093 5221
imp 5222 89
all 5223
imp 5224 89
* 1 5221
+ 5226 1091
= 569 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 5225 5232
imp 5233 89
imp 5219 5234
imp 5206 5235
* 256 569
s 5237
= 1697 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 1695
= 576 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
imp 585 5251
imp 2836 5252
all 5253
spec 5254 5 1443
spec 5236 1 5255
= 3254 2228
imp 5257 89
all 5258
imp 5259 89
= 722 747
imp 5261 89
all 5262
imp 5263 89
+ 747 1
= 5265 5
imp 5266 89
all 5267
imp 5268 89
imp 5269 1541
imp 5264 5270
spec 2547 569 2549
spec 5271 846 5272
mp 989 5273 1443
spec 102 569 1443
mp 5260 5274 5275
mp 2232 5256 5276
mp 804 5277 1443
intro 5278
intro 5279
gen 5280
gen 5281
mp 5195 1443 5282
mp 5092 5283 1443
intro 5284
mp 5197 5202 5285
intro 5286
mp 5200 5201 5287
intro 5288
mp 5162 5163 5289
intro 5290
mp 2729 1443 5291
* 2236 17
s 5293
= 917 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 915
= 112 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
= 619 5294
imp 5308 89
all 5309
imp 5310 89
+ 5299 127
= 112 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
* 2796 112
s 5320
= 1552 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 252
= 127 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
= 7 5321
imp 5335 89
all 5336
imp 5337 89
+ 5326 5
= 127 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5338 5344
imp 5345 89
imp 5346 4804
imp 5334 5347
* 2843 127
s 5349
= 169 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 17
= 252 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
= 7 5350
imp 5364 89
all 5365
imp 5366 89
+ 5355 5
= 252 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 104
imp 5363 5376
all 5377
= 169 441
imp 5379 89
all 5380
imp 5381 89
+ 5211 17
= 569 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5382 5388
imp 5389 89
imp 5219 104
imp 5390 5391
all 5392
all 5393
= 576 519
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 517 5399
imp 5400 89
= 576 674
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 673 5406
imp 5407 89
imp 5408 104
imp 5401 5409
all 5410
all 5411
all 5412
spec 687 17 1443
spec 5413 5 5414
spec 5394 618 5415
spec 5378 112 5416
spec 5348 2777 5417
mp 5319 5418 1443
= 1552 620
imp 5420 89
all 5421
imp 5422 89
= 1605 846
imp 5424 89
all 5425
imp 5426 89
* 846 112
s 5428
= 7 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 5
= 127 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
= 817 5321
imp 5443 89
all 5444
imp 5445 89
+ 5326 815
= 127 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
imp 5442 5454
imp 5427 5455
imp 2232 5192
all 5457
spec 5458 127 1443
spec 5456 1 5459
spec 92 618 1443
mp 5423 5460 5461
mp 5092 5462 1443
mp 5307 5419 5463
mp 5071 5292 5464
intro 5465
mp 5074 5116 5466
intro 5467
mp 5115 1443 5468
intro 5469
gen 5470
mp 5094 5108 5471
intro 5472
dne 5473
intro 5474
mp 973 1443 1443
intro 5476
intro 5477
mp 975 1443 5478
intro 5479
dne 5480
mp 973 5475 5481
intro 5482
mp 853 1443 1443
intro 5484
intro 5485
mp 975 1443 5486
intro 5487
dne 5488
mp 853 5483 5489
intro 5490
mp 976 1443 1443
intro 5492
intro 5493
mp 978 1443 5494
intro 5495
dne 5496
mp 976 5491 5497
intro 5498
mp 232 1443 1443
intro 5500
intro 5501
mp 978 1443 5502
intro 5503
dne 5504
mp 232 5499 5505
intro 5506
mp 979 5507 1443
mp 5077 1443 5508
intro 5509
gen 5510
mp 981 1443 5511
intro 5512
dne 5513
mp 5070 1443 5514
intro 5515
gen 5516
mp 984 1443 5517
intro 5518
dne 5519
intro 5520
gen 5521
gen 5522
gen 5523
mp 1047 5069 5524
intro 5525
= 619 2553
imp 5527 89
all 5528
imp 5529 89
+ 5168 127
= 112 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5530 5536
imp 5537 89
= 7 2553
imp 5539 89
all 5540
imp 5541 89
+ 5168 5
= 112 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
= 112 1
imp 5550 5551
imp 5538 5552
= 169 2564
imp 5554 89
all 5555
imp 5556 89
* 1 2564
+ 5558 17
= 127 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
= 7 2564
imp 5567 89
all 5568
imp 5569 89
+ 5558 5
= 127 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 5578 104
imp 5566 5579
all 5580
= 569 519
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 517 5586
imp 5587 89
= 569 674
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 673 5593
imp 5594 89
imp 5595 104
imp 5588 5596
all 5597
all 5598
all 5599
spec 687 5 1443
spec 5600 1 5601
spec 685 0 5602
spec 5581 17 5603
spec 5553 51 5604
mp 945 5605 1443
mp 232 5606 1443
intro 5607
mp 945 1443 1443
intro 5609
intro 5610
mp 947 1443 5611
intro 5612
dne 5613
mp 945 5608 5614
intro 5615
mp 933 1443 1443
intro 5617
intro 5618
mp 947 1443 5619
intro 5620
dne 5621
mp 933 5616 5622
intro 5623
mp 948 1443 1443
intro 5625
intro 5626
mp 950 1443 5627
intro 5628
dne 5629
mp 948 5624 5630
intro 5631
mp 950 1443 5502
intro 5633
dne 5634
mp 232 5632 5635
intro 5636
mp 951 5637 1443
mp 1482 1443 5638
intro 5639
gen 5640
mp 953 1443 5641
intro 5642
dne 5643
mp 1407 1443 5644
intro 5645
gen 5646
mp 956 1443 5647
intro 5648
dne 5649
intro 5650
gen 5651
gen 5652
mp 961 5526 5653
intro 5654
* 618 17
+ 5656 1
= 5657 148
imp 5658 89
all 5659
imp 5660 89
= 903 5656
imp 5662 89
all 5663
imp 5664 89
* 620 112
= 1131 5666
imp 5667 89
all 5668
imp 5669 89
+ 5666 1
= 5671 5
imp 5672 89
all 5673
imp 5674 89
= 1131 5
imp 5676 89
all 5677
imp 5678 89
imp 5675 5679
imp 5670 5680
= 4106 17
imp 5682 89
all 5683
imp 5684 89
= 4106 5
imp 5686 89
all 5687
imp 5688 89
imp 108 5689
imp 5685 5690
all 5691
s 148
spec 125 5693 1443
spec 5692 1320 5694
spec 5681 70 5695
+ 146 51
+ 5697 1
= 5698 5656
imp 5699 89
all 5700
imp 5701 89
= 903 5697
imp 5703 89
all 5704
imp 5705 89
+ 1129 51
= 1131 5707
imp 5708 89
all 5709
imp 5710 89
+ 5707 1
= 5712 5
imp 5713 89
all 5714
imp 5715 89
imp 5716 5679
imp 5711 5717
+ 148 51
spec 5692 5719 5694
spec 5718 1320 5720
= 5693 5719
= 902 1
imp 5723 5679
spec 110 5693 1443
spec 5724 5719 5725
* 5 112
+ 51 5727
= 1 5697
= 5697 1
+ 5727 51
* 17 127
+ 5732 1
+ 1 5732
= 5733 5734
spec 15 5727 1443
spec 5735 51 5736
+ 1 51
= 5697 5738
spec 4196 5 4197
refl 5719
law 5741
subst 5739 148 5727 5740 5742
subst 5730 5731 5728 5737 5743
subst 5729 5719 5728 5744 5742
s 5727
+ 5732 51
= 1 5747
= 5747 1
+ 5727 0
s 5750
+ 5732 0
s 5752
= 5753 193
add0 5727
law 5755
refl 5751
law 5757
subst 5754 5750 5727 5756 5758
addS 5727 0
law 5760
subst 5749 5751 5746 5759 5761
refl 5731
law 5763
subst 5748 5731 5746 5762 5764
= 902 193
refl 5693
law 5767
subst 5766 148 5727 5740 5768
subst 5723 5746 5731 5765 5769
subst 5723 5731 5728 5737 5770
subst 5723 5728 5719 5745 5771
mp 5722 5726 5772
mp 5706 5721 5773
+ 146 17
+ 5775 1
= 5776 5656
imp 5777 89
all 5778
imp 5779 89
= 5698 5775
imp 5781 89
all 5782
imp 5783 89
+ 1129 112
= 5712 5785
imp 5786 89
all 5787
imp 5788 89
+ 5785 1
= 5790 5
imp 5791 89
all 5792
imp 5793 89
imp 5794 5716
imp 5789 5795
+ 4104 51
+ 5797 1
= 5798 17
imp 5799 89
all 5800
imp 5801 89
= 5798 5
imp 5803 89
all 5804
imp 5805 89
imp 108 5806
imp 5802 5807
all 5808
+ 148 5
spec 125 5719 1443
spec 5809 5810 5811
spec 5796 1320 5812
= 147 146
imp 5814 89
all 5815
imp 5816 89
+ 1129 1
= 5818 1129
imp 5819 89
all 5820
imp 5821 89
+ 1129 5
= 5712 5823
imp 5824 89
all 5825
imp 5826 89
imp 302 5827
imp 5822 5828
+ 4104 1
= 5830 4104
imp 5831 89
all 5832
imp 5833 89
+ 4104 17
+ 5835 1
+ 4104 5
= 5836 5837
imp 5838 89
all 5839
imp 5840 89
imp 108 5841
imp 5834 5842
all 5843
* 576 252
+ 5845 1
= 5846 112
imp 5847 89
all 5848
imp 5849 89
+ 5845 17
+ 5851 1
= 5852 135
imp 5853 89
all 5854
imp 5855 89
imp 108 5856
imp 5850 5857
all 5858
all 5859
spec 144 148 1443
spec 5860 148 5861
spec 5844 51 5862
spec 5829 5 5863
spec 92 148 1443
mp 5817 5864 5865
mp 298 5866 1443
mp 5784 5813 5867
= 5810 1320
= 5775 1
imp 5870 5794
spec 110 5810 1443
spec 5871 1320 5872
+ 5 5727
= 1 5656
= 5656 1
* 4263 5
* 4317 17
= 5878 1
+ 218 148
+ 2552 146
= 5881 1
+ 5 148
+ 17 146
= 5884 25
refl 5883
law 5886
subst 5885 148 5727 5740 5887
+ 1 146
= 5881 5889
refl 5880
law 5891
subst 5890 218 5 2610 5892
subst 5882 5883 5874 5888 5893
* 4317 1
+ 55 1862
= 5895 5896
* 2583 1
+ 55 59
= 5898 5899
all 5900
spec 80 51 1443
spec 5901 112 5902
spec 5897 5 5903
subst 5879 5880 5874 5894 5904
* 1 17
= 5656 5906
= 618 1
+ 1 127
= 128 5909
spec 15 112 1443
spec 5910 51 5911
= 1 4329
= 4329 1
+ 127 0
s 5915
= 5916 193
add0 112
law 5918
refl 4296
law 5920
subst 5917 4019 112 5919 5921
addS 112 0
law 5923
subst 5914 4296 356 5922 5924
refl 4293
law 5926
subst 5913 4293 356 5925 5927
subst 5908 4293 4263 5912 5928
refl 1320
law 5930
subst 5907 356 4263 5929 5931
subst 5876 5877 5874 5905 5932
subst 5875 1320 5874 5933 5931
+ 5727 5
spec 5735 5 5736
= 5775 42
refl 5810
law 5938
subst 5937 148 5727 5740 5939
subst 5870 5935 5874 5936 5940
subst 5870 5874 1320 5934 5941
mp 5869 5873 5942
mp 5780 5868 5943
mp 5702 5774 5944
mp 5665 5696 5945
= 5671 2657
imp 5947 89
all 5948
imp 5949 89
imp 121 5950
imp 2831 5951
* 846 17
+ 5953 1
= 5954 4206
imp 5955 89
all 5956
imp 5957 89
imp 108 5958
imp 2896 5959
all 5960
* 2228 17
+ 5962 1
= 5963 148
imp 5964 89
all 5965
imp 5966 89
imp 108 5967
imp 2960 5968
all 5969
all 5970
spec 157 356 1443
spec 5971 17 5972
spec 5961 5 5973
spec 5952 1 5974
mp 901 5975 1443
mp 108 5976 1443
mp 5661 5946 5977
intro 5978
intro 5979
intro 5980
gen 5981
gen 5982
gen 5983
gen 5984
mp 914 5655 5985
intro 5986
imp 204 89
spec 616 1 1443
spec 615 5 5989
mp 5988 5990 1443
mp 186 1443 5991
intro 5992
dne 5993
intro 5994
gen 5995
gen 5996
mp 897 5987 5997
intro 5998
imp 985 89
all 6000
imp 6001 89
imp 891 6002
all 6003
imp 957 89
all 6005
imp 6006 89
ind 891
spec 6005 51 1443
mp 287 6009 2519
intro 6010
mp 6007 6008 6011
imp 4622 89
all 6013
imp 6014 89
spec 6013 5906 1443
s 2535
+ 6017 1
= 6018 2238
imp 6019 89
all 6020
imp 6021 89
+ 2243 2535
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 6030 89
imp 4587 6031
imp 6032 89
imp 6033 89
imp 232 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 1035 6042
* 112 576
s 6044
+ 6045 1
= 6046 859
imp 6047 89
all 6048
imp 6049 89
+ 864 6044
= 17 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
imp 3860 6059
imp 6060 89
imp 6061 89
imp 232 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 1120 6070
all 6071
spec 887 17 1443
spec 6072 5 6073
spec 6043 1 6074
mp 845 6075 1443
mp 884 6016 6076
intro 6077
mp 6015 1443 6078
intro 6079
gen 6080
mp 890 1443 6081
intro 6082
dne 6083
intro 6084
gen 6085
mp 6004 6012 6086
gen 6087
mp 893 5999 6088
intro 6089
* 127 569
s 6091
+ 6092 1
= 6093 2238
imp 6094 89
all 6095
imp 6096 89
+ 2243 6091
= 17 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6097 6103
imp 6104 89
imp 6105 89
imp 4587 6106
imp 6107 89
imp 6108 89
imp 232 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
* 252 576
s 6118
+ 6119 1
= 6120 2798
imp 6121 89
all 6122
imp 6123 89
+ 2803 6118
= 17 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 6132 89
imp 2792 6133
imp 6134 89
imp 6135 89
imp 232 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
= 7 438
imp 6145 89
all 6146
imp 6147 89
* 1 438
+ 6149 5
= 569 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6148 6155
imp 6156 89
imp 6157 251
imp 2789 6158
all 6159
all 6160
imp 6161 89
imp 6132 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 585 251
imp 2836 6170
all 6171
all 6172
imp 6173 89
imp 4770 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
= 780 749
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 746 6187
imp 6188 89
imp 6189 251
imp 740 6190
all 6191
all 6192
imp 6193 89
imp 736 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
all 6202
all 6203
spec 772 5 1443
spec 6204 1 6205
spec 770 356 6206
spec 6182 5732 6207
* 569 747
s 6209
+ 6210 1
= 6211 2845
imp 6212 89
all 6213
imp 6214 89
+ 2850 6209
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6215 6221
imp 6222 89
imp 6223 89
imp 2839 6224
imp 6225 89
imp 6226 89
imp 232 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
* 576 780
s 6236
+ 6237 1
= 6238 2907
imp 6239 89
all 6240
imp 6241 89
+ 2912 6236
= 17 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 89
imp 2904 6251
imp 6252 89
imp 6253 89
imp 232 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
= 112 225
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 223 6267
imp 6268 89
= 252 1702
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 1701 6274
imp 6275 89
imp 5101 6276
imp 2836 6277
all 6278
all 6279
= 112 6216
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6215 6285
imp 6286 89
imp 6287 89
imp 6280 6288
imp 6289 89
imp 6290 89
imp 6269 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
spec 6260 5 1443
spec 6294 1 1443
= 217 2564
imp 6299 89
all 6300
imp 6301 89
+ 5558 51
= 127 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
= 289 846
imp 6311 89
all 6312
imp 6313 89
= 289 2228
imp 6315 89
all 6316
imp 6317 89
= 7 2644
imp 6319 89
all 6320
imp 6321 89
* 1 2644
+ 6323 5
= 252 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6322 6329
imp 6330 89
imp 6331 5550
imp 6318 6332
spec 6160 0 1443
spec 6333 51 6334
spec 293 252 1443
mp 6314 6335 6336
mp 6310 6337 1443
mp 232 1443 6338
= 5 576
imp 6340 89
* 256 252
s 6342
= 1093 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 1091
= 569 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
+ 256 1
= 6357 2785
imp 6358 89
all 6359
imp 6360 89
+ 2027 1
= 6362 2832
imp 6363 89
all 6364
imp 6365 89
* 2027 569
s 6367
= 7 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 5
= 576 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
* 2027 127
s 6382
= 7 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 5
= 252 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
imp 6381 6396
imp 6366 6397
* 1 747
imp 756 6157
imp 2901 6400
all 6401
spec 6402 6 1443
spec 6398 6399 6403
= 6362 6
imp 6405 89
all 6406
imp 6407 89
imp 1541 6408
spec 175 6 1443
spec 6409 576 6410
mp 1171 6411 1443
mp 6361 6404 6412
= 722 780
imp 6414 89
all 6415
imp 6416 89
* 356 569
s 6418
= 7 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 5
= 576 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
= 1697 6368
imp 6433 89
all 6434
imp 6435 89
+ 6373 1695
= 576 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6436 6442
imp 6443 89
imp 6432 6444
imp 6417 6445
* 256 576
s 6447
= 1752 6448
imp 6449 89
all 6450
imp 6451 89
* 1 6448
+ 6453 1750
= 747 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6452 6459
imp 6460 89
imp 756 6461
imp 3219 6462
all 6463
spec 6464 5 1443
spec 6446 1 6465
mp 1171 6466 1443
all 6402
imp 2965 790
all 6469
all 6470
= 722 2832
imp 6472 89
all 6473
imp 6474 89
imp 681 6432
imp 6475 6476
imp 6471 6477
s 2966
= 169 6479
imp 6480 89
all 6481
imp 6482 89
* 168 780
s 6484
= 7 6485
imp 6486 89
all 6487
imp 6488 89
* 1 6485
+ 6490 5
= 1694 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6489 6496
imp 6497 89
imp 6498 756
imp 6483 6499
all 6500
all 6501
imp 6157 756
imp 2901 6503
imp 6502 6504
all 6505
* 168 1694
s 6507
= 7 6508
imp 6509 89
all 6510
imp 6511 89
* 1 6508
+ 6513 5
= 1749 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6512 6519
imp 6520 89
imp 6521 789
imp 568 6522
all 6523
all 6524
imp 585 789
imp 797 6526
imp 6525 6527
all 6528
all 6529
* 168 1749
s 6531
= 7 6532
imp 6533 89
all 6534
imp 6535 89
* 1 6532
+ 6537 5
= 2966 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6536 6543
imp 6544 89
= 1694 578
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 575 6550
imp 6551 89
imp 6545 6552
imp 568 6553
all 6554
all 6555
= 747 700
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 698 6561
imp 6562 89
imp 6563 6498
imp 797 6564
imp 6556 6565
all 6566
all 6567
all 6568
* 168 2966
s 6570
= 7 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 5
= 3038 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
imp 6584 585
imp 568 6585
all 6586
all 6587
imp 804 6521
imp 797 6589
imp 6588 6590
all 6591
all 6592
all 6593
all 6594
= 3503 782
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 779 6600
imp 6601 89
imp 6602 585
imp 568 6603
all 6604
all 6605
= 2966 578
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 575 6611
imp 6612 89
imp 804 6613
imp 797 6614
imp 6606 6615
all 6616
all 6617
all 6618
all 6619
all 6620
spec 813 252 1443
spec 6621 127 6622
spec 6595 112 6623
spec 6569 17 6624
spec 6530 2228 6625
spec 6506 5 6626
spec 6478 1 6627
mp 6468 6628 1443
mp 2789 6629 1443
mp 251 6630 1443
mp 6157 6467 6631
mp 6356 6413 6632
intro 6633
= 25 747
imp 6635 89
all 6636
imp 6637 89
imp 1515 89
imp 6639 1541
imp 121 6640
spec 210 5 1443
spec 6641 576 6642
= 722 6
imp 6644 89
all 6645
imp 6646 89
imp 6647 121
spec 325 5 1443
spec 6648 576 6649
mp 2789 6650 1443
mp 6638 6643 6651
mp 6341 6652 1443
mp 1171 6634 6653
mp 1105 1443 6654
intro 6655
* 17 1694
s 6657
+ 6658 1
s 6
* 6660 127
s 6661
= 6659 6662
imp 6663 89
all 6664
imp 6665 89
* 1 6662
+ 6667 6657
= 252 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6666 6673
imp 6674 89
subst 1847 5 576 1443 4179
* 2986 127
s 6677
= 1697 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 1695
= 252 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
* 2785 112
s 6692
= 7 6693
imp 6694 89
all 6695
imp 6696 89
* 1 6693
+ 6698 5
= 127 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6697 6704
imp 6705 89
= 2956 6693
imp 6707 89
all 6708
imp 6709 89
+ 6698 576
= 127 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6710 6716
imp 6717 89
+ 2785 1
* 2832 127
s 6720
= 6719 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 747
= 252 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
= 7 6721
imp 6735 89
all 6736
imp 6737 89
+ 6726 5
= 252 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6738 6744
imp 6745 89
= 576 1
imp 6746 6747
imp 6734 6748
* 2897 252
s 6750
= 169 6751
imp 6752 89
all 6753
imp 6754 89
* 1 6751
+ 6756 17
= 569 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6755 6762
imp 6763 89
= 7 6751
imp 6765 89
all 6766
imp 6767 89
+ 6756 5
= 569 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6768 6774
imp 6775 89
imp 6776 104
imp 6764 6777
all 6778
= 169 6419
imp 6780 89
all 6781
imp 6782 89
+ 6424 17
= 576 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6783 6789
imp 6790 89
imp 6432 104
imp 6791 6792
all 6793
all 6794
= 747 519
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 517 6800
imp 6801 89
= 747 674
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 673 6807
imp 6808 89
imp 6809 104
imp 6802 6810
all 6811
all 6812
all 6813
spec 687 112 1443
spec 6814 17 6815
spec 6795 576 6816
spec 6779 569 6817
spec 6749 1 6818
* 2785 252
s 6820
= 2956 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 576
= 569 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
= 6719 2785
imp 6835 89
all 6836
imp 6837 89
+ 2832 1
= 6839 2832
imp 6840 89
all 6841
imp 6842 89
* 2832 569
s 6844
= 7 6845
imp 6846 89
all 6847
imp 6848 89
* 1 6845
+ 6850 5
= 576 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6849 6856
imp 6857 89
imp 6858 6746
imp 6843 6859
spec 6402 576 1443
spec 6860 569 6861
spec 92 2228 1443
mp 6838 6862 6863
mp 6834 6864 1443
mp 6718 6819 6865
= 169 482
imp 6867 89
all 6868
imp 6869 89
* 1 482
+ 6871 17
= 252 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
subst 6879 5 576 1443 1443
mp 6706 6866 6880
subst 6691 569 1 6881 1443
subst 6675 576 5 6676 6882
mp 1105 1443 6883
intro 6884
mp 6341 6656 6885
intro 6886
dne 6887
intro 6888
intro 6889
gen 6890
gen 6891
mp 2792 1443 6892
mp 6132 6893 1443
intro 6894
mp 6135 6339 6895
intro 6896
mp 6138 6298 6897
intro 6898
mp 6296 6297 6899
intro 6900
intro 6901
mp 6161 1443 1443
intro 6903
intro 6904
mp 6163 1443 6905
intro 6906
dne 6907
mp 6161 6902 6908
intro 6909
mp 6132 1443 1443
intro 6911
intro 6912
mp 6163 1443 6913
intro 6914
dne 6915
mp 6132 6910 6916
intro 6917
mp 6164 6918 1443
mp 6262 1443 6919
intro 6920
gen 6921
mp 6166 1443 6922
intro 6923
dne 6924
mp 6235 1443 6925
intro 6926
gen 6927
mp 6169 6208 6928
intro 6929
dne 6930
intro 6931
mp 736 1443 1443
intro 6933
intro 6934
mp 835 1443 6935
intro 6936
dne 6937
mp 736 6932 6938
intro 6939
mp 833 1443 1443
intro 6941
intro 6942
mp 835 1443 6943
intro 6944
dne 6945
mp 833 6940 6946
intro 6947
mp 836 1443 1443
intro 6949
intro 6950
mp 838 1443 6951
intro 6952
dne 6953
mp 836 6948 6954
intro 6955
mp 838 1443 5502
intro 6957
dne 6958
mp 232 6956 6959
intro 6960
mp 839 6961 1443
mp 6144 1443 6962
intro 6963
gen 6964
mp 841 1443 6965
intro 6966
dne 6967
mp 6117 1443 6968
intro 6969
gen 6970
mp 844 1443 6971
intro 6972
dne 6973
intro 6974
gen 6975
gen 6976
gen 6977
mp 888 6090 6978
intro 6979
* 356 576
s 6981
= 7 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 5
= 747 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
imp 6995 89
all 6996
imp 789 89
all 6998
imp 6999 89
= 1694 244
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 242 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
all 7010
spec 393 569 1443
spec 7011 252 7012
spec 7000 5 7013
= 169 6982
imp 7015 89
all 7016
imp 7017 89
+ 6987 17
= 747 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7018 7024
imp 7025 89
* 618 747
s 7027
= 7 7028
imp 7029 89
all 7030
imp 7031 89
* 1 7028
+ 7033 5
= 780 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7032 7039
imp 7040 89
* 618 569
s 7042
= 169 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 17
= 576 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
= 7 7043
imp 7057 89
all 7058
imp 7059 89
+ 7048 5
= 576 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7067 89
imp 7068 104
imp 7056 7069
* 620 576
s 7071
= 169 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 17
= 747 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
= 7 7072
imp 7086 89
all 7087
imp 7088 89
+ 7077 5
= 747 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
imp 7097 104
imp 7085 7098
all 7099
* 356 747
s 7101
= 169 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 17
= 780 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
= 7 7102
imp 7116 89
all 7117
imp 7118 89
+ 7107 5
= 780 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 7127 104
imp 7115 7128
all 7129
all 7130
= 1694 519
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 517 7136
imp 7137 89
= 1694 674
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 673 7143
imp 7144 89
imp 7145 104
imp 7138 7146
all 7147
all 7148
all 7149
spec 687 252 1443
spec 7150 127 7151
spec 7131 17 7152
spec 7100 1 7153
spec 7070 5 7154
= 722 127
imp 7156 89
all 7157
imp 7158 89
= 619 252
imp 7160 89
all 7161
imp 7162 89
imp 7041 7068
imp 7163 7164
imp 740 6499
all 7166
spec 7167 17 1443
spec 7165 1 7168
mp 7159 7169 1443
mp 6995 7170 1443
mp 5219 7155 7171
mp 5390 7172 1443
subst 7041 1 5 7173 1443
mp 7026 1443 7174
intro 7175
gen 7176
mp 6997 7014 7177
intro 7178
dne 7179
intro 7180
intro 7181
intro 7182
gen 7183
gen 7184
gen 7185
gen 7186
gen 7187
gen 7188
gen 7189
mp 814 6980 7190
intro 7191
imp 421 341
imp 302 7193
all 7194
+ 252 17
+ 7196 1
= 7197 5
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7195 7202
imp 7203 89
imp 7204 89
imp 302 7205
imp 7206 89
imp 7207 89
all 7208
+ 569 112
+ 7210 1
= 7211 5
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 344 7216
imp 7217 89
imp 7218 89
imp 302 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
spec 354 113 1443
spec 7224 5 7225
imp 789 251
imp 989 7227
all 7228
all 7229
imp 7230 89
imp 1072 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 756 707
imp 740 7240
all 7241
all 7242
imp 7243 89
all 7244
= 8 252
imp 7246 89
all 7247
imp 7248 89
imp 7249 341
imp 302 7250
all 7251
= 3211 5
imp 7253 89
all 7254
imp 7255 89
imp 789 707
imp 989 7257
all 7258
all 7259
imp 7260 89
all 7261
imp 7262 89
imp 7256 7263
imp 7252 7264
imp 302 7265
= 3254 5
imp 7267 89
all 7268
imp 7269 89
imp 6498 707
imp 568 7271
all 7272
all 7273
imp 7274 89
all 7275
imp 7276 89
imp 7270 7277
imp 344 7278
imp 302 7279
all 7280
= 1749 578
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 575 7286
imp 7287 89
imp 7288 707
imp 568 7289
all 7290
all 7291
imp 7292 89
all 7293
imp 7294 89
imp 5269 7295
imp 344 7296
imp 302 7297
all 7298
all 7299
spec 720 127 1443
spec 7300 112 7301
spec 7281 17 7302
spec 7266 1 7303
mp 302 7304 1443
mp 7195 7305 1443
= 3179 7196
imp 7307 89
all 7308
imp 7309 89
= 3211 7210
imp 7311 89
all 7312
imp 7313 89
imp 7215 7256
imp 7314 7315
= 3254 17
imp 7317 89
all 7318
imp 7319 89
imp 108 7270
imp 7320 7321
all 7322
spec 125 127 1443
spec 7323 4341 7324
spec 7316 1 7325
= 4341 4341
spec 7308 5 1443
refl 4341
law 7329
mp 7327 7328 7330
intro 7331
mp 7310 7326 7332
mp 7201 7333 1443
mp 4946 7306 7334
= 1552 1176
imp 7336 89
all 7337
imp 7338 89
+ 1181 252
= 17 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7339 7345
imp 7346 89
imp 6498 251
imp 1171 7348
all 7349
all 7350
imp 7351 89
imp 7347 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
s 5666
= 619 7361
imp 7362 89
all 7363
imp 7364 89
* 1 7361
+ 7366 127
= 5 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7365 7372
imp 7373 89
= 127 6150
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 6148 7379
imp 7380 89
= 112 6150
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 6148 7386
imp 7387 89
imp 7381 7388
imp 989 7389
all 7390
all 7391
imp 7392 89
imp 7374 7393
imp 7394 89
imp 7395 89
all 7396
imp 7249 473
imp 302 7398
all 7399
= 8 569
imp 7401 89
all 7402
imp 7403 89
imp 7404 554
imp 302 7405
all 7406
* 846 127
s 7408
= 169 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 17
= 5 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
= 252 578
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 575 7427
imp 7428 89
imp 7429 592
imp 1171 7430
all 7431
all 7432
imp 7433 89
imp 7422 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 337 7439
imp 7407 7440
imp 550 7441
imp 337 425
imp 302 7443
all 7444
= 5 5383
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 5382 7450
imp 7451 89
= 569 749
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 746 7457
imp 7458 89
= 112 749
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 746 7464
imp 7465 89
imp 7459 7466
imp 568 7467
all 7468
all 7469
imp 7470 89
imp 7452 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 421 7476
imp 7445 7477
imp 417 7478
all 7479
spec 608 1 1443
spec 607 5 7481
spec 7480 112 7482
spec 7442 17 7483
mp 298 7484 1443
mp 7400 7485 1443
= 7211 17
imp 7487 89
all 7488
imp 7489 89
= 113 7210
imp 7491 89
all 7492
imp 7493 89
+ 576 127
= 128 7495
imp 7496 89
all 7497
imp 7498 89
+ 7495 1
= 7500 5
imp 7501 89
all 7502
imp 7503 89
imp 7504 692
imp 7499 7505
spec 4949 7196 4950
spec 7506 5 7507
+ 17 252
= 7509 7196
spec 7492 252 1443
spec 4290 252 4291
mp 7510 7511 7512
intro 7513
mp 7494 7508 7514
mp 7490 7515 1443
mp 117 7486 7516
= 1605 2704
imp 7518 89
all 7519
imp 7520 89
+ 2709 569
= 17 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
imp 6521 251
imp 2699 7530
all 7531
all 7532
imp 7533 89
imp 7529 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
spec 7540 1 1443
imp 789 7388
imp 989 7544
all 7545
all 7546
imp 7547 89
imp 7374 7548
imp 7549 89
spec 7355 17 1443
mp 7374 1443 1443
= 252 6425
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 6423 7557
imp 7558 89
= 127 6425
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 6423 7564
imp 7565 89
imp 7559 7566
imp 5264 7567
= 252 749
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 746 7573
imp 7574 89
imp 7459 7575
imp 2699 7576
all 7577
spec 7578 5 1443
spec 7568 1 7579
mp 989 7580 1443
* 356 780
s 7582
= 7 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 5
= 1694 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
imp 7596 7559
imp 5264 7597
imp 6521 7459
imp 2699 7599
all 7600
spec 7601 5 1443
spec 7598 1 7602
mp 989 7603 1443
mp 789 7604 1443
mp 7381 7581 7605
intro 7606
intro 7607
gen 7608
gen 7609
mp 7547 7552 7610
intro 7611
mp 7550 7551 7612
intro 7613
mp 7357 7543 7614
intro 7615
intro 7616
mp 7392 1443 1443
intro 7618
intro 7619
mp 7394 1443 7620
intro 7621
dne 7622
mp 7392 7617 7623
intro 7624
intro 7552
intro 7626
mp 7394 1443 7627
intro 7628
dne 7629
mp 7374 7625 7630
intro 7631
mp 7395 7632 1443
mp 7542 1443 7633
intro 7634
gen 7635
mp 7397 7517 7636
intro 7637
dne 7638
mp 7360 1443 7639
intro 7640
gen 7641
mp 7245 7335 7642
intro 7643
dne 7644
intro 7645
mp 7201 1443 1443
intro 7647
intro 7648
mp 7203 1443 7649
intro 7650
dne 7651
mp 7201 7646 7652
intro 7653
mp 7195 1443 1443
intro 7655
intro 7656
mp 7203 1443 7657
intro 7658
dne 7659
mp 7195 7654 7660
intro 7661
mp 7204 1443 1443
intro 7663
intro 7664
mp 7206 1443 7665
intro 7666
dne 7667
mp 7204 7662 7668
intro 7669
mp 302 1443 1443
intro 7671
intro 7672
mp 7206 1443 7673
intro 7674
dne 7675
mp 302 7670 7676
intro 7677
mp 7207 7678 1443
mp 7239 1443 7679
intro 7680
gen 7681
mp 7209 7226 7682
intro 7683
dne 7684
gen 7685
gen 7686
gen 7687
gen 7688
mp 773 7192 7689
intro 7690
= 169 127
imp 7692 89
all 7693
imp 7694 89
imp 756 7388
imp 7695 7696
all 7697
all 7698
imp 7699 89
all 7700
imp 7701 89
imp 337 7702
all 7703
spec 7703 5 1443
mp 2664 7705 2768
intro 7706
= 169 618
imp 7708 89
all 7709
imp 7710 89
imp 7711 7696
all 7712
all 7713
imp 7714 89
all 7715
imp 7716 89
imp 480 7717
imp 7703 7718
all 7719
imp 236 708
all 7721
all 7722
imp 7723 89
all 7724
imp 7725 89
imp 1895 7726
ind 7703
= 0 244
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 242 7733
imp 7734 89
imp 6157 7735
imp 236 7736
all 7737
all 7738
spec 7724 0 1443
= 169 17
imp 7741 89
all 7742
imp 7743 89
spec 181 5 1443
= 722 0
imp 7746 89
all 7747
imp 7748 89
imp 97 1541
imp 7749 7750
spec 2547 0 2549
spec 7751 5 7752
mp 236 7753 1443
mp 1895 7754 1897
mp 7744 7745 7755
intro 7756
dne 7757
intro 7758
intro 7759
gen 7760
gen 7761
mp 7739 7740 7762
intro 7763
intro 7764
mp 7727 7728 7765
mp 337 1443 1443
imp 789 592
imp 2023 7768
all 7769
all 7770
imp 7771 89
all 7772
imp 7773 89
imp 6432 89
all 7775
imp 756 89
all 7777
imp 7778 89
= 780 244
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 242 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
all 7789
spec 393 252 1443
spec 7790 127 7791
spec 7779 5 7792
imp 6498 7466
imp 850 7794
all 7795
all 7796
imp 7797 89
all 7798
imp 7799 89
* 618 252
s 7801
= 169 7802
imp 7803 89
all 7804
imp 7805 89
* 1 7802
+ 7807 17
= 5 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7806 7813
imp 7814 89
imp 7575 7466
imp 740 7816
all 7817
all 7818
imp 7819 89
imp 7815 7820
imp 7821 89
imp 7822 89
all 7823
= 59 569
imp 7825 89
all 7826
imp 7827 89
imp 7249 7828
imp 302 7829
all 7830
* 620 569
s 7832
= 169 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 17
= 5 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
= 569 782
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 779 7851
imp 7852 89
= 112 782
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 779 7858
imp 7859 89
imp 7853 7860
imp 989 7861
all 7862
all 7863
imp 7864 89
imp 7846 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7249 7870
imp 7831 7871
imp 1227 7872
= 59 576
imp 7874 89
all 7875
imp 7876 89
imp 337 7877
imp 302 7878
all 7879
= 5 7019
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7018 7885
imp 7886 89
= 576 6491
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 6489 7892
imp 7893 89
= 112 6491
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 6489 7899
imp 7900 89
imp 7894 7901
imp 568 7902
all 7903
all 7904
imp 7905 89
imp 7887 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7404 7911
imp 7880 7912
imp 2827 7913
all 7914
= 747 578
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 575 7920
imp 7921 89
imp 7922 592
imp 568 7923
all 7924
all 7925
imp 7926 89
imp 564 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 337 7932
imp 557 7933
imp 550 7934
all 7935
all 7936
spec 608 5 1443
spec 7937 112 7938
spec 7915 17 7939
spec 7873 1 7940
mp 417 7941 1443
= 8 576
imp 7943 89
all 7944
imp 7945 89
imp 7946 7828
imp 302 7947
spec 7948 1 1443
mp 302 7949 1443
= 128 569
imp 7951 89
all 7952
imp 7953 89
= 25 252
imp 7955 89
all 7956
imp 7957 89
imp 4946 108
imp 7958 7959
spec 125 1 1443
spec 124 112 7961
spec 7960 252 7962
mp 421 7963 1443
mp 7954 7964 1443
mp 7404 7950 7965
intro 7966
intro 7967
gen 7968
mp 428 7942 7969
= 3254 127
imp 7971 89
all 7972
imp 7973 89
imp 5269 108
imp 6638 7975
spec 124 569 7961
spec 7976 112 7977
* 618 576
s 7979
= 7 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 5
= 747 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
= 8 747
imp 7994 89
all 7995
imp 7996 89
imp 7993 7997
= 8 780
imp 7999 89
all 8000
imp 8001 89
imp 789 8002
all 8003
= 8 1694
imp 8005 89
all 8006
imp 8007 89
imp 7007 8008
all 8009
all 8010
spec 613 569 1443
spec 8011 252 8012
spec 8004 17 8013
spec 7998 1 8014
mp 6432 8015 1443
mp 7946 7978 8016
mp 7974 8017 1443
mp 421 7970 8018
imp 6521 7860
imp 2232 8020
all 8021
all 8022
imp 8023 89
all 8024
imp 8025 89
spec 8024 1 1443
= 5 252
imp 8028 89
= 722 576
imp 8030 89
all 8031
imp 8032 89
= 569 7120
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 7119 8038
imp 8039 89
= 127 7120
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 7119 8045
imp 8046 89
imp 8040 8047
imp 8033 8048
= 252 6491
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 6489 8054
imp 8055 89
imp 7894 8056
imp 1171 8057
all 8058
spec 8059 5 1443
spec 8049 1 8060
mp 740 8061 1443
* 356 1694
s 8063
= 7 8064
imp 8065 89
all 8066
imp 8067 89
* 1 8064
+ 8069 5
= 1749 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
imp 8077 8040
imp 8033 8078
imp 6545 7894
imp 1171 8080
all 8081
spec 8082 5 1443
spec 8079 1 8083
mp 740 8084 1443
mp 6498 8085 1443
mp 7575 8062 8086
intro 8087
= 25 569
imp 8089 89
all 8090
imp 8091 89
spec 6641 252 6642
spec 6648 252 6649
mp 850 8094 1443
mp 8092 8093 8095
mp 8029 8096 1443
mp 740 8088 8097
mp 7466 1443 8098
intro 8099
* 6 747
s 8101
= 169 8102
imp 8103 89
all 8104
imp 8105 89
* 1 8102
+ 8107 17
= 127 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8106 8113
imp 8114 89
subst 1847 5 252 1443 4179
* 846 780
s 8117
= 7 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 5
= 1694 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
* 2228 747
s 8132
= 7 8133
imp 8134 89
all 8135
imp 8136 89
* 1 8133
+ 8138 5
= 127 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8137 8144
imp 8145 89
= 619 8118
imp 8147 89
all 8148
imp 8149 89
+ 8123 127
= 1694 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
* 2228 1694
s 8159
= 1552 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 252
= 1749 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
= 7 8160
imp 8174 89
all 8175
imp 8176 89
+ 8165 5
= 1749 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
imp 8185 4804
imp 8173 8186
* 2785 1749
s 8188
= 169 8189
imp 8190 89
all 8191
imp 8192 89
* 1 8189
+ 8194 17
= 2966 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8193 8200
imp 8201 89
= 7 8189
imp 8203 89
all 8204
imp 8205 89
+ 8194 5
= 2966 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8206 8212
imp 8213 89
imp 8214 104
imp 8202 8215
all 8216
* 356 2966
s 8218
= 169 8219
imp 8220 89
all 8221
imp 8222 89
* 1 8219
+ 8224 17
= 3038 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8223 8230
imp 8231 89
= 7 8219
imp 8233 89
all 8234
imp 8235 89
+ 8224 5
= 3038 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8236 8242
imp 8243 89
imp 8244 104
imp 8232 8245
all 8246
all 8247
= 3503 519
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 517 8253
imp 8254 89
= 3503 674
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 673 8260
imp 8261 89
imp 8262 104
imp 8255 8263
all 8264
all 8265
all 8266
spec 687 780 1443
spec 8267 747 8268
spec 8248 252 8269
spec 8217 112 8270
spec 8187 1 8271
mp 8158 8272 1443
mp 8131 8273 1443
subst 8146 112 1 8274 1443
intro 8275
* 6 1694
s 8277
= 169 8278
imp 8279 89
all 8280
imp 8281 89
* 1 8278
+ 8283 17
= 1749 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8282 8289
imp 8290 89
= 1 569
refl 252
law 8293
subst 8292 252 5 8116 8294
subst 8291 5 252 8295 1443
mp 8131 8276 8296
subst 8115 252 5 8116 8297
mp 7466 1443 8298
intro 8299
mp 8029 8100 8300
intro 8301
dne 8302
intro 8303
intro 8304
gen 8305
gen 8306
mp 7797 8027 8307
intro 8308
intro 8309
mp 7819 1443 1443
intro 8311
intro 8312
mp 7821 1443 8313
intro 8314
dne 8315
mp 7819 8310 8316
intro 8317
mp 7815 1443 1443
intro 8319
intro 8320
mp 7821 1443 8321
intro 8322
dne 8323
mp 7815 8318 8324
intro 8325
mp 7822 8326 1443
mp 8026 1443 8327
intro 8328
gen 8329
mp 7824 8019 8330
intro 8331
dne 8332
mp 7800 1443 8333
intro 8334
gen 8335
mp 7776 7793 8336
intro 8337
dne 8338
mp 7774 1443 8339
intro 8340
gen 8341
mp 7701 7767 8342
intro 8343
dne 8344
intro 8345
= 25 168
imp 8347 89
all 8348
imp 8349 89
imp 186 108
imp 8350 8351
spec 124 193 7961
spec 8352 17 8353
spec 102 1 1443
mp 102 8354 8355
mp 480 8356 1443
mp 337 8346 8357
intro 8358
intro 8359
gen 8360
mp 7720 7766 8361
mp 7704 7707 8362
intro 8363
intro 8364
intro 8365
gen 8366
gen 8367
gen 8368
gen 8369
mp 721 7691 8370
intro 8371
+ 527 5
= 8373 252
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 673 8378
imp 8379 89
+ 527 17
= 8381 252
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 517 8386
imp 8387 89
= 722 7802
imp 8389 89
all 8390
imp 8391 89
* 7802 1
+ 8393 112
= 8394 569
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8392 8399
imp 8400 89
= 7 7802
imp 8402 89
all 8403
imp 8404 89
+ 8393 5
= 8406 569
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8405 8411
imp 8412 89
imp 8413 1515
imp 8401 8414
* 7833 1
+ 8416 17
= 8417 576
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 7837 8422
imp 8423 89
= 7 7833
imp 8425 89
all 8426
imp 8427 89
+ 8416 5
= 8429 576
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8428 8434
imp 8435 89
imp 8436 104
imp 8424 8437
all 8438
= 644 747
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 643 8444
imp 8445 89
= 362 747
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 360 8451
imp 8452 89
imp 8453 104
imp 8446 8454
all 8455
all 8456
spec 663 127 1443
spec 8457 237 8458
spec 8439 5 8459
spec 8415 1 8460
+ 7807 5
= 569 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8405 8467
imp 8468 89
imp 8469 8413
* 571 1
+ 8471 5
= 8472 576
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 575 8477
imp 8478 89
imp 585 8479
all 8480
= 747 244
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 242 8486
imp 8487 89
= 376 747
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 242 8493
imp 8494 89
imp 8488 8495
all 8496
all 8497
spec 668 127 1443
spec 8498 112 8499
spec 8481 17 8500
spec 8470 5 8501
mp 526 8502 1443
mp 8388 8461 8503
spec 8470 1 8501
mp 681 8505 1443
mp 8380 8504 8506
intro 8507
intro 8508
gen 8509
gen 8510
gen 8511
gen 8512
gen 8513
mp 688 8372 8514
intro 8515
mp 242 1443 1443
intro 8517
intro 8518
mp 250 1443 8519
intro 8520
dne 8521
mp 242 1443 8522
mp 248 1443 1443
intro 8524
intro 8525
mp 250 1443 8526
intro 8527
dne 8528
spec 8383 1 1443
* 485 5
+ 8531 17
= 8532 1
= 1 252
refl 127
law 8535
subst 8534 127 244 1443 8536
= 8532 42
= 527 518
spec 66 238 1443
spec 8539 1 8540
refl 376
law 8542
subst 8538 375 243 8541 8543
subst 8533 244 127 8537 8544
mp 377 8530 8545
intro 8546
mp 8385 1443 8547
intro 8548
gen 8549
mp 247 8529 8550
intro 8551
dne 8552
mp 380 8523 8553
intro 8554
intro 8555
gen 8556
gen 8557
gen 8558
gen 8559
mp 669 8516 8560
intro 8561
imp 630 89
all 8563
+ 625 17
= 626 8565
= 5909 4289
= 127 112
imp 8567 8568
= 4269 13
= 252 5
imp 8570 8571
all 8572
spec 46 112 1443
spec 8573 17 8574
spec 8569 625 8575
+ 5078 127
= 8577 1
= 569 1
* 620 1
+ 8580 112
+ 5078 112
= 8581 8582
spec 1517 1 1518
= 722 620
imp 8585 89
all 8586
imp 8587 89
= 619 846
imp 8589 89
all 8590
imp 8591 89
+ 1009 112
= 8593 569
+ 8580 127
= 8595 569
imp 8596 204
imp 8594 8597
imp 8592 8598
= 1552 2228
imp 8600 89
all 8601
imp 8602 89
+ 1175 127
= 8604 576
* 846 1
+ 8606 252
= 8607 576
imp 8608 204
imp 8605 8609
imp 8603 8610
all 8611
= 1605 2785
imp 8613 89
all 8614
imp 8615 89
+ 2703 252
= 8617 747
* 2228 1
+ 8619 17
= 8620 747
imp 8621 204
imp 8618 8622
imp 8616 8623
all 8624
all 8625
= 619 2832
imp 8627 89
all 8628
imp 8629 89
+ 3223 112
= 8631 780
* 2785 1
+ 8633 17
= 8634 780
imp 8635 204
imp 8632 8636
imp 8630 8637
all 8638
all 8639
all 8640
= 626 1694
= 629 1694
imp 8643 204
imp 8642 8644
imp 624 8645
all 8646
all 8647
all 8648
all 8649
spec 638 252 1443
spec 8650 127 8651
spec 8641 17 8652
spec 8626 112 8653
spec 8612 1 8654
spec 8599 5 8655
mp 8588 8656 1443
mp 630 8657 1443
mp 627 8658 1443
mp 108 8584 8659
= 1552 846
imp 8661 89
all 8662
imp 8663 89
= 8577 569
= 8581 569
imp 8666 337
imp 8665 8667
imp 8664 8668
= 1605 2228
imp 8670 89
all 8671
imp 8672 89
+ 1175 252
= 8674 576
+ 8606 127
= 8676 576
imp 8677 204
imp 8675 8678
imp 8673 8679
all 8680
= 2956 2785
imp 8682 89
all 8683
imp 8684 89
+ 2703 569
= 8686 747
imp 8687 8622
imp 8685 8688
all 8689
all 8690
spec 8641 112 8652
spec 8691 17 8692
spec 8681 5 8693
spec 8669 1 8694
mp 624 8695 1443
mp 627 8696 1443
mp 630 8697 1443
mp 204 8660 8698
subst 1847 5 1 8699 4179
subst 1400 1 5 8700 3323
refl 8565
law 8702
subst 8583 5 1 8701 8703
= 1 8593
refl 629
law 8706
subst 8705 629 252 1443 8707
subst 8579 629 8565 8704 8708
subst 8578 252 8565 8709 1443
mp 8566 8576 8710
mp 4803 1443 8711
intro 8712
gen 8713
mp 8564 1443 8714
intro 8715
dne 8716
mp 37 1443 8717
intro 8718
gen 8719
mp 647 1443 8720
intro 8721
dne 8722
intro 8723
mp 655 1443 1443
intro 8725
intro 8726
mp 657 1443 8727
intro 8728
dne 8729
mp 655 8724 8730
intro 8731
mp 360 1443 1443
intro 8733
intro 8734
mp 657 1443 8735
intro 8736
dne 8737
mp 360 8732 8738
intro 8739
mp 658 8740 1443
intro 8741
mp 648 1443 1443
intro 8743
intro 8744
mp 650 1443 8745
intro 8746
dne 8747
mp 648 8742 8748
intro 8749
mp 643 1443 1443
intro 8751
intro 8752
mp 650 1443 8753
intro 8754
dne 8755
mp 643 8750 8756
intro 8757
mp 651 8758 1443
intro 8759
intro 8760
gen 8761
gen 8762
gen 8763
gen 8764
mp 664 8562 8765
intro 8766
s 8577
+ 8768 1
= 8769 8577
imp 8770 89
all 8771
imp 8772 89
spec 181 626 1443
+ 8593 1
= 8775 8577
imp 8776 89
all 8777
imp 8778 89
= 8769 8593
imp 8780 89
all 8781
imp 8782 89
+ 5428 252
s 8784
+ 8785 1
+ 5953 127
= 8786 8787
imp 8788 89
all 8789
imp 8790 89
+ 8787 1
= 8792 5
imp 8793 89
all 8794
imp 8795 89
= 8786 5
imp 8797 89
all 8798
imp 8799 89
imp 8796 8800
imp 8791 8801
* 2228 127
+ 8803 569
s 8804
+ 8805 1
= 8806 17
imp 8807 89
all 8808
imp 8809 89
= 8806 5
imp 8811 89
all 8812
imp 8813 89
imp 108 8814
imp 8810 8815
all 8816
s 626
spec 125 8818 1443
spec 8817 629 8819
spec 8802 626 8820
+ 5078 620
+ 8822 1
= 8823 8593
imp 8824 89
all 8825
imp 8826 89
= 8769 8822
imp 8828 89
all 8829
imp 8830 89
+ 5428 846
= 8786 8832
imp 8833 89
all 8834
imp 8835 89
+ 8832 1
= 8837 5
imp 8838 89
all 8839
imp 8840 89
imp 8841 8800
imp 8836 8842
+ 625 618
spec 8817 8844 8819
spec 8843 629 8845
+ 5078 618
+ 8847 1
= 8848 8822
imp 8849 89
all 8850
imp 8851 89
= 8769 8847
imp 8853 89
all 8854
imp 8855 89
+ 5428 620
= 8786 8857
imp 8858 89
all 8859
imp 8860 89
+ 8857 1
= 8862 5
imp 8863 89
all 8864
imp 8865 89
imp 8866 8800
imp 8861 8867
+ 625 356
spec 8817 8869 8819
spec 8868 8844 8870
= 8818 8869
= 8768 1
imp 8873 8800
spec 110 8818 1443
spec 8874 8869 8875
= 1 8847
addS 625 112
law 8878
refl 8869
law 8880
subst 8877 8869 8818 8879 8881
mp 8872 8876 8882
mp 8856 8871 8883
+ 5078 1
= 8885 5078
imp 8886 89
all 8887
imp 8888 89
+ 5428 1
= 8890 5428
imp 8891 89
all 8892
imp 8893 89
+ 5428 5
= 8862 8895
imp 8896 89
all 8897
imp 8898 89
imp 1560 8899
imp 8894 8900
+ 8803 1
= 8902 8803
imp 8903 89
all 8904
imp 8905 89
+ 8803 17
+ 8907 1
+ 8803 5
= 8908 8909
imp 8910 89
all 8911
imp 8912 89
imp 108 8913
imp 8906 8914
all 8915
+ 6820 1
= 8917 112
imp 8918 89
all 8919
imp 8920 89
+ 6820 17
+ 8922 1
= 8923 135
imp 8924 89
all 8925
imp 8926 89
imp 108 8927
imp 8921 8928
all 8929
all 8930
spec 144 625 1443
spec 8931 625 8932
spec 8916 356 8933
spec 8901 618 8934
spec 92 625 1443
mp 8889 8935 8936
mp 624 8937 1443
mp 8852 8884 8938
mp 8831 8846 8939
+ 1009 1
= 8941 8593
imp 8942 89
all 8943
imp 8944 89
= 8823 1009
imp 8946 89
all 8947
imp 8948 89
= 8837 5953
imp 8950 89
all 8951
imp 8952 89
= 5954 5
imp 8954 89
all 8955
imp 8956 89
imp 8957 8841
imp 8953 8958
+ 8803 2228
+ 8960 1
= 8961 17
imp 8962 89
all 8963
imp 8964 89
= 8961 5
imp 8966 89
all 8967
imp 8968 89
imp 108 8969
imp 8965 8970
all 8971
spec 125 8844 1443
spec 8972 628 8973
spec 8959 629 8974
* 620 168
+ 8976 1
= 8977 1009
imp 8978 89
all 8979
imp 8980 89
= 8823 8976
imp 8982 89
all 8983
imp 8984 89
* 846 356
= 8837 8986
imp 8987 89
all 8988
imp 8989 89
+ 8986 1
= 8991 5
imp 8992 89
all 8993
imp 8994 89
imp 8995 8841
imp 8990 8996
* 618 6
spec 8972 8998 8973
spec 8997 628 8999
= 8844 8998
= 8822 1
imp 9002 8841
spec 110 8844 1443
spec 9003 8998 9004
= 1 8976
mulS 618 5
law 9007
refl 8998
law 9009
subst 9006 8998 8844 9008 9010
mp 9001 9005 9011
mp 8985 9000 9012
= 8991 1175
imp 9014 89
all 9015
imp 9016 89
imp 1541 9017
imp 5427 9018
= 2956 2228
imp 9020 89
all 9021
imp 9022 89
= 5963 2703
imp 9024 89
all 9025
imp 9026 89
imp 108 9027
imp 9023 9028
all 9029
= 6719 112
imp 9031 89
all 9032
imp 9033 89
* 2785 17
+ 9035 1
= 9036 148
imp 9037 89
all 9038
imp 9039 89
imp 108 9040
imp 9034 9041
all 9042
all 9043
spec 157 618 1443
spec 9044 618 9045
spec 9030 6 9046
spec 9019 1 9047
mp 5423 9048 5461
mp 186 9049 1443
mp 8981 9013 9050
mp 8949 8975 9051
= 629 629
spec 8943 17 1443
mp 9053 9054 8707
intro 9055
mp 8945 9052 9056
mp 8827 8940 9057
mp 8783 8821 9058
= 629 626
= 8593 1
imp 9061 8796
spec 110 629 1443
spec 9062 626 9063
= 1 8577
refl 626
law 9066
subst 9065 626 252 1443 9067
subst 9061 252 626 9068 1443
mp 9060 9064 9069
mp 8779 9059 9070
mp 8773 8774 9071
intro 9072
mp 186 9073 5991
intro 9074
dne 9075
intro 9076
intro 9077
intro 9078
gen 9079
gen 9080
gen 9081
gen 9082
gen 9083
gen 9084
mp 639 8767 9085
intro 9086
imp 1400 89
spec 210 1 1443
spec 209 5 9089
imp 345 337
spec 206 5 1443
spec 9091 1 9092
mp 200 9093 1443
mp 204 9090 9094
imp 1515 121
spec 110 5 1443
spec 9096 1 9097
subst 1400 1 5 1443 3323
mp 104 9098 9099
mp 108 1443 9100
intro 9101
mp 9088 9095 9102
intro 9103
gen 9104
gen 9105
mp 617 9087 9106
intro 9107
+ 5 243
= 9109 127
spec 7956 243 1443
* 5 485
+ 17 9112
= 9113 1
spec 2587 243 2588
subst 9114 244 127 8537 9115
mp 9110 9111 9116
intro 9117
mp 7958 1443 9118
intro 9119
gen 9120
mp 247 8529 9121
intro 9122
dne 9123
intro 9124
gen 9125
gen 9126
gen 9127
gen 9128
mp 614 9108 9129
intro 9130
= 7 127
imp 9132 89
all 9133
imp 9134 89
* 6 252
s 9136
* 9137 1
* 7802 17
s 9139
= 9138 9140
imp 9141 89
all 9142
imp 9143 89
imp 9135 9144
all 9145
imp 9146 89
all 9147
imp 204 425
imp 302 9149
all 9150
* 6 569
s 9152
* 9153 1
* 6419 17
s 9155
= 9154 9156
imp 9157 89
all 9158
imp 9159 89
imp 480 9160
all 9161
imp 9162 89
all 9163
imp 9164 89
imp 9151 9165
imp 417 9166
spec 499 17 1443
spec 9167 5 9168
mp 550 9169 1443
mp 557 9170 1443
+ 7807 112
= 5 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 8392 9177
imp 9178 89
imp 756 7466
imp 740 9180
all 9181
all 9182
imp 9183 89
imp 9179 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
s 8531
* 484 252
+ 9191 17
* 9190 9192
+ 252 9193
= 9194 519
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 517 9199
imp 9200 89
* 7833 112
s 9202
* 7832 576
+ 9204 127
* 9203 9205
+ 576 9206
= 9207 578
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 575 9212
imp 9213 89
imp 585 9214
imp 568 9215
all 9216
all 9217
imp 9218 89
imp 9201 9219
imp 9220 89
s 375
* 237 127
+ 9223 5
* 9222 9224
+ 127 9225
spec 9187 9226 1443
= 25 484
imp 9228 89
all 9229
imp 9230 89
imp 121 6647
spec 175 5 1443
spec 9232 237 9233
= 128 484
imp 9235 89
all 9236
imp 9237 89
= 25 127
imp 9239 89
all 9240
imp 9241 89
= 113 252
imp 9243 89
all 9244
imp 9245 89
imp 4946 121
imp 9246 9247
= 128 17
imp 9249 89
all 9250
imp 9251 89
imp 108 692
imp 9252 9253
all 9254
spec 125 5 1443
spec 9255 112 9256
spec 9248 237 9257
mp 9242 9258 1443
+ 2643 1
= 9260 484
imp 9261 89
all 9262
imp 9263 89
= 128 2643
imp 9265 89
all 9266
imp 9267 89
* 51 252
= 3179 9269
imp 9270 89
all 9271
imp 9272 89
+ 9269 1
= 9274 5
imp 9275 89
all 9276
imp 9277 89
imp 9278 4946
imp 9273 9279
= 3211 17
imp 9281 89
all 9282
imp 9283 89
imp 108 7256
imp 9284 9285
all 9286
spec 125 112 1443
spec 9287 2563 9288
spec 9280 237 9289
= 112 2563
imp 4804 4946
spec 110 112 1443
spec 9292 2563 9293
= 1 2643
spec 56 112 1443
refl 2563
law 9297
subst 9295 2563 112 9296 9298
mp 9291 9294 9299
mp 9268 9290 9300
= 128 127
imp 9302 89
all 9303
imp 9304 89
= 289 356
imp 9306 89
all 9307
imp 9308 89
= 289 618
imp 9310 89
all 9311
imp 9312 89
= 9274 625
imp 9314 89
all 9315
imp 9316 89
imp 4946 9317
imp 9313 9318
= 289 620
imp 9320 89
all 9321
imp 9322 89
+ 2552 1
= 9324 1009
imp 9325 89
all 9326
imp 9327 89
imp 108 9328
imp 9323 9329
all 9330
= 9324 148
imp 9332 89
all 9333
imp 9334 89
imp 108 9335
imp 550 9336
all 9337
all 9338
spec 157 51 1443
spec 9339 168 9340
spec 9331 112 9341
spec 9319 112 9342
spec 293 17 1443
mp 9309 9343 9344
spec 92 112 1443
mp 9305 9345 9346
mp 9264 9301 9347
mp 9238 9259 9348
mp 9231 9234 9349
mp 517 1443 9350
* 1 9224
+ 9352 127
* 9353 238
+ 9354 5
= 9226 9355
spec 9196 9353 1443
s 527
* 9358 9192
+ 252 9359
* 1 9192
+ 9361 252
* 9362 485
+ 9363 17
= 9360 9364
s 8393
* 7801 569
+ 9367 5
* 9366 9368
+ 569 9369
* 1 9368
+ 9371 569
* 9372 7802
+ 9373 5
= 9370 9374
all 9375
s 8416
* 7832 17
+ 9378 5
* 9377 9379
+ 17 9380
* 1 9379
+ 9382 17
* 9383 7833
+ 9384 5
= 9381 9385
all 9386
all 9387
spec 512 237 1443
spec 9388 127 9389
spec 9376 5 9390
spec 9365 1 9391
mp 9356 9357 9392
intro 9393
mp 9198 9351 9394
intro 9395
mp 9201 1443 9396
= 8471 9206
imp 9398 89
all 9399
imp 9400 89
* 6982 1
= 9402 5
imp 9403 89
all 9404
imp 9405 89
+ 747 5
= 9407 7019
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 7018 9412
imp 9413 89
imp 9406 9414
imp 7026 9415
+ 9367 112
* 9140 9417
= 169 7028
imp 9419 89
all 9420
imp 9421 89
+ 7033 17
= 780 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9422 9428
imp 9429 89
* 7028 1
= 9431 5
imp 9432 89
all 9433
imp 9434 89
+ 780 5
= 9436 9423
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9422 9441
imp 9442 89
imp 9435 9443
imp 9430 9444
all 9445
= 169 7583
imp 9447 89
all 9448
imp 9449 89
+ 7588 17
= 1694 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
* 7583 1
= 9459 5
imp 9460 89
all 9461
imp 9462 89
+ 1694 5
= 9464 9451
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 9450 9469
imp 9470 89
imp 9463 9471
imp 9458 9472
all 9473
all 9474
= 1749 519
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 517 9480
imp 9481 89
+ 1749 5
= 9483 519
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 517 9488
imp 9489 89
imp 531 9490
imp 9482 9491
all 9492
all 9493
all 9494
spec 545 569 1443
spec 9495 252 9496
spec 9475 5 9497
spec 9446 1 9498
spec 9416 9418 9499
mp 585 9500 1443
= 8471 9203
imp 9502 89
all 9503
imp 9504 89
* 846 576
s 9506
* 9507 127
s 9508
= 9402 9509
imp 9510 89
all 9511
imp 9512 89
* 9509 5
= 9402 9514
imp 9515 89
all 9516
imp 9517 89
imp 9513 9518
= 9431 17
imp 9520 89
all 9521
imp 9522 89
= 9431 69
imp 9524 89
all 9525
imp 9526 89
imp 9523 9527
all 9528
spec 322 9137 1443
spec 9529 9140 9530
spec 9519 9417 9531
= 7 569
imp 9533 89
all 9534
imp 9535 89
* 6 576
s 9537
* 9538 1
= 9539 9509
imp 9540 89
all 9541
imp 9542 89
imp 9536 9543
spec 9544 5 1443
mp 568 9545 1443
mp 9505 9532 9546
mp 9401 9501 9547
intro 9548
intro 9549
gen 9550
gen 9551
mp 9218 9397 9552
intro 9553
mp 9221 9227 9554
intro 9555
mp 9189 1443 9556
intro 9557
gen 9558
mp 9148 9171 9559
intro 9560
dne 9561
intro 9562
intro 9563
intro 9564
gen 9565
gen 9566
gen 9567
gen 9568
mp 609 9131 9569
intro 9570
mp 517 1443 1443
intro 9572
intro 9573
mp 525 1443 9574
intro 9575
dne 9576
mp 517 1443 9577
mp 523 1443 1443
intro 9579
intro 9580
mp 525 1443 9581
intro 9582
dne 9583
+ 569 17
= 9585 9172
imp 9586 89
all 9587
imp 9588 89
= 8393 17
imp 9590 89
all 9591
+ 576 112
+ 7838 127
= 9593 9594
imp 9595 89
all 9596
imp 9597 89
* 8 7802
+ 9599 112
= 9585 9600
spec 9596 8 1443
* 18 7833
+ 9603 127
= 4289 9604
* 5 7802
+ 9606 112
= 1 576
refl 569
law 9609
subst 9608 569 9607 1443 9610
* 17 7833
+ 9612 127
+ 9613 1
= 9614 9604
* 7833 5
= 1 9616
refl 8393
law 9618
subst 9617 8393 17 1443 9619
subst 1850 17 8393 9620 1912
+ 9613 9616
= 9622 1
* 127 252
* 1 9624
* 5 9624
+ 253 112
+ 9626 9627
+ 5 9628
+ 2777 9629
+ 9625 9630
+ 1 9631
= 1 9604
= 9604 1
+ 9626 253
+ 5 9635
+ 2777 9636
+ 9625 9637
+ 1 9638
+ 9639 112
* 252 569
* 5 9641
* 17 9641
+ 9643 4805
+ 17 9644
+ 915 9645
+ 9642 9646
+ 5 9647
+ 9648 127
= 9649 1
+ 9638 112
+ 1 9651
+ 9647 127
+ 5 9653
= 9654 8
= 9653 1
+ 9637 112
+ 9625 9657
+ 9646 127
+ 9642 9659
+ 9642 1
= 9660 9661
= 9659 1
+ 9636 112
+ 2777 9664
+ 9645 127
+ 915 9666
+ 915 1
= 9667 9668
= 9666 1
+ 9635 112
+ 5 9671
+ 9644 127
+ 17 9673
= 9674 25
+ 9644 1
+ 4805 1
+ 9643 9677
= 9676 9678
* 569 576
* 112 9680
+ 9681 5
+ 9682 1
+ 9681 8
= 9683 9684
all 9685
spec 23 9626 1443
spec 9686 253 9687
spec 9679 112 9688
refl 9672
law 9690
subst 9675 9671 9628 9689 9691
+ 9645 1
+ 17 9676
= 9693 9694
+ 112 8
= 159 9696
all 9697
spec 23 5 1443
spec 9698 9635 9699
spec 9695 112 9700
subst 9670 9672 9629 9692 9701
refl 9665
law 9703
subst 9669 9664 9629 9702 9704
+ 9646 1
+ 915 9693
= 9706 9707
* 17 576
+ 9709 5
+ 9710 1
+ 9709 8
= 9711 9712
all 9713
spec 23 2777 1443
spec 9714 9636 9715
spec 9708 112 9716
subst 9663 9665 9630 9705 9717
refl 9658
law 9719
subst 9662 9657 9630 9718 9720
+ 9647 1
+ 9642 9706
= 9722 9723
* 17 9680
+ 9725 5
+ 9726 1
+ 9725 8
= 9727 9728
all 9729
spec 23 9625 1443
spec 9730 9637 9731
spec 9724 112 9732
subst 9656 9658 9631 9721 9733
refl 9652
law 9735
subst 9655 9651 9631 9734 9736
+ 9648 1
+ 5 9722
= 9738 9739
spec 23 1 1443
spec 22 9638 9741
spec 9740 112 9742
subst 9650 9652 9632 9737 9743
= 9604 5909
= 9603 1
+ 9624 252
+ 51 9747
* 13 9748
+ 5 17
+ 9641 569
+ 51 9751
* 9750 9752
= 9753 1
+ 9625 2777
+ 1 9755
+ 9756 9636
+ 9642 915
+ 5 9758
+ 9759 9645
= 9760 1
+ 9755 9636
+ 1 9762
+ 9758 9645
+ 5 9764
= 9765 8
+ 9758 1
+ 9642 9668
= 9767 9768
spec 9730 2777 9731
spec 9769 9636 9770
refl 9763
law 9772
subst 9766 9762 9638 9771 9773
+ 9759 1
+ 5 9767
= 9775 9776
spec 22 9755 9741
spec 9777 9636 9778
subst 9761 9763 9639 9774 9779
* 1 9748
* 5 9748
+ 9781 9782
* 5 9752
* 17 9752
+ 9784 9785
= 9786 1
+ 9756 9782
+ 9759 9785
= 9789 9775
= 9785 1
* 5 9747
+ 1301 9792
* 17 51
* 17 9751
+ 9794 9795
= 9796 1
+ 5 9792
+ 17 9795
= 9799 25
+ 9641 1
* 17 9801
+ 9643 70
= 9802 9803
* 112 8
+ 148 311
= 9805 9806
all 9807
spec 74 5 1443
spec 9808 9624 9809
spec 9804 252 9810
refl 9798
law 9812
subst 9800 9792 9635 9811 9813
+ 1 9795
= 9796 9815
refl 9793
law 9817
subst 9816 1301 5 4014 9818
subst 9797 9798 9636 9814 9819
* 17 289
+ 9794 70
= 9821 9822
spec 9808 51 9809
spec 9823 9747 9824
subst 9791 9793 9636 9820 9825
refl 9788
law 9827
subst 9790 9782 9636 9826 9828
+ 1 9785
= 9786 9830
= 9784 1
* 1 9747
+ 52 9833
* 5 9751
+ 1301 9835
= 9836 1
+ 1 9833
+ 5 9835
= 9839 8
* 5 9801
+ 9642 59
= 9841 9842
spec 74 1 1443
spec 73 9624 9844
spec 9843 252 9845
refl 9838
law 9847
subst 9840 9833 9755 9846 9848
+ 1 9835
= 9836 9850
spec 53 1 1443
refl 9834
law 9853
subst 9851 52 1 9852 9854
subst 9837 9838 9756 9849 9855
* 5 289
+ 1301 59
= 9857 9858
spec 73 51 9844
spec 9859 9747 9860
subst 9832 9834 9756 9856 9861
refl 9783
law 9863
subst 9831 9781 9756 9862 9864
subst 9787 9788 9757 9829 9865
* 9750 1
+ 59 70
= 9867 9868
spec 80 1 1443
spec 79 5 9870
spec 9869 9748 9871
subst 9754 9783 9757 9866 9872
subst 9754 9757 9639 9780 9873
* 13 7802
* 9750 7833
= 9876 9867
= 7833 1
+ 9747 51
+ 9751 51
= 9880 1
+ 51 252
+ 9624 9882
+ 9641 289
+ 51 9801
= 9884 9885
+ 9680 8
+ 9680 1
+ 5 9888
= 9887 9889
all 9890
spec 34 9624 1443
spec 9891 51 9892
spec 9886 252 9893
+ 9624 4331
+ 569 51
+ 9641 9896
= 9897 9801
+ 1 569
= 3211 9899
spec 15 252 1443
spec 9900 51 9901
refl 9895
law 9903
subst 9898 4331 9882 9902 9904
+ 9751 1
+ 9641 3211
= 9906 9907
+ 9680 5
+ 9909 1
= 9910 9887
all 9911
spec 23 9624 1443
spec 9912 252 9913
spec 9908 51 9914
subst 9881 9895 9883 9905 9915
subst 9881 9883 9748 9894 9916
s 9747
= 1 9880
+ 9747 0
s 9920
+ 9751 0
s 9922
= 9923 193
add0 9747
law 9925
refl 9921
law 9927
subst 9924 9920 9747 9926 9928
addS 9747 0
law 9930
subst 9881 9921 9918 9929 9931
refl 9879
law 9933
subst 9919 9879 9918 9932 9934
= 7833 193
= 7832 1
* 4317 252
* 9882 569
= 9939 1
+ 252 9624
spec 9900 9624 9901
+ 9269 9624
* 51 569
+ 9944 9641
+ 1 9641
= 9945 9946
spec 56 252 1443
refl 9943
law 9949
subst 9947 9269 252 9948 9950
* 9882 1
+ 55 2776
= 9952 9953
spec 5901 127 5902
spec 9954 252 9955
subst 9940 9943 9941 9951 9956
subst 9940 9941 9747 9942 9957
= 7832 4062
= 620 1
= 1 4331
= 4331 1
= 3925 193
add0 127
law 9964
refl 5916
law 9966
subst 9963 5915 127 9965 9967
addS 127 0
law 9969
subst 9962 5916 618 9968 9970
refl 4329
law 9972
subst 9961 4329 618 9971 9973
subst 9960 4329 4317 4334 9974
refl 7801
law 9976
subst 9959 618 4317 9975 9977
subst 9937 9938 9747 9958 9978
refl 7802
law 9980
subst 9936 7801 9747 9979 9981
subst 9878 9918 9879 9935 9982
subst 9878 9879 9748 9917 9983
refl 9875
law 9985
subst 9877 7802 9748 9984 9986
= 9603 7838
spec 2587 1 2588
refl 9599
law 9990
subst 9988 8 13 9989 9991
subst 9746 9875 9749 9987 9992
subst 9746 9749 9639 9874 9993
refl 9600
law 9995
subst 9745 9599 9639 9994 9996
subst 9634 9640 9632 9744 9997
subst 9633 9600 9632 9998 9996
+ 9629 9756
+ 4805 127
+ 9643 10001
+ 17 10002
+ 10003 9759
= 10004 1
+ 2777 9628
+ 9625 10006
+ 1 10007
+ 5 10008
+ 915 10002
+ 9642 10010
+ 5 10011
+ 17 10012
= 10013 1
+ 5 10007
+ 1 10015
+ 17 10011
+ 5 10017
= 10018 8
= 10017 1
+ 5 10006
+ 9625 10021
+ 17 10010
+ 9642 10023
= 10024 9661
+ 17 9668
+ 915 25
= 10026 10027
+ 5 113
= 9696 10029
all 10030
spec 34 5 1443
spec 10031 2777 10032
spec 10028 9628 10033
refl 10022
law 10035
subst 10025 10021 9630 10034 10036
+ 17 9661
+ 9642 25
= 10038 10039
spec 10031 9625 10032
spec 10040 10006 10041
subst 10020 10022 9631 10037 10042
refl 10016
law 10044
subst 10019 10015 9631 10043 10045
spec 10031 1 10032
spec 32 10007 10047
subst 10014 10016 9632 10046 10048
+ 9628 9756
+ 5 10050
+ 10002 9759
+ 17 10052
= 10053 25
= 10052 1
+ 2777 9627
+ 9625 10056
+ 1 10057
+ 9626 10058
+ 915 10001
+ 9642 10060
+ 5 10061
+ 9643 10062
= 10063 1
+ 9626 10057
+ 1 10065
+ 9643 10061
+ 5 10067
= 10068 8
= 10067 1
+ 9626 10056
+ 9625 10071
+ 9643 10060
+ 9642 10073
= 10074 9661
+ 9643 9668
+ 9643 1
+ 915 10077
= 10076 10078
+ 9681 1
+ 5 10080
= 9684 10081
all 10082
spec 34 9626 1443
spec 10083 2777 10084
spec 10079 9627 10085
refl 10072
law 10087
subst 10075 10071 10006 10086 10088
+ 9643 9661
+ 9642 10077
= 10090 10091
spec 10083 9625 10084
spec 10092 10056 10093
subst 10070 10072 10007 10089 10094
refl 10066
law 10096
subst 10069 10065 10007 10095 10097
+ 9643 8
+ 5 10077
= 10099 10100
spec 10083 1 10084
spec 10101 10057 10102
subst 10064 10066 10008 10098 10103
+ 9627 9756
+ 9626 10105
+ 10001 9759
+ 9643 10107
= 10108 10077
= 10107 1
+ 2777 112
+ 9625 10111
+ 1 10112
+ 253 10113
+ 915 127
+ 9642 10115
+ 5 10116
+ 4805 10117
= 10118 1
+ 253 10112
+ 1 10120
+ 4805 10116
+ 5 10122
= 10123 8
= 10122 1
+ 253 10111
+ 9625 10126
+ 4805 10115
+ 9642 10128
= 10129 9661
+ 4805 9668
+ 915 9677
= 10131 10132
+ 6044 8
+ 6044 1
+ 5 10135
= 10134 10136
all 10137
spec 34 253 1443
spec 10138 2777 10139
spec 10133 112 10140
refl 10127
law 10142
subst 10130 10126 10056 10141 10143
+ 4805 9661
+ 9642 9677
= 10145 10146
spec 10138 9625 10139
spec 10147 10111 10148
subst 10125 10127 10057 10144 10149
refl 10121
law 10151
subst 10124 10120 10057 10150 10152
+ 4805 8
+ 5 9677
= 10154 10155
spec 10138 1 10139
spec 10156 10112 10157
subst 10119 10121 10058 10153 10158
+ 112 9756
+ 253 10160
+ 127 9759
+ 4805 10162
= 10163 9677
= 10162 1
+ 112 9755
+ 1 10166
+ 127 9758
+ 5 10168
= 10169 8
= 10168 1
+ 112 2777
+ 9625 10172
+ 127 915
+ 9642 10174
= 10175 9661
spec 5910 2777 5911
refl 10173
law 10178
subst 10176 10172 10111 10177 10179
+ 127 9661
+ 9642 128
= 10181 10182
+ 252 8
+ 5 3179
= 10184 10185
all 10186
spec 34 112 1443
spec 10187 9625 10188
spec 10183 2777 10189
subst 10171 10173 10112 10180 10190
refl 10167
law 10192
subst 10170 10166 10112 10191 10193
spec 10187 1 10188
spec 4324 9755 10195
subst 10165 10167 10113 10194 10196
refl 10161
law 10198
subst 10164 10160 10113 10197 10199
+ 10001 1
+ 4805 128
= 10201 10202
+ 6044 5
+ 10204 1
= 10205 10134
all 10206
spec 23 253 1443
spec 10207 112 10208
spec 10203 9756 10209
subst 10110 10161 10114 10200 10210
subst 10110 10114 10058 10159 10211
refl 10106
law 10213
subst 10109 10105 10058 10212 10214
+ 10002 1
+ 9643 10201
= 10216 10217
spec 9686 9627 9687
spec 10218 9756 10219
subst 10055 10106 10059 10215 10220
subst 10055 10059 10008 10104 10221
refl 10051
law 10223
subst 10054 10050 10008 10222 10224
+ 10003 1
+ 17 10216
= 10226 10227
spec 9698 9628 9699
spec 10228 9756 10229
subst 10005 10051 10009 10225 10230
subst 10005 10009 9632 10049 10231
+ 9629 8393
+ 10003 9616
= 10234 10226
= 9616 1
* 9748 1
* 9752 5
= 10238 1
* 9747 1
+ 55 10240
* 9751 5
+ 218 10242
= 10243 1
+ 1 10240
+ 5 10242
= 10246 8
= 10242 1
* 9624 1
+ 10249 2776
* 9641 5
+ 10251 2665
= 10252 1
+ 9625 2776
+ 9642 2665
= 10255 9661
* 569 1
= 10257 4062
spec 66 252 1443
spec 10258 1 10259
refl 10254
law 10261
subst 10256 2776 2777 10260 10262
+ 1 2665
= 10252 10264
= 10251 1
* 127 2777
* 252 915
= 10268 1
* 4195 252
* 253 1
* 5 2776
= 10271 10272
spec 85 127 4191
spec 10273 252 10274
* 1862 252
* 4206 569
= 10277 4062
spec 2778 1 2779
refl 10276
law 10280
subst 10278 1862 4195 10279 10281
= 1 10277
* 2665 1
* 569 59
= 10284 10285
all 10286
spec 86 127 1443
spec 10287 1 10288
spec 4209 252 10289
subst 10283 10276 10267 10290 10281
subst 10269 10276 10270 10282 10291
subst 10269 10270 9625 10275 10292
* 127 2776
* 252 2665
= 10295 2776
refl 10294
law 10297
subst 10296 2776 2777 10260 10298
* 9641 1
* 252 10257
= 10300 10301
spec 10287 252 10288
spec 10302 1 10303
subst 10266 10294 10267 10299 10304
subst 10266 10267 9625 10293 10305
refl 10250
law 10307
subst 10265 10249 9625 10306 10308
subst 10253 10254 9755 10263 10309
* 9751 1
+ 10300 10257
= 10311 10312
* 9909 1
* 9680 1
+ 10315 59
= 10314 10316
all 10317
spec 80 9624 1443
spec 10318 252 10319
spec 10313 1 10320
subst 10248 10250 9755 10310 10321
refl 10245
law 10323
subst 10247 10240 9755 10322 10324
+ 1 10242
= 10243 10326
refl 10241
law 10328
subst 10327 55 1 2487 10329
subst 10244 10245 9756 10325 10330
* 9752 1
+ 55 10311
= 10332 10333
spec 5901 9747 5902
spec 10334 1 10335
subst 10239 10241 9756 10331 10336
= 9616 64
subst 10338 7802 9748 9984 9619
subst 10236 10237 9756 10337 10339
refl 10233
law 10341
subst 10235 8393 9756 10340 10342
+ 1 9616
= 9622 10344
= 9613 1
= 9613 5909
= 9612 1
= 9612 70
refl 9606
law 10350
subst 10349 7802 9748 9984 10351
subst 10348 9782 9636 9826 10352
refl 9607
law 10354
subst 10347 9606 9636 10353 10355
subst 10346 9664 9629 9702 10356
+ 9607 8393
refl 10358
law 10359
subst 10345 9607 9629 10357 10360
subst 9623 10233 10000 10343 10361
subst 9623 10000 9632 10232 10362
subst 9623 9632 9600 9999 10363
subst 9615 8393 17 9621 10364
subst 9605 9607 569 9611 10365
mp 9601 9602 10366
intro 10367
mp 9598 1443 10368
intro 10369
gen 10370
mp 9592 1443 10371
intro 10372
dne 10373
mp 9589 1443 10374
intro 10375
gen 10376
mp 522 9584 10377
intro 10378
dne 10379
mp 536 9578 10380
intro 10381
intro 10382
intro 10383
gen 10384
gen 10385
gen 10386
gen 10387
gen 10388
mp 546 9571 10389
intro 10390
+ 3921 17
* 723 10392
+ 112 10393
= 10394 1
* 1 5727
* 17 112
* 1 10397
* 112 112
* 17 10399
* 1 10400
+ 17 10397
+ 5 10402
+ 10401 10403
+ 10398 10404
+ 10396 10405
+ 64 10406
* 5 10392
+ 10408 112
* 10409 618
+ 10410 17
= 1 10411
= 10411 1
+ 10401 10402
+ 10398 10414
+ 10396 10415
+ 64 10416
+ 10417 5
* 5 17
* 5 5732
* 5 2488
* 127 127
* 112 10422
* 5 10423
+ 112 2488
+ 10424 10425
+ 10421 10426
+ 10420 10427
+ 10419 10428
+ 10429 17
= 10430 1
+ 10416 5
+ 64 10432
+ 10428 17
+ 10419 10434
+ 10419 1
= 10435 10436
= 10434 1
+ 10415 5
+ 10396 10439
+ 10427 17
+ 10420 10441
+ 10420 1
= 10442 10443
= 10441 1
+ 10414 5
+ 10398 10446
+ 10426 17
+ 10421 10448
+ 10421 1
= 10449 10450
= 10448 1
+ 10402 5
+ 10401 10453
+ 10425 17
+ 10424 10455
+ 10424 1
= 10456 10457
= 10455 1
+ 5 10397
+ 17 10460
+ 112 25
+ 17 113
= 10462 10463
spec 4325 5 4326
spec 10464 10397 10465
+ 10397 5
+ 17 10467
+ 2488 17
+ 112 10469
= 10470 113
+ 2488 1
+ 1 2488
= 10472 10473
spec 15 10397 1443
spec 10474 5 10475
refl 10468
law 10477
subst 10471 10467 10460 10476 10478
+ 10425 1
+ 112 10472
= 10480 10481
spec 4344 10397 4345
spec 10482 5 10483
subst 10459 10468 10461 10479 10484
subst 10459 10461 10403 10466 10485
refl 10454
law 10487
subst 10458 10453 10403 10486 10488
+ 10426 1
+ 10424 10480
= 10490 10491
* 252 252
* 127 10493
* 17 10494
+ 10495 5
+ 10496 1
+ 10495 8
= 10497 10498
all 10499
spec 23 10401 1443
spec 10500 10402 10501
spec 10492 5 10502
subst 10452 10454 10404 10489 10503
refl 10447
law 10505
subst 10451 10446 10404 10504 10506
+ 10427 1
+ 10421 10490
= 10508 10509
* 17 9624
+ 10511 5
+ 10512 1
+ 10511 8
= 10513 10514
all 10515
spec 23 10398 1443
spec 10516 10414 10517
spec 10510 5 10518
subst 10445 10447 10405 10507 10519
refl 10440
law 10521
subst 10444 10439 10405 10520 10522
+ 10428 1
+ 10420 10508
= 10524 10525
* 17 854
+ 10527 5
+ 10528 1
+ 10527 8
= 10529 10530
all 10531
spec 23 10396 1443
spec 10532 10415 10533
spec 10526 5 10534
subst 10438 10440 10406 10523 10535
refl 10433
law 10537
subst 10437 10432 10406 10536 10538
+ 10429 1
+ 10419 10524
= 10540 10541
+ 10467 1
+ 10397 8
= 10543 10544
all 10545
spec 23 64 1443
spec 10546 10416 10547
spec 10542 5 10548
subst 10431 10433 10407 10539 10549
= 10411 42
= 10410 1
+ 10398 17
+ 64 10553
* 10554 4263
+ 10421 112
+ 10419 10556
* 10557 4317
= 10558 1
+ 64 10396
+ 10560 10415
+ 10419 10420
+ 10562 1
+ 10419 10443
= 10563 10564
spec 10546 10396 10547
spec 10565 10415 10566
* 64 4263
* 10553 4263
+ 10568 10569
* 10419 4317
* 10556 4317
+ 10571 10572
= 10573 1
+ 10560 10569
+ 10562 10572
= 10576 10563
= 10572 1
+ 10398 10401
+ 10579 10402
+ 10421 10424
+ 10581 1
+ 10421 10457
= 10582 10583
spec 10516 10401 10517
spec 10584 10402 10585
* 10398 4263
* 17 4263
+ 10587 10588
* 10421 4317
* 112 4317
+ 10590 10591
= 10592 1
+ 10579 10588
+ 10581 10591
= 10595 10582
= 10591 1
+ 9794 10397
+ 2424 2488
= 10599 10473
spec 53 17 1443
refl 10598
law 10602
subst 10600 9794 17 10601 10603
* 112 289
+ 2424 311
= 10605 10606
* 127 8
+ 2657 1862
= 10608 10609
all 10610
spec 74 17 1443
spec 10611 51 10612
spec 10607 112 10613
subst 10597 10598 10402 10604 10614
refl 10594
law 10616
subst 10596 10588 10402 10615 10617
+ 1 10591
= 10592 10619
= 10590 1
* 10398 51
* 10398 112
+ 10622 10623
* 10421 51
* 10421 127
+ 10625 10626
= 10627 1
+ 10398 10623
+ 10421 10626
= 10630 10450
= 10626 1
* 10397 112
* 1 10633
* 2488 127
* 5 10635
= 10636 59
* 2488 1
* 112 1862
= 10638 10639
all 4205
spec 86 17 1443
spec 10641 112 10642
spec 10640 112 10643
refl 10634
law 10645
subst 10637 10633 10400 10644 10646
* 10421 1
* 5 10638
= 10648 10649
spec 85 10397 4191
spec 10650 112 10651
subst 10632 10634 10401 10647 10652
refl 10629
law 10654
subst 10631 10623 10401 10653 10655
+ 1 10626
= 10627 10657
spec 53 10398 1443
refl 10624
law 10660
subst 10658 10622 10398 10659 10661
subst 10628 10629 10579 10656 10662
* 10421 289
+ 10625 10648
= 10664 10665
* 10511 8
* 10511 5
* 10511 1
+ 10668 10669
= 10667 10670
all 10671
spec 74 10398 1443
spec 10672 51 10673
spec 10666 112 10674
subst 10621 10624 10579 10663 10675
refl 10589
law 10677
subst 10620 10587 10579 10676 10678
subst 10593 10594 10580 10618 10679
* 10556 1
+ 10648 311
= 10681 10682
* 10512 1
+ 10669 59
= 10684 10685
all 10686
spec 80 10398 1443
spec 10687 17 10688
spec 10683 4263 10689
subst 10578 10589 10580 10680 10690
subst 10578 10580 10415 10586 10691
refl 10575
law 10693
subst 10577 10569 10415 10692 10694
+ 1 10572
= 10573 10696
= 10571 1
* 64 51
* 64 112
+ 10699 10700
* 10419 51
* 10419 127
+ 10702 10703
= 10704 1
+ 64 10700
+ 10419 10703
= 10707 10436
* 10419 1
* 5 70
= 10709 10710
spec 85 5 4191
spec 10711 112 10712
refl 10706
law 10714
subst 10708 10700 10396 10713 10715
+ 1 10703
= 10704 10717
spec 53 64 1443
refl 10701
law 10720
subst 10718 10699 64 10719 10721
subst 10705 10706 10560 10716 10722
* 10419 289
+ 10702 10709
= 10724 10725
* 10397 8
* 10397 5
* 10397 1
+ 10728 10729
= 10727 10730
all 10731
spec 74 64 1443
spec 10732 51 10733
spec 10726 112 10734
subst 10698 10701 10560 10723 10735
refl 10570
law 10737
subst 10697 10568 10560 10736 10738
subst 10574 10575 10561 10695 10739
* 10557 1
+ 10709 10681
= 10741 10742
* 10467 1
+ 10729 59
= 10744 10745
all 10746
spec 80 64 1443
spec 10747 10553 10748
spec 10743 4263 10749
subst 10559 10570 10561 10740 10750
subst 10559 10561 10417 10567 10751
* 10554 356
* 10557 618
= 10754 10741
refl 10753
law 10756
subst 10755 356 4263 5929 10757
* 1 618
= 10410 10759
= 10409 1
+ 64 10398
+ 10762 17
+ 10419 10421
+ 10764 1
+ 10419 10450
= 10765 10766
spec 10546 10398 10547
spec 10767 17 10768
= 10409 4289
= 10408 1
* 1 10460
* 5 25
+ 10419 59
= 10773 10774
spec 73 5 9844
spec 10775 10397 10776
= 10408 59
= 10392 1
= 10392 42
spec 4196 17 4197
refl 502
law 10782
subst 10780 406 10397 10781 10783
subst 10779 10467 10460 10476 10784
refl 505
law 10786
subst 10778 502 10460 10785 10787
subst 10771 10772 10762 10777 10788
refl 506
law 10790
subst 10770 505 10762 10789 10791
subst 10761 10763 10554 10769 10792
refl 507
law 10794
subst 10760 506 10554 10793 10795
subst 10552 10753 10555 10758 10796
subst 10552 10555 10417 10752 10797
refl 508
law 10799
subst 10551 507 10417 10798 10800
subst 10413 10418 10407 10550 10801
subst 10412 508 10407 10802 10800
+ 10401 10460
+ 10398 10804
+ 10396 10805
+ 64 10806
+ 17 10807
+ 17 2488
+ 10424 10809
+ 10421 10810
+ 10420 10811
+ 10419 10812
+ 112 10813
= 10814 1
+ 17 10806
+ 64 10816
+ 112 10812
+ 10419 10818
= 10819 10436
= 10818 1
+ 17 10805
+ 10396 10822
+ 112 10811
+ 10420 10824
= 10825 10443
= 10824 1
+ 17 10804
+ 10398 10828
+ 112 10810
+ 10421 10830
= 10831 10450
= 10830 1
+ 10401 10461
+ 112 10809
+ 10424 10835
= 10836 10457
refl 10834
law 10838
subst 10837 10461 10403 10466 10839
+ 112 10457
+ 10424 113
= 10841 10842
spec 4325 10401 4326
spec 10843 10460 10844
subst 10833 10834 10404 10840 10845
refl 10829
law 10847
subst 10832 10828 10404 10846 10848
+ 112 10450
+ 10421 113
= 10850 10851
spec 4325 10398 4326
spec 10852 10804 10853
subst 10827 10829 10405 10849 10854
refl 10823
law 10856
subst 10826 10822 10405 10855 10857
+ 112 10443
+ 10420 113
= 10859 10860
spec 4325 10396 4326
spec 10861 10805 10862
subst 10821 10823 10406 10858 10863
refl 10817
law 10865
subst 10820 10816 10406 10864 10866
+ 112 10436
+ 10419 113
= 10868 10869
spec 4325 64 4326
spec 10870 10806 10871
subst 10815 10817 10407 10867 10872
= 10394 113
= 10393 1
+ 1 1036
+ 51 10876
* 10877 10460
+ 5 2548
+ 51 10879
* 10880 10809
= 10881 1
+ 10396 10579
+ 64 10883
+ 10460 10884
+ 10420 10581
+ 10419 10886
+ 10809 10887
= 10888 1
+ 10401 10397
+ 10398 10890
+ 10396 10891
+ 64 10892
+ 5 10893
+ 10424 2488
+ 10421 10895
+ 10420 10896
+ 10419 10897
+ 17 10898
= 10899 1
+ 5 10892
+ 64 10901
+ 17 10897
+ 10419 10903
= 10904 10436
= 10903 1
+ 5 10891
+ 10396 10907
+ 17 10896
+ 10420 10909
= 10910 10443
= 10909 1
+ 5 10890
+ 10398 10913
+ 17 10895
+ 10421 10915
= 10916 10450
+ 17 10457
+ 10424 25
= 10918 10919
spec 10031 10401 10032
spec 10920 10397 10921
refl 10914
law 10923
subst 10917 10913 10804 10922 10924
+ 17 10450
+ 10421 25
= 10926 10927
spec 10031 10398 10032
spec 10928 10890 10929
subst 10912 10914 10805 10925 10930
refl 10908
law 10932
subst 10911 10907 10805 10931 10933
+ 17 10443
+ 10420 25
= 10935 10936
spec 10031 10396 10032
spec 10937 10891 10938
subst 10906 10908 10806 10934 10939
refl 10902
law 10941
subst 10905 10901 10806 10940 10942
+ 17 10436
+ 10419 25
= 10944 10945
spec 10031 64 10032
spec 10946 10892 10947
subst 10900 10902 10807 10943 10948
+ 10397 10884
+ 5 10950
+ 2488 10887
+ 17 10952
= 10953 25
= 10952 1
+ 10397 10883
+ 64 10956
+ 2488 10886
+ 10419 10958
= 10959 10436
= 10958 1
+ 10397 10579
+ 10396 10962
+ 2488 10581
+ 10420 10964
= 10965 10443
= 10964 1
+ 10397 10401
+ 10398 10968
+ 2488 10424
+ 10421 10970
= 10971 10450
spec 10474 10401 10475
refl 10969
law 10974
subst 10972 10968 10890 10973 10975
+ 2488 10450
+ 10421 10472
= 10977 10978
+ 9624 8
+ 9624 1
+ 5 10981
= 10980 10982
all 10983
spec 34 10397 1443
spec 10984 10398 10985
spec 10979 10401 10986
subst 10967 10969 10891 10976 10987
refl 10963
law 10989
subst 10966 10962 10891 10988 10990
+ 2488 10443
+ 10420 10472
= 10992 10993
spec 10984 10396 10985
spec 10994 10579 10995
subst 10961 10963 10892 10991 10996
refl 10957
law 10998
subst 10960 10956 10892 10997 10999
+ 2488 10436
+ 10419 10472
= 11001 11002
spec 10984 64 10985
spec 11003 10883 11004
subst 10955 10957 10893 11000 11005
refl 10951
law 11007
subst 10954 10950 10893 11006 11008
+ 10809 1
+ 17 10472
= 11010 11011
spec 9698 10397 9699
spec 11012 10884 11013
subst 10889 10951 10894 11009 11014
subst 10889 10894 10807 10949 11015
* 51 10460
* 10876 10460
+ 11017 11018
* 51 10809
* 10879 10809
+ 11020 11021
= 11022 1
+ 10460 11018
+ 10809 11021
= 11025 11010
= 11021 1
+ 10396 10401
+ 10762 11028
+ 10420 10424
+ 10764 11030
= 11031 1
+ 10398 11028
+ 64 11033
+ 10421 11030
+ 10419 11035
= 11036 10436
+ 10421 10443
+ 10420 10450
= 11038 11039
+ 10511 1
+ 5 11041
= 10514 11042
all 11043
spec 34 10398 1443
spec 11044 10396 11045
spec 11040 10401 11046
refl 11034
law 11048
subst 11037 11033 10883 11047 11049
spec 10767 11028 10768
subst 11032 11034 10884 11050 11051
* 1036 10460
+ 10772 11053
* 5 10809
* 2548 10809
+ 11055 11056
= 11057 1
+ 10762 11053
+ 10764 11056
= 11060 10765
= 11056 1
* 1036 5
* 1036 10397
+ 11063 11064
* 2548 17
* 2548 2488
+ 11066 11067
= 11068 1
+ 10396 11064
+ 10420 11067
= 11071 10443
= 11067 1
* 112 10397
* 1 11074
* 127 2488
* 5 11076
= 11077 59
= 11076 1
* 406 112
* 3921 127
= 11081 4195
refl 11080
law 11083
subst 11082 406 10397 10781 11084
= 1 11081
* 3921 1
* 127 311
= 11087 11088
spec 4210 17 4211
spec 11089 112 11090
subst 11086 11080 11074 11091 11084
subst 11079 11080 10633 11085 11092
subst 11079 10633 10400 10644 11093
refl 11075
law 11095
subst 11078 11074 10400 11094 11096
spec 4190 10397 4192
subst 11073 11075 10401 11097 11098
refl 11070
law 11100
subst 11072 11064 10401 11099 11101
+ 1 11067
= 11068 11103
= 11066 1
* 1 148
* 5 146
= 11107 59
refl 11106
law 11109
subst 11108 148 5727 5740 11110
spec 4190 5 4192
subst 11105 11106 10396 11111 11112
refl 11065
law 11114
subst 11104 11063 10396 11113 11115
subst 11069 11070 11028 11102 11116
* 2548 25
+ 11066 4188
= 11118 11119
* 2525 8
* 2525 5
* 2525 1
+ 11122 11123
= 11121 11124
all 11125
spec 74 1036 1443
spec 11126 5 11127
spec 11120 10397 11128
subst 11062 11065 11028 11117 11129
refl 11059
law 11131
subst 11061 11053 11028 11130 11132
+ 1 11056
= 11057 11134
refl 11054
law 11136
subst 11135 10772 10762 10777 11137
subst 11058 11059 11029 11133 11138
* 10879 1
+ 59 4188
= 11140 11141
spec 79 1036 9870
spec 11142 10460 11143
subst 11027 11054 11029 11139 11144
subst 11027 11029 10884 11052 11145
refl 11024
law 11147
subst 11026 11018 10884 11146 11148
+ 1 11021
= 11022 11150
= 11020 1
* 51 10397
+ 218 11153
* 51 2488
+ 2552 11155
= 11156 1
+ 5 11153
+ 17 11155
= 11159 25
spec 56 10397 1443
refl 11158
law 11162
subst 11160 11153 10397 11161 11163
+ 1 11155
= 11156 11165
refl 11154
law 11167
subst 11166 218 5 2610 11168
subst 11157 11158 10460 11164 11169
* 51 25
+ 2552 55
= 11171 11172
* 51 8
+ 218 55
= 11174 11175
all 11176
spec 74 51 1443
spec 11177 5 11178
spec 11173 10397 11179
subst 11152 11154 10460 11170 11180
refl 11019
law 11182
subst 11151 11017 10460 11181 11183
subst 11023 11024 10885 11149 11184
* 10880 1
+ 55 11140
= 11186 11187
spec 5901 10876 5902
spec 11188 10460 11189
subst 10882 11019 10885 11185 11190
subst 10882 10885 10807 11016 11191
* 10877 502
* 10880 10392
= 11194 11186
refl 11193
law 11196
subst 11195 502 10460 10785 11197
* 1 10392
= 10393 11199
= 723 1
+ 10876 51
+ 10879 51
= 11203 1
+ 51 1036
+ 1 11205
+ 5 289
+ 51 8
= 11207 11208
spec 34 1 1443
spec 33 51 11210
spec 11209 1036 11211
+ 1036 51
+ 1 11213
+ 2548 51
+ 5 11215
= 11216 8
+ 2548 1
+ 1 2548
= 11218 11219
spec 15 1036 1443
spec 11220 51 11221
refl 11214
law 11223
subst 11217 11213 11205 11222 11224
+ 10879 1
+ 5 11218
= 11226 11227
spec 22 1036 9741
spec 11228 51 11229
subst 11204 11214 11206 11225 11230
subst 11204 11206 10877 11212 11231
s 10876
= 1 11203
+ 10876 0
s 11235
+ 10879 0
s 11237
= 11238 193
add0 10876
law 11240
refl 11236
law 11242
subst 11239 11235 10876 11241 11243
addS 10876 0
law 11245
subst 11204 11236 11233 11244 11246
refl 11202
law 11248
subst 11234 11202 11233 11247 11249
= 723 193
= 625 1
* 4263 1
* 4317 5
= 11254 1
+ 55 311
+ 218 2657
= 11257 1
+ 1 311
+ 5 2657
= 11260 8
refl 11259
law 11262
subst 11261 311 1036 4198 11263
+ 1 2657
= 11257 11265
refl 11256
law 11267
subst 11266 55 1 2487 11268
subst 11258 11259 10876 11264 11269
spec 5897 1 5903
subst 11255 11256 10876 11270 11271
= 625 64
refl 361
law 11274
subst 11273 356 4263 5929 11275
subst 11252 11253 10876 11272 11276
refl 501
law 11278
subst 11251 361 10876 11277 11279
subst 11201 11233 11202 11250 11280
subst 11201 11202 10877 11232 11281
refl 503
law 11283
subst 11200 501 10877 11282 11284
subst 10875 11193 10878 11198 11285
subst 10875 10878 10807 11192 11286
refl 504
law 11288
subst 10874 503 10807 11287 11289
subst 10395 10808 10407 10873 11290
subst 10395 10407 508 10803 11291
gen 11292
gen 11293
gen 11294
gen 11295
mp 513 10391 11296
intro 11297
imp 480 9144
all 11299
imp 11300 89
all 11301
imp 11302 89
imp 204 11303
all 11304
spec 11304 1 1443
spec 92 1 1443
mp 92 11306 11307
intro 11308
imp 360 9144
all 11310
imp 11311 89
all 11312
imp 11313 89
imp 436 11314
imp 11304 11315
all 11316
= 7 0
imp 11318 89
all 11319
imp 11320 89
imp 11321 491
all 11322
imp 11323 89
all 11324
imp 11325 89
imp 97 11326
ind 11304
* 6 112
s 11329
* 11330 1
* 238 0
s 11332
= 11331 11333
imp 11334 89
all 11335
imp 11336 89
imp 11321 11337
all 11338
spec 11324 0 1443
spec 181 1 1443
imp 97 186
imp 236 11342
= 722 17
imp 11344 89
all 11345
imp 11346 89
imp 108 1541
imp 11347 11348
all 11349
spec 125 193 1443
spec 11350 0 11351
spec 11343 1 11352
mp 11321 11353 1443
mp 97 11354 4961
mp 180 11341 11355
intro 11356
dne 11357
intro 11358
gen 11359
mp 11339 11340 11360
intro 11361
intro 11362
mp 11327 11328 11363
spec 8352 5 8353
mp 102 11365 8355
mp 436 11366 1443
mp 204 1443 11367
= 7 618
imp 11369 89
all 11370
imp 11371 89
* 7833 17
s 11373
= 9154 11374
imp 11375 89
all 11376
imp 11377 89
imp 11372 11378
all 11379
imp 11380 89
all 11381
imp 11382 89
* 441 5
= 11384 9366
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
= 113 112
imp 11391 89
all 11392
imp 11393 89
* 571 5
= 11395 9377
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 9135 11402
imp 9305 11403
imp 7831 11404
imp 1227 11405
imp 7404 7877
imp 302 11407
all 11408
* 742 5
s 9402
= 11410 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 436 11418
imp 7958 11419
imp 11409 11420
imp 2827 11421
all 11422
= 59 747
imp 11424 89
all 11425
imp 11426 89
imp 421 11427
imp 302 11428
all 11429
* 775 5
* 7102 1
s 11432
= 11431 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 436 11440
imp 432 11441
imp 11430 11442
imp 2892 11443
all 11444
all 11445
spec 457 112 1443
spec 11446 17 11447
spec 11423 17 11448
spec 11406 5 11449
mp 417 11450 1443
mp 428 11451 1443
spec 92 17 1443
mp 11394 11452 11453
mp 797 11454 1443
= 7 620
imp 11456 89
all 11457
imp 11458 89
* 9507 17
s 11460
= 9539 11461
imp 11462 89
all 11463
imp 11464 89
imp 11459 11465
all 11466
imp 11467 89
all 11468
imp 11469 89
= 7 846
imp 11471 89
all 11472
imp 11473 89
* 8102 1
* 8133 17
s 11476
= 11475 11477
imp 11478 89
all 11479
imp 11480 89
imp 11474 11481
all 11482
imp 11483 89
all 11484
imp 11485 89
* 127 11461
+ 11487 17
* 9507 11488
s 11489
= 9539 11490
imp 11491 89
all 11492
imp 11493 89
imp 11459 11494
all 11495
* 17 9366
+ 11497 1
spec 11484 11498 1443
* 775 1
= 11500 5
imp 11501 89
all 11502
imp 11503 89
s 9616
* 9203 11505
* 112 11505
+ 11507 5
* 7833 11508
s 11509
= 1 11490
* 9507 1
s 11512
* 127 11513
+ 11514 1
* 9507 11515
s 11516
* 9509 11513
= 11517 11518
* 8133 1
s 11520
* 5 11521
+ 11522 1
* 8133 11523
s 11524
* 8133 5
s 11526
* 11527 11521
= 11525 11528
all 11529
spec 468 7833 1443
spec 11530 112 11531
spec 11519 5 11532
refl 11510
law 11534
subst 11511 11510 11506 11533 11535
= 1 127
imp 11537 89
* 9509 11461
= 9539 11539
imp 11540 89
all 11541
imp 11542 89
* 8133 252
s 11544
= 11500 11545
imp 11546 89
all 11547
imp 11548 89
* 11545 5
= 11500 11550
imp 11551 89
all 11552
imp 11553 89
imp 11549 11554
= 9459 17
imp 11556 89
all 11557
imp 11558 89
= 9459 69
imp 11560 89
all 11561
imp 11562 89
imp 11559 11563
all 11564
* 193 569
s 11566
spec 322 11567 1443
spec 11565 9203 11568
spec 11555 11505 11569
= 7 252
imp 11571 89
all 11572
imp 11573 89
= 11475 11545
imp 11575 89
all 11576
imp 11577 89
imp 9536 11578
spec 11579 1 1443
spec 209 127 9089
spec 325 1 1443
spec 324 127 11582
mp 11459 11583 1443
mp 7249 11581 11584
mp 11538 11585 1443
mp 11574 11580 11586
mp 9543 11570 11587
mp 11543 1443 11588
intro 11589
* 8133 112
s 11591
* 11545 11592
= 11475 11593
imp 11594 89
all 11595
imp 11596 89
subst 1400 1 127 1443 3323
* 846 747
s 11599
* 11600 1
= 11601 5
imp 11602 89
all 11603
imp 11604 89
* 11505 9203
= 1 11539
* 9509 1
* 1 9509
= 11608 11609
spec 66 9203 1443
spec 11610 11505 11611
refl 11506
law 11613
subst 11607 11506 11606 11612 11614
* 7072 1
= 11616 11461
imp 11617 89
all 11618
imp 11619 89
= 11601 11592
imp 11621 89
all 11622
imp 11623 89
* 11592 5
= 11601 11625
imp 11626 89
all 11627
imp 11628 89
imp 11624 11629
* 2228 780
s 11631
* 11632 1
= 11633 17
imp 11634 89
all 11635
imp 11636 89
= 11633 69
imp 11638 89
all 11639
imp 11640 89
imp 11637 11641
all 11642
spec 322 7043 1443
spec 11643 11505 11644
spec 11630 9203 11645
* 7043 17
= 11647 11505
spec 11618 17 1443
mp 11648 11649 1443
intro 11650
mp 11620 11646 11651
subst 11605 11606 11506 11615 11652
subst 11597 127 1 11598 11653
mp 11543 1443 11654
intro 11655
mp 11538 11590 11656
intro 11657
dne 11658
subst 11504 11506 11510 11536 11659
intro 11660
gen 11661
mp 11496 11499 11662
intro 11663
mp 11486 1443 11664
intro 11665
gen 11666
mp 11387 1443 11667
intro 11668
dne 11669
mp 11470 1443 11670
intro 11671
gen 11672
mp 11390 11455 11673
intro 11674
dne 11675
mp 11383 1443 11676
intro 11677
gen 11678
mp 11302 11368 11679
intro 11680
dne 11681
intro 11682
intro 11683
gen 11684
mp 11317 11364 11685
mp 11305 11309 11686
intro 11687
intro 11688
gen 11689
gen 11690
mp 500 11298 11691
intro 11692
* 17 5693
+ 11694 5
* 112 11695
s 11696
= 11697 1
* 17 17
* 5 11699
* 1 11700
+ 5906 10419
+ 11701 11702
+ 51 11703
s 406
* 11705 5693
= 1 11706
= 11706 1
+ 51 10419
+ 51 5906
* 11709 11710
+ 51 10397
* 11712 5728
= 11713 1
+ 11701 10419
+ 11710 11715
* 5 10400
+ 11717 10397
+ 5728 11718
= 11719 1
+ 5906 11715
+ 51 11721
+ 5727 11718
+ 51 11723
= 11724 289
+ 11717 1
+ 5727 11726
+ 5727 1
+ 11717 11728
= 11727 11729
+ 5732 8
+ 5 5733
= 11731 11732
all 11733
spec 34 5906 1443
spec 11734 11701 11735
spec 11730 10419 11736
refl 11722
law 11738
subst 11725 11721 11703 11737 11739
+ 5728 1
+ 51 11728
= 11741 11742
+ 2583 1
= 11744 11208
all 11745
spec 23 51 1443
spec 11746 5906 11747
spec 11743 11715 11748
subst 11720 11722 11704 11740 11749
* 51 11710
* 10419 11710
+ 11751 11752
* 51 5728
* 10397 5728
+ 11754 11755
= 11756 1
+ 11710 11752
+ 5728 11755
= 11759 11741
= 11755 1
+ 10419 11701
+ 10397 1
+ 1 10397
= 11763 11764
spec 15 10419 1443
spec 11765 11701 11766
* 10419 5906
+ 10702 11768
* 10397 51
* 10397 5727
+ 11770 11771
= 11772 1
+ 10419 11768
+ 10397 11771
= 11775 11763
= 11771 1
* 1 11699
* 5 11778
* 5 10399
* 17 11780
= 11781 1
* 64 11699
spec 10711 11699 10712
* 59 11699
* 69 10399
* 1 10399
= 11786 11787
= 70 5906
spec 66 5 1443
spec 11789 1 11790
refl 11785
law 11792
subst 11788 59 64 11791 11793
= 1 11786
* 148 1
* 112 59
= 11796 11797
all 11798
spec 86 5 1443
spec 11799 1 11800
spec 84 11699 11801
subst 11795 11785 11779 11802 11793
subst 11782 11785 11783 11794 11803
subst 11782 11783 11701 11784 11804
* 17 5906
* 5 11806
* 112 5727
* 17 11808
= 11809 70
= 11808 1
* 5906 17
* 5727 1
* 5 311
= 11813 11814
spec 85 17 4191
spec 11815 17 11816
* 70 17
* 148 112
= 11819 1036
= 311 1036
spec 66 17 1443
spec 11821 1 11822
refl 11818
law 11824
subst 11820 70 5906 11823 11825
= 1 11819
spec 10641 1 10642
spec 11798 17 11828
subst 11827 11818 11806 11829 11825
subst 11811 11818 11812 11826 11830
subst 11811 11812 11778 11817 11831
refl 11807
law 11833
subst 11810 11806 11778 11832 11834
* 17 311
= 10729 11836
spec 11799 17 11800
spec 11837 5906 11838
subst 11777 11807 11779 11835 11839
subst 11777 11779 11701 11805 11840
refl 11774
law 11842
subst 11776 11768 11701 11841 11843
+ 1 11771
= 11772 11845
spec 53 10419 1443
refl 11769
law 11848
subst 11846 10702 10419 11847 11849
subst 11773 11774 11762 11844 11850
* 10397 289
+ 11770 10729
= 11852 11853
* 2488 8
* 2488 5
+ 11856 10638
= 11855 11857
all 11858
spec 74 10419 1443
spec 11859 51 11860
spec 11854 5906 11861
subst 11761 11769 11762 11851 11862
subst 11761 11762 11715 11767 11863
refl 11758
law 11865
subst 11760 11752 11715 11864 11866
+ 1 11755
= 11756 11868
= 11754 1
* 51 5906
+ 2408 11871
* 51 5727
+ 2408 11873
= 11874 1
+ 51 11871
+ 51 11873
= 11877 289
spec 56 5906 1443
refl 11876
law 11880
subst 11878 11871 5906 11879 11881
+ 1 11873
= 11874 11883
refl 11872
law 11885
subst 11884 2408 51 2409 11886
subst 11875 11876 11710 11882 11887
* 51 289
+ 2408 55
= 11889 11890
spec 11177 51 11178
spec 11891 5906 11892
subst 11870 11872 11710 11888 11893
refl 11753
law 11895
subst 11869 11751 11710 11894 11896
subst 11757 11758 11716 11867 11897
* 11712 1
+ 55 10729
= 11899 11900
spec 5901 10419 5902
spec 11901 11710 11902
subst 11714 11753 11716 11898 11903
subst 11714 11716 11704 11750 11904
* 11709 459
* 11712 5693
= 11907 11899
= 5693 1
+ 5906 51
+ 1 5727
= 11728 11911
spec 15 5906 1443
spec 11912 51 11913
s 5906
= 1 5731
= 5731 1
+ 5906 0
s 11918
= 5751 193
add0 5906
law 11921
refl 11919
law 11923
subst 11920 11918 5906 11922 11924
addS 5906 0
law 11926
subst 11917 11919 11915 11925 11927
refl 11910
law 11929
subst 11916 11910 11915 11928 11930
= 5693 193
refl 459
law 11933
subst 11932 70 5906 11823 11934
subst 11909 11915 11910 11931 11935
subst 11909 11910 11710 11914 11936
refl 11906
law 11938
subst 11908 459 11710 11937 11939
* 1 5693
= 11706 11941
= 11705 1
+ 10419 51
spec 11765 51 11766
s 10419
+ 10397 51
= 1 11947
= 11947 1
+ 10419 0
s 11950
+ 10397 0
s 11952
= 11953 193
add0 10419
law 11955
refl 11951
law 11957
subst 11954 11950 10419 11956 11958
addS 10419 0
law 11960
subst 11949 11951 11946 11959 11961
refl 11944
law 11963
subst 11948 11944 11946 11962 11964
= 11705 193
spec 11821 5 11822
refl 464
law 11968
subst 11966 69 10419 11967 11969
subst 11943 11946 11944 11965 11970
subst 11943 11944 11709 11945 11971
refl 465
law 11973
subst 11942 464 11709 11972 11974
subst 11708 11906 11711 11940 11975
subst 11708 11711 11704 11905 11976
subst 11707 465 11704 11977 11974
+ 11703 51
+ 5727 10397
+ 11717 11980
+ 11981 51
= 11982 1
+ 51 11702
+ 11701 11984
+ 11717 289
+ 51 11726
= 11986 11987
* 17 10423
+ 11989 8
+ 11989 1
+ 5 11991
= 11990 11992
all 11993
spec 34 11701 1443
spec 11994 51 11995
spec 11988 11702 11996
+ 11702 51
+ 11701 11998
+ 11980 51
+ 11717 12000
= 12001 11726
= 12000 1
+ 5906 11709
+ 5727 289
= 12005 11742
spec 11734 51 11735
spec 12006 10419 12007
+ 5906 11944
+ 5727 11947
= 12010 11728
refl 12009
law 12012
subst 12011 11944 11709 11945 12013
+ 11980 1
+ 5727 11763
= 12015 12016
+ 5732 5
+ 12018 1
= 12019 11731
all 12020
spec 23 5906 1443
spec 12021 10419 12022
spec 12017 51 12023
subst 12003 12009 12004 12014 12024
subst 12003 12004 11984 12008 12025
refl 11999
law 12027
subst 12002 11998 11984 12026 12028
+ 11981 1
+ 11717 12015
= 12030 12031
+ 11989 5
+ 12033 1
= 12034 11990
all 12035
spec 23 11701 1443
spec 12036 11702 12037
spec 12032 51 12038
subst 11983 11999 11985 12029 12039
subst 11983 11985 11704 11997 12040
s 11703
= 1 11982
+ 11703 0
s 12044
+ 11981 0
s 12046
= 12047 193
add0 11703
law 12049
refl 12045
law 12051
subst 12048 12044 11703 12050 12052
addS 11703 0
law 12054
subst 11983 12045 12042 12053 12055
refl 11979
law 12057
subst 12043 11979 12042 12056 12058
= 11697 193
= 11696 1
* 1 10419
+ 12062 5
+ 1 12063
* 17 12064
* 5 10397
+ 12066 17
+ 5 12067
* 112 12068
= 12069 1
* 17 12063
+ 70 12071
* 112 12067
+ 148 12073
= 12074 1
+ 5906 12071
+ 5727 12073
= 12077 11728
= 12073 1
* 17 12062
+ 12080 69
* 112 12066
+ 12082 406
= 12083 1
+ 11701 69
+ 11717 406
= 12086 11726
refl 12085
law 12088
subst 12087 69 10419 11967 12089
+ 1 406
= 12083 12091
= 12082 1
* 17 10419
* 1 12094
* 5 11074
= 12096 59
= 11074 1
* 10419 17
spec 11837 17 11838
* 69 17
= 11080 1036
refl 12101
law 12103
subst 12102 69 10419 11967 12104
= 1 11080
* 406 1
* 112 70
= 12107 12108
spec 10641 5 10642
spec 12109 17 12110
subst 12106 12101 12094 12111 12104
subst 12098 12101 12099 12105 12112
subst 12098 12099 11700 12100 12113
refl 12095
law 12115
subst 12097 12094 11700 12114 12116
* 5906 10419
spec 11815 10419 11816
* 70 10419
* 148 10397
= 12121 10398
refl 12120
law 12123
subst 12122 70 5906 11823 12124
= 1 12121
spec 11798 10419 11828
subst 12126 12120 12080 12127 12124
subst 12093 12120 12118 12125 12128
subst 12093 12118 12095 12119 12129
subst 12093 12095 11701 12117 12130
refl 12081
law 12132
subst 12092 12080 11701 12131 12133
subst 12084 12085 11715 12090 12134
+ 12066 1
* 112 12136
+ 12082 311
= 12137 12138
spec 10611 12062 10612
spec 12139 5 12140
subst 12079 12081 11715 12135 12141
refl 12076
law 12143
subst 12078 12071 11715 12142 12144
+ 1 12073
= 12074 12146
refl 12072
law 12148
subst 12147 70 5906 11823 12149
subst 12075 12076 11721 12145 12150
spec 10611 1 10612
spec 9807 12063 12152
subst 12070 12072 11721 12151 12153
subst 12070 11721 11703 11737 12154
= 11696 311
= 11695 1
+ 12063 1
+ 12067 5
= 12159 1
+ 12062 13
+ 12066 8
+ 5 12136
= 12162 12163
* 17 2488
+ 12165 8
+ 12165 1
+ 5 12167
= 12166 12168
all 12169
spec 34 12062 1443
spec 12170 1 12171
spec 12164 5 12172
+ 12062 8
+ 12066 18
= 12175 12136
refl 12174
law 12177
subst 12176 8 13 9989 12178
+ 12067 1
+ 12066 25
= 12180 12181
+ 12165 5
+ 12183 1
= 12184 12166
all 12185
spec 23 12062 1443
spec 12186 5 12187
spec 12182 1 12188
subst 12160 12174 12161 12179 12189
subst 12160 12161 12064 12173 12190
= 11695 13
= 11694 1
* 5 11710
* 17 5728
= 12195 1
+ 5 12062
spec 2587 12062 2588
* 5 5906
+ 1301 12199
* 17 5727
+ 9794 12201
= 12202 1
+ 5 12199
+ 17 12201
= 12205 25
= 12201 1
* 64 17
spec 10711 17 10712
* 59 17
* 69 112
= 12211 1036
refl 12210
law 12213
subst 12212 59 64 11791 12214
= 1 12211
spec 84 17 11801
subst 12216 12210 12199 12217 12214
subst 12207 12210 12208 12215 12218
subst 12207 12208 12062 12209 12219
refl 12204
law 12221
subst 12206 12199 12062 12220 12222
+ 1 12201
= 12202 12224
refl 12200
law 12226
subst 12225 1301 5 4014 12227
subst 12203 12204 12197 12223 12228
spec 9823 5906 9824
subst 12196 12200 12197 12229 12230
subst 12196 12197 12063 12198 12231
= 11694 70
refl 460
law 12234
subst 12233 459 11710 11937 12235
subst 12193 12194 12063 12232 12236
refl 461
law 12238
subst 12192 460 12063 12237 12239
subst 12157 12158 12064 12191 12240
refl 462
law 12242
subst 12156 461 12064 12241 12243
subst 12061 12065 11703 12155 12244
refl 463
law 12246
subst 12060 462 11703 12245 12247
subst 11698 12042 11979 12059 12248
subst 11698 11979 11704 12041 12249
subst 11698 11704 465 11978 12250
gen 12251
gen 12252
gen 12253
mp 469 11693 12254
intro 12255
* 6419 5
* 7043 1
s 12258
= 12257 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
= 58 252
imp 12267 89
all 12268
spec 7830 193 1443
spec 293 1 1443
mp 293 12270 12271
= 113 127
imp 12273 89
all 12274
imp 12275 89
imp 692 186
imp 7695 12277
spec 11350 17 11351
spec 12278 112 12279
+ 193 5
= 12281 17
spec 478 5 1443
+ 6 17
= 12284 1
+ 51 13
+ 168 5
= 1 12287
= 12287 1
+ 4261 5
= 12290 1
+ 51 18
= 12292 289
refl 11208
law 12294
subst 12293 8 13 9989 12295
+ 4261 1
+ 51 25
= 12297 12298
spec 11746 5 11747
spec 12299 1 12300
subst 12291 11208 12286 12296 12301
= 12287 13
refl 7
law 12304
subst 12303 6 2583 2617 12305
subst 12289 11744 12286 12302 12306
subst 12288 7 12286 12307 12305
+ 289 5
spec 11746 1 11747
spec 11745 5 12310
= 12284 42
= 6 1
spec 15 1 1443
spec 14 51 12314
= 1 2586
= 2586 1
+ 1 0
s 12318
= 2594 193
add0 1
law 12321
refl 12319
law 12323
subst 12320 12318 1 12322 12324
addS 1 0
law 12326
subst 12317 12319 193 12325 12327
refl 5738
law 12329
subst 12316 5738 193 12328 12330
subst 12313 5738 289 12315 12331
refl 12281
law 12333
subst 12312 193 289 12332 12334
subst 12285 12309 12286 12311 12335
subst 12285 12286 7 12308 12336
subst 12285 7 17 1443 12337
mp 12282 12283 12338
intro 12339
mp 480 12280 12340
mp 12276 12341 1443
mp 9135 12272 12342
* 7980 5
s 11616
= 12344 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
* 6419 1
* 6418 6418
* 6418 12354
s 12355
= 12353 12356
imp 12357 89
all 12358
= 289 6418
imp 12360 89
all 12361
imp 12362 89
spec 404 437 1443
= 289 625
imp 12365 89
all 12366
imp 12367 89
imp 302 12368
imp 9313 12369
spec 309 168 1443
spec 12370 252 12371
mp 9309 12372 9344
mp 2827 12373 1443
mp 12363 12364 12374
* 620 747
s 12376
* 12377 5
s 11601
= 12378 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
* 618 7979
* 5656 12387
+ 12388 5
* 7980 12389
= 12390 12345
imp 12391 89
all 12392
imp 12393 89
* 356 6418
* 1320 12395
+ 12396 1
spec 12384 12397 1443
* 6419 12397
* 7043 12396
s 12400
= 12399 12401
spec 12392 12396 1443
= 12390 1
* 6419 12396
+ 12405 12353
* 7980 12388
+ 12407 12344
= 12408 1
+ 12405 12356
* 7979 7979
* 7979 12411
s 12412
+ 12407 12413
= 12414 1
* 570 12396
s 12416
+ 12405 12417
* 6981 12388
s 12419
+ 12407 12420
= 12421 1
+ 6419 570
* 12423 12396
s 12424
+ 7980 6981
* 12426 12388
s 12427
* 1 12388
s 12429
= 12428 12430
= 1 7072
= 7072 1
+ 356 168
* 12434 569
s 12435
+ 618 356
* 12437 576
s 12438
= 12439 1
+ 6418 570
s 12441
= 1 12426
+ 7980 1
+ 7979 1
s 12445
= 12444 12446
spec 11 6418 1443
spec 12447 570 12448
refl 12423
law 12450
subst 12443 12423 12442 12449 12451
= 12439 193
* 12437 1
+ 628 361
= 12454 12455
+ 620 5
* 12457 1
+ 8580 59
= 12458 12459
all 12460
spec 80 356 1443
spec 12461 168 12462
spec 12456 569 12463
refl 12436
law 12465
subst 12453 12435 12441 12464 12466
subst 12440 12442 12423 12452 12467
s 4082
= 7072 12469
+ 356 17
s 12471
= 1 12437
addS 356 17
law 12474
refl 12434
law 12476
subst 12473 12434 12472 12475 12477
= 620 193
+ 618 112
= 1 12480
refl 12471
law 12482
subst 12481 12471 127 1443 12483
refl 618
law 12485
subst 12479 127 12471 12484 12486
subst 9960 12472 12434 12478 12487
refl 7043
law 12489
subst 12470 618 12434 12488 12490
subst 12433 12436 12423 12468 12491
subst 12432 7043 12423 12492 12490
refl 12425
law 12494
subst 12431 12423 7043 12493 12495
+ 12405 12416
s 12497
+ 12407 12419
s 12499
= 12500 193
= 1 12427
* 12426 1
* 7980 1
* 6981 1
+ 12504 12505
= 12503 12506
+ 12377 5
* 12508 1
* 12377 1
+ 12510 59
= 12509 12511
all 12512
spec 80 6419 1443
spec 12513 570 12514
spec 12507 12396 12515
refl 12424
law 12517
subst 12502 12424 12497 12516 12518
refl 12498
law 12520
subst 12501 12497 12424 12519 12521
addS 12405 12416
law 12523
subst 12422 12498 12425 12522 12524
subst 12422 12425 12401 12496 12525
+ 12407 193
= 12414 12527
= 1 12419
= 12419 1
* 168 1320
* 569 12395
* 12531 12532
* 576 12387
* 1 12534
= 12535 12412
* 356 5656
= 1 12537
= 12537 1
* 168 5
* 356 12540
* 356 17
* 618 12542
= 12543 628
refl 12541
law 12545
subst 12544 12540 569 1443 12546
+ 12066 5727
+ 10419 12548
+ 5 12549
= 1 12543
= 12543 1
+ 5 10419
* 4263 12553
* 4317 10402
= 12555 1
+ 12553 12548
+ 10402 1
+ 17 11763
= 12558 12559
spec 9698 10419 9699
spec 12560 12548 12561
* 51 12553
* 112 12553
+ 12563 12564
* 51 10402
* 127 10402
+ 12566 12567
= 12568 1
+ 12553 12564
+ 10402 12567
= 12571 12558
= 12567 1
+ 5727 12066
spec 5735 12066 5736
* 112 10419
+ 148 12576
* 127 10397
+ 146 12578
= 12579 1
+ 5727 12576
+ 5732 12578
= 12582 5733
= 12578 1
* 5 406
* 17 3921
= 12586 70
refl 12585
law 12588
subst 12587 406 10397 10781 12589
* 5727 17
* 5732 1
* 17 1862
= 12592 12593
spec 11799 112 11800
spec 12594 17 12595
* 148 17
* 146 112
= 12598 1036
refl 12597
law 12600
subst 12599 148 5727 5740 12601
= 1 12598
* 146 1
* 127 70
= 12604 12605
spec 4210 5 4211
spec 12606 17 12607
subst 12603 12597 12576 12608 12601
subst 12584 12597 12591 12602 12609
subst 12584 12591 12585 12596 12610
subst 12584 12585 12066 12590 12611
refl 12581
law 12613
subst 12583 12576 12066 12612 12614
+ 1 12578
= 12579 12616
refl 12577
law 12618
subst 12617 148 5727 5740 12619
subst 12580 12581 12574 12615 12620
* 127 25
+ 146 1862
= 12622 12623
* 252 8
+ 4206 2776
= 12625 12626
all 12627
spec 74 112 1443
spec 12628 5 12629
spec 12624 10419 12630
subst 12573 12577 12574 12621 12631
subst 12573 12574 12548 12575 12632
refl 12570
law 12634
subst 12572 12564 12548 12633 12635
+ 1 12567
= 12568 12637
= 12566 1
* 51 10419
+ 218 12640
+ 2552 11153
= 12642 1
+ 5 12640
+ 17 11153
= 12645 25
spec 56 10419 1443
refl 12644
law 12648
subst 12646 12640 10419 12647 12649
+ 1 11153
= 12642 12651
refl 12641
law 12653
subst 12652 218 5 2610 12654
subst 12643 12644 12553 12650 12655
spec 11173 10419 11179
subst 12639 12641 12553 12656 12657
refl 12565
law 12659
subst 12638 12563 12553 12658 12660
subst 12569 12570 12557 12636 12661
spec 5897 12553 5903
subst 12556 12565 12557 12662 12663
subst 12556 12557 12550 12562 12664
* 4263 12540
* 4317 12542
= 12667 5895
= 12542 1
* 4261 5
* 4263 17
= 12671 1
+ 218 69
+ 2552 406
= 12674 1
+ 5 69
+ 17 406
= 12677 25
refl 12676
law 12679
subst 12678 69 10419 11967 12680
= 12674 12091
refl 12673
law 12683
subst 12682 218 5 2610 12684
subst 12675 12676 12553 12681 12685
= 11253 11256
spec 5901 17 5902
spec 12687 5 12688
subst 12672 12673 12553 12686 12689
= 12542 5906
refl 12540
law 12692
subst 12691 168 4261 4307 12693
subst 12669 12670 12553 12690 12694
refl 12666
law 12696
subst 12668 12540 12553 12695 12697
* 1 12542
= 12543 12699
subst 12700 356 4263 5929 12546
subst 12552 12666 12554 12698 12701
subst 12552 12554 12550 12665 12702
subst 12551 12541 12550 12703 12546
* 4261 5874
+ 17 5732
* 4263 12706
= 12707 1
+ 10419 12066
+ 5874 12709
+ 10397 12165
+ 12706 12711
= 12712 1
+ 5727 12709
+ 5 12714
+ 5732 12711
+ 17 12716
= 12717 25
= 12716 1
+ 10419 12574
+ 5732 12165
+ 10397 12721
= 12722 11763
refl 12720
law 12724
subst 12723 12574 12548 12575 12725
+ 5732 11763
+ 10397 5733
= 12727 12728
+ 854 8
+ 854 1
+ 5 12731
= 12730 12732
all 12733
spec 34 5727 1443
spec 12734 10419 12735
spec 12729 12066 12736
subst 12719 12720 12549 12726 12737
refl 12715
law 12739
subst 12718 12714 12549 12738 12740
+ 12706 1
+ 17 5733
= 12742 12743
spec 9698 5727 9699
spec 12744 12709 12745
subst 12713 12715 12550 12741 12746
* 51 5874
* 17 5874
+ 12748 12749
* 51 12706
* 112 12706
+ 12751 12752
= 12753 1
+ 5874 12749
+ 12706 12752
= 12756 12742
= 12752 1
+ 69 12201
* 112 5732
+ 406 12760
= 12761 1
+ 10419 12201
+ 10397 12760
= 12764 11763
= 12760 1
* 10419 112
spec 11837 112 11838
* 406 127
= 12769 4195
refl 12211
law 12771
subst 12770 69 10419 11967 12772
= 1 12769
spec 12109 112 12110
subst 12774 12211 12201 12775 12772
subst 12766 12211 12767 12773 12776
subst 12766 12767 12066 12768 12777
refl 12763
law 12779
subst 12765 12201 12066 12778 12780
+ 1 12760
= 12761 12782
refl 12759
law 12784
subst 12783 69 10419 11967 12785
subst 12762 12763 12709 12781 12786
* 112 25
+ 406 311
= 12788 12789
spec 10611 5 10612
spec 12790 5727 12791
subst 12758 12759 12709 12787 12792
refl 12755
law 12794
subst 12757 12749 12709 12793 12795
+ 1 12752
= 12753 12797
= 12751 1
+ 218 11873
* 51 5732
+ 2552 12801
= 12802 1
+ 5 11873
+ 17 12801
= 12805 25
spec 56 5727 1443
refl 12804
law 12808
subst 12806 11873 5727 12807 12809
+ 1 12801
= 12802 12811
refl 12800
law 12813
subst 12812 218 5 2610 12814
subst 12803 12804 5874 12810 12815
spec 11173 5727 11179
subst 12799 12800 5874 12816 12817
refl 12750
law 12819
subst 12798 12748 5874 12818 12820
subst 12754 12755 12710 12796 12821
spec 12687 5874 12688
subst 12708 12750 12710 12822 12823
subst 12708 12710 12550 12747 12824
* 4261 1320
* 4263 5656
= 12827 11253
refl 12826
law 12829
subst 12828 1320 5874 5933 12830
* 1 5656
= 12537 12832
refl 12531
law 12834
subst 12833 168 4261 4307 12835
subst 12539 12826 12705 12831 12836
subst 12539 12705 12550 12825 12837
subst 12539 12550 12541 12704 12838
subst 12539 12541 6418 12547 12839
subst 12538 12531 6418 12840 12835
* 7979 1
= 12842 12412
= 1 12534
= 12534 1
* 569 356
* 12846 6418
* 576 618
* 12848 7979
* 1 7979
= 12849 12850
* 576 1
= 12852 4082
spec 66 569 1443
spec 12853 356 12854
refl 12847
law 12856
subst 12851 12846 6418 12855 12857
= 1 12849
* 12848 1
* 576 628
= 12860 12861
* 747 5
* 12863 1
* 747 59
= 12864 12865
all 12866
spec 86 569 1443
spec 12867 356 12868
spec 12862 6418 12869
subst 12859 12847 12532 12870 12857
subst 12845 12847 12354 12858 12871
refl 12532
law 12873
subst 12844 12532 12354 12872 12874
refl 12355
law 12876
subst 12843 12354 12532 12875 12877
subst 12536 6418 12531 12841 12878
* 5656 1
* 6981 12880
* 12537 12852
= 12881 12882
* 7027 59
* 747 1
* 625 12885
= 12884 12886
all 12887
* 5078 59
* 1009 70
= 12889 12890
all 12891
all 12892
spec 412 168 1443
spec 12893 569 12894
spec 12888 1320 12895
spec 12883 12395 12896
subst 12530 12533 12355 12879 12897
refl 12416
law 12899
subst 12529 12416 12355 12898 12900
refl 12410
law 12902
subst 12528 12355 12416 12901 12903
subst 12415 12418 12401 12526 12904
+ 12407 1
= 12408 12906
refl 12406
law 12908
subst 12907 12353 12356 1443 12909
subst 12409 12410 12401 12905 12910
+ 12388 1
* 7980 12912
+ 12407 12504
= 12913 12914
* 12377 8
+ 12378 12510
= 12916 12917
all 12918
spec 74 6419 1443
spec 12919 12396 12920
spec 12915 1 12921
subst 12404 12406 12401 12911 12922
mp 12402 12403 12923
intro 12924
mp 12394 12398 12925
intro 12926
mp 12386 1443 12927
intro 12928
gen 12929
mp 12359 12375 12930
intro 12931
dne 12932
mp 12352 1443 12933
intro 12934
gen 12935
mp 12269 12343 12936
intro 12937
dne 12938
mp 12266 1443 12939
intro 12940
gen 12941
mp 435 1443 12942
intro 12943
dne 12944
intro 12945
intro 12946
intro 12947
intro 12948
gen 12949
gen 12950
gen 12951
gen 12952
mp 458 12256 12953
intro 12954
* 3921 69
= 12956 1
* 112 83
* 112 69
* 127 12959
= 12960 1
* 112 10710
* 146 148
= 1 12963
spec 12606 70 12607
refl 408
law 12966
subst 12964 408 12962 12965 12967
= 12960 1862
= 12959 1
* 17 148
= 1 12971
= 12971 1
= 12971 70
refl 10710
law 12975
subst 12974 70 5906 11823 12976
subst 12973 12199 12062 12220 12977
subst 12972 10710 12062 12978 12976
* 17 64
= 12576 1
* 1 69
= 12585 59
refl 12982
law 12984
subst 12983 69 10419 11967 12985
* 5906 5
spec 11815 5 11816
* 70 5
= 12597 5906
refl 12989
law 12991
subst 12990 70 5906 11823 12992
= 1 12597
spec 11798 5 11828
subst 12994 12989 12980 12995 12992
subst 12981 12989 12987 12993 12996
subst 12981 12987 12982 12988 12997
subst 12981 12982 12062 12986 12998
= 12959 311
refl 83
law 13001
subst 13000 59 64 11791 13002
subst 12970 12980 12062 12999 13003
subst 12970 12062 10710 12979 13004
refl 12958
law 13006
subst 12969 83 10710 13005 13007
subst 12961 12962 408 12968 13008
spec 11089 59 11090
subst 12957 12958 408 13009 13010
gen 13011
gen 13012
gen 13013
gen 13014
mp 413 12955 13015
intro 13016
spec 395 1 1443
mp 302 13018 1443
* 168 1
* 17 11699
s 13021
= 13020 13022
imp 13023 89
all 13024
imp 13025 89
s 59
* 6 13027
= 13028 399
spec 13024 13027 1443
s 64
* 193 13031
* 1 1
* 1 13033
s 13034
= 13032 13035
subst 1847 5 193 1443 4179
* 6 5
s 13038
* 6660 13039
= 13040 1
+ 13033 13034
+ 13033 13042
+ 13033 13043
+ 1 13044
+ 1 13045
+ 1 13046
+ 51 13047
+ 51 13048
* 193 193
* 193 13050
s 13051
* 6 6
* 6 13053
s 13054
= 1 13055
= 13055 1
+ 13048 51
+ 397 398
+ 397 13059
+ 397 13060
+ 5 13061
+ 5 13062
+ 5 13063
+ 51 13064
+ 13065 51
= 13066 1
+ 13047 51
+ 51 13068
+ 13064 51
+ 51 13070
= 13071 289
= 13070 1
+ 51 13046
+ 1 13074
spec 11209 13046 11211
+ 13046 51
+ 1 13077
+ 13063 51
+ 5 13079
= 13080 8
= 13079 1
+ 51 13045
+ 1 13083
spec 11209 13045 11211
+ 13045 51
+ 1 13086
+ 13062 51
+ 5 13088
= 13089 8
= 13088 1
+ 51 13044
+ 1 13092
spec 11209 13044 11211
+ 13044 51
+ 1 13095
+ 13061 51
+ 5 13097
= 13098 8
= 13097 1
+ 51 13043
+ 13033 13101
+ 397 289
+ 397 1
+ 51 13104
= 13103 13105
+ 11699 8
+ 11699 1
+ 5 13108
= 13107 13109
all 13110
spec 34 13033 1443
spec 13111 51 13112
spec 13106 13043 13113
+ 13043 51
+ 13033 13115
+ 13060 51
+ 397 13117
= 13118 13104
= 13117 1
+ 51 13042
+ 13033 13121
spec 13106 13042 13113
+ 13042 51
+ 13033 13124
+ 13059 51
+ 397 13126
= 13127 13104
= 13126 1
+ 51 13034
+ 13033 13130
spec 13106 13034 13113
+ 13034 51
+ 13033 13133
+ 398 51
+ 397 13135
= 13136 13104
+ 398 1
+ 1 398
= 13138 13139
spec 15 13034 1443
spec 13140 51 13141
refl 13134
law 13143
subst 13137 13133 13130 13142 13144
+ 13059 1
+ 397 13138
= 13146 13147
+ 11699 5
+ 13149 1
= 13150 13107
all 13151
spec 23 13033 1443
spec 13152 13034 13153
spec 13148 51 13154
subst 13129 13134 13131 13145 13155
subst 13129 13131 13121 13132 13156
refl 13125
law 13158
subst 13128 13124 13121 13157 13159
+ 13060 1
+ 397 13146
= 13161 13162
spec 13152 13042 13153
spec 13163 51 13164
subst 13120 13125 13122 13160 13165
subst 13120 13122 13101 13123 13166
refl 13116
law 13168
subst 13119 13115 13101 13167 13169
+ 13061 1
+ 397 13161
= 13171 13172
spec 13152 13043 13153
spec 13173 51 13174
subst 13100 13116 13102 13170 13175
subst 13100 13102 13092 13114 13176
refl 13096
law 13178
subst 13099 13095 13092 13177 13179
+ 13062 1
+ 5 13171
= 13181 13182
spec 22 13044 9741
spec 13183 51 13184
subst 13091 13096 13093 13180 13185
subst 13091 13093 13083 13094 13186
refl 13087
law 13188
subst 13090 13086 13083 13187 13189
+ 13063 1
+ 5 13181
= 13191 13192
spec 22 13045 9741
spec 13193 51 13194
subst 13082 13087 13084 13190 13195
subst 13082 13084 13074 13085 13196
refl 13078
law 13198
subst 13081 13077 13074 13197 13199
+ 13064 1
+ 5 13191
= 13201 13202
spec 22 13046 9741
spec 13203 51 13204
subst 13073 13078 13075 13200 13205
subst 13073 13075 13048 13076 13206
refl 13069
law 13208
subst 13072 13068 13048 13207 13209
+ 13065 1
+ 51 13201
= 13211 13212
spec 11746 13047 11747
spec 13213 51 13214
subst 13067 13069 13049 13210 13215
s 13048
= 1 13066
+ 13048 0
s 13219
+ 13065 0
s 13221
= 13222 193
add0 13048
law 13224
refl 13220
law 13226
subst 13223 13219 13048 13225 13227
addS 13048 0
law 13229
subst 13067 13220 13217 13228 13230
refl 13058
law 13232
subst 13218 13058 13217 13231 13233
= 13055 193
= 13054 1
+ 1 13033
+ 1 13237
+ 51 13238
* 289 13239
+ 5 397
+ 5 13241
+ 51 13242
* 2583 13243
= 13244 1
+ 1 13043
+ 13239 13246
+ 5 13060
+ 13243 13248
= 13249 1
+ 13238 13246
+ 51 13251
+ 13242 13248
+ 51 13253
= 13254 289
= 13253 1
+ 13237 13246
+ 1 13257
+ 13241 13248
+ 5 13259
= 13260 8
= 13259 1
+ 13033 13246
+ 1 13263
+ 397 13248
+ 5 13265
= 13266 8
+ 397 8
+ 5 13104
= 13268 13269
spec 13111 1 13112
spec 13270 13043 13271
refl 13264
law 13273
subst 13267 13263 13045 13272 13274
+ 13241 1
= 13276 13269
spec 22 13033 9741
spec 13277 13246 13278
subst 13262 13264 13046 13275 13279
refl 13258
law 13281
subst 13261 13257 13046 13280 13282
+ 13242 1
+ 5 13276
= 13284 13285
spec 22 13237 9741
spec 13286 13246 13287
subst 13256 13258 13047 13283 13288
refl 13252
law 13290
subst 13255 13251 13047 13289 13291
+ 13243 1
+ 51 13284
= 13293 13294
spec 11746 13238 11747
spec 13295 13246 13296
subst 13250 13252 13048 13292 13297
* 51 13239
* 1 13239
+ 13299 13300
* 51 13243
* 5 13243
+ 13302 13303
= 13304 1
+ 13239 13300
+ 13243 13303
= 13307 13293
= 13303 1
* 1 13238
+ 52 13310
* 5 13242
+ 1301 13312
= 13313 1
+ 1 13310
+ 5 13312
= 13316 8
= 13312 1
* 1 13237
+ 13033 13319
* 5 13241
+ 397 13321
= 13322 13104
* 5 8
+ 397 59
= 13324 13325
spec 73 1 9844
spec 13326 13033 13327
refl 13320
law 13329
subst 13323 13319 13042 13328 13330
spec 13326 13237 13327
subst 13318 13320 13043 13331 13332
refl 13315
law 13334
subst 13317 13310 13043 13333 13335
+ 1 13312
= 13313 13337
refl 13311
law 13339
subst 13338 52 1 9852 13340
subst 13314 13315 13246 13336 13341
spec 9859 13238 9860
subst 13309 13311 13246 13342 13343
refl 13306
law 13345
subst 13308 13300 13246 13344 13346
+ 1 13303
= 13304 13348
= 13302 1
* 51 13238
+ 2408 13351
* 51 13242
+ 2408 13353
= 13354 1
+ 51 13351
+ 51 13353
= 13357 289
= 13353 1
* 51 13237
+ 55 13360
* 51 13241
+ 218 13362
= 13363 1
+ 1 13360
+ 5 13362
= 13366 8
= 13362 1
* 51 13033
+ 55 13369
* 51 397
+ 218 13371
= 13372 1
+ 1 13369
+ 5 13371
= 13375 8
spec 56 13033 1443
refl 13374
law 13378
subst 13376 13369 13033 13377 13379
+ 1 13371
= 13372 13381
refl 13370
law 13383
subst 13382 55 1 2487 13384
subst 13373 13374 13237 13380 13385
spec 11177 1 11178
spec 11176 13033 13387
subst 13368 13370 13237 13386 13388
refl 13365
law 13390
subst 13367 13360 13237 13389 13391
+ 1 13362
= 13363 13393
refl 13361
law 13395
subst 13394 55 1 2487 13396
subst 13364 13365 13238 13392 13397
spec 11176 13237 13387
subst 13359 13361 13238 13398 13399
refl 13356
law 13401
subst 13358 13351 13238 13400 13402
+ 1 13353
= 13354 13404
refl 13352
law 13406
subst 13405 2408 51 2409 13407
subst 13355 13356 13239 13403 13408
spec 11891 13238 11892
subst 13350 13352 13239 13409 13410
refl 13301
law 13412
subst 13349 13299 13239 13411 13413
subst 13305 13306 13247 13347 13414
spec 5901 1 5902
spec 5900 13239 13416
subst 13245 13301 13247 13415 13417
subst 13245 13247 13048 13298 13418
* 289 13050
* 2583 13053
= 13421 5898
= 13053 1
* 289 289
* 2583 2583
= 13425 1
+ 289 13237
spec 11745 13237 12310
* 1 289
+ 11889 13429
* 51 2583
* 5 2583
+ 13431 13432
= 13433 1
+ 289 13429
+ 2583 13432
= 13436 11744
= 13432 1
+ 52 13033
+ 1301 397
+ 1 397
= 13440 13441
refl 13439
law 13443
subst 13442 52 1 9852 13444
spec 9859 1 9860
subst 13438 13439 13237 13445 13446
refl 13435
law 13448
subst 13437 13429 13237 13447 13449
+ 1 13432
= 13433 13451
= 13431 1
+ 2408 218
= 13454 1
+ 51 55
+ 51 218
= 13457 289
refl 13456
law 13459
subst 13458 55 1 2487 13460
+ 1 218
= 13454 13462
refl 11890
law 13464
subst 13463 2408 51 2409 13465
subst 13455 13456 289 13461 13466
spec 11891 1 11892
subst 13453 11890 289 13467 13468
refl 13430
law 13470
subst 13452 11889 289 13469 13471
subst 13434 13435 13427 13450 13472
spec 5900 289 13416
subst 13426 13430 13427 13473 13474
subst 13426 13427 13239 13428 13475
* 289 193
* 2583 6
= 13478 5898
refl 13477
law 13480
subst 13479 193 289 12332 13481
* 1 6
= 13053 13483
refl 13050
law 13485
subst 13484 193 289 12332 13486
subst 13423 13477 13424 13482 13487
subst 13423 13424 13239 13476 13488
refl 13420
law 13490
subst 13422 13050 13239 13489 13491
* 1 13053
= 13054 13493
refl 13051
law 13495
subst 13494 193 289 12332 13496
subst 13236 13420 13240 13492 13497
subst 13236 13240 13048 13419 13498
refl 13052
law 13500
subst 13235 13051 13048 13499 13501
subst 13057 13217 13058 13234 13502
subst 13057 13058 13049 13216 13503
subst 13056 13052 13049 13504 13501
+ 51 289
+ 51 13237
* 13506 13507
+ 51 2583
+ 51 13241
* 13509 13510
= 13511 1
+ 1 13246
+ 51 13513
+ 13507 13514
+ 5 13248
+ 51 13516
+ 13510 13517
= 13518 1
+ 13237 13514
+ 51 13520
+ 13241 13517
+ 51 13522
= 13523 289
= 13522 1
+ 13033 13514
+ 1 13526
+ 397 13517
+ 5 13528
= 13529 8
= 13528 1
+ 13033 13513
+ 51 13532
+ 397 13516
+ 51 13534
= 13535 289
= 13534 1
spec 13270 13246 13271
subst 13537 13264 13046 13275 13538
refl 13533
law 13540
subst 13536 13532 13046 13539 13541
spec 13106 13513 13113
subst 13531 13533 13074 13542 13543
refl 13527
law 13545
subst 13530 13526 13074 13544 13546
spec 13277 13514 13278
subst 13525 13527 13075 13547 13548
subst 13525 13075 13048 13076 13549
refl 13521
law 13551
subst 13524 13520 13048 13550 13552
+ 13510 1
+ 51 13276
= 13554 13555
spec 11746 13237 11747
spec 13556 13514 13557
subst 13519 13521 13049 13553 13558
* 51 13507
* 289 13507
+ 13560 13561
* 51 13510
* 2583 13510
+ 13563 13564
= 13565 1
+ 13507 13561
+ 13510 13564
= 13568 13554
= 13564 1
+ 1 13042
+ 13507 13571
+ 5 13059
+ 13510 13573
= 13574 1
+ 13237 13571
+ 51 13576
+ 13241 13573
+ 51 13578
= 13579 289
= 13578 1
+ 13033 13571
+ 1 13582
+ 397 13573
+ 5 13584
= 13585 8
spec 13270 13042 13271
refl 13583
law 13588
subst 13586 13582 13246 13587 13589
spec 13277 13571 13278
subst 13581 13583 13513 13590 13591
refl 13577
law 13593
subst 13580 13576 13513 13592 13594
spec 13556 13571 13557
subst 13575 13577 13514 13595 13596
* 1 13507
+ 13560 13598
* 5 13510
+ 13563 13600
= 13601 1
+ 13507 13598
+ 13510 13600
= 13604 13554
= 13600 1
+ 52 13319
+ 1301 13321
= 13608 1
+ 1 13319
+ 5 13321
= 13611 8
refl 13610
law 13613
subst 13612 13319 13042 13328 13614
+ 1 13321
= 13608 13616
refl 13607
law 13618
subst 13617 52 1 9852 13619
subst 13609 13610 13571 13615 13620
spec 9859 13237 9860
subst 13606 13607 13571 13621 13622
refl 13603
law 13624
subst 13605 13598 13571 13623 13625
+ 1 13600
= 13601 13627
= 13563 1
+ 2408 13360
+ 2408 13362
= 13631 1
+ 51 13360
+ 51 13362
= 13634 289
refl 13633
law 13636
subst 13635 13360 13237 13389 13637
= 13631 13393
refl 13630
law 13640
subst 13639 2408 51 2409 13641
subst 13632 13633 13507 13638 13642
spec 11891 13237 11892
subst 13629 13630 13507 13643 13644
refl 13599
law 13646
subst 13628 13560 13507 13645 13647
subst 13602 13603 13572 13626 13648
spec 5900 13507 13416
subst 13570 13599 13572 13649 13650
subst 13570 13572 13514 13597 13651
refl 13567
law 13653
subst 13569 13561 13514 13652 13654
+ 1 13564
= 13565 13656
refl 13562
law 13658
subst 13657 13560 13507 13645 13659
subst 13566 13567 13515 13655 13660
* 13509 1
+ 55 5898
= 13662 13663
spec 5901 289 5902
spec 13664 13507 13665
subst 13512 13562 13515 13661 13666
subst 13512 13515 13049 13559 13667
* 193 1
s 13669
* 13506 13670
* 13509 13039
= 13672 13662
= 13039 1
+ 13237 51
+ 13241 51
= 13676 1
+ 51 13033
+ 1 13678
spec 11209 13033 11211
+ 13033 51
+ 1 13681
+ 397 51
+ 5 13683
= 13684 8
= 13104 13441
spec 15 13033 1443
spec 13686 51 13687
refl 13682
law 13689
subst 13685 13681 13678 13688 13690
spec 13277 51 13278
subst 13677 13682 13679 13691 13692
subst 13677 13679 13507 13680 13693
s 13237
= 1 13676
+ 13237 0
s 13697
+ 13241 0
s 13699
= 13700 193
add0 13237
law 13702
refl 13698
law 13704
subst 13701 13697 13237 13703 13705
addS 13237 0
law 13707
subst 13677 13698 13695 13706 13708
refl 13675
law 13710
subst 13696 13675 13695 13709 13711
= 13039 193
= 13038 1
* 289 1
* 2583 5
= 13716 1
+ 55 13033
+ 218 397
= 13719 13441
refl 13718
law 13721
subst 13720 55 1 2487 13722
spec 5900 1 13416
subst 13717 13718 13237 13723 13724
= 13038 64
refl 13669
law 13727
subst 13726 193 289 12332 13728
subst 13714 13715 13237 13725 13729
refl 13670
law 13731
subst 13713 13669 13237 13730 13732
subst 13674 13695 13675 13712 13733
subst 13674 13675 13507 13694 13734
refl 13671
law 13736
subst 13673 13670 13507 13735 13737
* 1 13039
= 13040 13739
s 193
= 6660 1
+ 289 51
+ 2583 51
= 13744 1
+ 51 5738
+ 51 2586
= 13747 289
refl 13746
law 13749
subst 13748 5738 289 12315 13750
spec 11745 51 12310
subst 13745 13746 13506 13751 13752
s 289
= 1 13744
+ 289 0
s 13756
+ 2583 0
s 13758
= 13759 193
add0 289
law 13761
refl 13757
law 13763
subst 13760 13756 289 13762 13764
addS 289 0
law 13766
subst 13745 13757 13754 13765 13767
refl 13743
law 13769
subst 13755 13743 13754 13768 13770
= 6660 193
refl 13741
law 13773
subst 13772 193 289 12332 13774
subst 13742 13754 13743 13771 13775
subst 13742 13743 13506 13753 13776
* 13741 13670
refl 13778
law 13779
subst 13740 13741 13506 13777 13780
subst 13041 13671 13508 13738 13781
subst 13041 13508 13049 13668 13782
subst 13041 13049 13052 13505 13783
subst 13036 193 5 13037 13784
mp 13029 13030 13785
intro 13786
mp 13026 1443 13787
intro 13788
gen 13789
mp 196 13019 13790
intro 13791
dne 13792
intro 13793
gen 13794
mp 405 13017 13795
intro 13796
spec 198 1 1443
mp 302 3315 1443
mp 1820 13799 3324
intro 13800
mp 192 13798 13801
intro 13802
gen 13803
mp 396 13797 13804
intro 13805
imp 383 89
all 13807
= 8373 17
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 673 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
* 193 5
spec 373 13819 1443
spec 13818 17 13820
imp 681 89
all 13822
imp 13823 89
spec 13822 1 1443
imp 8380 681
* 438 1
+ 13827 5
= 13828 569
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 6148 13833
imp 13834 89
imp 13835 6157
all 13836
= 376 576
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 242 13842
imp 13843 89
= 576 244
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 242 13849
imp 13850 89
imp 13844 13851
all 13852
all 13853
spec 387 112 1443
spec 13854 17 13855
spec 13837 5 13856
spec 13826 1 13857
mp 383 13858 1443
mp 251 13825 13859
intro 13860
mp 13824 1443 13861
intro 13862
gen 13863
mp 13808 13821 13864
intro 13865
dne 13866
gen 13867
gen 13868
gen 13869
mp 394 13806 13870
intro 13871
mp 382 1443 8519
intro 13873
dne 13874
mp 242 1443 13875
mp 380 1443 1443
intro 13877
intro 13878
mp 382 1443 13879
intro 13880
dne 13881
spec 521 1 1443
= 252 1
= 1 8532
subst 13885 376 127 1443 8543
subst 13884 376 244 8544 13886
mp 245 13883 13887
intro 13888
mp 523 1443 13889
intro 13890
gen 13891
mp 379 13882 13892
intro 13893
dne 13894
mp 248 13876 13895
intro 13896
intro 13897
gen 13898
gen 13899
gen 13900
gen 13901
mp 388 13872 13902
intro 13903
= 362 168
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 360 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 372 13914
all 13915
= 7 168
imp 13917 89
all 13918
imp 13919 89
+ 13020 5
= 13921 0
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 13920 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
ind 372
+ 58 0
= 13933 0
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 293 13938
imp 13939 89
spec 13929 0 1443
mp 293 1443 12271
* 193 0
+ 13943 0
= 13944 0
spec 13935 0 1443
* 6 0
+ 13947 0
= 13948 1
mul0 193
law 13950
add0 13943
law 13952
subst 13949 13943 0 13951 13953
mp 13945 13946 13954
intro 13955
mp 13937 13942 13956
intro 13957
mp 13940 13941 13958
intro 13959
mp 13931 13932 13960
+ 628 5
= 13962 356
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 11372 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
mp 366 1443 1443
intro 13973
intro 13974
mp 368 1443 13975
intro 13976
dne 13977
+ 8580 5
= 13979 618
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 11459 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
= 6 356
imp 13990 89
= 6357 618
imp 13992 89
all 13993
imp 13994 89
+ 628 168
= 13996 356
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 13995 14001
imp 14002 89
spec 13987 6 1443
imp 2579 89
= 6362 5
imp 14006 89
all 14007
imp 14008 89
imp 14005 14009
imp 1541 14010
spec 210 6 1443
spec 14011 356 14012
mp 7711 14013 1443
mp 13991 14014 1443
mp 13995 1443 14015
+ 361 6
= 14017 168
spec 13998 1 1443
+ 625 168
= 14020 1
s 362
s 8565
= 14023 193
refl 14022
law 14025
subst 14024 362 17 1443 14026
addS 361 5
law 14028
subst 14021 14022 168 14027 14029
mp 14018 14019 14030
intro 14031
mp 14000 14016 14032
intro 14033
mp 14003 14004 14034
intro 14035
mp 13989 1443 14036
intro 14037
+ 628 0
= 14039 356
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 9313 14044
imp 14045 89
spec 13987 0 1443
spec 293 112 1443
mp 9313 1443 14048
* 356 193
+ 14050 0
= 14051 168
spec 14041 193 1443
+ 8998 0
= 14054 1
+ 361 356
= 8844 1
+ 64 1
+ 64 168
= 14058 14059
= 1 618
= 1 168
refl 6
law 14063
subst 14062 6 356 1443 14064
refl 356
law 14066
subst 14061 356 6 14065 14067
+ 58 6
refl 14069
law 14070
subst 14060 6 356 14068 14071
subst 14057 14017 168 14030 14072
mulS 356 1
law 14074
add0 14050
law 14076
subst 14055 14050 14056 14075 14077
subst 14055 14056 168 14073 14078
mp 14052 14053 14079
intro 14080
mp 14043 14049 14081
intro 14082
mp 14046 14047 14083
intro 14084
mp 13989 1443 14085
intro 14086
mp 13991 14038 14087
intro 14088
dne 14089
mp 13989 1443 14090
intro 14091
gen 14092
mp 365 13978 14093
intro 14094
dne 14095
intro 14096
mp 368 1443 8735
intro 14098
dne 14099
mp 360 14097 14100
mp 13972 1443 14101
intro 14102
gen 14103
mp 371 1443 14104
intro 14105
dne 14106
intro 14107
gen 14108
mp 13916 13961 14109
gen 14110
mp 374 13904 14111
intro 14112
= 8 356
imp 14114 89
all 14115
imp 14116 89
imp 14117 341
imp 302 14118
all 14119
imp 14120 345
imp 14121 89
imp 14122 89
imp 302 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 353 14128
all 14129
= 8 0
imp 14131 89
all 14132
imp 14133 89
imp 14134 341
imp 302 14135
all 14136
imp 14137 200
imp 14138 89
imp 14139 89
imp 302 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
ind 353
= 59 168
imp 14147 89
all 14148
imp 14149 89
imp 14134 14150
imp 302 14151
all 14152
imp 102 89
imp 14153 14154
imp 14155 89
imp 14156 89
imp 293 14157
imp 14158 89
spec 14143 193 1443
= 289 0
imp 14161 89
all 14162
imp 14163 89
spec 181 0 1443
spec 2756 1 2757
spec 2755 0 14166
mp 302 14167 1443
mp 14134 14168 1443
mp 14164 14165 14169
intro 14170
dne 14171
intro 14172
intro 14173
gen 14174
mp 14153 1443 14175
mp 102 14176 8355
intro 14177
mp 14156 13942 14178
intro 14179
mp 14159 14160 14180
intro 14181
mp 14145 14146 14182
= 8 618
imp 14184 89
all 14185
imp 14186 89
imp 14187 341
imp 302 14188
all 14189
imp 692 89
imp 14190 14191
imp 14192 89
imp 14193 89
imp 302 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
* 5 168
= 289 14200
imp 14201 89
all 14202
imp 14203 89
* 17 356
= 59 14205
imp 14206 89
all 14207
imp 14208 89
imp 14117 14209
imp 302 14210
all 14211
= 113 14200
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14212 14217
imp 14218 89
imp 14219 89
imp 14204 14220
imp 14221 89
spec 14197 13483 1443
= 289 168
imp 14224 89
all 14225
imp 14226 89
spec 308 6 5041
mp 302 14228 1443
spec 293 5 1443
mp 14227 14229 14230
mp 14204 1443 14231
imp 14062 89
= 70 112
imp 14234 89
all 14235
imp 14236 89
= 70 148
imp 14238 89
all 14239
imp 14240 89
imp 14237 14241
spec 322 1 1443
spec 321 5 14243
spec 14242 168 14244
imp 421 473
imp 302 14246
spec 14247 1 1443
mp 302 14248 1443
spec 324 17 11582
spec 209 168 9089
mp 14117 14251 1443
mp 14233 14252 1443
mp 360 14250 14253
mp 337 14249 14254
mp 341 14245 14255
mp 14209 1443 14256
intro 14257
= 64 14200
spec 14207 5 1443
= 5906 14205
subst 1400 1 168 1443 3323
* 1 356
= 361 14263
spec 66 168 1443
spec 14264 5 14265
subst 14261 168 1 14262 14266
mp 14259 14260 14267
intro 14268
mp 14209 1443 14269
intro 14270
mp 14233 14258 14271
intro 14272
dne 14273
intro 14274
intro 14275
gen 14276
mp 14212 1443 14277
= 8 14200
imp 14279 89
all 14280
imp 14281 89
spec 4949 1 4950
spec 9254 13483 14283
mp 121 14284 1443
spec 332 1 1443
spec 331 6 14286
mp 14227 14287 14230
mp 14282 14285 14288
mp 14216 14278 14289
intro 14290
mp 14219 14232 14291
intro 14292
mp 14222 14223 14293
intro 14294
intro 14295
mp 121 1443 1443
intro 14297
intro 14298
mp 346 1443 14299
intro 14300
dne 14301
mp 121 14296 14302
intro 14303
mp 344 1443 1443
intro 14305
intro 14306
mp 346 1443 14307
intro 14308
dne 14309
mp 344 14304 14310
intro 14311
mp 347 1443 1443
intro 14313
intro 14314
mp 349 1443 14315
intro 14316
dne 14317
mp 347 14312 14318
intro 14319
mp 349 1443 7673
intro 14321
dne 14322
mp 302 14320 14323
intro 14324
mp 350 14325 1443
mp 14199 1443 14326
intro 14327
gen 14328
mp 352 1443 14329
intro 14330
dne 14331
intro 14332
gen 14333
mp 14130 14183 14334
gen 14335
mp 355 14113 14336
intro 14337
+ 9794 1
= 14339 69
imp 14340 89
all 14341
imp 14342 89
= 25 9794
imp 14344 89
all 14345
imp 14346 89
= 113 2424
imp 14348 89
all 14349
imp 14350 89
+ 2424 1
= 14352 5
imp 14353 89
all 14354
imp 14355 89
imp 14356 121
imp 14351 14357
spec 9255 1301 9256
spec 14358 59 14359
= 5 1301
spec 9096 1301 9097
= 1 9794
refl 1301
law 14364
subst 14363 1301 5 4014 14365
mp 14361 14362 14366
mp 14347 14360 14367
= 14352 148
imp 14369 89
all 14370
imp 14371 89
imp 302 14372
imp 11394 14373
= 147 2657
imp 14375 89
all 14376
imp 14377 89
imp 108 14378
imp 9305 14379
all 14380
= 3179 112
imp 14382 89
all 14383
imp 14384 89
= 2622 148
imp 14386 89
all 14387
imp 14388 89
imp 108 14389
imp 14385 14390
all 14391
all 14392
spec 157 5 1443
spec 14393 5 14394
spec 14381 51 14395
spec 14374 1 14396
mp 2664 14397 2768
mp 302 14398 1443
mp 14343 14368 14399
intro 14400
gen 14401
gen 14402
mp 333 14338 14403
intro 14404
+ 2590 1
= 14406 2586
imp 14407 89
all 14408
imp 14409 89
= 4342 18
imp 14411 89
all 14412
imp 14413 89
imp 14414 9252
all 14415
spec 166 5 1443
spec 14416 1 14417
spec 164 51 14418
= 169 2586
imp 14420 89
all 14421
imp 14422 89
= 14406 168
imp 14424 89
all 14425
imp 14426 89
+ 4293 1
= 14428 356
imp 14429 89
all 14430
imp 14431 89
= 14428 5
imp 14433 89
all 14434
imp 14435 89
imp 1541 14436
imp 14432 14437
+ 4329 1
= 14439 17
imp 14440 89
all 14441
imp 14442 89
= 14439 5
imp 14444 89
all 14445
imp 14446 89
imp 108 14447
imp 14443 14448
all 14449
spec 125 2586 1443
spec 14450 6 14451
spec 14438 5738 14452
= 2586 6
imp 2592 14436
spec 110 2586 1443
spec 14455 6 14456
subst 14062 6 2583 2617 14064
subst 2592 2583 6 14458 2589
mp 14454 14457 14459
mp 14427 14453 14460
= 7 2586
imp 14462 89
all 14463
imp 14464 89
= 722 168
imp 14466 89
all 14467
imp 14468 89
imp 186 1541
imp 14469 14470
spec 2547 193 2549
spec 14471 5738 14472
mp 173 14473 1443
= 193 5738
imp 12313 186
spec 110 193 1443
spec 14476 5738 14477
subst 12316 5738 289 12315 12330
subst 12313 289 5738 14479 12332
mp 14475 14478 14480
mp 14465 14474 14481
mp 14423 14461 14482
mp 14410 14419 14483
intro 14484
gen 14485
gen 14486
mp 326 14405 14487
intro 14488
= 1862 406
imp 14490 89
all 14491
imp 14492 89
* 112 64
= 14494 69
spec 14491 64 1443
* 127 10419
= 14497 1
* 311 5
* 2657 17
= 14500 5906
refl 14499
law 14502
subst 14501 311 17 1443 14503
= 1 14500
spec 4205 5 4212
subst 14505 14499 14494 14506 14503
subst 14498 14499 69 14504 14507
mp 14495 14496 14508
intro 14509
mp 14493 1443 14510
intro 14511
gen 14512
mp 314 1443 14513
intro 14514
dne 14515
intro 14516
gen 14517
gen 14518
gen 14519
mp 323 14489 14520
intro 14521
+ 2408 1
= 14523 69
imp 14524 89
all 14525
imp 14526 89
= 289 2408
imp 14528 89
all 14529
imp 14530 89
= 14523 5
imp 14532 89
all 14533
imp 14534 89
imp 14535 302
imp 14531 14536
spec 2756 2408 2757
spec 14537 59 14538
= 51 2408
imp 1808 302
spec 110 51 1443
spec 14541 2408 14542
= 1 2408
refl 2408
law 14545
subst 14544 2408 51 2409 14546
mp 14540 14543 14547
mp 14531 14539 14548
= 14523 148
imp 14550 89
all 14551
imp 14552 89
imp 302 14553
imp 550 14554
= 9324 2657
imp 14556 89
all 14557
imp 14558 89
imp 108 14559
imp 417 14560
all 14561
spec 9339 5 9340
spec 14562 51 14563
spec 14555 1 14564
mp 298 14565 1443
mp 302 14566 1443
mp 14527 14549 14567
intro 14568
intro 14569
gen 14570
gen 14571
mp 310 14522 14572
intro 14573
imp 97 293
spec 175 0 1443
spec 14575 1 14576
mp 97 14577 4961
gen 14578
mp 294 14574 14579
intro 14580
= 51 225
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 223 14586
imp 14587 89
= 51 244
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 242 14593
imp 14594 89
s 2548
+ 14596 1
= 14597 258
imp 14598 89
all 14599
imp 14600 89
+ 263 2548
= 51 14602
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 14601 14607
imp 14608 89
imp 14595 14609
imp 236 14610
all 14611
all 14612
imp 14588 89
imp 14613 14614
imp 14615 89
imp 14616 89
imp 14588 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
spec 285 51 1443
s 2408
= 217 14624
imp 14625 89
all 14626
imp 14627 89
* 1 14624
+ 14629 51
= 51 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14628 14635
imp 14636 89
* 168 51
s 14638
= 7 14639
imp 14640 89
all 14641
imp 14642 89
* 1 14639
+ 14644 5
= 51 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14643 14650
imp 14651 89
+ 5746 1
* 256 51
s 14654
= 14653 14655
imp 14656 89
all 14657
imp 14658 89
* 1 14655
+ 14660 5727
= 51 14661
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 14659 14666
imp 14667 89
imp 14652 14668
imp 236 14669
all 14670
all 14671
imp 14637 89
imp 14672 14673
imp 14674 89
imp 14675 89
imp 14637 14676
imp 14677 89
spec 14620 51 1443
+ 216 0
= 14680 14624
spec 14626 0 1443
= 14680 1
+ 51 51
= 1 14624
= 14624 1
= 1 14684
= 14684 1
+ 51 0
s 14689
= 14690 193
add0 51
law 14692
refl 14690
law 14694
subst 14691 14689 51 14693 14695
addS 51 0
law 14697
subst 14688 14690 216 14696 14698
refl 14684
law 14700
subst 14687 14684 216 14699 14701
= 14624 193
refl 14624
law 14704
subst 14703 2408 51 2409 14705
subst 14686 216 14684 14702 14706
subst 14685 14624 14684 14707 14705
+ 14684 0
add0 14684
law 14710
= 14680 12318
refl 14680
law 14713
subst 14712 216 14684 14702 14714
subst 14683 14709 14684 14711 14715
subst 14683 14684 14624 14708 14716
mp 14681 14682 14717
intro 14718
mp 14628 1443 14719
* 0 14624
+ 14721 51
= 51 14722
spec 14632 0 1443
= 1 14722
= 14722 1
+ 0 51
spec 3 51 1443
= 14722 5738
= 14721 1
* 0 14684
spec 49 14684 1443
= 14721 48
refl 14721
law 14734
subst 14733 14624 14684 14707 14735
subst 14730 14731 0 14732 14736
refl 14722
law 14738
subst 14729 14721 0 14737 14739
subst 14726 14727 51 14728 14740
subst 14725 14722 51 14741 14739
mp 14723 14724 14742
intro 14743
mp 14634 14720 14744
intro 14745
mp 14637 1443 14746
mp 14672 1443 7762
mp 14637 14748 14746
intro 14749
mp 14675 14747 14750
intro 14751
mp 14678 14679 14752
intro 14753
mp 14622 14623 14754
intro 14755
gen 14756
mp 288 14581 14757
intro 14758
spec 2547 1 2549
spec 11349 5 14760
spec 6641 1 6642
mp 108 14762 1443
mp 187 14763 1443
mp 186 14761 14764
mp 204 14765 1443
mp 7744 7745 14766
intro 14767
dne 14768
intro 14769
intro 14770
gen 14771
gen 14772
mp 215 14759 14773
intro 14774
mp 192 13798 1443
spec 899 1 1443
+ 618 5
= 14778 1
= 1 133
refl 135
law 14781
subst 14780 135 17 1443 14782
subst 1850 17 135 14783 1912
= 14778 128
+ 51 4289
+ 112 193
+ 127 6
= 1 14788
= 14788 1
+ 127 2583
= 14791 1
+ 51 4341
= 14793 289
spec 5910 1 5911
refl 4320
law 14796
subst 14794 113 4289 14795 14797
+ 127 289
+ 51 128
= 14799 14800
spec 10187 51 10188
spec 14801 1 14802
subst 14792 4320 14786 14798 14803
= 14788 128
refl 14787
law 14806
subst 14805 193 289 12332 14807
subst 14790 4319 14786 14804 14808
subst 14789 14787 14786 14809 14807
+ 4263 1
+ 4317 5
= 14812 1
+ 4317 1
= 14814 14800
spec 11746 112 11747
spec 14815 1 14816
subst 14813 4320 14786 14798 14817
= 14778 13
refl 722
law 14820
subst 14819 356 4263 5929 14821
subst 14779 14811 14786 14818 14822
subst 14779 14786 14787 14810 14823
subst 14785 193 5 13037 14824
subst 14779 135 17 14784 14825
mp 11344 14777 14826
intro 14827
mp 901 1443 14828
intro 14829
gen 14830
mp 196 14776 14831
intro 14832
dne 14833
mp 11347 1443 14834
intro 14835
= 112 113
subst 14837 0 1 3324 4025
subst 5551 25 5 1443 14838
mp 37 1443 14839
intro 14840
dne 14841
mp 11347 1443 14842
intro 14843
mp 192 14836 14844
intro 14845
dne 14846
mp 11347 1443 14847
intro 14848
gen 14849
mp 107 1443 14850
intro 14851
dne 14852
intro 14853
intro 14854
gen 14855
gen 14856
mp 211 14775 14857
intro 14858
= 8 168
imp 14860 89
all 14861
imp 14862 89
imp 894 14863
all 14864
imp 206 14865
all 14866
imp 97 89
imp 14868 14134
all 14869
ind 206
mp 97 1443 4961
intro 14872
dne 14873
intro 14874
gen 14875
mp 14870 14871 14876
= 25 356
imp 14878 89
all 14879
imp 14880 89
spec 175 1 1443
spec 174 17 14882
imp 14191 421
spec 14884 1 1443
= 619 6
imp 14886 89
all 14887
imp 14888 89
imp 692 14889
spec 175 17 1443
spec 14890 1 14891
mp 121 14892 1443
subst 1549 193 5 13037 14893
mp 11347 1443 14894
intro 14895
mp 345 14885 14896
mp 337 14883 14897
subst 14187 193 5 13037 14898
mp 14881 1443 14899
intro 14900
gen 14901
mp 196 14776 14902
intro 14903
dne 14904
mp 14863 1443 14905
intro 14906
spec 97 6 1443
subst 14117 0 1 3324 14908
mp 14863 1443 14909
intro 14910
mp 192 14907 14911
intro 14912
dne 14913
intro 14914
gen 14915
intro 14916
gen 14917
mp 14867 14877 14918
mp 207 14859 14919
intro 14920
= 193 0
imp 14922 89
= 6 193
imp 14924 89
all 14925
imp 14926 89
imp 14923 14927
imp 198 14928
all 14929
= 0 0
imp 14931 89
= 0 193
imp 14933 89
all 14934
imp 14935 89
imp 14932 14936
ind 198
mp 14931 1443 1829
intro 14939
dne 14940
intro 14941
mp 14937 14938 14942
= 193 193
spec 14925 1 1443
refl 193
law 14946
mp 14944 14945 14947
intro 14948
intro 14949
intro 14950
gen 14951
mp 14930 14943 14952
mp 199 14921 14953
intro 14954
mp 186 14761 1443
spec 109 5 1848
subst 1847 5 1 1443 4179
mp 1400 14957 14958
mp 204 14956 14959
mp 7744 7745 14960
intro 14961
intro 14962
gen 14963
gen 14964
mp 190 14955 14965
intro 14966
nz 1
law 14968
+ 5 193
= 14970 2593
+ 1 6
= 14972 12318
= 6 0
imp 14973 14974
+ 1 168
= 14976 13
= 168 5
imp 14977 14978
all 14979
spec 46 193 1443
spec 14980 0 14981
spec 14975 5 14982
+ 17 6
= 14984 1
= 1 2595
refl 2593
law 14987
subst 14986 2593 5 2599 14988
subst 12289 5 2593 14989 1443
+ 17 2583
= 14991 1
+ 17 289
= 14993 12298
spec 10031 51 10032
spec 14994 1 14995
subst 14992 11208 12286 12296 14996
= 14984 25
refl 14970
law 14999
subst 14998 193 289 12332 15000
subst 14985 11207 12286 14997 15001
subst 14985 12286 7 12308 15002
subst 14985 7 2593 14990 15003
mp 14971 14983 15004
mp 14922 14969 15005
mp 89 1443 15006
intro 15007
gen 15008
mp 179 1443 15009
intro 15010
dne 15011
intro 15012
gen 15013
mp 182 14967 15014
intro 15015
spec 14467 1 1443
+ 356 5
= 15018 193
= 1 135
refl 25
law 15021
subst 15020 25 5 1443 15022
subst 1847 5 25 15023 4179
= 15018 1
+ 51 42
s 25
s 135
= 1 15028
= 15028 1
+ 42 51
+ 5 112
+ 15032 51
= 15033 1
+ 1 4261
spec 11209 17 11211
+ 1 2590
+ 5 4293
= 15038 8
refl 15037
law 15040
subst 15039 2590 4261 4292 15041
+ 15032 1
= 15043 10029
spec 22 17 9741
spec 15044 51 15045
subst 15034 15037 15035 15042 15046
subst 15034 15035 15026 15036 15047
s 42
= 1 15033
+ 42 0
s 15051
+ 15032 0
s 15053
= 15054 193
add0 42
law 15056
refl 15052
law 15058
subst 15055 15051 42 15057 15059
addS 42 0
law 15061
subst 15034 15052 15049 15060 15062
refl 15031
law 15064
subst 15050 15031 15049 15063 15065
= 15028 193
spec 4290 1 4291
refl 15027
law 15069
subst 15067 25 42 15068 15070
subst 15030 15049 15031 15066 15071
subst 15030 15031 15026 15048 15072
subst 15029 15027 15026 15073 15070
+ 4263 5
= 15075 1
+ 51 135
= 15077 289
refl 12298
law 15079
subst 15078 25 42 15068 15080
= 14811 4320
spec 11746 17 11747
spec 15082 1 15083
subst 15076 12298 15026 15081 15084
= 15018 13
refl 169
law 15087
subst 15086 168 4261 4307 15088
subst 15025 12297 15026 15085 15089
subst 15025 15026 15027 15074 15090
subst 15019 25 5 15024 15091
mp 170 15017 15092
intro 15093
mp 14469 1443 15094
intro 15095
gen 15096
mp 107 1443 15097
intro 15098
dne 15099
intro 15100
gen 15101
gen 15102
mp 176 15016 15103
intro 15104
spec 130 1 1443
+ 113 5
= 15107 18
= 4342 113
= 4341 112
imp 15109 15110
= 7197 8
= 7196 5
imp 15112 15113
all 15114
spec 40 113 1443
spec 15115 17 15116
spec 15111 5 15117
+ 4341 17
= 15119 1
+ 1 15032
+ 133 5
= 1 15122
= 15122 1
+ 4256 5
= 15125 1
+ 5 4289
spec 32 112 10047
+ 17 4341
= 15129 25
refl 10029
law 15131
subst 15130 113 4289 14795 15132
+ 4256 1
+ 17 128
= 15134 15135
spec 9698 112 9699
spec 15136 1 15137
subst 15126 10029 15127 15133 15138
subst 15126 15127 15121 15128 15139
= 15122 13
spec 5910 5 5911
refl 159
law 15143
subst 15141 135 15032 15142 15144
subst 15124 15043 15121 15140 15145
subst 15123 159 15121 15146 15144
+ 4289 5
+ 5 127
+ 15149 17
= 15150 1
+ 1 135
+ 5 133
= 15153 8
refl 15152
law 15155
subst 15154 135 15032 15142 15156
+ 15149 1
= 15158 4323
spec 22 112 9741
spec 15159 5 15160
subst 15151 15152 15121 15157 15161
= 15119 42
refl 15107
law 15164
subst 15163 113 4289 14795 15165
subst 15120 15148 15121 15162 15166
subst 15120 15121 159 15147 15167
subst 15120 159 18 1443 15168
mp 15108 15118 15169
mp 114 15106 15170
intro 15171
mp 132 1443 15172
intro 15173
gen 15174
mp 162 1443 15175
intro 15176
dne 15177
intro 15178
gen 15179
gen 15180
gen 15181
mp 167 15105 15182
intro 15183
= 5818 146
imp 15185 89
all 15186
imp 15187 89
= 5830 1129
imp 15189 89
all 15190
imp 15191 89
+ 5727 1862
+ 1129 15193
= 15194 146
spec 15190 15193 1443
+ 5732 64
+ 4104 15197
= 15198 1036
= 1 9585
refl 532
law 15201
subst 15200 532 127 1443 15202
subst 8534 127 532 15203 8536
* 9585 5
+ 5732 15205
+ 4104 15206
* 9585 1
= 15207 15208
= 1 4341
refl 113
law 15211
subst 15210 113 17 1443 15212
subst 1850 17 113 15213 1912
= 15207 1
+ 5727 854
+ 2777 15216
+ 64 15217
* 532 113
* 9585 4341
= 1 15220
= 15220 1
+ 5 252
* 15223 4289
+ 17 569
* 15225 15149
= 15226 1
+ 64 5727
+ 2777 854
+ 15228 15229
+ 10419 5732
+ 915 6091
+ 15231 15232
= 15233 1
+ 5727 15229
+ 64 15235
+ 5732 15232
+ 10419 15237
= 15238 10436
+ 5732 9668
+ 915 5733
= 15240 15241
spec 12734 2777 12735
spec 15242 854 15243
refl 15236
law 15245
subst 15239 15235 15217 15244 15246
+ 15231 1
+ 10419 5733
= 15248 15249
spec 10546 5727 10547
spec 15250 15229 15251
subst 15234 15236 15218 15247 15252
* 5 4289
* 252 4289
+ 15254 15255
* 17 15149
* 569 15149
+ 15257 15258
= 15259 1
+ 15228 15255
+ 15231 15258
= 15262 15248
= 15258 1
+ 2776 1129
+ 2665 4104
= 15266 1
+ 2777 1129
+ 915 4104
= 15269 9668
spec 10258 112 10259
refl 15268
law 15272
subst 15270 1129 854 15271 15273
+ 1 4104
= 15266 15275
refl 15265
law 15277
subst 15276 2776 2777 10260 15278
subst 15267 15268 15229 15274 15279
* 569 8
+ 2665 10257
= 15281 15282
* 576 8
+ 2673 12852
= 15284 15285
all 15286
spec 74 252 1443
spec 15287 1 15288
spec 15283 112 15289
subst 15264 15265 15229 15280 15290
refl 15261
law 15292
subst 15263 15255 15229 15291 15293
+ 1 15258
= 15259 15295
= 15257 1
+ 59 5727
+ 69 5732
= 15299 5734
refl 15298
law 15301
subst 15300 59 64 11791 15302
spec 9808 1 9809
spec 72 112 15304
subst 15297 15298 15228 15303 15305
refl 15256
law 15307
subst 15296 15254 15228 15306 15308
subst 15260 15261 15230 15294 15309
* 15225 1
+ 70 10257
= 15311 15312
* 135 1
+ 311 59
= 15314 15315
all 15316
spec 80 5 1443
spec 15317 252 15318
spec 15313 4289 15319
subst 15227 15256 15230 15310 15320
subst 15227 15230 15218 15253 15321
* 15223 113
* 15225 4341
= 15324 15311
refl 15323
law 15326
subst 15325 113 4289 14795 15327
* 1 4341
= 15220 15329
spec 9900 5 9901
refl 15219
law 15332
subst 15330 532 15223 15331 15333
subst 15222 15323 15224 15328 15334
subst 15222 15224 15218 15322 15335
subst 15221 15219 15218 15336 15333
+ 2777 5727
+ 64 15338
+ 854 15339
+ 915 5732
+ 10419 15341
+ 6091 15342
= 15343 1
+ 854 15338
+ 64 15345
+ 6091 15341
+ 10419 15347
= 15348 10436
= 15347 1
+ 854 5727
+ 2777 15351
+ 6091 5732
+ 915 15353
= 15354 9668
+ 6091 1
+ 1 6091
= 15356 15357
spec 15 854 1443
spec 15358 5727 15359
refl 15352
law 15361
subst 15355 15351 15216 15360 15362
+ 6091 9668
+ 915 15356
= 15364 15365
+ 6118 8
+ 6118 1
+ 5 15368
= 15367 15369
all 15370
spec 34 854 1443
spec 15371 2777 15372
spec 15366 5727 15373
subst 15350 15352 15217 15363 15374
refl 15346
law 15376
subst 15349 15345 15217 15375 15377
+ 6091 10436
+ 10419 15356
= 15379 15380
spec 15371 64 15372
spec 15381 15338 15382
subst 15344 15346 15218 15378 15383
* 532 1
+ 5727 15385
+ 854 15386
+ 6091 15206
= 15388 15356
= 15206 1
+ 64 2777
+ 5727 15391
+ 10419 915
+ 5732 15393
= 15394 1
+ 5727 2777
+ 64 15396
+ 5732 915
+ 10419 15398
= 15399 10436
spec 5735 2777 5736
refl 15397
law 15402
subst 15400 15396 15338 15401 15403
+ 5732 10436
= 15405 15249
spec 12734 64 12735
spec 15406 2777 15407
subst 15395 15397 15339 15404 15408
= 15206 5733
= 15205 1
* 15223 1
* 15225 5
= 15413 1
+ 59 2776
+ 69 2665
= 15416 1
+ 64 2776
+ 10419 2665
= 15419 10436
refl 15418
law 15421
subst 15420 2776 2777 10260 15422
= 15416 10264
refl 15415
law 15425
subst 15424 59 64 11791 15426
subst 15417 15418 15391 15423 15427
spec 15313 1 15319
subst 15414 15415 15391 15428 15429
= 15205 64
refl 15385
law 15432
subst 15431 532 15223 15331 15433
subst 15411 15412 15391 15430 15434
refl 15386
law 15436
subst 15410 15385 15391 15435 15437
subst 15390 15392 15339 15409 15438
refl 15387
law 15440
subst 15389 15386 15339 15439 15441
+ 1 15206
= 15207 15443
+ 1129 15386
refl 15445
law 15446
subst 15444 1129 854 15271 15447
subst 15215 15387 15340 15442 15448
subst 15215 15340 15218 15384 15449
subst 15215 15218 15219 15337 15450
subst 15209 113 17 15214 15451
subst 15199 532 127 15204 15452
mp 15195 15196 15453
intro 15454
mp 15192 1443 15455
intro 15456
gen 15457
mp 116 1443 15458
intro 15459
dne 15460
mp 15188 1443 15461
intro 15462
gen 15463
mp 131 1443 15464
intro 15465
dne 15466
intro 15467
intro 15468
gen 15469
gen 15470
gen 15471
gen 15472
mp 158 15184 15473
intro 15474
+ 4253 1
= 15476 133
imp 15477 89
all 15478
imp 15479 89
+ 1132 1
= 15481 4253
imp 15482 89
all 15483
imp 15484 89
+ 4253 8
= 15486 133
spec 15483 8 1443
+ 1132 18
= 15489 4289
+ 9585 1
= 15489 15491
= 15489 1
+ 5 4314
+ 1 15494
+ 532 113
+ 9585 4341
= 1 15497
= 15497 1
+ 15223 4289
+ 15225 15149
= 15501 1
+ 1 4314
+ 5 15503
spec 32 4314 10047
+ 252 4289
+ 5 15506
+ 569 15149
+ 17 15508
= 15509 25
= 15508 1
+ 1 4253
+ 5 1132
= 15513 8
spec 9900 112 9901
refl 15512
law 15516
subst 15514 4253 4314 15515 15517
+ 576 8
+ 5 3254
= 15519 15520
all 15521
spec 34 252 1443
spec 15522 1 15523
spec 4281 112 15524
subst 15511 15512 15503 15518 15525
refl 15507
law 15527
subst 15510 15506 15503 15526 15528
+ 15225 1
+ 17 3211
= 15530 15531
spec 9698 252 9699
spec 15532 4289 15533
subst 15502 15507 15504 15529 15534
subst 15502 15504 15495 15505 15535
+ 15223 113
+ 15225 4341
= 15538 15530
refl 15537
law 15540
subst 15539 113 4289 14795 15541
+ 1 4341
= 15497 15543
refl 15496
law 15545
subst 15544 532 15223 15331 15546
subst 15499 15537 15500 15542 15547
subst 15499 15500 15495 15536 15548
subst 15498 15496 15495 15549 15546
+ 4314 13
+ 127 569
+ 15552 9750
= 15553 1
+ 1 15223
+ 112 15555
+ 5 15225
+ 127 15557
= 15558 1
+ 112 15223
+ 1 15560
+ 127 15225
+ 5 15562
= 15563 8
+ 127 25
= 15565 15135
spec 10187 5 10188
spec 15566 252 15567
refl 15561
law 15569
subst 15564 15560 15494 15568 15570
spec 4324 15223 10195
subst 15559 15561 15495 15571 15572
+ 252 13
+ 112 15574
+ 569 9750
+ 127 15576
= 15577 128
= 15576 1
+ 1 532
+ 5 9585
= 15581 8
refl 15580
law 15583
subst 15582 532 15223 15331 15584
spec 4281 5 15524
subst 15579 15580 15555 15585 15586
refl 15575
law 15588
subst 15578 15574 15555 15587 15589
+ 15552 1
+ 127 3211
= 15591 15592
+ 532 1
= 15594 10184
all 15595
spec 23 112 1443
spec 15596 252 15597
spec 15593 13 15598
subst 15554 15575 15556 15590 15599
subst 15554 15556 15495 15573 15600
+ 4314 8
+ 15552 18
= 15603 15591
refl 15602
law 15605
subst 15604 8 13 9989 15606
+ 1 18
= 15489 15608
refl 15486
law 15610
subst 15609 4253 4314 15515 15611
subst 15493 15602 15551 15607 15612
subst 15493 15551 15495 15601 15613
subst 15493 15495 15496 15550 15614
subst 15492 113 17 15214 15615
subst 15490 532 127 15204 15616
mp 15487 15488 15617
intro 15618
mp 15485 1443 15619
intro 15620
gen 15621
mp 116 1443 15622
intro 15623
dne 15624
mp 15480 1443 15625
intro 15626
gen 15627
mp 131 1443 15628
intro 15629
dne 15630
intro 15631
intro 15632
gen 15633
gen 15634
gen 15635
gen 15636
mp 145 15475 15637
intro 15638
= 4322 17
spec 14383 8 1443
+ 252 18
= 15642 1
= 15642 13
= 1 7196
subst 15645 4341 112 1443 7330
refl 112
law 15647
subst 11537 112 4341 15646 15648
+ 1 15149
+ 7196 5
= 1 15651
= 15651 1
+ 7509 5
= 15654 1
+ 5 5909
spec 32 127 10047
+ 17 532
= 15658 25
spec 4270 1 4271
refl 4323
law 15661
subst 15659 128 5909 15660 15662
+ 7509 1
+ 17 3179
= 15664 15665
spec 9698 127 9699
spec 15666 1 15667
subst 15655 4323 15656 15663 15668
subst 15655 15656 15650 15657 15669
= 15651 13
spec 4270 5 4271
refl 4342
law 15673
subst 15671 4341 15149 15672 15674
subst 15653 15158 15650 15670 15675
subst 15652 4342 15650 15676 15674
+ 127 13
+ 252 9750
= 15679 1
+ 5 7196
= 15681 8
refl 15543
law 15683
subst 15682 4341 15149 15672 15684
spec 4282 1 4283
spec 10186 5 15686
subst 15680 15543 15650 15685 15687
= 15642 3179
refl 4322
law 15690
subst 15689 8 13 9989 15691
subst 15643 15678 15650 15688 15692
subst 15643 15650 4342 15677 15693
subst 15644 4341 112 15649 15694
subst 15643 113 17 15214 15695
mp 15640 15641 15696
intro 15697
mp 14385 1443 15698
intro 15699
gen 15700
mp 116 1443 15701
intro 15702
dne 15703
mp 9252 1443 15704
intro 15705
gen 15706
mp 116 1443 15707
intro 15708
dne 15709
intro 15710
intro 15711
gen 15712
gen 15713
gen 15714
mp 126 15639 15715
intro 15716
= 2593 1
spec 106 0 1443
= 2595 1
subst 15720 5 1 1443 2599
mp 15718 15719 15721
intro 15722
intro 15723
gen 15724
gen 15725
mp 111 15717 15726
intro 15727
= 5738 193
spec 100 51 1443
= 1 6
subst 15731 193 289 12332 14947
subst 12317 289 193 15732 12315
mp 15729 15730 15733
intro 15734
gen 15735
mp 103 15728 15736
intro 15737
spec 95 1 1443
spec 3 1 1443
mp 3 15739 15740
intro 15741
gen 15742
mp 98 15738 15743
intro 15744
= 12318 1
spec 90 0 1443
mp 15746 15747 12322
intro 15748
gen 15749
mp 93 15745 15750
intro 15751
* 69 193
* 5 193
* 17 15754
= 15753 15755
imp 84 15756
all 15757
* 59 0
* 5 2221
= 15759 15760
ind 84
* 69 0
= 15763 1
= 4976 70
= 1 1363
refl 2221
law 15767
subst 15766 2221 0 2292 15768
refl 1363
law 15770
subst 15765 0 2221 15769 15771
= 1 4976
mul0 5
law 15774
subst 15773 1363 0 15775 15771
subst 1820 1363 15760 15772 15776
mul0 59
law 15778
subst 15764 0 15760 15777 15779
mp 15761 15762 15780
* 406 6
= 15782 1
+ 82 69
* 406 5
+ 15785 406
= 15786 1
+ 83 69
+ 12959 406
= 15789 1
+ 59 5
* 17 15791
+ 69 17
* 112 15793
= 15794 311
* 17 6
= 1 15796
mulS 5 1
law 15798
refl 15754
law 15800
subst 15797 15754 15791 15799 15801
refl 15792
law 15803
subst 15795 15791 15754 15802 15804
= 1 15794
+ 69 1
* 112 15807
+ 12959 311
= 15808 15809
spec 10611 59 10612
spec 15810 5 15811
subst 15806 15792 15788 15812 15804
subst 15790 15792 15755 15805 15813
= 15786 12091
refl 15784
law 15816
subst 15815 82 83 1443 15817
subst 15787 15788 15755 15814 15818
mulS 69 1
law 15820
subst 15783 15784 15755 15819 15821
intro 15822
gen 15823
mp 15758 15781 15824
gen 15825
gen 15826
mp 87 15752 15827
intro 15828
+ 112 17
* 15830 5
= 15831 1
* 1 18
* 5 15830
= 15834 1
+ 5906 64
+ 5727 10419
= 15837 1
+ 70 64
+ 148 10419
= 15840 4920
spec 66 1 1443
spec 65 5 15842
refl 15839
law 15844
subst 15841 64 59 15843 15845
+ 1 10419
= 15837 15847
spec 65 17 15842
refl 15836
law 15850
subst 15848 5906 70 15849 15851
subst 15838 15839 77 15846 15852
* 5 113
+ 5727 59
= 15854 15855
spec 73 17 9844
spec 15856 5 15857
subst 15835 15836 77 15853 15858
* 15830 1
* 1 15830
= 15860 15861
spec 66 18 1443
spec 15862 1 15863
subst 15832 15833 77 15859 15864
gen 15865
gen 15866
gen 15867
mp 81 15829 15868
intro 15869
* 17 14970
* 17 193
+ 69 15872
= 15871 15873
imp 72 15874
all 15875
* 5 12318
+ 59 1363
= 15877 15878
ind 72
* 17 2593
= 15881 1
= 69 1
+ 59 0
+ 69 0
= 15885 15807
refl 15884
law 15887
subst 15886 0 1363 15776 15888
= 1 15885
add0 59
law 15891
subst 15890 15884 59 15892 15888
subst 15883 15884 15878 15889 15893
= 15881 70
refl 15877
law 15896
subst 15895 12318 1 12322 15897
subst 15882 59 15878 15894 15898
mp 15879 15880 15899
* 112 14984
= 15901 1
* 17 9
s 18
* 112 15904
= 15905 1
+ 68 17
* 112 18
+ 15908 112
= 15909 1
+ 71 17
+ 406 148
+ 15912 112
= 15913 1
+ 70 17
+ 69 15915
+ 148 112
+ 406 15917
+ 406 1
= 15918 15919
* 112 6
= 1 15921
mulS 17 1
law 15923
refl 15872
law 15925
subst 15922 15872 15915 15924 15926
refl 15916
law 15928
subst 15920 15915 15872 15927 15929
+ 15912 1
+ 406 4920
= 15931 15932
+ 3921 5
+ 15934 1
+ 3921 8
= 15935 15936
all 15937
spec 23 69 1443
spec 15938 70 15939
spec 15933 17 15940
subst 15914 15916 15873 15930 15941
= 15909 4289
refl 15907
law 15944
subst 15943 68 71 1443 15945
subst 15910 15911 15873 15942 15946
mulS 17 8
law 15948
subst 15906 15907 15873 15947 15949
= 15901 311
addS 5 1
law 15952
refl 15871
law 15954
subst 15951 14970 9 15953 15955
subst 15902 15903 15873 15950 15956
intro 15957
gen 15958
mp 15876 15900 15959
gen 15960
gen 15961
mp 75 15870 15962
intro 15963
= 15754 13819
imp 65 15965
all 15966
= 2221 48
ind 65
= 1363 1
* 0 5
= 1 15971
spec 49 1 1443
refl 48
law 15974
subst 15972 48 0 15973 15975
subst 15970 0 48 15976 2292
mp 15968 15969 15977
= 15796 1
= 15793 1
+ 64 5
* 6 17
= 1 15982
spec 62 1 1443
spec 61 5 15984
refl 13819
law 15986
subst 15983 13819 15981 15985 15987
= 15793 42
refl 15791
law 15990
subst 15989 59 64 1443 15991
subst 15980 15981 13819 15988 15992
subst 15979 15791 13819 15993 15799
intro 15994
gen 15995
mp 15967 15978 15996
gen 15997
mp 67 15964 15998
intro 15999
* 6 193
+ 15754 193
= 16001 16002
imp 61 16003
all 16004
+ 2221 0
= 13943 16006
ind 61
= 13947 1
+ 1363 0
= 1 16010
add0 2221
law 16012
refl 16006
law 16014
subst 16011 16006 2221 16013 16015
subst 1820 2221 16006 16016 15769
subst 16009 0 16006 16017 13951
mp 16007 16008 16018
* 168 6
= 16020 1
+ 12540 168
= 16022 1
+ 60 6
+ 69 5
+ 16025 168
= 16026 1
+ 60 5
s 16028
+ 16025 17
s 16030
= 16031 1
+ 15791 1
s 16033
+ 15793 5
s 16035
= 16036 1
+ 15791 193
+ 15793 6
= 16039 14972
refl 16038
law 16041
subst 16040 15791 15754 15802 16042
= 1 16039
addS 15791 1
law 16045
subst 16044 16038 16034 16046 16042
subst 16037 16038 16002 16043 16047
= 16031 193
+ 16025 1
+ 15807 5
= 16050 16051
+ 502 1
+ 15919 5
= 16053 16054
all 16055
spec 29 59 1443
spec 16056 1 16057
spec 16052 5 16058
refl 16029
law 16060
subst 16049 16028 16033 16059 16061
subst 16032 16034 16002 16048 16062
addS 60 5
law 16064
subst 16027 16029 16002 16063 16065
= 16022 14976
subst 16067 58 60 1443 14071
subst 16023 16024 16002 16066 16068
mulS 6 1
law 16070
subst 16021 14069 16002 16069 16071
intro 16072
gen 16073
mp 16005 16019 16074
gen 16075
mp 63 16000 16076
intro 16077
* 51 193
= 16079 193
imp 56 16080
all 16081
* 51 0
= 16083 0
ind 56
mul0 51
law 16086
mp 16084 16085 16087
* 51 6
= 16089 1
+ 55 51
+ 218 51
= 16092 1
+ 55 0
s 16094
+ 218 0
s 16096
= 16097 1
s 55
= 219 193
refl 16099
law 16101
subst 16100 55 1 1443 16102
= 16097 193
add0 55
law 16105
refl 16095
law 16107
subst 16104 16094 55 16106 16108
subst 16098 16099 193 16103 16109
addS 55 0
law 16111
subst 16093 16095 193 16110 16112
mulS 51 1
law 16114
subst 16090 16091 193 16113 16115
intro 16116
gen 16117
mp 16082 16088 16118
mp 57 16078 16119
intro 16120
= 1301 1
+ 2221 1
+ 1363 5
= 16124 1
= 16124 13
refl 16123
law 16127
subst 16126 2221 0 2292 16128
subst 16125 2 1 15740 16129
mulS 1 0
law 16131
subst 16122 16123 1 16130 16132
gen 16133
mp 54 16121 16134
intro 16135
* 0 193
= 16137 0
imp 49 16138
all 16139
* 0 0
= 16141 0
ind 49
mul0 0
law 16144
mp 16142 16143 16145
* 0 6
= 16147 1
+ 48 0
+ 15971 0
= 16150 1
add0 48
law 16152
subst 16151 48 0 1443 16153
mulS 0 1
law 16155
subst 16148 16149 0 16154 16156
intro 16157
gen 16158
mp 16140 16146 16159
mp 50 16136 16160
intro 16161
= 113 25
imp 16163 4803
= 128 8
= 127 5
imp 16165 16166
all 16167
spec 40 17 1443
spec 16168 5 16169
spec 16164 1 16170
= 135 1
= 15032 1
spec 14 5 12314
subst 16173 13 8 16174 1443
subst 16172 42 8 16175 15068
mp 36 16171 16176
intro 16177
gen 16178
gen 16179
gen 16180
mp 47 16162 16181
intro 16182
+ 17 193
= 16184 14970
imp 16185 37
imp 38 16186
all 16187
= 2593 12318
imp 16189 104
ind 38
subst 15720 12318 1 12322 1443
subst 1515 2593 1 16192 14989
intro 16193
mp 16190 16191 16194
= 15027 9
inj 25 8
law 16197
+ 112 6
= 16199 1
subst 16200 14970 9 15953 1443
= 1 16199
addS 17 1
law 16203
refl 16184
law 16205
subst 16202 16184 15027 16204 16206
subst 15030 16184 9 16201 16207
mp 16196 16198 16208
mp 36 1443 16209
intro 16210
intro 16211
gen 16212
mp 16188 16195 16213
gen 16214
gen 16215
mp 41 16183 16216
intro 16217
+ 112 18
= 16219 1
+ 15830 5
= 16221 1
+ 9750 1
+ 17 112
+ 16224 1
= 16225 10463
spec 9698 17 9699
spec 16226 1 16227
= 16221 13
spec 4290 5 4291
refl 19
law 16231
subst 16229 18 9750 16230 16232
subst 16222 16223 31 16228 16233
= 1 16221
+ 15830 1
= 16236 10462
spec 4344 5 4345
spec 16237 1 16238
subst 16235 19 20 16239 16232
subst 16220 19 31 16234 16240
gen 16241
gen 16242
gen 16243
mp 35 16218 16244
intro 16245
+ 17 13
+ 135 17
= 1 16248
spec 4344 1 4345
spec 9697 5 16250
refl 26
law 16252
subst 16249 26 16247 16251 16253
= 16219 113
refl 20
law 16256
subst 16255 8 13 9989 16257
subst 16220 16247 26 16254 16258
subst 16222 20 26 16259 16239
gen 16260
gen 16261
gen 16262
mp 30 16246 16263
intro 16264
+ 18 193
+ 17 14970
= 16266 16267
imp 21 16268
all 16269
+ 8 0
+ 5 12318
= 16271 16272
ind 21
+ 18 0
= 16275 1
= 18 25
= 1 2593
refl 12318
law 16279
subst 16278 12318 1 12322 16280
refl 8
law 16282
subst 16277 1 12318 16281 16283
add0 8
law 16285
subst 16276 8 16272 16284 16286
mp 16273 16274 16287
+ 15830 6
= 16289 1
s 19
s 16221
= 16292 1
s 20
s 16219
= 16295 1
+ 17 9
+ 112 15904
= 16298 113
= 1 14984
subst 16300 14970 9 15953 15000
refl 16297
law 16302
subst 16299 9 14970 16301 16303
= 1 16298
addS 17 8
law 16306
subst 16305 16297 16294 16307 16303
subst 16296 16297 16267 16304 16308
= 16292 193
refl 16291
law 16311
subst 16310 19 20 1443 16312
subst 16293 16294 16267 16309 16313
addS 18 1
law 16315
subst 16290 16291 16267 16314 16316
intro 16317
gen 16318
mp 16270 16288 16319
gen 16320
gen 16321
mp 24 16265 16322
intro 16323
= 14970 12281
imp 14 16325
all 16326
= 12318 2
ind 14
+ 0 5
= 1 16330
refl 2
law 16332
subst 16331 2 1 15740 16333
subst 15718 1 2 16334 12322
mp 16328 16329 16335
= 15904 1
s 13
= 1 12284
spec 11 1 1443
spec 10 5 16340
subst 16339 12281 16338 16341 12334
= 15904 193
refl 9
law 16344
subst 16343 8 13 1443 16345
subst 16337 16338 12281 16342 16346
subst 14985 9 12281 16347 15953
intro 16348
gen 16349
mp 16327 16336 16350
gen 16351
mp 16 16324 16352
intro 16353
+ 6 193
s 14970
= 16355 16356
imp 10 16357
all 16358
+ 193 0
= 16360 12319
ind 10
+ 6 0
= 16363 1
subst 14924 1 12318 16281 14947
add0 193
law 16366
subst 16364 193 12319 16365 16367
mp 16361 16362 16368
+ 168 6
= 16370 1
s 7
s 12287
= 16373 1
s 9
s 15904
= 16376 193
refl 16375
law 16378
subst 16377 9 14970 16301 16379
= 16373 193
refl 16372
law 16382
subst 16381 7 9 1443 16383
subst 16374 16375 16356 16380 16384
addS 6 1
law 16386
subst 16371 16372 16356 16385 16387
intro 16388
gen 16389
mp 16359 16369 16390
gen 16391
mp 12 16354 16392
intro 16393
+ 0 193
= 16395 193
imp 3 16396
all 16397
+ 0 0
= 16399 0
ind 3
add0 0
law 16402
mp 16400 16401 16403
+ 0 6
= 16405 1
s 2
s 16330
= 16408 193
refl 16407
law 16410
subst 16409 2 1 1443 16411
addS 0 1
law 16413
subst 16406 16407 193 16412 16414
intro 16415
gen 16416
mp 16398 16404 16417
mp 4 16394 16418"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False))) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))))) → False)))) :=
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
