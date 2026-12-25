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
  peanis_table% "v n4
v n5
v n1
* 1 2
+ 0 3
v n3
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
z
s 17
s 18
+ 19 6
* 18 2
s 21
= 20 22
imp 23 10
all 24
imp 25 10
v n2
* 6 22
+ 28 18
= 27 29
imp 30 10
all 31
imp 32 10
imp 33 10
imp 26 34
imp 35 10
s 27
+ 37 6
v n7
= 38 39
imp 40 10
all 41
imp 42 10
s 2
+ 44 6
* 37 5
s 46
= 45 47
imp 48 10
all 49
imp 50 10
* 6 47
+ 52 2
= 0 53
imp 54 10
all 55
imp 56 10
imp 57 10
imp 51 58
imp 59 10
v n9
* 2 61
s 62
+ 63 6
s 37
* 65 5
s 66
= 64 67
imp 68 10
all 69
imp 70 10
* 6 67
+ 72 62
= 0 73
imp 74 10
all 75
imp 76 10
imp 77 10
imp 71 78
imp 79 10
imp 60 80
imp 43 81
all 82
all 83
s 0
+ 85 6
s 1
* 87 2
s 88
= 86 89
imp 90 10
all 91
imp 92 10
* 6 89
+ 94 0
= 27 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 93 100
imp 101 10
imp 102 10
imp 84 103
imp 104 10
imp 105 10
imp 36 106
imp 107 10
imp 108 10
all 109
imp 110 10
imp 111 10
all 112
imp 113 10
v n8
* 2 115
s 116
+ 117 6
= 118 67
imp 119 10
all 120
imp 121 10
+ 72 116
= 0 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 122 128
imp 129 10
imp 60 130
imp 43 131
all 132
all 133
s 5
+ 135 6
= 136 89
imp 137 10
all 138
imp 139 10
+ 94 5
= 27 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 140 146
imp 147 10
imp 148 10
imp 134 149
imp 150 10
imp 151 10
imp 36 152
imp 153 10
imp 154 10
all 155
imp 156 10
imp 157 10
all 158
imp 159 10
* 39 2
+ 5 161
* 39 6
+ 27 163
= 162 164
imp 165 10
all 166
imp 167 10
imp 168 10
all 169
imp 170 10
imp 160 171
imp 114 172
all 173
all 174
imp 16 175
all 176
all 177
all 178
all 179"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 8 5
bot
imp 81 82
all 83
imp 84 82
all 85
= 2 5
imp 87 82
all 88
imp 89 82
all 90
= 8 6
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
+ 120 17
+ 126 1
+ 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
* 120 17
+ 139 1
* 105 5
= 140 141
imp 142 82
all 143
imp 144 82
imp 101 145
imp 125 146
all 147
all 148
all 149
all 150
s 17
+ 152 1
= 153 6
imp 154 82
all 155
imp 156 82
imp 101 157
all 158
all 159
= 7 5
imp 161 82
all 162
imp 163 82
imp 164 82
all 165
= 1 0
imp 167 82
s 1
= 5 169
imp 170 82
all 171
imp 172 82
imp 168 173
all 174
imp 101 82
= 8 17
imp 177 82
all 178
imp 179 82
imp 176 180
all 181
all 182
imp 97 82
= 153 5
imp 185 82
all 186
imp 187 82
imp 184 188
imp 101 189
all 190
all 191
imp 180 97
imp 101 193
all 194
all 195
= 7 17
imp 197 82
all 198
imp 199 82
imp 176 200
all 201
all 202
s 120
+ 204 1
v n5
s 206
= 205 207
imp 208 82
all 209
imp 210 82
* 204 5
+ 212 105
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 180
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 105
= 153 227
imp 228 82
all 229
imp 230 82
* 227 1
+ 232 17
= 233 120
imp 234 82
all 235
imp 236 82
imp 237 82
imp 231 238
imp 239 82
= 7 227
imp 241 82
all 242
imp 243 82
+ 232 5
= 245 120
imp 246 82
all 247
imp 248 82
imp 249 82
imp 244 250
imp 251 82
imp 252 97
imp 240 253
all 254
all 255
all 256
all 257
* 152 105
s 259
= 7 260
imp 261 82
all 262
imp 263 82
* 1 260
+ 265 5
= 120 266
imp 267 82
all 268
imp 269 82
imp 270 82
imp 264 271
imp 272 82
* 260 1
+ 274 5
= 275 120
imp 276 82
all 277
imp 278 82
imp 279 82
imp 264 280
imp 281 82
imp 273 282
all 283
all 284
all 285
all 286
* 227 120
s 288
= 153 289
imp 290 82
all 291
imp 292 82
* 1 289
+ 294 17
= 206 295
imp 296 82
all 297
imp 298 82
imp 299 82
imp 293 300
imp 301 82
= 7 289
imp 303 82
all 304
imp 305 82
+ 294 5
= 206 307
imp 308 82
all 309
imp 310 82
imp 311 82
imp 306 312
imp 313 82
imp 314 97
imp 302 315
all 316
all 317
all 318
all 319
all 320
s 0
s 322
+ 323 1
* 322 5
s 325
= 324 326
imp 327 82
all 328
imp 329 82
* 1 326
+ 331 322
= 17 332
imp 333 82
all 334
imp 335 82
imp 336 82
imp 330 337
imp 338 82
= 153 0
imp 340 82
all 341
imp 342 82
v n6
* 5 344
s 345
+ 346 1
s 152
* 348 105
s 349
= 347 350
imp 351 82
all 352
imp 353 82
* 1 350
+ 355 345
= 120 356
imp 357 82
all 358
imp 359 82
imp 360 82
imp 354 361
imp 362 82
imp 273 363
imp 343 364
all 365
all 366
+ 227 1
= 368 326
imp 369 82
all 370
imp 371 82
+ 331 105
= 17 373
imp 374 82
all 375
imp 376 82
imp 377 82
imp 372 378
imp 379 82
imp 380 82
imp 367 381
imp 382 82
imp 383 82
imp 339 384
imp 385 82
imp 386 82
all 387
imp 388 82
imp 389 82
all 390
imp 391 82
= 1 322
imp 392 393
all 394
all 395
+ 17 141
* 105 1
+ 17 398
= 397 399
imp 400 82
all 401
imp 402 82
imp 403 82
all 404
imp 405 82
all 406
all 407
+ 322 1
= 409 6
imp 410 82
all 411
imp 412 82
all 413
= 245 17
imp 415 82
all 416
imp 417 82
imp 418 82
imp 244 419
imp 420 82
imp 421 82
all 422
imp 423 82
all 424
all 425
imp 282 273
all 427
all 428
all 429
all 430
imp 273 82
all 432
imp 433 82
all 434
all 435
all 436
s 344
= 153 438
imp 439 82
all 440
imp 441 82
v n7
* 5 443
s 444
+ 445 1
= 446 350
imp 447 82
all 448
imp 449 82
+ 355 444
= 120 451
imp 452 82
all 453
imp 454 82
imp 455 82
imp 450 456
imp 457 82
imp 273 458
imp 442 459
all 460
all 461
s 204
* 463 5
s 464
= 368 465
imp 466 82
all 467
imp 468 82
* 1 465
+ 470 105
= 17 471
imp 472 82
all 473
imp 474 82
imp 475 82
imp 469 476
imp 477 82
imp 478 82
imp 462 479
imp 480 82
imp 481 82
imp 339 482
imp 483 82
imp 484 82
all 485
imp 486 82
imp 487 82
all 488
imp 489 82
= 153 443
imp 491 82
all 492
imp 493 82
v n8
* 5 495
s 496
+ 497 1
= 498 350
imp 499 82
all 500
imp 501 82
+ 355 496
= 120 503
imp 504 82
all 505
imp 506 82
imp 507 82
imp 502 508
imp 509 82
imp 273 510
imp 494 511
all 512
all 513
* 207 5
s 515
= 368 516
imp 517 82
all 518
imp 519 82
* 1 516
+ 521 105
= 17 522
imp 523 82
all 524
imp 525 82
imp 526 82
imp 520 527
imp 528 82
imp 529 82
imp 514 530
imp 531 82
imp 532 82
imp 339 533
imp 534 82
imp 535 82
all 536
imp 537 82
imp 538 82
all 539
imp 540 82
* 1 105
= 5 542
imp 543 82
imp 541 544
imp 545 82
imp 546 82
all 547
imp 548 82
imp 490 549
all 550
all 551
all 552
* 206 5
+ 120 554
* 206 1
+ 105 556
= 555 557
imp 558 82
all 559
imp 560 82
imp 561 82
all 562
imp 563 82
+ 105 554
+ 17 556
= 565 566
imp 567 82
all 568
imp 569 82
imp 570 82
all 571
imp 572 82
= 555 566
imp 574 82
all 575
imp 576 82
imp 577 82
all 578
imp 579 82
imp 573 580
imp 564 581
all 582
all 583
all 584
all 585
+ 139 554
* 105 17
+ 588 556
= 587 589
imp 590 82
all 591
imp 592 82
imp 593 82
all 594
imp 595 82
imp 564 596
all 597
all 598
all 599
all 600
* 17 120
+ 602 554
* 17 105
+ 604 556
= 603 605
imp 606 82
all 607
imp 608 82
imp 609 82
all 610
imp 611 82
imp 564 612
all 613
all 614
all 615
all 616
* 344 5
+ 206 618
* 344 1
+ 120 620
= 619 621
imp 622 82
all 623
imp 624 82
imp 625 82
all 626
imp 627 82
+ 105 618
+ 17 620
= 629 630
imp 631 82
all 632
imp 633 82
imp 634 82
all 635
imp 636 82
* 206 105
+ 638 618
+ 139 620
= 639 640
imp 641 82
all 642
imp 643 82
imp 644 82
all 645
imp 646 82
imp 637 647
imp 628 648
all 649
all 650
all 651
all 652
all 653
* 120 5
+ 105 655
* 120 1
+ 17 657
= 656 658
imp 659 82
all 660
imp 661 82
imp 662 82
all 663
imp 664 82
v n9
* 5 666
s 667
+ 668 1
= 669 350
imp 670 82
all 671
imp 672 82
+ 355 667
= 120 674
imp 675 82
all 676
imp 677 82
imp 678 82
imp 673 679
imp 680 82
imp 273 681
imp 494 682
all 683
all 684
= 205 516
imp 686 82
all 687
imp 688 82
+ 521 120
= 17 690
imp 691 82
all 692
imp 693 82
imp 694 82
imp 689 695
imp 696 82
imp 697 82
imp 685 698
imp 699 82
imp 700 82
imp 339 701
imp 702 82
imp 703 82
all 704
imp 705 82
imp 706 82
all 707
imp 708 82
* 443 5
+ 105 710
* 443 1
+ 17 712
= 711 713
imp 714 82
all 715
imp 716 82
imp 717 82
all 718
imp 719 82
imp 541 720
imp 709 721
all 722
all 723
all 724
imp 665 725
all 726
all 727
all 728
v n10
* 5 730
s 731
+ 732 1
= 733 350
imp 734 82
all 735
imp 736 82
+ 355 731
= 120 738
imp 739 82
all 740
imp 741 82
imp 742 82
imp 737 743
imp 744 82
imp 273 745
imp 494 746
all 747
all 748
imp 749 698
imp 750 82
imp 751 82
imp 339 752
imp 753 82
imp 754 82
all 755
imp 756 82
imp 757 82
all 758
imp 759 82
imp 685 530
imp 761 82
imp 762 82
imp 339 763
imp 764 82
imp 765 82
all 766
imp 767 82
imp 768 82
all 769
imp 770 82
* 495 5
+ 105 772
* 495 1
+ 17 774
= 773 775
imp 776 82
all 777
imp 778 82
imp 779 82
all 780
imp 781 82
imp 771 782
imp 760 783
all 784
all 785
= 619 630
imp 787 82
all 788
imp 789 82
imp 790 82
all 791
imp 792 82
v n11
* 5 794
s 795
+ 796 1
= 797 350
imp 798 82
all 799
imp 800 82
+ 355 795
= 120 802
imp 803 82
all 804
imp 805 82
imp 806 82
imp 801 807
imp 808 82
imp 273 809
imp 494 810
all 811
all 812
imp 813 698
imp 814 82
imp 815 82
imp 339 816
imp 817 82
imp 818 82
all 819
imp 820 82
imp 821 82
all 822
imp 823 82
* 666 5
+ 105 825
* 666 1
+ 17 827
= 826 828
imp 829 82
all 830
imp 831 82
imp 832 82
all 833
imp 834 82
imp 541 835
imp 824 836
all 837
all 838
all 839
imp 793 840
* 730 5
+ 105 842
* 730 1
+ 17 844
= 843 845
imp 846 82
all 847
imp 848 82
imp 849 82
all 850
imp 851 82
imp 541 852
imp 709 853
all 854
all 855
all 856
imp 720 857
all 858
hyp
spec 728 105 860
spec 859 17 861
spec 841 5 862
mp 564 863 860
spec 786 1 864
intro 865
gen 866
gen 867
gen 868
gen 869
intro 870
s 443
= 153 872
imp 873 82
all 874
imp 875 82
imp 876 682
all 877
all 878
s 207
* 880 5
s 881
= 205 882
imp 883 82
all 884
imp 885 82
* 1 882
+ 887 120
= 17 888
imp 889 82
all 890
imp 891 82
imp 892 82
imp 886 893
imp 894 82
imp 895 82
imp 879 896
imp 897 82
imp 898 82
imp 339 899
imp 900 82
imp 901 82
all 902
imp 903 82
imp 904 82
all 905
imp 906 82
imp 876 511
all 908
all 909
= 368 882
imp 911 82
all 912
imp 913 82
+ 887 105
= 17 915
imp 916 82
all 917
imp 918 82
imp 919 82
imp 914 920
imp 921 82
imp 922 82
imp 910 923
imp 924 82
imp 925 82
imp 339 926
imp 927 82
imp 928 82
all 929
imp 930 82
imp 931 82
all 932
imp 933 82
imp 934 720
imp 907 935
all 936
all 937
imp 724 938
all 939
imp 343 511
all 941
all 942
= 205 326
imp 944 82
all 945
imp 946 82
+ 331 120
= 17 948
imp 949 82
all 950
imp 951 82
imp 952 82
imp 947 953
imp 954 82
imp 955 82
imp 943 956
imp 957 82
imp 958 82
imp 339 959
imp 960 82
imp 961 82
all 962
imp 963 82
imp 964 82
all 965
imp 966 82
imp 343 459
all 968
all 969
imp 970 381
imp 971 82
imp 972 82
imp 339 973
imp 974 82
imp 975 82
all 976
imp 977 82
imp 978 82
all 979
imp 980 82
imp 981 637
imp 967 982
all 983
all 984
ind 724
+ 17 710
+ 105 712
= 987 988
imp 989 82
all 990
imp 991 82
imp 992 82
all 993
imp 994 82
= 1 17
imp 343 682
all 997
all 998
imp 999 381
imp 1000 82
imp 1001 82
imp 339 1002
imp 1003 82
imp 1004 82
all 1005
imp 1006 82
imp 1007 82
all 1008
imp 1009 82
imp 1010 393
spec 395 105 860
spec 1011 5 1012
mp 967 1013 860
refl 5
law 1015
subst 996 5 322 1014 1016
+ 322 710
= 1018 713
imp 1019 82
all 1020
imp 1021 82
imp 1022 82
all 1023
imp 1024 82
= 1 5
imp 943 381
imp 1027 82
imp 1028 82
imp 339 1029
imp 1030 82
imp 1031 82
all 1032
imp 1033 82
imp 1034 82
all 1035
imp 1036 82
imp 1037 393
spec 395 17 860
spec 1038 1 1039
mp 981 1040 860
refl 1
law 1042
subst 1026 1 322 1041 1043
= 987 713
imp 1045 82
all 1046
imp 1047 82
imp 1048 82
all 1049
imp 1050 82
spec 407 120 860
spec 1051 322 1052
subst 1025 322 1 1044 1053
subst 995 322 5 1017 1054
intro 1055
intro 1056
gen 1057
gen 1058
mp 985 986 1059
= 153 495
imp 1061 82
all 1062
imp 1063 82
imp 1064 746
all 1065
all 1066
* 438 5
s 1068
= 368 1069
imp 1070 82
all 1071
imp 1072 82
* 1 1069
+ 1074 105
= 17 1075
imp 1076 82
all 1077
imp 1078 82
imp 1079 82
imp 1073 1080
imp 1081 82
imp 1082 82
imp 1067 1083
imp 1084 82
imp 1085 82
imp 339 1086
imp 1087 82
imp 1088 82
all 1089
imp 1090 82
imp 1091 82
all 1092
imp 1093 82
* 1 206
= 17 1095
imp 1096 82
imp 1094 1097
imp 1098 82
imp 1099 82
all 1100
s 495
= 153 1102
imp 1103 82
all 1104
imp 1105 82
imp 1106 746
all 1107
all 1108
s 438
* 1110 5
s 1111
= 368 1112
imp 1113 82
all 1114
imp 1115 82
* 1 1112
+ 1117 105
= 17 1118
imp 1119 82
all 1120
imp 1121 82
imp 1122 82
imp 1116 1123
imp 1124 82
imp 1125 82
imp 1109 1126
imp 1127 82
imp 1128 82
imp 339 1129
imp 1130 82
imp 1131 82
all 1132
imp 1133 82
imp 1134 82
all 1135
imp 1136 82
= 153 666
imp 1138 82
all 1139
imp 1140 82
imp 1141 810
all 1142
all 1143
* 872 5
s 1145
= 368 1146
imp 1147 82
all 1148
imp 1149 82
* 1 1146
+ 1151 105
= 17 1152
imp 1153 82
all 1154
imp 1155 82
imp 1156 82
imp 1150 1157
imp 1158 82
imp 1159 82
imp 1144 1160
imp 1161 82
imp 1162 82
imp 339 1163
imp 1164 82
imp 1165 82
all 1166
imp 1167 82
imp 1168 82
all 1169
imp 1170 82
* 1 344
= 5 1172
imp 1173 82
imp 1171 1174
imp 1175 82
imp 1176 82
all 1177
imp 1178 82
imp 1137 1179
imp 442 810
all 1181
all 1182
imp 1183 479
imp 1184 82
imp 1185 82
imp 339 1186
imp 1187 82
imp 1188 82
all 1189
imp 1190 82
imp 1191 82
all 1192
imp 1193 82
v n12
* 5 1195
s 1196
+ 1197 1
= 1198 350
imp 1199 82
all 1200
imp 1201 82
+ 355 1196
= 120 1203
imp 1204 82
all 1205
imp 1206 82
imp 1207 82
imp 1202 1208
imp 1209 82
imp 273 1210
imp 494 1211
all 1212
all 1213
imp 1214 530
imp 1215 82
imp 1216 82
imp 339 1217
imp 1218 82
imp 1219 82
all 1220
imp 1221 82
imp 1222 82
all 1223
imp 1224 82
* 1 443
= 5 1226
imp 1227 82
imp 1225 1228
imp 1229 82
imp 1230 82
all 1231
imp 1232 82
imp 1194 1233
all 1234
spec 552 120 860
spec 1235 17 1236
spec 1180 5 1237
mp 907 1238 860
+ 120 772
+ 105 774
= 1240 1241
imp 1242 82
all 1243
imp 1244 82
imp 1245 82
all 1246
imp 1247 82
imp 1141 746
all 1249
all 1250
imp 1251 1160
imp 1252 82
imp 1253 82
imp 339 1254
imp 1255 82
imp 1256 82
all 1257
imp 1258 82
imp 1259 82
all 1260
imp 1261 82
imp 1262 1097
imp 1263 82
imp 1264 82
all 1265
imp 1106 682
all 1267
all 1268
= 205 1112
imp 1270 82
all 1271
imp 1272 82
+ 1117 120
= 17 1274
imp 1275 82
all 1276
imp 1277 82
imp 1278 82
imp 1273 1279
imp 1280 82
imp 1281 82
imp 1269 1282
imp 1283 82
imp 1284 82
imp 339 1285
imp 1286 82
imp 1287 82
all 1288
imp 1289 82
imp 1290 82
all 1291
imp 1292 82
s 666
= 153 1294
imp 1295 82
all 1296
imp 1297 82
imp 1298 746
all 1299
all 1300
s 872
* 1302 5
s 1303
= 368 1304
imp 1305 82
all 1306
imp 1307 82
* 1 1304
+ 1309 105
= 17 1310
imp 1311 82
all 1312
imp 1313 82
imp 1314 82
imp 1308 1315
imp 1316 82
imp 1317 82
imp 1301 1318
imp 1319 82
imp 1320 82
imp 339 1321
imp 1322 82
imp 1323 82
all 1324
imp 1325 82
imp 1326 82
all 1327
imp 1328 82
= 153 730
imp 1330 82
all 1331
imp 1332 82
imp 1333 810
all 1334
all 1335
* 1102 5
s 1337
= 368 1338
imp 1339 82
all 1340
imp 1341 82
* 1 1338
+ 1343 105
= 17 1344
imp 1345 82
all 1346
imp 1347 82
imp 1348 82
imp 1342 1349
imp 1350 82
imp 1351 82
imp 1336 1352
imp 1353 82
imp 1354 82
imp 339 1355
imp 1356 82
imp 1357 82
all 1358
imp 1359 82
imp 1360 82
all 1361
imp 1362 82
imp 1363 1174
imp 1364 82
imp 1365 82
all 1366
imp 1367 82
imp 1329 1368
spec 1235 105 1236
spec 1369 5 1370
mp 1293 1371 860
+ 206 825
+ 120 827
= 1373 1374
imp 1375 82
all 1376
imp 1377 82
imp 1378 82
all 1379
imp 1380 82
+ 17 842
+ 206 844
= 1382 1383
imp 1384 82
all 1385
imp 1386 82
imp 1387 82
all 1388
imp 1389 82
= 1 120
refl 105
law 1392
subst 1391 105 345 860 1393
* 120 666
+ 1395 842
= 1396 845
imp 1397 82
all 1398
imp 1399 82
imp 1400 82
all 1401
imp 1402 82
= 1 105
refl 17
law 1405
subst 1404 17 1095 860 1406
+ 495 825
+ 443 827
= 1408 1409
imp 1410 82
all 1411
imp 1412 82
imp 1413 82
all 1414
imp 1415 82
+ 120 842
+ 105 844
= 1417 1418
imp 1419 82
all 1420
imp 1421 82
imp 1422 82
all 1423
imp 1424 82
+ 666 842
= 1426 845
imp 1427 82
all 1428
imp 1429 82
imp 1430 82
all 1431
imp 1432 82
+ 588 844
= 1396 1434
imp 1435 82
all 1436
imp 1437 82
imp 1438 82
all 1439
imp 1440 82
imp 1433 1441
imp 1425 1442
* 794 5
+ 206 1444
* 794 1
+ 120 1446
= 1445 1447
imp 1448 82
all 1449
imp 1450 82
imp 1451 82
all 1452
imp 1453 82
+ 105 1444
+ 17 1446
= 1455 1456
imp 1457 82
all 1458
imp 1459 82
imp 1460 82
all 1461
imp 1462 82
+ 638 1444
+ 139 1446
= 1464 1465
imp 1466 82
all 1467
imp 1468 82
imp 1469 82
all 1470
imp 1471 82
imp 1463 1472
imp 1454 1473
all 1474
* 1195 5
+ 344 1476
* 1195 1
+ 120 1478
= 1477 1479
imp 1480 82
all 1481
imp 1482 82
imp 1483 82
all 1484
imp 1485 82
+ 105 1476
+ 17 1478
= 1487 1488
imp 1489 82
all 1490
imp 1491 82
imp 1492 82
all 1493
imp 1494 82
* 344 105
+ 1496 1476
+ 139 1478
= 1497 1498
imp 1499 82
all 1500
imp 1501 82
imp 1502 82
all 1503
imp 1504 82
imp 1495 1505
imp 1486 1506
all 1507
all 1508
v n13
* 1510 5
+ 206 1511
* 1510 1
+ 120 1513
= 1512 1514
imp 1515 82
all 1516
imp 1517 82
imp 1518 82
all 1519
imp 1520 82
+ 105 1511
+ 17 1513
= 1522 1523
imp 1524 82
all 1525
imp 1526 82
imp 1527 82
all 1528
imp 1529 82
+ 638 1511
+ 139 1513
= 1531 1532
imp 1533 82
all 1534
imp 1535 82
imp 1536 82
all 1537
imp 1538 82
imp 1530 1539
imp 1521 1540
all 1541
all 1542
all 1543
spec 653 443 860
spec 1544 5 1545
spec 1509 1 1546
spec 1475 344 1547
spec 1443 206 1548
= 205 1146
imp 1550 82
all 1551
imp 1552 82
+ 1151 120
= 17 1554
imp 1555 82
all 1556
imp 1557 82
imp 1558 82
imp 1553 1559
imp 1560 82
imp 1561 82
imp 1144 1562
imp 1563 82
imp 1564 82
imp 339 1565
imp 1566 82
imp 1567 82
all 1568
imp 1569 82
imp 1570 82
all 1571
imp 1572 82
imp 1333 1211
all 1574
all 1575
+ 207 1
= 1577 1338
imp 1578 82
all 1579
imp 1580 82
+ 1343 206
= 17 1582
imp 1583 82
all 1584
imp 1585 82
imp 1586 82
imp 1581 1587
imp 1588 82
imp 1589 82
imp 1576 1590
imp 1591 82
imp 1592 82
imp 339 1593
imp 1594 82
imp 1595 82
all 1596
imp 1597 82
imp 1598 82
all 1599
imp 1600 82
= 1417 845
imp 1602 82
all 1603
imp 1604 82
imp 1605 82
all 1606
imp 1607 82
imp 1363 1608
imp 1601 1609
= 153 794
imp 1611 82
all 1612
imp 1613 82
* 5 1510
s 1615
+ 1616 1
= 1617 350
imp 1618 82
all 1619
imp 1620 82
+ 355 1615
= 120 1622
imp 1623 82
all 1624
imp 1625 82
imp 1626 82
imp 1621 1627
imp 1628 82
imp 273 1629
imp 1614 1630
all 1631
all 1632
* 1294 5
s 1634
= 205 1635
imp 1636 82
all 1637
imp 1638 82
* 1 1635
+ 1640 120
= 17 1641
imp 1642 82
all 1643
imp 1644 82
imp 1645 82
imp 1639 1646
imp 1647 82
imp 1648 82
imp 1633 1649
imp 1650 82
imp 1651 82
imp 339 1652
imp 1653 82
imp 1654 82
all 1655
imp 1656 82
imp 1657 82
all 1658
imp 1659 82
imp 1614 1211
all 1661
all 1662
= 368 1635
imp 1664 82
all 1665
imp 1666 82
+ 1640 105
= 17 1668
imp 1669 82
all 1670
imp 1671 82
imp 1672 82
imp 1667 1673
imp 1674 82
imp 1675 82
imp 1663 1676
imp 1677 82
imp 1678 82
imp 339 1679
imp 1680 82
imp 1681 82
all 1682
imp 1683 82
imp 1684 82
all 1685
imp 1686 82
imp 1687 1463
imp 1660 1688
all 1689
spec 1690 5 860
spec 1610 1 1691
mp 1573 1692 860
mp 1262 1693 860
mp 835 1549 1694
mp 1416 1695 860
subst 1403 1095 17 1407 1696
subst 1390 345 105 1394 1697
intro 1698
mp 1096 860 860
intro 1700
intro 1701
mp 1263 860 1702
intro 1703
dne 1704
mp 1096 1699 1705
intro 1706
mp 1262 860 860
intro 1708
intro 1709
mp 1263 860 1710
intro 1711
dne 1712
mp 1262 1707 1713
intro 1714
mp 1264 1715 860
mp 1381 860 1716
intro 1717
gen 1718
mp 1266 1372 1719
intro 1720
dne 1721
intro 1722
mp 1098 860 1702
intro 1724
dne 1725
mp 1096 1723 1726
intro 1727
mp 1094 860 860
intro 1729
intro 1730
mp 1098 860 1731
intro 1732
dne 1733
mp 1094 1728 1734
intro 1735
mp 1099 1736 860
mp 1248 860 1737
intro 1738
gen 1739
mp 1101 1239 1740
intro 1741
dne 1742
intro 1743
intro 1744
gen 1745
gen 1746
intro 1747
gen 1748
mp 940 1060 1749
intro 1750
gen 1751
gen 1752
gen 1753
mp 729 871 1754
intro 1755
* 120 105
+ 1757 618
= 1758 640
imp 1759 82
all 1760
imp 1761 82
imp 1762 82
all 1763
imp 1764 82
+ 1757 620
= 639 1766
imp 1767 82
all 1768
imp 1769 82
imp 1770 82
all 1771
imp 1772 82
* 344 120
+ 1774 710
* 206 120
+ 1776 712
= 1775 1777
imp 1778 82
all 1779
imp 1780 82
imp 1781 82
all 1782
imp 1783 82
+ 1776 710
= 1785 713
imp 1786 82
all 1787
imp 1788 82
imp 1789 82
all 1790
imp 1791 82
= 1775 713
imp 1793 82
all 1794
imp 1795 82
imp 1796 82
all 1797
imp 1798 82
imp 1792 1799
imp 1784 1800
* 443 206
+ 1802 772
= 1803 1241
imp 1804 82
all 1805
imp 1806 82
imp 1807 82
all 1808
imp 1809 82
= 1803 775
imp 1811 82
all 1812
imp 1813 82
imp 1814 82
all 1815
imp 1816 82
imp 782 1817
imp 1810 1818
all 1819
+ 120 825
+ 105 827
= 1821 1822
imp 1823 82
all 1824
imp 1825 82
imp 1826 82
all 1827
imp 1828 82
= 1821 828
imp 1830 82
all 1831
imp 1832 82
imp 1833 82
all 1834
imp 1835 82
imp 835 1836
imp 1829 1837
all 1838
all 1839
spec 585 120 860
spec 1840 141 1841
spec 1820 62 1842
spec 1801 63 1843
+ 344 710
+ 206 712
= 1845 1846
imp 1847 82
all 1848
imp 1849 82
imp 1850 82
all 1851
imp 1852 82
* 344 17
+ 1854 710
* 206 17
+ 1856 712
= 1855 1857
imp 1858 82
all 1859
imp 1860 82
imp 1861 82
all 1862
imp 1863 82
imp 1853 1864
+ 443 772
= 1866 1241
imp 1867 82
all 1868
imp 1869 82
imp 1870 82
all 1871
imp 1872 82
* 443 17
+ 1874 772
+ 588 774
= 1875 1876
imp 1877 82
all 1878
imp 1879 82
imp 1880 82
all 1881
imp 1882 82
imp 1873 1883
all 1884
+ 139 825
+ 588 827
= 1886 1887
imp 1888 82
all 1889
imp 1890 82
imp 1891 82
all 1892
imp 1893 82
imp 1829 1894
all 1895
all 1896
spec 600 120 860
spec 1897 105 1898
spec 1885 17 1899
spec 1865 5 1900
mp 628 1901 860
mp 1773 1844 1902
+ 120 710
= 1904 988
imp 1905 82
all 1906
imp 1907 82
imp 1908 82
all 1909
imp 1910 82
+ 602 710
+ 604 712
= 1912 1913
imp 1914 82
all 1915
imp 1916 82
imp 1917 82
all 1918
imp 1919 82
imp 1911 1920
+ 206 772
= 1922 1241
imp 1923 82
all 1924
imp 1925 82
imp 1926 82
all 1927
imp 1928 82
* 17 206
+ 1930 772
+ 604 774
= 1931 1932
imp 1933 82
all 1934
imp 1935 82
imp 1936 82
all 1937
imp 1938 82
imp 1929 1939
all 1940
+ 602 825
+ 604 827
= 1942 1943
imp 1944 82
all 1945
imp 1946 82
imp 1947 82
all 1948
imp 1949 82
imp 1829 1950
all 1951
all 1952
spec 616 120 860
spec 1953 5 1954
spec 1941 1 1955
spec 1921 17 1956
mp 637 1957 860
mp 1765 1903 1958
intro 1959
intro 1960
gen 1961
gen 1962
gen 1963
gen 1964
gen 1965
mp 654 1756 1966
intro 1967
* 105 206
+ 1969 618
* 105 120
+ 1971 620
= 1970 1972
imp 1973 82
all 1974
imp 1975 82
imp 1976 82
all 1977
imp 1978 82
* 120 344
+ 1980 710
* 120 206
+ 1982 712
= 1981 1983
imp 1984 82
all 1985
imp 1986 82
imp 1987 82
all 1988
imp 1989 82
* 344 588
+ 1969 1991
= 1992 1972
imp 1993 82
all 1994
imp 1995 82
spec 1988 62 860
* 206 62
+ 602 1998
* 206 63
+ 604 2000
= 1999 2001
spec 1994 63 860
= 1992 1
* 17 555
+ 206 1854
* 105 2006
= 2007 1
* 17 557
+ 120 618
* 105 2010
= 2011 1
* 1 1930
+ 2013 604
* 344 141
+ 1971 2015
= 1 2016
= 2016 1
+ 604 2013
+ 1971 1
+ 1 1971
= 2020 2021
spec 15 604 860
spec 2022 2013 2023
= 2016 2020
= 2015 1
* 1 17
* 206 2027
* 5 105
* 344 2029
= 2030 1
* 1 1856
* 5 1496
= 2033 52
= 620 1172
spec 59 206 860
spec 2035 17 2036
refl 2032
law 2038
subst 2034 1856 1930 2037 2039
* 1095 17
* 345 1
* 5 620
= 2042 2043
spec 79 1 860
spec 78 206 2045
spec 2044 17 2046
* 556 17
* 618 105
= 2049 542
spec 2035 1 2036
refl 2048
law 2052
subst 2050 556 1095 2051 2053
= 1 2049
* 618 1
* 344 52
= 2056 2057
* 710 1
* 443 52
= 2059 2060
all 2061
spec 79 206 860
spec 2062 1 2063
spec 2058 17 2064
subst 2055 2048 2028 2065 2053
subst 2031 2048 2041 2054 2066
subst 2031 2041 2032 2047 2067
subst 2031 2032 2013 2040 2068
= 2015 620
= 398 542
spec 59 17 860
spec 2071 1 2072
refl 2000
law 2074
subst 2070 63 2027 2073 2075
subst 2026 2028 2013 2069 2076
refl 2001
law 2078
subst 2025 2000 2013 2077 2079
subst 2018 2019 2014 2024 2080
subst 2017 2001 2014 2081 2079
+ 1095 105
* 17 2083
+ 345 120
* 105 2085
= 2086 1
* 17 1095
+ 2088 604
* 105 345
+ 2090 1971
= 2091 2021
= 2090 1
* 2027 206
* 2029 1
* 5 398
= 2095 2096
spec 78 17 2045
spec 2097 206 2098
* 63 206
* 141 344
= 2101 1172
refl 2100
law 2103
subst 2102 63 2027 2073 2104
= 1 2101
* 141 1
* 105 52
= 2107 2108
* 655 1
* 120 52
= 2110 2111
all 2112
spec 79 17 860
spec 2113 1 2114
spec 2109 206 2115
subst 2106 2100 2088 2116 2104
subst 2093 2100 2094 2105 2117
subst 2093 2094 2013 2099 2118
refl 2089
law 2120
subst 2092 2088 2013 2119 2121
+ 345 1
* 105 2123
+ 2090 398
= 2124 2125
* 120 8
+ 655 657
= 2127 2128
all 2129
spec 67 17 860
spec 2130 1095 2131
spec 2126 105 2132
subst 2087 2089 2014 2122 2133
= 2011 398
= 2010 1
+ 105 1095
+ 1 120
= 121 2138
spec 15 105 860
spec 2139 1095 2140
= 2010 121
refl 557
law 2143
subst 2142 556 1095 2051 2144
subst 2136 2137 2083 2141 2145
refl 2009
law 2147
subst 2135 557 2083 2146 2148
subst 2012 2084 2014 2134 2149
subst 2012 2014 2001 2082 2150
= 2007 398
refl 2005
law 2153
subst 2152 555 557 860 2154
subst 2008 2009 2001 2151 2155
* 5 1930
+ 2157 602
= 1 2007
* 5 206
+ 2160 120
* 17 2161
* 17 344
+ 2163 206
* 105 2164
= 2165 1
* 17 2160
+ 2167 602
* 105 2163
+ 2169 1969
+ 1 1969
= 2170 2171
= 2169 1
* 5 17
* 2174 206
* 604 1
* 17 398
= 2176 2177
all 2109
spec 79 5 860
spec 2179 17 2180
spec 2178 206 2181
* 62 206
* 588 344
= 2184 1172
spec 2071 5 2072
refl 2183
law 2187
subst 2185 62 2174 2186 2188
= 1 2184
* 588 1
* 105 63
= 2191 2192
spec 2113 5 2114
spec 2193 206 2194
subst 2190 2183 2167 2195 2188
subst 2173 2183 2175 2189 2196
subst 2173 2175 2157 2182 2197
refl 2168
law 2199
subst 2172 2167 2157 2198 2200
+ 2163 1
* 105 2202
+ 2169 398
= 2203 2204
spec 2130 2160 2131
spec 2205 120 2206
subst 2166 2168 2158 2201 2207
= 2006 1
+ 120 2160
+ 206 1
+ 1 206
= 2211 2212
spec 15 120 860
spec 2213 2160 2214
= 2006 2211
spec 2035 5 2036
refl 555
law 2218
subst 2216 554 2160 2217 2219
subst 2209 2210 2161 2215 2220
subst 2152 555 2161 2221 2154
subst 2008 2162 2158 2208 2222
subst 2159 2005 2158 2223 2154
+ 602 2157
+ 1969 1
= 2226 2171
spec 15 602 860
spec 2227 2157 2228
= 1992 2226
= 1991 1
* 206 2174
* 344 604
= 2233 1
* 5 1856
* 17 1496
= 2236 63
refl 2235
law 2238
subst 2237 1856 1930 2037 2239
* 2160 17
* 2163 1
* 17 620
= 2242 2243
spec 2179 206 2180
spec 2244 17 2245
* 554 17
* 1854 105
= 2248 542
refl 2247
law 2250
subst 2249 554 2160 2217 2251
= 1 2248
* 1854 1
* 344 63
= 2254 2255
spec 2062 5 2063
spec 2256 17 2257
subst 2253 2247 2232 2258 2251
subst 2234 2247 2241 2252 2259
subst 2234 2241 2235 2246 2260
subst 2234 2235 2157 2240 2261
= 1991 620
refl 1998
law 2264
subst 2263 62 2174 2186 2265
subst 2231 2232 2157 2262 2266
refl 1999
law 2268
subst 2230 1998 2157 2267 2269
subst 2004 2225 2158 2229 2270
subst 2004 2158 2005 2224 2271
subst 2004 2005 2001 2156 2272
mp 2002 2003 2273
intro 2274
mp 1996 1997 2275
intro 2276
mp 1990 860 2277
intro 2278
gen 2279
mp 560 860 2280
intro 2281
dne 2282
mp 1979 860 2283
intro 2284
gen 2285
mp 563 860 2286
intro 2287
dne 2288
intro 2289
gen 2290
gen 2291
gen 2292
gen 2293
mp 617 1968 2294
intro 2295
+ 638 1991
= 2297 1766
imp 2298 82
all 2299
imp 2300 82
spec 1782 62 860
+ 139 1998
+ 588 2000
= 2303 2304
spec 2299 63 860
= 2297 1
* 555 17
* 2006 105
= 2309 1
* 557 17
* 2010 105
= 2312 1
+ 1757 2015
= 1 2314
= 2314 1
+ 1 2015
= 2314 2317
* 1 120
= 657 2319
spec 59 105 860
spec 2320 17 2321
refl 2304
law 2323
subst 2318 588 604 2322 2324
subst 2316 2001 2019 2080 2325
subst 2316 2019 2014 2024 2326
subst 2315 2304 2014 2327 2324
* 2083 17
* 2085 105
= 2330 1
+ 2041 588
* 345 105
+ 2333 1757
= 2334 1
+ 2013 588
* 105 344
* 5 2337
+ 2338 1757
+ 2338 1
= 2339 2340
refl 2336
law 2342
subst 2341 588 604 2322 2343
+ 1 1757
= 2334 2345
= 2333 1
subst 2347 2032 2013 2040 2047
refl 2332
law 2349
subst 2346 2041 2013 2348 2350
subst 2335 2336 2014 2344 2351
* 2085 1
+ 2042 657
= 2353 2354
* 17 443
+ 2356 5
* 2357 1
* 2356 1
+ 2359 52
= 2358 2360
all 2361
spec 73 1095 860
spec 2362 105 2363
spec 2355 17 2364
subst 2331 2332 2014 2352 2365
= 2312 542
refl 2311
law 2368
subst 2367 557 2083 2146 2369
subst 2313 2329 2014 2366 2370
subst 2313 2014 2304 2328 2371
= 2309 542
refl 2308
law 2374
subst 2373 555 557 860 2375
subst 2310 2311 2304 2372 2376
= 1 2309
* 2161 17
* 2164 105
= 2380 1
+ 2241 139
* 2163 105
+ 2383 638
= 2384 1
+ 2157 139
* 17 2337
+ 2387 638
+ 2387 1
= 2388 2389
= 556 1095
spec 59 120 860
spec 2391 17 2392
refl 2386
law 2394
subst 2390 139 602 2393 2395
+ 1 638
= 2384 2397
= 2383 1
subst 2399 2235 2157 2240 2246
refl 2382
law 2401
subst 2398 2241 2157 2400 2402
subst 2385 2386 2158 2396 2403
* 2164 1
+ 2242 556
= 2405 2406
* 105 443
+ 2408 5
* 2409 1
* 2408 1
+ 2411 52
= 2410 2412
all 2413
spec 73 2160 860
spec 2414 120 2415
spec 2407 17 2416
subst 2381 2382 2158 2404 2417
subst 2373 555 2161 2221 2375
subst 2310 2379 2158 2418 2419
subst 2378 2308 2158 2420 2375
+ 1 1991
= 2297 2422
refl 2303
law 2424
subst 2423 139 602 2393 2425
subst 2307 1999 2225 2270 2426
subst 2307 2225 2158 2229 2427
subst 2307 2158 2308 2421 2428
subst 2307 2308 2304 2377 2429
mp 2305 2306 2430
intro 2431
mp 2301 2302 2432
intro 2433
mp 1784 860 2434
intro 2435
gen 2436
mp 560 860 2437
intro 2438
dne 2439
mp 1773 860 2440
intro 2441
gen 2442
mp 563 860 2443
intro 2444
dne 2445
intro 2446
gen 2447
gen 2448
gen 2449
gen 2450
mp 601 2296 2451
intro 2452
+ 105 620
= 619 2454
imp 2455 82
all 2456
imp 2457 82
imp 2458 82
all 2459
imp 2460 82
+ 120 712
= 1845 2462
imp 2463 82
all 2464
imp 2465 82
imp 2466 82
all 2467
imp 2468 82
+ 206 710
= 2470 2462
imp 2471 82
all 2472
imp 2473 82
imp 2474 82
all 2475
+ 206 774
= 1866 2477
imp 2478 82
all 2479
imp 2480 82
imp 2481 82
all 2482
imp 2483 82
+ 344 827
= 1408 2485
imp 2486 82
all 2487
imp 2488 82
imp 2489 82
all 2490
imp 2491 82
* 495 126
+ 443 2493
= 2494 2477
imp 2495 82
all 2496
imp 2497 82
spec 2490 128 860
* 443 128
+ 344 2500
* 443 25
+ 120 2502
= 2501 2503
spec 2496 25 860
= 2494 1
* 443 105
+ 344 2507
+ 2508 710
* 495 120
+ 443 2510
* 495 17
+ 2511 2512
= 2513 1
+ 206 1874
+ 2515 710
* 495 105
+ 344 2517
+ 2518 2512
= 2519 1
+ 2470 1874
+ 344 2512
+ 2522 2517
= 2523 1
+ 2462 1874
+ 1922 2517
= 2526 1
+ 2356 120
+ 1226 2528
* 495 128
+ 206 2530
= 1 2531
= 2531 1
+ 1226 2356
+ 120 2534
* 105 495
+ 496 2536
+ 206 2537
= 2538 1
+ 120 2356
+ 1226 2540
+ 206 2536
+ 496 2542
+ 496 1
= 2543 2544
spec 2213 2356 2214
refl 2541
law 2547
subst 2545 2540 2528 2546 2548
+ 206 2544
+ 496 2211
= 2550 2551
+ 344 8
+ 344 1
+ 5 2554
= 2553 2555
all 2556
spec 34 120 860
spec 2557 1226 2558
spec 2552 2356 2559
subst 2539 2541 2529 2549 2560
= 2531 2211
= 2530 1
* 443 42
+ 5 105
* 495 2565
= 2566 1
+ 712 1874
+ 772 2517
= 2569 1
+ 1226 1874
+ 496 2517
= 2572 2544
* 1 495
= 774 2574
spec 59 443 860
spec 2575 17 2576
refl 2571
law 2578
subst 2573 1874 2356 2577 2579
+ 1 2517
= 2569 2581
spec 2575 1 2576
refl 2568
law 2584
subst 2582 712 1226 2583 2585
subst 2570 2571 2534 2580 2586
* 495 8
+ 772 774
= 2588 2589
* 666 8
+ 825 827
= 2591 2592
all 2593
spec 67 443 860
spec 2594 1 2595
spec 2590 17 2596
subst 2567 2568 2534 2587 2597
= 2530 774
+ 1 105
= 106 2600
spec 15 17 860
spec 2601 1 2602
refl 2502
law 2604
subst 2599 25 42 2603 2605
subst 2563 2564 2534 2598 2606
refl 2503
law 2608
subst 2562 2502 2534 2607 2609
subst 2533 2535 2529 2561 2610
subst 2532 2503 2529 2611 2609
+ 1226 120
+ 2613 2356
+ 496 206
+ 2615 2536
= 2616 1
+ 2615 1
= 2618 2551
* 17 666
+ 2620 5
+ 2621 1
+ 2620 8
= 2622 2623
all 2624
spec 23 1226 860
spec 2625 120 2626
spec 2619 2356 2627
subst 2617 2541 2529 2549 2628
+ 2613 1874
+ 2615 2517
= 2631 2618
refl 2630
law 2633
subst 2632 1874 2356 2577 2634
= 2526 2581
= 1922 1
+ 120 1226
spec 2213 1226 2214
= 1922 2211
refl 2462
law 2641
subst 2640 712 1226 2583 2642
subst 2637 2638 2613 2639 2643
refl 2525
law 2645
subst 2636 2462 2613 2644 2646
subst 2527 2630 2614 2635 2647
subst 2527 2614 2529 2629 2648
subst 2527 2529 2503 2612 2649
= 2523 2581
refl 2521
law 2652
subst 2651 2470 2462 860 2653
subst 2524 2525 2503 2650 2654
+ 2356 206
+ 444 2656
= 1 2523
+ 444 206
+ 2659 2356
* 17 495
+ 2661 344
+ 2662 2536
= 2663 1
+ 206 2356
+ 444 2665
+ 344 2536
+ 2661 2667
+ 2661 1
= 2668 2669
+ 1 344
= 2554 2671
spec 15 206 860
spec 2672 2356 2673
refl 2666
law 2675
subst 2670 2665 2656 2674 2676
+ 2662 1
+ 2661 2554
= 2678 2679
* 105 666
+ 2681 5
+ 2682 1
+ 2681 8
= 2683 2684
all 2685
spec 23 444 860
spec 2686 206 2687
spec 2680 2356 2688
subst 2664 2666 2657 2677 2689
+ 2659 1874
+ 2662 2517
= 2692 2678
refl 2691
law 2694
subst 2693 1874 2356 2577 2695
= 2522 1
+ 206 444
spec 2672 444 2673
= 2522 2554
spec 2575 5 2576
refl 2470
law 2702
subst 2700 710 444 2701 2703
subst 2697 2698 2659 2699 2704
subst 2651 2470 2659 2705 2653
subst 2524 2691 2660 2696 2706
subst 2524 2660 2657 2690 2707
subst 2658 2521 2657 2708 2653
+ 2656 444
+ 2536 344
+ 2711 2661
= 2712 1
+ 2356 2659
+ 2536 2669
+ 2536 1
+ 2661 2716
= 2715 2717
+ 1395 8
+ 1395 1
+ 5 2720
= 2719 2721
all 2722
spec 34 2356 860
spec 2723 444 2724
spec 2718 206 2725
+ 2356 2698
+ 344 2661
+ 2536 2728
= 2729 2716
refl 2727
law 2731
subst 2730 2698 2659 2699 2732
+ 2711 1
+ 2536 2554
= 2734 2735
+ 1395 5
+ 2737 1
= 2738 2719
all 2739
spec 23 2356 860
spec 2740 206 2741
spec 2736 444 2742
subst 2713 2727 2714 2733 2743
subst 2713 2714 2657 2726 2744
+ 2656 710
+ 2711 2512
= 2747 2734
refl 2746
law 2749
subst 2748 710 444 2701 2750
+ 1 2512
= 2519 2752
= 2518 1
= 2518 2554
refl 2515
law 2756
subst 2755 1874 2356 2577 2757
subst 2754 2665 2656 2674 2758
refl 2516
law 2760
subst 2753 2515 2656 2759 2761
subst 2520 2746 2710 2751 2762
subst 2520 2710 2657 2745 2763
subst 2520 2657 2521 2709 2764
subst 2520 2521 2503 2655 2765
= 2513 2752
refl 2509
law 2768
subst 2767 2508 2515 860 2769
subst 2514 2516 2503 2766 2770
+ 2408 344
+ 444 2772
= 1 2513
+ 2772 444
* 120 495
+ 2776 443
+ 2777 2661
= 2778 1
+ 444 344
+ 2408 2780
+ 2776 2669
+ 2776 1
+ 2661 2783
= 2782 2784
* 206 666
+ 2786 8
+ 2786 1
+ 5 2788
= 2787 2789
all 2790
spec 34 2408 860
spec 2791 444 2792
spec 2785 344 2793
+ 344 444
+ 2408 2795
+ 443 2661
+ 2776 2797
= 2798 2783
+ 443 1
+ 1 443
= 2800 2801
spec 15 344 860
spec 2802 444 2803
refl 2796
law 2805
subst 2799 2795 2780 2804 2806
+ 2777 1
+ 2776 2800
= 2808 2809
+ 2786 5
+ 2811 1
= 2812 2787
all 2813
spec 23 2408 860
spec 2814 344 2815
spec 2810 444 2816
subst 2779 2796 2781 2807 2817
subst 2779 2781 2773 2794 2818
+ 2772 710
+ 2777 2512
= 2821 2808
refl 2820
law 2823
subst 2822 710 444 2701 2824
= 2511 1
+ 344 2408
spec 2802 2408 2803
= 2511 2800
spec 2575 105 2576
refl 2508
law 2831
subst 2829 2507 2408 2830 2832
subst 2826 2827 2772 2828 2833
subst 2767 2508 2772 2834 2769
subst 2514 2820 2775 2825 2835
subst 2514 2775 2773 2819 2836
subst 2774 2509 2773 2837 2769
+ 444 2408
+ 344 2839
+ 2661 2776
+ 443 2841
= 2842 1
+ 444 2827
+ 443 2776
+ 2661 2845
= 2846 2669
refl 2844
law 2848
subst 2847 2827 2772 2828 2849
+ 443 2669
+ 2661 2800
= 2851 2852
+ 495 8
+ 495 1
+ 5 2855
= 2854 2856
all 2857
spec 34 344 860
spec 2858 444 2859
spec 2853 2408 2860
subst 2843 2844 2773 2850 2861
= 2494 2800
= 2493 1
* 443 2565
+ 17 120
* 495 2866
= 2867 1
+ 710 2507
+ 2512 2510
= 2870 1
+ 444 2507
+ 2661 2510
= 2873 2669
refl 2872
law 2875
subst 2874 2507 2408 2830 2876
+ 1 2510
= 2870 2878
refl 2869
law 2880
subst 2879 710 444 2701 2881
subst 2871 2872 2839 2877 2882
* 495 25
+ 2512 774
= 2884 2885
spec 2594 5 2595
spec 2886 105 2887
subst 2868 2869 2839 2883 2888
= 2493 774
spec 2139 5 2140
refl 2500
law 2892
subst 2890 128 2565 2891 2893
subst 2864 2865 2839 2889 2894
refl 2501
law 2896
subst 2863 2500 2839 2895 2897
subst 2506 2840 2773 2862 2898
subst 2506 2773 2509 2838 2899
subst 2506 2509 2503 2771 2900
mp 2504 2505 2901
intro 2902
mp 2498 2499 2903
intro 2904
mp 2492 860 2905
intro 2906
gen 2907
mp 2473 860 2908
intro 2909
dne 2910
mp 2484 860 2911
intro 2912
gen 2913
mp 2476 860 2914
intro 2915
dne 2916
mp 2469 860 2917
intro 2918
gen 2919
mp 560 860 2920
intro 2921
dne 2922
mp 2461 860 2923
intro 2924
gen 2925
mp 563 860 2926
intro 2927
dne 2928
intro 2929
intro 2930
gen 2931
gen 2932
gen 2933
gen 2934
mp 586 2453 2935
intro 2936
imp 1064 682
all 2938
all 2939
imp 2940 1083
imp 2941 82
imp 2942 82
imp 339 2943
imp 2944 82
imp 2945 82
all 2946
imp 2947 82
imp 2948 82
all 2949
imp 2950 82
= 17 2319
imp 2952 82
imp 2951 2953
imp 2954 82
imp 2955 82
all 2956
imp 2957 82
= 105 1095
imp 2959 82
imp 1262 2960
imp 2961 82
imp 2962 82
all 2963
imp 2964 82
* 207 17
s 2966
= 7 2967
imp 2968 82
all 2969
imp 2970 82
* 1 2967
+ 2972 5
= 105 2973
imp 2974 82
all 2975
imp 2976 82
imp 2977 82
imp 2971 2978
imp 2979 82
imp 2980 82
all 2981
= 206 266
imp 2983 82
all 2984
imp 2985 82
imp 2986 82
imp 264 2987
imp 2988 82
imp 2989 82
all 2990
imp 2991 82
all 2992
spec 436 5 860
spec 2993 1 2994
spec 434 105 2995
= 120 1172
imp 2997 82
imp 1363 2998
imp 2999 82
imp 3000 82
all 3001
imp 3002 82
spec 3001 1 860
= 120 332
imp 3005 82
all 3006
imp 3007 82
imp 3008 82
imp 330 3009
imp 3010 82
= 344 266
imp 3012 82
all 3013
imp 3014 82
imp 3015 82
imp 264 3016
imp 3017 82
= 344 674
imp 3019 82
all 3020
imp 3021 82
imp 3022 82
imp 673 3023
imp 3024 82
imp 3018 3025
imp 1064 3026
all 3027
all 3028
= 153 1069
imp 3030 82
all 3031
imp 3032 82
+ 1074 17
= 120 3034
imp 3035 82
all 3036
imp 3037 82
imp 3038 82
imp 3033 3039
imp 3040 82
imp 3041 82
imp 3029 3042
imp 3043 82
imp 3044 82
imp 3011 3045
imp 3046 82
imp 3047 82
all 3048
imp 3049 82
spec 1260 17 860
* 322 17
s 3052
= 324 3053
imp 3054 82
all 3055
imp 3056 82
* 1 3053
+ 3058 322
= 105 3059
imp 3060 82
all 3061
imp 3062 82
imp 3063 82
imp 3057 3064
imp 3065 82
* 152 120
s 3067
= 7 3068
imp 3069 82
all 3070
imp 3071 82
* 1 3068
+ 3073 5
= 206 3074
imp 3075 82
all 3076
imp 3077 82
imp 3078 82
imp 3072 3079
imp 3080 82
* 348 120
s 3082
= 498 3083
imp 3084 82
all 3085
imp 3086 82
* 1 3083
+ 3088 496
= 206 3089
imp 3090 82
all 3091
imp 3092 82
imp 3093 82
imp 3087 3094
imp 3095 82
imp 3081 3096
imp 494 3097
all 3098
all 3099
imp 3100 2981
imp 3101 82
imp 3102 82
imp 3066 3103
imp 3104 82
spec 3048 5 860
mp 3066 860 860
= 368 1102
imp 3108 82
all 3109
imp 3110 82
* 227 206
s 3112
= 7 3113
imp 3114 82
all 3115
imp 3116 82
* 1 3113
+ 3118 5
= 344 3119
imp 3120 82
all 3121
imp 3122 82
imp 3123 82
imp 3117 3124
imp 3125 82
s 227
* 3127 206
s 3128
= 669 3129
imp 3130 82
all 3131
imp 3132 82
* 1 3129
+ 3134 667
= 344 3135
imp 3136 82
all 3137
imp 3138 82
imp 3139 82
imp 3133 3140
imp 3141 82
imp 3126 3142
imp 3111 3143
* 152 344
s 3145
= 7 3146
imp 3147 82
all 3148
imp 3149 82
* 1 3146
+ 3151 5
= 443 3152
imp 3153 82
all 3154
imp 3155 82
imp 3156 82
imp 3150 3157
imp 3158 82
* 348 344
s 3160
= 733 3161
imp 3162 82
all 3163
imp 3164 82
* 1 3161
+ 3166 731
= 443 3167
imp 3168 82
all 3169
imp 3170 82
imp 3171 82
imp 3165 3172
imp 3173 82
imp 3159 3174
imp 1298 3175
all 3176
spec 3177 5 860
spec 3144 1 3178
= 2800 872
imp 3180 82
all 3181
imp 3182 82
= 368 495
imp 3184 82
all 3185
imp 3186 82
= 2855 5
imp 3188 82
all 3189
imp 3190 82
= 368 5
imp 3192 82
all 3193
imp 3194 82
imp 3191 3195
imp 3187 3196
= 205 17
imp 3198 82
all 3199
imp 3200 82
= 205 5
imp 3202 82
all 3203
imp 3204 82
imp 101 3205
imp 3201 3206
all 3207
spec 118 6 860
spec 3208 344 3209
spec 3197 438 3210
mp 494 3211 860
spec 95 344 860
mp 3183 3212 3213
mp 876 3179 3214
mp 3081 3215 860
intro 3216
intro 3217
gen 3218
gen 3219
mp 3100 860 3220
mp 2980 3221 860
intro 3222
mp 3102 3107 3223
intro 3224
mp 3105 3106 3225
intro 3226
mp 3050 3051 3227
intro 3228
mp 1262 860 3229
* 880 17
s 3231
= 347 3232
imp 3233 82
all 3234
imp 3235 82
* 1 3232
+ 3237 345
= 105 3238
imp 3239 82
all 3240
imp 3241 82
imp 3242 82
imp 3236 3243
imp 3244 82
= 205 3232
imp 3246 82
all 3247
imp 3248 82
+ 3237 120
= 105 3250
imp 3251 82
all 3252
imp 3253 82
imp 3254 82
imp 3249 3255
imp 3256 82
* 1110 105
s 3258
= 1577 3259
imp 3260 82
all 3261
imp 3262 82
* 1 3259
+ 3264 206
= 120 3265
imp 3266 82
all 3267
imp 3268 82
imp 3269 82
imp 3263 3270
imp 3271 82
= 7 3259
imp 3273 82
all 3274
imp 3275 82
+ 3264 5
= 120 3277
imp 3278 82
all 3279
imp 3280 82
imp 3281 82
imp 3276 3282
imp 3283 82
= 120 1
imp 3284 3285
imp 3272 3286
* 1302 120
s 3288
= 153 3289
imp 3290 82
all 3291
imp 3292 82
* 1 3289
+ 3294 17
= 206 3295
imp 3296 82
all 3297
imp 3298 82
imp 3299 82
imp 3293 3300
imp 3301 82
= 7 3289
imp 3303 82
all 3304
imp 3305 82
+ 3294 5
= 206 3307
imp 3308 82
all 3309
imp 3310 82
imp 3311 82
imp 3306 3312
imp 3313 82
imp 3314 97
imp 3302 3315
all 3316
= 153 3113
imp 3318 82
all 3319
imp 3320 82
+ 3118 17
= 344 3322
imp 3323 82
all 3324
imp 3325 82
imp 3326 82
imp 3321 3327
imp 3328 82
imp 3126 97
imp 3329 3330
all 3331
all 3332
= 443 295
imp 3334 82
all 3335
imp 3336 82
imp 3337 82
imp 293 3338
imp 3339 82
= 443 307
imp 3341 82
all 3342
imp 3343 82
imp 3344 82
imp 306 3345
imp 3346 82
imp 3347 97
imp 3340 3348
all 3349
all 3350
all 3351
spec 320 17 860
spec 3352 5 3353
spec 3333 204 3354
spec 3317 105 3355
spec 3287 1095 3356
mp 3257 3357 860
= 1577 207
imp 3359 82
all 3360
imp 3361 82
+ 438 1
= 3363 438
imp 3364 82
all 3365
imp 3366 82
* 438 105
s 3368
= 7 3369
imp 3370 82
all 3371
imp 3372 82
* 1 3369
+ 3374 5
= 120 3375
imp 3376 82
all 3377
imp 3378 82
imp 3379 82
imp 3373 3380
imp 3381 82
= 446 3259
imp 3383 82
all 3384
imp 3385 82
+ 3264 444
= 120 3387
imp 3388 82
all 3389
imp 3390 82
imp 3391 82
imp 3386 3392
imp 3393 82
imp 3382 3394
imp 3367 3395
imp 876 3097
all 3397
spec 3398 120 860
spec 3396 1 3399
spec 85 204 860
mp 3362 3400 3401
mp 2980 3402 860
mp 3245 3358 3403
mp 2959 3230 3404
intro 3405
mp 2962 3004 3406
intro 3407
mp 3003 860 3408
intro 3409
gen 3410
mp 2982 2996 3411
intro 3412
dne 3413
intro 3414
mp 478 860 860
intro 3416
intro 3417
mp 480 860 3418
intro 3419
dne 3420
mp 478 3415 3421
intro 3422
mp 462 860 860
intro 3424
intro 3425
mp 480 860 3426
intro 3427
dne 3428
mp 462 3423 3429
intro 3430
mp 481 860 860
intro 3432
intro 3433
mp 483 860 3434
intro 3435
dne 3436
mp 481 3431 3437
intro 3438
mp 339 860 860
intro 3440
intro 3441
mp 483 860 3442
intro 3443
dne 3444
mp 339 3439 3445
intro 3446
mp 484 3447 860
mp 2965 860 3448
intro 3449
gen 3450
mp 486 860 3451
intro 3452
dne 3453
mp 2958 860 3454
intro 3455
gen 3456
mp 489 860 3457
intro 3458
dne 3459
intro 3460
gen 3461
gen 3462
gen 3463
mp 553 2937 3464
intro 3465
imp 282 82
all 3467
* 289 1
+ 3469 5
= 3470 17
imp 3471 82
all 3472
imp 3473 82
imp 3474 82
imp 306 3475
imp 3476 82
imp 3477 82
all 3478
imp 3479 82
* 169 5
spec 425 3481 860
spec 3480 17 3482
imp 314 82
all 3484
imp 3485 82
spec 3484 1 860
= 3470 206
imp 3488 82
all 3489
imp 3490 82
imp 3491 82
imp 306 3492
imp 3493 82
imp 3494 314
* 152 206
s 3496
= 7 3497
imp 3498 82
all 3499
imp 3500 82
* 3497 1
+ 3502 5
= 3503 344
imp 3504 82
all 3505
imp 3506 82
imp 3507 82
imp 3501 3508
imp 3509 82
* 1 3497
+ 3511 5
= 344 3512
imp 3513 82
all 3514
imp 3515 82
imp 3516 82
imp 3501 3517
imp 3518 82
imp 3510 3519
all 3520
= 275 443
imp 3522 82
all 3523
imp 3524 82
imp 3525 82
imp 264 3526
imp 3527 82
= 443 266
imp 3529 82
all 3530
imp 3531 82
imp 3532 82
imp 264 3533
imp 3534 82
imp 3528 3535
all 3536
all 3537
spec 430 105 860
spec 3538 17 3539
spec 3521 5 3540
spec 3495 1 3541
mp 282 3542 860
mp 273 3487 3543
intro 3544
mp 3486 860 3545
intro 3546
gen 3547
mp 3468 3483 3548
intro 3549
dne 3550
gen 3551
gen 3552
gen 3553
mp 437 3466 3554
intro 3555
mp 264 860 860
intro 3557
intro 3558
mp 281 860 3559
intro 3560
dne 3561
mp 264 860 3562
mp 279 860 860
intro 3564
intro 3565
mp 281 860 3566
intro 3567
dne 3568
spec 297 1 860
= 206 1
* 289 5
+ 3572 17
= 3573 42
= 3469 294
spec 59 260 860
spec 3575 1 3576
refl 275
law 3578
subst 3574 274 265 3577 3579
= 1 3573
subst 3581 275 120 860 3579
subst 3571 275 266 3580 3582
mp 267 3570 3583
intro 3584
mp 299 860 3585
intro 3586
gen 3587
mp 278 3569 3588
intro 3589
dne 3590
mp 270 3563 3591
intro 3592
intro 3593
gen 3594
gen 3595
gen 3596
gen 3597
mp 431 3556 3598
intro 3599
= 245 152
imp 3601 82
all 3602
imp 3603 82
imp 3604 82
imp 244 3605
imp 3606 82
imp 3607 82
all 3608
imp 3609 82
imp 424 3610
all 3611
= 7 152
imp 3613 82
all 3614
imp 3615 82
* 152 1
+ 3617 5
= 3618 0
imp 3619 82
all 3620
imp 3621 82
imp 3622 82
imp 3616 3623
imp 3624 82
imp 3625 82
all 3626
imp 3627 82
ind 424
+ 51 0
= 3630 0
imp 3631 82
all 3632
imp 3633 82
imp 3634 82
imp 413 3635
imp 3636 82
spec 3626 0 860
spec 413 1 860
mp 413 860 3639
* 169 0
+ 3641 0
= 3642 0
spec 3632 0 860
* 6 0
+ 3645 0
= 3646 1
mul0 169
law 3648
add0 3641
law 3650
subst 3647 3641 0 3649 3651
mp 3643 3644 3652
intro 3653
mp 3634 3640 3654
intro 3655
mp 3637 3638 3656
intro 3657
mp 3628 3629 3658
= 7 204
imp 3660 82
all 3661
imp 3662 82
+ 215 5
= 3664 227
imp 3665 82
all 3666
imp 3667 82
imp 3668 82
imp 3663 3669
imp 3670 82
imp 3671 82
all 3672
imp 3673 82
mp 418 860 860
intro 3675
intro 3676
mp 420 860 3677
intro 3678
dne 3679
= 7 207
imp 3681 82
all 3682
imp 3683 82
* 207 1
+ 3685 5
= 3686 204
imp 3687 82
all 3688
imp 3689 82
imp 3690 82
imp 3684 3691
imp 3692 82
imp 3693 82
all 3694
imp 3695 82
= 6 227
imp 3697 82
+ 348 1
= 3699 204
imp 3700 82
all 3701
imp 3702 82
+ 215 152
= 3704 227
imp 3705 82
all 3706
imp 3707 82
imp 3708 82
imp 3703 3709
imp 3710 82
spec 3694 6 860
= 153 204
imp 3713 82
all 3714
imp 3715 82
= 152 1
imp 3717 82
+ 3127 1
= 3719 5
imp 3720 82
all 3721
imp 3722 82
imp 3718 3723
imp 3195 3724
spec 191 6 860
spec 3725 227 3726
mp 3716 3727 860
mp 3698 3728 860
mp 3703 860 3729
+ 232 6
= 3731 152
spec 3706 1 860
+ 212 152
= 3734 1
s 245
+ 212 17
s 3737
= 3738 169
refl 3736
law 3740
subst 3739 245 17 860 3741
addS 232 5
law 3743
subst 3735 3736 152 3742 3744
mp 3732 3733 3745
intro 3746
mp 3708 3730 3747
intro 3748
mp 3711 3712 3749
intro 3750
mp 3696 860 3751
intro 3752
= 409 204
imp 3754 82
all 3755
imp 3756 82
+ 215 0
= 3758 227
imp 3759 82
all 3760
imp 3761 82
imp 3762 82
imp 3757 3763
imp 3764 82
spec 3694 0 860
spec 413 105 860
mp 3757 860 3767
* 227 169
+ 3769 0
= 3770 152
spec 3760 169 860
* 204 6
+ 3773 0
= 3774 1
+ 232 227
+ 212 204
= 3777 1
+ 57 1
+ 57 152
= 3779 3780
= 1 204
= 1 152
refl 6
law 3784
subst 3783 6 227 860 3785
refl 227
law 3787
subst 3782 227 6 3786 3788
+ 51 6
refl 3790
law 3791
subst 3781 6 227 3789 3792
subst 3778 3731 152 3745 3793
mulS 227 1
law 3795
add0 3769
law 3797
subst 3775 3769 3776 3796 3798
subst 3775 3776 152 3794 3799
mp 3771 3772 3800
intro 3801
mp 3762 3768 3802
intro 3803
mp 3765 3766 3804
intro 3805
mp 3696 860 3806
intro 3807
mp 3698 3753 3808
intro 3809
dne 3810
mp 3696 860 3811
intro 3812
gen 3813
mp 417 3680 3814
intro 3815
dne 3816
intro 3817
mp 244 860 860
intro 3819
intro 3820
mp 420 860 3821
intro 3822
dne 3823
mp 244 3818 3824
mp 3674 860 3825
intro 3826
gen 3827
mp 423 860 3828
intro 3829
dne 3830
intro 3831
gen 3832
mp 3612 3659 3833
gen 3834
mp 426 3600 3835
intro 3836
imp 90 413
spec 159 0 860
spec 3838 1 3839
spec 90 1 860
mp 90 3840 3841
gen 3842
mp 414 3837 3843
intro 3844
* 17 0
+ 5 3846
+ 5 63
= 3847 3848
imp 3849 82
all 3850
imp 3851 82
spec 404 0 860
* 5 0
+ 1 3854
= 3855 3855
spec 3850 0 860
refl 3855
law 3858
mp 3856 3857 3859
intro 3860
mp 3852 3853 3861
intro 3862
gen 3863
gen 3864
mp 408 3845 3865
intro 3866
= 5 322
= 17 322
= 205 3053
imp 3870 82
all 3871
imp 3872 82
+ 3058 120
= 105 3874
imp 3875 82
all 3876
imp 3877 82
imp 3878 82
imp 3873 3879
imp 3880 82
= 7 3053
imp 3882 82
all 3883
imp 3884 82
+ 3058 5
= 105 3886
imp 3887 82
all 3888
imp 3889 82
imp 3890 82
imp 3885 3891
imp 3892 82
= 105 1
imp 3893 3894
imp 3881 3895
* 322 105
s 3897
= 153 3898
imp 3899 82
all 3900
imp 3901 82
* 1 3898
+ 3903 17
= 120 3904
imp 3905 82
all 3906
imp 3907 82
imp 3908 82
imp 3902 3909
imp 3910 82
= 7 3898
imp 3912 82
all 3913
imp 3914 82
+ 3903 5
= 120 3916
imp 3917 82
all 3918
imp 3919 82
imp 3920 82
imp 3915 3921
imp 3922 82
imp 3923 97
imp 3911 3924
all 3925
= 344 295
imp 3927 82
all 3928
imp 3929 82
imp 3930 82
imp 293 3931
imp 3932 82
= 344 307
imp 3934 82
all 3935
imp 3936 82
imp 3937 82
imp 306 3938
imp 3939 82
imp 3940 97
imp 3933 3941
all 3942
all 3943
all 3944
spec 320 5 860
spec 3945 1 3946
spec 318 0 3947
spec 3926 17 3948
spec 3896 322 3949
mp 380 3950 860
mp 339 3951 860
intro 3952
mp 380 860 860
intro 3954
intro 3955
mp 382 860 3956
intro 3957
dne 3958
mp 380 3953 3959
intro 3960
mp 367 860 860
intro 3962
intro 3963
mp 382 860 3964
intro 3965
dne 3966
mp 367 3961 3967
intro 3968
mp 383 860 860
intro 3970
intro 3971
mp 385 860 3972
intro 3973
dne 3974
mp 383 3969 3975
intro 3976
mp 385 860 3442
intro 3978
dne 3979
mp 339 3977 3980
intro 3981
mp 386 3982 860
mp 3869 860 3983
intro 3984
gen 3985
mp 388 860 3986
intro 3987
dne 3988
mp 3868 860 3989
intro 3990
gen 3991
mp 391 860 3992
intro 3993
dne 3994
intro 3995
gen 3996
gen 3997
mp 396 3867 3998
intro 3999
+ 3469 17
= 4001 206
imp 4002 82
all 4003
imp 4004 82
imp 4005 82
imp 293 4006
imp 4007 82
* 204 206
s 4009
= 368 4010
imp 4011 82
all 4012
imp 4013 82
* 4010 1
+ 4015 105
= 4016 344
imp 4017 82
all 4018
imp 4019 82
imp 4020 82
imp 4014 4021
imp 4022 82
= 7 4010
imp 4024 82
all 4025
imp 4026 82
+ 4015 5
= 4028 344
imp 4029 82
all 4030
imp 4031 82
imp 4032 82
imp 4027 4033
imp 4034 82
= 17 1
imp 4035 4036
imp 4023 4037
* 207 344
s 4039
= 153 4040
imp 4041 82
all 4042
imp 4043 82
* 4040 1
+ 4045 17
= 4046 443
imp 4047 82
all 4048
imp 4049 82
imp 4050 82
imp 4044 4051
imp 4052 82
= 7 4040
imp 4054 82
all 4055
imp 4056 82
+ 4045 5
= 4058 443
imp 4059 82
all 4060
imp 4061 82
imp 4062 82
imp 4057 4063
imp 4064 82
imp 4065 97
imp 4053 4066
all 4067
= 233 495
imp 4069 82
all 4070
imp 4071 82
imp 4072 82
imp 231 4073
imp 4074 82
= 245 495
imp 4076 82
all 4077
imp 4078 82
imp 4079 82
imp 244 4080
imp 4081 82
imp 4082 97
imp 4075 4083
all 4084
all 4085
spec 257 120 860
spec 4086 259 4087
spec 4068 5 4088
spec 4038 1 4089
* 1 4010
+ 4091 5
= 344 4092
imp 4093 82
all 4094
imp 4095 82
imp 4096 82
imp 4027 4097
imp 4098 82
imp 4099 4035
* 3146 1
+ 4101 5
= 4102 443
imp 4103 82
all 4104
imp 4105 82
imp 4106 82
imp 3150 4107
imp 4108 82
imp 3159 4109
all 4110
= 495 266
imp 4112 82
all 4113
imp 4114 82
imp 4115 82
imp 264 4116
imp 4117 82
= 275 495
imp 4119 82
all 4120
imp 4121 82
imp 4122 82
imp 264 4123
imp 4124 82
imp 4118 4125
all 4126
all 4127
spec 286 120 860
spec 4128 105 4129
spec 4111 17 4130
spec 4100 5 4131
mp 302 4132 860
mp 4008 4090 4133
spec 4100 1 4131
mp 314 4135 860
mp 3494 4134 4136
intro 4137
intro 4138
gen 4139
gen 4140
gen 4141
gen 4142
gen 4143
mp 321 4000 4144
intro 4145
mp 272 860 3559
intro 4147
dne 4148
mp 264 860 4149
mp 270 860 860
intro 4151
intro 4152
mp 272 860 4153
intro 4154
dne 4155
spec 4003 1 860
= 3573 1
= 1 206
refl 120
law 4160
subst 4159 120 266 860 4161
subst 4158 266 120 4162 3580
mp 276 4157 4163
intro 4164
mp 4005 860 4165
intro 4166
gen 4167
mp 269 4156 4168
intro 4169
dne 4170
mp 279 4150 4171
intro 4172
intro 4173
gen 4174
gen 4175
gen 4176
gen 4177
mp 287 4146 4178
intro 4179
imp 217 82
all 4181
= 105 17
= 213 3737
= 2138 2600
= 120 105
imp 4185 4186
= 2212 13
= 206 5
imp 4188 4189
all 4190
spec 46 105 860
spec 4191 17 4192
spec 4187 212 4193
+ 2966 120
= 4195 1
= 344 1
+ 3685 105
+ 2966 105
= 4198 4199
= 8 105
imp 4201 82
all 4202
imp 4203 82
imp 4204 4036
imp 114 4205
spec 195 5 860
spec 4206 1 4207
= 368 207
imp 4209 82
all 4210
imp 4211 82
= 205 438
imp 4213 82
all 4214
imp 4215 82
+ 515 105
= 4217 344
+ 3685 120
= 4219 344
imp 4220 180
imp 4218 4221
imp 4216 4222
= 1577 872
imp 4224 82
all 4225
imp 4226 82
+ 1068 120
= 4228 443
* 438 1
+ 4230 206
= 4231 443
imp 4232 180
imp 4229 4233
imp 4227 4234
all 4235
= 3363 1102
imp 4237 82
all 4238
imp 4239 82
+ 1145 206
= 4241 495
* 872 1
+ 4243 17
= 4244 495
imp 4245 180
imp 4242 4246
imp 4240 4247
all 4248
all 4249
= 205 1294
imp 4251 82
all 4252
imp 4253 82
+ 1337 105
= 4255 666
* 1102 1
+ 4257 17
= 4258 666
imp 4259 180
imp 4256 4260
imp 4254 4261
all 4262
all 4263
all 4264
= 213 730
= 216 730
imp 4267 180
imp 4266 4268
imp 211 4269
all 4270
all 4271
all 4272
all 4273
spec 225 206 860
spec 4274 120 4275
spec 4265 17 4276
spec 4250 105 4277
spec 4236 1 4278
spec 4223 5 4279
mp 4212 4280 860
mp 217 4281 860
mp 214 4282 860
mp 101 4208 4283
= 1577 438
imp 4285 82
all 4286
imp 4287 82
= 4195 344
= 4198 344
imp 4290 4204
imp 4289 4291
imp 4288 4292
= 3363 872
imp 4294 82
all 4295
imp 4296 82
+ 1068 206
= 4298 443
+ 4230 120
= 4300 443
imp 4301 180
imp 4299 4302
imp 4297 4303
all 4304
+ 872 1
= 4306 1102
imp 4307 82
all 4308
imp 4309 82
+ 1145 344
= 4311 495
imp 4312 4246
imp 4310 4313
all 4314
all 4315
spec 4265 105 4276
spec 4316 17 4317
spec 4305 5 4318
spec 4293 1 4319
mp 211 4320 860
mp 214 4321 860
mp 217 4322 860
mp 180 4284 4323
subst 996 5 1 4324 1016
subst 1026 1 5 4325 1043
refl 3737
law 4327
subst 4200 5 1 4326 4328
= 1 4217
refl 216
law 4331
subst 4330 216 206 860 4332
subst 4197 216 3737 4329 4333
subst 4196 206 3737 4334 860
mp 4184 4194 4335
mp 4183 860 4336
intro 4337
gen 4338
mp 4182 860 4339
intro 4340
dne 4341
mp 37 860 4342
intro 4343
gen 4344
mp 236 860 4345
intro 4346
dne 4347
intro 4348
mp 249 860 860
intro 4350
intro 4351
mp 251 860 4352
intro 4353
dne 4354
mp 249 4349 4355
intro 4356
mp 251 860 3821
intro 4358
dne 4359
mp 244 4357 4360
intro 4361
mp 252 4362 860
intro 4363
mp 237 860 860
intro 4365
intro 4366
mp 239 860 4367
intro 4368
dne 4369
mp 237 4364 4370
intro 4371
mp 231 860 860
intro 4373
intro 4374
mp 239 860 4375
intro 4376
dne 4377
mp 231 4372 4378
intro 4379
mp 240 4380 860
intro 4381
intro 4382
gen 4383
gen 4384
gen 4385
gen 4386
mp 258 4180 4387
intro 4388
s 4195
+ 4390 1
= 4391 4195
imp 4392 82
all 4393
imp 4394 82
spec 165 213 860
+ 4217 1
= 4397 4195
imp 4398 82
all 4399
imp 4400 82
= 4391 4217
imp 4402 82
all 4403
imp 4404 82
+ 3368 206
s 4406
+ 4407 1
* 438 17
+ 4409 120
= 4408 4410
imp 4411 82
all 4412
imp 4413 82
+ 4410 1
= 4415 5
imp 4416 82
all 4417
imp 4418 82
= 4408 5
imp 4420 82
all 4421
imp 4422 82
imp 4419 4423
imp 4414 4424
* 872 120
+ 4426 344
s 4427
+ 4428 1
= 4429 17
imp 4430 82
all 4431
imp 4432 82
= 4429 5
imp 4434 82
all 4435
imp 4436 82
imp 101 4437
imp 4433 4438
all 4439
s 213
spec 118 4441 860
spec 4440 216 4442
spec 4425 213 4443
+ 2966 207
+ 4445 1
= 4446 4217
imp 4447 82
all 4448
imp 4449 82
= 4391 4445
imp 4451 82
all 4452
imp 4453 82
+ 3368 438
= 4408 4455
imp 4456 82
all 4457
imp 4458 82
+ 4455 1
= 4460 5
imp 4461 82
all 4462
imp 4463 82
imp 4464 4423
imp 4459 4465
spec 4440 3777 4442
spec 4466 216 4467
+ 2966 204
+ 4469 1
= 4470 4445
imp 4471 82
all 4472
imp 4473 82
= 4391 4469
imp 4475 82
all 4476
imp 4477 82
+ 3368 207
= 4408 4479
imp 4480 82
all 4481
imp 4482 82
+ 4479 1
= 4484 5
imp 4485 82
all 4486
imp 4487 82
imp 4488 4423
imp 4483 4489
+ 212 227
spec 4440 4491 4442
spec 4490 3777 4492
= 4441 4491
= 4390 1
imp 4495 4423
spec 103 4441 860
spec 4496 4491 4497
= 1 4469
addS 212 105
law 4500
refl 4491
law 4502
subst 4499 4491 4441 4501 4503
mp 4494 4498 4504
mp 4478 4493 4505
+ 2966 1
= 4507 2966
imp 4508 82
all 4509
imp 4510 82
+ 3368 1
= 4512 3368
imp 4513 82
all 4514
imp 4515 82
= 1577 5
imp 4517 82
all 4518
imp 4519 82
+ 3368 5
= 4484 4521
imp 4522 82
all 4523
imp 4524 82
imp 4520 4525
imp 4516 4526
+ 4426 1
= 4528 4426
imp 4529 82
all 4530
imp 4531 82
+ 4426 17
+ 4533 1
+ 4426 5
= 4534 4535
imp 4536 82
all 4537
imp 4538 82
imp 101 4539
imp 4532 4540
all 4541
* 1102 206
+ 4543 1
= 4544 105
imp 4545 82
all 4546
imp 4547 82
+ 4543 17
+ 4549 1
= 4550 128
imp 4551 82
all 4552
imp 4553 82
imp 101 4554
imp 4548 4555
all 4556
all 4557
spec 137 212 860
spec 4558 212 4559
spec 4542 227 4560
spec 4527 204 4561
spec 85 212 860
mp 4511 4562 4563
mp 211 4564 860
mp 4474 4506 4565
mp 4454 4468 4566
+ 515 1
= 4568 4217
imp 4569 82
all 4570
imp 4571 82
= 4446 515
imp 4573 82
all 4574
imp 4575 82
= 4460 4409
imp 4577 82
all 4578
imp 4579 82
+ 4409 1
= 4581 5
imp 4582 82
all 4583
imp 4584 82
imp 4585 4464
imp 4580 4586
+ 4426 872
+ 4588 1
= 4589 17
imp 4590 82
all 4591
imp 4592 82
= 4589 5
imp 4594 82
all 4595
imp 4596 82
imp 101 4597
imp 4593 4598
all 4599
spec 118 3777 860
spec 4600 215 4601
spec 4587 216 4602
* 207 152
+ 4604 1
= 4605 515
imp 4606 82
all 4607
imp 4608 82
= 4446 4604
imp 4610 82
all 4611
imp 4612 82
* 438 227
= 4460 4614
imp 4615 82
all 4616
imp 4617 82
+ 4614 1
= 4619 5
imp 4620 82
all 4621
imp 4622 82
imp 4623 4464
imp 4618 4624
spec 4600 3773 4601
spec 4625 215 4626
= 3777 3773
= 4445 1
imp 4629 4464
spec 103 3777 860
spec 4630 3773 4631
= 1 4604
mulS 204 5
law 4634
refl 3773
law 4636
subst 4633 3773 3777 4635 4637
mp 4628 4632 4638
mp 4613 4627 4639
= 4619 1068
imp 4641 82
all 4642
imp 4643 82
imp 3195 4644
imp 3367 4645
= 4306 872
imp 4647 82
all 4648
imp 4649 82
* 872 17
+ 4651 1
= 4652 1145
imp 4653 82
all 4654
imp 4655 82
imp 101 4656
imp 4650 4657
all 4658
+ 1102 1
= 4660 105
imp 4661 82
all 4662
imp 4663 82
* 1102 17
+ 4665 1
= 4666 141
imp 4667 82
all 4668
imp 4669 82
imp 101 4670
imp 4664 4671
all 4672
all 4673
spec 150 204 860
spec 4674 204 4675
spec 4659 6 4676
spec 4646 1 4677
mp 3362 4678 3401
mp 188 4679 860
mp 4609 4640 4680
mp 4576 4603 4681
= 216 216
spec 4570 17 860
mp 4683 4684 4332
intro 4685
mp 4572 4682 4686
mp 4450 4567 4687
mp 4405 4444 4688
= 216 213
= 4217 1
imp 4691 4419
spec 103 216 860
spec 4692 213 4693
= 1 4195
refl 213
law 4696
subst 4695 213 206 860 4697
subst 4691 206 213 4698 860
mp 4690 4694 4699
mp 4401 4689 4700
mp 4395 4396 4701
intro 4702
imp 180 82
spec 202 1 860
spec 201 5 4705
mp 4704 4706 860
mp 188 4703 4707
intro 4708
dne 4709
intro 4710
intro 4711
intro 4712
gen 4713
gen 4714
gen 4715
gen 4716
gen 4717
gen 4718
mp 226 4389 4719
intro 4720
imp 1026 82
spec 191 1 860
spec 190 5 4723
imp 114 82
imp 4725 4204
spec 182 5 860
spec 4726 1 4727
mp 176 4728 860
mp 180 4724 4729
imp 4036 114
spec 103 5 860
spec 4731 1 4732
subst 1026 1 5 860 1043
mp 97 4733 4734
mp 101 860 4735
intro 4736
mp 4722 4730 4737
intro 4738
gen 4739
gen 4740
mp 203 4721 4741
intro 4742
= 153 17
imp 4744 82
all 4745
imp 4746 82
spec 165 5 860
= 368 17
imp 4749 82
all 4750
imp 4751 82
imp 101 3195
imp 4752 4753
spec 3208 1 3209
spec 4754 5 4755
imp 4036 82
imp 4757 3195
imp 114 4758
spec 191 5 860
spec 4759 1 4760
mp 101 4761 860
mp 184 4762 860
mp 188 4756 4763
mp 180 4764 860
mp 4747 4748 4765
intro 4766
dne 4767
intro 4768
intro 4769
gen 4770
gen 4771
mp 196 4743 4772
intro 4773
spec 174 1 860
mp 168 4775 860
= 205 105
imp 4777 82
all 4778
imp 4779 82
spec 4778 1 860
+ 204 5
= 4782 1
= 1 126
refl 128
law 4785
subst 4784 128 17 860 4786
subst 1404 17 128 4787 1406
= 4782 121
subst 996 5 169 860 1016
+ 322 2600
+ 105 169
+ 120 6
= 1 4793
= 4793 1
+ 105 409
+ 322 5
+ 120 4797
= 4798 1
+ 322 106
+ 120 5
+ 322 4801
= 4802 409
spec 2139 1 2140
refl 4800
law 4805
subst 4803 106 2600 4804 4806
+ 120 409
+ 322 121
= 4808 4809
+ 206 8
+ 5 2211
= 4811 4812
all 4813
spec 34 105 860
spec 4814 322 4815
spec 4810 1 4816
subst 4799 4800 4791 4807 4817
= 4793 121
= 6 1
+ 1 322
spec 15 1 860
spec 14 322 4822
+ 5 322
= 1 4824
= 4824 1
+ 1 0
s 4827
+ 5 0
s 4829
= 4830 169
add0 1
law 4832
refl 4828
law 4834
subst 4831 4827 1 4833 4835
addS 1 0
law 4837
subst 4826 4828 169 4836 4838
refl 4821
law 4840
subst 4825 4821 169 4839 4841
subst 4820 4821 409 4823 4842
refl 4792
law 4844
subst 4819 169 409 4843 4845
subst 4795 4796 4791 4818 4846
subst 4794 4792 4791 4847 4845
+ 322 105
+ 4849 1
+ 322 120
+ 4851 5
= 4852 1
+ 4851 1
= 4854 4809
+ 4797 1
+ 322 8
= 4856 4857
all 4858
spec 23 322 860
spec 4859 105 4860
spec 4855 1 4861
subst 4853 4800 4791 4807 4862
= 4782 13
= 204 1
+ 105 322
spec 2139 322 2140
+ 120 322
= 1 4868
= 4868 1
+ 105 0
s 4871
+ 120 0
s 4873
= 4874 169
add0 105
law 4876
refl 4872
law 4878
subst 4875 4871 105 4877 4879
addS 105 0
law 4881
subst 4870 4872 227 4880 4882
refl 4866
law 4884
subst 4869 4866 227 4883 4885
subst 4865 4866 4849 4867 4886
refl 368
law 4888
subst 4864 227 4849 4887 4889
subst 4783 4850 4791 4863 4890
subst 4783 4791 4792 4848 4891
subst 4789 169 5 4790 4892
subst 4783 128 17 4788 4893
mp 4749 4781 4894
intro 4895
mp 4780 860 4896
intro 4897
gen 4898
mp 172 4776 4899
intro 4900
dne 4901
mp 4752 860 4902
intro 4903
= 105 106
subst 1026 1 0 860 1043
= 1 4871
+ 17 0
add0 17
law 4909
refl 4908
law 4911
subst 4907 4908 17 4910 4912
subst 4905 0 1 4906 4913
subst 3894 25 5 860 4914
mp 37 860 4915
intro 4916
dne 4917
mp 4752 860 4918
intro 4919
mp 168 4904 4920
intro 4921
dne 4922
mp 4752 860 4923
intro 4924
gen 4925
mp 100 860 4926
intro 4927
dne 4928
intro 4929
intro 4930
gen 4931
gen 4932
mp 192 4774 4933
intro 4934
imp 188 82
= 8 152
imp 4937 82
all 4938
imp 4939 82
imp 4936 4940
all 4941
imp 182 4942
all 4943
imp 90 82
= 8 0
imp 4946 82
all 4947
imp 4948 82
imp 4945 4949
all 4950
ind 182
mp 90 860 3841
intro 4953
dne 4954
intro 4955
gen 4956
mp 4951 4952 4957
= 25 227
imp 4959 82
all 4960
imp 4961 82
= 8 204
imp 4963 82
all 4964
imp 4965 82
spec 159 1 860
spec 158 17 4967
= 121 5
imp 4969 82
all 4970
imp 4971 82
imp 4972 82
= 8 120
imp 4974 82
all 4975
imp 4976 82
imp 4973 4977
spec 4978 1 860
= 205 6
imp 4980 82
all 4981
imp 4982 82
imp 4972 4983
spec 159 17 860
spec 4984 1 4985
mp 114 4986 860
subst 3205 169 5 4790 4987
mp 4752 860 4988
intro 4989
mp 4725 4979 4990
mp 4204 4968 4991
subst 4966 169 5 4790 4992
mp 4962 860 4993
intro 4994
gen 4995
mp 172 4776 4996
intro 4997
dne 4998
mp 4940 860 4999
intro 5000
= 8 227
imp 5002 82
all 5003
imp 5004 82
spec 90 6 860
subst 5005 0 1 4906 5006
mp 4940 860 5007
intro 5008
mp 168 5001 5009
intro 5010
dne 5011
intro 5012
gen 5013
intro 5014
gen 5015
mp 4944 4958 5016
mp 183 4935 5017
intro 5018
= 169 0
imp 5020 82
= 6 169
imp 5022 82
all 5023
imp 5024 82
imp 5021 5025
imp 174 5026
all 5027
= 0 0
imp 5029 82
= 0 169
imp 5031 82
all 5032
imp 5033 82
imp 5030 5034
ind 174
refl 0
law 5037
mp 5029 860 5038
intro 5039
dne 5040
intro 5041
mp 5035 5036 5042
= 169 169
spec 5023 1 860
refl 169
law 5046
mp 5044 5045 5047
intro 5048
intro 5049
intro 5050
gen 5051
mp 5028 5043 5052
mp 175 5019 5053
intro 5054
nz 1
law 5056
+ 5 169
= 5058 4829
+ 1 6
= 5060 4827
= 6 0
imp 5061 5062
+ 1 152
= 5064 13
= 152 5
imp 5065 5066
all 5067
spec 46 169 860
spec 5068 0 5069
spec 5063 5 5070
+ 17 6
= 5072 1
+ 152 5
= 5074 1
= 1 4908
add0 5
law 5077
refl 4829
law 5079
subst 5076 4829 5 5078 5080
subst 5075 5 4829 5081 860
+ 322 13
= 1 5074
+ 322 17
+ 5085 5
= 5086 1
+ 322 18
= 5088 409
= 25 42
spec 15 5 860
spec 5090 1 5091
refl 4857
law 5093
subst 5089 8 13 5092 5094
+ 5085 1
+ 322 25
= 5096 5097
spec 4859 5 4860
spec 5098 1 5099
subst 5087 4857 5083 5095 5100
= 5074 13
spec 5090 322 5091
+ 17 322
= 1 5104
= 5104 1
s 4908
= 5107 169
refl 4830
law 5109
subst 5108 4829 5 5078 5110
addS 5 0
law 5112
subst 5106 4830 6 5111 5113
refl 4824
law 5115
subst 5105 4824 6 5114 5116
subst 3717 4824 4797 5103 5117
refl 7
law 5119
subst 5102 6 4797 5118 5120
subst 5075 4856 5083 5101 5121
subst 5084 7 5083 5122 5120
+ 5 409
+ 17 4797
= 5125 1
+ 17 409
= 5127 5097
+ 105 8
+ 5 106
= 5129 5130
all 5131
spec 34 5 860
spec 5132 322 5133
spec 5128 1 5134
subst 5126 4857 5083 5095 5135
= 5072 25
refl 5058
law 5138
subst 5137 169 409 4843 5139
subst 5073 5124 5083 5136 5140
subst 5073 5083 7 5123 5141
subst 5073 7 4829 5082 5142
mp 5059 5071 5143
mp 5020 5057 5144
mp 82 860 5145
intro 5146
gen 5147
mp 163 860 5148
intro 5149
dne 5150
intro 5151
gen 5152
mp 166 5055 5153
intro 5154
= 368 152
imp 5156 82
all 5157
imp 5158 82
spec 5157 1 860
+ 227 5
= 5161 169
= 1 128
refl 25
law 5164
subst 5163 25 5 860 5165
subst 996 5 25 5166 1016
= 5161 1
+ 322 42
s 25
s 128
= 1 5171
= 5171 1
+ 42 322
+ 2565 322
= 5175 1
+ 1 5085
= 5124 4857
spec 34 1 860
spec 33 322 5179
spec 5178 17 5180
+ 1 5104
+ 5 4866
= 5183 8
spec 2601 322 2602
refl 5182
law 5186
subst 5184 5104 5085 5185 5187
+ 2565 1
= 5189 5130
spec 23 1 860
spec 22 17 5191
spec 5190 322 5192
subst 5176 5182 5177 5188 5193
subst 5176 5177 5169 5181 5194
s 42
= 1 5175
+ 42 0
s 5198
+ 2565 0
s 5200
= 5201 169
add0 42
law 5203
refl 5199
law 5205
subst 5202 5198 42 5204 5206
addS 42 0
law 5208
subst 5176 5199 5196 5207 5209
refl 5174
law 5211
subst 5197 5174 5196 5210 5212
= 5171 169
refl 5170
law 5215
subst 5214 25 42 2603 5216
subst 5173 5196 5174 5213 5217
subst 5173 5174 5169 5195 5218
subst 5172 5170 5169 5219 5216
+ 4849 5
= 5221 1
+ 322 128
= 5223 409
refl 5097
law 5225
subst 5224 25 42 2603 5226
= 4850 4800
spec 4859 17 4860
spec 5228 1 5229
subst 5222 5097 5169 5227 5230
= 5161 13
= 227 1
= 1 4866
= 4866 1
= 4872 169
refl 5107
law 5237
subst 5236 4908 17 4910 5238
addS 17 0
law 5240
subst 5235 5107 152 5239 5241
refl 5104
law 5243
subst 5234 5104 152 5242 5244
subst 5233 5104 5085 5185 5245
refl 153
law 5247
subst 5232 152 5085 5246 5248
subst 5168 5096 5169 5231 5249
subst 5168 5169 5170 5220 5250
subst 5162 25 5 5167 5251
mp 154 5160 5252
intro 5253
mp 5159 860 5254
intro 5255
gen 5256
mp 100 860 5257
intro 5258
dne 5259
intro 5260
gen 5261
gen 5262
mp 160 5155 5263
intro 5264
+ 638 1
= 5266 139
imp 5267 82
all 5268
imp 5269 82
+ 1774 1
= 5271 638
imp 5272 82
all 5273
imp 5274 82
+ 2029 657
+ 638 5276
= 5277 139
spec 5273 5276 860
+ 602 57
+ 1774 5280
= 5281 542
+ 206 5
+ 344 17
= 1 5284
refl 5283
law 5286
subst 5285 5283 120 860 5287
subst 4159 120 5283 5288 4161
* 5284 5
+ 602 5290
+ 1774 5291
* 5284 1
= 5292 5293
= 1 4801
refl 106
law 5296
subst 5295 106 17 860 5297
subst 1404 17 106 5298 1406
= 5292 1
+ 2029 1969
+ 1095 5301
+ 57 5302
* 5283 106
* 5284 4801
= 1 5305
= 5305 1
+ 5 206
* 5308 2600
+ 17 344
+ 5 120
* 5310 5311
= 5312 1
+ 57 2029
+ 1095 1969
+ 5314 5315
+ 2174 602
+ 345 1980
+ 5317 5318
= 5319 1
+ 2029 5315
+ 57 5321
+ 602 5318
+ 2174 5323
+ 2174 1
= 5324 5325
+ 602 2123
+ 602 1
+ 345 5328
= 5327 5329
+ 1969 8
+ 5 2226
= 5331 5332
all 5333
spec 34 2029 860
spec 5334 1095 5335
spec 5330 1969 5336
refl 5322
law 5338
subst 5326 5321 5302 5337 5339
+ 5317 1
+ 2174 5328
= 5341 5342
+ 604 5
+ 5344 1
+ 604 8
= 5345 5346
all 5347
spec 23 57 860
spec 5348 2029 5349
spec 5343 5315 5350
subst 5320 5322 5303 5340 5351
* 5 2600
* 206 2600
+ 5353 5354
* 17 5311
* 344 5311
+ 5356 5357
= 5358 1
+ 5314 5354
+ 5317 5357
= 5361 5341
= 5357 1
+ 556 638
+ 618 1774
= 5365 1
+ 1095 638
+ 345 1774
= 5368 2123
spec 2035 105 2036
refl 5367
law 5371
subst 5369 638 1969 5370 5372
+ 1 1774
= 5365 5374
refl 5364
law 5376
subst 5375 556 1095 2051 5377
subst 5366 5367 5315 5373 5378
* 344 8
+ 618 620
= 5380 5381
* 443 8
+ 710 712
= 5383 5384
all 5385
spec 67 206 860
spec 5386 1 5387
spec 5382 105 5388
subst 5363 5364 5315 5379 5389
refl 5360
law 5391
subst 5362 5354 5315 5390 5392
+ 1 5357
= 5358 5394
= 5356 1
+ 52 2029
+ 62 602
+ 1 602
= 5398 5399
= 63 2027
spec 59 5 860
spec 5401 1 5402
refl 5397
law 5404
subst 5400 52 57 5403 5405
* 105 8
+ 141 398
= 5407 5408
all 5409
spec 67 5 860
spec 5410 1 5411
spec 65 105 5412
subst 5396 5397 5314 5406 5413
refl 5355
law 5415
subst 5395 5353 5314 5414 5416
subst 5359 5360 5316 5393 5417
* 5310 1
+ 63 620
= 5419 5420
* 128 1
+ 398 52
= 5422 5423
all 5424
spec 73 5 860
spec 5425 206 5426
spec 5421 2600 5427
subst 5313 5355 5316 5418 5428
subst 5313 5316 5303 5352 5429
* 5308 106
* 5310 4801
= 5432 5419
refl 5431
law 5434
subst 5433 106 2600 4804 5435
* 1 4801
= 5305 5437
spec 2672 5 2673
refl 5304
law 5440
subst 5438 5283 5308 5439 5441
subst 5307 5431 5309 5436 5442
subst 5307 5309 5303 5430 5443
subst 5306 5304 5303 5444 5441
+ 1095 2029
+ 57 5446
+ 1969 5447
+ 345 602
+ 2174 5449
+ 1980 5450
= 5451 1
+ 1969 5446
+ 57 5453
+ 1980 5449
+ 2174 5455
= 5456 5325
= 5455 1
+ 1969 2029
+ 1095 5459
+ 1980 602
+ 345 5461
= 5462 2123
+ 1980 1
+ 1 1980
= 5464 5465
spec 15 1969 860
spec 5466 2029 5467
refl 5460
law 5469
subst 5463 5459 5301 5468 5470
+ 1980 2123
+ 345 5464
= 5472 5473
* 206 443
+ 5475 8
+ 5475 1
+ 5 5477
= 5476 5478
all 5479
spec 34 1969 860
spec 5480 1095 5481
spec 5474 2029 5482
subst 5458 5460 5302 5471 5483
refl 5454
law 5485
subst 5457 5453 5302 5484 5486
+ 1980 5325
+ 2174 5464
= 5488 5489
spec 5480 57 5481
spec 5490 5446 5491
subst 5452 5454 5303 5487 5492
* 5283 1
+ 2029 5494
+ 1969 5495
+ 1980 5291
= 5497 5464
= 5291 1
+ 57 1095
+ 2029 5500
+ 2174 345
+ 602 5502
= 5503 1
+ 2029 1095
+ 57 5505
+ 602 345
+ 2174 5507
= 5508 5325
= 5328 5399
spec 15 2029 860
spec 5510 1095 5511
refl 5506
law 5513
subst 5509 5505 5446 5512 5514
+ 602 5325
= 5516 5342
spec 5334 57 5335
spec 5517 1095 5518
subst 5504 5506 5447 5515 5519
= 5291 5328
= 5290 1
* 5308 1
* 5310 5
= 5524 1
+ 52 556
+ 62 618
= 5527 1
+ 57 556
+ 2174 618
= 5530 5325
refl 5529
law 5532
subst 5531 556 1095 2051 5533
+ 1 618
= 5527 5535
refl 5526
law 5537
subst 5536 52 57 5403 5538
subst 5528 5529 5500 5534 5539
spec 5421 1 5427
subst 5525 5526 5500 5540 5541
= 5290 57
refl 5494
law 5544
subst 5543 5283 5308 5439 5545
subst 5522 5523 5500 5542 5546
refl 5495
law 5548
subst 5521 5494 5500 5547 5549
subst 5499 5501 5447 5520 5550
refl 5496
law 5552
subst 5498 5495 5447 5551 5553
+ 1 5291
= 5292 5555
+ 638 5495
refl 5557
law 5558
subst 5556 638 1969 5370 5559
subst 5300 5496 5448 5554 5560
subst 5300 5448 5303 5493 5561
subst 5300 5303 5304 5445 5562
subst 5294 106 17 5299 5563
subst 5282 5283 120 5289 5564
mp 5278 5279 5565
intro 5566
mp 5275 860 5567
intro 5568
gen 5569
mp 109 860 5570
intro 5571
dne 5572
mp 5270 860 5573
intro 5574
gen 5575
mp 124 860 5576
intro 5577
dne 5578
intro 5579
intro 5580
gen 5581
gen 5582
gen 5583
gen 5584
mp 151 5265 5585
intro 5586
+ 206 105
+ 5588 1
= 5589 126
imp 5590 82
all 5591
imp 5592 82
+ 344 120
+ 5594 1
= 5595 5588
imp 5596 82
all 5597
imp 5598 82
+ 5588 8
= 5600 126
spec 5597 8 860
+ 5594 18
= 5603 2600
+ 5284 1
= 5603 5605
= 5603 1
+ 105 206
+ 5 5608
+ 1 5609
+ 5283 106
+ 5284 4801
= 1 5612
= 5612 1
+ 5308 2600
+ 5310 5311
= 5616 1
+ 1 5608
+ 5 5618
spec 5132 1 5133
spec 32 5608 5620
+ 206 2600
+ 5 5622
+ 344 5311
+ 17 5624
= 5625 25
= 5624 1
+ 1 5588
+ 5 5594
= 5629 8
spec 2672 105 2673
refl 5628
law 5632
subst 5630 5588 5608 5631 5633
+ 443 8
+ 5 2800
= 5635 5636
all 5637
spec 34 206 860
spec 5638 1 5639
spec 2556 105 5640
subst 5627 5628 5618 5634 5641
refl 5623
law 5643
subst 5626 5622 5618 5642 5644
+ 5310 1
+ 17 2554
= 5646 5647
+ 128 1
= 5649 5129
all 5650
spec 23 5 860
spec 5651 206 5652
spec 5648 2600 5653
subst 5617 5623 5619 5645 5654
subst 5617 5619 5610 5621 5655
+ 5308 106
+ 5310 4801
= 5658 5646
refl 5657
law 5660
subst 5659 106 2600 4804 5661
+ 1 4801
= 5612 5663
refl 5611
law 5665
subst 5664 5283 5308 5439 5666
subst 5614 5657 5615 5662 5667
subst 5614 5615 5610 5656 5668
subst 5613 5611 5610 5669 5666
+ 5608 13
+ 120 344
+ 5 17
+ 5672 5673
= 5674 1
+ 1 5308
+ 105 5676
+ 5 5310
+ 120 5678
= 5679 1
+ 105 5308
+ 1 5681
+ 120 5310
+ 5 5683
= 5684 8
+ 120 25
+ 17 121
= 5686 5687
spec 4814 5 4815
spec 5688 206 5689
refl 5682
law 5691
subst 5685 5681 5609 5690 5692
+ 120 8
+ 5 121
= 5694 5695
spec 4814 1 4815
spec 5696 5308 5697
subst 5680 5682 5610 5693 5698
+ 206 13
+ 105 5700
+ 344 5673
+ 120 5702
= 5703 121
= 5702 1
+ 1 5283
+ 5 5284
= 5707 8
refl 5706
law 5709
subst 5708 5283 5308 5439 5710
spec 2556 5 5640
subst 5705 5706 5676 5711 5712
refl 5701
law 5714
subst 5704 5700 5676 5713 5715
+ 5672 1
+ 120 2554
= 5717 5718
+ 5283 1
= 5720 4811
all 5721
spec 23 105 860
spec 5722 206 5723
spec 5719 13 5724
subst 5675 5701 5677 5716 5725
subst 5675 5677 5610 5699 5726
+ 5608 8
+ 5672 18
= 5729 5717
refl 5728
law 5731
subst 5730 8 13 5092 5732
+ 1 18
= 5603 5734
refl 5600
law 5736
subst 5735 5588 5608 5631 5737
subst 5607 5728 5671 5733 5738
subst 5607 5671 5610 5727 5739
subst 5607 5610 5611 5670 5740
subst 5606 106 17 5299 5741
subst 5604 5283 120 5289 5742
mp 5601 5602 5743
intro 5744
mp 5599 860 5745
intro 5746
gen 5747
mp 109 860 5748
intro 5749
dne 5750
mp 5593 860 5751
intro 5752
gen 5753
mp 124 860 5754
intro 5755
dne 5756
intro 5757
intro 5758
gen 5759
gen 5760
gen 5761
gen 5762
mp 138 5587 5763
intro 5764
= 121 17
imp 5766 82
all 5767
imp 5768 82
= 2211 105
imp 5770 82
all 5771
imp 5772 82
= 5694 17
spec 5771 8 860
+ 206 18
= 5776 1
= 5776 13
+ 206 17
= 1 5779
refl 4801
law 5781
subst 5780 4801 105 860 5782
subst 1391 105 4801 5783 1393
+ 1 5311
+ 4801 1
+ 5779 5
= 1 5787
= 5787 1
+ 5311 1
+ 17 206
+ 5791 5
= 5792 1
+ 5 2138
spec 32 120 5620
+ 17 5283
= 5796 25
spec 2213 1 2214
refl 5695
law 5799
subst 5797 121 2138 5798 5800
+ 5791 1
+ 17 2211
= 5802 5803
spec 5651 120 5652
spec 5804 1 5805
subst 5793 5695 5794 5801 5806
subst 5793 5794 5785 5795 5807
= 5787 13
spec 2213 5 2214
refl 5786
law 5811
subst 5809 4801 5311 5810 5812
subst 5789 5790 5785 5808 5813
subst 5788 5786 5785 5814 5812
+ 120 13
+ 206 5673
= 5817 1
+ 5 5779
= 5819 8
refl 5663
law 5821
subst 5820 4801 5311 5810 5822
spec 2557 1 2558
spec 4813 5 5824
subst 5818 5663 5785 5823 5825
= 5776 2211
refl 5694
law 5828
subst 5827 8 13 5092 5829
subst 5777 5816 5785 5826 5830
subst 5777 5785 5786 5815 5831
subst 5778 4801 105 5784 5832
subst 5777 106 17 5299 5833
mp 5774 5775 5834
intro 5835
mp 5773 860 5836
intro 5837
gen 5838
mp 109 860 5839
intro 5840
dne 5841
mp 5769 860 5842
intro 5843
gen 5844
mp 109 860 5845
intro 5846
dne 5847
intro 5848
intro 5849
gen 5850
gen 5851
gen 5852
mp 119 5765 5853
intro 5854
= 4829 1
spec 99 0 860
= 4908 1
subst 5858 5 1 860 5078
mp 5856 5857 5859
intro 5860
intro 5861
gen 5862
gen 5863
mp 104 5855 5864
intro 5865
= 4821 169
spec 93 322 860
= 1 6
subst 5869 169 409 4843 5047
subst 4826 409 169 5870 4823
mp 5867 5868 5871
intro 5872
gen 5873
mp 96 5866 5874
intro 5875
spec 88 1 860
spec 3 1 860
mp 3 5877 5878
intro 5879
gen 5880
mp 91 5876 5881
intro 5882
= 4827 1
spec 83 0 860
mp 5884 5885 4833
intro 5886
gen 5887
mp 86 5883 5888
intro 5889
* 62 169
* 5 169
* 17 5892
= 5891 5893
imp 77 5894
all 5895
* 52 0
* 1 0
* 5 5898
= 5897 5899
ind 77
* 62 0
= 5902 1
= 0 1
= 3846 63
= 1 3854
mul0 1
law 5907
refl 5898
law 5909
subst 5906 5898 0 5908 5910
refl 3854
law 5912
subst 5905 0 5898 5911 5913
= 1 3846
mul0 5
law 5916
subst 5915 3854 0 5917 5913
subst 5904 3854 5899 5914 5918
mul0 52
law 5920
subst 5903 0 5899 5919 5921
mp 5900 5901 5922
* 588 6
= 5924 1
+ 75 62
* 588 5
+ 5927 588
= 5928 1
+ 76 62
* 105 62
+ 5931 588
= 5932 1
+ 52 5
* 17 5934
+ 62 17
* 105 5936
= 5937 398
* 17 6
= 1 5939
mulS 5 1
law 5941
refl 5892
law 5943
subst 5940 5892 5934 5942 5944
refl 5935
law 5946
subst 5938 5934 5892 5945 5947
= 1 5937
+ 62 1
* 105 5950
+ 5931 398
= 5951 5952
spec 2130 52 2131
spec 5953 5 5954
subst 5949 5935 5930 5955 5947
subst 5933 5935 5893 5948 5956
+ 1 588
= 5928 5958
refl 5926
law 5960
subst 5959 75 76 860 5961
subst 5929 5930 5893 5957 5962
mulS 62 1
law 5964
subst 5925 5926 5893 5963 5965
intro 5966
gen 5967
mp 5896 5923 5968
gen 5969
gen 5970
mp 80 5890 5971
intro 5972
+ 105 17
* 5974 5
= 5975 1
* 1 18
* 5 5974
= 5978 1
+ 2027 57
+ 2029 2174
= 5981 1
+ 63 57
+ 141 2174
+ 141 1
= 5984 5985
spec 59 1 860
spec 58 5 5987
refl 5983
law 5989
subst 5986 57 52 5988 5990
+ 1 2174
= 5981 5992
spec 58 17 5987
refl 5980
law 5995
subst 5993 2027 63 5994 5996
subst 5982 5983 70 5991 5997
* 5 106
+ 2029 52
= 5999 6000
spec 67 1 860
spec 66 17 6002
spec 6001 5 6003
subst 5979 5980 70 5998 6004
* 5974 1
* 1 5974
= 6006 6007
spec 59 18 860
spec 6008 1 6009
subst 5976 5977 70 6005 6010
gen 6011
gen 6012
gen 6013
mp 74 5973 6014
intro 6015
* 17 5058
* 17 169
+ 62 6018
= 6017 6019
imp 65 6020
all 6021
* 5 4827
+ 52 3854
= 6023 6024
ind 65
* 17 4829
= 6027 1
= 62 1
+ 52 0
+ 62 0
= 6031 5950
refl 6030
law 6033
subst 6032 0 3854 5918 6034
= 1 6031
add0 52
law 6037
subst 6036 6030 52 6038 6034
subst 6029 6030 6024 6035 6039
= 6027 63
refl 6023
law 6042
subst 6041 4827 1 4833 6043
subst 6028 52 6024 6040 6044
mp 6025 6026 6045
* 105 5072
= 6047 1
* 17 9
s 18
* 105 6050
= 6051 1
+ 61 17
* 105 18
+ 6054 105
= 6055 1
+ 64 17
+ 588 141
+ 6058 105
= 6059 1
+ 63 17
+ 62 6061
+ 141 105
+ 588 6063
+ 588 1
= 6064 6065
* 105 6
= 1 6067
mulS 17 1
law 6069
refl 6018
law 6071
subst 6068 6018 6061 6070 6072
refl 6062
law 6074
subst 6066 6061 6018 6073 6075
+ 6058 1
+ 588 5985
= 6077 6078
+ 1757 5
+ 6080 1
+ 1757 8
= 6081 6082
all 6083
spec 23 62 860
spec 6084 63 6085
spec 6079 17 6086
subst 6060 6062 6019 6076 6087
= 6055 2600
refl 6053
law 6090
subst 6089 61 64 860 6091
subst 6056 6057 6019 6088 6092
mulS 17 8
law 6094
subst 6052 6053 6019 6093 6095
= 6047 398
addS 5 1
law 6098
refl 6017
law 6100
subst 6097 5058 9 6099 6101
subst 6048 6049 6019 6096 6102
intro 6103
gen 6104
mp 6022 6046 6105
gen 6106
gen 6107
mp 68 6016 6108
intro 6109
= 5892 3481
imp 58 6111
all 6112
= 5898 48
ind 58
= 3854 1
* 0 5
= 1 6117
spec 49 1 860
refl 48
law 6120
subst 6118 48 0 6119 6121
subst 6116 0 48 6122 5908
mp 6114 6115 6123
= 5939 1
= 5936 1
+ 57 5
* 6 17
= 1 6128
spec 55 1 860
spec 54 5 6130
refl 3481
law 6132
subst 6129 3481 6127 6131 6133
= 5936 42
refl 5934
law 6136
subst 6135 52 57 860 6137
subst 6126 6127 3481 6134 6138
subst 6125 5934 3481 6139 5942
intro 6140
gen 6141
mp 6113 6124 6142
gen 6143
mp 60 6110 6144
intro 6145
* 6 169
+ 5892 169
= 6147 6148
imp 54 6149
all 6150
+ 5898 0
= 3641 6152
ind 54
= 3645 1
+ 3854 0
= 1 6156
add0 5898
law 6158
refl 6152
law 6160
subst 6157 6152 5898 6159 6161
subst 5904 5898 6152 6162 5911
subst 6155 0 6152 6163 3649
mp 6153 6154 6164
* 152 6
= 6166 1
* 152 5
+ 6168 152
= 6169 1
+ 53 6
+ 62 5
+ 6172 152
= 6173 1
+ 53 5
s 6175
+ 6172 17
s 6177
= 6178 1
+ 5934 1
s 6180
+ 5936 5
s 6182
= 6183 1
+ 5934 169
+ 5936 6
= 6186 5060
refl 6185
law 6188
subst 6187 5934 5892 5945 6189
= 1 6186
addS 5934 1
law 6192
subst 6191 6185 6181 6193 6189
subst 6184 6185 6148 6190 6194
= 6178 169
+ 6172 1
+ 5950 5
= 6197 6198
+ 588 5
+ 6200 1
+ 6065 5
= 6201 6202
all 6203
spec 29 52 860
spec 6204 1 6205
spec 6199 5 6206
refl 6176
law 6208
subst 6196 6175 6180 6207 6209
subst 6179 6181 6148 6195 6210
addS 53 5
law 6212
subst 6174 6176 6148 6211 6213
= 6169 5064
subst 6215 51 53 860 3792
subst 6170 6171 6148 6214 6216
mulS 6 1
law 6218
subst 6167 3790 6148 6217 6219
intro 6220
gen 6221
mp 6151 6165 6222
gen 6223
mp 56 6146 6224
intro 6225
* 0 169
= 6227 0
imp 49 6228
all 6229
* 0 0
= 6231 0
ind 49
mul0 0
law 6234
mp 6232 6233 6235
* 0 6
= 6237 1
+ 48 0
+ 6117 0
= 6240 1
add0 48
law 6242
subst 6241 48 0 860 6243
mulS 0 1
law 6245
subst 6238 6239 0 6244 6246
intro 6247
gen 6248
mp 6230 6236 6249
mp 50 6226 6250
intro 6251
= 106 25
imp 6253 4183
= 121 8
= 120 5
imp 6255 6256
all 6257
spec 40 17 860
spec 6258 5 6259
spec 6254 1 6260
= 128 1
= 2565 1
spec 14 5 4822
subst 6263 13 8 6264 860
subst 6262 42 8 6265 2603
mp 36 6261 6266
intro 6267
gen 6268
gen 6269
gen 6270
mp 47 6252 6271
intro 6272
+ 17 169
= 6274 5058
imp 6275 37
imp 38 6276
all 6277
= 4829 4827
imp 6279 97
ind 38
subst 5858 4827 1 4833 860
subst 4036 4829 1 6282 5081
intro 6283
mp 6280 6281 6284
= 5170 9
inj 25 8
law 6287
+ 105 6
= 6289 1
subst 6290 5058 9 6099 860
= 1 6289
addS 17 1
law 6293
refl 6274
law 6295
subst 6292 6274 5170 6294 6296
subst 5173 6274 9 6291 6297
mp 6286 6288 6298
mp 36 860 6299
intro 6300
intro 6301
gen 6302
mp 6278 6285 6303
gen 6304
gen 6305
mp 41 6273 6306
intro 6307
+ 105 18
= 6309 1
+ 5974 5
= 6311 1
+ 5673 1
+ 17 105
+ 6314 1
+ 17 106
= 6315 6316
spec 5651 17 5652
spec 6317 1 6318
= 6311 13
spec 2601 5 2602
refl 19
law 6322
subst 6320 18 5673 6321 6323
subst 6312 6313 31 6319 6324
= 1 6311
+ 5974 1
+ 105 25
= 6327 6328
= 5786 5694
all 6330
spec 23 17 860
spec 6331 5 6332
spec 6329 1 6333
subst 6326 19 20 6334 6323
subst 6310 19 31 6325 6335
gen 6336
gen 6337
gen 6338
mp 35 6308 6339
intro 6340
+ 17 13
+ 128 17
= 1 6343
spec 6331 1 6332
spec 5650 5 6345
refl 26
law 6347
subst 6344 26 6342 6346 6348
= 6309 106
refl 20
law 6351
subst 6350 8 13 5092 6352
subst 6310 6342 26 6349 6353
subst 6312 20 26 6354 6334
gen 6355
gen 6356
gen 6357
mp 30 6341 6358
intro 6359
+ 18 169
+ 17 5058
= 6361 6362
imp 21 6363
all 6364
+ 8 0
+ 5 4827
= 6366 6367
ind 21
+ 18 0
= 6370 1
= 18 25
= 1 4829
refl 4827
law 6374
subst 6373 4827 1 4833 6375
refl 8
law 6377
subst 6372 1 4827 6376 6378
add0 8
law 6380
subst 6371 8 6367 6379 6381
mp 6368 6369 6382
+ 5974 6
= 6384 1
s 19
s 6311
= 6387 1
s 20
s 6309
= 6390 1
+ 17 9
+ 105 6050
= 6393 106
= 1 5072
subst 6395 5058 9 6099 5139
refl 6392
law 6397
subst 6394 9 5058 6396 6398
= 1 6393
addS 17 8
law 6401
subst 6400 6392 6389 6402 6398
subst 6391 6392 6362 6399 6403
= 6387 169
refl 6386
law 6406
subst 6405 19 20 860 6407
subst 6388 6389 6362 6404 6408
addS 18 1
law 6410
subst 6385 6386 6362 6409 6411
intro 6412
gen 6413
mp 6365 6383 6414
gen 6415
gen 6416
mp 24 6360 6417
intro 6418
+ 169 5
= 5058 6420
imp 14 6421
all 6422
= 4827 2
ind 14
+ 0 5
= 1 6426
refl 2
law 6428
subst 6427 2 1 5878 6429
subst 5856 1 2 6430 4833
mp 6424 6425 6431
= 6050 1
s 13
+ 6 17
= 1 6435
spec 11 1 860
spec 10 5 6437
refl 6420
law 6439
subst 6436 6420 6434 6438 6440
= 6050 169
refl 9
law 6443
subst 6442 8 13 860 6444
subst 6433 6434 6420 6441 6445
subst 5073 9 6420 6446 6099
intro 6447
gen 6448
mp 6423 6432 6449
gen 6450
mp 16 6419 6451
intro 6452
+ 6 169
s 5058
= 6454 6455
imp 10 6456
all 6457
+ 169 0
= 6459 4828
ind 10
+ 6 0
= 6462 1
subst 5022 1 4827 6376 5047
add0 169
law 6465
subst 6463 169 4828 6464 6466
mp 6460 6461 6467
+ 152 6
= 6469 1
s 7
s 5074
= 6472 1
s 9
s 6050
= 6475 169
refl 6474
law 6477
subst 6476 9 5058 6396 6478
= 6472 169
refl 6471
law 6481
subst 6480 7 9 860 6482
subst 6473 6474 6455 6479 6483
addS 6 1
law 6485
subst 6470 6471 6455 6484 6486
intro 6487
gen 6488
mp 6458 6468 6489
gen 6490
mp 12 6453 6491
intro 6492
+ 0 169
= 6494 169
imp 3 6495
all 6496
+ 0 0
= 6498 0
ind 3
add0 0
law 6501
mp 6499 6500 6502
+ 0 6
= 6504 1
s 2
s 6426
= 6507 169
refl 6506
law 6509
subst 6508 2 1 860 6510
addS 0 1
law 6512
subst 6505 6506 169 6511 6513
intro 6514
gen 6515
mp 6497 6503 6516
mp 4 6493 6517"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = (n5 + (n0 * n7))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n1 + (n0 * n4)) = (n2 + (n0 * n5))))) → (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = (n5 + (n0 * n7)))))))))))))) :=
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
