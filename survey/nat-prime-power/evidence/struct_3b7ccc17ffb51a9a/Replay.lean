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
  peanis_table% "v n0
z
s 1
= 0 2
bot
imp 3 4
s 2
+ 6 0
v n1
* 2 8
s 9
= 7 10
imp 11 4
all 12
imp 13 4
v n2
* 0 10
+ 16 2
= 15 17
imp 18 4
all 19
imp 20 4
imp 21 4
imp 14 22
imp 23 4
s 15
+ 25 0
v n6
= 26 27
imp 28 4
all 29
imp 30 4
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 4
all 38
imp 39 4
v n4
* 0 36
+ 42 8
= 41 43
imp 44 4
all 45
imp 46 4
imp 47 4
imp 40 48
imp 49 4
v n7
* 8 51
s 52
+ 53 0
s 25
* 55 34
s 56
= 54 57
imp 58 4
all 59
imp 60 4
* 0 57
+ 62 52
= 41 63
imp 64 4
all 65
imp 66 4
imp 67 4
imp 61 68
imp 69 4
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 0
s 41
* 77 8
s 78
= 76 79
imp 80 4
all 81
imp 82 4
* 0 79
+ 84 34
= 15 85
imp 86 4
all 87
imp 88 4
imp 89 4
imp 83 90
imp 91 4
imp 92 4
imp 74 93
imp 94 4
imp 95 4
imp 24 96
imp 97 4
imp 98 4
all 99
imp 100 4
imp 101 4
all 102
imp 103 4
= 7 8
imp 105 4
all 106
imp 107 4
* 8 0
= 109 15
imp 110 4
all 111
imp 112 4
= 0 8
imp 5 114
imp 113 115
all 116
imp 117 4
imp 108 118
imp 119 4
imp 104 120
all 121
imp 122 4
imp 5 123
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
hyp
imp 740 1005
all 1419
all 1420
imp 1421 834
imp 1422 89
imp 1423 89
imp 232 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 1406
all 1433
imp 1434 958
spec 1416 5 1418
spec 1435 1 1436
mp 1414 1437 1418
mp 958 1418 1438
intro 1439
intro 1440
gen 1441
gen 1442
intro 1443
imp 1432 89
all 1445
imp 1446 89
spec 892 5 1418
spec 1447 1 1448
= 17 51
imp 1406 1450
imp 1035 1451
imp 1120 1408
all 1453
spec 1411 17 1418
spec 1454 5 1455
spec 1452 1 1456
mp 845 1457 1418
imp 1035 1406
spec 1459 1 1418
mp 845 1460 1418
mp 1406 1458 1461
mp 1407 1418 1462
intro 1463
gen 1464
mp 890 1449 1465
intro 1466
dne 1467
intro 1468
gen 1469
gen 1470
mp 1417 1444 1471
intro 1472
= 5 0
imp 1474 89
= 17 0
imp 1476 89
imp 1450 89
= 25 51
imp 1479 89
all 1480
imp 1481 89
= 17 1
imp 337 1483
imp 121 1484
spec 214 5 1418
spec 1485 51 1486
= 217 17
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1399 89
= 8 51
imp 1494 89
all 1495
imp 1496 89
imp 1493 1497
spec 896 51 1418
spec 1498 5 1499
= 722 112
imp 1501 89
all 1502
imp 1503 89
spec 181 17 1418
= 722 5
imp 1506 89
all 1507
imp 1508 89
= 619 17
imp 1510 89
all 1511
imp 1512 89
= 619 5
imp 1514 89
all 1515
imp 1516 89
imp 108 1517
imp 1513 1518
+ 620 1
= 1520 17
imp 1521 89
all 1522
imp 1523 89
= 1520 5
imp 1525 89
all 1526
imp 1527 89
imp 108 1528
imp 1524 1529
all 1530
spec 125 168 1418
spec 1531 1 1532
spec 1519 17 1533
imp 1253 830
all 1535
all 1536
= 1520 1258
imp 1538 89
all 1539
imp 1540 89
+ 1263 252
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1541 1547
imp 1548 89
imp 1549 89
imp 1537 1550
imp 1551 89
imp 1552 89
imp 232 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
= 217 112
imp 1562 89
all 1563
imp 1564 89
= 217 127
imp 1566 89
all 1567
imp 1568 89
imp 1253 1005
all 1570
all 1571
+ 846 1
= 1573 1258
imp 1574 89
all 1575
imp 1576 89
+ 1263 569
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 1572 1586
imp 1587 89
imp 1588 89
imp 232 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1035 1517
imp 1597 1598
imp 1565 1599
imp 1569 1600
imp 1253 1106
all 1602
all 1603
= 619 1258
imp 1605 89
all 1606
imp 1607 89
+ 1263 127
= 17 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 1616 89
imp 1604 1617
imp 1618 89
imp 1619 89
imp 232 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
= 722 1176
imp 1629 89
all 1630
imp 1631 89
+ 1181 112
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1174 1641
imp 1642 89
imp 1643 89
imp 232 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 186
imp 1628 1653
imp 1569 1654
imp 1240 1655
all 1656
= 217 569
imp 1658 89
all 1659
imp 1660 89
v n10
* 5 1662
s 1663
+ 1664 1
= 1665 258
imp 1666 89
all 1667
imp 1668 89
+ 263 1663
= 127 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1669 1675
imp 1676 89
imp 251 1677
imp 1253 1678
all 1679
all 1680
imp 1681 1617
imp 1682 89
imp 1683 89
imp 232 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 989 1678
all 1693
all 1694
imp 1695 1024
imp 1696 89
imp 1697 89
imp 232 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 186
imp 1692 1707
imp 1565 1708
imp 1661 1709
all 1710
all 1711
= 217 576
imp 1713 89
all 1714
imp 1715 89
v n11
* 5 1717
s 1718
+ 1719 1
= 1720 258
imp 1721 89
all 1722
imp 1723 89
+ 263 1718
= 127 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 251 1732
imp 1171 1733
all 1734
all 1735
imp 1736 1190
imp 1737 89
imp 1738 89
imp 232 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 989 1733
all 1748
all 1749
imp 1750 1024
imp 1751 89
imp 1752 89
imp 232 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 186
imp 1747 1762
imp 901 1763
imp 1716 1764
all 1765
all 1766
all 1767
spec 1248 17 1418
spec 1768 51 1769
spec 1712 5 1770
spec 1657 17 1771
spec 1601 1 1772
= 51 17
imp 1774 89
= 51 1
imp 1776 89
imp 1777 1399
imp 302 1778
spec 210 51 1418
spec 1779 17 1780
= 0 17
imp 1782 89
= 2 112
imp 1784 89
all 1785
imp 1786 89
= 0 1
imp 1788 89
imp 1789 302
imp 97 1790
spec 210 0 1418
spec 1791 17 1792
spec 97 17 1418
mp 1787 1793 1794
refl 0
law 1796
subst 191 0 17 1418 1797
mp 1476 1418 1798
intro 1799
mp 1783 1795 1800
mp 550 1781 1801
refl 51
law 1803
subst 958 51 17 1418 1804
mp 1450 1418 1805
intro 1806
mp 1775 1802 1807
mp 1565 1773 1808
mp 1491 1809 1418
spec 1283 17 1418
mp 1561 1810 1811
mp 845 1812 1418
mp 1509 1534 1813
= 1 17
spec 110 1 1418
spec 109 17 1816
= 1 112
= 311 5
imp 1819 89
all 1820
imp 1821 89
mp 1403 1418 1418
intro 1823
intro 1824
mp 1405 1418 1825
intro 1826
dne 1827
spec 1402 17 1828
* 127 1
= 1830 5
imp 1831 89
all 1832
imp 1833 89
imp 1035 1834
imp 1597 1835
imp 550 1836
imp 1652 1056
imp 1628 1838
imp 417 1839
all 1840
imp 1706 1056
imp 1692 1842
imp 550 1843
all 1844
all 1845
imp 1761 1056
imp 1747 1847
imp 132 1848
all 1849
all 1850
all 1851
spec 1222 17 1418
spec 1852 51 1853
spec 1846 5 1854
spec 1841 17 1855
spec 1837 1 1856
= 0 5
imp 1858 89
= 2 17
imp 1860 89
all 1861
imp 1862 89
spec 1791 5 1792
spec 97 5 1418
mp 1863 1864 1865
subst 191 0 5 1418 1797
mp 1474 1418 1867
intro 1868
mp 1859 1866 1869
mp 298 1857 1870
mp 1561 1871 1811
mp 845 1872 1418
mp 1822 1829 1873
imp 1399 1777
spec 189 51 1418
spec 1875 17 1876
mp 1565 1877 1808
refl 17
law 1879
subst 1818 17 51 1418 1880
mp 1774 1878 1881
intro 1882
mp 1478 1874 1883
subst 1818 17 1 1884 1880
mp 1815 1817 1885
mp 337 1814 1886
mp 1504 1505 1887
intro 1888
mp 1492 1500 1889
mp 1482 1487 1890
mp 298 1891 1870
mp 1407 1418 1892
intro 1893
= 217 723
imp 1895 89
all 1896
imp 1897 89
+ 728 51
= 17 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1906 89
imp 833 1907
imp 1908 89
imp 1909 89
imp 232 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1652 104
imp 1201 1919
all 1920
imp 1695 1073
imp 1922 89
imp 1923 89
imp 232 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1706 104
imp 1932 1933
all 1934
all 1935
spec 1089 17 1418
spec 1936 5 1937
spec 1921 1 1938
spec 1086 51 1939
mp 845 1940 1418
imp 989 272
all 1942
all 1943
= 217 1010
imp 1945 89
all 1946
imp 1947 89
+ 1015 51
= 17 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 1956 89
imp 1944 1957
imp 1958 89
imp 1959 89
imp 232 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
spec 1346 5 1418
subst 1968 51 17 1881 1969
mp 1918 1941 1970
subst 1406 1 51 1971 1418
mp 1299 1418 1972
intro 1973
dne 1974
mp 1407 1418 1975
intro 1976
mp 1478 1894 1977
intro 1978
dne 1979
mp 1407 1418 1980
intro 1981
= 17 193
imp 1983 89
all 1984
spec 395 5 1418
mp 298 1986 1870
= 169 620
imp 1988 89
all 1989
imp 1990 89
imp 1991 1378
all 1992
all 1993
s 356
* 1995 5
s 1996
= 619 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 127
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 2010 89
imp 1994 2011
imp 2012 89
imp 2013 89
imp 232 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
spec 1394 1 1418
spec 1393 5 2023
imp 850 272
all 2025
all 2026
= 1520 859
imp 2028 89
all 2029
imp 2030 89
+ 864 252
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 2027 2040
imp 2041 89
imp 2042 89
imp 232 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 568 1106
all 2052
all 2053
= 1520 1321
imp 2055 89
all 2056
imp 2057 89
+ 1326 252
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2058 2064
imp 2065 89
imp 2066 89
imp 2054 2067
imp 2068 89
imp 2069 89
imp 232 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
subst 2078 17 193 1418 1418
subst 2051 112 0 1418 2079
mp 2022 2024 2080
subst 1406 5 0 2081 1418
mp 1361 1418 2082
mp 89 1418 2083
intro 2084
gen 2085
mp 1985 1987 2086
intro 2087
dne 2088
intro 2089
dne 2090
mp 1407 1418 2091
intro 2092
mp 1477 1982 2093
intro 2094
dne 2095
mp 1407 1418 2096
intro 2097
imp 236 830
all 2099
all 2100
imp 2101 946
imp 2102 89
imp 2103 89
imp 232 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 236 1005
all 2113
all 2114
imp 2115 946
imp 2116 89
imp 2117 89
imp 232 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 958
spec 960 17 1418
spec 2127 1 2128
imp 568 1005
all 2130
all 2131
= 619 1321
imp 2133 89
all 2134
imp 2135 89
+ 1326 127
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 2144 89
imp 2132 2145
imp 2146 89
imp 2147 89
imp 232 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
subst 2156 5 0 1418 1418
mp 2112 2129 2157
subst 1406 1 51 2158 1418
mp 1299 1418 2159
intro 2160
dne 2161
mp 1407 1418 2162
intro 2163
mp 1475 2098 2164
intro 2165
dne 2166
intro 2167
intro 2168
gen 2169
gen 2170
gen 2171
mp 1412 1473 2172
intro 2173
imp 989 1378
all 2175
all 2176
imp 2177 1024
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
* 1 0
= 5 2189
imp 2190 89
imp 2188 2191
imp 2192 89
imp 2193 89
all 2194
s 576
= 169 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 1378
all 2201
all 2202
s 620
* 2204 5
s 2205
= 722 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 112
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2219 89
imp 2203 2220
imp 2221 89
imp 2222 89
imp 232 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 1171 1378
all 2232
all 2233
imp 2234 1641
imp 2235 89
imp 2236 89
imp 232 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 2191
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2231 2250
imp 2195 89
imp 1392 2252
all 2253
spec 1046 0 1418
spec 2254 5 2255
spec 2251 1 2256
mp 1392 2257 1418
mul0 1
law 2259
subst 1483 2189 0 2260 1418
intro 2261
mp 2190 1418 1418
intro 2263
intro 2264
mp 2192 1418 2265
intro 2266
dne 2267
mp 2190 2262 2268
intro 2269
mp 2188 1418 1418
intro 2271
intro 2272
mp 2192 1418 2273
intro 2274
dne 2275
mp 2188 2270 2276
intro 2277
mp 2193 2278 1418
mp 1474 1418 2279
intro 2280
gen 2281
mp 2195 2258 2282
intro 2283
dne 2284
intro 2285
gen 2286
gen 2287
mp 1395 2174 2288
intro 2289
spec 181 51 1418
= 2 51
imp 2292 89
all 2293
imp 2294 89
imp 97 1399
imp 1351 2296
imp 108 1399
imp 1491 2298
all 2299
spec 125 216 1418
spec 2300 0 2301
spec 2297 51 2302
mp 1351 1418 1418
intro 2304
intro 2305
mp 1360 1418 2306
intro 2307
dne 2308
mp 1351 2303 2309
spec 97 51 1418
mp 2295 2310 2311
mp 1288 2291 2312
intro 2313
mp 1362 2290 2314
intro 2315
imp 1991 1316
all 2317
all 2318
= 217 1997
imp 2320 89
all 2321
imp 2322 89
+ 2002 51
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 2331 89
imp 2319 2332
imp 2333 89
imp 2334 89
imp 232 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 1346 2343
all 2344
imp 236 1316
all 2346
all 2347
imp 2348 276
imp 2349 89
imp 2350 89
imp 232 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
ind 1346
spec 287 51 1418
mp 2359 2360 2361
imp 850 1316
all 2363
all 2364
imp 2365 974
imp 2366 89
imp 2367 89
imp 232 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
* 51 51
spec 56 51 1418
imp 740 1316
all 2379
all 2380
imp 2381 834
imp 2382 89
imp 2383 89
imp 232 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
* 112 51
s 2393
+ 2394 1
= 2395 859
imp 2396 89
all 2397
imp 2398 89
+ 864 2393
= 17 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
imp 2407 89
imp 2365 2408
imp 2409 89
imp 2410 89
imp 232 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2392 2419
all 2420
spec 887 51 1418
spec 2421 1 2422
spec 2420 51 2423
mp 1346 2424 1418
subst 2376 2377 51 2378 2425
intro 2426
gen 2427
mp 2345 2362 2428
mp 1347 2316 2429
intro 2430
mp 1288 1418 1418
intro 2432
intro 2433
mp 1298 1418 2434
intro 2435
dne 2436
mp 1288 2291 2437
intro 2438
mp 1300 2431 2439
intro 2440
imp 1253 930
all 2442
all 2443
imp 2444 1272
imp 2445 89
imp 2446 89
imp 232 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
spec 56 1 1418
* 112 127
s 2457
+ 2458 1
= 2459 1258
imp 2460 89
all 2461
imp 2462 89
+ 1263 2457
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2470 89
imp 2471 89
imp 2444 2472
imp 2473 89
imp 2474 89
imp 232 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 957 2483
spec 887 1 1418
spec 886 0 2485
spec 2484 51 2486
spec 287 1 1418
mp 287 2487 2488
subst 2455 55 1 2456 2489
gen 2490
mp 1284 2441 2491
intro 2492
* 17 252
+ 2494 1
= 2495 5
imp 2496 89
all 2497
imp 2498 89
= 169 2494
imp 2500 89
all 2501
imp 2502 89
* 112 569
= 722 2504
imp 2505 89
all 2506
imp 2507 89
+ 2504 1
= 2509 5
imp 2510 89
all 2511
imp 2512 89
imp 2513 1509
imp 2508 2514
all 1519
* 5 127
spec 125 6 1418
spec 2516 2517 2518
spec 2515 1 2519
* 51 17
s 2521
+ 2522 1
= 2523 2494
imp 2524 89
all 2525
imp 2526 89
= 169 2522
imp 2528 89
all 2529
imp 2530 89
* 51 112
s 2532
= 722 2533
imp 2534 89
all 2535
imp 2536 89
+ 2533 1
= 2538 5
imp 2539 89
all 2540
imp 2541 89
imp 2542 1509
imp 2537 2543
spec 2516 219 2518
spec 2544 2517 2545
= 6 219
= 168 1
imp 2548 1509
spec 110 6 1418
spec 2549 219 2550
+ 51 5
= 1 2522
= 2522 1
+ 5 51
= 25 42
spec 15 5 1418
spec 2556 51 2557
+ 17 51
= 1 2559
= 2559 1
+ 5 0
s 2562
+ 17 0
s 2564
= 2565 193
add0 5
law 2567
refl 2563
law 2569
subst 2566 2562 5 2568 2570
addS 5 0
law 2572
subst 2561 2563 6 2571 2573
refl 2555
law 2575
subst 2560 2555 6 2574 2576
= 2522 193
spec 56 5 1418
refl 219
law 2580
subst 2578 218 5 2579 2581
subst 2554 6 2555 2577 2582
subst 2554 2555 2552 2558 2583
subst 2553 219 2552 2584 2581
subst 2548 2555 2552 2558 2577
subst 2548 2552 219 2585 2586
mp 2547 2551 2587
mp 2531 2546 2588
* 252 17
+ 2590 1
= 2591 2494
imp 2592 89
all 2593
imp 2594 89
= 2523 2590
imp 2596 89
all 2597
imp 2598 89
* 569 112
= 2538 2600
imp 2601 89
all 2602
imp 2603 89
+ 2600 1
= 2605 5
imp 2606 89
all 2607
imp 2608 89
imp 2609 2542
imp 2604 2610
* 51 127
s 2612
+ 2613 1
= 2614 17
imp 2615 89
all 2616
imp 2617 89
= 2614 5
imp 2619 89
all 2620
imp 2621 89
imp 108 2622
imp 2618 2623
all 2624
* 127 5
spec 125 219 1418
spec 2625 2626 2627
spec 2611 2517 2628
= 25 17
imp 2630 89
all 2631
imp 2632 89
* 569 5
= 2538 2634
imp 2635 89
all 2636
imp 2637 89
imp 121 2638
imp 550 2639
imp 1661 2640
* 576 5
= 2523 2642
imp 2643 89
all 2644
imp 2645 89
imp 108 2646
imp 298 2647
imp 1716 2648
all 2649
= 2523 148
imp 2651 89
all 2652
imp 2653 89
imp 108 2654
imp 298 2655
imp 1565 2656
all 2657
all 2658
spec 913 51 1418
spec 2659 127 2660
spec 2650 5 2661
spec 2641 5 2662
mp 1240 2663 1418
= 169 780
imp 2665 89
all 2666
imp 2667 89
imp 2668 1678
all 2669
all 2670
* 2196 5
s 2672
= 722 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 112
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 89
imp 2671 2687
imp 2688 89
imp 2689 89
imp 232 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 302
imp 740 1733
all 2700
all 2701
imp 2702 834
imp 2703 89
imp 2704 89
imp 232 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 302
all 2714
spec 1051 127 1418
= 289 216
imp 2717 89
all 2718
imp 2719 89
imp 1399 302
imp 2720 2721
imp 108 302
imp 298 2723
all 2724
spec 125 51 1418
spec 2725 216 2726
spec 2722 127 2727
spec 102 51 1418
mp 2720 2728 2729
mp 1240 2730 1418
mp 1227 2716 2731
spec 2715 112 2732
spec 2699 5 2733
mp 1201 2734 1418
mp 298 2664 2735
spec 92 5 1418
mp 2633 2736 2737
mp 2599 2629 2738
= 2626 2517
= 2590 1
imp 2741 2609
spec 110 2626 1418
spec 2742 2517 2743
* 252 1
* 1 252
= 2745 2746
spec 66 127 1418
spec 2747 5 2748
mp 2740 2744 2749
mp 2595 2739 2750
mp 2527 2589 2751
mp 2503 2520 2752
s 747
= 169 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 1106
all 2759
all 2760
* 127 576
s 2762
+ 2763 1
s 846
* 2765 5
s 2766
= 2764 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 2762
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
imp 2780 89
imp 2761 2781
imp 2782 89
imp 2783 89
imp 232 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
= 289 569
imp 2793 89
all 2794
imp 2795 89
= 1520 127
imp 2797 89
all 2798
imp 2799 89
s 780
= 169 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 1678
all 2806
all 2807
* 252 747
s 2809
+ 2810 1
s 2196
* 2812 5
s 2813
= 2811 2814
imp 2815 89
all 2816
imp 2817 89
* 1 2814
+ 2819 2809
= 17 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2818 2825
imp 2826 89
imp 2827 89
imp 2808 2828
imp 2829 89
imp 2830 89
imp 232 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 1171 1678
all 2840
all 2841
imp 2842 1641
imp 2843 89
imp 2844 89
imp 232 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 2513
imp 2839 2854
imp 2800 2855
imp 2796 2856
= 289 576
imp 2858 89
all 2859
imp 2860 89
= 1573 252
imp 2862 89
all 2863
imp 2864 89
s 1662
= 169 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 1733
all 2871
all 2872
s 2754
* 2874 5
s 2875
= 619 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 127
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 232 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2668 1733
all 2902
all 2903
imp 2904 2687
imp 2905 89
imp 2906 89
imp 232 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 108
imp 2901 2916
imp 2865 2917
imp 2861 2918
all 2919
= 289 747
imp 2921 89
all 2922
imp 2923 89
+ 2196 1
= 2925 112
imp 2926 89
all 2927
imp 2928 89
s 1717
= 169 2930
imp 2931 89
all 2932
imp 2933 89
v n12
* 5 2935
s 2936
+ 2937 1
= 2938 258
imp 2939 89
all 2940
imp 2941 89
+ 263 2936
= 127 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 251 2950
imp 2934 2951
all 2952
all 2953
s 2801
* 2955 5
s 2956
= 619 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 127
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 89
imp 2954 2971
imp 2972 89
imp 2973 89
imp 232 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 989 2951
all 2983
all 2984
imp 2985 1024
imp 2986 89
imp 2987 89
imp 232 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 108
imp 2982 2997
imp 2929 2998
imp 2924 2999
all 3000
all 3001
= 289 780
imp 3003 89
all 3004
imp 3005 89
v n13
* 5 3007
s 3008
+ 3009 1
= 3010 258
imp 3011 89
all 3012
imp 3013 89
+ 263 3008
= 127 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 251 3022
imp 1171 3023
all 3024
all 3025
imp 3026 1190
imp 3027 89
imp 3028 89
imp 232 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 989 3023
all 3038
all 3039
imp 3040 1024
imp 3041 89
imp 3042 89
imp 232 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 108
imp 3037 3052
imp 132 3053
imp 3006 3054
all 3055
all 3056
all 3057
spec 1235 127 1418
spec 3058 356 3059
spec 3002 17 3060
spec 2920 2517 3061
spec 2857 1 3062
mp 1227 3063 2731
mp 901 3064 1418
* 112 747
s 3066
+ 3067 1
= 3068 2814
imp 3069 89
all 3070
imp 3071 89
+ 2819 3066
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3072 3078
imp 3079 89
imp 3080 89
imp 2808 3081
imp 3082 89
imp 3083 89
imp 232 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 2698 3092
imp 850 1733
all 3094
all 3095
* 112 780
s 3097
+ 3098 1
= 3099 859
imp 3100 89
all 3101
imp 3102 89
+ 864 3097
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 3096 3112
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
imp 2713 3123
all 3124
spec 887 127 1418
spec 3125 112 3126
spec 3093 5 3127
mp 1201 3128 1418
mp 2792 3065 3129
mp 1215 3130 1418
mp 2499 2753 3131
intro 3132
intro 3133
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
gen 3139
gen 3140
mp 1249 2493 3141
intro 3142
imp 192 121
imp 1822 3144
spec 1059 5 1418
spec 3145 1 3146
+ 252 1
= 3148 127
imp 3149 89
all 3150
imp 3151 89
= 1520 2673
imp 3153 89
all 3154
imp 3155 89
+ 2678 252
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 3164 89
imp 2671 3165
imp 3166 89
imp 3167 89
imp 232 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 2853 1822
imp 3176 3177
imp 3152 3178
+ 569 1
= 3180 252
imp 3181 89
all 3182
imp 3183 89
= 169 1662
imp 3185 89
all 3186
imp 3187 89
imp 3188 1733
all 3189
all 3190
* 2754 5
s 3192
= 619 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 127
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3191 3207
imp 3208 89
imp 3209 89
imp 232 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 2915 1056
imp 3218 3219
imp 3184 3220
all 3221
+ 576 1
= 3223 112
imp 3224 89
all 3225
imp 3226 89
= 169 1717
imp 3228 89
all 3229
imp 3230 89
imp 3231 2951
all 3232
all 3233
* 2801 5
s 3235
= 619 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 127
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
imp 3249 89
imp 3234 3250
imp 3251 89
imp 3252 89
imp 232 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 2996 1056
imp 3261 3262
imp 3227 3263
all 3264
all 3265
imp 3051 1056
imp 3037 3267
imp 132 3268
all 3269
all 3270
all 3271
spec 1222 127 1418
spec 3272 112 3273
spec 3266 17 3274
spec 3222 5 3275
spec 3179 1 3276
mp 132 3277 1418
mp 1201 3278 1418
mp 1215 3279 1418
mp 1056 3147 3280
imp 302 1789
spec 189 0 1418
spec 3282 1 3283
imp 2853 302
mp 1227 2716 1418
spec 2715 17 3286
spec 3285 1 3287
mp 1215 3288 1418
mp 302 3284 3289
refl 1
law 3291
subst 1400 1 0 1418 3292
mp 1788 3290 3293
intro 3294
mp 192 3281 3295
intro 3296
intro 3297
intro 3298
intro 3299
gen 3300
gen 3301
gen 3302
gen 3303
gen 3304
mp 1236 3143 3305
intro 3306
imp 2713 89
all 3308
imp 740 2951
all 3310
all 3311
imp 3312 834
imp 3313 89
imp 3314 89
imp 232 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
spec 892 252 1418
spec 3326 1 3327
= 1830 112
imp 3329 89
all 3330
imp 3331 89
= 2745 5
imp 3333 89
all 3334
imp 3335 89
imp 2904 3165
imp 3337 89
imp 3338 89
imp 232 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
s 2600
+ 3348 1
= 3349 2673
imp 3350 89
all 3351
imp 3352 89
+ 2678 2600
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
imp 2904 3362
imp 3363 89
imp 3364 89
imp 232 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3188 2951
all 3374
all 3375
* 576 127
s 3377
+ 3378 1
= 3379 3193
imp 3380 89
all 3381
imp 3382 89
+ 3198 3377
= 17 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
imp 3391 89
imp 3376 3392
imp 3393 89
imp 3394 89
imp 232 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
= 722 3193
imp 3404 89
all 3405
imp 3406 89
+ 3198 112
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3407 3413
imp 3414 89
imp 3415 89
imp 3376 3416
imp 3417 89
imp 3418 89
imp 232 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
= 2626 1
imp 3427 3428
imp 3403 3429
imp 3231 3023
all 3431
all 3432
imp 3433 3250
imp 3434 89
imp 3435 89
imp 232 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
= 722 3236
imp 3445 89
all 3446
imp 3447 89
+ 3241 112
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 3433 3457
imp 3458 89
imp 3459 89
imp 232 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 104
imp 3444 3469
all 3470
v n14
* 5 3472
s 3473
+ 3474 1
= 3475 258
imp 3476 89
all 3477
imp 3478 89
+ 263 3473
= 127 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3479 3485
imp 3486 89
imp 251 3487
imp 989 3488
all 3489
all 3490
imp 3491 1073
imp 3492 89
imp 3493 89
imp 232 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3491 1024
imp 3503 89
imp 3504 89
imp 232 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 104
imp 3502 3514
all 3515
all 3516
spec 1089 569 1418
spec 3517 127 3518
spec 3471 311 3519
spec 3430 17 3520
imp 568 2951
all 3522
all 3523
= 3379 1321
imp 3525 89
all 3526
imp 3527 89
+ 1326 3377
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 3524 3537
imp 3538 89
imp 3539 89
imp 232 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
+ 1717 576
= 169 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 2951
all 3554
all 3555
* 576 112
s 3557
+ 3558 1
+ 780 252
s 3560
* 3561 5
s 3562
= 3559 3563
imp 3564 89
all 3565
imp 3566 89
* 1 3563
+ 3568 3557
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 89
imp 3556 3577
imp 3578 89
imp 3579 89
imp 232 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 2996 3588
imp 740 3023
all 3590
all 3591
imp 3592 834
imp 3593 89
imp 3594 89
imp 232 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
+ 2935 569
= 169 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 3023
all 3609
all 3610
* 747 112
s 3612
+ 3613 1
+ 1662 127
s 3615
* 3616 5
s 3617
= 3614 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 3612
= 17 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 89
imp 3611 3632
imp 3633 89
imp 3634 89
imp 232 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3603 3643
all 3644
= 1573 3193
imp 3646 89
all 3647
imp 3648 89
+ 3198 569
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 89
imp 3191 3658
imp 3659 89
imp 3660 89
imp 232 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3234 3457
imp 3670 89
imp 3671 89
imp 232 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 740 3488
all 3681
all 3682
imp 3683 834
imp 3684 89
imp 3685 89
imp 232 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
+ 3007 569
= 169 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 3488
all 3700
all 3701
+ 1717 127
s 3703
* 3704 5
s 3705
= 1131 3706
imp 3707 89
all 3708
imp 3709 89
* 1 3706
+ 3711 1129
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
imp 3719 89
imp 3702 3720
imp 3721 89
imp 3722 89
imp 232 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3694 3731
all 3732
all 3733
imp 3680 3734
v n15
* 5 3736
s 3737
+ 3738 1
= 3739 258
imp 3740 89
all 3741
imp 3742 89
+ 263 3737
= 127 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3743 3749
imp 3750 89
imp 251 3751
imp 740 3752
all 3753
all 3754
imp 3755 834
imp 3756 89
imp 3757 89
imp 232 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 1125 3752
all 3767
all 3768
imp 3769 1149
imp 3770 89
imp 3771 89
imp 232 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3766 3780
all 3781
all 3782
imp 3603 3783
all 3784
spec 1166 569 1418
spec 3785 252 3786
spec 3735 112 3787
mp 3669 3788 1418
spec 3645 5 3789
spec 3589 1 3790
mp 2713 3791 1418
subst 3548 532 127 1418 3792
mp 3373 3521 3793
mp 3347 3794 1418
= 311 311
= 1830 2626
imp 3797 89
spec 3798 1 1418
refl 311
law 3800
mp 3796 3799 3801
intro 3802
subst 3336 311 17 3795 3803
mp 3332 1418 3804
intro 3805
gen 3806
mp 3309 3328 3807
intro 3808
dne 3809
mp 315 1418 3810
intro 3811
gen 3812
mp 131 1418 3813
intro 3814
dne 3815
intro 3816
intro 3817
intro 3818
gen 3819
gen 3820
gen 3821
gen 3822
gen 3823
mp 1223 3307 3824
intro 3825
imp 850 1106
all 3827
all 3828
imp 3829 974
imp 3830 89
imp 3831 89
imp 232 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
+ 747 846
= 169 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 1106
all 3846
all 3847
+ 569 618
s 3849
* 3850 5
s 3851
= 1131 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 1129
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
imp 3865 89
imp 3848 3866
imp 3867 89
imp 3868 89
imp 232 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3840 3877
all 3878
imp 1162 3879
all 3880
+ 576 0
= 169 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 1005
all 3887
all 3888
* 127 112
s 3890
+ 3891 1
+ 252 0
s 3893
* 3894 5
s 3895
= 3892 3896
imp 3897 89
all 3898
imp 3899 89
* 1 3896
+ 3901 3890
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3900 3907
imp 3908 89
imp 3909 89
imp 3889 3910
imp 3911 89
imp 3912 89
imp 232 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 2126 3921
all 3922
ind 1162
+ 747 0
= 169 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 1106
all 3930
all 3931
+ 569 0
s 3933
* 3934 5
s 3935
= 722 3936
imp 3937 89
all 3938
imp 3939 89
* 1 3936
+ 3941 112
= 17 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3940 3947
imp 3948 89
imp 3949 89
imp 3932 3950
imp 3951 89
imp 3952 89
imp 232 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
= 1 69
= 70 17
imp 236 1106
all 3964
all 3965
imp 3966 946
imp 3967 89
imp 3968 89
imp 232 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 958
spec 960 112 1418
spec 3978 1 3979
mp 2126 3980 1418
subst 1400 1 51 3981 3292
spec 53 5 1418
subst 3963 51 1 3982 3983
refl 59
law 3985
subst 3962 59 5 3984 3986
+ 112 0
= 1 3988
add0 17
law 3990
refl 2564
law 3992
subst 3989 2564 17 3991 3993
subst 2078 17 2564 3994 1418
subst 3961 5 59 3987 3995
intro 3996
gen 3997
mp 3923 3924 3998
= 5 2746
imp 4000 89
imp 1706 4001
imp 4002 89
imp 4003 89
all 4004
imp 2200 1678
all 4006
all 4007
imp 4008 2220
imp 4009 89
imp 4010 89
imp 232 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 1736 1641
imp 4020 89
imp 4021 89
imp 232 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
* 1 569
= 5 4031
imp 4032 89
imp 4030 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4019 4038
imp 3096 974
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
* 1 576
= 5 4051
imp 4052 89
imp 2996 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4050 4058
all 4059
spec 1046 127 1418
spec 4060 5 4061
spec 4039 1 4062
mp 3840 4063 1418
+ 780 2196
= 169 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 1678
all 4070
all 4071
* 569 127
s 4073
+ 4074 1
+ 576 620
s 4076
* 4077 5
s 4078
= 4075 4079
imp 4080 89
all 4081
imp 4082 89
* 1 4079
+ 4084 4073
= 17 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4083 4090
imp 4091 89
imp 4092 89
imp 4072 4093
imp 4094 89
imp 4095 89
imp 232 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
+ 1662 2754
= 169 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 1733
all 4110
all 4111
s 3841
* 4113 5
s 4114
= 722 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 112
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
imp 4128 89
imp 4112 4129
imp 4130 89
imp 4131 89
imp 232 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
* 311 252
* 2626 569
= 4142 1
* 112 2746
* 127 915
= 4145 1830
refl 5
law 4147
subst 1815 5 2746 1418 4148
refl 4144
law 4150
subst 4146 2746 5 4149 4151
* 1 854
= 1 4145
= 4145 1
* 1036 252
* 2517 1
* 5 1830
= 4157 4158
spec 86 1 1418
spec 85 112 4160
spec 4159 252 4161
= 4142 4031
* 1 127
= 1830 4164
spec 66 112 1418
spec 4165 1 4166
refl 4141
law 4168
subst 4163 311 1036 4167 4169
= 1 4142
* 2626 1
* 127 59
= 4172 4173
* 252 5
* 4175 1
* 252 59
= 4176 4177
all 4178
spec 86 112 1418
spec 4179 1 4180
spec 4174 252 4181
subst 4171 4141 4144 4182 4169
subst 4155 4141 4156 4170 4183
subst 4155 4156 4153 4162 4184
subst 4154 4144 4153 4185 4151
subst 4143 4156 4153 4162 4170
subst 4143 4153 4144 4186 4187
subst 4143 4144 148 4152 4188
imp 568 1733
all 4190
all 4191
* 3377 780
s 4193
+ 4194 1
= 4195 1321
imp 4196 89
all 4197
imp 4198 89
+ 1326 4193
= 17 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4199 4205
imp 4206 89
imp 4207 89
imp 4192 4208
imp 4209 89
imp 4210 89
imp 232 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
s 133
+ 127 168
+ 252 112
s 4222
= 4223 1
+ 17 127
+ 51 4225
+ 252 356
= 1 4227
= 4227 1
+ 51 17
+ 127 4230
+ 51 112
+ 252 4232
= 4233 1
+ 51 133
+ 51 4222
= 4236 289
+ 1 252
= 3148 4238
spec 15 127 1418
spec 4239 17 4240
refl 4235
law 4242
subst 4237 133 4225 4241 4243
+ 252 289
+ 51 3148
= 4245 4246
+ 569 8
+ 5 3180
= 4248 4249
all 4250
spec 34 127 1418
spec 4251 51 4252
spec 4247 17 4253
subst 4234 4235 4226 4244 4254
= 4227 3148
= 356 1
+ 1 112
= 113 4258
spec 15 17 1418
spec 4259 51 4260
+ 112 51
= 1 4262
= 4262 1
s 3988
= 4265 193
refl 2565
law 4267
subst 4266 2564 17 3991 4268
addS 17 0
law 4270
subst 4264 2565 168 4269 4271
refl 2559
law 4273
subst 4263 2559 168 4272 4274
subst 4257 2559 4230 4261 4275
refl 4221
law 4277
subst 4256 168 4230 4276 4278
subst 4229 4231 4226 4255 4279
subst 4228 4221 4226 4280 4278
+ 4225 51
+ 112 252
+ 4283 51
= 4284 1
+ 51 127
+ 17 4286
+ 112 289
+ 51 113
= 4288 4289
+ 127 8
+ 5 128
= 4291 4292
all 4293
spec 34 17 1418
spec 4294 51 4295
spec 4290 127 4296
+ 127 51
+ 17 4298
+ 252 51
+ 112 4300
= 4301 113
spec 4239 51 4240
refl 4299
law 4304
subst 4302 4298 4286 4303 4305
+ 4283 1
+ 112 3148
= 4307 4308
+ 127 5
+ 4310 1
= 4311 4291
all 4312
spec 23 17 1418
spec 4313 127 4314
spec 4309 51 4315
subst 4285 4299 4287 4306 4316
subst 4285 4287 4226 4297 4317
s 4225
= 1 4284
+ 4225 0
s 4321
+ 4283 0
s 4323
= 4324 193
add0 4225
law 4326
refl 4322
law 4328
subst 4325 4321 4225 4327 4329
addS 4225 0
law 4331
subst 4285 4322 4319 4330 4332
refl 4282
law 4334
subst 4320 4282 4319 4333 4335
= 4223 193
refl 4220
law 4338
subst 4337 133 4225 4241 4339
subst 4224 4319 4282 4336 4340
subst 4224 4282 4226 4318 4341
subst 4224 4226 4221 4281 4342
+ 780 576
= 169 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 1678
all 4349
all 4350
+ 576 252
s 4352
* 4353 5
s 4354
= 3349 4355
imp 4356 89
all 4357
imp 4358 89
* 1 4355
+ 4360 2600
= 17 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4359 4366
imp 4367 89
imp 4368 89
imp 4351 4369
imp 4370 89
imp 4371 89
imp 232 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
+ 1662 747
= 169 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 1733
all 4386
all 4387
s 1121
* 4389 5
s 4390
= 722 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 112
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
imp 4404 89
imp 4388 4405
imp 4406 89
imp 4407 89
imp 232 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
s 4381
= 169 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 1733
all 4422
all 4423
s 4389
* 4425 5
s 4426
= 3099 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 3097
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
imp 4424 4441
imp 4442 89
imp 4443 89
imp 232 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4416 4452
imp 850 2951
all 4454
all 4455
* 112 1662
s 4457
+ 4458 1
= 4459 859
imp 4460 89
all 4461
imp 4462 89
+ 864 4457
= 17 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 89
imp 4456 4472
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
imp 3323 4483
all 4484
spec 887 252 1418
spec 4485 133 4486
spec 4453 311 4487
= 3559 4391
imp 4489 89
all 4490
imp 4491 89
+ 4396 3557
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 4500 89
imp 4388 4501
imp 4502 89
imp 4503 89
imp 232 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4030 4512
spec 4513 1 1418
mp 1706 4514 1418
mp 4380 4488 4515
subst 4219 4220 4221 4343 4516
subst 4140 4141 148 4189 4517
intro 4518
mp 4000 1418 1418
intro 4520
intro 4521
mp 4002 1418 4522
intro 4523
dne 4524
mp 4000 4519 4525
intro 4526
mp 1706 1418 1418
intro 4528
intro 4529
mp 4002 1418 4530
intro 4531
dne 4532
mp 1706 4527 4533
intro 4534
mp 4003 4535 1418
mp 4104 1418 4536
intro 4537
gen 4538
mp 4005 4064 4539
intro 4540
dne 4541
intro 4542
gen 4543
intro 4544
gen 4545
mp 3881 3999 4546
intro 4547
gen 4548
gen 4549
gen 4550
mp 1167 3826 4551
intro 4552
imp 2200 1005
all 4554
all 4555
= 619 2206
imp 4557 89
all 4558
imp 4559 89
+ 2211 127
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
imp 4556 4569
imp 4570 89
imp 4571 89
imp 232 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4556 2220
imp 4581 89
imp 4582 89
imp 232 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 104
imp 4580 4592
all 4593
all 4594
imp 1088 4595
all 4596
= 619 219
imp 4598 89
all 4599
imp 4600 89
+ 224 127
= 17 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4601 4607
imp 4608 89
imp 4609 89
imp 2101 4610
imp 4611 89
imp 4612 89
imp 232 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 2112 104
imp 4621 4622
all 4623
all 4624
ind 1088
mp 2112 2129 1418
subst 1400 1 51 4627 3292
spec 2127 5 2128
mp 4621 4629 1418
subst 1483 51 1 4628 4630
intro 4631
intro 4632
gen 4633
gen 4634
mp 4625 4626 4635
= 17 4164
imp 4637 89
imp 1652 4638
imp 4639 89
imp 4640 89
all 4641
= 722 2767
imp 4643 89
all 4644
imp 4645 89
+ 2772 112
= 17 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4646 4652
imp 4653 89
imp 4654 89
imp 2761 4655
imp 4656 89
imp 4657 89
imp 232 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 2698 4001
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4666 4671
imp 850 1678
all 4673
all 4674
imp 4675 974
imp 4676 89
imp 4677 89
imp 232 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 1761 4033
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4686 4691
all 4692
spec 1046 112 1418
spec 4693 17 4694
spec 4672 5 4695
mp 4580 4696 1418
= 17 2746
imp 4698 89
imp 2698 4699
imp 4700 89
imp 4701 89
all 4702
= 619 2767
imp 4704 89
all 4705
imp 4706 89
+ 2772 127
= 17 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4707 4713
imp 4714 89
imp 4715 89
imp 2761 4716
imp 4717 89
imp 4718 89
imp 232 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
= 722 2814
imp 4728 89
all 4729
imp 4730 89
+ 2819 112
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 4739 89
imp 2808 4740
imp 4741 89
imp 4742 89
imp 232 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 3191 3416
imp 4752 89
imp 4753 89
imp 232 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 4033
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4751 4767
spec 4060 112 4061
spec 4768 5 4769
mp 4727 4770 1418
= 112 17
= 127 1
* 17 569
= 4774 1
mp 4698 1418 1418
intro 4776
intro 4777
mp 4700 1418 4778
intro 4779
dne 4780
subst 1818 17 2746 4781 1880
= 4774 4031
= 619 2673
imp 4784 89
all 4785
imp 4786 89
+ 2678 127
= 17 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4787 4793
imp 4794 89
imp 4795 89
imp 2671 4796
imp 4797 89
imp 4798 89
imp 232 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
= 1520 3193
imp 4808 89
all 4809
imp 4810 89
+ 3198 252
= 17 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4811 4817
imp 4818 89
imp 4819 89
imp 3191 4820
imp 4821 89
imp 4822 89
imp 232 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4762 1483
imp 4831 4832
imp 3680 104
imp 3261 4834
all 4835
spec 4836 5 1418
spec 4833 1 4837
= 112 253
imp 4839 89
imp 4807 4840
mp 4807 1418 1418
intro 4842
intro 4843
mp 4841 1418 4844
intro 4845
dne 4846
mp 4807 4838 4847
mp 2698 1418 1418
intro 4849
intro 4850
mp 4700 1418 4851
intro 4852
dne 4853
mp 2698 4848 4854
refl 253
law 4856
subst 4783 5 1 4855 4857
subst 4775 2746 17 4782 4858
mp 4839 1418 1418
intro 4860
intro 4861
mp 4841 1418 4862
intro 4863
dne 4864
subst 4773 253 17 4859 4865
mp 4772 1418 4866
intro 4867
gen 4868
mp 4703 4771 4869
intro 4870
dne 4871
mp 37 1418 4872
intro 4873
gen 4874
mp 4642 4697 4875
intro 4876
dne 4877
intro 4878
intro 4879
gen 4880
gen 4881
intro 4882
gen 4883
mp 4597 4636 4884
gen 4885
mp 1090 4553 4886
intro 4887
+ 148 1
= 4889 17
imp 4890 89
all 4891
imp 4892 89
= 113 148
imp 4894 89
all 4895
imp 4896 89
= 128 146
imp 4898 89
all 4899
imp 4900 89
= 147 5
imp 4902 89
all 4903
imp 4904 89
imp 4905 692
imp 4901 4906
= 3148 17
imp 4908 89
all 4909
imp 4910 89
= 3148 5
imp 4912 89
all 4913
imp 4914 89
imp 108 4915
imp 4911 4916
all 4917
spec 125 17 1418
spec 4918 70 4919
spec 4907 5 4920
= 128 2626
imp 4922 89
all 4923
imp 4924 89
imp 302 4925
spec 332 17 1418
spec 4926 1 4927
spec 1791 1 1792
spec 97 1 1418
mp 97 4929 4930
subst 191 0 1 1418 1797
mp 191 1418 4932
intro 4933
mp 1789 4931 4934
mp 302 4928 4935
mp 4897 4921 4936
= 148 1
imp 4938 4905
spec 110 70 1418
spec 4939 5 4940
mp 1053 4941 1418
mp 4893 4937 4942
intro 4943
* 17 0
mul0 17
law 4946
= 148 311
refl 70
law 4949
subst 4948 1 0 1418 4950
subst 4938 4945 0 4947 4951
= 1 148
subst 4953 70 5 1418 4950
subst 1483 70 0 4952 4954
mp 1474 1418 4955
intro 4956
mp 192 4944 4957
mp 117 1418 4958
intro 4959
gen 4960
mp 1055 1418 4961
intro 4962
dne 4963
intro 4964
intro 4965
gen 4966
gen 4967
mp 1060 4888 4968
intro 4969
imp 985 302
all 4971
imp 1049 4972
all 4973
imp 957 302
all 4975
ind 1049
imp 2112 958
spec 960 5 1418
spec 4978 1 4979
mp 957 4980 1418
subst 1400 1 51 4981 3292
spec 92 51 1418
subst 302 51 1 4982 4983
intro 4984
gen 4985
mp 4976 4977 4986
= 5 4164
imp 4988 89
imp 1652 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4591 4994
imp 4005 89
imp 3840 4996
all 4997
spec 1046 17 1418
spec 4998 5 4999
spec 4995 1 5000
mp 985 5001 1418
mp 1037 1418 1418
intro 5003
intro 5004
mp 1039 1418 5005
intro 5006
dne 5007
subst 1815 5 1036 5008 4148
spec 309 1 1418
spec 308 112 5010
imp 1652 302
spec 5012 1 1418
mp 1035 1418 1418
intro 5014
intro 5015
mp 1039 1418 5016
intro 5017
dne 5018
mp 1035 5013 5019
mp 302 5011 5020
mp 417 5021 1418
subst 302 1036 5 5009 5022
mp 298 1418 5023
intro 5024
gen 5025
mp 1042 5002 5026
intro 5027
dne 5028
intro 5029
gen 5030
intro 5031
gen 5032
mp 4974 4987 5033
intro 5034
gen 5035
mp 1052 4970 5036
intro 5037
imp 4642 89
= 112 2746
imp 5040 89
imp 2698 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
* 620 17
s 5047
= 7 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 5
= 112 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
imp 5061 89
all 5062
= 252 244
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 242 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
all 5073
spec 393 5 1418
spec 5074 1 5075
spec 391 112 5076
= 127 4031
imp 5078 89
imp 4762 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
spec 5082 1 1418
= 127 225
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 223 5090
imp 5091 89
= 569 244
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 242 5097
imp 5098 89
= 569 1098
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 1097 5104
imp 5105 89
imp 5099 5106
imp 1171 5107
all 5108
all 5109
= 169 1176
imp 5111 89
all 5112
imp 5113 89
+ 1181 17
= 127 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 5110 5123
imp 5124 89
imp 5125 89
imp 5092 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
spec 2696 17 1418
= 217 2522
imp 5133 89
all 5134
imp 5135 89
* 1 2522
+ 5137 51
= 112 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
* 256 127
s 5146
= 992 5147
imp 5148 89
all 5149
imp 5150 89
* 1 5147
+ 5152 990
= 252 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5151 5158
imp 5159 89
imp 804 5160
imp 989 5161
all 5162
all 5163
imp 5164 5062
imp 5165 89
imp 5166 89
imp 5145 5167
imp 5168 89
spec 5129 5 1418
mp 5145 1418 1418
= 722 2754
imp 5172 89
all 5173
imp 5174 89
= 7 441
imp 5176 89
all 5177
imp 5178 89
* 1 441
+ 5180 5
= 569 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5179 5186
imp 5187 89
* 1995 252
s 5189
= 1093 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 1091
= 569 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
imp 5188 5203
imp 5175 5204
* 256 569
s 5206
= 1665 5207
imp 5208 89
all 5209
imp 5210 89
* 1 5207
+ 5212 1663
= 576 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5211 5218
imp 5219 89
imp 585 5220
imp 2805 5221
all 5222
spec 5223 5 1418
spec 5205 1 5224
= 3223 2196
imp 5226 89
all 5227
imp 5228 89
= 722 747
imp 5230 89
all 5231
imp 5232 89
+ 747 1
= 5234 5
imp 5235 89
all 5236
imp 5237 89
imp 5238 1509
imp 5233 5239
spec 2516 569 2518
spec 5240 846 5241
mp 989 5242 1418
spec 102 569 1418
mp 5229 5243 5244
mp 2200 5225 5245
mp 804 5246 1418
intro 5247
intro 5248
gen 5249
gen 5250
mp 5164 1418 5251
mp 5061 5252 1418
intro 5253
mp 5166 5171 5254
intro 5255
mp 5169 5170 5256
intro 5257
mp 5131 5132 5258
intro 5259
mp 2698 1418 5260
* 2204 17
s 5262
= 917 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 915
= 112 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
= 619 5263
imp 5277 89
all 5278
imp 5279 89
+ 5268 127
= 112 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
* 2765 112
s 5289
= 1520 5290
imp 5291 89
all 5292
imp 5293 89
* 1 5290
+ 5295 252
= 127 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5294 5301
imp 5302 89
= 7 5290
imp 5304 89
all 5305
imp 5306 89
+ 5295 5
= 127 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
imp 5315 4773
imp 5303 5316
* 2812 127
s 5318
= 169 5319
imp 5320 89
all 5321
imp 5322 89
* 1 5319
+ 5324 17
= 252 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5323 5330
imp 5331 89
= 7 5319
imp 5333 89
all 5334
imp 5335 89
+ 5324 5
= 252 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 104
imp 5332 5345
all 5346
= 169 441
imp 5348 89
all 5349
imp 5350 89
+ 5180 17
= 569 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 5188 104
imp 5359 5360
all 5361
all 5362
= 576 519
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 517 5368
imp 5369 89
= 576 674
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 673 5375
imp 5376 89
imp 5377 104
imp 5370 5378
all 5379
all 5380
all 5381
spec 687 17 1418
spec 5382 5 5383
spec 5363 618 5384
spec 5347 112 5385
spec 5317 2746 5386
mp 5288 5387 1418
= 1520 620
imp 5389 89
all 5390
imp 5391 89
= 1573 846
imp 5393 89
all 5394
imp 5395 89
* 846 112
s 5397
= 7 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 5
= 127 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
= 817 5290
imp 5412 89
all 5413
imp 5414 89
+ 5295 815
= 127 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5411 5423
imp 5396 5424
imp 2200 5161
all 5426
spec 5427 127 1418
spec 5425 1 5428
spec 92 618 1418
mp 5392 5429 5430
mp 5061 5431 1418
mp 5276 5388 5432
mp 5040 5261 5433
intro 5434
mp 5043 5085 5435
intro 5436
mp 5084 1418 5437
intro 5438
gen 5439
mp 5063 5077 5440
intro 5441
dne 5442
intro 5443
mp 973 1418 1418
intro 5445
intro 5446
mp 975 1418 5447
intro 5448
dne 5449
mp 973 5444 5450
intro 5451
mp 853 1418 1418
intro 5453
intro 5454
mp 975 1418 5455
intro 5456
dne 5457
mp 853 5452 5458
intro 5459
mp 976 1418 1418
intro 5461
intro 5462
mp 978 1418 5463
intro 5464
dne 5465
mp 976 5460 5466
intro 5467
mp 232 1418 1418
intro 5469
intro 5470
mp 978 1418 5471
intro 5472
dne 5473
mp 232 5468 5474
intro 5475
mp 979 5476 1418
mp 5046 1418 5477
intro 5478
gen 5479
mp 981 1418 5480
intro 5481
dne 5482
mp 5039 1418 5483
intro 5484
gen 5485
mp 984 1418 5486
intro 5487
dne 5488
intro 5489
gen 5490
gen 5491
gen 5492
mp 1047 5038 5493
intro 5494
= 619 2522
imp 5496 89
all 5497
imp 5498 89
+ 5137 127
= 112 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
= 7 2522
imp 5508 89
all 5509
imp 5510 89
+ 5137 5
= 112 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5511 5517
imp 5518 89
= 112 1
imp 5519 5520
imp 5507 5521
= 169 2533
imp 5523 89
all 5524
imp 5525 89
* 1 2533
+ 5527 17
= 127 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
= 7 2533
imp 5536 89
all 5537
imp 5538 89
+ 5527 5
= 127 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5546 89
imp 5547 104
imp 5535 5548
all 5549
= 569 519
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 517 5555
imp 5556 89
= 569 674
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 673 5562
imp 5563 89
imp 5564 104
imp 5557 5565
all 5566
all 5567
all 5568
spec 687 5 1418
spec 5569 1 5570
spec 685 0 5571
spec 5550 17 5572
spec 5522 51 5573
mp 945 5574 1418
mp 232 5575 1418
intro 5576
mp 945 1418 1418
intro 5578
intro 5579
mp 947 1418 5580
intro 5581
dne 5582
mp 945 5577 5583
intro 5584
mp 933 1418 1418
intro 5586
intro 5587
mp 947 1418 5588
intro 5589
dne 5590
mp 933 5585 5591
intro 5592
mp 948 1418 1418
intro 5594
intro 5595
mp 950 1418 5596
intro 5597
dne 5598
mp 948 5593 5599
intro 5600
mp 950 1418 5471
intro 5602
dne 5603
mp 232 5601 5604
intro 5605
mp 951 5606 1418
mp 1450 1418 5607
intro 5608
gen 5609
mp 953 1418 5610
intro 5611
dne 5612
mp 1407 1418 5613
intro 5614
gen 5615
mp 956 1418 5616
intro 5617
dne 5618
intro 5619
gen 5620
gen 5621
mp 961 5495 5622
intro 5623
* 618 17
+ 5625 1
= 5626 148
imp 5627 89
all 5628
imp 5629 89
= 903 5625
imp 5631 89
all 5632
imp 5633 89
* 620 112
= 1131 5635
imp 5636 89
all 5637
imp 5638 89
+ 5635 1
= 5640 5
imp 5641 89
all 5642
imp 5643 89
= 1131 5
imp 5645 89
all 5646
imp 5647 89
imp 5644 5648
imp 5639 5649
= 4075 17
imp 5651 89
all 5652
imp 5653 89
= 4075 5
imp 5655 89
all 5656
imp 5657 89
imp 108 5658
imp 5654 5659
all 5660
s 148
spec 125 5662 1418
spec 5661 1320 5663
spec 5650 70 5664
+ 146 51
+ 5666 1
= 5667 5625
imp 5668 89
all 5669
imp 5670 89
= 903 5666
imp 5672 89
all 5673
imp 5674 89
+ 1129 51
= 1131 5676
imp 5677 89
all 5678
imp 5679 89
+ 5676 1
= 5681 5
imp 5682 89
all 5683
imp 5684 89
imp 5685 5648
imp 5680 5686
+ 148 51
spec 5661 5688 5663
spec 5687 1320 5689
= 5662 5688
= 902 1
imp 5692 5648
spec 110 5662 1418
spec 5693 5688 5694
* 5 112
+ 51 5696
= 1 5666
= 5666 1
+ 5696 51
* 17 127
+ 5701 1
+ 1 5701
= 5702 5703
spec 15 5696 1418
spec 5704 51 5705
+ 1 51
= 5666 5707
spec 4165 5 4166
refl 5688
law 5710
subst 5708 148 5696 5709 5711
subst 5699 5700 5697 5706 5712
subst 5698 5688 5697 5713 5711
s 5696
+ 5701 51
= 1 5716
= 5716 1
+ 5696 0
s 5719
+ 5701 0
s 5721
= 5722 193
add0 5696
law 5724
refl 5720
law 5726
subst 5723 5719 5696 5725 5727
addS 5696 0
law 5729
subst 5718 5720 5715 5728 5730
refl 5700
law 5732
subst 5717 5700 5715 5731 5733
= 902 193
refl 5662
law 5736
subst 5735 148 5696 5709 5737
subst 5692 5715 5700 5734 5738
subst 5692 5700 5697 5706 5739
subst 5692 5697 5688 5714 5740
mp 5691 5695 5741
mp 5675 5690 5742
+ 146 17
+ 5744 1
= 5745 5625
imp 5746 89
all 5747
imp 5748 89
= 5667 5744
imp 5750 89
all 5751
imp 5752 89
+ 1129 112
= 5681 5754
imp 5755 89
all 5756
imp 5757 89
+ 5754 1
= 5759 5
imp 5760 89
all 5761
imp 5762 89
imp 5763 5685
imp 5758 5764
+ 4073 51
+ 5766 1
= 5767 17
imp 5768 89
all 5769
imp 5770 89
= 5767 5
imp 5772 89
all 5773
imp 5774 89
imp 108 5775
imp 5771 5776
all 5777
+ 148 5
spec 125 5688 1418
spec 5778 5779 5780
spec 5765 1320 5781
= 147 146
imp 5783 89
all 5784
imp 5785 89
+ 1129 1
= 5787 1129
imp 5788 89
all 5789
imp 5790 89
+ 1129 5
= 5681 5792
imp 5793 89
all 5794
imp 5795 89
imp 302 5796
imp 5791 5797
+ 4073 1
= 5799 4073
imp 5800 89
all 5801
imp 5802 89
+ 4073 17
+ 5804 1
+ 4073 5
= 5805 5806
imp 5807 89
all 5808
imp 5809 89
imp 108 5810
imp 5803 5811
all 5812
* 576 252
+ 5814 1
= 5815 112
imp 5816 89
all 5817
imp 5818 89
+ 5814 17
+ 5820 1
= 5821 135
imp 5822 89
all 5823
imp 5824 89
imp 108 5825
imp 5819 5826
all 5827
all 5828
spec 144 148 1418
spec 5829 148 5830
spec 5813 51 5831
spec 5798 5 5832
spec 92 148 1418
mp 5786 5833 5834
mp 298 5835 1418
mp 5753 5782 5836
= 5779 1320
= 5744 1
imp 5839 5763
spec 110 5779 1418
spec 5840 1320 5841
+ 5 5696
= 1 5625
= 5625 1
* 4232 5
* 4286 17
= 5847 1
+ 218 148
+ 2521 146
= 5850 1
+ 5 148
+ 17 146
= 5853 25
refl 5852
law 5855
subst 5854 148 5696 5709 5856
+ 1 146
= 5850 5858
refl 5849
law 5860
subst 5859 218 5 2579 5861
subst 5851 5852 5843 5857 5862
* 4286 1
+ 55 1830
= 5864 5865
* 2552 1
+ 55 59
= 5867 5868
all 5869
spec 80 51 1418
spec 5870 112 5871
spec 5866 5 5872
subst 5848 5849 5843 5863 5873
* 1 17
= 5625 5875
= 618 1
+ 1 127
= 128 5878
spec 15 112 1418
spec 5879 51 5880
= 1 4298
= 4298 1
+ 127 0
s 5884
= 5885 193
add0 112
law 5887
refl 4265
law 5889
subst 5886 3988 112 5888 5890
addS 112 0
law 5892
subst 5883 4265 356 5891 5893
refl 4262
law 5895
subst 5882 4262 356 5894 5896
subst 5877 4262 4232 5881 5897
refl 1320
law 5899
subst 5876 356 4232 5898 5900
subst 5845 5846 5843 5874 5901
subst 5844 1320 5843 5902 5900
+ 5696 5
spec 5704 5 5705
= 5744 42
refl 5779
law 5907
subst 5906 148 5696 5709 5908
subst 5839 5904 5843 5905 5909
subst 5839 5843 1320 5903 5910
mp 5838 5842 5911
mp 5749 5837 5912
mp 5671 5743 5913
mp 5634 5665 5914
= 5640 2626
imp 5916 89
all 5917
imp 5918 89
imp 121 5919
imp 2800 5920
* 846 17
+ 5922 1
= 5923 4175
imp 5924 89
all 5925
imp 5926 89
imp 108 5927
imp 2865 5928
all 5929
* 2196 17
+ 5931 1
= 5932 148
imp 5933 89
all 5934
imp 5935 89
imp 108 5936
imp 2929 5937
all 5938
all 5939
spec 157 356 1418
spec 5940 17 5941
spec 5930 5 5942
spec 5921 1 5943
mp 901 5944 1418
mp 108 5945 1418
mp 5630 5915 5946
intro 5947
intro 5948
intro 5949
gen 5950
gen 5951
gen 5952
gen 5953
mp 914 5624 5954
intro 5955
imp 204 89
spec 616 1 1418
spec 615 5 5958
mp 5957 5959 1418
mp 186 1418 5960
intro 5961
dne 5962
intro 5963
gen 5964
gen 5965
mp 897 5956 5966
intro 5967
imp 985 89
all 5969
imp 5970 89
imp 891 5971
all 5972
imp 957 89
all 5974
imp 5975 89
ind 891
spec 5974 51 1418
mp 287 5978 2488
intro 5979
mp 5976 5977 5980
imp 4591 89
all 5982
imp 5983 89
spec 5982 5875 1418
s 2504
+ 5986 1
= 5987 2206
imp 5988 89
all 5989
imp 5990 89
+ 2211 2504
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5991 5997
imp 5998 89
imp 5999 89
imp 4556 6000
imp 6001 89
imp 6002 89
imp 232 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 1035 6011
* 112 576
s 6013
+ 6014 1
= 6015 859
imp 6016 89
all 6017
imp 6018 89
+ 864 6013
= 17 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6019 6025
imp 6026 89
imp 6027 89
imp 3829 6028
imp 6029 89
imp 6030 89
imp 232 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 1120 6039
all 6040
spec 887 17 1418
spec 6041 5 6042
spec 6012 1 6043
mp 845 6044 1418
mp 884 5985 6045
intro 6046
mp 5984 1418 6047
intro 6048
gen 6049
mp 890 1418 6050
intro 6051
dne 6052
intro 6053
gen 6054
mp 5973 5981 6055
gen 6056
mp 893 5968 6057
intro 6058
* 127 569
s 6060
+ 6061 1
= 6062 2206
imp 6063 89
all 6064
imp 6065 89
+ 2211 6060
= 17 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6074 89
imp 4556 6075
imp 6076 89
imp 6077 89
imp 232 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
* 252 576
s 6087
+ 6088 1
= 6089 2767
imp 6090 89
all 6091
imp 6092 89
+ 2772 6087
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
imp 6101 89
imp 2761 6102
imp 6103 89
imp 6104 89
imp 232 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
= 7 438
imp 6114 89
all 6115
imp 6116 89
* 1 438
+ 6118 5
= 569 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 251
imp 2758 6127
all 6128
all 6129
imp 6130 89
imp 6101 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 585 251
imp 2805 6139
all 6140
all 6141
imp 6142 89
imp 4739 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
= 780 749
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 746 6156
imp 6157 89
imp 6158 251
imp 740 6159
all 6160
all 6161
imp 6162 89
imp 736 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
all 6171
all 6172
spec 772 5 1418
spec 6173 1 6174
spec 770 356 6175
spec 6151 5701 6176
* 569 747
s 6178
+ 6179 1
= 6180 2814
imp 6181 89
all 6182
imp 6183 89
+ 2819 6178
= 17 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6184 6190
imp 6191 89
imp 6192 89
imp 2808 6193
imp 6194 89
imp 6195 89
imp 232 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
* 576 780
s 6205
+ 6206 1
= 6207 2876
imp 6208 89
all 6209
imp 6210 89
+ 2881 6205
= 17 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
imp 6219 89
imp 2873 6220
imp 6221 89
imp 6222 89
imp 232 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
= 112 225
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 223 6236
imp 6237 89
= 252 1670
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 1669 6243
imp 6244 89
imp 5070 6245
imp 2805 6246
all 6247
all 6248
= 112 6185
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6184 6254
imp 6255 89
imp 6256 89
imp 6249 6257
imp 6258 89
imp 6259 89
imp 6238 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
spec 6229 5 1418
spec 6263 1 1418
= 217 2533
imp 6268 89
all 6269
imp 6270 89
+ 5527 51
= 127 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
= 289 846
imp 6280 89
all 6281
imp 6282 89
= 289 2196
imp 6284 89
all 6285
imp 6286 89
= 7 2613
imp 6288 89
all 6289
imp 6290 89
* 1 2613
+ 6292 5
= 252 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
imp 6300 5519
imp 6287 6301
spec 6129 0 1418
spec 6302 51 6303
spec 293 252 1418
mp 6283 6304 6305
mp 6279 6306 1418
mp 232 1418 6307
= 5 576
imp 6309 89
* 256 252
s 6311
= 1093 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 1091
= 569 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
+ 256 1
= 6326 2754
imp 6327 89
all 6328
imp 6329 89
+ 1995 1
= 6331 2801
imp 6332 89
all 6333
imp 6334 89
* 1995 569
s 6336
= 7 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 5
= 576 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
* 1995 127
s 6351
= 7 6352
imp 6353 89
all 6354
imp 6355 89
* 1 6352
+ 6357 5
= 252 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6356 6363
imp 6364 89
imp 6350 6365
imp 6335 6366
* 1 747
imp 756 6126
imp 2870 6369
all 6370
spec 6371 6 1418
spec 6367 6368 6372
= 6331 6
imp 6374 89
all 6375
imp 6376 89
imp 1509 6377
spec 175 6 1418
spec 6378 576 6379
mp 1171 6380 1418
mp 6330 6373 6381
= 722 780
imp 6383 89
all 6384
imp 6385 89
* 356 569
s 6387
= 7 6388
imp 6389 89
all 6390
imp 6391 89
* 1 6388
+ 6393 5
= 576 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6392 6399
imp 6400 89
= 1665 6337
imp 6402 89
all 6403
imp 6404 89
+ 6342 1663
= 576 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6401 6413
imp 6386 6414
* 256 576
s 6416
= 1720 6417
imp 6418 89
all 6419
imp 6420 89
* 1 6417
+ 6422 1718
= 747 6423
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 6421 6428
imp 6429 89
imp 756 6430
imp 3188 6431
all 6432
spec 6433 5 1418
spec 6415 1 6434
mp 1171 6435 1418
all 6371
imp 2934 790
all 6438
all 6439
= 722 2801
imp 6441 89
all 6442
imp 6443 89
imp 681 6401
imp 6444 6445
imp 6440 6446
s 2935
= 169 6448
imp 6449 89
all 6450
imp 6451 89
* 168 780
s 6453
= 7 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 5
= 1662 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 756
imp 6452 6468
all 6469
all 6470
imp 6126 756
imp 2870 6472
imp 6471 6473
all 6474
* 168 1662
s 6476
= 7 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 5
= 1717 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
imp 6490 789
imp 568 6491
all 6492
all 6493
imp 585 789
imp 797 6495
imp 6494 6496
all 6497
all 6498
* 168 1717
s 6500
= 7 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 5
= 2935 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
= 1662 578
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 575 6519
imp 6520 89
imp 6514 6521
imp 568 6522
all 6523
all 6524
= 747 700
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 698 6530
imp 6531 89
imp 6532 6467
imp 797 6533
imp 6525 6534
all 6535
all 6536
all 6537
* 168 2935
s 6539
= 7 6540
imp 6541 89
all 6542
imp 6543 89
* 1 6540
+ 6545 5
= 3007 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
imp 6553 585
imp 568 6554
all 6555
all 6556
imp 804 6490
imp 797 6558
imp 6557 6559
all 6560
all 6561
all 6562
all 6563
= 3472 782
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 779 6569
imp 6570 89
imp 6571 585
imp 568 6572
all 6573
all 6574
= 2935 578
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 575 6580
imp 6581 89
imp 804 6582
imp 797 6583
imp 6575 6584
all 6585
all 6586
all 6587
all 6588
all 6589
spec 813 252 1418
spec 6590 127 6591
spec 6564 112 6592
spec 6538 17 6593
spec 6499 2196 6594
spec 6475 5 6595
spec 6447 1 6596
mp 6437 6597 1418
mp 2758 6598 1418
mp 251 6599 1418
mp 6126 6436 6600
mp 6325 6382 6601
intro 6602
= 25 747
imp 6604 89
all 6605
imp 6606 89
imp 1483 89
imp 6608 1509
imp 121 6609
spec 210 5 1418
spec 6610 576 6611
= 722 6
imp 6613 89
all 6614
imp 6615 89
imp 6616 121
spec 325 5 1418
spec 6617 576 6618
mp 2758 6619 1418
mp 6607 6612 6620
mp 6310 6621 1418
mp 1171 6603 6622
mp 1105 1418 6623
intro 6624
* 17 1662
s 6626
+ 6627 1
s 6
* 6629 127
s 6630
= 6628 6631
imp 6632 89
all 6633
imp 6634 89
* 1 6631
+ 6636 6626
= 252 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6635 6642
imp 6643 89
subst 1815 5 576 1418 4148
* 2955 127
s 6646
= 1665 6647
imp 6648 89
all 6649
imp 6650 89
* 1 6647
+ 6652 1663
= 252 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6651 6658
imp 6659 89
* 2754 112
s 6661
= 7 6662
imp 6663 89
all 6664
imp 6665 89
* 1 6662
+ 6667 5
= 127 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6666 6673
imp 6674 89
= 2925 6662
imp 6676 89
all 6677
imp 6678 89
+ 6667 576
= 127 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6679 6685
imp 6686 89
+ 2754 1
* 2801 127
s 6689
= 6688 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 747
= 252 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
= 7 6690
imp 6704 89
all 6705
imp 6706 89
+ 6695 5
= 252 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
= 576 1
imp 6715 6716
imp 6703 6717
* 2866 252
s 6719
= 169 6720
imp 6721 89
all 6722
imp 6723 89
* 1 6720
+ 6725 17
= 569 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6724 6731
imp 6732 89
= 7 6720
imp 6734 89
all 6735
imp 6736 89
+ 6725 5
= 569 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6737 6743
imp 6744 89
imp 6745 104
imp 6733 6746
all 6747
= 169 6388
imp 6749 89
all 6750
imp 6751 89
+ 6393 17
= 576 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6752 6758
imp 6759 89
imp 6401 104
imp 6760 6761
all 6762
all 6763
= 747 519
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 517 6769
imp 6770 89
= 747 674
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 673 6776
imp 6777 89
imp 6778 104
imp 6771 6779
all 6780
all 6781
all 6782
spec 687 112 1418
spec 6783 17 6784
spec 6764 576 6785
spec 6748 569 6786
spec 6718 1 6787
* 2754 252
s 6789
= 2925 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 576
= 569 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
= 6688 2754
imp 6804 89
all 6805
imp 6806 89
+ 2801 1
= 6808 2801
imp 6809 89
all 6810
imp 6811 89
* 2801 569
s 6813
= 7 6814
imp 6815 89
all 6816
imp 6817 89
* 1 6814
+ 6819 5
= 576 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
imp 6827 6715
imp 6812 6828
spec 6371 576 1418
spec 6829 569 6830
spec 92 2196 1418
mp 6807 6831 6832
mp 6803 6833 1418
mp 6687 6788 6834
= 169 482
imp 6836 89
all 6837
imp 6838 89
* 1 482
+ 6840 17
= 252 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
subst 6848 5 576 1418 1418
mp 6675 6835 6849
subst 6660 569 1 6850 1418
subst 6644 576 5 6645 6851
mp 1105 1418 6852
intro 6853
mp 6310 6625 6854
intro 6855
dne 6856
intro 6857
intro 6858
gen 6859
gen 6860
mp 2761 1418 6861
mp 6101 6862 1418
intro 6863
mp 6104 6308 6864
intro 6865
mp 6107 6267 6866
intro 6867
mp 6265 6266 6868
intro 6869
intro 6870
mp 6130 1418 1418
intro 6872
intro 6873
mp 6132 1418 6874
intro 6875
dne 6876
mp 6130 6871 6877
intro 6878
mp 6101 1418 1418
intro 6880
intro 6881
mp 6132 1418 6882
intro 6883
dne 6884
mp 6101 6879 6885
intro 6886
mp 6133 6887 1418
mp 6231 1418 6888
intro 6889
gen 6890
mp 6135 1418 6891
intro 6892
dne 6893
mp 6204 1418 6894
intro 6895
gen 6896
mp 6138 6177 6897
intro 6898
dne 6899
intro 6900
mp 736 1418 1418
intro 6902
intro 6903
mp 835 1418 6904
intro 6905
dne 6906
mp 736 6901 6907
intro 6908
mp 833 1418 1418
intro 6910
intro 6911
mp 835 1418 6912
intro 6913
dne 6914
mp 833 6909 6915
intro 6916
mp 836 1418 1418
intro 6918
intro 6919
mp 838 1418 6920
intro 6921
dne 6922
mp 836 6917 6923
intro 6924
mp 838 1418 5471
intro 6926
dne 6927
mp 232 6925 6928
intro 6929
mp 839 6930 1418
mp 6113 1418 6931
intro 6932
gen 6933
mp 841 1418 6934
intro 6935
dne 6936
mp 6086 1418 6937
intro 6938
gen 6939
mp 844 1418 6940
intro 6941
dne 6942
intro 6943
gen 6944
gen 6945
gen 6946
mp 888 6059 6947
intro 6948
* 356 576
s 6950
= 7 6951
imp 6952 89
all 6953
imp 6954 89
* 1 6951
+ 6956 5
= 747 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6955 6962
imp 6963 89
imp 6964 89
all 6965
imp 789 89
all 6967
imp 6968 89
= 1662 244
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 242 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
all 6979
spec 393 569 1418
spec 6980 252 6981
spec 6969 5 6982
= 169 6951
imp 6984 89
all 6985
imp 6986 89
+ 6956 17
= 747 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6987 6993
imp 6994 89
* 618 747
s 6996
= 7 6997
imp 6998 89
all 6999
imp 7000 89
* 1 6997
+ 7002 5
= 780 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7001 7008
imp 7009 89
* 618 569
s 7011
= 169 7012
imp 7013 89
all 7014
imp 7015 89
* 1 7012
+ 7017 17
= 576 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7016 7023
imp 7024 89
= 7 7012
imp 7026 89
all 7027
imp 7028 89
+ 7017 5
= 576 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7029 7035
imp 7036 89
imp 7037 104
imp 7025 7038
* 620 576
s 7040
= 169 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 17
= 747 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
= 7 7041
imp 7055 89
all 7056
imp 7057 89
+ 7046 5
= 747 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7058 7064
imp 7065 89
imp 7066 104
imp 7054 7067
all 7068
* 356 747
s 7070
= 169 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 17
= 780 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
= 7 7071
imp 7085 89
all 7086
imp 7087 89
+ 7076 5
= 780 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 7096 104
imp 7084 7097
all 7098
all 7099
= 1662 519
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 517 7105
imp 7106 89
= 1662 674
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 673 7112
imp 7113 89
imp 7114 104
imp 7107 7115
all 7116
all 7117
all 7118
spec 687 252 1418
spec 7119 127 7120
spec 7100 17 7121
spec 7069 1 7122
spec 7039 5 7123
= 722 127
imp 7125 89
all 7126
imp 7127 89
= 619 252
imp 7129 89
all 7130
imp 7131 89
imp 7010 7037
imp 7132 7133
imp 740 6468
all 7135
spec 7136 17 1418
spec 7134 1 7137
mp 7128 7138 1418
mp 6964 7139 1418
mp 5188 7124 7140
mp 5359 7141 1418
subst 7010 1 5 7142 1418
mp 6995 1418 7143
intro 7144
gen 7145
mp 6966 6983 7146
intro 7147
dne 7148
intro 7149
intro 7150
intro 7151
gen 7152
gen 7153
gen 7154
gen 7155
gen 7156
gen 7157
gen 7158
mp 814 6949 7159
intro 7160
imp 421 341
imp 302 7162
all 7163
+ 252 17
+ 7165 1
= 7166 5
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
imp 7173 89
imp 302 7174
imp 7175 89
imp 7176 89
all 7177
+ 569 112
+ 7179 1
= 7180 5
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 344 7185
imp 7186 89
imp 7187 89
imp 302 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
spec 354 113 1418
spec 7193 5 7194
imp 789 251
imp 989 7196
all 7197
all 7198
imp 7199 89
imp 1072 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 756 707
imp 740 7209
all 7210
all 7211
imp 7212 89
all 7213
= 8 252
imp 7215 89
all 7216
imp 7217 89
imp 7218 341
imp 302 7219
all 7220
= 3180 5
imp 7222 89
all 7223
imp 7224 89
imp 789 707
imp 989 7226
all 7227
all 7228
imp 7229 89
all 7230
imp 7231 89
imp 7225 7232
imp 7221 7233
imp 302 7234
= 3223 5
imp 7236 89
all 7237
imp 7238 89
imp 6467 707
imp 568 7240
all 7241
all 7242
imp 7243 89
all 7244
imp 7245 89
imp 7239 7246
imp 344 7247
imp 302 7248
all 7249
= 1717 578
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 575 7255
imp 7256 89
imp 7257 707
imp 568 7258
all 7259
all 7260
imp 7261 89
all 7262
imp 7263 89
imp 5238 7264
imp 344 7265
imp 302 7266
all 7267
all 7268
spec 720 127 1418
spec 7269 112 7270
spec 7250 17 7271
spec 7235 1 7272
mp 302 7273 1418
mp 7164 7274 1418
= 3148 7165
imp 7276 89
all 7277
imp 7278 89
= 3180 7179
imp 7280 89
all 7281
imp 7282 89
imp 7184 7225
imp 7283 7284
= 3223 17
imp 7286 89
all 7287
imp 7288 89
imp 108 7239
imp 7289 7290
all 7291
spec 125 127 1418
spec 7292 4310 7293
spec 7285 1 7294
= 4310 4310
spec 7277 5 1418
refl 4310
law 7298
mp 7296 7297 7299
intro 7300
mp 7279 7295 7301
mp 7170 7302 1418
mp 4915 7275 7303
= 1520 1176
imp 7305 89
all 7306
imp 7307 89
+ 1181 252
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 6467 251
imp 1171 7317
all 7318
all 7319
imp 7320 89
imp 7316 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
s 5635
= 619 7330
imp 7331 89
all 7332
imp 7333 89
* 1 7330
+ 7335 127
= 5 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7334 7341
imp 7342 89
= 127 6119
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 6117 7348
imp 7349 89
= 112 6119
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 6117 7355
imp 7356 89
imp 7350 7357
imp 989 7358
all 7359
all 7360
imp 7361 89
imp 7343 7362
imp 7363 89
imp 7364 89
all 7365
imp 7218 473
imp 302 7367
all 7368
= 8 569
imp 7370 89
all 7371
imp 7372 89
imp 7373 554
imp 302 7374
all 7375
* 846 127
s 7377
= 169 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 17
= 5 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
= 252 578
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 575 7396
imp 7397 89
imp 7398 592
imp 1171 7399
all 7400
all 7401
imp 7402 89
imp 7391 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 337 7408
imp 7376 7409
imp 550 7410
imp 337 425
imp 302 7412
all 7413
= 5 5352
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 5351 7419
imp 7420 89
= 569 749
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 746 7426
imp 7427 89
= 112 749
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 746 7433
imp 7434 89
imp 7428 7435
imp 568 7436
all 7437
all 7438
imp 7439 89
imp 7421 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 421 7445
imp 7414 7446
imp 417 7447
all 7448
spec 608 1 1418
spec 607 5 7450
spec 7449 112 7451
spec 7411 17 7452
mp 298 7453 1418
mp 7369 7454 1418
= 7180 17
imp 7456 89
all 7457
imp 7458 89
= 113 7179
imp 7460 89
all 7461
imp 7462 89
+ 576 127
= 128 7464
imp 7465 89
all 7466
imp 7467 89
+ 7464 1
= 7469 5
imp 7470 89
all 7471
imp 7472 89
imp 7473 692
imp 7468 7474
spec 4918 7165 4919
spec 7475 5 7476
+ 17 252
= 7478 7165
spec 7461 252 1418
spec 4259 252 4260
mp 7479 7480 7481
intro 7482
mp 7463 7477 7483
mp 7459 7484 1418
mp 117 7455 7485
= 1573 2673
imp 7487 89
all 7488
imp 7489 89
+ 2678 569
= 17 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7490 7496
imp 7497 89
imp 6490 251
imp 2668 7499
all 7500
all 7501
imp 7502 89
imp 7498 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
spec 7509 1 1418
imp 789 7357
imp 989 7513
all 7514
all 7515
imp 7516 89
imp 7343 7517
imp 7518 89
spec 7324 17 1418
mp 7343 1418 1418
= 252 6394
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 6392 7526
imp 7527 89
= 127 6394
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 6392 7533
imp 7534 89
imp 7528 7535
imp 5233 7536
= 252 749
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 746 7542
imp 7543 89
imp 7428 7544
imp 2668 7545
all 7546
spec 7547 5 1418
spec 7537 1 7548
mp 989 7549 1418
* 356 780
s 7551
= 7 7552
imp 7553 89
all 7554
imp 7555 89
* 1 7552
+ 7557 5
= 1662 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7556 7563
imp 7564 89
imp 7565 7528
imp 5233 7566
imp 6490 7428
imp 2668 7568
all 7569
spec 7570 5 1418
spec 7567 1 7571
mp 989 7572 1418
mp 789 7573 1418
mp 7350 7550 7574
intro 7575
intro 7576
gen 7577
gen 7578
mp 7516 7521 7579
intro 7580
mp 7519 7520 7581
intro 7582
mp 7326 7512 7583
intro 7584
intro 7585
mp 7361 1418 1418
intro 7587
intro 7588
mp 7363 1418 7589
intro 7590
dne 7591
mp 7361 7586 7592
intro 7593
intro 7521
intro 7595
mp 7363 1418 7596
intro 7597
dne 7598
mp 7343 7594 7599
intro 7600
mp 7364 7601 1418
mp 7511 1418 7602
intro 7603
gen 7604
mp 7366 7486 7605
intro 7606
dne 7607
mp 7329 1418 7608
intro 7609
gen 7610
mp 7214 7304 7611
intro 7612
dne 7613
intro 7614
mp 7170 1418 1418
intro 7616
intro 7617
mp 7172 1418 7618
intro 7619
dne 7620
mp 7170 7615 7621
intro 7622
mp 7164 1418 1418
intro 7624
intro 7625
mp 7172 1418 7626
intro 7627
dne 7628
mp 7164 7623 7629
intro 7630
mp 7173 1418 1418
intro 7632
intro 7633
mp 7175 1418 7634
intro 7635
dne 7636
mp 7173 7631 7637
intro 7638
mp 302 1418 1418
intro 7640
intro 7641
mp 7175 1418 7642
intro 7643
dne 7644
mp 302 7639 7645
intro 7646
mp 7176 7647 1418
mp 7208 1418 7648
intro 7649
gen 7650
mp 7178 7195 7651
intro 7652
dne 7653
gen 7654
gen 7655
gen 7656
gen 7657
mp 773 7161 7658
intro 7659
= 169 127
imp 7661 89
all 7662
imp 7663 89
imp 756 7357
imp 7664 7665
all 7666
all 7667
imp 7668 89
all 7669
imp 7670 89
imp 337 7671
all 7672
spec 7672 5 1418
mp 2633 7674 2737
intro 7675
= 169 618
imp 7677 89
all 7678
imp 7679 89
imp 7680 7665
all 7681
all 7682
imp 7683 89
all 7684
imp 7685 89
imp 480 7686
imp 7672 7687
all 7688
imp 236 708
all 7690
all 7691
imp 7692 89
all 7693
imp 7694 89
imp 1863 7695
ind 7672
= 0 244
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 242 7702
imp 7703 89
imp 6126 7704
imp 236 7705
all 7706
all 7707
spec 7693 0 1418
= 169 17
imp 7710 89
all 7711
imp 7712 89
spec 181 5 1418
= 722 0
imp 7715 89
all 7716
imp 7717 89
imp 97 1509
imp 7718 7719
spec 2516 0 2518
spec 7720 5 7721
mp 236 7722 1418
mp 1863 7723 1865
mp 7713 7714 7724
intro 7725
dne 7726
intro 7727
intro 7728
gen 7729
gen 7730
mp 7708 7709 7731
intro 7732
intro 7733
mp 7696 7697 7734
mp 337 1418 1418
imp 789 592
imp 1991 7737
all 7738
all 7739
imp 7740 89
all 7741
imp 7742 89
imp 6401 89
all 7744
imp 756 89
all 7746
imp 7747 89
= 780 244
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 242 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
all 7758
spec 393 252 1418
spec 7759 127 7760
spec 7748 5 7761
imp 6467 7435
imp 850 7763
all 7764
all 7765
imp 7766 89
all 7767
imp 7768 89
* 618 252
s 7770
= 169 7771
imp 7772 89
all 7773
imp 7774 89
* 1 7771
+ 7776 17
= 5 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7775 7782
imp 7783 89
imp 7544 7435
imp 740 7785
all 7786
all 7787
imp 7788 89
imp 7784 7789
imp 7790 89
imp 7791 89
all 7792
= 59 569
imp 7794 89
all 7795
imp 7796 89
imp 7218 7797
imp 302 7798
all 7799
* 620 569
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
= 569 782
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 779 7820
imp 7821 89
= 112 782
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 779 7827
imp 7828 89
imp 7822 7829
imp 989 7830
all 7831
all 7832
imp 7833 89
imp 7815 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7218 7839
imp 7800 7840
imp 1227 7841
= 59 576
imp 7843 89
all 7844
imp 7845 89
imp 337 7846
imp 302 7847
all 7848
= 5 6988
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 6987 7854
imp 7855 89
= 576 6460
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 6458 7861
imp 7862 89
= 112 6460
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 6458 7868
imp 7869 89
imp 7863 7870
imp 568 7871
all 7872
all 7873
imp 7874 89
imp 7856 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7373 7880
imp 7849 7881
imp 2796 7882
all 7883
= 747 578
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 575 7889
imp 7890 89
imp 7891 592
imp 568 7892
all 7893
all 7894
imp 7895 89
imp 564 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 337 7901
imp 557 7902
imp 550 7903
all 7904
all 7905
spec 608 5 1418
spec 7906 112 7907
spec 7884 17 7908
spec 7842 1 7909
mp 417 7910 1418
= 8 576
imp 7912 89
all 7913
imp 7914 89
imp 7915 7797
imp 302 7916
spec 7917 1 1418
mp 302 7918 1418
= 128 569
imp 7920 89
all 7921
imp 7922 89
= 25 252
imp 7924 89
all 7925
imp 7926 89
imp 4915 108
imp 7927 7928
spec 125 1 1418
spec 124 112 7930
spec 7929 252 7931
mp 421 7932 1418
mp 7923 7933 1418
mp 7373 7919 7934
intro 7935
intro 7936
gen 7937
mp 428 7911 7938
= 3223 127
imp 7940 89
all 7941
imp 7942 89
imp 5238 108
imp 6607 7944
spec 124 569 7930
spec 7945 112 7946
* 618 576
s 7948
= 7 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 5
= 747 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
= 8 747
imp 7963 89
all 7964
imp 7965 89
imp 7962 7966
= 8 780
imp 7968 89
all 7969
imp 7970 89
imp 789 7971
all 7972
= 8 1662
imp 7974 89
all 7975
imp 7976 89
imp 6976 7977
all 7978
all 7979
spec 613 569 1418
spec 7980 252 7981
spec 7973 17 7982
spec 7967 1 7983
mp 6401 7984 1418
mp 7915 7947 7985
mp 7943 7986 1418
mp 421 7939 7987
imp 6490 7829
imp 2200 7989
all 7990
all 7991
imp 7992 89
all 7993
imp 7994 89
spec 7993 1 1418
= 5 252
imp 7997 89
= 722 576
imp 7999 89
all 8000
imp 8001 89
= 569 7089
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 7088 8007
imp 8008 89
= 127 7089
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 7088 8014
imp 8015 89
imp 8009 8016
imp 8002 8017
= 252 6460
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 6458 8023
imp 8024 89
imp 7863 8025
imp 1171 8026
all 8027
spec 8028 5 1418
spec 8018 1 8029
mp 740 8030 1418
* 356 1662
s 8032
= 7 8033
imp 8034 89
all 8035
imp 8036 89
* 1 8033
+ 8038 5
= 1717 8039
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 8037 8044
imp 8045 89
imp 8046 8009
imp 8002 8047
imp 6514 7863
imp 1171 8049
all 8050
spec 8051 5 1418
spec 8048 1 8052
mp 740 8053 1418
mp 6467 8054 1418
mp 7544 8031 8055
intro 8056
= 25 569
imp 8058 89
all 8059
imp 8060 89
spec 6610 252 6611
spec 6617 252 6618
mp 850 8063 1418
mp 8061 8062 8064
mp 7998 8065 1418
mp 740 8057 8066
mp 7435 1418 8067
intro 8068
* 6 747
s 8070
= 169 8071
imp 8072 89
all 8073
imp 8074 89
* 1 8071
+ 8076 17
= 127 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8075 8082
imp 8083 89
subst 1815 5 252 1418 4148
* 846 780
s 8086
= 7 8087
imp 8088 89
all 8089
imp 8090 89
* 1 8087
+ 8092 5
= 1662 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8091 8098
imp 8099 89
* 2196 747
s 8101
= 7 8102
imp 8103 89
all 8104
imp 8105 89
* 1 8102
+ 8107 5
= 127 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8106 8113
imp 8114 89
= 619 8087
imp 8116 89
all 8117
imp 8118 89
+ 8092 127
= 1662 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8119 8125
imp 8126 89
* 2196 1662
s 8128
= 1520 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 252
= 1717 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
= 7 8129
imp 8143 89
all 8144
imp 8145 89
+ 8134 5
= 1717 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8146 8152
imp 8153 89
imp 8154 4773
imp 8142 8155
* 2754 1717
s 8157
= 169 8158
imp 8159 89
all 8160
imp 8161 89
* 1 8158
+ 8163 17
= 2935 8164
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 8162 8169
imp 8170 89
= 7 8158
imp 8172 89
all 8173
imp 8174 89
+ 8163 5
= 2935 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8175 8181
imp 8182 89
imp 8183 104
imp 8171 8184
all 8185
* 356 2935
s 8187
= 169 8188
imp 8189 89
all 8190
imp 8191 89
* 1 8188
+ 8193 17
= 3007 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8192 8199
imp 8200 89
= 7 8188
imp 8202 89
all 8203
imp 8204 89
+ 8193 5
= 3007 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 104
imp 8201 8214
all 8215
all 8216
= 3472 519
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 517 8222
imp 8223 89
= 3472 674
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 673 8229
imp 8230 89
imp 8231 104
imp 8224 8232
all 8233
all 8234
all 8235
spec 687 780 1418
spec 8236 747 8237
spec 8217 252 8238
spec 8186 112 8239
spec 8156 1 8240
mp 8127 8241 1418
mp 8100 8242 1418
subst 8115 112 1 8243 1418
intro 8244
* 6 1662
s 8246
= 169 8247
imp 8248 89
all 8249
imp 8250 89
* 1 8247
+ 8252 17
= 1717 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8251 8258
imp 8259 89
= 1 569
refl 252
law 8262
subst 8261 252 5 8085 8263
subst 8260 5 252 8264 1418
mp 8100 8245 8265
subst 8084 252 5 8085 8266
mp 7435 1418 8267
intro 8268
mp 7998 8069 8269
intro 8270
dne 8271
intro 8272
intro 8273
gen 8274
gen 8275
mp 7766 7996 8276
intro 8277
intro 8278
mp 7788 1418 1418
intro 8280
intro 8281
mp 7790 1418 8282
intro 8283
dne 8284
mp 7788 8279 8285
intro 8286
mp 7784 1418 1418
intro 8288
intro 8289
mp 7790 1418 8290
intro 8291
dne 8292
mp 7784 8287 8293
intro 8294
mp 7791 8295 1418
mp 7995 1418 8296
intro 8297
gen 8298
mp 7793 7988 8299
intro 8300
dne 8301
mp 7769 1418 8302
intro 8303
gen 8304
mp 7745 7762 8305
intro 8306
dne 8307
mp 7743 1418 8308
intro 8309
gen 8310
mp 7670 7736 8311
intro 8312
dne 8313
intro 8314
= 25 168
imp 8316 89
all 8317
imp 8318 89
imp 186 108
imp 8319 8320
spec 124 193 7930
spec 8321 17 8322
spec 102 1 1418
mp 102 8323 8324
mp 480 8325 1418
mp 337 8315 8326
intro 8327
intro 8328
gen 8329
mp 7689 7735 8330
mp 7673 7676 8331
intro 8332
intro 8333
intro 8334
gen 8335
gen 8336
gen 8337
gen 8338
mp 721 7660 8339
intro 8340
+ 527 5
= 8342 252
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 673 8347
imp 8348 89
+ 527 17
= 8350 252
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
imp 517 8355
imp 8356 89
= 722 7771
imp 8358 89
all 8359
imp 8360 89
* 7771 1
+ 8362 112
= 8363 569
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
= 7 7771
imp 8371 89
all 8372
imp 8373 89
+ 8362 5
= 8375 569
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8374 8380
imp 8381 89
imp 8382 1483
imp 8370 8383
* 7802 1
+ 8385 17
= 8386 576
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 7806 8391
imp 8392 89
= 7 7802
imp 8394 89
all 8395
imp 8396 89
+ 8385 5
= 8398 576
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8397 8403
imp 8404 89
imp 8405 104
imp 8393 8406
all 8407
= 644 747
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 643 8413
imp 8414 89
= 362 747
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 360 8420
imp 8421 89
imp 8422 104
imp 8415 8423
all 8424
all 8425
spec 663 127 1418
spec 8426 237 8427
spec 8408 5 8428
spec 8384 1 8429
+ 7776 5
= 569 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8374 8436
imp 8437 89
imp 8438 8382
* 571 1
+ 8440 5
= 8441 576
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 575 8446
imp 8447 89
imp 585 8448
all 8449
= 747 244
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 242 8455
imp 8456 89
= 376 747
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 242 8462
imp 8463 89
imp 8457 8464
all 8465
all 8466
spec 668 127 1418
spec 8467 112 8468
spec 8450 17 8469
spec 8439 5 8470
mp 526 8471 1418
mp 8357 8430 8472
spec 8439 1 8470
mp 681 8474 1418
mp 8349 8473 8475
intro 8476
intro 8477
gen 8478
gen 8479
gen 8480
gen 8481
gen 8482
mp 688 8341 8483
intro 8484
mp 242 1418 1418
intro 8486
intro 8487
mp 250 1418 8488
intro 8489
dne 8490
mp 242 1418 8491
mp 248 1418 1418
intro 8493
intro 8494
mp 250 1418 8495
intro 8496
dne 8497
spec 8352 1 1418
* 485 5
+ 8500 17
= 8501 1
= 1 252
refl 127
law 8504
subst 8503 127 244 1418 8505
= 8501 42
= 527 518
spec 66 238 1418
spec 8508 1 8509
refl 376
law 8511
subst 8507 375 243 8510 8512
subst 8502 244 127 8506 8513
mp 377 8499 8514
intro 8515
mp 8354 1418 8516
intro 8517
gen 8518
mp 247 8498 8519
intro 8520
dne 8521
mp 380 8492 8522
intro 8523
intro 8524
gen 8525
gen 8526
gen 8527
gen 8528
mp 669 8485 8529
intro 8530
imp 630 89
all 8532
+ 625 17
= 626 8534
= 5878 4258
= 127 112
imp 8536 8537
= 4238 13
= 252 5
imp 8539 8540
all 8541
spec 46 112 1418
spec 8542 17 8543
spec 8538 625 8544
+ 5047 127
= 8546 1
= 569 1
* 620 1
+ 8549 112
+ 5047 112
= 8550 8551
spec 1485 1 1486
= 722 620
imp 8554 89
all 8555
imp 8556 89
= 619 846
imp 8558 89
all 8559
imp 8560 89
+ 1009 112
= 8562 569
+ 8549 127
= 8564 569
imp 8565 204
imp 8563 8566
imp 8561 8567
= 1520 2196
imp 8569 89
all 8570
imp 8571 89
+ 1175 127
= 8573 576
* 846 1
+ 8575 252
= 8576 576
imp 8577 204
imp 8574 8578
imp 8572 8579
all 8580
= 1573 2754
imp 8582 89
all 8583
imp 8584 89
+ 2672 252
= 8586 747
* 2196 1
+ 8588 17
= 8589 747
imp 8590 204
imp 8587 8591
imp 8585 8592
all 8593
all 8594
= 619 2801
imp 8596 89
all 8597
imp 8598 89
+ 3192 112
= 8600 780
* 2754 1
+ 8602 17
= 8603 780
imp 8604 204
imp 8601 8605
imp 8599 8606
all 8607
all 8608
all 8609
= 626 1662
= 629 1662
imp 8612 204
imp 8611 8613
imp 624 8614
all 8615
all 8616
all 8617
all 8618
spec 638 252 1418
spec 8619 127 8620
spec 8610 17 8621
spec 8595 112 8622
spec 8581 1 8623
spec 8568 5 8624
mp 8557 8625 1418
mp 630 8626 1418
mp 627 8627 1418
mp 108 8553 8628
= 1520 846
imp 8630 89
all 8631
imp 8632 89
= 8546 569
= 8550 569
imp 8635 337
imp 8634 8636
imp 8633 8637
= 1573 2196
imp 8639 89
all 8640
imp 8641 89
+ 1175 252
= 8643 576
+ 8575 127
= 8645 576
imp 8646 204
imp 8644 8647
imp 8642 8648
all 8649
= 2925 2754
imp 8651 89
all 8652
imp 8653 89
+ 2672 569
= 8655 747
imp 8656 8591
imp 8654 8657
all 8658
all 8659
spec 8610 112 8621
spec 8660 17 8661
spec 8650 5 8662
spec 8638 1 8663
mp 624 8664 1418
mp 627 8665 1418
mp 630 8666 1418
mp 204 8629 8667
subst 1815 5 1 8668 4148
subst 1400 1 5 8669 3292
refl 8534
law 8671
subst 8552 5 1 8670 8672
= 1 8562
refl 629
law 8675
subst 8674 629 252 1418 8676
subst 8548 629 8534 8673 8677
subst 8547 252 8534 8678 1418
mp 8535 8545 8679
mp 4772 1418 8680
intro 8681
gen 8682
mp 8533 1418 8683
intro 8684
dne 8685
mp 37 1418 8686
intro 8687
gen 8688
mp 647 1418 8689
intro 8690
dne 8691
intro 8692
mp 655 1418 1418
intro 8694
intro 8695
mp 657 1418 8696
intro 8697
dne 8698
mp 655 8693 8699
intro 8700
mp 360 1418 1418
intro 8702
intro 8703
mp 657 1418 8704
intro 8705
dne 8706
mp 360 8701 8707
intro 8708
mp 658 8709 1418
intro 8710
mp 648 1418 1418
intro 8712
intro 8713
mp 650 1418 8714
intro 8715
dne 8716
mp 648 8711 8717
intro 8718
mp 643 1418 1418
intro 8720
intro 8721
mp 650 1418 8722
intro 8723
dne 8724
mp 643 8719 8725
intro 8726
mp 651 8727 1418
intro 8728
intro 8729
gen 8730
gen 8731
gen 8732
gen 8733
mp 664 8531 8734
intro 8735
s 8546
+ 8737 1
= 8738 8546
imp 8739 89
all 8740
imp 8741 89
spec 181 626 1418
+ 8562 1
= 8744 8546
imp 8745 89
all 8746
imp 8747 89
= 8738 8562
imp 8749 89
all 8750
imp 8751 89
+ 5397 252
s 8753
+ 8754 1
+ 5922 127
= 8755 8756
imp 8757 89
all 8758
imp 8759 89
+ 8756 1
= 8761 5
imp 8762 89
all 8763
imp 8764 89
= 8755 5
imp 8766 89
all 8767
imp 8768 89
imp 8765 8769
imp 8760 8770
* 2196 127
+ 8772 569
s 8773
+ 8774 1
= 8775 17
imp 8776 89
all 8777
imp 8778 89
= 8775 5
imp 8780 89
all 8781
imp 8782 89
imp 108 8783
imp 8779 8784
all 8785
s 626
spec 125 8787 1418
spec 8786 629 8788
spec 8771 626 8789
+ 5047 620
+ 8791 1
= 8792 8562
imp 8793 89
all 8794
imp 8795 89
= 8738 8791
imp 8797 89
all 8798
imp 8799 89
+ 5397 846
= 8755 8801
imp 8802 89
all 8803
imp 8804 89
+ 8801 1
= 8806 5
imp 8807 89
all 8808
imp 8809 89
imp 8810 8769
imp 8805 8811
+ 625 618
spec 8786 8813 8788
spec 8812 629 8814
+ 5047 618
+ 8816 1
= 8817 8791
imp 8818 89
all 8819
imp 8820 89
= 8738 8816
imp 8822 89
all 8823
imp 8824 89
+ 5397 620
= 8755 8826
imp 8827 89
all 8828
imp 8829 89
+ 8826 1
= 8831 5
imp 8832 89
all 8833
imp 8834 89
imp 8835 8769
imp 8830 8836
+ 625 356
spec 8786 8838 8788
spec 8837 8813 8839
= 8787 8838
= 8737 1
imp 8842 8769
spec 110 8787 1418
spec 8843 8838 8844
= 1 8816
addS 625 112
law 8847
refl 8838
law 8849
subst 8846 8838 8787 8848 8850
mp 8841 8845 8851
mp 8825 8840 8852
+ 5047 1
= 8854 5047
imp 8855 89
all 8856
imp 8857 89
+ 5397 1
= 8859 5397
imp 8860 89
all 8861
imp 8862 89
+ 5397 5
= 8831 8864
imp 8865 89
all 8866
imp 8867 89
imp 1528 8868
imp 8863 8869
+ 8772 1
= 8871 8772
imp 8872 89
all 8873
imp 8874 89
+ 8772 17
+ 8876 1
+ 8772 5
= 8877 8878
imp 8879 89
all 8880
imp 8881 89
imp 108 8882
imp 8875 8883
all 8884
+ 6789 1
= 8886 112
imp 8887 89
all 8888
imp 8889 89
+ 6789 17
+ 8891 1
= 8892 135
imp 8893 89
all 8894
imp 8895 89
imp 108 8896
imp 8890 8897
all 8898
all 8899
spec 144 625 1418
spec 8900 625 8901
spec 8885 356 8902
spec 8870 618 8903
spec 92 625 1418
mp 8858 8904 8905
mp 624 8906 1418
mp 8821 8853 8907
mp 8800 8815 8908
+ 1009 1
= 8910 8562
imp 8911 89
all 8912
imp 8913 89
= 8792 1009
imp 8915 89
all 8916
imp 8917 89
= 8806 5922
imp 8919 89
all 8920
imp 8921 89
= 5923 5
imp 8923 89
all 8924
imp 8925 89
imp 8926 8810
imp 8922 8927
+ 8772 2196
+ 8929 1
= 8930 17
imp 8931 89
all 8932
imp 8933 89
= 8930 5
imp 8935 89
all 8936
imp 8937 89
imp 108 8938
imp 8934 8939
all 8940
spec 125 8813 1418
spec 8941 628 8942
spec 8928 629 8943
* 620 168
+ 8945 1
= 8946 1009
imp 8947 89
all 8948
imp 8949 89
= 8792 8945
imp 8951 89
all 8952
imp 8953 89
* 846 356
= 8806 8955
imp 8956 89
all 8957
imp 8958 89
+ 8955 1
= 8960 5
imp 8961 89
all 8962
imp 8963 89
imp 8964 8810
imp 8959 8965
* 618 6
spec 8941 8967 8942
spec 8966 628 8968
= 8813 8967
= 8791 1
imp 8971 8810
spec 110 8813 1418
spec 8972 8967 8973
= 1 8945
mulS 618 5
law 8976
refl 8967
law 8978
subst 8975 8967 8813 8977 8979
mp 8970 8974 8980
mp 8954 8969 8981
= 8960 1175
imp 8983 89
all 8984
imp 8985 89
imp 1509 8986
imp 5396 8987
= 2925 2196
imp 8989 89
all 8990
imp 8991 89
= 5932 2672
imp 8993 89
all 8994
imp 8995 89
imp 108 8996
imp 8992 8997
all 8998
= 6688 112
imp 9000 89
all 9001
imp 9002 89
* 2754 17
+ 9004 1
= 9005 148
imp 9006 89
all 9007
imp 9008 89
imp 108 9009
imp 9003 9010
all 9011
all 9012
spec 157 618 1418
spec 9013 618 9014
spec 8999 6 9015
spec 8988 1 9016
mp 5392 9017 5430
mp 186 9018 1418
mp 8950 8982 9019
mp 8918 8944 9020
= 629 629
spec 8912 17 1418
mp 9022 9023 8676
intro 9024
mp 8914 9021 9025
mp 8796 8909 9026
mp 8752 8790 9027
= 629 626
= 8562 1
imp 9030 8765
spec 110 629 1418
spec 9031 626 9032
= 1 8546
refl 626
law 9035
subst 9034 626 252 1418 9036
subst 9030 252 626 9037 1418
mp 9029 9033 9038
mp 8748 9028 9039
mp 8742 8743 9040
intro 9041
mp 186 9042 5960
intro 9043
dne 9044
intro 9045
intro 9046
intro 9047
gen 9048
gen 9049
gen 9050
gen 9051
gen 9052
gen 9053
mp 639 8736 9054
intro 9055
imp 1400 89
spec 210 1 1418
spec 209 5 9058
imp 345 337
spec 206 5 1418
spec 9060 1 9061
mp 200 9062 1418
mp 204 9059 9063
imp 1483 121
spec 110 5 1418
spec 9065 1 9066
subst 1400 1 5 1418 3292
mp 104 9067 9068
mp 108 1418 9069
intro 9070
mp 9057 9064 9071
intro 9072
gen 9073
gen 9074
mp 617 9056 9075
intro 9076
+ 5 243
= 9078 127
spec 7925 243 1418
* 5 485
+ 17 9081
= 9082 1
spec 2556 243 2557
subst 9083 244 127 8506 9084
mp 9079 9080 9085
intro 9086
mp 7927 1418 9087
intro 9088
gen 9089
mp 247 8498 9090
intro 9091
dne 9092
intro 9093
gen 9094
gen 9095
gen 9096
gen 9097
mp 614 9077 9098
intro 9099
= 7 127
imp 9101 89
all 9102
imp 9103 89
* 6 252
s 9105
* 9106 1
* 7771 17
s 9108
= 9107 9109
imp 9110 89
all 9111
imp 9112 89
imp 9104 9113
all 9114
imp 9115 89
all 9116
imp 204 425
imp 302 9118
all 9119
* 6 569
s 9121
* 9122 1
* 6388 17
s 9124
= 9123 9125
imp 9126 89
all 9127
imp 9128 89
imp 480 9129
all 9130
imp 9131 89
all 9132
imp 9133 89
imp 9120 9134
imp 417 9135
spec 499 17 1418
spec 9136 5 9137
mp 550 9138 1418
mp 557 9139 1418
+ 7776 112
= 5 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 8361 9146
imp 9147 89
imp 756 7435
imp 740 9149
all 9150
all 9151
imp 9152 89
imp 9148 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
s 8500
* 484 252
+ 9160 17
* 9159 9161
+ 252 9162
= 9163 519
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 517 9168
imp 9169 89
* 7802 112
s 9171
* 7801 576
+ 9173 127
* 9172 9174
+ 576 9175
= 9176 578
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 575 9181
imp 9182 89
imp 585 9183
imp 568 9184
all 9185
all 9186
imp 9187 89
imp 9170 9188
imp 9189 89
s 375
* 237 127
+ 9192 5
* 9191 9193
+ 127 9194
spec 9156 9195 1418
= 25 484
imp 9197 89
all 9198
imp 9199 89
imp 121 6616
spec 175 5 1418
spec 9201 237 9202
= 128 484
imp 9204 89
all 9205
imp 9206 89
= 25 127
imp 9208 89
all 9209
imp 9210 89
= 113 252
imp 9212 89
all 9213
imp 9214 89
imp 4915 121
imp 9215 9216
= 128 17
imp 9218 89
all 9219
imp 9220 89
imp 108 692
imp 9221 9222
all 9223
spec 125 5 1418
spec 9224 112 9225
spec 9217 237 9226
mp 9211 9227 1418
+ 2612 1
= 9229 484
imp 9230 89
all 9231
imp 9232 89
= 128 2612
imp 9234 89
all 9235
imp 9236 89
* 51 252
= 3148 9238
imp 9239 89
all 9240
imp 9241 89
+ 9238 1
= 9243 5
imp 9244 89
all 9245
imp 9246 89
imp 9247 4915
imp 9242 9248
= 3180 17
imp 9250 89
all 9251
imp 9252 89
imp 108 7225
imp 9253 9254
all 9255
spec 125 112 1418
spec 9256 2532 9257
spec 9249 237 9258
= 112 2532
imp 4773 4915
spec 110 112 1418
spec 9261 2532 9262
= 1 2612
spec 56 112 1418
refl 2532
law 9266
subst 9264 2532 112 9265 9267
mp 9260 9263 9268
mp 9237 9259 9269
= 128 127
imp 9271 89
all 9272
imp 9273 89
= 289 356
imp 9275 89
all 9276
imp 9277 89
= 289 618
imp 9279 89
all 9280
imp 9281 89
= 9243 625
imp 9283 89
all 9284
imp 9285 89
imp 4915 9286
imp 9282 9287
= 289 620
imp 9289 89
all 9290
imp 9291 89
+ 2521 1
= 9293 1009
imp 9294 89
all 9295
imp 9296 89
imp 108 9297
imp 9292 9298
all 9299
= 9293 148
imp 9301 89
all 9302
imp 9303 89
imp 108 9304
imp 550 9305
all 9306
all 9307
spec 157 51 1418
spec 9308 168 9309
spec 9300 112 9310
spec 9288 112 9311
spec 293 17 1418
mp 9278 9312 9313
spec 92 112 1418
mp 9274 9314 9315
mp 9233 9270 9316
mp 9207 9228 9317
mp 9200 9203 9318
mp 517 1418 9319
* 1 9193
+ 9321 127
* 9322 238
+ 9323 5
= 9195 9324
spec 9165 9322 1418
s 527
* 9327 9161
+ 252 9328
* 1 9161
+ 9330 252
* 9331 485
+ 9332 17
= 9329 9333
s 8362
* 7770 569
+ 9336 5
* 9335 9337
+ 569 9338
* 1 9337
+ 9340 569
* 9341 7771
+ 9342 5
= 9339 9343
all 9344
s 8385
* 7801 17
+ 9347 5
* 9346 9348
+ 17 9349
* 1 9348
+ 9351 17
* 9352 7802
+ 9353 5
= 9350 9354
all 9355
all 9356
spec 512 237 1418
spec 9357 127 9358
spec 9345 5 9359
spec 9334 1 9360
mp 9325 9326 9361
intro 9362
mp 9167 9320 9363
intro 9364
mp 9170 1418 9365
= 8440 9175
imp 9367 89
all 9368
imp 9369 89
* 6951 1
= 9371 5
imp 9372 89
all 9373
imp 9374 89
+ 747 5
= 9376 6988
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 6987 9381
imp 9382 89
imp 9375 9383
imp 6995 9384
+ 9336 112
* 9109 9386
= 169 6997
imp 9388 89
all 9389
imp 9390 89
+ 7002 17
= 780 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 9391 9397
imp 9398 89
* 6997 1
= 9400 5
imp 9401 89
all 9402
imp 9403 89
+ 780 5
= 9405 9392
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9391 9410
imp 9411 89
imp 9404 9412
imp 9399 9413
all 9414
= 169 7552
imp 9416 89
all 9417
imp 9418 89
+ 7557 17
= 1662 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9419 9425
imp 9426 89
* 7552 1
= 9428 5
imp 9429 89
all 9430
imp 9431 89
+ 1662 5
= 9433 9420
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9419 9438
imp 9439 89
imp 9432 9440
imp 9427 9441
all 9442
all 9443
= 1717 519
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 517 9449
imp 9450 89
+ 1717 5
= 9452 519
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 517 9457
imp 9458 89
imp 531 9459
imp 9451 9460
all 9461
all 9462
all 9463
spec 545 569 1418
spec 9464 252 9465
spec 9444 5 9466
spec 9415 1 9467
spec 9385 9387 9468
mp 585 9469 1418
= 8440 9172
imp 9471 89
all 9472
imp 9473 89
* 846 576
s 9475
* 9476 127
s 9477
= 9371 9478
imp 9479 89
all 9480
imp 9481 89
* 9478 5
= 9371 9483
imp 9484 89
all 9485
imp 9486 89
imp 9482 9487
= 9400 17
imp 9489 89
all 9490
imp 9491 89
= 9400 69
imp 9493 89
all 9494
imp 9495 89
imp 9492 9496
all 9497
spec 322 9106 1418
spec 9498 9109 9499
spec 9488 9386 9500
= 7 569
imp 9502 89
all 9503
imp 9504 89
* 6 576
s 9506
* 9507 1
= 9508 9478
imp 9509 89
all 9510
imp 9511 89
imp 9505 9512
spec 9513 5 1418
mp 568 9514 1418
mp 9474 9501 9515
mp 9370 9470 9516
intro 9517
intro 9518
gen 9519
gen 9520
mp 9187 9366 9521
intro 9522
mp 9190 9196 9523
intro 9524
mp 9158 1418 9525
intro 9526
gen 9527
mp 9117 9140 9528
intro 9529
dne 9530
intro 9531
intro 9532
intro 9533
gen 9534
gen 9535
gen 9536
gen 9537
mp 609 9100 9538
intro 9539
mp 517 1418 1418
intro 9541
intro 9542
mp 525 1418 9543
intro 9544
dne 9545
mp 517 1418 9546
mp 523 1418 1418
intro 9548
intro 9549
mp 525 1418 9550
intro 9551
dne 9552
+ 569 17
= 9554 9141
imp 9555 89
all 9556
imp 9557 89
= 8362 17
imp 9559 89
all 9560
+ 576 112
+ 7807 127
= 9562 9563
imp 9564 89
all 9565
imp 9566 89
* 8 7771
+ 9568 112
= 9554 9569
spec 9565 8 1418
* 18 7802
+ 9572 127
= 4258 9573
* 5 7771
+ 9575 112
= 1 576
refl 569
law 9578
subst 9577 569 9576 1418 9579
* 17 7802
+ 9581 127
+ 9582 1
= 9583 9573
* 7802 5
= 1 9585
refl 8362
law 9587
subst 9586 8362 17 1418 9588
subst 1818 17 8362 9589 1880
+ 9582 9585
= 9591 1
* 127 252
* 1 9593
* 5 9593
+ 253 112
+ 9595 9596
+ 5 9597
+ 2746 9598
+ 9594 9599
+ 1 9600
= 1 9573
= 9573 1
+ 9595 253
+ 5 9604
+ 2746 9605
+ 9594 9606
+ 1 9607
+ 9608 112
* 252 569
* 5 9610
* 17 9610
+ 9612 4774
+ 17 9613
+ 915 9614
+ 9611 9615
+ 5 9616
+ 9617 127
= 9618 1
+ 9607 112
+ 1 9620
+ 9616 127
+ 5 9622
= 9623 8
= 9622 1
+ 9606 112
+ 9594 9626
+ 9615 127
+ 9611 9628
+ 9611 1
= 9629 9630
= 9628 1
+ 9605 112
+ 2746 9633
+ 9614 127
+ 915 9635
+ 915 1
= 9636 9637
= 9635 1
+ 9604 112
+ 5 9640
+ 9613 127
+ 17 9642
= 9643 25
+ 9613 1
+ 4774 1
+ 9612 9646
= 9645 9647
* 569 576
* 112 9649
+ 9650 5
+ 9651 1
+ 9650 8
= 9652 9653
all 9654
spec 23 9595 1418
spec 9655 253 9656
spec 9648 112 9657
refl 9641
law 9659
subst 9644 9640 9597 9658 9660
+ 9614 1
+ 17 9645
= 9662 9663
+ 112 8
= 159 9665
all 9666
spec 23 5 1418
spec 9667 9604 9668
spec 9664 112 9669
subst 9639 9641 9598 9661 9670
refl 9634
law 9672
subst 9638 9633 9598 9671 9673
+ 9615 1
+ 915 9662
= 9675 9676
* 17 576
+ 9678 5
+ 9679 1
+ 9678 8
= 9680 9681
all 9682
spec 23 2746 1418
spec 9683 9605 9684
spec 9677 112 9685
subst 9632 9634 9599 9674 9686
refl 9627
law 9688
subst 9631 9626 9599 9687 9689
+ 9616 1
+ 9611 9675
= 9691 9692
* 17 9649
+ 9694 5
+ 9695 1
+ 9694 8
= 9696 9697
all 9698
spec 23 9594 1418
spec 9699 9606 9700
spec 9693 112 9701
subst 9625 9627 9600 9690 9702
refl 9621
law 9704
subst 9624 9620 9600 9703 9705
+ 9617 1
+ 5 9691
= 9707 9708
spec 23 1 1418
spec 22 9607 9710
spec 9709 112 9711
subst 9619 9621 9601 9706 9712
= 9573 5878
= 9572 1
+ 9593 252
+ 51 9716
* 13 9717
+ 5 17
+ 9610 569
+ 51 9720
* 9719 9721
= 9722 1
+ 9594 2746
+ 1 9724
+ 9725 9605
+ 9611 915
+ 5 9727
+ 9728 9614
= 9729 1
+ 9724 9605
+ 1 9731
+ 9727 9614
+ 5 9733
= 9734 8
+ 9727 1
+ 9611 9637
= 9736 9737
spec 9699 2746 9700
spec 9738 9605 9739
refl 9732
law 9741
subst 9735 9731 9607 9740 9742
+ 9728 1
+ 5 9736
= 9744 9745
spec 22 9724 9710
spec 9746 9605 9747
subst 9730 9732 9608 9743 9748
* 1 9717
* 5 9717
+ 9750 9751
* 5 9721
* 17 9721
+ 9753 9754
= 9755 1
+ 9725 9751
+ 9728 9754
= 9758 9744
= 9754 1
* 5 9716
+ 1301 9761
* 17 51
* 17 9720
+ 9763 9764
= 9765 1
+ 5 9761
+ 17 9764
= 9768 25
+ 9610 1
* 17 9770
+ 9612 70
= 9771 9772
* 112 8
+ 148 311
= 9774 9775
all 9776
spec 74 5 1418
spec 9777 9593 9778
spec 9773 252 9779
refl 9767
law 9781
subst 9769 9761 9604 9780 9782
+ 1 9764
= 9765 9784
refl 9762
law 9786
subst 9785 1301 5 3983 9787
subst 9766 9767 9605 9783 9788
* 17 289
+ 9763 70
= 9790 9791
spec 9777 51 9778
spec 9792 9716 9793
subst 9760 9762 9605 9789 9794
refl 9757
law 9796
subst 9759 9751 9605 9795 9797
+ 1 9754
= 9755 9799
= 9753 1
* 1 9716
+ 52 9802
* 5 9720
+ 1301 9804
= 9805 1
+ 1 9802
+ 5 9804
= 9808 8
* 5 9770
+ 9611 59
= 9810 9811
spec 74 1 1418
spec 73 9593 9813
spec 9812 252 9814
refl 9807
law 9816
subst 9809 9802 9724 9815 9817
+ 1 9804
= 9805 9819
spec 53 1 1418
refl 9803
law 9822
subst 9820 52 1 9821 9823
subst 9806 9807 9725 9818 9824
* 5 289
+ 1301 59
= 9826 9827
spec 73 51 9813
spec 9828 9716 9829
subst 9801 9803 9725 9825 9830
refl 9752
law 9832
subst 9800 9750 9725 9831 9833
subst 9756 9757 9726 9798 9834
* 9719 1
+ 59 70
= 9836 9837
spec 80 1 1418
spec 79 5 9839
spec 9838 9717 9840
subst 9723 9752 9726 9835 9841
subst 9723 9726 9608 9749 9842
* 13 7771
* 9719 7802
= 9845 9836
= 7802 1
+ 9716 51
+ 9720 51
= 9849 1
+ 51 252
+ 9593 9851
+ 9610 289
+ 51 9770
= 9853 9854
+ 9649 8
+ 9649 1
+ 5 9857
= 9856 9858
all 9859
spec 34 9593 1418
spec 9860 51 9861
spec 9855 252 9862
+ 9593 4300
+ 569 51
+ 9610 9865
= 9866 9770
+ 1 569
= 3180 9868
spec 15 252 1418
spec 9869 51 9870
refl 9864
law 9872
subst 9867 4300 9851 9871 9873
+ 9720 1
+ 9610 3180
= 9875 9876
+ 9649 5
+ 9878 1
= 9879 9856
all 9880
spec 23 9593 1418
spec 9881 252 9882
spec 9877 51 9883
subst 9850 9864 9852 9874 9884
subst 9850 9852 9717 9863 9885
s 9716
= 1 9849
+ 9716 0
s 9889
+ 9720 0
s 9891
= 9892 193
add0 9716
law 9894
refl 9890
law 9896
subst 9893 9889 9716 9895 9897
addS 9716 0
law 9899
subst 9850 9890 9887 9898 9900
refl 9848
law 9902
subst 9888 9848 9887 9901 9903
= 7802 193
= 7801 1
* 4286 252
* 9851 569
= 9908 1
+ 252 9593
spec 9869 9593 9870
+ 9238 9593
* 51 569
+ 9913 9610
+ 1 9610
= 9914 9915
spec 56 252 1418
refl 9912
law 9918
subst 9916 9238 252 9917 9919
* 9851 1
+ 55 2745
= 9921 9922
spec 5870 127 5871
spec 9923 252 9924
subst 9909 9912 9910 9920 9925
subst 9909 9910 9716 9911 9926
= 7801 4031
= 620 1
= 1 4300
= 4300 1
= 3894 193
add0 127
law 9933
refl 5885
law 9935
subst 9932 5884 127 9934 9936
addS 127 0
law 9938
subst 9931 5885 618 9937 9939
refl 4298
law 9941
subst 9930 4298 618 9940 9942
subst 9929 4298 4286 4303 9943
refl 7770
law 9945
subst 9928 618 4286 9944 9946
subst 9906 9907 9716 9927 9947
refl 7771
law 9949
subst 9905 7770 9716 9948 9950
subst 9847 9887 9848 9904 9951
subst 9847 9848 9717 9886 9952
refl 9844
law 9954
subst 9846 7771 9717 9953 9955
= 9572 7807
spec 2556 1 2557
refl 9568
law 9959
subst 9957 8 13 9958 9960
subst 9715 9844 9718 9956 9961
subst 9715 9718 9608 9843 9962
refl 9569
law 9964
subst 9714 9568 9608 9963 9965
subst 9603 9609 9601 9713 9966
subst 9602 9569 9601 9967 9965
+ 9598 9725
+ 4774 127
+ 9612 9970
+ 17 9971
+ 9972 9728
= 9973 1
+ 2746 9597
+ 9594 9975
+ 1 9976
+ 5 9977
+ 915 9971
+ 9611 9979
+ 5 9980
+ 17 9981
= 9982 1
+ 5 9976
+ 1 9984
+ 17 9980
+ 5 9986
= 9987 8
= 9986 1
+ 5 9975
+ 9594 9990
+ 17 9979
+ 9611 9992
= 9993 9630
+ 17 9637
+ 915 25
= 9995 9996
+ 5 113
= 9665 9998
all 9999
spec 34 5 1418
spec 10000 2746 10001
spec 9997 9597 10002
refl 9991
law 10004
subst 9994 9990 9599 10003 10005
+ 17 9630
+ 9611 25
= 10007 10008
spec 10000 9594 10001
spec 10009 9975 10010
subst 9989 9991 9600 10006 10011
refl 9985
law 10013
subst 9988 9984 9600 10012 10014
spec 10000 1 10001
spec 32 9976 10016
subst 9983 9985 9601 10015 10017
+ 9597 9725
+ 5 10019
+ 9971 9728
+ 17 10021
= 10022 25
= 10021 1
+ 2746 9596
+ 9594 10025
+ 1 10026
+ 9595 10027
+ 915 9970
+ 9611 10029
+ 5 10030
+ 9612 10031
= 10032 1
+ 9595 10026
+ 1 10034
+ 9612 10030
+ 5 10036
= 10037 8
= 10036 1
+ 9595 10025
+ 9594 10040
+ 9612 10029
+ 9611 10042
= 10043 9630
+ 9612 9637
+ 9612 1
+ 915 10046
= 10045 10047
+ 9650 1
+ 5 10049
= 9653 10050
all 10051
spec 34 9595 1418
spec 10052 2746 10053
spec 10048 9596 10054
refl 10041
law 10056
subst 10044 10040 9975 10055 10057
+ 9612 9630
+ 9611 10046
= 10059 10060
spec 10052 9594 10053
spec 10061 10025 10062
subst 10039 10041 9976 10058 10063
refl 10035
law 10065
subst 10038 10034 9976 10064 10066
+ 9612 8
+ 5 10046
= 10068 10069
spec 10052 1 10053
spec 10070 10026 10071
subst 10033 10035 9977 10067 10072
+ 9596 9725
+ 9595 10074
+ 9970 9728
+ 9612 10076
= 10077 10046
= 10076 1
+ 2746 112
+ 9594 10080
+ 1 10081
+ 253 10082
+ 915 127
+ 9611 10084
+ 5 10085
+ 4774 10086
= 10087 1
+ 253 10081
+ 1 10089
+ 4774 10085
+ 5 10091
= 10092 8
= 10091 1
+ 253 10080
+ 9594 10095
+ 4774 10084
+ 9611 10097
= 10098 9630
+ 4774 9637
+ 915 9646
= 10100 10101
+ 6013 8
+ 6013 1
+ 5 10104
= 10103 10105
all 10106
spec 34 253 1418
spec 10107 2746 10108
spec 10102 112 10109
refl 10096
law 10111
subst 10099 10095 10025 10110 10112
+ 4774 9630
+ 9611 9646
= 10114 10115
spec 10107 9594 10108
spec 10116 10080 10117
subst 10094 10096 10026 10113 10118
refl 10090
law 10120
subst 10093 10089 10026 10119 10121
+ 4774 8
+ 5 9646
= 10123 10124
spec 10107 1 10108
spec 10125 10081 10126
subst 10088 10090 10027 10122 10127
+ 112 9725
+ 253 10129
+ 127 9728
+ 4774 10131
= 10132 9646
= 10131 1
+ 112 9724
+ 1 10135
+ 127 9727
+ 5 10137
= 10138 8
= 10137 1
+ 112 2746
+ 9594 10141
+ 127 915
+ 9611 10143
= 10144 9630
spec 5879 2746 5880
refl 10142
law 10147
subst 10145 10141 10080 10146 10148
+ 127 9630
+ 9611 128
= 10150 10151
+ 252 8
+ 5 3148
= 10153 10154
all 10155
spec 34 112 1418
spec 10156 9594 10157
spec 10152 2746 10158
subst 10140 10142 10081 10149 10159
refl 10136
law 10161
subst 10139 10135 10081 10160 10162
spec 10156 1 10157
spec 4293 9724 10164
subst 10134 10136 10082 10163 10165
refl 10130
law 10167
subst 10133 10129 10082 10166 10168
+ 9970 1
+ 4774 128
= 10170 10171
+ 6013 5
+ 10173 1
= 10174 10103
all 10175
spec 23 253 1418
spec 10176 112 10177
spec 10172 9725 10178
subst 10079 10130 10083 10169 10179
subst 10079 10083 10027 10128 10180
refl 10075
law 10182
subst 10078 10074 10027 10181 10183
+ 9971 1
+ 9612 10170
= 10185 10186
spec 9655 9596 9656
spec 10187 9725 10188
subst 10024 10075 10028 10184 10189
subst 10024 10028 9977 10073 10190
refl 10020
law 10192
subst 10023 10019 9977 10191 10193
+ 9972 1
+ 17 10185
= 10195 10196
spec 9667 9597 9668
spec 10197 9725 10198
subst 9974 10020 9978 10194 10199
subst 9974 9978 9601 10018 10200
+ 9598 8362
+ 9972 9585
= 10203 10195
= 9585 1
* 9717 1
* 9721 5
= 10207 1
* 9716 1
+ 55 10209
* 9720 5
+ 218 10211
= 10212 1
+ 1 10209
+ 5 10211
= 10215 8
= 10211 1
* 9593 1
+ 10218 2745
* 9610 5
+ 10220 2634
= 10221 1
+ 9594 2745
+ 9611 2634
= 10224 9630
* 569 1
= 10226 4031
spec 66 252 1418
spec 10227 1 10228
refl 10223
law 10230
subst 10225 2745 2746 10229 10231
+ 1 2634
= 10221 10233
= 10220 1
* 127 2746
* 252 915
= 10237 1
* 4164 252
* 253 1
* 5 2745
= 10240 10241
spec 85 127 4160
spec 10242 252 10243
* 1830 252
* 4175 569
= 10246 4031
spec 2747 1 2748
refl 10245
law 10249
subst 10247 1830 4164 10248 10250
= 1 10246
* 2634 1
* 569 59
= 10253 10254
all 10255
spec 86 127 1418
spec 10256 1 10257
spec 4178 252 10258
subst 10252 10245 10236 10259 10250
subst 10238 10245 10239 10251 10260
subst 10238 10239 9594 10244 10261
* 127 2745
* 252 2634
= 10264 2745
refl 10263
law 10266
subst 10265 2745 2746 10229 10267
* 9610 1
* 252 10226
= 10269 10270
spec 10256 252 10257
spec 10271 1 10272
subst 10235 10263 10236 10268 10273
subst 10235 10236 9594 10262 10274
refl 10219
law 10276
subst 10234 10218 9594 10275 10277
subst 10222 10223 9724 10232 10278
* 9720 1
+ 10269 10226
= 10280 10281
* 9878 1
* 9649 1
+ 10284 59
= 10283 10285
all 10286
spec 80 9593 1418
spec 10287 252 10288
spec 10282 1 10289
subst 10217 10219 9724 10279 10290
refl 10214
law 10292
subst 10216 10209 9724 10291 10293
+ 1 10211
= 10212 10295
refl 10210
law 10297
subst 10296 55 1 2456 10298
subst 10213 10214 9725 10294 10299
* 9721 1
+ 55 10280
= 10301 10302
spec 5870 9716 5871
spec 10303 1 10304
subst 10208 10210 9725 10300 10305
= 9585 64
subst 10307 7771 9717 9953 9588
subst 10205 10206 9725 10306 10308
refl 10202
law 10310
subst 10204 8362 9725 10309 10311
+ 1 9585
= 9591 10313
= 9582 1
= 9582 5878
= 9581 1
= 9581 70
refl 9575
law 10319
subst 10318 7771 9717 9953 10320
subst 10317 9751 9605 9795 10321
refl 9576
law 10323
subst 10316 9575 9605 10322 10324
subst 10315 9633 9598 9671 10325
+ 9576 8362
refl 10327
law 10328
subst 10314 9576 9598 10326 10329
subst 9592 10202 9969 10312 10330
subst 9592 9969 9601 10201 10331
subst 9592 9601 9569 9968 10332
subst 9584 8362 17 9590 10333
subst 9574 9576 569 9580 10334
mp 9570 9571 10335
intro 10336
mp 9567 1418 10337
intro 10338
gen 10339
mp 9561 1418 10340
intro 10341
dne 10342
mp 9558 1418 10343
intro 10344
gen 10345
mp 522 9553 10346
intro 10347
dne 10348
mp 536 9547 10349
intro 10350
intro 10351
intro 10352
gen 10353
gen 10354
gen 10355
gen 10356
gen 10357
mp 546 9540 10358
intro 10359
+ 3890 17
* 723 10361
+ 112 10362
= 10363 1
* 1 5696
* 17 112
* 1 10366
* 112 112
* 17 10368
* 1 10369
+ 17 10366
+ 5 10371
+ 10370 10372
+ 10367 10373
+ 10365 10374
+ 64 10375
* 5 10361
+ 10377 112
* 10378 618
+ 10379 17
= 1 10380
= 10380 1
+ 10370 10371
+ 10367 10383
+ 10365 10384
+ 64 10385
+ 10386 5
* 5 17
* 5 5701
* 5 2457
* 127 127
* 112 10391
* 5 10392
+ 112 2457
+ 10393 10394
+ 10390 10395
+ 10389 10396
+ 10388 10397
+ 10398 17
= 10399 1
+ 10385 5
+ 64 10401
+ 10397 17
+ 10388 10403
+ 10388 1
= 10404 10405
= 10403 1
+ 10384 5
+ 10365 10408
+ 10396 17
+ 10389 10410
+ 10389 1
= 10411 10412
= 10410 1
+ 10383 5
+ 10367 10415
+ 10395 17
+ 10390 10417
+ 10390 1
= 10418 10419
= 10417 1
+ 10371 5
+ 10370 10422
+ 10394 17
+ 10393 10424
+ 10393 1
= 10425 10426
= 10424 1
+ 5 10366
+ 17 10429
+ 112 25
+ 17 113
= 10431 10432
spec 4294 5 4295
spec 10433 10366 10434
+ 10366 5
+ 17 10436
+ 2457 17
+ 112 10438
= 10439 113
+ 2457 1
+ 1 2457
= 10441 10442
spec 15 10366 1418
spec 10443 5 10444
refl 10437
law 10446
subst 10440 10436 10429 10445 10447
+ 10394 1
+ 112 10441
= 10449 10450
spec 4313 10366 4314
spec 10451 5 10452
subst 10428 10437 10430 10448 10453
subst 10428 10430 10372 10435 10454
refl 10423
law 10456
subst 10427 10422 10372 10455 10457
+ 10395 1
+ 10393 10449
= 10459 10460
* 252 252
* 127 10462
* 17 10463
+ 10464 5
+ 10465 1
+ 10464 8
= 10466 10467
all 10468
spec 23 10370 1418
spec 10469 10371 10470
spec 10461 5 10471
subst 10421 10423 10373 10458 10472
refl 10416
law 10474
subst 10420 10415 10373 10473 10475
+ 10396 1
+ 10390 10459
= 10477 10478
* 17 9593
+ 10480 5
+ 10481 1
+ 10480 8
= 10482 10483
all 10484
spec 23 10367 1418
spec 10485 10383 10486
spec 10479 5 10487
subst 10414 10416 10374 10476 10488
refl 10409
law 10490
subst 10413 10408 10374 10489 10491
+ 10397 1
+ 10389 10477
= 10493 10494
* 17 854
+ 10496 5
+ 10497 1
+ 10496 8
= 10498 10499
all 10500
spec 23 10365 1418
spec 10501 10384 10502
spec 10495 5 10503
subst 10407 10409 10375 10492 10504
refl 10402
law 10506
subst 10406 10401 10375 10505 10507
+ 10398 1
+ 10388 10493
= 10509 10510
+ 10436 1
+ 10366 8
= 10512 10513
all 10514
spec 23 64 1418
spec 10515 10385 10516
spec 10511 5 10517
subst 10400 10402 10376 10508 10518
= 10380 42
= 10379 1
+ 10367 17
+ 64 10522
* 10523 4232
+ 10390 112
+ 10388 10525
* 10526 4286
= 10527 1
+ 64 10365
+ 10529 10384
+ 10388 10389
+ 10531 1
+ 10388 10412
= 10532 10533
spec 10515 10365 10516
spec 10534 10384 10535
* 64 4232
* 10522 4232
+ 10537 10538
* 10388 4286
* 10525 4286
+ 10540 10541
= 10542 1
+ 10529 10538
+ 10531 10541
= 10545 10532
= 10541 1
+ 10367 10370
+ 10548 10371
+ 10390 10393
+ 10550 1
+ 10390 10426
= 10551 10552
spec 10485 10370 10486
spec 10553 10371 10554
* 10367 4232
* 17 4232
+ 10556 10557
* 10390 4286
* 112 4286
+ 10559 10560
= 10561 1
+ 10548 10557
+ 10550 10560
= 10564 10551
= 10560 1
+ 9763 10366
+ 2393 2457
= 10568 10442
spec 53 17 1418
refl 10567
law 10571
subst 10569 9763 17 10570 10572
* 112 289
+ 2393 311
= 10574 10575
* 127 8
+ 2626 1830
= 10577 10578
all 10579
spec 74 17 1418
spec 10580 51 10581
spec 10576 112 10582
subst 10566 10567 10371 10573 10583
refl 10563
law 10585
subst 10565 10557 10371 10584 10586
+ 1 10560
= 10561 10588
= 10559 1
* 10367 51
* 10367 112
+ 10591 10592
* 10390 51
* 10390 127
+ 10594 10595
= 10596 1
+ 10367 10592
+ 10390 10595
= 10599 10419
= 10595 1
* 10366 112
* 1 10602
* 2457 127
* 5 10604
= 10605 59
* 2457 1
* 112 1830
= 10607 10608
all 4174
spec 86 17 1418
spec 10610 112 10611
spec 10609 112 10612
refl 10603
law 10614
subst 10606 10602 10369 10613 10615
* 10390 1
* 5 10607
= 10617 10618
spec 85 10366 4160
spec 10619 112 10620
subst 10601 10603 10370 10616 10621
refl 10598
law 10623
subst 10600 10592 10370 10622 10624
+ 1 10595
= 10596 10626
spec 53 10367 1418
refl 10593
law 10629
subst 10627 10591 10367 10628 10630
subst 10597 10598 10548 10625 10631
* 10390 289
+ 10594 10617
= 10633 10634
* 10480 8
* 10480 5
* 10480 1
+ 10637 10638
= 10636 10639
all 10640
spec 74 10367 1418
spec 10641 51 10642
spec 10635 112 10643
subst 10590 10593 10548 10632 10644
refl 10558
law 10646
subst 10589 10556 10548 10645 10647
subst 10562 10563 10549 10587 10648
* 10525 1
+ 10617 311
= 10650 10651
* 10481 1
+ 10638 59
= 10653 10654
all 10655
spec 80 10367 1418
spec 10656 17 10657
spec 10652 4232 10658
subst 10547 10558 10549 10649 10659
subst 10547 10549 10384 10555 10660
refl 10544
law 10662
subst 10546 10538 10384 10661 10663
+ 1 10541
= 10542 10665
= 10540 1
* 64 51
* 64 112
+ 10668 10669
* 10388 51
* 10388 127
+ 10671 10672
= 10673 1
+ 64 10669
+ 10388 10672
= 10676 10405
* 10388 1
* 5 70
= 10678 10679
spec 85 5 4160
spec 10680 112 10681
refl 10675
law 10683
subst 10677 10669 10365 10682 10684
+ 1 10672
= 10673 10686
spec 53 64 1418
refl 10670
law 10689
subst 10687 10668 64 10688 10690
subst 10674 10675 10529 10685 10691
* 10388 289
+ 10671 10678
= 10693 10694
* 10366 8
* 10366 5
* 10366 1
+ 10697 10698
= 10696 10699
all 10700
spec 74 64 1418
spec 10701 51 10702
spec 10695 112 10703
subst 10667 10670 10529 10692 10704
refl 10539
law 10706
subst 10666 10537 10529 10705 10707
subst 10543 10544 10530 10664 10708
* 10526 1
+ 10678 10650
= 10710 10711
* 10436 1
+ 10698 59
= 10713 10714
all 10715
spec 80 64 1418
spec 10716 10522 10717
spec 10712 4232 10718
subst 10528 10539 10530 10709 10719
subst 10528 10530 10386 10536 10720
* 10523 356
* 10526 618
= 10723 10710
refl 10722
law 10725
subst 10724 356 4232 5898 10726
* 1 618
= 10379 10728
= 10378 1
+ 64 10367
+ 10731 17
+ 10388 10390
+ 10733 1
+ 10388 10419
= 10734 10735
spec 10515 10367 10516
spec 10736 17 10737
= 10378 4258
= 10377 1
* 1 10429
* 5 25
+ 10388 59
= 10742 10743
spec 73 5 9813
spec 10744 10366 10745
= 10377 59
= 10361 1
= 10361 42
spec 4165 17 4166
refl 502
law 10751
subst 10749 406 10366 10750 10752
subst 10748 10436 10429 10445 10753
refl 505
law 10755
subst 10747 502 10429 10754 10756
subst 10740 10741 10731 10746 10757
refl 506
law 10759
subst 10739 505 10731 10758 10760
subst 10730 10732 10523 10738 10761
refl 507
law 10763
subst 10729 506 10523 10762 10764
subst 10521 10722 10524 10727 10765
subst 10521 10524 10386 10721 10766
refl 508
law 10768
subst 10520 507 10386 10767 10769
subst 10382 10387 10376 10519 10770
subst 10381 508 10376 10771 10769
+ 10370 10429
+ 10367 10773
+ 10365 10774
+ 64 10775
+ 17 10776
+ 17 2457
+ 10393 10778
+ 10390 10779
+ 10389 10780
+ 10388 10781
+ 112 10782
= 10783 1
+ 17 10775
+ 64 10785
+ 112 10781
+ 10388 10787
= 10788 10405
= 10787 1
+ 17 10774
+ 10365 10791
+ 112 10780
+ 10389 10793
= 10794 10412
= 10793 1
+ 17 10773
+ 10367 10797
+ 112 10779
+ 10390 10799
= 10800 10419
= 10799 1
+ 10370 10430
+ 112 10778
+ 10393 10804
= 10805 10426
refl 10803
law 10807
subst 10806 10430 10372 10435 10808
+ 112 10426
+ 10393 113
= 10810 10811
spec 4294 10370 4295
spec 10812 10429 10813
subst 10802 10803 10373 10809 10814
refl 10798
law 10816
subst 10801 10797 10373 10815 10817
+ 112 10419
+ 10390 113
= 10819 10820
spec 4294 10367 4295
spec 10821 10773 10822
subst 10796 10798 10374 10818 10823
refl 10792
law 10825
subst 10795 10791 10374 10824 10826
+ 112 10412
+ 10389 113
= 10828 10829
spec 4294 10365 4295
spec 10830 10774 10831
subst 10790 10792 10375 10827 10832
refl 10786
law 10834
subst 10789 10785 10375 10833 10835
+ 112 10405
+ 10388 113
= 10837 10838
spec 4294 64 4295
spec 10839 10775 10840
subst 10784 10786 10376 10836 10841
= 10363 113
= 10362 1
+ 1 1036
+ 51 10845
* 10846 10429
+ 5 2517
+ 51 10848
* 10849 10778
= 10850 1
+ 10365 10548
+ 64 10852
+ 10429 10853
+ 10389 10550
+ 10388 10855
+ 10778 10856
= 10857 1
+ 10370 10366
+ 10367 10859
+ 10365 10860
+ 64 10861
+ 5 10862
+ 10393 2457
+ 10390 10864
+ 10389 10865
+ 10388 10866
+ 17 10867
= 10868 1
+ 5 10861
+ 64 10870
+ 17 10866
+ 10388 10872
= 10873 10405
= 10872 1
+ 5 10860
+ 10365 10876
+ 17 10865
+ 10389 10878
= 10879 10412
= 10878 1
+ 5 10859
+ 10367 10882
+ 17 10864
+ 10390 10884
= 10885 10419
+ 17 10426
+ 10393 25
= 10887 10888
spec 10000 10370 10001
spec 10889 10366 10890
refl 10883
law 10892
subst 10886 10882 10773 10891 10893
+ 17 10419
+ 10390 25
= 10895 10896
spec 10000 10367 10001
spec 10897 10859 10898
subst 10881 10883 10774 10894 10899
refl 10877
law 10901
subst 10880 10876 10774 10900 10902
+ 17 10412
+ 10389 25
= 10904 10905
spec 10000 10365 10001
spec 10906 10860 10907
subst 10875 10877 10775 10903 10908
refl 10871
law 10910
subst 10874 10870 10775 10909 10911
+ 17 10405
+ 10388 25
= 10913 10914
spec 10000 64 10001
spec 10915 10861 10916
subst 10869 10871 10776 10912 10917
+ 10366 10853
+ 5 10919
+ 2457 10856
+ 17 10921
= 10922 25
= 10921 1
+ 10366 10852
+ 64 10925
+ 2457 10855
+ 10388 10927
= 10928 10405
= 10927 1
+ 10366 10548
+ 10365 10931
+ 2457 10550
+ 10389 10933
= 10934 10412
= 10933 1
+ 10366 10370
+ 10367 10937
+ 2457 10393
+ 10390 10939
= 10940 10419
spec 10443 10370 10444
refl 10938
law 10943
subst 10941 10937 10859 10942 10944
+ 2457 10419
+ 10390 10441
= 10946 10947
+ 9593 8
+ 9593 1
+ 5 10950
= 10949 10951
all 10952
spec 34 10366 1418
spec 10953 10367 10954
spec 10948 10370 10955
subst 10936 10938 10860 10945 10956
refl 10932
law 10958
subst 10935 10931 10860 10957 10959
+ 2457 10412
+ 10389 10441
= 10961 10962
spec 10953 10365 10954
spec 10963 10548 10964
subst 10930 10932 10861 10960 10965
refl 10926
law 10967
subst 10929 10925 10861 10966 10968
+ 2457 10405
+ 10388 10441
= 10970 10971
spec 10953 64 10954
spec 10972 10852 10973
subst 10924 10926 10862 10969 10974
refl 10920
law 10976
subst 10923 10919 10862 10975 10977
+ 10778 1
+ 17 10441
= 10979 10980
spec 9667 10366 9668
spec 10981 10853 10982
subst 10858 10920 10863 10978 10983
subst 10858 10863 10776 10918 10984
* 51 10429
* 10845 10429
+ 10986 10987
* 51 10778
* 10848 10778
+ 10989 10990
= 10991 1
+ 10429 10987
+ 10778 10990
= 10994 10979
= 10990 1
+ 10365 10370
+ 10731 10997
+ 10389 10393
+ 10733 10999
= 11000 1
+ 10367 10997
+ 64 11002
+ 10390 10999
+ 10388 11004
= 11005 10405
+ 10390 10412
+ 10389 10419
= 11007 11008
+ 10480 1
+ 5 11010
= 10483 11011
all 11012
spec 34 10367 1418
spec 11013 10365 11014
spec 11009 10370 11015
refl 11003
law 11017
subst 11006 11002 10852 11016 11018
spec 10736 10997 10737
subst 11001 11003 10853 11019 11020
* 1036 10429
+ 10741 11022
* 5 10778
* 2517 10778
+ 11024 11025
= 11026 1
+ 10731 11022
+ 10733 11025
= 11029 10734
= 11025 1
* 1036 5
* 1036 10366
+ 11032 11033
* 2517 17
* 2517 2457
+ 11035 11036
= 11037 1
+ 10365 11033
+ 10389 11036
= 11040 10412
= 11036 1
* 112 10366
* 1 11043
* 127 2457
* 5 11045
= 11046 59
= 11045 1
* 406 112
* 3890 127
= 11050 4164
refl 11049
law 11052
subst 11051 406 10366 10750 11053
= 1 11050
* 3890 1
* 127 311
= 11056 11057
spec 4179 17 4180
spec 11058 112 11059
subst 11055 11049 11043 11060 11053
subst 11048 11049 10602 11054 11061
subst 11048 10602 10369 10613 11062
refl 11044
law 11064
subst 11047 11043 10369 11063 11065
spec 4159 10366 4161
subst 11042 11044 10370 11066 11067
refl 11039
law 11069
subst 11041 11033 10370 11068 11070
+ 1 11036
= 11037 11072
= 11035 1
* 1 148
* 5 146
= 11076 59
refl 11075
law 11078
subst 11077 148 5696 5709 11079
spec 4159 5 4161
subst 11074 11075 10365 11080 11081
refl 11034
law 11083
subst 11073 11032 10365 11082 11084
subst 11038 11039 10997 11071 11085
* 2517 25
+ 11035 4157
= 11087 11088
* 2494 8
* 2494 5
* 2494 1
+ 11091 11092
= 11090 11093
all 11094
spec 74 1036 1418
spec 11095 5 11096
spec 11089 10366 11097
subst 11031 11034 10997 11086 11098
refl 11028
law 11100
subst 11030 11022 10997 11099 11101
+ 1 11025
= 11026 11103
refl 11023
law 11105
subst 11104 10741 10731 10746 11106
subst 11027 11028 10998 11102 11107
* 10848 1
+ 59 4157
= 11109 11110
spec 79 1036 9839
spec 11111 10429 11112
subst 10996 11023 10998 11108 11113
subst 10996 10998 10853 11021 11114
refl 10993
law 11116
subst 10995 10987 10853 11115 11117
+ 1 10990
= 10991 11119
= 10989 1
* 51 10366
+ 218 11122
* 51 2457
+ 2521 11124
= 11125 1
+ 5 11122
+ 17 11124
= 11128 25
spec 56 10366 1418
refl 11127
law 11131
subst 11129 11122 10366 11130 11132
+ 1 11124
= 11125 11134
refl 11123
law 11136
subst 11135 218 5 2579 11137
subst 11126 11127 10429 11133 11138
* 51 25
+ 2521 55
= 11140 11141
* 51 8
+ 218 55
= 11143 11144
all 11145
spec 74 51 1418
spec 11146 5 11147
spec 11142 10366 11148
subst 11121 11123 10429 11139 11149
refl 10988
law 11151
subst 11120 10986 10429 11150 11152
subst 10992 10993 10854 11118 11153
* 10849 1
+ 55 11109
= 11155 11156
spec 5870 10845 5871
spec 11157 10429 11158
subst 10851 10988 10854 11154 11159
subst 10851 10854 10776 10985 11160
* 10846 502
* 10849 10361
= 11163 11155
refl 11162
law 11165
subst 11164 502 10429 10754 11166
* 1 10361
= 10362 11168
= 723 1
+ 10845 51
+ 10848 51
= 11172 1
+ 51 1036
+ 1 11174
+ 5 289
+ 51 8
= 11176 11177
spec 34 1 1418
spec 33 51 11179
spec 11178 1036 11180
+ 1036 51
+ 1 11182
+ 2517 51
+ 5 11184
= 11185 8
+ 2517 1
+ 1 2517
= 11187 11188
spec 15 1036 1418
spec 11189 51 11190
refl 11183
law 11192
subst 11186 11182 11174 11191 11193
+ 10848 1
+ 5 11187
= 11195 11196
spec 22 1036 9710
spec 11197 51 11198
subst 11173 11183 11175 11194 11199
subst 11173 11175 10846 11181 11200
s 10845
= 1 11172
+ 10845 0
s 11204
+ 10848 0
s 11206
= 11207 193
add0 10845
law 11209
refl 11205
law 11211
subst 11208 11204 10845 11210 11212
addS 10845 0
law 11214
subst 11173 11205 11202 11213 11215
refl 11171
law 11217
subst 11203 11171 11202 11216 11218
= 723 193
= 625 1
* 4232 1
* 4286 5
= 11223 1
+ 55 311
+ 218 2626
= 11226 1
+ 1 311
+ 5 2626
= 11229 8
refl 11228
law 11231
subst 11230 311 1036 4167 11232
+ 1 2626
= 11226 11234
refl 11225
law 11236
subst 11235 55 1 2456 11237
subst 11227 11228 10845 11233 11238
spec 5866 1 5872
subst 11224 11225 10845 11239 11240
= 625 64
refl 361
law 11243
subst 11242 356 4232 5898 11244
subst 11221 11222 10845 11241 11245
refl 501
law 11247
subst 11220 361 10845 11246 11248
subst 11170 11202 11171 11219 11249
subst 11170 11171 10846 11201 11250
refl 503
law 11252
subst 11169 501 10846 11251 11253
subst 10844 11162 10847 11167 11254
subst 10844 10847 10776 11161 11255
refl 504
law 11257
subst 10843 503 10776 11256 11258
subst 10364 10777 10376 10842 11259
subst 10364 10376 508 10772 11260
gen 11261
gen 11262
gen 11263
gen 11264
mp 513 10360 11265
intro 11266
imp 480 9113
all 11268
imp 11269 89
all 11270
imp 11271 89
imp 204 11272
all 11273
spec 11273 1 1418
spec 92 1 1418
mp 92 11275 11276
intro 11277
imp 360 9113
all 11279
imp 11280 89
all 11281
imp 11282 89
imp 436 11283
imp 11273 11284
all 11285
= 7 0
imp 11287 89
all 11288
imp 11289 89
imp 11290 491
all 11291
imp 11292 89
all 11293
imp 11294 89
imp 97 11295
ind 11273
* 6 112
s 11298
* 11299 1
* 238 0
s 11301
= 11300 11302
imp 11303 89
all 11304
imp 11305 89
imp 11290 11306
all 11307
spec 11293 0 1418
spec 181 1 1418
imp 97 186
imp 236 11311
= 722 17
imp 11313 89
all 11314
imp 11315 89
imp 108 1509
imp 11316 11317
all 11318
spec 125 193 1418
spec 11319 0 11320
spec 11312 1 11321
mp 11290 11322 1418
mp 97 11323 4930
mp 180 11310 11324
intro 11325
dne 11326
intro 11327
gen 11328
mp 11308 11309 11329
intro 11330
intro 11331
mp 11296 11297 11332
spec 8321 5 8322
mp 102 11334 8324
mp 436 11335 1418
mp 204 1418 11336
= 7 618
imp 11338 89
all 11339
imp 11340 89
* 7802 17
s 11342
= 9123 11343
imp 11344 89
all 11345
imp 11346 89
imp 11341 11347
all 11348
imp 11349 89
all 11350
imp 11351 89
* 441 5
= 11353 9335
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
= 113 112
imp 11360 89
all 11361
imp 11362 89
* 571 5
= 11364 9346
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 9104 11371
imp 9274 11372
imp 7800 11373
imp 1227 11374
imp 7373 7846
imp 302 11376
all 11377
* 742 5
s 9371
= 11379 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 436 11387
imp 7927 11388
imp 11378 11389
imp 2796 11390
all 11391
= 59 747
imp 11393 89
all 11394
imp 11395 89
imp 421 11396
imp 302 11397
all 11398
* 775 5
* 7071 1
s 11401
= 11400 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 436 11409
imp 432 11410
imp 11399 11411
imp 2861 11412
all 11413
all 11414
spec 457 112 1418
spec 11415 17 11416
spec 11392 17 11417
spec 11375 5 11418
mp 417 11419 1418
mp 428 11420 1418
spec 92 17 1418
mp 11363 11421 11422
mp 797 11423 1418
= 7 620
imp 11425 89
all 11426
imp 11427 89
* 9476 17
s 11429
= 9508 11430
imp 11431 89
all 11432
imp 11433 89
imp 11428 11434
all 11435
imp 11436 89
all 11437
imp 11438 89
= 7 846
imp 11440 89
all 11441
imp 11442 89
* 8071 1
* 8102 17
s 11445
= 11444 11446
imp 11447 89
all 11448
imp 11449 89
imp 11443 11450
all 11451
imp 11452 89
all 11453
imp 11454 89
* 127 11430
+ 11456 17
* 9476 11457
s 11458
= 9508 11459
imp 11460 89
all 11461
imp 11462 89
imp 11428 11463
all 11464
* 17 9335
+ 11466 1
spec 11453 11467 1418
* 775 1
= 11469 5
imp 11470 89
all 11471
imp 11472 89
s 9585
* 9172 11474
* 112 11474
+ 11476 5
* 7802 11477
s 11478
= 1 11459
* 9476 1
s 11481
* 127 11482
+ 11483 1
* 9476 11484
s 11485
* 9478 11482
= 11486 11487
* 8102 1
s 11489
* 5 11490
+ 11491 1
* 8102 11492
s 11493
* 8102 5
s 11495
* 11496 11490
= 11494 11497
all 11498
spec 468 7802 1418
spec 11499 112 11500
spec 11488 5 11501
refl 11479
law 11503
subst 11480 11479 11475 11502 11504
= 1 127
imp 11506 89
* 9478 11430
= 9508 11508
imp 11509 89
all 11510
imp 11511 89
* 8102 252
s 11513
= 11469 11514
imp 11515 89
all 11516
imp 11517 89
* 11514 5
= 11469 11519
imp 11520 89
all 11521
imp 11522 89
imp 11518 11523
= 9428 17
imp 11525 89
all 11526
imp 11527 89
= 9428 69
imp 11529 89
all 11530
imp 11531 89
imp 11528 11532
all 11533
* 193 569
s 11535
spec 322 11536 1418
spec 11534 9172 11537
spec 11524 11474 11538
= 7 252
imp 11540 89
all 11541
imp 11542 89
= 11444 11514
imp 11544 89
all 11545
imp 11546 89
imp 9505 11547
spec 11548 1 1418
spec 209 127 9058
spec 325 1 1418
spec 324 127 11551
mp 11428 11552 1418
mp 7218 11550 11553
mp 11507 11554 1418
mp 11543 11549 11555
mp 9512 11539 11556
mp 11512 1418 11557
intro 11558
* 8102 112
s 11560
* 11514 11561
= 11444 11562
imp 11563 89
all 11564
imp 11565 89
subst 1400 1 127 1418 3292
* 846 747
s 11568
* 11569 1
= 11570 5
imp 11571 89
all 11572
imp 11573 89
* 11474 9172
= 1 11508
* 9478 1
* 1 9478
= 11577 11578
spec 66 9172 1418
spec 11579 11474 11580
refl 11475
law 11582
subst 11576 11475 11575 11581 11583
* 7041 1
= 11585 11430
imp 11586 89
all 11587
imp 11588 89
= 11570 11561
imp 11590 89
all 11591
imp 11592 89
* 11561 5
= 11570 11594
imp 11595 89
all 11596
imp 11597 89
imp 11593 11598
* 2196 780
s 11600
* 11601 1
= 11602 17
imp 11603 89
all 11604
imp 11605 89
= 11602 69
imp 11607 89
all 11608
imp 11609 89
imp 11606 11610
all 11611
spec 322 7012 1418
spec 11612 11474 11613
spec 11599 9172 11614
* 7012 17
= 11616 11474
spec 11587 17 1418
mp 11617 11618 1418
intro 11619
mp 11589 11615 11620
subst 11574 11575 11475 11584 11621
subst 11566 127 1 11567 11622
mp 11512 1418 11623
intro 11624
mp 11507 11559 11625
intro 11626
dne 11627
subst 11473 11475 11479 11505 11628
intro 11629
gen 11630
mp 11465 11468 11631
intro 11632
mp 11455 1418 11633
intro 11634
gen 11635
mp 11356 1418 11636
intro 11637
dne 11638
mp 11439 1418 11639
intro 11640
gen 11641
mp 11359 11424 11642
intro 11643
dne 11644
mp 11352 1418 11645
intro 11646
gen 11647
mp 11271 11337 11648
intro 11649
dne 11650
intro 11651
intro 11652
gen 11653
mp 11286 11333 11654
mp 11274 11278 11655
intro 11656
intro 11657
gen 11658
gen 11659
mp 500 11267 11660
intro 11661
* 17 5662
+ 11663 5
* 112 11664
s 11665
= 11666 1
* 17 17
* 5 11668
* 1 11669
+ 5875 10388
+ 11670 11671
+ 51 11672
s 406
* 11674 5662
= 1 11675
= 11675 1
+ 51 10388
+ 51 5875
* 11678 11679
+ 51 10366
* 11681 5697
= 11682 1
+ 11670 10388
+ 11679 11684
* 5 10369
+ 11686 10366
+ 5697 11687
= 11688 1
+ 5875 11684
+ 51 11690
+ 5696 11687
+ 51 11692
= 11693 289
+ 11686 1
+ 5696 11695
+ 5696 1
+ 11686 11697
= 11696 11698
+ 5701 8
+ 5 5702
= 11700 11701
all 11702
spec 34 5875 1418
spec 11703 11670 11704
spec 11699 10388 11705
refl 11691
law 11707
subst 11694 11690 11672 11706 11708
+ 5697 1
+ 51 11697
= 11710 11711
+ 2552 1
= 11713 11177
all 11714
spec 23 51 1418
spec 11715 5875 11716
spec 11712 11684 11717
subst 11689 11691 11673 11709 11718
* 51 11679
* 10388 11679
+ 11720 11721
* 51 5697
* 10366 5697
+ 11723 11724
= 11725 1
+ 11679 11721
+ 5697 11724
= 11728 11710
= 11724 1
+ 10388 11670
+ 10366 1
+ 1 10366
= 11732 11733
spec 15 10388 1418
spec 11734 11670 11735
* 10388 5875
+ 10671 11737
* 10366 51
* 10366 5696
+ 11739 11740
= 11741 1
+ 10388 11737
+ 10366 11740
= 11744 11732
= 11740 1
* 1 11668
* 5 11747
* 5 10368
* 17 11749
= 11750 1
* 64 11668
spec 10680 11668 10681
* 59 11668
* 69 10368
* 1 10368
= 11755 11756
= 70 5875
spec 66 5 1418
spec 11758 1 11759
refl 11754
law 11761
subst 11757 59 64 11760 11762
= 1 11755
* 148 1
* 112 59
= 11765 11766
all 11767
spec 86 5 1418
spec 11768 1 11769
spec 84 11668 11770
subst 11764 11754 11748 11771 11762
subst 11751 11754 11752 11763 11772
subst 11751 11752 11670 11753 11773
* 17 5875
* 5 11775
* 112 5696
* 17 11777
= 11778 70
= 11777 1
* 5875 17
* 5696 1
* 5 311
= 11782 11783
spec 85 17 4160
spec 11784 17 11785
* 70 17
* 148 112
= 11788 1036
= 311 1036
spec 66 17 1418
spec 11790 1 11791
refl 11787
law 11793
subst 11789 70 5875 11792 11794
= 1 11788
spec 10610 1 10611
spec 11767 17 11797
subst 11796 11787 11775 11798 11794
subst 11780 11787 11781 11795 11799
subst 11780 11781 11747 11786 11800
refl 11776
law 11802
subst 11779 11775 11747 11801 11803
* 17 311
= 10698 11805
spec 11768 17 11769
spec 11806 5875 11807
subst 11746 11776 11748 11804 11808
subst 11746 11748 11670 11774 11809
refl 11743
law 11811
subst 11745 11737 11670 11810 11812
+ 1 11740
= 11741 11814
spec 53 10388 1418
refl 11738
law 11817
subst 11815 10671 10388 11816 11818
subst 11742 11743 11731 11813 11819
* 10366 289
+ 11739 10698
= 11821 11822
* 2457 8
* 2457 5
+ 11825 10607
= 11824 11826
all 11827
spec 74 10388 1418
spec 11828 51 11829
spec 11823 5875 11830
subst 11730 11738 11731 11820 11831
subst 11730 11731 11684 11736 11832
refl 11727
law 11834
subst 11729 11721 11684 11833 11835
+ 1 11724
= 11725 11837
= 11723 1
* 51 5875
+ 2377 11840
* 51 5696
+ 2377 11842
= 11843 1
+ 51 11840
+ 51 11842
= 11846 289
spec 56 5875 1418
refl 11845
law 11849
subst 11847 11840 5875 11848 11850
+ 1 11842
= 11843 11852
refl 11841
law 11854
subst 11853 2377 51 2378 11855
subst 11844 11845 11679 11851 11856
* 51 289
+ 2377 55
= 11858 11859
spec 11146 51 11147
spec 11860 5875 11861
subst 11839 11841 11679 11857 11862
refl 11722
law 11864
subst 11838 11720 11679 11863 11865
subst 11726 11727 11685 11836 11866
* 11681 1
+ 55 10698
= 11868 11869
spec 5870 10388 5871
spec 11870 11679 11871
subst 11683 11722 11685 11867 11872
subst 11683 11685 11673 11719 11873
* 11678 459
* 11681 5662
= 11876 11868
= 5662 1
+ 5875 51
+ 1 5696
= 11697 11880
spec 15 5875 1418
spec 11881 51 11882
s 5875
= 1 5700
= 5700 1
+ 5875 0
s 11887
= 5720 193
add0 5875
law 11890
refl 11888
law 11892
subst 11889 11887 5875 11891 11893
addS 5875 0
law 11895
subst 11886 11888 11884 11894 11896
refl 11879
law 11898
subst 11885 11879 11884 11897 11899
= 5662 193
refl 459
law 11902
subst 11901 70 5875 11792 11903
subst 11878 11884 11879 11900 11904
subst 11878 11879 11679 11883 11905
refl 11875
law 11907
subst 11877 459 11679 11906 11908
* 1 5662
= 11675 11910
= 11674 1
+ 10388 51
spec 11734 51 11735
s 10388
+ 10366 51
= 1 11916
= 11916 1
+ 10388 0
s 11919
+ 10366 0
s 11921
= 11922 193
add0 10388
law 11924
refl 11920
law 11926
subst 11923 11919 10388 11925 11927
addS 10388 0
law 11929
subst 11918 11920 11915 11928 11930
refl 11913
law 11932
subst 11917 11913 11915 11931 11933
= 11674 193
spec 11790 5 11791
refl 464
law 11937
subst 11935 69 10388 11936 11938
subst 11912 11915 11913 11934 11939
subst 11912 11913 11678 11914 11940
refl 465
law 11942
subst 11911 464 11678 11941 11943
subst 11677 11875 11680 11909 11944
subst 11677 11680 11673 11874 11945
subst 11676 465 11673 11946 11943
+ 11672 51
+ 5696 10366
+ 11686 11949
+ 11950 51
= 11951 1
+ 51 11671
+ 11670 11953
+ 11686 289
+ 51 11695
= 11955 11956
* 17 10392
+ 11958 8
+ 11958 1
+ 5 11960
= 11959 11961
all 11962
spec 34 11670 1418
spec 11963 51 11964
spec 11957 11671 11965
+ 11671 51
+ 11670 11967
+ 11949 51
+ 11686 11969
= 11970 11695
= 11969 1
+ 5875 11678
+ 5696 289
= 11974 11711
spec 11703 51 11704
spec 11975 10388 11976
+ 5875 11913
+ 5696 11916
= 11979 11697
refl 11978
law 11981
subst 11980 11913 11678 11914 11982
+ 11949 1
+ 5696 11732
= 11984 11985
+ 5701 5
+ 11987 1
= 11988 11700
all 11989
spec 23 5875 1418
spec 11990 10388 11991
spec 11986 51 11992
subst 11972 11978 11973 11983 11993
subst 11972 11973 11953 11977 11994
refl 11968
law 11996
subst 11971 11967 11953 11995 11997
+ 11950 1
+ 11686 11984
= 11999 12000
+ 11958 5
+ 12002 1
= 12003 11959
all 12004
spec 23 11670 1418
spec 12005 11671 12006
spec 12001 51 12007
subst 11952 11968 11954 11998 12008
subst 11952 11954 11673 11966 12009
s 11672
= 1 11951
+ 11672 0
s 12013
+ 11950 0
s 12015
= 12016 193
add0 11672
law 12018
refl 12014
law 12020
subst 12017 12013 11672 12019 12021
addS 11672 0
law 12023
subst 11952 12014 12011 12022 12024
refl 11948
law 12026
subst 12012 11948 12011 12025 12027
= 11666 193
= 11665 1
* 1 10388
+ 12031 5
+ 1 12032
* 17 12033
* 5 10366
+ 12035 17
+ 5 12036
* 112 12037
= 12038 1
* 17 12032
+ 70 12040
* 112 12036
+ 148 12042
= 12043 1
+ 5875 12040
+ 5696 12042
= 12046 11697
= 12042 1
* 17 12031
+ 12049 69
* 112 12035
+ 12051 406
= 12052 1
+ 11670 69
+ 11686 406
= 12055 11695
refl 12054
law 12057
subst 12056 69 10388 11936 12058
+ 1 406
= 12052 12060
= 12051 1
* 17 10388
* 1 12063
* 5 11043
= 12065 59
= 11043 1
* 10388 17
spec 11806 17 11807
* 69 17
= 11049 1036
refl 12070
law 12072
subst 12071 69 10388 11936 12073
= 1 11049
* 406 1
* 112 70
= 12076 12077
spec 10610 5 10611
spec 12078 17 12079
subst 12075 12070 12063 12080 12073
subst 12067 12070 12068 12074 12081
subst 12067 12068 11669 12069 12082
refl 12064
law 12084
subst 12066 12063 11669 12083 12085
* 5875 10388
spec 11784 10388 11785
* 70 10388
* 148 10366
= 12090 10367
refl 12089
law 12092
subst 12091 70 5875 11792 12093
= 1 12090
spec 11767 10388 11797
subst 12095 12089 12049 12096 12093
subst 12062 12089 12087 12094 12097
subst 12062 12087 12064 12088 12098
subst 12062 12064 11670 12086 12099
refl 12050
law 12101
subst 12061 12049 11670 12100 12102
subst 12053 12054 11684 12059 12103
+ 12035 1
* 112 12105
+ 12051 311
= 12106 12107
spec 10580 12031 10581
spec 12108 5 12109
subst 12048 12050 11684 12104 12110
refl 12045
law 12112
subst 12047 12040 11684 12111 12113
+ 1 12042
= 12043 12115
refl 12041
law 12117
subst 12116 70 5875 11792 12118
subst 12044 12045 11690 12114 12119
spec 10580 1 10581
spec 9776 12032 12121
subst 12039 12041 11690 12120 12122
subst 12039 11690 11672 11706 12123
= 11665 311
= 11664 1
+ 12032 1
+ 12036 5
= 12128 1
+ 12031 13
+ 12035 8
+ 5 12105
= 12131 12132
* 17 2457
+ 12134 8
+ 12134 1
+ 5 12136
= 12135 12137
all 12138
spec 34 12031 1418
spec 12139 1 12140
spec 12133 5 12141
+ 12031 8
+ 12035 18
= 12144 12105
refl 12143
law 12146
subst 12145 8 13 9958 12147
+ 12036 1
+ 12035 25
= 12149 12150
+ 12134 5
+ 12152 1
= 12153 12135
all 12154
spec 23 12031 1418
spec 12155 5 12156
spec 12151 1 12157
subst 12129 12143 12130 12148 12158
subst 12129 12130 12033 12142 12159
= 11664 13
= 11663 1
* 5 11679
* 17 5697
= 12164 1
+ 5 12031
spec 2556 12031 2557
* 5 5875
+ 1301 12168
* 17 5696
+ 9763 12170
= 12171 1
+ 5 12168
+ 17 12170
= 12174 25
= 12170 1
* 64 17
spec 10680 17 10681
* 59 17
* 69 112
= 12180 1036
refl 12179
law 12182
subst 12181 59 64 11760 12183
= 1 12180
spec 84 17 11770
subst 12185 12179 12168 12186 12183
subst 12176 12179 12177 12184 12187
subst 12176 12177 12031 12178 12188
refl 12173
law 12190
subst 12175 12168 12031 12189 12191
+ 1 12170
= 12171 12193
refl 12169
law 12195
subst 12194 1301 5 3983 12196
subst 12172 12173 12166 12192 12197
spec 9792 5875 9793
subst 12165 12169 12166 12198 12199
subst 12165 12166 12032 12167 12200
= 11663 70
refl 460
law 12203
subst 12202 459 11679 11906 12204
subst 12162 12163 12032 12201 12205
refl 461
law 12207
subst 12161 460 12032 12206 12208
subst 12126 12127 12033 12160 12209
refl 462
law 12211
subst 12125 461 12033 12210 12212
subst 12030 12034 11672 12124 12213
refl 463
law 12215
subst 12029 462 11672 12214 12216
subst 11667 12011 11948 12028 12217
subst 11667 11948 11673 12010 12218
subst 11667 11673 465 11947 12219
gen 12220
gen 12221
gen 12222
mp 469 11662 12223
intro 12224
* 6388 5
* 7012 1
s 12227
= 12226 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
= 58 252
imp 12236 89
all 12237
spec 7799 193 1418
spec 293 1 1418
mp 293 12239 12240
= 113 127
imp 12242 89
all 12243
imp 12244 89
imp 692 186
imp 7664 12246
spec 11319 17 11320
spec 12247 112 12248
+ 193 5
= 12250 17
spec 478 5 1418
+ 6 17
= 12253 1
+ 51 13
+ 168 5
= 1 12256
= 12256 1
+ 4230 5
= 12259 1
+ 51 18
= 12261 289
refl 11177
law 12263
subst 12262 8 13 9958 12264
+ 4230 1
+ 51 25
= 12266 12267
spec 11715 5 11716
spec 12268 1 12269
subst 12260 11177 12255 12265 12270
= 12256 13
refl 7
law 12273
subst 12272 6 2552 2586 12274
subst 12258 11713 12255 12271 12275
subst 12257 7 12255 12276 12274
+ 289 5
spec 11715 1 11716
spec 11714 5 12279
= 12253 42
= 6 1
spec 15 1 1418
spec 14 51 12283
= 1 2555
= 2555 1
+ 1 0
s 12287
= 2563 193
add0 1
law 12290
refl 12288
law 12292
subst 12289 12287 1 12291 12293
addS 1 0
law 12295
subst 12286 12288 193 12294 12296
refl 5707
law 12298
subst 12285 5707 193 12297 12299
subst 12282 5707 289 12284 12300
refl 12250
law 12302
subst 12281 193 289 12301 12303
subst 12254 12278 12255 12280 12304
subst 12254 12255 7 12277 12305
subst 12254 7 17 1418 12306
mp 12251 12252 12307
intro 12308
mp 480 12249 12309
mp 12245 12310 1418
mp 9104 12241 12311
* 7949 5
s 11585
= 12313 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
* 6388 1
* 6387 6387
* 6387 12323
s 12324
= 12322 12325
imp 12326 89
all 12327
= 289 6387
imp 12329 89
all 12330
imp 12331 89
spec 404 437 1418
= 289 625
imp 12334 89
all 12335
imp 12336 89
imp 302 12337
imp 9282 12338
spec 309 168 1418
spec 12339 252 12340
mp 9278 12341 9313
mp 2796 12342 1418
mp 12332 12333 12343
* 620 747
s 12345
* 12346 5
s 11570
= 12347 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
* 618 7948
* 5625 12356
+ 12357 5
* 7949 12358
= 12359 12314
imp 12360 89
all 12361
imp 12362 89
* 356 6387
* 1320 12364
+ 12365 1
spec 12353 12366 1418
* 6388 12366
* 7012 12365
s 12369
= 12368 12370
spec 12361 12365 1418
= 12359 1
* 6388 12365
+ 12374 12322
* 7949 12357
+ 12376 12313
= 12377 1
+ 12374 12325
* 7948 7948
* 7948 12380
s 12381
+ 12376 12382
= 12383 1
* 570 12365
s 12385
+ 12374 12386
* 6950 12357
s 12388
+ 12376 12389
= 12390 1
+ 6388 570
* 12392 12365
s 12393
+ 7949 6950
* 12395 12357
s 12396
* 1 12357
s 12398
= 12397 12399
= 1 7041
= 7041 1
+ 356 168
* 12403 569
s 12404
+ 618 356
* 12406 576
s 12407
= 12408 1
+ 6387 570
s 12410
= 1 12395
+ 7949 1
+ 7948 1
s 12414
= 12413 12415
spec 11 6387 1418
spec 12416 570 12417
refl 12392
law 12419
subst 12412 12392 12411 12418 12420
= 12408 193
* 12406 1
+ 628 361
= 12423 12424
+ 620 5
* 12426 1
+ 8549 59
= 12427 12428
all 12429
spec 80 356 1418
spec 12430 168 12431
spec 12425 569 12432
refl 12405
law 12434
subst 12422 12404 12410 12433 12435
subst 12409 12411 12392 12421 12436
s 4051
= 7041 12438
+ 356 17
s 12440
= 1 12406
addS 356 17
law 12443
refl 12403
law 12445
subst 12442 12403 12441 12444 12446
= 620 193
+ 618 112
= 1 12449
refl 12440
law 12451
subst 12450 12440 127 1418 12452
refl 618
law 12454
subst 12448 127 12440 12453 12455
subst 9929 12441 12403 12447 12456
refl 7012
law 12458
subst 12439 618 12403 12457 12459
subst 12402 12405 12392 12437 12460
subst 12401 7012 12392 12461 12459
refl 12394
law 12463
subst 12400 12392 7012 12462 12464
+ 12374 12385
s 12466
+ 12376 12388
s 12468
= 12469 193
= 1 12396
* 12395 1
* 7949 1
* 6950 1
+ 12473 12474
= 12472 12475
+ 12346 5
* 12477 1
* 12346 1
+ 12479 59
= 12478 12480
all 12481
spec 80 6388 1418
spec 12482 570 12483
spec 12476 12365 12484
refl 12393
law 12486
subst 12471 12393 12466 12485 12487
refl 12467
law 12489
subst 12470 12466 12393 12488 12490
addS 12374 12385
law 12492
subst 12391 12467 12394 12491 12493
subst 12391 12394 12370 12465 12494
+ 12376 193
= 12383 12496
= 1 12388
= 12388 1
* 168 1320
* 569 12364
* 12500 12501
* 576 12356
* 1 12503
= 12504 12381
* 356 5625
= 1 12506
= 12506 1
* 168 5
* 356 12509
* 356 17
* 618 12511
= 12512 628
refl 12510
law 12514
subst 12513 12509 569 1418 12515
+ 12035 5696
+ 10388 12517
+ 5 12518
= 1 12512
= 12512 1
+ 5 10388
* 4232 12522
* 4286 10371
= 12524 1
+ 12522 12517
+ 10371 1
+ 17 11732
= 12527 12528
spec 9667 10388 9668
spec 12529 12517 12530
* 51 12522
* 112 12522
+ 12532 12533
* 51 10371
* 127 10371
+ 12535 12536
= 12537 1
+ 12522 12533
+ 10371 12536
= 12540 12527
= 12536 1
+ 5696 12035
spec 5704 12035 5705
* 112 10388
+ 148 12545
* 127 10366
+ 146 12547
= 12548 1
+ 5696 12545
+ 5701 12547
= 12551 5702
= 12547 1
* 5 406
* 17 3890
= 12555 70
refl 12554
law 12557
subst 12556 406 10366 10750 12558
* 5696 17
* 5701 1
* 17 1830
= 12561 12562
spec 11768 112 11769
spec 12563 17 12564
* 148 17
* 146 112
= 12567 1036
refl 12566
law 12569
subst 12568 148 5696 5709 12570
= 1 12567
* 146 1
* 127 70
= 12573 12574
spec 4179 5 4180
spec 12575 17 12576
subst 12572 12566 12545 12577 12570
subst 12553 12566 12560 12571 12578
subst 12553 12560 12554 12565 12579
subst 12553 12554 12035 12559 12580
refl 12550
law 12582
subst 12552 12545 12035 12581 12583
+ 1 12547
= 12548 12585
refl 12546
law 12587
subst 12586 148 5696 5709 12588
subst 12549 12550 12543 12584 12589
* 127 25
+ 146 1830
= 12591 12592
* 252 8
+ 4175 2745
= 12594 12595
all 12596
spec 74 112 1418
spec 12597 5 12598
spec 12593 10388 12599
subst 12542 12546 12543 12590 12600
subst 12542 12543 12517 12544 12601
refl 12539
law 12603
subst 12541 12533 12517 12602 12604
+ 1 12536
= 12537 12606
= 12535 1
* 51 10388
+ 218 12609
+ 2521 11122
= 12611 1
+ 5 12609
+ 17 11122
= 12614 25
spec 56 10388 1418
refl 12613
law 12617
subst 12615 12609 10388 12616 12618
+ 1 11122
= 12611 12620
refl 12610
law 12622
subst 12621 218 5 2579 12623
subst 12612 12613 12522 12619 12624
spec 11142 10388 11148
subst 12608 12610 12522 12625 12626
refl 12534
law 12628
subst 12607 12532 12522 12627 12629
subst 12538 12539 12526 12605 12630
spec 5866 12522 5872
subst 12525 12534 12526 12631 12632
subst 12525 12526 12519 12531 12633
* 4232 12509
* 4286 12511
= 12636 5864
= 12511 1
* 4230 5
* 4232 17
= 12640 1
+ 218 69
+ 2521 406
= 12643 1
+ 5 69
+ 17 406
= 12646 25
refl 12645
law 12648
subst 12647 69 10388 11936 12649
= 12643 12060
refl 12642
law 12652
subst 12651 218 5 2579 12653
subst 12644 12645 12522 12650 12654
= 11222 11225
spec 5870 17 5871
spec 12656 5 12657
subst 12641 12642 12522 12655 12658
= 12511 5875
refl 12509
law 12661
subst 12660 168 4230 4276 12662
subst 12638 12639 12522 12659 12663
refl 12635
law 12665
subst 12637 12509 12522 12664 12666
* 1 12511
= 12512 12668
subst 12669 356 4232 5898 12515
subst 12521 12635 12523 12667 12670
subst 12521 12523 12519 12634 12671
subst 12520 12510 12519 12672 12515
* 4230 5843
+ 17 5701
* 4232 12675
= 12676 1
+ 10388 12035
+ 5843 12678
+ 10366 12134
+ 12675 12680
= 12681 1
+ 5696 12678
+ 5 12683
+ 5701 12680
+ 17 12685
= 12686 25
= 12685 1
+ 10388 12543
+ 5701 12134
+ 10366 12690
= 12691 11732
refl 12689
law 12693
subst 12692 12543 12517 12544 12694
+ 5701 11732
+ 10366 5702
= 12696 12697
+ 854 8
+ 854 1
+ 5 12700
= 12699 12701
all 12702
spec 34 5696 1418
spec 12703 10388 12704
spec 12698 12035 12705
subst 12688 12689 12518 12695 12706
refl 12684
law 12708
subst 12687 12683 12518 12707 12709
+ 12675 1
+ 17 5702
= 12711 12712
spec 9667 5696 9668
spec 12713 12678 12714
subst 12682 12684 12519 12710 12715
* 51 5843
* 17 5843
+ 12717 12718
* 51 12675
* 112 12675
+ 12720 12721
= 12722 1
+ 5843 12718
+ 12675 12721
= 12725 12711
= 12721 1
+ 69 12170
* 112 5701
+ 406 12729
= 12730 1
+ 10388 12170
+ 10366 12729
= 12733 11732
= 12729 1
* 10388 112
spec 11806 112 11807
* 406 127
= 12738 4164
refl 12180
law 12740
subst 12739 69 10388 11936 12741
= 1 12738
spec 12078 112 12079
subst 12743 12180 12170 12744 12741
subst 12735 12180 12736 12742 12745
subst 12735 12736 12035 12737 12746
refl 12732
law 12748
subst 12734 12170 12035 12747 12749
+ 1 12729
= 12730 12751
refl 12728
law 12753
subst 12752 69 10388 11936 12754
subst 12731 12732 12678 12750 12755
* 112 25
+ 406 311
= 12757 12758
spec 10580 5 10581
spec 12759 5696 12760
subst 12727 12728 12678 12756 12761
refl 12724
law 12763
subst 12726 12718 12678 12762 12764
+ 1 12721
= 12722 12766
= 12720 1
+ 218 11842
* 51 5701
+ 2521 12770
= 12771 1
+ 5 11842
+ 17 12770
= 12774 25
spec 56 5696 1418
refl 12773
law 12777
subst 12775 11842 5696 12776 12778
+ 1 12770
= 12771 12780
refl 12769
law 12782
subst 12781 218 5 2579 12783
subst 12772 12773 5843 12779 12784
spec 11142 5696 11148
subst 12768 12769 5843 12785 12786
refl 12719
law 12788
subst 12767 12717 5843 12787 12789
subst 12723 12724 12679 12765 12790
spec 12656 5843 12657
subst 12677 12719 12679 12791 12792
subst 12677 12679 12519 12716 12793
* 4230 1320
* 4232 5625
= 12796 11222
refl 12795
law 12798
subst 12797 1320 5843 5902 12799
* 1 5625
= 12506 12801
refl 12500
law 12803
subst 12802 168 4230 4276 12804
subst 12508 12795 12674 12800 12805
subst 12508 12674 12519 12794 12806
subst 12508 12519 12510 12673 12807
subst 12508 12510 6387 12516 12808
subst 12507 12500 6387 12809 12804
* 7948 1
= 12811 12381
= 1 12503
= 12503 1
* 569 356
* 12815 6387
* 576 618
* 12817 7948
* 1 7948
= 12818 12819
* 576 1
= 12821 4051
spec 66 569 1418
spec 12822 356 12823
refl 12816
law 12825
subst 12820 12815 6387 12824 12826
= 1 12818
* 12817 1
* 576 628
= 12829 12830
* 747 5
* 12832 1
* 747 59
= 12833 12834
all 12835
spec 86 569 1418
spec 12836 356 12837
spec 12831 6387 12838
subst 12828 12816 12501 12839 12826
subst 12814 12816 12323 12827 12840
refl 12501
law 12842
subst 12813 12501 12323 12841 12843
refl 12324
law 12845
subst 12812 12323 12501 12844 12846
subst 12505 6387 12500 12810 12847
* 5625 1
* 6950 12849
* 12506 12821
= 12850 12851
* 6996 59
* 747 1
* 625 12854
= 12853 12855
all 12856
* 5047 59
* 1009 70
= 12858 12859
all 12860
all 12861
spec 412 168 1418
spec 12862 569 12863
spec 12857 1320 12864
spec 12852 12364 12865
subst 12499 12502 12324 12848 12866
refl 12385
law 12868
subst 12498 12385 12324 12867 12869
refl 12379
law 12871
subst 12497 12324 12385 12870 12872
subst 12384 12387 12370 12495 12873
+ 12376 1
= 12377 12875
refl 12375
law 12877
subst 12876 12322 12325 1418 12878
subst 12378 12379 12370 12874 12879
+ 12357 1
* 7949 12881
+ 12376 12473
= 12882 12883
* 12346 8
+ 12347 12479
= 12885 12886
all 12887
spec 74 6388 1418
spec 12888 12365 12889
spec 12884 1 12890
subst 12373 12375 12370 12880 12891
mp 12371 12372 12892
intro 12893
mp 12363 12367 12894
intro 12895
mp 12355 1418 12896
intro 12897
gen 12898
mp 12328 12344 12899
intro 12900
dne 12901
mp 12321 1418 12902
intro 12903
gen 12904
mp 12238 12312 12905
intro 12906
dne 12907
mp 12235 1418 12908
intro 12909
gen 12910
mp 435 1418 12911
intro 12912
dne 12913
intro 12914
intro 12915
intro 12916
intro 12917
gen 12918
gen 12919
gen 12920
gen 12921
mp 458 12225 12922
intro 12923
* 3890 69
= 12925 1
* 112 83
* 112 69
* 127 12928
= 12929 1
* 112 10679
* 146 148
= 1 12932
spec 12575 70 12576
refl 408
law 12935
subst 12933 408 12931 12934 12936
= 12929 1830
= 12928 1
* 17 148
= 1 12940
= 12940 1
= 12940 70
refl 10679
law 12944
subst 12943 70 5875 11792 12945
subst 12942 12168 12031 12189 12946
subst 12941 10679 12031 12947 12945
* 17 64
= 12545 1
* 1 69
= 12554 59
refl 12951
law 12953
subst 12952 69 10388 11936 12954
* 5875 5
spec 11784 5 11785
* 70 5
= 12566 5875
refl 12958
law 12960
subst 12959 70 5875 11792 12961
= 1 12566
spec 11767 5 11797
subst 12963 12958 12949 12964 12961
subst 12950 12958 12956 12962 12965
subst 12950 12956 12951 12957 12966
subst 12950 12951 12031 12955 12967
= 12928 311
refl 83
law 12970
subst 12969 59 64 11760 12971
subst 12939 12949 12031 12968 12972
subst 12939 12031 10679 12948 12973
refl 12927
law 12975
subst 12938 83 10679 12974 12976
subst 12930 12931 408 12937 12977
spec 11058 59 11059
subst 12926 12927 408 12978 12979
gen 12980
gen 12981
gen 12982
gen 12983
mp 413 12924 12984
intro 12985
spec 395 1 1418
mp 302 12987 1418
* 168 1
* 17 11668
s 12990
= 12989 12991
imp 12992 89
all 12993
imp 12994 89
s 59
* 6 12996
= 12997 399
spec 12993 12996 1418
s 64
* 193 13000
* 1 1
* 1 13002
s 13003
= 13001 13004
subst 1815 5 193 1418 4148
* 6 5
s 13007
* 6629 13008
= 13009 1
+ 13002 13003
+ 13002 13011
+ 13002 13012
+ 1 13013
+ 1 13014
+ 1 13015
+ 51 13016
+ 51 13017
* 193 193
* 193 13019
s 13020
* 6 6
* 6 13022
s 13023
= 1 13024
= 13024 1
+ 13017 51
+ 397 398
+ 397 13028
+ 397 13029
+ 5 13030
+ 5 13031
+ 5 13032
+ 51 13033
+ 13034 51
= 13035 1
+ 13016 51
+ 51 13037
+ 13033 51
+ 51 13039
= 13040 289
= 13039 1
+ 51 13015
+ 1 13043
spec 11178 13015 11180
+ 13015 51
+ 1 13046
+ 13032 51
+ 5 13048
= 13049 8
= 13048 1
+ 51 13014
+ 1 13052
spec 11178 13014 11180
+ 13014 51
+ 1 13055
+ 13031 51
+ 5 13057
= 13058 8
= 13057 1
+ 51 13013
+ 1 13061
spec 11178 13013 11180
+ 13013 51
+ 1 13064
+ 13030 51
+ 5 13066
= 13067 8
= 13066 1
+ 51 13012
+ 13002 13070
+ 397 289
+ 397 1
+ 51 13073
= 13072 13074
+ 11668 8
+ 11668 1
+ 5 13077
= 13076 13078
all 13079
spec 34 13002 1418
spec 13080 51 13081
spec 13075 13012 13082
+ 13012 51
+ 13002 13084
+ 13029 51
+ 397 13086
= 13087 13073
= 13086 1
+ 51 13011
+ 13002 13090
spec 13075 13011 13082
+ 13011 51
+ 13002 13093
+ 13028 51
+ 397 13095
= 13096 13073
= 13095 1
+ 51 13003
+ 13002 13099
spec 13075 13003 13082
+ 13003 51
+ 13002 13102
+ 398 51
+ 397 13104
= 13105 13073
+ 398 1
+ 1 398
= 13107 13108
spec 15 13003 1418
spec 13109 51 13110
refl 13103
law 13112
subst 13106 13102 13099 13111 13113
+ 13028 1
+ 397 13107
= 13115 13116
+ 11668 5
+ 13118 1
= 13119 13076
all 13120
spec 23 13002 1418
spec 13121 13003 13122
spec 13117 51 13123
subst 13098 13103 13100 13114 13124
subst 13098 13100 13090 13101 13125
refl 13094
law 13127
subst 13097 13093 13090 13126 13128
+ 13029 1
+ 397 13115
= 13130 13131
spec 13121 13011 13122
spec 13132 51 13133
subst 13089 13094 13091 13129 13134
subst 13089 13091 13070 13092 13135
refl 13085
law 13137
subst 13088 13084 13070 13136 13138
+ 13030 1
+ 397 13130
= 13140 13141
spec 13121 13012 13122
spec 13142 51 13143
subst 13069 13085 13071 13139 13144
subst 13069 13071 13061 13083 13145
refl 13065
law 13147
subst 13068 13064 13061 13146 13148
+ 13031 1
+ 5 13140
= 13150 13151
spec 22 13013 9710
spec 13152 51 13153
subst 13060 13065 13062 13149 13154
subst 13060 13062 13052 13063 13155
refl 13056
law 13157
subst 13059 13055 13052 13156 13158
+ 13032 1
+ 5 13150
= 13160 13161
spec 22 13014 9710
spec 13162 51 13163
subst 13051 13056 13053 13159 13164
subst 13051 13053 13043 13054 13165
refl 13047
law 13167
subst 13050 13046 13043 13166 13168
+ 13033 1
+ 5 13160
= 13170 13171
spec 22 13015 9710
spec 13172 51 13173
subst 13042 13047 13044 13169 13174
subst 13042 13044 13017 13045 13175
refl 13038
law 13177
subst 13041 13037 13017 13176 13178
+ 13034 1
+ 51 13170
= 13180 13181
spec 11715 13016 11716
spec 13182 51 13183
subst 13036 13038 13018 13179 13184
s 13017
= 1 13035
+ 13017 0
s 13188
+ 13034 0
s 13190
= 13191 193
add0 13017
law 13193
refl 13189
law 13195
subst 13192 13188 13017 13194 13196
addS 13017 0
law 13198
subst 13036 13189 13186 13197 13199
refl 13027
law 13201
subst 13187 13027 13186 13200 13202
= 13024 193
= 13023 1
+ 1 13002
+ 1 13206
+ 51 13207
* 289 13208
+ 5 397
+ 5 13210
+ 51 13211
* 2552 13212
= 13213 1
+ 1 13012
+ 13208 13215
+ 5 13029
+ 13212 13217
= 13218 1
+ 13207 13215
+ 51 13220
+ 13211 13217
+ 51 13222
= 13223 289
= 13222 1
+ 13206 13215
+ 1 13226
+ 13210 13217
+ 5 13228
= 13229 8
= 13228 1
+ 13002 13215
+ 1 13232
+ 397 13217
+ 5 13234
= 13235 8
+ 397 8
+ 5 13073
= 13237 13238
spec 13080 1 13081
spec 13239 13012 13240
refl 13233
law 13242
subst 13236 13232 13014 13241 13243
+ 13210 1
= 13245 13238
spec 22 13002 9710
spec 13246 13215 13247
subst 13231 13233 13015 13244 13248
refl 13227
law 13250
subst 13230 13226 13015 13249 13251
+ 13211 1
+ 5 13245
= 13253 13254
spec 22 13206 9710
spec 13255 13215 13256
subst 13225 13227 13016 13252 13257
refl 13221
law 13259
subst 13224 13220 13016 13258 13260
+ 13212 1
+ 51 13253
= 13262 13263
spec 11715 13207 11716
spec 13264 13215 13265
subst 13219 13221 13017 13261 13266
* 51 13208
* 1 13208
+ 13268 13269
* 51 13212
* 5 13212
+ 13271 13272
= 13273 1
+ 13208 13269
+ 13212 13272
= 13276 13262
= 13272 1
* 1 13207
+ 52 13279
* 5 13211
+ 1301 13281
= 13282 1
+ 1 13279
+ 5 13281
= 13285 8
= 13281 1
* 1 13206
+ 13002 13288
* 5 13210
+ 397 13290
= 13291 13073
* 5 8
+ 397 59
= 13293 13294
spec 73 1 9813
spec 13295 13002 13296
refl 13289
law 13298
subst 13292 13288 13011 13297 13299
spec 13295 13206 13296
subst 13287 13289 13012 13300 13301
refl 13284
law 13303
subst 13286 13279 13012 13302 13304
+ 1 13281
= 13282 13306
refl 13280
law 13308
subst 13307 52 1 9821 13309
subst 13283 13284 13215 13305 13310
spec 9828 13207 9829
subst 13278 13280 13215 13311 13312
refl 13275
law 13314
subst 13277 13269 13215 13313 13315
+ 1 13272
= 13273 13317
= 13271 1
* 51 13207
+ 2377 13320
* 51 13211
+ 2377 13322
= 13323 1
+ 51 13320
+ 51 13322
= 13326 289
= 13322 1
* 51 13206
+ 55 13329
* 51 13210
+ 218 13331
= 13332 1
+ 1 13329
+ 5 13331
= 13335 8
= 13331 1
* 51 13002
+ 55 13338
* 51 397
+ 218 13340
= 13341 1
+ 1 13338
+ 5 13340
= 13344 8
spec 56 13002 1418
refl 13343
law 13347
subst 13345 13338 13002 13346 13348
+ 1 13340
= 13341 13350
refl 13339
law 13352
subst 13351 55 1 2456 13353
subst 13342 13343 13206 13349 13354
spec 11146 1 11147
spec 11145 13002 13356
subst 13337 13339 13206 13355 13357
refl 13334
law 13359
subst 13336 13329 13206 13358 13360
+ 1 13331
= 13332 13362
refl 13330
law 13364
subst 13363 55 1 2456 13365
subst 13333 13334 13207 13361 13366
spec 11145 13206 13356
subst 13328 13330 13207 13367 13368
refl 13325
law 13370
subst 13327 13320 13207 13369 13371
+ 1 13322
= 13323 13373
refl 13321
law 13375
subst 13374 2377 51 2378 13376
subst 13324 13325 13208 13372 13377
spec 11860 13207 11861
subst 13319 13321 13208 13378 13379
refl 13270
law 13381
subst 13318 13268 13208 13380 13382
subst 13274 13275 13216 13316 13383
spec 5870 1 5871
spec 5869 13208 13385
subst 13214 13270 13216 13384 13386
subst 13214 13216 13017 13267 13387
* 289 13019
* 2552 13022
= 13390 5867
= 13022 1
* 289 289
* 2552 2552
= 13394 1
+ 289 13206
spec 11714 13206 12279
* 1 289
+ 11858 13398
* 51 2552
* 5 2552
+ 13400 13401
= 13402 1
+ 289 13398
+ 2552 13401
= 13405 11713
= 13401 1
+ 52 13002
+ 1301 397
+ 1 397
= 13409 13410
refl 13408
law 13412
subst 13411 52 1 9821 13413
spec 9828 1 9829
subst 13407 13408 13206 13414 13415
refl 13404
law 13417
subst 13406 13398 13206 13416 13418
+ 1 13401
= 13402 13420
= 13400 1
+ 2377 218
= 13423 1
+ 51 55
+ 51 218
= 13426 289
refl 13425
law 13428
subst 13427 55 1 2456 13429
+ 1 218
= 13423 13431
refl 11859
law 13433
subst 13432 2377 51 2378 13434
subst 13424 13425 289 13430 13435
spec 11860 1 11861
subst 13422 11859 289 13436 13437
refl 13399
law 13439
subst 13421 11858 289 13438 13440
subst 13403 13404 13396 13419 13441
spec 5869 289 13385
subst 13395 13399 13396 13442 13443
subst 13395 13396 13208 13397 13444
* 289 193
* 2552 6
= 13447 5867
refl 13446
law 13449
subst 13448 193 289 12301 13450
* 1 6
= 13022 13452
refl 13019
law 13454
subst 13453 193 289 12301 13455
subst 13392 13446 13393 13451 13456
subst 13392 13393 13208 13445 13457
refl 13389
law 13459
subst 13391 13019 13208 13458 13460
* 1 13022
= 13023 13462
refl 13020
law 13464
subst 13463 193 289 12301 13465
subst 13205 13389 13209 13461 13466
subst 13205 13209 13017 13388 13467
refl 13021
law 13469
subst 13204 13020 13017 13468 13470
subst 13026 13186 13027 13203 13471
subst 13026 13027 13018 13185 13472
subst 13025 13021 13018 13473 13470
+ 51 289
+ 51 13206
* 13475 13476
+ 51 2552
+ 51 13210
* 13478 13479
= 13480 1
+ 1 13215
+ 51 13482
+ 13476 13483
+ 5 13217
+ 51 13485
+ 13479 13486
= 13487 1
+ 13206 13483
+ 51 13489
+ 13210 13486
+ 51 13491
= 13492 289
= 13491 1
+ 13002 13483
+ 1 13495
+ 397 13486
+ 5 13497
= 13498 8
= 13497 1
+ 13002 13482
+ 51 13501
+ 397 13485
+ 51 13503
= 13504 289
= 13503 1
spec 13239 13215 13240
subst 13506 13233 13015 13244 13507
refl 13502
law 13509
subst 13505 13501 13015 13508 13510
spec 13075 13482 13082
subst 13500 13502 13043 13511 13512
refl 13496
law 13514
subst 13499 13495 13043 13513 13515
spec 13246 13483 13247
subst 13494 13496 13044 13516 13517
subst 13494 13044 13017 13045 13518
refl 13490
law 13520
subst 13493 13489 13017 13519 13521
+ 13479 1
+ 51 13245
= 13523 13524
spec 11715 13206 11716
spec 13525 13483 13526
subst 13488 13490 13018 13522 13527
* 51 13476
* 289 13476
+ 13529 13530
* 51 13479
* 2552 13479
+ 13532 13533
= 13534 1
+ 13476 13530
+ 13479 13533
= 13537 13523
= 13533 1
+ 1 13011
+ 13476 13540
+ 5 13028
+ 13479 13542
= 13543 1
+ 13206 13540
+ 51 13545
+ 13210 13542
+ 51 13547
= 13548 289
= 13547 1
+ 13002 13540
+ 1 13551
+ 397 13542
+ 5 13553
= 13554 8
spec 13239 13011 13240
refl 13552
law 13557
subst 13555 13551 13215 13556 13558
spec 13246 13540 13247
subst 13550 13552 13482 13559 13560
refl 13546
law 13562
subst 13549 13545 13482 13561 13563
spec 13525 13540 13526
subst 13544 13546 13483 13564 13565
* 1 13476
+ 13529 13567
* 5 13479
+ 13532 13569
= 13570 1
+ 13476 13567
+ 13479 13569
= 13573 13523
= 13569 1
+ 52 13288
+ 1301 13290
= 13577 1
+ 1 13288
+ 5 13290
= 13580 8
refl 13579
law 13582
subst 13581 13288 13011 13297 13583
+ 1 13290
= 13577 13585
refl 13576
law 13587
subst 13586 52 1 9821 13588
subst 13578 13579 13540 13584 13589
spec 9828 13206 9829
subst 13575 13576 13540 13590 13591
refl 13572
law 13593
subst 13574 13567 13540 13592 13594
+ 1 13569
= 13570 13596
= 13532 1
+ 2377 13329
+ 2377 13331
= 13600 1
+ 51 13329
+ 51 13331
= 13603 289
refl 13602
law 13605
subst 13604 13329 13206 13358 13606
= 13600 13362
refl 13599
law 13609
subst 13608 2377 51 2378 13610
subst 13601 13602 13476 13607 13611
spec 11860 13206 11861
subst 13598 13599 13476 13612 13613
refl 13568
law 13615
subst 13597 13529 13476 13614 13616
subst 13571 13572 13541 13595 13617
spec 5869 13476 13385
subst 13539 13568 13541 13618 13619
subst 13539 13541 13483 13566 13620
refl 13536
law 13622
subst 13538 13530 13483 13621 13623
+ 1 13533
= 13534 13625
refl 13531
law 13627
subst 13626 13529 13476 13614 13628
subst 13535 13536 13484 13624 13629
* 13478 1
+ 55 5867
= 13631 13632
spec 5870 289 5871
spec 13633 13476 13634
subst 13481 13531 13484 13630 13635
subst 13481 13484 13018 13528 13636
* 193 1
s 13638
* 13475 13639
* 13478 13008
= 13641 13631
= 13008 1
+ 13206 51
+ 13210 51
= 13645 1
+ 51 13002
+ 1 13647
spec 11178 13002 11180
+ 13002 51
+ 1 13650
+ 397 51
+ 5 13652
= 13653 8
= 13073 13410
spec 15 13002 1418
spec 13655 51 13656
refl 13651
law 13658
subst 13654 13650 13647 13657 13659
spec 13246 51 13247
subst 13646 13651 13648 13660 13661
subst 13646 13648 13476 13649 13662
s 13206
= 1 13645
+ 13206 0
s 13666
+ 13210 0
s 13668
= 13669 193
add0 13206
law 13671
refl 13667
law 13673
subst 13670 13666 13206 13672 13674
addS 13206 0
law 13676
subst 13646 13667 13664 13675 13677
refl 13644
law 13679
subst 13665 13644 13664 13678 13680
= 13008 193
= 13007 1
* 289 1
* 2552 5
= 13685 1
+ 55 13002
+ 218 397
= 13688 13410
refl 13687
law 13690
subst 13689 55 1 2456 13691
spec 5869 1 13385
subst 13686 13687 13206 13692 13693
= 13007 64
refl 13638
law 13696
subst 13695 193 289 12301 13697
subst 13683 13684 13206 13694 13698
refl 13639
law 13700
subst 13682 13638 13206 13699 13701
subst 13643 13664 13644 13681 13702
subst 13643 13644 13476 13663 13703
refl 13640
law 13705
subst 13642 13639 13476 13704 13706
* 1 13008
= 13009 13708
s 193
= 6629 1
+ 289 51
+ 2552 51
= 13713 1
+ 51 5707
+ 51 2555
= 13716 289
refl 13715
law 13718
subst 13717 5707 289 12284 13719
spec 11714 51 12279
subst 13714 13715 13475 13720 13721
s 289
= 1 13713
+ 289 0
s 13725
+ 2552 0
s 13727
= 13728 193
add0 289
law 13730
refl 13726
law 13732
subst 13729 13725 289 13731 13733
addS 289 0
law 13735
subst 13714 13726 13723 13734 13736
refl 13712
law 13738
subst 13724 13712 13723 13737 13739
= 6629 193
refl 13710
law 13742
subst 13741 193 289 12301 13743
subst 13711 13723 13712 13740 13744
subst 13711 13712 13475 13722 13745
* 13710 13639
refl 13747
law 13748
subst 13709 13710 13475 13746 13749
subst 13010 13640 13477 13707 13750
subst 13010 13477 13018 13637 13751
subst 13010 13018 13021 13474 13752
subst 13005 193 5 13006 13753
mp 12998 12999 13754
intro 13755
mp 12995 1418 13756
intro 13757
gen 13758
mp 196 12988 13759
intro 13760
dne 13761
intro 13762
gen 13763
mp 405 12986 13764
intro 13765
spec 198 1 1418
mp 302 3284 1418
mp 1788 13768 3293
intro 13769
mp 192 13767 13770
intro 13771
gen 13772
mp 396 13766 13773
intro 13774
imp 383 89
all 13776
= 8342 17
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 673 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
* 193 5
spec 373 13788 1418
spec 13787 17 13789
imp 681 89
all 13791
imp 13792 89
spec 13791 1 1418
imp 8349 681
* 438 1
+ 13796 5
= 13797 569
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 6117 13802
imp 13803 89
imp 13804 6126
all 13805
= 376 576
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 242 13811
imp 13812 89
= 576 244
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 242 13818
imp 13819 89
imp 13813 13820
all 13821
all 13822
spec 387 112 1418
spec 13823 17 13824
spec 13806 5 13825
spec 13795 1 13826
mp 383 13827 1418
mp 251 13794 13828
intro 13829
mp 13793 1418 13830
intro 13831
gen 13832
mp 13777 13790 13833
intro 13834
dne 13835
gen 13836
gen 13837
gen 13838
mp 394 13775 13839
intro 13840
mp 382 1418 8488
intro 13842
dne 13843
mp 242 1418 13844
mp 380 1418 1418
intro 13846
intro 13847
mp 382 1418 13848
intro 13849
dne 13850
spec 521 1 1418
= 252 1
= 1 8501
subst 13854 376 127 1418 8512
subst 13853 376 244 8513 13855
mp 245 13852 13856
intro 13857
mp 523 1418 13858
intro 13859
gen 13860
mp 379 13851 13861
intro 13862
dne 13863
mp 248 13845 13864
intro 13865
intro 13866
gen 13867
gen 13868
gen 13869
gen 13870
mp 388 13841 13871
intro 13872
= 362 168
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 360 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 372 13883
all 13884
= 7 168
imp 13886 89
all 13887
imp 13888 89
+ 12989 5
= 13890 0
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 13889 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
ind 372
+ 58 0
= 13902 0
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 293 13907
imp 13908 89
spec 13898 0 1418
mp 293 1418 12240
* 193 0
+ 13912 0
= 13913 0
spec 13904 0 1418
* 6 0
+ 13916 0
= 13917 1
mul0 193
law 13919
add0 13912
law 13921
subst 13918 13912 0 13920 13922
mp 13914 13915 13923
intro 13924
mp 13906 13911 13925
intro 13926
mp 13909 13910 13927
intro 13928
mp 13900 13901 13929
+ 628 5
= 13931 356
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 11341 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
mp 366 1418 1418
intro 13942
intro 13943
mp 368 1418 13944
intro 13945
dne 13946
+ 8549 5
= 13948 618
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 11428 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
= 6 356
imp 13959 89
= 6326 618
imp 13961 89
all 13962
imp 13963 89
+ 628 168
= 13965 356
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13964 13970
imp 13971 89
spec 13956 6 1418
imp 2548 89
= 6331 5
imp 13975 89
all 13976
imp 13977 89
imp 13974 13978
imp 1509 13979
spec 210 6 1418
spec 13980 356 13981
mp 7680 13982 1418
mp 13960 13983 1418
mp 13964 1418 13984
+ 361 6
= 13986 168
spec 13967 1 1418
+ 625 168
= 13989 1
s 362
s 8534
= 13992 193
refl 13991
law 13994
subst 13993 362 17 1418 13995
addS 361 5
law 13997
subst 13990 13991 168 13996 13998
mp 13987 13988 13999
intro 14000
mp 13969 13985 14001
intro 14002
mp 13972 13973 14003
intro 14004
mp 13958 1418 14005
intro 14006
+ 628 0
= 14008 356
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
imp 9282 14013
imp 14014 89
spec 13956 0 1418
spec 293 112 1418
mp 9282 1418 14017
* 356 193
+ 14019 0
= 14020 168
spec 14010 193 1418
+ 8967 0
= 14023 1
+ 361 356
= 8813 1
+ 64 1
+ 64 168
= 14027 14028
= 1 618
= 1 168
refl 6
law 14032
subst 14031 6 356 1418 14033
refl 356
law 14035
subst 14030 356 6 14034 14036
+ 58 6
refl 14038
law 14039
subst 14029 6 356 14037 14040
subst 14026 13986 168 13999 14041
mulS 356 1
law 14043
add0 14019
law 14045
subst 14024 14019 14025 14044 14046
subst 14024 14025 168 14042 14047
mp 14021 14022 14048
intro 14049
mp 14012 14018 14050
intro 14051
mp 14015 14016 14052
intro 14053
mp 13958 1418 14054
intro 14055
mp 13960 14007 14056
intro 14057
dne 14058
mp 13958 1418 14059
intro 14060
gen 14061
mp 365 13947 14062
intro 14063
dne 14064
intro 14065
mp 368 1418 8704
intro 14067
dne 14068
mp 360 14066 14069
mp 13941 1418 14070
intro 14071
gen 14072
mp 371 1418 14073
intro 14074
dne 14075
intro 14076
gen 14077
mp 13885 13930 14078
gen 14079
mp 374 13873 14080
intro 14081
= 8 356
imp 14083 89
all 14084
imp 14085 89
imp 14086 341
imp 302 14087
all 14088
imp 14089 345
imp 14090 89
imp 14091 89
imp 302 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 353 14097
all 14098
= 8 0
imp 14100 89
all 14101
imp 14102 89
imp 14103 341
imp 302 14104
all 14105
imp 14106 200
imp 14107 89
imp 14108 89
imp 302 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
ind 353
= 59 168
imp 14116 89
all 14117
imp 14118 89
imp 14103 14119
imp 302 14120
all 14121
imp 102 89
imp 14122 14123
imp 14124 89
imp 14125 89
imp 293 14126
imp 14127 89
spec 14112 193 1418
= 289 0
imp 14130 89
all 14131
imp 14132 89
spec 181 0 1418
spec 2725 1 2726
spec 2724 0 14135
mp 302 14136 1418
mp 14103 14137 1418
mp 14133 14134 14138
intro 14139
dne 14140
intro 14141
intro 14142
gen 14143
mp 14122 1418 14144
mp 102 14145 8324
intro 14146
mp 14125 13911 14147
intro 14148
mp 14128 14129 14149
intro 14150
mp 14114 14115 14151
= 8 618
imp 14153 89
all 14154
imp 14155 89
imp 14156 341
imp 302 14157
all 14158
imp 692 89
imp 14159 14160
imp 14161 89
imp 14162 89
imp 302 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
* 5 168
= 289 14169
imp 14170 89
all 14171
imp 14172 89
* 17 356
= 59 14174
imp 14175 89
all 14176
imp 14177 89
imp 14086 14178
imp 302 14179
all 14180
= 113 14169
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 14181 14186
imp 14187 89
imp 14188 89
imp 14173 14189
imp 14190 89
spec 14166 13452 1418
= 289 168
imp 14193 89
all 14194
imp 14195 89
spec 308 6 5010
mp 302 14197 1418
spec 293 5 1418
mp 14196 14198 14199
mp 14173 1418 14200
imp 14031 89
= 70 112
imp 14203 89
all 14204
imp 14205 89
= 70 148
imp 14207 89
all 14208
imp 14209 89
imp 14206 14210
spec 322 1 1418
spec 321 5 14212
spec 14211 168 14213
imp 421 473
imp 302 14215
spec 14216 1 1418
mp 302 14217 1418
spec 324 17 11551
spec 209 168 9058
mp 14086 14220 1418
mp 14202 14221 1418
mp 360 14219 14222
mp 337 14218 14223
mp 341 14214 14224
mp 14178 1418 14225
intro 14226
= 64 14169
spec 14176 5 1418
= 5875 14174
subst 1400 1 168 1418 3292
* 1 356
= 361 14232
spec 66 168 1418
spec 14233 5 14234
subst 14230 168 1 14231 14235
mp 14228 14229 14236
intro 14237
mp 14178 1418 14238
intro 14239
mp 14202 14227 14240
intro 14241
dne 14242
intro 14243
intro 14244
gen 14245
mp 14181 1418 14246
= 8 14169
imp 14248 89
all 14249
imp 14250 89
spec 4918 1 4919
spec 9223 13452 14252
mp 121 14253 1418
spec 332 1 1418
spec 331 6 14255
mp 14196 14256 14199
mp 14251 14254 14257
mp 14185 14247 14258
intro 14259
mp 14188 14201 14260
intro 14261
mp 14191 14192 14262
intro 14263
intro 14264
mp 121 1418 1418
intro 14266
intro 14267
mp 346 1418 14268
intro 14269
dne 14270
mp 121 14265 14271
intro 14272
mp 344 1418 1418
intro 14274
intro 14275
mp 346 1418 14276
intro 14277
dne 14278
mp 344 14273 14279
intro 14280
mp 347 1418 1418
intro 14282
intro 14283
mp 349 1418 14284
intro 14285
dne 14286
mp 347 14281 14287
intro 14288
mp 349 1418 7642
intro 14290
dne 14291
mp 302 14289 14292
intro 14293
mp 350 14294 1418
mp 14168 1418 14295
intro 14296
gen 14297
mp 352 1418 14298
intro 14299
dne 14300
intro 14301
gen 14302
mp 14099 14152 14303
gen 14304
mp 355 14082 14305
intro 14306
+ 9763 1
= 14308 69
imp 14309 89
all 14310
imp 14311 89
= 25 9763
imp 14313 89
all 14314
imp 14315 89
= 113 2393
imp 14317 89
all 14318
imp 14319 89
+ 2393 1
= 14321 5
imp 14322 89
all 14323
imp 14324 89
imp 14325 121
imp 14320 14326
spec 9224 1301 9225
spec 14327 59 14328
= 5 1301
spec 9065 1301 9066
= 1 9763
refl 1301
law 14333
subst 14332 1301 5 3983 14334
mp 14330 14331 14335
mp 14316 14329 14336
= 14321 148
imp 14338 89
all 14339
imp 14340 89
imp 302 14341
imp 11363 14342
= 147 2626
imp 14344 89
all 14345
imp 14346 89
imp 108 14347
imp 9274 14348
all 14349
= 3148 112
imp 14351 89
all 14352
imp 14353 89
= 2591 148
imp 14355 89
all 14356
imp 14357 89
imp 108 14358
imp 14354 14359
all 14360
all 14361
spec 157 5 1418
spec 14362 5 14363
spec 14350 51 14364
spec 14343 1 14365
mp 2633 14366 2737
mp 302 14367 1418
mp 14312 14337 14368
intro 14369
gen 14370
gen 14371
mp 333 14307 14372
intro 14373
+ 2559 1
= 14375 2555
imp 14376 89
all 14377
imp 14378 89
= 4311 18
imp 14380 89
all 14381
imp 14382 89
imp 14383 9221
all 14384
spec 166 5 1418
spec 14385 1 14386
spec 164 51 14387
= 169 2555
imp 14389 89
all 14390
imp 14391 89
= 14375 168
imp 14393 89
all 14394
imp 14395 89
+ 4262 1
= 14397 356
imp 14398 89
all 14399
imp 14400 89
= 14397 5
imp 14402 89
all 14403
imp 14404 89
imp 1509 14405
imp 14401 14406
+ 4298 1
= 14408 17
imp 14409 89
all 14410
imp 14411 89
= 14408 5
imp 14413 89
all 14414
imp 14415 89
imp 108 14416
imp 14412 14417
all 14418
spec 125 2555 1418
spec 14419 6 14420
spec 14407 5707 14421
= 2555 6
imp 2561 14405
spec 110 2555 1418
spec 14424 6 14425
subst 14031 6 2552 2586 14033
subst 2561 2552 6 14427 2558
mp 14423 14426 14428
mp 14396 14422 14429
= 7 2555
imp 14431 89
all 14432
imp 14433 89
= 722 168
imp 14435 89
all 14436
imp 14437 89
imp 186 1509
imp 14438 14439
spec 2516 193 2518
spec 14440 5707 14441
mp 173 14442 1418
= 193 5707
imp 12282 186
spec 110 193 1418
spec 14445 5707 14446
subst 12285 5707 289 12284 12299
subst 12282 289 5707 14448 12301
mp 14444 14447 14449
mp 14434 14443 14450
mp 14392 14430 14451
mp 14379 14388 14452
intro 14453
gen 14454
gen 14455
mp 326 14374 14456
intro 14457
= 1830 406
imp 14459 89
all 14460
imp 14461 89
* 112 64
= 14463 69
spec 14460 64 1418
* 127 10388
= 14466 1
* 311 5
* 2626 17
= 14469 5875
refl 14468
law 14471
subst 14470 311 17 1418 14472
= 1 14469
spec 4174 5 4181
subst 14474 14468 14463 14475 14472
subst 14467 14468 69 14473 14476
mp 14464 14465 14477
intro 14478
mp 14462 1418 14479
intro 14480
gen 14481
mp 314 1418 14482
intro 14483
dne 14484
intro 14485
gen 14486
gen 14487
gen 14488
mp 323 14458 14489
intro 14490
+ 2377 1
= 14492 69
imp 14493 89
all 14494
imp 14495 89
= 289 2377
imp 14497 89
all 14498
imp 14499 89
= 14492 5
imp 14501 89
all 14502
imp 14503 89
imp 14504 302
imp 14500 14505
spec 2725 2377 2726
spec 14506 59 14507
= 51 2377
imp 1776 302
spec 110 51 1418
spec 14510 2377 14511
= 1 2377
refl 2377
law 14514
subst 14513 2377 51 2378 14515
mp 14509 14512 14516
mp 14500 14508 14517
= 14492 148
imp 14519 89
all 14520
imp 14521 89
imp 302 14522
imp 550 14523
= 9293 2626
imp 14525 89
all 14526
imp 14527 89
imp 108 14528
imp 417 14529
all 14530
spec 9308 5 9309
spec 14531 51 14532
spec 14524 1 14533
mp 298 14534 1418
mp 302 14535 1418
mp 14496 14518 14536
intro 14537
intro 14538
gen 14539
gen 14540
mp 310 14491 14541
intro 14542
imp 97 293
spec 175 0 1418
spec 14544 1 14545
mp 97 14546 4930
gen 14547
mp 294 14543 14548
intro 14549
= 51 225
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 223 14555
imp 14556 89
= 51 244
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 242 14562
imp 14563 89
s 2517
+ 14565 1
= 14566 258
imp 14567 89
all 14568
imp 14569 89
+ 263 2517
= 51 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
imp 14564 14578
imp 236 14579
all 14580
all 14581
imp 14557 89
imp 14582 14583
imp 14584 89
imp 14585 89
imp 14557 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
spec 285 51 1418
s 2377
= 217 14593
imp 14594 89
all 14595
imp 14596 89
* 1 14593
+ 14598 51
= 51 14599
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 14597 14604
imp 14605 89
* 168 51
s 14607
= 7 14608
imp 14609 89
all 14610
imp 14611 89
* 1 14608
+ 14613 5
= 51 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14612 14619
imp 14620 89
+ 5715 1
* 256 51
s 14623
= 14622 14624
imp 14625 89
all 14626
imp 14627 89
* 1 14624
+ 14629 5696
= 51 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14628 14635
imp 14636 89
imp 14621 14637
imp 236 14638
all 14639
all 14640
imp 14606 89
imp 14641 14642
imp 14643 89
imp 14644 89
imp 14606 14645
imp 14646 89
spec 14589 51 1418
+ 216 0
= 14649 14593
spec 14595 0 1418
= 14649 1
+ 51 51
= 1 14593
= 14593 1
= 1 14653
= 14653 1
+ 51 0
s 14658
= 14659 193
add0 51
law 14661
refl 14659
law 14663
subst 14660 14658 51 14662 14664
addS 51 0
law 14666
subst 14657 14659 216 14665 14667
refl 14653
law 14669
subst 14656 14653 216 14668 14670
= 14593 193
refl 14593
law 14673
subst 14672 2377 51 2378 14674
subst 14655 216 14653 14671 14675
subst 14654 14593 14653 14676 14674
+ 14653 0
add0 14653
law 14679
= 14649 12287
refl 14649
law 14682
subst 14681 216 14653 14671 14683
subst 14652 14678 14653 14680 14684
subst 14652 14653 14593 14677 14685
mp 14650 14651 14686
intro 14687
mp 14597 1418 14688
* 0 14593
+ 14690 51
= 51 14691
spec 14601 0 1418
= 1 14691
= 14691 1
+ 0 51
spec 3 51 1418
= 14691 5707
= 14690 1
* 0 14653
spec 49 14653 1418
= 14690 48
refl 14690
law 14703
subst 14702 14593 14653 14676 14704
subst 14699 14700 0 14701 14705
refl 14691
law 14707
subst 14698 14690 0 14706 14708
subst 14695 14696 51 14697 14709
subst 14694 14691 51 14710 14708
mp 14692 14693 14711
intro 14712
mp 14603 14689 14713
intro 14714
mp 14606 1418 14715
mp 14641 1418 7731
mp 14606 14717 14715
intro 14718
mp 14644 14716 14719
intro 14720
mp 14647 14648 14721
intro 14722
mp 14591 14592 14723
intro 14724
gen 14725
mp 288 14550 14726
intro 14727
spec 2516 1 2518
spec 11318 5 14729
spec 6610 1 6611
mp 108 14731 1418
mp 187 14732 1418
mp 186 14730 14733
mp 204 14734 1418
mp 7713 7714 14735
intro 14736
dne 14737
intro 14738
intro 14739
gen 14740
gen 14741
mp 215 14728 14742
intro 14743
mp 192 13767 1418
spec 899 1 1418
+ 618 5
= 14747 1
= 1 133
refl 135
law 14750
subst 14749 135 17 1418 14751
subst 1818 17 135 14752 1880
= 14747 128
+ 51 4258
+ 112 193
+ 127 6
= 1 14757
= 14757 1
+ 127 2552
= 14760 1
+ 51 4310
= 14762 289
spec 5879 1 5880
refl 4289
law 14765
subst 14763 113 4258 14764 14766
+ 127 289
+ 51 128
= 14768 14769
spec 10156 51 10157
spec 14770 1 14771
subst 14761 4289 14755 14767 14772
= 14757 128
refl 14756
law 14775
subst 14774 193 289 12301 14776
subst 14759 4288 14755 14773 14777
subst 14758 14756 14755 14778 14776
+ 4232 1
+ 4286 5
= 14781 1
+ 4286 1
= 14783 14769
spec 11715 112 11716
spec 14784 1 14785
subst 14782 4289 14755 14767 14786
= 14747 13
refl 722
law 14789
subst 14788 356 4232 5898 14790
subst 14748 14780 14755 14787 14791
subst 14748 14755 14756 14779 14792
subst 14754 193 5 13006 14793
subst 14748 135 17 14753 14794
mp 11313 14746 14795
intro 14796
mp 901 1418 14797
intro 14798
gen 14799
mp 196 14745 14800
intro 14801
dne 14802
mp 11316 1418 14803
intro 14804
= 112 113
subst 14806 0 1 3293 3994
subst 5520 25 5 1418 14807
mp 37 1418 14808
intro 14809
dne 14810
mp 11316 1418 14811
intro 14812
mp 192 14805 14813
intro 14814
dne 14815
mp 11316 1418 14816
intro 14817
gen 14818
mp 107 1418 14819
intro 14820
dne 14821
intro 14822
intro 14823
gen 14824
gen 14825
mp 211 14744 14826
intro 14827
= 8 168
imp 14829 89
all 14830
imp 14831 89
imp 894 14832
all 14833
imp 206 14834
all 14835
imp 97 89
imp 14837 14103
all 14838
ind 206
mp 97 1418 4930
intro 14841
dne 14842
intro 14843
gen 14844
mp 14839 14840 14845
= 25 356
imp 14847 89
all 14848
imp 14849 89
spec 175 1 1418
spec 174 17 14851
imp 14160 421
spec 14853 1 1418
= 619 6
imp 14855 89
all 14856
imp 14857 89
imp 692 14858
spec 175 17 1418
spec 14859 1 14860
mp 121 14861 1418
subst 1517 193 5 13006 14862
mp 11316 1418 14863
intro 14864
mp 345 14854 14865
mp 337 14852 14866
subst 14156 193 5 13006 14867
mp 14850 1418 14868
intro 14869
gen 14870
mp 196 14745 14871
intro 14872
dne 14873
mp 14832 1418 14874
intro 14875
spec 97 6 1418
subst 14086 0 1 3293 14877
mp 14832 1418 14878
intro 14879
mp 192 14876 14880
intro 14881
dne 14882
intro 14883
gen 14884
intro 14885
gen 14886
mp 14836 14846 14887
mp 207 14828 14888
intro 14889
= 193 0
imp 14891 89
= 6 193
imp 14893 89
all 14894
imp 14895 89
imp 14892 14896
imp 198 14897
all 14898
= 0 0
imp 14900 89
= 0 193
imp 14902 89
all 14903
imp 14904 89
imp 14901 14905
ind 198
mp 14900 1418 1797
intro 14908
dne 14909
intro 14910
mp 14906 14907 14911
= 193 193
spec 14894 1 1418
refl 193
law 14915
mp 14913 14914 14916
intro 14917
intro 14918
intro 14919
gen 14920
mp 14899 14912 14921
mp 199 14890 14922
intro 14923
mp 186 14730 1418
spec 109 5 1816
subst 1815 5 1 1418 4148
mp 1400 14926 14927
mp 204 14925 14928
mp 7713 7714 14929
intro 14930
intro 14931
gen 14932
gen 14933
mp 190 14924 14934
intro 14935
nz 1
law 14937
+ 5 193
= 14939 2562
+ 1 6
= 14941 12287
= 6 0
imp 14942 14943
+ 1 168
= 14945 13
= 168 5
imp 14946 14947
all 14948
spec 46 193 1418
spec 14949 0 14950
spec 14944 5 14951
+ 17 6
= 14953 1
= 1 2564
refl 2562
law 14956
subst 14955 2562 5 2568 14957
subst 12258 5 2562 14958 1418
+ 17 2552
= 14960 1
+ 17 289
= 14962 12267
spec 10000 51 10001
spec 14963 1 14964
subst 14961 11177 12255 12265 14965
= 14953 25
refl 14939
law 14968
subst 14967 193 289 12301 14969
subst 14954 11176 12255 14966 14970
subst 14954 12255 7 12277 14971
subst 14954 7 2562 14959 14972
mp 14940 14952 14973
mp 14891 14938 14974
mp 89 1418 14975
intro 14976
gen 14977
mp 179 1418 14978
intro 14979
dne 14980
intro 14981
gen 14982
mp 182 14936 14983
intro 14984
spec 14436 1 1418
+ 356 5
= 14987 193
= 1 135
refl 25
law 14990
subst 14989 25 5 1418 14991
subst 1815 5 25 14992 4148
= 14987 1
+ 51 42
s 25
s 135
= 1 14997
= 14997 1
+ 42 51
+ 5 112
+ 15001 51
= 15002 1
+ 1 4230
spec 11178 17 11180
+ 1 2559
+ 5 4262
= 15007 8
refl 15006
law 15009
subst 15008 2559 4230 4261 15010
+ 15001 1
= 15012 9998
spec 22 17 9710
spec 15013 51 15014
subst 15003 15006 15004 15011 15015
subst 15003 15004 14995 15005 15016
s 42
= 1 15002
+ 42 0
s 15020
+ 15001 0
s 15022
= 15023 193
add0 42
law 15025
refl 15021
law 15027
subst 15024 15020 42 15026 15028
addS 42 0
law 15030
subst 15003 15021 15018 15029 15031
refl 15000
law 15033
subst 15019 15000 15018 15032 15034
= 14997 193
spec 4259 1 4260
refl 14996
law 15038
subst 15036 25 42 15037 15039
subst 14999 15018 15000 15035 15040
subst 14999 15000 14995 15017 15041
subst 14998 14996 14995 15042 15039
+ 4232 5
= 15044 1
+ 51 135
= 15046 289
refl 12267
law 15048
subst 15047 25 42 15037 15049
= 14780 4289
spec 11715 17 11716
spec 15051 1 15052
subst 15045 12267 14995 15050 15053
= 14987 13
refl 169
law 15056
subst 15055 168 4230 4276 15057
subst 14994 12266 14995 15054 15058
subst 14994 14995 14996 15043 15059
subst 14988 25 5 14993 15060
mp 170 14986 15061
intro 15062
mp 14438 1418 15063
intro 15064
gen 15065
mp 107 1418 15066
intro 15067
dne 15068
intro 15069
gen 15070
gen 15071
mp 176 14985 15072
intro 15073
spec 130 1 1418
+ 113 5
= 15076 18
= 4311 113
= 4310 112
imp 15078 15079
= 7166 8
= 7165 5
imp 15081 15082
all 15083
spec 40 113 1418
spec 15084 17 15085
spec 15080 5 15086
+ 4310 17
= 15088 1
+ 1 15001
+ 133 5
= 1 15091
= 15091 1
+ 4225 5
= 15094 1
+ 5 4258
spec 32 112 10016
+ 17 4310
= 15098 25
refl 9998
law 15100
subst 15099 113 4258 14764 15101
+ 4225 1
+ 17 128
= 15103 15104
spec 9667 112 9668
spec 15105 1 15106
subst 15095 9998 15096 15102 15107
subst 15095 15096 15090 15097 15108
= 15091 13
spec 5879 5 5880
refl 159
law 15112
subst 15110 135 15001 15111 15113
subst 15093 15012 15090 15109 15114
subst 15092 159 15090 15115 15113
+ 4258 5
+ 5 127
+ 15118 17
= 15119 1
+ 1 135
+ 5 133
= 15122 8
refl 15121
law 15124
subst 15123 135 15001 15111 15125
+ 15118 1
= 15127 4292
spec 22 112 9710
spec 15128 5 15129
subst 15120 15121 15090 15126 15130
= 15088 42
refl 15076
law 15133
subst 15132 113 4258 14764 15134
subst 15089 15117 15090 15131 15135
subst 15089 15090 159 15116 15136
subst 15089 159 18 1418 15137
mp 15077 15087 15138
mp 114 15075 15139
intro 15140
mp 132 1418 15141
intro 15142
gen 15143
mp 162 1418 15144
intro 15145
dne 15146
intro 15147
gen 15148
gen 15149
gen 15150
mp 167 15074 15151
intro 15152
= 5787 146
imp 15154 89
all 15155
imp 15156 89
= 5799 1129
imp 15158 89
all 15159
imp 15160 89
+ 5696 1830
+ 1129 15162
= 15163 146
spec 15159 15162 1418
+ 5701 64
+ 4073 15166
= 15167 1036
= 1 9554
refl 532
law 15170
subst 15169 532 127 1418 15171
subst 8503 127 532 15172 8505
* 9554 5
+ 5701 15174
+ 4073 15175
* 9554 1
= 15176 15177
= 1 4310
refl 113
law 15180
subst 15179 113 17 1418 15181
subst 1818 17 113 15182 1880
= 15176 1
+ 5696 854
+ 2746 15185
+ 64 15186
* 532 113
* 9554 4310
= 1 15189
= 15189 1
+ 5 252
* 15192 4258
+ 17 569
* 15194 15118
= 15195 1
+ 64 5696
+ 2746 854
+ 15197 15198
+ 10388 5701
+ 915 6060
+ 15200 15201
= 15202 1
+ 5696 15198
+ 64 15204
+ 5701 15201
+ 10388 15206
= 15207 10405
+ 5701 9637
+ 915 5702
= 15209 15210
spec 12703 2746 12704
spec 15211 854 15212
refl 15205
law 15214
subst 15208 15204 15186 15213 15215
+ 15200 1
+ 10388 5702
= 15217 15218
spec 10515 5696 10516
spec 15219 15198 15220
subst 15203 15205 15187 15216 15221
* 5 4258
* 252 4258
+ 15223 15224
* 17 15118
* 569 15118
+ 15226 15227
= 15228 1
+ 15197 15224
+ 15200 15227
= 15231 15217
= 15227 1
+ 2745 1129
+ 2634 4073
= 15235 1
+ 2746 1129
+ 915 4073
= 15238 9637
spec 10227 112 10228
refl 15237
law 15241
subst 15239 1129 854 15240 15242
+ 1 4073
= 15235 15244
refl 15234
law 15246
subst 15245 2745 2746 10229 15247
subst 15236 15237 15198 15243 15248
* 569 8
+ 2634 10226
= 15250 15251
* 576 8
+ 2642 12821
= 15253 15254
all 15255
spec 74 252 1418
spec 15256 1 15257
spec 15252 112 15258
subst 15233 15234 15198 15249 15259
refl 15230
law 15261
subst 15232 15224 15198 15260 15262
+ 1 15227
= 15228 15264
= 15226 1
+ 59 5696
+ 69 5701
= 15268 5703
refl 15267
law 15270
subst 15269 59 64 11760 15271
spec 9777 1 9778
spec 72 112 15273
subst 15266 15267 15197 15272 15274
refl 15225
law 15276
subst 15265 15223 15197 15275 15277
subst 15229 15230 15199 15263 15278
* 15194 1
+ 70 10226
= 15280 15281
* 135 1
+ 311 59
= 15283 15284
all 15285
spec 80 5 1418
spec 15286 252 15287
spec 15282 4258 15288
subst 15196 15225 15199 15279 15289
subst 15196 15199 15187 15222 15290
* 15192 113
* 15194 4310
= 15293 15280
refl 15292
law 15295
subst 15294 113 4258 14764 15296
* 1 4310
= 15189 15298
spec 9869 5 9870
refl 15188
law 15301
subst 15299 532 15192 15300 15302
subst 15191 15292 15193 15297 15303
subst 15191 15193 15187 15291 15304
subst 15190 15188 15187 15305 15302
+ 2746 5696
+ 64 15307
+ 854 15308
+ 915 5701
+ 10388 15310
+ 6060 15311
= 15312 1
+ 854 15307
+ 64 15314
+ 6060 15310
+ 10388 15316
= 15317 10405
= 15316 1
+ 854 5696
+ 2746 15320
+ 6060 5701
+ 915 15322
= 15323 9637
+ 6060 1
+ 1 6060
= 15325 15326
spec 15 854 1418
spec 15327 5696 15328
refl 15321
law 15330
subst 15324 15320 15185 15329 15331
+ 6060 9637
+ 915 15325
= 15333 15334
+ 6087 8
+ 6087 1
+ 5 15337
= 15336 15338
all 15339
spec 34 854 1418
spec 15340 2746 15341
spec 15335 5696 15342
subst 15319 15321 15186 15332 15343
refl 15315
law 15345
subst 15318 15314 15186 15344 15346
+ 6060 10405
+ 10388 15325
= 15348 15349
spec 15340 64 15341
spec 15350 15307 15351
subst 15313 15315 15187 15347 15352
* 532 1
+ 5696 15354
+ 854 15355
+ 6060 15175
= 15357 15325
= 15175 1
+ 64 2746
+ 5696 15360
+ 10388 915
+ 5701 15362
= 15363 1
+ 5696 2746
+ 64 15365
+ 5701 915
+ 10388 15367
= 15368 10405
spec 5704 2746 5705
refl 15366
law 15371
subst 15369 15365 15307 15370 15372
+ 5701 10405
= 15374 15218
spec 12703 64 12704
spec 15375 2746 15376
subst 15364 15366 15308 15373 15377
= 15175 5702
= 15174 1
* 15192 1
* 15194 5
= 15382 1
+ 59 2745
+ 69 2634
= 15385 1
+ 64 2745
+ 10388 2634
= 15388 10405
refl 15387
law 15390
subst 15389 2745 2746 10229 15391
= 15385 10233
refl 15384
law 15394
subst 15393 59 64 11760 15395
subst 15386 15387 15360 15392 15396
spec 15282 1 15288
subst 15383 15384 15360 15397 15398
= 15174 64
refl 15354
law 15401
subst 15400 532 15192 15300 15402
subst 15380 15381 15360 15399 15403
refl 15355
law 15405
subst 15379 15354 15360 15404 15406
subst 15359 15361 15308 15378 15407
refl 15356
law 15409
subst 15358 15355 15308 15408 15410
+ 1 15175
= 15176 15412
+ 1129 15355
refl 15414
law 15415
subst 15413 1129 854 15240 15416
subst 15184 15356 15309 15411 15417
subst 15184 15309 15187 15353 15418
subst 15184 15187 15188 15306 15419
subst 15178 113 17 15183 15420
subst 15168 532 127 15173 15421
mp 15164 15165 15422
intro 15423
mp 15161 1418 15424
intro 15425
gen 15426
mp 116 1418 15427
intro 15428
dne 15429
mp 15157 1418 15430
intro 15431
gen 15432
mp 131 1418 15433
intro 15434
dne 15435
intro 15436
intro 15437
gen 15438
gen 15439
gen 15440
gen 15441
mp 158 15153 15442
intro 15443
+ 4222 1
= 15445 133
imp 15446 89
all 15447
imp 15448 89
+ 1132 1
= 15450 4222
imp 15451 89
all 15452
imp 15453 89
+ 4222 8
= 15455 133
spec 15452 8 1418
+ 1132 18
= 15458 4258
+ 9554 1
= 15458 15460
= 15458 1
+ 5 4283
+ 1 15463
+ 532 113
+ 9554 4310
= 1 15466
= 15466 1
+ 15192 4258
+ 15194 15118
= 15470 1
+ 1 4283
+ 5 15472
spec 32 4283 10016
+ 252 4258
+ 5 15475
+ 569 15118
+ 17 15477
= 15478 25
= 15477 1
+ 1 4222
+ 5 1132
= 15482 8
spec 9869 112 9870
refl 15481
law 15485
subst 15483 4222 4283 15484 15486
+ 576 8
+ 5 3223
= 15488 15489
all 15490
spec 34 252 1418
spec 15491 1 15492
spec 4250 112 15493
subst 15480 15481 15472 15487 15494
refl 15476
law 15496
subst 15479 15475 15472 15495 15497
+ 15194 1
+ 17 3180
= 15499 15500
spec 9667 252 9668
spec 15501 4258 15502
subst 15471 15476 15473 15498 15503
subst 15471 15473 15464 15474 15504
+ 15192 113
+ 15194 4310
= 15507 15499
refl 15506
law 15509
subst 15508 113 4258 14764 15510
+ 1 4310
= 15466 15512
refl 15465
law 15514
subst 15513 532 15192 15300 15515
subst 15468 15506 15469 15511 15516
subst 15468 15469 15464 15505 15517
subst 15467 15465 15464 15518 15515
+ 4283 13
+ 127 569
+ 15521 9719
= 15522 1
+ 1 15192
+ 112 15524
+ 5 15194
+ 127 15526
= 15527 1
+ 112 15192
+ 1 15529
+ 127 15194
+ 5 15531
= 15532 8
+ 127 25
= 15534 15104
spec 10156 5 10157
spec 15535 252 15536
refl 15530
law 15538
subst 15533 15529 15463 15537 15539
spec 4293 15192 10164
subst 15528 15530 15464 15540 15541
+ 252 13
+ 112 15543
+ 569 9719
+ 127 15545
= 15546 128
= 15545 1
+ 1 532
+ 5 9554
= 15550 8
refl 15549
law 15552
subst 15551 532 15192 15300 15553
spec 4250 5 15493
subst 15548 15549 15524 15554 15555
refl 15544
law 15557
subst 15547 15543 15524 15556 15558
+ 15521 1
+ 127 3180
= 15560 15561
+ 532 1
= 15563 10153
all 15564
spec 23 112 1418
spec 15565 252 15566
spec 15562 13 15567
subst 15523 15544 15525 15559 15568
subst 15523 15525 15464 15542 15569
+ 4283 8
+ 15521 18
= 15572 15560
refl 15571
law 15574
subst 15573 8 13 9958 15575
+ 1 18
= 15458 15577
refl 15455
law 15579
subst 15578 4222 4283 15484 15580
subst 15462 15571 15520 15576 15581
subst 15462 15520 15464 15570 15582
subst 15462 15464 15465 15519 15583
subst 15461 113 17 15183 15584
subst 15459 532 127 15173 15585
mp 15456 15457 15586
intro 15587
mp 15454 1418 15588
intro 15589
gen 15590
mp 116 1418 15591
intro 15592
dne 15593
mp 15449 1418 15594
intro 15595
gen 15596
mp 131 1418 15597
intro 15598
dne 15599
intro 15600
intro 15601
gen 15602
gen 15603
gen 15604
gen 15605
mp 145 15444 15606
intro 15607
= 4291 17
spec 14352 8 1418
+ 252 18
= 15611 1
= 15611 13
= 1 7165
subst 15614 4310 112 1418 7299
refl 112
law 15616
subst 11506 112 4310 15615 15617
+ 1 15118
+ 7165 5
= 1 15620
= 15620 1
+ 7478 5
= 15623 1
+ 5 5878
spec 32 127 10016
+ 17 532
= 15627 25
spec 4239 1 4240
refl 4292
law 15630
subst 15628 128 5878 15629 15631
+ 7478 1
+ 17 3148
= 15633 15634
spec 9667 127 9668
spec 15635 1 15636
subst 15624 4292 15625 15632 15637
subst 15624 15625 15619 15626 15638
= 15620 13
spec 4239 5 4240
refl 4311
law 15642
subst 15640 4310 15118 15641 15643
subst 15622 15127 15619 15639 15644
subst 15621 4311 15619 15645 15643
+ 127 13
+ 252 9719
= 15648 1
+ 5 7165
= 15650 8
refl 15512
law 15652
subst 15651 4310 15118 15641 15653
spec 4251 1 4252
spec 10155 5 15655
subst 15649 15512 15619 15654 15656
= 15611 3148
refl 4291
law 15659
subst 15658 8 13 9958 15660
subst 15612 15647 15619 15657 15661
subst 15612 15619 4311 15646 15662
subst 15613 4310 112 15618 15663
subst 15612 113 17 15183 15664
mp 15609 15610 15665
intro 15666
mp 14354 1418 15667
intro 15668
gen 15669
mp 116 1418 15670
intro 15671
dne 15672
mp 9221 1418 15673
intro 15674
gen 15675
mp 116 1418 15676
intro 15677
dne 15678
intro 15679
intro 15680
gen 15681
gen 15682
gen 15683
mp 126 15608 15684
intro 15685
= 2562 1
spec 106 0 1418
= 2564 1
subst 15689 5 1 1418 2568
mp 15687 15688 15690
intro 15691
intro 15692
gen 15693
gen 15694
mp 111 15686 15695
intro 15696
= 5707 193
spec 100 51 1418
= 1 6
subst 15700 193 289 12301 14916
subst 12286 289 193 15701 12284
mp 15698 15699 15702
intro 15703
gen 15704
mp 103 15697 15705
intro 15706
spec 95 1 1418
spec 3 1 1418
mp 3 15708 15709
intro 15710
gen 15711
mp 98 15707 15712
intro 15713
= 12287 1
spec 90 0 1418
mp 15715 15716 12291
intro 15717
gen 15718
mp 93 15714 15719
intro 15720
* 69 193
* 5 193
* 17 15723
= 15722 15724
imp 84 15725
all 15726
* 59 0
* 5 2189
= 15728 15729
ind 84
* 69 0
= 15732 1
= 4945 70
= 1 1363
refl 2189
law 15736
subst 15735 2189 0 2260 15737
refl 1363
law 15739
subst 15734 0 2189 15738 15740
= 1 4945
mul0 5
law 15743
subst 15742 1363 0 15744 15740
subst 1788 1363 15729 15741 15745
mul0 59
law 15747
subst 15733 0 15729 15746 15748
mp 15730 15731 15749
* 406 6
= 15751 1
+ 82 69
* 406 5
+ 15754 406
= 15755 1
+ 83 69
+ 12928 406
= 15758 1
+ 59 5
* 17 15760
+ 69 17
* 112 15762
= 15763 311
* 17 6
= 1 15765
mulS 5 1
law 15767
refl 15723
law 15769
subst 15766 15723 15760 15768 15770
refl 15761
law 15772
subst 15764 15760 15723 15771 15773
= 1 15763
+ 69 1
* 112 15776
+ 12928 311
= 15777 15778
spec 10580 59 10581
spec 15779 5 15780
subst 15775 15761 15757 15781 15773
subst 15759 15761 15724 15774 15782
= 15755 12060
refl 15753
law 15785
subst 15784 82 83 1418 15786
subst 15756 15757 15724 15783 15787
mulS 69 1
law 15789
subst 15752 15753 15724 15788 15790
intro 15791
gen 15792
mp 15727 15750 15793
gen 15794
gen 15795
mp 87 15721 15796
intro 15797
+ 112 17
* 15799 5
= 15800 1
* 1 18
* 5 15799
= 15803 1
+ 5875 64
+ 5696 10388
= 15806 1
+ 70 64
+ 148 10388
= 15809 4889
spec 66 1 1418
spec 65 5 15811
refl 15808
law 15813
subst 15810 64 59 15812 15814
+ 1 10388
= 15806 15816
spec 65 17 15811
refl 15805
law 15819
subst 15817 5875 70 15818 15820
subst 15807 15808 77 15815 15821
* 5 113
+ 5696 59
= 15823 15824
spec 73 17 9813
spec 15825 5 15826
subst 15804 15805 77 15822 15827
* 15799 1
* 1 15799
= 15829 15830
spec 66 18 1418
spec 15831 1 15832
subst 15801 15802 77 15828 15833
gen 15834
gen 15835
gen 15836
mp 81 15798 15837
intro 15838
* 17 14939
* 17 193
+ 69 15841
= 15840 15842
imp 72 15843
all 15844
* 5 12287
+ 59 1363
= 15846 15847
ind 72
* 17 2562
= 15850 1
= 69 1
+ 59 0
+ 69 0
= 15854 15776
refl 15853
law 15856
subst 15855 0 1363 15745 15857
= 1 15854
add0 59
law 15860
subst 15859 15853 59 15861 15857
subst 15852 15853 15847 15858 15862
= 15850 70
refl 15846
law 15865
subst 15864 12287 1 12291 15866
subst 15851 59 15847 15863 15867
mp 15848 15849 15868
* 112 14953
= 15870 1
* 17 9
s 18
* 112 15873
= 15874 1
+ 68 17
* 112 18
+ 15877 112
= 15878 1
+ 71 17
+ 406 148
+ 15881 112
= 15882 1
+ 70 17
+ 69 15884
+ 148 112
+ 406 15886
+ 406 1
= 15887 15888
* 112 6
= 1 15890
mulS 17 1
law 15892
refl 15841
law 15894
subst 15891 15841 15884 15893 15895
refl 15885
law 15897
subst 15889 15884 15841 15896 15898
+ 15881 1
+ 406 4889
= 15900 15901
+ 3890 5
+ 15903 1
+ 3890 8
= 15904 15905
all 15906
spec 23 69 1418
spec 15907 70 15908
spec 15902 17 15909
subst 15883 15885 15842 15899 15910
= 15878 4258
refl 15876
law 15913
subst 15912 68 71 1418 15914
subst 15879 15880 15842 15911 15915
mulS 17 8
law 15917
subst 15875 15876 15842 15916 15918
= 15870 311
addS 5 1
law 15921
refl 15840
law 15923
subst 15920 14939 9 15922 15924
subst 15871 15872 15842 15919 15925
intro 15926
gen 15927
mp 15845 15869 15928
gen 15929
gen 15930
mp 75 15839 15931
intro 15932
= 15723 13788
imp 65 15934
all 15935
= 2189 48
ind 65
= 1363 1
* 0 5
= 1 15940
spec 49 1 1418
refl 48
law 15943
subst 15941 48 0 15942 15944
subst 15939 0 48 15945 2260
mp 15937 15938 15946
= 15765 1
= 15762 1
+ 64 5
* 6 17
= 1 15951
spec 62 1 1418
spec 61 5 15953
refl 13788
law 15955
subst 15952 13788 15950 15954 15956
= 15762 42
refl 15760
law 15959
subst 15958 59 64 1418 15960
subst 15949 15950 13788 15957 15961
subst 15948 15760 13788 15962 15768
intro 15963
gen 15964
mp 15936 15947 15965
gen 15966
mp 67 15933 15967
intro 15968
* 6 193
+ 15723 193
= 15970 15971
imp 61 15972
all 15973
+ 2189 0
= 13912 15975
ind 61
= 13916 1
+ 1363 0
= 1 15979
add0 2189
law 15981
refl 15975
law 15983
subst 15980 15975 2189 15982 15984
subst 1788 2189 15975 15985 15738
subst 15978 0 15975 15986 13920
mp 15976 15977 15987
* 168 6
= 15989 1
+ 12509 168
= 15991 1
+ 60 6
+ 69 5
+ 15994 168
= 15995 1
+ 60 5
s 15997
+ 15994 17
s 15999
= 16000 1
+ 15760 1
s 16002
+ 15762 5
s 16004
= 16005 1
+ 15760 193
+ 15762 6
= 16008 14941
refl 16007
law 16010
subst 16009 15760 15723 15771 16011
= 1 16008
addS 15760 1
law 16014
subst 16013 16007 16003 16015 16011
subst 16006 16007 15971 16012 16016
= 16000 193
+ 15994 1
+ 15776 5
= 16019 16020
+ 502 1
+ 15888 5
= 16022 16023
all 16024
spec 29 59 1418
spec 16025 1 16026
spec 16021 5 16027
refl 15998
law 16029
subst 16018 15997 16002 16028 16030
subst 16001 16003 15971 16017 16031
addS 60 5
law 16033
subst 15996 15998 15971 16032 16034
= 15991 14945
subst 16036 58 60 1418 14040
subst 15992 15993 15971 16035 16037
mulS 6 1
law 16039
subst 15990 14038 15971 16038 16040
intro 16041
gen 16042
mp 15974 15988 16043
gen 16044
mp 63 15969 16045
intro 16046
* 51 193
= 16048 193
imp 56 16049
all 16050
* 51 0
= 16052 0
ind 56
mul0 51
law 16055
mp 16053 16054 16056
* 51 6
= 16058 1
+ 55 51
+ 218 51
= 16061 1
+ 55 0
s 16063
+ 218 0
s 16065
= 16066 1
s 55
= 219 193
refl 16068
law 16070
subst 16069 55 1 1418 16071
= 16066 193
add0 55
law 16074
refl 16064
law 16076
subst 16073 16063 55 16075 16077
subst 16067 16068 193 16072 16078
addS 55 0
law 16080
subst 16062 16064 193 16079 16081
mulS 51 1
law 16083
subst 16059 16060 193 16082 16084
intro 16085
gen 16086
mp 16051 16057 16087
mp 57 16047 16088
intro 16089
= 1301 1
+ 2189 1
+ 1363 5
= 16093 1
= 16093 13
refl 16092
law 16096
subst 16095 2189 0 2260 16097
subst 16094 2 1 15709 16098
mulS 1 0
law 16100
subst 16091 16092 1 16099 16101
gen 16102
mp 54 16090 16103
intro 16104
* 0 193
= 16106 0
imp 49 16107
all 16108
* 0 0
= 16110 0
ind 49
mul0 0
law 16113
mp 16111 16112 16114
* 0 6
= 16116 1
+ 48 0
+ 15940 0
= 16119 1
add0 48
law 16121
subst 16120 48 0 1418 16122
mulS 0 1
law 16124
subst 16117 16118 0 16123 16125
intro 16126
gen 16127
mp 16109 16115 16128
mp 50 16105 16129
intro 16130
= 113 25
imp 16132 4772
= 128 8
= 127 5
imp 16134 16135
all 16136
spec 40 17 1418
spec 16137 5 16138
spec 16133 1 16139
= 135 1
= 15001 1
spec 14 5 12283
subst 16142 13 8 16143 1418
subst 16141 42 8 16144 15037
mp 36 16140 16145
intro 16146
gen 16147
gen 16148
gen 16149
mp 47 16131 16150
intro 16151
+ 17 193
= 16153 14939
imp 16154 37
imp 38 16155
all 16156
= 2562 12287
imp 16158 104
ind 38
subst 15689 12287 1 12291 1418
subst 1483 2562 1 16161 14958
intro 16162
mp 16159 16160 16163
= 14996 9
inj 25 8
law 16166
+ 112 6
= 16168 1
subst 16169 14939 9 15922 1418
= 1 16168
addS 17 1
law 16172
refl 16153
law 16174
subst 16171 16153 14996 16173 16175
subst 14999 16153 9 16170 16176
mp 16165 16167 16177
mp 36 1418 16178
intro 16179
intro 16180
gen 16181
mp 16157 16164 16182
gen 16183
gen 16184
mp 41 16152 16185
intro 16186
+ 112 18
= 16188 1
+ 15799 5
= 16190 1
+ 9719 1
+ 17 112
+ 16193 1
= 16194 10432
spec 9667 17 9668
spec 16195 1 16196
= 16190 13
spec 4259 5 4260
refl 19
law 16200
subst 16198 18 9719 16199 16201
subst 16191 16192 31 16197 16202
= 1 16190
+ 15799 1
= 16205 10431
spec 4313 5 4314
spec 16206 1 16207
subst 16204 19 20 16208 16201
subst 16189 19 31 16203 16209
gen 16210
gen 16211
gen 16212
mp 35 16187 16213
intro 16214
+ 17 13
+ 135 17
= 1 16217
spec 4313 1 4314
spec 9666 5 16219
refl 26
law 16221
subst 16218 26 16216 16220 16222
= 16188 113
refl 20
law 16225
subst 16224 8 13 9958 16226
subst 16189 16216 26 16223 16227
subst 16191 20 26 16228 16208
gen 16229
gen 16230
gen 16231
mp 30 16215 16232
intro 16233
+ 18 193
+ 17 14939
= 16235 16236
imp 21 16237
all 16238
+ 8 0
+ 5 12287
= 16240 16241
ind 21
+ 18 0
= 16244 1
= 18 25
= 1 2562
refl 12287
law 16248
subst 16247 12287 1 12291 16249
refl 8
law 16251
subst 16246 1 12287 16250 16252
add0 8
law 16254
subst 16245 8 16241 16253 16255
mp 16242 16243 16256
+ 15799 6
= 16258 1
s 19
s 16190
= 16261 1
s 20
s 16188
= 16264 1
+ 17 9
+ 112 15873
= 16267 113
= 1 14953
subst 16269 14939 9 15922 14969
refl 16266
law 16271
subst 16268 9 14939 16270 16272
= 1 16267
addS 17 8
law 16275
subst 16274 16266 16263 16276 16272
subst 16265 16266 16236 16273 16277
= 16261 193
refl 16260
law 16280
subst 16279 19 20 1418 16281
subst 16262 16263 16236 16278 16282
addS 18 1
law 16284
subst 16259 16260 16236 16283 16285
intro 16286
gen 16287
mp 16239 16257 16288
gen 16289
gen 16290
mp 24 16234 16291
intro 16292
= 14939 12250
imp 14 16294
all 16295
= 12287 2
ind 14
+ 0 5
= 1 16299
refl 2
law 16301
subst 16300 2 1 15709 16302
subst 15687 1 2 16303 12291
mp 16297 16298 16304
= 15873 1
s 13
= 1 12253
spec 11 1 1418
spec 10 5 16309
subst 16308 12250 16307 16310 12303
= 15873 193
refl 9
law 16313
subst 16312 8 13 1418 16314
subst 16306 16307 12250 16311 16315
subst 14954 9 12250 16316 15922
intro 16317
gen 16318
mp 16296 16305 16319
gen 16320
mp 16 16293 16321
intro 16322
+ 6 193
s 14939
= 16324 16325
imp 10 16326
all 16327
+ 193 0
= 16329 12288
ind 10
+ 6 0
= 16332 1
subst 14893 1 12287 16250 14916
add0 193
law 16335
subst 16333 193 12288 16334 16336
mp 16330 16331 16337
+ 168 6
= 16339 1
s 7
s 12256
= 16342 1
s 9
s 15873
= 16345 193
refl 16344
law 16347
subst 16346 9 14939 16270 16348
= 16342 193
refl 16341
law 16351
subst 16350 7 9 1418 16352
subst 16343 16344 16325 16349 16353
addS 6 1
law 16355
subst 16340 16341 16325 16354 16356
intro 16357
gen 16358
mp 16328 16338 16359
gen 16360
mp 12 16323 16361
intro 16362
+ 0 193
= 16364 193
imp 3 16365
all 16366
+ 0 0
= 16368 0
ind 3
add0 0
law 16371
mp 16369 16370 16372
+ 0 6
= 16374 1
s 2
s 16299
= 16377 193
refl 16376
law 16379
subst 16378 2 1 1418 16380
addS 0 1
law 16382
subst 16375 16376 193 16381 16383
intro 16384
gen 16385
mp 16367 16373 16386
mp 4 16363 16387"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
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
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False))) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))))) → False)))) :=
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
