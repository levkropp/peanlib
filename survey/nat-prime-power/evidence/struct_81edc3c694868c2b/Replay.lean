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
v n6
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
v n7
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
s 13
* 93 11
s 94
= 92 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 5
= 33 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
imp 108 7
imp 90 109
imp 110 7
imp 111 7
imp 42 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
imp 120 20
all 121
= 11 33
imp 123 19
imp 124 7
imp 122 125
imp 125 122
imp 127 7
imp 126 128
imp 129 7
imp 26 130
all 131
all 132
all 133"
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
= 5 17
imp 1413 1293
imp 1414 89
= 1 112
imp 845 1416
all 1417
imp 1415 1418
imp 1418 1415
hyp
imp 740 1005
all 1422
all 1423
imp 1424 834
imp 1425 89
imp 1426 89
imp 232 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
spec 892 5 1421
spec 1438 1 1439
= 17 112
imp 1407 89
imp 1441 1442
imp 1443 89
= 112 1
+ 620 1
= 1446 723
imp 1447 89
all 1448
imp 1449 89
+ 728 252
= 17 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 1458 89
imp 833 1459
imp 1460 89
imp 1461 89
imp 232 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
= 722 1176
imp 1471 89
all 1472
imp 1473 89
+ 1181 112
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 1482 89
imp 1174 1483
imp 1484 89
imp 1485 89
imp 232 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 104
imp 1201 1495
all 1496
v n10
* 5 1498
s 1499
+ 1500 1
= 1501 258
imp 1502 89
all 1503
imp 1504 89
+ 263 1499
= 127 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 251 1513
imp 989 1514
all 1515
all 1516
imp 1517 1073
imp 1518 89
imp 1519 89
imp 232 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1517 1024
imp 1529 89
imp 1530 89
imp 232 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 104
imp 1528 1540
all 1541
all 1542
spec 1089 17 1421
spec 1543 5 1544
spec 1497 1 1545
spec 1086 17 1546
mp 845 1547 1421
imp 568 1005
all 1549
all 1550
+ 846 1
= 1552 1321
imp 1553 89
all 1554
imp 1555 89
+ 1326 569
= 17 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1551 1565
imp 1566 89
imp 1567 89
imp 232 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 1 17
refl 5
law 1578
subst 1577 5 51 1421 1579
spec 1283 17 1421
subst 1576 51 5 1580 1581
mp 1470 1548 1582
refl 1
law 1584
subst 1400 1 17 1583 1585
subst 1445 1 112 1421 1586
mp 1441 1421 1587
mp 1407 1588 1421
intro 1589
intro 1590
= 17 51
imp 1406 1592
imp 1035 1593
imp 1120 1408
all 1595
spec 1411 17 1421
spec 1596 5 1597
spec 1594 1 1598
mp 845 1599 1421
subst 1400 1 112 1421 1585
subst 1406 112 1 1601 1421
mp 1406 1600 1602
mp 1407 1591 1603
intro 1604
= 1 127
imp 1035 1606
spec 1607 1 1421
mp 845 1608 1421
mp 1416 1605 1609
mp 1444 1421 1610
intro 1611
gen 1612
mp 890 1440 1613
intro 1614
dne 1615
intro 1616
mp 1420 1421 1617
subst 104 17 112 1421 1583
intro 1619
gen 1620
intro 1621
mp 958 1421 1421
intro 1623
intro 1624
mp 1414 1421 1625
intro 1626
dne 1627
mp 958 1622 1628
intro 1629
mp 1413 1421 1421
intro 1631
intro 1632
mp 1414 1421 1633
intro 1634
dne 1635
mp 1413 1630 1636
intro 1637
mp 1415 1638 1421
intro 1639
mp 1419 1618 1640
intro 1641
intro 1642
gen 1643
gen 1644
gen 1645
intro 1646
= 5 0
imp 1648 89
= 17 0
imp 1650 89
imp 1592 89
= 25 51
imp 1653 89
all 1654
imp 1655 89
= 17 1
imp 337 1657
imp 121 1658
spec 214 5 1421
spec 1659 51 1660
= 217 17
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1399 89
= 8 51
imp 1668 89
all 1669
imp 1670 89
imp 1667 1671
spec 896 51 1421
spec 1672 5 1673
= 722 112
imp 1675 89
all 1676
imp 1677 89
spec 181 17 1421
= 722 5
imp 1680 89
all 1681
imp 1682 89
= 619 17
imp 1684 89
all 1685
imp 1686 89
= 619 5
imp 1688 89
all 1689
imp 1690 89
imp 108 1691
imp 1687 1692
= 1446 17
imp 1694 89
all 1695
imp 1696 89
= 1446 5
imp 1698 89
all 1699
imp 1700 89
imp 108 1701
imp 1697 1702
all 1703
spec 125 168 1421
spec 1704 1 1705
spec 1693 17 1706
imp 1253 830
all 1708
all 1709
= 1446 1258
imp 1711 89
all 1712
imp 1713 89
+ 1263 252
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 1722 89
imp 1710 1723
imp 1724 89
imp 1725 89
imp 232 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
= 217 112
imp 1735 89
all 1736
imp 1737 89
= 217 127
imp 1739 89
all 1740
imp 1741 89
imp 1253 1005
all 1743
all 1744
= 1552 1258
imp 1746 89
all 1747
imp 1748 89
+ 1263 569
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 1757 89
imp 1745 1758
imp 1759 89
imp 1760 89
imp 232 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1035 1691
imp 1769 1770
imp 1738 1771
imp 1742 1772
imp 1253 1106
all 1774
all 1775
= 619 1258
imp 1777 89
all 1778
imp 1779 89
+ 1263 127
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1780 1786
imp 1787 89
imp 1788 89
imp 1776 1789
imp 1790 89
imp 1791 89
imp 232 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1494 186
imp 1800 1801
imp 1742 1802
imp 1240 1803
all 1804
= 217 569
imp 1806 89
all 1807
imp 1808 89
imp 1253 1514
all 1810
all 1811
imp 1812 1789
imp 1813 89
imp 1814 89
imp 232 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1539 186
imp 1823 1824
imp 1738 1825
imp 1809 1826
all 1827
all 1828
= 217 576
imp 1830 89
all 1831
imp 1832 89
v n11
* 5 1834
s 1835
+ 1836 1
= 1837 258
imp 1838 89
all 1839
imp 1840 89
+ 263 1835
= 127 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 251 1849
imp 1171 1850
all 1851
all 1852
imp 1853 1190
imp 1854 89
imp 1855 89
imp 232 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 989 1850
all 1865
all 1866
imp 1867 1024
imp 1868 89
imp 1869 89
imp 232 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 186
imp 1864 1879
imp 901 1880
imp 1833 1881
all 1882
all 1883
all 1884
spec 1248 17 1421
spec 1885 51 1886
spec 1829 5 1887
spec 1805 17 1888
spec 1773 1 1889
= 51 17
imp 1891 89
= 51 1
imp 1893 89
imp 1894 1399
imp 302 1895
spec 210 51 1421
spec 1896 17 1897
= 0 17
imp 1899 89
= 2 112
imp 1901 89
all 1902
imp 1903 89
= 0 1
imp 1905 89
imp 1906 302
imp 97 1907
spec 210 0 1421
spec 1908 17 1909
spec 97 17 1421
mp 1904 1910 1911
refl 0
law 1913
subst 191 0 17 1421 1914
mp 1650 1421 1915
intro 1916
mp 1900 1912 1917
mp 550 1898 1918
refl 51
law 1920
subst 958 51 17 1421 1921
mp 1592 1421 1922
intro 1923
mp 1892 1919 1924
mp 1738 1890 1925
mp 1665 1926 1421
mp 1734 1927 1581
mp 845 1928 1421
mp 1683 1707 1929
spec 110 1 1421
spec 109 17 1931
= 311 5
imp 1933 89
all 1934
imp 1935 89
mp 1403 1421 1421
intro 1937
intro 1938
mp 1405 1421 1939
intro 1940
dne 1941
spec 1402 17 1942
* 127 1
= 1944 5
imp 1945 89
all 1946
imp 1947 89
imp 1035 1948
imp 1769 1949
imp 550 1950
imp 1494 1056
imp 1800 1952
imp 417 1953
all 1954
imp 1539 1056
imp 1823 1956
imp 550 1957
all 1958
all 1959
imp 1878 1056
imp 1864 1961
imp 132 1962
all 1963
all 1964
all 1965
spec 1222 17 1421
spec 1966 51 1967
spec 1960 5 1968
spec 1955 17 1969
spec 1951 1 1970
= 0 5
imp 1972 89
= 2 17
imp 1974 89
all 1975
imp 1976 89
spec 1908 5 1909
spec 97 5 1421
mp 1977 1978 1979
subst 191 0 5 1421 1914
mp 1648 1421 1981
intro 1982
mp 1973 1980 1983
mp 298 1971 1984
mp 1734 1985 1581
mp 845 1986 1421
mp 1936 1943 1987
imp 1399 1894
spec 189 51 1421
spec 1989 17 1990
mp 1738 1991 1925
refl 17
law 1993
subst 1416 17 51 1421 1994
mp 1891 1992 1995
intro 1996
mp 1652 1988 1997
subst 1416 17 1 1998 1994
mp 1577 1932 1999
mp 337 1930 2000
mp 1678 1679 2001
intro 2002
mp 1666 1674 2003
mp 1656 1661 2004
mp 298 2005 1984
mp 1407 1421 2006
intro 2007
= 217 723
imp 2009 89
all 2010
imp 2011 89
+ 728 51
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 2020 89
imp 833 2021
imp 2022 89
imp 2023 89
imp 232 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
spec 1086 51 1546
mp 845 2033 1421
imp 989 272
all 2035
all 2036
= 217 1010
imp 2038 89
all 2039
imp 2040 89
+ 1015 51
= 17 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2041 2047
imp 2048 89
imp 2049 89
imp 2037 2050
imp 2051 89
imp 2052 89
imp 232 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
spec 1346 5 1421
subst 2061 51 17 1995 2062
mp 2032 2034 2063
subst 1406 1 51 2064 1421
mp 1299 1421 2065
intro 2066
dne 2067
mp 1407 1421 2068
intro 2069
mp 1652 2008 2070
intro 2071
dne 2072
mp 1407 1421 2073
intro 2074
= 17 193
imp 2076 89
all 2077
spec 395 5 1421
mp 298 2079 1984
= 169 620
imp 2081 89
all 2082
imp 2083 89
imp 2084 1378
all 2085
all 2086
s 356
* 2088 5
s 2089
= 619 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 127
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
imp 2103 89
imp 2087 2104
imp 2105 89
imp 2106 89
imp 232 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
spec 1394 1 1421
spec 1393 5 2116
imp 850 272
all 2118
all 2119
= 1446 859
imp 2121 89
all 2122
imp 2123 89
+ 864 252
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 2132 89
imp 2120 2133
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
imp 568 1106
all 2145
all 2146
= 1446 1321
imp 2148 89
all 2149
imp 2150 89
+ 1326 252
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 2159 89
imp 2147 2160
imp 2161 89
imp 2162 89
imp 232 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
subst 2171 17 193 1421 1421
subst 2144 112 0 1421 2172
mp 2115 2117 2173
subst 1406 5 0 2174 1421
mp 1361 1421 2175
mp 89 1421 2176
intro 2177
gen 2178
mp 2078 2080 2179
intro 2180
dne 2181
intro 2182
dne 2183
mp 1407 1421 2184
intro 2185
mp 1651 2075 2186
intro 2187
dne 2188
mp 1407 1421 2189
intro 2190
imp 236 830
all 2192
all 2193
imp 2194 946
imp 2195 89
imp 2196 89
imp 232 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 236 1005
all 2206
all 2207
imp 2208 946
imp 2209 89
imp 2210 89
imp 232 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 958
spec 960 17 1421
spec 2220 1 2221
= 619 1321
imp 2223 89
all 2224
imp 2225 89
+ 1326 127
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2226 2232
imp 2233 89
imp 2234 89
imp 1551 2235
imp 2236 89
imp 2237 89
imp 232 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
subst 2246 5 0 1421 1421
mp 2205 2222 2247
subst 1406 1 51 2248 1421
mp 1299 1421 2249
intro 2250
dne 2251
mp 1407 1421 2252
intro 2253
mp 1649 2191 2254
intro 2255
dne 2256
intro 2257
intro 2258
gen 2259
gen 2260
gen 2261
mp 1412 1647 2262
intro 2263
imp 989 1378
all 2265
all 2266
imp 2267 1024
imp 2268 89
imp 2269 89
imp 232 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
* 1 0
= 5 2279
imp 2280 89
imp 2278 2281
imp 2282 89
imp 2283 89
all 2284
s 576
= 169 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 1378
all 2291
all 2292
s 620
* 2294 5
s 2295
= 722 2296
imp 2297 89
all 2298
imp 2299 89
* 1 2296
+ 2301 112
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
imp 2309 89
imp 2293 2310
imp 2311 89
imp 2312 89
imp 232 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 1171 1378
all 2322
all 2323
imp 2324 1483
imp 2325 89
imp 2326 89
imp 232 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 2281
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2321 2340
imp 2285 89
imp 1392 2342
all 2343
spec 1046 0 1421
spec 2344 5 2345
spec 2341 1 2346
mp 1392 2347 1421
mul0 1
law 2349
subst 1657 2279 0 2350 1421
intro 2351
mp 2280 1421 1421
intro 2353
intro 2354
mp 2282 1421 2355
intro 2356
dne 2357
mp 2280 2352 2358
intro 2359
mp 2278 1421 1421
intro 2361
intro 2362
mp 2282 1421 2363
intro 2364
dne 2365
mp 2278 2360 2366
intro 2367
mp 2283 2368 1421
mp 1648 1421 2369
intro 2370
gen 2371
mp 2285 2348 2372
intro 2373
dne 2374
intro 2375
gen 2376
gen 2377
mp 1395 2264 2378
intro 2379
spec 181 51 1421
= 2 51
imp 2382 89
all 2383
imp 2384 89
imp 97 1399
imp 1351 2386
imp 108 1399
imp 1665 2388
all 2389
spec 125 216 1421
spec 2390 0 2391
spec 2387 51 2392
mp 1351 1421 1421
intro 2394
intro 2395
mp 1360 1421 2396
intro 2397
dne 2398
mp 1351 2393 2399
spec 97 51 1421
mp 2385 2400 2401
mp 1288 2381 2402
intro 2403
mp 1362 2380 2404
intro 2405
imp 2084 1316
all 2407
all 2408
= 217 2090
imp 2410 89
all 2411
imp 2412 89
+ 2095 51
= 17 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 2421 89
imp 2409 2422
imp 2423 89
imp 2424 89
imp 232 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 1346 2433
all 2434
imp 236 1316
all 2436
all 2437
imp 2438 276
imp 2439 89
imp 2440 89
imp 232 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
ind 1346
spec 287 51 1421
mp 2449 2450 2451
imp 850 1316
all 2453
all 2454
imp 2455 974
imp 2456 89
imp 2457 89
imp 232 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
* 51 51
spec 56 51 1421
imp 740 1316
all 2469
all 2470
imp 2471 834
imp 2472 89
imp 2473 89
imp 232 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
* 112 51
s 2483
+ 2484 1
= 2485 859
imp 2486 89
all 2487
imp 2488 89
+ 864 2483
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2489 2495
imp 2496 89
imp 2497 89
imp 2455 2498
imp 2499 89
imp 2500 89
imp 232 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2482 2509
all 2510
spec 887 51 1421
spec 2511 1 2512
spec 2510 51 2513
mp 1346 2514 1421
subst 2466 2467 51 2468 2515
intro 2516
gen 2517
mp 2435 2452 2518
mp 1347 2406 2519
intro 2520
mp 1288 1421 1421
intro 2522
intro 2523
mp 1298 1421 2524
intro 2525
dne 2526
mp 1288 2381 2527
intro 2528
mp 1300 2521 2529
intro 2530
imp 1253 930
all 2532
all 2533
imp 2534 1272
imp 2535 89
imp 2536 89
imp 232 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
spec 56 1 1421
* 112 127
s 2547
+ 2548 1
= 2549 1258
imp 2550 89
all 2551
imp 2552 89
+ 1263 2547
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2553 2559
imp 2560 89
imp 2561 89
imp 2534 2562
imp 2563 89
imp 2564 89
imp 232 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 957 2573
spec 887 1 1421
spec 886 0 2575
spec 2574 51 2576
spec 287 1 1421
mp 287 2577 2578
subst 2545 55 1 2546 2579
gen 2580
mp 1284 2531 2581
intro 2582
* 17 252
+ 2584 1
= 2585 5
imp 2586 89
all 2587
imp 2588 89
= 169 2584
imp 2590 89
all 2591
imp 2592 89
* 112 569
= 722 2594
imp 2595 89
all 2596
imp 2597 89
+ 2594 1
= 2599 5
imp 2600 89
all 2601
imp 2602 89
imp 2603 1683
imp 2598 2604
all 1693
* 5 127
spec 125 6 1421
spec 2606 2607 2608
spec 2605 1 2609
* 51 17
s 2611
+ 2612 1
= 2613 2584
imp 2614 89
all 2615
imp 2616 89
= 169 2612
imp 2618 89
all 2619
imp 2620 89
* 51 112
s 2622
= 722 2623
imp 2624 89
all 2625
imp 2626 89
+ 2623 1
= 2628 5
imp 2629 89
all 2630
imp 2631 89
imp 2632 1683
imp 2627 2633
spec 2606 219 2608
spec 2634 2607 2635
= 6 219
= 168 1
imp 2638 1683
spec 110 6 1421
spec 2639 219 2640
+ 51 5
= 1 2612
= 2612 1
+ 5 51
= 25 42
spec 15 5 1421
spec 2646 51 2647
+ 17 51
= 1 2649
= 2649 1
+ 5 0
s 2652
+ 17 0
s 2654
= 2655 193
add0 5
law 2657
refl 2653
law 2659
subst 2656 2652 5 2658 2660
addS 5 0
law 2662
subst 2651 2653 6 2661 2663
refl 2645
law 2665
subst 2650 2645 6 2664 2666
= 2612 193
spec 56 5 1421
refl 219
law 2670
subst 2668 218 5 2669 2671
subst 2644 6 2645 2667 2672
subst 2644 2645 2642 2648 2673
subst 2643 219 2642 2674 2671
subst 2638 2645 2642 2648 2667
subst 2638 2642 219 2675 2676
mp 2637 2641 2677
mp 2621 2636 2678
* 252 17
+ 2680 1
= 2681 2584
imp 2682 89
all 2683
imp 2684 89
= 2613 2680
imp 2686 89
all 2687
imp 2688 89
* 569 112
= 2628 2690
imp 2691 89
all 2692
imp 2693 89
+ 2690 1
= 2695 5
imp 2696 89
all 2697
imp 2698 89
imp 2699 2632
imp 2694 2700
* 51 127
s 2702
+ 2703 1
= 2704 17
imp 2705 89
all 2706
imp 2707 89
= 2704 5
imp 2709 89
all 2710
imp 2711 89
imp 108 2712
imp 2708 2713
all 2714
* 127 5
spec 125 219 1421
spec 2715 2716 2717
spec 2701 2607 2718
= 25 17
imp 2720 89
all 2721
imp 2722 89
* 569 5
= 2628 2724
imp 2725 89
all 2726
imp 2727 89
imp 121 2728
imp 550 2729
imp 1809 2730
* 576 5
= 2613 2732
imp 2733 89
all 2734
imp 2735 89
imp 108 2736
imp 298 2737
imp 1833 2738
all 2739
= 2613 148
imp 2741 89
all 2742
imp 2743 89
imp 108 2744
imp 298 2745
imp 1738 2746
all 2747
all 2748
spec 913 51 1421
spec 2749 127 2750
spec 2740 5 2751
spec 2731 5 2752
mp 1240 2753 1421
= 169 780
imp 2755 89
all 2756
imp 2757 89
imp 2758 1514
all 2759
all 2760
* 2286 5
s 2762
= 722 2763
imp 2764 89
all 2765
imp 2766 89
* 1 2763
+ 2768 112
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
imp 2776 89
imp 2761 2777
imp 2778 89
imp 2779 89
imp 232 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 302
imp 740 1850
all 2790
all 2791
imp 2792 834
imp 2793 89
imp 2794 89
imp 232 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 302
all 2804
spec 1051 127 1421
= 289 216
imp 2807 89
all 2808
imp 2809 89
imp 1399 302
imp 2810 2811
imp 108 302
imp 298 2813
all 2814
spec 125 51 1421
spec 2815 216 2816
spec 2812 127 2817
spec 102 51 1421
mp 2810 2818 2819
mp 1240 2820 1421
mp 1227 2806 2821
spec 2805 112 2822
spec 2789 5 2823
mp 1201 2824 1421
mp 298 2754 2825
spec 92 5 1421
mp 2723 2826 2827
mp 2689 2719 2828
= 2716 2607
= 2680 1
imp 2831 2699
spec 110 2716 1421
spec 2832 2607 2833
* 252 1
* 1 252
= 2835 2836
spec 66 127 1421
spec 2837 5 2838
mp 2830 2834 2839
mp 2685 2829 2840
mp 2617 2679 2841
mp 2593 2610 2842
s 747
= 169 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 1106
all 2849
all 2850
* 127 576
s 2852
+ 2853 1
s 846
* 2855 5
s 2856
= 2854 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 2852
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 89
imp 2851 2871
imp 2872 89
imp 2873 89
imp 232 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
= 289 569
imp 2883 89
all 2884
imp 2885 89
= 1446 127
imp 2887 89
all 2888
imp 2889 89
s 780
= 169 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 1514
all 2896
all 2897
* 252 747
s 2899
+ 2900 1
s 2286
* 2902 5
s 2903
= 2901 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 2899
= 17 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 89
imp 2898 2918
imp 2919 89
imp 2920 89
imp 232 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 1171 1514
all 2930
all 2931
imp 2932 1483
imp 2933 89
imp 2934 89
imp 232 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 2603
imp 2929 2944
imp 2890 2945
imp 2886 2946
= 289 576
imp 2948 89
all 2949
imp 2950 89
= 1552 252
imp 2952 89
all 2953
imp 2954 89
s 1498
= 169 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 1850
all 2961
all 2962
s 2844
* 2964 5
s 2965
= 619 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 127
= 17 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
imp 2979 89
imp 2963 2980
imp 2981 89
imp 2982 89
imp 232 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2758 1850
all 2992
all 2993
imp 2994 2777
imp 2995 89
imp 2996 89
imp 232 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 108
imp 2991 3006
imp 2955 3007
imp 2951 3008
all 3009
= 289 747
imp 3011 89
all 3012
imp 3013 89
+ 2286 1
= 3015 112
imp 3016 89
all 3017
imp 3018 89
s 1834
= 169 3020
imp 3021 89
all 3022
imp 3023 89
v n12
* 5 3025
s 3026
+ 3027 1
= 3028 258
imp 3029 89
all 3030
imp 3031 89
+ 263 3026
= 127 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3032 3038
imp 3039 89
imp 251 3040
imp 3024 3041
all 3042
all 3043
s 2891
* 3045 5
s 3046
= 619 3047
imp 3048 89
all 3049
imp 3050 89
* 1 3047
+ 3052 127
= 17 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
imp 3060 89
imp 3044 3061
imp 3062 89
imp 3063 89
imp 232 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 989 3041
all 3073
all 3074
imp 3075 1024
imp 3076 89
imp 3077 89
imp 232 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 108
imp 3072 3087
imp 3019 3088
imp 3014 3089
all 3090
all 3091
= 289 780
imp 3093 89
all 3094
imp 3095 89
v n13
* 5 3097
s 3098
+ 3099 1
= 3100 258
imp 3101 89
all 3102
imp 3103 89
+ 263 3098
= 127 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3104 3110
imp 3111 89
imp 251 3112
imp 1171 3113
all 3114
all 3115
imp 3116 1190
imp 3117 89
imp 3118 89
imp 232 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 989 3113
all 3128
all 3129
imp 3130 1024
imp 3131 89
imp 3132 89
imp 232 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 108
imp 3127 3142
imp 132 3143
imp 3096 3144
all 3145
all 3146
all 3147
spec 1235 127 1421
spec 3148 356 3149
spec 3092 17 3150
spec 3010 2607 3151
spec 2947 1 3152
mp 1227 3153 2821
mp 901 3154 1421
* 112 747
s 3156
+ 3157 1
= 3158 2904
imp 3159 89
all 3160
imp 3161 89
+ 2909 3156
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 89
imp 2898 3171
imp 3172 89
imp 3173 89
imp 232 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 2788 3182
imp 850 1850
all 3184
all 3185
* 112 780
s 3187
+ 3188 1
= 3189 859
imp 3190 89
all 3191
imp 3192 89
+ 864 3187
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3201 89
imp 3186 3202
imp 3203 89
imp 3204 89
imp 232 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 2803 3213
all 3214
spec 887 127 1421
spec 3215 112 3216
spec 3183 5 3217
mp 1201 3218 1421
mp 2882 3155 3219
mp 1215 3220 1421
mp 2589 2843 3221
intro 3222
intro 3223
intro 3224
intro 3225
gen 3226
gen 3227
gen 3228
gen 3229
gen 3230
mp 1249 2583 3231
intro 3232
imp 192 121
imp 1936 3234
spec 1059 5 1421
spec 3235 1 3236
+ 252 1
= 3238 127
imp 3239 89
all 3240
imp 3241 89
= 1446 2763
imp 3243 89
all 3244
imp 3245 89
+ 2768 252
= 17 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3246 3252
imp 3253 89
imp 3254 89
imp 2761 3255
imp 3256 89
imp 3257 89
imp 232 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 2943 1936
imp 3266 3267
imp 3242 3268
+ 569 1
= 3270 252
imp 3271 89
all 3272
imp 3273 89
= 169 1498
imp 3275 89
all 3276
imp 3277 89
imp 3278 1850
all 3279
all 3280
* 2844 5
s 3282
= 619 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 127
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
imp 3296 89
imp 3281 3297
imp 3298 89
imp 3299 89
imp 232 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3005 1056
imp 3308 3309
imp 3274 3310
all 3311
+ 576 1
= 3313 112
imp 3314 89
all 3315
imp 3316 89
= 169 1834
imp 3318 89
all 3319
imp 3320 89
imp 3321 3041
all 3322
all 3323
* 2891 5
s 3325
= 619 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 127
= 17 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
imp 3339 89
imp 3324 3340
imp 3341 89
imp 3342 89
imp 232 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3086 1056
imp 3351 3352
imp 3317 3353
all 3354
all 3355
imp 3141 1056
imp 3127 3357
imp 132 3358
all 3359
all 3360
all 3361
spec 1222 127 1421
spec 3362 112 3363
spec 3356 17 3364
spec 3312 5 3365
spec 3269 1 3366
mp 132 3367 1421
mp 1201 3368 1421
mp 1215 3369 1421
mp 1056 3237 3370
imp 302 1906
spec 189 0 1421
spec 3372 1 3373
imp 2943 302
mp 1227 2806 1421
spec 2805 17 3376
spec 3375 1 3377
mp 1215 3378 1421
mp 302 3374 3379
subst 1400 1 0 1421 1585
mp 1905 3380 3381
intro 3382
mp 192 3371 3383
intro 3384
intro 3385
intro 3386
intro 3387
gen 3388
gen 3389
gen 3390
gen 3391
gen 3392
mp 1236 3233 3393
intro 3394
imp 2803 89
all 3396
imp 740 3041
all 3398
all 3399
imp 3400 834
imp 3401 89
imp 3402 89
imp 232 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
spec 892 252 1421
spec 3414 1 3415
= 1944 112
imp 3417 89
all 3418
imp 3419 89
= 2835 5
imp 3421 89
all 3422
imp 3423 89
imp 2994 3255
imp 3425 89
imp 3426 89
imp 232 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
s 2690
+ 3436 1
= 3437 2763
imp 3438 89
all 3439
imp 3440 89
+ 2768 2690
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 2994 3450
imp 3451 89
imp 3452 89
imp 232 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3278 3041
all 3462
all 3463
* 576 127
s 3465
+ 3466 1
= 3467 3283
imp 3468 89
all 3469
imp 3470 89
+ 3288 3465
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 3464 3480
imp 3481 89
imp 3482 89
imp 232 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
= 722 3283
imp 3492 89
all 3493
imp 3494 89
+ 3288 112
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
imp 3503 89
imp 3464 3504
imp 3505 89
imp 3506 89
imp 232 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
= 2716 1
imp 3515 3516
imp 3491 3517
imp 3321 3113
all 3519
all 3520
imp 3521 3340
imp 3522 89
imp 3523 89
imp 232 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
= 722 3326
imp 3533 89
all 3534
imp 3535 89
+ 3331 112
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 89
imp 3521 3545
imp 3546 89
imp 3547 89
imp 232 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 104
imp 3532 3557
all 3558
v n14
* 5 3560
s 3561
+ 3562 1
= 3563 258
imp 3564 89
all 3565
imp 3566 89
+ 263 3561
= 127 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
imp 251 3575
imp 989 3576
all 3577
all 3578
imp 3579 1073
imp 3580 89
imp 3581 89
imp 232 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3579 1024
imp 3591 89
imp 3592 89
imp 232 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 104
imp 3590 3602
all 3603
all 3604
spec 1089 569 1421
spec 3605 127 3606
spec 3559 311 3607
spec 3518 17 3608
imp 568 3041
all 3610
all 3611
= 3467 1321
imp 3613 89
all 3614
imp 3615 89
+ 1326 3465
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3612 3625
imp 3626 89
imp 3627 89
imp 232 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
+ 1834 576
= 169 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 3041
all 3642
all 3643
* 576 112
s 3645
+ 3646 1
+ 780 252
s 3648
* 3649 5
s 3650
= 3647 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 3645
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 89
imp 3644 3665
imp 3666 89
imp 3667 89
imp 232 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3086 3676
imp 740 3113
all 3678
all 3679
imp 3680 834
imp 3681 89
imp 3682 89
imp 232 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
+ 3025 569
= 169 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 3113
all 3697
all 3698
* 747 112
s 3700
+ 3701 1
+ 1498 127
s 3703
* 3704 5
s 3705
= 3702 3706
imp 3707 89
all 3708
imp 3709 89
* 1 3706
+ 3711 3700
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
imp 3719 89
imp 3699 3720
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
imp 3691 3731
all 3732
= 1552 3283
imp 3734 89
all 3735
imp 3736 89
+ 3288 569
= 17 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3737 3743
imp 3744 89
imp 3745 89
imp 3281 3746
imp 3747 89
imp 3748 89
imp 232 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3324 3545
imp 3758 89
imp 3759 89
imp 232 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 740 3576
all 3769
all 3770
imp 3771 834
imp 3772 89
imp 3773 89
imp 232 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
+ 3097 569
= 169 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 3576
all 3788
all 3789
+ 1834 127
s 3791
* 3792 5
s 3793
= 1131 3794
imp 3795 89
all 3796
imp 3797 89
* 1 3794
+ 3799 1129
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3798 3805
imp 3806 89
imp 3807 89
imp 3790 3808
imp 3809 89
imp 3810 89
imp 232 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3782 3819
all 3820
all 3821
imp 3768 3822
v n15
* 5 3824
s 3825
+ 3826 1
= 3827 258
imp 3828 89
all 3829
imp 3830 89
+ 263 3825
= 127 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3831 3837
imp 3838 89
imp 251 3839
imp 740 3840
all 3841
all 3842
imp 3843 834
imp 3844 89
imp 3845 89
imp 232 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 1125 3840
all 3855
all 3856
imp 3857 1149
imp 3858 89
imp 3859 89
imp 232 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3854 3868
all 3869
all 3870
imp 3691 3871
all 3872
spec 1166 569 1421
spec 3873 252 3874
spec 3823 112 3875
mp 3757 3876 1421
spec 3733 5 3877
spec 3677 1 3878
mp 2803 3879 1421
subst 3636 532 127 1421 3880
mp 3461 3609 3881
mp 3435 3882 1421
= 311 311
= 1944 2716
imp 3885 89
spec 3886 1 1421
refl 311
law 3888
mp 3884 3887 3889
intro 3890
subst 3424 311 17 3883 3891
mp 3420 1421 3892
intro 3893
gen 3894
mp 3397 3416 3895
intro 3896
dne 3897
mp 315 1421 3898
intro 3899
gen 3900
mp 131 1421 3901
intro 3902
dne 3903
intro 3904
intro 3905
intro 3906
gen 3907
gen 3908
gen 3909
gen 3910
gen 3911
mp 1223 3395 3912
intro 3913
imp 850 1106
all 3915
all 3916
imp 3917 974
imp 3918 89
imp 3919 89
imp 232 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
+ 747 846
= 169 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 1106
all 3934
all 3935
+ 569 618
s 3937
* 3938 5
s 3939
= 1131 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 1129
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3936 3954
imp 3955 89
imp 3956 89
imp 232 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3928 3965
all 3966
imp 1162 3967
all 3968
+ 576 0
= 169 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 1005
all 3975
all 3976
* 127 112
s 3978
+ 3979 1
+ 252 0
s 3981
* 3982 5
s 3983
= 3980 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 3978
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
imp 3997 89
imp 3977 3998
imp 3999 89
imp 4000 89
imp 232 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 2219 4009
all 4010
ind 1162
+ 747 0
= 169 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 1106
all 4018
all 4019
+ 569 0
s 4021
* 4022 5
s 4023
= 722 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 112
= 17 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
imp 4037 89
imp 4020 4038
imp 4039 89
imp 4040 89
imp 232 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
= 1 69
= 70 17
imp 236 1106
all 4052
all 4053
imp 4054 946
imp 4055 89
imp 4056 89
imp 232 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 958
spec 960 112 1421
spec 4066 1 4067
mp 2219 4068 1421
subst 1400 1 51 4069 1585
spec 53 5 1421
subst 4051 51 1 4070 4071
refl 59
law 4073
subst 4050 59 5 4072 4074
+ 112 0
= 1 4076
add0 17
law 4078
refl 2654
law 4080
subst 4077 2654 17 4079 4081
subst 2171 17 2654 4082 1421
subst 4049 5 59 4075 4083
intro 4084
gen 4085
mp 4011 4012 4086
= 5 2836
imp 4088 89
imp 1539 4089
imp 4090 89
imp 4091 89
all 4092
imp 2290 1514
all 4094
all 4095
imp 4096 2310
imp 4097 89
imp 4098 89
imp 232 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 1853 1483
imp 4108 89
imp 4109 89
imp 232 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
* 1 569
= 5 4119
imp 4120 89
imp 4118 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4107 4126
imp 3186 974
imp 4128 89
imp 4129 89
imp 232 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
* 1 576
= 5 4139
imp 4140 89
imp 3086 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4138 4146
all 4147
spec 1046 127 1421
spec 4148 5 4149
spec 4127 1 4150
mp 3928 4151 1421
+ 780 2286
= 169 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 1514
all 4158
all 4159
* 569 127
s 4161
+ 4162 1
+ 576 620
s 4164
* 4165 5
s 4166
= 4163 4167
imp 4168 89
all 4169
imp 4170 89
* 1 4167
+ 4172 4161
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4171 4178
imp 4179 89
imp 4180 89
imp 4160 4181
imp 4182 89
imp 4183 89
imp 232 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
+ 1498 2844
= 169 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 1850
all 4198
all 4199
s 3929
* 4201 5
s 4202
= 722 4203
imp 4204 89
all 4205
imp 4206 89
* 1 4203
+ 4208 112
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
imp 4216 89
imp 4200 4217
imp 4218 89
imp 4219 89
imp 232 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
* 311 252
* 2716 569
= 4230 1
* 112 2836
* 127 915
= 4233 1944
subst 1577 5 2836 1421 1579
refl 4232
law 4236
subst 4234 2836 5 4235 4237
* 1 854
= 1 4233
= 4233 1
* 1036 252
* 2607 1
* 5 1944
= 4243 4244
spec 86 1 1421
spec 85 112 4246
spec 4245 252 4247
= 4230 4119
* 1 127
= 1944 4250
spec 66 112 1421
spec 4251 1 4252
refl 4229
law 4254
subst 4249 311 1036 4253 4255
= 1 4230
* 2716 1
* 127 59
= 4258 4259
* 252 5
* 4261 1
* 252 59
= 4262 4263
all 4264
spec 86 112 1421
spec 4265 1 4266
spec 4260 252 4267
subst 4257 4229 4232 4268 4255
subst 4241 4229 4242 4256 4269
subst 4241 4242 4239 4248 4270
subst 4240 4232 4239 4271 4237
subst 4231 4242 4239 4248 4256
subst 4231 4239 4232 4272 4273
subst 4231 4232 148 4238 4274
imp 568 1850
all 4276
all 4277
* 3465 780
s 4279
+ 4280 1
= 4281 1321
imp 4282 89
all 4283
imp 4284 89
+ 1326 4279
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 89
imp 4278 4294
imp 4295 89
imp 4296 89
imp 232 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
s 133
+ 127 168
+ 252 112
s 4308
= 4309 1
+ 17 127
+ 51 4311
+ 252 356
= 1 4313
= 4313 1
+ 51 17
+ 127 4316
+ 51 112
+ 252 4318
= 4319 1
+ 51 133
+ 51 4308
= 4322 289
+ 1 252
= 3238 4324
spec 15 127 1421
spec 4325 17 4326
refl 4321
law 4328
subst 4323 133 4311 4327 4329
+ 252 289
+ 51 3238
= 4331 4332
+ 569 8
+ 5 3270
= 4334 4335
all 4336
spec 34 127 1421
spec 4337 51 4338
spec 4333 17 4339
subst 4320 4321 4312 4330 4340
= 4313 3238
= 356 1
+ 1 112
= 113 4344
spec 15 17 1421
spec 4345 51 4346
+ 112 51
= 1 4348
= 4348 1
s 4076
= 4351 193
refl 2655
law 4353
subst 4352 2654 17 4079 4354
addS 17 0
law 4356
subst 4350 2655 168 4355 4357
refl 2649
law 4359
subst 4349 2649 168 4358 4360
subst 4343 2649 4316 4347 4361
refl 4307
law 4363
subst 4342 168 4316 4362 4364
subst 4315 4317 4312 4341 4365
subst 4314 4307 4312 4366 4364
+ 4311 51
+ 112 252
+ 4369 51
= 4370 1
+ 51 127
+ 17 4372
+ 112 289
+ 51 113
= 4374 4375
+ 127 8
+ 5 128
= 4377 4378
all 4379
spec 34 17 1421
spec 4380 51 4381
spec 4376 127 4382
+ 127 51
+ 17 4384
+ 252 51
+ 112 4386
= 4387 113
spec 4325 51 4326
refl 4385
law 4390
subst 4388 4384 4372 4389 4391
+ 4369 1
+ 112 3238
= 4393 4394
+ 127 5
+ 4396 1
= 4397 4377
all 4398
spec 23 17 1421
spec 4399 127 4400
spec 4395 51 4401
subst 4371 4385 4373 4392 4402
subst 4371 4373 4312 4383 4403
s 4311
= 1 4370
+ 4311 0
s 4407
+ 4369 0
s 4409
= 4410 193
add0 4311
law 4412
refl 4408
law 4414
subst 4411 4407 4311 4413 4415
addS 4311 0
law 4417
subst 4371 4408 4405 4416 4418
refl 4368
law 4420
subst 4406 4368 4405 4419 4421
= 4309 193
refl 4306
law 4424
subst 4423 133 4311 4327 4425
subst 4310 4405 4368 4422 4426
subst 4310 4368 4312 4404 4427
subst 4310 4312 4307 4367 4428
+ 780 576
= 169 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 1514
all 4435
all 4436
+ 576 252
s 4438
* 4439 5
s 4440
= 3437 4441
imp 4442 89
all 4443
imp 4444 89
* 1 4441
+ 4446 2690
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4445 4452
imp 4453 89
imp 4454 89
imp 4437 4455
imp 4456 89
imp 4457 89
imp 232 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
+ 1498 747
= 169 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 1850
all 4472
all 4473
s 1121
* 4475 5
s 4476
= 722 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 112
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
imp 4490 89
imp 4474 4491
imp 4492 89
imp 4493 89
imp 232 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
s 4467
= 169 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 1850
all 4508
all 4509
s 4475
* 4511 5
s 4512
= 3189 4513
imp 4514 89
all 4515
imp 4516 89
* 1 4513
+ 4518 3187
= 17 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4517 4524
imp 4525 89
imp 4526 89
imp 4510 4527
imp 4528 89
imp 4529 89
imp 232 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4502 4538
imp 850 3041
all 4540
all 4541
* 112 1498
s 4543
+ 4544 1
= 4545 859
imp 4546 89
all 4547
imp 4548 89
+ 864 4543
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 4542 4558
imp 4559 89
imp 4560 89
imp 232 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 3411 4569
all 4570
spec 887 252 1421
spec 4571 133 4572
spec 4539 311 4573
= 3647 4477
imp 4575 89
all 4576
imp 4577 89
+ 4482 3645
= 17 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4578 4584
imp 4585 89
imp 4586 89
imp 4474 4587
imp 4588 89
imp 4589 89
imp 232 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4118 4598
spec 4599 1 1421
mp 1539 4600 1421
mp 4466 4574 4601
subst 4305 4306 4307 4429 4602
subst 4228 4229 148 4275 4603
intro 4604
mp 4088 1421 1421
intro 4606
intro 4607
mp 4090 1421 4608
intro 4609
dne 4610
mp 4088 4605 4611
intro 4612
mp 1539 1421 1421
intro 4614
intro 4615
mp 4090 1421 4616
intro 4617
dne 4618
mp 1539 4613 4619
intro 4620
mp 4091 4621 1421
mp 4192 1421 4622
intro 4623
gen 4624
mp 4093 4152 4625
intro 4626
dne 4627
intro 4628
gen 4629
intro 4630
gen 4631
mp 3969 4087 4632
intro 4633
gen 4634
gen 4635
gen 4636
mp 1167 3914 4637
intro 4638
imp 2290 1005
all 4640
all 4641
= 619 2296
imp 4643 89
all 4644
imp 4645 89
+ 2301 127
= 17 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4646 4652
imp 4653 89
imp 4654 89
imp 4642 4655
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
imp 4642 2310
imp 4667 89
imp 4668 89
imp 232 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 104
imp 4666 4678
all 4679
all 4680
imp 1088 4681
all 4682
= 619 219
imp 4684 89
all 4685
imp 4686 89
+ 224 127
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 89
imp 2194 4696
imp 4697 89
imp 4698 89
imp 232 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 2205 104
imp 4707 4708
all 4709
all 4710
ind 1088
mp 2205 2222 1421
subst 1400 1 51 4713 1585
spec 2220 5 2221
mp 4707 4715 1421
subst 1657 51 1 4714 4716
intro 4717
intro 4718
gen 4719
gen 4720
mp 4711 4712 4721
= 17 4250
imp 4723 89
imp 1494 4724
imp 4725 89
imp 4726 89
all 4727
= 722 2857
imp 4729 89
all 4730
imp 4731 89
+ 2862 112
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 2851 4741
imp 4742 89
imp 4743 89
imp 232 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 2788 4089
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4752 4757
imp 850 1514
all 4759
all 4760
imp 4761 974
imp 4762 89
imp 4763 89
imp 232 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 1878 4121
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4772 4777
all 4778
spec 1046 112 1421
spec 4779 17 4780
spec 4758 5 4781
mp 4666 4782 1421
= 17 2836
imp 4784 89
imp 2788 4785
imp 4786 89
imp 4787 89
all 4788
= 619 2857
imp 4790 89
all 4791
imp 4792 89
+ 2862 127
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 2851 4802
imp 4803 89
imp 4804 89
imp 232 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
= 722 2904
imp 4814 89
all 4815
imp 4816 89
+ 2909 112
= 17 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
imp 4825 89
imp 2898 4826
imp 4827 89
imp 4828 89
imp 232 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 3281 3504
imp 4838 89
imp 4839 89
imp 232 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 4121
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4837 4853
spec 4148 112 4149
spec 4854 5 4855
mp 4813 4856 1421
= 112 17
= 127 1
* 17 569
= 4860 1
mp 4784 1421 1421
intro 4862
intro 4863
mp 4786 1421 4864
intro 4865
dne 4866
subst 1416 17 2836 4867 1994
= 4860 4119
= 619 2763
imp 4870 89
all 4871
imp 4872 89
+ 2768 127
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
imp 4881 89
imp 2761 4882
imp 4883 89
imp 4884 89
imp 232 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
= 1446 3283
imp 4894 89
all 4895
imp 4896 89
+ 3288 252
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 3281 4906
imp 4907 89
imp 4908 89
imp 232 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4848 1657
imp 4917 4918
imp 3768 104
imp 3351 4920
all 4921
spec 4922 5 1421
spec 4919 1 4923
= 112 253
imp 4925 89
imp 4893 4926
mp 4893 1421 1421
intro 4928
intro 4929
mp 4927 1421 4930
intro 4931
dne 4932
mp 4893 4924 4933
mp 2788 1421 1421
intro 4935
intro 4936
mp 4786 1421 4937
intro 4938
dne 4939
mp 2788 4934 4940
refl 253
law 4942
subst 4869 5 1 4941 4943
subst 4861 2836 17 4868 4944
mp 4925 1421 1421
intro 4946
intro 4947
mp 4927 1421 4948
intro 4949
dne 4950
subst 4859 253 17 4945 4951
mp 4858 1421 4952
intro 4953
gen 4954
mp 4789 4857 4955
intro 4956
dne 4957
mp 37 1421 4958
intro 4959
gen 4960
mp 4728 4783 4961
intro 4962
dne 4963
intro 4964
intro 4965
gen 4966
gen 4967
intro 4968
gen 4969
mp 4683 4722 4970
gen 4971
mp 1090 4639 4972
intro 4973
+ 148 1
= 4975 17
imp 4976 89
all 4977
imp 4978 89
= 113 148
imp 4980 89
all 4981
imp 4982 89
= 128 146
imp 4984 89
all 4985
imp 4986 89
= 147 5
imp 4988 89
all 4989
imp 4990 89
imp 4991 692
imp 4987 4992
= 3238 17
imp 4994 89
all 4995
imp 4996 89
= 3238 5
imp 4998 89
all 4999
imp 5000 89
imp 108 5001
imp 4997 5002
all 5003
spec 125 17 1421
spec 5004 70 5005
spec 4993 5 5006
= 128 2716
imp 5008 89
all 5009
imp 5010 89
imp 302 5011
spec 332 17 1421
spec 5012 1 5013
spec 1908 1 1909
spec 97 1 1421
mp 97 5015 5016
subst 191 0 1 1421 1914
mp 191 1421 5018
intro 5019
mp 1906 5017 5020
mp 302 5014 5021
mp 4983 5007 5022
= 148 1
imp 5024 4991
spec 110 70 1421
spec 5025 5 5026
mp 1053 5027 1421
mp 4979 5023 5028
intro 5029
* 17 0
mul0 17
law 5032
= 148 311
refl 70
law 5035
subst 5034 1 0 1421 5036
subst 5024 5031 0 5033 5037
= 1 148
subst 5039 70 5 1421 5036
subst 1657 70 0 5038 5040
mp 1648 1421 5041
intro 5042
mp 192 5030 5043
mp 117 1421 5044
intro 5045
gen 5046
mp 1055 1421 5047
intro 5048
dne 5049
intro 5050
intro 5051
gen 5052
gen 5053
mp 1060 4974 5054
intro 5055
imp 985 302
all 5057
imp 1049 5058
all 5059
imp 957 302
all 5061
ind 1049
imp 2205 958
spec 960 5 1421
spec 5064 1 5065
mp 957 5066 1421
subst 1400 1 51 5067 1585
spec 92 51 1421
subst 302 51 1 5068 5069
intro 5070
gen 5071
mp 5062 5063 5072
= 5 4250
imp 5074 89
imp 1494 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 4677 5080
imp 4093 89
imp 3928 5082
all 5083
spec 1046 17 1421
spec 5084 5 5085
spec 5081 1 5086
mp 985 5087 1421
mp 1037 1421 1421
intro 5089
intro 5090
mp 1039 1421 5091
intro 5092
dne 5093
subst 1577 5 1036 5094 1579
spec 309 1 1421
spec 308 112 5096
imp 1494 302
spec 5098 1 1421
mp 1035 1421 1421
intro 5100
intro 5101
mp 1039 1421 5102
intro 5103
dne 5104
mp 1035 5099 5105
mp 302 5097 5106
mp 417 5107 1421
subst 302 1036 5 5095 5108
mp 298 1421 5109
intro 5110
gen 5111
mp 1042 5088 5112
intro 5113
dne 5114
intro 5115
gen 5116
intro 5117
gen 5118
mp 5060 5073 5119
intro 5120
gen 5121
mp 1052 5056 5122
intro 5123
imp 4728 89
= 112 2836
imp 5126 89
imp 2788 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
* 620 17
s 5133
= 7 5134
imp 5135 89
all 5136
imp 5137 89
* 1 5134
+ 5139 5
= 112 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5138 5145
imp 5146 89
imp 5147 89
all 5148
= 252 244
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 242 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
all 5159
spec 393 5 1421
spec 5160 1 5161
spec 391 112 5162
= 127 4119
imp 5164 89
imp 4848 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
spec 5168 1 1421
= 127 225
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 223 5176
imp 5177 89
= 569 244
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 242 5183
imp 5184 89
= 569 1098
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 1097 5190
imp 5191 89
imp 5185 5192
imp 1171 5193
all 5194
all 5195
= 169 1176
imp 5197 89
all 5198
imp 5199 89
+ 1181 17
= 127 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
imp 5208 89
imp 5196 5209
imp 5210 89
imp 5211 89
imp 5178 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
spec 2786 17 1421
= 217 2612
imp 5219 89
all 5220
imp 5221 89
* 1 2612
+ 5223 51
= 112 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5222 5229
imp 5230 89
* 256 127
s 5232
= 992 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 990
= 252 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
imp 804 5246
imp 989 5247
all 5248
all 5249
imp 5250 5148
imp 5251 89
imp 5252 89
imp 5231 5253
imp 5254 89
spec 5215 5 1421
mp 5231 1421 1421
= 722 2844
imp 5258 89
all 5259
imp 5260 89
= 7 441
imp 5262 89
all 5263
imp 5264 89
* 1 441
+ 5266 5
= 569 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5265 5272
imp 5273 89
* 2088 252
s 5275
= 1093 5276
imp 5277 89
all 5278
imp 5279 89
* 1 5276
+ 5281 1091
= 569 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5280 5287
imp 5288 89
imp 5274 5289
imp 5261 5290
* 256 569
s 5292
= 1501 5293
imp 5294 89
all 5295
imp 5296 89
* 1 5293
+ 5298 1499
= 576 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5297 5304
imp 5305 89
imp 585 5306
imp 2895 5307
all 5308
spec 5309 5 1421
spec 5291 1 5310
= 3313 2286
imp 5312 89
all 5313
imp 5314 89
= 722 747
imp 5316 89
all 5317
imp 5318 89
+ 747 1
= 5320 5
imp 5321 89
all 5322
imp 5323 89
imp 5324 1683
imp 5319 5325
spec 2606 569 2608
spec 5326 846 5327
mp 989 5328 1421
spec 102 569 1421
mp 5315 5329 5330
mp 2290 5311 5331
mp 804 5332 1421
intro 5333
intro 5334
gen 5335
gen 5336
mp 5250 1421 5337
mp 5147 5338 1421
intro 5339
mp 5252 5257 5340
intro 5341
mp 5255 5256 5342
intro 5343
mp 5217 5218 5344
intro 5345
mp 2788 1421 5346
* 2294 17
s 5348
= 917 5349
imp 5350 89
all 5351
imp 5352 89
* 1 5349
+ 5354 915
= 112 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5353 5360
imp 5361 89
= 619 5349
imp 5363 89
all 5364
imp 5365 89
+ 5354 127
= 112 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5366 5372
imp 5373 89
* 2855 112
s 5375
= 1446 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 252
= 127 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
= 7 5376
imp 5390 89
all 5391
imp 5392 89
+ 5381 5
= 127 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 4859
imp 5389 5402
* 2902 127
s 5404
= 169 5405
imp 5406 89
all 5407
imp 5408 89
* 1 5405
+ 5410 17
= 252 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5409 5416
imp 5417 89
= 7 5405
imp 5419 89
all 5420
imp 5421 89
+ 5410 5
= 252 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 104
imp 5418 5431
all 5432
= 169 441
imp 5434 89
all 5435
imp 5436 89
+ 5266 17
= 569 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5437 5443
imp 5444 89
imp 5274 104
imp 5445 5446
all 5447
all 5448
= 576 519
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 517 5454
imp 5455 89
= 576 674
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 673 5461
imp 5462 89
imp 5463 104
imp 5456 5464
all 5465
all 5466
all 5467
spec 687 17 1421
spec 5468 5 5469
spec 5449 618 5470
spec 5433 112 5471
spec 5403 2836 5472
mp 5374 5473 1421
= 1446 620
imp 5475 89
all 5476
imp 5477 89
= 1552 846
imp 5479 89
all 5480
imp 5481 89
* 846 112
s 5483
= 7 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 5
= 127 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
= 817 5376
imp 5498 89
all 5499
imp 5500 89
+ 5381 815
= 127 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
imp 5497 5509
imp 5482 5510
imp 2290 5247
all 5512
spec 5513 127 1421
spec 5511 1 5514
spec 92 618 1421
mp 5478 5515 5516
mp 5147 5517 1421
mp 5362 5474 5518
mp 5126 5347 5519
intro 5520
mp 5129 5171 5521
intro 5522
mp 5170 1421 5523
intro 5524
gen 5525
mp 5149 5163 5526
intro 5527
dne 5528
intro 5529
mp 973 1421 1421
intro 5531
intro 5532
mp 975 1421 5533
intro 5534
dne 5535
mp 973 5530 5536
intro 5537
mp 853 1421 1421
intro 5539
intro 5540
mp 975 1421 5541
intro 5542
dne 5543
mp 853 5538 5544
intro 5545
mp 976 1421 1421
intro 5547
intro 5548
mp 978 1421 5549
intro 5550
dne 5551
mp 976 5546 5552
intro 5553
mp 232 1421 1421
intro 5555
intro 5556
mp 978 1421 5557
intro 5558
dne 5559
mp 232 5554 5560
intro 5561
mp 979 5562 1421
mp 5132 1421 5563
intro 5564
gen 5565
mp 981 1421 5566
intro 5567
dne 5568
mp 5125 1421 5569
intro 5570
gen 5571
mp 984 1421 5572
intro 5573
dne 5574
intro 5575
gen 5576
gen 5577
gen 5578
mp 1047 5124 5579
intro 5580
= 619 2612
imp 5582 89
all 5583
imp 5584 89
+ 5223 127
= 112 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5585 5591
imp 5592 89
= 7 2612
imp 5594 89
all 5595
imp 5596 89
+ 5223 5
= 112 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5597 5603
imp 5604 89
imp 5605 1445
imp 5593 5606
= 169 2623
imp 5608 89
all 5609
imp 5610 89
* 1 2623
+ 5612 17
= 127 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5611 5618
imp 5619 89
= 7 2623
imp 5621 89
all 5622
imp 5623 89
+ 5612 5
= 127 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5624 5630
imp 5631 89
imp 5632 104
imp 5620 5633
all 5634
= 569 519
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 517 5640
imp 5641 89
= 569 674
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 673 5647
imp 5648 89
imp 5649 104
imp 5642 5650
all 5651
all 5652
all 5653
spec 687 5 1421
spec 5654 1 5655
spec 685 0 5656
spec 5635 17 5657
spec 5607 51 5658
mp 945 5659 1421
mp 232 5660 1421
intro 5661
mp 945 1421 1421
intro 5663
intro 5664
mp 947 1421 5665
intro 5666
dne 5667
mp 945 5662 5668
intro 5669
mp 933 1421 1421
intro 5671
intro 5672
mp 947 1421 5673
intro 5674
dne 5675
mp 933 5670 5676
intro 5677
mp 948 1421 1421
intro 5679
intro 5680
mp 950 1421 5681
intro 5682
dne 5683
mp 948 5678 5684
intro 5685
mp 950 1421 5557
intro 5687
dne 5688
mp 232 5686 5689
intro 5690
mp 951 5691 1421
mp 1592 1421 5692
intro 5693
gen 5694
mp 953 1421 5695
intro 5696
dne 5697
mp 1407 1421 5698
intro 5699
gen 5700
mp 956 1421 5701
intro 5702
dne 5703
intro 5704
gen 5705
gen 5706
mp 961 5581 5707
intro 5708
* 618 17
+ 5710 1
= 5711 148
imp 5712 89
all 5713
imp 5714 89
= 903 5710
imp 5716 89
all 5717
imp 5718 89
* 620 112
= 1131 5720
imp 5721 89
all 5722
imp 5723 89
+ 5720 1
= 5725 5
imp 5726 89
all 5727
imp 5728 89
= 1131 5
imp 5730 89
all 5731
imp 5732 89
imp 5729 5733
imp 5724 5734
= 4163 17
imp 5736 89
all 5737
imp 5738 89
= 4163 5
imp 5740 89
all 5741
imp 5742 89
imp 108 5743
imp 5739 5744
all 5745
s 148
spec 125 5747 1421
spec 5746 1320 5748
spec 5735 70 5749
+ 146 51
+ 5751 1
= 5752 5710
imp 5753 89
all 5754
imp 5755 89
= 903 5751
imp 5757 89
all 5758
imp 5759 89
+ 1129 51
= 1131 5761
imp 5762 89
all 5763
imp 5764 89
+ 5761 1
= 5766 5
imp 5767 89
all 5768
imp 5769 89
imp 5770 5733
imp 5765 5771
+ 148 51
spec 5746 5773 5748
spec 5772 1320 5774
= 5747 5773
= 902 1
imp 5777 5733
spec 110 5747 1421
spec 5778 5773 5779
* 5 112
+ 51 5781
= 1 5751
= 5751 1
+ 5781 51
* 17 127
+ 5786 1
+ 1 5786
= 5787 5788
spec 15 5781 1421
spec 5789 51 5790
+ 1 51
= 5751 5792
spec 4251 5 4252
refl 5773
law 5795
subst 5793 148 5781 5794 5796
subst 5784 5785 5782 5791 5797
subst 5783 5773 5782 5798 5796
s 5781
+ 5786 51
= 1 5801
= 5801 1
+ 5781 0
s 5804
+ 5786 0
s 5806
= 5807 193
add0 5781
law 5809
refl 5805
law 5811
subst 5808 5804 5781 5810 5812
addS 5781 0
law 5814
subst 5803 5805 5800 5813 5815
refl 5785
law 5817
subst 5802 5785 5800 5816 5818
= 902 193
refl 5747
law 5821
subst 5820 148 5781 5794 5822
subst 5777 5800 5785 5819 5823
subst 5777 5785 5782 5791 5824
subst 5777 5782 5773 5799 5825
mp 5776 5780 5826
mp 5760 5775 5827
+ 146 17
+ 5829 1
= 5830 5710
imp 5831 89
all 5832
imp 5833 89
= 5752 5829
imp 5835 89
all 5836
imp 5837 89
+ 1129 112
= 5766 5839
imp 5840 89
all 5841
imp 5842 89
+ 5839 1
= 5844 5
imp 5845 89
all 5846
imp 5847 89
imp 5848 5770
imp 5843 5849
+ 4161 51
+ 5851 1
= 5852 17
imp 5853 89
all 5854
imp 5855 89
= 5852 5
imp 5857 89
all 5858
imp 5859 89
imp 108 5860
imp 5856 5861
all 5862
+ 148 5
spec 125 5773 1421
spec 5863 5864 5865
spec 5850 1320 5866
= 147 146
imp 5868 89
all 5869
imp 5870 89
+ 1129 1
= 5872 1129
imp 5873 89
all 5874
imp 5875 89
+ 1129 5
= 5766 5877
imp 5878 89
all 5879
imp 5880 89
imp 302 5881
imp 5876 5882
+ 4161 1
= 5884 4161
imp 5885 89
all 5886
imp 5887 89
+ 4161 17
+ 5889 1
+ 4161 5
= 5890 5891
imp 5892 89
all 5893
imp 5894 89
imp 108 5895
imp 5888 5896
all 5897
* 576 252
+ 5899 1
= 5900 112
imp 5901 89
all 5902
imp 5903 89
+ 5899 17
+ 5905 1
= 5906 135
imp 5907 89
all 5908
imp 5909 89
imp 108 5910
imp 5904 5911
all 5912
all 5913
spec 144 148 1421
spec 5914 148 5915
spec 5898 51 5916
spec 5883 5 5917
spec 92 148 1421
mp 5871 5918 5919
mp 298 5920 1421
mp 5838 5867 5921
= 5864 1320
= 5829 1
imp 5924 5848
spec 110 5864 1421
spec 5925 1320 5926
+ 5 5781
= 1 5710
= 5710 1
* 4318 5
* 4372 17
= 5932 1
+ 218 148
+ 2611 146
= 5935 1
+ 5 148
+ 17 146
= 5938 25
refl 5937
law 5940
subst 5939 148 5781 5794 5941
+ 1 146
= 5935 5943
refl 5934
law 5945
subst 5944 218 5 2669 5946
subst 5936 5937 5928 5942 5947
* 4372 1
+ 55 1944
= 5949 5950
* 2642 1
+ 55 59
= 5952 5953
all 5954
spec 80 51 1421
spec 5955 112 5956
spec 5951 5 5957
subst 5933 5934 5928 5948 5958
* 1 17
= 5710 5960
= 618 1
+ 1 127
= 128 5963
spec 15 112 1421
spec 5964 51 5965
= 1 4384
= 4384 1
+ 127 0
s 5969
= 5970 193
add0 112
law 5972
refl 4351
law 5974
subst 5971 4076 112 5973 5975
addS 112 0
law 5977
subst 5968 4351 356 5976 5978
refl 4348
law 5980
subst 5967 4348 356 5979 5981
subst 5962 4348 4318 5966 5982
refl 1320
law 5984
subst 5961 356 4318 5983 5985
subst 5930 5931 5928 5959 5986
subst 5929 1320 5928 5987 5985
+ 5781 5
spec 5789 5 5790
= 5829 42
refl 5864
law 5992
subst 5991 148 5781 5794 5993
subst 5924 5989 5928 5990 5994
subst 5924 5928 1320 5988 5995
mp 5923 5927 5996
mp 5834 5922 5997
mp 5756 5828 5998
mp 5719 5750 5999
= 5725 2716
imp 6001 89
all 6002
imp 6003 89
imp 121 6004
imp 2890 6005
* 846 17
+ 6007 1
= 6008 4261
imp 6009 89
all 6010
imp 6011 89
imp 108 6012
imp 2955 6013
all 6014
* 2286 17
+ 6016 1
= 6017 148
imp 6018 89
all 6019
imp 6020 89
imp 108 6021
imp 3019 6022
all 6023
all 6024
spec 157 356 1421
spec 6025 17 6026
spec 6015 5 6027
spec 6006 1 6028
mp 901 6029 1421
mp 108 6030 1421
mp 5715 6000 6031
intro 6032
intro 6033
intro 6034
gen 6035
gen 6036
gen 6037
gen 6038
mp 914 5709 6039
intro 6040
imp 204 89
spec 616 1 1421
spec 615 5 6043
mp 6042 6044 1421
mp 186 1421 6045
intro 6046
dne 6047
intro 6048
gen 6049
gen 6050
mp 897 6041 6051
intro 6052
imp 985 89
all 6054
imp 6055 89
imp 891 6056
all 6057
imp 957 89
all 6059
imp 6060 89
ind 891
spec 6059 51 1421
mp 287 6063 2578
intro 6064
mp 6061 6062 6065
imp 4677 89
all 6067
imp 6068 89
spec 6067 5960 1421
s 2594
+ 6071 1
= 6072 2296
imp 6073 89
all 6074
imp 6075 89
+ 2301 2594
= 17 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6076 6082
imp 6083 89
imp 6084 89
imp 4642 6085
imp 6086 89
imp 6087 89
imp 232 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 1035 6096
* 112 576
s 6098
+ 6099 1
= 6100 859
imp 6101 89
all 6102
imp 6103 89
+ 864 6098
= 17 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6104 6110
imp 6111 89
imp 6112 89
imp 3917 6113
imp 6114 89
imp 6115 89
imp 232 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 1120 6124
all 6125
spec 887 17 1421
spec 6126 5 6127
spec 6097 1 6128
mp 845 6129 1421
mp 884 6070 6130
intro 6131
mp 6069 1421 6132
intro 6133
gen 6134
mp 890 1421 6135
intro 6136
dne 6137
intro 6138
gen 6139
mp 6058 6066 6140
gen 6141
mp 893 6053 6142
intro 6143
* 127 569
s 6145
+ 6146 1
= 6147 2296
imp 6148 89
all 6149
imp 6150 89
+ 2301 6145
= 17 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6151 6157
imp 6158 89
imp 6159 89
imp 4642 6160
imp 6161 89
imp 6162 89
imp 232 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
* 252 576
s 6172
+ 6173 1
= 6174 2857
imp 6175 89
all 6176
imp 6177 89
+ 2862 6172
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
imp 6186 89
imp 2851 6187
imp 6188 89
imp 6189 89
imp 232 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
= 7 438
imp 6199 89
all 6200
imp 6201 89
* 1 438
+ 6203 5
= 569 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
imp 6211 251
imp 2848 6212
all 6213
all 6214
imp 6215 89
imp 6186 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 585 251
imp 2895 6224
all 6225
all 6226
imp 6227 89
imp 4825 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
= 780 749
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 746 6241
imp 6242 89
imp 6243 251
imp 740 6244
all 6245
all 6246
imp 6247 89
imp 736 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
all 6256
all 6257
spec 772 5 1421
spec 6258 1 6259
spec 770 356 6260
spec 6236 5786 6261
* 569 747
s 6263
+ 6264 1
= 6265 2904
imp 6266 89
all 6267
imp 6268 89
+ 2909 6263
= 17 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6269 6275
imp 6276 89
imp 6277 89
imp 2898 6278
imp 6279 89
imp 6280 89
imp 232 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
* 576 780
s 6290
+ 6291 1
= 6292 2966
imp 6293 89
all 6294
imp 6295 89
+ 2971 6290
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 89
imp 2963 6305
imp 6306 89
imp 6307 89
imp 232 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
= 112 225
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 223 6321
imp 6322 89
= 252 1506
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 1505 6328
imp 6329 89
imp 5156 6330
imp 2895 6331
all 6332
all 6333
= 112 6270
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6269 6339
imp 6340 89
imp 6341 89
imp 6334 6342
imp 6343 89
imp 6344 89
imp 6323 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
spec 6314 5 1421
spec 6348 1 1421
= 217 2623
imp 6353 89
all 6354
imp 6355 89
+ 5612 51
= 127 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
= 289 846
imp 6365 89
all 6366
imp 6367 89
= 289 2286
imp 6369 89
all 6370
imp 6371 89
= 7 2703
imp 6373 89
all 6374
imp 6375 89
* 1 2703
+ 6377 5
= 252 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
imp 6385 5605
imp 6372 6386
spec 6214 0 1421
spec 6387 51 6388
spec 293 252 1421
mp 6368 6389 6390
mp 6364 6391 1421
mp 232 1421 6392
= 5 576
imp 6394 89
* 256 252
s 6396
= 1093 6397
imp 6398 89
all 6399
imp 6400 89
* 1 6397
+ 6402 1091
= 569 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6401 6408
imp 6409 89
+ 256 1
= 6411 2844
imp 6412 89
all 6413
imp 6414 89
+ 2088 1
= 6416 2891
imp 6417 89
all 6418
imp 6419 89
* 2088 569
s 6421
= 7 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 5
= 576 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
* 2088 127
s 6436
= 7 6437
imp 6438 89
all 6439
imp 6440 89
* 1 6437
+ 6442 5
= 252 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6441 6448
imp 6449 89
imp 6435 6450
imp 6420 6451
* 1 747
imp 756 6211
imp 2960 6454
all 6455
spec 6456 6 1421
spec 6452 6453 6457
= 6416 6
imp 6459 89
all 6460
imp 6461 89
imp 1683 6462
spec 175 6 1421
spec 6463 576 6464
mp 1171 6465 1421
mp 6415 6458 6466
= 722 780
imp 6468 89
all 6469
imp 6470 89
* 356 569
s 6472
= 7 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 5
= 576 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
= 1501 6422
imp 6487 89
all 6488
imp 6489 89
+ 6427 1499
= 576 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6490 6496
imp 6497 89
imp 6486 6498
imp 6471 6499
* 256 576
s 6501
= 1837 6502
imp 6503 89
all 6504
imp 6505 89
* 1 6502
+ 6507 1835
= 747 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6506 6513
imp 6514 89
imp 756 6515
imp 3278 6516
all 6517
spec 6518 5 1421
spec 6500 1 6519
mp 1171 6520 1421
all 6456
imp 3024 790
all 6523
all 6524
= 722 2891
imp 6526 89
all 6527
imp 6528 89
imp 681 6486
imp 6529 6530
imp 6525 6531
s 3025
= 169 6533
imp 6534 89
all 6535
imp 6536 89
* 168 780
s 6538
= 7 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 5
= 1498 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
imp 6552 756
imp 6537 6553
all 6554
all 6555
imp 6211 756
imp 2960 6557
imp 6556 6558
all 6559
* 168 1498
s 6561
= 7 6562
imp 6563 89
all 6564
imp 6565 89
* 1 6562
+ 6567 5
= 1834 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
imp 6575 789
imp 568 6576
all 6577
all 6578
imp 585 789
imp 797 6580
imp 6579 6581
all 6582
all 6583
* 168 1834
s 6585
= 7 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 5
= 3025 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
= 1498 578
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 575 6604
imp 6605 89
imp 6599 6606
imp 568 6607
all 6608
all 6609
= 747 700
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 698 6615
imp 6616 89
imp 6617 6552
imp 797 6618
imp 6610 6619
all 6620
all 6621
all 6622
* 168 3025
s 6624
= 7 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 5
= 3097 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
imp 6638 585
imp 568 6639
all 6640
all 6641
imp 804 6575
imp 797 6643
imp 6642 6644
all 6645
all 6646
all 6647
all 6648
= 3560 782
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 779 6654
imp 6655 89
imp 6656 585
imp 568 6657
all 6658
all 6659
= 3025 578
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 575 6665
imp 6666 89
imp 804 6667
imp 797 6668
imp 6660 6669
all 6670
all 6671
all 6672
all 6673
all 6674
spec 813 252 1421
spec 6675 127 6676
spec 6649 112 6677
spec 6623 17 6678
spec 6584 2286 6679
spec 6560 5 6680
spec 6532 1 6681
mp 6522 6682 1421
mp 2848 6683 1421
mp 251 6684 1421
mp 6211 6521 6685
mp 6410 6467 6686
intro 6687
= 25 747
imp 6689 89
all 6690
imp 6691 89
imp 1657 89
imp 6693 1683
imp 121 6694
spec 210 5 1421
spec 6695 576 6696
= 722 6
imp 6698 89
all 6699
imp 6700 89
imp 6701 121
spec 325 5 1421
spec 6702 576 6703
mp 2848 6704 1421
mp 6692 6697 6705
mp 6395 6706 1421
mp 1171 6688 6707
mp 1105 1421 6708
intro 6709
* 17 1498
s 6711
+ 6712 1
s 6
* 6714 127
s 6715
= 6713 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 6711
= 252 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
subst 1577 5 576 1421 1579
* 3045 127
s 6731
= 1501 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 1499
= 252 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
* 2844 112
s 6746
= 7 6747
imp 6748 89
all 6749
imp 6750 89
* 1 6747
+ 6752 5
= 127 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6751 6758
imp 6759 89
= 3015 6747
imp 6761 89
all 6762
imp 6763 89
+ 6752 576
= 127 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
+ 2844 1
* 2891 127
s 6774
= 6773 6775
imp 6776 89
all 6777
imp 6778 89
* 1 6775
+ 6780 747
= 252 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
= 7 6775
imp 6789 89
all 6790
imp 6791 89
+ 6780 5
= 252 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6792 6798
imp 6799 89
= 576 1
imp 6800 6801
imp 6788 6802
* 2956 252
s 6804
= 169 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 17
= 569 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
= 7 6805
imp 6819 89
all 6820
imp 6821 89
+ 6810 5
= 569 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 104
imp 6818 6831
all 6832
= 169 6473
imp 6834 89
all 6835
imp 6836 89
+ 6478 17
= 576 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6837 6843
imp 6844 89
imp 6486 104
imp 6845 6846
all 6847
all 6848
= 747 519
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 517 6854
imp 6855 89
= 747 674
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 673 6861
imp 6862 89
imp 6863 104
imp 6856 6864
all 6865
all 6866
all 6867
spec 687 112 1421
spec 6868 17 6869
spec 6849 576 6870
spec 6833 569 6871
spec 6803 1 6872
* 2844 252
s 6874
= 3015 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 576
= 569 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
= 6773 2844
imp 6889 89
all 6890
imp 6891 89
+ 2891 1
= 6893 2891
imp 6894 89
all 6895
imp 6896 89
* 2891 569
s 6898
= 7 6899
imp 6900 89
all 6901
imp 6902 89
* 1 6899
+ 6904 5
= 576 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
imp 6912 6800
imp 6897 6913
spec 6456 576 1421
spec 6914 569 6915
spec 92 2286 1421
mp 6892 6916 6917
mp 6888 6918 1421
mp 6772 6873 6919
= 169 482
imp 6921 89
all 6922
imp 6923 89
* 1 482
+ 6925 17
= 252 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
subst 6933 5 576 1421 1421
mp 6760 6920 6934
subst 6745 569 1 6935 1421
subst 6729 576 5 6730 6936
mp 1105 1421 6937
intro 6938
mp 6395 6710 6939
intro 6940
dne 6941
intro 6942
intro 6943
gen 6944
gen 6945
mp 2851 1421 6946
mp 6186 6947 1421
intro 6948
mp 6189 6393 6949
intro 6950
mp 6192 6352 6951
intro 6952
mp 6350 6351 6953
intro 6954
intro 6955
mp 6215 1421 1421
intro 6957
intro 6958
mp 6217 1421 6959
intro 6960
dne 6961
mp 6215 6956 6962
intro 6963
mp 6186 1421 1421
intro 6965
intro 6966
mp 6217 1421 6967
intro 6968
dne 6969
mp 6186 6964 6970
intro 6971
mp 6218 6972 1421
mp 6316 1421 6973
intro 6974
gen 6975
mp 6220 1421 6976
intro 6977
dne 6978
mp 6289 1421 6979
intro 6980
gen 6981
mp 6223 6262 6982
intro 6983
dne 6984
intro 6985
mp 736 1421 1421
intro 6987
intro 6988
mp 835 1421 6989
intro 6990
dne 6991
mp 736 6986 6992
intro 6993
mp 833 1421 1421
intro 6995
intro 6996
mp 835 1421 6997
intro 6998
dne 6999
mp 833 6994 7000
intro 7001
mp 836 1421 1421
intro 7003
intro 7004
mp 838 1421 7005
intro 7006
dne 7007
mp 836 7002 7008
intro 7009
mp 838 1421 5557
intro 7011
dne 7012
mp 232 7010 7013
intro 7014
mp 839 7015 1421
mp 6198 1421 7016
intro 7017
gen 7018
mp 841 1421 7019
intro 7020
dne 7021
mp 6171 1421 7022
intro 7023
gen 7024
mp 844 1421 7025
intro 7026
dne 7027
intro 7028
gen 7029
gen 7030
gen 7031
mp 888 6144 7032
intro 7033
* 356 576
s 7035
= 7 7036
imp 7037 89
all 7038
imp 7039 89
* 1 7036
+ 7041 5
= 747 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7040 7047
imp 7048 89
imp 7049 89
all 7050
imp 789 89
all 7052
imp 7053 89
= 1498 244
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 242 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
all 7064
spec 393 569 1421
spec 7065 252 7066
spec 7054 5 7067
= 169 7036
imp 7069 89
all 7070
imp 7071 89
+ 7041 17
= 747 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
* 618 747
s 7081
= 7 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 5
= 780 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
* 618 569
s 7096
= 169 7097
imp 7098 89
all 7099
imp 7100 89
* 1 7097
+ 7102 17
= 576 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7101 7108
imp 7109 89
= 7 7097
imp 7111 89
all 7112
imp 7113 89
+ 7102 5
= 576 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7114 7120
imp 7121 89
imp 7122 104
imp 7110 7123
* 620 576
s 7125
= 169 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 17
= 747 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
= 7 7126
imp 7140 89
all 7141
imp 7142 89
+ 7131 5
= 747 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7143 7149
imp 7150 89
imp 7151 104
imp 7139 7152
all 7153
* 356 747
s 7155
= 169 7156
imp 7157 89
all 7158
imp 7159 89
* 1 7156
+ 7161 17
= 780 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7160 7167
imp 7168 89
= 7 7156
imp 7170 89
all 7171
imp 7172 89
+ 7161 5
= 780 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7173 7179
imp 7180 89
imp 7181 104
imp 7169 7182
all 7183
all 7184
= 1498 519
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 517 7190
imp 7191 89
= 1498 674
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 673 7197
imp 7198 89
imp 7199 104
imp 7192 7200
all 7201
all 7202
all 7203
spec 687 252 1421
spec 7204 127 7205
spec 7185 17 7206
spec 7154 1 7207
spec 7124 5 7208
= 722 127
imp 7210 89
all 7211
imp 7212 89
= 619 252
imp 7214 89
all 7215
imp 7216 89
imp 7095 7122
imp 7217 7218
imp 740 6553
all 7220
spec 7221 17 1421
spec 7219 1 7222
mp 7213 7223 1421
mp 7049 7224 1421
mp 5274 7209 7225
mp 5445 7226 1421
subst 7095 1 5 7227 1421
mp 7080 1421 7228
intro 7229
gen 7230
mp 7051 7068 7231
intro 7232
dne 7233
intro 7234
intro 7235
intro 7236
gen 7237
gen 7238
gen 7239
gen 7240
gen 7241
gen 7242
gen 7243
mp 814 7034 7244
intro 7245
imp 421 341
imp 302 7247
all 7248
+ 252 17
+ 7250 1
= 7251 5
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
imp 7258 89
imp 302 7259
imp 7260 89
imp 7261 89
all 7262
+ 569 112
+ 7264 1
= 7265 5
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 344 7270
imp 7271 89
imp 7272 89
imp 302 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
spec 354 113 1421
spec 7278 5 7279
imp 789 251
imp 989 7281
all 7282
all 7283
imp 7284 89
imp 1072 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 756 707
imp 740 7294
all 7295
all 7296
imp 7297 89
all 7298
= 8 252
imp 7300 89
all 7301
imp 7302 89
imp 7303 341
imp 302 7304
all 7305
= 3270 5
imp 7307 89
all 7308
imp 7309 89
imp 789 707
imp 989 7311
all 7312
all 7313
imp 7314 89
all 7315
imp 7316 89
imp 7310 7317
imp 7306 7318
imp 302 7319
= 3313 5
imp 7321 89
all 7322
imp 7323 89
imp 6552 707
imp 568 7325
all 7326
all 7327
imp 7328 89
all 7329
imp 7330 89
imp 7324 7331
imp 344 7332
imp 302 7333
all 7334
= 1834 578
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 575 7340
imp 7341 89
imp 7342 707
imp 568 7343
all 7344
all 7345
imp 7346 89
all 7347
imp 7348 89
imp 5324 7349
imp 344 7350
imp 302 7351
all 7352
all 7353
spec 720 127 1421
spec 7354 112 7355
spec 7335 17 7356
spec 7320 1 7357
mp 302 7358 1421
mp 7249 7359 1421
= 3238 7250
imp 7361 89
all 7362
imp 7363 89
= 3270 7264
imp 7365 89
all 7366
imp 7367 89
imp 7269 7310
imp 7368 7369
= 3313 17
imp 7371 89
all 7372
imp 7373 89
imp 108 7324
imp 7374 7375
all 7376
spec 125 127 1421
spec 7377 4396 7378
spec 7370 1 7379
= 4396 4396
spec 7362 5 1421
refl 4396
law 7383
mp 7381 7382 7384
intro 7385
mp 7364 7380 7386
mp 7255 7387 1421
mp 5001 7360 7388
= 1446 1176
imp 7390 89
all 7391
imp 7392 89
+ 1181 252
= 17 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7393 7399
imp 7400 89
imp 6552 251
imp 1171 7402
all 7403
all 7404
imp 7405 89
imp 7401 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
s 5720
= 619 7415
imp 7416 89
all 7417
imp 7418 89
* 1 7415
+ 7420 127
= 5 7421
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 7419 7426
imp 7427 89
= 127 6204
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 6202 7433
imp 7434 89
= 112 6204
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 6202 7440
imp 7441 89
imp 7435 7442
imp 989 7443
all 7444
all 7445
imp 7446 89
imp 7428 7447
imp 7448 89
imp 7449 89
all 7450
imp 7303 473
imp 302 7452
all 7453
= 8 569
imp 7455 89
all 7456
imp 7457 89
imp 7458 554
imp 302 7459
all 7460
* 846 127
s 7462
= 169 7463
imp 7464 89
all 7465
imp 7466 89
* 1 7463
+ 7468 17
= 5 7469
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7467 7474
imp 7475 89
= 252 578
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 575 7481
imp 7482 89
imp 7483 592
imp 1171 7484
all 7485
all 7486
imp 7487 89
imp 7476 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 337 7493
imp 7461 7494
imp 550 7495
imp 337 425
imp 302 7497
all 7498
= 5 5438
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 5437 7504
imp 7505 89
= 569 749
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 746 7511
imp 7512 89
= 112 749
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 746 7518
imp 7519 89
imp 7513 7520
imp 568 7521
all 7522
all 7523
imp 7524 89
imp 7506 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 421 7530
imp 7499 7531
imp 417 7532
all 7533
spec 608 1 1421
spec 607 5 7535
spec 7534 112 7536
spec 7496 17 7537
mp 298 7538 1421
mp 7454 7539 1421
= 7265 17
imp 7541 89
all 7542
imp 7543 89
= 113 7264
imp 7545 89
all 7546
imp 7547 89
+ 576 127
= 128 7549
imp 7550 89
all 7551
imp 7552 89
+ 7549 1
= 7554 5
imp 7555 89
all 7556
imp 7557 89
imp 7558 692
imp 7553 7559
spec 5004 7250 5005
spec 7560 5 7561
+ 17 252
= 7563 7250
spec 7546 252 1421
spec 4345 252 4346
mp 7564 7565 7566
intro 7567
mp 7548 7562 7568
mp 7544 7569 1421
mp 117 7540 7570
= 1552 2763
imp 7572 89
all 7573
imp 7574 89
+ 2768 569
= 17 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7575 7581
imp 7582 89
imp 6575 251
imp 2758 7584
all 7585
all 7586
imp 7587 89
imp 7583 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
spec 7594 1 1421
imp 789 7442
imp 989 7598
all 7599
all 7600
imp 7601 89
imp 7428 7602
imp 7603 89
spec 7409 17 1421
mp 7428 1421 1421
= 252 6479
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 6477 7611
imp 7612 89
= 127 6479
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 6477 7618
imp 7619 89
imp 7613 7620
imp 5319 7621
= 252 749
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 746 7627
imp 7628 89
imp 7513 7629
imp 2758 7630
all 7631
spec 7632 5 1421
spec 7622 1 7633
mp 989 7634 1421
* 356 780
s 7636
= 7 7637
imp 7638 89
all 7639
imp 7640 89
* 1 7637
+ 7642 5
= 1498 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
imp 7650 7613
imp 5319 7651
imp 6575 7513
imp 2758 7653
all 7654
spec 7655 5 1421
spec 7652 1 7656
mp 989 7657 1421
mp 789 7658 1421
mp 7435 7635 7659
intro 7660
intro 7661
gen 7662
gen 7663
mp 7601 7606 7664
intro 7665
mp 7604 7605 7666
intro 7667
mp 7411 7597 7668
intro 7669
intro 7670
mp 7446 1421 1421
intro 7672
intro 7673
mp 7448 1421 7674
intro 7675
dne 7676
mp 7446 7671 7677
intro 7678
intro 7606
intro 7680
mp 7448 1421 7681
intro 7682
dne 7683
mp 7428 7679 7684
intro 7685
mp 7449 7686 1421
mp 7596 1421 7687
intro 7688
gen 7689
mp 7451 7571 7690
intro 7691
dne 7692
mp 7414 1421 7693
intro 7694
gen 7695
mp 7299 7389 7696
intro 7697
dne 7698
intro 7699
mp 7255 1421 1421
intro 7701
intro 7702
mp 7257 1421 7703
intro 7704
dne 7705
mp 7255 7700 7706
intro 7707
mp 7249 1421 1421
intro 7709
intro 7710
mp 7257 1421 7711
intro 7712
dne 7713
mp 7249 7708 7714
intro 7715
mp 7258 1421 1421
intro 7717
intro 7718
mp 7260 1421 7719
intro 7720
dne 7721
mp 7258 7716 7722
intro 7723
mp 302 1421 1421
intro 7725
intro 7726
mp 7260 1421 7727
intro 7728
dne 7729
mp 302 7724 7730
intro 7731
mp 7261 7732 1421
mp 7293 1421 7733
intro 7734
gen 7735
mp 7263 7280 7736
intro 7737
dne 7738
gen 7739
gen 7740
gen 7741
gen 7742
mp 773 7246 7743
intro 7744
= 169 127
imp 7746 89
all 7747
imp 7748 89
imp 756 7442
imp 7749 7750
all 7751
all 7752
imp 7753 89
all 7754
imp 7755 89
imp 337 7756
all 7757
spec 7757 5 1421
mp 2723 7759 2827
intro 7760
= 169 618
imp 7762 89
all 7763
imp 7764 89
imp 7765 7750
all 7766
all 7767
imp 7768 89
all 7769
imp 7770 89
imp 480 7771
imp 7757 7772
all 7773
imp 236 708
all 7775
all 7776
imp 7777 89
all 7778
imp 7779 89
imp 1977 7780
ind 7757
= 0 244
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 242 7787
imp 7788 89
imp 6211 7789
imp 236 7790
all 7791
all 7792
spec 7778 0 1421
= 169 17
imp 7795 89
all 7796
imp 7797 89
spec 181 5 1421
= 722 0
imp 7800 89
all 7801
imp 7802 89
imp 97 1683
imp 7803 7804
spec 2606 0 2608
spec 7805 5 7806
mp 236 7807 1421
mp 1977 7808 1979
mp 7798 7799 7809
intro 7810
dne 7811
intro 7812
intro 7813
gen 7814
gen 7815
mp 7793 7794 7816
intro 7817
intro 7818
mp 7781 7782 7819
mp 337 1421 1421
imp 789 592
imp 2084 7822
all 7823
all 7824
imp 7825 89
all 7826
imp 7827 89
imp 6486 89
all 7829
imp 756 89
all 7831
imp 7832 89
= 780 244
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 242 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
all 7843
spec 393 252 1421
spec 7844 127 7845
spec 7833 5 7846
imp 6552 7520
imp 850 7848
all 7849
all 7850
imp 7851 89
all 7852
imp 7853 89
* 618 252
s 7855
= 169 7856
imp 7857 89
all 7858
imp 7859 89
* 1 7856
+ 7861 17
= 5 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7860 7867
imp 7868 89
imp 7629 7520
imp 740 7870
all 7871
all 7872
imp 7873 89
imp 7869 7874
imp 7875 89
imp 7876 89
all 7877
= 59 569
imp 7879 89
all 7880
imp 7881 89
imp 7303 7882
imp 302 7883
all 7884
* 620 569
s 7886
= 169 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 17
= 5 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
= 569 782
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 779 7905
imp 7906 89
= 112 782
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 779 7912
imp 7913 89
imp 7907 7914
imp 989 7915
all 7916
all 7917
imp 7918 89
imp 7900 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7303 7924
imp 7885 7925
imp 1227 7926
= 59 576
imp 7928 89
all 7929
imp 7930 89
imp 337 7931
imp 302 7932
all 7933
= 5 7073
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7072 7939
imp 7940 89
= 576 6545
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 6543 7946
imp 7947 89
= 112 6545
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 6543 7953
imp 7954 89
imp 7948 7955
imp 568 7956
all 7957
all 7958
imp 7959 89
imp 7941 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7458 7965
imp 7934 7966
imp 2886 7967
all 7968
= 747 578
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 575 7974
imp 7975 89
imp 7976 592
imp 568 7977
all 7978
all 7979
imp 7980 89
imp 564 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 337 7986
imp 557 7987
imp 550 7988
all 7989
all 7990
spec 608 5 1421
spec 7991 112 7992
spec 7969 17 7993
spec 7927 1 7994
mp 417 7995 1421
= 8 576
imp 7997 89
all 7998
imp 7999 89
imp 8000 7882
imp 302 8001
spec 8002 1 1421
mp 302 8003 1421
= 128 569
imp 8005 89
all 8006
imp 8007 89
= 25 252
imp 8009 89
all 8010
imp 8011 89
imp 5001 108
imp 8012 8013
spec 125 1 1421
spec 124 112 8015
spec 8014 252 8016
mp 421 8017 1421
mp 8008 8018 1421
mp 7458 8004 8019
intro 8020
intro 8021
gen 8022
mp 428 7996 8023
= 3313 127
imp 8025 89
all 8026
imp 8027 89
imp 5324 108
imp 6692 8029
spec 124 569 8015
spec 8030 112 8031
* 618 576
s 8033
= 7 8034
imp 8035 89
all 8036
imp 8037 89
* 1 8034
+ 8039 5
= 747 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8038 8045
imp 8046 89
= 8 747
imp 8048 89
all 8049
imp 8050 89
imp 8047 8051
= 8 780
imp 8053 89
all 8054
imp 8055 89
imp 789 8056
all 8057
= 8 1498
imp 8059 89
all 8060
imp 8061 89
imp 7061 8062
all 8063
all 8064
spec 613 569 1421
spec 8065 252 8066
spec 8058 17 8067
spec 8052 1 8068
mp 6486 8069 1421
mp 8000 8032 8070
mp 8028 8071 1421
mp 421 8024 8072
imp 6575 7914
imp 2290 8074
all 8075
all 8076
imp 8077 89
all 8078
imp 8079 89
spec 8078 1 1421
= 5 252
imp 8082 89
= 722 576
imp 8084 89
all 8085
imp 8086 89
= 569 7174
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 7173 8092
imp 8093 89
= 127 7174
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 7173 8099
imp 8100 89
imp 8094 8101
imp 8087 8102
= 252 6545
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 6543 8108
imp 8109 89
imp 7948 8110
imp 1171 8111
all 8112
spec 8113 5 1421
spec 8103 1 8114
mp 740 8115 1421
* 356 1498
s 8117
= 7 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 5
= 1834 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
imp 8131 8094
imp 8087 8132
imp 6599 7948
imp 1171 8134
all 8135
spec 8136 5 1421
spec 8133 1 8137
mp 740 8138 1421
mp 6552 8139 1421
mp 7629 8116 8140
intro 8141
= 25 569
imp 8143 89
all 8144
imp 8145 89
spec 6695 252 6696
spec 6702 252 6703
mp 850 8148 1421
mp 8146 8147 8149
mp 8083 8150 1421
mp 740 8142 8151
mp 7520 1421 8152
intro 8153
* 6 747
s 8155
= 169 8156
imp 8157 89
all 8158
imp 8159 89
* 1 8156
+ 8161 17
= 127 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8160 8167
imp 8168 89
subst 1577 5 252 1421 1579
* 846 780
s 8171
= 7 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 5
= 1498 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
* 2286 747
s 8186
= 7 8187
imp 8188 89
all 8189
imp 8190 89
* 1 8187
+ 8192 5
= 127 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8191 8198
imp 8199 89
= 619 8172
imp 8201 89
all 8202
imp 8203 89
+ 8177 127
= 1498 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
* 2286 1498
s 8213
= 1446 8214
imp 8215 89
all 8216
imp 8217 89
* 1 8214
+ 8219 252
= 1834 8220
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
imp 8218 8225
imp 8226 89
= 7 8214
imp 8228 89
all 8229
imp 8230 89
+ 8219 5
= 1834 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8231 8237
imp 8238 89
imp 8239 4859
imp 8227 8240
* 2844 1834
s 8242
= 169 8243
imp 8244 89
all 8245
imp 8246 89
* 1 8243
+ 8248 17
= 3025 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8247 8254
imp 8255 89
= 7 8243
imp 8257 89
all 8258
imp 8259 89
+ 8248 5
= 3025 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8260 8266
imp 8267 89
imp 8268 104
imp 8256 8269
all 8270
* 356 3025
s 8272
= 169 8273
imp 8274 89
all 8275
imp 8276 89
* 1 8273
+ 8278 17
= 3097 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8277 8284
imp 8285 89
= 7 8273
imp 8287 89
all 8288
imp 8289 89
+ 8278 5
= 3097 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8290 8296
imp 8297 89
imp 8298 104
imp 8286 8299
all 8300
all 8301
= 3560 519
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 517 8307
imp 8308 89
= 3560 674
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 673 8314
imp 8315 89
imp 8316 104
imp 8309 8317
all 8318
all 8319
all 8320
spec 687 780 1421
spec 8321 747 8322
spec 8302 252 8323
spec 8271 112 8324
spec 8241 1 8325
mp 8212 8326 1421
mp 8185 8327 1421
subst 8200 112 1 8328 1421
intro 8329
* 6 1498
s 8331
= 169 8332
imp 8333 89
all 8334
imp 8335 89
* 1 8332
+ 8337 17
= 1834 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8336 8343
imp 8344 89
= 1 569
refl 252
law 8347
subst 8346 252 5 8170 8348
subst 8345 5 252 8349 1421
mp 8185 8330 8350
subst 8169 252 5 8170 8351
mp 7520 1421 8352
intro 8353
mp 8083 8154 8354
intro 8355
dne 8356
intro 8357
intro 8358
gen 8359
gen 8360
mp 7851 8081 8361
intro 8362
intro 8363
mp 7873 1421 1421
intro 8365
intro 8366
mp 7875 1421 8367
intro 8368
dne 8369
mp 7873 8364 8370
intro 8371
mp 7869 1421 1421
intro 8373
intro 8374
mp 7875 1421 8375
intro 8376
dne 8377
mp 7869 8372 8378
intro 8379
mp 7876 8380 1421
mp 8080 1421 8381
intro 8382
gen 8383
mp 7878 8073 8384
intro 8385
dne 8386
mp 7854 1421 8387
intro 8388
gen 8389
mp 7830 7847 8390
intro 8391
dne 8392
mp 7828 1421 8393
intro 8394
gen 8395
mp 7755 7821 8396
intro 8397
dne 8398
intro 8399
= 25 168
imp 8401 89
all 8402
imp 8403 89
imp 186 108
imp 8404 8405
spec 124 193 8015
spec 8406 17 8407
spec 102 1 1421
mp 102 8408 8409
mp 480 8410 1421
mp 337 8400 8411
intro 8412
intro 8413
gen 8414
mp 7774 7820 8415
mp 7758 7761 8416
intro 8417
intro 8418
intro 8419
gen 8420
gen 8421
gen 8422
gen 8423
mp 721 7745 8424
intro 8425
+ 527 5
= 8427 252
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 673 8432
imp 8433 89
+ 527 17
= 8435 252
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 517 8440
imp 8441 89
= 722 7856
imp 8443 89
all 8444
imp 8445 89
* 7856 1
+ 8447 112
= 8448 569
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
= 7 7856
imp 8456 89
all 8457
imp 8458 89
+ 8447 5
= 8460 569
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8459 8465
imp 8466 89
imp 8467 1657
imp 8455 8468
* 7887 1
+ 8470 17
= 8471 576
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 7891 8476
imp 8477 89
= 7 7887
imp 8479 89
all 8480
imp 8481 89
+ 8470 5
= 8483 576
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8482 8488
imp 8489 89
imp 8490 104
imp 8478 8491
all 8492
= 644 747
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 643 8498
imp 8499 89
= 362 747
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 360 8505
imp 8506 89
imp 8507 104
imp 8500 8508
all 8509
all 8510
spec 663 127 1421
spec 8511 237 8512
spec 8493 5 8513
spec 8469 1 8514
+ 7861 5
= 569 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8459 8521
imp 8522 89
imp 8523 8467
* 571 1
+ 8525 5
= 8526 576
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 575 8531
imp 8532 89
imp 585 8533
all 8534
= 747 244
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 242 8540
imp 8541 89
= 376 747
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 242 8547
imp 8548 89
imp 8542 8549
all 8550
all 8551
spec 668 127 1421
spec 8552 112 8553
spec 8535 17 8554
spec 8524 5 8555
mp 526 8556 1421
mp 8442 8515 8557
spec 8524 1 8555
mp 681 8559 1421
mp 8434 8558 8560
intro 8561
intro 8562
gen 8563
gen 8564
gen 8565
gen 8566
gen 8567
mp 688 8426 8568
intro 8569
mp 242 1421 1421
intro 8571
intro 8572
mp 250 1421 8573
intro 8574
dne 8575
mp 242 1421 8576
mp 248 1421 1421
intro 8578
intro 8579
mp 250 1421 8580
intro 8581
dne 8582
spec 8437 1 1421
* 485 5
+ 8585 17
= 8586 1
= 1 252
refl 127
law 8589
subst 8588 127 244 1421 8590
= 8586 42
= 527 518
spec 66 238 1421
spec 8593 1 8594
refl 376
law 8596
subst 8592 375 243 8595 8597
subst 8587 244 127 8591 8598
mp 377 8584 8599
intro 8600
mp 8439 1421 8601
intro 8602
gen 8603
mp 247 8583 8604
intro 8605
dne 8606
mp 380 8577 8607
intro 8608
intro 8609
gen 8610
gen 8611
gen 8612
gen 8613
mp 669 8570 8614
intro 8615
imp 630 89
all 8617
+ 625 17
= 626 8619
= 5963 4344
= 127 112
imp 8621 8622
= 4324 13
= 252 5
imp 8624 8625
all 8626
spec 46 112 1421
spec 8627 17 8628
spec 8623 625 8629
+ 5133 127
= 8631 1
= 569 1
* 620 1
+ 8634 112
+ 5133 112
= 8635 8636
spec 1659 1 1660
= 722 620
imp 8639 89
all 8640
imp 8641 89
= 619 846
imp 8643 89
all 8644
imp 8645 89
+ 1009 112
= 8647 569
+ 8634 127
= 8649 569
imp 8650 204
imp 8648 8651
imp 8646 8652
= 1446 2286
imp 8654 89
all 8655
imp 8656 89
+ 1175 127
= 8658 576
* 846 1
+ 8660 252
= 8661 576
imp 8662 204
imp 8659 8663
imp 8657 8664
all 8665
= 1552 2844
imp 8667 89
all 8668
imp 8669 89
+ 2762 252
= 8671 747
* 2286 1
+ 8673 17
= 8674 747
imp 8675 204
imp 8672 8676
imp 8670 8677
all 8678
all 8679
= 619 2891
imp 8681 89
all 8682
imp 8683 89
+ 3282 112
= 8685 780
* 2844 1
+ 8687 17
= 8688 780
imp 8689 204
imp 8686 8690
imp 8684 8691
all 8692
all 8693
all 8694
= 626 1498
= 629 1498
imp 8697 204
imp 8696 8698
imp 624 8699
all 8700
all 8701
all 8702
all 8703
spec 638 252 1421
spec 8704 127 8705
spec 8695 17 8706
spec 8680 112 8707
spec 8666 1 8708
spec 8653 5 8709
mp 8642 8710 1421
mp 630 8711 1421
mp 627 8712 1421
mp 108 8638 8713
= 1446 846
imp 8715 89
all 8716
imp 8717 89
= 8631 569
= 8635 569
imp 8720 337
imp 8719 8721
imp 8718 8722
= 1552 2286
imp 8724 89
all 8725
imp 8726 89
+ 1175 252
= 8728 576
+ 8660 127
= 8730 576
imp 8731 204
imp 8729 8732
imp 8727 8733
all 8734
= 3015 2844
imp 8736 89
all 8737
imp 8738 89
+ 2762 569
= 8740 747
imp 8741 8676
imp 8739 8742
all 8743
all 8744
spec 8695 112 8706
spec 8745 17 8746
spec 8735 5 8747
spec 8723 1 8748
mp 624 8749 1421
mp 627 8750 1421
mp 630 8751 1421
mp 204 8714 8752
subst 1577 5 1 8753 1579
subst 1400 1 5 8754 1585
refl 8619
law 8756
subst 8637 5 1 8755 8757
= 1 8647
refl 629
law 8760
subst 8759 629 252 1421 8761
subst 8633 629 8619 8758 8762
subst 8632 252 8619 8763 1421
mp 8620 8630 8764
mp 4858 1421 8765
intro 8766
gen 8767
mp 8618 1421 8768
intro 8769
dne 8770
mp 37 1421 8771
intro 8772
gen 8773
mp 647 1421 8774
intro 8775
dne 8776
intro 8777
mp 655 1421 1421
intro 8779
intro 8780
mp 657 1421 8781
intro 8782
dne 8783
mp 655 8778 8784
intro 8785
mp 360 1421 1421
intro 8787
intro 8788
mp 657 1421 8789
intro 8790
dne 8791
mp 360 8786 8792
intro 8793
mp 658 8794 1421
intro 8795
mp 648 1421 1421
intro 8797
intro 8798
mp 650 1421 8799
intro 8800
dne 8801
mp 648 8796 8802
intro 8803
mp 643 1421 1421
intro 8805
intro 8806
mp 650 1421 8807
intro 8808
dne 8809
mp 643 8804 8810
intro 8811
mp 651 8812 1421
intro 8813
intro 8814
gen 8815
gen 8816
gen 8817
gen 8818
mp 664 8616 8819
intro 8820
s 8631
+ 8822 1
= 8823 8631
imp 8824 89
all 8825
imp 8826 89
spec 181 626 1421
+ 8647 1
= 8829 8631
imp 8830 89
all 8831
imp 8832 89
= 8823 8647
imp 8834 89
all 8835
imp 8836 89
+ 5483 252
s 8838
+ 8839 1
+ 6007 127
= 8840 8841
imp 8842 89
all 8843
imp 8844 89
+ 8841 1
= 8846 5
imp 8847 89
all 8848
imp 8849 89
= 8840 5
imp 8851 89
all 8852
imp 8853 89
imp 8850 8854
imp 8845 8855
* 2286 127
+ 8857 569
s 8858
+ 8859 1
= 8860 17
imp 8861 89
all 8862
imp 8863 89
= 8860 5
imp 8865 89
all 8866
imp 8867 89
imp 108 8868
imp 8864 8869
all 8870
s 626
spec 125 8872 1421
spec 8871 629 8873
spec 8856 626 8874
+ 5133 620
+ 8876 1
= 8877 8647
imp 8878 89
all 8879
imp 8880 89
= 8823 8876
imp 8882 89
all 8883
imp 8884 89
+ 5483 846
= 8840 8886
imp 8887 89
all 8888
imp 8889 89
+ 8886 1
= 8891 5
imp 8892 89
all 8893
imp 8894 89
imp 8895 8854
imp 8890 8896
+ 625 618
spec 8871 8898 8873
spec 8897 629 8899
+ 5133 618
+ 8901 1
= 8902 8876
imp 8903 89
all 8904
imp 8905 89
= 8823 8901
imp 8907 89
all 8908
imp 8909 89
+ 5483 620
= 8840 8911
imp 8912 89
all 8913
imp 8914 89
+ 8911 1
= 8916 5
imp 8917 89
all 8918
imp 8919 89
imp 8920 8854
imp 8915 8921
+ 625 356
spec 8871 8923 8873
spec 8922 8898 8924
= 8872 8923
= 8822 1
imp 8927 8854
spec 110 8872 1421
spec 8928 8923 8929
= 1 8901
addS 625 112
law 8932
refl 8923
law 8934
subst 8931 8923 8872 8933 8935
mp 8926 8930 8936
mp 8910 8925 8937
+ 5133 1
= 8939 5133
imp 8940 89
all 8941
imp 8942 89
+ 5483 1
= 8944 5483
imp 8945 89
all 8946
imp 8947 89
+ 5483 5
= 8916 8949
imp 8950 89
all 8951
imp 8952 89
imp 1701 8953
imp 8948 8954
+ 8857 1
= 8956 8857
imp 8957 89
all 8958
imp 8959 89
+ 8857 17
+ 8961 1
+ 8857 5
= 8962 8963
imp 8964 89
all 8965
imp 8966 89
imp 108 8967
imp 8960 8968
all 8969
+ 6874 1
= 8971 112
imp 8972 89
all 8973
imp 8974 89
+ 6874 17
+ 8976 1
= 8977 135
imp 8978 89
all 8979
imp 8980 89
imp 108 8981
imp 8975 8982
all 8983
all 8984
spec 144 625 1421
spec 8985 625 8986
spec 8970 356 8987
spec 8955 618 8988
spec 92 625 1421
mp 8943 8989 8990
mp 624 8991 1421
mp 8906 8938 8992
mp 8885 8900 8993
+ 1009 1
= 8995 8647
imp 8996 89
all 8997
imp 8998 89
= 8877 1009
imp 9000 89
all 9001
imp 9002 89
= 8891 6007
imp 9004 89
all 9005
imp 9006 89
= 6008 5
imp 9008 89
all 9009
imp 9010 89
imp 9011 8895
imp 9007 9012
+ 8857 2286
+ 9014 1
= 9015 17
imp 9016 89
all 9017
imp 9018 89
= 9015 5
imp 9020 89
all 9021
imp 9022 89
imp 108 9023
imp 9019 9024
all 9025
spec 125 8898 1421
spec 9026 628 9027
spec 9013 629 9028
* 620 168
+ 9030 1
= 9031 1009
imp 9032 89
all 9033
imp 9034 89
= 8877 9030
imp 9036 89
all 9037
imp 9038 89
* 846 356
= 8891 9040
imp 9041 89
all 9042
imp 9043 89
+ 9040 1
= 9045 5
imp 9046 89
all 9047
imp 9048 89
imp 9049 8895
imp 9044 9050
* 618 6
spec 9026 9052 9027
spec 9051 628 9053
= 8898 9052
= 8876 1
imp 9056 8895
spec 110 8898 1421
spec 9057 9052 9058
= 1 9030
mulS 618 5
law 9061
refl 9052
law 9063
subst 9060 9052 8898 9062 9064
mp 9055 9059 9065
mp 9039 9054 9066
= 9045 1175
imp 9068 89
all 9069
imp 9070 89
imp 1683 9071
imp 5482 9072
= 3015 2286
imp 9074 89
all 9075
imp 9076 89
= 6017 2762
imp 9078 89
all 9079
imp 9080 89
imp 108 9081
imp 9077 9082
all 9083
= 6773 112
imp 9085 89
all 9086
imp 9087 89
* 2844 17
+ 9089 1
= 9090 148
imp 9091 89
all 9092
imp 9093 89
imp 108 9094
imp 9088 9095
all 9096
all 9097
spec 157 618 1421
spec 9098 618 9099
spec 9084 6 9100
spec 9073 1 9101
mp 5478 9102 5516
mp 186 9103 1421
mp 9035 9067 9104
mp 9003 9029 9105
= 629 629
spec 8997 17 1421
mp 9107 9108 8761
intro 9109
mp 8999 9106 9110
mp 8881 8994 9111
mp 8837 8875 9112
= 629 626
= 8647 1
imp 9115 8850
spec 110 629 1421
spec 9116 626 9117
= 1 8631
refl 626
law 9120
subst 9119 626 252 1421 9121
subst 9115 252 626 9122 1421
mp 9114 9118 9123
mp 8833 9113 9124
mp 8827 8828 9125
intro 9126
mp 186 9127 6045
intro 9128
dne 9129
intro 9130
intro 9131
intro 9132
gen 9133
gen 9134
gen 9135
gen 9136
gen 9137
gen 9138
mp 639 8821 9139
intro 9140
imp 1400 89
spec 210 1 1421
spec 209 5 9143
imp 345 337
spec 206 5 1421
spec 9145 1 9146
mp 200 9147 1421
mp 204 9144 9148
imp 1657 121
spec 110 5 1421
spec 9150 1 9151
subst 1400 1 5 1421 1585
mp 104 9152 9153
mp 108 1421 9154
intro 9155
mp 9142 9149 9156
intro 9157
gen 9158
gen 9159
mp 617 9141 9160
intro 9161
+ 5 243
= 9163 127
spec 8010 243 1421
* 5 485
+ 17 9166
= 9167 1
spec 2646 243 2647
subst 9168 244 127 8591 9169
mp 9164 9165 9170
intro 9171
mp 8012 1421 9172
intro 9173
gen 9174
mp 247 8583 9175
intro 9176
dne 9177
intro 9178
gen 9179
gen 9180
gen 9181
gen 9182
mp 614 9162 9183
intro 9184
= 7 127
imp 9186 89
all 9187
imp 9188 89
* 6 252
s 9190
* 9191 1
* 7856 17
s 9193
= 9192 9194
imp 9195 89
all 9196
imp 9197 89
imp 9189 9198
all 9199
imp 9200 89
all 9201
imp 204 425
imp 302 9203
all 9204
* 6 569
s 9206
* 9207 1
* 6473 17
s 9209
= 9208 9210
imp 9211 89
all 9212
imp 9213 89
imp 480 9214
all 9215
imp 9216 89
all 9217
imp 9218 89
imp 9205 9219
imp 417 9220
spec 499 17 1421
spec 9221 5 9222
mp 550 9223 1421
mp 557 9224 1421
+ 7861 112
= 5 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 8446 9231
imp 9232 89
imp 756 7520
imp 740 9234
all 9235
all 9236
imp 9237 89
imp 9233 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
s 8585
* 484 252
+ 9245 17
* 9244 9246
+ 252 9247
= 9248 519
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 517 9253
imp 9254 89
* 7887 112
s 9256
* 7886 576
+ 9258 127
* 9257 9259
+ 576 9260
= 9261 578
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 575 9266
imp 9267 89
imp 585 9268
imp 568 9269
all 9270
all 9271
imp 9272 89
imp 9255 9273
imp 9274 89
s 375
* 237 127
+ 9277 5
* 9276 9278
+ 127 9279
spec 9241 9280 1421
= 25 484
imp 9282 89
all 9283
imp 9284 89
imp 121 6701
spec 175 5 1421
spec 9286 237 9287
= 128 484
imp 9289 89
all 9290
imp 9291 89
= 25 127
imp 9293 89
all 9294
imp 9295 89
= 113 252
imp 9297 89
all 9298
imp 9299 89
imp 5001 121
imp 9300 9301
= 128 17
imp 9303 89
all 9304
imp 9305 89
imp 108 692
imp 9306 9307
all 9308
spec 125 5 1421
spec 9309 112 9310
spec 9302 237 9311
mp 9296 9312 1421
+ 2702 1
= 9314 484
imp 9315 89
all 9316
imp 9317 89
= 128 2702
imp 9319 89
all 9320
imp 9321 89
* 51 252
= 3238 9323
imp 9324 89
all 9325
imp 9326 89
+ 9323 1
= 9328 5
imp 9329 89
all 9330
imp 9331 89
imp 9332 5001
imp 9327 9333
= 3270 17
imp 9335 89
all 9336
imp 9337 89
imp 108 7310
imp 9338 9339
all 9340
spec 125 112 1421
spec 9341 2622 9342
spec 9334 237 9343
= 112 2622
imp 4859 5001
spec 110 112 1421
spec 9346 2622 9347
= 1 2702
spec 56 112 1421
refl 2622
law 9351
subst 9349 2622 112 9350 9352
mp 9345 9348 9353
mp 9322 9344 9354
= 128 127
imp 9356 89
all 9357
imp 9358 89
= 289 356
imp 9360 89
all 9361
imp 9362 89
= 289 618
imp 9364 89
all 9365
imp 9366 89
= 9328 625
imp 9368 89
all 9369
imp 9370 89
imp 5001 9371
imp 9367 9372
= 289 620
imp 9374 89
all 9375
imp 9376 89
+ 2611 1
= 9378 1009
imp 9379 89
all 9380
imp 9381 89
imp 108 9382
imp 9377 9383
all 9384
= 9378 148
imp 9386 89
all 9387
imp 9388 89
imp 108 9389
imp 550 9390
all 9391
all 9392
spec 157 51 1421
spec 9393 168 9394
spec 9385 112 9395
spec 9373 112 9396
spec 293 17 1421
mp 9363 9397 9398
spec 92 112 1421
mp 9359 9399 9400
mp 9318 9355 9401
mp 9292 9313 9402
mp 9285 9288 9403
mp 517 1421 9404
* 1 9278
+ 9406 127
* 9407 238
+ 9408 5
= 9280 9409
spec 9250 9407 1421
s 527
* 9412 9246
+ 252 9413
* 1 9246
+ 9415 252
* 9416 485
+ 9417 17
= 9414 9418
s 8447
* 7855 569
+ 9421 5
* 9420 9422
+ 569 9423
* 1 9422
+ 9425 569
* 9426 7856
+ 9427 5
= 9424 9428
all 9429
s 8470
* 7886 17
+ 9432 5
* 9431 9433
+ 17 9434
* 1 9433
+ 9436 17
* 9437 7887
+ 9438 5
= 9435 9439
all 9440
all 9441
spec 512 237 1421
spec 9442 127 9443
spec 9430 5 9444
spec 9419 1 9445
mp 9410 9411 9446
intro 9447
mp 9252 9405 9448
intro 9449
mp 9255 1421 9450
= 8525 9260
imp 9452 89
all 9453
imp 9454 89
* 7036 1
= 9456 5
imp 9457 89
all 9458
imp 9459 89
+ 747 5
= 9461 7073
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 7072 9466
imp 9467 89
imp 9460 9468
imp 7080 9469
+ 9421 112
* 9194 9471
= 169 7082
imp 9473 89
all 9474
imp 9475 89
+ 7087 17
= 780 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9476 9482
imp 9483 89
* 7082 1
= 9485 5
imp 9486 89
all 9487
imp 9488 89
+ 780 5
= 9490 9477
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9476 9495
imp 9496 89
imp 9489 9497
imp 9484 9498
all 9499
= 169 7637
imp 9501 89
all 9502
imp 9503 89
+ 7642 17
= 1498 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9504 9510
imp 9511 89
* 7637 1
= 9513 5
imp 9514 89
all 9515
imp 9516 89
+ 1498 5
= 9518 9505
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 9504 9523
imp 9524 89
imp 9517 9525
imp 9512 9526
all 9527
all 9528
= 1834 519
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 517 9534
imp 9535 89
+ 1834 5
= 9537 519
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 517 9542
imp 9543 89
imp 531 9544
imp 9536 9545
all 9546
all 9547
all 9548
spec 545 569 1421
spec 9549 252 9550
spec 9529 5 9551
spec 9500 1 9552
spec 9470 9472 9553
mp 585 9554 1421
= 8525 9257
imp 9556 89
all 9557
imp 9558 89
* 846 576
s 9560
* 9561 127
s 9562
= 9456 9563
imp 9564 89
all 9565
imp 9566 89
* 9563 5
= 9456 9568
imp 9569 89
all 9570
imp 9571 89
imp 9567 9572
= 9485 17
imp 9574 89
all 9575
imp 9576 89
= 9485 69
imp 9578 89
all 9579
imp 9580 89
imp 9577 9581
all 9582
spec 322 9191 1421
spec 9583 9194 9584
spec 9573 9471 9585
= 7 569
imp 9587 89
all 9588
imp 9589 89
* 6 576
s 9591
* 9592 1
= 9593 9563
imp 9594 89
all 9595
imp 9596 89
imp 9590 9597
spec 9598 5 1421
mp 568 9599 1421
mp 9559 9586 9600
mp 9455 9555 9601
intro 9602
intro 9603
gen 9604
gen 9605
mp 9272 9451 9606
intro 9607
mp 9275 9281 9608
intro 9609
mp 9243 1421 9610
intro 9611
gen 9612
mp 9202 9225 9613
intro 9614
dne 9615
intro 9616
intro 9617
intro 9618
gen 9619
gen 9620
gen 9621
gen 9622
mp 609 9185 9623
intro 9624
mp 517 1421 1421
intro 9626
intro 9627
mp 525 1421 9628
intro 9629
dne 9630
mp 517 1421 9631
mp 523 1421 1421
intro 9633
intro 9634
mp 525 1421 9635
intro 9636
dne 9637
+ 569 17
= 9639 9226
imp 9640 89
all 9641
imp 9642 89
= 8447 17
imp 9644 89
all 9645
+ 576 112
+ 7892 127
= 9647 9648
imp 9649 89
all 9650
imp 9651 89
* 8 7856
+ 9653 112
= 9639 9654
spec 9650 8 1421
* 18 7887
+ 9657 127
= 4344 9658
* 5 7856
+ 9660 112
= 1 576
refl 569
law 9663
subst 9662 569 9661 1421 9664
* 17 7887
+ 9666 127
+ 9667 1
= 9668 9658
* 7887 5
= 1 9670
refl 8447
law 9672
subst 9671 8447 17 1421 9673
subst 1416 17 8447 9674 1994
+ 9667 9670
= 9676 1
* 127 252
* 1 9678
* 5 9678
+ 253 112
+ 9680 9681
+ 5 9682
+ 2836 9683
+ 9679 9684
+ 1 9685
= 1 9658
= 9658 1
+ 9680 253
+ 5 9689
+ 2836 9690
+ 9679 9691
+ 1 9692
+ 9693 112
* 252 569
* 5 9695
* 17 9695
+ 9697 4860
+ 17 9698
+ 915 9699
+ 9696 9700
+ 5 9701
+ 9702 127
= 9703 1
+ 9692 112
+ 1 9705
+ 9701 127
+ 5 9707
= 9708 8
= 9707 1
+ 9691 112
+ 9679 9711
+ 9700 127
+ 9696 9713
+ 9696 1
= 9714 9715
= 9713 1
+ 9690 112
+ 2836 9718
+ 9699 127
+ 915 9720
+ 915 1
= 9721 9722
= 9720 1
+ 9689 112
+ 5 9725
+ 9698 127
+ 17 9727
= 9728 25
+ 9698 1
+ 4860 1
+ 9697 9731
= 9730 9732
* 569 576
* 112 9734
+ 9735 5
+ 9736 1
+ 9735 8
= 9737 9738
all 9739
spec 23 9680 1421
spec 9740 253 9741
spec 9733 112 9742
refl 9726
law 9744
subst 9729 9725 9682 9743 9745
+ 9699 1
+ 17 9730
= 9747 9748
+ 112 8
= 159 9750
all 9751
spec 23 5 1421
spec 9752 9689 9753
spec 9749 112 9754
subst 9724 9726 9683 9746 9755
refl 9719
law 9757
subst 9723 9718 9683 9756 9758
+ 9700 1
+ 915 9747
= 9760 9761
* 17 576
+ 9763 5
+ 9764 1
+ 9763 8
= 9765 9766
all 9767
spec 23 2836 1421
spec 9768 9690 9769
spec 9762 112 9770
subst 9717 9719 9684 9759 9771
refl 9712
law 9773
subst 9716 9711 9684 9772 9774
+ 9701 1
+ 9696 9760
= 9776 9777
* 17 9734
+ 9779 5
+ 9780 1
+ 9779 8
= 9781 9782
all 9783
spec 23 9679 1421
spec 9784 9691 9785
spec 9778 112 9786
subst 9710 9712 9685 9775 9787
refl 9706
law 9789
subst 9709 9705 9685 9788 9790
+ 9702 1
+ 5 9776
= 9792 9793
spec 23 1 1421
spec 22 9692 9795
spec 9794 112 9796
subst 9704 9706 9686 9791 9797
= 9658 5963
= 9657 1
+ 9678 252
+ 51 9801
* 13 9802
+ 5 17
+ 9695 569
+ 51 9805
* 9804 9806
= 9807 1
+ 9679 2836
+ 1 9809
+ 9810 9690
+ 9696 915
+ 5 9812
+ 9813 9699
= 9814 1
+ 9809 9690
+ 1 9816
+ 9812 9699
+ 5 9818
= 9819 8
+ 9812 1
+ 9696 9722
= 9821 9822
spec 9784 2836 9785
spec 9823 9690 9824
refl 9817
law 9826
subst 9820 9816 9692 9825 9827
+ 9813 1
+ 5 9821
= 9829 9830
spec 22 9809 9795
spec 9831 9690 9832
subst 9815 9817 9693 9828 9833
* 1 9802
* 5 9802
+ 9835 9836
* 5 9806
* 17 9806
+ 9838 9839
= 9840 1
+ 9810 9836
+ 9813 9839
= 9843 9829
= 9839 1
* 5 9801
+ 1301 9846
* 17 51
* 17 9805
+ 9848 9849
= 9850 1
+ 5 9846
+ 17 9849
= 9853 25
+ 9695 1
* 17 9855
+ 9697 70
= 9856 9857
* 112 8
+ 148 311
= 9859 9860
all 9861
spec 74 5 1421
spec 9862 9678 9863
spec 9858 252 9864
refl 9852
law 9866
subst 9854 9846 9689 9865 9867
+ 1 9849
= 9850 9869
refl 9847
law 9871
subst 9870 1301 5 4071 9872
subst 9851 9852 9690 9868 9873
* 17 289
+ 9848 70
= 9875 9876
spec 9862 51 9863
spec 9877 9801 9878
subst 9845 9847 9690 9874 9879
refl 9842
law 9881
subst 9844 9836 9690 9880 9882
+ 1 9839
= 9840 9884
= 9838 1
* 1 9801
+ 52 9887
* 5 9805
+ 1301 9889
= 9890 1
+ 1 9887
+ 5 9889
= 9893 8
* 5 9855
+ 9696 59
= 9895 9896
spec 74 1 1421
spec 73 9678 9898
spec 9897 252 9899
refl 9892
law 9901
subst 9894 9887 9809 9900 9902
+ 1 9889
= 9890 9904
spec 53 1 1421
refl 9888
law 9907
subst 9905 52 1 9906 9908
subst 9891 9892 9810 9903 9909
* 5 289
+ 1301 59
= 9911 9912
spec 73 51 9898
spec 9913 9801 9914
subst 9886 9888 9810 9910 9915
refl 9837
law 9917
subst 9885 9835 9810 9916 9918
subst 9841 9842 9811 9883 9919
* 9804 1
+ 59 70
= 9921 9922
spec 80 1 1421
spec 79 5 9924
spec 9923 9802 9925
subst 9808 9837 9811 9920 9926
subst 9808 9811 9693 9834 9927
* 13 7856
* 9804 7887
= 9930 9921
= 7887 1
+ 9801 51
+ 9805 51
= 9934 1
+ 51 252
+ 9678 9936
+ 9695 289
+ 51 9855
= 9938 9939
+ 9734 8
+ 9734 1
+ 5 9942
= 9941 9943
all 9944
spec 34 9678 1421
spec 9945 51 9946
spec 9940 252 9947
+ 9678 4386
+ 569 51
+ 9695 9950
= 9951 9855
+ 1 569
= 3270 9953
spec 15 252 1421
spec 9954 51 9955
refl 9949
law 9957
subst 9952 4386 9936 9956 9958
+ 9805 1
+ 9695 3270
= 9960 9961
+ 9734 5
+ 9963 1
= 9964 9941
all 9965
spec 23 9678 1421
spec 9966 252 9967
spec 9962 51 9968
subst 9935 9949 9937 9959 9969
subst 9935 9937 9802 9948 9970
s 9801
= 1 9934
+ 9801 0
s 9974
+ 9805 0
s 9976
= 9977 193
add0 9801
law 9979
refl 9975
law 9981
subst 9978 9974 9801 9980 9982
addS 9801 0
law 9984
subst 9935 9975 9972 9983 9985
refl 9933
law 9987
subst 9973 9933 9972 9986 9988
= 7887 193
= 7886 1
* 4372 252
* 9936 569
= 9993 1
+ 252 9678
spec 9954 9678 9955
+ 9323 9678
* 51 569
+ 9998 9695
+ 1 9695
= 9999 10000
spec 56 252 1421
refl 9997
law 10003
subst 10001 9323 252 10002 10004
* 9936 1
+ 55 2835
= 10006 10007
spec 5955 127 5956
spec 10008 252 10009
subst 9994 9997 9995 10005 10010
subst 9994 9995 9801 9996 10011
= 7886 4119
= 620 1
= 1 4386
= 4386 1
= 3982 193
add0 127
law 10018
refl 5970
law 10020
subst 10017 5969 127 10019 10021
addS 127 0
law 10023
subst 10016 5970 618 10022 10024
refl 4384
law 10026
subst 10015 4384 618 10025 10027
subst 10014 4384 4372 4389 10028
refl 7855
law 10030
subst 10013 618 4372 10029 10031
subst 9991 9992 9801 10012 10032
refl 7856
law 10034
subst 9990 7855 9801 10033 10035
subst 9932 9972 9933 9989 10036
subst 9932 9933 9802 9971 10037
refl 9929
law 10039
subst 9931 7856 9802 10038 10040
= 9657 7892
spec 2646 1 2647
refl 9653
law 10044
subst 10042 8 13 10043 10045
subst 9800 9929 9803 10041 10046
subst 9800 9803 9693 9928 10047
refl 9654
law 10049
subst 9799 9653 9693 10048 10050
subst 9688 9694 9686 9798 10051
subst 9687 9654 9686 10052 10050
+ 9683 9810
+ 4860 127
+ 9697 10055
+ 17 10056
+ 10057 9813
= 10058 1
+ 2836 9682
+ 9679 10060
+ 1 10061
+ 5 10062
+ 915 10056
+ 9696 10064
+ 5 10065
+ 17 10066
= 10067 1
+ 5 10061
+ 1 10069
+ 17 10065
+ 5 10071
= 10072 8
= 10071 1
+ 5 10060
+ 9679 10075
+ 17 10064
+ 9696 10077
= 10078 9715
+ 17 9722
+ 915 25
= 10080 10081
+ 5 113
= 9750 10083
all 10084
spec 34 5 1421
spec 10085 2836 10086
spec 10082 9682 10087
refl 10076
law 10089
subst 10079 10075 9684 10088 10090
+ 17 9715
+ 9696 25
= 10092 10093
spec 10085 9679 10086
spec 10094 10060 10095
subst 10074 10076 9685 10091 10096
refl 10070
law 10098
subst 10073 10069 9685 10097 10099
spec 10085 1 10086
spec 32 10061 10101
subst 10068 10070 9686 10100 10102
+ 9682 9810
+ 5 10104
+ 10056 9813
+ 17 10106
= 10107 25
= 10106 1
+ 2836 9681
+ 9679 10110
+ 1 10111
+ 9680 10112
+ 915 10055
+ 9696 10114
+ 5 10115
+ 9697 10116
= 10117 1
+ 9680 10111
+ 1 10119
+ 9697 10115
+ 5 10121
= 10122 8
= 10121 1
+ 9680 10110
+ 9679 10125
+ 9697 10114
+ 9696 10127
= 10128 9715
+ 9697 9722
+ 9697 1
+ 915 10131
= 10130 10132
+ 9735 1
+ 5 10134
= 9738 10135
all 10136
spec 34 9680 1421
spec 10137 2836 10138
spec 10133 9681 10139
refl 10126
law 10141
subst 10129 10125 10060 10140 10142
+ 9697 9715
+ 9696 10131
= 10144 10145
spec 10137 9679 10138
spec 10146 10110 10147
subst 10124 10126 10061 10143 10148
refl 10120
law 10150
subst 10123 10119 10061 10149 10151
+ 9697 8
+ 5 10131
= 10153 10154
spec 10137 1 10138
spec 10155 10111 10156
subst 10118 10120 10062 10152 10157
+ 9681 9810
+ 9680 10159
+ 10055 9813
+ 9697 10161
= 10162 10131
= 10161 1
+ 2836 112
+ 9679 10165
+ 1 10166
+ 253 10167
+ 915 127
+ 9696 10169
+ 5 10170
+ 4860 10171
= 10172 1
+ 253 10166
+ 1 10174
+ 4860 10170
+ 5 10176
= 10177 8
= 10176 1
+ 253 10165
+ 9679 10180
+ 4860 10169
+ 9696 10182
= 10183 9715
+ 4860 9722
+ 915 9731
= 10185 10186
+ 6098 8
+ 6098 1
+ 5 10189
= 10188 10190
all 10191
spec 34 253 1421
spec 10192 2836 10193
spec 10187 112 10194
refl 10181
law 10196
subst 10184 10180 10110 10195 10197
+ 4860 9715
+ 9696 9731
= 10199 10200
spec 10192 9679 10193
spec 10201 10165 10202
subst 10179 10181 10111 10198 10203
refl 10175
law 10205
subst 10178 10174 10111 10204 10206
+ 4860 8
+ 5 9731
= 10208 10209
spec 10192 1 10193
spec 10210 10166 10211
subst 10173 10175 10112 10207 10212
+ 112 9810
+ 253 10214
+ 127 9813
+ 4860 10216
= 10217 9731
= 10216 1
+ 112 9809
+ 1 10220
+ 127 9812
+ 5 10222
= 10223 8
= 10222 1
+ 112 2836
+ 9679 10226
+ 127 915
+ 9696 10228
= 10229 9715
spec 5964 2836 5965
refl 10227
law 10232
subst 10230 10226 10165 10231 10233
+ 127 9715
+ 9696 128
= 10235 10236
+ 252 8
+ 5 3238
= 10238 10239
all 10240
spec 34 112 1421
spec 10241 9679 10242
spec 10237 2836 10243
subst 10225 10227 10166 10234 10244
refl 10221
law 10246
subst 10224 10220 10166 10245 10247
spec 10241 1 10242
spec 4379 9809 10249
subst 10219 10221 10167 10248 10250
refl 10215
law 10252
subst 10218 10214 10167 10251 10253
+ 10055 1
+ 4860 128
= 10255 10256
+ 6098 5
+ 10258 1
= 10259 10188
all 10260
spec 23 253 1421
spec 10261 112 10262
spec 10257 9810 10263
subst 10164 10215 10168 10254 10264
subst 10164 10168 10112 10213 10265
refl 10160
law 10267
subst 10163 10159 10112 10266 10268
+ 10056 1
+ 9697 10255
= 10270 10271
spec 9740 9681 9741
spec 10272 9810 10273
subst 10109 10160 10113 10269 10274
subst 10109 10113 10062 10158 10275
refl 10105
law 10277
subst 10108 10104 10062 10276 10278
+ 10057 1
+ 17 10270
= 10280 10281
spec 9752 9682 9753
spec 10282 9810 10283
subst 10059 10105 10063 10279 10284
subst 10059 10063 9686 10103 10285
+ 9683 8447
+ 10057 9670
= 10288 10280
= 9670 1
* 9802 1
* 9806 5
= 10292 1
* 9801 1
+ 55 10294
* 9805 5
+ 218 10296
= 10297 1
+ 1 10294
+ 5 10296
= 10300 8
= 10296 1
* 9678 1
+ 10303 2835
* 9695 5
+ 10305 2724
= 10306 1
+ 9679 2835
+ 9696 2724
= 10309 9715
* 569 1
= 10311 4119
spec 66 252 1421
spec 10312 1 10313
refl 10308
law 10315
subst 10310 2835 2836 10314 10316
+ 1 2724
= 10306 10318
= 10305 1
* 127 2836
* 252 915
= 10322 1
* 4250 252
* 253 1
* 5 2835
= 10325 10326
spec 85 127 4246
spec 10327 252 10328
* 1944 252
* 4261 569
= 10331 4119
spec 2837 1 2838
refl 10330
law 10334
subst 10332 1944 4250 10333 10335
= 1 10331
* 2724 1
* 569 59
= 10338 10339
all 10340
spec 86 127 1421
spec 10341 1 10342
spec 4264 252 10343
subst 10337 10330 10321 10344 10335
subst 10323 10330 10324 10336 10345
subst 10323 10324 9679 10329 10346
* 127 2835
* 252 2724
= 10349 2835
refl 10348
law 10351
subst 10350 2835 2836 10314 10352
* 9695 1
* 252 10311
= 10354 10355
spec 10341 252 10342
spec 10356 1 10357
subst 10320 10348 10321 10353 10358
subst 10320 10321 9679 10347 10359
refl 10304
law 10361
subst 10319 10303 9679 10360 10362
subst 10307 10308 9809 10317 10363
* 9805 1
+ 10354 10311
= 10365 10366
* 9963 1
* 9734 1
+ 10369 59
= 10368 10370
all 10371
spec 80 9678 1421
spec 10372 252 10373
spec 10367 1 10374
subst 10302 10304 9809 10364 10375
refl 10299
law 10377
subst 10301 10294 9809 10376 10378
+ 1 10296
= 10297 10380
refl 10295
law 10382
subst 10381 55 1 2546 10383
subst 10298 10299 9810 10379 10384
* 9806 1
+ 55 10365
= 10386 10387
spec 5955 9801 5956
spec 10388 1 10389
subst 10293 10295 9810 10385 10390
= 9670 64
subst 10392 7856 9802 10038 9673
subst 10290 10291 9810 10391 10393
refl 10287
law 10395
subst 10289 8447 9810 10394 10396
+ 1 9670
= 9676 10398
= 9667 1
= 9667 5963
= 9666 1
= 9666 70
refl 9660
law 10404
subst 10403 7856 9802 10038 10405
subst 10402 9836 9690 9880 10406
refl 9661
law 10408
subst 10401 9660 9690 10407 10409
subst 10400 9718 9683 9756 10410
+ 9661 8447
refl 10412
law 10413
subst 10399 9661 9683 10411 10414
subst 9677 10287 10054 10397 10415
subst 9677 10054 9686 10286 10416
subst 9677 9686 9654 10053 10417
subst 9669 8447 17 9675 10418
subst 9659 9661 569 9665 10419
mp 9655 9656 10420
intro 10421
mp 9652 1421 10422
intro 10423
gen 10424
mp 9646 1421 10425
intro 10426
dne 10427
mp 9643 1421 10428
intro 10429
gen 10430
mp 522 9638 10431
intro 10432
dne 10433
mp 536 9632 10434
intro 10435
intro 10436
intro 10437
gen 10438
gen 10439
gen 10440
gen 10441
gen 10442
mp 546 9625 10443
intro 10444
+ 3978 17
* 723 10446
+ 112 10447
= 10448 1
* 1 5781
* 17 112
* 1 10451
* 112 112
* 17 10453
* 1 10454
+ 17 10451
+ 5 10456
+ 10455 10457
+ 10452 10458
+ 10450 10459
+ 64 10460
* 5 10446
+ 10462 112
* 10463 618
+ 10464 17
= 1 10465
= 10465 1
+ 10455 10456
+ 10452 10468
+ 10450 10469
+ 64 10470
+ 10471 5
* 5 17
* 5 5786
* 5 2547
* 127 127
* 112 10476
* 5 10477
+ 112 2547
+ 10478 10479
+ 10475 10480
+ 10474 10481
+ 10473 10482
+ 10483 17
= 10484 1
+ 10470 5
+ 64 10486
+ 10482 17
+ 10473 10488
+ 10473 1
= 10489 10490
= 10488 1
+ 10469 5
+ 10450 10493
+ 10481 17
+ 10474 10495
+ 10474 1
= 10496 10497
= 10495 1
+ 10468 5
+ 10452 10500
+ 10480 17
+ 10475 10502
+ 10475 1
= 10503 10504
= 10502 1
+ 10456 5
+ 10455 10507
+ 10479 17
+ 10478 10509
+ 10478 1
= 10510 10511
= 10509 1
+ 5 10451
+ 17 10514
+ 112 25
+ 17 113
= 10516 10517
spec 4380 5 4381
spec 10518 10451 10519
+ 10451 5
+ 17 10521
+ 2547 17
+ 112 10523
= 10524 113
+ 2547 1
+ 1 2547
= 10526 10527
spec 15 10451 1421
spec 10528 5 10529
refl 10522
law 10531
subst 10525 10521 10514 10530 10532
+ 10479 1
+ 112 10526
= 10534 10535
spec 4399 10451 4400
spec 10536 5 10537
subst 10513 10522 10515 10533 10538
subst 10513 10515 10457 10520 10539
refl 10508
law 10541
subst 10512 10507 10457 10540 10542
+ 10480 1
+ 10478 10534
= 10544 10545
* 252 252
* 127 10547
* 17 10548
+ 10549 5
+ 10550 1
+ 10549 8
= 10551 10552
all 10553
spec 23 10455 1421
spec 10554 10456 10555
spec 10546 5 10556
subst 10506 10508 10458 10543 10557
refl 10501
law 10559
subst 10505 10500 10458 10558 10560
+ 10481 1
+ 10475 10544
= 10562 10563
* 17 9678
+ 10565 5
+ 10566 1
+ 10565 8
= 10567 10568
all 10569
spec 23 10452 1421
spec 10570 10468 10571
spec 10564 5 10572
subst 10499 10501 10459 10561 10573
refl 10494
law 10575
subst 10498 10493 10459 10574 10576
+ 10482 1
+ 10474 10562
= 10578 10579
* 17 854
+ 10581 5
+ 10582 1
+ 10581 8
= 10583 10584
all 10585
spec 23 10450 1421
spec 10586 10469 10587
spec 10580 5 10588
subst 10492 10494 10460 10577 10589
refl 10487
law 10591
subst 10491 10486 10460 10590 10592
+ 10483 1
+ 10473 10578
= 10594 10595
+ 10521 1
+ 10451 8
= 10597 10598
all 10599
spec 23 64 1421
spec 10600 10470 10601
spec 10596 5 10602
subst 10485 10487 10461 10593 10603
= 10465 42
= 10464 1
+ 10452 17
+ 64 10607
* 10608 4318
+ 10475 112
+ 10473 10610
* 10611 4372
= 10612 1
+ 64 10450
+ 10614 10469
+ 10473 10474
+ 10616 1
+ 10473 10497
= 10617 10618
spec 10600 10450 10601
spec 10619 10469 10620
* 64 4318
* 10607 4318
+ 10622 10623
* 10473 4372
* 10610 4372
+ 10625 10626
= 10627 1
+ 10614 10623
+ 10616 10626
= 10630 10617
= 10626 1
+ 10452 10455
+ 10633 10456
+ 10475 10478
+ 10635 1
+ 10475 10511
= 10636 10637
spec 10570 10455 10571
spec 10638 10456 10639
* 10452 4318
* 17 4318
+ 10641 10642
* 10475 4372
* 112 4372
+ 10644 10645
= 10646 1
+ 10633 10642
+ 10635 10645
= 10649 10636
= 10645 1
+ 9848 10451
+ 2483 2547
= 10653 10527
spec 53 17 1421
refl 10652
law 10656
subst 10654 9848 17 10655 10657
* 112 289
+ 2483 311
= 10659 10660
* 127 8
+ 2716 1944
= 10662 10663
all 10664
spec 74 17 1421
spec 10665 51 10666
spec 10661 112 10667
subst 10651 10652 10456 10658 10668
refl 10648
law 10670
subst 10650 10642 10456 10669 10671
+ 1 10645
= 10646 10673
= 10644 1
* 10452 51
* 10452 112
+ 10676 10677
* 10475 51
* 10475 127
+ 10679 10680
= 10681 1
+ 10452 10677
+ 10475 10680
= 10684 10504
= 10680 1
* 10451 112
* 1 10687
* 2547 127
* 5 10689
= 10690 59
* 2547 1
* 112 1944
= 10692 10693
all 4260
spec 86 17 1421
spec 10695 112 10696
spec 10694 112 10697
refl 10688
law 10699
subst 10691 10687 10454 10698 10700
* 10475 1
* 5 10692
= 10702 10703
spec 85 10451 4246
spec 10704 112 10705
subst 10686 10688 10455 10701 10706
refl 10683
law 10708
subst 10685 10677 10455 10707 10709
+ 1 10680
= 10681 10711
spec 53 10452 1421
refl 10678
law 10714
subst 10712 10676 10452 10713 10715
subst 10682 10683 10633 10710 10716
* 10475 289
+ 10679 10702
= 10718 10719
* 10565 8
* 10565 5
* 10565 1
+ 10722 10723
= 10721 10724
all 10725
spec 74 10452 1421
spec 10726 51 10727
spec 10720 112 10728
subst 10675 10678 10633 10717 10729
refl 10643
law 10731
subst 10674 10641 10633 10730 10732
subst 10647 10648 10634 10672 10733
* 10610 1
+ 10702 311
= 10735 10736
* 10566 1
+ 10723 59
= 10738 10739
all 10740
spec 80 10452 1421
spec 10741 17 10742
spec 10737 4318 10743
subst 10632 10643 10634 10734 10744
subst 10632 10634 10469 10640 10745
refl 10629
law 10747
subst 10631 10623 10469 10746 10748
+ 1 10626
= 10627 10750
= 10625 1
* 64 51
* 64 112
+ 10753 10754
* 10473 51
* 10473 127
+ 10756 10757
= 10758 1
+ 64 10754
+ 10473 10757
= 10761 10490
* 10473 1
* 5 70
= 10763 10764
spec 85 5 4246
spec 10765 112 10766
refl 10760
law 10768
subst 10762 10754 10450 10767 10769
+ 1 10757
= 10758 10771
spec 53 64 1421
refl 10755
law 10774
subst 10772 10753 64 10773 10775
subst 10759 10760 10614 10770 10776
* 10473 289
+ 10756 10763
= 10778 10779
* 10451 8
* 10451 5
* 10451 1
+ 10782 10783
= 10781 10784
all 10785
spec 74 64 1421
spec 10786 51 10787
spec 10780 112 10788
subst 10752 10755 10614 10777 10789
refl 10624
law 10791
subst 10751 10622 10614 10790 10792
subst 10628 10629 10615 10749 10793
* 10611 1
+ 10763 10735
= 10795 10796
* 10521 1
+ 10783 59
= 10798 10799
all 10800
spec 80 64 1421
spec 10801 10607 10802
spec 10797 4318 10803
subst 10613 10624 10615 10794 10804
subst 10613 10615 10471 10621 10805
* 10608 356
* 10611 618
= 10808 10795
refl 10807
law 10810
subst 10809 356 4318 5983 10811
* 1 618
= 10464 10813
= 10463 1
+ 64 10452
+ 10816 17
+ 10473 10475
+ 10818 1
+ 10473 10504
= 10819 10820
spec 10600 10452 10601
spec 10821 17 10822
= 10463 4344
= 10462 1
* 1 10514
* 5 25
+ 10473 59
= 10827 10828
spec 73 5 9898
spec 10829 10451 10830
= 10462 59
= 10446 1
= 10446 42
spec 4251 17 4252
refl 502
law 10836
subst 10834 406 10451 10835 10837
subst 10833 10521 10514 10530 10838
refl 505
law 10840
subst 10832 502 10514 10839 10841
subst 10825 10826 10816 10831 10842
refl 506
law 10844
subst 10824 505 10816 10843 10845
subst 10815 10817 10608 10823 10846
refl 507
law 10848
subst 10814 506 10608 10847 10849
subst 10606 10807 10609 10812 10850
subst 10606 10609 10471 10806 10851
refl 508
law 10853
subst 10605 507 10471 10852 10854
subst 10467 10472 10461 10604 10855
subst 10466 508 10461 10856 10854
+ 10455 10514
+ 10452 10858
+ 10450 10859
+ 64 10860
+ 17 10861
+ 17 2547
+ 10478 10863
+ 10475 10864
+ 10474 10865
+ 10473 10866
+ 112 10867
= 10868 1
+ 17 10860
+ 64 10870
+ 112 10866
+ 10473 10872
= 10873 10490
= 10872 1
+ 17 10859
+ 10450 10876
+ 112 10865
+ 10474 10878
= 10879 10497
= 10878 1
+ 17 10858
+ 10452 10882
+ 112 10864
+ 10475 10884
= 10885 10504
= 10884 1
+ 10455 10515
+ 112 10863
+ 10478 10889
= 10890 10511
refl 10888
law 10892
subst 10891 10515 10457 10520 10893
+ 112 10511
+ 10478 113
= 10895 10896
spec 4380 10455 4381
spec 10897 10514 10898
subst 10887 10888 10458 10894 10899
refl 10883
law 10901
subst 10886 10882 10458 10900 10902
+ 112 10504
+ 10475 113
= 10904 10905
spec 4380 10452 4381
spec 10906 10858 10907
subst 10881 10883 10459 10903 10908
refl 10877
law 10910
subst 10880 10876 10459 10909 10911
+ 112 10497
+ 10474 113
= 10913 10914
spec 4380 10450 4381
spec 10915 10859 10916
subst 10875 10877 10460 10912 10917
refl 10871
law 10919
subst 10874 10870 10460 10918 10920
+ 112 10490
+ 10473 113
= 10922 10923
spec 4380 64 4381
spec 10924 10860 10925
subst 10869 10871 10461 10921 10926
= 10448 113
= 10447 1
+ 1 1036
+ 51 10930
* 10931 10514
+ 5 2607
+ 51 10933
* 10934 10863
= 10935 1
+ 10450 10633
+ 64 10937
+ 10514 10938
+ 10474 10635
+ 10473 10940
+ 10863 10941
= 10942 1
+ 10455 10451
+ 10452 10944
+ 10450 10945
+ 64 10946
+ 5 10947
+ 10478 2547
+ 10475 10949
+ 10474 10950
+ 10473 10951
+ 17 10952
= 10953 1
+ 5 10946
+ 64 10955
+ 17 10951
+ 10473 10957
= 10958 10490
= 10957 1
+ 5 10945
+ 10450 10961
+ 17 10950
+ 10474 10963
= 10964 10497
= 10963 1
+ 5 10944
+ 10452 10967
+ 17 10949
+ 10475 10969
= 10970 10504
+ 17 10511
+ 10478 25
= 10972 10973
spec 10085 10455 10086
spec 10974 10451 10975
refl 10968
law 10977
subst 10971 10967 10858 10976 10978
+ 17 10504
+ 10475 25
= 10980 10981
spec 10085 10452 10086
spec 10982 10944 10983
subst 10966 10968 10859 10979 10984
refl 10962
law 10986
subst 10965 10961 10859 10985 10987
+ 17 10497
+ 10474 25
= 10989 10990
spec 10085 10450 10086
spec 10991 10945 10992
subst 10960 10962 10860 10988 10993
refl 10956
law 10995
subst 10959 10955 10860 10994 10996
+ 17 10490
+ 10473 25
= 10998 10999
spec 10085 64 10086
spec 11000 10946 11001
subst 10954 10956 10861 10997 11002
+ 10451 10938
+ 5 11004
+ 2547 10941
+ 17 11006
= 11007 25
= 11006 1
+ 10451 10937
+ 64 11010
+ 2547 10940
+ 10473 11012
= 11013 10490
= 11012 1
+ 10451 10633
+ 10450 11016
+ 2547 10635
+ 10474 11018
= 11019 10497
= 11018 1
+ 10451 10455
+ 10452 11022
+ 2547 10478
+ 10475 11024
= 11025 10504
spec 10528 10455 10529
refl 11023
law 11028
subst 11026 11022 10944 11027 11029
+ 2547 10504
+ 10475 10526
= 11031 11032
+ 9678 8
+ 9678 1
+ 5 11035
= 11034 11036
all 11037
spec 34 10451 1421
spec 11038 10452 11039
spec 11033 10455 11040
subst 11021 11023 10945 11030 11041
refl 11017
law 11043
subst 11020 11016 10945 11042 11044
+ 2547 10497
+ 10474 10526
= 11046 11047
spec 11038 10450 11039
spec 11048 10633 11049
subst 11015 11017 10946 11045 11050
refl 11011
law 11052
subst 11014 11010 10946 11051 11053
+ 2547 10490
+ 10473 10526
= 11055 11056
spec 11038 64 11039
spec 11057 10937 11058
subst 11009 11011 10947 11054 11059
refl 11005
law 11061
subst 11008 11004 10947 11060 11062
+ 10863 1
+ 17 10526
= 11064 11065
spec 9752 10451 9753
spec 11066 10938 11067
subst 10943 11005 10948 11063 11068
subst 10943 10948 10861 11003 11069
* 51 10514
* 10930 10514
+ 11071 11072
* 51 10863
* 10933 10863
+ 11074 11075
= 11076 1
+ 10514 11072
+ 10863 11075
= 11079 11064
= 11075 1
+ 10450 10455
+ 10816 11082
+ 10474 10478
+ 10818 11084
= 11085 1
+ 10452 11082
+ 64 11087
+ 10475 11084
+ 10473 11089
= 11090 10490
+ 10475 10497
+ 10474 10504
= 11092 11093
+ 10565 1
+ 5 11095
= 10568 11096
all 11097
spec 34 10452 1421
spec 11098 10450 11099
spec 11094 10455 11100
refl 11088
law 11102
subst 11091 11087 10937 11101 11103
spec 10821 11082 10822
subst 11086 11088 10938 11104 11105
* 1036 10514
+ 10826 11107
* 5 10863
* 2607 10863
+ 11109 11110
= 11111 1
+ 10816 11107
+ 10818 11110
= 11114 10819
= 11110 1
* 1036 5
* 1036 10451
+ 11117 11118
* 2607 17
* 2607 2547
+ 11120 11121
= 11122 1
+ 10450 11118
+ 10474 11121
= 11125 10497
= 11121 1
* 112 10451
* 1 11128
* 127 2547
* 5 11130
= 11131 59
= 11130 1
* 406 112
* 3978 127
= 11135 4250
refl 11134
law 11137
subst 11136 406 10451 10835 11138
= 1 11135
* 3978 1
* 127 311
= 11141 11142
spec 4265 17 4266
spec 11143 112 11144
subst 11140 11134 11128 11145 11138
subst 11133 11134 10687 11139 11146
subst 11133 10687 10454 10698 11147
refl 11129
law 11149
subst 11132 11128 10454 11148 11150
spec 4245 10451 4247
subst 11127 11129 10455 11151 11152
refl 11124
law 11154
subst 11126 11118 10455 11153 11155
+ 1 11121
= 11122 11157
= 11120 1
* 1 148
* 5 146
= 11161 59
refl 11160
law 11163
subst 11162 148 5781 5794 11164
spec 4245 5 4247
subst 11159 11160 10450 11165 11166
refl 11119
law 11168
subst 11158 11117 10450 11167 11169
subst 11123 11124 11082 11156 11170
* 2607 25
+ 11120 4243
= 11172 11173
* 2584 8
* 2584 5
* 2584 1
+ 11176 11177
= 11175 11178
all 11179
spec 74 1036 1421
spec 11180 5 11181
spec 11174 10451 11182
subst 11116 11119 11082 11171 11183
refl 11113
law 11185
subst 11115 11107 11082 11184 11186
+ 1 11110
= 11111 11188
refl 11108
law 11190
subst 11189 10826 10816 10831 11191
subst 11112 11113 11083 11187 11192
* 10933 1
+ 59 4243
= 11194 11195
spec 79 1036 9924
spec 11196 10514 11197
subst 11081 11108 11083 11193 11198
subst 11081 11083 10938 11106 11199
refl 11078
law 11201
subst 11080 11072 10938 11200 11202
+ 1 11075
= 11076 11204
= 11074 1
* 51 10451
+ 218 11207
* 51 2547
+ 2611 11209
= 11210 1
+ 5 11207
+ 17 11209
= 11213 25
spec 56 10451 1421
refl 11212
law 11216
subst 11214 11207 10451 11215 11217
+ 1 11209
= 11210 11219
refl 11208
law 11221
subst 11220 218 5 2669 11222
subst 11211 11212 10514 11218 11223
* 51 25
+ 2611 55
= 11225 11226
* 51 8
+ 218 55
= 11228 11229
all 11230
spec 74 51 1421
spec 11231 5 11232
spec 11227 10451 11233
subst 11206 11208 10514 11224 11234
refl 11073
law 11236
subst 11205 11071 10514 11235 11237
subst 11077 11078 10939 11203 11238
* 10934 1
+ 55 11194
= 11240 11241
spec 5955 10930 5956
spec 11242 10514 11243
subst 10936 11073 10939 11239 11244
subst 10936 10939 10861 11070 11245
* 10931 502
* 10934 10446
= 11248 11240
refl 11247
law 11250
subst 11249 502 10514 10839 11251
* 1 10446
= 10447 11253
= 723 1
+ 10930 51
+ 10933 51
= 11257 1
+ 51 1036
+ 1 11259
+ 5 289
+ 51 8
= 11261 11262
spec 34 1 1421
spec 33 51 11264
spec 11263 1036 11265
+ 1036 51
+ 1 11267
+ 2607 51
+ 5 11269
= 11270 8
+ 2607 1
+ 1 2607
= 11272 11273
spec 15 1036 1421
spec 11274 51 11275
refl 11268
law 11277
subst 11271 11267 11259 11276 11278
+ 10933 1
+ 5 11272
= 11280 11281
spec 22 1036 9795
spec 11282 51 11283
subst 11258 11268 11260 11279 11284
subst 11258 11260 10931 11266 11285
s 10930
= 1 11257
+ 10930 0
s 11289
+ 10933 0
s 11291
= 11292 193
add0 10930
law 11294
refl 11290
law 11296
subst 11293 11289 10930 11295 11297
addS 10930 0
law 11299
subst 11258 11290 11287 11298 11300
refl 11256
law 11302
subst 11288 11256 11287 11301 11303
= 723 193
= 625 1
* 4318 1
* 4372 5
= 11308 1
+ 55 311
+ 218 2716
= 11311 1
+ 1 311
+ 5 2716
= 11314 8
refl 11313
law 11316
subst 11315 311 1036 4253 11317
+ 1 2716
= 11311 11319
refl 11310
law 11321
subst 11320 55 1 2546 11322
subst 11312 11313 10930 11318 11323
spec 5951 1 5957
subst 11309 11310 10930 11324 11325
= 625 64
refl 361
law 11328
subst 11327 356 4318 5983 11329
subst 11306 11307 10930 11326 11330
refl 501
law 11332
subst 11305 361 10930 11331 11333
subst 11255 11287 11256 11304 11334
subst 11255 11256 10931 11286 11335
refl 503
law 11337
subst 11254 501 10931 11336 11338
subst 10929 11247 10932 11252 11339
subst 10929 10932 10861 11246 11340
refl 504
law 11342
subst 10928 503 10861 11341 11343
subst 10449 10862 10461 10927 11344
subst 10449 10461 508 10857 11345
gen 11346
gen 11347
gen 11348
gen 11349
mp 513 10445 11350
intro 11351
imp 480 9198
all 11353
imp 11354 89
all 11355
imp 11356 89
imp 204 11357
all 11358
spec 11358 1 1421
spec 92 1 1421
mp 92 11360 11361
intro 11362
imp 360 9198
all 11364
imp 11365 89
all 11366
imp 11367 89
imp 436 11368
imp 11358 11369
all 11370
= 7 0
imp 11372 89
all 11373
imp 11374 89
imp 11375 491
all 11376
imp 11377 89
all 11378
imp 11379 89
imp 97 11380
ind 11358
* 6 112
s 11383
* 11384 1
* 238 0
s 11386
= 11385 11387
imp 11388 89
all 11389
imp 11390 89
imp 11375 11391
all 11392
spec 11378 0 1421
spec 181 1 1421
imp 97 186
imp 236 11396
= 722 17
imp 11398 89
all 11399
imp 11400 89
imp 108 1683
imp 11401 11402
all 11403
spec 125 193 1421
spec 11404 0 11405
spec 11397 1 11406
mp 11375 11407 1421
mp 97 11408 5016
mp 180 11395 11409
intro 11410
dne 11411
intro 11412
gen 11413
mp 11393 11394 11414
intro 11415
intro 11416
mp 11381 11382 11417
spec 8406 5 8407
mp 102 11419 8409
mp 436 11420 1421
mp 204 1421 11421
= 7 618
imp 11423 89
all 11424
imp 11425 89
* 7887 17
s 11427
= 9208 11428
imp 11429 89
all 11430
imp 11431 89
imp 11426 11432
all 11433
imp 11434 89
all 11435
imp 11436 89
* 441 5
= 11438 9420
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
all 11443
= 113 112
imp 11445 89
all 11446
imp 11447 89
* 571 5
= 11449 9431
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 9189 11456
imp 9359 11457
imp 7885 11458
imp 1227 11459
imp 7458 7931
imp 302 11461
all 11462
* 742 5
s 9456
= 11464 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 436 11472
imp 8012 11473
imp 11463 11474
imp 2886 11475
all 11476
= 59 747
imp 11478 89
all 11479
imp 11480 89
imp 421 11481
imp 302 11482
all 11483
* 775 5
* 7156 1
s 11486
= 11485 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 436 11494
imp 432 11495
imp 11484 11496
imp 2951 11497
all 11498
all 11499
spec 457 112 1421
spec 11500 17 11501
spec 11477 17 11502
spec 11460 5 11503
mp 417 11504 1421
mp 428 11505 1421
spec 92 17 1421
mp 11448 11506 11507
mp 797 11508 1421
= 7 620
imp 11510 89
all 11511
imp 11512 89
* 9561 17
s 11514
= 9593 11515
imp 11516 89
all 11517
imp 11518 89
imp 11513 11519
all 11520
imp 11521 89
all 11522
imp 11523 89
= 7 846
imp 11525 89
all 11526
imp 11527 89
* 8156 1
* 8187 17
s 11530
= 11529 11531
imp 11532 89
all 11533
imp 11534 89
imp 11528 11535
all 11536
imp 11537 89
all 11538
imp 11539 89
* 127 11515
+ 11541 17
* 9561 11542
s 11543
= 9593 11544
imp 11545 89
all 11546
imp 11547 89
imp 11513 11548
all 11549
* 17 9420
+ 11551 1
spec 11538 11552 1421
* 775 1
= 11554 5
imp 11555 89
all 11556
imp 11557 89
s 9670
* 9257 11559
* 112 11559
+ 11561 5
* 7887 11562
s 11563
= 1 11544
* 9561 1
s 11566
* 127 11567
+ 11568 1
* 9561 11569
s 11570
* 9563 11567
= 11571 11572
* 8187 1
s 11574
* 5 11575
+ 11576 1
* 8187 11577
s 11578
* 8187 5
s 11580
* 11581 11575
= 11579 11582
all 11583
spec 468 7887 1421
spec 11584 112 11585
spec 11573 5 11586
refl 11564
law 11588
subst 11565 11564 11560 11587 11589
imp 1606 89
* 9563 11515
= 9593 11592
imp 11593 89
all 11594
imp 11595 89
* 8187 252
s 11597
= 11554 11598
imp 11599 89
all 11600
imp 11601 89
* 11598 5
= 11554 11603
imp 11604 89
all 11605
imp 11606 89
imp 11602 11607
= 9513 17
imp 11609 89
all 11610
imp 11611 89
= 9513 69
imp 11613 89
all 11614
imp 11615 89
imp 11612 11616
all 11617
* 193 569
s 11619
spec 322 11620 1421
spec 11618 9257 11621
spec 11608 11559 11622
= 7 252
imp 11624 89
all 11625
imp 11626 89
= 11529 11598
imp 11628 89
all 11629
imp 11630 89
imp 9590 11631
spec 11632 1 1421
spec 209 127 9143
spec 325 1 1421
spec 324 127 11635
mp 11513 11636 1421
mp 7303 11634 11637
mp 11591 11638 1421
mp 11627 11633 11639
mp 9597 11623 11640
mp 11596 1421 11641
intro 11642
* 8187 112
s 11644
* 11598 11645
= 11529 11646
imp 11647 89
all 11648
imp 11649 89
subst 1400 1 127 1421 1585
* 846 747
s 11652
* 11653 1
= 11654 5
imp 11655 89
all 11656
imp 11657 89
* 11559 9257
= 1 11592
* 9563 1
* 1 9563
= 11661 11662
spec 66 9257 1421
spec 11663 11559 11664
refl 11560
law 11666
subst 11660 11560 11659 11665 11667
* 7126 1
= 11669 11515
imp 11670 89
all 11671
imp 11672 89
= 11654 11645
imp 11674 89
all 11675
imp 11676 89
* 11645 5
= 11654 11678
imp 11679 89
all 11680
imp 11681 89
imp 11677 11682
* 2286 780
s 11684
* 11685 1
= 11686 17
imp 11687 89
all 11688
imp 11689 89
= 11686 69
imp 11691 89
all 11692
imp 11693 89
imp 11690 11694
all 11695
spec 322 7097 1421
spec 11696 11559 11697
spec 11683 9257 11698
* 7097 17
= 11700 11559
spec 11671 17 1421
mp 11701 11702 1421
intro 11703
mp 11673 11699 11704
subst 11658 11659 11560 11668 11705
subst 11650 127 1 11651 11706
mp 11596 1421 11707
intro 11708
mp 11591 11643 11709
intro 11710
dne 11711
subst 11558 11560 11564 11590 11712
intro 11713
gen 11714
mp 11550 11553 11715
intro 11716
mp 11540 1421 11717
intro 11718
gen 11719
mp 11441 1421 11720
intro 11721
dne 11722
mp 11524 1421 11723
intro 11724
gen 11725
mp 11444 11509 11726
intro 11727
dne 11728
mp 11437 1421 11729
intro 11730
gen 11731
mp 11356 11422 11732
intro 11733
dne 11734
intro 11735
intro 11736
gen 11737
mp 11371 11418 11738
mp 11359 11363 11739
intro 11740
intro 11741
gen 11742
gen 11743
mp 500 11352 11744
intro 11745
* 17 5747
+ 11747 5
* 112 11748
s 11749
= 11750 1
* 17 17
* 5 11752
* 1 11753
+ 5960 10473
+ 11754 11755
+ 51 11756
s 406
* 11758 5747
= 1 11759
= 11759 1
+ 51 10473
+ 51 5960
* 11762 11763
+ 51 10451
* 11765 5782
= 11766 1
+ 11754 10473
+ 11763 11768
* 5 10454
+ 11770 10451
+ 5782 11771
= 11772 1
+ 5960 11768
+ 51 11774
+ 5781 11771
+ 51 11776
= 11777 289
+ 11770 1
+ 5781 11779
+ 5781 1
+ 11770 11781
= 11780 11782
+ 5786 8
+ 5 5787
= 11784 11785
all 11786
spec 34 5960 1421
spec 11787 11754 11788
spec 11783 10473 11789
refl 11775
law 11791
subst 11778 11774 11756 11790 11792
+ 5782 1
+ 51 11781
= 11794 11795
+ 2642 1
= 11797 11262
all 11798
spec 23 51 1421
spec 11799 5960 11800
spec 11796 11768 11801
subst 11773 11775 11757 11793 11802
* 51 11763
* 10473 11763
+ 11804 11805
* 51 5782
* 10451 5782
+ 11807 11808
= 11809 1
+ 11763 11805
+ 5782 11808
= 11812 11794
= 11808 1
+ 10473 11754
+ 10451 1
+ 1 10451
= 11816 11817
spec 15 10473 1421
spec 11818 11754 11819
* 10473 5960
+ 10756 11821
* 10451 51
* 10451 5781
+ 11823 11824
= 11825 1
+ 10473 11821
+ 10451 11824
= 11828 11816
= 11824 1
* 1 11752
* 5 11831
* 5 10453
* 17 11833
= 11834 1
* 64 11752
spec 10765 11752 10766
* 59 11752
* 69 10453
* 1 10453
= 11839 11840
= 70 5960
spec 66 5 1421
spec 11842 1 11843
refl 11838
law 11845
subst 11841 59 64 11844 11846
= 1 11839
* 148 1
* 112 59
= 11849 11850
all 11851
spec 86 5 1421
spec 11852 1 11853
spec 84 11752 11854
subst 11848 11838 11832 11855 11846
subst 11835 11838 11836 11847 11856
subst 11835 11836 11754 11837 11857
* 17 5960
* 5 11859
* 112 5781
* 17 11861
= 11862 70
= 11861 1
* 5960 17
* 5781 1
* 5 311
= 11866 11867
spec 85 17 4246
spec 11868 17 11869
* 70 17
* 148 112
= 11872 1036
= 311 1036
spec 66 17 1421
spec 11874 1 11875
refl 11871
law 11877
subst 11873 70 5960 11876 11878
= 1 11872
spec 10695 1 10696
spec 11851 17 11881
subst 11880 11871 11859 11882 11878
subst 11864 11871 11865 11879 11883
subst 11864 11865 11831 11870 11884
refl 11860
law 11886
subst 11863 11859 11831 11885 11887
* 17 311
= 10783 11889
spec 11852 17 11853
spec 11890 5960 11891
subst 11830 11860 11832 11888 11892
subst 11830 11832 11754 11858 11893
refl 11827
law 11895
subst 11829 11821 11754 11894 11896
+ 1 11824
= 11825 11898
spec 53 10473 1421
refl 11822
law 11901
subst 11899 10756 10473 11900 11902
subst 11826 11827 11815 11897 11903
* 10451 289
+ 11823 10783
= 11905 11906
* 2547 8
* 2547 5
+ 11909 10692
= 11908 11910
all 11911
spec 74 10473 1421
spec 11912 51 11913
spec 11907 5960 11914
subst 11814 11822 11815 11904 11915
subst 11814 11815 11768 11820 11916
refl 11811
law 11918
subst 11813 11805 11768 11917 11919
+ 1 11808
= 11809 11921
= 11807 1
* 51 5960
+ 2467 11924
* 51 5781
+ 2467 11926
= 11927 1
+ 51 11924
+ 51 11926
= 11930 289
spec 56 5960 1421
refl 11929
law 11933
subst 11931 11924 5960 11932 11934
+ 1 11926
= 11927 11936
refl 11925
law 11938
subst 11937 2467 51 2468 11939
subst 11928 11929 11763 11935 11940
* 51 289
+ 2467 55
= 11942 11943
spec 11231 51 11232
spec 11944 5960 11945
subst 11923 11925 11763 11941 11946
refl 11806
law 11948
subst 11922 11804 11763 11947 11949
subst 11810 11811 11769 11920 11950
* 11765 1
+ 55 10783
= 11952 11953
spec 5955 10473 5956
spec 11954 11763 11955
subst 11767 11806 11769 11951 11956
subst 11767 11769 11757 11803 11957
* 11762 459
* 11765 5747
= 11960 11952
= 5747 1
+ 5960 51
+ 1 5781
= 11781 11964
spec 15 5960 1421
spec 11965 51 11966
s 5960
= 1 5785
= 5785 1
+ 5960 0
s 11971
= 5805 193
add0 5960
law 11974
refl 11972
law 11976
subst 11973 11971 5960 11975 11977
addS 5960 0
law 11979
subst 11970 11972 11968 11978 11980
refl 11963
law 11982
subst 11969 11963 11968 11981 11983
= 5747 193
refl 459
law 11986
subst 11985 70 5960 11876 11987
subst 11962 11968 11963 11984 11988
subst 11962 11963 11763 11967 11989
refl 11959
law 11991
subst 11961 459 11763 11990 11992
* 1 5747
= 11759 11994
= 11758 1
+ 10473 51
spec 11818 51 11819
s 10473
+ 10451 51
= 1 12000
= 12000 1
+ 10473 0
s 12003
+ 10451 0
s 12005
= 12006 193
add0 10473
law 12008
refl 12004
law 12010
subst 12007 12003 10473 12009 12011
addS 10473 0
law 12013
subst 12002 12004 11999 12012 12014
refl 11997
law 12016
subst 12001 11997 11999 12015 12017
= 11758 193
spec 11874 5 11875
refl 464
law 12021
subst 12019 69 10473 12020 12022
subst 11996 11999 11997 12018 12023
subst 11996 11997 11762 11998 12024
refl 465
law 12026
subst 11995 464 11762 12025 12027
subst 11761 11959 11764 11993 12028
subst 11761 11764 11757 11958 12029
subst 11760 465 11757 12030 12027
+ 11756 51
+ 5781 10451
+ 11770 12033
+ 12034 51
= 12035 1
+ 51 11755
+ 11754 12037
+ 11770 289
+ 51 11779
= 12039 12040
* 17 10477
+ 12042 8
+ 12042 1
+ 5 12044
= 12043 12045
all 12046
spec 34 11754 1421
spec 12047 51 12048
spec 12041 11755 12049
+ 11755 51
+ 11754 12051
+ 12033 51
+ 11770 12053
= 12054 11779
= 12053 1
+ 5960 11762
+ 5781 289
= 12058 11795
spec 11787 51 11788
spec 12059 10473 12060
+ 5960 11997
+ 5781 12000
= 12063 11781
refl 12062
law 12065
subst 12064 11997 11762 11998 12066
+ 12033 1
+ 5781 11816
= 12068 12069
+ 5786 5
+ 12071 1
= 12072 11784
all 12073
spec 23 5960 1421
spec 12074 10473 12075
spec 12070 51 12076
subst 12056 12062 12057 12067 12077
subst 12056 12057 12037 12061 12078
refl 12052
law 12080
subst 12055 12051 12037 12079 12081
+ 12034 1
+ 11770 12068
= 12083 12084
+ 12042 5
+ 12086 1
= 12087 12043
all 12088
spec 23 11754 1421
spec 12089 11755 12090
spec 12085 51 12091
subst 12036 12052 12038 12082 12092
subst 12036 12038 11757 12050 12093
s 11756
= 1 12035
+ 11756 0
s 12097
+ 12034 0
s 12099
= 12100 193
add0 11756
law 12102
refl 12098
law 12104
subst 12101 12097 11756 12103 12105
addS 11756 0
law 12107
subst 12036 12098 12095 12106 12108
refl 12032
law 12110
subst 12096 12032 12095 12109 12111
= 11750 193
= 11749 1
* 1 10473
+ 12115 5
+ 1 12116
* 17 12117
* 5 10451
+ 12119 17
+ 5 12120
* 112 12121
= 12122 1
* 17 12116
+ 70 12124
* 112 12120
+ 148 12126
= 12127 1
+ 5960 12124
+ 5781 12126
= 12130 11781
= 12126 1
* 17 12115
+ 12133 69
* 112 12119
+ 12135 406
= 12136 1
+ 11754 69
+ 11770 406
= 12139 11779
refl 12138
law 12141
subst 12140 69 10473 12020 12142
+ 1 406
= 12136 12144
= 12135 1
* 17 10473
* 1 12147
* 5 11128
= 12149 59
= 11128 1
* 10473 17
spec 11890 17 11891
* 69 17
= 11134 1036
refl 12154
law 12156
subst 12155 69 10473 12020 12157
= 1 11134
* 406 1
* 112 70
= 12160 12161
spec 10695 5 10696
spec 12162 17 12163
subst 12159 12154 12147 12164 12157
subst 12151 12154 12152 12158 12165
subst 12151 12152 11753 12153 12166
refl 12148
law 12168
subst 12150 12147 11753 12167 12169
* 5960 10473
spec 11868 10473 11869
* 70 10473
* 148 10451
= 12174 10452
refl 12173
law 12176
subst 12175 70 5960 11876 12177
= 1 12174
spec 11851 10473 11881
subst 12179 12173 12133 12180 12177
subst 12146 12173 12171 12178 12181
subst 12146 12171 12148 12172 12182
subst 12146 12148 11754 12170 12183
refl 12134
law 12185
subst 12145 12133 11754 12184 12186
subst 12137 12138 11768 12143 12187
+ 12119 1
* 112 12189
+ 12135 311
= 12190 12191
spec 10665 12115 10666
spec 12192 5 12193
subst 12132 12134 11768 12188 12194
refl 12129
law 12196
subst 12131 12124 11768 12195 12197
+ 1 12126
= 12127 12199
refl 12125
law 12201
subst 12200 70 5960 11876 12202
subst 12128 12129 11774 12198 12203
spec 10665 1 10666
spec 9861 12116 12205
subst 12123 12125 11774 12204 12206
subst 12123 11774 11756 11790 12207
= 11749 311
= 11748 1
+ 12116 1
+ 12120 5
= 12212 1
+ 12115 13
+ 12119 8
+ 5 12189
= 12215 12216
* 17 2547
+ 12218 8
+ 12218 1
+ 5 12220
= 12219 12221
all 12222
spec 34 12115 1421
spec 12223 1 12224
spec 12217 5 12225
+ 12115 8
+ 12119 18
= 12228 12189
refl 12227
law 12230
subst 12229 8 13 10043 12231
+ 12120 1
+ 12119 25
= 12233 12234
+ 12218 5
+ 12236 1
= 12237 12219
all 12238
spec 23 12115 1421
spec 12239 5 12240
spec 12235 1 12241
subst 12213 12227 12214 12232 12242
subst 12213 12214 12117 12226 12243
= 11748 13
= 11747 1
* 5 11763
* 17 5782
= 12248 1
+ 5 12115
spec 2646 12115 2647
* 5 5960
+ 1301 12252
* 17 5781
+ 9848 12254
= 12255 1
+ 5 12252
+ 17 12254
= 12258 25
= 12254 1
* 64 17
spec 10765 17 10766
* 59 17
* 69 112
= 12264 1036
refl 12263
law 12266
subst 12265 59 64 11844 12267
= 1 12264
spec 84 17 11854
subst 12269 12263 12252 12270 12267
subst 12260 12263 12261 12268 12271
subst 12260 12261 12115 12262 12272
refl 12257
law 12274
subst 12259 12252 12115 12273 12275
+ 1 12254
= 12255 12277
refl 12253
law 12279
subst 12278 1301 5 4071 12280
subst 12256 12257 12250 12276 12281
spec 9877 5960 9878
subst 12249 12253 12250 12282 12283
subst 12249 12250 12116 12251 12284
= 11747 70
refl 460
law 12287
subst 12286 459 11763 11990 12288
subst 12246 12247 12116 12285 12289
refl 461
law 12291
subst 12245 460 12116 12290 12292
subst 12210 12211 12117 12244 12293
refl 462
law 12295
subst 12209 461 12117 12294 12296
subst 12114 12118 11756 12208 12297
refl 463
law 12299
subst 12113 462 11756 12298 12300
subst 11751 12095 12032 12112 12301
subst 11751 12032 11757 12094 12302
subst 11751 11757 465 12031 12303
gen 12304
gen 12305
gen 12306
mp 469 11746 12307
intro 12308
* 6473 5
* 7097 1
s 12311
= 12310 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
= 58 252
imp 12320 89
all 12321
spec 7884 193 1421
spec 293 1 1421
mp 293 12323 12324
= 113 127
imp 12326 89
all 12327
imp 12328 89
imp 692 186
imp 7749 12330
spec 11404 17 11405
spec 12331 112 12332
+ 193 5
= 12334 17
spec 478 5 1421
+ 6 17
= 12337 1
+ 51 13
+ 168 5
= 1 12340
= 12340 1
+ 4316 5
= 12343 1
+ 51 18
= 12345 289
refl 11262
law 12347
subst 12346 8 13 10043 12348
+ 4316 1
+ 51 25
= 12350 12351
spec 11799 5 11800
spec 12352 1 12353
subst 12344 11262 12339 12349 12354
= 12340 13
refl 7
law 12357
subst 12356 6 2642 2676 12358
subst 12342 11797 12339 12355 12359
subst 12341 7 12339 12360 12358
+ 289 5
spec 11799 1 11800
spec 11798 5 12363
= 12337 42
= 6 1
spec 15 1 1421
spec 14 51 12367
= 1 2645
= 2645 1
+ 1 0
s 12371
= 2653 193
add0 1
law 12374
refl 12372
law 12376
subst 12373 12371 1 12375 12377
addS 1 0
law 12379
subst 12370 12372 193 12378 12380
refl 5792
law 12382
subst 12369 5792 193 12381 12383
subst 12366 5792 289 12368 12384
refl 12334
law 12386
subst 12365 193 289 12385 12387
subst 12338 12362 12339 12364 12388
subst 12338 12339 7 12361 12389
subst 12338 7 17 1421 12390
mp 12335 12336 12391
intro 12392
mp 480 12333 12393
mp 12329 12394 1421
mp 9189 12325 12395
* 8034 5
s 11669
= 12397 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
* 6473 1
* 6472 6472
* 6472 12407
s 12408
= 12406 12409
imp 12410 89
all 12411
= 289 6472
imp 12413 89
all 12414
imp 12415 89
spec 404 437 1421
= 289 625
imp 12418 89
all 12419
imp 12420 89
imp 302 12421
imp 9367 12422
spec 309 168 1421
spec 12423 252 12424
mp 9363 12425 9398
mp 2886 12426 1421
mp 12416 12417 12427
* 620 747
s 12429
* 12430 5
s 11654
= 12431 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
* 618 8033
* 5710 12440
+ 12441 5
* 8034 12442
= 12443 12398
imp 12444 89
all 12445
imp 12446 89
* 356 6472
* 1320 12448
+ 12449 1
spec 12437 12450 1421
* 6473 12450
* 7097 12449
s 12453
= 12452 12454
spec 12445 12449 1421
= 12443 1
* 6473 12449
+ 12458 12406
* 8034 12441
+ 12460 12397
= 12461 1
+ 12458 12409
* 8033 8033
* 8033 12464
s 12465
+ 12460 12466
= 12467 1
* 570 12449
s 12469
+ 12458 12470
* 7035 12441
s 12472
+ 12460 12473
= 12474 1
+ 6473 570
* 12476 12449
s 12477
+ 8034 7035
* 12479 12441
s 12480
* 1 12441
s 12482
= 12481 12483
= 1 7126
= 7126 1
+ 356 168
* 12487 569
s 12488
+ 618 356
* 12490 576
s 12491
= 12492 1
+ 6472 570
s 12494
= 1 12479
+ 8034 1
+ 8033 1
s 12498
= 12497 12499
spec 11 6472 1421
spec 12500 570 12501
refl 12476
law 12503
subst 12496 12476 12495 12502 12504
= 12492 193
* 12490 1
+ 628 361
= 12507 12508
+ 620 5
* 12510 1
+ 8634 59
= 12511 12512
all 12513
spec 80 356 1421
spec 12514 168 12515
spec 12509 569 12516
refl 12489
law 12518
subst 12506 12488 12494 12517 12519
subst 12493 12495 12476 12505 12520
s 4139
= 7126 12522
+ 356 17
s 12524
= 1 12490
addS 356 17
law 12527
refl 12487
law 12529
subst 12526 12487 12525 12528 12530
= 620 193
+ 618 112
= 1 12533
refl 12524
law 12535
subst 12534 12524 127 1421 12536
refl 618
law 12538
subst 12532 127 12524 12537 12539
subst 10014 12525 12487 12531 12540
refl 7097
law 12542
subst 12523 618 12487 12541 12543
subst 12486 12489 12476 12521 12544
subst 12485 7097 12476 12545 12543
refl 12478
law 12547
subst 12484 12476 7097 12546 12548
+ 12458 12469
s 12550
+ 12460 12472
s 12552
= 12553 193
= 1 12480
* 12479 1
* 8034 1
* 7035 1
+ 12557 12558
= 12556 12559
+ 12430 5
* 12561 1
* 12430 1
+ 12563 59
= 12562 12564
all 12565
spec 80 6473 1421
spec 12566 570 12567
spec 12560 12449 12568
refl 12477
law 12570
subst 12555 12477 12550 12569 12571
refl 12551
law 12573
subst 12554 12550 12477 12572 12574
addS 12458 12469
law 12576
subst 12475 12551 12478 12575 12577
subst 12475 12478 12454 12549 12578
+ 12460 193
= 12467 12580
= 1 12472
= 12472 1
* 168 1320
* 569 12448
* 12584 12585
* 576 12440
* 1 12587
= 12588 12465
* 356 5710
= 1 12590
= 12590 1
* 168 5
* 356 12593
* 356 17
* 618 12595
= 12596 628
refl 12594
law 12598
subst 12597 12593 569 1421 12599
+ 12119 5781
+ 10473 12601
+ 5 12602
= 1 12596
= 12596 1
+ 5 10473
* 4318 12606
* 4372 10456
= 12608 1
+ 12606 12601
+ 10456 1
+ 17 11816
= 12611 12612
spec 9752 10473 9753
spec 12613 12601 12614
* 51 12606
* 112 12606
+ 12616 12617
* 51 10456
* 127 10456
+ 12619 12620
= 12621 1
+ 12606 12617
+ 10456 12620
= 12624 12611
= 12620 1
+ 5781 12119
spec 5789 12119 5790
* 112 10473
+ 148 12629
* 127 10451
+ 146 12631
= 12632 1
+ 5781 12629
+ 5786 12631
= 12635 5787
= 12631 1
* 5 406
* 17 3978
= 12639 70
refl 12638
law 12641
subst 12640 406 10451 10835 12642
* 5781 17
* 5786 1
* 17 1944
= 12645 12646
spec 11852 112 11853
spec 12647 17 12648
* 148 17
* 146 112
= 12651 1036
refl 12650
law 12653
subst 12652 148 5781 5794 12654
= 1 12651
* 146 1
* 127 70
= 12657 12658
spec 4265 5 4266
spec 12659 17 12660
subst 12656 12650 12629 12661 12654
subst 12637 12650 12644 12655 12662
subst 12637 12644 12638 12649 12663
subst 12637 12638 12119 12643 12664
refl 12634
law 12666
subst 12636 12629 12119 12665 12667
+ 1 12631
= 12632 12669
refl 12630
law 12671
subst 12670 148 5781 5794 12672
subst 12633 12634 12627 12668 12673
* 127 25
+ 146 1944
= 12675 12676
* 252 8
+ 4261 2835
= 12678 12679
all 12680
spec 74 112 1421
spec 12681 5 12682
spec 12677 10473 12683
subst 12626 12630 12627 12674 12684
subst 12626 12627 12601 12628 12685
refl 12623
law 12687
subst 12625 12617 12601 12686 12688
+ 1 12620
= 12621 12690
= 12619 1
* 51 10473
+ 218 12693
+ 2611 11207
= 12695 1
+ 5 12693
+ 17 11207
= 12698 25
spec 56 10473 1421
refl 12697
law 12701
subst 12699 12693 10473 12700 12702
+ 1 11207
= 12695 12704
refl 12694
law 12706
subst 12705 218 5 2669 12707
subst 12696 12697 12606 12703 12708
spec 11227 10473 11233
subst 12692 12694 12606 12709 12710
refl 12618
law 12712
subst 12691 12616 12606 12711 12713
subst 12622 12623 12610 12689 12714
spec 5951 12606 5957
subst 12609 12618 12610 12715 12716
subst 12609 12610 12603 12615 12717
* 4318 12593
* 4372 12595
= 12720 5949
= 12595 1
* 4316 5
* 4318 17
= 12724 1
+ 218 69
+ 2611 406
= 12727 1
+ 5 69
+ 17 406
= 12730 25
refl 12729
law 12732
subst 12731 69 10473 12020 12733
= 12727 12144
refl 12726
law 12736
subst 12735 218 5 2669 12737
subst 12728 12729 12606 12734 12738
= 11307 11310
spec 5955 17 5956
spec 12740 5 12741
subst 12725 12726 12606 12739 12742
= 12595 5960
refl 12593
law 12745
subst 12744 168 4316 4362 12746
subst 12722 12723 12606 12743 12747
refl 12719
law 12749
subst 12721 12593 12606 12748 12750
* 1 12595
= 12596 12752
subst 12753 356 4318 5983 12599
subst 12605 12719 12607 12751 12754
subst 12605 12607 12603 12718 12755
subst 12604 12594 12603 12756 12599
* 4316 5928
+ 17 5786
* 4318 12759
= 12760 1
+ 10473 12119
+ 5928 12762
+ 10451 12218
+ 12759 12764
= 12765 1
+ 5781 12762
+ 5 12767
+ 5786 12764
+ 17 12769
= 12770 25
= 12769 1
+ 10473 12627
+ 5786 12218
+ 10451 12774
= 12775 11816
refl 12773
law 12777
subst 12776 12627 12601 12628 12778
+ 5786 11816
+ 10451 5787
= 12780 12781
+ 854 8
+ 854 1
+ 5 12784
= 12783 12785
all 12786
spec 34 5781 1421
spec 12787 10473 12788
spec 12782 12119 12789
subst 12772 12773 12602 12779 12790
refl 12768
law 12792
subst 12771 12767 12602 12791 12793
+ 12759 1
+ 17 5787
= 12795 12796
spec 9752 5781 9753
spec 12797 12762 12798
subst 12766 12768 12603 12794 12799
* 51 5928
* 17 5928
+ 12801 12802
* 51 12759
* 112 12759
+ 12804 12805
= 12806 1
+ 5928 12802
+ 12759 12805
= 12809 12795
= 12805 1
+ 69 12254
* 112 5786
+ 406 12813
= 12814 1
+ 10473 12254
+ 10451 12813
= 12817 11816
= 12813 1
* 10473 112
spec 11890 112 11891
* 406 127
= 12822 4250
refl 12264
law 12824
subst 12823 69 10473 12020 12825
= 1 12822
spec 12162 112 12163
subst 12827 12264 12254 12828 12825
subst 12819 12264 12820 12826 12829
subst 12819 12820 12119 12821 12830
refl 12816
law 12832
subst 12818 12254 12119 12831 12833
+ 1 12813
= 12814 12835
refl 12812
law 12837
subst 12836 69 10473 12020 12838
subst 12815 12816 12762 12834 12839
* 112 25
+ 406 311
= 12841 12842
spec 10665 5 10666
spec 12843 5781 12844
subst 12811 12812 12762 12840 12845
refl 12808
law 12847
subst 12810 12802 12762 12846 12848
+ 1 12805
= 12806 12850
= 12804 1
+ 218 11926
* 51 5786
+ 2611 12854
= 12855 1
+ 5 11926
+ 17 12854
= 12858 25
spec 56 5781 1421
refl 12857
law 12861
subst 12859 11926 5781 12860 12862
+ 1 12854
= 12855 12864
refl 12853
law 12866
subst 12865 218 5 2669 12867
subst 12856 12857 5928 12863 12868
spec 11227 5781 11233
subst 12852 12853 5928 12869 12870
refl 12803
law 12872
subst 12851 12801 5928 12871 12873
subst 12807 12808 12763 12849 12874
spec 12740 5928 12741
subst 12761 12803 12763 12875 12876
subst 12761 12763 12603 12800 12877
* 4316 1320
* 4318 5710
= 12880 11307
refl 12879
law 12882
subst 12881 1320 5928 5987 12883
* 1 5710
= 12590 12885
refl 12584
law 12887
subst 12886 168 4316 4362 12888
subst 12592 12879 12758 12884 12889
subst 12592 12758 12603 12878 12890
subst 12592 12603 12594 12757 12891
subst 12592 12594 6472 12600 12892
subst 12591 12584 6472 12893 12888
* 8033 1
= 12895 12465
= 1 12587
= 12587 1
* 569 356
* 12899 6472
* 576 618
* 12901 8033
* 1 8033
= 12902 12903
* 576 1
= 12905 4139
spec 66 569 1421
spec 12906 356 12907
refl 12900
law 12909
subst 12904 12899 6472 12908 12910
= 1 12902
* 12901 1
* 576 628
= 12913 12914
* 747 5
* 12916 1
* 747 59
= 12917 12918
all 12919
spec 86 569 1421
spec 12920 356 12921
spec 12915 6472 12922
subst 12912 12900 12585 12923 12910
subst 12898 12900 12407 12911 12924
refl 12585
law 12926
subst 12897 12585 12407 12925 12927
refl 12408
law 12929
subst 12896 12407 12585 12928 12930
subst 12589 6472 12584 12894 12931
* 5710 1
* 7035 12933
* 12590 12905
= 12934 12935
* 7081 59
* 747 1
* 625 12938
= 12937 12939
all 12940
* 5133 59
* 1009 70
= 12942 12943
all 12944
all 12945
spec 412 168 1421
spec 12946 569 12947
spec 12941 1320 12948
spec 12936 12448 12949
subst 12583 12586 12408 12932 12950
refl 12469
law 12952
subst 12582 12469 12408 12951 12953
refl 12463
law 12955
subst 12581 12408 12469 12954 12956
subst 12468 12471 12454 12579 12957
+ 12460 1
= 12461 12959
refl 12459
law 12961
subst 12960 12406 12409 1421 12962
subst 12462 12463 12454 12958 12963
+ 12441 1
* 8034 12965
+ 12460 12557
= 12966 12967
* 12430 8
+ 12431 12563
= 12969 12970
all 12971
spec 74 6473 1421
spec 12972 12449 12973
spec 12968 1 12974
subst 12457 12459 12454 12964 12975
mp 12455 12456 12976
intro 12977
mp 12447 12451 12978
intro 12979
mp 12439 1421 12980
intro 12981
gen 12982
mp 12412 12428 12983
intro 12984
dne 12985
mp 12405 1421 12986
intro 12987
gen 12988
mp 12322 12396 12989
intro 12990
dne 12991
mp 12319 1421 12992
intro 12993
gen 12994
mp 435 1421 12995
intro 12996
dne 12997
intro 12998
intro 12999
intro 13000
intro 13001
gen 13002
gen 13003
gen 13004
gen 13005
mp 458 12309 13006
intro 13007
* 3978 69
= 13009 1
* 112 83
* 112 69
* 127 13012
= 13013 1
* 112 10764
* 146 148
= 1 13016
spec 12659 70 12660
refl 408
law 13019
subst 13017 408 13015 13018 13020
= 13013 1944
= 13012 1
* 17 148
= 1 13024
= 13024 1
= 13024 70
refl 10764
law 13028
subst 13027 70 5960 11876 13029
subst 13026 12252 12115 12273 13030
subst 13025 10764 12115 13031 13029
* 17 64
= 12629 1
* 1 69
= 12638 59
refl 13035
law 13037
subst 13036 69 10473 12020 13038
* 5960 5
spec 11868 5 11869
* 70 5
= 12650 5960
refl 13042
law 13044
subst 13043 70 5960 11876 13045
= 1 12650
spec 11851 5 11881
subst 13047 13042 13033 13048 13045
subst 13034 13042 13040 13046 13049
subst 13034 13040 13035 13041 13050
subst 13034 13035 12115 13039 13051
= 13012 311
refl 83
law 13054
subst 13053 59 64 11844 13055
subst 13023 13033 12115 13052 13056
subst 13023 12115 10764 13032 13057
refl 13011
law 13059
subst 13022 83 10764 13058 13060
subst 13014 13015 408 13021 13061
spec 11143 59 11144
subst 13010 13011 408 13062 13063
gen 13064
gen 13065
gen 13066
gen 13067
mp 413 13008 13068
intro 13069
spec 395 1 1421
mp 302 13071 1421
* 168 1
* 17 11752
s 13074
= 13073 13075
imp 13076 89
all 13077
imp 13078 89
s 59
* 6 13080
= 13081 399
spec 13077 13080 1421
s 64
* 193 13084
* 1 1
* 1 13086
s 13087
= 13085 13088
subst 1577 5 193 1421 1579
* 6 5
s 13091
* 6714 13092
= 13093 1
+ 13086 13087
+ 13086 13095
+ 13086 13096
+ 1 13097
+ 1 13098
+ 1 13099
+ 51 13100
+ 51 13101
* 193 193
* 193 13103
s 13104
* 6 6
* 6 13106
s 13107
= 1 13108
= 13108 1
+ 13101 51
+ 397 398
+ 397 13112
+ 397 13113
+ 5 13114
+ 5 13115
+ 5 13116
+ 51 13117
+ 13118 51
= 13119 1
+ 13100 51
+ 51 13121
+ 13117 51
+ 51 13123
= 13124 289
= 13123 1
+ 51 13099
+ 1 13127
spec 11263 13099 11265
+ 13099 51
+ 1 13130
+ 13116 51
+ 5 13132
= 13133 8
= 13132 1
+ 51 13098
+ 1 13136
spec 11263 13098 11265
+ 13098 51
+ 1 13139
+ 13115 51
+ 5 13141
= 13142 8
= 13141 1
+ 51 13097
+ 1 13145
spec 11263 13097 11265
+ 13097 51
+ 1 13148
+ 13114 51
+ 5 13150
= 13151 8
= 13150 1
+ 51 13096
+ 13086 13154
+ 397 289
+ 397 1
+ 51 13157
= 13156 13158
+ 11752 8
+ 11752 1
+ 5 13161
= 13160 13162
all 13163
spec 34 13086 1421
spec 13164 51 13165
spec 13159 13096 13166
+ 13096 51
+ 13086 13168
+ 13113 51
+ 397 13170
= 13171 13157
= 13170 1
+ 51 13095
+ 13086 13174
spec 13159 13095 13166
+ 13095 51
+ 13086 13177
+ 13112 51
+ 397 13179
= 13180 13157
= 13179 1
+ 51 13087
+ 13086 13183
spec 13159 13087 13166
+ 13087 51
+ 13086 13186
+ 398 51
+ 397 13188
= 13189 13157
+ 398 1
+ 1 398
= 13191 13192
spec 15 13087 1421
spec 13193 51 13194
refl 13187
law 13196
subst 13190 13186 13183 13195 13197
+ 13112 1
+ 397 13191
= 13199 13200
+ 11752 5
+ 13202 1
= 13203 13160
all 13204
spec 23 13086 1421
spec 13205 13087 13206
spec 13201 51 13207
subst 13182 13187 13184 13198 13208
subst 13182 13184 13174 13185 13209
refl 13178
law 13211
subst 13181 13177 13174 13210 13212
+ 13113 1
+ 397 13199
= 13214 13215
spec 13205 13095 13206
spec 13216 51 13217
subst 13173 13178 13175 13213 13218
subst 13173 13175 13154 13176 13219
refl 13169
law 13221
subst 13172 13168 13154 13220 13222
+ 13114 1
+ 397 13214
= 13224 13225
spec 13205 13096 13206
spec 13226 51 13227
subst 13153 13169 13155 13223 13228
subst 13153 13155 13145 13167 13229
refl 13149
law 13231
subst 13152 13148 13145 13230 13232
+ 13115 1
+ 5 13224
= 13234 13235
spec 22 13097 9795
spec 13236 51 13237
subst 13144 13149 13146 13233 13238
subst 13144 13146 13136 13147 13239
refl 13140
law 13241
subst 13143 13139 13136 13240 13242
+ 13116 1
+ 5 13234
= 13244 13245
spec 22 13098 9795
spec 13246 51 13247
subst 13135 13140 13137 13243 13248
subst 13135 13137 13127 13138 13249
refl 13131
law 13251
subst 13134 13130 13127 13250 13252
+ 13117 1
+ 5 13244
= 13254 13255
spec 22 13099 9795
spec 13256 51 13257
subst 13126 13131 13128 13253 13258
subst 13126 13128 13101 13129 13259
refl 13122
law 13261
subst 13125 13121 13101 13260 13262
+ 13118 1
+ 51 13254
= 13264 13265
spec 11799 13100 11800
spec 13266 51 13267
subst 13120 13122 13102 13263 13268
s 13101
= 1 13119
+ 13101 0
s 13272
+ 13118 0
s 13274
= 13275 193
add0 13101
law 13277
refl 13273
law 13279
subst 13276 13272 13101 13278 13280
addS 13101 0
law 13282
subst 13120 13273 13270 13281 13283
refl 13111
law 13285
subst 13271 13111 13270 13284 13286
= 13108 193
= 13107 1
+ 1 13086
+ 1 13290
+ 51 13291
* 289 13292
+ 5 397
+ 5 13294
+ 51 13295
* 2642 13296
= 13297 1
+ 1 13096
+ 13292 13299
+ 5 13113
+ 13296 13301
= 13302 1
+ 13291 13299
+ 51 13304
+ 13295 13301
+ 51 13306
= 13307 289
= 13306 1
+ 13290 13299
+ 1 13310
+ 13294 13301
+ 5 13312
= 13313 8
= 13312 1
+ 13086 13299
+ 1 13316
+ 397 13301
+ 5 13318
= 13319 8
+ 397 8
+ 5 13157
= 13321 13322
spec 13164 1 13165
spec 13323 13096 13324
refl 13317
law 13326
subst 13320 13316 13098 13325 13327
+ 13294 1
= 13329 13322
spec 22 13086 9795
spec 13330 13299 13331
subst 13315 13317 13099 13328 13332
refl 13311
law 13334
subst 13314 13310 13099 13333 13335
+ 13295 1
+ 5 13329
= 13337 13338
spec 22 13290 9795
spec 13339 13299 13340
subst 13309 13311 13100 13336 13341
refl 13305
law 13343
subst 13308 13304 13100 13342 13344
+ 13296 1
+ 51 13337
= 13346 13347
spec 11799 13291 11800
spec 13348 13299 13349
subst 13303 13305 13101 13345 13350
* 51 13292
* 1 13292
+ 13352 13353
* 51 13296
* 5 13296
+ 13355 13356
= 13357 1
+ 13292 13353
+ 13296 13356
= 13360 13346
= 13356 1
* 1 13291
+ 52 13363
* 5 13295
+ 1301 13365
= 13366 1
+ 1 13363
+ 5 13365
= 13369 8
= 13365 1
* 1 13290
+ 13086 13372
* 5 13294
+ 397 13374
= 13375 13157
* 5 8
+ 397 59
= 13377 13378
spec 73 1 9898
spec 13379 13086 13380
refl 13373
law 13382
subst 13376 13372 13095 13381 13383
spec 13379 13290 13380
subst 13371 13373 13096 13384 13385
refl 13368
law 13387
subst 13370 13363 13096 13386 13388
+ 1 13365
= 13366 13390
refl 13364
law 13392
subst 13391 52 1 9906 13393
subst 13367 13368 13299 13389 13394
spec 9913 13291 9914
subst 13362 13364 13299 13395 13396
refl 13359
law 13398
subst 13361 13353 13299 13397 13399
+ 1 13356
= 13357 13401
= 13355 1
* 51 13291
+ 2467 13404
* 51 13295
+ 2467 13406
= 13407 1
+ 51 13404
+ 51 13406
= 13410 289
= 13406 1
* 51 13290
+ 55 13413
* 51 13294
+ 218 13415
= 13416 1
+ 1 13413
+ 5 13415
= 13419 8
= 13415 1
* 51 13086
+ 55 13422
* 51 397
+ 218 13424
= 13425 1
+ 1 13422
+ 5 13424
= 13428 8
spec 56 13086 1421
refl 13427
law 13431
subst 13429 13422 13086 13430 13432
+ 1 13424
= 13425 13434
refl 13423
law 13436
subst 13435 55 1 2546 13437
subst 13426 13427 13290 13433 13438
spec 11231 1 11232
spec 11230 13086 13440
subst 13421 13423 13290 13439 13441
refl 13418
law 13443
subst 13420 13413 13290 13442 13444
+ 1 13415
= 13416 13446
refl 13414
law 13448
subst 13447 55 1 2546 13449
subst 13417 13418 13291 13445 13450
spec 11230 13290 13440
subst 13412 13414 13291 13451 13452
refl 13409
law 13454
subst 13411 13404 13291 13453 13455
+ 1 13406
= 13407 13457
refl 13405
law 13459
subst 13458 2467 51 2468 13460
subst 13408 13409 13292 13456 13461
spec 11944 13291 11945
subst 13403 13405 13292 13462 13463
refl 13354
law 13465
subst 13402 13352 13292 13464 13466
subst 13358 13359 13300 13400 13467
spec 5955 1 5956
spec 5954 13292 13469
subst 13298 13354 13300 13468 13470
subst 13298 13300 13101 13351 13471
* 289 13103
* 2642 13106
= 13474 5952
= 13106 1
* 289 289
* 2642 2642
= 13478 1
+ 289 13290
spec 11798 13290 12363
* 1 289
+ 11942 13482
* 51 2642
* 5 2642
+ 13484 13485
= 13486 1
+ 289 13482
+ 2642 13485
= 13489 11797
= 13485 1
+ 52 13086
+ 1301 397
+ 1 397
= 13493 13494
refl 13492
law 13496
subst 13495 52 1 9906 13497
spec 9913 1 9914
subst 13491 13492 13290 13498 13499
refl 13488
law 13501
subst 13490 13482 13290 13500 13502
+ 1 13485
= 13486 13504
= 13484 1
+ 2467 218
= 13507 1
+ 51 55
+ 51 218
= 13510 289
refl 13509
law 13512
subst 13511 55 1 2546 13513
+ 1 218
= 13507 13515
refl 11943
law 13517
subst 13516 2467 51 2468 13518
subst 13508 13509 289 13514 13519
spec 11944 1 11945
subst 13506 11943 289 13520 13521
refl 13483
law 13523
subst 13505 11942 289 13522 13524
subst 13487 13488 13480 13503 13525
spec 5954 289 13469
subst 13479 13483 13480 13526 13527
subst 13479 13480 13292 13481 13528
* 289 193
* 2642 6
= 13531 5952
refl 13530
law 13533
subst 13532 193 289 12385 13534
* 1 6
= 13106 13536
refl 13103
law 13538
subst 13537 193 289 12385 13539
subst 13476 13530 13477 13535 13540
subst 13476 13477 13292 13529 13541
refl 13473
law 13543
subst 13475 13103 13292 13542 13544
* 1 13106
= 13107 13546
refl 13104
law 13548
subst 13547 193 289 12385 13549
subst 13289 13473 13293 13545 13550
subst 13289 13293 13101 13472 13551
refl 13105
law 13553
subst 13288 13104 13101 13552 13554
subst 13110 13270 13111 13287 13555
subst 13110 13111 13102 13269 13556
subst 13109 13105 13102 13557 13554
+ 51 289
+ 51 13290
* 13559 13560
+ 51 2642
+ 51 13294
* 13562 13563
= 13564 1
+ 1 13299
+ 51 13566
+ 13560 13567
+ 5 13301
+ 51 13569
+ 13563 13570
= 13571 1
+ 13290 13567
+ 51 13573
+ 13294 13570
+ 51 13575
= 13576 289
= 13575 1
+ 13086 13567
+ 1 13579
+ 397 13570
+ 5 13581
= 13582 8
= 13581 1
+ 13086 13566
+ 51 13585
+ 397 13569
+ 51 13587
= 13588 289
= 13587 1
spec 13323 13299 13324
subst 13590 13317 13099 13328 13591
refl 13586
law 13593
subst 13589 13585 13099 13592 13594
spec 13159 13566 13166
subst 13584 13586 13127 13595 13596
refl 13580
law 13598
subst 13583 13579 13127 13597 13599
spec 13330 13567 13331
subst 13578 13580 13128 13600 13601
subst 13578 13128 13101 13129 13602
refl 13574
law 13604
subst 13577 13573 13101 13603 13605
+ 13563 1
+ 51 13329
= 13607 13608
spec 11799 13290 11800
spec 13609 13567 13610
subst 13572 13574 13102 13606 13611
* 51 13560
* 289 13560
+ 13613 13614
* 51 13563
* 2642 13563
+ 13616 13617
= 13618 1
+ 13560 13614
+ 13563 13617
= 13621 13607
= 13617 1
+ 1 13095
+ 13560 13624
+ 5 13112
+ 13563 13626
= 13627 1
+ 13290 13624
+ 51 13629
+ 13294 13626
+ 51 13631
= 13632 289
= 13631 1
+ 13086 13624
+ 1 13635
+ 397 13626
+ 5 13637
= 13638 8
spec 13323 13095 13324
refl 13636
law 13641
subst 13639 13635 13299 13640 13642
spec 13330 13624 13331
subst 13634 13636 13566 13643 13644
refl 13630
law 13646
subst 13633 13629 13566 13645 13647
spec 13609 13624 13610
subst 13628 13630 13567 13648 13649
* 1 13560
+ 13613 13651
* 5 13563
+ 13616 13653
= 13654 1
+ 13560 13651
+ 13563 13653
= 13657 13607
= 13653 1
+ 52 13372
+ 1301 13374
= 13661 1
+ 1 13372
+ 5 13374
= 13664 8
refl 13663
law 13666
subst 13665 13372 13095 13381 13667
+ 1 13374
= 13661 13669
refl 13660
law 13671
subst 13670 52 1 9906 13672
subst 13662 13663 13624 13668 13673
spec 9913 13290 9914
subst 13659 13660 13624 13674 13675
refl 13656
law 13677
subst 13658 13651 13624 13676 13678
+ 1 13653
= 13654 13680
= 13616 1
+ 2467 13413
+ 2467 13415
= 13684 1
+ 51 13413
+ 51 13415
= 13687 289
refl 13686
law 13689
subst 13688 13413 13290 13442 13690
= 13684 13446
refl 13683
law 13693
subst 13692 2467 51 2468 13694
subst 13685 13686 13560 13691 13695
spec 11944 13290 11945
subst 13682 13683 13560 13696 13697
refl 13652
law 13699
subst 13681 13613 13560 13698 13700
subst 13655 13656 13625 13679 13701
spec 5954 13560 13469
subst 13623 13652 13625 13702 13703
subst 13623 13625 13567 13650 13704
refl 13620
law 13706
subst 13622 13614 13567 13705 13707
+ 1 13617
= 13618 13709
refl 13615
law 13711
subst 13710 13613 13560 13698 13712
subst 13619 13620 13568 13708 13713
* 13562 1
+ 55 5952
= 13715 13716
spec 5955 289 5956
spec 13717 13560 13718
subst 13565 13615 13568 13714 13719
subst 13565 13568 13102 13612 13720
* 193 1
s 13722
* 13559 13723
* 13562 13092
= 13725 13715
= 13092 1
+ 13290 51
+ 13294 51
= 13729 1
+ 51 13086
+ 1 13731
spec 11263 13086 11265
+ 13086 51
+ 1 13734
+ 397 51
+ 5 13736
= 13737 8
= 13157 13494
spec 15 13086 1421
spec 13739 51 13740
refl 13735
law 13742
subst 13738 13734 13731 13741 13743
spec 13330 51 13331
subst 13730 13735 13732 13744 13745
subst 13730 13732 13560 13733 13746
s 13290
= 1 13729
+ 13290 0
s 13750
+ 13294 0
s 13752
= 13753 193
add0 13290
law 13755
refl 13751
law 13757
subst 13754 13750 13290 13756 13758
addS 13290 0
law 13760
subst 13730 13751 13748 13759 13761
refl 13728
law 13763
subst 13749 13728 13748 13762 13764
= 13092 193
= 13091 1
* 289 1
* 2642 5
= 13769 1
+ 55 13086
+ 218 397
= 13772 13494
refl 13771
law 13774
subst 13773 55 1 2546 13775
spec 5954 1 13469
subst 13770 13771 13290 13776 13777
= 13091 64
refl 13722
law 13780
subst 13779 193 289 12385 13781
subst 13767 13768 13290 13778 13782
refl 13723
law 13784
subst 13766 13722 13290 13783 13785
subst 13727 13748 13728 13765 13786
subst 13727 13728 13560 13747 13787
refl 13724
law 13789
subst 13726 13723 13560 13788 13790
* 1 13092
= 13093 13792
s 193
= 6714 1
+ 289 51
+ 2642 51
= 13797 1
+ 51 5792
+ 51 2645
= 13800 289
refl 13799
law 13802
subst 13801 5792 289 12368 13803
spec 11798 51 12363
subst 13798 13799 13559 13804 13805
s 289
= 1 13797
+ 289 0
s 13809
+ 2642 0
s 13811
= 13812 193
add0 289
law 13814
refl 13810
law 13816
subst 13813 13809 289 13815 13817
addS 289 0
law 13819
subst 13798 13810 13807 13818 13820
refl 13796
law 13822
subst 13808 13796 13807 13821 13823
= 6714 193
refl 13794
law 13826
subst 13825 193 289 12385 13827
subst 13795 13807 13796 13824 13828
subst 13795 13796 13559 13806 13829
* 13794 13723
refl 13831
law 13832
subst 13793 13794 13559 13830 13833
subst 13094 13724 13561 13791 13834
subst 13094 13561 13102 13721 13835
subst 13094 13102 13105 13558 13836
subst 13089 193 5 13090 13837
mp 13082 13083 13838
intro 13839
mp 13079 1421 13840
intro 13841
gen 13842
mp 196 13072 13843
intro 13844
dne 13845
intro 13846
gen 13847
mp 405 13070 13848
intro 13849
spec 198 1 1421
mp 302 3374 1421
mp 1905 13852 3381
intro 13853
mp 192 13851 13854
intro 13855
gen 13856
mp 396 13850 13857
intro 13858
imp 383 89
all 13860
= 8427 17
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 673 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
* 193 5
spec 373 13872 1421
spec 13871 17 13873
imp 681 89
all 13875
imp 13876 89
spec 13875 1 1421
imp 8434 681
* 438 1
+ 13880 5
= 13881 569
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 6202 13886
imp 13887 89
imp 13888 6211
all 13889
= 376 576
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 242 13895
imp 13896 89
= 576 244
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 242 13902
imp 13903 89
imp 13897 13904
all 13905
all 13906
spec 387 112 1421
spec 13907 17 13908
spec 13890 5 13909
spec 13879 1 13910
mp 383 13911 1421
mp 251 13878 13912
intro 13913
mp 13877 1421 13914
intro 13915
gen 13916
mp 13861 13874 13917
intro 13918
dne 13919
gen 13920
gen 13921
gen 13922
mp 394 13859 13923
intro 13924
mp 382 1421 8573
intro 13926
dne 13927
mp 242 1421 13928
mp 380 1421 1421
intro 13930
intro 13931
mp 382 1421 13932
intro 13933
dne 13934
spec 521 1 1421
= 252 1
= 1 8586
subst 13938 376 127 1421 8597
subst 13937 376 244 8598 13939
mp 245 13936 13940
intro 13941
mp 523 1421 13942
intro 13943
gen 13944
mp 379 13935 13945
intro 13946
dne 13947
mp 248 13929 13948
intro 13949
intro 13950
gen 13951
gen 13952
gen 13953
gen 13954
mp 388 13925 13955
intro 13956
= 362 168
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
imp 360 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 372 13967
all 13968
= 7 168
imp 13970 89
all 13971
imp 13972 89
+ 13073 5
= 13974 0
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13973 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
ind 372
+ 58 0
= 13986 0
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 293 13991
imp 13992 89
spec 13982 0 1421
mp 293 1421 12324
* 193 0
+ 13996 0
= 13997 0
spec 13988 0 1421
* 6 0
+ 14000 0
= 14001 1
mul0 193
law 14003
add0 13996
law 14005
subst 14002 13996 0 14004 14006
mp 13998 13999 14007
intro 14008
mp 13990 13995 14009
intro 14010
mp 13993 13994 14011
intro 14012
mp 13984 13985 14013
+ 628 5
= 14015 356
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 11426 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
mp 366 1421 1421
intro 14026
intro 14027
mp 368 1421 14028
intro 14029
dne 14030
+ 8634 5
= 14032 618
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 11513 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
= 6 356
imp 14043 89
= 6411 618
imp 14045 89
all 14046
imp 14047 89
+ 628 168
= 14049 356
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14048 14054
imp 14055 89
spec 14040 6 1421
imp 2638 89
= 6416 5
imp 14059 89
all 14060
imp 14061 89
imp 14058 14062
imp 1683 14063
spec 210 6 1421
spec 14064 356 14065
mp 7765 14066 1421
mp 14044 14067 1421
mp 14048 1421 14068
+ 361 6
= 14070 168
spec 14051 1 1421
+ 625 168
= 14073 1
s 362
s 8619
= 14076 193
refl 14075
law 14078
subst 14077 362 17 1421 14079
addS 361 5
law 14081
subst 14074 14075 168 14080 14082
mp 14071 14072 14083
intro 14084
mp 14053 14069 14085
intro 14086
mp 14056 14057 14087
intro 14088
mp 14042 1421 14089
intro 14090
+ 628 0
= 14092 356
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 9367 14097
imp 14098 89
spec 14040 0 1421
spec 293 112 1421
mp 9367 1421 14101
* 356 193
+ 14103 0
= 14104 168
spec 14094 193 1421
+ 9052 0
= 14107 1
+ 361 356
= 8898 1
+ 64 1
+ 64 168
= 14111 14112
= 1 618
= 1 168
refl 6
law 14116
subst 14115 6 356 1421 14117
refl 356
law 14119
subst 14114 356 6 14118 14120
+ 58 6
refl 14122
law 14123
subst 14113 6 356 14121 14124
subst 14110 14070 168 14083 14125
mulS 356 1
law 14127
add0 14103
law 14129
subst 14108 14103 14109 14128 14130
subst 14108 14109 168 14126 14131
mp 14105 14106 14132
intro 14133
mp 14096 14102 14134
intro 14135
mp 14099 14100 14136
intro 14137
mp 14042 1421 14138
intro 14139
mp 14044 14091 14140
intro 14141
dne 14142
mp 14042 1421 14143
intro 14144
gen 14145
mp 365 14031 14146
intro 14147
dne 14148
intro 14149
mp 368 1421 8789
intro 14151
dne 14152
mp 360 14150 14153
mp 14025 1421 14154
intro 14155
gen 14156
mp 371 1421 14157
intro 14158
dne 14159
intro 14160
gen 14161
mp 13969 14014 14162
gen 14163
mp 374 13957 14164
intro 14165
= 8 356
imp 14167 89
all 14168
imp 14169 89
imp 14170 341
imp 302 14171
all 14172
imp 14173 345
imp 14174 89
imp 14175 89
imp 302 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 353 14181
all 14182
= 8 0
imp 14184 89
all 14185
imp 14186 89
imp 14187 341
imp 302 14188
all 14189
imp 14190 200
imp 14191 89
imp 14192 89
imp 302 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
ind 353
= 59 168
imp 14200 89
all 14201
imp 14202 89
imp 14187 14203
imp 302 14204
all 14205
imp 102 89
imp 14206 14207
imp 14208 89
imp 14209 89
imp 293 14210
imp 14211 89
spec 14196 193 1421
= 289 0
imp 14214 89
all 14215
imp 14216 89
spec 181 0 1421
spec 2815 1 2816
spec 2814 0 14219
mp 302 14220 1421
mp 14187 14221 1421
mp 14217 14218 14222
intro 14223
dne 14224
intro 14225
intro 14226
gen 14227
mp 14206 1421 14228
mp 102 14229 8409
intro 14230
mp 14209 13995 14231
intro 14232
mp 14212 14213 14233
intro 14234
mp 14198 14199 14235
= 8 618
imp 14237 89
all 14238
imp 14239 89
imp 14240 341
imp 302 14241
all 14242
imp 692 89
imp 14243 14244
imp 14245 89
imp 14246 89
imp 302 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
* 5 168
= 289 14253
imp 14254 89
all 14255
imp 14256 89
* 17 356
= 59 14258
imp 14259 89
all 14260
imp 14261 89
imp 14170 14262
imp 302 14263
all 14264
= 113 14253
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 14265 14270
imp 14271 89
imp 14272 89
imp 14257 14273
imp 14274 89
spec 14250 13536 1421
= 289 168
imp 14277 89
all 14278
imp 14279 89
spec 308 6 5096
mp 302 14281 1421
spec 293 5 1421
mp 14280 14282 14283
mp 14257 1421 14284
imp 14115 89
= 70 112
imp 14287 89
all 14288
imp 14289 89
= 70 148
imp 14291 89
all 14292
imp 14293 89
imp 14290 14294
spec 322 1 1421
spec 321 5 14296
spec 14295 168 14297
imp 421 473
imp 302 14299
spec 14300 1 1421
mp 302 14301 1421
spec 324 17 11635
spec 209 168 9143
mp 14170 14304 1421
mp 14286 14305 1421
mp 360 14303 14306
mp 337 14302 14307
mp 341 14298 14308
mp 14262 1421 14309
intro 14310
= 64 14253
spec 14260 5 1421
= 5960 14258
subst 1400 1 168 1421 1585
* 1 356
= 361 14316
spec 66 168 1421
spec 14317 5 14318
subst 14314 168 1 14315 14319
mp 14312 14313 14320
intro 14321
mp 14262 1421 14322
intro 14323
mp 14286 14311 14324
intro 14325
dne 14326
intro 14327
intro 14328
gen 14329
mp 14265 1421 14330
= 8 14253
imp 14332 89
all 14333
imp 14334 89
spec 5004 1 5005
spec 9308 13536 14336
mp 121 14337 1421
spec 332 1 1421
spec 331 6 14339
mp 14280 14340 14283
mp 14335 14338 14341
mp 14269 14331 14342
intro 14343
mp 14272 14285 14344
intro 14345
mp 14275 14276 14346
intro 14347
intro 14348
mp 121 1421 1421
intro 14350
intro 14351
mp 346 1421 14352
intro 14353
dne 14354
mp 121 14349 14355
intro 14356
mp 344 1421 1421
intro 14358
intro 14359
mp 346 1421 14360
intro 14361
dne 14362
mp 344 14357 14363
intro 14364
mp 347 1421 1421
intro 14366
intro 14367
mp 349 1421 14368
intro 14369
dne 14370
mp 347 14365 14371
intro 14372
mp 349 1421 7727
intro 14374
dne 14375
mp 302 14373 14376
intro 14377
mp 350 14378 1421
mp 14252 1421 14379
intro 14380
gen 14381
mp 352 1421 14382
intro 14383
dne 14384
intro 14385
gen 14386
mp 14183 14236 14387
gen 14388
mp 355 14166 14389
intro 14390
+ 9848 1
= 14392 69
imp 14393 89
all 14394
imp 14395 89
= 25 9848
imp 14397 89
all 14398
imp 14399 89
= 113 2483
imp 14401 89
all 14402
imp 14403 89
+ 2483 1
= 14405 5
imp 14406 89
all 14407
imp 14408 89
imp 14409 121
imp 14404 14410
spec 9309 1301 9310
spec 14411 59 14412
= 5 1301
spec 9150 1301 9151
= 1 9848
refl 1301
law 14417
subst 14416 1301 5 4071 14418
mp 14414 14415 14419
mp 14400 14413 14420
= 14405 148
imp 14422 89
all 14423
imp 14424 89
imp 302 14425
imp 11448 14426
= 147 2716
imp 14428 89
all 14429
imp 14430 89
imp 108 14431
imp 9359 14432
all 14433
= 3238 112
imp 14435 89
all 14436
imp 14437 89
= 2681 148
imp 14439 89
all 14440
imp 14441 89
imp 108 14442
imp 14438 14443
all 14444
all 14445
spec 157 5 1421
spec 14446 5 14447
spec 14434 51 14448
spec 14427 1 14449
mp 2723 14450 2827
mp 302 14451 1421
mp 14396 14421 14452
intro 14453
gen 14454
gen 14455
mp 333 14391 14456
intro 14457
+ 2649 1
= 14459 2645
imp 14460 89
all 14461
imp 14462 89
= 4397 18
imp 14464 89
all 14465
imp 14466 89
imp 14467 9306
all 14468
spec 166 5 1421
spec 14469 1 14470
spec 164 51 14471
= 169 2645
imp 14473 89
all 14474
imp 14475 89
= 14459 168
imp 14477 89
all 14478
imp 14479 89
+ 4348 1
= 14481 356
imp 14482 89
all 14483
imp 14484 89
= 14481 5
imp 14486 89
all 14487
imp 14488 89
imp 1683 14489
imp 14485 14490
+ 4384 1
= 14492 17
imp 14493 89
all 14494
imp 14495 89
= 14492 5
imp 14497 89
all 14498
imp 14499 89
imp 108 14500
imp 14496 14501
all 14502
spec 125 2645 1421
spec 14503 6 14504
spec 14491 5792 14505
= 2645 6
imp 2651 14489
spec 110 2645 1421
spec 14508 6 14509
subst 14115 6 2642 2676 14117
subst 2651 2642 6 14511 2648
mp 14507 14510 14512
mp 14480 14506 14513
= 7 2645
imp 14515 89
all 14516
imp 14517 89
= 722 168
imp 14519 89
all 14520
imp 14521 89
imp 186 1683
imp 14522 14523
spec 2606 193 2608
spec 14524 5792 14525
mp 173 14526 1421
= 193 5792
imp 12366 186
spec 110 193 1421
spec 14529 5792 14530
subst 12369 5792 289 12368 12383
subst 12366 289 5792 14532 12385
mp 14528 14531 14533
mp 14518 14527 14534
mp 14476 14514 14535
mp 14463 14472 14536
intro 14537
gen 14538
gen 14539
mp 326 14458 14540
intro 14541
= 1944 406
imp 14543 89
all 14544
imp 14545 89
* 112 64
= 14547 69
spec 14544 64 1421
* 127 10473
= 14550 1
* 311 5
* 2716 17
= 14553 5960
refl 14552
law 14555
subst 14554 311 17 1421 14556
= 1 14553
spec 4260 5 4267
subst 14558 14552 14547 14559 14556
subst 14551 14552 69 14557 14560
mp 14548 14549 14561
intro 14562
mp 14546 1421 14563
intro 14564
gen 14565
mp 314 1421 14566
intro 14567
dne 14568
intro 14569
gen 14570
gen 14571
gen 14572
mp 323 14542 14573
intro 14574
+ 2467 1
= 14576 69
imp 14577 89
all 14578
imp 14579 89
= 289 2467
imp 14581 89
all 14582
imp 14583 89
= 14576 5
imp 14585 89
all 14586
imp 14587 89
imp 14588 302
imp 14584 14589
spec 2815 2467 2816
spec 14590 59 14591
= 51 2467
imp 1893 302
spec 110 51 1421
spec 14594 2467 14595
= 1 2467
refl 2467
law 14598
subst 14597 2467 51 2468 14599
mp 14593 14596 14600
mp 14584 14592 14601
= 14576 148
imp 14603 89
all 14604
imp 14605 89
imp 302 14606
imp 550 14607
= 9378 2716
imp 14609 89
all 14610
imp 14611 89
imp 108 14612
imp 417 14613
all 14614
spec 9393 5 9394
spec 14615 51 14616
spec 14608 1 14617
mp 298 14618 1421
mp 302 14619 1421
mp 14580 14602 14620
intro 14621
intro 14622
gen 14623
gen 14624
mp 310 14575 14625
intro 14626
imp 97 293
spec 175 0 1421
spec 14628 1 14629
mp 97 14630 5016
gen 14631
mp 294 14627 14632
intro 14633
= 51 225
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 223 14639
imp 14640 89
= 51 244
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 242 14646
imp 14647 89
s 2607
+ 14649 1
= 14650 258
imp 14651 89
all 14652
imp 14653 89
+ 263 2607
= 51 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14654 14660
imp 14661 89
imp 14648 14662
imp 236 14663
all 14664
all 14665
imp 14641 89
imp 14666 14667
imp 14668 89
imp 14669 89
imp 14641 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
spec 285 51 1421
s 2467
= 217 14677
imp 14678 89
all 14679
imp 14680 89
* 1 14677
+ 14682 51
= 51 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14681 14688
imp 14689 89
* 168 51
s 14691
= 7 14692
imp 14693 89
all 14694
imp 14695 89
* 1 14692
+ 14697 5
= 51 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14696 14703
imp 14704 89
+ 5800 1
* 256 51
s 14707
= 14706 14708
imp 14709 89
all 14710
imp 14711 89
* 1 14708
+ 14713 5781
= 51 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14712 14719
imp 14720 89
imp 14705 14721
imp 236 14722
all 14723
all 14724
imp 14690 89
imp 14725 14726
imp 14727 89
imp 14728 89
imp 14690 14729
imp 14730 89
spec 14673 51 1421
+ 216 0
= 14733 14677
spec 14679 0 1421
= 14733 1
+ 51 51
= 1 14677
= 14677 1
= 1 14737
= 14737 1
+ 51 0
s 14742
= 14743 193
add0 51
law 14745
refl 14743
law 14747
subst 14744 14742 51 14746 14748
addS 51 0
law 14750
subst 14741 14743 216 14749 14751
refl 14737
law 14753
subst 14740 14737 216 14752 14754
= 14677 193
refl 14677
law 14757
subst 14756 2467 51 2468 14758
subst 14739 216 14737 14755 14759
subst 14738 14677 14737 14760 14758
+ 14737 0
add0 14737
law 14763
= 14733 12371
refl 14733
law 14766
subst 14765 216 14737 14755 14767
subst 14736 14762 14737 14764 14768
subst 14736 14737 14677 14761 14769
mp 14734 14735 14770
intro 14771
mp 14681 1421 14772
* 0 14677
+ 14774 51
= 51 14775
spec 14685 0 1421
= 1 14775
= 14775 1
+ 0 51
spec 3 51 1421
= 14775 5792
= 14774 1
* 0 14737
spec 49 14737 1421
= 14774 48
refl 14774
law 14787
subst 14786 14677 14737 14760 14788
subst 14783 14784 0 14785 14789
refl 14775
law 14791
subst 14782 14774 0 14790 14792
subst 14779 14780 51 14781 14793
subst 14778 14775 51 14794 14792
mp 14776 14777 14795
intro 14796
mp 14687 14773 14797
intro 14798
mp 14690 1421 14799
mp 14725 1421 7816
mp 14690 14801 14799
intro 14802
mp 14728 14800 14803
intro 14804
mp 14731 14732 14805
intro 14806
mp 14675 14676 14807
intro 14808
gen 14809
mp 288 14634 14810
intro 14811
spec 2606 1 2608
spec 11403 5 14813
spec 6695 1 6696
mp 108 14815 1421
mp 187 14816 1421
mp 186 14814 14817
mp 204 14818 1421
mp 7798 7799 14819
intro 14820
dne 14821
intro 14822
intro 14823
gen 14824
gen 14825
mp 215 14812 14826
intro 14827
mp 192 13851 1421
spec 899 1 1421
+ 618 5
= 14831 1
= 1 133
refl 135
law 14834
subst 14833 135 17 1421 14835
subst 1416 17 135 14836 1994
= 14831 128
+ 51 4344
+ 112 193
+ 127 6
= 1 14841
= 14841 1
+ 127 2642
= 14844 1
+ 51 4396
= 14846 289
spec 5964 1 5965
refl 4375
law 14849
subst 14847 113 4344 14848 14850
+ 127 289
+ 51 128
= 14852 14853
spec 10241 51 10242
spec 14854 1 14855
subst 14845 4375 14839 14851 14856
= 14841 128
refl 14840
law 14859
subst 14858 193 289 12385 14860
subst 14843 4374 14839 14857 14861
subst 14842 14840 14839 14862 14860
+ 4318 1
+ 4372 5
= 14865 1
+ 4372 1
= 14867 14853
spec 11799 112 11800
spec 14868 1 14869
subst 14866 4375 14839 14851 14870
= 14831 13
refl 722
law 14873
subst 14872 356 4318 5983 14874
subst 14832 14864 14839 14871 14875
subst 14832 14839 14840 14863 14876
subst 14838 193 5 13090 14877
subst 14832 135 17 14837 14878
mp 11398 14830 14879
intro 14880
mp 901 1421 14881
intro 14882
gen 14883
mp 196 14829 14884
intro 14885
dne 14886
mp 11401 1421 14887
intro 14888
= 112 113
subst 14890 0 1 3381 4082
subst 1445 25 5 1421 14891
mp 37 1421 14892
intro 14893
dne 14894
mp 11401 1421 14895
intro 14896
mp 192 14889 14897
intro 14898
dne 14899
mp 11401 1421 14900
intro 14901
gen 14902
mp 107 1421 14903
intro 14904
dne 14905
intro 14906
intro 14907
gen 14908
gen 14909
mp 211 14828 14910
intro 14911
= 8 168
imp 14913 89
all 14914
imp 14915 89
imp 894 14916
all 14917
imp 206 14918
all 14919
imp 97 89
imp 14921 14187
all 14922
ind 206
mp 97 1421 5016
intro 14925
dne 14926
intro 14927
gen 14928
mp 14923 14924 14929
= 25 356
imp 14931 89
all 14932
imp 14933 89
spec 175 1 1421
spec 174 17 14935
imp 14244 421
spec 14937 1 1421
= 619 6
imp 14939 89
all 14940
imp 14941 89
imp 692 14942
spec 175 17 1421
spec 14943 1 14944
mp 121 14945 1421
subst 1691 193 5 13090 14946
mp 11401 1421 14947
intro 14948
mp 345 14938 14949
mp 337 14936 14950
subst 14240 193 5 13090 14951
mp 14934 1421 14952
intro 14953
gen 14954
mp 196 14829 14955
intro 14956
dne 14957
mp 14916 1421 14958
intro 14959
spec 97 6 1421
subst 14170 0 1 3381 14961
mp 14916 1421 14962
intro 14963
mp 192 14960 14964
intro 14965
dne 14966
intro 14967
gen 14968
intro 14969
gen 14970
mp 14920 14930 14971
mp 207 14912 14972
intro 14973
= 193 0
imp 14975 89
= 6 193
imp 14977 89
all 14978
imp 14979 89
imp 14976 14980
imp 198 14981
all 14982
= 0 0
imp 14984 89
= 0 193
imp 14986 89
all 14987
imp 14988 89
imp 14985 14989
ind 198
mp 14984 1421 1914
intro 14992
dne 14993
intro 14994
mp 14990 14991 14995
= 193 193
spec 14978 1 1421
refl 193
law 14999
mp 14997 14998 15000
intro 15001
intro 15002
intro 15003
gen 15004
mp 14983 14996 15005
mp 199 14974 15006
intro 15007
mp 186 14814 1421
spec 109 5 1931
subst 1577 5 1 1421 1579
mp 1400 15010 15011
mp 204 15009 15012
mp 7798 7799 15013
intro 15014
intro 15015
gen 15016
gen 15017
mp 190 15008 15018
intro 15019
nz 1
law 15021
+ 5 193
= 15023 2652
+ 1 6
= 15025 12371
= 6 0
imp 15026 15027
+ 1 168
= 15029 13
= 168 5
imp 15030 15031
all 15032
spec 46 193 1421
spec 15033 0 15034
spec 15028 5 15035
+ 17 6
= 15037 1
= 1 2654
refl 2652
law 15040
subst 15039 2652 5 2658 15041
subst 12342 5 2652 15042 1421
+ 17 2642
= 15044 1
+ 17 289
= 15046 12351
spec 10085 51 10086
spec 15047 1 15048
subst 15045 11262 12339 12349 15049
= 15037 25
refl 15023
law 15052
subst 15051 193 289 12385 15053
subst 15038 11261 12339 15050 15054
subst 15038 12339 7 12361 15055
subst 15038 7 2652 15043 15056
mp 15024 15036 15057
mp 14975 15022 15058
mp 89 1421 15059
intro 15060
gen 15061
mp 179 1421 15062
intro 15063
dne 15064
intro 15065
gen 15066
mp 182 15020 15067
intro 15068
spec 14520 1 1421
+ 356 5
= 15071 193
= 1 135
refl 25
law 15074
subst 15073 25 5 1421 15075
subst 1577 5 25 15076 1579
= 15071 1
+ 51 42
s 25
s 135
= 1 15081
= 15081 1
+ 42 51
+ 5 112
+ 15085 51
= 15086 1
+ 1 4316
spec 11263 17 11265
+ 1 2649
+ 5 4348
= 15091 8
refl 15090
law 15093
subst 15092 2649 4316 4347 15094
+ 15085 1
= 15096 10083
spec 22 17 9795
spec 15097 51 15098
subst 15087 15090 15088 15095 15099
subst 15087 15088 15079 15089 15100
s 42
= 1 15086
+ 42 0
s 15104
+ 15085 0
s 15106
= 15107 193
add0 42
law 15109
refl 15105
law 15111
subst 15108 15104 42 15110 15112
addS 42 0
law 15114
subst 15087 15105 15102 15113 15115
refl 15084
law 15117
subst 15103 15084 15102 15116 15118
= 15081 193
spec 4345 1 4346
refl 15080
law 15122
subst 15120 25 42 15121 15123
subst 15083 15102 15084 15119 15124
subst 15083 15084 15079 15101 15125
subst 15082 15080 15079 15126 15123
+ 4318 5
= 15128 1
+ 51 135
= 15130 289
refl 12351
law 15132
subst 15131 25 42 15121 15133
= 14864 4375
spec 11799 17 11800
spec 15135 1 15136
subst 15129 12351 15079 15134 15137
= 15071 13
refl 169
law 15140
subst 15139 168 4316 4362 15141
subst 15078 12350 15079 15138 15142
subst 15078 15079 15080 15127 15143
subst 15072 25 5 15077 15144
mp 170 15070 15145
intro 15146
mp 14522 1421 15147
intro 15148
gen 15149
mp 107 1421 15150
intro 15151
dne 15152
intro 15153
gen 15154
gen 15155
mp 176 15069 15156
intro 15157
spec 130 1 1421
+ 113 5
= 15160 18
= 4397 113
= 4396 112
imp 15162 15163
= 7251 8
= 7250 5
imp 15165 15166
all 15167
spec 40 113 1421
spec 15168 17 15169
spec 15164 5 15170
+ 4396 17
= 15172 1
+ 1 15085
+ 133 5
= 1 15175
= 15175 1
+ 4311 5
= 15178 1
+ 5 4344
spec 32 112 10101
+ 17 4396
= 15182 25
refl 10083
law 15184
subst 15183 113 4344 14848 15185
+ 4311 1
+ 17 128
= 15187 15188
spec 9752 112 9753
spec 15189 1 15190
subst 15179 10083 15180 15186 15191
subst 15179 15180 15174 15181 15192
= 15175 13
spec 5964 5 5965
refl 159
law 15196
subst 15194 135 15085 15195 15197
subst 15177 15096 15174 15193 15198
subst 15176 159 15174 15199 15197
+ 4344 5
+ 5 127
+ 15202 17
= 15203 1
+ 1 135
+ 5 133
= 15206 8
refl 15205
law 15208
subst 15207 135 15085 15195 15209
+ 15202 1
= 15211 4378
spec 22 112 9795
spec 15212 5 15213
subst 15204 15205 15174 15210 15214
= 15172 42
refl 15160
law 15217
subst 15216 113 4344 14848 15218
subst 15173 15201 15174 15215 15219
subst 15173 15174 159 15200 15220
subst 15173 159 18 1421 15221
mp 15161 15171 15222
mp 114 15159 15223
intro 15224
mp 132 1421 15225
intro 15226
gen 15227
mp 162 1421 15228
intro 15229
dne 15230
intro 15231
gen 15232
gen 15233
gen 15234
mp 167 15158 15235
intro 15236
= 5872 146
imp 15238 89
all 15239
imp 15240 89
= 5884 1129
imp 15242 89
all 15243
imp 15244 89
+ 5781 1944
+ 1129 15246
= 15247 146
spec 15243 15246 1421
+ 5786 64
+ 4161 15250
= 15251 1036
= 1 9639
refl 532
law 15254
subst 15253 532 127 1421 15255
subst 8588 127 532 15256 8590
* 9639 5
+ 5786 15258
+ 4161 15259
* 9639 1
= 15260 15261
= 1 4396
refl 113
law 15264
subst 15263 113 17 1421 15265
subst 1416 17 113 15266 1994
= 15260 1
+ 5781 854
+ 2836 15269
+ 64 15270
* 532 113
* 9639 4396
= 1 15273
= 15273 1
+ 5 252
* 15276 4344
+ 17 569
* 15278 15202
= 15279 1
+ 64 5781
+ 2836 854
+ 15281 15282
+ 10473 5786
+ 915 6145
+ 15284 15285
= 15286 1
+ 5781 15282
+ 64 15288
+ 5786 15285
+ 10473 15290
= 15291 10490
+ 5786 9722
+ 915 5787
= 15293 15294
spec 12787 2836 12788
spec 15295 854 15296
refl 15289
law 15298
subst 15292 15288 15270 15297 15299
+ 15284 1
+ 10473 5787
= 15301 15302
spec 10600 5781 10601
spec 15303 15282 15304
subst 15287 15289 15271 15300 15305
* 5 4344
* 252 4344
+ 15307 15308
* 17 15202
* 569 15202
+ 15310 15311
= 15312 1
+ 15281 15308
+ 15284 15311
= 15315 15301
= 15311 1
+ 2835 1129
+ 2724 4161
= 15319 1
+ 2836 1129
+ 915 4161
= 15322 9722
spec 10312 112 10313
refl 15321
law 15325
subst 15323 1129 854 15324 15326
+ 1 4161
= 15319 15328
refl 15318
law 15330
subst 15329 2835 2836 10314 15331
subst 15320 15321 15282 15327 15332
* 569 8
+ 2724 10311
= 15334 15335
* 576 8
+ 2732 12905
= 15337 15338
all 15339
spec 74 252 1421
spec 15340 1 15341
spec 15336 112 15342
subst 15317 15318 15282 15333 15343
refl 15314
law 15345
subst 15316 15308 15282 15344 15346
+ 1 15311
= 15312 15348
= 15310 1
+ 59 5781
+ 69 5786
= 15352 5788
refl 15351
law 15354
subst 15353 59 64 11844 15355
spec 9862 1 9863
spec 72 112 15357
subst 15350 15351 15281 15356 15358
refl 15309
law 15360
subst 15349 15307 15281 15359 15361
subst 15313 15314 15283 15347 15362
* 15278 1
+ 70 10311
= 15364 15365
* 135 1
+ 311 59
= 15367 15368
all 15369
spec 80 5 1421
spec 15370 252 15371
spec 15366 4344 15372
subst 15280 15309 15283 15363 15373
subst 15280 15283 15271 15306 15374
* 15276 113
* 15278 4396
= 15377 15364
refl 15376
law 15379
subst 15378 113 4344 14848 15380
* 1 4396
= 15273 15382
spec 9954 5 9955
refl 15272
law 15385
subst 15383 532 15276 15384 15386
subst 15275 15376 15277 15381 15387
subst 15275 15277 15271 15375 15388
subst 15274 15272 15271 15389 15386
+ 2836 5781
+ 64 15391
+ 854 15392
+ 915 5786
+ 10473 15394
+ 6145 15395
= 15396 1
+ 854 15391
+ 64 15398
+ 6145 15394
+ 10473 15400
= 15401 10490
= 15400 1
+ 854 5781
+ 2836 15404
+ 6145 5786
+ 915 15406
= 15407 9722
+ 6145 1
+ 1 6145
= 15409 15410
spec 15 854 1421
spec 15411 5781 15412
refl 15405
law 15414
subst 15408 15404 15269 15413 15415
+ 6145 9722
+ 915 15409
= 15417 15418
+ 6172 8
+ 6172 1
+ 5 15421
= 15420 15422
all 15423
spec 34 854 1421
spec 15424 2836 15425
spec 15419 5781 15426
subst 15403 15405 15270 15416 15427
refl 15399
law 15429
subst 15402 15398 15270 15428 15430
+ 6145 10490
+ 10473 15409
= 15432 15433
spec 15424 64 15425
spec 15434 15391 15435
subst 15397 15399 15271 15431 15436
* 532 1
+ 5781 15438
+ 854 15439
+ 6145 15259
= 15441 15409
= 15259 1
+ 64 2836
+ 5781 15444
+ 10473 915
+ 5786 15446
= 15447 1
+ 5781 2836
+ 64 15449
+ 5786 915
+ 10473 15451
= 15452 10490
spec 5789 2836 5790
refl 15450
law 15455
subst 15453 15449 15391 15454 15456
+ 5786 10490
= 15458 15302
spec 12787 64 12788
spec 15459 2836 15460
subst 15448 15450 15392 15457 15461
= 15259 5787
= 15258 1
* 15276 1
* 15278 5
= 15466 1
+ 59 2835
+ 69 2724
= 15469 1
+ 64 2835
+ 10473 2724
= 15472 10490
refl 15471
law 15474
subst 15473 2835 2836 10314 15475
= 15469 10318
refl 15468
law 15478
subst 15477 59 64 11844 15479
subst 15470 15471 15444 15476 15480
spec 15366 1 15372
subst 15467 15468 15444 15481 15482
= 15258 64
refl 15438
law 15485
subst 15484 532 15276 15384 15486
subst 15464 15465 15444 15483 15487
refl 15439
law 15489
subst 15463 15438 15444 15488 15490
subst 15443 15445 15392 15462 15491
refl 15440
law 15493
subst 15442 15439 15392 15492 15494
+ 1 15259
= 15260 15496
+ 1129 15439
refl 15498
law 15499
subst 15497 1129 854 15324 15500
subst 15268 15440 15393 15495 15501
subst 15268 15393 15271 15437 15502
subst 15268 15271 15272 15390 15503
subst 15262 113 17 15267 15504
subst 15252 532 127 15257 15505
mp 15248 15249 15506
intro 15507
mp 15245 1421 15508
intro 15509
gen 15510
mp 116 1421 15511
intro 15512
dne 15513
mp 15241 1421 15514
intro 15515
gen 15516
mp 131 1421 15517
intro 15518
dne 15519
intro 15520
intro 15521
gen 15522
gen 15523
gen 15524
gen 15525
mp 158 15237 15526
intro 15527
+ 4308 1
= 15529 133
imp 15530 89
all 15531
imp 15532 89
+ 1132 1
= 15534 4308
imp 15535 89
all 15536
imp 15537 89
+ 4308 8
= 15539 133
spec 15536 8 1421
+ 1132 18
= 15542 4344
+ 9639 1
= 15542 15544
= 15542 1
+ 5 4369
+ 1 15547
+ 532 113
+ 9639 4396
= 1 15550
= 15550 1
+ 15276 4344
+ 15278 15202
= 15554 1
+ 1 4369
+ 5 15556
spec 32 4369 10101
+ 252 4344
+ 5 15559
+ 569 15202
+ 17 15561
= 15562 25
= 15561 1
+ 1 4308
+ 5 1132
= 15566 8
spec 9954 112 9955
refl 15565
law 15569
subst 15567 4308 4369 15568 15570
+ 576 8
+ 5 3313
= 15572 15573
all 15574
spec 34 252 1421
spec 15575 1 15576
spec 4336 112 15577
subst 15564 15565 15556 15571 15578
refl 15560
law 15580
subst 15563 15559 15556 15579 15581
+ 15278 1
+ 17 3270
= 15583 15584
spec 9752 252 9753
spec 15585 4344 15586
subst 15555 15560 15557 15582 15587
subst 15555 15557 15548 15558 15588
+ 15276 113
+ 15278 4396
= 15591 15583
refl 15590
law 15593
subst 15592 113 4344 14848 15594
+ 1 4396
= 15550 15596
refl 15549
law 15598
subst 15597 532 15276 15384 15599
subst 15552 15590 15553 15595 15600
subst 15552 15553 15548 15589 15601
subst 15551 15549 15548 15602 15599
+ 4369 13
+ 127 569
+ 15605 9804
= 15606 1
+ 1 15276
+ 112 15608
+ 5 15278
+ 127 15610
= 15611 1
+ 112 15276
+ 1 15613
+ 127 15278
+ 5 15615
= 15616 8
+ 127 25
= 15618 15188
spec 10241 5 10242
spec 15619 252 15620
refl 15614
law 15622
subst 15617 15613 15547 15621 15623
spec 4379 15276 10249
subst 15612 15614 15548 15624 15625
+ 252 13
+ 112 15627
+ 569 9804
+ 127 15629
= 15630 128
= 15629 1
+ 1 532
+ 5 9639
= 15634 8
refl 15633
law 15636
subst 15635 532 15276 15384 15637
spec 4336 5 15577
subst 15632 15633 15608 15638 15639
refl 15628
law 15641
subst 15631 15627 15608 15640 15642
+ 15605 1
+ 127 3270
= 15644 15645
+ 532 1
= 15647 10238
all 15648
spec 23 112 1421
spec 15649 252 15650
spec 15646 13 15651
subst 15607 15628 15609 15643 15652
subst 15607 15609 15548 15626 15653
+ 4369 8
+ 15605 18
= 15656 15644
refl 15655
law 15658
subst 15657 8 13 10043 15659
+ 1 18
= 15542 15661
refl 15539
law 15663
subst 15662 4308 4369 15568 15664
subst 15546 15655 15604 15660 15665
subst 15546 15604 15548 15654 15666
subst 15546 15548 15549 15603 15667
subst 15545 113 17 15267 15668
subst 15543 532 127 15257 15669
mp 15540 15541 15670
intro 15671
mp 15538 1421 15672
intro 15673
gen 15674
mp 116 1421 15675
intro 15676
dne 15677
mp 15533 1421 15678
intro 15679
gen 15680
mp 131 1421 15681
intro 15682
dne 15683
intro 15684
intro 15685
gen 15686
gen 15687
gen 15688
gen 15689
mp 145 15528 15690
intro 15691
= 4377 17
spec 14436 8 1421
+ 252 18
= 15695 1
= 15695 13
= 1 7250
subst 15698 4396 112 1421 7384
refl 112
law 15700
subst 1606 112 4396 15699 15701
+ 1 15202
+ 7250 5
= 1 15704
= 15704 1
+ 7563 5
= 15707 1
+ 5 5963
spec 32 127 10101
+ 17 532
= 15711 25
spec 4325 1 4326
refl 4378
law 15714
subst 15712 128 5963 15713 15715
+ 7563 1
+ 17 3238
= 15717 15718
spec 9752 127 9753
spec 15719 1 15720
subst 15708 4378 15709 15716 15721
subst 15708 15709 15703 15710 15722
= 15704 13
spec 4325 5 4326
refl 4397
law 15726
subst 15724 4396 15202 15725 15727
subst 15706 15211 15703 15723 15728
subst 15705 4397 15703 15729 15727
+ 127 13
+ 252 9804
= 15732 1
+ 5 7250
= 15734 8
refl 15596
law 15736
subst 15735 4396 15202 15725 15737
spec 4337 1 4338
spec 10240 5 15739
subst 15733 15596 15703 15738 15740
= 15695 3238
refl 4377
law 15743
subst 15742 8 13 10043 15744
subst 15696 15731 15703 15741 15745
subst 15696 15703 4397 15730 15746
subst 15697 4396 112 15702 15747
subst 15696 113 17 15267 15748
mp 15693 15694 15749
intro 15750
mp 14438 1421 15751
intro 15752
gen 15753
mp 116 1421 15754
intro 15755
dne 15756
mp 9306 1421 15757
intro 15758
gen 15759
mp 116 1421 15760
intro 15761
dne 15762
intro 15763
intro 15764
gen 15765
gen 15766
gen 15767
mp 126 15692 15768
intro 15769
= 2652 1
spec 106 0 1421
= 2654 1
subst 15773 5 1 1421 2658
mp 15771 15772 15774
intro 15775
intro 15776
gen 15777
gen 15778
mp 111 15770 15779
intro 15780
= 5792 193
spec 100 51 1421
= 1 6
subst 15784 193 289 12385 15000
subst 12370 289 193 15785 12368
mp 15782 15783 15786
intro 15787
gen 15788
mp 103 15781 15789
intro 15790
spec 95 1 1421
spec 3 1 1421
mp 3 15792 15793
intro 15794
gen 15795
mp 98 15791 15796
intro 15797
= 12371 1
spec 90 0 1421
mp 15799 15800 12375
intro 15801
gen 15802
mp 93 15798 15803
intro 15804
* 69 193
* 5 193
* 17 15807
= 15806 15808
imp 84 15809
all 15810
* 59 0
* 5 2279
= 15812 15813
ind 84
* 69 0
= 15816 1
= 5031 70
= 1 1363
refl 2279
law 15820
subst 15819 2279 0 2350 15821
refl 1363
law 15823
subst 15818 0 2279 15822 15824
= 1 5031
mul0 5
law 15827
subst 15826 1363 0 15828 15824
subst 1905 1363 15813 15825 15829
mul0 59
law 15831
subst 15817 0 15813 15830 15832
mp 15814 15815 15833
* 406 6
= 15835 1
+ 82 69
* 406 5
+ 15838 406
= 15839 1
+ 83 69
+ 13012 406
= 15842 1
+ 59 5
* 17 15844
+ 69 17
* 112 15846
= 15847 311
* 17 6
= 1 15849
mulS 5 1
law 15851
refl 15807
law 15853
subst 15850 15807 15844 15852 15854
refl 15845
law 15856
subst 15848 15844 15807 15855 15857
= 1 15847
+ 69 1
* 112 15860
+ 13012 311
= 15861 15862
spec 10665 59 10666
spec 15863 5 15864
subst 15859 15845 15841 15865 15857
subst 15843 15845 15808 15858 15866
= 15839 12144
refl 15837
law 15869
subst 15868 82 83 1421 15870
subst 15840 15841 15808 15867 15871
mulS 69 1
law 15873
subst 15836 15837 15808 15872 15874
intro 15875
gen 15876
mp 15811 15834 15877
gen 15878
gen 15879
mp 87 15805 15880
intro 15881
+ 112 17
* 15883 5
= 15884 1
* 1 18
* 5 15883
= 15887 1
+ 5960 64
+ 5781 10473
= 15890 1
+ 70 64
+ 148 10473
= 15893 4975
spec 66 1 1421
spec 65 5 15895
refl 15892
law 15897
subst 15894 64 59 15896 15898
+ 1 10473
= 15890 15900
spec 65 17 15895
refl 15889
law 15903
subst 15901 5960 70 15902 15904
subst 15891 15892 77 15899 15905
* 5 113
+ 5781 59
= 15907 15908
spec 73 17 9898
spec 15909 5 15910
subst 15888 15889 77 15906 15911
* 15883 1
* 1 15883
= 15913 15914
spec 66 18 1421
spec 15915 1 15916
subst 15885 15886 77 15912 15917
gen 15918
gen 15919
gen 15920
mp 81 15882 15921
intro 15922
* 17 15023
* 17 193
+ 69 15925
= 15924 15926
imp 72 15927
all 15928
* 5 12371
+ 59 1363
= 15930 15931
ind 72
* 17 2652
= 15934 1
= 69 1
+ 59 0
+ 69 0
= 15938 15860
refl 15937
law 15940
subst 15939 0 1363 15829 15941
= 1 15938
add0 59
law 15944
subst 15943 15937 59 15945 15941
subst 15936 15937 15931 15942 15946
= 15934 70
refl 15930
law 15949
subst 15948 12371 1 12375 15950
subst 15935 59 15931 15947 15951
mp 15932 15933 15952
* 112 15037
= 15954 1
* 17 9
s 18
* 112 15957
= 15958 1
+ 68 17
* 112 18
+ 15961 112
= 15962 1
+ 71 17
+ 406 148
+ 15965 112
= 15966 1
+ 70 17
+ 69 15968
+ 148 112
+ 406 15970
+ 406 1
= 15971 15972
* 112 6
= 1 15974
mulS 17 1
law 15976
refl 15925
law 15978
subst 15975 15925 15968 15977 15979
refl 15969
law 15981
subst 15973 15968 15925 15980 15982
+ 15965 1
+ 406 4975
= 15984 15985
+ 3978 5
+ 15987 1
+ 3978 8
= 15988 15989
all 15990
spec 23 69 1421
spec 15991 70 15992
spec 15986 17 15993
subst 15967 15969 15926 15983 15994
= 15962 4344
refl 15960
law 15997
subst 15996 68 71 1421 15998
subst 15963 15964 15926 15995 15999
mulS 17 8
law 16001
subst 15959 15960 15926 16000 16002
= 15954 311
addS 5 1
law 16005
refl 15924
law 16007
subst 16004 15023 9 16006 16008
subst 15955 15956 15926 16003 16009
intro 16010
gen 16011
mp 15929 15953 16012
gen 16013
gen 16014
mp 75 15923 16015
intro 16016
= 15807 13872
imp 65 16018
all 16019
= 2279 48
ind 65
= 1363 1
* 0 5
= 1 16024
spec 49 1 1421
refl 48
law 16027
subst 16025 48 0 16026 16028
subst 16023 0 48 16029 2350
mp 16021 16022 16030
= 15849 1
= 15846 1
+ 64 5
* 6 17
= 1 16035
spec 62 1 1421
spec 61 5 16037
refl 13872
law 16039
subst 16036 13872 16034 16038 16040
= 15846 42
refl 15844
law 16043
subst 16042 59 64 1421 16044
subst 16033 16034 13872 16041 16045
subst 16032 15844 13872 16046 15852
intro 16047
gen 16048
mp 16020 16031 16049
gen 16050
mp 67 16017 16051
intro 16052
* 6 193
+ 15807 193
= 16054 16055
imp 61 16056
all 16057
+ 2279 0
= 13996 16059
ind 61
= 14000 1
+ 1363 0
= 1 16063
add0 2279
law 16065
refl 16059
law 16067
subst 16064 16059 2279 16066 16068
subst 1905 2279 16059 16069 15822
subst 16062 0 16059 16070 14004
mp 16060 16061 16071
* 168 6
= 16073 1
+ 12593 168
= 16075 1
+ 60 6
+ 69 5
+ 16078 168
= 16079 1
+ 60 5
s 16081
+ 16078 17
s 16083
= 16084 1
+ 15844 1
s 16086
+ 15846 5
s 16088
= 16089 1
+ 15844 193
+ 15846 6
= 16092 15025
refl 16091
law 16094
subst 16093 15844 15807 15855 16095
= 1 16092
addS 15844 1
law 16098
subst 16097 16091 16087 16099 16095
subst 16090 16091 16055 16096 16100
= 16084 193
+ 16078 1
+ 15860 5
= 16103 16104
+ 502 1
+ 15972 5
= 16106 16107
all 16108
spec 29 59 1421
spec 16109 1 16110
spec 16105 5 16111
refl 16082
law 16113
subst 16102 16081 16086 16112 16114
subst 16085 16087 16055 16101 16115
addS 60 5
law 16117
subst 16080 16082 16055 16116 16118
= 16075 15029
subst 16120 58 60 1421 14124
subst 16076 16077 16055 16119 16121
mulS 6 1
law 16123
subst 16074 14122 16055 16122 16124
intro 16125
gen 16126
mp 16058 16072 16127
gen 16128
mp 63 16053 16129
intro 16130
* 51 193
= 16132 193
imp 56 16133
all 16134
* 51 0
= 16136 0
ind 56
mul0 51
law 16139
mp 16137 16138 16140
* 51 6
= 16142 1
+ 55 51
+ 218 51
= 16145 1
+ 55 0
s 16147
+ 218 0
s 16149
= 16150 1
s 55
= 219 193
refl 16152
law 16154
subst 16153 55 1 1421 16155
= 16150 193
add0 55
law 16158
refl 16148
law 16160
subst 16157 16147 55 16159 16161
subst 16151 16152 193 16156 16162
addS 55 0
law 16164
subst 16146 16148 193 16163 16165
mulS 51 1
law 16167
subst 16143 16144 193 16166 16168
intro 16169
gen 16170
mp 16135 16141 16171
mp 57 16131 16172
intro 16173
= 1301 1
+ 2279 1
+ 1363 5
= 16177 1
= 16177 13
refl 16176
law 16180
subst 16179 2279 0 2350 16181
subst 16178 2 1 15793 16182
mulS 1 0
law 16184
subst 16175 16176 1 16183 16185
gen 16186
mp 54 16174 16187
intro 16188
* 0 193
= 16190 0
imp 49 16191
all 16192
* 0 0
= 16194 0
ind 49
mul0 0
law 16197
mp 16195 16196 16198
* 0 6
= 16200 1
+ 48 0
+ 16024 0
= 16203 1
add0 48
law 16205
subst 16204 48 0 1421 16206
mulS 0 1
law 16208
subst 16201 16202 0 16207 16209
intro 16210
gen 16211
mp 16193 16199 16212
mp 50 16189 16213
intro 16214
= 113 25
imp 16216 4858
= 128 8
= 127 5
imp 16218 16219
all 16220
spec 40 17 1421
spec 16221 5 16222
spec 16217 1 16223
= 135 1
= 15085 1
spec 14 5 12367
subst 16226 13 8 16227 1421
subst 16225 42 8 16228 15121
mp 36 16224 16229
intro 16230
gen 16231
gen 16232
gen 16233
mp 47 16215 16234
intro 16235
+ 17 193
= 16237 15023
imp 16238 37
imp 38 16239
all 16240
= 2652 12371
imp 16242 104
ind 38
subst 15773 12371 1 12375 1421
subst 1657 2652 1 16245 15042
intro 16246
mp 16243 16244 16247
= 15080 9
inj 25 8
law 16250
+ 112 6
= 16252 1
subst 16253 15023 9 16006 1421
= 1 16252
addS 17 1
law 16256
refl 16237
law 16258
subst 16255 16237 15080 16257 16259
subst 15083 16237 9 16254 16260
mp 16249 16251 16261
mp 36 1421 16262
intro 16263
intro 16264
gen 16265
mp 16241 16248 16266
gen 16267
gen 16268
mp 41 16236 16269
intro 16270
+ 112 18
= 16272 1
+ 15883 5
= 16274 1
+ 9804 1
+ 17 112
+ 16277 1
= 16278 10517
spec 9752 17 9753
spec 16279 1 16280
= 16274 13
spec 4345 5 4346
refl 19
law 16284
subst 16282 18 9804 16283 16285
subst 16275 16276 31 16281 16286
= 1 16274
+ 15883 1
= 16289 10516
spec 4399 5 4400
spec 16290 1 16291
subst 16288 19 20 16292 16285
subst 16273 19 31 16287 16293
gen 16294
gen 16295
gen 16296
mp 35 16271 16297
intro 16298
+ 17 13
+ 135 17
= 1 16301
spec 4399 1 4400
spec 9751 5 16303
refl 26
law 16305
subst 16302 26 16300 16304 16306
= 16272 113
refl 20
law 16309
subst 16308 8 13 10043 16310
subst 16273 16300 26 16307 16311
subst 16275 20 26 16312 16292
gen 16313
gen 16314
gen 16315
mp 30 16299 16316
intro 16317
+ 18 193
+ 17 15023
= 16319 16320
imp 21 16321
all 16322
+ 8 0
+ 5 12371
= 16324 16325
ind 21
+ 18 0
= 16328 1
= 18 25
= 1 2652
refl 12371
law 16332
subst 16331 12371 1 12375 16333
refl 8
law 16335
subst 16330 1 12371 16334 16336
add0 8
law 16338
subst 16329 8 16325 16337 16339
mp 16326 16327 16340
+ 15883 6
= 16342 1
s 19
s 16274
= 16345 1
s 20
s 16272
= 16348 1
+ 17 9
+ 112 15957
= 16351 113
= 1 15037
subst 16353 15023 9 16006 15053
refl 16350
law 16355
subst 16352 9 15023 16354 16356
= 1 16351
addS 17 8
law 16359
subst 16358 16350 16347 16360 16356
subst 16349 16350 16320 16357 16361
= 16345 193
refl 16344
law 16364
subst 16363 19 20 1421 16365
subst 16346 16347 16320 16362 16366
addS 18 1
law 16368
subst 16343 16344 16320 16367 16369
intro 16370
gen 16371
mp 16323 16341 16372
gen 16373
gen 16374
mp 24 16318 16375
intro 16376
= 15023 12334
imp 14 16378
all 16379
= 12371 2
ind 14
+ 0 5
= 1 16383
refl 2
law 16385
subst 16384 2 1 15793 16386
subst 15771 1 2 16387 12375
mp 16381 16382 16388
= 15957 1
s 13
= 1 12337
spec 11 1 1421
spec 10 5 16393
subst 16392 12334 16391 16394 12387
= 15957 193
refl 9
law 16397
subst 16396 8 13 1421 16398
subst 16390 16391 12334 16395 16399
subst 15038 9 12334 16400 16006
intro 16401
gen 16402
mp 16380 16389 16403
gen 16404
mp 16 16377 16405
intro 16406
+ 6 193
s 15023
= 16408 16409
imp 10 16410
all 16411
+ 193 0
= 16413 12372
ind 10
+ 6 0
= 16416 1
subst 14977 1 12371 16334 15000
add0 193
law 16419
subst 16417 193 12372 16418 16420
mp 16414 16415 16421
+ 168 6
= 16423 1
s 7
s 12340
= 16426 1
s 9
s 15957
= 16429 193
refl 16428
law 16431
subst 16430 9 15023 16354 16432
= 16426 193
refl 16425
law 16435
subst 16434 7 9 1421 16436
subst 16427 16428 16409 16433 16437
addS 6 1
law 16439
subst 16424 16425 16409 16438 16440
intro 16441
gen 16442
mp 16412 16422 16443
gen 16444
mp 12 16407 16445
intro 16446
+ 0 193
= 16448 193
imp 3 16449
all 16450
+ 0 0
= 16452 0
ind 3
add0 0
law 16455
mp 16453 16454 16456
+ 0 6
= 16458 1
s 2
s 16383
= 16461 193
refl 16460
law 16463
subst 16462 2 1 1421 16464
addS 0 1
law 16466
subst 16459 16460 193 16465 16467
intro 16468
gen 16469
mp 16451 16457 16470
mp 4 16447 16471"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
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
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n0))) → (((n1 = n0) → ((n2 = (Nat.succ 0)) → False)) → False)) → (((((n1 = n0) → ((n2 = (Nat.succ 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n0)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n0))) → ((n1 = n0) ∧ (n2 = (Nat.succ 0)))) ∧ (((n1 = n0) ∧ (n2 = (Nat.succ 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n0))))))))) :=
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
