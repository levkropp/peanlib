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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
= 4 5
imp 103 9
all 104
imp 105 9
* 5 3
= 107 13
imp 108 9
all 109
imp 110 9
= 3 1
imp 112 9
= 3 5
imp 113 114
imp 111 115
all 116
imp 117 9
imp 106 118
imp 119 9
imp 102 120
all 121
imp 122 112
all 123
all 124"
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
imp 740 1005
all 1413
all 1414
imp 1415 834
imp 1416 89
imp 1417 89
imp 232 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
hyp
spec 892 5 1430
spec 1429 1 1431
= 17 51
imp 1406 1433
imp 1035 1434
imp 1120 1408
all 1436
spec 1411 17 1430
spec 1437 5 1438
spec 1435 1 1439
mp 845 1440 1430
imp 1035 1406
spec 1442 1 1430
mp 845 1443 1430
mp 1406 1441 1444
mp 1407 1430 1445
intro 1446
gen 1447
mp 890 1432 1448
intro 1449
dne 1450
intro 1451
gen 1452
gen 1453
intro 1454
= 5 0
imp 1456 89
= 17 0
imp 1458 89
imp 1433 89
= 25 51
imp 1461 89
all 1462
imp 1463 89
= 17 1
imp 337 1465
imp 121 1466
spec 214 5 1430
spec 1467 51 1468
= 217 17
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1399 89
= 8 51
imp 1476 89
all 1477
imp 1478 89
imp 1475 1479
spec 896 51 1430
spec 1480 5 1481
= 722 112
imp 1483 89
all 1484
imp 1485 89
spec 181 17 1430
= 722 5
imp 1488 89
all 1489
imp 1490 89
= 619 17
imp 1492 89
all 1493
imp 1494 89
= 619 5
imp 1496 89
all 1497
imp 1498 89
imp 108 1499
imp 1495 1500
+ 620 1
= 1502 17
imp 1503 89
all 1504
imp 1505 89
= 1502 5
imp 1507 89
all 1508
imp 1509 89
imp 108 1510
imp 1506 1511
all 1512
spec 125 168 1430
spec 1513 1 1514
spec 1501 17 1515
imp 1253 830
all 1517
all 1518
= 1502 1258
imp 1520 89
all 1521
imp 1522 89
+ 1263 252
= 17 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1523 1529
imp 1530 89
imp 1531 89
imp 1519 1532
imp 1533 89
imp 1534 89
imp 232 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 217 112
imp 1544 89
all 1545
imp 1546 89
= 217 127
imp 1548 89
all 1549
imp 1550 89
imp 1253 1005
all 1552
all 1553
+ 846 1
= 1555 1258
imp 1556 89
all 1557
imp 1558 89
+ 1263 569
= 17 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1559 1565
imp 1566 89
imp 1567 89
imp 1554 1568
imp 1569 89
imp 1570 89
imp 232 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1035 1499
imp 1579 1580
imp 1547 1581
imp 1551 1582
imp 1253 1106
all 1584
all 1585
= 619 1258
imp 1587 89
all 1588
imp 1589 89
+ 1263 127
= 17 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 1598 89
imp 1586 1599
imp 1600 89
imp 1601 89
imp 232 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
= 722 1176
imp 1611 89
all 1612
imp 1613 89
+ 1181 112
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1614 1620
imp 1621 89
imp 1622 89
imp 1174 1623
imp 1624 89
imp 1625 89
imp 232 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 186
imp 1610 1635
imp 1551 1636
imp 1240 1637
all 1638
= 217 569
imp 1640 89
all 1641
imp 1642 89
v n10
* 5 1644
s 1645
+ 1646 1
= 1647 258
imp 1648 89
all 1649
imp 1650 89
+ 263 1645
= 127 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1651 1657
imp 1658 89
imp 251 1659
imp 1253 1660
all 1661
all 1662
imp 1663 1599
imp 1664 89
imp 1665 89
imp 232 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 989 1660
all 1675
all 1676
imp 1677 1024
imp 1678 89
imp 1679 89
imp 232 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 186
imp 1674 1689
imp 1547 1690
imp 1643 1691
all 1692
all 1693
= 217 576
imp 1695 89
all 1696
imp 1697 89
v n11
* 5 1699
s 1700
+ 1701 1
= 1702 258
imp 1703 89
all 1704
imp 1705 89
+ 263 1700
= 127 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1706 1712
imp 1713 89
imp 251 1714
imp 1171 1715
all 1716
all 1717
imp 1718 1190
imp 1719 89
imp 1720 89
imp 232 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 989 1715
all 1730
all 1731
imp 1732 1024
imp 1733 89
imp 1734 89
imp 232 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 186
imp 1729 1744
imp 901 1745
imp 1698 1746
all 1747
all 1748
all 1749
spec 1248 17 1430
spec 1750 51 1751
spec 1694 5 1752
spec 1639 17 1753
spec 1583 1 1754
= 51 17
imp 1756 89
= 51 1
imp 1758 89
imp 1759 1399
imp 302 1760
spec 210 51 1430
spec 1761 17 1762
= 0 17
imp 1764 89
= 2 112
imp 1766 89
all 1767
imp 1768 89
= 0 1
imp 1770 89
imp 1771 302
imp 97 1772
spec 210 0 1430
spec 1773 17 1774
spec 97 17 1430
mp 1769 1775 1776
refl 0
law 1778
subst 191 0 17 1430 1779
mp 1458 1430 1780
intro 1781
mp 1765 1777 1782
mp 550 1763 1783
refl 51
law 1785
subst 958 51 17 1430 1786
mp 1433 1430 1787
intro 1788
mp 1757 1784 1789
mp 1547 1755 1790
mp 1473 1791 1430
spec 1283 17 1430
mp 1543 1792 1793
mp 845 1794 1430
mp 1491 1516 1795
= 1 17
spec 110 1 1430
spec 109 17 1798
= 1 112
= 311 5
imp 1801 89
all 1802
imp 1803 89
mp 1403 1430 1430
intro 1805
intro 1806
mp 1405 1430 1807
intro 1808
dne 1809
spec 1402 17 1810
* 127 1
= 1812 5
imp 1813 89
all 1814
imp 1815 89
imp 1035 1816
imp 1579 1817
imp 550 1818
imp 1634 1056
imp 1610 1820
imp 417 1821
all 1822
imp 1688 1056
imp 1674 1824
imp 550 1825
all 1826
all 1827
imp 1743 1056
imp 1729 1829
imp 132 1830
all 1831
all 1832
all 1833
spec 1222 17 1430
spec 1834 51 1835
spec 1828 5 1836
spec 1823 17 1837
spec 1819 1 1838
= 0 5
imp 1840 89
= 2 17
imp 1842 89
all 1843
imp 1844 89
spec 1773 5 1774
spec 97 5 1430
mp 1845 1846 1847
subst 191 0 5 1430 1779
mp 1456 1430 1849
intro 1850
mp 1841 1848 1851
mp 298 1839 1852
mp 1543 1853 1793
mp 845 1854 1430
mp 1804 1811 1855
imp 1399 1759
spec 189 51 1430
spec 1857 17 1858
mp 1547 1859 1790
refl 17
law 1861
subst 1800 17 51 1430 1862
mp 1756 1860 1863
intro 1864
mp 1460 1856 1865
subst 1800 17 1 1866 1862
mp 1797 1799 1867
mp 337 1796 1868
mp 1486 1487 1869
intro 1870
mp 1474 1482 1871
mp 1464 1469 1872
mp 298 1873 1852
mp 1407 1430 1874
intro 1875
= 217 723
imp 1877 89
all 1878
imp 1879 89
+ 728 51
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 1888 89
imp 833 1889
imp 1890 89
imp 1891 89
imp 232 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1634 104
imp 1201 1901
all 1902
imp 1677 1073
imp 1904 89
imp 1905 89
imp 232 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1688 104
imp 1914 1915
all 1916
all 1917
spec 1089 17 1430
spec 1918 5 1919
spec 1903 1 1920
spec 1086 51 1921
mp 845 1922 1430
imp 989 272
all 1924
all 1925
= 217 1010
imp 1927 89
all 1928
imp 1929 89
+ 1015 51
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 1926 1939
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
spec 1346 5 1430
subst 1950 51 17 1863 1951
mp 1900 1923 1952
subst 1406 1 51 1953 1430
mp 1299 1430 1954
intro 1955
dne 1956
mp 1407 1430 1957
intro 1958
mp 1460 1876 1959
intro 1960
dne 1961
mp 1407 1430 1962
intro 1963
= 17 193
imp 1965 89
all 1966
spec 395 5 1430
mp 298 1968 1852
= 169 620
imp 1970 89
all 1971
imp 1972 89
imp 1973 1378
all 1974
all 1975
s 356
* 1977 5
s 1978
= 619 1979
imp 1980 89
all 1981
imp 1982 89
* 1 1979
+ 1984 127
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
imp 1992 89
imp 1976 1993
imp 1994 89
imp 1995 89
imp 232 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
spec 1394 1 1430
spec 1393 5 2005
imp 850 272
all 2007
all 2008
= 1502 859
imp 2010 89
all 2011
imp 2012 89
+ 864 252
= 17 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 2021 89
imp 2009 2022
imp 2023 89
imp 2024 89
imp 232 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 568 1106
all 2034
all 2035
= 1502 1321
imp 2037 89
all 2038
imp 2039 89
+ 1326 252
= 17 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2048 89
imp 2036 2049
imp 2050 89
imp 2051 89
imp 232 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
subst 2060 17 193 1430 1430
subst 2033 112 0 1430 2061
mp 2004 2006 2062
subst 1406 5 0 2063 1430
mp 1361 1430 2064
mp 89 1430 2065
intro 2066
gen 2067
mp 1967 1969 2068
intro 2069
dne 2070
intro 2071
dne 2072
mp 1407 1430 2073
intro 2074
mp 1459 1964 2075
intro 2076
dne 2077
mp 1407 1430 2078
intro 2079
imp 236 830
all 2081
all 2082
imp 2083 946
imp 2084 89
imp 2085 89
imp 232 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 236 1005
all 2095
all 2096
imp 2097 946
imp 2098 89
imp 2099 89
imp 232 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 958
spec 960 17 1430
spec 2109 1 2110
imp 568 1005
all 2112
all 2113
= 619 1321
imp 2115 89
all 2116
imp 2117 89
+ 1326 127
= 17 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2118 2124
imp 2125 89
imp 2126 89
imp 2114 2127
imp 2128 89
imp 2129 89
imp 232 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
subst 2138 5 0 1430 1430
mp 2094 2111 2139
subst 1406 1 51 2140 1430
mp 1299 1430 2141
intro 2142
dne 2143
mp 1407 1430 2144
intro 2145
mp 1457 2080 2146
intro 2147
dne 2148
intro 2149
intro 2150
gen 2151
gen 2152
gen 2153
mp 1412 1455 2154
intro 2155
imp 989 1378
all 2157
all 2158
imp 2159 1024
imp 2160 89
imp 2161 89
imp 232 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
* 1 0
= 5 2171
imp 2172 89
imp 2170 2173
imp 2174 89
imp 2175 89
all 2176
s 576
= 169 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 1378
all 2183
all 2184
s 620
* 2186 5
s 2187
= 722 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 112
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
imp 2201 89
imp 2185 2202
imp 2203 89
imp 2204 89
imp 232 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 1171 1378
all 2214
all 2215
imp 2216 1623
imp 2217 89
imp 2218 89
imp 232 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 2173
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2213 2232
imp 2177 89
imp 1392 2234
all 2235
spec 1046 0 1430
spec 2236 5 2237
spec 2233 1 2238
mp 1392 2239 1430
mul0 1
law 2241
subst 1465 2171 0 2242 1430
intro 2243
mp 2172 1430 1430
intro 2245
intro 2246
mp 2174 1430 2247
intro 2248
dne 2249
mp 2172 2244 2250
intro 2251
mp 2170 1430 1430
intro 2253
intro 2254
mp 2174 1430 2255
intro 2256
dne 2257
mp 2170 2252 2258
intro 2259
mp 2175 2260 1430
mp 1456 1430 2261
intro 2262
gen 2263
mp 2177 2240 2264
intro 2265
dne 2266
intro 2267
gen 2268
gen 2269
mp 1395 2156 2270
intro 2271
spec 181 51 1430
= 2 51
imp 2274 89
all 2275
imp 2276 89
imp 97 1399
imp 1351 2278
imp 108 1399
imp 1473 2280
all 2281
spec 125 216 1430
spec 2282 0 2283
spec 2279 51 2284
mp 1351 1430 1430
intro 2286
intro 2287
mp 1360 1430 2288
intro 2289
dne 2290
mp 1351 2285 2291
spec 97 51 1430
mp 2277 2292 2293
mp 1288 2273 2294
intro 2295
mp 1362 2272 2296
intro 2297
imp 1973 1316
all 2299
all 2300
= 217 1979
imp 2302 89
all 2303
imp 2304 89
+ 1984 51
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2312 89
imp 2313 89
imp 2301 2314
imp 2315 89
imp 2316 89
imp 232 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 1346 2325
all 2326
imp 236 1316
all 2328
all 2329
imp 2330 276
imp 2331 89
imp 2332 89
imp 232 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
ind 1346
spec 287 51 1430
mp 2341 2342 2343
imp 850 1316
all 2345
all 2346
imp 2347 974
imp 2348 89
imp 2349 89
imp 232 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
* 51 51
spec 56 51 1430
imp 740 1316
all 2361
all 2362
imp 2363 834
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
* 112 51
s 2375
+ 2376 1
= 2377 859
imp 2378 89
all 2379
imp 2380 89
+ 864 2375
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
imp 2389 89
imp 2347 2390
imp 2391 89
imp 2392 89
imp 232 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2374 2401
all 2402
spec 887 51 1430
spec 2403 1 2404
spec 2402 51 2405
mp 1346 2406 1430
subst 2358 2359 51 2360 2407
intro 2408
gen 2409
mp 2327 2344 2410
mp 1347 2298 2411
intro 2412
mp 1288 1430 1430
intro 2414
intro 2415
mp 1298 1430 2416
intro 2417
dne 2418
mp 1288 2273 2419
intro 2420
mp 1300 2413 2421
intro 2422
imp 1253 930
all 2424
all 2425
imp 2426 1272
imp 2427 89
imp 2428 89
imp 232 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
spec 56 1 1430
* 112 127
s 2439
+ 2440 1
= 2441 1258
imp 2442 89
all 2443
imp 2444 89
+ 1263 2439
= 17 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
imp 2453 89
imp 2426 2454
imp 2455 89
imp 2456 89
imp 232 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 957 2465
spec 887 1 1430
spec 886 0 2467
spec 2466 51 2468
spec 287 1 1430
mp 287 2469 2470
subst 2437 55 1 2438 2471
gen 2472
mp 1284 2423 2473
intro 2474
* 17 252
+ 2476 1
= 2477 5
imp 2478 89
all 2479
imp 2480 89
= 169 2476
imp 2482 89
all 2483
imp 2484 89
* 112 569
= 722 2486
imp 2487 89
all 2488
imp 2489 89
+ 2486 1
= 2491 5
imp 2492 89
all 2493
imp 2494 89
imp 2495 1491
imp 2490 2496
all 1501
* 5 127
spec 125 6 1430
spec 2498 2499 2500
spec 2497 1 2501
* 51 17
s 2503
+ 2504 1
= 2505 2476
imp 2506 89
all 2507
imp 2508 89
= 169 2504
imp 2510 89
all 2511
imp 2512 89
* 51 112
s 2514
= 722 2515
imp 2516 89
all 2517
imp 2518 89
+ 2515 1
= 2520 5
imp 2521 89
all 2522
imp 2523 89
imp 2524 1491
imp 2519 2525
spec 2498 219 2500
spec 2526 2499 2527
= 6 219
= 168 1
imp 2530 1491
spec 110 6 1430
spec 2531 219 2532
+ 51 5
= 1 2504
= 2504 1
+ 5 51
= 25 42
spec 15 5 1430
spec 2538 51 2539
+ 17 51
= 1 2541
= 2541 1
+ 5 0
s 2544
+ 17 0
s 2546
= 2547 193
add0 5
law 2549
refl 2545
law 2551
subst 2548 2544 5 2550 2552
addS 5 0
law 2554
subst 2543 2545 6 2553 2555
refl 2537
law 2557
subst 2542 2537 6 2556 2558
= 2504 193
spec 56 5 1430
refl 219
law 2562
subst 2560 218 5 2561 2563
subst 2536 6 2537 2559 2564
subst 2536 2537 2534 2540 2565
subst 2535 219 2534 2566 2563
subst 2530 2537 2534 2540 2559
subst 2530 2534 219 2567 2568
mp 2529 2533 2569
mp 2513 2528 2570
* 252 17
+ 2572 1
= 2573 2476
imp 2574 89
all 2575
imp 2576 89
= 2505 2572
imp 2578 89
all 2579
imp 2580 89
* 569 112
= 2520 2582
imp 2583 89
all 2584
imp 2585 89
+ 2582 1
= 2587 5
imp 2588 89
all 2589
imp 2590 89
imp 2591 2524
imp 2586 2592
* 51 127
s 2594
+ 2595 1
= 2596 17
imp 2597 89
all 2598
imp 2599 89
= 2596 5
imp 2601 89
all 2602
imp 2603 89
imp 108 2604
imp 2600 2605
all 2606
* 127 5
spec 125 219 1430
spec 2607 2608 2609
spec 2593 2499 2610
= 25 17
imp 2612 89
all 2613
imp 2614 89
* 569 5
= 2520 2616
imp 2617 89
all 2618
imp 2619 89
imp 121 2620
imp 550 2621
imp 1643 2622
* 576 5
= 2505 2624
imp 2625 89
all 2626
imp 2627 89
imp 108 2628
imp 298 2629
imp 1698 2630
all 2631
= 2505 148
imp 2633 89
all 2634
imp 2635 89
imp 108 2636
imp 298 2637
imp 1547 2638
all 2639
all 2640
spec 913 51 1430
spec 2641 127 2642
spec 2632 5 2643
spec 2623 5 2644
mp 1240 2645 1430
= 169 780
imp 2647 89
all 2648
imp 2649 89
imp 2650 1660
all 2651
all 2652
* 2178 5
s 2654
= 722 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 112
= 17 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
imp 2668 89
imp 2653 2669
imp 2670 89
imp 2671 89
imp 232 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 302
imp 740 1715
all 2682
all 2683
imp 2684 834
imp 2685 89
imp 2686 89
imp 232 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 302
all 2696
spec 1051 127 1430
= 289 216
imp 2699 89
all 2700
imp 2701 89
imp 1399 302
imp 2702 2703
imp 108 302
imp 298 2705
all 2706
spec 125 51 1430
spec 2707 216 2708
spec 2704 127 2709
spec 102 51 1430
mp 2702 2710 2711
mp 1240 2712 1430
mp 1227 2698 2713
spec 2697 112 2714
spec 2681 5 2715
mp 1201 2716 1430
mp 298 2646 2717
spec 92 5 1430
mp 2615 2718 2719
mp 2581 2611 2720
= 2608 2499
= 2572 1
imp 2723 2591
spec 110 2608 1430
spec 2724 2499 2725
* 252 1
* 1 252
= 2727 2728
spec 66 127 1430
spec 2729 5 2730
mp 2722 2726 2731
mp 2577 2721 2732
mp 2509 2571 2733
mp 2485 2502 2734
s 747
= 169 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 1106
all 2741
all 2742
* 127 576
s 2744
+ 2745 1
s 846
* 2747 5
s 2748
= 2746 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 2744
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
imp 2762 89
imp 2743 2763
imp 2764 89
imp 2765 89
imp 232 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 289 569
imp 2775 89
all 2776
imp 2777 89
= 1502 127
imp 2779 89
all 2780
imp 2781 89
s 780
= 169 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 1660
all 2788
all 2789
* 252 747
s 2791
+ 2792 1
s 2178
* 2794 5
s 2795
= 2793 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 2791
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
imp 2790 2810
imp 2811 89
imp 2812 89
imp 232 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 1171 1660
all 2822
all 2823
imp 2824 1623
imp 2825 89
imp 2826 89
imp 232 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 2495
imp 2821 2836
imp 2782 2837
imp 2778 2838
= 289 576
imp 2840 89
all 2841
imp 2842 89
= 1555 252
imp 2844 89
all 2845
imp 2846 89
s 1644
= 169 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 1715
all 2853
all 2854
s 2736
* 2856 5
s 2857
= 619 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 127
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 2871 89
imp 2855 2872
imp 2873 89
imp 2874 89
imp 232 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2650 1715
all 2884
all 2885
imp 2886 2669
imp 2887 89
imp 2888 89
imp 232 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 108
imp 2883 2898
imp 2847 2899
imp 2843 2900
all 2901
= 289 747
imp 2903 89
all 2904
imp 2905 89
+ 2178 1
= 2907 112
imp 2908 89
all 2909
imp 2910 89
s 1699
= 169 2912
imp 2913 89
all 2914
imp 2915 89
v n12
* 5 2917
s 2918
+ 2919 1
= 2920 258
imp 2921 89
all 2922
imp 2923 89
+ 263 2918
= 127 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2924 2930
imp 2931 89
imp 251 2932
imp 2916 2933
all 2934
all 2935
s 2783
* 2937 5
s 2938
= 619 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 127
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2936 2953
imp 2954 89
imp 2955 89
imp 232 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 989 2933
all 2965
all 2966
imp 2967 1024
imp 2968 89
imp 2969 89
imp 232 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 108
imp 2964 2979
imp 2911 2980
imp 2906 2981
all 2982
all 2983
= 289 780
imp 2985 89
all 2986
imp 2987 89
v n13
* 5 2989
s 2990
+ 2991 1
= 2992 258
imp 2993 89
all 2994
imp 2995 89
+ 263 2990
= 127 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
imp 251 3004
imp 1171 3005
all 3006
all 3007
imp 3008 1190
imp 3009 89
imp 3010 89
imp 232 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 989 3005
all 3020
all 3021
imp 3022 1024
imp 3023 89
imp 3024 89
imp 232 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 108
imp 3019 3034
imp 132 3035
imp 2988 3036
all 3037
all 3038
all 3039
spec 1235 127 1430
spec 3040 356 3041
spec 2984 17 3042
spec 2902 2499 3043
spec 2839 1 3044
mp 1227 3045 2713
mp 901 3046 1430
* 112 747
s 3048
+ 3049 1
= 3050 2796
imp 3051 89
all 3052
imp 3053 89
+ 2801 3048
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 2790 3063
imp 3064 89
imp 3065 89
imp 232 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 2680 3074
imp 850 1715
all 3076
all 3077
* 112 780
s 3079
+ 3080 1
= 3081 859
imp 3082 89
all 3083
imp 3084 89
+ 864 3079
= 17 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 89
imp 3078 3094
imp 3095 89
imp 3096 89
imp 232 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 2695 3105
all 3106
spec 887 127 1430
spec 3107 112 3108
spec 3075 5 3109
mp 1201 3110 1430
mp 2774 3047 3111
mp 1215 3112 1430
mp 2481 2735 3113
intro 3114
intro 3115
intro 3116
intro 3117
gen 3118
gen 3119
gen 3120
gen 3121
gen 3122
mp 1249 2475 3123
intro 3124
imp 192 121
imp 1804 3126
spec 1059 5 1430
spec 3127 1 3128
+ 252 1
= 3130 127
imp 3131 89
all 3132
imp 3133 89
= 1502 2655
imp 3135 89
all 3136
imp 3137 89
+ 2660 252
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3138 3144
imp 3145 89
imp 3146 89
imp 2653 3147
imp 3148 89
imp 3149 89
imp 232 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 2835 1804
imp 3158 3159
imp 3134 3160
+ 569 1
= 3162 252
imp 3163 89
all 3164
imp 3165 89
= 169 1644
imp 3167 89
all 3168
imp 3169 89
imp 3170 1715
all 3171
all 3172
* 2736 5
s 3174
= 619 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 127
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3173 3189
imp 3190 89
imp 3191 89
imp 232 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 2897 1056
imp 3200 3201
imp 3166 3202
all 3203
+ 576 1
= 3205 112
imp 3206 89
all 3207
imp 3208 89
= 169 1699
imp 3210 89
all 3211
imp 3212 89
imp 3213 2933
all 3214
all 3215
* 2783 5
s 3217
= 619 3218
imp 3219 89
all 3220
imp 3221 89
* 1 3218
+ 3223 127
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3222 3229
imp 3230 89
imp 3231 89
imp 3216 3232
imp 3233 89
imp 3234 89
imp 232 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 2978 1056
imp 3243 3244
imp 3209 3245
all 3246
all 3247
imp 3033 1056
imp 3019 3249
imp 132 3250
all 3251
all 3252
all 3253
spec 1222 127 1430
spec 3254 112 3255
spec 3248 17 3256
spec 3204 5 3257
spec 3161 1 3258
mp 132 3259 1430
mp 1201 3260 1430
mp 1215 3261 1430
mp 1056 3129 3262
imp 302 1771
spec 189 0 1430
spec 3264 1 3265
imp 2835 302
mp 1227 2698 1430
spec 2697 17 3268
spec 3267 1 3269
mp 1215 3270 1430
mp 302 3266 3271
refl 1
law 3273
subst 1400 1 0 1430 3274
mp 1770 3272 3275
intro 3276
mp 192 3263 3277
intro 3278
intro 3279
intro 3280
intro 3281
gen 3282
gen 3283
gen 3284
gen 3285
gen 3286
mp 1236 3125 3287
intro 3288
imp 2695 89
all 3290
imp 740 2933
all 3292
all 3293
imp 3294 834
imp 3295 89
imp 3296 89
imp 232 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
spec 892 252 1430
spec 3308 1 3309
= 1812 112
imp 3311 89
all 3312
imp 3313 89
= 2727 5
imp 3315 89
all 3316
imp 3317 89
imp 2886 3147
imp 3319 89
imp 3320 89
imp 232 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
s 2582
+ 3330 1
= 3331 2655
imp 3332 89
all 3333
imp 3334 89
+ 2660 2582
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
imp 3343 89
imp 2886 3344
imp 3345 89
imp 3346 89
imp 232 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3170 2933
all 3356
all 3357
* 576 127
s 3359
+ 3360 1
= 3361 3175
imp 3362 89
all 3363
imp 3364 89
+ 3180 3359
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
imp 3358 3374
imp 3375 89
imp 3376 89
imp 232 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
= 722 3175
imp 3386 89
all 3387
imp 3388 89
+ 3180 112
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3389 3395
imp 3396 89
imp 3397 89
imp 3358 3398
imp 3399 89
imp 3400 89
imp 232 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
= 2608 1
imp 3409 3410
imp 3385 3411
imp 3213 3005
all 3413
all 3414
imp 3415 3232
imp 3416 89
imp 3417 89
imp 232 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
= 722 3218
imp 3427 89
all 3428
imp 3429 89
+ 3223 112
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 3438 89
imp 3415 3439
imp 3440 89
imp 3441 89
imp 232 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 104
imp 3426 3451
all 3452
v n14
* 5 3454
s 3455
+ 3456 1
= 3457 258
imp 3458 89
all 3459
imp 3460 89
+ 263 3455
= 127 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3461 3467
imp 3468 89
imp 251 3469
imp 989 3470
all 3471
all 3472
imp 3473 1073
imp 3474 89
imp 3475 89
imp 232 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3473 1024
imp 3485 89
imp 3486 89
imp 232 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 104
imp 3484 3496
all 3497
all 3498
spec 1089 569 1430
spec 3499 127 3500
spec 3453 311 3501
spec 3412 17 3502
imp 568 2933
all 3504
all 3505
= 3361 1321
imp 3507 89
all 3508
imp 3509 89
+ 1326 3359
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 3518 89
imp 3506 3519
imp 3520 89
imp 3521 89
imp 232 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
+ 1699 576
= 169 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 2933
all 3536
all 3537
* 576 112
s 3539
+ 3540 1
+ 780 252
s 3542
* 3543 5
s 3544
= 3541 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 3539
= 17 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
imp 3558 89
imp 3538 3559
imp 3560 89
imp 3561 89
imp 232 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 2978 3570
imp 740 3005
all 3572
all 3573
imp 3574 834
imp 3575 89
imp 3576 89
imp 232 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
+ 2917 569
= 169 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 3005
all 3591
all 3592
* 747 112
s 3594
+ 3595 1
+ 1644 127
s 3597
* 3598 5
s 3599
= 3596 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 3594
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
imp 3613 89
imp 3593 3614
imp 3615 89
imp 3616 89
imp 232 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3585 3625
all 3626
= 1555 3175
imp 3628 89
all 3629
imp 3630 89
+ 3180 569
= 17 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3631 3637
imp 3638 89
imp 3639 89
imp 3173 3640
imp 3641 89
imp 3642 89
imp 232 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3216 3439
imp 3652 89
imp 3653 89
imp 232 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 740 3470
all 3663
all 3664
imp 3665 834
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
+ 2989 569
= 169 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 3470
all 3682
all 3683
+ 1699 127
s 3685
* 3686 5
s 3687
= 1131 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 1129
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
imp 3701 89
imp 3684 3702
imp 3703 89
imp 3704 89
imp 232 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3676 3713
all 3714
all 3715
imp 3662 3716
v n15
* 5 3718
s 3719
+ 3720 1
= 3721 258
imp 3722 89
all 3723
imp 3724 89
+ 263 3719
= 127 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 251 3733
imp 740 3734
all 3735
all 3736
imp 3737 834
imp 3738 89
imp 3739 89
imp 232 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 1125 3734
all 3749
all 3750
imp 3751 1149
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
imp 3748 3762
all 3763
all 3764
imp 3585 3765
all 3766
spec 1166 569 1430
spec 3767 252 3768
spec 3717 112 3769
mp 3651 3770 1430
spec 3627 5 3771
spec 3571 1 3772
mp 2695 3773 1430
subst 3530 532 127 1430 3774
mp 3355 3503 3775
mp 3329 3776 1430
= 311 311
= 1812 2608
imp 3779 89
spec 3780 1 1430
refl 311
law 3782
mp 3778 3781 3783
intro 3784
subst 3318 311 17 3777 3785
mp 3314 1430 3786
intro 3787
gen 3788
mp 3291 3310 3789
intro 3790
dne 3791
mp 315 1430 3792
intro 3793
gen 3794
mp 131 1430 3795
intro 3796
dne 3797
intro 3798
intro 3799
intro 3800
gen 3801
gen 3802
gen 3803
gen 3804
gen 3805
mp 1223 3289 3806
intro 3807
imp 850 1106
all 3809
all 3810
imp 3811 974
imp 3812 89
imp 3813 89
imp 232 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
+ 747 846
= 169 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 1106
all 3828
all 3829
+ 569 618
s 3831
* 3832 5
s 3833
= 1131 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 1129
= 17 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
imp 3847 89
imp 3830 3848
imp 3849 89
imp 3850 89
imp 232 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3822 3859
all 3860
imp 1162 3861
all 3862
+ 576 0
= 169 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 1005
all 3869
all 3870
* 127 112
s 3872
+ 3873 1
+ 252 0
s 3875
* 3876 5
s 3877
= 3874 3878
imp 3879 89
all 3880
imp 3881 89
* 1 3878
+ 3883 3872
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
imp 3891 89
imp 3871 3892
imp 3893 89
imp 3894 89
imp 232 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 2108 3903
all 3904
ind 1162
+ 747 0
= 169 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 1106
all 3912
all 3913
+ 569 0
s 3915
* 3916 5
s 3917
= 722 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 112
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 89
imp 3914 3932
imp 3933 89
imp 3934 89
imp 232 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
= 1 69
= 70 17
imp 236 1106
all 3946
all 3947
imp 3948 946
imp 3949 89
imp 3950 89
imp 232 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 958
spec 960 112 1430
spec 3960 1 3961
mp 2108 3962 1430
subst 1400 1 51 3963 3274
spec 53 5 1430
subst 3945 51 1 3964 3965
refl 59
law 3967
subst 3944 59 5 3966 3968
+ 112 0
= 1 3970
add0 17
law 3972
refl 2546
law 3974
subst 3971 2546 17 3973 3975
subst 2060 17 2546 3976 1430
subst 3943 5 59 3969 3977
intro 3978
gen 3979
mp 3905 3906 3980
= 5 2728
imp 3982 89
imp 1688 3983
imp 3984 89
imp 3985 89
all 3986
imp 2182 1660
all 3988
all 3989
imp 3990 2202
imp 3991 89
imp 3992 89
imp 232 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 1718 1623
imp 4002 89
imp 4003 89
imp 232 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
* 1 569
= 5 4013
imp 4014 89
imp 4012 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4001 4020
imp 3078 974
imp 4022 89
imp 4023 89
imp 232 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
* 1 576
= 5 4033
imp 4034 89
imp 2978 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4032 4040
all 4041
spec 1046 127 1430
spec 4042 5 4043
spec 4021 1 4044
mp 3822 4045 1430
+ 780 2178
= 169 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 1660
all 4052
all 4053
* 569 127
s 4055
+ 4056 1
+ 576 620
s 4058
* 4059 5
s 4060
= 4057 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 4055
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 89
imp 4054 4075
imp 4076 89
imp 4077 89
imp 232 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
+ 1644 2736
= 169 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 1715
all 4092
all 4093
s 3823
* 4095 5
s 4096
= 722 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 112
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4094 4111
imp 4112 89
imp 4113 89
imp 232 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
* 311 252
* 2608 569
= 4124 1
* 112 2728
* 127 915
= 4127 1812
refl 5
law 4129
subst 1797 5 2728 1430 4130
refl 4126
law 4132
subst 4128 2728 5 4131 4133
* 1 854
= 1 4127
= 4127 1
* 1036 252
* 2499 1
* 5 1812
= 4139 4140
spec 86 1 1430
spec 85 112 4142
spec 4141 252 4143
= 4124 4013
* 1 127
= 1812 4146
spec 66 112 1430
spec 4147 1 4148
refl 4123
law 4150
subst 4145 311 1036 4149 4151
= 1 4124
* 2608 1
* 127 59
= 4154 4155
* 252 5
* 4157 1
* 252 59
= 4158 4159
all 4160
spec 86 112 1430
spec 4161 1 4162
spec 4156 252 4163
subst 4153 4123 4126 4164 4151
subst 4137 4123 4138 4152 4165
subst 4137 4138 4135 4144 4166
subst 4136 4126 4135 4167 4133
subst 4125 4138 4135 4144 4152
subst 4125 4135 4126 4168 4169
subst 4125 4126 148 4134 4170
imp 568 1715
all 4172
all 4173
* 3359 780
s 4175
+ 4176 1
= 4177 1321
imp 4178 89
all 4179
imp 4180 89
+ 1326 4175
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
imp 4189 89
imp 4174 4190
imp 4191 89
imp 4192 89
imp 232 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
s 133
+ 127 168
+ 252 112
s 4204
= 4205 1
+ 17 127
+ 51 4207
+ 252 356
= 1 4209
= 4209 1
+ 51 17
+ 127 4212
+ 51 112
+ 252 4214
= 4215 1
+ 51 133
+ 51 4204
= 4218 289
+ 1 252
= 3130 4220
spec 15 127 1430
spec 4221 17 4222
refl 4217
law 4224
subst 4219 133 4207 4223 4225
+ 252 289
+ 51 3130
= 4227 4228
+ 569 8
+ 5 3162
= 4230 4231
all 4232
spec 34 127 1430
spec 4233 51 4234
spec 4229 17 4235
subst 4216 4217 4208 4226 4236
= 4209 3130
= 356 1
+ 1 112
= 113 4240
spec 15 17 1430
spec 4241 51 4242
+ 112 51
= 1 4244
= 4244 1
s 3970
= 4247 193
refl 2547
law 4249
subst 4248 2546 17 3973 4250
addS 17 0
law 4252
subst 4246 2547 168 4251 4253
refl 2541
law 4255
subst 4245 2541 168 4254 4256
subst 4239 2541 4212 4243 4257
refl 4203
law 4259
subst 4238 168 4212 4258 4260
subst 4211 4213 4208 4237 4261
subst 4210 4203 4208 4262 4260
+ 4207 51
+ 112 252
+ 4265 51
= 4266 1
+ 51 127
+ 17 4268
+ 112 289
+ 51 113
= 4270 4271
+ 127 8
+ 5 128
= 4273 4274
all 4275
spec 34 17 1430
spec 4276 51 4277
spec 4272 127 4278
+ 127 51
+ 17 4280
+ 252 51
+ 112 4282
= 4283 113
spec 4221 51 4222
refl 4281
law 4286
subst 4284 4280 4268 4285 4287
+ 4265 1
+ 112 3130
= 4289 4290
+ 127 5
+ 4292 1
= 4293 4273
all 4294
spec 23 17 1430
spec 4295 127 4296
spec 4291 51 4297
subst 4267 4281 4269 4288 4298
subst 4267 4269 4208 4279 4299
s 4207
= 1 4266
+ 4207 0
s 4303
+ 4265 0
s 4305
= 4306 193
add0 4207
law 4308
refl 4304
law 4310
subst 4307 4303 4207 4309 4311
addS 4207 0
law 4313
subst 4267 4304 4301 4312 4314
refl 4264
law 4316
subst 4302 4264 4301 4315 4317
= 4205 193
refl 4202
law 4320
subst 4319 133 4207 4223 4321
subst 4206 4301 4264 4318 4322
subst 4206 4264 4208 4300 4323
subst 4206 4208 4203 4263 4324
+ 780 576
= 169 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 1660
all 4331
all 4332
+ 576 252
s 4334
* 4335 5
s 4336
= 3331 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 2582
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
imp 4350 89
imp 4333 4351
imp 4352 89
imp 4353 89
imp 232 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
+ 1644 747
= 169 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 1715
all 4368
all 4369
s 1121
* 4371 5
s 4372
= 722 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 112
= 17 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
imp 4386 89
imp 4370 4387
imp 4388 89
imp 4389 89
imp 232 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
s 4363
= 169 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 1715
all 4404
all 4405
s 4371
* 4407 5
s 4408
= 3081 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 3079
= 17 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
imp 4422 89
imp 4406 4423
imp 4424 89
imp 4425 89
imp 232 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4398 4434
imp 850 2933
all 4436
all 4437
* 112 1644
s 4439
+ 4440 1
= 4441 859
imp 4442 89
all 4443
imp 4444 89
+ 864 4439
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4438 4454
imp 4455 89
imp 4456 89
imp 232 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 3305 4465
all 4466
spec 887 252 1430
spec 4467 133 4468
spec 4435 311 4469
= 3541 4373
imp 4471 89
all 4472
imp 4473 89
+ 4378 3539
= 17 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
imp 4482 89
imp 4370 4483
imp 4484 89
imp 4485 89
imp 232 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4012 4494
spec 4495 1 1430
mp 1688 4496 1430
mp 4362 4470 4497
subst 4201 4202 4203 4325 4498
subst 4122 4123 148 4171 4499
intro 4500
mp 3982 1430 1430
intro 4502
intro 4503
mp 3984 1430 4504
intro 4505
dne 4506
mp 3982 4501 4507
intro 4508
mp 1688 1430 1430
intro 4510
intro 4511
mp 3984 1430 4512
intro 4513
dne 4514
mp 1688 4509 4515
intro 4516
mp 3985 4517 1430
mp 4086 1430 4518
intro 4519
gen 4520
mp 3987 4046 4521
intro 4522
dne 4523
intro 4524
gen 4525
intro 4526
gen 4527
mp 3863 3981 4528
intro 4529
gen 4530
gen 4531
gen 4532
mp 1167 3808 4533
intro 4534
imp 2182 1005
all 4536
all 4537
= 619 2188
imp 4539 89
all 4540
imp 4541 89
+ 2193 127
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4542 4548
imp 4549 89
imp 4550 89
imp 4538 4551
imp 4552 89
imp 4553 89
imp 232 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4538 2202
imp 4563 89
imp 4564 89
imp 232 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 104
imp 4562 4574
all 4575
all 4576
imp 1088 4577
all 4578
= 619 219
imp 4580 89
all 4581
imp 4582 89
+ 224 127
= 17 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4583 4589
imp 4590 89
imp 4591 89
imp 2083 4592
imp 4593 89
imp 4594 89
imp 232 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 2094 104
imp 4603 4604
all 4605
all 4606
ind 1088
mp 2094 2111 1430
subst 1400 1 51 4609 3274
spec 2109 5 2110
mp 4603 4611 1430
subst 1465 51 1 4610 4612
intro 4613
intro 4614
gen 4615
gen 4616
mp 4607 4608 4617
= 17 4146
imp 4619 89
imp 1634 4620
imp 4621 89
imp 4622 89
all 4623
= 722 2749
imp 4625 89
all 4626
imp 4627 89
+ 2754 112
= 17 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
imp 4636 89
imp 2743 4637
imp 4638 89
imp 4639 89
imp 232 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 2680 3983
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4648 4653
imp 850 1660
all 4655
all 4656
imp 4657 974
imp 4658 89
imp 4659 89
imp 232 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 1743 4015
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4668 4673
all 4674
spec 1046 112 1430
spec 4675 17 4676
spec 4654 5 4677
mp 4562 4678 1430
= 17 2728
imp 4680 89
imp 2680 4681
imp 4682 89
imp 4683 89
all 4684
= 619 2749
imp 4686 89
all 4687
imp 4688 89
+ 2754 127
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 4697 89
imp 2743 4698
imp 4699 89
imp 4700 89
imp 232 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
= 722 2796
imp 4710 89
all 4711
imp 4712 89
+ 2801 112
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 4721 89
imp 2790 4722
imp 4723 89
imp 4724 89
imp 232 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 3173 3398
imp 4734 89
imp 4735 89
imp 232 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 4015
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4733 4749
spec 4042 112 4043
spec 4750 5 4751
mp 4709 4752 1430
= 112 17
= 127 1
* 17 569
= 4756 1
mp 4680 1430 1430
intro 4758
intro 4759
mp 4682 1430 4760
intro 4761
dne 4762
subst 1800 17 2728 4763 1862
= 4756 4013
= 619 2655
imp 4766 89
all 4767
imp 4768 89
+ 2660 127
= 17 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
imp 4777 89
imp 2653 4778
imp 4779 89
imp 4780 89
imp 232 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
= 1502 3175
imp 4790 89
all 4791
imp 4792 89
+ 3180 252
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 3173 4802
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
imp 4744 1465
imp 4813 4814
imp 3662 104
imp 3243 4816
all 4817
spec 4818 5 1430
spec 4815 1 4819
= 112 253
imp 4821 89
imp 4789 4822
mp 4789 1430 1430
intro 4824
intro 4825
mp 4823 1430 4826
intro 4827
dne 4828
mp 4789 4820 4829
mp 2680 1430 1430
intro 4831
intro 4832
mp 4682 1430 4833
intro 4834
dne 4835
mp 2680 4830 4836
refl 253
law 4838
subst 4765 5 1 4837 4839
subst 4757 2728 17 4764 4840
mp 4821 1430 1430
intro 4842
intro 4843
mp 4823 1430 4844
intro 4845
dne 4846
subst 4755 253 17 4841 4847
mp 4754 1430 4848
intro 4849
gen 4850
mp 4685 4753 4851
intro 4852
dne 4853
mp 37 1430 4854
intro 4855
gen 4856
mp 4624 4679 4857
intro 4858
dne 4859
intro 4860
intro 4861
gen 4862
gen 4863
intro 4864
gen 4865
mp 4579 4618 4866
gen 4867
mp 1090 4535 4868
intro 4869
+ 148 1
= 4871 17
imp 4872 89
all 4873
imp 4874 89
= 113 148
imp 4876 89
all 4877
imp 4878 89
= 128 146
imp 4880 89
all 4881
imp 4882 89
= 147 5
imp 4884 89
all 4885
imp 4886 89
imp 4887 692
imp 4883 4888
= 3130 17
imp 4890 89
all 4891
imp 4892 89
= 3130 5
imp 4894 89
all 4895
imp 4896 89
imp 108 4897
imp 4893 4898
all 4899
spec 125 17 1430
spec 4900 70 4901
spec 4889 5 4902
= 128 2608
imp 4904 89
all 4905
imp 4906 89
imp 302 4907
spec 332 17 1430
spec 4908 1 4909
spec 1773 1 1774
spec 97 1 1430
mp 97 4911 4912
subst 191 0 1 1430 1779
mp 191 1430 4914
intro 4915
mp 1771 4913 4916
mp 302 4910 4917
mp 4879 4903 4918
= 148 1
imp 4920 4887
spec 110 70 1430
spec 4921 5 4922
mp 1053 4923 1430
mp 4875 4919 4924
intro 4925
* 17 0
mul0 17
law 4928
= 148 311
refl 70
law 4931
subst 4930 1 0 1430 4932
subst 4920 4927 0 4929 4933
= 1 148
subst 4935 70 5 1430 4932
subst 1465 70 0 4934 4936
mp 1456 1430 4937
intro 4938
mp 192 4926 4939
mp 117 1430 4940
intro 4941
gen 4942
mp 1055 1430 4943
intro 4944
dne 4945
intro 4946
intro 4947
gen 4948
gen 4949
mp 1060 4870 4950
intro 4951
imp 985 302
all 4953
imp 1049 4954
all 4955
imp 957 302
all 4957
ind 1049
imp 2094 958
spec 960 5 1430
spec 4960 1 4961
mp 957 4962 1430
subst 1400 1 51 4963 3274
spec 92 51 1430
subst 302 51 1 4964 4965
intro 4966
gen 4967
mp 4958 4959 4968
= 5 4146
imp 4970 89
imp 1634 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4573 4976
imp 3987 89
imp 3822 4978
all 4979
spec 1046 17 1430
spec 4980 5 4981
spec 4977 1 4982
mp 985 4983 1430
mp 1037 1430 1430
intro 4985
intro 4986
mp 1039 1430 4987
intro 4988
dne 4989
subst 1797 5 1036 4990 4130
spec 309 1 1430
spec 308 112 4992
imp 1634 302
spec 4994 1 1430
mp 1035 1430 1430
intro 4996
intro 4997
mp 1039 1430 4998
intro 4999
dne 5000
mp 1035 4995 5001
mp 302 4993 5002
mp 417 5003 1430
subst 302 1036 5 4991 5004
mp 298 1430 5005
intro 5006
gen 5007
mp 1042 4984 5008
intro 5009
dne 5010
intro 5011
gen 5012
intro 5013
gen 5014
mp 4956 4969 5015
intro 5016
gen 5017
mp 1052 4952 5018
intro 5019
imp 4624 89
= 112 2728
imp 5022 89
imp 2680 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
* 620 17
s 5029
= 7 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 5
= 112 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
imp 5043 89
all 5044
= 252 244
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 242 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
all 5055
spec 393 5 1430
spec 5056 1 5057
spec 391 112 5058
= 127 4013
imp 5060 89
imp 4744 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
spec 5064 1 1430
= 127 225
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 223 5072
imp 5073 89
= 569 244
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 242 5079
imp 5080 89
= 569 1098
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 1097 5086
imp 5087 89
imp 5081 5088
imp 1171 5089
all 5090
all 5091
= 169 1176
imp 5093 89
all 5094
imp 5095 89
+ 1181 17
= 127 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 89
imp 5092 5105
imp 5106 89
imp 5107 89
imp 5074 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
spec 2678 17 1430
= 217 2504
imp 5115 89
all 5116
imp 5117 89
* 1 2504
+ 5119 51
= 112 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
* 256 127
s 5128
= 992 5129
imp 5130 89
all 5131
imp 5132 89
* 1 5129
+ 5134 990
= 252 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5133 5140
imp 5141 89
imp 804 5142
imp 989 5143
all 5144
all 5145
imp 5146 5044
imp 5147 89
imp 5148 89
imp 5127 5149
imp 5150 89
spec 5111 5 1430
mp 5127 1430 1430
= 722 2736
imp 5154 89
all 5155
imp 5156 89
= 7 441
imp 5158 89
all 5159
imp 5160 89
* 1 441
+ 5162 5
= 569 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
* 1977 252
s 5171
= 1093 5172
imp 5173 89
all 5174
imp 5175 89
* 1 5172
+ 5177 1091
= 569 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
imp 5170 5185
imp 5157 5186
* 256 569
s 5188
= 1647 5189
imp 5190 89
all 5191
imp 5192 89
* 1 5189
+ 5194 1645
= 576 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 5193 5200
imp 5201 89
imp 585 5202
imp 2787 5203
all 5204
spec 5205 5 1430
spec 5187 1 5206
= 3205 2178
imp 5208 89
all 5209
imp 5210 89
= 722 747
imp 5212 89
all 5213
imp 5214 89
+ 747 1
= 5216 5
imp 5217 89
all 5218
imp 5219 89
imp 5220 1491
imp 5215 5221
spec 2498 569 2500
spec 5222 846 5223
mp 989 5224 1430
spec 102 569 1430
mp 5211 5225 5226
mp 2182 5207 5227
mp 804 5228 1430
intro 5229
intro 5230
gen 5231
gen 5232
mp 5146 1430 5233
mp 5043 5234 1430
intro 5235
mp 5148 5153 5236
intro 5237
mp 5151 5152 5238
intro 5239
mp 5113 5114 5240
intro 5241
mp 2680 1430 5242
* 2186 17
s 5244
= 917 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 915
= 112 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
= 619 5245
imp 5259 89
all 5260
imp 5261 89
+ 5250 127
= 112 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
* 2747 112
s 5271
= 1502 5272
imp 5273 89
all 5274
imp 5275 89
* 1 5272
+ 5277 252
= 127 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5276 5283
imp 5284 89
= 7 5272
imp 5286 89
all 5287
imp 5288 89
+ 5277 5
= 127 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5289 5295
imp 5296 89
imp 5297 4755
imp 5285 5298
* 2794 127
s 5300
= 169 5301
imp 5302 89
all 5303
imp 5304 89
* 1 5301
+ 5306 17
= 252 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5305 5312
imp 5313 89
= 7 5301
imp 5315 89
all 5316
imp 5317 89
+ 5306 5
= 252 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5318 5324
imp 5325 89
imp 5326 104
imp 5314 5327
all 5328
= 169 441
imp 5330 89
all 5331
imp 5332 89
+ 5162 17
= 569 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
imp 5170 104
imp 5341 5342
all 5343
all 5344
= 576 519
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 517 5350
imp 5351 89
= 576 674
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 673 5357
imp 5358 89
imp 5359 104
imp 5352 5360
all 5361
all 5362
all 5363
spec 687 17 1430
spec 5364 5 5365
spec 5345 618 5366
spec 5329 112 5367
spec 5299 2728 5368
mp 5270 5369 1430
= 1502 620
imp 5371 89
all 5372
imp 5373 89
= 1555 846
imp 5375 89
all 5376
imp 5377 89
* 846 112
s 5379
= 7 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 5
= 127 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
= 817 5272
imp 5394 89
all 5395
imp 5396 89
+ 5277 815
= 127 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
imp 5393 5405
imp 5378 5406
imp 2182 5143
all 5408
spec 5409 127 1430
spec 5407 1 5410
spec 92 618 1430
mp 5374 5411 5412
mp 5043 5413 1430
mp 5258 5370 5414
mp 5022 5243 5415
intro 5416
mp 5025 5067 5417
intro 5418
mp 5066 1430 5419
intro 5420
gen 5421
mp 5045 5059 5422
intro 5423
dne 5424
intro 5425
mp 973 1430 1430
intro 5427
intro 5428
mp 975 1430 5429
intro 5430
dne 5431
mp 973 5426 5432
intro 5433
mp 853 1430 1430
intro 5435
intro 5436
mp 975 1430 5437
intro 5438
dne 5439
mp 853 5434 5440
intro 5441
mp 976 1430 1430
intro 5443
intro 5444
mp 978 1430 5445
intro 5446
dne 5447
mp 976 5442 5448
intro 5449
mp 232 1430 1430
intro 5451
intro 5452
mp 978 1430 5453
intro 5454
dne 5455
mp 232 5450 5456
intro 5457
mp 979 5458 1430
mp 5028 1430 5459
intro 5460
gen 5461
mp 981 1430 5462
intro 5463
dne 5464
mp 5021 1430 5465
intro 5466
gen 5467
mp 984 1430 5468
intro 5469
dne 5470
intro 5471
gen 5472
gen 5473
gen 5474
mp 1047 5020 5475
intro 5476
= 619 2504
imp 5478 89
all 5479
imp 5480 89
+ 5119 127
= 112 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5481 5487
imp 5488 89
= 7 2504
imp 5490 89
all 5491
imp 5492 89
+ 5119 5
= 112 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
= 112 1
imp 5501 5502
imp 5489 5503
= 169 2515
imp 5505 89
all 5506
imp 5507 89
* 1 2515
+ 5509 17
= 127 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
= 7 2515
imp 5518 89
all 5519
imp 5520 89
+ 5509 5
= 127 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
imp 5529 104
imp 5517 5530
all 5531
= 569 519
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 517 5537
imp 5538 89
= 569 674
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 673 5544
imp 5545 89
imp 5546 104
imp 5539 5547
all 5548
all 5549
all 5550
spec 687 5 1430
spec 5551 1 5552
spec 685 0 5553
spec 5532 17 5554
spec 5504 51 5555
mp 945 5556 1430
mp 232 5557 1430
intro 5558
mp 945 1430 1430
intro 5560
intro 5561
mp 947 1430 5562
intro 5563
dne 5564
mp 945 5559 5565
intro 5566
mp 933 1430 1430
intro 5568
intro 5569
mp 947 1430 5570
intro 5571
dne 5572
mp 933 5567 5573
intro 5574
mp 948 1430 1430
intro 5576
intro 5577
mp 950 1430 5578
intro 5579
dne 5580
mp 948 5575 5581
intro 5582
mp 950 1430 5453
intro 5584
dne 5585
mp 232 5583 5586
intro 5587
mp 951 5588 1430
mp 1433 1430 5589
intro 5590
gen 5591
mp 953 1430 5592
intro 5593
dne 5594
mp 1407 1430 5595
intro 5596
gen 5597
mp 956 1430 5598
intro 5599
dne 5600
intro 5601
gen 5602
gen 5603
mp 961 5477 5604
intro 5605
* 618 17
+ 5607 1
= 5608 148
imp 5609 89
all 5610
imp 5611 89
= 903 5607
imp 5613 89
all 5614
imp 5615 89
* 620 112
= 1131 5617
imp 5618 89
all 5619
imp 5620 89
+ 5617 1
= 5622 5
imp 5623 89
all 5624
imp 5625 89
= 1131 5
imp 5627 89
all 5628
imp 5629 89
imp 5626 5630
imp 5621 5631
= 4057 17
imp 5633 89
all 5634
imp 5635 89
= 4057 5
imp 5637 89
all 5638
imp 5639 89
imp 108 5640
imp 5636 5641
all 5642
s 148
spec 125 5644 1430
spec 5643 1320 5645
spec 5632 70 5646
+ 146 51
+ 5648 1
= 5649 5607
imp 5650 89
all 5651
imp 5652 89
= 903 5648
imp 5654 89
all 5655
imp 5656 89
+ 1129 51
= 1131 5658
imp 5659 89
all 5660
imp 5661 89
+ 5658 1
= 5663 5
imp 5664 89
all 5665
imp 5666 89
imp 5667 5630
imp 5662 5668
+ 148 51
spec 5643 5670 5645
spec 5669 1320 5671
= 5644 5670
= 902 1
imp 5674 5630
spec 110 5644 1430
spec 5675 5670 5676
* 5 112
+ 51 5678
= 1 5648
= 5648 1
+ 5678 51
* 17 127
+ 5683 1
+ 1 5683
= 5684 5685
spec 15 5678 1430
spec 5686 51 5687
+ 1 51
= 5648 5689
spec 4147 5 4148
refl 5670
law 5692
subst 5690 148 5678 5691 5693
subst 5681 5682 5679 5688 5694
subst 5680 5670 5679 5695 5693
s 5678
+ 5683 51
= 1 5698
= 5698 1
+ 5678 0
s 5701
+ 5683 0
s 5703
= 5704 193
add0 5678
law 5706
refl 5702
law 5708
subst 5705 5701 5678 5707 5709
addS 5678 0
law 5711
subst 5700 5702 5697 5710 5712
refl 5682
law 5714
subst 5699 5682 5697 5713 5715
= 902 193
refl 5644
law 5718
subst 5717 148 5678 5691 5719
subst 5674 5697 5682 5716 5720
subst 5674 5682 5679 5688 5721
subst 5674 5679 5670 5696 5722
mp 5673 5677 5723
mp 5657 5672 5724
+ 146 17
+ 5726 1
= 5727 5607
imp 5728 89
all 5729
imp 5730 89
= 5649 5726
imp 5732 89
all 5733
imp 5734 89
+ 1129 112
= 5663 5736
imp 5737 89
all 5738
imp 5739 89
+ 5736 1
= 5741 5
imp 5742 89
all 5743
imp 5744 89
imp 5745 5667
imp 5740 5746
+ 4055 51
+ 5748 1
= 5749 17
imp 5750 89
all 5751
imp 5752 89
= 5749 5
imp 5754 89
all 5755
imp 5756 89
imp 108 5757
imp 5753 5758
all 5759
+ 148 5
spec 125 5670 1430
spec 5760 5761 5762
spec 5747 1320 5763
= 147 146
imp 5765 89
all 5766
imp 5767 89
+ 1129 1
= 5769 1129
imp 5770 89
all 5771
imp 5772 89
+ 1129 5
= 5663 5774
imp 5775 89
all 5776
imp 5777 89
imp 302 5778
imp 5773 5779
+ 4055 1
= 5781 4055
imp 5782 89
all 5783
imp 5784 89
+ 4055 17
+ 5786 1
+ 4055 5
= 5787 5788
imp 5789 89
all 5790
imp 5791 89
imp 108 5792
imp 5785 5793
all 5794
* 576 252
+ 5796 1
= 5797 112
imp 5798 89
all 5799
imp 5800 89
+ 5796 17
+ 5802 1
= 5803 135
imp 5804 89
all 5805
imp 5806 89
imp 108 5807
imp 5801 5808
all 5809
all 5810
spec 144 148 1430
spec 5811 148 5812
spec 5795 51 5813
spec 5780 5 5814
spec 92 148 1430
mp 5768 5815 5816
mp 298 5817 1430
mp 5735 5764 5818
= 5761 1320
= 5726 1
imp 5821 5745
spec 110 5761 1430
spec 5822 1320 5823
+ 5 5678
= 1 5607
= 5607 1
* 4214 5
* 4268 17
= 5829 1
+ 218 148
+ 2503 146
= 5832 1
+ 5 148
+ 17 146
= 5835 25
refl 5834
law 5837
subst 5836 148 5678 5691 5838
+ 1 146
= 5832 5840
refl 5831
law 5842
subst 5841 218 5 2561 5843
subst 5833 5834 5825 5839 5844
* 4268 1
+ 55 1812
= 5846 5847
* 2534 1
+ 55 59
= 5849 5850
all 5851
spec 80 51 1430
spec 5852 112 5853
spec 5848 5 5854
subst 5830 5831 5825 5845 5855
* 1 17
= 5607 5857
= 618 1
+ 1 127
= 128 5860
spec 15 112 1430
spec 5861 51 5862
= 1 4280
= 4280 1
+ 127 0
s 5866
= 5867 193
add0 112
law 5869
refl 4247
law 5871
subst 5868 3970 112 5870 5872
addS 112 0
law 5874
subst 5865 4247 356 5873 5875
refl 4244
law 5877
subst 5864 4244 356 5876 5878
subst 5859 4244 4214 5863 5879
refl 1320
law 5881
subst 5858 356 4214 5880 5882
subst 5827 5828 5825 5856 5883
subst 5826 1320 5825 5884 5882
+ 5678 5
spec 5686 5 5687
= 5726 42
refl 5761
law 5889
subst 5888 148 5678 5691 5890
subst 5821 5886 5825 5887 5891
subst 5821 5825 1320 5885 5892
mp 5820 5824 5893
mp 5731 5819 5894
mp 5653 5725 5895
mp 5616 5647 5896
= 5622 2608
imp 5898 89
all 5899
imp 5900 89
imp 121 5901
imp 2782 5902
* 846 17
+ 5904 1
= 5905 4157
imp 5906 89
all 5907
imp 5908 89
imp 108 5909
imp 2847 5910
all 5911
* 2178 17
+ 5913 1
= 5914 148
imp 5915 89
all 5916
imp 5917 89
imp 108 5918
imp 2911 5919
all 5920
all 5921
spec 157 356 1430
spec 5922 17 5923
spec 5912 5 5924
spec 5903 1 5925
mp 901 5926 1430
mp 108 5927 1430
mp 5612 5897 5928
intro 5929
intro 5930
intro 5931
gen 5932
gen 5933
gen 5934
gen 5935
mp 914 5606 5936
intro 5937
imp 204 89
spec 616 1 1430
spec 615 5 5940
mp 5939 5941 1430
mp 186 1430 5942
intro 5943
dne 5944
intro 5945
gen 5946
gen 5947
mp 897 5938 5948
intro 5949
imp 985 89
all 5951
imp 5952 89
imp 891 5953
all 5954
imp 957 89
all 5956
imp 5957 89
ind 891
spec 5956 51 1430
mp 287 5960 2470
intro 5961
mp 5958 5959 5962
imp 4573 89
all 5964
imp 5965 89
spec 5964 5857 1430
s 2486
+ 5968 1
= 5969 2188
imp 5970 89
all 5971
imp 5972 89
+ 2193 2486
= 17 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5973 5979
imp 5980 89
imp 5981 89
imp 4538 5982
imp 5983 89
imp 5984 89
imp 232 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 1035 5993
* 112 576
s 5995
+ 5996 1
= 5997 859
imp 5998 89
all 5999
imp 6000 89
+ 864 5995
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6001 6007
imp 6008 89
imp 6009 89
imp 3811 6010
imp 6011 89
imp 6012 89
imp 232 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 1120 6021
all 6022
spec 887 17 1430
spec 6023 5 6024
spec 5994 1 6025
mp 845 6026 1430
mp 884 5967 6027
intro 6028
mp 5966 1430 6029
intro 6030
gen 6031
mp 890 1430 6032
intro 6033
dne 6034
intro 6035
gen 6036
mp 5955 5963 6037
gen 6038
mp 893 5950 6039
intro 6040
* 127 569
s 6042
+ 6043 1
= 6044 2188
imp 6045 89
all 6046
imp 6047 89
+ 2193 6042
= 17 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
imp 6056 89
imp 4538 6057
imp 6058 89
imp 6059 89
imp 232 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
* 252 576
s 6069
+ 6070 1
= 6071 2749
imp 6072 89
all 6073
imp 6074 89
+ 2754 6069
= 17 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6075 6081
imp 6082 89
imp 6083 89
imp 2743 6084
imp 6085 89
imp 6086 89
imp 232 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
= 7 438
imp 6096 89
all 6097
imp 6098 89
* 1 438
+ 6100 5
= 569 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
imp 6108 251
imp 2740 6109
all 6110
all 6111
imp 6112 89
imp 6083 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 585 251
imp 2787 6121
all 6122
all 6123
imp 6124 89
imp 4721 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
= 780 749
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 746 6138
imp 6139 89
imp 6140 251
imp 740 6141
all 6142
all 6143
imp 6144 89
imp 736 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
all 6153
all 6154
spec 772 5 1430
spec 6155 1 6156
spec 770 356 6157
spec 6133 5683 6158
* 569 747
s 6160
+ 6161 1
= 6162 2796
imp 6163 89
all 6164
imp 6165 89
+ 2801 6160
= 17 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6166 6172
imp 6173 89
imp 6174 89
imp 2790 6175
imp 6176 89
imp 6177 89
imp 232 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
* 576 780
s 6187
+ 6188 1
= 6189 2858
imp 6190 89
all 6191
imp 6192 89
+ 2863 6187
= 17 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 89
imp 2855 6202
imp 6203 89
imp 6204 89
imp 232 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
= 112 225
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 223 6218
imp 6219 89
= 252 1652
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 1651 6225
imp 6226 89
imp 5052 6227
imp 2787 6228
all 6229
all 6230
= 112 6167
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6166 6236
imp 6237 89
imp 6238 89
imp 6231 6239
imp 6240 89
imp 6241 89
imp 6220 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
spec 6211 5 1430
spec 6245 1 1430
= 217 2515
imp 6250 89
all 6251
imp 6252 89
+ 5509 51
= 127 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6253 6259
imp 6260 89
= 289 846
imp 6262 89
all 6263
imp 6264 89
= 289 2178
imp 6266 89
all 6267
imp 6268 89
= 7 2595
imp 6270 89
all 6271
imp 6272 89
* 1 2595
+ 6274 5
= 252 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6273 6280
imp 6281 89
imp 6282 5501
imp 6269 6283
spec 6111 0 1430
spec 6284 51 6285
spec 293 252 1430
mp 6265 6286 6287
mp 6261 6288 1430
mp 232 1430 6289
= 5 576
imp 6291 89
* 256 252
s 6293
= 1093 6294
imp 6295 89
all 6296
imp 6297 89
* 1 6294
+ 6299 1091
= 569 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6298 6305
imp 6306 89
+ 256 1
= 6308 2736
imp 6309 89
all 6310
imp 6311 89
+ 1977 1
= 6313 2783
imp 6314 89
all 6315
imp 6316 89
* 1977 569
s 6318
= 7 6319
imp 6320 89
all 6321
imp 6322 89
* 1 6319
+ 6324 5
= 576 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6323 6330
imp 6331 89
* 1977 127
s 6333
= 7 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 5
= 252 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
imp 6332 6347
imp 6317 6348
* 1 747
imp 756 6108
imp 2852 6351
all 6352
spec 6353 6 1430
spec 6349 6350 6354
= 6313 6
imp 6356 89
all 6357
imp 6358 89
imp 1491 6359
spec 175 6 1430
spec 6360 576 6361
mp 1171 6362 1430
mp 6312 6355 6363
= 722 780
imp 6365 89
all 6366
imp 6367 89
* 356 569
s 6369
= 7 6370
imp 6371 89
all 6372
imp 6373 89
* 1 6370
+ 6375 5
= 576 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6374 6381
imp 6382 89
= 1647 6319
imp 6384 89
all 6385
imp 6386 89
+ 6324 1645
= 576 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
imp 6383 6395
imp 6368 6396
* 256 576
s 6398
= 1702 6399
imp 6400 89
all 6401
imp 6402 89
* 1 6399
+ 6404 1700
= 747 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 6403 6410
imp 6411 89
imp 756 6412
imp 3170 6413
all 6414
spec 6415 5 1430
spec 6397 1 6416
mp 1171 6417 1430
all 6353
imp 2916 790
all 6420
all 6421
= 722 2783
imp 6423 89
all 6424
imp 6425 89
imp 681 6383
imp 6426 6427
imp 6422 6428
s 2917
= 169 6430
imp 6431 89
all 6432
imp 6433 89
* 168 780
s 6435
= 7 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 5
= 1644 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
imp 6449 756
imp 6434 6450
all 6451
all 6452
imp 6108 756
imp 2852 6454
imp 6453 6455
all 6456
* 168 1644
s 6458
= 7 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 5
= 1699 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
imp 6472 789
imp 568 6473
all 6474
all 6475
imp 585 789
imp 797 6477
imp 6476 6478
all 6479
all 6480
* 168 1699
s 6482
= 7 6483
imp 6484 89
all 6485
imp 6486 89
* 1 6483
+ 6488 5
= 2917 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6487 6494
imp 6495 89
= 1644 578
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 575 6501
imp 6502 89
imp 6496 6503
imp 568 6504
all 6505
all 6506
= 747 700
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 698 6512
imp 6513 89
imp 6514 6449
imp 797 6515
imp 6507 6516
all 6517
all 6518
all 6519
* 168 2917
s 6521
= 7 6522
imp 6523 89
all 6524
imp 6525 89
* 1 6522
+ 6527 5
= 2989 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6526 6533
imp 6534 89
imp 6535 585
imp 568 6536
all 6537
all 6538
imp 804 6472
imp 797 6540
imp 6539 6541
all 6542
all 6543
all 6544
all 6545
= 3454 782
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 779 6551
imp 6552 89
imp 6553 585
imp 568 6554
all 6555
all 6556
= 2917 578
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 575 6562
imp 6563 89
imp 804 6564
imp 797 6565
imp 6557 6566
all 6567
all 6568
all 6569
all 6570
all 6571
spec 813 252 1430
spec 6572 127 6573
spec 6546 112 6574
spec 6520 17 6575
spec 6481 2178 6576
spec 6457 5 6577
spec 6429 1 6578
mp 6419 6579 1430
mp 2740 6580 1430
mp 251 6581 1430
mp 6108 6418 6582
mp 6307 6364 6583
intro 6584
= 25 747
imp 6586 89
all 6587
imp 6588 89
imp 1465 89
imp 6590 1491
imp 121 6591
spec 210 5 1430
spec 6592 576 6593
= 722 6
imp 6595 89
all 6596
imp 6597 89
imp 6598 121
spec 325 5 1430
spec 6599 576 6600
mp 2740 6601 1430
mp 6589 6594 6602
mp 6292 6603 1430
mp 1171 6585 6604
mp 1105 1430 6605
intro 6606
* 17 1644
s 6608
+ 6609 1
s 6
* 6611 127
s 6612
= 6610 6613
imp 6614 89
all 6615
imp 6616 89
* 1 6613
+ 6618 6608
= 252 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6617 6624
imp 6625 89
subst 1797 5 576 1430 4130
* 2937 127
s 6628
= 1647 6629
imp 6630 89
all 6631
imp 6632 89
* 1 6629
+ 6634 1645
= 252 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6633 6640
imp 6641 89
* 2736 112
s 6643
= 7 6644
imp 6645 89
all 6646
imp 6647 89
* 1 6644
+ 6649 5
= 127 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6648 6655
imp 6656 89
= 2907 6644
imp 6658 89
all 6659
imp 6660 89
+ 6649 576
= 127 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6661 6667
imp 6668 89
+ 2736 1
* 2783 127
s 6671
= 6670 6672
imp 6673 89
all 6674
imp 6675 89
* 1 6672
+ 6677 747
= 252 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
= 7 6672
imp 6686 89
all 6687
imp 6688 89
+ 6677 5
= 252 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
= 576 1
imp 6697 6698
imp 6685 6699
* 2848 252
s 6701
= 169 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 17
= 569 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
= 7 6702
imp 6716 89
all 6717
imp 6718 89
+ 6707 5
= 569 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 104
imp 6715 6728
all 6729
= 169 6370
imp 6731 89
all 6732
imp 6733 89
+ 6375 17
= 576 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6734 6740
imp 6741 89
imp 6383 104
imp 6742 6743
all 6744
all 6745
= 747 519
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 517 6751
imp 6752 89
= 747 674
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 673 6758
imp 6759 89
imp 6760 104
imp 6753 6761
all 6762
all 6763
all 6764
spec 687 112 1430
spec 6765 17 6766
spec 6746 576 6767
spec 6730 569 6768
spec 6700 1 6769
* 2736 252
s 6771
= 2907 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 576
= 569 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
= 6670 2736
imp 6786 89
all 6787
imp 6788 89
+ 2783 1
= 6790 2783
imp 6791 89
all 6792
imp 6793 89
* 2783 569
s 6795
= 7 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 5
= 576 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6809 6697
imp 6794 6810
spec 6353 576 1430
spec 6811 569 6812
spec 92 2178 1430
mp 6789 6813 6814
mp 6785 6815 1430
mp 6669 6770 6816
= 169 482
imp 6818 89
all 6819
imp 6820 89
* 1 482
+ 6822 17
= 252 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6821 6828
imp 6829 89
subst 6830 5 576 1430 1430
mp 6657 6817 6831
subst 6642 569 1 6832 1430
subst 6626 576 5 6627 6833
mp 1105 1430 6834
intro 6835
mp 6292 6607 6836
intro 6837
dne 6838
intro 6839
intro 6840
gen 6841
gen 6842
mp 2743 1430 6843
mp 6083 6844 1430
intro 6845
mp 6086 6290 6846
intro 6847
mp 6089 6249 6848
intro 6849
mp 6247 6248 6850
intro 6851
intro 6852
mp 6112 1430 1430
intro 6854
intro 6855
mp 6114 1430 6856
intro 6857
dne 6858
mp 6112 6853 6859
intro 6860
mp 6083 1430 1430
intro 6862
intro 6863
mp 6114 1430 6864
intro 6865
dne 6866
mp 6083 6861 6867
intro 6868
mp 6115 6869 1430
mp 6213 1430 6870
intro 6871
gen 6872
mp 6117 1430 6873
intro 6874
dne 6875
mp 6186 1430 6876
intro 6877
gen 6878
mp 6120 6159 6879
intro 6880
dne 6881
intro 6882
mp 736 1430 1430
intro 6884
intro 6885
mp 835 1430 6886
intro 6887
dne 6888
mp 736 6883 6889
intro 6890
mp 833 1430 1430
intro 6892
intro 6893
mp 835 1430 6894
intro 6895
dne 6896
mp 833 6891 6897
intro 6898
mp 836 1430 1430
intro 6900
intro 6901
mp 838 1430 6902
intro 6903
dne 6904
mp 836 6899 6905
intro 6906
mp 838 1430 5453
intro 6908
dne 6909
mp 232 6907 6910
intro 6911
mp 839 6912 1430
mp 6095 1430 6913
intro 6914
gen 6915
mp 841 1430 6916
intro 6917
dne 6918
mp 6068 1430 6919
intro 6920
gen 6921
mp 844 1430 6922
intro 6923
dne 6924
intro 6925
gen 6926
gen 6927
gen 6928
mp 888 6041 6929
intro 6930
* 356 576
s 6932
= 7 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 5
= 747 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
imp 6946 89
all 6947
imp 789 89
all 6949
imp 6950 89
= 1644 244
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 242 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
all 6961
spec 393 569 1430
spec 6962 252 6963
spec 6951 5 6964
= 169 6933
imp 6966 89
all 6967
imp 6968 89
+ 6938 17
= 747 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6969 6975
imp 6976 89
* 618 747
s 6978
= 7 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 5
= 780 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
* 618 569
s 6993
= 169 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 17
= 576 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
= 7 6994
imp 7008 89
all 7009
imp 7010 89
+ 6999 5
= 576 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
imp 7019 104
imp 7007 7020
* 620 576
s 7022
= 169 7023
imp 7024 89
all 7025
imp 7026 89
* 1 7023
+ 7028 17
= 747 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7027 7034
imp 7035 89
= 7 7023
imp 7037 89
all 7038
imp 7039 89
+ 7028 5
= 747 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7040 7046
imp 7047 89
imp 7048 104
imp 7036 7049
all 7050
* 356 747
s 7052
= 169 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 17
= 780 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
= 7 7053
imp 7067 89
all 7068
imp 7069 89
+ 7058 5
= 780 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7070 7076
imp 7077 89
imp 7078 104
imp 7066 7079
all 7080
all 7081
= 1644 519
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 517 7087
imp 7088 89
= 1644 674
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 673 7094
imp 7095 89
imp 7096 104
imp 7089 7097
all 7098
all 7099
all 7100
spec 687 252 1430
spec 7101 127 7102
spec 7082 17 7103
spec 7051 1 7104
spec 7021 5 7105
= 722 127
imp 7107 89
all 7108
imp 7109 89
= 619 252
imp 7111 89
all 7112
imp 7113 89
imp 6992 7019
imp 7114 7115
imp 740 6450
all 7117
spec 7118 17 1430
spec 7116 1 7119
mp 7110 7120 1430
mp 6946 7121 1430
mp 5170 7106 7122
mp 5341 7123 1430
subst 6992 1 5 7124 1430
mp 6977 1430 7125
intro 7126
gen 7127
mp 6948 6965 7128
intro 7129
dne 7130
intro 7131
intro 7132
intro 7133
gen 7134
gen 7135
gen 7136
gen 7137
gen 7138
gen 7139
gen 7140
mp 814 6931 7141
intro 7142
imp 421 341
imp 302 7144
all 7145
+ 252 17
+ 7147 1
= 7148 5
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7146 7153
imp 7154 89
imp 7155 89
imp 302 7156
imp 7157 89
imp 7158 89
all 7159
+ 569 112
+ 7161 1
= 7162 5
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 344 7167
imp 7168 89
imp 7169 89
imp 302 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
spec 354 113 1430
spec 7175 5 7176
imp 789 251
imp 989 7178
all 7179
all 7180
imp 7181 89
imp 1072 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 756 707
imp 740 7191
all 7192
all 7193
imp 7194 89
all 7195
= 8 252
imp 7197 89
all 7198
imp 7199 89
imp 7200 341
imp 302 7201
all 7202
= 3162 5
imp 7204 89
all 7205
imp 7206 89
imp 789 707
imp 989 7208
all 7209
all 7210
imp 7211 89
all 7212
imp 7213 89
imp 7207 7214
imp 7203 7215
imp 302 7216
= 3205 5
imp 7218 89
all 7219
imp 7220 89
imp 6449 707
imp 568 7222
all 7223
all 7224
imp 7225 89
all 7226
imp 7227 89
imp 7221 7228
imp 344 7229
imp 302 7230
all 7231
= 1699 578
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 575 7237
imp 7238 89
imp 7239 707
imp 568 7240
all 7241
all 7242
imp 7243 89
all 7244
imp 7245 89
imp 5220 7246
imp 344 7247
imp 302 7248
all 7249
all 7250
spec 720 127 1430
spec 7251 112 7252
spec 7232 17 7253
spec 7217 1 7254
mp 302 7255 1430
mp 7146 7256 1430
= 3130 7147
imp 7258 89
all 7259
imp 7260 89
= 3162 7161
imp 7262 89
all 7263
imp 7264 89
imp 7166 7207
imp 7265 7266
= 3205 17
imp 7268 89
all 7269
imp 7270 89
imp 108 7221
imp 7271 7272
all 7273
spec 125 127 1430
spec 7274 4292 7275
spec 7267 1 7276
= 4292 4292
spec 7259 5 1430
refl 4292
law 7280
mp 7278 7279 7281
intro 7282
mp 7261 7277 7283
mp 7152 7284 1430
mp 4897 7257 7285
= 1502 1176
imp 7287 89
all 7288
imp 7289 89
+ 1181 252
= 17 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 7290 7296
imp 7297 89
imp 6449 251
imp 1171 7299
all 7300
all 7301
imp 7302 89
imp 7298 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
s 5617
= 619 7312
imp 7313 89
all 7314
imp 7315 89
* 1 7312
+ 7317 127
= 5 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7316 7323
imp 7324 89
= 127 6101
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 6099 7330
imp 7331 89
= 112 6101
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 6099 7337
imp 7338 89
imp 7332 7339
imp 989 7340
all 7341
all 7342
imp 7343 89
imp 7325 7344
imp 7345 89
imp 7346 89
all 7347
imp 7200 473
imp 302 7349
all 7350
= 8 569
imp 7352 89
all 7353
imp 7354 89
imp 7355 554
imp 302 7356
all 7357
* 846 127
s 7359
= 169 7360
imp 7361 89
all 7362
imp 7363 89
* 1 7360
+ 7365 17
= 5 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7364 7371
imp 7372 89
= 252 578
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 575 7378
imp 7379 89
imp 7380 592
imp 1171 7381
all 7382
all 7383
imp 7384 89
imp 7373 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 337 7390
imp 7358 7391
imp 550 7392
imp 337 425
imp 302 7394
all 7395
= 5 5334
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 5333 7401
imp 7402 89
= 569 749
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 746 7408
imp 7409 89
= 112 749
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 746 7415
imp 7416 89
imp 7410 7417
imp 568 7418
all 7419
all 7420
imp 7421 89
imp 7403 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 421 7427
imp 7396 7428
imp 417 7429
all 7430
spec 608 1 1430
spec 607 5 7432
spec 7431 112 7433
spec 7393 17 7434
mp 298 7435 1430
mp 7351 7436 1430
= 7162 17
imp 7438 89
all 7439
imp 7440 89
= 113 7161
imp 7442 89
all 7443
imp 7444 89
+ 576 127
= 128 7446
imp 7447 89
all 7448
imp 7449 89
+ 7446 1
= 7451 5
imp 7452 89
all 7453
imp 7454 89
imp 7455 692
imp 7450 7456
spec 4900 7147 4901
spec 7457 5 7458
+ 17 252
= 7460 7147
spec 7443 252 1430
spec 4241 252 4242
mp 7461 7462 7463
intro 7464
mp 7445 7459 7465
mp 7441 7466 1430
mp 117 7437 7467
= 1555 2655
imp 7469 89
all 7470
imp 7471 89
+ 2660 569
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
imp 6472 251
imp 2650 7481
all 7482
all 7483
imp 7484 89
imp 7480 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
spec 7491 1 1430
imp 789 7339
imp 989 7495
all 7496
all 7497
imp 7498 89
imp 7325 7499
imp 7500 89
spec 7306 17 1430
mp 7325 1430 1430
= 252 6376
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 6374 7508
imp 7509 89
= 127 6376
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 6374 7515
imp 7516 89
imp 7510 7517
imp 5215 7518
= 252 749
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 746 7524
imp 7525 89
imp 7410 7526
imp 2650 7527
all 7528
spec 7529 5 1430
spec 7519 1 7530
mp 989 7531 1430
* 356 780
s 7533
= 7 7534
imp 7535 89
all 7536
imp 7537 89
* 1 7534
+ 7539 5
= 1644 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7538 7545
imp 7546 89
imp 7547 7510
imp 5215 7548
imp 6472 7410
imp 2650 7550
all 7551
spec 7552 5 1430
spec 7549 1 7553
mp 989 7554 1430
mp 789 7555 1430
mp 7332 7532 7556
intro 7557
intro 7558
gen 7559
gen 7560
mp 7498 7503 7561
intro 7562
mp 7501 7502 7563
intro 7564
mp 7308 7494 7565
intro 7566
intro 7567
mp 7343 1430 1430
intro 7569
intro 7570
mp 7345 1430 7571
intro 7572
dne 7573
mp 7343 7568 7574
intro 7575
intro 7503
intro 7577
mp 7345 1430 7578
intro 7579
dne 7580
mp 7325 7576 7581
intro 7582
mp 7346 7583 1430
mp 7493 1430 7584
intro 7585
gen 7586
mp 7348 7468 7587
intro 7588
dne 7589
mp 7311 1430 7590
intro 7591
gen 7592
mp 7196 7286 7593
intro 7594
dne 7595
intro 7596
mp 7152 1430 1430
intro 7598
intro 7599
mp 7154 1430 7600
intro 7601
dne 7602
mp 7152 7597 7603
intro 7604
mp 7146 1430 1430
intro 7606
intro 7607
mp 7154 1430 7608
intro 7609
dne 7610
mp 7146 7605 7611
intro 7612
mp 7155 1430 1430
intro 7614
intro 7615
mp 7157 1430 7616
intro 7617
dne 7618
mp 7155 7613 7619
intro 7620
mp 302 1430 1430
intro 7622
intro 7623
mp 7157 1430 7624
intro 7625
dne 7626
mp 302 7621 7627
intro 7628
mp 7158 7629 1430
mp 7190 1430 7630
intro 7631
gen 7632
mp 7160 7177 7633
intro 7634
dne 7635
gen 7636
gen 7637
gen 7638
gen 7639
mp 773 7143 7640
intro 7641
= 169 127
imp 7643 89
all 7644
imp 7645 89
imp 756 7339
imp 7646 7647
all 7648
all 7649
imp 7650 89
all 7651
imp 7652 89
imp 337 7653
all 7654
spec 7654 5 1430
mp 2615 7656 2719
intro 7657
= 169 618
imp 7659 89
all 7660
imp 7661 89
imp 7662 7647
all 7663
all 7664
imp 7665 89
all 7666
imp 7667 89
imp 480 7668
imp 7654 7669
all 7670
imp 236 708
all 7672
all 7673
imp 7674 89
all 7675
imp 7676 89
imp 1845 7677
ind 7654
= 0 244
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 242 7684
imp 7685 89
imp 6108 7686
imp 236 7687
all 7688
all 7689
spec 7675 0 1430
= 169 17
imp 7692 89
all 7693
imp 7694 89
spec 181 5 1430
= 722 0
imp 7697 89
all 7698
imp 7699 89
imp 97 1491
imp 7700 7701
spec 2498 0 2500
spec 7702 5 7703
mp 236 7704 1430
mp 1845 7705 1847
mp 7695 7696 7706
intro 7707
dne 7708
intro 7709
intro 7710
gen 7711
gen 7712
mp 7690 7691 7713
intro 7714
intro 7715
mp 7678 7679 7716
mp 337 1430 1430
imp 789 592
imp 1973 7719
all 7720
all 7721
imp 7722 89
all 7723
imp 7724 89
imp 6383 89
all 7726
imp 756 89
all 7728
imp 7729 89
= 780 244
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 242 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
all 7740
spec 393 252 1430
spec 7741 127 7742
spec 7730 5 7743
imp 6449 7417
imp 850 7745
all 7746
all 7747
imp 7748 89
all 7749
imp 7750 89
* 618 252
s 7752
= 169 7753
imp 7754 89
all 7755
imp 7756 89
* 1 7753
+ 7758 17
= 5 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7757 7764
imp 7765 89
imp 7526 7417
imp 740 7767
all 7768
all 7769
imp 7770 89
imp 7766 7771
imp 7772 89
imp 7773 89
all 7774
= 59 569
imp 7776 89
all 7777
imp 7778 89
imp 7200 7779
imp 302 7780
all 7781
* 620 569
s 7783
= 169 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 17
= 5 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
= 569 782
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 779 7802
imp 7803 89
= 112 782
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 779 7809
imp 7810 89
imp 7804 7811
imp 989 7812
all 7813
all 7814
imp 7815 89
imp 7797 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7200 7821
imp 7782 7822
imp 1227 7823
= 59 576
imp 7825 89
all 7826
imp 7827 89
imp 337 7828
imp 302 7829
all 7830
= 5 6970
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 6969 7836
imp 7837 89
= 576 6442
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 6440 7843
imp 7844 89
= 112 6442
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 6440 7850
imp 7851 89
imp 7845 7852
imp 568 7853
all 7854
all 7855
imp 7856 89
imp 7838 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7355 7862
imp 7831 7863
imp 2778 7864
all 7865
= 747 578
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 575 7871
imp 7872 89
imp 7873 592
imp 568 7874
all 7875
all 7876
imp 7877 89
imp 564 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 337 7883
imp 557 7884
imp 550 7885
all 7886
all 7887
spec 608 5 1430
spec 7888 112 7889
spec 7866 17 7890
spec 7824 1 7891
mp 417 7892 1430
= 8 576
imp 7894 89
all 7895
imp 7896 89
imp 7897 7779
imp 302 7898
spec 7899 1 1430
mp 302 7900 1430
= 128 569
imp 7902 89
all 7903
imp 7904 89
= 25 252
imp 7906 89
all 7907
imp 7908 89
imp 4897 108
imp 7909 7910
spec 125 1 1430
spec 124 112 7912
spec 7911 252 7913
mp 421 7914 1430
mp 7905 7915 1430
mp 7355 7901 7916
intro 7917
intro 7918
gen 7919
mp 428 7893 7920
= 3205 127
imp 7922 89
all 7923
imp 7924 89
imp 5220 108
imp 6589 7926
spec 124 569 7912
spec 7927 112 7928
* 618 576
s 7930
= 7 7931
imp 7932 89
all 7933
imp 7934 89
* 1 7931
+ 7936 5
= 747 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
= 8 747
imp 7945 89
all 7946
imp 7947 89
imp 7944 7948
= 8 780
imp 7950 89
all 7951
imp 7952 89
imp 789 7953
all 7954
= 8 1644
imp 7956 89
all 7957
imp 7958 89
imp 6958 7959
all 7960
all 7961
spec 613 569 1430
spec 7962 252 7963
spec 7955 17 7964
spec 7949 1 7965
mp 6383 7966 1430
mp 7897 7929 7967
mp 7925 7968 1430
mp 421 7921 7969
imp 6472 7811
imp 2182 7971
all 7972
all 7973
imp 7974 89
all 7975
imp 7976 89
spec 7975 1 1430
= 5 252
imp 7979 89
= 722 576
imp 7981 89
all 7982
imp 7983 89
= 569 7071
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7070 7989
imp 7990 89
= 127 7071
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7070 7996
imp 7997 89
imp 7991 7998
imp 7984 7999
= 252 6442
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 6440 8005
imp 8006 89
imp 7845 8007
imp 1171 8008
all 8009
spec 8010 5 1430
spec 8000 1 8011
mp 740 8012 1430
* 356 1644
s 8014
= 7 8015
imp 8016 89
all 8017
imp 8018 89
* 1 8015
+ 8020 5
= 1699 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8019 8026
imp 8027 89
imp 8028 7991
imp 7984 8029
imp 6496 7845
imp 1171 8031
all 8032
spec 8033 5 1430
spec 8030 1 8034
mp 740 8035 1430
mp 6449 8036 1430
mp 7526 8013 8037
intro 8038
= 25 569
imp 8040 89
all 8041
imp 8042 89
spec 6592 252 6593
spec 6599 252 6600
mp 850 8045 1430
mp 8043 8044 8046
mp 7980 8047 1430
mp 740 8039 8048
mp 7417 1430 8049
intro 8050
* 6 747
s 8052
= 169 8053
imp 8054 89
all 8055
imp 8056 89
* 1 8053
+ 8058 17
= 127 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8057 8064
imp 8065 89
subst 1797 5 252 1430 4130
* 846 780
s 8068
= 7 8069
imp 8070 89
all 8071
imp 8072 89
* 1 8069
+ 8074 5
= 1644 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 8073 8080
imp 8081 89
* 2178 747
s 8083
= 7 8084
imp 8085 89
all 8086
imp 8087 89
* 1 8084
+ 8089 5
= 127 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8088 8095
imp 8096 89
= 619 8069
imp 8098 89
all 8099
imp 8100 89
+ 8074 127
= 1644 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8101 8107
imp 8108 89
* 2178 1644
s 8110
= 1502 8111
imp 8112 89
all 8113
imp 8114 89
* 1 8111
+ 8116 252
= 1699 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8115 8122
imp 8123 89
= 7 8111
imp 8125 89
all 8126
imp 8127 89
+ 8116 5
= 1699 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8128 8134
imp 8135 89
imp 8136 4755
imp 8124 8137
* 2736 1699
s 8139
= 169 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 17
= 2917 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
= 7 8140
imp 8154 89
all 8155
imp 8156 89
+ 8145 5
= 2917 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8157 8163
imp 8164 89
imp 8165 104
imp 8153 8166
all 8167
* 356 2917
s 8169
= 169 8170
imp 8171 89
all 8172
imp 8173 89
* 1 8170
+ 8175 17
= 2989 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8174 8181
imp 8182 89
= 7 8170
imp 8184 89
all 8185
imp 8186 89
+ 8175 5
= 2989 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
imp 8195 104
imp 8183 8196
all 8197
all 8198
= 3454 519
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 517 8204
imp 8205 89
= 3454 674
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 673 8211
imp 8212 89
imp 8213 104
imp 8206 8214
all 8215
all 8216
all 8217
spec 687 780 1430
spec 8218 747 8219
spec 8199 252 8220
spec 8168 112 8221
spec 8138 1 8222
mp 8109 8223 1430
mp 8082 8224 1430
subst 8097 112 1 8225 1430
intro 8226
* 6 1644
s 8228
= 169 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 17
= 1699 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
= 1 569
refl 252
law 8244
subst 8243 252 5 8067 8245
subst 8242 5 252 8246 1430
mp 8082 8227 8247
subst 8066 252 5 8067 8248
mp 7417 1430 8249
intro 8250
mp 7980 8051 8251
intro 8252
dne 8253
intro 8254
intro 8255
gen 8256
gen 8257
mp 7748 7978 8258
intro 8259
intro 8260
mp 7770 1430 1430
intro 8262
intro 8263
mp 7772 1430 8264
intro 8265
dne 8266
mp 7770 8261 8267
intro 8268
mp 7766 1430 1430
intro 8270
intro 8271
mp 7772 1430 8272
intro 8273
dne 8274
mp 7766 8269 8275
intro 8276
mp 7773 8277 1430
mp 7977 1430 8278
intro 8279
gen 8280
mp 7775 7970 8281
intro 8282
dne 8283
mp 7751 1430 8284
intro 8285
gen 8286
mp 7727 7744 8287
intro 8288
dne 8289
mp 7725 1430 8290
intro 8291
gen 8292
mp 7652 7718 8293
intro 8294
dne 8295
intro 8296
= 25 168
imp 8298 89
all 8299
imp 8300 89
imp 186 108
imp 8301 8302
spec 124 193 7912
spec 8303 17 8304
spec 102 1 1430
mp 102 8305 8306
mp 480 8307 1430
mp 337 8297 8308
intro 8309
intro 8310
gen 8311
mp 7671 7717 8312
mp 7655 7658 8313
intro 8314
intro 8315
intro 8316
gen 8317
gen 8318
gen 8319
gen 8320
mp 721 7642 8321
intro 8322
+ 527 5
= 8324 252
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 673 8329
imp 8330 89
+ 527 17
= 8332 252
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 517 8337
imp 8338 89
= 722 7753
imp 8340 89
all 8341
imp 8342 89
* 7753 1
+ 8344 112
= 8345 569
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
= 7 7753
imp 8353 89
all 8354
imp 8355 89
+ 8344 5
= 8357 569
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8356 8362
imp 8363 89
imp 8364 1465
imp 8352 8365
* 7784 1
+ 8367 17
= 8368 576
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 7788 8373
imp 8374 89
= 7 7784
imp 8376 89
all 8377
imp 8378 89
+ 8367 5
= 8380 576
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8379 8385
imp 8386 89
imp 8387 104
imp 8375 8388
all 8389
= 644 747
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 643 8395
imp 8396 89
= 362 747
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 360 8402
imp 8403 89
imp 8404 104
imp 8397 8405
all 8406
all 8407
spec 663 127 1430
spec 8408 237 8409
spec 8390 5 8410
spec 8366 1 8411
+ 7758 5
= 569 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8356 8418
imp 8419 89
imp 8420 8364
* 571 1
+ 8422 5
= 8423 576
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 575 8428
imp 8429 89
imp 585 8430
all 8431
= 747 244
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 242 8437
imp 8438 89
= 376 747
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 242 8444
imp 8445 89
imp 8439 8446
all 8447
all 8448
spec 668 127 1430
spec 8449 112 8450
spec 8432 17 8451
spec 8421 5 8452
mp 526 8453 1430
mp 8339 8412 8454
spec 8421 1 8452
mp 681 8456 1430
mp 8331 8455 8457
intro 8458
intro 8459
gen 8460
gen 8461
gen 8462
gen 8463
gen 8464
mp 688 8323 8465
intro 8466
mp 242 1430 1430
intro 8468
intro 8469
mp 250 1430 8470
intro 8471
dne 8472
mp 242 1430 8473
mp 248 1430 1430
intro 8475
intro 8476
mp 250 1430 8477
intro 8478
dne 8479
spec 8334 1 1430
* 485 5
+ 8482 17
= 8483 1
= 1 252
refl 127
law 8486
subst 8485 127 244 1430 8487
= 8483 42
= 527 518
spec 66 238 1430
spec 8490 1 8491
refl 376
law 8493
subst 8489 375 243 8492 8494
subst 8484 244 127 8488 8495
mp 377 8481 8496
intro 8497
mp 8336 1430 8498
intro 8499
gen 8500
mp 247 8480 8501
intro 8502
dne 8503
mp 380 8474 8504
intro 8505
intro 8506
gen 8507
gen 8508
gen 8509
gen 8510
mp 669 8467 8511
intro 8512
imp 630 89
all 8514
+ 625 17
= 626 8516
= 5860 4240
= 127 112
imp 8518 8519
= 4220 13
= 252 5
imp 8521 8522
all 8523
spec 46 112 1430
spec 8524 17 8525
spec 8520 625 8526
+ 5029 127
= 8528 1
= 569 1
* 620 1
+ 8531 112
+ 5029 112
= 8532 8533
spec 1467 1 1468
= 722 620
imp 8536 89
all 8537
imp 8538 89
= 619 846
imp 8540 89
all 8541
imp 8542 89
+ 1009 112
= 8544 569
+ 8531 127
= 8546 569
imp 8547 204
imp 8545 8548
imp 8543 8549
= 1502 2178
imp 8551 89
all 8552
imp 8553 89
+ 1175 127
= 8555 576
* 846 1
+ 8557 252
= 8558 576
imp 8559 204
imp 8556 8560
imp 8554 8561
all 8562
= 1555 2736
imp 8564 89
all 8565
imp 8566 89
+ 2654 252
= 8568 747
* 2178 1
+ 8570 17
= 8571 747
imp 8572 204
imp 8569 8573
imp 8567 8574
all 8575
all 8576
= 619 2783
imp 8578 89
all 8579
imp 8580 89
+ 3174 112
= 8582 780
* 2736 1
+ 8584 17
= 8585 780
imp 8586 204
imp 8583 8587
imp 8581 8588
all 8589
all 8590
all 8591
= 626 1644
= 629 1644
imp 8594 204
imp 8593 8595
imp 624 8596
all 8597
all 8598
all 8599
all 8600
spec 638 252 1430
spec 8601 127 8602
spec 8592 17 8603
spec 8577 112 8604
spec 8563 1 8605
spec 8550 5 8606
mp 8539 8607 1430
mp 630 8608 1430
mp 627 8609 1430
mp 108 8535 8610
= 1502 846
imp 8612 89
all 8613
imp 8614 89
= 8528 569
= 8532 569
imp 8617 337
imp 8616 8618
imp 8615 8619
= 1555 2178
imp 8621 89
all 8622
imp 8623 89
+ 1175 252
= 8625 576
+ 8557 127
= 8627 576
imp 8628 204
imp 8626 8629
imp 8624 8630
all 8631
= 2907 2736
imp 8633 89
all 8634
imp 8635 89
+ 2654 569
= 8637 747
imp 8638 8573
imp 8636 8639
all 8640
all 8641
spec 8592 112 8603
spec 8642 17 8643
spec 8632 5 8644
spec 8620 1 8645
mp 624 8646 1430
mp 627 8647 1430
mp 630 8648 1430
mp 204 8611 8649
subst 1797 5 1 8650 4130
subst 1400 1 5 8651 3274
refl 8516
law 8653
subst 8534 5 1 8652 8654
= 1 8544
refl 629
law 8657
subst 8656 629 252 1430 8658
subst 8530 629 8516 8655 8659
subst 8529 252 8516 8660 1430
mp 8517 8527 8661
mp 4754 1430 8662
intro 8663
gen 8664
mp 8515 1430 8665
intro 8666
dne 8667
mp 37 1430 8668
intro 8669
gen 8670
mp 647 1430 8671
intro 8672
dne 8673
intro 8674
mp 655 1430 1430
intro 8676
intro 8677
mp 657 1430 8678
intro 8679
dne 8680
mp 655 8675 8681
intro 8682
mp 360 1430 1430
intro 8684
intro 8685
mp 657 1430 8686
intro 8687
dne 8688
mp 360 8683 8689
intro 8690
mp 658 8691 1430
intro 8692
mp 648 1430 1430
intro 8694
intro 8695
mp 650 1430 8696
intro 8697
dne 8698
mp 648 8693 8699
intro 8700
mp 643 1430 1430
intro 8702
intro 8703
mp 650 1430 8704
intro 8705
dne 8706
mp 643 8701 8707
intro 8708
mp 651 8709 1430
intro 8710
intro 8711
gen 8712
gen 8713
gen 8714
gen 8715
mp 664 8513 8716
intro 8717
s 8528
+ 8719 1
= 8720 8528
imp 8721 89
all 8722
imp 8723 89
spec 181 626 1430
+ 8544 1
= 8726 8528
imp 8727 89
all 8728
imp 8729 89
= 8720 8544
imp 8731 89
all 8732
imp 8733 89
+ 5379 252
s 8735
+ 8736 1
+ 5904 127
= 8737 8738
imp 8739 89
all 8740
imp 8741 89
+ 8738 1
= 8743 5
imp 8744 89
all 8745
imp 8746 89
= 8737 5
imp 8748 89
all 8749
imp 8750 89
imp 8747 8751
imp 8742 8752
* 2178 127
+ 8754 569
s 8755
+ 8756 1
= 8757 17
imp 8758 89
all 8759
imp 8760 89
= 8757 5
imp 8762 89
all 8763
imp 8764 89
imp 108 8765
imp 8761 8766
all 8767
s 626
spec 125 8769 1430
spec 8768 629 8770
spec 8753 626 8771
+ 5029 620
+ 8773 1
= 8774 8544
imp 8775 89
all 8776
imp 8777 89
= 8720 8773
imp 8779 89
all 8780
imp 8781 89
+ 5379 846
= 8737 8783
imp 8784 89
all 8785
imp 8786 89
+ 8783 1
= 8788 5
imp 8789 89
all 8790
imp 8791 89
imp 8792 8751
imp 8787 8793
+ 625 618
spec 8768 8795 8770
spec 8794 629 8796
+ 5029 618
+ 8798 1
= 8799 8773
imp 8800 89
all 8801
imp 8802 89
= 8720 8798
imp 8804 89
all 8805
imp 8806 89
+ 5379 620
= 8737 8808
imp 8809 89
all 8810
imp 8811 89
+ 8808 1
= 8813 5
imp 8814 89
all 8815
imp 8816 89
imp 8817 8751
imp 8812 8818
+ 625 356
spec 8768 8820 8770
spec 8819 8795 8821
= 8769 8820
= 8719 1
imp 8824 8751
spec 110 8769 1430
spec 8825 8820 8826
= 1 8798
addS 625 112
law 8829
refl 8820
law 8831
subst 8828 8820 8769 8830 8832
mp 8823 8827 8833
mp 8807 8822 8834
+ 5029 1
= 8836 5029
imp 8837 89
all 8838
imp 8839 89
+ 5379 1
= 8841 5379
imp 8842 89
all 8843
imp 8844 89
+ 5379 5
= 8813 8846
imp 8847 89
all 8848
imp 8849 89
imp 1510 8850
imp 8845 8851
+ 8754 1
= 8853 8754
imp 8854 89
all 8855
imp 8856 89
+ 8754 17
+ 8858 1
+ 8754 5
= 8859 8860
imp 8861 89
all 8862
imp 8863 89
imp 108 8864
imp 8857 8865
all 8866
+ 6771 1
= 8868 112
imp 8869 89
all 8870
imp 8871 89
+ 6771 17
+ 8873 1
= 8874 135
imp 8875 89
all 8876
imp 8877 89
imp 108 8878
imp 8872 8879
all 8880
all 8881
spec 144 625 1430
spec 8882 625 8883
spec 8867 356 8884
spec 8852 618 8885
spec 92 625 1430
mp 8840 8886 8887
mp 624 8888 1430
mp 8803 8835 8889
mp 8782 8797 8890
+ 1009 1
= 8892 8544
imp 8893 89
all 8894
imp 8895 89
= 8774 1009
imp 8897 89
all 8898
imp 8899 89
= 8788 5904
imp 8901 89
all 8902
imp 8903 89
= 5905 5
imp 8905 89
all 8906
imp 8907 89
imp 8908 8792
imp 8904 8909
+ 8754 2178
+ 8911 1
= 8912 17
imp 8913 89
all 8914
imp 8915 89
= 8912 5
imp 8917 89
all 8918
imp 8919 89
imp 108 8920
imp 8916 8921
all 8922
spec 125 8795 1430
spec 8923 628 8924
spec 8910 629 8925
* 620 168
+ 8927 1
= 8928 1009
imp 8929 89
all 8930
imp 8931 89
= 8774 8927
imp 8933 89
all 8934
imp 8935 89
* 846 356
= 8788 8937
imp 8938 89
all 8939
imp 8940 89
+ 8937 1
= 8942 5
imp 8943 89
all 8944
imp 8945 89
imp 8946 8792
imp 8941 8947
* 618 6
spec 8923 8949 8924
spec 8948 628 8950
= 8795 8949
= 8773 1
imp 8953 8792
spec 110 8795 1430
spec 8954 8949 8955
= 1 8927
mulS 618 5
law 8958
refl 8949
law 8960
subst 8957 8949 8795 8959 8961
mp 8952 8956 8962
mp 8936 8951 8963
= 8942 1175
imp 8965 89
all 8966
imp 8967 89
imp 1491 8968
imp 5378 8969
= 2907 2178
imp 8971 89
all 8972
imp 8973 89
= 5914 2654
imp 8975 89
all 8976
imp 8977 89
imp 108 8978
imp 8974 8979
all 8980
= 6670 112
imp 8982 89
all 8983
imp 8984 89
* 2736 17
+ 8986 1
= 8987 148
imp 8988 89
all 8989
imp 8990 89
imp 108 8991
imp 8985 8992
all 8993
all 8994
spec 157 618 1430
spec 8995 618 8996
spec 8981 6 8997
spec 8970 1 8998
mp 5374 8999 5412
mp 186 9000 1430
mp 8932 8964 9001
mp 8900 8926 9002
= 629 629
spec 8894 17 1430
mp 9004 9005 8658
intro 9006
mp 8896 9003 9007
mp 8778 8891 9008
mp 8734 8772 9009
= 629 626
= 8544 1
imp 9012 8747
spec 110 629 1430
spec 9013 626 9014
= 1 8528
refl 626
law 9017
subst 9016 626 252 1430 9018
subst 9012 252 626 9019 1430
mp 9011 9015 9020
mp 8730 9010 9021
mp 8724 8725 9022
intro 9023
mp 186 9024 5942
intro 9025
dne 9026
intro 9027
intro 9028
intro 9029
gen 9030
gen 9031
gen 9032
gen 9033
gen 9034
gen 9035
mp 639 8718 9036
intro 9037
imp 1400 89
spec 210 1 1430
spec 209 5 9040
imp 345 337
spec 206 5 1430
spec 9042 1 9043
mp 200 9044 1430
mp 204 9041 9045
imp 1465 121
spec 110 5 1430
spec 9047 1 9048
subst 1400 1 5 1430 3274
mp 104 9049 9050
mp 108 1430 9051
intro 9052
mp 9039 9046 9053
intro 9054
gen 9055
gen 9056
mp 617 9038 9057
intro 9058
+ 5 243
= 9060 127
spec 7907 243 1430
* 5 485
+ 17 9063
= 9064 1
spec 2538 243 2539
subst 9065 244 127 8488 9066
mp 9061 9062 9067
intro 9068
mp 7909 1430 9069
intro 9070
gen 9071
mp 247 8480 9072
intro 9073
dne 9074
intro 9075
gen 9076
gen 9077
gen 9078
gen 9079
mp 614 9059 9080
intro 9081
= 7 127
imp 9083 89
all 9084
imp 9085 89
* 6 252
s 9087
* 9088 1
* 7753 17
s 9090
= 9089 9091
imp 9092 89
all 9093
imp 9094 89
imp 9086 9095
all 9096
imp 9097 89
all 9098
imp 204 425
imp 302 9100
all 9101
* 6 569
s 9103
* 9104 1
* 6370 17
s 9106
= 9105 9107
imp 9108 89
all 9109
imp 9110 89
imp 480 9111
all 9112
imp 9113 89
all 9114
imp 9115 89
imp 9102 9116
imp 417 9117
spec 499 17 1430
spec 9118 5 9119
mp 550 9120 1430
mp 557 9121 1430
+ 7758 112
= 5 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 8343 9128
imp 9129 89
imp 756 7417
imp 740 9131
all 9132
all 9133
imp 9134 89
imp 9130 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
s 8482
* 484 252
+ 9142 17
* 9141 9143
+ 252 9144
= 9145 519
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 517 9150
imp 9151 89
* 7784 112
s 9153
* 7783 576
+ 9155 127
* 9154 9156
+ 576 9157
= 9158 578
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 575 9163
imp 9164 89
imp 585 9165
imp 568 9166
all 9167
all 9168
imp 9169 89
imp 9152 9170
imp 9171 89
s 375
* 237 127
+ 9174 5
* 9173 9175
+ 127 9176
spec 9138 9177 1430
= 25 484
imp 9179 89
all 9180
imp 9181 89
imp 121 6598
spec 175 5 1430
spec 9183 237 9184
= 128 484
imp 9186 89
all 9187
imp 9188 89
= 25 127
imp 9190 89
all 9191
imp 9192 89
= 113 252
imp 9194 89
all 9195
imp 9196 89
imp 4897 121
imp 9197 9198
= 128 17
imp 9200 89
all 9201
imp 9202 89
imp 108 692
imp 9203 9204
all 9205
spec 125 5 1430
spec 9206 112 9207
spec 9199 237 9208
mp 9193 9209 1430
+ 2594 1
= 9211 484
imp 9212 89
all 9213
imp 9214 89
= 128 2594
imp 9216 89
all 9217
imp 9218 89
* 51 252
= 3130 9220
imp 9221 89
all 9222
imp 9223 89
+ 9220 1
= 9225 5
imp 9226 89
all 9227
imp 9228 89
imp 9229 4897
imp 9224 9230
= 3162 17
imp 9232 89
all 9233
imp 9234 89
imp 108 7207
imp 9235 9236
all 9237
spec 125 112 1430
spec 9238 2514 9239
spec 9231 237 9240
= 112 2514
imp 4755 4897
spec 110 112 1430
spec 9243 2514 9244
= 1 2594
spec 56 112 1430
refl 2514
law 9248
subst 9246 2514 112 9247 9249
mp 9242 9245 9250
mp 9219 9241 9251
= 128 127
imp 9253 89
all 9254
imp 9255 89
= 289 356
imp 9257 89
all 9258
imp 9259 89
= 289 618
imp 9261 89
all 9262
imp 9263 89
= 9225 625
imp 9265 89
all 9266
imp 9267 89
imp 4897 9268
imp 9264 9269
= 289 620
imp 9271 89
all 9272
imp 9273 89
+ 2503 1
= 9275 1009
imp 9276 89
all 9277
imp 9278 89
imp 108 9279
imp 9274 9280
all 9281
= 9275 148
imp 9283 89
all 9284
imp 9285 89
imp 108 9286
imp 550 9287
all 9288
all 9289
spec 157 51 1430
spec 9290 168 9291
spec 9282 112 9292
spec 9270 112 9293
spec 293 17 1430
mp 9260 9294 9295
spec 92 112 1430
mp 9256 9296 9297
mp 9215 9252 9298
mp 9189 9210 9299
mp 9182 9185 9300
mp 517 1430 9301
* 1 9175
+ 9303 127
* 9304 238
+ 9305 5
= 9177 9306
spec 9147 9304 1430
s 527
* 9309 9143
+ 252 9310
* 1 9143
+ 9312 252
* 9313 485
+ 9314 17
= 9311 9315
s 8344
* 7752 569
+ 9318 5
* 9317 9319
+ 569 9320
* 1 9319
+ 9322 569
* 9323 7753
+ 9324 5
= 9321 9325
all 9326
s 8367
* 7783 17
+ 9329 5
* 9328 9330
+ 17 9331
* 1 9330
+ 9333 17
* 9334 7784
+ 9335 5
= 9332 9336
all 9337
all 9338
spec 512 237 1430
spec 9339 127 9340
spec 9327 5 9341
spec 9316 1 9342
mp 9307 9308 9343
intro 9344
mp 9149 9302 9345
intro 9346
mp 9152 1430 9347
= 8422 9157
imp 9349 89
all 9350
imp 9351 89
* 6933 1
= 9353 5
imp 9354 89
all 9355
imp 9356 89
+ 747 5
= 9358 6970
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 6969 9363
imp 9364 89
imp 9357 9365
imp 6977 9366
+ 9318 112
* 9091 9368
= 169 6979
imp 9370 89
all 9371
imp 9372 89
+ 6984 17
= 780 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9373 9379
imp 9380 89
* 6979 1
= 9382 5
imp 9383 89
all 9384
imp 9385 89
+ 780 5
= 9387 9374
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9373 9392
imp 9393 89
imp 9386 9394
imp 9381 9395
all 9396
= 169 7534
imp 9398 89
all 9399
imp 9400 89
+ 7539 17
= 1644 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
* 7534 1
= 9410 5
imp 9411 89
all 9412
imp 9413 89
+ 1644 5
= 9415 9402
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9401 9420
imp 9421 89
imp 9414 9422
imp 9409 9423
all 9424
all 9425
= 1699 519
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 517 9431
imp 9432 89
+ 1699 5
= 9434 519
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 517 9439
imp 9440 89
imp 531 9441
imp 9433 9442
all 9443
all 9444
all 9445
spec 545 569 1430
spec 9446 252 9447
spec 9426 5 9448
spec 9397 1 9449
spec 9367 9369 9450
mp 585 9451 1430
= 8422 9154
imp 9453 89
all 9454
imp 9455 89
* 846 576
s 9457
* 9458 127
s 9459
= 9353 9460
imp 9461 89
all 9462
imp 9463 89
* 9460 5
= 9353 9465
imp 9466 89
all 9467
imp 9468 89
imp 9464 9469
= 9382 17
imp 9471 89
all 9472
imp 9473 89
= 9382 69
imp 9475 89
all 9476
imp 9477 89
imp 9474 9478
all 9479
spec 322 9088 1430
spec 9480 9091 9481
spec 9470 9368 9482
= 7 569
imp 9484 89
all 9485
imp 9486 89
* 6 576
s 9488
* 9489 1
= 9490 9460
imp 9491 89
all 9492
imp 9493 89
imp 9487 9494
spec 9495 5 1430
mp 568 9496 1430
mp 9456 9483 9497
mp 9352 9452 9498
intro 9499
intro 9500
gen 9501
gen 9502
mp 9169 9348 9503
intro 9504
mp 9172 9178 9505
intro 9506
mp 9140 1430 9507
intro 9508
gen 9509
mp 9099 9122 9510
intro 9511
dne 9512
intro 9513
intro 9514
intro 9515
gen 9516
gen 9517
gen 9518
gen 9519
mp 609 9082 9520
intro 9521
mp 517 1430 1430
intro 9523
intro 9524
mp 525 1430 9525
intro 9526
dne 9527
mp 517 1430 9528
mp 523 1430 1430
intro 9530
intro 9531
mp 525 1430 9532
intro 9533
dne 9534
+ 569 17
= 9536 9123
imp 9537 89
all 9538
imp 9539 89
= 8344 17
imp 9541 89
all 9542
+ 576 112
+ 7789 127
= 9544 9545
imp 9546 89
all 9547
imp 9548 89
* 8 7753
+ 9550 112
= 9536 9551
spec 9547 8 1430
* 18 7784
+ 9554 127
= 4240 9555
* 5 7753
+ 9557 112
= 1 576
refl 569
law 9560
subst 9559 569 9558 1430 9561
* 17 7784
+ 9563 127
+ 9564 1
= 9565 9555
* 7784 5
= 1 9567
refl 8344
law 9569
subst 9568 8344 17 1430 9570
subst 1800 17 8344 9571 1862
+ 9564 9567
= 9573 1
* 127 252
* 1 9575
* 5 9575
+ 253 112
+ 9577 9578
+ 5 9579
+ 2728 9580
+ 9576 9581
+ 1 9582
= 1 9555
= 9555 1
+ 9577 253
+ 5 9586
+ 2728 9587
+ 9576 9588
+ 1 9589
+ 9590 112
* 252 569
* 5 9592
* 17 9592
+ 9594 4756
+ 17 9595
+ 915 9596
+ 9593 9597
+ 5 9598
+ 9599 127
= 9600 1
+ 9589 112
+ 1 9602
+ 9598 127
+ 5 9604
= 9605 8
= 9604 1
+ 9588 112
+ 9576 9608
+ 9597 127
+ 9593 9610
+ 9593 1
= 9611 9612
= 9610 1
+ 9587 112
+ 2728 9615
+ 9596 127
+ 915 9617
+ 915 1
= 9618 9619
= 9617 1
+ 9586 112
+ 5 9622
+ 9595 127
+ 17 9624
= 9625 25
+ 9595 1
+ 4756 1
+ 9594 9628
= 9627 9629
* 569 576
* 112 9631
+ 9632 5
+ 9633 1
+ 9632 8
= 9634 9635
all 9636
spec 23 9577 1430
spec 9637 253 9638
spec 9630 112 9639
refl 9623
law 9641
subst 9626 9622 9579 9640 9642
+ 9596 1
+ 17 9627
= 9644 9645
+ 112 8
= 159 9647
all 9648
spec 23 5 1430
spec 9649 9586 9650
spec 9646 112 9651
subst 9621 9623 9580 9643 9652
refl 9616
law 9654
subst 9620 9615 9580 9653 9655
+ 9597 1
+ 915 9644
= 9657 9658
* 17 576
+ 9660 5
+ 9661 1
+ 9660 8
= 9662 9663
all 9664
spec 23 2728 1430
spec 9665 9587 9666
spec 9659 112 9667
subst 9614 9616 9581 9656 9668
refl 9609
law 9670
subst 9613 9608 9581 9669 9671
+ 9598 1
+ 9593 9657
= 9673 9674
* 17 9631
+ 9676 5
+ 9677 1
+ 9676 8
= 9678 9679
all 9680
spec 23 9576 1430
spec 9681 9588 9682
spec 9675 112 9683
subst 9607 9609 9582 9672 9684
refl 9603
law 9686
subst 9606 9602 9582 9685 9687
+ 9599 1
+ 5 9673
= 9689 9690
spec 23 1 1430
spec 22 9589 9692
spec 9691 112 9693
subst 9601 9603 9583 9688 9694
= 9555 5860
= 9554 1
+ 9575 252
+ 51 9698
* 13 9699
+ 5 17
+ 9592 569
+ 51 9702
* 9701 9703
= 9704 1
+ 9576 2728
+ 1 9706
+ 9707 9587
+ 9593 915
+ 5 9709
+ 9710 9596
= 9711 1
+ 9706 9587
+ 1 9713
+ 9709 9596
+ 5 9715
= 9716 8
+ 9709 1
+ 9593 9619
= 9718 9719
spec 9681 2728 9682
spec 9720 9587 9721
refl 9714
law 9723
subst 9717 9713 9589 9722 9724
+ 9710 1
+ 5 9718
= 9726 9727
spec 22 9706 9692
spec 9728 9587 9729
subst 9712 9714 9590 9725 9730
* 1 9699
* 5 9699
+ 9732 9733
* 5 9703
* 17 9703
+ 9735 9736
= 9737 1
+ 9707 9733
+ 9710 9736
= 9740 9726
= 9736 1
* 5 9698
+ 1301 9743
* 17 51
* 17 9702
+ 9745 9746
= 9747 1
+ 5 9743
+ 17 9746
= 9750 25
+ 9592 1
* 17 9752
+ 9594 70
= 9753 9754
* 112 8
+ 148 311
= 9756 9757
all 9758
spec 74 5 1430
spec 9759 9575 9760
spec 9755 252 9761
refl 9749
law 9763
subst 9751 9743 9586 9762 9764
+ 1 9746
= 9747 9766
refl 9744
law 9768
subst 9767 1301 5 3965 9769
subst 9748 9749 9587 9765 9770
* 17 289
+ 9745 70
= 9772 9773
spec 9759 51 9760
spec 9774 9698 9775
subst 9742 9744 9587 9771 9776
refl 9739
law 9778
subst 9741 9733 9587 9777 9779
+ 1 9736
= 9737 9781
= 9735 1
* 1 9698
+ 52 9784
* 5 9702
+ 1301 9786
= 9787 1
+ 1 9784
+ 5 9786
= 9790 8
* 5 9752
+ 9593 59
= 9792 9793
spec 74 1 1430
spec 73 9575 9795
spec 9794 252 9796
refl 9789
law 9798
subst 9791 9784 9706 9797 9799
+ 1 9786
= 9787 9801
spec 53 1 1430
refl 9785
law 9804
subst 9802 52 1 9803 9805
subst 9788 9789 9707 9800 9806
* 5 289
+ 1301 59
= 9808 9809
spec 73 51 9795
spec 9810 9698 9811
subst 9783 9785 9707 9807 9812
refl 9734
law 9814
subst 9782 9732 9707 9813 9815
subst 9738 9739 9708 9780 9816
* 9701 1
+ 59 70
= 9818 9819
spec 80 1 1430
spec 79 5 9821
spec 9820 9699 9822
subst 9705 9734 9708 9817 9823
subst 9705 9708 9590 9731 9824
* 13 7753
* 9701 7784
= 9827 9818
= 7784 1
+ 9698 51
+ 9702 51
= 9831 1
+ 51 252
+ 9575 9833
+ 9592 289
+ 51 9752
= 9835 9836
+ 9631 8
+ 9631 1
+ 5 9839
= 9838 9840
all 9841
spec 34 9575 1430
spec 9842 51 9843
spec 9837 252 9844
+ 9575 4282
+ 569 51
+ 9592 9847
= 9848 9752
+ 1 569
= 3162 9850
spec 15 252 1430
spec 9851 51 9852
refl 9846
law 9854
subst 9849 4282 9833 9853 9855
+ 9702 1
+ 9592 3162
= 9857 9858
+ 9631 5
+ 9860 1
= 9861 9838
all 9862
spec 23 9575 1430
spec 9863 252 9864
spec 9859 51 9865
subst 9832 9846 9834 9856 9866
subst 9832 9834 9699 9845 9867
s 9698
= 1 9831
+ 9698 0
s 9871
+ 9702 0
s 9873
= 9874 193
add0 9698
law 9876
refl 9872
law 9878
subst 9875 9871 9698 9877 9879
addS 9698 0
law 9881
subst 9832 9872 9869 9880 9882
refl 9830
law 9884
subst 9870 9830 9869 9883 9885
= 7784 193
= 7783 1
* 4268 252
* 9833 569
= 9890 1
+ 252 9575
spec 9851 9575 9852
+ 9220 9575
* 51 569
+ 9895 9592
+ 1 9592
= 9896 9897
spec 56 252 1430
refl 9894
law 9900
subst 9898 9220 252 9899 9901
* 9833 1
+ 55 2727
= 9903 9904
spec 5852 127 5853
spec 9905 252 9906
subst 9891 9894 9892 9902 9907
subst 9891 9892 9698 9893 9908
= 7783 4013
= 620 1
= 1 4282
= 4282 1
= 3876 193
add0 127
law 9915
refl 5867
law 9917
subst 9914 5866 127 9916 9918
addS 127 0
law 9920
subst 9913 5867 618 9919 9921
refl 4280
law 9923
subst 9912 4280 618 9922 9924
subst 9911 4280 4268 4285 9925
refl 7752
law 9927
subst 9910 618 4268 9926 9928
subst 9888 9889 9698 9909 9929
refl 7753
law 9931
subst 9887 7752 9698 9930 9932
subst 9829 9869 9830 9886 9933
subst 9829 9830 9699 9868 9934
refl 9826
law 9936
subst 9828 7753 9699 9935 9937
= 9554 7789
spec 2538 1 2539
refl 9550
law 9941
subst 9939 8 13 9940 9942
subst 9697 9826 9700 9938 9943
subst 9697 9700 9590 9825 9944
refl 9551
law 9946
subst 9696 9550 9590 9945 9947
subst 9585 9591 9583 9695 9948
subst 9584 9551 9583 9949 9947
+ 9580 9707
+ 4756 127
+ 9594 9952
+ 17 9953
+ 9954 9710
= 9955 1
+ 2728 9579
+ 9576 9957
+ 1 9958
+ 5 9959
+ 915 9953
+ 9593 9961
+ 5 9962
+ 17 9963
= 9964 1
+ 5 9958
+ 1 9966
+ 17 9962
+ 5 9968
= 9969 8
= 9968 1
+ 5 9957
+ 9576 9972
+ 17 9961
+ 9593 9974
= 9975 9612
+ 17 9619
+ 915 25
= 9977 9978
+ 5 113
= 9647 9980
all 9981
spec 34 5 1430
spec 9982 2728 9983
spec 9979 9579 9984
refl 9973
law 9986
subst 9976 9972 9581 9985 9987
+ 17 9612
+ 9593 25
= 9989 9990
spec 9982 9576 9983
spec 9991 9957 9992
subst 9971 9973 9582 9988 9993
refl 9967
law 9995
subst 9970 9966 9582 9994 9996
spec 9982 1 9983
spec 32 9958 9998
subst 9965 9967 9583 9997 9999
+ 9579 9707
+ 5 10001
+ 9953 9710
+ 17 10003
= 10004 25
= 10003 1
+ 2728 9578
+ 9576 10007
+ 1 10008
+ 9577 10009
+ 915 9952
+ 9593 10011
+ 5 10012
+ 9594 10013
= 10014 1
+ 9577 10008
+ 1 10016
+ 9594 10012
+ 5 10018
= 10019 8
= 10018 1
+ 9577 10007
+ 9576 10022
+ 9594 10011
+ 9593 10024
= 10025 9612
+ 9594 9619
+ 9594 1
+ 915 10028
= 10027 10029
+ 9632 1
+ 5 10031
= 9635 10032
all 10033
spec 34 9577 1430
spec 10034 2728 10035
spec 10030 9578 10036
refl 10023
law 10038
subst 10026 10022 9957 10037 10039
+ 9594 9612
+ 9593 10028
= 10041 10042
spec 10034 9576 10035
spec 10043 10007 10044
subst 10021 10023 9958 10040 10045
refl 10017
law 10047
subst 10020 10016 9958 10046 10048
+ 9594 8
+ 5 10028
= 10050 10051
spec 10034 1 10035
spec 10052 10008 10053
subst 10015 10017 9959 10049 10054
+ 9578 9707
+ 9577 10056
+ 9952 9710
+ 9594 10058
= 10059 10028
= 10058 1
+ 2728 112
+ 9576 10062
+ 1 10063
+ 253 10064
+ 915 127
+ 9593 10066
+ 5 10067
+ 4756 10068
= 10069 1
+ 253 10063
+ 1 10071
+ 4756 10067
+ 5 10073
= 10074 8
= 10073 1
+ 253 10062
+ 9576 10077
+ 4756 10066
+ 9593 10079
= 10080 9612
+ 4756 9619
+ 915 9628
= 10082 10083
+ 5995 8
+ 5995 1
+ 5 10086
= 10085 10087
all 10088
spec 34 253 1430
spec 10089 2728 10090
spec 10084 112 10091
refl 10078
law 10093
subst 10081 10077 10007 10092 10094
+ 4756 9612
+ 9593 9628
= 10096 10097
spec 10089 9576 10090
spec 10098 10062 10099
subst 10076 10078 10008 10095 10100
refl 10072
law 10102
subst 10075 10071 10008 10101 10103
+ 4756 8
+ 5 9628
= 10105 10106
spec 10089 1 10090
spec 10107 10063 10108
subst 10070 10072 10009 10104 10109
+ 112 9707
+ 253 10111
+ 127 9710
+ 4756 10113
= 10114 9628
= 10113 1
+ 112 9706
+ 1 10117
+ 127 9709
+ 5 10119
= 10120 8
= 10119 1
+ 112 2728
+ 9576 10123
+ 127 915
+ 9593 10125
= 10126 9612
spec 5861 2728 5862
refl 10124
law 10129
subst 10127 10123 10062 10128 10130
+ 127 9612
+ 9593 128
= 10132 10133
+ 252 8
+ 5 3130
= 10135 10136
all 10137
spec 34 112 1430
spec 10138 9576 10139
spec 10134 2728 10140
subst 10122 10124 10063 10131 10141
refl 10118
law 10143
subst 10121 10117 10063 10142 10144
spec 10138 1 10139
spec 4275 9706 10146
subst 10116 10118 10064 10145 10147
refl 10112
law 10149
subst 10115 10111 10064 10148 10150
+ 9952 1
+ 4756 128
= 10152 10153
+ 5995 5
+ 10155 1
= 10156 10085
all 10157
spec 23 253 1430
spec 10158 112 10159
spec 10154 9707 10160
subst 10061 10112 10065 10151 10161
subst 10061 10065 10009 10110 10162
refl 10057
law 10164
subst 10060 10056 10009 10163 10165
+ 9953 1
+ 9594 10152
= 10167 10168
spec 9637 9578 9638
spec 10169 9707 10170
subst 10006 10057 10010 10166 10171
subst 10006 10010 9959 10055 10172
refl 10002
law 10174
subst 10005 10001 9959 10173 10175
+ 9954 1
+ 17 10167
= 10177 10178
spec 9649 9579 9650
spec 10179 9707 10180
subst 9956 10002 9960 10176 10181
subst 9956 9960 9583 10000 10182
+ 9580 8344
+ 9954 9567
= 10185 10177
= 9567 1
* 9699 1
* 9703 5
= 10189 1
* 9698 1
+ 55 10191
* 9702 5
+ 218 10193
= 10194 1
+ 1 10191
+ 5 10193
= 10197 8
= 10193 1
* 9575 1
+ 10200 2727
* 9592 5
+ 10202 2616
= 10203 1
+ 9576 2727
+ 9593 2616
= 10206 9612
* 569 1
= 10208 4013
spec 66 252 1430
spec 10209 1 10210
refl 10205
law 10212
subst 10207 2727 2728 10211 10213
+ 1 2616
= 10203 10215
= 10202 1
* 127 2728
* 252 915
= 10219 1
* 4146 252
* 253 1
* 5 2727
= 10222 10223
spec 85 127 4142
spec 10224 252 10225
* 1812 252
* 4157 569
= 10228 4013
spec 2729 1 2730
refl 10227
law 10231
subst 10229 1812 4146 10230 10232
= 1 10228
* 2616 1
* 569 59
= 10235 10236
all 10237
spec 86 127 1430
spec 10238 1 10239
spec 4160 252 10240
subst 10234 10227 10218 10241 10232
subst 10220 10227 10221 10233 10242
subst 10220 10221 9576 10226 10243
* 127 2727
* 252 2616
= 10246 2727
refl 10245
law 10248
subst 10247 2727 2728 10211 10249
* 9592 1
* 252 10208
= 10251 10252
spec 10238 252 10239
spec 10253 1 10254
subst 10217 10245 10218 10250 10255
subst 10217 10218 9576 10244 10256
refl 10201
law 10258
subst 10216 10200 9576 10257 10259
subst 10204 10205 9706 10214 10260
* 9702 1
+ 10251 10208
= 10262 10263
* 9860 1
* 9631 1
+ 10266 59
= 10265 10267
all 10268
spec 80 9575 1430
spec 10269 252 10270
spec 10264 1 10271
subst 10199 10201 9706 10261 10272
refl 10196
law 10274
subst 10198 10191 9706 10273 10275
+ 1 10193
= 10194 10277
refl 10192
law 10279
subst 10278 55 1 2438 10280
subst 10195 10196 9707 10276 10281
* 9703 1
+ 55 10262
= 10283 10284
spec 5852 9698 5853
spec 10285 1 10286
subst 10190 10192 9707 10282 10287
= 9567 64
subst 10289 7753 9699 9935 9570
subst 10187 10188 9707 10288 10290
refl 10184
law 10292
subst 10186 8344 9707 10291 10293
+ 1 9567
= 9573 10295
= 9564 1
= 9564 5860
= 9563 1
= 9563 70
refl 9557
law 10301
subst 10300 7753 9699 9935 10302
subst 10299 9733 9587 9777 10303
refl 9558
law 10305
subst 10298 9557 9587 10304 10306
subst 10297 9615 9580 9653 10307
+ 9558 8344
refl 10309
law 10310
subst 10296 9558 9580 10308 10311
subst 9574 10184 9951 10294 10312
subst 9574 9951 9583 10183 10313
subst 9574 9583 9551 9950 10314
subst 9566 8344 17 9572 10315
subst 9556 9558 569 9562 10316
mp 9552 9553 10317
intro 10318
mp 9549 1430 10319
intro 10320
gen 10321
mp 9543 1430 10322
intro 10323
dne 10324
mp 9540 1430 10325
intro 10326
gen 10327
mp 522 9535 10328
intro 10329
dne 10330
mp 536 9529 10331
intro 10332
intro 10333
intro 10334
gen 10335
gen 10336
gen 10337
gen 10338
gen 10339
mp 546 9522 10340
intro 10341
+ 3872 17
* 723 10343
+ 112 10344
= 10345 1
* 1 5678
* 17 112
* 1 10348
* 112 112
* 17 10350
* 1 10351
+ 17 10348
+ 5 10353
+ 10352 10354
+ 10349 10355
+ 10347 10356
+ 64 10357
* 5 10343
+ 10359 112
* 10360 618
+ 10361 17
= 1 10362
= 10362 1
+ 10352 10353
+ 10349 10365
+ 10347 10366
+ 64 10367
+ 10368 5
* 5 17
* 5 5683
* 5 2439
* 127 127
* 112 10373
* 5 10374
+ 112 2439
+ 10375 10376
+ 10372 10377
+ 10371 10378
+ 10370 10379
+ 10380 17
= 10381 1
+ 10367 5
+ 64 10383
+ 10379 17
+ 10370 10385
+ 10370 1
= 10386 10387
= 10385 1
+ 10366 5
+ 10347 10390
+ 10378 17
+ 10371 10392
+ 10371 1
= 10393 10394
= 10392 1
+ 10365 5
+ 10349 10397
+ 10377 17
+ 10372 10399
+ 10372 1
= 10400 10401
= 10399 1
+ 10353 5
+ 10352 10404
+ 10376 17
+ 10375 10406
+ 10375 1
= 10407 10408
= 10406 1
+ 5 10348
+ 17 10411
+ 112 25
+ 17 113
= 10413 10414
spec 4276 5 4277
spec 10415 10348 10416
+ 10348 5
+ 17 10418
+ 2439 17
+ 112 10420
= 10421 113
+ 2439 1
+ 1 2439
= 10423 10424
spec 15 10348 1430
spec 10425 5 10426
refl 10419
law 10428
subst 10422 10418 10411 10427 10429
+ 10376 1
+ 112 10423
= 10431 10432
spec 4295 10348 4296
spec 10433 5 10434
subst 10410 10419 10412 10430 10435
subst 10410 10412 10354 10417 10436
refl 10405
law 10438
subst 10409 10404 10354 10437 10439
+ 10377 1
+ 10375 10431
= 10441 10442
* 252 252
* 127 10444
* 17 10445
+ 10446 5
+ 10447 1
+ 10446 8
= 10448 10449
all 10450
spec 23 10352 1430
spec 10451 10353 10452
spec 10443 5 10453
subst 10403 10405 10355 10440 10454
refl 10398
law 10456
subst 10402 10397 10355 10455 10457
+ 10378 1
+ 10372 10441
= 10459 10460
* 17 9575
+ 10462 5
+ 10463 1
+ 10462 8
= 10464 10465
all 10466
spec 23 10349 1430
spec 10467 10365 10468
spec 10461 5 10469
subst 10396 10398 10356 10458 10470
refl 10391
law 10472
subst 10395 10390 10356 10471 10473
+ 10379 1
+ 10371 10459
= 10475 10476
* 17 854
+ 10478 5
+ 10479 1
+ 10478 8
= 10480 10481
all 10482
spec 23 10347 1430
spec 10483 10366 10484
spec 10477 5 10485
subst 10389 10391 10357 10474 10486
refl 10384
law 10488
subst 10388 10383 10357 10487 10489
+ 10380 1
+ 10370 10475
= 10491 10492
+ 10418 1
+ 10348 8
= 10494 10495
all 10496
spec 23 64 1430
spec 10497 10367 10498
spec 10493 5 10499
subst 10382 10384 10358 10490 10500
= 10362 42
= 10361 1
+ 10349 17
+ 64 10504
* 10505 4214
+ 10372 112
+ 10370 10507
* 10508 4268
= 10509 1
+ 64 10347
+ 10511 10366
+ 10370 10371
+ 10513 1
+ 10370 10394
= 10514 10515
spec 10497 10347 10498
spec 10516 10366 10517
* 64 4214
* 10504 4214
+ 10519 10520
* 10370 4268
* 10507 4268
+ 10522 10523
= 10524 1
+ 10511 10520
+ 10513 10523
= 10527 10514
= 10523 1
+ 10349 10352
+ 10530 10353
+ 10372 10375
+ 10532 1
+ 10372 10408
= 10533 10534
spec 10467 10352 10468
spec 10535 10353 10536
* 10349 4214
* 17 4214
+ 10538 10539
* 10372 4268
* 112 4268
+ 10541 10542
= 10543 1
+ 10530 10539
+ 10532 10542
= 10546 10533
= 10542 1
+ 9745 10348
+ 2375 2439
= 10550 10424
spec 53 17 1430
refl 10549
law 10553
subst 10551 9745 17 10552 10554
* 112 289
+ 2375 311
= 10556 10557
* 127 8
+ 2608 1812
= 10559 10560
all 10561
spec 74 17 1430
spec 10562 51 10563
spec 10558 112 10564
subst 10548 10549 10353 10555 10565
refl 10545
law 10567
subst 10547 10539 10353 10566 10568
+ 1 10542
= 10543 10570
= 10541 1
* 10349 51
* 10349 112
+ 10573 10574
* 10372 51
* 10372 127
+ 10576 10577
= 10578 1
+ 10349 10574
+ 10372 10577
= 10581 10401
= 10577 1
* 10348 112
* 1 10584
* 2439 127
* 5 10586
= 10587 59
* 2439 1
* 112 1812
= 10589 10590
all 4156
spec 86 17 1430
spec 10592 112 10593
spec 10591 112 10594
refl 10585
law 10596
subst 10588 10584 10351 10595 10597
* 10372 1
* 5 10589
= 10599 10600
spec 85 10348 4142
spec 10601 112 10602
subst 10583 10585 10352 10598 10603
refl 10580
law 10605
subst 10582 10574 10352 10604 10606
+ 1 10577
= 10578 10608
spec 53 10349 1430
refl 10575
law 10611
subst 10609 10573 10349 10610 10612
subst 10579 10580 10530 10607 10613
* 10372 289
+ 10576 10599
= 10615 10616
* 10462 8
* 10462 5
* 10462 1
+ 10619 10620
= 10618 10621
all 10622
spec 74 10349 1430
spec 10623 51 10624
spec 10617 112 10625
subst 10572 10575 10530 10614 10626
refl 10540
law 10628
subst 10571 10538 10530 10627 10629
subst 10544 10545 10531 10569 10630
* 10507 1
+ 10599 311
= 10632 10633
* 10463 1
+ 10620 59
= 10635 10636
all 10637
spec 80 10349 1430
spec 10638 17 10639
spec 10634 4214 10640
subst 10529 10540 10531 10631 10641
subst 10529 10531 10366 10537 10642
refl 10526
law 10644
subst 10528 10520 10366 10643 10645
+ 1 10523
= 10524 10647
= 10522 1
* 64 51
* 64 112
+ 10650 10651
* 10370 51
* 10370 127
+ 10653 10654
= 10655 1
+ 64 10651
+ 10370 10654
= 10658 10387
* 10370 1
* 5 70
= 10660 10661
spec 85 5 4142
spec 10662 112 10663
refl 10657
law 10665
subst 10659 10651 10347 10664 10666
+ 1 10654
= 10655 10668
spec 53 64 1430
refl 10652
law 10671
subst 10669 10650 64 10670 10672
subst 10656 10657 10511 10667 10673
* 10370 289
+ 10653 10660
= 10675 10676
* 10348 8
* 10348 5
* 10348 1
+ 10679 10680
= 10678 10681
all 10682
spec 74 64 1430
spec 10683 51 10684
spec 10677 112 10685
subst 10649 10652 10511 10674 10686
refl 10521
law 10688
subst 10648 10519 10511 10687 10689
subst 10525 10526 10512 10646 10690
* 10508 1
+ 10660 10632
= 10692 10693
* 10418 1
+ 10680 59
= 10695 10696
all 10697
spec 80 64 1430
spec 10698 10504 10699
spec 10694 4214 10700
subst 10510 10521 10512 10691 10701
subst 10510 10512 10368 10518 10702
* 10505 356
* 10508 618
= 10705 10692
refl 10704
law 10707
subst 10706 356 4214 5880 10708
* 1 618
= 10361 10710
= 10360 1
+ 64 10349
+ 10713 17
+ 10370 10372
+ 10715 1
+ 10370 10401
= 10716 10717
spec 10497 10349 10498
spec 10718 17 10719
= 10360 4240
= 10359 1
* 1 10411
* 5 25
+ 10370 59
= 10724 10725
spec 73 5 9795
spec 10726 10348 10727
= 10359 59
= 10343 1
= 10343 42
spec 4147 17 4148
refl 502
law 10733
subst 10731 406 10348 10732 10734
subst 10730 10418 10411 10427 10735
refl 505
law 10737
subst 10729 502 10411 10736 10738
subst 10722 10723 10713 10728 10739
refl 506
law 10741
subst 10721 505 10713 10740 10742
subst 10712 10714 10505 10720 10743
refl 507
law 10745
subst 10711 506 10505 10744 10746
subst 10503 10704 10506 10709 10747
subst 10503 10506 10368 10703 10748
refl 508
law 10750
subst 10502 507 10368 10749 10751
subst 10364 10369 10358 10501 10752
subst 10363 508 10358 10753 10751
+ 10352 10411
+ 10349 10755
+ 10347 10756
+ 64 10757
+ 17 10758
+ 17 2439
+ 10375 10760
+ 10372 10761
+ 10371 10762
+ 10370 10763
+ 112 10764
= 10765 1
+ 17 10757
+ 64 10767
+ 112 10763
+ 10370 10769
= 10770 10387
= 10769 1
+ 17 10756
+ 10347 10773
+ 112 10762
+ 10371 10775
= 10776 10394
= 10775 1
+ 17 10755
+ 10349 10779
+ 112 10761
+ 10372 10781
= 10782 10401
= 10781 1
+ 10352 10412
+ 112 10760
+ 10375 10786
= 10787 10408
refl 10785
law 10789
subst 10788 10412 10354 10417 10790
+ 112 10408
+ 10375 113
= 10792 10793
spec 4276 10352 4277
spec 10794 10411 10795
subst 10784 10785 10355 10791 10796
refl 10780
law 10798
subst 10783 10779 10355 10797 10799
+ 112 10401
+ 10372 113
= 10801 10802
spec 4276 10349 4277
spec 10803 10755 10804
subst 10778 10780 10356 10800 10805
refl 10774
law 10807
subst 10777 10773 10356 10806 10808
+ 112 10394
+ 10371 113
= 10810 10811
spec 4276 10347 4277
spec 10812 10756 10813
subst 10772 10774 10357 10809 10814
refl 10768
law 10816
subst 10771 10767 10357 10815 10817
+ 112 10387
+ 10370 113
= 10819 10820
spec 4276 64 4277
spec 10821 10757 10822
subst 10766 10768 10358 10818 10823
= 10345 113
= 10344 1
+ 1 1036
+ 51 10827
* 10828 10411
+ 5 2499
+ 51 10830
* 10831 10760
= 10832 1
+ 10347 10530
+ 64 10834
+ 10411 10835
+ 10371 10532
+ 10370 10837
+ 10760 10838
= 10839 1
+ 10352 10348
+ 10349 10841
+ 10347 10842
+ 64 10843
+ 5 10844
+ 10375 2439
+ 10372 10846
+ 10371 10847
+ 10370 10848
+ 17 10849
= 10850 1
+ 5 10843
+ 64 10852
+ 17 10848
+ 10370 10854
= 10855 10387
= 10854 1
+ 5 10842
+ 10347 10858
+ 17 10847
+ 10371 10860
= 10861 10394
= 10860 1
+ 5 10841
+ 10349 10864
+ 17 10846
+ 10372 10866
= 10867 10401
+ 17 10408
+ 10375 25
= 10869 10870
spec 9982 10352 9983
spec 10871 10348 10872
refl 10865
law 10874
subst 10868 10864 10755 10873 10875
+ 17 10401
+ 10372 25
= 10877 10878
spec 9982 10349 9983
spec 10879 10841 10880
subst 10863 10865 10756 10876 10881
refl 10859
law 10883
subst 10862 10858 10756 10882 10884
+ 17 10394
+ 10371 25
= 10886 10887
spec 9982 10347 9983
spec 10888 10842 10889
subst 10857 10859 10757 10885 10890
refl 10853
law 10892
subst 10856 10852 10757 10891 10893
+ 17 10387
+ 10370 25
= 10895 10896
spec 9982 64 9983
spec 10897 10843 10898
subst 10851 10853 10758 10894 10899
+ 10348 10835
+ 5 10901
+ 2439 10838
+ 17 10903
= 10904 25
= 10903 1
+ 10348 10834
+ 64 10907
+ 2439 10837
+ 10370 10909
= 10910 10387
= 10909 1
+ 10348 10530
+ 10347 10913
+ 2439 10532
+ 10371 10915
= 10916 10394
= 10915 1
+ 10348 10352
+ 10349 10919
+ 2439 10375
+ 10372 10921
= 10922 10401
spec 10425 10352 10426
refl 10920
law 10925
subst 10923 10919 10841 10924 10926
+ 2439 10401
+ 10372 10423
= 10928 10929
+ 9575 8
+ 9575 1
+ 5 10932
= 10931 10933
all 10934
spec 34 10348 1430
spec 10935 10349 10936
spec 10930 10352 10937
subst 10918 10920 10842 10927 10938
refl 10914
law 10940
subst 10917 10913 10842 10939 10941
+ 2439 10394
+ 10371 10423
= 10943 10944
spec 10935 10347 10936
spec 10945 10530 10946
subst 10912 10914 10843 10942 10947
refl 10908
law 10949
subst 10911 10907 10843 10948 10950
+ 2439 10387
+ 10370 10423
= 10952 10953
spec 10935 64 10936
spec 10954 10834 10955
subst 10906 10908 10844 10951 10956
refl 10902
law 10958
subst 10905 10901 10844 10957 10959
+ 10760 1
+ 17 10423
= 10961 10962
spec 9649 10348 9650
spec 10963 10835 10964
subst 10840 10902 10845 10960 10965
subst 10840 10845 10758 10900 10966
* 51 10411
* 10827 10411
+ 10968 10969
* 51 10760
* 10830 10760
+ 10971 10972
= 10973 1
+ 10411 10969
+ 10760 10972
= 10976 10961
= 10972 1
+ 10347 10352
+ 10713 10979
+ 10371 10375
+ 10715 10981
= 10982 1
+ 10349 10979
+ 64 10984
+ 10372 10981
+ 10370 10986
= 10987 10387
+ 10372 10394
+ 10371 10401
= 10989 10990
+ 10462 1
+ 5 10992
= 10465 10993
all 10994
spec 34 10349 1430
spec 10995 10347 10996
spec 10991 10352 10997
refl 10985
law 10999
subst 10988 10984 10834 10998 11000
spec 10718 10979 10719
subst 10983 10985 10835 11001 11002
* 1036 10411
+ 10723 11004
* 5 10760
* 2499 10760
+ 11006 11007
= 11008 1
+ 10713 11004
+ 10715 11007
= 11011 10716
= 11007 1
* 1036 5
* 1036 10348
+ 11014 11015
* 2499 17
* 2499 2439
+ 11017 11018
= 11019 1
+ 10347 11015
+ 10371 11018
= 11022 10394
= 11018 1
* 112 10348
* 1 11025
* 127 2439
* 5 11027
= 11028 59
= 11027 1
* 406 112
* 3872 127
= 11032 4146
refl 11031
law 11034
subst 11033 406 10348 10732 11035
= 1 11032
* 3872 1
* 127 311
= 11038 11039
spec 4161 17 4162
spec 11040 112 11041
subst 11037 11031 11025 11042 11035
subst 11030 11031 10584 11036 11043
subst 11030 10584 10351 10595 11044
refl 11026
law 11046
subst 11029 11025 10351 11045 11047
spec 4141 10348 4143
subst 11024 11026 10352 11048 11049
refl 11021
law 11051
subst 11023 11015 10352 11050 11052
+ 1 11018
= 11019 11054
= 11017 1
* 1 148
* 5 146
= 11058 59
refl 11057
law 11060
subst 11059 148 5678 5691 11061
spec 4141 5 4143
subst 11056 11057 10347 11062 11063
refl 11016
law 11065
subst 11055 11014 10347 11064 11066
subst 11020 11021 10979 11053 11067
* 2499 25
+ 11017 4139
= 11069 11070
* 2476 8
* 2476 5
* 2476 1
+ 11073 11074
= 11072 11075
all 11076
spec 74 1036 1430
spec 11077 5 11078
spec 11071 10348 11079
subst 11013 11016 10979 11068 11080
refl 11010
law 11082
subst 11012 11004 10979 11081 11083
+ 1 11007
= 11008 11085
refl 11005
law 11087
subst 11086 10723 10713 10728 11088
subst 11009 11010 10980 11084 11089
* 10830 1
+ 59 4139
= 11091 11092
spec 79 1036 9821
spec 11093 10411 11094
subst 10978 11005 10980 11090 11095
subst 10978 10980 10835 11003 11096
refl 10975
law 11098
subst 10977 10969 10835 11097 11099
+ 1 10972
= 10973 11101
= 10971 1
* 51 10348
+ 218 11104
* 51 2439
+ 2503 11106
= 11107 1
+ 5 11104
+ 17 11106
= 11110 25
spec 56 10348 1430
refl 11109
law 11113
subst 11111 11104 10348 11112 11114
+ 1 11106
= 11107 11116
refl 11105
law 11118
subst 11117 218 5 2561 11119
subst 11108 11109 10411 11115 11120
* 51 25
+ 2503 55
= 11122 11123
* 51 8
+ 218 55
= 11125 11126
all 11127
spec 74 51 1430
spec 11128 5 11129
spec 11124 10348 11130
subst 11103 11105 10411 11121 11131
refl 10970
law 11133
subst 11102 10968 10411 11132 11134
subst 10974 10975 10836 11100 11135
* 10831 1
+ 55 11091
= 11137 11138
spec 5852 10827 5853
spec 11139 10411 11140
subst 10833 10970 10836 11136 11141
subst 10833 10836 10758 10967 11142
* 10828 502
* 10831 10343
= 11145 11137
refl 11144
law 11147
subst 11146 502 10411 10736 11148
* 1 10343
= 10344 11150
= 723 1
+ 10827 51
+ 10830 51
= 11154 1
+ 51 1036
+ 1 11156
+ 5 289
+ 51 8
= 11158 11159
spec 34 1 1430
spec 33 51 11161
spec 11160 1036 11162
+ 1036 51
+ 1 11164
+ 2499 51
+ 5 11166
= 11167 8
+ 2499 1
+ 1 2499
= 11169 11170
spec 15 1036 1430
spec 11171 51 11172
refl 11165
law 11174
subst 11168 11164 11156 11173 11175
+ 10830 1
+ 5 11169
= 11177 11178
spec 22 1036 9692
spec 11179 51 11180
subst 11155 11165 11157 11176 11181
subst 11155 11157 10828 11163 11182
s 10827
= 1 11154
+ 10827 0
s 11186
+ 10830 0
s 11188
= 11189 193
add0 10827
law 11191
refl 11187
law 11193
subst 11190 11186 10827 11192 11194
addS 10827 0
law 11196
subst 11155 11187 11184 11195 11197
refl 11153
law 11199
subst 11185 11153 11184 11198 11200
= 723 193
= 625 1
* 4214 1
* 4268 5
= 11205 1
+ 55 311
+ 218 2608
= 11208 1
+ 1 311
+ 5 2608
= 11211 8
refl 11210
law 11213
subst 11212 311 1036 4149 11214
+ 1 2608
= 11208 11216
refl 11207
law 11218
subst 11217 55 1 2438 11219
subst 11209 11210 10827 11215 11220
spec 5848 1 5854
subst 11206 11207 10827 11221 11222
= 625 64
refl 361
law 11225
subst 11224 356 4214 5880 11226
subst 11203 11204 10827 11223 11227
refl 501
law 11229
subst 11202 361 10827 11228 11230
subst 11152 11184 11153 11201 11231
subst 11152 11153 10828 11183 11232
refl 503
law 11234
subst 11151 501 10828 11233 11235
subst 10826 11144 10829 11149 11236
subst 10826 10829 10758 11143 11237
refl 504
law 11239
subst 10825 503 10758 11238 11240
subst 10346 10759 10358 10824 11241
subst 10346 10358 508 10754 11242
gen 11243
gen 11244
gen 11245
gen 11246
mp 513 10342 11247
intro 11248
imp 480 9095
all 11250
imp 11251 89
all 11252
imp 11253 89
imp 204 11254
all 11255
spec 11255 1 1430
spec 92 1 1430
mp 92 11257 11258
intro 11259
imp 360 9095
all 11261
imp 11262 89
all 11263
imp 11264 89
imp 436 11265
imp 11255 11266
all 11267
= 7 0
imp 11269 89
all 11270
imp 11271 89
imp 11272 491
all 11273
imp 11274 89
all 11275
imp 11276 89
imp 97 11277
ind 11255
* 6 112
s 11280
* 11281 1
* 238 0
s 11283
= 11282 11284
imp 11285 89
all 11286
imp 11287 89
imp 11272 11288
all 11289
spec 11275 0 1430
spec 181 1 1430
imp 97 186
imp 236 11293
= 722 17
imp 11295 89
all 11296
imp 11297 89
imp 108 1491
imp 11298 11299
all 11300
spec 125 193 1430
spec 11301 0 11302
spec 11294 1 11303
mp 11272 11304 1430
mp 97 11305 4912
mp 180 11292 11306
intro 11307
dne 11308
intro 11309
gen 11310
mp 11290 11291 11311
intro 11312
intro 11313
mp 11278 11279 11314
spec 8303 5 8304
mp 102 11316 8306
mp 436 11317 1430
mp 204 1430 11318
= 7 618
imp 11320 89
all 11321
imp 11322 89
* 7784 17
s 11324
= 9105 11325
imp 11326 89
all 11327
imp 11328 89
imp 11323 11329
all 11330
imp 11331 89
all 11332
imp 11333 89
* 441 5
= 11335 9317
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
= 113 112
imp 11342 89
all 11343
imp 11344 89
* 571 5
= 11346 9328
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 9086 11353
imp 9256 11354
imp 7782 11355
imp 1227 11356
imp 7355 7828
imp 302 11358
all 11359
* 742 5
s 9353
= 11361 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 436 11369
imp 7909 11370
imp 11360 11371
imp 2778 11372
all 11373
= 59 747
imp 11375 89
all 11376
imp 11377 89
imp 421 11378
imp 302 11379
all 11380
* 775 5
* 7053 1
s 11383
= 11382 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 436 11391
imp 432 11392
imp 11381 11393
imp 2843 11394
all 11395
all 11396
spec 457 112 1430
spec 11397 17 11398
spec 11374 17 11399
spec 11357 5 11400
mp 417 11401 1430
mp 428 11402 1430
spec 92 17 1430
mp 11345 11403 11404
mp 797 11405 1430
= 7 620
imp 11407 89
all 11408
imp 11409 89
* 9458 17
s 11411
= 9490 11412
imp 11413 89
all 11414
imp 11415 89
imp 11410 11416
all 11417
imp 11418 89
all 11419
imp 11420 89
= 7 846
imp 11422 89
all 11423
imp 11424 89
* 8053 1
* 8084 17
s 11427
= 11426 11428
imp 11429 89
all 11430
imp 11431 89
imp 11425 11432
all 11433
imp 11434 89
all 11435
imp 11436 89
* 127 11412
+ 11438 17
* 9458 11439
s 11440
= 9490 11441
imp 11442 89
all 11443
imp 11444 89
imp 11410 11445
all 11446
* 17 9317
+ 11448 1
spec 11435 11449 1430
* 775 1
= 11451 5
imp 11452 89
all 11453
imp 11454 89
s 9567
* 9154 11456
* 112 11456
+ 11458 5
* 7784 11459
s 11460
= 1 11441
* 9458 1
s 11463
* 127 11464
+ 11465 1
* 9458 11466
s 11467
* 9460 11464
= 11468 11469
* 8084 1
s 11471
* 5 11472
+ 11473 1
* 8084 11474
s 11475
* 8084 5
s 11477
* 11478 11472
= 11476 11479
all 11480
spec 468 7784 1430
spec 11481 112 11482
spec 11470 5 11483
refl 11461
law 11485
subst 11462 11461 11457 11484 11486
= 1 127
imp 11488 89
* 9460 11412
= 9490 11490
imp 11491 89
all 11492
imp 11493 89
* 8084 252
s 11495
= 11451 11496
imp 11497 89
all 11498
imp 11499 89
* 11496 5
= 11451 11501
imp 11502 89
all 11503
imp 11504 89
imp 11500 11505
= 9410 17
imp 11507 89
all 11508
imp 11509 89
= 9410 69
imp 11511 89
all 11512
imp 11513 89
imp 11510 11514
all 11515
* 193 569
s 11517
spec 322 11518 1430
spec 11516 9154 11519
spec 11506 11456 11520
= 7 252
imp 11522 89
all 11523
imp 11524 89
= 11426 11496
imp 11526 89
all 11527
imp 11528 89
imp 9487 11529
spec 11530 1 1430
spec 209 127 9040
spec 325 1 1430
spec 324 127 11533
mp 11410 11534 1430
mp 7200 11532 11535
mp 11489 11536 1430
mp 11525 11531 11537
mp 9494 11521 11538
mp 11494 1430 11539
intro 11540
* 8084 112
s 11542
* 11496 11543
= 11426 11544
imp 11545 89
all 11546
imp 11547 89
subst 1400 1 127 1430 3274
* 846 747
s 11550
* 11551 1
= 11552 5
imp 11553 89
all 11554
imp 11555 89
* 11456 9154
= 1 11490
* 9460 1
* 1 9460
= 11559 11560
spec 66 9154 1430
spec 11561 11456 11562
refl 11457
law 11564
subst 11558 11457 11557 11563 11565
* 7023 1
= 11567 11412
imp 11568 89
all 11569
imp 11570 89
= 11552 11543
imp 11572 89
all 11573
imp 11574 89
* 11543 5
= 11552 11576
imp 11577 89
all 11578
imp 11579 89
imp 11575 11580
* 2178 780
s 11582
* 11583 1
= 11584 17
imp 11585 89
all 11586
imp 11587 89
= 11584 69
imp 11589 89
all 11590
imp 11591 89
imp 11588 11592
all 11593
spec 322 6994 1430
spec 11594 11456 11595
spec 11581 9154 11596
* 6994 17
= 11598 11456
spec 11569 17 1430
mp 11599 11600 1430
intro 11601
mp 11571 11597 11602
subst 11556 11557 11457 11566 11603
subst 11548 127 1 11549 11604
mp 11494 1430 11605
intro 11606
mp 11489 11541 11607
intro 11608
dne 11609
subst 11455 11457 11461 11487 11610
intro 11611
gen 11612
mp 11447 11450 11613
intro 11614
mp 11437 1430 11615
intro 11616
gen 11617
mp 11338 1430 11618
intro 11619
dne 11620
mp 11421 1430 11621
intro 11622
gen 11623
mp 11341 11406 11624
intro 11625
dne 11626
mp 11334 1430 11627
intro 11628
gen 11629
mp 11253 11319 11630
intro 11631
dne 11632
intro 11633
intro 11634
gen 11635
mp 11268 11315 11636
mp 11256 11260 11637
intro 11638
intro 11639
gen 11640
gen 11641
mp 500 11249 11642
intro 11643
* 17 5644
+ 11645 5
* 112 11646
s 11647
= 11648 1
* 17 17
* 5 11650
* 1 11651
+ 5857 10370
+ 11652 11653
+ 51 11654
s 406
* 11656 5644
= 1 11657
= 11657 1
+ 51 10370
+ 51 5857
* 11660 11661
+ 51 10348
* 11663 5679
= 11664 1
+ 11652 10370
+ 11661 11666
* 5 10351
+ 11668 10348
+ 5679 11669
= 11670 1
+ 5857 11666
+ 51 11672
+ 5678 11669
+ 51 11674
= 11675 289
+ 11668 1
+ 5678 11677
+ 5678 1
+ 11668 11679
= 11678 11680
+ 5683 8
+ 5 5684
= 11682 11683
all 11684
spec 34 5857 1430
spec 11685 11652 11686
spec 11681 10370 11687
refl 11673
law 11689
subst 11676 11672 11654 11688 11690
+ 5679 1
+ 51 11679
= 11692 11693
+ 2534 1
= 11695 11159
all 11696
spec 23 51 1430
spec 11697 5857 11698
spec 11694 11666 11699
subst 11671 11673 11655 11691 11700
* 51 11661
* 10370 11661
+ 11702 11703
* 51 5679
* 10348 5679
+ 11705 11706
= 11707 1
+ 11661 11703
+ 5679 11706
= 11710 11692
= 11706 1
+ 10370 11652
+ 10348 1
+ 1 10348
= 11714 11715
spec 15 10370 1430
spec 11716 11652 11717
* 10370 5857
+ 10653 11719
* 10348 51
* 10348 5678
+ 11721 11722
= 11723 1
+ 10370 11719
+ 10348 11722
= 11726 11714
= 11722 1
* 1 11650
* 5 11729
* 5 10350
* 17 11731
= 11732 1
* 64 11650
spec 10662 11650 10663
* 59 11650
* 69 10350
* 1 10350
= 11737 11738
= 70 5857
spec 66 5 1430
spec 11740 1 11741
refl 11736
law 11743
subst 11739 59 64 11742 11744
= 1 11737
* 148 1
* 112 59
= 11747 11748
all 11749
spec 86 5 1430
spec 11750 1 11751
spec 84 11650 11752
subst 11746 11736 11730 11753 11744
subst 11733 11736 11734 11745 11754
subst 11733 11734 11652 11735 11755
* 17 5857
* 5 11757
* 112 5678
* 17 11759
= 11760 70
= 11759 1
* 5857 17
* 5678 1
* 5 311
= 11764 11765
spec 85 17 4142
spec 11766 17 11767
* 70 17
* 148 112
= 11770 1036
= 311 1036
spec 66 17 1430
spec 11772 1 11773
refl 11769
law 11775
subst 11771 70 5857 11774 11776
= 1 11770
spec 10592 1 10593
spec 11749 17 11779
subst 11778 11769 11757 11780 11776
subst 11762 11769 11763 11777 11781
subst 11762 11763 11729 11768 11782
refl 11758
law 11784
subst 11761 11757 11729 11783 11785
* 17 311
= 10680 11787
spec 11750 17 11751
spec 11788 5857 11789
subst 11728 11758 11730 11786 11790
subst 11728 11730 11652 11756 11791
refl 11725
law 11793
subst 11727 11719 11652 11792 11794
+ 1 11722
= 11723 11796
spec 53 10370 1430
refl 11720
law 11799
subst 11797 10653 10370 11798 11800
subst 11724 11725 11713 11795 11801
* 10348 289
+ 11721 10680
= 11803 11804
* 2439 8
* 2439 5
+ 11807 10589
= 11806 11808
all 11809
spec 74 10370 1430
spec 11810 51 11811
spec 11805 5857 11812
subst 11712 11720 11713 11802 11813
subst 11712 11713 11666 11718 11814
refl 11709
law 11816
subst 11711 11703 11666 11815 11817
+ 1 11706
= 11707 11819
= 11705 1
* 51 5857
+ 2359 11822
* 51 5678
+ 2359 11824
= 11825 1
+ 51 11822
+ 51 11824
= 11828 289
spec 56 5857 1430
refl 11827
law 11831
subst 11829 11822 5857 11830 11832
+ 1 11824
= 11825 11834
refl 11823
law 11836
subst 11835 2359 51 2360 11837
subst 11826 11827 11661 11833 11838
* 51 289
+ 2359 55
= 11840 11841
spec 11128 51 11129
spec 11842 5857 11843
subst 11821 11823 11661 11839 11844
refl 11704
law 11846
subst 11820 11702 11661 11845 11847
subst 11708 11709 11667 11818 11848
* 11663 1
+ 55 10680
= 11850 11851
spec 5852 10370 5853
spec 11852 11661 11853
subst 11665 11704 11667 11849 11854
subst 11665 11667 11655 11701 11855
* 11660 459
* 11663 5644
= 11858 11850
= 5644 1
+ 5857 51
+ 1 5678
= 11679 11862
spec 15 5857 1430
spec 11863 51 11864
s 5857
= 1 5682
= 5682 1
+ 5857 0
s 11869
= 5702 193
add0 5857
law 11872
refl 11870
law 11874
subst 11871 11869 5857 11873 11875
addS 5857 0
law 11877
subst 11868 11870 11866 11876 11878
refl 11861
law 11880
subst 11867 11861 11866 11879 11881
= 5644 193
refl 459
law 11884
subst 11883 70 5857 11774 11885
subst 11860 11866 11861 11882 11886
subst 11860 11861 11661 11865 11887
refl 11857
law 11889
subst 11859 459 11661 11888 11890
* 1 5644
= 11657 11892
= 11656 1
+ 10370 51
spec 11716 51 11717
s 10370
+ 10348 51
= 1 11898
= 11898 1
+ 10370 0
s 11901
+ 10348 0
s 11903
= 11904 193
add0 10370
law 11906
refl 11902
law 11908
subst 11905 11901 10370 11907 11909
addS 10370 0
law 11911
subst 11900 11902 11897 11910 11912
refl 11895
law 11914
subst 11899 11895 11897 11913 11915
= 11656 193
spec 11772 5 11773
refl 464
law 11919
subst 11917 69 10370 11918 11920
subst 11894 11897 11895 11916 11921
subst 11894 11895 11660 11896 11922
refl 465
law 11924
subst 11893 464 11660 11923 11925
subst 11659 11857 11662 11891 11926
subst 11659 11662 11655 11856 11927
subst 11658 465 11655 11928 11925
+ 11654 51
+ 5678 10348
+ 11668 11931
+ 11932 51
= 11933 1
+ 51 11653
+ 11652 11935
+ 11668 289
+ 51 11677
= 11937 11938
* 17 10374
+ 11940 8
+ 11940 1
+ 5 11942
= 11941 11943
all 11944
spec 34 11652 1430
spec 11945 51 11946
spec 11939 11653 11947
+ 11653 51
+ 11652 11949
+ 11931 51
+ 11668 11951
= 11952 11677
= 11951 1
+ 5857 11660
+ 5678 289
= 11956 11693
spec 11685 51 11686
spec 11957 10370 11958
+ 5857 11895
+ 5678 11898
= 11961 11679
refl 11960
law 11963
subst 11962 11895 11660 11896 11964
+ 11931 1
+ 5678 11714
= 11966 11967
+ 5683 5
+ 11969 1
= 11970 11682
all 11971
spec 23 5857 1430
spec 11972 10370 11973
spec 11968 51 11974
subst 11954 11960 11955 11965 11975
subst 11954 11955 11935 11959 11976
refl 11950
law 11978
subst 11953 11949 11935 11977 11979
+ 11932 1
+ 11668 11966
= 11981 11982
+ 11940 5
+ 11984 1
= 11985 11941
all 11986
spec 23 11652 1430
spec 11987 11653 11988
spec 11983 51 11989
subst 11934 11950 11936 11980 11990
subst 11934 11936 11655 11948 11991
s 11654
= 1 11933
+ 11654 0
s 11995
+ 11932 0
s 11997
= 11998 193
add0 11654
law 12000
refl 11996
law 12002
subst 11999 11995 11654 12001 12003
addS 11654 0
law 12005
subst 11934 11996 11993 12004 12006
refl 11930
law 12008
subst 11994 11930 11993 12007 12009
= 11648 193
= 11647 1
* 1 10370
+ 12013 5
+ 1 12014
* 17 12015
* 5 10348
+ 12017 17
+ 5 12018
* 112 12019
= 12020 1
* 17 12014
+ 70 12022
* 112 12018
+ 148 12024
= 12025 1
+ 5857 12022
+ 5678 12024
= 12028 11679
= 12024 1
* 17 12013
+ 12031 69
* 112 12017
+ 12033 406
= 12034 1
+ 11652 69
+ 11668 406
= 12037 11677
refl 12036
law 12039
subst 12038 69 10370 11918 12040
+ 1 406
= 12034 12042
= 12033 1
* 17 10370
* 1 12045
* 5 11025
= 12047 59
= 11025 1
* 10370 17
spec 11788 17 11789
* 69 17
= 11031 1036
refl 12052
law 12054
subst 12053 69 10370 11918 12055
= 1 11031
* 406 1
* 112 70
= 12058 12059
spec 10592 5 10593
spec 12060 17 12061
subst 12057 12052 12045 12062 12055
subst 12049 12052 12050 12056 12063
subst 12049 12050 11651 12051 12064
refl 12046
law 12066
subst 12048 12045 11651 12065 12067
* 5857 10370
spec 11766 10370 11767
* 70 10370
* 148 10348
= 12072 10349
refl 12071
law 12074
subst 12073 70 5857 11774 12075
= 1 12072
spec 11749 10370 11779
subst 12077 12071 12031 12078 12075
subst 12044 12071 12069 12076 12079
subst 12044 12069 12046 12070 12080
subst 12044 12046 11652 12068 12081
refl 12032
law 12083
subst 12043 12031 11652 12082 12084
subst 12035 12036 11666 12041 12085
+ 12017 1
* 112 12087
+ 12033 311
= 12088 12089
spec 10562 12013 10563
spec 12090 5 12091
subst 12030 12032 11666 12086 12092
refl 12027
law 12094
subst 12029 12022 11666 12093 12095
+ 1 12024
= 12025 12097
refl 12023
law 12099
subst 12098 70 5857 11774 12100
subst 12026 12027 11672 12096 12101
spec 10562 1 10563
spec 9758 12014 12103
subst 12021 12023 11672 12102 12104
subst 12021 11672 11654 11688 12105
= 11647 311
= 11646 1
+ 12014 1
+ 12018 5
= 12110 1
+ 12013 13
+ 12017 8
+ 5 12087
= 12113 12114
* 17 2439
+ 12116 8
+ 12116 1
+ 5 12118
= 12117 12119
all 12120
spec 34 12013 1430
spec 12121 1 12122
spec 12115 5 12123
+ 12013 8
+ 12017 18
= 12126 12087
refl 12125
law 12128
subst 12127 8 13 9940 12129
+ 12018 1
+ 12017 25
= 12131 12132
+ 12116 5
+ 12134 1
= 12135 12117
all 12136
spec 23 12013 1430
spec 12137 5 12138
spec 12133 1 12139
subst 12111 12125 12112 12130 12140
subst 12111 12112 12015 12124 12141
= 11646 13
= 11645 1
* 5 11661
* 17 5679
= 12146 1
+ 5 12013
spec 2538 12013 2539
* 5 5857
+ 1301 12150
* 17 5678
+ 9745 12152
= 12153 1
+ 5 12150
+ 17 12152
= 12156 25
= 12152 1
* 64 17
spec 10662 17 10663
* 59 17
* 69 112
= 12162 1036
refl 12161
law 12164
subst 12163 59 64 11742 12165
= 1 12162
spec 84 17 11752
subst 12167 12161 12150 12168 12165
subst 12158 12161 12159 12166 12169
subst 12158 12159 12013 12160 12170
refl 12155
law 12172
subst 12157 12150 12013 12171 12173
+ 1 12152
= 12153 12175
refl 12151
law 12177
subst 12176 1301 5 3965 12178
subst 12154 12155 12148 12174 12179
spec 9774 5857 9775
subst 12147 12151 12148 12180 12181
subst 12147 12148 12014 12149 12182
= 11645 70
refl 460
law 12185
subst 12184 459 11661 11888 12186
subst 12144 12145 12014 12183 12187
refl 461
law 12189
subst 12143 460 12014 12188 12190
subst 12108 12109 12015 12142 12191
refl 462
law 12193
subst 12107 461 12015 12192 12194
subst 12012 12016 11654 12106 12195
refl 463
law 12197
subst 12011 462 11654 12196 12198
subst 11649 11993 11930 12010 12199
subst 11649 11930 11655 11992 12200
subst 11649 11655 465 11929 12201
gen 12202
gen 12203
gen 12204
mp 469 11644 12205
intro 12206
* 6370 5
* 6994 1
s 12209
= 12208 12210
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
= 58 252
imp 12218 89
all 12219
spec 7781 193 1430
spec 293 1 1430
mp 293 12221 12222
= 113 127
imp 12224 89
all 12225
imp 12226 89
imp 692 186
imp 7646 12228
spec 11301 17 11302
spec 12229 112 12230
+ 193 5
= 12232 17
spec 478 5 1430
+ 6 17
= 12235 1
+ 51 13
+ 168 5
= 1 12238
= 12238 1
+ 4212 5
= 12241 1
+ 51 18
= 12243 289
refl 11159
law 12245
subst 12244 8 13 9940 12246
+ 4212 1
+ 51 25
= 12248 12249
spec 11697 5 11698
spec 12250 1 12251
subst 12242 11159 12237 12247 12252
= 12238 13
refl 7
law 12255
subst 12254 6 2534 2568 12256
subst 12240 11695 12237 12253 12257
subst 12239 7 12237 12258 12256
+ 289 5
spec 11697 1 11698
spec 11696 5 12261
= 12235 42
= 6 1
spec 15 1 1430
spec 14 51 12265
= 1 2537
= 2537 1
+ 1 0
s 12269
= 2545 193
add0 1
law 12272
refl 12270
law 12274
subst 12271 12269 1 12273 12275
addS 1 0
law 12277
subst 12268 12270 193 12276 12278
refl 5689
law 12280
subst 12267 5689 193 12279 12281
subst 12264 5689 289 12266 12282
refl 12232
law 12284
subst 12263 193 289 12283 12285
subst 12236 12260 12237 12262 12286
subst 12236 12237 7 12259 12287
subst 12236 7 17 1430 12288
mp 12233 12234 12289
intro 12290
mp 480 12231 12291
mp 12227 12292 1430
mp 9086 12223 12293
* 7931 5
s 11567
= 12295 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
* 6370 1
* 6369 6369
* 6369 12305
s 12306
= 12304 12307
imp 12308 89
all 12309
= 289 6369
imp 12311 89
all 12312
imp 12313 89
spec 404 437 1430
= 289 625
imp 12316 89
all 12317
imp 12318 89
imp 302 12319
imp 9264 12320
spec 309 168 1430
spec 12321 252 12322
mp 9260 12323 9295
mp 2778 12324 1430
mp 12314 12315 12325
* 620 747
s 12327
* 12328 5
s 11552
= 12329 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
* 618 7930
* 5607 12338
+ 12339 5
* 7931 12340
= 12341 12296
imp 12342 89
all 12343
imp 12344 89
* 356 6369
* 1320 12346
+ 12347 1
spec 12335 12348 1430
* 6370 12348
* 6994 12347
s 12351
= 12350 12352
spec 12343 12347 1430
= 12341 1
* 6370 12347
+ 12356 12304
* 7931 12339
+ 12358 12295
= 12359 1
+ 12356 12307
* 7930 7930
* 7930 12362
s 12363
+ 12358 12364
= 12365 1
* 570 12347
s 12367
+ 12356 12368
* 6932 12339
s 12370
+ 12358 12371
= 12372 1
+ 6370 570
* 12374 12347
s 12375
+ 7931 6932
* 12377 12339
s 12378
* 1 12339
s 12380
= 12379 12381
= 1 7023
= 7023 1
+ 356 168
* 12385 569
s 12386
+ 618 356
* 12388 576
s 12389
= 12390 1
+ 6369 570
s 12392
= 1 12377
+ 7931 1
+ 7930 1
s 12396
= 12395 12397
spec 11 6369 1430
spec 12398 570 12399
refl 12374
law 12401
subst 12394 12374 12393 12400 12402
= 12390 193
* 12388 1
+ 628 361
= 12405 12406
+ 620 5
* 12408 1
+ 8531 59
= 12409 12410
all 12411
spec 80 356 1430
spec 12412 168 12413
spec 12407 569 12414
refl 12387
law 12416
subst 12404 12386 12392 12415 12417
subst 12391 12393 12374 12403 12418
s 4033
= 7023 12420
+ 356 17
s 12422
= 1 12388
addS 356 17
law 12425
refl 12385
law 12427
subst 12424 12385 12423 12426 12428
= 620 193
+ 618 112
= 1 12431
refl 12422
law 12433
subst 12432 12422 127 1430 12434
refl 618
law 12436
subst 12430 127 12422 12435 12437
subst 9911 12423 12385 12429 12438
refl 6994
law 12440
subst 12421 618 12385 12439 12441
subst 12384 12387 12374 12419 12442
subst 12383 6994 12374 12443 12441
refl 12376
law 12445
subst 12382 12374 6994 12444 12446
+ 12356 12367
s 12448
+ 12358 12370
s 12450
= 12451 193
= 1 12378
* 12377 1
* 7931 1
* 6932 1
+ 12455 12456
= 12454 12457
+ 12328 5
* 12459 1
* 12328 1
+ 12461 59
= 12460 12462
all 12463
spec 80 6370 1430
spec 12464 570 12465
spec 12458 12347 12466
refl 12375
law 12468
subst 12453 12375 12448 12467 12469
refl 12449
law 12471
subst 12452 12448 12375 12470 12472
addS 12356 12367
law 12474
subst 12373 12449 12376 12473 12475
subst 12373 12376 12352 12447 12476
+ 12358 193
= 12365 12478
= 1 12370
= 12370 1
* 168 1320
* 569 12346
* 12482 12483
* 576 12338
* 1 12485
= 12486 12363
* 356 5607
= 1 12488
= 12488 1
* 168 5
* 356 12491
* 356 17
* 618 12493
= 12494 628
refl 12492
law 12496
subst 12495 12491 569 1430 12497
+ 12017 5678
+ 10370 12499
+ 5 12500
= 1 12494
= 12494 1
+ 5 10370
* 4214 12504
* 4268 10353
= 12506 1
+ 12504 12499
+ 10353 1
+ 17 11714
= 12509 12510
spec 9649 10370 9650
spec 12511 12499 12512
* 51 12504
* 112 12504
+ 12514 12515
* 51 10353
* 127 10353
+ 12517 12518
= 12519 1
+ 12504 12515
+ 10353 12518
= 12522 12509
= 12518 1
+ 5678 12017
spec 5686 12017 5687
* 112 10370
+ 148 12527
* 127 10348
+ 146 12529
= 12530 1
+ 5678 12527
+ 5683 12529
= 12533 5684
= 12529 1
* 5 406
* 17 3872
= 12537 70
refl 12536
law 12539
subst 12538 406 10348 10732 12540
* 5678 17
* 5683 1
* 17 1812
= 12543 12544
spec 11750 112 11751
spec 12545 17 12546
* 148 17
* 146 112
= 12549 1036
refl 12548
law 12551
subst 12550 148 5678 5691 12552
= 1 12549
* 146 1
* 127 70
= 12555 12556
spec 4161 5 4162
spec 12557 17 12558
subst 12554 12548 12527 12559 12552
subst 12535 12548 12542 12553 12560
subst 12535 12542 12536 12547 12561
subst 12535 12536 12017 12541 12562
refl 12532
law 12564
subst 12534 12527 12017 12563 12565
+ 1 12529
= 12530 12567
refl 12528
law 12569
subst 12568 148 5678 5691 12570
subst 12531 12532 12525 12566 12571
* 127 25
+ 146 1812
= 12573 12574
* 252 8
+ 4157 2727
= 12576 12577
all 12578
spec 74 112 1430
spec 12579 5 12580
spec 12575 10370 12581
subst 12524 12528 12525 12572 12582
subst 12524 12525 12499 12526 12583
refl 12521
law 12585
subst 12523 12515 12499 12584 12586
+ 1 12518
= 12519 12588
= 12517 1
* 51 10370
+ 218 12591
+ 2503 11104
= 12593 1
+ 5 12591
+ 17 11104
= 12596 25
spec 56 10370 1430
refl 12595
law 12599
subst 12597 12591 10370 12598 12600
+ 1 11104
= 12593 12602
refl 12592
law 12604
subst 12603 218 5 2561 12605
subst 12594 12595 12504 12601 12606
spec 11124 10370 11130
subst 12590 12592 12504 12607 12608
refl 12516
law 12610
subst 12589 12514 12504 12609 12611
subst 12520 12521 12508 12587 12612
spec 5848 12504 5854
subst 12507 12516 12508 12613 12614
subst 12507 12508 12501 12513 12615
* 4214 12491
* 4268 12493
= 12618 5846
= 12493 1
* 4212 5
* 4214 17
= 12622 1
+ 218 69
+ 2503 406
= 12625 1
+ 5 69
+ 17 406
= 12628 25
refl 12627
law 12630
subst 12629 69 10370 11918 12631
= 12625 12042
refl 12624
law 12634
subst 12633 218 5 2561 12635
subst 12626 12627 12504 12632 12636
= 11204 11207
spec 5852 17 5853
spec 12638 5 12639
subst 12623 12624 12504 12637 12640
= 12493 5857
refl 12491
law 12643
subst 12642 168 4212 4258 12644
subst 12620 12621 12504 12641 12645
refl 12617
law 12647
subst 12619 12491 12504 12646 12648
* 1 12493
= 12494 12650
subst 12651 356 4214 5880 12497
subst 12503 12617 12505 12649 12652
subst 12503 12505 12501 12616 12653
subst 12502 12492 12501 12654 12497
* 4212 5825
+ 17 5683
* 4214 12657
= 12658 1
+ 10370 12017
+ 5825 12660
+ 10348 12116
+ 12657 12662
= 12663 1
+ 5678 12660
+ 5 12665
+ 5683 12662
+ 17 12667
= 12668 25
= 12667 1
+ 10370 12525
+ 5683 12116
+ 10348 12672
= 12673 11714
refl 12671
law 12675
subst 12674 12525 12499 12526 12676
+ 5683 11714
+ 10348 5684
= 12678 12679
+ 854 8
+ 854 1
+ 5 12682
= 12681 12683
all 12684
spec 34 5678 1430
spec 12685 10370 12686
spec 12680 12017 12687
subst 12670 12671 12500 12677 12688
refl 12666
law 12690
subst 12669 12665 12500 12689 12691
+ 12657 1
+ 17 5684
= 12693 12694
spec 9649 5678 9650
spec 12695 12660 12696
subst 12664 12666 12501 12692 12697
* 51 5825
* 17 5825
+ 12699 12700
* 51 12657
* 112 12657
+ 12702 12703
= 12704 1
+ 5825 12700
+ 12657 12703
= 12707 12693
= 12703 1
+ 69 12152
* 112 5683
+ 406 12711
= 12712 1
+ 10370 12152
+ 10348 12711
= 12715 11714
= 12711 1
* 10370 112
spec 11788 112 11789
* 406 127
= 12720 4146
refl 12162
law 12722
subst 12721 69 10370 11918 12723
= 1 12720
spec 12060 112 12061
subst 12725 12162 12152 12726 12723
subst 12717 12162 12718 12724 12727
subst 12717 12718 12017 12719 12728
refl 12714
law 12730
subst 12716 12152 12017 12729 12731
+ 1 12711
= 12712 12733
refl 12710
law 12735
subst 12734 69 10370 11918 12736
subst 12713 12714 12660 12732 12737
* 112 25
+ 406 311
= 12739 12740
spec 10562 5 10563
spec 12741 5678 12742
subst 12709 12710 12660 12738 12743
refl 12706
law 12745
subst 12708 12700 12660 12744 12746
+ 1 12703
= 12704 12748
= 12702 1
+ 218 11824
* 51 5683
+ 2503 12752
= 12753 1
+ 5 11824
+ 17 12752
= 12756 25
spec 56 5678 1430
refl 12755
law 12759
subst 12757 11824 5678 12758 12760
+ 1 12752
= 12753 12762
refl 12751
law 12764
subst 12763 218 5 2561 12765
subst 12754 12755 5825 12761 12766
spec 11124 5678 11130
subst 12750 12751 5825 12767 12768
refl 12701
law 12770
subst 12749 12699 5825 12769 12771
subst 12705 12706 12661 12747 12772
spec 12638 5825 12639
subst 12659 12701 12661 12773 12774
subst 12659 12661 12501 12698 12775
* 4212 1320
* 4214 5607
= 12778 11204
refl 12777
law 12780
subst 12779 1320 5825 5884 12781
* 1 5607
= 12488 12783
refl 12482
law 12785
subst 12784 168 4212 4258 12786
subst 12490 12777 12656 12782 12787
subst 12490 12656 12501 12776 12788
subst 12490 12501 12492 12655 12789
subst 12490 12492 6369 12498 12790
subst 12489 12482 6369 12791 12786
* 7930 1
= 12793 12363
= 1 12485
= 12485 1
* 569 356
* 12797 6369
* 576 618
* 12799 7930
* 1 7930
= 12800 12801
* 576 1
= 12803 4033
spec 66 569 1430
spec 12804 356 12805
refl 12798
law 12807
subst 12802 12797 6369 12806 12808
= 1 12800
* 12799 1
* 576 628
= 12811 12812
* 747 5
* 12814 1
* 747 59
= 12815 12816
all 12817
spec 86 569 1430
spec 12818 356 12819
spec 12813 6369 12820
subst 12810 12798 12483 12821 12808
subst 12796 12798 12305 12809 12822
refl 12483
law 12824
subst 12795 12483 12305 12823 12825
refl 12306
law 12827
subst 12794 12305 12483 12826 12828
subst 12487 6369 12482 12792 12829
* 5607 1
* 6932 12831
* 12488 12803
= 12832 12833
* 6978 59
* 747 1
* 625 12836
= 12835 12837
all 12838
* 5029 59
* 1009 70
= 12840 12841
all 12842
all 12843
spec 412 168 1430
spec 12844 569 12845
spec 12839 1320 12846
spec 12834 12346 12847
subst 12481 12484 12306 12830 12848
refl 12367
law 12850
subst 12480 12367 12306 12849 12851
refl 12361
law 12853
subst 12479 12306 12367 12852 12854
subst 12366 12369 12352 12477 12855
+ 12358 1
= 12359 12857
refl 12357
law 12859
subst 12858 12304 12307 1430 12860
subst 12360 12361 12352 12856 12861
+ 12339 1
* 7931 12863
+ 12358 12455
= 12864 12865
* 12328 8
+ 12329 12461
= 12867 12868
all 12869
spec 74 6370 1430
spec 12870 12347 12871
spec 12866 1 12872
subst 12355 12357 12352 12862 12873
mp 12353 12354 12874
intro 12875
mp 12345 12349 12876
intro 12877
mp 12337 1430 12878
intro 12879
gen 12880
mp 12310 12326 12881
intro 12882
dne 12883
mp 12303 1430 12884
intro 12885
gen 12886
mp 12220 12294 12887
intro 12888
dne 12889
mp 12217 1430 12890
intro 12891
gen 12892
mp 435 1430 12893
intro 12894
dne 12895
intro 12896
intro 12897
intro 12898
intro 12899
gen 12900
gen 12901
gen 12902
gen 12903
mp 458 12207 12904
intro 12905
* 3872 69
= 12907 1
* 112 83
* 112 69
* 127 12910
= 12911 1
* 112 10661
* 146 148
= 1 12914
spec 12557 70 12558
refl 408
law 12917
subst 12915 408 12913 12916 12918
= 12911 1812
= 12910 1
* 17 148
= 1 12922
= 12922 1
= 12922 70
refl 10661
law 12926
subst 12925 70 5857 11774 12927
subst 12924 12150 12013 12171 12928
subst 12923 10661 12013 12929 12927
* 17 64
= 12527 1
* 1 69
= 12536 59
refl 12933
law 12935
subst 12934 69 10370 11918 12936
* 5857 5
spec 11766 5 11767
* 70 5
= 12548 5857
refl 12940
law 12942
subst 12941 70 5857 11774 12943
= 1 12548
spec 11749 5 11779
subst 12945 12940 12931 12946 12943
subst 12932 12940 12938 12944 12947
subst 12932 12938 12933 12939 12948
subst 12932 12933 12013 12937 12949
= 12910 311
refl 83
law 12952
subst 12951 59 64 11742 12953
subst 12921 12931 12013 12950 12954
subst 12921 12013 10661 12930 12955
refl 12909
law 12957
subst 12920 83 10661 12956 12958
subst 12912 12913 408 12919 12959
spec 11040 59 11041
subst 12908 12909 408 12960 12961
gen 12962
gen 12963
gen 12964
gen 12965
mp 413 12906 12966
intro 12967
spec 395 1 1430
mp 302 12969 1430
* 168 1
* 17 11650
s 12972
= 12971 12973
imp 12974 89
all 12975
imp 12976 89
s 59
* 6 12978
= 12979 399
spec 12975 12978 1430
s 64
* 193 12982
* 1 1
* 1 12984
s 12985
= 12983 12986
subst 1797 5 193 1430 4130
* 6 5
s 12989
* 6611 12990
= 12991 1
+ 12984 12985
+ 12984 12993
+ 12984 12994
+ 1 12995
+ 1 12996
+ 1 12997
+ 51 12998
+ 51 12999
* 193 193
* 193 13001
s 13002
* 6 6
* 6 13004
s 13005
= 1 13006
= 13006 1
+ 12999 51
+ 397 398
+ 397 13010
+ 397 13011
+ 5 13012
+ 5 13013
+ 5 13014
+ 51 13015
+ 13016 51
= 13017 1
+ 12998 51
+ 51 13019
+ 13015 51
+ 51 13021
= 13022 289
= 13021 1
+ 51 12997
+ 1 13025
spec 11160 12997 11162
+ 12997 51
+ 1 13028
+ 13014 51
+ 5 13030
= 13031 8
= 13030 1
+ 51 12996
+ 1 13034
spec 11160 12996 11162
+ 12996 51
+ 1 13037
+ 13013 51
+ 5 13039
= 13040 8
= 13039 1
+ 51 12995
+ 1 13043
spec 11160 12995 11162
+ 12995 51
+ 1 13046
+ 13012 51
+ 5 13048
= 13049 8
= 13048 1
+ 51 12994
+ 12984 13052
+ 397 289
+ 397 1
+ 51 13055
= 13054 13056
+ 11650 8
+ 11650 1
+ 5 13059
= 13058 13060
all 13061
spec 34 12984 1430
spec 13062 51 13063
spec 13057 12994 13064
+ 12994 51
+ 12984 13066
+ 13011 51
+ 397 13068
= 13069 13055
= 13068 1
+ 51 12993
+ 12984 13072
spec 13057 12993 13064
+ 12993 51
+ 12984 13075
+ 13010 51
+ 397 13077
= 13078 13055
= 13077 1
+ 51 12985
+ 12984 13081
spec 13057 12985 13064
+ 12985 51
+ 12984 13084
+ 398 51
+ 397 13086
= 13087 13055
+ 398 1
+ 1 398
= 13089 13090
spec 15 12985 1430
spec 13091 51 13092
refl 13085
law 13094
subst 13088 13084 13081 13093 13095
+ 13010 1
+ 397 13089
= 13097 13098
+ 11650 5
+ 13100 1
= 13101 13058
all 13102
spec 23 12984 1430
spec 13103 12985 13104
spec 13099 51 13105
subst 13080 13085 13082 13096 13106
subst 13080 13082 13072 13083 13107
refl 13076
law 13109
subst 13079 13075 13072 13108 13110
+ 13011 1
+ 397 13097
= 13112 13113
spec 13103 12993 13104
spec 13114 51 13115
subst 13071 13076 13073 13111 13116
subst 13071 13073 13052 13074 13117
refl 13067
law 13119
subst 13070 13066 13052 13118 13120
+ 13012 1
+ 397 13112
= 13122 13123
spec 13103 12994 13104
spec 13124 51 13125
subst 13051 13067 13053 13121 13126
subst 13051 13053 13043 13065 13127
refl 13047
law 13129
subst 13050 13046 13043 13128 13130
+ 13013 1
+ 5 13122
= 13132 13133
spec 22 12995 9692
spec 13134 51 13135
subst 13042 13047 13044 13131 13136
subst 13042 13044 13034 13045 13137
refl 13038
law 13139
subst 13041 13037 13034 13138 13140
+ 13014 1
+ 5 13132
= 13142 13143
spec 22 12996 9692
spec 13144 51 13145
subst 13033 13038 13035 13141 13146
subst 13033 13035 13025 13036 13147
refl 13029
law 13149
subst 13032 13028 13025 13148 13150
+ 13015 1
+ 5 13142
= 13152 13153
spec 22 12997 9692
spec 13154 51 13155
subst 13024 13029 13026 13151 13156
subst 13024 13026 12999 13027 13157
refl 13020
law 13159
subst 13023 13019 12999 13158 13160
+ 13016 1
+ 51 13152
= 13162 13163
spec 11697 12998 11698
spec 13164 51 13165
subst 13018 13020 13000 13161 13166
s 12999
= 1 13017
+ 12999 0
s 13170
+ 13016 0
s 13172
= 13173 193
add0 12999
law 13175
refl 13171
law 13177
subst 13174 13170 12999 13176 13178
addS 12999 0
law 13180
subst 13018 13171 13168 13179 13181
refl 13009
law 13183
subst 13169 13009 13168 13182 13184
= 13006 193
= 13005 1
+ 1 12984
+ 1 13188
+ 51 13189
* 289 13190
+ 5 397
+ 5 13192
+ 51 13193
* 2534 13194
= 13195 1
+ 1 12994
+ 13190 13197
+ 5 13011
+ 13194 13199
= 13200 1
+ 13189 13197
+ 51 13202
+ 13193 13199
+ 51 13204
= 13205 289
= 13204 1
+ 13188 13197
+ 1 13208
+ 13192 13199
+ 5 13210
= 13211 8
= 13210 1
+ 12984 13197
+ 1 13214
+ 397 13199
+ 5 13216
= 13217 8
+ 397 8
+ 5 13055
= 13219 13220
spec 13062 1 13063
spec 13221 12994 13222
refl 13215
law 13224
subst 13218 13214 12996 13223 13225
+ 13192 1
= 13227 13220
spec 22 12984 9692
spec 13228 13197 13229
subst 13213 13215 12997 13226 13230
refl 13209
law 13232
subst 13212 13208 12997 13231 13233
+ 13193 1
+ 5 13227
= 13235 13236
spec 22 13188 9692
spec 13237 13197 13238
subst 13207 13209 12998 13234 13239
refl 13203
law 13241
subst 13206 13202 12998 13240 13242
+ 13194 1
+ 51 13235
= 13244 13245
spec 11697 13189 11698
spec 13246 13197 13247
subst 13201 13203 12999 13243 13248
* 51 13190
* 1 13190
+ 13250 13251
* 51 13194
* 5 13194
+ 13253 13254
= 13255 1
+ 13190 13251
+ 13194 13254
= 13258 13244
= 13254 1
* 1 13189
+ 52 13261
* 5 13193
+ 1301 13263
= 13264 1
+ 1 13261
+ 5 13263
= 13267 8
= 13263 1
* 1 13188
+ 12984 13270
* 5 13192
+ 397 13272
= 13273 13055
* 5 8
+ 397 59
= 13275 13276
spec 73 1 9795
spec 13277 12984 13278
refl 13271
law 13280
subst 13274 13270 12993 13279 13281
spec 13277 13188 13278
subst 13269 13271 12994 13282 13283
refl 13266
law 13285
subst 13268 13261 12994 13284 13286
+ 1 13263
= 13264 13288
refl 13262
law 13290
subst 13289 52 1 9803 13291
subst 13265 13266 13197 13287 13292
spec 9810 13189 9811
subst 13260 13262 13197 13293 13294
refl 13257
law 13296
subst 13259 13251 13197 13295 13297
+ 1 13254
= 13255 13299
= 13253 1
* 51 13189
+ 2359 13302
* 51 13193
+ 2359 13304
= 13305 1
+ 51 13302
+ 51 13304
= 13308 289
= 13304 1
* 51 13188
+ 55 13311
* 51 13192
+ 218 13313
= 13314 1
+ 1 13311
+ 5 13313
= 13317 8
= 13313 1
* 51 12984
+ 55 13320
* 51 397
+ 218 13322
= 13323 1
+ 1 13320
+ 5 13322
= 13326 8
spec 56 12984 1430
refl 13325
law 13329
subst 13327 13320 12984 13328 13330
+ 1 13322
= 13323 13332
refl 13321
law 13334
subst 13333 55 1 2438 13335
subst 13324 13325 13188 13331 13336
spec 11128 1 11129
spec 11127 12984 13338
subst 13319 13321 13188 13337 13339
refl 13316
law 13341
subst 13318 13311 13188 13340 13342
+ 1 13313
= 13314 13344
refl 13312
law 13346
subst 13345 55 1 2438 13347
subst 13315 13316 13189 13343 13348
spec 11127 13188 13338
subst 13310 13312 13189 13349 13350
refl 13307
law 13352
subst 13309 13302 13189 13351 13353
+ 1 13304
= 13305 13355
refl 13303
law 13357
subst 13356 2359 51 2360 13358
subst 13306 13307 13190 13354 13359
spec 11842 13189 11843
subst 13301 13303 13190 13360 13361
refl 13252
law 13363
subst 13300 13250 13190 13362 13364
subst 13256 13257 13198 13298 13365
spec 5852 1 5853
spec 5851 13190 13367
subst 13196 13252 13198 13366 13368
subst 13196 13198 12999 13249 13369
* 289 13001
* 2534 13004
= 13372 5849
= 13004 1
* 289 289
* 2534 2534
= 13376 1
+ 289 13188
spec 11696 13188 12261
* 1 289
+ 11840 13380
* 51 2534
* 5 2534
+ 13382 13383
= 13384 1
+ 289 13380
+ 2534 13383
= 13387 11695
= 13383 1
+ 52 12984
+ 1301 397
+ 1 397
= 13391 13392
refl 13390
law 13394
subst 13393 52 1 9803 13395
spec 9810 1 9811
subst 13389 13390 13188 13396 13397
refl 13386
law 13399
subst 13388 13380 13188 13398 13400
+ 1 13383
= 13384 13402
= 13382 1
+ 2359 218
= 13405 1
+ 51 55
+ 51 218
= 13408 289
refl 13407
law 13410
subst 13409 55 1 2438 13411
+ 1 218
= 13405 13413
refl 11841
law 13415
subst 13414 2359 51 2360 13416
subst 13406 13407 289 13412 13417
spec 11842 1 11843
subst 13404 11841 289 13418 13419
refl 13381
law 13421
subst 13403 11840 289 13420 13422
subst 13385 13386 13378 13401 13423
spec 5851 289 13367
subst 13377 13381 13378 13424 13425
subst 13377 13378 13190 13379 13426
* 289 193
* 2534 6
= 13429 5849
refl 13428
law 13431
subst 13430 193 289 12283 13432
* 1 6
= 13004 13434
refl 13001
law 13436
subst 13435 193 289 12283 13437
subst 13374 13428 13375 13433 13438
subst 13374 13375 13190 13427 13439
refl 13371
law 13441
subst 13373 13001 13190 13440 13442
* 1 13004
= 13005 13444
refl 13002
law 13446
subst 13445 193 289 12283 13447
subst 13187 13371 13191 13443 13448
subst 13187 13191 12999 13370 13449
refl 13003
law 13451
subst 13186 13002 12999 13450 13452
subst 13008 13168 13009 13185 13453
subst 13008 13009 13000 13167 13454
subst 13007 13003 13000 13455 13452
+ 51 289
+ 51 13188
* 13457 13458
+ 51 2534
+ 51 13192
* 13460 13461
= 13462 1
+ 1 13197
+ 51 13464
+ 13458 13465
+ 5 13199
+ 51 13467
+ 13461 13468
= 13469 1
+ 13188 13465
+ 51 13471
+ 13192 13468
+ 51 13473
= 13474 289
= 13473 1
+ 12984 13465
+ 1 13477
+ 397 13468
+ 5 13479
= 13480 8
= 13479 1
+ 12984 13464
+ 51 13483
+ 397 13467
+ 51 13485
= 13486 289
= 13485 1
spec 13221 13197 13222
subst 13488 13215 12997 13226 13489
refl 13484
law 13491
subst 13487 13483 12997 13490 13492
spec 13057 13464 13064
subst 13482 13484 13025 13493 13494
refl 13478
law 13496
subst 13481 13477 13025 13495 13497
spec 13228 13465 13229
subst 13476 13478 13026 13498 13499
subst 13476 13026 12999 13027 13500
refl 13472
law 13502
subst 13475 13471 12999 13501 13503
+ 13461 1
+ 51 13227
= 13505 13506
spec 11697 13188 11698
spec 13507 13465 13508
subst 13470 13472 13000 13504 13509
* 51 13458
* 289 13458
+ 13511 13512
* 51 13461
* 2534 13461
+ 13514 13515
= 13516 1
+ 13458 13512
+ 13461 13515
= 13519 13505
= 13515 1
+ 1 12993
+ 13458 13522
+ 5 13010
+ 13461 13524
= 13525 1
+ 13188 13522
+ 51 13527
+ 13192 13524
+ 51 13529
= 13530 289
= 13529 1
+ 12984 13522
+ 1 13533
+ 397 13524
+ 5 13535
= 13536 8
spec 13221 12993 13222
refl 13534
law 13539
subst 13537 13533 13197 13538 13540
spec 13228 13522 13229
subst 13532 13534 13464 13541 13542
refl 13528
law 13544
subst 13531 13527 13464 13543 13545
spec 13507 13522 13508
subst 13526 13528 13465 13546 13547
* 1 13458
+ 13511 13549
* 5 13461
+ 13514 13551
= 13552 1
+ 13458 13549
+ 13461 13551
= 13555 13505
= 13551 1
+ 52 13270
+ 1301 13272
= 13559 1
+ 1 13270
+ 5 13272
= 13562 8
refl 13561
law 13564
subst 13563 13270 12993 13279 13565
+ 1 13272
= 13559 13567
refl 13558
law 13569
subst 13568 52 1 9803 13570
subst 13560 13561 13522 13566 13571
spec 9810 13188 9811
subst 13557 13558 13522 13572 13573
refl 13554
law 13575
subst 13556 13549 13522 13574 13576
+ 1 13551
= 13552 13578
= 13514 1
+ 2359 13311
+ 2359 13313
= 13582 1
+ 51 13311
+ 51 13313
= 13585 289
refl 13584
law 13587
subst 13586 13311 13188 13340 13588
= 13582 13344
refl 13581
law 13591
subst 13590 2359 51 2360 13592
subst 13583 13584 13458 13589 13593
spec 11842 13188 11843
subst 13580 13581 13458 13594 13595
refl 13550
law 13597
subst 13579 13511 13458 13596 13598
subst 13553 13554 13523 13577 13599
spec 5851 13458 13367
subst 13521 13550 13523 13600 13601
subst 13521 13523 13465 13548 13602
refl 13518
law 13604
subst 13520 13512 13465 13603 13605
+ 1 13515
= 13516 13607
refl 13513
law 13609
subst 13608 13511 13458 13596 13610
subst 13517 13518 13466 13606 13611
* 13460 1
+ 55 5849
= 13613 13614
spec 5852 289 5853
spec 13615 13458 13616
subst 13463 13513 13466 13612 13617
subst 13463 13466 13000 13510 13618
* 193 1
s 13620
* 13457 13621
* 13460 12990
= 13623 13613
= 12990 1
+ 13188 51
+ 13192 51
= 13627 1
+ 51 12984
+ 1 13629
spec 11160 12984 11162
+ 12984 51
+ 1 13632
+ 397 51
+ 5 13634
= 13635 8
= 13055 13392
spec 15 12984 1430
spec 13637 51 13638
refl 13633
law 13640
subst 13636 13632 13629 13639 13641
spec 13228 51 13229
subst 13628 13633 13630 13642 13643
subst 13628 13630 13458 13631 13644
s 13188
= 1 13627
+ 13188 0
s 13648
+ 13192 0
s 13650
= 13651 193
add0 13188
law 13653
refl 13649
law 13655
subst 13652 13648 13188 13654 13656
addS 13188 0
law 13658
subst 13628 13649 13646 13657 13659
refl 13626
law 13661
subst 13647 13626 13646 13660 13662
= 12990 193
= 12989 1
* 289 1
* 2534 5
= 13667 1
+ 55 12984
+ 218 397
= 13670 13392
refl 13669
law 13672
subst 13671 55 1 2438 13673
spec 5851 1 13367
subst 13668 13669 13188 13674 13675
= 12989 64
refl 13620
law 13678
subst 13677 193 289 12283 13679
subst 13665 13666 13188 13676 13680
refl 13621
law 13682
subst 13664 13620 13188 13681 13683
subst 13625 13646 13626 13663 13684
subst 13625 13626 13458 13645 13685
refl 13622
law 13687
subst 13624 13621 13458 13686 13688
* 1 12990
= 12991 13690
s 193
= 6611 1
+ 289 51
+ 2534 51
= 13695 1
+ 51 5689
+ 51 2537
= 13698 289
refl 13697
law 13700
subst 13699 5689 289 12266 13701
spec 11696 51 12261
subst 13696 13697 13457 13702 13703
s 289
= 1 13695
+ 289 0
s 13707
+ 2534 0
s 13709
= 13710 193
add0 289
law 13712
refl 13708
law 13714
subst 13711 13707 289 13713 13715
addS 289 0
law 13717
subst 13696 13708 13705 13716 13718
refl 13694
law 13720
subst 13706 13694 13705 13719 13721
= 6611 193
refl 13692
law 13724
subst 13723 193 289 12283 13725
subst 13693 13705 13694 13722 13726
subst 13693 13694 13457 13704 13727
* 13692 13621
refl 13729
law 13730
subst 13691 13692 13457 13728 13731
subst 12992 13622 13459 13689 13732
subst 12992 13459 13000 13619 13733
subst 12992 13000 13003 13456 13734
subst 12987 193 5 12988 13735
mp 12980 12981 13736
intro 13737
mp 12977 1430 13738
intro 13739
gen 13740
mp 196 12970 13741
intro 13742
dne 13743
intro 13744
gen 13745
mp 405 12968 13746
intro 13747
spec 198 1 1430
mp 302 3266 1430
mp 1770 13750 3275
intro 13751
mp 192 13749 13752
intro 13753
gen 13754
mp 396 13748 13755
intro 13756
imp 383 89
all 13758
= 8324 17
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 673 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
* 193 5
spec 373 13770 1430
spec 13769 17 13771
imp 681 89
all 13773
imp 13774 89
spec 13773 1 1430
imp 8331 681
* 438 1
+ 13778 5
= 13779 569
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 6099 13784
imp 13785 89
imp 13786 6108
all 13787
= 376 576
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 242 13793
imp 13794 89
= 576 244
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 242 13800
imp 13801 89
imp 13795 13802
all 13803
all 13804
spec 387 112 1430
spec 13805 17 13806
spec 13788 5 13807
spec 13777 1 13808
mp 383 13809 1430
mp 251 13776 13810
intro 13811
mp 13775 1430 13812
intro 13813
gen 13814
mp 13759 13772 13815
intro 13816
dne 13817
gen 13818
gen 13819
gen 13820
mp 394 13757 13821
intro 13822
mp 382 1430 8470
intro 13824
dne 13825
mp 242 1430 13826
mp 380 1430 1430
intro 13828
intro 13829
mp 382 1430 13830
intro 13831
dne 13832
spec 521 1 1430
= 252 1
= 1 8483
subst 13836 376 127 1430 8494
subst 13835 376 244 8495 13837
mp 245 13834 13838
intro 13839
mp 523 1430 13840
intro 13841
gen 13842
mp 379 13833 13843
intro 13844
dne 13845
mp 248 13827 13846
intro 13847
intro 13848
gen 13849
gen 13850
gen 13851
gen 13852
mp 388 13823 13853
intro 13854
= 362 168
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 360 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 372 13865
all 13866
= 7 168
imp 13868 89
all 13869
imp 13870 89
+ 12971 5
= 13872 0
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13871 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
ind 372
+ 58 0
= 13884 0
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 293 13889
imp 13890 89
spec 13880 0 1430
mp 293 1430 12222
* 193 0
+ 13894 0
= 13895 0
spec 13886 0 1430
* 6 0
+ 13898 0
= 13899 1
mul0 193
law 13901
add0 13894
law 13903
subst 13900 13894 0 13902 13904
mp 13896 13897 13905
intro 13906
mp 13888 13893 13907
intro 13908
mp 13891 13892 13909
intro 13910
mp 13882 13883 13911
+ 628 5
= 13913 356
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 11323 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
mp 366 1430 1430
intro 13924
intro 13925
mp 368 1430 13926
intro 13927
dne 13928
+ 8531 5
= 13930 618
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 11410 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
= 6 356
imp 13941 89
= 6308 618
imp 13943 89
all 13944
imp 13945 89
+ 628 168
= 13947 356
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13946 13952
imp 13953 89
spec 13938 6 1430
imp 2530 89
= 6313 5
imp 13957 89
all 13958
imp 13959 89
imp 13956 13960
imp 1491 13961
spec 210 6 1430
spec 13962 356 13963
mp 7662 13964 1430
mp 13942 13965 1430
mp 13946 1430 13966
+ 361 6
= 13968 168
spec 13949 1 1430
+ 625 168
= 13971 1
s 362
s 8516
= 13974 193
refl 13973
law 13976
subst 13975 362 17 1430 13977
addS 361 5
law 13979
subst 13972 13973 168 13978 13980
mp 13969 13970 13981
intro 13982
mp 13951 13967 13983
intro 13984
mp 13954 13955 13985
intro 13986
mp 13940 1430 13987
intro 13988
+ 628 0
= 13990 356
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 9264 13995
imp 13996 89
spec 13938 0 1430
spec 293 112 1430
mp 9264 1430 13999
* 356 193
+ 14001 0
= 14002 168
spec 13992 193 1430
+ 8949 0
= 14005 1
+ 361 356
= 8795 1
+ 64 1
+ 64 168
= 14009 14010
= 1 618
= 1 168
refl 6
law 14014
subst 14013 6 356 1430 14015
refl 356
law 14017
subst 14012 356 6 14016 14018
+ 58 6
refl 14020
law 14021
subst 14011 6 356 14019 14022
subst 14008 13968 168 13981 14023
mulS 356 1
law 14025
add0 14001
law 14027
subst 14006 14001 14007 14026 14028
subst 14006 14007 168 14024 14029
mp 14003 14004 14030
intro 14031
mp 13994 14000 14032
intro 14033
mp 13997 13998 14034
intro 14035
mp 13940 1430 14036
intro 14037
mp 13942 13989 14038
intro 14039
dne 14040
mp 13940 1430 14041
intro 14042
gen 14043
mp 365 13929 14044
intro 14045
dne 14046
intro 14047
mp 368 1430 8686
intro 14049
dne 14050
mp 360 14048 14051
mp 13923 1430 14052
intro 14053
gen 14054
mp 371 1430 14055
intro 14056
dne 14057
intro 14058
gen 14059
mp 13867 13912 14060
gen 14061
mp 374 13855 14062
intro 14063
= 8 356
imp 14065 89
all 14066
imp 14067 89
imp 14068 341
imp 302 14069
all 14070
imp 14071 345
imp 14072 89
imp 14073 89
imp 302 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 353 14079
all 14080
= 8 0
imp 14082 89
all 14083
imp 14084 89
imp 14085 341
imp 302 14086
all 14087
imp 14088 200
imp 14089 89
imp 14090 89
imp 302 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
ind 353
= 59 168
imp 14098 89
all 14099
imp 14100 89
imp 14085 14101
imp 302 14102
all 14103
imp 102 89
imp 14104 14105
imp 14106 89
imp 14107 89
imp 293 14108
imp 14109 89
spec 14094 193 1430
= 289 0
imp 14112 89
all 14113
imp 14114 89
spec 181 0 1430
spec 2707 1 2708
spec 2706 0 14117
mp 302 14118 1430
mp 14085 14119 1430
mp 14115 14116 14120
intro 14121
dne 14122
intro 14123
intro 14124
gen 14125
mp 14104 1430 14126
mp 102 14127 8306
intro 14128
mp 14107 13893 14129
intro 14130
mp 14110 14111 14131
intro 14132
mp 14096 14097 14133
= 8 618
imp 14135 89
all 14136
imp 14137 89
imp 14138 341
imp 302 14139
all 14140
imp 692 89
imp 14141 14142
imp 14143 89
imp 14144 89
imp 302 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
* 5 168
= 289 14151
imp 14152 89
all 14153
imp 14154 89
* 17 356
= 59 14156
imp 14157 89
all 14158
imp 14159 89
imp 14068 14160
imp 302 14161
all 14162
= 113 14151
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14163 14168
imp 14169 89
imp 14170 89
imp 14155 14171
imp 14172 89
spec 14148 13434 1430
= 289 168
imp 14175 89
all 14176
imp 14177 89
spec 308 6 4992
mp 302 14179 1430
spec 293 5 1430
mp 14178 14180 14181
mp 14155 1430 14182
imp 14013 89
= 70 112
imp 14185 89
all 14186
imp 14187 89
= 70 148
imp 14189 89
all 14190
imp 14191 89
imp 14188 14192
spec 322 1 1430
spec 321 5 14194
spec 14193 168 14195
imp 421 473
imp 302 14197
spec 14198 1 1430
mp 302 14199 1430
spec 324 17 11533
spec 209 168 9040
mp 14068 14202 1430
mp 14184 14203 1430
mp 360 14201 14204
mp 337 14200 14205
mp 341 14196 14206
mp 14160 1430 14207
intro 14208
= 64 14151
spec 14158 5 1430
= 5857 14156
subst 1400 1 168 1430 3274
* 1 356
= 361 14214
spec 66 168 1430
spec 14215 5 14216
subst 14212 168 1 14213 14217
mp 14210 14211 14218
intro 14219
mp 14160 1430 14220
intro 14221
mp 14184 14209 14222
intro 14223
dne 14224
intro 14225
intro 14226
gen 14227
mp 14163 1430 14228
= 8 14151
imp 14230 89
all 14231
imp 14232 89
spec 4900 1 4901
spec 9205 13434 14234
mp 121 14235 1430
spec 332 1 1430
spec 331 6 14237
mp 14178 14238 14181
mp 14233 14236 14239
mp 14167 14229 14240
intro 14241
mp 14170 14183 14242
intro 14243
mp 14173 14174 14244
intro 14245
intro 14246
mp 121 1430 1430
intro 14248
intro 14249
mp 346 1430 14250
intro 14251
dne 14252
mp 121 14247 14253
intro 14254
mp 344 1430 1430
intro 14256
intro 14257
mp 346 1430 14258
intro 14259
dne 14260
mp 344 14255 14261
intro 14262
mp 347 1430 1430
intro 14264
intro 14265
mp 349 1430 14266
intro 14267
dne 14268
mp 347 14263 14269
intro 14270
mp 349 1430 7624
intro 14272
dne 14273
mp 302 14271 14274
intro 14275
mp 350 14276 1430
mp 14150 1430 14277
intro 14278
gen 14279
mp 352 1430 14280
intro 14281
dne 14282
intro 14283
gen 14284
mp 14081 14134 14285
gen 14286
mp 355 14064 14287
intro 14288
+ 9745 1
= 14290 69
imp 14291 89
all 14292
imp 14293 89
= 25 9745
imp 14295 89
all 14296
imp 14297 89
= 113 2375
imp 14299 89
all 14300
imp 14301 89
+ 2375 1
= 14303 5
imp 14304 89
all 14305
imp 14306 89
imp 14307 121
imp 14302 14308
spec 9206 1301 9207
spec 14309 59 14310
= 5 1301
spec 9047 1301 9048
= 1 9745
refl 1301
law 14315
subst 14314 1301 5 3965 14316
mp 14312 14313 14317
mp 14298 14311 14318
= 14303 148
imp 14320 89
all 14321
imp 14322 89
imp 302 14323
imp 11345 14324
= 147 2608
imp 14326 89
all 14327
imp 14328 89
imp 108 14329
imp 9256 14330
all 14331
= 3130 112
imp 14333 89
all 14334
imp 14335 89
= 2573 148
imp 14337 89
all 14338
imp 14339 89
imp 108 14340
imp 14336 14341
all 14342
all 14343
spec 157 5 1430
spec 14344 5 14345
spec 14332 51 14346
spec 14325 1 14347
mp 2615 14348 2719
mp 302 14349 1430
mp 14294 14319 14350
intro 14351
gen 14352
gen 14353
mp 333 14289 14354
intro 14355
+ 2541 1
= 14357 2537
imp 14358 89
all 14359
imp 14360 89
= 4293 18
imp 14362 89
all 14363
imp 14364 89
imp 14365 9203
all 14366
spec 166 5 1430
spec 14367 1 14368
spec 164 51 14369
= 169 2537
imp 14371 89
all 14372
imp 14373 89
= 14357 168
imp 14375 89
all 14376
imp 14377 89
+ 4244 1
= 14379 356
imp 14380 89
all 14381
imp 14382 89
= 14379 5
imp 14384 89
all 14385
imp 14386 89
imp 1491 14387
imp 14383 14388
+ 4280 1
= 14390 17
imp 14391 89
all 14392
imp 14393 89
= 14390 5
imp 14395 89
all 14396
imp 14397 89
imp 108 14398
imp 14394 14399
all 14400
spec 125 2537 1430
spec 14401 6 14402
spec 14389 5689 14403
= 2537 6
imp 2543 14387
spec 110 2537 1430
spec 14406 6 14407
subst 14013 6 2534 2568 14015
subst 2543 2534 6 14409 2540
mp 14405 14408 14410
mp 14378 14404 14411
= 7 2537
imp 14413 89
all 14414
imp 14415 89
= 722 168
imp 14417 89
all 14418
imp 14419 89
imp 186 1491
imp 14420 14421
spec 2498 193 2500
spec 14422 5689 14423
mp 173 14424 1430
= 193 5689
imp 12264 186
spec 110 193 1430
spec 14427 5689 14428
subst 12267 5689 289 12266 12281
subst 12264 289 5689 14430 12283
mp 14426 14429 14431
mp 14416 14425 14432
mp 14374 14412 14433
mp 14361 14370 14434
intro 14435
gen 14436
gen 14437
mp 326 14356 14438
intro 14439
= 1812 406
imp 14441 89
all 14442
imp 14443 89
* 112 64
= 14445 69
spec 14442 64 1430
* 127 10370
= 14448 1
* 311 5
* 2608 17
= 14451 5857
refl 14450
law 14453
subst 14452 311 17 1430 14454
= 1 14451
spec 4156 5 4163
subst 14456 14450 14445 14457 14454
subst 14449 14450 69 14455 14458
mp 14446 14447 14459
intro 14460
mp 14444 1430 14461
intro 14462
gen 14463
mp 314 1430 14464
intro 14465
dne 14466
intro 14467
gen 14468
gen 14469
gen 14470
mp 323 14440 14471
intro 14472
+ 2359 1
= 14474 69
imp 14475 89
all 14476
imp 14477 89
= 289 2359
imp 14479 89
all 14480
imp 14481 89
= 14474 5
imp 14483 89
all 14484
imp 14485 89
imp 14486 302
imp 14482 14487
spec 2707 2359 2708
spec 14488 59 14489
= 51 2359
imp 1758 302
spec 110 51 1430
spec 14492 2359 14493
= 1 2359
refl 2359
law 14496
subst 14495 2359 51 2360 14497
mp 14491 14494 14498
mp 14482 14490 14499
= 14474 148
imp 14501 89
all 14502
imp 14503 89
imp 302 14504
imp 550 14505
= 9275 2608
imp 14507 89
all 14508
imp 14509 89
imp 108 14510
imp 417 14511
all 14512
spec 9290 5 9291
spec 14513 51 14514
spec 14506 1 14515
mp 298 14516 1430
mp 302 14517 1430
mp 14478 14500 14518
intro 14519
intro 14520
gen 14521
gen 14522
mp 310 14473 14523
intro 14524
imp 97 293
spec 175 0 1430
spec 14526 1 14527
mp 97 14528 4912
gen 14529
mp 294 14525 14530
intro 14531
= 51 225
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 223 14537
imp 14538 89
= 51 244
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 242 14544
imp 14545 89
s 2499
+ 14547 1
= 14548 258
imp 14549 89
all 14550
imp 14551 89
+ 263 2499
= 51 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14552 14558
imp 14559 89
imp 14546 14560
imp 236 14561
all 14562
all 14563
imp 14539 89
imp 14564 14565
imp 14566 89
imp 14567 89
imp 14539 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
spec 285 51 1430
s 2359
= 217 14575
imp 14576 89
all 14577
imp 14578 89
* 1 14575
+ 14580 51
= 51 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14579 14586
imp 14587 89
* 168 51
s 14589
= 7 14590
imp 14591 89
all 14592
imp 14593 89
* 1 14590
+ 14595 5
= 51 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14594 14601
imp 14602 89
+ 5697 1
* 256 51
s 14605
= 14604 14606
imp 14607 89
all 14608
imp 14609 89
* 1 14606
+ 14611 5678
= 51 14612
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 14610 14617
imp 14618 89
imp 14603 14619
imp 236 14620
all 14621
all 14622
imp 14588 89
imp 14623 14624
imp 14625 89
imp 14626 89
imp 14588 14627
imp 14628 89
spec 14571 51 1430
+ 216 0
= 14631 14575
spec 14577 0 1430
= 14631 1
+ 51 51
= 1 14575
= 14575 1
= 1 14635
= 14635 1
+ 51 0
s 14640
= 14641 193
add0 51
law 14643
refl 14641
law 14645
subst 14642 14640 51 14644 14646
addS 51 0
law 14648
subst 14639 14641 216 14647 14649
refl 14635
law 14651
subst 14638 14635 216 14650 14652
= 14575 193
refl 14575
law 14655
subst 14654 2359 51 2360 14656
subst 14637 216 14635 14653 14657
subst 14636 14575 14635 14658 14656
+ 14635 0
add0 14635
law 14661
= 14631 12269
refl 14631
law 14664
subst 14663 216 14635 14653 14665
subst 14634 14660 14635 14662 14666
subst 14634 14635 14575 14659 14667
mp 14632 14633 14668
intro 14669
mp 14579 1430 14670
* 0 14575
+ 14672 51
= 51 14673
spec 14583 0 1430
= 1 14673
= 14673 1
+ 0 51
spec 3 51 1430
= 14673 5689
= 14672 1
* 0 14635
spec 49 14635 1430
= 14672 48
refl 14672
law 14685
subst 14684 14575 14635 14658 14686
subst 14681 14682 0 14683 14687
refl 14673
law 14689
subst 14680 14672 0 14688 14690
subst 14677 14678 51 14679 14691
subst 14676 14673 51 14692 14690
mp 14674 14675 14693
intro 14694
mp 14585 14671 14695
intro 14696
mp 14588 1430 14697
mp 14623 1430 7713
mp 14588 14699 14697
intro 14700
mp 14626 14698 14701
intro 14702
mp 14629 14630 14703
intro 14704
mp 14573 14574 14705
intro 14706
gen 14707
mp 288 14532 14708
intro 14709
spec 2498 1 2500
spec 11300 5 14711
spec 6592 1 6593
mp 108 14713 1430
mp 187 14714 1430
mp 186 14712 14715
mp 204 14716 1430
mp 7695 7696 14717
intro 14718
dne 14719
intro 14720
intro 14721
gen 14722
gen 14723
mp 215 14710 14724
intro 14725
mp 192 13749 1430
spec 899 1 1430
+ 618 5
= 14729 1
= 1 133
refl 135
law 14732
subst 14731 135 17 1430 14733
subst 1800 17 135 14734 1862
= 14729 128
+ 51 4240
+ 112 193
+ 127 6
= 1 14739
= 14739 1
+ 127 2534
= 14742 1
+ 51 4292
= 14744 289
spec 5861 1 5862
refl 4271
law 14747
subst 14745 113 4240 14746 14748
+ 127 289
+ 51 128
= 14750 14751
spec 10138 51 10139
spec 14752 1 14753
subst 14743 4271 14737 14749 14754
= 14739 128
refl 14738
law 14757
subst 14756 193 289 12283 14758
subst 14741 4270 14737 14755 14759
subst 14740 14738 14737 14760 14758
+ 4214 1
+ 4268 5
= 14763 1
+ 4268 1
= 14765 14751
spec 11697 112 11698
spec 14766 1 14767
subst 14764 4271 14737 14749 14768
= 14729 13
refl 722
law 14771
subst 14770 356 4214 5880 14772
subst 14730 14762 14737 14769 14773
subst 14730 14737 14738 14761 14774
subst 14736 193 5 12988 14775
subst 14730 135 17 14735 14776
mp 11295 14728 14777
intro 14778
mp 901 1430 14779
intro 14780
gen 14781
mp 196 14727 14782
intro 14783
dne 14784
mp 11298 1430 14785
intro 14786
= 112 113
subst 14788 0 1 3275 3976
subst 5502 25 5 1430 14789
mp 37 1430 14790
intro 14791
dne 14792
mp 11298 1430 14793
intro 14794
mp 192 14787 14795
intro 14796
dne 14797
mp 11298 1430 14798
intro 14799
gen 14800
mp 107 1430 14801
intro 14802
dne 14803
intro 14804
intro 14805
gen 14806
gen 14807
mp 211 14726 14808
intro 14809
= 8 168
imp 14811 89
all 14812
imp 14813 89
imp 894 14814
all 14815
imp 206 14816
all 14817
imp 97 89
imp 14819 14085
all 14820
ind 206
mp 97 1430 4912
intro 14823
dne 14824
intro 14825
gen 14826
mp 14821 14822 14827
= 25 356
imp 14829 89
all 14830
imp 14831 89
spec 175 1 1430
spec 174 17 14833
imp 14142 421
spec 14835 1 1430
= 619 6
imp 14837 89
all 14838
imp 14839 89
imp 692 14840
spec 175 17 1430
spec 14841 1 14842
mp 121 14843 1430
subst 1499 193 5 12988 14844
mp 11298 1430 14845
intro 14846
mp 345 14836 14847
mp 337 14834 14848
subst 14138 193 5 12988 14849
mp 14832 1430 14850
intro 14851
gen 14852
mp 196 14727 14853
intro 14854
dne 14855
mp 14814 1430 14856
intro 14857
spec 97 6 1430
subst 14068 0 1 3275 14859
mp 14814 1430 14860
intro 14861
mp 192 14858 14862
intro 14863
dne 14864
intro 14865
gen 14866
intro 14867
gen 14868
mp 14818 14828 14869
mp 207 14810 14870
intro 14871
= 193 0
imp 14873 89
= 6 193
imp 14875 89
all 14876
imp 14877 89
imp 14874 14878
imp 198 14879
all 14880
= 0 0
imp 14882 89
= 0 193
imp 14884 89
all 14885
imp 14886 89
imp 14883 14887
ind 198
mp 14882 1430 1779
intro 14890
dne 14891
intro 14892
mp 14888 14889 14893
= 193 193
spec 14876 1 1430
refl 193
law 14897
mp 14895 14896 14898
intro 14899
intro 14900
intro 14901
gen 14902
mp 14881 14894 14903
mp 199 14872 14904
intro 14905
mp 186 14712 1430
spec 109 5 1798
subst 1797 5 1 1430 4130
mp 1400 14908 14909
mp 204 14907 14910
mp 7695 7696 14911
intro 14912
intro 14913
gen 14914
gen 14915
mp 190 14906 14916
intro 14917
nz 1
law 14919
+ 5 193
= 14921 2544
+ 1 6
= 14923 12269
= 6 0
imp 14924 14925
+ 1 168
= 14927 13
= 168 5
imp 14928 14929
all 14930
spec 46 193 1430
spec 14931 0 14932
spec 14926 5 14933
+ 17 6
= 14935 1
= 1 2546
refl 2544
law 14938
subst 14937 2544 5 2550 14939
subst 12240 5 2544 14940 1430
+ 17 2534
= 14942 1
+ 17 289
= 14944 12249
spec 9982 51 9983
spec 14945 1 14946
subst 14943 11159 12237 12247 14947
= 14935 25
refl 14921
law 14950
subst 14949 193 289 12283 14951
subst 14936 11158 12237 14948 14952
subst 14936 12237 7 12259 14953
subst 14936 7 2544 14941 14954
mp 14922 14934 14955
mp 14873 14920 14956
mp 89 1430 14957
intro 14958
gen 14959
mp 179 1430 14960
intro 14961
dne 14962
intro 14963
gen 14964
mp 182 14918 14965
intro 14966
spec 14418 1 1430
+ 356 5
= 14969 193
= 1 135
refl 25
law 14972
subst 14971 25 5 1430 14973
subst 1797 5 25 14974 4130
= 14969 1
+ 51 42
s 25
s 135
= 1 14979
= 14979 1
+ 42 51
+ 5 112
+ 14983 51
= 14984 1
+ 1 4212
spec 11160 17 11162
+ 1 2541
+ 5 4244
= 14989 8
refl 14988
law 14991
subst 14990 2541 4212 4243 14992
+ 14983 1
= 14994 9980
spec 22 17 9692
spec 14995 51 14996
subst 14985 14988 14986 14993 14997
subst 14985 14986 14977 14987 14998
s 42
= 1 14984
+ 42 0
s 15002
+ 14983 0
s 15004
= 15005 193
add0 42
law 15007
refl 15003
law 15009
subst 15006 15002 42 15008 15010
addS 42 0
law 15012
subst 14985 15003 15000 15011 15013
refl 14982
law 15015
subst 15001 14982 15000 15014 15016
= 14979 193
spec 4241 1 4242
refl 14978
law 15020
subst 15018 25 42 15019 15021
subst 14981 15000 14982 15017 15022
subst 14981 14982 14977 14999 15023
subst 14980 14978 14977 15024 15021
+ 4214 5
= 15026 1
+ 51 135
= 15028 289
refl 12249
law 15030
subst 15029 25 42 15019 15031
= 14762 4271
spec 11697 17 11698
spec 15033 1 15034
subst 15027 12249 14977 15032 15035
= 14969 13
refl 169
law 15038
subst 15037 168 4212 4258 15039
subst 14976 12248 14977 15036 15040
subst 14976 14977 14978 15025 15041
subst 14970 25 5 14975 15042
mp 170 14968 15043
intro 15044
mp 14420 1430 15045
intro 15046
gen 15047
mp 107 1430 15048
intro 15049
dne 15050
intro 15051
gen 15052
gen 15053
mp 176 14967 15054
intro 15055
spec 130 1 1430
+ 113 5
= 15058 18
= 4293 113
= 4292 112
imp 15060 15061
= 7148 8
= 7147 5
imp 15063 15064
all 15065
spec 40 113 1430
spec 15066 17 15067
spec 15062 5 15068
+ 4292 17
= 15070 1
+ 1 14983
+ 133 5
= 1 15073
= 15073 1
+ 4207 5
= 15076 1
+ 5 4240
spec 32 112 9998
+ 17 4292
= 15080 25
refl 9980
law 15082
subst 15081 113 4240 14746 15083
+ 4207 1
+ 17 128
= 15085 15086
spec 9649 112 9650
spec 15087 1 15088
subst 15077 9980 15078 15084 15089
subst 15077 15078 15072 15079 15090
= 15073 13
spec 5861 5 5862
refl 159
law 15094
subst 15092 135 14983 15093 15095
subst 15075 14994 15072 15091 15096
subst 15074 159 15072 15097 15095
+ 4240 5
+ 5 127
+ 15100 17
= 15101 1
+ 1 135
+ 5 133
= 15104 8
refl 15103
law 15106
subst 15105 135 14983 15093 15107
+ 15100 1
= 15109 4274
spec 22 112 9692
spec 15110 5 15111
subst 15102 15103 15072 15108 15112
= 15070 42
refl 15058
law 15115
subst 15114 113 4240 14746 15116
subst 15071 15099 15072 15113 15117
subst 15071 15072 159 15098 15118
subst 15071 159 18 1430 15119
mp 15059 15069 15120
mp 114 15057 15121
intro 15122
mp 132 1430 15123
intro 15124
gen 15125
mp 162 1430 15126
intro 15127
dne 15128
intro 15129
gen 15130
gen 15131
gen 15132
mp 167 15056 15133
intro 15134
= 5769 146
imp 15136 89
all 15137
imp 15138 89
= 5781 1129
imp 15140 89
all 15141
imp 15142 89
+ 5678 1812
+ 1129 15144
= 15145 146
spec 15141 15144 1430
+ 5683 64
+ 4055 15148
= 15149 1036
= 1 9536
refl 532
law 15152
subst 15151 532 127 1430 15153
subst 8485 127 532 15154 8487
* 9536 5
+ 5683 15156
+ 4055 15157
* 9536 1
= 15158 15159
= 1 4292
refl 113
law 15162
subst 15161 113 17 1430 15163
subst 1800 17 113 15164 1862
= 15158 1
+ 5678 854
+ 2728 15167
+ 64 15168
* 532 113
* 9536 4292
= 1 15171
= 15171 1
+ 5 252
* 15174 4240
+ 17 569
* 15176 15100
= 15177 1
+ 64 5678
+ 2728 854
+ 15179 15180
+ 10370 5683
+ 915 6042
+ 15182 15183
= 15184 1
+ 5678 15180
+ 64 15186
+ 5683 15183
+ 10370 15188
= 15189 10387
+ 5683 9619
+ 915 5684
= 15191 15192
spec 12685 2728 12686
spec 15193 854 15194
refl 15187
law 15196
subst 15190 15186 15168 15195 15197
+ 15182 1
+ 10370 5684
= 15199 15200
spec 10497 5678 10498
spec 15201 15180 15202
subst 15185 15187 15169 15198 15203
* 5 4240
* 252 4240
+ 15205 15206
* 17 15100
* 569 15100
+ 15208 15209
= 15210 1
+ 15179 15206
+ 15182 15209
= 15213 15199
= 15209 1
+ 2727 1129
+ 2616 4055
= 15217 1
+ 2728 1129
+ 915 4055
= 15220 9619
spec 10209 112 10210
refl 15219
law 15223
subst 15221 1129 854 15222 15224
+ 1 4055
= 15217 15226
refl 15216
law 15228
subst 15227 2727 2728 10211 15229
subst 15218 15219 15180 15225 15230
* 569 8
+ 2616 10208
= 15232 15233
* 576 8
+ 2624 12803
= 15235 15236
all 15237
spec 74 252 1430
spec 15238 1 15239
spec 15234 112 15240
subst 15215 15216 15180 15231 15241
refl 15212
law 15243
subst 15214 15206 15180 15242 15244
+ 1 15209
= 15210 15246
= 15208 1
+ 59 5678
+ 69 5683
= 15250 5685
refl 15249
law 15252
subst 15251 59 64 11742 15253
spec 9759 1 9760
spec 72 112 15255
subst 15248 15249 15179 15254 15256
refl 15207
law 15258
subst 15247 15205 15179 15257 15259
subst 15211 15212 15181 15245 15260
* 15176 1
+ 70 10208
= 15262 15263
* 135 1
+ 311 59
= 15265 15266
all 15267
spec 80 5 1430
spec 15268 252 15269
spec 15264 4240 15270
subst 15178 15207 15181 15261 15271
subst 15178 15181 15169 15204 15272
* 15174 113
* 15176 4292
= 15275 15262
refl 15274
law 15277
subst 15276 113 4240 14746 15278
* 1 4292
= 15171 15280
spec 9851 5 9852
refl 15170
law 15283
subst 15281 532 15174 15282 15284
subst 15173 15274 15175 15279 15285
subst 15173 15175 15169 15273 15286
subst 15172 15170 15169 15287 15284
+ 2728 5678
+ 64 15289
+ 854 15290
+ 915 5683
+ 10370 15292
+ 6042 15293
= 15294 1
+ 854 15289
+ 64 15296
+ 6042 15292
+ 10370 15298
= 15299 10387
= 15298 1
+ 854 5678
+ 2728 15302
+ 6042 5683
+ 915 15304
= 15305 9619
+ 6042 1
+ 1 6042
= 15307 15308
spec 15 854 1430
spec 15309 5678 15310
refl 15303
law 15312
subst 15306 15302 15167 15311 15313
+ 6042 9619
+ 915 15307
= 15315 15316
+ 6069 8
+ 6069 1
+ 5 15319
= 15318 15320
all 15321
spec 34 854 1430
spec 15322 2728 15323
spec 15317 5678 15324
subst 15301 15303 15168 15314 15325
refl 15297
law 15327
subst 15300 15296 15168 15326 15328
+ 6042 10387
+ 10370 15307
= 15330 15331
spec 15322 64 15323
spec 15332 15289 15333
subst 15295 15297 15169 15329 15334
* 532 1
+ 5678 15336
+ 854 15337
+ 6042 15157
= 15339 15307
= 15157 1
+ 64 2728
+ 5678 15342
+ 10370 915
+ 5683 15344
= 15345 1
+ 5678 2728
+ 64 15347
+ 5683 915
+ 10370 15349
= 15350 10387
spec 5686 2728 5687
refl 15348
law 15353
subst 15351 15347 15289 15352 15354
+ 5683 10387
= 15356 15200
spec 12685 64 12686
spec 15357 2728 15358
subst 15346 15348 15290 15355 15359
= 15157 5684
= 15156 1
* 15174 1
* 15176 5
= 15364 1
+ 59 2727
+ 69 2616
= 15367 1
+ 64 2727
+ 10370 2616
= 15370 10387
refl 15369
law 15372
subst 15371 2727 2728 10211 15373
= 15367 10215
refl 15366
law 15376
subst 15375 59 64 11742 15377
subst 15368 15369 15342 15374 15378
spec 15264 1 15270
subst 15365 15366 15342 15379 15380
= 15156 64
refl 15336
law 15383
subst 15382 532 15174 15282 15384
subst 15362 15363 15342 15381 15385
refl 15337
law 15387
subst 15361 15336 15342 15386 15388
subst 15341 15343 15290 15360 15389
refl 15338
law 15391
subst 15340 15337 15290 15390 15392
+ 1 15157
= 15158 15394
+ 1129 15337
refl 15396
law 15397
subst 15395 1129 854 15222 15398
subst 15166 15338 15291 15393 15399
subst 15166 15291 15169 15335 15400
subst 15166 15169 15170 15288 15401
subst 15160 113 17 15165 15402
subst 15150 532 127 15155 15403
mp 15146 15147 15404
intro 15405
mp 15143 1430 15406
intro 15407
gen 15408
mp 116 1430 15409
intro 15410
dne 15411
mp 15139 1430 15412
intro 15413
gen 15414
mp 131 1430 15415
intro 15416
dne 15417
intro 15418
intro 15419
gen 15420
gen 15421
gen 15422
gen 15423
mp 158 15135 15424
intro 15425
+ 4204 1
= 15427 133
imp 15428 89
all 15429
imp 15430 89
+ 1132 1
= 15432 4204
imp 15433 89
all 15434
imp 15435 89
+ 4204 8
= 15437 133
spec 15434 8 1430
+ 1132 18
= 15440 4240
+ 9536 1
= 15440 15442
= 15440 1
+ 5 4265
+ 1 15445
+ 532 113
+ 9536 4292
= 1 15448
= 15448 1
+ 15174 4240
+ 15176 15100
= 15452 1
+ 1 4265
+ 5 15454
spec 32 4265 9998
+ 252 4240
+ 5 15457
+ 569 15100
+ 17 15459
= 15460 25
= 15459 1
+ 1 4204
+ 5 1132
= 15464 8
spec 9851 112 9852
refl 15463
law 15467
subst 15465 4204 4265 15466 15468
+ 576 8
+ 5 3205
= 15470 15471
all 15472
spec 34 252 1430
spec 15473 1 15474
spec 4232 112 15475
subst 15462 15463 15454 15469 15476
refl 15458
law 15478
subst 15461 15457 15454 15477 15479
+ 15176 1
+ 17 3162
= 15481 15482
spec 9649 252 9650
spec 15483 4240 15484
subst 15453 15458 15455 15480 15485
subst 15453 15455 15446 15456 15486
+ 15174 113
+ 15176 4292
= 15489 15481
refl 15488
law 15491
subst 15490 113 4240 14746 15492
+ 1 4292
= 15448 15494
refl 15447
law 15496
subst 15495 532 15174 15282 15497
subst 15450 15488 15451 15493 15498
subst 15450 15451 15446 15487 15499
subst 15449 15447 15446 15500 15497
+ 4265 13
+ 127 569
+ 15503 9701
= 15504 1
+ 1 15174
+ 112 15506
+ 5 15176
+ 127 15508
= 15509 1
+ 112 15174
+ 1 15511
+ 127 15176
+ 5 15513
= 15514 8
+ 127 25
= 15516 15086
spec 10138 5 10139
spec 15517 252 15518
refl 15512
law 15520
subst 15515 15511 15445 15519 15521
spec 4275 15174 10146
subst 15510 15512 15446 15522 15523
+ 252 13
+ 112 15525
+ 569 9701
+ 127 15527
= 15528 128
= 15527 1
+ 1 532
+ 5 9536
= 15532 8
refl 15531
law 15534
subst 15533 532 15174 15282 15535
spec 4232 5 15475
subst 15530 15531 15506 15536 15537
refl 15526
law 15539
subst 15529 15525 15506 15538 15540
+ 15503 1
+ 127 3162
= 15542 15543
+ 532 1
= 15545 10135
all 15546
spec 23 112 1430
spec 15547 252 15548
spec 15544 13 15549
subst 15505 15526 15507 15541 15550
subst 15505 15507 15446 15524 15551
+ 4265 8
+ 15503 18
= 15554 15542
refl 15553
law 15556
subst 15555 8 13 9940 15557
+ 1 18
= 15440 15559
refl 15437
law 15561
subst 15560 4204 4265 15466 15562
subst 15444 15553 15502 15558 15563
subst 15444 15502 15446 15552 15564
subst 15444 15446 15447 15501 15565
subst 15443 113 17 15165 15566
subst 15441 532 127 15155 15567
mp 15438 15439 15568
intro 15569
mp 15436 1430 15570
intro 15571
gen 15572
mp 116 1430 15573
intro 15574
dne 15575
mp 15431 1430 15576
intro 15577
gen 15578
mp 131 1430 15579
intro 15580
dne 15581
intro 15582
intro 15583
gen 15584
gen 15585
gen 15586
gen 15587
mp 145 15426 15588
intro 15589
= 4273 17
spec 14334 8 1430
+ 252 18
= 15593 1
= 15593 13
= 1 7147
subst 15596 4292 112 1430 7281
refl 112
law 15598
subst 11488 112 4292 15597 15599
+ 1 15100
+ 7147 5
= 1 15602
= 15602 1
+ 7460 5
= 15605 1
+ 5 5860
spec 32 127 9998
+ 17 532
= 15609 25
spec 4221 1 4222
refl 4274
law 15612
subst 15610 128 5860 15611 15613
+ 7460 1
+ 17 3130
= 15615 15616
spec 9649 127 9650
spec 15617 1 15618
subst 15606 4274 15607 15614 15619
subst 15606 15607 15601 15608 15620
= 15602 13
spec 4221 5 4222
refl 4293
law 15624
subst 15622 4292 15100 15623 15625
subst 15604 15109 15601 15621 15626
subst 15603 4293 15601 15627 15625
+ 127 13
+ 252 9701
= 15630 1
+ 5 7147
= 15632 8
refl 15494
law 15634
subst 15633 4292 15100 15623 15635
spec 4233 1 4234
spec 10137 5 15637
subst 15631 15494 15601 15636 15638
= 15593 3130
refl 4273
law 15641
subst 15640 8 13 9940 15642
subst 15594 15629 15601 15639 15643
subst 15594 15601 4293 15628 15644
subst 15595 4292 112 15600 15645
subst 15594 113 17 15165 15646
mp 15591 15592 15647
intro 15648
mp 14336 1430 15649
intro 15650
gen 15651
mp 116 1430 15652
intro 15653
dne 15654
mp 9203 1430 15655
intro 15656
gen 15657
mp 116 1430 15658
intro 15659
dne 15660
intro 15661
intro 15662
gen 15663
gen 15664
gen 15665
mp 126 15590 15666
intro 15667
= 2544 1
spec 106 0 1430
= 2546 1
subst 15671 5 1 1430 2550
mp 15669 15670 15672
intro 15673
intro 15674
gen 15675
gen 15676
mp 111 15668 15677
intro 15678
= 5689 193
spec 100 51 1430
= 1 6
subst 15682 193 289 12283 14898
subst 12268 289 193 15683 12266
mp 15680 15681 15684
intro 15685
gen 15686
mp 103 15679 15687
intro 15688
spec 95 1 1430
spec 3 1 1430
mp 3 15690 15691
intro 15692
gen 15693
mp 98 15689 15694
intro 15695
= 12269 1
spec 90 0 1430
mp 15697 15698 12273
intro 15699
gen 15700
mp 93 15696 15701
intro 15702
* 69 193
* 5 193
* 17 15705
= 15704 15706
imp 84 15707
all 15708
* 59 0
* 5 2171
= 15710 15711
ind 84
* 69 0
= 15714 1
= 4927 70
= 1 1363
refl 2171
law 15718
subst 15717 2171 0 2242 15719
refl 1363
law 15721
subst 15716 0 2171 15720 15722
= 1 4927
mul0 5
law 15725
subst 15724 1363 0 15726 15722
subst 1770 1363 15711 15723 15727
mul0 59
law 15729
subst 15715 0 15711 15728 15730
mp 15712 15713 15731
* 406 6
= 15733 1
+ 82 69
* 406 5
+ 15736 406
= 15737 1
+ 83 69
+ 12910 406
= 15740 1
+ 59 5
* 17 15742
+ 69 17
* 112 15744
= 15745 311
* 17 6
= 1 15747
mulS 5 1
law 15749
refl 15705
law 15751
subst 15748 15705 15742 15750 15752
refl 15743
law 15754
subst 15746 15742 15705 15753 15755
= 1 15745
+ 69 1
* 112 15758
+ 12910 311
= 15759 15760
spec 10562 59 10563
spec 15761 5 15762
subst 15757 15743 15739 15763 15755
subst 15741 15743 15706 15756 15764
= 15737 12042
refl 15735
law 15767
subst 15766 82 83 1430 15768
subst 15738 15739 15706 15765 15769
mulS 69 1
law 15771
subst 15734 15735 15706 15770 15772
intro 15773
gen 15774
mp 15709 15732 15775
gen 15776
gen 15777
mp 87 15703 15778
intro 15779
+ 112 17
* 15781 5
= 15782 1
* 1 18
* 5 15781
= 15785 1
+ 5857 64
+ 5678 10370
= 15788 1
+ 70 64
+ 148 10370
= 15791 4871
spec 66 1 1430
spec 65 5 15793
refl 15790
law 15795
subst 15792 64 59 15794 15796
+ 1 10370
= 15788 15798
spec 65 17 15793
refl 15787
law 15801
subst 15799 5857 70 15800 15802
subst 15789 15790 77 15797 15803
* 5 113
+ 5678 59
= 15805 15806
spec 73 17 9795
spec 15807 5 15808
subst 15786 15787 77 15804 15809
* 15781 1
* 1 15781
= 15811 15812
spec 66 18 1430
spec 15813 1 15814
subst 15783 15784 77 15810 15815
gen 15816
gen 15817
gen 15818
mp 81 15780 15819
intro 15820
* 17 14921
* 17 193
+ 69 15823
= 15822 15824
imp 72 15825
all 15826
* 5 12269
+ 59 1363
= 15828 15829
ind 72
* 17 2544
= 15832 1
= 69 1
+ 59 0
+ 69 0
= 15836 15758
refl 15835
law 15838
subst 15837 0 1363 15727 15839
= 1 15836
add0 59
law 15842
subst 15841 15835 59 15843 15839
subst 15834 15835 15829 15840 15844
= 15832 70
refl 15828
law 15847
subst 15846 12269 1 12273 15848
subst 15833 59 15829 15845 15849
mp 15830 15831 15850
* 112 14935
= 15852 1
* 17 9
s 18
* 112 15855
= 15856 1
+ 68 17
* 112 18
+ 15859 112
= 15860 1
+ 71 17
+ 406 148
+ 15863 112
= 15864 1
+ 70 17
+ 69 15866
+ 148 112
+ 406 15868
+ 406 1
= 15869 15870
* 112 6
= 1 15872
mulS 17 1
law 15874
refl 15823
law 15876
subst 15873 15823 15866 15875 15877
refl 15867
law 15879
subst 15871 15866 15823 15878 15880
+ 15863 1
+ 406 4871
= 15882 15883
+ 3872 5
+ 15885 1
+ 3872 8
= 15886 15887
all 15888
spec 23 69 1430
spec 15889 70 15890
spec 15884 17 15891
subst 15865 15867 15824 15881 15892
= 15860 4240
refl 15858
law 15895
subst 15894 68 71 1430 15896
subst 15861 15862 15824 15893 15897
mulS 17 8
law 15899
subst 15857 15858 15824 15898 15900
= 15852 311
addS 5 1
law 15903
refl 15822
law 15905
subst 15902 14921 9 15904 15906
subst 15853 15854 15824 15901 15907
intro 15908
gen 15909
mp 15827 15851 15910
gen 15911
gen 15912
mp 75 15821 15913
intro 15914
= 15705 13770
imp 65 15916
all 15917
= 2171 48
ind 65
= 1363 1
* 0 5
= 1 15922
spec 49 1 1430
refl 48
law 15925
subst 15923 48 0 15924 15926
subst 15921 0 48 15927 2242
mp 15919 15920 15928
= 15747 1
= 15744 1
+ 64 5
* 6 17
= 1 15933
spec 62 1 1430
spec 61 5 15935
refl 13770
law 15937
subst 15934 13770 15932 15936 15938
= 15744 42
refl 15742
law 15941
subst 15940 59 64 1430 15942
subst 15931 15932 13770 15939 15943
subst 15930 15742 13770 15944 15750
intro 15945
gen 15946
mp 15918 15929 15947
gen 15948
mp 67 15915 15949
intro 15950
* 6 193
+ 15705 193
= 15952 15953
imp 61 15954
all 15955
+ 2171 0
= 13894 15957
ind 61
= 13898 1
+ 1363 0
= 1 15961
add0 2171
law 15963
refl 15957
law 15965
subst 15962 15957 2171 15964 15966
subst 1770 2171 15957 15967 15720
subst 15960 0 15957 15968 13902
mp 15958 15959 15969
* 168 6
= 15971 1
+ 12491 168
= 15973 1
+ 60 6
+ 69 5
+ 15976 168
= 15977 1
+ 60 5
s 15979
+ 15976 17
s 15981
= 15982 1
+ 15742 1
s 15984
+ 15744 5
s 15986
= 15987 1
+ 15742 193
+ 15744 6
= 15990 14923
refl 15989
law 15992
subst 15991 15742 15705 15753 15993
= 1 15990
addS 15742 1
law 15996
subst 15995 15989 15985 15997 15993
subst 15988 15989 15953 15994 15998
= 15982 193
+ 15976 1
+ 15758 5
= 16001 16002
+ 502 1
+ 15870 5
= 16004 16005
all 16006
spec 29 59 1430
spec 16007 1 16008
spec 16003 5 16009
refl 15980
law 16011
subst 16000 15979 15984 16010 16012
subst 15983 15985 15953 15999 16013
addS 60 5
law 16015
subst 15978 15980 15953 16014 16016
= 15973 14927
subst 16018 58 60 1430 14022
subst 15974 15975 15953 16017 16019
mulS 6 1
law 16021
subst 15972 14020 15953 16020 16022
intro 16023
gen 16024
mp 15956 15970 16025
gen 16026
mp 63 15951 16027
intro 16028
* 51 193
= 16030 193
imp 56 16031
all 16032
* 51 0
= 16034 0
ind 56
mul0 51
law 16037
mp 16035 16036 16038
* 51 6
= 16040 1
+ 55 51
+ 218 51
= 16043 1
+ 55 0
s 16045
+ 218 0
s 16047
= 16048 1
s 55
= 219 193
refl 16050
law 16052
subst 16051 55 1 1430 16053
= 16048 193
add0 55
law 16056
refl 16046
law 16058
subst 16055 16045 55 16057 16059
subst 16049 16050 193 16054 16060
addS 55 0
law 16062
subst 16044 16046 193 16061 16063
mulS 51 1
law 16065
subst 16041 16042 193 16064 16066
intro 16067
gen 16068
mp 16033 16039 16069
mp 57 16029 16070
intro 16071
= 1301 1
+ 2171 1
+ 1363 5
= 16075 1
= 16075 13
refl 16074
law 16078
subst 16077 2171 0 2242 16079
subst 16076 2 1 15691 16080
mulS 1 0
law 16082
subst 16073 16074 1 16081 16083
gen 16084
mp 54 16072 16085
intro 16086
* 0 193
= 16088 0
imp 49 16089
all 16090
* 0 0
= 16092 0
ind 49
mul0 0
law 16095
mp 16093 16094 16096
* 0 6
= 16098 1
+ 48 0
+ 15922 0
= 16101 1
add0 48
law 16103
subst 16102 48 0 1430 16104
mulS 0 1
law 16106
subst 16099 16100 0 16105 16107
intro 16108
gen 16109
mp 16091 16097 16110
mp 50 16087 16111
intro 16112
= 113 25
imp 16114 4754
= 128 8
= 127 5
imp 16116 16117
all 16118
spec 40 17 1430
spec 16119 5 16120
spec 16115 1 16121
= 135 1
= 14983 1
spec 14 5 12265
subst 16124 13 8 16125 1430
subst 16123 42 8 16126 15019
mp 36 16122 16127
intro 16128
gen 16129
gen 16130
gen 16131
mp 47 16113 16132
intro 16133
+ 17 193
= 16135 14921
imp 16136 37
imp 38 16137
all 16138
= 2544 12269
imp 16140 104
ind 38
subst 15671 12269 1 12273 1430
subst 1465 2544 1 16143 14940
intro 16144
mp 16141 16142 16145
= 14978 9
inj 25 8
law 16148
+ 112 6
= 16150 1
subst 16151 14921 9 15904 1430
= 1 16150
addS 17 1
law 16154
refl 16135
law 16156
subst 16153 16135 14978 16155 16157
subst 14981 16135 9 16152 16158
mp 16147 16149 16159
mp 36 1430 16160
intro 16161
intro 16162
gen 16163
mp 16139 16146 16164
gen 16165
gen 16166
mp 41 16134 16167
intro 16168
+ 112 18
= 16170 1
+ 15781 5
= 16172 1
+ 9701 1
+ 17 112
+ 16175 1
= 16176 10414
spec 9649 17 9650
spec 16177 1 16178
= 16172 13
spec 4241 5 4242
refl 19
law 16182
subst 16180 18 9701 16181 16183
subst 16173 16174 31 16179 16184
= 1 16172
+ 15781 1
= 16187 10413
spec 4295 5 4296
spec 16188 1 16189
subst 16186 19 20 16190 16183
subst 16171 19 31 16185 16191
gen 16192
gen 16193
gen 16194
mp 35 16169 16195
intro 16196
+ 17 13
+ 135 17
= 1 16199
spec 4295 1 4296
spec 9648 5 16201
refl 26
law 16203
subst 16200 26 16198 16202 16204
= 16170 113
refl 20
law 16207
subst 16206 8 13 9940 16208
subst 16171 16198 26 16205 16209
subst 16173 20 26 16210 16190
gen 16211
gen 16212
gen 16213
mp 30 16197 16214
intro 16215
+ 18 193
+ 17 14921
= 16217 16218
imp 21 16219
all 16220
+ 8 0
+ 5 12269
= 16222 16223
ind 21
+ 18 0
= 16226 1
= 18 25
= 1 2544
refl 12269
law 16230
subst 16229 12269 1 12273 16231
refl 8
law 16233
subst 16228 1 12269 16232 16234
add0 8
law 16236
subst 16227 8 16223 16235 16237
mp 16224 16225 16238
+ 15781 6
= 16240 1
s 19
s 16172
= 16243 1
s 20
s 16170
= 16246 1
+ 17 9
+ 112 15855
= 16249 113
= 1 14935
subst 16251 14921 9 15904 14951
refl 16248
law 16253
subst 16250 9 14921 16252 16254
= 1 16249
addS 17 8
law 16257
subst 16256 16248 16245 16258 16254
subst 16247 16248 16218 16255 16259
= 16243 193
refl 16242
law 16262
subst 16261 19 20 1430 16263
subst 16244 16245 16218 16260 16264
addS 18 1
law 16266
subst 16241 16242 16218 16265 16267
intro 16268
gen 16269
mp 16221 16239 16270
gen 16271
gen 16272
mp 24 16216 16273
intro 16274
= 14921 12232
imp 14 16276
all 16277
= 12269 2
ind 14
+ 0 5
= 1 16281
refl 2
law 16283
subst 16282 2 1 15691 16284
subst 15669 1 2 16285 12273
mp 16279 16280 16286
= 15855 1
s 13
= 1 12235
spec 11 1 1430
spec 10 5 16291
subst 16290 12232 16289 16292 12285
= 15855 193
refl 9
law 16295
subst 16294 8 13 1430 16296
subst 16288 16289 12232 16293 16297
subst 14936 9 12232 16298 15904
intro 16299
gen 16300
mp 16278 16287 16301
gen 16302
mp 16 16275 16303
intro 16304
+ 6 193
s 14921
= 16306 16307
imp 10 16308
all 16309
+ 193 0
= 16311 12270
ind 10
+ 6 0
= 16314 1
subst 14875 1 12269 16232 14898
add0 193
law 16317
subst 16315 193 12270 16316 16318
mp 16312 16313 16319
+ 168 6
= 16321 1
s 7
s 12238
= 16324 1
s 9
s 15855
= 16327 193
refl 16326
law 16329
subst 16328 9 14921 16252 16330
= 16324 193
refl 16323
law 16333
subst 16332 7 9 1430 16334
subst 16325 16326 16307 16331 16335
addS 6 1
law 16337
subst 16322 16323 16307 16336 16338
intro 16339
gen 16340
mp 16310 16320 16341
gen 16342
mp 12 16305 16343
intro 16344
+ 0 193
= 16346 193
imp 3 16347
all 16348
+ 0 0
= 16350 0
ind 3
add0 0
law 16353
mp 16351 16352 16354
+ 0 6
= 16356 1
s 2
s 16281
= 16359 193
refl 16358
law 16361
subst 16360 2 1 1430 16362
addS 0 1
law 16364
subst 16357 16358 193 16363 16365
intro 16366
gen 16367
mp 16349 16355 16368
mp 4 16345 16369"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False))) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))))) → (n1 = (Nat.succ 0))))) :=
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
