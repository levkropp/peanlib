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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 2 14
+ 20 1
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 2
v n8
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
* 29 4
s 38
= 37 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n7
* 12 54
s 55
+ 56 2
s 29
* 58 4
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 35 74
all 75
all 76
s 4
+ 78 2
v n6
s 80
* 81 12
s 82
= 79 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 4
= 19 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 77 97
imp 98 6
imp 99 6
imp 28 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
* 12 2
= 109 19
imp 110 6
all 111
imp 112 6
= 109 4
imp 114 6
all 115
imp 116 6
= 2 1
imp 117 118
imp 113 119
all 120
imp 108 121
all 122
imp 113 118
imp 117 124
all 125
imp 123 126
imp 126 123
imp 128 6
imp 127 129
imp 130 6
imp 9 131
all 132
all 133
all 134"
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
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
= 1 51
imp 371 937
imp 503 938
all 939
imp 584 938
all 941
imp 940 942
imp 345 943
all 944
all 945
all 946
* 5 599
s 948
+ 949 1
= 950 288
imp 951 89
all 952
imp 953 89
+ 293 948
= 142 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 281 962
imp 266 963
all 964
all 965
= 752 249
imp 967 89
all 968
imp 969 89
+ 254 127
= 17 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 978 89
imp 966 979
imp 980 89
imp 981 89
imp 262 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 937
all 991
all 992
= 752 889
imp 994 89
all 995
imp 996 89
+ 894 127
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
imp 1005 89
imp 883 1006
imp 1007 89
imp 1008 89
imp 262 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
= 184 606
imp 1018 89
all 1019
imp 1020 89
* 5 777
s 1022
+ 1023 1
= 1024 288
imp 1025 89
all 1026
imp 1027 89
+ 293 1022
= 142 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 281 1036
imp 1021 1037
all 1038
all 1039
* 650 5
s 1041
= 752 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 127
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 1055 89
imp 1040 1056
imp 1057 89
imp 1058 89
imp 262 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
* 1 127
= 5 1068
imp 1069 89
imp 1067 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1017 1075
all 1076
all 1077
all 1078
= 649 1042
imp 1080 89
all 1081
imp 1082 89
+ 1047 142
= 17 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 1091 89
imp 1040 1092
imp 1093 89
imp 1094 89
imp 262 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1067 119
imp 1103 1104
all 1105
all 1106
all 1107
all 1108
* 5 810
s 1110
+ 1111 1
= 1112 288
imp 1113 89
all 1114
imp 1115 89
+ 293 1110
= 142 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 281 1124
imp 770 1125
all 1126
all 1127
imp 1128 864
imp 1129 89
imp 1130 89
imp 262 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
+ 777 599
= 184 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 1125
all 1145
all 1146
* 282 127
s 1148
+ 1149 1
+ 599 142
s 1151
* 1152 5
s 1153
= 1150 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 1148
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
imp 1167 89
imp 1147 1168
imp 1169 89
imp 1170 89
imp 262 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1139 1179
all 1180
all 1181
imp 875 1182
all 1183
all 1184
all 1185
= 184 777
imp 1187 89
all 1188
imp 1189 89
imp 1190 1125
all 1191
all 1192
* 876 5
s 1194
= 649 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 142
= 17 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1208 89
imp 1193 1209
imp 1210 89
imp 1211 89
imp 262 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1021 1125
all 1221
all 1222
imp 1223 1056
imp 1224 89
imp 1225 89
imp 262 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 927
imp 1220 1235
imp 147 1236
all 1237
all 1238
all 1239
all 1240
all 1241
= 184 51
imp 1243 89
all 1244
imp 1245 89
imp 1246 302
all 1247
all 1248
* 246 5
s 1250
= 752 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 127
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1249 1265
imp 1266 89
imp 1267 89
imp 262 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
all 1276
= 247 5
imp 1278 89
all 1279
imp 1280 89
imp 937 89
= 1 5
imp 1282 1283
imp 371 1284
all 1285
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1289 89
imp 1283 89
imp 1291 89
imp 1282 1292
imp 1293 89
imp 1294 89
imp 371 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1290 1300
imp 1281 1301
all 1302
= 48 5
imp 1304 89
all 1305
imp 1306 89
imp 1307 206
all 1308
= 5 0
imp 1310 89
imp 207 1311
imp 927 1312
all 1313
all 1314
imp 207 123
imp 927 1316
all 1317
all 1318
imp 466 89
imp 1281 1320
imp 1321 89
imp 1322 89
imp 371 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1290 1328
imp 1281 1329
all 1330
* 0 0
+ 1332 1
= 1333 0
imp 1334 89
all 1335
imp 1336 89
* 51 51
= 319 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 201 89
imp 1346 219
all 1347
all 1348
s 427
+ 1350 1
* 6 6
= 1351 1352
imp 1353 89
all 1354
imp 1355 89
all 1356
+ 427 1
= 1358 427
imp 1359 89
all 1360
imp 1361 89
imp 1356 89
imp 1362 1363
imp 1364 89
all 1365
= 1358 17
imp 1367 89
all 1368
imp 1369 89
= 184 1352
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
= 1358 386
imp 1378 89
all 1379
imp 1380 89
s 386
+ 1382 1
= 1383 1352
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1377 1393
all 1394
all 1395
imp 1377 89
all 1397
imp 1398 89
all 1399
= 5 51
imp 1401 89
imp 202 1290
imp 1402 1403
imp 927 1404
all 1405
all 1406
= 247 17
imp 1408 89
all 1409
imp 1410 89
imp 201 1290
imp 1411 1412
imp 927 1413
all 1414
all 1415
= 649 127
imp 1417 89
all 1418
imp 1419 89
s 161
+ 1421 1
= 1422 163
imp 1423 89
all 1424
imp 1425 89
imp 123 1426
imp 328 1427
imp 1420 1428
all 1429
all 1430
all 1431
all 1432
= 7 427
imp 1434 89
all 1435
imp 1436 89
imp 1281 1437
all 1438
imp 1377 466
imp 1411 1440
all 1441
all 1442
all 1440
imp 1281 1444
all 1445
* 17 17
+ 1447 1
= 1448 127
imp 1449 89
all 1450
imp 1451 89
= 1358 127
imp 1453 89
all 1454
imp 1455 89
= 752 1352
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1456 1461
imp 1462 89
imp 1463 123
imp 1452 1464
all 1465
all 1466
all 1467
all 1464
imp 371 89
imp 1469 1470
imp 1281 1471
all 1472
imp 1473 89
imp 1281 1474
imp 1475 89
imp 1289 1476
imp 1476 1289
imp 1478 89
imp 1477 1479
imp 1480 89
all 1481
imp 503 89
imp 219 1483
imp 1281 1484
all 1485
= 1 17
imp 1282 1487
imp 503 1488
all 1489
imp 1490 89
imp 1411 1491
imp 1492 89
imp 1486 1493
imp 1374 1494
imp 1411 1495
all 1496
all 1497
= 247 246
imp 1499 89
all 1500
imp 1501 89
= 59 246
imp 1503 89
all 1504
imp 1505 89
= 1 246
imp 1282 1507
imp 1506 1508
all 1509
imp 1510 89
imp 1502 1511
imp 1512 89
imp 1289 1470
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1282 1518
all 1519
imp 503 1470
imp 1289 1521
all 1522
imp 1523 940
all 1524
all 1525
imp 371 119
imp 927 1527
all 1528
all 1529
= 59 51
imp 1531 89
all 1532
imp 1533 89
imp 1534 937
all 1535
imp 1534 89
imp 1289 1537
all 1538
imp 231 89
all 1540
imp 1541 89
imp 1542 206
all 1543
imp 371 371
imp 102 1545
all 1546
imp 1547 89
imp 92 1548
imp 1549 89
imp 1550 89
imp 102 1551
imp 1552 89
all 1553
+ 69 1
= 1555 127
imp 1556 89
imp 510 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 332 1565
all 1566
all 1567
= 17 0
= 1 127
imp 1569 1570
+ 341 5
= 1572 142
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 510 1577
imp 1578 89
imp 580 1579
imp 1580 89
imp 1571 1581
imp 1582 89
imp 1559 1583
all 1584
all 1585
all 1586
all 1587
imp 1310 1487
+ 70 5
= 1590 127
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 466 1595
imp 1596 89
imp 328 1597
imp 1598 89
imp 1589 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
all 1604
all 1605
imp 503 371
imp 584 1607
all 1608
imp 1609 89
imp 371 1610
imp 1611 89
imp 1612 89
imp 503 1613
imp 1614 89
imp 584 371
imp 503 1616
all 1617
imp 1618 89
imp 503 1619
imp 1620 89
imp 1621 89
imp 371 1622
imp 1623 89
imp 1615 1624
all 1625
all 1626
all 1627
= 341 18
imp 1629 89
all 1630
imp 1631 89
imp 1632 931
imp 345 1633
all 1634
all 1635
all 1636
imp 1632 345
imp 931 1638
all 1639
all 1640
all 1641
+ 17 163
+ 0 341
= 1643 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 927
all 1652
all 1653
* 282 5
+ 142 1655
* 282 1
+ 127 1657
= 1656 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
+ 127 1655
+ 17 1657
= 1666 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
= 1656 1667
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1674 1681
imp 1665 1682
all 1683
all 1684
all 1685
all 1686
* 142 5
+ 127 1688
* 142 1
+ 17 1690
= 1689 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
+ 17 1688
+ 127 1690
= 1699 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1698 1707
all 1708
all 1709
all 1710
= 1690 127
imp 1712 89
all 1713
imp 1714 89
imp 1698 1674
imp 1715 1716
all 1717
all 1718
all 1719
all 1720
imp 927 1651
all 1722
all 1723
imp 455 371
imp 584 1725
all 1726
imp 1727 89
imp 584 1728
imp 1729 89
imp 1730 89
imp 503 1731
imp 1732 89
imp 503 1725
all 1734
imp 1735 89
imp 584 1736
imp 1737 89
imp 1738 89
imp 371 1739
imp 1740 89
imp 1733 1741
imp 1665 1742
all 1743
all 1744
all 1745
all 1746
imp 1569 1310
= 7 142
imp 1749 89
all 1750
imp 1751 89
+ 436 1
= 1753 142
imp 1754 89
imp 1752 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 580 1760
imp 1761 89
imp 1748 1762
imp 1763 89
imp 1559 1764
all 1765
all 1766
all 1767
all 1768
imp 1310 206
imp 328 1562
imp 1771 89
imp 1770 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
all 1777
all 1778
= 752 282
imp 1780 89
all 1781
imp 1782 89
* 142 127
+ 1784 17
= 1785 282
imp 1786 89
imp 1783 1787
imp 1788 89
= 7 282
imp 1790 89
all 1791
imp 1792 89
+ 1688 1
= 1794 282
imp 1795 89
imp 1793 1796
imp 1797 89
= 127 5
= 17 1
imp 1800 89
imp 1799 1801
imp 1802 89
imp 1798 1803
imp 1789 1804
all 1805
all 1806
all 1807
all 1808
all 1809
all 1810
imp 1583 1559
imp 1764 1812
imp 580 1813
all 1814
all 1815
all 1816
all 1817
imp 1583 1556
imp 1764 1819
all 1820
all 1821
all 1822
all 1823
+ 142 341
= 1643 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1601 1832
all 1833
all 1834
all 1835
= 127 0
= 5 17
imp 1837 1838
= 184 142
imp 1840 89
all 1841
imp 1842 89
+ 1690 17
= 1844 127
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 447 1851
imp 1852 89
imp 1839 1853
imp 1854 89
imp 455 1616
all 1856
imp 1857 89
imp 503 1858
imp 1859 89
imp 1860 89
imp 584 1861
imp 1862 89
imp 1741 1863
imp 1855 1864
all 1865
all 1866
all 1867
all 1868
imp 1615 89
all 1870
imp 1871 89
imp 462 1872
all 1873
all 1874
all 1875
all 1872
all 1877
* 436 1
= 1879 163
imp 1880 89
all 1881
imp 1882 89
imp 927 1883
all 1884
all 1885
all 1886
imp 1569 89
imp 1883 927
imp 1888 1889
all 1890
all 1891
all 1892
= 341 282
imp 1894 89
all 1895
imp 1896 89
= 341 142
imp 1898 89
all 1899
imp 1900 89
= 59 599
imp 1902 89
all 1903
imp 1904 89
imp 455 584
imp 1905 1906
all 1907
imp 1908 89
imp 1901 1909
imp 1910 89
imp 1911 89
imp 1897 1912
imp 1913 89
* 17 282
= 59 1915
imp 1916 89
all 1917
imp 1918 89
* 17 142
= 59 1920
imp 1921 89
all 1922
imp 1923 89
* 17 127
= 59 1925
imp 1926 89
all 1927
imp 1928 89
imp 1924 1929
imp 1919 1930
imp 1914 1931
all 1932
all 1933
all 1934
all 1935
all 1936
imp 119 927
all 1938
all 1939
= 55 17
imp 1941 89
all 1942
imp 1943 89
imp 371 1534
imp 503 1945
all 1946
imp 1947 89
imp 97 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
imp 940 1953
all 1954
all 1955
imp 503 937
imp 371 1957
all 1958
= 59 436
imp 1960 89
all 1961
imp 1962 89
imp 1963 503
imp 503 1963
imp 1965 89
imp 1964 1966
imp 1967 89
imp 1959 1968
all 1969
all 1970
all 1971
imp 584 937
imp 371 1973
all 1974
imp 1963 371
imp 371 1963
imp 1977 89
imp 1976 1978
imp 1979 89
imp 1975 1980
all 1981
all 1982
all 1983
= 247 127
imp 1985 89
all 1986
imp 1987 89
imp 1282 1570
imp 584 1989
all 1990
imp 1991 89
imp 1988 1992
imp 1993 89
imp 345 89
imp 1995 931
imp 349 1996
imp 1996 349
imp 1998 89
imp 1997 1999
imp 2000 89
imp 1994 2001
all 2002
all 2003
all 2004
= 1690 5
imp 2006 89
all 2007
imp 2008 89
imp 2009 1715
imp 875 2010
all 2011
all 2012
imp 1493 2013
all 2014
all 2015
imp 1190 860
all 2017
all 2018
= 752 1195
imp 2020 89
all 2021
imp 2022 89
+ 1200 127
= 17 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2023 2029
imp 2030 89
imp 2031 89
imp 2019 2032
imp 2033 89
imp 2034 89
imp 262 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 1959
all 2044
imp 940 2045
imp 2045 940
hyp
imp 2043 89
all 2049
imp 770 1037
all 2051
all 2052
imp 2053 864
imp 2054 89
imp 2055 89
imp 262 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
spec 922 5 2048
spec 2067 17 2068
imp 584 1957
all 2070
= 1690 17
imp 2072 89
all 2073
imp 2074 89
imp 455 938
all 2076
imp 940 2077
imp 2075 2078
= 1657 17
imp 2080 89
all 2081
imp 2082 89
imp 1905 938
all 2084
imp 940 2085
imp 2083 2086
all 2087
spec 946 17 2048
spec 2088 1 2089
spec 2079 5 2090
imp 1246 860
all 2092
all 2093
+ 650 1
= 2095 1251
imp 2096 89
all 2097
imp 2098 89
+ 1256 282
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 89
imp 2094 2108
imp 2109 89
imp 2110 89
imp 262 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
= 319 282
imp 2120 89
all 2121
imp 2122 89
imp 1246 1037
all 2124
all 2125
+ 876 1
= 2127 1251
imp 2128 89
all 2129
imp 2130 89
+ 1256 599
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 2139 89
imp 2126 2140
imp 2141 89
imp 2142 89
imp 262 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
= 184 810
imp 2152 89
all 2153
imp 2154 89
imp 2155 1037
all 2156
all 2157
s 606
* 2159 5
s 2160
= 752 2161
imp 2162 89
all 2163
imp 2164 89
* 1 2161
+ 2166 127
= 17 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2165 2172
imp 2173 89
imp 2174 89
imp 2158 2175
imp 2176 89
imp 2177 89
imp 262 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 2009
imp 2151 2187
imp 2123 2188
= 319 599
imp 2190 89
all 2191
imp 2192 89
imp 1246 1125
all 2194
all 2195
= 649 1251
imp 2197 89
all 2198
imp 2199 89
+ 1256 142
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 89
imp 2196 2209
imp 2210 89
imp 2211 89
imp 262 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
v n10
= 184 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 1125
all 2226
all 2227
s 777
* 2229 5
s 2230
= 752 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 127
= 17 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
imp 2244 89
imp 2228 2245
imp 2246 89
imp 2247 89
imp 262 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 927
imp 2220 2257
imp 2193 2258
all 2259
* 5 2221
s 2261
+ 2262 1
= 2263 288
imp 2264 89
all 2265
imp 2266 89
+ 293 2261
= 142 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
imp 281 2275
imp 1246 2276
all 2277
all 2278
imp 2279 2209
imp 2280 89
imp 2281 89
imp 262 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 1021 2276
all 2291
all 2292
imp 2293 1056
imp 2294 89
imp 2295 89
imp 262 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 927
imp 2290 2305
imp 580 2306
all 2307
all 2308
v n11
* 5 2310
s 2311
+ 2312 1
= 2313 288
imp 2314 89
all 2315
imp 2316 89
+ 293 2311
= 142 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 281 2325
imp 1190 2326
all 2327
all 2328
imp 2329 1209
imp 2330 89
imp 2331 89
imp 262 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 1021 2326
all 2341
all 2342
imp 2343 1056
imp 2344 89
imp 2345 89
imp 262 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 927
imp 2340 2355
imp 147 2356
all 2357
all 2358
all 2359
spec 1241 17 2048
spec 2360 51 2361
spec 2309 127 2362
spec 2260 17 2363
spec 2189 1 2364
mp 447 2365 2048
spec 1276 17 2048
mp 2119 2366 2367
mp 2043 2368 2048
mp 931 2091 2369
imp 2186 1975
spec 2371 1 2048
mp 2043 2372 2048
mp 1959 2370 2373
mp 2071 2048 2374
intro 2375
gen 2376
mp 2050 2069 2377
intro 2378
dne 2379
intro 2380
mp 2047 2048 2381
imp 371 1483
imp 1289 2383
all 2384
spec 1525 1 2048
spec 1524 5 2386
= 51 1
imp 2388 89
imp 1281 2389
spec 204 51 2048
spec 2390 1 2391
mp 1281 2048 2048
intro 2393
intro 2394
mp 1288 2048 2395
intro 2396
dne 2397
mp 1281 2392 2398
refl 1
law 2400
subst 1283 1 51 2048 2401
mp 2388 2399 2402
intro 2403
imp 455 1973
spec 2405 1 2048
= 649 2161
imp 2407 89
all 2408
imp 2409 89
+ 2166 142
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 2158 2419
imp 2420 89
imp 2421 89
imp 262 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
= 70 282
imp 2431 89
all 2432
imp 2433 89
imp 927 2434
imp 2256 2435
imp 770 2276
all 2437
all 2438
imp 2439 864
imp 2440 89
imp 2441 89
imp 262 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
= 341 599
imp 2451 89
all 2452
imp 2453 89
imp 931 2454
imp 2450 2455
all 2456
spec 2015 1 2048
spec 2014 127 2458
mp 1289 2459 2048
spec 2457 142 2460
spec 2436 5 2461
mp 2430 2462 2048
mp 371 2463 2048
mp 584 2406 2464
mp 503 2465 2048
mp 937 2404 2466
intro 2467
intro 2468
intro 2469
gen 2470
mp 2385 2387 2471
intro 2472
gen 2473
intro 2474
mp 2046 2382 2475
intro 2476
intro 2477
gen 2478
gen 2479
gen 2480
intro 2481
imp 1017 2010
all 2483
imp 2012 2484
all 2485
imp 931 345
imp 990 2487
all 2488
ind 2012
= 341 51
imp 2491 89
all 2492
imp 2493 89
spec 1538 17 2048
mp 1994 2495 2048
imp 266 860
all 2497
all 2498
imp 2499 979
imp 2500 89
imp 2501 89
imp 262 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 937
spec 992 5 2048
spec 2511 1 2512
mp 990 2513 2048
subst 2009 1 51 2514 2048
mp 2494 2496 2515
intro 2516
dne 2517
intro 2518
intro 2519
gen 2520
mp 2489 2490 2521
= 184 2159
imp 2523 89
all 2524
imp 2525 89
imp 2526 1037
all 2527
all 2528
s 650
* 2530 5
s 2531
= 752 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 127
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2545 89
imp 2529 2546
imp 2547 89
imp 2548 89
imp 262 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 1193 2032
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
* 1 142
= 5 2569
imp 2570 89
imp 2568 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2557 2576
imp 880 1125
all 2578
all 2579
imp 2580 1006
imp 2581 89
imp 2582 89
imp 262 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
* 1 282
= 5 2592
imp 2593 89
imp 2304 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2591 2599
all 2600
spec 1078 17 2048
spec 2601 5 2602
spec 2577 1 2603
mp 1017 2604 2048
= 1657 142
imp 2606 89
all 2607
imp 2608 89
= 1657 5
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
* 5 142
= 1657 2615
imp 2616 89
all 2617
imp 2618 89
imp 2614 2609
imp 2619 2620
imp 2620 2619
imp 2622 89
imp 2621 2623
= 247 282
imp 2625 89
all 2626
imp 2627 89
= 1 282
imp 1282 2629
imp 1905 2630
all 2631
imp 2632 89
imp 2628 2633
imp 2634 89
= 247 599
imp 2636 89
all 2637
imp 2638 89
= 59 606
imp 2640 89
all 2641
imp 2642 89
= 1 599
imp 1282 2644
imp 2643 2645
all 2646
imp 2647 89
imp 2639 2648
imp 2649 89
* 599 1
= 2651 69
imp 2652 89
all 2653
imp 2654 89
= 2651 17
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
= 2651 5
imp 2661 89
all 2662
imp 2663 89
imp 2660 2664
imp 2655 2665
imp 2665 2655
imp 2667 89
imp 2666 2668
imp 2669 89
imp 2650 2670
= 247 606
imp 2672 89
all 2673
imp 2674 89
= 59 777
imp 2676 89
all 2677
imp 2678 89
= 1 606
imp 1282 2680
imp 2679 2681
all 2682
imp 2683 89
imp 2675 2684
imp 2685 89
* 606 1
= 2687 69
imp 2688 89
all 2689
imp 2690 89
= 2687 17
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
= 2687 5
imp 2697 89
all 2698
imp 2699 89
imp 2696 2700
imp 2691 2701
imp 2701 2691
imp 2703 89
imp 2702 2704
imp 2705 89
imp 2686 2706
all 2707
spec 2004 142 2048
spec 2708 1 2709
spec 2671 127 2710
mp 2635 2711 2048
mp 2621 2048 2048
intro 2713
intro 2714
mp 2624 2712 2715
intro 2716
dne 2717
subst 2664 5 1068 2048 2048
mp 2619 2718 2719
mp 2614 2720 2048
mp 2609 2048 2721
intro 2722
= 2651 282
imp 2724 89
all 2725
imp 2726 89
imp 2664 2727
imp 2568 2728
spec 2729 1 2048
mp 1067 2730 2048
mp 2613 2731 2048
mp 2609 2048 2732
intro 2733
mp 2614 2723 2734
intro 2735
dne 2736
intro 2737
mp 1069 2048 2048
intro 2739
intro 2740
mp 1071 2048 2741
intro 2742
dne 2743
mp 1069 2738 2744
intro 2745
mp 1067 2048 2048
intro 2747
intro 2748
mp 1071 2048 2749
intro 2750
dne 2751
mp 1067 2746 2752
intro 2753
mp 1072 2754 2048
mp 2609 2048 2755
intro 2756
gen 2757
mp 1074 2605 2758
intro 2759
dne 2760
intro 2761
intro 2762
gen 2763
intro 2764
gen 2765
mp 2486 2522 2766
intro 2767
gen 2768
gen 2769
mp 2016 2482 2770
intro 2771
imp 349 931
imp 931 349
imp 2774 89
imp 2773 2775
imp 455 937
imp 371 2777
all 2778
= 59 161
imp 2780 89
all 2781
imp 2782 89
imp 2783 371
imp 371 2783
imp 2785 89
imp 2784 2786
imp 2787 89
imp 2779 2788
all 2789
spec 1983 5 2048
spec 2790 1 2791
spec 1981 17 2792
= 1 142
imp 1282 2794
imp 455 2795
= 247 142
imp 2797 89
all 2798
imp 2799 89
all 2796
imp 2801 89
imp 2800 2802
mp 2801 2048 2048
intro 2804
intro 2805
mp 2803 2048 2806
intro 2807
dne 2808
spec 2796 1 2809
mp 584 2810 2048
mp 1282 2811 2048
subst 584 1 127 2812 2048
mp 1715 2048 2813
intro 2814
dne 2815
intro 2816
intro 2817
gen 2818
mp 2071 2793 2819
mp 2773 2048 2048
intro 2821
intro 2822
mp 2776 2820 2823
intro 2824
dne 2825
mp 349 2826 2048
intro 2827
intro 2828
mp 1997 2048 2829
= 1 69
* 1 17
= 70 2832
spec 66 5 2048
spec 2833 1 2834
refl 59
law 2836
subst 2831 59 64 2835 2837
= 1690 69
imp 2839 89
all 2840
imp 2841 89
imp 2075 2842
= 1657 69
imp 2844 89
all 2845
imp 2846 89
imp 2083 2847
all 2848
spec 352 17 2048
spec 2849 1 2850
spec 2843 5 2851
mp 1995 2048 2048
mp 931 2852 2853
subst 2009 64 59 2838 2854
mp 349 2048 2855
intro 2856
= 1690 163
imp 2858 89
all 2859
imp 2860 89
imp 1715 2861
spec 2849 5 2850
spec 2862 1 2863
mp 345 2864 2048
mp 349 2048 2865
intro 2866
mp 1995 2857 2867
intro 2868
dne 2869
intro 2870
mp 1998 2830 2871
intro 2872
intro 2873
gen 2874
gen 2875
gen 2876
mp 2005 2772 2877
intro 2878
imp 1929 371
imp 371 1929
imp 2881 89
imp 2880 2882
* 127 142
= 59 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 503
imp 503 2888
imp 2890 89
imp 2889 2891
imp 2892 89
imp 2779 2893
imp 2783 584
imp 584 2783
imp 2896 89
imp 2895 2897
imp 2898 89
imp 1959 2899
all 2900
spec 1971 5 2048
spec 2901 17 2902
spec 2894 1 2903
mp 1975 2904 2048
mp 2880 2048 2048
intro 2906
intro 2907
mp 2883 2905 2908
intro 2909
dne 2910
* 5 17
= 341 1068
spec 66 17 2048
spec 2913 5 2914
subst 927 69 2912 2915 2048
mp 1929 2911 2916
intro 2917
mp 1976 2048 2918
= 1 436
refl 69
law 2921
subst 2920 69 2912 2915 2922
= 70 127
imp 2924 89
all 2925
imp 2926 89
= 70 163
imp 2928 89
all 2929
imp 2930 89
imp 2927 2931
spec 352 1 2048
spec 351 5 2933
spec 2932 17 2934
mp 371 2935 2048
subst 927 2912 69 2923 2936
intro 2937
mp 1977 2919 2938
intro 2939
intro 2940
gen 2941
gen 2942
gen 2943
mp 1984 2879 2944
intro 2945
* 17 51
spec 53 17 2048
= 59 163
imp 2949 89
all 2950
imp 2951 89
imp 503 1534
imp 371 2953
all 2954
imp 2955 89
imp 1944 2956
imp 2957 89
imp 2958 89
imp 97 2959
imp 2960 89
= 55 127
imp 2962 89
all 2963
imp 2964 89
imp 584 1534
imp 503 2966
all 2967
imp 2968 89
imp 2965 2969
imp 2970 89
imp 2971 89
imp 1944 2972
imp 2973 89
= 59 1784
imp 2975 89
all 2976
imp 2977 89
* 142 51
= 59 2979
imp 2980 89
all 2981
imp 2982 89
imp 2978 2983
imp 2783 2984
imp 2974 2985
= 55 142
imp 2987 89
all 2988
imp 2989 89
imp 455 1534
imp 584 2991
all 2992
imp 2993 89
imp 2990 2994
imp 2995 89
imp 2996 89
imp 2965 2997
imp 2998 89
= 59 2947
imp 3000 89
all 3001
imp 3002 89
imp 1924 3003
imp 1929 3004
imp 2999 3005
all 3006
imp 1905 584
imp 455 3008
all 3009
imp 3010 89
imp 1897 3011
imp 3012 89
imp 3013 89
imp 1901 3014
imp 3015 89
imp 1919 1929
imp 1924 3017
imp 3016 3018
all 3019
all 3020
spec 1936 1 2048
spec 1935 5 3022
spec 3021 51 3023
spec 3007 17 3024
spec 2986 1 3025
spec 1955 1 2048
spec 1954 5 3027
mp 1959 3028 2048
mp 2961 3026 3029
= 2832 70
spec 2950 17 2048
= 1 163
spec 2913 1 2914
refl 70
law 3035
subst 3033 70 2832 3034 3036
mp 3031 3032 3037
intro 3038
mp 2952 3030 3039
mp 1963 3040 2048
subst 927 2947 17 2948 3041
intro 3042
mp 1964 2048 3043
= 70 142
imp 3045 89
all 3046
imp 3047 89
= 70 1688
imp 3049 89
all 3050
imp 3051 89
imp 3048 3052
spec 351 17 2933
spec 3053 5 3054
mp 503 3055 2048
intro 3056
mp 1965 3044 3057
intro 3058
intro 3059
gen 3060
gen 3061
gen 3062
mp 1972 2946 3063
intro 3064
spec 97 5 2048
mp 1944 2048 3066
spec 97 1 2048
mp 97 2048 3068
spec 1939 1 2048
spec 1938 51 3070
spec 2070 1 2048
mp 503 3072 2048
mp 371 3073 2048
mp 937 3071 3074
intro 3075
intro 3076
gen 3077
mp 1947 3069 3078
intro 3079
mp 1950 3067 3080
intro 3081
intro 3082
gen 3083
gen 3084
mp 1956 3065 3085
intro 3086
spec 92 5 2048
subst 931 5 1 2048 3088
intro 3089
gen 3090
gen 3091
mp 1940 3087 3092
intro 3093
* 127 599
= 59 3095
imp 3096 89
all 3097
imp 3098 89
= 59 884
imp 3100 89
all 3101
imp 3102 89
* 142 606
= 59 3104
imp 3105 89
all 3106
imp 3107 89
* 142 599
= 59 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 371
imp 3108 3114
all 3115
imp 3116 89
imp 3103 3117
imp 3118 89
imp 3119 89
imp 3099 3120
imp 3121 89
imp 3122 89
all 3123
* 282 777
= 59 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 1607
all 3130
imp 3131 89
imp 371 3132
imp 3133 89
imp 3134 89
imp 3108 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
* 5 127
spec 1877 2615 2048
spec 3140 3141 3142
= 70 2884
imp 3144 89
all 3145
imp 3146 89
= 341 884
imp 3148 89
all 3149
imp 3150 89
= 341 3095
imp 3152 89
all 3153
imp 3154 89
mp 3119 2048 2048
intro 3156
intro 3157
mp 3121 2048 3158
intro 3159
dne 3160
mp 3116 2048 2048
intro 3162
intro 3163
mp 3118 3161 3164
intro 3165
dne 3166
spec 3115 17 3167
= 1915 1915
spec 3153 282 2048
refl 1915
law 3171
mp 3169 3170 3172
intro 3173
mp 3155 3168 3174
= 1920 1920
spec 3149 142 2048
refl 1920
law 3178
mp 3176 3177 3179
intro 3180
mp 3151 3175 3181
* 142 282
= 341 3183
imp 3184 89
all 3185
imp 3186 89
= 70 3183
imp 3188 89
all 3189
imp 3190 89
imp 931 2009
imp 1715 3192
imp 927 2613
imp 2083 3194
all 3195
spec 935 17 2048
spec 3196 5 3197
spec 3193 2884 3198
= 341 3109
imp 3200 89
all 3201
imp 3202 89
= 341 3104
imp 3204 89
all 3205
imp 3206 89
* 282 606
= 59 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 503
imp 3129 3213
= 70 3109
imp 3215 89
all 3216
imp 3217 89
all 3214
imp 3219 89
imp 3218 3220
= 70 3104
imp 3222 89
all 3223
imp 3224 89
imp 3221 89
imp 3226 89
imp 3225 3227
mp 3226 2048 2048
intro 3229
intro 3230
mp 3228 2048 3231
intro 3232
dne 3233
mp 3219 2048 2048
intro 3235
intro 3236
mp 3221 3234 3237
intro 3238
dne 3239
spec 3214 17 3240
mp 3207 3241 2048
mp 3203 3242 2048
mp 345 3199 3243
* 282 599
= 59 3245
imp 3246 89
all 3247
imp 3248 89
* 282 17
* 3250 1
= 3251 1655
imp 3252 89
all 3253
imp 3254 89
imp 927 3255
* 599 17
* 3257 1
* 599 5
= 3258 3259
imp 3260 89
all 3261
imp 3262 89
imp 927 3263
all 3264
spec 1886 127 2048
spec 3265 1 3266
spec 3256 142 3267
imp 2643 1905
imp 2679 3269
= 1657 599
imp 3271 89
all 3272
imp 3273 89
all 3270
imp 3275 89
imp 3274 3276
= 1657 606
imp 3278 89
all 3279
imp 3280 89
imp 3277 89
imp 3282 89
imp 3281 3283
mp 3282 2048 2048
intro 3285
intro 3286
mp 3284 2048 3287
intro 3288
dne 3289
mp 3275 2048 2048
intro 3291
intro 3292
mp 3277 3290 3293
intro 3294
dne 3295
spec 3270 1 3296
* 1688 1
= 3298 3104
imp 3299 89
all 3300
imp 3301 89
imp 1837 89
= 142 0
imp 3304 89
imp 3255 927
imp 3305 3306
= 282 0
imp 3308 89
imp 3263 927
imp 3309 3310
all 3311
spec 1892 127 2048
spec 3312 1 3313
spec 3307 599 3314
mp 3303 3315 2048
= 1 1688
refl 341
law 3318
subst 3317 341 5 2048 3319
mp 3225 2048 2048
intro 3321
intro 3322
mp 3228 2048 3323
intro 3324
dne 3325
subst 3129 5 341 3320 3326
mp 3302 3316 3327
mp 2643 3297 3328
= 3298 3109
imp 3330 89
all 3331
imp 3332 89
spec 3307 282 3314
mp 3303 3334 2048
mp 3218 2048 2048
intro 3336
intro 3337
mp 3221 3234 3338
intro 3339
dne 3340
subst 3212 5 341 3320 3341
mp 3333 3335 3342
mp 1905 3329 3343
mp 455 3268 3344
subst 3249 341 5 2048 3345
mp 3191 3244 3346
mp 3187 2048 3347
intro 3348
gen 3349
mp 930 3182 3350
intro 3351
dne 3352
mp 3147 2048 3353
intro 3354
gen 3355
mp 3124 3143 3356
intro 3357
dne 3358
mp 1929 2048 3359
intro 3360
= 1 1925
= 1068 0
refl 5
law 3364
subst 1487 5 0 2048 3365
spec 49 17 2048
subst 3363 0 5 3366 3367
refl 2912
law 3369
subst 3362 2912 0 3368 3370
spec 102 1 2048
subst 927 0 2912 3371 3372
mp 1929 2048 3373
intro 3374
mp 1311 3361 3375
intro 3376
dne 3377
intro 3378
intro 3379
intro 3380
gen 3381
gen 3382
gen 3383
gen 3384
gen 3385
mp 1937 3094 3386
intro 3387
spec 343 1 2048
= 142 208
imp 3390 89
all 3391
spec 213 127 2048
mp 3303 3393 2048
= 163 17
* 163 208
= 3396 235
* 161 208
* 127 208
= 3398 3399
= 161 127
imp 3400 3401
* 1148 208
= 3403 236
= 1148 5
imp 3404 3405
all 3406
spec 244 163 2048
spec 3407 17 3408
spec 3402 1 3409
* 161 1
= 3411 341
* 161 282
= 3413 1
* 1784 5
* 282 142
* 3416 17
= 3417 1
= 1657 2592
spec 66 142 2048
spec 3419 17 3420
subst 3418 161 1920 3421 2048
* 5 2884
= 1 3417
* 2884 5
* 3183 17
= 3426 1
* 127 2615
* 142 1915
= 3429 1
* 3141 142
* 1920 1
* 17 1690
= 3432 3433
* 163 1
* 127 59
= 3435 3436
all 3437
spec 86 5 2048
spec 3438 127 3439
spec 3434 142 3440
* 163 142
= 3413 2592
= 1690 2569
spec 66 127 2048
spec 3444 5 3445
refl 3442
law 3447
subst 3443 163 3141 3446 3448
= 1 3413
* 142 70
= 3411 3451
* 1655 1
* 282 59
= 3453 3454
all 3455
spec 86 127 2048
spec 3456 5 3457
spec 3452 142 3458
subst 3450 3442 3428 3459 3448
subst 3430 3442 3431 3449 3460
subst 3430 3431 3423 3441 3461
* 127 1688
* 142 3250
= 3464 1690
spec 3419 5 3420
refl 3463
law 3467
subst 3465 1688 2615 3466 3468
* 3183 1
* 142 1657
= 3470 3471
spec 3456 142 3457
spec 3472 5 3473
subst 3427 3463 3428 3469 3474
subst 3427 3428 3423 3462 3475
= 3417 2832
spec 3419 127 3420
refl 3415
law 3479
subst 3477 1784 2884 3478 3480
subst 3418 3425 3423 3476 3481
subst 3424 3415 3423 3482 3480
subst 3414 3431 3423 3441 3449
subst 3414 3423 3415 3483 3484
subst 3414 3415 1920 3422 3485
subst 3412 142 208 2048 3486
mp 3397 3410 3487
mp 3395 2048 3488
intro 3489
gen 3490
mp 3392 3394 3491
intro 3492
dne 3493
mp 924 3389 3494
intro 3495
mp 345 2048 3496
intro 3497
gen 3498
mp 1882 2048 3499
intro 3500
dne 3501
intro 3502
intro 3503
gen 3504
gen 3505
gen 3506
mp 1893 3388 3507
intro 3508
* 1784 1
= 3510 161
imp 3511 89
all 3512
imp 3513 89
spec 3512 1 2048
= 3415 1
* 127 70
* 142 163
= 3518 1690
refl 3517
law 3520
subst 3519 70 5 2048 3521
* 1 1925
= 1 3518
= 3518 1
* 127 2832
* 142 3141
= 3527 1
* 1 436
* 5 1784
= 3530 59
spec 3444 17 3445
refl 3529
law 3533
subst 3531 436 1925 3532 3534
* 1068 17
* 2615 1
* 5 1690
= 3537 3538
spec 86 1 2048
spec 85 127 3540
spec 3539 17 3541
* 341 17
* 1688 127
= 3544 1068
spec 3444 1 3445
refl 3543
law 3547
subst 3545 341 1068 3546 3548
= 1 3544
* 142 59
= 3298 3551
spec 3456 1 3457
spec 3552 17 3553
subst 3550 3543 3526 3554 3548
subst 3528 3543 3536 3549 3555
subst 3528 3536 3529 3542 3556
subst 3528 3529 3523 3535 3557
subst 3519 70 2832 3034 3521
subst 3525 3526 3523 3558 3559
subst 3524 3517 3523 3560 3521
* 1925 1
= 3425 1
* 17 1068
= 3428 1
* 2832 127
* 3141 1
* 5 341
= 3567 3568
spec 85 17 3540
spec 3569 127 3570
* 70 127
= 3442 2569
refl 3572
law 3574
subst 3573 70 2832 3034 3575
= 1 3442
all 3552
spec 86 17 2048
spec 3578 1 3579
spec 3437 127 3580
subst 3577 3572 3564 3581 3575
subst 3565 3572 3566 3576 3582
subst 3565 3566 3523 3571 3583
* 17 341
= 3463 341
refl 3585
law 3587
subst 3586 341 1068 3546 3588
* 2884 1
* 127 1690
= 3590 3591
spec 3578 127 3579
spec 3592 1 3593
subst 3563 3585 3564 3589 3594
subst 3563 3564 3523 3584 3595
= 3415 64
refl 1879
law 3598
subst 3597 436 1925 3532 3599
subst 3516 3562 3523 3596 3600
subst 3516 3523 3517 3561 3601
subst 3516 3517 163 3522 3602
mp 1880 3515 3603
intro 3604
mp 3514 2048 3605
intro 3606
gen 3607
mp 926 2048 3608
intro 3609
dne 3610
intro 3611
gen 3612
gen 3613
gen 3614
mp 1887 3509 3615
intro 3616
= 25 17
imp 3618 89
all 3619
imp 3620 89
= 128 127
imp 3622 89
all 3623
imp 3624 89
imp 455 1607
all 3626
imp 3627 89
imp 371 3628
imp 3629 89
imp 3630 89
imp 584 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3625 3636
= 25 142
imp 3638 89
all 3639
imp 3640 89
imp 3641 1872
all 3642
spec 1875 5 2048
spec 3643 5 3644
spec 3637 1 3645
spec 107 5 2048
mp 3621 3646 3647
gen 3648
gen 3649
mp 1878 3617 3650
intro 3651
= 25 386
imp 3653 89
all 3654
imp 3655 89
imp 3656 1872
all 3657
all 3658
imp 1875 3659
all 3660
= 25 0
imp 3662 89
all 3663
imp 3664 89
imp 3665 1872
all 3666
all 3667
ind 1875
imp 503 1545
all 3670
imp 3671 89
imp 92 3672
imp 3673 89
imp 3674 89
imp 371 3675
imp 3676 89
spec 1870 1 2048
= 70 17
imp 3679 89
all 3680
imp 3681 89
imp 503 503
imp 371 3683
all 3684
imp 3685 89
imp 3682 3686
imp 3687 89
imp 3688 89
imp 927 3689
imp 3690 89
spec 1543 5 2048
mp 3665 3692 2048
subst 1487 5 0 3693 3365
spec 1553 1 2048
subst 3691 0 5 3694 3695
mp 3677 3678 3696
intro 3697
intro 3698
gen 3699
gen 3700
mp 3668 3669 3701
imp 1569 1283
= 1572 17
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 510 3708
imp 3709 89
imp 580 3710
imp 3711 89
imp 3703 3712
imp 3713 89
imp 3714 89
all 3715
spec 1605 1 2048
spec 1604 5 3717
imp 1863 89
all 3719
imp 3720 89
imp 1741 89
all 3722
= 25 282
imp 3724 89
all 3725
imp 3726 89
imp 3727 1872
= 25 599
imp 3729 89
all 3730
imp 3731 89
imp 3732 1872
all 3733
spec 3734 1 2048
spec 3728 17 3735
= 7 648
imp 3737 89
all 3738
imp 3739 89
spec 355 1 2048
spec 354 127 3741
= 128 648
imp 3743 89
all 3744
imp 3745 89
imp 722 201
imp 1843 3747
= 752 17
imp 3749 89
all 3750
imp 3751 89
= 752 5
imp 3753 89
all 3754
imp 3755 89
imp 123 3756
imp 3752 3757
all 3758
spec 140 208 2048
spec 3759 17 3760
spec 3748 386 3761
mp 3711 2048 2048
intro 3763
intro 3764
mp 3713 2048 3765
intro 3766
dne 3767
= 0 17
imp 3769 89
= 2 127
imp 3771 89
all 3772
imp 3773 89
= 0 1
imp 3775 89
imp 3776 332
imp 112 3777
spec 225 0 2048
spec 3778 17 3779
spec 112 17 2048
mp 3774 3780 3781
refl 0
law 3783
subst 206 0 17 2048 3784
mp 1569 2048 3785
intro 3786
mp 3770 3782 3787
mp 580 3768 3788
mp 510 2048 2048
intro 3790
intro 3791
mp 3709 3789 3792
intro 3793
dne 3794
mp 510 3762 3795
mp 3746 3796 2048
mp 3740 3742 3797
mp 451 3736 3798
imp 1905 1725
all 3800
imp 3801 89
imp 584 3802
imp 3803 89
imp 3804 89
imp 455 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
spec 3808 1 2048
= 17 127
imp 3304 3812
+ 1657 127
= 3814 142
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 1783 3819
imp 3820 89
imp 2123 3821
imp 3822 89
imp 3813 3823
imp 3824 89
imp 1905 371
imp 584 3826
all 3827
imp 3828 89
imp 455 3829
imp 3830 89
imp 3831 89
imp 503 3832
imp 3833 89
imp 3834 3807
imp 3825 3835
= 5 142
imp 3308 3837
+ 2651 17
= 3839 282
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 770 3844
imp 3845 89
imp 2193 3846
imp 3847 89
imp 3838 3848
imp 3849 89
imp 2643 371
imp 503 3851
all 3852
imp 3853 89
imp 1905 3854
imp 3855 89
imp 3856 89
imp 371 3857
imp 3858 89
imp 2643 3826
all 3860
imp 3861 89
imp 455 3862
imp 3863 89
imp 3864 89
imp 1905 3865
imp 3866 89
imp 3859 3867
imp 3850 3868
all 3869
= 599 0
imp 3871 1838
= 319 606
imp 3873 89
all 3874
imp 3875 89
+ 2687 17
= 3877 127
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 1021 3882
imp 3883 89
imp 3876 3884
imp 3885 89
imp 3872 3886
imp 3887 89
imp 2679 371
imp 503 3889
all 3890
imp 3891 89
imp 2643 3892
imp 3893 89
imp 3894 89
imp 371 3895
imp 3896 89
imp 2679 1616
all 3898
imp 3899 89
imp 503 3900
imp 3901 89
imp 3902 89
imp 2643 3903
imp 3904 89
imp 3897 3905
imp 3888 3906
all 3907
all 3908
spec 1868 127 2048
spec 3909 17 3910
spec 3870 5 3911
spec 3836 1 3912
mp 1855 3913 2048
mp 1741 3914 2048
mp 1863 3811 3915
intro 3916
mp 3810 2048 3917
intro 3918
gen 3919
mp 3723 3799 3920
intro 3921
dne 3922
mp 3721 2048 3923
intro 3924
gen 3925
mp 3716 3718 3926
intro 3927
dne 3928
mp 1872 2048 3929
intro 3930
subst 3691 0 5 3366 3695
mp 3677 3678 3932
intro 3933
mp 1872 2048 3934
intro 3935
mp 1311 3931 3936
intro 3937
dne 3938
intro 3939
gen 3940
gen 3941
intro 3942
gen 3943
mp 3661 3702 3944
mp 1876 3652 3945
intro 3946
imp 455 3826
all 3948
imp 3949 89
imp 455 3950
imp 3951 89
imp 3952 89
imp 584 3953
imp 3954 89
imp 3955 3807
imp 1905 1607
all 3957
imp 3958 89
imp 371 3959
imp 3960 89
imp 3961 89
imp 455 3962
imp 3963 89
imp 503 3826
all 3965
imp 3966 89
imp 455 3967
imp 3968 89
imp 3969 89
imp 371 3970
imp 3971 89
imp 3964 3972
all 3973
spec 1627 17 2048
spec 3974 127 3975
spec 3956 1 3976
+ 142 1657
= 1666 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
+ 142 3259
+ 282 2651
= 3986 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3834 3955
imp 3994 3995
* 606 5
+ 282 3997
+ 127 2687
= 3998 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 455 3851
all 4007
imp 4008 89
imp 1905 4009
imp 4010 89
imp 4011 89
imp 584 4012
imp 4013 89
imp 4014 3859
imp 4006 4015
all 4016
* 777 5
+ 142 4018
* 777 1
+ 127 4020
= 4019 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 584 3889
all 4029
imp 4030 89
imp 2643 4031
imp 4032 89
imp 4033 89
imp 503 4034
imp 4035 89
imp 4036 3897
imp 4028 4037
all 4038
all 4039
spec 1746 127 2048
spec 4040 5 4041
spec 4017 17 4042
spec 3996 1 4043
imp 3304 1570
+ 1657 5
= 4046 142
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 1793 4051
imp 4052 89
imp 2123 4053
imp 4054 89
imp 4045 4055
imp 4056 89
+ 17 3259
= 4058 3987
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4057 4065
imp 1310 2794
= 1590 282
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 466 4072
imp 4073 89
imp 328 4074
imp 4075 89
imp 4067 4076
imp 4077 89
+ 599 341
= 1643 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4078 4086
all 4087
spec 1835 17 2048
spec 4088 127 4089
spec 4066 5 4090
mp 1855 4091 2048
mp 3985 4044 4092
mp 1741 4093 2048
mp 1733 3977 4094
intro 4095
intro 4096
gen 4097
gen 4098
gen 4099
gen 4100
mp 1869 3947 4101
intro 4102
imp 1569 206
+ 163 1
= 4105 142
imp 4106 89
imp 1752 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 580 4112
imp 4113 89
imp 4104 4114
imp 4115 89
imp 4116 89
all 4117
= 1555 282
imp 4119 89
imp 510 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 328 4125
imp 4126 89
imp 1770 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
spec 1778 17 2048
spec 4132 5 4133
+ 282 1690
= 1689 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
spec 4140 1 2048
+ 5 70
* 17 0
+ 127 4145
= 4144 4146
spec 1827 0 2048
= 1643 1
+ 163 17
= 4150 1
* 127 0
+ 142 4152
= 1 4153
= 4153 1
+ 127 0
add0 127
law 4157
= 4153 143
mul0 17
law 4160
refl 4146
law 4162
subst 4159 4145 0 4161 4163
subst 4155 4156 127 4158 4164
subst 4154 4146 127 4165 4163
= 5 127
imp 1569 4167
+ 341 17
= 4169 142
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 827 4174
imp 4175 89
imp 580 4176
imp 4177 89
imp 4168 4178
imp 4179 89
imp 1837 1310
= 162 282
imp 4182 89
imp 1793 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 447 4188
imp 4189 89
imp 4181 4190
imp 4191 89
imp 1837 2794
+ 1690 5
= 4194 282
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 1752 4199
imp 4200 89
imp 447 4201
imp 4202 89
imp 4193 4203
imp 4204 89
imp 4205 4106
imp 4192 4206
imp 3304 1310
= 7 599
imp 4209 89
all 4210
imp 4211 89
+ 3250 1
= 4213 599
imp 4214 89
imp 4212 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 2123 4220
imp 4221 89
imp 4208 4222
imp 4223 89
imp 3304 2629
= 4046 599
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 1793 4230
imp 4231 89
imp 2123 4232
imp 4233 89
imp 4225 4234
imp 4235 89
imp 4236 1795
imp 4224 4237
all 4238
= 1753 606
imp 4240 89
imp 1752 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 580 4246
imp 4247 89
imp 1748 4248
imp 4249 89
imp 1569 2644
= 1572 606
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 510 4256
imp 4257 89
imp 580 4258
imp 4259 89
imp 4251 4260
imp 4261 89
= 1555 599
imp 4262 4263
imp 4250 4264
all 4265
all 4266
spec 1823 127 2048
spec 4267 17 4268
spec 4239 1 4269
spec 4207 5 4270
mp 4116 4271 2048
mp 4180 4272 2048
subst 4151 127 4146 4166 4273
+ 2832 5
= 1 4150
= 4150 42
refl 1590
law 4278
subst 4277 70 2832 3034 4279
subst 4276 1590 4275 4280 4279
+ 5 2832
= 25 42
spec 15 5 2048
spec 4283 2832 4284
= 1643 25
refl 4144
law 4287
subst 4286 70 2832 3034 4288
subst 4149 4282 4275 4285 4289
subst 4149 4275 1590 4281 4290
subst 4149 1590 4146 4274 4291
mp 4147 4148 4292
intro 4293
mp 1829 4143 4294
intro 4295
mp 4142 2048 4296
intro 4297
gen 4298
mp 4118 4134 4299
intro 4300
dne 4301
intro 4302
gen 4303
gen 4304
gen 4305
mp 1836 4103 4306
intro 4307
imp 1837 1569
+ 1784 1
= 4310 282
imp 4311 89
imp 1793 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 447 4317
imp 4318 89
imp 4309 4319
imp 4320 89
imp 4205 1757
imp 4321 4322
imp 447 4323
imp 4236 1798
imp 4224 4325
imp 2123 4326
all 4327
imp 4263 89
imp 510 4329
imp 4330 89
imp 4262 4331
imp 4250 4332
imp 580 4333
all 4334
all 4335
spec 1817 127 2048
spec 4336 17 4337
spec 4328 5 4338
spec 4324 1 4339
mp 580 4340 3788
mp 1764 4341 2048
mp 1583 4342 2048
mp 1556 2048 2048
intro 4344
intro 4345
mp 1558 4343 4346
intro 4347
dne 4348
mp 1556 2048 4349
intro 4350
= 532 1
mp 1571 2048 2048
intro 4353
intro 4354
mp 1582 2048 4355
intro 4356
dne 4357
mp 1569 4358 2048
spec 3 1 2048
= 532 13
= 436 1
* 0 5
spec 49 5 2048
= 436 2832
subst 4365 17 0 2048 2922
subst 4362 4363 0 4364 4366
refl 1555
law 4368
subst 4361 69 0 4367 4369
subst 4352 2 1 4360 4370
subst 4352 1 127 4359 4371
mp 1556 2048 4372
intro 4373
mp 1888 4351 4374
intro 4375
dne 4376
intro 4377
intro 4378
gen 4379
gen 4380
gen 4381
gen 4382
mp 1824 4308 4383
intro 4384
mp 1761 2048 2048
intro 4386
intro 4387
mp 1763 2048 4388
intro 4389
dne 4390
mp 580 4391 2048
= 532 142
imp 4393 89
imp 1843 4394
imp 4395 89
= 1844 282
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 1843 4401
imp 4402 89
imp 1783 4398
imp 4404 89
+ 3416 1
= 4406 599
imp 4407 89
imp 4212 4408
imp 4409 89
= 127 1
imp 1838 89
imp 4411 4412
+ 1784 5
= 4414 282
imp 4415 89
imp 598 4416
imp 4417 89
= 752 599
imp 4419 89
all 4420
imp 4421 89
+ 3416 17
= 4423 599
imp 4424 89
imp 4422 4425
imp 4426 89
+ 1655 1
= 4428 599
imp 4429 89
imp 4212 4430
imp 4431 89
= 142 5
imp 4433 1801
imp 4434 89
imp 4432 4435
imp 4427 4436
= 649 606
imp 4438 89
all 4439
imp 4440 89
* 599 282
+ 4442 127
= 4443 606
imp 4444 89
imp 4441 4445
imp 4446 89
= 7 606
imp 4448 89
all 4449
imp 4450 89
+ 3259 1
= 4452 606
imp 4453 89
imp 4451 4454
imp 4455 89
= 282 5
imp 4411 89
imp 4457 4458
imp 4459 89
imp 4456 4460
imp 4447 4461
all 4462
= 752 777
imp 4464 89
all 4465
imp 4466 89
* 606 599
+ 4468 17
= 4469 777
imp 4470 89
imp 4467 4471
imp 4472 89
= 7 777
imp 4474 89
all 4475
imp 4476 89
+ 3997 1
= 4478 777
imp 4479 89
imp 4477 4480
imp 4481 89
= 599 5
imp 4483 1801
imp 4484 89
imp 4482 4485
imp 4473 4486
all 4487
all 4488
= 752 810
imp 4490 89
all 4491
imp 4492 89
* 777 127
+ 4494 17
= 4495 810
imp 4496 89
imp 4493 4497
imp 4498 89
= 7 810
imp 4500 89
all 4501
imp 4502 89
+ 4018 1
= 4504 810
imp 4505 89
imp 4503 4506
imp 4507 89
imp 4508 1803
imp 4499 4509
all 4510
all 4511
all 4512
= 1785 2221
imp 4514 89
imp 1783 4515
imp 4516 89
= 1794 2221
imp 4518 89
imp 1793 4519
imp 4520 89
imp 4521 1803
imp 4517 4522
all 4523
all 4524
all 4525
all 4526
spec 1810 282 2048
spec 4527 142 4528
spec 4513 127 4529
spec 4489 5 4530
spec 4463 1 4531
spec 4437 17 4532
mp 4418 4533 2048
mp 4405 4534 2048
mp 1838 2048 2048
intro 4536
intro 4537
mp 4413 4535 4538
intro 4539
dne 4540
subst 4410 5 17 4541 2048
intro 4542
mp 1783 2048 2048
mp 4397 4544 2048
intro 4545
mp 4405 4543 4546
mp 1789 2048 4547
intro 4548
gen 4549
mp 4399 2048 4550
intro 4551
dne 4552
intro 4553
mp 4400 2048 2048
intro 4555
intro 4556
mp 4402 2048 4557
intro 4558
dne 4559
mp 4400 4554 4560
intro 4561
mp 1843 2048 2048
intro 4563
intro 4564
mp 4402 2048 4565
intro 4566
dne 4567
mp 1843 4562 4568
intro 4569
imp 1837 3837
imp 447 4403
imp 4572 89
imp 4571 4573
mp 4572 2048 2048
intro 4575
intro 4576
mp 4574 2048 4577
intro 4578
dne 4579
mp 447 4580 2048
mp 4403 4570 4581
intro 4582
mp 1754 2048 2048
intro 4584
intro 4585
mp 1756 2048 4586
intro 4587
dne 4588
mp 1754 4583 4589
intro 4590
mp 1752 2048 2048
intro 4592
intro 4593
mp 1756 2048 4594
intro 4595
dne 4596
mp 1752 4591 4597
intro 4598
mp 1757 4599 2048
mp 4396 2048 4600
intro 4601
gen 4602
mp 1759 4392 4603
intro 4604
dne 4605
intro 4606
intro 4607
intro 4608
gen 4609
gen 4610
gen 4611
gen 4612
mp 1818 4385 4613
intro 4614
= 282 208
imp 4616 89
all 4617
spec 425 142 2048
= 319 386
imp 4620 89
all 4621
imp 4622 89
= 319 648
imp 4624 89
all 4625
imp 4626 89
= 649 5
imp 4628 89
all 4629
imp 4630 89
imp 4631 332
imp 4627 4632
imp 123 332
imp 328 4634
all 4635
spec 140 51 2048
spec 4636 183 4637
spec 4633 142 4638
imp 112 323
spec 190 0 2048
spec 4640 17 4641
mp 3774 4642 3781
mp 4623 4639 4643
intro 4544
intro 4645
mp 1788 2048 4646
intro 4647
dne 4648
mp 1783 4644 4649
mp 2123 4619 4650
= 142 17
imp 1799 89
imp 4652 4653
imp 4654 89
= 649 6
imp 4656 89
all 4657
imp 4658 89
* 208 142
+ 4660 127
= 4661 599
imp 4662 89
imp 4659 4663
imp 4664 89
* 208 17
+ 4666 5
= 4667 599
imp 4668 89
imp 188 4669
imp 4670 89
= 128 282
imp 4672 89
all 4673
imp 4674 89
+ 282 1
= 4676 127
imp 4677 89
all 4678
imp 4679 89
+ 599 1
= 4681 5
imp 4682 89
all 4683
imp 4684 89
= 8 599
imp 4686 89
all 4687
imp 4688 89
= 282 1
imp 4689 4690
imp 4685 4691
spec 229 142 2048
spec 4692 17 4693
= 752 183
imp 4695 89
all 4696
imp 4697 89
* 6 127
+ 4699 17
= 4700 606
+ 58 142
= 4702 606
imp 4703 451
imp 4701 4704
imp 4698 4705
= 649 386
imp 4707 89
all 4708
imp 4709 89
* 183 5
+ 4711 127
= 4712 777
* 183 1
+ 4714 282
= 4715 777
imp 4716 219
imp 4713 4717
imp 4710 4718
all 4719
= 2095 648
imp 4721 89
all 4722
imp 4723 89
* 386 5
+ 4725 142
= 4726 810
= 674 810
imp 4728 219
imp 4727 4729
imp 4724 4730
all 4731
all 4732
= 656 2221
= 659 2221
imp 4735 219
imp 4734 4736
imp 654 4737
all 4738
all 4739
all 4740
= 656 2310
= 659 2310
imp 4743 219
imp 4742 4744
imp 654 4745
all 4746
all 4747
all 4748
all 4749
spec 668 599 2048
spec 4750 1 4751
spec 4741 5 4752
spec 4733 127 4753
spec 4720 17 4754
spec 4706 142 4755
mp 188 4756 2048
mp 4668 4757 2048
mp 4662 4758 2048
mp 4680 4694 4759
= 2095 183
imp 4761 89
all 4762
imp 4763 89
* 6 282
+ 4765 142
= 4766 606
+ 58 17
= 4768 606
imp 4769 4689
imp 4767 4770
imp 4764 4771
= 2127 386
imp 4773 89
all 4774
imp 4775 89
+ 4711 282
= 4777 777
+ 4714 127
= 4779 777
imp 4780 219
imp 4778 4781
imp 4776 4782
all 4783
+ 2159 1
= 4785 648
imp 4786 89
all 4787
imp 4788 89
+ 4725 599
= 4790 810
imp 4791 4729
imp 4789 4792
all 4793
all 4794
spec 4741 127 4752
spec 4795 5 4796
spec 4784 142 4797
spec 4772 17 4798
mp 4659 4799 2048
mp 4662 4800 2048
mp 4668 4801 2048
mp 4675 4760 4802
mp 4652 2048 4803
+ 4660 5
= 4661 4805
+ 1 142
= 4807 42
imp 4808 4652
+ 1 282
= 4810 13
imp 4811 4457
all 4812
spec 46 127 2048
spec 4813 5 4814
spec 4809 4660 4815
= 4766 1
= 606 1
= 4700 4768
refl 142
law 4820
subst 2629 142 17 4803 4821
refl 4667
law 4823
subst 4819 17 142 4822 4824
= 1 4700
subst 4826 4667 599 2048 4824
subst 4818 4667 4805 4825 4827
subst 4817 599 4805 4828 2048
mp 4806 4816 4829
mp 1799 4804 4830
intro 4831
intro 4832
mp 4668 2048 2048
intro 4834
intro 4835
mp 4670 2048 4836
intro 4837
dne 4838
mp 4668 4833 4839
intro 4840
mp 188 2048 2048
intro 4842
intro 4843
mp 4670 2048 4844
intro 4845
dne 4846
mp 188 4841 4847
intro 4848
+ 1068 17
= 4850 606
imp 4851 89
imp 3756 4852
imp 4853 89
subst 4854 282 208 2048 2048
mp 4671 4849 4855
intro 4856
mp 4662 2048 2048
intro 4858
intro 4859
mp 4664 2048 4860
intro 4861
dne 4862
mp 4662 4857 4863
intro 4864
mp 4659 2048 2048
intro 4866
intro 4867
mp 4664 2048 4868
intro 4869
dne 4870
mp 4659 4865 4871
intro 4872
= 2095 5
imp 4874 89
all 4875
imp 4876 89
+ 2592 142
= 4878 606
imp 4879 89
imp 4877 4880
imp 4881 89
subst 4882 282 208 2048 2048
mp 4665 4873 4883
mp 4655 2048 4884
intro 4885
gen 4886
mp 4618 4651 4887
intro 4888
dne 4889
intro 4890
intro 4891
gen 4892
gen 4893
gen 4894
gen 4895
gen 4896
gen 4897
mp 1811 4615 4898
intro 4899
= 1555 142
imp 4901 89
imp 510 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 332 4910
spec 1567 5 2048
spec 4911 1 4912
spec 3778 1 3779
spec 112 1 2048
mp 112 4914 4915
subst 206 0 1 2048 3784
mp 206 2048 4917
intro 4918
mp 3776 4916 4919
mp 332 4913 4920
imp 4118 89
imp 1837 206
imp 1798 89
all 4924
imp 4925 89
imp 447 4926
imp 4927 89
imp 4923 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
spec 4931 5 2048
imp 1757 4321
imp 1798 4224
all 4936
imp 4331 4250
all 4938
all 4939
spec 1768 127 2048
spec 4940 17 4941
spec 4937 5 4942
spec 4935 1 4943
mp 1559 4944 2048
mp 1764 4934 4945
intro 4946
mp 4933 2048 4947
intro 4948
gen 4949
mp 1561 2048 4950
intro 4951
dne 4952
mp 4922 2048 4953
intro 4954
gen 4955
mp 1564 4921 4956
intro 4957
dne 4958
mp 1777 2048 4959
intro 4960
= 0 0
imp 206 4962
* 5 0
+ 4964 1
= 4965 17
imp 4966 89
imp 466 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 332 4972
imp 4973 89
imp 4963 4974
imp 4975 89
spec 1775 0 2048
intro 3784
mp 4963 2048 4978
imp 332 3776
spec 204 0 2048
spec 4980 1 4981
mp 332 4982 2048
subst 1283 1 0 2048 2401
mp 3775 4983 4984
intro 4985
dne 4986
intro 4987
mp 4973 4979 4988
intro 4989
mp 4976 4977 4990
intro 4991
mp 1777 2048 4992
intro 4993
mp 207 4961 4994
intro 4995
dne 4996
gen 4997
gen 4998
mp 1779 4900 4999
intro 5000
spec 4980 17 4981
= 319 183
imp 5003 89
all 5004
imp 5005 89
imp 201 332
imp 5006 5007
spec 4636 208 4637
spec 5008 17 5009
spec 4640 1 4641
mp 112 5011 4915
mp 323 5010 5012
mp 1558 2048 3792
intro 5014
dne 5015
mp 510 5013 5016
mp 580 5002 5017
refl 17
law 5019
subst 1570 17 0 2048 5020
mp 3769 5018 5021
intro 5022
dne 5023
intro 5024
mp 1748 2048 5025
spec 1758 1 2048
mp 1559 5027 2048
intro 5028
intro 5029
mp 1761 5026 5030
intro 5031
intro 5032
gen 5033
gen 5034
gen 5035
gen 5036
mp 1769 5001 5037
intro 5038
+ 127 69
+ 0 70
= 5040 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
spec 1653 1 2048
spec 1652 5 5049
+ 142 69
= 5051 5041
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
+ 142 70
= 5040 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
+ 142 163
+ 282 341
= 5067 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
+ 282 163
+ 17 341
= 5076 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
= 5067 5077
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5084 5091
imp 5075 5092
+ 282 1688
= 5094 1700
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
= 5094 1691
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 1698 5108
imp 5101 5109
all 5110
spec 1686 1 2048
spec 1685 5 5112
spec 5111 17 5113
spec 5093 0 5114
+ 127 70
= 5051 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
= 1643 5068
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5084 5130
spec 1710 1 2048
spec 1709 17 5132
spec 5131 5 5133
+ 282 3259
+ 17 2651
= 5135 5136
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 5084
imp 2434 5144
+ 127 3997
+ 17 2687
= 5146 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 1698
imp 2454 5155
all 5156
spec 1720 1 2048
spec 1719 127 5158
spec 5157 17 5159
spec 5145 5 5160
mp 1730 2048 2048
intro 5162
intro 5163
mp 1732 2048 5164
intro 5165
dne 5166
mp 584 2048 2048
intro 5168
intro 5169
mp 1729 5167 5170
intro 5171
dne 5172
mp 584 5161 5173
mp 1665 5174 2048
mp 5123 5134 5175
mp 5066 5115 5176
spec 1723 1 2048
spec 1722 17 5178
mp 503 2048 2048
intro 5180
intro 5181
mp 1732 2048 5182
intro 5183
dne 5184
mp 503 5179 5185
mp 5058 5177 5186
mp 5048 5050 5187
mp 371 2048 5188
mp 584 2048 5173
imp 1905 503
imp 455 5191
all 5192
imp 5193 89
imp 2434 5194
imp 5195 89
imp 5196 89
imp 3048 5197
mp 5196 2048 2048
intro 5199
intro 5200
mp 5198 2048 5201
intro 5202
dne 5203
mp 5193 2048 2048
intro 5205
intro 5206
mp 5195 5204 5207
intro 5208
dne 5209
spec 5192 1 5210
+ 282 69
= 5212 5041
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
spec 1652 127 5049
= 5212 5059
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
+ 599 163
= 5228 5068
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
= 5228 5077
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5084 5242
imp 5235 5243
+ 606 1688
= 5245 1700
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
= 5245 1691
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 1698 5259
imp 5252 5260
all 5261
spec 1685 127 5112
spec 5262 17 5263
spec 5244 0 5264
+ 282 70
= 5051 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
spec 5131 127 5133
= 70 599
imp 5275 89
all 5276
imp 5277 89
= 3998 5147
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 5084
imp 5278 5286
= 341 606
imp 5288 89
all 5289
imp 5290 89
+ 127 4018
+ 17 4020
= 5292 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 1698
imp 5291 5301
all 5302
spec 1719 142 5158
spec 5303 17 5304
spec 5287 127 5305
mp 455 5306 2048
+ 142 2651
= 5135 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
+ 599 3997
= 5316 5147
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
+ 17 3997
+ 599 2687
= 5324 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5323 5332
+ 17 4018
= 5334 4021
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5300 5341
all 5342
spec 1710 142 2048
spec 5343 127 5344
spec 5333 17 5345
mp 5315 5346 2048
mp 3994 5307 5347
mp 5273 5274 5348
mp 5227 5265 5349
mp 503 5179 2048
mp 5058 5350 5351
mp 5219 5220 5352
mp 584 5211 5353
mp 455 5354 2048
intro 5355
intro 5356
gen 5357
mp 1735 5190 5358
intro 5359
mp 1738 5189 5360
intro 5361
intro 5362
intro 5363
gen 5364
gen 5365
gen 5366
gen 5367
mp 1747 5039 5368
intro 5369
+ 0 1690
= 1689 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
+ 17 4152
= 5379 1644
imp 5380 89
all 5381
imp 5382 89
spec 5376 0 2048
+ 5 4145
= 5385 5041
spec 5381 1 2048
= 5379 1
= 163 1
+ 0 163
= 1 5390
= 5390 1
+ 0 2832
spec 3 2832 2048
= 5390 2
refl 5041
law 5396
subst 5395 70 2832 3034 5397
subst 5392 5393 2832 5394 5398
subst 5391 5041 2832 5399 5397
subst 5389 2832 5041 5400 3034
subst 3033 70 5 2048 3036
subst 1800 70 5041 5401 5402
+ 5 0
add0 5
law 5405
= 5379 25
refl 5385
law 5408
subst 5407 4145 0 4161 5409
subst 5388 5404 5 5406 5410
subst 5388 5 5041 5403 5411
mp 5386 5387 5412
intro 5413
mp 5383 5384 5414
intro 5415
mp 5378 2048 5416
intro 5417
gen 5418
mp 926 2048 5419
intro 5420
dne 5421
intro 5422
gen 5423
gen 5424
mp 1724 5370 5425
intro 5426
+ 127 2651
= 3986 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
+ 142 2687
= 3998 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
+ 599 4018
+ 282 4020
= 5444 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
* 606 436
+ 282 5453
= 5454 5436
imp 5455 89
all 5456
imp 5457 89
spec 5450 69 2048
* 599 69
+ 142 5460
* 599 70
+ 127 5462
= 5461 5463
spec 5456 70 2048
= 5454 1
* 3257 5
+ 142 5467
* 606 127
* 5469 17
+ 282 5470
= 5471 1
+ 282 3257
= 5473 1
= 3986 1
+ 127 3258
* 5469 5
+ 142 5477
= 5478 1
* 17 599
* 1 5480
+ 5481 127
* 606 163
+ 142 5483
= 1 5484
= 5484 1
+ 127 5481
= 143 4807
spec 15 127 2048
spec 5488 5481 5489
= 5484 143
= 5483 1
* 599 2832
* 606 3141
= 5494 1
* 1 3257
* 5 5469
= 5497 59
* 1 606
= 2687 5499
spec 66 599 2048
spec 5500 17 5501
refl 5496
law 5503
subst 5498 3257 5480 5502 5504
* 1 599
* 5506 17
* 845 1
* 5 2687
= 5508 5509
spec 85 599 3540
spec 5510 17 5511
* 2651 17
* 3997 127
= 5514 1068
spec 5500 1 5501
refl 5513
law 5517
subst 5515 2651 5506 5516 5518
= 1 5514
* 3997 1
* 606 59
= 5521 5522
* 4018 1
* 777 59
= 5524 5525
all 5526
spec 86 599 2048
spec 5527 1 5528
spec 5523 17 5529
subst 5520 5513 5493 5530 5518
subst 5495 5513 5507 5519 5531
subst 5495 5507 5496 5512 5532
subst 5495 5496 5481 5505 5533
= 5483 2687
refl 5462
law 5536
subst 5535 70 2832 3034 5537
subst 5492 5493 5481 5534 5538
refl 5463
law 5540
subst 5491 5462 5481 5539 5541
subst 5486 5487 5482 5490 5542
subst 5485 5463 5482 5543 5541
= 5478 143
= 5477 1
* 5480 1
* 127 606
* 5548 5
= 5549 1
* 17 5506
* 127 845
= 5552 1
* 2832 599
spec 3569 599 3570
* 70 599
* 163 606
= 5557 5499
refl 5556
law 5559
subst 5558 70 2832 3034 5560
= 1 5557
spec 3437 599 3580
subst 5562 5556 5551 5563 5560
subst 5553 5556 5554 5561 5564
subst 5553 5554 5481 5555 5565
* 17 2651
* 127 3997
= 5568 341
refl 5567
law 5570
subst 5569 2651 5506 5516 5571
* 5548 1
* 127 2687
= 5573 5574
spec 3578 599 3579
spec 5575 1 5576
subst 5550 5567 5551 5572 5577
subst 5550 5551 5481 5566 5578
= 5477 64
refl 3258
law 5581
subst 5580 3257 5480 5502 5582
subst 5546 5547 5481 5579 5583
refl 5476
law 5585
subst 5545 3258 5481 5584 5586
subst 5479 5487 5482 5490 5587
subst 5479 5482 5463 5544 5588
+ 142 64
= 3986 5590
= 1 5469
refl 3257
law 5593
subst 5592 3257 282 2048 5594
refl 1658
law 5596
subst 5591 282 3257 5595 5597
subst 5475 5476 5463 5589 5598
subst 5474 1658 5463 5599 2048
+ 282 2832
= 5471 5601
refl 5468
law 5603
subst 5602 3257 282 2048 5604
subst 5472 1656 5463 5600 5605
* 5 5480
+ 5607 142
= 1 5471
+ 142 5607
= 4676 4810
spec 15 142 2048
spec 5611 5607 5612
= 5471 4676
= 5470 1
* 5480 5
* 5548 17
= 5617 1
* 17 948
* 17 606
* 127 5620
= 5621 1
* 2912 599
= 3562 3585
spec 3438 17 3439
spec 5624 599 5625
* 69 599
* 436 606
= 5628 5499
refl 5627
law 5630
subst 5629 69 2912 2915 5631
= 1 5628
= 1879 3517
spec 3578 5 3579
spec 5634 599 5635
subst 5633 5627 5619 5636 5631
subst 5622 5627 5623 5632 5637
subst 5622 5623 5607 5626 5638
* 17 3259
* 606 17
* 127 5641
= 5642 341
spec 5500 5 5501
refl 5640
law 5645
subst 5643 3259 948 5644 5646
spec 5575 5 5576
subst 5618 5640 5619 5647 5648
subst 5618 5619 5607 5639 5649
= 5470 2832
refl 5467
law 5652
subst 5651 3257 5480 5502 5653
subst 5615 5616 5607 5650 5654
subst 5614 5467 5607 5655 5604
subst 5472 5610 5608 5613 5656
subst 5609 5468 5608 5657 5604
= 5454 4676
= 5453 1
* 599 2912
* 606 1925
= 5662 1
* 5 3257
* 17 5469
= 5665 70
refl 5664
law 5667
subst 5666 3257 5480 5502 5668
* 948 17
* 5620 1
* 17 2687
= 5671 5672
spec 3438 599 3439
spec 5673 17 5674
* 3259 17
* 5641 127
= 5677 1068
refl 5676
law 5679
subst 5678 3259 948 5644 5680
= 1 5677
* 5641 1
* 606 70
= 5683 5684
spec 5527 5 5528
spec 5685 17 5686
subst 5682 5676 5661 5687 5680
subst 5663 5676 5670 5681 5688
subst 5663 5670 5664 5675 5689
subst 5663 5664 5607 5669 5690
= 5453 2687
refl 5460
law 5693
subst 5692 69 2912 2915 5694
subst 5660 5661 5607 5691 5695
refl 5461
law 5697
subst 5659 5460 5607 5696 5698
subst 5466 5610 5608 5613 5699
subst 5466 5608 5468 5658 5700
subst 5466 5468 5463 5606 5701
mp 5464 5465 5702
intro 5703
mp 5458 5459 5704
intro 5705
mp 5452 2048 5706
intro 5707
gen 5708
mp 1661 2048 5709
intro 5710
dne 5711
mp 5443 2048 5712
intro 5713
gen 5714
mp 1664 2048 5715
intro 5716
dne 5717
mp 5435 2048 5718
intro 5719
gen 5720
mp 1714 2048 5721
intro 5722
dne 5723
intro 5724
intro 5725
gen 5726
gen 5727
gen 5728
gen 5729
mp 1721 5427 5730
intro 5731
spec 3992 1 2048
= 1691 1689
spec 3980 5 2048
+ 142 3250
= 1 5736
refl 1689
law 5738
subst 5737 1689 1691 2048 5739
mp 5734 5735 5740
intro 5741
mp 3982 5733 5742
intro 5743
mp 3994 2048 5744
intro 5745
gen 5746
mp 1694 2048 5747
intro 5748
dne 5749
mp 3985 2048 5750
intro 5751
gen 5752
mp 1697 2048 5753
intro 5754
dne 5755
intro 5756
gen 5757
gen 5758
gen 5759
mp 1711 5732 5760
intro 5761
= 5135 5428
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
= 5316 5436
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
+ 606 4018
= 5777 5445
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
* 810 5
+ 777 5785
* 810 1
+ 599 5787
= 5786 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
* 777 148
+ 606 5796
= 5797 5445
imp 5798 89
all 5799
imp 5800 89
spec 5793 150 2048
* 606 150
+ 599 5803
* 606 25
+ 142 5805
= 5804 5806
spec 5799 25 2048
= 5797 1
+ 599 5469
+ 5810 3997
* 777 142
+ 606 5812
* 777 17
+ 5813 5814
= 5815 1
+ 282 5641
+ 5817 3997
+ 599 4494
+ 5819 5814
= 5820 1
+ 3998 5641
+ 599 5814
+ 5823 4494
= 5824 1
+ 5436 5641
+ 282 4018
+ 5827 4494
= 5828 1
+ 5620 142
+ 5499 5830
* 777 150
+ 282 5832
= 1 5833
= 5833 1
+ 5499 5620
+ 142 5836
* 127 777
+ 1022 5838
+ 282 5839
= 5840 1
+ 142 5620
+ 5499 5842
+ 282 5838
+ 1022 5844
+ 1022 1
= 5845 5846
spec 5611 5620 5612
refl 5843
law 5849
subst 5847 5842 5830 5848 5850
+ 282 5846
+ 1022 4676
= 5852 5853
+ 599 8
+ 5 4681
= 5855 5856
all 5857
spec 34 142 2048
spec 5858 5499 5859
spec 5854 5620 5860
subst 5841 5843 5831 5851 5861
= 5833 4676
= 5832 1
* 606 42
+ 5 127
* 777 5866
= 5867 1
+ 2687 5641
+ 4018 4494
= 5870 1
+ 5499 5641
+ 1022 4494
= 5873 5846
* 1 777
= 4020 5875
spec 66 606 2048
spec 5876 17 5877
refl 5872
law 5879
subst 5874 5641 5620 5878 5880
+ 1 4494
= 5870 5882
spec 5876 1 5877
refl 5869
law 5885
subst 5883 2687 5499 5884 5886
subst 5871 5872 5836 5881 5887
* 777 8
+ 4018 4020
= 5889 5890
* 810 8
+ 5785 5787
= 5892 5893
all 5894
spec 74 606 2048
spec 5895 1 5896
spec 5891 17 5897
subst 5868 5869 5836 5888 5898
= 5832 4020
+ 1 127
= 128 5901
spec 15 17 2048
spec 5902 1 5903
refl 5805
law 5905
subst 5900 25 42 5904 5906
subst 5864 5865 5836 5899 5907
refl 5806
law 5909
subst 5863 5805 5836 5908 5910
subst 5835 5837 5831 5862 5911
subst 5834 5806 5831 5912 5910
+ 5499 142
+ 5914 5620
+ 1022 282
+ 5916 5838
= 5917 1
+ 5916 1
= 5919 5853
* 17 810
+ 5921 5
+ 5922 1
+ 5921 8
= 5923 5924
all 5925
spec 23 5499 2048
spec 5926 142 5927
spec 5920 5620 5928
subst 5918 5843 5831 5851 5929
+ 5914 5641
+ 5916 4494
= 5932 5919
refl 5931
law 5934
subst 5933 5641 5620 5878 5935
= 5828 5882
= 5827 1
+ 142 5499
spec 5611 5499 5612
= 5827 4676
refl 5436
law 5942
subst 5941 2687 5499 5884 5943
subst 5938 5939 5914 5940 5944
refl 5826
law 5946
subst 5937 5436 5914 5945 5947
subst 5829 5931 5915 5936 5948
subst 5829 5915 5831 5930 5949
subst 5829 5831 5806 5913 5950
= 5824 5882
refl 5822
law 5953
subst 5952 3998 5436 2048 5954
subst 5825 5826 5806 5951 5955
+ 5620 282
+ 845 5957
= 1 5824
+ 845 282
+ 5960 5620
* 17 777
+ 5962 599
+ 5963 5838
= 5964 1
+ 282 5620
+ 845 5966
+ 599 5838
+ 5962 5968
+ 5962 1
= 5969 5970
+ 1 599
= 4681 5972
spec 15 282 2048
spec 5973 5620 5974
refl 5967
law 5976
subst 5971 5966 5957 5975 5977
+ 5963 1
+ 5962 4681
= 5979 5980
* 127 810
+ 5982 5
+ 5983 1
+ 5982 8
= 5984 5985
all 5986
spec 23 845 2048
spec 5987 282 5988
spec 5981 5620 5989
subst 5965 5967 5958 5978 5990
+ 5960 5641
+ 5963 4494
= 5993 5979
refl 5992
law 5995
subst 5994 5641 5620 5878 5996
= 5823 1
+ 282 845
spec 5973 845 5974
= 5823 4681
spec 5876 5 5877
refl 3998
law 6003
subst 6001 3997 845 6002 6004
subst 5998 5999 5960 6000 6005
subst 5952 3998 5960 6006 5954
subst 5825 5992 5961 5997 6007
subst 5825 5961 5958 5991 6008
subst 5959 5822 5958 6009 5954
+ 5957 845
+ 5838 599
+ 6012 5962
= 6013 1
+ 5620 5960
+ 5838 5970
+ 5838 1
+ 5962 6017
= 6016 6018
* 142 810
+ 6020 8
+ 6020 1
+ 5 6022
= 6021 6023
all 6024
spec 34 5620 2048
spec 6025 845 6026
spec 6019 282 6027
+ 5620 5999
+ 599 5962
+ 5838 6030
= 6031 6017
refl 6029
law 6033
subst 6032 5999 5960 6000 6034
+ 6012 1
+ 5838 4681
= 6036 6037
+ 6020 5
+ 6039 1
= 6040 6021
all 6041
spec 23 5620 2048
spec 6042 282 6043
spec 6038 845 6044
subst 6014 6029 6015 6035 6045
subst 6014 6015 5958 6028 6046
+ 5957 3997
+ 6012 5814
= 6049 6036
refl 6048
law 6051
subst 6050 3997 845 6002 6052
+ 1 5814
= 5820 6054
= 5819 1
= 5819 4681
refl 5817
law 6058
subst 6057 5641 5620 5878 6059
subst 6056 5966 5957 5975 6060
refl 5818
law 6062
subst 6055 5817 5957 6061 6063
subst 5821 6048 6011 6053 6064
subst 5821 6011 5958 6047 6065
subst 5821 5958 5822 6010 6066
subst 5821 5822 5806 5956 6067
= 5815 6054
refl 5811
law 6070
subst 6069 5810 5817 2048 6071
subst 5816 5818 5806 6068 6072
+ 5548 599
+ 845 6074
= 1 5815
+ 6074 845
* 142 777
+ 6078 606
+ 6079 5962
= 6080 1
+ 845 599
+ 5548 6082
+ 6078 5970
+ 6078 1
+ 5962 6085
= 6084 6086
* 282 810
+ 6088 8
+ 6088 1
+ 5 6090
= 6089 6091
all 6092
spec 34 5548 2048
spec 6093 845 6094
spec 6087 599 6095
+ 599 845
+ 5548 6097
+ 606 5962
+ 6078 6099
= 6100 6085
+ 606 1
+ 1 606
= 6102 6103
spec 15 599 2048
spec 6104 845 6105
refl 6098
law 6107
subst 6101 6097 6082 6106 6108
+ 6079 1
+ 6078 6102
= 6110 6111
+ 6088 5
+ 6113 1
= 6114 6089
all 6115
spec 23 5548 2048
spec 6116 599 6117
spec 6112 845 6118
subst 6081 6098 6083 6109 6119
subst 6081 6083 6075 6096 6120
+ 6074 3997
+ 6079 5814
= 6123 6110
refl 6122
law 6125
subst 6124 3997 845 6002 6126
= 5813 1
+ 599 5548
spec 6104 5548 6105
= 5813 6102
spec 5876 127 5877
refl 5810
law 6133
subst 6131 5469 5548 6132 6134
subst 6128 6129 6074 6130 6135
subst 6069 5810 6074 6136 6071
subst 5816 6122 6077 6127 6137
subst 5816 6077 6075 6121 6138
subst 6076 5811 6075 6139 6071
+ 845 5548
+ 599 6141
+ 5962 6078
+ 606 6143
= 6144 1
+ 845 6129
+ 606 6078
+ 5962 6147
= 6148 5970
refl 6146
law 6150
subst 6149 6129 6074 6130 6151
+ 606 5970
+ 5962 6102
= 6153 6154
+ 777 8
+ 777 1
+ 5 6157
= 6156 6158
all 6159
spec 34 599 2048
spec 6160 845 6161
spec 6155 5548 6162
subst 6145 6146 6075 6152 6163
= 5797 6102
= 5796 1
* 606 5866
+ 17 142
* 777 6168
= 6169 1
+ 3997 5469
+ 5814 5812
= 6172 1
+ 845 5469
+ 5962 5812
= 6175 5970
refl 6174
law 6177
subst 6176 5469 5548 6132 6178
+ 1 5812
= 6172 6180
refl 6171
law 6182
subst 6181 3997 845 6002 6183
subst 6173 6174 6141 6179 6184
* 777 25
+ 5814 4020
= 6186 6187
spec 5895 5 5896
spec 6188 127 6189
subst 6170 6171 6141 6185 6190
= 5796 4020
spec 5488 5 5489
refl 5803
law 6194
subst 6192 150 5866 6193 6195
subst 6166 6167 6141 6191 6196
refl 5804
law 6198
subst 6165 5803 6141 6197 6199
subst 5809 6142 6075 6164 6200
subst 5809 6075 5811 6140 6201
subst 5809 5811 5806 6073 6202
mp 5807 5808 6203
intro 6204
mp 5801 5802 6205
intro 6206
mp 5795 2048 6207
intro 6208
gen 6209
mp 5439 2048 6210
intro 6211
dne 6212
mp 5784 2048 6213
intro 6214
gen 6215
mp 5442 2048 6216
intro 6217
dne 6218
mp 5776 2048 6219
intro 6220
gen 6221
mp 1661 2048 6222
intro 6223
dne 6224
mp 5769 2048 6225
intro 6226
gen 6227
mp 1664 2048 6228
intro 6229
dne 6230
intro 6231
intro 6232
gen 6233
gen 6234
gen 6235
gen 6236
mp 1687 5762 6237
intro 6238
+ 127 161
= 1690 6240
imp 6241 89
all 6242
imp 6243 89
= 1690 161
imp 6245 89
all 6246
imp 6247 89
+ 142 5
= 1657 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 2609
imp 2613 6254
= 2651 18
imp 6256 89
all 6257
imp 6258 89
imp 6259 2659
imp 2664 6260
all 6261
spec 1641 127 2048
spec 6262 17 6263
spec 6255 163 6264
= 163 163
spec 6246 5 2048
refl 163
law 6268
mp 6266 6267 6269
intro 6270
mp 6248 6265 6271
= 341 1643
spec 6242 1 2048
= 1688 1
= 1 6240
refl 1643
law 6277
subst 6276 1643 1644 2048 6278
+ 0 1688
= 1 6280
= 6280 1
+ 0 1068
spec 3 1068 2048
= 6280 2
refl 1644
law 6286
subst 6285 341 1068 3546 6287
subst 6282 6283 1068 6284 6288
subst 6281 1644 1068 6289 6287
subst 6275 1068 1644 6290 3546
subst 6275 1644 1643 6279 6291
mp 6273 6274 6292
intro 6293
mp 6244 6272 6294
mp 1715 2048 6295
intro 6296
gen 6297
mp 1647 2048 6298
intro 6299
dne 6300
mp 345 2048 6301
intro 6302
gen 6303
mp 1650 2048 6304
intro 6305
dne 6306
intro 6307
gen 6308
gen 6309
mp 1654 6239 6310
intro 6311
+ 5 17
= 341 6313
imp 6314 89
all 6315
imp 6316 89
= 1690 18
imp 6318 89
all 6319
imp 6320 89
imp 6321 2009
imp 2075 6322
= 1657 18
imp 6324 89
all 6325
imp 6326 89
imp 6327 2613
imp 2083 6328
all 6329
spec 1636 17 2048
spec 6330 1 6331
spec 6323 5 6332
mp 931 6333 2048
spec 4283 1 4284
subst 2009 8 13 6335 2048
mp 6317 6334 6336
intro 6337
intro 6338
gen 6339
gen 6340
gen 6341
mp 1642 6312 6342
intro 6343
+ 127 17
= 1690 6345
imp 6346 89
all 6347
= 1657 127
imp 6349 89
all 6350
imp 6351 89
+ 142 127
+ 6353 1
= 6354 142
imp 6355 89
all 6356
imp 6357 89
spec 102 142 2048
subst 2664 0 17 5021 6359
intro 6360
= 128 0
imp 6362 89
all 6363
imp 6364 89
spec 1543 17 2048
+ 127 142
+ 6367 1
+ 0 142
= 6368 6369
imp 6370 89
all 6371
imp 6372 89
+ 6249 1
+ 0 5
= 6374 6375
imp 6376 89
all 6377
imp 6378 89
= 143 0
imp 6380 89
all 6381
imp 6382 89
imp 6379 6383
+ 562 1
= 6385 18
imp 6386 89
all 6387
imp 6388 89
= 4676 17
imp 6390 89
all 6391
imp 6392 89
imp 6389 6393
all 6394
spec 181 17 2048
spec 6395 0 6396
spec 6384 127 6397
= 6354 6369
imp 6399 89
all 6400
imp 6401 89
= 6368 6353
imp 6403 89
all 6404
imp 6405 89
+ 142 282
+ 6407 1
+ 282 142
= 6408 6409
imp 6410 89
all 6411
imp 6412 89
+ 6409 1
= 6414 5
imp 6415 89
all 6416
imp 6417 89
= 6408 5
imp 6419 89
all 6420
imp 6421 89
imp 6418 6422
imp 6413 6423
+ 0 127
+ 282 599
+ 6426 1
= 6427 17
imp 6428 89
all 6429
imp 6430 89
= 6427 5
imp 6432 89
all 6433
imp 6434 89
imp 123 6435
imp 6431 6436
all 6437
+ 17 127
spec 140 6439 2048
spec 6438 6345 6440
spec 6424 6425 6441
= 6439 6345
= 6367 1
imp 6444 6422
spec 125 6439 2048
spec 6445 6345 6446
= 1 6353
spec 5488 17 5489
refl 6345
law 6450
subst 6448 6345 6439 6449 6451
mp 6443 6447 6452
mp 6406 6442 6453
= 143 6369
imp 6455 89
all 6456
imp 6457 89
= 6414 282
imp 6459 89
all 6460
imp 6461 89
= 4676 5
imp 6463 89
all 6464
imp 6465 89
imp 6466 6418
imp 6462 6467
+ 599 282
+ 6469 1
= 6470 17
imp 6471 89
all 6472
imp 6473 89
= 6470 5
imp 6475 89
all 6476
imp 6477 89
imp 123 6478
imp 6474 6479
all 6480
spec 140 6345 2048
spec 6481 127 6482
spec 6468 6425 6483
mp 6358 6484 2048
= 127 6425
= 142 1
imp 6487 6466
spec 125 127 2048
spec 6488 6425 6489
= 1 6369
spec 3 127 2048
refl 6425
law 6493
subst 6491 6425 127 6492 6494
mp 6486 6490 6495
mp 6458 6485 6496
mp 6402 6454 6497
mp 6373 6398 6498
mp 6365 6366 6499
mp 1569 6361 6500
intro 6501
= 4428 142
imp 6503 89
all 6504
imp 6505 89
= 6354 1655
imp 6507 89
all 6508
imp 6509 89
= 6414 3257
imp 6511 89
all 6512
imp 6513 89
+ 3257 1
= 6515 5
imp 6516 89
all 6517
imp 6518 89
imp 6519 6418
imp 6514 6520
spec 6481 1690 6482
spec 6521 127 6522
= 6345 1690
= 6353 1
imp 6525 6418
spec 125 6345 2048
spec 6526 1690 6527
= 1 1655
refl 1690
law 6530
subst 6529 1690 6345 2048 6531
mp 6524 6528 6532
mp 6510 6523 6533
= 4213 142
imp 6535 89
all 6536
imp 6537 89
= 4428 3250
imp 6539 89
all 6540
imp 6541 89
* 599 127
= 6515 6543
imp 6544 89
all 6545
imp 6546 89
+ 6543 1
= 6548 5
imp 6549 89
all 6550
imp 6551 89
imp 6552 6519
imp 6547 6553
+ 5469 1
= 6555 17
imp 6556 89
all 6557
imp 6558 89
= 6555 5
imp 6560 89
all 6561
imp 6562 89
imp 123 6563
imp 6559 6564
all 6565
spec 140 1690 2048
spec 6566 1688 6567
spec 6554 127 6568
= 4676 282
imp 6570 89
all 6571
imp 6572 89
= 4681 599
imp 6574 89
all 6575
imp 6576 89
= 6515 3259
imp 6578 89
all 6579
imp 6580 89
imp 123 6581
imp 6577 6582
= 6102 606
imp 6584 89
all 6585
imp 6586 89
+ 5641 1
= 6588 3997
imp 6589 89
all 6590
imp 6591 89
imp 123 6592
imp 6587 6593
all 6594
= 6157 127
imp 6596 89
all 6597
imp 6598 89
+ 5814 1
= 6600 163
imp 6601 89
all 6602
imp 6603 89
imp 123 6604
imp 6599 6605
all 6606
all 6607
spec 172 142 2048
spec 6608 142 6609
spec 6595 1 6610
spec 6583 5 6611
spec 107 142 2048
mp 6573 6612 6613
imp 375 367
spec 221 5 2048
spec 6615 1 6616
mp 215 6617 2048
mp 219 6614 6618
mp 6542 6569 6619
= 1688 127
= 3250 1
imp 6622 6552
spec 125 1688 2048
spec 6623 127 6624
mp 6621 6625 2048
mp 6538 6620 6626
mp 6506 6534 6627
mp 6358 6502 6628
mp 6352 2048 6629
intro 6630
= 2651 142
imp 6632 89
all 6633
imp 6634 89
spec 6633 1 2048
= 3978 6353
+ 1 3259
= 6638 4807
= 3259 142
imp 6639 6640
+ 1 5641
= 6642 13
= 5641 5
imp 6643 6644
all 6645
spec 46 1657 2048
spec 6646 127 6647
spec 6641 142 6648
= 5135 1
+ 3250 1657
+ 6543 3259
= 6652 1
* 282 25
* 599 150
= 6655 1
= 6655 2651
refl 6654
law 6658
subst 6657 25 5 2048 6659
subst 6656 1655 6353 2048 6660
= 1 6655
* 599 128
+ 6543 2651
= 6663 6664
* 606 8
+ 3997 2687
= 6666 6667
all 6668
spec 74 282 2048
spec 6669 17 6670
spec 6665 1 6671
subst 6662 6654 6651 6672 6659
subst 6653 6654 6353 6661 6673
= 5135 6638
= 1 6543
refl 3250
law 6677
subst 6676 3250 142 2048 6678
refl 3978
law 6680
subst 6675 142 3250 6679 6681
subst 6650 6651 6353 6674 6682
mp 6637 6649 6683
mp 6349 6636 6684
intro 6685
mp 6635 2048 6686
intro 6687
gen 6688
mp 122 2048 6689
intro 6690
dne 6691
mp 6352 2048 6692
intro 6693
mp 215 6631 6694
intro 6695
dne 6696
mp 6352 2048 6697
intro 6698
gen 6699
mp 6348 2048 6700
intro 6701
dne 6702
mp 2075 2048 6703
intro 6704
gen 6705
mp 344 2048 6706
intro 6707
dne 6708
intro 6709
intro 6710
gen 6711
gen 6712
gen 6713
mp 1637 6344 6714
intro 6715
mp 1612 2048 2048
intro 6717
intro 6718
mp 1614 2048 6719
intro 6720
dne 6721
mp 371 2048 2048
intro 6723
intro 6724
mp 1611 6722 6725
intro 6726
dne 6727
mp 371 2048 6728
mp 1614 2048 5182
intro 6730
dne 6731
mp 503 2048 6732
imp 584 503
imp 455 6734
all 6735
imp 6736 89
imp 2927 6737
imp 6738 89
imp 6739 89
imp 3048 6740
mp 6739 2048 2048
intro 6742
intro 6743
mp 6741 2048 6744
intro 6745
dne 6746
mp 6736 2048 2048
intro 6748
intro 6749
mp 6738 6747 6750
intro 6751
dne 6752
spec 6735 1 6753
mp 584 6754 2048
mp 503 6755 2048
intro 6756
intro 6757
gen 6758
mp 1618 6733 6759
intro 6760
mp 1621 6729 6761
intro 6762
intro 6763
gen 6764
gen 6765
gen 6766
mp 1628 6716 6767
intro 6768
imp 1583 89
all 6770
imp 6771 89
imp 4205 89
all 6773
imp 6774 89
spec 6773 1 2048
imp 1757 4205
imp 1798 4236
all 6778
imp 4331 4262
all 6780
all 6781
spec 1587 127 2048
spec 6782 17 6783
spec 6779 5 6784
spec 6777 1 6785
mp 1559 6786 2048
mp 1583 6776 6787
intro 6788
mp 6775 2048 6789
intro 6790
gen 6791
mp 1561 2048 6792
intro 6793
dne 6794
mp 6772 2048 6795
intro 6796
gen 6797
mp 1564 4921 6798
intro 6799
dne 6800
mp 1604 2048 6801
intro 6802
= 5 5
imp 206 6804
+ 59 17
= 6806 17
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 201 6811
imp 6812 89
imp 332 6813
imp 6814 89
imp 6805 6815
imp 6816 89
spec 1602 5 2048
intro 3365
mp 6805 2048 6819
mp 6814 6820 4988
intro 6821
mp 6817 6818 6822
intro 6823
mp 1604 2048 6824
intro 6825
mp 207 6803 6826
intro 6827
dne 6828
gen 6829
gen 6830
mp 1606 6769 6831
intro 6832
mp 1571 2048 5025
mp 510 2048 5016
spec 1574 5 2048
mp 1558 2048 4346
intro 6837
dne 6838
mp 1556 6836 6839
intro 6840
mp 1576 6835 6841
intro 6842
intro 6843
mp 1580 6834 6844
intro 6845
intro 6846
gen 6847
gen 6848
gen 6849
gen 6850
mp 1588 6833 6851
intro 6852
spec 425 1 2048
mp 332 6854 2048
imp 4112 89
all 6856
imp 6857 89
imp 4125 89
all 6859
imp 6860 89
subst 1487 5 208 2048 3365
= 7 183
imp 6863 89
all 6864
imp 6865 89
+ 4714 5
= 6867 142
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6866 6872
imp 6873 89
imp 6874 89
all 6875
spec 403 1 2048
spec 402 17 6877
+ 4725 1
= 6879 282
imp 6880 89
imp 3740 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
= 7 650
imp 6890 89
all 6891
imp 6892 89
+ 655 1
= 6894 599
imp 6895 89
imp 6893 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
spec 6902 1 2048
imp 673 6869
imp 6906 89
spec 6884 5 2048
mp 673 2048 2048
mp 6868 6909 2048
intro 6910
mp 6907 6908 6911
intro 6912
mp 6886 6905 6913
intro 6914
mp 6904 2048 6915
intro 6916
gen 6917
mp 6870 2048 6918
intro 6919
dne 6920
intro 6921
mp 6871 2048 2048
intro 6923
intro 6924
mp 6873 2048 6925
intro 6926
dne 6927
mp 6871 6922 6928
intro 6929
mp 6866 2048 2048
intro 6931
intro 6932
mp 6873 2048 6933
intro 6934
dne 6935
mp 6866 6930 6936
intro 6937
mp 6874 6938 2048
mp 6889 2048 6939
intro 6940
gen 6941
mp 6876 6878 6942
intro 6943
dne 6944
subst 6861 208 5 6862 6945
mp 6858 2048 6946
intro 6947
gen 6948
mp 211 6855 6949
intro 6950
dne 6951
intro 6952
gen 6953
gen 6954
mp 1568 6853 6955
intro 6956
mp 102 2048 3372
spec 92 1 2048
mp 92 2048 6959
intro 2048
intro 6961
gen 6962
mp 1547 6960 6963
intro 6964
mp 1550 6958 6965
intro 6966
gen 6967
mp 1554 6957 6968
intro 6969
spec 229 1 2048
spec 228 0 6971
mp 1542 6972 2048
mp 112 6973 4915
intro 6974
gen 6975
mp 1544 6970 6976
intro 6977
spec 1535 1 2048
mp 1534 6979 2048
mp 937 2404 6980
intro 6981
intro 6982
gen 6983
mp 1539 6978 6984
intro 6985
spec 1529 1 2048
spec 1528 51 6987
mp 1534 6988 2048
mp 97 6989 3068
intro 6990
gen 6991
mp 1536 6986 6992
intro 6993
imp 367 1800
imp 136 6995
spec 229 5 2048
spec 6996 1 6997
imp 207 136
imp 931 6999
spec 1318 5 2048
spec 7000 1 7001
mp 927 7002 2048
mp 207 7003 2048
mp 123 6998 7004
spec 1318 1 2048
spec 1317 5 7006
mp 371 7007 2048
mp 1311 7008 2048
mp 219 7005 7009
mp 119 2048 7010
intro 7011
subst 119 0 5 3366 2048
intro 7013
= 48 17
imp 7015 89
all 7016
imp 7017 89
spec 1308 5 2048
subst 503 1 0 2048 2048
mp 7018 7019 7020
mp 1310 7014 7021
subst 1283 1 5 7022 2401
mp 119 2048 7023
intro 7024
mp 207 7012 7025
intro 7026
dne 7027
mp 119 2048 7028
intro 7029
subst 1800 0 1 4984 2048
intro 7031
spec 1308 1 2048
subst 371 5 0 2048 2048
mp 1307 7033 7034
mp 206 7032 7035
mp 119 2048 7036
intro 7037
mp 1311 7030 7038
intro 7039
dne 7040
intro 7041
intro 7042
gen 7043
gen 7044
mp 1530 6994 7045
intro 7046
spec 1519 1 2048
mp 1282 7048 2048
imp 584 89
imp 455 7050
imp 1289 7051
spec 7052 1 2048
mp 1289 7053 2048
imp 931 927
imp 2927 7055
spec 935 1 2048
spec 934 5 7057
spec 7056 127 7058
mp 371 7059 2048
mp 3048 7060 2048
mp 584 7054 7061
spec 7056 17 7058
mp 371 7063 2048
mp 2927 7064 2048
mp 503 7062 7065
intro 7066
mp 1514 2048 6725
intro 7068
dne 7069
mp 371 7067 7070
intro 7071
mp 1289 2048 2048
intro 7073
intro 7074
mp 1514 2048 7075
intro 7076
dne 7077
mp 1289 7072 7078
intro 7079
mp 1515 7080 2048
mp 89 2048 7081
intro 7082
gen 7083
mp 1517 7049 7084
intro 7085
dne 7086
intro 7087
dne 7088
intro 7089
intro 7090
gen 7091
intro 7092
gen 7093
gen 7094
mp 1526 7047 7095
intro 7096
imp 466 1519
all 7098
all 7099
= 7 6
imp 7101 89
all 7102
imp 7103 89
imp 6866 1519
spec 7099 208 2048
spec 7105 1 7106
spec 107 208 2048
mp 7104 7107 7108
gen 7109
intro 7110
all 7105
imp 7099 7112
all 7113
= 7 0
imp 7115 89
all 7116
imp 7117 89
imp 7118 1519
all 7119
ind 7099
spec 196 1 2048
imp 112 201
imp 266 7123
spec 3759 0 3760
spec 7124 1 7125
mp 7118 7126 2048
mp 112 7127 4915
mp 195 7122 7128
intro 7129
dne 7130
intro 7131
gen 7132
mp 7120 7121 7133
spec 1330 1 2048
imp 2389 1281
imp 332 7136
spec 225 51 2048
spec 7137 1 7138
mp 332 7139 4920
refl 51
law 7141
subst 937 51 1 2048 7142
mp 937 2048 7143
intro 7144
mp 2389 7140 7145
mp 1281 7135 7146
mp 1290 7147 2048
imp 1289 1483
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 510 1519
spec 7154 1 2048
mp 466 7155 2048
mp 1281 2392 2048
mp 2388 7157 2402
intro 7158
mp 1282 7156 7159
imp 1289 7050
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
spec 7163 1 2048
mp 503 7073 7065
intro 7167
mp 7150 7166 7168
intro 7169
intro 7170
mp 371 7171 7070
intro 7172
mp 1289 7173 7078
intro 7174
mp 1515 7175 2048
mp 7165 2048 7176
intro 7177
gen 7178
mp 1517 7160 7179
intro 7180
dne 7181
intro 7182
mp 466 2048 2048
intro 7184
intro 7185
mp 1321 2048 7186
intro 7187
dne 7188
mp 466 7183 7189
intro 7190
mp 1321 2048 2395
intro 7192
dne 7193
mp 1281 7191 7194
intro 7195
mp 1322 2048 2048
intro 7197
intro 7198
mp 1324 2048 7199
intro 7200
dne 7201
mp 1322 7196 7202
intro 7203
mp 1324 2048 6725
intro 7205
dne 7206
mp 371 7204 7207
intro 7208
mp 1325 7209 2048
mp 7153 2048 7210
intro 7211
gen 7212
mp 1327 7148 7213
intro 7214
dne 7215
mp 1518 2048 7216
intro 7217
imp 92 89
imp 1289 7219
imp 7220 89
spec 1516 1 2048
mp 92 7073 6959
intro 7223
mp 7221 7222 7224
intro 7225
mp 1518 2048 7226
intro 7227
mp 1290 7218 7228
intro 7229
dne 7230
mp 1518 2048 7231
intro 7232
* 246 1
= 7234 5
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 1513 7239
imp 7240 89
spec 1516 246 2048
mp 1513 2048 2048
spec 102 246 2048
subst 7238 0 1 4984 7244
mp 7238 7243 7245
intro 7246
mp 7241 7242 7247
intro 7248
mp 1518 2048 7249
intro 7250
mp 207 7233 7251
intro 7252
dne 7253
intro 7254
intro 7255
imp 1752 1519
spec 7257 1 2048
imp 136 201
imp 827 7259
spec 3759 5 3760
spec 7260 17 7261
mp 466 7262 2048
= 752 6
imp 7264 89
all 7265
imp 7266 89
imp 7267 136
spec 355 5 2048
spec 7268 17 7269
mp 673 7270 2048
mp 462 7263 7271
mp 510 7258 7272
intro 7273
gen 7274
mp 7099 7256 7275
intro 7276
gen 7277
intro 7278
gen 7279
mp 7114 7134 7280
mp 7100 7111 7281
mp 1520 7097 7282
intro 7283
= 8 51
imp 7285 89
all 7286
imp 7287 89
imp 1506 89
imp 7288 7289
imp 1281 7290
all 7291
s 246
+ 7293 1
* 246 246
= 7294 7295
imp 7296 89
all 7297
imp 7298 89
= 7294 1352
imp 7300 89
all 7301
imp 7302 89
imp 219 7289
imp 1281 7304
all 7305
imp 7306 1513
imp 7303 7307
imp 1502 7308
spec 1497 246 2048
spec 7309 51 7310
+ 246 0
= 7312 246
spec 1500 0 2048
= 7312 1
+ 51 51
= 1 7316
= 7316 1
+ 51 0
s 7319
= 7320 208
add0 51
law 7322
refl 7320
law 7324
subst 7321 7319 51 7323 7325
addS 51 0
law 7327
subst 7318 7320 246 7326 7328
refl 7316
law 7330
subst 7317 7316 246 7329 7331
refl 246
law 7333
subst 1507 246 7316 7332 7334
+ 7316 0
add0 7316
law 7337
+ 1 0
= 7312 7339
refl 7312
law 7341
subst 7340 246 7316 7332 7342
subst 7315 7336 7316 7338 7343
subst 7315 7316 246 7335 7344
mp 7313 7314 7345
intro 7346
mp 1502 7311 7347
+ 7293 51
= 7349 7295
spec 7297 51 2048
= 7349 1
+ 51 7316
+ 51 7353
= 1 7295
= 7295 1
* 7316 7316
= 7357 1
+ 7316 7316
+ 7316 1
+ 51 319
= 7360 7361
+ 51 5
+ 7363 1
+ 51 8
= 7364 7365
all 7366
spec 23 51 2048
spec 7367 51 7368
spec 7362 7316 7369
* 51 7316
+ 7371 7371
= 7372 1
+ 7316 7371
= 7374 7360
= 7371 1
+ 1338 1338
= 7377 1
+ 51 1338
= 7379 319
spec 56 51 2048
refl 7379
law 7382
subst 7380 1338 51 7381 7383
+ 1 1338
= 7377 7385
refl 7377
law 7387
subst 7386 1338 51 7381 7388
subst 7378 7379 7316 7384 7389
* 51 319
+ 1338 55
= 7391 7392
* 51 8
+ 248 55
= 7394 7395
all 7396
spec 74 51 2048
spec 7397 51 7398
spec 7393 51 7399
subst 7376 7377 7316 7390 7400
refl 7374
law 7402
subst 7375 7371 7316 7401 7403
+ 1 7371
= 7372 7405
refl 7372
law 7407
subst 7406 7371 7316 7401 7408
subst 7373 7374 7359 7404 7409
* 7316 1
+ 55 55
= 7411 7412
* 7363 1
+ 55 59
= 7414 7415
all 7416
spec 80 51 2048
spec 7417 51 7418
spec 7413 7316 7419
subst 7358 7372 7359 7410 7420
subst 7358 7359 7354 7370 7421
* 7316 246
= 7423 7411
refl 7423
law 7425
subst 7424 246 7316 7332 7426
* 1 246
= 7295 7428
refl 7295
law 7430
subst 7429 246 7316 7332 7431
subst 7356 7423 7357 7427 7432
subst 7356 7357 7354 7422 7433
subst 7355 7295 7354 7434 7431
+ 7353 51
= 7436 1
+ 7316 51
+ 51 7438
= 7439 319
spec 7362 51 7369
refl 7439
law 7442
subst 7440 7438 7353 7441 7443
+ 7353 1
+ 51 7360
= 7445 7446
spec 7367 7316 7368
spec 7447 51 7448
subst 7437 7439 7354 7444 7449
+ 1 51
= 7349 7451
= 7293 1
s 7316
= 1 7438
= 7438 1
s 7336
= 7457 208
refl 7457
law 7459
subst 7458 7336 7316 7338 7460
addS 7316 0
law 7462
subst 7456 7457 7454 7461 7463
refl 7438
law 7465
subst 7455 7438 7454 7464 7466
= 7293 208
refl 7293
law 7469
subst 7468 246 7316 7332 7470
subst 7453 7454 7438 7467 7471
subst 7453 7438 7353 7441 7472
refl 7349
law 7474
subst 7452 7293 7353 7473 7475
subst 7352 7436 7354 7450 7476
subst 7352 7354 7295 7435 7477
mp 7350 7351 7478
intro 7479
mp 7299 7348 7480
= 247 51
imp 7482 89
all 7483
imp 7484 89
spec 196 51 2048
imp 123 1281
imp 1411 7487
all 7488
spec 140 246 2048
spec 7489 1 7490
spec 7488 51 7491
mp 1281 7492 2048
mp 7288 7493 2048
mp 7485 7486 7494
intro 7495
intro 7496
intro 7497
gen 7498
mp 7292 7481 7499
mp 1513 7284 7500
intro 7501
= 1358 142
imp 7503 89
all 7504
imp 7505 89
= 649 1352
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7506 7511
imp 7512 89
imp 7513 123
all 7514
imp 7515 1483
imp 1281 7516
all 7517
imp 7518 89
imp 1411 7519
imp 7520 89
imp 1493 7521
imp 7521 1493
imp 7523 89
imp 7522 7524
spec 1481 5 2048
mp 7523 2048 2048
intro 7527
intro 7528
mp 7525 7526 7529
intro 7530
dne 7531
mp 1411 2048 2048
imp 367 7050
imp 1281 7534
spec 7535 1 2048
mp 1281 7536 2048
imp 3756 89
imp 7538 367
spec 1348 5 2048
spec 7539 1 7540
imp 7513 89
all 7542
spec 1399 17 2048
= 649 142
imp 7545 89
all 7546
imp 7547 89
spec 196 127 2048
* 386 386
+ 7550 1
= 7551 142
imp 7552 89
all 7553
imp 7554 89
= 649 7550
imp 7556 89
all 7557
imp 7558 89
* 648 648
= 2095 7560
imp 7561 89
all 7562
imp 7563 89
+ 7560 1
= 7565 5
imp 7566 89
all 7567
imp 7568 89
imp 7569 4877
imp 7564 7570
= 2127 17
imp 7572 89
all 7573
imp 7574 89
= 2127 5
imp 7576 89
all 7577
imp 7578 89
imp 123 7579
imp 7575 7580
all 7581
* 183 183
spec 140 386 2048
spec 7582 7583 7584
spec 7571 127 7585
mp 7559 7586 2048
= 7551 427
imp 7588 89
all 7589
imp 7590 89
= 7565 1447
imp 7592 89
all 7593
imp 7594 89
= 1448 5
imp 7596 89
all 7597
imp 7598 89
imp 7599 7569
imp 7595 7600
* 650 650
+ 7602 1
= 7603 17
imp 7604 89
all 7605
imp 7606 89
= 7603 5
imp 7608 89
all 7609
imp 7610 89
imp 123 7611
imp 7607 7612
all 7613
* 1 1
spec 140 7583 2048
spec 7614 7615 7616
spec 7601 127 7617
= 649 17
imp 7619 89
all 7620
imp 7621 89
= 7565 69
imp 7623 89
all 7624
imp 7625 89
imp 4631 7626
imp 7622 7627
= 2095 127
imp 7629 89
all 7630
imp 7631 89
* 650 17
+ 7633 1
= 7634 163
imp 7635 89
all 7636
imp 7637 89
imp 123 7638
imp 7632 7639
all 7640
= 2127 127
imp 7642 89
all 7643
imp 7644 89
* 876 17
+ 7646 1
= 7647 163
imp 7648 89
all 7649
imp 7650 89
imp 123 7651
imp 7645 7652
all 7653
all 7654
spec 172 183 2048
spec 7655 1 7656
spec 7641 183 7657
spec 7628 1 7658
imp 136 4631
imp 1420 7660
= 2095 17
imp 7662 89
all 7663
imp 7664 89
imp 123 4877
imp 7665 7666
all 7667
spec 140 183 2048
spec 7668 5 7669
spec 7661 1 7670
mp 3752 7671 2048
= 1358 282
imp 7673 89
all 7674
imp 7675 89
= 2095 1352
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7676 7681
imp 7682 89
imp 7683 136
spec 7684 1 2048
mp 7513 7685 2048
mp 123 7672 7686
mp 3756 7659 7687
mp 3756 7688 7687
mp 7591 7618 7689
mp 7506 2048 2048
intro 7691
intro 7692
mp 7512 2048 7693
intro 7694
dne 7695
mp 7506 7690 7696
mp 7555 7587 7697
mp 7548 7549 7698
mp 89 2048 7699
intro 7700
gen 7701
mp 7543 7544 7702
intro 7703
dne 7704
intro 7705
mp 1346 7541 7706
mp 219 7537 7707
mp 503 7708 2048
intro 7709
intro 7710
intro 7711
gen 7712
mp 7518 7533 7713
intro 7714
mp 7521 7532 7715
intro 7716
intro 7717
intro 7718
gen 7719
gen 7720
mp 1498 7502 7721
intro 7722
mp 1281 2048 2398
imp 1463 89
all 7725
spec 1399 5 2048
imp 3756 1290
imp 1988 7728
imp 931 7729
spec 1415 5 2048
spec 7730 17 7731
mp 2927 7732 2048
mp 1411 7733 2048
imp 201 3756
imp 4698 7735
imp 123 4631
imp 7622 7737
all 7738
spec 140 6 2048
spec 7739 208 7740
spec 7736 17 7741
imp 136 7267
spec 190 5 2048
spec 7743 1 7744
imp 7513 136
spec 7746 1 2048
mp 1463 7747 2048
mp 123 7745 7748
mp 188 7742 7749
imp 7513 1752
spec 1445 17 2048
mp 1988 2048 2048
intro 7753
intro 7754
mp 1993 2048 7755
intro 7756
dne 7757
mp 1988 7752 7758
spec 7751 1 7759
mp 1463 7760 2048
mp 510 7750 7761
mp 827 7734 7762
mp 1994 7763 2048
mp 89 2048 7764
intro 7765
gen 7766
mp 7726 7727 7767
intro 7768
dne 7769
intro 7770
intro 7771
intro 7772
gen 7773
mp 1473 7724 7774
intro 7775
intro 7776
mp 1477 2048 7777
mp 1281 7135 2048
mp 1290 7779 2048
imp 7683 123
all 7781
imp 7782 7050
imp 1281 7783
spec 7784 1 2048
spec 1314 1 2048
spec 1313 17 7786
= 64 17
spec 501 5 2048
= 2912 1
subst 7790 59 17 2048 2838
mp 7788 7789 7791
intro 7792
mp 503 7787 7793
= 319 246
imp 7795 89
all 7796
imp 7797 89
imp 1281 332
imp 7798 7799
spec 4636 246 4637
spec 7800 17 7801
spec 117 51 2048
mp 7798 7802 7803
mp 1988 7804 2048
mp 580 5002 7805
mp 3769 7806 5021
intro 7807
mp 1888 7794 7808
mp 206 7809 4917
intro 7810
mp 3776 4916 7811
mp 332 7139 7812
imp 3756 1801
spec 204 5 2048
spec 7814 17 7815
mp 827 7816 2048
spec 53 5 2048
subst 3679 51 1 2402 7818
subst 2831 59 5 7819 2837
subst 1800 59 17 2048 7820
mp 1838 7817 7821
intro 7822
mp 937 7823 7143
intro 7824
mp 2389 7813 7825
mp 1281 7785 7826
= 1448 142
imp 7828 89
all 7829
imp 7830 89
* 127 127
+ 7832 1
= 7833 282
imp 7834 89
all 7835
imp 7836 89
imp 7837 7684
= 1448 599
imp 7839 89
all 7840
imp 7841 89
= 1358 599
imp 7843 89
all 7844
imp 7845 89
= 2127 1352
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7846 7851
imp 7852 89
imp 7853 123
imp 7842 7854
all 7855
spec 1467 127 2048
spec 7856 5 7857
spec 7838 1 7858
all 1755
imp 7860 89
= 1448 436
imp 7862 89
all 7863
imp 7864 89
= 7833 1784
imp 7866 89
all 7867
imp 7868 89
= 4310 5
imp 7870 89
all 7871
imp 7872 89
= 7833 5
imp 7874 89
all 7875
imp 7876 89
imp 7873 7877
imp 7869 7878
* 142 142
+ 7880 1
= 7881 17
imp 7882 89
all 7883
imp 7884 89
= 7881 5
imp 7886 89
all 7887
imp 7888 89
imp 123 7889
imp 7885 7890
all 7891
spec 140 427 2048
spec 7892 69 7893
spec 7879 127 7894
= 128 142
imp 7896 89
all 7897
imp 7898 89
= 7833 1688
imp 7900 89
all 7901
imp 7902 89
imp 136 7903
imp 7899 7904
= 143 282
imp 7906 89
all 7907
imp 7908 89
= 162 1655
imp 7910 89
all 7911
imp 7912 89
imp 123 7913
imp 7909 7914
all 7915
= 4213 163
imp 7917 89
all 7918
imp 7919 89
imp 123 7920
imp 4680 7921
all 7922
all 7923
spec 172 5 2048
spec 7924 17 7925
spec 7916 5 7926
spec 7905 5 7927
imp 132 89
imp 722 89
imp 7930 451
spec 221 17 2048
spec 7931 5 7932
mp 7929 7933 2048
mp 462 7928 7934
mp 3621 7935 3647
mp 7865 7895 7936
= 69 127
imp 4362 7873
spec 125 69 2048
spec 7939 127 7940
mp 7938 7941 2048
mp 7861 7937 7942
mp 7831 7859 7943
mp 7513 7944 2048
intro 7945
gen 7946
mp 7515 7827 7947
mp 503 7948 7793
mp 89 2048 7949
intro 7950
all 7746
spec 7784 5 2048
mp 1411 7953 2048
= 7833 142
imp 7955 89
all 7956
imp 7957 89
= 7881 282
imp 7959 89
all 7960
imp 7961 89
imp 7683 722
imp 7962 7963
spec 7856 17 7857
spec 7964 1 7965
= 7833 436
imp 7967 89
all 7968
imp 7969 89
= 7881 1784
imp 7971 89
all 7972
imp 7973 89
imp 7873 7889
imp 7974 7975
* 282 282
+ 7977 1
= 7978 17
imp 7979 89
all 7980
imp 7981 89
= 7978 5
imp 7983 89
all 7984
imp 7985 89
imp 123 7986
imp 7982 7987
all 7988
spec 140 1447 2048
spec 7989 69 7990
spec 7976 127 7991
= 143 142
imp 7993 89
all 7994
imp 7995 89
= 7881 1688
imp 7997 89
all 7998
imp 7999 89
imp 722 8000
imp 7996 8001
= 4213 1655
imp 8003 89
all 8004
imp 8005 89
imp 123 8006
imp 6573 8007
all 8008
= 4681 127
imp 8010 89
all 8011
imp 8012 89
= 6515 163
imp 8014 89
all 8015
imp 8016 89
imp 123 8017
imp 8013 8018
all 8019
all 8020
spec 172 17 2048
spec 8021 17 8022
spec 8009 17 8023
spec 8002 5 8024
spec 107 17 2048
mp 3625 8025 8026
mp 132 8027 2048
mp 7970 7992 8028
mp 7861 8029 7942
mp 7958 7966 8030
mp 7513 8031 2048
intro 8032
gen 8033
mp 7952 7954 8034
mp 2927 8035 2048
mp 89 2048 8036
intro 8037
mp 215 7951 8038
intro 8039
dne 8040
mp 89 2048 8041
intro 8042
gen 8043
mp 370 2048 8044
intro 8045
dne 8046
intro 8047
mp 466 8048 7189
intro 8049
mp 1281 8050 7194
intro 8051
mp 1322 8052 7202
intro 8053
mp 371 8054 7207
intro 8055
mp 1325 8056 2048
mp 89 2048 8057
intro 8058
gen 8059
mp 1327 7780 8060
intro 8061
dne 8062
intro 8063
dne 8064
intro 8065
mp 1473 2048 2048
intro 8067
intro 8068
mp 1475 2048 8069
intro 8070
dne 8071
mp 1473 8066 8072
intro 8073
mp 1475 2048 2395
intro 8075
dne 8076
mp 1281 8074 8077
intro 8078
mp 1476 8079 2048
intro 8080
mp 1478 7778 8081
intro 8082
gen 8083
mp 1482 7723 8084
intro 8085
spec 1348 1 2048
spec 1347 5 8087
= 752 127
imp 8089 89
all 8090
imp 8091 89
spec 196 17 2048
+ 1352 1
= 8094 127
imp 8095 89
all 8096
imp 8097 89
= 649 7583
imp 8099 89
all 8100
imp 8101 89
+ 7583 1
= 8103 5
imp 8104 89
all 8105
imp 8106 89
imp 8107 4631
imp 8102 8108
* 208 208
spec 7668 8110 7669
spec 8109 17 8111
mp 1460 2048 2048
intro 8113
intro 8114
mp 1462 2048 8115
intro 8116
dne 8117
mp 1460 8112 8118
= 8094 1447
imp 8120 89
all 8121
imp 8122 89
= 8103 7832
imp 8124 89
all 8125
imp 8126 89
imp 7877 8107
imp 8127 8128
= 7551 17
imp 8130 89
all 8131
imp 8132 89
= 7551 5
imp 8134 89
all 8135
imp 8136 89
imp 123 8137
imp 8133 8138
all 8139
spec 140 8110 2048
spec 8140 427 8141
spec 8129 17 8142
= 8103 163
imp 8144 89
all 8145
imp 8146 89
imp 201 8147
imp 827 8148
= 752 142
imp 8150 89
all 8151
imp 8152 89
* 386 17
+ 8154 1
= 8155 1688
imp 8156 89
all 8157
imp 8158 89
imp 123 8159
imp 8153 8160
all 8161
* 648 17
+ 8163 1
= 8164 163
imp 8165 89
all 8166
imp 8167 89
imp 123 8168
imp 1420 8169
all 8170
all 8171
spec 172 208 2048
spec 8172 5 8173
spec 8162 208 8174
spec 8149 5 8175
mp 466 8176 2048
mp 466 8177 2048
mp 8123 8143 8178
mp 1452 8179 2048
mp 8098 8119 8180
mp 8092 8093 8181
intro 8182
mp 1320 8088 8183
intro 8184
intro 8185
gen 8186
gen 8187
gen 8188
mp 1468 8086 8189
intro 8190
imp 1463 510
imp 1988 8192
spec 1442 5 2048
spec 8193 1 8194
mp 1411 8195 2048
mp 1377 8196 2048
intro 8197
gen 8198
intro 8199
gen 8200
mp 1446 8191 8201
intro 8202
imp 375 510
spec 646 5 2048
spec 8204 1 8205
= 184 17
imp 8207 89
all 8208
imp 8209 89
spec 196 5 2048
= 1448 17
imp 8212 89
all 8213
imp 8214 89
= 184 1447
imp 8216 89
all 8217
imp 8218 89
= 752 7832
imp 8220 89
all 8221
imp 8222 89
imp 7877 3756
imp 8223 8224
spec 7739 427 7740
spec 8225 5 8226
spec 1438 5 2048
mp 1411 8228 2048
mp 8219 8227 8229
= 1448 427
imp 8231 89
all 8232
imp 8233 89
= 7833 1447
imp 8235 89
all 8236
imp 8237 89
imp 7599 7877
imp 8238 8239
spec 7892 7615 7893
spec 8240 5 8241
= 7833 69
imp 8243 89
all 8244
imp 8245 89
imp 136 8246
imp 132 8247
spec 7924 1 7925
spec 170 5 8249
spec 8248 1 8250
mp 123 8251 2048
mp 123 8252 2048
mp 8234 8242 8253
mp 1370 2048 2048
intro 8255
intro 8256
mp 1376 2048 8257
intro 8258
dne 8259
mp 1370 8254 8260
mp 8215 8230 8261
mp 8210 8211 8262
intro 8263
mp 215 8206 8264
intro 8265
intro 8266
gen 8267
gen 8268
mp 1443 8203 8269
intro 8270
+ 249 1
= 8272 427
imp 8273 89
all 8274
imp 8275 89
= 7 249
imp 8277 89
all 8278
imp 8279 89
* 51 17
s 8281
= 184 8282
imp 8283 89
all 8284
imp 8285 89
+ 8282 1
= 8287 5
imp 8288 89
all 8289
imp 8290 89
imp 8291 201
imp 8286 8292
s 55
spec 3759 8294 3760
spec 8293 7615 8295
= 208 8294
= 6 1
imp 8298 201
spec 125 208 2048
spec 8299 8294 8300
= 1 249
= 249 1
spec 15 1 2048
spec 14 51 8304
+ 5 51
= 1 8306
= 8306 1
s 7339
s 5404
= 8310 208
add0 1
law 8312
refl 8309
law 8314
subst 8311 7339 1 8313 8315
addS 1 0
law 8317
subst 8308 8309 208 8316 8318
refl 7451
law 8320
subst 8307 7451 208 8319 8321
= 249 208
spec 56 1 2048
refl 8294
law 8325
subst 8323 55 1 8324 8326
subst 8303 208 7451 8322 8327
subst 8303 7451 319 8305 8328
subst 8302 8294 319 8329 8326
subst 8298 7451 319 8305 8322
subst 8298 319 8294 8330 8331
mp 8297 8301 8332
mp 8280 8296 8333
= 8287 1447
imp 8335 89
all 8336
imp 8337 89
imp 7599 8291
imp 8338 8339
* 51 127
s 8341
+ 8342 1
= 8343 17
imp 8344 89
all 8345
imp 8346 89
= 8343 5
imp 8348 89
all 8349
imp 8350 89
imp 123 8351
imp 8347 8352
all 8353
spec 140 8294 2048
spec 8354 7615 8355
spec 8340 7615 8356
= 8287 69
imp 8358 89
all 8359
imp 8360 89
imp 123 8361
imp 328 8362
imp 1411 8363
= 8287 163
imp 8365 89
all 8366
imp 8367 89
imp 123 8368
imp 328 8369
imp 1988 8370
all 8371
all 8372
spec 1432 51 2048
spec 8373 1 8374
spec 8372 1 8375
spec 8364 1 8376
mp 1281 8377 2048
spec 7800 1 7801
mp 7798 8379 7803
mp 1281 8380 2048
mp 332 8378 8381
spec 107 1 2048
mp 107 8382 8383
mp 8276 8357 8384
= 7615 7615
= 427 1
imp 8387 7599
spec 125 7615 2048
spec 8388 7615 8389
refl 7615
law 8391
mp 8386 8390 8392
mp 1362 8385 8393
mp 8276 8334 8394
intro 8395
gen 8396
mp 1439 8271 8397
intro 8398
= 1422 8163
imp 8400 89
all 8401
imp 8402 89
* 650 127
= 1150 8404
imp 8405 89
all 8406
imp 8407 89
+ 8404 1
= 8409 5
imp 8410 89
all 8411
imp 8412 89
= 1150 5
imp 8414 89
all 8415
imp 8416 89
imp 8413 8417
imp 8408 8418
* 599 142
s 8420
+ 8421 1
= 8422 17
imp 8423 89
all 8424
imp 8425 89
= 8422 5
imp 8427 89
all 8428
imp 8429 89
imp 123 8430
imp 8426 8431
all 8432
s 163
spec 140 8434 2048
spec 8433 4725 8435
spec 8419 70 8436
+ 161 51
+ 8438 1
= 8439 8163
imp 8440 89
all 8441
imp 8442 89
= 1422 8438
imp 8444 89
all 8445
imp 8446 89
+ 1148 51
= 1150 8448
imp 8449 89
all 8450
imp 8451 89
+ 8448 1
= 8453 5
imp 8454 89
all 8455
imp 8456 89
imp 8457 8417
imp 8452 8458
+ 163 51
spec 8433 8460 8435
spec 8459 4725 8461
= 8434 8460
= 1421 1
imp 8464 8417
spec 125 8434 2048
spec 8465 8460 8466
+ 51 3141
= 1 8438
= 8438 1
+ 3141 51
+ 1920 1
+ 1 1920
= 8472 8473
spec 15 3141 2048
spec 8474 51 8475
= 8438 7451
refl 8460
law 8478
subst 8477 163 3141 3446 8479
subst 8470 8471 8468 8476 8480
subst 8469 8460 8468 8481 8479
s 3141
+ 1920 51
= 1 8484
= 8484 1
+ 3141 0
s 8487
+ 1920 0
s 8489
= 8490 208
add0 3141
law 8492
refl 8488
law 8494
subst 8491 8487 3141 8493 8495
addS 3141 0
law 8497
subst 8486 8488 8483 8496 8498
refl 8471
law 8500
subst 8485 8471 8483 8499 8501
= 1421 208
refl 8434
law 8504
subst 8503 163 3141 3446 8505
subst 8464 8483 8471 8502 8506
subst 8464 8471 8468 8476 8507
subst 8464 8468 8460 8482 8508
mp 8463 8467 8509
mp 8447 8462 8510
+ 161 17
+ 8512 1
= 8513 8163
imp 8514 89
all 8515
imp 8516 89
= 8439 8512
imp 8518 89
all 8519
imp 8520 89
+ 1148 127
= 8453 8522
imp 8523 89
all 8524
imp 8525 89
+ 8522 1
= 8527 5
imp 8528 89
all 8529
imp 8530 89
imp 8531 8457
imp 8526 8532
+ 8420 51
+ 8534 1
= 8535 17
imp 8536 89
all 8537
imp 8538 89
= 8535 5
imp 8540 89
all 8541
imp 8542 89
imp 123 8543
imp 8539 8544
all 8545
+ 163 5
spec 140 8460 2048
spec 8546 8547 8548
spec 8533 4725 8549
= 162 161
imp 8551 89
all 8552
imp 8553 89
+ 1148 1
= 8555 1148
imp 8556 89
all 8557
imp 8558 89
+ 1148 5
= 8453 8560
imp 8561 89
all 8562
imp 8563 89
imp 332 8564
imp 8559 8565
+ 8420 1
= 8567 8420
imp 8568 89
all 8569
imp 8570 89
+ 8420 17
+ 8572 1
+ 8420 5
= 8573 8574
imp 8575 89
all 8576
imp 8577 89
imp 123 8578
imp 8571 8579
all 8580
* 606 282
+ 8582 1
= 8583 127
imp 8584 89
all 8585
imp 8586 89
+ 8582 17
+ 8588 1
= 8589 150
imp 8590 89
all 8591
imp 8592 89
imp 123 8593
imp 8587 8594
all 8595
all 8596
spec 159 163 2048
spec 8597 163 8598
spec 8581 51 8599
spec 8566 5 8600
spec 107 163 2048
mp 8554 8601 8602
mp 328 8603 2048
mp 8521 8550 8604
= 8547 4725
= 8512 1
imp 8607 8531
spec 125 8547 2048
spec 8608 4725 8609
+ 5 3141
= 1 8163
= 8163 1
+ 51 127
* 8614 5
+ 51 142
* 8616 17
= 8617 1
+ 248 163
+ 8281 161
= 8620 1
+ 5 163
+ 17 161
= 8623 25
refl 8622
law 8625
subst 8624 163 3141 3446 8626
+ 1 161
= 8620 8628
spec 56 5 2048
refl 8619
law 8631
subst 8629 248 5 8630 8632
subst 8621 8622 8611 8627 8633
* 8616 1
+ 55 1690
= 8635 8636
spec 7417 127 7418
spec 8637 5 8638
subst 8618 8619 8611 8634 8639
= 8163 2832
= 648 1
+ 127 51
spec 5488 51 5489
+ 142 51
= 1 8645
= 8645 1
s 4156
+ 142 0
s 8649
= 8650 208
refl 8648
law 8652
subst 8651 4156 127 4158 8653
addS 127 0
law 8655
subst 8647 8648 386 8654 8656
refl 8643
law 8658
subst 8646 8643 386 8657 8659
subst 8642 8643 8614 8644 8660
refl 4725
law 8662
subst 8641 386 8614 8661 8663
subst 8613 8615 8611 8640 8664
subst 8612 4725 8611 8665 8663
+ 3141 5
spec 8474 5 8475
= 8512 42
refl 8547
law 8670
subst 8669 163 3141 3446 8671
subst 8607 8667 8611 8668 8672
subst 8607 8611 4725 8666 8673
mp 8606 8610 8674
mp 8517 8605 8675
mp 8443 8511 8676
mp 8403 8437 8677
= 2095 142
imp 8679 89
all 8680
imp 8681 89
= 8409 1688
imp 8683 89
all 8684
imp 8685 89
imp 136 8686
imp 8682 8687
= 2127 282
imp 8689 89
all 8690
imp 8691 89
= 7647 1655
imp 8693 89
all 8694
imp 8695 89
imp 123 8696
imp 8692 8697
all 8698
= 4785 127
imp 8700 89
all 8701
imp 8702 89
* 2159 17
+ 8704 1
= 8705 163
imp 8706 89
all 8707
imp 8708 89
imp 123 8709
imp 8703 8710
all 8711
all 8712
spec 172 386 2048
spec 8713 17 8714
spec 8699 5 8715
spec 8688 1 8716
mp 1420 8717 2048
mp 123 8718 2048
mp 8168 8678 8719
intro 8720
intro 8721
intro 8722
gen 8723
gen 8724
gen 8725
gen 8726
mp 1433 8399 8727
intro 8728
= 17 51
imp 8730 89
imp 1801 1290
imp 8731 8732
imp 931 8733
spec 1406 5 2048
spec 8734 1 8735
mp 927 8736 2048
= 51 5
spec 2390 5 2391
mp 1411 8739 2048
subst 1487 5 51 2048 3365
mp 8738 8740 8741
intro 8742
mp 1402 8737 8743
spec 7814 1 7815
mp 201 8745 2048
mp 202 8744 8746
intro 8747
intro 8748
intro 8749
gen 8750
gen 8751
mp 1416 8729 8752
intro 8753
mp 1286 2048 2048
intro 8755
intro 8756
mp 1288 2048 8757
intro 8758
dne 8759
spec 1285 5 8760
mp 927 8761 2048
mp 1402 8762 2048
mp 119 2048 8763
intro 8764
intro 8765
intro 8766
intro 8767
gen 8768
gen 8769
mp 1407 8754 8770
intro 8771
= 1358 183
imp 8773 89
all 8774
imp 8775 89
+ 286 1
= 8777 1352
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8776 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 1399 8787
all 8788
= 1358 0
imp 8790 89
all 8791
imp 8792 89
= 319 1352
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8793 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
ind 1399
spec 8801 0 2048
mp 1345 8805 2048
intro 8806
mp 8803 8804 8807
= 1358 648
imp 8809 89
all 8810
imp 8811 89
+ 887 1
= 8813 1352
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8812 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 1463 8823
spec 1395 5 2048
spec 8824 1 8825
mp 1377 8826 2048
mp 1393 2048 8827
intro 8828
gen 8829
mp 1398 2048 8830
intro 8831
dne 8832
intro 8833
gen 8834
mp 8789 8808 8835
mp 1400 8772 8836
intro 8837
= 8094 183
imp 8839 89
all 8840
imp 8841 89
s 6
* 8843 8843
= 8777 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8842 8849
imp 8850 89
spec 1391 208 2048
* 286 286
= 7 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8107 8858
imp 8859 89
= 8 7583
imp 8861 89
all 8862
imp 8863 89
= 1352 1
imp 8864 8865
imp 8107 8866
spec 229 8110 2048
spec 8867 6 8868
= 1383 5
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
= 8 386
imp 8875 89
all 8876
imp 8877 89
imp 8874 8878
spec 1348 6 2048
spec 8879 8110 8880
mp 8782 8881 2048
mp 8842 8869 8882
mp 1374 2048 2048
intro 8884
intro 8885
mp 1376 2048 8886
intro 8887
dne 8888
mp 1374 8883 8889
spec 1365 208 2048
subst 8860 8110 6 8890 8891
mp 8851 8852 8892
intro 8893
mp 1393 2048 8894
intro 8895
spec 1391 1 2048
= 25 183
imp 8898 89
all 8899
imp 8900 89
imp 136 7599
imp 1452 8902
= 7833 17
imp 8904 89
all 8905
imp 8906 89
imp 123 7877
imp 8907 8908
all 8909
spec 140 7615 2048
spec 8910 5 8911
spec 8903 6 8912
mp 1370 8913 8260
spec 117 5 2048
mp 8901 8914 8915
mp 8776 2048 8916
mp 8781 8917 2048
intro 8918
mp 8784 8897 8919
intro 8920
mp 1393 2048 8921
intro 8922
mp 8782 8896 8923
intro 8924
dne 8925
intro 8926
gen 8927
gen 8928
mp 1396 8838 8929
intro 8930
spec 107 7615 2048
mp 1362 2048 8932
spec 1356 1 2048
mp 1356 8933 8934
intro 8935
gen 8936
mp 1366 8931 8937
intro 8938
s 7615
+ 1 1
+ 8940 8941
= 8942 8110
spec 1354 8941 2048
+ 5 5
+ 1350 8945
= 8946 1
+ 1 7615
+ 1 8948
+ 51 8949
= 1 1352
* 319 319
* 7363 7363
= 8953 1
+ 319 8948
spec 7367 1 7368
spec 7366 8948 8956
* 1 319
+ 7391 8958
* 51 7363
* 5 7363
+ 8960 8961
= 8962 1
+ 319 8958
+ 7363 8961
= 8965 7364
= 8961 1
+ 52 7615
* 5 51
+ 8969 427
+ 1 427
= 8970 8971
spec 53 1 2048
refl 8968
law 8974
subst 8972 52 1 8973 8975
* 5 319
+ 8969 59
= 8977 8978
spec 74 1 2048
spec 73 51 8980
spec 8979 1 8981
subst 8967 8968 8948 8976 8982
refl 8964
law 8984
subst 8966 8958 8948 8983 8985
+ 1 8961
= 8962 8987
= 8960 1
+ 1338 248
= 8990 1
+ 51 55
+ 51 248
= 8993 319
refl 8992
law 8995
subst 8994 55 1 8324 8996
+ 1 248
= 8990 8998
refl 7392
law 9000
subst 8999 1338 51 7381 9001
subst 8991 8992 319 8997 9002
spec 7393 1 7399
subst 8989 7392 319 9003 9004
refl 8959
law 9006
subst 8988 7391 319 9005 9007
subst 8963 8964 8955 8986 9008
spec 7417 1 7418
spec 7416 319 9010
subst 8954 8959 8955 9009 9011
subst 8954 8955 8950 8957 9012
* 319 208
* 7363 6
= 9015 7414
refl 9014
law 9017
subst 9016 208 319 8331 9018
* 1 6
= 1352 9020
refl 8110
law 9022
subst 9021 208 319 8331 9023
subst 8865 9014 8952 9019 9024
subst 8865 8952 8950 9013 9025
subst 8951 8110 8950 9026 9023
+ 51 7615
+ 9028 8941
+ 51 427
+ 9030 8945
= 9031 1
+ 7615 8941
+ 51 9033
+ 427 8945
+ 51 9035
= 9036 319
= 9035 1
+ 7615 1
+ 1 9039
+ 427 5
+ 5 9041
= 9042 8
= 1358 8971
spec 15 7615 2048
spec 9044 1 9045
refl 9040
law 9047
subst 9043 9039 8948 9046 9048
+ 427 8
+ 5 1358
= 9050 9051
+ 1447 8
+ 5 1448
= 9053 9054
all 9055
spec 34 7615 2048
spec 9056 1 9057
spec 9052 1 9058
subst 9038 9040 8949 9049 9059
refl 9034
law 9061
subst 9037 9033 8949 9060 9062
+ 9030 1
+ 51 1358
= 9064 9065
spec 7367 7615 7368
spec 9066 8941 9067
subst 9032 9034 8950 9063 9068
+ 1 8945
= 8946 9070
= 1350 1
+ 7615 51
spec 9044 51 9045
+ 427 51
= 1 9075
= 9075 1
+ 7615 0
s 9078
+ 427 0
s 9080
= 9081 208
add0 7615
law 9083
refl 9079
law 9085
subst 9082 9078 7615 9084 9086
addS 7615 0
law 9088
subst 9077 9079 8940 9087 9089
refl 9073
law 9091
subst 9076 9073 8940 9090 9092
subst 9072 9073 9028 9074 9093
refl 8942
law 9095
subst 9071 8940 9028 9094 9096
subst 8947 9029 8950 9069 9097
subst 8947 8950 8110 9027 9098
mp 8943 8944 9099
intro 9100
gen 9101
mp 1357 8939 9102
intro 9103
imp 219 89
spec 646 1 2048
spec 645 5 9106
mp 9105 9107 2048
mp 201 2048 9108
intro 9109
dne 9110
intro 9111
gen 9112
gen 9113
mp 1349 9104 9114
intro 9115
+ 1332 0
= 9117 0
spec 1335 0 2048
= 9117 1
+ 0 0
add0 0
law 9122
= 9117 7339
mul0 0
law 9125
refl 9117
law 9127
subst 9124 1332 0 9126 9128
subst 9120 9121 0 9123 9129
mp 9118 9119 9130
intro 9131
mp 1337 2048 9132
= 7319 1338
spec 1340 0 2048
= 7319 1
= 1 1338
refl 1338
law 9138
subst 9137 1338 51 7381 9139
subst 9136 51 1338 9140 7323
mp 9134 9135 9141
intro 9142
mp 1342 9133 9143
intro 9144
mp 1345 9116 9145
intro 9146
spec 1302 1 2048
mp 1281 9148 2048
mp 1290 9149 2048
imp 510 89
imp 1281 9151
imp 9152 89
imp 9153 89
imp 503 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
spec 9157 1 2048
spec 1313 5 7786
mp 371 9161 2048
= 0 5
spec 4980 5 4981
spec 7800 5 7801
mp 7798 9165 7803
mp 1411 9166 2048
mp 328 9164 9167
mp 9163 9168 3366
intro 9169
mp 1311 9162 9170
mp 206 9171 4917
intro 9172
mp 3776 4916 9173
mp 332 7139 9174
mp 2389 9175 7145
mp 1281 2048 9176
spec 225 1 2048
spec 224 5 9178
mp 1311 7008 9170
mp 219 9179 9180
mp 1291 9181 2048
mp 466 9177 9182
intro 9183
mp 1322 6723 9184
intro 9185
mp 1325 9160 9186
intro 9187
intro 9188
mp 1291 2048 2048
intro 9190
intro 9191
mp 1293 2048 9192
intro 9193
dne 9194
mp 1291 9189 9195
intro 9196
mp 1282 2048 2048
intro 9198
intro 9199
mp 1293 2048 9200
intro 9201
dne 9202
mp 1282 9197 9203
intro 9204
mp 1294 2048 2048
intro 9206
intro 9207
mp 1296 2048 9208
intro 9209
dne 9210
mp 1294 9205 9211
intro 9212
mp 1296 2048 6725
intro 9214
dne 9215
mp 371 9213 9216
intro 9217
mp 1297 9218 2048
mp 9159 2048 9219
intro 9220
gen 9221
mp 1299 9150 9222
intro 9223
dne 9224
intro 9225
intro 9226
gen 9227
mp 1331 9147 9228
intro 9229
= 4105 17
imp 9231 89
all 9232
imp 9233 89
= 128 163
imp 9235 89
all 9236
imp 9237 89
= 143 161
imp 9239 89
all 9240
imp 9241 89
= 162 5
imp 9243 89
all 9244
imp 9245 89
imp 9246 722
imp 9242 9247
imp 123 6466
imp 6393 9249
all 9250
spec 140 17 2048
spec 9251 70 9252
spec 9248 5 9253
= 143 1688
imp 9255 89
all 9256
imp 9257 89
imp 332 9258
spec 362 17 2048
spec 9259 1 9260
mp 332 9261 4920
mp 9238 9254 9262
imp 5389 9246
spec 125 70 2048
spec 9264 5 9265
mp 924 9266 2048
mp 9234 9263 9267
intro 9268
= 163 341
subst 9270 1 0 2048 3036
subst 5389 4145 0 4161 9271
subst 1800 70 0 9272 5402
mp 1310 2048 9273
intro 9274
mp 207 9269 9275
mp 132 2048 9276
intro 9277
gen 9278
mp 926 2048 9279
intro 9280
dne 9281
intro 9282
intro 9283
gen 9284
gen 9285
mp 1319 9230 9286
intro 9287
mp 206 2048 7035
intro 9289
intro 9290
intro 9291
gen 9292
gen 9293
mp 1315 9288 9294
intro 9295
spec 49 1 2048
= 1 4363
refl 48
law 9299
subst 9298 48 5 2048 9300
subst 1800 48 0 9297 9301
mp 1310 2048 9302
intro 9303
gen 9304
mp 1306 2048 9305
intro 9306
dne 9307
intro 9308
gen 9309
mp 1309 9296 9310
intro 9311
imp 1487 89
imp 9313 89
imp 1282 9314
imp 9315 89
imp 9316 89
imp 503 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
spec 9320 1 2048
mp 1291 9198 2048
intro 9324
mp 1294 6723 9325
intro 9326
mp 1297 9323 9327
intro 9328
mp 9322 2048 9329
intro 9330
dne 9331
intro 9332
intro 9333
gen 9334
mp 1286 2393 9335
intro 9336
mp 1289 2048 9337
intro 9338
dne 9339
intro 9340
intro 9341
gen 9342
mp 1303 9312 9343
intro 9344
imp 1246 963
all 9346
all 9347
imp 9348 1265
imp 9349 89
imp 9350 89
imp 262 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
s 2884
+ 9360 1
= 9361 1251
imp 9362 89
all 9363
imp 9364 89
+ 1256 2884
= 17 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9365 9371
imp 9372 89
imp 9373 89
imp 9348 9374
imp 9375 89
imp 9376 89
imp 262 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 990 9385
spec 917 1 2048
spec 916 0 9387
spec 9386 51 9388
spec 317 1 2048
mp 317 9389 9390
subst 9359 55 1 8324 9391
gen 9392
mp 1277 9345 9393
intro 9394
imp 770 2326
all 9396
all 9397
imp 9398 864
imp 9399 89
imp 9400 89
imp 262 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
v n12
* 5 9412
s 9413
+ 9414 1
= 9415 288
imp 9416 89
all 9417
imp 9418 89
+ 293 9413
= 142 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9419 9425
imp 9426 89
imp 281 9427
imp 770 9428
all 9429
all 9430
imp 9431 864
imp 9432 89
imp 9433 89
imp 262 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
spec 922 282 2048
spec 9445 1 9446
imp 2155 2326
all 9448
all 9449
= 2095 2161
imp 9451 89
all 9452
imp 9453 89
+ 2166 282
= 17 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9454 9460
imp 9461 89
imp 9462 89
imp 9450 9463
imp 9464 89
imp 9465 89
imp 262 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
s 6543
+ 9475 1
= 9476 2161
imp 9477 89
all 9478
imp 9479 89
+ 2166 6543
= 17 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9480 9486
imp 9487 89
imp 9488 89
imp 9450 9489
imp 9490 89
imp 9491 89
imp 262 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 2225 9428
all 9501
all 9502
* 606 142
s 9504
+ 9505 1
= 9506 2231
imp 9507 89
all 9508
imp 9509 89
+ 2236 9504
= 17 9511
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 9510 9516
imp 9517 89
imp 9518 89
imp 9503 9519
imp 9520 89
imp 9521 89
imp 262 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9503 2245
imp 9531 89
imp 9532 89
imp 262 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 6275
imp 9530 9542
= 184 2310
imp 9544 89
all 9545
imp 9546 89
v n13
* 5 9548
s 9549
+ 9550 1
= 9551 288
imp 9552 89
all 9553
imp 9554 89
+ 293 9549
= 142 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9555 9561
imp 9562 89
imp 281 9563
imp 9547 9564
all 9565
all 9566
s 810
* 9568 5
s 9569
= 649 9570
imp 9571 89
all 9572
imp 9573 89
* 1 9570
+ 9575 142
= 17 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9574 9581
imp 9582 89
imp 9583 89
imp 9567 9584
imp 9585 89
imp 9586 89
imp 262 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
= 752 9570
imp 9596 89
all 9597
imp 9598 89
+ 9575 127
= 17 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9599 9605
imp 9606 89
imp 9607 89
imp 9567 9608
imp 9609 89
imp 9610 89
imp 262 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 119
imp 9595 9620
all 9621
v n14
* 5 9623
s 9624
+ 9625 1
= 9626 288
imp 9627 89
all 9628
imp 9629 89
+ 293 9624
= 142 9631
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9630 9636
imp 9637 89
imp 281 9638
imp 1021 9639
all 9640
all 9641
imp 9642 1092
imp 9643 89
imp 9644 89
imp 262 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9642 1056
imp 9654 89
imp 9655 89
imp 262 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 119
imp 9653 9665
all 9666
all 9667
spec 1108 599 2048
spec 9668 142 9669
spec 9622 341 9670
spec 9543 17 9671
imp 598 9428
all 9673
all 9674
s 4725
= 9506 9676
imp 9677 89
all 9678
imp 9679 89
* 1 9676
+ 9681 9504
= 17 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9680 9687
imp 9688 89
imp 9689 89
imp 9675 9690
imp 9691 89
imp 9692 89
imp 262 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 1021 9428
all 9702
all 9703
imp 9704 1056
imp 9705 89
imp 9706 89
imp 262 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
+ 2310 606
= 184 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 9428
all 9721
all 9722
s 5469
+ 9724 1
+ 810 282
s 9726
* 9727 5
s 9728
= 9725 9729
imp 9730 89
all 9731
imp 9732 89
* 1 9729
+ 9734 5469
= 17 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 9733 9740
imp 9741 89
imp 9742 89
imp 9723 9743
imp 9744 89
imp 9745 89
imp 262 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9715 9754
imp 770 9564
all 9756
all 9757
imp 9758 864
imp 9759 89
imp 9760 89
imp 262 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
+ 9412 599
= 184 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 9564
all 9775
all 9776
s 4494
+ 9778 1
+ 2221 142
s 9780
* 9781 5
s 9782
= 9779 9783
imp 9784 89
all 9785
imp 9786 89
* 1 9783
+ 9788 4494
= 17 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9787 9794
imp 9795 89
imp 9796 89
imp 9777 9797
imp 9798 89
imp 9799 89
imp 262 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9769 9808
all 9809
imp 2225 2326
all 9811
all 9812
= 2127 2231
imp 9814 89
all 9815
imp 9816 89
+ 2236 599
= 17 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
imp 9813 9826
imp 9827 89
imp 9828 89
imp 262 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9547 9428
all 9838
all 9839
imp 9840 9608
imp 9841 89
imp 9842 89
imp 262 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 770 9639
all 9852
all 9853
imp 9854 864
imp 9855 89
imp 9856 89
imp 262 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
+ 9548 599
= 184 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 9639
all 9871
all 9872
+ 2310 142
s 9874
* 9875 5
s 9876
= 1150 9877
imp 9878 89
all 9879
imp 9880 89
* 1 9877
+ 9882 1148
= 17 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9881 9888
imp 9889 89
imp 9890 89
imp 9873 9891
imp 9892 89
imp 9893 89
imp 262 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9865 9902
all 9903
all 9904
imp 9851 9905
v n15
* 5 9907
s 9908
+ 9909 1
= 9910 288
imp 9911 89
all 9912
imp 9913 89
+ 293 9908
= 142 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9914 9920
imp 9921 89
imp 281 9922
imp 770 9923
all 9924
all 9925
imp 9926 864
imp 9927 89
imp 9928 89
imp 262 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 1144 9923
all 9938
all 9939
imp 9940 1168
imp 9941 89
imp 9942 89
imp 262 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9937 9951
all 9952
all 9953
imp 9769 9954
all 9955
spec 1185 599 2048
spec 9956 282 9957
spec 9906 127 9958
mp 9837 9959 2048
spec 9810 5 9960
spec 9755 1 9961
mp 9409 9962 2048
subst 9701 562 142 2048 9963
mp 9500 9672 9964
mp 9474 9965 2048
= 341 341
= 1690 1688
imp 9968 89
spec 9969 1 2048
mp 9967 9970 3319
intro 9971
subst 2613 341 17 9966 9972
mp 1715 2048 9973
intro 9974
gen 9975
mp 9411 9447 9976
intro 9977
dne 9978
mp 345 2048 9979
intro 9980
gen 9981
mp 146 2048 9982
intro 9983
dne 9984
intro 9985
intro 9986
intro 9987
gen 9988
gen 9989
gen 9990
gen 9991
gen 9992
mp 1242 9395 9993
intro 9994
+ 777 876
= 184 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 1125
all 10001
all 10002
+ 599 648
s 10004
* 10005 5
s 10006
= 1150 10007
imp 10008 89
all 10009
imp 10010 89
* 1 10007
+ 10012 1148
= 17 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 10011 10018
imp 10019 89
imp 10020 89
imp 10003 10021
imp 10022 89
imp 10023 89
imp 262 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 2591 10032
all 10033
imp 1181 10034
all 10035
imp 266 1037
all 10037
all 10038
imp 10039 979
imp 10040 89
imp 10041 89
imp 262 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
+ 606 0
= 184 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 1037
all 10056
all 10057
s 1784
+ 10059 1
+ 282 0
s 10061
* 10062 5
s 10063
= 10060 10064
imp 10065 89
all 10066
imp 10067 89
* 1 10064
+ 10069 1784
= 17 10070
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 10068 10075
imp 10076 89
imp 10077 89
imp 10058 10078
imp 10079 89
imp 10080 89
imp 262 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10050 10089
all 10090
ind 1181
+ 777 0
= 184 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 1125
all 10098
all 10099
+ 599 0
s 10101
* 10102 5
s 10103
= 752 10104
imp 10105 89
all 10106
imp 10107 89
* 1 10104
+ 10109 127
= 17 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10108 10115
imp 10116 89
imp 10117 89
imp 10100 10118
imp 10119 89
imp 10120 89
imp 262 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 266 1125
all 10130
all 10131
imp 10132 979
imp 10133 89
imp 10134 89
imp 262 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 937
spec 992 127 2048
spec 10144 1 10145
mp 10050 10146 2048
subst 1283 1 51 10147 2401
subst 3679 51 1 10148 7818
subst 2831 59 5 10149 2837
imp 598 1125
all 10151
all 10152
= 2095 9676
imp 10154 89
all 10155
imp 10156 89
+ 9681 282
= 17 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10157 10163
imp 10164 89
imp 10165 89
imp 10153 10166
imp 10167 89
imp 10168 89
imp 262 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
+ 17 0
= 1 4156
add0 17
law 10180
refl 10178
law 10182
subst 10179 10178 17 10181 10183
subst 10177 17 10178 10184 2048
subst 10129 5 59 10150 10185
intro 10186
gen 10187
mp 10091 10092 10188
imp 2526 2276
all 10190
all 10191
imp 10192 2546
imp 10193 89
imp 10194 89
imp 262 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 2329 2032
imp 10204 89
imp 10205 89
imp 262 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
= 5 5506
imp 10215 89
imp 10214 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10203 10221
imp 880 2326
all 10223
all 10224
imp 10225 1006
imp 10226 89
imp 10227 89
imp 262 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
= 5 5499
imp 10237 89
imp 9715 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10236 10243
all 10244
spec 1078 142 2048
spec 10245 5 10246
spec 10222 1 10247
mp 2591 10248 2048
+ 810 2159
= 184 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 2276
all 10255
all 10256
+ 606 650
s 10258
* 10259 5
s 10260
= 8422 10261
imp 10262 89
all 10263
imp 10264 89
* 1 10261
+ 10266 8420
= 17 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10265 10272
imp 10273 89
imp 10274 89
imp 10257 10275
imp 10276 89
imp 10277 89
imp 262 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
+ 2221 2229
= 184 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 2326
all 10292
all 10293
s 9996
* 10295 5
s 10296
= 752 10297
imp 10298 89
all 10299
imp 10300 89
* 1 10297
+ 10302 127
= 17 10303
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 10301 10308
imp 10309 89
imp 10310 89
imp 10294 10311
imp 10312 89
imp 10313 89
imp 262 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
* 341 282
* 1688 599
= 10324 1
* 127 2592
* 142 948
= 10327 1690
subst 1487 5 2592 2048 3365
refl 10326
law 10330
subst 10328 2592 5 10329 10331
* 1 884
= 1 10327
= 10327 1
* 1068 282
spec 3539 282 3541
= 10324 5506
refl 10323
law 10339
subst 10338 341 1068 3546 10340
= 1 10324
spec 3552 282 3553
subst 10342 10323 10326 10343 10340
subst 10335 10323 10336 10341 10344
subst 10335 10336 10333 10337 10345
subst 10334 10326 10333 10346 10331
subst 10325 10336 10333 10337 10341
subst 10325 10333 10326 10347 10348
subst 10325 10326 163 10332 10349
imp 598 2326
all 10351
all 10352
* 9504 810
s 10354
+ 10355 1
= 10356 9676
imp 10357 89
all 10358
imp 10359 89
+ 9681 10354
= 17 10361
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 10360 10366
imp 10367 89
imp 10368 89
imp 10353 10369
imp 10370 89
imp 10371 89
imp 262 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
s 148
+ 142 183
+ 282 127
s 10383
= 10384 1
+ 51 6168
+ 282 386
= 1 10387
= 10387 1
+ 51 17
+ 142 10390
+ 282 8614
= 10392 1
+ 51 148
+ 51 10383
= 10395 319
spec 5611 17 5612
refl 10394
law 10398
subst 10396 148 6168 10397 10399
+ 282 319
+ 51 4676
= 10401 10402
spec 5858 51 5859
spec 10403 17 10404
subst 10393 10394 10386 10400 10405
= 10387 4676
= 386 1
+ 17 51
spec 5902 51 5903
= 1 8643
= 8643 1
s 10178
= 8648 208
refl 10413
law 10415
subst 10414 10178 17 10181 10416
addS 17 0
law 10418
subst 10412 10413 183 10417 10419
refl 10409
law 10421
subst 10411 10409 183 10420 10422
subst 10408 10409 10390 10410 10423
refl 10382
law 10425
subst 10407 183 10390 10424 10426
subst 10389 10391 10386 10406 10427
subst 10388 10382 10386 10428 10426
+ 6168 51
+ 127 282
+ 10431 51
= 10432 1
+ 17 8616
+ 127 319
+ 51 128
= 10435 10436
+ 142 8
+ 5 143
= 10438 10439
all 10440
spec 34 17 2048
spec 10441 51 10442
spec 10437 142 10443
+ 17 8645
+ 282 51
+ 127 10446
= 10447 128
spec 5611 51 5612
refl 10445
law 10450
subst 10448 8645 8616 10449 10451
+ 10431 1
+ 127 4676
= 10453 10454
= 6374 10438
all 10456
spec 23 17 2048
spec 10457 142 10458
spec 10455 51 10459
subst 10433 10445 10434 10452 10460
subst 10433 10434 10386 10444 10461
s 6168
= 1 10432
+ 6168 0
s 10465
+ 10431 0
s 10467
= 10468 208
add0 6168
law 10470
refl 10466
law 10472
subst 10469 10465 6168 10471 10473
addS 6168 0
law 10475
subst 10433 10466 10463 10474 10476
refl 10430
law 10478
subst 10464 10430 10463 10477 10479
= 10384 208
refl 10381
law 10482
subst 10481 148 6168 10397 10483
subst 10385 10463 10430 10480 10484
subst 10385 10430 10386 10462 10485
subst 10385 10386 10382 10429 10486
+ 810 606
= 184 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 2276
all 10493
all 10494
+ 606 282
s 10496
* 10497 5
s 10498
= 9476 10499
imp 10500 89
all 10501
imp 10502 89
* 1 10499
+ 10504 6543
= 17 10505
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 10503 10510
imp 10511 89
imp 10512 89
imp 10495 10513
imp 10514 89
imp 10515 89
imp 262 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
+ 2221 777
= 184 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 2326
all 10530
all 10531
s 1140
* 10533 5
s 10534
= 752 10535
imp 10536 89
all 10537
imp 10538 89
* 1 10535
+ 10540 127
= 17 10541
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 10539 10546
imp 10547 89
imp 10548 89
imp 10532 10549
imp 10550 89
imp 10551 89
imp 262 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
s 10525
= 184 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 2326
all 10566
all 10567
s 5982
+ 10569 1
s 10533
* 10571 5
s 10572
= 10570 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 5982
= 17 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
imp 10586 89
imp 10568 10587
imp 10588 89
imp 10589 89
imp 262 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10560 10598
imp 880 9428
all 10600
all 10601
* 127 2221
s 10603
+ 10604 1
= 10605 889
imp 10606 89
all 10607
imp 10608 89
+ 894 10603
= 17 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10609 10615
imp 10616 89
imp 10617 89
imp 10602 10618
imp 10619 89
imp 10620 89
imp 262 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 9442 10629
all 10630
spec 917 282 2048
spec 10631 148 10632
spec 10599 341 10633
= 9725 10535
imp 10635 89
all 10636
imp 10637 89
+ 10540 5469
= 17 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 10638 10644
imp 10645 89
imp 10646 89
imp 10532 10647
imp 10648 89
imp 10649 89
imp 262 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10214 10658
spec 10659 1 2048
mp 2304 10660 2048
mp 10524 10634 10661
subst 10380 10381 10382 10487 10662
subst 10322 10323 163 10350 10663
intro 10664
mp 2593 2048 2048
intro 10666
intro 10667
mp 2595 2048 10668
intro 10669
dne 10670
mp 2593 10665 10671
intro 10672
mp 2304 2048 2048
intro 10674
intro 10675
mp 2595 2048 10676
intro 10677
dne 10678
mp 2304 10673 10679
intro 10680
mp 2596 10681 2048
mp 10286 2048 10682
intro 10683
gen 10684
mp 2598 10249 10685
intro 10686
dne 10687
intro 10688
gen 10689
intro 10690
gen 10691
mp 10036 10189 10692
intro 10693
gen 10694
gen 10695
gen 10696
mp 1186 9995 10697
intro 10698
= 649 2532
imp 10700 89
all 10701
imp 10702 89
+ 2537 142
= 17 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 10703 10709
imp 10710 89
imp 10711 89
imp 2529 10712
imp 10713 89
imp 10714 89
imp 262 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 2557 119
imp 10723 10724
all 10725
all 10726
imp 1107 10727
all 10728
= 649 249
imp 10730 89
all 10731
imp 10732 89
+ 254 142
= 17 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
imp 10741 89
imp 2499 10742
imp 10743 89
imp 10744 89
imp 262 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 2510 119
imp 10753 10754
all 10755
all 10756
ind 1107
imp 10050 937
spec 992 17 2048
spec 10759 1 10760
mp 2510 10761 2048
subst 1283 1 51 10762 2401
spec 10759 5 10760
mp 10753 10764 2048
subst 1800 51 1 10763 10765
intro 10766
intro 10767
gen 10768
gen 10769
mp 10757 10758 10770
= 17 2569
imp 10772 89
imp 2568 10773
imp 10774 89
imp 10775 89
all 10776
= 184 2229
imp 10778 89
all 10779
imp 10780 89
imp 10781 1125
all 10782
all 10783
s 876
* 10785 5
s 10786
= 752 10787
imp 10788 89
all 10789
imp 10790 89
* 1 10787
+ 10792 127
= 17 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10791 10798
imp 10799 89
imp 10800 89
imp 10784 10801
imp 10802 89
imp 10803 89
imp 262 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 2155 2276
all 10813
all 10814
imp 10815 2175
imp 10816 89
imp 10817 89
imp 262 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 2594
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10812 10831
imp 880 2276
all 10833
all 10834
imp 10835 1006
imp 10836 89
imp 10837 89
imp 262 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 2354 10216
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10846 10851
all 10852
spec 1078 127 2048
spec 10853 17 10854
spec 10832 5 10855
mp 10723 10856 2048
= 17 2592
imp 10858 89
imp 10826 10859
imp 10860 89
imp 10861 89
all 10862
= 649 10787
imp 10864 89
all 10865
imp 10866 89
+ 10792 142
= 17 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10867 10873
imp 10874 89
imp 10875 89
imp 10784 10876
imp 10877 89
imp 10878 89
imp 262 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
= 184 9568
imp 10888 89
all 10889
imp 10890 89
imp 10891 2276
all 10892
all 10893
s 2159
* 10895 5
s 10896
= 752 10897
imp 10898 89
all 10899
imp 10900 89
* 1 10897
+ 10902 127
= 17 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10901 10908
imp 10909 89
imp 10910 89
imp 10894 10911
imp 10912 89
imp 10913 89
imp 262 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 9813 2245
imp 10923 89
imp 10924 89
imp 262 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 10216
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10922 10938
spec 10245 127 10246
spec 10939 5 10940
mp 10887 10941 2048
= 127 17
= 5480 1
mp 10858 2048 2048
intro 10945
intro 10946
mp 10860 2048 10947
intro 10948
dne 10949
subst 1570 17 2592 10950 5020
= 5480 5506
imp 10815 2419
imp 10953 89
imp 10954 89
imp 262 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
= 2095 2231
imp 10964 89
all 10965
imp 10966 89
+ 2236 282
= 17 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
imp 10975 89
imp 9813 10976
imp 10977 89
imp 10978 89
imp 262 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10933 1800
imp 10987 10988
imp 9840 9584
imp 10990 89
imp 10991 89
imp 262 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 9851 119
imp 11000 11001
all 11002
spec 11003 5 2048
spec 10989 1 11004
= 127 283
imp 11006 89
imp 10963 11007
mp 10963 2048 2048
intro 11009
intro 11010
mp 11008 2048 11011
intro 11012
dne 11013
mp 10963 11005 11014
mp 10826 2048 2048
intro 11016
intro 11017
mp 10860 2048 11018
intro 11019
dne 11020
mp 10826 11015 11021
refl 283
law 11023
subst 10952 5 1 11022 11024
subst 10944 2592 17 10951 11025
mp 11006 2048 2048
intro 11027
intro 11028
mp 11008 2048 11029
intro 11030
dne 11031
subst 6487 283 17 11026 11032
mp 10943 2048 11033
intro 11034
gen 11035
mp 10863 10942 11036
intro 11037
dne 11038
mp 37 2048 11039
intro 11040
gen 11041
mp 10777 10857 11042
intro 11043
dne 11044
intro 11045
intro 11046
gen 11047
gen 11048
intro 11049
gen 11050
mp 10729 10771 11051
gen 11052
mp 1109 10699 11053
intro 11054
imp 10777 89
= 127 2592
imp 11057 89
imp 10826 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
s 7633
= 7 11064
imp 11065 89
all 11066
imp 11067 89
* 1 11064
+ 11069 5
= 127 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11068 11075
imp 11076 89
imp 11077 89
all 11078
= 282 274
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 272 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
all 11089
spec 423 5 2048
spec 11090 1 11091
spec 421 127 11092
= 142 5506
imp 11094 89
imp 10933 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
spec 11098 1 2048
= 142 255
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 253 11106
imp 11107 89
= 599 274
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 272 11113
imp 11114 89
= 599 1117
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 1116 11120
imp 11121 89
imp 11115 11122
imp 1190 11123
all 11124
all 11125
= 184 1195
imp 11127 89
all 11128
imp 11129 89
+ 1200 17
= 142 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
imp 11138 89
imp 11126 11139
imp 11140 89
imp 11141 89
imp 11108 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
spec 10824 17 2048
= 247 8282
imp 11149 89
all 11150
imp 11151 89
* 1 8282
+ 11153 51
= 127 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
* 286 142
s 11162
= 1024 11163
imp 11164 89
all 11165
imp 11166 89
* 1 11163
+ 11168 1022
= 282 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11167 11174
imp 11175 89
imp 834 11176
imp 1021 11177
all 11178
all 11179
imp 11180 11078
imp 11181 89
imp 11182 89
imp 11161 11183
imp 11184 89
spec 11145 5 2048
mp 11161 2048 2048
= 752 2229
imp 11188 89
all 11189
imp 11190 89
= 7 471
imp 11192 89
all 11193
imp 11194 89
* 1 471
+ 11196 5
= 599 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11195 11202
imp 11203 89
* 1382 282
s 11205
= 1112 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 1110
= 599 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
imp 11204 11219
imp 11191 11220
* 286 599
s 11222
= 2263 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 2261
= 606 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
imp 615 11236
imp 10891 11237
all 11238
spec 11239 5 2048
spec 11221 1 11240
= 6102 2159
imp 11242 89
all 11243
imp 11244 89
= 6157 5
imp 11246 89
all 11247
imp 11248 89
imp 11249 3756
imp 4467 11250
spec 7739 599 7740
spec 11251 876 11252
mp 1021 11253 2048
spec 117 599 2048
mp 11245 11254 11255
mp 2526 11241 11256
mp 834 11257 2048
intro 11258
intro 11259
gen 11260
gen 11261
mp 11180 2048 11262
mp 11077 11263 2048
intro 11264
mp 11182 11187 11265
intro 11266
mp 11185 11186 11267
intro 11268
mp 11147 11148 11269
intro 11270
mp 10826 2048 11271
* 2530 17
s 11273
= 950 11274
imp 11275 89
all 11276
imp 11277 89
* 1 11274
+ 11279 948
= 127 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11278 11285
imp 11286 89
= 649 11274
imp 11288 89
all 11289
imp 11290 89
+ 11279 142
= 127 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
* 10785 127
s 11300
= 2095 11301
imp 11302 89
all 11303
imp 11304 89
* 1 11301
+ 11306 282
= 142 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11305 11312
imp 11313 89
= 7 11301
imp 11315 89
all 11316
imp 11317 89
+ 11306 5
= 142 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 11318 11324
imp 11325 89
imp 11326 6487
imp 11314 11327
* 10895 142
s 11329
= 184 11330
imp 11331 89
all 11332
imp 11333 89
* 1 11330
+ 11335 17
= 282 11336
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11334 11341
imp 11342 89
= 7 11330
imp 11344 89
all 11345
imp 11346 89
+ 11335 5
= 282 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11347 11353
imp 11354 89
imp 11355 119
imp 11343 11356
all 11357
= 184 471
imp 11359 89
all 11360
imp 11361 89
+ 11196 17
= 599 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11362 11368
imp 11369 89
imp 11204 119
imp 11370 11371
all 11372
all 11373
= 606 549
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 547 11379
imp 11380 89
= 606 704
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 703 11386
imp 11387 89
imp 11388 119
imp 11381 11389
all 11390
all 11391
all 11392
spec 717 17 2048
spec 11393 5 11394
spec 11374 648 11395
spec 11358 127 11396
spec 11328 2592 11397
mp 11299 11398 2048
= 2095 650
imp 11400 89
all 11401
imp 11402 89
= 2127 876
imp 11404 89
all 11405
imp 11406 89
* 876 127
s 11408
= 7 11409
imp 11410 89
all 11411
imp 11412 89
* 1 11409
+ 11414 5
= 142 11415
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 11413 11420
imp 11421 89
= 847 11301
imp 11423 89
all 11424
imp 11425 89
+ 11306 845
= 142 11427
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 11426 11432
imp 11433 89
imp 11422 11434
imp 11407 11435
imp 2526 11177
all 11437
spec 11438 142 2048
spec 11436 1 11439
spec 107 648 2048
mp 11403 11440 11441
mp 11077 11442 2048
mp 11287 11399 11443
mp 11057 11272 11444
intro 11445
mp 11060 11101 11446
intro 11447
mp 11100 2048 11448
intro 11449
gen 11450
mp 11079 11093 11451
intro 11452
dne 11453
intro 11454
mp 1005 2048 2048
intro 11456
intro 11457
mp 1007 2048 11458
intro 11459
dne 11460
mp 1005 11455 11461
intro 11462
mp 883 2048 2048
intro 11464
intro 11465
mp 1007 2048 11466
intro 11467
dne 11468
mp 883 11463 11469
intro 11470
mp 1008 2048 2048
intro 11472
intro 11473
mp 1010 2048 11474
intro 11475
dne 11476
mp 1008 11471 11477
intro 11478
mp 262 2048 2048
intro 11480
intro 11481
mp 1010 2048 11482
intro 11483
dne 11484
mp 262 11479 11485
intro 11486
mp 1011 11487 2048
mp 11063 2048 11488
intro 11489
gen 11490
mp 1013 2048 11491
intro 11492
dne 11493
mp 11056 2048 11494
intro 11495
gen 11496
mp 1016 2048 11497
intro 11498
dne 11499
intro 11500
gen 11501
gen 11502
gen 11503
mp 1079 11055 11504
intro 11505
= 649 8282
imp 11507 89
all 11508
imp 11509 89
+ 11153 142
= 127 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11510 11516
imp 11517 89
= 7 8282
imp 11519 89
all 11520
imp 11521 89
+ 11153 5
= 127 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11522 11528
imp 11529 89
imp 11530 4411
imp 11518 11531
= 184 8342
imp 11533 89
all 11534
imp 11535 89
* 1 8342
+ 11537 17
= 142 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11536 11543
imp 11544 89
= 7 8342
imp 11546 89
all 11547
imp 11548 89
+ 11537 5
= 142 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11557 119
imp 11545 11558
all 11559
= 599 549
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 547 11565
imp 11566 89
= 599 704
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 703 11572
imp 11573 89
imp 11574 119
imp 11567 11575
all 11576
all 11577
all 11578
spec 717 5 2048
spec 11579 1 11580
spec 715 0 11581
spec 11560 17 11582
spec 11532 51 11583
mp 978 11584 2048
mp 262 11585 2048
intro 11586
mp 978 2048 2048
intro 11588
intro 11589
mp 980 2048 11590
intro 11591
dne 11592
mp 978 11587 11593
intro 11594
mp 966 2048 2048
intro 11596
intro 11597
mp 980 2048 11598
intro 11599
dne 11600
mp 966 11595 11601
intro 11602
mp 981 2048 2048
intro 11604
intro 11605
mp 983 2048 11606
intro 11607
dne 11608
mp 981 11603 11609
intro 11610
mp 983 2048 11482
intro 11612
dne 11613
mp 262 11611 11614
intro 11615
mp 984 11616 2048
mp 8730 2048 11617
intro 11618
gen 11619
mp 986 2048 11620
intro 11621
dne 11622
mp 1401 2048 11623
intro 11624
gen 11625
mp 989 2048 11626
intro 11627
dne 11628
intro 11629
gen 11630
gen 11631
mp 993 11506 11632
intro 11633
imp 2613 927
imp 2434 11635
spec 934 127 7057
spec 11636 17 11637
mp 584 11638 2048
mp 1715 11639 2048
mp 503 3072 11640
mp 371 11641 2048
intro 11642
intro 11643
gen 11644
intro 11645
intro 11646
gen 11647
gen 11648
gen 11649
mp 947 11634 11650
intro 11651
= 3551 17
spec 6350 59 2048
* 282 69
= 11655 1
* 3250 5
= 11657 1
= 11657 64
refl 3298
law 11660
subst 11659 1688 127 2048 11661
subst 11658 341 17 2048 11662
= 1 11657
* 282 70
= 3251 11665
* 3259 1
* 599 59
= 11667 11668
all 11669
spec 86 142 2048
spec 11670 5 11671
spec 11666 1 11672
subst 11664 3298 3551 11673 11661
subst 11656 3298 17 11663 11674
mp 11653 11654 11675
intro 11676
mp 6352 2048 11677
intro 11678
gen 11679
mp 344 2048 11680
intro 11681
dne 11682
mp 2075 2048 11683
intro 11684
gen 11685
mp 344 2048 11686
intro 11687
dne 11688
intro 11689
intro 11690
gen 11691
gen 11692
gen 11693
mp 936 11652 11694
intro 11695
imp 1017 89
all 11697
imp 11698 89
imp 921 11699
all 11700
imp 990 89
all 11702
imp 11703 89
ind 921
spec 11702 51 2048
mp 317 11706 9390
intro 11707
mp 11704 11705 11708
imp 2557 89
all 11710
imp 11711 89
spec 11710 2832 2048
s 3095
+ 11714 1
= 11715 2532
imp 11716 89
all 11717
imp 11718 89
+ 2537 3095
= 17 11720
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
imp 11719 11725
imp 11726 89
imp 11727 89
imp 2529 11728
imp 11729 89
imp 11730 89
imp 262 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 1067 11739
s 5548
+ 11741 1
= 11742 889
imp 11743 89
all 11744
imp 11745 89
+ 894 5548
= 17 11747
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11746 11752
imp 11753 89
imp 11754 89
imp 2580 11755
imp 11756 89
imp 11757 89
imp 262 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 1139 11766
all 11767
spec 917 17 2048
spec 11768 5 11769
spec 11740 1 11770
mp 875 11771 2048
mp 914 11713 11772
intro 11773
mp 11712 2048 11774
intro 11775
gen 11776
mp 920 2048 11777
intro 11778
dne 11779
intro 11780
gen 11781
mp 11701 11709 11782
gen 11783
mp 923 11696 11784
intro 11785
s 3109
+ 11787 1
= 11788 2532
imp 11789 89
all 11790
imp 11791 89
+ 2537 3109
= 17 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11792 11798
imp 11799 89
imp 11800 89
imp 2529 11801
imp 11802 89
imp 11803 89
imp 262 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
s 3208
+ 11813 1
= 11814 10787
imp 11815 89
all 11816
imp 11817 89
+ 10792 3208
= 17 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11818 11824
imp 11825 89
imp 11826 89
imp 10784 11827
imp 11828 89
imp 11829 89
imp 262 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
= 7 468
imp 11839 89
all 11840
imp 11841 89
* 1 468
+ 11843 5
= 599 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 11842 11849
imp 11850 89
imp 11851 281
imp 10781 11852
all 11853
all 11854
imp 11855 89
imp 11826 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 615 281
imp 10891 11864
all 11865
all 11866
imp 11867 89
imp 10910 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
= 810 779
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
imp 776 11881
imp 11882 89
imp 11883 281
imp 770 11884
all 11885
all 11886
imp 11887 89
imp 766 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
all 11896
all 11897
spec 802 5 2048
spec 11898 1 11899
spec 800 386 11900
spec 11876 1920 11901
* 599 777
s 11903
+ 11904 1
= 11905 10897
imp 11906 89
all 11907
imp 11908 89
+ 10902 11903
= 17 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11909 11915
imp 11916 89
imp 11917 89
imp 10894 11918
imp 11919 89
imp 11920 89
imp 262 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
s 2221
= 184 11930
imp 11931 89
all 11932
imp 11933 89
imp 11934 2326
all 11935
all 11936
* 606 810
s 11938
+ 11939 1
s 2229
* 11941 5
s 11942
= 11940 11943
imp 11944 89
all 11945
imp 11946 89
* 1 11943
+ 11948 11938
= 17 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11947 11954
imp 11955 89
imp 11956 89
imp 11937 11957
imp 11958 89
imp 11959 89
imp 262 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
= 127 255
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 253 11973
imp 11974 89
= 282 2268
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 2267 11980
imp 11981 89
imp 11086 11982
imp 10891 11983
all 11984
all 11985
= 127 11910
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11909 11991
imp 11992 89
imp 11993 89
imp 11986 11994
imp 11995 89
imp 11996 89
imp 11975 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
spec 11966 5 2048
spec 12000 1 2048
= 247 8342
imp 12005 89
all 12006
imp 12007 89
+ 11537 51
= 142 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 12008 12014
imp 12015 89
= 319 876
imp 12017 89
all 12018
imp 12019 89
= 319 2159
imp 12021 89
all 12022
imp 12023 89
* 51 142
s 12025
= 7 12026
imp 12027 89
all 12028
imp 12029 89
* 1 12026
+ 12031 5
= 282 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12030 12037
imp 12038 89
imp 12039 11530
imp 12024 12040
spec 11854 0 2048
spec 12041 51 12042
spec 323 282 2048
mp 12020 12043 12044
mp 12016 12045 2048
mp 262 2048 12046
= 5 606
imp 12048 89
* 286 282
s 12050
= 1112 12051
imp 12052 89
all 12053
imp 12054 89
* 1 12051
+ 12056 1110
= 599 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12055 12062
imp 12063 89
= 8777 2229
imp 12065 89
all 12066
imp 12067 89
= 1383 9568
imp 12069 89
all 12070
imp 12071 89
* 1382 599
s 12073
= 7 12074
imp 12075 89
all 12076
imp 12077 89
* 1 12074
+ 12079 5
= 606 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12078 12085
imp 12086 89
* 1382 142
s 12088
= 7 12089
imp 12090 89
all 12091
imp 12092 89
* 1 12089
+ 12094 5
= 282 12095
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 12093 12100
imp 12101 89
imp 12087 12102
imp 12072 12103
imp 786 11851
imp 11934 12105
all 12106
spec 12107 6 2048
spec 12104 5875 12108
= 1383 6
imp 12110 89
all 12111
imp 12112 89
imp 3756 12113
spec 190 6 2048
spec 12114 606 12115
mp 1190 12116 2048
mp 12068 12109 12117
* 386 599
s 12119
= 7 12120
imp 12121 89
all 12122
imp 12123 89
* 1 12120
+ 12125 5
= 606 12126
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
imp 12124 12131
imp 12132 89
= 2263 12074
imp 12134 89
all 12135
imp 12136 89
+ 12079 2261
= 606 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12133 12145
imp 4493 12146
* 286 606
s 12148
= 2313 12149
imp 12150 89
all 12151
imp 12152 89
* 1 12149
+ 12154 2311
= 777 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12153 12160
imp 12161 89
imp 786 12162
imp 2225 12163
all 12164
spec 12165 5 2048
spec 12147 1 12166
mp 1190 12167 2048
all 12107
s 2310
= 184 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 820
all 12175
all 12176
= 752 9568
imp 12178 89
all 12179
imp 12180 89
imp 711 12133
imp 12181 12182
imp 12177 12183
s 9412
= 184 12185
imp 12186 89
all 12187
imp 12188 89
* 183 810
s 12190
= 7 12191
imp 12192 89
all 12193
imp 12194 89
* 1 12191
+ 12196 5
= 2221 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 12195 12202
imp 12203 89
imp 12204 786
imp 12189 12205
all 12206
all 12207
imp 11851 786
imp 11934 12209
imp 12208 12210
all 12211
* 183 2221
s 12213
= 7 12214
imp 12215 89
all 12216
imp 12217 89
* 1 12214
+ 12219 5
= 2310 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12218 12225
imp 12226 89
imp 12227 819
imp 598 12228
all 12229
all 12230
imp 615 819
imp 827 12232
imp 12231 12233
all 12234
all 12235
* 183 2310
s 12237
= 7 12238
imp 12239 89
all 12240
imp 12241 89
* 1 12238
+ 12243 5
= 9412 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12242 12249
imp 12250 89
= 2221 608
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 605 12256
imp 12257 89
imp 12251 12258
imp 598 12259
all 12260
all 12261
= 777 730
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 728 12267
imp 12268 89
imp 12269 12204
imp 827 12270
imp 12262 12271
all 12272
all 12273
all 12274
* 183 9412
s 12276
= 7 12277
imp 12278 89
all 12279
imp 12280 89
* 1 12277
+ 12282 5
= 9548 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12281 12288
imp 12289 89
imp 12290 615
imp 598 12291
all 12292
all 12293
imp 834 12227
imp 827 12295
imp 12294 12296
all 12297
all 12298
all 12299
all 12300
= 9623 812
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 809 12306
imp 12307 89
imp 12308 615
imp 598 12309
all 12310
all 12311
= 9412 608
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 605 12317
imp 12318 89
imp 834 12319
imp 827 12320
imp 12312 12321
all 12322
all 12323
all 12324
all 12325
all 12326
spec 843 282 2048
spec 12327 142 12328
spec 12301 127 12329
spec 12275 17 12330
spec 12236 2159 12331
spec 12212 5 12332
spec 12184 1 12333
mp 12169 12334 2048
mp 10781 12335 2048
mp 281 12336 2048
mp 11851 12168 12337
mp 12064 12118 12338
intro 12339
= 25 777
imp 12341 89
all 12342
imp 12343 89
imp 1801 3756
imp 136 12345
spec 225 5 2048
spec 12346 606 12347
spec 7268 606 7269
mp 10781 12349 2048
mp 12344 12348 12350
mp 12049 12351 2048
mp 1190 12340 12352
mp 1124 2048 12353
intro 12354
* 17 2221
s 12356
+ 12357 1
* 8843 142
s 12359
= 12358 12360
imp 12361 89
all 12362
imp 12363 89
* 1 12360
+ 12365 12356
= 282 12366
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
imp 12364 12371
imp 12372 89
subst 1487 5 606 2048 3365
s 9568
* 12375 142
s 12376
= 2263 12377
imp 12378 89
all 12379
imp 12380 89
* 1 12377
+ 12382 2261
= 282 12383
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 12381 12388
imp 12389 89
* 2229 127
s 12391
= 7 12392
imp 12393 89
all 12394
imp 12395 89
* 1 12392
+ 12397 5
= 142 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12396 12403
imp 12404 89
= 4785 12392
imp 12406 89
all 12407
imp 12408 89
+ 12397 606
= 142 12410
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
imp 12409 12415
imp 12416 89
+ 2229 1
* 9568 142
s 12419
= 12418 12420
imp 12421 89
all 12422
imp 12423 89
* 1 12420
+ 12425 777
= 282 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12424 12431
imp 12432 89
= 7 12420
imp 12434 89
all 12435
imp 12436 89
+ 12425 5
= 282 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12437 12443
imp 12444 89
imp 12445 4818
imp 12433 12446
* 11930 282
s 12448
= 184 12449
imp 12450 89
all 12451
imp 12452 89
* 1 12449
+ 12454 17
= 599 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
= 7 12449
imp 12463 89
all 12464
imp 12465 89
+ 12454 5
= 599 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12466 12472
imp 12473 89
imp 12474 119
imp 12462 12475
all 12476
= 184 12120
imp 12478 89
all 12479
imp 12480 89
+ 12125 17
= 606 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12481 12487
imp 12488 89
imp 12133 119
imp 12489 12490
all 12491
all 12492
= 777 549
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 547 12498
imp 12499 89
= 777 704
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 703 12505
imp 12506 89
imp 12507 119
imp 12500 12508
all 12509
all 12510
all 12511
spec 717 127 2048
spec 12512 17 12513
spec 12493 606 12514
spec 12477 599 12515
spec 12447 1 12516
* 2229 282
s 12518
= 4785 12519
imp 12520 89
all 12521
imp 12522 89
* 1 12519
+ 12524 606
= 599 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12523 12530
imp 12531 89
= 12418 2229
imp 12533 89
all 12534
imp 12535 89
+ 9568 1
= 12537 9568
imp 12538 89
all 12539
imp 12540 89
* 9568 599
s 12542
= 7 12543
imp 12544 89
all 12545
imp 12546 89
* 1 12543
+ 12548 5
= 606 12549
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
imp 12547 12554
imp 12555 89
imp 12556 12445
imp 12541 12557
spec 12107 606 2048
spec 12558 599 12559
spec 107 2159 2048
mp 12536 12560 12561
mp 12532 12562 2048
mp 12417 12517 12563
= 184 512
imp 12565 89
all 12566
imp 12567 89
* 1 512
+ 12569 17
= 282 12570
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 12568 12575
imp 12576 89
subst 12577 5 606 2048 2048
mp 12405 12564 12578
subst 12390 599 1 12579 2048
subst 12373 606 5 12374 12580
mp 1124 2048 12581
intro 12582
mp 12049 12355 12583
intro 12584
dne 12585
intro 12586
intro 12587
gen 12588
gen 12589
mp 10784 2048 12590
mp 11826 12591 2048
intro 12592
mp 11829 12047 12593
intro 12594
mp 11832 12004 12595
intro 12596
mp 12002 12003 12597
intro 12598
intro 12599
mp 11855 2048 2048
intro 12601
intro 12602
mp 11857 2048 12603
intro 12604
dne 12605
mp 11855 12600 12606
intro 12607
mp 11826 2048 2048
intro 12609
intro 12610
mp 11857 2048 12611
intro 12612
dne 12613
mp 11826 12608 12614
intro 12615
mp 11858 12616 2048
mp 11968 2048 12617
intro 12618
gen 12619
mp 11860 2048 12620
intro 12621
dne 12622
mp 11929 2048 12623
intro 12624
gen 12625
mp 11863 11902 12626
intro 12627
dne 12628
intro 12629
mp 766 2048 2048
intro 12631
intro 12632
mp 865 2048 12633
intro 12634
dne 12635
mp 766 12630 12636
intro 12637
mp 863 2048 2048
intro 12639
intro 12640
mp 865 2048 12641
intro 12642
dne 12643
mp 863 12638 12644
intro 12645
mp 866 2048 2048
intro 12647
intro 12648
mp 868 2048 12649
intro 12650
dne 12651
mp 866 12646 12652
intro 12653
mp 868 2048 11482
intro 12655
dne 12656
mp 262 12654 12657
intro 12658
mp 869 12659 2048
mp 11838 2048 12660
intro 12661
gen 12662
mp 871 2048 12663
intro 12664
dne 12665
mp 11812 2048 12666
intro 12667
gen 12668
mp 874 2048 12669
intro 12670
dne 12671
intro 12672
gen 12673
gen 12674
gen 12675
mp 918 11786 12676
intro 12677
* 386 606
s 12679
= 7 12680
imp 12681 89
all 12682
imp 12683 89
* 1 12680
+ 12685 5
= 777 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 12684 12691
imp 12692 89
imp 12693 89
all 12694
imp 819 89
all 12696
imp 12697 89
= 2221 274
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 272 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
all 12708
spec 423 599 2048
spec 12709 282 12710
spec 12698 5 12711
= 184 12680
imp 12713 89
all 12714
imp 12715 89
+ 12685 17
= 777 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12716 12722
imp 12723 89
* 648 777
s 12725
= 7 12726
imp 12727 89
all 12728
imp 12729 89
* 1 12726
+ 12731 5
= 810 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 12730 12737
imp 12738 89
* 648 599
s 12740
= 184 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 17
= 606 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
= 7 12741
imp 12755 89
all 12756
imp 12757 89
+ 12746 5
= 606 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12758 12764
imp 12765 89
imp 12766 119
imp 12754 12767
* 650 606
s 12769
= 184 12770
imp 12771 89
all 12772
imp 12773 89
* 1 12770
+ 12775 17
= 777 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12774 12781
imp 12782 89
= 7 12770
imp 12784 89
all 12785
imp 12786 89
+ 12775 5
= 777 12788
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 12787 12793
imp 12794 89
imp 12795 119
imp 12783 12796
all 12797
* 386 777
s 12799
= 184 12800
imp 12801 89
all 12802
imp 12803 89
* 1 12800
+ 12805 17
= 810 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12804 12811
imp 12812 89
= 7 12800
imp 12814 89
all 12815
imp 12816 89
+ 12805 5
= 810 12818
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 12817 12823
imp 12824 89
imp 12825 119
imp 12813 12826
all 12827
all 12828
= 2221 549
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 547 12834
imp 12835 89
= 2221 704
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 703 12841
imp 12842 89
imp 12843 119
imp 12836 12844
all 12845
all 12846
all 12847
spec 717 282 2048
spec 12848 142 12849
spec 12829 17 12850
spec 12798 1 12851
spec 12768 5 12852
= 649 282
imp 12854 89
all 12855
imp 12856 89
imp 12739 12766
imp 12857 12858
imp 770 12205
all 12860
spec 12861 17 2048
spec 12859 1 12862
mp 8153 12863 2048
mp 12693 12864 2048
mp 11204 12853 12865
mp 11370 12866 2048
subst 12739 1 5 12867 2048
mp 12724 2048 12868
intro 12869
gen 12870
mp 12695 12712 12871
intro 12872
dne 12873
intro 12874
intro 12875
intro 12876
gen 12877
gen 12878
gen 12879
gen 12880
gen 12881
gen 12882
gen 12883
mp 844 12678 12884
intro 12885
imp 451 371
imp 332 12887
all 12888
+ 282 17
+ 12890 1
= 12891 5
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
imp 12889 12896
imp 12897 89
imp 12898 89
imp 332 12899
imp 12900 89
imp 12901 89
all 12902
+ 599 127
+ 12904 1
= 12905 5
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 374 12910
imp 12911 89
imp 12912 89
imp 332 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
spec 384 128 2048
spec 12918 5 12919
imp 819 281
imp 1021 12921
all 12922
all 12923
imp 12924 89
imp 1091 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 786 737
imp 770 12934
all 12935
all 12936
imp 12937 89
all 12938
= 8 282
imp 12940 89
all 12941
imp 12942 89
imp 12943 371
imp 332 12944
all 12945
imp 819 737
imp 1021 12947
all 12948
all 12949
imp 12950 89
all 12951
imp 12952 89
imp 4685 12953
imp 12946 12954
imp 332 12955
= 6102 5
imp 12957 89
all 12958
imp 12959 89
imp 12204 737
imp 598 12961
all 12962
all 12963
imp 12964 89
all 12965
imp 12966 89
imp 12960 12967
imp 374 12968
imp 332 12969
all 12970
= 2310 608
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 605 12976
imp 12977 89
imp 12978 737
imp 598 12979
all 12980
all 12981
imp 12982 89
all 12983
imp 12984 89
imp 11249 12985
imp 374 12986
imp 332 12987
all 12988
all 12989
spec 750 142 2048
spec 12990 127 12991
spec 12971 17 12992
spec 12956 1 12993
mp 332 12994 2048
mp 12889 12995 2048
= 4676 12890
imp 12997 89
all 12998
imp 12999 89
= 4681 12904
imp 13001 89
all 13002
imp 13003 89
imp 12909 4685
imp 13004 13005
= 6102 17
imp 13007 89
all 13008
imp 13009 89
imp 123 12960
imp 13010 13011
all 13012
spec 140 142 2048
spec 13013 6249 13014
spec 13006 1 13015
= 6249 6249
spec 12998 5 2048
refl 6249
law 13019
mp 13017 13018 13020
intro 13021
mp 13000 13016 13022
mp 12895 13023 2048
mp 6466 12996 13024
= 2095 1195
imp 13026 89
all 13027
imp 13028 89
+ 1200 282
= 17 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 13029 13035
imp 13036 89
imp 12204 281
imp 1190 13038
all 13039
all 13040
imp 13041 89
imp 13037 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
s 8404
= 649 13051
imp 13052 89
all 13053
imp 13054 89
* 1 13051
+ 13056 142
= 5 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13055 13062
imp 13063 89
= 142 11844
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 11842 13069
imp 13070 89
= 127 11844
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 11842 13076
imp 13077 89
imp 13071 13078
imp 1021 13079
all 13080
all 13081
imp 13082 89
imp 13064 13083
imp 13084 89
imp 13085 89
all 13086
imp 12943 503
imp 332 13088
all 13089
imp 4689 584
imp 332 13091
all 13092
* 876 142
s 13094
= 184 13095
imp 13096 89
all 13097
imp 13098 89
* 1 13095
+ 13100 17
= 5 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 13099 13106
imp 13107 89
= 282 608
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 605 13113
imp 13114 89
imp 13115 622
imp 1190 13116
all 13117
all 13118
imp 13119 89
imp 13108 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 367 13125
imp 13093 13126
imp 580 13127
imp 367 455
imp 332 13129
all 13130
= 5 11363
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
imp 11362 13136
imp 13137 89
= 599 779
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 776 13143
imp 13144 89
= 127 779
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 776 13150
imp 13151 89
imp 13145 13152
imp 598 13153
all 13154
all 13155
imp 13156 89
imp 13138 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 451 13162
imp 13131 13163
imp 447 13164
all 13165
spec 638 1 2048
spec 637 5 13167
spec 13166 127 13168
spec 13128 17 13169
mp 328 13170 2048
mp 13090 13171 2048
= 12905 17
imp 13173 89
all 13174
imp 13175 89
= 128 12904
imp 13177 89
all 13178
imp 13179 89
+ 606 142
= 143 13181
imp 13182 89
all 13183
imp 13184 89
+ 13181 1
= 13186 5
imp 13187 89
all 13188
imp 13189 89
imp 13190 722
imp 13185 13191
spec 9251 12890 9252
spec 13192 5 13193
+ 17 282
= 13195 12890
spec 13178 282 2048
spec 5902 282 5903
mp 13196 13197 13198
intro 13199
mp 13180 13194 13200
mp 13176 13201 2048
mp 132 13172 13202
= 2127 2161
imp 13204 89
all 13205
imp 13206 89
+ 2166 599
= 17 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13207 13213
imp 13214 89
imp 12227 281
imp 2155 13216
all 13217
all 13218
imp 13219 89
imp 13215 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
spec 13226 1 2048
imp 819 13078
imp 1021 13230
all 13231
all 13232
imp 13233 89
imp 13064 13234
imp 13235 89
spec 13045 17 2048
mp 13064 2048 2048
= 282 12126
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 12124 13243
imp 13244 89
= 142 12126
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 12124 13250
imp 13251 89
imp 13245 13252
imp 4467 13253
= 282 779
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 776 13259
imp 13260 89
imp 13145 13261
imp 2155 13262
all 13263
spec 13264 5 2048
spec 13254 1 13265
mp 1021 13266 2048
* 386 810
s 13268
= 7 13269
imp 13270 89
all 13271
imp 13272 89
* 1 13269
+ 13274 5
= 2221 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
imp 13282 13245
imp 4467 13283
imp 12227 13145
imp 2155 13285
all 13286
spec 13287 5 2048
spec 13284 1 13288
mp 1021 13289 2048
mp 819 13290 2048
mp 13071 13267 13291
intro 13292
intro 13293
gen 13294
gen 13295
mp 13233 13238 13296
intro 13297
mp 13236 13237 13298
intro 13299
mp 13047 13229 13300
intro 13301
intro 13302
mp 13082 2048 2048
intro 13304
intro 13305
mp 13084 2048 13306
intro 13307
dne 13308
mp 13082 13303 13309
intro 13310
intro 13238
intro 13312
mp 13084 2048 13313
intro 13314
dne 13315
mp 13064 13311 13316
intro 13317
mp 13085 13318 2048
mp 13228 2048 13319
intro 13320
gen 13321
mp 13087 13203 13322
intro 13323
dne 13324
mp 13050 2048 13325
intro 13326
gen 13327
mp 12939 13025 13328
intro 13329
dne 13330
intro 13331
mp 12895 2048 2048
intro 13333
intro 13334
mp 12897 2048 13335
intro 13336
dne 13337
mp 12895 13332 13338
intro 13339
mp 12889 2048 2048
intro 13341
intro 13342
mp 12897 2048 13343
intro 13344
dne 13345
mp 12889 13340 13346
intro 13347
mp 12898 2048 2048
intro 13349
intro 13350
mp 12900 2048 13351
intro 13352
dne 13353
mp 12898 13348 13354
intro 13355
mp 332 2048 2048
intro 13357
intro 13358
mp 12900 2048 13359
intro 13360
dne 13361
mp 332 13356 13362
intro 13363
mp 12901 13364 2048
mp 12933 2048 13365
intro 13366
gen 13367
mp 12903 12920 13368
intro 13369
dne 13370
gen 13371
gen 13372
gen 13373
gen 13374
mp 803 12886 13375
intro 13376
imp 786 13078
imp 1843 13378
all 13379
all 13380
imp 13381 89
all 13382
imp 13383 89
imp 367 13384
all 13385
spec 13385 5 2048
mp 3621 13387 3647
intro 13388
= 184 648
imp 13390 89
all 13391
imp 13392 89
imp 13393 13378
all 13394
all 13395
imp 13396 89
all 13397
imp 13398 89
imp 510 13399
imp 13385 13400
all 13401
= 2 17
imp 13403 89
all 13404
imp 13405 89
imp 266 738
all 13407
all 13408
imp 13409 89
all 13410
imp 13411 89
imp 13406 13412
ind 13385
= 0 274
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 272 13419
imp 13420 89
imp 11851 13421
imp 266 13422
all 13423
all 13424
spec 13410 0 2048
= 752 0
imp 13427 89
all 13428
imp 13429 89
imp 112 3756
imp 13430 13431
spec 7739 0 7740
spec 13432 5 13433
mp 266 13434 2048
spec 112 5 2048
mp 13406 13435 13436
mp 8210 8211 13437
intro 13438
dne 13439
intro 13440
intro 13441
gen 13442
gen 13443
mp 13425 13426 13444
intro 13445
intro 13446
mp 13413 13414 13447
mp 367 2048 2048
= 184 650
imp 13450 89
all 13451
imp 13452 89
imp 819 622
imp 13453 13454
all 13455
all 13456
imp 13457 89
all 13458
imp 13459 89
imp 12133 89
all 13461
imp 786 89
all 13463
imp 13464 89
= 810 274
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 272 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
all 13475
spec 423 282 2048
spec 13476 142 13477
spec 13465 5 13478
imp 12204 13152
imp 880 13480
all 13481
all 13482
imp 13483 89
all 13484
imp 13485 89
* 648 282
s 13487
= 184 13488
imp 13489 89
all 13490
imp 13491 89
* 1 13488
+ 13493 17
= 5 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13492 13499
imp 13500 89
imp 13261 13152
imp 770 13502
all 13503
all 13504
imp 13505 89
imp 13501 13506
imp 13507 89
imp 13508 89
all 13509
imp 12943 1905
imp 332 13511
all 13512
* 650 599
s 13514
= 184 13515
imp 13516 89
all 13517
imp 13518 89
* 1 13515
+ 13520 17
= 5 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13519 13526
imp 13527 89
= 599 812
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 809 13533
imp 13534 89
= 127 812
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 809 13540
imp 13541 89
imp 13535 13542
imp 1021 13543
all 13544
all 13545
imp 13546 89
imp 13528 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 12943 13552
imp 13513 13553
imp 2123 13554
imp 367 2643
imp 332 13556
all 13557
= 5 12717
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 12716 13563
imp 13564 89
= 606 12197
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 12195 13570
imp 13571 89
= 127 12197
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 12195 13577
imp 13578 89
imp 13572 13579
imp 598 13580
all 13581
all 13582
imp 13583 89
imp 13565 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 4689 13589
imp 13558 13590
imp 2193 13591
all 13592
= 777 608
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 605 13598
imp 13599 89
imp 13600 622
imp 598 13601
all 13602
all 13603
imp 13604 89
imp 594 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 367 13610
imp 587 13611
imp 580 13612
all 13613
all 13614
spec 638 5 2048
spec 13615 127 13616
spec 13593 17 13617
spec 13555 1 13618
mp 447 13619 2048
= 8 606
imp 13621 89
all 13622
imp 13623 89
imp 13624 1905
imp 332 13625
spec 13626 1 2048
mp 332 13627 2048
= 143 599
imp 13629 89
all 13630
imp 13631 89
imp 6466 123
imp 3727 13633
spec 140 1 2048
spec 139 127 13635
spec 13634 282 13636
mp 451 13637 2048
mp 13632 13638 2048
mp 4689 13628 13639
intro 13640
intro 13641
gen 13642
mp 458 13620 13643
= 6102 142
imp 13645 89
all 13646
imp 13647 89
imp 11249 123
imp 12344 13649
spec 139 599 13635
spec 13650 127 13651
* 648 606
s 13653
= 7 13654
imp 13655 89
all 13656
imp 13657 89
* 1 13654
+ 13659 5
= 777 13660
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13658 13665
imp 13666 89
= 8 777
imp 13668 89
all 13669
imp 13670 89
imp 13667 13671
= 8 810
imp 13673 89
all 13674
imp 13675 89
imp 819 13676
all 13677
= 8 2221
imp 13679 89
all 13680
imp 13681 89
imp 12705 13682
all 13683
all 13684
spec 643 599 2048
spec 13685 282 13686
spec 13678 17 13687
spec 13672 1 13688
mp 12133 13689 2048
mp 13624 13652 13690
mp 13648 13691 2048
mp 451 13644 13692
imp 12227 13542
imp 2526 13694
all 13695
all 13696
imp 13697 89
all 13698
imp 13699 89
spec 13698 1 2048
= 5 282
imp 13702 89
= 752 606
imp 13704 89
all 13705
imp 13706 89
= 599 12818
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 12817 13712
imp 13713 89
= 142 12818
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 12817 13719
imp 13720 89
imp 13714 13721
imp 13707 13722
= 282 12197
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 12195 13728
imp 13729 89
imp 13572 13730
imp 1190 13731
all 13732
spec 13733 5 2048
spec 13723 1 13734
mp 770 13735 2048
* 386 2221
s 13737
= 7 13738
imp 13739 89
all 13740
imp 13741 89
* 1 13738
+ 13743 5
= 2310 13744
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 13742 13749
imp 13750 89
imp 13751 13714
imp 13707 13752
imp 12251 13572
imp 1190 13754
all 13755
spec 13756 5 2048
spec 13753 1 13757
mp 770 13758 2048
mp 12204 13759 2048
mp 13261 13736 13760
intro 13761
spec 12346 282 12347
spec 7268 282 7269
mp 880 13764 2048
mp 3732 13763 13765
mp 13703 13766 2048
mp 770 13762 13767
mp 13152 2048 13768
intro 13769
* 6 777
s 13771
= 184 13772
imp 13773 89
all 13774
imp 13775 89
* 1 13772
+ 13777 17
= 142 13778
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 13776 13783
imp 13784 89
subst 1487 5 282 2048 3365
* 876 810
s 13787
= 7 13788
imp 13789 89
all 13790
imp 13791 89
* 1 13788
+ 13793 5
= 2221 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13792 13799
imp 13800 89
* 2159 777
s 13802
= 7 13803
imp 13804 89
all 13805
imp 13806 89
* 1 13803
+ 13808 5
= 142 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 13807 13814
imp 13815 89
= 649 13788
imp 13817 89
all 13818
imp 13819 89
+ 13793 142
= 2221 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13820 13826
imp 13827 89
* 2159 2221
s 13829
= 2095 13830
imp 13831 89
all 13832
imp 13833 89
* 1 13830
+ 13835 282
= 2310 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13834 13841
imp 13842 89
= 7 13830
imp 13844 89
all 13845
imp 13846 89
+ 13835 5
= 2310 13848
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 13847 13853
imp 13854 89
imp 13855 6487
imp 13843 13856
* 2229 2310
s 13858
= 184 13859
imp 13860 89
all 13861
imp 13862 89
* 1 13859
+ 13864 17
= 9412 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13863 13870
imp 13871 89
= 7 13859
imp 13873 89
all 13874
imp 13875 89
+ 13864 5
= 9412 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13876 13882
imp 13883 89
imp 13884 119
imp 13872 13885
all 13886
* 386 9412
s 13888
= 184 13889
imp 13890 89
all 13891
imp 13892 89
* 1 13889
+ 13894 17
= 9548 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13893 13900
imp 13901 89
= 7 13889
imp 13903 89
all 13904
imp 13905 89
+ 13894 5
= 9548 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13914 119
imp 13902 13915
all 13916
all 13917
= 9623 549
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 547 13923
imp 13924 89
= 9623 704
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
imp 703 13930
imp 13931 89
imp 13932 119
imp 13925 13933
all 13934
all 13935
all 13936
spec 717 810 2048
spec 13937 777 13938
spec 13918 282 13939
spec 13887 127 13940
spec 13857 1 13941
mp 13828 13942 2048
mp 13801 13943 2048
subst 13816 127 1 13944 2048
intro 13945
* 6 2221
s 13947
= 184 13948
imp 13949 89
all 13950
imp 13951 89
* 1 13948
+ 13953 17
= 2310 13954
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 13952 13959
imp 13960 89
refl 282
law 13962
subst 2644 282 5 13786 13963
subst 13961 5 282 13964 2048
mp 13801 13946 13965
subst 13785 282 5 13786 13966
mp 13152 2048 13967
intro 13968
mp 13703 13770 13969
intro 13970
dne 13971
intro 13972
intro 13973
gen 13974
gen 13975
mp 13483 13701 13976
intro 13977
intro 13978
mp 13505 2048 2048
intro 13980
intro 13981
mp 13507 2048 13982
intro 13983
dne 13984
mp 13505 13979 13985
intro 13986
mp 13501 2048 2048
intro 13988
intro 13989
mp 13507 2048 13990
intro 13991
dne 13992
mp 13501 13987 13993
intro 13994
mp 13508 13995 2048
mp 13700 2048 13996
intro 13997
gen 13998
mp 13510 13693 13999
intro 14000
dne 14001
mp 13486 2048 14002
intro 14003
gen 14004
mp 13462 13479 14005
intro 14006
dne 14007
mp 13460 2048 14008
intro 14009
gen 14010
mp 13383 13449 14011
intro 14012
dne 14013
intro 14014
imp 201 123
imp 8901 14016
spec 139 208 13635
spec 14017 17 14018
spec 117 1 2048
mp 117 14019 14020
mp 510 14021 2048
mp 367 14015 14022
intro 14023
intro 14024
gen 14025
mp 13402 13448 14026
mp 13386 13389 14027
intro 14028
intro 14029
intro 14030
gen 14031
gen 14032
gen 14033
gen 14034
mp 751 13377 14035
intro 14036
+ 557 5
= 14038 282
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 703 14043
imp 14044 89
+ 557 17
= 14046 282
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 547 14051
imp 14052 89
= 752 13488
imp 14054 89
all 14055
imp 14056 89
* 13488 1
+ 14058 127
= 14059 599
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14057 14064
imp 14065 89
= 7 13488
imp 14067 89
all 14068
imp 14069 89
+ 14058 5
= 14071 599
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14070 14076
imp 14077 89
imp 14078 1800
imp 14066 14079
* 13515 1
+ 14081 17
= 14082 606
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 13519 14087
imp 14088 89
= 7 13515
imp 14090 89
all 14091
imp 14092 89
+ 14081 5
= 14094 606
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14093 14099
imp 14100 89
imp 14101 119
imp 14089 14102
all 14103
= 674 777
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
imp 673 14109
imp 14110 89
= 392 777
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 390 14116
imp 14117 89
imp 14118 119
imp 14111 14119
all 14120
all 14121
spec 693 142 2048
spec 14122 267 14123
spec 14104 5 14124
spec 14080 1 14125
+ 13493 5
= 599 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14070 14132
imp 14133 89
imp 14134 14078
* 601 1
+ 14136 5
= 14137 606
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 605 14142
imp 14143 89
imp 615 14144
all 14145
= 777 274
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 272 14151
imp 14152 89
= 406 777
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 272 14158
imp 14159 89
imp 14153 14160
all 14161
all 14162
spec 698 142 2048
spec 14163 127 14164
spec 14146 17 14165
spec 14135 5 14166
mp 556 14167 2048
mp 14053 14126 14168
spec 14135 1 14166
mp 711 14170 2048
mp 14045 14169 14171
intro 14172
intro 14173
gen 14174
gen 14175
gen 14176
gen 14177
gen 14178
mp 718 14037 14179
intro 14180
mp 272 2048 2048
intro 14182
intro 14183
mp 280 2048 14184
intro 14185
dne 14186
mp 272 2048 14187
mp 278 2048 2048
intro 14189
intro 14190
mp 280 2048 14191
intro 14192
dne 14193
spec 14048 1 2048
* 515 5
+ 14196 17
= 14197 1
subst 2629 142 274 2048 4821
= 14197 42
= 557 548
spec 66 268 2048
spec 14201 1 14202
refl 406
law 14204
subst 14200 405 273 14203 14205
subst 14198 274 142 14199 14206
mp 407 14195 14207
intro 14208
mp 14050 2048 14209
intro 14210
gen 14211
mp 277 14194 14212
intro 14213
dne 14214
mp 410 14188 14215
intro 14216
intro 14217
gen 14218
gen 14219
gen 14220
gen 14221
mp 699 14181 14222
intro 14223
imp 660 89
all 14225
+ 655 17
= 656 14227
= 4807 5901
= 142 127
imp 14229 14230
spec 4813 17 4814
spec 14231 655 14232
+ 7633 142
= 14234 1
= 599 1
* 650 1
+ 14237 127
+ 7633 127
= 14238 14239
= 752 650
imp 14241 89
all 14242
imp 14243 89
= 649 876
imp 14245 89
all 14246
imp 14247 89
+ 1041 127
= 14249 599
+ 14237 142
= 14251 599
imp 14252 219
imp 14250 14253
imp 14248 14254
= 2095 2159
imp 14256 89
all 14257
imp 14258 89
+ 1194 142
= 14260 606
* 876 1
+ 14262 282
= 14263 606
imp 14264 219
imp 14261 14265
imp 14259 14266
all 14267
= 2127 2229
imp 14269 89
all 14270
imp 14271 89
+ 2160 282
= 14273 777
* 2159 1
+ 14275 17
= 14276 777
imp 14277 219
imp 14274 14278
imp 14272 14279
all 14280
all 14281
= 649 9568
imp 14283 89
all 14284
imp 14285 89
+ 2230 127
= 14287 810
* 2229 1
+ 14289 17
= 14290 810
imp 14291 219
imp 14288 14292
imp 14286 14293
all 14294
all 14295
all 14296
all 4741
spec 668 282 2048
spec 14298 142 14299
spec 14297 17 14300
spec 14282 127 14301
spec 14268 1 14302
spec 14255 5 14303
mp 14244 14304 2048
mp 660 14305 2048
mp 657 14306 2048
mp 123 6998 14307
= 2095 876
imp 14309 89
all 14310
imp 14311 89
= 14234 599
= 14238 599
imp 14314 367
imp 14313 14315
imp 14312 14316
= 2127 2159
imp 14318 89
all 14319
imp 14320 89
+ 1194 282
= 14322 606
+ 14262 142
= 14324 606
imp 14325 219
imp 14323 14326
imp 14321 14327
all 14328
= 4785 2229
imp 14330 89
all 14331
imp 14332 89
+ 2160 599
= 14334 777
imp 14335 14278
imp 14333 14336
all 14337
all 14338
spec 14297 127 14300
spec 14339 17 14340
spec 14329 5 14341
spec 14317 1 14342
mp 654 14343 2048
mp 657 14344 2048
mp 660 14345 2048
mp 219 14308 14346
subst 1487 5 1 14347 3365
subst 1283 1 5 14348 2401
refl 14227
law 14350
subst 14240 5 1 14349 14351
= 1 14249
refl 659
law 14354
subst 14353 659 282 2048 14355
subst 14236 659 14227 14352 14356
subst 14235 282 14227 14357 2048
mp 14228 14233 14358
mp 10943 2048 14359
intro 14360
gen 14361
mp 14226 2048 14362
intro 14363
dne 14364
mp 37 2048 14365
intro 14366
gen 14367
mp 677 2048 14368
intro 14369
dne 14370
intro 14371
mp 685 2048 2048
intro 14373
intro 14374
mp 687 2048 14375
intro 14376
dne 14377
mp 685 14372 14378
intro 14379
mp 390 2048 2048
intro 14381
intro 14382
mp 687 2048 14383
intro 14384
dne 14385
mp 390 14380 14386
intro 14387
mp 688 14388 2048
intro 14389
mp 678 2048 2048
intro 14391
intro 14392
mp 680 2048 14393
intro 14394
dne 14395
mp 678 14390 14396
intro 14397
intro 6909
intro 14399
mp 680 2048 14400
intro 14401
dne 14402
mp 673 14398 14403
intro 14404
mp 681 14405 2048
intro 14406
intro 14407
gen 14408
gen 14409
gen 14410
gen 14411
mp 694 14224 14412
intro 14413
s 14234
+ 14415 1
= 14416 14234
imp 14417 89
all 14418
imp 14419 89
spec 196 656 2048
+ 14249 1
= 14422 14234
imp 14423 89
all 14424
imp 14425 89
= 14416 14249
imp 14427 89
all 14428
imp 14429 89
+ 11408 282
s 14431
+ 14432 1
+ 7646 142
= 14433 14434
imp 14435 89
all 14436
imp 14437 89
+ 14434 1
= 14439 5
imp 14440 89
all 14441
imp 14442 89
= 14433 5
imp 14444 89
all 14445
imp 14446 89
imp 14443 14447
imp 14438 14448
* 2159 142
+ 14450 599
s 14451
+ 14452 1
= 14453 17
imp 14454 89
all 14455
imp 14456 89
= 14453 5
imp 14458 89
all 14459
imp 14460 89
imp 123 14461
imp 14457 14462
all 14463
s 656
spec 140 14465 2048
spec 14464 659 14466
spec 14449 656 14467
+ 7633 650
+ 14469 1
= 14470 14249
imp 14471 89
all 14472
imp 14473 89
= 14416 14469
imp 14475 89
all 14476
imp 14477 89
+ 11408 876
= 14433 14479
imp 14480 89
all 14481
imp 14482 89
+ 14479 1
= 14484 5
imp 14485 89
all 14486
imp 14487 89
imp 14488 14447
imp 14483 14489
+ 655 648
spec 14464 14491 14466
spec 14490 659 14492
+ 7633 648
+ 14494 1
= 14495 14469
imp 14496 89
all 14497
imp 14498 89
= 14416 14494
imp 14500 89
all 14501
imp 14502 89
+ 11408 650
= 14433 14504
imp 14505 89
all 14506
imp 14507 89
+ 14504 1
= 14509 5
imp 14510 89
all 14511
imp 14512 89
imp 14513 14447
imp 14508 14514
+ 655 386
spec 14464 14516 14466
spec 14515 14491 14517
= 14465 14516
= 14415 1
imp 14520 14447
spec 125 14465 2048
spec 14521 14516 14522
= 1 14494
addS 655 127
law 14525
refl 14516
law 14527
subst 14524 14516 14465 14526 14528
mp 14519 14523 14529
mp 14503 14518 14530
= 7634 7633
imp 14532 89
all 14533
imp 14534 89
+ 11408 1
= 14536 11408
imp 14537 89
all 14538
imp 14539 89
+ 11408 5
= 14509 14541
imp 14542 89
all 14543
imp 14544 89
imp 4877 14545
imp 14540 14546
+ 14450 1
= 14548 14450
imp 14549 89
all 14550
imp 14551 89
+ 14450 17
+ 14553 1
+ 14450 5
= 14554 14555
imp 14556 89
all 14557
imp 14558 89
imp 123 14559
imp 14552 14560
all 14561
+ 12518 1
= 14563 127
imp 14564 89
all 14565
imp 14566 89
+ 12518 17
+ 14568 1
= 14569 150
imp 14570 89
all 14571
imp 14572 89
imp 123 14573
imp 14567 14574
all 14575
all 14576
spec 159 655 2048
spec 14577 655 14578
spec 14562 386 14579
spec 14547 648 14580
spec 107 655 2048
mp 14535 14581 14582
mp 654 14583 2048
mp 14499 14531 14584
mp 14478 14493 14585
+ 1041 1
= 14587 14249
imp 14588 89
all 14589
imp 14590 89
= 14470 1041
imp 14592 89
all 14593
imp 14594 89
= 14484 7646
imp 14596 89
all 14597
imp 14598 89
= 7647 5
imp 14600 89
all 14601
imp 14602 89
imp 14603 14488
imp 14599 14604
+ 14450 2159
+ 14606 1
= 14607 17
imp 14608 89
all 14609
imp 14610 89
= 14607 5
imp 14612 89
all 14613
imp 14614 89
imp 123 14615
imp 14611 14616
all 14617
spec 140 14491 2048
spec 14618 658 14619
spec 14605 659 14620
* 650 183
+ 14622 1
= 14623 1041
imp 14624 89
all 14625
imp 14626 89
= 14470 14622
imp 14628 89
all 14629
imp 14630 89
* 876 386
= 14484 14632
imp 14633 89
all 14634
imp 14635 89
+ 14632 1
= 14637 5
imp 14638 89
all 14639
imp 14640 89
imp 14641 14488
imp 14636 14642
* 648 6
spec 14618 14644 14619
spec 14643 658 14645
= 14491 14644
= 14469 1
imp 14648 14488
spec 125 14491 2048
spec 14649 14644 14650
= 1 14622
mulS 648 5
law 14653
refl 14644
law 14655
subst 14652 14644 14491 14654 14656
mp 14647 14651 14657
mp 14631 14646 14658
= 14637 1194
imp 14660 89
all 14661
imp 14662 89
imp 3756 14663
imp 11407 14664
= 4785 2159
imp 14666 89
all 14667
imp 14668 89
= 8705 2160
imp 14670 89
all 14671
imp 14672 89
imp 123 14673
imp 14669 14674
all 14675
= 12418 127
imp 14677 89
all 14678
imp 14679 89
* 2229 17
+ 14681 1
= 14682 163
imp 14683 89
all 14684
imp 14685 89
imp 123 14686
imp 14680 14687
all 14688
all 14689
spec 172 648 2048
spec 14690 648 14691
spec 14676 6 14692
spec 14665 1 14693
mp 11403 14694 11441
mp 201 14695 2048
mp 14627 14659 14696
mp 14595 14621 14697
= 659 659
spec 14589 17 2048
mp 14699 14700 14355
intro 14701
mp 14591 14698 14702
mp 14474 14586 14703
mp 14430 14468 14704
= 659 656
= 14249 1
imp 14707 14443
spec 125 659 2048
spec 14708 656 14709
= 1 14234
refl 656
law 14712
subst 14711 656 282 2048 14713
subst 14707 282 656 14714 2048
mp 14706 14710 14715
mp 14426 14705 14716
mp 14420 14421 14717
intro 14718
mp 201 14719 9108
intro 14720
dne 14721
intro 14722
intro 14723
intro 14724
gen 14725
gen 14726
gen 14727
gen 14728
gen 14729
gen 14730
mp 669 14414 14731
intro 14732
mp 219 9179 6618
imp 1800 136
spec 125 5 2048
spec 14735 1 14736
subst 1283 1 5 2048 2401
mp 119 14737 14738
mp 123 2048 14739
intro 14740
mp 1291 14734 14741
intro 14742
gen 14743
gen 14744
mp 647 14733 14745
intro 14746
+ 5 273
= 14748 142
spec 3725 273 2048
* 5 515
+ 17 14751
= 14752 1
spec 4283 273 4284
subst 14753 274 142 14199 14754
mp 14749 14750 14755
intro 14756
mp 3727 2048 14757
intro 14758
gen 14759
mp 277 14194 14760
intro 14761
dne 14762
intro 14763
gen 14764
gen 14765
gen 14766
gen 14767
mp 644 14747 14768
intro 14769
s 4765
* 14771 1
* 13488 17
s 14773
= 14772 14774
imp 14775 89
all 14776
imp 14777 89
imp 1752 14778
all 14779
imp 14780 89
all 14781
imp 219 455
imp 332 14783
all 14784
* 6 599
s 14786
* 14787 1
* 12120 17
s 14789
= 14788 14790
imp 14791 89
all 14792
imp 14793 89
imp 510 14794
all 14795
imp 14796 89
all 14797
imp 14798 89
imp 14785 14799
imp 447 14800
spec 529 17 2048
spec 14801 5 14802
mp 580 14803 2048
mp 587 14804 2048
+ 13493 127
= 5 14806
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 14057 14811
imp 14812 89
imp 786 13152
imp 770 14814
all 14815
all 14816
imp 14817 89
imp 14813 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
s 14196
* 514 282
+ 14825 17
* 14824 14826
+ 282 14827
= 14828 549
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 547 14833
imp 14834 89
* 13515 127
s 14836
* 13514 606
+ 14838 142
* 14837 14839
+ 606 14840
= 14841 608
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 605 14846
imp 14847 89
imp 615 14848
imp 598 14849
all 14850
all 14851
imp 14852 89
imp 14835 14853
imp 14854 89
s 405
* 267 142
+ 14857 5
* 14856 14858
+ 142 14859
spec 14821 14860 2048
= 25 514
imp 14862 89
all 14863
imp 14864 89
spec 7743 267 7744
= 143 514
imp 14867 89
all 14868
imp 14869 89
imp 6466 136
imp 4675 14871
= 143 17
imp 14873 89
all 14874
imp 14875 89
imp 123 722
imp 14876 14877
all 14878
spec 140 5 2048
spec 14879 127 14880
spec 14872 267 14881
mp 3641 14882 2048
+ 12025 1
= 14884 514
imp 14885 89
all 14886
imp 14887 89
= 143 12025
imp 14889 89
all 14890
imp 14891 89
* 51 282
= 4676 14893
imp 14894 89
all 14895
imp 14896 89
+ 14893 1
= 14898 5
imp 14899 89
all 14900
imp 14901 89
imp 14902 6466
imp 14897 14903
= 4681 17
imp 14905 89
all 14906
imp 14907 89
imp 123 4685
imp 14908 14909
all 14910
spec 140 127 2048
spec 14911 8341 14912
spec 14904 267 14913
= 127 8341
spec 6488 8341 6489
= 1 12025
spec 56 127 2048
refl 8341
law 14919
subst 14917 8341 127 14918 14920
mp 14915 14916 14921
mp 14892 14914 14922
= 14898 655
imp 14924 89
all 14925
imp 14926 89
imp 6466 14927
imp 4627 14928
= 319 650
imp 14930 89
all 14931
imp 14932 89
+ 8281 1
= 14934 1041
imp 14935 89
all 14936
imp 14937 89
imp 123 14938
imp 14933 14939
all 14940
= 14934 163
imp 14942 89
all 14943
imp 14944 89
imp 123 14945
imp 580 14946
all 14947
all 14948
spec 172 51 2048
spec 14949 183 14950
spec 14941 127 14951
spec 14929 127 14952
spec 323 17 2048
mp 4623 14953 14954
spec 107 127 2048
mp 7996 14955 14956
mp 14888 14923 14957
mp 14870 14883 14958
mp 14865 14866 14959
mp 547 2048 14960
* 1 14858
+ 14962 142
* 14963 268
+ 14964 5
= 14860 14965
spec 14830 14963 2048
s 557
* 14968 14826
+ 282 14969
* 1 14826
+ 14971 282
* 14972 515
+ 14973 17
= 14970 14974
s 14058
* 13487 599
+ 14977 5
* 14976 14978
+ 599 14979
* 1 14978
+ 14981 599
* 14982 13488
+ 14983 5
= 14980 14984
all 14985
s 14081
* 13514 17
+ 14988 5
* 14987 14989
+ 17 14990
* 1 14989
+ 14992 17
* 14993 13515
+ 14994 5
= 14991 14995
all 14996
all 14997
spec 542 267 2048
spec 14998 142 14999
spec 14986 5 15000
spec 14975 1 15001
mp 14966 14967 15002
intro 15003
mp 14832 14961 15004
intro 15005
mp 14835 2048 15006
= 14136 14840
imp 15008 89
all 15009
imp 15010 89
* 12680 1
= 15012 5
imp 15013 89
all 15014
imp 15015 89
+ 777 5
= 15017 12717
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 12716 15022
imp 15023 89
imp 15016 15024
imp 12724 15025
+ 14977 127
* 14774 15027
= 184 12726
imp 15029 89
all 15030
imp 15031 89
+ 12731 17
= 810 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15032 15038
imp 15039 89
* 12726 1
= 15041 5
imp 15042 89
all 15043
imp 15044 89
+ 810 5
= 15046 15033
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15032 15051
imp 15052 89
imp 15045 15053
imp 15040 15054
all 15055
= 184 13269
imp 15057 89
all 15058
imp 15059 89
+ 13274 17
= 2221 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15060 15066
imp 15067 89
* 13269 1
= 15069 5
imp 15070 89
all 15071
imp 15072 89
+ 2221 5
= 15074 15061
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15060 15079
imp 15080 89
imp 15073 15081
imp 15068 15082
all 15083
all 15084
= 2310 549
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 547 15090
imp 15091 89
+ 2310 5
= 15093 549
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 547 15098
imp 15099 89
imp 561 15100
imp 15092 15101
all 15102
all 15103
all 15104
spec 575 599 2048
spec 15105 282 15106
spec 15085 5 15107
spec 15056 1 15108
spec 15026 15028 15109
mp 615 15110 2048
= 14136 14837
imp 15112 89
all 15113
imp 15114 89
* 876 606
s 15116
* 15117 142
s 15118
= 15012 15119
imp 15120 89
all 15121
imp 15122 89
* 15119 5
= 15012 15124
imp 15125 89
all 15126
imp 15127 89
imp 15123 15128
= 15041 17
imp 15130 89
all 15131
imp 15132 89
= 15041 69
imp 15134 89
all 15135
imp 15136 89
imp 15133 15137
all 15138
spec 352 14771 2048
spec 15139 14774 15140
spec 15129 15027 15141
* 6 606
s 15143
* 15144 1
= 15145 15119
imp 15146 89
all 15147
imp 15148 89
imp 4212 15149
spec 15150 5 2048
mp 598 15151 2048
mp 15115 15142 15152
mp 15011 15111 15153
intro 15154
intro 15155
gen 15156
gen 15157
mp 14852 15007 15158
intro 15159
mp 14855 14861 15160
intro 15161
mp 14823 2048 15162
intro 15163
gen 15164
mp 14782 14805 15165
intro 15166
dne 15167
intro 15168
intro 15169
intro 15170
gen 15171
gen 15172
gen 15173
gen 15174
mp 639 14770 15175
intro 15176
mp 547 2048 2048
intro 15178
intro 15179
mp 555 2048 15180
intro 15181
dne 15182
mp 547 2048 15183
mp 553 2048 2048
intro 15185
intro 15186
mp 555 2048 15187
intro 15188
dne 15189
+ 599 17
= 15191 14806
imp 15192 89
all 15193
imp 15194 89
= 14058 17
imp 15196 89
all 15197
+ 606 127
+ 13520 142
= 15199 15200
imp 15201 89
all 15202
imp 15203 89
* 8 13488
+ 15205 127
= 15191 15206
spec 15202 8 2048
* 18 13515
+ 15209 142
= 5901 15210
* 5 13488
+ 15212 127
refl 599
law 15214
subst 2680 599 15213 2048 15215
* 17 13515
+ 15217 142
+ 15218 1
= 15219 15210
* 13515 5
= 1 15221
refl 14058
law 15223
subst 15222 14058 17 2048 15224
subst 1570 17 14058 15225 5020
+ 15218 15221
= 15227 1
* 1 3183
* 5 3183
+ 283 127
+ 15230 15231
+ 5 15232
+ 2592 15233
+ 15229 15234
+ 1 15235
= 1 15210
= 15210 1
+ 15230 283
+ 5 15239
+ 2592 15240
+ 15229 15241
+ 1 15242
+ 15243 127
* 5 3245
* 17 3245
+ 15246 5480
+ 17 15247
+ 948 15248
+ 15245 15249
+ 5 15250
+ 15251 142
= 15252 1
+ 15242 127
+ 1 15254
+ 15250 142
+ 5 15256
= 15257 8
= 15256 1
+ 15241 127
+ 15229 15260
+ 15249 142
+ 15245 15262
+ 15245 1
= 15263 15264
= 15262 1
+ 15240 127
+ 2592 15267
+ 15248 142
+ 948 15269
+ 948 1
= 15270 15271
= 15269 1
+ 15239 127
+ 5 15274
+ 15247 142
+ 17 15276
= 15277 25
+ 15247 1
+ 5480 1
+ 15246 15280
= 15279 15281
* 599 606
* 127 15283
+ 15284 5
+ 15285 1
+ 15284 8
= 15286 15287
all 15288
spec 23 15230 2048
spec 15289 283 15290
spec 15282 127 15291
refl 15275
law 15293
subst 15278 15274 15232 15292 15294
+ 15248 1
+ 17 15279
= 15296 15297
+ 127 8
= 174 15299
all 15300
spec 23 5 2048
spec 15301 15239 15302
spec 15298 127 15303
subst 15273 15275 15233 15295 15304
refl 15268
law 15306
subst 15272 15267 15233 15305 15307
+ 15249 1
+ 948 15296
= 15309 15310
+ 5620 5
+ 15312 1
+ 5620 8
= 15313 15314
all 15315
spec 23 2592 2048
spec 15316 15240 15317
spec 15311 127 15318
subst 15266 15268 15234 15308 15319
refl 15261
law 15321
subst 15265 15260 15234 15320 15322
+ 15250 1
+ 15245 15309
= 15324 15325
* 17 15283
+ 15327 5
+ 15328 1
+ 15327 8
= 15329 15330
all 15331
spec 23 15229 2048
spec 15332 15241 15333
spec 15326 127 15334
subst 15259 15261 15235 15323 15335
refl 15255
law 15337
subst 15258 15254 15235 15336 15338
+ 15251 1
+ 5 15324
= 15340 15341
spec 23 1 2048
spec 22 15242 15343
spec 15342 127 15344
subst 15253 15255 15236 15339 15345
= 15210 4807
= 15209 1
+ 3183 282
+ 51 15349
* 13 15350
+ 3245 599
+ 51 15352
* 6313 15353
= 15354 1
+ 15229 2592
+ 1 15356
+ 15357 15240
+ 15245 948
+ 5 15359
+ 15360 15248
= 15361 1
+ 15356 15240
+ 1 15363
+ 15359 15248
+ 5 15365
= 15366 8
+ 15359 1
+ 15245 15271
= 15368 15369
spec 15332 2592 15333
spec 15370 15240 15371
refl 15364
law 15373
subst 15367 15363 15242 15372 15374
+ 15360 1
+ 5 15368
= 15376 15377
spec 22 15356 15343
spec 15378 15240 15379
subst 15362 15364 15243 15375 15380
* 1 15350
* 5 15350
+ 15382 15383
* 5 15353
* 17 15353
+ 15385 15386
= 15387 1
+ 15357 15383
+ 15360 15386
= 15390 15376
= 15386 1
* 5 15349
+ 8969 15393
* 17 15352
+ 2947 15395
= 15396 1
+ 5 15393
+ 17 15395
= 15399 25
+ 3245 1
* 17 15401
+ 15246 70
= 15402 15403
* 127 8
+ 163 341
= 15405 15406
all 15407
spec 74 5 2048
spec 15408 3183 15409
spec 15404 282 15410
refl 15398
law 15412
subst 15400 15393 15239 15411 15413
+ 1 15395
= 15396 15415
refl 15394
law 15417
subst 15416 8969 5 7818 15418
subst 15397 15398 15240 15414 15419
* 17 319
+ 2947 70
= 15421 15422
spec 15408 51 15409
spec 15423 15349 15424
subst 15392 15394 15240 15420 15425
refl 15389
law 15427
subst 15391 15383 15240 15426 15428
+ 1 15386
= 15387 15430
= 15385 1
* 1 15349
+ 52 15433
* 5 15352
+ 8969 15435
= 15436 1
+ 1 15433
+ 5 15435
= 15439 8
* 5 15401
+ 15245 59
= 15441 15442
spec 73 3183 8980
spec 15443 282 15444
refl 15438
law 15446
subst 15440 15433 15356 15445 15447
+ 1 15435
= 15436 15449
refl 15434
law 15451
subst 15450 52 1 8973 15452
subst 15437 15438 15357 15448 15453
spec 8979 15349 8981
subst 15432 15434 15357 15454 15455
refl 15384
law 15457
subst 15431 15382 15357 15456 15458
subst 15388 15389 15358 15429 15459
* 6313 1
+ 59 70
= 15461 15462
spec 80 1 2048
spec 79 5 15464
spec 15463 15350 15465
subst 15355 15384 15358 15460 15466
subst 15355 15358 15243 15381 15467
* 13 13488
* 6313 13515
= 15470 15461
= 13515 1
+ 15349 51
+ 15352 51
= 15474 1
+ 51 282
+ 3183 15476
+ 3245 319
+ 51 15401
= 15478 15479
+ 15283 8
+ 15283 1
+ 5 15482
= 15481 15483
all 15484
spec 34 3183 2048
spec 15485 51 15486
spec 15480 282 15487
+ 3183 10446
+ 599 51
+ 3245 15490
= 15491 15401
spec 5973 51 5974
refl 15489
law 15494
subst 15492 10446 15476 15493 15495
+ 15352 1
+ 3245 4681
= 15497 15498
+ 15283 5
+ 15500 1
= 15501 15481
all 15502
spec 23 3183 2048
spec 15503 282 15504
spec 15499 51 15505
subst 15475 15489 15477 15496 15506
subst 15475 15477 15350 15488 15507
s 15349
= 1 15474
+ 15349 0
s 15511
+ 15352 0
s 15513
= 15514 208
add0 15349
law 15516
refl 15512
law 15518
subst 15515 15511 15349 15517 15519
addS 15349 0
law 15521
subst 15475 15512 15509 15520 15522
refl 15473
law 15524
subst 15510 15473 15509 15523 15525
= 13515 208
= 13514 1
* 8616 282
* 15476 599
= 15530 1
+ 282 3183
spec 5973 3183 5974
+ 14893 3183
* 51 599
+ 15535 3245
+ 1 3245
= 15536 15537
spec 56 282 2048
refl 15534
law 15540
subst 15538 14893 282 15539 15541
* 15476 1
+ 55 1657
= 15543 15544
spec 7417 142 7418
spec 15545 282 15546
subst 15531 15534 15532 15542 15547
subst 15531 15532 15349 15533 15548
= 13514 5506
= 650 1
= 1 10446
= 10446 1
= 10062 208
add0 142
law 15555
refl 8650
law 15557
subst 15554 8649 142 15556 15558
addS 142 0
law 15560
subst 15553 8650 648 15559 15561
refl 8645
law 15563
subst 15552 8645 648 15562 15564
subst 15551 8645 8616 10449 15565
refl 13487
law 15567
subst 15550 648 8616 15566 15568
subst 15528 15529 15349 15549 15569
refl 13488
law 15571
subst 15527 13487 15349 15570 15572
subst 15472 15509 15473 15526 15573
subst 15472 15473 15350 15508 15574
refl 15469
law 15576
subst 15471 13488 15350 15575 15577
= 15209 13520
refl 15205
law 15580
subst 15579 8 13 6335 15581
subst 15348 15469 15351 15578 15582
subst 15348 15351 15243 15468 15583
refl 15206
law 15585
subst 15347 15205 15243 15584 15586
subst 15238 15244 15236 15346 15587
subst 15237 15206 15236 15588 15586
+ 15233 15357
+ 5480 142
+ 15246 15591
+ 17 15592
+ 15593 15360
= 15594 1
+ 2592 15232
+ 15229 15596
+ 1 15597
+ 5 15598
+ 948 15592
+ 15245 15600
+ 5 15601
+ 17 15602
= 15603 1
+ 5 15597
+ 1 15605
+ 17 15601
+ 5 15607
= 15608 8
= 15607 1
+ 5 15596
+ 15229 15611
+ 17 15600
+ 15245 15613
= 15614 15264
+ 17 15271
+ 948 25
= 15616 15617
+ 5 128
= 15299 15619
all 15620
spec 34 5 2048
spec 15621 2592 15622
spec 15618 15232 15623
refl 15612
law 15625
subst 15615 15611 15234 15624 15626
+ 17 15264
+ 15245 25
= 15628 15629
spec 15621 15229 15622
spec 15630 15596 15631
subst 15610 15612 15235 15627 15632
refl 15606
law 15634
subst 15609 15605 15235 15633 15635
spec 15621 1 15622
spec 32 15597 15637
subst 15604 15606 15236 15636 15638
+ 15232 15357
+ 5 15640
+ 15592 15360
+ 17 15642
= 15643 25
= 15642 1
+ 2592 15231
+ 15229 15646
+ 1 15647
+ 15230 15648
+ 948 15591
+ 15245 15650
+ 5 15651
+ 15246 15652
= 15653 1
+ 15230 15647
+ 1 15655
+ 15246 15651
+ 5 15657
= 15658 8
= 15657 1
+ 15230 15646
+ 15229 15661
+ 15246 15650
+ 15245 15663
= 15664 15264
+ 15246 15271
+ 15246 1
+ 948 15667
= 15666 15668
+ 15284 1
+ 5 15670
= 15287 15671
all 15672
spec 34 15230 2048
spec 15673 2592 15674
spec 15669 15231 15675
refl 15662
law 15677
subst 15665 15661 15596 15676 15678
+ 15246 15264
+ 15245 15667
= 15680 15681
spec 15673 15229 15674
spec 15682 15646 15683
subst 15660 15662 15597 15679 15684
refl 15656
law 15686
subst 15659 15655 15597 15685 15687
+ 15246 8
+ 5 15667
= 15689 15690
spec 15673 1 15674
spec 15691 15647 15692
subst 15654 15656 15598 15688 15693
+ 15231 15357
+ 15230 15695
+ 15591 15360
+ 15246 15697
= 15698 15667
= 15697 1
+ 2592 127
+ 15229 15701
+ 1 15702
+ 283 15703
+ 948 142
+ 15245 15705
+ 5 15706
+ 5480 15707
= 15708 1
+ 283 15702
+ 1 15710
+ 5480 15706
+ 5 15712
= 15713 8
= 15712 1
+ 283 15701
+ 15229 15716
+ 5480 15705
+ 15245 15718
= 15719 15264
+ 5480 15271
+ 948 15280
= 15721 15722
+ 5548 8
+ 5548 1
+ 5 15725
= 15724 15726
all 15727
spec 34 283 2048
spec 15728 2592 15729
spec 15723 127 15730
refl 15717
law 15732
subst 15720 15716 15646 15731 15733
+ 5480 15264
+ 15245 15280
= 15735 15736
spec 15728 15229 15729
spec 15737 15701 15738
subst 15715 15717 15647 15734 15739
refl 15711
law 15741
subst 15714 15710 15647 15740 15742
+ 5480 8
+ 5 15280
= 15744 15745
spec 15728 1 15729
spec 15746 15702 15747
subst 15709 15711 15648 15743 15748
+ 127 15357
+ 283 15750
+ 142 15360
+ 5480 15752
= 15753 15280
= 15752 1
+ 127 15356
+ 1 15756
+ 142 15359
+ 5 15758
= 15759 8
= 15758 1
+ 127 2592
+ 15229 15762
+ 142 948
+ 15245 15764
= 15765 15264
spec 5488 2592 5489
refl 15763
law 15768
subst 15766 15762 15701 15767 15769
+ 142 15264
+ 15245 143
= 15771 15772
+ 282 8
+ 5 4676
= 15774 15775
all 15776
spec 34 127 2048
spec 15777 15229 15778
spec 15773 2592 15779
subst 15761 15763 15702 15770 15780
refl 15757
law 15782
subst 15760 15756 15702 15781 15783
spec 15777 1 15778
spec 10440 15356 15785
subst 15755 15757 15703 15784 15786
refl 15751
law 15788
subst 15754 15750 15703 15787 15789
+ 15591 1
+ 5480 143
= 15791 15792
+ 5548 5
+ 15794 1
= 15795 15724
all 15796
spec 23 283 2048
spec 15797 127 15798
spec 15793 15357 15799
subst 15700 15751 15704 15790 15800
subst 15700 15704 15648 15749 15801
refl 15696
law 15803
subst 15699 15695 15648 15802 15804
+ 15592 1
+ 15246 15791
= 15806 15807
spec 15289 15231 15290
spec 15808 15357 15809
subst 15645 15696 15649 15805 15810
subst 15645 15649 15598 15694 15811
refl 15641
law 15813
subst 15644 15640 15598 15812 15814
+ 15593 1
+ 17 15806
= 15816 15817
spec 15301 15232 15302
spec 15818 15357 15819
subst 15595 15641 15599 15815 15820
subst 15595 15599 15236 15639 15821
+ 15233 14058
+ 15593 15221
= 15824 15816
= 15221 1
* 15350 1
* 15353 5
= 15828 1
* 15349 1
+ 55 15830
* 15352 5
+ 248 15832
= 15833 1
+ 1 15830
+ 5 15832
= 15836 8
= 15832 1
+ 3470 1657
* 3245 5
+ 15840 3259
= 15841 1
+ 15229 1657
+ 15245 3259
= 15844 15264
= 2651 5506
spec 66 282 2048
spec 15846 1 15847
refl 15843
law 15849
subst 15845 1657 2592 15848 15850
= 15841 6638
= 15840 1
* 142 2592
* 282 948
= 15855 1
* 2569 282
* 283 1
* 5 1657
= 15858 15859
spec 85 142 3540
spec 15860 282 15861
* 1690 282
* 1655 599
= 15864 5506
spec 3419 1 3420
refl 15863
law 15867
subst 15865 1690 2569 15866 15868
= 1 15864
spec 11670 1 11671
spec 3455 282 15871
subst 15870 15863 15854 15872 15868
subst 15856 15863 15857 15869 15873
subst 15856 15857 15229 15862 15874
* 282 3259
= 15876 1657
refl 3471
law 15878
subst 15877 1657 2592 15848 15879
* 3245 1
* 282 2651
= 15881 15882
spec 11670 282 11671
spec 15883 1 15884
subst 15853 3471 15854 15880 15885
subst 15853 15854 15229 15875 15886
refl 15839
law 15888
subst 15852 3470 15229 15887 15889
subst 15842 15843 15356 15851 15890
* 15352 1
+ 15881 2651
= 15892 15893
* 15500 1
* 15283 1
+ 15896 59
= 15895 15897
all 15898
spec 80 3183 2048
spec 15899 282 15900
spec 15894 1 15901
subst 15838 15839 15356 15891 15902
refl 15835
law 15904
subst 15837 15830 15356 15903 15905
+ 1 15832
= 15833 15907
refl 15831
law 15909
subst 15908 55 1 8324 15910
subst 15834 15835 15357 15906 15911
* 15353 1
+ 55 15892
= 15913 15914
spec 7417 15349 7418
spec 15915 1 15916
subst 15829 15831 15357 15912 15917
= 15221 64
subst 15919 13488 15350 15575 15224
subst 15826 15827 15357 15918 15920
refl 15823
law 15922
subst 15825 14058 15357 15921 15923
+ 1 15221
= 15227 15925
= 15218 1
= 15218 4807
= 15217 1
= 15217 70
refl 15212
law 15931
subst 15930 13488 15350 15575 15932
subst 15929 15383 15240 15426 15933
refl 15213
law 15935
subst 15928 15212 15240 15934 15936
subst 15927 15267 15233 15305 15937
+ 15213 14058
refl 15939
law 15940
subst 15926 15213 15233 15938 15941
subst 15228 15823 15590 15924 15942
subst 15228 15590 15236 15822 15943
subst 15228 15236 15206 15589 15944
subst 15220 14058 17 15226 15945
subst 15211 15213 599 15216 15946
mp 15207 15208 15947
intro 15948
mp 15204 2048 15949
intro 15950
gen 15951
mp 15198 2048 15952
intro 15953
dne 15954
mp 15195 2048 15955
intro 15956
gen 15957
mp 552 15190 15958
intro 15959
dne 15960
mp 566 15184 15961
intro 15962
intro 15963
intro 15964
gen 15965
gen 15966
gen 15967
gen 15968
gen 15969
mp 576 15177 15970
intro 15971
* 753 1785
+ 127 15973
= 15974 1
* 1 3141
* 17 7832
* 1 15977
+ 17 1925
+ 5 15979
+ 15978 15980
+ 3523 15981
+ 15976 15982
+ 64 15983
* 5 1785
+ 15985 127
* 15986 648
+ 15987 17
= 1 15988
= 15988 1
+ 15978 15979
+ 3523 15991
+ 15976 15992
+ 64 15993
+ 15994 5
* 5 1920
* 127 7880
* 5 15997
+ 127 2884
+ 15998 15999
+ 3423 16000
+ 15996 16001
+ 2912 16002
+ 16003 17
= 16004 1
+ 15993 5
+ 64 16006
+ 16002 17
+ 2912 16008
+ 2912 1
= 16009 16010
= 16008 1
+ 15992 5
+ 15976 16013
+ 16001 17
+ 15996 16015
+ 15996 1
= 16016 16017
= 16015 1
+ 15991 5
+ 3523 16020
+ 16000 17
+ 3423 16022
+ 3423 1
= 16023 16024
= 16022 1
+ 15979 5
+ 15978 16027
+ 15999 17
+ 15998 16029
+ 15998 1
= 16030 16031
= 16029 1
+ 5 1925
+ 17 16034
+ 127 25
+ 17 128
= 16036 16037
spec 10441 5 10442
spec 16038 1925 16039
+ 1925 5
+ 17 16041
+ 2884 17
+ 127 16043
= 16044 128
+ 2884 1
+ 1 2884
= 16046 16047
spec 15 1925 2048
spec 16048 5 16049
refl 16042
law 16051
subst 16045 16041 16034 16050 16052
+ 15999 1
+ 127 16046
= 16054 16055
spec 10457 1925 10458
spec 16056 5 16057
subst 16033 16042 16035 16053 16058
subst 16033 16035 15980 16040 16059
refl 16028
law 16061
subst 16032 16027 15980 16060 16062
+ 16000 1
+ 15998 16054
= 16064 16065
* 142 7977
* 17 16067
+ 16068 5
+ 16069 1
+ 16068 8
= 16070 16071
all 16072
spec 23 15978 2048
spec 16073 15979 16074
spec 16066 5 16075
subst 16026 16028 15981 16063 16076
refl 16021
law 16078
subst 16025 16020 15981 16077 16079
+ 16001 1
+ 3423 16064
= 16081 16082
* 17 3183
+ 16084 5
+ 16085 1
+ 16084 8
= 16086 16087
all 16088
spec 23 3523 2048
spec 16089 15991 16090
spec 16083 5 16091
subst 16019 16021 15982 16080 16092
refl 16014
law 16094
subst 16018 16013 15982 16093 16095
+ 16002 1
+ 15996 16081
= 16097 16098
* 17 884
+ 16100 5
+ 16101 1
+ 16100 8
= 16102 16103
all 16104
spec 23 15976 2048
spec 16105 15992 16106
spec 16099 5 16107
subst 16012 16014 15983 16096 16108
refl 16007
law 16110
subst 16011 16006 15983 16109 16111
+ 16003 1
+ 2912 16097
= 16113 16114
+ 16041 1
+ 1925 8
= 16116 16117
all 16118
spec 23 64 2048
spec 16119 15993 16120
spec 16115 5 16121
subst 16005 16007 15984 16112 16122
= 15988 42
= 15987 1
+ 3523 17
+ 64 16126
* 16127 8614
+ 3423 127
+ 2912 16129
* 16130 8616
= 16131 1
+ 64 15976
+ 16133 15992
+ 2912 15996
+ 16135 1
+ 2912 16017
= 16136 16137
spec 16119 15976 16120
spec 16138 15992 16139
* 64 8614
* 16126 8614
+ 16141 16142
* 2912 8616
* 16129 8616
+ 16144 16145
= 16146 1
+ 16133 16142
+ 16135 16145
= 16149 16136
= 16145 1
+ 3523 15978
+ 16152 15979
+ 3423 15998
+ 16154 1
+ 3423 16031
= 16155 16156
spec 16089 15978 16090
spec 16157 15979 16158
* 3523 8614
* 17 8614
+ 16160 16161
* 3423 8616
* 127 8616
+ 16163 16164
= 16165 1
+ 16152 16161
+ 16154 16164
= 16168 16155
= 16164 1
+ 2947 1925
* 127 51
+ 16172 2884
= 16173 16047
refl 16171
law 16175
subst 16174 2947 17 2948 16176
* 127 319
+ 16172 341
= 16178 16179
* 142 8
+ 1688 1690
= 16181 16182
all 16183
spec 74 17 2048
spec 16184 51 16185
spec 16180 127 16186
subst 16170 16171 15979 16177 16187
refl 16167
law 16189
subst 16169 16161 15979 16188 16190
+ 1 16164
= 16165 16192
= 16163 1
* 3523 51
* 3523 127
+ 16195 16196
* 3423 51
* 3423 142
+ 16198 16199
= 16200 1
+ 3523 16196
+ 3423 16199
= 16203 16024
= 16199 1
* 1925 127
* 1 16206
* 2884 142
* 5 16208
= 16209 59
spec 3592 127 3593
refl 16207
law 16212
subst 16210 16206 15977 16211 16213
* 3423 1
* 5 3590
= 16215 16216
spec 85 1925 3540
spec 16217 127 16218
subst 16205 16207 15978 16214 16219
refl 16202
law 16221
subst 16204 16196 15978 16220 16222
+ 1 16199
= 16200 16224
spec 53 3523 2048
refl 16197
law 16227
subst 16225 16195 3523 16226 16228
subst 16201 16202 16152 16223 16229
* 3423 319
+ 16198 16215
= 16231 16232
* 16084 8
* 16084 5
* 16084 1
+ 16235 16236
= 16234 16237
all 16238
spec 74 3523 2048
spec 16239 51 16240
spec 16233 127 16241
subst 16194 16197 16152 16230 16242
refl 16162
law 16244
subst 16193 16160 16152 16243 16245
subst 16166 16167 16153 16191 16246
* 16129 1
+ 16215 341
= 16248 16249
* 16085 1
+ 16236 59
= 16251 16252
all 16253
spec 80 3523 2048
spec 16254 17 16255
spec 16250 8614 16256
subst 16151 16162 16153 16247 16257
subst 16151 16153 15992 16159 16258
refl 16148
law 16260
subst 16150 16142 15992 16259 16261
+ 1 16145
= 16146 16263
= 16144 1
* 64 51
* 64 127
+ 16266 16267
* 2912 51
* 2912 142
+ 16269 16270
= 16271 1
+ 64 16267
+ 2912 16270
= 16274 16010
* 2912 1
* 5 70
= 16276 16277
spec 85 5 3540
spec 16278 127 16279
refl 16273
law 16281
subst 16275 16267 15976 16280 16282
+ 1 16270
= 16271 16284
spec 53 64 2048
refl 16268
law 16287
subst 16285 16266 64 16286 16288
subst 16272 16273 16133 16283 16289
* 2912 319
+ 16269 16276
= 16291 16292
* 1925 8
* 1925 5
+ 16295 3562
= 16294 16296
all 16297
spec 74 64 2048
spec 16298 51 16299
spec 16293 127 16300
subst 16265 16268 16133 16290 16301
refl 16143
law 16303
subst 16264 16141 16133 16302 16304
subst 16147 16148 16134 16262 16305
* 16130 1
+ 16276 16248
= 16307 16308
* 16041 1
+ 3562 59
= 16310 16311
all 16312
spec 80 64 2048
spec 16313 16126 16314
spec 16309 8614 16315
subst 16132 16143 16134 16306 16316
subst 16132 16134 15994 16140 16317
* 16127 386
* 16130 648
= 16320 16307
refl 16319
law 16322
subst 16321 386 8614 8661 16323
* 1 648
= 15987 16325
= 15986 1
+ 64 3523
+ 16328 17
+ 2912 3423
+ 16330 1
+ 2912 16024
= 16331 16332
spec 16119 3523 16120
spec 16333 17 16334
= 15986 5901
= 15985 1
* 1 16034
* 5 25
+ 2912 59
= 16339 16340
spec 73 5 8980
spec 16341 1925 16342
= 15985 59
= 1785 1
= 1785 42
refl 532
law 16347
subst 16346 436 1925 3532 16348
subst 16345 16041 16034 16050 16349
refl 535
law 16351
subst 16344 532 16034 16350 16352
subst 16337 16338 16328 16343 16353
refl 536
law 16355
subst 16336 535 16328 16354 16356
subst 16327 16329 16127 16335 16357
refl 537
law 16359
subst 16326 536 16127 16358 16360
subst 16125 16319 16128 16324 16361
subst 16125 16128 15994 16318 16362
refl 538
law 16364
subst 16124 537 15994 16363 16365
subst 15990 15995 15984 16123 16366
subst 15989 538 15984 16367 16365
+ 15978 16034
+ 3523 16369
+ 15976 16370
+ 64 16371
+ 17 16372
+ 17 2884
+ 15998 16374
+ 3423 16375
+ 15996 16376
+ 2912 16377
+ 127 16378
= 16379 1
+ 17 16371
+ 64 16381
+ 127 16377
+ 2912 16383
= 16384 16010
= 16383 1
+ 17 16370
+ 15976 16387
+ 127 16376
+ 15996 16389
= 16390 16017
= 16389 1
+ 17 16369
+ 3523 16393
+ 127 16375
+ 3423 16395
= 16396 16024
= 16395 1
+ 15978 16035
+ 127 16374
+ 15998 16400
= 16401 16031
refl 16399
law 16403
subst 16402 16035 15980 16040 16404
+ 127 16031
+ 15998 128
= 16406 16407
spec 10441 15978 10442
spec 16408 16034 16409
subst 16398 16399 15981 16405 16410
refl 16394
law 16412
subst 16397 16393 15981 16411 16413
+ 127 16024
+ 3423 128
= 16415 16416
spec 10441 3523 10442
spec 16417 16369 16418
subst 16392 16394 15982 16414 16419
refl 16388
law 16421
subst 16391 16387 15982 16420 16422
+ 127 16017
+ 15996 128
= 16424 16425
spec 10441 15976 10442
spec 16426 16370 16427
subst 16386 16388 15983 16423 16428
refl 16382
law 16430
subst 16385 16381 15983 16429 16431
+ 127 16010
+ 2912 128
= 16433 16434
spec 10441 64 10442
spec 16435 16371 16436
subst 16380 16382 15984 16432 16437
= 15974 128
= 15973 1
+ 1 1068
+ 51 16441
* 16442 16034
+ 5 2615
+ 51 16444
* 16445 16374
= 16446 1
+ 15976 16152
+ 64 16448
+ 16034 16449
+ 15996 16154
+ 2912 16451
+ 16374 16452
= 16453 1
+ 15978 1925
+ 3523 16455
+ 15976 16456
+ 64 16457
+ 5 16458
+ 15998 2884
+ 3423 16460
+ 15996 16461
+ 2912 16462
+ 17 16463
= 16464 1
+ 5 16457
+ 64 16466
+ 17 16462
+ 2912 16468
= 16469 16010
= 16468 1
+ 5 16456
+ 15976 16472
+ 17 16461
+ 15996 16474
= 16475 16017
= 16474 1
+ 5 16455
+ 3523 16478
+ 17 16460
+ 3423 16480
= 16481 16024
+ 17 16031
+ 15998 25
= 16483 16484
spec 15621 15978 15622
spec 16485 1925 16486
refl 16479
law 16488
subst 16482 16478 16369 16487 16489
+ 17 16024
+ 3423 25
= 16491 16492
spec 15621 3523 15622
spec 16493 16455 16494
subst 16477 16479 16370 16490 16495
refl 16473
law 16497
subst 16476 16472 16370 16496 16498
+ 17 16017
+ 15996 25
= 16500 16501
spec 15621 15976 15622
spec 16502 16456 16503
subst 16471 16473 16371 16499 16504
refl 16467
law 16506
subst 16470 16466 16371 16505 16507
+ 17 16010
+ 2912 25
= 16509 16510
spec 15621 64 15622
spec 16511 16457 16512
subst 16465 16467 16372 16508 16513
+ 1925 16449
+ 5 16515
+ 2884 16452
+ 17 16517
= 16518 25
= 16517 1
+ 1925 16448
+ 64 16521
+ 2884 16451
+ 2912 16523
= 16524 16010
= 16523 1
+ 1925 16152
+ 15976 16527
+ 2884 16154
+ 15996 16529
= 16530 16017
= 16529 1
+ 1925 15978
+ 3523 16533
+ 2884 15998
+ 3423 16535
= 16536 16024
spec 16048 15978 16049
refl 16534
law 16539
subst 16537 16533 16455 16538 16540
+ 2884 16024
+ 3423 16046
= 16542 16543
+ 3183 8
+ 3183 1
+ 5 16546
= 16545 16547
all 16548
spec 34 1925 2048
spec 16549 3523 16550
spec 16544 15978 16551
subst 16532 16534 16456 16541 16552
refl 16528
law 16554
subst 16531 16527 16456 16553 16555
+ 2884 16017
+ 15996 16046
= 16557 16558
spec 16549 15976 16550
spec 16559 16152 16560
subst 16526 16528 16457 16556 16561
refl 16522
law 16563
subst 16525 16521 16457 16562 16564
+ 2884 16010
+ 2912 16046
= 16566 16567
spec 16549 64 16550
spec 16568 16448 16569
subst 16520 16522 16458 16565 16570
refl 16516
law 16572
subst 16519 16515 16458 16571 16573
+ 16374 1
+ 17 16046
= 16575 16576
spec 15301 1925 15302
spec 16577 16449 16578
subst 16454 16516 16459 16574 16579
subst 16454 16459 16372 16514 16580
* 51 16034
* 16441 16034
+ 16582 16583
* 51 16374
* 16444 16374
+ 16585 16586
= 16587 1
+ 16034 16583
+ 16374 16586
= 16590 16575
= 16586 1
+ 15976 15978
+ 16328 16593
+ 15996 15998
+ 16330 16595
= 16596 1
+ 3523 16593
+ 64 16598
+ 3423 16595
+ 2912 16600
= 16601 16010
+ 3423 16017
+ 15996 16024
= 16603 16604
+ 16084 1
+ 5 16606
= 16087 16607
all 16608
spec 34 3523 2048
spec 16609 15976 16610
spec 16605 15978 16611
refl 16599
law 16613
subst 16602 16598 16448 16612 16614
spec 16333 16593 16334
subst 16597 16599 16449 16615 16616
* 1068 16034
+ 16338 16618
* 5 16374
* 2615 16374
+ 16620 16621
= 16622 1
+ 16328 16618
+ 16330 16621
= 16625 16331
= 16621 1
* 1068 5
* 1068 1925
+ 16628 16629
* 2615 17
* 2615 2884
+ 16631 16632
= 16633 1
+ 15976 16629
+ 15996 16632
= 16636 16017
= 16632 1
* 127 1925
* 1 16639
* 142 2884
* 5 16641
= 16642 59
= 16641 1
* 436 127
* 1784 142
= 16646 2569
refl 16645
law 16648
subst 16647 436 1925 3532 16649
= 1 16646
* 142 341
= 3510 16652
spec 3456 17 3457
spec 16653 127 16654
subst 16651 16645 16639 16655 16649
subst 16644 16645 16206 16650 16656
subst 16644 16206 15977 16211 16657
refl 16640
law 16659
subst 16643 16639 15977 16658 16660
spec 3539 1925 3541
subst 16638 16640 15978 16661 16662
refl 16635
law 16664
subst 16637 16629 15978 16663 16665
+ 1 16632
= 16633 16667
= 16631 1
* 1 163
* 5 161
= 16671 59
refl 16670
law 16673
subst 16672 163 3141 3446 16674
spec 3539 5 3541
subst 16669 16670 15976 16675 16676
refl 16630
law 16678
subst 16668 16628 15976 16677 16679
subst 16634 16635 16593 16666 16680
* 2615 25
+ 16631 3537
= 16682 16683
* 1915 8
* 1915 5
* 1915 1
+ 16686 16687
= 16685 16688
all 16689
spec 74 1068 2048
spec 16690 5 16691
spec 16684 1925 16692
subst 16627 16630 16593 16681 16693
refl 16624
law 16695
subst 16626 16618 16593 16694 16696
+ 1 16621
= 16622 16698
refl 16619
law 16700
subst 16699 16338 16328 16343 16701
subst 16623 16624 16594 16697 16702
* 16444 1
+ 59 3537
= 16704 16705
spec 79 1068 15464
spec 16706 16034 16707
subst 16592 16619 16594 16703 16708
subst 16592 16594 16449 16617 16709
refl 16589
law 16711
subst 16591 16583 16449 16710 16712
+ 1 16586
= 16587 16714
= 16585 1
* 51 1925
+ 248 16717
* 51 2884
+ 8281 16719
= 16720 1
+ 5 16717
+ 17 16719
= 16723 25
spec 56 1925 2048
refl 16722
law 16726
subst 16724 16717 1925 16725 16727
+ 1 16719
= 16720 16729
refl 16718
law 16731
subst 16730 248 5 8630 16732
subst 16721 16722 16034 16728 16733
* 51 25
+ 8281 55
= 16735 16736
spec 7397 5 7398
spec 16737 1925 16738
subst 16716 16718 16034 16734 16739
refl 16584
law 16741
subst 16715 16582 16034 16740 16742
subst 16588 16589 16450 16713 16743
* 16445 1
+ 55 16704
= 16745 16746
spec 7417 16441 7418
spec 16747 16034 16748
subst 16447 16584 16450 16744 16749
subst 16447 16450 16372 16581 16750
* 16442 532
* 16445 1785
= 16753 16745
refl 16752
law 16755
subst 16754 532 16034 16350 16756
* 1 1785
= 15973 16758
= 753 1
+ 16441 51
+ 16444 51
= 16762 1
+ 51 1068
+ 1 16764
+ 5 319
= 16766 7365
spec 34 1 2048
spec 33 51 16768
spec 16767 1068 16769
+ 1068 51
+ 1 16771
+ 2615 51
+ 5 16773
= 16774 8
+ 2615 1
+ 1 2615
= 16776 16777
spec 15 1068 2048
spec 16778 51 16779
refl 16772
law 16781
subst 16775 16771 16764 16780 16782
+ 16444 1
+ 5 16776
= 16784 16785
spec 22 1068 15343
spec 16786 51 16787
subst 16763 16772 16765 16783 16788
subst 16763 16765 16442 16770 16789
s 16441
= 1 16762
+ 16441 0
s 16793
+ 16444 0
s 16795
= 16796 208
add0 16441
law 16798
refl 16794
law 16800
subst 16797 16793 16441 16799 16801
addS 16441 0
law 16803
subst 16763 16794 16791 16802 16804
refl 16761
law 16806
subst 16792 16761 16791 16805 16807
= 753 208
= 655 1
* 8614 1
* 8616 5
= 16812 1
+ 55 341
+ 248 1688
= 16815 1
+ 1 341
+ 5 1688
= 16818 8
refl 16817
law 16820
subst 16819 341 1068 3546 16821
+ 1 1688
= 16815 16823
refl 16814
law 16825
subst 16824 55 1 8324 16826
subst 16816 16817 16441 16822 16827
spec 8637 1 8638
subst 16813 16814 16441 16828 16829
= 655 64
refl 391
law 16832
subst 16831 386 8614 8661 16833
subst 16810 16811 16441 16830 16834
refl 531
law 16836
subst 16809 391 16441 16835 16837
subst 16760 16791 16761 16808 16838
subst 16760 16761 16442 16790 16839
refl 533
law 16841
subst 16759 531 16442 16840 16842
subst 16440 16752 16443 16757 16843
subst 16440 16443 16372 16751 16844
refl 534
law 16846
subst 16439 533 16372 16845 16847
subst 15975 16373 15984 16438 16848
subst 15975 15984 538 16368 16849
gen 16850
gen 16851
gen 16852
gen 16853
mp 543 15972 16854
intro 16855
imp 510 14778
all 16857
imp 16858 89
all 16859
imp 16860 89
imp 219 16861
all 16862
spec 16862 1 2048
mp 107 16864 8383
intro 16865
imp 390 14778
all 16867
imp 16868 89
all 16869
imp 16870 89
imp 466 16871
imp 16862 16872
all 16873
imp 7118 521
all 16875
imp 16876 89
all 16877
imp 16878 89
imp 112 16879
ind 16862
s 4699
* 16882 1
* 268 0
s 16884
= 16883 16885
imp 16886 89
all 16887
imp 16888 89
imp 7118 16889
all 16890
spec 16877 0 2048
mp 16891 16892 7133
intro 16893
intro 16894
mp 16880 16881 16895
spec 14017 5 14018
mp 117 16897 14020
mp 466 16898 2048
mp 219 2048 16899
* 13515 17
s 16901
= 14788 16902
imp 16903 89
all 16904
imp 16905 89
imp 3740 16906
all 16907
imp 16908 89
all 16909
imp 16910 89
* 471 5
= 16912 14976
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
all 16917
* 601 5
= 16919 14987
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 1752 16926
imp 7996 16927
imp 13513 16928
imp 2123 16929
imp 4689 2643
imp 332 16931
all 16932
* 772 5
s 15012
= 16934 16935
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 466 16942
imp 3727 16943
imp 16933 16944
imp 2193 16945
all 16946
imp 451 2679
imp 332 16948
all 16949
* 805 5
* 12800 1
s 16952
= 16951 16953
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 466 16960
imp 462 16961
imp 16950 16962
imp 3876 16963
all 16964
all 16965
spec 487 127 2048
spec 16966 17 16967
spec 16947 17 16968
spec 16930 5 16969
mp 447 16970 2048
mp 458 16971 2048
mp 3625 16972 8026
mp 827 16973 2048
* 15117 17
s 16975
= 15145 16976
imp 16977 89
all 16978
imp 16979 89
imp 6893 16980
all 16981
imp 16982 89
all 16983
imp 16984 89
= 7 876
imp 16986 89
all 16987
imp 16988 89
* 13772 1
* 13803 17
s 16991
= 16990 16992
imp 16993 89
all 16994
imp 16995 89
imp 16989 16996
all 16997
imp 16998 89
all 16999
imp 17000 89
* 142 16976
+ 17002 17
* 15117 17003
s 17004
= 15145 17005
imp 17006 89
all 17007
imp 17008 89
imp 6893 17009
all 17010
* 17 14976
+ 17012 1
spec 16999 17013 2048
* 805 1
= 17015 5
imp 17016 89
all 17017
imp 17018 89
s 15221
* 14837 17020
* 127 17020
+ 17022 5
* 13515 17023
s 17024
= 1 17005
* 15117 1
s 17027
* 142 17028
+ 17029 1
* 15117 17030
s 17031
* 15119 17028
= 17032 17033
* 13803 1
s 17035
* 5 17036
+ 17037 1
* 13803 17038
s 17039
* 13803 5
s 17041
* 17042 17036
= 17040 17043
all 17044
spec 498 13515 2048
spec 17045 127 17046
spec 17034 5 17047
refl 17025
law 17049
subst 17026 17025 17021 17048 17050
imp 2794 89
* 15119 16976
= 15145 17053
imp 17054 89
all 17055
imp 17056 89
* 13803 282
s 17058
= 17015 17059
imp 17060 89
all 17061
imp 17062 89
* 17059 5
= 17015 17064
imp 17065 89
all 17066
imp 17067 89
imp 17063 17068
= 15069 17
imp 17070 89
all 17071
imp 17072 89
= 15069 69
imp 17074 89
all 17075
imp 17076 89
imp 17073 17077
all 17078
* 208 599
s 17080
spec 352 17081 2048
spec 17079 14837 17082
spec 17069 17020 17083
= 16990 17059
imp 17085 89
all 17086
imp 17087 89
imp 4212 17088
spec 17089 1 2048
spec 224 142 9178
spec 354 142 3741
mp 6893 17092 2048
mp 12943 17091 17093
mp 17052 17094 2048
mp 1793 17090 17095
mp 15149 17084 17096
mp 17057 2048 17097
intro 17098
* 13803 127
s 17100
* 17059 17101
= 16990 17102
imp 17103 89
all 17104
imp 17105 89
subst 1283 1 142 2048 2401
* 876 777
s 17108
* 17109 1
= 17110 5
imp 17111 89
all 17112
imp 17113 89
* 17020 14837
= 1 17053
* 15119 1
* 1 15119
= 17117 17118
spec 66 14837 2048
spec 17119 17020 17120
refl 17021
law 17122
subst 17116 17021 17115 17121 17123
* 12770 1
= 17125 16976
imp 17126 89
all 17127
imp 17128 89
= 17110 17101
imp 17130 89
all 17131
imp 17132 89
* 17101 5
= 17110 17134
imp 17135 89
all 17136
imp 17137 89
imp 17133 17138
* 2159 810
s 17140
* 17141 1
= 17142 17
imp 17143 89
all 17144
imp 17145 89
= 17142 69
imp 17147 89
all 17148
imp 17149 89
imp 17146 17150
all 17151
spec 352 12741 2048
spec 17152 17020 17153
spec 17139 14837 17154
* 12741 17
= 17156 17020
spec 17127 17 2048
mp 17157 17158 2048
intro 17159
mp 17129 17155 17160
subst 17114 17115 17021 17124 17161
subst 17106 142 1 17107 17162
mp 17057 2048 17163
intro 17164
mp 17052 17099 17165
intro 17166
dne 17167
subst 17019 17021 17025 17051 17168
intro 17169
gen 17170
mp 17011 17014 17171
intro 17172
mp 17001 2048 17173
intro 17174
gen 17175
mp 16915 2048 17176
intro 17177
dne 17178
mp 16985 2048 17179
intro 17180
gen 17181
mp 16918 16974 17182
intro 17183
dne 17184
mp 16911 2048 17185
intro 17186
gen 17187
mp 16860 16900 17188
intro 17189
dne 17190
intro 17191
intro 17192
gen 17193
mp 16874 16896 17194
mp 16863 16866 17195
intro 17196
intro 17197
gen 17198
gen 17199
mp 530 16856 17200
intro 17201
* 17 8434
+ 17203 5
* 127 17204
s 17205
= 17206 1
* 5 1447
* 1 17208
+ 2832 2912
+ 17209 17210
+ 51 17211
s 436
* 17213 8434
= 1 17214
= 17214 1
+ 51 2912
+ 51 2832
* 17217 17218
+ 51 1925
* 17220 8468
= 17221 1
+ 17209 2912
+ 17218 17223
* 5 15977
+ 17225 1925
+ 8468 17226
= 17227 1
+ 2832 17223
+ 51 17229
+ 3141 17226
+ 51 17231
= 17232 319
+ 17225 1
+ 3141 17234
+ 3141 1
+ 17225 17236
= 17235 17237
+ 1920 8
+ 5 8472
= 17239 17240
all 17241
spec 34 2832 2048
spec 17242 17209 17243
spec 17238 2912 17244
refl 17230
law 17246
subst 17233 17229 17211 17245 17247
+ 8468 1
+ 51 17236
= 17249 17250
spec 7367 2832 7368
spec 17251 17223 17252
subst 17228 17230 17212 17248 17253
* 51 17218
* 2912 17218
+ 17255 17256
* 51 8468
* 1925 8468
+ 17258 17259
= 17260 1
+ 17218 17256
+ 8468 17259
= 17263 17249
= 17259 1
+ 2912 17209
+ 1925 1
+ 1 1925
= 17267 17268
spec 15 2912 2048
spec 17269 17209 17270
* 2912 2832
+ 16269 17272
* 1925 51
* 1925 3141
+ 17274 17275
= 17276 1
+ 2912 17272
+ 1925 17275
= 17279 17267
= 17275 1
* 1 1447
* 5 17282
* 5 7832
* 17 17284
= 17285 1
* 64 1447
spec 16278 1447 16279
* 59 1447
* 69 7832
* 1 7832
= 17290 17291
refl 17289
law 17293
subst 17292 59 64 2835 17294
= 1 17290
spec 3438 1 3439
spec 84 1447 17297
subst 17296 17289 17283 17298 17294
subst 17286 17289 17287 17295 17299
subst 17286 17287 17209 17288 17300
* 17 2832
* 5 17302
* 127 3141
* 17 17304
= 17305 70
= 17304 1
* 2832 17
spec 3569 17 3570
* 70 17
* 163 127
= 17311 1068
refl 17310
law 17313
subst 17312 70 2832 3034 17314
= 1 17311
spec 3437 17 3580
subst 17316 17310 17302 17317 17314
subst 17307 17310 17308 17315 17318
subst 17307 17308 17282 17309 17319
refl 17303
law 17321
subst 17306 17302 17282 17320 17322
spec 5624 2832 5625
subst 17281 17303 17283 17323 17324
subst 17281 17283 17209 17301 17325
refl 17278
law 17327
subst 17280 17272 17209 17326 17328
+ 1 17275
= 17276 17330
spec 53 2912 2048
refl 17273
law 17333
subst 17331 16269 2912 17332 17334
subst 17277 17278 17266 17329 17335
* 1925 319
+ 17274 3562
= 17337 17338
* 2884 8
+ 3425 3590
= 17340 17341
all 17342
spec 74 2912 2048
spec 17343 51 17344
spec 17339 2832 17345
subst 17265 17273 17266 17336 17346
subst 17265 17266 17223 17271 17347
refl 17262
law 17349
subst 17264 17256 17223 17348 17350
+ 1 17259
= 17260 17352
= 17258 1
* 51 2832
+ 1338 17355
* 51 3141
+ 1338 17357
= 17358 1
+ 51 17355
+ 51 17357
= 17361 319
spec 56 2832 2048
refl 17360
law 17364
subst 17362 17355 2832 17363 17365
+ 1 17357
= 17358 17367
refl 17356
law 17369
subst 17368 1338 51 7381 17370
subst 17359 17360 17218 17366 17371
spec 7393 2832 7399
subst 17354 17356 17218 17372 17373
refl 17257
law 17375
subst 17353 17255 17218 17374 17376
subst 17261 17262 17224 17351 17377
* 17220 1
+ 55 3562
= 17379 17380
spec 7417 2912 7418
spec 17381 17218 17382
subst 17222 17257 17224 17378 17383
subst 17222 17224 17212 17254 17384
* 17217 489
* 17220 8434
= 17387 17379
= 8434 1
+ 2832 51
+ 1 3141
= 17236 17391
spec 15 2832 2048
spec 17392 51 17393
s 2832
= 1 8471
= 8471 1
+ 2832 0
s 17398
= 8488 208
add0 2832
law 17401
refl 17399
law 17403
subst 17400 17398 2832 17402 17404
addS 2832 0
law 17406
subst 17397 17399 17395 17405 17407
refl 17390
law 17409
subst 17396 17390 17395 17408 17410
= 8434 208
refl 489
law 17413
subst 17412 70 2832 3034 17414
subst 17389 17395 17390 17411 17415
subst 17389 17390 17218 17394 17416
refl 17386
law 17418
subst 17388 489 17218 17417 17419
* 1 8434
= 17214 17421
= 17213 1
+ 2912 51
spec 17269 51 17270
s 2912
+ 1925 51
= 1 17427
= 17427 1
+ 2912 0
s 17430
+ 1925 0
s 17432
= 17433 208
add0 2912
law 17435
refl 17431
law 17437
subst 17434 17430 2912 17436 17438
addS 2912 0
law 17440
subst 17429 17431 17426 17439 17441
refl 17424
law 17443
subst 17428 17424 17426 17442 17444
= 17213 208
refl 494
law 17447
subst 17446 69 2912 2915 17448
subst 17423 17426 17424 17445 17449
subst 17423 17424 17217 17425 17450
refl 495
law 17452
subst 17422 494 17217 17451 17453
subst 17216 17386 17219 17420 17454
subst 17216 17219 17212 17385 17455
subst 17215 495 17212 17456 17453
+ 17211 51
+ 3141 1925
+ 17225 17459
+ 17460 51
= 17461 1
+ 51 17210
+ 17209 17463
+ 17225 319
+ 51 17234
= 17465 17466
* 17 15997
+ 17468 8
+ 17468 1
+ 5 17470
= 17469 17471
all 17472
spec 34 17209 2048
spec 17473 51 17474
spec 17467 17210 17475
+ 17210 51
+ 17209 17477
+ 17459 51
+ 17225 17479
= 17480 17234
= 17479 1
+ 2832 17217
+ 3141 319
= 17484 17250
spec 17242 51 17243
spec 17485 2912 17486
+ 2832 17424
+ 3141 17427
= 17489 17236
refl 17488
law 17491
subst 17490 17424 17217 17425 17492
+ 17459 1
+ 3141 17267
= 17494 17495
+ 1920 5
+ 17497 1
= 17498 17239
all 17499
spec 23 2832 2048
spec 17500 2912 17501
spec 17496 51 17502
subst 17482 17488 17483 17493 17503
subst 17482 17483 17463 17487 17504
refl 17478
law 17506
subst 17481 17477 17463 17505 17507
+ 17460 1
+ 17225 17494
= 17509 17510
+ 17468 5
+ 17512 1
= 17513 17469
all 17514
spec 23 17209 2048
spec 17515 17210 17516
spec 17511 51 17517
subst 17462 17478 17464 17508 17518
subst 17462 17464 17212 17476 17519
s 17211
= 1 17461
+ 17211 0
s 17523
+ 17460 0
s 17525
= 17526 208
add0 17211
law 17528
refl 17524
law 17530
subst 17527 17523 17211 17529 17531
addS 17211 0
law 17533
subst 17462 17524 17521 17532 17534
refl 17458
law 17536
subst 17522 17458 17521 17535 17537
= 17206 208
= 17205 1
* 1 2912
+ 17541 5
+ 1 17542
* 17 17543
* 5 1925
+ 17545 17
+ 5 17546
* 127 17547
= 17548 1
* 17 17542
+ 70 17550
* 127 17546
+ 163 17552
= 17553 1
+ 2832 17550
+ 3141 17552
= 17556 17236
= 17552 1
* 17 17541
+ 17559 69
* 127 17545
+ 17561 436
= 17562 1
+ 17209 69
+ 17225 436
= 17565 17234
refl 17564
law 17567
subst 17566 69 2912 2915 17568
+ 1 436
= 17562 17570
= 17561 1
* 17 2912
* 1 17573
* 5 16639
= 17575 59
= 16639 1
* 2912 17
spec 5624 17 5625
* 69 17
= 16645 1068
refl 17580
law 17582
subst 17581 69 2912 2915 17583
= 1 16645
spec 5634 17 5635
subst 17585 17580 17573 17586 17583
subst 17577 17580 17578 17584 17587
subst 17577 17578 17208 17579 17588
refl 17574
law 17590
subst 17576 17573 17208 17589 17591
* 2832 2912
spec 3569 2912 3570
* 70 2912
* 163 1925
= 17596 3523
refl 17595
law 17598
subst 17597 70 2832 3034 17599
= 1 17596
spec 3437 2912 3580
subst 17601 17595 17559 17602 17599
subst 17572 17595 17593 17600 17603
subst 17572 17593 17574 17594 17604
subst 17572 17574 17209 17592 17605
refl 17560
law 17607
subst 17571 17559 17209 17606 17608
subst 17563 17564 17223 17569 17609
+ 17545 1
* 127 17611
+ 17561 341
= 17612 17613
spec 16184 17541 16185
spec 17614 5 17615
subst 17558 17560 17223 17610 17616
refl 17555
law 17618
subst 17557 17550 17223 17617 17619
+ 1 17552
= 17553 17621
refl 17551
law 17623
subst 17622 70 2832 3034 17624
subst 17554 17555 17229 17620 17625
spec 16184 1 16185
spec 15407 17542 17627
subst 17549 17551 17229 17626 17628
subst 17549 17229 17211 17245 17629
= 17205 341
= 17204 1
+ 17542 1
+ 17546 5
= 17634 1
+ 17541 13
+ 17545 8
+ 5 17611
= 17637 17638
* 17 2884
+ 17640 8
+ 17640 1
+ 5 17642
= 17641 17643
all 17644
spec 34 17541 2048
spec 17645 1 17646
spec 17639 5 17647
+ 17541 8
+ 17545 18
= 17650 17611
refl 17649
law 17652
subst 17651 8 13 6335 17653
+ 17546 1
+ 17545 25
= 17655 17656
+ 17640 5
+ 17658 1
= 17659 17641
all 17660
spec 23 17541 2048
spec 17661 5 17662
spec 17657 1 17663
subst 17635 17649 17636 17654 17664
subst 17635 17636 17543 17648 17665
= 17204 13
= 17203 1
* 5 17218
* 17 8468
= 17670 1
+ 5 17541
spec 4283 17541 4284
* 5 2832
+ 8969 17674
* 17 3141
+ 2947 17676
= 17677 1
+ 5 17674
+ 17 17676
= 17680 25
= 17676 1
* 64 17
spec 16278 17 16279
* 59 17
* 69 127
= 17686 1068
refl 17685
law 17688
subst 17687 59 64 2835 17689
= 1 17686
spec 84 17 17297
subst 17691 17685 17674 17692 17689
subst 17682 17685 17683 17690 17693
subst 17682 17683 17541 17684 17694
refl 17679
law 17696
subst 17681 17674 17541 17695 17697
+ 1 17676
= 17677 17699
refl 17675
law 17701
subst 17700 8969 5 7818 17702
subst 17678 17679 17672 17698 17703
spec 15423 2832 15424
subst 17671 17675 17672 17704 17705
subst 17671 17672 17542 17673 17706
= 17203 70
refl 490
law 17709
subst 17708 489 17218 17417 17710
subst 17668 17669 17542 17707 17711
refl 491
law 17713
subst 17667 490 17542 17712 17714
subst 17632 17633 17543 17666 17715
refl 492
law 17717
subst 17631 491 17543 17716 17718
subst 17540 17544 17211 17630 17719
refl 493
law 17721
subst 17539 492 17211 17720 17722
subst 17207 17521 17458 17538 17723
subst 17207 17458 17212 17520 17724
subst 17207 17212 495 17457 17725
gen 17726
gen 17727
gen 17728
mp 499 17202 17729
intro 17730
* 12120 5
* 12741 1
s 17733
= 17732 17734
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
= 58 282
imp 17742 89
all 17743
spec 13512 208 2048
spec 323 1 2048
mp 323 17745 17746
spec 3748 127 3761
+ 208 5
= 17749 17
spec 508 5 2048
+ 6 17
= 17752 1
+ 51 13
+ 183 5
= 1 17755
= 17755 1
+ 10390 5
= 17758 1
+ 51 18
= 17760 319
refl 7365
law 17762
subst 17761 8 13 6335 17763
+ 10390 1
+ 51 25
= 17765 17766
spec 7367 5 7368
spec 17767 1 17768
subst 17759 7365 17754 17764 17769
= 17755 13
= 183 1
spec 4283 51 4284
= 1 10409
= 10409 1
= 10413 208
refl 8310
law 17777
subst 17776 5404 5 5406 17778
addS 5 0
law 17780
subst 17775 8310 6 17779 17781
refl 8306
law 17783
subst 17774 8306 6 17782 17784
subst 17772 8306 7363 17773 17785
refl 7
law 17787
subst 17771 6 7363 17786 17788
subst 17757 7364 17754 17770 17789
subst 17756 7 17754 17790 17788
+ 319 5
spec 7366 5 8956
= 17752 42
refl 17749
law 17795
subst 17794 208 319 8331 17796
subst 17753 17792 17754 17793 17797
subst 17753 17754 7 17791 17798
subst 17753 7 17 2048 17799
mp 17750 17751 17800
intro 17801
mp 510 17748 17802
mp 7899 17803 2048
mp 1752 17747 17804
* 13654 5
s 17125
= 17806 17807
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
* 12120 1
* 12119 12119
* 12119 17816
s 17817
= 17815 17818
imp 17819 89
all 17820
= 319 12119
imp 17822 89
all 17823
imp 17824 89
spec 434 467 2048
= 319 655
imp 17827 89
all 17828
imp 17829 89
imp 332 17830
imp 4627 17831
spec 339 183 2048
spec 17832 282 17833
mp 4623 17834 14954
mp 2193 17835 2048
mp 17825 17826 17836
* 650 777
s 17838
* 17839 5
s 17110
= 17840 17841
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
* 648 13653
* 8163 17849
+ 17850 5
* 13654 17851
= 17852 17807
imp 17853 89
all 17854
imp 17855 89
* 386 12119
* 4725 17857
+ 17858 1
spec 17846 17859 2048
* 12120 17859
* 12741 17858
s 17862
= 17861 17863
spec 17854 17858 2048
= 17852 1
* 12120 17858
+ 17867 17815
* 13654 17850
+ 17869 17806
= 17870 1
+ 17867 17818
* 13653 13653
* 13653 17873
s 17874
+ 17869 17875
= 17876 1
* 600 17858
s 17878
+ 17867 17879
* 12679 17850
s 17881
+ 17869 17882
= 17883 1
+ 12120 600
* 17885 17858
s 17886
+ 13654 12679
* 17888 17850
s 17889
* 1 17850
s 17891
= 17890 17892
= 1 12770
= 12770 1
+ 386 183
* 17896 599
s 17897
+ 648 386
* 17899 606
s 17900
= 17901 1
+ 12119 600
s 17903
= 1 17888
+ 13654 1
+ 13653 1
s 17907
= 17906 17908
spec 11 12119 2048
spec 17909 600 17910
refl 17885
law 17912
subst 17905 17885 17904 17911 17913
= 17901 208
* 17899 1
+ 658 391
= 17916 17917
+ 650 5
* 17919 1
+ 14237 59
= 17920 17921
all 17922
spec 80 386 2048
spec 17923 183 17924
spec 17918 599 17925
refl 17898
law 17927
subst 17915 17897 17903 17926 17928
subst 17902 17904 17885 17914 17929
s 5499
= 12770 17931
+ 386 17
s 17933
= 1 17899
addS 386 17
law 17936
refl 17896
law 17938
subst 17935 17896 17934 17937 17939
= 650 208
+ 648 127
= 1 17942
refl 17933
law 17944
subst 17943 17933 142 2048 17945
refl 648
law 17947
subst 17941 142 17933 17946 17948
subst 15551 17934 17896 17940 17949
refl 12741
law 17951
subst 17932 648 17896 17950 17952
subst 17895 17898 17885 17930 17953
subst 17894 12741 17885 17954 17952
refl 17887
law 17956
subst 17893 17885 12741 17955 17957
+ 17867 17878
s 17959
+ 17869 17881
s 17961
= 17962 208
= 1 17889
* 17888 1
* 13654 1
* 12679 1
+ 17966 17967
= 17965 17968
+ 17839 5
* 17970 1
* 17839 1
+ 17972 59
= 17971 17973
all 17974
spec 80 12120 2048
spec 17975 600 17976
spec 17969 17858 17977
refl 17886
law 17979
subst 17964 17886 17959 17978 17980
refl 17960
law 17982
subst 17963 17959 17886 17981 17983
addS 17867 17878
law 17985
subst 17884 17960 17887 17984 17986
subst 17884 17887 17863 17958 17987
+ 17869 208
= 17876 17989
= 1 17881
= 17881 1
* 183 4725
* 599 17857
* 17993 17994
* 606 17849
* 1 17996
= 17997 17874
* 386 8163
= 1 17999
= 17999 1
* 386 4711
* 648 8154
= 18003 658
refl 18002
law 18005
subst 18004 4711 599 2048 18006
+ 17545 3141
+ 2912 18008
+ 5 18009
= 1 18003
= 18003 1
+ 5 2912
* 8614 18013
* 8616 15979
= 18015 1
+ 18013 18008
+ 15979 1
+ 17 17267
= 18018 18019
spec 15301 2912 15302
spec 18020 18008 18021
* 51 18013
* 127 18013
+ 18023 18024
* 51 15979
* 142 15979
+ 18026 18027
= 18028 1
+ 18013 18024
+ 15979 18027
= 18031 18018
= 18027 1
+ 3141 17545
spec 8474 17545 8475
* 127 2912
+ 163 18036
* 142 1925
+ 161 18038
= 18039 1
+ 3141 18036
+ 1920 18038
= 18042 8472
= 18038 1
* 5 436
* 17 1784
= 18046 70
refl 18045
law 18048
subst 18047 436 1925 3532 18049
* 3141 17
spec 3434 17 3440
* 163 17
* 161 127
= 18054 1068
refl 18053
law 18056
subst 18055 163 3141 3446 18057
= 1 18054
spec 3452 17 3458
subst 18059 18053 18036 18060 18057
subst 18044 18053 18051 18058 18061
subst 18044 18051 18045 18052 18062
subst 18044 18045 17545 18050 18063
refl 18041
law 18065
subst 18043 18036 17545 18064 18066
+ 1 18038
= 18039 18068
refl 18037
law 18070
subst 18069 163 3141 3446 18071
subst 18040 18041 18034 18067 18072
* 142 25
+ 161 1690
= 18074 18075
* 282 8
+ 1655 1657
= 18077 18078
all 18079
spec 74 127 2048
spec 18080 5 18081
spec 18076 2912 18082
subst 18033 18037 18034 18073 18083
subst 18033 18034 18008 18035 18084
refl 18030
law 18086
subst 18032 18024 18008 18085 18087
+ 1 18027
= 18028 18089
= 18026 1
* 51 2912
+ 248 18092
+ 8281 16717
= 18094 1
+ 5 18092
+ 17 16717
= 18097 25
spec 56 2912 2048
refl 18096
law 18100
subst 18098 18092 2912 18099 18101
+ 1 16717
= 18094 18103
refl 18093
law 18105
subst 18104 248 5 8630 18106
subst 18095 18096 18013 18102 18107
spec 16737 2912 16738
subst 18091 18093 18013 18108 18109
refl 18025
law 18111
subst 18090 18023 18013 18110 18112
subst 18029 18030 18017 18088 18113
spec 8637 18013 8638
subst 18016 18025 18017 18114 18115
subst 18016 18017 18010 18022 18116
* 8614 4711
* 8616 8154
= 18119 8635
= 8154 1
* 10390 5
* 8614 17
= 18123 1
+ 248 69
+ 8281 436
= 18126 1
+ 5 69
+ 17 436
= 18129 25
refl 18128
law 18131
subst 18130 69 2912 2915 18132
= 18126 17570
refl 18125
law 18135
subst 18134 248 5 8630 18136
subst 18127 18128 18013 18133 18137
= 16811 16814
spec 7417 17 7418
spec 18139 5 18140
subst 18124 18125 18013 18138 18141
= 8154 2832
refl 4711
law 18144
subst 18143 183 10390 10424 18145
subst 18121 18122 18013 18142 18146
refl 18118
law 18148
subst 18120 4711 18013 18147 18149
* 1 8154
= 18003 18151
subst 18152 386 8614 8661 18006
subst 18012 18118 18014 18150 18153
subst 18012 18014 18010 18117 18154
subst 18011 18002 18010 18155 18006
* 10390 8611
+ 17 1920
* 8614 18158
= 18159 1
+ 2912 17545
+ 8611 18161
+ 1925 17640
+ 18158 18163
= 18164 1
+ 3141 18161
+ 5 18166
+ 1920 18163
+ 17 18168
= 18169 25
= 18168 1
+ 2912 18034
+ 1920 17640
+ 1925 18173
= 18174 17267
refl 18172
law 18176
subst 18175 18034 18008 18035 18177
+ 1920 17267
+ 1925 8472
= 18179 18180
+ 884 8
+ 884 1
+ 5 18183
= 18182 18184
all 18185
spec 34 3141 2048
spec 18186 2912 18187
spec 18181 17545 18188
subst 18171 18172 18009 18178 18189
refl 18167
law 18191
subst 18170 18166 18009 18190 18192
+ 18158 1
+ 17 8472
= 18194 18195
spec 15301 3141 15302
spec 18196 18161 18197
subst 18165 18167 18010 18193 18198
* 51 8611
* 17 8611
+ 18200 18201
* 51 18158
* 127 18158
+ 18203 18204
= 18205 1
+ 8611 18201
+ 18158 18204
= 18208 18194
= 18204 1
+ 69 17676
* 127 1920
+ 436 18212
= 18213 1
+ 2912 17676
+ 1925 18212
= 18216 17267
= 18212 1
* 2912 127
spec 5624 127 5625
* 436 142
= 18221 2569
refl 17686
law 18223
subst 18222 69 2912 2915 18224
= 1 18221
spec 5634 127 5635
subst 18226 17686 17676 18227 18224
subst 18218 17686 18219 18225 18228
subst 18218 18219 17545 18220 18229
refl 18215
law 18231
subst 18217 17676 17545 18230 18232
+ 1 18212
= 18213 18234
refl 18211
law 18236
subst 18235 69 2912 2915 18237
subst 18214 18215 18161 18233 18238
* 127 25
+ 436 341
= 18240 18241
spec 16184 5 16185
spec 18242 3141 18243
subst 18210 18211 18161 18239 18244
refl 18207
law 18246
subst 18209 18201 18161 18245 18247
+ 1 18204
= 18205 18249
= 18203 1
+ 248 17357
* 51 1920
+ 8281 18253
= 18254 1
+ 5 17357
+ 17 18253
= 18257 25
spec 56 3141 2048
refl 18256
law 18260
subst 18258 17357 3141 18259 18261
+ 1 18253
= 18254 18263
refl 18252
law 18265
subst 18264 248 5 8630 18266
subst 18255 18256 8611 18262 18267
spec 16737 3141 16738
subst 18251 18252 8611 18268 18269
refl 18202
law 18271
subst 18250 18200 8611 18270 18272
subst 18206 18207 18162 18248 18273
spec 18139 8611 18140
subst 18160 18202 18162 18274 18275
subst 18160 18162 18010 18199 18276
* 10390 4725
* 8614 8163
= 18279 16811
refl 18278
law 18281
subst 18280 4725 8611 8665 18282
* 1 8163
= 17999 18284
refl 17993
law 18286
subst 18285 183 10390 10424 18287
subst 18001 18278 18157 18283 18288
subst 18001 18157 18010 18277 18289
subst 18001 18010 18002 18156 18290
subst 18001 18002 12119 18007 18291
subst 18000 17993 12119 18292 18287
* 13653 1
= 18294 17874
= 1 17996
= 17996 1
* 599 386
* 18298 12119
* 606 648
* 18300 13653
* 1 13653
= 18301 18302
spec 5500 386 5501
refl 18299
law 18305
subst 18303 18298 12119 18304 18306
= 1 18301
* 18300 1
* 606 658
= 18309 18310
spec 5527 386 5528
spec 18311 12119 18312
subst 18308 18299 17994 18313 18306
subst 18297 18299 17816 18307 18314
refl 17994
law 18316
subst 18296 17994 17816 18315 18317
refl 17817
law 18319
subst 18295 17816 17994 18318 18320
subst 17998 12119 17993 18293 18321
* 8163 1
* 12679 18323
* 17999 2687
= 18324 18325
* 12725 59
* 655 4020
= 18327 18328
all 18329
* 7633 59
* 1041 70
= 18331 18332
all 18333
all 18334
spec 442 183 2048
spec 18335 599 18336
spec 18330 4725 18337
spec 18326 17857 18338
subst 17992 17995 17817 18322 18339
refl 17878
law 18341
subst 17991 17878 17817 18340 18342
refl 17872
law 18344
subst 17990 17817 17878 18343 18345
subst 17877 17880 17863 17988 18346
+ 17869 1
= 17870 18348
refl 17868
law 18350
subst 18349 17815 17818 2048 18351
subst 17871 17872 17863 18347 18352
+ 17850 1
* 13654 18354
+ 17869 17966
= 18355 18356
* 17839 8
+ 17840 17972
= 18358 18359
all 18360
spec 74 12120 2048
spec 18361 17858 18362
spec 18357 1 18363
subst 17866 17868 17863 18353 18364
mp 17864 17865 18365
intro 18366
mp 17856 17860 18367
intro 18368
mp 17848 2048 18369
intro 18370
gen 18371
mp 17821 17837 18372
intro 18373
dne 18374
mp 17814 2048 18375
intro 18376
gen 18377
mp 17744 17805 18378
intro 18379
dne 18380
mp 17741 2048 18381
intro 18382
gen 18383
mp 465 2048 18384
intro 18385
dne 18386
intro 18387
intro 18388
intro 18389
intro 18390
gen 18391
gen 18392
gen 18393
gen 18394
mp 488 17731 18395
intro 18396
* 1784 69
= 18398 1
* 127 83
* 127 69
* 142 18401
= 18402 1
* 127 16277
* 161 163
= 1 18405
spec 3452 70 3458
refl 438
law 18408
subst 18406 438 18404 18407 18409
= 18402 1690
= 18401 1
* 17 163
= 1 18413
= 18413 1
= 18413 70
refl 16277
law 18417
subst 18416 70 2832 3034 18418
subst 18415 17674 17541 17695 18419
subst 18414 16277 17541 18420 18418
* 17 64
= 18036 1
* 1 69
= 18045 59
refl 18424
law 18426
subst 18425 69 2912 2915 18427
* 2832 5
spec 3569 5 3570
* 70 5
= 18053 2832
refl 18431
law 18433
subst 18432 70 2832 3034 18434
= 1 18053
spec 3437 5 3580
subst 18436 18431 18422 18437 18434
subst 18423 18431 18429 18435 18438
subst 18423 18429 18424 18430 18439
subst 18423 18424 17541 18428 18440
= 18401 341
refl 83
law 18443
subst 18442 59 64 2835 18444
subst 18412 18422 17541 18441 18445
subst 18412 17541 16277 18421 18446
refl 18400
law 18448
subst 18411 83 16277 18447 18449
subst 18403 18404 438 18410 18450
spec 16653 59 16654
subst 18399 18400 438 18451 18452
gen 18453
gen 18454
gen 18455
gen 18456
mp 443 18397 18457
intro 18458
* 17 1447
s 18460
= 4714 18461
imp 18462 89
all 18463
imp 18464 89
s 59
* 6 18466
= 18467 429
spec 18463 18466 2048
s 64
* 208 18470
* 1 7615
s 18472
= 18471 18473
* 6 5
s 18475
* 8843 18476
= 18477 1
+ 7615 18472
+ 7615 18479
+ 7615 18480
+ 1 18481
+ 1 18482
+ 1 18483
+ 51 18484
+ 51 18485
* 208 8110
s 18487
* 6 1352
s 18489
= 1 18490
= 18490 1
+ 18485 51
+ 427 428
+ 427 18494
+ 427 18495
+ 5 18496
+ 5 18497
+ 5 18498
+ 51 18499
+ 18500 51
= 18501 1
+ 18484 51
+ 51 18503
+ 18499 51
+ 51 18505
= 18506 319
= 18505 1
+ 51 18483
+ 1 18509
spec 16767 18483 16769
+ 18483 51
+ 1 18512
+ 18498 51
+ 5 18514
= 18515 8
= 18514 1
+ 51 18482
+ 1 18518
spec 16767 18482 16769
+ 18482 51
+ 1 18521
+ 18497 51
+ 5 18523
= 18524 8
= 18523 1
+ 51 18481
+ 1 18527
spec 16767 18481 16769
+ 18481 51
+ 1 18530
+ 18496 51
+ 5 18532
= 18533 8
= 18532 1
+ 51 18480
+ 7615 18536
+ 427 319
= 18538 9065
spec 9056 51 9057
spec 18539 18480 18540
+ 18480 51
+ 7615 18542
+ 18495 51
+ 427 18544
= 18545 1358
= 18544 1
+ 51 18479
+ 7615 18548
spec 18539 18479 18540
+ 18479 51
+ 7615 18551
+ 18494 51
+ 427 18553
= 18554 1358
= 18553 1
+ 51 18472
+ 7615 18557
spec 18539 18472 18540
+ 18472 51
+ 7615 18560
+ 428 51
+ 427 18562
= 18563 1358
+ 428 1
+ 1 428
= 18565 18566
spec 15 18472 2048
spec 18567 51 18568
refl 18561
law 18570
subst 18564 18560 18557 18569 18571
+ 18494 1
+ 427 18565
= 18573 18574
+ 1447 5
+ 18576 1
= 18577 9053
all 18578
spec 23 7615 2048
spec 18579 18472 18580
spec 18575 51 18581
subst 18556 18561 18558 18572 18582
subst 18556 18558 18548 18559 18583
refl 18552
law 18585
subst 18555 18551 18548 18584 18586
+ 18495 1
+ 427 18573
= 18588 18589
spec 18579 18479 18580
spec 18590 51 18591
subst 18547 18552 18549 18587 18592
subst 18547 18549 18536 18550 18593
refl 18543
law 18595
subst 18546 18542 18536 18594 18596
+ 18496 1
+ 427 18588
= 18598 18599
spec 18579 18480 18580
spec 18600 51 18601
subst 18535 18543 18537 18597 18602
subst 18535 18537 18527 18541 18603
refl 18531
law 18605
subst 18534 18530 18527 18604 18606
+ 18497 1
+ 5 18598
= 18608 18609
spec 22 18481 15343
spec 18610 51 18611
subst 18526 18531 18528 18607 18612
subst 18526 18528 18518 18529 18613
refl 18522
law 18615
subst 18525 18521 18518 18614 18616
+ 18498 1
+ 5 18608
= 18618 18619
spec 22 18482 15343
spec 18620 51 18621
subst 18517 18522 18519 18617 18622
subst 18517 18519 18509 18520 18623
refl 18513
law 18625
subst 18516 18512 18509 18624 18626
+ 18499 1
+ 5 18618
= 18628 18629
spec 22 18483 15343
spec 18630 51 18631
subst 18508 18513 18510 18627 18632
subst 18508 18510 18485 18511 18633
refl 18504
law 18635
subst 18507 18503 18485 18634 18636
+ 18500 1
+ 51 18628
= 18638 18639
spec 7367 18484 7368
spec 18640 51 18641
subst 18502 18504 18486 18637 18642
s 18485
= 1 18501
+ 18485 0
s 18646
+ 18500 0
s 18648
= 18649 208
add0 18485
law 18651
refl 18647
law 18653
subst 18650 18646 18485 18652 18654
addS 18485 0
law 18656
subst 18502 18647 18644 18655 18657
refl 18493
law 18659
subst 18645 18493 18644 18658 18660
= 18490 208
= 18489 1
* 319 8950
+ 5 427
+ 5 18665
+ 51 18666
* 7363 18667
= 18668 1
+ 1 18480
+ 8950 18670
+ 5 18495
+ 18667 18672
= 18673 1
+ 8949 18670
+ 51 18675
+ 18666 18672
+ 51 18677
= 18678 319
= 18677 1
+ 8948 18670
+ 1 18681
+ 18665 18672
+ 5 18683
= 18684 8
= 18683 1
+ 7615 18670
+ 1 18687
+ 427 18672
+ 5 18689
= 18690 8
spec 9052 18480 9058
refl 18688
law 18693
subst 18691 18687 18482 18692 18694
+ 18665 1
= 18696 9051
spec 22 7615 15343
spec 18697 18670 18698
subst 18686 18688 18483 18695 18699
refl 18682
law 18701
subst 18685 18681 18483 18700 18702
+ 18666 1
+ 5 18696
= 18704 18705
spec 22 8948 15343
spec 18706 18670 18707
subst 18680 18682 18484 18703 18708
refl 18676
law 18710
subst 18679 18675 18484 18709 18711
+ 18667 1
+ 51 18704
= 18713 18714
spec 7367 8949 7368
spec 18715 18670 18716
subst 18674 18676 18485 18712 18717
* 51 8950
* 1 8950
+ 18719 18720
* 51 18667
* 5 18667
+ 18722 18723
= 18724 1
+ 8950 18720
+ 18667 18723
= 18727 18713
= 18723 1
* 1 8949
+ 52 18730
* 5 18666
+ 8969 18732
= 18733 1
+ 1 18730
+ 5 18732
= 18736 8
= 18732 1
* 1 8948
+ 7615 18739
* 5 18665
+ 427 18741
= 18742 1358
* 5 8
+ 427 59
= 18744 18745
spec 73 1 8980
spec 18746 7615 18747
refl 18740
law 18749
subst 18743 18739 18479 18748 18750
spec 18746 8948 18747
subst 18738 18740 18480 18751 18752
refl 18735
law 18754
subst 18737 18730 18480 18753 18755
+ 1 18732
= 18733 18757
refl 18731
law 18759
subst 18758 52 1 8973 18760
subst 18734 18735 18670 18756 18761
spec 8979 8949 8981
subst 18729 18731 18670 18762 18763
refl 18726
law 18765
subst 18728 18720 18670 18764 18766
+ 1 18723
= 18724 18768
= 18722 1
* 51 8949
+ 1338 18771
* 51 18666
+ 1338 18773
= 18774 1
+ 51 18771
+ 51 18773
= 18777 319
= 18773 1
* 51 8948
+ 55 18780
* 51 18665
+ 248 18782
= 18783 1
+ 1 18780
+ 5 18782
= 18786 8
= 18782 1
* 51 7615
+ 55 18789
* 51 427
+ 248 18791
= 18792 1
+ 1 18789
+ 5 18791
= 18795 8
spec 56 7615 2048
refl 18794
law 18798
subst 18796 18789 7615 18797 18799
+ 1 18791
= 18792 18801
refl 18790
law 18803
subst 18802 55 1 8324 18804
subst 18793 18794 8948 18800 18805
spec 7397 1 7398
spec 7396 7615 18807
subst 18788 18790 8948 18806 18808
refl 18785
law 18810
subst 18787 18780 8948 18809 18811
+ 1 18782
= 18783 18813
refl 18781
law 18815
subst 18814 55 1 8324 18816
subst 18784 18785 8949 18812 18817
spec 7396 8948 18807
subst 18779 18781 8949 18818 18819
refl 18776
law 18821
subst 18778 18771 8949 18820 18822
+ 1 18773
= 18774 18824
refl 18772
law 18826
subst 18825 1338 51 7381 18827
subst 18775 18776 8950 18823 18828
spec 7393 8949 7399
subst 18770 18772 8950 18829 18830
refl 18721
law 18832
subst 18769 18719 8950 18831 18833
subst 18725 18726 18671 18767 18834
spec 7416 8950 9010
subst 18669 18721 18671 18835 18836
subst 18669 18671 18485 18718 18837
* 319 8110
* 7363 1352
= 18840 7414
refl 18839
law 18842
subst 18841 8110 8950 9026 18843
* 1 1352
= 18489 18845
refl 18487
law 18847
subst 18846 208 319 8331 18848
subst 18663 18839 18664 18844 18849
subst 18663 18664 18485 18838 18850
refl 18488
law 18852
subst 18662 18487 18485 18851 18853
subst 18492 18644 18493 18661 18854
subst 18492 18493 18486 18643 18855
subst 18491 18488 18486 18856 18853
+ 51 8948
* 7361 18858
+ 51 7363
+ 51 18665
* 18860 18861
= 18862 1
+ 1 18670
+ 51 18864
+ 18858 18865
+ 5 18672
+ 51 18867
+ 18861 18868
= 18869 1
+ 8948 18865
+ 51 18871
+ 18665 18868
+ 51 18873
= 18874 319
= 18873 1
+ 7615 18865
+ 1 18877
+ 427 18868
+ 5 18879
= 18880 8
= 18879 1
+ 7615 18864
+ 51 18883
+ 427 18867
+ 51 18885
= 18886 319
= 18885 1
spec 9052 18670 9058
subst 18888 18688 18483 18695 18889
refl 18884
law 18891
subst 18887 18883 18483 18890 18892
spec 18539 18864 18540
subst 18882 18884 18509 18893 18894
refl 18878
law 18896
subst 18881 18877 18509 18895 18897
spec 18697 18865 18698
subst 18876 18878 18510 18898 18899
subst 18876 18510 18485 18511 18900
refl 18872
law 18902
subst 18875 18871 18485 18901 18903
+ 18861 1
+ 51 18696
= 18905 18906
spec 7367 8948 7368
spec 18907 18865 18908
subst 18870 18872 18486 18904 18909
* 51 18858
* 319 18858
+ 18911 18912
* 51 18861
* 7363 18861
+ 18914 18915
= 18916 1
+ 18858 18912
+ 18861 18915
= 18919 18905
= 18915 1
+ 1 18479
+ 18858 18922
+ 5 18494
+ 18861 18924
= 18925 1
+ 8948 18922
+ 51 18927
+ 18665 18924
+ 51 18929
= 18930 319
= 18929 1
+ 7615 18922
+ 1 18933
+ 427 18924
+ 5 18935
= 18936 8
spec 9052 18479 9058
refl 18934
law 18939
subst 18937 18933 18670 18938 18940
spec 18697 18922 18698
subst 18932 18934 18864 18941 18942
refl 18928
law 18944
subst 18931 18927 18864 18943 18945
spec 18907 18922 18908
subst 18926 18928 18865 18946 18947
* 1 18858
+ 18911 18949
* 5 18861
+ 18914 18951
= 18952 1
+ 18858 18949
+ 18861 18951
= 18955 18905
= 18951 1
+ 52 18739
+ 8969 18741
= 18959 1
+ 1 18739
+ 5 18741
= 18962 8
refl 18961
law 18964
subst 18963 18739 18479 18748 18965
+ 1 18741
= 18959 18967
refl 18958
law 18969
subst 18968 52 1 8973 18970
subst 18960 18961 18922 18966 18971
spec 8979 8948 8981
subst 18957 18958 18922 18972 18973
refl 18954
law 18975
subst 18956 18949 18922 18974 18976
+ 1 18951
= 18952 18978
= 18914 1
+ 1338 18780
+ 1338 18782
= 18982 1
+ 51 18780
+ 51 18782
= 18985 319
refl 18984
law 18987
subst 18986 18780 8948 18809 18988
= 18982 18813
refl 18981
law 18991
subst 18990 1338 51 7381 18992
subst 18983 18984 18858 18989 18993
spec 7393 8948 7399
subst 18980 18981 18858 18994 18995
refl 18950
law 18997
subst 18979 18911 18858 18996 18998
subst 18953 18954 18923 18977 18999
spec 7416 18858 9010
subst 18921 18950 18923 19000 19001
subst 18921 18923 18865 18948 19002
refl 18918
law 19004
subst 18920 18912 18865 19003 19005
+ 1 18915
= 18916 19007
refl 18913
law 19009
subst 19008 18911 18858 18996 19010
subst 18917 18918 18866 19006 19011
* 18860 1
+ 55 7414
= 19013 19014
spec 7417 319 7418
spec 19015 18858 19016
subst 18863 18913 18866 19012 19017
subst 18863 18866 18486 18910 19018
* 208 1
s 19020
* 7361 19021
* 18860 18476
= 19023 19013
= 18476 1
+ 8948 51
+ 18665 51
= 19027 1
+ 1 9028
spec 16767 7615 16769
+ 1 9073
+ 5 9075
= 19032 8
refl 19031
law 19034
subst 19033 9073 9028 9074 19035
spec 18697 51 18698
subst 19028 19031 19029 19036 19037
subst 19028 19029 18858 19030 19038
s 8948
= 1 19027
+ 8948 0
s 19042
+ 18665 0
s 19044
= 19045 208
add0 8948
law 19047
refl 19043
law 19049
subst 19046 19042 8948 19048 19050
addS 8948 0
law 19052
subst 19028 19043 19040 19051 19053
refl 19026
law 19055
subst 19041 19026 19040 19054 19056
= 18476 208
= 18475 1
* 319 1
* 7363 5
= 19061 1
+ 55 7615
+ 248 427
= 19064 8971
refl 19063
law 19066
subst 19065 55 1 8324 19067
spec 7416 1 9010
subst 19062 19063 8948 19068 19069
= 18475 64
refl 19020
law 19072
subst 19071 208 319 8331 19073
subst 19059 19060 8948 19070 19074
refl 19021
law 19076
subst 19058 19020 8948 19075 19077
subst 19025 19040 19026 19057 19078
subst 19025 19026 18858 19039 19079
refl 19022
law 19081
subst 19024 19021 18858 19080 19082
* 1 18476
= 18477 19084
s 208
= 8843 1
+ 319 51
+ 7363 51
= 19089 1
+ 51 7451
+ 51 8306
= 19092 319
refl 19091
law 19094
subst 19093 7451 319 8305 19095
spec 7366 51 8956
subst 19090 19091 7361 19096 19097
s 319
= 1 19089
+ 319 0
s 19101
+ 7363 0
s 19103
= 19104 208
add0 319
law 19106
refl 19102
law 19108
subst 19105 19101 319 19107 19109
addS 319 0
law 19111
subst 19090 19102 19099 19110 19112
refl 19088
law 19114
subst 19100 19088 19099 19113 19115
= 8843 208
refl 19086
law 19118
subst 19117 208 319 8331 19119
subst 19087 19099 19088 19116 19120
subst 19087 19088 7361 19098 19121
* 19086 19021
refl 19123
law 19124
subst 19085 19086 7361 19122 19125
subst 18478 19022 18859 19083 19126
subst 18478 18859 18486 19019 19127
subst 18478 18486 18488 18857 19128
subst 18474 208 5 6862 19129
mp 18468 18469 19130
intro 19131
mp 18465 2048 19132
intro 19133
gen 19134
mp 211 6855 19135
intro 19136
dne 19137
intro 19138
gen 19139
mp 435 18459 19140
intro 19141
spec 213 1 2048
mp 207 19143 4986
intro 19144
gen 19145
mp 426 19142 19146
intro 19147
imp 413 89
all 19149
= 14038 17
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 703 19155
imp 19156 89
imp 19157 89
all 19158
imp 19159 89
* 208 5
spec 403 19161 2048
spec 19160 17 19162
imp 711 89
all 19164
imp 19165 89
spec 19164 1 2048
imp 14045 711
* 468 1
+ 19169 5
= 19170 599
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
imp 11842 19175
imp 19176 89
imp 19177 11851
all 19178
= 406 606
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
imp 272 19184
imp 19185 89
= 606 274
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 272 19191
imp 19192 89
imp 19186 19193
all 19194
all 19195
spec 417 127 2048
spec 19196 17 19197
spec 19179 5 19198
spec 19168 1 19199
mp 413 19200 2048
mp 281 19167 19201
intro 19202
mp 19166 2048 19203
intro 19204
gen 19205
mp 19150 19163 19206
intro 19207
dne 19208
gen 19209
gen 19210
gen 19211
mp 424 19148 19212
intro 19213
mp 412 2048 14184
intro 19215
dne 19216
mp 272 2048 19217
mp 410 2048 2048
intro 19219
intro 19220
mp 412 2048 19221
intro 19222
dne 19223
spec 551 1 2048
= 1 14197
subst 19226 406 142 2048 14205
subst 4690 406 274 14206 19227
mp 275 19225 19228
intro 19229
mp 553 2048 19230
intro 19231
gen 19232
mp 409 19224 19233
intro 19234
dne 19235
mp 278 19218 19236
intro 19237
intro 19238
gen 19239
gen 19240
gen 19241
gen 19242
mp 418 19214 19243
intro 19244
= 392 183
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
imp 390 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 402 19255
all 19256
= 6867 0
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 6866 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
ind 402
+ 58 0
= 19269 0
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
imp 323 19274
imp 19275 89
spec 19265 0 2048
mp 323 2048 17746
* 208 0
+ 19279 0
= 19280 0
spec 19271 0 2048
* 6 0
+ 19283 0
= 19284 1
mul0 208
law 19286
add0 19279
law 19288
subst 19285 19279 0 19287 19289
mp 19281 19282 19290
intro 19291
mp 19273 19278 19292
intro 19293
mp 19276 19277 19294
intro 19295
mp 19267 19268 19296
+ 658 5
= 19298 386
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
imp 3740 19303
imp 19304 89
imp 19305 89
all 19306
imp 19307 89
mp 396 2048 2048
intro 19309
intro 19310
mp 398 2048 19311
intro 19312
dne 19313
+ 14237 5
= 19315 648
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
imp 6893 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
= 6 386
imp 19326 89
= 8777 648
imp 19328 89
all 19329
imp 19330 89
+ 658 183
= 19332 386
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
imp 19331 19337
imp 19338 89
spec 19323 6 2048
imp 17772 89
imp 19341 8873
imp 3756 19342
spec 225 6 2048
spec 19343 386 19344
mp 13393 19345 2048
mp 19327 19346 2048
mp 19331 2048 19347
+ 391 6
= 19349 183
spec 19334 1 2048
+ 655 183
= 19352 1
s 392
s 14227
= 19355 208
refl 19354
law 19357
subst 19356 392 17 2048 19358
addS 391 5
law 19360
subst 19353 19354 183 19359 19361
mp 19350 19351 19362
intro 19363
mp 19336 19348 19364
intro 19365
mp 19339 19340 19366
intro 19367
mp 19325 2048 19368
intro 19369
+ 658 0
= 19371 386
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
imp 4627 19376
imp 19377 89
spec 19323 0 2048
spec 323 127 2048
mp 4627 2048 19380
* 386 208
+ 19382 0
= 19383 183
spec 19373 208 2048
+ 14644 0
= 19386 1
+ 391 386
= 14491 1
+ 64 1
+ 64 183
= 19390 19391
= 1 648
= 1 183
refl 6
law 19395
subst 19394 6 386 2048 19396
refl 386
law 19398
subst 19393 386 6 19397 19399
+ 58 6
refl 19401
law 19402
subst 19392 6 386 19400 19403
subst 19389 19349 183 19362 19404
mulS 386 1
law 19406
add0 19382
law 19408
subst 19387 19382 19388 19407 19409
subst 19387 19388 183 19405 19410
mp 19384 19385 19411
intro 19412
mp 19375 19381 19413
intro 19414
mp 19378 19379 19415
intro 19416
mp 19325 2048 19417
intro 19418
mp 19327 19370 19419
intro 19420
dne 19421
mp 19325 2048 19422
intro 19423
gen 19424
mp 395 19314 19425
intro 19426
dne 19427
intro 19428
mp 398 2048 14383
intro 19430
dne 19431
mp 390 19429 19432
mp 19308 2048 19433
intro 19434
gen 19435
mp 401 2048 19436
intro 19437
dne 19438
intro 19439
gen 19440
mp 19257 19297 19441
gen 19442
mp 404 19245 19443
intro 19444
imp 8878 371
imp 332 19446
all 19447
imp 19448 375
imp 19449 89
imp 19450 89
imp 332 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 383 19456
all 19457
imp 1542 371
imp 332 19459
all 19460
imp 19461 215
imp 19462 89
imp 19463 89
imp 332 19464
imp 19465 89
imp 19466 89
all 19467
imp 19468 89
ind 383
= 59 183
imp 19471 89
all 19472
imp 19473 89
imp 1542 19474
imp 332 19475
all 19476
imp 117 89
imp 19477 19478
imp 19479 89
imp 19480 89
imp 323 19481
imp 19482 89
spec 19467 208 2048
= 319 0
imp 19485 89
all 19486
imp 19487 89
spec 196 0 2048
spec 4636 1 4637
spec 4635 0 19490
mp 332 19491 2048
mp 1542 19492 2048
mp 19488 19489 19493
intro 19494
dne 19495
intro 19496
intro 19497
gen 19498
mp 19477 2048 19499
mp 117 19500 14020
intro 19501
mp 19480 19278 19502
intro 19503
mp 19483 19484 19504
intro 19505
mp 19469 19470 19506
= 8 648
imp 19508 89
all 19509
imp 19510 89
imp 19511 371
imp 332 19512
all 19513
imp 19514 7930
imp 19515 89
imp 19516 89
imp 332 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
* 5 183
= 319 19523
imp 19524 89
all 19525
imp 19526 89
* 17 386
= 59 19528
imp 19529 89
all 19530
imp 19531 89
imp 8878 19532
imp 332 19533
all 19534
= 128 19523
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 19535 19540
imp 19541 89
imp 19542 89
imp 19527 19543
imp 19544 89
spec 19520 9020 2048
spec 339 1 2048
spec 338 6 19547
mp 332 19548 2048
spec 323 5 2048
mp 5006 19549 19550
mp 19527 2048 19551
imp 19394 89
spec 2932 183 2934
imp 451 503
imp 332 19555
spec 19556 1 2048
mp 332 19557 2048
spec 354 17 3741
spec 224 183 9178
mp 8878 19560 2048
mp 19553 19561 2048
mp 390 19559 19562
mp 367 19558 19563
mp 371 19554 19564
mp 19532 2048 19565
intro 19566
= 64 19523
spec 19530 5 2048
= 2832 19528
subst 1283 1 183 2048 2401
* 1 386
= 391 19572
spec 66 183 2048
spec 19573 5 19574
subst 19570 183 1 19571 19575
mp 19568 19569 19576
intro 19577
mp 19532 2048 19578
intro 19579
mp 19553 19567 19580
intro 19581
dne 19582
intro 19583
intro 19584
gen 19585
mp 19535 2048 19586
= 8 19523
imp 19588 89
all 19589
imp 19590 89
spec 9251 1 9252
spec 14878 9020 19592
mp 136 19593 2048
spec 362 1 2048
spec 361 6 19595
mp 5006 19596 19550
mp 19591 19594 19597
mp 19539 19587 19598
intro 19599
mp 19542 19552 19600
intro 19601
mp 19545 19546 19602
intro 19603
intro 19604
mp 136 2048 2048
intro 19606
intro 19607
mp 376 2048 19608
intro 19609
dne 19610
mp 136 19605 19611
intro 19612
mp 374 2048 2048
intro 19614
intro 19615
mp 376 2048 19616
intro 19617
dne 19618
mp 374 19613 19619
intro 19620
mp 377 2048 2048
intro 19622
intro 19623
mp 379 2048 19624
intro 19625
dne 19626
mp 377 19621 19627
intro 19628
mp 379 2048 13359
intro 19630
dne 19631
mp 332 19629 19632
intro 19633
mp 380 19634 2048
mp 19522 2048 19635
intro 19636
gen 19637
mp 382 2048 19638
intro 19639
dne 19640
intro 19641
gen 19642
mp 19458 19507 19643
gen 19644
mp 385 19445 19645
intro 19646
+ 2947 1
= 19648 69
imp 19649 89
all 19650
imp 19651 89
= 25 2947
imp 19653 89
all 19654
imp 19655 89
= 128 16172
imp 19657 89
all 19658
imp 19659 89
+ 16172 1
= 19661 5
imp 19662 89
all 19663
imp 19664 89
imp 19665 136
imp 19660 19666
spec 14879 8969 14880
spec 19667 59 19668
= 5 8969
spec 14735 8969 14736
= 1 2947
refl 8969
law 19673
subst 19672 8969 5 7818 19674
mp 19670 19671 19675
mp 19656 19669 19676
= 19661 163
imp 19678 89
all 19679
imp 19680 89
imp 332 19681
imp 3625 19682
= 162 1688
imp 19684 89
all 19685
imp 19686 89
imp 123 19687
imp 7996 19688
all 19689
spec 7924 5 7925
spec 19690 51 19691
spec 19683 1 19692
mp 3621 19693 3647
mp 332 19694 2048
mp 19652 19677 19695
intro 19696
gen 19697
gen 19698
mp 363 19647 19699
intro 19700
+ 10409 1
= 19702 8306
imp 19703 89
all 19704
imp 19705 89
= 6374 18
imp 19707 89
all 19708
imp 19709 89
imp 19710 14876
all 19711
spec 181 5 2048
spec 19712 1 19713
spec 179 51 19714
= 184 8306
imp 19716 89
all 19717
imp 19718 89
= 19702 183
imp 19720 89
all 19721
imp 19722 89
+ 8643 1
= 19724 386
imp 19725 89
all 19726
imp 19727 89
= 19724 5
imp 19729 89
all 19730
imp 19731 89
imp 3756 19732
imp 19728 19733
+ 8645 1
= 19735 17
imp 19736 89
all 19737
imp 19738 89
= 19735 5
imp 19740 89
all 19741
imp 19742 89
imp 123 19743
imp 19739 19744
all 19745
spec 140 8306 2048
spec 19746 6 19747
spec 19734 7451 19748
= 8306 6
imp 17775 19732
spec 125 8306 2048
spec 19751 6 19752
subst 19394 6 7363 17786 19396
subst 17775 7363 6 19754 17773
mp 19750 19753 19755
mp 19723 19749 19756
= 7 8306
imp 19758 89
all 19759
imp 19760 89
spec 7736 7451 7741
mp 188 19762 2048
= 208 7451
spec 8299 7451 8300
subst 8307 7451 319 8305 8321
subst 8298 319 7451 19766 8331
mp 19764 19765 19767
mp 19761 19763 19768
mp 19719 19757 19769
mp 19706 19715 19770
intro 19771
gen 19772
gen 19773
mp 356 19701 19774
intro 19775
= 1690 436
imp 19777 89
all 19778
imp 19779 89
* 127 64
= 19781 69
spec 19778 64 2048
* 142 2912
= 19784 1
* 341 5
* 1688 17
= 19787 2832
refl 19786
law 19789
subst 19788 341 17 2048 19790
= 1 19787
spec 3552 5 3553
subst 19792 19786 19781 19793 19790
subst 19785 19786 69 19791 19794
mp 19782 19783 19795
intro 19796
mp 19780 2048 19797
intro 19798
gen 19799
mp 344 2048 19800
intro 19801
dne 19802
intro 19803
gen 19804
gen 19805
gen 19806
mp 353 19776 19807
intro 19808
+ 1338 1
= 19810 69
imp 19811 89
all 19812
imp 19813 89
= 19810 5
imp 19815 89
all 19816
imp 19817 89
imp 19818 332
imp 1342 19819
spec 4636 1338 4637
spec 19820 59 19821
= 51 1338
imp 2388 332
spec 125 51 2048
spec 19824 1338 19825
mp 19823 19826 9140
mp 1342 19822 19827
= 19810 163
imp 19829 89
all 19830
imp 19831 89
imp 332 19832
imp 580 19833
= 14934 1688
imp 19835 89
all 19836
imp 19837 89
imp 123 19838
imp 447 19839
all 19840
spec 14949 5 14950
spec 19841 51 19842
spec 19834 1 19843
mp 328 19844 2048
mp 332 19845 2048
mp 19814 19828 19846
intro 19847
intro 19848
gen 19849
gen 19850
mp 340 19809 19851
intro 19852
gen 5012
mp 324 19853 19854
intro 19855
= 51 255
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
imp 253 19861
imp 19862 89
= 51 274
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
imp 272 19868
imp 19869 89
s 2615
+ 19871 1
= 19872 288
imp 19873 89
all 19874
imp 19875 89
+ 293 2615
= 51 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19876 19882
imp 19883 89
imp 19870 19884
imp 266 19885
all 19886
all 19887
imp 19863 89
imp 19888 19889
imp 19890 89
imp 19891 89
imp 19863 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
spec 315 51 2048
s 1338
= 247 19899
imp 19900 89
all 19901
imp 19902 89
* 1 19899
+ 19904 51
= 51 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19903 19910
imp 19911 89
* 183 51
s 19913
= 7 19914
imp 19915 89
all 19916
imp 19917 89
* 1 19914
+ 19919 5
= 51 19920
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
imp 19918 19925
imp 19926 89
+ 8483 1
* 286 51
s 19929
= 19928 19930
imp 19931 89
all 19932
imp 19933 89
* 1 19930
+ 19935 3141
= 51 19936
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
imp 19934 19941
imp 19942 89
imp 19927 19943
imp 266 19944
all 19945
all 19946
imp 19912 89
imp 19947 19948
imp 19949 89
imp 19950 89
imp 19912 19951
imp 19952 89
spec 19895 51 2048
= 7312 19899
spec 19901 0 2048
= 1 19899
= 19899 1
= 19899 208
refl 19899
law 19960
subst 19959 1338 51 7381 19961
subst 19958 246 7316 7332 19962
subst 19957 19899 7316 19963 19961
subst 7315 7316 19899 19964 7344
mp 19955 19956 19965
intro 19966
mp 19903 2048 19967
* 0 19899
+ 19969 51
= 51 19970
spec 19907 0 2048
= 1 19970
= 19970 1
+ 0 51
spec 3 51 2048
= 19970 7451
= 19969 1
* 0 7316
spec 49 7316 2048
= 19969 48
refl 19969
law 19982
subst 19981 19899 7316 19963 19983
subst 19978 19979 0 19980 19984
refl 19970
law 19986
subst 19977 19969 0 19985 19987
subst 19974 19975 51 19976 19988
subst 19973 19970 51 19989 19987
mp 19971 19972 19990
intro 19991
mp 19909 19968 19992
intro 19993
mp 19912 2048 19994
mp 19947 2048 13444
mp 19912 19996 19994
intro 19997
mp 19950 19995 19998
intro 19999
mp 19953 19954 20000
intro 20001
mp 19897 19898 20002
intro 20003
gen 20004
mp 318 19856 20005
intro 20006
= 236 235
= 235 3399
imp 20009 3812
imp 7899 20010
= 3399 236
imp 20012 1799
imp 14876 20013
all 20014
spec 241 5 2048
spec 20015 17 20016
spec 20011 1 20017
mp 462 20018 7934
* 127 6
= 1 20020
refl 235
law 20022
subst 20021 235 236 2048 20023
mp 20008 20019 20024
subst 1487 5 17 20025 3365
mp 37 2048 20026
intro 20027
= 3399 235
imp 20029 10943
imp 147 20030
* 142 208
= 20032 236
imp 20033 4433
imp 6393 20034
all 20035
spec 241 17 2048
spec 20036 5 20037
spec 20031 1 20038
mp 132 20039 2048
mp 237 20040 2048
mp 37 2048 20041
intro 20042
mp 7929 20028 20043
intro 20044
dne 20045
intro 20046
gen 20047
gen 20048
gen 20049
mp 245 20007 20050
intro 20051
= 9020 0
= 142 143
= 1 8649
refl 4156
law 20056
subst 20055 4156 127 4158 20057
subst 20054 0 1 4984 20058
subst 6487 128 17 2048 20059
intro 20060
= 19390 0
= 16010 0
imp 20063 206
spec 233 64 2048
spec 20064 1 20065
+ 2912 5
= 20067 1
= 1 19523
mulS 1 5
law 20070
refl 9020
law 20072
subst 20069 9020 19390 20071 20073
subst 20068 9020 0 2048 20074
mp 20062 20066 20075
mp 206 20061 20076
intro 20077
+ 20020 9020
+ 20020 0
= 20079 20080
+ 1 19523
= 20082 7339
= 19523 0
imp 20083 20084
+ 1 19528
= 20086 13
= 19528 5
imp 20087 20088
all 20089
spec 46 9020 2048
spec 20090 0 20091
spec 20085 20020 20092
* 142 183
+ 20094 19523
= 20095 1
* 128 6
* 6249 183
= 20098 1
* 17 6
* 127 183
= 20101 1
+ 20094 0
= 1 20103
add0 20020
law 20105
refl 20080
law 20107
subst 20104 20080 20020 20106 20108
= 1 20094
refl 20020
law 20111
subst 20110 20020 20100 2048 20112
subst 20102 20020 20080 20109 20113
* 1 183
= 20098 20115
refl 20097
law 20117
subst 20116 128 17 2048 20118
subst 20099 20100 20080 20114 20119
+ 3141 127
+ 64 20121
+ 1 20122
= 1 20098
* 5901 7363
+ 5 142
* 20126 10390
= 20127 1
+ 1 64
+ 20129 20121
+ 18013 1
+ 5 16010
= 20131 20132
spec 22 64 15343
spec 20133 20121 20134
* 1 7363
* 127 7363
+ 20136 20137
* 5 10390
* 142 10390
+ 20139 20140
= 20141 1
+ 20129 20137
+ 18013 20140
= 20144 20131
= 20140 1
+ 127 3141
spec 5488 3141 5489
+ 16172 163
+ 2979 161
= 20150 1
+ 127 163
+ 142 161
= 20153 143
refl 20152
law 20155
subst 20154 163 3141 3446 20156
= 20150 8628
spec 53 127 2048
refl 20149
law 20160
subst 20158 16172 127 20159 20161
subst 20151 20152 20147 20157 20162
* 142 319
+ 2979 1690
= 20164 20165
spec 18080 51 18081
spec 20166 5 20167
subst 20146 20149 20147 20163 20168
subst 20146 20147 20121 20148 20169
refl 20143
law 20171
subst 20145 20137 20121 20170 20172
+ 1 20140
= 20141 20174
= 20139 1
+ 52 64
+ 8969 2912
+ 1 2912
= 20178 20179
refl 20177
law 20181
subst 20180 52 1 8973 20182
spec 8979 5 8981
subst 20176 20177 20129 20183 20184
refl 20138
law 20186
subst 20175 20136 20129 20185 20187
subst 20142 20143 20130 20173 20188
* 20126 1
+ 59 1690
= 20190 20191
spec 79 127 15464
spec 20192 7363 20193
subst 20128 20138 20130 20189 20194
subst 20128 20130 20123 20135 20195
* 5901 6
* 20126 183
= 20198 20190
refl 20197
law 20200
subst 20199 6 7363 17786 20201
spec 5488 1 5489
subst 20116 128 5901 20203 20118
subst 20099 20197 20125 20202 20204
subst 20099 20125 20123 20196 20205
subst 20124 20097 20123 20206 20118
+ 20121 20129
+ 1920 142
+ 20209 18013
= 20210 1
+ 64 127
+ 1 20212
+ 3141 20213
+ 2912 142
+ 5 20215
+ 1920 20216
= 20217 1
+ 3141 20212
+ 1 20219
+ 1920 20215
+ 5 20221
= 20222 8
+ 1920 16010
+ 2912 8472
= 20224 20225
spec 18186 64 18187
spec 20226 127 20227
refl 20220
law 20229
subst 20223 20219 20122 20228 20230
spec 18186 1 18187
spec 17241 20212 20232
subst 20218 20220 20123 20231 20233
+ 127 20129
+ 3141 20235
+ 142 18013
+ 1920 20237
= 20238 8472
= 20237 1
+ 127 64
+ 1 20241
+ 142 2912
+ 5 20243
= 20244 8
spec 5488 64 5489
refl 20242
law 20247
subst 20245 20241 20212 20246 20248
spec 10440 64 15785
subst 20240 20242 20213 20249 20250
refl 20236
law 20252
subst 20239 20235 20213 20251 20253
+ 20209 1
+ 1920 143
= 20255 20256
+ 884 5
+ 20258 1
= 20259 18182
all 20260
spec 23 3141 2048
spec 20261 127 20262
spec 20257 20129 20263
subst 20211 20236 20214 20254 20264
subst 20211 20214 20123 20234 20265
+ 20121 9020
+ 20209 19523
= 20268 20255
= 19523 1
= 19523 59
subst 20271 6 7363 17786 20073
subst 20270 20136 20129 20185 20272
refl 20267
law 20274
subst 20269 9020 20129 20273 20275
= 20095 20082
= 20094 1
= 20094 1690
subst 20279 6 7363 17786 20112
subst 20278 20137 20121 20170 20280
refl 20079
law 20282
subst 20277 20020 20121 20281 20283
subst 20096 20267 20208 20276 20284
subst 20096 20208 20123 20266 20285
subst 20096 20123 20097 20207 20286
subst 20096 20097 20080 20120 20287
mp 20081 20093 20288
mp 20053 20078 20289
mp 10943 2048 20290
intro 20291
gen 20292
mp 131 2048 20293
intro 20294
dne 20295
intro 20296
intro 20297
gen 20298
gen 20299
gen 20300
mp 242 20052 20301
intro 20302
+ 5 208
= 20304 0
= 208 0
imp 20305 20306
imp 232 20307
all 20308
= 7339 0
imp 20310 4962
ind 232
mp 20311 20312 4978
= 9 0
nz 8
law 20315
s 18
= 20317 1
+ 17 6
= 1 20319
addS 5 1
law 20321
refl 20304
law 20323
subst 20320 20304 9 20322 20324
subst 20318 20304 0 2048 20325
mp 20314 20316 20326
intro 20327
dne 20328
intro 20329
intro 20330
gen 20331
mp 20309 20313 20332
gen 20333
mp 234 20303 20334
intro 20335
spec 7739 1 7740
spec 3758 5 20337
spec 12346 1 12347
mp 123 20339 2048
mp 202 20340 2048
mp 201 20338 20341
mp 219 20342 2048
mp 8210 8211 20343
intro 20344
dne 20345
intro 20346
intro 20347
gen 20348
gen 20349
mp 230 20336 20350
intro 20351
mp 207 19143 2048
spec 1418 1 2048
+ 648 5
= 20355 1
= 1 148
refl 150
law 20358
subst 20357 150 17 2048 20359
subst 1570 17 150 20360 5020
= 20355 143
+ 51 5901
+ 127 208
+ 142 6
= 1 20365
= 20365 1
+ 142 7363
= 20368 1
+ 51 6249
= 20370 319
refl 10436
law 20372
subst 20371 128 5901 20203 20373
+ 142 319
+ 51 143
= 20375 20376
spec 15777 51 15778
spec 20377 1 20378
subst 20369 10436 20363 20374 20379
= 20365 143
refl 20364
law 20382
subst 20381 208 319 8331 20383
subst 20367 10435 20363 20380 20384
subst 20366 20364 20363 20385 20383
+ 8614 1
+ 8616 5
= 20388 1
+ 8616 1
= 20390 20376
spec 7367 127 7368
spec 20391 1 20392
subst 20389 10436 20363 20374 20393
= 20355 13
refl 752
law 20396
subst 20395 386 8614 8661 20397
subst 20356 20387 20363 20394 20398
subst 20356 20363 20364 20386 20399
subst 20362 208 5 6862 20400
subst 20356 150 17 20361 20401
mp 3749 20354 20402
intro 20403
mp 1420 2048 20404
intro 20405
gen 20406
mp 211 20353 20407
intro 20408
dne 20409
mp 3752 2048 20410
intro 20411
= 127 128
subst 20413 0 1 4984 10184
subst 4411 25 5 2048 20414
mp 37 2048 20415
intro 20416
dne 20417
mp 3752 2048 20418
intro 20419
mp 207 20412 20420
intro 20421
dne 20422
mp 3752 2048 20423
intro 20424
gen 20425
mp 122 2048 20426
intro 20427
dne 20428
intro 20429
intro 20430
gen 20431
gen 20432
mp 226 20352 20433
intro 20434
= 8 183
imp 20436 89
all 20437
imp 20438 89
imp 1346 20439
all 20440
imp 221 20441
all 20442
imp 112 89
imp 20444 1542
all 20445
ind 221
mp 112 2048 4915
intro 20448
dne 20449
intro 20450
gen 20451
mp 20446 20447 20452
spec 190 1 2048
spec 189 17 20454
spec 7931 1 2048
imp 722 4659
spec 190 17 2048
spec 20457 1 20458
mp 136 20459 2048
subst 4631 208 5 6862 20460
mp 3752 2048 20461
intro 20462
mp 375 20456 20463
mp 367 20455 20464
subst 19511 208 5 6862 20465
mp 3656 2048 20466
intro 20467
gen 20468
mp 211 20353 20469
intro 20470
dne 20471
mp 20439 2048 20472
intro 20473
spec 112 6 2048
subst 8878 0 1 4984 20475
mp 20439 2048 20476
intro 20477
mp 207 20474 20478
intro 20479
dne 20480
intro 20481
gen 20482
intro 20483
gen 20484
mp 20443 20453 20485
mp 222 20435 20486
intro 20487
imp 20306 89
= 6 208
imp 20490 89
all 20491
imp 20492 89
imp 20489 20493
imp 213 20494
all 20495
imp 4962 89
= 0 208
imp 20498 89
all 20499
imp 20500 89
imp 20497 20501
ind 213
mp 4962 2048 3784
intro 20504
dne 20505
intro 20506
mp 20502 20503 20507
= 208 208
spec 20491 1 2048
refl 208
law 20511
mp 20509 20510 20512
intro 20513
intro 20514
intro 20515
gen 20516
mp 20496 20508 20517
mp 214 20488 20518
intro 20519
mp 201 20338 2048
spec 125 1 2048
spec 124 5 20522
subst 1487 5 1 2048 3365
mp 1283 20523 20524
mp 219 20521 20525
mp 8210 8211 20526
intro 20527
intro 20528
gen 20529
gen 20530
mp 205 20520 20531
intro 20532
nz 1
law 20534
= 20304 5404
+ 1 6
= 20537 7339
= 6 0
imp 20538 20539
+ 1 183
= 20541 13
= 183 5
imp 20542 20543
all 20544
spec 46 208 2048
spec 20545 0 20546
spec 20540 5 20547
= 20319 1
= 1 10178
refl 5404
law 20551
subst 20550 5404 5 5406 20552
subst 17757 5 5404 20553 2048
+ 17 7363
= 20555 1
+ 17 319
= 20557 17766
spec 15621 51 15622
spec 20558 1 20559
subst 20556 7365 17754 17764 20560
= 20319 25
subst 20562 208 319 8331 20324
subst 20549 16766 17754 20561 20563
subst 20549 17754 7 17791 20564
subst 20549 7 5404 20554 20565
mp 20536 20548 20566
mp 20306 20535 20567
mp 89 2048 20568
intro 20569
gen 20570
mp 194 2048 20571
intro 20572
dne 20573
intro 20574
gen 20575
mp 197 20533 20576
intro 20577
spec 4696 1 2048
+ 386 5
= 20580 208
= 1 150
refl 25
law 20583
subst 20582 25 5 2048 20584
subst 1487 5 25 20585 3365
= 20580 1
+ 51 42
s 25
s 150
= 1 20590
= 20590 1
+ 42 51
+ 5866 51
= 20594 1
+ 1 10390
spec 16767 17 16769
+ 1 10409
+ 5 8643
= 20599 8
refl 20598
law 20601
subst 20600 10409 10390 10410 20602
+ 5866 1
= 20604 15619
spec 22 17 15343
spec 20605 51 20606
subst 20595 20598 20596 20603 20607
subst 20595 20596 20588 20597 20608
s 42
= 1 20594
+ 42 0
s 20612
+ 5866 0
s 20614
= 20615 208
add0 42
law 20617
refl 20613
law 20619
subst 20616 20612 42 20618 20620
addS 42 0
law 20622
subst 20595 20613 20610 20621 20623
refl 20593
law 20625
subst 20611 20593 20610 20624 20626
= 20590 208
refl 20589
law 20629
subst 20628 25 42 5904 20630
subst 20592 20610 20593 20627 20631
subst 20592 20593 20588 20609 20632
subst 20591 20589 20588 20633 20630
+ 8614 5
= 20635 1
+ 51 150
= 20637 319
refl 17766
law 20639
subst 20638 25 42 5904 20640
= 20387 10436
spec 7367 17 7368
spec 20642 1 20643
subst 20636 17766 20588 20641 20644
= 20580 13
refl 184
law 20647
subst 20646 183 10390 10424 20648
subst 20587 17765 20588 20645 20649
subst 20587 20588 20589 20634 20650
subst 20581 25 5 20586 20651
mp 185 20579 20652
intro 20653
mp 4698 2048 20654
intro 20655
gen 20656
mp 122 2048 20657
intro 20658
dne 20659
intro 20660
gen 20661
gen 20662
mp 191 20578 20663
intro 20664
spec 145 1 2048
+ 128 5
= 20667 18
= 6374 128
= 6249 127
imp 20669 20670
= 12891 8
= 12890 5
imp 20672 20673
all 20674
spec 40 128 2048
spec 20675 17 20676
spec 20671 5 20677
+ 6249 17
= 20679 1
+ 1 5866
+ 148 5
= 1 20682
= 20682 1
+ 6168 5
= 20685 1
+ 5 5901
spec 32 127 15637
+ 17 6249
= 20689 25
refl 15619
law 20691
subst 20690 128 5901 20203 20692
+ 6168 1
+ 17 143
= 20694 20695
spec 15301 127 15302
spec 20696 1 20697
subst 20686 15619 20687 20693 20698
subst 20686 20687 20681 20688 20699
= 20682 13
refl 174
law 20702
subst 20701 150 5866 6193 20703
subst 20684 20604 20681 20700 20704
subst 20683 174 20681 20705 20703
+ 5901 5
+ 20126 17
= 20708 1
+ 1 150
+ 5 148
= 20711 8
refl 20710
law 20713
subst 20712 150 5866 6193 20714
+ 20126 1
= 20716 10439
spec 22 127 15343
spec 20717 5 20718
subst 20709 20710 20681 20715 20719
= 20679 42
refl 20667
law 20722
subst 20721 128 5901 20203 20723
subst 20680 20707 20681 20720 20724
subst 20680 20681 174 20706 20725
subst 20680 174 18 2048 20726
mp 20668 20678 20727
mp 129 20666 20728
intro 20729
mp 147 2048 20730
intro 20731
gen 20732
mp 177 2048 20733
intro 20734
dne 20735
intro 20736
gen 20737
gen 20738
gen 20739
mp 182 20665 20740
intro 20741
= 8555 161
imp 20743 89
all 20744
imp 20745 89
= 8567 1148
imp 20747 89
all 20748
imp 20749 89
+ 3141 1690
+ 1148 20751
= 20752 161
spec 20748 20751 2048
+ 1920 64
+ 8420 20755
= 20756 1068
= 1 15191
refl 562
law 20759
subst 20758 562 142 2048 20760
subst 2629 142 562 20761 4821
* 15191 5
+ 1920 20763
+ 8420 20764
* 15191 1
= 20765 20766
= 1 6249
refl 128
law 20769
subst 20768 128 17 2048 20770
subst 1570 17 128 20771 5020
= 20765 1
+ 3141 884
+ 2592 20774
+ 64 20775
* 562 128
* 15191 6249
= 1 20778
= 20778 1
+ 5 282
* 20781 5901
+ 17 599
* 20783 20126
= 20784 1
+ 64 3141
+ 2592 884
+ 20786 20787
+ 2912 1920
+ 948 3109
+ 20789 20790
= 20791 1
+ 3141 20787
+ 64 20793
+ 1920 20790
+ 2912 20795
= 20796 16010
+ 1920 15271
+ 948 8472
= 20798 20799
spec 18186 2592 18187
spec 20800 884 20801
refl 20794
law 20803
subst 20797 20793 20775 20802 20804
+ 20789 1
= 20806 20225
spec 16119 3141 16120
spec 20807 20787 20808
subst 20792 20794 20776 20805 20809
* 5 5901
* 282 5901
+ 20811 20812
* 17 20126
* 599 20126
+ 20814 20815
= 20816 1
+ 20786 20812
+ 20789 20815
= 20819 20806
= 20815 1
+ 1657 1148
+ 3259 8420
= 20823 1
+ 2592 1148
+ 948 8420
= 20826 15271
spec 15846 127 15847
refl 20825
law 20829
subst 20827 1148 884 20828 20830
+ 1 8420
= 20823 20832
refl 20822
law 20834
subst 20833 1657 2592 15848 20835
subst 20824 20825 20787 20831 20836
* 599 8
+ 3259 2651
= 20838 20839
spec 6669 1 6670
spec 20840 127 20841
subst 20821 20822 20787 20837 20842
refl 20818
law 20844
subst 20820 20812 20787 20843 20845
+ 1 20815
= 20816 20847
= 20814 1
+ 59 3141
+ 69 1920
= 20851 8473
refl 20850
law 20853
subst 20852 59 64 2835 20854
spec 15408 1 15409
spec 72 127 20856
subst 20849 20850 20786 20855 20857
refl 20813
law 20859
subst 20848 20811 20786 20858 20860
subst 20817 20818 20788 20846 20861
* 20783 1
+ 70 2651
= 20863 20864
* 150 1
+ 341 59
= 20866 20867
all 20868
spec 80 5 2048
spec 20869 282 20870
spec 20865 5901 20871
subst 20785 20813 20788 20862 20872
subst 20785 20788 20776 20810 20873
* 20781 128
* 20783 6249
= 20876 20863
refl 20875
law 20878
subst 20877 128 5901 20203 20879
* 1 6249
= 20778 20881
spec 5973 5 5974
refl 20777
law 20884
subst 20882 562 20781 20883 20885
subst 20780 20875 20782 20880 20886
subst 20780 20782 20776 20874 20887
subst 20779 20777 20776 20888 20885
+ 2592 3141
+ 64 20890
+ 884 20891
+ 948 1920
+ 2912 20893
+ 3109 20894
= 20895 1
+ 884 20890
+ 64 20897
+ 3109 20893
+ 2912 20899
= 20900 16010
= 20899 1
+ 884 3141
+ 2592 20903
+ 3109 1920
+ 948 20905
= 20906 15271
+ 3109 1
+ 1 3109
= 20908 20909
spec 15 884 2048
spec 20910 3141 20911
refl 20904
law 20913
subst 20907 20903 20774 20912 20914
+ 3109 15271
+ 948 20908
= 20916 20917
+ 3208 8
+ 3208 1
+ 5 20920
= 20919 20921
all 20922
spec 34 884 2048
spec 20923 2592 20924
spec 20918 3141 20925
subst 20902 20904 20775 20915 20926
refl 20898
law 20928
subst 20901 20897 20775 20927 20929
+ 3109 16010
+ 2912 20908
= 20931 20932
spec 20923 64 20924
spec 20933 20890 20934
subst 20896 20898 20776 20930 20935
* 562 1
+ 3141 20937
+ 884 20938
+ 3109 20764
= 20940 20908
= 20764 1
+ 64 2592
+ 3141 20943
+ 2912 948
+ 1920 20945
= 20946 1
+ 3141 2592
+ 64 20948
+ 1920 948
+ 2912 20950
= 20951 16010
spec 8474 2592 8475
refl 20949
law 20954
subst 20952 20948 20890 20953 20955
spec 20226 2592 20227
subst 20947 20949 20891 20956 20957
= 20764 8472
= 20763 1
* 20781 1
* 20783 5
= 20962 1
+ 59 1657
+ 69 3259
= 20965 1
+ 64 1657
+ 2912 3259
= 20968 16010
refl 20967
law 20970
subst 20969 1657 2592 15848 20971
= 20965 6638
refl 20964
law 20974
subst 20973 59 64 2835 20975
subst 20966 20967 20943 20972 20976
spec 20865 1 20871
subst 20963 20964 20943 20977 20978
= 20763 64
refl 20937
law 20981
subst 20980 562 20781 20883 20982
subst 20960 20961 20943 20979 20983
refl 20938
law 20985
subst 20959 20937 20943 20984 20986
subst 20942 20944 20891 20958 20987
refl 20939
law 20989
subst 20941 20938 20891 20988 20990
+ 1 20764
= 20765 20992
+ 1148 20938
refl 20994
law 20995
subst 20993 1148 884 20828 20996
subst 20773 20939 20892 20991 20997
subst 20773 20892 20776 20936 20998
subst 20773 20776 20777 20889 20999
subst 20767 128 17 20772 21000
subst 20757 562 142 20762 21001
mp 20753 20754 21002
intro 21003
mp 20750 2048 21004
intro 21005
gen 21006
mp 131 2048 21007
intro 21008
dne 21009
mp 20746 2048 21010
intro 21011
gen 21012
mp 146 2048 21013
intro 21014
dne 21015
intro 21016
intro 21017
gen 21018
gen 21019
gen 21020
gen 21021
mp 173 20742 21022
intro 21023
+ 10383 1
= 21025 148
imp 21026 89
all 21027
imp 21028 89
+ 1151 1
= 21030 10383
imp 21031 89
all 21032
imp 21033 89
+ 10383 8
= 21035 148
spec 21032 8 2048
+ 1151 18
= 21038 5901
+ 15191 1
= 21038 21040
= 21038 1
+ 5 10431
+ 1 21043
+ 562 128
+ 15191 6249
= 1 21046
= 21046 1
+ 20781 5901
+ 20783 20126
= 21050 1
+ 1 10431
+ 5 21052
spec 32 10431 15637
+ 282 5901
+ 5 21055
+ 599 20126
+ 17 21057
= 21058 25
= 21057 1
+ 1 10383
+ 5 1151
= 21062 8
spec 5973 127 5974
refl 21061
law 21065
subst 21063 10383 10431 21064 21066
+ 606 8
+ 5 6102
= 21068 21069
all 21070
spec 34 282 2048
spec 21071 1 21072
spec 5857 127 21073
subst 21060 21061 21052 21067 21074
refl 21056
law 21076
subst 21059 21055 21052 21075 21077
+ 20783 1
+ 17 4681
= 21079 21080
spec 15301 282 15302
spec 21081 5901 21082
subst 21051 21056 21053 21078 21083
subst 21051 21053 21044 21054 21084
+ 20781 128
+ 20783 6249
= 21087 21079
refl 21086
law 21089
subst 21088 128 5901 20203 21090
+ 1 6249
= 21046 21092
refl 21045
law 21094
subst 21093 562 20781 20883 21095
subst 21048 21086 21049 21091 21096
subst 21048 21049 21044 21085 21097
subst 21047 21045 21044 21098 21095
+ 10431 13
+ 142 599
+ 21101 6313
= 21102 1
+ 1 20781
+ 127 21104
+ 5 20783
+ 142 21106
= 21107 1
+ 127 20781
+ 1 21109
+ 142 20783
+ 5 21111
= 21112 8
+ 142 25
= 21114 20695
spec 15777 5 15778
spec 21115 282 21116
refl 21110
law 21118
subst 21113 21109 21043 21117 21119
spec 10440 20781 15785
subst 21108 21110 21044 21120 21121
+ 282 13
+ 127 21123
+ 599 6313
+ 142 21125
= 21126 143
= 21125 1
+ 1 562
+ 5 15191
= 21130 8
refl 21129
law 21132
subst 21131 562 20781 20883 21133
spec 5857 5 21073
subst 21128 21129 21104 21134 21135
refl 21124
law 21137
subst 21127 21123 21104 21136 21138
+ 21101 1
+ 142 4681
= 21140 21141
= 6385 15774
all 21143
spec 23 127 2048
spec 21144 282 21145
spec 21142 13 21146
subst 21103 21124 21105 21139 21147
subst 21103 21105 21044 21122 21148
+ 10431 8
+ 21101 18
= 21151 21140
refl 21150
law 21153
subst 21152 8 13 6335 21154
+ 1 18
= 21038 21156
refl 21035
law 21158
subst 21157 10383 10431 21064 21159
subst 21042 21150 21100 21155 21160
subst 21042 21100 21044 21149 21161
subst 21042 21044 21045 21099 21162
subst 21041 128 17 20772 21163
subst 21039 562 142 20762 21164
mp 21036 21037 21165
intro 21166
mp 21034 2048 21167
intro 21168
gen 21169
mp 131 2048 21170
intro 21171
dne 21172
mp 21029 2048 21173
intro 21174
gen 21175
mp 146 2048 21176
intro 21177
dne 21178
intro 21179
intro 21180
gen 21181
gen 21182
gen 21183
gen 21184
mp 160 21024 21185
intro 21186
= 10438 17
spec 4678 8 2048
+ 282 18
= 21190 1
= 21190 13
= 1 12890
subst 21193 6249 127 2048 13020
refl 127
law 21195
subst 2794 127 6249 21194 21196
+ 1 20126
+ 12890 5
= 1 21199
= 21199 1
+ 13195 5
= 21202 1
+ 5 4807
spec 32 142 15637
+ 17 562
= 21206 25
spec 5611 1 5612
refl 10439
law 21209
subst 21207 143 4807 21208 21210
+ 13195 1
+ 17 4676
= 21212 21213
spec 15301 142 15302
spec 21214 1 21215
subst 21203 10439 21204 21211 21216
subst 21203 21204 21198 21205 21217
= 21199 13
spec 5611 5 5612
refl 6374
law 21221
subst 21219 6249 20126 21220 21222
subst 21201 20716 21198 21218 21223
subst 21200 6374 21198 21224 21222
+ 142 13
+ 282 6313
= 21227 1
+ 5 12890
= 21229 8
refl 21092
law 21231
subst 21230 6249 20126 21220 21232
spec 5858 1 5859
spec 15776 5 21234
subst 21228 21092 21198 21233 21235
= 21190 4676
refl 10438
law 21238
subst 21237 8 13 6335 21239
subst 21191 21226 21198 21236 21240
subst 21191 21198 6374 21225 21241
subst 21192 6249 127 21197 21242
subst 21191 128 17 20772 21243
mp 21188 21189 21244
intro 21245
mp 4680 2048 21246
intro 21247
gen 21248
mp 131 2048 21249
intro 21250
dne 21251
mp 14876 2048 21252
intro 21253
gen 21254
mp 131 2048 21255
intro 21256
dne 21257
intro 21258
intro 21259
gen 21260
gen 21261
gen 21262
mp 141 21187 21263
intro 21264
= 5404 1
spec 121 0 2048
= 10178 1
subst 21268 5 1 2048 5406
mp 21266 21267 21269
intro 21270
intro 21271
gen 21272
gen 21273
mp 126 21265 21274
intro 21275
= 7451 208
spec 115 51 2048
= 1 6
subst 21279 208 319 8331 20512
subst 8308 319 208 21280 8305
mp 21277 21278 21281
intro 21282
gen 21283
mp 118 21276 21284
intro 21285
spec 110 1 2048
mp 3 21287 4360
intro 21288
gen 21289
mp 113 21286 21290
intro 21291
= 7339 1
spec 105 0 2048
mp 21293 21294 8313
intro 21295
gen 21296
mp 108 21292 21297
intro 21298
* 1 0
= 21300 0
spec 100 0 2048
mul0 1
law 21303
mp 21301 21302 21304
intro 21305
gen 21306
mp 103 21299 21307
intro 21308
spec 95 1 2048
mp 56 21310 8324
intro 21311
gen 21312
mp 98 21309 21313
intro 21314
spec 90 51 2048
mp 53 21316 8973
intro 21317
gen 21318
mp 93 21315 21319
intro 21320
* 69 208
* 17 236
= 21322 21323
imp 84 21324
all 21325
* 59 0
* 5 21300
= 21327 21328
ind 84
* 69 0
= 21331 1
= 4145 70
= 1 4964
refl 21300
law 21335
subst 21334 21300 0 21304 21336
refl 4964
law 21338
subst 21333 0 21300 21337 21339
= 1 4145
mul0 5
law 21342
subst 21341 4964 0 21343 21339
subst 3775 4964 21328 21340 21344
mul0 59
law 21346
subst 21332 0 21328 21345 21347
mp 21329 21330 21348
* 436 6
= 21350 1
+ 82 69
* 436 5
+ 21353 436
= 21354 1
+ 83 69
+ 18401 436
= 21357 1
+ 59 5
* 17 21359
+ 69 17
* 127 21361
= 21362 341
= 1 20100
mulS 5 1
law 21365
refl 236
law 21367
subst 21364 236 21359 21366 21368
refl 21360
law 21370
subst 21363 21359 236 21369 21371
= 1 21362
* 127 1555
+ 18401 341
= 21374 21375
spec 16184 59 16185
spec 21376 5 21377
subst 21373 21360 21356 21378 21371
subst 21358 21360 21323 21372 21379
= 21354 17570
refl 21352
law 21382
subst 21381 82 83 2048 21383
subst 21355 21356 21323 21380 21384
mulS 69 1
law 21386
subst 21351 21352 21323 21385 21387
intro 21388
gen 21389
mp 21326 21349 21390
gen 21391
gen 21392
mp 87 21321 21393
intro 21394
* 6345 5
= 21396 1
* 1 18
* 5 6345
= 21399 1
+ 2832 64
+ 3141 2912
= 21402 1
+ 70 64
+ 163 2912
= 21405 4105
spec 66 1 2048
spec 65 5 21407
refl 21404
law 21409
subst 21406 64 59 21408 21410
= 21402 20179
spec 65 17 21407
refl 21401
law 21414
subst 21412 2832 70 21413 21415
subst 21403 21404 77 21411 21416
* 5 128
+ 3141 59
= 21418 21419
spec 73 17 8980
spec 21420 5 21421
subst 21400 21401 77 21417 21422
* 6345 1
* 1 6345
= 21424 21425
spec 66 18 2048
spec 21426 1 21427
subst 21397 21398 77 21423 21428
gen 21429
gen 21430
gen 21431
mp 81 21395 21432
intro 21433
* 17 20304
+ 69 235
= 21435 21436
imp 72 21437
all 21438
* 5 7339
+ 59 4964
= 21440 21441
ind 72
* 17 5404
= 21444 1
= 69 1
+ 59 0
+ 69 0
= 21448 1555
refl 21447
law 21450
subst 21449 0 4964 21344 21451
= 1 21448
add0 59
law 21454
subst 21453 21447 59 21455 21451
subst 21446 21447 21441 21452 21456
= 21444 70
refl 21440
law 21459
subst 21458 7339 1 8313 21460
subst 21445 59 21441 21457 21461
mp 21442 21443 21462
* 127 20319
= 21464 1
* 17 9
* 127 20317
= 21467 1
+ 68 17
* 127 18
+ 21470 127
= 21471 1
+ 71 17
+ 436 163
+ 21474 127
= 21475 1
+ 70 17
+ 69 21477
+ 163 127
+ 436 21479
= 21480 1753
mulS 17 1
law 21482
subst 20021 235 21477 21483 20023
refl 21478
law 21485
subst 21481 21477 235 21484 21486
+ 21474 1
+ 436 4105
= 21488 21489
+ 4414 1
+ 1784 8
= 21491 21492
all 21493
spec 23 69 2048
spec 21494 70 21495
spec 21490 17 21496
subst 21476 21478 21436 21487 21497
= 21471 5901
refl 21469
law 21500
subst 21499 68 71 2048 21501
subst 21472 21473 21436 21498 21502
mulS 17 8
law 21504
subst 21468 21469 21436 21503 21505
= 21464 341
refl 21435
law 21508
subst 21507 20304 9 20322 21509
subst 21465 21466 21436 21506 21510
intro 21511
gen 21512
mp 21439 21463 21513
gen 21514
gen 21515
mp 75 21434 21516
intro 21517
= 236 19161
imp 65 21519
all 21520
= 21300 48
ind 65
= 4964 1
subst 9298 48 0 9297 9300
subst 21524 0 48 21525 21304
mp 21522 21523 21526
= 20100 1
= 21361 1
+ 64 5
* 6 17
= 1 21531
spec 62 1 2048
spec 61 5 21533
refl 19161
law 21535
subst 21532 19161 21530 21534 21536
= 21361 42
refl 21359
law 21539
subst 21538 59 64 2048 21540
subst 21529 21530 19161 21537 21541
subst 21528 21359 19161 21542 21366
intro 21543
gen 21544
mp 21521 21527 21545
gen 21546
mp 67 21518 21547
intro 21548
* 6 208
+ 236 208
= 21550 21551
imp 61 21552
all 21553
+ 21300 0
= 19279 21555
ind 61
= 19283 1
+ 4964 0
= 1 21559
add0 21300
law 21561
refl 21555
law 21563
subst 21560 21555 21300 21562 21564
subst 3775 21300 21555 21565 21337
subst 21558 0 21555 21566 19287
mp 21556 21557 21567
* 183 6
= 21569 1
+ 4711 183
= 21571 1
+ 60 6
+ 69 5
+ 21574 183
= 21575 1
+ 60 5
s 21577
+ 21574 17
s 21579
= 21580 1
+ 21359 1
s 21582
+ 21361 5
s 21584
= 21585 1
+ 21359 208
+ 21361 6
= 21588 20537
refl 21587
law 21590
subst 21589 21359 236 21369 21591
= 1 21588
addS 21359 1
law 21594
subst 21593 21587 21583 21595 21591
subst 21586 21587 21551 21592 21596
= 21580 208
+ 21574 1
+ 1555 5
= 21599 21600
+ 532 1
+ 1753 5
= 21602 21603
all 21604
spec 29 59 2048
spec 21605 1 21606
spec 21601 5 21607
refl 21578
law 21609
subst 21598 21577 21582 21608 21610
subst 21581 21583 21551 21597 21611
addS 60 5
law 21613
subst 21576 21578 21551 21612 21614
= 21571 20541
subst 21616 58 60 2048 19403
subst 21572 21573 21551 21615 21617
mulS 6 1
law 21619
subst 21570 19401 21551 21618 21620
intro 21621
gen 21622
mp 21554 21568 21623
gen 21624
mp 63 21549 21625
intro 21626
* 51 208
= 21628 208
imp 56 21629
all 21630
* 51 0
= 21632 0
ind 56
mul0 51
law 21635
mp 21633 21634 21636
* 51 6
= 21638 1
+ 55 51
+ 248 51
= 21641 1
+ 55 0
s 21643
+ 248 0
s 21645
= 21646 1
subst 8323 55 1 2048 8326
= 21646 208
add0 55
law 21650
refl 21644
law 21652
subst 21649 21643 55 21651 21653
subst 21647 8294 208 21648 21654
addS 55 0
law 21656
subst 21642 21644 208 21655 21657
mulS 51 1
law 21659
subst 21639 21640 208 21658 21660
intro 21661
gen 21662
mp 21631 21637 21663
mp 57 21627 21664
intro 21665
= 8969 1
+ 21300 1
+ 4964 5
= 21669 1
= 21669 13
refl 21668
law 21672
subst 21671 21300 0 21304 21673
subst 21670 2 1 4360 21674
mulS 1 0
law 21676
subst 21667 21668 1 21675 21677
gen 21678
mp 54 21666 21679
intro 21680
* 0 208
= 21682 0
imp 49 21683
all 21684
= 1332 0
ind 49
mp 21686 21687 9126
* 0 6
= 21689 1
+ 48 0
+ 4363 0
= 21692 1
add0 48
law 21694
subst 21693 48 0 2048 21695
mulS 0 1
law 21697
subst 21690 21691 0 21696 21698
intro 21699
gen 21700
mp 21685 21688 21701
mp 50 21681 21702
intro 21703
= 128 25
imp 21705 10943
= 143 8
imp 21707 4433
all 21708
spec 40 17 2048
spec 21709 5 21710
spec 21706 1 21711
= 150 1
= 5866 1
spec 14 5 8304
subst 21714 13 8 21715 2048
subst 21713 42 8 21716 5904
mp 36 21712 21717
intro 21718
gen 21719
gen 21720
gen 21721
mp 47 21704 21722
intro 21723
+ 17 208
= 21725 20304
imp 21726 37
imp 38 21727
all 21728
= 5404 7339
imp 21730 119
ind 38
subst 21268 7339 1 8313 2048
subst 1800 5404 1 21733 20553
intro 21734
mp 21731 21732 21735
= 20589 9
inj 25 8
law 21738
+ 127 6
= 21740 1
subst 21741 20304 9 20322 2048
= 1 21740
addS 17 1
law 21744
refl 21725
law 21746
subst 21743 21725 20589 21745 21747
subst 20592 21725 9 21742 21748
mp 21737 21739 21749
mp 36 2048 21750
intro 21751
intro 21752
gen 21753
mp 21729 21736 21754
gen 21755
gen 21756
mp 41 21724 21757
intro 21758
+ 127 18
= 21760 1
+ 6345 5
= 21762 1
+ 6313 1
+ 6439 1
= 21765 16037
spec 15301 17 15302
spec 21766 1 21767
= 21762 13
spec 5902 5 5903
refl 19
law 21771
subst 21769 18 6313 21770 21772
subst 21763 21764 31 21768 21773
= 1 21762
+ 6345 1
= 21776 16036
spec 10457 5 10458
spec 21777 1 21778
subst 21775 19 20 21779 21772
subst 21761 19 31 21774 21780
gen 21781
gen 21782
gen 21783
mp 35 21759 21784
intro 21785
+ 17 13
+ 150 17
= 1 21788
spec 10457 1 10458
spec 15300 5 21790
refl 26
law 21792
subst 21789 26 21787 21791 21793
= 21760 128
refl 20
law 21796
subst 21795 8 13 6335 21797
subst 21761 21787 26 21794 21798
subst 21763 20 26 21799 21779
gen 21800
gen 21801
gen 21802
mp 30 21786 21803
intro 21804
+ 18 208
+ 17 20304
= 21806 21807
imp 21 21808
all 21809
+ 8 0
+ 5 7339
= 21811 21812
ind 21
+ 18 0
= 21815 1
= 18 25
= 1 5404
refl 7339
law 21819
subst 21818 7339 1 8313 21820
refl 8
law 21822
subst 21817 1 7339 21821 21823
add0 8
law 21825
subst 21816 8 21812 21824 21826
mp 21813 21814 21827
+ 6345 6
= 21829 1
s 19
s 21762
= 21832 1
s 20
s 21760
= 21835 1
+ 17 9
+ 127 20317
= 21838 128
refl 21837
law 21840
subst 21839 9 20304 20325 21841
= 1 21838
addS 17 8
law 21844
subst 21843 21837 21834 21845 21841
subst 21836 21837 21807 21842 21846
= 21832 208
refl 21831
law 21849
subst 21848 19 20 2048 21850
subst 21833 21834 21807 21847 21851
addS 18 1
law 21853
subst 21830 21831 21807 21852 21854
intro 21855
gen 21856
mp 21810 21828 21857
gen 21858
gen 21859
mp 24 21805 21860
intro 21861
= 20304 17749
imp 14 21863
all 21864
= 7339 2
ind 14
= 1 6375
refl 2
law 21869
subst 21868 2 1 4360 21870
subst 21266 1 2 21871 8313
mp 21866 21867 21872
s 13
= 1 17752
spec 11 1 2048
spec 10 5 21876
subst 21875 17749 21874 21877 17796
= 20317 208
refl 9
law 21880
subst 21879 8 13 2048 21881
subst 20318 21874 17749 21878 21882
subst 20549 9 17749 21883 20322
intro 21884
gen 21885
mp 21865 21873 21886
gen 21887
mp 16 21862 21888
intro 21889
+ 6 208
s 20304
= 21891 21892
imp 10 21893
all 21894
+ 208 0
= 21896 8309
ind 10
+ 6 0
= 21899 1
subst 20490 1 7339 21821 20512
add0 208
law 21902
subst 21900 208 8309 21901 21903
mp 21897 21898 21904
+ 183 6
= 21906 1
s 7
s 17755
= 21909 1
s 9
s 20317
= 21912 208
refl 21911
law 21914
subst 21913 9 20304 20325 21915
= 21909 208
refl 21908
law 21918
subst 21917 7 9 2048 21919
subst 21910 21911 21892 21916 21920
addS 6 1
law 21922
subst 21907 21908 21892 21921 21923
intro 21924
gen 21925
mp 21895 21905 21926
gen 21927
mp 12 21890 21928
intro 21929
+ 0 208
= 21931 208
imp 3 21932
all 21933
= 9121 0
ind 3
mp 21935 21936 9123
+ 0 6
= 21938 1
s 2
s 6375
= 21941 208
refl 21940
law 21943
subst 21942 2 1 2048 21944
addS 0 1
law 21946
subst 21939 21940 208 21945 21947
intro 21948
gen 21949
mp 21934 21937 21950
mp 4 21930 21951"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 16
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 11
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 16 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 11 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0)))))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))))))))))) :=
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
