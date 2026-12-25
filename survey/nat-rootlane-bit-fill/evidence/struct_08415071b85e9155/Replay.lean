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
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
+ 10 1
v n2
= 11 12
imp 13 6
all 14
imp 15 6
v n8
+ 17 1
v n9
= 18 19
imp 20 6
all 21
imp 22 6
v n7
v n6
+ 24 25
= 26 17
imp 23 27
+ 19 1
= 29 17
imp 30 6
all 31
imp 32 6
= 25 3
imp 33 34
imp 35 6
imp 28 36
imp 37 6
s 4
+ 39 1
* 4 10
s 41
= 40 42
imp 43 6
all 44
imp 45 6
* 1 42
+ 47 4
= 12 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 46 53
imp 54 6
s 12
+ 56 1
v n11
= 57 58
imp 59 6
all 60
imp 61 6
s 10
+ 63 1
v n3
* 56 65
s 66
= 64 67
imp 68 6
all 69
imp 70 6
* 1 67
+ 72 10
= 0 73
imp 74 6
all 75
imp 76 6
imp 77 6
imp 71 78
imp 79 6
* 10 39
s 81
+ 82 1
s 56
* 84 65
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 1 86
+ 91 81
= 0 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 80 99
imp 62 100
all 101
all 102
s 17
+ 104 1
s 19
* 106 10
s 107
= 105 108
imp 109 6
all 110
imp 111 6
* 1 108
+ 113 17
= 12 114
imp 115 6
all 116
imp 117 6
imp 118 6
imp 112 119
imp 120 6
imp 121 6
imp 103 122
imp 123 6
imp 124 6
imp 55 125
imp 126 6
imp 127 6
all 128
imp 129 6
imp 130 6
all 131
imp 132 6
+ 58 1
v n10
+ 135 58
* 136 25
= 134 137
imp 138 6
all 139
imp 140 6
+ 135 0
+ 19 135
v n5
* 143 144
= 142 145
imp 141 146
+ 137 1
= 148 58
imp 149 6
all 150
imp 151 6
= 0 3
imp 152 153
imp 154 6
imp 147 155
imp 156 6
v n13
= 57 158
imp 159 6
all 160
imp 161 6
imp 162 100
all 163
all 164
s 25
+ 166 1
s 58
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 1 170
+ 175 25
= 12 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 55 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 136 0
= 134 196
imp 197 6
all 198
imp 199 6
+ 135 12
* 143 65
= 201 202
imp 200 203
+ 196 1
= 205 58
imp 206 6
all 207
imp 208 6
= 12 3
imp 209 210
imp 211 6
imp 204 212
imp 213 6
v n12
= 57 215
imp 216 6
all 217
imp 218 6
imp 219 100
all 220
all 221
s 0
+ 223 1
s 135
* 225 10
s 226
= 224 227
imp 228 6
all 229
imp 230 6
* 1 227
+ 232 0
= 12 233
imp 234 6
all 235
imp 236 6
imp 237 6
imp 231 238
imp 239 6
imp 240 6
imp 222 241
imp 242 6
imp 243 6
imp 55 244
imp 245 6
imp 246 6
all 247
imp 248 6
imp 249 6
all 250
imp 251 6
= 10 3
= 1 3
imp 253 254
+ 4 1
= 256 12
imp 257 6
all 258
imp 259 6
= 64 65
imp 261 6
all 262
imp 263 6
* 12 10
+ 265 1
= 266 65
imp 267 6
imp 264 268
imp 269 6
imp 270 6
all 271
imp 272 6
imp 260 273
imp 274 6
imp 255 275
imp 276 6
= 0 1
imp 277 278
imp 252 279
imp 214 280
imp 195 281
imp 157 282
imp 133 283
imp 38 284
all 285
all 286
all 287
all 288
all 289
all 290
all 291
imp 16 292
imp 9 293
all 294
all 295
all 296
all 297"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
= 169 253
imp 254 89
all 255
imp 256 89
* 253 1
+ 258 17
= 259 127
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
= 7 253
imp 267 89
all 268
imp 269 89
+ 258 5
= 271 127
imp 272 89
all 273
imp 274 89
imp 275 89
imp 270 276
imp 277 89
imp 278 104
imp 266 279
all 280
all 281
all 282
all 283
* 168 112
s 285
= 7 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 5
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
* 286 1
+ 300 5
= 301 127
imp 302 89
all 303
imp 304 89
imp 305 89
imp 290 306
imp 307 89
imp 299 308
all 309
all 310
all 311
all 312
* 253 127
s 314
= 169 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 17
= 232 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
= 7 315
imp 329 89
all 330
imp 331 89
+ 320 5
= 232 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 332 338
imp 339 89
imp 340 104
imp 328 341
all 342
all 343
all 344
all 345
all 346
s 51
+ 348 1
* 51 5
s 350
= 349 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 51
= 17 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
= 169 0
imp 365 89
all 366
imp 367 89
v n6
* 5 369
s 370
+ 371 1
s 168
* 373 112
s 374
= 372 375
imp 376 89
all 377
imp 378 89
* 1 375
+ 380 370
= 127 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 379 386
imp 387 89
imp 299 388
imp 368 389
all 390
all 391
+ 253 1
= 393 351
imp 394 89
all 395
imp 396 89
+ 356 112
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 397 403
imp 404 89
imp 405 89
imp 392 406
imp 407 89
imp 408 89
imp 364 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
= 1 51
imp 417 418
all 419
all 420
= 216 6
imp 422 89
all 423
imp 424 89
all 425
= 271 17
imp 427 89
all 428
imp 429 89
imp 430 89
imp 270 431
imp 432 89
imp 433 89
all 434
imp 435 89
all 436
all 437
imp 308 299
all 439
all 440
all 441
all 442
imp 299 89
all 444
imp 445 89
all 446
all 447
all 448
s 369
= 169 450
imp 451 89
all 452
imp 453 89
v n7
* 5 455
s 456
+ 457 1
= 458 375
imp 459 89
all 460
imp 461 89
+ 380 456
= 127 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 462 468
imp 469 89
imp 299 470
imp 454 471
all 472
all 473
s 230
* 475 5
s 476
= 393 477
imp 478 89
all 479
imp 480 89
* 1 477
+ 482 112
= 17 483
imp 484 89
all 485
imp 486 89
imp 487 89
imp 481 488
imp 489 89
imp 490 89
imp 474 491
imp 492 89
imp 493 89
imp 364 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
= 169 455
imp 503 89
all 504
imp 505 89
v n8
* 5 507
s 508
+ 509 1
= 510 375
imp 511 89
all 512
imp 513 89
+ 380 508
= 127 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 514 520
imp 521 89
imp 299 522
imp 506 523
all 524
all 525
* 233 5
s 527
= 393 528
imp 529 89
all 530
imp 531 89
* 1 528
+ 533 112
= 17 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
imp 541 89
imp 526 542
imp 543 89
imp 544 89
imp 364 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
* 1 112
= 5 554
imp 555 89
imp 553 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 502 561
all 562
all 563
all 564
= 216 17
imp 566 89
all 567
imp 568 89
= 216 69
imp 570 89
all 571
imp 572 89
imp 220 573
imp 569 574
all 575
all 576
= 169 369
imp 578 89
all 579
imp 580 89
imp 581 471
all 582
all 583
s 238
= 393 585
imp 586 89
all 587
imp 588 89
* 1 585
+ 590 112
= 17 591
imp 592 89
all 593
imp 594 89
imp 595 89
imp 589 596
imp 597 89
imp 598 89
imp 584 599
imp 600 89
imp 601 89
imp 364 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 220
all 611
all 612
imp 220 613
all 614
= 393 232
imp 616 89
all 617
imp 618 89
* 127 112
+ 620 17
= 621 232
imp 622 89
imp 619 623
imp 624 89
= 7 232
imp 626 89
all 627
imp 628 89
* 127 5
+ 630 1
= 631 232
imp 632 89
imp 629 633
imp 634 89
= 112 5
= 17 1
imp 637 89
imp 636 638
imp 639 89
imp 635 640
imp 625 641
all 642
all 643
all 644
all 645
all 646
all 647
= 17 0
= 5 0
imp 649 650
= 216 112
imp 652 89
all 653
imp 654 89
= 7 127
imp 656 89
all 657
imp 658 89
* 112 17
+ 660 1
= 661 127
imp 662 89
imp 659 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 655 668
imp 669 89
imp 651 670
imp 671 89
imp 649 191
+ 148 1
= 674 127
imp 675 89
imp 659 676
imp 677 89
imp 678 89
all 679
imp 680 89
imp 655 681
imp 682 89
imp 673 683
imp 684 89
imp 685 104
imp 672 686
all 687
all 688
all 689
all 690
= 7 112
imp 692 89
all 693
imp 694 89
+ 69 1
= 696 112
imp 697 89
imp 695 698
imp 699 89
imp 700 672
all 701
all 702
all 703
all 704
= 25 112
imp 706 89
all 707
imp 708 89
imp 709 201
imp 117 191
imp 711 89
imp 710 712
imp 713 89
imp 714 710
all 715
all 716
all 717
= 231 528
imp 719 89
all 720
imp 721 89
+ 533 127
= 17 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 722 728
imp 729 89
imp 730 89
imp 526 731
imp 732 89
imp 733 89
imp 364 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 553 104
imp 742 743
all 744
all 745
all 746
all 747
* 112 1
= 749 17
imp 750 89
all 751
imp 752 89
= 749 69
imp 754 89
all 755
imp 756 89
imp 753 757
all 758
all 759
all 760
imp 173 108
all 762
all 763
= 25 69
imp 765 89
all 766
imp 767 89
imp 220 768
all 769
all 770
= 8 112
imp 772 89
all 773
imp 774 89
= 59 17
imp 776 89
all 777
imp 778 89
imp 775 779
imp 220 780
all 781
imp 121 89
imp 782 783
imp 784 89
imp 785 89
imp 220 786
imp 787 89
imp 788 89
all 789
imp 790 89
all 791
all 792
* 5 5
* 5 794
s 795
= 58 796
imp 797 89
all 798
imp 799 89
imp 220 800
all 801
* 660 59
* 148 70
= 803 804
all 805
all 806
all 807
all 808
= 216 127
imp 810 89
all 811
imp 812 89
= 8 127
imp 814 89
all 815
imp 816 89
= 59 232
imp 818 89
all 819
imp 820 89
imp 817 821
imp 220 822
all 823
* 168 232
s 825
* 826 5
* 253 232
s 828
* 829 1
s 830
= 827 831
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 226 838
imp 709 839
imp 824 840
imp 813 841
all 842
all 843
all 844
all 845
s 70
* 5 847
+ 848 1
* 17 849
s 850
s 69
* 852 847
= 851 853
all 854
all 855
all 856
= 59 112
imp 858 89
all 859
imp 860 89
imp 204 861
imp 220 862
all 863
* 6 127
s 865
* 866 1
* 315 17
s 868
= 867 869
imp 870 89
all 871
imp 872 89
imp 695 873
all 874
imp 875 89
all 876
imp 877 89
imp 864 878
imp 569 879
all 880
all 881
s 258
+ 660 5
* 883 884
+ 17 885
* 1 884
+ 887 17
* 888 253
+ 889 5
= 886 890
all 891
all 892
all 893
all 894
* 315 1
= 896 5
imp 897 89
all 898
imp 899 89
+ 232 5
= 901 321
imp 902 89
all 903
imp 904 89
imp 905 89
imp 319 906
imp 907 89
imp 900 908
imp 328 909
all 910
all 911
all 912
all 913
all 914
= 59 127
imp 916 89
all 917
imp 918 89
imp 775 919
imp 220 920
all 921
= 5 321
imp 923 89
all 924
imp 925 89
imp 926 89
imp 319 927
imp 928 89
= 169 232
imp 930 89
all 931
imp 932 89
* 168 369
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 455 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
= 112 941
imp 949 89
all 950
imp 951 89
imp 952 89
imp 939 953
imp 954 89
imp 948 955
imp 933 956
all 957
all 958
imp 959 89
imp 929 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 775 965
imp 922 966
imp 655 967
all 968
all 969
all 970
all 971
imp 299 817
all 973
all 974
all 975
all 976
= 128 5
imp 978 89
all 979
imp 980 89
* 168 127
s 982
= 7 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 5
= 112 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
imp 948 996
imp 933 997
all 998
all 999
imp 1000 89
all 1001
imp 1002 89
imp 981 1003
imp 782 1004
imp 220 1005
all 1006
all 1007
all 1008
all 1009
* 168 455
s 1011
= 7 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 5
= 507 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
imp 1025 299
imp 581 1026
all 1027
all 1028
imp 1029 89
imp 598 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
all 1038
all 1039
all 1040
all 1041
* 168 507
s 1043
= 7 1044
imp 1045 89
all 1046
imp 1047 89
v n9
* 1 1044
+ 1050 5
= 1049 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1048 1056
imp 1057 89
imp 1058 948
imp 933 1059
all 1060
all 1061
= 169 112
imp 1063 89
all 1064
imp 1065 89
= 232 989
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 987 1071
imp 1072 89
imp 1073 948
imp 1066 1074
imp 1062 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
* 112 232
s 1084
+ 1085 1
= 1086 477
imp 1087 89
all 1088
imp 1089 89
+ 482 1084
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
imp 1098 89
imp 474 1099
imp 1100 89
imp 1101 89
imp 364 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 610 1110
all 1111
all 1112
all 1113
* 5 1049
s 1115
+ 1116 1
= 1117 375
imp 1118 89
all 1119
imp 1120 89
+ 380 1115
= 127 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1121 1127
imp 1128 89
imp 299 1129
imp 581 1130
all 1131
all 1132
imp 1133 599
imp 1134 89
imp 1135 89
imp 364 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
+ 507 369
= 169 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 1130
all 1150
all 1151
* 232 112
s 1153
+ 1154 1
+ 369 127
s 1156
* 1157 5
s 1158
= 1155 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 1153
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1152 1173
imp 1174 89
imp 1175 89
imp 364 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1144 1184
all 1185
all 1186
imp 610 1187
all 1188
all 1189
all 1190
= 17 193
imp 1192 89
all 1193
hyp
spec 221 5 1195
v n12
= 169 1197
imp 1198 89
all 1199
imp 1200 89
* 5 348
s 1202
+ 1203 1
= 1204 375
imp 1205 89
all 1206
imp 1207 89
+ 380 1202
= 127 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1208 1214
imp 1215 89
imp 299 1216
imp 1201 1217
all 1218
all 1219
v n10
s 1221
* 1222 5
s 1223
= 231 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1220 1238
imp 1239 89
imp 1240 89
imp 364 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
v n13
= 169 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 1217
all 1255
all 1256
v n11
s 1258
* 1259 5
s 1260
= 393 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 112
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1257 1275
imp 1276 89
imp 1277 89
imp 364 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 220
imp 581 1217
all 1288
all 1289
imp 1290 599
imp 1291 89
imp 1292 89
imp 364 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 220
all 1302
= 216 348
imp 1304 89
all 1305
imp 1306 89
spec 614 348 1195
spec 425 51 1195
mp 1307 1308 1309
spec 1303 455 1310
spec 1287 5 1311
mp 1249 1312 1195
mp 569 1196 1313
= 232 5
= 232 0
imp 649 1316
* 112 369
+ 1318 1
= 1319 127
imp 1320 89
imp 659 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 655 1326
imp 1327 89
imp 1317 1328
imp 1329 89
= 112 0
= 369 0
imp 1331 1332
* 127 455
+ 1334 1
= 1335 232
imp 1336 89
imp 629 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 813 1342
imp 1343 89
imp 1333 1344
imp 1345 89
imp 1331 191
imp 635 89
all 1348
imp 1349 89
imp 813 1350
imp 1351 89
imp 1347 1352
imp 1353 89
= 369 1
imp 1354 1355
imp 1346 1356
= 127 0
imp 1358 650
= 216 232
imp 1360 89
all 1361
imp 1362 89
= 7 369
imp 1364 89
all 1365
imp 1366 89
* 232 17
+ 1368 1
= 1369 369
imp 1370 89
imp 1367 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1363 1376
imp 1377 89
imp 1359 1378
imp 1379 89
imp 1358 191
* 232 5
+ 1382 1
= 1383 369
imp 1384 89
imp 1367 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1363 1390
imp 1391 89
imp 1381 1392
imp 1393 89
imp 1394 104
imp 1380 1395
all 1396
= 661 455
imp 1398 89
imp 659 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 655 1404
imp 1405 89
imp 651 1406
imp 1407 89
= 674 455
imp 1409 89
imp 659 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 655 1415
imp 1416 89
imp 673 1417
imp 1418 89
imp 1419 104
imp 1408 1420
all 1421
all 1422
spec 690 112 1195
spec 1423 17 1424
spec 1397 232 1425
spec 1357 5 1426
* 1197 5
s 1428
+ 1429 1
= 1430 112
imp 1431 89
all 1432
imp 1433 89
* 17 232
* 1258 1
+ 1435 1436
= 1437 112
imp 1438 89
imp 1434 1439
imp 1440 89
imp 1323 1346
imp 635 1380
all 1443
= 696 369
imp 1445 89
imp 695 1446
imp 1447 89
imp 1448 1408
all 1449
all 1450
spec 704 112 1195
spec 1451 17 1452
spec 1444 232 1453
spec 1442 1436 1454
* 1250 17
s 1456
+ 1457 1
= 1458 5
imp 1459 89
all 1460
imp 1461 89
= 1 112
refl 17
law 1464
subst 1463 17 193 1195 1465
= 7 6
imp 1467 89
all 1468
imp 1469 89
= 1430 6
imp 1471 89
all 1472
imp 1473 89
= 1458 168
imp 1475 89
all 1476
imp 1477 89
imp 186 1462
imp 1478 1479
v n14
* 1481 112
s 1482
+ 1483 1
= 1484 17
imp 1485 89
all 1486
imp 1487 89
= 1484 5
imp 1489 89
all 1490
imp 1491 89
imp 108 1492
imp 1488 1493
all 1494
s 1436
spec 125 1496 1195
spec 1495 193 1497
spec 1480 193 1498
+ 1428 1
= 1500 5
imp 1501 89
all 1502
imp 1503 89
+ 1456 1
= 1505 5
imp 1506 89
all 1507
imp 1508 89
= 1458 6
imp 1510 89
all 1511
imp 1512 89
imp 1509 1513
spec 175 1436 1195
spec 1514 1 1515
= 1500 1428
imp 1517 89
all 1518
imp 1519 89
= 1505 1456
imp 1521 89
all 1522
imp 1523 89
imp 1509 1509
imp 1524 1525
+ 1482 1
= 1527 17
imp 1528 89
all 1529
imp 1530 89
= 1527 5
imp 1532 89
all 1533
imp 1534 89
imp 108 1535
imp 1531 1536
all 1537
spec 125 1436 1195
spec 1538 1436 1539
spec 1526 1 1540
= 1436 1436
= 1428 1
imp 1543 1509
spec 110 1436 1195
spec 1544 1436 1545
refl 1436
law 1547
mp 1542 1546 1548
mp 1520 1541 1549
+ 350 1
= 1551 5
imp 1552 89
all 1553
imp 1554 89
= 1500 350
imp 1556 89
all 1557
imp 1558 89
* 51 17
= 1505 1560
imp 1561 89
all 1562
imp 1563 89
+ 1560 1
= 1565 5
imp 1566 89
all 1567
imp 1568 89
imp 1569 1509
imp 1564 1570
spec 1538 55 1539
spec 1571 1 1572
+ 1197 1
= 1574 51
imp 1575 89
all 1576
imp 1577 89
+ 1250 1
= 1579 51
imp 1580 89
all 1581
imp 1582 89
= 1505 350
imp 1584 89
all 1585
imp 1586 89
imp 108 1587
imp 1583 1588
+ 1481 1
= 1590 51
imp 1591 89
all 1592
imp 1593 89
* 1481 17
+ 1595 1
= 1596 350
imp 1597 89
all 1598
imp 1599 89
imp 108 1600
imp 1594 1601
all 1602
v n15
+ 1604 1
= 1605 112
imp 1606 89
all 1607
imp 1608 89
* 1604 17
+ 1610 1
= 1611 148
imp 1612 89
all 1613
imp 1614 89
imp 108 1615
imp 1609 1616
all 1617
all 1618
spec 157 1258 1195
spec 1619 51 1620
spec 1603 1 1621
spec 1589 1 1622
mp 1578 1623 1195
spec 92 1 1195
mp 92 1624 1625
mp 1559 1573 1626
= 350 1
imp 1628 1569
spec 110 55 1195
spec 1629 1 1630
spec 56 1 1195
mp 56 1631 1632
mp 1555 1627 1633
mp 1504 1550 1634
mp 1504 1516 1635
mp 1474 1499 1636
spec 92 193 1195
mp 1470 1637 1638
subst 1462 193 17 1466 1639
mp 1434 1195 1640
= 1 127
+ 1318 1428
+ 1643 1
= 1644 127
imp 1645 89
all 1646
imp 1647 89
= 128 1643
imp 1649 89
all 1650
imp 1651 89
+ 232 1
= 1653 5
imp 1654 89
all 1655
imp 1656 89
= 8 232
imp 1658 89
all 1659
imp 1660 89
= 127 1
imp 1661 1662
imp 1657 1663
spec 214 112 1195
spec 1664 1437 1665
+ 127 1197
+ 1667 1
+ 1643 1197
= 1668 1669
imp 1670 89
all 1671
imp 1672 89
+ 901 1
+ 1334 1456
+ 1675 5
= 1674 1676
imp 1677 89
all 1678
imp 1679 89
= 1653 1675
imp 1681 89
all 1682
imp 1683 89
imp 1680 1684
+ 369 5
+ 1686 1
= 1687 18
imp 1688 89
all 1689
imp 1690 89
+ 369 1
= 1692 17
imp 1693 89
all 1694
imp 1695 89
imp 1691 1696
all 1697
spec 166 112 1195
spec 1698 1437 1699
spec 1685 1258 1700
+ 112 1258
+ 1437 1258
= 1702 1703
= 1667 1
+ 232 1250
+ 1706 1
= 1707 5
imp 1708 89
all 1709
imp 1710 89
imp 1705 1711
spec 110 1702 1195
spec 1712 1703 1713
+ 1221 1258
* 1715 127
+ 1258 1197
* 1717 232
= 1718 1
* 369 17
* 1715 1720
* 455 112
* 1717 1722
= 1723 1
* 1715 369
* 1725 17
* 1717 455
* 1727 112
= 1728 1
+ 1258 232
* 1730 17
+ 1197 369
* 1732 1
* 1 369
+ 1734 1428
+ 1735 1197
= 1733 1736
* 1732 6
= 1738 1
* 1 232
* 1 1258
+ 232 1258
+ 1741 1742
+ 1740 1743
* 193 232
+ 1745 1436
+ 1746 1258
* 6 369
+ 1748 1428
+ 1749 1197
= 1 1750
= 1750 1
+ 1741 232
+ 1740 1753
+ 1754 1258
* 5 1197
+ 1756 369
+ 370 1757
+ 1758 1197
= 1759 1
+ 1753 1258
+ 1740 1761
+ 1757 1197
+ 370 1763
+ 370 1
= 1764 1765
+ 1757 1
+ 1756 1692
= 1767 1768
* 17 1250
+ 1770 5
+ 1771 1
+ 1770 8
= 1772 1773
all 1774
spec 23 1741 1195
spec 1775 232 1776
spec 1769 1258 1777
refl 1762
law 1779
subst 1766 1761 1743 1778 1780
+ 1758 1
+ 370 1767
= 1782 1783
* 17 455
+ 1785 5
+ 1786 1
+ 1785 8
= 1787 1788
all 1789
spec 23 1740 1195
spec 1790 1753 1791
spec 1784 1258 1792
subst 1760 1762 1744 1781 1793
+ 1 1197
= 1750 1795
= 1749 1
+ 1740 232
+ 1798 1741
+ 370 369
+ 1800 1756
= 1801 1
+ 232 1741
+ 1740 1803
+ 369 1756
+ 370 1805
= 1806 1765
+ 1 369
= 1692 1808
spec 15 232 1195
spec 1809 1741 1810
refl 1804
law 1812
subst 1807 1803 1753 1811 1813
+ 1800 1
+ 370 1692
= 1815 1816
spec 1790 232 1791
spec 1817 1741 1818
subst 1802 1804 1754 1814 1819
+ 1798 1436
+ 1800 1428
= 1822 1815
* 1197 1
* 1 1197
= 1824 1825
spec 66 1258 1195
spec 1826 1 1827
refl 1821
law 1829
subst 1823 1436 1741 1828 1830
+ 1 1428
= 1749 1832
= 1748 1
* 216 232
+ 51 5
* 1836 369
= 1837 1
+ 232 1740
spec 1809 1740 1810
* 51 232
+ 1841 1740
* 51 369
+ 1843 370
+ 1 370
= 1844 1845
spec 56 232 1195
refl 1842
law 1848
subst 1846 1841 232 1847 1849
* 1836 1
+ 55 59
= 1851 1852
all 1853
spec 80 51 1195
spec 1854 1 1855
spec 1853 232 1856
subst 1838 1842 1839 1850 1857
subst 1838 1839 1798 1840 1858
= 1748 1734
= 6 1
+ 1 51
spec 15 1 1195
spec 14 51 1863
+ 5 51
= 1 1865
= 1865 1
+ 1 0
s 1868
+ 5 0
s 1870
= 1871 193
add0 1
law 1873
refl 1869
law 1875
subst 1872 1868 1 1874 1876
addS 1 0
law 1878
subst 1867 1869 193 1877 1879
refl 1862
law 1881
subst 1866 1862 193 1880 1882
subst 1861 1862 216 1864 1883
refl 1745
law 1885
subst 1860 193 216 1884 1886
subst 1834 1835 1798 1859 1887
refl 1746
law 1889
subst 1833 1745 1798 1888 1890
subst 1797 1821 1799 1831 1891
subst 1797 1799 1754 1820 1892
refl 1747
law 1894
subst 1796 1746 1754 1893 1895
subst 1752 1755 1744 1794 1896
subst 1751 1747 1744 1897 1895
* 1742 216
+ 369 1197
* 1900 1836
= 1901 1
+ 1741 1258
+ 1798 1903
+ 1756 1197
+ 1800 1905
= 1906 1
+ 232 1903
+ 1740 1908
+ 369 1905
+ 370 1910
= 1911 1765
+ 1756 1
+ 369 1913
= 1914 1768
+ 455 8
+ 455 1
+ 5 1917
= 1916 1918
all 1919
spec 34 232 1195
spec 1920 1741 1921
spec 1915 1258 1922
refl 1909
law 1924
subst 1912 1908 1743 1923 1925
spec 1817 1903 1818
subst 1907 1909 1744 1926 1927
* 232 216
* 1258 216
+ 1929 1930
* 369 1836
* 1197 1836
+ 1932 1933
= 1934 1
+ 1798 1930
+ 1800 1933
= 1937 1815
= 1933 1
+ 1258 1741
= 1574 1795
spec 15 1258 1195
spec 1941 1741 1942
* 1258 51
+ 1944 1436
* 1197 51
+ 1946 1428
= 1947 1
+ 1258 1436
+ 1197 1428
= 1950 1574
refl 1949
law 1952
subst 1951 1436 1741 1828 1953
= 1947 1832
spec 53 1258 1195
refl 1945
law 1957
subst 1955 1944 1258 1956 1958
subst 1948 1949 1940 1954 1959
* 1197 216
+ 1946 1824
= 1961 1962
* 1250 8
* 1250 5
* 1250 1
+ 1965 1966
= 1964 1967
all 1968
spec 74 1258 1195
spec 1969 51 1970
spec 1963 1 1971
subst 1939 1945 1940 1960 1972
subst 1939 1940 1903 1943 1973
refl 1936
law 1975
subst 1938 1930 1903 1974 1976
+ 1 1933
= 1934 1978
= 1932 1
* 232 51
* 232 1
+ 1981 1982
* 369 51
* 369 5
+ 1984 1985
= 1986 1
+ 232 1982
+ 369 1985
= 1989 1692
* 369 1
= 1991 1734
spec 66 232 1195
spec 1992 1 1993
refl 1988
law 1995
subst 1990 1982 1740 1994 1996
+ 1 1985
= 1986 1998
spec 53 232 1195
refl 1983
law 2001
subst 1999 1981 232 2000 2002
subst 1987 1988 1839 1997 2003
* 369 216
+ 1984 1991
= 2005 2006
* 455 8
* 455 5
* 455 1
+ 2009 2010
= 2008 2011
all 2012
spec 74 232 1195
spec 2013 51 2014
spec 2007 1 2015
subst 1980 1983 1839 2004 2016
subst 1980 1839 1798 1840 2017
refl 1931
law 2019
subst 1979 1929 1798 2018 2020
subst 1935 1936 1904 1977 2021
* 1900 1
+ 1991 1824
= 2023 2024
+ 455 5
* 2026 1
+ 2010 59
= 2027 2028
all 2029
spec 80 232 1195
spec 2030 1258 2031
spec 2025 216 2032
subst 1902 1931 1904 2022 2033
subst 1902 1904 1744 1928 2034
* 1742 193
* 1900 6
= 2037 2023
refl 2036
law 2039
subst 2038 193 216 1884 2040
* 1 6
= 1738 2042
spec 1941 232 1942
* 1730 193
refl 2045
law 2046
subst 2043 1730 1742 2044 2047
subst 1739 2036 1899 2041 2048
subst 1739 1899 1744 2035 2049
subst 1739 1744 1747 1898 2050
subst 1737 193 17 1466 2051
= 1728 554
= 1 1732
= 1574 1727
imp 2055 89
all 2056
imp 2057 89
= 1730 1725
imp 2058 2059
+ 1727 1
= 2061 1197
imp 2062 89
all 2063
imp 2064 89
imp 2065 1316
imp 2066 89
imp 2060 2067
imp 2068 89
+ 1197 1250
* 2070 507
= 1579 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 2055
+ 2071 1
= 2077 1250
imp 2078 89
all 2079
imp 2080 89
imp 2081 191
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 2076
+ 1250 1481
* 2087 1049
= 25 2088
imp 2089 89
all 2090
imp 2091 89
= 8 2071
imp 2092 2093
+ 2088 1
= 2095 17
imp 2096 89
all 2097
imp 2098 89
imp 2099 191
imp 2100 89
imp 2094 2101
imp 2102 89
imp 2103 2094
all 2104
spec 717 1725 1195
spec 2105 1258 2106
spec 2086 232 2107
mp 2069 2108 1195
+ 1717 1
= 2110 1727
imp 2111 89
all 2112
imp 2113 89
= 1574 1717
imp 2115 89
all 2116
imp 2117 89
= 1579 2070
imp 2119 89
all 2120
imp 2121 89
+ 2070 1
= 2123 5
imp 2124 89
all 2125
imp 2126 89
= 1579 5
imp 2128 89
all 2129
imp 2130 89
imp 2127 2131
imp 2122 2132
= 1590 17
imp 2134 89
all 2135
imp 2136 89
= 1590 5
imp 2138 89
all 2139
imp 2140 89
imp 108 2141
imp 2137 2142
all 2143
spec 125 1258 1195
spec 2144 1715 2145
spec 2133 1725 2146
+ 0 1197
+ 2148 1
= 2149 1717
imp 2150 89
all 2151
imp 2152 89
= 1574 2148
imp 2154 89
all 2155
imp 2156 89
+ 0 1250
= 1579 2158
imp 2159 89
all 2160
imp 2161 89
+ 2158 1
= 2163 5
imp 2164 89
all 2165
imp 2166 89
imp 2167 2131
imp 2162 2168
+ 0 1258
spec 2144 2170 2145
spec 2169 1715 2171
= 1258 2170
= 1197 1
imp 2174 2131
spec 110 1258 1195
spec 2175 2170 2176
= 1 2148
spec 3 1258 1195
refl 2170
law 2180
subst 2178 2170 1258 2179 2181
mp 2173 2177 2182
mp 2157 2172 2183
= 2110 1717
imp 2185 89
all 2186
imp 2187 89
= 2163 2070
imp 2189 89
all 2190
imp 2191 89
imp 2127 2167
imp 2192 2193
+ 0 1481
+ 2195 1
= 2196 17
imp 2197 89
all 2198
imp 2199 89
= 2196 5
imp 2201 89
all 2202
imp 2203 89
imp 108 2204
imp 2200 2205
all 2206
spec 125 2170 1195
spec 2207 1715 2208
spec 2194 1715 2209
= 1574 1197
imp 2211 89
all 2212
imp 2213 89
= 2 1258
imp 2215 89
all 2216
imp 2217 89
= 2 1197
imp 2219 89
all 2220
imp 2221 89
+ 1197 5
= 2163 2223
imp 2224 89
all 2225
imp 2226 89
imp 2131 2227
imp 2222 2228
= 2 1250
imp 2230 89
all 2231
imp 2232 89
+ 0 17
+ 2234 1
+ 1250 5
= 2235 2236
imp 2237 89
all 2238
imp 2239 89
imp 108 2240
imp 2233 2241
all 2242
= 2 112
imp 2244 89
all 2245
imp 2246 89
= 2235 135
imp 2248 89
all 2249
imp 2250 89
imp 108 2251
imp 2247 2252
all 2253
all 2254
spec 144 0 1195
spec 2255 1221 2256
spec 2243 1258 2257
spec 2229 1258 2258
spec 97 1221 1195
mp 2218 2259 2260
spec 92 1258 1195
mp 2214 2261 2262
mp 2153 2210 2263
= 1715 1715
= 1717 1
imp 2266 2127
spec 110 1715 1195
spec 2267 1715 2268
refl 1715
law 2270
mp 2265 2269 2271
mp 2188 2264 2272
mp 2153 2184 2273
mp 2118 2147 2274
* 1717 51
+ 2276 1
= 2277 1727
imp 2278 89
all 2279
imp 2280 89
= 2110 2276
imp 2282 89
all 2283
imp 2284 89
* 2070 51
= 2123 2286
imp 2287 89
all 2288
imp 2289 89
+ 2286 1
= 2291 5
imp 2292 89
all 2293
imp 2294 89
imp 2295 2127
imp 2290 2296
+ 2087 1
= 2298 17
imp 2299 89
all 2300
imp 2301 89
= 2298 5
imp 2303 89
all 2304
imp 2305 89
imp 108 2306
imp 2302 2307
all 2308
* 1715 51
spec 125 1715 1195
spec 2309 2310 2311
spec 2297 1725 2312
= 1715 2310
spec 2267 2310 2268
= 1 2276
= 2276 1
* 1221 51
+ 2318 1944
+ 1944 1946
= 2320 1
+ 1221 1944
+ 1258 1946
+ 1258 1
= 2323 2324
refl 2322
law 2326
subst 2325 1944 1258 1956 2327
+ 1 1946
= 2320 2329
spec 53 1221 1195
refl 2319
law 2332
subst 2330 2318 1221 2331 2333
subst 2321 2322 1715 2328 2334
* 1717 1
+ 1436 1824
= 2336 2337
* 2223 1
+ 1824 59
= 2339 2340
all 2341
spec 80 1221 1195
spec 2342 1258 2343
spec 2338 51 2344
subst 2317 2319 1715 2335 2345
refl 2310
law 2347
subst 2316 2310 1715 2346 2348
mp 2314 2315 2349
mp 2285 2313 2350
= 2061 1727
imp 2352 89
all 2353
imp 2354 89
= 2291 2071
imp 2356 89
all 2357
imp 2358 89
= 2077 5
imp 2360 89
all 2361
imp 2362 89
imp 2363 2295
imp 2359 2364
* 2087 51
+ 2366 1
= 2367 17
imp 2368 89
all 2369
imp 2370 89
= 2367 5
imp 2372 89
all 2373
imp 2374 89
imp 108 2375
imp 2371 2376
all 2377
spec 125 2310 1195
spec 2378 1725 2379
spec 2365 1725 2380
= 216 455
imp 2382 89
all 2383
imp 2384 89
= 2123 2070
imp 2386 89
all 2387
imp 2388 89
* 2070 5
= 2291 2390
imp 2391 89
all 2392
imp 2393 89
imp 220 2394
imp 2389 2395
= 2298 2087
imp 2397 89
all 2398
imp 2399 89
* 2087 17
+ 2401 1
* 2087 5
= 2402 2403
imp 2404 89
all 2405
imp 2406 89
imp 108 2407
imp 2400 2408
all 2409
+ 1481 1604
+ 2411 1
= 2412 112
imp 2413 89
all 2414
imp 2415 89
* 2411 17
+ 2417 1
= 2418 148
imp 2419 89
all 2420
imp 2421 89
imp 108 2422
imp 2416 2423
all 2424
all 2425
spec 157 1715 1195
spec 2426 1715 2427
spec 2410 51 2428
spec 2396 369 2429
spec 92 1715 1195
mp 2188 2430 2431
s 1049
+ 2433 1
= 2434 1224
imp 2435 89
all 2436
imp 2437 89
+ 1229 1049
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 1220 2447
imp 2448 89
imp 2449 89
imp 364 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
spec 1287 369 1311
mp 2458 2459 1195
mp 2385 2432 2460
mp 2281 2381 2461
= 1725 1725
= 1727 1
imp 2464 2363
spec 110 1725 1195
spec 2465 1725 2466
refl 1725
law 2468
mp 2463 2467 2469
mp 2355 2462 2470
mp 2281 2351 2471
mp 2114 2275 2472
mp 2058 2109 2473
refl 1730
law 2475
subst 2054 1730 1725 2474 2476
refl 1726
law 2478
subst 2053 1725 1730 2477 2479
subst 1729 1731 1703 2052 2480
* 369 1221
* 17 2482
* 369 1258
* 17 2484
+ 2483 2485
= 1 1728
+ 2482 2484
* 2488 17
* 455 1258
* 455 1197
+ 2490 2491
* 2492 112
= 2493 1
* 2482 17
* 2484 17
+ 2495 2496
* 2490 112
* 2491 112
+ 2498 2499
= 2500 1
+ 2483 2496
* 112 2490
+ 2503 2499
+ 2503 1
= 2504 2505
= 2499 1
* 17 1258
* 369 2508
* 112 1197
* 455 2510
= 2511 1
* 17 369
* 2513 1258
* 112 455
* 2515 1
* 112 2010
= 2516 2517
* 630 1
* 127 59
= 2519 2520
all 2521
spec 86 17 1195
spec 2522 369 2523
spec 2518 1258 2524
* 1720 1258
* 1722 1197
= 2527 1825
* 1 455
= 2010 2529
spec 66 369 1195
spec 2530 17 2531
refl 2526
law 2533
subst 2528 1720 2513 2532 2534
= 1 2527
* 1722 1
* 455 749
= 2537 2538
* 507 5
* 2540 1
* 507 59
= 2541 2542
all 2543
spec 86 369 1195
spec 2544 17 2545
spec 2539 1258 2546
subst 2536 2526 2509 2547 2534
subst 2512 2526 2514 2535 2548
subst 2512 2514 2485 2525 2549
* 1258 17
* 369 2551
* 1197 112
* 455 2553
= 2554 2010
spec 1826 17 1827
refl 2552
law 2557
subst 2555 2551 2508 2556 2558
* 2491 1
* 455 1824
= 2560 2561
spec 2544 1258 2545
spec 2562 17 2563
subst 2507 2552 2509 2559 2564
subst 2507 2509 2485 2550 2565
refl 2502
law 2567
subst 2506 2496 2485 2566 2568
+ 1 2499
= 2500 2570
= 2498 1
* 17 1221
* 369 2573
* 112 1258
* 455 2575
= 2576 1
* 2513 1221
spec 2518 1221 2524
* 1720 1221
* 1722 1258
= 2581 1741
refl 2580
law 2583
subst 2582 1720 2513 2532 2584
= 1 2581
spec 2539 1221 2546
subst 2586 2580 2574 2587 2584
subst 2577 2580 2578 2585 2588
subst 2577 2578 2483 2579 2589
* 1221 17
* 369 2591
* 1258 112
* 455 2593
= 2594 2010
= 1436 1741
spec 66 1221 1195
spec 2596 17 2597
refl 2592
law 2599
subst 2595 2591 2573 2598 2600
* 2490 1
* 455 1436
= 2602 2603
spec 2544 1221 2545
spec 2604 17 2605
subst 2572 2592 2574 2601 2606
subst 2572 2574 2483 2590 2607
refl 2497
law 2609
subst 2571 2495 2483 2608 2610
subst 2501 2502 2486 2569 2611
* 2492 1
+ 2602 2560
= 2613 2614
* 507 1197
+ 2616 5
* 2617 1
* 2616 1
+ 2619 59
= 2618 2620
all 2621
spec 80 2482 1195
spec 2622 2484 2623
spec 2615 17 2624
subst 2494 2497 2486 2612 2625
* 1221 369
* 1258 369
+ 2627 2628
* 1258 455
* 1197 455
+ 2630 2631
= 2632 1
+ 2482 2628
+ 2490 2631
+ 2490 1
= 2635 2636
spec 1826 369 1827
refl 2634
law 2639
subst 2637 2628 2484 2638 2640
+ 1 2631
= 2632 2642
spec 2596 369 2597
refl 2629
law 2645
subst 2643 2627 2482 2644 2646
subst 2633 2634 2488 2641 2647
spec 2338 369 2344
subst 2464 2629 2488 2648 2649
subst 2053 1725 2488 2650 2479
subst 1729 2489 2486 2626 2651
subst 2487 1726 2486 2652 2479
* 1715 2513
* 1717 2515
= 2655 1
* 1221 2513
* 1258 2513
+ 2657 2658
* 1258 2515
* 1197 2515
+ 2660 2661
= 2662 1
+ 2483 2658
+ 2503 2661
= 2665 2505
= 2661 1
* 17 2628
* 112 2631
= 2669 749
refl 2668
law 2671
subst 2670 2628 2484 2638 2672
* 2508 369
* 2510 1
* 112 1824
= 2675 2676
spec 2522 1258 2523
spec 2677 369 2678
* 2551 369
* 2553 455
= 2681 2529
refl 2680
law 2683
subst 2682 2551 2508 2556 2684
= 1 2681
* 2553 1
* 1197 749
= 2687 2688
* 1965 1
* 1250 59
= 2690 2691
all 2692
spec 86 1258 1195
spec 2693 17 2694
spec 2689 369 2695
subst 2686 2680 2658 2696 2684
subst 2667 2680 2674 2685 2697
subst 2667 2674 2668 2679 2698
subst 2667 2668 2485 2673 2699
refl 2664
law 2701
subst 2666 2658 2485 2700 2702
+ 1 2661
= 2662 2704
= 2660 1
* 17 2627
* 112 2630
= 2708 749
refl 2707
law 2710
subst 2709 2627 2482 2644 2711
* 2573 369
* 2575 1
* 112 1436
= 2714 2715
spec 2522 1221 2523
spec 2716 369 2717
* 2591 369
* 2593 455
= 2720 2529
refl 2719
law 2722
subst 2721 2591 2573 2598 2723
= 1 2720
* 2593 1
* 1258 749
= 2726 2727
* 1428 1
* 1197 59
= 2729 2730
all 2731
spec 86 1221 1195
spec 2732 17 2733
spec 2728 369 2734
subst 2725 2719 2657 2735 2723
subst 2706 2719 2713 2724 2736
subst 2706 2713 2707 2718 2737
subst 2706 2707 2483 2712 2738
refl 2659
law 2740
subst 2705 2657 2483 2739 2741
subst 2663 2664 2486 2703 2742
spec 2338 2513 2344
subst 2656 2659 2486 2743 2744
= 1723 2336
refl 1721
law 2747
subst 2746 1720 2513 2532 2748
subst 1724 2654 2486 2745 2749
subst 1724 2486 1726 2653 2750
subst 1724 1726 1703 2481 2751
= 1718 2336
= 169 2070
imp 2754 89
all 2755
imp 2756 89
imp 2757 1217
all 2758
all 2759
* 1049 232
s 2761
+ 2762 1
s 1715
* 2764 5
s 2765
= 2763 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 2761
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
imp 2779 89
imp 2760 2780
imp 2781 89
imp 2782 89
imp 364 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
s 455
+ 2792 1
= 2793 2766
imp 2794 89
all 2795
imp 2796 89
+ 2771 455
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2805 89
imp 2760 2806
imp 2807 89
imp 2808 89
imp 364 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
= 169 2087
imp 2818 89
all 2819
imp 2820 89
imp 2821 1217
all 2822
all 2823
s 507
+ 2825 1
s 1717
* 2827 5
s 2828
= 2826 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 507
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 89
imp 2824 2843
imp 2844 89
imp 2845 89
imp 364 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
= 393 2829
imp 2855 89
all 2856
imp 2857 89
+ 2834 112
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
imp 2824 2867
imp 2868 89
imp 2869 89
imp 364 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 232 1
imp 2878 2879
imp 2854 2880
= 169 2411
imp 2882 89
all 2883
imp 2884 89
imp 2885 1217
all 2886
all 2887
s 2070
* 2889 5
s 2890
= 231 2891
imp 2892 89
all 2893
imp 2894 89
* 1 2891
+ 2896 127
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
imp 2904 89
imp 2888 2905
imp 2906 89
imp 2907 89
imp 364 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
= 393 2891
imp 2917 89
all 2918
imp 2919 89
+ 2896 112
= 17 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 2928 89
imp 2888 2929
imp 2930 89
imp 2931 89
imp 364 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 104
imp 2916 2941
all 2942
imp 506 1217
all 2944
all 2945
imp 2946 731
imp 2947 89
imp 2948 89
imp 364 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2946 542
imp 2958 89
imp 2959 89
imp 364 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 104
imp 2957 2969
all 2970
all 2971
+ 455 507
spec 747 348 1195
spec 2972 2973 2974
spec 2943 127 2975
spec 2881 1720 2976
imp 933 1217
all 2978
all 2979
* 253 5
s 2981
= 2826 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 507
= 17 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
imp 2995 89
imp 2980 2996
imp 2997 89
imp 2998 89
imp 364 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 1221 1
+ 507 455
+ 1049 1
+ 1 1049
= 3010 3011
spec 15 507 1195
spec 3012 455 3013
+ 1049 507
= 1 3015
= 3010 1221
imp 3017 89
all 3018
imp 3019 89
= 3009 1049
imp 3020 3021
+ 1221 1
= 3023 1049
imp 3024 89
all 3025
imp 3026 89
= 455 0
imp 3027 3028
imp 3029 89
imp 3022 3030
imp 3031 89
= 3023 1258
imp 3033 89
all 3034
imp 3035 89
imp 3036 3017
= 2324 1221
imp 3038 89
all 3039
imp 3040 89
imp 3041 191
imp 3042 89
imp 3037 3043
imp 3044 89
imp 3045 3037
= 25 1197
imp 3047 89
all 3048
imp 3049 89
= 8 1258
imp 3050 3051
= 1574 17
imp 3053 89
all 3054
imp 3055 89
imp 3056 191
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 3052
all 3061
spec 717 1049 1195
spec 3062 507 3063
spec 3046 455 3064
mp 3032 3065 1195
mp 3020 3066 1195
refl 3009
law 3068
subst 3016 3009 1049 3067 3069
subst 3008 3009 2973 3014 3070
subst 3007 1049 2973 3071 1195
mp 2817 2977 3072
+ 233 1
= 3074 1261
imp 3075 89
all 3076
imp 3077 89
+ 1266 232
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3078 3084
imp 3085 89
imp 3086 89
imp 1257 3087
imp 3088 89
imp 3089 89
imp 364 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
= 169 1481
imp 3099 89
all 3100
imp 3101 89
imp 3102 1217
all 3103
all 3104
s 1197
* 3106 5
s 3107
= 393 3108
imp 3109 89
all 3110
imp 3111 89
* 1 3108
+ 3113 112
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3112 3119
imp 3120 89
imp 3121 89
imp 3105 3122
imp 3123 89
imp 3124 89
imp 364 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
* 1221 112
s 3134
+ 3135 1
= 3136 2829
imp 3137 89
all 3138
imp 3139 89
+ 2834 3134
= 17 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3140 3146
imp 3147 89
imp 3148 89
imp 2824 3149
imp 3150 89
imp 3151 89
imp 364 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3133 3160
+ 1481 369
= 169 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 1217
all 3167
all 3168
s 2593
+ 3170 1
+ 1197 127
s 3172
* 3173 5
s 3174
= 3171 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 2593
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3169 3189
imp 3190 89
imp 3191 89
imp 364 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 1301 3200
all 3201
+ 1604 369
= 169 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 1217
all 3208
all 3209
+ 1250 127
s 3211
* 3212 5
s 3213
= 1155 3214
imp 3215 89
all 3216
imp 3217 89
* 1 3214
+ 3219 1153
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3218 3225
imp 3226 89
imp 3227 89
imp 3210 3228
imp 3229 89
imp 3230 89
imp 364 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 1301 3239
all 3240
all 3241
imp 1286 3242
imp 1149 1217
all 3244
all 3245
imp 3246 1173
imp 3247 89
imp 3248 89
imp 364 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 1301 3257
all 3258
all 3259
imp 1301 3260
all 3261
spec 1190 348 1195
spec 3262 455 3263
spec 3243 369 3264
mp 2458 3265 1195
spec 3202 507 3266
spec 3161 17 3267
mp 3098 3268 1195
mp 2791 3073 3269
refl 1716
law 3271
subst 2753 127 1720 3270 3272
subst 1719 1721 1703 2752 3273
+ 1258 112
= 1574 1718
imp 3276 89
all 3277
imp 3278 89
= 3275 1716
imp 3279 3280
+ 1718 1
= 3282 1197
imp 3283 89
all 3284
imp 3285 89
imp 3286 1331
imp 3287 89
imp 3281 3288
imp 3289 89
* 2070 369
= 1579 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 3276
+ 3291 1
= 3297 1250
imp 3298 89
all 3299
imp 3300 89
imp 3301 191
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 3296
* 2087 455
= 25 3307
imp 3308 89
all 3309
imp 3310 89
= 8 3291
imp 3311 3312
+ 3307 1
= 3314 17
imp 3315 89
all 3316
imp 3317 89
imp 3318 191
imp 3319 89
imp 3313 3320
imp 3321 89
imp 3322 3313
all 3323
spec 717 1716 1195
spec 3324 1258 3325
spec 3306 112 3326
mp 3290 3327 1195
= 2110 1718
imp 3329 89
all 3330
imp 3331 89
spec 2133 1716 2146
mp 2118 3333 2274
= 2277 1718
imp 3335 89
all 3336
imp 3337 89
spec 2297 1716 2312
mp 2285 3339 2350
= 3282 1718
imp 3341 89
all 3342
imp 3343 89
= 2291 3291
imp 3345 89
all 3346
imp 3347 89
= 3297 5
imp 3349 89
all 3350
imp 3351 89
imp 3352 2295
imp 3348 3353
spec 2378 1716 2379
spec 3354 1716 3355
spec 2396 127 2429
mp 2188 3357 2431
= 2793 3108
imp 3359 89
all 3360
imp 3361 89
+ 3113 455
= 17 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3362 3368
imp 3369 89
imp 3370 89
imp 3105 3371
imp 3372 89
imp 3373 89
imp 364 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
= 169 1604
imp 3383 89
all 3384
imp 3385 89
imp 3386 1217
all 3387
all 3388
s 1250
* 3390 5
s 3391
= 393 3392
imp 3393 89
all 3394
imp 3395 89
* 1 3392
+ 3397 112
= 17 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
imp 3405 89
imp 3389 3406
imp 3407 89
imp 3408 89
imp 364 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 220
spec 1303 1049 1310
spec 3418 127 3419
mp 3382 3420 1195
mp 1363 3358 3421
mp 3338 3356 3422
= 1716 1716
imp 1719 3352
spec 110 1716 1195
spec 3425 1716 3426
mp 3424 3427 3272
mp 3344 3423 3428
mp 3338 3340 3429
mp 3332 3334 3430
mp 3279 3328 3431
= 1 3172
spec 1941 112 1942
refl 3275
law 3435
subst 3433 3275 1702 3434 3436
subst 1705 3275 1716 3432 3437
subst 1705 1716 1703 3274 3438
mp 1704 1714 3439
mp 1673 1701 3440
mp 1652 1666 3441
+ 1669 1
= 3443 1667
imp 3444 89
all 3445
imp 3446 89
+ 1676 1
= 3448 901
imp 3449 89
all 3450
imp 3451 89
+ 1675 1
= 3453 232
imp 3454 89
all 3455
imp 3456 89
imp 3452 3457
* 232 507
+ 3459 1482
+ 3460 5
+ 3461 1
= 3462 18
imp 3463 89
all 3464
imp 3465 89
+ 3460 1
= 3467 17
imp 3468 89
all 3469
imp 3470 89
imp 3466 3471
all 3472
spec 166 1437 1195
spec 3473 112 3474
spec 3458 1258 3475
= 1703 1702
= 1669 1
+ 1675 1250
+ 3479 1
= 3480 5
imp 3481 89
all 3482
imp 3483 89
imp 3478 3484
spec 110 1703 1195
spec 3485 1702 3486
= 1 1667
refl 1702
law 3489
subst 3488 1702 1703 3439 3490
mp 3477 3487 3491
mp 3447 3476 3492
mp 1648 3442 3493
refl 112
law 3495
subst 1642 112 1437 3494 3496
mp 1438 1641 3497
intro 3498
mp 1441 1455 3499
mp 1330 1427 3500
mp 672 3501 1195
mp 1315 1195 3502
intro 3503
gen 3504
mp 1194 1314 3505
intro 3506
dne 3507
intro 3508
intro 3509
intro 3510
intro 3511
intro 3512
intro 3513
intro 3514
gen 3515
gen 3516
gen 3517
gen 3518
gen 3519
gen 3520
gen 3521
intro 3522
intro 3523
gen 3524
gen 3525
gen 3526
gen 3527
intro 3528
imp 454 1130
all 3530
all 3531
imp 3532 491
imp 3533 89
imp 3534 89
imp 364 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
+ 507 450
= 169 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 1130
all 3549
all 3550
+ 369 230
s 3552
* 3553 5
s 3554
= 1155 3555
imp 3556 89
all 3557
imp 3558 89
* 1 3555
+ 3560 1153
= 17 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3559 3566
imp 3567 89
imp 3568 89
imp 3551 3569
imp 3570 89
imp 3571 89
imp 364 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3543 3580
all 3581
imp 1186 3582
all 3583
imp 368 523
all 3585
all 3586
imp 3587 406
imp 3588 89
imp 3589 89
imp 364 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
+ 455 0
= 169 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 523
all 3604
all 3605
s 620
+ 3607 1
+ 232 0
s 3609
* 3610 5
s 3611
= 3608 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 620
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 89
imp 3606 3626
imp 3627 89
imp 3628 89
imp 364 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3598 3637
all 3638
ind 1186
+ 507 0
= 169 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 1130
all 3646
all 3647
+ 369 0
s 3649
* 3650 5
s 3651
= 393 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 112
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 89
imp 3648 3666
imp 3667 89
imp 3668 89
imp 364 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
= 1 69
= 70 17
= 1 5
imp 368 1130
all 3681
all 3682
imp 3683 406
imp 3684 89
imp 3685 89
imp 364 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 418
spec 420 112 1195
spec 3695 1 3696
mp 3598 3697 1195
refl 1
law 3699
subst 3680 1 51 3698 3700
spec 53 5 1195
subst 3679 51 1 3701 3702
refl 59
law 3704
subst 3678 59 5 3703 3705
imp 933 1130
all 3707
all 3708
= 3074 2982
imp 3710 89
all 3711
imp 3712 89
+ 2987 232
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3721 89
imp 3709 3722
imp 3723 89
imp 3724 89
imp 364 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
+ 17 0
+ 112 0
= 1 3735
add0 17
law 3737
refl 3734
law 3739
subst 3736 3734 17 3738 3740
subst 3733 17 3734 3741 1195
subst 3677 5 59 3706 3742
intro 3743
gen 3744
mp 3639 3640 3745
* 5 1221
s 3747
+ 3748 1
= 3749 375
imp 3750 89
all 3751
imp 3752 89
+ 380 3747
= 127 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 299 3761
imp 506 3762
all 3763
all 3764
imp 3765 542
imp 3766 89
imp 3767 89
imp 364 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
= 5 1740
imp 3777 89
imp 3776 3778
imp 3779 89
imp 3780 89
all 3781
= 169 2792
imp 3783 89
all 3784
imp 3785 89
imp 3786 3762
all 3787
all 3788
s 233
* 3790 5
s 3791
= 393 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 112
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
imp 3805 89
imp 3789 3806
imp 3807 89
imp 3808 89
imp 364 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
= 169 507
imp 3818 89
all 3819
imp 3820 89
* 5 1258
s 3822
+ 3823 1
= 3824 375
imp 3825 89
all 3826
imp 3827 89
+ 380 3822
= 127 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 299 3836
imp 3821 3837
all 3838
all 3839
* 450 5
s 3841
= 393 3842
imp 3843 89
all 3844
imp 3845 89
* 1 3842
+ 3847 112
= 17 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3846 3853
imp 3854 89
imp 3855 89
imp 3840 3856
imp 3857 89
imp 3858 89
imp 364 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
= 5 1734
imp 3868 89
imp 3867 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3817 3874
imp 454 3837
all 3876
all 3877
imp 3878 491
imp 3879 89
imp 3880 89
imp 364 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
s 1756
+ 3890 1
= 3891 375
imp 3892 89
all 3893
imp 3894 89
+ 380 1756
= 127 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 299 3903
imp 506 3904
all 3905
all 3906
imp 3907 542
imp 3908 89
imp 3909 89
imp 364 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
= 5 2529
imp 3919 89
imp 3918 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3889 3925
all 3926
spec 564 127 1195
spec 3927 5 3928
spec 3875 1 3929
mp 3543 3930 1195
+ 1049 2792
= 169 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 3762
all 3937
all 3938
* 369 127
s 3940
+ 3941 1
+ 455 233
s 3943
* 3944 5
s 3945
= 3942 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 3940
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
imp 3959 89
imp 3939 3960
imp 3961 89
imp 3962 89
imp 364 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
+ 1221 2825
= 169 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 3837
all 3977
all 3978
s 3544
* 3980 5
s 3981
= 393 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 112
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
imp 3995 89
imp 3979 3996
imp 3997 89
imp 3998 89
imp 364 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
* 749 232
* 630 369
= 4009 1
* 112 1740
* 127 370
* 127 1
= 4012 4013
= 1 17
refl 5
law 4016
subst 4015 5 1740 1195 4017
refl 4011
law 4019
subst 4014 1740 5 4018 4020
* 1 1084
= 1 4012
= 4012 1
* 554 232
* 5 127
* 4026 1
* 5 4013
= 4027 4028
spec 86 1 1195
spec 85 112 4030
spec 4029 232 4031
= 4009 1734
* 1 127
= 4013 4034
spec 66 112 1195
spec 4035 1 4036
refl 4008
law 4038
subst 4033 749 554 4037 4039
= 1 4009
* 1382 1
* 232 59
= 4042 4043
all 4044
spec 86 112 1195
spec 4045 1 4046
spec 2521 232 4047
subst 4041 4008 4011 4048 4039
subst 4024 4008 4025 4040 4049
subst 4024 4025 4022 4032 4050
subst 4023 4011 4022 4051 4020
subst 4010 4025 4022 4032 4040
subst 4010 4022 4011 4052 4053
subst 4010 4011 148 4021 4054
imp 933 3837
all 4056
all 4057
* 455 127
* 4059 1049
s 4060
+ 4061 1
= 4062 2982
imp 4063 89
all 4064
imp 4065 89
+ 2987 4060
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 4058 4075
imp 4076 89
imp 4077 89
imp 364 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
s 133
+ 127 168
+ 232 112
s 4089
= 4090 1
+ 17 127
+ 51 4092
+ 232 253
= 1 4094
= 4094 1
+ 51 17
+ 127 4097
+ 51 112
+ 232 4099
= 4100 1
+ 51 133
+ 51 4089
= 4103 216
+ 1 232
= 1653 4105
spec 15 127 1195
spec 4106 17 4107
refl 4102
law 4109
subst 4104 133 4092 4108 4110
+ 232 216
+ 51 1653
= 4112 4113
+ 369 8
+ 5 1692
= 4115 4116
all 4117
spec 34 127 1195
spec 4118 51 4119
spec 4114 17 4120
subst 4101 4102 4093 4111 4121
= 4094 1653
= 253 1
+ 17 51
+ 1 112
= 113 4126
spec 15 17 1195
spec 4127 51 4128
+ 112 51
= 1 4130
= 4130 1
s 3734
s 3735
= 4134 193
refl 4133
law 4136
subst 4135 3734 17 3738 4137
addS 17 0
law 4139
subst 4132 4133 168 4138 4140
refl 4125
law 4142
subst 4131 4125 168 4141 4143
subst 4124 4125 4097 4129 4144
refl 4088
law 4146
subst 4123 168 4097 4145 4147
subst 4096 4098 4093 4122 4148
subst 4095 4088 4093 4149 4147
+ 4092 51
+ 112 232
+ 4152 51
= 4153 1
+ 51 127
+ 17 4155
+ 112 216
+ 51 113
= 4157 4158
+ 127 8
+ 5 128
= 4160 4161
all 4162
spec 34 17 1195
spec 4163 51 4164
spec 4159 127 4165
+ 127 51
+ 17 4167
+ 232 51
+ 112 4169
= 4170 113
spec 4106 51 4107
refl 4168
law 4173
subst 4171 4167 4155 4172 4174
+ 4152 1
+ 112 1653
= 4176 4177
+ 127 5
+ 4179 1
= 4180 4160
all 4181
spec 23 17 1195
spec 4182 127 4183
spec 4178 51 4184
subst 4154 4168 4156 4175 4185
subst 4154 4156 4093 4166 4186
s 4092
= 1 4153
+ 4092 0
s 4190
+ 4152 0
s 4192
= 4193 193
add0 4092
law 4195
refl 4191
law 4197
subst 4194 4190 4092 4196 4198
addS 4092 0
law 4200
subst 4154 4191 4188 4199 4201
refl 4151
law 4203
subst 4189 4151 4188 4202 4204
= 4090 193
refl 4087
law 4207
subst 4206 133 4092 4108 4208
subst 4091 4188 4151 4205 4209
subst 4091 4151 4093 4187 4210
subst 4091 4093 4088 4150 4211
+ 1049 455
= 169 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 3762
all 4218
all 4219
* 369 112
s 4221
+ 4222 1
+ 455 232
s 4224
* 4225 5
s 4226
= 4223 4227
imp 4228 89
all 4229
imp 4230 89
* 1 4227
+ 4232 4221
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4231 4238
imp 4239 89
imp 4240 89
imp 4220 4241
imp 4242 89
imp 4243 89
imp 364 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
+ 1221 507
= 169 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 3837
all 4258
all 4259
s 1145
* 4261 5
s 4262
= 393 4263
imp 4264 89
all 4265
imp 4266 89
* 1 4263
+ 4268 112
= 17 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4267 4274
imp 4275 89
imp 4276 89
imp 4260 4277
imp 4278 89
imp 4279 89
imp 364 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
s 4253
= 169 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 3837
all 4294
all 4295
* 112 1049
s 4297
+ 4298 1
s 4261
* 4300 5
s 4301
= 4299 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 4297
= 17 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 89
imp 4296 4316
imp 4317 89
imp 4318 89
imp 364 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4288 4327
imp 581 3904
all 4329
all 4330
imp 4331 599
imp 4332 89
imp 4333 89
imp 364 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 454 3904
all 4343
all 4344
* 112 1221
s 4346
+ 4347 1
= 4348 477
imp 4349 89
all 4350
imp 4351 89
+ 482 4346
= 17 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4352 4358
imp 4359 89
imp 4360 89
imp 4345 4361
imp 4362 89
imp 4363 89
imp 364 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4342 4372
all 4373
spec 1113 232 1195
spec 4374 133 4375
spec 4328 749 4376
s 1722
+ 4378 1
= 4379 4263
imp 4380 89
all 4381
imp 4382 89
+ 4268 1722
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
imp 4391 89
imp 4260 4392
imp 4393 89
imp 4394 89
imp 364 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 3867 4403
spec 4404 1 1195
mp 3776 4405 1195
mp 4252 4377 4406
subst 4086 4087 4088 4212 4407
subst 4007 4008 148 4055 4408
intro 4409
mp 3777 1195 1195
intro 4411
intro 4412
mp 3779 1195 4413
intro 4414
dne 4415
mp 3777 4410 4416
intro 4417
mp 3776 1195 1195
intro 4419
intro 4420
mp 3779 1195 4421
intro 4422
dne 4423
mp 3776 4418 4424
intro 4425
mp 3780 4426 1195
mp 3971 1195 4427
intro 4428
gen 4429
mp 3782 3931 4430
intro 4431
dne 4432
intro 4433
gen 4434
intro 4435
gen 4436
mp 3584 3746 4437
intro 4438
gen 4439
gen 4440
gen 4441
mp 1191 3529 4442
intro 4443
imp 3786 523
all 4445
all 4446
* 127 369
s 4448
+ 4449 1
= 4450 3792
imp 4451 89
all 4452
imp 4453 89
+ 3797 4448
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 89
imp 4447 4463
imp 4464 89
imp 4465 89
imp 364 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
= 169 2825
imp 4475 89
all 4476
imp 4477 89
imp 4478 1130
all 4479
all 4480
* 232 455
s 4482
+ 4483 1
s 450
* 4485 5
s 4486
= 4484 4487
imp 4488 89
all 4489
imp 4490 89
* 1 4487
+ 4492 4482
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4491 4498
imp 4499 89
imp 4500 89
imp 4481 4501
imp 4502 89
imp 4503 89
imp 364 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
= 7 826
imp 4513 89
all 4514
imp 4515 89
* 1 826
+ 4517 5
= 369 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4516 4523
imp 4524 89
imp 4525 299
imp 4478 4526
all 4527
all 4528
imp 4529 89
imp 4500 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
s 2792
* 4538 5
s 4539
= 393 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 112
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
= 169 2433
imp 4554 89
all 4555
imp 4556 89
imp 948 299
imp 4557 4558
all 4559
all 4560
imp 4561 89
imp 4553 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
* 17 127
= 1049 1018
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 1016 4576
imp 4577 89
imp 4578 299
imp 581 4579
all 4580
all 4581
imp 4582 89
imp 598 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
all 4591
all 4592
spec 1041 5 1195
spec 4593 1 4594
spec 1039 253 4595
spec 4570 4571 4596
imp 4557 3762
all 4598
all 4599
* 369 507
s 4601
+ 4602 1
= 4603 4540
imp 4604 89
all 4605
imp 4606 89
+ 4545 4601
= 17 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4607 4613
imp 4614 89
imp 4615 89
imp 4600 4616
imp 4617 89
imp 4618 89
imp 364 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
= 169 1222
imp 4628 89
all 4629
imp 4630 89
imp 4631 3837
all 4632
all 4633
* 455 1049
s 4635
+ 4636 1
s 2825
* 4638 5
s 4639
= 4637 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 4635
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
imp 4653 89
imp 4634 4654
imp 4655 89
imp 4656 89
imp 364 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
= 112 357
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 355 4670
imp 4671 89
= 232 292
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 290 4677
imp 4678 89
= 232 3754
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 3753 4684
imp 4685 89
imp 4679 4686
imp 4557 4687
all 4688
all 4689
= 112 4608
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4607 4695
imp 4696 89
imp 4697 89
imp 4690 4698
imp 4699 89
imp 4700 89
imp 4672 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
spec 4663 5 1195
spec 4704 1 1195
* 51 112
s 4709
= 349 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 51
= 127 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
= 216 450
imp 4724 89
all 4725
imp 4726 89
= 216 2792
imp 4728 89
all 4729
imp 4730 89
* 51 127
s 4732
= 7 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 5
= 232 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
s 1560
= 7 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 5
= 112 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
imp 4746 4760
imp 4731 4761
spec 4528 0 1195
spec 4762 51 4763
spec 425 232 1195
mp 4727 4764 4765
mp 4723 4766 1195
mp 364 1195 4767
= 5 455
imp 4769 89
* 373 232
s 4771
= 1117 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 1115
= 369 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
+ 373 1
= 4786 2825
imp 4787 89
all 4788
imp 4789 89
s 253
+ 4791 1
= 4792 2433
imp 4793 89
all 4794
imp 4795 89
* 4791 369
s 4797
= 7 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 5
= 455 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
* 4791 127
s 4812
= 7 4813
imp 4814 89
all 4815
imp 4816 89
* 1 4813
+ 4818 5
= 232 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
imp 4811 4826
imp 4796 4827
* 1 507
imp 1025 4525
imp 4631 4830
all 4831
spec 4832 6 1195
spec 4828 4829 4833
= 393 5
imp 4835 89
all 4836
imp 4837 89
= 4792 6
imp 4839 89
all 4840
imp 4841 89
imp 4838 4842
spec 175 6 1195
spec 4843 455 4844
mp 3821 4845 1195
mp 4790 4834 4846
= 393 1049
imp 4848 89
all 4849
imp 4850 89
* 253 369
s 4852
= 7 4853
imp 4854 89
all 4855
imp 4856 89
* 1 4853
+ 4858 5
= 455 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4857 4864
imp 4865 89
= 3749 4798
imp 4867 89
all 4868
imp 4869 89
+ 4803 3747
= 455 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4866 4878
imp 4851 4879
= 169 1221
imp 4881 89
all 4882
imp 4883 89
* 373 455
s 4885
= 3824 4886
imp 4887 89
all 4888
imp 4889 89
* 1 4886
+ 4891 3822
= 507 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4890 4897
imp 4898 89
imp 1025 4899
imp 4884 4900
all 4901
spec 4902 5 1195
spec 4880 1 4903
mp 3821 4904 1195
all 4832
= 169 1259
imp 4907 89
all 4908
imp 4909 89
imp 4910 1059
all 4911
all 4912
= 393 2433
imp 4914 89
all 4915
imp 4916 89
imp 340 4866
imp 4917 4918
imp 4913 4919
= 169 3106
imp 4921 89
all 4922
imp 4923 89
* 168 1049
s 4925
= 7 4926
imp 4927 89
all 4928
imp 4929 89
* 1 4926
+ 4931 5
= 1221 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4930 4937
imp 4938 89
imp 4939 1025
imp 4924 4940
all 4941
all 4942
imp 4525 1025
imp 4631 4944
imp 4943 4945
all 4946
* 168 1221
s 4948
= 7 4949
imp 4950 89
all 4951
imp 4952 89
* 1 4949
+ 4954 5
= 1258 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
imp 4962 1058
imp 933 4963
all 4964
all 4965
imp 948 1058
imp 1066 4967
imp 4966 4968
all 4969
all 4970
* 168 1258
s 4972
= 7 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 5
= 1197 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
= 1221 941
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 939 4991
imp 4992 89
imp 4986 4993
imp 933 4994
all 4995
all 4996
= 507 989
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 987 5002
imp 5003 89
imp 5004 4939
imp 1066 5005
imp 4997 5006
all 5007
all 5008
all 5009
* 168 1197
s 5011
= 7 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 5
= 1250 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
imp 5025 948
imp 933 5026
all 5027
all 5028
imp 1073 4962
imp 1066 5030
imp 5029 5031
all 5032
all 5033
all 5034
all 5035
= 1481 1051
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 1048 5041
imp 5042 89
imp 5043 948
imp 933 5044
all 5045
all 5046
= 1197 941
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 939 5052
imp 5053 89
imp 1073 5054
imp 1066 5055
imp 5047 5056
all 5057
all 5058
all 5059
all 5060
all 5061
spec 1082 232 1195
spec 5062 127 5063
spec 5036 112 5064
spec 5010 17 5065
spec 4971 2792 5066
spec 4947 5 5067
spec 4920 1 5068
mp 4906 5069 1195
mp 4478 5070 1195
mp 299 5071 1195
mp 4525 4905 5072
mp 4785 4847 5073
intro 5074
= 25 507
imp 5076 89
all 5077
imp 5078 89
imp 638 4838
imp 121 5080
spec 210 5 1195
spec 5081 455 5082
= 393 6
imp 5084 89
all 5085
imp 5086 89
imp 5087 121
spec 763 5 1195
spec 5088 455 5089
mp 4478 5090 1195
mp 5079 5083 5091
mp 4770 5092 1195
mp 3821 5075 5093
mp 1129 1195 5094
intro 5095
s 2573
+ 5097 1
s 6
* 5099 127
s 5100
= 5098 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 2573
= 232 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
subst 4015 5 455 1195 4017
s 2433
* 5116 127
s 5117
= 3749 5118
imp 5119 89
all 5120
imp 5121 89
* 1 5118
+ 5123 3747
= 232 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5122 5129
imp 5130 89
* 2825 112
s 5132
= 7 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 5
= 127 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
= 2793 5133
imp 5147 89
all 5148
imp 5149 89
+ 5138 455
= 127 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
* 2433 127
s 5159
= 2826 5160
imp 5161 89
all 5162
imp 5163 89
* 1 5160
+ 5165 507
= 232 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
= 7 5160
imp 5174 89
all 5175
imp 5176 89
+ 5165 5
= 232 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
= 455 1
imp 5185 5186
imp 5173 5187
* 1222 232
s 5189
= 169 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 17
= 369 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
= 7 5190
imp 5204 89
all 5205
imp 5206 89
+ 5195 5
= 369 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5207 5213
imp 5214 89
imp 5215 104
imp 5203 5216
all 5217
= 169 4853
imp 5219 89
all 5220
imp 5221 89
+ 4858 17
= 455 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5222 5228
imp 5229 89
imp 4866 104
imp 5230 5231
all 5232
all 5233
= 507 321
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 319 5239
imp 5240 89
= 507 333
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 332 5246
imp 5247 89
imp 5248 104
imp 5241 5249
all 5250
all 5251
all 5252
spec 346 112 1195
spec 5253 17 5254
spec 5234 455 5255
spec 5218 369 5256
spec 5188 1 5257
* 2825 232
s 5259
= 2793 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 455
= 369 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
= 2826 2825
imp 5274 89
all 5275
imp 5276 89
= 2434 2433
imp 5278 89
all 5279
imp 5280 89
* 2433 369
s 5282
= 7 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 5
= 455 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
imp 5296 5185
imp 5281 5297
spec 4832 455 1195
spec 5298 369 5299
spec 92 2792 1195
mp 5277 5300 5301
mp 5273 5302 1195
mp 5158 5258 5303
= 169 866
imp 5305 89
all 5306
imp 5307 89
* 1 866
+ 5309 17
= 232 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5308 5315
imp 5316 89
subst 5317 5 455 1195 1195
mp 5146 5304 5318
subst 5131 369 1 5319 1195
subst 5114 455 5 5115 5320
mp 1129 1195 5321
intro 5322
mp 4770 5096 5323
intro 5324
dne 5325
intro 5326
intro 5327
gen 5328
gen 5329
mp 4481 1195 5330
mp 4500 5331 1195
intro 5332
mp 4503 4768 5333
intro 5334
mp 4506 4708 5335
intro 5336
mp 4706 4707 5337
intro 5338
intro 5339
mp 4529 1195 1195
intro 5341
intro 5342
mp 4531 1195 5343
intro 5344
dne 5345
mp 4529 5340 5346
intro 5347
mp 4500 1195 1195
intro 5349
intro 5350
mp 4531 1195 5351
intro 5352
dne 5353
mp 4500 5348 5354
intro 5355
mp 4532 5356 1195
mp 4665 1195 5357
intro 5358
gen 5359
mp 4534 1195 5360
intro 5361
dne 5362
mp 4627 1195 5363
intro 5364
gen 5365
mp 4537 4597 5366
intro 5367
dne 5368
intro 5369
mp 598 1195 1195
intro 5371
intro 5372
mp 600 1195 5373
intro 5374
dne 5375
mp 598 5370 5376
intro 5377
mp 584 1195 1195
intro 5379
intro 5380
mp 600 1195 5381
intro 5382
dne 5383
mp 584 5378 5384
intro 5385
mp 601 1195 1195
intro 5387
intro 5388
mp 603 1195 5389
intro 5390
dne 5391
mp 601 5386 5392
intro 5393
mp 364 1195 1195
intro 5395
intro 5396
mp 603 1195 5397
intro 5398
dne 5399
mp 364 5394 5400
intro 5401
mp 604 5402 1195
mp 4512 1195 5403
intro 5404
gen 5405
mp 606 1195 5406
intro 5407
dne 5408
mp 4474 1195 5409
intro 5410
gen 5411
mp 609 1195 5412
intro 5413
dne 5414
intro 5415
gen 5416
gen 5417
gen 5418
mp 1114 4444 5419
intro 5420
* 253 455
s 5422
= 7 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 5
= 507 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 89
all 5437
imp 1058 89
all 5439
imp 5440 89
= 1221 292
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 290 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
all 5451
spec 448 369 1195
spec 5452 232 5453
spec 5441 5 5454
= 169 5423
imp 5456 89
all 5457
imp 5458 89
+ 5428 17
= 507 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
* 230 507
s 5468
= 7 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 5
= 1049 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
= 169 829
imp 5483 89
all 5484
imp 5485 89
* 1 829
+ 5487 17
= 369 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
= 7 829
imp 5496 89
all 5497
imp 5498 89
+ 5487 5
= 369 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
* 230 369
s 5508
= 169 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 17
= 455 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
= 7 5509
imp 5523 89
all 5524
imp 5525 89
+ 5514 5
= 455 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5534 104
imp 5522 5535
* 233 455
s 5537
= 169 5538
imp 5539 89
all 5540
imp 5541 89
* 1 5538
+ 5543 17
= 507 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5542 5549
imp 5550 89
= 7 5538
imp 5552 89
all 5553
imp 5554 89
+ 5543 5
= 507 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5555 5561
imp 5562 89
imp 5563 104
imp 5551 5564
all 5565
* 253 507
s 5567
= 169 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 17
= 1049 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
= 7 5568
imp 5582 89
all 5583
imp 5584 89
+ 5573 5
= 1049 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5585 5591
imp 5592 89
imp 5593 104
imp 5581 5594
all 5595
all 5596
= 1221 321
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 319 5602
imp 5603 89
= 1221 333
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 332 5609
imp 5610 89
imp 5611 104
imp 5604 5612
all 5613
all 5614
all 5615
spec 346 232 1195
spec 5616 127 5617
spec 5597 17 5618
spec 5566 1 5619
spec 5536 5 5620
= 393 127
imp 5622 89
all 5623
imp 5624 89
= 231 232
imp 5626 89
all 5627
imp 5628 89
imp 5482 5534
imp 5629 5630
imp 581 4940
all 5632
spec 5633 17 1195
spec 5631 1 5634
mp 5625 5635 1195
mp 5436 5636 1195
mp 5507 5621 5637
mp 5495 5638 1195
subst 5482 1 5 5639 1195
mp 5467 1195 5640
intro 5641
gen 5642
mp 5438 5455 5643
intro 5644
dne 5645
intro 5646
intro 5647
intro 5648
gen 5649
gen 5650
gen 5651
gen 5652
gen 5653
gen 5654
gen 5655
mp 1083 5421 5656
intro 5657
imp 817 779
imp 220 5659
all 5660
+ 232 17
+ 5662 1
= 5663 5
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
imp 5670 89
imp 220 5671
imp 5672 89
imp 5673 89
all 5674
+ 369 112
+ 5676 1
= 5677 5
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 782 5682
imp 5683 89
imp 5684 89
imp 220 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
spec 792 113 1195
spec 5690 5 5691
imp 1058 299
imp 506 5693
all 5694
all 5695
imp 5696 89
imp 730 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 1025 996
imp 581 5706
all 5707
all 5708
imp 5709 89
all 5710
imp 1661 779
imp 220 5712
all 5713
= 1692 5
imp 5715 89
all 5716
imp 5717 89
imp 1058 996
imp 506 5719
all 5720
all 5721
imp 5722 89
all 5723
imp 5724 89
imp 5718 5725
imp 5714 5726
imp 220 5727
= 1917 5
imp 5729 89
all 5730
imp 5731 89
imp 4939 996
imp 933 5733
all 5734
all 5735
imp 5736 89
all 5737
imp 5738 89
imp 5732 5739
imp 782 5740
imp 220 5741
all 5742
+ 507 1
= 5744 5
imp 5745 89
all 5746
imp 5747 89
= 1258 941
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 939 5753
imp 5754 89
imp 5755 996
imp 933 5756
all 5757
all 5758
imp 5759 89
all 5760
imp 5761 89
imp 5748 5762
imp 782 5763
imp 220 5764
all 5765
all 5766
spec 1009 127 1195
spec 5767 112 5768
spec 5743 17 5769
spec 5728 1 5770
mp 220 5771 1195
mp 5661 5772 1195
= 1653 5662
imp 5774 89
all 5775
imp 5776 89
= 1692 5676
imp 5778 89
all 5779
imp 5780 89
imp 5681 5718
imp 5781 5782
= 1917 17
imp 5784 89
all 5785
imp 5786 89
imp 108 5732
imp 5787 5788
all 5789
spec 125 127 1195
spec 5790 4179 5791
spec 5783 1 5792
= 4179 4179
spec 5775 5 1195
refl 4179
law 5796
mp 5794 5795 5797
intro 5798
mp 5777 5793 5799
mp 5667 5800 1195
mp 1657 5773 5801
= 3074 3842
imp 5803 89
all 5804
imp 5805 89
+ 3847 232
= 17 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5806 5812
imp 5813 89
imp 4939 299
imp 3821 5815
all 5816
all 5817
imp 5818 89
imp 5814 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
* 233 112
s 5828
= 231 5829
imp 5830 89
all 5831
imp 5832 89
* 1 5829
+ 5834 127
= 5 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
= 127 4518
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 4516 5847
imp 5848 89
= 112 4518
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 4516 5854
imp 5855 89
imp 5849 5856
imp 506 5857
all 5858
all 5859
imp 5860 89
imp 5842 5861
imp 5862 89
imp 5863 89
all 5864
imp 1661 861
imp 220 5866
all 5867
= 8 369
imp 5869 89
all 5870
imp 5871 89
imp 5872 919
imp 220 5873
all 5874
* 450 127
s 5876
= 169 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 17
= 5 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
= 232 941
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 939 5895
imp 5896 89
imp 5897 955
imp 3821 5898
all 5899
all 5900
imp 5901 89
imp 5890 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 775 5907
imp 5875 5908
imp 655 5909
imp 775 821
imp 220 5911
all 5912
= 5 5488
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5486 5918
imp 5919 89
= 369 1018
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 1016 5925
imp 5926 89
= 112 1018
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 1016 5932
imp 5933 89
imp 5927 5934
imp 933 5935
all 5936
all 5937
imp 5938 89
imp 5920 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 817 5944
imp 5913 5945
imp 813 5946
all 5947
spec 971 1 1195
spec 970 5 5949
spec 5948 112 5950
spec 5910 17 5951
mp 569 5952 1195
mp 5868 5953 1195
= 5677 17
imp 5955 89
all 5956
imp 5957 89
= 113 5676
imp 5959 89
all 5960
imp 5961 89
+ 455 127
= 128 5963
imp 5964 89
all 5965
imp 5966 89
+ 5963 1
= 5968 5
imp 5969 89
all 5970
imp 5971 89
imp 5972 981
imp 5967 5973
= 1653 17
imp 5975 89
all 5976
imp 5977 89
imp 108 1657
imp 5978 5979
all 5980
spec 125 17 1195
spec 5981 5662 5982
spec 5974 5 5983
+ 17 232
= 5985 5662
spec 5960 232 1195
spec 4127 232 4128
mp 5986 5987 5988
intro 5989
mp 5962 5984 5990
mp 5958 5991 1195
mp 117 5954 5992
+ 450 1
* 2792 5
s 5995
= 5994 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 369
= 17 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
= 169 1049
imp 6010 89
all 6011
imp 6012 89
imp 4962 299
imp 6013 6014
all 6015
all 6016
imp 6017 89
imp 6009 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
spec 6024 1 1195
imp 1058 5856
imp 506 6028
all 6029
all 6030
imp 6031 89
imp 5842 6032
imp 6033 89
spec 5822 17 1195
mp 5842 1195 1195
= 393 507
imp 6037 89
all 6038
imp 6039 89
= 232 4859
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 4857 6045
imp 6046 89
= 127 4859
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 4857 6052
imp 6053 89
imp 6047 6054
imp 6040 6055
= 232 1018
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 1016 6061
imp 6062 89
imp 5927 6063
imp 6013 6064
all 6065
spec 6066 5 1195
spec 6056 1 6067
mp 506 6068 1195
* 253 1049
s 6070
= 7 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 5
= 1221 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
imp 6084 6047
imp 6040 6085
imp 4962 5927
imp 6013 6087
all 6088
spec 6089 5 1195
spec 6086 1 6090
mp 506 6091 1195
mp 1058 6092 1195
mp 5849 6069 6093
intro 6094
intro 6095
gen 6096
gen 6097
mp 6031 6036 6098
intro 6099
mp 6034 6035 6100
intro 6101
mp 5824 6027 6102
intro 6103
intro 6104
mp 5860 1195 1195
intro 6106
intro 6107
mp 5862 1195 6108
intro 6109
dne 6110
mp 5860 6105 6111
intro 6112
intro 6036
intro 6114
mp 5862 1195 6115
intro 6116
dne 6117
mp 5842 6113 6118
intro 6119
mp 5863 6120 1195
mp 6026 1195 6121
intro 6122
gen 6123
mp 5865 5993 6124
intro 6125
dne 6126
mp 5827 1195 6127
intro 6128
gen 6129
mp 5711 5802 6130
intro 6131
dne 6132
intro 6133
mp 5667 1195 1195
intro 6135
intro 6136
mp 5669 1195 6137
intro 6138
dne 6139
mp 5667 6134 6140
intro 6141
mp 5661 1195 1195
intro 6143
intro 6144
mp 5669 1195 6145
intro 6146
dne 6147
mp 5661 6142 6148
intro 6149
mp 5670 1195 1195
intro 6151
intro 6152
mp 5672 1195 6153
intro 6154
dne 6155
mp 5670 6150 6156
intro 6157
mp 220 1195 1195
intro 6159
intro 6160
mp 5672 1195 6161
intro 6162
dne 6163
mp 220 6158 6164
intro 6165
mp 5673 6166 1195
mp 5705 1195 6167
intro 6168
gen 6169
mp 5675 5692 6170
intro 6171
dne 6172
gen 6173
gen 6174
gen 6175
gen 6176
mp 1042 5658 6177
intro 6178
= 169 127
imp 6180 89
all 6181
imp 6182 89
imp 1025 5856
imp 6183 6184
all 6185
all 6186
imp 6187 89
all 6188
imp 6189 89
imp 775 6190
all 6191
= 25 17
imp 6193 89
all 6194
imp 6195 89
spec 6191 5 1195
spec 92 5 1195
mp 6196 6197 6198
intro 6199
= 169 230
imp 6201 89
all 6202
imp 6203 89
imp 6204 6184
all 6205
all 6206
imp 6207 89
all 6208
imp 6209 89
imp 695 6210
imp 6191 6211
all 6212
= 2 17
imp 6214 89
all 6215
imp 6216 89
imp 368 997
all 6218
all 6219
imp 6220 89
all 6221
imp 6222 89
imp 6217 6223
ind 6191
= 0 292
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 290 6230
imp 6231 89
imp 4525 6232
imp 368 6233
all 6234
all 6235
spec 6221 0 1195
= 169 17
imp 6238 89
all 6239
imp 6240 89
spec 181 5 1195
= 393 0
imp 6243 89
all 6244
imp 6245 89
imp 97 4838
imp 6246 6247
= 231 17
imp 6249 89
all 6250
imp 6251 89
= 231 5
imp 6253 89
all 6254
imp 6255 89
imp 108 6256
imp 6252 6257
all 6258
spec 125 6 1195
spec 6259 0 6260
spec 6248 5 6261
mp 368 6262 1195
spec 97 5 1195
mp 6217 6263 6264
mp 6241 6242 6265
intro 6266
dne 6267
intro 6268
intro 6269
gen 6270
gen 6271
mp 6236 6237 6272
intro 6273
intro 6274
mp 6224 6225 6275
mp 775 1195 1195
= 169 233
imp 6278 89
all 6279
imp 6280 89
imp 1058 955
imp 6281 6282
all 6283
all 6284
imp 6285 89
all 6286
imp 6287 89
imp 4866 89
all 6289
imp 1025 89
all 6291
imp 6292 89
= 1049 292
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 290 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
all 6303
spec 448 232 1195
spec 6304 127 6305
spec 6293 5 6306
imp 4939 5934
imp 454 6308
all 6309
all 6310
imp 6311 89
all 6312
imp 6313 89
* 230 232
s 6315
= 169 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 17
= 5 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
imp 6063 5934
imp 581 6330
all 6331
all 6332
imp 6333 89
imp 6329 6334
imp 6335 89
imp 6336 89
all 6337
= 59 369
imp 6339 89
all 6340
imp 6341 89
imp 1661 6342
imp 220 6343
all 6344
* 233 369
s 6346
= 169 6347
imp 6348 89
all 6349
imp 6350 89
* 1 6347
+ 6352 17
= 5 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6351 6358
imp 6359 89
= 369 1051
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 1048 6365
imp 6366 89
= 112 1051
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 1048 6372
imp 6373 89
imp 6367 6374
imp 506 6375
all 6376
all 6377
imp 6378 89
imp 6360 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 1661 6384
imp 6345 6385
imp 1363 6386
= 216 369
imp 6388 89
all 6389
imp 6390 89
= 59 455
imp 6392 89
all 6393
imp 6394 89
imp 775 6395
imp 220 6396
all 6397
= 5 5460
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 5459 6403
imp 6404 89
= 455 4932
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 4930 6410
imp 6411 89
= 112 4932
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 4930 6417
imp 6418 89
imp 6412 6419
imp 933 6420
all 6421
all 6422
imp 6423 89
imp 6405 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 5872 6429
imp 6398 6430
imp 6391 6431
all 6432
= 507 941
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 939 6438
imp 6439 89
imp 6440 955
imp 933 6441
all 6442
all 6443
imp 6444 89
imp 929 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 775 6450
imp 922 6451
imp 655 6452
all 6453
all 6454
spec 971 5 1195
spec 6455 112 6456
spec 6433 17 6457
spec 6387 1 6458
mp 813 6459 1195
= 8 455
imp 6461 89
all 6462
imp 6463 89
imp 6464 6342
imp 220 6465
spec 6466 1 1195
mp 220 6467 1195
= 128 369
imp 6469 89
all 6470
imp 6471 89
= 25 232
imp 6473 89
all 6474
imp 6475 89
imp 1657 108
imp 6476 6477
spec 125 1 1195
spec 124 112 6479
spec 6478 232 6480
mp 817 6481 1195
mp 6472 6482 1195
mp 5872 6468 6483
intro 6484
intro 6485
gen 6486
mp 824 6460 6487
= 1917 127
imp 6489 89
all 6490
imp 6491 89
imp 5748 108
imp 5079 6493
spec 124 369 6479
spec 6494 112 6495
* 230 455
s 6497
= 7 6498
imp 6499 89
all 6500
imp 6501 89
* 1 6498
+ 6503 5
= 507 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6502 6509
imp 6510 89
= 8 507
imp 6512 89
all 6513
imp 6514 89
imp 6511 6515
= 8 1049
imp 6517 89
all 6518
imp 6519 89
imp 1058 6520
all 6521
= 8 1221
imp 6523 89
all 6524
imp 6525 89
imp 5448 6526
all 6527
all 6528
spec 976 369 1195
spec 6529 232 6530
spec 6522 17 6531
spec 6516 1 6532
mp 4866 6533 1195
mp 6464 6496 6534
mp 6492 6535 1195
mp 817 6488 6536
imp 4962 6374
imp 3786 6538
all 6539
all 6540
imp 6541 89
all 6542
imp 6543 89
spec 6542 1 1195
= 5 232
imp 6546 89
= 393 455
imp 6548 89
all 6549
imp 6550 89
= 369 5586
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 5585 6556
imp 6557 89
= 127 5586
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 5585 6563
imp 6564 89
imp 6558 6565
imp 6551 6566
= 232 4932
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 4930 6572
imp 6573 89
imp 6412 6574
imp 3821 6575
all 6576
spec 6577 5 1195
spec 6567 1 6578
mp 581 6579 1195
* 253 1221
s 6581
= 7 6582
imp 6583 89
all 6584
imp 6585 89
* 1 6582
+ 6587 5
= 1258 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6586 6593
imp 6594 89
imp 6595 6558
imp 6551 6596
imp 4986 6412
imp 3821 6598
all 6599
spec 6600 5 1195
spec 6597 1 6601
mp 581 6602 1195
mp 4939 6603 1195
mp 6063 6580 6604
intro 6605
= 25 369
imp 6607 89
all 6608
imp 6609 89
spec 5081 232 5082
spec 5088 232 5089
mp 454 6612 1195
mp 6610 6611 6613
mp 6547 6614 1195
mp 581 6606 6615
mp 5934 1195 6616
intro 6617
* 6 507
s 6619
= 169 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 17
= 127 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
subst 4015 5 232 1195 4017
* 450 1049
s 6635
= 7 6636
imp 6637 89
all 6638
imp 6639 89
* 1 6636
+ 6641 5
= 1221 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6640 6647
imp 6648 89
* 2792 507
s 6650
= 7 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 5
= 127 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
= 231 6636
imp 6665 89
all 6666
imp 6667 89
+ 6641 127
= 1221 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
* 2792 1221
s 6677
= 3074 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 232
= 1258 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
= 7 6678
imp 6692 89
all 6693
imp 6694 89
+ 6683 5
= 1258 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6695 6701
imp 6702 89
imp 6703 1662
imp 6691 6704
* 2825 1258
s 6706
= 169 6707
imp 6708 89
all 6709
imp 6710 89
* 1 6707
+ 6712 17
= 1197 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6711 6718
imp 6719 89
= 7 6707
imp 6721 89
all 6722
imp 6723 89
+ 6712 5
= 1197 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
imp 6732 104
imp 6720 6733
all 6734
* 253 1197
s 6736
= 169 6737
imp 6738 89
all 6739
imp 6740 89
* 1 6737
+ 6742 17
= 1250 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
= 7 6737
imp 6751 89
all 6752
imp 6753 89
+ 6742 5
= 1250 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 104
imp 6750 6763
all 6764
all 6765
= 1481 321
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 319 6771
imp 6772 89
= 1481 333
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 332 6778
imp 6779 89
imp 6780 104
imp 6773 6781
all 6782
all 6783
all 6784
spec 346 1049 1195
spec 6785 507 6786
spec 6766 232 6787
spec 6735 112 6788
spec 6705 1 6789
mp 6676 6790 1195
mp 6649 6791 1195
subst 6664 112 1 6792 1195
intro 6793
* 6 1221
s 6795
= 169 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 17
= 1258 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
= 1 369
refl 232
law 6811
subst 6810 232 5 6634 6812
subst 6809 5 232 6813 1195
mp 6649 6794 6814
subst 6633 232 5 6634 6815
mp 5934 1195 6816
intro 6817
mp 6547 6618 6818
intro 6819
dne 6820
intro 6821
intro 6822
gen 6823
gen 6824
mp 6311 6545 6825
intro 6826
intro 6827
mp 6333 1195 1195
intro 6829
intro 6830
mp 6335 1195 6831
intro 6832
dne 6833
mp 6333 6828 6834
intro 6835
mp 6329 1195 1195
intro 6837
intro 6838
mp 6335 1195 6839
intro 6840
dne 6841
mp 6329 6836 6842
intro 6843
mp 6336 6844 1195
mp 6544 1195 6845
intro 6846
gen 6847
mp 6338 6537 6848
intro 6849
dne 6850
mp 6314 1195 6851
intro 6852
gen 6853
mp 6290 6307 6854
intro 6855
dne 6856
mp 6288 1195 6857
intro 6858
gen 6859
mp 6189 6277 6860
intro 6861
dne 6862
intro 6863
= 25 168
imp 6865 89
all 6866
imp 6867 89
imp 186 108
imp 6868 6869
spec 124 193 6479
spec 6870 17 6871
spec 102 1 1195
mp 102 6872 6873
mp 695 6874 1195
mp 775 6864 6875
intro 6876
intro 6877
gen 6878
mp 6213 6276 6879
mp 6192 6200 6880
intro 6881
intro 6882
intro 6883
gen 6884
gen 6885
gen 6886
gen 6887
mp 1010 6179 6888
intro 6889
mp 296 1195 1195
intro 6891
intro 6892
mp 298 1195 6893
intro 6894
dne 6895
+ 5 291
= 6897 127
spec 6474 291 1195
* 5 315
+ 17 6900
= 6901 1
= 1 232
refl 127
law 6904
subst 6903 127 292 1195 6905
= 25 42
spec 15 5 1195
spec 6907 291 6908
subst 6902 292 127 6906 6909
mp 6898 6899 6910
intro 6911
mp 6476 1195 6912
intro 6913
gen 6914
mp 295 6896 6915
intro 6916
dne 6917
intro 6918
gen 6919
gen 6920
gen 6921
gen 6922
mp 977 6890 6923
intro 6924
* 6 232
s 6926
* 6927 1
* 6316 17
s 6929
= 6928 6930
imp 6931 89
all 6932
imp 6933 89
imp 659 6934
all 6935
imp 6936 89
all 6937
imp 204 821
imp 220 6939
all 6940
s 1748
* 6942 1
* 4853 17
s 6944
= 6943 6945
imp 6946 89
all 6947
imp 6948 89
imp 695 6949
all 6950
imp 6951 89
all 6952
imp 6953 89
imp 6941 6954
imp 813 6955
spec 881 17 1195
spec 6956 5 6957
mp 655 6958 1195
mp 922 6959 1195
= 393 6316
imp 6961 89
all 6962
imp 6963 89
+ 6321 112
= 5 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6964 6970
imp 6971 89
imp 1025 5934
imp 581 6973
all 6974
all 6975
imp 6976 89
imp 6972 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
* 315 5
s 6983
* 314 232
+ 6985 17
* 6984 6986
+ 232 6987
= 6988 321
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 319 6993
imp 6994 89
* 6347 112
s 6996
* 6346 455
+ 6998 127
* 6997 6999
+ 455 7000
= 7001 941
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 939 7006
imp 7007 89
imp 948 7008
imp 933 7009
all 7010
all 7011
imp 7012 89
imp 6995 7013
imp 7014 89
s 300
* 285 127
+ 7017 5
* 7016 7018
+ 127 7019
spec 6980 7020 1195
= 25 314
imp 7022 89
all 7023
imp 7024 89
imp 121 5087
spec 175 5 1195
spec 7026 285 7027
= 128 314
imp 7029 89
all 7030
imp 7031 89
= 25 127
imp 7033 89
all 7034
imp 7035 89
= 113 232
imp 7037 89
all 7038
imp 7039 89
imp 1657 121
imp 7040 7041
= 128 17
imp 7043 89
all 7044
imp 7045 89
imp 108 981
imp 7046 7047
all 7048
spec 125 5 1195
spec 7049 112 7050
spec 7042 285 7051
mp 7036 7052 1195
+ 4732 1
= 7054 314
imp 7055 89
all 7056
imp 7057 89
= 128 4732
imp 7059 89
all 7060
imp 7061 89
= 1653 1841
imp 7063 89
all 7064
imp 7065 89
+ 1841 1
= 7067 5
imp 7068 89
all 7069
imp 7070 89
imp 7071 1657
imp 7066 7072
imp 108 5718
imp 1696 7074
all 7075
spec 125 112 1195
spec 7076 4709 7077
spec 7073 285 7078
= 112 4709
imp 1662 1657
spec 110 112 1195
spec 7081 4709 7082
= 1 4732
spec 56 112 1195
refl 4709
law 7086
subst 7084 4709 112 7085 7087
mp 7080 7083 7088
mp 7062 7079 7089
= 128 127
imp 7091 89
all 7092
imp 7093 89
= 216 253
imp 7095 89
all 7096
imp 7097 89
= 216 230
imp 7099 89
all 7100
imp 7101 89
= 7067 238
imp 7103 89
all 7104
imp 7105 89
imp 1657 7106
imp 7102 7107
= 216 233
imp 7109 89
all 7110
imp 7111 89
= 1565 527
imp 7113 89
all 7114
imp 7115 89
imp 108 7116
imp 7112 7117
all 7118
= 1565 148
imp 7120 89
all 7121
imp 7122 89
imp 108 7123
imp 655 7124
all 7125
all 7126
spec 157 51 1195
spec 7127 168 7128
spec 7119 112 7129
spec 7108 112 7130
spec 425 17 1195
mp 7098 7131 7132
spec 92 112 1195
mp 7094 7133 7134
mp 7058 7090 7135
mp 7032 7053 7136
mp 7025 7028 7137
mp 319 1195 7138
* 1 7018
+ 7140 127
* 7141 286
+ 7142 5
= 7020 7143
spec 6990 7141 1195
s 896
* 7146 6986
+ 232 7147
* 1 6986
+ 7149 232
* 7150 315
+ 7151 17
= 7148 7152
* 6316 1
s 7154
* 6315 369
+ 7156 5
* 7155 7157
+ 369 7158
* 1 7157
+ 7160 369
* 7161 6316
+ 7162 5
= 7159 7163
all 7164
* 6347 1
s 7166
* 6346 17
+ 7168 5
* 7167 7169
+ 17 7170
* 1 7169
+ 7172 17
* 7173 6347
+ 7174 5
= 7171 7175
all 7176
all 7177
spec 894 285 1195
spec 7178 127 7179
spec 7165 5 7180
spec 7153 1 7181
mp 7144 7145 7182
intro 7183
mp 6992 7139 7184
intro 7185
mp 6995 1195 7186
* 935 1
= 7188 7000
imp 7189 89
all 7190
imp 7191 89
* 5423 1
= 7193 5
imp 7194 89
all 7195
imp 7196 89
+ 507 5
= 7198 5460
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 5459 7203
imp 7204 89
imp 7197 7205
imp 5467 7206
+ 7156 112
* 6930 7208
= 169 5469
imp 7210 89
all 7211
imp 7212 89
+ 5474 17
= 1049 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
* 5469 1
= 7222 5
imp 7223 89
all 7224
imp 7225 89
+ 1049 5
= 7227 7214
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7213 7232
imp 7233 89
imp 7226 7234
imp 7221 7235
all 7236
= 169 6071
imp 7238 89
all 7239
imp 7240 89
+ 6076 17
= 1221 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7241 7247
imp 7248 89
* 6071 1
= 7250 5
imp 7251 89
all 7252
imp 7253 89
+ 1221 5
= 7255 7242
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
imp 7241 7260
imp 7261 89
imp 7254 7262
imp 7249 7263
all 7264
all 7265
= 1258 321
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 319 7271
imp 7272 89
+ 1258 5
= 7274 321
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 319 7279
imp 7280 89
imp 900 7281
imp 7273 7282
all 7283
all 7284
all 7285
spec 914 369 1195
spec 7286 232 7287
spec 7266 5 7288
spec 7237 1 7289
spec 7207 7209 7290
mp 948 7291 1195
= 7188 6997
imp 7293 89
all 7294
imp 7295 89
* 450 455
s 7297
* 7298 127
s 7299
= 7193 7300
imp 7301 89
all 7302
imp 7303 89
* 7300 5
= 7193 7305
imp 7306 89
all 7307
imp 7308 89
imp 7304 7309
= 7222 17
imp 7311 89
all 7312
imp 7313 89
= 7222 69
imp 7315 89
all 7316
imp 7317 89
imp 7314 7318
all 7319
spec 760 6927 1195
spec 7320 6930 7321
spec 7310 7208 7322
* 6 455
s 7324
* 7325 1
= 7326 7300
imp 7327 89
all 7328
imp 7329 89
imp 1367 7330
spec 7331 5 1195
mp 933 7332 1195
mp 7296 7323 7333
mp 7192 7292 7334
intro 7335
intro 7336
gen 7337
gen 7338
mp 7012 7187 7339
intro 7340
mp 7015 7021 7341
intro 7342
mp 6982 1195 7343
intro 7344
gen 7345
mp 6938 6960 7346
intro 7347
dne 7348
intro 7349
intro 7350
intro 7351
gen 7352
gen 7353
gen 7354
gen 7355
mp 972 6925 7356
intro 7357
mp 319 1195 1195
intro 7359
intro 7360
mp 327 1195 7361
intro 7362
dne 7363
mp 319 1195 7364
mp 325 1195 1195
intro 7366
intro 7367
mp 327 1195 7368
intro 7369
dne 7370
+ 369 17
= 7372 6965
imp 7373 89
all 7374
imp 7375 89
= 7154 17
imp 7377 89
all 7378
+ 455 112
+ 6352 127
= 7380 7381
imp 7382 89
all 7383
imp 7384 89
* 8 6316
+ 7386 112
= 7372 7387
spec 7383 8 1195
* 18 6347
+ 7390 127
= 4126 7391
* 5 6316
+ 7393 112
= 1 455
refl 369
law 7396
subst 7395 369 7394 1195 7397
* 17 6347
+ 7399 127
+ 7400 1
= 7401 7391
* 6347 5
= 1 7403
refl 7154
law 7405
subst 7404 7154 17 1195 7406
subst 1463 17 7154 7407 1465
+ 7400 7403
= 7409 1
* 127 232
* 1 7411
* 5 7411
* 5 232
+ 7414 112
+ 7413 7415
+ 5 7416
+ 1740 7417
+ 7412 7418
+ 1 7419
= 1 7391
= 7391 1
+ 7413 7414
+ 5 7423
+ 1740 7424
+ 7412 7425
+ 1 7426
+ 7427 112
* 232 369
* 5 7429
* 17 7429
+ 7431 2513
+ 17 7432
+ 370 7433
+ 7430 7434
+ 5 7435
+ 7436 127
= 7437 1
+ 7426 112
+ 1 7439
+ 7435 127
+ 5 7441
= 7442 8
= 7441 1
+ 7425 112
+ 7412 7445
+ 7434 127
+ 7430 7447
+ 7430 1
= 7448 7449
= 7447 1
+ 7424 112
+ 1740 7452
+ 7433 127
+ 370 7454
= 7455 1765
= 7454 1
+ 7423 112
+ 5 7458
+ 7432 127
+ 17 7460
= 7461 25
+ 7432 1
+ 2513 1
+ 7431 7464
= 7463 7465
* 369 455
* 112 7467
+ 7468 5
+ 7469 1
+ 7468 8
= 7470 7471
all 7472
spec 23 7413 1195
spec 7473 7414 7474
spec 7466 112 7475
refl 7459
law 7477
subst 7462 7458 7416 7476 7478
+ 7433 1
+ 17 7463
= 7480 7481
+ 112 8
= 159 7483
all 7484
spec 23 5 1195
spec 7485 7423 7486
spec 7482 112 7487
subst 7457 7459 7417 7479 7488
refl 7453
law 7490
subst 7456 7452 7417 7489 7491
+ 7434 1
+ 370 7480
= 7493 7494
spec 1790 7424 1791
spec 7495 112 7496
subst 7451 7453 7418 7492 7497
refl 7446
law 7499
subst 7450 7445 7418 7498 7500
+ 7435 1
+ 7430 7493
= 7502 7503
* 17 7467
+ 7505 5
+ 7506 1
+ 7505 8
= 7507 7508
all 7509
spec 23 7412 1195
spec 7510 7425 7511
spec 7504 112 7512
subst 7444 7446 7419 7501 7513
refl 7440
law 7515
subst 7443 7439 7419 7514 7516
+ 7436 1
+ 5 7502
= 7518 7519
spec 23 1 1195
spec 22 7426 7521
spec 7520 112 7522
subst 7438 7440 7420 7517 7523
+ 1 127
= 7391 7525
= 7390 1
+ 7411 232
+ 51 7528
* 13 7529
+ 5 17
+ 7429 369
+ 51 7532
* 7531 7533
= 7534 1
+ 7412 1740
+ 1 7536
+ 7537 7424
+ 7430 370
+ 5 7539
+ 7540 7433
= 7541 1
+ 7536 7424
+ 1 7543
+ 7539 7433
+ 5 7545
= 7546 8
+ 7539 1
+ 7430 1765
= 7548 7549
spec 7510 1740 7511
spec 7550 7424 7551
refl 7544
law 7553
subst 7547 7543 7426 7552 7554
+ 7540 1
+ 5 7548
= 7556 7557
spec 22 7536 7521
spec 7558 7424 7559
subst 7542 7544 7427 7555 7560
* 1 7529
* 5 7529
+ 7562 7563
* 5 7533
* 17 7533
+ 7565 7566
= 7567 1
+ 7537 7563
+ 7540 7566
= 7570 7556
= 7566 1
* 5 51
* 5 7528
+ 7573 7574
* 17 51
* 17 7532
+ 7576 7577
= 7578 1
+ 5 7574
+ 17 7577
= 7581 25
+ 7429 1
* 17 7583
+ 7431 70
= 7584 7585
* 112 8
+ 148 749
= 7587 7588
all 7589
spec 74 5 1195
spec 7590 7411 7591
spec 7586 232 7592
refl 7580
law 7594
subst 7582 7574 7423 7593 7595
+ 1 7577
= 7578 7597
refl 7575
law 7599
subst 7598 7573 5 3702 7600
subst 7579 7580 7424 7596 7601
* 17 216
+ 7576 70
= 7603 7604
spec 7590 51 7591
spec 7605 7528 7606
subst 7572 7575 7424 7602 7607
refl 7569
law 7609
subst 7571 7563 7424 7608 7610
+ 1 7566
= 7567 7612
= 7565 1
* 1 7528
+ 52 7615
* 5 7532
+ 7573 7617
= 7618 1
+ 1 7615
+ 5 7617
= 7621 8
* 5 7583
+ 7430 59
= 7623 7624
spec 74 1 1195
spec 73 7411 7626
spec 7625 232 7627
refl 7620
law 7629
subst 7622 7615 7536 7628 7630
+ 1 7617
= 7618 7632
spec 53 1 1195
refl 7616
law 7635
subst 7633 52 1 7634 7636
subst 7619 7620 7537 7631 7637
* 5 216
+ 7573 59
= 7639 7640
spec 73 51 7626
spec 7641 7528 7642
subst 7614 7616 7537 7638 7643
refl 7564
law 7645
subst 7613 7562 7537 7644 7646
subst 7568 7569 7538 7611 7647
* 7531 1
+ 59 70
= 7649 7650
spec 80 1 1195
spec 79 5 7652
spec 7651 7529 7653
subst 7535 7564 7538 7648 7654
subst 7535 7538 7427 7561 7655
* 13 6316
* 7531 6347
= 7658 7649
= 6347 1
+ 7528 51
+ 7532 51
= 7662 1
+ 51 232
+ 7411 7664
+ 7429 216
+ 51 7583
= 7666 7667
+ 7467 8
+ 7467 1
+ 5 7670
= 7669 7671
all 7672
spec 34 7411 1195
spec 7673 51 7674
spec 7668 232 7675
+ 7411 4169
+ 369 51
+ 7429 7678
= 7679 7583
spec 1809 51 1810
refl 7677
law 7682
subst 7680 4169 7664 7681 7683
+ 7532 1
+ 7429 1692
= 7685 7686
+ 7467 5
+ 7688 1
= 7689 7669
all 7690
spec 23 7411 1195
spec 7691 232 7692
spec 7687 51 7693
subst 7663 7677 7665 7684 7694
subst 7663 7665 7529 7676 7695
s 7528
= 1 7662
+ 7528 0
s 7699
+ 7532 0
s 7701
= 7702 193
add0 7528
law 7704
refl 7700
law 7706
subst 7703 7699 7528 7705 7707
addS 7528 0
law 7709
subst 7663 7700 7697 7708 7710
refl 7661
law 7712
subst 7698 7661 7697 7711 7713
= 6347 193
= 6346 1
* 4155 232
* 7664 369
= 7718 1
+ 232 7411
spec 1809 7411 1810
+ 1841 7411
+ 1843 7429
+ 1 7429
= 7723 7724
refl 7722
law 7726
subst 7725 1841 232 1847 7727
* 7664 1
+ 55 1982
= 7729 7730
spec 1854 127 1855
spec 7731 232 7732
subst 7719 7722 7720 7728 7733
subst 7719 7720 7528 7721 7734
= 6346 1734
= 233 1
= 1 4169
= 4169 1
+ 127 0
s 7740
= 3610 193
add0 127
law 7743
refl 7741
law 7745
subst 7742 7740 127 7744 7746
addS 127 0
law 7748
subst 7739 7741 230 7747 7749
refl 4167
law 7751
subst 7738 4167 230 7750 7752
subst 7737 4167 4155 4172 7753
refl 6315
law 7755
subst 7736 230 4155 7754 7756
subst 7716 7717 7528 7735 7757
refl 6316
law 7759
subst 7715 6315 7528 7758 7760
subst 7660 7697 7661 7714 7761
subst 7660 7661 7529 7696 7762
refl 7657
law 7764
subst 7659 6316 7529 7763 7765
= 7390 6352
spec 6907 1 6908
refl 7386
law 7769
subst 7767 8 13 7768 7770
subst 7527 7657 7530 7766 7771
subst 7527 7530 7427 7656 7772
refl 7387
law 7774
subst 7526 7386 7427 7773 7775
subst 7422 7428 7420 7524 7776
subst 7421 7387 7420 7777 7775
+ 7417 7537
+ 2513 127
+ 7431 7780
+ 17 7781
+ 7782 7540
= 7783 1
+ 1740 7416
+ 7412 7785
+ 1 7786
+ 5 7787
+ 370 7781
+ 7430 7789
+ 5 7790
+ 17 7791
= 7792 1
+ 5 7786
+ 1 7794
+ 17 7790
+ 5 7796
= 7797 8
= 7796 1
+ 5 7785
+ 7412 7800
+ 17 7789
+ 7430 7802
= 7803 7449
+ 17 1765
+ 370 25
= 7805 7806
+ 5 113
= 7483 7808
all 7809
spec 34 5 1195
spec 7810 1740 7811
spec 7807 7416 7812
refl 7801
law 7814
subst 7804 7800 7418 7813 7815
+ 17 7449
+ 7430 25
= 7817 7818
spec 7810 7412 7811
spec 7819 7785 7820
subst 7799 7801 7419 7816 7821
refl 7795
law 7823
subst 7798 7794 7419 7822 7824
spec 7810 1 7811
spec 32 7786 7826
subst 7793 7795 7420 7825 7827
+ 7416 7537
+ 5 7829
+ 7781 7540
+ 17 7831
= 7832 25
= 7831 1
+ 1740 7415
+ 7412 7835
+ 1 7836
+ 7413 7837
+ 370 7780
+ 7430 7839
+ 5 7840
+ 7431 7841
= 7842 1
+ 7413 7836
+ 1 7844
+ 7431 7840
+ 5 7846
= 7847 8
= 7846 1
+ 7413 7835
+ 7412 7850
+ 7431 7839
+ 7430 7852
= 7853 7449
+ 7431 1765
+ 7431 1
+ 370 7856
= 7855 7857
+ 7468 1
+ 5 7859
= 7471 7860
all 7861
spec 34 7413 1195
spec 7862 1740 7863
spec 7858 7415 7864
refl 7851
law 7866
subst 7854 7850 7785 7865 7867
+ 7431 7449
+ 7430 7856
= 7869 7870
spec 7862 7412 7863
spec 7871 7835 7872
subst 7849 7851 7786 7868 7873
refl 7845
law 7875
subst 7848 7844 7786 7874 7876
+ 7431 8
+ 5 7856
= 7878 7879
spec 7862 1 7863
spec 7880 7836 7881
subst 7843 7845 7787 7877 7882
+ 7415 7537
+ 7413 7884
+ 7780 7540
+ 7431 7886
= 7887 7856
= 7886 1
+ 1740 112
+ 7412 7890
+ 1 7891
+ 7414 7892
+ 370 127
+ 7430 7894
+ 5 7895
+ 2513 7896
= 7897 1
+ 7414 7891
+ 1 7899
+ 2513 7895
+ 5 7901
= 7902 8
= 7901 1
+ 7414 7890
+ 7412 7905
+ 2513 7894
+ 7430 7907
= 7908 7449
+ 2513 1765
+ 370 7464
= 7910 7911
+ 2515 8
+ 2515 1
+ 5 7914
= 7913 7915
all 7916
spec 34 7414 1195
spec 7917 1740 7918
spec 7912 112 7919
refl 7906
law 7921
subst 7909 7905 7835 7920 7922
+ 2513 7449
+ 7430 7464
= 7924 7925
spec 7917 7412 7918
spec 7926 7890 7927
subst 7904 7906 7836 7923 7928
refl 7900
law 7930
subst 7903 7899 7836 7929 7931
+ 2513 8
+ 5 7464
= 7933 7934
spec 7917 1 7918
spec 7935 7891 7936
subst 7898 7900 7837 7932 7937
+ 112 7537
+ 7414 7939
+ 127 7540
+ 2513 7941
= 7942 7464
= 7941 1
+ 112 7536
+ 1 7945
+ 127 7539
+ 5 7947
= 7948 8
= 7947 1
+ 112 1740
+ 7412 7951
+ 127 370
+ 7430 7953
= 7954 7449
= 128 7525
spec 15 112 1195
spec 7956 1740 7957
refl 7952
law 7959
subst 7955 7951 7890 7958 7960
+ 127 7449
+ 7430 128
= 7962 7963
+ 232 8
+ 5 1653
= 7965 7966
all 7967
spec 34 112 1195
spec 7968 7412 7969
spec 7964 1740 7970
subst 7950 7952 7891 7961 7971
refl 7946
law 7973
subst 7949 7945 7891 7972 7974
spec 7968 1 7969
spec 4162 7536 7976
subst 7944 7946 7892 7975 7977
refl 7940
law 7979
subst 7943 7939 7892 7978 7980
+ 7780 1
+ 2513 128
= 7982 7983
+ 2515 5
+ 7985 1
= 7986 7913
all 7987
spec 23 7414 1195
spec 7988 112 7989
spec 7984 7537 7990
subst 7889 7940 7893 7981 7991
subst 7889 7893 7837 7938 7992
refl 7885
law 7994
subst 7888 7884 7837 7993 7995
+ 7781 1
+ 7431 7982
= 7997 7998
spec 7473 7415 7474
spec 7999 7537 8000
subst 7834 7885 7838 7996 8001
subst 7834 7838 7787 7883 8002
refl 7830
law 8004
subst 7833 7829 7787 8003 8005
+ 7782 1
+ 17 7997
= 8007 8008
spec 7485 7416 7486
spec 8009 7537 8010
subst 7784 7830 7788 8006 8011
subst 7784 7788 7420 7828 8012
+ 7417 7154
+ 7782 7403
= 8015 8007
= 7403 1
* 7529 1
* 7533 5
= 8019 1
* 7528 1
+ 55 8021
* 7532 5
+ 350 8023
= 8024 1
+ 1 8021
+ 5 8023
= 8027 8
= 8023 1
* 7411 1
+ 8030 1982
* 7429 5
+ 8032 1985
= 8033 1
+ 7412 1982
+ 7430 1985
= 8036 7449
refl 8035
law 8038
subst 8037 1982 1740 1994 8039
= 8033 1998
= 8032 1
* 127 1740
* 232 370
= 8044 1
* 4034 232
* 7414 1
* 5 1982
= 8047 8048
spec 85 127 4030
spec 8049 232 8050
* 4013 232
* 1382 369
= 8053 1734
= 1982 1740
spec 66 127 1195
spec 8055 1 8056
refl 8052
law 8058
subst 8054 4013 4034 8057 8059
= 1 8053
* 1985 1
* 369 59
= 8062 8063
all 8064
spec 86 127 1195
spec 8065 1 8066
spec 4044 232 8067
subst 8061 8052 8043 8068 8059
subst 8045 8052 8046 8060 8069
subst 8045 8046 7412 8051 8070
* 127 1982
* 232 1985
= 8073 1982
refl 8072
law 8075
subst 8074 1982 1740 1994 8076
* 7429 1
* 232 1991
= 8078 8079
spec 8065 232 8066
spec 8080 1 8081
subst 8042 8072 8043 8077 8082
subst 8042 8043 7412 8071 8083
refl 8031
law 8085
subst 8041 8030 7412 8084 8086
subst 8034 8035 7536 8040 8087
* 7532 1
+ 8078 1991
= 8089 8090
* 7688 1
* 7467 1
+ 8093 59
= 8092 8094
all 8095
spec 80 7411 1195
spec 8096 232 8097
spec 8091 1 8098
subst 8029 8031 7536 8088 8099
refl 8026
law 8101
subst 8028 8021 7536 8100 8102
+ 1 8023
= 8024 8104
refl 8022
law 8106
subst 8105 55 1 1632 8107
subst 8025 8026 7537 8103 8108
* 7533 1
+ 55 8089
= 8110 8111
spec 1854 7528 1855
spec 8112 1 8113
subst 8020 8022 7537 8109 8114
= 7403 64
subst 8116 6316 7529 7763 7406
subst 8017 8018 7537 8115 8117
refl 8014
law 8119
subst 8016 7154 7537 8118 8120
+ 1 7403
= 7409 8122
= 7400 1
= 7400 7525
= 7399 1
= 7399 70
refl 7393
law 8128
subst 8127 6316 7529 7763 8129
subst 8126 7563 7424 7608 8130
refl 7394
law 8132
subst 8125 7393 7424 8131 8133
subst 8124 7452 7417 7489 8134
+ 7394 7154
refl 8136
law 8137
subst 8123 7394 7417 8135 8138
subst 7410 8014 7779 8121 8139
subst 7410 7779 7420 8013 8140
subst 7410 7420 7387 7778 8141
subst 7402 7154 17 7408 8142
subst 7392 7394 369 7398 8143
mp 7388 7389 8144
intro 8145
mp 7385 1195 8146
intro 8147
gen 8148
mp 7379 1195 8149
intro 8150
dne 8151
mp 7376 1195 8152
intro 8153
gen 8154
mp 324 7371 8155
intro 8156
dne 8157
mp 905 7365 8158
intro 8159
intro 8160
intro 8161
gen 8162
gen 8163
gen 8164
gen 8165
gen 8166
mp 915 7358 8167
intro 8168
* 585 621
+ 112 8170
= 8171 1
* 5 112
* 1 8173
* 17 112
* 1 8175
* 112 112
* 17 8177
* 1 8178
+ 17 8175
+ 5 8180
+ 8179 8181
+ 8176 8182
+ 8174 8183
+ 64 8184
* 5 621
+ 8186 112
* 8187 230
+ 8188 17
= 1 8189
= 8189 1
+ 8179 8180
+ 8176 8192
+ 8174 8193
+ 64 8194
+ 8195 5
* 5 17
* 5 4571
* 112 127
* 5 8199
* 127 127
* 112 8201
* 5 8202
+ 112 8199
+ 8203 8204
+ 8200 8205
+ 8198 8206
+ 8197 8207
+ 8208 17
= 8209 1
+ 8194 5
+ 64 8211
+ 8207 17
+ 8197 8213
+ 8197 1
= 8214 8215
= 8213 1
+ 8193 5
+ 8174 8218
+ 8206 17
+ 8198 8220
+ 8198 1
= 8221 8222
= 8220 1
+ 8192 5
+ 8176 8225
+ 8205 17
+ 8200 8227
+ 8200 1
= 8228 8229
= 8227 1
+ 8180 5
+ 8179 8232
+ 8204 17
+ 8203 8234
+ 8203 1
= 8235 8236
= 8234 1
+ 5 8175
+ 17 8239
+ 112 25
+ 17 113
= 8241 8242
spec 4163 5 4164
spec 8243 8175 8244
+ 8175 5
+ 17 8246
+ 8199 17
+ 112 8248
= 8249 113
+ 8199 1
+ 1 8199
= 8251 8252
spec 15 8175 1195
spec 8253 5 8254
refl 8247
law 8256
subst 8250 8246 8239 8255 8257
+ 8204 1
+ 112 8251
= 8259 8260
spec 4182 8175 4183
spec 8261 5 8262
subst 8238 8247 8240 8258 8263
subst 8238 8240 8181 8245 8264
refl 8233
law 8266
subst 8237 8232 8181 8265 8267
+ 8205 1
+ 8203 8259
= 8269 8270
* 232 232
* 127 8272
* 17 8273
+ 8274 5
+ 8275 1
+ 8274 8
= 8276 8277
all 8278
spec 23 8179 1195
spec 8279 8180 8280
spec 8271 5 8281
subst 8231 8233 8182 8268 8282
refl 8226
law 8284
subst 8230 8225 8182 8283 8285
+ 8206 1
+ 8200 8269
= 8287 8288
* 17 7411
+ 8290 5
+ 8291 1
+ 8290 8
= 8292 8293
all 8294
spec 23 8176 1195
spec 8295 8192 8296
spec 8289 5 8297
subst 8224 8226 8183 8286 8298
refl 8219
law 8300
subst 8223 8218 8183 8299 8301
+ 8207 1
+ 8198 8287
= 8303 8304
* 17 1084
+ 8306 5
+ 8307 1
+ 8306 8
= 8308 8309
all 8310
spec 23 8174 1195
spec 8311 8193 8312
spec 8305 5 8313
subst 8217 8219 8184 8302 8314
refl 8212
law 8316
subst 8216 8211 8184 8315 8317
+ 8208 1
+ 8197 8303
= 8319 8320
+ 8246 1
+ 8175 8
= 8322 8323
all 8324
spec 23 64 1195
spec 8325 8194 8326
spec 8321 5 8327
subst 8210 8212 8185 8318 8328
= 8189 42
= 8188 1
+ 8176 17
+ 64 8332
* 8333 4099
+ 8200 112
+ 8197 8335
* 8336 4155
= 8337 1
+ 64 8174
+ 8339 8193
+ 8197 8198
+ 8341 1
+ 8197 8222
= 8342 8343
spec 8325 8174 8326
spec 8344 8193 8345
* 64 4099
* 8332 4099
+ 8347 8348
* 8197 4155
* 8335 4155
+ 8350 8351
= 8352 1
+ 8339 8348
+ 8341 8351
= 8355 8342
= 8351 1
+ 8176 8179
+ 8358 8180
+ 8200 8203
+ 8360 1
+ 8200 8236
= 8361 8362
spec 8295 8179 8296
spec 8363 8180 8364
* 8176 4099
* 17 4099
+ 8366 8367
* 8200 4155
* 112 4155
+ 8369 8370
= 8371 1
+ 8358 8367
+ 8360 8370
= 8374 8361
= 8370 1
+ 7576 8175
* 112 51
+ 8378 8199
= 8379 8252
spec 53 17 1195
refl 8377
law 8382
subst 8380 7576 17 8381 8383
* 112 216
+ 8378 749
= 8385 8386
* 127 8
+ 630 4013
= 8388 8389
all 8390
spec 74 17 1195
spec 8391 51 8392
spec 8387 112 8393
subst 8376 8377 8180 8384 8394
refl 8373
law 8396
subst 8375 8367 8180 8395 8397
+ 1 8370
= 8371 8399
= 8369 1
* 8176 51
* 8176 112
+ 8402 8403
* 8200 51
* 8200 127
+ 8405 8406
= 8407 1
+ 8176 8403
+ 8200 8406
= 8410 8229
= 8406 1
* 8175 112
* 1 8413
* 8199 127
* 5 8415
= 8416 59
* 8199 1
* 112 4013
= 8418 8419
spec 2522 112 2523
spec 8420 112 8421
refl 8414
law 8423
subst 8417 8413 8178 8422 8424
* 8200 1
* 5 8418
= 8426 8427
spec 85 8175 4030
spec 8428 112 8429
subst 8412 8414 8179 8425 8430
refl 8409
law 8432
subst 8411 8403 8179 8431 8433
+ 1 8406
= 8407 8435
spec 53 8176 1195
refl 8404
law 8438
subst 8436 8402 8176 8437 8439
subst 8408 8409 8358 8434 8440
* 8200 216
+ 8405 8426
= 8442 8443
* 8290 8
* 8290 5
* 8290 1
+ 8446 8447
= 8445 8448
all 8449
spec 74 8176 1195
spec 8450 51 8451
spec 8444 112 8452
subst 8401 8404 8358 8441 8453
refl 8368
law 8455
subst 8400 8366 8358 8454 8456
subst 8372 8373 8359 8398 8457
* 8335 1
+ 8426 749
= 8459 8460
* 8291 1
+ 8447 59
= 8462 8463
all 8464
spec 80 8176 1195
spec 8465 17 8466
spec 8461 4099 8467
subst 8357 8368 8359 8458 8468
subst 8357 8359 8193 8365 8469
refl 8354
law 8471
subst 8356 8348 8193 8470 8472
+ 1 8351
= 8352 8474
= 8350 1
* 64 51
* 64 112
+ 8477 8478
* 8197 51
* 8197 127
+ 8480 8481
= 8482 1
+ 64 8478
+ 8197 8481
= 8485 8215
* 8197 1
* 5 70
= 8487 8488
spec 85 5 4030
spec 8489 112 8490
refl 8484
law 8492
subst 8486 8478 8174 8491 8493
+ 1 8481
= 8482 8495
spec 53 64 1195
refl 8479
law 8498
subst 8496 8477 64 8497 8499
subst 8483 8484 8339 8494 8500
* 8197 216
+ 8480 8487
= 8502 8503
* 8175 8
* 8175 5
* 8175 1
+ 8506 8507
= 8505 8508
all 8509
spec 74 64 1195
spec 8510 51 8511
spec 8504 112 8512
subst 8476 8479 8339 8501 8513
refl 8349
law 8515
subst 8475 8347 8339 8514 8516
subst 8353 8354 8340 8473 8517
* 8336 1
+ 8487 8459
= 8519 8520
* 8246 1
+ 8507 59
= 8522 8523
all 8524
spec 80 64 1195
spec 8525 8332 8526
spec 8521 4099 8527
subst 8338 8349 8340 8518 8528
subst 8338 8340 8195 8346 8529
* 8333 253
* 8336 230
= 8532 8519
= 230 1
spec 7956 51 7957
= 1 4167
= 4167 1
= 7741 193
add0 112
law 8539
refl 4134
law 8541
subst 8538 3735 112 8540 8542
addS 112 0
law 8544
subst 8537 4134 253 8543 8545
refl 4130
law 8547
subst 8536 4130 253 8546 8548
subst 8534 4130 4099 8535 8549
refl 8531
law 8551
subst 8533 253 4099 8550 8552
* 1 230
= 8188 8554
= 8187 1
+ 64 8176
+ 8557 17
+ 8197 8200
+ 8559 1
+ 8197 8229
= 8560 8561
spec 8325 8176 8326
spec 8562 17 8563
= 8187 4126
= 8186 1
* 1 8239
* 5 25
+ 8197 59
= 8568 8569
spec 73 5 7626
spec 8570 8175 8571
= 8186 59
= 621 1
= 621 42
spec 4035 17 4036
refl 884
law 8577
subst 8575 660 8175 8576 8578
subst 8574 8246 8239 8255 8579
refl 887
law 8581
subst 8573 884 8239 8580 8582
subst 8566 8567 8557 8572 8583
refl 888
law 8585
subst 8565 887 8557 8584 8586
subst 8556 8558 8333 8564 8587
refl 889
law 8589
subst 8555 888 8333 8588 8590
subst 8331 8531 8334 8553 8591
subst 8331 8334 8195 8530 8592
refl 890
law 8594
subst 8330 889 8195 8593 8595
subst 8191 8196 8185 8329 8596
subst 8190 890 8185 8597 8595
+ 8179 8239
+ 8176 8599
+ 8174 8600
+ 64 8601
+ 17 8602
+ 17 8199
+ 8203 8604
+ 8200 8605
+ 8198 8606
+ 8197 8607
+ 112 8608
= 8609 1
+ 17 8601
+ 64 8611
+ 112 8607
+ 8197 8613
= 8614 8215
= 8613 1
+ 17 8600
+ 8174 8617
+ 112 8606
+ 8198 8619
= 8620 8222
= 8619 1
+ 17 8599
+ 8176 8623
+ 112 8605
+ 8200 8625
= 8626 8229
= 8625 1
+ 8179 8240
+ 112 8604
+ 8203 8630
= 8631 8236
refl 8629
law 8633
subst 8632 8240 8181 8245 8634
+ 112 8236
+ 8203 113
= 8636 8637
spec 4163 8179 4164
spec 8638 8239 8639
subst 8628 8629 8182 8635 8640
refl 8624
law 8642
subst 8627 8623 8182 8641 8643
+ 112 8229
+ 8200 113
= 8645 8646
spec 4163 8176 4164
spec 8647 8599 8648
subst 8622 8624 8183 8644 8649
refl 8618
law 8651
subst 8621 8617 8183 8650 8652
+ 112 8222
+ 8198 113
= 8654 8655
spec 4163 8174 4164
spec 8656 8600 8657
subst 8616 8618 8184 8653 8658
refl 8612
law 8660
subst 8615 8611 8184 8659 8661
+ 112 8215
+ 8197 113
= 8663 8664
spec 4163 64 4164
spec 8665 8601 8666
subst 8610 8612 8185 8662 8667
= 8171 113
= 8170 1
+ 1 554
+ 51 8671
* 8672 8239
+ 5 4026
+ 51 8674
* 8675 8604
= 8676 1
+ 8174 8358
+ 64 8678
+ 8239 8679
+ 8198 8360
+ 8197 8681
+ 8604 8682
= 8683 1
+ 8179 8175
+ 8176 8685
+ 8174 8686
+ 64 8687
+ 5 8688
+ 8203 8199
+ 8200 8690
+ 8198 8691
+ 8197 8692
+ 17 8693
= 8694 1
+ 5 8687
+ 64 8696
+ 17 8692
+ 8197 8698
= 8699 8215
= 8698 1
+ 5 8686
+ 8174 8702
+ 17 8691
+ 8198 8704
= 8705 8222
= 8704 1
+ 5 8685
+ 8176 8708
+ 17 8690
+ 8200 8710
= 8711 8229
+ 17 8236
+ 8203 25
= 8713 8714
spec 7810 8179 7811
spec 8715 8175 8716
refl 8709
law 8718
subst 8712 8708 8599 8717 8719
+ 17 8229
+ 8200 25
= 8721 8722
spec 7810 8176 7811
spec 8723 8685 8724
subst 8707 8709 8600 8720 8725
refl 8703
law 8727
subst 8706 8702 8600 8726 8728
+ 17 8222
+ 8198 25
= 8730 8731
spec 7810 8174 7811
spec 8732 8686 8733
subst 8701 8703 8601 8729 8734
refl 8697
law 8736
subst 8700 8696 8601 8735 8737
+ 17 8215
+ 8197 25
= 8739 8740
spec 7810 64 7811
spec 8741 8687 8742
subst 8695 8697 8602 8738 8743
+ 8175 8679
+ 5 8745
+ 8199 8682
+ 17 8747
= 8748 25
= 8747 1
+ 8175 8678
+ 64 8751
+ 8199 8681
+ 8197 8753
= 8754 8215
= 8753 1
+ 8175 8358
+ 8174 8757
+ 8199 8360
+ 8198 8759
= 8760 8222
= 8759 1
+ 8175 8179
+ 8176 8763
+ 8199 8203
+ 8200 8765
= 8766 8229
spec 8253 8179 8254
refl 8764
law 8769
subst 8767 8763 8685 8768 8770
+ 8199 8229
+ 8200 8251
= 8772 8773
+ 7411 8
+ 7411 1
+ 5 8776
= 8775 8777
all 8778
spec 34 8175 1195
spec 8779 8176 8780
spec 8774 8179 8781
subst 8762 8764 8686 8771 8782
refl 8758
law 8784
subst 8761 8757 8686 8783 8785
+ 8199 8222
+ 8198 8251
= 8787 8788
spec 8779 8174 8780
spec 8789 8358 8790
subst 8756 8758 8687 8786 8791
refl 8752
law 8793
subst 8755 8751 8687 8792 8794
+ 8199 8215
+ 8197 8251
= 8796 8797
spec 8779 64 8780
spec 8798 8678 8799
subst 8750 8752 8688 8795 8800
refl 8746
law 8802
subst 8749 8745 8688 8801 8803
+ 8604 1
+ 17 8251
= 8805 8806
spec 7485 8175 7486
spec 8807 8679 8808
subst 8684 8746 8689 8804 8809
subst 8684 8689 8602 8744 8810
* 51 8239
* 8671 8239
+ 8812 8813
* 51 8604
* 8674 8604
+ 8815 8816
= 8817 1
+ 8239 8813
+ 8604 8816
= 8820 8805
= 8816 1
+ 8174 8179
+ 8557 8823
+ 8198 8203
+ 8559 8825
= 8826 1
+ 8176 8823
+ 64 8828
+ 8200 8825
+ 8197 8830
= 8831 8215
+ 8200 8222
+ 8198 8229
= 8833 8834
+ 8290 1
+ 5 8836
= 8293 8837
all 8838
spec 34 8176 1195
spec 8839 8174 8840
spec 8835 8179 8841
refl 8829
law 8843
subst 8832 8828 8678 8842 8844
spec 8562 8823 8563
subst 8827 8829 8679 8845 8846
* 554 8239
+ 8567 8848
* 5 8604
* 4026 8604
+ 8850 8851
= 8852 1
+ 8557 8848
+ 8559 8851
= 8855 8560
= 8851 1
* 554 5
* 554 8175
+ 8858 8859
* 4026 17
* 4026 8199
+ 8861 8862
= 8863 1
+ 8174 8859
+ 8198 8862
= 8866 8222
= 8862 1
* 112 8175
* 1 8869
* 127 8199
* 5 8871
= 8872 59
= 8871 1
* 660 112
* 620 127
= 8876 4034
refl 8875
law 8878
subst 8877 660 8175 8576 8879
= 1 8876
* 620 1
* 127 749
= 8882 8883
spec 4045 17 4046
spec 8884 112 8885
subst 8881 8875 8869 8886 8879
subst 8874 8875 8413 8880 8887
subst 8874 8413 8178 8422 8888
refl 8870
law 8890
subst 8873 8869 8178 8889 8891
spec 4029 8175 4031
subst 8868 8870 8179 8892 8893
refl 8865
law 8895
subst 8867 8859 8179 8894 8896
+ 1 8862
= 8863 8898
= 8861 1
* 1 148
* 5 146
= 8902 59
spec 4035 5 4036
refl 8901
law 8905
subst 8903 148 8173 8904 8906
spec 4029 5 4031
subst 8900 8901 8174 8907 8908
refl 8860
law 8910
subst 8899 8858 8174 8909 8911
subst 8864 8865 8823 8897 8912
* 4026 25
+ 8861 4027
= 8914 8915
* 1435 8
* 1435 5
* 1435 1
+ 8918 8919
= 8917 8920
all 8921
spec 74 554 1195
spec 8922 5 8923
spec 8916 8175 8924
subst 8857 8860 8823 8913 8925
refl 8854
law 8927
subst 8856 8848 8823 8926 8928
+ 1 8851
= 8852 8930
refl 8849
law 8932
subst 8931 8567 8557 8572 8933
subst 8853 8854 8824 8929 8934
* 8674 1
+ 59 4027
= 8936 8937
spec 79 554 7652
spec 8938 8239 8939
subst 8822 8849 8824 8935 8940
subst 8822 8824 8679 8847 8941
refl 8819
law 8943
subst 8821 8813 8679 8942 8944
+ 1 8816
= 8817 8946
= 8815 1
* 51 8175
+ 350 8949
* 51 8199
+ 1560 8951
= 8952 1
+ 5 8949
+ 17 8951
= 8955 25
spec 56 8175 1195
refl 8954
law 8958
subst 8956 8949 8175 8957 8959
+ 1 8951
= 8952 8961
spec 56 5 1195
refl 8950
law 8964
subst 8962 350 5 8963 8965
subst 8953 8954 8239 8960 8966
* 51 25
+ 1560 55
= 8968 8969
* 51 8
+ 350 55
= 8971 8972
all 8973
spec 74 51 1195
spec 8974 5 8975
spec 8970 8175 8976
subst 8948 8950 8239 8967 8977
refl 8814
law 8979
subst 8947 8812 8239 8978 8980
subst 8818 8819 8680 8945 8981
* 8675 1
+ 55 8936
= 8983 8984
spec 1854 8671 1855
spec 8985 8239 8986
subst 8677 8814 8680 8982 8987
subst 8677 8680 8602 8811 8988
* 8672 884
* 8675 621
= 8991 8983
refl 8990
law 8993
subst 8992 884 8239 8580 8994
* 1 621
= 8170 8996
= 585 1
+ 8671 51
+ 8674 51
= 9000 1
+ 51 554
+ 1 9002
+ 5 216
+ 51 8
= 9004 9005
spec 34 1 1195
spec 33 51 9007
spec 9006 554 9008
+ 554 51
+ 1 9010
+ 4026 51
+ 5 9012
= 9013 8
+ 4026 1
+ 1 4026
= 9015 9016
spec 15 554 1195
spec 9017 51 9018
refl 9011
law 9020
subst 9014 9010 9002 9019 9021
+ 8674 1
+ 5 9015
= 9023 9024
spec 22 554 7521
spec 9025 51 9026
subst 9001 9011 9003 9022 9027
subst 9001 9003 8672 9009 9028
s 8671
= 1 9000
+ 8671 0
s 9032
+ 8674 0
s 9034
= 9035 193
add0 8671
law 9037
refl 9033
law 9039
subst 9036 9032 8671 9038 9040
addS 8671 0
law 9042
subst 9001 9033 9030 9041 9043
refl 8999
law 9045
subst 9031 8999 9030 9044 9046
= 585 193
= 238 1
* 4099 1
* 4155 5
= 9051 1
+ 55 749
+ 350 630
= 9054 1
+ 1 749
+ 5 630
= 9057 8
refl 9056
law 9059
subst 9058 749 554 4037 9060
+ 1 630
= 9054 9062
refl 9053
law 9064
subst 9063 55 1 1632 9065
subst 9055 9056 8671 9061 9066
* 4155 1
+ 55 4013
= 9068 9069
spec 1854 112 1855
spec 9070 1 9071
subst 9052 9053 8671 9067 9072
= 238 64
refl 258
law 9075
subst 9074 253 4099 8550 9076
subst 9049 9050 8671 9073 9077
refl 883
law 9079
subst 9048 258 8671 9078 9080
subst 8998 9030 8999 9047 9081
subst 8998 8999 8672 9029 9082
refl 885
law 9084
subst 8997 883 8672 9083 9085
subst 8670 8990 8673 8995 9086
subst 8670 8673 8602 8989 9087
refl 886
law 9089
subst 8669 885 8602 9088 9090
subst 8172 8603 8185 8668 9091
subst 8172 8185 890 8598 9092
gen 9093
gen 9094
gen 9095
gen 9096
mp 895 8169 9097
intro 9098
imp 695 6934
all 9100
imp 9101 89
all 9102
imp 9103 89
imp 204 9104
all 9105
spec 9105 1 1195
mp 92 9107 1625
intro 9108
imp 270 6934
all 9110
imp 9111 89
all 9112
imp 9113 89
imp 226 9114
imp 9105 9115
all 9116
= 7 0
imp 9118 89
all 9119
imp 9120 89
imp 9121 873
all 9122
imp 9123 89
all 9124
imp 9125 89
imp 97 9126
ind 9105
* 6 112
s 9129
* 9130 1
* 286 0
s 9132
= 9131 9133
imp 9134 89
all 9135
imp 9136 89
imp 9121 9137
all 9138
spec 9124 0 1195
spec 181 1 1195
imp 97 186
imp 368 9142
= 393 17
imp 9144 89
all 9145
imp 9146 89
imp 108 4838
imp 9147 9148
all 9149
spec 125 193 1195
spec 9150 0 9151
spec 9143 1 9152
mp 9121 9153 1195
spec 97 1 1195
mp 97 9154 9155
mp 180 9141 9156
intro 9157
dne 9158
intro 9159
gen 9160
mp 9139 9140 9161
intro 9162
intro 9163
mp 9127 9128 9164
spec 6870 5 6871
mp 102 9166 6873
mp 226 9167 1195
mp 204 1195 9168
= 7 230
imp 9170 89
all 9171
imp 9172 89
* 6347 17
s 9174
= 6943 9175
imp 9176 89
all 9177
imp 9178 89
imp 9173 9179
all 9180
imp 9181 89
all 9182
imp 9183 89
* 829 5
= 9185 7155
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
= 113 112
imp 9192 89
all 9193
imp 9194 89
* 935 5
= 9196 7167
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 659 9203
imp 7094 9204
imp 6345 9205
imp 1363 9206
imp 5872 6395
imp 220 9208
all 9209
* 1012 5
s 7193
= 9211 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 226 9219
imp 6476 9220
imp 9210 9221
imp 6391 9222
all 9223
= 59 507
imp 9225 89
all 9226
imp 9227 89
imp 817 9228
imp 220 9229
all 9230
* 1044 5
* 5568 1
s 9233
= 9232 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 226 9241
imp 709 9242
imp 9231 9243
imp 2385 9244
all 9245
all 9246
spec 845 112 1195
spec 9247 17 9248
spec 9224 17 9249
spec 9207 5 9250
mp 813 9251 1195
mp 824 9252 1195
spec 92 17 1195
mp 9195 9253 9254
mp 1066 9255 1195
= 7 233
imp 9257 89
all 9258
imp 9259 89
* 7298 17
s 9261
= 7326 9262
imp 9263 89
all 9264
imp 9265 89
imp 9260 9266
all 9267
imp 9268 89
all 9269
imp 9270 89
= 7 450
imp 9272 89
all 9273
imp 9274 89
* 6620 1
* 6651 17
s 9277
= 9276 9278
imp 9279 89
all 9280
imp 9281 89
imp 9275 9282
all 9283
imp 9284 89
all 9285
imp 9286 89
* 127 9262
+ 9288 17
* 7298 9289
s 9290
= 7326 9291
imp 9292 89
all 9293
imp 9294 89
imp 9260 9295
all 9296
* 17 7155
+ 9298 1
spec 9285 9299 1195
* 1044 1
= 9301 5
imp 9302 89
all 9303
imp 9304 89
s 7403
* 6997 9306
* 112 9306
+ 9308 5
* 6347 9309
s 9310
= 1 9291
* 7298 1
s 9313
* 127 9314
+ 9315 1
* 7298 9316
s 9317
* 7300 9314
= 9318 9319
* 6651 1
s 9321
* 5 9322
+ 9323 1
* 6651 9324
s 9325
* 6651 5
s 9327
* 9328 9322
= 9326 9329
all 9330
spec 856 6347 1195
spec 9331 112 9332
spec 9320 5 9333
refl 9311
law 9335
subst 9312 9311 9307 9334 9336
imp 1642 89
* 7300 9262
= 7326 9339
imp 9340 89
all 9341
imp 9342 89
* 6651 232
s 9344
= 9301 9345
imp 9346 89
all 9347
imp 9348 89
* 9345 5
= 9301 9350
imp 9351 89
all 9352
imp 9353 89
imp 9349 9354
= 7250 17
imp 9356 89
all 9357
imp 9358 89
= 7250 69
imp 9360 89
all 9361
imp 9362 89
imp 9359 9363
all 9364
* 193 369
s 9366
spec 760 9367 1195
spec 9365 6997 9368
spec 9355 9306 9369
= 9276 9345
imp 9371 89
all 9372
imp 9373 89
imp 1367 9374
spec 9375 1 1195
spec 210 1 1195
spec 209 127 9377
spec 763 1 1195
spec 762 127 9379
mp 9260 9380 1195
mp 1661 9378 9381
mp 9338 9382 1195
mp 629 9376 9383
mp 7330 9370 9384
mp 9343 1195 9385
intro 9386
* 6651 112
s 9388
* 9345 9389
= 9276 9390
imp 9391 89
all 9392
imp 9393 89
subst 3680 1 127 1195 3700
* 450 507
s 9396
* 9397 1
= 9398 5
imp 9399 89
all 9400
imp 9401 89
* 9306 6997
= 1 9339
* 7300 1
* 1 7300
= 9405 9406
spec 66 6997 1195
spec 9407 9306 9408
refl 9307
law 9410
subst 9404 9307 9403 9409 9411
* 5538 1
= 9413 9262
imp 9414 89
all 9415
imp 9416 89
= 9398 9389
imp 9418 89
all 9419
imp 9420 89
* 9389 5
= 9398 9422
imp 9423 89
all 9424
imp 9425 89
imp 9421 9426
* 2792 1049
s 9428
* 9429 1
= 9430 17
imp 9431 89
all 9432
imp 9433 89
= 9430 69
imp 9435 89
all 9436
imp 9437 89
imp 9434 9438
all 9439
spec 760 5509 1195
spec 9440 9306 9441
spec 9427 6997 9442
* 5509 17
= 9444 9306
spec 9415 17 1195
mp 9445 9446 1195
intro 9447
mp 9417 9443 9448
subst 9402 9403 9307 9412 9449
subst 9394 127 1 9395 9450
mp 9343 1195 9451
intro 9452
mp 9338 9387 9453
intro 9454
dne 9455
subst 9305 9307 9311 9337 9456
intro 9457
gen 9458
mp 9297 9300 9459
intro 9460
mp 9287 1195 9461
intro 9462
gen 9463
mp 9188 1195 9464
intro 9465
dne 9466
mp 9271 1195 9467
intro 9468
gen 9469
mp 9191 9256 9470
intro 9471
dne 9472
mp 9184 1195 9473
intro 9474
gen 9475
mp 9103 9169 9476
intro 9477
dne 9478
intro 9479
intro 9480
gen 9481
mp 9117 9165 9482
mp 9106 9109 9483
intro 9484
intro 9485
gen 9486
gen 9487
mp 882 9099 9488
intro 9489
s 148
* 17 9491
+ 9492 5
* 112 9493
s 9494
= 9495 1
* 17 17
* 5 9497
* 1 9498
* 1 17
+ 9500 8197
+ 9499 9501
+ 51 9502
s 660
* 9504 9491
= 1 9505
= 9505 1
+ 51 8197
+ 51 9500
* 9508 9509
+ 51 8175
+ 51 8173
* 9511 9512
= 9513 1
+ 9499 8197
+ 9509 9515
* 5 8178
+ 9517 8175
+ 9512 9518
= 9519 1
+ 9500 9515
+ 51 9521
+ 8173 9518
+ 51 9523
= 9524 216
+ 9517 1
+ 8173 9526
+ 8173 1
+ 9517 9528
= 9527 9529
+ 4571 8
+ 4571 1
+ 5 9532
= 9531 9533
all 9534
spec 34 9500 1195
spec 9535 9499 9536
spec 9530 8197 9537
refl 9522
law 9539
subst 9525 9521 9502 9538 9540
+ 9512 1
+ 51 9528
= 9542 9543
+ 1836 1
= 9545 9005
all 9546
spec 23 51 1195
spec 9547 9500 9548
spec 9544 9515 9549
subst 9520 9522 9503 9541 9550
* 51 9509
* 8197 9509
+ 9552 9553
* 51 9512
* 8175 9512
+ 9555 9556
= 9557 1
+ 9509 9553
+ 9512 9556
= 9560 9542
= 9556 1
+ 8197 9499
+ 8175 1
+ 1 8175
= 9564 9565
spec 15 8197 1195
spec 9566 9499 9567
* 8197 9500
+ 8480 9569
* 8175 51
* 8175 8173
+ 9571 9572
= 9573 1
+ 8197 9569
+ 8175 9572
= 9576 9564
= 9572 1
* 1 9497
* 5 9579
* 5 8177
* 17 9581
= 9582 1
* 64 9497
spec 8489 9497 8490
* 59 9497
* 69 8177
* 1 8177
= 9587 9588
= 70 9500
spec 66 5 1195
spec 9590 1 9591
refl 9586
law 9593
subst 9589 59 64 9592 9594
= 1 9587
* 148 1
* 112 59
= 9597 9598
all 9599
spec 86 5 1195
spec 9600 1 9601
spec 84 9497 9602
subst 9596 9586 9580 9603 9594
subst 9583 9586 9584 9595 9604
subst 9583 9584 9499 9585 9605
* 17 9500
* 5 9607
* 112 8173
* 17 9609
= 9610 70
= 9609 1
* 9500 17
* 8173 1
* 5 749
= 9614 9615
spec 85 17 4030
spec 9616 17 9617
* 70 17
* 148 112
= 9620 554
= 749 554
spec 66 17 1195
spec 9622 1 9623
refl 9619
law 9625
subst 9621 70 9500 9624 9626
= 1 9620
spec 2522 1 2523
spec 9599 17 9629
subst 9628 9619 9607 9630 9626
subst 9612 9619 9613 9627 9631
subst 9612 9613 9579 9618 9632
refl 9608
law 9634
subst 9611 9607 9579 9633 9635
* 17 749
= 8507 9637
spec 9600 17 9601
spec 9638 9500 9639
subst 9578 9608 9580 9636 9640
subst 9578 9580 9499 9606 9641
refl 9575
law 9643
subst 9577 9569 9499 9642 9644
+ 1 9572
= 9573 9646
spec 53 8197 1195
refl 9570
law 9649
subst 9647 8480 8197 9648 9650
subst 9574 9575 9563 9645 9651
* 8175 216
+ 9571 8507
= 9653 9654
* 8199 8
* 8199 5
+ 9657 8418
= 9656 9658
all 9659
spec 74 8197 1195
spec 9660 51 9661
spec 9655 9500 9662
subst 9562 9570 9563 9652 9663
subst 9562 9563 9515 9568 9664
refl 9559
law 9666
subst 9561 9553 9515 9665 9667
+ 1 9556
= 9557 9669
= 9555 1
* 51 51
* 51 9500
+ 9672 9673
* 51 8173
+ 9672 9675
= 9676 1
+ 51 9673
+ 51 9675
= 9679 216
spec 56 9500 1195
refl 9678
law 9682
subst 9680 9673 9500 9681 9683
+ 1 9675
= 9676 9685
spec 56 51 1195
refl 9674
law 9688
subst 9686 9672 51 9687 9689
subst 9677 9678 9509 9684 9690
* 51 216
+ 9672 55
= 9692 9693
spec 8974 51 8975
spec 9694 9500 9695
subst 9671 9674 9509 9691 9696
refl 9554
law 9698
subst 9670 9552 9509 9697 9699
subst 9558 9559 9516 9668 9700
* 9511 1
+ 55 8507
= 9702 9703
spec 1854 8197 1855
spec 9704 9509 9705
subst 9514 9554 9516 9701 9706
subst 9514 9516 9503 9551 9707
* 9508 847
* 9511 9491
= 9710 9702
= 9491 1
+ 9500 51
+ 1 8173
= 9528 9714
spec 15 9500 1195
spec 9715 51 9716
s 9500
+ 8173 51
= 1 9719
= 9719 1
+ 9500 0
s 9722
+ 8173 0
s 9724
= 9725 193
add0 9500
law 9727
refl 9723
law 9729
subst 9726 9722 9500 9728 9730
addS 9500 0
law 9732
subst 9721 9723 9718 9731 9733
refl 9713
law 9735
subst 9720 9713 9718 9734 9736
= 9491 193
refl 847
law 9739
subst 9738 70 9500 9624 9740
subst 9712 9718 9713 9737 9741
subst 9712 9713 9509 9717 9742
refl 9709
law 9744
subst 9711 847 9509 9743 9745
* 1 9491
= 9505 9747
= 9504 1
+ 8197 51
spec 9566 51 9567
s 8197
+ 8175 51
= 1 9753
= 9753 1
+ 8197 0
s 9756
+ 8175 0
s 9758
= 9759 193
add0 8197
law 9761
refl 9757
law 9763
subst 9760 9756 8197 9762 9764
addS 8197 0
law 9766
subst 9755 9757 9752 9765 9767
refl 9750
law 9769
subst 9754 9750 9752 9768 9770
= 9504 193
spec 9622 5 9623
refl 852
law 9774
subst 9772 69 8197 9773 9775
subst 9749 9752 9750 9771 9776
subst 9749 9750 9508 9751 9777
refl 853
law 9779
subst 9748 852 9508 9778 9780
subst 9507 9709 9510 9746 9781
subst 9507 9510 9503 9708 9782
subst 9506 853 9503 9783 9780
+ 9502 51
+ 8173 8175
+ 9517 9786
+ 9787 51
= 9788 1
+ 51 9501
+ 9499 9790
+ 9517 216
+ 51 9526
= 9792 9793
* 17 8202
+ 9795 8
+ 9795 1
+ 5 9797
= 9796 9798
all 9799
spec 34 9499 1195
spec 9800 51 9801
spec 9794 9501 9802
+ 9501 51
+ 9499 9804
+ 9786 51
+ 9517 9806
= 9807 9526
= 9806 1
+ 9500 9508
+ 8173 216
= 9811 9543
spec 9535 51 9536
spec 9812 8197 9813
+ 9500 9750
+ 8173 9753
= 9816 9528
refl 9815
law 9818
subst 9817 9750 9508 9751 9819
+ 9786 1
+ 8173 9564
= 9821 9822
+ 4571 5
+ 9824 1
= 9825 9531
all 9826
spec 23 9500 1195
spec 9827 8197 9828
spec 9823 51 9829
subst 9809 9815 9810 9820 9830
subst 9809 9810 9790 9814 9831
refl 9805
law 9833
subst 9808 9804 9790 9832 9834
+ 9787 1
+ 9517 9821
= 9836 9837
+ 9795 5
+ 9839 1
= 9840 9796
all 9841
spec 23 9499 1195
spec 9842 9501 9843
spec 9838 51 9844
subst 9789 9805 9791 9835 9845
subst 9789 9791 9503 9803 9846
s 9502
= 1 9788
+ 9502 0
s 9850
+ 9787 0
s 9852
= 9853 193
add0 9502
law 9855
refl 9851
law 9857
subst 9854 9850 9502 9856 9858
addS 9502 0
law 9860
subst 9789 9851 9848 9859 9861
refl 9785
law 9863
subst 9849 9785 9848 9862 9864
= 9495 193
= 9494 1
* 1 8197
+ 9868 5
+ 1 9869
* 17 9870
* 5 8175
+ 9872 17
+ 5 9873
* 112 9874
= 9875 1
* 17 9869
+ 70 9877
* 112 9873
+ 148 9879
= 9880 1
+ 9500 9877
+ 8173 9879
= 9883 9528
= 9879 1
* 17 9868
+ 9886 69
* 112 9872
+ 9888 660
= 9889 1
+ 9499 69
+ 9517 660
= 9892 9526
refl 9891
law 9894
subst 9893 69 8197 9773 9895
+ 1 660
= 9889 9897
= 9888 1
* 17 8197
* 1 9900
* 5 8869
= 9902 59
= 8869 1
* 8197 17
spec 9638 17 9639
* 69 17
= 8875 554
refl 9907
law 9909
subst 9908 69 8197 9773 9910
= 1 8875
* 660 1
* 112 70
= 9913 9914
spec 2522 5 2523
spec 9915 17 9916
subst 9912 9907 9900 9917 9910
subst 9904 9907 9905 9911 9918
subst 9904 9905 9498 9906 9919
refl 9901
law 9921
subst 9903 9900 9498 9920 9922
* 9500 8197
spec 9616 8197 9617
* 70 8197
* 148 8175
= 9927 8176
refl 9926
law 9929
subst 9928 70 9500 9624 9930
= 1 9927
spec 9599 8197 9629
subst 9932 9926 9886 9933 9930
subst 9899 9926 9924 9931 9934
subst 9899 9924 9901 9925 9935
subst 9899 9901 9499 9923 9936
refl 9887
law 9938
subst 9898 9886 9499 9937 9939
subst 9890 9891 9515 9896 9940
+ 9872 1
* 112 9942
+ 9888 749
= 9943 9944
spec 8391 9868 8392
spec 9945 5 9946
subst 9885 9887 9515 9941 9947
refl 9882
law 9949
subst 9884 9877 9515 9948 9950
+ 1 9879
= 9880 9952
refl 9878
law 9954
subst 9953 70 9500 9624 9955
subst 9881 9882 9521 9951 9956
spec 8391 1 8392
spec 7589 9869 9958
subst 9876 9878 9521 9957 9959
subst 9876 9521 9502 9538 9960
= 9494 749
= 9493 1
+ 9869 1
+ 9873 5
= 9965 1
+ 9868 13
+ 9872 8
+ 5 9942
= 9968 9969
* 17 8199
+ 9971 8
+ 9971 1
+ 5 9973
= 9972 9974
all 9975
spec 34 9868 1195
spec 9976 1 9977
spec 9970 5 9978
+ 9868 8
+ 9872 18
= 9981 9942
refl 9980
law 9983
subst 9982 8 13 7768 9984
+ 9873 1
+ 9872 25
= 9986 9987
+ 9971 5
+ 9989 1
= 9990 9972
all 9991
spec 23 9868 1195
spec 9992 5 9993
spec 9988 1 9994
subst 9966 9980 9967 9985 9995
subst 9966 9967 9870 9979 9996
= 9493 13
= 9492 1
* 5 9509
* 17 9512
= 10001 1
+ 5 9868
spec 6907 9868 6908
* 5 9500
+ 7573 10005
* 17 8173
+ 7576 10007
= 10008 1
+ 5 10005
+ 17 10007
= 10011 25
= 10007 1
* 64 17
spec 8489 17 8490
* 59 17
* 69 112
= 10017 554
refl 10016
law 10019
subst 10018 59 64 9592 10020
= 1 10017
spec 84 17 9602
subst 10022 10016 10005 10023 10020
subst 10013 10016 10014 10021 10024
subst 10013 10014 9868 10015 10025
refl 10010
law 10027
subst 10012 10005 9868 10026 10028
+ 1 10007
= 10008 10030
refl 10006
law 10032
subst 10031 7573 5 3702 10033
subst 10009 10010 10003 10029 10034
spec 7605 9500 7606
subst 10002 10006 10003 10035 10036
subst 10002 10003 9869 10004 10037
= 9492 70
refl 848
law 10040
subst 10039 847 9509 9743 10041
subst 9999 10000 9869 10038 10042
refl 849
law 10044
subst 9998 848 9869 10043 10045
subst 9963 9964 9870 9997 10046
refl 850
law 10048
subst 9962 849 9870 10047 10049
subst 9867 9871 9502 9961 10050
refl 851
law 10052
subst 9866 850 9502 10051 10053
subst 9496 9848 9785 9865 10054
subst 9496 9785 9503 9847 10055
subst 9496 9503 853 9784 10056
gen 10057
gen 10058
gen 10059
mp 857 9490 10060
intro 10061
* 4853 5
* 5509 1
s 10064
= 10063 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
= 58 232
imp 10073 89
all 10074
spec 6344 193 1195
spec 425 1 1195
mp 425 10076 10077
= 113 127
imp 10079 89
all 10080
imp 10081 89
imp 981 186
imp 6183 10083
spec 9150 17 9151
spec 10084 112 10085
+ 193 5
= 10087 17
spec 693 5 1195
+ 6 17
= 10090 1
+ 51 13
+ 168 5
= 1 10093
= 10093 1
+ 4097 5
= 10096 1
+ 51 18
= 10098 216
refl 9005
law 10100
subst 10099 8 13 7768 10101
+ 4097 1
+ 51 25
= 10103 10104
spec 9547 5 9548
spec 10105 1 10106
subst 10097 9005 10092 10102 10107
= 10093 13
= 168 1
spec 6907 51 6908
= 1 4125
= 4125 1
= 4133 193
add0 5
law 10115
refl 1871
law 10117
subst 10114 1870 5 10116 10118
addS 5 0
law 10120
subst 10113 1871 6 10119 10121
refl 1865
law 10123
subst 10112 1865 6 10122 10124
subst 10110 1865 1836 10111 10125
refl 7
law 10127
subst 10109 6 1836 10126 10128
subst 10095 9545 10092 10108 10129
subst 10094 7 10092 10130 10128
+ 216 5
spec 9547 1 9548
spec 9546 5 10133
= 10090 42
refl 10087
law 10136
subst 10135 193 216 1884 10137
subst 10091 10132 10092 10134 10138
subst 10091 10092 7 10131 10139
subst 10091 7 17 1195 10140
mp 10088 10089 10141
intro 10142
mp 695 10086 10143
mp 10082 10144 1195
mp 659 10078 10145
* 6498 5
s 9413
= 10147 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
* 4853 1
* 4852 4852
* 4852 10157
s 10158
= 10156 10159
imp 10160 89
all 10161
= 216 4852
imp 10163 89
all 10164
imp 10165 89
spec 801 825 1195
= 216 238
imp 10168 89
all 10169
imp 10170 89
imp 220 10171
imp 7102 10172
spec 576 168 1195
spec 10173 232 10174
mp 7098 10175 7132
mp 6391 10176 1195
mp 10166 10167 10177
* 233 507
s 10179
* 10180 5
s 9398
= 10181 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
* 230 17
* 230 6497
* 10190 10191
+ 10192 5
* 6498 10193
= 10194 10148
imp 10195 89
all 10196
imp 10197 89
* 253 4852
* 2981 10199
+ 10200 1
spec 10187 10201 1195
* 4853 10201
* 5509 10200
s 10204
= 10203 10205
spec 10196 10200 1195
= 10194 1
* 4853 10200
+ 10209 10156
* 6498 10192
+ 10211 10147
= 10212 1
+ 10209 10159
* 6497 6497
* 6497 10215
s 10216
+ 10211 10217
= 10218 1
* 934 10200
s 10220
+ 10209 10221
* 5422 10192
s 10223
+ 10211 10224
= 10225 1
+ 4853 934
* 10227 10200
s 10228
+ 6498 5422
* 10230 10192
s 10231
* 1 10192
s 10233
= 10232 10234
= 1 5538
= 5538 1
+ 253 168
* 10238 369
s 10239
+ 230 253
* 10241 455
s 10242
= 10243 1
+ 4852 934
s 10245
= 1 10230
+ 6498 1
+ 6497 1
s 10249
= 10248 10250
spec 11 4852 1195
spec 10251 934 10252
refl 10227
law 10254
subst 10247 10227 10246 10253 10255
= 10243 193
* 10241 1
+ 241 258
= 10258 10259
+ 233 5
* 10261 1
* 233 1
+ 10263 59
= 10262 10264
all 10265
spec 80 253 1195
spec 10266 168 10267
spec 10260 369 10268
refl 10240
law 10270
subst 10257 10239 10245 10269 10271
subst 10244 10246 10227 10256 10272
s 2529
= 5538 10274
+ 253 17
s 10276
= 1 10241
addS 253 17
law 10279
refl 10238
law 10281
subst 10278 10238 10277 10280 10282
= 233 193
+ 230 112
= 1 10285
refl 10276
law 10287
subst 10286 10276 127 1195 10288
refl 230
law 10290
subst 10284 127 10276 10289 10291
subst 7737 10277 10238 10283 10292
refl 5509
law 10294
subst 10275 230 10238 10293 10295
subst 10237 10240 10227 10273 10296
subst 10236 5509 10227 10297 10295
refl 10229
law 10299
subst 10235 10227 5509 10298 10300
+ 10209 10220
s 10302
+ 10211 10223
s 10304
= 10305 193
= 1 10231
* 10230 1
* 6498 1
* 5422 1
+ 10309 10310
= 10308 10311
+ 10180 5
* 10313 1
* 10180 1
+ 10315 59
= 10314 10316
all 10317
spec 80 4853 1195
spec 10318 934 10319
spec 10312 10200 10320
refl 10228
law 10322
subst 10307 10228 10302 10321 10323
refl 10303
law 10325
subst 10306 10302 10228 10324 10326
addS 10209 10220
law 10328
subst 10226 10303 10229 10327 10329
subst 10226 10229 10205 10301 10330
+ 10211 193
= 10218 10332
= 1 10223
= 10223 1
* 168 2981
* 369 10199
* 10336 10337
* 455 10191
* 1 10339
= 10340 10216
* 253 10190
= 1 10342
= 10342 1
* 168 5
* 253 10345
* 253 17
* 230 10347
= 10348 241
refl 10346
law 10350
subst 10349 10345 369 1195 10351
+ 9872 8173
+ 8197 10353
+ 5 10354
= 1 10348
= 10348 1
+ 5 8197
* 4099 10358
* 4155 8180
= 10360 1
+ 10358 10353
+ 8180 1
+ 17 9564
= 10363 10364
spec 7485 8197 7486
spec 10365 10353 10366
* 51 10358
* 112 10358
+ 10368 10369
* 51 8180
* 127 8180
+ 10371 10372
= 10373 1
+ 10358 10369
+ 8180 10372
= 10376 10363
= 10372 1
+ 8173 9872
+ 1 4571
= 9532 10380
spec 15 8173 1195
spec 10381 9872 10382
* 112 8197
+ 148 10384
* 127 8175
+ 146 10386
= 10387 1
+ 8173 10384
+ 4571 10386
= 10390 9532
= 10386 1
* 5 660
* 17 620
= 10394 70
refl 10393
law 10396
subst 10395 660 8175 8576 10397
* 8173 17
* 4571 1
* 17 4013
= 10400 10401
spec 9600 112 9601
spec 10402 17 10403
* 148 17
* 146 112
= 10406 554
refl 10405
law 10408
subst 10407 148 8173 8904 10409
= 1 10406
* 146 1
* 127 70
= 10412 10413
spec 4045 5 4046
spec 10414 17 10415
subst 10411 10405 10384 10416 10409
subst 10392 10405 10399 10410 10417
subst 10392 10399 10393 10404 10418
subst 10392 10393 9872 10398 10419
refl 10389
law 10421
subst 10391 10384 9872 10420 10422
+ 1 10386
= 10387 10424
refl 10385
law 10426
subst 10425 148 8173 8904 10427
subst 10388 10389 10379 10423 10428
* 127 25
+ 146 4013
= 10430 10431
* 232 8
+ 1382 1982
= 10433 10434
all 10435
spec 74 112 1195
spec 10436 5 10437
spec 10432 8197 10438
subst 10378 10385 10379 10429 10439
subst 10378 10379 10353 10383 10440
refl 10375
law 10442
subst 10377 10369 10353 10441 10443
+ 1 10372
= 10373 10445
= 10371 1
* 51 8197
+ 350 10448
+ 1560 8949
= 10450 1
+ 5 10448
+ 17 8949
= 10453 25
spec 56 8197 1195
refl 10452
law 10456
subst 10454 10448 8197 10455 10457
+ 1 8949
= 10450 10459
refl 10449
law 10461
subst 10460 350 5 8963 10462
subst 10451 10452 10358 10458 10463
spec 8970 8197 8976
subst 10447 10449 10358 10464 10465
refl 10370
law 10467
subst 10446 10368 10358 10466 10468
subst 10374 10375 10362 10444 10469
spec 9070 10358 9071
subst 10361 10370 10362 10470 10471
subst 10361 10362 10355 10367 10472
* 4099 10345
* 4155 10347
= 10475 9068
= 10347 1
* 4097 5
* 4099 17
= 10479 1
+ 350 69
+ 1560 660
= 10482 1
+ 5 69
+ 17 660
= 10485 25
refl 10484
law 10487
subst 10486 69 8197 9773 10488
= 10482 9897
refl 10481
law 10491
subst 10490 350 5 8963 10492
subst 10483 10484 10358 10489 10493
= 9050 9053
spec 1854 17 1855
spec 10495 5 10496
subst 10480 10481 10358 10494 10497
= 10347 9500
refl 10345
law 10500
subst 10499 168 4097 4145 10501
subst 10477 10478 10358 10498 10502
refl 10474
law 10504
subst 10476 10345 10358 10503 10505
* 1 10347
= 10348 10507
subst 10508 253 4099 8550 10351
subst 10357 10474 10359 10506 10509
subst 10357 10359 10355 10473 10510
subst 10356 10346 10355 10511 10351
+ 5 8173
* 4097 10513
+ 17 4571
* 4099 10515
= 10516 1
+ 8197 9872
+ 10513 10518
+ 8175 9971
+ 10515 10520
= 10521 1
+ 8173 10518
+ 5 10523
+ 4571 10520
+ 17 10525
= 10526 25
= 10525 1
+ 8197 10379
+ 4571 9971
+ 8175 10530
= 10531 9564
refl 10529
law 10533
subst 10532 10379 10353 10383 10534
+ 4571 9564
+ 8175 9532
= 10536 10537
+ 1084 8
+ 1084 1
+ 5 10540
= 10539 10541
all 10542
spec 34 8173 1195
spec 10543 8197 10544
spec 10538 9872 10545
subst 10528 10529 10354 10535 10546
refl 10524
law 10548
subst 10527 10523 10354 10547 10549
+ 10515 1
+ 17 9532
= 10551 10552
spec 7485 8173 7486
spec 10553 10518 10554
subst 10522 10524 10355 10550 10555
* 51 10513
* 17 10513
+ 10557 10558
* 51 10515
* 112 10515
+ 10560 10561
= 10562 1
+ 10513 10558
+ 10515 10561
= 10565 10551
= 10561 1
+ 69 10007
* 112 4571
+ 660 10569
= 10570 1
+ 8197 10007
+ 8175 10569
= 10573 9564
= 10569 1
* 8197 112
spec 9638 112 9639
* 660 127
= 10578 4034
refl 10017
law 10580
subst 10579 69 8197 9773 10581
= 1 10578
spec 9915 112 9916
subst 10583 10017 10007 10584 10581
subst 10575 10017 10576 10582 10585
subst 10575 10576 9872 10577 10586
refl 10572
law 10588
subst 10574 10007 9872 10587 10589
+ 1 10569
= 10570 10591
refl 10568
law 10593
subst 10592 69 8197 9773 10594
subst 10571 10572 10518 10590 10595
* 112 25
+ 660 749
= 10597 10598
spec 8391 5 8392
spec 10599 8173 10600
subst 10567 10568 10518 10596 10601
refl 10564
law 10603
subst 10566 10558 10518 10602 10604
+ 1 10561
= 10562 10606
= 10560 1
+ 350 9675
* 51 4571
+ 1560 10610
= 10611 1
+ 5 9675
+ 17 10610
= 10614 25
spec 56 8173 1195
refl 10613
law 10617
subst 10615 9675 8173 10616 10618
+ 1 10610
= 10611 10620
refl 10609
law 10622
subst 10621 350 5 8963 10623
subst 10612 10613 10513 10619 10624
spec 8970 8173 8976
subst 10608 10609 10513 10625 10626
refl 10559
law 10628
subst 10607 10557 10513 10627 10629
subst 10563 10564 10519 10605 10630
spec 10495 10513 10496
subst 10517 10559 10519 10631 10632
subst 10517 10519 10355 10556 10633
* 4097 2981
* 4099 10190
= 10636 9050
= 10190 1
* 4099 5
* 4155 17
= 10640 1
+ 350 148
+ 1560 146
= 10643 1
+ 5 148
+ 17 146
= 10646 25
refl 10645
law 10648
subst 10647 148 8173 8904 10649
+ 1 146
= 10643 10651
refl 10642
law 10653
subst 10652 350 5 8963 10654
subst 10644 10645 10513 10650 10655
spec 9070 5 9071
subst 10641 10642 10513 10656 10657
= 10190 9500
refl 2981
law 10660
subst 10659 253 4099 8550 10661
subst 10638 10639 10513 10658 10662
refl 10635
law 10664
subst 10637 2981 10513 10663 10665
* 1 10190
= 10342 10667
refl 10336
law 10669
subst 10668 168 4097 4145 10670
subst 10344 10635 10514 10666 10671
subst 10344 10514 10355 10634 10672
subst 10344 10355 10346 10512 10673
subst 10344 10346 4852 10352 10674
subst 10343 10336 4852 10675 10670
* 6497 1
= 10677 10216
= 1 10339
= 10339 1
* 369 253
* 10681 4852
* 455 230
* 10683 6497
* 1 6497
= 10684 10685
spec 2530 253 2531
refl 10682
law 10688
subst 10686 10681 4852 10687 10689
= 1 10684
* 10683 1
* 455 241
= 10692 10693
spec 2544 253 2545
spec 10694 4852 10695
subst 10691 10682 10337 10696 10689
subst 10680 10682 10157 10690 10697
refl 10337
law 10699
subst 10679 10337 10157 10698 10700
refl 10158
law 10702
subst 10678 10157 10337 10701 10703
subst 10341 4852 10336 10676 10704
* 10190 1
* 5422 10706
* 10342 2010
= 10707 10708
* 5468 59
* 507 1
* 238 10711
= 10710 10712
all 10713
* 233 17
* 10715 59
* 527 70
= 10716 10717
all 10718
all 10719
spec 808 168 1195
spec 10720 369 10721
spec 10714 2981 10722
spec 10709 10199 10723
subst 10335 10338 10158 10705 10724
refl 10220
law 10726
subst 10334 10220 10158 10725 10727
refl 10214
law 10729
subst 10333 10158 10220 10728 10730
subst 10219 10222 10205 10331 10731
+ 10211 1
= 10212 10733
refl 10210
law 10735
subst 10734 10156 10159 1195 10736
subst 10213 10214 10205 10732 10737
+ 10192 1
* 6498 10739
+ 10211 10309
= 10740 10741
* 10180 8
+ 10181 10315
= 10743 10744
all 10745
spec 74 4853 1195
spec 10746 10200 10747
spec 10742 1 10748
subst 10208 10210 10205 10738 10749
mp 10206 10207 10750
intro 10751
mp 10198 10202 10752
intro 10753
mp 10189 1195 10754
intro 10755
gen 10756
mp 10162 10178 10757
intro 10758
dne 10759
mp 10155 1195 10760
intro 10761
gen 10762
mp 10075 10146 10763
intro 10764
dne 10765
mp 10072 1195 10766
intro 10767
gen 10768
mp 225 1195 10769
intro 10770
dne 10771
intro 10772
intro 10773
intro 10774
intro 10775
gen 10776
gen 10777
gen 10778
gen 10779
mp 846 10062 10780
intro 10781
* 620 69
= 10783 1
* 112 83
* 112 69
* 127 10786
= 10787 1
* 112 8488
* 146 148
= 1 10790
spec 10414 70 10415
refl 804
law 10793
subst 10791 804 10789 10792 10794
= 10787 4013
= 10786 1
* 17 148
= 1 10798
= 10798 1
= 10798 70
refl 8488
law 10802
subst 10801 70 9500 9624 10803
subst 10800 10005 9868 10026 10804
subst 10799 8488 9868 10805 10803
* 17 64
= 10384 1
* 1 69
= 10393 59
refl 10809
law 10811
subst 10810 69 8197 9773 10812
* 9500 5
spec 9616 5 9617
* 70 5
= 10405 9500
refl 10816
law 10818
subst 10817 70 9500 9624 10819
= 1 10405
spec 9599 5 9629
subst 10821 10816 10807 10822 10819
subst 10808 10816 10814 10820 10823
subst 10808 10814 10809 10815 10824
subst 10808 10809 9868 10813 10825
= 10786 749
refl 83
law 10828
subst 10827 59 64 9592 10829
subst 10797 10807 9868 10826 10830
subst 10797 9868 8488 10806 10831
refl 10785
law 10833
subst 10796 83 8488 10832 10834
subst 10788 10789 804 10795 10835
spec 8884 59 8885
subst 10784 10785 804 10836 10837
gen 10838
gen 10839
gen 10840
gen 10841
mp 809 10782 10842
intro 10843
spec 221 1 1195
mp 220 10845 1195
* 168 1
* 17 9497
s 10848
= 10847 10849
imp 10850 89
all 10851
imp 10852 89
s 59
* 6 10854
= 10855 796
spec 10851 10854 1195
s 64
* 193 10858
* 1 1
* 1 10860
s 10861
= 10859 10862
subst 4015 5 193 1195 4017
* 6 5
s 10865
* 5099 10866
= 10867 1
+ 10860 10861
+ 10860 10869
+ 10860 10870
+ 1 10871
+ 1 10872
+ 1 10873
+ 51 10874
+ 51 10875
* 193 193
* 193 10877
s 10878
* 6 6
* 6 10880
s 10881
= 1 10882
= 10882 1
+ 10875 51
+ 794 795
+ 794 10886
+ 794 10887
+ 5 10888
+ 5 10889
+ 5 10890
+ 51 10891
+ 10892 51
= 10893 1
+ 10874 51
+ 51 10895
+ 10891 51
+ 51 10897
= 10898 216
= 10897 1
+ 51 10873
+ 1 10901
spec 9006 10873 9008
+ 10873 51
+ 1 10904
+ 10890 51
+ 5 10906
= 10907 8
= 10906 1
+ 51 10872
+ 1 10910
spec 9006 10872 9008
+ 10872 51
+ 1 10913
+ 10889 51
+ 5 10915
= 10916 8
= 10915 1
+ 51 10871
+ 1 10919
spec 9006 10871 9008
+ 10871 51
+ 1 10922
+ 10888 51
+ 5 10924
= 10925 8
= 10924 1
+ 51 10870
+ 10860 10928
+ 794 216
+ 794 1
+ 51 10931
= 10930 10932
+ 9497 8
+ 9497 1
+ 5 10935
= 10934 10936
all 10937
spec 34 10860 1195
spec 10938 51 10939
spec 10933 10870 10940
+ 10870 51
+ 10860 10942
+ 10887 51
+ 794 10944
= 10945 10931
= 10944 1
+ 51 10869
+ 10860 10948
spec 10933 10869 10940
+ 10869 51
+ 10860 10951
+ 10886 51
+ 794 10953
= 10954 10931
= 10953 1
+ 51 10861
+ 10860 10957
spec 10933 10861 10940
+ 10861 51
+ 10860 10960
+ 795 51
+ 794 10962
= 10963 10931
+ 795 1
+ 1 795
= 10965 10966
spec 15 10861 1195
spec 10967 51 10968
refl 10961
law 10970
subst 10964 10960 10957 10969 10971
+ 10886 1
+ 794 10965
= 10973 10974
+ 9497 5
+ 10976 1
= 10977 10934
all 10978
spec 23 10860 1195
spec 10979 10861 10980
spec 10975 51 10981
subst 10956 10961 10958 10972 10982
subst 10956 10958 10948 10959 10983
refl 10952
law 10985
subst 10955 10951 10948 10984 10986
+ 10887 1
+ 794 10973
= 10988 10989
spec 10979 10869 10980
spec 10990 51 10991
subst 10947 10952 10949 10987 10992
subst 10947 10949 10928 10950 10993
refl 10943
law 10995
subst 10946 10942 10928 10994 10996
+ 10888 1
+ 794 10988
= 10998 10999
spec 10979 10870 10980
spec 11000 51 11001
subst 10927 10943 10929 10997 11002
subst 10927 10929 10919 10941 11003
refl 10923
law 11005
subst 10926 10922 10919 11004 11006
+ 10889 1
+ 5 10998
= 11008 11009
spec 22 10871 7521
spec 11010 51 11011
subst 10918 10923 10920 11007 11012
subst 10918 10920 10910 10921 11013
refl 10914
law 11015
subst 10917 10913 10910 11014 11016
+ 10890 1
+ 5 11008
= 11018 11019
spec 22 10872 7521
spec 11020 51 11021
subst 10909 10914 10911 11017 11022
subst 10909 10911 10901 10912 11023
refl 10905
law 11025
subst 10908 10904 10901 11024 11026
+ 10891 1
+ 5 11018
= 11028 11029
spec 22 10873 7521
spec 11030 51 11031
subst 10900 10905 10902 11027 11032
subst 10900 10902 10875 10903 11033
refl 10896
law 11035
subst 10899 10895 10875 11034 11036
+ 10892 1
+ 51 11028
= 11038 11039
spec 9547 10874 9548
spec 11040 51 11041
subst 10894 10896 10876 11037 11042
s 10875
= 1 10893
+ 10875 0
s 11046
+ 10892 0
s 11048
= 11049 193
add0 10875
law 11051
refl 11047
law 11053
subst 11050 11046 10875 11052 11054
addS 10875 0
law 11056
subst 10894 11047 11044 11055 11057
refl 10885
law 11059
subst 11045 10885 11044 11058 11060
= 10882 193
= 10881 1
+ 1 10860
+ 1 11064
+ 51 11065
* 216 11066
+ 5 794
+ 5 11068
+ 51 11069
* 1836 11070
= 11071 1
+ 1 10870
+ 11066 11073
+ 5 10887
+ 11070 11075
= 11076 1
+ 11065 11073
+ 51 11078
+ 11069 11075
+ 51 11080
= 11081 216
= 11080 1
+ 11064 11073
+ 1 11084
+ 11068 11075
+ 5 11086
= 11087 8
= 11086 1
+ 10860 11073
+ 1 11090
+ 794 11075
+ 5 11092
= 11093 8
+ 794 8
+ 5 10931
= 11095 11096
spec 10938 1 10939
spec 11097 10870 11098
refl 11091
law 11100
subst 11094 11090 10872 11099 11101
+ 11068 1
= 11103 11096
spec 22 10860 7521
spec 11104 11073 11105
subst 11089 11091 10873 11102 11106
refl 11085
law 11108
subst 11088 11084 10873 11107 11109
+ 11069 1
+ 5 11103
= 11111 11112
spec 22 11064 7521
spec 11113 11073 11114
subst 11083 11085 10874 11110 11115
refl 11079
law 11117
subst 11082 11078 10874 11116 11118
+ 11070 1
+ 51 11111
= 11120 11121
spec 9547 11065 9548
spec 11122 11073 11123
subst 11077 11079 10875 11119 11124
* 51 11066
* 1 11066
+ 11126 11127
* 51 11070
* 5 11070
+ 11129 11130
= 11131 1
+ 11066 11127
+ 11070 11130
= 11134 11120
= 11130 1
* 1 11065
+ 52 11137
* 5 11069
+ 7573 11139
= 11140 1
+ 1 11137
+ 5 11139
= 11143 8
= 11139 1
* 1 11064
+ 10860 11146
* 5 11068
+ 794 11148
= 11149 10931
* 5 8
+ 794 59
= 11151 11152
spec 73 1 7626
spec 11153 10860 11154
refl 11147
law 11156
subst 11150 11146 10869 11155 11157
spec 11153 11064 11154
subst 11145 11147 10870 11158 11159
refl 11142
law 11161
subst 11144 11137 10870 11160 11162
+ 1 11139
= 11140 11164
refl 11138
law 11166
subst 11165 52 1 7634 11167
subst 11141 11142 11073 11163 11168
spec 7641 11065 7642
subst 11136 11138 11073 11169 11170
refl 11133
law 11172
subst 11135 11127 11073 11171 11173
+ 1 11130
= 11131 11175
= 11129 1
* 51 11065
+ 9672 11178
* 51 11069
+ 9672 11180
= 11181 1
+ 51 11178
+ 51 11180
= 11184 216
= 11180 1
* 51 11064
+ 55 11187
* 51 11068
+ 350 11189
= 11190 1
+ 1 11187
+ 5 11189
= 11193 8
= 11189 1
* 51 10860
+ 55 11196
* 51 794
+ 350 11198
= 11199 1
+ 1 11196
+ 5 11198
= 11202 8
spec 56 10860 1195
refl 11201
law 11205
subst 11203 11196 10860 11204 11206
+ 1 11198
= 11199 11208
refl 11197
law 11210
subst 11209 55 1 1632 11211
subst 11200 11201 11064 11207 11212
spec 8974 1 8975
spec 8973 10860 11214
subst 11195 11197 11064 11213 11215
refl 11192
law 11217
subst 11194 11187 11064 11216 11218
+ 1 11189
= 11190 11220
refl 11188
law 11222
subst 11221 55 1 1632 11223
subst 11191 11192 11065 11219 11224
spec 8973 11064 11214
subst 11186 11188 11065 11225 11226
refl 11183
law 11228
subst 11185 11178 11065 11227 11229
+ 1 11180
= 11181 11231
refl 11179
law 11233
subst 11232 9672 51 9687 11234
subst 11182 11183 11066 11230 11235
spec 9694 11065 9695
subst 11177 11179 11066 11236 11237
refl 11128
law 11239
subst 11176 11126 11066 11238 11240
subst 11132 11133 11074 11174 11241
spec 1853 11066 1856
subst 11072 11128 11074 11242 11243
subst 11072 11074 10875 11125 11244
* 216 10877
* 1836 10880
= 11247 1851
= 10880 1
* 216 216
* 1836 1836
= 11251 1
+ 216 11064
spec 9546 11064 10133
* 1 216
+ 9692 11255
* 51 1836
* 5 1836
+ 11257 11258
= 11259 1
+ 216 11255
+ 1836 11258
= 11262 9545
= 11258 1
+ 52 10860
+ 7573 794
+ 1 794
= 11266 11267
refl 11265
law 11269
subst 11268 52 1 7634 11270
spec 7641 1 7642
subst 11264 11265 11064 11271 11272
refl 11261
law 11274
subst 11263 11255 11064 11273 11275
+ 1 11258
= 11259 11277
= 11257 1
+ 9672 350
= 11280 1
+ 51 55
+ 51 350
= 11283 216
refl 11282
law 11285
subst 11284 55 1 1632 11286
+ 1 350
= 11280 11288
refl 9693
law 11290
subst 11289 9672 51 9687 11291
subst 11281 11282 216 11287 11292
spec 9694 1 9695
subst 11279 9693 216 11293 11294
refl 11256
law 11296
subst 11278 9692 216 11295 11297
subst 11260 11261 11253 11276 11298
spec 1853 216 1856
subst 11252 11256 11253 11299 11300
subst 11252 11253 11066 11254 11301
* 216 193
* 1836 6
= 11304 1851
refl 11303
law 11306
subst 11305 193 216 1884 11307
= 10880 2042
refl 10877
law 11310
subst 11309 193 216 1884 11311
subst 11249 11303 11250 11308 11312
subst 11249 11250 11066 11302 11313
refl 11246
law 11315
subst 11248 10877 11066 11314 11316
* 1 10880
= 10881 11318
refl 10878
law 11320
subst 11319 193 216 1884 11321
subst 11063 11246 11067 11317 11322
subst 11063 11067 10875 11245 11323
refl 10879
law 11325
subst 11062 10878 10875 11324 11326
subst 10884 11044 10885 11061 11327
subst 10884 10885 10876 11043 11328
subst 10883 10879 10876 11329 11326
+ 51 216
+ 51 11064
* 11331 11332
+ 51 1836
+ 51 11068
* 11334 11335
= 11336 1
+ 1 11073
+ 51 11338
+ 11332 11339
+ 5 11075
+ 51 11341
+ 11335 11342
= 11343 1
+ 11064 11339
+ 51 11345
+ 11068 11342
+ 51 11347
= 11348 216
= 11347 1
+ 10860 11339
+ 1 11351
+ 794 11342
+ 5 11353
= 11354 8
= 11353 1
+ 10860 11338
+ 51 11357
+ 794 11341
+ 51 11359
= 11360 216
= 11359 1
spec 11097 11073 11098
subst 11362 11091 10873 11102 11363
refl 11358
law 11365
subst 11361 11357 10873 11364 11366
spec 10933 11338 10940
subst 11356 11358 10901 11367 11368
refl 11352
law 11370
subst 11355 11351 10901 11369 11371
spec 11104 11339 11105
subst 11350 11352 10902 11372 11373
subst 11350 10902 10875 10903 11374
refl 11346
law 11376
subst 11349 11345 10875 11375 11377
+ 11335 1
+ 51 11103
= 11379 11380
spec 9547 11064 9548
spec 11381 11339 11382
subst 11344 11346 10876 11378 11383
* 51 11332
* 216 11332
+ 11385 11386
* 51 11335
* 1836 11335
+ 11388 11389
= 11390 1
+ 11332 11386
+ 11335 11389
= 11393 11379
= 11389 1
+ 1 10869
+ 11332 11396
+ 5 10886
+ 11335 11398
= 11399 1
+ 11064 11396
+ 51 11401
+ 11068 11398
+ 51 11403
= 11404 216
= 11403 1
+ 10860 11396
+ 1 11407
+ 794 11398
+ 5 11409
= 11410 8
spec 11097 10869 11098
refl 11408
law 11413
subst 11411 11407 11073 11412 11414
spec 11104 11396 11105
subst 11406 11408 11338 11415 11416
refl 11402
law 11418
subst 11405 11401 11338 11417 11419
spec 11381 11396 11382
subst 11400 11402 11339 11420 11421
* 1 11332
+ 11385 11423
* 5 11335
+ 11388 11425
= 11426 1
+ 11332 11423
+ 11335 11425
= 11429 11379
= 11425 1
+ 52 11146
+ 7573 11148
= 11433 1
+ 1 11146
+ 5 11148
= 11436 8
refl 11435
law 11438
subst 11437 11146 10869 11155 11439
+ 1 11148
= 11433 11441
refl 11432
law 11443
subst 11442 52 1 7634 11444
subst 11434 11435 11396 11440 11445
spec 7641 11064 7642
subst 11431 11432 11396 11446 11447
refl 11428
law 11449
subst 11430 11423 11396 11448 11450
+ 1 11425
= 11426 11452
= 11388 1
+ 9672 11187
+ 9672 11189
= 11456 1
+ 51 11187
+ 51 11189
= 11459 216
refl 11458
law 11461
subst 11460 11187 11064 11216 11462
= 11456 11220
refl 11455
law 11465
subst 11464 9672 51 9687 11466
subst 11457 11458 11332 11463 11467
spec 9694 11064 9695
subst 11454 11455 11332 11468 11469
refl 11424
law 11471
subst 11453 11385 11332 11470 11472
subst 11427 11428 11397 11451 11473
spec 1853 11332 1856
subst 11395 11424 11397 11474 11475
subst 11395 11397 11339 11422 11476
refl 11392
law 11478
subst 11394 11386 11339 11477 11479
+ 1 11389
= 11390 11481
refl 11387
law 11483
subst 11482 11385 11332 11470 11484
subst 11391 11392 11340 11480 11485
* 11334 1
+ 55 1851
= 11487 11488
spec 1854 216 1855
spec 11489 11332 11490
subst 11337 11387 11340 11486 11491
subst 11337 11340 10876 11384 11492
* 193 1
s 11494
* 11331 11495
* 11334 10866
= 11497 11487
= 10866 1
+ 11064 51
+ 11068 51
= 11501 1
+ 51 10860
+ 1 11503
spec 9006 10860 9008
+ 10860 51
+ 1 11506
+ 794 51
+ 5 11508
= 11509 8
= 10931 11267
spec 15 10860 1195
spec 11511 51 11512
refl 11507
law 11514
subst 11510 11506 11503 11513 11515
spec 11104 51 11105
subst 11502 11507 11504 11516 11517
subst 11502 11504 11332 11505 11518
s 11064
= 1 11501
+ 11064 0
s 11522
+ 11068 0
s 11524
= 11525 193
add0 11064
law 11527
refl 11523
law 11529
subst 11526 11522 11064 11528 11530
addS 11064 0
law 11532
subst 11502 11523 11520 11531 11533
refl 11500
law 11535
subst 11521 11500 11520 11534 11536
= 10866 193
= 10865 1
* 216 1
* 1836 5
= 11541 1
+ 55 10860
+ 350 794
= 11544 11267
refl 11543
law 11546
subst 11545 55 1 1632 11547
spec 1853 1 1856
subst 11542 11543 11064 11548 11549
= 10865 64
refl 11494
law 11552
subst 11551 193 216 1884 11553
subst 11539 11540 11064 11550 11554
refl 11495
law 11556
subst 11538 11494 11064 11555 11557
subst 11499 11520 11500 11537 11558
subst 11499 11500 11332 11519 11559
refl 11496
law 11561
subst 11498 11495 11332 11560 11562
* 1 10866
= 10867 11564
s 193
= 5099 1
+ 216 51
+ 1836 51
= 11569 1
+ 51 1862
+ 51 1865
= 11572 216
refl 11571
law 11574
subst 11573 1862 216 1864 11575
spec 9546 51 10133
subst 11570 11571 11331 11576 11577
s 216
= 1 11569
+ 216 0
s 11581
+ 1836 0
s 11583
= 11584 193
add0 216
law 11586
refl 11582
law 11588
subst 11585 11581 216 11587 11589
addS 216 0
law 11591
subst 11570 11582 11579 11590 11592
refl 11568
law 11594
subst 11580 11568 11579 11593 11595
= 5099 193
refl 11566
law 11598
subst 11597 193 216 1884 11599
subst 11567 11579 11568 11596 11600
subst 11567 11568 11331 11578 11601
* 11566 11495
refl 11603
law 11604
subst 11565 11566 11331 11602 11605
subst 10868 11496 11333 11563 11606
subst 10868 11333 10876 11493 11607
subst 10868 10876 10879 11330 11608
subst 10863 193 5 10864 11609
mp 10856 10857 11610
intro 11611
mp 10853 1195 11612
intro 11613
gen 11614
mp 196 10846 11615
intro 11616
dne 11617
intro 11618
gen 11619
mp 802 10844 11620
intro 11621
= 8 253
imp 11623 89
all 11624
imp 11625 89
imp 11626 779
imp 220 11627
all 11628
imp 11629 783
imp 11630 89
imp 11631 89
imp 220 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 791 11637
all 11638
= 8 0
imp 11640 89
all 11641
imp 11642 89
imp 11643 779
imp 220 11644
all 11645
imp 11646 200
imp 11647 89
imp 11648 89
imp 220 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
ind 791
= 59 168
imp 11656 89
all 11657
imp 11658 89
imp 11643 11659
imp 220 11660
all 11661
imp 102 89
imp 11662 11663
imp 11664 89
imp 11665 89
imp 425 11666
imp 11667 89
spec 11652 193 1195
mp 425 1195 10077
= 216 0
imp 11671 89
all 11672
imp 11673 89
spec 181 0 1195
imp 108 220
imp 569 11676
all 11677
spec 125 51 1195
spec 11678 1 11679
spec 11677 0 11680
mp 220 11681 1195
mp 11643 11682 1195
mp 11674 11675 11683
intro 11684
dne 11685
intro 11686
intro 11687
gen 11688
mp 11662 1195 11689
mp 102 11690 6873
intro 11691
mp 11665 11670 11692
intro 11693
mp 11668 11669 11694
intro 11695
mp 11654 11655 11696
= 8 230
imp 11698 89
all 11699
imp 11700 89
imp 11701 779
imp 220 11702
all 11703
imp 981 89
imp 11704 11705
imp 11706 89
imp 11707 89
imp 220 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
* 5 168
= 216 11714
imp 11715 89
all 11716
imp 11717 89
* 17 253
= 59 11719
imp 11720 89
all 11721
imp 11722 89
imp 11626 11723
imp 220 11724
all 11725
= 113 11714
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11726 11731
imp 11732 89
imp 11733 89
imp 11718 11734
imp 11735 89
spec 11711 2042 1195
= 216 168
imp 11738 89
all 11739
imp 11740 89
spec 576 1 1195
spec 575 6 11742
mp 220 11743 1195
spec 425 5 1195
mp 11741 11744 11745
mp 11718 1195 11746
= 1 168
imp 11748 89
= 70 112
imp 11750 89
all 11751
imp 11752 89
= 70 148
imp 11754 89
all 11755
imp 11756 89
imp 11753 11757
spec 760 1 1195
spec 759 5 11759
spec 11758 168 11760
imp 817 861
imp 220 11762
spec 11763 1 1195
mp 220 11764 1195
spec 762 17 9379
spec 209 168 9377
mp 11626 11767 1195
mp 11749 11768 1195
mp 270 11766 11769
mp 775 11765 11770
mp 779 11761 11771
mp 11723 1195 11772
intro 11773
= 64 11714
spec 11721 5 1195
= 9500 11719
subst 3680 1 168 1195 3700
* 1 253
= 258 11779
spec 66 168 1195
spec 11780 5 11781
subst 11777 168 1 11778 11782
mp 11775 11776 11783
intro 11784
mp 11723 1195 11785
intro 11786
mp 11749 11774 11787
intro 11788
dne 11789
intro 11790
intro 11791
gen 11792
mp 11726 1195 11793
= 8 11714
imp 11795 89
all 11796
imp 11797 89
spec 5981 1 5982
spec 7048 2042 11799
mp 121 11800 1195
spec 770 1 1195
spec 769 6 11802
mp 11741 11803 11745
mp 11798 11801 11804
mp 11730 11794 11805
intro 11806
mp 11733 11747 11807
intro 11808
mp 11736 11737 11809
intro 11810
intro 11811
mp 121 1195 1195
intro 11813
intro 11814
mp 784 1195 11815
intro 11816
dne 11817
mp 121 11812 11818
intro 11819
mp 782 1195 1195
intro 11821
intro 11822
mp 784 1195 11823
intro 11824
dne 11825
mp 782 11820 11826
intro 11827
mp 785 1195 1195
intro 11829
intro 11830
mp 787 1195 11831
intro 11832
dne 11833
mp 785 11828 11834
intro 11835
mp 787 1195 6161
intro 11837
dne 11838
mp 220 11836 11839
intro 11840
mp 788 11841 1195
mp 11713 1195 11842
intro 11843
gen 11844
mp 790 1195 11845
intro 11846
dne 11847
intro 11848
gen 11849
mp 11639 11697 11850
gen 11851
mp 793 11622 11852
intro 11853
+ 7576 1
= 11855 69
imp 11856 89
all 11857
imp 11858 89
= 25 7576
imp 11860 89
all 11861
imp 11862 89
= 113 8378
imp 11864 89
all 11865
imp 11866 89
+ 8378 1
= 11868 5
imp 11869 89
all 11870
imp 11871 89
imp 11872 121
imp 11867 11873
spec 7049 7573 7050
spec 11874 59 11875
= 5 7573
imp 637 121
spec 110 5 1195
spec 11878 7573 11879
= 1 7576
refl 7573
law 11882
subst 11881 7573 5 3702 11883
mp 11877 11880 11884
mp 11863 11876 11885
= 11868 148
imp 11887 89
all 11888
imp 11889 89
imp 220 11890
imp 9195 11891
= 147 630
imp 11893 89
all 11894
imp 11895 89
imp 108 11896
imp 7094 11897
all 11898
= 1653 112
imp 11900 89
all 11901
imp 11902 89
= 1369 148
imp 11904 89
all 11905
imp 11906 89
imp 108 11907
imp 11903 11908
all 11909
all 11910
spec 157 5 1195
spec 11911 5 11912
spec 11899 51 11913
spec 11892 1 11914
mp 6196 11915 6198
mp 220 11916 1195
mp 11859 11886 11917
intro 11918
gen 11919
gen 11920
mp 771 11854 11921
intro 11922
+ 4125 1
= 11924 1865
imp 11925 89
all 11926
imp 11927 89
= 4180 18
imp 11929 89
all 11930
imp 11931 89
imp 11932 7046
all 11933
spec 166 5 1195
spec 11934 1 11935
spec 164 51 11936
= 169 1865
imp 11938 89
all 11939
imp 11940 89
= 11924 168
imp 11942 89
all 11943
imp 11944 89
+ 4130 1
= 11946 253
imp 11947 89
all 11948
imp 11949 89
= 11946 5
imp 11951 89
all 11952
imp 11953 89
imp 4838 11954
imp 11950 11955
+ 4167 1
= 11957 17
imp 11958 89
all 11959
imp 11960 89
= 11957 5
imp 11962 89
all 11963
imp 11964 89
imp 108 11965
imp 11961 11966
all 11967
spec 125 1865 1195
spec 11968 6 11969
spec 11956 1862 11970
= 1865 6
imp 10113 11954
spec 110 1865 1195
spec 11973 6 11974
refl 6
law 11976
subst 11748 6 1836 10126 11977
subst 10113 1836 6 11978 10111
mp 11972 11975 11979
mp 11945 11971 11980
= 7 1865
imp 11982 89
all 11983
imp 11984 89
= 393 168
imp 11986 89
all 11987
imp 11988 89
imp 186 4838
imp 11989 11990
spec 6259 193 6260
spec 11991 1862 11992
mp 173 11993 1195
= 193 1862
imp 1861 186
spec 110 193 1195
spec 11996 1862 11997
subst 1866 1862 216 1864 1882
subst 1861 216 1862 11999 1884
mp 11995 11998 12000
mp 11985 11994 12001
mp 11941 11981 12002
mp 11928 11937 12003
intro 12004
gen 12005
gen 12006
mp 764 11923 12007
intro 12008
= 4013 660
imp 12010 89
all 12011
imp 12012 89
* 112 64
= 12014 69
spec 12011 64 1195
* 127 8197
= 12017 1
* 749 5
* 630 17
= 12020 9500
refl 12019
law 12022
subst 12021 749 17 1195 12023
= 1 12020
spec 2521 5 4047
subst 12025 12019 12014 12026 12023
subst 12018 12019 69 12024 12027
mp 12015 12016 12028
intro 12029
mp 12013 1195 12030
intro 12031
gen 12032
mp 752 1195 12033
intro 12034
dne 12035
intro 12036
gen 12037
gen 12038
gen 12039
mp 761 12009 12040
intro 12041
= 231 3792
imp 12043 89
all 12044
imp 12045 89
+ 3797 127
= 17 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12046 12052
imp 12053 89
imp 12054 89
imp 4447 12055
imp 12056 89
imp 12057 89
imp 364 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 4447 3806
imp 12067 89
imp 12068 89
imp 364 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 104
imp 12066 12078
all 12079
all 12080
imp 746 12081
all 12082
imp 368 471
all 12084
all 12085
= 231 351
imp 12087 89
all 12088
imp 12089 89
+ 356 127
= 17 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 12090 12096
imp 12097 89
imp 12098 89
imp 12086 12099
imp 12100 89
imp 12101 89
imp 364 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12086 406
imp 12111 89
imp 12112 89
imp 364 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 104
imp 12110 12122
all 12123
all 12124
ind 746
imp 3598 418
spec 420 17 1195
spec 12127 1 12128
mp 12121 12129 1195
subst 3680 1 51 12130 3700
spec 12127 5 12128
mp 12110 12132 1195
subst 637 51 1 12131 12133
intro 12134
intro 12135
gen 12136
gen 12137
mp 12125 12126 12138
imp 3821 1130
all 12140
all 12141
imp 12142 3856
imp 12143 89
imp 12144 89
imp 364 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
= 17 4034
imp 12154 89
imp 12153 12155
imp 12156 89
imp 12157 89
all 12158
= 393 4487
imp 12160 89
all 12161
imp 12162 89
+ 4492 112
= 17 12164
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 12163 12169
imp 12170 89
imp 12171 89
imp 4481 12172
imp 12173 89
imp 12174 89
imp 364 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 6013 3762
all 12184
all 12185
= 393 5996
imp 12187 89
all 12188
imp 12189 89
+ 6001 112
= 17 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
imp 12198 89
imp 12186 12199
imp 12200 89
imp 12201 89
imp 364 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12210 3778
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12183 12215
imp 454 3762
all 12217
all 12218
imp 12219 491
imp 12220 89
imp 12221 89
imp 364 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 506 3837
all 12231
all 12232
imp 12233 542
imp 12234 89
imp 12235 89
imp 364 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 3869
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12230 12249
all 12250
spec 564 112 1195
spec 12251 17 12252
spec 12216 5 12253
mp 12066 12254 1195
= 17 1740
imp 12256 89
imp 12210 12257
imp 12258 89
imp 12259 89
all 12260
= 231 4487
imp 12262 89
all 12263
imp 12264 89
+ 4492 127
= 17 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
imp 12273 89
imp 4481 12274
imp 12275 89
imp 12276 89
imp 364 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 4553 89
imp 4600 12286
imp 12287 89
imp 12288 89
imp 364 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 4884 3837
all 12298
all 12299
* 2825 5
s 12301
= 393 12302
imp 12303 89
all 12304
imp 12305 89
* 1 12302
+ 12307 112
= 17 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12306 12313
imp 12314 89
imp 12315 89
imp 12300 12316
imp 12317 89
imp 12318 89
imp 364 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 3869
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 12297 12332
spec 3927 112 3928
spec 12333 5 12334
mp 12285 12335 1195
= 112 17
= 2513 1
mp 12256 1195 1195
intro 12339
intro 12340
mp 12258 1195 12341
intro 12342
dne 12343
subst 1463 17 1740 12344 1465
= 2513 1734
= 231 5996
imp 12347 89
all 12348
imp 12349 89
+ 6001 127
= 17 12351
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 12350 12356
imp 12357 89
imp 12358 89
imp 12186 12359
imp 12360 89
imp 12361 89
imp 364 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
= 3074 12302
imp 12371 89
all 12372
imp 12373 89
+ 12307 232
= 17 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
imp 12382 89
imp 12300 12383
imp 12384 89
imp 12385 89
imp 364 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12327 637
imp 12394 12395
= 169 1258
imp 12397 89
all 12398
imp 12399 89
imp 12400 3904
all 12401
all 12402
* 2433 5
s 12404
= 231 12405
imp 12406 89
all 12407
imp 12408 89
* 1 12405
+ 12410 127
= 17 12411
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 12409 12416
imp 12417 89
imp 12418 89
imp 12403 12419
imp 12420 89
imp 12421 89
imp 364 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
= 393 12405
imp 12431 89
all 12432
imp 12433 89
+ 12410 112
= 17 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12434 12440
imp 12441 89
imp 12442 89
imp 12403 12443
imp 12444 89
imp 12445 89
imp 364 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 104
imp 12430 12455
all 12456
spec 12457 5 1195
spec 12396 1 12458
= 112 7414
imp 12460 89
imp 12370 12461
mp 12370 1195 1195
intro 12463
intro 12464
mp 12462 1195 12465
intro 12466
dne 12467
mp 12370 12459 12468
mp 12210 1195 1195
intro 12470
intro 12471
mp 12258 1195 12472
intro 12473
dne 12474
mp 12210 12469 12475
refl 7414
law 12477
subst 12346 5 1 12476 12478
subst 12338 1740 17 12345 12479
mp 12460 1195 1195
intro 12481
intro 12482
mp 12462 1195 12483
intro 12484
dne 12485
subst 1662 7414 17 12480 12486
mp 12337 1195 12487
intro 12488
gen 12489
mp 12261 12336 12490
intro 12491
dne 12492
mp 37 1195 12493
intro 12494
gen 12495
mp 12159 12255 12496
intro 12497
dne 12498
intro 12499
intro 12500
gen 12501
gen 12502
intro 12503
gen 12504
mp 12083 12139 12505
gen 12506
mp 748 12042 12507
intro 12508
mp 710 1195 1195
intro 12510
intro 12511
mp 713 1195 12512
intro 12513
dne 12514
mp 709 12515 1195
intro 12516
intro 12517
gen 12518
gen 12519
gen 12520
mp 718 12509 12521
intro 12522
= 0 17
= 0 1
imp 12525 89
imp 220 12526
spec 189 0 1195
spec 12527 17 12528
imp 186 220
imp 11741 12530
spec 11678 193 11679
spec 12531 17 12532
imp 97 425
spec 175 0 1195
spec 12534 1 12535
mp 97 12536 9155
mp 425 12533 12537
mp 695 1195 1195
intro 12539
intro 12540
mp 699 1195 12541
intro 12542
dne 12543
mp 695 12538 12544
mp 655 12529 12545
subst 1463 17 0 1195 1465
mp 12524 12546 12547
intro 12548
dne 12549
intro 12550
mp 651 1195 12551
spec 666 1 1195
mp 700 12553 1195
intro 12554
intro 12555
mp 669 12552 12556
intro 12557
intro 12558
gen 12559
gen 12560
gen 12561
gen 12562
mp 705 12523 12563
intro 12564
imp 649 89
mp 669 1195 1195
intro 12567
intro 12568
mp 671 1195 12569
intro 12570
dne 12571
imp 12524 89
imp 12526 220
imp 97 12574
spec 210 0 1195
spec 12575 17 12576
spec 97 17 1195
mp 2247 12577 12578
refl 0
law 12580
subst 191 0 17 1195 12581
mp 649 1195 12582
intro 12583
mp 12573 12579 12584
mp 655 12572 12585
= 147 232
imp 12587 89
imp 629 12588
imp 12589 89
imp 12590 89
all 12591
imp 1331 650
imp 12592 89
imp 813 12594
imp 12595 89
imp 12593 12596
mp 12595 1195 1195
intro 12598
intro 12599
mp 12597 1195 12600
intro 12601
dne 12602
= 0 112
imp 12604 89
= 2 127
imp 12606 89
all 12607
imp 12608 89
spec 12575 112 12576
spec 97 112 1195
mp 12609 12610 12611
subst 191 0 112 1195 12581
mp 1331 1195 12613
intro 12614
mp 12605 12612 12615
mp 813 12603 12616
imp 12337 187
+ 620 5
= 12619 232
imp 12620 89
imp 933 12621
imp 12622 89
= 393 369
imp 12624 89
all 12625
imp 12626 89
* 232 127
+ 12628 17
= 12629 369
imp 12630 89
imp 12627 12631
imp 12632 89
+ 1153 1
= 12634 369
imp 12635 89
imp 1367 12636
imp 12637 89
= 127 112
imp 12639 638
imp 12640 89
imp 12638 12641
imp 12633 12642
= 231 455
imp 12644 89
all 12645
imp 12646 89
* 369 232
+ 12648 112
= 12649 455
imp 12650 89
imp 12647 12651
imp 12652 89
= 7 455
imp 12654 89
all 12655
imp 12656 89
+ 1985 1
= 12658 455
imp 12659 89
imp 12657 12660
imp 12661 89
= 112 1
imp 12663 89
imp 1315 12664
imp 12665 89
imp 12662 12666
imp 12653 12667
all 12668
* 455 369
+ 12670 17
= 12671 507
imp 12672 89
imp 6040 12673
imp 12674 89
= 7 507
imp 12676 89
all 12677
imp 12678 89
+ 2009 1
= 12680 507
imp 12681 89
imp 12679 12682
imp 12683 89
= 369 5
imp 12685 638
imp 12686 89
imp 12684 12687
imp 12675 12688
all 12689
all 12690
* 507 112
+ 12692 17
= 12693 1049
imp 12694 89
imp 4851 12695
imp 12696 89
= 7 1049
imp 12698 89
all 12699
imp 12700 89
+ 2540 1
= 12702 1049
imp 12703 89
imp 12701 12704
imp 12705 89
imp 12706 640
imp 12697 12707
all 12708
all 12709
all 12710
= 621 1221
imp 12712 89
imp 619 12713
imp 12714 89
= 631 1221
imp 12716 89
imp 629 12717
imp 12718 89
imp 12719 640
imp 12715 12720
all 12721
all 12722
all 12723
all 12724
spec 647 232 1195
spec 12725 127 12726
spec 12711 112 12727
spec 12691 5 12728
spec 12669 17 12729
spec 12643 1 12730
mp 12623 12731 1195
mp 12590 12732 1195
mp 12337 1195 1195
intro 12734
intro 12735
mp 12618 12733 12736
intro 12737
dne 12738
intro 12739
mp 12587 1195 1195
intro 12741
intro 12742
mp 12589 1195 12743
intro 12744
dne 12745
mp 12587 12740 12746
intro 12747
mp 629 1195 1195
intro 12749
intro 12750
mp 12589 1195 12751
intro 12752
dne 12753
mp 629 12748 12754
intro 12755
mp 12590 12756 1195
mp 12337 1195 12757
intro 12758
gen 12759
mp 12592 12617 12760
intro 12761
dne 12762
intro 12763
mp 662 1195 1195
intro 12765
intro 12766
mp 664 1195 12767
intro 12768
dne 12769
mp 662 12764 12770
intro 12771
mp 659 1195 1195
intro 12773
intro 12774
mp 664 1195 12775
intro 12776
dne 12777
mp 659 12772 12778
intro 12779
mp 665 12780 1195
mp 37 1195 12781
intro 12782
gen 12783
mp 667 12586 12784
intro 12785
dne 12786
mp 104 1195 12787
intro 12788
mp 673 1195 1195
intro 12790
intro 12791
mp 684 1195 12792
intro 12793
dne 12794
mp 649 12795 1195
subst 3680 1 0 12796 3700
mp 651 1195 1195
intro 12798
intro 12799
mp 671 1195 12800
intro 12801
dne 12802
mp 649 12803 1195
subst 637 0 1 12797 12804
mp 104 1195 12805
intro 12806
mp 12566 12789 12807
intro 12808
dne 12809
intro 12810
intro 12811
gen 12812
gen 12813
gen 12814
gen 12815
mp 691 12565 12816
intro 12817
= 232 193
imp 12819 89
all 12820
spec 221 127 1195
imp 6256 220
imp 7102 12823
spec 11678 168 11679
spec 12824 127 12825
spec 12534 17 12535
mp 2247 12827 12578
mp 7098 12826 12828
mp 619 1195 1195
intro 12830
intro 12831
mp 624 1195 12832
intro 12833
dne 12834
mp 619 12829 12835
mp 1363 12822 12836
= 127 17
imp 636 89
imp 12838 12839
imp 12840 89
= 231 6
imp 12842 89
all 12843
imp 12844 89
* 193 127
+ 12846 112
= 12847 369
imp 12848 89
imp 12845 12849
imp 12850 89
* 193 17
+ 12852 5
= 12853 369
imp 12854 89
imp 173 12855
imp 12856 89
imp 5872 2879
imp 5718 12858
spec 214 127 1195
spec 12859 17 12860
+ 9129 17
= 12862 455
+ 58 127
= 12864 455
imp 12865 817
imp 12863 12866
imp 11989 12867
= 231 253
imp 12869 89
all 12870
imp 12871 89
+ 10345 112
= 12873 507
+ 10847 232
= 12875 507
imp 12876 204
imp 12874 12877
imp 12872 12878
all 12879
= 3074 230
imp 12881 89
all 12882
imp 12883 89
+ 2981 127
= 12885 1049
= 259 1049
imp 12887 204
imp 12886 12888
imp 12884 12889
all 12890
all 12891
= 239 1221
= 242 1221
imp 12894 204
imp 12893 12895
imp 237 12896
all 12897
all 12898
all 12899
= 239 1258
= 242 1258
imp 12902 204
imp 12901 12903
imp 237 12904
all 12905
all 12906
all 12907
all 12908
spec 251 369 1195
spec 12909 1 12910
spec 12900 5 12911
spec 12892 112 12912
spec 12880 17 12913
spec 12868 127 12914
mp 173 12915 1195
mp 12854 12916 1195
mp 12848 12917 1195
mp 11903 12861 12918
= 3074 168
imp 12920 89
all 12921
imp 12922 89
+ 6926 127
= 12924 455
+ 58 17
= 12926 455
imp 12927 5872
imp 12925 12928
imp 12923 12929
= 5994 253
imp 12931 89
all 12932
imp 12933 89
+ 10345 232
= 12935 507
+ 10847 112
= 12937 507
imp 12938 204
imp 12936 12939
imp 12934 12940
all 12941
= 2793 230
imp 12943 89
all 12944
imp 12945 89
+ 2981 369
= 12947 1049
imp 12948 12888
imp 12946 12949
all 12950
all 12951
spec 12900 112 12911
spec 12952 5 12953
spec 12942 127 12954
spec 12930 17 12955
mp 12845 12956 1195
mp 12848 12957 1195
mp 12854 12958 1195
mp 7040 12919 12959
mp 12838 1195 12960
+ 12846 5
= 12847 12962
= 7525 42
imp 12964 12838
= 4105 13
imp 12966 1315
all 12967
spec 46 112 1195
spec 12968 5 12969
spec 12965 12846 12970
= 12924 1
= 12862 12926
subst 6903 127 17 12960 6905
refl 12853
law 12975
subst 12973 17 127 12974 12976
= 1 12862
subst 12978 12853 369 1195 12976
subst 5186 12853 12962 12977 12979
subst 12972 369 12962 12980 1195
mp 12963 12971 12981
mp 636 12961 12982
intro 12983
intro 12984
mp 12854 1195 1195
intro 12986
intro 12987
mp 12856 1195 12988
intro 12989
dne 12990
mp 12854 12985 12991
intro 12992
mp 173 1195 1195
intro 12994
intro 12995
mp 12856 1195 12996
intro 12997
dne 12998
mp 173 12993 12999
intro 13000
+ 554 17
= 13002 455
imp 13003 89
imp 4838 13004
imp 13005 89
subst 13006 232 193 1195 1195
mp 12857 13001 13007
intro 13008
mp 12848 1195 1195
intro 13010
intro 13011
mp 12850 1195 13012
intro 13013
dne 13014
mp 12848 13009 13015
intro 13016
mp 12845 1195 1195
intro 13018
intro 13019
mp 12850 1195 13020
intro 13021
dne 13022
mp 12845 13017 13023
intro 13024
= 3074 5
imp 13026 89
all 13027
imp 13028 89
+ 1740 127
= 13030 455
imp 13031 89
imp 13029 13032
imp 13033 89
subst 13034 232 193 1195 1195
mp 12851 13025 13035
mp 12841 1195 13036
intro 13037
gen 13038
mp 12821 12837 13039
intro 13040
dne 13041
intro 13042
intro 13043
gen 13044
gen 13045
gen 13046
gen 13047
gen 13048
gen 13049
mp 648 12818 13050
intro 13051
imp 502 220
all 13053
imp 612 13054
all 13055
imp 417 220
all 13057
ind 612
imp 12121 418
spec 420 5 1195
spec 13060 1 13061
mp 417 13062 1195
subst 3680 1 51 13063 3700
spec 92 51 1195
subst 220 51 1 13064 13065
intro 13066
gen 13067
mp 13058 13059 13068
= 5 4034
imp 13070 89
imp 12153 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 12077 13076
imp 3782 89
imp 3543 13078
all 13079
spec 564 17 1195
spec 13080 5 13081
spec 13077 1 13082
mp 502 13083 1195
mp 555 1195 1195
intro 13085
intro 13086
mp 557 1195 13087
intro 13088
dne 13089
subst 4015 5 554 13090 4017
spec 575 112 11742
imp 12153 220
spec 13093 1 1195
mp 553 1195 1195
intro 13095
intro 13096
mp 557 1195 13097
intro 13098
dne 13099
mp 553 13094 13100
mp 220 13092 13101
mp 813 13102 1195
subst 220 554 5 13091 13103
mp 569 1195 13104
intro 13105
gen 13106
mp 560 13084 13107
intro 13108
dne 13109
intro 13110
gen 13111
intro 13112
gen 13113
mp 13056 13069 13114
intro 13115
gen 13116
mp 615 13052 13117
intro 13118
+ 9672 1
= 13120 69
imp 13121 89
all 13122
imp 13123 89
= 216 9672
imp 13125 89
all 13126
imp 13127 89
= 13120 5
imp 13129 89
all 13130
imp 13131 89
imp 13132 220
imp 13128 13133
spec 11678 9672 11679
spec 13134 59 13135
= 51 9672
= 51 1
imp 13138 220
spec 110 51 1195
spec 13139 9672 13140
= 1 9672
refl 9672
law 13143
subst 13142 9672 51 9687 13144
mp 13137 13141 13145
mp 13128 13136 13146
= 13120 148
imp 13148 89
all 13149
imp 13150 89
imp 220 13151
imp 655 13152
= 1565 630
imp 13154 89
all 13155
imp 13156 89
imp 108 13157
imp 813 13158
all 13159
spec 7127 5 7128
spec 13160 51 13161
spec 13153 1 13162
mp 569 13163 1195
mp 220 13164 1195
mp 13124 13147 13165
intro 13166
intro 13167
gen 13168
gen 13169
mp 577 13119 13170
intro 13171
imp 12159 89
= 112 1740
imp 13174 89
imp 12210 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
s 10715
= 7 13181
imp 13182 89
all 13183
imp 13184 89
* 1 13181
+ 13186 5
= 112 13187
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13185 13192
imp 13193 89
imp 13194 89
all 13195
imp 4679 89
all 13197
imp 13198 89
all 13199
spec 448 5 1195
spec 13200 1 13201
spec 446 112 13202
= 127 1734
imp 13204 89
imp 12327 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
spec 13208 1 1195
= 127 357
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 355 13216
imp 13217 89
= 369 292
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 290 13223
imp 13224 89
= 369 1122
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 1121 13230
imp 13231 89
imp 13225 13232
imp 3821 13233
all 13234
all 13235
= 169 3842
imp 13237 89
all 13238
imp 13239 89
+ 3847 17
= 127 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13240 13246
imp 13247 89
imp 13248 89
imp 13236 13249
imp 13250 89
imp 13251 89
imp 13218 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
spec 12208 17 1195
= 349 4747
imp 13259 89
all 13260
imp 13261 89
+ 4752 51
= 112 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13262 13268
imp 13269 89
* 373 127
s 13271
= 510 13272
imp 13273 89
all 13274
imp 13275 89
* 1 13272
+ 13277 508
= 232 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 13276 13283
imp 13284 89
imp 1073 13285
imp 506 13286
all 13287
all 13288
imp 13289 13195
imp 13290 89
imp 13291 89
imp 13270 13292
imp 13293 89
spec 13255 5 1195
mp 13270 1195 1195
= 393 2825
imp 13297 89
all 13298
imp 13299 89
* 4791 232
s 13301
= 1117 13302
imp 13303 89
all 13304
imp 13305 89
* 1 13302
+ 13307 1115
= 369 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 13306 13313
imp 13314 89
imp 5507 13315
imp 13300 13316
* 373 369
s 13318
= 3749 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 3747
= 455 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
imp 948 13332
imp 4557 13333
all 13334
spec 13335 5 1195
spec 13317 1 13336
= 1917 2792
imp 13338 89
all 13339
imp 13340 89
imp 5748 4838
imp 6040 13342
spec 6259 369 6260
spec 13343 450 13344
mp 506 13345 1195
spec 102 369 1195
mp 13341 13346 13347
mp 3786 13337 13348
mp 1073 13349 1195
intro 13350
intro 13351
gen 13352
gen 13353
mp 13289 1195 13354
mp 13194 13355 1195
intro 13356
mp 13291 13296 13357
intro 13358
mp 13294 13295 13359
intro 13360
mp 13257 13258 13361
intro 13362
mp 12210 1195 13363
* 3790 17
s 13365
= 372 13366
imp 13367 89
all 13368
imp 13369 89
* 1 13366
+ 13371 370
= 112 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13370 13377
imp 13378 89
= 231 13366
imp 13380 89
all 13381
imp 13382 89
+ 13371 127
= 112 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13383 13389
imp 13390 89
* 4485 112
s 13392
= 3074 13393
imp 13394 89
all 13395
imp 13396 89
* 1 13393
+ 13398 232
= 127 13399
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 13397 13404
imp 13405 89
= 7 13393
imp 13407 89
all 13408
imp 13409 89
+ 13398 5
= 127 13411
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13410 13416
imp 13417 89
imp 13418 1662
imp 13406 13419
* 4538 127
s 13421
= 169 13422
imp 13423 89
all 13424
imp 13425 89
* 1 13422
+ 13427 17
= 232 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13426 13433
imp 13434 89
= 7 13422
imp 13436 89
all 13437
imp 13438 89
+ 13427 5
= 232 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
imp 13447 104
imp 13435 13448
all 13449
imp 5507 104
imp 5495 13451
all 13452
all 13453
= 455 321
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 319 13459
imp 13460 89
= 455 333
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
imp 332 13466
imp 13467 89
imp 13468 104
imp 13461 13469
all 13470
all 13471
all 13472
spec 346 17 1195
spec 13473 5 13474
spec 13454 230 13475
spec 13450 112 13476
spec 13420 1740 13477
mp 13391 13478 1195
= 3074 233
imp 13480 89
all 13481
imp 13482 89
= 5994 450
imp 13484 89
all 13485
imp 13486 89
* 450 112
s 13488
= 7 13489
imp 13490 89
all 13491
imp 13492 89
* 1 13489
+ 13494 5
= 127 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13493 13500
imp 13501 89
= 458 13393
imp 13503 89
all 13504
imp 13505 89
+ 13398 456
= 127 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13506 13512
imp 13513 89
imp 13502 13514
imp 13487 13515
imp 3786 13286
all 13517
spec 13518 127 1195
spec 13516 1 13519
spec 92 230 1195
mp 13483 13520 13521
mp 13194 13522 1195
mp 13379 13479 13523
mp 13174 13364 13524
intro 13525
mp 13177 13211 13526
intro 13527
mp 13210 1195 13528
intro 13529
gen 13530
mp 13196 13203 13531
intro 13532
dne 13533
intro 13534
mp 490 1195 1195
intro 13536
intro 13537
mp 492 1195 13538
intro 13539
dne 13540
mp 490 13535 13541
intro 13542
mp 474 1195 1195
intro 13544
intro 13545
mp 492 1195 13546
intro 13547
dne 13548
mp 474 13543 13549
intro 13550
mp 493 1195 1195
intro 13552
intro 13553
mp 495 1195 13554
intro 13555
dne 13556
mp 493 13551 13557
intro 13558
mp 495 1195 5397
intro 13560
dne 13561
mp 364 13559 13562
intro 13563
mp 496 13564 1195
mp 13180 1195 13565
intro 13566
gen 13567
mp 498 1195 13568
intro 13569
dne 13570
mp 13173 1195 13571
intro 13572
gen 13573
mp 501 1195 13574
intro 13575
dne 13576
intro 13577
gen 13578
gen 13579
gen 13580
mp 565 13172 13581
intro 13582
imp 308 89
all 13584
+ 896 5
= 13586 17
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 332 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
* 193 5
spec 437 13597 1195
spec 13596 17 13598
imp 340 89
all 13600
imp 13601 89
spec 13600 1 1195
= 13586 232
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 332 13608
imp 13609 89
imp 13610 340
* 826 1
+ 13612 5
= 13613 369
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 4516 13618
imp 13619 89
imp 13620 4525
all 13621
= 301 455
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 290 13627
imp 13628 89
= 455 292
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 290 13634
imp 13635 89
imp 13629 13636
all 13637
all 13638
spec 442 112 1195
spec 13639 17 13640
spec 13622 5 13641
spec 13611 1 13642
mp 308 13643 1195
mp 299 13603 13644
intro 13645
mp 13602 1195 13646
intro 13647
gen 13648
mp 13585 13599 13649
intro 13650
dne 13651
gen 13652
gen 13653
gen 13654
mp 449 13583 13655
intro 13656
mp 290 1195 1195
intro 13658
intro 13659
mp 307 1195 13660
intro 13661
dne 13662
mp 290 1195 13663
mp 305 1195 1195
intro 13665
intro 13666
mp 307 1195 13667
intro 13668
dne 13669
spec 323 1 1195
+ 6983 17
= 13672 42
= 896 320
spec 66 286 1195
spec 13674 1 13675
refl 301
law 13677
subst 13673 300 291 13676 13678
= 1 13672
subst 13680 301 127 1195 13678
subst 2879 301 292 13679 13681
mp 293 13671 13682
intro 13683
mp 325 1195 13684
intro 13685
gen 13686
mp 304 13670 13687
intro 13688
dne 13689
mp 296 13664 13690
intro 13691
intro 13692
gen 13693
gen 13694
gen 13695
gen 13696
mp 443 13657 13697
intro 13698
= 271 168
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 270 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 436 13709
all 13710
= 7 168
imp 13712 89
all 13713
imp 13714 89
+ 10847 5
= 13716 0
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13715 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
ind 436
+ 58 0
= 13728 0
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 425 13733
imp 13734 89
spec 13724 0 1195
* 193 0
+ 13737 0
= 13738 0
spec 13730 0 1195
* 6 0
+ 13741 0
= 13742 1
mul0 193
law 13744
add0 13737
law 13746
subst 13743 13737 0 13745 13747
mp 13739 13740 13748
intro 13749
mp 13732 11670 13750
intro 13751
mp 13735 13736 13752
intro 13753
mp 13726 13727 13754
+ 241 5
= 13756 253
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 9173 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
mp 430 1195 1195
intro 13767
intro 13768
mp 432 1195 13769
intro 13770
dne 13771
+ 10263 5
= 13773 230
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 9260 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
= 6 253
imp 13784 89
= 4786 230
imp 13786 89
all 13787
imp 13788 89
+ 241 168
= 13790 253
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 13789 13795
imp 13796 89
spec 13781 6 1195
imp 10110 89
= 4792 5
imp 13800 89
all 13801
imp 13802 89
imp 13799 13803
imp 4838 13804
spec 210 6 1195
spec 13805 253 13806
mp 6204 13807 1195
mp 13785 13808 1195
mp 13789 1195 13809
+ 258 6
= 13811 168
spec 13792 1 1195
+ 238 168
= 13814 1
s 271
+ 238 17
s 13817
= 13818 193
refl 13816
law 13820
subst 13819 271 17 1195 13821
addS 258 5
law 13823
subst 13815 13816 168 13822 13824
mp 13812 13813 13825
intro 13826
mp 13794 13810 13827
intro 13828
mp 13797 13798 13829
intro 13830
mp 13783 1195 13831
intro 13832
+ 241 0
= 13834 253
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 7102 13839
imp 13840 89
spec 13781 0 1195
spec 425 112 1195
mp 7102 1195 13843
* 253 193
+ 13845 0
= 13846 168
spec 13836 193 1195
* 230 6
+ 13849 0
= 13850 1
+ 258 253
+ 238 230
= 13853 1
+ 64 1
+ 64 168
= 13855 13856
= 1 230
subst 11748 6 253 1195 11977
refl 253
law 13860
subst 13858 253 6 13859 13861
+ 58 6
refl 13863
law 13864
subst 13857 6 253 13862 13865
subst 13854 13811 168 13825 13866
mulS 253 1
law 13868
add0 13845
law 13870
subst 13851 13845 13852 13869 13871
subst 13851 13852 168 13867 13872
mp 13847 13848 13873
intro 13874
mp 13838 13844 13875
intro 13876
mp 13841 13842 13877
intro 13878
mp 13783 1195 13879
intro 13880
mp 13785 13833 13881
intro 13882
dne 13883
mp 13783 1195 13884
intro 13885
gen 13886
mp 429 13772 13887
intro 13888
dne 13889
intro 13890
mp 270 1195 1195
intro 13892
intro 13893
mp 432 1195 13894
intro 13895
dne 13896
mp 270 13891 13897
mp 13766 1195 13898
intro 13899
gen 13900
mp 435 1195 13901
intro 13902
dne 13903
intro 13904
gen 13905
mp 13711 13755 13906
gen 13907
mp 438 13699 13908
intro 13909
gen 12537
mp 426 13910 13911
intro 13912
= 5 51
= 17 51
= 231 4747
imp 13916 89
all 13917
imp 13918 89
+ 4752 127
= 112 13920
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 13919 13925
imp 13926 89
imp 4760 12663
imp 13927 13928
= 169 4710
imp 13930 89
all 13931
imp 13932 89
+ 4715 17
= 127 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13933 13939
imp 13940 89
= 7 4710
imp 13942 89
all 13943
imp 13944 89
+ 4715 5
= 127 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13945 13951
imp 13952 89
imp 13953 104
imp 13941 13954
all 13955
= 369 321
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 319 13961
imp 13962 89
= 369 333
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 332 13968
imp 13969 89
imp 13970 104
imp 13963 13971
all 13972
all 13973
all 13974
spec 346 5 1195
spec 13975 1 13976
spec 344 0 13977
spec 13956 17 13978
spec 13929 51 13979
mp 405 13980 1195
mp 364 13981 1195
intro 13982
mp 405 1195 1195
intro 13984
intro 13985
mp 407 1195 13986
intro 13987
dne 13988
mp 405 13983 13989
intro 13990
mp 392 1195 1195
intro 13992
intro 13993
mp 407 1195 13994
intro 13995
dne 13996
mp 392 13991 13997
intro 13998
mp 408 1195 1195
intro 14000
intro 14001
mp 410 1195 14002
intro 14003
dne 14004
mp 408 13999 14005
intro 14006
mp 410 1195 5397
intro 14008
dne 14009
mp 364 14007 14010
intro 14011
mp 411 14012 1195
mp 13915 1195 14013
intro 14014
gen 14015
mp 413 1195 14016
intro 14017
dne 14018
mp 13914 1195 14019
intro 14020
gen 14021
mp 416 1195 14022
intro 14023
dne 14024
intro 14025
gen 14026
gen 14027
mp 421 13913 14028
intro 14029
+ 896 17
= 14031 232
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 319 14036
imp 14037 89
+ 7154 112
= 14039 369
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 6964 14044
imp 14045 89
= 7 6316
imp 14047 89
all 14048
imp 14049 89
+ 7154 5
= 14051 369
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 14050 14056
imp 14057 89
imp 14058 637
imp 14046 14059
+ 7166 17
= 14061 455
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 6351 14066
imp 14067 89
= 7 6347
imp 14069 89
all 14070
imp 14071 89
+ 7166 5
= 14073 455
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14072 14078
imp 14079 89
imp 14080 104
imp 14068 14081
all 14082
= 259 507
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 257 14088
imp 14089 89
= 271 507
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 270 14095
imp 14096 89
imp 14097 104
imp 14090 14098
all 14099
all 14100
spec 283 127 1195
spec 14101 285 14102
spec 14083 5 14103
spec 14060 1 14104
+ 6321 5
= 369 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14050 14111
imp 14112 89
imp 14113 14058
+ 7188 5
= 14115 455
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 939 14120
imp 14121 89
imp 948 14122
all 14123
= 507 292
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 290 14129
imp 14130 89
= 301 507
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 290 14136
imp 14137 89
imp 14131 14138
all 14139
all 14140
spec 312 127 1195
spec 14141 112 14142
spec 14124 17 14143
spec 14114 5 14144
mp 328 14145 1195
mp 14038 14105 14146
spec 14114 1 14144
mp 340 14148 1195
mp 13610 14147 14149
intro 14150
intro 14151
gen 14152
gen 14153
gen 14154
gen 14155
gen 14156
mp 347 14030 14157
intro 14158
mp 298 1195 13660
intro 14160
dne 14161
mp 290 1195 14162
spec 14033 1 1195
= 13672 1
subst 14165 292 127 6906 13679
mp 302 14164 14166
intro 14167
mp 14035 1195 14168
intro 14169
gen 14170
mp 295 6896 14171
intro 14172
dne 14173
mp 305 14163 14174
intro 14175
intro 14176
gen 14177
gen 14178
gen 14179
gen 14180
mp 313 14159 14181
intro 14182
imp 243 89
all 14184
= 239 13817
= 7525 4126
imp 14187 12639
spec 12968 17 12969
spec 14188 238 14189
+ 10715 127
= 14191 1
+ 10263 112
+ 10715 112
= 14193 14194
imp 775 637
imp 121 14196
spec 214 5 1195
spec 14197 1 14198
= 393 233
imp 14200 89
all 14201
imp 14202 89
= 231 450
imp 14204 89
all 14205
imp 14206 89
+ 527 112
= 14208 369
+ 10263 127
= 14210 369
imp 14211 204
imp 14209 14212
imp 14207 14213
= 3074 2792
imp 14215 89
all 14216
imp 14217 89
+ 3841 127
= 14219 455
* 450 1
+ 14221 232
= 14222 455
imp 14223 204
imp 14220 14224
imp 14218 14225
all 14226
= 5994 2825
imp 14228 89
all 14229
imp 14230 89
+ 5995 232
= 14232 507
* 2792 1
+ 14234 17
= 14235 507
imp 14236 204
imp 14233 14237
imp 14231 14238
all 14239
all 14240
= 231 2433
imp 14242 89
all 14243
imp 14244 89
+ 12301 112
= 14246 1049
* 2825 1
+ 14248 17
= 14249 1049
imp 14250 204
imp 14247 14251
imp 14245 14252
all 14253
all 14254
all 14255
all 12900
spec 251 232 1195
spec 14257 127 14258
spec 14256 17 14259
spec 14241 112 14260
spec 14227 1 14261
spec 14214 5 14262
mp 14203 14263 1195
mp 243 14264 1195
mp 240 14265 1195
mp 108 14199 14266
= 3074 450
imp 14268 89
all 14269
imp 14270 89
= 14191 369
= 14193 369
imp 14273 775
imp 14272 14274
imp 14271 14275
= 5994 2792
imp 14277 89
all 14278
imp 14279 89
+ 3841 232
= 14281 455
+ 14221 127
= 14283 455
imp 14284 204
imp 14282 14285
imp 14280 14286
all 14287
= 2793 2825
imp 14289 89
all 14290
imp 14291 89
+ 5995 369
= 14293 507
imp 14294 14237
imp 14292 14295
all 14296
all 14297
spec 14256 112 14259
spec 14298 17 14299
spec 14288 5 14300
spec 14276 1 14301
mp 237 14302 1195
mp 240 14303 1195
mp 243 14304 1195
mp 204 14267 14305
subst 4015 5 1 14306 4017
subst 3680 1 5 14307 3700
refl 13817
law 14309
subst 14195 5 1 14308 14310
= 1 14208
refl 242
law 14313
subst 14312 242 232 1195 14314
subst 1355 242 13817 14311 14315
subst 14192 232 13817 14316 1195
mp 14186 14190 14317
mp 12337 1195 14318
intro 14319
gen 14320
mp 14185 1195 14321
intro 14322
dne 14323
mp 37 1195 14324
intro 14325
gen 14326
mp 262 1195 14327
intro 14328
dne 14329
intro 14330
mp 275 1195 1195
intro 14332
intro 14333
mp 277 1195 14334
intro 14335
dne 14336
mp 275 14331 14337
intro 14338
mp 277 1195 13894
intro 14340
dne 14341
mp 270 14339 14342
intro 14343
mp 278 14344 1195
intro 14345
mp 263 1195 1195
intro 14347
intro 14348
mp 265 1195 14349
intro 14350
dne 14351
mp 263 14346 14352
intro 14353
mp 257 1195 1195
intro 14355
intro 14356
mp 265 1195 14357
intro 14358
dne 14359
mp 257 14354 14360
intro 14361
mp 266 14362 1195
intro 14363
intro 14364
gen 14365
gen 14366
gen 14367
gen 14368
mp 284 14183 14369
intro 14370
s 14191
+ 14372 1
= 14373 14191
imp 14374 89
all 14375
imp 14376 89
spec 181 239 1195
+ 14208 1
= 14379 14191
imp 14380 89
all 14381
imp 14382 89
= 14373 14208
imp 14384 89
all 14385
imp 14386 89
+ 13488 232
s 14388
+ 14389 1
* 450 17
+ 14391 127
= 14390 14392
imp 14393 89
all 14394
imp 14395 89
+ 14392 1
= 14397 5
imp 14398 89
all 14399
imp 14400 89
= 14390 5
imp 14402 89
all 14403
imp 14404 89
imp 14401 14405
imp 14396 14406
* 2792 127
+ 14408 369
s 14409
+ 14410 1
= 14411 17
imp 14412 89
all 14413
imp 14414 89
= 14411 5
imp 14416 89
all 14417
imp 14418 89
imp 108 14419
imp 14415 14420
all 14421
s 239
spec 125 14423 1195
spec 14422 242 14424
spec 14407 239 14425
+ 10715 233
+ 14427 1
= 14428 14208
imp 14429 89
all 14430
imp 14431 89
= 14373 14427
imp 14433 89
all 14434
imp 14435 89
+ 13488 450
= 14390 14437
imp 14438 89
all 14439
imp 14440 89
+ 14437 1
= 14442 5
imp 14443 89
all 14444
imp 14445 89
imp 14446 14405
imp 14441 14447
spec 14422 13853 14424
spec 14448 242 14449
+ 10715 230
+ 14451 1
= 14452 14427
imp 14453 89
all 14454
imp 14455 89
= 14373 14451
imp 14457 89
all 14458
imp 14459 89
+ 13488 233
= 14390 14461
imp 14462 89
all 14463
imp 14464 89
+ 14461 1
= 14466 5
imp 14467 89
all 14468
imp 14469 89
imp 14470 14405
imp 14465 14471
+ 238 253
spec 14422 14473 14424
spec 14472 13853 14474
= 14423 14473
= 14372 1
imp 14477 14405
spec 110 14423 1195
spec 14478 14473 14479
= 1 14451
addS 238 112
law 14482
refl 14473
law 14484
subst 14481 14473 14423 14483 14485
mp 14476 14480 14486
mp 14460 14475 14487
+ 10715 1
= 14489 10715
imp 14490 89
all 14491
imp 14492 89
+ 13488 1
= 14494 13488
imp 14495 89
all 14496
imp 14497 89
+ 13488 5
= 14466 14499
imp 14500 89
all 14501
imp 14502 89
imp 13029 14503
imp 14498 14504
+ 14408 1
= 14506 14408
imp 14507 89
all 14508
imp 14509 89
+ 14408 17
+ 14511 1
+ 14408 5
= 14512 14513
imp 14514 89
all 14515
imp 14516 89
imp 108 14517
imp 14510 14518
all 14519
+ 5259 1
= 14521 112
imp 14522 89
all 14523
imp 14524 89
+ 5259 17
+ 14526 1
= 14527 135
imp 14528 89
all 14529
imp 14530 89
imp 108 14531
imp 14525 14532
all 14533
all 14534
spec 144 238 1195
spec 14535 238 14536
spec 14520 253 14537
spec 14505 230 14538
spec 92 238 1195
mp 14493 14539 14540
mp 237 14541 1195
mp 14456 14488 14542
mp 14436 14450 14543
+ 527 1
= 14545 14208
imp 14546 89
all 14547
imp 14548 89
= 14428 527
imp 14550 89
all 14551
imp 14552 89
= 14442 14391
imp 14554 89
all 14555
imp 14556 89
+ 14391 1
= 14558 5
imp 14559 89
all 14560
imp 14561 89
imp 14562 14446
imp 14557 14563
+ 14408 2792
+ 14565 1
= 14566 17
imp 14567 89
all 14568
imp 14569 89
= 14566 5
imp 14571 89
all 14572
imp 14573 89
imp 108 14574
imp 14570 14575
all 14576
spec 125 13853 1195
spec 14577 241 14578
spec 14564 242 14579
* 233 168
+ 14581 1
= 14582 527
imp 14583 89
all 14584
imp 14585 89
= 14428 14581
imp 14587 89
all 14588
imp 14589 89
* 450 253
= 14442 14591
imp 14592 89
all 14593
imp 14594 89
+ 14591 1
= 14596 5
imp 14597 89
all 14598
imp 14599 89
imp 14600 14446
imp 14595 14601
spec 14577 13849 14578
spec 14602 241 14603
= 13853 13849
= 14427 1
imp 14606 14446
spec 110 13853 1195
spec 14607 13849 14608
= 1 14581
mulS 230 5
law 14611
refl 13849
law 14613
subst 14610 13849 13853 14612 14614
mp 14605 14609 14615
mp 14590 14604 14616
= 14596 3841
imp 14618 89
all 14619
imp 14620 89
imp 4838 14621
imp 13487 14622
= 2793 2792
imp 14624 89
all 14625
imp 14626 89
* 2792 17
+ 14628 1
= 14629 5995
imp 14630 89
all 14631
imp 14632 89
imp 108 14633
imp 14627 14634
all 14635
= 2826 112
imp 14637 89
all 14638
imp 14639 89
* 2825 17
+ 14641 1
= 14642 148
imp 14643 89
all 14644
imp 14645 89
imp 108 14646
imp 14640 14647
all 14648
all 14649
spec 157 230 1195
spec 14650 230 14651
spec 14636 6 14652
spec 14623 1 14653
mp 13483 14654 13521
mp 186 14655 1195
mp 14586 14617 14656
mp 14553 14580 14657
= 242 242
spec 14547 17 1195
mp 14659 14660 14314
intro 14661
mp 14549 14658 14662
mp 14432 14544 14663
mp 14387 14426 14664
= 242 239
= 14208 1
imp 14667 14401
spec 110 242 1195
spec 14668 239 14669
= 1 14191
refl 239
law 14672
subst 14671 239 232 1195 14673
subst 14667 232 239 14674 1195
mp 14666 14670 14675
mp 14383 14665 14676
mp 14377 14378 14677
intro 14678
imp 204 89
spec 228 1 1195
spec 227 5 14681
mp 14680 14682 1195
mp 186 14679 14683
intro 14684
dne 14685
intro 14686
intro 14687
intro 14688
gen 14689
gen 14690
gen 14691
gen 14692
gen 14693
gen 14694
mp 252 14371 14695
intro 14696
imp 3680 89
spec 209 5 9377
imp 783 775
spec 206 5 1195
spec 14700 1 14701
mp 200 14702 1195
mp 204 14699 14703
spec 11878 1 11879
subst 3680 1 5 1195 3700
mp 104 14705 14706
mp 108 1195 14707
intro 14708
mp 14698 14704 14709
intro 14710
gen 14711
gen 14712
mp 229 14697 14713
intro 14714
spec 198 1 1195
spec 12527 1 12528
mp 220 14717 1195
subst 3680 1 0 1195 3700
mp 12525 14718 14719
intro 14720
mp 192 14716 14721
intro 14722
gen 14723
mp 222 14715 14724
intro 14725
spec 6259 1 6260
spec 9149 5 14727
spec 5081 1 5082
mp 108 14729 1195
mp 187 14730 1195
mp 186 14728 14731
mp 204 14732 1195
mp 6241 6242 14733
intro 14734
dne 14735
intro 14736
intro 14737
gen 14738
gen 14739
mp 215 14726 14740
intro 14741
mp 192 14716 1195
= 231 112
imp 14744 89
all 14745
imp 14746 89
spec 14745 1 1195
+ 230 5
= 14749 1
= 1 133
refl 135
law 14752
subst 14751 135 17 1195 14753
subst 1463 17 135 14754 1465
= 14749 128
+ 51 4126
+ 112 193
+ 127 6
= 1 14759
= 14759 1
+ 127 1836
= 14762 1
+ 51 4179
= 14764 216
spec 7956 1 7957
refl 4158
law 14767
subst 14765 113 4126 14766 14768
+ 127 216
+ 51 128
= 14770 14771
spec 7968 51 7969
spec 14772 1 14773
subst 14763 4158 14757 14769 14774
= 14759 128
refl 14758
law 14777
subst 14776 193 216 1884 14778
subst 14761 4157 14757 14775 14779
subst 14760 14758 14757 14780 14778
+ 4099 1
+ 4155 5
= 14783 1
+ 4155 1
= 14785 14771
spec 9547 112 9548
spec 14786 1 14787
subst 14784 4158 14757 14769 14788
= 14749 13
refl 393
law 14791
subst 14790 253 4099 8550 14792
subst 14750 14782 14757 14789 14793
subst 14750 14757 14758 14781 14794
subst 14756 193 5 10864 14795
subst 14750 135 17 14755 14796
mp 9144 14748 14797
intro 14798
mp 14747 1195 14799
intro 14800
gen 14801
mp 196 14743 14802
intro 14803
dne 14804
mp 9147 1195 14805
intro 14806
= 112 113
subst 14808 0 1 14719 3741
subst 12663 25 5 1195 14809
mp 37 1195 14810
intro 14811
dne 14812
mp 9147 1195 14813
intro 14814
mp 192 14807 14815
intro 14816
dne 14817
mp 9147 1195 14818
intro 14819
gen 14820
mp 107 1195 14821
intro 14822
dne 14823
intro 14824
intro 14825
gen 14826
gen 14827
mp 211 14742 14828
intro 14829
imp 186 89
= 8 168
imp 14832 89
all 14833
imp 14834 89
imp 14831 14835
all 14836
imp 206 14837
all 14838
imp 97 89
imp 14840 11643
all 14841
ind 206
mp 97 1195 9155
intro 14844
dne 14845
intro 14846
gen 14847
mp 14842 14843 14848
= 25 253
imp 14850 89
all 14851
imp 14852 89
spec 175 1 1195
spec 174 17 14854
imp 11705 817
spec 14856 1 1195
imp 981 12845
spec 175 17 1195
spec 14858 1 14859
mp 121 14860 1195
subst 6256 193 5 10864 14861
mp 9147 1195 14862
intro 14863
mp 783 14857 14864
mp 775 14855 14865
subst 11701 193 5 10864 14866
mp 14853 1195 14867
intro 14868
gen 14869
mp 196 14743 14870
intro 14871
dne 14872
mp 14835 1195 14873
intro 14874
spec 97 6 1195
subst 11626 0 1 14719 14876
mp 14835 1195 14877
intro 14878
mp 192 14875 14879
intro 14880
dne 14881
intro 14882
gen 14883
intro 14884
gen 14885
mp 14839 14849 14886
mp 207 14830 14887
intro 14888
= 193 0
imp 14890 89
= 6 193
imp 14892 89
all 14893
imp 14894 89
imp 14891 14895
imp 198 14896
all 14897
= 0 0
imp 14899 89
= 0 193
imp 14901 89
all 14902
imp 14903 89
imp 14900 14904
ind 198
mp 14899 1195 12581
intro 14907
dne 14908
intro 14909
mp 14905 14906 14910
= 193 193
spec 14893 1 1195
refl 193
law 14914
mp 14912 14913 14915
intro 14916
intro 14917
intro 14918
gen 14919
mp 14898 14911 14920
mp 199 14889 14921
intro 14922
mp 186 14728 1195
spec 110 1 1195
spec 109 5 14925
subst 4015 5 1 1195 4017
mp 3680 14926 14927
mp 204 14924 14928
mp 6241 6242 14929
intro 14930
intro 14931
gen 14932
gen 14933
mp 190 14923 14934
intro 14935
nz 1
law 14937
+ 5 193
= 14939 1870
+ 1 6
= 14941 1868
= 6 0
imp 14942 14943
+ 1 168
= 14945 13
= 168 5
imp 14946 14947
all 14948
spec 46 193 1195
spec 14949 0 14950
spec 14944 5 14951
+ 17 6
= 14953 1
= 1 3734
refl 1870
law 14956
subst 14955 1870 5 10116 14957
subst 10095 5 1870 14958 1195
+ 17 1836
= 14960 1
+ 17 216
= 14962 10104
spec 7810 51 7811
spec 14963 1 14964
subst 14961 9005 10092 10102 14965
= 14953 25
refl 14939
law 14968
subst 14967 193 216 1884 14969
subst 14954 9004 10092 14966 14970
subst 14954 10092 7 10131 14971
subst 14954 7 1870 14959 14972
mp 14940 14952 14973
mp 14890 14938 14974
mp 89 1195 14975
intro 14976
gen 14977
mp 179 1195 14978
intro 14979
dne 14980
intro 14981
gen 14982
mp 182 14936 14983
intro 14984
spec 11987 1 1195
+ 253 5
= 14987 193
= 1 135
refl 25
law 14990
subst 14989 25 5 1195 14991
subst 4015 5 25 14992 4017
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
+ 1 4097
spec 9006 17 9008
+ 1 4125
+ 5 4130
= 15007 8
refl 15006
law 15009
subst 15008 4125 4097 4129 15010
+ 15001 1
= 15012 7808
spec 22 17 7521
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
spec 4127 1 4128
refl 14996
law 15038
subst 15036 25 42 15037 15039
subst 14999 15018 15000 15035 15040
subst 14999 15000 14995 15017 15041
subst 14998 14996 14995 15042 15039
+ 4099 5
= 15044 1
+ 51 135
= 15046 216
refl 10104
law 15048
subst 15047 25 42 15037 15049
= 14782 4158
spec 9547 17 9548
spec 15051 1 15052
subst 15045 10104 14995 15050 15053
= 14987 13
refl 169
law 15056
subst 15055 168 4097 4145 15057
subst 14994 10103 14995 15054 15058
subst 14994 14995 14996 15043 15059
subst 14988 25 5 14993 15060
mp 170 14986 15061
intro 15062
mp 11989 1195 15063
intro 15064
gen 15065
mp 107 1195 15066
intro 15067
dne 15068
intro 15069
gen 15070
gen 15071
mp 176 14985 15072
intro 15073
spec 130 1 1195
+ 113 5
= 15076 18
= 4180 113
= 4179 112
imp 15078 15079
= 5663 8
= 5662 5
imp 15081 15082
all 15083
spec 40 113 1195
spec 15084 17 15085
spec 15080 5 15086
+ 4179 17
= 15088 1
+ 1 15001
+ 133 5
= 1 15091
= 15091 1
+ 4092 5
= 15094 1
+ 5 4126
spec 32 112 7826
+ 17 4179
= 15098 25
refl 7808
law 15100
subst 15099 113 4126 14766 15101
+ 4092 1
+ 17 128
= 15103 15104
spec 7485 112 7486
spec 15105 1 15106
subst 15095 7808 15096 15102 15107
subst 15095 15096 15090 15097 15108
= 15091 13
spec 7956 5 7957
refl 159
law 15112
subst 15110 135 15001 15111 15113
subst 15093 15012 15090 15109 15114
subst 15092 159 15090 15115 15113
+ 4126 5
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
= 15127 4161
spec 22 112 7521
spec 15128 5 15129
subst 15120 15121 15090 15126 15130
= 15088 42
refl 15076
law 15133
subst 15132 113 4126 14766 15134
subst 15089 15117 15090 15131 15135
subst 15089 15090 159 15116 15136
subst 15089 159 18 1195 15137
mp 15077 15087 15138
mp 114 15075 15139
intro 15140
mp 132 1195 15141
intro 15142
gen 15143
mp 162 1195 15144
intro 15145
dne 15146
intro 15147
gen 15148
gen 15149
gen 15150
mp 167 15074 15151
intro 15152
= 12634 146
imp 15154 89
all 15155
imp 15156 89
+ 3940 1
= 15158 1153
imp 15159 89
all 15160
imp 15161 89
+ 8173 4013
+ 1153 15163
= 15164 146
spec 15160 15163 1195
+ 4571 64
+ 3940 15167
= 15168 554
= 1 7372
refl 901
law 15171
subst 15170 901 127 1195 15172
subst 6903 127 901 15173 6905
* 7372 5
+ 4571 15175
+ 3940 15176
* 7372 1
= 15177 15178
= 1 4179
refl 113
law 15181
subst 15180 113 17 1195 15182
subst 1463 17 113 15183 1465
= 15177 1
+ 8173 1084
+ 1740 15186
+ 64 15187
* 901 113
* 7372 4179
= 1 15190
= 15190 1
+ 5 232
* 15193 4126
+ 17 369
* 15195 15118
= 15196 1
+ 64 8173
+ 1740 1084
+ 15198 15199
+ 8197 4571
+ 370 4448
+ 15201 15202
= 15203 1
+ 8173 15199
+ 64 15205
+ 4571 15202
+ 8197 15207
= 15208 8215
+ 4571 1765
+ 370 9532
= 15210 15211
spec 10543 1740 10544
spec 15212 1084 15213
refl 15206
law 15215
subst 15209 15205 15187 15214 15216
+ 15201 1
+ 8197 9532
= 15218 15219
spec 8325 8173 8326
spec 15220 15199 15221
subst 15204 15206 15188 15217 15222
* 5 4126
* 232 4126
+ 15224 15225
* 17 15118
* 369 15118
+ 15227 15228
= 15229 1
+ 15198 15225
+ 15201 15228
= 15232 15218
= 15228 1
+ 1982 1153
+ 1985 3940
= 15236 1
+ 1740 1153
+ 370 3940
= 15239 1765
spec 1992 112 1993
refl 15238
law 15242
subst 15240 1153 1084 15241 15243
+ 1 3940
= 15236 15245
refl 15235
law 15247
subst 15246 1982 1740 1994 15248
subst 15237 15238 15199 15244 15249
* 369 8
+ 1985 1991
= 15251 15252
spec 2013 1 2014
spec 15253 112 15254
subst 15234 15235 15199 15250 15255
refl 15231
law 15257
subst 15233 15225 15199 15256 15258
+ 1 15228
= 15229 15260
= 15227 1
+ 59 8173
+ 69 4571
= 15264 10380
refl 15263
law 15266
subst 15265 59 64 9592 15267
spec 7590 1 7591
spec 72 112 15269
subst 15262 15263 15198 15268 15270
refl 15226
law 15272
subst 15261 15224 15198 15271 15273
subst 15230 15231 15200 15259 15274
* 15195 1
+ 70 1991
= 15276 15277
* 135 1
+ 749 59
= 15279 15280
all 15281
spec 80 5 1195
spec 15282 232 15283
spec 15278 4126 15284
subst 15197 15226 15200 15275 15285
subst 15197 15200 15188 15223 15286
* 15193 113
* 15195 4179
= 15289 15276
refl 15288
law 15291
subst 15290 113 4126 14766 15292
* 1 4179
= 15190 15294
spec 1809 5 1810
refl 15189
law 15297
subst 15295 901 15193 15296 15298
subst 15192 15288 15194 15293 15299
subst 15192 15194 15188 15287 15300
subst 15191 15189 15188 15301 15298
+ 1740 8173
+ 64 15303
+ 1084 15304
+ 370 4571
+ 8197 15306
+ 4448 15307
= 15308 1
+ 1084 15303
+ 64 15310
+ 4448 15306
+ 8197 15312
= 15313 8215
= 15312 1
+ 1084 8173
+ 1740 15316
+ 4448 4571
+ 370 15318
= 15319 1765
+ 4448 1
+ 1 4448
= 15321 15322
spec 15 1084 1195
spec 15323 8173 15324
refl 15317
law 15326
subst 15320 15316 15186 15325 15327
+ 4448 1765
+ 370 15321
= 15329 15330
+ 4482 8
+ 4482 1
+ 5 15333
= 15332 15334
all 15335
spec 34 1084 1195
spec 15336 1740 15337
spec 15331 8173 15338
subst 15315 15317 15187 15328 15339
refl 15311
law 15341
subst 15314 15310 15187 15340 15342
+ 4448 8215
+ 8197 15321
= 15344 15345
spec 15336 64 15337
spec 15346 15303 15347
subst 15309 15311 15188 15343 15348
* 901 1
+ 8173 15350
+ 1084 15351
+ 4448 15176
= 15353 15321
= 15176 1
+ 64 1740
+ 8173 15356
+ 8197 370
+ 4571 15358
= 15359 1
+ 8173 1740
+ 64 15361
+ 4571 370
+ 8197 15363
= 15364 8215
spec 10381 1740 10382
refl 15362
law 15367
subst 15365 15361 15303 15366 15368
+ 4571 8215
= 15370 15219
spec 10543 64 10544
spec 15371 1740 15372
subst 15360 15362 15304 15369 15373
= 15176 9532
= 15175 1
* 15193 1
* 15195 5
= 15378 1
+ 59 1982
+ 69 1985
= 15381 1
+ 64 1982
+ 8197 1985
= 15384 8215
refl 15383
law 15386
subst 15385 1982 1740 1994 15387
= 15381 1998
refl 15380
law 15390
subst 15389 59 64 9592 15391
subst 15382 15383 15356 15388 15392
spec 15278 1 15284
subst 15379 15380 15356 15393 15394
= 15175 64
refl 15350
law 15397
subst 15396 901 15193 15296 15398
subst 15376 15377 15356 15395 15399
refl 15351
law 15401
subst 15375 15350 15356 15400 15402
subst 15355 15357 15304 15374 15403
refl 15352
law 15405
subst 15354 15351 15304 15404 15406
+ 1 15176
= 15177 15408
+ 1153 15351
refl 15410
law 15411
subst 15409 1153 1084 15241 15412
subst 15185 15352 15305 15407 15413
subst 15185 15305 15188 15349 15414
subst 15185 15188 15189 15302 15415
subst 15179 113 17 15184 15416
subst 15169 901 127 15174 15417
mp 15165 15166 15418
intro 15419
mp 15162 1195 15420
intro 15421
gen 15422
mp 116 1195 15423
intro 15424
dne 15425
mp 15157 1195 15426
intro 15427
gen 15428
mp 131 1195 15429
intro 15430
dne 15431
intro 15432
intro 15433
gen 15434
gen 15435
gen 15436
gen 15437
mp 158 15153 15438
intro 15439
+ 4089 1
= 15441 133
imp 15442 89
all 15443
imp 15444 89
+ 1156 1
= 15446 4089
imp 15447 89
all 15448
imp 15449 89
+ 4089 8
= 15451 133
spec 15448 8 1195
+ 1156 18
= 15454 4126
+ 7372 1
= 15454 15456
= 15454 1
+ 5 4152
+ 1 15459
+ 901 113
+ 7372 4179
= 1 15462
= 15462 1
+ 15193 4126
+ 15195 15118
= 15466 1
+ 1 4152
+ 5 15468
spec 32 4152 7826
+ 232 4126
+ 5 15471
+ 369 15118
+ 17 15473
= 15474 25
= 15473 1
+ 1 4089
+ 5 1156
= 15478 8
spec 1809 112 1810
refl 15477
law 15481
subst 15479 4089 4152 15480 15482
spec 1920 1 1921
spec 4117 112 15484
subst 15476 15477 15468 15483 15485
refl 15472
law 15487
subst 15475 15471 15468 15486 15488
+ 15195 1
+ 17 1692
= 15490 15491
spec 7485 232 7486
spec 15492 4126 15493
subst 15467 15472 15469 15489 15494
subst 15467 15469 15460 15470 15495
+ 15193 113
+ 15195 4179
= 15498 15490
refl 15497
law 15500
subst 15499 113 4126 14766 15501
+ 1 4179
= 15462 15503
refl 15461
law 15505
subst 15504 901 15193 15296 15506
subst 15464 15497 15465 15502 15507
subst 15464 15465 15460 15496 15508
subst 15463 15461 15460 15509 15506
+ 4152 13
+ 127 369
+ 15512 7531
= 15513 1
+ 1 15193
+ 112 15515
+ 5 15195
+ 127 15517
= 15518 1
+ 112 15193
+ 1 15520
+ 127 15195
+ 5 15522
= 15523 8
+ 127 25
= 15525 15104
spec 7968 5 7969
spec 15526 232 15527
refl 15521
law 15529
subst 15524 15520 15459 15528 15530
spec 4162 15193 7976
subst 15519 15521 15460 15531 15532
+ 232 13
+ 112 15534
+ 369 7531
+ 127 15536
= 15537 128
= 15536 1
+ 1 901
+ 5 7372
= 15541 8
refl 15540
law 15543
subst 15542 901 15193 15296 15544
spec 4117 5 15484
subst 15539 15540 15515 15545 15546
refl 15535
law 15548
subst 15538 15534 15515 15547 15549
+ 15512 1
+ 127 1692
= 15551 15552
= 1674 7965
all 15554
spec 23 112 1195
spec 15555 232 15556
spec 15553 13 15557
subst 15514 15535 15516 15550 15558
subst 15514 15516 15460 15533 15559
+ 4152 8
+ 15512 18
= 15562 15551
refl 15561
law 15564
subst 15563 8 13 7768 15565
+ 1 18
= 15454 15567
refl 15451
law 15569
subst 15568 4089 4152 15480 15570
subst 15458 15561 15511 15566 15571
subst 15458 15511 15460 15560 15572
subst 15458 15460 15461 15510 15573
subst 15457 113 17 15184 15574
subst 15455 901 127 15174 15575
mp 15452 15453 15576
intro 15577
mp 15450 1195 15578
intro 15579
gen 15580
mp 116 1195 15581
intro 15582
dne 15583
mp 15445 1195 15584
intro 15585
gen 15586
mp 131 1195 15587
intro 15588
dne 15589
intro 15590
intro 15591
gen 15592
gen 15593
gen 15594
gen 15595
mp 145 15440 15596
intro 15597
= 4160 17
spec 11901 8 1195
+ 232 18
= 15601 1
= 15601 13
= 1 5662
subst 15604 4179 112 1195 5797
subst 1642 112 4179 15605 3496
+ 1 15118
+ 5662 5
= 1 15608
= 15608 1
+ 5985 5
= 15611 1
+ 5 7525
spec 32 127 7826
+ 17 901
= 15615 25
spec 4106 1 4107
refl 4161
law 15618
subst 15616 128 7525 15617 15619
+ 5985 1
+ 17 1653
= 15621 15622
spec 7485 127 7486
spec 15623 1 15624
subst 15612 4161 15613 15620 15625
subst 15612 15613 15607 15614 15626
= 15608 13
spec 4106 5 4107
refl 4180
law 15630
subst 15628 4179 15118 15629 15631
subst 15610 15127 15607 15627 15632
subst 15609 4180 15607 15633 15631
+ 127 13
+ 232 7531
= 15636 1
+ 5 5662
= 15638 8
refl 15503
law 15640
subst 15639 4179 15118 15629 15641
spec 4118 1 4119
spec 7967 5 15643
subst 15637 15503 15607 15642 15644
= 15601 1653
refl 4160
law 15647
subst 15646 8 13 7768 15648
subst 15602 15635 15607 15645 15649
subst 15602 15607 4180 15634 15650
subst 15603 4179 112 15606 15651
subst 15602 113 17 15184 15652
mp 15599 15600 15653
intro 15654
mp 11903 1195 15655
intro 15656
gen 15657
mp 116 1195 15658
intro 15659
dne 15660
mp 7046 1195 15661
intro 15662
gen 15663
mp 116 1195 15664
intro 15665
dne 15666
intro 15667
intro 15668
gen 15669
gen 15670
gen 15671
mp 126 15598 15672
intro 15673
= 1870 1
spec 106 0 1195
= 3734 1
subst 15677 5 1 1195 10116
mp 15675 15676 15678
intro 15679
intro 15680
gen 15681
gen 15682
mp 111 15674 15683
intro 15684
= 1862 193
spec 100 51 1195
= 1 6
subst 15688 193 216 1884 14915
subst 1867 216 193 15689 1864
mp 15686 15687 15690
intro 15691
gen 15692
mp 103 15685 15693
intro 15694
spec 95 1 1195
spec 3 1 1195
mp 3 15696 15697
intro 15698
gen 15699
mp 98 15695 15700
intro 15701
= 1868 1
spec 90 0 1195
mp 15703 15704 1874
intro 15705
gen 15706
mp 93 15702 15707
intro 15708
* 69 193
* 5 193
* 17 15711
= 15710 15712
imp 84 15713
all 15714
* 59 0
* 1 0
* 5 15717
= 15716 15718
ind 84
* 69 0
= 15721 1
* 5 0
* 17 0
= 15724 70
= 1 15723
mul0 1
law 15727
refl 15717
law 15729
subst 15726 15717 0 15728 15730
refl 15723
law 15732
subst 15725 0 15717 15731 15733
= 1 15724
mul0 5
law 15736
subst 15735 15723 0 15737 15733
subst 12525 15723 15718 15734 15738
mul0 59
law 15740
subst 15722 0 15718 15739 15741
mp 15719 15720 15742
* 660 6
= 15744 1
+ 82 69
* 660 5
+ 15747 660
= 15748 1
+ 83 69
+ 10786 660
= 15751 1
+ 59 5
* 17 15753
+ 69 17
* 112 15755
= 15756 749
* 17 6
= 1 15758
mulS 5 1
law 15760
refl 15711
law 15762
subst 15759 15711 15753 15761 15763
refl 15754
law 15765
subst 15757 15753 15711 15764 15766
= 1 15756
* 112 696
+ 10786 749
= 15769 15770
spec 8391 59 8392
spec 15771 5 15772
subst 15768 15754 15750 15773 15766
subst 15752 15754 15712 15767 15774
= 15748 9897
refl 15746
law 15777
subst 15776 82 83 1195 15778
subst 15749 15750 15712 15775 15779
mulS 69 1
law 15781
subst 15745 15746 15712 15780 15782
intro 15783
gen 15784
mp 15715 15743 15785
gen 15786
gen 15787
mp 87 15709 15788
intro 15789
+ 112 17
* 15791 5
= 15792 1
* 1 18
* 5 15791
= 15795 1
+ 9500 64
+ 8173 8197
= 15798 1
+ 70 64
+ 148 8197
= 15801 674
spec 66 1 1195
spec 65 5 15803
refl 15800
law 15805
subst 15802 64 59 15804 15806
+ 1 8197
= 15798 15808
spec 65 17 15803
refl 15797
law 15811
subst 15809 9500 70 15810 15812
subst 15799 15800 77 15807 15813
* 5 113
+ 8173 59
= 15815 15816
spec 73 17 7626
spec 15817 5 15818
subst 15796 15797 77 15814 15819
* 15791 1
* 1 15791
= 15821 15822
spec 66 18 1195
spec 15823 1 15824
subst 15793 15794 77 15820 15825
gen 15826
gen 15827
gen 15828
mp 81 15790 15829
intro 15830
* 17 14939
* 17 193
+ 69 15833
= 15832 15834
imp 72 15835
all 15836
* 5 1868
+ 59 15723
= 15838 15839
ind 72
* 17 1870
= 15842 1
= 69 1
+ 59 0
+ 69 0
= 15846 696
refl 15845
law 15848
subst 15847 0 15723 15738 15849
= 1 15846
add0 59
law 15852
subst 15851 15845 59 15853 15849
subst 15844 15845 15839 15850 15854
= 15842 70
refl 15838
law 15857
subst 15856 1868 1 1874 15858
subst 15843 59 15839 15855 15859
mp 15840 15841 15860
* 112 14953
= 15862 1
* 17 9
s 18
* 112 15865
= 15866 1
+ 68 17
* 112 18
+ 15869 112
= 15870 1
+ 71 17
+ 660 148
+ 15873 112
= 15874 1
+ 70 17
+ 69 15876
+ 148 112
+ 660 15878
= 15879 661
* 112 6
= 1 15881
mulS 17 1
law 15883
refl 15833
law 15885
subst 15882 15833 15876 15884 15886
refl 15877
law 15888
subst 15880 15876 15833 15887 15889
+ 15873 1
+ 660 674
= 15891 15892
+ 12619 1
+ 620 8
= 15894 15895
all 15896
spec 23 69 1195
spec 15897 70 15898
spec 15893 17 15899
subst 15875 15877 15834 15890 15900
= 15870 4126
refl 15868
law 15903
subst 15902 68 71 1195 15904
subst 15871 15872 15834 15901 15905
mulS 17 8
law 15907
subst 15867 15868 15834 15906 15908
= 15862 749
addS 5 1
law 15911
refl 15832
law 15913
subst 15910 14939 9 15912 15914
subst 15863 15864 15834 15909 15915
intro 15916
gen 15917
mp 15837 15861 15918
gen 15919
gen 15920
mp 75 15831 15921
intro 15922
= 15711 13597
imp 65 15924
all 15925
= 15717 48
ind 65
= 15723 1
* 0 5
= 1 15930
spec 49 1 1195
refl 48
law 15933
subst 15931 48 0 15932 15934
subst 15929 0 48 15935 15728
mp 15927 15928 15936
= 15758 1
= 15755 1
+ 64 5
* 6 17
= 1 15941
spec 62 1 1195
spec 61 5 15943
refl 13597
law 15945
subst 15942 13597 15940 15944 15946
= 15755 42
refl 15753
law 15949
subst 15948 59 64 1195 15950
subst 15939 15940 13597 15947 15951
subst 15938 15753 13597 15952 15761
intro 15953
gen 15954
mp 15926 15937 15955
gen 15956
mp 67 15923 15957
intro 15958
* 6 193
+ 15711 193
= 15960 15961
imp 61 15962
all 15963
+ 15717 0
= 13737 15965
ind 61
= 13741 1
+ 15723 0
= 1 15969
add0 15717
law 15971
refl 15965
law 15973
subst 15970 15965 15717 15972 15974
subst 12525 15717 15965 15975 15731
subst 15968 0 15965 15976 13745
mp 15966 15967 15977
* 168 6
= 15979 1
+ 10345 168
= 15981 1
+ 60 6
+ 69 5
+ 15984 168
= 15985 1
+ 60 5
s 15987
+ 15984 17
s 15989
= 15990 1
+ 15753 1
s 15992
+ 15755 5
s 15994
= 15995 1
+ 15753 193
+ 15755 6
= 15998 14941
refl 15997
law 16000
subst 15999 15753 15711 15764 16001
= 1 15998
addS 15753 1
law 16004
subst 16003 15997 15993 16005 16001
subst 15996 15997 15961 16002 16006
= 15990 193
+ 15984 1
+ 696 5
= 16009 16010
+ 884 1
+ 661 5
= 16012 16013
all 16014
spec 29 59 1195
spec 16015 1 16016
spec 16011 5 16017
refl 15988
law 16019
subst 16008 15987 15992 16018 16020
subst 15991 15993 15961 16007 16021
addS 60 5
law 16023
subst 15986 15988 15961 16022 16024
= 15981 14945
subst 16026 58 60 1195 13865
subst 15982 15983 15961 16025 16027
mulS 6 1
law 16029
subst 15980 13863 15961 16028 16030
intro 16031
gen 16032
mp 15964 15978 16033
gen 16034
mp 63 15959 16035
intro 16036
* 51 193
= 16038 193
imp 56 16039
all 16040
* 51 0
= 16042 0
ind 56
mul0 51
law 16045
mp 16043 16044 16046
* 51 6
= 16048 1
+ 55 51
+ 350 51
= 16051 1
+ 55 0
s 16053
+ 350 0
s 16055
= 16056 1
s 55
= 351 193
refl 16058
law 16060
subst 16059 55 1 1195 16061
= 16056 193
add0 55
law 16064
refl 16054
law 16066
subst 16063 16053 55 16065 16067
subst 16057 16058 193 16062 16068
addS 55 0
law 16070
subst 16052 16054 193 16069 16071
mulS 51 1
law 16073
subst 16049 16050 193 16072 16074
intro 16075
gen 16076
mp 16041 16047 16077
mp 57 16037 16078
intro 16079
= 7573 1
+ 15717 1
+ 15723 5
= 16083 1
= 16083 13
refl 16082
law 16086
subst 16085 15717 0 15728 16087
subst 16084 2 1 15697 16088
mulS 1 0
law 16090
subst 16081 16082 1 16089 16091
gen 16092
mp 54 16080 16093
intro 16094
* 0 193
= 16096 0
imp 49 16097
all 16098
* 0 0
= 16100 0
ind 49
mul0 0
law 16103
mp 16101 16102 16104
* 0 6
= 16106 1
+ 48 0
+ 15930 0
= 16109 1
add0 48
law 16111
subst 16110 48 0 1195 16112
mulS 0 1
law 16114
subst 16107 16108 0 16113 16115
intro 16116
gen 16117
mp 16099 16105 16118
mp 50 16095 16119
intro 16120
= 113 25
imp 16122 12337
= 128 8
= 127 5
imp 16124 16125
all 16126
spec 40 17 1195
spec 16127 5 16128
spec 16123 1 16129
= 135 1
= 15001 1
spec 14 5 1863
subst 16132 13 8 16133 1195
subst 16131 42 8 16134 15037
mp 36 16130 16135
intro 16136
gen 16137
gen 16138
gen 16139
mp 47 16121 16140
intro 16141
+ 17 193
= 16143 14939
imp 16144 37
imp 38 16145
all 16146
= 1870 1868
imp 16148 104
ind 38
subst 15677 1868 1 1874 1195
subst 637 1870 1 16151 14958
intro 16152
mp 16149 16150 16153
= 14996 9
inj 25 8
law 16156
+ 112 6
= 16158 1
subst 16159 14939 9 15912 1195
= 1 16158
addS 17 1
law 16162
refl 16143
law 16164
subst 16161 16143 14996 16163 16165
subst 14999 16143 9 16160 16166
mp 16155 16157 16167
mp 36 1195 16168
intro 16169
intro 16170
gen 16171
mp 16147 16154 16172
gen 16173
gen 16174
mp 41 16142 16175
intro 16176
+ 112 18
= 16178 1
+ 15791 5
= 16180 1
+ 7531 1
+ 17 112
+ 16183 1
= 16184 8242
spec 7485 17 7486
spec 16185 1 16186
= 16180 13
spec 4127 5 4128
refl 19
law 16190
subst 16188 18 7531 16189 16191
subst 16181 16182 31 16187 16192
= 1 16180
+ 15791 1
= 16195 8241
spec 4182 5 4183
spec 16196 1 16197
subst 16194 19 20 16198 16191
subst 16179 19 31 16193 16199
gen 16200
gen 16201
gen 16202
mp 35 16177 16203
intro 16204
+ 17 13
+ 135 17
= 1 16207
spec 4182 1 4183
spec 7484 5 16209
refl 26
law 16211
subst 16208 26 16206 16210 16212
= 16178 113
refl 20
law 16215
subst 16214 8 13 7768 16216
subst 16179 16206 26 16213 16217
subst 16181 20 26 16218 16198
gen 16219
gen 16220
gen 16221
mp 30 16205 16222
intro 16223
+ 18 193
+ 17 14939
= 16225 16226
imp 21 16227
all 16228
+ 8 0
+ 5 1868
= 16230 16231
ind 21
+ 18 0
= 16234 1
= 18 25
= 1 1870
refl 1868
law 16238
subst 16237 1868 1 1874 16239
refl 8
law 16241
subst 16236 1 1868 16240 16242
add0 8
law 16244
subst 16235 8 16231 16243 16245
mp 16232 16233 16246
+ 15791 6
= 16248 1
s 19
s 16180
= 16251 1
s 20
s 16178
= 16254 1
+ 17 9
+ 112 15865
= 16257 113
= 1 14953
subst 16259 14939 9 15912 14969
refl 16256
law 16261
subst 16258 9 14939 16260 16262
= 1 16257
addS 17 8
law 16265
subst 16264 16256 16253 16266 16262
subst 16255 16256 16226 16263 16267
= 16251 193
refl 16250
law 16270
subst 16269 19 20 1195 16271
subst 16252 16253 16226 16268 16272
addS 18 1
law 16274
subst 16249 16250 16226 16273 16275
intro 16276
gen 16277
mp 16229 16247 16278
gen 16279
gen 16280
mp 24 16224 16281
intro 16282
= 14939 10087
imp 14 16284
all 16285
= 1868 2
ind 14
+ 0 5
= 1 16289
refl 2
law 16291
subst 16290 2 1 15697 16292
subst 15675 1 2 16293 1874
mp 16287 16288 16294
= 15865 1
s 13
= 1 10090
spec 11 1 1195
spec 10 5 16299
subst 16298 10087 16297 16300 10137
= 15865 193
refl 9
law 16303
subst 16302 8 13 1195 16304
subst 16296 16297 10087 16301 16305
subst 14954 9 10087 16306 15912
intro 16307
gen 16308
mp 16286 16295 16309
gen 16310
mp 16 16283 16311
intro 16312
+ 6 193
s 14939
= 16314 16315
imp 10 16316
all 16317
+ 193 0
= 16319 1869
ind 10
+ 6 0
= 16322 1
subst 14892 1 1868 16240 14915
add0 193
law 16325
subst 16323 193 1869 16324 16326
mp 16320 16321 16327
+ 168 6
= 16329 1
s 7
s 10093
= 16332 1
s 9
s 15865
= 16335 193
refl 16334
law 16337
subst 16336 9 14939 16260 16338
= 16332 193
refl 16331
law 16341
subst 16340 7 9 1195 16342
subst 16333 16334 16315 16339 16343
addS 6 1
law 16345
subst 16330 16331 16315 16344 16346
intro 16347
gen 16348
mp 16318 16328 16349
gen 16350
mp 12 16313 16351
intro 16352
+ 0 193
= 16354 193
imp 3 16355
all 16356
+ 0 0
= 16358 0
ind 3
add0 0
law 16361
mp 16359 16360 16362
+ 0 6
= 16364 1
s 2
s 16289
= 16367 193
refl 16366
law 16369
subst 16368 2 1 1195 16370
addS 0 1
law 16372
subst 16365 16366 193 16371 16373
intro 16374
gen 16375
mp 16357 16363 16376
mp 4 16353 16377"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((((((∀ n11 : Nat, (((n3 + n11) = n2) → False)) → False) → ((n3 + n4) = n2)) → ((((∀ n11 : Nat, (((n2 + n11) = n3) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, (((n0 + n11) = ((n1 + n0) * n5)) → False)) → False) → ((n0 + n6) = ((n1 + n0) * n5))) → ((((∀ n11 : Nat, (((((n1 + n0) * n5) + n11) = n0) → False)) → False) → (n6 = 0)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, (((n0 + n11) = ((n1 + n0) * n7)) → False)) → False) → ((n0 + n8) = ((n1 + n0) * n7))) → ((((∀ n11 : Nat, (((((n1 + n0) * n7) + n11) = n0) → False)) → False) → (n8 = 0)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n9) → False)) → False) → ((((n9 * n10) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → (n6 = n10))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 + n4) = n2)) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((((∃ n11 : Nat, ((n3 + n11) = n2)) → ((n3 + n4) = n2)) ∧ ((∃ n11 : Nat, ((n2 + n11) = n3)) → (n4 = 0))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n5)))))))) → ((((∃ n11 : Nat, ((n0 + n11) = ((n1 + n0) * n5))) → ((n0 + n6) = ((n1 + n0) * n5))) ∧ ((∃ n11 : Nat, ((((n1 + n0) * n5) + n11) = n0)) → (n6 = 0))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n7)))))))) → ((((∃ n11 : Nat, ((n0 + n11) = ((n1 + n0) * n7))) → ((n0 + n8) = ((n1 + n0) * n7))) ∧ ((∃ n11 : Nat, ((((n1 + n0) * n7) + n11) = n0)) → (n8 = 0))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n9)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n9)) ∧ (((n9 * n10) + n11) = n8))))) → (n6 = n10))))))))))))))))))))) :=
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
