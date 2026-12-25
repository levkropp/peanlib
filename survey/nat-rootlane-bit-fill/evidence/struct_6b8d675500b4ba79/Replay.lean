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
  peanis_table% "v n3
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
= 10 3
imp 11 6
s 4
+ 13 1
* 4 10
s 15
= 14 16
imp 17 6
all 18
imp 19 6
v n2
* 1 16
+ 22 4
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 1
v n7
= 32 33
imp 34 6
all 35
imp 36 6
s 10
+ 38 1
* 31 0
s 40
= 39 41
imp 42 6
all 43
imp 44 6
v n4
* 1 41
+ 47 10
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 45 53
imp 54 6
* 10 13
s 56
+ 57 1
s 31
* 59 0
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 1 61
+ 66 56
= 46 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 55 74
imp 37 75
all 76
all 77
s 46
+ 79 1
v n5
s 81
* 82 10
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 1 84
+ 89 46
= 21 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 78 98
imp 99 6
imp 100 6
imp 30 101
imp 102 6
imp 103 6
all 104
imp 105 6
imp 106 6
all 107
imp 108 6
+ 81 1
+ 46 81
* 111 21
= 110 112
imp 113 6
all 114
imp 115 6
+ 46 1
+ 0 46
* 118 10
= 117 119
imp 116 120
+ 112 1
= 122 81
imp 123 6
all 124
imp 125 6
= 1 3
imp 126 127
imp 128 6
imp 121 129
imp 130 6
imp 131 127
imp 109 132
all 133
all 134
imp 135 6
imp 12 136
imp 9 137
all 138
all 139
all 140"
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
imp 432 201
imp 117 191
imp 895 89
imp 894 896
imp 897 89
imp 898 89
all 899
imp 900 89
all 901
all 902
= 619 112
imp 904 89
all 905
imp 906 89
s 133
+ 908 1
= 909 135
imp 910 89
all 911
imp 912 89
imp 108 913
imp 907 914
all 915
all 916
all 917
all 918
* 5 569
s 920
+ 921 1
= 922 258
imp 923 89
all 924
imp 925 89
+ 263 920
= 127 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 926 932
imp 933 89
imp 251 934
imp 236 935
all 936
all 937
= 722 219
imp 939 89
all 940
imp 941 89
+ 224 112
= 17 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 942 948
imp 949 89
imp 950 89
imp 938 951
imp 952 89
imp 953 89
imp 232 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
= 1 51
imp 962 963
all 964
all 965
= 722 859
imp 967 89
all 968
imp 969 89
+ 864 112
= 17 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 978 89
imp 853 979
imp 980 89
imp 981 89
imp 232 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
= 169 576
imp 991 89
all 992
imp 993 89
* 5 747
s 995
+ 996 1
= 997 258
imp 998 89
all 999
imp 1000 89
+ 263 995
= 127 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
imp 251 1009
imp 994 1010
all 1011
all 1012
* 620 5
s 1014
= 722 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 112
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1013 1029
imp 1030 89
imp 1031 89
imp 232 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
* 1 112
= 5 1041
imp 1042 89
imp 1040 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 990 1048
all 1049
all 1050
all 1051
imp 845 302
all 1053
all 1054
imp 302 1055
all 1056
imp 898 894
all 1058
all 1059
all 1060
* 5 216
s 1062
+ 1063 1
= 1064 258
imp 1065 89
all 1066
imp 1067 89
+ 263 1062
= 127 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 251 1076
imp 740 1077
all 1078
all 1079
imp 1080 834
imp 1081 89
imp 1082 89
imp 232 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
hyp
spec 892 216 1095
spec 1094 1 1096
+ 252 1
+ 127 252
* 1099 17
= 1098 1100
imp 1101 89
all 1102
imp 1103 89
+ 112 127
* 1105 5
= 128 1106
imp 1104 1107
+ 1100 1
= 1109 252
imp 1110 89
all 1111
imp 1112 89
imp 1113 191
imp 1114 89
imp 1108 1115
imp 1116 89
imp 1117 89
all 1118
+ 252 569
* 1120 112
= 25 1121
imp 1122 89
all 1123
imp 1124 89
= 8 1100
imp 1125 1126
+ 1121 1
= 1128 17
imp 1129 89
all 1130
imp 1131 89
imp 1132 191
imp 1133 89
imp 1127 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
+ 17 112
* 1140 1
spec 902 1141 1095
spec 1139 112 1142
+ 620 1
= 1144 252
imp 1145 89
all 1146
imp 1147 89
spec 181 127 1095
= 1144 1100
imp 1150 89
all 1151
imp 1152 89
+ 846 1
= 1154 1121
imp 1155 89
all 1156
imp 1157 89
= 1128 5
imp 1159 89
all 1160
imp 1161 89
= 1154 5
imp 1163 89
all 1164
imp 1165 89
imp 1162 1166
imp 1158 1167
s 576
+ 1169 1
= 1170 17
imp 1171 89
all 1172
imp 1173 89
= 1170 5
imp 1175 89
all 1176
imp 1177 89
imp 108 1178
imp 1174 1179
all 1180
spec 125 618 1095
spec 1181 1106 1182
spec 1168 127 1183
+ 1099 1
= 1185 1100
imp 1186 89
all 1187
imp 1188 89
= 1144 1099
imp 1190 89
all 1191
imp 1192 89
= 1154 1120
imp 1194 89
all 1195
imp 1196 89
+ 1120 1
= 1198 5
imp 1199 89
all 1200
imp 1201 89
imp 1202 1166
imp 1197 1203
spec 1181 1105 1182
spec 1204 1106 1205
+ 0 252
s 1207
+ 1208 1
= 1209 1099
imp 1210 89
all 1211
imp 1212 89
= 1144 1208
imp 1214 89
all 1215
imp 1216 89
+ 0 569
s 1218
= 1154 1219
imp 1220 89
all 1221
imp 1222 89
+ 1219 1
= 1224 5
imp 1225 89
all 1226
imp 1227 89
imp 1228 1166
imp 1223 1229
+ 0 127
s 1231
spec 1181 1232 1182
spec 1230 1105 1233
= 618 1232
= 620 1
imp 1236 1166
spec 110 618 1095
spec 1237 1232 1238
+ 51 127
= 1 1208
= 1208 1
+ 127 51
+ 1 252
= 1098 1244
spec 15 127 1095
spec 1245 51 1246
+ 252 51
= 1 1248
= 1248 1
+ 127 0
s 1251
+ 252 0
s 1253
= 1254 193
add0 127
law 1256
refl 1252
law 1258
subst 1255 1251 127 1257 1259
addS 127 0
law 1261
subst 1250 1252 618 1260 1262
refl 1243
law 1264
subst 1249 1243 618 1263 1265
= 1208 193
spec 3 127 1095
refl 1232
law 1269
subst 1267 1231 127 1268 1270
subst 1242 618 1243 1266 1271
subst 1242 1243 1240 1247 1272
subst 1241 1232 1240 1273 1270
subst 1236 1243 1240 1247 1266
subst 1236 1240 1232 1274 1275
mp 1235 1239 1276
mp 1217 1234 1277
= 1185 1099
imp 1279 89
all 1280
imp 1281 89
= 1224 1120
imp 1283 89
all 1284
imp 1285 89
imp 1202 1228
imp 1286 1287
+ 0 576
s 1289
+ 1290 1
= 1291 17
imp 1292 89
all 1293
imp 1294 89
= 1291 5
imp 1296 89
all 1297
imp 1298 89
imp 108 1299
imp 1295 1300
all 1301
spec 125 1232 1095
spec 1302 1105 1303
spec 1288 1105 1304
= 1098 252
imp 1306 89
all 1307
imp 1308 89
= 289 252
imp 1310 89
all 1311
imp 1312 89
+ 569 1
= 1314 5
imp 1315 89
all 1316
imp 1317 89
= 1224 532
imp 1319 89
all 1320
imp 1321 89
imp 1318 1322
imp 1313 1323
= 289 569
imp 1325 89
all 1326
imp 1327 89
+ 0 17
s 1329
+ 1330 1
+ 569 5
= 1331 1332
imp 1333 89
all 1334
imp 1335 89
imp 108 1336
imp 1328 1337
all 1338
= 1331 135
imp 1340 89
all 1341
imp 1342 89
imp 108 1343
imp 550 1344
all 1345
all 1346
spec 918 0 1095
spec 1347 112 1348
spec 1339 127 1349
spec 1324 127 1350
= 0 112
imp 1352 89
= 2 127
imp 1354 89
all 1355
imp 1356 89
= 0 1
imp 1358 89
imp 1359 302
imp 97 1360
spec 210 0 1095
spec 1361 112 1362
spec 97 112 1095
mp 1357 1363 1364
= 112 0
refl 0
law 1367
subst 191 0 112 1095 1368
mp 1366 1095 1369
intro 1370
mp 1353 1365 1371
mp 417 1351 1372
spec 92 127 1095
mp 1309 1373 1374
mp 1213 1305 1375
= 1105 1105
= 1099 1
imp 1378 1202
spec 110 1105 1095
spec 1379 1105 1380
refl 1105
law 1382
mp 1377 1381 1383
mp 1282 1376 1384
mp 1213 1278 1385
mp 1193 1206 1386
* 1099 51
+ 1388 1
= 1389 1100
imp 1390 89
all 1391
imp 1392 89
= 1185 1388
imp 1394 89
all 1395
imp 1396 89
* 1120 51
= 1198 1398
imp 1399 89
all 1400
imp 1401 89
+ 1398 1
= 1403 5
imp 1404 89
all 1405
imp 1406 89
imp 1407 1202
imp 1402 1408
+ 569 576
+ 1410 1
= 1411 17
imp 1412 89
all 1413
imp 1414 89
= 1411 5
imp 1416 89
all 1417
imp 1418 89
imp 108 1419
imp 1415 1420
all 1421
* 1105 51
spec 125 1105 1095
spec 1422 1423 1424
spec 1409 1106 1425
= 1105 1423
spec 1379 1423 1380
= 1 1388
= 1388 1
* 112 51
* 127 51
+ 1431 1432
* 252 51
+ 1432 1434
= 1435 1
+ 112 1432
+ 127 1434
= 1438 128
spec 53 127 1095
refl 1437
law 1441
subst 1439 1432 127 1440 1442
+ 1 1434
= 1435 1444
spec 53 112 1095
refl 1433
law 1447
subst 1445 1431 112 1446 1448
subst 1436 1437 1105 1443 1449
* 1099 1
* 127 1
* 252 1
+ 1452 1453
= 1451 1454
* 532 1
+ 1453 59
= 1456 1457
all 1458
spec 80 112 1095
spec 1459 127 1460
spec 1455 51 1461
subst 1430 1433 1105 1450 1462
refl 1423
law 1464
subst 1429 1423 1105 1463 1465
mp 1427 1428 1466
mp 1397 1426 1467
= 1109 1100
imp 1469 89
all 1470
imp 1471 89
= 1403 1121
imp 1473 89
all 1474
imp 1475 89
imp 1162 1407
imp 1476 1477
* 1410 51
+ 1479 1
= 1480 17
imp 1481 89
all 1482
imp 1483 89
= 1480 5
imp 1485 89
all 1486
imp 1487 89
imp 108 1488
imp 1484 1489
all 1490
spec 125 1423 1095
spec 1491 1106 1492
spec 1478 1106 1493
= 1198 1120
imp 1495 89
all 1496
imp 1497 89
* 1120 5
= 1403 1499
imp 1500 89
all 1501
imp 1502 89
imp 302 1503
imp 1498 1504
= 1411 1410
imp 1506 89
all 1507
imp 1508 89
* 1410 17
+ 1510 1
* 1410 5
= 1511 1512
imp 1513 89
all 1514
imp 1515 89
imp 108 1516
imp 1509 1517
all 1518
+ 576 747
+ 1520 1
= 1521 112
imp 1522 89
all 1523
imp 1524 89
* 1520 17
+ 1526 1
= 1527 148
imp 1528 89
all 1529
imp 1530 89
imp 108 1531
imp 1525 1532
all 1533
all 1534
spec 157 1105 1095
spec 1535 1105 1536
spec 1519 51 1537
spec 1505 5 1538
spec 92 1105 1095
mp 1282 1539 1540
imp 994 1077
all 1542
all 1543
= 619 1015
imp 1545 89
all 1546
imp 1547 89
+ 1020 127
= 17 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1544 1557
imp 1558 89
imp 1559 89
imp 232 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
= 169 747
imp 1569 89
all 1570
imp 1571 89
imp 1572 1077
all 1573
all 1574
* 846 5
s 1576
= 722 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 112
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
imp 1575 1591
imp 1592 89
imp 1593 89
imp 232 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 302
imp 1091 302
all 1604
= 289 216
imp 1606 89
all 1607
imp 1608 89
spec 1056 216 1095
spec 293 51 1095
mp 1609 1610 1611
spec 1605 17 1612
spec 1603 5 1613
mp 1568 1614 1095
mp 298 1541 1615
mp 1393 1494 1616
= 1106 1106
= 1100 1
imp 1619 1162
spec 110 1106 1095
spec 1620 1106 1621
refl 1106
law 1623
mp 1618 1622 1624
mp 1472 1617 1625
mp 1393 1468 1626
mp 1189 1387 1627
mp 1153 1184 1628
= 1106 127
spec 1620 127 1621
= 1 5
refl 1
law 1633
subst 1632 1 0 1095 1634
subst 1306 0 1 1635 1257
= 1 532
= 1314 1121
imp 1638 89
all 1639
imp 1640 89
imp 1641 1101
= 1128 569
imp 1643 89
all 1644
imp 1645 89
imp 1646 191
imp 1647 89
imp 1642 1648
imp 1649 89
imp 1650 1642
* 1410 127
= 25 1652
imp 1653 89
all 1654
imp 1655 89
= 8 1121
imp 1656 1657
+ 1652 1
= 1659 17
imp 1660 89
all 1661
imp 1662 89
imp 1663 191
imp 1664 89
imp 1658 1665
imp 1666 89
imp 1667 1658
all 1668
spec 1060 1106 1095
spec 1669 127 1670
spec 1651 1 1671
mp 1117 1672 1095
= 1098 1099
imp 1674 89
all 1675
imp 1676 89
= 1314 1120
imp 1678 89
all 1679
imp 1680 89
imp 1202 1318
imp 1681 1682
+ 576 1
= 1684 17
imp 1685 89
all 1686
imp 1687 89
= 1684 5
imp 1689 89
all 1690
imp 1691 89
imp 108 1692
imp 1688 1693
all 1694
spec 125 127 1095
spec 1695 1105 1696
spec 1683 1106 1697
+ 1207 1
= 1699 1099
imp 1700 89
all 1701
imp 1702 89
= 1098 1207
imp 1704 89
all 1705
imp 1706 89
= 1314 1218
imp 1708 89
all 1709
imp 1710 89
+ 1218 1
= 1712 5
imp 1713 89
all 1714
imp 1715 89
imp 1716 1318
imp 1711 1717
spec 1695 1231 1696
spec 1718 1105 1719
= 127 1231
= 252 1
imp 1722 1318
spec 110 127 1095
spec 1723 1231 1724
= 1 1207
refl 1231
law 1727
subst 1726 1231 127 1268 1728
mp 1721 1725 1729
mp 1707 1720 1730
= 1712 1120
imp 1732 89
all 1733
imp 1734 89
imp 1202 1716
imp 1735 1736
+ 1289 1
= 1738 17
imp 1739 89
all 1740
imp 1741 89
= 1738 5
imp 1743 89
all 1744
imp 1745 89
imp 108 1746
imp 1742 1747
all 1748
spec 125 1231 1095
spec 1749 1105 1750
spec 1737 1105 1751
= 2 252
imp 1753 89
all 1754
imp 1755 89
= 1712 532
imp 1757 89
all 1758
imp 1759 89
imp 1318 1760
imp 1756 1761
= 2 569
imp 1763 89
all 1764
imp 1765 89
+ 1329 1
= 1767 1332
imp 1768 89
all 1769
imp 1770 89
imp 108 1771
imp 1766 1772
all 1773
= 2 112
imp 1775 89
all 1776
imp 1777 89
= 1767 135
imp 1779 89
all 1780
imp 1781 89
imp 108 1782
imp 1778 1783
all 1784
all 1785
spec 144 0 1095
spec 1786 112 1787
spec 1774 127 1788
spec 1762 127 1789
mp 1357 1790 1364
mp 1309 1791 1374
mp 1703 1752 1792
mp 1282 1793 1384
mp 1703 1731 1794
mp 1677 1698 1795
mp 1189 1796 1627
mp 1104 1673 1797
refl 128
law 1799
subst 1637 128 1106 1798 1800
subst 1619 128 127 1636 1801
mp 1630 1631 1802
mp 1113 1629 1803
mp 1148 1149 1804
intro 1805
= 1144 1577
imp 1807 89
all 1808
imp 1809 89
+ 1582 252
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1575 1819
imp 1820 89
imp 1821 89
imp 232 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1650 191
imp 1830 1831
= 169 780
imp 1833 89
all 1834
imp 1835 89
imp 1836 1077
all 1837
all 1838
* 1169 5
s 1840
= 619 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 127
= 17 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
imp 1854 89
imp 1839 1855
imp 1856 89
imp 1857 89
imp 232 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
= 1684 1510
imp 1867 89
all 1868
imp 1869 89
= 1314 1499
imp 1870 1871
= 1511 576
imp 1873 89
all 1874
imp 1875 89
imp 1876 191
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 191
imp 1866 1881
all 1882
spec 1883 5 1095
spec 1832 1 1884
mp 1568 1885 1095
mp 1117 1886 1095
mp 191 1806 1887
mp 89 1095 1888
intro 1889
gen 1890
mp 1119 1143 1891
intro 1892
dne 1893
mp 89 1095 1894
intro 1895
gen 1896
mp 1093 1097 1897
intro 1898
dne 1899
intro 1900
intro 1901
intro 1902
gen 1903
gen 1904
gen 1905
intro 1906
mp 894 1095 1095
intro 1908
intro 1909
mp 897 1095 1910
intro 1911
dne 1912
mp 432 1913 1095
intro 1914
intro 1915
gen 1916
gen 1917
gen 1918
mp 1061 1907 1919
intro 1920
imp 990 302
all 1922
imp 1054 1923
all 1924
imp 962 302
all 1926
ind 1054
imp 236 830
all 1929
all 1930
imp 1931 951
imp 1932 89
imp 1933 89
imp 232 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 963
spec 965 5 1095
spec 1943 1 1944
mp 962 1945 1095
subst 1632 1 51 1946 1634
spec 92 51 1095
subst 302 51 1 1947 1948
intro 1949
gen 1950
mp 1927 1928 1951
= 169 1169
imp 1953 89
all 1954
imp 1955 89
imp 1956 1010
all 1957
all 1958
s 620
* 1960 5
s 1961
= 722 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 112
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1959 1976
imp 1977 89
imp 1978 89
imp 232 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
* 5 780
s 1988
+ 1989 1
= 1990 258
imp 1991 89
all 1992
imp 1993 89
+ 263 1988
= 127 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1994 2000
imp 2001 89
imp 251 2002
imp 1572 2003
all 2004
all 2005
imp 2006 1591
imp 2007 89
imp 2008 89
imp 232 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
* 1 127
= 5 2018
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1987 2025
imp 850 2003
all 2027
all 2028
imp 2029 979
imp 2030 89
imp 2031 89
imp 232 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
v n10
* 5 2041
s 2042
+ 2043 1
= 2044 258
imp 2045 89
all 2046
imp 2047 89
+ 263 2042
= 127 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 251 2056
imp 994 2057
all 2058
all 2059
imp 2060 1029
imp 2061 89
imp 2062 89
imp 232 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
* 1 252
= 5 2072
imp 2073 89
imp 2071 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2040 2079
all 2080
spec 1051 17 1095
spec 2081 5 2082
spec 2026 1 2083
mp 990 2084 1095
= 1 17
mp 1042 1095 1095
intro 2087
intro 2088
mp 1044 1095 2089
intro 2090
dne 2091
refl 5
law 2093
subst 2086 5 1041 2092 2094
spec 309 1 1095
spec 308 112 2096
imp 2017 302
spec 2098 1 1095
mp 1040 1095 1095
intro 2100
intro 2101
mp 1044 1095 2102
intro 2103
dne 2104
mp 1040 2099 2105
mp 302 2097 2106
mp 417 2107 1095
subst 302 1041 5 2095 2108
mp 298 1095 2109
intro 2110
gen 2111
mp 1047 2085 2112
intro 2113
dne 2114
intro 2115
gen 2116
intro 2117
gen 2118
mp 1925 1952 2119
intro 2120
gen 2121
mp 1057 1921 2122
intro 2123
= 17 2018
imp 2125 89
imp 2017 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 1836 2057
all 2132
all 2133
= 722 1841
imp 2135 89
all 2136
imp 2137 89
+ 1846 112
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 2134 2147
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
= 112 2072
imp 2159 89
imp 2158 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
* 620 17
s 2166
= 7 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 5
= 112 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
imp 2180 89
all 2181
= 252 244
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 242 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
all 2192
spec 393 5 1095
spec 2193 1 2194
spec 391 112 2195
= 169 2041
imp 2197 89
all 2198
imp 2199 89
v n11
* 5 2201
s 2202
+ 2203 1
= 2204 258
imp 2205 89
all 2206
imp 2207 89
+ 263 2202
= 127 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
imp 251 2216
imp 2200 2217
all 2218
all 2219
s 747
* 2221 5
s 2222
= 722 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 112
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
imp 2236 89
imp 2220 2237
imp 2238 89
imp 2239 89
imp 232 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
* 1 569
= 127 2249
imp 2250 89
imp 2248 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
spec 2254 1 1095
= 127 225
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 223 2262
imp 2263 89
= 569 244
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 242 2269
imp 2270 89
= 569 1995
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 1994 2276
imp 2277 89
imp 2271 2278
imp 1572 2279
all 2280
all 2281
= 169 1577
imp 2283 89
all 2284
imp 2285 89
+ 1582 17
= 127 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
imp 2294 89
imp 2282 2295
imp 2296 89
imp 2297 89
imp 2264 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
spec 2156 17 1095
* 51 17
s 2305
= 217 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 51
= 112 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
* 256 127
s 2320
= 997 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 995
= 252 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
imp 804 2334
imp 994 2335
all 2336
all 2337
imp 2338 2181
imp 2339 89
imp 2340 89
imp 2319 2341
imp 2342 89
spec 2301 5 1095
mp 2319 1095 1095
= 722 2221
imp 2346 89
all 2347
imp 2348 89
= 7 441
imp 2350 89
all 2351
imp 2352 89
* 1 441
+ 2354 5
= 569 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
s 356
* 2363 252
s 2364
= 1990 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 1988
= 569 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2362 2378
imp 2349 2379
s 780
= 169 2381
imp 2382 89
all 2383
imp 2384 89
* 256 569
s 2386
= 2044 2387
imp 2388 89
all 2389
imp 2390 89
* 1 2387
+ 2392 2042
= 576 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2391 2398
imp 2399 89
imp 585 2400
imp 2385 2401
all 2402
spec 2403 5 1095
spec 2380 1 2404
= 1684 1169
imp 2406 89
all 2407
imp 2408 89
= 722 747
imp 2410 89
all 2411
imp 2412 89
+ 747 1
= 2414 5
imp 2415 89
all 2416
imp 2417 89
= 722 5
imp 2419 89
all 2420
imp 2421 89
imp 2418 2422
imp 2413 2423
= 619 17
imp 2425 89
all 2426
imp 2427 89
= 619 5
imp 2429 89
all 2430
imp 2431 89
imp 108 2432
imp 2428 2433
all 2434
spec 125 6 1095
spec 2435 569 2436
spec 2424 846 2437
mp 994 2438 1095
spec 102 569 1095
mp 2409 2439 2440
mp 1956 2405 2441
mp 804 2442 1095
intro 2443
intro 2444
gen 2445
gen 2446
mp 2338 1095 2447
mp 2180 2448 1095
intro 2449
mp 2340 2345 2450
intro 2451
mp 2343 2344 2452
intro 2453
mp 2303 2304 2454
intro 2455
mp 2158 1095 2456
* 1960 17
s 2458
= 922 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 920
= 112 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
= 619 2459
imp 2473 89
all 2474
imp 2475 89
+ 2464 127
= 112 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
s 846
* 2485 112
s 2486
= 1144 2487
imp 2488 89
all 2489
imp 2490 89
* 1 2487
+ 2492 252
= 127 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
= 7 2487
imp 2501 89
all 2502
imp 2503 89
+ 2492 5
= 127 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
= 127 1
imp 2512 2513
imp 2500 2514
s 1169
* 2516 127
s 2517
= 169 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 17
= 252 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
= 7 2518
imp 2532 89
all 2533
imp 2534 89
+ 2523 5
= 252 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2535 2541
imp 2542 89
imp 2543 104
imp 2531 2544
all 2545
= 169 441
imp 2547 89
all 2548
imp 2549 89
+ 2354 17
= 569 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2362 104
imp 2558 2559
all 2560
all 2561
= 576 519
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 517 2567
imp 2568 89
= 576 674
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 673 2574
imp 2575 89
imp 2576 104
imp 2569 2577
all 2578
all 2579
all 2580
spec 687 17 1095
spec 2581 5 2582
spec 2562 618 2583
spec 2546 112 2584
spec 2515 2072 2585
mp 2484 2586 1095
= 1144 620
imp 2588 89
all 2589
imp 2590 89
= 1154 846
imp 2592 89
all 2593
imp 2594 89
* 846 112
s 2596
= 7 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 5
= 127 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
= 817 2487
imp 2611 89
all 2612
imp 2613 89
+ 2492 815
= 127 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2610 2622
imp 2595 2623
imp 1956 2335
all 2625
spec 2626 127 1095
spec 2624 1 2627
spec 92 618 1095
mp 2591 2628 2629
mp 2180 2630 1095
mp 2472 2587 2631
mp 2159 2457 2632
intro 2633
mp 2162 2257 2634
intro 2635
mp 2256 1095 2636
intro 2637
gen 2638
mp 2182 2196 2639
intro 2640
dne 2641
intro 2642
mp 978 1095 1095
intro 2644
intro 2645
mp 980 1095 2646
intro 2647
dne 2648
mp 978 2643 2649
intro 2650
mp 853 1095 1095
intro 2652
intro 2653
mp 980 1095 2654
intro 2655
dne 2656
mp 853 2651 2657
intro 2658
mp 981 1095 1095
intro 2660
intro 2661
mp 983 1095 2662
intro 2663
dne 2664
mp 981 2659 2665
intro 2666
mp 232 1095 1095
intro 2668
intro 2669
mp 983 1095 2670
intro 2671
dne 2672
mp 232 2667 2673
intro 2674
mp 984 2675 1095
mp 2165 1095 2676
intro 2677
gen 2678
mp 986 1095 2679
intro 2680
dne 2681
mp 2131 1095 2682
intro 2683
gen 2684
mp 989 1095 2685
intro 2686
dne 2687
intro 2688
gen 2689
gen 2690
gen 2691
mp 1052 2124 2692
intro 2693
= 5 51
= 17 51
= 619 2306
imp 2697 89
all 2698
imp 2699 89
+ 2311 127
= 112 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
= 7 2306
imp 2709 89
all 2710
imp 2711 89
+ 2311 5
= 112 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
= 112 1
imp 2720 2721
imp 2708 2722
* 51 112
s 2724
= 169 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 17
= 127 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
= 7 2725
imp 2739 89
all 2740
imp 2741 89
+ 2730 5
= 127 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 2750 104
imp 2738 2751
all 2752
= 569 519
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 517 2758
imp 2759 89
= 569 674
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 673 2765
imp 2766 89
imp 2767 104
imp 2760 2768
all 2769
all 2770
all 2771
spec 687 5 1095
spec 2772 1 2773
spec 685 0 2774
spec 2753 17 2775
spec 2723 51 2776
mp 950 2777 1095
mp 232 2778 1095
intro 2779
mp 950 1095 1095
intro 2781
intro 2782
mp 952 1095 2783
intro 2784
dne 2785
mp 950 2780 2786
intro 2787
mp 938 1095 1095
intro 2789
intro 2790
mp 952 1095 2791
intro 2792
dne 2793
mp 938 2788 2794
intro 2795
mp 953 1095 1095
intro 2797
intro 2798
mp 955 1095 2799
intro 2800
dne 2801
mp 953 2796 2802
intro 2803
mp 955 1095 2670
intro 2805
dne 2806
mp 232 2804 2807
intro 2808
mp 956 2809 1095
mp 2696 1095 2810
intro 2811
gen 2812
mp 958 1095 2813
intro 2814
dne 2815
mp 2695 1095 2816
intro 2817
gen 2818
mp 961 1095 2819
intro 2820
dne 2821
intro 2822
gen 2823
gen 2824
mp 966 2694 2825
intro 2826
+ 618 17
+ 2828 1
= 2829 135
imp 2830 89
all 2831
imp 2832 89
= 909 2828
imp 2834 89
all 2835
imp 2836 89
+ 252 112
s 2838
+ 2839 1
+ 620 112
= 2840 2841
imp 2842 89
all 2843
imp 2844 89
+ 2841 1
= 2846 5
imp 2847 89
all 2848
imp 2849 89
= 2840 5
imp 2851 89
all 2852
imp 2853 89
imp 2850 2854
imp 2845 2855
+ 569 127
s 2857
+ 2858 1
= 2859 17
imp 2860 89
all 2861
imp 2862 89
= 2859 5
imp 2864 89
all 2865
imp 2866 89
imp 108 2867
imp 2863 2868
all 2869
+ 356 5
s 135
spec 125 2872 1095
spec 2870 2871 2873
spec 2856 25 2874
= 2872 2871
= 908 1
imp 2877 2854
spec 110 2872 1095
spec 2878 2871 2879
= 1 2828
s 128
= 619 2882
spec 11 112 1095
spec 2883 5 2884
refl 2871
law 2886
subst 2881 2871 2872 2885 2887
mp 2876 2880 2888
mp 2837 2875 2889
= 1144 127
imp 2891 89
all 2892
imp 2893 89
+ 127 5
= 2846 2895
imp 2896 89
all 2897
imp 2898 89
imp 121 2899
imp 2894 2900
= 1154 252
imp 2902 89
all 2903
imp 2904 89
+ 846 17
+ 2906 1
= 2907 532
imp 2908 89
all 2909
imp 2910 89
imp 108 2911
imp 2905 2912
all 2913
= 1170 112
imp 2915 89
all 2916
imp 2917 89
+ 1169 17
+ 2919 1
= 2920 135
imp 2921 89
all 2922
imp 2923 89
imp 108 2924
imp 2918 2925
all 2926
all 2927
spec 144 356 1095
spec 2928 17 2929
spec 2914 5 2930
spec 2901 1 2931
mp 907 2932 1095
mp 108 2933 1095
mp 2833 2890 2934
intro 2935
intro 2936
gen 2937
gen 2938
gen 2939
gen 2940
mp 919 2827 2941
intro 2942
imp 345 337
spec 206 5 1095
spec 2944 1 2945
mp 200 2946 1095
= 113 127
imp 2948 89
all 2949
imp 2950 89
imp 2951 429
imp 132 191
imp 2953 89
imp 2952 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
spec 2957 1 1095
intro 1095
mp 894 1095 2961
mp 117 1095 1095
intro 2963
dne 2964
intro 2965
mp 895 2962 2966
intro 2967
mp 898 2960 2968
intro 2969
mp 2959 1095 2970
intro 2971
gen 2972
mp 203 2947 2973
intro 2974
dne 2975
mp 901 1095 2976
intro 2977
+ 1 0
= 2979 5
imp 204 2980
= 0 0
imp 108 2982
imp 2983 89
imp 2981 2984
imp 2985 89
spec 899 0 1095
+ 5 0
= 2988 1
spec 214 1 1095
spec 213 5 2990
mp 204 2991 1095
mp 108 2992 1095
add0 1
law 2994
subst 2989 1 5 2993 2995
intro 2996
mp 2981 1095 2997
intro 1368
mp 2983 2998 2999
intro 3000
mp 2986 2987 3001
intro 3002
mp 901 1095 3003
intro 3004
mp 200 2978 3005
intro 3006
dne 3007
gen 3008
gen 3009
mp 903 2943 3010
intro 3011
imp 990 89
all 3013
imp 3014 89
imp 891 3015
all 3016
imp 962 89
all 3018
imp 3019 89
ind 891
spec 3018 51 1095
spec 287 1 1095
mp 287 3022 3023
intro 3024
mp 3020 3021 3025
imp 1987 89
all 3027
imp 3028 89
* 1 17
spec 3027 3030 1095
* 112 569
s 3032
+ 3033 1
= 3034 1962
imp 3035 89
all 3036
imp 3037 89
+ 1967 3032
= 17 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3038 3044
imp 3045 89
imp 3046 89
imp 1959 3047
imp 3048 89
imp 3049 89
imp 232 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 1040 3058
imp 740 2003
all 3060
all 3061
imp 3062 834
imp 3063 89
imp 3064 89
imp 232 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
* 112 576
s 3074
+ 3075 1
= 3076 859
imp 3077 89
all 3078
imp 3079 89
+ 864 3074
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 3088 89
imp 2029 3089
imp 3090 89
imp 3091 89
imp 232 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3073 3100
all 3101
spec 887 17 1095
spec 3102 5 3103
spec 3059 1 3104
mp 845 3105 1095
mp 884 3031 3106
intro 3107
mp 3029 1095 3108
intro 3109
gen 3110
mp 890 1095 3111
intro 3112
dne 3113
intro 3114
gen 3115
mp 3017 3026 3116
gen 3117
mp 893 3012 3118
intro 3119
* 127 569
s 3121
+ 3122 1
= 3123 1962
imp 3124 89
all 3125
imp 3126 89
+ 1967 3121
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3127 3133
imp 3134 89
imp 3135 89
imp 1959 3136
imp 3137 89
imp 3138 89
imp 232 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
= 169 2221
imp 3148 89
all 3149
imp 3150 89
imp 3151 2003
all 3152
all 3153
* 252 576
s 3155
+ 3156 1
* 2485 5
s 3158
= 3157 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 3155
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 3154 3173
imp 3174 89
imp 3175 89
imp 232 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
= 7 438
imp 3185 89
all 3186
imp 3187 89
* 1 438
+ 3189 5
= 569 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
imp 3197 251
imp 3151 3198
all 3199
all 3200
imp 3201 89
imp 3172 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
* 2516 5
s 3210
= 722 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 112
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
imp 585 251
imp 2385 3225
all 3226
all 3227
imp 3228 89
imp 3224 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
* 17 127
= 780 749
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 746 3243
imp 3244 89
imp 3245 251
imp 740 3246
all 3247
all 3248
imp 3249 89
imp 736 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
all 3258
all 3259
spec 772 5 1095
spec 3260 1 3261
spec 770 356 3262
spec 3237 3238 3263
imp 2385 2057
all 3265
all 3266
* 569 747
s 3268
+ 3269 1
= 3270 3211
imp 3271 89
all 3272
imp 3273 89
+ 3216 3268
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 3267 3283
imp 3284 89
imp 3285 89
imp 232 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
s 2041
= 169 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 2217
all 3300
all 3301
* 576 780
s 3303
+ 3304 1
s 2221
* 3306 5
s 3307
= 3305 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 3303
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3321 89
imp 3302 3322
imp 3323 89
imp 3324 89
imp 232 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
= 112 225
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 223 3338
imp 3339 89
= 252 2049
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 2048 3345
imp 3346 89
imp 2189 3347
imp 2385 3348
all 3349
all 3350
= 112 3275
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3274 3356
imp 3357 89
imp 3358 89
imp 3351 3359
imp 3360 89
imp 3361 89
imp 3340 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
spec 3331 5 1095
spec 3365 1 1095
= 217 2725
imp 3370 89
all 3371
imp 3372 89
+ 2730 51
= 127 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3373 3379
imp 3380 89
= 289 846
imp 3382 89
all 3383
imp 3384 89
= 289 1169
imp 3386 89
all 3387
imp 3388 89
* 51 127
s 3390
= 7 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 5
= 252 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
imp 3404 2720
imp 3389 3405
spec 3200 0 1095
spec 3406 51 3407
spec 293 252 1095
mp 3385 3408 3409
mp 3381 3410 1095
mp 232 1095 3411
= 5 576
imp 3413 89
* 256 252
s 3415
= 1990 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 1988
= 569 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
+ 256 1
= 3430 2221
imp 3431 89
all 3432
imp 3433 89
+ 2363 1
= 3435 2381
imp 3436 89
all 3437
imp 3438 89
* 2363 569
s 3440
= 7 3441
imp 3442 89
all 3443
imp 3444 89
* 1 3441
+ 3446 5
= 576 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
* 2363 127
s 3455
= 7 3456
imp 3457 89
all 3458
imp 3459 89
* 1 3456
+ 3461 5
= 252 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3460 3467
imp 3468 89
imp 3454 3469
imp 3439 3470
* 1 747
imp 756 3197
imp 3299 3473
all 3474
spec 3475 6 1095
spec 3471 3472 3476
= 3435 6
imp 3478 89
all 3479
imp 3480 89
imp 2422 3481
spec 175 6 1095
spec 3482 576 3483
mp 1572 3484 1095
mp 3434 3477 3485
= 722 780
imp 3487 89
all 3488
imp 3489 89
* 356 569
s 3491
= 7 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 5
= 576 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
= 2044 3441
imp 3506 89
all 3507
imp 3508 89
+ 3446 2042
= 576 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3509 3515
imp 3516 89
imp 3505 3517
imp 3490 3518
* 256 576
s 3520
= 2204 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 2202
= 747 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
imp 756 3534
imp 2200 3535
all 3536
spec 3537 5 1095
spec 3519 1 3538
mp 1572 3539 1095
all 3475
s 2201
= 169 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 790
all 3547
all 3548
= 722 2381
imp 3550 89
all 3551
imp 3552 89
imp 681 3505
imp 3553 3554
imp 3549 3555
v n12
s 3557
= 169 3558
imp 3559 89
all 3560
imp 3561 89
* 168 780
s 3563
= 7 3564
imp 3565 89
all 3566
imp 3567 89
* 1 3564
+ 3569 5
= 2041 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3568 3575
imp 3576 89
imp 3577 756
imp 3562 3578
all 3579
all 3580
imp 3197 756
imp 3299 3582
imp 3581 3583
all 3584
* 168 2041
s 3586
= 7 3587
imp 3588 89
all 3589
imp 3590 89
* 1 3587
+ 3592 5
= 2201 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3591 3598
imp 3599 89
imp 3600 789
imp 568 3601
all 3602
all 3603
imp 585 789
imp 797 3605
imp 3604 3606
all 3607
all 3608
* 168 2201
s 3610
= 7 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 5
= 3557 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
= 2041 578
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 575 3629
imp 3630 89
imp 3624 3631
imp 568 3632
all 3633
all 3634
= 747 700
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 698 3640
imp 3641 89
imp 3642 3577
imp 797 3643
imp 3635 3644
all 3645
all 3646
all 3647
* 168 3557
s 3649
= 7 3650
imp 3651 89
all 3652
imp 3653 89
v n13
* 1 3650
+ 3656 5
= 3655 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3654 3662
imp 3663 89
imp 3664 585
imp 568 3665
all 3666
all 3667
imp 804 3600
imp 797 3669
imp 3668 3670
all 3671
all 3672
all 3673
all 3674
v n14
= 3676 782
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 779 3681
imp 3682 89
imp 3683 585
imp 568 3684
all 3685
all 3686
= 3557 578
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 575 3692
imp 3693 89
imp 804 3694
imp 797 3695
imp 3687 3696
all 3697
all 3698
all 3699
all 3700
all 3701
spec 813 252 1095
spec 3702 127 3703
spec 3675 112 3704
spec 3648 17 3705
spec 3609 1169 3706
spec 3585 5 3707
spec 3556 1 3708
mp 3541 3709 1095
mp 3151 3710 1095
mp 251 3711 1095
mp 3197 3540 3712
mp 3429 3486 3713
intro 3714
= 25 747
imp 3716 89
all 3717
imp 3718 89
= 17 1
imp 3720 89
imp 3721 2422
imp 121 3722
spec 210 5 1095
spec 3723 576 3724
= 722 6
imp 3726 89
all 3727
imp 3728 89
imp 3729 121
spec 325 5 1095
spec 3730 576 3731
mp 3151 3732 1095
mp 3719 3725 3733
mp 3414 3734 1095
mp 1572 3715 3735
mp 2002 1095 3736
intro 3737
* 17 2041
s 3739
+ 3740 1
s 6
* 3742 127
s 3743
= 3741 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 3739
= 252 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
subst 2086 5 576 1095 2094
s 2381
* 3759 127
s 3760
= 2044 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 2042
= 252 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
* 2221 112
s 3775
= 7 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 5
= 127 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
= 1170 3776
imp 3790 89
all 3791
imp 3792 89
+ 3781 576
= 127 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
+ 2221 1
* 2381 127
s 3803
= 3802 3804
imp 3805 89
all 3806
imp 3807 89
* 1 3804
+ 3809 747
= 252 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3808 3815
imp 3816 89
= 7 3804
imp 3818 89
all 3819
imp 3820 89
+ 3809 5
= 252 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
= 576 1
imp 3829 3830
imp 3817 3831
* 3295 252
s 3833
= 169 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 17
= 569 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
= 7 3834
imp 3848 89
all 3849
imp 3850 89
+ 3839 5
= 569 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 104
imp 3847 3860
all 3861
= 169 3492
imp 3863 89
all 3864
imp 3865 89
+ 3497 17
= 576 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
imp 3505 104
imp 3874 3875
all 3876
all 3877
= 747 519
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 517 3883
imp 3884 89
= 747 674
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 673 3890
imp 3891 89
imp 3892 104
imp 3885 3893
all 3894
all 3895
all 3896
spec 687 112 1095
spec 3897 17 3898
spec 3878 576 3899
spec 3862 569 3900
spec 3832 1 3901
* 2221 252
s 3903
= 1170 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 576
= 569 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
= 3802 2221
imp 3918 89
all 3919
imp 3920 89
+ 2381 1
= 3922 2381
imp 3923 89
all 3924
imp 3925 89
* 2381 569
s 3927
= 7 3928
imp 3929 89
all 3930
imp 3931 89
* 1 3928
+ 3933 5
= 576 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3932 3939
imp 3940 89
imp 3941 3829
imp 3926 3942
spec 3475 576 1095
spec 3943 569 3944
spec 92 1169 1095
mp 3921 3945 3946
mp 3917 3947 1095
mp 3801 3902 3948
= 169 482
imp 3950 89
all 3951
imp 3952 89
* 1 482
+ 3954 17
= 252 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
subst 3962 5 576 1095 1095
mp 3789 3949 3963
subst 3774 569 1 3964 1095
subst 3757 576 5 3758 3965
mp 2002 1095 3966
intro 3967
mp 3414 3738 3968
intro 3969
dne 3970
intro 3971
intro 3972
gen 3973
gen 3974
mp 3154 1095 3975
mp 3172 3976 1095
intro 3977
mp 3175 3412 3978
intro 3979
mp 3178 3369 3980
intro 3981
mp 3367 3368 3982
intro 3983
intro 3984
mp 3201 1095 1095
intro 3986
intro 3987
mp 3203 1095 3988
intro 3989
dne 3990
mp 3201 3985 3991
intro 3992
mp 3172 1095 1095
intro 3994
intro 3995
mp 3203 1095 3996
intro 3997
dne 3998
mp 3172 3993 3999
intro 4000
mp 3204 4001 1095
mp 3333 1095 4002
intro 4003
gen 4004
mp 3206 1095 4005
intro 4006
dne 4007
mp 3294 1095 4008
intro 4009
gen 4010
mp 3209 3264 4011
intro 4012
dne 4013
intro 4014
mp 736 1095 1095
intro 4016
intro 4017
mp 835 1095 4018
intro 4019
dne 4020
mp 736 4015 4021
intro 4022
mp 833 1095 1095
intro 4024
intro 4025
mp 835 1095 4026
intro 4027
dne 4028
mp 833 4023 4029
intro 4030
mp 836 1095 1095
intro 4032
intro 4033
mp 838 1095 4034
intro 4035
dne 4036
mp 836 4031 4037
intro 4038
mp 838 1095 2670
intro 4040
dne 4041
mp 232 4039 4042
intro 4043
mp 839 4044 1095
mp 3184 1095 4045
intro 4046
gen 4047
mp 841 1095 4048
intro 4049
dne 4050
mp 3147 1095 4051
intro 4052
gen 4053
mp 844 1095 4054
intro 4055
dne 4056
intro 4057
gen 4058
gen 4059
gen 4060
mp 888 3120 4061
intro 4062
* 356 576
s 4064
= 7 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 5
= 747 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
imp 4078 89
all 4079
imp 789 89
all 4081
imp 4082 89
= 2041 244
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 242 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
all 4093
spec 393 569 1095
spec 4094 252 4095
spec 4083 5 4096
= 169 4065
imp 4098 89
all 4099
imp 4100 89
+ 4070 17
= 747 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
* 618 747
s 4110
= 7 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 5
= 780 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
* 618 569
s 4125
= 169 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 17
= 576 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
= 7 4126
imp 4140 89
all 4141
imp 4142 89
+ 4131 5
= 576 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
imp 4151 104
imp 4139 4152
* 620 576
s 4154
= 169 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 17
= 747 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
= 7 4155
imp 4169 89
all 4170
imp 4171 89
+ 4160 5
= 747 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 104
imp 4168 4181
all 4182
* 356 747
s 4184
= 169 4185
imp 4186 89
all 4187
imp 4188 89
* 1 4185
+ 4190 17
= 780 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4189 4196
imp 4197 89
= 7 4185
imp 4199 89
all 4200
imp 4201 89
+ 4190 5
= 780 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
imp 4210 104
imp 4198 4211
all 4212
all 4213
= 2041 519
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 517 4219
imp 4220 89
= 2041 674
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 673 4226
imp 4227 89
imp 4228 104
imp 4221 4229
all 4230
all 4231
all 4232
spec 687 252 1095
spec 4233 127 4234
spec 4214 17 4235
spec 4183 1 4236
spec 4153 5 4237
= 722 127
imp 4239 89
all 4240
imp 4241 89
= 619 252
imp 4243 89
all 4244
imp 4245 89
imp 4124 4151
imp 4246 4247
imp 740 3578
all 4249
spec 4250 17 1095
spec 4248 1 4251
mp 4242 4252 1095
mp 4078 4253 1095
mp 2362 4238 4254
mp 2558 4255 1095
subst 4124 1 5 4256 1095
mp 4109 1095 4257
intro 4258
gen 4259
mp 4080 4097 4260
intro 4261
dne 4262
intro 4263
intro 4264
intro 4265
gen 4266
gen 4267
gen 4268
gen 4269
gen 4270
gen 4271
gen 4272
mp 814 4063 4273
intro 4274
imp 421 341
imp 302 4276
all 4277
+ 252 17
+ 4279 1
= 4280 5
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4287 89
imp 302 4288
imp 4289 89
imp 4290 89
all 4291
+ 569 112
+ 4293 1
= 4294 5
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 344 4299
imp 4300 89
imp 4301 89
imp 302 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
spec 354 113 1095
spec 4307 5 4308
imp 789 251
imp 994 4310
all 4311
all 4312
imp 4313 89
imp 1556 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 756 707
imp 740 4323
all 4324
all 4325
imp 4326 89
all 4327
= 1098 5
imp 4329 89
all 4330
imp 4331 89
= 8 252
imp 4333 89
all 4334
imp 4335 89
imp 4336 341
imp 302 4337
all 4338
imp 789 707
imp 994 4340
all 4341
all 4342
imp 4343 89
all 4344
imp 4345 89
imp 1318 4346
imp 4339 4347
imp 302 4348
imp 3577 707
imp 568 4350
all 4351
all 4352
imp 4353 89
all 4354
imp 4355 89
imp 1692 4356
imp 344 4357
imp 302 4358
all 4359
= 2201 578
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 575 4365
imp 4366 89
imp 4367 707
imp 568 4368
all 4369
all 4370
imp 4371 89
all 4372
imp 4373 89
imp 2418 4374
imp 344 4375
imp 302 4376
all 4377
all 4378
spec 720 127 1095
spec 4379 112 4380
spec 4360 17 4381
spec 4349 1 4382
mp 302 4383 1095
mp 4278 4384 1095
= 1098 4279
imp 4386 89
all 4387
imp 4388 89
= 1314 4293
imp 4390 89
all 4391
imp 4392 89
imp 4298 1318
imp 4393 4394
spec 1695 2895 1696
spec 4395 1 4396
= 2895 2895
spec 4387 5 1095
refl 2895
law 4400
mp 4398 4399 4401
intro 4402
mp 4389 4397 4403
mp 4284 4404 1095
mp 4332 4385 4405
imp 3577 251
imp 1572 4407
all 4408
all 4409
imp 4410 89
imp 1818 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
* 620 112
s 4420
= 619 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 127
= 5 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
= 127 3190
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 3188 4439
imp 4440 89
= 112 3190
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 3188 4446
imp 4447 89
imp 4441 4448
imp 994 4449
all 4450
all 4451
imp 4452 89
imp 4434 4453
imp 4454 89
imp 4455 89
all 4456
imp 4336 473
imp 302 4458
all 4459
= 8 569
imp 4461 89
all 4462
imp 4463 89
imp 4464 554
imp 302 4465
all 4466
* 846 127
s 4468
= 169 4469
imp 4470 89
all 4471
imp 4472 89
* 1 4469
+ 4474 17
= 5 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4473 4480
imp 4481 89
= 252 578
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 575 4487
imp 4488 89
imp 4489 592
imp 1572 4490
all 4491
all 4492
imp 4493 89
imp 4482 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 337 4499
imp 4467 4500
imp 550 4501
imp 337 425
imp 302 4503
all 4504
= 5 2551
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 2550 4510
imp 4511 89
= 569 749
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 746 4517
imp 4518 89
= 112 749
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 746 4524
imp 4525 89
imp 4519 4526
imp 568 4527
all 4528
all 4529
imp 4530 89
imp 4512 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 421 4536
imp 4505 4537
imp 417 4538
all 4539
spec 608 1 1095
spec 607 5 4541
spec 4540 112 4542
spec 4502 17 4543
mp 298 4544 1095
mp 4460 4545 1095
= 4294 17
imp 4547 89
all 4548
imp 4549 89
= 113 4293
imp 4551 89
all 4552
imp 4553 89
+ 576 127
= 128 4555
imp 4556 89
all 4557
imp 4558 89
+ 4555 1
= 4560 5
imp 4561 89
all 4562
imp 4563 89
imp 4564 692
imp 4559 4565
= 1098 17
imp 4567 89
all 4568
imp 4569 89
imp 108 4332
imp 4570 4571
all 4572
spec 125 17 1095
spec 4573 4279 4574
spec 4566 5 4575
+ 17 252
= 4577 4279
spec 4552 252 1095
+ 1 112
= 113 4580
spec 15 17 1095
spec 4581 252 4582
mp 4578 4579 4583
intro 4584
mp 4554 4576 4585
mp 4550 4586 1095
mp 117 4546 4587
= 1154 1841
imp 4589 89
all 4590
imp 4591 89
+ 1846 569
= 17 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4592 4598
imp 4599 89
imp 3600 251
imp 1836 4601
all 4602
all 4603
imp 4604 89
imp 4600 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
spec 4611 1 1095
imp 789 4448
imp 994 4615
all 4616
all 4617
imp 4618 89
imp 4434 4619
imp 4620 89
spec 4414 17 1095
mp 4434 1095 1095
= 252 3498
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 3496 4628
imp 4629 89
= 127 3498
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 3496 4635
imp 4636 89
imp 4630 4637
imp 2413 4638
= 252 749
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 746 4644
imp 4645 89
imp 4519 4646
imp 1836 4647
all 4648
spec 4649 5 1095
spec 4639 1 4650
mp 994 4651 1095
* 356 780
s 4653
= 7 4654
imp 4655 89
all 4656
imp 4657 89
* 1 4654
+ 4659 5
= 2041 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4658 4665
imp 4666 89
imp 4667 4630
imp 2413 4668
imp 3600 4519
imp 1836 4670
all 4671
spec 4672 5 1095
spec 4669 1 4673
mp 994 4674 1095
mp 789 4675 1095
mp 4441 4652 4676
intro 4677
intro 4678
gen 4679
gen 4680
mp 4618 4623 4681
intro 4682
mp 4621 4622 4683
intro 4684
mp 4416 4614 4685
intro 4686
intro 4687
mp 4452 1095 1095
intro 4689
intro 4690
mp 4454 1095 4691
intro 4692
dne 4693
mp 4452 4688 4694
intro 4695
intro 4623
intro 4697
mp 4454 1095 4698
intro 4699
dne 4700
mp 4434 4696 4701
intro 4702
mp 4455 4703 1095
mp 4613 1095 4704
intro 4705
gen 4706
mp 4457 4588 4707
intro 4708
dne 4709
mp 4419 1095 4710
intro 4711
gen 4712
mp 4328 4406 4713
intro 4714
dne 4715
intro 4716
mp 4284 1095 1095
intro 4718
intro 4719
mp 4286 1095 4720
intro 4721
dne 4722
mp 4284 4717 4723
intro 4724
mp 4278 1095 1095
intro 4726
intro 4727
mp 4286 1095 4728
intro 4729
dne 4730
mp 4278 4725 4731
intro 4732
mp 4287 1095 1095
intro 4734
intro 4735
mp 4289 1095 4736
intro 4737
dne 4738
mp 4287 4733 4739
intro 4740
mp 302 1095 1095
intro 4742
intro 4743
mp 4289 1095 4744
intro 4745
dne 4746
mp 302 4741 4747
intro 4748
mp 4290 4749 1095
mp 4322 1095 4750
intro 4751
gen 4752
mp 4292 4309 4753
intro 4754
dne 4755
gen 4756
gen 4757
gen 4758
gen 4759
mp 773 4275 4760
intro 4761
= 169 127
imp 4763 89
all 4764
imp 4765 89
imp 756 4448
imp 4766 4767
all 4768
all 4769
imp 4770 89
all 4771
imp 4772 89
imp 337 4773
all 4774
= 25 17
imp 4776 89
all 4777
imp 4778 89
spec 4774 5 1095
spec 92 5 1095
mp 4779 4780 4781
intro 4782
= 169 618
imp 4784 89
all 4785
imp 4786 89
imp 4787 4767
all 4788
all 4789
imp 4790 89
all 4791
imp 4792 89
imp 480 4793
imp 4774 4794
all 4795
= 2 17
imp 4797 89
all 4798
imp 4799 89
imp 236 708
all 4801
all 4802
imp 4803 89
all 4804
imp 4805 89
imp 4800 4806
ind 4774
= 0 244
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 242 4813
imp 4814 89
imp 3197 4815
imp 236 4816
all 4817
all 4818
spec 4804 0 1095
= 169 17
imp 4821 89
all 4822
imp 4823 89
spec 181 5 1095
= 722 0
imp 4826 89
all 4827
imp 4828 89
imp 97 2422
imp 4829 4830
spec 2435 0 2436
spec 4831 5 4832
mp 236 4833 1095
spec 97 5 1095
mp 4800 4834 4835
mp 4824 4825 4836
intro 4837
dne 4838
intro 4839
intro 4840
gen 4841
gen 4842
mp 4819 4820 4843
intro 4844
intro 4845
mp 4807 4808 4846
mp 337 1095 1095
= 169 620
imp 4849 89
all 4850
imp 4851 89
imp 789 592
imp 4852 4853
all 4854
all 4855
imp 4856 89
all 4857
imp 4858 89
imp 3505 89
all 4860
imp 756 89
all 4862
imp 4863 89
= 780 244
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 242 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
all 4874
spec 393 252 1095
spec 4875 127 4876
spec 4864 5 4877
imp 3577 4526
imp 850 4879
all 4880
all 4881
imp 4882 89
all 4883
imp 4884 89
* 618 252
s 4886
= 169 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 17
= 5 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
imp 4646 4526
imp 740 4901
all 4902
all 4903
imp 4904 89
imp 4900 4905
imp 4906 89
imp 4907 89
all 4908
= 59 569
imp 4910 89
all 4911
imp 4912 89
imp 4336 4913
imp 302 4914
all 4915
* 620 569
s 4917
= 169 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 17
= 5 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
= 569 782
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 779 4936
imp 4937 89
= 112 782
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 779 4943
imp 4944 89
imp 4938 4945
imp 994 4946
all 4947
all 4948
imp 4949 89
imp 4931 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4336 4955
imp 4916 4956
imp 1313 4957
= 59 576
imp 4959 89
all 4960
imp 4961 89
imp 337 4962
imp 302 4963
all 4964
= 5 4102
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4101 4970
imp 4971 89
= 576 3570
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 3568 4977
imp 4978 89
= 112 3570
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 3568 4984
imp 4985 89
imp 4979 4986
imp 568 4987
all 4988
all 4989
imp 4990 89
imp 4972 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4464 4996
imp 4965 4997
imp 1328 4998
all 4999
= 747 578
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 575 5005
imp 5006 89
imp 5007 592
imp 568 5008
all 5009
all 5010
imp 5011 89
imp 564 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 337 5017
imp 557 5018
imp 550 5019
all 5020
all 5021
spec 608 5 1095
spec 5022 112 5023
spec 5000 17 5024
spec 4958 1 5025
mp 417 5026 1095
= 8 576
imp 5028 89
all 5029
imp 5030 89
imp 5031 4913
imp 302 5032
spec 5033 1 1095
mp 302 5034 1095
= 128 569
imp 5036 89
all 5037
imp 5038 89
= 25 252
imp 5040 89
all 5041
imp 5042 89
imp 4332 108
imp 5043 5044
spec 125 1 1095
spec 124 112 5046
spec 5045 252 5047
mp 421 5048 1095
mp 5039 5049 1095
mp 4464 5035 5050
intro 5051
intro 5052
gen 5053
mp 428 5027 5054
= 1684 127
imp 5056 89
all 5057
imp 5058 89
imp 2418 108
imp 3719 5060
spec 124 569 5046
spec 5061 112 5062
* 618 576
s 5064
= 7 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 5
= 747 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
= 8 747
imp 5079 89
all 5080
imp 5081 89
imp 5078 5082
= 8 780
imp 5084 89
all 5085
imp 5086 89
imp 789 5087
all 5088
= 8 2041
imp 5090 89
all 5091
imp 5092 89
imp 4090 5093
all 5094
all 5095
spec 613 569 1095
spec 5096 252 5097
spec 5089 17 5098
spec 5083 1 5099
mp 3505 5100 1095
mp 5031 5063 5101
mp 5059 5102 1095
mp 421 5055 5103
imp 3600 4945
imp 1956 5105
all 5106
all 5107
imp 5108 89
all 5109
imp 5110 89
spec 5109 1 1095
= 5 252
imp 5113 89
= 722 576
imp 5115 89
all 5116
imp 5117 89
= 569 4203
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 4202 5123
imp 5124 89
= 127 4203
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 4202 5130
imp 5131 89
imp 5125 5132
imp 5118 5133
= 252 3570
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 3568 5139
imp 5140 89
imp 4979 5141
imp 1572 5142
all 5143
spec 5144 5 1095
spec 5134 1 5145
mp 740 5146 1095
* 356 2041
s 5148
= 7 5149
imp 5150 89
all 5151
imp 5152 89
* 1 5149
+ 5154 5
= 2201 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
imp 5162 5125
imp 5118 5163
imp 3624 4979
imp 1572 5165
all 5166
spec 5167 5 1095
spec 5164 1 5168
mp 740 5169 1095
mp 3577 5170 1095
mp 4646 5147 5171
intro 5172
= 25 569
imp 5174 89
all 5175
imp 5176 89
spec 3723 252 3724
spec 3730 252 3731
mp 850 5179 1095
mp 5177 5178 5180
mp 5114 5181 1095
mp 740 5173 5182
mp 4526 1095 5183
intro 5184
* 6 747
s 5186
= 169 5187
imp 5188 89
all 5189
imp 5190 89
* 1 5187
+ 5192 17
= 127 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5191 5198
imp 5199 89
subst 2086 5 252 1095 2094
* 846 780
s 5202
= 7 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 5
= 2041 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
* 1169 747
s 5217
= 7 5218
imp 5219 89
all 5220
imp 5221 89
* 1 5218
+ 5223 5
= 127 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5222 5229
imp 5230 89
= 619 5203
imp 5232 89
all 5233
imp 5234 89
+ 5208 127
= 2041 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
* 1169 2041
s 5244
= 1144 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 252
= 2201 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
= 7 5245
imp 5259 89
all 5260
imp 5261 89
+ 5250 5
= 2201 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
imp 5270 2513
imp 5258 5271
* 2221 2201
s 5273
= 169 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 17
= 3557 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
= 7 5274
imp 5288 89
all 5289
imp 5290 89
+ 5279 5
= 3557 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5291 5297
imp 5298 89
imp 5299 104
imp 5287 5300
all 5301
* 356 3557
s 5303
= 169 5304
imp 5305 89
all 5306
imp 5307 89
* 1 5304
+ 5309 17
= 3655 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5308 5315
imp 5316 89
= 7 5304
imp 5318 89
all 5319
imp 5320 89
+ 5309 5
= 3655 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
imp 5329 104
imp 5317 5330
all 5331
all 5332
= 3676 519
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 517 5338
imp 5339 89
= 3676 674
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 673 5345
imp 5346 89
imp 5347 104
imp 5340 5348
all 5349
all 5350
all 5351
spec 687 780 1095
spec 5352 747 5353
spec 5333 252 5354
spec 5302 112 5355
spec 5272 1 5356
mp 5243 5357 1095
mp 5216 5358 1095
subst 5231 112 1 5359 1095
intro 5360
* 6 2041
s 5362
= 169 5363
imp 5364 89
all 5365
imp 5366 89
* 1 5363
+ 5368 17
= 2201 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5367 5374
imp 5375 89
= 1 569
refl 252
law 5378
subst 5377 252 5 5201 5379
subst 5376 5 252 5380 1095
mp 5216 5361 5381
subst 5200 252 5 5201 5382
mp 4526 1095 5383
intro 5384
mp 5114 5185 5385
intro 5386
dne 5387
intro 5388
intro 5389
gen 5390
gen 5391
mp 4882 5112 5392
intro 5393
intro 5394
mp 4904 1095 1095
intro 5396
intro 5397
mp 4906 1095 5398
intro 5399
dne 5400
mp 4904 5395 5401
intro 5402
mp 4900 1095 1095
intro 5404
intro 5405
mp 4906 1095 5406
intro 5407
dne 5408
mp 4900 5403 5409
intro 5410
mp 4907 5411 1095
mp 5111 1095 5412
intro 5413
gen 5414
mp 4909 5104 5415
intro 5416
dne 5417
mp 4885 1095 5418
intro 5419
gen 5420
mp 4861 4878 5421
intro 5422
dne 5423
mp 4859 1095 5424
intro 5425
gen 5426
mp 4772 4848 5427
intro 5428
dne 5429
intro 5430
= 25 168
imp 5432 89
all 5433
imp 5434 89
imp 186 108
imp 5435 5436
spec 124 193 5046
spec 5437 17 5438
spec 102 1 1095
mp 102 5439 5440
mp 480 5441 1095
mp 337 5431 5442
intro 5443
intro 5444
gen 5445
mp 4796 4847 5446
mp 4775 4783 5447
intro 5448
intro 5449
intro 5450
gen 5451
gen 5452
gen 5453
gen 5454
mp 721 4762 5455
intro 5456
+ 527 5
= 5458 252
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 673 5463
imp 5464 89
+ 527 17
= 5466 252
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 517 5471
imp 5472 89
= 722 4887
imp 5474 89
all 5475
imp 5476 89
* 4887 1
+ 5478 112
= 5479 569
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5477 5484
imp 5485 89
= 7 4887
imp 5487 89
all 5488
imp 5489 89
+ 5478 5
= 5491 569
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5490 5496
imp 5497 89
imp 5498 3720
imp 5486 5499
* 4918 1
+ 5501 17
= 5502 576
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 4922 5507
imp 5508 89
= 7 4918
imp 5510 89
all 5511
imp 5512 89
+ 5501 5
= 5514 576
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 104
imp 5509 5522
all 5523
= 644 747
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 643 5529
imp 5530 89
= 362 747
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 360 5536
imp 5537 89
imp 5538 104
imp 5531 5539
all 5540
all 5541
spec 663 127 1095
spec 5542 237 5543
spec 5524 5 5544
spec 5500 1 5545
+ 4892 5
= 569 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5490 5552
imp 5553 89
imp 5554 5498
* 571 1
+ 5556 5
= 5557 576
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 575 5562
imp 5563 89
imp 585 5564
all 5565
= 747 244
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 242 5571
imp 5572 89
= 376 747
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 242 5578
imp 5579 89
imp 5573 5580
all 5581
all 5582
spec 668 127 1095
spec 5583 112 5584
spec 5566 17 5585
spec 5555 5 5586
mp 526 5587 1095
mp 5473 5546 5588
spec 5555 1 5586
mp 681 5590 1095
mp 5465 5589 5591
intro 5592
intro 5593
gen 5594
gen 5595
gen 5596
gen 5597
gen 5598
mp 688 5457 5599
intro 5600
mp 242 1095 1095
intro 5602
intro 5603
mp 250 1095 5604
intro 5605
dne 5606
mp 242 1095 5607
mp 248 1095 1095
intro 5609
intro 5610
mp 250 1095 5611
intro 5612
dne 5613
spec 5468 1 1095
* 485 5
+ 5616 17
= 5617 1
= 1 252
refl 127
law 5620
subst 5619 127 244 1095 5621
= 5617 42
= 527 518
spec 66 238 1095
spec 5624 1 5625
refl 376
law 5627
subst 5623 375 243 5626 5628
subst 5618 244 127 5622 5629
mp 377 5615 5630
intro 5631
mp 5470 1095 5632
intro 5633
gen 5634
mp 247 5614 5635
intro 5636
dne 5637
mp 380 5608 5638
intro 5639
intro 5640
gen 5641
gen 5642
gen 5643
gen 5644
mp 669 5601 5645
intro 5646
imp 630 89
all 5648
= 112 17
+ 625 17
= 626 5651
+ 1 127
= 5653 4580
= 127 112
imp 5654 5655
= 1244 13
= 252 5
imp 5657 5658
all 5659
spec 46 112 1095
spec 5660 17 5661
spec 5656 625 5662
+ 2166 127
= 5664 1
= 569 1
* 620 1
+ 5667 112
+ 2166 112
= 5668 5669
imp 337 3720
imp 121 5671
spec 214 5 1095
spec 5672 1 5673
= 722 620
imp 5675 89
all 5676
imp 5677 89
= 619 846
imp 5679 89
all 5680
imp 5681 89
+ 1014 112
= 5683 569
+ 5667 127
= 5685 569
imp 5686 204
imp 5684 5687
imp 5682 5688
= 1144 1169
imp 5690 89
all 5691
imp 5692 89
+ 1576 127
= 5694 576
* 846 1
+ 5696 252
= 5697 576
imp 5698 204
imp 5695 5699
imp 5693 5700
all 5701
= 1154 2221
imp 5703 89
all 5704
imp 5705 89
+ 1840 252
= 5707 747
* 1169 1
+ 5709 17
= 5710 747
imp 5711 204
imp 5708 5712
imp 5706 5713
all 5714
all 5715
= 619 2381
imp 5717 89
all 5718
imp 5719 89
+ 2222 112
= 5721 780
* 2221 1
+ 5723 17
= 5724 780
imp 5725 204
imp 5722 5726
imp 5720 5727
all 5728
all 5729
all 5730
= 626 2041
= 629 2041
imp 5733 204
imp 5732 5734
imp 624 5735
all 5736
all 5737
all 5738
all 5739
spec 638 252 1095
spec 5740 127 5741
spec 5731 17 5742
spec 5716 112 5743
spec 5702 1 5744
spec 5689 5 5745
mp 5678 5746 1095
mp 630 5747 1095
mp 627 5748 1095
mp 108 5674 5749
= 1144 846
imp 5751 89
all 5752
imp 5753 89
= 5664 569
= 5668 569
imp 5756 337
imp 5755 5757
imp 5754 5758
= 1154 1169
imp 5760 89
all 5761
imp 5762 89
+ 1576 252
= 5764 576
+ 5696 127
= 5766 576
imp 5767 204
imp 5765 5768
imp 5763 5769
all 5770
= 1170 2221
imp 5772 89
all 5773
imp 5774 89
+ 1840 569
= 5776 747
imp 5777 5712
imp 5775 5778
all 5779
all 5780
spec 5731 112 5742
spec 5781 17 5782
spec 5771 5 5783
spec 5759 1 5784
mp 624 5785 1095
mp 627 5786 1095
mp 630 5787 1095
mp 204 5750 5788
subst 2086 5 1 5789 2094
subst 1632 1 5 5790 1634
refl 5651
law 5792
subst 5670 5 1 5791 5793
= 1 5683
refl 629
law 5796
subst 5795 629 252 1095 5797
subst 5666 629 5651 5794 5798
subst 5665 252 5651 5799 1095
mp 5652 5663 5800
mp 5650 1095 5801
intro 5802
gen 5803
mp 5649 1095 5804
intro 5805
dne 5806
mp 37 1095 5807
intro 5808
gen 5809
mp 647 1095 5810
intro 5811
dne 5812
intro 5813
mp 655 1095 1095
intro 5815
intro 5816
mp 657 1095 5817
intro 5818
dne 5819
mp 655 5814 5820
intro 5821
mp 360 1095 1095
intro 5823
intro 5824
mp 657 1095 5825
intro 5826
dne 5827
mp 360 5822 5828
intro 5829
mp 658 5830 1095
intro 5831
mp 648 1095 1095
intro 5833
intro 5834
mp 650 1095 5835
intro 5836
dne 5837
mp 648 5832 5838
intro 5839
mp 643 1095 1095
intro 5841
intro 5842
mp 650 1095 5843
intro 5844
dne 5845
mp 643 5840 5846
intro 5847
mp 651 5848 1095
intro 5849
intro 5850
gen 5851
gen 5852
gen 5853
gen 5854
mp 664 5647 5855
intro 5856
s 5664
+ 5858 1
= 5859 5664
imp 5860 89
all 5861
imp 5862 89
spec 181 626 1095
+ 5683 1
= 5865 5664
imp 5866 89
all 5867
imp 5868 89
= 5859 5683
imp 5870 89
all 5871
imp 5872 89
+ 2596 252
s 5874
+ 5875 1
* 846 17
+ 5877 127
= 5876 5878
imp 5879 89
all 5880
imp 5881 89
+ 5878 1
= 5883 5
imp 5884 89
all 5885
imp 5886 89
= 5876 5
imp 5888 89
all 5889
imp 5890 89
imp 5887 5891
imp 5882 5892
* 1169 127
+ 5894 569
s 5895
+ 5896 1
= 5897 17
imp 5898 89
all 5899
imp 5900 89
= 5897 5
imp 5902 89
all 5903
imp 5904 89
imp 108 5905
imp 5901 5906
all 5907
s 626
spec 125 5909 1095
spec 5908 629 5910
spec 5893 626 5911
+ 2166 620
+ 5913 1
= 5914 5683
imp 5915 89
all 5916
imp 5917 89
= 5859 5913
imp 5919 89
all 5920
imp 5921 89
+ 2596 846
= 5876 5923
imp 5924 89
all 5925
imp 5926 89
+ 5923 1
= 5928 5
imp 5929 89
all 5930
imp 5931 89
imp 5932 5891
imp 5927 5933
+ 625 618
spec 5908 5935 5910
spec 5934 629 5936
+ 2166 618
+ 5938 1
= 5939 5913
imp 5940 89
all 5941
imp 5942 89
= 5859 5938
imp 5944 89
all 5945
imp 5946 89
+ 2596 620
= 5876 5948
imp 5949 89
all 5950
imp 5951 89
+ 5948 1
= 5953 5
imp 5954 89
all 5955
imp 5956 89
imp 5957 5891
imp 5952 5958
+ 625 356
spec 5908 5960 5910
spec 5959 5935 5961
= 5909 5960
= 5858 1
imp 5964 5891
spec 110 5909 1095
spec 5965 5960 5966
= 1 5938
addS 625 112
law 5969
refl 5960
law 5971
subst 5968 5960 5909 5970 5972
mp 5963 5967 5973
mp 5947 5962 5974
+ 2166 1
= 5976 2166
imp 5977 89
all 5978
imp 5979 89
+ 2596 1
= 5981 2596
imp 5982 89
all 5983
imp 5984 89
= 1144 5
imp 5986 89
all 5987
imp 5988 89
+ 2596 5
= 5953 5990
imp 5991 89
all 5992
imp 5993 89
imp 5989 5994
imp 5985 5995
+ 5894 1
= 5997 5894
imp 5998 89
all 5999
imp 6000 89
+ 5894 17
+ 6002 1
+ 5894 5
= 6003 6004
imp 6005 89
all 6006
imp 6007 89
imp 108 6008
imp 6001 6009
all 6010
+ 3903 1
= 6012 112
imp 6013 89
all 6014
imp 6015 89
+ 3903 17
+ 6017 1
= 6018 135
imp 6019 89
all 6020
imp 6021 89
imp 108 6022
imp 6016 6023
all 6024
all 6025
spec 144 625 1095
spec 6026 625 6027
spec 6011 356 6028
spec 5996 618 6029
spec 92 625 1095
mp 5980 6030 6031
mp 624 6032 1095
mp 5943 5975 6033
mp 5922 5937 6034
+ 1014 1
= 6036 5683
imp 6037 89
all 6038
imp 6039 89
= 5914 1014
imp 6041 89
all 6042
imp 6043 89
= 5928 5877
imp 6045 89
all 6046
imp 6047 89
+ 5877 1
= 6049 5
imp 6050 89
all 6051
imp 6052 89
imp 6053 5932
imp 6048 6054
+ 5894 1169
+ 6056 1
= 6057 17
imp 6058 89
all 6059
imp 6060 89
= 6057 5
imp 6062 89
all 6063
imp 6064 89
imp 108 6065
imp 6061 6066
all 6067
spec 125 5935 1095
spec 6068 628 6069
spec 6055 629 6070
* 620 168
+ 6072 1
= 6073 1014
imp 6074 89
all 6075
imp 6076 89
= 5914 6072
imp 6078 89
all 6079
imp 6080 89
* 846 356
= 5928 6082
imp 6083 89
all 6084
imp 6085 89
+ 6082 1
= 6087 5
imp 6088 89
all 6089
imp 6090 89
imp 6091 5932
imp 6086 6092
* 618 6
spec 6068 6094 6069
spec 6093 628 6095
= 5935 6094
= 5913 1
imp 6098 5932
spec 110 5935 1095
spec 6099 6094 6100
= 1 6072
mulS 618 5
law 6103
refl 6094
law 6105
subst 6102 6094 5935 6104 6106
mp 6097 6101 6107
mp 6081 6096 6108
= 6087 1576
imp 6110 89
all 6111
imp 6112 89
imp 2422 6113
imp 2595 6114
= 1170 1169
imp 6116 89
all 6117
imp 6118 89
* 1169 17
+ 6120 1
= 6121 1840
imp 6122 89
all 6123
imp 6124 89
imp 108 6125
imp 6119 6126
all 6127
= 3802 112
imp 6129 89
all 6130
imp 6131 89
* 2221 17
+ 6133 1
= 6134 148
imp 6135 89
all 6136
imp 6137 89
imp 108 6138
imp 6132 6139
all 6140
all 6141
spec 157 618 1095
spec 6142 618 6143
spec 6128 6 6144
spec 6115 1 6145
mp 2591 6146 2629
mp 186 6147 1095
mp 6077 6109 6148
mp 6044 6071 6149
= 629 629
spec 6038 17 1095
mp 6151 6152 5797
intro 6153
mp 6040 6150 6154
mp 5918 6035 6155
mp 5873 5912 6156
= 629 626
= 5683 1
imp 6159 5887
spec 110 629 1095
spec 6160 626 6161
= 1 5664
refl 626
law 6164
subst 6163 626 252 1095 6165
subst 6159 252 626 6166 1095
mp 6158 6162 6167
mp 5869 6157 6168
mp 5863 5864 6169
intro 6170
imp 204 89
spec 616 1 1095
spec 615 5 6173
mp 6172 6174 1095
mp 186 6171 6175
intro 6176
dne 6177
intro 6178
intro 6179
intro 6180
gen 6181
gen 6182
gen 6183
gen 6184
gen 6185
gen 6186
mp 639 5857 6187
intro 6188
imp 1632 89
spec 210 1 1095
spec 209 5 6191
mp 204 6192 2947
imp 3720 121
spec 110 5 1095
spec 6194 1 6195
subst 1632 1 5 1095 1634
mp 104 6196 6197
mp 108 1095 6198
intro 6199
mp 6190 6193 6200
intro 6201
gen 6202
gen 6203
mp 617 6189 6204
intro 6205
+ 5 243
= 6207 127
spec 5041 243 1095
* 5 485
+ 17 6210
= 6211 1
= 25 42
spec 15 5 1095
spec 6213 243 6214
subst 6212 244 127 5622 6215
mp 6208 6209 6216
intro 6217
mp 5043 1095 6218
intro 6219
gen 6220
mp 247 5614 6221
intro 6222
dne 6223
intro 6224
gen 6225
gen 6226
gen 6227
gen 6228
mp 614 6206 6229
intro 6230
= 7 127
imp 6232 89
all 6233
imp 6234 89
* 6 252
s 6236
* 6237 1
* 4887 17
s 6239
= 6238 6240
imp 6241 89
all 6242
imp 6243 89
imp 6235 6244
all 6245
imp 6246 89
all 6247
imp 204 425
imp 302 6249
all 6250
* 6 569
s 6252
* 6253 1
* 3492 17
s 6255
= 6254 6256
imp 6257 89
all 6258
imp 6259 89
imp 480 6260
all 6261
imp 6262 89
all 6263
imp 6264 89
imp 6251 6265
imp 417 6266
spec 499 17 1095
spec 6267 5 6268
mp 550 6269 1095
mp 557 6270 1095
+ 4892 112
= 5 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 5477 6277
imp 6278 89
imp 756 4526
imp 740 6280
all 6281
all 6282
imp 6283 89
imp 6279 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
s 5616
* 484 252
+ 6291 17
* 6290 6292
+ 252 6293
= 6294 519
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 517 6299
imp 6300 89
* 4918 112
s 6302
* 4917 576
+ 6304 127
* 6303 6305
+ 576 6306
= 6307 578
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 575 6312
imp 6313 89
imp 585 6314
imp 568 6315
all 6316
all 6317
imp 6318 89
imp 6301 6319
imp 6320 89
s 375
* 237 127
+ 6323 5
* 6322 6324
+ 127 6325
spec 6287 6326 1095
= 25 484
imp 6328 89
all 6329
imp 6330 89
imp 121 3729
spec 175 5 1095
spec 6332 237 6333
= 128 484
imp 6335 89
all 6336
imp 6337 89
= 25 127
imp 6339 89
all 6340
imp 6341 89
= 113 252
imp 6343 89
all 6344
imp 6345 89
imp 4332 121
imp 6346 6347
= 128 17
imp 6349 89
all 6350
imp 6351 89
imp 108 692
imp 6352 6353
all 6354
spec 125 5 1095
spec 6355 112 6356
spec 6348 237 6357
mp 6342 6358 1095
+ 3390 1
= 6360 484
imp 6361 89
all 6362
imp 6363 89
= 128 3390
imp 6365 89
all 6366
imp 6367 89
* 51 252
= 1098 6369
imp 6370 89
all 6371
imp 6372 89
+ 6369 1
= 6374 5
imp 6375 89
all 6376
imp 6377 89
imp 6378 4332
imp 6373 6379
= 1314 17
imp 6381 89
all 6382
imp 6383 89
imp 108 1318
imp 6384 6385
all 6386
spec 125 112 1095
spec 6387 2724 6388
spec 6380 237 6389
= 112 2724
imp 2513 4332
spec 110 112 1095
spec 6392 2724 6393
= 1 3390
spec 56 112 1095
refl 2724
law 6397
subst 6395 2724 112 6396 6398
mp 6391 6394 6399
mp 6368 6390 6400
= 128 127
imp 6402 89
all 6403
imp 6404 89
= 289 356
imp 6406 89
all 6407
imp 6408 89
= 289 618
imp 6410 89
all 6411
imp 6412 89
= 6374 625
imp 6414 89
all 6415
imp 6416 89
imp 4332 6417
imp 6413 6418
= 289 620
imp 6420 89
all 6421
imp 6422 89
+ 2305 1
= 6424 1014
imp 6425 89
all 6426
imp 6427 89
imp 108 6428
imp 6423 6429
all 6430
= 6424 148
imp 6432 89
all 6433
imp 6434 89
imp 108 6435
imp 550 6436
all 6437
all 6438
spec 157 51 1095
spec 6439 168 6440
spec 6431 112 6441
spec 6419 112 6442
spec 293 17 1095
mp 6409 6443 6444
spec 92 112 1095
mp 6405 6445 6446
mp 6364 6401 6447
mp 6338 6359 6448
mp 6331 6334 6449
mp 517 1095 6450
* 1 6324
+ 6452 127
* 6453 238
+ 6454 5
= 6326 6455
spec 6296 6453 1095
s 527
* 6458 6292
+ 252 6459
* 1 6292
+ 6461 252
* 6462 485
+ 6463 17
= 6460 6464
s 5478
* 4886 569
+ 6467 5
* 6466 6468
+ 569 6469
* 1 6468
+ 6471 569
* 6472 4887
+ 6473 5
= 6470 6474
all 6475
s 5501
* 4917 17
+ 6478 5
* 6477 6479
+ 17 6480
* 1 6479
+ 6482 17
* 6483 4918
+ 6484 5
= 6481 6485
all 6486
all 6487
spec 512 237 1095
spec 6488 127 6489
spec 6476 5 6490
spec 6465 1 6491
mp 6456 6457 6492
intro 6493
mp 6298 6451 6494
intro 6495
mp 6301 1095 6496
= 5556 6306
imp 6498 89
all 6499
imp 6500 89
* 4065 1
= 6502 5
imp 6503 89
all 6504
imp 6505 89
+ 747 5
= 6507 4102
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 4101 6512
imp 6513 89
imp 6506 6514
imp 4109 6515
+ 6467 112
* 6240 6517
= 169 4111
imp 6519 89
all 6520
imp 6521 89
+ 4116 17
= 780 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6522 6528
imp 6529 89
* 4111 1
= 6531 5
imp 6532 89
all 6533
imp 6534 89
+ 780 5
= 6536 6523
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6522 6541
imp 6542 89
imp 6535 6543
imp 6530 6544
all 6545
= 169 4654
imp 6547 89
all 6548
imp 6549 89
+ 4659 17
= 2041 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6550 6556
imp 6557 89
* 4654 1
= 6559 5
imp 6560 89
all 6561
imp 6562 89
+ 2041 5
= 6564 6551
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6550 6569
imp 6570 89
imp 6563 6571
imp 6558 6572
all 6573
all 6574
= 2201 519
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 517 6580
imp 6581 89
+ 2201 5
= 6583 519
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 517 6588
imp 6589 89
imp 531 6590
imp 6582 6591
all 6592
all 6593
all 6594
spec 545 569 1095
spec 6595 252 6596
spec 6575 5 6597
spec 6546 1 6598
spec 6516 6518 6599
mp 585 6600 1095
= 5556 6303
imp 6602 89
all 6603
imp 6604 89
* 846 576
s 6606
* 6607 127
s 6608
= 6502 6609
imp 6610 89
all 6611
imp 6612 89
* 6609 5
= 6502 6614
imp 6615 89
all 6616
imp 6617 89
imp 6613 6618
= 6531 17
imp 6620 89
all 6621
imp 6622 89
= 6531 69
imp 6624 89
all 6625
imp 6626 89
imp 6623 6627
all 6628
spec 322 6237 1095
spec 6629 6240 6630
spec 6619 6517 6631
= 7 569
imp 6633 89
all 6634
imp 6635 89
* 6 576
s 6637
* 6638 1
= 6639 6609
imp 6640 89
all 6641
imp 6642 89
imp 6636 6643
spec 6644 5 1095
mp 568 6645 1095
mp 6605 6632 6646
mp 6501 6601 6647
intro 6648
intro 6649
gen 6650
gen 6651
mp 6318 6497 6652
intro 6653
mp 6321 6327 6654
intro 6655
mp 6289 1095 6656
intro 6657
gen 6658
mp 6248 6271 6659
intro 6660
dne 6661
intro 6662
intro 6663
intro 6664
gen 6665
gen 6666
gen 6667
gen 6668
mp 609 6231 6669
intro 6670
mp 517 1095 1095
intro 6672
intro 6673
mp 525 1095 6674
intro 6675
dne 6676
mp 517 1095 6677
mp 523 1095 1095
intro 6679
intro 6680
mp 525 1095 6681
intro 6682
dne 6683
+ 569 17
= 6685 6272
imp 6686 89
all 6687
imp 6688 89
= 5478 17
imp 6690 89
all 6691
+ 576 112
+ 4923 127
= 6693 6694
imp 6695 89
all 6696
imp 6697 89
* 8 4887
+ 6699 112
= 6685 6700
spec 6696 8 1095
* 18 4918
+ 6703 127
= 4580 6704
* 5 4887
+ 6706 112
= 1 576
refl 569
law 6709
subst 6708 569 6707 1095 6710
* 17 4918
+ 6712 127
+ 6713 1
= 6714 6704
= 1 112
* 4918 5
= 1 6717
refl 5478
law 6719
subst 6718 5478 17 1095 6720
refl 17
law 6722
subst 6716 17 5478 6721 6723
+ 6713 6717
= 6725 1
* 127 252
* 1 6727
* 5 6727
+ 253 112
+ 6729 6730
+ 5 6731
+ 2072 6732
+ 6728 6733
+ 1 6734
= 1 6704
= 6704 1
+ 6729 253
+ 5 6738
+ 2072 6739
+ 6728 6740
+ 1 6741
+ 6742 112
* 252 569
* 5 6744
* 17 6744
* 17 569
+ 6746 6747
+ 17 6748
+ 920 6749
+ 6745 6750
+ 5 6751
+ 6752 127
= 6753 1
+ 6741 112
+ 1 6755
+ 6751 127
+ 5 6757
= 6758 8
= 6757 1
+ 6740 112
+ 6728 6761
+ 6750 127
+ 6745 6763
+ 6745 1
= 6764 6765
= 6763 1
+ 6739 112
+ 2072 6768
+ 6749 127
+ 920 6770
+ 920 1
= 6771 6772
= 6770 1
+ 6738 112
+ 5 6775
+ 6748 127
+ 17 6777
= 6778 25
+ 6748 1
+ 6747 1
+ 6746 6781
= 6780 6782
* 569 576
* 112 6784
+ 6785 5
+ 6786 1
+ 6785 8
= 6787 6788
all 6789
spec 23 6729 1095
spec 6790 253 6791
spec 6783 112 6792
refl 6776
law 6794
subst 6779 6775 6731 6793 6795
+ 6749 1
+ 17 6780
= 6797 6798
+ 112 8
= 159 6800
all 6801
spec 23 5 1095
spec 6802 6738 6803
spec 6799 112 6804
subst 6774 6776 6732 6796 6805
refl 6769
law 6807
subst 6773 6768 6732 6806 6808
+ 6750 1
+ 920 6797
= 6810 6811
* 17 576
+ 6813 5
+ 6814 1
+ 6813 8
= 6815 6816
all 6817
spec 23 2072 1095
spec 6818 6739 6819
spec 6812 112 6820
subst 6767 6769 6733 6809 6821
refl 6762
law 6823
subst 6766 6761 6733 6822 6824
+ 6751 1
+ 6745 6810
= 6826 6827
* 17 6784
+ 6829 5
+ 6830 1
+ 6829 8
= 6831 6832
all 6833
spec 23 6728 1095
spec 6834 6740 6835
spec 6828 112 6836
subst 6760 6762 6734 6825 6837
refl 6756
law 6839
subst 6759 6755 6734 6838 6840
+ 6752 1
+ 5 6826
= 6842 6843
spec 23 1 1095
spec 22 6741 6845
spec 6844 112 6846
subst 6754 6756 6735 6841 6847
= 6704 5653
= 6703 1
+ 6727 252
+ 51 6851
* 13 6852
+ 5 17
+ 6744 569
+ 51 6855
* 6854 6856
= 6857 1
+ 6728 2072
+ 1 6859
+ 6860 6739
+ 6745 920
+ 5 6862
+ 6863 6749
= 6864 1
+ 6859 6739
+ 1 6866
+ 6862 6749
+ 5 6868
= 6869 8
+ 6862 1
+ 6745 6772
= 6871 6872
spec 6834 2072 6835
spec 6873 6739 6874
refl 6867
law 6876
subst 6870 6866 6741 6875 6877
+ 6863 1
+ 5 6871
= 6879 6880
spec 22 6859 6845
spec 6881 6739 6882
subst 6865 6867 6742 6878 6883
* 1 6852
* 5 6852
+ 6885 6886
* 5 6856
* 17 6856
+ 6888 6889
= 6890 1
+ 6860 6886
+ 6863 6889
= 6893 6879
= 6889 1
* 5 51
* 5 6851
+ 6896 6897
* 17 51
* 17 6855
+ 6899 6900
= 6901 1
+ 5 6897
+ 17 6900
= 6904 25
+ 6744 1
* 17 6906
+ 6746 70
= 6907 6908
* 112 8
+ 148 311
= 6910 6911
all 6912
spec 74 5 1095
spec 6913 6727 6914
spec 6909 252 6915
refl 6903
law 6917
subst 6905 6897 6738 6916 6918
+ 1 6900
= 6901 6920
spec 53 5 1095
refl 6898
law 6923
subst 6921 6896 5 6922 6924
subst 6902 6903 6739 6919 6925
* 17 289
+ 6899 70
= 6927 6928
spec 6913 51 6914
spec 6929 6851 6930
subst 6895 6898 6739 6926 6931
refl 6892
law 6933
subst 6894 6886 6739 6932 6934
+ 1 6889
= 6890 6936
= 6888 1
* 1 6851
+ 52 6939
* 5 6855
+ 6896 6941
= 6942 1
+ 1 6939
+ 5 6941
= 6945 8
* 5 6906
+ 6745 59
= 6947 6948
spec 74 1 1095
spec 73 6727 6950
spec 6949 252 6951
refl 6944
law 6953
subst 6946 6939 6859 6952 6954
+ 1 6941
= 6942 6956
spec 53 1 1095
refl 6940
law 6959
subst 6957 52 1 6958 6960
subst 6943 6944 6860 6955 6961
* 5 289
+ 6896 59
= 6963 6964
spec 73 51 6950
spec 6965 6851 6966
subst 6938 6940 6860 6962 6967
refl 6887
law 6969
subst 6937 6885 6860 6968 6970
subst 6891 6892 6861 6935 6971
* 6854 1
+ 59 70
= 6973 6974
spec 80 1 1095
spec 79 5 6976
spec 6975 6852 6977
subst 6858 6887 6861 6972 6978
subst 6858 6861 6742 6884 6979
* 13 4887
* 6854 4918
= 6982 6973
= 4918 1
+ 6851 51
+ 6855 51
= 6986 1
+ 51 252
+ 6727 6988
+ 6744 289
+ 51 6906
= 6990 6991
+ 6784 8
+ 6784 1
+ 5 6994
= 6993 6995
all 6996
spec 34 6727 1095
spec 6997 51 6998
spec 6992 252 6999
+ 6727 1248
+ 569 51
+ 6744 7002
= 7003 6906
+ 1 569
= 1314 7005
spec 15 252 1095
spec 7006 51 7007
refl 7001
law 7009
subst 7004 1248 6988 7008 7010
+ 6855 1
+ 6744 1314
= 7012 7013
+ 6784 5
+ 7015 1
= 7016 6993
all 7017
spec 23 6727 1095
spec 7018 252 7019
spec 7014 51 7020
subst 6987 7001 6989 7011 7021
subst 6987 6989 6852 7000 7022
s 6851
= 1 6986
+ 6851 0
s 7026
+ 6855 0
s 7028
= 7029 193
add0 6851
law 7031
refl 7027
law 7033
subst 7030 7026 6851 7032 7034
addS 6851 0
law 7036
subst 6987 7027 7024 7035 7037
refl 6985
law 7039
subst 7025 6985 7024 7038 7040
= 4918 193
= 4917 1
* 1240 252
* 6988 569
= 7045 1
+ 252 6727
spec 7006 6727 7007
+ 6369 6727
* 51 569
+ 7050 6744
+ 1 6744
= 7051 7052
spec 56 252 1095
refl 7049
law 7055
subst 7053 6369 252 7054 7056
* 6988 1
+ 55 1453
= 7058 7059
+ 51 5
* 7061 1
+ 55 59
= 7062 7063
all 7064
spec 80 51 1095
spec 7065 127 7066
spec 7060 252 7067
subst 7046 7049 7047 7057 7068
subst 7046 7047 6851 7048 7069
= 4917 2249
refl 4886
law 7072
subst 7071 618 1240 1275 7073
subst 7043 7044 6851 7070 7074
refl 4887
law 7076
subst 7042 4886 6851 7075 7077
subst 6984 7024 6985 7041 7078
subst 6984 6985 6852 7023 7079
refl 6981
law 7081
subst 6983 4887 6852 7080 7082
= 6703 4923
spec 6213 1 6214
refl 6699
law 7086
subst 7084 8 13 7085 7087
subst 6850 6981 6853 7083 7088
subst 6850 6853 6742 6980 7089
refl 6700
law 7091
subst 6849 6699 6742 7090 7092
subst 6737 6743 6735 6848 7093
subst 6736 6700 6735 7094 7092
+ 6732 6860
+ 6747 127
+ 6746 7097
+ 17 7098
+ 7099 6863
= 7100 1
+ 2072 6731
+ 6728 7102
+ 1 7103
+ 5 7104
+ 920 7098
+ 6745 7106
+ 5 7107
+ 17 7108
= 7109 1
+ 5 7103
+ 1 7111
+ 17 7107
+ 5 7113
= 7114 8
= 7113 1
+ 5 7102
+ 6728 7117
+ 17 7106
+ 6745 7119
= 7120 6765
+ 17 6772
+ 920 25
= 7122 7123
+ 5 113
= 6800 7125
all 7126
spec 34 5 1095
spec 7127 2072 7128
spec 7124 6731 7129
refl 7118
law 7131
subst 7121 7117 6733 7130 7132
+ 17 6765
+ 6745 25
= 7134 7135
spec 7127 6728 7128
spec 7136 7102 7137
subst 7116 7118 6734 7133 7138
refl 7112
law 7140
subst 7115 7111 6734 7139 7141
spec 7127 1 7128
spec 32 7103 7143
subst 7110 7112 6735 7142 7144
+ 6731 6860
+ 5 7146
+ 7098 6863
+ 17 7148
= 7149 25
= 7148 1
+ 2072 6730
+ 6728 7152
+ 1 7153
+ 6729 7154
+ 920 7097
+ 6745 7156
+ 5 7157
+ 6746 7158
= 7159 1
+ 6729 7153
+ 1 7161
+ 6746 7157
+ 5 7163
= 7164 8
= 7163 1
+ 6729 7152
+ 6728 7167
+ 6746 7156
+ 6745 7169
= 7170 6765
+ 6746 6772
+ 6746 1
+ 920 7173
= 7172 7174
+ 6785 1
+ 5 7176
= 6788 7177
all 7178
spec 34 6729 1095
spec 7179 2072 7180
spec 7175 6730 7181
refl 7168
law 7183
subst 7171 7167 7102 7182 7184
+ 6746 6765
+ 6745 7173
= 7186 7187
spec 7179 6728 7180
spec 7188 7152 7189
subst 7166 7168 7103 7185 7190
refl 7162
law 7192
subst 7165 7161 7103 7191 7193
+ 6746 8
+ 5 7173
= 7195 7196
spec 7179 1 7180
spec 7197 7153 7198
subst 7160 7162 7104 7194 7199
+ 6730 6860
+ 6729 7201
+ 7097 6863
+ 6746 7203
= 7204 7173
= 7203 1
+ 2072 112
+ 6728 7207
+ 1 7208
+ 253 7209
+ 920 127
+ 6745 7211
+ 5 7212
+ 6747 7213
= 7214 1
+ 253 7208
+ 1 7216
+ 6747 7212
+ 5 7218
= 7219 8
= 7218 1
+ 253 7207
+ 6728 7222
+ 6747 7211
+ 6745 7224
= 7225 6765
+ 6747 6772
+ 920 6781
= 7227 7228
+ 3074 8
+ 3074 1
+ 5 7231
= 7230 7232
all 7233
spec 34 253 1095
spec 7234 2072 7235
spec 7229 112 7236
refl 7223
law 7238
subst 7226 7222 7152 7237 7239
+ 6747 6765
+ 6745 6781
= 7241 7242
spec 7234 6728 7235
spec 7243 7207 7244
subst 7221 7223 7153 7240 7245
refl 7217
law 7247
subst 7220 7216 7153 7246 7248
+ 6747 8
+ 5 6781
= 7250 7251
spec 7234 1 7235
spec 7252 7208 7253
subst 7215 7217 7154 7249 7254
+ 112 6860
+ 253 7256
+ 127 6863
+ 6747 7258
= 7259 6781
= 7258 1
+ 112 6859
+ 1 7262
+ 127 6862
+ 5 7264
= 7265 8
= 7264 1
+ 112 2072
+ 6728 7268
+ 127 920
+ 6745 7270
= 7271 6765
= 128 5653
spec 15 112 1095
spec 7273 2072 7274
refl 7269
law 7276
subst 7272 7268 7207 7275 7277
+ 127 6765
+ 6745 128
= 7279 7280
+ 252 8
+ 5 1098
= 7282 7283
all 7284
spec 34 112 1095
spec 7285 6728 7286
spec 7281 2072 7287
subst 7267 7269 7208 7278 7288
refl 7263
law 7290
subst 7266 7262 7208 7289 7291
+ 127 8
+ 5 128
= 7293 7294
spec 7285 1 7286
spec 7295 6859 7296
subst 7261 7263 7209 7292 7297
refl 7257
law 7299
subst 7260 7256 7209 7298 7300
+ 7097 1
+ 6747 128
= 7302 7303
+ 3074 5
+ 7305 1
= 7306 7230
all 7307
spec 23 253 1095
spec 7308 112 7309
spec 7304 6860 7310
subst 7206 7257 7210 7301 7311
subst 7206 7210 7154 7255 7312
refl 7202
law 7314
subst 7205 7201 7154 7313 7315
+ 7098 1
+ 6746 7302
= 7317 7318
spec 6790 6730 6791
spec 7319 6860 7320
subst 7151 7202 7155 7316 7321
subst 7151 7155 7104 7200 7322
refl 7147
law 7324
subst 7150 7146 7104 7323 7325
+ 7099 1
+ 17 7317
= 7327 7328
spec 6802 6731 6803
spec 7329 6860 7330
subst 7101 7147 7105 7326 7331
subst 7101 7105 6735 7145 7332
+ 6732 5478
+ 7099 6717
= 7335 7327
= 6717 1
* 6852 1
* 6856 5
= 7339 1
* 6851 1
+ 55 7341
* 6855 5
+ 218 7343
= 7344 1
+ 1 7341
+ 5 7343
= 7347 8
= 7343 1
* 6727 1
+ 7350 1453
* 6744 5
* 569 5
+ 7352 7353
= 7354 1
+ 6728 1453
+ 6745 7353
= 7357 6765
* 569 1
= 7359 2249
spec 66 252 1095
spec 7360 1 7361
refl 7356
law 7363
subst 7358 1453 2072 7362 7364
+ 1 7353
= 7354 7366
= 7352 1
* 127 2072
* 252 920
= 7370 1
* 2018 252
* 253 1
* 5 1453
= 7373 7374
spec 86 1 1095
spec 85 127 7376
spec 7375 252 7377
* 1452 252
* 252 5
* 7380 569
= 7381 2249
= 1453 2072
spec 66 127 1095
spec 7383 1 7384
refl 7379
law 7386
subst 7382 1452 2018 7385 7387
= 1 7381
* 7380 1
* 252 59
= 7390 7391
* 7353 1
* 569 59
= 7393 7394
all 7395
spec 86 127 1095
spec 7396 1 7397
spec 7392 252 7398
subst 7389 7379 7369 7399 7387
subst 7371 7379 7372 7388 7400
subst 7371 7372 6728 7378 7401
* 127 1453
* 252 7353
= 7404 1453
refl 7403
law 7406
subst 7405 1453 2072 7362 7407
* 6744 1
* 252 7359
= 7409 7410
spec 7396 252 7397
spec 7411 1 7412
subst 7368 7403 7369 7408 7413
subst 7368 7369 6728 7402 7414
refl 7351
law 7416
subst 7367 7350 6728 7415 7417
subst 7355 7356 6859 7365 7418
* 6855 1
+ 7409 7359
= 7420 7421
* 7015 1
* 6784 1
+ 7424 59
= 7423 7425
all 7426
spec 80 6727 1095
spec 7427 252 7428
spec 7422 1 7429
subst 7349 7351 6859 7419 7430
refl 7346
law 7432
subst 7348 7341 6859 7431 7433
+ 1 7343
= 7344 7435
spec 56 1 1095
refl 7342
law 7438
subst 7436 55 1 7437 7439
subst 7345 7346 6860 7434 7440
* 6856 1
+ 55 7420
= 7442 7443
spec 7065 6851 7066
spec 7444 1 7445
subst 7340 7342 6860 7441 7446
= 6717 64
subst 7448 4887 6852 7080 6720
subst 7337 7338 6860 7447 7449
refl 7334
law 7451
subst 7336 5478 6860 7450 7452
+ 1 6717
= 6725 7454
= 6713 1
= 6713 5653
= 6712 1
= 6712 70
refl 6706
law 7460
subst 7459 4887 6852 7080 7461
subst 7458 6886 6739 6932 7462
refl 6707
law 7464
subst 7457 6706 6739 7463 7465
subst 7456 6768 6732 6806 7466
+ 6707 5478
refl 7468
law 7469
subst 7455 6707 6732 7467 7470
subst 6726 7334 7096 7453 7471
subst 6726 7096 6735 7333 7472
subst 6726 6735 6700 7095 7473
subst 6715 5478 17 6724 7474
subst 6705 6707 569 6711 7475
mp 6701 6702 7476
intro 7477
mp 6698 1095 7478
intro 7479
gen 7480
mp 6692 1095 7481
intro 7482
dne 7483
mp 6689 1095 7484
intro 7485
gen 7486
mp 522 6684 7487
intro 7488
dne 7489
mp 536 6678 7490
intro 7491
intro 7492
intro 7493
gen 7494
gen 7495
gen 7496
gen 7497
gen 7498
mp 546 6671 7499
intro 7500
* 127 112
+ 7502 17
* 723 7503
+ 112 7504
= 7505 1
* 5 112
* 1 7507
* 17 112
* 1 7509
* 112 112
* 17 7511
* 1 7512
+ 17 7509
+ 5 7514
+ 7513 7515
+ 7510 7516
+ 7508 7517
+ 64 7518
* 5 7503
+ 7520 112
* 7521 618
+ 7522 17
= 1 7523
= 7523 1
+ 7513 7514
+ 7510 7526
+ 7508 7527
+ 64 7528
+ 7529 5
* 5 17
* 5 3238
* 112 127
* 5 7533
* 127 127
* 112 7535
* 5 7536
+ 112 7533
+ 7537 7538
+ 7534 7539
+ 7532 7540
+ 7531 7541
+ 7542 17
= 7543 1
+ 7528 5
+ 64 7545
+ 7541 17
+ 7531 7547
+ 7531 1
= 7548 7549
= 7547 1
+ 7527 5
+ 7508 7552
+ 7540 17
+ 7532 7554
+ 7532 1
= 7555 7556
= 7554 1
+ 7526 5
+ 7510 7559
+ 7539 17
+ 7534 7561
+ 7534 1
= 7562 7563
= 7561 1
+ 7514 5
+ 7513 7566
+ 7538 17
+ 7537 7568
+ 7537 1
= 7569 7570
= 7568 1
+ 5 7509
+ 17 7573
+ 112 25
+ 17 113
= 7575 7576
all 7295
spec 34 17 1095
spec 7578 5 7579
spec 7577 7509 7580
+ 7509 5
+ 17 7582
+ 7533 17
+ 112 7584
= 7585 113
+ 7533 1
+ 1 7533
= 7587 7588
spec 15 7509 1095
spec 7589 5 7590
refl 7583
law 7592
subst 7586 7582 7573 7591 7593
+ 7538 1
+ 112 7587
= 7595 7596
+ 2895 1
= 7598 7293
all 7599
spec 23 17 1095
spec 7600 7509 7601
spec 7597 5 7602
subst 7572 7583 7574 7594 7603
subst 7572 7574 7515 7581 7604
refl 7567
law 7606
subst 7571 7566 7515 7605 7607
+ 7539 1
+ 7537 7595
= 7609 7610
* 252 252
* 127 7612
* 17 7613
+ 7614 5
+ 7615 1
+ 7614 8
= 7616 7617
all 7618
spec 23 7513 1095
spec 7619 7514 7620
spec 7611 5 7621
subst 7565 7567 7516 7608 7622
refl 7560
law 7624
subst 7564 7559 7516 7623 7625
+ 7540 1
+ 7534 7609
= 7627 7628
* 17 6727
+ 7630 5
+ 7631 1
+ 7630 8
= 7632 7633
all 7634
spec 23 7510 1095
spec 7635 7526 7636
spec 7629 5 7637
subst 7558 7560 7517 7626 7638
refl 7553
law 7640
subst 7557 7552 7517 7639 7641
+ 7541 1
+ 7532 7627
= 7643 7644
* 17 854
+ 7646 5
+ 7647 1
+ 7646 8
= 7648 7649
all 7650
spec 23 7508 1095
spec 7651 7527 7652
spec 7645 5 7653
subst 7551 7553 7518 7642 7654
refl 7546
law 7656
subst 7550 7545 7518 7655 7657
+ 7542 1
+ 7531 7643
= 7659 7660
+ 7582 1
+ 7509 8
= 7662 7663
all 7664
spec 23 64 1095
spec 7665 7528 7666
spec 7661 5 7667
subst 7544 7546 7519 7658 7668
= 7523 42
= 7522 1
+ 7510 17
+ 64 7672
+ 51 112
* 7673 7674
+ 7534 112
+ 7531 7676
* 7677 1240
= 7678 1
+ 64 7508
+ 7680 7527
+ 7531 7532
+ 7682 1
+ 7531 7556
= 7683 7684
spec 7665 7508 7666
spec 7685 7527 7686
* 64 7674
* 7672 7674
+ 7688 7689
* 7531 1240
* 7676 1240
+ 7691 7692
= 7693 1
+ 7680 7689
+ 7682 7692
= 7696 7683
= 7692 1
+ 7510 7513
+ 7699 7514
+ 7534 7537
+ 7701 1
+ 7534 7570
= 7702 7703
spec 7635 7513 7636
spec 7704 7514 7705
* 7510 7674
* 17 7674
+ 7707 7708
* 7534 1240
* 112 1240
+ 7710 7711
= 7712 1
+ 7699 7708
+ 7701 7711
= 7715 7702
= 7711 1
+ 6899 7509
+ 1431 7533
= 7719 7588
spec 53 17 1095
refl 7718
law 7722
subst 7720 6899 17 7721 7723
* 112 289
+ 1431 311
= 7725 7726
* 127 8
* 127 5
+ 7729 1452
= 7728 7730
all 7731
spec 74 17 1095
spec 7732 51 7733
spec 7727 112 7734
subst 7717 7718 7514 7724 7735
refl 7714
law 7737
subst 7716 7708 7514 7736 7738
+ 1 7711
= 7712 7740
= 7710 1
* 7510 51
* 7510 112
+ 7743 7744
* 7534 51
* 7534 127
+ 7746 7747
= 7748 1
+ 7510 7744
+ 7534 7747
= 7751 7563
= 7747 1
* 7509 112
* 1 7754
* 7533 127
* 5 7756
= 7757 59
* 7533 1
* 112 1452
= 7759 7760
* 7729 1
* 127 59
= 7762 7763
all 7764
spec 86 17 1095
spec 7765 112 7766
spec 7761 112 7767
refl 7755
law 7769
subst 7758 7754 7512 7768 7770
* 7534 1
* 5 7759
= 7772 7773
spec 85 7509 7376
spec 7774 112 7775
subst 7753 7755 7513 7771 7776
refl 7750
law 7778
subst 7752 7744 7513 7777 7779
+ 1 7747
= 7748 7781
spec 53 7510 1095
refl 7745
law 7784
subst 7782 7743 7510 7783 7785
subst 7749 7750 7699 7780 7786
* 7534 289
+ 7746 7772
= 7788 7789
* 7630 8
* 7630 5
* 7630 1
+ 7792 7793
= 7791 7794
all 7795
spec 74 7510 1095
spec 7796 51 7797
spec 7790 112 7798
subst 7742 7745 7699 7787 7799
refl 7709
law 7801
subst 7741 7707 7699 7800 7802
subst 7713 7714 7700 7739 7803
* 7676 1
+ 7772 311
= 7805 7806
* 7631 1
+ 7793 59
= 7808 7809
all 7810
spec 80 7510 1095
spec 7811 17 7812
spec 7807 7674 7813
subst 7698 7709 7700 7804 7814
subst 7698 7700 7527 7706 7815
refl 7695
law 7817
subst 7697 7689 7527 7816 7818
+ 1 7692
= 7693 7820
= 7691 1
* 64 51
* 64 112
+ 7823 7824
* 7531 51
* 7531 127
+ 7826 7827
= 7828 1
+ 64 7824
+ 7531 7827
= 7831 7549
* 7531 1
* 5 70
= 7833 7834
spec 85 5 7376
spec 7835 112 7836
refl 7830
law 7838
subst 7832 7824 7508 7837 7839
+ 1 7827
= 7828 7841
spec 53 64 1095
refl 7825
law 7844
subst 7842 7823 64 7843 7845
subst 7829 7830 7680 7840 7846
* 7531 289
+ 7826 7833
= 7848 7849
* 7509 8
* 7509 5
* 7509 1
+ 7852 7853
= 7851 7854
all 7855
spec 74 64 1095
spec 7856 51 7857
spec 7850 112 7858
subst 7822 7825 7680 7847 7859
refl 7690
law 7861
subst 7821 7688 7680 7860 7862
subst 7694 7695 7681 7819 7863
* 7677 1
+ 7833 7805
= 7865 7866
* 7582 1
+ 7853 59
= 7868 7869
all 7870
spec 80 64 1095
spec 7871 7672 7872
spec 7867 7674 7873
subst 7679 7690 7681 7864 7874
subst 7679 7681 7529 7687 7875
* 7673 356
* 7677 618
= 7878 7865
= 618 1
+ 112 51
spec 7273 51 7274
= 1 1243
= 1243 1
+ 112 0
s 7885
= 1252 193
add0 112
law 7888
refl 7886
law 7890
subst 7887 7885 112 7889 7891
addS 112 0
law 7893
subst 7884 7886 356 7892 7894
refl 7881
law 7896
subst 7883 7881 356 7895 7897
subst 7880 7881 7674 7882 7898
refl 7877
law 7900
subst 7879 356 7674 7899 7901
* 1 618
= 7522 7903
= 7521 1
+ 64 7510
+ 7906 17
+ 7531 7534
+ 7908 1
+ 7531 7563
= 7909 7910
spec 7665 7510 7666
spec 7911 17 7912
= 7521 4580
= 7520 1
* 1 7573
* 5 25
+ 7531 59
= 7917 7918
spec 73 5 6950
spec 7919 7509 7920
= 7520 59
= 7503 1
= 7503 42
= 1452 2018
spec 66 112 1095
spec 7925 17 7926
refl 502
law 7928
subst 7924 406 7509 7927 7929
subst 7923 7582 7573 7591 7930
refl 505
law 7932
subst 7922 502 7573 7931 7933
subst 7915 7916 7906 7921 7934
refl 506
law 7936
subst 7914 505 7906 7935 7937
subst 7905 7907 7673 7913 7938
refl 507
law 7940
subst 7904 506 7673 7939 7941
subst 7671 7877 7675 7902 7942
subst 7671 7675 7529 7876 7943
refl 508
law 7945
subst 7670 507 7529 7944 7946
subst 7525 7530 7519 7669 7947
subst 7524 508 7519 7948 7946
+ 7513 7573
+ 7510 7950
+ 7508 7951
+ 64 7952
+ 17 7953
+ 17 7533
+ 7537 7955
+ 7534 7956
+ 7532 7957
+ 7531 7958
+ 112 7959
= 7960 1
+ 17 7952
+ 64 7962
+ 112 7958
+ 7531 7964
= 7965 7549
= 7964 1
+ 17 7951
+ 7508 7968
+ 112 7957
+ 7532 7970
= 7971 7556
= 7970 1
+ 17 7950
+ 7510 7974
+ 112 7956
+ 7534 7976
= 7977 7563
= 7976 1
+ 7513 7574
+ 112 7955
+ 7537 7981
= 7982 7570
refl 7980
law 7984
subst 7983 7574 7515 7581 7985
+ 112 7570
+ 7537 113
= 7987 7988
spec 7578 7513 7579
spec 7989 7573 7990
subst 7979 7980 7516 7986 7991
refl 7975
law 7993
subst 7978 7974 7516 7992 7994
+ 112 7563
+ 7534 113
= 7996 7997
spec 7578 7510 7579
spec 7998 7950 7999
subst 7973 7975 7517 7995 8000
refl 7969
law 8002
subst 7972 7968 7517 8001 8003
+ 112 7556
+ 7532 113
= 8005 8006
spec 7578 7508 7579
spec 8007 7951 8008
subst 7967 7969 7518 8004 8009
refl 7963
law 8011
subst 7966 7962 7518 8010 8012
+ 112 7549
+ 7531 113
= 8014 8015
spec 7578 64 7579
spec 8016 7952 8017
subst 7961 7963 7519 8013 8018
= 7505 113
= 7504 1
+ 1 1041
+ 51 8022
* 8023 7573
* 5 127
+ 5 8025
+ 51 8026
* 8027 7955
= 8028 1
+ 7508 7699
+ 64 8030
+ 7573 8031
+ 7532 7701
+ 7531 8033
+ 7955 8034
= 8035 1
+ 7513 7509
+ 7510 8037
+ 7508 8038
+ 64 8039
+ 5 8040
+ 7537 7533
+ 7534 8042
+ 7532 8043
+ 7531 8044
+ 17 8045
= 8046 1
+ 5 8039
+ 64 8048
+ 17 8044
+ 7531 8050
= 8051 7549
= 8050 1
+ 5 8038
+ 7508 8054
+ 17 8043
+ 7532 8056
= 8057 7556
= 8056 1
+ 5 8037
+ 7510 8060
+ 17 8042
+ 7534 8062
= 8063 7563
+ 17 7570
+ 7537 25
= 8065 8066
spec 7127 7513 7128
spec 8067 7509 8068
refl 8061
law 8070
subst 8064 8060 7950 8069 8071
+ 17 7563
+ 7534 25
= 8073 8074
spec 7127 7510 7128
spec 8075 8037 8076
subst 8059 8061 7951 8072 8077
refl 8055
law 8079
subst 8058 8054 7951 8078 8080
+ 17 7556
+ 7532 25
= 8082 8083
spec 7127 7508 7128
spec 8084 8038 8085
subst 8053 8055 7952 8081 8086
refl 8049
law 8088
subst 8052 8048 7952 8087 8089
+ 17 7549
+ 7531 25
= 8091 8092
spec 7127 64 7128
spec 8093 8039 8094
subst 8047 8049 7953 8090 8095
+ 7509 8031
+ 5 8097
+ 7533 8034
+ 17 8099
= 8100 25
= 8099 1
+ 7509 8030
+ 64 8103
+ 7533 8033
+ 7531 8105
= 8106 7549
= 8105 1
+ 7509 7699
+ 7508 8109
+ 7533 7701
+ 7532 8111
= 8112 7556
= 8111 1
+ 7509 7513
+ 7510 8115
+ 7533 7537
+ 7534 8117
= 8118 7563
spec 7589 7513 7590
refl 8116
law 8121
subst 8119 8115 8037 8120 8122
+ 7533 7563
+ 7534 7587
= 8124 8125
+ 6727 8
+ 6727 1
+ 5 8128
= 8127 8129
all 8130
spec 34 7509 1095
spec 8131 7510 8132
spec 8126 7513 8133
subst 8114 8116 8038 8123 8134
refl 8110
law 8136
subst 8113 8109 8038 8135 8137
+ 7533 7556
+ 7532 7587
= 8139 8140
spec 8131 7508 8132
spec 8141 7699 8142
subst 8108 8110 8039 8138 8143
refl 8104
law 8145
subst 8107 8103 8039 8144 8146
+ 7533 7549
+ 7531 7587
= 8148 8149
spec 8131 64 8132
spec 8150 8030 8151
subst 8102 8104 8040 8147 8152
refl 8098
law 8154
subst 8101 8097 8040 8153 8155
+ 7955 1
+ 17 7587
= 8157 8158
spec 6802 7509 6803
spec 8159 8031 8160
subst 8036 8098 8041 8156 8161
subst 8036 8041 7953 8096 8162
* 51 7573
* 8022 7573
+ 8164 8165
* 51 7955
* 8026 7955
+ 8167 8168
= 8169 1
+ 7573 8165
+ 7955 8168
= 8172 8157
= 8168 1
+ 7508 7513
+ 7906 8175
+ 7532 7537
+ 7908 8177
= 8178 1
+ 7510 8175
+ 64 8180
+ 7534 8177
+ 7531 8182
= 8183 7549
+ 7534 7556
+ 7532 7563
= 8185 8186
+ 7630 1
+ 5 8188
= 7633 8189
all 8190
spec 34 7510 1095
spec 8191 7508 8192
spec 8187 7513 8193
refl 8181
law 8195
subst 8184 8180 8030 8194 8196
spec 7911 8175 7912
subst 8179 8181 8031 8197 8198
* 1041 7573
+ 7916 8200
* 5 7955
* 8025 7955
+ 8202 8203
= 8204 1
+ 7906 8200
+ 7908 8203
= 8207 7909
= 8203 1
* 1041 5
* 1041 7509
+ 8210 8211
* 8025 17
* 8025 7533
+ 8213 8214
= 8215 1
+ 7508 8211
+ 7532 8214
= 8218 7556
= 8214 1
* 112 7509
* 1 8221
* 127 7533
* 5 8223
= 8224 59
= 8223 1
* 406 112
* 7502 127
= 8228 2018
refl 8227
law 8230
subst 8229 406 7509 7927 8231
= 1 8228
* 7502 1
* 127 311
= 8234 8235
all 7392
spec 86 112 1095
spec 8237 17 8238
spec 8236 112 8239
subst 8233 8227 8221 8240 8231
subst 8226 8227 7754 8232 8241
subst 8226 7754 7512 7768 8242
refl 8222
law 8244
subst 8225 8221 7512 8243 8245
* 8025 1
* 5 1452
= 8247 8248
spec 85 112 7376
spec 8249 7509 8250
subst 8220 8222 7513 8246 8251
refl 8217
law 8253
subst 8219 8211 7513 8252 8254
+ 1 8214
= 8215 8256
= 8213 1
* 1 148
* 5 146
= 8260 59
spec 7925 5 7926
refl 8259
law 8263
subst 8261 148 7507 8262 8264
spec 8249 5 8250
subst 8258 8259 7508 8265 8266
refl 8212
law 8268
subst 8257 8210 7508 8267 8269
subst 8216 8217 8175 8255 8270
* 8025 25
+ 8213 8247
= 8272 8273
* 17 252
* 8275 8
* 8275 5
* 8275 1
+ 8277 8278
= 8276 8279
all 8280
spec 74 1041 1095
spec 8281 5 8282
spec 8274 7509 8283
subst 8209 8212 8175 8271 8284
refl 8206
law 8286
subst 8208 8200 8175 8285 8287
+ 1 8203
= 8204 8289
refl 8201
law 8291
subst 8290 7916 7906 7921 8292
subst 8205 8206 8176 8288 8293
* 8026 1
+ 59 8247
= 8295 8296
spec 79 1041 6976
spec 8297 7573 8298
subst 8174 8201 8176 8294 8299
subst 8174 8176 8031 8199 8300
refl 8171
law 8302
subst 8173 8165 8031 8301 8303
+ 1 8168
= 8169 8305
= 8167 1
* 51 7509
+ 218 8308
* 51 7533
+ 2305 8310
= 8311 1
+ 5 8308
+ 17 8310
= 8314 25
spec 56 7509 1095
refl 8313
law 8317
subst 8315 8308 7509 8316 8318
+ 1 8310
= 8311 8320
spec 56 5 1095
refl 8309
law 8323
subst 8321 218 5 8322 8324
subst 8312 8313 7573 8319 8325
* 51 25
+ 2305 55
= 8327 8328
* 51 8
+ 218 55
= 8330 8331
all 8332
spec 74 51 1095
spec 8333 5 8334
spec 8329 7509 8335
subst 8307 8309 7573 8326 8336
refl 8166
law 8338
subst 8306 8164 7573 8337 8339
subst 8170 8171 8032 8304 8340
* 8027 1
+ 55 8295
= 8342 8343
spec 7065 8022 7066
spec 8344 7573 8345
subst 8029 8166 8032 8341 8346
subst 8029 8032 7953 8163 8347
* 8023 502
* 8027 7503
= 8350 8342
refl 8349
law 8352
subst 8351 502 7573 7931 8353
* 1 7503
= 7504 8355
= 723 1
+ 8022 51
+ 8026 51
= 8359 1
+ 51 1041
+ 1 8361
+ 5 289
+ 51 8
= 8363 8364
spec 34 1 1095
spec 33 51 8366
spec 8365 1041 8367
+ 1041 51
+ 1 8369
+ 8025 51
+ 5 8371
= 8372 8
+ 8025 1
+ 1 8025
= 8374 8375
spec 15 1041 1095
spec 8376 51 8377
refl 8370
law 8379
subst 8373 8369 8361 8378 8380
+ 8026 1
+ 5 8374
= 8382 8383
spec 22 1041 6845
spec 8384 51 8385
subst 8360 8370 8362 8381 8386
subst 8360 8362 8023 8368 8387
s 8022
= 1 8359
+ 8022 0
s 8391
+ 8026 0
s 8393
= 8394 193
add0 8022
law 8396
refl 8392
law 8398
subst 8395 8391 8022 8397 8399
addS 8022 0
law 8401
subst 8360 8392 8389 8400 8402
refl 8358
law 8404
subst 8390 8358 8389 8403 8405
= 723 193
= 625 1
* 7674 1
* 1240 5
= 8410 1
+ 55 311
+ 218 7729
= 8413 1
+ 1 311
+ 5 7729
= 8416 8
spec 7925 1 7926
refl 8415
law 8419
subst 8417 311 1041 8418 8420
+ 1 7729
= 8413 8422
refl 8412
law 8424
subst 8423 55 1 7437 8425
subst 8414 8415 8022 8421 8426
* 1240 1
+ 55 1452
= 8428 8429
spec 7065 112 7066
spec 8430 1 8431
subst 8411 8412 8022 8427 8432
= 625 64
refl 361
law 8435
subst 8434 356 7674 7899 8436
subst 8408 8409 8022 8433 8437
refl 501
law 8439
subst 8407 361 8022 8438 8440
subst 8357 8389 8358 8406 8441
subst 8357 8358 8023 8388 8442
refl 503
law 8444
subst 8356 501 8023 8443 8445
subst 8021 8349 8024 8354 8446
subst 8021 8024 7953 8348 8447
refl 504
law 8449
subst 8020 503 7953 8448 8450
subst 7506 7954 7519 8019 8451
subst 7506 7519 508 7949 8452
gen 8453
gen 8454
gen 8455
gen 8456
mp 513 7501 8457
intro 8458
imp 480 6244
all 8460
imp 8461 89
all 8462
imp 8463 89
imp 204 8464
all 8465
spec 8465 1 1095
spec 92 1 1095
mp 92 8467 8468
intro 8469
imp 360 6244
all 8471
imp 8472 89
all 8473
imp 8474 89
imp 436 8475
imp 8465 8476
all 8477
= 7 0
imp 8479 89
all 8480
imp 8481 89
imp 8482 491
all 8483
imp 8484 89
all 8485
imp 8486 89
imp 97 8487
ind 8465
* 6 112
s 8490
* 8491 1
* 238 0
s 8493
= 8492 8494
imp 8495 89
all 8496
imp 8497 89
imp 8482 8498
all 8499
spec 8485 0 1095
spec 181 1 1095
imp 97 186
imp 236 8503
= 722 17
imp 8505 89
all 8506
imp 8507 89
imp 108 2422
imp 8508 8509
all 8510
spec 125 193 1095
spec 8511 0 8512
spec 8504 1 8513
mp 8482 8514 1095
spec 97 1 1095
mp 97 8515 8516
mp 180 8502 8517
intro 8518
dne 8519
intro 8520
gen 8521
mp 8500 8501 8522
intro 8523
intro 8524
mp 8488 8489 8525
spec 5437 5 5438
mp 102 8527 5440
mp 436 8528 1095
mp 204 1095 8529
= 7 618
imp 8531 89
all 8532
imp 8533 89
* 4918 17
s 8535
= 6254 8536
imp 8537 89
all 8538
imp 8539 89
imp 8534 8540
all 8541
imp 8542 89
all 8543
imp 8544 89
* 441 5
= 8546 6466
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
= 113 112
imp 8553 89
all 8554
imp 8555 89
* 571 5
= 8557 6477
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 6235 8564
imp 6405 8565
imp 4916 8566
imp 1313 8567
imp 4464 4962
imp 302 8569
all 8570
* 742 5
s 6502
= 8572 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 436 8580
imp 5043 8581
imp 8571 8582
imp 1328 8583
all 8584
= 289 576
imp 8586 89
all 8587
imp 8588 89
= 59 747
imp 8590 89
all 8591
imp 8592 89
imp 421 8593
imp 302 8594
all 8595
* 775 5
* 4185 1
s 8598
= 8597 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 436 8606
imp 432 8607
imp 8596 8608
imp 8589 8609
all 8610
all 8611
spec 457 112 1095
spec 8612 17 8613
spec 8585 17 8614
spec 8568 5 8615
mp 417 8616 1095
mp 428 8617 1095
spec 92 17 1095
mp 8556 8618 8619
mp 797 8620 1095
= 7 620
imp 8622 89
all 8623
imp 8624 89
* 6607 17
s 8626
= 6639 8627
imp 8628 89
all 8629
imp 8630 89
imp 8625 8631
all 8632
imp 8633 89
all 8634
imp 8635 89
= 7 846
imp 8637 89
all 8638
imp 8639 89
* 5187 1
* 5218 17
s 8642
= 8641 8643
imp 8644 89
all 8645
imp 8646 89
imp 8640 8647
all 8648
imp 8649 89
all 8650
imp 8651 89
* 127 8627
+ 8653 17
* 6607 8654
s 8655
= 6639 8656
imp 8657 89
all 8658
imp 8659 89
imp 8625 8660
all 8661
* 17 6466
+ 8663 1
spec 8650 8664 1095
* 775 1
= 8666 5
imp 8667 89
all 8668
imp 8669 89
s 6717
* 6303 8671
* 112 8671
+ 8673 5
* 4918 8674
s 8675
= 1 8656
* 6607 1
s 8678
* 127 8679
+ 8680 1
* 6607 8681
s 8682
* 6609 8679
= 8683 8684
* 5218 1
s 8686
* 5 8687
+ 8688 1
* 5218 8689
s 8690
* 5218 5
s 8692
* 8693 8687
= 8691 8694
all 8695
spec 468 4918 1095
spec 8696 112 8697
spec 8685 5 8698
refl 8676
law 8700
subst 8677 8676 8672 8699 8701
= 1 127
imp 8703 89
* 6609 8627
= 6639 8705
imp 8706 89
all 8707
imp 8708 89
* 5218 252
s 8710
= 8666 8711
imp 8712 89
all 8713
imp 8714 89
* 8711 5
= 8666 8716
imp 8717 89
all 8718
imp 8719 89
imp 8715 8720
= 6559 17
imp 8722 89
all 8723
imp 8724 89
= 6559 69
imp 8726 89
all 8727
imp 8728 89
imp 8725 8729
all 8730
* 193 569
s 8732
spec 322 8733 1095
spec 8731 6303 8734
spec 8721 8671 8735
= 7 252
imp 8737 89
all 8738
imp 8739 89
= 8641 8711
imp 8741 89
all 8742
imp 8743 89
imp 6636 8744
spec 8745 1 1095
spec 209 127 6191
spec 325 1 1095
spec 324 127 8748
mp 8625 8749 1095
mp 4336 8747 8750
mp 8704 8751 1095
mp 8740 8746 8752
mp 6643 8736 8753
mp 8709 1095 8754
intro 8755
* 5218 112
s 8757
* 8711 8758
= 8641 8759
imp 8760 89
all 8761
imp 8762 89
subst 1632 1 127 1095 1634
* 846 747
s 8765
* 8766 1
= 8767 5
imp 8768 89
all 8769
imp 8770 89
* 8671 6303
= 1 8705
* 6609 1
* 1 6609
= 8774 8775
spec 66 6303 1095
spec 8776 8671 8777
refl 8672
law 8779
subst 8773 8672 8772 8778 8780
* 4155 1
= 8782 8627
imp 8783 89
all 8784
imp 8785 89
= 8767 8758
imp 8787 89
all 8788
imp 8789 89
* 8758 5
= 8767 8791
imp 8792 89
all 8793
imp 8794 89
imp 8790 8795
* 1169 780
s 8797
* 8798 1
= 8799 17
imp 8800 89
all 8801
imp 8802 89
= 8799 69
imp 8804 89
all 8805
imp 8806 89
imp 8803 8807
all 8808
spec 322 4126 1095
spec 8809 8671 8810
spec 8796 6303 8811
* 4126 17
= 8813 8671
spec 8784 17 1095
mp 8814 8815 1095
intro 8816
mp 8786 8812 8817
subst 8771 8772 8672 8781 8818
subst 8763 127 1 8764 8819
mp 8709 1095 8820
intro 8821
mp 8704 8756 8822
intro 8823
dne 8824
subst 8670 8672 8676 8702 8825
intro 8826
gen 8827
mp 8662 8665 8828
intro 8829
mp 8652 1095 8830
intro 8831
gen 8832
mp 8549 1095 8833
intro 8834
dne 8835
mp 8636 1095 8836
intro 8837
gen 8838
mp 8552 8621 8839
intro 8840
dne 8841
mp 8545 1095 8842
intro 8843
gen 8844
mp 8463 8530 8845
intro 8846
dne 8847
intro 8848
intro 8849
gen 8850
mp 8478 8526 8851
mp 8466 8470 8852
intro 8853
intro 8854
gen 8855
gen 8856
mp 500 8459 8857
intro 8858
s 148
* 17 8860
+ 8861 5
* 112 8862
s 8863
= 8864 1
* 17 17
* 5 8866
* 1 8867
+ 3030 7531
+ 8868 8869
+ 51 8870
s 406
* 8872 8860
= 1 8873
= 8873 1
+ 51 7531
+ 51 3030
* 8876 8877
+ 51 7509
+ 51 7507
* 8879 8880
= 8881 1
+ 8868 7531
+ 8877 8883
* 5 7512
+ 8885 7509
+ 8880 8886
= 8887 1
+ 3030 8883
+ 51 8889
+ 7507 8886
+ 51 8891
= 8892 289
+ 8885 1
+ 7507 8894
+ 7507 1
+ 8885 8896
= 8895 8897
+ 3238 8
+ 3238 1
+ 5 8900
= 8899 8901
all 8902
spec 34 3030 1095
spec 8903 8868 8904
spec 8898 7531 8905
refl 8890
law 8907
subst 8893 8889 8870 8906 8908
+ 8880 1
+ 51 8896
= 8910 8911
+ 7061 1
= 8913 8364
all 8914
spec 23 51 1095
spec 8915 3030 8916
spec 8912 8883 8917
subst 8888 8890 8871 8909 8918
* 51 8877
* 7531 8877
+ 8920 8921
* 51 8880
* 7509 8880
+ 8923 8924
= 8925 1
+ 8877 8921
+ 8880 8924
= 8928 8910
= 8924 1
+ 7531 8868
+ 7509 1
+ 1 7509
= 8932 8933
spec 15 7531 1095
spec 8934 8868 8935
* 7531 3030
+ 7826 8937
* 7509 51
* 7509 7507
+ 8939 8940
= 8941 1
+ 7531 8937
+ 7509 8940
= 8944 8932
= 8940 1
* 1 8866
* 5 8947
* 5 7511
* 17 8949
= 8950 1
* 64 8866
spec 7835 8866 7836
* 59 8866
* 69 7511
* 1 7511
= 8955 8956
= 70 3030
spec 66 5 1095
spec 8958 1 8959
refl 8954
law 8961
subst 8957 59 64 8960 8962
= 1 8955
* 148 1
* 112 59
= 8965 8966
all 8967
spec 86 5 1095
spec 8968 1 8969
spec 84 8866 8970
subst 8964 8954 8948 8971 8962
subst 8951 8954 8952 8963 8972
subst 8951 8952 8868 8953 8973
* 17 3030
* 5 8975
* 112 7507
* 17 8977
= 8978 70
= 8977 1
* 3030 17
* 7507 1
* 5 311
= 8982 8983
spec 85 17 7376
spec 8984 17 8985
* 70 17
* 148 112
= 8988 1041
= 311 1041
spec 66 17 1095
spec 8990 1 8991
refl 8987
law 8993
subst 8989 70 3030 8992 8994
= 1 8988
spec 7765 1 7766
spec 8967 17 8997
subst 8996 8987 8975 8998 8994
subst 8980 8987 8981 8995 8999
subst 8980 8981 8947 8986 9000
refl 8976
law 9002
subst 8979 8975 8947 9001 9003
* 17 311
= 7853 9005
spec 8968 17 8969
spec 9006 3030 9007
subst 8946 8976 8948 9004 9008
subst 8946 8948 8868 8974 9009
refl 8943
law 9011
subst 8945 8937 8868 9010 9012
+ 1 8940
= 8941 9014
spec 53 7531 1095
refl 8938
law 9017
subst 9015 7826 7531 9016 9018
subst 8942 8943 8931 9013 9019
* 7509 289
+ 8939 7853
= 9021 9022
* 7533 8
* 7533 5
+ 9025 7759
= 9024 9026
all 9027
spec 74 7531 1095
spec 9028 51 9029
spec 9023 3030 9030
subst 8930 8938 8931 9020 9031
subst 8930 8931 8883 8936 9032
refl 8927
law 9034
subst 8929 8921 8883 9033 9035
+ 1 8924
= 8925 9037
= 8923 1
* 51 51
* 51 3030
+ 9040 9041
* 51 7507
+ 9040 9043
= 9044 1
+ 51 9041
+ 51 9043
= 9047 289
spec 56 3030 1095
refl 9046
law 9050
subst 9048 9041 3030 9049 9051
+ 1 9043
= 9044 9053
spec 56 51 1095
refl 9042
law 9056
subst 9054 9040 51 9055 9057
subst 9045 9046 8877 9052 9058
* 51 289
+ 9040 55
= 9060 9061
spec 8333 51 8334
spec 9062 3030 9063
subst 9039 9042 8877 9059 9064
refl 8922
law 9066
subst 9038 8920 8877 9065 9067
subst 8926 8927 8884 9036 9068
* 8879 1
+ 55 7853
= 9070 9071
spec 7065 7531 7066
spec 9072 8877 9073
subst 8882 8922 8884 9069 9074
subst 8882 8884 8871 8919 9075
* 8876 459
* 8879 8860
= 9078 9070
= 8860 1
+ 3030 51
+ 1 7507
= 8896 9082
spec 15 3030 1095
spec 9083 51 9084
s 3030
+ 7507 51
= 1 9087
= 9087 1
+ 3030 0
s 9090
+ 7507 0
s 9092
= 9093 193
add0 3030
law 9095
refl 9091
law 9097
subst 9094 9090 3030 9096 9098
addS 3030 0
law 9100
subst 9089 9091 9086 9099 9101
refl 9081
law 9103
subst 9088 9081 9086 9102 9104
= 8860 193
refl 459
law 9107
subst 9106 70 3030 8992 9108
subst 9080 9086 9081 9105 9109
subst 9080 9081 8877 9085 9110
refl 9077
law 9112
subst 9079 459 8877 9111 9113
* 1 8860
= 8873 9115
= 8872 1
+ 7531 51
spec 8934 51 8935
s 7531
+ 7509 51
= 1 9121
= 9121 1
+ 7531 0
s 9124
+ 7509 0
s 9126
= 9127 193
add0 7531
law 9129
refl 9125
law 9131
subst 9128 9124 7531 9130 9132
addS 7531 0
law 9134
subst 9123 9125 9120 9133 9135
refl 9118
law 9137
subst 9122 9118 9120 9136 9138
= 8872 193
spec 8990 5 8991
refl 464
law 9142
subst 9140 69 7531 9141 9143
subst 9117 9120 9118 9139 9144
subst 9117 9118 8876 9119 9145
refl 465
law 9147
subst 9116 464 8876 9146 9148
subst 8875 9077 8878 9114 9149
subst 8875 8878 8871 9076 9150
subst 8874 465 8871 9151 9148
+ 8870 51
+ 7507 7509
+ 8885 9154
+ 9155 51
= 9156 1
+ 51 8869
+ 8868 9158
+ 8885 289
+ 51 8894
= 9160 9161
* 17 7536
+ 9163 8
+ 9163 1
+ 5 9165
= 9164 9166
all 9167
spec 34 8868 1095
spec 9168 51 9169
spec 9162 8869 9170
+ 8869 51
+ 8868 9172
+ 9154 51
+ 8885 9174
= 9175 8894
= 9174 1
+ 3030 8876
+ 7507 289
= 9179 8911
spec 8903 51 8904
spec 9180 7531 9181
+ 3030 9118
+ 7507 9121
= 9184 8896
refl 9183
law 9186
subst 9185 9118 8876 9119 9187
+ 9154 1
+ 7507 8932
= 9189 9190
+ 3238 5
+ 9192 1
= 9193 8899
all 9194
spec 23 3030 1095
spec 9195 7531 9196
spec 9191 51 9197
subst 9177 9183 9178 9188 9198
subst 9177 9178 9158 9182 9199
refl 9173
law 9201
subst 9176 9172 9158 9200 9202
+ 9155 1
+ 8885 9189
= 9204 9205
+ 9163 5
+ 9207 1
= 9208 9164
all 9209
spec 23 8868 1095
spec 9210 8869 9211
spec 9206 51 9212
subst 9157 9173 9159 9203 9213
subst 9157 9159 8871 9171 9214
s 8870
= 1 9156
+ 8870 0
s 9218
+ 9155 0
s 9220
= 9221 193
add0 8870
law 9223
refl 9219
law 9225
subst 9222 9218 8870 9224 9226
addS 8870 0
law 9228
subst 9157 9219 9216 9227 9229
refl 9153
law 9231
subst 9217 9153 9216 9230 9232
= 8864 193
= 8863 1
* 1 7531
+ 9236 5
+ 1 9237
* 17 9238
* 5 7509
+ 9240 17
+ 5 9241
* 112 9242
= 9243 1
* 17 9237
+ 70 9245
* 112 9241
+ 148 9247
= 9248 1
+ 3030 9245
+ 7507 9247
= 9251 8896
= 9247 1
* 17 9236
+ 9254 69
* 112 9240
+ 9256 406
= 9257 1
+ 8868 69
+ 8885 406
= 9260 8894
refl 9259
law 9262
subst 9261 69 7531 9141 9263
+ 1 406
= 9257 9265
= 9256 1
* 17 7531
* 1 9268
* 5 8221
= 9270 59
= 8221 1
* 7531 17
spec 9006 17 9007
* 69 17
= 8227 1041
refl 9275
law 9277
subst 9276 69 7531 9141 9278
= 1 8227
* 406 1
* 112 70
= 9281 9282
spec 7765 5 7766
spec 9283 17 9284
subst 9280 9275 9268 9285 9278
subst 9272 9275 9273 9279 9286
subst 9272 9273 8867 9274 9287
refl 9269
law 9289
subst 9271 9268 8867 9288 9290
* 3030 7531
spec 8984 7531 8985
* 70 7531
* 148 7509
= 9295 7510
refl 9294
law 9297
subst 9296 70 3030 8992 9298
= 1 9295
spec 8967 7531 8997
subst 9300 9294 9254 9301 9298
subst 9267 9294 9292 9299 9302
subst 9267 9292 9269 9293 9303
subst 9267 9269 8868 9291 9304
refl 9255
law 9306
subst 9266 9254 8868 9305 9307
subst 9258 9259 8883 9264 9308
+ 9240 1
* 112 9310
+ 9256 311
= 9311 9312
spec 7732 9236 7733
spec 9313 5 9314
subst 9253 9255 8883 9309 9315
refl 9250
law 9317
subst 9252 9245 8883 9316 9318
+ 1 9247
= 9248 9320
refl 9246
law 9322
subst 9321 70 3030 8992 9323
subst 9249 9250 8889 9319 9324
spec 7732 1 7733
spec 6912 9237 9326
subst 9244 9246 8889 9325 9327
subst 9244 8889 8870 8906 9328
= 8863 311
= 8862 1
+ 9237 1
+ 9241 5
= 9333 1
+ 9236 13
+ 9240 8
+ 5 9310
= 9336 9337
* 17 7533
+ 9339 8
+ 9339 1
+ 5 9341
= 9340 9342
all 9343
spec 34 9236 1095
spec 9344 1 9345
spec 9338 5 9346
+ 9236 8
+ 9240 18
= 9349 9310
refl 9348
law 9351
subst 9350 8 13 7085 9352
+ 9241 1
+ 9240 25
= 9354 9355
+ 9339 5
+ 9357 1
= 9358 9340
all 9359
spec 23 9236 1095
spec 9360 5 9361
spec 9356 1 9362
subst 9334 9348 9335 9353 9363
subst 9334 9335 9238 9347 9364
= 8862 13
= 8861 1
* 5 8877
* 17 8880
= 9369 1
+ 5 9236
spec 6213 9236 6214
* 5 3030
+ 6896 9373
* 17 7507
+ 6899 9375
= 9376 1
+ 5 9373
+ 17 9375
= 9379 25
= 9375 1
* 64 17
spec 7835 17 7836
* 59 17
* 69 112
= 9385 1041
refl 9384
law 9387
subst 9386 59 64 8960 9388
= 1 9385
spec 84 17 8970
subst 9390 9384 9373 9391 9388
subst 9381 9384 9382 9389 9392
subst 9381 9382 9236 9383 9393
refl 9378
law 9395
subst 9380 9373 9236 9394 9396
+ 1 9375
= 9376 9398
refl 9374
law 9400
subst 9399 6896 5 6922 9401
subst 9377 9378 9371 9397 9402
spec 6929 3030 6930
subst 9370 9374 9371 9403 9404
subst 9370 9371 9237 9372 9405
= 8861 70
refl 460
law 9408
subst 9407 459 8877 9111 9409
subst 9367 9368 9237 9406 9410
refl 461
law 9412
subst 9366 460 9237 9411 9413
subst 9331 9332 9238 9365 9414
refl 462
law 9416
subst 9330 461 9238 9415 9417
subst 9235 9239 8870 9329 9418
refl 463
law 9420
subst 9234 462 8870 9419 9421
subst 8865 9216 9153 9233 9422
subst 8865 9153 8871 9215 9423
subst 8865 8871 465 9152 9424
gen 9425
gen 9426
gen 9427
mp 469 8859 9428
intro 9429
* 3492 5
* 4126 1
s 9432
= 9431 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
= 58 252
imp 9441 89
all 9442
spec 4915 193 1095
spec 293 1 1095
mp 293 9444 9445
imp 692 186
imp 4766 9447
spec 8511 17 8512
spec 9448 112 9449
+ 193 5
= 9451 17
spec 478 5 1095
+ 6 17
= 9454 1
+ 51 13
+ 168 5
= 1 9457
= 9457 1
+ 51 17
+ 9460 5
= 9461 1
+ 51 18
= 9463 289
refl 8364
law 9465
subst 9464 8 13 7085 9466
+ 9460 1
+ 51 25
= 9468 9469
spec 8915 5 8916
spec 9470 1 9471
subst 9462 8364 9456 9467 9472
= 9457 13
= 168 1
+ 5 51
spec 6213 51 6214
+ 17 51
= 1 9478
= 9478 1
s 2988
+ 17 0
s 9482
= 9483 193
add0 5
law 9485
refl 9481
law 9487
subst 9484 2988 5 9486 9488
addS 5 0
law 9490
subst 9480 9481 6 9489 9491
refl 9476
law 9493
subst 9479 9476 6 9492 9494
subst 9475 9476 7061 9477 9495
refl 7
law 9497
subst 9474 6 7061 9496 9498
subst 9459 8913 9456 9473 9499
subst 9458 7 9456 9500 9498
+ 289 5
spec 8915 1 8916
spec 8914 5 9503
= 9454 42
= 6 1
+ 1 51
spec 15 1 1095
spec 14 51 9508
= 1 9476
= 9476 1
s 2979
= 9481 193
refl 9512
law 9514
subst 9513 2979 1 2995 9515
addS 1 0
law 9517
subst 9511 9512 193 9516 9518
refl 9507
law 9520
subst 9510 9507 193 9519 9521
subst 9506 9507 289 9509 9522
refl 9451
law 9524
subst 9505 193 289 9523 9525
subst 9455 9502 9456 9504 9526
subst 9455 9456 7 9501 9527
subst 9455 7 17 1095 9528
mp 9452 9453 9529
intro 9530
mp 480 9450 9531
mp 2951 9532 1095
mp 6235 9446 9533
* 5065 5
s 8782
= 9535 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
* 3492 1
* 3491 3491
* 3491 9545
s 9546
= 9544 9547
imp 9548 89
all 9549
= 289 3491
imp 9551 89
all 9552
imp 9553 89
spec 404 437 1095
= 289 625
imp 9556 89
all 9557
imp 9558 89
imp 302 9559
imp 6413 9560
spec 309 168 1095
spec 9561 252 9562
mp 6409 9563 6444
mp 1328 9564 1095
mp 9554 9555 9565
* 620 747
s 9567
* 9568 5
s 8767
= 9569 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
* 618 17
* 618 5064
* 9578 9579
+ 9580 5
* 5065 9581
= 9582 9536
imp 9583 89
all 9584
imp 9585 89
* 356 5
* 356 3491
* 9587 9588
+ 9589 1
spec 9575 9590 1095
* 3492 9590
* 4126 9589
s 9593
= 9592 9594
spec 9584 9589 1095
= 9582 1
* 3492 9589
+ 9598 9544
* 5065 9580
+ 9600 9535
= 9601 1
+ 9598 9547
* 5064 5064
* 5064 9604
s 9605
+ 9600 9606
= 9607 1
* 570 9589
s 9609
+ 9598 9610
* 4064 9580
s 9612
+ 9600 9613
= 9614 1
+ 3492 570
* 9616 9589
s 9617
+ 5065 4064
* 9619 9580
s 9620
* 1 9580
s 9622
= 9621 9623
= 1 4155
= 4155 1
+ 356 168
* 9627 569
s 9628
+ 618 356
* 9630 576
s 9631
= 9632 1
+ 3491 570
s 9634
= 1 9619
+ 5065 1
+ 5064 1
s 9638
= 9637 9639
spec 11 3491 1095
spec 9640 570 9641
refl 9616
law 9643
subst 9636 9616 9635 9642 9644
= 9632 193
* 9630 1
+ 628 361
= 9647 9648
+ 620 5
* 9650 1
+ 5667 59
= 9651 9652
all 9653
spec 80 356 1095
spec 9654 168 9655
spec 9649 569 9656
refl 9629
law 9658
subst 9646 9628 9634 9657 9659
subst 9633 9635 9616 9645 9660
* 1 576
s 9662
= 4155 9663
+ 356 17
s 9665
= 1 9630
addS 356 17
law 9668
refl 9627
law 9670
subst 9667 9627 9666 9669 9671
= 620 193
+ 618 112
= 1 9674
refl 9665
law 9676
subst 9675 9665 127 1095 9677
refl 618
law 9679
subst 9673 127 9665 9678 9680
subst 1236 9666 9627 9672 9681
refl 4126
law 9683
subst 9664 618 9627 9682 9684
subst 9626 9629 9616 9661 9685
subst 9625 4126 9616 9686 9684
refl 9618
law 9688
subst 9624 9616 4126 9687 9689
+ 9598 9609
s 9691
+ 9600 9612
s 9693
= 9694 193
= 1 9620
* 9619 1
* 5065 1
* 4064 1
+ 9698 9699
= 9697 9700
+ 9568 5
* 9702 1
* 9568 1
+ 9704 59
= 9703 9705
all 9706
spec 80 3492 1095
spec 9707 570 9708
spec 9701 9589 9709
refl 9617
law 9711
subst 9696 9617 9691 9710 9712
refl 9692
law 9714
subst 9695 9691 9617 9713 9715
addS 9598 9609
law 9717
subst 9615 9692 9618 9716 9718
subst 9615 9618 9594 9690 9719
+ 9600 193
= 9607 9721
= 1 9612
= 9612 1
* 168 9587
* 569 9588
* 9725 9726
* 576 9579
* 1 9728
= 9729 9605
* 356 9578
= 1 9731
= 9731 1
* 168 5
* 356 9734
* 356 17
* 618 9736
= 9737 628
refl 9735
law 9739
subst 9738 9734 569 1095 9740
+ 9240 7507
+ 7531 9742
+ 5 9743
= 1 9737
= 9737 1
+ 5 7531
* 7674 9747
* 1240 7514
= 9749 1
+ 9747 9742
+ 7514 1
+ 17 8932
= 9752 9753
spec 6802 7531 6803
spec 9754 9742 9755
* 51 9747
* 112 9747
+ 9757 9758
* 51 7514
* 127 7514
+ 9760 9761
= 9762 1
+ 9747 9758
+ 7514 9761
= 9765 9752
= 9761 1
+ 7507 9240
+ 1 3238
= 8900 9769
spec 15 7507 1095
spec 9770 9240 9771
* 112 7531
+ 148 9773
* 127 7509
+ 146 9775
= 9776 1
+ 7507 9773
+ 3238 9775
= 9779 8900
= 9775 1
* 5 406
* 17 7502
= 9783 70
refl 9782
law 9785
subst 9784 406 7509 7927 9786
* 7507 17
* 3238 1
* 17 1452
= 9789 9790
spec 8968 112 8969
spec 9791 17 9792
* 148 17
* 146 112
= 9795 1041
refl 9794
law 9797
subst 9796 148 7507 8262 9798
= 1 9795
* 146 1
* 127 70
= 9801 9802
spec 8237 5 8238
spec 9803 17 9804
subst 9800 9794 9773 9805 9798
subst 9781 9794 9788 9799 9806
subst 9781 9788 9782 9793 9807
subst 9781 9782 9240 9787 9808
refl 9778
law 9810
subst 9780 9773 9240 9809 9811
+ 1 9775
= 9776 9813
refl 9774
law 9815
subst 9814 148 7507 8262 9816
subst 9777 9778 9768 9812 9817
* 127 25
+ 146 1452
= 9819 9820
* 252 8
+ 7380 1453
= 9822 9823
all 9824
spec 74 112 1095
spec 9825 5 9826
spec 9821 7531 9827
subst 9767 9774 9768 9818 9828
subst 9767 9768 9742 9772 9829
refl 9764
law 9831
subst 9766 9758 9742 9830 9832
+ 1 9761
= 9762 9834
= 9760 1
* 51 7531
+ 218 9837
+ 2305 8308
= 9839 1
+ 5 9837
+ 17 8308
= 9842 25
spec 56 7531 1095
refl 9841
law 9845
subst 9843 9837 7531 9844 9846
+ 1 8308
= 9839 9848
refl 9838
law 9850
subst 9849 218 5 8322 9851
subst 9840 9841 9747 9847 9852
spec 8329 7531 8335
subst 9836 9838 9747 9853 9854
refl 9759
law 9856
subst 9835 9757 9747 9855 9857
subst 9763 9764 9751 9833 9858
spec 8430 9747 8431
subst 9750 9759 9751 9859 9860
subst 9750 9751 9744 9756 9861
* 7674 9734
* 1240 9736
= 9864 8428
= 9736 1
* 9460 5
* 7674 17
= 9868 1
+ 218 69
+ 2305 406
= 9871 1
+ 5 69
+ 17 406
= 9874 25
refl 9873
law 9876
subst 9875 69 7531 9141 9877
= 9871 9265
refl 9870
law 9880
subst 9879 218 5 8322 9881
subst 9872 9873 9747 9878 9882
= 8409 8412
spec 7065 17 7066
spec 9884 5 9885
subst 9869 9870 9747 9883 9886
= 9736 3030
= 356 1
spec 4581 51 4582
= 1 7881
= 7881 1
= 7886 193
add0 17
law 9894
refl 9483
law 9896
subst 9893 9482 17 9895 9897
addS 17 0
law 9899
subst 9892 9483 168 9898 9900
refl 9478
law 9902
subst 9891 9478 168 9901 9903
subst 9889 9478 9460 9890 9904
refl 9734
law 9906
subst 9888 168 9460 9905 9907
subst 9866 9867 9747 9887 9908
refl 9863
law 9910
subst 9865 9734 9747 9909 9911
* 1 9736
= 9737 9913
subst 9914 356 7674 7899 9740
subst 9746 9863 9748 9912 9915
subst 9746 9748 9744 9862 9916
subst 9745 9735 9744 9917 9740
+ 5 7507
* 9460 9919
+ 17 3238
* 7674 9921
= 9922 1
+ 7531 9240
+ 9919 9924
+ 7509 9339
+ 9921 9926
= 9927 1
+ 7507 9924
+ 5 9929
+ 3238 9926
+ 17 9931
= 9932 25
= 9931 1
+ 7531 9768
+ 3238 9339
+ 7509 9936
= 9937 8932
refl 9935
law 9939
subst 9938 9768 9742 9772 9940
+ 3238 8932
+ 7509 8900
= 9942 9943
+ 854 8
+ 854 1
+ 5 9946
= 9945 9947
all 9948
spec 34 7507 1095
spec 9949 7531 9950
spec 9944 9240 9951
subst 9934 9935 9743 9941 9952
refl 9930
law 9954
subst 9933 9929 9743 9953 9955
+ 9921 1
+ 17 8900
= 9957 9958
spec 6802 7507 6803
spec 9959 9924 9960
subst 9928 9930 9744 9956 9961
* 51 9919
* 17 9919
+ 9963 9964
* 51 9921
* 112 9921
+ 9966 9967
= 9968 1
+ 9919 9964
+ 9921 9967
= 9971 9957
= 9967 1
+ 69 9375
* 112 3238
+ 406 9975
= 9976 1
+ 7531 9375
+ 7509 9975
= 9979 8932
= 9975 1
* 7531 112
spec 9006 112 9007
* 406 127
= 9984 2018
refl 9385
law 9986
subst 9985 69 7531 9141 9987
= 1 9984
spec 9283 112 9284
subst 9989 9385 9375 9990 9987
subst 9981 9385 9982 9988 9991
subst 9981 9982 9240 9983 9992
refl 9978
law 9994
subst 9980 9375 9240 9993 9995
+ 1 9975
= 9976 9997
refl 9974
law 9999
subst 9998 69 7531 9141 10000
subst 9977 9978 9924 9996 10001
* 112 25
+ 406 311
= 10003 10004
spec 7732 5 7733
spec 10005 7507 10006
subst 9973 9974 9924 10002 10007
refl 9970
law 10009
subst 9972 9964 9924 10008 10010
+ 1 9967
= 9968 10012
= 9966 1
+ 218 9043
* 51 3238
+ 2305 10016
= 10017 1
+ 5 9043
+ 17 10016
= 10020 25
spec 56 7507 1095
refl 10019
law 10023
subst 10021 9043 7507 10022 10024
+ 1 10016
= 10017 10026
refl 10015
law 10028
subst 10027 218 5 8322 10029
subst 10018 10019 9919 10025 10030
spec 8329 7507 8335
subst 10014 10015 9919 10031 10032
refl 9965
law 10034
subst 10013 9963 9919 10033 10035
subst 9969 9970 9925 10011 10036
spec 9884 9919 9885
subst 9923 9965 9925 10037 10038
subst 9923 9925 9744 9962 10039
* 9460 9587
* 7674 9578
= 10042 8409
= 9578 1
* 7674 5
* 1240 17
= 10046 1
+ 218 148
+ 2305 146
= 10049 1
+ 5 148
+ 17 146
= 10052 25
refl 10051
law 10054
subst 10053 148 7507 8262 10055
+ 1 146
= 10049 10057
refl 10048
law 10059
subst 10058 218 5 8322 10060
subst 10050 10051 9919 10056 10061
spec 8430 5 8431
subst 10047 10048 9919 10062 10063
= 9578 3030
refl 9587
law 10066
subst 10065 356 7674 7899 10067
subst 10044 10045 9919 10064 10068
refl 10041
law 10070
subst 10043 9587 9919 10069 10071
* 1 9578
= 9731 10073
refl 9725
law 10075
subst 10074 168 9460 9905 10076
subst 9733 10041 9920 10072 10077
subst 9733 9920 9744 10040 10078
subst 9733 9744 9735 9918 10079
subst 9733 9735 3491 9741 10080
subst 9732 9725 3491 10081 10076
* 5064 1
= 10083 9605
= 1 9728
= 9728 1
* 569 356
* 10087 3491
* 576 618
* 10089 5064
* 1 5064
= 10090 10091
* 576 1
= 10093 9662
spec 66 569 1095
spec 10094 356 10095
refl 10088
law 10097
subst 10092 10087 3491 10096 10098
= 1 10090
* 10089 1
* 576 628
= 10101 10102
* 747 5
* 10104 1
* 747 59
= 10105 10106
all 10107
spec 86 569 1095
spec 10108 356 10109
spec 10103 3491 10110
subst 10100 10088 9726 10111 10098
subst 10086 10088 9545 10099 10112
refl 9726
law 10114
subst 10085 9726 9545 10113 10115
refl 9546
law 10117
subst 10084 9545 9726 10116 10118
subst 9730 3491 9725 10082 10119
* 9578 1
* 4064 10121
* 9731 10093
= 10122 10123
* 4110 59
* 747 1
* 625 10126
= 10125 10127
all 10128
* 2166 59
* 1014 70
= 10130 10131
all 10132
all 10133
spec 412 168 1095
spec 10134 569 10135
spec 10129 9587 10136
spec 10124 9588 10137
subst 9724 9727 9546 10120 10138
refl 9609
law 10140
subst 9723 9609 9546 10139 10141
refl 9603
law 10143
subst 9722 9546 9609 10142 10144
subst 9608 9611 9594 9720 10145
+ 9600 1
= 9601 10147
refl 9599
law 10149
subst 10148 9544 9547 1095 10150
subst 9602 9603 9594 10146 10151
+ 9580 1
* 5065 10153
+ 9600 9698
= 10154 10155
* 9568 8
+ 9569 9704
= 10157 10158
all 10159
spec 74 3492 1095
spec 10160 9589 10161
spec 10156 1 10162
subst 9597 9599 9594 10152 10163
mp 9595 9596 10164
intro 10165
mp 9586 9591 10166
intro 10167
mp 9577 1095 10168
intro 10169
gen 10170
mp 9550 9566 10171
intro 10172
dne 10173
mp 9543 1095 10174
intro 10175
gen 10176
mp 9443 9534 10177
intro 10178
dne 10179
mp 9440 1095 10180
intro 10181
gen 10182
mp 435 1095 10183
intro 10184
dne 10185
intro 10186
intro 10187
intro 10188
intro 10189
gen 10190
gen 10191
gen 10192
gen 10193
mp 458 9430 10194
intro 10195
* 7502 69
= 10197 1
* 112 83
* 112 69
* 127 10200
= 10201 1
* 112 7834
* 146 148
= 1 10204
spec 9803 70 9804
refl 408
law 10207
subst 10205 408 10203 10206 10208
= 10201 1452
= 10200 1
* 17 148
= 1 10212
= 10212 1
= 10212 70
refl 7834
law 10216
subst 10215 70 3030 8992 10217
subst 10214 9373 9236 9394 10218
subst 10213 7834 9236 10219 10217
* 17 64
= 9773 1
* 1 69
= 9782 59
refl 10223
law 10225
subst 10224 69 7531 9141 10226
* 3030 5
spec 8984 5 8985
* 70 5
= 9794 3030
refl 10230
law 10232
subst 10231 70 3030 8992 10233
= 1 9794
spec 8967 5 8997
subst 10235 10230 10221 10236 10233
subst 10222 10230 10228 10234 10237
subst 10222 10228 10223 10229 10238
subst 10222 10223 9236 10227 10239
= 10200 311
refl 83
law 10242
subst 10241 59 64 8960 10243
subst 10211 10221 9236 10240 10244
subst 10211 9236 7834 10220 10245
refl 10199
law 10247
subst 10210 83 7834 10246 10248
subst 10202 10203 408 10209 10249
spec 8236 59 8239
subst 10198 10199 408 10250 10251
gen 10252
gen 10253
gen 10254
gen 10255
mp 413 10196 10256
intro 10257
spec 395 1 1095
mp 302 10259 1095
* 168 1
* 17 8866
s 10262
= 10261 10263
imp 10264 89
all 10265
imp 10266 89
s 59
* 6 10268
= 10269 399
spec 10265 10268 1095
s 64
* 193 10272
* 1 1
* 1 10274
s 10275
= 10273 10276
subst 2086 5 193 1095 2094
* 6 5
s 10279
* 3742 10280
= 10281 1
+ 10274 10275
+ 10274 10283
+ 10274 10284
+ 1 10285
+ 1 10286
+ 1 10287
+ 51 10288
+ 51 10289
* 193 193
* 193 10291
s 10292
* 6 6
* 6 10294
s 10295
= 1 10296
= 10296 1
+ 10289 51
+ 397 398
+ 397 10300
+ 397 10301
+ 5 10302
+ 5 10303
+ 5 10304
+ 51 10305
+ 10306 51
= 10307 1
+ 10288 51
+ 51 10309
+ 10305 51
+ 51 10311
= 10312 289
= 10311 1
+ 51 10287
+ 1 10315
spec 8365 10287 8367
+ 10287 51
+ 1 10318
+ 10304 51
+ 5 10320
= 10321 8
= 10320 1
+ 51 10286
+ 1 10324
spec 8365 10286 8367
+ 10286 51
+ 1 10327
+ 10303 51
+ 5 10329
= 10330 8
= 10329 1
+ 51 10285
+ 1 10333
spec 8365 10285 8367
+ 10285 51
+ 1 10336
+ 10302 51
+ 5 10338
= 10339 8
= 10338 1
+ 51 10284
+ 10274 10342
+ 397 289
+ 397 1
+ 51 10345
= 10344 10346
+ 8866 8
+ 8866 1
+ 5 10349
= 10348 10350
all 10351
spec 34 10274 1095
spec 10352 51 10353
spec 10347 10284 10354
+ 10284 51
+ 10274 10356
+ 10301 51
+ 397 10358
= 10359 10345
= 10358 1
+ 51 10283
+ 10274 10362
spec 10347 10283 10354
+ 10283 51
+ 10274 10365
+ 10300 51
+ 397 10367
= 10368 10345
= 10367 1
+ 51 10275
+ 10274 10371
spec 10347 10275 10354
+ 10275 51
+ 10274 10374
+ 398 51
+ 397 10376
= 10377 10345
+ 398 1
+ 1 398
= 10379 10380
spec 15 10275 1095
spec 10381 51 10382
refl 10375
law 10384
subst 10378 10374 10371 10383 10385
+ 10300 1
+ 397 10379
= 10387 10388
+ 8866 5
+ 10390 1
= 10391 10348
all 10392
spec 23 10274 1095
spec 10393 10275 10394
spec 10389 51 10395
subst 10370 10375 10372 10386 10396
subst 10370 10372 10362 10373 10397
refl 10366
law 10399
subst 10369 10365 10362 10398 10400
+ 10301 1
+ 397 10387
= 10402 10403
spec 10393 10283 10394
spec 10404 51 10405
subst 10361 10366 10363 10401 10406
subst 10361 10363 10342 10364 10407
refl 10357
law 10409
subst 10360 10356 10342 10408 10410
+ 10302 1
+ 397 10402
= 10412 10413
spec 10393 10284 10394
spec 10414 51 10415
subst 10341 10357 10343 10411 10416
subst 10341 10343 10333 10355 10417
refl 10337
law 10419
subst 10340 10336 10333 10418 10420
+ 10303 1
+ 5 10412
= 10422 10423
spec 22 10285 6845
spec 10424 51 10425
subst 10332 10337 10334 10421 10426
subst 10332 10334 10324 10335 10427
refl 10328
law 10429
subst 10331 10327 10324 10428 10430
+ 10304 1
+ 5 10422
= 10432 10433
spec 22 10286 6845
spec 10434 51 10435
subst 10323 10328 10325 10431 10436
subst 10323 10325 10315 10326 10437
refl 10319
law 10439
subst 10322 10318 10315 10438 10440
+ 10305 1
+ 5 10432
= 10442 10443
spec 22 10287 6845
spec 10444 51 10445
subst 10314 10319 10316 10441 10446
subst 10314 10316 10289 10317 10447
refl 10310
law 10449
subst 10313 10309 10289 10448 10450
+ 10306 1
+ 51 10442
= 10452 10453
spec 8915 10288 8916
spec 10454 51 10455
subst 10308 10310 10290 10451 10456
s 10289
= 1 10307
+ 10289 0
s 10460
+ 10306 0
s 10462
= 10463 193
add0 10289
law 10465
refl 10461
law 10467
subst 10464 10460 10289 10466 10468
addS 10289 0
law 10470
subst 10308 10461 10458 10469 10471
refl 10299
law 10473
subst 10459 10299 10458 10472 10474
= 10296 193
= 10295 1
+ 1 10274
+ 1 10478
+ 51 10479
* 289 10480
+ 5 397
+ 5 10482
+ 51 10483
* 7061 10484
= 10485 1
+ 1 10284
+ 10480 10487
+ 5 10301
+ 10484 10489
= 10490 1
+ 10479 10487
+ 51 10492
+ 10483 10489
+ 51 10494
= 10495 289
= 10494 1
+ 10478 10487
+ 1 10498
+ 10482 10489
+ 5 10500
= 10501 8
= 10500 1
+ 10274 10487
+ 1 10504
+ 397 10489
+ 5 10506
= 10507 8
+ 397 8
+ 5 10345
= 10509 10510
spec 10352 1 10353
spec 10511 10284 10512
refl 10505
law 10514
subst 10508 10504 10286 10513 10515
+ 10482 1
= 10517 10510
spec 22 10274 6845
spec 10518 10487 10519
subst 10503 10505 10287 10516 10520
refl 10499
law 10522
subst 10502 10498 10287 10521 10523
+ 10483 1
+ 5 10517
= 10525 10526
spec 22 10478 6845
spec 10527 10487 10528
subst 10497 10499 10288 10524 10529
refl 10493
law 10531
subst 10496 10492 10288 10530 10532
+ 10484 1
+ 51 10525
= 10534 10535
spec 8915 10479 8916
spec 10536 10487 10537
subst 10491 10493 10289 10533 10538
* 51 10480
* 1 10480
+ 10540 10541
* 51 10484
* 5 10484
+ 10543 10544
= 10545 1
+ 10480 10541
+ 10484 10544
= 10548 10534
= 10544 1
* 1 10479
+ 52 10551
* 5 10483
+ 6896 10553
= 10554 1
+ 1 10551
+ 5 10553
= 10557 8
= 10553 1
* 1 10478
+ 10274 10560
* 5 10482
+ 397 10562
= 10563 10345
* 5 8
+ 397 59
= 10565 10566
spec 73 1 6950
spec 10567 10274 10568
refl 10561
law 10570
subst 10564 10560 10283 10569 10571
spec 10567 10478 10568
subst 10559 10561 10284 10572 10573
refl 10556
law 10575
subst 10558 10551 10284 10574 10576
+ 1 10553
= 10554 10578
refl 10552
law 10580
subst 10579 52 1 6958 10581
subst 10555 10556 10487 10577 10582
spec 6965 10479 6966
subst 10550 10552 10487 10583 10584
refl 10547
law 10586
subst 10549 10541 10487 10585 10587
+ 1 10544
= 10545 10589
= 10543 1
* 51 10479
+ 9040 10592
* 51 10483
+ 9040 10594
= 10595 1
+ 51 10592
+ 51 10594
= 10598 289
= 10594 1
* 51 10478
+ 55 10601
* 51 10482
+ 218 10603
= 10604 1
+ 1 10601
+ 5 10603
= 10607 8
= 10603 1
* 51 10274
+ 55 10610
* 51 397
+ 218 10612
= 10613 1
+ 1 10610
+ 5 10612
= 10616 8
spec 56 10274 1095
refl 10615
law 10619
subst 10617 10610 10274 10618 10620
+ 1 10612
= 10613 10622
refl 10611
law 10624
subst 10623 55 1 7437 10625
subst 10614 10615 10478 10621 10626
spec 8333 1 8334
spec 8332 10274 10628
subst 10609 10611 10478 10627 10629
refl 10606
law 10631
subst 10608 10601 10478 10630 10632
+ 1 10603
= 10604 10634
refl 10602
law 10636
subst 10635 55 1 7437 10637
subst 10605 10606 10479 10633 10638
spec 8332 10478 10628
subst 10600 10602 10479 10639 10640
refl 10597
law 10642
subst 10599 10592 10479 10641 10643
+ 1 10594
= 10595 10645
refl 10593
law 10647
subst 10646 9040 51 9055 10648
subst 10596 10597 10480 10644 10649
spec 9062 10479 9063
subst 10591 10593 10480 10650 10651
refl 10542
law 10653
subst 10590 10540 10480 10652 10654
subst 10546 10547 10488 10588 10655
spec 7065 1 7066
spec 7064 10480 10657
subst 10486 10542 10488 10656 10658
subst 10486 10488 10289 10539 10659
* 289 10291
* 7061 10294
= 10662 7062
= 10294 1
* 289 289
* 7061 7061
= 10666 1
+ 289 10478
spec 8914 10478 9503
* 1 289
+ 9060 10670
* 51 7061
* 5 7061
+ 10672 10673
= 10674 1
+ 289 10670
+ 7061 10673
= 10677 8913
= 10673 1
+ 52 10274
+ 6896 397
+ 1 397
= 10681 10682
refl 10680
law 10684
subst 10683 52 1 6958 10685
spec 6965 1 6966
subst 10679 10680 10478 10686 10687
refl 10676
law 10689
subst 10678 10670 10478 10688 10690
+ 1 10673
= 10674 10692
= 10672 1
+ 9040 218
= 10695 1
+ 51 55
+ 51 218
= 10698 289
refl 10697
law 10700
subst 10699 55 1 7437 10701
+ 1 218
= 10695 10703
refl 9061
law 10705
subst 10704 9040 51 9055 10706
subst 10696 10697 289 10702 10707
spec 9062 1 9063
subst 10694 9061 289 10708 10709
refl 10671
law 10711
subst 10693 9060 289 10710 10712
subst 10675 10676 10668 10691 10713
spec 7064 289 10657
subst 10667 10671 10668 10714 10715
subst 10667 10668 10480 10669 10716
* 289 193
* 7061 6
= 10719 7062
refl 10718
law 10721
subst 10720 193 289 9523 10722
* 1 6
= 10294 10724
refl 10291
law 10726
subst 10725 193 289 9523 10727
subst 10664 10718 10665 10723 10728
subst 10664 10665 10480 10717 10729
refl 10661
law 10731
subst 10663 10291 10480 10730 10732
* 1 10294
= 10295 10734
refl 10292
law 10736
subst 10735 193 289 9523 10737
subst 10477 10661 10481 10733 10738
subst 10477 10481 10289 10660 10739
refl 10293
law 10741
subst 10476 10292 10289 10740 10742
subst 10298 10458 10299 10475 10743
subst 10298 10299 10290 10457 10744
subst 10297 10293 10290 10745 10742
+ 51 289
+ 51 10478
* 10747 10748
+ 51 7061
+ 51 10482
* 10750 10751
= 10752 1
+ 1 10487
+ 51 10754
+ 10748 10755
+ 5 10489
+ 51 10757
+ 10751 10758
= 10759 1
+ 10478 10755
+ 51 10761
+ 10482 10758
+ 51 10763
= 10764 289
= 10763 1
+ 10274 10755
+ 1 10767
+ 397 10758
+ 5 10769
= 10770 8
= 10769 1
+ 10274 10754
+ 51 10773
+ 397 10757
+ 51 10775
= 10776 289
= 10775 1
spec 10511 10487 10512
subst 10778 10505 10287 10516 10779
refl 10774
law 10781
subst 10777 10773 10287 10780 10782
spec 10347 10754 10354
subst 10772 10774 10315 10783 10784
refl 10768
law 10786
subst 10771 10767 10315 10785 10787
spec 10518 10755 10519
subst 10766 10768 10316 10788 10789
subst 10766 10316 10289 10317 10790
refl 10762
law 10792
subst 10765 10761 10289 10791 10793
+ 10751 1
+ 51 10517
= 10795 10796
spec 8915 10478 8916
spec 10797 10755 10798
subst 10760 10762 10290 10794 10799
* 51 10748
* 289 10748
+ 10801 10802
* 51 10751
* 7061 10751
+ 10804 10805
= 10806 1
+ 10748 10802
+ 10751 10805
= 10809 10795
= 10805 1
+ 1 10283
+ 10748 10812
+ 5 10300
+ 10751 10814
= 10815 1
+ 10478 10812
+ 51 10817
+ 10482 10814
+ 51 10819
= 10820 289
= 10819 1
+ 10274 10812
+ 1 10823
+ 397 10814
+ 5 10825
= 10826 8
spec 10511 10283 10512
refl 10824
law 10829
subst 10827 10823 10487 10828 10830
spec 10518 10812 10519
subst 10822 10824 10754 10831 10832
refl 10818
law 10834
subst 10821 10817 10754 10833 10835
spec 10797 10812 10798
subst 10816 10818 10755 10836 10837
* 1 10748
+ 10801 10839
* 5 10751
+ 10804 10841
= 10842 1
+ 10748 10839
+ 10751 10841
= 10845 10795
= 10841 1
+ 52 10560
+ 6896 10562
= 10849 1
+ 1 10560
+ 5 10562
= 10852 8
refl 10851
law 10854
subst 10853 10560 10283 10569 10855
+ 1 10562
= 10849 10857
refl 10848
law 10859
subst 10858 52 1 6958 10860
subst 10850 10851 10812 10856 10861
spec 6965 10478 6966
subst 10847 10848 10812 10862 10863
refl 10844
law 10865
subst 10846 10839 10812 10864 10866
+ 1 10841
= 10842 10868
= 10804 1
+ 9040 10601
+ 9040 10603
= 10872 1
+ 51 10601
+ 51 10603
= 10875 289
refl 10874
law 10877
subst 10876 10601 10478 10630 10878
= 10872 10634
refl 10871
law 10881
subst 10880 9040 51 9055 10882
subst 10873 10874 10748 10879 10883
spec 9062 10478 9063
subst 10870 10871 10748 10884 10885
refl 10840
law 10887
subst 10869 10801 10748 10886 10888
subst 10843 10844 10813 10867 10889
spec 7064 10748 10657
subst 10811 10840 10813 10890 10891
subst 10811 10813 10755 10838 10892
refl 10808
law 10894
subst 10810 10802 10755 10893 10895
+ 1 10805
= 10806 10897
refl 10803
law 10899
subst 10898 10801 10748 10886 10900
subst 10807 10808 10756 10896 10901
* 10750 1
+ 55 7062
= 10903 10904
spec 7065 289 7066
spec 10905 10748 10906
subst 10753 10803 10756 10902 10907
subst 10753 10756 10290 10800 10908
* 193 1
s 10910
* 10747 10911
* 10750 10280
= 10913 10903
= 10280 1
+ 10478 51
+ 10482 51
= 10917 1
+ 51 10274
+ 1 10919
spec 8365 10274 8367
+ 10274 51
+ 1 10922
+ 397 51
+ 5 10924
= 10925 8
= 10345 10682
spec 15 10274 1095
spec 10927 51 10928
refl 10923
law 10930
subst 10926 10922 10919 10929 10931
spec 10518 51 10519
subst 10918 10923 10920 10932 10933
subst 10918 10920 10748 10921 10934
s 10478
= 1 10917
+ 10478 0
s 10938
+ 10482 0
s 10940
= 10941 193
add0 10478
law 10943
refl 10939
law 10945
subst 10942 10938 10478 10944 10946
addS 10478 0
law 10948
subst 10918 10939 10936 10947 10949
refl 10916
law 10951
subst 10937 10916 10936 10950 10952
= 10280 193
= 10279 1
* 289 1
* 7061 5
= 10957 1
+ 55 10274
+ 218 397
= 10960 10682
refl 10959
law 10962
subst 10961 55 1 7437 10963
spec 7064 1 10657
subst 10958 10959 10478 10964 10965
= 10279 64
refl 10910
law 10968
subst 10967 193 289 9523 10969
subst 10955 10956 10478 10966 10970
refl 10911
law 10972
subst 10954 10910 10478 10971 10973
subst 10915 10936 10916 10953 10974
subst 10915 10916 10748 10935 10975
refl 10912
law 10977
subst 10914 10911 10748 10976 10978
* 1 10280
= 10281 10980
s 193
= 3742 1
+ 289 51
+ 7061 51
= 10985 1
+ 51 9507
+ 51 9476
= 10988 289
refl 10987
law 10990
subst 10989 9507 289 9509 10991
spec 8914 51 9503
subst 10986 10987 10747 10992 10993
s 289
= 1 10985
+ 289 0
s 10997
+ 7061 0
s 10999
= 11000 193
add0 289
law 11002
refl 10998
law 11004
subst 11001 10997 289 11003 11005
addS 289 0
law 11007
subst 10986 10998 10995 11006 11008
refl 10984
law 11010
subst 10996 10984 10995 11009 11011
= 3742 193
refl 10982
law 11014
subst 11013 193 289 9523 11015
subst 10983 10995 10984 11012 11016
subst 10983 10984 10747 10994 11017
* 10982 10911
refl 11019
law 11020
subst 10981 10982 10747 11018 11021
subst 10282 10912 10749 10979 11022
subst 10282 10749 10290 10909 11023
subst 10282 10290 10293 10746 11024
subst 10277 193 5 10278 11025
mp 10270 10271 11026
intro 11027
mp 10267 1095 11028
intro 11029
gen 11030
mp 196 10260 11031
intro 11032
dne 11033
intro 11034
gen 11035
mp 405 10258 11036
intro 11037
spec 198 1 1095
imp 302 1359
spec 189 0 1095
spec 11040 1 11041
mp 302 11042 1095
mp 1358 11043 1635
intro 11044
mp 192 11039 11045
intro 11046
gen 11047
mp 396 11038 11048
intro 11049
imp 383 89
all 11051
= 5458 17
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 673 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
* 193 5
spec 373 11063 1095
spec 11062 17 11064
imp 681 89
all 11066
imp 11067 89
spec 11066 1 1095
imp 5465 681
* 438 1
+ 11071 5
= 11072 569
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 3188 11077
imp 11078 89
imp 11079 3197
all 11080
= 376 576
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 242 11086
imp 11087 89
= 576 244
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 242 11093
imp 11094 89
imp 11088 11095
all 11096
all 11097
spec 387 112 1095
spec 11098 17 11099
spec 11081 5 11100
spec 11070 1 11101
mp 383 11102 1095
mp 251 11069 11103
intro 11104
mp 11068 1095 11105
intro 11106
gen 11107
mp 11052 11065 11108
intro 11109
dne 11110
gen 11111
gen 11112
gen 11113
mp 394 11050 11114
intro 11115
mp 382 1095 5604
intro 11117
dne 11118
mp 242 1095 11119
mp 380 1095 1095
intro 11121
intro 11122
mp 382 1095 11123
intro 11124
dne 11125
spec 521 1 1095
= 1 5617
subst 11128 376 127 1095 5628
subst 1722 376 244 5629 11129
mp 245 11127 11130
intro 11131
mp 523 1095 11132
intro 11133
gen 11134
mp 379 11126 11135
intro 11136
dne 11137
mp 248 11120 11138
intro 11139
intro 11140
gen 11141
gen 11142
gen 11143
gen 11144
mp 388 11116 11145
intro 11146
= 362 168
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 360 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 372 11157
all 11158
= 7 168
imp 11160 89
all 11161
imp 11162 89
+ 10261 5
= 11164 0
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
ind 372
+ 58 0
= 11176 0
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 293 11181
imp 11182 89
spec 11172 0 1095
mp 293 1095 9445
* 193 0
+ 11186 0
= 11187 0
spec 11178 0 1095
* 6 0
+ 11190 0
= 11191 1
mul0 193
law 11193
add0 11186
law 11195
subst 11192 11186 0 11194 11196
mp 11188 11189 11197
intro 11198
mp 11180 11185 11199
intro 11200
mp 11183 11184 11201
intro 11202
mp 11174 11175 11203
+ 628 5
= 11205 356
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 8534 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
mp 366 1095 1095
intro 11216
intro 11217
mp 368 1095 11218
intro 11219
dne 11220
+ 5667 5
= 11222 618
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 8625 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
= 6 356
imp 11233 89
= 3430 618
imp 11235 89
all 11236
imp 11237 89
+ 628 168
= 11239 356
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11238 11244
imp 11245 89
spec 11230 6 1095
imp 9475 89
= 3435 5
imp 11249 89
all 11250
imp 11251 89
imp 11248 11252
imp 2422 11253
spec 210 6 1095
spec 11254 356 11255
mp 4787 11256 1095
mp 11234 11257 1095
mp 11238 1095 11258
+ 361 6
= 11260 168
spec 11241 1 1095
+ 625 168
= 11263 1
s 362
s 5651
= 11266 193
refl 11265
law 11268
subst 11267 362 17 1095 11269
addS 361 5
law 11271
subst 11264 11265 168 11270 11272
mp 11261 11262 11273
intro 11274
mp 11243 11259 11275
intro 11276
mp 11246 11247 11277
intro 11278
mp 11232 1095 11279
intro 11280
+ 628 0
= 11282 356
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 6413 11287
imp 11288 89
spec 11230 0 1095
spec 293 112 1095
mp 6413 1095 11291
* 356 193
+ 11293 0
= 11294 168
spec 11284 193 1095
+ 6094 0
= 11297 1
+ 361 356
= 5935 1
+ 64 1
+ 64 168
= 11301 11302
= 1 618
= 1 168
refl 6
law 11306
subst 11305 6 356 1095 11307
refl 356
law 11309
subst 11304 356 6 11308 11310
+ 58 6
refl 11312
law 11313
subst 11303 6 356 11311 11314
subst 11300 11260 168 11273 11315
mulS 356 1
law 11317
add0 11293
law 11319
subst 11298 11293 11299 11318 11320
subst 11298 11299 168 11316 11321
mp 11295 11296 11322
intro 11323
mp 11286 11292 11324
intro 11325
mp 11289 11290 11326
intro 11327
mp 11232 1095 11328
intro 11329
mp 11234 11281 11330
intro 11331
dne 11332
mp 11232 1095 11333
intro 11334
gen 11335
mp 365 11221 11336
intro 11337
dne 11338
intro 11339
mp 368 1095 5825
intro 11341
dne 11342
mp 360 11340 11343
mp 11215 1095 11344
intro 11345
gen 11346
mp 371 1095 11347
intro 11348
dne 11349
intro 11350
gen 11351
mp 11159 11204 11352
gen 11353
mp 374 11147 11354
intro 11355
= 8 356
imp 11357 89
all 11358
imp 11359 89
imp 11360 341
imp 302 11361
all 11362
imp 11363 345
imp 11364 89
imp 11365 89
imp 302 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 353 11371
all 11372
= 8 0
imp 11374 89
all 11375
imp 11376 89
imp 11377 341
imp 302 11378
all 11379
imp 11380 200
imp 11381 89
imp 11382 89
imp 302 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
ind 353
= 59 168
imp 11390 89
all 11391
imp 11392 89
imp 11377 11393
imp 302 11394
all 11395
imp 102 89
imp 11396 11397
imp 11398 89
imp 11399 89
imp 293 11400
imp 11401 89
spec 11386 193 1095
= 289 0
imp 11404 89
all 11405
imp 11406 89
spec 181 0 1095
imp 108 302
imp 298 11409
all 11410
spec 125 51 1095
spec 11411 1 11412
spec 11410 0 11413
mp 302 11414 1095
mp 11377 11415 1095
mp 11407 11408 11416
intro 11417
dne 11418
intro 11419
intro 11420
gen 11421
mp 11396 1095 11422
mp 102 11423 5440
intro 11424
mp 11399 11185 11425
intro 11426
mp 11402 11403 11427
intro 11428
mp 11388 11389 11429
= 8 618
imp 11431 89
all 11432
imp 11433 89
imp 11434 341
imp 302 11435
all 11436
imp 692 89
imp 11437 11438
imp 11439 89
imp 11440 89
imp 302 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
* 5 168
= 289 11447
imp 11448 89
all 11449
imp 11450 89
* 17 356
= 59 11452
imp 11453 89
all 11454
imp 11455 89
imp 11360 11456
imp 302 11457
all 11458
= 113 11447
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 11459 11464
imp 11465 89
imp 11466 89
imp 11451 11467
imp 11468 89
spec 11444 10724 1095
= 289 168
imp 11471 89
all 11472
imp 11473 89
spec 308 6 2096
mp 302 11475 1095
spec 293 5 1095
mp 11474 11476 11477
mp 11451 1095 11478
imp 11305 89
= 70 112
imp 11481 89
all 11482
imp 11483 89
= 70 148
imp 11485 89
all 11486
imp 11487 89
imp 11484 11488
spec 322 1 1095
spec 321 5 11490
spec 11489 168 11491
imp 421 473
imp 302 11493
spec 11494 1 1095
mp 302 11495 1095
spec 324 17 8748
spec 209 168 6191
mp 11360 11498 1095
mp 11480 11499 1095
mp 360 11497 11500
mp 337 11496 11501
mp 341 11492 11502
mp 11456 1095 11503
intro 11504
= 64 11447
spec 11454 5 1095
= 3030 11452
subst 1632 1 168 1095 1634
* 1 356
= 361 11510
spec 66 168 1095
spec 11511 5 11512
subst 11508 168 1 11509 11513
mp 11506 11507 11514
intro 11515
mp 11456 1095 11516
intro 11517
mp 11480 11505 11518
intro 11519
dne 11520
intro 11521
intro 11522
gen 11523
mp 11459 1095 11524
= 8 11447
imp 11526 89
all 11527
imp 11528 89
spec 4573 1 4574
spec 6354 10724 11530
mp 121 11531 1095
spec 332 1 1095
spec 331 6 11533
mp 11474 11534 11477
mp 11529 11532 11535
mp 11463 11525 11536
intro 11537
mp 11466 11479 11538
intro 11539
mp 11469 11470 11540
intro 11541
intro 11542
mp 121 1095 1095
intro 11544
intro 11545
mp 346 1095 11546
intro 11547
dne 11548
mp 121 11543 11549
intro 11550
mp 344 1095 1095
intro 11552
intro 11553
mp 346 1095 11554
intro 11555
dne 11556
mp 344 11551 11557
intro 11558
mp 347 1095 1095
intro 11560
intro 11561
mp 349 1095 11562
intro 11563
dne 11564
mp 347 11559 11565
intro 11566
mp 349 1095 4744
intro 11568
dne 11569
mp 302 11567 11570
intro 11571
mp 350 11572 1095
mp 11446 1095 11573
intro 11574
gen 11575
mp 352 1095 11576
intro 11577
dne 11578
intro 11579
gen 11580
mp 11373 11430 11581
gen 11582
mp 355 11356 11583
intro 11584
+ 6899 1
= 11586 69
imp 11587 89
all 11588
imp 11589 89
= 25 6899
imp 11591 89
all 11592
imp 11593 89
= 113 1431
imp 11595 89
all 11596
imp 11597 89
+ 1431 1
= 11599 5
imp 11600 89
all 11601
imp 11602 89
imp 11603 121
imp 11598 11604
spec 6355 6896 6356
spec 11605 59 11606
= 5 6896
spec 6194 6896 6195
= 1 6899
refl 6896
law 11611
subst 11610 6896 5 6922 11612
mp 11608 11609 11613
mp 11594 11607 11614
= 11599 148
imp 11616 89
all 11617
imp 11618 89
imp 302 11619
imp 8556 11620
= 147 7729
imp 11622 89
all 11623
imp 11624 89
imp 108 11625
imp 6405 11626
all 11627
= 1098 112
imp 11629 89
all 11630
imp 11631 89
* 252 17
+ 11633 1
= 11634 148
imp 11635 89
all 11636
imp 11637 89
imp 108 11638
imp 11632 11639
all 11640
all 11641
spec 157 5 1095
spec 11642 5 11643
spec 11628 51 11644
spec 11621 1 11645
mp 4779 11646 4781
mp 302 11647 1095
mp 11590 11615 11648
intro 11649
gen 11650
gen 11651
mp 333 11585 11652
intro 11653
+ 9478 1
= 11655 9476
imp 11656 89
all 11657
imp 11658 89
= 7598 18
imp 11660 89
all 11661
imp 11662 89
imp 11663 6352
all 11664
spec 166 5 1095
spec 11665 1 11666
spec 164 51 11667
= 169 9476
imp 11669 89
all 11670
imp 11671 89
= 11655 168
imp 11673 89
all 11674
imp 11675 89
+ 7881 1
= 11677 356
imp 11678 89
all 11679
imp 11680 89
= 11677 5
imp 11682 89
all 11683
imp 11684 89
imp 2422 11685
imp 11681 11686
+ 1243 1
= 11688 17
imp 11689 89
all 11690
imp 11691 89
= 11688 5
imp 11693 89
all 11694
imp 11695 89
imp 108 11696
imp 11692 11697
all 11698
spec 125 9476 1095
spec 11699 6 11700
spec 11687 9507 11701
= 9476 6
imp 9480 11685
spec 110 9476 1095
spec 11704 6 11705
subst 11305 6 7061 9496 11307
subst 9480 7061 6 11707 9477
mp 11703 11706 11708
mp 11676 11702 11709
= 7 9476
imp 11711 89
all 11712
imp 11713 89
= 722 168
imp 11715 89
all 11716
imp 11717 89
imp 186 2422
imp 11718 11719
spec 2435 193 2436
spec 11720 9507 11721
mp 173 11722 1095
= 193 9507
imp 9506 186
spec 110 193 1095
spec 11725 9507 11726
subst 9510 9507 289 9509 9521
subst 9506 289 9507 11728 9523
mp 11724 11727 11729
mp 11714 11723 11730
mp 11672 11710 11731
mp 11659 11668 11732
intro 11733
gen 11734
gen 11735
mp 326 11654 11736
intro 11737
= 1452 406
imp 11739 89
all 11740
imp 11741 89
* 112 64
= 11743 69
spec 11740 64 1095
* 127 7531
= 11746 1
* 311 5
* 7729 17
= 11749 3030
refl 11748
law 11751
subst 11750 311 17 1095 11752
= 1 11749
spec 8237 1 8238
spec 7764 5 11755
subst 11754 11748 11743 11756 11752
subst 11747 11748 69 11753 11757
mp 11744 11745 11758
intro 11759
mp 11742 1095 11760
intro 11761
gen 11762
mp 314 1095 11763
intro 11764
dne 11765
intro 11766
gen 11767
gen 11768
gen 11769
mp 323 11738 11770
intro 11771
+ 9040 1
= 11773 69
imp 11774 89
all 11775
imp 11776 89
= 289 9040
imp 11778 89
all 11779
imp 11780 89
= 11773 5
imp 11782 89
all 11783
imp 11784 89
imp 11785 302
imp 11781 11786
spec 11411 9040 11412
spec 11787 59 11788
= 51 9040
= 51 1
imp 11791 302
spec 110 51 1095
spec 11792 9040 11793
= 1 9040
refl 9040
law 11796
subst 11795 9040 51 9055 11797
mp 11790 11794 11798
mp 11781 11789 11799
= 11773 148
imp 11801 89
all 11802
imp 11803 89
imp 302 11804
imp 550 11805
= 6424 7729
imp 11807 89
all 11808
imp 11809 89
imp 108 11810
imp 417 11811
all 11812
spec 6439 5 6440
spec 11813 51 11814
spec 11806 1 11815
mp 298 11816 1095
mp 302 11817 1095
mp 11777 11800 11818
intro 11819
intro 11820
gen 11821
gen 11822
mp 310 11772 11823
intro 11824
imp 97 293
spec 175 0 1095
spec 11826 1 11827
mp 97 11828 8516
gen 11829
mp 294 11825 11830
intro 11831
= 51 225
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 223 11837
imp 11838 89
= 51 244
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 242 11844
imp 11845 89
s 8025
+ 11847 1
= 11848 258
imp 11849 89
all 11850
imp 11851 89
+ 263 8025
= 51 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11852 11858
imp 11859 89
imp 11846 11860
imp 236 11861
all 11862
all 11863
imp 11839 89
imp 11864 11865
imp 11866 89
imp 11867 89
imp 11839 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
spec 285 51 1095
s 9040
= 217 11875
imp 11876 89
all 11877
imp 11878 89
* 1 11875
+ 11880 51
= 51 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11879 11886
imp 11887 89
* 168 51
s 11889
= 7 11890
imp 11891 89
all 11892
imp 11893 89
* 1 11890
+ 11895 5
= 51 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11894 11901
imp 11902 89
s 7507
+ 11904 1
* 256 51
s 11906
= 11905 11907
imp 11908 89
all 11909
imp 11910 89
* 1 11907
+ 11912 7507
= 51 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11911 11918
imp 11919 89
imp 11903 11920
imp 236 11921
all 11922
all 11923
imp 11888 89
imp 11924 11925
imp 11926 89
imp 11927 89
imp 11888 11928
imp 11929 89
spec 11871 51 1095
+ 216 0
= 11932 11875
spec 11877 0 1095
= 11932 1
+ 51 51
= 1 11875
= 11875 1
= 1 11936
= 11936 1
+ 51 0
s 11941
= 11942 193
add0 51
law 11944
refl 11942
law 11946
subst 11943 11941 51 11945 11947
addS 51 0
law 11949
subst 11940 11942 216 11948 11950
refl 11936
law 11952
subst 11939 11936 216 11951 11953
= 11875 193
refl 11875
law 11956
subst 11955 9040 51 9055 11957
subst 11938 216 11936 11954 11958
subst 11937 11875 11936 11959 11957
+ 11936 0
add0 11936
law 11962
= 11932 2979
refl 11932
law 11965
subst 11964 216 11936 11954 11966
subst 11935 11961 11936 11963 11967
subst 11935 11936 11875 11960 11968
mp 11933 11934 11969
intro 11970
mp 11879 1095 11971
* 0 11875
+ 11973 51
= 51 11974
spec 11883 0 1095
= 1 11974
= 11974 1
+ 0 51
spec 3 51 1095
= 11974 9507
= 11973 1
* 0 11936
spec 49 11936 1095
= 11973 48
refl 11973
law 11986
subst 11985 11875 11936 11959 11987
subst 11982 11983 0 11984 11988
refl 11974
law 11990
subst 11981 11973 0 11989 11991
subst 11978 11979 51 11980 11992
subst 11977 11974 51 11993 11991
mp 11975 11976 11994
intro 11995
mp 11885 11972 11996
intro 11997
mp 11888 1095 11998
mp 11924 1095 4843
mp 11888 12000 11998
intro 12001
mp 11927 11999 12002
intro 12003
mp 11930 11931 12004
intro 12005
mp 11873 11874 12006
intro 12007
gen 12008
mp 288 11832 12009
intro 12010
spec 2435 1 2436
spec 8510 5 12012
spec 3723 1 3724
mp 108 12014 1095
mp 187 12015 1095
mp 186 12013 12016
mp 204 12017 1095
mp 4824 4825 12018
intro 12019
dne 12020
intro 12021
intro 12022
gen 12023
gen 12024
mp 215 12011 12025
intro 12026
mp 192 11039 1095
spec 905 1 1095
+ 618 5
= 12030 1
= 1 133
refl 135
law 12033
subst 12032 135 17 1095 12034
subst 6716 17 135 12035 6723
= 12030 128
+ 51 4580
+ 112 193
+ 127 6
= 1 12040
= 12040 1
+ 112 289
+ 127 7061
= 12044 1
+ 51 113
+ 51 2895
= 12047 289
spec 7273 1 7274
refl 12046
law 12050
subst 12048 113 4580 12049 12051
+ 127 289
+ 51 128
= 12053 12054
spec 7285 51 7286
spec 12055 1 12056
subst 12045 12046 12038 12052 12057
= 12040 128
refl 12039
law 12060
subst 12059 193 289 9523 12061
subst 12042 12043 12038 12058 12062
subst 12041 12039 12038 12063 12061
+ 7674 1
+ 1240 5
= 12066 1
+ 1240 1
= 12068 12054
spec 8915 112 8916
spec 12069 1 12070
subst 12067 12046 12038 12052 12071
= 12030 13
refl 722
law 12074
subst 12073 356 7674 7899 12075
subst 12031 12065 12038 12072 12076
subst 12031 12038 12039 12064 12077
subst 12037 193 5 10278 12078
subst 12031 135 17 12036 12079
mp 8505 12029 12080
intro 12081
mp 907 1095 12082
intro 12083
gen 12084
mp 196 12028 12085
intro 12086
dne 12087
mp 8508 1095 12088
intro 12089
= 112 113
= 1 7885
refl 9482
law 12093
subst 12092 9482 17 9895 12094
subst 12091 0 1 1635 12095
subst 2721 25 5 1095 12096
mp 37 1095 12097
intro 12098
dne 12099
mp 8508 1095 12100
intro 12101
mp 192 12090 12102
intro 12103
dne 12104
mp 8508 1095 12105
intro 12106
gen 12107
mp 107 1095 12108
intro 12109
dne 12110
intro 12111
intro 12112
gen 12113
gen 12114
mp 211 12027 12115
intro 12116
imp 186 89
= 8 168
imp 12119 89
all 12120
imp 12121 89
imp 12118 12122
all 12123
imp 206 12124
all 12125
imp 97 89
imp 12127 11377
all 12128
ind 206
mp 97 1095 8516
intro 12131
dne 12132
intro 12133
gen 12134
mp 12129 12130 12135
= 25 356
imp 12137 89
all 12138
imp 12139 89
spec 175 1 1095
spec 174 17 12141
imp 11438 421
spec 12143 1 1095
= 619 6
imp 12145 89
all 12146
imp 12147 89
imp 692 12148
spec 175 17 1095
spec 12149 1 12150
mp 121 12151 1095
subst 2432 193 5 10278 12152
mp 8508 1095 12153
intro 12154
mp 345 12144 12155
mp 337 12142 12156
subst 11434 193 5 10278 12157
mp 12140 1095 12158
intro 12159
gen 12160
mp 196 12028 12161
intro 12162
dne 12163
mp 12122 1095 12164
intro 12165
spec 97 6 1095
subst 11360 0 1 1635 12167
mp 12122 1095 12168
intro 12169
mp 192 12166 12170
intro 12171
dne 12172
intro 12173
gen 12174
intro 12175
gen 12176
mp 12126 12136 12177
mp 207 12117 12178
intro 12179
= 193 0
imp 12181 89
= 6 193
imp 12183 89
all 12184
imp 12185 89
imp 12182 12186
imp 198 12187
all 12188
imp 2982 89
= 0 193
imp 12191 89
all 12192
imp 12193 89
imp 12190 12194
ind 198
mp 2982 1095 1368
intro 12197
dne 12198
intro 12199
mp 12195 12196 12200
= 193 193
spec 12184 1 1095
refl 193
law 12204
mp 12202 12203 12205
intro 12206
intro 12207
intro 12208
gen 12209
mp 12189 12201 12210
mp 199 12180 12211
intro 12212
mp 186 12013 1095
spec 110 1 1095
spec 109 5 12215
subst 2086 5 1 1095 2094
mp 1632 12216 12217
mp 204 12214 12218
mp 4824 4825 12219
intro 12220
intro 12221
gen 12222
gen 12223
mp 190 12213 12224
intro 12225
nz 1
law 12227
+ 5 193
= 12229 2988
+ 1 6
= 12231 2979
= 6 0
imp 12232 12233
+ 1 168
= 12235 13
= 168 5
imp 12236 12237
all 12238
spec 46 193 1095
spec 12239 0 12240
spec 12234 5 12241
+ 17 6
= 12243 1
= 1 9482
refl 2988
law 12246
subst 12245 2988 5 9486 12247
subst 9459 5 2988 12248 1095
+ 17 7061
= 12250 1
+ 17 289
= 12252 9469
spec 7127 51 7128
spec 12253 1 12254
subst 12251 8364 9456 9467 12255
= 12243 25
refl 12229
law 12258
subst 12257 193 289 9523 12259
subst 12244 8363 9456 12256 12260
subst 12244 9456 7 9501 12261
subst 12244 7 2988 12249 12262
mp 12230 12242 12263
mp 12181 12228 12264
mp 89 1095 12265
intro 12266
gen 12267
mp 179 1095 12268
intro 12269
dne 12270
intro 12271
gen 12272
mp 182 12226 12273
intro 12274
spec 11716 1 1095
= 2871 193
= 1 135
refl 25
law 12279
subst 12278 25 5 1095 12280
subst 2086 5 25 12281 2094
= 2871 1
+ 51 42
s 25
= 1 2872
= 2872 1
+ 42 51
+ 5 112
+ 12289 51
= 12290 1
+ 1 9460
spec 8365 17 8367
+ 1 9478
+ 5 7881
= 12295 8
refl 12294
law 12297
subst 12296 9478 9460 9890 12298
+ 12289 1
= 12300 7125
spec 22 17 6845
spec 12301 51 12302
subst 12291 12294 12292 12299 12303
subst 12291 12292 12284 12293 12304
s 42
= 1 12290
+ 42 0
s 12308
+ 12289 0
s 12310
= 12311 193
add0 42
law 12313
refl 12309
law 12315
subst 12312 12308 42 12314 12316
addS 42 0
law 12318
subst 12291 12309 12306 12317 12319
refl 12288
law 12321
subst 12307 12288 12306 12320 12322
= 2872 193
spec 4581 1 4582
refl 12285
law 12326
subst 12324 25 42 12325 12327
subst 12287 12306 12288 12323 12328
subst 12287 12288 12284 12305 12329
subst 12286 12285 12284 12330 12327
+ 7674 5
= 12332 1
+ 51 135
= 12334 289
refl 9469
law 12336
subst 12335 25 42 12325 12337
= 12065 12046
spec 8915 17 8916
spec 12339 1 12340
subst 12333 9469 12284 12338 12341
= 2871 13
refl 169
law 12344
subst 12343 168 9460 9905 12345
subst 12283 9468 12284 12342 12346
subst 12283 12284 12285 12331 12347
subst 12277 25 5 12282 12348
mp 170 12276 12349
intro 12350
mp 11718 1095 12351
intro 12352
gen 12353
mp 107 1095 12354
intro 12355
dne 12356
intro 12357
gen 12358
gen 12359
mp 176 12275 12360
intro 12361
spec 130 1 1095
+ 113 5
= 12364 18
= 7598 113
= 2895 112
imp 12366 12367
= 4280 8
= 4279 5
imp 12369 12370
all 12371
spec 40 113 1095
spec 12372 17 12373
spec 12368 5 12374
+ 2895 17
= 12376 1
+ 1 12289
+ 133 5
= 1 12379
= 12379 1
+ 17 127
+ 12382 5
= 12383 1
+ 5 4580
spec 32 112 7143
+ 17 2895
= 12387 25
refl 7125
law 12389
subst 12388 113 4580 12049 12390
+ 12382 1
+ 17 128
= 12392 12393
spec 6802 112 6803
spec 12394 1 12395
subst 12384 7125 12385 12391 12396
subst 12384 12385 12378 12386 12397
= 12379 13
spec 7273 5 7274
refl 159
law 12401
subst 12399 135 12289 12400 12402
subst 12381 12300 12378 12398 12403
subst 12380 159 12378 12404 12402
+ 4580 5
+ 5 127
+ 12407 17
= 12408 1
+ 1 135
+ 5 133
= 12411 8
refl 12410
law 12413
subst 12412 135 12289 12400 12414
+ 12407 1
= 12416 7294
spec 22 112 6845
spec 12417 5 12418
subst 12409 12410 12378 12415 12419
= 12376 42
refl 12364
law 12422
subst 12421 113 4580 12049 12423
subst 12377 12406 12378 12420 12424
subst 12377 12378 159 12405 12425
subst 12377 159 18 1095 12426
mp 12365 12375 12427
mp 114 12363 12428
intro 12429
mp 132 1095 12430
intro 12431
gen 12432
mp 162 1095 12433
intro 12434
dne 12435
intro 12436
gen 12437
gen 12438
gen 12439
mp 167 12362 12440
intro 12441
* 252 112
+ 12443 1
= 12444 146
imp 12445 89
all 12446
imp 12447 89
* 569 127
+ 12449 1
= 12450 12443
imp 12451 89
all 12452
imp 12453 89
+ 7507 1452
+ 12443 12455
= 12456 146
spec 12452 12455 1095
+ 3238 64
+ 12449 12459
= 12460 1041
= 1 6685
refl 532
law 12463
subst 12462 532 127 1095 12464
subst 5619 127 532 12465 5621
* 6685 5
+ 3238 12467
+ 12449 12468
* 6685 1
= 12469 12470
= 1 2895
refl 113
law 12473
subst 12472 113 17 1095 12474
subst 6716 17 113 12475 6723
= 12469 1
+ 7507 854
+ 2072 12478
+ 64 12479
* 532 113
* 6685 2895
= 1 12482
= 12482 1
+ 5 252
* 12485 4580
+ 17 569
* 12487 12407
= 12488 1
+ 64 7507
+ 2072 854
+ 12490 12491
+ 7531 3238
+ 920 3121
+ 12493 12494
= 12495 1
+ 7507 12491
+ 64 12497
+ 3238 12494
+ 7531 12499
= 12500 7549
+ 3238 6772
+ 920 8900
= 12502 12503
spec 9949 2072 9950
spec 12504 854 12505
refl 12498
law 12507
subst 12501 12497 12479 12506 12508
+ 12493 1
+ 7531 8900
= 12510 12511
spec 7665 7507 7666
spec 12512 12491 12513
subst 12496 12498 12480 12509 12514
* 5 4580
* 252 4580
+ 12516 12517
* 17 12407
* 569 12407
+ 12519 12520
= 12521 1
+ 12490 12517
+ 12493 12520
= 12524 12510
= 12520 1
+ 1453 12443
+ 7353 12449
= 12528 1
+ 2072 12443
+ 920 12449
= 12531 6772
spec 7360 112 7361
refl 12530
law 12534
subst 12532 12443 854 12533 12535
+ 1 12449
= 12528 12537
refl 12527
law 12539
subst 12538 1453 2072 7362 12540
subst 12529 12530 12491 12536 12541
* 569 8
+ 7353 7359
= 12543 12544
* 576 8
* 576 5
+ 12547 10093
= 12546 12548
all 12549
spec 74 252 1095
spec 12550 1 12551
spec 12545 112 12552
subst 12526 12527 12491 12542 12553
refl 12523
law 12555
subst 12525 12517 12491 12554 12556
+ 1 12520
= 12521 12558
= 12519 1
+ 59 7507
+ 69 3238
= 12562 9769
refl 12561
law 12564
subst 12563 59 64 8960 12565
spec 6913 1 6914
spec 72 112 12567
subst 12560 12561 12490 12566 12568
refl 12518
law 12570
subst 12559 12516 12490 12569 12571
subst 12522 12523 12492 12557 12572
* 12487 1
+ 70 7359
= 12574 12575
* 135 1
+ 311 59
= 12577 12578
all 12579
spec 80 5 1095
spec 12580 252 12581
spec 12576 4580 12582
subst 12489 12518 12492 12573 12583
subst 12489 12492 12480 12515 12584
* 12485 113
* 12487 2895
= 12587 12574
refl 12586
law 12589
subst 12588 113 4580 12049 12590
* 1 2895
= 12482 12592
spec 7006 5 7007
refl 12481
law 12595
subst 12593 532 12485 12594 12596
subst 12484 12586 12486 12591 12597
subst 12484 12486 12480 12585 12598
subst 12483 12481 12480 12599 12596
+ 2072 7507
+ 64 12601
+ 854 12602
+ 920 3238
+ 7531 12604
+ 3121 12605
= 12606 1
+ 854 12601
+ 64 12608
+ 3121 12604
+ 7531 12610
= 12611 7549
= 12610 1
+ 854 7507
+ 2072 12614
+ 3121 3238
+ 920 12616
= 12617 6772
+ 3121 1
+ 1 3121
= 12619 12620
spec 15 854 1095
spec 12621 7507 12622
refl 12615
law 12624
subst 12618 12614 12478 12623 12625
+ 3121 6772
+ 920 12619
= 12627 12628
+ 3155 8
+ 3155 1
+ 5 12631
= 12630 12632
all 12633
spec 34 854 1095
spec 12634 2072 12635
spec 12629 7507 12636
subst 12613 12615 12479 12626 12637
refl 12609
law 12639
subst 12612 12608 12479 12638 12640
+ 3121 7549
+ 7531 12619
= 12642 12643
spec 12634 64 12635
spec 12644 12601 12645
subst 12607 12609 12480 12641 12646
+ 7507 1456
+ 854 12648
+ 3121 12468
= 12650 12619
= 12468 1
+ 64 2072
+ 7507 12653
+ 7531 920
+ 3238 12655
= 12656 1
+ 7507 2072
+ 64 12658
+ 3238 920
+ 7531 12660
= 12661 7549
spec 9770 2072 9771
refl 12659
law 12664
subst 12662 12658 12601 12663 12665
+ 3238 7549
= 12667 12511
spec 9949 64 9950
spec 12668 2072 12669
subst 12657 12659 12602 12666 12670
= 12468 8900
= 12467 1
* 12485 1
* 12487 5
= 12675 1
+ 59 1453
+ 69 7353
= 12678 1
+ 64 1453
+ 7531 7353
= 12681 7549
refl 12680
law 12683
subst 12682 1453 2072 7362 12684
= 12678 7366
refl 12677
law 12687
subst 12686 59 64 8960 12688
subst 12679 12680 12653 12685 12689
spec 12576 1 12582
subst 12676 12677 12653 12690 12691
= 12467 64
refl 1456
law 12694
subst 12693 532 12485 12594 12695
subst 12673 12674 12653 12692 12696
refl 12648
law 12698
subst 12672 1456 12653 12697 12699
subst 12652 12654 12602 12671 12700
refl 12649
law 12702
subst 12651 12648 12602 12701 12703
+ 1 12468
= 12469 12705
+ 12443 12648
refl 12707
law 12708
subst 12706 12443 854 12533 12709
subst 12477 12649 12603 12704 12710
subst 12477 12603 12480 12647 12711
subst 12477 12480 12481 12600 12712
subst 12471 113 17 12476 12713
subst 12461 532 127 12466 12714
mp 12457 12458 12715
intro 12716
mp 12454 1095 12717
intro 12718
gen 12719
mp 116 1095 12720
intro 12721
dne 12722
mp 12448 1095 12723
intro 12724
gen 12725
mp 131 1095 12726
intro 12727
dne 12728
intro 12729
intro 12730
gen 12731
gen 12732
gen 12733
gen 12734
mp 158 12442 12735
intro 12736
+ 2838 1
= 12738 133
imp 12739 89
all 12740
imp 12741 89
+ 2857 1
= 12743 2838
imp 12744 89
all 12745
imp 12746 89
+ 2838 8
= 12748 133
spec 12745 8 1095
+ 2857 18
= 12751 4580
+ 6685 1
= 12751 12753
= 12751 1
+ 112 252
+ 5 12756
+ 1 12757
+ 532 113
+ 6685 2895
= 1 12760
= 12760 1
+ 12485 4580
+ 12487 12407
= 12764 1
+ 1 12756
+ 5 12766
spec 32 12756 7143
+ 252 4580
+ 5 12769
+ 569 12407
+ 17 12771
= 12772 25
= 12771 1
+ 1 2838
+ 5 2857
= 12776 8
spec 7006 112 7007
refl 12775
law 12779
subst 12777 2838 12756 12778 12780
+ 569 8
+ 5 1314
= 12782 12783
+ 576 8
+ 5 1684
= 12785 12786
all 12787
spec 34 252 1095
spec 12788 1 12789
spec 12784 112 12790
subst 12774 12775 12766 12781 12791
refl 12770
law 12793
subst 12773 12769 12766 12792 12794
+ 12487 1
+ 17 1314
= 12796 12797
spec 6802 252 6803
spec 12798 4580 12799
subst 12765 12770 12767 12795 12800
subst 12765 12767 12758 12768 12801
+ 12485 113
+ 12487 2895
= 12804 12796
refl 12803
law 12806
subst 12805 113 4580 12049 12807
+ 1 2895
= 12760 12809
refl 12759
law 12811
subst 12810 532 12485 12594 12812
subst 12762 12803 12763 12808 12813
subst 12762 12763 12758 12802 12814
subst 12761 12759 12758 12815 12812
+ 12756 13
+ 127 569
+ 12818 6854
= 12819 1
+ 1 12485
+ 112 12821
+ 5 12487
+ 127 12823
= 12824 1
+ 112 12485
+ 1 12826
+ 127 12487
+ 5 12828
= 12829 8
+ 127 25
= 12831 12393
spec 7285 5 7286
spec 12832 252 12833
refl 12827
law 12835
subst 12830 12826 12757 12834 12836
spec 7295 12485 7296
subst 12825 12827 12758 12837 12838
+ 252 13
+ 112 12840
+ 569 6854
+ 127 12842
= 12843 128
= 12842 1
+ 1 532
+ 5 6685
= 12847 8
refl 12846
law 12849
subst 12848 532 12485 12594 12850
spec 12784 5 12790
subst 12845 12846 12821 12851 12852
refl 12841
law 12854
subst 12844 12840 12821 12853 12855
+ 12818 1
+ 127 1314
= 12857 12858
+ 532 1
= 12860 7282
all 12861
spec 23 112 1095
spec 12862 252 12863
spec 12859 13 12864
subst 12820 12841 12822 12856 12865
subst 12820 12822 12758 12839 12866
+ 12756 8
+ 12818 18
= 12869 12857
refl 12868
law 12871
subst 12870 8 13 7085 12872
+ 1 18
= 12751 12874
refl 12748
law 12876
subst 12875 2838 12756 12778 12877
subst 12755 12868 12817 12873 12878
subst 12755 12817 12758 12867 12879
subst 12755 12758 12759 12816 12880
subst 12754 113 17 12476 12881
subst 12752 532 127 12466 12882
mp 12749 12750 12883
intro 12884
mp 12747 1095 12885
intro 12886
gen 12887
mp 116 1095 12888
intro 12889
dne 12890
mp 12742 1095 12891
intro 12892
gen 12893
mp 131 1095 12894
intro 12895
dne 12896
intro 12897
intro 12898
gen 12899
gen 12900
gen 12901
gen 12902
mp 145 12737 12903
intro 12904
= 7293 17
spec 11630 8 1095
+ 252 18
= 12908 1
= 12908 13
= 1 4279
subst 12911 2895 112 1095 4401
refl 112
law 12913
subst 8703 112 2895 12912 12914
+ 1 12407
+ 4279 5
= 1 12917
= 12917 1
+ 4577 5
= 12920 1
+ 5 5653
spec 32 127 7143
+ 17 532
= 12924 25
spec 1245 1 1246
refl 7294
law 12927
subst 12925 128 5653 12926 12928
+ 4577 1
+ 17 1098
= 12930 12931
spec 6802 127 6803
spec 12932 1 12933
subst 12921 7294 12922 12929 12934
subst 12921 12922 12916 12923 12935
= 12917 13
spec 1245 5 1246
refl 7598
law 12939
subst 12937 2895 12407 12938 12940
subst 12919 12416 12916 12936 12941
subst 12918 7598 12916 12942 12940
+ 127 13
+ 252 6854
= 12945 1
+ 5 4279
= 12947 8
refl 12809
law 12949
subst 12948 2895 12407 12938 12950
all 12784
spec 34 127 1095
spec 12952 1 12953
spec 7284 5 12954
subst 12946 12809 12916 12951 12955
= 12908 1098
refl 7293
law 12958
subst 12957 8 13 7085 12959
subst 12909 12944 12916 12956 12960
subst 12909 12916 7598 12943 12961
subst 12910 2895 112 12915 12962
subst 12909 113 17 12476 12963
mp 12906 12907 12964
intro 12965
mp 11632 1095 12966
intro 12967
gen 12968
mp 116 1095 12969
intro 12970
dne 12971
mp 6352 1095 12972
intro 12973
gen 12974
mp 116 1095 12975
intro 12976
dne 12977
intro 12978
intro 12979
gen 12980
gen 12981
gen 12982
mp 126 12905 12983
intro 12984
spec 106 0 1095
= 9482 1
subst 12987 5 1 1095 9486
mp 2989 12986 12988
intro 12989
intro 12990
gen 12991
gen 12992
mp 111 12985 12993
intro 12994
= 9507 193
spec 100 51 1095
= 1 6
subst 12998 193 289 9523 12205
subst 9511 289 193 12999 9509
mp 12996 12997 13000
intro 13001
gen 13002
mp 103 12995 13003
intro 13004
spec 95 1 1095
spec 3 1 1095
mp 3 13006 13007
intro 13008
gen 13009
mp 98 13005 13010
intro 13011
= 2979 1
spec 90 0 1095
mp 13013 13014 2995
intro 13015
gen 13016
mp 93 13012 13017
intro 13018
* 69 193
* 5 193
* 17 13021
= 13020 13022
imp 84 13023
all 13024
* 59 0
* 1 0
* 5 13027
= 13026 13028
ind 84
* 69 0
= 13031 1
* 5 0
* 17 0
= 13034 70
= 1 13033
mul0 1
law 13037
refl 13027
law 13039
subst 13036 13027 0 13038 13040
refl 13033
law 13042
subst 13035 0 13027 13041 13043
= 1 13034
mul0 5
law 13046
subst 13045 13033 0 13047 13043
subst 1358 13033 13028 13044 13048
mul0 59
law 13050
subst 13032 0 13028 13049 13051
mp 13029 13030 13052
* 406 6
= 13054 1
+ 82 69
* 406 5
+ 13057 406
= 13058 1
+ 83 69
+ 10200 406
= 13061 1
+ 59 5
* 17 13063
+ 69 17
* 112 13065
= 13066 311
* 17 6
= 1 13068
mulS 5 1
law 13070
refl 13021
law 13072
subst 13069 13021 13063 13071 13073
refl 13064
law 13075
subst 13067 13063 13021 13074 13076
= 1 13066
+ 69 1
* 112 13079
+ 10200 311
= 13080 13081
spec 7732 59 7733
spec 13082 5 13083
subst 13078 13064 13060 13084 13076
subst 13062 13064 13022 13077 13085
= 13058 9265
refl 13056
law 13088
subst 13087 82 83 1095 13089
subst 13059 13060 13022 13086 13090
mulS 69 1
law 13092
subst 13055 13056 13022 13091 13093
intro 13094
gen 13095
mp 13025 13053 13096
gen 13097
gen 13098
mp 87 13019 13099
intro 13100
+ 112 17
* 13102 5
= 13103 1
* 1 18
* 5 13102
= 13106 1
+ 3030 64
+ 7507 7531
= 13109 1
+ 70 64
+ 148 7531
+ 148 1
= 13112 13113
spec 66 1 1095
spec 65 5 13115
refl 13111
law 13117
subst 13114 64 59 13116 13118
+ 1 7531
= 13109 13120
spec 65 17 13115
refl 13108
law 13123
subst 13121 3030 70 13122 13124
subst 13110 13111 77 13119 13125
* 5 113
+ 7507 59
= 13127 13128
spec 73 17 6950
spec 13129 5 13130
subst 13107 13108 77 13126 13131
* 13102 1
* 1 13102
= 13133 13134
spec 66 18 1095
spec 13135 1 13136
subst 13104 13105 77 13132 13137
gen 13138
gen 13139
gen 13140
mp 81 13101 13141
intro 13142
* 17 12229
* 17 193
+ 69 13145
= 13144 13146
imp 72 13147
all 13148
* 5 2979
+ 59 13033
= 13150 13151
ind 72
* 17 2988
= 13154 1
= 69 1
+ 59 0
+ 69 0
= 13158 13079
refl 13157
law 13160
subst 13159 0 13033 13048 13161
= 1 13158
add0 59
law 13164
subst 13163 13157 59 13165 13161
subst 13156 13157 13151 13162 13166
= 13154 70
refl 13150
law 13169
subst 13168 2979 1 2995 13170
subst 13155 59 13151 13167 13171
mp 13152 13153 13172
* 112 12243
= 13174 1
* 17 9
s 18
* 112 13177
= 13178 1
+ 68 17
* 112 18
+ 13181 112
= 13182 1
+ 71 17
+ 406 148
+ 13185 112
= 13186 1
+ 70 17
+ 69 13188
+ 148 112
+ 406 13190
+ 406 1
= 13191 13192
* 112 6
= 1 13194
mulS 17 1
law 13196
refl 13145
law 13198
subst 13195 13145 13188 13197 13199
refl 13189
law 13201
subst 13193 13188 13145 13200 13202
+ 13185 1
+ 406 13113
= 13204 13205
+ 7502 5
+ 13207 1
+ 7502 8
= 13208 13209
all 13210
spec 23 69 1095
spec 13211 70 13212
spec 13206 17 13213
subst 13187 13189 13146 13203 13214
= 13182 4580
refl 13180
law 13217
subst 13216 68 71 1095 13218
subst 13183 13184 13146 13215 13219
mulS 17 8
law 13221
subst 13179 13180 13146 13220 13222
= 13174 311
addS 5 1
law 13225
refl 13144
law 13227
subst 13224 12229 9 13226 13228
subst 13175 13176 13146 13223 13229
intro 13230
gen 13231
mp 13149 13173 13232
gen 13233
gen 13234
mp 75 13143 13235
intro 13236
= 13021 11063
imp 65 13238
all 13239
= 13027 48
ind 65
= 13033 1
* 0 5
= 1 13244
spec 49 1 1095
refl 48
law 13247
subst 13245 48 0 13246 13248
subst 13243 0 48 13249 13038
mp 13241 13242 13250
= 13068 1
= 13065 1
+ 64 5
* 6 17
= 1 13255
spec 62 1 1095
spec 61 5 13257
refl 11063
law 13259
subst 13256 11063 13254 13258 13260
= 13065 42
refl 13063
law 13263
subst 13262 59 64 1095 13264
subst 13253 13254 11063 13261 13265
subst 13252 13063 11063 13266 13071
intro 13267
gen 13268
mp 13240 13251 13269
gen 13270
mp 67 13237 13271
intro 13272
* 6 193
+ 13021 193
= 13274 13275
imp 61 13276
all 13277
+ 13027 0
= 11186 13279
ind 61
= 11190 1
+ 13033 0
= 1 13283
add0 13027
law 13285
refl 13279
law 13287
subst 13284 13279 13027 13286 13288
subst 1358 13027 13279 13289 13041
subst 13282 0 13279 13290 11194
mp 13280 13281 13291
* 168 6
= 13293 1
+ 9734 168
= 13295 1
+ 60 6
+ 69 5
+ 13298 168
= 13299 1
+ 60 5
s 13301
+ 13298 17
s 13303
= 13304 1
+ 13063 1
s 13306
+ 13065 5
s 13308
= 13309 1
+ 13063 193
+ 13065 6
= 13312 12231
refl 13311
law 13314
subst 13313 13063 13021 13074 13315
= 1 13312
addS 13063 1
law 13318
subst 13317 13311 13307 13319 13315
subst 13310 13311 13275 13316 13320
= 13304 193
+ 13298 1
+ 13079 5
= 13323 13324
+ 502 1
+ 13192 5
= 13326 13327
all 13328
spec 29 59 1095
spec 13329 1 13330
spec 13325 5 13331
refl 13302
law 13333
subst 13322 13301 13306 13332 13334
subst 13305 13307 13275 13321 13335
addS 60 5
law 13337
subst 13300 13302 13275 13336 13338
= 13295 12235
subst 13340 58 60 1095 11314
subst 13296 13297 13275 13339 13341
mulS 6 1
law 13343
subst 13294 11312 13275 13342 13344
intro 13345
gen 13346
mp 13278 13292 13347
gen 13348
mp 63 13273 13349
intro 13350
* 51 193
= 13352 193
imp 56 13353
all 13354
* 51 0
= 13356 0
ind 56
mul0 51
law 13359
mp 13357 13358 13360
* 51 6
= 13362 1
+ 55 51
+ 218 51
= 13365 1
+ 55 0
s 13367
+ 218 0
s 13369
= 13370 1
s 55
= 219 193
refl 13372
law 13374
subst 13373 55 1 1095 13375
= 13370 193
add0 55
law 13378
refl 13368
law 13380
subst 13377 13367 55 13379 13381
subst 13371 13372 193 13376 13382
addS 55 0
law 13384
subst 13366 13368 193 13383 13385
mulS 51 1
law 13387
subst 13363 13364 193 13386 13388
intro 13389
gen 13390
mp 13355 13361 13391
mp 57 13351 13392
intro 13393
= 6896 1
+ 13027 1
+ 13033 5
= 13397 1
= 13397 13
refl 13396
law 13400
subst 13399 13027 0 13038 13401
subst 13398 2 1 13007 13402
mulS 1 0
law 13404
subst 13395 13396 1 13403 13405
gen 13406
mp 54 13394 13407
intro 13408
* 0 193
= 13410 0
imp 49 13411
all 13412
* 0 0
= 13414 0
ind 49
mul0 0
law 13417
mp 13415 13416 13418
* 0 6
= 13420 1
+ 48 0
+ 13244 0
= 13423 1
add0 48
law 13425
subst 13424 48 0 1095 13426
mulS 0 1
law 13428
subst 13421 13422 0 13427 13429
intro 13430
gen 13431
mp 13413 13419 13432
mp 50 13409 13433
intro 13434
= 113 25
imp 13436 5650
= 128 8
= 127 5
imp 13438 13439
all 13440
spec 40 17 1095
spec 13441 5 13442
spec 13437 1 13443
= 135 1
= 12289 1
spec 14 5 9508
subst 13446 13 8 13447 1095
subst 13445 42 8 13448 12325
mp 36 13444 13449
intro 13450
gen 13451
gen 13452
gen 13453
mp 47 13435 13454
intro 13455
+ 17 193
= 13457 12229
imp 13458 37
imp 38 13459
all 13460
= 2988 2979
imp 13462 104
ind 38
subst 12987 2979 1 2995 1095
subst 3720 2988 1 13465 12248
intro 13466
mp 13463 13464 13467
= 12285 9
inj 25 8
law 13470
+ 112 6
= 13472 1
subst 13473 12229 9 13226 1095
= 1 13472
addS 17 1
law 13476
refl 13457
law 13478
subst 13475 13457 12285 13477 13479
subst 12287 13457 9 13474 13480
mp 13469 13471 13481
mp 36 1095 13482
intro 13483
intro 13484
gen 13485
mp 13461 13468 13486
gen 13487
gen 13488
mp 41 13456 13489
intro 13490
+ 112 18
= 13492 1
+ 13102 5
= 13494 1
+ 6854 1
+ 1140 1
= 13497 7576
spec 6802 17 6803
spec 13498 1 13499
= 13494 13
spec 4581 5 4582
refl 19
law 13503
subst 13501 18 6854 13502 13504
subst 13495 13496 31 13500 13505
= 1 13494
+ 13102 1
= 13508 7575
spec 7600 5 7601
spec 13509 1 13510
subst 13507 19 20 13511 13504
subst 13493 19 31 13506 13512
gen 13513
gen 13514
gen 13515
mp 35 13491 13516
intro 13517
+ 17 13
+ 135 17
= 1 13520
spec 7600 1 7601
spec 6801 5 13522
refl 26
law 13524
subst 13521 26 13519 13523 13525
= 13492 113
refl 20
law 13528
subst 13527 8 13 7085 13529
subst 13493 13519 26 13526 13530
subst 13495 20 26 13531 13511
gen 13532
gen 13533
gen 13534
mp 30 13518 13535
intro 13536
+ 18 193
+ 17 12229
= 13538 13539
imp 21 13540
all 13541
+ 8 0
+ 5 2979
= 13543 13544
ind 21
+ 18 0
= 13547 1
= 18 25
= 1 2988
refl 2979
law 13551
subst 13550 2979 1 2995 13552
refl 8
law 13554
subst 13549 1 2979 13553 13555
add0 8
law 13557
subst 13548 8 13544 13556 13558
mp 13545 13546 13559
+ 13102 6
= 13561 1
s 19
s 13494
= 13564 1
s 20
s 13492
= 13567 1
+ 17 9
+ 112 13177
= 13570 113
= 1 12243
subst 13572 12229 9 13226 12259
refl 13569
law 13574
subst 13571 9 12229 13573 13575
= 1 13570
addS 17 8
law 13578
subst 13577 13569 13566 13579 13575
subst 13568 13569 13539 13576 13580
= 13564 193
refl 13563
law 13583
subst 13582 19 20 1095 13584
subst 13565 13566 13539 13581 13585
addS 18 1
law 13587
subst 13562 13563 13539 13586 13588
intro 13589
gen 13590
mp 13542 13560 13591
gen 13592
gen 13593
mp 24 13537 13594
intro 13595
= 12229 9451
imp 14 13597
all 13598
= 2979 2
ind 14
+ 0 5
= 1 13602
refl 2
law 13604
subst 13603 2 1 13007 13605
subst 2989 1 2 13606 2995
mp 13600 13601 13607
= 13177 1
s 13
= 1 9454
spec 11 1 1095
spec 10 5 13612
subst 13611 9451 13610 13613 9525
= 13177 193
refl 9
law 13616
subst 13615 8 13 1095 13617
subst 13609 13610 9451 13614 13618
subst 12244 9 9451 13619 13226
intro 13620
gen 13621
mp 13599 13608 13622
gen 13623
mp 16 13596 13624
intro 13625
+ 6 193
s 12229
= 13627 13628
imp 10 13629
all 13630
+ 193 0
= 13632 9512
ind 10
+ 6 0
= 13635 1
subst 12183 1 2979 13553 12205
add0 193
law 13638
subst 13636 193 9512 13637 13639
mp 13633 13634 13640
+ 168 6
= 13642 1
s 7
s 9457
= 13645 1
s 9
s 13177
= 13648 193
refl 13647
law 13650
subst 13649 9 12229 13573 13651
= 13645 193
refl 13644
law 13654
subst 13653 7 9 1095 13655
subst 13646 13647 13628 13652 13656
addS 6 1
law 13658
subst 13643 13644 13628 13657 13659
intro 13660
gen 13661
mp 13631 13641 13662
gen 13663
mp 12 13626 13664
intro 13665
+ 0 193
= 13667 193
imp 3 13668
all 13669
+ 0 0
= 13671 0
ind 3
add0 0
law 13674
mp 13672 13673 13675
+ 0 6
= 13677 1
s 2
s 13602
= 13680 193
refl 13679
law 13682
subst 13681 2 1 1095 13683
addS 0 1
law 13685
subst 13678 13679 193 13684 13686
intro 13687
gen 13688
mp 13670 13676 13689
mp 4 13666 13690"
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
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 8 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (((n1 = 0) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = ((n1 + n0) * n3)) → False)) → False) → ((n0 + n4) = ((n1 + n0) * n3))) → ((((∀ n5 : Nat, (((((n1 + n0) * n3) + n5) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (n4 = 0))))) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (((n1 = 0) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((∃ n5 : Nat, ((n0 + n5) = ((n1 + n0) * n3))) → ((n0 + n4) = ((n1 + n0) * n3))) ∧ ((∃ n5 : Nat, ((((n1 + n0) * n3) + n5) = n0)) → (n4 = 0))) → (n4 = 0))))) → False)))))) :=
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
