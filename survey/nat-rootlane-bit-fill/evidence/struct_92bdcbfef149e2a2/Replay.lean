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
v n7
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
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
v n5
s 74
* 75 5
s 76
= 73 77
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
imp 71 91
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
s 39
+ 103 3
= 104 5
imp 105 9
all 106
imp 107 9
imp 102 108
all 109
= 104 77
imp 111 9
all 112
imp 113 9
+ 82 39
= 13 115
imp 116 9
all 117
imp 118 9
imp 119 9
imp 114 120
imp 121 9
imp 122 9
imp 71 123
imp 124 9
imp 125 9
imp 22 126
imp 127 9
imp 128 9
all 129
imp 130 9
imp 131 9
all 132
imp 133 9
v n8
+ 135 25
= 24 136
imp 137 9
all 138
imp 139 9
imp 140 68
all 141
all 142
v n6
+ 144 74
s 145
* 146 5
s 147
= 73 148
imp 149 9
all 150
imp 151 9
* 3 148
+ 153 32
= 13 154
imp 155 9
all 156
imp 157 9
imp 158 9
imp 152 159
imp 160 9
imp 161 9
imp 143 162
imp 163 9
imp 164 9
imp 22 165
imp 166 9
imp 167 9
all 168
imp 169 9
imp 170 9
all 171
imp 172 9
* 74 13
s 174
+ 175 3
= 176 5
imp 177 9
all 178
imp 179 9
imp 173 180
imp 134 181
all 182
all 183
imp 110 184
all 185
all 186
all 187"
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
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 232 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
* 5 780
s 1057
+ 1058 1
= 1059 258
imp 1060 89
all 1061
imp 1062 89
+ 263 1057
= 127 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 251 1071
imp 740 1072
all 1073
all 1074
imp 1075 834
imp 1076 89
imp 1077 89
imp 232 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
+ 747 569
= 169 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 1072
all 1092
all 1093
* 252 112
s 1095
+ 1096 1
+ 569 127
s 1098
* 1099 5
s 1100
= 1097 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 1095
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
imp 1094 1115
imp 1116 89
imp 1117 89
imp 232 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1086 1126
all 1127
all 1128
imp 845 1129
all 1130
all 1131
all 1132
= 619 112
imp 1134 89
all 1135
imp 1136 89
s 146
+ 1138 1
= 1139 148
imp 1140 89
all 1141
imp 1142 89
imp 108 1143
imp 298 1144
imp 1137 1145
all 1146
all 1147
all 1148
all 1149
imp 845 302
all 1151
all 1152
imp 302 1153
all 1154
= 169 780
imp 1156 89
all 1157
imp 1158 89
* 5 216
s 1160
+ 1161 1
= 1162 258
imp 1163 89
all 1164
imp 1165 89
+ 263 1160
= 127 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
imp 251 1174
imp 1159 1175
all 1176
all 1177
s 576
* 1179 5
s 1180
= 722 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 112
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
imp 1194 89
imp 1178 1195
imp 1196 89
imp 1197 89
imp 232 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 740 1175
all 1209
all 1210
imp 1211 834
imp 1212 89
imp 1213 89
imp 232 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
hyp
spec 892 216 1226
spec 1225 112 1227
* 569 112
s 1229
+ 1230 1
= 1231 17
imp 1232 89
all 1233
imp 1234 89
* 576 127
s 1236
+ 1237 1
= 1238 5
imp 1239 89
all 1240
imp 1241 89
* 1 17
= 1 17
+ 780 747
= 169 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 1175
all 1250
all 1251
+ 576 569
s 1253
* 1254 5
s 1255
= 856 1256
imp 1257 89
all 1258
imp 1259 89
* 1 1256
+ 1261 854
= 17 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
imp 1269 89
imp 1252 1270
imp 1271 89
imp 1272 89
imp 232 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
= 619 1256
imp 1282 89
all 1283
imp 1284 89
+ 1261 127
= 17 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1285 1291
imp 1292 89
imp 1293 89
imp 1252 1294
imp 1295 89
imp 1296 89
imp 232 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
v n10
+ 1306 780
= 169 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 1175
all 1312
all 1313
+ 620 1
+ 747 576
s 1316
* 1317 5
s 1318
= 1315 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 252
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
imp 1332 89
imp 1314 1333
imp 1334 89
imp 1335 89
imp 232 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
= 722 1319
imp 1345 89
all 1346
imp 1347 89
+ 1324 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1314 1357
imp 1358 89
imp 1359 89
imp 232 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 17 1
imp 1368 1369
imp 1344 1370
v n11
+ 1372 1306
= 169 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 1175
all 1378
all 1379
s 1245
* 1381 5
s 1382
= 619 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 127
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1380 1397
imp 1398 89
imp 1399 89
imp 232 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 722 1383
imp 1409 89
all 1410
imp 1411 89
+ 1388 112
= 17 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
imp 1420 89
imp 1380 1421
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
imp 1432 104
imp 1408 1433
all 1434
imp 968 1175
all 1436
all 1437
imp 1438 1039
imp 1439 89
imp 1440 89
imp 232 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1438 1003
imp 1450 89
imp 1451 89
imp 232 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 104
imp 1449 1461
all 1462
all 1463
+ 127 112
spec 1055 216 1226
spec 1464 1465 1466
spec 1435 5 1467
spec 1371 1243 1468
mp 1305 1469 1226
= 169 747
imp 1471 89
all 1472
imp 1473 89
imp 1474 1175
all 1475
all 1476
* 846 5
s 1478
= 1315 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 252
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 89
imp 1477 1493
imp 1494 89
imp 1495 89
imp 232 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
* 127 112
s 1505
+ 1506 1
= 1507 1319
imp 1508 89
all 1509
imp 1510 89
+ 1324 1505
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1314 1520
imp 1521 89
imp 1522 89
imp 232 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1206 1531
+ 1372 569
= 169 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 1175
all 1538
all 1539
+ 780 127
s 1541
* 1542 5
s 1543
= 1097 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 1095
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 1557 89
imp 1540 1558
imp 1559 89
imp 1560 89
imp 232 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1222 1569
all 1570
= 169 1306
imp 1572 89
all 1573
imp 1574 89
imp 1575 1175
all 1576
all 1577
s 747
* 1579 5
s 1580
= 722 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 112
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 89
imp 1578 1595
imp 1596 89
imp 1597 89
imp 232 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
v n12
+ 1607 569
= 169 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 1175
all 1613
all 1614
+ 1306 127
s 1616
* 1617 5
s 1618
= 1097 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 1095
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
imp 1632 89
imp 1615 1633
imp 1634 89
imp 1635 89
imp 232 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1222 1644
all 1645
all 1646
imp 1606 1647
imp 1091 1175
all 1649
all 1650
imp 1651 1115
imp 1652 89
imp 1653 89
imp 232 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1222 1662
all 1663
all 1664
imp 1222 1665
all 1666
spec 1132 216 1226
spec 1667 127 1668
spec 1648 1 1669
mp 1206 1670 1226
spec 1571 112 1671
spec 1532 17 1672
mp 1504 1673 1226
mp 1281 1470 1674
refl 5
law 1676
subst 1244 5 1243 1675 1677
= 113 112
imp 1679 89
all 1680
imp 1681 89
+ 846 1
= 1683 5
imp 1684 89
all 1685
imp 1686 89
+ 1179 1
= 1688 17
imp 1689 89
all 1690
imp 1691 89
= 1238 69
imp 1693 89
all 1694
imp 1695 89
imp 692 1696
imp 417 1697
imp 1692 1698
+ 1579 1
= 1700 112
imp 1701 89
all 1702
imp 1703 89
* 747 17
s 1705
+ 1706 1
= 1707 148
imp 1708 89
all 1709
imp 1710 89
imp 108 1711
imp 298 1712
imp 1704 1713
all 1714
s 780
+ 1716 1
= 1717 112
imp 1718 89
all 1719
imp 1720 89
* 780 17
s 1722
+ 1723 1
= 1724 148
imp 1725 89
all 1726
imp 1727 89
imp 108 1728
imp 298 1729
imp 1721 1730
all 1731
all 1732
spec 1149 252 1226
spec 1733 1 1734
spec 1715 17 1735
spec 1699 17 1736
= 1688 5
imp 1738 89
all 1739
imp 1740 89
imp 1606 1741
spec 1742 1 1226
mp 1206 1743 1226
mp 1687 1737 1744
imp 1206 302
imp 1222 302
all 1747
= 289 216
imp 1749 89
all 1750
imp 1751 89
spec 1154 216 1226
spec 293 51 1226
mp 1752 1753 1754
spec 1748 112 1755
spec 1746 17 1756
mp 1504 1757 1226
mp 550 1745 1758
spec 92 17 1226
mp 1682 1759 1760
subst 1242 1243 5 1678 1761
mp 1235 1226 1762
intro 1763
gen 1764
mp 1208 1228 1765
intro 1766
dne 1767
intro 1768
intro 1769
gen 1770
gen 1771
intro 1772
gen 1773
gen 1774
gen 1775
intro 1776
imp 964 302
all 1778
imp 1152 1779
all 1780
imp 936 302
all 1782
ind 1152
= 1 5
imp 236 830
all 1786
all 1787
imp 1788 925
imp 1789 89
imp 1790 89
imp 232 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 937
spec 939 5 1226
spec 1800 1 1801
mp 936 1802 1226
refl 1
law 1804
subst 1785 1 51 1803 1805
spec 92 51 1226
subst 302 51 1 1806 1807
intro 1808
gen 1809
mp 1783 1784 1810
= 169 1179
imp 1812 89
all 1813
imp 1814 89
imp 1815 984
all 1816
all 1817
s 620
* 1819 5
s 1820
= 722 1821
imp 1822 89
all 1823
imp 1824 89
* 1 1821
+ 1826 112
= 17 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1825 1832
imp 1833 89
imp 1834 89
imp 1818 1835
imp 1836 89
imp 1837 89
imp 232 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1474 1072
all 1847
all 1848
= 722 1479
imp 1850 89
all 1851
imp 1852 89
+ 1484 112
= 17 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
imp 1861 89
imp 1849 1862
imp 1863 89
imp 1864 89
imp 232 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
* 1 127
= 5 1874
imp 1875 89
imp 1873 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1846 1881
imp 850 1072
all 1883
all 1884
imp 1885 953
imp 1886 89
imp 1887 89
imp 232 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
* 5 1306
s 1897
+ 1898 1
= 1899 258
imp 1900 89
all 1901
imp 1902 89
+ 263 1897
= 127 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 251 1911
imp 968 1912
all 1913
all 1914
imp 1915 1003
imp 1916 89
imp 1917 89
imp 232 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
* 1 252
= 5 1927
imp 1928 89
imp 1926 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1896 1934
all 1935
spec 1025 17 1226
spec 1936 5 1937
spec 1882 1 1938
mp 964 1939 1226
mp 1016 1226 1226
intro 1941
intro 1942
mp 1018 1226 1943
intro 1944
dne 1945
subst 1244 5 1015 1946 1677
spec 309 1 1226
spec 308 112 1948
imp 1873 302
spec 1950 1 1226
mp 1014 1226 1226
intro 1952
intro 1953
mp 1018 1226 1954
intro 1955
dne 1956
mp 1014 1951 1957
mp 302 1949 1958
mp 417 1959 1226
subst 302 1015 5 1947 1960
mp 298 1226 1961
intro 1962
gen 1963
mp 1021 1940 1964
intro 1965
dne 1966
intro 1967
gen 1968
intro 1969
gen 1970
mp 1781 1811 1971
intro 1972
gen 1973
mp 1155 1777 1974
intro 1975
* 618 17
+ 1977 1
= 1978 148
imp 1979 89
all 1980
imp 1981 89
= 1139 1977
imp 1983 89
all 1984
imp 1985 89
* 620 112
= 1097 1987
imp 1988 89
all 1989
imp 1990 89
+ 1987 1
= 1992 5
imp 1993 89
all 1994
imp 1995 89
= 1097 5
imp 1997 89
all 1998
imp 1999 89
imp 1996 2000
imp 1991 2001
* 569 127
s 2003
+ 2004 1
= 2005 17
imp 2006 89
all 2007
imp 2008 89
= 2005 5
imp 2010 89
all 2011
imp 2012 89
imp 108 2013
imp 2009 2014
all 2015
* 356 5
s 148
spec 125 2018 1226
spec 2016 2017 2019
spec 2002 70 2020
+ 146 51
+ 2022 1
= 2023 1977
imp 2024 89
all 2025
imp 2026 89
= 1139 2022
imp 2028 89
all 2029
imp 2030 89
+ 1095 51
= 1097 2032
imp 2033 89
all 2034
imp 2035 89
+ 2032 1
= 2037 5
imp 2038 89
all 2039
imp 2040 89
imp 2041 2000
imp 2036 2042
+ 148 51
spec 2016 2044 2019
spec 2043 2017 2045
= 2018 2044
= 1138 1
imp 2048 2000
spec 110 2018 1226
spec 2049 2044 2050
* 5 112
+ 51 2052
= 1 2022
= 2022 1
+ 2052 51
* 17 127
+ 2057 1
+ 1 2057
= 2058 2059
spec 15 2052 1226
spec 2060 51 2061
+ 1 51
= 2022 2063
* 127 1
= 2065 1874
spec 66 112 1226
spec 2066 5 2067
refl 2044
law 2069
subst 2064 148 2052 2068 2070
subst 2055 2056 2053 2062 2071
subst 2054 2044 2053 2072 2070
s 2052
+ 2057 51
= 1 2075
= 2075 1
+ 2052 0
s 2078
+ 2057 0
s 2080
= 2081 193
add0 2052
law 2083
refl 2079
law 2085
subst 2082 2078 2052 2084 2086
addS 2052 0
law 2088
subst 2077 2079 2074 2087 2089
refl 2056
law 2091
subst 2076 2056 2074 2090 2092
= 1138 193
refl 2018
law 2095
subst 2094 148 2052 2068 2096
subst 2048 2074 2056 2093 2097
subst 2048 2056 2053 2062 2098
subst 2048 2053 2044 2073 2099
mp 2047 2051 2100
mp 2031 2046 2101
+ 146 17
+ 2103 1
= 2104 1977
imp 2105 89
all 2106
imp 2107 89
= 2023 2103
imp 2109 89
all 2110
imp 2111 89
+ 1095 112
= 2037 2113
imp 2114 89
all 2115
imp 2116 89
+ 2113 1
= 2118 5
imp 2119 89
all 2120
imp 2121 89
imp 2122 2041
imp 2117 2123
+ 2003 51
+ 2125 1
= 2126 17
imp 2127 89
all 2128
imp 2129 89
= 2126 5
imp 2131 89
all 2132
imp 2133 89
imp 108 2134
imp 2130 2135
all 2136
+ 148 5
spec 125 2044 1226
spec 2137 2138 2139
spec 2124 2017 2140
= 147 146
imp 2142 89
all 2143
imp 2144 89
+ 1095 1
= 2146 1095
imp 2147 89
all 2148
imp 2149 89
+ 1095 5
= 2037 2151
imp 2152 89
all 2153
imp 2154 89
imp 302 2155
imp 2150 2156
+ 2003 1
= 2158 2003
imp 2159 89
all 2160
imp 2161 89
+ 2003 17
+ 2163 1
+ 2003 5
= 2164 2165
imp 2166 89
all 2167
imp 2168 89
imp 108 2169
imp 2162 2170
all 2171
* 576 252
+ 2173 1
= 2174 112
imp 2175 89
all 2176
imp 2177 89
+ 2173 17
+ 2179 1
= 2180 135
imp 2181 89
all 2182
imp 2183 89
imp 108 2184
imp 2178 2185
all 2186
all 2187
spec 144 148 1226
spec 2188 148 2189
spec 2172 51 2190
spec 2157 5 2191
spec 92 148 1226
mp 2145 2192 2193
mp 298 2194 1226
mp 2112 2141 2195
= 2138 2017
= 2103 1
imp 2198 2122
spec 110 2138 1226
spec 2199 2017 2200
+ 5 2052
= 1 1977
= 1977 1
+ 51 112
* 2205 5
+ 51 127
* 2207 17
= 2208 1
+ 218 148
* 51 17
+ 2211 146
= 2212 1
+ 5 148
+ 17 146
= 2215 25
refl 2214
law 2217
subst 2216 148 2052 2068 2218
+ 1 146
= 2212 2220
spec 56 5 1226
refl 2210
law 2223
subst 2221 218 5 2222 2224
subst 2213 2214 2202 2219 2225
* 2207 1
+ 55 2065
= 2227 2228
+ 51 5
* 2230 1
+ 55 59
= 2231 2232
all 2233
spec 80 51 1226
spec 2234 112 2235
spec 2229 5 2236
subst 2209 2210 2202 2226 2237
= 1977 1243
= 618 1
+ 112 51
+ 1 127
= 128 2242
spec 15 112 1226
spec 2243 51 2244
+ 127 51
= 1 2246
= 2246 1
+ 112 0
s 2249
+ 127 0
s 2251
= 2252 193
add0 112
law 2254
refl 2250
law 2256
subst 2253 2249 112 2255 2257
addS 112 0
law 2259
subst 2248 2250 356 2258 2260
refl 2241
law 2262
subst 2247 2241 356 2261 2263
subst 2240 2241 2205 2245 2264
refl 2017
law 2266
subst 2239 356 2205 2265 2267
subst 2204 2206 2202 2238 2268
subst 2203 2017 2202 2269 2267
+ 2052 5
spec 2060 5 2061
= 2103 42
refl 2138
law 2274
subst 2273 148 2052 2068 2275
subst 2198 2271 2202 2272 2276
subst 2198 2202 2017 2270 2277
mp 2197 2201 2278
mp 2108 2196 2279
mp 2027 2102 2280
mp 1986 2021 2281
= 1315 127
imp 2283 89
all 2284
imp 2285 89
* 127 5
= 1992 2287
imp 2288 89
all 2289
imp 2290 89
imp 121 2291
imp 2286 2292
= 1683 252
imp 2294 89
all 2295
imp 2296 89
* 846 17
+ 2298 1
* 252 5
= 2299 2300
imp 2301 89
all 2302
imp 2303 89
imp 108 2304
imp 2297 2305
all 2306
= 1688 112
imp 2308 89
all 2309
imp 2310 89
* 1179 17
+ 2312 1
= 2313 148
imp 2314 89
all 2315
imp 2316 89
imp 108 2317
imp 2311 2318
all 2319
all 2320
spec 157 356 1226
spec 2321 17 2322
spec 2307 5 2323
spec 2293 1 2324
mp 1137 2325 1226
mp 108 2326 1226
mp 1982 2282 2327
intro 2328
intro 2329
intro 2330
gen 2331
gen 2332
gen 2333
gen 2334
mp 1150 1976 2335
intro 2336
+ 747 846
= 169 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 1072
all 2343
all 2344
+ 569 618
s 2346
* 2347 5
s 2348
= 1097 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 1095
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
imp 2362 89
imp 2345 2363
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
imp 1896 2374
all 2375
imp 1128 2376
all 2377
imp 236 984
all 2379
all 2380
imp 2381 925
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
+ 576 0
= 169 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 984
all 2398
all 2399
+ 252 0
s 2401
* 2402 5
s 2403
= 1507 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 1505
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 2417 89
imp 2400 2418
imp 2419 89
imp 2420 89
imp 232 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2392 2429
all 2430
ind 1128
+ 747 0
= 169 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 1072
all 2438
all 2439
+ 569 0
s 2441
* 2442 5
s 2443
= 722 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 112
= 17 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
imp 2457 89
imp 2440 2458
imp 2459 89
imp 2460 89
imp 232 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
= 1 69
= 70 17
imp 236 1072
all 2472
all 2473
imp 2474 925
imp 2475 89
imp 2476 89
imp 232 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 937
spec 939 112 1226
spec 2486 1 2487
mp 2392 2488 1226
subst 1785 1 51 2489 1805
spec 53 5 1226
subst 2471 51 1 2490 2491
refl 59
law 2493
subst 2470 59 5 2492 2494
imp 568 1072
all 2496
all 2497
s 2017
= 1315 2499
imp 2500 89
all 2501
imp 2502 89
* 1 2499
+ 2504 252
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2503 2510
imp 2511 89
imp 2512 89
imp 2498 2513
imp 2514 89
imp 2515 89
imp 232 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
+ 17 0
= 1 2249
add0 17
law 2527
refl 2525
law 2529
subst 2526 2525 17 2528 2530
subst 2524 17 2525 2531 1226
subst 2469 5 59 2495 2532
intro 2533
gen 2534
mp 2431 2432 2535
imp 1815 1912
all 2537
all 2538
imp 2539 1835
imp 2540 89
imp 2541 89
imp 232 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
* 5 1372
s 2551
+ 2552 1
= 2553 258
imp 2554 89
all 2555
imp 2556 89
+ 263 2551
= 127 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
imp 251 2565
imp 1474 2566
all 2567
all 2568
imp 2569 1862
imp 2570 89
imp 2571 89
imp 232 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
* 1 569
= 5 2581
imp 2582 89
imp 2580 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2550 2588
imp 850 2566
all 2590
all 2591
imp 2592 953
imp 2593 89
imp 2594 89
imp 232 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
* 5 1607
s 2604
+ 2605 1
= 2606 258
imp 2607 89
all 2608
imp 2609 89
+ 263 2604
= 127 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 251 2618
imp 968 2619
all 2620
all 2621
imp 2622 1003
imp 2623 89
imp 2624 89
imp 232 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
* 1 576
= 5 2634
imp 2635 89
imp 2633 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2603 2641
all 2642
spec 1025 127 1226
spec 2643 5 2644
spec 2589 1 2645
mp 1896 2646 1226
+ 780 1179
= 169 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 1912
all 2653
all 2654
+ 576 620
s 2656
* 2657 5
s 2658
= 2005 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 2003
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2655 2673
imp 2674 89
imp 2675 89
imp 232 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
+ 1306 1579
= 169 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 2566
all 2690
all 2691
s 2338
* 2693 5
s 2694
= 722 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 112
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 89
imp 2692 2709
imp 2710 89
imp 2711 89
imp 232 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
* 311 252
* 2287 569
= 2722 1
* 112 1927
* 127 894
= 2725 2065
subst 1244 5 1927 1226 1677
refl 2724
law 2728
subst 2726 1927 5 2727 2729
* 1 854
= 1 2725
= 2725 1
* 1015 252
* 5 127
* 2735 1
* 5 2065
= 2736 2737
spec 86 1 1226
spec 85 112 2739
spec 2738 252 2740
= 2722 2581
spec 2066 1 2067
refl 2721
law 2744
subst 2742 311 1015 2743 2745
= 1 2722
* 2287 1
* 127 59
= 2748 2749
* 2300 1
* 252 59
= 2751 2752
all 2753
spec 86 112 1226
spec 2754 1 2755
spec 2750 252 2756
subst 2747 2721 2724 2757 2745
subst 2733 2721 2734 2746 2758
subst 2733 2734 2731 2741 2759
subst 2732 2724 2731 2760 2729
subst 2723 2734 2731 2741 2746
subst 2723 2731 2724 2761 2762
subst 2723 2724 148 2730 2763
imp 568 2566
all 2765
all 2766
* 1236 780
s 2768
+ 2769 1
= 2770 2499
imp 2771 89
all 2772
imp 2773 89
+ 2504 2768
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2774 2780
imp 2781 89
imp 2782 89
imp 2767 2783
imp 2784 89
imp 2785 89
imp 232 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
s 133
+ 127 168
+ 252 112
s 2797
= 2798 1
+ 17 127
+ 51 2800
+ 252 356
= 1 2802
= 2802 1
+ 51 17
+ 127 2805
+ 252 2205
= 2807 1
+ 51 133
+ 51 2797
= 2810 289
+ 252 1
+ 1 252
= 2812 2813
spec 15 127 1226
spec 2814 17 2815
refl 2809
law 2817
subst 2811 133 2800 2816 2818
+ 252 289
+ 51 2812
= 2820 2821
+ 569 8
+ 569 1
+ 5 2824
= 2823 2825
all 2826
spec 34 127 1226
spec 2827 51 2828
spec 2822 17 2829
subst 2808 2809 2801 2819 2830
= 2802 2812
= 356 1
+ 17 51
+ 1 112
= 113 2835
spec 15 17 1226
spec 2836 51 2837
= 1 2241
= 2241 1
s 2525
= 2250 193
refl 2841
law 2843
subst 2842 2525 17 2528 2844
addS 17 0
law 2846
subst 2840 2841 168 2845 2847
refl 2834
law 2849
subst 2839 2834 168 2848 2850
subst 2833 2834 2805 2838 2851
refl 2796
law 2853
subst 2832 168 2805 2852 2854
subst 2804 2806 2801 2831 2855
subst 2803 2796 2801 2856 2854
+ 2800 51
+ 112 252
+ 2859 51
= 2860 1
+ 17 2207
+ 112 289
+ 51 113
= 2863 2864
+ 127 8
+ 5 128
= 2866 2867
all 2868
spec 34 17 1226
spec 2869 51 2870
spec 2865 127 2871
+ 17 2246
+ 252 51
+ 112 2874
= 2875 113
spec 2814 51 2815
refl 2873
law 2878
subst 2876 2246 2207 2877 2879
+ 2859 1
+ 112 2812
= 2881 2882
+ 127 5
+ 2884 1
= 2885 2866
all 2886
spec 23 17 1226
spec 2887 127 2888
spec 2883 51 2889
subst 2861 2873 2862 2880 2890
subst 2861 2862 2801 2872 2891
s 2800
= 1 2860
+ 2800 0
s 2895
+ 2859 0
s 2897
= 2898 193
add0 2800
law 2900
refl 2896
law 2902
subst 2899 2895 2800 2901 2903
addS 2800 0
law 2905
subst 2861 2896 2893 2904 2906
refl 2858
law 2908
subst 2894 2858 2893 2907 2909
= 2798 193
refl 2795
law 2912
subst 2911 133 2800 2816 2913
subst 2799 2893 2858 2910 2914
subst 2799 2858 2801 2892 2915
subst 2799 2801 2796 2857 2916
+ 780 576
= 169 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 1912
all 2923
all 2924
+ 576 252
s 2926
* 2927 5
s 2928
= 1231 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 1229
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 89
imp 2925 2943
imp 2944 89
imp 2945 89
imp 232 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
+ 1306 747
= 169 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 2566
all 2960
all 2961
s 1087
* 2963 5
s 2964
= 722 2965
imp 2966 89
all 2967
imp 2968 89
* 1 2965
+ 2970 112
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2969 2976
imp 2977 89
imp 2978 89
imp 2962 2979
imp 2980 89
imp 2981 89
imp 232 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
s 2955
= 169 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 2566
all 2996
all 2997
* 112 780
s 2999
+ 3000 1
s 2963
* 3002 5
s 3003
= 3001 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 2999
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
imp 3017 89
imp 2998 3018
imp 3019 89
imp 3020 89
imp 232 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 2990 3029
imp 740 2619
all 3031
all 3032
imp 3033 834
imp 3034 89
imp 3035 89
imp 232 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 850 2619
all 3045
all 3046
* 112 1306
s 3048
+ 3049 1
= 3050 859
imp 3051 89
all 3052
imp 3053 89
+ 864 3048
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 3047 3063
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
imp 3044 3074
all 3075
spec 887 252 1226
spec 3076 133 3077
spec 3030 311 3078
* 576 112
s 3080
+ 3081 1
= 3082 2965
imp 3083 89
all 3084
imp 3085 89
+ 2970 3080
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 2962 3095
imp 3096 89
imp 3097 89
imp 232 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 2580 3106
spec 3107 1 1226
mp 1926 3108 1226
mp 2954 3079 3109
subst 2794 2795 2796 2917 3110
subst 2720 2721 148 2764 3111
intro 3112
mp 1928 1226 1226
intro 3114
intro 3115
mp 1930 1226 3116
intro 3117
dne 3118
mp 1928 3113 3119
intro 3120
mp 1926 1226 1226
intro 3122
intro 3123
mp 1930 1226 3124
intro 3125
dne 3126
mp 1926 3121 3127
intro 3128
mp 1931 3129 1226
mp 2684 1226 3130
intro 3131
gen 3132
mp 1933 2647 3133
intro 3134
dne 3135
intro 3136
gen 3137
intro 3138
gen 3139
mp 2378 2536 3140
intro 3141
gen 3142
gen 3143
gen 3144
mp 1133 2337 3145
intro 3146
= 619 1821
imp 3148 89
all 3149
imp 3150 89
+ 1826 127
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
imp 1818 3160
imp 3161 89
imp 3162 89
imp 232 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 1846 104
imp 3171 3172
all 3173
all 3174
imp 1054 3175
all 3176
= 619 219
imp 3178 89
all 3179
imp 3180 89
+ 224 127
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 89
imp 1788 3190
imp 3191 89
imp 3192 89
imp 232 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 1799 104
imp 3201 3202
all 3203
all 3204
ind 1054
imp 2392 937
spec 939 17 1226
spec 3207 1 3208
mp 1799 3209 1226
subst 1785 1 51 3210 1805
spec 3207 5 3208
mp 3201 3212 1226
subst 1369 51 1 3211 3213
intro 3214
intro 3215
gen 3216
gen 3217
mp 3205 3206 3218
= 17 1874
imp 3220 89
imp 1873 3221
imp 3222 89
imp 3223 89
all 3224
= 169 1579
imp 3226 89
all 3227
imp 3228 89
imp 3229 1072
all 3230
all 3231
s 846
* 3233 5
s 3234
= 722 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 112
= 17 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
imp 3248 89
imp 3232 3249
imp 3250 89
imp 3251 89
imp 232 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 1159 1912
all 3261
all 3262
imp 3263 1195
imp 3264 89
imp 3265 89
imp 232 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 1929
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3260 3279
imp 850 1912
all 3281
all 3282
imp 3283 953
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
imp 968 2566
all 3295
all 3296
imp 3297 1003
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
imp 3308 2583
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3294 3313
all 3314
spec 1025 112 1226
spec 3315 17 3316
spec 3280 5 3317
mp 3171 3318 1226
= 17 1927
imp 3320 89
imp 3274 3321
imp 3322 89
imp 3323 89
all 3324
= 619 3235
imp 3326 89
all 3327
imp 3328 89
+ 3240 127
= 17 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
imp 3337 89
imp 3232 3338
imp 3339 89
imp 3340 89
imp 232 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
= 169 1716
imp 3350 89
all 3351
imp 3352 89
imp 3353 1912
all 3354
all 3355
s 1179
* 3357 5
s 3358
= 722 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 112
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 89
imp 3356 3373
imp 3374 89
imp 3375 89
imp 232 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 1575 2566
all 3385
all 3386
imp 3387 1595
imp 3388 89
imp 3389 89
imp 232 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 2583
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3384 3403
spec 2643 112 2644
spec 3404 5 3405
mp 3349 3406 1226
= 112 17
= 127 1
* 17 569
= 3410 1
= 1 112
mp 3320 1226 1226
intro 3413
intro 3414
mp 3322 1226 3415
intro 3416
dne 3417
refl 17
law 3419
subst 3412 17 1927 3418 3420
= 3410 2581
= 619 1181
imp 3423 89
all 3424
imp 3425 89
+ 1186 127
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 3434 89
imp 3263 3435
imp 3436 89
imp 3437 89
imp 232 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
= 1315 1581
imp 3447 89
all 3448
imp 3449 89
+ 1586 252
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3458 89
imp 3387 3459
imp 3460 89
imp 3461 89
imp 232 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3398 1369
imp 3470 3471
= 169 1372
imp 3473 89
all 3474
imp 3475 89
imp 3476 2619
all 3477
all 3478
* 1716 5
s 3480
= 619 3481
imp 3482 89
all 3483
imp 3484 89
* 1 3481
+ 3486 127
= 17 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3485 3492
imp 3493 89
imp 3494 89
imp 3479 3495
imp 3496 89
imp 3497 89
imp 232 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
= 722 3481
imp 3507 89
all 3508
imp 3509 89
+ 3486 112
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 3518 89
imp 3479 3519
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
imp 3530 104
imp 3506 3531
all 3532
spec 3533 5 1226
spec 3472 1 3534
= 112 253
imp 3536 89
imp 3446 3537
mp 3446 1226 1226
intro 3539
intro 3540
mp 3538 1226 3541
intro 3542
dne 3543
mp 3446 3535 3544
mp 3274 1226 1226
intro 3546
intro 3547
mp 3322 1226 3548
intro 3549
dne 3550
mp 3274 3545 3551
refl 253
law 3553
subst 3422 5 1 3552 3554
subst 3411 1927 17 3421 3555
mp 3536 1226 1226
intro 3557
intro 3558
mp 3538 1226 3559
intro 3560
dne 3561
subst 3409 253 17 3556 3562
mp 3408 1226 3563
intro 3564
gen 3565
mp 3325 3407 3566
intro 3567
dne 3568
mp 37 1226 3569
intro 3570
gen 3571
mp 3225 3319 3572
intro 3573
dne 3574
intro 3575
intro 3576
gen 3577
gen 3578
intro 3579
gen 3580
mp 3177 3219 3581
gen 3582
mp 1056 3147 3583
intro 3584
imp 3225 89
= 112 1927
imp 3587 89
imp 3274 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
* 620 17
s 3594
= 7 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 5
= 112 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
imp 3608 89
all 3609
= 252 244
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 242 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
all 3620
spec 393 5 1226
spec 3621 1 3622
spec 391 112 3623
= 127 2581
imp 3625 89
imp 3398 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
spec 3629 1 1226
= 127 225
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 223 3637
imp 3638 89
= 569 244
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 242 3644
imp 3645 89
= 569 1064
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 1063 3651
imp 3652 89
imp 3646 3653
imp 1474 3654
all 3655
all 3656
= 169 1479
imp 3658 89
all 3659
imp 3660 89
+ 1484 17
= 127 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
imp 3669 89
imp 3657 3670
imp 3671 89
imp 3672 89
imp 3639 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
spec 3272 17 1226
s 2211
= 217 3680
imp 3681 89
all 3682
imp 3683 89
* 1 3680
+ 3685 51
= 112 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
* 256 127
s 3694
= 971 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 969
= 252 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
imp 804 3708
imp 968 3709
all 3710
all 3711
imp 3712 3609
imp 3713 89
imp 3714 89
imp 3693 3715
imp 3716 89
spec 3676 5 1226
mp 3693 1226 1226
= 722 1579
imp 3720 89
all 3721
imp 3722 89
= 7 441
imp 3724 89
all 3725
imp 3726 89
* 1 441
+ 3728 5
= 569 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
s 356
* 3737 252
s 3738
= 1059 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 1057
= 569 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3736 3752
imp 3723 3753
* 256 569
s 3755
= 1899 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 1897
= 576 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
imp 585 3769
imp 3353 3770
all 3771
spec 3772 5 1226
spec 3754 1 3773
+ 576 1
= 3775 1179
imp 3776 89
all 3777
imp 3778 89
= 722 747
imp 3780 89
all 3781
imp 3782 89
+ 747 1
= 3784 5
imp 3785 89
all 3786
imp 3787 89
= 722 5
imp 3789 89
all 3790
imp 3791 89
imp 3788 3792
imp 3783 3793
= 619 17
imp 3795 89
all 3796
imp 3797 89
= 619 5
imp 3799 89
all 3800
imp 3801 89
imp 108 3802
imp 3798 3803
all 3804
spec 125 6 1226
spec 3805 569 3806
spec 3794 846 3807
mp 968 3808 1226
spec 102 569 1226
mp 3779 3809 3810
mp 1815 3774 3811
mp 804 3812 1226
intro 3813
intro 3814
gen 3815
gen 3816
mp 3712 1226 3817
mp 3608 3818 1226
intro 3819
mp 3714 3719 3820
intro 3821
mp 3717 3718 3822
intro 3823
mp 3678 3679 3824
intro 3825
mp 3274 1226 3826
* 1819 17
s 3828
= 896 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 894
= 112 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
= 619 3829
imp 3843 89
all 3844
imp 3845 89
+ 3834 127
= 112 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
* 3233 112
s 3855
= 1315 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 252
= 127 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
= 7 3856
imp 3870 89
all 3871
imp 3872 89
+ 3861 5
= 127 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
imp 3881 3409
imp 3869 3882
* 3357 127
s 3884
= 169 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 17
= 252 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
= 7 3885
imp 3899 89
all 3900
imp 3901 89
+ 3890 5
= 252 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
imp 3910 104
imp 3898 3911
all 3912
= 169 441
imp 3914 89
all 3915
imp 3916 89
+ 3728 17
= 569 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
imp 3736 104
imp 3925 3926
all 3927
all 3928
= 576 519
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 517 3934
imp 3935 89
= 576 674
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 673 3941
imp 3942 89
imp 3943 104
imp 3936 3944
all 3945
all 3946
all 3947
spec 687 17 1226
spec 3948 5 3949
spec 3929 618 3950
spec 3913 112 3951
spec 3883 1927 3952
mp 3854 3953 1226
= 1315 620
imp 3955 89
all 3956
imp 3957 89
= 1683 846
imp 3959 89
all 3960
imp 3961 89
* 846 112
s 3963
= 7 3964
imp 3965 89
all 3966
imp 3967 89
* 1 3964
+ 3969 5
= 127 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3968 3975
imp 3976 89
= 817 3856
imp 3978 89
all 3979
imp 3980 89
+ 3861 815
= 127 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3981 3987
imp 3988 89
imp 3977 3989
imp 3962 3990
imp 1815 3709
all 3992
spec 3993 127 1226
spec 3991 1 3994
spec 92 618 1226
mp 3958 3995 3996
mp 3608 3997 1226
mp 3842 3954 3998
mp 3587 3827 3999
intro 4000
mp 3590 3632 4001
intro 4002
mp 3631 1226 4003
intro 4004
gen 4005
mp 3610 3624 4006
intro 4007
dne 4008
intro 4009
mp 952 1226 1226
intro 4011
intro 4012
mp 954 1226 4013
intro 4014
dne 4015
mp 952 4010 4016
intro 4017
mp 853 1226 1226
intro 4019
intro 4020
mp 954 1226 4021
intro 4022
dne 4023
mp 853 4018 4024
intro 4025
mp 955 1226 1226
intro 4027
intro 4028
mp 957 1226 4029
intro 4030
dne 4031
mp 955 4026 4032
intro 4033
mp 232 1226 1226
intro 4035
intro 4036
mp 957 1226 4037
intro 4038
dne 4039
mp 232 4034 4040
intro 4041
mp 958 4042 1226
mp 3593 1226 4043
intro 4044
gen 4045
mp 960 1226 4046
intro 4047
dne 4048
mp 3586 1226 4049
intro 4050
gen 4051
mp 963 1226 4052
intro 4053
dne 4054
intro 4055
gen 4056
gen 4057
gen 4058
mp 1026 3585 4059
intro 4060
= 5 51
= 17 51
= 619 3680
imp 4064 89
all 4065
imp 4066 89
+ 3685 127
= 112 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4067 4073
imp 4074 89
= 7 3680
imp 4076 89
all 4077
imp 4078 89
+ 3685 5
= 112 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
= 112 1
imp 4087 4088
imp 4075 4089
* 51 112
s 4091
= 169 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 17
= 127 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
= 7 4092
imp 4106 89
all 4107
imp 4108 89
+ 4097 5
= 127 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 104
imp 4105 4118
all 4119
= 569 519
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 517 4125
imp 4126 89
= 569 674
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 673 4132
imp 4133 89
imp 4134 104
imp 4127 4135
all 4136
all 4137
all 4138
spec 687 5 1226
spec 4139 1 4140
spec 685 0 4141
spec 4120 17 4142
spec 4090 51 4143
mp 924 4144 1226
mp 232 4145 1226
intro 4146
mp 924 1226 1226
intro 4148
intro 4149
mp 926 1226 4150
intro 4151
dne 4152
mp 924 4147 4153
intro 4154
mp 912 1226 1226
intro 4156
intro 4157
mp 926 1226 4158
intro 4159
dne 4160
mp 912 4155 4161
intro 4162
mp 927 1226 1226
intro 4164
intro 4165
mp 929 1226 4166
intro 4167
dne 4168
mp 927 4163 4169
intro 4170
mp 929 1226 4037
intro 4172
dne 4173
mp 232 4171 4174
intro 4175
mp 930 4176 1226
mp 4063 1226 4177
intro 4178
gen 4179
mp 932 1226 4180
intro 4181
dne 4182
mp 4062 1226 4183
intro 4184
gen 4185
mp 935 1226 4186
intro 4187
dne 4188
intro 4189
gen 4190
gen 4191
mp 940 4061 4192
intro 4193
imp 964 89
all 4195
imp 4196 89
imp 891 4197
all 4198
imp 936 89
all 4200
imp 4201 89
ind 891
spec 4200 51 1226
spec 287 1 1226
mp 287 4204 4205
intro 4206
mp 4202 4203 4207
imp 1846 89
all 4209
imp 4210 89
spec 4209 1243 1226
* 112 569
s 4213
+ 4214 1
= 4215 1821
imp 4216 89
all 4217
imp 4218 89
+ 1826 4213
= 17 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 89
imp 1818 4228
imp 4229 89
imp 4230 89
imp 232 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 1014 4239
* 112 576
s 4241
+ 4242 1
= 4243 859
imp 4244 89
all 4245
imp 4246 89
+ 864 4241
= 17 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4247 4253
imp 4254 89
imp 4255 89
imp 1885 4256
imp 4257 89
imp 4258 89
imp 232 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 1086 4267
all 4268
spec 887 17 1226
spec 4269 5 4270
spec 4240 1 4271
mp 845 4272 1226
mp 884 4212 4273
intro 4274
mp 4211 1226 4275
intro 4276
gen 4277
mp 890 1226 4278
intro 4279
dne 4280
intro 4281
gen 4282
mp 4199 4208 4283
gen 4284
mp 893 4194 4285
intro 4286
* 127 569
s 4288
+ 4289 1
= 4290 1821
imp 4291 89
all 4292
imp 4293 89
+ 1826 4288
= 17 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
imp 4302 89
imp 1818 4303
imp 4304 89
imp 4305 89
imp 232 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
* 252 576
s 4315
+ 4316 1
= 4317 3235
imp 4318 89
all 4319
imp 4320 89
+ 3240 4315
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
imp 4329 89
imp 3232 4330
imp 4331 89
imp 4332 89
imp 232 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
= 7 438
imp 4342 89
all 4343
imp 4344 89
* 1 438
+ 4346 5
= 569 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
imp 4354 251
imp 3229 4355
all 4356
all 4357
imp 4358 89
imp 4329 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 585 251
imp 3353 4367
all 4368
all 4369
imp 4370 89
imp 3372 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
= 780 749
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 746 4384
imp 4385 89
imp 4386 251
imp 740 4387
all 4388
all 4389
imp 4390 89
imp 736 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
all 4399
all 4400
spec 772 5 1226
spec 4401 1 4402
spec 770 356 4403
spec 4379 2057 4404
* 569 747
s 4406
+ 4407 1
= 4408 3359
imp 4409 89
all 4410
imp 4411 89
+ 3364 4406
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 3356 4421
imp 4422 89
imp 4423 89
imp 232 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
s 1306
= 169 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 2566
all 4438
all 4439
* 576 780
s 4441
+ 4442 1
s 1579
* 4444 5
s 4445
= 4443 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 4441
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
imp 4459 89
imp 4440 4460
imp 4461 89
imp 4462 89
imp 232 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 112 225
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 223 4476
imp 4477 89
= 252 1904
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 1903 4483
imp 4484 89
imp 3617 4485
imp 3353 4486
all 4487
all 4488
= 112 4413
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4412 4494
imp 4495 89
imp 4496 89
imp 4489 4497
imp 4498 89
imp 4499 89
imp 4478 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
spec 4469 5 1226
spec 4503 1 1226
= 217 4092
imp 4508 89
all 4509
imp 4510 89
+ 4097 51
= 127 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
= 289 846
imp 4520 89
all 4521
imp 4522 89
= 289 1179
imp 4524 89
all 4525
imp 4526 89
* 51 127
s 4528
= 7 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 5
= 252 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
imp 4542 4087
imp 4527 4543
spec 4357 0 1226
spec 4544 51 4545
spec 293 252 1226
mp 4523 4546 4547
mp 4519 4548 1226
mp 232 1226 4549
= 5 576
imp 4551 89
* 256 252
s 4553
= 1059 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 1057
= 569 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
+ 256 1
= 4568 1579
imp 4569 89
all 4570
imp 4571 89
+ 3737 1
= 4573 1716
imp 4574 89
all 4575
imp 4576 89
* 3737 569
s 4578
= 7 4579
imp 4580 89
all 4581
imp 4582 89
* 1 4579
+ 4584 5
= 576 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4583 4590
imp 4591 89
* 3737 127
s 4593
= 7 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 5
= 252 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
imp 4592 4607
imp 4577 4608
* 1 747
imp 756 4354
imp 4437 4611
all 4612
spec 4613 6 1226
spec 4609 4610 4614
= 4573 6
imp 4616 89
all 4617
imp 4618 89
imp 3792 4619
spec 175 6 1226
spec 4620 576 4621
mp 1474 4622 1226
mp 4572 4615 4623
= 722 780
imp 4625 89
all 4626
imp 4627 89
* 356 569
s 4629
= 7 4630
imp 4631 89
all 4632
imp 4633 89
* 1 4630
+ 4635 5
= 576 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4634 4641
imp 4642 89
= 1899 4579
imp 4644 89
all 4645
imp 4646 89
+ 4584 1897
= 576 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4647 4653
imp 4654 89
imp 4643 4655
imp 4628 4656
* 256 576
s 4658
= 2553 4659
imp 4660 89
all 4661
imp 4662 89
* 1 4659
+ 4664 2551
= 747 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 4663 4670
imp 4671 89
imp 756 4672
imp 1575 4673
all 4674
spec 4675 5 1226
spec 4657 1 4676
mp 1474 4677 1226
all 4613
s 1372
= 169 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 790
all 4685
all 4686
= 722 1716
imp 4688 89
all 4689
imp 4690 89
imp 681 4643
imp 4691 4692
imp 4687 4693
s 1607
= 169 4695
imp 4696 89
all 4697
imp 4698 89
* 168 780
s 4700
= 7 4701
imp 4702 89
all 4703
imp 4704 89
* 1 4701
+ 4706 5
= 1306 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4705 4712
imp 4713 89
imp 4714 756
imp 4699 4715
all 4716
all 4717
imp 4354 756
imp 4437 4719
imp 4718 4720
all 4721
* 168 1306
s 4723
= 7 4724
imp 4725 89
all 4726
imp 4727 89
* 1 4724
+ 4729 5
= 1372 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4728 4735
imp 4736 89
imp 4737 789
imp 568 4738
all 4739
all 4740
imp 585 789
imp 797 4742
imp 4741 4743
all 4744
all 4745
* 168 1372
s 4747
= 7 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 5
= 1607 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
= 1306 578
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 575 4766
imp 4767 89
imp 4761 4768
imp 568 4769
all 4770
all 4771
= 747 700
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 698 4777
imp 4778 89
imp 4779 4714
imp 797 4780
imp 4772 4781
all 4782
all 4783
all 4784
* 168 1607
s 4786
= 7 4787
imp 4788 89
all 4789
imp 4790 89
v n13
* 1 4787
+ 4793 5
= 4792 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4791 4799
imp 4800 89
imp 4801 585
imp 568 4802
all 4803
all 4804
imp 804 4737
imp 797 4806
imp 4805 4807
all 4808
all 4809
all 4810
all 4811
v n14
= 4813 782
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 779 4818
imp 4819 89
imp 4820 585
imp 568 4821
all 4822
all 4823
= 1607 578
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 575 4829
imp 4830 89
imp 804 4831
imp 797 4832
imp 4824 4833
all 4834
all 4835
all 4836
all 4837
all 4838
spec 813 252 1226
spec 4839 127 4840
spec 4812 112 4841
spec 4785 17 4842
spec 4746 1179 4843
spec 4722 5 4844
spec 4694 1 4845
mp 4679 4846 1226
mp 3229 4847 1226
mp 251 4848 1226
mp 4354 4678 4849
mp 4567 4624 4850
intro 4851
= 25 747
imp 4853 89
all 4854
imp 4855 89
imp 1369 89
imp 4857 3792
imp 121 4858
spec 210 5 1226
spec 4859 576 4860
= 722 6
imp 4862 89
all 4863
imp 4864 89
imp 4865 121
spec 325 5 1226
spec 4866 576 4867
mp 3229 4868 1226
mp 4856 4861 4869
mp 4552 4870 1226
mp 1474 4852 4871
mp 1071 1226 4872
intro 4873
* 17 1306
s 4875
+ 4876 1
s 6
* 4878 127
s 4879
= 4877 4880
imp 4881 89
all 4882
imp 4883 89
* 1 4880
+ 4885 4875
= 252 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4884 4891
imp 4892 89
subst 1244 5 576 1226 1677
s 1716
* 4895 127
s 4896
= 1899 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 1897
= 252 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
* 1579 112
s 4911
= 7 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 5
= 127 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
= 1688 4912
imp 4926 89
all 4927
imp 4928 89
+ 4917 576
= 127 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4929 4935
imp 4936 89
* 1716 127
s 4938
= 1700 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 747
= 252 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
= 7 4939
imp 4953 89
all 4954
imp 4955 89
+ 4944 5
= 252 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
= 576 1
imp 4964 4965
imp 4952 4966
* 4433 252
s 4968
= 169 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 17
= 569 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
= 7 4969
imp 4983 89
all 4984
imp 4985 89
+ 4974 5
= 569 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 104
imp 4982 4995
all 4996
= 169 4630
imp 4998 89
all 4999
imp 5000 89
+ 4635 17
= 576 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5001 5007
imp 5008 89
imp 4643 104
imp 5009 5010
all 5011
all 5012
= 747 519
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 517 5018
imp 5019 89
= 747 674
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 673 5025
imp 5026 89
imp 5027 104
imp 5020 5028
all 5029
all 5030
all 5031
spec 687 112 1226
spec 5032 17 5033
spec 5013 576 5034
spec 4997 569 5035
spec 4967 1 5036
* 1579 252
s 5038
= 1688 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 576
= 569 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
= 1700 1579
imp 5053 89
all 5054
imp 5055 89
= 1717 1716
imp 5057 89
all 5058
imp 5059 89
* 1716 569
s 5061
= 7 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 5
= 576 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
imp 5075 4964
imp 5060 5076
spec 4613 576 1226
spec 5077 569 5078
spec 92 1179 1226
mp 5056 5079 5080
mp 5052 5081 1226
mp 4937 5037 5082
= 169 482
imp 5084 89
all 5085
imp 5086 89
* 1 482
+ 5088 17
= 252 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
subst 5096 5 576 1226 1226
mp 4925 5083 5097
subst 4910 569 1 5098 1226
subst 4893 576 5 4894 5099
mp 1071 1226 5100
intro 5101
mp 4552 4874 5102
intro 5103
dne 5104
intro 5105
intro 5106
gen 5107
gen 5108
mp 3232 1226 5109
mp 4329 5110 1226
intro 5111
mp 4332 4550 5112
intro 5113
mp 4335 4507 5114
intro 5115
mp 4505 4506 5116
intro 5117
intro 5118
mp 4358 1226 1226
intro 5120
intro 5121
mp 4360 1226 5122
intro 5123
dne 5124
mp 4358 5119 5125
intro 5126
mp 4329 1226 1226
intro 5128
intro 5129
mp 4360 1226 5130
intro 5131
dne 5132
mp 4329 5127 5133
intro 5134
mp 4361 5135 1226
mp 4471 1226 5136
intro 5137
gen 5138
mp 4363 1226 5139
intro 5140
dne 5141
mp 4432 1226 5142
intro 5143
gen 5144
mp 4366 4405 5145
intro 5146
dne 5147
intro 5148
mp 736 1226 1226
intro 5150
intro 5151
mp 835 1226 5152
intro 5153
dne 5154
mp 736 5149 5155
intro 5156
mp 833 1226 1226
intro 5158
intro 5159
mp 835 1226 5160
intro 5161
dne 5162
mp 833 5157 5163
intro 5164
mp 836 1226 1226
intro 5166
intro 5167
mp 838 1226 5168
intro 5169
dne 5170
mp 836 5165 5171
intro 5172
mp 838 1226 4037
intro 5174
dne 5175
mp 232 5173 5176
intro 5177
mp 839 5178 1226
mp 4341 1226 5179
intro 5180
gen 5181
mp 841 1226 5182
intro 5183
dne 5184
mp 4314 1226 5185
intro 5186
gen 5187
mp 844 1226 5188
intro 5189
dne 5190
intro 5191
gen 5192
gen 5193
gen 5194
mp 888 4287 5195
intro 5196
* 356 576
s 5198
= 7 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 5
= 747 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
imp 5212 89
all 5213
imp 789 89
all 5215
imp 5216 89
= 1306 244
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 242 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
all 5227
spec 393 569 1226
spec 5228 252 5229
spec 5217 5 5230
= 169 5199
imp 5232 89
all 5233
imp 5234 89
+ 5204 17
= 747 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
* 618 747
s 5244
= 7 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 5
= 780 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
* 618 569
s 5259
= 169 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 17
= 576 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
= 7 5260
imp 5274 89
all 5275
imp 5276 89
+ 5265 5
= 576 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 104
imp 5273 5286
* 620 576
s 5288
= 169 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 17
= 747 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
= 7 5289
imp 5303 89
all 5304
imp 5305 89
+ 5294 5
= 747 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 104
imp 5302 5315
all 5316
* 356 747
s 5318
= 169 5319
imp 5320 89
all 5321
imp 5322 89
* 1 5319
+ 5324 17
= 780 5325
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
= 780 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 104
imp 5332 5345
all 5346
all 5347
= 1306 519
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 517 5353
imp 5354 89
= 1306 674
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 673 5360
imp 5361 89
imp 5362 104
imp 5355 5363
all 5364
all 5365
all 5366
spec 687 252 1226
spec 5367 127 5368
spec 5348 17 5369
spec 5317 1 5370
spec 5287 5 5371
= 722 127
imp 5373 89
all 5374
imp 5375 89
= 619 252
imp 5377 89
all 5378
imp 5379 89
imp 5258 5285
imp 5380 5381
imp 740 4715
all 5383
spec 5384 17 1226
spec 5382 1 5385
mp 5376 5386 1226
mp 5212 5387 1226
mp 3736 5372 5388
mp 3925 5389 1226
subst 5258 1 5 5390 1226
mp 5243 1226 5391
intro 5392
gen 5393
mp 5214 5231 5394
intro 5395
dne 5396
intro 5397
intro 5398
intro 5399
gen 5400
gen 5401
gen 5402
gen 5403
gen 5404
gen 5405
gen 5406
mp 814 5197 5407
intro 5408
imp 421 341
imp 302 5410
all 5411
+ 252 17
+ 5413 1
= 5414 5
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 89
imp 302 5422
imp 5423 89
imp 5424 89
all 5425
+ 569 112
+ 5427 1
= 5428 5
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 344 5433
imp 5434 89
imp 5435 89
imp 302 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
spec 354 113 1226
spec 5441 5 5442
imp 789 251
imp 968 5444
all 5445
all 5446
imp 5447 89
imp 1038 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 756 707
imp 740 5457
all 5458
all 5459
imp 5460 89
all 5461
= 2812 5
imp 5463 89
all 5464
imp 5465 89
= 8 252
imp 5467 89
all 5468
imp 5469 89
imp 5470 341
imp 302 5471
all 5472
= 2824 5
imp 5474 89
all 5475
imp 5476 89
imp 789 707
imp 968 5478
all 5479
all 5480
imp 5481 89
all 5482
imp 5483 89
imp 5477 5484
imp 5473 5485
imp 302 5486
= 3775 5
imp 5488 89
all 5489
imp 5490 89
imp 4714 707
imp 568 5492
all 5493
all 5494
imp 5495 89
all 5496
imp 5497 89
imp 5491 5498
imp 344 5499
imp 302 5500
all 5501
= 1372 578
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 575 5507
imp 5508 89
imp 5509 707
imp 568 5510
all 5511
all 5512
imp 5513 89
all 5514
imp 5515 89
imp 3788 5516
imp 344 5517
imp 302 5518
all 5519
all 5520
spec 720 127 1226
spec 5521 112 5522
spec 5502 17 5523
spec 5487 1 5524
mp 302 5525 1226
mp 5412 5526 1226
= 2812 5413
imp 5528 89
all 5529
imp 5530 89
= 2824 5427
imp 5532 89
all 5533
imp 5534 89
imp 5432 5477
imp 5535 5536
= 3775 17
imp 5538 89
all 5539
imp 5540 89
imp 108 5491
imp 5541 5542
all 5543
spec 125 127 1226
spec 5544 2884 5545
spec 5537 1 5546
= 2884 2884
spec 5529 5 1226
refl 2884
law 5550
mp 5548 5549 5551
intro 5552
mp 5531 5547 5553
mp 5418 5554 1226
mp 5466 5527 5555
imp 4714 251
imp 1474 5557
all 5558
all 5559
imp 5560 89
imp 1492 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
s 1987
= 619 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 127
= 5 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
= 127 4347
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 4345 5588
imp 5589 89
= 112 4347
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 4345 5595
imp 5596 89
imp 5590 5597
imp 968 5598
all 5599
all 5600
imp 5601 89
imp 5583 5602
imp 5603 89
imp 5604 89
all 5605
imp 5470 473
imp 302 5607
all 5608
= 8 569
imp 5610 89
all 5611
imp 5612 89
imp 5613 554
imp 302 5614
all 5615
* 846 127
s 5617
= 169 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 17
= 5 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
= 252 578
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 575 5636
imp 5637 89
imp 5638 592
imp 1474 5639
all 5640
all 5641
imp 5642 89
imp 5631 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 337 5648
imp 5616 5649
imp 550 5650
imp 337 425
imp 302 5652
all 5653
= 5 3918
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 3917 5659
imp 5660 89
= 569 749
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 746 5666
imp 5667 89
= 112 749
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 746 5673
imp 5674 89
imp 5668 5675
imp 568 5676
all 5677
all 5678
imp 5679 89
imp 5661 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 421 5685
imp 5654 5686
imp 417 5687
all 5688
spec 608 1 1226
spec 607 5 5690
spec 5689 112 5691
spec 5651 17 5692
mp 298 5693 1226
mp 5609 5694 1226
= 5428 17
imp 5696 89
all 5697
imp 5698 89
= 113 5427
imp 5700 89
all 5701
imp 5702 89
+ 576 127
= 128 5704
imp 5705 89
all 5706
imp 5707 89
+ 5704 1
= 5709 5
imp 5710 89
all 5711
imp 5712 89
imp 5713 692
imp 5708 5714
= 2812 17
imp 5716 89
all 5717
imp 5718 89
imp 108 5466
imp 5719 5720
all 5721
spec 125 17 1226
spec 5722 5413 5723
spec 5715 5 5724
+ 17 252
= 5726 5413
spec 5701 252 1226
spec 2836 252 2837
mp 5727 5728 5729
intro 5730
mp 5703 5725 5731
mp 5699 5732 1226
mp 117 5695 5733
= 1683 1181
imp 5735 89
all 5736
imp 5737 89
+ 1186 569
= 17 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5738 5744
imp 5745 89
imp 4737 251
imp 1159 5747
all 5748
all 5749
imp 5750 89
imp 5746 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
spec 5757 1 1226
imp 789 5597
imp 968 5761
all 5762
all 5763
imp 5764 89
imp 5583 5765
imp 5766 89
spec 5564 17 1226
mp 5583 1226 1226
= 252 4636
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 4634 5774
imp 5775 89
= 127 4636
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 4634 5781
imp 5782 89
imp 5776 5783
imp 3783 5784
= 252 749
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 746 5790
imp 5791 89
imp 5668 5792
imp 1159 5793
all 5794
spec 5795 5 1226
spec 5785 1 5796
mp 968 5797 1226
* 356 780
s 5799
= 7 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 5
= 1306 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
imp 5813 5776
imp 3783 5814
imp 4737 5668
imp 1159 5816
all 5817
spec 5818 5 1226
spec 5815 1 5819
mp 968 5820 1226
mp 789 5821 1226
mp 5590 5798 5822
intro 5823
intro 5824
gen 5825
gen 5826
mp 5764 5769 5827
intro 5828
mp 5767 5768 5829
intro 5830
mp 5566 5760 5831
intro 5832
intro 5833
mp 5601 1226 1226
intro 5835
intro 5836
mp 5603 1226 5837
intro 5838
dne 5839
mp 5601 5834 5840
intro 5841
intro 5769
intro 5843
mp 5603 1226 5844
intro 5845
dne 5846
mp 5583 5842 5847
intro 5848
mp 5604 5849 1226
mp 5759 1226 5850
intro 5851
gen 5852
mp 5606 5734 5853
intro 5854
dne 5855
mp 5569 1226 5856
intro 5857
gen 5858
mp 5462 5556 5859
intro 5860
dne 5861
intro 5862
mp 5418 1226 1226
intro 5864
intro 5865
mp 5420 1226 5866
intro 5867
dne 5868
mp 5418 5863 5869
intro 5870
mp 5412 1226 1226
intro 5872
intro 5873
mp 5420 1226 5874
intro 5875
dne 5876
mp 5412 5871 5877
intro 5878
mp 5421 1226 1226
intro 5880
intro 5881
mp 5423 1226 5882
intro 5883
dne 5884
mp 5421 5879 5885
intro 5886
mp 302 1226 1226
intro 5888
intro 5889
mp 5423 1226 5890
intro 5891
dne 5892
mp 302 5887 5893
intro 5894
mp 5424 5895 1226
mp 5456 1226 5896
intro 5897
gen 5898
mp 5426 5443 5899
intro 5900
dne 5901
gen 5902
gen 5903
gen 5904
gen 5905
mp 773 5409 5906
intro 5907
= 169 127
imp 5909 89
all 5910
imp 5911 89
imp 756 5597
imp 5912 5913
all 5914
all 5915
imp 5916 89
all 5917
imp 5918 89
imp 337 5919
all 5920
= 25 17
imp 5922 89
all 5923
imp 5924 89
spec 5920 5 1226
spec 92 5 1226
mp 5925 5926 5927
intro 5928
= 169 618
imp 5930 89
all 5931
imp 5932 89
imp 5933 5913
all 5934
all 5935
imp 5936 89
all 5937
imp 5938 89
imp 480 5939
imp 5920 5940
all 5941
= 2 17
imp 5943 89
all 5944
imp 5945 89
imp 236 708
all 5947
all 5948
imp 5949 89
all 5950
imp 5951 89
imp 5946 5952
ind 5920
= 0 244
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 242 5959
imp 5960 89
imp 4354 5961
imp 236 5962
all 5963
all 5964
spec 5950 0 1226
= 169 17
imp 5967 89
all 5968
imp 5969 89
spec 181 5 1226
= 722 0
imp 5972 89
all 5973
imp 5974 89
imp 97 3792
imp 5975 5976
spec 3805 0 3806
spec 5977 5 5978
mp 236 5979 1226
spec 97 5 1226
mp 5946 5980 5981
mp 5970 5971 5982
intro 5983
dne 5984
intro 5985
intro 5986
gen 5987
gen 5988
mp 5965 5966 5989
intro 5990
intro 5991
mp 5953 5954 5992
mp 337 1226 1226
= 169 620
imp 5995 89
all 5996
imp 5997 89
imp 789 592
imp 5998 5999
all 6000
all 6001
imp 6002 89
all 6003
imp 6004 89
imp 4643 89
all 6006
imp 756 89
all 6008
imp 6009 89
= 780 244
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 242 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
all 6020
spec 393 252 1226
spec 6021 127 6022
spec 6010 5 6023
imp 4714 5675
imp 850 6025
all 6026
all 6027
imp 6028 89
all 6029
imp 6030 89
* 618 252
s 6032
= 169 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 17
= 5 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
imp 5792 5675
imp 740 6047
all 6048
all 6049
imp 6050 89
imp 6046 6051
imp 6052 89
imp 6053 89
all 6054
= 289 252
imp 6056 89
all 6057
imp 6058 89
= 59 569
imp 6060 89
all 6061
imp 6062 89
imp 5470 6063
imp 302 6064
all 6065
* 620 569
s 6067
= 169 6068
imp 6069 89
all 6070
imp 6071 89
* 1 6068
+ 6073 17
= 5 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6072 6079
imp 6080 89
= 569 782
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 779 6086
imp 6087 89
= 112 782
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 779 6093
imp 6094 89
imp 6088 6095
imp 968 6096
all 6097
all 6098
imp 6099 89
imp 6081 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 5470 6105
imp 6066 6106
imp 6059 6107
= 289 569
imp 6109 89
all 6110
imp 6111 89
= 59 576
imp 6113 89
all 6114
imp 6115 89
imp 337 6116
imp 302 6117
all 6118
= 5 5236
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 5235 6124
imp 6125 89
= 576 4707
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 4705 6131
imp 6132 89
= 112 4707
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 4705 6138
imp 6139 89
imp 6133 6140
imp 568 6141
all 6142
all 6143
imp 6144 89
imp 6126 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 5613 6150
imp 6119 6151
imp 6112 6152
all 6153
= 747 578
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 575 6159
imp 6160 89
imp 6161 592
imp 568 6162
all 6163
all 6164
imp 6165 89
imp 564 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 337 6171
imp 557 6172
imp 550 6173
all 6174
all 6175
spec 608 5 1226
spec 6176 112 6177
spec 6154 17 6178
spec 6108 1 6179
mp 417 6180 1226
= 8 576
imp 6182 89
all 6183
imp 6184 89
imp 6185 6063
imp 302 6186
spec 6187 1 1226
mp 302 6188 1226
= 128 569
imp 6190 89
all 6191
imp 6192 89
= 25 252
imp 6194 89
all 6195
imp 6196 89
imp 5466 108
imp 6197 6198
spec 125 1 1226
spec 124 112 6200
spec 6199 252 6201
mp 421 6202 1226
mp 6193 6203 1226
mp 5613 6189 6204
intro 6205
intro 6206
gen 6207
mp 428 6181 6208
= 3775 127
imp 6210 89
all 6211
imp 6212 89
imp 3788 108
imp 4856 6214
spec 124 569 6200
spec 6215 112 6216
* 618 576
s 6218
= 7 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 5
= 747 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
= 8 747
imp 6233 89
all 6234
imp 6235 89
imp 6232 6236
= 8 780
imp 6238 89
all 6239
imp 6240 89
imp 789 6241
all 6242
= 8 1306
imp 6244 89
all 6245
imp 6246 89
imp 5224 6247
all 6248
all 6249
spec 613 569 1226
spec 6250 252 6251
spec 6243 17 6252
spec 6237 1 6253
mp 4643 6254 1226
mp 6185 6217 6255
mp 6213 6256 1226
mp 421 6209 6257
imp 4737 6095
imp 1815 6259
all 6260
all 6261
imp 6262 89
all 6263
imp 6264 89
spec 6263 1 1226
= 5 252
imp 6267 89
= 722 576
imp 6269 89
all 6270
imp 6271 89
= 569 5337
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 5336 6277
imp 6278 89
= 127 5337
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 5336 6284
imp 6285 89
imp 6279 6286
imp 6272 6287
= 252 4707
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 4705 6293
imp 6294 89
imp 6133 6295
imp 1474 6296
all 6297
spec 6298 5 1226
spec 6288 1 6299
mp 740 6300 1226
* 356 1306
s 6302
= 7 6303
imp 6304 89
all 6305
imp 6306 89
* 1 6303
+ 6308 5
= 1372 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6307 6314
imp 6315 89
imp 6316 6279
imp 6272 6317
imp 4761 6133
imp 1474 6319
all 6320
spec 6321 5 1226
spec 6318 1 6322
mp 740 6323 1226
mp 4714 6324 1226
mp 5792 6301 6325
intro 6326
= 25 569
imp 6328 89
all 6329
imp 6330 89
spec 4859 252 4860
spec 4866 252 4867
mp 850 6333 1226
mp 6331 6332 6334
mp 6268 6335 1226
mp 740 6327 6336
mp 5675 1226 6337
intro 6338
* 6 747
s 6340
= 169 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 17
= 127 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
subst 1244 5 252 1226 1677
* 846 780
s 6356
= 7 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 5
= 1306 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
* 1179 747
s 6371
= 7 6372
imp 6373 89
all 6374
imp 6375 89
* 1 6372
+ 6377 5
= 127 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
= 619 6357
imp 6386 89
all 6387
imp 6388 89
+ 6362 127
= 1306 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6389 6395
imp 6396 89
* 1179 1306
s 6398
= 1315 6399
imp 6400 89
all 6401
imp 6402 89
* 1 6399
+ 6404 252
= 1372 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 6403 6410
imp 6411 89
= 7 6399
imp 6413 89
all 6414
imp 6415 89
+ 6404 5
= 1372 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6416 6422
imp 6423 89
imp 6424 3409
imp 6412 6425
* 1579 1372
s 6427
= 169 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 17
= 1607 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
= 7 6428
imp 6442 89
all 6443
imp 6444 89
+ 6433 5
= 1607 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
imp 6453 104
imp 6441 6454
all 6455
* 356 1607
s 6457
= 169 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 17
= 4792 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
= 7 6458
imp 6472 89
all 6473
imp 6474 89
+ 6463 5
= 4792 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6483 104
imp 6471 6484
all 6485
all 6486
= 4813 519
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 517 6492
imp 6493 89
= 4813 674
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 673 6499
imp 6500 89
imp 6501 104
imp 6494 6502
all 6503
all 6504
all 6505
spec 687 780 1226
spec 6506 747 6507
spec 6487 252 6508
spec 6456 112 6509
spec 6426 1 6510
mp 6397 6511 1226
mp 6370 6512 1226
subst 6385 112 1 6513 1226
intro 6514
* 6 1306
s 6516
= 169 6517
imp 6518 89
all 6519
imp 6520 89
* 1 6517
+ 6522 17
= 1372 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6521 6528
imp 6529 89
= 1 569
refl 252
law 6532
subst 6531 252 5 6355 6533
subst 6530 5 252 6534 1226
mp 6370 6515 6535
subst 6354 252 5 6355 6536
mp 5675 1226 6537
intro 6538
mp 6268 6339 6539
intro 6540
dne 6541
intro 6542
intro 6543
gen 6544
gen 6545
mp 6028 6266 6546
intro 6547
intro 6548
mp 6050 1226 1226
intro 6550
intro 6551
mp 6052 1226 6552
intro 6553
dne 6554
mp 6050 6549 6555
intro 6556
mp 6046 1226 1226
intro 6558
intro 6559
mp 6052 1226 6560
intro 6561
dne 6562
mp 6046 6557 6563
intro 6564
mp 6053 6565 1226
mp 6265 1226 6566
intro 6567
gen 6568
mp 6055 6258 6569
intro 6570
dne 6571
mp 6031 1226 6572
intro 6573
gen 6574
mp 6007 6024 6575
intro 6576
dne 6577
mp 6005 1226 6578
intro 6579
gen 6580
mp 5918 5994 6581
intro 6582
dne 6583
intro 6584
= 25 168
imp 6586 89
all 6587
imp 6588 89
imp 186 108
imp 6589 6590
spec 124 193 6200
spec 6591 17 6592
spec 102 1 1226
mp 102 6593 6594
mp 480 6595 1226
mp 337 6585 6596
intro 6597
intro 6598
gen 6599
mp 5942 5993 6600
mp 5921 5929 6601
intro 6602
intro 6603
intro 6604
gen 6605
gen 6606
gen 6607
gen 6608
mp 721 5908 6609
intro 6610
+ 527 5
= 6612 252
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 673 6617
imp 6618 89
+ 527 17
= 6620 252
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 517 6625
imp 6626 89
= 722 6033
imp 6628 89
all 6629
imp 6630 89
* 6033 1
+ 6632 112
= 6633 569
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
= 7 6033
imp 6641 89
all 6642
imp 6643 89
+ 6632 5
= 6645 569
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 1369
imp 6640 6653
* 6068 1
+ 6655 17
= 6656 576
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6072 6661
imp 6662 89
= 7 6068
imp 6664 89
all 6665
imp 6666 89
+ 6655 5
= 6668 576
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6667 6673
imp 6674 89
imp 6675 104
imp 6663 6676
all 6677
= 644 747
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 643 6683
imp 6684 89
= 362 747
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 360 6690
imp 6691 89
imp 6692 104
imp 6685 6693
all 6694
all 6695
spec 663 127 1226
spec 6696 237 6697
spec 6678 5 6698
spec 6654 1 6699
+ 6038 5
= 569 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6644 6706
imp 6707 89
imp 6708 6652
* 571 1
+ 6710 5
= 6711 576
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 575 6716
imp 6717 89
imp 585 6718
all 6719
= 747 244
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 242 6725
imp 6726 89
= 376 747
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 242 6732
imp 6733 89
imp 6727 6734
all 6735
all 6736
spec 668 127 1226
spec 6737 112 6738
spec 6720 17 6739
spec 6709 5 6740
mp 526 6741 1226
mp 6627 6700 6742
spec 6709 1 6740
mp 681 6744 1226
mp 6619 6743 6745
intro 6746
intro 6747
gen 6748
gen 6749
gen 6750
gen 6751
gen 6752
mp 688 6611 6753
intro 6754
mp 242 1226 1226
intro 6756
intro 6757
mp 250 1226 6758
intro 6759
dne 6760
mp 242 1226 6761
mp 248 1226 1226
intro 6763
intro 6764
mp 250 1226 6765
intro 6766
dne 6767
spec 6622 1 1226
* 485 5
+ 6770 17
= 6771 1
= 1 252
refl 127
law 6774
subst 6773 127 244 1226 6775
= 6771 42
= 527 518
spec 66 238 1226
spec 6778 1 6779
refl 376
law 6781
subst 6777 375 243 6780 6782
subst 6772 244 127 6776 6783
mp 377 6769 6784
intro 6785
mp 6624 1226 6786
intro 6787
gen 6788
mp 247 6768 6789
intro 6790
dne 6791
mp 380 6762 6792
intro 6793
intro 6794
gen 6795
gen 6796
gen 6797
gen 6798
mp 669 6755 6799
intro 6800
imp 630 89
all 6802
+ 625 17
= 626 6804
= 2242 2835
= 127 112
imp 6806 6807
= 2813 13
= 252 5
imp 6809 6810
all 6811
spec 46 112 1226
spec 6812 17 6813
spec 6808 625 6814
+ 3594 127
= 6816 1
= 569 1
* 620 1
+ 6819 112
+ 3594 112
= 6820 6821
imp 337 1369
imp 121 6823
spec 214 5 1226
spec 6824 1 6825
= 722 620
imp 6827 89
all 6828
imp 6829 89
= 619 846
imp 6831 89
all 6832
imp 6833 89
+ 988 112
= 6835 569
+ 6819 127
= 6837 569
imp 6838 204
imp 6836 6839
imp 6834 6840
= 1315 1179
imp 6842 89
all 6843
imp 6844 89
+ 1478 127
= 6846 576
* 846 1
+ 6848 252
= 6849 576
imp 6850 204
imp 6847 6851
imp 6845 6852
all 6853
= 1683 1579
imp 6855 89
all 6856
imp 6857 89
+ 1180 252
= 6859 747
* 1179 1
+ 6861 17
= 6862 747
imp 6863 204
imp 6860 6864
imp 6858 6865
all 6866
all 6867
= 619 1716
imp 6869 89
all 6870
imp 6871 89
+ 1580 112
= 6873 780
* 1579 1
+ 6875 17
= 6876 780
imp 6877 204
imp 6874 6878
imp 6872 6879
all 6880
all 6881
all 6882
= 626 1306
= 629 1306
imp 6885 204
imp 6884 6886
imp 624 6887
all 6888
all 6889
all 6890
all 6891
spec 638 252 1226
spec 6892 127 6893
spec 6883 17 6894
spec 6868 112 6895
spec 6854 1 6896
spec 6841 5 6897
mp 6830 6898 1226
mp 630 6899 1226
mp 627 6900 1226
mp 108 6826 6901
= 1315 846
imp 6903 89
all 6904
imp 6905 89
= 6816 569
= 6820 569
imp 6908 337
imp 6907 6909
imp 6906 6910
= 1683 1179
imp 6912 89
all 6913
imp 6914 89
+ 1478 252
= 6916 576
+ 6848 127
= 6918 576
imp 6919 204
imp 6917 6920
imp 6915 6921
all 6922
= 1688 1579
imp 6924 89
all 6925
imp 6926 89
+ 1180 569
= 6928 747
imp 6929 6864
imp 6927 6930
all 6931
all 6932
spec 6883 112 6894
spec 6933 17 6934
spec 6923 5 6935
spec 6911 1 6936
mp 624 6937 1226
mp 627 6938 1226
mp 630 6939 1226
mp 204 6902 6940
subst 1244 5 1 6941 1677
subst 1785 1 5 6942 1805
refl 6804
law 6944
subst 6822 5 1 6943 6945
= 1 6835
refl 629
law 6948
subst 6947 629 252 1226 6949
subst 6818 629 6804 6946 6950
subst 6817 252 6804 6951 1226
mp 6805 6815 6952
mp 3408 1226 6953
intro 6954
gen 6955
mp 6803 1226 6956
intro 6957
dne 6958
mp 37 1226 6959
intro 6960
gen 6961
mp 647 1226 6962
intro 6963
dne 6964
intro 6965
mp 655 1226 1226
intro 6967
intro 6968
mp 657 1226 6969
intro 6970
dne 6971
mp 655 6966 6972
intro 6973
mp 360 1226 1226
intro 6975
intro 6976
mp 657 1226 6977
intro 6978
dne 6979
mp 360 6974 6980
intro 6981
mp 658 6982 1226
intro 6983
mp 648 1226 1226
intro 6985
intro 6986
mp 650 1226 6987
intro 6988
dne 6989
mp 648 6984 6990
intro 6991
mp 643 1226 1226
intro 6993
intro 6994
mp 650 1226 6995
intro 6996
dne 6997
mp 643 6992 6998
intro 6999
mp 651 7000 1226
intro 7001
intro 7002
gen 7003
gen 7004
gen 7005
gen 7006
mp 664 6801 7007
intro 7008
s 6816
+ 7010 1
= 7011 6816
imp 7012 89
all 7013
imp 7014 89
spec 181 626 1226
+ 6835 1
= 7017 6816
imp 7018 89
all 7019
imp 7020 89
= 7011 6835
imp 7022 89
all 7023
imp 7024 89
+ 3963 252
s 7026
+ 7027 1
+ 2298 127
= 7028 7029
imp 7030 89
all 7031
imp 7032 89
+ 7029 1
= 7034 5
imp 7035 89
all 7036
imp 7037 89
= 7028 5
imp 7039 89
all 7040
imp 7041 89
imp 7038 7042
imp 7033 7043
* 1179 127
+ 7045 569
s 7046
+ 7047 1
= 7048 17
imp 7049 89
all 7050
imp 7051 89
= 7048 5
imp 7053 89
all 7054
imp 7055 89
imp 108 7056
imp 7052 7057
all 7058
s 626
spec 125 7060 1226
spec 7059 629 7061
spec 7044 626 7062
+ 3594 620
+ 7064 1
= 7065 6835
imp 7066 89
all 7067
imp 7068 89
= 7011 7064
imp 7070 89
all 7071
imp 7072 89
+ 3963 846
= 7028 7074
imp 7075 89
all 7076
imp 7077 89
+ 7074 1
= 7079 5
imp 7080 89
all 7081
imp 7082 89
imp 7083 7042
imp 7078 7084
+ 625 618
spec 7059 7086 7061
spec 7085 629 7087
+ 3594 618
+ 7089 1
= 7090 7064
imp 7091 89
all 7092
imp 7093 89
= 7011 7089
imp 7095 89
all 7096
imp 7097 89
+ 3963 620
= 7028 7099
imp 7100 89
all 7101
imp 7102 89
+ 7099 1
= 7104 5
imp 7105 89
all 7106
imp 7107 89
imp 7108 7042
imp 7103 7109
+ 625 356
spec 7059 7111 7061
spec 7110 7086 7112
= 7060 7111
= 7010 1
imp 7115 7042
spec 110 7060 1226
spec 7116 7111 7117
= 1 7089
addS 625 112
law 7120
refl 7111
law 7122
subst 7119 7111 7060 7121 7123
mp 7114 7118 7124
mp 7098 7113 7125
+ 3594 1
= 7127 3594
imp 7128 89
all 7129
imp 7130 89
+ 3963 1
= 7132 3963
imp 7133 89
all 7134
imp 7135 89
= 1315 5
imp 7137 89
all 7138
imp 7139 89
+ 3963 5
= 7104 7141
imp 7142 89
all 7143
imp 7144 89
imp 7140 7145
imp 7136 7146
+ 7045 1
= 7148 7045
imp 7149 89
all 7150
imp 7151 89
+ 7045 17
+ 7153 1
+ 7045 5
= 7154 7155
imp 7156 89
all 7157
imp 7158 89
imp 108 7159
imp 7152 7160
all 7161
+ 5038 1
= 7163 112
imp 7164 89
all 7165
imp 7166 89
+ 5038 17
+ 7168 1
= 7169 135
imp 7170 89
all 7171
imp 7172 89
imp 108 7173
imp 7167 7174
all 7175
all 7176
spec 144 625 1226
spec 7177 625 7178
spec 7162 356 7179
spec 7147 618 7180
spec 92 625 1226
mp 7131 7181 7182
mp 624 7183 1226
mp 7094 7126 7184
mp 7073 7088 7185
+ 988 1
= 7187 6835
imp 7188 89
all 7189
imp 7190 89
= 7065 988
imp 7192 89
all 7193
imp 7194 89
= 7079 2298
imp 7196 89
all 7197
imp 7198 89
= 2299 5
imp 7200 89
all 7201
imp 7202 89
imp 7203 7083
imp 7199 7204
+ 7045 1179
+ 7206 1
= 7207 17
imp 7208 89
all 7209
imp 7210 89
= 7207 5
imp 7212 89
all 7213
imp 7214 89
imp 108 7215
imp 7211 7216
all 7217
spec 125 7086 1226
spec 7218 628 7219
spec 7205 629 7220
* 620 168
+ 7222 1
= 7223 988
imp 7224 89
all 7225
imp 7226 89
= 7065 7222
imp 7228 89
all 7229
imp 7230 89
* 846 356
= 7079 7232
imp 7233 89
all 7234
imp 7235 89
+ 7232 1
= 7237 5
imp 7238 89
all 7239
imp 7240 89
imp 7241 7083
imp 7236 7242
* 618 6
spec 7218 7244 7219
spec 7243 628 7245
= 7086 7244
= 7064 1
imp 7248 7083
spec 110 7086 1226
spec 7249 7244 7250
= 1 7222
mulS 618 5
law 7253
refl 7244
law 7255
subst 7252 7244 7086 7254 7256
mp 7247 7251 7257
mp 7231 7246 7258
= 7237 1478
imp 7260 89
all 7261
imp 7262 89
imp 3792 7263
imp 3962 7264
= 1688 1179
imp 7266 89
all 7267
imp 7268 89
= 2313 1180
imp 7270 89
all 7271
imp 7272 89
imp 108 7273
imp 7269 7274
all 7275
* 1579 17
+ 7277 1
= 7278 148
imp 7279 89
all 7280
imp 7281 89
imp 108 7282
imp 1704 7283
all 7284
all 7285
spec 157 618 1226
spec 7286 618 7287
spec 7276 6 7288
spec 7265 1 7289
mp 3958 7290 3996
mp 186 7291 1226
mp 7227 7259 7292
mp 7195 7221 7293
= 629 629
spec 7189 17 1226
mp 7295 7296 6949
intro 7297
mp 7191 7294 7298
mp 7069 7186 7299
mp 7025 7063 7300
= 629 626
= 6835 1
imp 7303 7038
spec 110 629 1226
spec 7304 626 7305
= 1 6816
refl 626
law 7308
subst 7307 626 252 1226 7309
subst 7303 252 626 7310 1226
mp 7302 7306 7311
mp 7021 7301 7312
mp 7015 7016 7313
intro 7314
imp 204 89
spec 616 1 1226
spec 615 5 7317
mp 7316 7318 1226
mp 186 7315 7319
intro 7320
dne 7321
intro 7322
intro 7323
intro 7324
gen 7325
gen 7326
gen 7327
gen 7328
gen 7329
gen 7330
mp 639 7009 7331
intro 7332
imp 1785 89
spec 210 1 1226
spec 209 5 7335
imp 345 337
spec 206 5 1226
spec 7337 1 7338
mp 200 7339 1226
mp 204 7336 7340
imp 1369 121
spec 110 5 1226
spec 7342 1 7343
subst 1785 1 5 1226 1805
mp 104 7344 7345
mp 108 1226 7346
intro 7347
mp 7334 7341 7348
intro 7349
gen 7350
gen 7351
mp 617 7333 7352
intro 7353
+ 5 243
= 7355 127
spec 6195 243 1226
* 5 485
+ 17 7358
= 7359 1
= 25 42
spec 15 5 1226
spec 7361 243 7362
subst 7360 244 127 6776 7363
mp 7356 7357 7364
intro 7365
mp 6197 1226 7366
intro 7367
gen 7368
mp 247 6768 7369
intro 7370
dne 7371
intro 7372
gen 7373
gen 7374
gen 7375
gen 7376
mp 614 7354 7377
intro 7378
= 7 127
imp 7380 89
all 7381
imp 7382 89
* 6 252
s 7384
* 7385 1
* 6033 17
s 7387
= 7386 7388
imp 7389 89
all 7390
imp 7391 89
imp 7383 7392
all 7393
imp 7394 89
all 7395
imp 204 425
imp 302 7397
all 7398
* 6 569
s 7400
* 7401 1
* 4630 17
s 7403
= 7402 7404
imp 7405 89
all 7406
imp 7407 89
imp 480 7408
all 7409
imp 7410 89
all 7411
imp 7412 89
imp 7399 7413
imp 417 7414
spec 499 17 1226
spec 7415 5 7416
mp 550 7417 1226
mp 557 7418 1226
+ 6038 112
= 5 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 6631 7425
imp 7426 89
imp 756 5675
imp 740 7428
all 7429
all 7430
imp 7431 89
imp 7427 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
s 6770
* 484 252
+ 7439 17
* 7438 7440
+ 252 7441
= 7442 519
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 517 7447
imp 7448 89
* 6068 112
s 7450
* 6067 576
+ 7452 127
* 7451 7453
+ 576 7454
= 7455 578
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 575 7460
imp 7461 89
imp 585 7462
imp 568 7463
all 7464
all 7465
imp 7466 89
imp 7449 7467
imp 7468 89
s 375
* 237 127
+ 7471 5
* 7470 7472
+ 127 7473
spec 7435 7474 1226
= 25 484
imp 7476 89
all 7477
imp 7478 89
imp 121 4865
spec 175 5 1226
spec 7480 237 7481
= 128 484
imp 7483 89
all 7484
imp 7485 89
= 25 127
imp 7487 89
all 7488
imp 7489 89
= 113 252
imp 7491 89
all 7492
imp 7493 89
imp 5466 121
imp 7494 7495
= 128 17
imp 7497 89
all 7498
imp 7499 89
imp 108 692
imp 7500 7501
all 7502
spec 125 5 1226
spec 7503 112 7504
spec 7496 237 7505
mp 7490 7506 1226
+ 4528 1
= 7508 484
imp 7509 89
all 7510
imp 7511 89
= 128 4528
imp 7513 89
all 7514
imp 7515 89
* 51 252
= 2812 7517
imp 7518 89
all 7519
imp 7520 89
+ 7517 1
= 7522 5
imp 7523 89
all 7524
imp 7525 89
imp 7526 5466
imp 7521 7527
= 2824 17
imp 7529 89
all 7530
imp 7531 89
imp 108 5477
imp 7532 7533
all 7534
spec 125 112 1226
spec 7535 4091 7536
spec 7528 237 7537
= 112 4091
imp 3409 5466
spec 110 112 1226
spec 7540 4091 7541
= 1 4528
spec 56 112 1226
refl 4091
law 7545
subst 7543 4091 112 7544 7546
mp 7539 7542 7547
mp 7516 7538 7548
= 128 127
imp 7550 89
all 7551
imp 7552 89
= 289 356
imp 7554 89
all 7555
imp 7556 89
= 289 618
imp 7558 89
all 7559
imp 7560 89
= 7522 625
imp 7562 89
all 7563
imp 7564 89
imp 5466 7565
imp 7561 7566
= 289 620
imp 7568 89
all 7569
imp 7570 89
+ 2211 1
= 7572 988
imp 7573 89
all 7574
imp 7575 89
imp 108 7576
imp 7571 7577
all 7578
= 7572 148
imp 7580 89
all 7581
imp 7582 89
imp 108 7583
imp 550 7584
all 7585
all 7586
spec 157 51 1226
spec 7587 168 7588
spec 7579 112 7589
spec 7567 112 7590
spec 293 17 1226
mp 7557 7591 7592
spec 92 112 1226
mp 7553 7593 7594
mp 7512 7549 7595
mp 7486 7507 7596
mp 7479 7482 7597
mp 517 1226 7598
* 1 7472
+ 7600 127
* 7601 238
+ 7602 5
= 7474 7603
spec 7444 7601 1226
s 527
* 7606 7440
+ 252 7607
* 1 7440
+ 7609 252
* 7610 485
+ 7611 17
= 7608 7612
s 6632
* 6032 569
+ 7615 5
* 7614 7616
+ 569 7617
* 1 7616
+ 7619 569
* 7620 6033
+ 7621 5
= 7618 7622
all 7623
s 6655
* 6067 17
+ 7626 5
* 7625 7627
+ 17 7628
* 1 7627
+ 7630 17
* 7631 6068
+ 7632 5
= 7629 7633
all 7634
all 7635
spec 512 237 1226
spec 7636 127 7637
spec 7624 5 7638
spec 7613 1 7639
mp 7604 7605 7640
intro 7641
mp 7446 7599 7642
intro 7643
mp 7449 1226 7644
= 6710 7454
imp 7646 89
all 7647
imp 7648 89
* 5199 1
= 7650 5
imp 7651 89
all 7652
imp 7653 89
+ 747 5
= 7655 5236
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 5235 7660
imp 7661 89
imp 7654 7662
imp 5243 7663
+ 7615 112
* 7388 7665
= 169 5245
imp 7667 89
all 7668
imp 7669 89
+ 5250 17
= 780 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7670 7676
imp 7677 89
* 5245 1
= 7679 5
imp 7680 89
all 7681
imp 7682 89
+ 780 5
= 7684 7671
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7670 7689
imp 7690 89
imp 7683 7691
imp 7678 7692
all 7693
= 169 5800
imp 7695 89
all 7696
imp 7697 89
+ 5805 17
= 1306 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7698 7704
imp 7705 89
* 5800 1
= 7707 5
imp 7708 89
all 7709
imp 7710 89
+ 1306 5
= 7712 7699
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7698 7717
imp 7718 89
imp 7711 7719
imp 7706 7720
all 7721
all 7722
= 1372 519
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 517 7728
imp 7729 89
+ 1372 5
= 7731 519
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 517 7736
imp 7737 89
imp 531 7738
imp 7730 7739
all 7740
all 7741
all 7742
spec 545 569 1226
spec 7743 252 7744
spec 7723 5 7745
spec 7694 1 7746
spec 7664 7666 7747
mp 585 7748 1226
= 6710 7451
imp 7750 89
all 7751
imp 7752 89
* 846 576
s 7754
* 7755 127
s 7756
= 7650 7757
imp 7758 89
all 7759
imp 7760 89
* 7757 5
= 7650 7762
imp 7763 89
all 7764
imp 7765 89
imp 7761 7766
= 7679 17
imp 7768 89
all 7769
imp 7770 89
= 7679 69
imp 7772 89
all 7773
imp 7774 89
imp 7771 7775
all 7776
spec 322 7385 1226
spec 7777 7388 7778
spec 7767 7665 7779
= 7 569
imp 7781 89
all 7782
imp 7783 89
* 6 576
s 7785
* 7786 1
= 7787 7757
imp 7788 89
all 7789
imp 7790 89
imp 7784 7791
spec 7792 5 1226
mp 568 7793 1226
mp 7753 7780 7794
mp 7649 7749 7795
intro 7796
intro 7797
gen 7798
gen 7799
mp 7466 7645 7800
intro 7801
mp 7469 7475 7802
intro 7803
mp 7437 1226 7804
intro 7805
gen 7806
mp 7396 7419 7807
intro 7808
dne 7809
intro 7810
intro 7811
intro 7812
gen 7813
gen 7814
gen 7815
gen 7816
mp 609 7379 7817
intro 7818
mp 517 1226 1226
intro 7820
intro 7821
mp 525 1226 7822
intro 7823
dne 7824
mp 517 1226 7825
mp 523 1226 1226
intro 7827
intro 7828
mp 525 1226 7829
intro 7830
dne 7831
+ 569 17
= 7833 7420
imp 7834 89
all 7835
imp 7836 89
= 6632 17
imp 7838 89
all 7839
+ 576 112
+ 6073 127
= 7841 7842
imp 7843 89
all 7844
imp 7845 89
* 8 6033
+ 7847 112
= 7833 7848
spec 7844 8 1226
* 18 6068
+ 7851 127
= 2835 7852
* 5 6033
+ 7854 112
= 1 576
refl 569
law 7857
subst 7856 569 7855 1226 7858
* 17 6068
+ 7860 127
+ 7861 1
= 7862 7852
* 6068 5
= 1 7864
refl 6632
law 7866
subst 7865 6632 17 1226 7867
subst 3412 17 6632 7868 3420
+ 7861 7864
= 7870 1
* 127 252
* 1 7872
* 5 7872
+ 253 112
+ 7874 7875
+ 5 7876
+ 1927 7877
+ 7873 7878
+ 1 7879
= 1 7852
= 7852 1
+ 7874 253
+ 5 7883
+ 1927 7884
+ 7873 7885
+ 1 7886
+ 7887 112
* 252 569
* 5 7889
* 17 7889
+ 7891 3410
+ 17 7892
+ 894 7893
+ 7890 7894
+ 5 7895
+ 7896 127
= 7897 1
+ 7886 112
+ 1 7899
+ 7895 127
+ 5 7901
= 7902 8
= 7901 1
+ 7885 112
+ 7873 7905
+ 7894 127
+ 7890 7907
+ 7890 1
= 7908 7909
= 7907 1
+ 7884 112
+ 1927 7912
+ 7893 127
+ 894 7914
+ 894 1
= 7915 7916
= 7914 1
+ 7883 112
+ 5 7919
+ 7892 127
+ 17 7921
= 7922 25
+ 7892 1
+ 3410 1
+ 7891 7925
= 7924 7926
* 569 576
* 112 7928
+ 7929 5
+ 7930 1
+ 7929 8
= 7931 7932
all 7933
spec 23 7874 1226
spec 7934 253 7935
spec 7927 112 7936
refl 7920
law 7938
subst 7923 7919 7876 7937 7939
+ 7893 1
+ 17 7924
= 7941 7942
+ 112 8
= 159 7944
all 7945
spec 23 5 1226
spec 7946 7883 7947
spec 7943 112 7948
subst 7918 7920 7877 7940 7949
refl 7913
law 7951
subst 7917 7912 7877 7950 7952
+ 7894 1
+ 894 7941
= 7954 7955
* 17 576
+ 7957 5
+ 7958 1
+ 7957 8
= 7959 7960
all 7961
spec 23 1927 1226
spec 7962 7884 7963
spec 7956 112 7964
subst 7911 7913 7878 7953 7965
refl 7906
law 7967
subst 7910 7905 7878 7966 7968
+ 7895 1
+ 7890 7954
= 7970 7971
* 17 7928
+ 7973 5
+ 7974 1
+ 7973 8
= 7975 7976
all 7977
spec 23 7873 1226
spec 7978 7885 7979
spec 7972 112 7980
subst 7904 7906 7879 7969 7981
refl 7900
law 7983
subst 7903 7899 7879 7982 7984
+ 7896 1
+ 5 7970
= 7986 7987
spec 23 1 1226
spec 22 7886 7989
spec 7988 112 7990
subst 7898 7900 7880 7985 7991
= 7852 2242
= 7851 1
+ 7872 252
+ 51 7995
* 13 7996
+ 5 17
+ 7889 569
+ 51 7999
* 7998 8000
= 8001 1
+ 7873 1927
+ 1 8003
+ 8004 7884
+ 7890 894
+ 5 8006
+ 8007 7893
= 8008 1
+ 8003 7884
+ 1 8010
+ 8006 7893
+ 5 8012
= 8013 8
+ 8006 1
+ 7890 7916
= 8015 8016
spec 7978 1927 7979
spec 8017 7884 8018
refl 8011
law 8020
subst 8014 8010 7886 8019 8021
+ 8007 1
+ 5 8015
= 8023 8024
spec 22 8003 7989
spec 8025 7884 8026
subst 8009 8011 7887 8022 8027
* 1 7996
* 5 7996
+ 8029 8030
* 5 8000
* 17 8000
+ 8032 8033
= 8034 1
+ 8004 8030
+ 8007 8033
= 8037 8023
= 8033 1
* 5 51
* 5 7995
+ 8040 8041
* 17 51
* 17 7999
+ 8043 8044
= 8045 1
+ 5 8041
+ 17 8044
= 8048 25
+ 7889 1
* 17 8050
+ 7891 70
= 8051 8052
* 112 8
+ 148 311
= 8054 8055
all 8056
spec 74 5 1226
spec 8057 7872 8058
spec 8053 252 8059
refl 8047
law 8061
subst 8049 8041 7883 8060 8062
+ 1 8044
= 8045 8064
refl 8042
law 8066
subst 8065 8040 5 2491 8067
subst 8046 8047 7884 8063 8068
* 17 289
+ 8043 70
= 8070 8071
spec 8057 51 8058
spec 8072 7995 8073
subst 8039 8042 7884 8069 8074
refl 8036
law 8076
subst 8038 8030 7884 8075 8077
+ 1 8033
= 8034 8079
= 8032 1
* 1 7995
+ 52 8082
* 5 7999
+ 8040 8084
= 8085 1
+ 1 8082
+ 5 8084
= 8088 8
* 5 8050
+ 7890 59
= 8090 8091
spec 74 1 1226
spec 73 7872 8093
spec 8092 252 8094
refl 8087
law 8096
subst 8089 8082 8003 8095 8097
+ 1 8084
= 8085 8099
spec 53 1 1226
refl 8083
law 8102
subst 8100 52 1 8101 8103
subst 8086 8087 8004 8098 8104
* 5 289
+ 8040 59
= 8106 8107
spec 73 51 8093
spec 8108 7995 8109
subst 8081 8083 8004 8105 8110
refl 8031
law 8112
subst 8080 8029 8004 8111 8113
subst 8035 8036 8005 8078 8114
* 7998 1
+ 59 70
= 8116 8117
spec 80 1 1226
spec 79 5 8119
spec 8118 7996 8120
subst 8002 8031 8005 8115 8121
subst 8002 8005 7887 8028 8122
* 13 6033
* 7998 6068
= 8125 8116
= 6068 1
+ 7995 51
+ 7999 51
= 8129 1
+ 51 252
+ 7872 8131
+ 7889 289
+ 51 8050
= 8133 8134
+ 7928 8
+ 7928 1
+ 5 8137
= 8136 8138
all 8139
spec 34 7872 1226
spec 8140 51 8141
spec 8135 252 8142
+ 7872 2874
+ 569 51
+ 7889 8145
= 8146 8050
+ 1 569
= 2824 8148
spec 15 252 1226
spec 8149 51 8150
refl 8144
law 8152
subst 8147 2874 8131 8151 8153
+ 7999 1
+ 7889 2824
= 8155 8156
+ 7928 5
+ 8158 1
= 8159 8136
all 8160
spec 23 7872 1226
spec 8161 252 8162
spec 8157 51 8163
subst 8130 8144 8132 8154 8164
subst 8130 8132 7996 8143 8165
s 7995
= 1 8129
+ 7995 0
s 8169
+ 7999 0
s 8171
= 8172 193
add0 7995
law 8174
refl 8170
law 8176
subst 8173 8169 7995 8175 8177
addS 7995 0
law 8179
subst 8130 8170 8167 8178 8180
refl 8128
law 8182
subst 8168 8128 8167 8181 8183
= 6068 193
= 6067 1
* 2207 252
* 8131 569
= 8188 1
+ 252 7872
spec 8149 7872 8150
+ 7517 7872
* 51 569
+ 8193 7889
+ 1 7889
= 8194 8195
spec 56 252 1226
refl 8192
law 8198
subst 8196 7517 252 8197 8199
* 8131 1
* 252 1
+ 55 8202
= 8201 8203
spec 2234 127 2235
spec 8204 252 8205
subst 8189 8192 8190 8200 8206
subst 8189 8190 7995 8191 8207
= 6067 2581
= 620 1
= 1 2874
= 2874 1
= 2402 193
add0 127
law 8214
refl 2252
law 8216
subst 8213 2251 127 8215 8217
addS 127 0
law 8219
subst 8212 2252 618 8218 8220
refl 2246
law 8222
subst 8211 2246 618 8221 8223
subst 8210 2246 2207 2877 8224
refl 6032
law 8226
subst 8209 618 2207 8225 8227
subst 8186 8187 7995 8208 8228
refl 6033
law 8230
subst 8185 6032 7995 8229 8231
subst 8127 8167 8128 8184 8232
subst 8127 8128 7996 8166 8233
refl 8124
law 8235
subst 8126 6033 7996 8234 8236
= 7851 6073
spec 7361 1 7362
refl 7847
law 8240
subst 8238 8 13 8239 8241
subst 7994 8124 7997 8237 8242
subst 7994 7997 7887 8123 8243
refl 7848
law 8245
subst 7993 7847 7887 8244 8246
subst 7882 7888 7880 7992 8247
subst 7881 7848 7880 8248 8246
+ 7877 8004
+ 3410 127
+ 7891 8251
+ 17 8252
+ 8253 8007
= 8254 1
+ 1927 7876
+ 7873 8256
+ 1 8257
+ 5 8258
+ 894 8252
+ 7890 8260
+ 5 8261
+ 17 8262
= 8263 1
+ 5 8257
+ 1 8265
+ 17 8261
+ 5 8267
= 8268 8
= 8267 1
+ 5 8256
+ 7873 8271
+ 17 8260
+ 7890 8273
= 8274 7909
+ 17 7916
+ 894 25
= 8276 8277
+ 5 113
= 7944 8279
all 8280
spec 34 5 1226
spec 8281 1927 8282
spec 8278 7876 8283
refl 8272
law 8285
subst 8275 8271 7878 8284 8286
+ 17 7909
+ 7890 25
= 8288 8289
spec 8281 7873 8282
spec 8290 8256 8291
subst 8270 8272 7879 8287 8292
refl 8266
law 8294
subst 8269 8265 7879 8293 8295
spec 8281 1 8282
spec 32 8257 8297
subst 8264 8266 7880 8296 8298
+ 7876 8004
+ 5 8300
+ 8252 8007
+ 17 8302
= 8303 25
= 8302 1
+ 1927 7875
+ 7873 8306
+ 1 8307
+ 7874 8308
+ 894 8251
+ 7890 8310
+ 5 8311
+ 7891 8312
= 8313 1
+ 7874 8307
+ 1 8315
+ 7891 8311
+ 5 8317
= 8318 8
= 8317 1
+ 7874 8306
+ 7873 8321
+ 7891 8310
+ 7890 8323
= 8324 7909
+ 7891 7916
+ 7891 1
+ 894 8327
= 8326 8328
+ 7929 1
+ 5 8330
= 7932 8331
all 8332
spec 34 7874 1226
spec 8333 1927 8334
spec 8329 7875 8335
refl 8322
law 8337
subst 8325 8321 8256 8336 8338
+ 7891 7909
+ 7890 8327
= 8340 8341
spec 8333 7873 8334
spec 8342 8306 8343
subst 8320 8322 8257 8339 8344
refl 8316
law 8346
subst 8319 8315 8257 8345 8347
+ 7891 8
+ 5 8327
= 8349 8350
spec 8333 1 8334
spec 8351 8307 8352
subst 8314 8316 8258 8348 8353
+ 7875 8004
+ 7874 8355
+ 8251 8007
+ 7891 8357
= 8358 8327
= 8357 1
+ 1927 112
+ 7873 8361
+ 1 8362
+ 253 8363
+ 894 127
+ 7890 8365
+ 5 8366
+ 3410 8367
= 8368 1
+ 253 8362
+ 1 8370
+ 3410 8366
+ 5 8372
= 8373 8
= 8372 1
+ 253 8361
+ 7873 8376
+ 3410 8365
+ 7890 8378
= 8379 7909
+ 3410 7916
+ 894 7925
= 8381 8382
+ 4241 8
+ 4241 1
+ 5 8385
= 8384 8386
all 8387
spec 34 253 1226
spec 8388 1927 8389
spec 8383 112 8390
refl 8377
law 8392
subst 8380 8376 8306 8391 8393
+ 3410 7909
+ 7890 7925
= 8395 8396
spec 8388 7873 8389
spec 8397 8361 8398
subst 8375 8377 8307 8394 8399
refl 8371
law 8401
subst 8374 8370 8307 8400 8402
+ 3410 8
+ 5 7925
= 8404 8405
spec 8388 1 8389
spec 8406 8362 8407
subst 8369 8371 8308 8403 8408
+ 112 8004
+ 253 8410
+ 127 8007
+ 3410 8412
= 8413 7925
= 8412 1
+ 112 8003
+ 1 8416
+ 127 8006
+ 5 8418
= 8419 8
= 8418 1
+ 112 1927
+ 7873 8422
+ 127 894
+ 7890 8424
= 8425 7909
spec 2243 1927 2244
refl 8423
law 8428
subst 8426 8422 8361 8427 8429
+ 127 7909
+ 7890 128
= 8431 8432
+ 252 8
+ 5 2812
= 8434 8435
all 8436
spec 34 112 1226
spec 8437 7873 8438
spec 8433 1927 8439
subst 8421 8423 8362 8430 8440
refl 8417
law 8442
subst 8420 8416 8362 8441 8443
spec 8437 1 8438
spec 2868 8003 8445
subst 8415 8417 8363 8444 8446
refl 8411
law 8448
subst 8414 8410 8363 8447 8449
+ 8251 1
+ 3410 128
= 8451 8452
+ 4241 5
+ 8454 1
= 8455 8384
all 8456
spec 23 253 1226
spec 8457 112 8458
spec 8453 8004 8459
subst 8360 8411 8364 8450 8460
subst 8360 8364 8308 8409 8461
refl 8356
law 8463
subst 8359 8355 8308 8462 8464
+ 8252 1
+ 7891 8451
= 8466 8467
spec 7934 7875 7935
spec 8468 8004 8469
subst 8305 8356 8309 8465 8470
subst 8305 8309 8258 8354 8471
refl 8301
law 8473
subst 8304 8300 8258 8472 8474
+ 8253 1
+ 17 8466
= 8476 8477
spec 7946 7876 7947
spec 8478 8004 8479
subst 8255 8301 8259 8475 8480
subst 8255 8259 7880 8299 8481
+ 7877 6632
+ 8253 7864
= 8484 8476
= 7864 1
* 7996 1
* 8000 5
= 8488 1
* 7995 1
+ 55 8490
* 7999 5
+ 218 8492
= 8493 1
+ 1 8490
+ 5 8492
= 8496 8
= 8492 1
* 7872 1
+ 8499 8202
* 7889 5
* 569 5
+ 8501 8502
= 8503 1
+ 7873 8202
+ 7890 8502
= 8506 7909
* 569 1
= 8508 2581
spec 66 252 1226
spec 8509 1 8510
refl 8505
law 8512
subst 8507 8202 1927 8511 8513
+ 1 8502
= 8503 8515
= 8501 1
* 127 1927
* 252 894
= 8519 1
* 1874 252
* 253 1
* 5 8202
= 8522 8523
spec 85 127 2739
spec 8524 252 8525
* 2065 252
* 2300 569
= 8528 2581
= 8202 1927
spec 66 127 1226
spec 8530 1 8531
refl 8527
law 8533
subst 8529 2065 1874 8532 8534
= 1 8528
* 8502 1
* 569 59
= 8537 8538
all 8539
spec 86 127 1226
spec 8540 1 8541
spec 2753 252 8542
subst 8536 8527 8518 8543 8534
subst 8520 8527 8521 8535 8544
subst 8520 8521 7873 8526 8545
* 127 8202
* 252 8502
= 8548 8202
refl 8547
law 8550
subst 8549 8202 1927 8511 8551
* 7889 1
* 252 8508
= 8553 8554
spec 8540 252 8541
spec 8555 1 8556
subst 8517 8547 8518 8552 8557
subst 8517 8518 7873 8546 8558
refl 8500
law 8560
subst 8516 8499 7873 8559 8561
subst 8504 8505 8003 8514 8562
* 7999 1
+ 8553 8508
= 8564 8565
* 8158 1
* 7928 1
+ 8568 59
= 8567 8569
all 8570
spec 80 7872 1226
spec 8571 252 8572
spec 8566 1 8573
subst 8498 8500 8003 8563 8574
refl 8495
law 8576
subst 8497 8490 8003 8575 8577
+ 1 8492
= 8493 8579
spec 56 1 1226
refl 8491
law 8582
subst 8580 55 1 8581 8583
subst 8494 8495 8004 8578 8584
* 8000 1
+ 55 8564
= 8586 8587
spec 2234 7995 2235
spec 8588 1 8589
subst 8489 8491 8004 8585 8590
= 7864 64
subst 8592 6033 7996 8234 7867
subst 8486 8487 8004 8591 8593
refl 8483
law 8595
subst 8485 6632 8004 8594 8596
+ 1 7864
= 7870 8598
= 7861 1
= 7861 2242
= 7860 1
= 7860 70
refl 7854
law 8604
subst 8603 6033 7996 8234 8605
subst 8602 8030 7884 8075 8606
refl 7855
law 8608
subst 8601 7854 7884 8607 8609
subst 8600 7912 7877 7950 8610
+ 7855 6632
refl 8612
law 8613
subst 8599 7855 7877 8611 8614
subst 7871 8483 8250 8597 8615
subst 7871 8250 7880 8482 8616
subst 7871 7880 7848 8249 8617
subst 7863 6632 17 7869 8618
subst 7853 7855 569 7859 8619
mp 7849 7850 8620
intro 8621
mp 7846 1226 8622
intro 8623
gen 8624
mp 7840 1226 8625
intro 8626
dne 8627
mp 7837 1226 8628
intro 8629
gen 8630
mp 522 7832 8631
intro 8632
dne 8633
mp 536 7826 8634
intro 8635
intro 8636
intro 8637
gen 8638
gen 8639
gen 8640
gen 8641
gen 8642
mp 546 7819 8643
intro 8644
+ 1505 17
* 723 8646
+ 112 8647
= 8648 1
* 1 2052
* 17 112
* 1 8651
* 112 112
* 17 8653
* 1 8654
+ 17 8651
+ 5 8656
+ 8655 8657
+ 8652 8658
+ 8650 8659
+ 64 8660
* 5 8646
+ 8662 112
* 8663 618
+ 8664 17
= 1 8665
= 8665 1
+ 8655 8656
+ 8652 8668
+ 8650 8669
+ 64 8670
+ 8671 5
* 5 17
* 5 2057
* 112 127
* 5 8675
* 127 127
* 112 8677
* 5 8678
+ 112 8675
+ 8679 8680
+ 8676 8681
+ 8674 8682
+ 8673 8683
+ 8684 17
= 8685 1
+ 8670 5
+ 64 8687
+ 8683 17
+ 8673 8689
+ 8673 1
= 8690 8691
= 8689 1
+ 8669 5
+ 8650 8694
+ 8682 17
+ 8674 8696
+ 8674 1
= 8697 8698
= 8696 1
+ 8668 5
+ 8652 8701
+ 8681 17
+ 8676 8703
+ 8676 1
= 8704 8705
= 8703 1
+ 8656 5
+ 8655 8708
+ 8680 17
+ 8679 8710
+ 8679 1
= 8711 8712
= 8710 1
+ 5 8651
+ 17 8715
+ 112 25
+ 17 113
= 8717 8718
spec 2869 5 2870
spec 8719 8651 8720
+ 8651 5
+ 17 8722
+ 8675 17
+ 112 8724
= 8725 113
+ 8675 1
+ 1 8675
= 8727 8728
spec 15 8651 1226
spec 8729 5 8730
refl 8723
law 8732
subst 8726 8722 8715 8731 8733
+ 8680 1
+ 112 8727
= 8735 8736
spec 2887 8651 2888
spec 8737 5 8738
subst 8714 8723 8716 8734 8739
subst 8714 8716 8657 8721 8740
refl 8709
law 8742
subst 8713 8708 8657 8741 8743
+ 8681 1
+ 8679 8735
= 8745 8746
* 252 252
* 127 8748
* 17 8749
+ 8750 5
+ 8751 1
+ 8750 8
= 8752 8753
all 8754
spec 23 8655 1226
spec 8755 8656 8756
spec 8747 5 8757
subst 8707 8709 8658 8744 8758
refl 8702
law 8760
subst 8706 8701 8658 8759 8761
+ 8682 1
+ 8676 8745
= 8763 8764
* 17 7872
+ 8766 5
+ 8767 1
+ 8766 8
= 8768 8769
all 8770
spec 23 8652 1226
spec 8771 8668 8772
spec 8765 5 8773
subst 8700 8702 8659 8762 8774
refl 8695
law 8776
subst 8699 8694 8659 8775 8777
+ 8683 1
+ 8674 8763
= 8779 8780
* 17 854
+ 8782 5
+ 8783 1
+ 8782 8
= 8784 8785
all 8786
spec 23 8650 1226
spec 8787 8669 8788
spec 8781 5 8789
subst 8693 8695 8660 8778 8790
refl 8688
law 8792
subst 8692 8687 8660 8791 8793
+ 8684 1
+ 8673 8779
= 8795 8796
+ 8722 1
+ 8651 8
= 8798 8799
all 8800
spec 23 64 1226
spec 8801 8670 8802
spec 8797 5 8803
subst 8686 8688 8661 8794 8804
= 8665 42
= 8664 1
+ 8652 17
+ 64 8808
* 8809 2205
+ 8676 112
+ 8673 8811
* 8812 2207
= 8813 1
+ 64 8650
+ 8815 8669
+ 8673 8674
+ 8817 1
+ 8673 8698
= 8818 8819
spec 8801 8650 8802
spec 8820 8669 8821
* 64 2205
* 8808 2205
+ 8823 8824
* 8673 2207
* 8811 2207
+ 8826 8827
= 8828 1
+ 8815 8824
+ 8817 8827
= 8831 8818
= 8827 1
+ 8652 8655
+ 8834 8656
+ 8676 8679
+ 8836 1
+ 8676 8712
= 8837 8838
spec 8771 8655 8772
spec 8839 8656 8840
* 8652 2205
* 17 2205
+ 8842 8843
* 8676 2207
* 112 2207
+ 8845 8846
= 8847 1
+ 8834 8843
+ 8836 8846
= 8850 8837
= 8846 1
+ 8043 8651
* 112 51
+ 8854 8675
= 8855 8728
spec 53 17 1226
refl 8853
law 8858
subst 8856 8043 17 8857 8859
* 112 289
+ 8854 311
= 8861 8862
* 127 8
+ 2287 2065
= 8864 8865
all 8866
spec 74 17 1226
spec 8867 51 8868
spec 8863 112 8869
subst 8852 8853 8656 8860 8870
refl 8849
law 8872
subst 8851 8843 8656 8871 8873
+ 1 8846
= 8847 8875
= 8845 1
* 8652 51
* 8652 112
+ 8878 8879
* 8676 51
* 8676 127
+ 8881 8882
= 8883 1
+ 8652 8879
+ 8676 8882
= 8886 8705
= 8882 1
* 8651 112
* 1 8889
* 8675 127
* 5 8891
= 8892 59
* 8675 1
* 112 2065
= 8894 8895
all 2750
spec 86 17 1226
spec 8897 112 8898
spec 8896 112 8899
refl 8890
law 8901
subst 8893 8889 8654 8900 8902
* 8676 1
* 5 8894
= 8904 8905
spec 85 8651 2739
spec 8906 112 8907
subst 8888 8890 8655 8903 8908
refl 8885
law 8910
subst 8887 8879 8655 8909 8911
+ 1 8882
= 8883 8913
spec 53 8652 1226
refl 8880
law 8916
subst 8914 8878 8652 8915 8917
subst 8884 8885 8834 8912 8918
* 8676 289
+ 8881 8904
= 8920 8921
* 8766 8
* 8766 5
* 8766 1
+ 8924 8925
= 8923 8926
all 8927
spec 74 8652 1226
spec 8928 51 8929
spec 8922 112 8930
subst 8877 8880 8834 8919 8931
refl 8844
law 8933
subst 8876 8842 8834 8932 8934
subst 8848 8849 8835 8874 8935
* 8811 1
+ 8904 311
= 8937 8938
* 8767 1
+ 8925 59
= 8940 8941
all 8942
spec 80 8652 1226
spec 8943 17 8944
spec 8939 2205 8945
subst 8833 8844 8835 8936 8946
subst 8833 8835 8669 8841 8947
refl 8830
law 8949
subst 8832 8824 8669 8948 8950
+ 1 8827
= 8828 8952
= 8826 1
* 64 51
* 64 112
+ 8955 8956
* 8673 51
* 8673 127
+ 8958 8959
= 8960 1
+ 64 8956
+ 8673 8959
= 8963 8691
* 8673 1
* 5 70
= 8965 8966
spec 85 5 2739
spec 8967 112 8968
refl 8962
law 8970
subst 8964 8956 8650 8969 8971
+ 1 8959
= 8960 8973
spec 53 64 1226
refl 8957
law 8976
subst 8974 8955 64 8975 8977
subst 8961 8962 8815 8972 8978
* 8673 289
+ 8958 8965
= 8980 8981
* 8651 8
* 8651 5
* 8651 1
+ 8984 8985
= 8983 8986
all 8987
spec 74 64 1226
spec 8988 51 8989
spec 8982 112 8990
subst 8954 8957 8815 8979 8991
refl 8825
law 8993
subst 8953 8823 8815 8992 8994
subst 8829 8830 8816 8951 8995
* 8812 1
+ 8965 8937
= 8997 8998
* 8722 1
+ 8985 59
= 9000 9001
all 9002
spec 80 64 1226
spec 9003 8808 9004
spec 8999 2205 9005
subst 8814 8825 8816 8996 9006
subst 8814 8816 8671 8822 9007
* 8809 356
* 8812 618
= 9010 8997
refl 9009
law 9012
subst 9011 356 2205 2265 9013
* 1 618
= 8664 9015
= 8663 1
+ 64 8652
+ 9018 17
+ 8673 8676
+ 9020 1
+ 8673 8705
= 9021 9022
spec 8801 8652 8802
spec 9023 17 9024
= 8663 2835
= 8662 1
* 1 8715
* 5 25
+ 8673 59
= 9029 9030
spec 73 5 8093
spec 9031 8651 9032
= 8662 59
= 8646 1
= 8646 42
spec 2066 17 2067
refl 502
law 9038
subst 9036 406 8651 9037 9039
subst 9035 8722 8715 8731 9040
refl 505
law 9042
subst 9034 502 8715 9041 9043
subst 9027 9028 9018 9033 9044
refl 506
law 9046
subst 9026 505 9018 9045 9047
subst 9017 9019 8809 9025 9048
refl 507
law 9050
subst 9016 506 8809 9049 9051
subst 8807 9009 8810 9014 9052
subst 8807 8810 8671 9008 9053
refl 508
law 9055
subst 8806 507 8671 9054 9056
subst 8667 8672 8661 8805 9057
subst 8666 508 8661 9058 9056
+ 8655 8715
+ 8652 9060
+ 8650 9061
+ 64 9062
+ 17 9063
+ 17 8675
+ 8679 9065
+ 8676 9066
+ 8674 9067
+ 8673 9068
+ 112 9069
= 9070 1
+ 17 9062
+ 64 9072
+ 112 9068
+ 8673 9074
= 9075 8691
= 9074 1
+ 17 9061
+ 8650 9078
+ 112 9067
+ 8674 9080
= 9081 8698
= 9080 1
+ 17 9060
+ 8652 9084
+ 112 9066
+ 8676 9086
= 9087 8705
= 9086 1
+ 8655 8716
+ 112 9065
+ 8679 9091
= 9092 8712
refl 9090
law 9094
subst 9093 8716 8657 8721 9095
+ 112 8712
+ 8679 113
= 9097 9098
spec 2869 8655 2870
spec 9099 8715 9100
subst 9089 9090 8658 9096 9101
refl 9085
law 9103
subst 9088 9084 8658 9102 9104
+ 112 8705
+ 8676 113
= 9106 9107
spec 2869 8652 2870
spec 9108 9060 9109
subst 9083 9085 8659 9105 9110
refl 9079
law 9112
subst 9082 9078 8659 9111 9113
+ 112 8698
+ 8674 113
= 9115 9116
spec 2869 8650 2870
spec 9117 9061 9118
subst 9077 9079 8660 9114 9119
refl 9073
law 9121
subst 9076 9072 8660 9120 9122
+ 112 8691
+ 8673 113
= 9124 9125
spec 2869 64 2870
spec 9126 9062 9127
subst 9071 9073 8661 9123 9128
= 8648 113
= 8647 1
+ 1 1015
+ 51 9132
* 9133 8715
+ 5 2735
+ 51 9135
* 9136 9065
= 9137 1
+ 8650 8834
+ 64 9139
+ 8715 9140
+ 8674 8836
+ 8673 9142
+ 9065 9143
= 9144 1
+ 8655 8651
+ 8652 9146
+ 8650 9147
+ 64 9148
+ 5 9149
+ 8679 8675
+ 8676 9151
+ 8674 9152
+ 8673 9153
+ 17 9154
= 9155 1
+ 5 9148
+ 64 9157
+ 17 9153
+ 8673 9159
= 9160 8691
= 9159 1
+ 5 9147
+ 8650 9163
+ 17 9152
+ 8674 9165
= 9166 8698
= 9165 1
+ 5 9146
+ 8652 9169
+ 17 9151
+ 8676 9171
= 9172 8705
+ 17 8712
+ 8679 25
= 9174 9175
spec 8281 8655 8282
spec 9176 8651 9177
refl 9170
law 9179
subst 9173 9169 9060 9178 9180
+ 17 8705
+ 8676 25
= 9182 9183
spec 8281 8652 8282
spec 9184 9146 9185
subst 9168 9170 9061 9181 9186
refl 9164
law 9188
subst 9167 9163 9061 9187 9189
+ 17 8698
+ 8674 25
= 9191 9192
spec 8281 8650 8282
spec 9193 9147 9194
subst 9162 9164 9062 9190 9195
refl 9158
law 9197
subst 9161 9157 9062 9196 9198
+ 17 8691
+ 8673 25
= 9200 9201
spec 8281 64 8282
spec 9202 9148 9203
subst 9156 9158 9063 9199 9204
+ 8651 9140
+ 5 9206
+ 8675 9143
+ 17 9208
= 9209 25
= 9208 1
+ 8651 9139
+ 64 9212
+ 8675 9142
+ 8673 9214
= 9215 8691
= 9214 1
+ 8651 8834
+ 8650 9218
+ 8675 8836
+ 8674 9220
= 9221 8698
= 9220 1
+ 8651 8655
+ 8652 9224
+ 8675 8679
+ 8676 9226
= 9227 8705
spec 8729 8655 8730
refl 9225
law 9230
subst 9228 9224 9146 9229 9231
+ 8675 8705
+ 8676 8727
= 9233 9234
+ 7872 8
+ 7872 1
+ 5 9237
= 9236 9238
all 9239
spec 34 8651 1226
spec 9240 8652 9241
spec 9235 8655 9242
subst 9223 9225 9147 9232 9243
refl 9219
law 9245
subst 9222 9218 9147 9244 9246
+ 8675 8698
+ 8674 8727
= 9248 9249
spec 9240 8650 9241
spec 9250 8834 9251
subst 9217 9219 9148 9247 9252
refl 9213
law 9254
subst 9216 9212 9148 9253 9255
+ 8675 8691
+ 8673 8727
= 9257 9258
spec 9240 64 9241
spec 9259 9139 9260
subst 9211 9213 9149 9256 9261
refl 9207
law 9263
subst 9210 9206 9149 9262 9264
+ 9065 1
+ 17 8727
= 9266 9267
spec 7946 8651 7947
spec 9268 9140 9269
subst 9145 9207 9150 9265 9270
subst 9145 9150 9063 9205 9271
* 51 8715
* 9132 8715
+ 9273 9274
* 51 9065
* 9135 9065
+ 9276 9277
= 9278 1
+ 8715 9274
+ 9065 9277
= 9281 9266
= 9277 1
+ 8650 8655
+ 9018 9284
+ 8674 8679
+ 9020 9286
= 9287 1
+ 8652 9284
+ 64 9289
+ 8676 9286
+ 8673 9291
= 9292 8691
+ 8676 8698
+ 8674 8705
= 9294 9295
+ 8766 1
+ 5 9297
= 8769 9298
all 9299
spec 34 8652 1226
spec 9300 8650 9301
spec 9296 8655 9302
refl 9290
law 9304
subst 9293 9289 9139 9303 9305
spec 9023 9284 9024
subst 9288 9290 9140 9306 9307
* 1015 8715
+ 9028 9309
* 5 9065
* 2735 9065
+ 9311 9312
= 9313 1
+ 9018 9309
+ 9020 9312
= 9316 9021
= 9312 1
* 1015 5
* 1015 8651
+ 9319 9320
* 2735 17
* 2735 8675
+ 9322 9323
= 9324 1
+ 8650 9320
+ 8674 9323
= 9327 8698
= 9323 1
* 112 8651
* 1 9330
* 127 8675
* 5 9332
= 9333 59
= 9332 1
* 406 112
* 1505 127
= 9337 1874
refl 9336
law 9339
subst 9338 406 8651 9037 9340
= 1 9337
* 1505 1
* 127 311
= 9343 9344
spec 2754 17 2755
spec 9345 112 9346
subst 9342 9336 9330 9347 9340
subst 9335 9336 8889 9341 9348
subst 9335 8889 8654 8900 9349
refl 9331
law 9351
subst 9334 9330 8654 9350 9352
spec 2738 8651 2740
subst 9329 9331 8655 9353 9354
refl 9326
law 9356
subst 9328 9320 8655 9355 9357
+ 1 9323
= 9324 9359
= 9322 1
* 1 148
* 5 146
= 9363 59
refl 9362
law 9365
subst 9364 148 2052 2068 9366
spec 2738 5 2740
subst 9361 9362 8650 9367 9368
refl 9321
law 9370
subst 9360 9319 8650 9369 9371
subst 9325 9326 9284 9358 9372
* 2735 25
+ 9322 2736
= 9374 9375
* 17 252
* 9377 8
* 9377 5
* 9377 1
+ 9379 9380
= 9378 9381
all 9382
spec 74 1015 1226
spec 9383 5 9384
spec 9376 8651 9385
subst 9318 9321 9284 9373 9386
refl 9315
law 9388
subst 9317 9309 9284 9387 9389
+ 1 9312
= 9313 9391
refl 9310
law 9393
subst 9392 9028 9018 9033 9394
subst 9314 9315 9285 9390 9395
* 9135 1
+ 59 2736
= 9397 9398
spec 79 1015 8119
spec 9399 8715 9400
subst 9283 9310 9285 9396 9401
subst 9283 9285 9140 9308 9402
refl 9280
law 9404
subst 9282 9274 9140 9403 9405
+ 1 9277
= 9278 9407
= 9276 1
* 51 8651
+ 218 9410
* 51 8675
+ 2211 9412
= 9413 1
+ 5 9410
+ 17 9412
= 9416 25
spec 56 8651 1226
refl 9415
law 9419
subst 9417 9410 8651 9418 9420
+ 1 9412
= 9413 9422
refl 9411
law 9424
subst 9423 218 5 2222 9425
subst 9414 9415 8715 9421 9426
* 51 25
+ 2211 55
= 9428 9429
* 51 8
+ 218 55
= 9431 9432
all 9433
spec 74 51 1226
spec 9434 5 9435
spec 9430 8651 9436
subst 9409 9411 8715 9427 9437
refl 9275
law 9439
subst 9408 9273 8715 9438 9440
subst 9279 9280 9141 9406 9441
* 9136 1
+ 55 9397
= 9443 9444
spec 2234 9132 2235
spec 9445 8715 9446
subst 9138 9275 9141 9442 9447
subst 9138 9141 9063 9272 9448
* 9133 502
* 9136 8646
= 9451 9443
refl 9450
law 9453
subst 9452 502 8715 9041 9454
* 1 8646
= 8647 9456
= 723 1
+ 9132 51
+ 9135 51
= 9460 1
+ 51 1015
+ 1 9462
+ 5 289
+ 51 8
= 9464 9465
spec 34 1 1226
spec 33 51 9467
spec 9466 1015 9468
+ 1015 51
+ 1 9470
+ 2735 51
+ 5 9472
= 9473 8
+ 2735 1
+ 1 2735
= 9475 9476
spec 15 1015 1226
spec 9477 51 9478
refl 9471
law 9480
subst 9474 9470 9462 9479 9481
+ 9135 1
+ 5 9475
= 9483 9484
spec 22 1015 7989
spec 9485 51 9486
subst 9461 9471 9463 9482 9487
subst 9461 9463 9133 9469 9488
s 9132
= 1 9460
+ 9132 0
s 9492
+ 9135 0
s 9494
= 9495 193
add0 9132
law 9497
refl 9493
law 9499
subst 9496 9492 9132 9498 9500
addS 9132 0
law 9502
subst 9461 9493 9490 9501 9503
refl 9459
law 9505
subst 9491 9459 9490 9504 9506
= 723 193
= 625 1
* 2205 1
* 2207 5
= 9511 1
+ 55 311
+ 218 2287
= 9514 1
+ 1 311
+ 5 2287
= 9517 8
refl 9516
law 9519
subst 9518 311 1015 2743 9520
+ 1 2287
= 9514 9522
refl 9513
law 9524
subst 9523 55 1 8581 9525
subst 9515 9516 9132 9521 9526
spec 2229 1 2236
subst 9512 9513 9132 9527 9528
= 625 64
refl 361
law 9531
subst 9530 356 2205 2265 9532
subst 9509 9510 9132 9529 9533
refl 501
law 9535
subst 9508 361 9132 9534 9536
subst 9458 9490 9459 9507 9537
subst 9458 9459 9133 9489 9538
refl 503
law 9540
subst 9457 501 9133 9539 9541
subst 9131 9450 9134 9455 9542
subst 9131 9134 9063 9449 9543
refl 504
law 9545
subst 9130 503 9063 9544 9546
subst 8649 9064 8661 9129 9547
subst 8649 8661 508 9059 9548
gen 9549
gen 9550
gen 9551
gen 9552
mp 513 8645 9553
intro 9554
imp 480 7392
all 9556
imp 9557 89
all 9558
imp 9559 89
imp 204 9560
all 9561
spec 9561 1 1226
spec 92 1 1226
mp 92 9563 9564
intro 9565
imp 360 7392
all 9567
imp 9568 89
all 9569
imp 9570 89
imp 436 9571
imp 9561 9572
all 9573
= 7 0
imp 9575 89
all 9576
imp 9577 89
imp 9578 491
all 9579
imp 9580 89
all 9581
imp 9582 89
imp 97 9583
ind 9561
* 6 112
s 9586
* 9587 1
* 238 0
s 9589
= 9588 9590
imp 9591 89
all 9592
imp 9593 89
imp 9578 9594
all 9595
spec 9581 0 1226
spec 181 1 1226
imp 97 186
imp 236 9599
= 722 17
imp 9601 89
all 9602
imp 9603 89
imp 108 3792
imp 9604 9605
all 9606
spec 125 193 1226
spec 9607 0 9608
spec 9600 1 9609
mp 9578 9610 1226
spec 97 1 1226
mp 97 9611 9612
mp 180 9598 9613
intro 9614
dne 9615
intro 9616
gen 9617
mp 9596 9597 9618
intro 9619
intro 9620
mp 9584 9585 9621
spec 6591 5 6592
mp 102 9623 6594
mp 436 9624 1226
mp 204 1226 9625
= 7 618
imp 9627 89
all 9628
imp 9629 89
* 6068 17
s 9631
= 7402 9632
imp 9633 89
all 9634
imp 9635 89
imp 9630 9636
all 9637
imp 9638 89
all 9639
imp 9640 89
* 441 5
= 9642 7614
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
* 571 5
= 9649 7625
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 7383 9656
imp 7553 9657
imp 6066 9658
imp 6059 9659
imp 5613 6116
imp 302 9661
all 9662
* 742 5
s 7650
= 9664 9665
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 436 9672
imp 6197 9673
imp 9663 9674
imp 6112 9675
all 9676
= 289 576
imp 9678 89
all 9679
imp 9680 89
= 59 747
imp 9682 89
all 9683
imp 9684 89
imp 421 9685
imp 302 9686
all 9687
* 775 5
* 5319 1
s 9690
= 9689 9691
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 436 9698
imp 432 9699
imp 9688 9700
imp 9681 9701
all 9702
all 9703
spec 457 112 1226
spec 9704 17 9705
spec 9677 17 9706
spec 9660 5 9707
mp 417 9708 1226
mp 428 9709 1226
mp 1682 9710 1760
mp 797 9711 1226
= 7 620
imp 9713 89
all 9714
imp 9715 89
* 7755 17
s 9717
= 7787 9718
imp 9719 89
all 9720
imp 9721 89
imp 9716 9722
all 9723
imp 9724 89
all 9725
imp 9726 89
= 7 846
imp 9728 89
all 9729
imp 9730 89
* 6341 1
* 6372 17
s 9733
= 9732 9734
imp 9735 89
all 9736
imp 9737 89
imp 9731 9738
all 9739
imp 9740 89
all 9741
imp 9742 89
* 127 9718
+ 9744 17
* 7755 9745
s 9746
= 7787 9747
imp 9748 89
all 9749
imp 9750 89
imp 9716 9751
all 9752
* 17 7614
+ 9754 1
spec 9741 9755 1226
* 775 1
= 9757 5
imp 9758 89
all 9759
imp 9760 89
s 7864
* 7451 9762
* 112 9762
+ 9764 5
* 6068 9765
s 9766
= 1 9747
* 7755 1
s 9769
* 127 9770
+ 9771 1
* 7755 9772
s 9773
* 7757 9770
= 9774 9775
* 6372 1
s 9777
* 5 9778
+ 9779 1
* 6372 9780
s 9781
* 6372 5
s 9783
* 9784 9778
= 9782 9785
all 9786
spec 468 6068 1226
spec 9787 112 9788
spec 9776 5 9789
refl 9767
law 9791
subst 9768 9767 9763 9790 9792
= 1 127
imp 9794 89
* 7757 9718
= 7787 9796
imp 9797 89
all 9798
imp 9799 89
* 6372 252
s 9801
= 9757 9802
imp 9803 89
all 9804
imp 9805 89
* 9802 5
= 9757 9807
imp 9808 89
all 9809
imp 9810 89
imp 9806 9811
= 7707 17
imp 9813 89
all 9814
imp 9815 89
= 7707 69
imp 9817 89
all 9818
imp 9819 89
imp 9816 9820
all 9821
* 193 569
s 9823
spec 322 9824 1226
spec 9822 7451 9825
spec 9812 9762 9826
= 7 252
imp 9828 89
all 9829
imp 9830 89
= 9732 9802
imp 9832 89
all 9833
imp 9834 89
imp 7784 9835
spec 9836 1 1226
spec 209 127 7335
spec 325 1 1226
spec 324 127 9839
mp 9716 9840 1226
mp 5470 9838 9841
mp 9795 9842 1226
mp 9831 9837 9843
mp 7791 9827 9844
mp 9800 1226 9845
intro 9846
* 6372 112
s 9848
* 9802 9849
= 9732 9850
imp 9851 89
all 9852
imp 9853 89
subst 1785 1 127 1226 1805
* 846 747
s 9856
* 9857 1
= 9858 5
imp 9859 89
all 9860
imp 9861 89
* 9762 7451
= 1 9796
* 7757 1
* 1 7757
= 9865 9866
spec 66 7451 1226
spec 9867 9762 9868
refl 9763
law 9870
subst 9864 9763 9863 9869 9871
* 5289 1
= 9873 9718
imp 9874 89
all 9875
imp 9876 89
= 9858 9849
imp 9878 89
all 9879
imp 9880 89
* 9849 5
= 9858 9882
imp 9883 89
all 9884
imp 9885 89
imp 9881 9886
* 1179 780
s 9888
* 9889 1
= 9890 17
imp 9891 89
all 9892
imp 9893 89
= 9890 69
imp 9895 89
all 9896
imp 9897 89
imp 9894 9898
all 9899
spec 322 5260 1226
spec 9900 9762 9901
spec 9887 7451 9902
* 5260 17
= 9904 9762
spec 9875 17 1226
mp 9905 9906 1226
intro 9907
mp 9877 9903 9908
subst 9862 9863 9763 9872 9909
subst 9854 127 1 9855 9910
mp 9800 1226 9911
intro 9912
mp 9795 9847 9913
intro 9914
dne 9915
subst 9761 9763 9767 9793 9916
intro 9917
gen 9918
mp 9753 9756 9919
intro 9920
mp 9743 1226 9921
intro 9922
gen 9923
mp 9645 1226 9924
intro 9925
dne 9926
mp 9727 1226 9927
intro 9928
gen 9929
mp 9648 9712 9930
intro 9931
dne 9932
mp 9641 1226 9933
intro 9934
gen 9935
mp 9559 9626 9936
intro 9937
dne 9938
intro 9939
intro 9940
gen 9941
mp 9574 9622 9942
mp 9562 9566 9943
intro 9944
intro 9945
gen 9946
gen 9947
mp 500 9555 9948
intro 9949
* 17 2018
+ 9951 5
* 112 9952
s 9953
= 9954 1
* 17 17
* 5 9956
* 1 9957
+ 1243 8673
+ 9958 9959
+ 51 9960
s 406
* 9962 2018
= 1 9963
= 9963 1
+ 51 8673
+ 51 1243
* 9966 9967
+ 51 8651
* 9969 2053
= 9970 1
+ 9958 8673
+ 9967 9972
* 5 8654
+ 9974 8651
+ 2053 9975
= 9976 1
+ 1243 9972
+ 51 9978
+ 2052 9975
+ 51 9980
= 9981 289
+ 9974 1
+ 2052 9983
+ 2052 1
+ 9974 9985
= 9984 9986
+ 2057 8
+ 5 2058
= 9988 9989
all 9990
spec 34 1243 1226
spec 9991 9958 9992
spec 9987 8673 9993
refl 9979
law 9995
subst 9982 9978 9960 9994 9996
+ 2053 1
+ 51 9985
= 9998 9999
+ 2230 1
= 10001 9465
all 10002
spec 23 51 1226
spec 10003 1243 10004
spec 10000 9972 10005
subst 9977 9979 9961 9997 10006
* 51 9967
* 8673 9967
+ 10008 10009
* 51 2053
* 8651 2053
+ 10011 10012
= 10013 1
+ 9967 10009
+ 2053 10012
= 10016 9998
= 10012 1
+ 8673 9958
+ 8651 1
+ 1 8651
= 10020 10021
spec 15 8673 1226
spec 10022 9958 10023
* 8673 1243
+ 8958 10025
* 8651 51
* 8651 2052
+ 10027 10028
= 10029 1
+ 8673 10025
+ 8651 10028
= 10032 10020
= 10028 1
* 1 9956
* 5 10035
* 5 8653
* 17 10037
= 10038 1
* 64 9956
spec 8967 9956 8968
* 59 9956
* 69 8653
* 1 8653
= 10043 10044
= 70 1243
spec 66 5 1226
spec 10046 1 10047
refl 10042
law 10049
subst 10045 59 64 10048 10050
= 1 10043
* 148 1
* 112 59
= 10053 10054
all 10055
spec 86 5 1226
spec 10056 1 10057
spec 84 9956 10058
subst 10052 10042 10036 10059 10050
subst 10039 10042 10040 10051 10060
subst 10039 10040 9958 10041 10061
* 17 1243
* 5 10063
* 112 2052
* 17 10065
= 10066 70
= 10065 1
* 1243 17
* 2052 1
* 5 311
= 10070 10071
spec 85 17 2739
spec 10072 17 10073
* 70 17
* 148 112
= 10076 1015
= 311 1015
spec 66 17 1226
spec 10078 1 10079
refl 10075
law 10081
subst 10077 70 1243 10080 10082
= 1 10076
spec 8897 1 8898
spec 10055 17 10085
subst 10084 10075 10063 10086 10082
subst 10068 10075 10069 10083 10087
subst 10068 10069 10035 10074 10088
refl 10064
law 10090
subst 10067 10063 10035 10089 10091
* 17 311
= 8985 10093
spec 10056 17 10057
spec 10094 1243 10095
subst 10034 10064 10036 10092 10096
subst 10034 10036 9958 10062 10097
refl 10031
law 10099
subst 10033 10025 9958 10098 10100
+ 1 10028
= 10029 10102
spec 53 8673 1226
refl 10026
law 10105
subst 10103 8958 8673 10104 10106
subst 10030 10031 10019 10101 10107
* 8651 289
+ 10027 8985
= 10109 10110
* 8675 8
* 8675 5
+ 10113 8894
= 10112 10114
all 10115
spec 74 8673 1226
spec 10116 51 10117
spec 10111 1243 10118
subst 10018 10026 10019 10108 10119
subst 10018 10019 9972 10024 10120
refl 10015
law 10122
subst 10017 10009 9972 10121 10123
+ 1 10012
= 10013 10125
= 10011 1
* 51 51
* 51 1243
+ 10128 10129
* 51 2052
+ 10128 10131
= 10132 1
+ 51 10129
+ 51 10131
= 10135 289
spec 56 1243 1226
refl 10134
law 10138
subst 10136 10129 1243 10137 10139
+ 1 10131
= 10132 10141
spec 56 51 1226
refl 10130
law 10144
subst 10142 10128 51 10143 10145
subst 10133 10134 9967 10140 10146
* 51 289
+ 10128 55
= 10148 10149
spec 9434 51 9435
spec 10150 1243 10151
subst 10127 10130 9967 10147 10152
refl 10010
law 10154
subst 10126 10008 9967 10153 10155
subst 10014 10015 9973 10124 10156
* 9969 1
+ 55 8985
= 10158 10159
spec 2234 8673 2235
spec 10160 9967 10161
subst 9971 10010 9973 10157 10162
subst 9971 9973 9961 10007 10163
* 9966 459
* 9969 2018
= 10166 10158
= 2018 1
+ 1243 51
+ 1 2052
= 9985 10170
spec 15 1243 1226
spec 10171 51 10172
s 1243
= 1 2056
= 2056 1
+ 1243 0
s 10177
= 2079 193
add0 1243
law 10180
refl 10178
law 10182
subst 10179 10177 1243 10181 10183
addS 1243 0
law 10185
subst 10176 10178 10174 10184 10186
refl 10169
law 10188
subst 10175 10169 10174 10187 10189
= 2018 193
refl 459
law 10192
subst 10191 70 1243 10080 10193
subst 10168 10174 10169 10190 10194
subst 10168 10169 9967 10173 10195
refl 10165
law 10197
subst 10167 459 9967 10196 10198
* 1 2018
= 9963 10200
= 9962 1
+ 8673 51
spec 10022 51 10023
s 8673
+ 8651 51
= 1 10206
= 10206 1
+ 8673 0
s 10209
+ 8651 0
s 10211
= 10212 193
add0 8673
law 10214
refl 10210
law 10216
subst 10213 10209 8673 10215 10217
addS 8673 0
law 10219
subst 10208 10210 10205 10218 10220
refl 10203
law 10222
subst 10207 10203 10205 10221 10223
= 9962 193
spec 10078 5 10079
refl 464
law 10227
subst 10225 69 8673 10226 10228
subst 10202 10205 10203 10224 10229
subst 10202 10203 9966 10204 10230
refl 465
law 10232
subst 10201 464 9966 10231 10233
subst 9965 10165 9968 10199 10234
subst 9965 9968 9961 10164 10235
subst 9964 465 9961 10236 10233
+ 9960 51
+ 2052 8651
+ 9974 10239
+ 10240 51
= 10241 1
+ 51 9959
+ 9958 10243
+ 9974 289
+ 51 9983
= 10245 10246
* 17 8678
+ 10248 8
+ 10248 1
+ 5 10250
= 10249 10251
all 10252
spec 34 9958 1226
spec 10253 51 10254
spec 10247 9959 10255
+ 9959 51
+ 9958 10257
+ 10239 51
+ 9974 10259
= 10260 9983
= 10259 1
+ 1243 9966
+ 2052 289
= 10264 9999
spec 9991 51 9992
spec 10265 8673 10266
+ 1243 10203
+ 2052 10206
= 10269 9985
refl 10268
law 10271
subst 10270 10203 9966 10204 10272
+ 10239 1
+ 2052 10020
= 10274 10275
+ 2057 5
+ 10277 1
= 10278 9988
all 10279
spec 23 1243 1226
spec 10280 8673 10281
spec 10276 51 10282
subst 10262 10268 10263 10273 10283
subst 10262 10263 10243 10267 10284
refl 10258
law 10286
subst 10261 10257 10243 10285 10287
+ 10240 1
+ 9974 10274
= 10289 10290
+ 10248 5
+ 10292 1
= 10293 10249
all 10294
spec 23 9958 1226
spec 10295 9959 10296
spec 10291 51 10297
subst 10242 10258 10244 10288 10298
subst 10242 10244 9961 10256 10299
s 9960
= 1 10241
+ 9960 0
s 10303
+ 10240 0
s 10305
= 10306 193
add0 9960
law 10308
refl 10304
law 10310
subst 10307 10303 9960 10309 10311
addS 9960 0
law 10313
subst 10242 10304 10301 10312 10314
refl 10238
law 10316
subst 10302 10238 10301 10315 10317
= 9954 193
= 9953 1
* 1 8673
+ 10321 5
+ 1 10322
* 17 10323
* 5 8651
+ 10325 17
+ 5 10326
* 112 10327
= 10328 1
* 17 10322
+ 70 10330
* 112 10326
+ 148 10332
= 10333 1
+ 1243 10330
+ 2052 10332
= 10336 9985
= 10332 1
* 17 10321
+ 10339 69
* 112 10325
+ 10341 406
= 10342 1
+ 9958 69
+ 9974 406
= 10345 9983
refl 10344
law 10347
subst 10346 69 8673 10226 10348
+ 1 406
= 10342 10350
= 10341 1
* 17 8673
* 1 10353
* 5 9330
= 10355 59
= 9330 1
* 8673 17
spec 10094 17 10095
* 69 17
= 9336 1015
refl 10360
law 10362
subst 10361 69 8673 10226 10363
= 1 9336
* 406 1
* 112 70
= 10366 10367
spec 8897 5 8898
spec 10368 17 10369
subst 10365 10360 10353 10370 10363
subst 10357 10360 10358 10364 10371
subst 10357 10358 9957 10359 10372
refl 10354
law 10374
subst 10356 10353 9957 10373 10375
* 1243 8673
spec 10072 8673 10073
* 70 8673
* 148 8651
= 10380 8652
refl 10379
law 10382
subst 10381 70 1243 10080 10383
= 1 10380
spec 10055 8673 10085
subst 10385 10379 10339 10386 10383
subst 10352 10379 10377 10384 10387
subst 10352 10377 10354 10378 10388
subst 10352 10354 9958 10376 10389
refl 10340
law 10391
subst 10351 10339 9958 10390 10392
subst 10343 10344 9972 10349 10393
+ 10325 1
* 112 10395
+ 10341 311
= 10396 10397
spec 8867 10321 8868
spec 10398 5 10399
subst 10338 10340 9972 10394 10400
refl 10335
law 10402
subst 10337 10330 9972 10401 10403
+ 1 10332
= 10333 10405
refl 10331
law 10407
subst 10406 70 1243 10080 10408
subst 10334 10335 9978 10404 10409
spec 8867 1 8868
spec 8056 10322 10411
subst 10329 10331 9978 10410 10412
subst 10329 9978 9960 9994 10413
= 9953 311
= 9952 1
+ 10322 1
+ 10326 5
= 10418 1
+ 10321 13
+ 10325 8
+ 5 10395
= 10421 10422
* 17 8675
+ 10424 8
+ 10424 1
+ 5 10426
= 10425 10427
all 10428
spec 34 10321 1226
spec 10429 1 10430
spec 10423 5 10431
+ 10321 8
+ 10325 18
= 10434 10395
refl 10433
law 10436
subst 10435 8 13 8239 10437
+ 10326 1
+ 10325 25
= 10439 10440
+ 10424 5
+ 10442 1
= 10443 10425
all 10444
spec 23 10321 1226
spec 10445 5 10446
spec 10441 1 10447
subst 10419 10433 10420 10438 10448
subst 10419 10420 10323 10432 10449
= 9952 13
= 9951 1
* 5 9967
* 17 2053
= 10454 1
+ 5 10321
spec 7361 10321 7362
* 5 1243
+ 8040 10458
* 17 2052
+ 8043 10460
= 10461 1
+ 5 10458
+ 17 10460
= 10464 25
= 10460 1
* 64 17
spec 8967 17 8968
* 59 17
* 69 112
= 10470 1015
refl 10469
law 10472
subst 10471 59 64 10048 10473
= 1 10470
spec 84 17 10058
subst 10475 10469 10458 10476 10473
subst 10466 10469 10467 10474 10477
subst 10466 10467 10321 10468 10478
refl 10463
law 10480
subst 10465 10458 10321 10479 10481
+ 1 10460
= 10461 10483
refl 10459
law 10485
subst 10484 8040 5 2491 10486
subst 10462 10463 10456 10482 10487
spec 8072 1243 8073
subst 10455 10459 10456 10488 10489
subst 10455 10456 10322 10457 10490
= 9951 70
refl 460
law 10493
subst 10492 459 9967 10196 10494
subst 10452 10453 10322 10491 10495
refl 461
law 10497
subst 10451 460 10322 10496 10498
subst 10416 10417 10323 10450 10499
refl 462
law 10501
subst 10415 461 10323 10500 10502
subst 10320 10324 9960 10414 10503
refl 463
law 10505
subst 10319 462 9960 10504 10506
subst 9955 10301 10238 10318 10507
subst 9955 10238 9961 10300 10508
subst 9955 9961 465 10237 10509
gen 10510
gen 10511
gen 10512
mp 469 9950 10513
intro 10514
* 4630 5
* 5260 1
s 10517
= 10516 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
= 58 252
imp 10526 89
all 10527
spec 6065 193 1226
spec 293 1 1226
mp 293 10529 10530
= 113 127
imp 10532 89
all 10533
imp 10534 89
imp 692 186
imp 5912 10536
spec 9607 17 9608
spec 10537 112 10538
+ 193 5
= 10540 17
spec 478 5 1226
+ 6 17
= 10543 1
+ 51 13
+ 168 5
= 1 10546
= 10546 1
+ 2805 5
= 10549 1
+ 51 18
= 10551 289
refl 9465
law 10553
subst 10552 8 13 8239 10554
+ 2805 1
+ 51 25
= 10556 10557
spec 10003 5 10004
spec 10558 1 10559
subst 10550 9465 10545 10555 10560
= 10546 13
= 168 1
+ 5 51
spec 7361 51 7362
= 1 2834
= 2834 1
+ 5 0
s 10568
= 2841 193
add0 5
law 10571
refl 10569
law 10573
subst 10570 10568 5 10572 10574
addS 5 0
law 10576
subst 10567 10569 6 10575 10577
refl 10564
law 10579
subst 10566 10564 6 10578 10580
subst 10563 10564 2230 10565 10581
refl 7
law 10583
subst 10562 6 2230 10582 10584
subst 10548 10001 10545 10561 10585
subst 10547 7 10545 10586 10584
+ 289 5
spec 10003 1 10004
spec 10002 5 10589
= 10543 42
= 6 1
spec 15 1 1226
spec 14 51 10593
= 1 10564
= 10564 1
+ 1 0
s 10597
= 10569 193
add0 1
law 10600
refl 10598
law 10602
subst 10599 10597 1 10601 10603
addS 1 0
law 10605
subst 10596 10598 193 10604 10606
refl 2063
law 10608
subst 10595 2063 193 10607 10609
subst 10592 2063 289 10594 10610
refl 10540
law 10612
subst 10591 193 289 10611 10613
subst 10544 10588 10545 10590 10614
subst 10544 10545 7 10587 10615
subst 10544 7 17 1226 10616
mp 10541 10542 10617
intro 10618
mp 480 10539 10619
mp 10535 10620 1226
mp 7383 10531 10621
* 6219 5
s 9873
= 10623 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
* 4630 1
* 4629 4629
* 4629 10633
s 10634
= 10632 10635
imp 10636 89
all 10637
= 289 4629
imp 10639 89
all 10640
imp 10641 89
spec 404 437 1226
= 289 625
imp 10644 89
all 10645
imp 10646 89
imp 302 10647
imp 7561 10648
spec 309 168 1226
spec 10649 252 10650
mp 7557 10651 7592
mp 6112 10652 1226
mp 10642 10643 10653
* 620 747
s 10655
* 10656 5
s 9858
= 10657 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
* 618 6218
* 1977 10666
+ 10667 5
* 6219 10668
= 10669 10624
imp 10670 89
all 10671
imp 10672 89
* 356 4629
* 2017 10674
+ 10675 1
spec 10663 10676 1226
* 4630 10676
* 5260 10675
s 10679
= 10678 10680
spec 10671 10675 1226
= 10669 1
* 4630 10675
+ 10684 10632
* 6219 10667
+ 10686 10623
= 10687 1
+ 10684 10635
* 6218 6218
* 6218 10690
s 10691
+ 10686 10692
= 10693 1
* 570 10675
s 10695
+ 10684 10696
* 5198 10667
s 10698
+ 10686 10699
= 10700 1
+ 4630 570
* 10702 10675
s 10703
+ 6219 5198
* 10705 10667
s 10706
* 1 10667
s 10708
= 10707 10709
= 1 5289
= 5289 1
+ 356 168
* 10713 569
s 10714
+ 618 356
* 10716 576
s 10717
= 10718 1
+ 4629 570
s 10720
= 1 10705
+ 6219 1
+ 6218 1
s 10724
= 10723 10725
spec 11 4629 1226
spec 10726 570 10727
refl 10702
law 10729
subst 10722 10702 10721 10728 10730
= 10718 193
* 10716 1
+ 628 361
= 10733 10734
+ 620 5
* 10736 1
+ 6819 59
= 10737 10738
all 10739
spec 80 356 1226
spec 10740 168 10741
spec 10735 569 10742
refl 10715
law 10744
subst 10732 10714 10720 10743 10745
subst 10719 10721 10702 10731 10746
s 2634
= 5289 10748
+ 356 17
s 10750
= 1 10716
addS 356 17
law 10753
refl 10713
law 10755
subst 10752 10713 10751 10754 10756
= 620 193
+ 618 112
= 1 10759
refl 10750
law 10761
subst 10760 10750 127 1226 10762
refl 618
law 10764
subst 10758 127 10750 10763 10765
subst 8210 10751 10713 10757 10766
refl 5260
law 10768
subst 10749 618 10713 10767 10769
subst 10712 10715 10702 10747 10770
subst 10711 5260 10702 10771 10769
refl 10704
law 10773
subst 10710 10702 5260 10772 10774
+ 10684 10695
s 10776
+ 10686 10698
s 10778
= 10779 193
= 1 10706
* 10705 1
* 6219 1
* 5198 1
+ 10783 10784
= 10782 10785
+ 10656 5
* 10787 1
* 10656 1
+ 10789 59
= 10788 10790
all 10791
spec 80 4630 1226
spec 10792 570 10793
spec 10786 10675 10794
refl 10703
law 10796
subst 10781 10703 10776 10795 10797
refl 10777
law 10799
subst 10780 10776 10703 10798 10800
addS 10684 10695
law 10802
subst 10701 10777 10704 10801 10803
subst 10701 10704 10680 10775 10804
+ 10686 193
= 10693 10806
= 1 10698
= 10698 1
* 168 2017
* 569 10674
* 10810 10811
* 576 10666
* 1 10813
= 10814 10691
* 356 1977
= 1 10816
= 10816 1
* 168 5
* 356 10819
* 356 17
* 618 10821
= 10822 628
refl 10820
law 10824
subst 10823 10819 569 1226 10825
+ 10325 2052
+ 8673 10827
+ 5 10828
= 1 10822
= 10822 1
+ 5 8673
* 2205 10832
* 2207 8656
= 10834 1
+ 10832 10827
+ 8656 1
+ 17 10020
= 10837 10838
spec 7946 8673 7947
spec 10839 10827 10840
* 51 10832
* 112 10832
+ 10842 10843
* 51 8656
* 127 8656
+ 10845 10846
= 10847 1
+ 10832 10843
+ 8656 10846
= 10850 10837
= 10846 1
+ 2052 10325
spec 2060 10325 2061
* 112 8673
+ 148 10855
* 127 8651
+ 146 10857
= 10858 1
+ 2052 10855
+ 2057 10857
= 10861 2058
= 10857 1
* 5 406
* 17 1505
= 10865 70
refl 10864
law 10867
subst 10866 406 8651 9037 10868
* 2052 17
* 2057 1
* 17 2065
= 10871 10872
spec 10056 112 10057
spec 10873 17 10874
* 148 17
* 146 112
= 10877 1015
refl 10876
law 10879
subst 10878 148 2052 2068 10880
= 1 10877
* 146 1
* 127 70
= 10883 10884
spec 2754 5 2755
spec 10885 17 10886
subst 10882 10876 10855 10887 10880
subst 10863 10876 10870 10881 10888
subst 10863 10870 10864 10875 10889
subst 10863 10864 10325 10869 10890
refl 10860
law 10892
subst 10862 10855 10325 10891 10893
+ 1 10857
= 10858 10895
refl 10856
law 10897
subst 10896 148 2052 2068 10898
subst 10859 10860 10853 10894 10899
* 127 25
+ 146 2065
= 10901 10902
* 252 8
+ 2300 8202
= 10904 10905
all 10906
spec 74 112 1226
spec 10907 5 10908
spec 10903 8673 10909
subst 10852 10856 10853 10900 10910
subst 10852 10853 10827 10854 10911
refl 10849
law 10913
subst 10851 10843 10827 10912 10914
+ 1 10846
= 10847 10916
= 10845 1
* 51 8673
+ 218 10919
+ 2211 9410
= 10921 1
+ 5 10919
+ 17 9410
= 10924 25
spec 56 8673 1226
refl 10923
law 10927
subst 10925 10919 8673 10926 10928
+ 1 9410
= 10921 10930
refl 10920
law 10932
subst 10931 218 5 2222 10933
subst 10922 10923 10832 10929 10934
spec 9430 8673 9436
subst 10918 10920 10832 10935 10936
refl 10844
law 10938
subst 10917 10842 10832 10937 10939
subst 10848 10849 10836 10915 10940
spec 2229 10832 2236
subst 10835 10844 10836 10941 10942
subst 10835 10836 10829 10841 10943
* 2205 10819
* 2207 10821
= 10946 2227
= 10821 1
* 2805 5
* 2205 17
= 10950 1
+ 218 69
+ 2211 406
= 10953 1
+ 5 69
+ 17 406
= 10956 25
refl 10955
law 10958
subst 10957 69 8673 10226 10959
= 10953 10350
refl 10952
law 10962
subst 10961 218 5 2222 10963
subst 10954 10955 10832 10960 10964
= 9510 9513
spec 2234 17 2235
spec 10966 5 10967
subst 10951 10952 10832 10965 10968
= 10821 1243
refl 10819
law 10971
subst 10970 168 2805 2852 10972
subst 10948 10949 10832 10969 10973
refl 10945
law 10975
subst 10947 10819 10832 10974 10976
* 1 10821
= 10822 10978
subst 10979 356 2205 2265 10825
subst 10831 10945 10833 10977 10980
subst 10831 10833 10829 10944 10981
subst 10830 10820 10829 10982 10825
* 2805 2202
+ 17 2057
* 2205 10985
= 10986 1
+ 8673 10325
+ 2202 10988
+ 8651 10424
+ 10985 10990
= 10991 1
+ 2052 10988
+ 5 10993
+ 2057 10990
+ 17 10995
= 10996 25
= 10995 1
+ 8673 10853
+ 2057 10424
+ 8651 11000
= 11001 10020
refl 10999
law 11003
subst 11002 10853 10827 10854 11004
+ 2057 10020
+ 8651 2058
= 11006 11007
+ 854 8
+ 854 1
+ 5 11010
= 11009 11011
all 11012
spec 34 2052 1226
spec 11013 8673 11014
spec 11008 10325 11015
subst 10998 10999 10828 11005 11016
refl 10994
law 11018
subst 10997 10993 10828 11017 11019
+ 10985 1
+ 17 2058
= 11021 11022
spec 7946 2052 7947
spec 11023 10988 11024
subst 10992 10994 10829 11020 11025
* 51 2202
* 17 2202
+ 11027 11028
* 51 10985
* 112 10985
+ 11030 11031
= 11032 1
+ 2202 11028
+ 10985 11031
= 11035 11021
= 11031 1
+ 69 10460
* 112 2057
+ 406 11039
= 11040 1
+ 8673 10460
+ 8651 11039
= 11043 10020
= 11039 1
* 8673 112
spec 10094 112 10095
* 406 127
= 11048 1874
refl 10470
law 11050
subst 11049 69 8673 10226 11051
= 1 11048
spec 10368 112 10369
subst 11053 10470 10460 11054 11051
subst 11045 10470 11046 11052 11055
subst 11045 11046 10325 11047 11056
refl 11042
law 11058
subst 11044 10460 10325 11057 11059
+ 1 11039
= 11040 11061
refl 11038
law 11063
subst 11062 69 8673 10226 11064
subst 11041 11042 10988 11060 11065
* 112 25
+ 406 311
= 11067 11068
spec 8867 5 8868
spec 11069 2052 11070
subst 11037 11038 10988 11066 11071
refl 11034
law 11073
subst 11036 11028 10988 11072 11074
+ 1 11031
= 11032 11076
= 11030 1
+ 218 10131
* 51 2057
+ 2211 11080
= 11081 1
+ 5 10131
+ 17 11080
= 11084 25
spec 56 2052 1226
refl 11083
law 11087
subst 11085 10131 2052 11086 11088
+ 1 11080
= 11081 11090
refl 11079
law 11092
subst 11091 218 5 2222 11093
subst 11082 11083 2202 11089 11094
spec 9430 2052 9436
subst 11078 11079 2202 11095 11096
refl 11029
law 11098
subst 11077 11027 2202 11097 11099
subst 11033 11034 10989 11075 11100
spec 10966 2202 10967
subst 10987 11029 10989 11101 11102
subst 10987 10989 10829 11026 11103
* 2805 2017
* 2205 1977
= 11106 9510
refl 11105
law 11108
subst 11107 2017 2202 2269 11109
* 1 1977
= 10816 11111
refl 10810
law 11113
subst 11112 168 2805 2852 11114
subst 10818 11105 10984 11110 11115
subst 10818 10984 10829 11104 11116
subst 10818 10829 10820 10983 11117
subst 10818 10820 4629 10826 11118
subst 10817 10810 4629 11119 11114
* 6218 1
= 11121 10691
= 1 10813
= 10813 1
* 569 356
* 11125 4629
* 576 618
* 11127 6218
* 1 6218
= 11128 11129
* 576 1
= 11131 2634
spec 66 569 1226
spec 11132 356 11133
refl 11126
law 11135
subst 11130 11125 4629 11134 11136
= 1 11128
* 11127 1
* 576 628
= 11139 11140
* 747 5
* 11142 1
* 747 59
= 11143 11144
all 11145
spec 86 569 1226
spec 11146 356 11147
spec 11141 4629 11148
subst 11138 11126 10811 11149 11136
subst 11124 11126 10633 11137 11150
refl 10811
law 11152
subst 11123 10811 10633 11151 11153
refl 10634
law 11155
subst 11122 10633 10811 11154 11156
subst 10815 4629 10810 11120 11157
* 1977 1
* 5198 11159
* 10816 11131
= 11160 11161
* 5244 59
* 747 1
* 625 11164
= 11163 11165
all 11166
* 3594 59
* 988 70
= 11168 11169
all 11170
all 11171
spec 412 168 1226
spec 11172 569 11173
spec 11167 2017 11174
spec 11162 10674 11175
subst 10809 10812 10634 11158 11176
refl 10695
law 11178
subst 10808 10695 10634 11177 11179
refl 10689
law 11181
subst 10807 10634 10695 11180 11182
subst 10694 10697 10680 10805 11183
+ 10686 1
= 10687 11185
refl 10685
law 11187
subst 11186 10632 10635 1226 11188
subst 10688 10689 10680 11184 11189
+ 10667 1
* 6219 11191
+ 10686 10783
= 11192 11193
* 10656 8
+ 10657 10789
= 11195 11196
all 11197
spec 74 4630 1226
spec 11198 10675 11199
spec 11194 1 11200
subst 10683 10685 10680 11190 11201
mp 10681 10682 11202
intro 11203
mp 10673 10677 11204
intro 11205
mp 10665 1226 11206
intro 11207
gen 11208
mp 10638 10654 11209
intro 11210
dne 11211
mp 10631 1226 11212
intro 11213
gen 11214
mp 10528 10622 11215
intro 11216
dne 11217
mp 10525 1226 11218
intro 11219
gen 11220
mp 435 1226 11221
intro 11222
dne 11223
intro 11224
intro 11225
intro 11226
intro 11227
gen 11228
gen 11229
gen 11230
gen 11231
mp 458 10515 11232
intro 11233
* 1505 69
= 11235 1
* 112 83
* 112 69
* 127 11238
= 11239 1
* 112 8966
* 146 148
= 1 11242
spec 10885 70 10886
refl 408
law 11245
subst 11243 408 11241 11244 11246
= 11239 2065
= 11238 1
* 17 148
= 1 11250
= 11250 1
= 11250 70
refl 8966
law 11254
subst 11253 70 1243 10080 11255
subst 11252 10458 10321 10479 11256
subst 11251 8966 10321 11257 11255
* 17 64
= 10855 1
* 1 69
= 10864 59
refl 11261
law 11263
subst 11262 69 8673 10226 11264
* 1243 5
spec 10072 5 10073
* 70 5
= 10876 1243
refl 11268
law 11270
subst 11269 70 1243 10080 11271
= 1 10876
spec 10055 5 10085
subst 11273 11268 11259 11274 11271
subst 11260 11268 11266 11272 11275
subst 11260 11266 11261 11267 11276
subst 11260 11261 10321 11265 11277
= 11238 311
refl 83
law 11280
subst 11279 59 64 10048 11281
subst 11249 11259 10321 11278 11282
subst 11249 10321 8966 11258 11283
refl 11237
law 11285
subst 11248 83 8966 11284 11286
subst 11240 11241 408 11247 11287
spec 9345 59 9346
subst 11236 11237 408 11288 11289
gen 11290
gen 11291
gen 11292
gen 11293
mp 413 11234 11294
intro 11295
spec 395 1 1226
mp 302 11297 1226
* 168 1
* 17 9956
s 11300
= 11299 11301
imp 11302 89
all 11303
imp 11304 89
s 59
* 6 11306
= 11307 399
spec 11303 11306 1226
s 64
* 193 11310
* 1 1
* 1 11312
s 11313
= 11311 11314
subst 1244 5 193 1226 1677
* 6 5
s 11317
* 4878 11318
= 11319 1
+ 11312 11313
+ 11312 11321
+ 11312 11322
+ 1 11323
+ 1 11324
+ 1 11325
+ 51 11326
+ 51 11327
* 193 193
* 193 11329
s 11330
* 6 6
* 6 11332
s 11333
= 1 11334
= 11334 1
+ 11327 51
+ 397 398
+ 397 11338
+ 397 11339
+ 5 11340
+ 5 11341
+ 5 11342
+ 51 11343
+ 11344 51
= 11345 1
+ 11326 51
+ 51 11347
+ 11343 51
+ 51 11349
= 11350 289
= 11349 1
+ 51 11325
+ 1 11353
spec 9466 11325 9468
+ 11325 51
+ 1 11356
+ 11342 51
+ 5 11358
= 11359 8
= 11358 1
+ 51 11324
+ 1 11362
spec 9466 11324 9468
+ 11324 51
+ 1 11365
+ 11341 51
+ 5 11367
= 11368 8
= 11367 1
+ 51 11323
+ 1 11371
spec 9466 11323 9468
+ 11323 51
+ 1 11374
+ 11340 51
+ 5 11376
= 11377 8
= 11376 1
+ 51 11322
+ 11312 11380
+ 397 289
+ 397 1
+ 51 11383
= 11382 11384
+ 9956 8
+ 9956 1
+ 5 11387
= 11386 11388
all 11389
spec 34 11312 1226
spec 11390 51 11391
spec 11385 11322 11392
+ 11322 51
+ 11312 11394
+ 11339 51
+ 397 11396
= 11397 11383
= 11396 1
+ 51 11321
+ 11312 11400
spec 11385 11321 11392
+ 11321 51
+ 11312 11403
+ 11338 51
+ 397 11405
= 11406 11383
= 11405 1
+ 51 11313
+ 11312 11409
spec 11385 11313 11392
+ 11313 51
+ 11312 11412
+ 398 51
+ 397 11414
= 11415 11383
+ 398 1
+ 1 398
= 11417 11418
spec 15 11313 1226
spec 11419 51 11420
refl 11413
law 11422
subst 11416 11412 11409 11421 11423
+ 11338 1
+ 397 11417
= 11425 11426
+ 9956 5
+ 11428 1
= 11429 11386
all 11430
spec 23 11312 1226
spec 11431 11313 11432
spec 11427 51 11433
subst 11408 11413 11410 11424 11434
subst 11408 11410 11400 11411 11435
refl 11404
law 11437
subst 11407 11403 11400 11436 11438
+ 11339 1
+ 397 11425
= 11440 11441
spec 11431 11321 11432
spec 11442 51 11443
subst 11399 11404 11401 11439 11444
subst 11399 11401 11380 11402 11445
refl 11395
law 11447
subst 11398 11394 11380 11446 11448
+ 11340 1
+ 397 11440
= 11450 11451
spec 11431 11322 11432
spec 11452 51 11453
subst 11379 11395 11381 11449 11454
subst 11379 11381 11371 11393 11455
refl 11375
law 11457
subst 11378 11374 11371 11456 11458
+ 11341 1
+ 5 11450
= 11460 11461
spec 22 11323 7989
spec 11462 51 11463
subst 11370 11375 11372 11459 11464
subst 11370 11372 11362 11373 11465
refl 11366
law 11467
subst 11369 11365 11362 11466 11468
+ 11342 1
+ 5 11460
= 11470 11471
spec 22 11324 7989
spec 11472 51 11473
subst 11361 11366 11363 11469 11474
subst 11361 11363 11353 11364 11475
refl 11357
law 11477
subst 11360 11356 11353 11476 11478
+ 11343 1
+ 5 11470
= 11480 11481
spec 22 11325 7989
spec 11482 51 11483
subst 11352 11357 11354 11479 11484
subst 11352 11354 11327 11355 11485
refl 11348
law 11487
subst 11351 11347 11327 11486 11488
+ 11344 1
+ 51 11480
= 11490 11491
spec 10003 11326 10004
spec 11492 51 11493
subst 11346 11348 11328 11489 11494
s 11327
= 1 11345
+ 11327 0
s 11498
+ 11344 0
s 11500
= 11501 193
add0 11327
law 11503
refl 11499
law 11505
subst 11502 11498 11327 11504 11506
addS 11327 0
law 11508
subst 11346 11499 11496 11507 11509
refl 11337
law 11511
subst 11497 11337 11496 11510 11512
= 11334 193
= 11333 1
+ 1 11312
+ 1 11516
+ 51 11517
* 289 11518
+ 5 397
+ 5 11520
+ 51 11521
* 2230 11522
= 11523 1
+ 1 11322
+ 11518 11525
+ 5 11339
+ 11522 11527
= 11528 1
+ 11517 11525
+ 51 11530
+ 11521 11527
+ 51 11532
= 11533 289
= 11532 1
+ 11516 11525
+ 1 11536
+ 11520 11527
+ 5 11538
= 11539 8
= 11538 1
+ 11312 11525
+ 1 11542
+ 397 11527
+ 5 11544
= 11545 8
+ 397 8
+ 5 11383
= 11547 11548
spec 11390 1 11391
spec 11549 11322 11550
refl 11543
law 11552
subst 11546 11542 11324 11551 11553
+ 11520 1
= 11555 11548
spec 22 11312 7989
spec 11556 11525 11557
subst 11541 11543 11325 11554 11558
refl 11537
law 11560
subst 11540 11536 11325 11559 11561
+ 11521 1
+ 5 11555
= 11563 11564
spec 22 11516 7989
spec 11565 11525 11566
subst 11535 11537 11326 11562 11567
refl 11531
law 11569
subst 11534 11530 11326 11568 11570
+ 11522 1
+ 51 11563
= 11572 11573
spec 10003 11517 10004
spec 11574 11525 11575
subst 11529 11531 11327 11571 11576
* 51 11518
* 1 11518
+ 11578 11579
* 51 11522
* 5 11522
+ 11581 11582
= 11583 1
+ 11518 11579
+ 11522 11582
= 11586 11572
= 11582 1
* 1 11517
+ 52 11589
* 5 11521
+ 8040 11591
= 11592 1
+ 1 11589
+ 5 11591
= 11595 8
= 11591 1
* 1 11516
+ 11312 11598
* 5 11520
+ 397 11600
= 11601 11383
* 5 8
+ 397 59
= 11603 11604
spec 73 1 8093
spec 11605 11312 11606
refl 11599
law 11608
subst 11602 11598 11321 11607 11609
spec 11605 11516 11606
subst 11597 11599 11322 11610 11611
refl 11594
law 11613
subst 11596 11589 11322 11612 11614
+ 1 11591
= 11592 11616
refl 11590
law 11618
subst 11617 52 1 8101 11619
subst 11593 11594 11525 11615 11620
spec 8108 11517 8109
subst 11588 11590 11525 11621 11622
refl 11585
law 11624
subst 11587 11579 11525 11623 11625
+ 1 11582
= 11583 11627
= 11581 1
* 51 11517
+ 10128 11630
* 51 11521
+ 10128 11632
= 11633 1
+ 51 11630
+ 51 11632
= 11636 289
= 11632 1
* 51 11516
+ 55 11639
* 51 11520
+ 218 11641
= 11642 1
+ 1 11639
+ 5 11641
= 11645 8
= 11641 1
* 51 11312
+ 55 11648
* 51 397
+ 218 11650
= 11651 1
+ 1 11648
+ 5 11650
= 11654 8
spec 56 11312 1226
refl 11653
law 11657
subst 11655 11648 11312 11656 11658
+ 1 11650
= 11651 11660
refl 11649
law 11662
subst 11661 55 1 8581 11663
subst 11652 11653 11516 11659 11664
spec 9434 1 9435
spec 9433 11312 11666
subst 11647 11649 11516 11665 11667
refl 11644
law 11669
subst 11646 11639 11516 11668 11670
+ 1 11641
= 11642 11672
refl 11640
law 11674
subst 11673 55 1 8581 11675
subst 11643 11644 11517 11671 11676
spec 9433 11516 11666
subst 11638 11640 11517 11677 11678
refl 11635
law 11680
subst 11637 11630 11517 11679 11681
+ 1 11632
= 11633 11683
refl 11631
law 11685
subst 11684 10128 51 10143 11686
subst 11634 11635 11518 11682 11687
spec 10150 11517 10151
subst 11629 11631 11518 11688 11689
refl 11580
law 11691
subst 11628 11578 11518 11690 11692
subst 11584 11585 11526 11626 11693
spec 2234 1 2235
spec 2233 11518 11695
subst 11524 11580 11526 11694 11696
subst 11524 11526 11327 11577 11697
* 289 11329
* 2230 11332
= 11700 2231
= 11332 1
* 289 289
* 2230 2230
= 11704 1
+ 289 11516
spec 10002 11516 10589
* 1 289
+ 10148 11708
* 51 2230
* 5 2230
+ 11710 11711
= 11712 1
+ 289 11708
+ 2230 11711
= 11715 10001
= 11711 1
+ 52 11312
+ 8040 397
+ 1 397
= 11719 11720
refl 11718
law 11722
subst 11721 52 1 8101 11723
spec 8108 1 8109
subst 11717 11718 11516 11724 11725
refl 11714
law 11727
subst 11716 11708 11516 11726 11728
+ 1 11711
= 11712 11730
= 11710 1
+ 10128 218
= 11733 1
+ 51 55
+ 51 218
= 11736 289
refl 11735
law 11738
subst 11737 55 1 8581 11739
+ 1 218
= 11733 11741
refl 10149
law 11743
subst 11742 10128 51 10143 11744
subst 11734 11735 289 11740 11745
spec 10150 1 10151
subst 11732 10149 289 11746 11747
refl 11709
law 11749
subst 11731 10148 289 11748 11750
subst 11713 11714 11706 11729 11751
spec 2233 289 11695
subst 11705 11709 11706 11752 11753
subst 11705 11706 11518 11707 11754
* 289 193
* 2230 6
= 11757 2231
refl 11756
law 11759
subst 11758 193 289 10611 11760
* 1 6
= 11332 11762
refl 11329
law 11764
subst 11763 193 289 10611 11765
subst 11702 11756 11703 11761 11766
subst 11702 11703 11518 11755 11767
refl 11699
law 11769
subst 11701 11329 11518 11768 11770
* 1 11332
= 11333 11772
refl 11330
law 11774
subst 11773 193 289 10611 11775
subst 11515 11699 11519 11771 11776
subst 11515 11519 11327 11698 11777
refl 11331
law 11779
subst 11514 11330 11327 11778 11780
subst 11336 11496 11337 11513 11781
subst 11336 11337 11328 11495 11782
subst 11335 11331 11328 11783 11780
+ 51 289
+ 51 11516
* 11785 11786
+ 51 2230
+ 51 11520
* 11788 11789
= 11790 1
+ 1 11525
+ 51 11792
+ 11786 11793
+ 5 11527
+ 51 11795
+ 11789 11796
= 11797 1
+ 11516 11793
+ 51 11799
+ 11520 11796
+ 51 11801
= 11802 289
= 11801 1
+ 11312 11793
+ 1 11805
+ 397 11796
+ 5 11807
= 11808 8
= 11807 1
+ 11312 11792
+ 51 11811
+ 397 11795
+ 51 11813
= 11814 289
= 11813 1
spec 11549 11525 11550
subst 11816 11543 11325 11554 11817
refl 11812
law 11819
subst 11815 11811 11325 11818 11820
spec 11385 11792 11392
subst 11810 11812 11353 11821 11822
refl 11806
law 11824
subst 11809 11805 11353 11823 11825
spec 11556 11793 11557
subst 11804 11806 11354 11826 11827
subst 11804 11354 11327 11355 11828
refl 11800
law 11830
subst 11803 11799 11327 11829 11831
+ 11789 1
+ 51 11555
= 11833 11834
spec 10003 11516 10004
spec 11835 11793 11836
subst 11798 11800 11328 11832 11837
* 51 11786
* 289 11786
+ 11839 11840
* 51 11789
* 2230 11789
+ 11842 11843
= 11844 1
+ 11786 11840
+ 11789 11843
= 11847 11833
= 11843 1
+ 1 11321
+ 11786 11850
+ 5 11338
+ 11789 11852
= 11853 1
+ 11516 11850
+ 51 11855
+ 11520 11852
+ 51 11857
= 11858 289
= 11857 1
+ 11312 11850
+ 1 11861
+ 397 11852
+ 5 11863
= 11864 8
spec 11549 11321 11550
refl 11862
law 11867
subst 11865 11861 11525 11866 11868
spec 11556 11850 11557
subst 11860 11862 11792 11869 11870
refl 11856
law 11872
subst 11859 11855 11792 11871 11873
spec 11835 11850 11836
subst 11854 11856 11793 11874 11875
* 1 11786
+ 11839 11877
* 5 11789
+ 11842 11879
= 11880 1
+ 11786 11877
+ 11789 11879
= 11883 11833
= 11879 1
+ 52 11598
+ 8040 11600
= 11887 1
+ 1 11598
+ 5 11600
= 11890 8
refl 11889
law 11892
subst 11891 11598 11321 11607 11893
+ 1 11600
= 11887 11895
refl 11886
law 11897
subst 11896 52 1 8101 11898
subst 11888 11889 11850 11894 11899
spec 8108 11516 8109
subst 11885 11886 11850 11900 11901
refl 11882
law 11903
subst 11884 11877 11850 11902 11904
+ 1 11879
= 11880 11906
= 11842 1
+ 10128 11639
+ 10128 11641
= 11910 1
+ 51 11639
+ 51 11641
= 11913 289
refl 11912
law 11915
subst 11914 11639 11516 11668 11916
= 11910 11672
refl 11909
law 11919
subst 11918 10128 51 10143 11920
subst 11911 11912 11786 11917 11921
spec 10150 11516 10151
subst 11908 11909 11786 11922 11923
refl 11878
law 11925
subst 11907 11839 11786 11924 11926
subst 11881 11882 11851 11905 11927
spec 2233 11786 11695
subst 11849 11878 11851 11928 11929
subst 11849 11851 11793 11876 11930
refl 11846
law 11932
subst 11848 11840 11793 11931 11933
+ 1 11843
= 11844 11935
refl 11841
law 11937
subst 11936 11839 11786 11924 11938
subst 11845 11846 11794 11934 11939
* 11788 1
+ 55 2231
= 11941 11942
spec 2234 289 2235
spec 11943 11786 11944
subst 11791 11841 11794 11940 11945
subst 11791 11794 11328 11838 11946
* 193 1
s 11948
* 11785 11949
* 11788 11318
= 11951 11941
= 11318 1
+ 11516 51
+ 11520 51
= 11955 1
+ 51 11312
+ 1 11957
spec 9466 11312 9468
+ 11312 51
+ 1 11960
+ 397 51
+ 5 11962
= 11963 8
= 11383 11720
spec 15 11312 1226
spec 11965 51 11966
refl 11961
law 11968
subst 11964 11960 11957 11967 11969
spec 11556 51 11557
subst 11956 11961 11958 11970 11971
subst 11956 11958 11786 11959 11972
s 11516
= 1 11955
+ 11516 0
s 11976
+ 11520 0
s 11978
= 11979 193
add0 11516
law 11981
refl 11977
law 11983
subst 11980 11976 11516 11982 11984
addS 11516 0
law 11986
subst 11956 11977 11974 11985 11987
refl 11954
law 11989
subst 11975 11954 11974 11988 11990
= 11318 193
= 11317 1
* 289 1
* 2230 5
= 11995 1
+ 55 11312
+ 218 397
= 11998 11720
refl 11997
law 12000
subst 11999 55 1 8581 12001
spec 2233 1 11695
subst 11996 11997 11516 12002 12003
= 11317 64
refl 11948
law 12006
subst 12005 193 289 10611 12007
subst 11993 11994 11516 12004 12008
refl 11949
law 12010
subst 11992 11948 11516 12009 12011
subst 11953 11974 11954 11991 12012
subst 11953 11954 11786 11973 12013
refl 11950
law 12015
subst 11952 11949 11786 12014 12016
* 1 11318
= 11319 12018
s 193
= 4878 1
+ 289 51
+ 2230 51
= 12023 1
+ 51 2063
+ 51 10564
= 12026 289
refl 12025
law 12028
subst 12027 2063 289 10594 12029
spec 10002 51 10589
subst 12024 12025 11785 12030 12031
s 289
= 1 12023
+ 289 0
s 12035
+ 2230 0
s 12037
= 12038 193
add0 289
law 12040
refl 12036
law 12042
subst 12039 12035 289 12041 12043
addS 289 0
law 12045
subst 12024 12036 12033 12044 12046
refl 12022
law 12048
subst 12034 12022 12033 12047 12049
= 4878 193
refl 12020
law 12052
subst 12051 193 289 10611 12053
subst 12021 12033 12022 12050 12054
subst 12021 12022 11785 12032 12055
* 12020 11949
refl 12057
law 12058
subst 12019 12020 11785 12056 12059
subst 11320 11950 11787 12017 12060
subst 11320 11787 11328 11947 12061
subst 11320 11328 11331 11784 12062
subst 11315 193 5 11316 12063
mp 11308 11309 12064
intro 12065
mp 11305 1226 12066
intro 12067
gen 12068
mp 196 11298 12069
intro 12070
dne 12071
intro 12072
gen 12073
mp 405 11296 12074
intro 12075
spec 198 1 1226
= 0 1
imp 12078 89
imp 302 12079
spec 189 0 1226
spec 12080 1 12081
mp 302 12082 1226
subst 1785 1 0 1226 1805
mp 12078 12083 12084
intro 12085
mp 192 12077 12086
intro 12087
gen 12088
mp 396 12076 12089
intro 12090
imp 383 89
all 12092
= 6612 17
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 673 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
* 193 5
spec 373 12104 1226
spec 12103 17 12105
imp 681 89
all 12107
imp 12108 89
spec 12107 1 1226
imp 6619 681
* 438 1
+ 12112 5
= 12113 569
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 4345 12118
imp 12119 89
imp 12120 4354
all 12121
= 376 576
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 242 12127
imp 12128 89
= 576 244
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 242 12134
imp 12135 89
imp 12129 12136
all 12137
all 12138
spec 387 112 1226
spec 12139 17 12140
spec 12122 5 12141
spec 12111 1 12142
mp 383 12143 1226
mp 251 12110 12144
intro 12145
mp 12109 1226 12146
intro 12147
gen 12148
mp 12093 12106 12149
intro 12150
dne 12151
gen 12152
gen 12153
gen 12154
mp 394 12091 12155
intro 12156
mp 382 1226 6758
intro 12158
dne 12159
mp 242 1226 12160
mp 380 1226 1226
intro 12162
intro 12163
mp 382 1226 12164
intro 12165
dne 12166
spec 521 1 1226
= 252 1
= 1 6771
subst 12170 376 127 1226 6782
subst 12169 376 244 6783 12171
mp 245 12168 12172
intro 12173
mp 523 1226 12174
intro 12175
gen 12176
mp 379 12167 12177
intro 12178
dne 12179
mp 248 12161 12180
intro 12181
intro 12182
gen 12183
gen 12184
gen 12185
gen 12186
mp 388 12157 12187
intro 12188
= 362 168
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 360 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 372 12199
all 12200
= 7 168
imp 12202 89
all 12203
imp 12204 89
+ 11299 5
= 12206 0
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12205 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
ind 372
+ 58 0
= 12218 0
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 293 12223
imp 12224 89
spec 12214 0 1226
mp 293 1226 10530
* 193 0
+ 12228 0
= 12229 0
spec 12220 0 1226
* 6 0
+ 12232 0
= 12233 1
mul0 193
law 12235
add0 12228
law 12237
subst 12234 12228 0 12236 12238
mp 12230 12231 12239
intro 12240
mp 12222 12227 12241
intro 12242
mp 12225 12226 12243
intro 12244
mp 12216 12217 12245
+ 628 5
= 12247 356
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 9630 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
mp 366 1226 1226
intro 12258
intro 12259
mp 368 1226 12260
intro 12261
dne 12262
+ 6819 5
= 12264 618
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 9716 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
= 6 356
imp 12275 89
= 4568 618
imp 12277 89
all 12278
imp 12279 89
+ 628 168
= 12281 356
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12280 12286
imp 12287 89
spec 12272 6 1226
imp 10563 89
= 4573 5
imp 12291 89
all 12292
imp 12293 89
imp 12290 12294
imp 3792 12295
spec 210 6 1226
spec 12296 356 12297
mp 5933 12298 1226
mp 12276 12299 1226
mp 12280 1226 12300
+ 361 6
= 12302 168
spec 12283 1 1226
+ 625 168
= 12305 1
s 362
s 6804
= 12308 193
refl 12307
law 12310
subst 12309 362 17 1226 12311
addS 361 5
law 12313
subst 12306 12307 168 12312 12314
mp 12303 12304 12315
intro 12316
mp 12285 12301 12317
intro 12318
mp 12288 12289 12319
intro 12320
mp 12274 1226 12321
intro 12322
+ 628 0
= 12324 356
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 7561 12329
imp 12330 89
spec 12272 0 1226
spec 293 112 1226
mp 7561 1226 12333
* 356 193
+ 12335 0
= 12336 168
spec 12326 193 1226
+ 7244 0
= 12339 1
+ 361 356
= 7086 1
+ 64 1
+ 64 168
= 12343 12344
= 1 618
= 1 168
refl 6
law 12348
subst 12347 6 356 1226 12349
refl 356
law 12351
subst 12346 356 6 12350 12352
+ 58 6
refl 12354
law 12355
subst 12345 6 356 12353 12356
subst 12342 12302 168 12315 12357
mulS 356 1
law 12359
add0 12335
law 12361
subst 12340 12335 12341 12360 12362
subst 12340 12341 168 12358 12363
mp 12337 12338 12364
intro 12365
mp 12328 12334 12366
intro 12367
mp 12331 12332 12368
intro 12369
mp 12274 1226 12370
intro 12371
mp 12276 12323 12372
intro 12373
dne 12374
mp 12274 1226 12375
intro 12376
gen 12377
mp 365 12263 12378
intro 12379
dne 12380
intro 12381
mp 368 1226 6977
intro 12383
dne 12384
mp 360 12382 12385
mp 12257 1226 12386
intro 12387
gen 12388
mp 371 1226 12389
intro 12390
dne 12391
intro 12392
gen 12393
mp 12201 12246 12394
gen 12395
mp 374 12189 12396
intro 12397
= 8 356
imp 12399 89
all 12400
imp 12401 89
imp 12402 341
imp 302 12403
all 12404
imp 12405 345
imp 12406 89
imp 12407 89
imp 302 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 353 12413
all 12414
= 8 0
imp 12416 89
all 12417
imp 12418 89
imp 12419 341
imp 302 12420
all 12421
imp 12422 200
imp 12423 89
imp 12424 89
imp 302 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
ind 353
= 59 168
imp 12432 89
all 12433
imp 12434 89
imp 12419 12435
imp 302 12436
all 12437
imp 102 89
imp 12438 12439
imp 12440 89
imp 12441 89
imp 293 12442
imp 12443 89
spec 12428 193 1226
= 289 0
imp 12446 89
all 12447
imp 12448 89
spec 181 0 1226
imp 108 302
imp 298 12451
all 12452
spec 125 51 1226
spec 12453 1 12454
spec 12452 0 12455
mp 302 12456 1226
mp 12419 12457 1226
mp 12449 12450 12458
intro 12459
dne 12460
intro 12461
intro 12462
gen 12463
mp 12438 1226 12464
mp 102 12465 6594
intro 12466
mp 12441 12227 12467
intro 12468
mp 12444 12445 12469
intro 12470
mp 12430 12431 12471
= 8 618
imp 12473 89
all 12474
imp 12475 89
imp 12476 341
imp 302 12477
all 12478
imp 692 89
imp 12479 12480
imp 12481 89
imp 12482 89
imp 302 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
* 5 168
= 289 12489
imp 12490 89
all 12491
imp 12492 89
* 17 356
= 59 12494
imp 12495 89
all 12496
imp 12497 89
imp 12402 12498
imp 302 12499
all 12500
= 113 12489
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 12501 12506
imp 12507 89
imp 12508 89
imp 12493 12509
imp 12510 89
spec 12486 11762 1226
= 289 168
imp 12513 89
all 12514
imp 12515 89
spec 308 6 1948
mp 302 12517 1226
spec 293 5 1226
mp 12516 12518 12519
mp 12493 1226 12520
imp 12347 89
= 70 112
imp 12523 89
all 12524
imp 12525 89
= 70 148
imp 12527 89
all 12528
imp 12529 89
imp 12526 12530
spec 322 1 1226
spec 321 5 12532
spec 12531 168 12533
imp 421 473
imp 302 12535
spec 12536 1 1226
mp 302 12537 1226
spec 324 17 9839
spec 209 168 7335
mp 12402 12540 1226
mp 12522 12541 1226
mp 360 12539 12542
mp 337 12538 12543
mp 341 12534 12544
mp 12498 1226 12545
intro 12546
= 64 12489
spec 12496 5 1226
= 1243 12494
subst 1785 1 168 1226 1805
* 1 356
= 361 12552
spec 66 168 1226
spec 12553 5 12554
subst 12550 168 1 12551 12555
mp 12548 12549 12556
intro 12557
mp 12498 1226 12558
intro 12559
mp 12522 12547 12560
intro 12561
dne 12562
intro 12563
intro 12564
gen 12565
mp 12501 1226 12566
= 8 12489
imp 12568 89
all 12569
imp 12570 89
spec 5722 1 5723
spec 7502 11762 12572
mp 121 12573 1226
spec 332 1 1226
spec 331 6 12575
mp 12516 12576 12519
mp 12571 12574 12577
mp 12505 12567 12578
intro 12579
mp 12508 12521 12580
intro 12581
mp 12511 12512 12582
intro 12583
intro 12584
mp 121 1226 1226
intro 12586
intro 12587
mp 346 1226 12588
intro 12589
dne 12590
mp 121 12585 12591
intro 12592
mp 344 1226 1226
intro 12594
intro 12595
mp 346 1226 12596
intro 12597
dne 12598
mp 344 12593 12599
intro 12600
mp 347 1226 1226
intro 12602
intro 12603
mp 349 1226 12604
intro 12605
dne 12606
mp 347 12601 12607
intro 12608
mp 349 1226 5890
intro 12610
dne 12611
mp 302 12609 12612
intro 12613
mp 350 12614 1226
mp 12488 1226 12615
intro 12616
gen 12617
mp 352 1226 12618
intro 12619
dne 12620
intro 12621
gen 12622
mp 12415 12472 12623
gen 12624
mp 355 12398 12625
intro 12626
+ 8043 1
= 12628 69
imp 12629 89
all 12630
imp 12631 89
= 25 8043
imp 12633 89
all 12634
imp 12635 89
= 113 8854
imp 12637 89
all 12638
imp 12639 89
+ 8854 1
= 12641 5
imp 12642 89
all 12643
imp 12644 89
imp 12645 121
imp 12640 12646
spec 7503 8040 7504
spec 12647 59 12648
= 5 8040
spec 7342 8040 7343
= 1 8043
refl 8040
law 12653
subst 12652 8040 5 2491 12654
mp 12650 12651 12655
mp 12636 12649 12656
= 12641 148
imp 12658 89
all 12659
imp 12660 89
imp 302 12661
imp 1682 12662
= 147 2287
imp 12664 89
all 12665
imp 12666 89
imp 108 12667
imp 7553 12668
all 12669
= 2812 112
imp 12671 89
all 12672
imp 12673 89
* 252 17
+ 12675 1
= 12676 148
imp 12677 89
all 12678
imp 12679 89
imp 108 12680
imp 12674 12681
all 12682
all 12683
spec 157 5 1226
spec 12684 5 12685
spec 12670 51 12686
spec 12663 1 12687
mp 5925 12688 5927
mp 302 12689 1226
mp 12632 12657 12690
intro 12691
gen 12692
gen 12693
mp 333 12627 12694
intro 12695
+ 2834 1
= 12697 10564
imp 12698 89
all 12699
imp 12700 89
= 2885 18
imp 12702 89
all 12703
imp 12704 89
imp 12705 7500
all 12706
spec 166 5 1226
spec 12707 1 12708
spec 164 51 12709
= 169 10564
imp 12711 89
all 12712
imp 12713 89
= 12697 168
imp 12715 89
all 12716
imp 12717 89
+ 2241 1
= 12719 356
imp 12720 89
all 12721
imp 12722 89
= 12719 5
imp 12724 89
all 12725
imp 12726 89
imp 3792 12727
imp 12723 12728
+ 2246 1
= 12730 17
imp 12731 89
all 12732
imp 12733 89
= 12730 5
imp 12735 89
all 12736
imp 12737 89
imp 108 12738
imp 12734 12739
all 12740
spec 125 10564 1226
spec 12741 6 12742
spec 12729 2063 12743
= 10564 6
imp 10567 12727
spec 110 10564 1226
spec 12746 6 12747
subst 12347 6 2230 10582 12349
subst 10567 2230 6 12749 10565
mp 12745 12748 12750
mp 12718 12744 12751
= 7 10564
imp 12753 89
all 12754
imp 12755 89
= 722 168
imp 12757 89
all 12758
imp 12759 89
imp 186 3792
imp 12760 12761
spec 3805 193 3806
spec 12762 2063 12763
mp 173 12764 1226
= 193 2063
imp 10592 186
spec 110 193 1226
spec 12767 2063 12768
subst 10595 2063 289 10594 10609
subst 10592 289 2063 12770 10611
mp 12766 12769 12771
mp 12756 12765 12772
mp 12714 12752 12773
mp 12701 12710 12774
intro 12775
gen 12776
gen 12777
mp 326 12696 12778
intro 12779
= 2065 406
imp 12781 89
all 12782
imp 12783 89
* 112 64
= 12785 69
spec 12782 64 1226
* 127 8673
= 12788 1
* 311 5
* 2287 17
= 12791 1243
refl 12790
law 12793
subst 12792 311 17 1226 12794
= 1 12791
spec 2750 5 2756
subst 12796 12790 12785 12797 12794
subst 12789 12790 69 12795 12798
mp 12786 12787 12799
intro 12800
mp 12784 1226 12801
intro 12802
gen 12803
mp 314 1226 12804
intro 12805
dne 12806
intro 12807
gen 12808
gen 12809
gen 12810
mp 323 12780 12811
intro 12812
+ 10128 1
= 12814 69
imp 12815 89
all 12816
imp 12817 89
= 289 10128
imp 12819 89
all 12820
imp 12821 89
= 12814 5
imp 12823 89
all 12824
imp 12825 89
imp 12826 302
imp 12822 12827
spec 12453 10128 12454
spec 12828 59 12829
= 51 10128
= 51 1
imp 12832 302
spec 110 51 1226
spec 12833 10128 12834
= 1 10128
refl 10128
law 12837
subst 12836 10128 51 10143 12838
mp 12831 12835 12839
mp 12822 12830 12840
= 12814 148
imp 12842 89
all 12843
imp 12844 89
imp 302 12845
imp 550 12846
= 7572 2287
imp 12848 89
all 12849
imp 12850 89
imp 108 12851
imp 417 12852
all 12853
spec 7587 5 7588
spec 12854 51 12855
spec 12847 1 12856
mp 298 12857 1226
mp 302 12858 1226
mp 12818 12841 12859
intro 12860
intro 12861
gen 12862
gen 12863
mp 310 12813 12864
intro 12865
imp 97 293
spec 175 0 1226
spec 12867 1 12868
mp 97 12869 9612
gen 12870
mp 294 12866 12871
intro 12872
= 51 225
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 223 12878
imp 12879 89
= 51 244
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 242 12885
imp 12886 89
s 2735
+ 12888 1
= 12889 258
imp 12890 89
all 12891
imp 12892 89
+ 263 2735
= 51 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12893 12899
imp 12900 89
imp 12887 12901
imp 236 12902
all 12903
all 12904
imp 12880 89
imp 12905 12906
imp 12907 89
imp 12908 89
imp 12880 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
spec 285 51 1226
s 10128
= 217 12916
imp 12917 89
all 12918
imp 12919 89
* 1 12916
+ 12921 51
= 51 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12920 12927
imp 12928 89
* 168 51
s 12930
= 7 12931
imp 12932 89
all 12933
imp 12934 89
* 1 12931
+ 12936 5
= 51 12937
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 12935 12942
imp 12943 89
+ 2074 1
* 256 51
s 12946
= 12945 12947
imp 12948 89
all 12949
imp 12950 89
* 1 12947
+ 12952 2052
= 51 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12951 12958
imp 12959 89
imp 12944 12960
imp 236 12961
all 12962
all 12963
imp 12929 89
imp 12964 12965
imp 12966 89
imp 12967 89
imp 12929 12968
imp 12969 89
spec 12912 51 1226
+ 216 0
= 12972 12916
spec 12918 0 1226
= 12972 1
+ 51 51
= 1 12916
= 12916 1
= 1 12976
= 12976 1
+ 51 0
s 12981
= 12982 193
add0 51
law 12984
refl 12982
law 12986
subst 12983 12981 51 12985 12987
addS 51 0
law 12989
subst 12980 12982 216 12988 12990
refl 12976
law 12992
subst 12979 12976 216 12991 12993
= 12916 193
refl 12916
law 12996
subst 12995 10128 51 10143 12997
subst 12978 216 12976 12994 12998
subst 12977 12916 12976 12999 12997
+ 12976 0
add0 12976
law 13002
= 12972 10597
refl 12972
law 13005
subst 13004 216 12976 12994 13006
subst 12975 13001 12976 13003 13007
subst 12975 12976 12916 13000 13008
mp 12973 12974 13009
intro 13010
mp 12920 1226 13011
* 0 12916
+ 13013 51
= 51 13014
spec 12924 0 1226
= 1 13014
= 13014 1
+ 0 51
spec 3 51 1226
= 13014 2063
= 13013 1
* 0 12976
spec 49 12976 1226
= 13013 48
refl 13013
law 13026
subst 13025 12916 12976 12999 13027
subst 13022 13023 0 13024 13028
refl 13014
law 13030
subst 13021 13013 0 13029 13031
subst 13018 13019 51 13020 13032
subst 13017 13014 51 13033 13031
mp 13015 13016 13034
intro 13035
mp 12926 13012 13036
intro 13037
mp 12929 1226 13038
mp 12964 1226 5989
mp 12929 13040 13038
intro 13041
mp 12967 13039 13042
intro 13043
mp 12970 12971 13044
intro 13045
mp 12914 12915 13046
intro 13047
gen 13048
mp 288 12873 13049
intro 13050
spec 3805 1 3806
spec 9606 5 13052
spec 4859 1 4860
mp 108 13054 1226
mp 187 13055 1226
mp 186 13053 13056
mp 204 13057 1226
mp 5970 5971 13058
intro 13059
dne 13060
intro 13061
intro 13062
gen 13063
gen 13064
mp 215 13051 13065
intro 13066
mp 192 12077 1226
spec 1135 1 1226
+ 618 5
= 13070 1
= 1 133
refl 135
law 13073
subst 13072 135 17 1226 13074
subst 3412 17 135 13075 3420
= 13070 128
+ 51 2835
+ 112 193
+ 127 6
= 1 13080
= 13080 1
+ 127 2230
= 13083 1
+ 51 2884
= 13085 289
spec 2243 1 2244
refl 2864
law 13088
subst 13086 113 2835 13087 13089
+ 127 289
+ 51 128
= 13091 13092
spec 8437 51 8438
spec 13093 1 13094
subst 13084 2864 13078 13090 13095
= 13080 128
refl 13079
law 13098
subst 13097 193 289 10611 13099
subst 13082 2863 13078 13096 13100
subst 13081 13079 13078 13101 13099
+ 2205 1
+ 2207 5
= 13104 1
+ 2207 1
= 13106 13092
spec 10003 112 10004
spec 13107 1 13108
subst 13105 2864 13078 13090 13109
= 13070 13
refl 722
law 13112
subst 13111 356 2205 2265 13113
subst 13071 13103 13078 13110 13114
subst 13071 13078 13079 13102 13115
subst 13077 193 5 11316 13116
subst 13071 135 17 13076 13117
mp 9601 13069 13118
intro 13119
mp 1137 1226 13120
intro 13121
gen 13122
mp 196 13068 13123
intro 13124
dne 13125
mp 9604 1226 13126
intro 13127
= 112 113
subst 13129 0 1 12084 2531
subst 4088 25 5 1226 13130
mp 37 1226 13131
intro 13132
dne 13133
mp 9604 1226 13134
intro 13135
mp 192 13128 13136
intro 13137
dne 13138
mp 9604 1226 13139
intro 13140
gen 13141
mp 107 1226 13142
intro 13143
dne 13144
intro 13145
intro 13146
gen 13147
gen 13148
mp 211 13067 13149
intro 13150
imp 186 89
= 8 168
imp 13153 89
all 13154
imp 13155 89
imp 13152 13156
all 13157
imp 206 13158
all 13159
imp 97 89
imp 13161 12419
all 13162
ind 206
mp 97 1226 9612
intro 13165
dne 13166
intro 13167
gen 13168
mp 13163 13164 13169
= 25 356
imp 13171 89
all 13172
imp 13173 89
spec 175 1 1226
spec 174 17 13175
imp 12480 421
spec 13177 1 1226
= 619 6
imp 13179 89
all 13180
imp 13181 89
imp 692 13182
spec 175 17 1226
spec 13183 1 13184
mp 121 13185 1226
subst 3802 193 5 11316 13186
mp 9604 1226 13187
intro 13188
mp 345 13178 13189
mp 337 13176 13190
subst 12476 193 5 11316 13191
mp 13174 1226 13192
intro 13193
gen 13194
mp 196 13068 13195
intro 13196
dne 13197
mp 13156 1226 13198
intro 13199
spec 97 6 1226
subst 12402 0 1 12084 13201
mp 13156 1226 13202
intro 13203
mp 192 13200 13204
intro 13205
dne 13206
intro 13207
gen 13208
intro 13209
gen 13210
mp 13160 13170 13211
mp 207 13151 13212
intro 13213
= 193 0
imp 13215 89
= 6 193
imp 13217 89
all 13218
imp 13219 89
imp 13216 13220
imp 198 13221
all 13222
= 0 0
imp 13224 89
= 0 193
imp 13226 89
all 13227
imp 13228 89
imp 13225 13229
ind 198
refl 0
law 13232
mp 13224 1226 13233
intro 13234
dne 13235
intro 13236
mp 13230 13231 13237
= 193 193
spec 13218 1 1226
refl 193
law 13241
mp 13239 13240 13242
intro 13243
intro 13244
intro 13245
gen 13246
mp 13223 13238 13247
mp 199 13214 13248
intro 13249
mp 186 13053 1226
spec 110 1 1226
spec 109 5 13252
subst 1244 5 1 1226 1677
mp 1785 13253 13254
mp 204 13251 13255
mp 5970 5971 13256
intro 13257
intro 13258
gen 13259
gen 13260
mp 190 13250 13261
intro 13262
nz 1
law 13264
+ 5 193
= 13266 10568
+ 1 6
= 13268 10597
= 6 0
imp 13269 13270
+ 1 168
= 13272 13
= 168 5
imp 13273 13274
all 13275
spec 46 193 1226
spec 13276 0 13277
spec 13271 5 13278
+ 17 6
= 13280 1
= 1 2525
refl 10568
law 13283
subst 13282 10568 5 10572 13284
subst 10548 5 10568 13285 1226
+ 17 2230
= 13287 1
+ 17 289
= 13289 10557
spec 8281 51 8282
spec 13290 1 13291
subst 13288 9465 10545 10555 13292
= 13280 25
refl 13266
law 13295
subst 13294 193 289 10611 13296
subst 13281 9464 10545 13293 13297
subst 13281 10545 7 10587 13298
subst 13281 7 10568 13286 13299
mp 13267 13279 13300
mp 13215 13265 13301
mp 89 1226 13302
intro 13303
gen 13304
mp 179 1226 13305
intro 13306
dne 13307
intro 13308
gen 13309
mp 182 13263 13310
intro 13311
spec 12758 1 1226
+ 356 5
= 13314 193
= 1 135
refl 25
law 13317
subst 13316 25 5 1226 13318
subst 1244 5 25 13319 1677
= 13314 1
+ 51 42
s 25
s 135
= 1 13324
= 13324 1
+ 42 51
+ 5 112
+ 13328 51
= 13329 1
+ 1 2805
spec 9466 17 9468
+ 1 2834
+ 5 2241
= 13334 8
refl 13333
law 13336
subst 13335 2834 2805 2838 13337
+ 13328 1
= 13339 8279
spec 22 17 7989
spec 13340 51 13341
subst 13330 13333 13331 13338 13342
subst 13330 13331 13322 13332 13343
s 42
= 1 13329
+ 42 0
s 13347
+ 13328 0
s 13349
= 13350 193
add0 42
law 13352
refl 13348
law 13354
subst 13351 13347 42 13353 13355
addS 42 0
law 13357
subst 13330 13348 13345 13356 13358
refl 13327
law 13360
subst 13346 13327 13345 13359 13361
= 13324 193
spec 2836 1 2837
refl 13323
law 13365
subst 13363 25 42 13364 13366
subst 13326 13345 13327 13362 13367
subst 13326 13327 13322 13344 13368
subst 13325 13323 13322 13369 13366
+ 2205 5
= 13371 1
+ 51 135
= 13373 289
refl 10557
law 13375
subst 13374 25 42 13364 13376
= 13103 2864
spec 10003 17 10004
spec 13378 1 13379
subst 13372 10557 13322 13377 13380
= 13314 13
refl 169
law 13383
subst 13382 168 2805 2852 13384
subst 13321 10556 13322 13381 13385
subst 13321 13322 13323 13370 13386
subst 13315 25 5 13320 13387
mp 170 13313 13388
intro 13389
mp 12760 1226 13390
intro 13391
gen 13392
mp 107 1226 13393
intro 13394
dne 13395
intro 13396
gen 13397
gen 13398
mp 176 13312 13399
intro 13400
spec 130 1 1226
+ 113 5
= 13403 18
= 2885 113
= 2884 112
imp 13405 13406
= 5414 8
= 5413 5
imp 13408 13409
all 13410
spec 40 113 1226
spec 13411 17 13412
spec 13407 5 13413
+ 2884 17
= 13415 1
+ 1 13328
+ 133 5
= 1 13418
= 13418 1
+ 2800 5
= 13421 1
+ 5 2835
spec 32 112 8297
+ 17 2884
= 13425 25
refl 8279
law 13427
subst 13426 113 2835 13087 13428
+ 2800 1
+ 17 128
= 13430 13431
spec 7946 112 7947
spec 13432 1 13433
subst 13422 8279 13423 13429 13434
subst 13422 13423 13417 13424 13435
= 13418 13
spec 2243 5 2244
refl 159
law 13439
subst 13437 135 13328 13438 13440
subst 13420 13339 13417 13436 13441
subst 13419 159 13417 13442 13440
+ 2835 5
+ 5 127
+ 13445 17
= 13446 1
+ 1 135
+ 5 133
= 13449 8
refl 13448
law 13451
subst 13450 135 13328 13438 13452
+ 13445 1
= 13454 2867
spec 22 112 7989
spec 13455 5 13456
subst 13447 13448 13417 13453 13457
= 13415 42
refl 13403
law 13460
subst 13459 113 2835 13087 13461
subst 13416 13444 13417 13458 13462
subst 13416 13417 159 13443 13463
subst 13416 159 18 1226 13464
mp 13404 13414 13465
mp 114 13402 13466
intro 13467
mp 132 1226 13468
intro 13469
gen 13470
mp 162 1226 13471
intro 13472
dne 13473
intro 13474
gen 13475
gen 13476
gen 13477
mp 167 13401 13478
intro 13479
= 2146 146
imp 13481 89
all 13482
imp 13483 89
= 2158 1095
imp 13485 89
all 13486
imp 13487 89
+ 2052 2065
+ 1095 13489
= 13490 146
spec 13486 13489 1226
+ 2057 64
+ 2003 13493
= 13494 1015
= 1 7833
refl 532
law 13497
subst 13496 532 127 1226 13498
subst 6773 127 532 13499 6775
* 7833 5
+ 2057 13501
+ 2003 13502
* 7833 1
= 13503 13504
= 1 2884
refl 113
law 13507
subst 13506 113 17 1226 13508
subst 3412 17 113 13509 3420
= 13503 1
+ 2052 854
+ 1927 13512
+ 64 13513
* 532 113
* 7833 2884
= 1 13516
= 13516 1
+ 5 252
* 13519 2835
+ 17 569
* 13521 13445
= 13522 1
+ 64 2052
+ 1927 854
+ 13524 13525
+ 8673 2057
+ 894 4288
+ 13527 13528
= 13529 1
+ 2052 13525
+ 64 13531
+ 2057 13528
+ 8673 13533
= 13534 8691
+ 2057 7916
+ 894 2058
= 13536 13537
spec 11013 1927 11014
spec 13538 854 13539
refl 13532
law 13541
subst 13535 13531 13513 13540 13542
+ 13527 1
+ 8673 2058
= 13544 13545
spec 8801 2052 8802
spec 13546 13525 13547
subst 13530 13532 13514 13543 13548
* 5 2835
* 252 2835
+ 13550 13551
* 17 13445
* 569 13445
+ 13553 13554
= 13555 1
+ 13524 13551
+ 13527 13554
= 13558 13544
= 13554 1
+ 8202 1095
+ 8502 2003
= 13562 1
+ 1927 1095
+ 894 2003
= 13565 7916
spec 8509 112 8510
refl 13564
law 13568
subst 13566 1095 854 13567 13569
+ 1 2003
= 13562 13571
refl 13561
law 13573
subst 13572 8202 1927 8511 13574
subst 13563 13564 13525 13570 13575
* 569 8
+ 8502 8508
= 13577 13578
* 576 8
* 576 5
+ 13581 11131
= 13580 13582
all 13583
spec 74 252 1226
spec 13584 1 13585
spec 13579 112 13586
subst 13560 13561 13525 13576 13587
refl 13557
law 13589
subst 13559 13551 13525 13588 13590
+ 1 13554
= 13555 13592
= 13553 1
+ 59 2052
+ 69 2057
= 13596 2059
refl 13595
law 13598
subst 13597 59 64 10048 13599
spec 8057 1 8058
spec 72 112 13601
subst 13594 13595 13524 13600 13602
refl 13552
law 13604
subst 13593 13550 13524 13603 13605
subst 13556 13557 13526 13591 13606
* 13521 1
+ 70 8508
= 13608 13609
* 135 1
+ 311 59
= 13611 13612
all 13613
spec 80 5 1226
spec 13614 252 13615
spec 13610 2835 13616
subst 13523 13552 13526 13607 13617
subst 13523 13526 13514 13549 13618
* 13519 113
* 13521 2884
= 13621 13608
refl 13620
law 13623
subst 13622 113 2835 13087 13624
* 1 2884
= 13516 13626
spec 8149 5 8150
refl 13515
law 13629
subst 13627 532 13519 13628 13630
subst 13518 13620 13520 13625 13631
subst 13518 13520 13514 13619 13632
subst 13517 13515 13514 13633 13630
+ 1927 2052
+ 64 13635
+ 854 13636
+ 894 2057
+ 8673 13638
+ 4288 13639
= 13640 1
+ 854 13635
+ 64 13642
+ 4288 13638
+ 8673 13644
= 13645 8691
= 13644 1
+ 854 2052
+ 1927 13648
+ 4288 2057
+ 894 13650
= 13651 7916
+ 4288 1
+ 1 4288
= 13653 13654
spec 15 854 1226
spec 13655 2052 13656
refl 13649
law 13658
subst 13652 13648 13512 13657 13659
+ 4288 7916
+ 894 13653
= 13661 13662
+ 4315 8
+ 4315 1
+ 5 13665
= 13664 13666
all 13667
spec 34 854 1226
spec 13668 1927 13669
spec 13663 2052 13670
subst 13647 13649 13513 13660 13671
refl 13643
law 13673
subst 13646 13642 13513 13672 13674
+ 4288 8691
+ 8673 13653
= 13676 13677
spec 13668 64 13669
spec 13678 13635 13679
subst 13641 13643 13514 13675 13680
* 532 1
+ 2052 13682
+ 854 13683
+ 4288 13502
= 13685 13653
= 13502 1
+ 64 1927
+ 2052 13688
+ 8673 894
+ 2057 13690
= 13691 1
+ 2052 1927
+ 64 13693
+ 2057 894
+ 8673 13695
= 13696 8691
spec 2060 1927 2061
refl 13694
law 13699
subst 13697 13693 13635 13698 13700
+ 2057 8691
= 13702 13545
spec 11013 64 11014
spec 13703 1927 13704
subst 13692 13694 13636 13701 13705
= 13502 2058
= 13501 1
* 13519 1
* 13521 5
= 13710 1
+ 59 8202
+ 69 8502
= 13713 1
+ 64 8202
+ 8673 8502
= 13716 8691
refl 13715
law 13718
subst 13717 8202 1927 8511 13719
= 13713 8515
refl 13712
law 13722
subst 13721 59 64 10048 13723
subst 13714 13715 13688 13720 13724
spec 13610 1 13616
subst 13711 13712 13688 13725 13726
= 13501 64
refl 13682
law 13729
subst 13728 532 13519 13628 13730
subst 13708 13709 13688 13727 13731
refl 13683
law 13733
subst 13707 13682 13688 13732 13734
subst 13687 13689 13636 13706 13735
refl 13684
law 13737
subst 13686 13683 13636 13736 13738
+ 1 13502
= 13503 13740
+ 1095 13683
refl 13742
law 13743
subst 13741 1095 854 13567 13744
subst 13511 13684 13637 13739 13745
subst 13511 13637 13514 13681 13746
subst 13511 13514 13515 13634 13747
subst 13505 113 17 13510 13748
subst 13495 532 127 13500 13749
mp 13491 13492 13750
intro 13751
mp 13488 1226 13752
intro 13753
gen 13754
mp 116 1226 13755
intro 13756
dne 13757
mp 13484 1226 13758
intro 13759
gen 13760
mp 131 1226 13761
intro 13762
dne 13763
intro 13764
intro 13765
gen 13766
gen 13767
gen 13768
gen 13769
mp 158 13480 13770
intro 13771
+ 2797 1
= 13773 133
imp 13774 89
all 13775
imp 13776 89
+ 1098 1
= 13778 2797
imp 13779 89
all 13780
imp 13781 89
+ 2797 8
= 13783 133
spec 13780 8 1226
+ 1098 18
= 13786 2835
+ 7833 1
= 13786 13788
= 13786 1
+ 5 2859
+ 1 13791
+ 532 113
+ 7833 2884
= 1 13794
= 13794 1
+ 13519 2835
+ 13521 13445
= 13798 1
+ 1 2859
+ 5 13800
spec 32 2859 8297
+ 252 2835
+ 5 13803
+ 569 13445
+ 17 13805
= 13806 25
= 13805 1
+ 1 2797
+ 5 1098
= 13810 8
spec 8149 112 8150
refl 13809
law 13813
subst 13811 2797 2859 13812 13814
+ 576 8
+ 5 3775
= 13816 13817
all 13818
spec 34 252 1226
spec 13819 1 13820
spec 2826 112 13821
subst 13808 13809 13800 13815 13822
refl 13804
law 13824
subst 13807 13803 13800 13823 13825
+ 13521 1
+ 17 2824
= 13827 13828
spec 7946 252 7947
spec 13829 2835 13830
subst 13799 13804 13801 13826 13831
subst 13799 13801 13792 13802 13832
+ 13519 113
+ 13521 2884
= 13835 13827
refl 13834
law 13837
subst 13836 113 2835 13087 13838
+ 1 2884
= 13794 13840
refl 13793
law 13842
subst 13841 532 13519 13628 13843
subst 13796 13834 13797 13839 13844
subst 13796 13797 13792 13833 13845
subst 13795 13793 13792 13846 13843
+ 2859 13
+ 127 569
+ 13849 7998
= 13850 1
+ 1 13519
+ 112 13852
+ 5 13521
+ 127 13854
= 13855 1
+ 112 13519
+ 1 13857
+ 127 13521
+ 5 13859
= 13860 8
+ 127 25
= 13862 13431
spec 8437 5 8438
spec 13863 252 13864
refl 13858
law 13866
subst 13861 13857 13791 13865 13867
spec 2868 13519 8445
subst 13856 13858 13792 13868 13869
+ 252 13
+ 112 13871
+ 569 7998
+ 127 13873
= 13874 128
= 13873 1
+ 1 532
+ 5 7833
= 13878 8
refl 13877
law 13880
subst 13879 532 13519 13628 13881
spec 2826 5 13821
subst 13876 13877 13852 13882 13883
refl 13872
law 13885
subst 13875 13871 13852 13884 13886
+ 13849 1
+ 127 2824
= 13888 13889
+ 532 1
= 13891 8434
all 13892
spec 23 112 1226
spec 13893 252 13894
spec 13890 13 13895
subst 13851 13872 13853 13887 13896
subst 13851 13853 13792 13870 13897
+ 2859 8
+ 13849 18
= 13900 13888
refl 13899
law 13902
subst 13901 8 13 8239 13903
+ 1 18
= 13786 13905
refl 13783
law 13907
subst 13906 2797 2859 13812 13908
subst 13790 13899 13848 13904 13909
subst 13790 13848 13792 13898 13910
subst 13790 13792 13793 13847 13911
subst 13789 113 17 13510 13912
subst 13787 532 127 13500 13913
mp 13784 13785 13914
intro 13915
mp 13782 1226 13916
intro 13917
gen 13918
mp 116 1226 13919
intro 13920
dne 13921
mp 13777 1226 13922
intro 13923
gen 13924
mp 131 1226 13925
intro 13926
dne 13927
intro 13928
intro 13929
gen 13930
gen 13931
gen 13932
gen 13933
mp 145 13772 13934
intro 13935
= 2866 17
spec 12672 8 1226
+ 252 18
= 13939 1
= 13939 13
= 1 5413
subst 13942 2884 112 1226 5551
refl 112
law 13944
subst 9794 112 2884 13943 13945
+ 1 13445
+ 5413 5
= 1 13948
= 13948 1
+ 5726 5
= 13951 1
+ 5 2242
spec 32 127 8297
+ 17 532
= 13955 25
spec 2814 1 2815
refl 2867
law 13958
subst 13956 128 2242 13957 13959
+ 5726 1
+ 17 2812
= 13961 13962
spec 7946 127 7947
spec 13963 1 13964
subst 13952 2867 13953 13960 13965
subst 13952 13953 13947 13954 13966
= 13948 13
spec 2814 5 2815
refl 2885
law 13970
subst 13968 2884 13445 13969 13971
subst 13950 13454 13947 13967 13972
subst 13949 2885 13947 13973 13971
+ 127 13
+ 252 7998
= 13976 1
+ 5 5413
= 13978 8
refl 13840
law 13980
subst 13979 2884 13445 13969 13981
spec 2827 1 2828
spec 8436 5 13983
subst 13977 13840 13947 13982 13984
= 13939 2812
refl 2866
law 13987
subst 13986 8 13 8239 13988
subst 13940 13975 13947 13985 13989
subst 13940 13947 2885 13974 13990
subst 13941 2884 112 13946 13991
subst 13940 113 17 13510 13992
mp 13937 13938 13993
intro 13994
mp 12674 1226 13995
intro 13996
gen 13997
mp 116 1226 13998
intro 13999
dne 14000
mp 7500 1226 14001
intro 14002
gen 14003
mp 116 1226 14004
intro 14005
dne 14006
intro 14007
intro 14008
gen 14009
gen 14010
gen 14011
mp 126 13936 14012
intro 14013
= 10568 1
spec 106 0 1226
= 2525 1
subst 14017 5 1 1226 10572
mp 14015 14016 14018
intro 14019
intro 14020
gen 14021
gen 14022
mp 111 14014 14023
intro 14024
= 2063 193
spec 100 51 1226
= 1 6
subst 14028 193 289 10611 13242
subst 10596 289 193 14029 10594
mp 14026 14027 14030
intro 14031
gen 14032
mp 103 14025 14033
intro 14034
spec 95 1 1226
spec 3 1 1226
mp 3 14036 14037
intro 14038
gen 14039
mp 98 14035 14040
intro 14041
= 10597 1
spec 90 0 1226
mp 14043 14044 10601
intro 14045
gen 14046
mp 93 14042 14047
intro 14048
* 69 193
* 5 193
* 17 14051
= 14050 14052
imp 84 14053
all 14054
* 59 0
* 1 0
* 5 14057
= 14056 14058
ind 84
* 69 0
= 14061 1
* 5 0
* 17 0
= 14064 70
= 1 14063
mul0 1
law 14067
refl 14057
law 14069
subst 14066 14057 0 14068 14070
refl 14063
law 14072
subst 14065 0 14057 14071 14073
= 1 14064
mul0 5
law 14076
subst 14075 14063 0 14077 14073
subst 12078 14063 14058 14074 14078
mul0 59
law 14080
subst 14062 0 14058 14079 14081
mp 14059 14060 14082
* 406 6
= 14084 1
+ 82 69
* 406 5
+ 14087 406
= 14088 1
+ 83 69
+ 11238 406
= 14091 1
+ 59 5
* 17 14093
+ 69 17
* 112 14095
= 14096 311
* 17 6
= 1 14098
mulS 5 1
law 14100
refl 14051
law 14102
subst 14099 14051 14093 14101 14103
refl 14094
law 14105
subst 14097 14093 14051 14104 14106
= 1 14096
+ 69 1
* 112 14109
+ 11238 311
= 14110 14111
spec 8867 59 8868
spec 14112 5 14113
subst 14108 14094 14090 14114 14106
subst 14092 14094 14052 14107 14115
= 14088 10350
refl 14086
law 14118
subst 14117 82 83 1226 14119
subst 14089 14090 14052 14116 14120
mulS 69 1
law 14122
subst 14085 14086 14052 14121 14123
intro 14124
gen 14125
mp 14055 14083 14126
gen 14127
gen 14128
mp 87 14049 14129
intro 14130
+ 112 17
* 14132 5
= 14133 1
* 1 18
* 5 14132
= 14136 1
+ 1243 64
+ 2052 8673
= 14139 1
+ 70 64
+ 148 8673
+ 148 1
= 14142 14143
spec 66 1 1226
spec 65 5 14145
refl 14141
law 14147
subst 14144 64 59 14146 14148
+ 1 8673
= 14139 14150
spec 65 17 14145
refl 14138
law 14153
subst 14151 1243 70 14152 14154
subst 14140 14141 77 14149 14155
* 5 113
+ 2052 59
= 14157 14158
spec 73 17 8093
spec 14159 5 14160
subst 14137 14138 77 14156 14161
* 14132 1
* 1 14132
= 14163 14164
spec 66 18 1226
spec 14165 1 14166
subst 14134 14135 77 14162 14167
gen 14168
gen 14169
gen 14170
mp 81 14131 14171
intro 14172
* 17 13266
* 17 193
+ 69 14175
= 14174 14176
imp 72 14177
all 14178
* 5 10597
+ 59 14063
= 14180 14181
ind 72
* 17 10568
= 14184 1
= 69 1
+ 59 0
+ 69 0
= 14188 14109
refl 14187
law 14190
subst 14189 0 14063 14078 14191
= 1 14188
add0 59
law 14194
subst 14193 14187 59 14195 14191
subst 14186 14187 14181 14192 14196
= 14184 70
refl 14180
law 14199
subst 14198 10597 1 10601 14200
subst 14185 59 14181 14197 14201
mp 14182 14183 14202
* 112 13280
= 14204 1
* 17 9
s 18
* 112 14207
= 14208 1
+ 68 17
* 112 18
+ 14211 112
= 14212 1
+ 71 17
+ 406 148
+ 14215 112
= 14216 1
+ 70 17
+ 69 14218
+ 148 112
+ 406 14220
+ 406 1
= 14221 14222
* 112 6
= 1 14224
mulS 17 1
law 14226
refl 14175
law 14228
subst 14225 14175 14218 14227 14229
refl 14219
law 14231
subst 14223 14218 14175 14230 14232
+ 14215 1
+ 406 14143
= 14234 14235
+ 1505 5
+ 14237 1
+ 1505 8
= 14238 14239
all 14240
spec 23 69 1226
spec 14241 70 14242
spec 14236 17 14243
subst 14217 14219 14176 14233 14244
= 14212 2835
refl 14210
law 14247
subst 14246 68 71 1226 14248
subst 14213 14214 14176 14245 14249
mulS 17 8
law 14251
subst 14209 14210 14176 14250 14252
= 14204 311
addS 5 1
law 14255
refl 14174
law 14257
subst 14254 13266 9 14256 14258
subst 14205 14206 14176 14253 14259
intro 14260
gen 14261
mp 14179 14203 14262
gen 14263
gen 14264
mp 75 14173 14265
intro 14266
= 14051 12104
imp 65 14268
all 14269
= 14057 48
ind 65
= 14063 1
* 0 5
= 1 14274
spec 49 1 1226
refl 48
law 14277
subst 14275 48 0 14276 14278
subst 14273 0 48 14279 14068
mp 14271 14272 14280
= 14098 1
= 14095 1
+ 64 5
* 6 17
= 1 14285
spec 62 1 1226
spec 61 5 14287
refl 12104
law 14289
subst 14286 12104 14284 14288 14290
= 14095 42
refl 14093
law 14293
subst 14292 59 64 1226 14294
subst 14283 14284 12104 14291 14295
subst 14282 14093 12104 14296 14101
intro 14297
gen 14298
mp 14270 14281 14299
gen 14300
mp 67 14267 14301
intro 14302
* 6 193
+ 14051 193
= 14304 14305
imp 61 14306
all 14307
+ 14057 0
= 12228 14309
ind 61
= 12232 1
+ 14063 0
= 1 14313
add0 14057
law 14315
refl 14309
law 14317
subst 14314 14309 14057 14316 14318
subst 12078 14057 14309 14319 14071
subst 14312 0 14309 14320 12236
mp 14310 14311 14321
* 168 6
= 14323 1
+ 10819 168
= 14325 1
+ 60 6
+ 69 5
+ 14328 168
= 14329 1
+ 60 5
s 14331
+ 14328 17
s 14333
= 14334 1
+ 14093 1
s 14336
+ 14095 5
s 14338
= 14339 1
+ 14093 193
+ 14095 6
= 14342 13268
refl 14341
law 14344
subst 14343 14093 14051 14104 14345
= 1 14342
addS 14093 1
law 14348
subst 14347 14341 14337 14349 14345
subst 14340 14341 14305 14346 14350
= 14334 193
+ 14328 1
+ 14109 5
= 14353 14354
+ 502 1
+ 14222 5
= 14356 14357
all 14358
spec 29 59 1226
spec 14359 1 14360
spec 14355 5 14361
refl 14332
law 14363
subst 14352 14331 14336 14362 14364
subst 14335 14337 14305 14351 14365
addS 60 5
law 14367
subst 14330 14332 14305 14366 14368
= 14325 13272
subst 14370 58 60 1226 12356
subst 14326 14327 14305 14369 14371
mulS 6 1
law 14373
subst 14324 12354 14305 14372 14374
intro 14375
gen 14376
mp 14308 14322 14377
gen 14378
mp 63 14303 14379
intro 14380
* 51 193
= 14382 193
imp 56 14383
all 14384
* 51 0
= 14386 0
ind 56
mul0 51
law 14389
mp 14387 14388 14390
* 51 6
= 14392 1
+ 55 51
+ 218 51
= 14395 1
+ 55 0
s 14397
+ 218 0
s 14399
= 14400 1
s 55
= 219 193
refl 14402
law 14404
subst 14403 55 1 1226 14405
= 14400 193
add0 55
law 14408
refl 14398
law 14410
subst 14407 14397 55 14409 14411
subst 14401 14402 193 14406 14412
addS 55 0
law 14414
subst 14396 14398 193 14413 14415
mulS 51 1
law 14417
subst 14393 14394 193 14416 14418
intro 14419
gen 14420
mp 14385 14391 14421
mp 57 14381 14422
intro 14423
= 8040 1
+ 14057 1
+ 14063 5
= 14427 1
= 14427 13
refl 14426
law 14430
subst 14429 14057 0 14068 14431
subst 14428 2 1 14037 14432
mulS 1 0
law 14434
subst 14425 14426 1 14433 14435
gen 14436
mp 54 14424 14437
intro 14438
* 0 193
= 14440 0
imp 49 14441
all 14442
* 0 0
= 14444 0
ind 49
mul0 0
law 14447
mp 14445 14446 14448
* 0 6
= 14450 1
+ 48 0
+ 14274 0
= 14453 1
add0 48
law 14455
subst 14454 48 0 1226 14456
mulS 0 1
law 14458
subst 14451 14452 0 14457 14459
intro 14460
gen 14461
mp 14443 14449 14462
mp 50 14439 14463
intro 14464
= 113 25
imp 14466 3408
= 128 8
= 127 5
imp 14468 14469
all 14470
spec 40 17 1226
spec 14471 5 14472
spec 14467 1 14473
= 135 1
= 13328 1
spec 14 5 10593
subst 14476 13 8 14477 1226
subst 14475 42 8 14478 13364
mp 36 14474 14479
intro 14480
gen 14481
gen 14482
gen 14483
mp 47 14465 14484
intro 14485
+ 17 193
= 14487 13266
imp 14488 37
imp 38 14489
all 14490
= 10568 10597
imp 14492 104
ind 38
subst 14017 10597 1 10601 1226
subst 1369 10568 1 14495 13285
intro 14496
mp 14493 14494 14497
= 13323 9
inj 25 8
law 14500
+ 112 6
= 14502 1
subst 14503 13266 9 14256 1226
= 1 14502
addS 17 1
law 14506
refl 14487
law 14508
subst 14505 14487 13323 14507 14509
subst 13326 14487 9 14504 14510
mp 14499 14501 14511
mp 36 1226 14512
intro 14513
intro 14514
gen 14515
mp 14491 14498 14516
gen 14517
gen 14518
mp 41 14486 14519
intro 14520
+ 112 18
= 14522 1
+ 14132 5
= 14524 1
+ 7998 1
+ 17 112
+ 14527 1
= 14528 8718
spec 7946 17 7947
spec 14529 1 14530
= 14524 13
spec 2836 5 2837
refl 19
law 14534
subst 14532 18 7998 14533 14535
subst 14525 14526 31 14531 14536
= 1 14524
+ 14132 1
= 14539 8717
spec 2887 5 2888
spec 14540 1 14541
subst 14538 19 20 14542 14535
subst 14523 19 31 14537 14543
gen 14544
gen 14545
gen 14546
mp 35 14521 14547
intro 14548
+ 17 13
+ 135 17
= 1 14551
spec 2887 1 2888
spec 7945 5 14553
refl 26
law 14555
subst 14552 26 14550 14554 14556
= 14522 113
refl 20
law 14559
subst 14558 8 13 8239 14560
subst 14523 14550 26 14557 14561
subst 14525 20 26 14562 14542
gen 14563
gen 14564
gen 14565
mp 30 14549 14566
intro 14567
+ 18 193
+ 17 13266
= 14569 14570
imp 21 14571
all 14572
+ 8 0
+ 5 10597
= 14574 14575
ind 21
+ 18 0
= 14578 1
= 18 25
= 1 10568
refl 10597
law 14582
subst 14581 10597 1 10601 14583
refl 8
law 14585
subst 14580 1 10597 14584 14586
add0 8
law 14588
subst 14579 8 14575 14587 14589
mp 14576 14577 14590
+ 14132 6
= 14592 1
s 19
s 14524
= 14595 1
s 20
s 14522
= 14598 1
+ 17 9
+ 112 14207
= 14601 113
= 1 13280
subst 14603 13266 9 14256 13296
refl 14600
law 14605
subst 14602 9 13266 14604 14606
= 1 14601
addS 17 8
law 14609
subst 14608 14600 14597 14610 14606
subst 14599 14600 14570 14607 14611
= 14595 193
refl 14594
law 14614
subst 14613 19 20 1226 14615
subst 14596 14597 14570 14612 14616
addS 18 1
law 14618
subst 14593 14594 14570 14617 14619
intro 14620
gen 14621
mp 14573 14591 14622
gen 14623
gen 14624
mp 24 14568 14625
intro 14626
= 13266 10540
imp 14 14628
all 14629
= 10597 2
ind 14
+ 0 5
= 1 14633
refl 2
law 14635
subst 14634 2 1 14037 14636
subst 14015 1 2 14637 10601
mp 14631 14632 14638
= 14207 1
s 13
= 1 10543
spec 11 1 1226
spec 10 5 14643
subst 14642 10540 14641 14644 10613
= 14207 193
refl 9
law 14647
subst 14646 8 13 1226 14648
subst 14640 14641 10540 14645 14649
subst 13281 9 10540 14650 14256
intro 14651
gen 14652
mp 14630 14639 14653
gen 14654
mp 16 14627 14655
intro 14656
+ 6 193
s 13266
= 14658 14659
imp 10 14660
all 14661
+ 193 0
= 14663 10598
ind 10
+ 6 0
= 14666 1
subst 13217 1 10597 14584 13242
add0 193
law 14669
subst 14667 193 10598 14668 14670
mp 14664 14665 14671
+ 168 6
= 14673 1
s 7
s 10546
= 14676 1
s 9
s 14207
= 14679 193
refl 14678
law 14681
subst 14680 9 13266 14604 14682
= 14676 193
refl 14675
law 14685
subst 14684 7 9 1226 14686
subst 14677 14678 14659 14683 14687
addS 6 1
law 14689
subst 14674 14675 14659 14688 14690
intro 14691
gen 14692
mp 14662 14672 14693
gen 14694
mp 12 14657 14695
intro 14696
+ 0 193
= 14698 193
imp 3 14699
all 14700
+ 0 0
= 14702 0
ind 3
add0 0
law 14705
mp 14703 14704 14706
+ 0 6
= 14708 1
s 2
s 14633
= 14711 193
refl 14710
law 14713
subst 14712 2 1 1226 14714
addS 0 1
law 14716
subst 14709 14710 193 14715 14717
intro 14718
gen 14719
mp 14701 14707 14720
mp 4 14697 14721"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 + n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (n0 * n3)) + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = n3)))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 + n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n2)) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ (n0 * n3)) + n5) = n4)))))))))) :=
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
