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
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
v n1
* 5 8
s 9
= 7 10
imp 11 3
all 12
imp 13 3
v n2
* 0 10
+ 16 5
= 15 17
imp 18 3
all 19
imp 20 3
imp 21 3
imp 14 22
imp 23 3
s 15
+ 25 0
v n7
= 26 27
imp 28 3
all 29
imp 30 3
s 8
+ 32 0
v n3
* 25 34
s 35
= 33 36
imp 37 3
all 38
imp 39 3
v n4
* 0 36
+ 42 8
= 41 43
imp 44 3
all 45
imp 46 3
imp 47 3
imp 40 48
imp 49 3
* 8 6
s 51
+ 52 0
s 25
* 54 34
s 55
= 53 56
imp 57 3
all 58
imp 59 3
* 0 56
+ 61 51
= 41 62
imp 63 3
all 64
imp 65 3
imp 66 3
imp 60 67
imp 68 3
imp 50 69
imp 31 70
all 71
all 72
s 41
+ 74 0
v n5
s 76
* 77 8
s 78
= 75 79
imp 80 3
all 81
imp 82 3
* 0 79
+ 84 41
= 15 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
imp 92 3
imp 73 93
imp 94 3
imp 95 3
imp 24 96
imp 97 3
imp 98 3
all 99
imp 100 3
imp 101 3
all 102
imp 103 3
+ 5 0
+ 41 5
* 106 15
= 105 107
imp 108 3
all 109
imp 110 3
+ 34 5
* 112 8
= 105 113
imp 111 114
+ 107 0
= 116 5
imp 117 3
all 118
imp 119 3
imp 120 2
imp 121 3
imp 115 122
imp 123 3
imp 124 2
imp 104 125
all 126
all 127
imp 128 3
imp 4 129
all 130
all 131"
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
= 70 5
imp 904 89
all 905
imp 906 89
imp 192 108
imp 907 908
all 909
all 910
* 5 569
s 912
+ 913 1
= 914 258
imp 915 89
all 916
imp 917 89
+ 263 912
= 127 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 918 924
imp 925 89
imp 251 926
imp 236 927
all 928
all 929
= 722 219
imp 931 89
all 932
imp 933 89
+ 224 112
= 17 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 934 940
imp 941 89
imp 942 89
imp 930 943
imp 944 89
imp 945 89
imp 232 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
= 1 51
imp 954 955
all 956
all 957
= 722 859
imp 959 89
all 960
imp 961 89
+ 864 112
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 853 971
imp 972 89
imp 973 89
imp 232 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
= 169 576
imp 983 89
all 984
imp 985 89
* 5 747
s 987
+ 988 1
= 989 258
imp 990 89
all 991
imp 992 89
+ 263 987
= 127 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 251 1001
imp 986 1002
all 1003
all 1004
* 620 5
s 1006
= 722 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 112
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
imp 1020 89
imp 1005 1021
imp 1022 89
imp 1023 89
imp 232 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
* 1 112
= 5 1033
imp 1034 89
imp 1032 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 982 1040
all 1041
all 1042
all 1043
= 619 1007
imp 1045 89
all 1046
imp 1047 89
+ 1012 127
= 17 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1048 1054
imp 1055 89
imp 1056 89
imp 1005 1057
imp 1058 89
imp 1059 89
imp 232 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1032 104
imp 1068 1069
all 1070
all 1071
all 1072
all 1073
* 5 780
s 1075
+ 1076 1
= 1077 258
imp 1078 89
all 1079
imp 1080 89
+ 263 1075
= 127 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 251 1089
imp 740 1090
all 1091
all 1092
imp 1093 834
imp 1094 89
imp 1095 89
imp 232 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
+ 747 569
= 169 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 1090
all 1110
all 1111
* 252 112
s 1113
+ 1114 1
+ 569 127
s 1116
* 1117 5
s 1118
= 1115 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 1113
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1132 89
imp 1112 1133
imp 1134 89
imp 1135 89
imp 232 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1104 1144
all 1145
all 1146
imp 845 1147
all 1148
all 1149
all 1150
= 169 747
imp 1152 89
all 1153
imp 1154 89
imp 1155 1090
all 1156
all 1157
* 846 5
s 1159
= 619 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 127
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 89
imp 1158 1174
imp 1175 89
imp 1176 89
imp 232 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 986 1090
all 1186
all 1187
imp 1188 1021
imp 1189 89
imp 1190 89
imp 232 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 907
imp 1185 1200
imp 132 1201
all 1202
all 1203
all 1204
all 1205
all 1206
imp 845 302
all 1208
all 1209
imp 302 1210
all 1211
= 289 252
imp 1213 89
all 1214
imp 1215 89
imp 1199 108
imp 1185 1217
imp 132 1218
imp 1216 1219
all 1220
all 1221
all 1222
all 1223
all 1224
= 169 51
imp 1226 89
all 1227
imp 1228 89
imp 1229 272
all 1230
all 1231
* 216 5
s 1233
= 722 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 112
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
imp 1247 89
imp 1232 1248
imp 1249 89
imp 1250 89
imp 232 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
all 1259
imp 898 894
all 1261
all 1262
all 1263
* 5 216
s 1265
+ 1266 1
= 1267 258
imp 1268 89
all 1269
imp 1270 89
+ 263 1265
= 127 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 251 1279
imp 740 1280
all 1281
all 1282
imp 1283 834
imp 1284 89
imp 1285 89
imp 232 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
hyp
spec 892 216 1298
spec 1297 1 1299
+ 127 51
* 1301 17
= 289 1302
imp 1303 89
all 1304
imp 1305 89
+ 112 51
* 1307 5
= 289 1308
imp 1306 1309
+ 1302 1
= 1311 51
imp 1312 89
all 1313
imp 1314 89
imp 1315 191
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
all 1320
+ 252 51
* 1322 112
= 25 1323
imp 1324 89
all 1325
imp 1326 89
= 8 1302
imp 1327 1328
+ 1323 1
= 1330 17
imp 1331 89
all 1332
imp 1333 89
imp 1334 191
imp 1335 89
imp 1329 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
+ 17 51
* 1342 1
spec 902 1343 1298
spec 1341 51 1344
= 217 51
imp 1346 89
all 1347
imp 1348 89
spec 181 51 1298
= 217 1302
imp 1351 89
all 1352
imp 1353 89
= 217 1323
imp 1355 89
all 1356
imp 1357 89
= 1330 5
imp 1359 89
all 1360
imp 1361 89
= 217 5
imp 1363 89
all 1364
imp 1365 89
imp 1362 1366
imp 1358 1367
= 217 17
imp 1369 89
all 1370
imp 1371 89
imp 108 1366
imp 1372 1373
all 1374
spec 125 216 1298
spec 1375 1308 1376
spec 1368 51 1377
= 25 1302
imp 1379 89
all 1380
imp 1381 89
= 217 112
imp 1383 89
all 1384
imp 1385 89
imp 121 1366
imp 1386 1387
spec 1375 5 1376
spec 1388 1308 1389
imp 986 1280
all 1391
all 1392
imp 1393 1057
imp 1394 89
imp 1395 89
imp 232 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1229 1280
all 1405
all 1406
s 216
+ 1408 1
= 1409 1234
imp 1410 89
all 1411
imp 1412 89
+ 1239 216
= 17 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1413 1419
imp 1420 89
imp 1421 89
imp 1407 1422
imp 1423 89
imp 1424 89
imp 232 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
= 289 216
imp 1434 89
all 1435
imp 1436 89
imp 1155 1280
all 1438
all 1439
= 722 1160
imp 1441 89
all 1442
imp 1443 89
+ 1165 112
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1440 1453
imp 1454 89
imp 1455 89
imp 232 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 1366
imp 1433 1465
imp 417 1466
imp 1437 1467
= 619 1234
imp 1469 89
all 1470
imp 1471 89
+ 1239 127
= 17 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 1480 89
imp 1407 1481
imp 1482 89
imp 1483 89
imp 232 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
= 169 780
imp 1493 89
all 1494
imp 1495 89
imp 1496 1280
all 1497
all 1498
s 576
* 1500 5
s 1501
= 722 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 112
= 17 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 1515 89
imp 1499 1516
imp 1517 89
imp 1518 89
imp 232 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 108
imp 1492 1528
imp 1216 1529
imp 1437 1530
all 1531
imp 1393 1021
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
imp 1543 108
imp 1492 1544
imp 550 1545
imp 1437 1546
all 1547
all 1548
imp 1440 1174
imp 1550 89
imp 1551 89
imp 232 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 1544
imp 132 1561
imp 1437 1562
all 1563
all 1564
all 1565
spec 1224 216 1298
spec 1566 51 1567
spec 1549 17 1568
spec 1532 216 1569
spec 1468 5 1570
spec 293 51 1298
mp 1437 1571 1572
= 0 17
imp 1574 89
= 2 112
imp 1576 89
all 1577
imp 1578 89
= 0 1
imp 1580 89
imp 1581 302
imp 97 1582
spec 210 0 1298
spec 1583 17 1584
spec 97 17 1298
mp 1579 1585 1586
= 17 0
refl 0
law 1589
subst 191 0 17 1298 1590
mp 1588 1298 1591
intro 1592
mp 1575 1587 1593
mp 550 1573 1594
spec 1259 216 1298
mp 1433 1595 1596
mp 1404 1597 1298
mp 1372 1390 1598
* 51 17
+ 1600 1
= 1601 1302
imp 1602 89
all 1603
imp 1604 89
= 25 1600
imp 1606 89
all 1607
imp 1608 89
* 51 112
= 113 1610
imp 1611 89
all 1612
imp 1613 89
+ 1610 1
= 1615 5
imp 1616 89
all 1617
imp 1618 89
imp 1619 121
imp 1614 1620
= 128 17
imp 1622 89
all 1623
imp 1624 89
imp 108 692
imp 1625 1626
all 1627
spec 125 5 1298
spec 1628 218 1629
spec 1621 1308 1630
= 5 218
= 17 1
imp 1633 121
spec 110 5 1298
spec 1634 218 1635
= 1 1600
spec 56 5 1298
refl 218
law 1639
subst 1637 218 5 1638 1640
mp 1632 1636 1641
mp 1609 1631 1642
= 1311 1302
imp 1644 89
all 1645
imp 1646 89
= 1615 1323
imp 1648 89
all 1649
imp 1650 89
imp 1362 1619
imp 1651 1652
* 51 127
+ 1654 1
= 1655 17
imp 1656 89
all 1657
imp 1658 89
= 1655 5
imp 1660 89
all 1661
imp 1662 89
imp 108 1663
imp 1659 1664
all 1665
spec 125 218 1298
spec 1666 1308 1667
spec 1653 1308 1668
= 25 17
imp 1670 89
all 1671
imp 1672 89
= 289 1301
imp 1674 89
all 1675
imp 1676 89
= 289 1322
imp 1678 89
all 1679
imp 1680 89
* 1322 5
= 1615 1682
imp 1683 89
all 1684
imp 1685 89
imp 121 1686
imp 1681 1687
+ 569 51
= 289 1689
imp 1690 89
all 1691
imp 1692 89
* 1689 5
= 1601 1694
imp 1695 89
all 1696
imp 1697 89
imp 108 1698
imp 1693 1699
all 1700
= 1601 148
imp 1702 89
all 1703
imp 1704 89
imp 108 1705
imp 550 1706
all 1707
all 1708
spec 157 51 1298
spec 1709 1307 1710
spec 1701 5 1711
spec 1688 5 1712
+ 0 51
+ 1714 1
= 1715 1301
imp 1716 89
all 1717
imp 1718 89
= 289 1714
imp 1720 89
all 1721
imp 1722 89
= 1715 5
imp 1724 89
all 1725
imp 1726 89
imp 1727 302
imp 1723 1728
imp 108 302
imp 298 1730
all 1731
spec 125 51 1298
spec 1732 1714 1733
spec 1729 1307 1734
= 51 1714
= 51 1
imp 1737 302
spec 110 51 1298
spec 1738 1714 1739
= 1 1714
spec 3 51 1298
refl 1714
law 1743
subst 1741 1714 51 1742 1744
mp 1736 1740 1745
mp 1723 1735 1746
+ 1301 1
= 1748 1301
imp 1749 89
all 1750
imp 1751 89
= 1715 1322
imp 1753 89
all 1754
imp 1755 89
+ 1322 1
= 1757 5
imp 1758 89
all 1759
imp 1760 89
imp 1761 1727
imp 1756 1762
= 1715 17
imp 1764 89
all 1765
imp 1766 89
imp 108 1727
imp 1767 1768
all 1769
spec 125 1714 1298
spec 1770 1307 1771
spec 1763 1307 1772
= 289 51
imp 1774 89
all 1775
imp 1776 89
= 2 127
imp 1778 89
all 1779
imp 1780 89
= 2 252
imp 1782 89
all 1783
imp 1784 89
= 1715 532
imp 1786 89
all 1787
imp 1788 89
imp 302 1789
imp 1785 1790
= 2 569
imp 1792 89
all 1793
imp 1794 89
+ 0 17
+ 1796 1
+ 569 5
= 1797 1798
imp 1799 89
all 1800
imp 1801 89
imp 108 1802
imp 1795 1803
all 1804
= 1797 135
imp 1806 89
all 1807
imp 1808 89
imp 108 1809
imp 1579 1810
all 1811
all 1812
spec 144 0 1298
spec 1813 112 1814
spec 1805 51 1815
spec 1791 51 1816
spec 97 112 1298
mp 1781 1817 1818
spec 92 51 1298
mp 1777 1819 1820
mp 1719 1773 1821
= 1307 1307
= 1301 1
imp 1824 1761
spec 110 1307 1298
spec 1825 1307 1826
refl 1307
law 1828
mp 1823 1827 1829
mp 1752 1822 1830
mp 1719 1747 1831
mp 1677 1713 1832
spec 92 5 1298
mp 1673 1833 1834
mp 1605 1669 1835
= 1308 1308
= 1302 1
imp 1838 1362
spec 110 1308 1298
spec 1839 1308 1840
refl 1308
law 1842
mp 1837 1841 1843
mp 1647 1836 1844
mp 1605 1643 1845
mp 1382 1599 1846
mp 1354 1378 1847
= 1308 51
spec 1839 51 1840
= 1 5
refl 1
law 1852
subst 1851 1 0 1298 1853
add0 51
law 1855
subst 1774 0 1 1854 1856
+ 51 5
= 1 1858
= 289 1323
imp 1860 89
all 1861
imp 1862 89
imp 1863 1303
= 1330 51
imp 1865 89
all 1866
imp 1867 89
imp 1868 191
imp 1869 89
imp 1864 1870
imp 1871 89
imp 1872 1864
* 1689 127
= 25 1874
imp 1875 89
all 1876
imp 1877 89
= 8 1323
imp 1878 1879
+ 1874 1
= 1881 17
imp 1882 89
all 1883
imp 1884 89
imp 1885 191
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1889 1880
all 1890
spec 1263 1308 1298
spec 1891 51 1892
spec 1873 1 1893
mp 1319 1894 1298
= 1748 1302
imp 1896 89
all 1897
imp 1898 89
imp 1761 302
imp 1681 1900
spec 1732 1307 1733
spec 1901 1308 1902
mp 1677 1903 1832
* 1301 51
+ 1905 1
= 1906 1302
imp 1907 89
all 1908
imp 1909 89
= 1748 1905
imp 1911 89
all 1912
imp 1913 89
* 1322 51
= 1757 1915
imp 1916 89
all 1917
imp 1918 89
+ 1915 1
= 1920 5
imp 1921 89
all 1922
imp 1923 89
imp 1924 1761
imp 1919 1925
+ 1689 1
= 1927 17
imp 1928 89
all 1929
imp 1930 89
= 1927 5
imp 1932 89
all 1933
imp 1934 89
imp 108 1935
imp 1931 1936
all 1937
* 1307 51
spec 125 1307 1298
spec 1938 1939 1940
spec 1926 1308 1941
= 1307 1939
spec 1825 1939 1826
+ 51 112
= 1 1905
= 1905 1
* 1945 51
+ 51 127
* 1949 51
= 1950 1
* 51 51
* 112 51
+ 1952 1953
* 127 51
+ 1952 1955
= 1956 1
+ 51 1953
+ 51 1955
= 1959 289
spec 53 112 1298
refl 1958
law 1962
subst 1960 1953 112 1961 1963
+ 1 1955
= 1956 1965
spec 56 51 1298
refl 1954
law 1968
subst 1966 1952 51 1967 1969
subst 1957 1958 1945 1964 1970
* 1949 1
* 127 1
+ 55 1973
= 1972 1974
* 1858 1
+ 55 59
= 1976 1977
all 1978
spec 80 51 1298
spec 1979 112 1980
spec 1975 51 1981
subst 1951 1954 1945 1971 1982
= 1905 52
+ 1 127
= 128 1985
spec 15 112 1298
spec 1986 51 1987
refl 1939
law 1989
subst 1984 1307 1945 1988 1990
subst 1947 1948 1945 1983 1991
subst 1946 1939 1945 1992 1990
subst 1824 1945 1939 1993 1988
mp 1943 1944 1994
mp 1914 1942 1995
= 1920 1323
imp 1997 89
all 1998
imp 1999 89
imp 1362 1924
imp 2000 2001
* 1689 51
+ 2003 1
= 2004 17
imp 2005 89
all 2006
imp 2007 89
= 2004 5
imp 2009 89
all 2010
imp 2011 89
imp 108 2012
imp 2008 2013
all 2014
spec 125 1939 1298
spec 2015 1308 2016
spec 2002 1308 2017
= 1757 1322
imp 2019 89
all 2020
imp 2021 89
= 1920 1682
imp 2023 89
all 2024
imp 2025 89
imp 302 2026
imp 2022 2027
= 1927 1689
imp 2029 89
all 2030
imp 2031 89
* 1689 17
+ 2033 1
= 2034 1694
imp 2035 89
all 2036
imp 2037 89
imp 108 2038
imp 2032 2039
all 2040
+ 576 51
+ 2042 1
= 2043 112
imp 2044 89
all 2045
imp 2046 89
* 2042 17
+ 2048 1
= 2049 148
imp 2050 89
all 2051
imp 2052 89
imp 108 2053
imp 2047 2054
all 2055
all 2056
spec 157 1307 1298
spec 2057 1307 2058
spec 2041 51 2059
spec 2028 5 2060
spec 92 1307 1298
mp 1752 2061 2062
imp 1464 302
imp 1294 302
all 2065
spec 1211 216 1298
mp 1437 2067 1572
spec 2066 17 2068
spec 2064 5 2069
mp 1404 2070 1298
mp 298 2063 2071
mp 1910 2018 2072
mp 1647 2073 1844
mp 1910 1996 2074
mp 1899 1904 2075
mp 1306 1895 2076
refl 289
law 2078
subst 1859 289 1308 2077 2079
subst 1838 289 51 1857 2080
mp 1849 1850 2081
mp 1315 1848 2082
mp 1349 1350 2083
intro 2084
+ 620 1
= 2086 1160
imp 2087 89
all 2088
imp 2089 89
+ 1165 252
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 2098 89
imp 1440 2099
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
imp 1872 191
imp 2110 2111
= 619 1502
imp 2113 89
all 2114
imp 2115 89
+ 1507 127
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 2124 89
imp 1499 2125
imp 2126 89
imp 2127 89
imp 232 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 289 2033
imp 2137 89
all 2138
imp 2139 89
= 289 1682
imp 2140 2141
= 2034 51
imp 2143 89
all 2144
imp 2145 89
imp 2146 191
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 191
imp 2136 2151
all 2152
spec 2153 5 1298
spec 2112 1 2154
mp 1404 2155 1298
mp 1319 2156 1298
mp 191 2085 2157
mp 89 1298 2158
intro 2159
gen 2160
mp 1321 1345 2161
intro 2162
dne 2163
mp 89 1298 2164
intro 2165
gen 2166
mp 1296 1300 2167
intro 2168
dne 2169
intro 2170
intro 2171
gen 2172
gen 2173
intro 2174
mp 894 1298 1298
intro 2176
intro 2177
mp 897 1298 2178
intro 2179
dne 2180
mp 432 2181 1298
intro 2182
intro 2183
gen 2184
gen 2185
gen 2186
mp 1264 2175 2187
intro 2188
imp 1229 927
all 2190
all 2191
imp 2192 1248
imp 2193 89
imp 2194 89
imp 232 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
spec 56 1 1298
* 112 127
s 2205
+ 2206 1
= 2207 1234
imp 2208 89
all 2209
imp 2210 89
+ 1239 2205
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2219 89
imp 2192 2220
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
imp 954 2231
spec 887 1 1298
spec 886 0 2233
spec 2232 51 2234
spec 287 1 1298
mp 287 2235 2236
subst 2203 55 1 2204 2237
gen 2238
mp 1260 2189 2239
intro 2240
= 311 5
imp 2242 89
all 2243
imp 2244 89
imp 192 121
imp 2245 2246
spec 910 5 1298
spec 2247 1 2248
+ 252 1
= 2250 127
imp 2251 89
all 2252
imp 2253 89
v n10
* 5 2255
s 2256
+ 2257 1
= 2258 258
imp 2259 89
all 2260
imp 2261 89
+ 263 2256
= 127 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 251 2270
imp 1496 2271
all 2272
all 2273
= 2086 1502
imp 2275 89
all 2276
imp 2277 89
+ 1507 252
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2286 89
imp 2274 2287
imp 2288 89
imp 2289 89
imp 232 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 1155 2271
all 2299
all 2300
imp 2301 1453
imp 2302 89
imp 2303 89
imp 232 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 2245
imp 2298 2313
imp 2254 2314
+ 569 1
= 2316 252
imp 2317 89
all 2318
imp 2319 89
= 169 2255
imp 2321 89
all 2322
imp 2323 89
v n11
* 5 2325
s 2326
+ 2327 1
= 2328 258
imp 2329 89
all 2330
imp 2331 89
+ 263 2326
= 127 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
imp 251 2340
imp 2324 2341
all 2342
all 2343
s 747
* 2345 5
s 2346
= 619 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 127
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
imp 2360 89
imp 2344 2361
imp 2362 89
imp 2363 89
imp 232 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 1496 2341
all 2373
all 2374
imp 2375 1516
imp 2376 89
imp 2377 89
imp 232 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 907
imp 2372 2387
imp 2320 2388
all 2389
+ 576 1
= 2391 112
imp 2392 89
all 2393
imp 2394 89
= 169 2325
imp 2396 89
all 2397
imp 2398 89
v n12
* 5 2400
s 2401
+ 2402 1
= 2403 258
imp 2404 89
all 2405
imp 2406 89
+ 263 2401
= 127 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
imp 251 2415
imp 2399 2416
all 2417
all 2418
s 780
* 2420 5
s 2421
= 619 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 127
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2419 2436
imp 2437 89
imp 2438 89
imp 232 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 986 2416
all 2448
all 2449
imp 2450 1021
imp 2451 89
imp 2452 89
imp 232 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 907
imp 2447 2462
imp 2395 2463
all 2464
all 2465
v n13
* 5 2467
s 2468
+ 2469 1
= 2470 258
imp 2471 89
all 2472
imp 2473 89
+ 263 2468
= 127 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
imp 251 2482
imp 1155 2483
all 2484
all 2485
imp 2486 1174
imp 2487 89
imp 2488 89
imp 232 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 986 2483
all 2498
all 2499
imp 2500 1021
imp 2501 89
imp 2502 89
imp 232 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 907
imp 2497 2512
imp 132 2513
all 2514
all 2515
all 2516
spec 1206 127 1298
spec 2517 112 2518
spec 2466 17 2519
spec 2390 5 2520
spec 2315 1 2521
mp 132 2522 1298
mp 1185 2523 1298
mp 1199 2524 1298
mp 907 2249 2525
imp 302 1581
spec 189 0 1298
spec 2527 1 2528
imp 2312 302
imp 740 2341
all 2531
all 2532
imp 2533 834
imp 2534 89
imp 2535 89
imp 232 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 302
all 2545
spec 1211 127 1298
mp 1216 2547 1298
spec 2546 17 2548
spec 2530 1 2549
mp 1199 2550 1298
mp 302 2529 2551
mp 1580 2552 1854
intro 2553
mp 192 2526 2554
intro 2555
intro 2556
intro 2557
intro 2558
gen 2559
gen 2560
gen 2561
gen 2562
gen 2563
mp 1225 2241 2564
intro 2565
imp 982 302
all 2567
imp 1209 2568
all 2569
imp 954 302
all 2571
ind 1209
imp 236 830
all 2574
all 2575
imp 2576 943
imp 2577 89
imp 2578 89
imp 232 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 955
spec 957 5 1298
spec 2588 1 2589
mp 954 2590 1298
subst 1851 1 51 2591 1853
subst 302 51 1 2592 1820
intro 2593
gen 2594
mp 2572 2573 2595
= 169 1500
imp 2597 89
all 2598
imp 2599 89
imp 2600 1002
all 2601
all 2602
s 620
* 2604 5
s 2605
= 722 2606
imp 2607 89
all 2608
imp 2609 89
* 1 2606
+ 2611 112
= 17 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2610 2617
imp 2618 89
imp 2619 89
imp 2603 2620
imp 2621 89
imp 2622 89
imp 232 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 1158 1453
imp 2632 89
imp 2633 89
imp 232 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
* 1 127
= 5 2643
imp 2644 89
imp 2642 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2631 2650
imp 850 1090
all 2652
all 2653
imp 2654 971
imp 2655 89
imp 2656 89
imp 232 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 986 2271
all 2666
all 2667
imp 2668 1021
imp 2669 89
imp 2670 89
imp 232 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
* 1 252
= 5 2680
imp 2681 89
imp 2679 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2665 2687
all 2688
spec 1043 17 1298
spec 2689 5 2690
spec 2651 1 2691
mp 982 2692 1298
= 1 17
mp 1034 1298 1298
intro 2695
intro 2696
mp 1036 1298 2697
intro 2698
dne 2699
refl 5
law 2701
subst 2694 5 1033 2700 2702
spec 309 1 1298
spec 308 112 2704
imp 2642 302
spec 2706 1 1298
mp 1032 1298 1298
intro 2708
intro 2709
mp 1036 1298 2710
intro 2711
dne 2712
mp 1032 2707 2713
mp 302 2705 2714
mp 417 2715 1298
subst 302 1033 5 2703 2716
mp 298 1298 2717
intro 2718
gen 2719
mp 1039 2693 2720
intro 2721
dne 2722
intro 2723
gen 2724
intro 2725
gen 2726
mp 2570 2596 2727
intro 2728
gen 2729
mp 1212 2566 2730
intro 2731
imp 2544 89
all 2733
imp 740 2416
all 2735
all 2736
imp 2737 834
imp 2738 89
imp 2739 89
imp 232 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
spec 892 252 1298
spec 2751 1 2752
= 1973 112
imp 2754 89
all 2755
imp 2756 89
* 252 1
= 2758 5
imp 2759 89
all 2760
imp 2761 89
imp 2375 2287
imp 2763 89
imp 2764 89
imp 232 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
* 569 112
s 2774
+ 2775 1
= 2776 1502
imp 2777 89
all 2778
imp 2779 89
+ 1507 2774
= 17 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 2788 89
imp 2375 2789
imp 2790 89
imp 2791 89
imp 232 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2324 2416
all 2801
all 2802
* 576 127
s 2804
+ 2805 1
= 2806 2347
imp 2807 89
all 2808
imp 2809 89
+ 2352 2804
= 17 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
imp 2818 89
imp 2803 2819
imp 2820 89
imp 2821 89
imp 232 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
= 722 2347
imp 2831 89
all 2832
imp 2833 89
+ 2352 112
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 2842 89
imp 2803 2843
imp 2844 89
imp 2845 89
imp 232 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
* 127 5
= 2855 1
imp 2854 2856
imp 2830 2857
imp 2399 2483
all 2859
all 2860
imp 2861 2436
imp 2862 89
imp 2863 89
imp 232 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
= 722 2422
imp 2873 89
all 2874
imp 2875 89
+ 2427 112
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2861 2885
imp 2886 89
imp 2887 89
imp 232 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 104
imp 2872 2897
all 2898
v n14
* 5 2900
s 2901
+ 2902 1
= 2903 258
imp 2904 89
all 2905
imp 2906 89
+ 263 2901
= 127 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
imp 251 2915
imp 986 2916
all 2917
all 2918
imp 2919 1057
imp 2920 89
imp 2921 89
imp 232 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2919 1021
imp 2931 89
imp 2932 89
imp 232 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 104
imp 2930 2942
all 2943
all 2944
spec 1073 569 1298
spec 2945 127 2946
spec 2899 311 2947
spec 2858 17 2948
imp 568 2416
all 2950
all 2951
* 356 5
s 2953
= 2806 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 2804
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
imp 2967 89
imp 2952 2968
imp 2969 89
imp 2970 89
imp 232 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
+ 2325 576
= 169 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 2416
all 2985
all 2986
* 576 112
s 2988
+ 2989 1
+ 780 252
s 2991
* 2992 5
s 2993
= 2990 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 2988
= 17 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
imp 3007 89
imp 2987 3008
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
imp 2461 3019
imp 740 2483
all 3021
all 3022
imp 3023 834
imp 3024 89
imp 3025 89
imp 232 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
+ 2400 569
= 169 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 2483
all 3040
all 3041
* 747 112
s 3043
+ 3044 1
+ 2255 127
s 3046
* 3047 5
s 3048
= 3045 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 3043
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3042 3063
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
imp 3034 3074
all 3075
+ 846 1
= 3077 2347
imp 3078 89
all 3079
imp 3080 89
+ 2352 569
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 3089 89
imp 2344 3090
imp 3091 89
imp 3092 89
imp 232 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 2419 2885
imp 3102 89
imp 3103 89
imp 232 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 740 2916
all 3113
all 3114
imp 3115 834
imp 3116 89
imp 3117 89
imp 232 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
+ 2467 569
= 169 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 2916
all 3132
all 3133
+ 2325 127
s 3135
* 3136 5
s 3137
= 1115 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 1113
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 89
imp 3134 3152
imp 3153 89
imp 3154 89
imp 232 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3126 3163
all 3164
all 3165
imp 3112 3166
v n15
* 5 3168
s 3169
+ 3170 1
= 3171 258
imp 3172 89
all 3173
imp 3174 89
+ 263 3169
= 127 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3175 3181
imp 3182 89
imp 251 3183
imp 740 3184
all 3185
all 3186
imp 3187 834
imp 3188 89
imp 3189 89
imp 232 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 1109 3184
all 3199
all 3200
imp 3201 1133
imp 3202 89
imp 3203 89
imp 232 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3198 3212
all 3213
all 3214
imp 3034 3215
all 3216
spec 1150 569 1298
spec 3217 252 3218
spec 3167 112 3219
mp 3101 3220 1298
spec 3076 5 3221
spec 3020 1 3222
mp 2544 3223 1298
subst 2979 532 127 1298 3224
mp 2800 2949 3225
mp 2773 3226 1298
= 311 311
= 1973 2855
imp 3229 89
spec 3230 1 1298
refl 311
law 3232
mp 3228 3231 3233
intro 3234
subst 2762 311 17 3227 3235
mp 2757 1298 3236
intro 3237
gen 3238
mp 2734 2753 3239
intro 3240
dne 3241
mp 315 1298 3242
intro 3243
gen 3244
mp 131 1298 3245
intro 3246
dne 3247
intro 3248
intro 3249
intro 3250
gen 3251
gen 3252
gen 3253
gen 3254
gen 3255
mp 1207 2732 3256
intro 3257
+ 747 846
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 1090
all 3264
all 3265
+ 569 618
s 3267
* 3268 5
s 3269
= 1115 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 1113
= 17 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
imp 3283 89
imp 3266 3284
imp 3285 89
imp 3286 89
imp 232 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 2665 3295
all 3296
imp 1146 3297
all 3298
imp 236 1002
all 3300
all 3301
imp 3302 943
imp 3303 89
imp 3304 89
imp 232 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
+ 576 0
= 169 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 1002
all 3319
all 3320
* 127 112
s 3322
+ 3323 1
+ 252 0
s 3325
* 3326 5
s 3327
= 3324 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 3322
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 3341 89
imp 3321 3342
imp 3343 89
imp 3344 89
imp 232 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3313 3353
all 3354
ind 1146
+ 747 0
= 169 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 1090
all 3362
all 3363
+ 569 0
s 3365
* 3366 5
s 3367
= 722 3368
imp 3369 89
all 3370
imp 3371 89
* 1 3368
+ 3373 112
= 17 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3372 3379
imp 3380 89
imp 3381 89
imp 3364 3382
imp 3383 89
imp 3384 89
imp 232 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
= 1 69
= 70 17
imp 236 1090
all 3396
all 3397
imp 3398 943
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
imp 3409 955
spec 957 112 1298
spec 3410 1 3411
mp 3313 3412 1298
subst 1851 1 51 3413 1853
spec 53 5 1298
subst 3395 51 1 3414 3415
refl 59
law 3417
subst 3394 59 5 3416 3418
imp 568 1090
all 3420
all 3421
= 2086 2954
imp 3423 89
all 3424
imp 3425 89
+ 2959 252
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 3434 89
imp 3422 3435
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
+ 17 0
+ 112 0
= 1 3448
add0 17
law 3450
refl 3447
law 3452
subst 3449 3447 17 3451 3453
subst 3446 17 3447 3454 1298
subst 3393 5 59 3419 3455
intro 3456
gen 3457
mp 3355 3356 3458
imp 2600 2271
all 3460
all 3461
imp 3462 2620
imp 3463 89
imp 3464 89
imp 232 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 1155 2341
all 3474
all 3475
imp 3476 1453
imp 3477 89
imp 3478 89
imp 232 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
* 1 569
= 5 3488
imp 3489 89
imp 3487 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3473 3495
imp 850 2341
all 3497
all 3498
imp 3499 971
imp 3500 89
imp 3501 89
imp 232 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
* 1 576
= 5 3511
imp 3512 89
imp 2461 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3510 3518
all 3519
spec 1043 127 1298
spec 3520 5 3521
spec 3496 1 3522
mp 2665 3523 1298
+ 780 1500
= 169 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 2271
all 3530
all 3531
* 569 127
s 3533
+ 3534 1
+ 576 620
s 3536
* 3537 5
s 3538
= 3535 3539
imp 3540 89
all 3541
imp 3542 89
* 1 3539
+ 3544 3533
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3543 3550
imp 3551 89
imp 3552 89
imp 3532 3553
imp 3554 89
imp 3555 89
imp 232 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
+ 2255 2345
= 169 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 2341
all 3570
all 3571
s 3259
* 3573 5
s 3574
= 722 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 112
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3572 3589
imp 3590 89
imp 3591 89
imp 232 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
* 311 252
* 2855 569
= 3602 1
* 112 2680
* 127 912
= 3605 1973
subst 2694 5 2680 1298 2702
refl 3604
law 3608
subst 3606 2680 5 3607 3609
* 1 854
= 1 3605
= 3605 1
* 1033 252
* 5 127
* 3615 1
* 5 1973
= 3616 3617
spec 86 1 1298
spec 85 112 3619
spec 3618 252 3620
= 3602 3488
= 1973 2643
spec 66 112 1298
spec 3623 1 3624
refl 3601
law 3626
subst 3622 311 1033 3625 3627
= 1 3602
* 2855 1
* 127 59
= 3630 3631
* 252 5
* 3633 1
* 252 59
= 3634 3635
all 3636
spec 86 112 1298
spec 3637 1 3638
spec 3632 252 3639
subst 3629 3601 3604 3640 3627
subst 3613 3601 3614 3628 3641
subst 3613 3614 3611 3621 3642
subst 3612 3604 3611 3643 3609
subst 3603 3614 3611 3621 3628
subst 3603 3611 3604 3644 3645
subst 3603 3604 148 3610 3646
imp 568 2341
all 3648
all 3649
* 2804 780
s 3651
+ 3652 1
= 3653 2954
imp 3654 89
all 3655
imp 3656 89
+ 2959 3651
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3665 89
imp 3650 3666
imp 3667 89
imp 3668 89
imp 232 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
s 133
+ 127 168
+ 252 112
s 3680
= 3681 1
+ 17 127
+ 51 3683
+ 252 356
= 1 3685
= 3685 1
+ 51 17
+ 127 3688
+ 252 1945
= 3690 1
+ 51 133
+ 51 3680
= 3693 289
+ 1 252
= 2250 3695
spec 15 127 1298
spec 3696 17 3697
refl 3692
law 3699
subst 3694 133 3683 3698 3700
+ 252 289
+ 51 2250
= 3702 3703
+ 569 8
+ 5 2316
= 3705 3706
all 3707
spec 34 127 1298
spec 3708 51 3709
spec 3704 17 3710
subst 3691 3692 3684 3701 3711
= 3685 2250
= 356 1
+ 1 112
= 113 3715
spec 15 17 1298
spec 3716 51 3717
= 1 1307
= 1307 1
s 3447
s 3448
= 3722 193
refl 3721
law 3724
subst 3723 3447 17 3451 3725
addS 17 0
law 3727
subst 3720 3721 168 3726 3728
refl 1342
law 3730
subst 3719 1342 168 3729 3731
subst 3714 1342 3688 3718 3732
refl 3679
law 3734
subst 3713 168 3688 3733 3735
subst 3687 3689 3684 3712 3736
subst 3686 3679 3684 3737 3735
+ 3683 51
+ 112 252
+ 3740 51
= 3741 1
+ 17 1949
+ 112 289
+ 51 113
= 3744 3745
+ 127 8
+ 5 128
= 3747 3748
all 3749
spec 34 17 1298
spec 3750 51 3751
spec 3746 127 3752
+ 17 1301
+ 112 1322
= 3755 113
spec 3696 51 3697
refl 3754
law 3758
subst 3756 1301 1949 3757 3759
+ 3740 1
+ 112 2250
= 3761 3762
+ 127 5
+ 3764 1
= 3765 3747
all 3766
spec 23 17 1298
spec 3767 127 3768
spec 3763 51 3769
subst 3742 3754 3743 3760 3770
subst 3742 3743 3684 3753 3771
s 3683
= 1 3741
+ 3683 0
s 3775
+ 3740 0
s 3777
= 3778 193
add0 3683
law 3780
refl 3776
law 3782
subst 3779 3775 3683 3781 3783
addS 3683 0
law 3785
subst 3742 3776 3773 3784 3786
refl 3739
law 3788
subst 3774 3739 3773 3787 3789
= 3681 193
refl 3678
law 3792
subst 3791 133 3683 3698 3793
subst 3682 3773 3739 3790 3794
subst 3682 3739 3684 3772 3795
subst 3682 3684 3679 3738 3796
+ 780 576
= 169 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 2271
all 3803
all 3804
+ 576 252
s 3806
* 3807 5
s 3808
= 2776 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 2774
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3805 3823
imp 3824 89
imp 3825 89
imp 232 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
+ 2255 747
= 169 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 2341
all 3840
all 3841
s 1105
* 3843 5
s 3844
= 722 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 112
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
imp 3858 89
imp 3842 3859
imp 3860 89
imp 3861 89
imp 232 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
s 3835
= 169 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 2341
all 3876
all 3877
* 112 780
s 3879
+ 3880 1
s 3843
* 3882 5
s 3883
= 3881 3884
imp 3885 89
all 3886
imp 3887 89
* 1 3884
+ 3889 3879
= 17 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3888 3895
imp 3896 89
imp 3897 89
imp 3878 3898
imp 3899 89
imp 3900 89
imp 232 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3870 3909
imp 850 2416
all 3911
all 3912
* 112 2255
s 3914
+ 3915 1
= 3916 859
imp 3917 89
all 3918
imp 3919 89
+ 864 3914
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 3928 89
imp 3913 3929
imp 3930 89
imp 3931 89
imp 232 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 2748 3940
all 3941
spec 887 252 1298
spec 3942 133 3943
spec 3910 311 3944
= 2990 3845
imp 3946 89
all 3947
imp 3948 89
+ 3850 2988
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
imp 3957 89
imp 3842 3958
imp 3959 89
imp 3960 89
imp 232 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3487 3969
spec 3970 1 1298
mp 2679 3971 1298
mp 3834 3945 3972
subst 3677 3678 3679 3797 3973
subst 3600 3601 148 3647 3974
intro 3975
mp 2681 1298 1298
intro 3977
intro 3978
mp 2683 1298 3979
intro 3980
dne 3981
mp 2681 3976 3982
intro 3983
mp 2679 1298 1298
intro 3985
intro 3986
mp 2683 1298 3987
intro 3988
dne 3989
mp 2679 3984 3990
intro 3991
mp 2684 3992 1298
mp 3564 1298 3993
intro 3994
gen 3995
mp 2686 3524 3996
intro 3997
dne 3998
intro 3999
gen 4000
intro 4001
gen 4002
mp 3299 3459 4003
intro 4004
gen 4005
gen 4006
gen 4007
mp 1151 3258 4008
intro 4009
= 619 2606
imp 4011 89
all 4012
imp 4013 89
+ 2611 127
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 89
imp 2603 4023
imp 4024 89
imp 4025 89
imp 232 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 2631 104
imp 4034 4035
all 4036
all 4037
imp 1072 4038
all 4039
= 619 219
imp 4041 89
all 4042
imp 4043 89
+ 224 127
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 2576 4053
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 2587 104
imp 4064 4065
all 4066
all 4067
ind 1072
imp 3313 955
spec 957 17 1298
spec 4070 1 4071
mp 2587 4072 1298
subst 1851 1 51 4073 1853
spec 4070 5 4071
mp 4064 4075 1298
subst 1633 51 1 4074 4076
intro 4077
intro 4078
gen 4079
gen 4080
mp 4068 4069 4081
= 17 2643
imp 4083 89
imp 2642 4084
imp 4085 89
imp 4086 89
all 4087
= 169 2345
imp 4089 89
all 4090
imp 4091 89
imp 4092 1090
all 4093
all 4094
s 846
* 4096 5
s 4097
= 722 4098
imp 4099 89
all 4100
imp 4101 89
* 1 4098
+ 4103 112
= 17 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4102 4109
imp 4110 89
imp 4111 89
imp 4095 4112
imp 4113 89
imp 4114 89
imp 232 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 2274 1516
imp 4124 89
imp 4125 89
imp 232 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 2682
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4123 4139
imp 850 2271
all 4141
all 4142
imp 4143 971
imp 4144 89
imp 4145 89
imp 232 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 986 2341
all 4155
all 4156
imp 4157 1021
imp 4158 89
imp 4159 89
imp 232 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 3490
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4154 4173
all 4174
spec 1043 112 1298
spec 4175 17 4176
spec 4140 5 4177
mp 4034 4178 1298
= 17 2680
imp 4180 89
imp 4134 4181
imp 4182 89
imp 4183 89
all 4184
= 619 4098
imp 4186 89
all 4187
imp 4188 89
+ 4103 127
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 89
imp 4095 4198
imp 4199 89
imp 4200 89
imp 232 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
= 169 2420
imp 4210 89
all 4211
imp 4212 89
imp 4213 2271
all 4214
all 4215
s 1500
* 4217 5
s 4218
= 722 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 112
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 89
imp 4216 4233
imp 4234 89
imp 4235 89
imp 232 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 2344 2843
imp 4245 89
imp 4246 89
imp 232 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 3490
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4244 4260
spec 3520 112 3521
spec 4261 5 4262
mp 4209 4263 1298
= 112 17
= 127 1
* 17 569
= 4267 1
= 1 112
mp 4180 1298 1298
intro 4270
intro 4271
mp 4182 1298 4272
intro 4273
dne 4274
refl 17
law 4276
subst 4269 17 2680 4275 4277
= 4267 3488
imp 2274 2125
imp 4280 89
imp 4281 89
imp 232 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
= 2086 2347
imp 4291 89
all 4292
imp 4293 89
+ 2352 252
= 17 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
imp 4302 89
imp 2344 4303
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
imp 4255 1633
imp 4314 4315
imp 3112 104
imp 2447 4317
all 4318
spec 4319 5 1298
spec 4316 1 4320
= 112 253
imp 4322 89
imp 4290 4323
mp 4290 1298 1298
intro 4325
intro 4326
mp 4324 1298 4327
intro 4328
dne 4329
mp 4290 4321 4330
mp 4134 1298 1298
intro 4332
intro 4333
mp 4182 1298 4334
intro 4335
dne 4336
mp 4134 4331 4337
refl 253
law 4339
subst 4279 5 1 4338 4340
subst 4268 2680 17 4278 4341
mp 4322 1298 1298
intro 4343
intro 4344
mp 4324 1298 4345
intro 4346
dne 4347
subst 4266 253 17 4342 4348
mp 4265 1298 4349
intro 4350
gen 4351
mp 4185 4264 4352
intro 4353
dne 4354
mp 37 1298 4355
intro 4356
gen 4357
mp 4088 4179 4358
intro 4359
dne 4360
intro 4361
intro 4362
gen 4363
gen 4364
intro 4365
gen 4366
mp 4040 4082 4367
gen 4368
mp 1074 4010 4369
intro 4370
imp 4088 89
= 112 2680
imp 4373 89
imp 4134 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
* 620 17
s 4380
= 7 4381
imp 4382 89
all 4383
imp 4384 89
* 1 4381
+ 4386 5
= 112 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
imp 4394 89
all 4395
= 252 244
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 242 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
all 4406
spec 393 5 1298
spec 4407 1 4408
spec 391 112 4409
= 127 3488
imp 4411 89
imp 4255 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
spec 4415 1 1298
= 127 225
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 223 4423
imp 4424 89
= 569 244
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 242 4430
imp 4431 89
= 569 1082
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 1081 4437
imp 4438 89
imp 4432 4439
imp 1155 4440
all 4441
all 4442
= 169 1160
imp 4444 89
all 4445
imp 4446 89
+ 1165 17
= 127 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4447 4453
imp 4454 89
imp 4455 89
imp 4443 4456
imp 4457 89
imp 4458 89
imp 4425 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
spec 4132 17 1298
s 1600
= 217 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 51
= 112 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
* 256 127
s 4480
= 989 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 987
= 252 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
imp 804 4494
imp 986 4495
all 4496
all 4497
imp 4498 4395
imp 4499 89
imp 4500 89
imp 4479 4501
imp 4502 89
spec 4462 5 1298
mp 4479 1298 1298
= 722 2345
imp 4506 89
all 4507
imp 4508 89
= 7 441
imp 4510 89
all 4511
imp 4512 89
* 1 441
+ 4514 5
= 569 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
s 356
* 4523 252
s 4524
= 1077 4525
imp 4526 89
all 4527
imp 4528 89
* 1 4525
+ 4530 1075
= 569 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4529 4536
imp 4537 89
imp 4522 4538
imp 4509 4539
* 256 569
s 4541
= 2258 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 2256
= 576 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 585 4555
imp 4213 4556
all 4557
spec 4558 5 1298
spec 4540 1 4559
= 2391 1500
imp 4561 89
all 4562
imp 4563 89
= 722 747
imp 4565 89
all 4566
imp 4567 89
+ 747 1
= 4569 5
imp 4570 89
all 4571
imp 4572 89
= 722 5
imp 4574 89
all 4575
imp 4576 89
imp 4573 4577
imp 4568 4578
= 619 17
imp 4580 89
all 4581
imp 4582 89
= 619 5
imp 4584 89
all 4585
imp 4586 89
imp 108 4587
imp 4583 4588
all 4589
spec 125 6 1298
spec 4590 569 4591
spec 4579 846 4592
mp 986 4593 1298
spec 102 569 1298
mp 4564 4594 4595
mp 2600 4560 4596
mp 804 4597 1298
intro 4598
intro 4599
gen 4600
gen 4601
mp 4498 1298 4602
mp 4394 4603 1298
intro 4604
mp 4500 4505 4605
intro 4606
mp 4503 4504 4607
intro 4608
mp 4464 4465 4609
intro 4610
mp 4134 1298 4611
* 2604 17
s 4613
= 914 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 912
= 112 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
= 619 4614
imp 4628 89
all 4629
imp 4630 89
+ 4619 127
= 112 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
* 4096 112
s 4640
= 2086 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 252
= 127 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
= 7 4641
imp 4655 89
all 4656
imp 4657 89
+ 4646 5
= 127 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 4266
imp 4654 4667
* 4217 127
s 4669
= 169 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 17
= 252 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
= 7 4670
imp 4684 89
all 4685
imp 4686 89
+ 4675 5
= 252 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 104
imp 4683 4696
all 4697
= 169 441
imp 4699 89
all 4700
imp 4701 89
+ 4514 17
= 569 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4702 4708
imp 4709 89
imp 4522 104
imp 4710 4711
all 4712
all 4713
= 576 519
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 517 4719
imp 4720 89
= 576 674
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 673 4726
imp 4727 89
imp 4728 104
imp 4721 4729
all 4730
all 4731
all 4732
spec 687 17 1298
spec 4733 5 4734
spec 4714 618 4735
spec 4698 112 4736
spec 4668 2680 4737
mp 4639 4738 1298
= 2086 620
imp 4740 89
all 4741
imp 4742 89
= 3077 846
imp 4744 89
all 4745
imp 4746 89
* 846 112
s 4748
= 7 4749
imp 4750 89
all 4751
imp 4752 89
* 1 4749
+ 4754 5
= 127 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4753 4760
imp 4761 89
= 817 4641
imp 4763 89
all 4764
imp 4765 89
+ 4646 815
= 127 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4762 4774
imp 4747 4775
imp 2600 4495
all 4777
spec 4778 127 1298
spec 4776 1 4779
spec 92 618 1298
mp 4743 4780 4781
mp 4394 4782 1298
mp 4627 4739 4783
mp 4373 4612 4784
intro 4785
mp 4376 4418 4786
intro 4787
mp 4417 1298 4788
intro 4789
gen 4790
mp 4396 4410 4791
intro 4792
dne 4793
intro 4794
mp 970 1298 1298
intro 4796
intro 4797
mp 972 1298 4798
intro 4799
dne 4800
mp 970 4795 4801
intro 4802
mp 853 1298 1298
intro 4804
intro 4805
mp 972 1298 4806
intro 4807
dne 4808
mp 853 4803 4809
intro 4810
mp 973 1298 1298
intro 4812
intro 4813
mp 975 1298 4814
intro 4815
dne 4816
mp 973 4811 4817
intro 4818
mp 232 1298 1298
intro 4820
intro 4821
mp 975 1298 4822
intro 4823
dne 4824
mp 232 4819 4825
intro 4826
mp 976 4827 1298
mp 4379 1298 4828
intro 4829
gen 4830
mp 978 1298 4831
intro 4832
dne 4833
mp 4372 1298 4834
intro 4835
gen 4836
mp 981 1298 4837
intro 4838
dne 4839
intro 4840
gen 4841
gen 4842
gen 4843
mp 1044 4371 4844
intro 4845
= 5 51
= 17 51
= 619 4466
imp 4849 89
all 4850
imp 4851 89
+ 4471 127
= 112 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4852 4858
imp 4859 89
= 7 4466
imp 4861 89
all 4862
imp 4863 89
+ 4471 5
= 112 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
= 112 1
imp 4872 4873
imp 4860 4874
s 1610
= 169 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 17
= 127 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
= 7 4876
imp 4890 89
all 4891
imp 4892 89
+ 4881 5
= 127 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4893 4899
imp 4900 89
imp 4901 104
imp 4889 4902
all 4903
= 569 519
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 517 4909
imp 4910 89
= 569 674
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 673 4916
imp 4917 89
imp 4918 104
imp 4911 4919
all 4920
all 4921
all 4922
spec 687 5 1298
spec 4923 1 4924
spec 685 0 4925
spec 4904 17 4926
spec 4875 51 4927
mp 942 4928 1298
mp 232 4929 1298
intro 4930
mp 942 1298 1298
intro 4932
intro 4933
mp 944 1298 4934
intro 4935
dne 4936
mp 942 4931 4937
intro 4938
mp 930 1298 1298
intro 4940
intro 4941
mp 944 1298 4942
intro 4943
dne 4944
mp 930 4939 4945
intro 4946
mp 945 1298 1298
intro 4948
intro 4949
mp 947 1298 4950
intro 4951
dne 4952
mp 945 4947 4953
intro 4954
mp 947 1298 4822
intro 4956
dne 4957
mp 232 4955 4958
intro 4959
mp 948 4960 1298
mp 4848 1298 4961
intro 4962
gen 4963
mp 950 1298 4964
intro 4965
dne 4966
mp 4847 1298 4967
intro 4968
gen 4969
mp 953 1298 4970
intro 4971
dne 4972
intro 4973
gen 4974
gen 4975
mp 958 4846 4976
intro 4977
+ 148 1
= 4979 17
imp 4980 89
all 4981
imp 4982 89
= 113 148
imp 4984 89
all 4985
imp 4986 89
= 128 146
imp 4988 89
all 4989
imp 4990 89
= 147 5
imp 4992 89
all 4993
imp 4994 89
imp 4995 692
imp 4991 4996
= 2250 17
imp 4998 89
all 4999
imp 5000 89
= 2250 5
imp 5002 89
all 5003
imp 5004 89
imp 108 5005
imp 5001 5006
all 5007
spec 125 17 1298
spec 5008 70 5009
spec 4997 5 5010
= 128 2855
imp 5012 89
all 5013
imp 5014 89
imp 302 5015
spec 332 17 1298
spec 5016 1 5017
spec 1583 1 1584
spec 97 1 1298
mp 97 5019 5020
subst 191 0 1 1298 1590
mp 191 1298 5022
intro 5023
mp 1581 5021 5024
mp 302 5018 5025
mp 4987 5011 5026
= 148 1
imp 5028 4995
spec 110 70 1298
spec 5029 5 5030
mp 904 5031 1298
mp 4983 5027 5032
intro 5033
= 5 0
* 17 0
mul0 17
law 5037
= 148 311
refl 70
law 5040
subst 5039 1 0 1298 5041
subst 5028 5036 0 5038 5042
= 1 148
subst 5044 70 5 1298 5041
subst 1633 70 0 5043 5045
mp 5035 1298 5046
intro 5047
mp 192 5034 5048
mp 117 1298 5049
intro 5050
gen 5051
mp 906 1298 5052
intro 5053
dne 5054
intro 5055
intro 5056
gen 5057
gen 5058
mp 911 4978 5059
intro 5060
imp 345 337
spec 206 5 1298
spec 5062 1 5063
mp 200 5064 1298
= 113 127
imp 5066 89
all 5067
imp 5068 89
imp 5069 429
imp 132 191
imp 5071 89
imp 5070 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
spec 5075 1 1298
intro 1298
mp 894 1298 5079
mp 117 1298 1298
intro 5081
dne 5082
intro 5083
mp 895 5080 5084
intro 5085
mp 898 5078 5086
intro 5087
mp 5077 1298 5088
intro 5089
gen 5090
mp 203 5065 5091
intro 5092
dne 5093
mp 901 1298 5094
intro 5095
+ 1 0
= 5097 5
imp 204 5098
= 0 0
imp 108 5100
imp 5101 89
imp 5099 5102
imp 5103 89
spec 899 0 1298
+ 5 0
= 5106 1
spec 214 1 1298
spec 213 5 5108
mp 204 5109 1298
mp 108 5110 1298
add0 1
law 5112
subst 5107 1 5 5111 5113
intro 5114
mp 5099 1298 5115
intro 1590
mp 5101 5116 5117
intro 5118
mp 5104 5105 5119
intro 5120
mp 901 1298 5121
intro 5122
mp 200 5096 5123
intro 5124
dne 5125
gen 5126
gen 5127
mp 903 5061 5128
intro 5129
imp 982 89
all 5131
imp 5132 89
imp 891 5133
all 5134
imp 954 89
all 5136
imp 5137 89
ind 891
spec 5136 51 1298
mp 287 5140 2236
intro 5141
mp 5138 5139 5142
imp 2631 89
all 5144
imp 5145 89
* 1 17
spec 5144 5147 1298
* 112 569
s 5149
+ 5150 1
= 5151 2606
imp 5152 89
all 5153
imp 5154 89
+ 2611 5149
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 5163 89
imp 2603 5164
imp 5165 89
imp 5166 89
imp 232 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 1032 5175
* 112 576
s 5177
+ 5178 1
= 5179 859
imp 5180 89
all 5181
imp 5182 89
+ 864 5177
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5191 89
imp 2654 5192
imp 5193 89
imp 5194 89
imp 232 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 1104 5203
all 5204
spec 887 17 1298
spec 5205 5 5206
spec 5176 1 5207
mp 845 5208 1298
mp 884 5148 5209
intro 5210
mp 5146 1298 5211
intro 5212
gen 5213
mp 890 1298 5214
intro 5215
dne 5216
intro 5217
gen 5218
mp 5135 5143 5219
gen 5220
mp 893 5130 5221
intro 5222
* 127 569
s 5224
+ 5225 1
= 5226 2606
imp 5227 89
all 5228
imp 5229 89
+ 2611 5224
= 17 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5230 5236
imp 5237 89
imp 5238 89
imp 2603 5239
imp 5240 89
imp 5241 89
imp 232 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
* 252 576
s 5251
+ 5252 1
= 5253 4098
imp 5254 89
all 5255
imp 5256 89
+ 4103 5251
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 4095 5266
imp 5267 89
imp 5268 89
imp 232 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
= 7 438
imp 5278 89
all 5279
imp 5280 89
* 1 438
+ 5282 5
= 569 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5281 5288
imp 5289 89
imp 5290 251
imp 4092 5291
all 5292
all 5293
imp 5294 89
imp 5265 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 585 251
imp 4213 5303
all 5304
all 5305
imp 5306 89
imp 4232 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
* 17 127
= 780 749
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 746 5321
imp 5322 89
imp 5323 251
imp 740 5324
all 5325
all 5326
imp 5327 89
imp 736 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
all 5336
all 5337
spec 772 5 1298
spec 5338 1 5339
spec 770 356 5340
spec 5315 5316 5341
* 569 747
s 5343
+ 5344 1
= 5345 4219
imp 5346 89
all 5347
imp 5348 89
+ 4224 5343
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5349 5355
imp 5356 89
imp 5357 89
imp 4216 5358
imp 5359 89
imp 5360 89
imp 232 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
s 2255
= 169 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 2341
all 5375
all 5376
* 576 780
s 5378
+ 5379 1
s 2345
* 5381 5
s 5382
= 5380 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 5378
= 17 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
imp 5396 89
imp 5377 5397
imp 5398 89
imp 5399 89
imp 232 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
= 112 225
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 223 5413
imp 5414 89
= 252 2263
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 2262 5420
imp 5421 89
imp 4403 5422
imp 4213 5423
all 5424
all 5425
= 112 5350
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5349 5431
imp 5432 89
imp 5433 89
imp 5426 5434
imp 5435 89
imp 5436 89
imp 5415 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
spec 5406 5 1298
spec 5440 1 1298
= 217 4876
imp 5445 89
all 5446
imp 5447 89
+ 4881 51
= 127 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5448 5454
imp 5455 89
= 289 846
imp 5457 89
all 5458
imp 5459 89
= 289 1500
imp 5461 89
all 5462
imp 5463 89
s 1654
= 7 5465
imp 5466 89
all 5467
imp 5468 89
* 1 5465
+ 5470 5
= 252 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5469 5476
imp 5477 89
imp 5478 4872
imp 5464 5479
spec 5293 0 1298
spec 5480 51 5481
spec 293 252 1298
mp 5460 5482 5483
mp 5456 5484 1298
mp 232 1298 5485
= 5 576
imp 5487 89
* 256 252
s 5489
= 1077 5490
imp 5491 89
all 5492
imp 5493 89
* 1 5490
+ 5495 1075
= 569 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5494 5501
imp 5502 89
+ 256 1
= 5504 2345
imp 5505 89
all 5506
imp 5507 89
+ 4523 1
= 5509 2420
imp 5510 89
all 5511
imp 5512 89
* 4523 569
s 5514
= 7 5515
imp 5516 89
all 5517
imp 5518 89
* 1 5515
+ 5520 5
= 576 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5519 5526
imp 5527 89
* 4523 127
s 5529
= 7 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 5
= 252 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
imp 5528 5543
imp 5513 5544
* 1 747
imp 756 5290
imp 5374 5547
all 5548
spec 5549 6 1298
spec 5545 5546 5550
= 5509 6
imp 5552 89
all 5553
imp 5554 89
imp 4577 5555
spec 175 6 1298
spec 5556 576 5557
mp 1155 5558 1298
mp 5508 5551 5559
= 722 780
imp 5561 89
all 5562
imp 5563 89
* 356 569
s 5565
= 7 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 5
= 576 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
= 2258 5515
imp 5580 89
all 5581
imp 5582 89
+ 5520 2256
= 576 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5579 5591
imp 5564 5592
* 256 576
s 5594
= 2328 5595
imp 5596 89
all 5597
imp 5598 89
* 1 5595
+ 5600 2326
= 747 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 756 5608
imp 2324 5609
all 5610
spec 5611 5 1298
spec 5593 1 5612
mp 1155 5613 1298
all 5549
s 2325
= 169 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 790
all 5621
all 5622
= 722 2420
imp 5624 89
all 5625
imp 5626 89
imp 681 5579
imp 5627 5628
imp 5623 5629
s 2400
= 169 5631
imp 5632 89
all 5633
imp 5634 89
* 168 780
s 5636
= 7 5637
imp 5638 89
all 5639
imp 5640 89
* 1 5637
+ 5642 5
= 2255 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5641 5648
imp 5649 89
imp 5650 756
imp 5635 5651
all 5652
all 5653
imp 5290 756
imp 5374 5655
imp 5654 5656
all 5657
* 168 2255
s 5659
= 7 5660
imp 5661 89
all 5662
imp 5663 89
* 1 5660
+ 5665 5
= 2325 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5664 5671
imp 5672 89
imp 5673 789
imp 568 5674
all 5675
all 5676
imp 585 789
imp 797 5678
imp 5677 5679
all 5680
all 5681
* 168 2325
s 5683
= 7 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 5
= 2400 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
= 2255 578
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 575 5702
imp 5703 89
imp 5697 5704
imp 568 5705
all 5706
all 5707
= 747 700
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 698 5713
imp 5714 89
imp 5715 5650
imp 797 5716
imp 5708 5717
all 5718
all 5719
all 5720
* 168 2400
s 5722
= 7 5723
imp 5724 89
all 5725
imp 5726 89
* 1 5723
+ 5728 5
= 2467 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5727 5734
imp 5735 89
imp 5736 585
imp 568 5737
all 5738
all 5739
imp 804 5673
imp 797 5741
imp 5740 5742
all 5743
all 5744
all 5745
all 5746
= 2900 782
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 779 5752
imp 5753 89
imp 5754 585
imp 568 5755
all 5756
all 5757
= 2400 578
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 575 5763
imp 5764 89
imp 804 5765
imp 797 5766
imp 5758 5767
all 5768
all 5769
all 5770
all 5771
all 5772
spec 813 252 1298
spec 5773 127 5774
spec 5747 112 5775
spec 5721 17 5776
spec 5682 1500 5777
spec 5658 5 5778
spec 5630 1 5779
mp 5615 5780 1298
mp 4092 5781 1298
mp 251 5782 1298
mp 5290 5614 5783
mp 5503 5560 5784
intro 5785
= 25 747
imp 5787 89
all 5788
imp 5789 89
imp 1633 89
imp 5791 4577
imp 121 5792
spec 210 5 1298
spec 5793 576 5794
= 722 6
imp 5796 89
all 5797
imp 5798 89
imp 5799 121
spec 325 5 1298
spec 5800 576 5801
mp 4092 5802 1298
mp 5790 5795 5803
mp 5488 5804 1298
mp 1155 5786 5805
mp 1089 1298 5806
intro 5807
* 17 2255
s 5809
+ 5810 1
s 6
* 5812 127
s 5813
= 5811 5814
imp 5815 89
all 5816
imp 5817 89
* 1 5814
+ 5819 5809
= 252 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5818 5825
imp 5826 89
subst 2694 5 576 1298 2702
s 2420
* 5829 127
s 5830
= 2258 5831
imp 5832 89
all 5833
imp 5834 89
* 1 5831
+ 5836 2256
= 252 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5835 5842
imp 5843 89
* 2345 112
s 5845
= 7 5846
imp 5847 89
all 5848
imp 5849 89
* 1 5846
+ 5851 5
= 127 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5850 5857
imp 5858 89
+ 1500 1
= 5860 5846
imp 5861 89
all 5862
imp 5863 89
+ 5851 576
= 127 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
+ 2345 1
* 2420 127
s 5874
= 5873 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 747
= 252 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
= 7 5875
imp 5889 89
all 5890
imp 5891 89
+ 5880 5
= 252 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5892 5898
imp 5899 89
= 576 1
imp 5900 5901
imp 5888 5902
* 5370 252
s 5904
= 169 5905
imp 5906 89
all 5907
imp 5908 89
* 1 5905
+ 5910 17
= 569 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
= 7 5905
imp 5919 89
all 5920
imp 5921 89
+ 5910 5
= 569 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5922 5928
imp 5929 89
imp 5930 104
imp 5918 5931
all 5932
= 169 5566
imp 5934 89
all 5935
imp 5936 89
+ 5571 17
= 576 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
imp 5579 104
imp 5945 5946
all 5947
all 5948
= 747 519
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 517 5954
imp 5955 89
= 747 674
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 673 5961
imp 5962 89
imp 5963 104
imp 5956 5964
all 5965
all 5966
all 5967
spec 687 112 1298
spec 5968 17 5969
spec 5949 576 5970
spec 5933 569 5971
spec 5903 1 5972
* 2345 252
s 5974
= 5860 5975
imp 5976 89
all 5977
imp 5978 89
* 1 5975
+ 5980 576
= 569 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5979 5986
imp 5987 89
= 5873 2345
imp 5989 89
all 5990
imp 5991 89
+ 2420 1
= 5993 2420
imp 5994 89
all 5995
imp 5996 89
* 2420 569
s 5998
= 7 5999
imp 6000 89
all 6001
imp 6002 89
* 1 5999
+ 6004 5
= 576 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6003 6010
imp 6011 89
imp 6012 5900
imp 5997 6013
spec 5549 576 1298
spec 6014 569 6015
spec 92 1500 1298
mp 5992 6016 6017
mp 5988 6018 1298
mp 5872 5973 6019
= 169 482
imp 6021 89
all 6022
imp 6023 89
* 1 482
+ 6025 17
= 252 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
subst 6033 5 576 1298 1298
mp 5859 6020 6034
subst 5844 569 1 6035 1298
subst 5827 576 5 5828 6036
mp 1089 1298 6037
intro 6038
mp 5488 5808 6039
intro 6040
dne 6041
intro 6042
intro 6043
gen 6044
gen 6045
mp 4095 1298 6046
mp 5265 6047 1298
intro 6048
mp 5268 5486 6049
intro 6050
mp 5271 5444 6051
intro 6052
mp 5442 5443 6053
intro 6054
intro 6055
mp 5294 1298 1298
intro 6057
intro 6058
mp 5296 1298 6059
intro 6060
dne 6061
mp 5294 6056 6062
intro 6063
mp 5265 1298 1298
intro 6065
intro 6066
mp 5296 1298 6067
intro 6068
dne 6069
mp 5265 6064 6070
intro 6071
mp 5297 6072 1298
mp 5408 1298 6073
intro 6074
gen 6075
mp 5299 1298 6076
intro 6077
dne 6078
mp 5369 1298 6079
intro 6080
gen 6081
mp 5302 5342 6082
intro 6083
dne 6084
intro 6085
mp 736 1298 1298
intro 6087
intro 6088
mp 835 1298 6089
intro 6090
dne 6091
mp 736 6086 6092
intro 6093
mp 833 1298 1298
intro 6095
intro 6096
mp 835 1298 6097
intro 6098
dne 6099
mp 833 6094 6100
intro 6101
mp 836 1298 1298
intro 6103
intro 6104
mp 838 1298 6105
intro 6106
dne 6107
mp 836 6102 6108
intro 6109
mp 838 1298 4822
intro 6111
dne 6112
mp 232 6110 6113
intro 6114
mp 839 6115 1298
mp 5277 1298 6116
intro 6117
gen 6118
mp 841 1298 6119
intro 6120
dne 6121
mp 5250 1298 6122
intro 6123
gen 6124
mp 844 1298 6125
intro 6126
dne 6127
intro 6128
gen 6129
gen 6130
gen 6131
mp 888 5223 6132
intro 6133
* 356 576
s 6135
= 7 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 5
= 747 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
imp 6149 89
all 6150
imp 789 89
all 6152
imp 6153 89
= 2255 244
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 242 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
all 6164
spec 393 569 1298
spec 6165 252 6166
spec 6154 5 6167
= 169 6136
imp 6169 89
all 6170
imp 6171 89
+ 6141 17
= 747 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
* 618 747
s 6181
= 7 6182
imp 6183 89
all 6184
imp 6185 89
* 1 6182
+ 6187 5
= 780 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6186 6193
imp 6194 89
* 618 569
s 6196
= 169 6197
imp 6198 89
all 6199
imp 6200 89
* 1 6197
+ 6202 17
= 576 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6201 6208
imp 6209 89
= 7 6197
imp 6211 89
all 6212
imp 6213 89
+ 6202 5
= 576 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6214 6220
imp 6221 89
imp 6222 104
imp 6210 6223
* 620 576
s 6225
= 169 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 17
= 747 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
= 7 6226
imp 6240 89
all 6241
imp 6242 89
+ 6231 5
= 747 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
imp 6251 104
imp 6239 6252
all 6253
* 356 747
s 6255
= 169 6256
imp 6257 89
all 6258
imp 6259 89
* 1 6256
+ 6261 17
= 780 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6260 6267
imp 6268 89
= 7 6256
imp 6270 89
all 6271
imp 6272 89
+ 6261 5
= 780 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6273 6279
imp 6280 89
imp 6281 104
imp 6269 6282
all 6283
all 6284
= 2255 519
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 517 6290
imp 6291 89
= 2255 674
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 673 6297
imp 6298 89
imp 6299 104
imp 6292 6300
all 6301
all 6302
all 6303
spec 687 252 1298
spec 6304 127 6305
spec 6285 17 6306
spec 6254 1 6307
spec 6224 5 6308
= 722 127
imp 6310 89
all 6311
imp 6312 89
= 619 252
imp 6314 89
all 6315
imp 6316 89
imp 6195 6222
imp 6317 6318
imp 740 5651
all 6320
spec 6321 17 1298
spec 6319 1 6322
mp 6313 6323 1298
mp 6149 6324 1298
mp 4522 6309 6325
mp 4710 6326 1298
subst 6195 1 5 6327 1298
mp 6180 1298 6328
intro 6329
gen 6330
mp 6151 6168 6331
intro 6332
dne 6333
intro 6334
intro 6335
intro 6336
gen 6337
gen 6338
gen 6339
gen 6340
gen 6341
gen 6342
gen 6343
mp 814 6134 6344
intro 6345
imp 421 341
imp 302 6347
all 6348
+ 252 17
+ 6350 1
= 6351 5
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
imp 6358 89
imp 302 6359
imp 6360 89
imp 6361 89
all 6362
+ 569 112
+ 6364 1
= 6365 5
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 344 6370
imp 6371 89
imp 6372 89
imp 302 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
spec 354 113 1298
spec 6378 5 6379
imp 789 251
imp 986 6381
all 6382
all 6383
imp 6384 89
imp 1056 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 756 707
imp 740 6394
all 6395
all 6396
imp 6397 89
all 6398
= 8 252
imp 6400 89
all 6401
imp 6402 89
imp 6403 341
imp 302 6404
all 6405
= 2316 5
imp 6407 89
all 6408
imp 6409 89
imp 789 707
imp 986 6411
all 6412
all 6413
imp 6414 89
all 6415
imp 6416 89
imp 6410 6417
imp 6406 6418
imp 302 6419
= 2391 5
imp 6421 89
all 6422
imp 6423 89
imp 5650 707
imp 568 6425
all 6426
all 6427
imp 6428 89
all 6429
imp 6430 89
imp 6424 6431
imp 344 6432
imp 302 6433
all 6434
= 2325 578
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 575 6440
imp 6441 89
imp 6442 707
imp 568 6443
all 6444
all 6445
imp 6446 89
all 6447
imp 6448 89
imp 4573 6449
imp 344 6450
imp 302 6451
all 6452
all 6453
spec 720 127 1298
spec 6454 112 6455
spec 6435 17 6456
spec 6420 1 6457
mp 302 6458 1298
mp 6349 6459 1298
= 2250 6350
imp 6461 89
all 6462
imp 6463 89
= 2316 6364
imp 6465 89
all 6466
imp 6467 89
imp 6369 6410
imp 6468 6469
= 2391 17
imp 6471 89
all 6472
imp 6473 89
imp 108 6424
imp 6474 6475
all 6476
spec 125 127 1298
spec 6477 3764 6478
spec 6470 1 6479
= 3764 3764
spec 6462 5 1298
refl 3764
law 6483
mp 6481 6482 6484
intro 6485
mp 6464 6480 6486
mp 6355 6487 1298
mp 5005 6460 6488
imp 5650 251
imp 1155 6490
all 6491
all 6492
imp 6493 89
imp 2098 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
* 620 112
s 6503
= 619 6504
imp 6505 89
all 6506
imp 6507 89
* 1 6504
+ 6509 127
= 5 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6508 6515
imp 6516 89
= 127 5283
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 5281 6522
imp 6523 89
= 112 5283
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 5281 6529
imp 6530 89
imp 6524 6531
imp 986 6532
all 6533
all 6534
imp 6535 89
imp 6517 6536
imp 6537 89
imp 6538 89
all 6539
imp 6403 473
imp 302 6541
all 6542
= 8 569
imp 6544 89
all 6545
imp 6546 89
imp 6547 554
imp 302 6548
all 6549
* 846 127
s 6551
= 169 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 17
= 5 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
= 252 578
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 575 6570
imp 6571 89
imp 6572 592
imp 1155 6573
all 6574
all 6575
imp 6576 89
imp 6565 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 337 6582
imp 6550 6583
imp 550 6584
imp 337 425
imp 302 6586
all 6587
= 5 4703
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 4702 6593
imp 6594 89
= 569 749
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 746 6600
imp 6601 89
= 112 749
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 746 6607
imp 6608 89
imp 6602 6609
imp 568 6610
all 6611
all 6612
imp 6613 89
imp 6595 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 421 6619
imp 6588 6620
imp 417 6621
all 6622
spec 608 1 1298
spec 607 5 6624
spec 6623 112 6625
spec 6585 17 6626
mp 298 6627 1298
mp 6543 6628 1298
= 6365 17
imp 6630 89
all 6631
imp 6632 89
= 113 6364
imp 6634 89
all 6635
imp 6636 89
+ 576 127
= 128 6638
imp 6639 89
all 6640
imp 6641 89
+ 6638 1
= 6643 5
imp 6644 89
all 6645
imp 6646 89
imp 6647 692
imp 6642 6648
spec 5008 6350 5009
spec 6649 5 6650
+ 17 252
= 6652 6350
spec 6635 252 1298
spec 3716 252 3717
mp 6653 6654 6655
intro 6656
mp 6637 6651 6657
mp 6633 6658 1298
mp 117 6629 6659
= 3077 1502
imp 6661 89
all 6662
imp 6663 89
+ 1507 569
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
imp 5673 251
imp 1496 6673
all 6674
all 6675
imp 6676 89
imp 6672 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
spec 6683 1 1298
imp 789 6531
imp 986 6687
all 6688
all 6689
imp 6690 89
imp 6517 6691
imp 6692 89
spec 6497 17 1298
mp 6517 1298 1298
= 252 5572
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 5570 6700
imp 6701 89
= 127 5572
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 5570 6707
imp 6708 89
imp 6702 6709
imp 4568 6710
= 252 749
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 746 6716
imp 6717 89
imp 6602 6718
imp 1496 6719
all 6720
spec 6721 5 1298
spec 6711 1 6722
mp 986 6723 1298
* 356 780
s 6725
= 7 6726
imp 6727 89
all 6728
imp 6729 89
* 1 6726
+ 6731 5
= 2255 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6730 6737
imp 6738 89
imp 6739 6702
imp 4568 6740
imp 5673 6602
imp 1496 6742
all 6743
spec 6744 5 1298
spec 6741 1 6745
mp 986 6746 1298
mp 789 6747 1298
mp 6524 6724 6748
intro 6749
intro 6750
gen 6751
gen 6752
mp 6690 6695 6753
intro 6754
mp 6693 6694 6755
intro 6756
mp 6499 6686 6757
intro 6758
intro 6759
mp 6535 1298 1298
intro 6761
intro 6762
mp 6537 1298 6763
intro 6764
dne 6765
mp 6535 6760 6766
intro 6767
intro 6695
intro 6769
mp 6537 1298 6770
intro 6771
dne 6772
mp 6517 6768 6773
intro 6774
mp 6538 6775 1298
mp 6685 1298 6776
intro 6777
gen 6778
mp 6540 6660 6779
intro 6780
dne 6781
mp 6502 1298 6782
intro 6783
gen 6784
mp 6399 6489 6785
intro 6786
dne 6787
intro 6788
mp 6355 1298 1298
intro 6790
intro 6791
mp 6357 1298 6792
intro 6793
dne 6794
mp 6355 6789 6795
intro 6796
mp 6349 1298 1298
intro 6798
intro 6799
mp 6357 1298 6800
intro 6801
dne 6802
mp 6349 6797 6803
intro 6804
mp 6358 1298 1298
intro 6806
intro 6807
mp 6360 1298 6808
intro 6809
dne 6810
mp 6358 6805 6811
intro 6812
mp 302 1298 1298
intro 6814
intro 6815
mp 6360 1298 6816
intro 6817
dne 6818
mp 302 6813 6819
intro 6820
mp 6361 6821 1298
mp 6393 1298 6822
intro 6823
gen 6824
mp 6363 6380 6825
intro 6826
dne 6827
gen 6828
gen 6829
gen 6830
gen 6831
mp 773 6346 6832
intro 6833
= 169 127
imp 6835 89
all 6836
imp 6837 89
imp 756 6531
imp 6838 6839
all 6840
all 6841
imp 6842 89
all 6843
imp 6844 89
imp 337 6845
all 6846
spec 6846 5 1298
mp 1673 6848 1834
intro 6849
= 169 618
imp 6851 89
all 6852
imp 6853 89
imp 6854 6839
all 6855
all 6856
imp 6857 89
all 6858
imp 6859 89
imp 480 6860
imp 6846 6861
all 6862
= 2 17
imp 6864 89
all 6865
imp 6866 89
imp 236 708
all 6868
all 6869
imp 6870 89
all 6871
imp 6872 89
imp 6867 6873
ind 6846
= 0 244
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 242 6880
imp 6881 89
imp 5290 6882
imp 236 6883
all 6884
all 6885
spec 6871 0 1298
= 169 17
imp 6888 89
all 6889
imp 6890 89
spec 181 5 1298
= 722 0
imp 6893 89
all 6894
imp 6895 89
imp 97 4577
imp 6896 6897
spec 4590 0 4591
spec 6898 5 6899
mp 236 6900 1298
spec 97 5 1298
mp 6867 6901 6902
mp 6891 6892 6903
intro 6904
dne 6905
intro 6906
intro 6907
gen 6908
gen 6909
mp 6886 6887 6910
intro 6911
intro 6912
mp 6874 6875 6913
mp 337 1298 1298
= 169 620
imp 6916 89
all 6917
imp 6918 89
imp 789 592
imp 6919 6920
all 6921
all 6922
imp 6923 89
all 6924
imp 6925 89
imp 5579 89
all 6927
imp 756 89
all 6929
imp 6930 89
= 780 244
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 242 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
all 6941
spec 393 252 1298
spec 6942 127 6943
spec 6931 5 6944
imp 5650 6609
imp 850 6946
all 6947
all 6948
imp 6949 89
all 6950
imp 6951 89
* 618 252
s 6953
= 169 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 17
= 5 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
imp 6718 6609
imp 740 6968
all 6969
all 6970
imp 6971 89
imp 6967 6972
imp 6973 89
imp 6974 89
all 6975
= 59 569
imp 6977 89
all 6978
imp 6979 89
imp 6403 6980
imp 302 6981
all 6982
* 620 569
s 6984
= 169 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 17
= 5 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
= 569 782
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 779 7003
imp 7004 89
= 112 782
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 779 7010
imp 7011 89
imp 7005 7012
imp 986 7013
all 7014
all 7015
imp 7016 89
imp 6998 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 6403 7022
imp 6983 7023
imp 1216 7024
= 289 569
imp 7026 89
all 7027
imp 7028 89
= 59 576
imp 7030 89
all 7031
imp 7032 89
imp 337 7033
imp 302 7034
all 7035
= 5 6173
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 6172 7041
imp 7042 89
= 576 5643
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 5641 7048
imp 7049 89
= 112 5643
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 5641 7055
imp 7056 89
imp 7050 7057
imp 568 7058
all 7059
all 7060
imp 7061 89
imp 7043 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 6547 7067
imp 7036 7068
imp 7029 7069
all 7070
= 747 578
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 575 7076
imp 7077 89
imp 7078 592
imp 568 7079
all 7080
all 7081
imp 7082 89
imp 564 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 337 7088
imp 557 7089
imp 550 7090
all 7091
all 7092
spec 608 5 1298
spec 7093 112 7094
spec 7071 17 7095
spec 7025 1 7096
mp 417 7097 1298
= 8 576
imp 7099 89
all 7100
imp 7101 89
imp 7102 6980
imp 302 7103
spec 7104 1 1298
mp 302 7105 1298
= 128 569
imp 7107 89
all 7108
imp 7109 89
= 25 252
imp 7111 89
all 7112
imp 7113 89
imp 5005 108
imp 7114 7115
spec 125 1 1298
spec 124 112 7117
spec 7116 252 7118
mp 421 7119 1298
mp 7110 7120 1298
mp 6547 7106 7121
intro 7122
intro 7123
gen 7124
mp 428 7098 7125
= 2391 127
imp 7127 89
all 7128
imp 7129 89
imp 4573 108
imp 5790 7131
spec 124 569 7117
spec 7132 112 7133
* 618 576
s 7135
= 7 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 5
= 747 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
= 8 747
imp 7150 89
all 7151
imp 7152 89
imp 7149 7153
= 8 780
imp 7155 89
all 7156
imp 7157 89
imp 789 7158
all 7159
= 8 2255
imp 7161 89
all 7162
imp 7163 89
imp 6161 7164
all 7165
all 7166
spec 613 569 1298
spec 7167 252 7168
spec 7160 17 7169
spec 7154 1 7170
mp 5579 7171 1298
mp 7102 7134 7172
mp 7130 7173 1298
mp 421 7126 7174
imp 5673 7012
imp 2600 7176
all 7177
all 7178
imp 7179 89
all 7180
imp 7181 89
spec 7180 1 1298
= 5 252
imp 7184 89
= 722 576
imp 7186 89
all 7187
imp 7188 89
= 569 6274
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 6273 7194
imp 7195 89
= 127 6274
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 6273 7201
imp 7202 89
imp 7196 7203
imp 7189 7204
= 252 5643
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 5641 7210
imp 7211 89
imp 7050 7212
imp 1155 7213
all 7214
spec 7215 5 1298
spec 7205 1 7216
mp 740 7217 1298
* 356 2255
s 7219
= 7 7220
imp 7221 89
all 7222
imp 7223 89
* 1 7220
+ 7225 5
= 2325 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
imp 7233 7196
imp 7189 7234
imp 5697 7050
imp 1155 7236
all 7237
spec 7238 5 1298
spec 7235 1 7239
mp 740 7240 1298
mp 5650 7241 1298
mp 6718 7218 7242
intro 7243
= 25 569
imp 7245 89
all 7246
imp 7247 89
spec 5793 252 5794
spec 5800 252 5801
mp 850 7250 1298
mp 7248 7249 7251
mp 7185 7252 1298
mp 740 7244 7253
mp 6609 1298 7254
intro 7255
* 6 747
s 7257
= 169 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 17
= 127 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
subst 2694 5 252 1298 2702
* 846 780
s 7273
= 7 7274
imp 7275 89
all 7276
imp 7277 89
* 1 7274
+ 7279 5
= 2255 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7278 7285
imp 7286 89
* 1500 747
s 7288
= 7 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 5
= 127 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
= 619 7274
imp 7303 89
all 7304
imp 7305 89
+ 7279 127
= 2255 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7306 7312
imp 7313 89
* 1500 2255
s 7315
= 2086 7316
imp 7317 89
all 7318
imp 7319 89
* 1 7316
+ 7321 252
= 2325 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 7320 7327
imp 7328 89
= 7 7316
imp 7330 89
all 7331
imp 7332 89
+ 7321 5
= 2325 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7341 4266
imp 7329 7342
* 2345 2325
s 7344
= 169 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 17
= 2400 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
= 7 7345
imp 7359 89
all 7360
imp 7361 89
+ 7350 5
= 2400 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7362 7368
imp 7369 89
imp 7370 104
imp 7358 7371
all 7372
* 356 2400
s 7374
= 169 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 17
= 2467 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
= 7 7375
imp 7389 89
all 7390
imp 7391 89
+ 7380 5
= 2467 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7392 7398
imp 7399 89
imp 7400 104
imp 7388 7401
all 7402
all 7403
= 2900 519
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 517 7409
imp 7410 89
= 2900 674
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 673 7416
imp 7417 89
imp 7418 104
imp 7411 7419
all 7420
all 7421
all 7422
spec 687 780 1298
spec 7423 747 7424
spec 7404 252 7425
spec 7373 112 7426
spec 7343 1 7427
mp 7314 7428 1298
mp 7287 7429 1298
subst 7302 112 1 7430 1298
intro 7431
* 6 2255
s 7433
= 169 7434
imp 7435 89
all 7436
imp 7437 89
* 1 7434
+ 7439 17
= 2325 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7438 7445
imp 7446 89
= 1 569
refl 252
law 7449
subst 7448 252 5 7272 7450
subst 7447 5 252 7451 1298
mp 7287 7432 7452
subst 7271 252 5 7272 7453
mp 6609 1298 7454
intro 7455
mp 7185 7256 7456
intro 7457
dne 7458
intro 7459
intro 7460
gen 7461
gen 7462
mp 6949 7183 7463
intro 7464
intro 7465
mp 6971 1298 1298
intro 7467
intro 7468
mp 6973 1298 7469
intro 7470
dne 7471
mp 6971 7466 7472
intro 7473
mp 6967 1298 1298
intro 7475
intro 7476
mp 6973 1298 7477
intro 7478
dne 7479
mp 6967 7474 7480
intro 7481
mp 6974 7482 1298
mp 7182 1298 7483
intro 7484
gen 7485
mp 6976 7175 7486
intro 7487
dne 7488
mp 6952 1298 7489
intro 7490
gen 7491
mp 6928 6945 7492
intro 7493
dne 7494
mp 6926 1298 7495
intro 7496
gen 7497
mp 6844 6915 7498
intro 7499
dne 7500
intro 7501
= 25 168
imp 7503 89
all 7504
imp 7505 89
imp 186 108
imp 7506 7507
spec 124 193 7117
spec 7508 17 7509
spec 102 1 1298
mp 102 7510 7511
mp 480 7512 1298
mp 337 7502 7513
intro 7514
intro 7515
gen 7516
mp 6863 6914 7517
mp 6847 6850 7518
intro 7519
intro 7520
intro 7521
gen 7522
gen 7523
gen 7524
gen 7525
mp 721 6834 7526
intro 7527
+ 527 5
= 7529 252
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 673 7534
imp 7535 89
+ 527 17
= 7537 252
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 517 7542
imp 7543 89
= 722 6954
imp 7545 89
all 7546
imp 7547 89
* 6954 1
+ 7549 112
= 7550 569
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
= 7 6954
imp 7558 89
all 7559
imp 7560 89
+ 7549 5
= 7562 569
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7561 7567
imp 7568 89
imp 7569 1633
imp 7557 7570
* 6985 1
+ 7572 17
= 7573 576
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 6989 7578
imp 7579 89
= 7 6985
imp 7581 89
all 7582
imp 7583 89
+ 7572 5
= 7585 576
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7584 7590
imp 7591 89
imp 7592 104
imp 7580 7593
all 7594
= 644 747
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 643 7600
imp 7601 89
= 362 747
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 360 7607
imp 7608 89
imp 7609 104
imp 7602 7610
all 7611
all 7612
spec 663 127 1298
spec 7613 237 7614
spec 7595 5 7615
spec 7571 1 7616
+ 6959 5
= 569 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7561 7623
imp 7624 89
imp 7625 7569
* 571 1
+ 7627 5
= 7628 576
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 575 7633
imp 7634 89
imp 585 7635
all 7636
= 747 244
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 242 7642
imp 7643 89
= 376 747
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 242 7649
imp 7650 89
imp 7644 7651
all 7652
all 7653
spec 668 127 1298
spec 7654 112 7655
spec 7637 17 7656
spec 7626 5 7657
mp 526 7658 1298
mp 7544 7617 7659
spec 7626 1 7657
mp 681 7661 1298
mp 7536 7660 7662
intro 7663
intro 7664
gen 7665
gen 7666
gen 7667
gen 7668
gen 7669
mp 688 7528 7670
intro 7671
mp 242 1298 1298
intro 7673
intro 7674
mp 250 1298 7675
intro 7676
dne 7677
mp 242 1298 7678
mp 248 1298 1298
intro 7680
intro 7681
mp 250 1298 7682
intro 7683
dne 7684
spec 7539 1 1298
* 485 5
+ 7687 17
= 7688 1
= 1 252
refl 127
law 7691
subst 7690 127 244 1298 7692
= 7688 42
= 527 518
spec 66 238 1298
spec 7695 1 7696
refl 376
law 7698
subst 7694 375 243 7697 7699
subst 7689 244 127 7693 7700
mp 377 7686 7701
intro 7702
mp 7541 1298 7703
intro 7704
gen 7705
mp 247 7685 7706
intro 7707
dne 7708
mp 380 7679 7709
intro 7710
intro 7711
gen 7712
gen 7713
gen 7714
gen 7715
mp 669 7672 7716
intro 7717
imp 630 89
all 7719
+ 625 17
= 626 7721
= 1985 3715
= 127 112
imp 7723 7724
= 3695 13
= 252 5
imp 7726 7727
all 7728
spec 46 112 1298
spec 7729 17 7730
spec 7725 625 7731
+ 4380 127
= 7733 1
= 569 1
* 620 1
+ 7736 112
+ 4380 112
= 7737 7738
imp 337 1633
imp 121 7740
spec 214 5 1298
spec 7741 1 7742
= 722 620
imp 7744 89
all 7745
imp 7746 89
= 619 846
imp 7748 89
all 7749
imp 7750 89
+ 1006 112
= 7752 569
+ 7736 127
= 7754 569
imp 7755 204
imp 7753 7756
imp 7751 7757
= 2086 1500
imp 7759 89
all 7760
imp 7761 89
+ 1159 127
= 7763 576
* 846 1
+ 7765 252
= 7766 576
imp 7767 204
imp 7764 7768
imp 7762 7769
all 7770
= 3077 2345
imp 7772 89
all 7773
imp 7774 89
+ 1501 252
= 7776 747
* 1500 1
+ 7778 17
= 7779 747
imp 7780 204
imp 7777 7781
imp 7775 7782
all 7783
all 7784
= 619 2420
imp 7786 89
all 7787
imp 7788 89
+ 2346 112
= 7790 780
* 2345 1
+ 7792 17
= 7793 780
imp 7794 204
imp 7791 7795
imp 7789 7796
all 7797
all 7798
all 7799
= 626 2255
= 629 2255
imp 7802 204
imp 7801 7803
imp 624 7804
all 7805
all 7806
all 7807
all 7808
spec 638 252 1298
spec 7809 127 7810
spec 7800 17 7811
spec 7785 112 7812
spec 7771 1 7813
spec 7758 5 7814
mp 7747 7815 1298
mp 630 7816 1298
mp 627 7817 1298
mp 108 7743 7818
= 2086 846
imp 7820 89
all 7821
imp 7822 89
= 7733 569
= 7737 569
imp 7825 337
imp 7824 7826
imp 7823 7827
= 3077 1500
imp 7829 89
all 7830
imp 7831 89
+ 1159 252
= 7833 576
+ 7765 127
= 7835 576
imp 7836 204
imp 7834 7837
imp 7832 7838
all 7839
= 5860 2345
imp 7841 89
all 7842
imp 7843 89
+ 1501 569
= 7845 747
imp 7846 7781
imp 7844 7847
all 7848
all 7849
spec 7800 112 7811
spec 7850 17 7851
spec 7840 5 7852
spec 7828 1 7853
mp 624 7854 1298
mp 627 7855 1298
mp 630 7856 1298
mp 204 7819 7857
subst 2694 5 1 7858 2702
subst 1851 1 5 7859 1853
refl 7721
law 7861
subst 7739 5 1 7860 7862
= 1 7752
refl 629
law 7865
subst 7864 629 252 1298 7866
subst 7735 629 7721 7863 7867
subst 7734 252 7721 7868 1298
mp 7722 7732 7869
mp 4265 1298 7870
intro 7871
gen 7872
mp 7720 1298 7873
intro 7874
dne 7875
mp 37 1298 7876
intro 7877
gen 7878
mp 647 1298 7879
intro 7880
dne 7881
intro 7882
mp 655 1298 1298
intro 7884
intro 7885
mp 657 1298 7886
intro 7887
dne 7888
mp 655 7883 7889
intro 7890
mp 360 1298 1298
intro 7892
intro 7893
mp 657 1298 7894
intro 7895
dne 7896
mp 360 7891 7897
intro 7898
mp 658 7899 1298
intro 7900
mp 648 1298 1298
intro 7902
intro 7903
mp 650 1298 7904
intro 7905
dne 7906
mp 648 7901 7907
intro 7908
mp 643 1298 1298
intro 7910
intro 7911
mp 650 1298 7912
intro 7913
dne 7914
mp 643 7909 7915
intro 7916
mp 651 7917 1298
intro 7918
intro 7919
gen 7920
gen 7921
gen 7922
gen 7923
mp 664 7718 7924
intro 7925
s 7733
+ 7927 1
= 7928 7733
imp 7929 89
all 7930
imp 7931 89
spec 181 626 1298
+ 7752 1
= 7934 7733
imp 7935 89
all 7936
imp 7937 89
= 7928 7752
imp 7939 89
all 7940
imp 7941 89
+ 4748 252
s 7943
+ 7944 1
* 846 17
+ 7946 127
= 7945 7947
imp 7948 89
all 7949
imp 7950 89
+ 7947 1
= 7952 5
imp 7953 89
all 7954
imp 7955 89
= 7945 5
imp 7957 89
all 7958
imp 7959 89
imp 7956 7960
imp 7951 7961
* 1500 127
+ 7963 569
s 7964
+ 7965 1
= 7966 17
imp 7967 89
all 7968
imp 7969 89
= 7966 5
imp 7971 89
all 7972
imp 7973 89
imp 108 7974
imp 7970 7975
all 7976
s 626
spec 125 7978 1298
spec 7977 629 7979
spec 7962 626 7980
+ 4380 620
+ 7982 1
= 7983 7752
imp 7984 89
all 7985
imp 7986 89
= 7928 7982
imp 7988 89
all 7989
imp 7990 89
+ 4748 846
= 7945 7992
imp 7993 89
all 7994
imp 7995 89
+ 7992 1
= 7997 5
imp 7998 89
all 7999
imp 8000 89
imp 8001 7960
imp 7996 8002
+ 625 618
spec 7977 8004 7979
spec 8003 629 8005
+ 4380 618
+ 8007 1
= 8008 7982
imp 8009 89
all 8010
imp 8011 89
= 7928 8007
imp 8013 89
all 8014
imp 8015 89
+ 4748 620
= 7945 8017
imp 8018 89
all 8019
imp 8020 89
+ 8017 1
= 8022 5
imp 8023 89
all 8024
imp 8025 89
imp 8026 7960
imp 8021 8027
+ 625 356
spec 7977 8029 7979
spec 8028 8004 8030
= 7978 8029
= 7927 1
imp 8033 7960
spec 110 7978 1298
spec 8034 8029 8035
= 1 8007
addS 625 112
law 8038
refl 8029
law 8040
subst 8037 8029 7978 8039 8041
mp 8032 8036 8042
mp 8016 8031 8043
+ 4380 1
= 8045 4380
imp 8046 89
all 8047
imp 8048 89
+ 4748 1
= 8050 4748
imp 8051 89
all 8052
imp 8053 89
= 2086 5
imp 8055 89
all 8056
imp 8057 89
+ 4748 5
= 8022 8059
imp 8060 89
all 8061
imp 8062 89
imp 8058 8063
imp 8054 8064
+ 7963 1
= 8066 7963
imp 8067 89
all 8068
imp 8069 89
+ 7963 17
+ 8071 1
+ 7963 5
= 8072 8073
imp 8074 89
all 8075
imp 8076 89
imp 108 8077
imp 8070 8078
all 8079
+ 5974 1
= 8081 112
imp 8082 89
all 8083
imp 8084 89
+ 5974 17
+ 8086 1
= 8087 135
imp 8088 89
all 8089
imp 8090 89
imp 108 8091
imp 8085 8092
all 8093
all 8094
spec 144 625 1298
spec 8095 625 8096
spec 8080 356 8097
spec 8065 618 8098
spec 92 625 1298
mp 8049 8099 8100
mp 624 8101 1298
mp 8012 8044 8102
mp 7991 8006 8103
+ 1006 1
= 8105 7752
imp 8106 89
all 8107
imp 8108 89
= 7983 1006
imp 8110 89
all 8111
imp 8112 89
= 7997 7946
imp 8114 89
all 8115
imp 8116 89
+ 7946 1
= 8118 5
imp 8119 89
all 8120
imp 8121 89
imp 8122 8001
imp 8117 8123
+ 7963 1500
+ 8125 1
= 8126 17
imp 8127 89
all 8128
imp 8129 89
= 8126 5
imp 8131 89
all 8132
imp 8133 89
imp 108 8134
imp 8130 8135
all 8136
spec 125 8004 1298
spec 8137 628 8138
spec 8124 629 8139
* 620 168
+ 8141 1
= 8142 1006
imp 8143 89
all 8144
imp 8145 89
= 7983 8141
imp 8147 89
all 8148
imp 8149 89
* 846 356
= 7997 8151
imp 8152 89
all 8153
imp 8154 89
+ 8151 1
= 8156 5
imp 8157 89
all 8158
imp 8159 89
imp 8160 8001
imp 8155 8161
* 618 6
spec 8137 8163 8138
spec 8162 628 8164
= 8004 8163
= 7982 1
imp 8167 8001
spec 110 8004 1298
spec 8168 8163 8169
= 1 8141
mulS 618 5
law 8172
refl 8163
law 8174
subst 8171 8163 8004 8173 8175
mp 8166 8170 8176
mp 8150 8165 8177
= 8156 1159
imp 8179 89
all 8180
imp 8181 89
imp 4577 8182
imp 4747 8183
= 5860 1500
imp 8185 89
all 8186
imp 8187 89
* 1500 17
+ 8189 1
= 8190 1501
imp 8191 89
all 8192
imp 8193 89
imp 108 8194
imp 8188 8195
all 8196
= 5873 112
imp 8198 89
all 8199
imp 8200 89
* 2345 17
+ 8202 1
= 8203 148
imp 8204 89
all 8205
imp 8206 89
imp 108 8207
imp 8201 8208
all 8209
all 8210
spec 157 618 1298
spec 8211 618 8212
spec 8197 6 8213
spec 8184 1 8214
mp 4743 8215 4781
mp 186 8216 1298
mp 8146 8178 8217
mp 8113 8140 8218
= 629 629
spec 8107 17 1298
mp 8220 8221 7866
intro 8222
mp 8109 8219 8223
mp 7987 8104 8224
mp 7942 7981 8225
= 629 626
= 7752 1
imp 8228 7956
spec 110 629 1298
spec 8229 626 8230
= 1 7733
refl 626
law 8233
subst 8232 626 252 1298 8234
subst 8228 252 626 8235 1298
mp 8227 8231 8236
mp 7938 8226 8237
mp 7932 7933 8238
intro 8239
imp 204 89
spec 616 1 1298
spec 615 5 8242
mp 8241 8243 1298
mp 186 8240 8244
intro 8245
dne 8246
intro 8247
intro 8248
intro 8249
gen 8250
gen 8251
gen 8252
gen 8253
gen 8254
gen 8255
mp 639 7926 8256
intro 8257
imp 1851 89
spec 210 1 1298
spec 209 5 8260
mp 204 8261 5065
spec 1634 1 1635
subst 1851 1 5 1298 1853
mp 104 8263 8264
mp 108 1298 8265
intro 8266
mp 8259 8262 8267
intro 8268
gen 8269
gen 8270
mp 617 8258 8271
intro 8272
+ 5 243
= 8274 127
spec 7112 243 1298
* 5 485
+ 17 8277
= 8278 1
= 25 42
spec 15 5 1298
spec 8280 243 8281
subst 8279 244 127 7693 8282
mp 8275 8276 8283
intro 8284
mp 7114 1298 8285
intro 8286
gen 8287
mp 247 7685 8288
intro 8289
dne 8290
intro 8291
gen 8292
gen 8293
gen 8294
gen 8295
mp 614 8273 8296
intro 8297
= 7 127
imp 8299 89
all 8300
imp 8301 89
* 6 252
s 8303
* 8304 1
* 6954 17
s 8306
= 8305 8307
imp 8308 89
all 8309
imp 8310 89
imp 8302 8311
all 8312
imp 8313 89
all 8314
imp 204 425
imp 302 8316
all 8317
* 6 569
s 8319
* 8320 1
* 5566 17
s 8322
= 8321 8323
imp 8324 89
all 8325
imp 8326 89
imp 480 8327
all 8328
imp 8329 89
all 8330
imp 8331 89
imp 8318 8332
imp 417 8333
spec 499 17 1298
spec 8334 5 8335
mp 550 8336 1298
mp 557 8337 1298
+ 6959 112
= 5 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 7548 8344
imp 8345 89
imp 756 6609
imp 740 8347
all 8348
all 8349
imp 8350 89
imp 8346 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
s 7687
* 484 252
+ 8358 17
* 8357 8359
+ 252 8360
= 8361 519
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 517 8366
imp 8367 89
* 6985 112
s 8369
* 6984 576
+ 8371 127
* 8370 8372
+ 576 8373
= 8374 578
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 575 8379
imp 8380 89
imp 585 8381
imp 568 8382
all 8383
all 8384
imp 8385 89
imp 8368 8386
imp 8387 89
s 375
* 237 127
+ 8390 5
* 8389 8391
+ 127 8392
spec 8354 8393 1298
= 25 484
imp 8395 89
all 8396
imp 8397 89
imp 121 5799
spec 175 5 1298
spec 8399 237 8400
= 128 484
imp 8402 89
all 8403
imp 8404 89
= 25 127
imp 8406 89
all 8407
imp 8408 89
= 113 252
imp 8410 89
all 8411
imp 8412 89
imp 5005 121
imp 8413 8414
spec 1628 112 1629
spec 8415 237 8416
mp 8409 8417 1298
= 1655 484
imp 8419 89
all 8420
imp 8421 89
= 128 1654
imp 8423 89
all 8424
imp 8425 89
* 51 252
= 2250 8427
imp 8428 89
all 8429
imp 8430 89
+ 8427 1
= 8432 5
imp 8433 89
all 8434
imp 8435 89
imp 8436 5005
imp 8431 8437
= 2316 17
imp 8439 89
all 8440
imp 8441 89
imp 108 6410
imp 8442 8443
all 8444
spec 125 112 1298
spec 8445 1610 8446
spec 8438 237 8447
= 112 1610
imp 4266 5005
spec 110 112 1298
spec 8450 1610 8451
= 1 1654
spec 56 112 1298
refl 1610
law 8455
subst 8453 1610 112 8454 8456
mp 8449 8452 8457
mp 8426 8448 8458
= 128 127
imp 8460 89
all 8461
imp 8462 89
= 289 356
imp 8464 89
all 8465
imp 8466 89
= 289 618
imp 8468 89
all 8469
imp 8470 89
= 8432 625
imp 8472 89
all 8473
imp 8474 89
imp 5005 8475
imp 8471 8476
= 289 620
imp 8478 89
all 8479
imp 8480 89
= 1601 1006
imp 8482 89
all 8483
imp 8484 89
imp 108 8485
imp 8481 8486
all 8487
spec 1709 168 1710
spec 8488 112 8489
spec 8477 112 8490
spec 293 17 1298
mp 8467 8491 8492
spec 92 112 1298
mp 8463 8493 8494
mp 8422 8459 8495
mp 8405 8418 8496
mp 8398 8401 8497
mp 517 1298 8498
* 1 8391
+ 8500 127
* 8501 238
+ 8502 5
= 8393 8503
spec 8363 8501 1298
s 527
* 8506 8359
+ 252 8507
* 1 8359
+ 8509 252
* 8510 485
+ 8511 17
= 8508 8512
s 7549
* 6953 569
+ 8515 5
* 8514 8516
+ 569 8517
* 1 8516
+ 8519 569
* 8520 6954
+ 8521 5
= 8518 8522
all 8523
s 7572
* 6984 17
+ 8526 5
* 8525 8527
+ 17 8528
* 1 8527
+ 8530 17
* 8531 6985
+ 8532 5
= 8529 8533
all 8534
all 8535
spec 512 237 1298
spec 8536 127 8537
spec 8524 5 8538
spec 8513 1 8539
mp 8504 8505 8540
intro 8541
mp 8365 8499 8542
intro 8543
mp 8368 1298 8544
= 7627 8373
imp 8546 89
all 8547
imp 8548 89
* 6136 1
= 8550 5
imp 8551 89
all 8552
imp 8553 89
+ 747 5
= 8555 6173
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 6172 8560
imp 8561 89
imp 8554 8562
imp 6180 8563
+ 8515 112
* 8307 8565
= 169 6182
imp 8567 89
all 8568
imp 8569 89
+ 6187 17
= 780 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8570 8576
imp 8577 89
* 6182 1
= 8579 5
imp 8580 89
all 8581
imp 8582 89
+ 780 5
= 8584 8571
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8570 8589
imp 8590 89
imp 8583 8591
imp 8578 8592
all 8593
= 169 6726
imp 8595 89
all 8596
imp 8597 89
+ 6731 17
= 2255 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 8598 8604
imp 8605 89
* 6726 1
= 8607 5
imp 8608 89
all 8609
imp 8610 89
+ 2255 5
= 8612 8599
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8598 8617
imp 8618 89
imp 8611 8619
imp 8606 8620
all 8621
all 8622
= 2325 519
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 517 8628
imp 8629 89
+ 2325 5
= 8631 519
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 517 8636
imp 8637 89
imp 531 8638
imp 8630 8639
all 8640
all 8641
all 8642
spec 545 569 1298
spec 8643 252 8644
spec 8623 5 8645
spec 8594 1 8646
spec 8564 8566 8647
mp 585 8648 1298
= 7627 8370
imp 8650 89
all 8651
imp 8652 89
* 846 576
s 8654
* 8655 127
s 8656
= 8550 8657
imp 8658 89
all 8659
imp 8660 89
* 8657 5
= 8550 8662
imp 8663 89
all 8664
imp 8665 89
imp 8661 8666
= 8579 17
imp 8668 89
all 8669
imp 8670 89
= 8579 69
imp 8672 89
all 8673
imp 8674 89
imp 8671 8675
all 8676
spec 322 8304 1298
spec 8677 8307 8678
spec 8667 8565 8679
= 7 569
imp 8681 89
all 8682
imp 8683 89
* 6 576
s 8685
* 8686 1
= 8687 8657
imp 8688 89
all 8689
imp 8690 89
imp 8684 8691
spec 8692 5 1298
mp 568 8693 1298
mp 8653 8680 8694
mp 8549 8649 8695
intro 8696
intro 8697
gen 8698
gen 8699
mp 8385 8545 8700
intro 8701
mp 8388 8394 8702
intro 8703
mp 8356 1298 8704
intro 8705
gen 8706
mp 8315 8338 8707
intro 8708
dne 8709
intro 8710
intro 8711
intro 8712
gen 8713
gen 8714
gen 8715
gen 8716
mp 609 8298 8717
intro 8718
mp 517 1298 1298
intro 8720
intro 8721
mp 525 1298 8722
intro 8723
dne 8724
mp 517 1298 8725
mp 523 1298 1298
intro 8727
intro 8728
mp 525 1298 8729
intro 8730
dne 8731
+ 569 17
= 8733 8339
imp 8734 89
all 8735
imp 8736 89
= 7549 17
imp 8738 89
all 8739
+ 576 112
+ 6990 127
= 8741 8742
imp 8743 89
all 8744
imp 8745 89
* 8 6954
+ 8747 112
= 8733 8748
spec 8744 8 1298
* 18 6985
+ 8751 127
= 3715 8752
* 5 6954
+ 8754 112
= 1 576
refl 569
law 8757
subst 8756 569 8755 1298 8758
* 17 6985
+ 8760 127
+ 8761 1
= 8762 8752
* 6985 5
= 1 8764
refl 7549
law 8766
subst 8765 7549 17 1298 8767
subst 4269 17 7549 8768 4277
+ 8761 8764
= 8770 1
* 127 252
* 1 8772
* 5 8772
+ 253 112
+ 8774 8775
+ 5 8776
+ 2680 8777
+ 8773 8778
+ 1 8779
= 1 8752
= 8752 1
+ 8774 253
+ 5 8783
+ 2680 8784
+ 8773 8785
+ 1 8786
+ 8787 112
* 252 569
* 5 8789
* 17 8789
+ 8791 4267
+ 17 8792
+ 912 8793
+ 8790 8794
+ 5 8795
+ 8796 127
= 8797 1
+ 8786 112
+ 1 8799
+ 8795 127
+ 5 8801
= 8802 8
= 8801 1
+ 8785 112
+ 8773 8805
+ 8794 127
+ 8790 8807
+ 8790 1
= 8808 8809
= 8807 1
+ 8784 112
+ 2680 8812
+ 8793 127
+ 912 8814
+ 912 1
= 8815 8816
= 8814 1
+ 8783 112
+ 5 8819
+ 8792 127
+ 17 8821
= 8822 25
+ 8792 1
+ 4267 1
+ 8791 8825
= 8824 8826
* 569 576
* 112 8828
+ 8829 5
+ 8830 1
+ 8829 8
= 8831 8832
all 8833
spec 23 8774 1298
spec 8834 253 8835
spec 8827 112 8836
refl 8820
law 8838
subst 8823 8819 8776 8837 8839
+ 8793 1
+ 17 8824
= 8841 8842
+ 112 8
= 159 8844
all 8845
spec 23 5 1298
spec 8846 8783 8847
spec 8843 112 8848
subst 8818 8820 8777 8840 8849
refl 8813
law 8851
subst 8817 8812 8777 8850 8852
+ 8794 1
+ 912 8841
= 8854 8855
* 17 576
+ 8857 5
+ 8858 1
+ 8857 8
= 8859 8860
all 8861
spec 23 2680 1298
spec 8862 8784 8863
spec 8856 112 8864
subst 8811 8813 8778 8853 8865
refl 8806
law 8867
subst 8810 8805 8778 8866 8868
+ 8795 1
+ 8790 8854
= 8870 8871
* 17 8828
+ 8873 5
+ 8874 1
+ 8873 8
= 8875 8876
all 8877
spec 23 8773 1298
spec 8878 8785 8879
spec 8872 112 8880
subst 8804 8806 8779 8869 8881
refl 8800
law 8883
subst 8803 8799 8779 8882 8884
+ 8796 1
+ 5 8870
= 8886 8887
spec 23 1 1298
spec 22 8786 8889
spec 8888 112 8890
subst 8798 8800 8780 8885 8891
= 8752 1985
= 8751 1
+ 8772 252
+ 51 8895
* 13 8896
+ 5 17
+ 8789 569
+ 51 8899
* 8898 8900
= 8901 1
+ 8773 2680
+ 1 8903
+ 8904 8784
+ 8790 912
+ 5 8906
+ 8907 8793
= 8908 1
+ 8903 8784
+ 1 8910
+ 8906 8793
+ 5 8912
= 8913 8
+ 8906 1
+ 8790 8816
= 8915 8916
spec 8878 2680 8879
spec 8917 8784 8918
refl 8911
law 8920
subst 8914 8910 8786 8919 8921
+ 8907 1
+ 5 8915
= 8923 8924
spec 22 8903 8889
spec 8925 8784 8926
subst 8909 8911 8787 8922 8927
* 1 8896
* 5 8896
+ 8929 8930
* 5 8900
* 17 8900
+ 8932 8933
= 8934 1
+ 8904 8930
+ 8907 8933
= 8937 8923
= 8933 1
* 5 51
* 5 8895
+ 8940 8941
* 17 51
* 17 8899
+ 8943 8944
= 8945 1
+ 5 8941
+ 17 8944
= 8948 25
+ 8789 1
* 17 8950
+ 8791 70
= 8951 8952
* 112 8
+ 148 311
= 8954 8955
all 8956
spec 74 5 1298
spec 8957 8772 8958
spec 8953 252 8959
refl 8947
law 8961
subst 8949 8941 8783 8960 8962
+ 1 8944
= 8945 8964
refl 8942
law 8966
subst 8965 8940 5 3415 8967
subst 8946 8947 8784 8963 8968
* 17 289
+ 8943 70
= 8970 8971
spec 8957 51 8958
spec 8972 8895 8973
subst 8939 8942 8784 8969 8974
refl 8936
law 8976
subst 8938 8930 8784 8975 8977
+ 1 8933
= 8934 8979
= 8932 1
* 1 8895
+ 52 8982
* 5 8899
+ 8940 8984
= 8985 1
+ 1 8982
+ 5 8984
= 8988 8
* 5 8950
+ 8790 59
= 8990 8991
spec 74 1 1298
spec 73 8772 8993
spec 8992 252 8994
refl 8987
law 8996
subst 8989 8982 8903 8995 8997
+ 1 8984
= 8985 8999
spec 53 1 1298
refl 8983
law 9002
subst 9000 52 1 9001 9003
subst 8986 8987 8904 8998 9004
* 5 289
+ 8940 59
= 9006 9007
spec 73 51 8993
spec 9008 8895 9009
subst 8981 8983 8904 9005 9010
refl 8931
law 9012
subst 8980 8929 8904 9011 9013
subst 8935 8936 8905 8978 9014
* 8898 1
+ 59 70
= 9016 9017
spec 80 1 1298
spec 79 5 9019
spec 9018 8896 9020
subst 8902 8931 8905 9015 9021
subst 8902 8905 8787 8928 9022
* 13 6954
* 8898 6985
= 9025 9016
= 6985 1
+ 8895 51
+ 8899 51
= 9029 1
+ 51 252
+ 8772 9031
+ 8789 289
+ 51 8950
= 9033 9034
+ 8828 8
+ 8828 1
+ 5 9037
= 9036 9038
all 9039
spec 34 8772 1298
spec 9040 51 9041
spec 9035 252 9042
+ 8772 1322
+ 8789 1689
= 9045 8950
+ 1 569
= 2316 9047
spec 15 252 1298
spec 9048 51 9049
refl 9044
law 9051
subst 9046 1322 9031 9050 9052
+ 8899 1
+ 8789 2316
= 9054 9055
+ 8828 5
+ 9057 1
= 9058 9036
all 9059
spec 23 8772 1298
spec 9060 252 9061
spec 9056 51 9062
subst 9030 9044 9032 9053 9063
subst 9030 9032 8896 9043 9064
s 8895
= 1 9029
+ 8895 0
s 9068
+ 8899 0
s 9070
= 9071 193
add0 8895
law 9073
refl 9069
law 9075
subst 9072 9068 8895 9074 9076
addS 8895 0
law 9078
subst 9030 9069 9066 9077 9079
refl 9028
law 9081
subst 9067 9028 9066 9080 9082
= 6985 193
= 6984 1
* 1949 252
* 9031 569
= 9087 1
+ 252 8772
spec 9048 8772 9049
+ 8427 8772
* 51 569
+ 9092 8789
+ 1 8789
= 9093 9094
spec 56 252 1298
refl 9091
law 9097
subst 9095 8427 252 9096 9098
* 9031 1
+ 55 2758
= 9100 9101
spec 1979 127 1980
spec 9102 252 9103
subst 9088 9091 9089 9099 9104
subst 9088 9089 8895 9090 9105
= 6984 3488
= 620 1
= 1 1322
= 1322 1
+ 127 0
s 9111
= 3326 193
add0 127
law 9114
refl 9112
law 9116
subst 9113 9111 127 9115 9117
addS 127 0
law 9119
subst 9110 9112 618 9118 9120
refl 1301
law 9122
subst 9109 1301 618 9121 9123
subst 9108 1301 1949 3757 9124
refl 6953
law 9126
subst 9107 618 1949 9125 9127
subst 9085 9086 8895 9106 9128
refl 6954
law 9130
subst 9084 6953 8895 9129 9131
subst 9027 9066 9028 9083 9132
subst 9027 9028 8896 9065 9133
refl 9024
law 9135
subst 9026 6954 8896 9134 9136
= 8751 6990
spec 8280 1 8281
refl 8747
law 9140
subst 9138 8 13 9139 9141
subst 8894 9024 8897 9137 9142
subst 8894 8897 8787 9023 9143
refl 8748
law 9145
subst 8893 8747 8787 9144 9146
subst 8782 8788 8780 8892 9147
subst 8781 8748 8780 9148 9146
+ 8777 8904
+ 4267 127
+ 8791 9151
+ 17 9152
+ 9153 8907
= 9154 1
+ 2680 8776
+ 8773 9156
+ 1 9157
+ 5 9158
+ 912 9152
+ 8790 9160
+ 5 9161
+ 17 9162
= 9163 1
+ 5 9157
+ 1 9165
+ 17 9161
+ 5 9167
= 9168 8
= 9167 1
+ 5 9156
+ 8773 9171
+ 17 9160
+ 8790 9173
= 9174 8809
+ 17 8816
+ 912 25
= 9176 9177
+ 5 113
= 8844 9179
all 9180
spec 34 5 1298
spec 9181 2680 9182
spec 9178 8776 9183
refl 9172
law 9185
subst 9175 9171 8778 9184 9186
+ 17 8809
+ 8790 25
= 9188 9189
spec 9181 8773 9182
spec 9190 9156 9191
subst 9170 9172 8779 9187 9192
refl 9166
law 9194
subst 9169 9165 8779 9193 9195
spec 9181 1 9182
spec 32 9157 9197
subst 9164 9166 8780 9196 9198
+ 8776 8904
+ 5 9200
+ 9152 8907
+ 17 9202
= 9203 25
= 9202 1
+ 2680 8775
+ 8773 9206
+ 1 9207
+ 8774 9208
+ 912 9151
+ 8790 9210
+ 5 9211
+ 8791 9212
= 9213 1
+ 8774 9207
+ 1 9215
+ 8791 9211
+ 5 9217
= 9218 8
= 9217 1
+ 8774 9206
+ 8773 9221
+ 8791 9210
+ 8790 9223
= 9224 8809
+ 8791 8816
+ 8791 1
+ 912 9227
= 9226 9228
+ 8829 1
+ 5 9230
= 8832 9231
all 9232
spec 34 8774 1298
spec 9233 2680 9234
spec 9229 8775 9235
refl 9222
law 9237
subst 9225 9221 9156 9236 9238
+ 8791 8809
+ 8790 9227
= 9240 9241
spec 9233 8773 9234
spec 9242 9206 9243
subst 9220 9222 9157 9239 9244
refl 9216
law 9246
subst 9219 9215 9157 9245 9247
+ 8791 8
+ 5 9227
= 9249 9250
spec 9233 1 9234
spec 9251 9207 9252
subst 9214 9216 9158 9248 9253
+ 8775 8904
+ 8774 9255
+ 9151 8907
+ 8791 9257
= 9258 9227
= 9257 1
+ 2680 112
+ 8773 9261
+ 1 9262
+ 253 9263
+ 912 127
+ 8790 9265
+ 5 9266
+ 4267 9267
= 9268 1
+ 253 9262
+ 1 9270
+ 4267 9266
+ 5 9272
= 9273 8
= 9272 1
+ 253 9261
+ 8773 9276
+ 4267 9265
+ 8790 9278
= 9279 8809
+ 4267 8816
+ 912 8825
= 9281 9282
+ 5177 8
+ 5177 1
+ 5 9285
= 9284 9286
all 9287
spec 34 253 1298
spec 9288 2680 9289
spec 9283 112 9290
refl 9277
law 9292
subst 9280 9276 9206 9291 9293
+ 4267 8809
+ 8790 8825
= 9295 9296
spec 9288 8773 9289
spec 9297 9261 9298
subst 9275 9277 9207 9294 9299
refl 9271
law 9301
subst 9274 9270 9207 9300 9302
+ 4267 8
+ 5 8825
= 9304 9305
spec 9288 1 9289
spec 9306 9262 9307
subst 9269 9271 9208 9303 9308
+ 112 8904
+ 253 9310
+ 127 8907
+ 4267 9312
= 9313 8825
= 9312 1
+ 112 8903
+ 1 9316
+ 127 8906
+ 5 9318
= 9319 8
= 9318 1
+ 112 2680
+ 8773 9322
+ 127 912
+ 8790 9324
= 9325 8809
spec 1986 2680 1987
refl 9323
law 9328
subst 9326 9322 9261 9327 9329
+ 127 8809
+ 8790 128
= 9331 9332
+ 252 8
+ 5 2250
= 9334 9335
all 9336
spec 34 112 1298
spec 9337 8773 9338
spec 9333 2680 9339
subst 9321 9323 9262 9330 9340
refl 9317
law 9342
subst 9320 9316 9262 9341 9343
spec 9337 1 9338
spec 3749 8903 9345
subst 9315 9317 9263 9344 9346
refl 9311
law 9348
subst 9314 9310 9263 9347 9349
+ 9151 1
+ 4267 128
= 9351 9352
+ 5177 5
+ 9354 1
= 9355 9284
all 9356
spec 23 253 1298
spec 9357 112 9358
spec 9353 8904 9359
subst 9260 9311 9264 9350 9360
subst 9260 9264 9208 9309 9361
refl 9256
law 9363
subst 9259 9255 9208 9362 9364
+ 9152 1
+ 8791 9351
= 9366 9367
spec 8834 8775 8835
spec 9368 8904 9369
subst 9205 9256 9209 9365 9370
subst 9205 9209 9158 9254 9371
refl 9201
law 9373
subst 9204 9200 9158 9372 9374
+ 9153 1
+ 17 9366
= 9376 9377
spec 8846 8776 8847
spec 9378 8904 9379
subst 9155 9201 9159 9375 9380
subst 9155 9159 8780 9199 9381
+ 8777 7549
+ 9153 8764
= 9384 9376
= 8764 1
* 8896 1
* 8900 5
= 9388 1
* 8895 1
+ 55 9390
* 8899 5
+ 218 9392
= 9393 1
+ 1 9390
+ 5 9392
= 9396 8
= 9392 1
* 8772 1
+ 9399 2758
* 8789 5
* 569 5
+ 9401 9402
= 9403 1
+ 8773 2758
+ 8790 9402
= 9406 8809
* 569 1
= 9408 3488
spec 66 252 1298
spec 9409 1 9410
refl 9405
law 9412
subst 9407 2758 2680 9411 9413
+ 1 9402
= 9403 9415
= 9401 1
* 127 2680
* 252 912
= 9419 1
* 2643 252
* 253 1
* 5 2758
= 9422 9423
spec 85 127 3619
spec 9424 252 9425
* 1973 252
* 3633 569
= 9428 3488
= 2758 2680
spec 66 127 1298
spec 9430 1 9431
refl 9427
law 9433
subst 9429 1973 2643 9432 9434
= 1 9428
* 9402 1
* 569 59
= 9437 9438
all 9439
spec 86 127 1298
spec 9440 1 9441
spec 3636 252 9442
subst 9436 9427 9418 9443 9434
subst 9420 9427 9421 9435 9444
subst 9420 9421 8773 9426 9445
* 127 2758
* 252 9402
= 9448 2758
refl 9447
law 9450
subst 9449 2758 2680 9411 9451
* 8789 1
* 252 9408
= 9453 9454
spec 9440 252 9441
spec 9455 1 9456
subst 9417 9447 9418 9452 9457
subst 9417 9418 8773 9446 9458
refl 9400
law 9460
subst 9416 9399 8773 9459 9461
subst 9404 9405 8903 9414 9462
* 8899 1
+ 9453 9408
= 9464 9465
* 9057 1
* 8828 1
+ 9468 59
= 9467 9469
all 9470
spec 80 8772 1298
spec 9471 252 9472
spec 9466 1 9473
subst 9398 9400 8903 9463 9474
refl 9395
law 9476
subst 9397 9390 8903 9475 9477
+ 1 9392
= 9393 9479
refl 9391
law 9481
subst 9480 55 1 2204 9482
subst 9394 9395 8904 9478 9483
* 8900 1
+ 55 9464
= 9485 9486
spec 1979 8895 1980
spec 9487 1 9488
subst 9389 9391 8904 9484 9489
= 8764 64
subst 9491 6954 8896 9134 8767
subst 9386 9387 8904 9490 9492
refl 9383
law 9494
subst 9385 7549 8904 9493 9495
+ 1 8764
= 8770 9497
= 8761 1
= 8761 1985
= 8760 1
= 8760 70
refl 8754
law 9503
subst 9502 6954 8896 9134 9504
subst 9501 8930 8784 8975 9505
refl 8755
law 9507
subst 9500 8754 8784 9506 9508
subst 9499 8812 8777 8850 9509
+ 8755 7549
refl 9511
law 9512
subst 9498 8755 8777 9510 9513
subst 8771 9383 9150 9496 9514
subst 8771 9150 8780 9382 9515
subst 8771 8780 8748 9149 9516
subst 8763 7549 17 8769 9517
subst 8753 8755 569 8759 9518
mp 8749 8750 9519
intro 9520
mp 8746 1298 9521
intro 9522
gen 9523
mp 8740 1298 9524
intro 9525
dne 9526
mp 8737 1298 9527
intro 9528
gen 9529
mp 522 8732 9530
intro 9531
dne 9532
mp 536 8726 9533
intro 9534
intro 9535
intro 9536
gen 9537
gen 9538
gen 9539
gen 9540
gen 9541
mp 546 8719 9542
intro 9543
+ 3322 17
* 723 9545
+ 112 9546
= 9547 1
* 5 112
* 1 9549
* 17 112
* 1 9551
* 112 112
* 17 9553
* 1 9554
+ 17 9551
+ 5 9556
+ 9555 9557
+ 9552 9558
+ 9550 9559
+ 64 9560
* 5 9545
+ 9562 112
* 9563 618
+ 9564 17
= 1 9565
= 9565 1
+ 9555 9556
+ 9552 9568
+ 9550 9569
+ 64 9570
+ 9571 5
* 5 17
* 5 5316
* 5 2205
* 127 127
* 112 9576
* 5 9577
+ 112 2205
+ 9578 9579
+ 9575 9580
+ 9574 9581
+ 9573 9582
+ 9583 17
= 9584 1
+ 9570 5
+ 64 9586
+ 9582 17
+ 9573 9588
+ 9573 1
= 9589 9590
= 9588 1
+ 9569 5
+ 9550 9593
+ 9581 17
+ 9574 9595
+ 9574 1
= 9596 9597
= 9595 1
+ 9568 5
+ 9552 9600
+ 9580 17
+ 9575 9602
+ 9575 1
= 9603 9604
= 9602 1
+ 9556 5
+ 9555 9607
+ 9579 17
+ 9578 9609
+ 9578 1
= 9610 9611
= 9609 1
+ 5 9551
+ 17 9614
+ 112 25
+ 17 113
= 9616 9617
spec 3750 5 3751
spec 9618 9551 9619
+ 9551 5
+ 17 9621
+ 2205 17
+ 112 9623
= 9624 113
+ 2205 1
+ 1 2205
= 9626 9627
spec 15 9551 1298
spec 9628 5 9629
refl 9622
law 9631
subst 9625 9621 9614 9630 9632
+ 9579 1
+ 112 9626
= 9634 9635
spec 3767 9551 3768
spec 9636 5 9637
subst 9613 9622 9615 9633 9638
subst 9613 9615 9557 9620 9639
refl 9608
law 9641
subst 9612 9607 9557 9640 9642
+ 9580 1
+ 9578 9634
= 9644 9645
* 252 252
* 127 9647
* 17 9648
+ 9649 5
+ 9650 1
+ 9649 8
= 9651 9652
all 9653
spec 23 9555 1298
spec 9654 9556 9655
spec 9646 5 9656
subst 9606 9608 9558 9643 9657
refl 9601
law 9659
subst 9605 9600 9558 9658 9660
+ 9581 1
+ 9575 9644
= 9662 9663
* 17 8772
+ 9665 5
+ 9666 1
+ 9665 8
= 9667 9668
all 9669
spec 23 9552 1298
spec 9670 9568 9671
spec 9664 5 9672
subst 9599 9601 9559 9661 9673
refl 9594
law 9675
subst 9598 9593 9559 9674 9676
+ 9582 1
+ 9574 9662
= 9678 9679
* 17 854
+ 9681 5
+ 9682 1
+ 9681 8
= 9683 9684
all 9685
spec 23 9550 1298
spec 9686 9569 9687
spec 9680 5 9688
subst 9592 9594 9560 9677 9689
refl 9587
law 9691
subst 9591 9586 9560 9690 9692
+ 9583 1
+ 9573 9678
= 9694 9695
+ 9621 1
+ 9551 8
= 9697 9698
all 9699
spec 23 64 1298
spec 9700 9570 9701
spec 9696 5 9702
subst 9585 9587 9561 9693 9703
= 9565 42
= 9564 1
+ 9552 17
+ 64 9707
* 9708 1945
+ 9575 112
+ 9573 9710
* 9711 1949
= 9712 1
+ 64 9550
+ 9714 9569
+ 9573 9574
+ 9716 1
+ 9573 9597
= 9717 9718
spec 9700 9550 9701
spec 9719 9569 9720
* 64 1945
* 9707 1945
+ 9722 9723
* 9573 1949
* 9710 1949
+ 9725 9726
= 9727 1
+ 9714 9723
+ 9716 9726
= 9730 9717
= 9726 1
+ 9552 9555
+ 9733 9556
+ 9575 9578
+ 9735 1
+ 9575 9611
= 9736 9737
spec 9670 9555 9671
spec 9738 9556 9739
* 9552 1945
* 17 1945
+ 9741 9742
* 9575 1949
* 112 1949
+ 9744 9745
= 9746 1
+ 9733 9742
+ 9735 9745
= 9749 9736
= 9745 1
+ 8943 9551
+ 1953 2205
= 9753 9627
spec 53 17 1298
refl 9752
law 9756
subst 9754 8943 17 9755 9757
* 112 289
+ 1953 311
= 9759 9760
* 127 8
+ 2855 1973
= 9762 9763
all 9764
spec 74 17 1298
spec 9765 51 9766
spec 9761 112 9767
subst 9751 9752 9556 9758 9768
refl 9748
law 9770
subst 9750 9742 9556 9769 9771
+ 1 9745
= 9746 9773
= 9744 1
* 9552 51
* 9552 112
+ 9776 9777
* 9575 51
* 9575 127
+ 9779 9780
= 9781 1
+ 9552 9777
+ 9575 9780
= 9784 9604
= 9780 1
* 9551 112
* 1 9787
* 2205 127
* 5 9789
= 9790 59
* 2205 1
* 112 1973
= 9792 9793
all 3632
spec 86 17 1298
spec 9795 112 9796
spec 9794 112 9797
refl 9788
law 9799
subst 9791 9787 9554 9798 9800
* 9575 1
* 5 9792
= 9802 9803
spec 85 9551 3619
spec 9804 112 9805
subst 9786 9788 9555 9801 9806
refl 9783
law 9808
subst 9785 9777 9555 9807 9809
+ 1 9780
= 9781 9811
spec 53 9552 1298
refl 9778
law 9814
subst 9812 9776 9552 9813 9815
subst 9782 9783 9733 9810 9816
* 9575 289
+ 9779 9802
= 9818 9819
* 9665 8
* 9665 5
* 9665 1
+ 9822 9823
= 9821 9824
all 9825
spec 74 9552 1298
spec 9826 51 9827
spec 9820 112 9828
subst 9775 9778 9733 9817 9829
refl 9743
law 9831
subst 9774 9741 9733 9830 9832
subst 9747 9748 9734 9772 9833
* 9710 1
+ 9802 311
= 9835 9836
* 9666 1
+ 9823 59
= 9838 9839
all 9840
spec 80 9552 1298
spec 9841 17 9842
spec 9837 1945 9843
subst 9732 9743 9734 9834 9844
subst 9732 9734 9569 9740 9845
refl 9729
law 9847
subst 9731 9723 9569 9846 9848
+ 1 9726
= 9727 9850
= 9725 1
* 64 51
* 64 112
+ 9853 9854
* 9573 51
* 9573 127
+ 9856 9857
= 9858 1
+ 64 9854
+ 9573 9857
= 9861 9590
* 9573 1
* 5 70
= 9863 9864
spec 85 5 3619
spec 9865 112 9866
refl 9860
law 9868
subst 9862 9854 9550 9867 9869
+ 1 9857
= 9858 9871
spec 53 64 1298
refl 9855
law 9874
subst 9872 9853 64 9873 9875
subst 9859 9860 9714 9870 9876
* 9573 289
+ 9856 9863
= 9878 9879
* 9551 8
* 9551 5
* 9551 1
+ 9882 9883
= 9881 9884
all 9885
spec 74 64 1298
spec 9886 51 9887
spec 9880 112 9888
subst 9852 9855 9714 9877 9889
refl 9724
law 9891
subst 9851 9722 9714 9890 9892
subst 9728 9729 9715 9849 9893
* 9711 1
+ 9863 9835
= 9895 9896
* 9621 1
+ 9883 59
= 9898 9899
all 9900
spec 80 64 1298
spec 9901 9707 9902
spec 9897 1945 9903
subst 9713 9724 9715 9894 9904
subst 9713 9715 9571 9721 9905
* 9708 356
* 9711 618
= 9908 9895
= 618 1
= 1 1301
= 9112 193
add0 112
law 9913
refl 3722
law 9915
subst 9912 3448 112 9914 9916
addS 112 0
law 9918
subst 1824 3722 356 9917 9919
subst 9911 1307 356 9920 1829
subst 9910 1307 1945 1988 9921
refl 9907
law 9923
subst 9909 356 1945 9922 9924
* 1 618
= 9564 9926
= 9563 1
+ 64 9552
+ 9929 17
+ 9573 9575
+ 9931 1
+ 9573 9604
= 9932 9933
spec 9700 9552 9701
spec 9934 17 9935
= 9563 3715
= 9562 1
* 1 9614
* 5 25
+ 9573 59
= 9940 9941
spec 73 5 8993
spec 9942 9551 9943
= 9562 59
= 9545 1
= 9545 42
spec 3623 17 3624
refl 502
law 9949
subst 9947 406 9551 9948 9950
subst 9946 9621 9614 9630 9951
refl 505
law 9953
subst 9945 502 9614 9952 9954
subst 9938 9939 9929 9944 9955
refl 506
law 9957
subst 9937 505 9929 9956 9958
subst 9928 9930 9708 9936 9959
refl 507
law 9961
subst 9927 506 9708 9960 9962
subst 9706 9907 9709 9925 9963
subst 9706 9709 9571 9906 9964
refl 508
law 9966
subst 9705 507 9571 9965 9967
subst 9567 9572 9561 9704 9968
subst 9566 508 9561 9969 9967
+ 9555 9614
+ 9552 9971
+ 9550 9972
+ 64 9973
+ 17 9974
+ 17 2205
+ 9578 9976
+ 9575 9977
+ 9574 9978
+ 9573 9979
+ 112 9980
= 9981 1
+ 17 9973
+ 64 9983
+ 112 9979
+ 9573 9985
= 9986 9590
= 9985 1
+ 17 9972
+ 9550 9989
+ 112 9978
+ 9574 9991
= 9992 9597
= 9991 1
+ 17 9971
+ 9552 9995
+ 112 9977
+ 9575 9997
= 9998 9604
= 9997 1
+ 9555 9615
+ 112 9976
+ 9578 10002
= 10003 9611
refl 10001
law 10005
subst 10004 9615 9557 9620 10006
+ 112 9611
+ 9578 113
= 10008 10009
spec 3750 9555 3751
spec 10010 9614 10011
subst 10000 10001 9558 10007 10012
refl 9996
law 10014
subst 9999 9995 9558 10013 10015
+ 112 9604
+ 9575 113
= 10017 10018
spec 3750 9552 3751
spec 10019 9971 10020
subst 9994 9996 9559 10016 10021
refl 9990
law 10023
subst 9993 9989 9559 10022 10024
+ 112 9597
+ 9574 113
= 10026 10027
spec 3750 9550 3751
spec 10028 9972 10029
subst 9988 9990 9560 10025 10030
refl 9984
law 10032
subst 9987 9983 9560 10031 10033
+ 112 9590
+ 9573 113
= 10035 10036
spec 3750 64 3751
spec 10037 9973 10038
subst 9982 9984 9561 10034 10039
= 9547 113
= 9546 1
+ 1 1033
+ 51 10043
* 10044 9614
+ 5 3615
+ 51 10046
* 10047 9976
= 10048 1
+ 9550 9733
+ 64 10050
+ 9614 10051
+ 9574 9735
+ 9573 10053
+ 9976 10054
= 10055 1
+ 9555 9551
+ 9552 10057
+ 9550 10058
+ 64 10059
+ 5 10060
+ 9578 2205
+ 9575 10062
+ 9574 10063
+ 9573 10064
+ 17 10065
= 10066 1
+ 5 10059
+ 64 10068
+ 17 10064
+ 9573 10070
= 10071 9590
= 10070 1
+ 5 10058
+ 9550 10074
+ 17 10063
+ 9574 10076
= 10077 9597
= 10076 1
+ 5 10057
+ 9552 10080
+ 17 10062
+ 9575 10082
= 10083 9604
+ 17 9611
+ 9578 25
= 10085 10086
spec 9181 9555 9182
spec 10087 9551 10088
refl 10081
law 10090
subst 10084 10080 9971 10089 10091
+ 17 9604
+ 9575 25
= 10093 10094
spec 9181 9552 9182
spec 10095 10057 10096
subst 10079 10081 9972 10092 10097
refl 10075
law 10099
subst 10078 10074 9972 10098 10100
+ 17 9597
+ 9574 25
= 10102 10103
spec 9181 9550 9182
spec 10104 10058 10105
subst 10073 10075 9973 10101 10106
refl 10069
law 10108
subst 10072 10068 9973 10107 10109
+ 17 9590
+ 9573 25
= 10111 10112
spec 9181 64 9182
spec 10113 10059 10114
subst 10067 10069 9974 10110 10115
+ 9551 10051
+ 5 10117
+ 2205 10054
+ 17 10119
= 10120 25
= 10119 1
+ 9551 10050
+ 64 10123
+ 2205 10053
+ 9573 10125
= 10126 9590
= 10125 1
+ 9551 9733
+ 9550 10129
+ 2205 9735
+ 9574 10131
= 10132 9597
= 10131 1
+ 9551 9555
+ 9552 10135
+ 2205 9578
+ 9575 10137
= 10138 9604
spec 9628 9555 9629
refl 10136
law 10141
subst 10139 10135 10057 10140 10142
+ 2205 9604
+ 9575 9626
= 10144 10145
+ 8772 8
+ 8772 1
+ 5 10148
= 10147 10149
all 10150
spec 34 9551 1298
spec 10151 9552 10152
spec 10146 9555 10153
subst 10134 10136 10058 10143 10154
refl 10130
law 10156
subst 10133 10129 10058 10155 10157
+ 2205 9597
+ 9574 9626
= 10159 10160
spec 10151 9550 10152
spec 10161 9733 10162
subst 10128 10130 10059 10158 10163
refl 10124
law 10165
subst 10127 10123 10059 10164 10166
+ 2205 9590
+ 9573 9626
= 10168 10169
spec 10151 64 10152
spec 10170 10050 10171
subst 10122 10124 10060 10167 10172
refl 10118
law 10174
subst 10121 10117 10060 10173 10175
+ 9976 1
+ 17 9626
= 10177 10178
spec 8846 9551 8847
spec 10179 10051 10180
subst 10056 10118 10061 10176 10181
subst 10056 10061 9974 10116 10182
* 51 9614
* 10043 9614
+ 10184 10185
* 51 9976
* 10046 9976
+ 10187 10188
= 10189 1
+ 9614 10185
+ 9976 10188
= 10192 10177
= 10188 1
+ 9550 9555
+ 9929 10195
+ 9574 9578
+ 9931 10197
= 10198 1
+ 9552 10195
+ 64 10200
+ 9575 10197
+ 9573 10202
= 10203 9590
+ 9575 9597
+ 9574 9604
= 10205 10206
+ 9665 1
+ 5 10208
= 9668 10209
all 10210
spec 34 9552 1298
spec 10211 9550 10212
spec 10207 9555 10213
refl 10201
law 10215
subst 10204 10200 10050 10214 10216
spec 9934 10195 9935
subst 10199 10201 10051 10217 10218
* 1033 9614
+ 9939 10220
* 5 9976
* 3615 9976
+ 10222 10223
= 10224 1
+ 9929 10220
+ 9931 10223
= 10227 9932
= 10223 1
* 1033 5
* 1033 9551
+ 10230 10231
* 3615 17
* 3615 2205
+ 10233 10234
= 10235 1
+ 9550 10231
+ 9574 10234
= 10238 9597
= 10234 1
* 112 9551
* 1 10241
* 127 2205
* 5 10243
= 10244 59
= 10243 1
* 406 112
* 3322 127
= 10248 2643
refl 10247
law 10250
subst 10249 406 9551 9948 10251
= 1 10248
* 3322 1
* 127 311
= 10254 10255
spec 3637 17 3638
spec 10256 112 10257
subst 10253 10247 10241 10258 10251
subst 10246 10247 9787 10252 10259
subst 10246 9787 9554 9798 10260
refl 10242
law 10262
subst 10245 10241 9554 10261 10263
spec 3618 9551 3620
subst 10240 10242 9555 10264 10265
refl 10237
law 10267
subst 10239 10231 9555 10266 10268
+ 1 10234
= 10235 10270
= 10233 1
* 1 148
* 5 146
= 10274 59
spec 3623 5 3624
refl 10273
law 10277
subst 10275 148 9549 10276 10278
spec 3618 5 3620
subst 10272 10273 9550 10279 10280
refl 10232
law 10282
subst 10271 10230 9550 10281 10283
subst 10236 10237 10195 10269 10284
* 3615 25
+ 10233 3616
= 10286 10287
* 17 252
* 10289 8
* 10289 5
* 10289 1
+ 10291 10292
= 10290 10293
all 10294
spec 74 1033 1298
spec 10295 5 10296
spec 10288 9551 10297
subst 10229 10232 10195 10285 10298
refl 10226
law 10300
subst 10228 10220 10195 10299 10301
+ 1 10223
= 10224 10303
refl 10221
law 10305
subst 10304 9939 9929 9944 10306
subst 10225 10226 10196 10302 10307
* 10046 1
+ 59 3616
= 10309 10310
spec 79 1033 9019
spec 10311 9614 10312
subst 10194 10221 10196 10308 10313
subst 10194 10196 10051 10219 10314
refl 10191
law 10316
subst 10193 10185 10051 10315 10317
+ 1 10188
= 10189 10319
= 10187 1
* 51 9551
+ 218 10322
* 51 2205
+ 1600 10324
= 10325 1
+ 5 10322
+ 17 10324
= 10328 25
spec 56 9551 1298
refl 10327
law 10331
subst 10329 10322 9551 10330 10332
+ 1 10324
= 10325 10334
refl 10323
law 10336
subst 10335 218 5 1638 10337
subst 10326 10327 9614 10333 10338
* 51 25
+ 1600 55
= 10340 10341
* 51 8
+ 218 55
= 10343 10344
all 10345
spec 74 51 1298
spec 10346 5 10347
spec 10342 9551 10348
subst 10321 10323 9614 10339 10349
refl 10186
law 10351
subst 10320 10184 9614 10350 10352
subst 10190 10191 10052 10318 10353
* 10047 1
+ 55 10309
= 10355 10356
spec 1979 10043 1980
spec 10357 9614 10358
subst 10049 10186 10052 10354 10359
subst 10049 10052 9974 10183 10360
* 10044 502
* 10047 9545
= 10363 10355
refl 10362
law 10365
subst 10364 502 9614 9952 10366
* 1 9545
= 9546 10368
= 723 1
+ 10043 51
+ 10046 51
= 10372 1
+ 51 1033
+ 1 10374
+ 5 289
+ 51 8
= 10376 10377
spec 34 1 1298
spec 33 51 10379
spec 10378 1033 10380
+ 1033 51
+ 1 10382
+ 3615 51
+ 5 10384
= 10385 8
+ 3615 1
+ 1 3615
= 10387 10388
spec 15 1033 1298
spec 10389 51 10390
refl 10383
law 10392
subst 10386 10382 10374 10391 10393
+ 10046 1
+ 5 10387
= 10395 10396
spec 22 1033 8889
spec 10397 51 10398
subst 10373 10383 10375 10394 10399
subst 10373 10375 10044 10381 10400
s 10043
= 1 10372
+ 10043 0
s 10404
+ 10046 0
s 10406
= 10407 193
add0 10043
law 10409
refl 10405
law 10411
subst 10408 10404 10043 10410 10412
addS 10043 0
law 10414
subst 10373 10405 10402 10413 10415
refl 10371
law 10417
subst 10403 10371 10402 10416 10418
= 723 193
= 625 1
* 1945 1
* 1949 5
= 10423 1
+ 55 311
+ 218 2855
= 10426 1
+ 1 311
+ 5 2855
= 10429 8
refl 10428
law 10431
subst 10430 311 1033 3625 10432
+ 1 2855
= 10426 10434
refl 10425
law 10436
subst 10435 55 1 2204 10437
subst 10427 10428 10043 10433 10438
spec 1975 1 1981
subst 10424 10425 10043 10439 10440
= 625 64
refl 361
law 10443
subst 10442 356 1945 9922 10444
subst 10421 10422 10043 10441 10445
refl 501
law 10447
subst 10420 361 10043 10446 10448
subst 10370 10402 10371 10419 10449
subst 10370 10371 10044 10401 10450
refl 503
law 10452
subst 10369 501 10044 10451 10453
subst 10042 10362 10045 10367 10454
subst 10042 10045 9974 10361 10455
refl 504
law 10457
subst 10041 503 9974 10456 10458
subst 9548 9975 9561 10040 10459
subst 9548 9561 508 9970 10460
gen 10461
gen 10462
gen 10463
gen 10464
mp 513 9544 10465
intro 10466
imp 480 8311
all 10468
imp 10469 89
all 10470
imp 10471 89
imp 204 10472
all 10473
spec 10473 1 1298
spec 92 1 1298
mp 92 10475 10476
intro 10477
imp 360 8311
all 10479
imp 10480 89
all 10481
imp 10482 89
imp 436 10483
imp 10473 10484
all 10485
= 7 0
imp 10487 89
all 10488
imp 10489 89
imp 10490 491
all 10491
imp 10492 89
all 10493
imp 10494 89
imp 97 10495
ind 10473
* 6 112
s 10498
* 10499 1
* 238 0
s 10501
= 10500 10502
imp 10503 89
all 10504
imp 10505 89
imp 10490 10506
all 10507
spec 10493 0 1298
spec 181 1 1298
imp 97 186
imp 236 10511
= 722 17
imp 10513 89
all 10514
imp 10515 89
imp 108 4577
imp 10516 10517
all 10518
spec 125 193 1298
spec 10519 0 10520
spec 10512 1 10521
mp 10490 10522 1298
mp 97 10523 5020
mp 180 10510 10524
intro 10525
dne 10526
intro 10527
gen 10528
mp 10508 10509 10529
intro 10530
intro 10531
mp 10496 10497 10532
spec 7508 5 7509
mp 102 10534 7511
mp 436 10535 1298
mp 204 1298 10536
= 7 618
imp 10538 89
all 10539
imp 10540 89
* 6985 17
s 10542
= 8321 10543
imp 10544 89
all 10545
imp 10546 89
imp 10541 10547
all 10548
imp 10549 89
all 10550
imp 10551 89
* 441 5
= 10553 8514
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
= 113 112
imp 10560 89
all 10561
imp 10562 89
* 571 5
= 10564 8525
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 8302 10571
imp 8463 10572
imp 6983 10573
imp 1216 10574
imp 6547 7033
imp 302 10576
all 10577
* 742 5
s 8550
= 10579 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 436 10587
imp 7114 10588
imp 10578 10589
imp 7029 10590
all 10591
= 289 576
imp 10593 89
all 10594
imp 10595 89
= 59 747
imp 10597 89
all 10598
imp 10599 89
imp 421 10600
imp 302 10601
all 10602
* 775 5
* 6256 1
s 10605
= 10604 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 436 10613
imp 432 10614
imp 10603 10615
imp 10596 10616
all 10617
all 10618
spec 457 112 1298
spec 10619 17 10620
spec 10592 17 10621
spec 10575 5 10622
mp 417 10623 1298
mp 428 10624 1298
spec 92 17 1298
mp 10563 10625 10626
mp 797 10627 1298
= 7 620
imp 10629 89
all 10630
imp 10631 89
* 8655 17
s 10633
= 8687 10634
imp 10635 89
all 10636
imp 10637 89
imp 10632 10638
all 10639
imp 10640 89
all 10641
imp 10642 89
= 7 846
imp 10644 89
all 10645
imp 10646 89
* 7258 1
* 7289 17
s 10649
= 10648 10650
imp 10651 89
all 10652
imp 10653 89
imp 10647 10654
all 10655
imp 10656 89
all 10657
imp 10658 89
* 127 10634
+ 10660 17
* 8655 10661
s 10662
= 8687 10663
imp 10664 89
all 10665
imp 10666 89
imp 10632 10667
all 10668
* 17 8514
+ 10670 1
spec 10657 10671 1298
* 775 1
= 10673 5
imp 10674 89
all 10675
imp 10676 89
s 8764
* 8370 10678
* 112 10678
+ 10680 5
* 6985 10681
s 10682
= 1 10663
* 8655 1
s 10685
* 127 10686
+ 10687 1
* 8655 10688
s 10689
* 8657 10686
= 10690 10691
* 7289 1
s 10693
* 5 10694
+ 10695 1
* 7289 10696
s 10697
* 7289 5
s 10699
* 10700 10694
= 10698 10701
all 10702
spec 468 6985 1298
spec 10703 112 10704
spec 10692 5 10705
refl 10683
law 10707
subst 10684 10683 10679 10706 10708
= 1 127
imp 10710 89
* 8657 10634
= 8687 10712
imp 10713 89
all 10714
imp 10715 89
* 7289 252
s 10717
= 10673 10718
imp 10719 89
all 10720
imp 10721 89
* 10718 5
= 10673 10723
imp 10724 89
all 10725
imp 10726 89
imp 10722 10727
= 8607 17
imp 10729 89
all 10730
imp 10731 89
= 8607 69
imp 10733 89
all 10734
imp 10735 89
imp 10732 10736
all 10737
* 193 569
s 10739
spec 322 10740 1298
spec 10738 8370 10741
spec 10728 10678 10742
= 7 252
imp 10744 89
all 10745
imp 10746 89
= 10648 10718
imp 10748 89
all 10749
imp 10750 89
imp 8684 10751
spec 10752 1 1298
spec 209 127 8260
spec 325 1 1298
spec 324 127 10755
mp 10632 10756 1298
mp 6403 10754 10757
mp 10711 10758 1298
mp 10747 10753 10759
mp 8691 10743 10760
mp 10716 1298 10761
intro 10762
* 7289 112
s 10764
* 10718 10765
= 10648 10766
imp 10767 89
all 10768
imp 10769 89
subst 1851 1 127 1298 1853
* 846 747
s 10772
* 10773 1
= 10774 5
imp 10775 89
all 10776
imp 10777 89
* 10678 8370
= 1 10712
* 8657 1
* 1 8657
= 10781 10782
spec 66 8370 1298
spec 10783 10678 10784
refl 10679
law 10786
subst 10780 10679 10779 10785 10787
* 6226 1
= 10789 10634
imp 10790 89
all 10791
imp 10792 89
= 10774 10765
imp 10794 89
all 10795
imp 10796 89
* 10765 5
= 10774 10798
imp 10799 89
all 10800
imp 10801 89
imp 10797 10802
* 1500 780
s 10804
* 10805 1
= 10806 17
imp 10807 89
all 10808
imp 10809 89
= 10806 69
imp 10811 89
all 10812
imp 10813 89
imp 10810 10814
all 10815
spec 322 6197 1298
spec 10816 10678 10817
spec 10803 8370 10818
* 6197 17
= 10820 10678
spec 10791 17 1298
mp 10821 10822 1298
intro 10823
mp 10793 10819 10824
subst 10778 10779 10679 10788 10825
subst 10770 127 1 10771 10826
mp 10716 1298 10827
intro 10828
mp 10711 10763 10829
intro 10830
dne 10831
subst 10677 10679 10683 10709 10832
intro 10833
gen 10834
mp 10669 10672 10835
intro 10836
mp 10659 1298 10837
intro 10838
gen 10839
mp 10556 1298 10840
intro 10841
dne 10842
mp 10643 1298 10843
intro 10844
gen 10845
mp 10559 10628 10846
intro 10847
dne 10848
mp 10552 1298 10849
intro 10850
gen 10851
mp 10471 10537 10852
intro 10853
dne 10854
intro 10855
intro 10856
gen 10857
mp 10486 10533 10858
mp 10474 10478 10859
intro 10860
intro 10861
gen 10862
gen 10863
mp 500 10467 10864
intro 10865
s 148
* 17 10867
+ 10868 5
* 112 10869
s 10870
= 10871 1
* 17 17
* 5 10873
* 1 10874
+ 5147 9573
+ 10875 10876
+ 51 10877
s 406
* 10879 10867
= 1 10880
= 10880 1
+ 51 9573
+ 51 5147
* 10883 10884
+ 51 9551
+ 51 9549
* 10886 10887
= 10888 1
+ 10875 9573
+ 10884 10890
* 5 9554
+ 10892 9551
+ 10887 10893
= 10894 1
+ 5147 10890
+ 51 10896
+ 9549 10893
+ 51 10898
= 10899 289
+ 10892 1
+ 9549 10901
+ 9549 1
+ 10892 10903
= 10902 10904
+ 5316 8
+ 5316 1
+ 5 10907
= 10906 10908
all 10909
spec 34 5147 1298
spec 10910 10875 10911
spec 10905 9573 10912
refl 10897
law 10914
subst 10900 10896 10877 10913 10915
+ 10887 1
+ 51 10903
= 10917 10918
+ 1858 1
= 10920 10377
all 10921
spec 23 51 1298
spec 10922 5147 10923
spec 10919 10890 10924
subst 10895 10897 10878 10916 10925
* 51 10884
* 9573 10884
+ 10927 10928
* 51 10887
* 9551 10887
+ 10930 10931
= 10932 1
+ 10884 10928
+ 10887 10931
= 10935 10917
= 10931 1
+ 9573 10875
+ 9551 1
+ 1 9551
= 10939 10940
spec 15 9573 1298
spec 10941 10875 10942
* 9573 5147
+ 9856 10944
* 9551 51
* 9551 9549
+ 10946 10947
= 10948 1
+ 9573 10944
+ 9551 10947
= 10951 10939
= 10947 1
* 1 10873
* 5 10954
* 5 9553
* 17 10956
= 10957 1
* 64 10873
spec 9865 10873 9866
* 59 10873
* 69 9553
* 1 9553
= 10962 10963
= 70 5147
spec 66 5 1298
spec 10965 1 10966
refl 10961
law 10968
subst 10964 59 64 10967 10969
= 1 10962
* 148 1
* 112 59
= 10972 10973
all 10974
spec 86 5 1298
spec 10975 1 10976
spec 84 10873 10977
subst 10971 10961 10955 10978 10969
subst 10958 10961 10959 10970 10979
subst 10958 10959 10875 10960 10980
* 17 5147
* 5 10982
* 112 9549
* 17 10984
= 10985 70
= 10984 1
* 5147 17
* 9549 1
* 5 311
= 10989 10990
spec 85 17 3619
spec 10991 17 10992
* 70 17
* 148 112
= 10995 1033
= 311 1033
spec 66 17 1298
spec 10997 1 10998
refl 10994
law 11000
subst 10996 70 5147 10999 11001
= 1 10995
spec 9795 1 9796
spec 10974 17 11004
subst 11003 10994 10982 11005 11001
subst 10987 10994 10988 11002 11006
subst 10987 10988 10954 10993 11007
refl 10983
law 11009
subst 10986 10982 10954 11008 11010
* 17 311
= 9883 11012
spec 10975 17 10976
spec 11013 5147 11014
subst 10953 10983 10955 11011 11015
subst 10953 10955 10875 10981 11016
refl 10950
law 11018
subst 10952 10944 10875 11017 11019
+ 1 10947
= 10948 11021
spec 53 9573 1298
refl 10945
law 11024
subst 11022 9856 9573 11023 11025
subst 10949 10950 10938 11020 11026
* 9551 289
+ 10946 9883
= 11028 11029
* 2205 8
* 2205 5
+ 11032 9792
= 11031 11033
all 11034
spec 74 9573 1298
spec 11035 51 11036
spec 11030 5147 11037
subst 10937 10945 10938 11027 11038
subst 10937 10938 10890 10943 11039
refl 10934
law 11041
subst 10936 10928 10890 11040 11042
+ 1 10931
= 10932 11044
= 10930 1
* 51 5147
+ 1952 11047
* 51 9549
+ 1952 11049
= 11050 1
+ 51 11047
+ 51 11049
= 11053 289
spec 56 5147 1298
refl 11052
law 11056
subst 11054 11047 5147 11055 11057
+ 1 11049
= 11050 11059
refl 11048
law 11061
subst 11060 1952 51 1967 11062
subst 11051 11052 10884 11058 11063
* 51 289
+ 1952 55
= 11065 11066
spec 10346 51 10347
spec 11067 5147 11068
subst 11046 11048 10884 11064 11069
refl 10929
law 11071
subst 11045 10927 10884 11070 11072
subst 10933 10934 10891 11043 11073
* 10886 1
+ 55 9883
= 11075 11076
spec 1979 9573 1980
spec 11077 10884 11078
subst 10889 10929 10891 11074 11079
subst 10889 10891 10878 10926 11080
* 10883 459
* 10886 10867
= 11083 11075
= 10867 1
+ 5147 51
+ 1 9549
= 10903 11087
spec 15 5147 1298
spec 11088 51 11089
s 5147
+ 9549 51
= 1 11092
= 11092 1
+ 5147 0
s 11095
+ 9549 0
s 11097
= 11098 193
add0 5147
law 11100
refl 11096
law 11102
subst 11099 11095 5147 11101 11103
addS 5147 0
law 11105
subst 11094 11096 11091 11104 11106
refl 11086
law 11108
subst 11093 11086 11091 11107 11109
= 10867 193
refl 459
law 11112
subst 11111 70 5147 10999 11113
subst 11085 11091 11086 11110 11114
subst 11085 11086 10884 11090 11115
refl 11082
law 11117
subst 11084 459 10884 11116 11118
* 1 10867
= 10880 11120
= 10879 1
+ 9573 51
spec 10941 51 10942
s 9573
+ 9551 51
= 1 11126
= 11126 1
+ 9573 0
s 11129
+ 9551 0
s 11131
= 11132 193
add0 9573
law 11134
refl 11130
law 11136
subst 11133 11129 9573 11135 11137
addS 9573 0
law 11139
subst 11128 11130 11125 11138 11140
refl 11123
law 11142
subst 11127 11123 11125 11141 11143
= 10879 193
spec 10997 5 10998
refl 464
law 11147
subst 11145 69 9573 11146 11148
subst 11122 11125 11123 11144 11149
subst 11122 11123 10883 11124 11150
refl 465
law 11152
subst 11121 464 10883 11151 11153
subst 10882 11082 10885 11119 11154
subst 10882 10885 10878 11081 11155
subst 10881 465 10878 11156 11153
+ 10877 51
+ 9549 9551
+ 10892 11159
+ 11160 51
= 11161 1
+ 51 10876
+ 10875 11163
+ 10892 289
+ 51 10901
= 11165 11166
* 17 9577
+ 11168 8
+ 11168 1
+ 5 11170
= 11169 11171
all 11172
spec 34 10875 1298
spec 11173 51 11174
spec 11167 10876 11175
+ 10876 51
+ 10875 11177
+ 11159 51
+ 10892 11179
= 11180 10901
= 11179 1
+ 5147 10883
+ 9549 289
= 11184 10918
spec 10910 51 10911
spec 11185 9573 11186
+ 5147 11123
+ 9549 11126
= 11189 10903
refl 11188
law 11191
subst 11190 11123 10883 11124 11192
+ 11159 1
+ 9549 10939
= 11194 11195
+ 5316 5
+ 11197 1
= 11198 10906
all 11199
spec 23 5147 1298
spec 11200 9573 11201
spec 11196 51 11202
subst 11182 11188 11183 11193 11203
subst 11182 11183 11163 11187 11204
refl 11178
law 11206
subst 11181 11177 11163 11205 11207
+ 11160 1
+ 10892 11194
= 11209 11210
+ 11168 5
+ 11212 1
= 11213 11169
all 11214
spec 23 10875 1298
spec 11215 10876 11216
spec 11211 51 11217
subst 11162 11178 11164 11208 11218
subst 11162 11164 10878 11176 11219
s 10877
= 1 11161
+ 10877 0
s 11223
+ 11160 0
s 11225
= 11226 193
add0 10877
law 11228
refl 11224
law 11230
subst 11227 11223 10877 11229 11231
addS 10877 0
law 11233
subst 11162 11224 11221 11232 11234
refl 11158
law 11236
subst 11222 11158 11221 11235 11237
= 10871 193
= 10870 1
* 1 9573
+ 11241 5
+ 1 11242
* 17 11243
* 5 9551
+ 11245 17
+ 5 11246
* 112 11247
= 11248 1
* 17 11242
+ 70 11250
* 112 11246
+ 148 11252
= 11253 1
+ 5147 11250
+ 9549 11252
= 11256 10903
= 11252 1
* 17 11241
+ 11259 69
* 112 11245
+ 11261 406
= 11262 1
+ 10875 69
+ 10892 406
= 11265 10901
refl 11264
law 11267
subst 11266 69 9573 11146 11268
+ 1 406
= 11262 11270
= 11261 1
* 17 9573
* 1 11273
* 5 10241
= 11275 59
= 10241 1
* 9573 17
spec 11013 17 11014
* 69 17
= 10247 1033
refl 11280
law 11282
subst 11281 69 9573 11146 11283
= 1 10247
* 406 1
* 112 70
= 11286 11287
spec 9795 5 9796
spec 11288 17 11289
subst 11285 11280 11273 11290 11283
subst 11277 11280 11278 11284 11291
subst 11277 11278 10874 11279 11292
refl 11274
law 11294
subst 11276 11273 10874 11293 11295
* 5147 9573
spec 10991 9573 10992
* 70 9573
* 148 9551
= 11300 9552
refl 11299
law 11302
subst 11301 70 5147 10999 11303
= 1 11300
spec 10974 9573 11004
subst 11305 11299 11259 11306 11303
subst 11272 11299 11297 11304 11307
subst 11272 11297 11274 11298 11308
subst 11272 11274 10875 11296 11309
refl 11260
law 11311
subst 11271 11259 10875 11310 11312
subst 11263 11264 10890 11269 11313
+ 11245 1
* 112 11315
+ 11261 311
= 11316 11317
spec 9765 11241 9766
spec 11318 5 11319
subst 11258 11260 10890 11314 11320
refl 11255
law 11322
subst 11257 11250 10890 11321 11323
+ 1 11252
= 11253 11325
refl 11251
law 11327
subst 11326 70 5147 10999 11328
subst 11254 11255 10896 11324 11329
spec 9765 1 9766
spec 8956 11242 11331
subst 11249 11251 10896 11330 11332
subst 11249 10896 10877 10913 11333
= 10870 311
= 10869 1
+ 11242 1
+ 11246 5
= 11338 1
+ 11241 13
+ 11245 8
+ 5 11315
= 11341 11342
* 17 2205
+ 11344 8
+ 11344 1
+ 5 11346
= 11345 11347
all 11348
spec 34 11241 1298
spec 11349 1 11350
spec 11343 5 11351
+ 11241 8
+ 11245 18
= 11354 11315
refl 11353
law 11356
subst 11355 8 13 9139 11357
+ 11246 1
+ 11245 25
= 11359 11360
+ 11344 5
+ 11362 1
= 11363 11345
all 11364
spec 23 11241 1298
spec 11365 5 11366
spec 11361 1 11367
subst 11339 11353 11340 11358 11368
subst 11339 11340 11243 11352 11369
= 10869 13
= 10868 1
* 5 10884
* 17 10887
= 11374 1
+ 5 11241
spec 8280 11241 8281
* 5 5147
+ 8940 11378
* 17 9549
+ 8943 11380
= 11381 1
+ 5 11378
+ 17 11380
= 11384 25
= 11380 1
* 64 17
spec 9865 17 9866
* 59 17
* 69 112
= 11390 1033
refl 11389
law 11392
subst 11391 59 64 10967 11393
= 1 11390
spec 84 17 10977
subst 11395 11389 11378 11396 11393
subst 11386 11389 11387 11394 11397
subst 11386 11387 11241 11388 11398
refl 11383
law 11400
subst 11385 11378 11241 11399 11401
+ 1 11380
= 11381 11403
refl 11379
law 11405
subst 11404 8940 5 3415 11406
subst 11382 11383 11376 11402 11407
spec 8972 5147 8973
subst 11375 11379 11376 11408 11409
subst 11375 11376 11242 11377 11410
= 10868 70
refl 460
law 11413
subst 11412 459 10884 11116 11414
subst 11372 11373 11242 11411 11415
refl 461
law 11417
subst 11371 460 11242 11416 11418
subst 11336 11337 11243 11370 11419
refl 462
law 11421
subst 11335 461 11243 11420 11422
subst 11240 11244 10877 11334 11423
refl 463
law 11425
subst 11239 462 10877 11424 11426
subst 10872 11221 11158 11238 11427
subst 10872 11158 10878 11220 11428
subst 10872 10878 465 11157 11429
gen 11430
gen 11431
gen 11432
mp 469 10866 11433
intro 11434
* 5566 5
* 6197 1
s 11437
= 11436 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
= 58 252
imp 11446 89
all 11447
spec 6982 193 1298
spec 293 1 1298
mp 293 11449 11450
imp 692 186
imp 6838 11452
spec 10519 17 10520
spec 11453 112 11454
+ 193 5
= 11456 17
spec 478 5 1298
+ 6 17
= 11459 1
+ 51 13
+ 168 5
= 1 11462
= 11462 1
+ 3688 5
= 11465 1
+ 51 18
= 11467 289
refl 10377
law 11469
subst 11468 8 13 9139 11470
+ 3688 1
+ 51 25
= 11472 11473
spec 10922 5 10923
spec 11474 1 11475
subst 11466 10377 11461 11471 11476
= 11462 13
= 168 1
+ 5 51
spec 8280 51 8281
= 1 1342
= 1342 1
s 5106
= 3721 193
add0 5
law 11486
refl 11484
law 11488
subst 11485 5106 5 11487 11489
addS 5 0
law 11491
subst 11483 11484 6 11490 11492
refl 11480
law 11494
subst 11482 11480 6 11493 11495
subst 11479 11480 1858 11481 11496
refl 7
law 11498
subst 11478 6 1858 11497 11499
subst 11464 10920 11461 11477 11500
subst 11463 7 11461 11501 11499
+ 289 5
spec 10922 1 10923
spec 10921 5 11504
= 11459 42
= 6 1
+ 1 51
spec 15 1 1298
spec 14 51 11509
= 1 11480
= 11480 1
s 5097
= 11484 193
refl 11513
law 11515
subst 11514 5097 1 5113 11516
addS 1 0
law 11518
subst 11512 11513 193 11517 11519
refl 11508
law 11521
subst 11511 11508 193 11520 11522
subst 11507 11508 289 11510 11523
refl 11456
law 11525
subst 11506 193 289 11524 11526
subst 11460 11503 11461 11505 11527
subst 11460 11461 7 11502 11528
subst 11460 7 17 1298 11529
mp 11457 11458 11530
intro 11531
mp 480 11455 11532
mp 5069 11533 1298
mp 8302 11451 11534
* 7136 5
s 10789
= 11536 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
* 5566 1
* 5565 5565
* 5565 11546
s 11547
= 11545 11548
imp 11549 89
all 11550
= 289 5565
imp 11552 89
all 11553
imp 11554 89
spec 404 437 1298
= 289 625
imp 11557 89
all 11558
imp 11559 89
imp 302 11560
imp 8471 11561
spec 309 168 1298
spec 11562 252 11563
mp 8467 11564 8492
mp 7029 11565 1298
mp 11555 11556 11566
* 620 747
s 11568
* 11569 5
s 10774
= 11570 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
* 618 17
* 618 7135
* 11579 11580
+ 11581 5
* 7136 11582
= 11583 11537
imp 11584 89
all 11585
imp 11586 89
* 356 5565
* 2953 11588
+ 11589 1
spec 11576 11590 1298
* 5566 11590
* 6197 11589
s 11593
= 11592 11594
spec 11585 11589 1298
= 11583 1
* 5566 11589
+ 11598 11545
* 7136 11581
+ 11600 11536
= 11601 1
+ 11598 11548
* 7135 7135
* 7135 11604
s 11605
+ 11600 11606
= 11607 1
* 570 11589
s 11609
+ 11598 11610
* 6135 11581
s 11612
+ 11600 11613
= 11614 1
+ 5566 570
* 11616 11589
s 11617
+ 7136 6135
* 11619 11581
s 11620
* 1 11581
s 11622
= 11621 11623
= 1 6226
= 6226 1
+ 356 168
* 11627 569
s 11628
+ 618 356
* 11630 576
s 11631
= 11632 1
+ 5565 570
s 11634
= 1 11619
+ 7136 1
+ 7135 1
s 11638
= 11637 11639
spec 11 5565 1298
spec 11640 570 11641
refl 11616
law 11643
subst 11636 11616 11635 11642 11644
= 11632 193
* 11630 1
+ 628 361
= 11647 11648
+ 620 5
* 11650 1
+ 7736 59
= 11651 11652
all 11653
spec 80 356 1298
spec 11654 168 11655
spec 11649 569 11656
refl 11629
law 11658
subst 11646 11628 11634 11657 11659
subst 11633 11635 11616 11645 11660
s 3511
= 6226 11662
+ 356 17
s 11664
= 1 11630
addS 356 17
law 11667
refl 11627
law 11669
subst 11666 11627 11665 11668 11670
= 620 193
+ 618 112
= 1 11673
refl 11664
law 11675
subst 11674 11664 127 1298 11676
refl 618
law 11678
subst 11672 127 11664 11677 11679
subst 9108 11665 11627 11671 11680
refl 6197
law 11682
subst 11663 618 11627 11681 11683
subst 11626 11629 11616 11661 11684
subst 11625 6197 11616 11685 11683
refl 11618
law 11687
subst 11624 11616 6197 11686 11688
+ 11598 11609
s 11690
+ 11600 11612
s 11692
= 11693 193
= 1 11620
* 11619 1
* 7136 1
* 6135 1
+ 11697 11698
= 11696 11699
+ 11569 5
* 11701 1
* 11569 1
+ 11703 59
= 11702 11704
all 11705
spec 80 5566 1298
spec 11706 570 11707
spec 11700 11589 11708
refl 11617
law 11710
subst 11695 11617 11690 11709 11711
refl 11691
law 11713
subst 11694 11690 11617 11712 11714
addS 11598 11609
law 11716
subst 11615 11691 11618 11715 11717
subst 11615 11618 11594 11689 11718
+ 11600 193
= 11607 11720
= 1 11612
= 11612 1
* 168 2953
* 569 11588
* 11724 11725
* 576 11580
* 1 11727
= 11728 11605
* 356 11579
= 1 11730
= 11730 1
* 168 5
* 356 11733
* 356 17
* 618 11735
= 11736 628
refl 11734
law 11738
subst 11737 11733 569 1298 11739
+ 11245 9549
+ 9573 11741
+ 5 11742
= 1 11736
= 11736 1
+ 5 9573
* 1945 11746
* 1949 9556
= 11748 1
+ 11746 11741
+ 9556 1
+ 17 10939
= 11751 11752
spec 8846 9573 8847
spec 11753 11741 11754
* 51 11746
* 112 11746
+ 11756 11757
* 51 9556
* 127 9556
+ 11759 11760
= 11761 1
+ 11746 11757
+ 9556 11760
= 11764 11751
= 11760 1
+ 9549 11245
+ 1 5316
= 10907 11768
spec 15 9549 1298
spec 11769 11245 11770
* 112 9573
+ 148 11772
* 127 9551
+ 146 11774
= 11775 1
+ 9549 11772
+ 5316 11774
= 11778 10907
= 11774 1
* 5 406
* 17 3322
= 11782 70
refl 11781
law 11784
subst 11783 406 9551 9948 11785
* 9549 17
* 5316 1
* 17 1973
= 11788 11789
spec 10975 112 10976
spec 11790 17 11791
* 148 17
* 146 112
= 11794 1033
refl 11793
law 11796
subst 11795 148 9549 10276 11797
= 1 11794
* 146 1
* 127 70
= 11800 11801
spec 3637 5 3638
spec 11802 17 11803
subst 11799 11793 11772 11804 11797
subst 11780 11793 11787 11798 11805
subst 11780 11787 11781 11792 11806
subst 11780 11781 11245 11786 11807
refl 11777
law 11809
subst 11779 11772 11245 11808 11810
+ 1 11774
= 11775 11812
refl 11773
law 11814
subst 11813 148 9549 10276 11815
subst 11776 11777 11767 11811 11816
* 127 25
+ 146 1973
= 11818 11819
* 252 8
+ 3633 2758
= 11821 11822
all 11823
spec 74 112 1298
spec 11824 5 11825
spec 11820 9573 11826
subst 11766 11773 11767 11817 11827
subst 11766 11767 11741 11771 11828
refl 11763
law 11830
subst 11765 11757 11741 11829 11831
+ 1 11760
= 11761 11833
= 11759 1
* 51 9573
+ 218 11836
+ 1600 10322
= 11838 1
+ 5 11836
+ 17 10322
= 11841 25
spec 56 9573 1298
refl 11840
law 11844
subst 11842 11836 9573 11843 11845
+ 1 10322
= 11838 11847
refl 11837
law 11849
subst 11848 218 5 1638 11850
subst 11839 11840 11746 11846 11851
spec 10342 9573 10348
subst 11835 11837 11746 11852 11853
refl 11758
law 11855
subst 11834 11756 11746 11854 11856
subst 11762 11763 11750 11832 11857
spec 1975 11746 1981
subst 11749 11758 11750 11858 11859
subst 11749 11750 11743 11755 11860
* 1945 11733
* 1949 11735
= 11863 1972
= 11735 1
* 3688 5
* 1945 17
= 11867 1
+ 218 69
+ 1600 406
= 11870 1
+ 5 69
+ 17 406
= 11873 25
refl 11872
law 11875
subst 11874 69 9573 11146 11876
= 11870 11270
refl 11869
law 11879
subst 11878 218 5 1638 11880
subst 11871 11872 11746 11877 11881
= 10422 10425
spec 1979 17 1980
spec 11883 5 11884
subst 11868 11869 11746 11882 11885
= 11735 5147
refl 11733
law 11888
subst 11887 168 3688 3733 11889
subst 11865 11866 11746 11886 11890
refl 11862
law 11892
subst 11864 11733 11746 11891 11893
* 1 11735
= 11736 11895
subst 11896 356 1945 9922 11739
subst 11745 11862 11747 11894 11897
subst 11745 11747 11743 11861 11898
subst 11744 11734 11743 11899 11739
+ 5 9549
* 3688 11901
+ 17 5316
* 1945 11903
= 11904 1
+ 9573 11245
+ 11901 11906
+ 9551 11344
+ 11903 11908
= 11909 1
+ 9549 11906
+ 5 11911
+ 5316 11908
+ 17 11913
= 11914 25
= 11913 1
+ 9573 11767
+ 5316 11344
+ 9551 11918
= 11919 10939
refl 11917
law 11921
subst 11920 11767 11741 11771 11922
+ 5316 10939
+ 9551 10907
= 11924 11925
+ 854 8
+ 854 1
+ 5 11928
= 11927 11929
all 11930
spec 34 9549 1298
spec 11931 9573 11932
spec 11926 11245 11933
subst 11916 11917 11742 11923 11934
refl 11912
law 11936
subst 11915 11911 11742 11935 11937
+ 11903 1
+ 17 10907
= 11939 11940
spec 8846 9549 8847
spec 11941 11906 11942
subst 11910 11912 11743 11938 11943
* 51 11901
* 17 11901
+ 11945 11946
* 51 11903
* 112 11903
+ 11948 11949
= 11950 1
+ 11901 11946
+ 11903 11949
= 11953 11939
= 11949 1
+ 69 11380
* 112 5316
+ 406 11957
= 11958 1
+ 9573 11380
+ 9551 11957
= 11961 10939
= 11957 1
* 9573 112
spec 11013 112 11014
* 406 127
= 11966 2643
refl 11390
law 11968
subst 11967 69 9573 11146 11969
= 1 11966
spec 11288 112 11289
subst 11971 11390 11380 11972 11969
subst 11963 11390 11964 11970 11973
subst 11963 11964 11245 11965 11974
refl 11960
law 11976
subst 11962 11380 11245 11975 11977
+ 1 11957
= 11958 11979
refl 11956
law 11981
subst 11980 69 9573 11146 11982
subst 11959 11960 11906 11978 11983
* 112 25
+ 406 311
= 11985 11986
spec 9765 5 9766
spec 11987 9549 11988
subst 11955 11956 11906 11984 11989
refl 11952
law 11991
subst 11954 11946 11906 11990 11992
+ 1 11949
= 11950 11994
= 11948 1
+ 218 11049
* 51 5316
+ 1600 11998
= 11999 1
+ 5 11049
+ 17 11998
= 12002 25
spec 56 9549 1298
refl 12001
law 12005
subst 12003 11049 9549 12004 12006
+ 1 11998
= 11999 12008
refl 11997
law 12010
subst 12009 218 5 1638 12011
subst 12000 12001 11901 12007 12012
spec 10342 9549 10348
subst 11996 11997 11901 12013 12014
refl 11947
law 12016
subst 11995 11945 11901 12015 12017
subst 11951 11952 11907 11993 12018
spec 11883 11901 11884
subst 11905 11947 11907 12019 12020
subst 11905 11907 11743 11944 12021
* 3688 2953
* 1945 11579
= 12024 10422
= 11579 1
* 1945 5
* 1949 17
= 12028 1
+ 218 148
+ 1600 146
= 12031 1
+ 5 148
+ 17 146
= 12034 25
refl 12033
law 12036
subst 12035 148 9549 10276 12037
+ 1 146
= 12031 12039
refl 12030
law 12041
subst 12040 218 5 1638 12042
subst 12032 12033 11901 12038 12043
spec 1975 5 1981
subst 12029 12030 11901 12044 12045
= 11579 5147
refl 2953
law 12048
subst 12047 356 1945 9922 12049
subst 12026 12027 11901 12046 12050
refl 12023
law 12052
subst 12025 2953 11901 12051 12053
* 1 11579
= 11730 12055
refl 11724
law 12057
subst 12056 168 3688 3733 12058
subst 11732 12023 11902 12054 12059
subst 11732 11902 11743 12022 12060
subst 11732 11743 11734 11900 12061
subst 11732 11734 5565 11740 12062
subst 11731 11724 5565 12063 12058
* 7135 1
= 12065 11605
= 1 11727
= 11727 1
* 569 356
* 12069 5565
* 576 618
* 12071 7135
* 1 7135
= 12072 12073
* 576 1
= 12075 3511
spec 66 569 1298
spec 12076 356 12077
refl 12070
law 12079
subst 12074 12069 5565 12078 12080
= 1 12072
* 12071 1
* 576 628
= 12083 12084
* 747 5
* 12086 1
* 747 59
= 12087 12088
all 12089
spec 86 569 1298
spec 12090 356 12091
spec 12085 5565 12092
subst 12082 12070 11725 12093 12080
subst 12068 12070 11546 12081 12094
refl 11725
law 12096
subst 12067 11725 11546 12095 12097
refl 11547
law 12099
subst 12066 11546 11725 12098 12100
subst 11729 5565 11724 12064 12101
* 11579 1
* 6135 12103
* 11730 12075
= 12104 12105
* 6181 59
* 747 1
* 625 12108
= 12107 12109
all 12110
* 4380 59
* 1006 70
= 12112 12113
all 12114
all 12115
spec 412 168 1298
spec 12116 569 12117
spec 12111 2953 12118
spec 12106 11588 12119
subst 11723 11726 11547 12102 12120
refl 11609
law 12122
subst 11722 11609 11547 12121 12123
refl 11603
law 12125
subst 11721 11547 11609 12124 12126
subst 11608 11611 11594 11719 12127
+ 11600 1
= 11601 12129
refl 11599
law 12131
subst 12130 11545 11548 1298 12132
subst 11602 11603 11594 12128 12133
+ 11581 1
* 7136 12135
+ 11600 11697
= 12136 12137
* 11569 8
+ 11570 11703
= 12139 12140
all 12141
spec 74 5566 1298
spec 12142 11589 12143
spec 12138 1 12144
subst 11597 11599 11594 12134 12145
mp 11595 11596 12146
intro 12147
mp 11587 11591 12148
intro 12149
mp 11578 1298 12150
intro 12151
gen 12152
mp 11551 11567 12153
intro 12154
dne 12155
mp 11544 1298 12156
intro 12157
gen 12158
mp 11448 11535 12159
intro 12160
dne 12161
mp 11445 1298 12162
intro 12163
gen 12164
mp 435 1298 12165
intro 12166
dne 12167
intro 12168
intro 12169
intro 12170
intro 12171
gen 12172
gen 12173
gen 12174
gen 12175
mp 458 11435 12176
intro 12177
* 3322 69
= 12179 1
* 112 83
* 112 69
* 127 12182
= 12183 1
* 112 9864
* 146 148
= 1 12186
spec 11802 70 11803
refl 408
law 12189
subst 12187 408 12185 12188 12190
= 12183 1973
= 12182 1
* 17 148
= 1 12194
= 12194 1
= 12194 70
refl 9864
law 12198
subst 12197 70 5147 10999 12199
subst 12196 11378 11241 11399 12200
subst 12195 9864 11241 12201 12199
* 17 64
= 11772 1
* 1 69
= 11781 59
refl 12205
law 12207
subst 12206 69 9573 11146 12208
* 5147 5
spec 10991 5 10992
* 70 5
= 11793 5147
refl 12212
law 12214
subst 12213 70 5147 10999 12215
= 1 11793
spec 10974 5 11004
subst 12217 12212 12203 12218 12215
subst 12204 12212 12210 12216 12219
subst 12204 12210 12205 12211 12220
subst 12204 12205 11241 12209 12221
= 12182 311
refl 83
law 12224
subst 12223 59 64 10967 12225
subst 12193 12203 11241 12222 12226
subst 12193 11241 9864 12202 12227
refl 12181
law 12229
subst 12192 83 9864 12228 12230
subst 12184 12185 408 12191 12231
spec 10256 59 10257
subst 12180 12181 408 12232 12233
gen 12234
gen 12235
gen 12236
gen 12237
mp 413 12178 12238
intro 12239
spec 395 1 1298
mp 302 12241 1298
* 168 1
* 17 10873
s 12244
= 12243 12245
imp 12246 89
all 12247
imp 12248 89
s 59
* 6 12250
= 12251 399
spec 12247 12250 1298
s 64
* 193 12254
* 1 1
* 1 12256
s 12257
= 12255 12258
subst 2694 5 193 1298 2702
* 6 5
s 12261
* 5812 12262
= 12263 1
+ 12256 12257
+ 12256 12265
+ 12256 12266
+ 1 12267
+ 1 12268
+ 1 12269
+ 51 12270
+ 51 12271
* 193 193
* 193 12273
s 12274
* 6 6
* 6 12276
s 12277
= 1 12278
= 12278 1
+ 12271 51
+ 397 398
+ 397 12282
+ 397 12283
+ 5 12284
+ 5 12285
+ 5 12286
+ 51 12287
+ 12288 51
= 12289 1
+ 12270 51
+ 51 12291
+ 12287 51
+ 51 12293
= 12294 289
= 12293 1
+ 51 12269
+ 1 12297
spec 10378 12269 10380
+ 12269 51
+ 1 12300
+ 12286 51
+ 5 12302
= 12303 8
= 12302 1
+ 51 12268
+ 1 12306
spec 10378 12268 10380
+ 12268 51
+ 1 12309
+ 12285 51
+ 5 12311
= 12312 8
= 12311 1
+ 51 12267
+ 1 12315
spec 10378 12267 10380
+ 12267 51
+ 1 12318
+ 12284 51
+ 5 12320
= 12321 8
= 12320 1
+ 51 12266
+ 12256 12324
+ 397 289
+ 397 1
+ 51 12327
= 12326 12328
+ 10873 8
+ 10873 1
+ 5 12331
= 12330 12332
all 12333
spec 34 12256 1298
spec 12334 51 12335
spec 12329 12266 12336
+ 12266 51
+ 12256 12338
+ 12283 51
+ 397 12340
= 12341 12327
= 12340 1
+ 51 12265
+ 12256 12344
spec 12329 12265 12336
+ 12265 51
+ 12256 12347
+ 12282 51
+ 397 12349
= 12350 12327
= 12349 1
+ 51 12257
+ 12256 12353
spec 12329 12257 12336
+ 12257 51
+ 12256 12356
+ 398 51
+ 397 12358
= 12359 12327
+ 398 1
+ 1 398
= 12361 12362
spec 15 12257 1298
spec 12363 51 12364
refl 12357
law 12366
subst 12360 12356 12353 12365 12367
+ 12282 1
+ 397 12361
= 12369 12370
+ 10873 5
+ 12372 1
= 12373 12330
all 12374
spec 23 12256 1298
spec 12375 12257 12376
spec 12371 51 12377
subst 12352 12357 12354 12368 12378
subst 12352 12354 12344 12355 12379
refl 12348
law 12381
subst 12351 12347 12344 12380 12382
+ 12283 1
+ 397 12369
= 12384 12385
spec 12375 12265 12376
spec 12386 51 12387
subst 12343 12348 12345 12383 12388
subst 12343 12345 12324 12346 12389
refl 12339
law 12391
subst 12342 12338 12324 12390 12392
+ 12284 1
+ 397 12384
= 12394 12395
spec 12375 12266 12376
spec 12396 51 12397
subst 12323 12339 12325 12393 12398
subst 12323 12325 12315 12337 12399
refl 12319
law 12401
subst 12322 12318 12315 12400 12402
+ 12285 1
+ 5 12394
= 12404 12405
spec 22 12267 8889
spec 12406 51 12407
subst 12314 12319 12316 12403 12408
subst 12314 12316 12306 12317 12409
refl 12310
law 12411
subst 12313 12309 12306 12410 12412
+ 12286 1
+ 5 12404
= 12414 12415
spec 22 12268 8889
spec 12416 51 12417
subst 12305 12310 12307 12413 12418
subst 12305 12307 12297 12308 12419
refl 12301
law 12421
subst 12304 12300 12297 12420 12422
+ 12287 1
+ 5 12414
= 12424 12425
spec 22 12269 8889
spec 12426 51 12427
subst 12296 12301 12298 12423 12428
subst 12296 12298 12271 12299 12429
refl 12292
law 12431
subst 12295 12291 12271 12430 12432
+ 12288 1
+ 51 12424
= 12434 12435
spec 10922 12270 10923
spec 12436 51 12437
subst 12290 12292 12272 12433 12438
s 12271
= 1 12289
+ 12271 0
s 12442
+ 12288 0
s 12444
= 12445 193
add0 12271
law 12447
refl 12443
law 12449
subst 12446 12442 12271 12448 12450
addS 12271 0
law 12452
subst 12290 12443 12440 12451 12453
refl 12281
law 12455
subst 12441 12281 12440 12454 12456
= 12278 193
= 12277 1
+ 1 12256
+ 1 12460
+ 51 12461
* 289 12462
+ 5 397
+ 5 12464
+ 51 12465
* 1858 12466
= 12467 1
+ 1 12266
+ 12462 12469
+ 5 12283
+ 12466 12471
= 12472 1
+ 12461 12469
+ 51 12474
+ 12465 12471
+ 51 12476
= 12477 289
= 12476 1
+ 12460 12469
+ 1 12480
+ 12464 12471
+ 5 12482
= 12483 8
= 12482 1
+ 12256 12469
+ 1 12486
+ 397 12471
+ 5 12488
= 12489 8
+ 397 8
+ 5 12327
= 12491 12492
spec 12334 1 12335
spec 12493 12266 12494
refl 12487
law 12496
subst 12490 12486 12268 12495 12497
+ 12464 1
= 12499 12492
spec 22 12256 8889
spec 12500 12469 12501
subst 12485 12487 12269 12498 12502
refl 12481
law 12504
subst 12484 12480 12269 12503 12505
+ 12465 1
+ 5 12499
= 12507 12508
spec 22 12460 8889
spec 12509 12469 12510
subst 12479 12481 12270 12506 12511
refl 12475
law 12513
subst 12478 12474 12270 12512 12514
+ 12466 1
+ 51 12507
= 12516 12517
spec 10922 12461 10923
spec 12518 12469 12519
subst 12473 12475 12271 12515 12520
* 51 12462
* 1 12462
+ 12522 12523
* 51 12466
* 5 12466
+ 12525 12526
= 12527 1
+ 12462 12523
+ 12466 12526
= 12530 12516
= 12526 1
* 1 12461
+ 52 12533
* 5 12465
+ 8940 12535
= 12536 1
+ 1 12533
+ 5 12535
= 12539 8
= 12535 1
* 1 12460
+ 12256 12542
* 5 12464
+ 397 12544
= 12545 12327
* 5 8
+ 397 59
= 12547 12548
spec 73 1 8993
spec 12549 12256 12550
refl 12543
law 12552
subst 12546 12542 12265 12551 12553
spec 12549 12460 12550
subst 12541 12543 12266 12554 12555
refl 12538
law 12557
subst 12540 12533 12266 12556 12558
+ 1 12535
= 12536 12560
refl 12534
law 12562
subst 12561 52 1 9001 12563
subst 12537 12538 12469 12559 12564
spec 9008 12461 9009
subst 12532 12534 12469 12565 12566
refl 12529
law 12568
subst 12531 12523 12469 12567 12569
+ 1 12526
= 12527 12571
= 12525 1
* 51 12461
+ 1952 12574
* 51 12465
+ 1952 12576
= 12577 1
+ 51 12574
+ 51 12576
= 12580 289
= 12576 1
* 51 12460
+ 55 12583
* 51 12464
+ 218 12585
= 12586 1
+ 1 12583
+ 5 12585
= 12589 8
= 12585 1
* 51 12256
+ 55 12592
* 51 397
+ 218 12594
= 12595 1
+ 1 12592
+ 5 12594
= 12598 8
spec 56 12256 1298
refl 12597
law 12601
subst 12599 12592 12256 12600 12602
+ 1 12594
= 12595 12604
refl 12593
law 12606
subst 12605 55 1 2204 12607
subst 12596 12597 12460 12603 12608
spec 10346 1 10347
spec 10345 12256 12610
subst 12591 12593 12460 12609 12611
refl 12588
law 12613
subst 12590 12583 12460 12612 12614
+ 1 12585
= 12586 12616
refl 12584
law 12618
subst 12617 55 1 2204 12619
subst 12587 12588 12461 12615 12620
spec 10345 12460 12610
subst 12582 12584 12461 12621 12622
refl 12579
law 12624
subst 12581 12574 12461 12623 12625
+ 1 12576
= 12577 12627
refl 12575
law 12629
subst 12628 1952 51 1967 12630
subst 12578 12579 12462 12626 12631
spec 11067 12461 11068
subst 12573 12575 12462 12632 12633
refl 12524
law 12635
subst 12572 12522 12462 12634 12636
subst 12528 12529 12470 12570 12637
spec 1979 1 1980
spec 1978 12462 12639
subst 12468 12524 12470 12638 12640
subst 12468 12470 12271 12521 12641
* 289 12273
* 1858 12276
= 12644 1976
= 12276 1
* 289 289
* 1858 1858
= 12648 1
+ 289 12460
spec 10921 12460 11504
* 1 289
+ 11065 12652
* 51 1858
* 5 1858
+ 12654 12655
= 12656 1
+ 289 12652
+ 1858 12655
= 12659 10920
= 12655 1
+ 52 12256
+ 8940 397
+ 1 397
= 12663 12664
refl 12662
law 12666
subst 12665 52 1 9001 12667
spec 9008 1 9009
subst 12661 12662 12460 12668 12669
refl 12658
law 12671
subst 12660 12652 12460 12670 12672
+ 1 12655
= 12656 12674
= 12654 1
+ 1952 218
= 12677 1
+ 51 55
+ 51 218
= 12680 289
refl 12679
law 12682
subst 12681 55 1 2204 12683
+ 1 218
= 12677 12685
refl 11066
law 12687
subst 12686 1952 51 1967 12688
subst 12678 12679 289 12684 12689
spec 11067 1 11068
subst 12676 11066 289 12690 12691
refl 12653
law 12693
subst 12675 11065 289 12692 12694
subst 12657 12658 12650 12673 12695
spec 1978 289 12639
subst 12649 12653 12650 12696 12697
subst 12649 12650 12462 12651 12698
* 289 193
* 1858 6
= 12701 1976
refl 12700
law 12703
subst 12702 193 289 11524 12704
* 1 6
= 12276 12706
refl 12273
law 12708
subst 12707 193 289 11524 12709
subst 12646 12700 12647 12705 12710
subst 12646 12647 12462 12699 12711
refl 12643
law 12713
subst 12645 12273 12462 12712 12714
* 1 12276
= 12277 12716
refl 12274
law 12718
subst 12717 193 289 11524 12719
subst 12459 12643 12463 12715 12720
subst 12459 12463 12271 12642 12721
refl 12275
law 12723
subst 12458 12274 12271 12722 12724
subst 12280 12440 12281 12457 12725
subst 12280 12281 12272 12439 12726
subst 12279 12275 12272 12727 12724
+ 51 289
+ 51 12460
* 12729 12730
+ 51 1858
+ 51 12464
* 12732 12733
= 12734 1
+ 1 12469
+ 51 12736
+ 12730 12737
+ 5 12471
+ 51 12739
+ 12733 12740
= 12741 1
+ 12460 12737
+ 51 12743
+ 12464 12740
+ 51 12745
= 12746 289
= 12745 1
+ 12256 12737
+ 1 12749
+ 397 12740
+ 5 12751
= 12752 8
= 12751 1
+ 12256 12736
+ 51 12755
+ 397 12739
+ 51 12757
= 12758 289
= 12757 1
spec 12493 12469 12494
subst 12760 12487 12269 12498 12761
refl 12756
law 12763
subst 12759 12755 12269 12762 12764
spec 12329 12736 12336
subst 12754 12756 12297 12765 12766
refl 12750
law 12768
subst 12753 12749 12297 12767 12769
spec 12500 12737 12501
subst 12748 12750 12298 12770 12771
subst 12748 12298 12271 12299 12772
refl 12744
law 12774
subst 12747 12743 12271 12773 12775
+ 12733 1
+ 51 12499
= 12777 12778
spec 10922 12460 10923
spec 12779 12737 12780
subst 12742 12744 12272 12776 12781
* 51 12730
* 289 12730
+ 12783 12784
* 51 12733
* 1858 12733
+ 12786 12787
= 12788 1
+ 12730 12784
+ 12733 12787
= 12791 12777
= 12787 1
+ 1 12265
+ 12730 12794
+ 5 12282
+ 12733 12796
= 12797 1
+ 12460 12794
+ 51 12799
+ 12464 12796
+ 51 12801
= 12802 289
= 12801 1
+ 12256 12794
+ 1 12805
+ 397 12796
+ 5 12807
= 12808 8
spec 12493 12265 12494
refl 12806
law 12811
subst 12809 12805 12469 12810 12812
spec 12500 12794 12501
subst 12804 12806 12736 12813 12814
refl 12800
law 12816
subst 12803 12799 12736 12815 12817
spec 12779 12794 12780
subst 12798 12800 12737 12818 12819
* 1 12730
+ 12783 12821
* 5 12733
+ 12786 12823
= 12824 1
+ 12730 12821
+ 12733 12823
= 12827 12777
= 12823 1
+ 52 12542
+ 8940 12544
= 12831 1
+ 1 12542
+ 5 12544
= 12834 8
refl 12833
law 12836
subst 12835 12542 12265 12551 12837
+ 1 12544
= 12831 12839
refl 12830
law 12841
subst 12840 52 1 9001 12842
subst 12832 12833 12794 12838 12843
spec 9008 12460 9009
subst 12829 12830 12794 12844 12845
refl 12826
law 12847
subst 12828 12821 12794 12846 12848
+ 1 12823
= 12824 12850
= 12786 1
+ 1952 12583
+ 1952 12585
= 12854 1
+ 51 12583
+ 51 12585
= 12857 289
refl 12856
law 12859
subst 12858 12583 12460 12612 12860
= 12854 12616
refl 12853
law 12863
subst 12862 1952 51 1967 12864
subst 12855 12856 12730 12861 12865
spec 11067 12460 11068
subst 12852 12853 12730 12866 12867
refl 12822
law 12869
subst 12851 12783 12730 12868 12870
subst 12825 12826 12795 12849 12871
spec 1978 12730 12639
subst 12793 12822 12795 12872 12873
subst 12793 12795 12737 12820 12874
refl 12790
law 12876
subst 12792 12784 12737 12875 12877
+ 1 12787
= 12788 12879
refl 12785
law 12881
subst 12880 12783 12730 12868 12882
subst 12789 12790 12738 12878 12883
* 12732 1
+ 55 1976
= 12885 12886
spec 1979 289 1980
spec 12887 12730 12888
subst 12735 12785 12738 12884 12889
subst 12735 12738 12272 12782 12890
* 193 1
s 12892
* 12729 12893
* 12732 12262
= 12895 12885
= 12262 1
+ 12460 51
+ 12464 51
= 12899 1
+ 51 12256
+ 1 12901
spec 10378 12256 10380
+ 12256 51
+ 1 12904
+ 397 51
+ 5 12906
= 12907 8
= 12327 12664
spec 15 12256 1298
spec 12909 51 12910
refl 12905
law 12912
subst 12908 12904 12901 12911 12913
spec 12500 51 12501
subst 12900 12905 12902 12914 12915
subst 12900 12902 12730 12903 12916
s 12460
= 1 12899
+ 12460 0
s 12920
+ 12464 0
s 12922
= 12923 193
add0 12460
law 12925
refl 12921
law 12927
subst 12924 12920 12460 12926 12928
addS 12460 0
law 12930
subst 12900 12921 12918 12929 12931
refl 12898
law 12933
subst 12919 12898 12918 12932 12934
= 12262 193
= 12261 1
* 289 1
* 1858 5
= 12939 1
+ 55 12256
+ 218 397
= 12942 12664
refl 12941
law 12944
subst 12943 55 1 2204 12945
spec 1978 1 12639
subst 12940 12941 12460 12946 12947
= 12261 64
refl 12892
law 12950
subst 12949 193 289 11524 12951
subst 12937 12938 12460 12948 12952
refl 12893
law 12954
subst 12936 12892 12460 12953 12955
subst 12897 12918 12898 12935 12956
subst 12897 12898 12730 12917 12957
refl 12894
law 12959
subst 12896 12893 12730 12958 12960
* 1 12262
= 12263 12962
s 193
= 5812 1
+ 289 51
+ 1858 51
= 12967 1
+ 51 11508
+ 51 11480
= 12970 289
refl 12969
law 12972
subst 12971 11508 289 11510 12973
spec 10921 51 11504
subst 12968 12969 12729 12974 12975
s 289
= 1 12967
+ 289 0
s 12979
+ 1858 0
s 12981
= 12982 193
add0 289
law 12984
refl 12980
law 12986
subst 12983 12979 289 12985 12987
addS 289 0
law 12989
subst 12968 12980 12977 12988 12990
refl 12966
law 12992
subst 12978 12966 12977 12991 12993
= 5812 193
refl 12964
law 12996
subst 12995 193 289 11524 12997
subst 12965 12977 12966 12994 12998
subst 12965 12966 12729 12976 12999
* 12964 12893
refl 13001
law 13002
subst 12963 12964 12729 13000 13003
subst 12264 12894 12731 12961 13004
subst 12264 12731 12272 12891 13005
subst 12264 12272 12275 12728 13006
subst 12259 193 5 12260 13007
mp 12252 12253 13008
intro 13009
mp 12249 1298 13010
intro 13011
gen 13012
mp 196 12242 13013
intro 13014
dne 13015
intro 13016
gen 13017
mp 405 12240 13018
intro 13019
spec 198 1 1298
mp 302 2529 1298
mp 1580 13022 1854
intro 13023
mp 192 13021 13024
intro 13025
gen 13026
mp 396 13020 13027
intro 13028
imp 383 89
all 13030
= 7529 17
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 673 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
* 193 5
spec 373 13042 1298
spec 13041 17 13043
imp 681 89
all 13045
imp 13046 89
spec 13045 1 1298
imp 7536 681
* 438 1
+ 13050 5
= 13051 569
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 5281 13056
imp 13057 89
imp 13058 5290
all 13059
= 376 576
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 242 13065
imp 13066 89
= 576 244
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 242 13072
imp 13073 89
imp 13067 13074
all 13075
all 13076
spec 387 112 1298
spec 13077 17 13078
spec 13060 5 13079
spec 13049 1 13080
mp 383 13081 1298
mp 251 13048 13082
intro 13083
mp 13047 1298 13084
intro 13085
gen 13086
mp 13031 13044 13087
intro 13088
dne 13089
gen 13090
gen 13091
gen 13092
mp 394 13029 13093
intro 13094
mp 382 1298 7675
intro 13096
dne 13097
mp 242 1298 13098
mp 380 1298 1298
intro 13100
intro 13101
mp 382 1298 13102
intro 13103
dne 13104
spec 521 1 1298
= 252 1
= 1 7688
subst 13108 376 127 1298 7699
subst 13107 376 244 7700 13109
mp 245 13106 13110
intro 13111
mp 523 1298 13112
intro 13113
gen 13114
mp 379 13105 13115
intro 13116
dne 13117
mp 248 13099 13118
intro 13119
intro 13120
gen 13121
gen 13122
gen 13123
gen 13124
mp 388 13095 13125
intro 13126
= 362 168
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
imp 360 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 372 13137
all 13138
= 7 168
imp 13140 89
all 13141
imp 13142 89
+ 12243 5
= 13144 0
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 13143 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
ind 372
+ 58 0
= 13156 0
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 293 13161
imp 13162 89
spec 13152 0 1298
mp 293 1298 11450
* 193 0
+ 13166 0
= 13167 0
spec 13158 0 1298
* 6 0
+ 13170 0
= 13171 1
mul0 193
law 13173
add0 13166
law 13175
subst 13172 13166 0 13174 13176
mp 13168 13169 13177
intro 13178
mp 13160 13165 13179
intro 13180
mp 13163 13164 13181
intro 13182
mp 13154 13155 13183
+ 628 5
= 13185 356
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 10541 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
mp 366 1298 1298
intro 13196
intro 13197
mp 368 1298 13198
intro 13199
dne 13200
+ 7736 5
= 13202 618
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 10632 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
= 6 356
imp 13213 89
= 5504 618
imp 13215 89
all 13216
imp 13217 89
+ 628 168
= 13219 356
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13218 13224
imp 13225 89
spec 13210 6 1298
imp 11479 89
= 5509 5
imp 13229 89
all 13230
imp 13231 89
imp 13228 13232
imp 4577 13233
spec 210 6 1298
spec 13234 356 13235
mp 6854 13236 1298
mp 13214 13237 1298
mp 13218 1298 13238
+ 361 6
= 13240 168
spec 13221 1 1298
+ 625 168
= 13243 1
s 362
s 7721
= 13246 193
refl 13245
law 13248
subst 13247 362 17 1298 13249
addS 361 5
law 13251
subst 13244 13245 168 13250 13252
mp 13241 13242 13253
intro 13254
mp 13223 13239 13255
intro 13256
mp 13226 13227 13257
intro 13258
mp 13212 1298 13259
intro 13260
+ 628 0
= 13262 356
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 8471 13267
imp 13268 89
spec 13210 0 1298
spec 293 112 1298
mp 8471 1298 13271
* 356 193
+ 13273 0
= 13274 168
spec 13264 193 1298
+ 8163 0
= 13277 1
+ 361 356
= 8004 1
+ 64 1
+ 64 168
= 13281 13282
= 1 618
= 1 168
refl 6
law 13286
subst 13285 6 356 1298 13287
refl 356
law 13289
subst 13284 356 6 13288 13290
+ 58 6
refl 13292
law 13293
subst 13283 6 356 13291 13294
subst 13280 13240 168 13253 13295
mulS 356 1
law 13297
add0 13273
law 13299
subst 13278 13273 13279 13298 13300
subst 13278 13279 168 13296 13301
mp 13275 13276 13302
intro 13303
mp 13266 13272 13304
intro 13305
mp 13269 13270 13306
intro 13307
mp 13212 1298 13308
intro 13309
mp 13214 13261 13310
intro 13311
dne 13312
mp 13212 1298 13313
intro 13314
gen 13315
mp 365 13201 13316
intro 13317
dne 13318
intro 13319
mp 368 1298 7894
intro 13321
dne 13322
mp 360 13320 13323
mp 13195 1298 13324
intro 13325
gen 13326
mp 371 1298 13327
intro 13328
dne 13329
intro 13330
gen 13331
mp 13139 13184 13332
gen 13333
mp 374 13127 13334
intro 13335
= 8 356
imp 13337 89
all 13338
imp 13339 89
imp 13340 341
imp 302 13341
all 13342
imp 13343 345
imp 13344 89
imp 13345 89
imp 302 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 353 13351
all 13352
= 8 0
imp 13354 89
all 13355
imp 13356 89
imp 13357 341
imp 302 13358
all 13359
imp 13360 200
imp 13361 89
imp 13362 89
imp 302 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
ind 353
= 59 168
imp 13370 89
all 13371
imp 13372 89
imp 13357 13373
imp 302 13374
all 13375
imp 102 89
imp 13376 13377
imp 13378 89
imp 13379 89
imp 293 13380
imp 13381 89
spec 13366 193 1298
= 289 0
imp 13384 89
all 13385
imp 13386 89
spec 181 0 1298
spec 1732 1 1733
spec 1731 0 13389
mp 302 13390 1298
mp 13357 13391 1298
mp 13387 13388 13392
intro 13393
dne 13394
intro 13395
intro 13396
gen 13397
mp 13376 1298 13398
mp 102 13399 7511
intro 13400
mp 13379 13165 13401
intro 13402
mp 13382 13383 13403
intro 13404
mp 13368 13369 13405
= 8 618
imp 13407 89
all 13408
imp 13409 89
imp 13410 341
imp 302 13411
all 13412
imp 692 89
imp 13413 13414
imp 13415 89
imp 13416 89
imp 302 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
* 5 168
= 289 13423
imp 13424 89
all 13425
imp 13426 89
* 17 356
= 59 13428
imp 13429 89
all 13430
imp 13431 89
imp 13340 13432
imp 302 13433
all 13434
= 113 13423
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 13435 13440
imp 13441 89
imp 13442 89
imp 13427 13443
imp 13444 89
spec 13420 12706 1298
= 289 168
imp 13447 89
all 13448
imp 13449 89
spec 308 6 2704
mp 302 13451 1298
spec 293 5 1298
mp 13450 13452 13453
mp 13427 1298 13454
imp 13285 89
= 70 112
imp 13457 89
all 13458
imp 13459 89
= 70 148
imp 13461 89
all 13462
imp 13463 89
imp 13460 13464
spec 322 1 1298
spec 321 5 13466
spec 13465 168 13467
imp 421 473
imp 302 13469
spec 13470 1 1298
mp 302 13471 1298
spec 324 17 10755
spec 209 168 8260
mp 13340 13474 1298
mp 13456 13475 1298
mp 360 13473 13476
mp 337 13472 13477
mp 341 13468 13478
mp 13432 1298 13479
intro 13480
= 64 13423
spec 13430 5 1298
= 5147 13428
subst 1851 1 168 1298 1853
* 1 356
= 361 13486
spec 66 168 1298
spec 13487 5 13488
subst 13484 168 1 13485 13489
mp 13482 13483 13490
intro 13491
mp 13432 1298 13492
intro 13493
mp 13456 13481 13494
intro 13495
dne 13496
intro 13497
intro 13498
gen 13499
mp 13435 1298 13500
= 8 13423
imp 13502 89
all 13503
imp 13504 89
spec 5008 1 5009
spec 1627 12706 13506
mp 121 13507 1298
spec 332 1 1298
spec 331 6 13509
mp 13450 13510 13453
mp 13505 13508 13511
mp 13439 13501 13512
intro 13513
mp 13442 13455 13514
intro 13515
mp 13445 13446 13516
intro 13517
intro 13518
mp 121 1298 1298
intro 13520
intro 13521
mp 346 1298 13522
intro 13523
dne 13524
mp 121 13519 13525
intro 13526
mp 344 1298 1298
intro 13528
intro 13529
mp 346 1298 13530
intro 13531
dne 13532
mp 344 13527 13533
intro 13534
mp 347 1298 1298
intro 13536
intro 13537
mp 349 1298 13538
intro 13539
dne 13540
mp 347 13535 13541
intro 13542
mp 349 1298 6816
intro 13544
dne 13545
mp 302 13543 13546
intro 13547
mp 350 13548 1298
mp 13422 1298 13549
intro 13550
gen 13551
mp 352 1298 13552
intro 13553
dne 13554
intro 13555
gen 13556
mp 13353 13406 13557
gen 13558
mp 355 13336 13559
intro 13560
+ 8943 1
= 13562 69
imp 13563 89
all 13564
imp 13565 89
= 25 8943
imp 13567 89
all 13568
imp 13569 89
= 113 1953
imp 13571 89
all 13572
imp 13573 89
+ 1953 1
= 13575 5
imp 13576 89
all 13577
imp 13578 89
imp 13579 121
imp 13574 13580
spec 1628 8940 1629
spec 13581 59 13582
= 5 8940
spec 1634 8940 1635
= 1 8943
refl 8940
law 13587
subst 13586 8940 5 3415 13588
mp 13584 13585 13589
mp 13570 13583 13590
= 13575 148
imp 13592 89
all 13593
imp 13594 89
imp 302 13595
imp 10563 13596
= 147 2855
imp 13598 89
all 13599
imp 13600 89
imp 108 13601
imp 8463 13602
all 13603
= 2250 112
imp 13605 89
all 13606
imp 13607 89
* 252 17
+ 13609 1
= 13610 148
imp 13611 89
all 13612
imp 13613 89
imp 108 13614
imp 13608 13615
all 13616
all 13617
spec 157 5 1298
spec 13618 5 13619
spec 13604 51 13620
spec 13597 1 13621
mp 1673 13622 1834
mp 302 13623 1298
mp 13566 13591 13624
intro 13625
gen 13626
gen 13627
mp 333 13561 13628
intro 13629
+ 1342 1
= 13631 11480
imp 13632 89
all 13633
imp 13634 89
= 3765 18
imp 13636 89
all 13637
imp 13638 89
imp 13639 1625
all 13640
spec 166 5 1298
spec 13641 1 13642
spec 164 51 13643
= 169 11480
imp 13645 89
all 13646
imp 13647 89
= 13631 168
imp 13649 89
all 13650
imp 13651 89
+ 1307 1
= 13653 356
imp 13654 89
all 13655
imp 13656 89
= 13653 5
imp 13658 89
all 13659
imp 13660 89
imp 4577 13661
imp 13657 13662
= 1748 17
imp 13664 89
all 13665
imp 13666 89
= 1748 5
imp 13668 89
all 13669
imp 13670 89
imp 108 13671
imp 13667 13672
all 13673
spec 125 11480 1298
spec 13674 6 13675
spec 13663 11508 13676
= 11480 6
imp 11483 13661
spec 110 11480 1298
spec 13679 6 13680
subst 13285 6 1858 11497 13287
subst 11483 1858 6 13682 11481
mp 13678 13681 13683
mp 13652 13677 13684
= 7 11480
imp 13686 89
all 13687
imp 13688 89
= 722 168
imp 13690 89
all 13691
imp 13692 89
imp 186 4577
imp 13693 13694
spec 4590 193 4591
spec 13695 11508 13696
mp 173 13697 1298
= 193 11508
imp 11507 186
spec 110 193 1298
spec 13700 11508 13701
subst 11511 11508 289 11510 11522
subst 11507 289 11508 13703 11524
mp 13699 13702 13704
mp 13689 13698 13705
mp 13648 13685 13706
mp 13635 13644 13707
intro 13708
gen 13709
gen 13710
mp 326 13630 13711
intro 13712
= 1973 406
imp 13714 89
all 13715
imp 13716 89
* 112 64
= 13718 69
spec 13715 64 1298
* 127 9573
= 13721 1
* 311 5
* 2855 17
= 13724 5147
refl 13723
law 13726
subst 13725 311 17 1298 13727
= 1 13724
spec 3632 5 3639
subst 13729 13723 13718 13730 13727
subst 13722 13723 69 13728 13731
mp 13719 13720 13732
intro 13733
mp 13717 1298 13734
intro 13735
gen 13736
mp 314 1298 13737
intro 13738
dne 13739
intro 13740
gen 13741
gen 13742
gen 13743
mp 323 13713 13744
intro 13745
+ 1952 1
= 13747 69
imp 13748 89
all 13749
imp 13750 89
= 289 1952
imp 13752 89
all 13753
imp 13754 89
= 13747 5
imp 13756 89
all 13757
imp 13758 89
imp 13759 302
imp 13755 13760
spec 1732 1952 1733
spec 13761 59 13762
= 51 1952
spec 1738 1952 1739
= 1 1952
refl 1952
law 13767
subst 13766 1952 51 1967 13768
mp 13764 13765 13769
mp 13755 13763 13770
= 13747 148
imp 13772 89
all 13773
imp 13774 89
imp 302 13775
imp 550 13776
= 1601 2855
imp 13778 89
all 13779
imp 13780 89
imp 108 13781
imp 417 13782
all 13783
spec 1709 5 1710
spec 13784 51 13785
spec 13777 1 13786
mp 298 13787 1298
mp 302 13788 1298
mp 13751 13771 13789
intro 13790
intro 13791
gen 13792
gen 13793
mp 310 13746 13794
intro 13795
imp 97 293
spec 175 0 1298
spec 13797 1 13798
mp 97 13799 5020
gen 13800
mp 294 13796 13801
intro 13802
= 51 225
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 223 13808
imp 13809 89
= 51 244
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 242 13815
imp 13816 89
s 3615
+ 13818 1
= 13819 258
imp 13820 89
all 13821
imp 13822 89
+ 263 3615
= 51 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13823 13829
imp 13830 89
imp 13817 13831
imp 236 13832
all 13833
all 13834
imp 13810 89
imp 13835 13836
imp 13837 89
imp 13838 89
imp 13810 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
spec 285 51 1298
s 1952
= 217 13846
imp 13847 89
all 13848
imp 13849 89
* 1 13846
+ 13851 51
= 51 13852
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 13850 13857
imp 13858 89
* 168 51
s 13860
= 7 13861
imp 13862 89
all 13863
imp 13864 89
* 1 13861
+ 13866 5
= 51 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 13865 13872
imp 13873 89
s 9549
+ 13875 1
* 256 51
s 13877
= 13876 13878
imp 13879 89
all 13880
imp 13881 89
* 1 13878
+ 13883 9549
= 51 13884
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 13882 13889
imp 13890 89
imp 13874 13891
imp 236 13892
all 13893
all 13894
imp 13859 89
imp 13895 13896
imp 13897 89
imp 13898 89
imp 13859 13899
imp 13900 89
spec 13842 51 1298
+ 216 0
= 13903 13846
spec 13848 0 1298
= 13903 1
+ 51 51
= 1 13846
= 13846 1
= 1 13907
= 13907 1
+ 51 0
s 13912
= 13913 193
refl 13913
law 13915
subst 13914 13912 51 1856 13916
addS 51 0
law 13918
subst 13911 13913 216 13917 13919
refl 13907
law 13921
subst 13910 13907 216 13920 13922
= 13846 193
refl 13846
law 13925
subst 13924 1952 51 1967 13926
subst 13909 216 13907 13923 13927
subst 13908 13846 13907 13928 13926
+ 13907 0
add0 13907
law 13931
= 13903 5097
refl 13903
law 13934
subst 13933 216 13907 13923 13935
subst 13906 13930 13907 13932 13936
subst 13906 13907 13846 13929 13937
mp 13904 13905 13938
intro 13939
mp 13850 1298 13940
* 0 13846
+ 13942 51
= 51 13943
spec 13854 0 1298
= 1 13943
= 13943 1
= 13943 11508
= 13942 1
* 0 13907
spec 49 13907 1298
= 13942 48
refl 13942
law 13953
subst 13952 13846 13907 13928 13954
subst 13949 13950 0 13951 13955
refl 13943
law 13957
subst 13948 13942 0 13956 13958
subst 13947 1714 51 1742 13959
subst 13946 13943 51 13960 13958
mp 13944 13945 13961
intro 13962
mp 13856 13941 13963
intro 13964
mp 13859 1298 13965
mp 13895 1298 6910
mp 13859 13967 13965
intro 13968
mp 13898 13966 13969
intro 13970
mp 13901 13902 13971
intro 13972
mp 13844 13845 13973
intro 13974
gen 13975
mp 288 13803 13976
intro 13977
spec 4590 1 4591
spec 10518 5 13979
spec 5793 1 5794
mp 108 13981 1298
mp 187 13982 1298
mp 186 13980 13983
mp 204 13984 1298
mp 6891 6892 13985
intro 13986
dne 13987
intro 13988
intro 13989
gen 13990
gen 13991
mp 215 13978 13992
intro 13993
mp 192 13021 1298
= 619 112
imp 13996 89
all 13997
imp 13998 89
spec 13997 1 1298
+ 618 5
= 14001 1
= 1 133
refl 135
law 14004
subst 14003 135 17 1298 14005
subst 4269 17 135 14006 4277
= 14001 128
+ 51 3715
+ 112 193
+ 127 6
= 1 14011
= 14011 1
+ 127 1858
= 14014 1
+ 51 3764
= 14016 289
spec 1986 1 1987
refl 3745
law 14019
subst 14017 113 3715 14018 14020
+ 127 289
+ 51 128
= 14022 14023
spec 9337 51 9338
spec 14024 1 14025
subst 14015 3745 14009 14021 14026
= 14011 128
refl 14010
law 14029
subst 14028 193 289 11524 14030
subst 14013 3744 14009 14027 14031
subst 14012 14010 14009 14032 14030
+ 1945 1
+ 1949 5
= 14035 1
+ 1949 1
= 14037 14023
spec 10922 112 10923
spec 14038 1 14039
subst 14036 3745 14009 14021 14040
= 14001 13
refl 722
law 14043
subst 14042 356 1945 9922 14044
subst 14002 14034 14009 14041 14045
subst 14002 14009 14010 14033 14046
subst 14008 193 5 12260 14047
subst 14002 135 17 14007 14048
mp 10513 14000 14049
intro 14050
mp 13999 1298 14051
intro 14052
gen 14053
mp 196 13995 14054
intro 14055
dne 14056
mp 10516 1298 14057
intro 14058
= 112 113
subst 14060 0 1 1854 3454
subst 4873 25 5 1298 14061
mp 37 1298 14062
intro 14063
dne 14064
mp 10516 1298 14065
intro 14066
mp 192 14059 14067
intro 14068
dne 14069
mp 10516 1298 14070
intro 14071
gen 14072
mp 107 1298 14073
intro 14074
dne 14075
intro 14076
intro 14077
gen 14078
gen 14079
mp 211 13994 14080
intro 14081
imp 186 89
= 8 168
imp 14084 89
all 14085
imp 14086 89
imp 14083 14087
all 14088
imp 206 14089
all 14090
imp 97 89
imp 14092 13357
all 14093
ind 206
mp 97 1298 5020
intro 14096
dne 14097
intro 14098
gen 14099
mp 14094 14095 14100
= 25 356
imp 14102 89
all 14103
imp 14104 89
spec 175 1 1298
spec 174 17 14106
imp 13414 421
spec 14108 1 1298
= 619 6
imp 14110 89
all 14111
imp 14112 89
imp 692 14113
spec 175 17 1298
spec 14114 1 14115
mp 121 14116 1298
subst 4587 193 5 12260 14117
mp 10516 1298 14118
intro 14119
mp 345 14109 14120
mp 337 14107 14121
subst 13410 193 5 12260 14122
mp 14105 1298 14123
intro 14124
gen 14125
mp 196 13995 14126
intro 14127
dne 14128
mp 14087 1298 14129
intro 14130
spec 97 6 1298
subst 13340 0 1 1854 14132
mp 14087 1298 14133
intro 14134
mp 192 14131 14135
intro 14136
dne 14137
intro 14138
gen 14139
intro 14140
gen 14141
mp 14091 14101 14142
mp 207 14082 14143
intro 14144
= 193 0
imp 14146 89
= 6 193
imp 14148 89
all 14149
imp 14150 89
imp 14147 14151
imp 198 14152
all 14153
imp 5100 89
= 0 193
imp 14156 89
all 14157
imp 14158 89
imp 14155 14159
ind 198
mp 5100 1298 1590
intro 14162
dne 14163
intro 14164
mp 14160 14161 14165
= 193 193
spec 14149 1 1298
refl 193
law 14169
mp 14167 14168 14170
intro 14171
intro 14172
intro 14173
gen 14174
mp 14154 14166 14175
mp 199 14145 14176
intro 14177
mp 186 13980 1298
spec 110 1 1298
spec 109 5 14180
subst 2694 5 1 1298 2702
mp 1851 14181 14182
mp 204 14179 14183
mp 6891 6892 14184
intro 14185
intro 14186
gen 14187
gen 14188
mp 190 14178 14189
intro 14190
nz 1
law 14192
+ 5 193
= 14194 5106
+ 1 6
= 14196 5097
= 6 0
imp 14197 14198
+ 1 168
= 14200 13
= 168 5
imp 14201 14202
all 14203
spec 46 193 1298
spec 14204 0 14205
spec 14199 5 14206
+ 17 6
= 14208 1
= 1 3447
refl 5106
law 14211
subst 14210 5106 5 11487 14212
subst 11464 5 5106 14213 1298
+ 17 1858
= 14215 1
+ 17 289
= 14217 11473
spec 9181 51 9182
spec 14218 1 14219
subst 14216 10377 11461 11471 14220
= 14208 25
refl 14194
law 14223
subst 14222 193 289 11524 14224
subst 14209 10376 11461 14221 14225
subst 14209 11461 7 11502 14226
subst 14209 7 5106 14214 14227
mp 14195 14207 14228
mp 14146 14193 14229
mp 89 1298 14230
intro 14231
gen 14232
mp 179 1298 14233
intro 14234
dne 14235
intro 14236
gen 14237
mp 182 14191 14238
intro 14239
spec 13691 1 1298
+ 356 5
= 14242 193
= 1 135
refl 25
law 14245
subst 14244 25 5 1298 14246
subst 2694 5 25 14247 2702
= 14242 1
+ 51 42
s 25
s 135
= 1 14252
= 14252 1
+ 42 51
+ 5 112
+ 14256 51
= 14257 1
+ 1 3688
spec 10378 17 10380
+ 1 1342
+ 5 1307
= 14262 8
refl 14261
law 14264
subst 14263 1342 3688 3718 14265
+ 14256 1
= 14267 9179
spec 22 17 8889
spec 14268 51 14269
subst 14258 14261 14259 14266 14270
subst 14258 14259 14250 14260 14271
s 42
= 1 14257
+ 42 0
s 14275
+ 14256 0
s 14277
= 14278 193
add0 42
law 14280
refl 14276
law 14282
subst 14279 14275 42 14281 14283
addS 42 0
law 14285
subst 14258 14276 14273 14284 14286
refl 14255
law 14288
subst 14274 14255 14273 14287 14289
= 14252 193
spec 3716 1 3717
refl 14251
law 14293
subst 14291 25 42 14292 14294
subst 14254 14273 14255 14290 14295
subst 14254 14255 14250 14272 14296
subst 14253 14251 14250 14297 14294
+ 1945 5
= 14299 1
+ 51 135
= 14301 289
refl 11473
law 14303
subst 14302 25 42 14292 14304
= 14034 3745
spec 10922 17 10923
spec 14306 1 14307
subst 14300 11473 14250 14305 14308
= 14242 13
refl 169
law 14311
subst 14310 168 3688 3733 14312
subst 14249 11472 14250 14309 14313
subst 14249 14250 14251 14298 14314
subst 14243 25 5 14248 14315
mp 170 14241 14316
intro 14317
mp 13693 1298 14318
intro 14319
gen 14320
mp 107 1298 14321
intro 14322
dne 14323
intro 14324
gen 14325
gen 14326
mp 176 14240 14327
intro 14328
spec 130 1 1298
+ 113 5
= 14331 18
= 3765 113
= 3764 112
imp 14333 14334
= 6351 8
= 6350 5
imp 14336 14337
all 14338
spec 40 113 1298
spec 14339 17 14340
spec 14335 5 14341
+ 3764 17
= 14343 1
+ 1 14256
+ 133 5
= 1 14346
= 14346 1
+ 3683 5
= 14349 1
+ 5 3715
spec 32 112 9197
+ 17 3764
= 14353 25
refl 9179
law 14355
subst 14354 113 3715 14018 14356
+ 3683 1
+ 17 128
= 14358 14359
spec 8846 112 8847
spec 14360 1 14361
subst 14350 9179 14351 14357 14362
subst 14350 14351 14345 14352 14363
= 14346 13
spec 1986 5 1987
refl 159
law 14367
subst 14365 135 14256 14366 14368
subst 14348 14267 14345 14364 14369
subst 14347 159 14345 14370 14368
+ 3715 5
+ 5 127
+ 14373 17
= 14374 1
+ 1 135
+ 5 133
= 14377 8
refl 14376
law 14379
subst 14378 135 14256 14366 14380
+ 14373 1
= 14382 3748
spec 22 112 8889
spec 14383 5 14384
subst 14375 14376 14345 14381 14385
= 14343 42
refl 14331
law 14388
subst 14387 113 3715 14018 14389
subst 14344 14372 14345 14386 14390
subst 14344 14345 159 14371 14391
subst 14344 159 18 1298 14392
mp 14332 14342 14393
mp 114 14330 14394
intro 14395
mp 132 1298 14396
intro 14397
gen 14398
mp 162 1298 14399
intro 14400
dne 14401
intro 14402
gen 14403
gen 14404
gen 14405
mp 167 14329 14406
intro 14407
+ 1113 1
= 14409 146
imp 14410 89
all 14411
imp 14412 89
+ 3533 1
= 14414 1113
imp 14415 89
all 14416
imp 14417 89
+ 9549 1973
+ 1113 14419
= 14420 146
spec 14416 14419 1298
+ 5316 64
+ 3533 14423
= 14424 1033
= 1 8733
refl 532
law 14427
subst 14426 532 127 1298 14428
subst 7690 127 532 14429 7692
* 8733 5
+ 5316 14431
+ 3533 14432
* 8733 1
= 14433 14434
= 1 3764
refl 113
law 14437
subst 14436 113 17 1298 14438
subst 4269 17 113 14439 4277
= 14433 1
+ 9549 854
+ 2680 14442
+ 64 14443
* 532 113
* 8733 3764
= 1 14446
= 14446 1
+ 5 252
* 14449 3715
+ 17 569
* 14451 14373
= 14452 1
+ 64 9549
+ 2680 854
+ 14454 14455
+ 9573 5316
+ 912 5224
+ 14457 14458
= 14459 1
+ 9549 14455
+ 64 14461
+ 5316 14458
+ 9573 14463
= 14464 9590
+ 5316 8816
+ 912 10907
= 14466 14467
spec 11931 2680 11932
spec 14468 854 14469
refl 14462
law 14471
subst 14465 14461 14443 14470 14472
+ 14457 1
+ 9573 10907
= 14474 14475
spec 9700 9549 9701
spec 14476 14455 14477
subst 14460 14462 14444 14473 14478
* 5 3715
* 252 3715
+ 14480 14481
* 17 14373
* 569 14373
+ 14483 14484
= 14485 1
+ 14454 14481
+ 14457 14484
= 14488 14474
= 14484 1
+ 2758 1113
+ 9402 3533
= 14492 1
+ 2680 1113
+ 912 3533
= 14495 8816
spec 9409 112 9410
refl 14494
law 14498
subst 14496 1113 854 14497 14499
+ 1 3533
= 14492 14501
refl 14491
law 14503
subst 14502 2758 2680 9411 14504
subst 14493 14494 14455 14500 14505
* 569 8
+ 9402 9408
= 14507 14508
* 576 8
* 576 5
+ 14511 12075
= 14510 14512
all 14513
spec 74 252 1298
spec 14514 1 14515
spec 14509 112 14516
subst 14490 14491 14455 14506 14517
refl 14487
law 14519
subst 14489 14481 14455 14518 14520
+ 1 14484
= 14485 14522
= 14483 1
+ 59 9549
+ 69 5316
= 14526 11768
refl 14525
law 14528
subst 14527 59 64 10967 14529
spec 8957 1 8958
spec 72 112 14531
subst 14524 14525 14454 14530 14532
refl 14482
law 14534
subst 14523 14480 14454 14533 14535
subst 14486 14487 14456 14521 14536
* 14451 1
+ 70 9408
= 14538 14539
* 135 1
+ 311 59
= 14541 14542
all 14543
spec 80 5 1298
spec 14544 252 14545
spec 14540 3715 14546
subst 14453 14482 14456 14537 14547
subst 14453 14456 14444 14479 14548
* 14449 113
* 14451 3764
= 14551 14538
refl 14550
law 14553
subst 14552 113 3715 14018 14554
* 1 3764
= 14446 14556
spec 9048 5 9049
refl 14445
law 14559
subst 14557 532 14449 14558 14560
subst 14448 14550 14450 14555 14561
subst 14448 14450 14444 14549 14562
subst 14447 14445 14444 14563 14560
+ 2680 9549
+ 64 14565
+ 854 14566
+ 912 5316
+ 9573 14568
+ 5224 14569
= 14570 1
+ 854 14565
+ 64 14572
+ 5224 14568
+ 9573 14574
= 14575 9590
= 14574 1
+ 854 9549
+ 2680 14578
+ 5224 5316
+ 912 14580
= 14581 8816
+ 5224 1
+ 1 5224
= 14583 14584
spec 15 854 1298
spec 14585 9549 14586
refl 14579
law 14588
subst 14582 14578 14442 14587 14589
+ 5224 8816
+ 912 14583
= 14591 14592
+ 5251 8
+ 5251 1
+ 5 14595
= 14594 14596
all 14597
spec 34 854 1298
spec 14598 2680 14599
spec 14593 9549 14600
subst 14577 14579 14443 14590 14601
refl 14573
law 14603
subst 14576 14572 14443 14602 14604
+ 5224 9590
+ 9573 14583
= 14606 14607
spec 14598 64 14599
spec 14608 14565 14609
subst 14571 14573 14444 14605 14610
* 532 1
+ 9549 14612
+ 854 14613
+ 5224 14432
= 14615 14583
= 14432 1
+ 64 2680
+ 9549 14618
+ 9573 912
+ 5316 14620
= 14621 1
+ 9549 2680
+ 64 14623
+ 5316 912
+ 9573 14625
= 14626 9590
spec 11769 2680 11770
refl 14624
law 14629
subst 14627 14623 14565 14628 14630
+ 5316 9590
= 14632 14475
spec 11931 64 11932
spec 14633 2680 14634
subst 14622 14624 14566 14631 14635
= 14432 10907
= 14431 1
* 14449 1
* 14451 5
= 14640 1
+ 59 2758
+ 69 9402
= 14643 1
+ 64 2758
+ 9573 9402
= 14646 9590
refl 14645
law 14648
subst 14647 2758 2680 9411 14649
= 14643 9415
refl 14642
law 14652
subst 14651 59 64 10967 14653
subst 14644 14645 14618 14650 14654
spec 14540 1 14546
subst 14641 14642 14618 14655 14656
= 14431 64
refl 14612
law 14659
subst 14658 532 14449 14558 14660
subst 14638 14639 14618 14657 14661
refl 14613
law 14663
subst 14637 14612 14618 14662 14664
subst 14617 14619 14566 14636 14665
refl 14614
law 14667
subst 14616 14613 14566 14666 14668
+ 1 14432
= 14433 14670
+ 1113 14613
refl 14672
law 14673
subst 14671 1113 854 14497 14674
subst 14441 14614 14567 14669 14675
subst 14441 14567 14444 14611 14676
subst 14441 14444 14445 14564 14677
subst 14435 113 17 14440 14678
subst 14425 532 127 14430 14679
mp 14421 14422 14680
intro 14681
mp 14418 1298 14682
intro 14683
gen 14684
mp 116 1298 14685
intro 14686
dne 14687
mp 14413 1298 14688
intro 14689
gen 14690
mp 131 1298 14691
intro 14692
dne 14693
intro 14694
intro 14695
gen 14696
gen 14697
gen 14698
gen 14699
mp 158 14408 14700
intro 14701
+ 3680 1
= 14703 133
imp 14704 89
all 14705
imp 14706 89
+ 1116 1
= 14708 3680
imp 14709 89
all 14710
imp 14711 89
+ 3680 8
= 14713 133
spec 14710 8 1298
+ 1116 18
= 14716 3715
+ 8733 1
= 14716 14718
= 14716 1
+ 5 3740
+ 1 14721
+ 532 113
+ 8733 3764
= 1 14724
= 14724 1
+ 14449 3715
+ 14451 14373
= 14728 1
+ 1 3740
+ 5 14730
spec 32 3740 9197
+ 252 3715
+ 5 14733
+ 569 14373
+ 17 14735
= 14736 25
= 14735 1
+ 1 3680
+ 5 1116
= 14740 8
spec 9048 112 9049
refl 14739
law 14743
subst 14741 3680 3740 14742 14744
+ 576 8
+ 5 2391
= 14746 14747
all 14748
spec 34 252 1298
spec 14749 1 14750
spec 3707 112 14751
subst 14738 14739 14730 14745 14752
refl 14734
law 14754
subst 14737 14733 14730 14753 14755
+ 14451 1
+ 17 2316
= 14757 14758
spec 8846 252 8847
spec 14759 3715 14760
subst 14729 14734 14731 14756 14761
subst 14729 14731 14722 14732 14762
+ 14449 113
+ 14451 3764
= 14765 14757
refl 14764
law 14767
subst 14766 113 3715 14018 14768
+ 1 3764
= 14724 14770
refl 14723
law 14772
subst 14771 532 14449 14558 14773
subst 14726 14764 14727 14769 14774
subst 14726 14727 14722 14763 14775
subst 14725 14723 14722 14776 14773
+ 3740 13
+ 127 569
+ 14779 8898
= 14780 1
+ 1 14449
+ 112 14782
+ 5 14451
+ 127 14784
= 14785 1
+ 112 14449
+ 1 14787
+ 127 14451
+ 5 14789
= 14790 8
+ 127 25
= 14792 14359
spec 9337 5 9338
spec 14793 252 14794
refl 14788
law 14796
subst 14791 14787 14721 14795 14797
spec 3749 14449 9345
subst 14786 14788 14722 14798 14799
+ 252 13
+ 112 14801
+ 569 8898
+ 127 14803
= 14804 128
= 14803 1
+ 1 532
+ 5 8733
= 14808 8
refl 14807
law 14810
subst 14809 532 14449 14558 14811
spec 3707 5 14751
subst 14806 14807 14782 14812 14813
refl 14802
law 14815
subst 14805 14801 14782 14814 14816
+ 14779 1
+ 127 2316
= 14818 14819
+ 532 1
= 14821 9334
all 14822
spec 23 112 1298
spec 14823 252 14824
spec 14820 13 14825
subst 14781 14802 14783 14817 14826
subst 14781 14783 14722 14800 14827
+ 3740 8
+ 14779 18
= 14830 14818
refl 14829
law 14832
subst 14831 8 13 9139 14833
+ 1 18
= 14716 14835
refl 14713
law 14837
subst 14836 3680 3740 14742 14838
subst 14720 14829 14778 14834 14839
subst 14720 14778 14722 14828 14840
subst 14720 14722 14723 14777 14841
subst 14719 113 17 14440 14842
subst 14717 532 127 14430 14843
mp 14714 14715 14844
intro 14845
mp 14712 1298 14846
intro 14847
gen 14848
mp 116 1298 14849
intro 14850
dne 14851
mp 14707 1298 14852
intro 14853
gen 14854
mp 131 1298 14855
intro 14856
dne 14857
intro 14858
intro 14859
gen 14860
gen 14861
gen 14862
gen 14863
mp 145 14702 14864
intro 14865
= 3747 17
spec 13606 8 1298
+ 252 18
= 14869 1
= 14869 13
= 1 6350
subst 14872 3764 112 1298 6484
refl 112
law 14874
subst 10710 112 3764 14873 14875
+ 1 14373
+ 6350 5
= 1 14878
= 14878 1
+ 6652 5
= 14881 1
+ 5 1985
spec 32 127 9197
+ 17 532
= 14885 25
spec 3696 1 3697
refl 3748
law 14888
subst 14886 128 1985 14887 14889
+ 6652 1
+ 17 2250
= 14891 14892
spec 8846 127 8847
spec 14893 1 14894
subst 14882 3748 14883 14890 14895
subst 14882 14883 14877 14884 14896
= 14878 13
spec 3696 5 3697
refl 3765
law 14900
subst 14898 3764 14373 14899 14901
subst 14880 14382 14877 14897 14902
subst 14879 3765 14877 14903 14901
+ 127 13
+ 252 8898
= 14906 1
+ 5 6350
= 14908 8
refl 14770
law 14910
subst 14909 3764 14373 14899 14911
spec 3708 1 3709
spec 9336 5 14913
subst 14907 14770 14877 14912 14914
= 14869 2250
refl 3747
law 14917
subst 14916 8 13 9139 14918
subst 14870 14905 14877 14915 14919
subst 14870 14877 3765 14904 14920
subst 14871 3764 112 14876 14921
subst 14870 113 17 14440 14922
mp 14867 14868 14923
intro 14924
mp 13608 1298 14925
intro 14926
gen 14927
mp 116 1298 14928
intro 14929
dne 14930
mp 1625 1298 14931
intro 14932
gen 14933
mp 116 1298 14934
intro 14935
dne 14936
intro 14937
intro 14938
gen 14939
gen 14940
gen 14941
mp 126 14866 14942
intro 14943
spec 106 0 1298
= 3447 1
subst 14946 5 1 1298 11487
mp 5107 14945 14947
intro 14948
intro 14949
gen 14950
gen 14951
mp 111 14944 14952
intro 14953
= 11508 193
spec 100 51 1298
= 1 6
subst 14957 193 289 11524 14170
subst 11512 289 193 14958 11510
mp 14955 14956 14959
intro 14960
gen 14961
mp 103 14954 14962
intro 14963
spec 95 1 1298
spec 3 1 1298
mp 3 14965 14966
intro 14967
gen 14968
mp 98 14964 14969
intro 14970
= 5097 1
spec 90 0 1298
mp 14972 14973 5113
intro 14974
gen 14975
mp 93 14971 14976
intro 14977
* 69 193
* 5 193
* 17 14980
= 14979 14981
imp 84 14982
all 14983
* 59 0
* 1 0
* 5 14986
= 14985 14987
ind 84
* 69 0
= 14990 1
* 5 0
= 5036 70
= 1 14992
mul0 1
law 14995
refl 14986
law 14997
subst 14994 14986 0 14996 14998
refl 14992
law 15000
subst 14993 0 14986 14999 15001
= 1 5036
mul0 5
law 15004
subst 15003 14992 0 15005 15001
subst 1580 14992 14987 15002 15006
mul0 59
law 15008
subst 14991 0 14987 15007 15009
mp 14988 14989 15010
* 406 6
= 15012 1
+ 82 69
* 406 5
+ 15015 406
= 15016 1
+ 83 69
+ 12182 406
= 15019 1
+ 59 5
* 17 15021
+ 69 17
* 112 15023
= 15024 311
* 17 6
= 1 15026
mulS 5 1
law 15028
refl 14980
law 15030
subst 15027 14980 15021 15029 15031
refl 15022
law 15033
subst 15025 15021 14980 15032 15034
= 1 15024
+ 69 1
* 112 15037
+ 12182 311
= 15038 15039
spec 9765 59 9766
spec 15040 5 15041
subst 15036 15022 15018 15042 15034
subst 15020 15022 14981 15035 15043
= 15016 11270
refl 15014
law 15046
subst 15045 82 83 1298 15047
subst 15017 15018 14981 15044 15048
mulS 69 1
law 15050
subst 15013 15014 14981 15049 15051
intro 15052
gen 15053
mp 14984 15011 15054
gen 15055
gen 15056
mp 87 14978 15057
intro 15058
+ 112 17
* 15060 5
= 15061 1
* 1 18
* 5 15060
= 15064 1
+ 5147 64
+ 9549 9573
= 15067 1
+ 70 64
+ 148 9573
= 15070 4979
spec 66 1 1298
spec 65 5 15072
refl 15069
law 15074
subst 15071 64 59 15073 15075
+ 1 9573
= 15067 15077
spec 65 17 15072
refl 15066
law 15080
subst 15078 5147 70 15079 15081
subst 15068 15069 77 15076 15082
* 5 113
+ 9549 59
= 15084 15085
spec 73 17 8993
spec 15086 5 15087
subst 15065 15066 77 15083 15088
* 15060 1
* 1 15060
= 15090 15091
spec 66 18 1298
spec 15092 1 15093
subst 15062 15063 77 15089 15094
gen 15095
gen 15096
gen 15097
mp 81 15059 15098
intro 15099
* 17 14194
* 17 193
+ 69 15102
= 15101 15103
imp 72 15104
all 15105
* 5 5097
+ 59 14992
= 15107 15108
ind 72
* 17 5106
= 15111 1
= 69 1
+ 59 0
+ 69 0
= 15115 15037
refl 15114
law 15117
subst 15116 0 14992 15006 15118
= 1 15115
add0 59
law 15121
subst 15120 15114 59 15122 15118
subst 15113 15114 15108 15119 15123
= 15111 70
refl 15107
law 15126
subst 15125 5097 1 5113 15127
subst 15112 59 15108 15124 15128
mp 15109 15110 15129
* 112 14208
= 15131 1
* 17 9
s 18
* 112 15134
= 15135 1
+ 68 17
* 112 18
+ 15138 112
= 15139 1
+ 71 17
+ 406 148
+ 15142 112
= 15143 1
+ 70 17
+ 69 15145
+ 148 112
+ 406 15147
+ 406 1
= 15148 15149
* 112 6
= 1 15151
mulS 17 1
law 15153
refl 15102
law 15155
subst 15152 15102 15145 15154 15156
refl 15146
law 15158
subst 15150 15145 15102 15157 15159
+ 15142 1
+ 406 4979
= 15161 15162
+ 3322 5
+ 15164 1
+ 3322 8
= 15165 15166
all 15167
spec 23 69 1298
spec 15168 70 15169
spec 15163 17 15170
subst 15144 15146 15103 15160 15171
= 15139 3715
refl 15137
law 15174
subst 15173 68 71 1298 15175
subst 15140 15141 15103 15172 15176
mulS 17 8
law 15178
subst 15136 15137 15103 15177 15179
= 15131 311
addS 5 1
law 15182
refl 15101
law 15184
subst 15181 14194 9 15183 15185
subst 15132 15133 15103 15180 15186
intro 15187
gen 15188
mp 15106 15130 15189
gen 15190
gen 15191
mp 75 15100 15192
intro 15193
= 14980 13042
imp 65 15195
all 15196
= 14986 48
ind 65
= 14992 1
* 0 5
= 1 15201
spec 49 1 1298
refl 48
law 15204
subst 15202 48 0 15203 15205
subst 15200 0 48 15206 14996
mp 15198 15199 15207
= 15026 1
= 15023 1
+ 64 5
* 6 17
= 1 15212
spec 62 1 1298
spec 61 5 15214
refl 13042
law 15216
subst 15213 13042 15211 15215 15217
= 15023 42
refl 15021
law 15220
subst 15219 59 64 1298 15221
subst 15210 15211 13042 15218 15222
subst 15209 15021 13042 15223 15029
intro 15224
gen 15225
mp 15197 15208 15226
gen 15227
mp 67 15194 15228
intro 15229
* 6 193
+ 14980 193
= 15231 15232
imp 61 15233
all 15234
+ 14986 0
= 13166 15236
ind 61
= 13170 1
+ 14992 0
= 1 15240
add0 14986
law 15242
refl 15236
law 15244
subst 15241 15236 14986 15243 15245
subst 1580 14986 15236 15246 14999
subst 15239 0 15236 15247 13174
mp 15237 15238 15248
* 168 6
= 15250 1
+ 11733 168
= 15252 1
+ 60 6
+ 69 5
+ 15255 168
= 15256 1
+ 60 5
s 15258
+ 15255 17
s 15260
= 15261 1
+ 15021 1
s 15263
+ 15023 5
s 15265
= 15266 1
+ 15021 193
+ 15023 6
= 15269 14196
refl 15268
law 15271
subst 15270 15021 14980 15032 15272
= 1 15269
addS 15021 1
law 15275
subst 15274 15268 15264 15276 15272
subst 15267 15268 15232 15273 15277
= 15261 193
+ 15255 1
+ 15037 5
= 15280 15281
+ 502 1
+ 15149 5
= 15283 15284
all 15285
spec 29 59 1298
spec 15286 1 15287
spec 15282 5 15288
refl 15259
law 15290
subst 15279 15258 15263 15289 15291
subst 15262 15264 15232 15278 15292
addS 60 5
law 15294
subst 15257 15259 15232 15293 15295
= 15252 14200
subst 15297 58 60 1298 13294
subst 15253 15254 15232 15296 15298
mulS 6 1
law 15300
subst 15251 13292 15232 15299 15301
intro 15302
gen 15303
mp 15235 15249 15304
gen 15305
mp 63 15230 15306
intro 15307
* 51 193
= 15309 193
imp 56 15310
all 15311
* 51 0
= 15313 0
ind 56
mul0 51
law 15316
mp 15314 15315 15317
* 51 6
= 15319 1
+ 55 51
+ 218 51
= 15322 1
+ 55 0
s 15324
+ 218 0
s 15326
= 15327 1
s 55
= 219 193
refl 15329
law 15331
subst 15330 55 1 1298 15332
= 15327 193
add0 55
law 15335
refl 15325
law 15337
subst 15334 15324 55 15336 15338
subst 15328 15329 193 15333 15339
addS 55 0
law 15341
subst 15323 15325 193 15340 15342
mulS 51 1
law 15344
subst 15320 15321 193 15343 15345
intro 15346
gen 15347
mp 15312 15318 15348
mp 57 15308 15349
intro 15350
= 8940 1
+ 14986 1
+ 14992 5
= 15354 1
= 15354 13
refl 15353
law 15357
subst 15356 14986 0 14996 15358
subst 15355 2 1 14966 15359
mulS 1 0
law 15361
subst 15352 15353 1 15360 15362
gen 15363
mp 54 15351 15364
intro 15365
* 0 193
= 15367 0
imp 49 15368
all 15369
* 0 0
= 15371 0
ind 49
mul0 0
law 15374
mp 15372 15373 15375
* 0 6
= 15377 1
+ 48 0
+ 15201 0
= 15380 1
add0 48
law 15382
subst 15381 48 0 1298 15383
mulS 0 1
law 15385
subst 15378 15379 0 15384 15386
intro 15387
gen 15388
mp 15370 15376 15389
mp 50 15366 15390
intro 15391
= 113 25
imp 15393 4265
= 128 8
= 127 5
imp 15395 15396
all 15397
spec 40 17 1298
spec 15398 5 15399
spec 15394 1 15400
= 135 1
= 14256 1
spec 14 5 11509
subst 15403 13 8 15404 1298
subst 15402 42 8 15405 14292
mp 36 15401 15406
intro 15407
gen 15408
gen 15409
gen 15410
mp 47 15392 15411
intro 15412
+ 17 193
= 15414 14194
imp 15415 37
imp 38 15416
all 15417
= 5106 5097
imp 15419 104
ind 38
subst 14946 5097 1 5113 1298
subst 1633 5106 1 15422 14213
intro 15423
mp 15420 15421 15424
= 14251 9
inj 25 8
law 15427
+ 112 6
= 15429 1
subst 15430 14194 9 15183 1298
= 1 15429
addS 17 1
law 15433
refl 15414
law 15435
subst 15432 15414 14251 15434 15436
subst 14254 15414 9 15431 15437
mp 15426 15428 15438
mp 36 1298 15439
intro 15440
intro 15441
gen 15442
mp 15418 15425 15443
gen 15444
gen 15445
mp 41 15413 15446
intro 15447
+ 112 18
= 15449 1
+ 15060 5
= 15451 1
+ 8898 1
+ 17 112
+ 15454 1
= 15455 9617
spec 8846 17 8847
spec 15456 1 15457
= 15451 13
spec 3716 5 3717
refl 19
law 15461
subst 15459 18 8898 15460 15462
subst 15452 15453 31 15458 15463
= 1 15451
+ 15060 1
= 15466 9616
spec 3767 5 3768
spec 15467 1 15468
subst 15465 19 20 15469 15462
subst 15450 19 31 15464 15470
gen 15471
gen 15472
gen 15473
mp 35 15448 15474
intro 15475
+ 17 13
+ 135 17
= 1 15478
spec 3767 1 3768
spec 8845 5 15480
refl 26
law 15482
subst 15479 26 15477 15481 15483
= 15449 113
refl 20
law 15486
subst 15485 8 13 9139 15487
subst 15450 15477 26 15484 15488
subst 15452 20 26 15489 15469
gen 15490
gen 15491
gen 15492
mp 30 15476 15493
intro 15494
+ 18 193
+ 17 14194
= 15496 15497
imp 21 15498
all 15499
+ 8 0
+ 5 5097
= 15501 15502
ind 21
+ 18 0
= 15505 1
= 18 25
= 1 5106
refl 5097
law 15509
subst 15508 5097 1 5113 15510
refl 8
law 15512
subst 15507 1 5097 15511 15513
add0 8
law 15515
subst 15506 8 15502 15514 15516
mp 15503 15504 15517
+ 15060 6
= 15519 1
s 19
s 15451
= 15522 1
s 20
s 15449
= 15525 1
+ 17 9
+ 112 15134
= 15528 113
= 1 14208
subst 15530 14194 9 15183 14224
refl 15527
law 15532
subst 15529 9 14194 15531 15533
= 1 15528
addS 17 8
law 15536
subst 15535 15527 15524 15537 15533
subst 15526 15527 15497 15534 15538
= 15522 193
refl 15521
law 15541
subst 15540 19 20 1298 15542
subst 15523 15524 15497 15539 15543
addS 18 1
law 15545
subst 15520 15521 15497 15544 15546
intro 15547
gen 15548
mp 15500 15518 15549
gen 15550
gen 15551
mp 24 15495 15552
intro 15553
= 14194 11456
imp 14 15555
all 15556
= 5097 2
ind 14
+ 0 5
= 1 15560
refl 2
law 15562
subst 15561 2 1 14966 15563
subst 5107 1 2 15564 5113
mp 15558 15559 15565
= 15134 1
s 13
= 1 11459
spec 11 1 1298
spec 10 5 15570
subst 15569 11456 15568 15571 11526
= 15134 193
refl 9
law 15574
subst 15573 8 13 1298 15575
subst 15567 15568 11456 15572 15576
subst 14209 9 11456 15577 15183
intro 15578
gen 15579
mp 15557 15566 15580
gen 15581
mp 16 15554 15582
intro 15583
+ 6 193
s 14194
= 15585 15586
imp 10 15587
all 15588
+ 193 0
= 15590 11513
ind 10
+ 6 0
= 15593 1
subst 14148 1 5097 15511 14170
add0 193
law 15596
subst 15594 193 11513 15595 15597
mp 15591 15592 15598
+ 168 6
= 15600 1
s 7
s 11462
= 15603 1
s 9
s 15134
= 15606 193
refl 15605
law 15608
subst 15607 9 14194 15531 15609
= 15603 193
refl 15602
law 15612
subst 15611 7 9 1298 15613
subst 15604 15605 15586 15610 15614
addS 6 1
law 15616
subst 15601 15602 15586 15615 15617
intro 15618
gen 15619
mp 15589 15599 15620
gen 15621
mp 12 15584 15622
intro 15623
+ 0 193
= 15625 193
imp 3 15626
all 15627
+ 0 0
= 15629 0
ind 3
add0 0
law 15632
mp 15630 15631 15633
+ 0 6
= 15635 1
s 2
s 15560
= 15638 193
refl 15637
law 15640
subst 15639 2 1 1298 15641
addS 0 1
law 15643
subst 15636 15637 193 15642 15644
intro 15645
gen 15646
mp 15628 15634 15647
mp 4 15624 15648"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = ((n0 + (Nat.succ 0)) * n2)) → False)) → False) → (((Nat.succ 0) + n3) = ((n0 + (Nat.succ 0)) * n2))) → ((((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n2) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (n3 = 0))))) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = ((n0 + (Nat.succ 0)) * n2))) → (((Nat.succ 0) + n3) = ((n0 + (Nat.succ 0)) * n2))) ∧ ((∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n2) + n4) = (Nat.succ 0))) → (n3 = 0))) → (n3 = 0))))) → False)))) :=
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
