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
v n8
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
v n5
s 72
+ 73 3
v n6
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
+ 0 3
+ 72 0
* 105 32
= 104 106
imp 107 9
all 108
imp 109 9
+ 0 5
+ 39 0
* 112 13
= 111 113
imp 110 114
+ 106 3
= 116 0
imp 117 9
all 118
imp 119 9
= 5 0
imp 120 121
imp 122 9
imp 115 123
imp 124 9
s 32
+ 126 3
= 127 78
imp 128 9
all 129
imp 130 9
+ 83 32
= 13 132
imp 133 9
all 134
imp 135 9
imp 136 9
imp 131 137
imp 138 9
imp 139 9
imp 71 140
imp 141 9
imp 142 9
imp 22 143
imp 144 9
imp 145 9
all 146
imp 147 9
imp 148 9
all 149
imp 150 9
* 39 3
= 5 152
imp 151 153
imp 125 154
imp 103 155
all 156
all 157
all 158
all 159
all 160"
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
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
= 2 17
imp 191 76
all 192
imp 193 76
imp 194 81
= 25 0
imp 196 76
all 197
imp 198 76
imp 199 161
imp 200 76
imp 195 201
imp 202 76
= 1 5
imp 203 204
all 205
all 206
= 7 17
imp 208 76
all 209
imp 210 76
imp 170 211
all 212
all 213
s 114
+ 215 1
v n5
s 217
= 216 218
imp 219 76
all 220
imp 221 76
* 215 5
+ 223 99
= 224 217
* 215 1
+ 226 17
= 227 217
imp 228 174
imp 225 229
imp 222 230
all 231
all 232
all 233
all 234
all 235
all 236
s 99
= 147 238
imp 239 76
all 240
imp 241 76
* 238 1
+ 243 17
= 244 114
imp 245 76
all 246
imp 247 76
imp 248 76
imp 242 249
imp 250 76
= 7 238
imp 252 76
all 253
imp 254 76
+ 243 5
= 256 114
imp 257 76
all 258
imp 259 76
imp 260 76
imp 255 261
imp 262 76
imp 263 91
imp 251 264
all 265
all 266
all 267
all 268
* 146 99
s 270
= 7 271
imp 272 76
all 273
imp 274 76
* 1 271
+ 276 5
= 114 277
imp 278 76
all 279
imp 280 76
imp 281 76
imp 275 282
imp 283 76
* 271 1
+ 285 5
= 286 114
imp 287 76
all 288
imp 289 76
imp 290 76
imp 275 291
imp 292 76
imp 284 293
all 294
all 295
all 296
all 297
* 238 114
s 299
= 147 300
imp 301 76
all 302
imp 303 76
* 1 300
+ 305 17
= 217 306
imp 307 76
all 308
imp 309 76
imp 310 76
imp 304 311
imp 312 76
= 7 300
imp 314 76
all 315
imp 316 76
+ 305 5
= 217 318
imp 319 76
all 320
imp 321 76
imp 322 76
imp 317 323
imp 324 76
imp 325 91
imp 313 326
all 327
all 328
all 329
all 330
all 331
s 0
s 333
+ 334 1
* 333 5
s 336
= 335 337
imp 338 76
all 339
imp 340 76
* 1 337
+ 342 333
= 17 343
imp 344 76
all 345
imp 346 76
imp 347 76
imp 341 348
imp 349 76
= 147 0
imp 351 76
all 352
imp 353 76
v n6
* 5 355
s 356
+ 357 1
s 146
* 359 99
s 360
= 358 361
imp 362 76
all 363
imp 364 76
* 1 361
+ 366 356
= 114 367
imp 368 76
all 369
imp 370 76
imp 371 76
imp 365 372
imp 373 76
imp 284 374
imp 354 375
all 376
all 377
+ 238 1
= 379 337
imp 380 76
all 381
imp 382 76
+ 342 99
= 17 384
imp 385 76
all 386
imp 387 76
imp 388 76
imp 383 389
imp 390 76
imp 391 76
imp 378 392
imp 393 76
imp 394 76
imp 350 395
imp 396 76
imp 397 76
all 398
imp 399 76
imp 400 76
all 401
imp 402 76
= 1 333
imp 403 404
all 405
all 406
+ 333 1
= 408 6
imp 409 76
all 410
imp 411 76
all 412
= 256 17
imp 414 76
all 415
imp 416 76
imp 417 76
imp 255 418
imp 419 76
imp 420 76
all 421
imp 422 76
all 423
all 424
imp 293 284
all 426
all 427
all 428
all 429
imp 284 76
all 431
imp 432 76
all 433
all 434
all 435
s 355
= 147 437
imp 438 76
all 439
imp 440 76
v n7
* 5 442
s 443
+ 444 1
= 445 361
imp 446 76
all 447
imp 448 76
+ 366 443
= 114 450
imp 451 76
all 452
imp 453 76
imp 454 76
imp 449 455
imp 456 76
imp 284 457
imp 441 458
all 459
all 460
s 215
* 462 5
s 463
= 379 464
imp 465 76
all 466
imp 467 76
* 1 464
+ 469 99
= 17 470
imp 471 76
all 472
imp 473 76
imp 474 76
imp 468 475
imp 476 76
imp 477 76
imp 461 478
imp 479 76
imp 480 76
imp 350 481
imp 482 76
imp 483 76
all 484
imp 485 76
imp 486 76
all 487
imp 488 76
= 147 442
imp 490 76
all 491
imp 492 76
v n8
* 5 494
s 495
+ 496 1
= 497 361
imp 498 76
all 499
imp 500 76
+ 366 495
= 114 502
imp 503 76
all 504
imp 505 76
imp 506 76
imp 501 507
imp 508 76
imp 284 509
imp 493 510
all 511
all 512
* 218 5
s 514
= 379 515
imp 516 76
all 517
imp 518 76
* 1 515
+ 520 99
= 17 521
imp 522 76
all 523
imp 524 76
imp 525 76
imp 519 526
imp 527 76
imp 528 76
imp 513 529
imp 530 76
imp 531 76
imp 350 532
imp 533 76
imp 534 76
all 535
imp 536 76
imp 537 76
all 538
imp 539 76
* 1 99
= 5 541
imp 542 76
imp 540 543
imp 544 76
imp 545 76
all 546
imp 547 76
imp 489 548
all 549
all 550
all 551
= 216 515
imp 553 76
all 554
imp 555 76
+ 520 114
= 17 557
imp 558 76
all 559
imp 560 76
imp 561 76
imp 556 562
imp 563 76
imp 564 76
imp 513 565
imp 566 76
imp 567 76
imp 350 568
imp 569 76
imp 570 76
all 571
imp 572 76
imp 573 76
all 574
imp 575 76
imp 540 91
imp 576 577
all 578
all 579
all 580
all 581
= 17 1
+ 114 0
* 584 17
* 114 1
+ 217 0
* 587 99
= 588 1
* 217 99
* 217 1
= 590 591
= 147 494
imp 593 76
all 594
imp 595 76
* 5 334
s 597
+ 598 1
= 599 361
imp 600 76
all 601
imp 602 76
+ 366 597
= 114 604
imp 605 76
all 606
imp 607 76
imp 608 76
imp 603 609
imp 610 76
imp 284 611
imp 596 612
all 613
all 614
* 437 5
s 616
= 379 617
imp 618 76
all 619
imp 620 76
* 1 617
+ 622 99
= 17 623
imp 624 76
all 625
imp 626 76
imp 627 76
imp 621 628
imp 629 76
imp 630 76
imp 615 631
imp 632 76
imp 633 76
imp 350 634
imp 635 76
imp 636 76
all 637
imp 638 76
imp 639 76
all 640
imp 641 76
+ 218 1
= 643 617
imp 644 76
all 645
imp 646 76
+ 622 217
= 17 648
imp 649 76
all 650
imp 651 76
imp 652 76
imp 647 653
imp 654 76
imp 655 76
imp 615 656
imp 657 76
imp 658 76
imp 350 659
imp 660 76
imp 661 76
all 662
imp 663 76
imp 664 76
all 665
imp 666 76
v n9
= 147 668
imp 669 76
all 670
imp 671 76
imp 672 612
all 673
all 674
+ 437 1
s 442
* 677 5
s 678
= 676 679
imp 680 76
all 681
imp 682 76
* 1 679
+ 684 355
= 17 685
imp 686 76
all 687
imp 688 76
imp 689 76
imp 683 690
imp 691 76
imp 692 76
imp 675 693
imp 694 76
imp 695 76
imp 350 696
imp 697 76
imp 698 76
all 699
imp 700 76
imp 701 76
all 702
imp 703 76
= 379 679
imp 705 76
all 706
imp 707 76
+ 684 99
= 17 709
imp 710 76
all 711
imp 712 76
imp 713 76
imp 708 714
imp 715 76
imp 716 76
imp 675 717
imp 718 76
imp 719 76
imp 350 720
imp 721 76
imp 722 76
all 723
imp 724 76
imp 725 76
all 726
imp 727 76
= 99 1
imp 728 729
imp 704 730
v n10
= 147 732
imp 733 76
all 734
imp 735 76
imp 736 612
all 737
all 738
s 494
* 740 5
s 741
= 216 742
imp 743 76
all 744
imp 745 76
* 1 742
+ 747 114
= 17 748
imp 749 76
all 750
imp 751 76
imp 752 76
imp 746 753
imp 754 76
imp 755 76
imp 739 756
imp 757 76
imp 758 76
imp 350 759
imp 760 76
imp 761 76
all 762
imp 763 76
imp 764 76
all 765
imp 766 76
= 379 742
imp 768 76
all 769
imp 770 76
+ 747 99
= 17 772
imp 773 76
all 774
imp 775 76
imp 776 76
imp 771 777
imp 778 76
imp 779 76
imp 739 780
imp 781 76
imp 782 76
imp 350 783
imp 784 76
imp 785 76
all 786
imp 787 76
imp 788 76
all 789
imp 790 76
imp 791 91
imp 767 792
all 793
imp 493 612
all 795
all 796
imp 797 565
imp 798 76
imp 799 76
imp 350 800
imp 801 76
imp 802 76
all 803
imp 804 76
imp 805 76
all 806
imp 807 76
imp 797 529
imp 809 76
imp 810 76
imp 350 811
imp 812 76
imp 813 76
all 814
imp 815 76
imp 816 76
all 817
imp 818 76
imp 819 91
imp 808 820
all 821
all 822
hyp
spec 581 334 824
spec 823 99 825
spec 794 17 826
spec 731 1 827
mp 667 828 824
mp 642 829 824
refl 133
law 831
subst 592 17 1 830 832
* 17 114
= 1 590
* 1 217
= 591 836
spec 59 114 824
spec 837 17 838
subst 835 133 834 839 832
= 588 541
add0 114
law 842
refl 585
law 844
subst 841 584 114 843 845
subst 589 133 834 839 846
subst 589 834 133 840 847
subst 589 133 586 833 848
= 2 588
imp 850 76
all 851
imp 852 76
+ 0 5
= 854 585
imp 853 855
+ 588 1
= 857 0
imp 858 76
all 859
imp 860 76
= 5 0
imp 861 862
imp 863 76
imp 856 864
imp 865 76
+ 355 0
* 867 114
= 2 868
imp 869 76
all 870
imp 871 76
imp 872 850
+ 868 1
= 874 0
imp 875 76
all 876
imp 877 76
imp 878 161
imp 879 76
imp 873 880
imp 881 76
= 1 588
imp 882 883
spec 206 585 824
spec 884 5 885
mp 866 886 824
subst 583 585 586 849 887
intro 888
intro 889
intro 890
gen 891
gen 892
gen 893
gen 894
gen 895
intro 896
= 147 677
imp 898 76
all 899
imp 900 76
imp 901 510
all 902
all 903
s 218
* 905 5
s 906
= 216 907
imp 908 76
all 909
imp 910 76
* 1 907
+ 912 114
= 17 913
imp 914 76
all 915
imp 916 76
imp 917 76
imp 911 918
imp 919 76
imp 920 76
imp 904 921
imp 922 76
imp 923 76
imp 350 924
imp 925 76
imp 926 76
all 927
imp 928 76
imp 929 76
all 930
imp 931 76
= 379 907
imp 933 76
all 934
imp 935 76
+ 912 99
= 17 937
imp 938 76
all 939
imp 940 76
imp 941 76
imp 936 942
imp 943 76
imp 944 76
imp 904 945
imp 946 76
imp 947 76
imp 350 948
imp 949 76
imp 950 76
all 951
imp 952 76
imp 953 76
all 954
imp 955 76
imp 956 91
imp 932 957
all 958
all 959
imp 580 960
all 961
imp 354 458
all 963
all 964
= 216 337
imp 966 76
all 967
imp 968 76
+ 342 114
= 17 970
imp 971 76
all 972
imp 973 76
imp 974 76
imp 969 975
imp 976 76
imp 977 76
imp 965 978
imp 979 76
imp 980 76
imp 350 981
imp 982 76
imp 983 76
all 984
imp 985 76
imp 986 76
all 987
imp 988 76
imp 965 392
imp 990 76
imp 991 76
imp 350 992
imp 993 76
imp 994 76
all 995
imp 996 76
imp 997 76
all 998
imp 999 76
imp 1000 91
imp 989 1001
all 1002
all 1003
ind 580
imp 354 510
all 1006
all 1007
imp 1008 392
imp 1009 76
imp 1010 76
imp 350 1011
imp 1012 76
imp 1013 76
all 1014
imp 1015 76
imp 1016 76
all 1017
imp 1018 76
imp 1019 404
spec 406 17 824
spec 1020 1 1021
mp 1000 1022 824
refl 1
law 1024
subst 204 1 333 1023 1025
spec 1020 5 1021
mp 989 1027 824
subst 583 333 1 1026 1028
intro 1029
intro 1030
gen 1031
gen 1032
mp 1004 1005 1033
* 5 668
s 1035
+ 1036 1
= 1037 361
imp 1038 76
all 1039
imp 1040 76
+ 366 1035
= 114 1042
imp 1043 76
all 1044
imp 1045 76
imp 1046 76
imp 1041 1047
imp 1048 76
imp 284 1049
imp 596 1050
all 1051
all 1052
imp 1053 631
imp 1054 76
imp 1055 76
imp 350 1056
imp 1057 76
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
all 1062
imp 1063 76
* 1 114
= 17 1065
imp 1066 76
imp 1064 1067
imp 1068 76
imp 1069 76
all 1070
= 147 740
imp 1072 76
all 1073
imp 1074 76
imp 1075 1050
all 1076
all 1077
s 437
* 1079 5
s 1080
= 379 1081
imp 1082 76
all 1083
imp 1084 76
* 1 1081
+ 1086 99
= 17 1087
imp 1088 76
all 1089
imp 1090 76
imp 1091 76
imp 1085 1092
imp 1093 76
imp 1094 76
imp 1078 1095
imp 1096 76
imp 1097 76
imp 350 1098
imp 1099 76
imp 1100 76
all 1101
imp 1102 76
imp 1103 76
all 1104
imp 1105 76
* 5 732
s 1107
+ 1108 1
= 1109 361
imp 1110 76
all 1111
imp 1112 76
+ 366 1107
= 114 1114
imp 1115 76
all 1116
imp 1117 76
imp 1118 76
imp 1113 1119
imp 1120 76
imp 284 1121
imp 672 1122
all 1123
all 1124
imp 1125 717
imp 1126 76
imp 1127 76
imp 350 1128
imp 1129 76
imp 1130 76
all 1131
imp 1132 76
imp 1133 76
all 1134
imp 1135 76
= 5 836
imp 1137 76
imp 1136 1138
imp 1139 76
imp 1140 76
all 1141
imp 1142 76
imp 1106 1143
imp 441 1122
all 1145
all 1146
imp 1147 478
imp 1148 76
imp 1149 76
imp 350 1150
imp 1151 76
imp 1152 76
all 1153
imp 1154 76
imp 1155 76
all 1156
imp 1157 76
v n11
* 5 1159
s 1160
+ 1161 1
= 1162 361
imp 1163 76
all 1164
imp 1165 76
+ 366 1160
= 114 1167
imp 1168 76
all 1169
imp 1170 76
imp 1171 76
imp 1166 1172
imp 1173 76
imp 284 1174
imp 493 1175
all 1176
all 1177
imp 1178 529
imp 1179 76
imp 1180 76
imp 350 1181
imp 1182 76
imp 1183 76
all 1184
imp 1185 76
imp 1186 76
all 1187
imp 1188 76
* 1 355
= 5 1190
imp 1191 76
imp 1189 1192
imp 1193 76
imp 1194 76
all 1195
imp 1196 76
imp 1158 1197
all 1198
spec 551 99 824
spec 1199 17 1200
spec 1144 5 1201
mp 932 1202 824
= 17 836
imp 1204 76
imp 1136 1205
imp 1206 76
imp 1207 76
all 1208
= 216 1081
imp 1210 76
all 1211
imp 1212 76
+ 1086 114
= 17 1214
imp 1215 76
all 1216
imp 1217 76
imp 1218 76
imp 1213 1219
imp 1220 76
imp 1221 76
imp 1078 1222
imp 1223 76
imp 1224 76
imp 350 1225
imp 1226 76
imp 1227 76
all 1228
imp 1229 76
imp 1230 76
all 1231
imp 1232 76
s 668
= 147 1234
imp 1235 76
all 1236
imp 1237 76
imp 1238 1122
all 1239
all 1240
s 677
* 1242 5
s 1243
= 379 1244
imp 1245 76
all 1246
imp 1247 76
* 1 1244
+ 1249 99
= 17 1250
imp 1251 76
all 1252
imp 1253 76
imp 1254 76
imp 1248 1255
imp 1256 76
imp 1257 76
imp 1241 1258
imp 1259 76
imp 1260 76
imp 350 1261
imp 1262 76
imp 1263 76
all 1264
imp 1265 76
imp 1266 76
all 1267
imp 1268 76
imp 736 1175
all 1270
all 1271
imp 1272 780
imp 1273 76
imp 1274 76
imp 350 1275
imp 1276 76
imp 1277 76
all 1278
imp 1279 76
imp 1280 76
all 1281
imp 1282 76
imp 1283 1192
imp 1284 76
imp 1285 76
all 1286
imp 1287 76
imp 1269 1288
imp 441 1175
all 1290
all 1291
imp 1292 478
imp 1293 76
imp 1294 76
imp 350 1295
imp 1296 76
imp 1297 76
all 1298
imp 1299 76
imp 1300 76
all 1301
imp 1302 76
v n12
* 5 1304
s 1305
+ 1306 1
= 1307 361
imp 1308 76
all 1309
imp 1310 76
+ 366 1305
= 114 1312
imp 1313 76
all 1314
imp 1315 76
imp 1316 76
imp 1311 1317
imp 1318 76
imp 284 1319
imp 493 1320
all 1321
all 1322
imp 1323 529
imp 1324 76
imp 1325 76
imp 350 1326
imp 1327 76
imp 1328 76
all 1329
imp 1330 76
imp 1331 76
all 1332
imp 1333 76
* 1 442
= 5 1335
imp 1336 76
imp 1334 1337
imp 1338 76
imp 1339 76
all 1340
imp 1341 76
imp 1303 1342
all 1343
spec 551 114 824
spec 1344 99 1345
spec 1289 5 1346
mp 1233 1347 824
= 99 17
= 114 1
* 5 217
* 17 355
= 1352 1
= 1 99
mp 1204 824 824
intro 1355
intro 1356
mp 1206 824 1357
intro 1358
dne 1359
refl 17
law 1361
subst 1354 17 836 1360 1362
= 1352 1190
= 216 679
imp 1365 76
all 1366
imp 1367 76
+ 684 114
= 17 1369
imp 1370 76
all 1371
imp 1372 76
imp 1373 76
imp 1368 1374
imp 1375 76
imp 1376 76
imp 1125 1377
imp 1378 76
imp 1379 76
imp 350 1380
imp 1381 76
imp 1382 76
all 1383
imp 1384 76
imp 1385 76
all 1386
imp 1387 76
= 643 742
imp 1389 76
all 1390
imp 1391 76
+ 747 217
= 17 1393
imp 1394 76
all 1395
imp 1396 76
imp 1397 76
imp 1392 1398
imp 1399 76
imp 1400 76
imp 1272 1401
imp 1402 76
imp 1403 76
imp 350 1404
imp 1405 76
imp 1406 76
all 1407
imp 1408 76
imp 1409 76
all 1410
imp 1411 76
imp 1283 583
imp 1412 1413
= 147 1159
imp 1415 76
all 1416
imp 1417 76
imp 1418 1320
all 1419
all 1420
* 1234 5
s 1422
= 216 1423
imp 1424 76
all 1425
imp 1426 76
* 1 1423
+ 1428 114
= 17 1429
imp 1430 76
all 1431
imp 1432 76
imp 1433 76
imp 1427 1434
imp 1435 76
imp 1436 76
imp 1421 1437
imp 1438 76
imp 1439 76
imp 350 1440
imp 1441 76
imp 1442 76
all 1443
imp 1444 76
imp 1445 76
all 1446
imp 1447 76
= 379 1423
imp 1449 76
all 1450
imp 1451 76
+ 1428 99
= 17 1453
imp 1454 76
all 1455
imp 1456 76
imp 1457 76
imp 1452 1458
imp 1459 76
imp 1460 76
imp 1421 1461
imp 1462 76
imp 1463 76
imp 350 1464
imp 1465 76
imp 1466 76
all 1467
imp 1468 76
imp 1469 76
all 1470
imp 1471 76
imp 1472 91
imp 1448 1473
all 1474
spec 1475 5 824
spec 1414 1 1476
= 99 1351
imp 1478 76
imp 1388 1479
mp 1388 824 824
intro 1481
intro 1482
mp 1480 824 1483
intro 1484
dne 1485
mp 1388 1477 1486
mp 1136 824 824
intro 1488
intro 1489
mp 1206 824 1490
intro 1491
dne 1492
mp 1136 1487 1493
refl 1351
law 1495
subst 1364 5 1 1494 1496
subst 1353 836 17 1363 1497
mp 1478 824 824
intro 1499
intro 1500
mp 1480 824 1501
intro 1502
dne 1503
subst 1350 1351 17 1498 1504
mp 1349 824 1505
intro 1506
gen 1507
mp 1209 1348 1508
intro 1509
dne 1510
mp 37 824 1511
intro 1512
gen 1513
mp 1071 1203 1514
intro 1515
dne 1516
intro 1517
intro 1518
gen 1519
gen 1520
intro 1521
gen 1522
mp 962 1034 1523
gen 1524
mp 582 897 1525
intro 1526
imp 1071 76
= 99 836
imp 1529 76
imp 1136 1530
imp 1531 76
imp 1532 76
all 1533
imp 1534 76
* 218 17
s 1536
= 7 1537
imp 1538 76
all 1539
imp 1540 76
* 1 1537
+ 1542 5
= 99 1543
imp 1544 76
all 1545
imp 1546 76
imp 1547 76
imp 1541 1548
imp 1549 76
imp 1550 76
all 1551
= 217 277
imp 1553 76
all 1554
imp 1555 76
imp 1556 76
imp 275 1557
imp 1558 76
imp 1559 76
all 1560
imp 1561 76
all 1562
spec 435 5 824
spec 1563 1 1564
spec 433 99 1565
= 114 1190
imp 1567 76
imp 1283 1568
imp 1569 76
imp 1570 76
all 1571
imp 1572 76
spec 1571 1 824
= 114 343
imp 1575 76
all 1576
imp 1577 76
imp 1578 76
imp 341 1579
imp 1580 76
= 355 277
imp 1582 76
all 1583
imp 1584 76
imp 1585 76
imp 275 1586
imp 1587 76
= 355 1042
imp 1589 76
all 1590
imp 1591 76
imp 1592 76
imp 1041 1593
imp 1594 76
imp 1588 1595
imp 596 1596
all 1597
all 1598
= 147 617
imp 1600 76
all 1601
imp 1602 76
+ 622 17
= 114 1604
imp 1605 76
all 1606
imp 1607 76
imp 1608 76
imp 1603 1609
imp 1610 76
imp 1611 76
imp 1599 1612
imp 1613 76
imp 1614 76
imp 1581 1615
imp 1616 76
imp 1617 76
all 1618
imp 1619 76
spec 1134 17 824
* 333 17
s 1622
= 335 1623
imp 1624 76
all 1625
imp 1626 76
* 1 1623
+ 1628 333
= 99 1629
imp 1630 76
all 1631
imp 1632 76
imp 1633 76
imp 1627 1634
imp 1635 76
* 146 114
s 1637
= 7 1638
imp 1639 76
all 1640
imp 1641 76
* 1 1638
+ 1643 5
= 217 1644
imp 1645 76
all 1646
imp 1647 76
imp 1648 76
imp 1642 1649
imp 1650 76
* 359 114
s 1652
= 497 1653
imp 1654 76
all 1655
imp 1656 76
* 1 1653
+ 1658 495
= 217 1659
imp 1660 76
all 1661
imp 1662 76
imp 1663 76
imp 1657 1664
imp 1665 76
imp 1651 1666
imp 493 1667
all 1668
all 1669
imp 1670 1551
imp 1671 76
imp 1672 76
imp 1636 1673
imp 1674 76
spec 1618 5 824
mp 1636 824 824
= 379 740
imp 1678 76
all 1679
imp 1680 76
* 238 217
s 1682
= 7 1683
imp 1684 76
all 1685
imp 1686 76
* 1 1683
+ 1688 5
= 355 1689
imp 1690 76
all 1691
imp 1692 76
imp 1693 76
imp 1687 1694
imp 1695 76
s 238
* 1697 217
s 1698
= 1037 1699
imp 1700 76
all 1701
imp 1702 76
* 1 1699
+ 1704 1035
= 355 1705
imp 1706 76
all 1707
imp 1708 76
imp 1709 76
imp 1703 1710
imp 1711 76
imp 1696 1712
imp 1681 1713
* 146 355
s 1715
= 7 1716
imp 1717 76
all 1718
imp 1719 76
* 1 1716
+ 1721 5
= 442 1722
imp 1723 76
all 1724
imp 1725 76
imp 1726 76
imp 1720 1727
imp 1728 76
* 359 355
s 1730
= 1109 1731
imp 1732 76
all 1733
imp 1734 76
* 1 1731
+ 1736 1107
= 442 1737
imp 1738 76
all 1739
imp 1740 76
imp 1741 76
imp 1735 1742
imp 1743 76
imp 1729 1744
imp 1238 1745
all 1746
spec 1747 5 824
spec 1714 1 1748
+ 442 1
= 1750 677
imp 1751 76
all 1752
imp 1753 76
= 379 494
imp 1755 76
all 1756
imp 1757 76
+ 494 1
= 1759 5
imp 1760 76
all 1761
imp 1762 76
= 379 5
imp 1764 76
all 1765
imp 1766 76
imp 1763 1767
imp 1758 1768
= 216 17
imp 1770 76
all 1771
imp 1772 76
= 216 5
imp 1774 76
all 1775
imp 1776 76
imp 95 1777
imp 1773 1778
all 1779
spec 112 6 824
spec 1780 355 1781
spec 1769 437 1782
mp 493 1783 824
spec 89 355 824
mp 1754 1784 1785
mp 901 1749 1786
mp 1651 1787 824
intro 1788
intro 1789
gen 1790
gen 1791
mp 1670 824 1792
mp 1550 1793 824
intro 1794
mp 1672 1677 1795
intro 1796
mp 1675 1676 1797
intro 1798
mp 1620 1621 1799
intro 1800
mp 1136 824 1801
* 905 17
s 1803
= 358 1804
imp 1805 76
all 1806
imp 1807 76
* 1 1804
+ 1809 356
= 99 1810
imp 1811 76
all 1812
imp 1813 76
imp 1814 76
imp 1808 1815
imp 1816 76
= 216 1804
imp 1818 76
all 1819
imp 1820 76
+ 1809 114
= 99 1822
imp 1823 76
all 1824
imp 1825 76
imp 1826 76
imp 1821 1827
imp 1828 76
* 1079 99
s 1830
= 643 1831
imp 1832 76
all 1833
imp 1834 76
* 1 1831
+ 1836 217
= 114 1837
imp 1838 76
all 1839
imp 1840 76
imp 1841 76
imp 1835 1842
imp 1843 76
= 7 1831
imp 1845 76
all 1846
imp 1847 76
+ 1836 5
= 114 1849
imp 1850 76
all 1851
imp 1852 76
imp 1853 76
imp 1848 1854
imp 1855 76
imp 1856 1350
imp 1844 1857
* 1242 114
s 1859
= 147 1860
imp 1861 76
all 1862
imp 1863 76
* 1 1860
+ 1865 17
= 217 1866
imp 1867 76
all 1868
imp 1869 76
imp 1870 76
imp 1864 1871
imp 1872 76
= 7 1860
imp 1874 76
all 1875
imp 1876 76
+ 1865 5
= 217 1878
imp 1879 76
all 1880
imp 1881 76
imp 1882 76
imp 1877 1883
imp 1884 76
imp 1885 91
imp 1873 1886
all 1887
= 147 1683
imp 1889 76
all 1890
imp 1891 76
+ 1688 17
= 355 1893
imp 1894 76
all 1895
imp 1896 76
imp 1897 76
imp 1892 1898
imp 1899 76
imp 1696 91
imp 1900 1901
all 1902
all 1903
= 442 306
imp 1905 76
all 1906
imp 1907 76
imp 1908 76
imp 304 1909
imp 1910 76
= 442 318
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
imp 317 1916
imp 1917 76
imp 1918 91
imp 1911 1919
all 1920
all 1921
all 1922
spec 331 17 824
spec 1923 5 1924
spec 1904 215 1925
spec 1888 99 1926
spec 1858 836 1927
mp 1829 1928 824
= 643 218
imp 1930 76
all 1931
imp 1932 76
= 676 437
imp 1934 76
all 1935
imp 1936 76
* 437 99
s 1938
= 7 1939
imp 1940 76
all 1941
imp 1942 76
* 1 1939
+ 1944 5
= 114 1945
imp 1946 76
all 1947
imp 1948 76
imp 1949 76
imp 1943 1950
imp 1951 76
= 445 1831
imp 1953 76
all 1954
imp 1955 76
+ 1836 443
= 114 1957
imp 1958 76
all 1959
imp 1960 76
imp 1961 76
imp 1956 1962
imp 1963 76
imp 1952 1964
imp 1937 1965
imp 901 1667
all 1967
spec 1968 114 824
spec 1966 1 1969
spec 79 215 824
mp 1933 1970 1971
mp 1550 1972 824
mp 1817 1929 1973
mp 1529 1802 1974
intro 1975
mp 1532 1574 1976
intro 1977
mp 1573 824 1978
intro 1979
gen 1980
mp 1552 1566 1981
intro 1982
dne 1983
intro 1984
mp 477 824 824
intro 1986
intro 1987
mp 479 824 1988
intro 1989
dne 1990
mp 477 1985 1991
intro 1992
mp 461 824 824
intro 1994
intro 1995
mp 479 824 1996
intro 1997
dne 1998
mp 461 1993 1999
intro 2000
mp 480 824 824
intro 2002
intro 2003
mp 482 824 2004
intro 2005
dne 2006
mp 480 2001 2007
intro 2008
mp 350 824 824
intro 2010
intro 2011
mp 482 824 2012
intro 2013
dne 2014
mp 350 2009 2015
intro 2016
mp 483 2017 824
mp 1535 824 2018
intro 2019
gen 2020
mp 485 824 2021
intro 2022
dne 2023
mp 1528 824 2024
intro 2025
gen 2026
mp 488 824 2027
intro 2028
dne 2029
intro 2030
gen 2031
gen 2032
gen 2033
mp 552 1527 2034
intro 2035
imp 293 76
all 2037
* 300 1
+ 2039 5
= 2040 17
imp 2041 76
all 2042
imp 2043 76
imp 2044 76
imp 317 2045
imp 2046 76
imp 2047 76
all 2048
imp 2049 76
* 163 5
spec 424 2051 824
spec 2050 17 2052
imp 325 76
all 2054
imp 2055 76
spec 2054 1 824
= 2040 217
imp 2058 76
all 2059
imp 2060 76
imp 2061 76
imp 317 2062
imp 2063 76
imp 2064 325
* 146 217
s 2066
= 7 2067
imp 2068 76
all 2069
imp 2070 76
* 2067 1
+ 2072 5
= 2073 355
imp 2074 76
all 2075
imp 2076 76
imp 2077 76
imp 2071 2078
imp 2079 76
* 1 2067
+ 2081 5
= 355 2082
imp 2083 76
all 2084
imp 2085 76
imp 2086 76
imp 2071 2087
imp 2088 76
imp 2080 2089
all 2090
= 286 442
imp 2092 76
all 2093
imp 2094 76
imp 2095 76
imp 275 2096
imp 2097 76
= 442 277
imp 2099 76
all 2100
imp 2101 76
imp 2102 76
imp 275 2103
imp 2104 76
imp 2098 2105
all 2106
all 2107
spec 429 99 824
spec 2108 17 2109
spec 2091 5 2110
spec 2065 1 2111
mp 293 2112 824
mp 284 2057 2113
intro 2114
mp 2056 824 2115
intro 2116
gen 2117
mp 2038 2053 2118
intro 2119
dne 2120
gen 2121
gen 2122
gen 2123
mp 436 2036 2124
intro 2125
mp 275 824 824
intro 2127
intro 2128
mp 292 824 2129
intro 2130
dne 2131
mp 275 824 2132
mp 290 824 824
intro 2134
intro 2135
mp 292 824 2136
intro 2137
dne 2138
spec 308 1 824
= 217 1
* 300 5
+ 2142 17
= 2143 42
= 2039 305
spec 59 271 824
spec 2145 1 2146
refl 286
law 2148
subst 2144 285 276 2147 2149
= 1 2143
subst 2151 286 114 824 2149
subst 2141 286 277 2150 2152
mp 278 2140 2153
intro 2154
mp 310 824 2155
intro 2156
gen 2157
mp 289 2139 2158
intro 2159
dne 2160
mp 281 2133 2161
intro 2162
intro 2163
gen 2164
gen 2165
gen 2166
gen 2167
mp 430 2126 2168
intro 2169
= 256 146
imp 2171 76
all 2172
imp 2173 76
imp 2174 76
imp 255 2175
imp 2176 76
imp 2177 76
all 2178
imp 2179 76
imp 423 2180
all 2181
= 7 146
imp 2183 76
all 2184
imp 2185 76
* 146 1
+ 2187 5
= 2188 0
imp 2189 76
all 2190
imp 2191 76
imp 2192 76
imp 2186 2193
imp 2194 76
imp 2195 76
all 2196
imp 2197 76
ind 423
+ 51 0
= 2200 0
imp 2201 76
all 2202
imp 2203 76
imp 2204 76
imp 412 2205
imp 2206 76
spec 2196 0 824
spec 412 1 824
mp 412 824 2209
* 163 0
+ 2211 0
= 2212 0
spec 2202 0 824
* 6 0
+ 2215 0
= 2216 1
mul0 163
law 2218
add0 2211
law 2220
subst 2217 2211 0 2219 2221
mp 2213 2214 2222
intro 2223
mp 2204 2210 2224
intro 2225
mp 2207 2208 2226
intro 2227
mp 2198 2199 2228
= 7 215
imp 2230 76
all 2231
imp 2232 76
+ 226 5
= 2234 238
imp 2235 76
all 2236
imp 2237 76
imp 2238 76
imp 2233 2239
imp 2240 76
imp 2241 76
all 2242
imp 2243 76
mp 417 824 824
intro 2245
intro 2246
mp 419 824 2247
intro 2248
dne 2249
= 7 218
imp 2251 76
all 2252
imp 2253 76
* 218 1
+ 2255 5
= 2256 215
imp 2257 76
all 2258
imp 2259 76
imp 2260 76
imp 2254 2261
imp 2262 76
imp 2263 76
all 2264
imp 2265 76
= 6 238
imp 2267 76
+ 359 1
= 2269 215
imp 2270 76
all 2271
imp 2272 76
+ 226 146
= 2274 238
imp 2275 76
all 2276
imp 2277 76
imp 2278 76
imp 2273 2279
imp 2280 76
spec 2264 6 824
= 147 215
imp 2283 76
all 2284
imp 2285 76
= 146 1
imp 2287 76
+ 1697 1
= 2289 5
imp 2290 76
all 2291
imp 2292 76
imp 2288 2293
imp 1767 2294
spec 185 6 824
spec 2295 238 2296
mp 2286 2297 824
mp 2268 2298 824
mp 2273 824 2299
+ 243 6
= 2301 146
spec 2276 1 824
+ 223 146
= 2304 1
s 256
+ 223 17
s 2307
= 2308 163
refl 2306
law 2310
subst 2309 256 17 824 2311
addS 243 5
law 2313
subst 2305 2306 146 2312 2314
mp 2302 2303 2315
intro 2316
mp 2278 2300 2317
intro 2318
mp 2281 2282 2319
intro 2320
mp 2266 824 2321
intro 2322
= 408 215
imp 2324 76
all 2325
imp 2326 76
+ 226 0
= 2328 238
imp 2329 76
all 2330
imp 2331 76
imp 2332 76
imp 2327 2333
imp 2334 76
spec 2264 0 824
spec 412 99 824
mp 2327 824 2337
* 238 163
+ 2339 0
= 2340 146
spec 2330 163 824
* 215 6
+ 2343 0
= 2344 1
+ 243 238
+ 223 215
= 2347 1
+ 57 1
+ 57 146
= 2349 2350
= 1 215
= 1 146
refl 6
law 2354
subst 2353 6 238 824 2355
refl 238
law 2357
subst 2352 238 6 2356 2358
+ 51 6
refl 2360
law 2361
subst 2351 6 238 2359 2362
subst 2348 2301 146 2315 2363
mulS 238 1
law 2365
add0 2339
law 2367
subst 2345 2339 2346 2366 2368
subst 2345 2346 146 2364 2369
mp 2341 2342 2370
intro 2371
mp 2332 2338 2372
intro 2373
mp 2335 2336 2374
intro 2375
mp 2266 824 2376
intro 2377
mp 2268 2323 2378
intro 2379
dne 2380
mp 2266 824 2381
intro 2382
gen 2383
mp 416 2250 2384
intro 2385
dne 2386
intro 2387
mp 255 824 824
intro 2389
intro 2390
mp 419 824 2391
intro 2392
dne 2393
mp 255 2388 2394
mp 2244 824 2395
intro 2396
gen 2397
mp 422 824 2398
intro 2399
dne 2400
intro 2401
gen 2402
mp 2182 2229 2403
gen 2404
mp 425 2170 2405
intro 2406
imp 84 412
spec 153 0 824
spec 2408 1 2409
spec 84 1 824
mp 84 2410 2411
gen 2412
mp 413 2407 2413
intro 2414
= 5 333
= 17 333
= 216 1623
imp 2418 76
all 2419
imp 2420 76
+ 1628 114
= 99 2422
imp 2423 76
all 2424
imp 2425 76
imp 2426 76
imp 2421 2427
imp 2428 76
= 7 1623
imp 2430 76
all 2431
imp 2432 76
+ 1628 5
= 99 2434
imp 2435 76
all 2436
imp 2437 76
imp 2438 76
imp 2433 2439
imp 2440 76
imp 2441 729
imp 2429 2442
* 333 99
s 2444
= 147 2445
imp 2446 76
all 2447
imp 2448 76
* 1 2445
+ 2450 17
= 114 2451
imp 2452 76
all 2453
imp 2454 76
imp 2455 76
imp 2449 2456
imp 2457 76
= 7 2445
imp 2459 76
all 2460
imp 2461 76
+ 2450 5
= 114 2463
imp 2464 76
all 2465
imp 2466 76
imp 2467 76
imp 2462 2468
imp 2469 76
imp 2470 91
imp 2458 2471
all 2472
= 355 306
imp 2474 76
all 2475
imp 2476 76
imp 2477 76
imp 304 2478
imp 2479 76
= 355 318
imp 2481 76
all 2482
imp 2483 76
imp 2484 76
imp 317 2485
imp 2486 76
imp 2487 91
imp 2480 2488
all 2489
all 2490
all 2491
spec 331 5 824
spec 2492 1 2493
spec 329 0 2494
spec 2473 17 2495
spec 2443 333 2496
mp 391 2497 824
mp 350 2498 824
intro 2499
mp 391 824 824
intro 2501
intro 2502
mp 393 824 2503
intro 2504
dne 2505
mp 391 2500 2506
intro 2507
mp 378 824 824
intro 2509
intro 2510
mp 393 824 2511
intro 2512
dne 2513
mp 378 2508 2514
intro 2515
mp 394 824 824
intro 2517
intro 2518
mp 396 824 2519
intro 2520
dne 2521
mp 394 2516 2522
intro 2523
mp 396 824 2012
intro 2525
dne 2526
mp 350 2524 2527
intro 2528
mp 397 2529 824
mp 2417 824 2530
intro 2531
gen 2532
mp 399 824 2533
intro 2534
dne 2535
mp 2416 824 2536
intro 2537
gen 2538
mp 402 824 2539
intro 2540
dne 2541
intro 2542
gen 2543
gen 2544
mp 407 2415 2545
intro 2546
+ 2039 17
= 2548 217
imp 2549 76
all 2550
imp 2551 76
imp 2552 76
imp 304 2553
imp 2554 76
* 215 217
s 2556
= 379 2557
imp 2558 76
all 2559
imp 2560 76
* 2557 1
+ 2562 99
= 2563 355
imp 2564 76
all 2565
imp 2566 76
imp 2567 76
imp 2561 2568
imp 2569 76
= 7 2557
imp 2571 76
all 2572
imp 2573 76
+ 2562 5
= 2575 355
imp 2576 76
all 2577
imp 2578 76
imp 2579 76
imp 2574 2580
imp 2581 76
imp 2582 583
imp 2570 2583
* 218 355
s 2585
= 147 2586
imp 2587 76
all 2588
imp 2589 76
* 2586 1
+ 2591 17
= 2592 442
imp 2593 76
all 2594
imp 2595 76
imp 2596 76
imp 2590 2597
imp 2598 76
= 7 2586
imp 2600 76
all 2601
imp 2602 76
+ 2591 5
= 2604 442
imp 2605 76
all 2606
imp 2607 76
imp 2608 76
imp 2603 2609
imp 2610 76
imp 2611 91
imp 2599 2612
all 2613
= 244 494
imp 2615 76
all 2616
imp 2617 76
imp 2618 76
imp 242 2619
imp 2620 76
= 256 494
imp 2622 76
all 2623
imp 2624 76
imp 2625 76
imp 255 2626
imp 2627 76
imp 2628 91
imp 2621 2629
all 2630
all 2631
spec 268 114 824
spec 2632 270 2633
spec 2614 5 2634
spec 2584 1 2635
* 1 2557
+ 2637 5
= 355 2638
imp 2639 76
all 2640
imp 2641 76
imp 2642 76
imp 2574 2643
imp 2644 76
imp 2645 2582
* 1716 1
+ 2647 5
= 2648 442
imp 2649 76
all 2650
imp 2651 76
imp 2652 76
imp 1720 2653
imp 2654 76
imp 1729 2655
all 2656
= 494 277
imp 2658 76
all 2659
imp 2660 76
imp 2661 76
imp 275 2662
imp 2663 76
= 286 494
imp 2665 76
all 2666
imp 2667 76
imp 2668 76
imp 275 2669
imp 2670 76
imp 2664 2671
all 2672
all 2673
spec 297 114 824
spec 2674 99 2675
spec 2657 17 2676
spec 2646 5 2677
mp 313 2678 824
mp 2555 2636 2679
spec 2646 1 2677
mp 325 2681 824
mp 2064 2680 2682
intro 2683
intro 2684
gen 2685
gen 2686
gen 2687
gen 2688
gen 2689
mp 332 2547 2690
intro 2691
mp 283 824 2129
intro 2693
dne 2694
mp 275 824 2695
mp 281 824 824
intro 2697
intro 2698
mp 283 824 2699
intro 2700
dne 2701
spec 2550 1 824
= 2143 1
= 1 217
refl 114
law 2706
subst 2705 114 277 824 2707
subst 2704 277 114 2708 2150
mp 287 2703 2709
intro 2710
mp 2552 824 2711
intro 2712
gen 2713
mp 280 2702 2714
intro 2715
dne 2716
mp 290 2696 2717
intro 2718
intro 2719
gen 2720
gen 2721
gen 2722
gen 2723
mp 298 2692 2724
intro 2725
imp 228 76
all 2727
= 224 2307
+ 1 114
+ 1 99
= 2730 2731
= 114 99
imp 2732 2733
+ 1 217
= 2735 13
= 217 5
imp 2736 2737
all 2738
spec 46 99 824
spec 2739 17 2740
spec 2734 223 2741
+ 1536 114
= 2743 1
= 355 1
+ 2255 99
+ 1536 99
= 2746 2747
= 1 17
= 8 99
imp 2750 76
all 2751
imp 2752 76
imp 2753 583
imp 108 2754
spec 189 5 824
spec 2755 1 2756
= 379 218
imp 2758 76
all 2759
imp 2760 76
= 216 437
imp 2762 76
all 2763
imp 2764 76
+ 514 99
= 2766 355
+ 2255 114
= 2768 355
imp 2769 174
imp 2767 2770
imp 2765 2771
= 643 677
imp 2773 76
all 2774
imp 2775 76
+ 616 114
= 2777 442
* 437 1
+ 2779 217
= 2780 442
imp 2781 174
imp 2778 2782
imp 2776 2783
all 2784
= 676 740
imp 2786 76
all 2787
imp 2788 76
+ 678 217
= 2790 494
* 677 1
+ 2792 17
= 2793 494
imp 2794 174
imp 2791 2795
imp 2789 2796
all 2797
all 2798
= 216 1234
imp 2800 76
all 2801
imp 2802 76
+ 741 99
= 2804 668
* 740 1
+ 2806 17
= 2807 668
imp 2808 174
imp 2805 2809
imp 2803 2810
all 2811
all 2812
all 2813
= 224 732
= 227 732
imp 2816 174
imp 2815 2817
imp 222 2818
all 2819
all 2820
all 2821
all 2822
spec 236 217 824
spec 2823 114 2824
spec 2814 17 2825
spec 2799 99 2826
spec 2785 1 2827
spec 2772 5 2828
mp 2761 2829 824
mp 228 2830 824
mp 225 2831 824
mp 95 2757 2832
= 643 437
imp 2834 76
all 2835
imp 2836 76
= 2743 355
= 2746 355
imp 2839 2753
imp 2838 2840
imp 2837 2841
= 676 677
imp 2843 76
all 2844
imp 2845 76
+ 616 217
= 2847 442
+ 2779 114
= 2849 442
imp 2850 174
imp 2848 2851
imp 2846 2852
all 2853
+ 677 1
= 2855 740
imp 2856 76
all 2857
imp 2858 76
+ 678 355
= 2860 494
imp 2861 2795
imp 2859 2862
all 2863
all 2864
spec 2814 99 2825
spec 2865 17 2866
spec 2854 5 2867
spec 2842 1 2868
mp 222 2869 824
mp 225 2870 824
mp 228 2871 824
mp 174 2833 2872
refl 5
law 2874
subst 2749 5 1 2873 2875
subst 204 1 5 2876 1025
refl 2307
law 2878
subst 2748 5 1 2877 2879
= 1 2766
refl 227
law 2882
subst 2881 227 217 824 2883
subst 2745 227 2307 2880 2884
subst 2744 217 2307 2885 824
mp 2729 2742 2886
mp 1349 824 2887
intro 2888
gen 2889
mp 2728 824 2890
intro 2891
dne 2892
mp 37 824 2893
intro 2894
gen 2895
mp 247 824 2896
intro 2897
dne 2898
intro 2899
mp 260 824 824
intro 2901
intro 2902
mp 262 824 2903
intro 2904
dne 2905
mp 260 2900 2906
intro 2907
mp 262 824 2391
intro 2909
dne 2910
mp 255 2908 2911
intro 2912
mp 263 2913 824
intro 2914
mp 248 824 824
intro 2916
intro 2917
mp 250 824 2918
intro 2919
dne 2920
mp 248 2915 2921
intro 2922
mp 242 824 824
intro 2924
intro 2925
mp 250 824 2926
intro 2927
dne 2928
mp 242 2923 2929
intro 2930
mp 251 2931 824
intro 2932
intro 2933
gen 2934
gen 2935
gen 2936
gen 2937
mp 269 2726 2938
intro 2939
s 2743
+ 2941 1
= 2942 2743
imp 2943 76
all 2944
imp 2945 76
spec 159 224 824
+ 2766 1
= 2948 2743
imp 2949 76
all 2950
imp 2951 76
= 2942 2766
imp 2953 76
all 2954
imp 2955 76
+ 1938 217
s 2957
+ 2958 1
* 437 17
+ 2960 114
= 2959 2961
imp 2962 76
all 2963
imp 2964 76
+ 2961 1
= 2966 5
imp 2967 76
all 2968
imp 2969 76
= 2959 5
imp 2971 76
all 2972
imp 2973 76
imp 2970 2974
imp 2965 2975
* 677 114
+ 2977 355
s 2978
+ 2979 1
= 2980 17
imp 2981 76
all 2982
imp 2983 76
= 2980 5
imp 2985 76
all 2986
imp 2987 76
imp 95 2988
imp 2984 2989
all 2990
s 224
spec 112 2992 824
spec 2991 227 2993
spec 2976 224 2994
+ 1536 218
+ 2996 1
= 2997 2766
imp 2998 76
all 2999
imp 3000 76
= 2942 2996
imp 3002 76
all 3003
imp 3004 76
+ 1938 437
= 2959 3006
imp 3007 76
all 3008
imp 3009 76
+ 3006 1
= 3011 5
imp 3012 76
all 3013
imp 3014 76
imp 3015 2974
imp 3010 3016
spec 2991 2347 2993
spec 3017 227 3018
+ 1536 215
+ 3020 1
= 3021 2996
imp 3022 76
all 3023
imp 3024 76
= 2942 3020
imp 3026 76
all 3027
imp 3028 76
+ 1938 218
= 2959 3030
imp 3031 76
all 3032
imp 3033 76
+ 3030 1
= 3035 5
imp 3036 76
all 3037
imp 3038 76
imp 3039 2974
imp 3034 3040
+ 223 238
spec 2991 3042 2993
spec 3041 2347 3043
= 2992 3042
= 2941 1
imp 3046 2974
spec 97 2992 824
spec 3047 3042 3048
= 1 3020
addS 223 99
law 3051
refl 3042
law 3053
subst 3050 3042 2992 3052 3054
mp 3045 3049 3055
mp 3029 3044 3056
+ 1536 1
= 3058 1536
imp 3059 76
all 3060
imp 3061 76
+ 1938 1
= 3063 1938
imp 3064 76
all 3065
imp 3066 76
= 643 5
imp 3068 76
all 3069
imp 3070 76
+ 1938 5
= 3035 3072
imp 3073 76
all 3074
imp 3075 76
imp 3071 3076
imp 3067 3077
+ 2977 1
= 3079 2977
imp 3080 76
all 3081
imp 3082 76
+ 2977 17
+ 3084 1
+ 2977 5
= 3085 3086
imp 3087 76
all 3088
imp 3089 76
imp 95 3090
imp 3083 3091
all 3092
* 740 217
+ 3094 1
= 3095 99
imp 3096 76
all 3097
imp 3098 76
+ 3094 17
+ 3100 1
= 3101 122
imp 3102 76
all 3103
imp 3104 76
imp 95 3105
imp 3099 3106
all 3107
all 3108
spec 131 223 824
spec 3109 223 3110
spec 3093 238 3111
spec 3078 215 3112
spec 79 223 824
mp 3062 3113 3114
mp 222 3115 824
mp 3025 3057 3116
mp 3005 3019 3117
+ 514 1
= 3119 2766
imp 3120 76
all 3121
imp 3122 76
= 2997 514
imp 3124 76
all 3125
imp 3126 76
= 3011 2960
imp 3128 76
all 3129
imp 3130 76
+ 2960 1
= 3132 5
imp 3133 76
all 3134
imp 3135 76
imp 3136 3015
imp 3131 3137
+ 2977 677
+ 3139 1
= 3140 17
imp 3141 76
all 3142
imp 3143 76
= 3140 5
imp 3145 76
all 3146
imp 3147 76
imp 95 3148
imp 3144 3149
all 3150
spec 112 2347 824
spec 3151 226 3152
spec 3138 227 3153
* 218 146
+ 3155 1
= 3156 514
imp 3157 76
all 3158
imp 3159 76
= 2997 3155
imp 3161 76
all 3162
imp 3163 76
* 437 238
= 3011 3165
imp 3166 76
all 3167
imp 3168 76
+ 3165 1
= 3170 5
imp 3171 76
all 3172
imp 3173 76
imp 3174 3015
imp 3169 3175
spec 3151 2343 3152
spec 3176 226 3177
= 2347 2343
= 2996 1
imp 3180 3015
spec 97 2347 824
spec 3181 2343 3182
= 1 3155
mulS 215 5
law 3185
refl 2343
law 3187
subst 3184 2343 2347 3186 3188
mp 3179 3183 3189
mp 3164 3178 3190
= 3170 616
imp 3192 76
all 3193
imp 3194 76
imp 1767 3195
imp 1937 3196
= 2855 677
imp 3198 76
all 3199
imp 3200 76
* 677 17
+ 3202 1
= 3203 678
imp 3204 76
all 3205
imp 3206 76
imp 95 3207
imp 3201 3208
all 3209
+ 740 1
= 3211 99
imp 3212 76
all 3213
imp 3214 76
* 740 17
+ 3216 1
= 3217 135
imp 3218 76
all 3219
imp 3220 76
imp 95 3221
imp 3215 3222
all 3223
all 3224
spec 144 215 824
spec 3225 215 3226
spec 3210 6 3227
spec 3197 1 3228
mp 1933 3229 1971
mp 182 3230 824
mp 3160 3191 3231
mp 3127 3154 3232
= 227 227
spec 3121 17 824
mp 3234 3235 2883
intro 3236
mp 3123 3233 3237
mp 3001 3118 3238
mp 2956 2995 3239
= 227 224
= 2766 1
imp 3242 2970
spec 97 227 824
spec 3243 224 3244
= 1 2743
refl 224
law 3247
subst 3246 224 217 824 3248
subst 3242 217 224 3249 824
mp 3241 3245 3250
mp 2952 3240 3251
mp 2946 2947 3252
intro 3253
imp 174 76
spec 213 1 824
spec 212 5 3256
mp 3255 3257 824
mp 182 3254 3258
intro 3259
dne 3260
intro 3261
intro 3262
intro 3263
gen 3264
gen 3265
gen 3266
gen 3267
gen 3268
gen 3269
mp 237 2940 3270
intro 3271
imp 204 76
spec 185 1 824
spec 184 5 3274
imp 108 76
imp 3276 2753
spec 176 5 824
spec 3277 1 3278
mp 170 3279 824
mp 174 3275 3280
imp 583 108
spec 97 5 824
spec 3282 1 3283
subst 204 1 5 824 1025
mp 91 3284 3285
mp 95 824 3286
intro 3287
mp 3273 3281 3288
intro 3289
gen 3290
gen 3291
mp 214 3272 3292
intro 3293
mp 195 824 824
intro 3295
intro 3296
mp 202 824 3297
intro 3298
dne 3299
spec 84 5 824
mp 194 3300 3301
= 1 854
spec 3 1 824
refl 2
law 3305
subst 3303 2 1 3304 3306
subst 91 2 5 3302 3307
intro 3308
gen 3309
gen 3310
mp 207 3294 3311
intro 3312
= 147 17
imp 3314 76
all 3315
imp 3316 76
spec 159 5 824
= 379 17
imp 3319 76
all 3320
imp 3321 76
imp 95 1767
imp 3322 3323
spec 1780 1 1781
spec 3324 5 3325
imp 583 76
imp 3327 1767
imp 108 3328
spec 185 5 824
spec 3329 1 3330
mp 95 3331 824
mp 178 3332 824
mp 182 3326 3333
mp 174 3334 824
mp 3317 3318 3335
intro 3336
dne 3337
intro 3338
intro 3339
gen 3340
gen 3341
mp 190 3313 3342
intro 3343
spec 168 1 824
mp 162 3345 824
= 216 99
imp 3347 76
all 3348
imp 3349 76
spec 3348 1 824
+ 215 5
= 3352 1
= 1 120
refl 122
law 3355
subst 3354 122 17 824 3356
subst 1354 17 122 3357 1362
= 3352 115
subst 2749 5 163 824 2875
+ 333 2731
+ 99 163
+ 114 6
= 1 3363
= 3363 1
+ 99 408
+ 333 5
+ 114 3367
= 3368 1
+ 333 100
+ 114 5
+ 333 3371
= 3372 408
= 115 2730
spec 15 99 824
spec 3374 1 3375
refl 3370
law 3377
subst 3373 100 2731 3376 3378
+ 114 408
+ 333 115
= 3380 3381
+ 217 8
+ 217 1
+ 5 3384
= 3383 3385
all 3386
spec 34 99 824
spec 3387 333 3388
spec 3382 1 3389
subst 3369 3370 3361 3379 3390
= 3363 115
= 6 1
+ 1 333
spec 15 1 824
spec 14 333 3395
+ 5 333
= 1 3397
= 3397 1
+ 1 0
s 3400
+ 5 0
s 3402
= 3403 163
add0 1
law 3405
refl 3401
law 3407
subst 3404 3400 1 3406 3408
addS 1 0
law 3410
subst 3399 3401 163 3409 3411
refl 3394
law 3413
subst 3398 3394 163 3412 3414
subst 3393 3394 408 3396 3415
refl 3362
law 3417
subst 3392 163 408 3416 3418
subst 3365 3366 3361 3391 3419
subst 3364 3362 3361 3420 3418
+ 333 99
+ 3422 1
+ 333 114
+ 3424 5
= 3425 1
+ 3424 1
= 3427 3381
+ 3367 1
+ 333 8
= 3429 3430
all 3431
spec 23 333 824
spec 3432 99 3433
spec 3428 1 3434
subst 3426 3370 3361 3379 3435
= 3352 13
= 215 1
+ 99 333
spec 3374 333 3375
+ 114 333
= 1 3441
= 3441 1
+ 99 0
s 3444
s 584
= 3446 163
add0 99
law 3448
refl 3445
law 3450
subst 3447 3444 99 3449 3451
addS 99 0
law 3453
subst 3443 3445 238 3452 3454
refl 3439
law 3456
subst 3442 3439 238 3455 3457
subst 3438 3439 3422 3440 3458
refl 379
law 3460
subst 3437 238 3422 3459 3461
subst 3353 3423 3361 3436 3462
subst 3353 3361 3362 3421 3463
subst 3359 163 5 3360 3464
subst 3353 122 17 3358 3465
mp 3319 3351 3466
intro 3467
mp 3350 824 3468
intro 3469
gen 3470
mp 166 3346 3471
intro 3472
dne 3473
mp 3322 824 3474
intro 3475
= 99 100
subst 204 1 0 824 1025
= 1 3444
+ 17 0
add0 17
law 3481
refl 3480
law 3483
subst 3479 3480 17 3482 3484
subst 3477 0 1 3478 3485
subst 729 25 5 824 3486
mp 37 824 3487
intro 3488
dne 3489
mp 3322 824 3490
intro 3491
mp 162 3476 3492
intro 3493
dne 3494
mp 3322 824 3495
intro 3496
gen 3497
mp 94 824 3498
intro 3499
dne 3500
intro 3501
intro 3502
gen 3503
gen 3504
mp 186 3344 3505
intro 3506
imp 182 76
= 8 146
imp 3509 76
all 3510
imp 3511 76
imp 3508 3512
all 3513
imp 176 3514
all 3515
imp 84 76
= 8 0
imp 3518 76
all 3519
imp 3520 76
imp 3517 3521
all 3522
ind 176
mp 84 824 2411
intro 3525
dne 3526
intro 3527
gen 3528
mp 3523 3524 3529
= 25 238
imp 3531 76
all 3532
imp 3533 76
= 8 215
imp 3535 76
all 3536
imp 3537 76
spec 153 1 824
spec 152 17 3539
= 115 5
imp 3541 76
all 3542
imp 3543 76
imp 3544 76
= 8 114
imp 3546 76
all 3547
imp 3548 76
imp 3545 3549
spec 3550 1 824
= 216 6
imp 3552 76
all 3553
imp 3554 76
imp 3544 3555
spec 153 17 824
spec 3556 1 3557
mp 108 3558 824
subst 1777 163 5 3360 3559
mp 3322 824 3560
intro 3561
mp 3276 3551 3562
mp 2753 3540 3563
subst 3538 163 5 3360 3564
mp 3534 824 3565
intro 3566
gen 3567
mp 166 3346 3568
intro 3569
dne 3570
mp 3512 824 3571
intro 3572
= 8 238
imp 3574 76
all 3575
imp 3576 76
spec 84 6 824
subst 3577 0 1 3478 3578
mp 3512 824 3579
intro 3580
mp 162 3573 3581
intro 3582
dne 3583
intro 3584
gen 3585
intro 3586
gen 3587
mp 3516 3530 3588
mp 177 3507 3589
intro 3590
= 163 0
imp 3592 76
= 6 163
imp 3594 76
all 3595
imp 3596 76
imp 3593 3597
imp 168 3598
all 3599
= 0 0
imp 3601 76
= 0 163
imp 3603 76
all 3604
imp 3605 76
imp 3602 3606
ind 168
refl 0
law 3609
mp 3601 824 3610
intro 3611
dne 3612
intro 3613
mp 3607 3608 3614
= 163 163
spec 3595 1 824
refl 163
law 3618
mp 3616 3617 3619
intro 3620
intro 3621
intro 3622
gen 3623
mp 3600 3615 3624
mp 169 3591 3625
intro 3626
nz 1
law 3628
+ 5 163
= 3630 3402
+ 1 6
= 3632 3400
= 6 0
imp 3633 3634
+ 1 146
= 3636 13
= 146 5
imp 3637 3638
all 3639
spec 46 163 824
spec 3640 0 3641
spec 3635 5 3642
+ 17 6
= 3644 1
+ 146 5
= 3646 1
= 1 3480
add0 5
law 3649
refl 3402
law 3651
subst 3648 3402 5 3650 3652
subst 3647 5 3402 3653 824
+ 333 13
= 1 3646
+ 333 17
+ 3657 5
= 3658 1
+ 333 18
= 3660 408
= 25 42
spec 15 5 824
spec 3662 1 3663
refl 3430
law 3665
subst 3661 8 13 3664 3666
+ 3657 1
+ 333 25
= 3668 3669
spec 3432 5 3433
spec 3670 1 3671
subst 3659 3430 3655 3667 3672
= 3646 13
spec 3662 333 3663
+ 17 333
= 1 3676
= 3676 1
s 3480
= 3679 163
refl 3403
law 3681
subst 3680 3402 5 3650 3682
addS 5 0
law 3684
subst 3678 3403 6 3683 3685
refl 3397
law 3687
subst 3677 3397 6 3686 3688
subst 2287 3397 3367 3675 3689
refl 7
law 3691
subst 3674 6 3367 3690 3692
subst 3647 3429 3655 3673 3693
subst 3656 7 3655 3694 3692
+ 5 408
+ 17 3367
= 3697 1
+ 17 408
= 3699 3669
+ 99 8
+ 5 100
= 3701 3702
all 3703
spec 34 5 824
spec 3704 333 3705
spec 3700 1 3706
subst 3698 3430 3655 3667 3707
= 3644 25
refl 3630
law 3710
subst 3709 163 408 3416 3711
subst 3645 3696 3655 3708 3712
subst 3645 3655 7 3695 3713
subst 3645 7 3402 3654 3714
mp 3631 3643 3715
mp 3592 3629 3716
mp 76 824 3717
intro 3718
gen 3719
mp 157 824 3720
intro 3721
dne 3722
intro 3723
gen 3724
mp 160 3627 3725
intro 3726
= 379 146
imp 3728 76
all 3729
imp 3730 76
spec 3729 1 824
+ 238 5
= 3733 163
= 1 122
refl 25
law 3736
subst 3735 25 5 824 3737
subst 2749 5 25 3738 2875
= 3733 1
+ 333 42
s 25
s 122
= 1 3743
= 3743 1
+ 42 333
+ 5 99
+ 3747 333
= 3748 1
+ 1 3657
= 3696 3430
spec 34 1 824
spec 33 333 3752
spec 3751 17 3753
+ 1 3676
+ 5 3439
= 3756 8
= 100 2731
spec 15 17 824
spec 3758 333 3759
refl 3755
law 3761
subst 3757 3676 3657 3760 3762
+ 3747 1
= 3764 3702
spec 23 1 824
spec 22 17 3766
spec 3765 333 3767
subst 3749 3755 3750 3763 3768
subst 3749 3750 3741 3754 3769
s 42
= 1 3748
+ 42 0
s 3773
+ 3747 0
s 3775
= 3776 163
add0 42
law 3778
refl 3774
law 3780
subst 3777 3773 42 3779 3781
addS 42 0
law 3783
subst 3749 3774 3771 3782 3784
refl 3746
law 3786
subst 3772 3746 3771 3785 3787
= 3743 163
spec 3758 1 3759
refl 3742
law 3791
subst 3789 25 42 3790 3792
subst 3745 3771 3746 3788 3793
subst 3745 3746 3741 3770 3794
subst 3744 3742 3741 3795 3792
+ 3422 5
= 3797 1
+ 333 122
= 3799 408
refl 3669
law 3801
subst 3800 25 42 3790 3802
= 3423 3370
spec 3432 17 3433
spec 3804 1 3805
subst 3798 3669 3741 3803 3806
= 3733 13
= 238 1
= 1 3439
= 3439 1
= 3445 163
refl 3679
law 3813
subst 3812 3480 17 3482 3814
addS 17 0
law 3816
subst 3811 3679 146 3815 3817
refl 3676
law 3819
subst 3810 3676 146 3818 3820
subst 3809 3676 3657 3760 3821
refl 147
law 3823
subst 3808 146 3657 3822 3824
subst 3740 3668 3741 3807 3825
subst 3740 3741 3742 3796 3826
subst 3734 25 5 3739 3827
mp 148 3732 3828
intro 3829
mp 3731 824 3830
intro 3831
gen 3832
mp 94 824 3833
intro 3834
dne 3835
intro 3836
gen 3837
gen 3838
mp 154 3727 3839
intro 3840
+ 590 1
= 3842 133
imp 3843 76
all 3844
imp 3845 76
* 355 114
+ 3847 1
= 3848 590
imp 3849 76
all 3850
imp 3851 76
* 5 99
+ 3853 586
+ 590 3854
= 3855 133
spec 3850 3854 824
+ 834 57
+ 3847 3858
= 3859 541
+ 217 5
+ 355 17
= 1 3862
refl 3861
law 3864
subst 3863 3861 114 824 3865
subst 2705 114 3861 3866 2707
* 3862 5
+ 834 3868
+ 3847 3869
* 3862 1
= 3870 3871
= 1 3371
refl 100
law 3874
subst 3873 100 17 824 3875
subst 1354 17 100 3876 1362
= 3870 1
* 99 217
+ 3853 3879
+ 836 3880
+ 57 3881
* 3861 100
* 3862 3371
= 1 3884
= 3884 1
+ 5 217
* 3887 2731
+ 17 355
+ 5 114
* 3889 3890
= 3891 1
+ 57 3853
+ 836 3879
+ 3893 3894
* 5 17
+ 3896 834
* 114 355
+ 356 3898
+ 3897 3899
= 3900 1
+ 3853 3894
+ 57 3902
+ 834 3899
+ 3896 3904
+ 3896 1
= 3905 3906
+ 356 1
+ 834 3908
+ 834 1
+ 356 3910
= 3909 3911
+ 3879 8
+ 3879 1
+ 5 3914
= 3913 3915
all 3916
spec 34 3853 824
spec 3917 836 3918
spec 3912 3879 3919
refl 3903
law 3921
subst 3907 3902 3881 3920 3922
+ 3897 1
+ 3896 3910
= 3924 3925
* 17 99
+ 3927 5
+ 3928 1
+ 3927 8
= 3929 3930
all 3931
spec 23 57 824
spec 3932 3853 3933
spec 3926 3894 3934
subst 3901 3903 3882 3923 3935
* 5 2731
* 217 2731
+ 3937 3938
* 17 3890
* 355 3890
+ 3940 3941
= 3942 1
+ 3893 3938
+ 3897 3941
= 3945 3924
= 3941 1
+ 591 590
* 355 5
+ 3949 3847
= 3950 1
+ 836 590
+ 356 3847
= 3953 3908
* 355 1
= 3955 1190
spec 59 217 824
spec 3956 99 3957
refl 3952
law 3959
subst 3954 590 3879 3958 3960
+ 1 3847
= 3950 3962
spec 3956 1 3957
refl 3948
law 3965
subst 3963 591 836 3964 3966
subst 3951 3952 3894 3961 3967
* 355 8
+ 3949 3955
= 3969 3970
* 442 8
* 442 5
* 442 1
+ 3973 3974
= 3972 3975
all 3976
spec 67 217 824
spec 3977 1 3978
spec 3971 99 3979
subst 3947 3948 3894 3968 3980
refl 3944
law 3982
subst 3946 3938 3894 3981 3983
+ 1 3941
= 3942 3985
= 3940 1
+ 52 3853
+ 62 834
+ 1 834
= 3989 3990
* 1 17
= 63 3992
spec 59 5 824
spec 3993 1 3994
refl 3988
law 3996
subst 3991 52 57 3995 3997
* 99 8
* 99 1
+ 135 4000
= 3999 4001
all 4002
spec 67 5 824
spec 4003 1 4004
spec 65 99 4005
subst 3987 3988 3893 3998 4006
refl 3939
law 4008
subst 3986 3937 3893 4007 4009
subst 3943 3944 3895 3984 4010
* 3889 1
+ 63 3955
= 4012 4013
* 122 1
+ 4000 52
= 4015 4016
all 4017
spec 73 5 824
spec 4018 217 4019
spec 4014 2731 4020
subst 3892 3939 3895 4011 4021
subst 3892 3895 3882 3936 4022
* 3887 100
* 3889 3371
= 4025 4012
refl 4024
law 4027
subst 4026 100 2731 3376 4028
* 1 3371
= 3884 4030
+ 355 1
+ 1 355
= 4032 4033
spec 15 217 824
spec 4034 5 4035
refl 3883
law 4037
subst 4031 3861 3887 4036 4038
subst 3886 4024 3888 4029 4039
subst 3886 3888 3882 4023 4040
subst 3885 3883 3882 4041 4038
+ 836 3853
+ 57 4043
+ 3879 4044
+ 356 834
+ 3896 4046
+ 3898 4047
= 4048 1
+ 3879 4043
+ 57 4050
+ 3898 4046
+ 3896 4052
= 4053 3906
= 4052 1
+ 3879 3853
+ 836 4056
+ 3898 834
+ 356 4058
= 4059 3908
+ 3898 1
+ 1 3898
= 4061 4062
spec 15 3879 824
spec 4063 3853 4064
refl 4057
law 4066
subst 4060 4056 3880 4065 4067
+ 3898 3908
+ 356 4061
= 4069 4070
* 217 442
+ 4072 8
+ 4072 1
+ 5 4074
= 4073 4075
all 4076
spec 34 3879 824
spec 4077 836 4078
spec 4071 3853 4079
subst 4055 4057 3881 4068 4080
refl 4051
law 4082
subst 4054 4050 3881 4081 4083
+ 3898 3906
+ 3896 4061
= 4085 4086
spec 4077 57 4078
spec 4087 4043 4088
subst 4049 4051 3882 4084 4089
* 3861 1
+ 3853 4091
+ 3879 4092
+ 3898 3869
= 4094 4061
= 3869 1
+ 57 836
+ 3853 4097
+ 3896 356
+ 834 4099
= 4100 1
+ 3853 836
+ 57 4102
+ 834 356
+ 3896 4104
= 4105 3906
= 3910 3990
spec 15 3853 824
spec 4107 836 4108
refl 4103
law 4110
subst 4106 4102 4043 4109 4111
+ 834 3906
= 4113 3925
spec 3917 57 3918
spec 4114 836 4115
subst 4101 4103 4044 4112 4116
= 3869 3910
= 3868 1
* 3887 1
* 3889 5
= 4121 1
+ 52 591
+ 62 3949
= 4124 1
+ 57 591
+ 3896 3949
= 4127 3906
refl 4126
law 4129
subst 4128 591 836 3964 4130
+ 1 3949
= 4124 4132
refl 4123
law 4134
subst 4133 52 57 3995 4135
subst 4125 4126 4097 4131 4136
spec 4014 1 4020
subst 4122 4123 4097 4137 4138
= 3868 57
refl 4091
law 4141
subst 4140 3861 3887 4036 4142
subst 4119 4120 4097 4139 4143
refl 4092
law 4145
subst 4118 4091 4097 4144 4146
subst 4096 4098 4044 4117 4147
refl 4093
law 4149
subst 4095 4092 4044 4148 4150
+ 1 3869
= 3870 4152
+ 590 4092
refl 4154
law 4155
subst 4153 590 3879 3958 4156
subst 3878 4093 4045 4151 4157
subst 3878 4045 3882 4090 4158
subst 3878 3882 3883 4042 4159
subst 3872 100 17 3877 4160
subst 3860 3861 114 3867 4161
mp 3856 3857 4162
intro 4163
mp 3852 824 4164
intro 4165
gen 4166
mp 103 824 4167
intro 4168
dne 4169
mp 3846 824 4170
intro 4171
gen 4172
mp 118 824 4173
intro 4174
dne 4175
intro 4176
intro 4177
gen 4178
gen 4179
gen 4180
gen 4181
mp 145 3841 4182
intro 4183
+ 217 99
+ 4185 1
= 4186 120
imp 4187 76
all 4188
imp 4189 76
+ 355 114
+ 4191 1
= 4192 4185
imp 4193 76
all 4194
imp 4195 76
+ 4185 8
= 4197 120
spec 4194 8 824
+ 4191 18
= 4200 2731
+ 3862 1
= 4200 4202
= 4200 1
+ 99 217
+ 5 4205
+ 1 4206
+ 3861 100
+ 3862 3371
= 1 4209
= 4209 1
+ 3887 2731
+ 3889 3890
= 4213 1
+ 1 4205
+ 5 4215
spec 3704 1 3705
spec 32 4205 4217
+ 217 2731
+ 5 4219
+ 355 3890
+ 17 4221
= 4222 25
= 4221 1
+ 1 4185
+ 5 4191
= 4226 8
spec 4034 99 4035
refl 4225
law 4229
subst 4227 4185 4205 4228 4230
+ 355 8
+ 5 4032
= 4232 4233
+ 442 8
+ 5 1750
= 4235 4236
all 4237
spec 34 217 824
spec 4238 1 4239
spec 4234 99 4240
subst 4224 4225 4215 4231 4241
refl 4220
law 4243
subst 4223 4219 4215 4242 4244
+ 3889 1
+ 17 4032
= 4246 4247
+ 122 1
= 4249 3701
all 4250
spec 23 5 824
spec 4251 217 4252
spec 4248 2731 4253
subst 4214 4220 4216 4245 4254
subst 4214 4216 4207 4218 4255
+ 3887 100
+ 3889 3371
= 4258 4246
refl 4257
law 4260
subst 4259 100 2731 3376 4261
+ 1 3371
= 4209 4263
refl 4208
law 4265
subst 4264 3861 3887 4036 4266
subst 4211 4257 4212 4262 4267
subst 4211 4212 4207 4256 4268
subst 4210 4208 4207 4269 4266
+ 4205 13
+ 114 355
+ 5 17
+ 4272 4273
= 4274 1
+ 1 3887
+ 99 4276
+ 5 3889
+ 114 4278
= 4279 1
+ 99 3887
+ 1 4281
+ 114 3889
+ 5 4283
= 4284 8
+ 114 25
+ 17 115
= 4286 4287
spec 3387 5 3388
spec 4288 217 4289
refl 4282
law 4291
subst 4285 4281 4206 4290 4292
+ 114 8
+ 5 115
= 4294 4295
spec 3387 1 3388
spec 4296 3887 4297
subst 4280 4282 4207 4293 4298
+ 217 13
+ 99 4300
+ 355 4273
+ 114 4302
= 4303 115
= 4302 1
+ 1 3861
+ 5 3862
= 4307 8
refl 4306
law 4309
subst 4308 3861 3887 4036 4310
spec 4234 5 4240
subst 4305 4306 4276 4311 4312
refl 4301
law 4314
subst 4304 4300 4276 4313 4315
+ 4272 1
+ 114 4032
= 4317 4318
+ 3861 1
= 4320 3383
all 4321
spec 23 99 824
spec 4322 217 4323
spec 4319 13 4324
subst 4275 4301 4277 4316 4325
subst 4275 4277 4207 4299 4326
+ 4205 8
+ 4272 18
= 4329 4317
refl 4328
law 4331
subst 4330 8 13 3664 4332
+ 1 18
= 4200 4334
refl 4197
law 4336
subst 4335 4185 4205 4228 4337
subst 4204 4328 4271 4333 4338
subst 4204 4271 4207 4327 4339
subst 4204 4207 4208 4270 4340
subst 4203 100 17 3877 4341
subst 4201 3861 114 3867 4342
mp 4198 4199 4343
intro 4344
mp 4196 824 4345
intro 4346
gen 4347
mp 103 824 4348
intro 4349
dne 4350
mp 4190 824 4351
intro 4352
gen 4353
mp 118 824 4354
intro 4355
dne 4356
intro 4357
intro 4358
gen 4359
gen 4360
gen 4361
gen 4362
mp 132 4184 4363
intro 4364
= 115 17
imp 4366 76
all 4367
imp 4368 76
= 3384 99
imp 4370 76
all 4371
imp 4372 76
= 4294 17
spec 4371 8 824
+ 217 18
= 4376 1
= 4376 13
= 1 114
+ 217 17
= 1 4380
refl 3371
law 4382
subst 4381 3371 99 824 4383
refl 99
law 4385
subst 4379 99 3371 4384 4386
+ 1 3890
+ 3371 1
+ 4380 5
= 1 4390
= 4390 1
+ 3890 1
+ 17 217
+ 4394 5
= 4395 1
+ 5 2730
spec 32 114 4217
+ 17 3861
= 4399 25
= 3384 2735
spec 15 114 824
spec 4401 1 4402
refl 4295
law 4404
subst 4400 115 2730 4403 4405
+ 4394 1
+ 17 3384
= 4407 4408
spec 4251 114 4252
spec 4409 1 4410
subst 4396 4295 4397 4406 4411
subst 4396 4397 4388 4398 4412
= 4390 13
spec 4401 5 4402
refl 4389
law 4416
subst 4414 3371 3890 4415 4417
subst 4392 4393 4388 4413 4418
subst 4391 4389 4388 4419 4417
+ 114 13
+ 217 4273
= 4422 1
+ 5 4380
= 4424 8
refl 4263
law 4426
subst 4425 3371 3890 4415 4427
all 4234
spec 34 114 824
spec 4429 1 4430
spec 3386 5 4431
subst 4423 4263 4388 4428 4432
= 4376 3384
refl 4294
law 4435
subst 4434 8 13 3664 4436
subst 4377 4421 4388 4433 4437
subst 4377 4388 4389 4420 4438
subst 4378 3371 99 4387 4439
subst 4377 100 17 3877 4440
mp 4374 4375 4441
intro 4442
mp 4373 824 4443
intro 4444
gen 4445
mp 103 824 4446
intro 4447
dne 4448
mp 4369 824 4449
intro 4450
gen 4451
mp 103 824 4452
intro 4453
dne 4454
intro 4455
intro 4456
gen 4457
gen 4458
gen 4459
mp 113 4365 4460
intro 4461
= 3402 1
spec 93 0 824
= 3480 1
subst 4465 5 1 824 3650
mp 4463 4464 4466
intro 4467
intro 4468
gen 4469
gen 4470
mp 98 4462 4471
intro 4472
= 3394 163
spec 87 333 824
= 1 6
subst 4476 163 408 3416 3619
subst 3399 408 163 4477 3396
mp 4474 4475 4478
intro 4479
gen 4480
mp 90 4473 4481
intro 4482
spec 82 1 824
mp 3 4484 3304
intro 4485
gen 4486
mp 85 4483 4487
intro 4488
= 3400 1
spec 77 0 824
mp 4490 4491 3406
intro 4492
gen 4493
mp 80 4489 4494
intro 4495
+ 99 17
* 4497 5
= 4498 1
* 1 18
* 5 4497
= 4501 1
+ 3992 57
+ 3853 3896
= 4504 1
+ 63 57
+ 135 3896
+ 135 1
= 4507 4508
spec 59 1 824
spec 58 5 4510
refl 4506
law 4512
subst 4509 57 52 4511 4513
+ 1 3896
= 4504 4515
spec 58 17 4510
refl 4503
law 4518
subst 4516 3992 63 4517 4519
subst 4505 4506 70 4514 4520
* 5 100
+ 3853 52
= 4522 4523
spec 67 1 824
spec 66 17 4525
spec 4524 5 4526
subst 4502 4503 70 4521 4527
* 4497 1
* 1 4497
= 4529 4530
spec 59 18 824
spec 4531 1 4532
subst 4499 4500 70 4528 4533
gen 4534
gen 4535
gen 4536
mp 74 4496 4537
intro 4538
* 17 3630
* 17 163
+ 62 4541
= 4540 4542
imp 65 4543
all 4544
* 5 3400
* 5 0
+ 52 4547
= 4546 4548
ind 65
* 17 3402
= 4551 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4555 4556
* 17 0
= 1 4558
mul0 5
law 4560
refl 4547
law 4562
subst 4559 4547 0 4561 4563
refl 4554
law 4565
subst 4557 0 4547 4564 4566
= 1 4555
add0 52
law 4569
subst 4568 4554 52 4570 4566
subst 4553 4554 4548 4567 4571
= 4551 63
refl 4546
law 4574
subst 4573 3400 1 3406 4575
subst 4552 52 4548 4572 4576
mp 4549 4550 4577
* 99 3644
= 4579 1
* 17 9
s 18
* 99 4582
= 4583 1
+ 61 17
* 99 18
+ 4586 99
= 4587 1
+ 64 17
* 99 17
+ 4590 135
+ 4591 99
= 4592 1
+ 63 17
+ 62 4594
+ 135 99
+ 4590 4596
+ 4590 1
= 4597 4598
* 99 6
= 1 4600
mulS 17 1
law 4602
refl 4541
law 4604
subst 4601 4541 4594 4603 4605
refl 4595
law 4607
subst 4599 4594 4541 4606 4608
+ 4591 1
+ 4590 4508
= 4610 4611
* 114 99
+ 4613 5
+ 4614 1
+ 4613 8
= 4615 4616
all 4617
spec 23 62 824
spec 4618 63 4619
spec 4612 17 4620
subst 4593 4595 4542 4609 4621
= 4587 2731
refl 4585
law 4624
subst 4623 61 64 824 4625
subst 4588 4589 4542 4622 4626
mulS 17 8
law 4628
subst 4584 4585 4542 4627 4629
= 4579 4000
addS 5 1
law 4632
refl 4540
law 4634
subst 4631 3630 9 4633 4635
subst 4580 4581 4542 4630 4636
intro 4637
gen 4638
mp 4545 4578 4639
gen 4640
gen 4641
mp 68 4539 4642
intro 4643
* 5 163
= 4645 2051
imp 58 4646
all 4647
* 1 0
= 4649 48
ind 58
= 4547 1
* 0 5
= 1 4653
spec 49 1 824
refl 48
law 4656
subst 4654 48 0 4655 4657
mul0 1
law 4659
subst 4652 0 48 4658 4660
mp 4650 4651 4661
* 17 6
= 4663 1
+ 52 5
+ 62 17
= 4666 1
+ 57 5
* 6 17
= 1 4669
spec 55 1 824
spec 54 5 4671
refl 2051
law 4673
subst 4670 2051 4668 4672 4674
= 4666 42
refl 4665
law 4677
subst 4676 52 57 824 4678
subst 4667 4668 2051 4675 4679
mulS 5 1
law 4681
subst 4664 4665 2051 4680 4682
intro 4683
gen 4684
mp 4648 4662 4685
gen 4686
mp 60 4644 4687
intro 4688
* 6 163
+ 4645 163
= 4690 4691
imp 54 4692
all 4693
+ 4649 0
= 2211 4695
ind 54
= 2215 1
= 0 1
+ 4547 0
= 1 4700
add0 4649
law 4702
refl 4695
law 4704
subst 4701 4695 4649 4703 4705
= 1 4547
refl 4649
law 4708
subst 4707 4649 0 4660 4709
subst 4699 4649 4695 4706 4710
subst 4698 0 4695 4711 2219
mp 4696 4697 4712
* 146 6
= 4714 1
* 146 5
+ 4716 146
= 4717 1
+ 53 6
+ 62 5
+ 4720 146
= 4721 1
+ 53 5
s 4723
+ 4720 17
s 4725
= 4726 1
+ 4665 1
s 4728
+ 4666 5
s 4730
= 4731 1
+ 4665 163
+ 4666 6
= 4734 3632
= 1 4663
refl 4645
law 4737
subst 4736 4645 4665 4682 4738
refl 4733
law 4740
subst 4735 4665 4645 4739 4741
= 1 4734
addS 4665 1
law 4744
subst 4743 4733 4729 4745 4741
subst 4732 4733 4691 4742 4746
= 4726 163
+ 4720 1
+ 4556 5
= 4749 4750
+ 4590 5
+ 4752 1
+ 4598 5
= 4753 4754
all 4755
spec 29 52 824
spec 4756 1 4757
spec 4751 5 4758
refl 4724
law 4760
subst 4748 4723 4728 4759 4761
subst 4727 4729 4691 4747 4762
addS 53 5
law 4764
subst 4722 4724 4691 4763 4765
= 4717 3636
subst 4767 51 53 824 2362
subst 4718 4719 4691 4766 4768
mulS 6 1
law 4770
subst 4715 2360 4691 4769 4771
intro 4772
gen 4773
mp 4694 4713 4774
gen 4775
mp 56 4689 4776
intro 4777
* 0 163
= 4779 0
imp 49 4780
all 4781
* 0 0
= 4783 0
ind 49
mul0 0
law 4786
mp 4784 4785 4787
* 0 6
= 4789 1
+ 48 0
+ 4653 0
= 4792 1
add0 48
law 4794
subst 4793 48 0 824 4795
mulS 0 1
law 4797
subst 4790 4791 0 4796 4798
intro 4799
gen 4800
mp 4782 4788 4801
mp 50 4778 4802
intro 4803
= 100 25
imp 4805 1349
= 115 8
= 114 5
imp 4807 4808
all 4809
spec 40 17 824
spec 4810 5 4811
spec 4806 1 4812
= 122 1
= 3747 1
spec 14 5 3395
subst 4815 13 8 4816 824
subst 4814 42 8 4817 3790
mp 36 4813 4818
intro 4819
gen 4820
gen 4821
gen 4822
mp 47 4804 4823
intro 4824
+ 17 163
= 4826 3630
imp 4827 37
imp 38 4828
all 4829
= 3402 3400
imp 4831 91
ind 38
subst 4465 3400 1 3406 824
subst 583 3402 1 4834 3653
intro 4835
mp 4832 4833 4836
= 3742 9
inj 25 8
law 4839
+ 99 6
= 4841 1
subst 4842 3630 9 4633 824
= 1 4841
addS 17 1
law 4845
refl 4826
law 4847
subst 4844 4826 3742 4846 4848
subst 3745 4826 9 4843 4849
mp 4838 4840 4850
mp 36 824 4851
intro 4852
intro 4853
gen 4854
mp 4830 4837 4855
gen 4856
gen 4857
mp 41 4825 4858
intro 4859
+ 99 18
= 4861 1
+ 4497 5
= 4863 1
+ 4273 1
+ 17 99
+ 4866 1
+ 17 100
= 4867 4868
spec 4251 17 4252
spec 4869 1 4870
= 4863 13
spec 3758 5 3759
refl 19
law 4874
subst 4872 18 4273 4873 4875
subst 4864 4865 31 4871 4876
= 1 4863
+ 4497 1
+ 99 25
= 4879 4880
= 4389 4294
all 4882
spec 23 17 824
spec 4883 5 4884
spec 4881 1 4885
subst 4878 19 20 4886 4875
subst 4862 19 31 4877 4887
gen 4888
gen 4889
gen 4890
mp 35 4860 4891
intro 4892
+ 17 13
+ 122 17
= 1 4895
spec 4883 1 4884
spec 4250 5 4897
refl 26
law 4899
subst 4896 26 4894 4898 4900
= 4861 100
refl 20
law 4903
subst 4902 8 13 3664 4904
subst 4862 4894 26 4901 4905
subst 4864 20 26 4906 4886
gen 4907
gen 4908
gen 4909
mp 30 4893 4910
intro 4911
+ 18 163
+ 17 3630
= 4913 4914
imp 21 4915
all 4916
+ 8 0
+ 5 3400
= 4918 4919
ind 21
+ 18 0
= 4922 1
= 18 25
= 1 3402
refl 3400
law 4926
subst 4925 3400 1 3406 4927
refl 8
law 4929
subst 4924 1 3400 4928 4930
add0 8
law 4932
subst 4923 8 4919 4931 4933
mp 4920 4921 4934
+ 4497 6
= 4936 1
s 19
s 4863
= 4939 1
s 20
s 4861
= 4942 1
+ 17 9
+ 99 4582
= 4945 100
= 1 3644
subst 4947 3630 9 4633 3711
refl 4944
law 4949
subst 4946 9 3630 4948 4950
= 1 4945
addS 17 8
law 4953
subst 4952 4944 4941 4954 4950
subst 4943 4944 4914 4951 4955
= 4939 163
refl 4938
law 4958
subst 4957 19 20 824 4959
subst 4940 4941 4914 4956 4960
addS 18 1
law 4962
subst 4937 4938 4914 4961 4963
intro 4964
gen 4965
mp 4917 4935 4966
gen 4967
gen 4968
mp 24 4912 4969
intro 4970
+ 163 5
= 3630 4972
imp 14 4973
all 4974
= 3400 2
ind 14
subst 4463 1 2 3307 3406
mp 4976 4977 4978
= 4582 1
s 13
+ 6 17
= 1 4982
spec 11 1 824
spec 10 5 4984
refl 4972
law 4986
subst 4983 4972 4981 4985 4987
= 4582 163
refl 9
law 4990
subst 4989 8 13 824 4991
subst 4980 4981 4972 4988 4992
subst 3645 9 4972 4993 4633
intro 4994
gen 4995
mp 4975 4979 4996
gen 4997
mp 16 4971 4998
intro 4999
+ 6 163
s 3630
= 5001 5002
imp 10 5003
all 5004
+ 163 0
= 5006 3401
ind 10
+ 6 0
= 5009 1
subst 3594 1 3400 4928 3619
add0 163
law 5012
subst 5010 163 3401 5011 5013
mp 5007 5008 5014
+ 146 6
= 5016 1
s 7
s 3646
= 5019 1
s 9
s 4582
= 5022 163
refl 5021
law 5024
subst 5023 9 3630 4948 5025
= 5019 163
refl 5018
law 5028
subst 5027 7 9 824 5029
subst 5020 5021 5002 5026 5030
addS 6 1
law 5032
subst 5017 5018 5002 5031 5033
intro 5034
gen 5035
mp 5005 5015 5036
gen 5037
mp 12 5000 5038
intro 5039
+ 0 163
= 5041 163
imp 3 5042
all 5043
+ 0 0
= 5045 0
ind 3
add0 0
law 5048
mp 5046 5047 5049
+ 0 6
= 5051 1
s 2
s 854
= 5054 163
refl 5053
law 5056
subst 5055 2 1 824 5057
addS 0 1
law 5059
subst 5052 5053 163 5058 5060
intro 5061
gen 5062
mp 5044 5050 5063
mp 4 5040 5064"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((0 + n5) = ((n0 + 0) * n2)) → False)) → False) → ((0 + n3) = ((n0 + 0) * n2))) → ((((∀ n5 : Nat, (((((n0 + 0) * n2) + n5) = 0) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n0 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((∃ n5 : Nat, ((0 + n5) = ((n0 + 0) * n2))) → ((0 + n3) = ((n0 + 0) * n2))) ∧ ((∃ n5 : Nat, ((((n0 + 0) * n2) + n5) = 0)) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (n3 = (n0 * n4)))))))))) :=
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
