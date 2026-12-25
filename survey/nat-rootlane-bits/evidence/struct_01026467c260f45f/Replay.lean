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
= 2 0
v n2
v n3
s 5
= 4 6
imp 3 7
v n0
+ 1 9
= 10 2
bot
imp 11 12
all 13
imp 14 12
+ 6 9
= 16 2
imp 17 12
all 18
imp 19 12
* 2 9
+ 21 5
v n4
s 23
= 22 24
imp 25 12
all 26
imp 27 12
imp 28 12
imp 20 29
imp 30 12
imp 15 31
imp 32 12
imp 8 33
imp 34 12
v n1
= 36 5
imp 3 37
s 4
+ 39 9
= 40 2
imp 41 12
all 42
imp 43 12
+ 21 4
= 45 23
imp 46 12
all 47
imp 48 12
imp 49 12
imp 44 50
imp 51 12
imp 15 52
imp 53 12
imp 38 54
imp 55 12
+ 4 9
= 57 1
imp 58 12
all 59
imp 60 12
+ 36 9
= 62 1
imp 61 63
= 10 4
imp 65 12
all 66
imp 67 12
= 9 0
imp 68 69
imp 70 12
imp 64 71
imp 72 12
= 4 9
imp 73 74
imp 56 75
imp 35 76
all 77
all 78
all 79
all 80"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 165 108
imp 377 80
all 378
imp 379 80
= 7 108
imp 381 80
all 382
imp 383 80
imp 384 100
imp 380 385
imp 311 386
all 387
all 388
all 389
+ 108 275
+ 17 278
= 391 392
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
= 287 392
imp 400 80
all 401
imp 402 80
imp 403 80
all 404
imp 405 80
imp 399 406
imp 295 407
all 408
all 409
all 410
all 411
imp 216 193
all 413
= 212 6
imp 415 80
all 416
imp 417 80
all 418
s 108
= 7 420
imp 421 80
all 422
imp 423 80
* 420 1
+ 425 5
= 426 17
imp 427 80
all 428
imp 429 80
imp 430 80
imp 424 431
imp 432 80
imp 433 80
all 434
imp 435 80
all 436
all 437
+ 66 1
= 439 108
imp 440 80
imp 384 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 446 80
all 447
imp 448 80
imp 216 449
all 450
all 451
= 17 0
= 5 0
imp 453 454
= 212 108
imp 456 80
all 457
imp 458 80
= 7 123
imp 460 80
all 461
imp 462 80
* 108 17
+ 464 1
= 465 123
imp 466 80
imp 463 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 459 472
imp 473 80
imp 455 474
imp 475 80
imp 443 476
all 477
all 478
all 479
all 480
imp 454 187
= 212 17
imp 483 80
all 484
imp 485 80
imp 486 446
imp 487 80
imp 482 488
imp 489 80
imp 490 80
all 491
imp 492 80
all 493
all 494
s 123
+ 496 1
s 274
= 497 498
imp 499 80
all 500
imp 501 80
* 496 5
+ 503 108
= 504 274
* 496 1
+ 506 17
= 507 274
imp 508 200
imp 505 509
imp 502 510
all 511
all 512
all 513
all 514
all 515
all 516
+ 420 1
= 518 274
imp 519 80
all 520
imp 521 80
* 123 108
+ 523 17
= 524 274
imp 525 80
imp 522 526
imp 527 80
= 7 274
imp 529 80
all 530
imp 531 80
+ 301 1
= 533 274
imp 534 80
imp 532 535
imp 536 80
= 108 5
= 17 1
imp 539 80
imp 538 540
imp 541 80
imp 537 542
imp 528 543
all 544
all 545
all 546
all 547
all 548
all 549
= 1 108
imp 453 551
+ 238 5
= 553 123
imp 554 80
all 555
imp 556 80
imp 557 80
imp 384 558
imp 559 80
imp 459 560
imp 561 80
imp 552 562
imp 563 80
imp 564 443
imp 476 565
imp 459 566
all 567
all 568
all 569
all 570
imp 564 440
imp 476 572
all 573
all 574
all 575
all 576
= 1 17
imp 454 578
+ 67 5
= 580 108
imp 581 80
all 582
imp 583 80
imp 584 80
imp 363 585
imp 586 80
imp 486 587
imp 588 80
imp 579 589
imp 590 80
+ 123 238
= 261 592
imp 593 80
all 594
imp 595 80
imp 596 80
all 597
imp 598 80
imp 591 599
all 600
all 601
all 602
+ 17 238
= 261 604
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
all 611
all 612
* 0 5
+ 108 614
+ 17 48
= 615 616
imp 617 80
all 618
imp 619 80
imp 620 80
all 621
imp 622 80
imp 623 100
imp 100 623
imp 625 80
imp 624 626
imp 627 80
all 628
all 629
= 123 0
= 5 108
imp 631 632
= 212 274
imp 634 80
all 635
imp 636 80
= 165 274
imp 638 80
all 639
imp 640 80
+ 278 17
= 642 123
imp 643 80
all 644
imp 645 80
imp 646 80
imp 641 647
imp 648 80
imp 637 649
imp 650 80
imp 633 651
imp 652 80
imp 631 578
+ 278 5
= 655 108
imp 656 80
all 657
imp 658 80
imp 659 80
imp 532 660
imp 661 80
imp 637 662
imp 663 80
imp 654 664
imp 665 80
v n6
* 667 5
+ 274 668
* 667 1
+ 123 670
= 669 671
imp 672 80
all 673
imp 674 80
imp 675 80
all 676
imp 677 80
imp 678 100
imp 100 678
imp 680 80
imp 679 681
imp 682 80
imp 666 683
imp 653 684
all 685
all 686
all 687
all 688
all 689
imp 443 564
all 691
all 692
all 693
all 694
imp 169 104
all 696
all 697
+ 129 275
+ 333 278
= 699 700
imp 701 80
all 702
imp 703 80
imp 704 80
all 705
imp 706 80
imp 295 707
all 708
all 709
all 710
all 711
+ 17 66
+ 0 67
= 713 714
imp 715 80
all 716
imp 717 80
imp 718 80
all 719
imp 720 80
all 721
= 25 108
imp 723 80
all 724
imp 725 80
imp 726 197
imp 113 187
imp 728 80
imp 727 729
imp 730 80
imp 731 728
all 732
all 733
all 734
imp 731 727
all 736
all 737
all 738
imp 454 80
hyp
= 108 1
= 1 5
= 25 51
imp 744 80
all 745
imp 746 80
= 8 51
imp 747 748
imp 486 187
imp 750 80
imp 749 751
imp 752 80
= 109 51
imp 754 80
all 755
imp 756 80
imp 757 744
imp 459 187
imp 759 80
imp 758 760
imp 761 80
imp 762 759
imp 753 750
all 764
spec 734 51 741
spec 765 5 766
spec 763 1 767
mp 753 768 741
= 51 5
= 51 1
imp 771 216
spec 106 51 741
spec 772 5 773
= 8 108
imp 775 80
all 776
imp 777 80
imp 778 539
imp 117 779
spec 210 5 741
spec 780 51 781
s 51
= 165 783
imp 784 80
all 785
imp 786 80
= 518 6
imp 788 80
all 789
imp 790 80
imp 791 117
spec 697 5 741
spec 792 51 793
* 783 1
+ 795 17
= 796 123
imp 797 80
all 798
imp 799 80
imp 800 80
imp 787 801
= 212 783
imp 803 80
all 804
imp 805 80
= 783 0
imp 807 632
imp 802 80
imp 806 809
imp 810 80
imp 808 811
mp 810 741 741
intro 813
intro 814
mp 812 741 815
intro 816
dne 817
spec 418 51 741
mp 806 818 819
mp 787 741 741
intro 821
intro 822
mp 802 820 823
intro 824
dne 825
mp 787 794 826
mp 747 782 827
= 0 5
imp 829 80
= 2 17
imp 831 80
all 832
imp 833 80
= 0 1
imp 835 80
imp 836 216
imp 93 837
spec 206 0 741
spec 838 5 839
spec 93 5 741
mp 834 840 841
refl 0
law 843
subst 187 0 5 741 844
mp 454 741 845
intro 846
mp 830 842 847
mp 486 828 848
refl 5
law 850
subst 578 5 51 849 851
mp 770 774 852
mp 486 769 853
refl 1
law 855
subst 743 1 0 854 856
* 783 5
+ 498 858
+ 0 795
= 859 860
imp 861 80
all 862
imp 863 80
imp 864 80
all 865
imp 866 80
imp 867 453
imp 453 867
imp 869 80
imp 868 870
= 0 0
imp 807 872
+ 795 0
= 874 0
imp 875 80
all 876
imp 877 80
imp 878 80
imp 806 879
imp 880 80
imp 806 881
imp 882 80
imp 873 883
imp 884 80
= 17 420
imp 807 886
= 518 783
imp 888 80
all 889
imp 890 80
+ 795 108
= 892 496
imp 893 80
all 894
imp 895 80
imp 896 80
imp 891 897
imp 898 80
imp 806 899
imp 900 80
imp 887 901
imp 902 80
= 108 496
imp 807 904
= 497 783
imp 906 80
all 907
imp 908 80
+ 795 123
= 910 498
imp 911 80
all 912
imp 913 80
imp 914 80
imp 909 915
imp 916 80
imp 806 917
imp 918 80
imp 905 919
imp 920 80
imp 807 187
= 7 783
imp 923 80
all 924
imp 925 80
+ 795 5
= 927 0
imp 928 80
all 929
imp 930 80
imp 931 80
imp 926 932
imp 933 80
imp 806 934
imp 935 80
imp 922 936
imp 937 80
s 667
+ 939 858
= 940 860
imp 941 80
all 942
imp 943 80
imp 944 80
all 945
imp 946 80
imp 947 742
imp 742 947
imp 949 80
imp 948 950
imp 951 80
imp 938 952
imp 921 953
= 5 498
imp 807 955
= 796 939
imp 957 80
all 958
imp 959 80
imp 960 80
imp 787 961
imp 962 80
imp 806 963
imp 964 80
imp 956 965
imp 966 80
v n7
s 968
+ 969 858
= 970 860
imp 971 80
all 972
imp 973 80
imp 974 80
all 975
imp 976 80
imp 977 100
imp 100 977
imp 979 80
imp 978 980
imp 981 80
imp 938 982
imp 967 983
all 984
= 5 939
imp 807 986
= 796 969
imp 988 80
all 989
imp 990 80
imp 991 80
imp 787 992
imp 993 80
imp 806 994
imp 995 80
imp 987 996
imp 997 80
imp 807 578
= 927 108
imp 1000 80
all 1001
imp 1002 80
imp 1003 80
imp 926 1004
imp 1005 80
imp 806 1006
imp 1007 80
imp 999 1008
imp 1009 80
v n8
s 1011
+ 1012 858
+ 123 795
= 1013 1014
imp 1015 80
all 1016
imp 1017 80
imp 1018 80
all 1019
imp 1020 80
imp 1021 100
imp 100 1021
imp 1023 80
imp 1022 1024
imp 1025 80
imp 1010 1026
imp 998 1027
all 1028
all 1029
imp 812 80
+ 274 858
= 1032 1014
imp 1033 80
all 1034
imp 1035 80
imp 1036 80
all 1037
imp 1038 80
imp 1039 100
imp 100 1039
imp 1041 80
imp 1040 1042
imp 1043 80
imp 1010 1044
imp 1031 1045
all 1046
all 1047
all 1048
spec 689 783 741
spec 1049 420 1050
spec 1030 0 1051
spec 985 17 1052
spec 954 0 1053
mp 903 1054 741
* 783 0
+ 1056 0
= 1057 0
imp 1058 80
imp 806 1059
imp 1060 80
+ 1056 1
= 1062 0
imp 1063 80
imp 926 1064
imp 1065 80
imp 1066 938
+ 858 1
= 1068 0
imp 1069 80
imp 926 1070
imp 1071 80
imp 1072 938
all 1073
= 439 0
imp 1075 80
imp 384 1076
imp 1077 80
imp 453 187
= 553 0
imp 1080 80
all 1081
imp 1082 80
imp 1083 80
imp 384 1084
imp 1085 80
imp 459 1086
imp 1087 80
imp 1079 1088
imp 1089 80
imp 1078 1090
all 1091
all 1092
spec 694 0 741
spec 1093 783 1094
spec 1074 0 1095
spec 1067 0 1096
= 2 51
imp 1098 80
all 1099
imp 1100 80
imp 93 418
spec 171 0 741
spec 1102 51 1103
spec 93 51 741
mp 1101 1104 1105
mp 806 741 1106
= 1057 1
+ 0 0
add0 0
law 1110
+ 1 0
= 1057 1112
= 1056 1
+ 51 51
* 1115 0
mul0 1115
law 1117
* 1 0
= 1056 1119
= 1 1115
= 1115 1
+ 51 0
s 1123
= 1124 189
add0 51
law 1126
refl 1124
law 1128
subst 1125 1123 51 1127 1129
addS 51 0
law 1131
subst 1122 1124 783 1130 1132
refl 1115
law 1134
subst 1121 1115 783 1133 1135
refl 1056
law 1137
subst 1120 783 1115 1136 1138
subst 1114 1116 0 1118 1139
refl 1057
law 1141
subst 1113 1056 0 1140 1142
subst 1108 1109 0 1111 1143
mp 1058 1107 1144
intro 1145
mp 1061 1097 1146
mp 885 1055 1147
mp 868 741 741
intro 1149
intro 1150
mp 871 1148 1151
intro 1152
dne 1153
+ 783 858
= 1155 860
imp 1156 80
all 1157
imp 1158 80
imp 1159 80
all 1160
imp 1161 80
+ 783 795
= 859 1163
imp 1164 80
all 1165
imp 1166 80
imp 1167 80
all 1168
imp 1169 80
= 940 1163
imp 1171 80
all 1172
imp 1173 80
imp 1174 80
all 1175
imp 1176 80
+ 17 795
= 1155 1178
imp 1179 80
all 1180
imp 1181 80
imp 1182 80
all 1183
imp 1184 80
= 940 1178
imp 1186 80
all 1187
imp 1188 80
imp 1189 80
all 1190
imp 1191 80
imp 1185 1192
imp 1177 1193
+ 108 795
= 970 1195
imp 1196 80
all 1197
imp 1198 80
imp 1199 80
all 1200
imp 1201 80
+ 108 858
= 1203 1178
imp 1204 80
all 1205
imp 1206 80
imp 1207 80
all 1208
imp 1209 80
= 970 1178
imp 1211 80
all 1212
imp 1213 80
imp 1214 80
all 1215
imp 1216 80
imp 1210 1217
imp 1202 1218
all 1219
+ 123 858
= 1221 1195
imp 1222 80
all 1223
imp 1224 80
imp 1225 80
all 1226
imp 1227 80
= 1221 1178
imp 1229 80
all 1230
imp 1231 80
imp 1232 80
all 1233
imp 1234 80
imp 1210 1235
imp 1228 1236
all 1237
all 1238
spec 411 783 741
spec 1239 420 1240
spec 1220 783 1241
spec 1194 0 1242
+ 5 51
+ 1 51
= 1245 783
= 1 783
refl 783
law 1248
subst 1247 783 1115 1136 1249
subst 1246 51 5 852 1250
+ 17 858
+ 123 51
+ 1253 795
= 1252 1254
imp 1255 80
all 1256
imp 1257 80
imp 1258 80
all 1259
imp 1260 80
+ 108 51
= 1253 1
+ 51 108
= 1 496
= 496 1
+ 1 123
= 124 1267
spec 15 108 741
spec 1268 51 1269
= 1 1253
+ 108 0
s 1272
+ 123 0
s 1274
= 1275 189
add0 108
law 1277
refl 1273
law 1279
subst 1276 1272 108 1278 1280
addS 108 0
law 1282
subst 1263 1273 420 1281 1283
refl 1262
law 1285
subst 1271 1262 420 1284 1286
subst 1266 1262 1264 1270 1287
refl 420
law 1289
subst 1265 420 1264 1288 1290
subst 1263 1264 420 1291 1270
= 1032 1195
imp 1293 80
all 1294
imp 1295 80
imp 1296 80
all 1297
imp 1298 80
+ 667 858
= 1300 1014
imp 1301 80
all 1302
imp 1303 80
imp 1304 80
all 1305
imp 1306 80
+ 667 17
+ 1308 858
+ 129 795
= 1309 1310
imp 1311 80
all 1312
imp 1313 80
imp 1314 80
all 1315
imp 1316 80
imp 1307 1317
+ 968 858
= 1319 1195
imp 1320 80
all 1321
imp 1322 80
imp 1323 80
all 1324
imp 1325 80
+ 968 17
+ 1327 858
+ 333 795
= 1328 1329
imp 1330 80
all 1331
imp 1332 80
imp 1333 80
all 1334
imp 1335 80
imp 1326 1336
all 1337
+ 129 858
= 1339 1329
imp 1340 80
all 1341
imp 1342 80
imp 1343 80
all 1344
imp 1345 80
imp 1228 1346
all 1347
all 1348
spec 711 783 741
spec 1349 108 1350
spec 1338 5 1351
spec 1318 51 1352
= 5 5
imp 1299 1354
imp 1354 1299
imp 1356 80
imp 1355 1357
imp 807 1354
= 796 17
imp 1360 80
all 1361
imp 1362 80
imp 1363 80
imp 787 1364
imp 1365 80
imp 806 1366
imp 1367 80
imp 1359 1368
imp 1369 80
= 17 123
imp 807 1371
= 892 274
imp 1373 80
all 1374
imp 1375 80
imp 1376 80
imp 891 1377
imp 1378 80
imp 806 1379
imp 1380 80
imp 1372 1381
imp 1382 80
imp 1307 539
imp 539 1307
imp 1385 80
imp 1384 1386
imp 1387 80
imp 1010 1388
imp 1383 1389
= 5 274
imp 807 1391
= 796 667
imp 1393 80
all 1394
imp 1395 80
imp 1396 80
imp 787 1397
imp 1398 80
imp 806 1399
imp 1400 80
imp 1392 1401
imp 1402 80
imp 807 551
= 927 123
imp 1405 80
all 1406
imp 1407 80
imp 1408 80
imp 926 1409
imp 1410 80
imp 806 1411
imp 1412 80
imp 1404 1413
imp 1414 80
+ 274 795
= 1319 1416
imp 1417 80
all 1418
imp 1419 80
imp 1420 80
all 1421
imp 1422 80
imp 1423 100
imp 100 1423
imp 1425 80
imp 1424 1426
imp 1427 80
imp 1415 1428
imp 1403 1429
all 1430
= 5 667
imp 807 1432
= 796 968
imp 1434 80
all 1435
imp 1436 80
imp 1437 80
imp 787 1438
imp 1439 80
imp 806 1440
imp 1441 80
imp 1433 1442
imp 1443 80
+ 1011 858
= 1445 1014
imp 1446 80
all 1447
imp 1448 80
imp 1449 80
all 1450
imp 1451 80
imp 1452 100
imp 100 1452
imp 1454 80
imp 1453 1455
imp 1456 80
imp 1010 1457
imp 1444 1458
all 1459
all 1460
spec 1049 108 1050
spec 1461 5 1462
spec 1431 5 1463
spec 1390 5 1464
mp 1031 1465 741
+ 1056 5
= 1467 5
imp 1468 80
imp 787 1469
imp 1470 80
= 1062 17
imp 1472 80
imp 926 1473
imp 1474 80
imp 1475 1010
= 1068 108
imp 1477 80
imp 926 1478
imp 1479 80
imp 1480 1415
all 1481
= 439 123
imp 1483 80
imp 384 1484
imp 1485 80
= 1 123
imp 453 1487
= 553 274
imp 1489 80
all 1490
imp 1491 80
imp 1492 80
imp 384 1493
imp 1494 80
imp 459 1495
imp 1496 80
imp 1488 1497
imp 1498 80
imp 1486 1499
all 1500
all 1501
spec 694 5 741
spec 1502 783 1503
spec 1482 0 1504
spec 1476 5 1505
imp 117 791
spec 171 5 741
spec 1507 51 1508
mp 747 1509 827
mp 787 741 1510
+ 1056 17
= 1512 1
+ 0 5
spec 3 5 741
= 1512 42
refl 1467
law 1517
subst 1516 1056 0 1140 1518
subst 1513 1514 5 1515 1519
mp 1468 1511 1520
intro 1521
mp 1471 1506 1522
mp 1370 1466 1523
mp 1356 741 741
intro 1525
intro 1526
mp 1358 1524 1527
intro 1528
dne 1529
mp 1354 1530 851
mp 1299 1353 1531
subst 1261 1262 420 1292 1532
subst 1192 1244 783 1251 1533
mp 1170 1243 1534
spec 721 783 741
mp 1162 1535 1536
mp 867 1154 1537
subst 742 0 1 857 1538
mp 539 741 1539
intro 1540
imp 762 758
imp 753 749
all 1543
spec 738 51 741
spec 1544 5 1545
spec 1542 1 1546
mp 753 1547 741
mp 747 1548 827
= 5 13
subst 578 5 0 741 851
= 1 1514
spec 3 1 741
refl 2
law 1554
subst 1552 2 1 1553 1555
subst 1550 0 5 1551 1556
subst 100 8 51 1549 1557
subst 743 1 51 1558 856
+ 51 795
= 859 1560
imp 1561 80
all 1562
imp 1563 80
imp 1564 80
all 1565
imp 1566 80
= 17 51
imp 1567 1568
imp 1568 1567
imp 1570 80
imp 1569 1571
= 51 51
imp 807 1573
+ 783 1
= 1575 783
imp 1576 80
all 1577
imp 1578 80
+ 795 51
= 1580 51
imp 1581 80
all 1582
imp 1583 80
imp 1584 80
imp 1579 1585
imp 1586 80
imp 806 1587
imp 1588 80
imp 1574 1589
imp 1590 80
= 1 51
imp 807 1592
= 927 51
imp 1594 80
all 1595
imp 1596 80
imp 1597 80
imp 926 1598
imp 1599 80
imp 806 1600
imp 1601 80
imp 1593 1602
imp 1603 80
= 940 1560
imp 1605 80
all 1606
imp 1607 80
imp 1608 80
all 1609
imp 1610 80
imp 1611 742
imp 742 1611
imp 1613 80
imp 1612 1614
imp 1615 80
imp 1604 1616
imp 921 1617
= 970 1560
imp 1619 80
all 1620
imp 1621 80
imp 1622 80
all 1623
imp 1624 80
imp 1625 100
imp 100 1625
imp 1627 80
imp 1626 1628
imp 1629 80
imp 1604 1630
imp 967 1631
all 1632
spec 1030 51 1051
spec 1633 17 1634
spec 1618 51 1635
mp 903 1636 741
+ 1056 51
= 1638 51
imp 1639 80
imp 1579 1640
imp 1641 80
= 1062 51
imp 1643 80
imp 926 1644
imp 1645 80
imp 1646 1604
= 1068 51
imp 1648 80
imp 926 1649
imp 1650 80
imp 1651 1604
all 1652
= 439 51
imp 1654 80
imp 384 1655
imp 1656 80
imp 453 1592
= 553 51
imp 1659 80
all 1660
imp 1661 80
imp 1662 80
imp 384 1663
imp 1664 80
imp 459 1665
imp 1666 80
imp 1658 1667
imp 1668 80
imp 1657 1669
all 1670
all 1671
spec 694 51 741
spec 1672 783 1673
spec 1653 0 1674
spec 1647 51 1675
= 212 51
imp 1677 80
all 1678
imp 1679 80
= 1575 6
imp 1681 80
all 1682
imp 1683 80
imp 216 1684
spec 171 51 741
spec 1685 51 1686
spec 88 51 741
mp 1680 1687 1688
mp 1579 741 1689
= 1638 1
+ 0 51
spec 3 51 741
= 1638 1245
refl 1638
law 1695
subst 1694 1056 0 1140 1696
subst 1691 1692 51 1693 1697
mp 1639 1690 1698
intro 1699
mp 1642 1676 1700
mp 1591 1637 1701
mp 1569 741 741
intro 1703
intro 1704
mp 1572 1702 1705
intro 1706
dne 1707
= 1245 51
subst 1709 0 5 1551 1693
subst 1192 1244 51 1710 1533
mp 1567 1708 1711
subst 742 51 1 1559 1712
mp 539 741 1713
intro 1714
mp 740 1541 1715
intro 1716
dne 1717
intro 1718
intro 1719
intro 1720
gen 1721
gen 1722
gen 1723
gen 1724
intro 1725
mp 727 741 741
intro 1727
intro 1728
mp 730 741 1729
intro 1730
dne 1731
mp 726 1732 741
intro 1733
intro 1734
gen 1735
gen 1736
gen 1737
mp 739 1726 1738
intro 1739
mp 728 741 741
intro 1741
intro 1742
mp 730 741 1743
intro 1744
dne 1745
mp 113 1746 741
intro 1747
intro 1748
gen 1749
gen 1750
gen 1751
mp 735 1740 1752
intro 1753
* 5 0
+ 5 1755
+ 0 56
= 1756 1757
imp 1758 80
all 1759
imp 1760 80
spec 719 0 741
+ 1 1119
+ 0 52
= 1763 1764
spec 1759 51 741
= 1756 1
* 5 51
+ 0 1768
= 1 1769
= 1769 1
= 1769 2
spec 53 1 741
refl 1764
law 1774
subst 1772 52 1 1773 1775
subst 1771 2 1 1553 1776
subst 1770 1764 1 1777 1775
add0 1
law 1779
= 1756 8
mul0 1
law 1782
refl 1763
law 1784
subst 1781 1119 0 1783 1785
subst 1767 1112 1 1780 1786
subst 1767 1 1764 1778 1787
mp 1765 1766 1788
intro 1789
mp 1761 1762 1790
intro 1791
gen 1792
mp 722 1754 1793
intro 1794
+ 274 108
+ 1796 668
+ 123 108
+ 1798 670
= 1797 1799
imp 1800 80
all 1801
imp 1802 80
imp 1803 80
all 1804
imp 1805 80
+ 667 123
* 968 5
+ 1807 1808
+ 274 123
* 968 1
+ 1810 1811
= 1809 1812
imp 1813 80
all 1814
imp 1815 80
imp 1816 80
all 1817
imp 1818 80
* 667 17
+ 1796 1820
= 1821 1799
imp 1822 80
all 1823
imp 1824 80
spec 1817 5 741
spec 1823 1 741
= 1821 1
+ 287 17
+ 274 1820
+ 1830 108
= 1831 1
+ 288 17
+ 123 668
+ 1834 108
= 1835 1
* 1 274
+ 1837 277
+ 1798 668
= 1 1839
= 1839 1
+ 277 1837
+ 108 123
* 5 667
+ 1843 1844
= 1845 1
+ 1837 108
+ 17 1847
+ 1844 1
+ 108 1849
+ 1844 109
= 1850 1851
+ 123 8
+ 5 124
= 1853 1854
all 1855
spec 34 17 741
spec 1856 1837 1857
spec 1852 108 1858
+ 108 1837
+ 17 1860
+ 123 1844
+ 108 1862
= 1863 109
spec 1268 1837 1269
refl 1861
law 1866
subst 1864 1860 1847 1865 1867
+ 1843 1
+ 108 124
= 1869 1870
+ 123 5
+ 1872 1
= 1873 1853
all 1874
spec 23 17 741
spec 1875 108 1876
spec 1871 1837 1877
subst 1846 1861 1848 1868 1878
subst 1846 1848 1838 1859 1879
+ 1843 668
= 1881 1869
* 1 667
= 670 1883
spec 63 274 741
spec 1884 1 1885
refl 279
law 1887
subst 1882 278 1837 1886 1888
+ 1 668
= 1839 1890
spec 1268 17 1269
refl 700
law 1893
subst 1891 333 277 1892 1894
subst 1841 279 1842 1889 1895
subst 1841 1842 1838 1880 1896
subst 1840 700 1838 1897 1894
+ 1847 17
+ 1844 123
+ 1900 108
= 1901 1
+ 1837 333
+ 1844 1798
= 1904 1849
refl 1903
law 1906
subst 1905 333 277 1892 1907
+ 1900 1
+ 1844 124
= 1909 1910
* 17 968
+ 1912 5
+ 1913 1
+ 1912 8
= 1914 1915
all 1916
spec 23 1837 741
spec 1917 108 1918
spec 1911 17 1919
subst 1902 1903 1838 1908 1920
+ 1 108
= 1835 1922
= 1834 1
= 1834 124
refl 288
law 1926
subst 1925 278 1837 1886 1927
subst 1924 1860 1847 1865 1928
refl 1833
law 1930
subst 1923 288 1847 1929 1931
subst 1836 1899 1838 1921 1932
subst 1836 1838 700 1898 1933
= 1831 1922
refl 1829
law 1936
subst 1935 287 288 741 1937
subst 1832 1833 700 1934 1938
* 5 274
+ 1940 273
= 1 1831
+ 1940 123
+ 1943 17
* 17 667
+ 1945 274
+ 1946 108
= 1947 1
+ 1940 129
+ 1945 1796
+ 1945 1
= 1950 1951
+ 274 1
+ 1 274
= 1953 1954
spec 15 123 741
spec 1955 17 1956
refl 1949
law 1958
subst 1952 129 273 1957 1959
+ 1946 1
+ 1945 1953
= 1961 1962
* 108 968
+ 1964 5
+ 1965 1
+ 1964 8
= 1966 1967
all 1968
spec 23 1940 741
spec 1969 123 1970
spec 1963 17 1971
subst 1948 1949 1941 1960 1972
= 1830 1
+ 123 1940
spec 1955 1940 1956
= 1830 1953
spec 1884 5 1885
refl 287
law 1979
subst 1977 275 1940 1978 1980
subst 1974 1975 1943 1976 1981
subst 1935 287 1943 1982 1937
subst 1832 1944 1941 1973 1983
subst 1942 1829 1941 1984 1937
+ 273 1940
+ 108 274
+ 1987 1945
= 1988 1
+ 17 1943
+ 108 1951
+ 1945 109
= 1991 1992
spec 1856 1940 1857
spec 1993 123 1994
+ 17 1975
+ 274 1945
+ 108 1997
= 1998 109
refl 1996
law 2000
subst 1999 1975 1943 1976 2001
+ 1987 1
+ 108 1953
= 2003 2004
spec 1875 123 1876
spec 2005 1940 2006
subst 1989 1996 1990 2002 2007
subst 1989 1990 1941 1995 2008
+ 1987 1820
= 2010 2003
refl 276
law 2012
subst 2011 275 1940 1978 2013
+ 1 1820
= 1821 2015
refl 699
law 2017
subst 2016 129 273 1957 2018
subst 1828 276 1986 2014 2019
subst 1828 1986 1941 2009 2020
subst 1828 1941 1829 1985 2021
subst 1828 1829 700 1939 2022
mp 701 1827 2023
intro 2024
mp 1825 1826 2025
intro 2026
mp 1819 741 2027
intro 2028
gen 2029
mp 291 741 2030
intro 2031
dne 2032
mp 1806 741 2033
intro 2034
gen 2035
mp 294 741 2036
intro 2037
dne 2038
intro 2039
gen 2040
gen 2041
gen 2042
gen 2043
mp 712 1795 2044
intro 2045
+ 17 51
+ 2047 1
= 2048 1244
imp 2049 80
all 2050
imp 2051 80
= 1873 18
imp 2053 80
all 2054
imp 2055 80
= 124 17
imp 2057 80
all 2058
imp 2059 80
imp 2056 2060
all 2061
spec 162 5 741
spec 2062 1 2063
spec 160 51 2064
= 165 1244
imp 2066 80
all 2067
imp 2068 80
= 2048 164
imp 2070 80
all 2071
imp 2072 80
+ 1262 1
= 2074 420
imp 2075 80
all 2076
imp 2077 80
= 518 5
imp 2079 80
all 2080
imp 2081 80
= 2074 5
imp 2083 80
all 2084
imp 2085 80
imp 2082 2086
imp 2078 2087
+ 1253 1
= 2089 17
imp 2090 80
all 2091
imp 2092 80
= 2089 5
imp 2094 80
all 2095
imp 2096 80
imp 104 2097
imp 2093 2098
all 2099
spec 121 1244 741
spec 2100 6 2101
spec 2088 1245 2102
= 1244 6
= 2047 1
imp 2105 2086
spec 106 1244 741
spec 2106 6 2107
+ 51 5
= 1 164
= 164 1
= 25 42
spec 15 5 741
spec 2112 51 2113
= 1 2047
+ 5 0
s 2116
+ 17 0
s 2118
= 2119 189
add0 5
law 2121
refl 2117
law 2123
subst 2120 2116 5 2122 2124
addS 5 0
law 2126
subst 2105 2117 6 2125 2127
refl 1244
law 2129
subst 2115 1244 6 2128 2130
subst 2111 1244 2109 2114 2131
refl 6
law 2133
subst 2110 6 2109 2132 2134
subst 2105 2109 6 2135 2114
mp 2104 2108 2136
mp 2073 2103 2137
= 7 1244
imp 2139 80
all 2140
imp 2141 80
= 518 164
imp 2143 80
all 2144
imp 2145 80
imp 182 2082
imp 2146 2147
= 497 17
imp 2149 80
all 2150
imp 2151 80
= 497 5
imp 2153 80
all 2154
imp 2155 80
imp 104 2156
imp 2152 2157
all 2158
spec 121 6 741
spec 2159 189 2160
spec 2148 1245 2161
mp 169 2162 741
= 189 1245
= 6 1
imp 2165 182
spec 106 189 741
spec 2166 1245 2167
= 1 1244
spec 15 1 741
spec 14 51 2170
refl 1245
law 2172
subst 2169 1245 212 2171 2173
= 1244 1
s 1112
= 2117 189
refl 2176
law 2178
subst 2177 1112 1 1780 2179
addS 1 0
law 2181
subst 2175 2176 189 2180 2182
subst 2169 1245 189 2183 2173
subst 2165 1245 212 2171 2184
subst 2165 212 1245 2174 2185
mp 2164 2168 2186
mp 2142 2163 2187
mp 2069 2138 2188
mp 2052 2065 2189
intro 2190
gen 2191
gen 2192
mp 698 2046 2193
intro 2194
= 0 17
imp 216 836
spec 185 0 741
spec 2197 17 2198
= 212 164
imp 2200 80
all 2201
imp 2202 80
imp 182 216
imp 2203 2204
imp 104 216
imp 486 2206
all 2207
spec 121 51 741
spec 2208 189 2209
spec 2205 17 2210
spec 1102 1 1103
spec 93 1 741
mp 93 2212 2213
mp 418 2211 2214
mp 384 741 741
intro 2216
intro 2217
mp 442 741 2218
intro 2219
dne 2220
mp 384 2215 2221
mp 459 2199 2222
refl 17
law 2224
subst 551 17 0 741 2225
mp 2196 2223 2226
intro 2227
dne 2228
intro 2229
mp 552 741 2230
mp 384 741 2221
spec 555 5 741
mp 440 741 741
intro 2234
intro 2235
mp 442 741 2236
intro 2237
dne 2238
mp 440 2233 2239
intro 2240
mp 557 2232 2241
intro 2242
intro 2243
mp 561 2231 2244
intro 2245
intro 2246
gen 2247
gen 2248
gen 2249
gen 2250
mp 695 2195 2251
intro 2252
imp 631 80
+ 108 668
+ 17 670
= 2255 2256
imp 2257 80
all 2258
imp 2259 80
imp 2260 80
all 2261
imp 2262 80
+ 123 1808
+ 17 1811
= 2264 2265
imp 2266 80
all 2267
imp 2268 80
imp 2269 80
all 2270
imp 2271 80
= 518 667
imp 2273 80
all 2274
imp 2275 80
= 7 667
imp 2277 80
all 2278
imp 2279 80
imp 2280 539
imp 2276 2281
imp 2272 2282
* 1011 5
+ 108 2284
* 1011 1
+ 17 2286
= 2285 2287
imp 2288 80
all 2289
imp 2290 80
imp 2291 80
all 2292
imp 2293 80
= 165 968
imp 2295 80
all 2296
imp 2297 80
= 7 968
imp 2299 80
all 2300
imp 2301 80
imp 2302 100
imp 2298 2303
imp 2294 2304
all 2305
spec 389 123 741
spec 2306 5 2307
spec 2283 1 2308
= 669 2256
imp 2310 80
all 2311
imp 2312 80
imp 2313 80
all 2314
imp 2315 80
+ 274 670
= 2255 2317
imp 2318 80
all 2319
imp 2320 80
imp 2321 80
all 2322
imp 2323 80
+ 667 1811
= 2264 2325
imp 2326 80
all 2327
imp 2328 80
imp 2329 80
all 2330
imp 2331 80
+ 667 1808
= 2333 2265
imp 2334 80
all 2335
imp 2336 80
imp 2337 80
all 2338
imp 2339 80
imp 2340 2272
imp 2332 2341
+ 274 2284
+ 108 2286
= 2343 2344
imp 2345 80
all 2346
imp 2347 80
imp 2348 80
all 2349
imp 2350 80
= 2343 2287
imp 2352 80
all 2353
imp 2354 80
imp 2355 80
all 2356
imp 2357 80
imp 2294 2358
imp 2351 2359
all 2360
v n9
* 2362 5
+ 123 2363
* 2362 1
+ 108 2365
= 2364 2366
imp 2367 80
all 2368
imp 2369 80
imp 2370 80
all 2371
imp 2372 80
+ 108 2363
+ 17 2365
= 2374 2375
imp 2376 80
all 2377
imp 2378 80
imp 2379 80
all 2380
imp 2381 80
= 2364 2375
imp 2383 80
all 2384
imp 2385 80
imp 2386 80
all 2387
imp 2388 80
imp 2382 2389
imp 2373 2390
all 2391
all 2392
spec 411 123 741
spec 2393 5 2394
spec 2361 108 2395
spec 2342 1 2396
= 274 0
imp 2398 1487
= 212 667
imp 2400 80
all 2401
imp 2402 80
+ 670 5
= 2404 274
imp 2405 80
all 2406
imp 2407 80
imp 2408 80
imp 2280 2409
imp 2410 80
imp 2403 2411
imp 2412 80
imp 2399 2413
imp 2414 80
+ 17 1808
= 2416 2325
imp 2417 80
all 2418
imp 2419 80
imp 2420 80
all 2421
imp 2422 80
imp 2415 2423
= 1 274
imp 454 2425
= 580 667
imp 2427 80
all 2428
imp 2429 80
imp 2430 80
imp 363 2431
imp 2432 80
imp 486 2433
imp 2434 80
imp 2426 2435
imp 2436 80
+ 968 238
= 261 2438
imp 2439 80
all 2440
imp 2441 80
imp 2442 80
all 2443
imp 2444 80
imp 2437 2445
all 2446
spec 602 108 741
spec 2447 123 2448
spec 2424 5 2449
mp 653 2450 741
mp 2324 2397 2451
= 1834 2256
imp 2453 80
all 2454
imp 2455 80
imp 2456 80
all 2457
imp 2458 80
+ 274 1811
= 2333 2460
imp 2461 80
all 2462
imp 2463 80
imp 2464 80
all 2465
imp 2466 80
+ 274 1808
= 2468 2265
imp 2469 80
all 2470
imp 2471 80
imp 2472 80
all 2473
imp 2474 80
imp 2475 2340
imp 2467 2476
+ 968 2284
= 2478 2344
imp 2479 80
all 2480
imp 2481 80
imp 2482 80
all 2483
imp 2484 80
= 2478 2287
imp 2486 80
all 2487
imp 2488 80
imp 2489 80
all 2490
imp 2491 80
imp 2294 2492
imp 2485 2493
all 2494
spec 2393 108 2394
spec 2495 17 2496
spec 2477 1 2497
mp 678 2498 741
+ 17 668
= 2500 671
imp 2501 80
all 2502
imp 2503 80
imp 2504 80
all 2505
imp 2506 80
+ 108 1808
= 2508 2265
imp 2509 80
all 2510
imp 2511 80
imp 2512 80
all 2513
imp 2514 80
+ 108 1811
= 2416 2516
imp 2517 80
all 2518
imp 2519 80
imp 2520 80
all 2521
imp 2522 80
imp 2515 2523
+ 17 2284
= 2525 2344
imp 2526 80
all 2527
imp 2528 80
imp 2529 80
all 2530
imp 2531 80
imp 2294 2532
all 2533
spec 323 123 741
spec 2534 1 2535
spec 2524 17 2536
imp 2398 551
= 2404 123
imp 2539 80
all 2540
imp 2541 80
imp 2542 80
imp 2280 2543
imp 2544 80
imp 2403 2545
imp 2546 80
imp 2538 2547
imp 2548 80
= 2416 2460
imp 2550 80
all 2551
imp 2552 80
imp 2553 80
all 2554
imp 2555 80
imp 2549 2556
imp 454 1487
= 580 274
imp 2559 80
all 2560
imp 2561 80
imp 2562 80
imp 363 2563
imp 2564 80
imp 486 2565
imp 2566 80
imp 2558 2567
imp 2568 80
+ 667 238
= 261 2570
imp 2571 80
all 2572
imp 2573 80
imp 2574 80
all 2575
imp 2576 80
imp 2569 2577
all 2578
spec 602 17 741
spec 2579 123 2580
spec 2557 1 2581
mp 666 2582 741
mp 2507 2537 2583
mp 2459 2499 2584
mp 2316 2452 2585
mp 2263 2309 2586
mp 650 741 741
intro 2588
intro 2589
mp 652 741 2590
intro 2591
dne 2592
= 0 123
imp 2594 80
= 2 274
imp 2596 80
all 2597
imp 2598 80
spec 838 123 839
spec 93 123 741
mp 2599 2600 2601
subst 187 0 123 741 844
mp 631 741 2603
intro 2604
mp 2595 2602 2605
mp 637 2593 2606
mp 641 741 741
intro 2608
intro 2609
mp 648 2607 2610
intro 2611
dne 2612
mp 641 2587 2613
mp 663 741 741
intro 2615
intro 2616
mp 665 741 2617
intro 2618
dne 2619
mp 637 2620 2606
mp 532 741 741
intro 2622
intro 2623
mp 661 2621 2624
intro 2625
dne 2626
mp 532 2614 2627
mp 100 741 2628
intro 2629
= 123 1
mp 654 741 741
intro 2632
intro 2633
mp 665 741 2634
intro 2635
dne 2636
mp 631 2637 741
subst 743 1 17 2638 856
+ 274 614
+ 123 48
= 2640 2641
imp 2642 80
all 2643
imp 2644 80
imp 2645 80
all 2646
imp 2647 80
= 108 17
imp 2648 2649
imp 2649 2648
imp 2651 80
imp 2650 2652
+ 667 614
= 2654 616
imp 2655 80
all 2656
imp 2657 80
imp 2658 80
all 2659
imp 2660 80
imp 2661 2631
imp 2631 2661
imp 2663 80
imp 2662 2664
imp 2665 80
spec 629 108 741
spec 2666 17 2667
mp 2650 741 741
intro 2669
intro 2670
mp 2653 2668 2671
intro 2672
dne 2673
+ 667 66
+ 274 67
= 2675 2676
imp 2677 80
all 2678
imp 2679 80
imp 2680 80
all 2681
imp 2682 80
subst 2683 123 0 741 741
mp 2648 2674 2684
subst 2631 17 1 2639 2685
mp 633 741 741
intro 2687
intro 2688
mp 652 741 2689
intro 2690
dne 2691
mp 631 2692 741
subst 539 108 1 2686 2693
mp 100 741 2694
intro 2695
mp 2254 2630 2696
intro 2697
dne 2698
intro 2699
mp 679 741 2700
= 2255 671
imp 2702 80
all 2703
imp 2704 80
imp 2705 80
all 2706
imp 2707 80
+ 108 670
= 669 2709
imp 2710 80
all 2711
imp 2712 80
imp 2713 80
all 2714
imp 2715 80
+ 123 1811
= 2333 2717
imp 2718 80
all 2719
imp 2720 80
imp 2721 80
all 2722
imp 2723 80
imp 2272 2340
imp 2724 2725
spec 2495 5 2496
spec 2726 17 2727
= 2416 2717
imp 2729 80
all 2730
imp 2731 80
imp 2732 80
all 2733
imp 2734 80
imp 2272 2735
spec 2534 5 2535
spec 2736 108 2737
mp 2324 2738 2451
mp 2716 2728 2739
subst 578 5 1 741 851
subst 2556 1 5 2741 2583
mp 2708 2740 2742
intro 2743
mp 680 2701 2744
intro 2745
intro 2746
intro 2747
gen 2748
gen 2749
gen 2750
gen 2751
gen 2752
mp 690 2253 2753
intro 2754
* 0 17
+ 123 2756
= 2757 1
= 615 1
add0 17
law 2760
= 615 109
spec 49 1 741
refl 616
law 2764
subst 2762 48 0 2763 2765
subst 2759 2118 17 2761 2766
subst 2758 616 17 2767 741
= 1 2757
= 2757 124
spec 49 5 741
refl 615
law 2772
subst 2770 614 0 2771 2773
subst 2758 1272 108 1278 2774
subst 2769 615 108 2775 2773
subst 2631 615 17 2768 2776
mp 2649 741 2777
intro 2778
gen 2779
mp 619 741 2780
intro 2781
dne 2782
mp 37 741 2783
intro 2784
gen 2785
mp 622 741 2786
intro 2787
dne 2788
intro 2789
mp 624 741 2790
+ 123 614
= 2792 616
imp 2793 80
all 2794
imp 2795 80
imp 2796 80
all 2797
imp 2798 80
+ 17 614
= 2800 616
imp 2801 80
all 2802
imp 2803 80
imp 2804 80
all 2805
imp 2806 80
spec 612 0 741
spec 2807 5 2808
subst 2799 5 1 741 2809
intro 2810
mp 625 2791 2811
intro 2812
gen 2813
gen 2814
mp 630 2755 2815
intro 2816
* 17 0
+ 5 2818
+ 5 67
= 2819 2820
imp 2821 80
all 2822
imp 2823 80
spec 609 0 741
+ 1 1755
= 2826 2826
spec 2822 0 741
refl 2826
law 2829
mp 2827 2828 2830
intro 2831
mp 2824 2825 2832
intro 2833
gen 2834
gen 2835
mp 613 2817 2836
intro 2837
+ 144 1
= 2839 123
imp 2840 80
imp 463 2841
imp 2842 80
imp 2843 80
all 2844
imp 2845 80
imp 459 2846
imp 2847 80
imp 1079 2848
imp 2849 80
imp 2850 80
all 2851
= 439 274
imp 2853 80
imp 384 2854
imp 2855 80
imp 2856 80
all 2857
imp 2858 80
imp 486 2859
imp 2860 80
imp 482 2861
imp 2862 80
imp 2863 80
all 2864
imp 2865 80
spec 494 17 741
spec 2866 5 2867
+ 274 303
= 302 2869
imp 2870 80
all 2871
imp 2872 80
imp 2873 80
all 2874
imp 2875 80
spec 2874 1 741
+ 108 2818
= 2820 2878
spec 594 0 741
= 261 1
+ 144 17
= 2882 1
* 108 0
+ 123 2884
= 1 2885
= 2885 1
= 2885 124
mul0 17
law 2889
refl 2878
law 2891
subst 2888 2818 0 2890 2892
subst 2887 1272 108 1278 2893
subst 2886 2878 108 2894 2892
imp 453 632
+ 238 17
= 2897 123
imp 2898 80
all 2899
imp 2900 80
imp 2901 80
imp 380 2902
imp 2903 80
imp 459 2904
imp 2905 80
imp 2896 2906
imp 2907 80
= 108 0
imp 2909 454
= 212 123
imp 2911 80
all 2912
imp 2913 80
= 143 274
imp 2915 80
imp 532 2916
imp 2917 80
imp 2918 80
all 2919
imp 2920 80
imp 2914 2921
imp 2922 80
imp 2910 2923
imp 2924 80
imp 2909 1487
+ 303 5
= 2927 274
imp 2928 80
all 2929
imp 2930 80
imp 2931 80
imp 463 2932
imp 2933 80
imp 2914 2934
imp 2935 80
imp 2926 2936
imp 2937 80
imp 2938 2840
imp 2925 2939
imp 631 454
* 274 17
+ 2942 1
= 2943 667
imp 2944 80
imp 2280 2945
imp 2946 80
imp 2947 80
all 2948
imp 2949 80
imp 637 2950
imp 2951 80
imp 2941 2952
imp 2953 80
imp 631 2425
= 655 667
imp 2956 80
all 2957
imp 2958 80
imp 2959 80
imp 532 2960
imp 2961 80
imp 637 2962
imp 2963 80
imp 2955 2964
imp 2965 80
imp 2966 534
imp 2954 2967
all 2968
= 465 968
imp 2970 80
imp 463 2971
imp 2972 80
imp 2973 80
all 2974
imp 2975 80
imp 459 2976
imp 2977 80
imp 455 2978
imp 2979 80
= 1 667
imp 453 2981
= 553 968
imp 2983 80
all 2984
imp 2985 80
imp 2986 80
imp 384 2987
imp 2988 80
imp 459 2989
imp 2990 80
imp 2982 2991
imp 2992 80
= 439 667
imp 2993 2994
imp 2980 2995
all 2996
all 2997
spec 576 108 741
spec 2998 17 2999
spec 2969 1 3000
spec 2940 5 3001
mp 2850 3002 741
mp 2908 3003 741
subst 2883 108 2878 2895 3004
* 1 17
+ 3006 5
= 1 2882
= 2882 42
* 1 108
= 238 3010
spec 63 17 741
spec 3011 1 3012
refl 580
law 3014
subst 3009 67 3006 3013 3015
subst 3008 580 3007 3016 3015
+ 5 3006
spec 2112 3006 2113
= 261 25
refl 2820
law 3021
subst 3020 67 3006 3013 3022
subst 2881 3018 3007 3019 3023
subst 2881 3007 580 3017 3024
subst 2881 580 2878 3005 3025
mp 2879 2880 3026
intro 3027
mp 596 2877 3028
intro 3029
mp 2876 741 3030
intro 3031
gen 3032
mp 2852 2868 3033
intro 3034
dne 3035
intro 3036
gen 3037
gen 3038
gen 3039
mp 603 2838 3040
intro 3041
imp 453 80
imp 2909 453
+ 523 1
= 3045 274
imp 3046 80
imp 532 3047
imp 3048 80
imp 3049 80
all 3050
imp 3051 80
imp 2914 3052
imp 3053 80
imp 3044 3054
imp 3055 80
imp 2938 469
imp 3056 3057
imp 2914 3058
imp 2966 537
imp 2954 3060
imp 637 3061
all 3062
imp 2994 80
imp 384 3064
imp 3065 80
imp 2993 3066
imp 2980 3067
imp 459 3068
all 3069
all 3070
spec 570 108 741
spec 3071 17 3072
spec 3063 5 3073
spec 3059 1 3074
imp 2196 80
= 2 108
imp 3077 80
all 3078
imp 3079 80
spec 838 17 839
spec 93 17 741
mp 3080 3081 3082
subst 187 0 17 741 844
mp 453 741 3084
intro 3085
mp 3076 3083 3086
mp 459 3075 3087
mp 476 3088 741
mp 564 3089 741
mp 442 3090 2236
intro 3091
dne 3092
mp 440 741 3093
intro 3094
+ 464 5
= 3096 1
mp 552 741 741
intro 3098
intro 3099
mp 563 741 3100
intro 3101
dne 3102
mp 453 3103 741
= 3096 13
= 464 1
= 464 3006
refl 66
law 3108
subst 3107 17 0 741 3109
subst 3106 614 0 2771 3110
refl 439
law 3112
subst 3105 66 0 3111 3113
subst 3097 2 1 1553 3114
subst 3097 1 108 3104 3115
mp 440 741 3116
intro 3117
mp 3043 3095 3118
intro 3119
dne 3120
intro 3121
intro 3122
gen 3123
gen 3124
gen 3125
gen 3126
mp 577 3042 3127
intro 3128
mp 473 741 741
intro 3130
intro 3131
mp 475 741 3132
intro 3133
dne 3134
mp 459 3135 741
= 165 123
imp 3137 80
all 3138
imp 3139 80
= 3096 123
imp 3141 80
imp 3140 3142
imp 3143 80
+ 303 17
= 3145 274
imp 3146 80
all 3147
imp 3148 80
imp 3149 80
imp 3140 3150
imp 3151 80
imp 522 3147
imp 3153 80
* 274 123
+ 3155 1
= 3156 667
imp 3157 80
imp 2280 3158
imp 3159 80
= 5 17
imp 3161 80
imp 742 3162
+ 523 5
= 3164 274
imp 3165 80
imp 641 3166
imp 3167 80
+ 3155 17
= 3169 667
imp 3170 80
imp 2276 3171
imp 3172 80
+ 275 1
= 3174 667
imp 3175 80
imp 2280 3176
imp 3177 80
= 123 5
imp 3179 540
imp 3180 80
imp 3178 3181
imp 3173 3182
= 497 968
imp 3184 80
all 3185
imp 3186 80
* 667 274
+ 3188 108
= 3189 968
imp 3190 80
imp 3187 3191
imp 3192 80
+ 668 1
= 3194 968
imp 3195 80
imp 2302 3196
imp 3197 80
= 274 5
imp 742 80
imp 3199 3200
imp 3201 80
imp 3198 3202
imp 3193 3203
all 3204
= 518 1011
imp 3206 80
all 3207
imp 3208 80
* 968 667
+ 3210 17
= 3211 1011
imp 3212 80
imp 3209 3213
imp 3214 80
= 7 1011
imp 3216 80
all 3217
imp 3218 80
+ 1808 1
= 3220 1011
imp 3221 80
imp 3219 3222
imp 3223 80
= 667 5
imp 3225 540
imp 3226 80
imp 3224 3227
imp 3215 3228
all 3229
all 3230
= 518 2362
imp 3232 80
all 3233
imp 3234 80
* 1011 108
+ 3236 17
= 3237 2362
imp 3238 80
imp 3235 3239
imp 3240 80
= 7 2362
imp 3242 80
all 3243
imp 3244 80
+ 2284 1
= 3246 2362
imp 3247 80
imp 3245 3248
imp 3249 80
imp 3250 542
imp 3241 3251
all 3252
all 3253
all 3254
v n10
= 524 3256
imp 3257 80
imp 522 3258
imp 3259 80
= 533 3256
imp 3261 80
imp 532 3262
imp 3263 80
imp 3264 542
imp 3260 3265
all 3266
all 3267
all 3268
all 3269
spec 549 274 741
spec 3270 123 3271
spec 3255 108 3272
spec 3231 5 3273
spec 3205 1 3274
spec 3183 17 3275
mp 3168 3276 741
mp 3154 3277 741
mp 3161 741 741
intro 3279
intro 3280
mp 3163 3278 3281
intro 3282
dne 3283
subst 3160 5 17 3284 741
intro 3285
mp 522 741 741
mp 3146 3287 741
intro 3288
mp 3154 3286 3289
mp 528 741 3290
intro 3291
gen 3292
mp 3148 741 3293
intro 3294
dne 3295
intro 3296
mp 3149 741 741
intro 3298
intro 3299
mp 3151 741 3300
intro 3301
dne 3302
mp 3149 3297 3303
intro 3304
mp 3140 741 741
intro 3306
intro 3307
mp 3151 741 3308
intro 3309
dne 3310
mp 3140 3305 3311
intro 3312
= 5 123
imp 2909 3314
imp 2914 3152
imp 3316 80
imp 3315 3317
mp 3316 741 741
intro 3319
intro 3320
mp 3318 741 3321
intro 3322
dne 3323
mp 2914 3324 741
mp 3152 3313 3325
intro 3326
mp 466 741 741
intro 3328
intro 3329
mp 468 741 3330
intro 3331
dne 3332
mp 466 3327 3333
intro 3334
mp 463 741 741
intro 3336
intro 3337
mp 468 741 3338
intro 3339
dne 3340
mp 463 3335 3341
intro 3342
mp 469 3343 741
mp 3144 741 3344
intro 3345
gen 3346
mp 471 3136 3347
intro 3348
dne 3349
intro 3350
intro 3351
intro 3352
gen 3353
gen 3354
gen 3355
gen 3356
mp 571 3129 3357
intro 3358
= 274 189
imp 3360 80
all 3361
spec 413 123 741
= 212 420
imp 3364 80
all 3365
imp 3366 80
= 212 496
imp 3368 80
all 3369
imp 3370 80
imp 2156 216
imp 3371 3372
spec 2208 164 2209
spec 3373 123 3374
spec 1102 17 1103
mp 3080 3376 3082
mp 3367 3375 3377
intro 3287
intro 3379
mp 527 741 3380
intro 3381
dne 3382
mp 522 3378 3383
mp 637 3363 3384
= 123 17
imp 538 80
imp 3386 3387
imp 3388 80
= 497 6
imp 3390 80
all 3391
imp 3392 80
* 189 123
+ 3394 108
= 3395 667
imp 3396 80
imp 3393 3397
imp 3398 80
* 189 17
+ 3400 5
= 3401 667
imp 3402 80
imp 169 3403
imp 3404 80
= 109 274
imp 3406 80
all 3407
imp 3408 80
= 1953 108
imp 3410 80
all 3411
imp 3412 80
+ 667 1
= 3414 5
imp 3415 80
all 3416
imp 3417 80
= 8 667
imp 3419 80
all 3420
imp 3421 80
= 274 1
imp 3422 3423
imp 3418 3424
spec 210 123 741
spec 3425 17 3426
* 6 108
+ 3428 17
= 3429 968
+ 55 123
= 3431 968
= 8 123
imp 3433 80
all 3434
imp 3435 80
imp 3432 3436
imp 3430 3437
imp 2146 3438
= 497 420
imp 3440 80
all 3441
imp 3442 80
* 164 5
+ 3444 108
= 3445 1011
* 164 1
+ 3447 274
= 3448 1011
imp 3449 200
imp 3446 3450
imp 3443 3451
all 3452
+ 498 1
= 3454 496
imp 3455 80
all 3456
imp 3457 80
* 420 5
+ 3459 123
= 3460 2362
+ 425 17
= 3462 2362
imp 3463 200
imp 3461 3464
imp 3458 3465
all 3466
all 3467
= 504 3256
= 507 3256
imp 3470 200
imp 3469 3471
imp 502 3472
all 3473
all 3474
all 3475
v n11
= 504 3477
= 507 3477
imp 3479 200
imp 3478 3480
imp 502 3481
all 3482
all 3483
all 3484
all 3485
spec 516 667 741
spec 3486 1 3487
spec 3476 5 3488
spec 3468 108 3489
spec 3453 17 3490
spec 3439 123 3491
mp 169 3492 741
mp 3402 3493 741
mp 3396 3494 741
mp 3413 3427 3495
= 3454 164
imp 3497 80
all 3498
imp 3499 80
* 6 274
+ 3501 123
= 3502 968
+ 55 17
= 3504 968
imp 3505 3422
imp 3503 3506
imp 3500 3507
+ 939 1
= 3509 420
imp 3510 80
all 3511
imp 3512 80
+ 3444 274
= 3514 1011
+ 3447 108
= 3516 1011
imp 3517 200
imp 3515 3518
imp 3513 3519
all 3520
+ 969 1
= 3522 496
imp 3523 80
all 3524
imp 3525 80
+ 3459 667
= 3527 2362
imp 3528 3464
imp 3526 3529
all 3530
all 3531
spec 3476 108 3488
spec 3532 5 3533
spec 3521 123 3534
spec 3508 17 3535
mp 3393 3536 741
mp 3396 3537 741
mp 3402 3538 741
mp 3409 3496 3539
mp 3386 741 3540
+ 3394 5
= 3395 3542
= 1267 42
imp 3544 3386
= 1954 13
imp 3546 3199
all 3547
spec 46 108 741
spec 3548 5 3549
spec 3545 3394 3550
= 3502 1
= 968 1
= 3429 3504
refl 123
law 3555
subst 2425 123 17 3540 3556
refl 3401
law 3558
subst 3554 17 123 3557 3559
= 1 3429
subst 3561 3401 667 741 3559
subst 3553 3401 3542 3560 3562
subst 3552 667 3542 3563 741
mp 3543 3551 3564
mp 538 3541 3565
intro 3566
intro 3567
mp 3402 741 741
intro 3569
intro 3570
mp 3404 741 3571
intro 3572
dne 3573
mp 3402 3568 3574
intro 3575
mp 169 741 741
intro 3577
intro 3578
mp 3404 741 3579
intro 3580
dne 3581
mp 169 3576 3582
intro 3583
+ 3010 17
= 3585 968
imp 3586 80
imp 2082 3587
imp 3588 80
subst 3589 274 189 741 741
mp 3405 3584 3590
intro 3591
mp 3396 741 741
intro 3593
intro 3594
mp 3398 741 3595
intro 3596
dne 3597
mp 3396 3592 3598
intro 3599
mp 3393 741 741
intro 3601
intro 3602
mp 3398 741 3603
intro 3604
dne 3605
mp 3393 3600 3606
intro 3607
= 3454 5
imp 3609 80
all 3610
imp 3611 80
+ 1837 123
= 3613 968
imp 3614 80
imp 3612 3615
imp 3616 80
subst 3617 274 189 741 741
mp 3399 3608 3618
mp 3389 741 3619
intro 3620
gen 3621
mp 3362 3385 3622
intro 3623
dne 3624
intro 3625
intro 3626
gen 3627
gen 3628
gen 3629
gen 3630
gen 3631
gen 3632
mp 550 3359 3633
intro 3634
* 498 17
+ 3636 123
s 3637
+ 3638 1
= 3639 3637
imp 3640 80
all 3641
imp 3642 80
spec 177 504 741
* 498 5
+ 3645 108
+ 3646 1
= 3647 3637
imp 3648 80
all 3649
imp 3650 80
= 3639 3646
imp 3652 80
all 3653
imp 3654 80
* 939 108
+ 3656 274
s 3657
+ 3658 1
* 939 17
+ 3660 123
= 3659 3661
imp 3662 80
all 3663
imp 3664 80
+ 3661 1
= 3666 5
imp 3667 80
all 3668
imp 3669 80
= 3659 5
imp 3671 80
all 3672
imp 3673 80
imp 3670 3674
imp 3665 3675
* 969 123
+ 3677 667
s 3678
+ 3679 1
= 3680 17
imp 3681 80
all 3682
imp 3683 80
= 3680 5
imp 3685 80
all 3686
imp 3687 80
imp 104 3688
imp 3684 3689
all 3690
s 504
spec 121 3692 741
spec 3691 507 3693
spec 3676 504 3694
+ 3636 498
+ 3696 1
= 3697 3646
imp 3698 80
all 3699
imp 3700 80
= 3639 3696
imp 3702 80
all 3703
imp 3704 80
+ 3656 939
= 3659 3706
imp 3707 80
all 3708
imp 3709 80
+ 3706 1
= 3711 5
imp 3712 80
all 3713
imp 3714 80
imp 3715 3674
imp 3710 3716
+ 503 496
spec 3691 3718 3693
spec 3717 507 3719
+ 3636 496
+ 3721 1
= 3722 3696
imp 3723 80
all 3724
imp 3725 80
= 3639 3721
imp 3727 80
all 3728
imp 3729 80
+ 3656 498
= 3659 3731
imp 3732 80
all 3733
imp 3734 80
+ 3731 1
= 3736 5
imp 3737 80
all 3738
imp 3739 80
imp 3740 3674
imp 3735 3741
+ 503 420
spec 3691 3743 3693
spec 3742 3718 3744
= 3692 3743
= 3638 1
imp 3747 3674
spec 106 3692 741
spec 3748 3743 3749
= 1 3721
addS 503 108
law 3752
refl 3743
law 3754
subst 3751 3743 3692 3753 3755
mp 3746 3750 3756
mp 3730 3745 3757
+ 3636 1
= 3759 3636
imp 3760 80
all 3761
imp 3762 80
+ 3656 1
= 3764 3656
imp 3765 80
all 3766
imp 3767 80
+ 3656 5
= 3736 3769
imp 3770 80
all 3771
imp 3772 80
imp 3612 3773
imp 3768 3774
+ 3677 1
= 3776 3677
imp 3777 80
all 3778
imp 3779 80
+ 3677 17
+ 3781 1
+ 3677 5
= 3782 3783
imp 3784 80
all 3785
imp 3786 80
imp 104 3787
imp 3780 3788
all 3789
* 1012 274
+ 3791 1
= 3792 108
imp 3793 80
all 3794
imp 3795 80
+ 3791 17
+ 3797 1
= 3798 131
imp 3799 80
all 3800
imp 3801 80
imp 104 3802
imp 3796 3803
all 3804
all 3805
spec 140 503 741
spec 3806 503 3807
spec 3790 420 3808
spec 3775 496 3809
spec 88 503 741
mp 3763 3810 3811
mp 502 3812 741
mp 3726 3758 3813
mp 3705 3720 3814
+ 3645 1
= 3816 3646
imp 3817 80
all 3818
imp 3819 80
= 3697 3645
imp 3821 80
all 3822
imp 3823 80
= 3711 3660
imp 3825 80
all 3826
imp 3827 80
+ 3660 1
= 3829 5
imp 3830 80
all 3831
imp 3832 80
imp 3833 3715
imp 3828 3834
+ 3677 969
+ 3836 1
= 3837 17
imp 3838 80
all 3839
imp 3840 80
= 3837 5
imp 3842 80
all 3843
imp 3844 80
imp 104 3845
imp 3841 3846
all 3847
spec 121 3718 741
spec 3848 506 3849
spec 3835 507 3850
* 498 164
+ 3852 1
= 3853 3645
imp 3854 80
all 3855
imp 3856 80
= 3697 3852
imp 3858 80
all 3859
imp 3860 80
* 939 420
= 3711 3862
imp 3863 80
all 3864
imp 3865 80
+ 3862 1
= 3867 5
imp 3868 80
all 3869
imp 3870 80
imp 3871 3715
imp 3866 3872
* 496 6
spec 3848 3874 3849
spec 3873 506 3875
= 3718 3874
= 3696 1
imp 3878 3715
spec 106 3718 741
spec 3879 3874 3880
= 1 3852
mulS 496 5
law 3883
refl 3874
law 3885
subst 3882 3874 3718 3884 3886
mp 3877 3881 3887
mp 3861 3876 3888
= 3454 498
imp 3890 80
all 3891
imp 3892 80
= 3509 939
imp 3894 80
all 3895
imp 3896 80
* 939 5
= 3867 3898
imp 3899 80
all 3900
imp 3901 80
imp 2082 3902
imp 3897 3903
= 3522 969
imp 3905 80
all 3906
imp 3907 80
* 969 17
+ 3909 1
* 969 5
= 3910 3911
imp 3912 80
all 3913
imp 3914 80
imp 104 3915
imp 3908 3916
all 3917
+ 1012 1
= 3919 108
imp 3920 80
all 3921
imp 3922 80
* 1012 17
+ 3924 1
= 3925 144
imp 3926 80
all 3927
imp 3928 80
imp 104 3929
imp 3923 3930
all 3931
all 3932
spec 153 496 741
spec 3933 496 3934
spec 3918 6 3935
spec 3904 1 3936
spec 88 496 741
mp 3893 3937 3938
mp 182 3939 741
mp 3857 3889 3940
mp 3824 3851 3941
= 507 507
spec 3818 17 741
refl 507
law 3945
mp 3943 3944 3946
intro 3947
mp 3820 3942 3948
mp 3701 3815 3949
mp 3655 3695 3950
= 507 504
= 3646 1
imp 3953 3670
spec 106 507 741
spec 3954 504 3955
= 1 3637
refl 504
law 3958
subst 3957 504 274 741 3959
subst 3953 274 504 3960 741
mp 3952 3956 3961
mp 3651 3951 3962
mp 3643 3644 3963
intro 3964
imp 200 80
spec 365 1 741
spec 364 5 3967
mp 3966 3968 741
mp 182 3965 3969
intro 3970
dne 3971
intro 3972
intro 3973
intro 3974
gen 3975
gen 3976
gen 3977
gen 3978
gen 3979
gen 3980
mp 517 3635 3981
intro 3982
imp 1486 80
all 3984
imp 3985 80
imp 3986 80
all 3987
imp 3988 80
imp 216 3989
spec 451 5 741
spec 3990 1 3991
spec 838 1 839
mp 93 3993 2213
subst 187 0 1 741 844
mp 187 741 3995
intro 3996
mp 836 3994 3997
mp 216 3992 3998
imp 2852 80
imp 2909 187
imp 537 80
all 4002
imp 4003 80
imp 2914 4004
imp 4005 80
imp 4001 4006
imp 4007 80
imp 4008 80
all 4009
imp 4010 80
spec 4009 5 741
imp 469 3056
imp 537 2954
all 4014
imp 3066 2980
all 4016
all 4017
spec 480 108 741
spec 4018 17 4019
spec 4015 5 4020
spec 4013 1 4021
mp 443 4022 741
mp 476 4012 4023
intro 4024
mp 4011 741 4025
intro 4026
gen 4027
mp 445 741 4028
intro 4029
dne 4030
mp 4000 741 4031
intro 4032
gen 4033
mp 448 3999 4034
intro 4035
dne 4036
mp 493 741 4037
intro 4038
imp 187 872
+ 1755 1
= 4041 17
imp 4042 80
imp 363 4043
imp 4044 80
imp 4045 80
all 4046
imp 4047 80
imp 216 4048
imp 4049 80
imp 4040 4050
imp 4051 80
spec 491 0 741
intro 844
mp 4040 741 4054
spec 2197 1 2198
mp 216 4056 741
subst 743 1 0 741 856
mp 835 4057 4058
intro 4059
dne 4060
intro 4061
mp 4049 4055 4062
intro 4063
mp 4052 4053 4064
intro 4065
mp 493 741 4066
intro 4067
mp 188 4039 4068
intro 4069
dne 4070
gen 4071
gen 4072
mp 495 3983 4073
intro 4074
mp 455 741 2230
spec 470 1 741
mp 443 4077 741
intro 4078
intro 4079
mp 473 4076 4080
intro 4081
intro 4082
gen 4083
gen 4084
gen 4085
gen 4086
mp 481 4075 4087
intro 4088
spec 413 1 741
mp 216 4090 741
imp 2846 80
all 4092
imp 4093 80
imp 2859 80
all 4095
imp 4096 80
subst 578 5 189 741 851
= 7 164
imp 4099 80
all 4100
imp 4101 80
+ 3447 5
= 4103 123
imp 4104 80
all 4105
imp 4106 80
imp 4107 80
imp 4102 4108
imp 4109 80
imp 4110 80
all 4111
spec 437 1 741
spec 436 17 4113
= 7 496
imp 4115 80
all 4116
imp 4117 80
+ 3459 1
= 4119 274
imp 4120 80
imp 4118 4121
imp 4122 80
imp 4123 80
all 4124
imp 4125 80
imp 4126 80
all 4127
imp 4128 80
= 7 498
imp 4130 80
all 4131
imp 4132 80
+ 503 1
= 4134 667
imp 4135 80
imp 4133 4136
imp 4137 80
imp 4138 80
all 4139
imp 4140 80
imp 4141 80
all 4142
imp 4143 80
spec 4142 1 741
= 165 420
imp 4146 80
all 4147
imp 4148 80
imp 4149 4105
imp 4150 80
spec 4124 5 741
mp 4149 741 741
mp 4104 4153 741
intro 4154
mp 4151 4152 4155
intro 4156
mp 4126 4145 4157
intro 4158
mp 4144 741 4159
intro 4160
gen 4161
mp 4106 741 4162
intro 4163
dne 4164
intro 4165
mp 4107 741 741
intro 4167
intro 4168
mp 4109 741 4169
intro 4170
dne 4171
mp 4107 4166 4172
intro 4173
mp 4102 741 741
intro 4175
intro 4176
mp 4109 741 4177
intro 4178
dne 4179
mp 4102 4174 4180
intro 4181
mp 4110 4182 741
mp 4129 741 4183
intro 4184
gen 4185
mp 4112 4114 4186
intro 4187
dne 4188
subst 4097 189 5 4098 4189
mp 4094 741 4190
intro 4191
gen 4192
mp 192 4091 4193
intro 4194
dne 4195
intro 4196
gen 4197
gen 4198
mp 452 4089 4199
intro 4200
= 426 164
imp 4202 80
all 4203
imp 4204 80
imp 4205 80
imp 424 4206
imp 4207 80
imp 4208 80
all 4209
imp 4210 80
imp 436 4211
all 4212
= 4103 0
imp 4214 80
all 4215
imp 4216 80
imp 4217 80
imp 4102 4218
imp 4219 80
imp 4220 80
all 4221
imp 4222 80
ind 436
+ 55 0
= 4225 0
imp 4226 80
all 4227
imp 4228 80
imp 4229 80
imp 418 4230
imp 4231 80
spec 4221 0 741
spec 418 1 741
mp 418 741 4234
* 189 0
+ 4236 0
= 4237 0
spec 4227 0 741
* 6 0
+ 4240 0
= 4241 1
mul0 189
law 4243
add0 4236
law 4245
subst 4242 4236 0 4244 4246
mp 4238 4239 4247
intro 4248
mp 4229 4235 4249
intro 4250
mp 4232 4233 4251
intro 4252
mp 4223 4224 4253
+ 506 5
= 4255 420
imp 4256 80
all 4257
imp 4258 80
imp 4259 80
imp 4118 4260
imp 4261 80
imp 4262 80
all 4263
imp 4264 80
mp 430 741 741
intro 4266
intro 4267
mp 432 741 4268
intro 4269
dne 4270
* 498 1
+ 4272 5
= 4273 496
imp 4274 80
all 4275
imp 4276 80
imp 4277 80
imp 4133 4278
imp 4279 80
imp 4280 80
all 4281
imp 4282 80
= 6 420
imp 4284 80
s 164
+ 4286 1
= 4287 496
imp 4288 80
all 4289
imp 4290 80
+ 506 164
= 4292 420
imp 4293 80
all 4294
imp 4295 80
imp 4296 80
imp 4291 4297
imp 4298 80
spec 4281 6 741
= 165 496
imp 4301 80
all 4302
imp 4303 80
imp 2111 80
s 420
+ 4306 1
= 4307 5
imp 4308 80
all 4309
imp 4310 80
imp 4305 4311
imp 2082 4312
spec 206 6 741
spec 4313 420 4314
mp 4304 4315 741
mp 4285 4316 741
mp 4291 741 4317
+ 425 6
= 4319 164
spec 4294 1 741
+ 503 164
= 4322 1
s 426
+ 503 17
s 4325
= 4326 189
refl 4324
law 4328
subst 4327 426 17 741 4329
addS 425 5
law 4331
subst 4323 4324 164 4330 4332
mp 4320 4321 4333
intro 4334
mp 4296 4318 4335
intro 4336
mp 4299 4300 4337
intro 4338
mp 4283 741 4339
intro 4340
+ 506 0
= 4342 420
imp 4343 80
all 4344
imp 4345 80
imp 4346 80
imp 3371 4347
imp 4348 80
spec 4281 0 741
spec 418 108 741
mp 3371 741 4351
* 420 189
+ 4353 0
= 4354 164
spec 4344 189 741
+ 3874 0
= 4357 1
+ 425 420
= 3718 1
+ 61 1
+ 61 164
= 4361 4362
subst 2110 6 420 741 2134
subst 1265 420 6 4364 1290
+ 55 6
refl 4366
law 4367
subst 4363 6 420 4365 4368
subst 4360 4319 164 4333 4369
mulS 420 1
law 4371
add0 4353
law 4373
subst 4358 4353 4359 4372 4374
subst 4358 4359 164 4370 4375
mp 4355 4356 4376
intro 4377
mp 4346 4352 4378
intro 4379
mp 4349 4350 4380
intro 4381
mp 4283 741 4382
intro 4383
mp 4285 4341 4384
intro 4385
dne 4386
mp 4283 741 4387
intro 4388
gen 4389
mp 429 4271 4390
intro 4391
dne 4392
intro 4393
mp 424 741 741
intro 4395
intro 4396
mp 432 741 4397
intro 4398
dne 4399
mp 424 4394 4400
mp 4265 741 4401
intro 4402
gen 4403
mp 435 741 4404
intro 4405
dne 4406
intro 4407
gen 4408
mp 4213 4254 4409
gen 4410
mp 438 4201 4411
intro 4412
gen 2214
mp 419 4413 4414
intro 4415
spec 194 1 741
mp 188 4417 4060
intro 4418
gen 4419
mp 414 4416 4420
intro 4421
= 2468 2717
imp 4423 80
all 4424
imp 4425 80
imp 4426 80
all 4427
+ 274 2286
= 2478 4429
imp 4430 80
all 4431
imp 4432 80
imp 4433 80
all 4434
imp 4435 80
+ 1011 2363
+ 667 2365
= 4437 4438
imp 4439 80
all 4440
imp 4441 80
imp 4442 80
all 4443
imp 4444 80
* 1011 129
+ 968 4446
= 4447 4429
imp 4448 80
all 4449
imp 4450 80
spec 4443 131 741
* 968 131
+ 667 4453
* 968 25
+ 123 4455
= 4454 4456
spec 4449 25 741
= 4447 1
* 968 108
+ 667 4460
+ 4461 1808
* 1011 123
+ 968 4463
* 1011 17
+ 4464 4465
= 4466 1
* 968 17
+ 274 4468
+ 4469 1808
+ 667 3236
+ 4471 4465
= 4472 1
+ 2468 4468
+ 667 4465
+ 4475 3236
= 4476 1
+ 2717 4468
+ 2343 3236
= 4479 1
* 1 968
+ 1912 123
+ 4481 4482
* 1011 131
+ 274 4484
= 1 4485
= 4485 1
+ 4481 1912
+ 123 4488
* 5 1011
* 108 1011
+ 4490 4491
+ 274 4492
= 4493 1
+ 123 1912
+ 4481 4495
+ 274 4491
+ 4490 4497
+ 4490 1
= 4498 4499
spec 1955 1912 1956
refl 4496
law 4502
subst 4500 4495 4482 4501 4503
+ 274 4499
+ 4490 1953
= 4505 4506
+ 667 8
+ 5 3414
= 4508 4509
all 4510
spec 34 123 741
spec 4511 4481 4512
spec 4507 1912 4513
subst 4494 4496 4483 4504 4514
= 4485 1953
= 4484 1
* 968 42
* 1011 367
= 4519 1
+ 1811 4468
+ 2284 3236
= 4522 1
+ 4481 4468
+ 4490 3236
= 4525 4499
* 1 1011
= 2286 4527
spec 63 968 741
spec 4528 17 4529
refl 4524
law 4531
subst 4526 4468 1912 4530 4532
+ 1 3236
= 4522 4534
spec 4528 1 4529
refl 4521
law 4537
subst 4535 1811 4481 4536 4538
subst 4523 4524 4488 4533 4539
* 1011 8
+ 2284 2286
= 4541 4542
* 2362 8
+ 2363 2365
= 4544 4545
all 4546
spec 71 968 741
spec 4547 1 4548
spec 4543 17 4549
subst 4520 4521 4488 4540 4550
= 4484 2286
= 109 1922
spec 15 17 741
spec 4553 1 4554
refl 4455
law 4556
subst 4552 25 42 4555 4557
subst 4517 4518 4488 4551 4558
refl 4456
law 4560
subst 4516 4455 4488 4559 4561
subst 4487 4489 4483 4515 4562
subst 4486 4456 4483 4563 4561
+ 4481 123
+ 4565 1912
+ 4490 274
+ 4567 4491
= 4568 1
+ 4567 1
= 4570 4506
* 17 2362
+ 4572 5
+ 4573 1
+ 4572 8
= 4574 4575
all 4576
spec 23 4481 741
spec 4577 123 4578
spec 4571 1912 4579
subst 4569 4496 4483 4504 4580
+ 4565 4468
+ 4567 3236
= 4583 4570
refl 4582
law 4585
subst 4584 4468 1912 4530 4586
= 4479 4534
= 2343 1
+ 123 4481
spec 1955 4481 1956
= 2343 1953
refl 2717
law 4593
subst 4592 1811 4481 4536 4594
subst 4589 4590 4565 4591 4595
refl 4478
law 4597
subst 4588 2717 4565 4596 4598
subst 4480 4582 4566 4587 4599
subst 4480 4566 4483 4581 4600
subst 4480 4483 4456 4564 4601
= 4476 4534
refl 4474
law 4604
subst 4603 2468 2717 741 4605
subst 4477 4478 4456 4602 4606
* 5 968
+ 1912 274
+ 4608 4609
= 1 4476
+ 4608 274
+ 4612 1912
* 17 1011
+ 4614 667
+ 4615 4491
= 4616 1
+ 274 1912
+ 4608 4618
+ 667 4491
+ 4614 4620
+ 4614 1
= 4621 4622
+ 1 667
= 3414 4624
spec 15 274 741
spec 4625 1912 4626
refl 4619
law 4628
subst 4623 4618 4609 4627 4629
+ 4615 1
+ 4614 3414
= 4631 4632
* 108 2362
+ 4634 5
+ 4635 1
+ 4634 8
= 4636 4637
all 4638
spec 23 4608 741
spec 4639 274 4640
spec 4633 1912 4641
subst 4617 4619 4610 4630 4642
+ 4612 4468
+ 4615 3236
= 4645 4631
refl 4644
law 4647
subst 4646 4468 1912 4530 4648
= 4475 1
+ 274 4608
spec 4625 4608 4626
= 4475 3414
spec 4528 5 4529
refl 2468
law 4655
subst 4653 1808 4608 4654 4656
subst 4650 4651 4612 4652 4657
subst 4603 2468 4612 4658 4605
subst 4477 4644 4613 4649 4659
subst 4477 4613 4610 4643 4660
subst 4611 4474 4610 4661 4605
+ 4609 4608
+ 4491 667
+ 4664 4614
= 4665 1
+ 1912 4612
+ 4491 4622
+ 4491 1
+ 4614 4669
= 4668 4670
* 123 2362
+ 4672 8
+ 4672 1
+ 5 4674
= 4673 4675
all 4676
spec 34 1912 741
spec 4677 4608 4678
spec 4671 274 4679
+ 1912 4651
+ 667 4614
+ 4491 4682
= 4683 4669
refl 4681
law 4685
subst 4684 4651 4612 4652 4686
+ 4664 1
+ 4491 3414
= 4688 4689
+ 4672 5
+ 4691 1
= 4692 4673
all 4693
spec 23 1912 741
spec 4694 274 4695
spec 4690 4608 4696
subst 4666 4681 4667 4687 4697
subst 4666 4667 4610 4680 4698
+ 4609 1808
+ 4664 4465
= 4701 4688
refl 4700
law 4703
subst 4702 1808 4608 4654 4704
+ 1 4465
= 4472 4706
= 4471 1
= 4471 3414
refl 4469
law 4710
subst 4709 4468 1912 4530 4711
subst 4708 4618 4609 4627 4712
refl 4470
law 4714
subst 4707 4469 4609 4713 4715
subst 4473 4700 4663 4705 4716
subst 4473 4663 4610 4699 4717
subst 4473 4610 4474 4662 4718
subst 4473 4474 4456 4607 4719
= 4466 4706
refl 4462
law 4722
subst 4721 4461 4469 741 4723
subst 4467 4470 4456 4720 4724
+ 1964 667
+ 4608 4726
= 1 4466
+ 4726 4608
* 123 1011
+ 4730 968
+ 4731 4614
= 4732 1
+ 4608 667
+ 1964 4734
+ 4730 4622
+ 4730 1
+ 4614 4737
= 4736 4738
* 274 2362
+ 4740 8
+ 4740 1
+ 5 4742
= 4741 4743
all 4744
spec 34 1964 741
spec 4745 4608 4746
spec 4739 667 4747
+ 667 4608
+ 1964 4749
+ 968 4614
+ 4730 4751
= 4752 4737
+ 968 1
+ 1 968
= 4754 4755
spec 15 667 741
spec 4756 4608 4757
refl 4750
law 4759
subst 4753 4749 4734 4758 4760
+ 4731 1
+ 4730 4754
= 4762 4763
+ 4740 5
+ 4765 1
= 4766 4741
all 4767
spec 23 1964 741
spec 4768 667 4769
spec 4764 4608 4770
subst 4733 4750 4735 4761 4771
subst 4733 4735 4727 4748 4772
+ 4726 1808
+ 4731 4465
= 4775 4762
refl 4774
law 4777
subst 4776 1808 4608 4654 4778
= 4464 1
+ 667 1964
spec 4756 1964 4757
= 4464 4754
spec 4528 108 4529
refl 4461
law 4785
subst 4783 4460 1964 4784 4786
subst 4780 4781 4726 4782 4787
subst 4721 4461 4726 4788 4723
subst 4467 4774 4729 4779 4789
subst 4467 4729 4727 4773 4790
subst 4728 4462 4727 4791 4723
+ 4608 1964
+ 667 4793
+ 4614 4730
+ 968 4795
= 4796 1
+ 4608 4781
+ 968 4730
+ 4614 4799
= 4800 4622
refl 4798
law 4802
subst 4801 4781 4726 4782 4803
+ 968 4622
+ 4614 4754
= 4805 4806
+ 1011 8
+ 1011 1
+ 5 4809
= 4808 4810
all 4811
spec 34 667 741
spec 4812 4608 4813
spec 4807 1964 4814
subst 4797 4798 4727 4804 4815
= 4447 4754
= 4446 1
* 968 367
* 1011 273
= 4820 1
+ 1808 4460
+ 4465 4463
= 4823 1
+ 4608 4460
+ 4614 4463
= 4826 4622
refl 4825
law 4828
subst 4827 4460 1964 4784 4829
+ 1 4463
= 4823 4831
refl 4822
law 4833
subst 4832 1808 4608 4654 4834
subst 4824 4825 4793 4830 4835
* 1011 25
+ 4465 2286
= 4837 4838
spec 4547 5 4548
spec 4839 108 4840
subst 4821 4822 4793 4836 4841
= 4446 2286
spec 1268 5 1269
refl 4453
law 4845
subst 4843 131 367 4844 4846
subst 4818 4819 4793 4842 4847
refl 4454
law 4849
subst 4817 4453 4793 4848 4850
subst 4459 4794 4727 4816 4851
subst 4459 4727 4462 4792 4852
subst 4459 4462 4456 4725 4853
mp 4457 4458 4854
intro 4855
mp 4451 4452 4856
intro 4857
mp 4445 741 4858
intro 4859
gen 4860
mp 4425 741 4861
intro 4862
dne 4863
mp 4436 741 4864
intro 4865
gen 4866
mp 4428 741 4867
intro 4868
dne 4869
mp 2724 741 4870
intro 4871
gen 4872
mp 291 741 4873
intro 4874
dne 4875
mp 2716 741 4876
intro 4877
gen 4878
mp 294 741 4879
intro 4880
dne 4881
intro 4882
intro 4883
gen 4884
gen 4885
gen 4886
gen 4887
mp 412 4422 4888
intro 4889
spec 780 1 781
+ 5 123
= 518 4892
imp 4893 80
all 4894
imp 4895 80
imp 4896 117
imp 406 4897
+ 5 274
= 165 4899
imp 4900 80
all 4901
imp 4902 80
imp 4903 104
imp 2263 4904
all 4905
spec 375 17 741
spec 4906 5 4907
spec 4898 1 4908
mp 311 4909 741
= 109 367
imp 4911 80
all 4912
imp 4913 80
= 518 123
imp 4915 80
all 4916
imp 4917 80
= 124 5
imp 4919 80
all 4920
imp 4921 80
imp 4922 2082
imp 4918 4923
spec 2159 17 2160
spec 4924 42 4925
mp 380 4926 741
spec 4912 1 741
mp 2112 4928 4555
intro 4929
mp 4914 4927 4930
mp 371 4910 4931
mp 104 4891 4932
= 7 277
imp 4934 80
all 4935
imp 4936 80
= 165 4892
imp 4938 80
all 4939
imp 4940 80
imp 4941 104
imp 399 4942
spec 4906 1 4907
spec 4943 5 4944
+ 17 275
+ 123 278
= 4946 4947
imp 4948 80
all 4949
imp 4950 80
imp 4951 80
all 4952
imp 4953 80
imp 406 4954
= 2500 2709
imp 4956 80
all 4957
imp 4958 80
imp 4959 80
all 4960
imp 4961 80
imp 2263 4962
all 4963
spec 323 17 741
spec 4964 5 4965
spec 4955 1 4966
mp 311 4967 741
mp 320 4945 4968
= 109 277
imp 4970 80
all 4971
imp 4972 80
imp 4922 182
imp 3140 4974
+ 5 17
= 518 17
imp 4977 80
all 4978
imp 4979 80
imp 104 2082
imp 4980 4981
all 4982
spec 121 189 741
spec 4983 17 4984
spec 4975 4976 4985
mp 384 4986 741
= 18 4976
spec 4971 5 741
spec 4553 5 4554
mp 4988 4989 4990
intro 4991
mp 4973 4987 4992
mp 4937 4969 4993
mp 200 4933 4994
intro 4995
intro 4996
intro 4997
gen 4998
gen 4999
gen 5000
mp 390 4890 5001
intro 5002
= 165 17
imp 5004 80
all 5005
imp 5006 80
spec 177 5 741
+ 367 1
= 5009 17
imp 5010 80
all 5011
imp 5012 80
= 518 273
imp 5014 80
all 5015
imp 5016 80
+ 273 1
= 5018 5
imp 5019 80
all 5020
imp 5021 80
imp 5022 2082
imp 5017 5023
spec 2159 42 2160
spec 5024 5 5025
mp 371 5026 741
imp 182 5022
imp 399 5028
+ 17 274
+ 5030 1
= 5031 5
imp 5032 80
all 5033
imp 5034 80
imp 182 5035
imp 2263 5036
all 5037
spec 358 17 741
spec 5038 1 5039
spec 5029 5 5040
mp 320 5041 4968
imp 117 80
imp 5043 384
spec 365 5 741
spec 5044 1 5045
mp 196 5046 741
mp 363 5042 5047
mp 5013 5027 5048
mp 5007 5008 5049
intro 5050
dne 5051
intro 5052
intro 5053
gen 5054
gen 5055
gen 5056
mp 376 5003 5057
intro 5058
imp 743 80
spec 206 1 741
spec 205 5 5061
imp 5043 778
spec 202 5 741
spec 5063 1 5064
mp 196 5065 741
mp 200 5062 5066
imp 539 117
spec 106 5 741
spec 5068 1 5069
subst 743 1 5 741 856
mp 100 5070 5071
mp 104 741 5072
intro 5073
mp 5060 5067 5074
intro 5075
gen 5076
gen 5077
mp 366 5059 5078
intro 5079
= 25 164
imp 5081 80
all 5082
imp 5083 80
= 109 420
imp 5085 80
all 5086
imp 5087 80
imp 2082 117
imp 5088 5089
imp 104 4922
imp 2060 5091
all 5092
spec 121 5 741
spec 5093 6 5094
spec 5090 1 5095
spec 98 5 741
mp 5084 5096 5097
mp 182 5098 741
= 1869 17
imp 5100 80
all 5101
imp 5102 80
= 155 17
imp 5104 80
all 5105
imp 5106 80
= 1869 131
imp 5108 80
all 5109
imp 5110 80
+ 123 274
+ 5112 1
= 5113 129
imp 5114 80
all 5115
imp 5116 80
= 130 5
imp 5118 80
all 5119
imp 5120 80
= 5113 5
imp 5122 80
all 5123
imp 5124 80
imp 5121 5125
imp 5117 5126
+ 274 667
+ 5128 1
= 5129 17
imp 5130 80
all 5131
imp 5132 80
= 5129 5
imp 5134 80
all 5135
imp 5136 80
imp 104 5137
imp 5133 5138
all 5139
spec 121 277 741
spec 5140 25 5141
spec 5127 5 5142
= 109 108
imp 5144 80
all 5145
imp 5146 80
= 124 123
imp 5148 80
all 5149
imp 5150 80
= 1953 5
imp 5152 80
all 5153
imp 5154 80
= 5113 1872
imp 5156 80
all 5157
imp 5158 80
imp 5155 5159
imp 5151 5160
= 1953 274
imp 5162 80
all 5163
imp 5164 80
+ 274 17
+ 5166 1
+ 274 5
= 5167 5168
imp 5169 80
all 5170
imp 5171 80
imp 104 5172
imp 5165 5173
all 5174
= 3414 108
imp 5176 80
all 5177
imp 5178 80
+ 1308 1
= 5180 131
imp 5181 80
all 5182
imp 5183 80
imp 104 5184
imp 5179 5185
all 5186
all 5187
spec 140 17 741
spec 5188 17 5189
spec 5175 108 5190
spec 5161 1 5191
spec 88 17 741
mp 5147 5192 5193
= 303 5
imp 5195 80
all 5196
imp 5197 80
= 278 5
imp 5199 80
all 5200
imp 5201 80
imp 188 5155
imp 5202 5203
spec 230 108 741
spec 5204 1 5205
+ 129 278
= 287 5207
imp 5208 80
all 5209
imp 5210 80
imp 5211 80
all 5212
imp 5213 80
imp 5214 5198
imp 5198 5214
imp 5216 80
imp 5215 5217
+ 5166 670
= 669 5219
imp 5220 80
all 5221
imp 5222 80
imp 5223 80
all 5224
imp 5225 80
imp 5226 5202
imp 5202 5226
imp 5228 80
imp 5227 5229
imp 5230 80
+ 333 1811
= 2508 5232
imp 5233 80
all 5234
imp 5235 80
imp 5236 80
all 5237
imp 5238 80
= 670 5
imp 5240 80
all 5241
imp 5242 80
imp 5239 5243
imp 5243 5239
imp 5245 80
imp 5244 5246
imp 5247 80
all 5248
spec 348 108 741
spec 5249 17 5250
spec 5231 1 5251
mp 5215 741 741
intro 5253
intro 5254
mp 5218 5252 5255
intro 5256
dne 5257
= 1 131
refl 25
law 5260
subst 5259 25 5 741 5261
subst 2316 5 25 5262 741
mp 5214 5258 5263
mp 5198 5206 5264
mp 188 5265 741
mp 4922 5194 5266
mp 5111 5143 5267
= 131 1
imp 5269 5121
spec 106 25 741
spec 5270 5 5271
mp 101 5272 741
mp 5107 5268 5273
intro 5274
imp 2156 3200
spec 185 17 741
spec 5276 5 5277
mp 4980 5278 741
= 1272 1
= 1272 109
refl 2118
law 5282
subst 5281 0 1 4058 5283
subst 5280 25 5 741 5284
= 1 1272
subst 5286 2118 17 2761 5283
subst 742 2118 5 5285 5287
mp 37 5279 5288
intro 5289
mp 188 5275 5290
mp 5103 741 5291
intro 5292
gen 5293
mp 103 5099 5294
intro 5295
dne 5296
intro 5297
intro 5298
gen 5299
gen 5300
gen 5301
mp 359 5080 5302
intro 5303
+ 0 303
= 312 5305
imp 5306 80
all 5307
imp 5308 80
imp 5309 80
all 5310
imp 5311 80
+ 0 278
= 4946 5313
imp 5314 80
all 5315
imp 5316 80
imp 5317 80
all 5318
imp 5319 80
imp 5320 5198
spec 271 17 741
spec 5321 1 5322
+ 333 301
+ 1272 303
= 5324 5325
imp 5326 80
all 5327
imp 5328 80
imp 5329 80
all 5330
imp 5331 80
+ 277 275
+ 2118 278
= 5333 5334
imp 5335 80
all 5336
imp 5337 80
imp 5338 80
all 5339
imp 5340 80
= 391 5313
imp 5342 80
all 5343
imp 5344 80
imp 5345 80
all 5346
imp 5347 80
imp 5341 5348
+ 273 668
+ 277 670
= 5350 5351
imp 5352 80
all 5353
imp 5354 80
imp 5355 80
all 5356
imp 5357 80
= 1834 2709
imp 5359 80
all 5360
imp 5361 80
imp 5362 80
all 5363
imp 5364 80
imp 5358 5365
all 5366
+ 273 1808
+ 277 1811
= 5368 5369
imp 5370 80
all 5371
imp 5372 80
imp 5373 80
all 5374
imp 5375 80
= 2264 2516
imp 5377 80
all 5378
imp 5379 80
imp 5380 80
all 5381
imp 5382 80
imp 5376 5383
all 5384
all 5385
spec 299 17 741
spec 5386 1 5387
spec 5367 0 5388
spec 5349 5 5389
+ 1798 275
= 5391 392
imp 5392 80
all 5393
imp 5394 80
imp 5395 80
all 5396
imp 5397 80
= 1 2118
refl 2116
law 5400
subst 5399 2116 5 2122 5401
refl 8
law 5403
spec 4955 8 4966
mp 341 5405 741
subst 4954 8 8 5404 5406
subst 5398 5 2116 5402 5407
mp 5332 5390 5408
mp 5312 5323 5409
intro 5410
mp 342 741 5411
= 5324 313
imp 5413 80
all 5414
imp 5415 80
imp 5416 80
all 5417
imp 5418 80
+ 1798 278
= 4946 5420
imp 5421 80
all 5422
imp 5423 80
imp 5424 80
all 5425
imp 5426 80
imp 5398 5427
spec 4964 8 4965
spec 5428 5 5429
+ 1274 278
= 4946 5431
imp 5432 80
all 5433
imp 5434 80
imp 5435 80
all 5436
imp 5437 80
imp 5348 5341
imp 5365 5358
all 5440
imp 5383 5376
all 5442
all 5443
spec 328 17 741
spec 5444 1 5445
spec 5441 0 5446
spec 5439 5 5447
imp 5198 5320
spec 331 17 741
spec 5449 1 5450
mp 250 5451 741
mp 5312 5448 5452
subst 5438 8 8 5404 5453
subst 5398 2116 5 2122 5454
mp 5419 5430 5455
intro 5456
mp 343 5412 5457
intro 5458
gen 5459
gen 5460
gen 5461
mp 349 5304 5462
intro 5463
= 302 5305
imp 5465 80
all 5466
imp 5467 80
imp 5468 80
all 5469
imp 5470 80
+ 17 2884
= 5472 262
imp 5473 80
all 5474
imp 5475 80
spec 5469 0 741
= 2819 714
spec 5474 1 741
= 5472 1
= 144 1
+ 0 144
= 1 5482
= 5482 1
+ 0 3006
spec 3 3006 741
= 5482 2
refl 714
law 5488
subst 5487 67 3006 3013 5489
subst 5484 5485 3006 5486 5490
subst 5483 714 3006 5491 5489
subst 5481 3006 714 5492 3013
= 1 144
refl 67
law 5495
subst 5494 67 5 741 5496
subst 539 67 714 5493 5497
= 5472 25
refl 2819
law 5500
subst 5499 2818 0 2890 5501
subst 5480 2116 5 2122 5502
subst 5480 5 714 5498 5503
mp 5478 5479 5504
intro 5505
mp 5476 5477 5506
intro 5507
mp 5471 741 5508
intro 5509
gen 5510
mp 226 741 5511
intro 5512
dne 5513
intro 5514
gen 5515
gen 5516
mp 332 5464 5517
intro 5518
+ 1987 668
+ 1843 670
= 5520 5521
imp 5522 80
all 5523
imp 5524 80
imp 5525 80
all 5526
imp 5527 80
+ 123 667
+ 5529 1808
+ 5112 1811
= 5530 5531
imp 5532 80
all 5533
imp 5534 80
imp 5535 80
all 5536
imp 5537 80
= 2010 5521
imp 5539 80
all 5540
imp 5541 80
spec 5536 5 741
spec 5540 1 741
= 2010 1
+ 17 287
+ 108 1830
= 5547 1
+ 17 288
+ 108 1834
= 5550 1
= 1 1881
= 1881 1
subst 5553 1842 1838 1880 1889
subst 5552 279 1838 5554 1888
= 5550 109
refl 5549
law 5557
subst 5556 288 1847 1929 5558
subst 5551 1848 1838 1859 5559
subst 5551 1838 279 5555 5560
= 5547 109
refl 5546
law 5563
subst 5562 287 288 741 5564
subst 5548 5549 279 5561 5565
= 1 5547
subst 5562 287 1943 1982 5564
subst 5548 1990 1941 1995 5568
subst 5567 5546 1941 5569 5564
subst 5545 1986 1941 2009 2014
subst 5545 1941 5546 5570 5571
subst 5545 5546 279 5566 5572
mp 280 5544 5573
intro 5574
mp 5542 5543 5575
intro 5576
mp 5538 741 5577
intro 5578
gen 5579
mp 291 741 5580
intro 5581
dne 5582
mp 5528 741 5583
intro 5584
gen 5585
mp 294 741 5586
intro 5587
dne 5588
intro 5589
gen 5590
gen 5591
gen 5592
gen 5593
mp 329 5519 5594
intro 5595
= 391 4947
imp 5597 80
all 5598
imp 5599 80
imp 5600 80
all 5601
imp 5602 80
= 1834 2317
imp 5604 80
all 5605
imp 5606 80
imp 5607 80
all 5608
imp 5609 80
spec 5608 1 741
= 304 302
spec 5598 5 741
+ 123 2942
= 1 5614
refl 302
law 5616
subst 5615 302 304 741 5617
mp 5612 5613 5618
intro 5619
mp 5600 5611 5620
intro 5621
mp 5610 741 5622
intro 5623
gen 5624
mp 307 741 5625
intro 5626
dne 5627
mp 5603 741 5628
intro 5629
gen 5630
mp 310 741 5631
intro 5632
dne 5633
intro 5634
gen 5635
gen 5636
gen 5637
mp 324 5596 5638
intro 5639
= 1830 671
imp 5641 80
all 5642
imp 5643 80
spec 2465 5 741
spec 5642 1 741
= 5546 5549
+ 1 1830
+ 1 1834
= 5648 5649
= 1830 1834
imp 5650 5651
+ 1 4461
= 5653 13
= 4461 5
imp 5654 5655
all 5656
spec 46 287 741
spec 5657 288 5658
spec 5652 17 5659
= 1 5550
subst 5661 5549 1838 5560 5558
subst 5553 1838 5549 5662 5554
subst 5545 279 5549 5663 741
= 1 2010
subst 5665 276 1941 5571 2013
subst 5548 1941 276 5666 5569
subst 5548 276 5549 5664 5667
mp 5647 5660 5668
mp 289 5646 5669
intro 5670
mp 5644 5645 5671
intro 5672
mp 2467 741 5673
intro 5674
gen 5675
mp 282 741 5676
intro 5677
dne 5678
mp 678 741 5679
intro 5680
gen 5681
mp 285 741 5682
intro 5683
dne 5684
intro 5685
gen 5686
gen 5687
gen 5688
gen 5689
mp 300 5640 5690
intro 5691
= 303 108
imp 5693 80
all 5694
imp 5695 80
+ 108 142
= 303 5697
imp 5698 80
all 5699
imp 5700 80
= 303 142
imp 5702 80
all 5703
imp 5704 80
= 278 1872
imp 5706 80
all 5707
imp 5708 80
= 278 123
imp 5710 80
all 5711
imp 5712 80
imp 5709 5713
imp 5202 5714
= 670 18
imp 5716 80
all 5717
imp 5718 80
= 670 17
imp 5720 80
all 5721
imp 5722 80
imp 5719 5723
imp 5243 5724
all 5725
spec 259 108 741
spec 5726 17 5727
spec 5715 144 5728
= 144 144
spec 5703 5 741
refl 144
law 5732
mp 5730 5731 5733
intro 5734
mp 5705 5729 5735
= 238 261
spec 5699 1 741
= 301 1
= 1 5697
refl 261
law 5741
subst 5740 261 262 741 5742
+ 0 301
= 1 5744
= 5744 1
+ 0 3010
spec 3 3010 741
= 5744 2
* 1 123
= 303 5750
spec 63 108 741
spec 5751 1 5752
refl 262
law 5754
subst 5749 238 3010 5753 5755
subst 5746 5747 3010 5748 5756
subst 5745 262 3010 5757 5755
subst 5739 3010 262 5758 5753
subst 5739 262 261 5743 5759
mp 5737 5738 5760
intro 5761
mp 5701 5736 5762
mp 5696 741 5763
intro 5764
gen 5765
mp 265 741 5766
intro 5767
dne 5768
mp 242 741 5769
intro 5770
gen 5771
mp 268 741 5772
intro 5773
dne 5774
intro 5775
gen 5776
gen 5777
mp 272 5692 5778
intro 5779
= 238 4976
imp 5781 80
all 5782
imp 5783 80
= 303 17
imp 5785 80
all 5786
imp 5787 80
= 303 18
imp 5789 80
all 5790
imp 5791 80
imp 5792 5198
imp 5788 5793
= 278 17
imp 5795 80
all 5796
imp 5797 80
= 278 18
imp 5799 80
all 5800
imp 5801 80
imp 5802 5202
imp 5798 5803
all 5804
spec 254 17 741
spec 5805 1 5806
spec 5794 5 5807
mp 250 5808 741
spec 2112 1 2113
subst 5198 8 13 5810 741
mp 5784 5809 5811
intro 5812
intro 5813
gen 5814
gen 5815
gen 5816
mp 260 5780 5817
intro 5818
= 303 333
imp 5820 80
all 5821
= 278 108
imp 5823 80
all 5824
imp 5825 80
+ 1798 1
= 5827 123
imp 5828 80
all 5829
imp 5830 80
spec 83 123 741
subst 5243 0 17 2226 5832
intro 5833
= 109 0
imp 5835 80
all 5836
imp 5837 80
spec 236 17 741
+ 0 123
= 1869 5840
imp 5841 80
all 5842
imp 5843 80
= 1873 1514
imp 5845 80
all 5846
imp 5847 80
= 124 0
imp 5849 80
all 5850
imp 5851 80
imp 5848 5852
+ 5168 1
= 5854 18
imp 5855 80
all 5856
imp 5857 80
= 1953 17
imp 5859 80
all 5860
imp 5861 80
imp 5858 5862
all 5863
spec 162 17 741
spec 5864 0 5865
spec 5853 108 5866
= 5827 5840
imp 5868 80
all 5869
imp 5870 80
= 1869 1798
imp 5872 80
all 5873
imp 5874 80
= 5113 1810
imp 5876 80
all 5877
imp 5878 80
+ 1810 1
= 5880 5
imp 5881 80
all 5882
imp 5883 80
imp 5884 5125
imp 5879 5885
+ 0 108
spec 5140 333 5141
spec 5886 5887 5888
= 277 333
= 1843 1
imp 5891 5125
spec 106 277 741
spec 5892 333 5893
= 1 1798
refl 333
law 5896
subst 5895 333 277 1892 5897
mp 5890 5894 5898
mp 5875 5889 5899
= 124 5840
imp 5901 80
all 5902
imp 5903 80
= 5880 274
imp 5905 80
all 5906
imp 5907 80
imp 5155 5884
imp 5908 5909
+ 667 274
+ 5911 1
= 5912 17
imp 5913 80
all 5914
imp 5915 80
= 5912 5
imp 5917 80
all 5918
imp 5919 80
imp 104 5920
imp 5916 5921
all 5922
spec 121 333 741
spec 5923 108 5924
spec 5910 5887 5925
mp 5831 5926 741
= 108 5887
imp 2631 5155
spec 106 108 741
spec 5929 5887 5930
= 1 5840
spec 3 108 741
refl 5887
law 5934
subst 5932 5887 108 5933 5935
mp 5928 5931 5936
mp 5904 5927 5937
mp 5871 5900 5938
mp 5844 5867 5939
mp 5838 5839 5940
mp 453 5834 5941
intro 5942
= 3174 123
imp 5944 80
all 5945
imp 5946 80
= 5827 275
imp 5948 80
all 5949
imp 5950 80
= 5880 1820
imp 5952 80
all 5953
imp 5954 80
+ 1820 1
= 5956 5
imp 5957 80
all 5958
imp 5959 80
imp 5960 5884
imp 5955 5961
spec 5923 303 5924
spec 5962 108 5963
= 333 303
= 1798 1
imp 5966 5884
spec 106 333 741
spec 5967 303 5968
= 1 275
refl 303
law 5971
subst 5970 303 333 741 5972
mp 5965 5969 5973
mp 5951 5964 5974
= 2943 123
imp 5976 80
all 5977
imp 5978 80
= 3174 2942
imp 5980 80
all 5981
imp 5982 80
* 667 108
= 5956 5984
imp 5985 80
all 5986
imp 5987 80
+ 5984 1
= 5989 5
imp 5990 80
all 5991
imp 5992 80
imp 5993 5960
imp 5988 5994
+ 4460 1
= 5996 17
imp 5997 80
all 5998
imp 5999 80
= 5996 5
imp 6001 80
all 6002
imp 6003 80
imp 104 6004
imp 6000 6005
all 6006
spec 121 303 741
spec 6007 301 6008
spec 5995 108 6009
= 3414 667
imp 6011 80
all 6012
imp 6013 80
= 5956 668
imp 6015 80
all 6016
imp 6017 80
imp 104 6018
imp 6014 6019
= 4754 968
imp 6021 80
all 6022
imp 6023 80
+ 4468 1
= 6025 1808
imp 6026 80
all 6027
imp 6028 80
imp 104 6029
imp 6024 6030
all 6031
= 4809 108
imp 6033 80
all 6034
imp 6035 80
+ 4465 1
= 6037 144
imp 6038 80
all 6039
imp 6040 80
imp 104 6041
imp 6036 6042
all 6043
all 6044
spec 153 123 741
spec 6045 123 6046
spec 6032 1 6047
spec 6020 5 6048
spec 88 123 741
mp 5165 6049 6050
mp 200 6051 5066
mp 5983 6010 6052
= 301 108
= 2942 1
imp 6055 5993
spec 106 301 741
spec 6056 108 6057
mp 6054 6058 741
mp 5979 6053 6059
mp 5947 5975 6060
mp 5831 5943 6061
mp 5826 741 6062
intro 6063
= 670 123
imp 6065 80
all 6066
imp 6067 80
spec 6066 1 741
= 4947 1798
= 1890 1267
= 668 123
imp 6071 6072
+ 1 4468
= 6074 13
= 4468 5
imp 6075 6076
all 6077
spec 46 278 741
spec 6078 108 6079
spec 6073 123 6080
= 669 1
+ 2942 278
+ 5984 668
= 6084 1
* 274 25
* 667 131
= 6087 1
= 6087 670
refl 6086
law 6090
subst 6089 25 5 741 6091
subst 6088 275 1798 741 6092
= 1 6087
* 667 109
+ 5984 670
= 6095 6096
* 968 8
+ 1808 1811
= 6098 6099
all 6100
spec 71 274 741
spec 6101 17 6102
spec 6097 1 6103
subst 6094 6086 6083 6104 6091
subst 6085 6086 1798 6093 6105
= 669 1890
= 1 5984
refl 2942
law 6109
subst 6108 2942 123 741 6110
refl 4947
law 6112
subst 6107 123 2942 6111 6113
subst 6082 6083 1798 6106 6114
mp 6070 6081 6115
mp 5823 6069 6116
intro 6117
mp 6068 741 6118
intro 6119
gen 6120
mp 103 741 6121
intro 6122
dne 6123
mp 5826 741 6124
intro 6125
mp 196 6064 6126
intro 6127
dne 6128
mp 5826 741 6129
intro 6130
gen 6131
mp 5822 741 6132
intro 6133
dne 6134
mp 5788 741 6135
intro 6136
gen 6137
mp 241 741 6138
intro 6139
dne 6140
intro 6141
intro 6142
gen 6143
gen 6144
gen 6145
mp 255 5819 6146
intro 6147
spec 210 1 741
spec 209 0 6149
mp 235 6150 741
mp 93 6151 2213
intro 6152
gen 6153
mp 237 6148 6154
intro 6155
= 2839 17
imp 6157 80
all 6158
imp 6159 80
= 109 144
imp 6161 80
all 6162
imp 6163 80
= 124 142
imp 6165 80
all 6166
imp 6167 80
= 143 5
imp 6169 80
all 6170
imp 6171 80
imp 6172 4922
imp 6168 6173
imp 104 5155
imp 5862 6175
all 6176
spec 121 17 741
spec 6177 67 6178
spec 6174 5 6179
= 124 301
imp 6181 80
all 6182
imp 6183 80
imp 216 6184
spec 222 17 741
spec 6185 1 6186
mp 216 6187 3998
mp 6164 6180 6188
imp 5481 6172
spec 106 67 741
spec 6190 5 6191
mp 224 6192 741
mp 6160 6189 6193
intro 6194
= 144 238
subst 6196 1 0 741 5496
subst 5481 2818 0 2890 6197
subst 539 67 0 6198 5497
mp 454 741 6199
intro 6200
mp 188 6195 6201
mp 113 741 6202
intro 6203
gen 6204
mp 226 741 6205
intro 6206
dne 6207
intro 6208
intro 6209
gen 6210
gen 6211
mp 231 6156 6212
intro 6213
* 17 51
+ 6215 1
= 6216 66
imp 6217 80
all 6218
imp 6219 80
= 25 6215
imp 6221 80
all 6222
imp 6223 80
* 108 51
= 109 6225
imp 6226 80
all 6227
imp 6228 80
+ 6225 1
= 6230 5
imp 6231 80
all 6232
imp 6233 80
imp 6234 117
imp 6229 6235
spec 5093 1768 5094
spec 6236 56 6237
= 5 1768
spec 5068 1768 5069
= 1 6215
spec 53 5 741
refl 1768
law 6243
subst 6241 1768 5 6242 6244
mp 6239 6240 6245
mp 6224 6238 6246
= 25 17
imp 6248 80
all 6249
imp 6250 80
= 6230 144
imp 6252 80
all 6253
imp 6254 80
imp 216 6255
imp 5147 6256
= 143 301
imp 6258 80
all 6259
imp 6260 80
imp 104 6261
imp 5151 6262
all 6263
= 2943 144
imp 6265 80
all 6266
imp 6267 80
imp 104 6268
imp 3413 6269
all 6270
all 6271
spec 153 5 741
spec 6272 5 6273
spec 6264 51 6274
spec 6257 1 6275
spec 88 5 741
mp 6251 6276 6277
mp 216 6278 741
mp 6220 6247 6279
intro 6280
gen 6281
gen 6282
mp 223 6214 6283
intro 6284
spec 2159 1 2160
spec 4982 5 6286
imp 540 2082
imp 117 6288
spec 206 5 741
spec 6289 1 6290
mp 104 6291 741
mp 183 6292 741
mp 182 6287 6293
mp 200 6294 741
mp 5007 5008 6295
intro 6296
dne 6297
intro 6298
intro 6299
gen 6300
gen 6301
mp 211 6285 6302
intro 6303
mp 188 4417 741
= 497 108
imp 6306 80
all 6307
imp 6308 80
spec 6307 1 741
+ 496 5
= 6311 1
= 1 129
refl 131
law 6314
subst 6313 131 17 741 6315
subst 551 17 131 6316 2225
= 6311 124
+ 51 1922
+ 108 189
+ 123 6
= 1 6321
= 6321 1
+ 108 212
+ 123 2109
= 6325 1
+ 51 109
+ 51 1872
= 6328 212
spec 1268 1 1269
refl 6327
law 6331
subst 6329 109 1922 6330 6332
+ 123 212
+ 51 124
= 6334 6335
+ 274 8
+ 5 1953
= 6337 6338
all 6339
spec 34 108 741
spec 6340 51 6341
spec 6336 1 6342
subst 6326 6327 6319 6333 6343
= 6321 124
refl 6320
law 6346
subst 6345 189 212 2185 6347
subst 6323 6324 6319 6344 6348
subst 6322 6320 6319 6349 6347
+ 1264 1
+ 51 123
+ 6352 5
= 6353 1
+ 6352 1
= 6355 6335
+ 2109 1
+ 51 8
= 6357 6358
all 6359
spec 23 51 741
spec 6360 108 6361
spec 6356 1 6362
subst 6354 6327 6319 6333 6363
= 6311 13
refl 518
law 6366
subst 6365 420 1264 1288 6367
subst 6312 6351 6319 6364 6368
subst 6312 6319 6320 6350 6369
subst 6318 189 5 4098 6370
subst 6312 131 17 6317 6371
mp 4977 6310 6372
intro 6373
mp 6309 741 6374
intro 6375
gen 6376
mp 192 6305 6377
intro 6378
dne 6379
mp 4980 741 6380
intro 6381
= 108 109
subst 6383 0 1 4058 5287
subst 742 25 5 741 6384
mp 37 741 6385
intro 6386
dne 6387
mp 4980 741 6388
intro 6389
mp 188 6382 6390
intro 6391
dne 6392
mp 4980 741 6393
intro 6394
gen 6395
mp 103 741 6396
intro 6397
dne 6398
intro 6399
intro 6400
gen 6401
gen 6402
mp 207 6304 6403
intro 6404
imp 182 80
= 8 164
imp 6407 80
all 6408
imp 6409 80
imp 6406 6410
all 6411
imp 202 6412
all 6413
imp 93 80
imp 6415 235
all 6416
ind 202
mp 93 741 2213
intro 6419
dne 6420
intro 6421
gen 6422
mp 6417 6418 6423
= 25 420
imp 6425 80
all 6426
imp 6427 80
= 8 496
imp 6429 80
all 6430
imp 6431 80
spec 171 1 741
spec 170 17 6433
imp 4922 80
imp 6435 3436
spec 6436 1 741
imp 4922 3393
spec 171 17 741
spec 6438 1 6439
mp 117 6440 741
subst 2156 189 5 4098 6441
mp 4980 741 6442
intro 6443
mp 5043 6437 6444
mp 778 6434 6445
subst 6432 189 5 4098 6446
mp 6428 741 6447
intro 6448
gen 6449
mp 192 6305 6450
intro 6451
dne 6452
mp 6410 741 6453
intro 6454
= 8 420
imp 6456 80
all 6457
imp 6458 80
spec 93 6 741
subst 6459 0 1 4058 6460
mp 6410 741 6461
intro 6462
mp 188 6455 6463
intro 6464
dne 6465
intro 6466
gen 6467
intro 6468
gen 6469
mp 6414 6424 6470
mp 203 6405 6471
intro 6472
= 189 0
imp 6474 80
= 6 189
imp 6476 80
all 6477
imp 6478 80
imp 6475 6479
imp 194 6480
all 6481
imp 872 80
= 0 189
imp 6484 80
all 6485
imp 6486 80
imp 6483 6487
ind 194
mp 872 741 844
intro 6490
dne 6491
intro 6492
mp 6488 6489 6493
= 189 189
spec 6477 1 741
refl 189
law 6497
mp 6495 6496 6498
intro 6499
intro 6500
intro 6501
gen 6502
mp 6482 6494 6503
mp 195 6473 6504
intro 6505
mp 182 6287 741
spec 106 1 741
spec 105 5 6508
mp 743 6509 2741
mp 200 6507 6510
mp 5007 5008 6511
intro 6512
intro 6513
gen 6514
gen 6515
mp 186 6506 6516
intro 6517
nz 1
law 6519
+ 5 189
= 6521 2116
+ 1 6
= 6523 1112
= 6 0
imp 6524 6525
+ 1 164
= 6527 13
= 164 5
imp 6528 6529
all 6530
spec 46 189 741
spec 6531 0 6532
spec 6526 5 6533
+ 17 6
= 6535 1
+ 164 5
= 6537 1
subst 6538 5 2116 5402 741
+ 51 13
= 1 6537
+ 51 17
+ 6542 5
= 6543 1
+ 51 18
= 6545 212
refl 6358
law 6547
subst 6546 8 13 5810 6548
+ 6542 1
+ 51 25
= 6550 6551
spec 6360 5 6361
spec 6552 1 6553
subst 6544 6358 6540 6549 6554
= 6537 13
refl 7
law 6557
subst 6556 6 2109 2132 6558
subst 6538 6357 6540 6555 6559
subst 6541 7 6540 6560 6558
+ 5 212
+ 17 2109
= 6563 1
+ 17 212
= 6565 6551
+ 108 8
+ 5 109
= 6567 6568
all 6569
spec 34 5 741
spec 6570 51 6571
spec 6566 1 6572
subst 6564 6358 6540 6549 6573
= 6535 25
refl 6521
law 6576
subst 6575 189 212 2185 6577
subst 6536 6562 6540 6574 6578
subst 6536 6540 7 6561 6579
subst 6536 7 2116 6539 6580
mp 6522 6534 6581
mp 6474 6520 6582
mp 80 741 6583
intro 6584
gen 6585
mp 175 741 6586
intro 6587
dne 6588
intro 6589
gen 6590
mp 178 6518 6591
intro 6592
spec 2144 1 741
+ 420 5
= 6595 189
subst 578 5 25 5262 851
= 6595 1
+ 51 42
s 25
s 131
= 1 6601
= 6601 1
+ 42 51
+ 367 51
= 6605 1
+ 1 6542
= 6562 6358
spec 34 1 741
spec 33 51 6609
spec 6608 17 6610
+ 1 2047
+ 5 1262
= 6613 8
spec 4553 51 4554
refl 6612
law 6616
subst 6614 2047 6542 6615 6617
= 5009 6568
spec 23 1 741
spec 22 17 6620
spec 6619 51 6621
subst 6606 6612 6607 6618 6622
subst 6606 6607 6599 6611 6623
s 42
= 1 6605
+ 42 0
s 6627
+ 367 0
s 6629
= 6630 189
add0 42
law 6632
refl 6628
law 6634
subst 6631 6627 42 6633 6635
addS 42 0
law 6637
subst 6606 6628 6625 6636 6638
refl 6604
law 6640
subst 6626 6604 6625 6639 6641
= 6601 189
refl 6600
law 6644
subst 6643 25 42 4555 6645
subst 6603 6625 6604 6642 6646
subst 6603 6604 6599 6624 6647
subst 6602 6600 6599 6648 6645
+ 1264 5
= 6650 1
+ 51 131
= 6652 212
refl 6551
law 6654
subst 6653 25 42 4555 6655
= 6351 6327
spec 6360 17 6361
spec 6657 1 6658
subst 6651 6551 6599 6656 6659
= 6595 13
= 420 1
= 1 1262
= 1262 1
= 1273 189
refl 2119
law 6666
subst 6665 2118 17 2761 6667
addS 17 0
law 6669
subst 6664 2119 164 6668 6670
refl 2047
law 6672
subst 6663 2047 164 6671 6673
subst 6662 2047 6542 6615 6674
refl 165
law 6676
subst 6661 164 6542 6675 6677
subst 6598 6550 6599 6660 6678
subst 6598 6599 6600 6649 6679
subst 6596 25 5 6597 6680
mp 166 6594 6681
intro 6682
mp 2146 741 6683
intro 6684
gen 6685
mp 103 741 6686
intro 6687
dne 6688
intro 6689
gen 6690
gen 6691
mp 172 6593 6692
intro 6693
spec 126 1 741
+ 109 5
= 6696 18
= 1873 109
= 1872 108
imp 6698 6699
= 5167 8
= 5166 5
imp 6701 6702
all 6703
spec 40 109 741
spec 6704 17 6705
spec 6700 5 6706
+ 1872 17
= 6708 1
+ 1 367
+ 129 5
= 1 6711
= 6711 1
+ 273 5
= 6714 1
+ 5 1922
spec 6570 1 6571
spec 32 108 6717
+ 17 1872
= 6719 25
refl 6568
law 6721
subst 6720 109 1922 6330 6722
+ 17 124
= 5018 6724
= 155 6567
all 6726
spec 23 5 741
spec 6727 108 6728
spec 6725 1 6729
subst 6715 6568 6716 6723 6730
subst 6715 6716 6710 6718 6731
= 6711 13
refl 155
law 6734
subst 6733 131 367 4844 6735
subst 6713 5009 6710 6732 6736
subst 6712 155 6710 6737 6735
+ 1922 5
+ 4892 17
= 6740 1
+ 1 131
+ 5 129
= 6743 8
refl 6742
law 6745
subst 6744 131 367 4844 6746
+ 4892 1
= 6748 1854
spec 22 108 6620
spec 6749 5 6750
subst 6741 6742 6710 6747 6751
= 6708 42
refl 6696
law 6754
subst 6753 109 1922 6330 6755
subst 6709 6739 6710 6752 6756
subst 6709 6710 155 6738 6757
subst 6709 155 18 741 6758
mp 6697 6707 6759
mp 110 6695 6760
intro 6761
mp 128 741 6762
intro 6763
gen 6764
mp 158 741 6765
intro 6766
dne 6767
intro 6768
gen 6769
gen 6770
gen 6771
mp 163 6694 6772
intro 6773
* 274 108
+ 6775 1
= 6776 142
imp 6777 80
all 6778
imp 6779 80
* 667 123
+ 6781 1
= 6782 6775
imp 6783 80
all 6784
imp 6785 80
* 5 108
+ 6787 303
+ 6775 6788
= 6789 142
spec 6784 6788 741
* 17 123
+ 6792 61
+ 6781 6793
= 6794 3010
= 1 1308
refl 5168
law 6797
subst 6796 5168 123 741 6798
subst 2425 123 5168 6799 3556
* 1308 5
+ 6792 6801
+ 6781 6802
* 1308 1
= 6803 6804
= 1 1872
refl 109
law 6807
subst 6806 109 17 741 6808
subst 551 17 109 6809 2225
= 6803 1
* 108 274
+ 6787 6812
+ 1837 6813
+ 61 6814
* 5168 109
* 1308 1872
= 1 6817
= 6817 1
* 4899 1922
+ 17 667
* 6821 4892
= 6822 1
+ 61 6787
+ 1837 6812
+ 6824 6825
* 5 17
+ 6827 6792
* 123 667
+ 1844 6829
+ 6828 6830
= 6831 1
+ 6787 6825
+ 61 6833
+ 6792 6830
+ 6827 6835
+ 6827 1
= 6836 6837
+ 6792 1849
+ 6792 1
+ 1844 6840
= 6839 6841
+ 6812 8
+ 6812 1
+ 5 6844
= 6843 6845
all 6846
spec 34 6787 741
spec 6847 1837 6848
spec 6842 6812 6849
refl 6834
law 6851
subst 6838 6833 6814 6850 6852
+ 6828 1
+ 6827 6840
= 6854 6855
* 17 108
+ 6857 5
+ 6858 1
+ 6857 8
= 6859 6860
all 6861
spec 23 61 741
spec 6862 6787 6863
spec 6856 6825 6864
subst 6832 6834 6815 6853 6865
* 5 1922
* 274 1922
+ 6867 6868
* 17 4892
* 667 4892
+ 6870 6871
= 6872 1
+ 6824 6868
+ 6828 6871
= 6875 6854
= 6871 1
+ 278 6775
+ 668 6781
= 6879 1
+ 1837 6775
+ 1844 6781
= 6882 1849
spec 1884 108 1885
refl 6881
law 6885
subst 6883 6775 6812 6884 6886
+ 1 6781
= 6879 6888
refl 6878
law 6890
subst 6889 278 1837 1886 6891
subst 6880 6881 6825 6887 6892
* 667 8
+ 668 670
= 6894 6895
spec 6101 1 6102
spec 6896 108 6897
subst 6877 6878 6825 6893 6898
refl 6874
law 6900
subst 6876 6868 6825 6899 6901
+ 1 6871
= 6872 6903
= 6870 1
+ 56 6787
+ 66 6792
+ 1 6792
= 6907 6908
= 67 3006
spec 63 5 741
spec 6910 1 6911
refl 6906
law 6913
subst 6909 56 61 6912 6914
* 108 8
+ 144 238
= 6916 6917
all 6918
spec 71 5 741
spec 6919 1 6920
spec 69 108 6921
subst 6905 6906 6824 6915 6922
refl 6869
law 6924
subst 6904 6867 6824 6923 6925
subst 6873 6874 6826 6902 6926
* 6821 1
+ 67 670
= 6928 6929
* 131 1
+ 238 56
= 6931 6932
all 6933
spec 77 5 741
spec 6934 274 6935
spec 6930 1922 6936
subst 6823 6869 6826 6927 6937
subst 6823 6826 6815 6866 6938
* 4899 109
* 6821 1872
= 6941 6928
refl 6940
law 6943
subst 6942 109 1922 6330 6944
* 1 1872
= 6817 6946
spec 4625 5 4626
refl 6816
law 6949
subst 6947 5168 4899 6948 6950
subst 6819 6940 6820 6945 6951
subst 6819 6820 6815 6939 6952
subst 6818 6816 6815 6953 6950
+ 1837 6787
+ 61 6955
+ 6812 6956
+ 1844 6792
+ 6827 6958
+ 6829 6959
= 6960 1
+ 6812 6955
+ 61 6962
+ 6829 6958
+ 6827 6964
= 6965 6837
= 6964 1
+ 6812 6787
+ 1837 6968
+ 6829 6792
+ 1844 6970
= 6971 1849
+ 6829 1
+ 1 6829
= 6973 6974
spec 15 6812 741
spec 6975 6787 6976
refl 6969
law 6978
subst 6972 6968 6813 6977 6979
+ 6829 1849
+ 1844 6973
= 6981 6982
* 274 968
+ 6984 8
+ 6984 1
+ 5 6986
= 6985 6987
all 6988
spec 34 6812 741
spec 6989 1837 6990
spec 6983 6787 6991
subst 6967 6969 6814 6980 6992
refl 6963
law 6994
subst 6966 6962 6814 6993 6995
+ 6829 6837
+ 6827 6973
= 6997 6998
spec 6989 61 6990
spec 6999 6955 7000
subst 6961 6963 6815 6996 7001
* 5168 1
+ 6787 7003
+ 6812 7004
+ 6829 6802
= 7006 6973
= 6802 1
+ 61 1837
+ 6787 7009
+ 6827 1844
+ 6792 7011
= 7012 1
+ 6787 1837
+ 61 7014
+ 6792 1844
+ 6827 7016
= 7017 6837
= 6840 6908
spec 15 6787 741
spec 7019 1837 7020
refl 7015
law 7022
subst 7018 7014 6955 7021 7023
+ 6792 6837
= 7025 6855
spec 6847 61 6848
spec 7026 1837 7027
subst 7013 7015 6956 7024 7028
= 6802 6840
= 6801 1
* 4899 1
* 6821 5
= 7033 1
+ 56 278
+ 66 668
= 7036 1
+ 61 278
+ 6827 668
= 7039 6837
refl 7038
law 7041
subst 7040 278 1837 1886 7042
= 7036 1890
refl 7035
law 7045
subst 7044 56 61 6912 7046
subst 7037 7038 7009 7043 7047
spec 6930 1 6936
subst 7034 7035 7009 7048 7049
= 6801 61
refl 7003
law 7052
subst 7051 5168 4899 6948 7053
subst 7031 7032 7009 7050 7054
refl 7004
law 7056
subst 7030 7003 7009 7055 7057
subst 7008 7010 6956 7029 7058
refl 7005
law 7060
subst 7007 7004 6956 7059 7061
+ 1 6802
= 6803 7063
+ 6775 7004
refl 7065
law 7066
subst 7064 6775 6812 6884 7067
subst 6811 7005 6957 7062 7068
subst 6811 6957 6815 7002 7069
subst 6811 6815 6816 6954 7070
subst 6805 109 17 6810 7071
subst 6795 5168 123 6800 7072
mp 6790 6791 7073
intro 7074
mp 6786 741 7075
intro 7076
gen 7077
mp 112 741 7078
intro 7079
dne 7080
mp 6780 741 7081
intro 7082
gen 7083
mp 127 741 7084
intro 7085
dne 7086
intro 7087
intro 7088
gen 7089
gen 7090
gen 7091
gen 7092
mp 154 6774 7093
intro 7094
+ 1796 1
= 7096 129
imp 7097 80
all 7098
imp 7099 80
+ 1807 1
= 7101 1796
imp 7102 80
all 7103
imp 7104 80
+ 1796 8
= 7106 129
spec 7103 8 741
+ 1807 18
= 7109 1922
= 7109 5180
= 7109 1
+ 5 1987
+ 1 7113
+ 5168 109
+ 1308 1872
= 1 7116
= 7116 1
+ 4899 1922
+ 6821 4892
= 7120 1
+ 1 1987
+ 5 7122
spec 32 1987 6717
+ 274 1922
+ 5 7125
+ 667 4892
+ 17 7127
= 7128 25
= 7127 1
+ 1 1796
+ 5 1807
= 7132 8
spec 4625 108 4626
refl 7131
law 7135
subst 7133 1796 1987 7134 7136
+ 968 8
+ 5 4754
= 7138 7139
all 7140
spec 34 274 741
spec 7141 1 7142
spec 4510 108 7143
subst 7130 7131 7122 7137 7144
refl 7126
law 7146
subst 7129 7125 7122 7145 7147
+ 6821 1
+ 17 3414
= 7149 7150
spec 6727 274 6728
spec 7151 1922 7152
subst 7121 7126 7123 7148 7153
subst 7121 7123 7114 7124 7154
+ 4899 109
+ 6821 1872
= 7157 7149
refl 7156
law 7159
subst 7158 109 1922 6330 7160
+ 1 1872
= 7116 7162
refl 7115
law 7164
subst 7163 5168 4899 6948 7165
subst 7118 7156 7119 7161 7166
subst 7118 7119 7114 7155 7167
subst 7117 7115 7114 7168 7165
+ 1987 13
+ 5529 4976
= 7171 1
+ 1 4899
+ 108 7173
+ 5 6821
+ 123 7175
= 7176 1
+ 108 4899
+ 1 7178
+ 123 6821
+ 5 7180
= 7181 8
+ 123 25
= 7183 6724
spec 6340 5 6341
spec 7184 274 7185
refl 7179
law 7187
subst 7182 7178 7113 7186 7188
spec 6340 1 6341
spec 1855 4899 7190
subst 7177 7179 7114 7189 7191
+ 274 13
+ 108 7193
+ 667 4976
+ 123 7195
= 7196 124
= 7195 1
+ 1 5168
+ 5 1308
= 7200 8
refl 7199
law 7202
subst 7201 5168 4899 6948 7203
spec 4510 5 7143
subst 7198 7199 7173 7204 7205
refl 7194
law 7207
subst 7197 7193 7173 7206 7208
+ 5529 1
+ 123 3414
= 7210 7211
= 5854 6337
all 7213
spec 23 108 741
spec 7214 274 7215
spec 7212 13 7216
subst 7172 7194 7174 7209 7217
subst 7172 7174 7114 7192 7218
+ 1987 8
+ 5529 18
= 7221 7210
refl 7220
law 7223
subst 7222 8 13 5810 7224
+ 1 18
= 7109 7226
refl 7106
law 7228
subst 7227 1796 1987 7134 7229
subst 7112 7220 7170 7225 7230
subst 7112 7170 7114 7219 7231
subst 7112 7114 7115 7169 7232
subst 7111 109 17 6810 7233
subst 7110 5168 123 6800 7234
mp 7107 7108 7235
intro 7236
mp 7105 741 7237
intro 7238
gen 7239
mp 112 741 7240
intro 7241
dne 7242
mp 7100 741 7243
intro 7244
gen 7245
mp 127 741 7246
intro 7247
dne 7248
intro 7249
intro 7250
gen 7251
gen 7252
gen 7253
gen 7254
mp 141 7095 7255
intro 7256
= 1853 17
spec 3411 8 741
+ 274 18
= 7260 1
= 7260 13
= 1 5166
refl 1872
law 7264
subst 7263 1872 108 741 7265
refl 108
law 7267
subst 1487 108 1872 7266 7268
+ 1 4892
+ 5166 5
= 1 7271
= 7271 1
+ 5030 5
= 7274 1
+ 5 1267
spec 32 123 6717
+ 17 5168
= 7278 25
spec 1955 1 1956
refl 1854
law 7281
subst 7279 124 1267 7280 7282
+ 17 1953
= 5031 7284
spec 6727 123 6728
spec 7285 1 7286
subst 7275 1854 7276 7283 7287
subst 7275 7276 7270 7277 7288
= 7271 13
spec 1955 5 1956
refl 1873
law 7292
subst 7290 1872 4892 7291 7293
subst 7273 6748 7270 7289 7294
subst 7272 1873 7270 7295 7293
+ 123 13
+ 274 4976
= 7298 1
+ 5 5166
= 7300 8
refl 7162
law 7302
subst 7301 1872 4892 7291 7303
spec 4511 1 4512
spec 6339 5 7305
subst 7299 7162 7270 7304 7306
= 7260 1953
refl 1853
law 7309
subst 7308 8 13 5810 7310
subst 7261 7297 7270 7307 7311
subst 7261 7270 1873 7296 7312
subst 7262 1872 108 7269 7313
subst 7261 109 17 6810 7314
mp 7258 7259 7315
intro 7316
mp 3413 741 7317
intro 7318
gen 7319
mp 112 741 7320
intro 7321
dne 7322
mp 2060 741 7323
intro 7324
gen 7325
mp 112 741 7326
intro 7327
dne 7328
intro 7329
intro 7330
gen 7331
gen 7332
gen 7333
mp 122 7257 7334
intro 7335
= 2116 1
spec 102 0 741
= 2118 1
subst 7339 5 1 741 2122
mp 7337 7338 7340
intro 7341
intro 7342
gen 7343
gen 7344
mp 107 7336 7345
intro 7346
= 1245 189
spec 96 51 741
= 1 6
subst 7350 189 212 2185 6498
subst 2175 212 189 7351 2171
mp 7348 7349 7352
intro 7353
gen 7354
mp 99 7347 7355
intro 7356
spec 91 1 741
mp 3 7358 1553
intro 7359
gen 7360
mp 94 7357 7361
intro 7362
= 1112 1
spec 86 0 741
mp 7364 7365 1780
intro 7366
gen 7367
mp 89 7363 7368
intro 7369
= 1119 0
spec 81 0 741
mp 7371 7372 1783
intro 7373
gen 7374
mp 84 7370 7375
intro 7376
* 333 5
= 7378 1
* 1 18
* 5 333
= 7381 1
+ 3006 61
+ 6787 6827
= 7384 1
+ 67 61
+ 144 6827
= 7387 2839
spec 63 1 741
spec 62 5 7389
refl 7386
law 7391
subst 7388 61 56 7390 7392
+ 1 6827
= 7384 7394
spec 62 17 7389
refl 7383
law 7397
subst 7395 3006 67 7396 7398
subst 7385 7386 74 7393 7399
* 5 109
+ 6787 56
= 7401 7402
spec 71 1 741
spec 70 17 7404
spec 7403 5 7405
subst 7382 7383 74 7400 7406
* 333 1
* 1 333
= 7408 7409
spec 63 18 741
spec 7410 1 7411
subst 7379 7380 74 7407 7412
gen 7413
gen 7414
gen 7415
mp 78 7377 7416
intro 7417
* 17 6521
* 17 189
+ 66 7420
= 7419 7421
imp 69 7422
all 7423
* 5 1112
+ 56 1755
= 7425 7426
ind 69
* 17 2116
= 7429 1
= 66 1
+ 56 0
+ 66 0
= 7433 439
= 1 2818
mul0 5
law 7436
refl 1755
law 7438
subst 7435 1755 0 7437 7439
refl 7432
law 7441
subst 7434 0 1755 7440 7442
= 1 7433
add0 56
law 7445
subst 7444 7432 56 7446 7442
subst 7431 7432 7426 7443 7447
= 7429 67
refl 7425
law 7450
subst 7449 1112 1 1780 7451
subst 7430 56 7426 7448 7452
mp 7427 7428 7453
* 108 6535
= 7455 1
* 17 9
s 18
* 108 7458
= 7459 1
+ 65 17
* 108 18
+ 7462 108
= 7463 1
+ 68 17
+ 464 144
+ 7466 108
= 7467 1
+ 67 17
+ 66 7469
+ 144 108
+ 464 7471
= 7472 465
* 108 6
= 1 7474
mulS 17 1
law 7476
refl 7420
law 7478
subst 7475 7420 7469 7477 7479
refl 7470
law 7481
subst 7473 7469 7420 7480 7482
+ 7466 1
+ 464 2839
= 7484 7485
+ 3164 1
+ 523 8
= 7487 7488
all 7489
spec 23 66 741
spec 7490 67 7491
spec 7486 17 7492
subst 7468 7470 7421 7483 7493
= 7463 1922
refl 7461
law 7496
subst 7495 65 68 741 7497
subst 7464 7465 7421 7494 7498
mulS 17 8
law 7500
subst 7460 7461 7421 7499 7501
= 7455 238
addS 5 1
law 7504
refl 7419
law 7506
subst 7503 6521 9 7505 7507
subst 7456 7457 7421 7502 7508
intro 7509
gen 7510
mp 7424 7454 7511
gen 7512
gen 7513
mp 72 7418 7514
intro 7515
* 5 189
* 189 5
= 7517 7518
imp 62 7519
all 7520
= 1119 48
ind 62
= 1755 1
= 1 614
refl 48
law 7526
subst 7525 48 0 2763 7527
subst 7524 0 48 7528 1783
mp 7522 7523 7529
* 17 6
= 7531 1
+ 56 5
+ 66 17
= 7534 1
+ 61 5
* 6 17
= 1 7537
spec 59 1 741
spec 58 5 7539
refl 7518
law 7541
subst 7538 7518 7536 7540 7542
= 7534 42
refl 7533
law 7545
subst 7544 56 61 741 7546
subst 7535 7536 7518 7543 7547
mulS 5 1
law 7549
subst 7532 7533 7518 7548 7550
intro 7551
gen 7552
mp 7521 7530 7553
gen 7554
mp 64 7516 7555
intro 7556
* 6 189
+ 7517 189
= 7558 7559
imp 58 7560
all 7561
+ 1119 0
= 4236 7563
ind 58
= 4240 1
+ 1755 0
= 1 7567
add0 1119
law 7569
refl 7563
law 7571
subst 7568 7563 1119 7570 7572
= 1 1755
refl 1119
law 7575
subst 7574 1119 0 1783 7576
subst 835 1119 7563 7573 7577
subst 7566 0 7563 7578 4244
mp 7564 7565 7579
* 164 6
= 7581 1
+ 3444 164
= 7583 1
+ 57 6
+ 66 5
+ 7586 164
= 7587 1
+ 57 5
s 7589
+ 7586 17
s 7591
= 7592 1
+ 7533 1
s 7594
+ 7534 5
s 7596
= 7597 1
+ 7533 189
+ 7534 6
= 7600 6523
= 1 7531
refl 7517
law 7603
subst 7602 7517 7533 7550 7604
refl 7599
law 7606
subst 7601 7533 7517 7605 7607
= 1 7600
addS 7533 1
law 7610
subst 7609 7599 7595 7611 7607
subst 7598 7599 7559 7608 7612
= 7592 189
+ 7586 1
+ 439 5
= 7615 7616
+ 3096 1
+ 465 5
= 7618 7619
all 7620
spec 29 56 741
spec 7621 1 7622
spec 7617 5 7623
refl 7590
law 7625
subst 7614 7589 7594 7624 7626
subst 7593 7595 7559 7613 7627
addS 57 5
law 7629
subst 7588 7590 7559 7628 7630
= 7583 6527
subst 7632 55 57 741 4368
subst 7584 7585 7559 7631 7633
mulS 6 1
law 7635
subst 7582 4366 7559 7634 7636
intro 7637
gen 7638
mp 7562 7580 7639
gen 7640
mp 60 7557 7641
intro 7642
= 1768 1
+ 1119 1
+ 1755 5
= 7646 1
= 7646 13
refl 7645
law 7649
subst 7648 1119 0 1783 7650
subst 7647 2 1 1553 7651
mulS 1 0
law 7653
subst 7644 7645 1 7652 7654
gen 7655
mp 54 7643 7656
intro 7657
* 0 189
= 7659 0
imp 49 7660
all 7661
* 0 0
= 7663 0
ind 49
mul0 0
law 7666
mp 7664 7665 7667
* 0 6
= 7669 1
+ 48 0
+ 614 0
= 7672 1
add0 48
law 7674
subst 7673 48 0 741 7675
mulS 0 1
law 7677
subst 7670 7671 0 7676 7678
intro 7679
gen 7680
mp 7662 7668 7681
mp 50 7658 7682
intro 7683
= 109 25
imp 7685 2649
= 124 8
imp 7687 3179
all 7688
spec 40 17 741
spec 7689 5 7690
spec 7686 1 7691
= 367 1
spec 14 5 2170
subst 7693 13 8 7694 741
subst 5269 42 8 7695 4555
mp 36 7692 7696
intro 7697
gen 7698
gen 7699
gen 7700
mp 47 7684 7701
intro 7702
+ 17 189
= 7704 6521
imp 7705 37
imp 38 7706
all 7707
= 2116 1112
imp 7709 100
ind 38
subst 7339 1112 1 1780 741
subst 539 2116 1 7712 5402
intro 7713
mp 7710 7711 7714
= 6600 9
inj 25 8
law 7717
+ 108 6
= 7719 1
subst 7720 6521 9 7505 741
= 1 7719
addS 17 1
law 7723
refl 7704
law 7725
subst 7722 7704 6600 7724 7726
subst 6603 7704 9 7721 7727
mp 7716 7718 7728
mp 36 741 7729
intro 7730
intro 7731
gen 7732
mp 7708 7715 7733
gen 7734
gen 7735
mp 41 7703 7736
intro 7737
+ 108 18
= 7739 1
+ 333 5
= 7741 1
+ 4976 1
+ 17 109
= 350 7744
spec 6727 17 6728
spec 7745 1 7746
= 7741 13
refl 19
law 7749
subst 7748 18 4976 4990 7750
subst 7742 7743 31 7747 7751
= 1 7741
+ 333 1
+ 108 25
= 7754 7755
spec 1875 5 1876
spec 7756 1 7757
subst 7753 19 20 7758 7750
subst 7740 19 31 7752 7759
gen 7760
gen 7761
gen 7762
mp 35 7738 7763
intro 7764
+ 17 13
+ 131 17
= 1 7767
spec 1875 1 1876
spec 6726 5 7769
refl 26
law 7771
subst 7768 26 7766 7770 7772
= 7739 109
refl 20
law 7775
subst 7774 8 13 5810 7776
subst 7740 7766 26 7773 7777
subst 7742 20 26 7778 7758
gen 7779
gen 7780
gen 7781
mp 30 7765 7782
intro 7783
+ 18 189
+ 17 6521
= 7785 7786
imp 21 7787
all 7788
+ 8 0
+ 5 1112
= 7790 7791
ind 21
+ 18 0
= 7794 1
= 18 25
= 1 2116
refl 1112
law 7798
subst 7797 1112 1 1780 7799
subst 7796 1 1112 7800 5404
add0 8
law 7802
subst 7795 8 7791 7801 7803
mp 7792 7793 7804
+ 333 6
= 7806 1
s 19
s 7741
= 7809 1
s 20
s 7739
= 7812 1
+ 17 9
+ 108 7458
= 7815 109
= 1 6535
subst 7817 6521 9 7505 6577
refl 7814
law 7819
subst 7816 9 6521 7818 7820
= 1 7815
addS 17 8
law 7823
subst 7822 7814 7811 7824 7820
subst 7813 7814 7786 7821 7825
= 7809 189
refl 7808
law 7828
subst 7827 19 20 741 7829
subst 7810 7811 7786 7826 7830
addS 18 1
law 7832
subst 7807 7808 7786 7831 7833
intro 7834
gen 7835
mp 7789 7805 7836
gen 7837
gen 7838
mp 24 7784 7839
intro 7840
+ 189 5
= 6521 7842
imp 14 7843
all 7844
= 1112 2
ind 14
subst 7337 1 2 1556 1780
mp 7846 7847 7848
= 7458 1
s 13
+ 6 17
= 1 7852
spec 11 1 741
spec 10 5 7854
refl 7842
law 7856
subst 7853 7842 7851 7855 7857
= 7458 189
refl 9
law 7860
subst 7859 8 13 741 7861
subst 7850 7851 7842 7858 7862
subst 6536 9 7842 7863 7505
intro 7864
gen 7865
mp 7845 7849 7866
gen 7867
mp 16 7841 7868
intro 7869
+ 6 189
s 6521
= 7871 7872
imp 10 7873
all 7874
+ 189 0
= 7876 2176
ind 10
+ 6 0
= 7879 1
subst 6476 1 1112 7800 6498
add0 189
law 7882
subst 7880 189 2176 7881 7883
mp 7877 7878 7884
+ 164 6
= 7886 1
s 7
s 6537
= 7889 1
s 9
s 7458
= 7892 189
refl 7891
law 7894
subst 7893 9 6521 7818 7895
= 7889 189
refl 7888
law 7898
subst 7897 7 9 741 7899
subst 7890 7891 7872 7896 7900
addS 6 1
law 7902
subst 7887 7888 7872 7901 7903
intro 7904
gen 7905
mp 7875 7885 7906
gen 7907
mp 12 7870 7908
intro 7909
+ 0 189
= 7911 189
imp 3 7912
all 7913
= 1109 0
ind 3
mp 7915 7916 1111
+ 0 6
= 7918 1
s 2
s 1514
= 7921 189
refl 7920
law 7923
subst 7922 2 1 741 7924
addS 0 1
law 7926
subst 7919 7920 189 7925 7927
intro 7928
gen 7929
mp 7914 7917 7930
mp 4 7910 7931"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 5 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (Nat.succ n0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → ((n2 + n3) = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (n1 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = (Nat.succ n0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n1) = (Nat.succ n0)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0))))) → ((((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → ((n2 + n3) = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (n3 = 0))) → (n1 = n3)))))))) :=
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
