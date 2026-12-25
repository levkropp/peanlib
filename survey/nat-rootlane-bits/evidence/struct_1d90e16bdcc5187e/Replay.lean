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
v n9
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
v n6
s 72
+ 73 3
v n7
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
= 32 0
= 13 0
imp 104 105
+ 1 3
= 107 39
imp 108 9
all 109
imp 110 9
v n5
= 31 112
imp 113 9
all 114
imp 115 9
* 39 32
+ 117 3
= 118 72
imp 119 9
imp 116 120
imp 121 9
imp 122 9
all 123
imp 124 9
imp 111 125
imp 126 9
imp 106 127
imp 128 9
s 39
+ 130 3
= 131 78
imp 132 9
all 133
imp 134 9
+ 83 39
= 13 136
imp 137 9
all 138
imp 139 9
imp 140 9
imp 135 141
imp 142 9
imp 143 9
imp 71 144
imp 145 9
imp 146 9
imp 22 147
imp 148 9
imp 149 9
all 150
imp 151 9
imp 152 9
all 153
imp 154 9
= 5 0
= 3 0
imp 156 157
= 107 13
imp 159 9
all 160
imp 161 9
= 31 32
imp 163 9
all 164
imp 165 9
* 13 5
+ 167 3
= 168 72
imp 169 9
imp 166 170
imp 171 9
imp 172 9
all 173
imp 174 9
imp 162 175
imp 176 9
imp 158 177
imp 178 9
= 13 3
imp 179 180
imp 155 181
imp 129 182
imp 103 183
all 184
all 185
all 186
all 187
all 188
all 189"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 160 5
imp 174 89
all 175
imp 176 89
imp 104 89
imp 177 178
all 179
all 180
= 1 0
imp 182 89
s 1
= 5 184
imp 185 89
all 186
imp 187 89
imp 183 188
all 189
imp 108 89
= 8 17
imp 192 89
all 193
imp 194 89
imp 191 195
all 196
all 197
imp 178 177
imp 108 199
all 200
all 201
imp 195 104
imp 108 203
all 204
all 205
+ 51 1
= 207 5
imp 208 89
all 209
imp 210 89
imp 211 188
all 212
= 7 17
imp 214 89
all 215
imp 216 89
imp 191 217
all 218
all 219
s 127
+ 221 1
v n5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 221 5
+ 229 112
= 230 223
* 221 1
+ 232 17
= 233 223
imp 234 195
imp 231 235
imp 228 236
all 237
all 238
all 239
all 240
all 241
all 242
s 112
+ 244 1
= 245 223
imp 246 89
all 247
imp 248 89
* 127 112
+ 250 17
= 251 223
imp 252 89
imp 249 253
imp 254 89
= 7 223
imp 256 89
all 257
imp 258 89
* 127 5
+ 260 1
= 261 223
imp 262 89
imp 259 263
imp 264 89
= 112 5
= 17 1
imp 267 89
imp 266 268
imp 269 89
imp 265 270
imp 255 271
all 272
all 273
all 274
all 275
all 276
all 277
= 17 0
= 5 0
imp 279 280
= 207 112
imp 282 89
all 283
imp 284 89
= 7 127
imp 286 89
all 287
imp 288 89
* 112 17
+ 290 1
= 291 127
imp 292 89
imp 289 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 285 298
imp 299 89
imp 281 300
imp 301 89
imp 279 182
+ 148 1
= 304 127
imp 305 89
imp 289 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 285 311
imp 312 89
imp 303 313
imp 314 89
imp 315 104
imp 302 316
all 317
all 318
all 319
all 320
= 160 244
imp 322 89
all 323
imp 324 89
* 244 1
+ 326 17
= 327 127
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
= 7 244
imp 335 89
all 336
imp 337 89
+ 326 5
= 339 127
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 346 104
imp 334 347
all 348
all 349
all 350
all 351
* 159 112
s 353
= 7 354
imp 355 89
all 356
imp 357 89
* 1 354
+ 359 5
= 127 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
* 354 1
+ 368 5
= 369 127
imp 370 89
all 371
imp 372 89
imp 373 89
imp 358 374
imp 375 89
imp 367 376
all 377
all 378
all 379
all 380
* 244 127
s 382
= 160 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 17
= 223 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
= 7 383
imp 397 89
all 398
imp 399 89
+ 388 5
= 223 401
imp 402 89
all 403
imp 404 89
imp 405 89
imp 400 406
imp 407 89
imp 408 104
imp 396 409
all 410
all 411
all 412
all 413
all 414
s 51
+ 416 1
* 51 5
s 418
= 417 419
imp 420 89
all 421
imp 422 89
* 1 419
+ 424 51
= 17 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 423 430
imp 431 89
= 160 0
imp 433 89
all 434
imp 435 89
v n6
* 5 437
s 438
+ 439 1
s 159
* 441 112
s 442
= 440 443
imp 444 89
all 445
imp 446 89
* 1 443
+ 448 438
= 127 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 447 454
imp 455 89
imp 367 456
imp 436 457
all 458
all 459
= 245 419
imp 461 89
all 462
imp 463 89
+ 424 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 464 470
imp 471 89
imp 472 89
imp 460 473
imp 474 89
imp 475 89
imp 432 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 1 51
imp 484 485
all 486
all 487
= 207 6
imp 489 89
all 490
imp 491 89
all 492
= 339 17
imp 494 89
all 495
imp 496 89
imp 497 89
imp 338 498
imp 499 89
imp 500 89
all 501
imp 502 89
all 503
all 504
imp 376 367
all 506
all 507
all 508
all 509
imp 367 89
all 511
imp 512 89
all 513
all 514
all 515
s 437
= 160 517
imp 518 89
all 519
imp 520 89
v n7
* 5 522
s 523
+ 524 1
= 525 443
imp 526 89
all 527
imp 528 89
+ 448 523
= 127 530
imp 531 89
all 532
imp 533 89
imp 534 89
imp 529 535
imp 536 89
imp 367 537
imp 521 538
all 539
all 540
s 221
* 542 5
s 543
= 245 544
imp 545 89
all 546
imp 547 89
* 1 544
+ 549 112
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 548 555
imp 556 89
imp 557 89
imp 541 558
imp 559 89
imp 560 89
imp 432 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
= 160 522
imp 570 89
all 571
imp 572 89
v n8
* 5 574
s 575
+ 576 1
= 577 443
imp 578 89
all 579
imp 580 89
+ 448 575
= 127 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 581 587
imp 588 89
imp 367 589
imp 573 590
all 591
all 592
* 224 5
s 594
= 245 595
imp 596 89
all 597
imp 598 89
* 1 595
+ 600 112
= 17 601
imp 602 89
all 603
imp 604 89
imp 605 89
imp 599 606
imp 607 89
imp 608 89
imp 593 609
imp 610 89
imp 611 89
imp 432 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
* 1 112
= 5 621
imp 622 89
imp 620 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 569 628
all 629
all 630
all 631
= 222 595
imp 633 89
all 634
imp 635 89
+ 600 127
= 17 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 89
imp 593 645
imp 646 89
imp 647 89
imp 432 648
imp 649 89
imp 650 89
all 651
imp 652 89
imp 653 89
all 654
imp 655 89
imp 620 104
imp 656 657
all 658
all 659
all 660
all 661
= 112 0
imp 663 182
= 207 127
imp 665 89
all 666
imp 667 89
= 261 437
imp 669 89
imp 259 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 668 675
imp 676 89
imp 664 677
imp 678 89
imp 663 279
+ 250 1
= 681 437
imp 682 89
imp 259 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 668 688
imp 689 89
imp 680 690
imp 691 89
= 127 0
imp 693 663
= 207 223
imp 695 89
all 696
imp 697 89
= 7 437
imp 699 89
all 700
imp 701 89
* 223 127
+ 703 1
= 704 522
imp 705 89
imp 702 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 698 711
imp 712 89
imp 694 713
imp 714 89
imp 693 182
* 223 5
+ 717 1
= 718 522
imp 719 89
imp 702 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 698 725
imp 726 89
imp 716 727
imp 728 89
= 112 1
imp 729 730
imp 715 731
= 223 0
imp 733 280
= 207 437
imp 735 89
all 736
imp 737 89
= 7 522
imp 739 89
all 740
imp 741 89
* 437 17
+ 743 1
= 744 574
imp 745 89
imp 742 746
imp 747 89
imp 748 89
all 749
imp 750 89
imp 738 751
imp 752 89
imp 734 753
imp 754 89
imp 733 182
* 437 5
+ 757 1
= 758 574
imp 759 89
imp 742 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 738 765
imp 766 89
imp 756 767
imp 768 89
imp 769 104
imp 755 770
all 771
v n9
= 291 773
imp 774 89
imp 289 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 285 780
imp 781 89
imp 281 782
imp 783 89
= 304 773
imp 785 89
imp 289 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 285 791
imp 792 89
imp 303 793
imp 794 89
imp 795 104
imp 784 796
all 797
all 798
hyp
spec 320 223 800
spec 799 112 801
spec 772 17 802
spec 732 1 803
mp 692 804 800
imp 182 280
* 5 17
+ 807 1
= 808 522
imp 809 89
imp 217 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 211 815
imp 816 89
imp 806 817
imp 818 89
= 160 773
imp 820 89
all 821
imp 822 89
* 5 416
s 824
+ 825 1
= 826 443
imp 827 89
all 828
imp 829 89
+ 448 824
= 127 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 830 836
imp 837 89
imp 367 838
imp 823 839
all 840
all 841
+ 517 1
s 522
* 844 5
s 845
= 843 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 437
= 17 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
imp 859 89
imp 842 860
imp 861 89
imp 862 89
imp 432 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
= 222 846
imp 872 89
all 873
imp 874 89
+ 851 127
= 17 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 875 881
imp 882 89
imp 883 89
imp 842 884
imp 885 89
imp 886 89
imp 432 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
v n10
= 160 896
imp 897 89
all 898
imp 899 89
imp 900 839
all 901
all 902
+ 224 1
s 574
* 905 5
s 906
= 904 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 223
= 17 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 920 89
imp 903 921
imp 922 89
imp 923 89
imp 432 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
= 245 907
imp 933 89
all 934
imp 935 89
+ 912 112
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 903 945
imp 946 89
imp 947 89
imp 432 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 267
imp 932 957
v n11
= 160 959
imp 960 89
all 961
imp 962 89
imp 963 839
all 964
all 965
s 773
* 967 5
s 968
= 222 969
imp 970 89
all 971
imp 972 89
* 1 969
+ 974 127
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 973 980
imp 981 89
imp 982 89
imp 966 983
imp 984 89
imp 985 89
imp 432 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
= 245 969
imp 995 89
all 996
imp 997 89
+ 974 112
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
imp 966 1007
imp 1008 89
imp 1009 89
imp 432 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 104
imp 994 1019
all 1020
imp 573 839
all 1022
all 1023
imp 1024 645
imp 1025 89
imp 1026 89
imp 432 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1024 609
imp 1036 89
imp 1037 89
imp 432 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 104
imp 1035 1047
all 1048
all 1049
spec 661 416 800
spec 1050 127 1051
spec 1021 5 1052
spec 958 112 1053
mp 895 1054 800
mp 871 1055 800
subst 819 5 112 1056 800
mp 679 805 1057
intro 1058
intro 1059
intro 1060
intro 1061
gen 1062
gen 1063
gen 1064
gen 1065
gen 1066
gen 1067
intro 1068
= 160 844
imp 1070 89
all 1071
imp 1072 89
imp 1073 590
all 1074
all 1075
s 224
* 1077 5
s 1078
= 222 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
imp 1092 89
imp 1076 1093
imp 1094 89
imp 1095 89
imp 432 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
= 245 1079
imp 1105 89
all 1106
imp 1107 89
+ 1084 112
= 17 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 1116 89
imp 1076 1117
imp 1118 89
imp 1119 89
imp 432 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 104
imp 1104 1129
all 1130
all 1131
imp 660 1132
all 1133
imp 436 538
all 1135
all 1136
= 222 419
imp 1138 89
all 1139
imp 1140 89
+ 424 127
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 89
imp 1137 1150
imp 1151 89
imp 1152 89
imp 432 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1137 473
imp 1162 89
imp 1163 89
imp 432 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 104
imp 1161 1173
all 1174
all 1175
ind 660
= 1 5
imp 436 590
all 1179
all 1180
imp 1181 473
imp 1182 89
imp 1183 89
imp 432 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 485
spec 487 17 800
spec 1193 1 1194
mp 1172 1195 800
refl 1
law 1197
subst 1178 1 51 1196 1198
spec 1193 5 1194
mp 1161 1200 800
subst 267 51 1 1199 1201
intro 1202
intro 1203
gen 1204
gen 1205
mp 1176 1177 1206
= 160 574
imp 1208 89
all 1209
imp 1210 89
* 5 773
s 1212
+ 1213 1
= 1214 443
imp 1215 89
all 1216
imp 1217 89
+ 448 1212
= 127 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 367 1226
imp 1211 1227
all 1228
all 1229
* 517 5
s 1231
= 245 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 112
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1230 1246
imp 1247 89
imp 1248 89
imp 432 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
* 1 127
= 17 1258
imp 1259 89
imp 1257 1260
imp 1261 89
imp 1262 89
all 1263
= 160 905
imp 1265 89
all 1266
imp 1267 89
imp 1268 1227
all 1269
all 1270
s 517
* 1272 5
s 1273
= 245 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 112
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 89
imp 1271 1288
imp 1289 89
imp 1290 89
imp 432 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
* 5 896
s 1300
+ 1301 1
= 1302 443
imp 1303 89
all 1304
imp 1305 89
+ 448 1300
= 127 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 367 1314
imp 823 1315
all 1316
all 1317
= 245 846
imp 1319 89
all 1320
imp 1321 89
+ 851 112
= 17 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1322 1328
imp 1329 89
imp 1330 89
imp 1318 1331
imp 1332 89
imp 1333 89
imp 432 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
* 1 223
= 5 1343
imp 1344 89
imp 1342 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1299 1350
imp 521 1315
all 1352
all 1353
imp 1354 558
imp 1355 89
imp 1356 89
imp 432 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
* 5 959
s 1366
+ 1367 1
= 1368 443
imp 1369 89
all 1370
imp 1371 89
+ 448 1366
= 127 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 367 1380
imp 573 1381
all 1382
all 1383
imp 1384 609
imp 1385 89
imp 1386 89
imp 432 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
* 1 437
= 5 1396
imp 1397 89
imp 1395 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1365 1403
all 1404
spec 631 112 800
spec 1405 17 1406
spec 1351 5 1407
mp 1104 1408 800
= 17 1343
imp 1410 89
imp 1342 1411
imp 1412 89
imp 1413 89
all 1414
= 222 1274
imp 1416 89
all 1417
imp 1418 89
+ 1279 127
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1427 89
imp 1271 1428
imp 1429 89
imp 1430 89
imp 432 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
= 160 967
imp 1440 89
all 1441
imp 1442 89
imp 1443 1315
all 1444
all 1445
s 844
* 1447 5
s 1448
= 245 1449
imp 1450 89
all 1451
imp 1452 89
* 1 1449
+ 1454 112
= 17 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1453 1460
imp 1461 89
imp 1462 89
imp 1446 1463
imp 1464 89
imp 1465 89
imp 432 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 900 1381
all 1475
all 1476
imp 1477 945
imp 1478 89
imp 1479 89
imp 432 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 1398
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1474 1493
imp 521 1381
all 1495
all 1496
imp 1497 558
imp 1498 89
imp 1499 89
imp 432 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
v n12
* 5 1509
s 1510
+ 1511 1
= 1512 443
imp 1513 89
all 1514
imp 1515 89
+ 448 1510
= 127 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1516 1522
imp 1523 89
imp 367 1524
imp 573 1525
all 1526
all 1527
imp 1528 609
imp 1529 89
imp 1530 89
imp 432 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
* 1 522
= 5 1540
imp 1541 89
imp 1539 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1508 1547
all 1548
spec 631 127 800
spec 1549 112 1550
spec 1494 5 1551
mp 1439 1552 800
= 112 17
= 127 1
* 5 223
* 17 437
= 1557 1
= 1 112
mp 1410 800 800
intro 1560
intro 1561
mp 1412 800 1562
intro 1563
dne 1564
refl 17
law 1566
subst 1559 17 1343 1565 1567
= 1557 1396
imp 1318 884
imp 1570 89
imp 1571 89
imp 432 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1477 921
imp 1581 89
imp 1582 89
imp 432 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1488 267
imp 1591 1592
imp 963 1525
all 1594
all 1595
imp 1596 983
imp 1597 89
imp 1598 89
imp 432 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1596 1007
imp 1608 89
imp 1609 89
imp 432 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 104
imp 1607 1619
all 1620
spec 1621 5 800
spec 1593 1 1622
= 112 1556
imp 1624 89
imp 1580 1625
mp 1580 800 800
intro 1627
intro 1628
mp 1626 800 1629
intro 1630
dne 1631
mp 1580 1623 1632
mp 1342 800 800
intro 1634
intro 1635
mp 1412 800 1636
intro 1637
dne 1638
mp 1342 1633 1639
refl 1556
law 1641
subst 1569 5 1 1640 1642
subst 1558 1343 17 1568 1643
mp 1624 800 800
intro 1645
intro 1646
mp 1626 800 1647
intro 1648
dne 1649
subst 1555 1556 17 1644 1650
mp 1554 800 1651
intro 1652
gen 1653
mp 1415 1553 1654
intro 1655
dne 1656
mp 37 800 1657
intro 1658
gen 1659
mp 1264 1409 1660
intro 1661
dne 1662
intro 1663
intro 1664
gen 1665
gen 1666
intro 1667
gen 1668
mp 1134 1207 1669
gen 1670
mp 662 1069 1671
intro 1672
imp 1264 89
= 112 1343
imp 1675 89
imp 1342 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
* 224 17
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 112 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 89
all 1697
= 223 360
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 358 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
all 1708
spec 515 5 800
spec 1709 1 1710
spec 513 112 1711
= 127 1396
imp 1713 89
imp 1488 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
spec 1717 1 800
= 127 425
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 423 1725
imp 1726 89
= 437 360
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 358 1732
imp 1733 89
= 437 1219
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1218 1739
imp 1740 89
imp 1734 1741
imp 1211 1742
all 1743
all 1744
= 160 1232
imp 1746 89
all 1747
imp 1748 89
+ 1237 17
= 127 1750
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
imp 1727 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
spec 1340 17 800
* 51 17
s 1768
= 417 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 51
= 112 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
* 159 127
s 1783
= 7 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 5
= 223 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
* 441 127
s 1798
= 577 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 575
= 223 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1797 1812
imp 573 1813
all 1814
all 1815
imp 1816 1697
imp 1817 89
imp 1818 89
imp 1782 1819
imp 1820 89
spec 1764 5 800
mp 1782 800 800
= 245 905
imp 1824 89
all 1825
imp 1826 89
* 244 223
s 1828
= 7 1829
imp 1830 89
all 1831
imp 1832 89
* 1 1829
+ 1834 5
= 437 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1833 1840
imp 1841 89
s 244
* 1843 223
s 1844
= 1214 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 1212
= 437 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1842 1858
imp 1827 1859
* 159 437
s 1861
= 7 1862
imp 1863 89
all 1864
imp 1865 89
* 1 1862
+ 1867 5
= 522 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1866 1873
imp 1874 89
* 441 437
s 1876
= 1302 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 1300
= 522 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
imp 1875 1890
imp 1443 1891
all 1892
spec 1893 5 800
spec 1860 1 1894
+ 522 1
= 1896 844
imp 1897 89
all 1898
imp 1899 89
= 245 574
imp 1901 89
all 1902
imp 1903 89
+ 574 1
= 1905 5
imp 1906 89
all 1907
imp 1908 89
= 245 5
imp 1910 89
all 1911
imp 1912 89
imp 1909 1913
imp 1904 1914
= 222 17
imp 1916 89
all 1917
imp 1918 89
= 222 5
imp 1920 89
all 1921
imp 1922 89
imp 108 1923
imp 1919 1924
all 1925
spec 125 6 800
spec 1926 437 1927
spec 1915 517 1928
mp 573 1929 800
spec 102 437 800
mp 1900 1930 1931
mp 1073 1895 1932
mp 1797 1933 800
intro 1934
intro 1935
gen 1936
gen 1937
mp 1816 800 1938
mp 1696 1939 800
intro 1940
mp 1818 1823 1941
intro 1942
mp 1821 1822 1943
intro 1944
mp 1766 1767 1945
intro 1946
mp 1342 800 1947
* 1077 17
s 1949
= 440 1950
imp 1951 89
all 1952
imp 1953 89
* 1 1950
+ 1955 438
= 112 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1954 1961
imp 1962 89
= 222 1950
imp 1964 89
all 1965
imp 1966 89
+ 1955 127
= 112 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
* 1272 112
s 1976
= 904 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 223
= 127 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
= 7 1977
imp 1991 89
all 1992
imp 1993 89
+ 1982 5
= 127 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1994 2000
imp 2001 89
imp 2002 1555
imp 1990 2003
* 1447 127
s 2005
= 160 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 17
= 223 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
= 7 2006
imp 2020 89
all 2021
imp 2022 89
+ 2011 5
= 223 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2023 2029
imp 2030 89
imp 2031 104
imp 2019 2032
all 2033
= 160 1829
imp 2035 89
all 2036
imp 2037 89
+ 1834 17
= 437 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2038 2044
imp 2045 89
imp 1842 104
imp 2046 2047
all 2048
all 2049
= 522 389
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 387 2055
imp 2056 89
= 522 401
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 400 2062
imp 2063 89
imp 2064 104
imp 2057 2065
all 2066
all 2067
all 2068
spec 414 17 800
spec 2069 5 2070
spec 2050 221 2071
spec 2034 112 2072
spec 2004 1343 2073
mp 1975 2074 800
= 904 224
imp 2076 89
all 2077
imp 2078 89
= 843 517
imp 2080 89
all 2081
imp 2082 89
* 517 112
s 2084
= 7 2085
imp 2086 89
all 2087
imp 2088 89
* 1 2085
+ 2090 5
= 127 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
= 525 1977
imp 2099 89
all 2100
imp 2101 89
+ 1982 523
= 127 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2102 2108
imp 2109 89
imp 2098 2110
imp 2083 2111
imp 1073 1813
all 2113
spec 2114 127 800
spec 2112 1 2115
spec 92 221 800
mp 2079 2116 2117
mp 1696 2118 800
mp 1963 2075 2119
mp 1675 1948 2120
intro 2121
mp 1678 1720 2122
intro 2123
mp 1719 800 2124
intro 2125
gen 2126
mp 1698 1712 2127
intro 2128
dne 2129
intro 2130
mp 557 800 800
intro 2132
intro 2133
mp 559 800 2134
intro 2135
dne 2136
mp 557 2131 2137
intro 2138
mp 541 800 800
intro 2140
intro 2141
mp 559 800 2142
intro 2143
dne 2144
mp 541 2139 2145
intro 2146
mp 560 800 800
intro 2148
intro 2149
mp 562 800 2150
intro 2151
dne 2152
mp 560 2147 2153
intro 2154
mp 432 800 800
intro 2156
intro 2157
mp 562 800 2158
intro 2159
dne 2160
mp 432 2155 2161
intro 2162
mp 563 2163 800
mp 1681 800 2164
intro 2165
gen 2166
mp 565 800 2167
intro 2168
dne 2169
mp 1674 800 2170
intro 2171
gen 2172
mp 568 800 2173
intro 2174
dne 2175
intro 2176
gen 2177
gen 2178
gen 2179
mp 632 1673 2180
intro 2181
imp 376 89
all 2183
* 383 1
+ 2185 5
= 2186 17
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 400 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
* 184 5
spec 504 2197 800
spec 2196 17 2198
imp 408 89
all 2200
imp 2201 89
spec 2200 1 800
= 2186 223
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 400 2208
imp 2209 89
imp 2210 408
* 159 223
s 2212
= 7 2213
imp 2214 89
all 2215
imp 2216 89
* 2213 1
+ 2218 5
= 2219 437
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
* 1 2213
+ 2227 5
= 437 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2217 2233
imp 2234 89
imp 2226 2235
all 2236
= 369 522
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 358 2242
imp 2243 89
= 522 360
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 358 2249
imp 2250 89
imp 2244 2251
all 2252
all 2253
spec 509 112 800
spec 2254 17 2255
spec 2237 5 2256
spec 2211 1 2257
mp 376 2258 800
mp 367 2203 2259
intro 2260
mp 2202 800 2261
intro 2262
gen 2263
mp 2184 2199 2264
intro 2265
dne 2266
gen 2267
gen 2268
gen 2269
mp 516 2182 2270
intro 2271
mp 358 800 800
intro 2273
intro 2274
mp 375 800 2275
intro 2276
dne 2277
mp 358 800 2278
mp 373 800 800
intro 2280
intro 2281
mp 375 800 2282
intro 2283
dne 2284
spec 391 1 800
= 223 1
* 383 5
+ 2288 17
= 2289 42
= 2185 388
spec 66 354 800
spec 2291 1 2292
refl 369
law 2294
subst 2290 368 359 2293 2295
= 1 2289
subst 2297 369 127 800 2295
subst 2287 369 360 2296 2298
mp 361 2286 2299
intro 2300
mp 393 800 2301
intro 2302
gen 2303
mp 372 2285 2304
intro 2305
dne 2306
mp 364 2279 2307
intro 2308
intro 2309
gen 2310
gen 2311
gen 2312
gen 2313
mp 510 2272 2314
intro 2315
= 339 159
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 338 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 503 2326
all 2327
= 7 159
imp 2329 89
all 2330
imp 2331 89
* 159 1
+ 2333 5
= 2334 0
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
ind 503
+ 58 0
= 2346 0
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 492 2351
imp 2352 89
spec 2342 0 800
spec 492 1 800
mp 492 800 2355
* 184 0
+ 2357 0
= 2358 0
spec 2348 0 800
* 6 0
+ 2361 0
= 2362 1
mul0 184
law 2364
add0 2357
law 2366
subst 2363 2357 0 2365 2367
mp 2359 2360 2368
intro 2369
mp 2350 2356 2370
intro 2371
mp 2353 2354 2372
intro 2373
mp 2344 2345 2374
= 7 221
imp 2376 89
all 2377
imp 2378 89
+ 232 5
= 2380 244
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
mp 497 800 800
intro 2391
intro 2392
mp 499 800 2393
intro 2394
dne 2395
= 7 224
imp 2397 89
all 2398
imp 2399 89
* 224 1
+ 2401 5
= 2402 221
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
= 6 244
imp 2413 89
+ 441 1
= 2415 221
imp 2416 89
all 2417
imp 2418 89
+ 232 159
= 2420 244
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
spec 2410 6 800
= 160 221
imp 2429 89
all 2430
imp 2431 89
= 159 1
imp 2433 89
+ 1843 1
= 2435 5
imp 2436 89
all 2437
imp 2438 89
imp 2434 2439
imp 1913 2440
spec 201 6 800
spec 2441 244 2442
mp 2432 2443 800
mp 2414 2444 800
mp 2419 800 2445
+ 326 6
= 2447 159
spec 2422 1 800
+ 229 159
= 2450 1
s 339
+ 229 17
s 2453
= 2454 184
refl 2452
law 2456
subst 2455 339 17 800 2457
addS 326 5
law 2459
subst 2451 2452 159 2458 2460
mp 2448 2449 2461
intro 2462
mp 2424 2446 2463
intro 2464
mp 2427 2428 2465
intro 2466
mp 2412 800 2467
intro 2468
= 207 221
imp 2470 89
all 2471
imp 2472 89
+ 232 0
= 2474 244
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
spec 2410 0 800
spec 492 112 800
mp 2473 800 2483
* 244 184
+ 2485 0
= 2486 159
spec 2476 184 800
* 221 6
+ 2489 0
= 2490 1
+ 326 244
+ 229 221
= 2493 1
+ 64 1
+ 64 159
= 2495 2496
= 1 221
= 1 159
refl 6
law 2500
subst 2499 6 244 800 2501
refl 244
law 2503
subst 2498 244 6 2502 2504
+ 58 6
refl 2506
law 2507
subst 2497 6 244 2505 2508
subst 2494 2447 159 2461 2509
mulS 244 1
law 2511
add0 2485
law 2513
subst 2491 2485 2492 2512 2514
subst 2491 2492 159 2510 2515
mp 2487 2488 2516
intro 2517
mp 2478 2484 2518
intro 2519
mp 2481 2482 2520
intro 2521
mp 2412 800 2522
intro 2523
mp 2414 2469 2524
intro 2525
dne 2526
mp 2412 800 2527
intro 2528
gen 2529
mp 496 2396 2530
intro 2531
dne 2532
intro 2533
mp 338 800 800
intro 2535
intro 2536
mp 499 800 2537
intro 2538
dne 2539
mp 338 2534 2540
mp 2390 800 2541
intro 2542
gen 2543
mp 502 800 2544
intro 2545
dne 2546
intro 2547
gen 2548
mp 2328 2375 2549
gen 2550
mp 505 2316 2551
intro 2552
imp 97 492
spec 166 0 800
spec 2554 1 2555
spec 97 1 800
mp 97 2556 2557
gen 2558
mp 493 2553 2559
intro 2560
= 5 51
= 17 51
= 222 1769
imp 2564 89
all 2565
imp 2566 89
+ 1774 127
= 112 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
= 7 1769
imp 2576 89
all 2577
imp 2578 89
+ 1774 5
= 112 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 2587 730
imp 2575 2588
* 51 112
s 2590
= 160 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 17
= 127 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
= 7 2591
imp 2605 89
all 2606
imp 2607 89
+ 2596 5
= 127 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 2616 104
imp 2604 2617
all 2618
= 437 389
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 387 2624
imp 2625 89
= 437 401
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 400 2631
imp 2632 89
imp 2633 104
imp 2626 2634
all 2635
all 2636
all 2637
spec 414 5 800
spec 2638 1 2639
spec 412 0 2640
spec 2619 17 2641
spec 2589 51 2642
mp 472 2643 800
mp 432 2644 800
intro 2645
mp 472 800 800
intro 2647
intro 2648
mp 474 800 2649
intro 2650
dne 2651
mp 472 2646 2652
intro 2653
mp 460 800 800
intro 2655
intro 2656
mp 474 800 2657
intro 2658
dne 2659
mp 460 2654 2660
intro 2661
mp 475 800 800
intro 2663
intro 2664
mp 477 800 2665
intro 2666
dne 2667
mp 475 2662 2668
intro 2669
mp 477 800 2158
intro 2671
dne 2672
mp 432 2670 2673
intro 2674
mp 478 2675 800
mp 2563 800 2676
intro 2677
gen 2678
mp 480 800 2679
intro 2680
dne 2681
mp 2562 800 2682
intro 2683
gen 2684
mp 483 800 2685
intro 2686
dne 2687
intro 2688
gen 2689
gen 2690
mp 488 2561 2691
intro 2692
+ 2185 17
= 2694 223
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 387 2699
imp 2700 89
* 221 223
s 2702
= 245 2703
imp 2704 89
all 2705
imp 2706 89
* 2703 1
+ 2708 112
= 2709 437
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
= 7 2703
imp 2717 89
all 2718
imp 2719 89
+ 2708 5
= 2721 437
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2728 267
imp 2716 2729
* 224 437
s 2731
= 160 2732
imp 2733 89
all 2734
imp 2735 89
* 2732 1
+ 2737 17
= 2738 522
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
= 7 2732
imp 2746 89
all 2747
imp 2748 89
+ 2737 5
= 2750 522
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 104
imp 2745 2758
all 2759
= 327 574
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 325 2765
imp 2766 89
= 339 574
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 338 2772
imp 2773 89
imp 2774 104
imp 2767 2775
all 2776
all 2777
spec 351 127 800
spec 2778 353 2779
spec 2760 5 2780
spec 2730 1 2781
* 1 2703
+ 2783 5
= 437 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2720 2789
imp 2790 89
imp 2791 2728
* 1862 1
+ 2793 5
= 2794 522
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 1866 2799
imp 2800 89
imp 1875 2801
all 2802
= 574 360
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 358 2808
imp 2809 89
= 369 574
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 358 2815
imp 2816 89
imp 2810 2817
all 2818
all 2819
spec 380 127 800
spec 2820 112 2821
spec 2803 17 2822
spec 2792 5 2823
mp 396 2824 800
mp 2701 2782 2825
spec 2792 1 2823
mp 408 2827 800
mp 2210 2826 2828
intro 2829
intro 2830
gen 2831
gen 2832
gen 2833
gen 2834
gen 2835
mp 415 2693 2836
intro 2837
mp 366 800 2275
intro 2839
dne 2840
mp 358 800 2841
mp 364 800 800
intro 2843
intro 2844
mp 366 800 2845
intro 2846
dne 2847
spec 2696 1 800
= 2289 1
= 1 223
refl 127
law 2852
subst 2851 127 360 800 2853
subst 2850 360 127 2854 2296
mp 370 2849 2855
intro 2856
mp 2698 800 2857
intro 2858
gen 2859
mp 363 2848 2860
intro 2861
dne 2862
mp 373 2842 2863
intro 2864
intro 2865
gen 2866
gen 2867
gen 2868
gen 2869
mp 381 2838 2870
intro 2871
imp 234 89
all 2873
= 230 2453
+ 1 127
+ 1 112
= 2876 2877
= 127 112
imp 2878 2879
+ 1 223
= 2881 13
= 223 5
imp 2882 2883
all 2884
spec 46 112 800
spec 2885 17 2886
spec 2880 229 2887
+ 1682 127
= 2889 1
= 437 1
+ 2401 112
+ 1682 112
= 2892 2893
= 1 17
= 8 112
imp 2896 89
all 2897
imp 2898 89
imp 2899 267
imp 121 2900
spec 205 5 800
spec 2901 1 2902
= 245 224
imp 2904 89
all 2905
imp 2906 89
= 222 517
imp 2908 89
all 2909
imp 2910 89
+ 594 112
= 2912 437
+ 2401 127
= 2914 437
imp 2915 195
imp 2913 2916
imp 2911 2917
= 904 844
imp 2919 89
all 2920
imp 2921 89
+ 1231 127
= 2923 522
* 517 1
+ 2925 223
= 2926 522
imp 2927 195
imp 2924 2928
imp 2922 2929
all 2930
= 843 905
imp 2932 89
all 2933
imp 2934 89
+ 845 223
= 2936 574
* 844 1
+ 2938 17
= 2939 574
imp 2940 195
imp 2937 2941
imp 2935 2942
all 2943
all 2944
= 222 967
imp 2946 89
all 2947
imp 2948 89
+ 906 112
= 2950 773
* 905 1
+ 2952 17
= 2953 773
imp 2954 195
imp 2951 2955
imp 2949 2956
all 2957
all 2958
all 2959
= 230 896
= 233 896
imp 2962 195
imp 2961 2963
imp 228 2964
all 2965
all 2966
all 2967
all 2968
spec 242 223 800
spec 2969 127 2970
spec 2960 17 2971
spec 2945 112 2972
spec 2931 1 2973
spec 2918 5 2974
mp 2907 2975 800
mp 234 2976 800
mp 231 2977 800
mp 108 2903 2978
= 904 517
imp 2980 89
all 2981
imp 2982 89
= 2889 437
= 2892 437
imp 2985 2899
imp 2984 2986
imp 2983 2987
= 843 844
imp 2989 89
all 2990
imp 2991 89
+ 1231 223
= 2993 522
+ 2925 127
= 2995 522
imp 2996 195
imp 2994 2997
imp 2992 2998
all 2999
+ 844 1
= 3001 905
imp 3002 89
all 3003
imp 3004 89
+ 845 437
= 3006 574
imp 3007 2941
imp 3005 3008
all 3009
all 3010
spec 2960 112 2971
spec 3011 17 3012
spec 3000 5 3013
spec 2988 1 3014
mp 228 3015 800
mp 231 3016 800
mp 234 3017 800
mp 195 2979 3018
refl 5
law 3020
subst 2895 5 1 3019 3021
subst 1178 1 5 3022 1198
refl 2453
law 3024
subst 2894 5 1 3023 3025
= 1 2912
refl 233
law 3028
subst 3027 233 223 800 3029
subst 2891 233 2453 3026 3030
subst 2890 223 2453 3031 800
mp 2875 2888 3032
mp 1554 800 3033
intro 3034
gen 3035
mp 2874 800 3036
intro 3037
dne 3038
mp 37 800 3039
intro 3040
gen 3041
mp 330 800 3042
intro 3043
dne 3044
intro 3045
mp 343 800 800
intro 3047
intro 3048
mp 345 800 3049
intro 3050
dne 3051
mp 343 3046 3052
intro 3053
mp 345 800 2537
intro 3055
dne 3056
mp 338 3054 3057
intro 3058
mp 346 3059 800
intro 3060
mp 331 800 800
intro 3062
intro 3063
mp 333 800 3064
intro 3065
dne 3066
mp 331 3061 3067
intro 3068
mp 325 800 800
intro 3070
intro 3071
mp 333 800 3072
intro 3073
dne 3074
mp 325 3069 3075
intro 3076
mp 334 3077 800
intro 3078
intro 3079
gen 3080
gen 3081
gen 3082
gen 3083
mp 352 2872 3084
intro 3085
imp 279 89
mp 299 800 800
intro 3088
intro 3089
mp 301 800 3090
intro 3091
dne 3092
= 0 17
imp 3094 89
= 2 112
imp 3096 89
all 3097
imp 3098 89
= 0 1
imp 3100 89
imp 3101 211
imp 97 3102
spec 201 0 800
spec 3103 17 3104
spec 97 17 800
mp 3099 3105 3106
refl 0
law 3108
subst 182 0 17 800 3109
mp 279 800 3110
intro 3111
mp 3095 3107 3112
mp 285 3093 3113
= 147 223
imp 3115 89
imp 259 3116
imp 3117 89
imp 3118 89
all 3119
imp 663 280
imp 3120 89
imp 668 3122
imp 3123 89
imp 3121 3124
mp 3123 800 800
intro 3126
intro 3127
mp 3125 800 3128
intro 3129
dne 3130
= 0 112
imp 3132 89
= 2 127
imp 3134 89
all 3135
imp 3136 89
spec 3103 112 3104
spec 97 112 800
mp 3137 3138 3139
subst 182 0 112 800 3109
mp 663 800 3141
intro 3142
mp 3133 3140 3143
mp 668 3131 3144
imp 1554 178
= 160 223
imp 3147 89
all 3148
imp 3149 89
+ 250 5
= 3151 223
imp 3152 89
imp 3150 3153
imp 3154 89
= 245 437
imp 3156 89
all 3157
imp 3158 89
+ 703 17
= 3160 437
imp 3161 89
imp 3159 3162
imp 3163 89
* 223 112
+ 3165 1
= 3166 437
imp 3167 89
imp 702 3168
imp 3169 89
imp 2879 268
imp 3171 89
imp 3170 3172
imp 3164 3173
= 222 522
imp 3175 89
all 3176
imp 3177 89
* 437 223
+ 3179 112
= 3180 522
imp 3181 89
imp 3178 3182
imp 3183 89
= 758 522
imp 3185 89
imp 742 3186
imp 3187 89
imp 730 89
imp 2883 3189
imp 3190 89
imp 3188 3191
imp 3184 3192
all 3193
* 522 437
+ 3195 17
= 3196 574
imp 3197 89
imp 1904 3198
imp 3199 89
= 7 574
imp 3201 89
all 3202
imp 3203 89
* 522 5
+ 3205 1
= 3206 574
imp 3207 89
imp 3204 3208
imp 3209 89
= 437 5
imp 3211 268
imp 3212 89
imp 3210 3213
imp 3200 3214
all 3215
all 3216
= 245 773
imp 3218 89
all 3219
imp 3220 89
* 574 112
+ 3222 17
= 3223 773
imp 3224 89
imp 3221 3225
imp 3226 89
= 7 773
imp 3228 89
all 3229
imp 3230 89
* 574 5
+ 3232 1
= 3233 773
imp 3234 89
imp 3231 3235
imp 3236 89
imp 3237 270
imp 3227 3238
all 3239
all 3240
all 3241
= 251 896
imp 3243 89
imp 249 3244
imp 3245 89
= 261 896
imp 3247 89
imp 259 3248
imp 3249 89
imp 3250 270
imp 3246 3251
all 3252
all 3253
all 3254
all 3255
spec 277 223 800
spec 3256 127 3257
spec 3242 112 3258
spec 3217 5 3259
spec 3194 17 3260
spec 3174 1 3261
mp 3155 3262 800
mp 3118 3263 800
mp 1554 800 800
intro 3265
intro 3266
mp 3146 3264 3267
intro 3268
dne 3269
intro 3270
mp 3115 800 800
intro 3272
intro 3273
mp 3117 800 3274
intro 3275
dne 3276
mp 3115 3271 3277
intro 3278
mp 259 800 800
intro 3280
intro 3281
mp 3117 800 3282
intro 3283
dne 3284
mp 259 3279 3285
intro 3286
mp 3118 3287 800
mp 1554 800 3288
intro 3289
gen 3290
mp 3120 3145 3291
intro 3292
dne 3293
intro 3294
mp 292 800 800
intro 3296
intro 3297
mp 294 800 3298
intro 3299
dne 3300
mp 292 3295 3301
intro 3302
mp 289 800 800
intro 3304
intro 3305
mp 294 800 3306
intro 3307
dne 3308
mp 289 3303 3309
intro 3310
mp 295 3311 800
mp 37 800 3312
intro 3313
gen 3314
mp 297 3114 3315
intro 3316
dne 3317
mp 104 800 3318
intro 3319
mp 303 800 800
intro 3321
intro 3322
mp 314 800 3323
intro 3324
dne 3325
mp 279 3326 800
subst 1178 1 0 3327 1198
mp 281 800 800
intro 3329
intro 3330
mp 301 800 3331
intro 3332
dne 3333
mp 279 3334 800
subst 267 0 1 3328 3335
mp 104 800 3336
intro 3337
mp 3087 3320 3338
intro 3339
dne 3340
intro 3341
intro 3342
gen 3343
gen 3344
gen 3345
gen 3346
mp 321 3086 3347
intro 3348
= 223 184
imp 3350 89
all 3351
spec 212 127 800
= 207 244
imp 3354 89
all 3355
imp 3356 89
imp 1923 211
imp 2473 3358
= 207 17
imp 3360 89
all 3361
imp 3362 89
imp 108 211
imp 3363 3364
all 3365
spec 125 51 800
spec 3366 159 3367
spec 3359 127 3368
spec 2554 17 2555
mp 3099 3370 3106
mp 3357 3369 3371
mp 249 800 800
intro 3373
intro 3374
mp 254 800 3375
intro 3376
dne 3377
mp 249 3372 3378
mp 698 3353 3379
= 127 17
imp 266 89
imp 3381 3382
imp 3383 89
= 222 6
imp 3385 89
all 3386
imp 3387 89
* 184 127
+ 3389 112
= 3390 437
imp 3391 89
imp 3388 3392
imp 3393 89
* 184 17
+ 3395 5
= 3396 437
imp 3397 89
imp 164 3398
imp 3399 89
= 113 223
imp 3401 89
all 3402
imp 3403 89
+ 223 1
= 3405 112
imp 3406 89
all 3407
imp 3408 89
+ 437 1
= 3410 5
imp 3411 89
all 3412
imp 3413 89
= 8 437
imp 3415 89
all 3416
imp 3417 89
imp 3418 2287
imp 3414 3419
spec 205 127 800
spec 3420 17 3421
= 245 159
imp 3423 89
all 3424
imp 3425 89
* 6 112
+ 3427 17
= 3428 522
+ 58 127
= 3430 522
= 8 127
imp 3432 89
all 3433
imp 3434 89
imp 3431 3435
imp 3429 3436
imp 3426 3437
= 222 244
imp 3439 89
all 3440
imp 3441 89
* 159 5
+ 3443 112
= 3444 574
+ 2333 223
= 3446 574
imp 3447 195
imp 3445 3448
imp 3442 3449
all 3450
= 904 221
imp 3452 89
all 3453
imp 3454 89
* 244 5
+ 3456 127
= 3457 773
= 327 773
imp 3459 195
imp 3458 3460
imp 3455 3461
all 3462
all 3463
= 230 959
= 233 959
imp 3466 195
imp 3465 3467
imp 228 3468
all 3469
all 3470
all 3471
all 3472
spec 242 437 800
spec 3473 1 3474
spec 2968 5 3475
spec 3464 112 3476
spec 3451 17 3477
spec 3438 127 3478
mp 164 3479 800
mp 3397 3480 800
mp 3391 3481 800
mp 3409 3422 3482
= 904 159
imp 3484 89
all 3485
imp 3486 89
* 6 223
+ 3488 127
= 3489 522
+ 58 17
= 3491 522
imp 3492 3418
imp 3490 3493
imp 3487 3494
= 843 244
imp 3496 89
all 3497
imp 3498 89
+ 3443 223
= 3500 574
+ 2333 112
= 3502 574
imp 3503 195
imp 3501 3504
imp 3499 3505
all 3506
= 3001 221
imp 3508 89
all 3509
imp 3510 89
+ 3456 437
= 3512 773
imp 3513 3460
imp 3511 3514
all 3515
all 3516
spec 2968 112 3475
spec 3517 5 3518
spec 3507 127 3519
spec 3495 17 3520
mp 3388 3521 800
mp 3391 3522 800
mp 3397 3523 800
mp 3404 3483 3524
mp 3381 800 3525
+ 3389 5
= 3390 3527
= 2876 42
imp 3529 3381
spec 2885 5 2886
spec 3530 3389 3531
= 3489 1
= 522 1
= 3428 3491
subst 2851 127 17 3525 2853
refl 3396
law 3537
subst 3535 17 127 3536 3538
= 1 3428
subst 3540 3396 437 800 3538
subst 3534 3396 3527 3539 3541
subst 3533 437 3527 3542 800
mp 3528 3532 3543
mp 266 3526 3544
intro 3545
intro 3546
mp 3397 800 800
intro 3548
intro 3549
mp 3399 800 3550
intro 3551
dne 3552
mp 3397 3547 3553
intro 3554
mp 164 800 800
intro 3556
intro 3557
mp 3399 800 3558
intro 3559
dne 3560
mp 164 3555 3561
intro 3562
+ 621 17
= 3564 522
imp 3565 89
imp 1913 3566
imp 3567 89
subst 3568 223 184 800 800
mp 3400 3563 3569
intro 3570
mp 3391 800 800
intro 3572
intro 3573
mp 3393 800 3574
intro 3575
dne 3576
mp 3391 3571 3577
intro 3578
mp 3388 800 800
intro 3580
intro 3581
mp 3393 800 3582
intro 3583
dne 3584
mp 3388 3579 3585
intro 3586
= 904 5
imp 3588 89
all 3589
imp 3590 89
+ 1343 127
= 3592 522
imp 3593 89
imp 3591 3594
imp 3595 89
subst 3596 223 184 800 800
mp 3394 3587 3597
mp 3384 800 3598
intro 3599
gen 3600
mp 3352 3380 3601
intro 3602
dne 3603
intro 3604
intro 3605
gen 3606
gen 3607
gen 3608
gen 3609
gen 3610
gen 3611
mp 278 3349 3612
intro 3613
s 2889
+ 3615 1
= 3616 2889
imp 3617 89
all 3618
imp 3619 89
spec 172 230 800
+ 2912 1
= 3622 2889
imp 3623 89
all 3624
imp 3625 89
= 3616 2912
imp 3627 89
all 3628
imp 3629 89
+ 2084 223
s 3631
+ 3632 1
* 517 17
+ 3634 127
= 3633 3635
imp 3636 89
all 3637
imp 3638 89
+ 3635 1
= 3640 5
imp 3641 89
all 3642
imp 3643 89
= 3633 5
imp 3645 89
all 3646
imp 3647 89
imp 3644 3648
imp 3639 3649
* 844 127
+ 3651 437
s 3652
+ 3653 1
= 3654 17
imp 3655 89
all 3656
imp 3657 89
= 3654 5
imp 3659 89
all 3660
imp 3661 89
imp 108 3662
imp 3658 3663
all 3664
s 230
spec 125 3666 800
spec 3665 233 3667
spec 3650 230 3668
+ 1682 224
+ 3670 1
= 3671 2912
imp 3672 89
all 3673
imp 3674 89
= 3616 3670
imp 3676 89
all 3677
imp 3678 89
+ 2084 517
= 3633 3680
imp 3681 89
all 3682
imp 3683 89
+ 3680 1
= 3685 5
imp 3686 89
all 3687
imp 3688 89
imp 3689 3648
imp 3684 3690
spec 3665 2493 3667
spec 3691 233 3692
+ 1682 221
+ 3694 1
= 3695 3670
imp 3696 89
all 3697
imp 3698 89
= 3616 3694
imp 3700 89
all 3701
imp 3702 89
+ 2084 224
= 3633 3704
imp 3705 89
all 3706
imp 3707 89
+ 3704 1
= 3709 5
imp 3710 89
all 3711
imp 3712 89
imp 3713 3648
imp 3708 3714
+ 229 244
spec 3665 3716 3667
spec 3715 2493 3717
= 3666 3716
= 3615 1
imp 3720 3648
spec 110 3666 800
spec 3721 3716 3722
= 1 3694
addS 229 112
law 3725
refl 3716
law 3727
subst 3724 3716 3666 3726 3728
mp 3719 3723 3729
mp 3703 3718 3730
+ 1682 1
= 3732 1682
imp 3733 89
all 3734
imp 3735 89
+ 2084 1
= 3737 2084
imp 3738 89
all 3739
imp 3740 89
+ 2084 5
= 3709 3742
imp 3743 89
all 3744
imp 3745 89
imp 3591 3746
imp 3741 3747
+ 3651 1
= 3749 3651
imp 3750 89
all 3751
imp 3752 89
+ 3651 17
+ 3754 1
+ 3651 5
= 3755 3756
imp 3757 89
all 3758
imp 3759 89
imp 108 3760
imp 3753 3761
all 3762
* 905 223
+ 3764 1
= 3765 112
imp 3766 89
all 3767
imp 3768 89
+ 3764 17
+ 3770 1
= 3771 135
imp 3772 89
all 3773
imp 3774 89
imp 108 3775
imp 3769 3776
all 3777
all 3778
spec 144 229 800
spec 3779 229 3780
spec 3763 244 3781
spec 3748 221 3782
spec 92 229 800
mp 3736 3783 3784
mp 228 3785 800
mp 3699 3731 3786
mp 3679 3693 3787
+ 594 1
= 3789 2912
imp 3790 89
all 3791
imp 3792 89
= 3671 594
imp 3794 89
all 3795
imp 3796 89
= 3685 3634
imp 3798 89
all 3799
imp 3800 89
+ 3634 1
= 3802 5
imp 3803 89
all 3804
imp 3805 89
imp 3806 3689
imp 3801 3807
+ 3651 844
+ 3809 1
= 3810 17
imp 3811 89
all 3812
imp 3813 89
= 3810 5
imp 3815 89
all 3816
imp 3817 89
imp 108 3818
imp 3814 3819
all 3820
spec 125 2493 800
spec 3821 232 3822
spec 3808 233 3823
* 224 159
+ 3825 1
= 3826 594
imp 3827 89
all 3828
imp 3829 89
= 3671 3825
imp 3831 89
all 3832
imp 3833 89
* 517 244
= 3685 3835
imp 3836 89
all 3837
imp 3838 89
+ 3835 1
= 3840 5
imp 3841 89
all 3842
imp 3843 89
imp 3844 3689
imp 3839 3845
spec 3821 2489 3822
spec 3846 232 3847
= 2493 2489
= 3670 1
imp 3850 3689
spec 110 2493 800
spec 3851 2489 3852
= 1 3825
mulS 221 5
law 3855
refl 2489
law 3857
subst 3854 2489 2493 3856 3858
mp 3849 3853 3859
mp 3834 3848 3860
= 3840 1231
imp 3862 89
all 3863
imp 3864 89
imp 1913 3865
imp 2083 3866
= 3001 844
imp 3868 89
all 3869
imp 3870 89
* 844 17
+ 3872 1
= 3873 845
imp 3874 89
all 3875
imp 3876 89
imp 108 3877
imp 3871 3878
all 3879
+ 905 1
= 3881 112
imp 3882 89
all 3883
imp 3884 89
* 905 17
+ 3886 1
= 3887 148
imp 3888 89
all 3889
imp 3890 89
imp 108 3891
imp 3885 3892
all 3893
all 3894
spec 157 221 800
spec 3895 221 3896
spec 3880 6 3897
spec 3867 1 3898
mp 2079 3899 2117
mp 177 3900 800
mp 3830 3861 3901
mp 3797 3824 3902
= 233 233
spec 3791 17 800
mp 3904 3905 3029
intro 3906
mp 3793 3903 3907
mp 3675 3788 3908
mp 3630 3669 3909
= 233 230
= 2912 1
imp 3912 3644
spec 110 233 800
spec 3913 230 3914
= 1 2889
refl 230
law 3917
subst 3916 230 223 800 3918
subst 3912 223 230 3919 800
mp 3911 3915 3920
mp 3626 3910 3921
mp 3620 3621 3922
intro 3923
imp 195 89
spec 219 1 800
spec 218 5 3926
mp 3925 3927 800
mp 177 3924 3928
intro 3929
dne 3930
intro 3931
intro 3932
intro 3933
gen 3934
gen 3935
gen 3936
gen 3937
gen 3938
gen 3939
mp 243 3614 3940
intro 3941
imp 1178 89
spec 201 1 800
spec 200 5 3944
imp 121 89
imp 3946 2899
spec 197 5 800
spec 3947 1 3948
mp 191 3949 800
mp 195 3945 3950
imp 267 121
spec 110 5 800
spec 3952 1 3953
subst 1178 1 5 800 1198
mp 104 3954 3955
mp 108 800 3956
intro 3957
mp 3943 3951 3958
intro 3959
gen 3960
gen 3961
mp 220 3942 3962
intro 3963
spec 189 1 800
imp 211 3101
spec 180 0 800
spec 3966 1 3967
mp 211 3968 800
subst 1178 1 0 800 1198
mp 3100 3969 3970
intro 3971
mp 183 3965 3972
intro 3973
gen 3974
mp 213 3964 3975
intro 3976
= 160 17
imp 3978 89
all 3979
imp 3980 89
spec 172 5 800
= 245 17
imp 3983 89
all 3984
imp 3985 89
imp 108 1913
imp 3986 3987
spec 1926 1 1927
spec 3988 5 3989
imp 268 1913
imp 121 3991
spec 201 5 800
spec 3992 1 3993
mp 108 3994 800
mp 178 3995 800
mp 177 3990 3996
mp 195 3997 800
mp 3981 3982 3998
intro 3999
dne 4000
intro 4001
intro 4002
gen 4003
gen 4004
mp 206 3977 4005
intro 4006
mp 183 3965 800
= 222 112
imp 4009 89
all 4010
imp 4011 89
spec 4010 1 800
+ 221 5
= 4014 1
= 1 133
refl 135
law 4017
subst 4016 135 17 800 4018
subst 1559 17 135 4019 1567
= 4014 128
subst 2895 5 184 800 3021
+ 51 2877
+ 112 184
+ 127 6
= 1 4025
= 4025 1
+ 112 207
+ 51 5
+ 127 4029
= 4030 1
+ 51 113
+ 127 5
+ 51 4033
= 4034 207
= 128 2876
spec 15 112 800
spec 4036 1 4037
refl 4032
law 4039
subst 4035 113 2877 4038 4040
+ 127 207
+ 51 128
= 4042 4043
+ 223 8
+ 5 3405
= 4045 4046
all 4047
spec 34 112 800
spec 4048 51 4049
spec 4044 1 4050
subst 4031 4032 4023 4041 4051
= 4025 128
= 6 1
+ 1 51
spec 15 1 800
spec 14 51 4056
+ 5 51
= 1 4058
= 4058 1
+ 1 0
s 4061
+ 5 0
s 4063
= 4064 184
add0 1
law 4066
refl 4062
law 4068
subst 4065 4061 1 4067 4069
addS 1 0
law 4071
subst 4060 4062 184 4070 4072
refl 4055
law 4074
subst 4059 4055 184 4073 4075
subst 4054 4055 207 4057 4076
refl 4024
law 4078
subst 4053 184 207 4077 4079
subst 4027 4028 4023 4052 4080
subst 4026 4024 4023 4081 4079
+ 51 112
+ 4083 1
+ 51 127
+ 4085 5
= 4086 1
+ 4085 1
= 4088 4043
+ 4029 1
+ 51 8
= 4090 4091
all 4092
spec 23 51 800
spec 4093 112 4094
spec 4089 1 4095
subst 4087 4032 4023 4041 4096
= 4014 13
= 221 1
+ 112 51
spec 4036 51 4037
+ 127 51
= 1 4102
= 4102 1
+ 112 0
s 4105
+ 127 0
s 4107
= 4108 184
add0 112
law 4110
refl 4106
law 4112
subst 4109 4105 112 4111 4113
addS 112 0
law 4115
subst 4104 4106 244 4114 4116
refl 4100
law 4118
subst 4103 4100 244 4117 4119
subst 4099 4100 4083 4101 4120
refl 245
law 4122
subst 4098 244 4083 4121 4123
subst 4015 4084 4023 4097 4124
subst 4015 4023 4024 4082 4125
subst 4021 184 5 4022 4126
subst 4015 135 17 4020 4127
mp 3983 4013 4128
intro 4129
mp 4012 800 4130
intro 4131
gen 4132
mp 187 4008 4133
intro 4134
dne 4135
mp 3986 800 4136
intro 4137
= 112 113
= 1 4105
+ 17 0
add0 17
law 4142
refl 4141
law 4144
subst 4140 4141 17 4143 4145
subst 4139 0 1 3970 4146
subst 730 25 5 800 4147
mp 37 800 4148
intro 4149
dne 4150
mp 3986 800 4151
intro 4152
mp 183 4138 4153
intro 4154
dne 4155
mp 3986 800 4156
intro 4157
gen 4158
mp 107 800 4159
intro 4160
dne 4161
intro 4162
intro 4163
gen 4164
gen 4165
mp 202 4007 4166
intro 4167
imp 177 89
= 8 159
imp 4170 89
all 4171
imp 4172 89
imp 4169 4173
all 4174
imp 197 4175
all 4176
imp 97 89
= 8 0
imp 4179 89
all 4180
imp 4181 89
imp 4178 4182
all 4183
ind 197
mp 97 800 2557
intro 4186
dne 4187
intro 4188
gen 4189
mp 4184 4185 4190
= 25 244
imp 4192 89
all 4193
imp 4194 89
= 8 221
imp 4196 89
all 4197
imp 4198 89
spec 166 1 800
spec 165 17 4200
= 128 5
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4206 3435
spec 4207 1 800
imp 4205 3388
spec 166 17 800
spec 4209 1 4210
mp 121 4211 800
subst 1923 184 5 4022 4212
mp 3986 800 4213
intro 4214
mp 3946 4208 4215
mp 2899 4201 4216
subst 4199 184 5 4022 4217
mp 4195 800 4218
intro 4219
gen 4220
mp 187 4008 4221
intro 4222
dne 4223
mp 4173 800 4224
intro 4225
= 8 244
imp 4227 89
all 4228
imp 4229 89
spec 97 6 800
subst 4230 0 1 3970 4231
mp 4173 800 4232
intro 4233
mp 183 4226 4234
intro 4235
dne 4236
intro 4237
gen 4238
intro 4239
gen 4240
mp 4177 4191 4241
mp 198 4168 4242
intro 4243
= 184 0
imp 4245 89
= 6 184
imp 4247 89
all 4248
imp 4249 89
imp 4246 4250
imp 189 4251
all 4252
= 0 0
imp 4254 89
= 0 184
imp 4256 89
all 4257
imp 4258 89
imp 4255 4259
ind 189
mp 4254 800 3109
intro 4262
dne 4263
intro 4264
mp 4260 4261 4265
= 184 184
spec 4248 1 800
refl 184
law 4269
mp 4267 4268 4270
intro 4271
intro 4272
intro 4273
gen 4274
mp 4253 4266 4275
mp 190 4244 4276
intro 4277
mp 177 3990 800
spec 110 1 800
spec 109 5 4280
subst 2895 5 1 800 3021
mp 1178 4281 4282
mp 195 4279 4283
mp 3981 3982 4284
intro 4285
intro 4286
gen 4287
gen 4288
mp 181 4278 4289
intro 4290
nz 1
law 4292
+ 5 184
= 4294 4063
+ 1 6
= 4296 4061
= 6 0
imp 4297 4298
+ 1 159
= 4300 13
= 159 5
imp 4301 4302
all 4303
spec 46 184 800
spec 4304 0 4305
spec 4299 5 4306
+ 17 6
= 4308 1
+ 159 5
= 4310 1
= 1 4141
add0 5
law 4313
refl 4063
law 4315
subst 4312 4063 5 4314 4316
subst 4311 5 4063 4317 800
+ 51 13
= 1 4310
+ 51 17
+ 4321 5
= 4322 1
+ 51 18
= 4324 207
= 25 42
spec 15 5 800
spec 4326 1 4327
refl 4091
law 4329
subst 4325 8 13 4328 4330
+ 4321 1
+ 51 25
= 4332 4333
spec 4093 5 4094
spec 4334 1 4335
subst 4323 4091 4319 4331 4336
= 4310 13
spec 4326 51 4327
+ 17 51
= 1 4340
= 4340 1
s 4141
= 4343 184
refl 4064
law 4345
subst 4344 4063 5 4314 4346
addS 5 0
law 4348
subst 4342 4064 6 4347 4349
refl 4058
law 4351
subst 4341 4058 6 4350 4352
subst 2433 4058 4029 4339 4353
refl 7
law 4355
subst 4338 6 4029 4354 4356
subst 4311 4090 4319 4337 4357
subst 4320 7 4319 4358 4356
+ 5 207
+ 17 4029
= 4361 1
+ 17 207
= 4363 4333
+ 112 8
+ 5 113
= 4365 4366
all 4367
spec 34 5 800
spec 4368 51 4369
spec 4364 1 4370
subst 4362 4091 4319 4331 4371
= 4308 25
refl 4294
law 4374
subst 4373 184 207 4077 4375
subst 4309 4360 4319 4372 4376
subst 4309 4319 7 4359 4377
subst 4309 7 4063 4318 4378
mp 4295 4307 4379
mp 4245 4293 4380
mp 89 800 4381
intro 4382
gen 4383
mp 170 800 4384
intro 4385
dne 4386
intro 4387
gen 4388
mp 173 4291 4389
intro 4390
spec 3424 1 800
+ 244 5
= 4393 184
= 1 135
refl 25
law 4396
subst 4395 25 5 800 4397
subst 2895 5 25 4398 3021
= 4393 1
+ 51 42
s 25
s 135
= 1 4403
= 4403 1
+ 42 51
+ 5 112
+ 4407 51
= 4408 1
+ 1 4321
= 4360 4091
spec 34 1 800
spec 33 51 4412
spec 4411 17 4413
+ 1 4340
+ 5 4100
= 4416 8
= 113 2877
spec 15 17 800
spec 4418 51 4419
refl 4415
law 4421
subst 4417 4340 4321 4420 4422
+ 4407 1
= 4424 4366
spec 23 1 800
spec 22 17 4426
spec 4425 51 4427
subst 4409 4415 4410 4423 4428
subst 4409 4410 4401 4414 4429
s 42
= 1 4408
+ 42 0
s 4433
+ 4407 0
s 4435
= 4436 184
add0 42
law 4438
refl 4434
law 4440
subst 4437 4433 42 4439 4441
addS 42 0
law 4443
subst 4409 4434 4431 4442 4444
refl 4406
law 4446
subst 4432 4406 4431 4445 4447
= 4403 184
spec 4418 1 4419
refl 4402
law 4451
subst 4449 25 42 4450 4452
subst 4405 4431 4406 4448 4453
subst 4405 4406 4401 4430 4454
subst 4404 4402 4401 4455 4452
+ 4083 5
= 4457 1
+ 51 135
= 4459 207
refl 4333
law 4461
subst 4460 25 42 4450 4462
= 4084 4032
spec 4093 17 4094
spec 4464 1 4465
subst 4458 4333 4401 4463 4466
= 4393 13
= 244 1
= 1 4100
= 4100 1
= 4106 184
refl 4343
law 4473
subst 4472 4141 17 4143 4474
addS 17 0
law 4476
subst 4471 4343 159 4475 4477
refl 4340
law 4479
subst 4470 4340 159 4478 4480
subst 4469 4340 4321 4420 4481
refl 160
law 4483
subst 4468 159 4321 4482 4484
subst 4400 4332 4401 4467 4485
subst 4400 4401 4402 4456 4486
subst 4394 25 5 4399 4487
mp 161 4392 4488
intro 4489
mp 3426 800 4490
intro 4491
gen 4492
mp 107 800 4493
intro 4494
dne 4495
intro 4496
gen 4497
gen 4498
mp 167 4391 4499
intro 4500
= 3166 146
imp 4502 89
all 4503
imp 4504 89
* 437 127
+ 4506 1
= 4507 3165
imp 4508 89
all 4509
imp 4510 89
* 5 112
* 127 1
+ 4512 4513
+ 3165 4514
= 4515 146
spec 4509 4514 800
* 17 127
+ 4518 64
+ 4506 4519
= 4520 621
+ 223 5
+ 437 17
= 1 4523
refl 4522
law 4525
subst 4524 4522 127 800 4526
subst 2851 127 4522 4527 2853
* 4523 5
+ 4518 4529
+ 4506 4530
* 4523 1
= 4531 4532
= 1 4033
refl 113
law 4535
subst 4534 113 17 800 4536
subst 1559 17 113 4537 1567
= 4531 1
* 112 223
+ 4512 4540
+ 1343 4541
+ 64 4542
* 4522 113
* 4523 4033
= 1 4545
= 4545 1
+ 5 223
* 4548 2877
+ 17 437
+ 5 127
* 4550 4551
= 4552 1
+ 64 4512
+ 1343 4540
+ 4554 4555
+ 807 4518
* 127 437
+ 438 4558
+ 4557 4559
= 4560 1
+ 4512 4555
+ 64 4562
+ 4518 4559
+ 807 4564
= 4565 808
+ 438 1
+ 4518 4567
+ 4518 1
+ 438 4569
= 4568 4570
+ 4540 8
+ 4540 1
+ 5 4573
= 4572 4574
all 4575
spec 34 4512 800
spec 4576 1343 4577
spec 4571 4540 4578
refl 4563
law 4580
subst 4566 4562 4542 4579 4581
+ 4557 1
+ 807 4569
= 4583 4584
* 17 112
+ 4586 5
+ 4587 1
+ 4586 8
= 4588 4589
all 4590
spec 23 64 800
spec 4591 4512 4592
spec 4585 4555 4593
subst 4561 4563 4543 4582 4594
* 5 2877
* 223 2877
+ 4596 4597
* 17 4551
* 437 4551
+ 4599 4600
= 4601 1
+ 4554 4597
+ 4557 4600
= 4604 4583
= 4600 1
* 223 1
+ 4607 3165
+ 757 4506
= 4609 1
+ 1343 3165
+ 438 4506
= 4612 4567
* 437 1
= 4614 1396
spec 66 223 800
spec 4615 112 4616
refl 4611
law 4618
subst 4613 3165 4540 4617 4619
+ 1 4506
= 4609 4621
spec 4615 1 4616
refl 4608
law 4624
subst 4622 4607 1343 4623 4625
subst 4610 4611 4555 4620 4626
* 437 8
+ 757 4614
= 4628 4629
* 522 8
* 522 1
+ 3205 4632
= 4631 4633
all 4634
spec 74 223 800
spec 4635 1 4636
spec 4630 112 4637
subst 4606 4608 4555 4627 4638
refl 4603
law 4640
subst 4605 4597 4555 4639 4641
+ 1 4600
= 4601 4643
= 4599 1
+ 59 4512
+ 69 4518
+ 1 4518
= 4647 4648
* 1 17
= 70 4650
spec 66 5 800
spec 4651 1 4652
refl 4646
law 4654
subst 4649 59 64 4653 4655
* 112 8
* 112 1
+ 148 4658
= 4657 4659
all 4660
spec 74 5 800
spec 4661 1 4662
spec 72 112 4663
subst 4645 4646 4554 4656 4664
refl 4598
law 4666
subst 4644 4596 4554 4665 4667
subst 4602 4603 4556 4642 4668
* 4550 1
+ 70 4614
= 4670 4671
* 135 1
+ 4658 59
= 4673 4674
all 4675
spec 80 5 800
spec 4676 223 4677
spec 4672 2877 4678
subst 4553 4598 4556 4669 4679
subst 4553 4556 4543 4595 4680
* 4548 113
* 4550 4033
= 4683 4670
refl 4682
law 4685
subst 4684 113 2877 4038 4686
* 1 4033
= 4545 4688
+ 1 437
= 3410 4690
spec 15 223 800
spec 4691 5 4692
refl 4544
law 4694
subst 4689 4522 4548 4693 4695
subst 4547 4682 4549 4687 4696
subst 4547 4549 4543 4681 4697
subst 4546 4544 4543 4698 4695
+ 1343 4512
+ 64 4700
+ 4540 4701
+ 438 4518
+ 807 4703
+ 4558 4704
= 4705 1
+ 4540 4700
+ 64 4707
+ 4558 4703
+ 807 4709
= 4710 808
= 4709 1
+ 4540 4512
+ 1343 4713
+ 4558 4518
+ 438 4715
= 4716 4567
+ 4558 1
+ 1 4558
= 4718 4719
spec 15 4540 800
spec 4720 4512 4721
refl 4714
law 4723
subst 4717 4713 4541 4722 4724
+ 4558 4567
+ 438 4718
= 4726 4727
* 223 522
+ 4729 8
+ 4729 1
+ 5 4731
= 4730 4732
all 4733
spec 34 4540 800
spec 4734 1343 4735
spec 4728 4512 4736
subst 4712 4714 4542 4725 4737
refl 4708
law 4739
subst 4711 4707 4542 4738 4740
+ 4558 808
+ 807 4718
= 4742 4743
spec 4734 64 4735
spec 4744 4700 4745
subst 4706 4708 4543 4741 4746
* 4522 1
+ 4512 4748
+ 4540 4749
+ 4558 4530
= 4751 4718
= 4530 1
+ 64 1343
+ 4512 4754
+ 807 438
+ 4518 4756
= 4757 1
+ 4512 1343
+ 64 4759
+ 4518 438
+ 807 4761
= 4762 808
= 4569 4648
spec 15 4512 800
spec 4764 1343 4765
refl 4760
law 4767
subst 4763 4759 4700 4766 4768
+ 4518 808
= 4770 4584
spec 4576 64 4577
spec 4771 1343 4772
subst 4758 4760 4701 4769 4773
= 4530 4569
= 4529 1
* 4548 1
* 4550 5
= 4778 1
+ 59 4607
+ 69 757
= 4781 1
+ 64 4607
+ 807 757
= 4784 808
refl 4783
law 4786
subst 4785 4607 1343 4623 4787
+ 1 757
= 4781 4789
refl 4780
law 4791
subst 4790 59 64 4653 4792
subst 4782 4783 4754 4788 4793
spec 4672 1 4678
subst 4779 4780 4754 4794 4795
= 4529 64
refl 4748
law 4798
subst 4797 4522 4548 4693 4799
subst 4776 4777 4754 4796 4800
refl 4749
law 4802
subst 4775 4748 4754 4801 4803
subst 4753 4755 4701 4774 4804
refl 4750
law 4806
subst 4752 4749 4701 4805 4807
+ 1 4530
= 4531 4809
+ 3165 4749
refl 4811
law 4812
subst 4810 3165 4540 4617 4813
subst 4539 4750 4702 4808 4814
subst 4539 4702 4543 4747 4815
subst 4539 4543 4544 4699 4816
subst 4533 113 17 4538 4817
subst 4521 4522 127 4528 4818
mp 4516 4517 4819
intro 4820
mp 4511 800 4821
intro 4822
gen 4823
mp 116 800 4824
intro 4825
dne 4826
mp 4505 800 4827
intro 4828
gen 4829
mp 131 800 4830
intro 4831
dne 4832
intro 4833
intro 4834
gen 4835
gen 4836
gen 4837
gen 4838
mp 158 4501 4839
intro 4840
+ 223 112
+ 4842 1
= 4843 133
imp 4844 89
all 4845
imp 4846 89
+ 437 127
+ 4848 1
= 4849 4842
imp 4850 89
all 4851
imp 4852 89
+ 4842 8
= 4854 133
spec 4851 8 800
+ 4848 18
= 4857 2877
+ 4523 1
= 4857 4859
= 4857 1
+ 112 223
+ 5 4862
+ 1 4863
+ 4522 113
+ 4523 4033
= 1 4866
= 4866 1
+ 4548 2877
+ 4550 4551
= 4870 1
+ 1 4862
+ 5 4872
spec 4368 1 4369
spec 32 4862 4874
+ 223 2877
+ 5 4876
+ 437 4551
+ 17 4878
= 4879 25
= 4878 1
+ 1 4842
+ 5 4848
= 4883 8
spec 4691 112 4692
refl 4882
law 4886
subst 4884 4842 4862 4885 4887
+ 437 8
+ 5 3410
= 4889 4890
+ 522 8
+ 5 1896
= 4892 4893
all 4894
spec 34 223 800
spec 4895 1 4896
spec 4891 112 4897
subst 4881 4882 4872 4888 4898
refl 4877
law 4900
subst 4880 4876 4872 4899 4901
+ 4550 1
+ 17 3410
= 4903 4904
+ 135 1
= 4906 4365
all 4907
spec 23 5 800
spec 4908 223 4909
spec 4905 2877 4910
subst 4871 4877 4873 4902 4911
subst 4871 4873 4864 4875 4912
+ 4548 113
+ 4550 4033
= 4915 4903
refl 4914
law 4917
subst 4916 113 2877 4038 4918
+ 1 4033
= 4866 4920
refl 4865
law 4922
subst 4921 4522 4548 4693 4923
subst 4868 4914 4869 4919 4924
subst 4868 4869 4864 4913 4925
subst 4867 4865 4864 4926 4923
+ 4862 13
+ 127 437
+ 5 17
+ 4929 4930
= 4931 1
+ 1 4548
+ 112 4933
+ 5 4550
+ 127 4935
= 4936 1
+ 112 4548
+ 1 4938
+ 127 4550
+ 5 4940
= 4941 8
+ 127 25
+ 17 128
= 4943 4944
spec 4048 5 4049
spec 4945 223 4946
refl 4939
law 4948
subst 4942 4938 4863 4947 4949
+ 127 8
+ 5 128
= 4951 4952
spec 4048 1 4049
spec 4953 4548 4954
subst 4937 4939 4864 4950 4955
+ 223 13
+ 112 4957
+ 437 4930
+ 127 4959
= 4960 128
= 4959 1
+ 1 4522
+ 5 4523
= 4964 8
refl 4963
law 4966
subst 4965 4522 4548 4693 4967
spec 4891 5 4897
subst 4962 4963 4933 4968 4969
refl 4958
law 4971
subst 4961 4957 4933 4970 4972
+ 4929 1
+ 127 3410
= 4974 4975
+ 4522 1
= 4977 4045
all 4978
spec 23 112 800
spec 4979 223 4980
spec 4976 13 4981
subst 4932 4958 4934 4973 4982
subst 4932 4934 4864 4956 4983
+ 4862 8
+ 4929 18
= 4986 4974
refl 4985
law 4988
subst 4987 8 13 4328 4989
+ 1 18
= 4857 4991
refl 4854
law 4993
subst 4992 4842 4862 4885 4994
subst 4861 4985 4928 4990 4995
subst 4861 4928 4864 4984 4996
subst 4861 4864 4865 4927 4997
subst 4860 113 17 4538 4998
subst 4858 4522 127 4528 4999
mp 4855 4856 5000
intro 5001
mp 4853 800 5002
intro 5003
gen 5004
mp 116 800 5005
intro 5006
dne 5007
mp 4847 800 5008
intro 5009
gen 5010
mp 131 800 5011
intro 5012
dne 5013
intro 5014
intro 5015
gen 5016
gen 5017
gen 5018
gen 5019
mp 145 4841 5020
intro 5021
= 128 17
imp 5023 89
all 5024
imp 5025 89
= 4951 17
spec 3407 8 800
+ 223 18
= 5029 1
= 5029 13
= 1 127
+ 223 17
= 1 5033
refl 4033
law 5035
subst 5034 4033 112 800 5036
refl 112
law 5038
subst 5032 112 4033 5037 5039
+ 1 4551
+ 4033 1
+ 5033 5
= 1 5043
= 5043 1
+ 4551 1
+ 17 223
+ 5047 5
= 5048 1
+ 5 2876
spec 32 127 4874
+ 17 4522
= 5052 25
= 3405 2881
spec 15 127 800
spec 5054 1 5055
refl 4952
law 5057
subst 5053 128 2876 5056 5058
+ 5047 1
+ 17 3405
= 5060 5061
spec 4908 127 4909
spec 5062 1 5063
subst 5049 4952 5050 5059 5064
subst 5049 5050 5041 5051 5065
= 5043 13
spec 5054 5 5055
refl 5042
law 5069
subst 5067 4033 4551 5068 5070
subst 5045 5046 5041 5066 5071
subst 5044 5042 5041 5072 5070
+ 127 13
+ 223 4930
= 5075 1
+ 5 5033
= 5077 8
refl 4920
law 5079
subst 5078 4033 4551 5068 5080
all 4891
spec 34 127 800
spec 5082 1 5083
spec 4047 5 5084
subst 5076 4920 5041 5081 5085
= 5029 3405
refl 4951
law 5088
subst 5087 8 13 4328 5089
subst 5030 5074 5041 5086 5090
subst 5030 5041 5042 5073 5091
subst 5031 4033 112 5040 5092
subst 5030 113 17 4538 5093
mp 5027 5028 5094
intro 5095
mp 3409 800 5096
intro 5097
gen 5098
mp 116 800 5099
intro 5100
dne 5101
mp 5026 800 5102
intro 5103
gen 5104
mp 116 800 5105
intro 5106
dne 5107
intro 5108
intro 5109
gen 5110
gen 5111
gen 5112
mp 126 5022 5113
intro 5114
= 4063 1
spec 106 0 800
= 4141 1
subst 5118 5 1 800 4314
mp 5116 5117 5119
intro 5120
intro 5121
gen 5122
gen 5123
mp 111 5115 5124
intro 5125
= 4055 184
spec 100 51 800
= 1 6
subst 5129 184 207 4077 4270
subst 4060 207 184 5130 4057
mp 5127 5128 5131
intro 5132
gen 5133
mp 103 5126 5134
intro 5135
spec 95 1 800
spec 3 1 800
mp 3 5137 5138
intro 5139
gen 5140
mp 98 5136 5141
intro 5142
= 4061 1
spec 90 0 800
mp 5144 5145 4067
intro 5146
gen 5147
mp 93 5143 5148
intro 5149
* 69 184
* 5 184
* 17 5152
= 5151 5153
imp 84 5154
all 5155
* 59 0
* 1 0
* 5 5158
= 5157 5159
ind 84
* 69 0
= 5162 1
* 5 0
* 17 0
= 5165 70
= 1 5164
mul0 1
law 5168
refl 5158
law 5170
subst 5167 5158 0 5169 5171
refl 5164
law 5173
subst 5166 0 5158 5172 5174
= 1 5165
mul0 5
law 5177
subst 5176 5164 0 5178 5174
subst 3100 5164 5159 5175 5179
mul0 59
law 5181
subst 5163 0 5159 5180 5182
mp 5160 5161 5183
* 290 6
= 5185 1
+ 82 69
* 290 5
+ 5188 290
= 5189 1
+ 83 69
* 112 69
+ 5192 290
= 5193 1
+ 59 5
* 17 5195
+ 69 17
* 112 5197
= 5198 4658
* 17 6
= 1 5200
mulS 5 1
law 5202
refl 5152
law 5204
subst 5201 5152 5195 5203 5205
refl 5196
law 5207
subst 5199 5195 5152 5206 5208
= 1 5198
+ 69 1
* 112 5211
+ 5192 4658
= 5212 5213
* 127 8
+ 260 4513
= 5215 5216
all 5217
spec 74 17 800
spec 5218 59 5219
spec 5214 5 5220
subst 5210 5196 5191 5221 5208
subst 5194 5196 5153 5209 5222
+ 1 290
= 5189 5224
refl 5187
law 5226
subst 5225 82 83 800 5227
subst 5190 5191 5153 5223 5228
mulS 69 1
law 5230
subst 5186 5187 5153 5229 5231
intro 5232
gen 5233
mp 5156 5184 5234
gen 5235
gen 5236
mp 87 5150 5237
intro 5238
+ 112 17
* 5240 5
= 5241 1
* 1 18
* 5 5240
= 5244 1
+ 4650 64
+ 4512 807
= 5247 1
+ 70 64
+ 148 807
= 5250 304
spec 66 1 800
spec 65 5 5252
refl 5249
law 5254
subst 5251 64 59 5253 5255
+ 1 807
= 5247 5257
spec 65 17 5252
refl 5246
law 5260
subst 5258 4650 70 5259 5261
subst 5248 5249 77 5256 5262
* 5 113
+ 4512 59
= 5264 5265
spec 74 1 800
spec 73 17 5267
spec 5266 5 5268
subst 5245 5246 77 5263 5269
* 5240 1
* 1 5240
= 5271 5272
spec 66 18 800
spec 5273 1 5274
subst 5242 5243 77 5270 5275
gen 5276
gen 5277
gen 5278
mp 81 5239 5279
intro 5280
* 17 4294
* 17 184
+ 69 5283
= 5282 5284
imp 72 5285
all 5286
* 5 4061
+ 59 5164
= 5288 5289
ind 72
* 17 4063
= 5292 1
= 69 1
+ 59 0
+ 69 0
= 5296 5211
refl 5295
law 5298
subst 5297 0 5164 5179 5299
= 1 5296
add0 59
law 5302
subst 5301 5295 59 5303 5299
subst 5294 5295 5289 5300 5304
= 5292 70
refl 5288
law 5307
subst 5306 4061 1 4067 5308
subst 5293 59 5289 5305 5309
mp 5290 5291 5310
* 112 4308
= 5312 1
* 17 9
s 18
* 112 5315
= 5316 1
+ 68 17
* 112 18
+ 5319 112
= 5320 1
+ 71 17
+ 290 148
+ 5323 112
= 5324 1
+ 70 17
+ 69 5326
+ 148 112
+ 290 5328
= 5329 291
* 112 6
= 1 5331
mulS 17 1
law 5333
refl 5283
law 5335
subst 5332 5283 5326 5334 5336
refl 5327
law 5338
subst 5330 5326 5283 5337 5339
+ 5323 1
+ 290 304
= 5341 5342
+ 3151 1
+ 250 8
= 5344 5345
all 5346
spec 23 69 800
spec 5347 70 5348
spec 5343 17 5349
subst 5325 5327 5284 5340 5350
= 5320 2877
refl 5318
law 5353
subst 5352 68 71 800 5354
subst 5321 5322 5284 5351 5355
mulS 17 8
law 5357
subst 5317 5318 5284 5356 5358
= 5312 4658
addS 5 1
law 5361
refl 5282
law 5363
subst 5360 4294 9 5362 5364
subst 5313 5314 5284 5359 5365
intro 5366
gen 5367
mp 5287 5311 5368
gen 5369
gen 5370
mp 75 5281 5371
intro 5372
= 5152 2197
imp 65 5374
all 5375
= 5158 48
ind 65
= 5164 1
* 0 5
= 1 5380
spec 49 1 800
refl 48
law 5383
subst 5381 48 0 5382 5384
subst 5379 0 48 5385 5169
mp 5377 5378 5386
= 5200 1
= 5197 1
+ 64 5
* 6 17
= 1 5391
spec 62 1 800
spec 61 5 5393
refl 2197
law 5395
subst 5392 2197 5390 5394 5396
= 5197 42
refl 5195
law 5399
subst 5398 59 64 800 5400
subst 5389 5390 2197 5397 5401
subst 5388 5195 2197 5402 5203
intro 5403
gen 5404
mp 5376 5387 5405
gen 5406
mp 67 5373 5407
intro 5408
* 6 184
+ 5152 184
= 5410 5411
imp 61 5412
all 5413
+ 5158 0
= 2357 5415
ind 61
= 2361 1
+ 5164 0
= 1 5419
add0 5158
law 5421
refl 5415
law 5423
subst 5420 5415 5158 5422 5424
subst 3100 5158 5415 5425 5172
subst 5418 0 5415 5426 2365
mp 5416 5417 5427
* 159 6
= 5429 1
+ 3443 159
= 5431 1
+ 60 6
+ 69 5
+ 5434 159
= 5435 1
+ 60 5
s 5437
+ 5434 17
s 5439
= 5440 1
+ 5195 1
s 5442
+ 5197 5
s 5444
= 5445 1
+ 5195 184
+ 5197 6
= 5448 4296
refl 5447
law 5450
subst 5449 5195 5152 5206 5451
= 1 5448
addS 5195 1
law 5454
subst 5453 5447 5443 5455 5451
subst 5446 5447 5411 5452 5456
= 5440 184
+ 5434 1
+ 5211 5
= 5459 5460
+ 290 5
+ 5462 1
+ 291 5
= 5463 5464
all 5465
spec 29 59 800
spec 5466 1 5467
spec 5461 5 5468
refl 5438
law 5470
subst 5458 5437 5442 5469 5471
subst 5441 5443 5411 5457 5472
addS 60 5
law 5474
subst 5436 5438 5411 5473 5475
= 5431 4300
subst 5477 58 60 800 2508
subst 5432 5433 5411 5476 5478
mulS 6 1
law 5480
subst 5430 2506 5411 5479 5481
intro 5482
gen 5483
mp 5414 5428 5484
gen 5485
mp 63 5409 5486
intro 5487
* 51 184
= 5489 184
imp 56 5490
all 5491
* 51 0
= 5493 0
ind 56
mul0 51
law 5496
mp 5494 5495 5497
* 51 6
= 5499 1
+ 55 51
+ 418 51
= 5502 1
+ 55 0
s 5504
+ 418 0
s 5506
= 5507 1
s 55
= 419 184
refl 5509
law 5511
subst 5510 55 1 800 5512
= 5507 184
add0 55
law 5515
refl 5505
law 5517
subst 5514 5504 55 5516 5518
subst 5508 5509 184 5513 5519
addS 55 0
law 5521
subst 5503 5505 184 5520 5522
mulS 51 1
law 5524
subst 5500 5501 184 5523 5525
intro 5526
gen 5527
mp 5492 5498 5528
mp 57 5488 5529
intro 5530
* 5 51
= 5532 1
+ 5158 1
+ 5164 5
= 5535 1
= 5535 13
refl 5534
law 5538
subst 5537 5158 0 5169 5539
subst 5536 2 1 5138 5540
mulS 1 0
law 5542
subst 5533 5534 1 5541 5543
gen 5544
mp 54 5531 5545
intro 5546
* 0 184
= 5548 0
imp 49 5549
all 5550
* 0 0
= 5552 0
ind 49
mul0 0
law 5555
mp 5553 5554 5556
* 0 6
= 5558 1
+ 48 0
+ 5380 0
= 5561 1
add0 48
law 5563
subst 5562 48 0 800 5564
mulS 0 1
law 5566
subst 5559 5560 0 5565 5567
intro 5568
gen 5569
mp 5551 5557 5570
mp 50 5547 5571
intro 5572
= 113 25
imp 5574 1554
= 128 8
= 127 5
imp 5576 5577
all 5578
spec 40 17 800
spec 5579 5 5580
spec 5575 1 5581
= 135 1
= 4407 1
spec 14 5 4056
subst 5584 13 8 5585 800
subst 5583 42 8 5586 4450
mp 36 5582 5587
intro 5588
gen 5589
gen 5590
gen 5591
mp 47 5573 5592
intro 5593
+ 17 184
= 5595 4294
imp 5596 37
imp 38 5597
all 5598
= 4063 4061
imp 5600 104
ind 38
subst 5118 4061 1 4067 800
subst 267 4063 1 5603 4317
intro 5604
mp 5601 5602 5605
= 4402 9
inj 25 8
law 5608
+ 112 6
= 5610 1
subst 5611 4294 9 5362 800
= 1 5610
addS 17 1
law 5614
refl 5595
law 5616
subst 5613 5595 4402 5615 5617
subst 4405 5595 9 5612 5618
mp 5607 5609 5619
mp 36 800 5620
intro 5621
intro 5622
gen 5623
mp 5599 5606 5624
gen 5625
gen 5626
mp 41 5594 5627
intro 5628
+ 112 18
= 5630 1
+ 5240 5
= 5632 1
+ 4930 1
+ 17 112
+ 5635 1
+ 17 113
= 5636 5637
spec 4908 17 4909
spec 5638 1 5639
= 5632 13
spec 4418 5 4419
refl 19
law 5643
subst 5641 18 4930 5642 5644
subst 5633 5634 31 5640 5645
= 1 5632
+ 5240 1
+ 112 25
= 5648 5649
= 5042 4951
all 5651
spec 23 17 800
spec 5652 5 5653
spec 5650 1 5654
subst 5647 19 20 5655 5644
subst 5631 19 31 5646 5656
gen 5657
gen 5658
gen 5659
mp 35 5629 5660
intro 5661
+ 17 13
+ 135 17
= 1 5664
spec 5652 1 5653
spec 4907 5 5666
refl 26
law 5668
subst 5665 26 5663 5667 5669
= 5630 113
refl 20
law 5672
subst 5671 8 13 4328 5673
subst 5631 5663 26 5670 5674
subst 5633 20 26 5675 5655
gen 5676
gen 5677
gen 5678
mp 30 5662 5679
intro 5680
+ 18 184
+ 17 4294
= 5682 5683
imp 21 5684
all 5685
+ 8 0
+ 5 4061
= 5687 5688
ind 21
+ 18 0
= 5691 1
= 18 25
= 1 4063
refl 4061
law 5695
subst 5694 4061 1 4067 5696
refl 8
law 5698
subst 5693 1 4061 5697 5699
add0 8
law 5701
subst 5692 8 5688 5700 5702
mp 5689 5690 5703
+ 5240 6
= 5705 1
s 19
s 5632
= 5708 1
s 20
s 5630
= 5711 1
+ 17 9
+ 112 5315
= 5714 113
= 1 4308
subst 5716 4294 9 5362 4375
refl 5713
law 5718
subst 5715 9 4294 5717 5719
= 1 5714
addS 17 8
law 5722
subst 5721 5713 5710 5723 5719
subst 5712 5713 5683 5720 5724
= 5708 184
refl 5707
law 5727
subst 5726 19 20 800 5728
subst 5709 5710 5683 5725 5729
addS 18 1
law 5731
subst 5706 5707 5683 5730 5732
intro 5733
gen 5734
mp 5686 5704 5735
gen 5736
gen 5737
mp 24 5681 5738
intro 5739
+ 184 5
= 4294 5741
imp 14 5742
all 5743
= 4061 2
ind 14
+ 0 5
= 1 5747
refl 2
law 5749
subst 5748 2 1 5138 5750
subst 5116 1 2 5751 4067
mp 5745 5746 5752
= 5315 1
s 13
+ 6 17
= 1 5756
spec 11 1 800
spec 10 5 5758
refl 5741
law 5760
subst 5757 5741 5755 5759 5761
= 5315 184
refl 9
law 5764
subst 5763 8 13 800 5765
subst 5754 5755 5741 5762 5766
subst 4309 9 5741 5767 5362
intro 5768
gen 5769
mp 5744 5753 5770
gen 5771
mp 16 5740 5772
intro 5773
+ 6 184
s 4294
= 5775 5776
imp 10 5777
all 5778
+ 184 0
= 5780 4062
ind 10
+ 6 0
= 5783 1
subst 4247 1 4061 5697 4270
add0 184
law 5786
subst 5784 184 4062 5785 5787
mp 5781 5782 5788
+ 159 6
= 5790 1
s 7
s 4310
= 5793 1
s 9
s 5315
= 5796 184
refl 5795
law 5798
subst 5797 9 4294 5717 5799
= 5793 184
refl 5792
law 5802
subst 5801 7 9 800 5803
subst 5794 5795 5776 5800 5804
addS 6 1
law 5806
subst 5791 5792 5776 5805 5807
intro 5808
gen 5809
mp 5779 5789 5810
gen 5811
mp 12 5774 5812
intro 5813
+ 0 184
= 5815 184
imp 3 5816
all 5817
+ 0 0
= 5819 0
ind 3
add0 0
law 5822
mp 5820 5821 5823
+ 0 6
= 5825 1
s 2
s 5747
= 5828 184
refl 5827
law 5830
subst 5829 2 1 800 5831
addS 0 1
law 5833
subst 5826 5827 184 5832 5834
intro 5835
gen 5836
mp 5818 5824 5837
mp 4 5814 5838"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((n2 * n3) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((((n4 * n5) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (((n2 * n3) + n6) = n0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (((n4 * n5) + n6) = n0))))) → (n3 = n5))))))))))) :=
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
