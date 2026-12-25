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
  peanis_table% "v n2
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 10 6
s 4
* 12 1
v n1
+ 13 14
= 15 3
imp 16 6
imp 11 17
imp 9 18
all 19
all 20"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
imp 188 105
imp 109 201
all 202
all 203
= 28 113
imp 205 95
all 206
imp 207 95
imp 208 185
imp 118 175
imp 210 95
imp 209 211
imp 212 95
imp 213 210
all 214
all 215
all 216
= 10 20
imp 218 95
all 219
imp 220 95
imp 184 221
all 222
all 223
imp 196 95
imp 225 188
all 226
all 227
= 113 8
= 20 0
+ 113 20
= 231 11
imp 230 232
imp 229 233
all 234
all 235
all 236
all 237
+ 57 0
= 177 239
all 240
* 1 20
+ 242 0
= 8 243
imp 105 244
all 245
all 246
all 247
v n6
v n5
+ 249 250
= 251 20
+ 128 113
= 253 8
* 249 0
+ 255 128
* 250 0
+ 257 113
+ 256 258
+ 76 8
= 259 260
imp 254 261
imp 252 262
all 263
all 264
all 265
all 266
all 267
all 268
all 269
* 113 20
= 271 65
imp 230 272
imp 229 273
all 274
all 275
all 276
all 277
* 250 128
= 279 20
* 250 113
= 281 8
* 128 0
+ 283 113
* 250 284
= 285 260
imp 282 286
imp 280 287
all 288
all 289
all 290
all 291
all 292
all 293
hyp
= 28 57
imp 296 95
all 297
imp 298 95
= 239 20
imp 300 95
all 301
imp 302 95
= 239 8
imp 303 304
imp 299 175
imp 306 95
imp 305 307
imp 308 95
= 239 113
imp 310 95
all 311
imp 312 95
imp 313 300
= 114 57
imp 315 95
all 316
imp 317 95
imp 318 175
imp 319 95
imp 314 320
imp 321 95
imp 322 319
= 28 128
imp 324 95
all 325
imp 326 95
= 11 113
imp 327 328
= 129 20
imp 330 95
all 331
imp 332 95
imp 333 175
imp 334 95
imp 329 335
imp 336 95
imp 337 334
all 338
spec 216 8 295
spec 339 57 340
spec 323 0 341
+ 57 8
= 28 343
imp 344 95
all 345
imp 346 95
+ 343 0
= 348 20
imp 349 95
all 350
imp 351 95
+ 57 20
+ 353 0
= 354 8
imp 355 95
all 356
imp 357 95
= 11 353
imp 359 95
all 360
imp 361 95
= 343 0
imp 362 363
imp 358 364
spec 203 239 295
spec 365 8 366
= 161 343
imp 368 95
all 369
imp 370 95
imp 371 95
s 113
+ 373 0
= 374 8
imp 375 95
all 376
imp 377 95
imp 378 95
imp 328 95
all 380
imp 381 95
imp 379 382
spec 227 8 295
spec 383 239 384
+ 1 20
s 386
+ 387 0
= 388 386
imp 389 95
all 390
imp 391 95
+ 1 8
spec 173 393 295
s 57
* 395 8
+ 396 20
+ 397 57
+ 398 0
= 399 386
imp 400 95
all 401
imp 402 95
= 388 398
imp 404 95
all 405
imp 406 95
+ 1 113
s 408
+ 409 0
* 395 20
+ 411 113
+ 412 57
= 410 413
imp 414 95
all 415
imp 416 95
+ 413 0
= 418 8
imp 419 95
all 420
imp 421 95
= 410 8
imp 423 95
all 424
imp 425 95
imp 422 426
imp 417 427
+ 1 128
s 429
+ 430 0
= 431 20
imp 432 95
all 433
imp 434 95
= 431 8
imp 436 95
all 437
imp 438 95
imp 109 439
imp 435 440
all 441
* 395 0
+ 443 8
+ 444 57
s 393
spec 126 446 295
spec 442 445 447
spec 428 393 448
+ 446 443
= 450 445
spec 405 443 295
+ 387 396
= 453 0
* 57 8
+ 455 57
+ 443 456
= 0 398
= 398 0
+ 455 1
+ 443 460
* 1 8
+ 462 57
+ 54 463
+ 461 464
+ 460 463
= 466 456
+ 395 1
= 468 395
* 57 20
+ 470 1
+ 242 57
+ 471 472
+ 470 57
= 473 474
+ 443 471
+ 54 472
+ 476 477
+ 443 474
= 478 479
imp 475 480
imp 469 481
* 57 113
+ 483 1
* 1 113
+ 485 57
+ 484 486
= 487 8
+ 443 484
+ 54 486
+ 489 490
= 491 444
imp 488 492
imp 469 493
all 494
= 468 20
* 57 128
+ 497 1
* 1 128
+ 499 57
+ 498 500
= 501 8
+ 443 498
+ 54 500
+ 503 504
= 505 260
imp 502 506
imp 496 507
all 508
all 509
* 57 250
+ 511 1
+ 512 113
= 513 8
+ 443 512
+ 54 113
+ 515 516
= 517 260
imp 514 518
imp 496 519
all 520
all 521
all 522
+ 443 128
+ 524 516
= 525 260
imp 254 526
imp 496 527
all 528
all 529
all 530
all 531
+ 395 250
= 533 20
+ 524 258
= 535 260
imp 254 536
imp 534 537
all 538
all 539
all 540
all 541
all 542
spec 269 395 295
spec 543 1 544
spec 532 460 545
spec 523 463 546
spec 510 395 547
spec 495 456 548
spec 482 0 549
spec 3 395 295
mp 469 550 551
+ 1 57
= 553 57
+ 57 1
= 555 57
+ 61 1
+ 54 57
+ 557 558
+ 61 57
= 559 560
imp 554 561
imp 556 562
= 553 8
+ 61 8
= 559 565
imp 564 566
imp 556 567
all 568
= 555 20
= 559 260
imp 564 571
imp 570 572
all 573
all 574
= 408 8
+ 557 516
= 577 260
imp 576 578
imp 570 579
all 580
all 581
all 582
+ 61 128
+ 584 516
= 585 260
imp 254 586
imp 570 587
all 588
all 589
all 590
all 591
+ 57 250
= 593 20
+ 584 258
= 595 260
imp 254 596
imp 594 597
all 598
all 599
all 600
all 601
all 602
spec 269 57 295
spec 603 1 604
spec 592 1 605
spec 583 57 606
spec 575 57 607
spec 569 57 608
spec 563 8 609
spec 3 57 295
mp 556 610 611
spec 6 57 295
mp 554 612 613
mp 467 552 614
= 57 464
= 444 461
+ 396 471
= 397 618
= 57 0
+ 618 0
= 398 621
imp 620 622
imp 619 623
= 412 8
= 413 11
imp 620 626
imp 625 627
all 628
* 395 113
+ 630 128
= 631 8
+ 631 20
= 633 11
imp 230 634
imp 632 635
all 636
all 637
spec 237 444 295
spec 638 57 639
spec 629 461 640
spec 624 464 641
= 397 0
+ 462 1
+ 443 644
+ 54 460
+ 645 646
+ 644 460
= 648 460
+ 242 1
+ 650 471
= 651 471
+ 443 650
+ 54 471
+ 653 654
= 655 476
imp 652 656
imp 469 657
+ 485 1
+ 659 484
= 660 8
+ 443 659
+ 54 484
+ 662 663
= 664 444
imp 661 665
imp 469 666
all 667
+ 499 1
+ 669 498
= 670 8
+ 443 669
+ 54 498
+ 672 673
= 674 260
imp 671 675
imp 496 676
all 677
all 678
* 1 250
+ 680 1
+ 681 113
= 682 8
+ 443 681
+ 684 516
= 685 260
imp 683 686
imp 496 687
all 688
all 689
all 690
spec 532 644 545
spec 691 460 692
spec 679 395 693
spec 668 460 694
spec 658 0 695
mp 469 696 551
+ 1 1
= 698 1
+ 54 1
+ 700 557
= 701 557
imp 699 702
imp 554 703
= 698 8
= 701 565
imp 705 706
imp 554 707
all 708
= 553 20
= 701 260
imp 705 711
imp 710 712
all 713
all 714
+ 61 113
+ 700 716
= 717 260
imp 576 718
imp 710 719
all 720
all 721
all 722
+ 54 128
+ 724 716
= 725 260
imp 254 726
imp 710 727
all 728
all 729
all 730
all 731
+ 1 250
= 733 20
+ 724 258
= 735 260
imp 254 736
imp 734 737
all 738
all 739
all 740
all 741
all 742
spec 269 1 295
spec 743 57 744
spec 732 1 745
spec 723 1 746
spec 715 57 747
spec 709 1 748
spec 704 8 749
mp 554 750 613
spec 3 1 295
mp 699 751 752
mp 649 697 753
= 8 646
= 443 645
+ 396 650
= 396 757
+ 757 0
= 397 759
imp 230 760
imp 758 761
= 411 8
= 113 0
= 412 11
imp 764 765
imp 763 766
all 767
= 630 8
+ 630 20
= 770 11
imp 230 771
imp 769 772
all 773
all 774
spec 237 443 295
spec 775 8 776
spec 768 645 777
spec 762 646 778
= 396 0
+ 61 644
* 395 781
* 395 644
= 783 644
* 395 57
= 785 395
* 395 650
= 787 650
+ 61 650
* 395 789
= 790 653
imp 788 791
imp 786 792
* 395 659
= 794 8
+ 61 659
* 395 796
= 797 444
imp 795 798
imp 786 799
all 800
= 785 20
* 395 669
= 803 8
+ 61 669
* 395 805
= 806 260
imp 804 807
imp 802 808
all 809
all 810
* 395 716
= 812 260
imp 769 813
imp 802 814
all 815
all 816
all 817
* 395 128
= 819 20
* 395 284
= 821 260
imp 769 822
imp 820 823
all 824
all 825
all 826
all 827
spec 293 395 295
spec 828 57 829
spec 818 644 830
spec 811 395 831
spec 801 644 832
spec 793 0 833
spec 59 395 295
mp 786 834 835
* 395 1
= 837 1
* 395 700
= 839 700
imp 838 840
imp 838 841
= 837 8
+ 54 8
= 839 844
imp 843 845
imp 838 846
all 847
= 837 20
= 839 260
imp 843 850
imp 849 851
all 852
all 853
* 395 516
= 855 260
imp 769 856
imp 849 857
all 858
all 859
all 860
spec 828 1 829
spec 861 1 862
spec 854 1 863
spec 848 1 864
spec 842 8 865
spec 52 395 295
mp 838 866 867
mp 838 868 867
mp 784 836 869
= 0 781
= 395 395
= 396 443
imp 105 873
imp 872 874
= 395 8
= 411 65
imp 230 877
imp 876 878
all 879
all 880
spec 277 395 295
spec 881 0 882
spec 880 395 883
spec 875 781 884
refl 395
law 886
mp 872 885 887
+ 455 650
= 0 889
= 889 0
add0 0
law 892
+ 0 644
+ 8 650
= 895 11
= 650 0
add0 1
law 898
= 650 2
spec 55 8 295
refl 644
law 902
subst 900 462 1 901 903
subst 897 698 1 899 904
refl 894
law 906
subst 896 644 1 905 907
+ 0 650
= 889 909
spec 62 0 295
refl 781
law 912
subst 910 61 0 911 913
subst 891 894 2 908 914
subst 891 2 0 893 915
subst 890 781 0 916 913
mp 871 888 917
subst 780 782 645 870 918
mp 756 779 919
+ 462 471
= 0 921
= 921 0
spec 6 8 295
+ 1 460
+ 1 471
= 926 5
= 471 0
+ 8 1
add0 8
law 930
= 471 2
spec 62 8 295
refl 460
law 934
subst 932 455 8 933 935
subst 928 929 8 931 936
refl 925
law 938
subst 927 460 8 937 939
+ 0 471
= 921 941
spec 55 0 295
refl 646
law 944
subst 942 54 1 943 945
subst 923 925 393 940 946
subst 923 393 8 924 947
subst 922 646 8 948 945
mp 755 920 949
subst 643 647 461 754 950
mp 617 642 951
= 57 463
+ 462 0
= 57 954
imp 620 955
spec 247 0 295
spec 246 57 957
spec 956 463 958
= 57 57
= 57 243
imp 620 961
+ 485 0
= 8 963
imp 105 964
all 965
spec 247 8 295
spec 966 57 967
spec 962 57 968
refl 57
law 970
mp 960 969 971
mp 953 959 972
mp 616 952 973
subst 459 465 457 615 974
refl 445
law 976
subst 458 445 457 975 977
+ 54 456
+ 979 645
+ 456 644
= 981 456
+ 1 395
= 983 395
+ 474 650
= 985 474
+ 54 474
+ 987 653
= 988 479
imp 986 989
imp 984 990
+ 483 57
+ 992 659
= 993 8
+ 54 992
+ 995 662
= 996 444
imp 994 997
imp 984 998
all 999
= 983 20
+ 497 57
+ 1002 669
= 1003 8
+ 54 1002
+ 1005 672
= 1006 260
imp 1004 1007
imp 1001 1008
all 1009
all 1010
+ 511 57
+ 1012 113
= 1013 8
+ 54 1012
+ 443 113
+ 1015 1016
= 1017 260
imp 1014 1018
imp 1001 1019
all 1020
all 1021
all 1022
+ 724 1016
= 1024 260
imp 254 1025
imp 1001 1026
all 1027
all 1028
all 1029
all 1030
spec 743 395 744
spec 1031 456 1032
spec 1023 644 1033
spec 1011 395 1034
spec 1000 456 1035
spec 991 0 1036
spec 6 395 295
mp 984 1037 1038
+ 560 700
= 1040 560
imp 556 1041
imp 556 1042
= 555 8
= 1040 565
imp 1044 1045
imp 556 1046
all 1047
= 1040 260
imp 1044 1049
imp 570 1050
all 1051
all 1052
+ 57 113
= 1054 8
+ 560 516
= 1056 260
imp 1055 1057
imp 570 1058
all 1059
all 1060
all 1061
spec 592 57 605
spec 1062 1 1063
spec 1053 57 1064
spec 1048 57 1065
spec 1043 8 1066
mp 556 1067 611
mp 556 1068 611
mp 982 1039 1069
= 446 979
+ 462 474
= 387 1072
+ 1072 0
= 453 1074
imp 780 1075
imp 1073 1076
= 409 8
= 411 0
+ 409 411
= 1080 11
imp 1079 1081
imp 1078 1082
all 1083
= 430 8
+ 430 20
= 1086 11
imp 230 1087
imp 1085 1088
all 1089
all 1090
spec 237 446 295
spec 1091 443 1092
spec 1084 979 1093
spec 1077 645 1094
= 387 0
+ 57 393
+ 57 386
= 1098 0
+ 464 646
+ 463 460
= 1101 456
+ 472 471
= 1103 474
+ 477 654
= 1105 987
imp 1104 1106
imp 699 1107
+ 486 484
= 1109 8
+ 490 663
= 1111 844
imp 1110 1112
imp 699 1113
all 1114
= 698 20
+ 500 498
= 1117 8
+ 504 673
= 1119 260
imp 1118 1120
imp 1116 1121
all 1122
all 1123
+ 680 57
+ 1125 113
= 1126 8
+ 54 1125
+ 1128 516
= 1129 260
imp 1127 1130
imp 1116 1131
all 1132
all 1133
all 1134
+ 724 516
= 1136 260
imp 254 1137
imp 1116 1138
all 1139
all 1140
all 1141
all 1142
spec 743 1 744
spec 1143 463 1144
spec 1135 460 1145
spec 1124 1 1146
spec 1115 456 1147
spec 1108 0 1148
mp 699 1149 752
+ 558 557
= 1151 560
imp 556 1152
imp 554 1153
= 1151 565
imp 1044 1155
imp 554 1156
all 1157
= 1151 260
imp 1044 1159
imp 710 1160
all 1161
all 1162
+ 558 716
= 1164 260
imp 1055 1165
imp 710 1166
all 1167
all 1168
all 1169
spec 732 57 745
spec 1170 1 1171
spec 1163 57 1172
spec 1158 57 1173
spec 1154 8 1174
mp 554 1175 613
mp 556 1176 611
mp 1102 1150 1177
= 393 646
+ 462 472
= 57 1180
= 386 0
+ 1180 0
= 1098 1183
imp 1182 1184
imp 1181 1185
= 57 8
= 408 0
+ 57 408
= 1189 11
imp 1188 1190
imp 1187 1191
all 1192
= 353 11
imp 230 1194
imp 1187 1195
all 1196
all 1197
spec 237 57 295
spec 1198 393 1199
spec 1193 464 1200
spec 1186 646 1201
mp 616 1202 973
+ 54 644
+ 1204 646
+ 54 650
+ 1206 654
= 1207 654
imp 652 1208
imp 699 1209
+ 54 659
+ 1211 663
= 1212 844
imp 661 1213
imp 699 1214
all 1215
+ 54 669
+ 1217 673
= 1218 260
imp 671 1219
imp 1116 1220
all 1221
all 1222
+ 54 681
+ 1224 516
= 1225 260
imp 683 1226
imp 1116 1227
all 1228
all 1229
all 1230
spec 1143 644 1144
spec 1231 460 1232
spec 1223 1 1233
spec 1216 460 1234
spec 1210 0 1235
mp 699 1236 752
mp 649 1237 753
= 1 1204
+ 462 650
= 1 1240
+ 1240 0
= 386 1242
imp 230 1243
imp 1241 1244
= 1 8
= 408 11
imp 764 1247
imp 1246 1248
all 1249
= 386 11
imp 230 1251
imp 1246 1252
all 1253
all 1254
spec 237 1 295
spec 1255 8 1256
spec 1250 1204 1257
spec 1245 646 1258
= 1 644
= 1 0
= 1 954
imp 1261 1262
spec 246 1 957
spec 1263 644 1264
= 1 1
= 1 243
imp 1261 1267
spec 966 1 967
spec 1268 1 1269
refl 1
law 1271
mp 1266 1270 1272
mp 1260 1265 1273
mp 1239 1259 1274
mp 755 1275 949
subst 1182 1205 646 1238 1276
mp 1179 1203 1277
subst 1099 1100 979 1178 1278
spec 240 393 295
subst 1096 1097 979 1279 1280
mp 1071 1095 1281
mp 756 1282 919
subst 454 980 457 1070 1283
subst 454 457 445 978 1284
mp 451 452 1285
intro 1286
mp 407 449 1287
+ 397 0
= 1289 1
imp 1290 95
all 1291
imp 1292 95
+ 412 0
= 1294 1
imp 1295 95
all 1296
imp 1297 95
imp 304 95
all 1299
imp 1300 95
= 418 393
imp 1302 95
all 1303
imp 1304 95
imp 1301 1305
imp 1298 1306
+ 631 0
= 1308 1
imp 1309 95
all 1310
imp 1311 95
+ 633 0
= 1313 393
imp 1314 95
all 1315
imp 1316 95
imp 109 1317
imp 1312 1318
all 1319
+ 819 250
+ 1321 0
= 1322 113
imp 1323 95
all 1324
imp 1325 95
+ 1321 20
+ 1327 0
= 1328 136
imp 1329 95
all 1330
imp 1331 95
imp 109 1332
imp 1326 1333
all 1334
all 1335
spec 145 444 295
spec 1336 1 1337
spec 1320 57 1338
spec 1307 8 1339
= 444 1
= 1294 8
imp 1342 95
all 1343
imp 1344 95
imp 643 1345
spec 111 444 295
spec 1346 1 1347
mp 1341 1348 295
mp 1293 1340 1349
mp 303 1350 295
mp 403 1288 1351
mp 392 394 1352
intro 1353
mp 372 385 1354
mp 352 367 1355
s 343
+ 1357 0
= 1358 20
imp 1359 95
all 1360
imp 1361 95
imp 1362 95
s 353
+ 1364 0
= 1365 8
imp 1366 95
all 1367
imp 1368 95
imp 1369 95
imp 1370 362
spec 227 239 295
spec 1371 8 1372
= 1365 353
imp 1374 95
all 1375
imp 1376 95
spec 173 343 295
+ 20 1357
+ 1379 0
= 1380 353
imp 1381 95
all 1382
imp 1383 95
= 1365 1379
imp 1385 95
all 1386
imp 1387 95
s 1054
+ 1389 0
+ 113 1364
= 1390 1391
imp 1392 95
all 1393
imp 1394 95
+ 1391 0
= 1396 8
imp 1397 95
all 1398
imp 1399 95
= 1390 8
imp 1401 95
all 1402
imp 1403 95
imp 1400 1404
imp 1395 1405
+ 57 128
s 1407
+ 1408 0
= 1409 20
imp 1410 95
all 1411
imp 1412 95
= 1409 8
imp 1414 95
all 1415
imp 1416 95
imp 109 1417
imp 1413 1418
all 1419
s 239
+ 8 1421
spec 126 1357 295
spec 1420 1422 1423
spec 1406 343 1424
= 1358 1422
spec 1386 0 295
+ 1364 8
= 1428 0
+ 455 395
+ 61 1430
= 0 1379
= 1379 0
+ 462 395
+ 61 1434
+ 646 1435
+ 460 1434
= 1437 1430
+ 242 395
+ 471 1439
+ 470 395
= 1440 1441
+ 61 1439
+ 654 1443
+ 61 1441
= 1444 1445
imp 1442 1446
imp 554 1447
+ 485 395
+ 484 1449
= 1450 8
+ 61 1449
+ 663 1452
= 1453 565
imp 1451 1454
imp 554 1455
all 1456
+ 499 395
+ 498 1458
= 1459 8
+ 61 1458
+ 673 1461
= 1462 260
imp 1460 1463
imp 710 1464
all 1465
all 1466
+ 54 512
+ 1468 716
= 1469 260
imp 514 1470
imp 710 1471
all 1472
all 1473
all 1474
spec 732 460 745
spec 1475 1434 1476
spec 1467 57 1477
spec 1457 1430 1478
spec 1448 0 1479
mp 554 1480 613
+ 54 395
+ 557 1482
+ 61 395
= 1483 1484
imp 984 1485
imp 556 1486
= 983 8
= 1483 565
imp 1488 1489
imp 556 1490
all 1491
= 1483 260
imp 1488 1493
imp 570 1494
all 1495
all 1496
spec 583 395 606
spec 1497 57 1498
spec 1492 395 1499
spec 1487 8 1500
mp 556 1501 611
mp 984 1502 1038
mp 1438 1481 1503
= 1421 1435
= 20 921
= 1357 0
+ 921 0
= 1379 1508
imp 1507 1509
imp 1506 1510
= 1364 0
= 1391 11
imp 1512 1513
imp 229 1514
all 1515
= 128 8
= 134 11
imp 230 1518
imp 1517 1519
all 1520
all 1521
spec 237 8 295
spec 1522 1421 1523
spec 1516 646 1524
spec 1511 1435 1525
mp 755 1526 949
+ 57 239
+ 57 343
= 1529 0
+ 61 463
+ 464 1531
+ 463 463
= 1533 1434
+ 472 472
= 1535 1439
+ 61 472
+ 477 1537
= 1538 1443
imp 1536 1539
imp 554 1540
+ 486 486
= 1542 8
+ 61 486
+ 490 1544
= 1545 565
imp 1543 1546
imp 554 1547
all 1548
+ 500 500
= 1550 8
+ 61 500
+ 504 1552
= 1553 260
imp 1551 1554
imp 710 1555
all 1556
all 1557
+ 1128 716
= 1559 260
imp 1127 1560
imp 710 1561
all 1562
all 1563
all 1564
spec 732 463 745
spec 1565 463 1566
spec 1558 57 1567
spec 1549 1434 1568
spec 1541 0 1569
mp 554 1570 613
+ 57 57
= 1572 395
+ 558 558
= 1574 1482
imp 1573 1575
imp 699 1576
= 1572 8
= 1574 844
imp 1578 1579
imp 699 1580
all 1581
= 1574 260
imp 1578 1583
imp 1116 1584
all 1585
all 1586
+ 558 516
= 1588 260
imp 1055 1589
imp 1116 1590
all 1591
all 1592
all 1593
spec 1143 57 1144
spec 1594 57 1595
spec 1587 1 1596
spec 1582 395 1597
spec 1577 8 1598
mp 699 1599 752
= 1572 0
s 555
= 1602 177
refl 1602
law 1604
subst 1603 555 57 611 1605
addS 57 1
law 1607
subst 1601 1602 395 1606 1608
mp 1573 1600 1609
mp 1534 1571 1610
= 239 1531
= 1529 1183
imp 363 1613
imp 1181 1614
= 353 0
+ 57 353
= 1617 11
imp 1616 1618
imp 1187 1619
all 1620
spec 1198 239 1199
spec 1621 464 1622
spec 1615 1531 1623
mp 616 1624 973
+ 464 781
+ 463 644
= 1627 463
+ 472 650
= 1629 472
+ 477 789
= 1631 1537
imp 1630 1632
imp 554 1633
+ 486 659
= 1635 8
+ 490 796
= 1637 565
imp 1636 1638
imp 554 1639
all 1640
+ 500 669
= 1642 8
+ 504 805
= 1644 260
imp 1643 1645
imp 710 1646
all 1647
all 1648
spec 1565 644 1566
spec 1649 57 1650
spec 1641 463 1651
spec 1634 0 1652
mp 554 1653 613
+ 558 700
= 1655 558
imp 556 1656
imp 699 1657
= 1655 844
imp 1044 1659
imp 699 1660
all 1661
= 1655 260
imp 1044 1663
imp 1116 1664
all 1665
all 1666
spec 1594 1 1595
spec 1667 1 1668
spec 1662 57 1669
spec 1658 8 1670
mp 699 1671 752
mp 556 1672 611
mp 1628 1654 1673
= 343 1183
imp 105 1675
imp 1181 1676
spec 1198 0 1199
spec 1197 464 1678
spec 1677 781 1679
mp 616 1680 973
mp 871 1681 917
subst 363 1626 1531 1674 1682
mp 1612 1625 1683
subst 1530 1532 1435 1611 1684
spec 240 239 295
subst 1507 1528 1435 1685 1686
mp 1505 1527 1687
subst 1433 1436 1431 1504 1688
refl 1422
law 1690
subst 1432 1422 1431 1689 1691
+ 54 1430
+ 1693 781
+ 1430 644
= 1695 1430
+ 1441 650
= 1697 1441
+ 54 1441
+ 1699 789
= 1700 1445
imp 1698 1701
imp 554 1702
+ 483 395
+ 1704 659
= 1705 8
+ 54 1704
+ 1707 796
= 1708 565
imp 1706 1709
imp 554 1710
all 1711
+ 497 395
+ 1713 669
= 1714 8
+ 54 1713
+ 1716 805
= 1717 260
imp 1715 1718
imp 710 1719
all 1720
all 1721
+ 511 395
+ 1723 113
= 1724 8
+ 54 1723
+ 1726 716
= 1727 260
imp 1725 1728
imp 710 1729
all 1730
all 1731
all 1732
spec 732 1430 745
spec 1733 644 1734
spec 1722 57 1735
spec 1712 1430 1736
spec 1703 0 1737
mp 554 1738 613
+ 1484 700
= 1740 1484
imp 469 1741
imp 556 1742
= 468 8
= 1740 565
imp 1744 1745
imp 556 1746
all 1747
= 1740 260
imp 1744 1749
imp 570 1750
all 1751
all 1752
+ 395 113
= 1754 8
+ 1484 516
= 1756 260
imp 1755 1757
imp 570 1758
all 1759
all 1760
all 1761
spec 592 395 605
spec 1762 1 1763
spec 1753 57 1764
spec 1748 395 1765
spec 1743 8 1766
mp 556 1767 611
mp 469 1768 551
mp 1696 1739 1769
= 1357 1693
+ 462 1441
= 1364 1772
+ 1772 0
= 1428 1774
imp 105 1775
imp 1773 1776
= 1389 8
+ 1389 20
= 1779 11
imp 230 1780
imp 1778 1781
all 1782
= 1408 8
+ 1408 20
= 1785 11
imp 230 1786
imp 1784 1787
all 1788
all 1789
spec 237 1357 295
spec 1790 0 1791
spec 1783 1693 1792
spec 1777 781 1793
= 1617 0
+ 464 979
+ 463 456
= 1797 1430
+ 472 474
= 1799 1441
+ 477 987
= 1801 1699
imp 1800 1802
imp 699 1803
+ 486 992
= 1805 8
+ 490 995
= 1807 844
imp 1806 1808
imp 699 1809
all 1810
+ 500 1002
= 1812 8
+ 504 1005
= 1814 260
imp 1813 1815
imp 1116 1816
all 1817
all 1818
spec 1135 456 1145
spec 1819 1 1820
spec 1811 1430 1821
spec 1804 0 1822
mp 699 1823 752
+ 558 560
= 1825 1484
imp 1573 1826
imp 554 1827
= 1825 565
imp 1578 1829
imp 554 1830
all 1831
= 1825 260
imp 1578 1833
imp 710 1834
all 1835
all 1836
spec 1170 57 1171
spec 1837 57 1838
spec 1832 395 1839
spec 1828 8 1840
mp 554 1841 613
mp 1573 1842 1609
mp 1798 1824 1843
= 343 979
= 1617 1183
imp 1616 1846
imp 1181 1847
= 1054 0
+ 57 1054
= 1850 11
imp 1849 1851
imp 1187 1852
all 1853
spec 1198 343 1199
spec 1854 464 1855
spec 1848 979 1856
mp 616 1857 973
= 353 1183
imp 230 1859
imp 1181 1860
= 1054 11
imp 764 1862
imp 1187 1863
all 1864
spec 1198 8 1199
spec 1865 464 1866
spec 1861 646 1867
mp 616 1868 973
mp 755 1869 949
subst 1616 1100 979 1178 1870
mp 1845 1858 1871
subst 1795 1796 1693 1844 1872
spec 240 343 295
subst 1512 1529 1693 1873 1874
mp 1771 1794 1875
mp 871 1876 917
subst 1429 1694 1431 1770 1877
subst 1429 1431 1422 1692 1878
mp 1426 1427 1879
intro 1880
mp 1388 1425 1881
= 1396 343
imp 1883 95
all 1884
imp 1885 95
imp 1369 1886
imp 318 1887
= 129 57
imp 1889 95
all 1890
imp 1891 95
= 135 343
imp 1893 95
all 1894
imp 1895 95
imp 109 1896
imp 1892 1897
all 1898
+ 250 0
= 1900 113
imp 1901 95
all 1902
imp 1903 95
+ 250 20
+ 1905 0
= 1906 136
imp 1907 95
all 1908
imp 1909 95
imp 109 1910
imp 1904 1911
all 1912
all 1913
spec 145 8 295
spec 1914 57 1915
spec 1899 1421 1916
spec 1888 8 1917
mp 299 1918 295
mp 1362 1919 295
mp 1384 1882 1920
mp 1377 1378 1921
intro 1922
mp 1363 1373 1923
mp 347 1356 1924
intro 1925
mp 305 295 1926
= 11 1
imp 1928 95
all 1929
imp 1930 95
spec 203 0 295
spec 202 1 1932
imp 1301 95
imp 1934 1931
spec 227 1 295
spec 1935 0 1936
* 8 395
+ 1 1938
s 1939
+ 1940 0
= 1941 1939
imp 1942 95
all 1943
imp 1944 95
* 0 395
+ 1 1946
spec 173 1947 295
* 57 395
+ 397 1949
+ 1950 0
= 1951 1939
imp 1952 95
all 1953
imp 1954 95
= 1941 1950
imp 1956 95
all 1957
imp 1958 95
* 20 395
+ 1 1960
s 1961
+ 1962 0
+ 412 1949
= 1963 1964
imp 1965 95
all 1966
imp 1967 95
+ 1964 0
= 1969 8
imp 1970 95
all 1971
imp 1972 95
= 1963 8
imp 1974 95
all 1975
imp 1976 95
imp 1973 1977
imp 1968 1978
* 113 395
+ 1 1980
s 1981
+ 1982 0
= 1983 20
imp 1984 95
all 1985
imp 1986 95
= 1983 8
imp 1988 95
all 1989
imp 1990 95
imp 109 1991
imp 1987 1992
all 1993
+ 444 1949
s 1947
spec 126 1996 295
spec 1994 1995 1997
spec 1979 1947 1998
+ 1996 343
= 2000 1995
spec 1957 343 295
+ 1940 353
= 2003 0
+ 443 1430
= 0 1950
= 1950 0
+ 54 1434
+ 461 2008
+ 54 1439
+ 476 2010
+ 443 1441
= 2011 2012
imp 1442 2013
imp 469 2014
+ 54 1449
+ 489 2016
= 2017 444
imp 1451 2018
imp 469 2019
all 2020
+ 54 1458
+ 503 2022
= 2023 260
imp 1460 2024
imp 496 2025
all 2026
all 2027
spec 523 1434 546
spec 2028 395 2029
spec 2021 1430 2030
spec 2015 0 2031
mp 469 2032 551
mp 1438 2033 1503
= 1949 2008
= 1949 0
= 1950 621
imp 2036 2037
imp 619 2038
= 1964 11
imp 2036 2040
imp 625 2041
all 2042
spec 638 1949 639
spec 2043 461 2044
spec 2039 2008 2045
mp 617 2046 951
* 57 2008
* 57 1434
= 2049 1434
* 57 1
= 2051 1
* 57 1439
= 2053 1439
* 57 2010
= 2055 2010
imp 2054 2056
imp 2052 2057
* 57 1449
= 2059 8
* 57 2016
= 2061 844
imp 2060 2062
imp 2052 2063
all 2064
= 2051 20
* 57 1458
= 2067 8
* 57 2022
= 2069 260
imp 2068 2070
imp 2066 2071
all 2072
all 2073
= 483 8
* 57 516
= 2076 260
imp 2075 2077
imp 2066 2078
all 2079
all 2080
all 2081
= 497 20
* 57 284
= 2084 260
imp 2075 2085
imp 2083 2086
all 2087
all 2088
all 2089
all 2090
spec 293 57 295
spec 2091 1 2092
spec 2082 1434 2093
spec 2074 1 2094
spec 2065 1434 2095
spec 2058 0 2096
spec 52 57 295
mp 2052 2097 2098
= 1949 395
* 57 1482
= 2101 1482
imp 2100 2102
imp 2052 2103
= 1949 8
= 2101 844
imp 2105 2106
imp 2052 2107
all 2108
= 2101 260
imp 2105 2110
imp 2066 2111
all 2112
all 2113
spec 2082 395 2093
spec 2114 1 2115
spec 2109 395 2116
spec 2104 8 2117
mp 2052 2118 2098
spec 62 395 295
mp 2100 2119 2120
mp 2050 2099 2121
= 395 2008
= 395 0
= 1949 61
imp 2124 2125
imp 960 2126
= 1949 65
imp 2124 2128
imp 1187 2129
all 2130
= 470 65
imp 230 2132
imp 1187 2133
all 2134
all 2135
spec 277 57 295
spec 2136 395 2137
spec 2131 57 2138
spec 2127 2008 2139
= 0 57
subst 2141 57 464 973 971
= 555 0
+ 464 1204
+ 477 1206
= 2145 477
imp 1630 2146
imp 699 2147
+ 490 1211
= 2149 844
imp 1636 2150
imp 699 2151
all 2152
+ 504 1217
= 2154 260
imp 1643 2155
imp 1116 2156
all 2157
all 2158
spec 1135 644 1145
spec 2159 1 2160
spec 2153 463 2161
spec 2148 0 2162
mp 699 2163 752
mp 1628 2164 1673
= 555 1183
imp 1261 2166
imp 1181 2167
= 555 11
imp 1261 2169
imp 1187 2170
all 2171
spec 1198 1 1199
spec 2172 464 2173
spec 2168 1204 2174
mp 616 2175 973
mp 1239 2176 1274
subst 2143 2144 464 2165 2177
spec 240 1 295
subst 620 555 464 2178 2179
subst 620 464 57 2142 2180
mp 960 2140 2181
= 395 1434
= 395 954
imp 2124 2184
spec 246 395 957
spec 2185 1434 2186
= 395 243
imp 2124 2188
spec 966 395 967
spec 2189 395 2190
mp 872 2191 887
mp 2183 2187 2192
mp 2123 2182 2193
subst 2036 2048 2008 2122 2194
mp 2035 2047 2195
subst 2007 2009 2005 2034 2196
refl 1995
law 2198
subst 2006 1995 2005 2197 2199
+ 443 463
+ 2201 979
+ 443 472
+ 2203 987
= 2204 2012
imp 1800 2205
imp 469 2206
+ 443 486
+ 2208 995
= 2209 444
imp 1806 2210
imp 469 2211
all 2212
+ 443 500
+ 2214 1005
= 2215 260
imp 1813 2216
imp 496 2217
all 2218
all 2219
+ 443 1125
+ 2221 516
= 2222 260
imp 1127 2223
imp 496 2224
all 2225
all 2226
all 2227
spec 532 463 545
spec 2228 456 2229
spec 2220 395 2230
spec 2213 1430 2231
spec 2207 0 2232
mp 469 2233 551
mp 1798 2234 1843
= 1996 2201
+ 396 472
= 1940 2237
+ 2237 0
= 2003 2239
imp 1616 2240
imp 2238 2241
= 1962 8
+ 1962 1054
= 2244 11
imp 1849 2245
imp 2243 2246
all 2247
= 1982 8
+ 1982 20
= 2250 11
imp 230 2251
imp 2249 2252
all 2253
all 2254
spec 237 1996 295
spec 2255 343 2256
spec 2248 2201 2257
spec 2242 979 2258
= 1940 0
+ 57 1947
+ 57 1939
= 2262 0
+ 464 645
+ 477 653
= 2265 2203
imp 1630 2266
imp 984 2267
+ 490 662
= 2269 444
imp 1636 2270
imp 984 2271
all 2272
+ 504 672
= 2274 260
imp 1643 2275
imp 1001 2276
all 2277
all 2278
+ 1128 1016
= 2280 260
imp 1127 2281
imp 1001 2282
all 2283
all 2284
all 2285
spec 1031 463 1032
spec 2286 644 2287
spec 2279 395 2288
spec 2273 463 2289
spec 2268 0 2290
mp 984 2291 1038
mp 1628 2292 1673
= 1947 645
= 1939 0
= 2262 1183
imp 2295 2296
imp 1181 2297
= 1961 0
+ 57 1961
= 2300 11
imp 2299 2301
imp 1187 2302
all 2303
spec 1198 1947 1199
spec 2304 464 2305
spec 2298 645 2306
mp 616 2307 973
+ 1204 645
+ 644 644
= 2310 644
+ 650 650
= 2312 650
+ 1206 653
= 2314 653
imp 2313 2315
imp 984 2316
+ 659 659
= 2318 8
+ 1211 662
= 2320 444
imp 2319 2321
imp 984 2322
all 2323
+ 669 669
= 2325 8
+ 1217 672
= 2327 260
imp 2326 2328
imp 1001 2329
all 2330
all 2331
+ 1224 1016
= 2333 260
imp 683 2334
imp 1001 2335
all 2336
all 2337
all 2338
spec 1031 644 1032
spec 2339 644 2340
spec 2332 395 2341
spec 2324 644 2342
spec 2317 0 2343
mp 984 2344 1038
+ 700 700
= 2346 700
imp 699 2347
imp 699 2348
= 2346 844
imp 705 2350
imp 699 2351
all 2352
= 2346 260
imp 705 2354
imp 1116 2355
all 2356
all 2357
+ 700 516
= 2359 260
imp 576 2360
imp 1116 2361
all 2362
all 2363
all 2364
spec 1143 1 1144
spec 2365 1 2366
spec 2358 1 2367
spec 2353 1 2368
spec 2349 8 2369
mp 699 2370 752
mp 699 2371 752
mp 2311 2345 2372
= 1946 645
= 1938 0
= 1939 1242
imp 2375 2376
imp 1241 2377
= 1960 0
= 1961 11
imp 2379 2380
imp 1246 2381
all 2382
spec 1255 1946 1256
spec 2383 1204 2384
spec 2378 645 2385
mp 1239 2386 1274
spec 72 0 295
spec 71 395 2388
subst 2375 443 645 919 2389
mp 2374 2387 2390
subst 2295 2309 645 2373 2391
mp 2294 2308 2392
subst 2263 2264 2201 2293 2393
spec 240 1947 295
subst 2260 2261 2201 2394 2395
mp 2236 2259 2396
mp 1845 2397 1871
subst 2004 2202 2005 2235 2398
subst 2004 2005 1995 2200 2399
mp 2001 2002 2400
intro 2401
mp 1959 1999 2402
+ 1949 0
= 2404 1938
imp 2405 95
all 2406
imp 2407 95
= 2404 8
imp 2409 95
all 2410
imp 2411 95
= 1969 393
imp 2413 95
all 2414
imp 2415 95
imp 2412 2416
imp 1298 2417
spec 1320 1949 1338
spec 2418 1946 2419
mp 1293 2420 1349
+ 395 0
= 2422 395
imp 2423 95
all 2424
imp 2425 95
= 2422 8
imp 2427 95
all 2428
imp 2429 95
= 2404 75
imp 2431 95
all 2432
imp 2433 95
imp 2430 2434
imp 303 2435
+ 470 0
= 2437 149
imp 2438 95
all 2439
imp 2440 95
imp 109 2441
imp 313 2442
all 2443
all 2444
spec 158 57 295
spec 2445 0 2446
spec 2444 395 2447
spec 2436 395 2448
mp 1301 2449 295
spec 98 395 295
mp 2426 2450 2451
mp 2408 2421 2452
mp 1955 2403 2453
mp 1945 1948 2454
intro 2455
mp 1934 1937 2456
mp 1931 1933 2457
= 10 1
imp 2459 95
all 2460
imp 2461 95
imp 2462 95
spec 227 0 295
spec 226 1 2464
= 239 1
imp 2466 95
all 2467
imp 2468 95
spec 173 1 295
= 239 9
imp 2471 95
all 2472
imp 2473 95
= 239 160
imp 2475 95
all 2476
imp 2477 95
imp 196 1301
imp 2478 2479
imp 109 1301
imp 303 2481
all 2482
spec 126 57 295
spec 2483 177 2484
spec 2480 1 2485
= 239 177
spec 2472 0 295
= 0 9
= 9 0
spec 240 0 295
subst 2490 239 1531 1683 2491
refl 177
law 2493
subst 2489 177 1531 2492 2494
mp 616 1680 2180
mp 871 2496 917
subst 363 1626 1531 1674 2497
subst 363 1531 177 2495 2498
mp 2487 2488 2499
intro 2500
mp 2474 2486 2501
mp 2462 2502 295
mp 2469 2470 2503
intro 2504
mp 2463 2465 2505
mp 103 2458 2506
intro 2507
mp 306 1927 2508
intro 2509
mp 309 342 2510
mp 299 2511 295
mp 175 295 2512
intro 2513
intro 2514
intro 2515
gen 2516
gen 2517
intro 2518
* 250 8
+ 2520 128
* 249 2521
= 2522 0
* 279 0
+ 2524 281
* 249 250
* 2526 8
* 249 128
+ 2527 2528
= 2529 0
+ 76 281
+ 149 2528
+ 149 0
= 2532 2533
refl 2531
law 2535
subst 2534 281 8 295 2536
+ 70 2528
= 2529 2538
refl 2525
law 2540
subst 2539 279 20 295 2541
subst 2530 2531 260 2537 2542
* 128 250
* 0 2544
* 113 250
+ 2545 2546
= 0 2529
+ 2545 281
* 250 249
* 8 2550
+ 2551 2528
+ 2551 0
= 2552 2553
* 0 249
= 255 2555
spec 72 250 295
spec 2556 113 2557
refl 2549
law 2559
subst 2554 281 2546 2558 2560
+ 0 2528
= 2529 2562
= 2527 0
* 2544 0
* 2550 8
= 2566 0
* 0 250
* 128 2568
* 8 249
* 250 2570
= 2571 0
* 0 128
* 2573 250
* 8 250
* 2575 0
* 8 257
= 2576 2577
spec 92 0 295
spec 91 128 2579
spec 2578 250 2580
* 283 250
* 2520 249
= 2583 2555
= 257 2568
spec 72 128 295
spec 2585 0 2586
refl 2582
law 2588
subst 2584 283 2573 2587 2589
= 0 2583
* 2520 0
* 250 65
= 2592 2593
* 249 8
* 2595 0
* 249 65
= 2596 2597
all 2598
spec 92 128 295
spec 2599 0 2600
spec 2594 250 2601
subst 2591 2582 2569 2602 2589
subst 2572 2582 2574 2590 2603
subst 2572 2574 2545 2581 2604
* 128 257
* 250 2595
= 2607 257
spec 2556 0 2557
refl 2606
law 2610
subst 2608 257 2568 2609 2611
* 2550 0
* 250 255
= 2613 2614
spec 2599 250 2600
spec 2615 0 2616
subst 2567 2606 2569 2612 2617
subst 2567 2569 2545 2605 2618
= 2527 70
spec 2556 128 2557
refl 2524
law 2622
subst 2620 279 2544 2621 2623
subst 2564 2565 2545 2619 2624
subst 2563 2524 2545 2625 2541
subst 2530 2549 2547 2561 2626
subst 2548 2525 2547 2627 2541
+ 2573 113
* 250 2629
+ 2575 128
* 249 2631
= 2632 0
* 250 2573
+ 2634 281
* 249 2575
+ 2636 2528
= 2637 0
= 2637 2562
= 2636 0
* 0 279
* 8 2526
= 2642 65
refl 2641
law 2644
subst 2643 279 2544 2621 2645
* 2568 128
* 2570 0
* 8 255
= 2648 2649
spec 91 250 2579
spec 2650 128 2651
* 257 128
* 2595 250
= 2654 2568
refl 2653
law 2656
subst 2655 257 2568 2609 2657
= 0 2654
v n7
* 2660 8
* 2661 0
* 2660 65
= 2662 2663
all 2664
spec 92 250 295
spec 2665 0 2666
spec 2598 128 2667
subst 2659 2653 2634 2668 2657
subst 2640 2653 2647 2658 2669
subst 2640 2647 2641 2652 2670
subst 2640 2641 2545 2646 2671
refl 2635
law 2673
subst 2639 2634 2545 2672 2674
subst 2638 2549 2547 2561 2675
+ 2575 0
* 249 2677
+ 2636 255
= 2678 2679
* 2660 11
* 2660 0
+ 2661 2682
= 2681 2683
all 2684
spec 80 250 295
spec 2685 2573 2686
spec 2680 113 2687
subst 2633 2635 2547 2676 2688
= 2522 255
+ 0 128
= 2521 2691
refl 284
law 2693
subst 2692 283 2573 2587 2694
refl 285
law 2696
subst 2690 284 2629 2695 2697
subst 2523 2630 2547 2689 2698
subst 2523 2547 2525 2628 2699
subst 2523 2525 260 2543 2700
intro 2701
intro 2702
gen 2703
gen 2704
gen 2705
gen 2706
gen 2707
gen 2708
mp 294 2519 2709
intro 2710
* 128 113
= 2712 0
* 8 20
* 20 113
= 2715 76
refl 2714
law 2717
subst 2716 20 0 295 2718
* 0 113
= 2712 2720
refl 271
law 2722
subst 2721 113 8 295 2723
subst 2713 2714 65 2719 2724
intro 2725
intro 2726
gen 2727
gen 2728
gen 2729
gen 2730
mp 278 2711 2731
intro 2732
+ 2661 250
+ 2595 128
+ 2734 2735
= 2736 0
* 251 0
+ 2738 253
+ 2660 249
* 2740 8
+ 250 128
+ 2741 2742
= 2743 0
+ 76 253
+ 149 2742
= 2746 2533
refl 2745
law 2748
subst 2747 253 8 295 2749
+ 70 2742
= 2743 2751
refl 2739
law 2753
subst 2752 251 20 295 2754
subst 2744 2745 260 2750 2755
+ 113 128
+ 2555 2757
+ 2568 2758
= 0 2743
+ 2568 2555
+ 2761 2757
* 8 2660
+ 2570 2763
+ 2764 0
+ 2763 0
+ 2570 2766
= 2765 2767
* 20 2660
+ 2769 8
+ 2770 0
+ 2769 11
= 2771 2772
all 2773
spec 26 2568 295
spec 2774 2555 2775
spec 2768 2757 2776
+ 2761 253
+ 2764 2742
= 2779 2765
+ 0 250
= 1900 2781
spec 18 128 295
spec 2782 113 2783
refl 2778
law 2785
subst 2780 253 2757 2784 2786
+ 0 2742
= 2743 2788
= 2741 0
+ 250 249
* 2791 0
+ 249 2660
* 2793 8
= 2794 0
+ 257 255
+ 2595 2661
= 2797 0
+ 2568 255
+ 2570 2661
+ 2570 0
= 2800 2801
* 0 2660
= 2682 2803
spec 72 249 295
spec 2804 0 2805
refl 2799
law 2807
subst 2802 255 2555 2806 2808
+ 0 2661
= 2797 2810
refl 2796
law 2812
subst 2811 257 2568 2609 2813
subst 2798 2799 2761 2809 2814
* 2793 0
+ 255 2682
= 2816 2817
+ 2660 8
* 2819 0
+ 2682 65
= 2820 2821
all 2822
spec 86 250 295
spec 2823 249 2824
spec 2818 0 2825
subst 2795 2796 2761 2815 2826
= 2741 70
+ 2660 0
+ 0 2660
= 2829 2830
spec 18 249 295
spec 2831 250 2832
refl 2738
law 2834
subst 2828 251 2791 2833 2835
subst 2790 2792 2761 2827 2836
subst 2789 2738 2761 2837 2754
subst 2744 2778 2762 2787 2838
subst 2744 2762 2759 2777 2839
subst 2760 2739 2759 2840 2754
+ 2555 128
+ 2568 113
+ 2842 2843
+ 2763 250
+ 2570 128
+ 2845 2846
= 2847 0
+ 2568 2757
+ 2555 2849
+ 2763 2801
= 2851 2767
v n8
* 20 2853
+ 2854 11
+ 2854 0
+ 8 2856
= 2855 2857
all 2858
spec 37 2555 295
spec 2859 2568 2860
spec 2852 2757 2861
+ 128 2843
+ 2555 2863
+ 250 2846
+ 2763 2865
= 2866 2766
= 2865 0
+ 2568 253
+ 2570 2742
= 2870 2801
refl 2869
law 2872
subst 2871 253 2757 2784 2873
+ 250 2801
+ 2570 1900
= 2875 2876
+ 249 11
+ 249 0
+ 8 2879
= 2878 2880
all 2881
spec 37 128 295
spec 2882 2568 2883
spec 2877 113 2884
subst 2868 2869 2849 2874 2885
refl 2864
law 2887
subst 2867 2863 2849 2886 2888
+ 2845 0
+ 2763 1900
= 2890 2891
+ 2854 8
+ 2893 0
= 2894 2855
all 2895
spec 26 2555 295
spec 2896 128 2897
spec 2892 2843 2898
subst 2848 2864 2850 2889 2899
subst 2848 2850 2759 2862 2900
+ 2842 258
+ 2845 2735
= 2903 2890
= 2735 2691
refl 258
law 2906
subst 2905 257 2568 2609 2907
refl 2902
law 2909
subst 2904 258 2843 2908 2910
+ 0 2735
= 2736 2912
= 2734 2781
refl 256
law 2915
subst 2914 255 2555 2806 2916
refl 259
law 2918
subst 2913 256 2842 2917 2919
subst 2737 2902 2844 2911 2920
subst 2737 2844 2759 2901 2921
subst 2737 2759 2739 2841 2922
subst 2737 2739 260 2756 2923
intro 2924
intro 2925
gen 2926
gen 2927
gen 2928
gen 2929
gen 2930
gen 2931
gen 2932
mp 270 2733 2933
intro 2934
+ 485 8
= 0 2936
= 2936 0
spec 6 0 295
= 2936 16
spec 55 20 295
refl 243
law 2942
subst 2940 242 1 2941 2943
subst 2938 5 0 2939 2944
subst 2937 243 0 2945 2943
subst 230 0 243 2946 295
intro 2947
gen 2948
gen 2949
gen 2950
mp 248 2935 2951
intro 2952
+ 0 57
spec 18 0 295
spec 17 57 2955
+ 8 57
= 0 2957
= 2957 0
s 2
s 929
= 2961 177
refl 2960
law 2963
subst 2962 2 0 893 2964
addS 0 1
law 2966
subst 2959 2960 177 2965 2967
refl 2954
law 2969
subst 2958 2954 177 2968 2970
subst 2490 2954 239 2956 2971
gen 2972
mp 241 2953 2973
intro 2974
= 253 0
+ 8 20
+ 20 113
= 2978 28
refl 2977
law 2980
subst 2979 20 0 295 2981
+ 0 113
= 253 2983
refl 231
law 2985
subst 2984 113 8 295 2986
subst 2976 2977 11 2982 2987
intro 2988
intro 2989
gen 2990
gen 2991
gen 2992
gen 2993
mp 238 2975 2994
intro 2995
imp 188 95
spec 223 0 295
spec 222 8 2998
mp 2997 2999 295
mp 196 295 3000
intro 3001
dne 3002
intro 3003
gen 3004
gen 3005
mp 228 2996 3006
intro 3007
= 0 8
imp 3009 95
spec 199 0 295
spec 198 8 3011
imp 122 95
imp 3013 382
spec 190 8 295
spec 3014 0 3015
mp 184 3016 295
mp 188 3012 3017
imp 230 122
spec 111 8 295
spec 3019 0 3020
refl 0
law 3022
subst 3009 0 8 295 3023
mp 105 3021 3024
mp 109 295 3025
intro 3026
mp 3010 3018 3027
intro 3028
gen 3029
gen 3030
mp 224 3008 3031
intro 3032
mp 210 295 295
intro 3034
intro 3035
mp 212 295 3036
intro 3037
dne 3038
mp 118 3039 295
intro 3040
intro 3041
gen 3042
gen 3043
gen 3044
mp 217 3033 3045
intro 3046
= 161 20
imp 3048 95
all 3049
imp 3050 95
spec 173 8 295
= 374 20
imp 3053 95
all 3054
imp 3055 95
imp 109 378
imp 3056 3057
s 128
+ 3059 0
= 3060 20
imp 3061 95
all 3062
imp 3063 95
= 3060 8
imp 3065 95
all 3066
imp 3067 95
imp 109 3068
imp 3064 3069
all 3070
spec 126 9 295
spec 3071 0 3072
spec 3058 8 3073
imp 230 95
imp 3075 378
imp 122 3076
spec 199 8 295
spec 3077 0 3078
mp 109 3079 295
mp 192 3080 295
mp 196 3074 3081
mp 188 3082 295
mp 3051 3052 3083
intro 3084
dne 3085
intro 3086
intro 3087
gen 3088
gen 3089
mp 204 3047 3090
intro 3091
spec 182 0 295
mp 176 3093 295
= 3060 113
imp 3095 95
all 3096
imp 3097 95
spec 3096 0 295
+ 3059 8
= 3100 0
= 0 113
= 0 134
refl 136
law 3104
subst 3103 136 20 295 3105
refl 20
law 3107
subst 3102 20 136 3106 3108
= 3100 129
= 0 20
refl 8
law 3112
subst 3111 8 177 295 3113
+ 57 2983
+ 113 177
+ 128 9
= 0 3117
= 3117 0
+ 113 239
+ 128 343
= 3121 0
+ 57 114
+ 128 8
+ 57 3124
= 3125 239
= 129 2691
spec 18 113 295
spec 3127 0 3128
refl 3123
law 3130
subst 3126 114 2983 3129 3131
+ 128 239
+ 57 129
= 3133 3134
+ 250 11
+ 8 1900
= 3136 3137
all 3138
spec 37 113 295
spec 3139 57 3140
spec 3135 0 3141
subst 3122 3123 3115 3132 3142
= 3117 129
refl 3116
law 3145
subst 3144 177 239 2972 3146
subst 3119 3120 3115 3143 3147
subst 3118 3116 3115 3148 3146
+ 1054 0
+ 1407 8
= 3151 0
+ 1407 0
= 3153 3134
+ 57 11
= 348 3155
all 3156
spec 26 57 295
spec 3157 113 3158
spec 3154 0 3159
subst 3152 3123 3115 3132 3160
= 3100 16
= 3059 0
+ 113 57
spec 3127 57 3128
+ 128 57
= 0 3166
= 3166 0
+ 113 1
s 3169
+ 128 1
s 3171
= 3172 177
add0 113
law 3174
refl 3170
law 3176
subst 3173 3169 113 3175 3177
addS 113 1
law 3179
subst 3168 3170 373 3178 3180
refl 3164
law 3182
subst 3167 3164 373 3181 3183
subst 3163 3164 1054 3165 3184
refl 374
law 3186
subst 3162 373 1054 3185 3187
subst 3101 3150 3115 3161 3188
subst 3101 3115 3116 3149 3189
subst 3110 177 8 3114 3190
subst 3101 136 20 3109 3191
mp 3053 3099 3192
intro 3193
mp 3098 295 3194
intro 3195
gen 3196
mp 180 3094 3197
intro 3198
dne 3199
mp 3056 295 3200
intro 3201
= 113 114
subst 3009 0 1 295 3023
= 0 3169
+ 20 1
add0 20
law 3207
refl 3206
law 3209
subst 3205 3206 20 3208 3210
subst 3203 1 0 3204 3211
subst 764 28 8 295 3212
mp 40 295 3213
intro 3214
dne 3215
mp 3056 295 3216
intro 3217
mp 176 3202 3218
intro 3219
dne 3220
mp 3056 295 3221
intro 3222
gen 3223
mp 108 295 3224
intro 3225
dne 3226
intro 3227
intro 3228
gen 3229
gen 3230
mp 200 3092 3231
intro 3232
= 11 160
imp 3234 95
all 3235
imp 3236 95
imp 225 3237
all 3238
imp 190 3239
all 3240
imp 103 95
imp 3242 1931
all 3243
ind 190
spec 103 0 295
mp 103 295 3246
intro 3247
dne 3248
intro 3249
gen 3250
mp 3244 3245 3251
= 28 373
imp 3253 95
all 3254
imp 3255 95
= 11 3059
imp 3257 95
all 3258
imp 3259 95
spec 167 0 295
spec 166 20 3261
= 129 8
imp 3263 95
all 3264
imp 3265 95
imp 3266 95
= 11 128
imp 3268 95
all 3269
imp 3270 95
imp 3267 3271
spec 3272 0 295
= 3060 9
imp 3274 95
all 3275
imp 3276 95
imp 3266 3277
spec 167 20 295
spec 3278 0 3279
mp 122 3280 295
subst 3068 177 8 3114 3281
mp 3056 295 3282
intro 3283
mp 3013 3273 3284
mp 382 3262 3285
subst 3260 177 8 3114 3286
mp 3256 295 3287
intro 3288
gen 3289
mp 180 3094 3290
intro 3291
dne 3292
mp 3237 295 3293
intro 3294
= 11 373
imp 3296 95
all 3297
imp 3298 95
spec 103 9 295
subst 3299 1 0 3204 3300
mp 3237 295 3301
intro 3302
mp 176 3295 3303
intro 3304
dne 3305
intro 3306
gen 3307
intro 3308
gen 3309
mp 3241 3252 3310
mp 191 3233 3311
intro 3312
= 177 1
imp 3314 95
= 9 177
imp 3316 95
all 3317
imp 3318 95
imp 3315 3319
imp 182 3320
all 3321
imp 1266 95
= 1 177
imp 3324 95
all 3325
imp 3326 95
imp 3323 3327
ind 182
mp 1266 295 1272
intro 3330
dne 3331
intro 3332
mp 3328 3329 3333
= 177 177
spec 3317 0 295
mp 3335 3336 2494
intro 3337
intro 3338
intro 3339
gen 3340
mp 3322 3334 3341
mp 183 3313 3342
intro 3343
nz 0
law 3345
+ 8 177
= 3347 929
+ 0 9
= 3349 2
= 9 1
imp 3350 3351
+ 0 160
= 3353 16
= 160 8
imp 3354 3355
all 3356
spec 49 177 295
spec 3357 1 3358
spec 3352 8 3359
+ 20 9
= 3361 0
+ 160 8
= 3363 0
= 0 3206
refl 929
law 3366
subst 3365 929 8 931 3367
subst 3364 8 929 3368 295
+ 57 16
= 0 3363
+ 353 8
= 3372 0
+ 57 21
= 3374 239
= 28 45
spec 18 8 295
spec 3376 0 3377
refl 3155
law 3379
subst 3375 11 16 3378 3380
+ 57 28
= 354 3382
spec 3157 8 3158
spec 3383 0 3384
subst 3373 3155 3370 3381 3385
= 3363 16
= 160 0
spec 3376 57 3377
+ 20 57
= 0 3390
= 3390 0
s 3206
= 3393 177
refl 2961
law 3395
subst 3394 929 8 931 3396
addS 8 1
law 3398
subst 3392 2961 9 3397 3399
refl 2957
law 3401
subst 3391 2957 9 3400 3402
subst 3388 2957 343 3389 3403
refl 10
law 3405
subst 3387 9 343 3404 3406
subst 3364 348 3370 3386 3407
subst 3371 10 3370 3408 3406
+ 8 239
+ 20 343
= 3411 0
+ 20 239
= 3413 3382
+ 113 11
+ 8 114
= 3415 3416
all 3417
spec 37 8 295
spec 3418 57 3419
spec 3414 0 3420
subst 3412 3155 3370 3381 3421
= 3361 28
refl 3347
law 3424
subst 3423 177 239 2972 3425
subst 3362 3410 3370 3422 3426
subst 3362 3370 10 3409 3427
subst 3362 10 929 3369 3428
mp 3348 3360 3429
mp 3314 3346 3430
mp 95 295 3431
intro 3432
gen 3433
mp 171 295 3434
intro 3435
dne 3436
intro 3437
gen 3438
mp 174 3344 3439
intro 3440
= 374 160
imp 3442 95
all 3443
imp 3444 95
spec 3443 0 295
+ 373 8
= 3447 177
= 0 136
refl 28
law 3450
subst 3449 28 8 295 3451
subst 3111 8 28 3452 3113
= 3447 0
+ 57 45
s 28
s 136
= 0 3457
= 3457 0
+ 45 57
+ 8 113
+ 3461 57
= 3462 0
+ 0 353
= 3410 3155
spec 37 0 295
spec 36 57 3466
spec 3465 20 3467
+ 0 3390
+ 8 3164
= 3470 11
= 114 2983
spec 18 20 295
spec 3472 57 3473
refl 3469
law 3475
subst 3471 3390 353 3474 3476
+ 3461 0
= 3478 3416
spec 26 0 295
spec 25 20 3480
spec 3479 57 3481
subst 3463 3469 3464 3477 3482
subst 3463 3464 3455 3468 3483
s 45
= 0 3462
+ 45 1
s 3487
+ 3461 1
s 3489
= 3490 177
add0 45
law 3492
refl 3488
law 3494
subst 3491 3487 45 3493 3495
addS 45 1
law 3497
subst 3463 3488 3485 3496 3498
refl 3460
law 3500
subst 3486 3460 3485 3499 3501
= 3457 177
spec 3472 0 3473
refl 3456
law 3505
subst 3503 28 45 3504 3506
subst 3459 3485 3460 3502 3507
subst 3459 3460 3455 3484 3508
subst 3458 3456 3455 3509 3506
+ 1054 8
= 3511 0
+ 57 136
= 3513 239
refl 3382
law 3515
subst 3514 28 45 3504 3516
= 3150 3123
spec 3157 20 3158
spec 3518 0 3519
subst 3512 3382 3455 3517 3520
= 3447 16
= 373 0
= 0 3164
= 3164 0
= 3170 177
refl 3393
law 3527
subst 3526 3206 20 3208 3528
addS 20 1
law 3530
subst 3525 3393 160 3529 3531
refl 3390
law 3533
subst 3524 3390 160 3532 3534
subst 3523 3390 353 3474 3535
refl 161
law 3537
subst 3522 160 353 3536 3538
subst 3454 354 3455 3521 3539
subst 3454 3455 3456 3510 3540
subst 3448 28 8 3453 3541
mp 162 3446 3542
intro 3543
mp 3445 295 3544
intro 3545
gen 3546
mp 108 295 3547
intro 3548
dne 3549
intro 3550
gen 3551
gen 3552
mp 168 3441 3553
intro 3554
+ 281 0
= 3556 147
imp 3557 95
all 3558
imp 3559 95
+ 2528 0
= 3561 281
imp 3562 95
all 3563
imp 3564 95
* 8 113
+ 3566 283
+ 281 3567
= 3568 147
spec 3563 3567 295
* 20 128
+ 3571 70
+ 2528 3572
= 3573 2720
+ 250 8
= 0 250
+ 249 20
= 0 3577
refl 3575
law 3579
subst 3578 3575 128 295 3580
refl 128
law 3582
subst 3576 128 3575 3581 3583
* 3577 8
+ 3571 3585
+ 2528 3586
* 3577 0
= 3587 3588
= 0 3124
refl 114
law 3591
subst 3590 114 20 295 3592
subst 3102 20 114 3593 3108
= 3587 0
+ 3566 2546
+ 2568 3596
+ 70 3597
* 3575 114
* 3577 3124
= 0 3600
= 3600 0
+ 8 250
* 3603 2983
+ 20 249
+ 8 128
* 3605 3606
= 3607 0
+ 70 3566
+ 2568 2546
+ 3609 3610
+ 2714 3571
* 128 249
+ 2570 3613
+ 3612 3614
= 3615 0
+ 3566 3610
+ 70 3617
+ 3571 3614
+ 2714 3619
+ 2714 0
= 3620 3621
+ 3571 2801
+ 3571 0
+ 2570 3624
= 3623 3625
+ 2546 11
+ 2546 0
+ 8 3628
= 3627 3629
all 3630
spec 37 3566 295
spec 3631 2568 3632
spec 3626 2546 3633
refl 3618
law 3635
subst 3622 3617 3597 3634 3636
+ 3612 0
+ 2714 3624
= 3638 3639
+ 2715 8
+ 3641 0
+ 2715 11
= 3642 3643
all 3644
spec 26 70 295
spec 3645 3566 3646
spec 3640 3610 3647
subst 3616 3618 3598 3637 3648
* 8 2983
* 250 2983
+ 3650 3651
* 20 3606
* 249 3606
+ 3653 3654
= 3655 0
+ 3609 3651
+ 3612 3654
= 3658 3638
= 3654 0
+ 257 281
+ 2595 2528
= 3662 0
+ 2568 281
+ 2570 2528
= 3665 2801
refl 3664
law 3667
subst 3666 281 2546 2558 3668
= 3662 2562
refl 3661
law 3671
subst 3670 257 2568 2609 3672
subst 3663 3664 3610 3669 3673
* 249 11
+ 2595 255
= 3675 3676
spec 2685 0 2686
spec 3677 113 3678
subst 3660 3661 3610 3674 3679
refl 3657
law 3681
subst 3659 3651 3610 3680 3682
+ 0 3654
= 3655 3684
= 3653 0
+ 65 3566
+ 75 3571
+ 0 3571
= 3688 3689
* 0 20
= 76 3691
spec 72 8 295
spec 3692 0 3693
refl 3687
law 3695
subst 3690 65 70 3694 3696
* 113 11
* 113 0
+ 149 3699
= 3698 3700
all 3701
spec 80 8 295
spec 3702 0 3703
spec 78 113 3704
subst 3686 3687 3609 3697 3705
refl 3652
law 3707
subst 3685 3650 3609 3706 3708
subst 3656 3657 3611 3683 3709
* 3605 0
+ 76 255
= 3711 3712
* 136 0
+ 3699 65
= 3714 3715
all 3716
spec 86 8 295
spec 3717 250 3718
spec 3713 2983 3719
subst 3608 3652 3611 3710 3720
subst 3608 3611 3598 3649 3721
* 3603 114
* 3605 3124
= 3724 3711
refl 3723
law 3726
subst 3725 114 2983 3129 3727
* 0 3124
= 3600 3729
+ 0 249
= 2879 3731
spec 18 250 295
spec 3732 8 3733
refl 3599
law 3735
subst 3730 3575 3603 3734 3736
subst 3602 3723 3604 3728 3737
subst 3602 3604 3598 3722 3738
subst 3601 3599 3598 3739 3736
+ 2568 3566
+ 70 3741
+ 2546 3742
+ 2570 3571
+ 2714 3744
+ 3613 3745
= 3746 0
+ 2546 3741
+ 70 3748
+ 3613 3744
+ 2714 3750
= 3751 3621
= 3750 0
+ 2546 3566
+ 2568 3754
+ 3613 3571
+ 2570 3756
= 3757 2801
+ 3613 0
+ 0 3613
= 3759 3760
spec 18 2546 295
spec 3761 3566 3762
refl 3755
law 3764
subst 3758 3754 3596 3763 3765
+ 3613 2801
+ 2570 3759
= 3767 3768
* 250 2660
+ 3770 11
+ 3770 0
+ 8 3772
= 3771 3773
all 3774
spec 37 2546 295
spec 3775 2568 3776
spec 3769 3566 3777
subst 3753 3755 3597 3766 3778
refl 3749
law 3780
subst 3752 3748 3597 3779 3781
+ 3613 3621
+ 2714 3759
= 3783 3784
spec 3775 70 3776
spec 3785 3741 3786
subst 3747 3749 3598 3782 3787
* 3575 0
+ 3566 3789
+ 2546 3790
+ 3613 3586
= 3792 3759
= 3586 0
+ 70 2568
+ 3566 3795
+ 2714 2570
+ 3571 3797
= 3798 0
+ 3566 2568
+ 70 3800
+ 3571 2570
+ 2714 3802
= 3803 3621
= 3624 3689
spec 18 3566 295
spec 3805 2568 3806
refl 3801
law 3808
subst 3804 3800 3741 3807 3809
+ 3571 3621
= 3811 3639
spec 3631 70 3632
spec 3812 2568 3813
subst 3799 3801 3742 3810 3814
= 3586 3624
= 3585 0
* 3603 0
* 3605 8
= 3819 0
+ 65 257
+ 75 2595
= 3822 0
+ 70 257
+ 2714 2595
= 3825 3621
refl 3824
law 3827
subst 3826 257 2568 2609 3828
+ 0 2595
= 3822 3830
refl 3821
law 3832
subst 3831 65 70 3694 3833
subst 3823 3824 3795 3829 3834
spec 3713 0 3719
subst 3820 3821 3795 3835 3836
= 3585 70
refl 3789
law 3839
subst 3838 3575 3603 3734 3840
subst 3817 3818 3795 3837 3841
refl 3790
law 3843
subst 3816 3789 3795 3842 3844
subst 3794 3796 3742 3815 3845
refl 3791
law 3847
subst 3793 3790 3742 3846 3848
+ 0 3586
= 3587 3850
+ 281 3790
refl 3852
law 3853
subst 3851 281 2546 2558 3854
subst 3595 3791 3743 3849 3855
subst 3595 3743 3598 3788 3856
subst 3595 3598 3599 3740 3857
subst 3589 114 20 3594 3858
subst 3574 3575 128 3584 3859
mp 3569 3570 3860
intro 3861
mp 3565 295 3862
intro 3863
gen 3864
mp 117 295 3865
intro 3866
dne 3867
mp 3560 295 3868
intro 3869
gen 3870
mp 132 295 3871
intro 3872
dne 3873
intro 3874
intro 3875
gen 3876
gen 3877
gen 3878
gen 3879
mp 159 3555 3880
intro 3881
+ 250 113
+ 3883 0
= 3884 134
imp 3885 95
all 3886
imp 3887 95
+ 249 128
+ 3889 0
= 3890 3883
imp 3891 95
all 3892
imp 3893 95
+ 3883 11
= 3895 134
spec 3892 11 295
+ 3889 21
= 3898 2983
+ 3577 0
= 3898 3900
= 3898 0
+ 113 250
+ 8 3903
+ 0 3904
+ 3575 114
+ 3577 3124
= 0 3907
= 3907 0
+ 3603 2983
+ 3605 3606
= 3911 0
+ 0 3903
+ 8 3913
spec 3418 0 3419
spec 35 3903 3915
+ 250 2983
+ 8 3917
+ 249 3606
+ 20 3919
= 3920 28
= 3919 0
+ 0 3883
+ 8 3889
= 3924 11
spec 3732 113 3733
refl 3923
law 3927
subst 3925 3883 3903 3926 3928
+ 2660 11
+ 8 2829
= 3930 3931
all 3932
spec 37 250 295
spec 3933 0 3934
spec 2881 113 3935
subst 3922 3923 3913 3929 3936
refl 3918
law 3938
subst 3921 3917 3913 3937 3939
+ 3605 0
+ 20 2879
= 3941 3942
+ 136 0
= 3944 3415
all 3945
spec 26 8 295
spec 3946 250 3947
spec 3943 2983 3948
subst 3912 3918 3914 3940 3949
subst 3912 3914 3905 3916 3950
+ 3603 114
+ 3605 3124
= 3953 3941
refl 3952
law 3955
subst 3954 114 2983 3129 3956
+ 0 3124
= 3907 3958
refl 3906
law 3960
subst 3959 3575 3603 3734 3961
subst 3909 3952 3910 3957 3962
subst 3909 3910 3905 3951 3963
subst 3908 3906 3905 3964 3961
+ 3903 16
+ 128 249
+ 3967 2977
= 3968 0
+ 0 3603
+ 113 3970
+ 8 3605
+ 128 3972
= 3973 0
+ 113 3603
+ 0 3975
+ 128 3605
+ 8 3977
= 3978 11
+ 128 28
+ 20 129
= 3980 3981
spec 3139 8 3140
spec 3982 250 3983
refl 3976
law 3985
subst 3979 3975 3904 3984 3986
+ 128 11
+ 8 129
= 3988 3989
spec 3139 0 3140
spec 3990 3603 3991
subst 3974 3976 3905 3987 3992
+ 250 16
+ 113 3994
+ 249 2977
+ 128 3996
= 3997 129
= 3996 0
+ 0 3575
+ 8 3577
= 4001 11
refl 4000
law 4003
subst 4002 3575 3603 3734 4004
spec 2881 8 3935
subst 3999 4000 3970 4005 4006
refl 3995
law 4008
subst 3998 3994 3970 4007 4009
+ 3967 0
+ 128 2879
= 4011 4012
+ 3575 0
= 4014 3136
all 4015
spec 26 113 295
spec 4016 250 4017
spec 4013 16 4018
subst 3969 3995 3971 4010 4019
subst 3969 3971 3905 3993 4020
+ 3903 11
+ 3967 21
= 4023 4011
refl 4022
law 4025
subst 4024 11 16 3378 4026
+ 0 21
= 3898 4028
refl 3895
law 4030
subst 4029 3883 3903 3926 4031
subst 3902 4022 3966 4027 4032
subst 3902 3966 3905 4021 4033
subst 3902 3905 3906 3965 4034
subst 3901 114 20 3594 4035
subst 3899 3575 128 3584 4036
mp 3896 3897 4037
intro 4038
mp 3894 295 4039
intro 4040
gen 4041
mp 117 295 4042
intro 4043
dne 4044
mp 3888 295 4045
intro 4046
gen 4047
mp 132 295 4048
intro 4049
dne 4050
intro 4051
intro 4052
gen 4053
gen 4054
gen 4055
gen 4056
mp 146 3882 4057
intro 4058
= 3988 20
spec 1902 11 295
+ 250 21
= 4062 0
= 4062 16
= 0 128
= 0 1905
refl 3124
law 4067
subst 4066 3124 113 295 4068
refl 113
law 4070
subst 4065 113 3124 4069 4071
+ 0 3606
+ 3124 0
+ 1905 8
= 0 4075
= 4075 0
+ 3606 0
+ 20 250
+ 4079 8
= 4080 0
+ 8 2691
spec 35 128 3915
+ 20 3575
= 4084 28
spec 2782 0 2783
refl 3989
law 4087
subst 4085 129 2691 4086 4088
+ 4079 0
+ 20 1900
= 4090 4091
spec 3946 128 3947
spec 4092 0 4093
subst 4081 3989 4082 4089 4094
subst 4081 4082 4073 4083 4095
= 4075 16
spec 2782 8 2783
refl 4074
law 4099
subst 4097 3124 3606 4098 4100
subst 4077 4078 4073 4096 4101
subst 4076 4074 4073 4102 4100
+ 128 16
+ 250 2977
= 4105 0
+ 8 1905
= 4107 11
refl 3958
law 4109
subst 4108 3124 3606 4098 4110
spec 2882 0 2883
spec 3138 8 4112
subst 4106 3958 4073 4111 4113
= 4062 1900
refl 3988
law 4116
subst 4115 11 16 3378 4117
subst 4063 4104 4073 4114 4118
subst 4063 4073 4074 4103 4119
subst 4064 3124 113 4072 4120
subst 4063 114 20 3594 4121
mp 4060 4061 4122
intro 4123
mp 1904 295 4124
intro 4125
gen 4126
mp 117 295 4127
intro 4128
dne 4129
mp 333 295 4130
intro 4131
gen 4132
mp 117 295 4133
intro 4134
dne 4135
intro 4136
intro 4137
gen 4138
gen 4139
gen 4140
mp 127 4059 4141
intro 4142
= 929 0
spec 107 1 295
= 3206 0
subst 4146 8 0 295 931
mp 4144 4145 4147
intro 4148
intro 4149
gen 4150
gen 4151
mp 112 4143 4152
intro 4153
spec 101 0 295
mp 6 4155 2939
intro 4156
gen 4157
mp 104 4154 4158
intro 4159
spec 96 1 295
mp 3 4161 893
intro 4162
gen 4163
mp 99 4160 4164
intro 4165
* 75 177
* 8 177
* 20 4168
= 4167 4169
imp 90 4170
all 4171
* 65 1
* 8 51
= 4173 4174
ind 90
* 75 1
= 4177 0
* 8 1
* 20 1
= 4180 76
= 0 4179
mul0 0
law 4183
refl 51
law 4185
subst 4182 51 1 4184 4186
refl 4179
law 4188
subst 4181 1 51 4187 4189
= 0 4180
mul0 8
law 4192
subst 4191 4179 1 4193 4189
subst 1261 4179 4174 4190 4194
mul0 65
law 4196
subst 4178 1 4174 4195 4197
mp 4175 4176 4198
* 271 9
= 4200 0
+ 88 75
* 271 8
+ 4203 271
= 4204 0
+ 89 75
* 113 75
+ 4207 271
= 4208 0
+ 65 8
* 20 4210
+ 75 20
* 113 4212
= 4213 3699
* 20 9
= 0 4215
mulS 8 0
law 4217
refl 4168
law 4219
subst 4216 4168 4210 4218 4220
refl 4211
law 4222
subst 4214 4210 4168 4221 4223
= 0 4213
+ 75 0
* 113 4226
+ 4207 3699
= 4227 4228
* 128 11
* 128 8
+ 4231 283
= 4230 4232
all 4233
spec 80 20 295
spec 4234 65 4235
spec 4229 8 4236
subst 4225 4211 4206 4237 4223
subst 4209 4211 4169 4224 4238
+ 0 271
= 4204 4240
refl 4202
law 4242
subst 4241 88 89 295 4243
subst 4205 4206 4169 4239 4244
mulS 75 0
law 4246
subst 4201 4202 4169 4245 4247
intro 4248
gen 4249
mp 4172 4199 4250
gen 4251
gen 4252
mp 93 4166 4253
intro 4254
* 231 8
= 4256 0
* 0 21
* 8 231
= 4259 0
+ 3691 70
+ 3566 2714
= 4262 0
+ 76 70
+ 149 2714
= 4265 2533
spec 71 8 2388
refl 4264
law 4268
subst 4266 70 65 4267 4269
+ 0 2714
= 4262 4271
spec 71 20 2388
refl 4261
law 4274
subst 4272 3691 76 4273 4275
subst 4263 4264 83 4270 4276
* 8 114
+ 3566 65
= 4278 4279
spec 80 0 295
spec 79 20 4281
spec 4280 8 4282
subst 4260 4261 83 4277 4283
* 231 0
* 0 231
= 4285 4286
spec 72 21 295
spec 4287 0 4288
subst 4257 4258 83 4284 4289
gen 4290
gen 4291
gen 4292
mp 87 4255 4293
intro 4294
* 20 3347
* 20 177
+ 75 4297
= 4296 4298
imp 78 4299
all 4300
* 8 2
+ 65 4179
= 4302 4303
ind 78
* 20 929
= 4306 0
= 75 0
+ 65 1
+ 75 1
= 4310 4226
refl 4309
law 4312
subst 4311 1 4179 4194 4313
= 0 4310
add0 65
law 4316
subst 4315 4309 65 4317 4313
subst 4308 4309 4303 4314 4318
= 4306 76
refl 4302
law 4321
subst 4320 2 0 893 4322
subst 4307 65 4303 4319 4323
mp 4304 4305 4324
* 113 3361
= 4326 0
* 20 12
s 21
* 113 4329
= 4330 0
+ 74 20
* 113 21
+ 4333 113
= 4334 0
+ 77 20
+ 271 149
+ 4337 113
= 4338 0
+ 76 20
+ 75 4340
+ 149 113
+ 271 4342
+ 271 0
= 4343 4344
* 113 9
= 0 4346
mulS 20 0
law 4348
refl 4297
law 4350
subst 4347 4297 4340 4349 4351
refl 4341
law 4353
subst 4345 4340 4297 4352 4354
+ 4337 0
+ 271 2533
= 4356 4357
+ 2712 8
+ 4359 0
+ 2712 11
= 4360 4361
all 4362
spec 26 75 295
spec 4363 76 4364
spec 4358 20 4365
subst 4339 4341 4298 4355 4366
= 4334 2983
refl 4332
law 4369
subst 4368 74 77 295 4370
subst 4335 4336 4298 4367 4371
mulS 20 11
law 4373
subst 4331 4332 4298 4372 4374
= 4326 3699
addS 8 0
law 4377
refl 4296
law 4379
subst 4376 3347 12 4378 4380
subst 4327 4328 4298 4375 4381
intro 4382
gen 4383
mp 4301 4325 4384
gen 4385
gen 4386
mp 81 4295 4387
intro 4388
* 177 8
= 4168 4390
imp 71 4391
all 4392
= 51 54
ind 71
= 4179 0
= 0 462
refl 54
law 4398
subst 4397 54 1 943 4399
subst 4396 1 54 4400 4184
mp 4394 4395 4401
= 4215 0
= 4212 0
+ 70 8
* 9 20
= 0 4406
spec 68 0 295
spec 67 8 4408
refl 4390
law 4410
subst 4407 4390 4405 4409 4411
= 4212 45
refl 4210
law 4414
subst 4413 65 70 295 4415
subst 4404 4405 4390 4412 4416
subst 4403 4210 4390 4417 4218
intro 4418
gen 4419
mp 4393 4402 4420
gen 4421
mp 73 4389 4422
intro 4423
* 9 177
+ 4168 177
= 4425 4426
imp 67 4427
all 4428
* 177 1
+ 51 1
= 4430 4431
ind 67
* 9 1
= 4434 0
+ 4179 1
= 0 4436
add0 51
law 4438
refl 4431
law 4440
subst 4437 4431 51 4439 4441
subst 1261 51 4431 4442 4187
mul0 177
law 4444
subst 4435 1 4431 4443 4445
mp 4432 4433 4446
* 160 9
= 4448 0
+ 64 9
* 160 8
+ 4451 160
= 4452 0
+ 66 9
+ 75 8
+ 4455 160
= 4456 0
+ 66 8
s 4458
+ 4455 20
s 4460
= 4461 0
+ 4210 0
s 4463
+ 4212 8
s 4465
= 4466 0
+ 4210 177
+ 4212 9
= 4469 3349
refl 4468
law 4471
subst 4470 4210 4168 4221 4472
= 0 4469
addS 4210 0
law 4475
subst 4474 4468 4464 4476 4472
subst 4467 4468 4426 4473 4477
= 4461 177
+ 4455 0
+ 4226 8
= 4480 4481
+ 271 8
+ 4483 0
+ 4344 8
= 4484 4485
all 4486
spec 32 65 295
spec 4487 0 4488
spec 4482 8 4489
refl 4459
law 4491
subst 4479 4458 4463 4490 4492
subst 4462 4464 4426 4478 4493
addS 66 8
law 4495
subst 4457 4459 4426 4494 4496
= 4452 3353
refl 4450
law 4499
subst 4498 64 66 295 4500
subst 4453 4454 4426 4497 4501
mulS 9 0
law 4503
subst 4449 4450 4426 4502 4504
intro 4505
gen 4506
mp 4429 4447 4507
gen 4508
mp 69 4424 4509
intro 4510
* 57 177
= 4512 177
imp 62 4513
all 4514
ind 62
mul0 57
law 4517
mp 2052 4516 4518
* 57 9
= 4520 0
= 456 0
s 557
s 460
= 4524 0
s 61
s 455
= 4527 177
refl 4526
law 4529
subst 4528 61 0 295 4530
= 4524 177
add0 61
law 4533
refl 4523
law 4535
subst 4532 557 61 4534 4536
subst 4525 4526 177 4531 4537
addS 61 1
law 4539
subst 4522 4523 177 4538 4540
mulS 57 0
law 4542
subst 4521 560 177 4541 4543
intro 4544
gen 4545
mp 4515 4519 4546
mp 63 4511 4547
intro 4548
* 8 57
= 4550 0
+ 51 0
+ 4179 8
= 4553 0
= 4553 16
refl 4552
law 4556
subst 4555 51 1 4184 4557
subst 4554 5 0 2939 4558
mulS 0 1
law 4560
subst 4551 4552 0 4559 4561
gen 4562
mp 60 4549 4563
intro 4564
* 1 177
= 4566 1
imp 55 4567
all 4568
* 1 1
= 4570 1
ind 55
mul0 1
law 4573
mp 4571 4572 4574
* 1 9
= 4576 0
= 644 0
add0 54
law 4579
subst 4578 54 1 295 4580
mulS 1 0
law 4582
subst 4577 700 1 4581 4583
intro 4584
gen 4585
mp 4569 4575 4586
mp 56 4565 4587
intro 4588
gen 4184
mp 53 4589 4590
intro 4591
= 114 28
= 113 20
imp 4593 4594
= 129 11
imp 4596 1517
all 4597
spec 43 20 295
spec 4598 8 4599
spec 4595 0 4600
= 136 0
= 3461 0
spec 17 8 2955
subst 4603 16 11 4604 295
subst 4602 45 11 4605 3504
mp 39 4601 4606
intro 4607
gen 4608
gen 4609
gen 4610
mp 50 4592 4611
intro 4612
+ 20 177
= 4614 3347
imp 4615 40
imp 41 4616
all 4617
= 929 2
imp 4619 105
ind 41
subst 4146 2 0 893 295
subst 230 929 0 4622 3368
intro 4623
mp 4620 4621 4624
= 3456 12
inj 28 11
law 4627
+ 113 9
= 4629 0
subst 4630 3347 12 4378 295
= 0 4629
addS 20 0
law 4633
refl 4614
law 4635
subst 4632 4614 3456 4634 4636
subst 3459 4614 12 4631 4637
mp 4626 4628 4638
mp 39 295 4639
intro 4640
intro 4641
gen 4642
mp 4618 4625 4643
gen 4644
gen 4645
mp 44 4613 4646
intro 4647
+ 113 21
= 4649 0
+ 231 8
= 4651 0
+ 2977 0
+ 2978 0
+ 20 114
= 4654 4655
spec 3946 20 3947
spec 4656 0 4657
= 4651 16
spec 3472 8 3473
refl 22
law 4661
subst 4659 21 2977 4660 4662
subst 4652 4653 34 4658 4663
= 0 4651
+ 231 0
+ 113 28
= 4666 4667
= 4074 3988
all 4669
spec 26 20 295
spec 4670 8 4671
spec 4668 0 4672
subst 4665 22 23 4673 4662
subst 4650 22 34 4664 4674
gen 4675
gen 4676
gen 4677
mp 38 4648 4678
intro 4679
+ 20 16
+ 136 20
= 0 4682
spec 4670 0 4671
spec 3945 8 4684
refl 29
law 4686
subst 4683 29 4681 4685 4687
= 4649 114
refl 23
law 4690
subst 4689 11 16 3378 4691
subst 4650 4681 29 4688 4692
subst 4652 23 29 4693 4673
gen 4694
gen 4695
gen 4696
mp 33 4680 4697
intro 4698
+ 21 177
+ 20 3347
= 4700 4701
imp 24 4702
all 4703
+ 11 1
+ 8 2
= 4705 4706
ind 24
+ 21 1
= 4709 0
= 21 28
= 0 929
refl 2
law 4713
subst 4712 2 0 893 4714
refl 11
law 4716
subst 4711 0 2 4715 4717
add0 11
law 4719
subst 4710 11 4706 4718 4720
mp 4707 4708 4721
+ 231 9
= 4723 0
s 22
s 4651
= 4726 0
s 23
s 4649
= 4729 0
+ 20 12
+ 113 4329
= 4732 114
= 0 3361
subst 4734 3347 12 4378 3425
refl 4731
law 4736
subst 4733 12 3347 4735 4737
= 0 4732
addS 20 11
law 4740
subst 4739 4731 4728 4741 4737
subst 4730 4731 4701 4738 4742
= 4726 177
refl 4725
law 4745
subst 4744 22 23 295 4746
subst 4727 4728 4701 4743 4747
addS 21 0
law 4749
subst 4724 4725 4701 4748 4750
intro 4751
gen 4752
mp 4704 4722 4753
gen 4754
gen 4755
mp 27 4699 4756
intro 4757
+ 177 8
= 3347 4759
imp 17 4760
all 4761
= 2 5
ind 17
= 0 393
refl 5
law 4766
subst 4765 5 0 2939 4767
subst 4144 0 5 4768 893
mp 4763 4764 4769
= 4329 0
s 16
+ 9 20
= 0 4773
spec 14 0 295
spec 13 8 4775
refl 4759
law 4777
subst 4774 4759 4772 4776 4778
= 4329 177
refl 12
law 4781
subst 4780 11 16 295 4782
subst 4771 4772 4759 4779 4783
subst 3362 12 4759 4784 4378
intro 4785
gen 4786
mp 4762 4770 4787
gen 4788
mp 19 4758 4789
intro 4790
+ 9 177
s 3347
= 4792 4793
imp 13 4794
all 4795
+ 177 1
= 4797 2960
ind 13
+ 9 1
= 4800 0
subst 3316 0 2 4715 2494
add0 177
law 4803
subst 4801 177 2960 4802 4804
mp 4798 4799 4805
+ 160 9
= 4807 0
s 10
s 3363
= 4810 0
s 12
s 4329
= 4813 177
refl 4812
law 4815
subst 4814 12 3347 4735 4816
= 4810 177
refl 4809
law 4819
subst 4818 10 12 295 4820
subst 4811 4812 4793 4817 4821
addS 9 0
law 4823
subst 4808 4809 4793 4822 4824
intro 4825
gen 4826
mp 4796 4806 4827
gen 4828
mp 15 4791 4829
intro 4830
+ 1 177
= 4832 177
imp 6 4833
all 4834
ind 6
mp 699 4836 899
+ 1 9
= 4838 0
s 5
= 446 177
refl 4840
law 4842
subst 4841 5 0 295 4843
addS 1 0
law 4845
subst 4839 4840 177 4844 4846
intro 4847
gen 4848
mp 4835 4837 4849
mp 7 4831 4850
intro 4851
gen 893
mp 4 4852 4853"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (((n1 = 0) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (((n1 = 0) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → False))))) :=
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
