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
s 39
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
+ 82 39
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
s 32
+ 103 3
= 104 77
imp 105 9
all 106
imp 107 9
+ 82 32
= 13 109
imp 110 9
all 111
imp 112 9
imp 113 9
imp 108 114
imp 115 9
imp 116 9
imp 71 117
imp 118 9
imp 119 9
imp 22 120
imp 121 9
imp 122 9
all 123
imp 124 9
imp 125 9
all 126
imp 127 9
* 32 5
* 32 3
= 129 130
imp 128 131
imp 102 132
all 133
all 134
all 135
all 136"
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
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
+ 51 1
= 403 6
imp 404 89
all 405
imp 406 89
all 407
= 252 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 251 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
imp 289 280
all 421
all 422
all 423
all 424
imp 280 89
all 426
imp 427 89
all 428
all 429
all 430
s 350
= 160 432
imp 433 89
all 434
imp 435 89
v n7
* 5 437
s 438
+ 439 1
= 440 356
imp 441 89
all 442
imp 443 89
+ 361 438
= 127 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 280 452
imp 436 453
all 454
all 455
s 211
* 457 5
s 458
= 374 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 472 89
imp 456 473
imp 474 89
imp 475 89
imp 345 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 160 437
imp 485 89
all 486
imp 487 89
v n8
* 5 489
s 490
+ 491 1
= 492 356
imp 493 89
all 494
imp 495 89
+ 361 490
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 496 502
imp 503 89
imp 280 504
imp 488 505
all 506
all 507
* 214 5
s 509
= 374 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 508 524
imp 525 89
imp 526 89
imp 345 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
* 1 112
= 5 536
imp 537 89
imp 535 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 484 543
all 544
all 545
all 546
= 212 510
imp 548 89
all 549
imp 550 89
+ 515 127
= 17 552
imp 553 89
all 554
imp 555 89
imp 556 89
imp 551 557
imp 558 89
imp 559 89
imp 508 560
imp 561 89
imp 562 89
imp 345 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 535 104
imp 571 572
all 573
all 574
all 575
all 576
* 127 1
= 146 578
* 5 329
s 580
+ 581 1
= 582 356
imp 583 89
all 584
imp 585 89
+ 361 580
= 127 587
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
imp 280 594
imp 488 595
all 596
all 597
imp 598 524
imp 599 89
imp 600 89
imp 345 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 598 560
imp 610 89
imp 611 89
imp 345 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
= 160 489
imp 621 89
all 622
imp 623 89
imp 624 595
all 625
all 626
+ 214 1
* 432 5
s 629
= 628 630
imp 631 89
all 632
imp 633 89
* 1 630
+ 635 213
= 17 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 634 641
imp 642 89
imp 643 89
imp 627 644
imp 645 89
imp 646 89
imp 345 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 89
all 653
imp 654 89
= 374 630
imp 656 89
all 657
imp 658 89
+ 635 112
= 17 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 659 665
imp 666 89
imp 667 89
imp 627 668
imp 669 89
imp 670 89
imp 345 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
= 17 1
imp 679 680
imp 655 681
v n9
= 160 683
imp 684 89
all 685
imp 686 89
imp 687 595
all 688
all 689
s 437
* 691 5
s 692
= 212 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 127
= 17 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 706 89
imp 690 707
imp 708 89
imp 709 89
imp 345 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
= 374 693
imp 719 89
all 720
imp 721 89
+ 698 112
= 17 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 722 728
imp 729 89
imp 730 89
imp 690 731
imp 732 89
imp 733 89
imp 345 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 742 104
imp 718 743
all 744
imp 609 104
imp 620 746
all 747
all 748
hyp
spec 576 329 750
spec 749 17 751
spec 745 5 752
spec 682 1 753
mp 620 754 750
mp 609 755 750
refl 148
law 757
subst 579 5 1 756 758
intro 759
intro 760
gen 761
gen 762
gen 763
gen 764
intro 765
= 160 691
imp 767 89
all 768
imp 769 89
imp 770 505
all 771
all 772
s 214
* 774 5
s 775
= 212 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
imp 789 89
imp 773 790
imp 791 89
imp 792 89
imp 345 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
= 374 776
imp 802 89
all 803
imp 804 89
+ 781 112
= 17 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 805 811
imp 812 89
imp 813 89
imp 773 814
imp 815 89
imp 816 89
imp 345 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 104
imp 801 826
all 827
all 828
imp 575 829
all 830
imp 349 453
all 832
all 833
= 212 332
imp 835 89
all 836
imp 837 89
+ 337 127
= 17 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 838 844
imp 845 89
imp 846 89
imp 834 847
imp 848 89
imp 849 89
imp 345 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 834 387
imp 859 89
imp 860 89
imp 345 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 104
imp 858 870
all 871
all 872
ind 575
= 1 5
imp 349 505
all 876
all 877
imp 878 387
imp 879 89
imp 880 89
imp 345 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 399
spec 401 17 750
spec 890 1 891
mp 869 892 750
refl 1
law 894
subst 875 1 51 893 895
spec 890 5 891
mp 858 897 750
subst 680 51 1 896 898
intro 899
intro 900
gen 901
gen 902
mp 873 874 903
* 5 683
s 905
+ 906 1
= 907 356
imp 908 89
all 909
imp 910 89
+ 361 905
= 127 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 280 919
imp 624 920
all 921
all 922
imp 923 668
imp 924 89
imp 925 89
imp 345 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
* 1 127
= 17 935
imp 936 89
imp 934 937
imp 938 89
imp 939 89
all 940
s 489
= 160 942
imp 943 89
all 944
imp 945 89
imp 946 920
all 947
all 948
s 432
* 950 5
s 951
= 374 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 112
= 17 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
imp 965 89
imp 949 966
imp 967 89
imp 968 89
imp 345 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
v n10
* 5 978
s 979
+ 980 1
= 981 356
imp 982 89
all 983
imp 984 89
+ 361 979
= 127 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 280 993
imp 687 994
all 995
all 996
imp 997 731
imp 998 89
imp 999 89
imp 345 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
* 1 213
= 5 1009
imp 1010 89
imp 1008 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 977 1016
imp 436 994
all 1018
all 1019
imp 1020 473
imp 1021 89
imp 1022 89
imp 345 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
v n11
* 5 1032
s 1033
+ 1034 1
= 1035 356
imp 1036 89
all 1037
imp 1038 89
+ 361 1033
= 127 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 280 1047
imp 488 1048
all 1049
all 1050
imp 1051 524
imp 1052 89
imp 1053 89
imp 345 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
* 1 350
= 5 1063
imp 1064 89
imp 1062 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1031 1070
all 1071
spec 546 112 750
spec 1072 17 1073
spec 1017 5 1074
mp 801 1075 750
= 17 1009
imp 1077 89
imp 1008 1078
imp 1079 89
imp 1080 89
all 1081
= 212 952
imp 1083 89
all 1084
imp 1085 89
+ 957 127
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
imp 1094 89
imp 949 1095
imp 1096 89
imp 1097 89
imp 345 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
s 683
= 160 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 994
all 1112
all 1113
s 691
* 1115 5
s 1116
= 374 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 112
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1114 1131
imp 1132 89
imp 1133 89
imp 345 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
= 160 978
imp 1143 89
all 1144
imp 1145 89
imp 1146 1048
all 1147
all 1148
* 942 5
s 1150
= 374 1151
imp 1152 89
all 1153
imp 1154 89
* 1 1151
+ 1156 112
= 17 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1155 1162
imp 1163 89
imp 1164 89
imp 1149 1165
imp 1166 89
imp 1167 89
imp 345 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 1065
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1142 1181
imp 436 1048
all 1183
all 1184
imp 1185 473
imp 1186 89
imp 1187 89
imp 345 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
v n12
* 5 1197
s 1198
+ 1199 1
= 1200 356
imp 1201 89
all 1202
imp 1203 89
+ 361 1198
= 127 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1204 1210
imp 1211 89
imp 280 1212
imp 488 1213
all 1214
all 1215
imp 1216 524
imp 1217 89
imp 1218 89
imp 345 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
* 1 437
= 5 1228
imp 1229 89
imp 1227 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1196 1235
all 1236
spec 546 127 750
spec 1237 112 1238
spec 1182 5 1239
mp 1106 1240 750
= 112 17
= 127 1
* 5 213
* 17 350
= 1245 1
= 1 112
mp 1077 750 750
intro 1248
intro 1249
mp 1079 750 1250
intro 1251
dne 1252
refl 17
law 1254
subst 1247 17 1009 1253 1255
= 1245 1063
imp 997 707
imp 1258 89
imp 1259 89
imp 345 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 628 1151
imp 1269 89
all 1270
imp 1271 89
+ 1156 213
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 1149 1281
imp 1282 89
imp 1283 89
imp 345 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1176 680
imp 1292 1293
= 160 1032
imp 1295 89
all 1296
imp 1297 89
imp 1298 1213
all 1299
all 1300
* 1107 5
s 1302
= 212 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 127
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
imp 1316 89
imp 1301 1317
imp 1318 89
imp 1319 89
imp 345 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 374 1303
imp 1329 89
all 1330
imp 1331 89
+ 1308 112
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1301 1341
imp 1342 89
imp 1343 89
imp 345 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 104
imp 1328 1353
all 1354
spec 1355 5 750
spec 1294 1 1356
= 112 1244
imp 1358 89
imp 1268 1359
mp 1268 750 750
intro 1361
intro 1362
mp 1360 750 1363
intro 1364
dne 1365
mp 1268 1357 1366
mp 1008 750 750
intro 1368
intro 1369
mp 1079 750 1370
intro 1371
dne 1372
mp 1008 1367 1373
refl 1244
law 1375
subst 1257 5 1 1374 1376
subst 1246 1009 17 1256 1377
mp 1358 750 750
intro 1379
intro 1380
mp 1360 750 1381
intro 1382
dne 1383
subst 1243 1244 17 1378 1384
mp 1242 750 1385
intro 1386
gen 1387
mp 1082 1241 1388
intro 1389
dne 1390
mp 37 750 1391
intro 1392
gen 1393
mp 941 1076 1394
intro 1395
dne 1396
intro 1397
intro 1398
gen 1399
gen 1400
intro 1401
gen 1402
mp 831 904 1403
gen 1404
mp 577 766 1405
intro 1406
imp 941 89
= 112 1009
imp 1409 89
imp 1008 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
* 214 17
s 1416
= 7 1417
imp 1418 89
all 1419
imp 1420 89
* 1 1417
+ 1422 5
= 112 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1421 1428
imp 1429 89
imp 1430 89
all 1431
= 213 273
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 271 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
all 1442
spec 430 5 750
spec 1443 1 1444
spec 428 112 1445
= 127 1063
imp 1447 89
imp 1176 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
spec 1451 1 750
= 127 338
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 336 1459
imp 1460 89
= 350 273
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 271 1466
imp 1467 89
= 350 912
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 911 1473
imp 1474 89
imp 1468 1475
imp 624 1476
all 1477
all 1478
= 160 630
imp 1480 89
all 1481
imp 1482 89
+ 635 17
= 127 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1483 1489
imp 1490 89
imp 1491 89
imp 1479 1492
imp 1493 89
imp 1494 89
imp 1461 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
spec 1006 17 750
* 51 17
s 1502
= 330 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 51
= 112 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
* 159 127
s 1517
= 7 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 5
= 213 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
* 354 127
s 1532
= 492 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 490
= 213 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 1531 1546
imp 488 1547
all 1548
all 1549
imp 1550 1431
imp 1551 89
imp 1552 89
imp 1516 1553
imp 1554 89
spec 1498 5 750
mp 1516 750 750
= 374 942
imp 1558 89
all 1559
imp 1560 89
* 234 213
s 1562
= 7 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 5
= 350 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
s 234
* 1577 213
s 1578
= 907 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 905
= 350 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
imp 1576 1592
imp 1561 1593
* 159 350
s 1595
= 7 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 5
= 437 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
* 354 350
s 1610
= 981 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 979
= 437 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
imp 1609 1624
imp 1111 1625
all 1626
spec 1627 5 750
spec 1594 1 1628
+ 437 1
= 1630 691
imp 1631 89
all 1632
imp 1633 89
= 374 489
imp 1635 89
all 1636
imp 1637 89
+ 489 1
= 1639 5
imp 1640 89
all 1641
imp 1642 89
= 374 5
imp 1644 89
all 1645
imp 1646 89
imp 1643 1647
imp 1638 1648
= 212 17
imp 1650 89
all 1651
imp 1652 89
= 212 5
imp 1654 89
all 1655
imp 1656 89
imp 108 1657
imp 1653 1658
all 1659
spec 125 6 750
spec 1660 350 1661
spec 1649 432 1662
mp 488 1663 750
spec 102 350 750
mp 1634 1664 1665
mp 770 1629 1666
mp 1531 1667 750
intro 1668
intro 1669
gen 1670
gen 1671
mp 1550 750 1672
mp 1430 1673 750
intro 1674
mp 1552 1557 1675
intro 1676
mp 1555 1556 1677
intro 1678
mp 1500 1501 1679
intro 1680
mp 1008 750 1681
* 774 17
s 1683
= 353 1684
imp 1685 89
all 1686
imp 1687 89
* 1 1684
+ 1689 351
= 112 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1688 1695
imp 1696 89
= 212 1684
imp 1698 89
all 1699
imp 1700 89
+ 1689 127
= 112 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
* 950 112
s 1710
= 628 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 213
= 127 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
= 7 1711
imp 1725 89
all 1726
imp 1727 89
+ 1716 5
= 127 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 1736 1243
imp 1724 1737
* 1115 127
s 1739
= 160 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 17
= 213 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
= 7 1740
imp 1754 89
all 1755
imp 1756 89
+ 1745 5
= 213 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1757 1763
imp 1764 89
imp 1765 104
imp 1753 1766
all 1767
= 160 1563
imp 1769 89
all 1770
imp 1771 89
+ 1568 17
= 350 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1772 1778
imp 1779 89
imp 1576 104
imp 1780 1781
all 1782
all 1783
= 437 302
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 300 1789
imp 1790 89
= 437 314
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 313 1796
imp 1797 89
imp 1798 104
imp 1791 1799
all 1800
all 1801
all 1802
spec 327 17 750
spec 1803 5 1804
spec 1784 211 1805
spec 1768 112 1806
spec 1738 1009 1807
mp 1709 1808 750
= 628 214
imp 1810 89
all 1811
imp 1812 89
+ 432 1
= 1814 432
imp 1815 89
all 1816
imp 1817 89
* 432 112
s 1819
= 7 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 5
= 127 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
= 440 1711
imp 1834 89
all 1835
imp 1836 89
+ 1716 438
= 127 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1833 1845
imp 1818 1846
imp 770 1547
all 1848
spec 1849 127 750
spec 1847 1 1850
spec 92 211 750
mp 1813 1851 1852
mp 1430 1853 750
mp 1697 1809 1854
mp 1409 1682 1855
intro 1856
mp 1412 1454 1857
intro 1858
mp 1453 750 1859
intro 1860
gen 1861
mp 1432 1446 1862
intro 1863
dne 1864
intro 1865
mp 472 750 750
intro 1867
intro 1868
mp 474 750 1869
intro 1870
dne 1871
mp 472 1866 1872
intro 1873
mp 456 750 750
intro 1875
intro 1876
mp 474 750 1877
intro 1878
dne 1879
mp 456 1874 1880
intro 1881
mp 475 750 750
intro 1883
intro 1884
mp 477 750 1885
intro 1886
dne 1887
mp 475 1882 1888
intro 1889
mp 345 750 750
intro 1891
intro 1892
mp 477 750 1893
intro 1894
dne 1895
mp 345 1890 1896
intro 1897
mp 478 1898 750
mp 1415 750 1899
intro 1900
gen 1901
mp 480 750 1902
intro 1903
dne 1904
mp 1408 750 1905
intro 1906
gen 1907
mp 483 750 1908
intro 1909
dne 1910
intro 1911
gen 1912
gen 1913
gen 1914
mp 547 1407 1915
intro 1916
imp 289 89
all 1918
* 296 1
+ 1920 5
= 1921 17
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 313 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
* 176 5
spec 419 1932 750
spec 1931 17 1933
imp 321 89
all 1935
imp 1936 89
spec 1935 1 750
= 1921 213
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 313 1943
imp 1944 89
imp 1945 321
* 159 213
s 1947
= 7 1948
imp 1949 89
all 1950
imp 1951 89
* 1948 1
+ 1953 5
= 1954 350
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
* 1 1948
+ 1962 5
= 350 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1952 1968
imp 1969 89
imp 1961 1970
all 1971
= 282 437
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 271 1977
imp 1978 89
= 437 273
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 271 1984
imp 1985 89
imp 1979 1986
all 1987
all 1988
spec 424 112 750
spec 1989 17 1990
spec 1972 5 1991
spec 1946 1 1992
mp 289 1993 750
mp 280 1938 1994
intro 1995
mp 1937 750 1996
intro 1997
gen 1998
mp 1919 1934 1999
intro 2000
dne 2001
gen 2002
gen 2003
gen 2004
mp 431 1917 2005
intro 2006
mp 271 750 750
intro 2008
intro 2009
mp 288 750 2010
intro 2011
dne 2012
mp 271 750 2013
mp 286 750 750
intro 2015
intro 2016
mp 288 750 2017
intro 2018
dne 2019
spec 304 1 750
= 213 1
* 296 5
+ 2023 17
= 2024 42
= 1920 301
spec 66 267 750
spec 2026 1 2027
refl 282
law 2029
subst 2025 281 272 2028 2030
= 1 2024
subst 2032 282 127 750 2030
subst 2022 282 273 2031 2033
mp 274 2021 2034
intro 2035
mp 306 750 2036
intro 2037
gen 2038
mp 285 2020 2039
intro 2040
dne 2041
mp 277 2014 2042
intro 2043
intro 2044
gen 2045
gen 2046
gen 2047
gen 2048
mp 425 2007 2049
intro 2050
= 252 159
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 251 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 418 2061
all 2062
= 7 159
imp 2064 89
all 2065
imp 2066 89
* 159 1
+ 2068 5
= 2069 0
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
ind 418
+ 58 0
= 2081 0
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 407 2086
imp 2087 89
spec 2077 0 750
spec 407 1 750
mp 407 750 2090
* 176 0
+ 2092 0
= 2093 0
spec 2083 0 750
* 6 0
+ 2096 0
= 2097 1
mul0 176
law 2099
add0 2092
law 2101
subst 2098 2092 0 2100 2102
mp 2094 2095 2103
intro 2104
mp 2085 2091 2105
intro 2106
mp 2088 2089 2107
intro 2108
mp 2079 2080 2109
= 7 211
imp 2111 89
all 2112
imp 2113 89
+ 222 5
= 2115 234
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
mp 412 750 750
intro 2126
intro 2127
mp 414 750 2128
intro 2129
dne 2130
= 7 214
imp 2132 89
all 2133
imp 2134 89
* 214 1
+ 2136 5
= 2137 211
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
= 6 234
imp 2148 89
+ 354 1
= 2150 211
imp 2151 89
all 2152
imp 2153 89
+ 222 159
= 2155 234
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
spec 2145 6 750
= 160 211
imp 2164 89
all 2165
imp 2166 89
= 159 1
imp 2168 89
+ 1577 1
= 2170 5
imp 2171 89
all 2172
imp 2173 89
imp 2169 2174
imp 1647 2175
spec 198 6 750
spec 2176 234 2177
mp 2167 2178 750
mp 2149 2179 750
mp 2154 750 2180
+ 239 6
= 2182 159
spec 2157 1 750
+ 219 159
= 2185 1
s 252
+ 219 17
s 2188
= 2189 176
refl 2187
law 2191
subst 2190 252 17 750 2192
addS 239 5
law 2194
subst 2186 2187 159 2193 2195
mp 2183 2184 2196
intro 2197
mp 2159 2181 2198
intro 2199
mp 2162 2163 2200
intro 2201
mp 2147 750 2202
intro 2203
= 403 211
imp 2205 89
all 2206
imp 2207 89
+ 222 0
= 2209 234
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
spec 2145 0 750
spec 407 112 750
mp 2208 750 2218
* 234 176
+ 2220 0
= 2221 159
spec 2211 176 750
* 211 6
+ 2224 0
= 2225 1
+ 239 234
+ 219 211
= 2228 1
+ 64 1
+ 64 159
= 2230 2231
= 1 211
= 1 159
refl 6
law 2235
subst 2234 6 234 750 2236
refl 234
law 2238
subst 2233 234 6 2237 2239
+ 58 6
refl 2241
law 2242
subst 2232 6 234 2240 2243
subst 2229 2182 159 2196 2244
mulS 234 1
law 2246
add0 2220
law 2248
subst 2226 2220 2227 2247 2249
subst 2226 2227 159 2245 2250
mp 2222 2223 2251
intro 2252
mp 2213 2219 2253
intro 2254
mp 2216 2217 2255
intro 2256
mp 2147 750 2257
intro 2258
mp 2149 2204 2259
intro 2260
dne 2261
mp 2147 750 2262
intro 2263
gen 2264
mp 411 2131 2265
intro 2266
dne 2267
intro 2268
mp 251 750 750
intro 2270
intro 2271
mp 414 750 2272
intro 2273
dne 2274
mp 251 2269 2275
mp 2125 750 2276
intro 2277
gen 2278
mp 417 750 2279
intro 2280
dne 2281
intro 2282
gen 2283
mp 2063 2110 2284
gen 2285
mp 420 2051 2286
intro 2287
imp 97 407
spec 166 0 750
spec 2289 1 2290
spec 97 1 750
mp 97 2291 2292
gen 2293
mp 408 2288 2294
intro 2295
= 5 51
= 17 51
= 212 1503
imp 2299 89
all 2300
imp 2301 89
+ 1508 127
= 112 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
= 7 1503
imp 2311 89
all 2312
imp 2313 89
+ 1508 5
= 112 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2314 2320
imp 2321 89
= 112 1
imp 2322 2323
imp 2310 2324
* 51 112
s 2326
= 160 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 17
= 127 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
= 7 2327
imp 2341 89
all 2342
imp 2343 89
+ 2332 5
= 127 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 104
imp 2340 2353
all 2354
= 350 302
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 300 2360
imp 2361 89
= 350 314
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 313 2367
imp 2368 89
imp 2369 104
imp 2362 2370
all 2371
all 2372
all 2373
spec 327 5 750
spec 2374 1 2375
spec 325 0 2376
spec 2355 17 2377
spec 2325 51 2378
mp 386 2379 750
mp 345 2380 750
intro 2381
mp 386 750 750
intro 2383
intro 2384
mp 388 750 2385
intro 2386
dne 2387
mp 386 2382 2388
intro 2389
mp 373 750 750
intro 2391
intro 2392
mp 388 750 2393
intro 2394
dne 2395
mp 373 2390 2396
intro 2397
mp 389 750 750
intro 2399
intro 2400
mp 391 750 2401
intro 2402
dne 2403
mp 389 2398 2404
intro 2405
mp 391 750 1893
intro 2407
dne 2408
mp 345 2406 2409
intro 2410
mp 392 2411 750
mp 2298 750 2412
intro 2413
gen 2414
mp 394 750 2415
intro 2416
dne 2417
mp 2297 750 2418
intro 2419
gen 2420
mp 397 750 2421
intro 2422
dne 2423
intro 2424
gen 2425
gen 2426
mp 402 2296 2427
intro 2428
+ 1920 17
= 2430 213
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 300 2435
imp 2436 89
* 211 213
s 2438
= 374 2439
imp 2440 89
all 2441
imp 2442 89
* 2439 1
+ 2444 112
= 2445 350
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
= 7 2439
imp 2453 89
all 2454
imp 2455 89
+ 2444 5
= 2457 350
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 2464 680
imp 2452 2465
* 214 350
s 2467
= 160 2468
imp 2469 89
all 2470
imp 2471 89
* 2468 1
+ 2473 17
= 2474 437
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
= 7 2468
imp 2482 89
all 2483
imp 2484 89
+ 2473 5
= 2486 437
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 104
imp 2481 2494
all 2495
= 240 489
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 238 2501
imp 2502 89
= 252 489
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 251 2508
imp 2509 89
imp 2510 104
imp 2503 2511
all 2512
all 2513
spec 264 127 750
spec 2514 266 2515
spec 2496 5 2516
spec 2466 1 2517
* 1 2439
+ 2519 5
= 350 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2456 2525
imp 2526 89
imp 2527 2464
* 1596 1
+ 2529 5
= 2530 437
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 1600 2535
imp 2536 89
imp 1609 2537
all 2538
= 489 273
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 271 2544
imp 2545 89
= 282 489
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 271 2551
imp 2552 89
imp 2546 2553
all 2554
all 2555
spec 293 127 750
spec 2556 112 2557
spec 2539 17 2558
spec 2528 5 2559
mp 309 2560 750
mp 2437 2518 2561
spec 2528 1 2559
mp 321 2563 750
mp 1945 2562 2564
intro 2565
intro 2566
gen 2567
gen 2568
gen 2569
gen 2570
gen 2571
mp 328 2429 2572
intro 2573
mp 279 750 2010
intro 2575
dne 2576
mp 271 750 2577
mp 277 750 750
intro 2579
intro 2580
mp 279 750 2581
intro 2582
dne 2583
spec 2432 1 750
= 2024 1
= 1 213
refl 127
law 2588
subst 2587 127 273 750 2589
subst 2586 273 127 2590 2031
mp 283 2585 2591
intro 2592
mp 2434 750 2593
intro 2594
gen 2595
mp 276 2584 2596
intro 2597
dne 2598
mp 286 2578 2599
intro 2600
intro 2601
gen 2602
gen 2603
gen 2604
gen 2605
mp 294 2574 2606
intro 2607
imp 224 89
all 2609
= 220 2188
+ 1 127
+ 1 112
= 2612 2613
= 127 112
imp 2614 2615
+ 1 213
= 2617 13
= 213 5
imp 2618 2619
all 2620
spec 46 112 750
spec 2621 17 2622
spec 2616 219 2623
+ 1416 127
= 2625 1
= 350 1
+ 2136 112
+ 1416 112
= 2628 2629
= 1 17
= 8 112
imp 2632 89
all 2633
imp 2634 89
imp 2635 680
imp 121 2636
spec 202 5 750
spec 2637 1 2638
= 374 214
imp 2640 89
all 2641
imp 2642 89
= 212 432
imp 2644 89
all 2645
imp 2646 89
+ 509 112
= 2648 350
+ 2136 127
= 2650 350
imp 2651 187
imp 2649 2652
imp 2647 2653
= 628 691
imp 2655 89
all 2656
imp 2657 89
+ 629 127
= 2659 437
* 432 1
+ 2661 213
= 2662 437
imp 2663 187
imp 2660 2664
imp 2658 2665
all 2666
= 1814 942
imp 2668 89
all 2669
imp 2670 89
+ 692 213
= 2672 489
* 691 1
+ 2674 17
= 2675 489
imp 2676 187
imp 2673 2677
imp 2671 2678
all 2679
all 2680
= 212 1107
imp 2682 89
all 2683
imp 2684 89
+ 1150 112
= 2686 683
* 942 1
+ 2688 17
= 2689 683
imp 2690 187
imp 2687 2691
imp 2685 2692
all 2693
all 2694
all 2695
= 220 978
= 223 978
imp 2698 187
imp 2697 2699
imp 218 2700
all 2701
all 2702
all 2703
all 2704
spec 232 213 750
spec 2705 127 2706
spec 2696 17 2707
spec 2681 112 2708
spec 2667 1 2709
spec 2654 5 2710
mp 2643 2711 750
mp 224 2712 750
mp 221 2713 750
mp 108 2639 2714
= 628 432
imp 2716 89
all 2717
imp 2718 89
= 2625 350
= 2628 350
imp 2721 2635
imp 2720 2722
imp 2719 2723
= 1814 691
imp 2725 89
all 2726
imp 2727 89
+ 629 213
= 2729 437
+ 2661 127
= 2731 437
imp 2732 187
imp 2730 2733
imp 2728 2734
all 2735
+ 691 1
= 2737 942
imp 2738 89
all 2739
imp 2740 89
+ 692 350
= 2742 489
imp 2743 2677
imp 2741 2744
all 2745
all 2746
spec 2696 112 2707
spec 2747 17 2748
spec 2736 5 2749
spec 2724 1 2750
mp 218 2751 750
mp 221 2752 750
mp 224 2753 750
mp 187 2715 2754
refl 5
law 2756
subst 2631 5 1 2755 2757
subst 875 1 5 2758 895
refl 2188
law 2760
subst 2630 5 1 2759 2761
= 1 2648
refl 223
law 2764
subst 2763 223 213 750 2765
subst 2627 223 2188 2762 2766
subst 2626 213 2188 2767 750
mp 2611 2624 2768
mp 1242 750 2769
intro 2770
gen 2771
mp 2610 750 2772
intro 2773
dne 2774
mp 37 750 2775
intro 2776
gen 2777
mp 243 750 2778
intro 2779
dne 2780
intro 2781
mp 256 750 750
intro 2783
intro 2784
mp 258 750 2785
intro 2786
dne 2787
mp 256 2782 2788
intro 2789
mp 258 750 2272
intro 2791
dne 2792
mp 251 2790 2793
intro 2794
mp 259 2795 750
intro 2796
mp 244 750 750
intro 2798
intro 2799
mp 246 750 2800
intro 2801
dne 2802
mp 244 2797 2803
intro 2804
mp 238 750 750
intro 2806
intro 2807
mp 246 750 2808
intro 2809
dne 2810
mp 238 2805 2811
intro 2812
mp 247 2813 750
intro 2814
intro 2815
gen 2816
gen 2817
gen 2818
gen 2819
mp 265 2608 2820
intro 2821
s 2625
+ 2823 1
= 2824 2625
imp 2825 89
all 2826
imp 2827 89
spec 172 220 750
+ 2648 1
= 2830 2625
imp 2831 89
all 2832
imp 2833 89
= 2824 2648
imp 2835 89
all 2836
imp 2837 89
+ 1819 213
s 2839
+ 2840 1
* 432 17
+ 2842 127
= 2841 2843
imp 2844 89
all 2845
imp 2846 89
+ 2843 1
= 2848 5
imp 2849 89
all 2850
imp 2851 89
= 2841 5
imp 2853 89
all 2854
imp 2855 89
imp 2852 2856
imp 2847 2857
* 691 127
+ 2859 350
s 2860
+ 2861 1
= 2862 17
imp 2863 89
all 2864
imp 2865 89
= 2862 5
imp 2867 89
all 2868
imp 2869 89
imp 108 2870
imp 2866 2871
all 2872
s 220
spec 125 2874 750
spec 2873 223 2875
spec 2858 220 2876
+ 1416 214
+ 2878 1
= 2879 2648
imp 2880 89
all 2881
imp 2882 89
= 2824 2878
imp 2884 89
all 2885
imp 2886 89
+ 1819 432
= 2841 2888
imp 2889 89
all 2890
imp 2891 89
+ 2888 1
= 2893 5
imp 2894 89
all 2895
imp 2896 89
imp 2897 2856
imp 2892 2898
spec 2873 2228 2875
spec 2899 223 2900
+ 1416 211
+ 2902 1
= 2903 2878
imp 2904 89
all 2905
imp 2906 89
= 2824 2902
imp 2908 89
all 2909
imp 2910 89
+ 1819 214
= 2841 2912
imp 2913 89
all 2914
imp 2915 89
+ 2912 1
= 2917 5
imp 2918 89
all 2919
imp 2920 89
imp 2921 2856
imp 2916 2922
+ 219 234
spec 2873 2924 2875
spec 2923 2228 2925
= 2874 2924
= 2823 1
imp 2928 2856
spec 110 2874 750
spec 2929 2924 2930
= 1 2902
addS 219 112
law 2933
refl 2924
law 2935
subst 2932 2924 2874 2934 2936
mp 2927 2931 2937
mp 2911 2926 2938
+ 1416 1
= 2940 1416
imp 2941 89
all 2942
imp 2943 89
+ 1819 1
= 2945 1819
imp 2946 89
all 2947
imp 2948 89
= 628 5
imp 2950 89
all 2951
imp 2952 89
+ 1819 5
= 2917 2954
imp 2955 89
all 2956
imp 2957 89
imp 2953 2958
imp 2949 2959
+ 2859 1
= 2961 2859
imp 2962 89
all 2963
imp 2964 89
+ 2859 17
+ 2966 1
+ 2859 5
= 2967 2968
imp 2969 89
all 2970
imp 2971 89
imp 108 2972
imp 2965 2973
all 2974
* 942 213
+ 2976 1
= 2977 112
imp 2978 89
all 2979
imp 2980 89
+ 2976 17
+ 2982 1
= 2983 135
imp 2984 89
all 2985
imp 2986 89
imp 108 2987
imp 2981 2988
all 2989
all 2990
spec 144 219 750
spec 2991 219 2992
spec 2975 234 2993
spec 2960 211 2994
spec 92 219 750
mp 2944 2995 2996
mp 218 2997 750
mp 2907 2939 2998
mp 2887 2901 2999
+ 509 1
= 3001 2648
imp 3002 89
all 3003
imp 3004 89
= 2879 509
imp 3006 89
all 3007
imp 3008 89
= 2893 2842
imp 3010 89
all 3011
imp 3012 89
+ 2842 1
= 3014 5
imp 3015 89
all 3016
imp 3017 89
imp 3018 2897
imp 3013 3019
+ 2859 691
+ 3021 1
= 3022 17
imp 3023 89
all 3024
imp 3025 89
= 3022 5
imp 3027 89
all 3028
imp 3029 89
imp 108 3030
imp 3026 3031
all 3032
spec 125 2228 750
spec 3033 222 3034
spec 3020 223 3035
* 214 159
+ 3037 1
= 3038 509
imp 3039 89
all 3040
imp 3041 89
= 2879 3037
imp 3043 89
all 3044
imp 3045 89
* 432 234
= 2893 3047
imp 3048 89
all 3049
imp 3050 89
+ 3047 1
= 3052 5
imp 3053 89
all 3054
imp 3055 89
imp 3056 2897
imp 3051 3057
spec 3033 2224 3034
spec 3058 222 3059
= 2228 2224
= 2878 1
imp 3062 2897
spec 110 2228 750
spec 3063 2224 3064
= 1 3037
mulS 211 5
law 3067
refl 2224
law 3069
subst 3066 2224 2228 3068 3070
mp 3061 3065 3071
mp 3046 3060 3072
= 3052 629
imp 3074 89
all 3075
imp 3076 89
imp 1647 3077
imp 1818 3078
= 2737 691
imp 3080 89
all 3081
imp 3082 89
* 691 17
+ 3084 1
= 3085 692
imp 3086 89
all 3087
imp 3088 89
imp 108 3089
imp 3083 3090
all 3091
+ 942 1
= 3093 112
imp 3094 89
all 3095
imp 3096 89
* 942 17
+ 3098 1
= 3099 148
imp 3100 89
all 3101
imp 3102 89
imp 108 3103
imp 3097 3104
all 3105
all 3106
spec 157 211 750
spec 3107 211 3108
spec 3092 6 3109
spec 3079 1 3110
mp 1813 3111 1852
mp 195 3112 750
mp 3042 3073 3113
mp 3009 3036 3114
= 223 223
spec 3003 17 750
mp 3116 3117 2765
intro 3118
mp 3005 3115 3119
mp 2883 3000 3120
mp 2838 2877 3121
= 223 220
= 2648 1
imp 3124 2852
spec 110 223 750
spec 3125 220 3126
= 1 2625
refl 220
law 3129
subst 3128 220 213 750 3130
subst 3124 213 220 3131 750
mp 3123 3127 3132
mp 2834 3122 3133
mp 2828 2829 3134
intro 3135
imp 187 89
spec 209 1 750
spec 208 5 3138
mp 3137 3139 750
mp 195 3136 3140
intro 3141
dne 3142
intro 3143
intro 3144
intro 3145
gen 3146
gen 3147
gen 3148
gen 3149
gen 3150
gen 3151
mp 233 2822 3152
intro 3153
imp 875 89
spec 198 1 750
spec 197 5 3156
imp 121 89
imp 3158 2635
spec 189 5 750
spec 3159 1 3160
mp 183 3161 750
mp 187 3157 3162
imp 680 121
spec 110 5 750
spec 3164 1 3165
subst 875 1 5 750 895
mp 104 3166 3167
mp 108 750 3168
intro 3169
mp 3155 3163 3170
intro 3171
gen 3172
gen 3173
mp 210 3154 3174
intro 3175
= 160 17
imp 3177 89
all 3178
imp 3179 89
spec 172 5 750
= 374 17
imp 3182 89
all 3183
imp 3184 89
imp 108 1647
imp 3185 3186
spec 1660 1 1661
spec 3187 5 3188
imp 680 89
imp 3190 1647
imp 121 3191
spec 198 5 750
spec 3192 1 3193
mp 108 3194 750
mp 191 3195 750
mp 195 3189 3196
mp 187 3197 750
mp 3180 3181 3198
intro 3199
dne 3200
intro 3201
intro 3202
gen 3203
gen 3204
mp 203 3176 3205
intro 3206
spec 181 1 750
mp 175 3208 750
= 212 112
imp 3210 89
all 3211
imp 3212 89
spec 3211 1 750
+ 211 5
= 3215 1
= 1 133
refl 135
law 3218
subst 3217 135 17 750 3219
subst 1247 17 135 3220 1255
= 3215 128
subst 2631 5 176 750 2757
+ 51 2613
+ 112 176
+ 127 6
= 1 3226
= 3226 1
+ 112 403
+ 51 5
+ 127 3230
= 3231 1
+ 51 113
+ 127 5
+ 51 3234
= 3235 403
= 128 2612
spec 15 112 750
spec 3237 1 3238
refl 3233
law 3240
subst 3236 113 2613 3239 3241
+ 127 403
+ 51 128
= 3243 3244
+ 213 8
+ 213 1
+ 5 3247
= 3246 3248
all 3249
spec 34 112 750
spec 3250 51 3251
spec 3245 1 3252
subst 3232 3233 3224 3242 3253
= 3226 128
= 6 1
+ 1 51
spec 15 1 750
spec 14 51 3258
+ 5 51
= 1 3260
= 3260 1
+ 1 0
s 3263
+ 5 0
s 3265
= 3266 176
add0 1
law 3268
refl 3264
law 3270
subst 3267 3263 1 3269 3271
addS 1 0
law 3273
subst 3262 3264 176 3272 3274
refl 3257
law 3276
subst 3261 3257 176 3275 3277
subst 3256 3257 403 3259 3278
refl 3225
law 3280
subst 3255 176 403 3279 3281
subst 3228 3229 3224 3254 3282
subst 3227 3225 3224 3283 3281
+ 51 112
+ 3285 1
+ 51 127
+ 3287 5
= 3288 1
+ 3287 1
= 3290 3244
+ 3230 1
+ 51 8
= 3292 3293
all 3294
spec 23 51 750
spec 3295 112 3296
spec 3291 1 3297
subst 3289 3233 3224 3242 3298
= 3215 13
= 211 1
+ 112 51
spec 3237 51 3238
+ 127 51
= 1 3304
= 3304 1
+ 112 0
s 3307
+ 127 0
s 3309
= 3310 176
add0 112
law 3312
refl 3308
law 3314
subst 3311 3307 112 3313 3315
addS 112 0
law 3317
subst 3306 3308 234 3316 3318
refl 3302
law 3320
subst 3305 3302 234 3319 3321
subst 3301 3302 3285 3303 3322
refl 374
law 3324
subst 3300 234 3285 3323 3325
subst 3216 3286 3224 3299 3326
subst 3216 3224 3225 3284 3327
subst 3222 176 5 3223 3328
subst 3216 135 17 3221 3329
mp 3182 3214 3330
intro 3331
mp 3213 750 3332
intro 3333
gen 3334
mp 179 3209 3335
intro 3336
dne 3337
mp 3185 750 3338
intro 3339
= 112 113
subst 875 1 0 750 895
= 1 3307
+ 17 0
add0 17
law 3345
refl 3344
law 3347
subst 3343 3344 17 3346 3348
subst 3341 0 1 3342 3349
subst 2323 25 5 750 3350
mp 37 750 3351
intro 3352
dne 3353
mp 3185 750 3354
intro 3355
mp 175 3340 3356
intro 3357
dne 3358
mp 3185 750 3359
intro 3360
gen 3361
mp 107 750 3362
intro 3363
dne 3364
intro 3365
intro 3366
gen 3367
gen 3368
mp 199 3207 3369
intro 3370
imp 195 89
= 8 159
imp 3373 89
all 3374
imp 3375 89
imp 3372 3376
all 3377
imp 189 3378
all 3379
imp 97 89
= 8 0
imp 3382 89
all 3383
imp 3384 89
imp 3381 3385
all 3386
ind 189
mp 97 750 2292
intro 3389
dne 3390
intro 3391
gen 3392
mp 3387 3388 3393
= 25 234
imp 3395 89
all 3396
imp 3397 89
= 8 211
imp 3399 89
all 3400
imp 3401 89
spec 166 1 750
spec 165 17 3403
= 128 5
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
= 8 127
imp 3410 89
all 3411
imp 3412 89
imp 3409 3413
spec 3414 1 750
= 212 6
imp 3416 89
all 3417
imp 3418 89
imp 3408 3419
spec 166 17 750
spec 3420 1 3421
mp 121 3422 750
subst 1657 176 5 3223 3423
mp 3185 750 3424
intro 3425
mp 3158 3415 3426
mp 2635 3404 3427
subst 3402 176 5 3223 3428
mp 3398 750 3429
intro 3430
gen 3431
mp 179 3209 3432
intro 3433
dne 3434
mp 3376 750 3435
intro 3436
= 8 234
imp 3438 89
all 3439
imp 3440 89
spec 97 6 750
subst 3441 0 1 3342 3442
mp 3376 750 3443
intro 3444
mp 175 3437 3445
intro 3446
dne 3447
intro 3448
gen 3449
intro 3450
gen 3451
mp 3380 3394 3452
mp 190 3371 3453
intro 3454
= 176 0
imp 3456 89
= 6 176
imp 3458 89
all 3459
imp 3460 89
imp 3457 3461
imp 181 3462
all 3463
= 0 0
imp 3465 89
= 0 176
imp 3467 89
all 3468
imp 3469 89
imp 3466 3470
ind 181
refl 0
law 3473
mp 3465 750 3474
intro 3475
dne 3476
intro 3477
mp 3471 3472 3478
= 176 176
spec 3459 1 750
refl 176
law 3482
mp 3480 3481 3483
intro 3484
intro 3485
intro 3486
gen 3487
mp 3464 3479 3488
mp 182 3455 3489
intro 3490
nz 1
law 3492
+ 5 176
= 3494 3265
+ 1 6
= 3496 3263
= 6 0
imp 3497 3498
+ 1 159
= 3500 13
= 159 5
imp 3501 3502
all 3503
spec 46 176 750
spec 3504 0 3505
spec 3499 5 3506
+ 17 6
= 3508 1
+ 159 5
= 3510 1
= 1 3344
add0 5
law 3513
refl 3265
law 3515
subst 3512 3265 5 3514 3516
subst 3511 5 3265 3517 750
+ 51 13
= 1 3510
+ 51 17
+ 3521 5
= 3522 1
+ 51 18
= 3524 403
= 25 42
spec 15 5 750
spec 3526 1 3527
refl 3293
law 3529
subst 3525 8 13 3528 3530
+ 3521 1
+ 51 25
= 3532 3533
spec 3295 5 3296
spec 3534 1 3535
subst 3523 3293 3519 3531 3536
= 3510 13
spec 3526 51 3527
+ 17 51
= 1 3540
= 3540 1
s 3344
= 3543 176
refl 3266
law 3545
subst 3544 3265 5 3514 3546
addS 5 0
law 3548
subst 3542 3266 6 3547 3549
refl 3260
law 3551
subst 3541 3260 6 3550 3552
subst 2168 3260 3230 3539 3553
refl 7
law 3555
subst 3538 6 3230 3554 3556
subst 3511 3292 3519 3537 3557
subst 3520 7 3519 3558 3556
+ 5 403
+ 17 3230
= 3561 1
+ 17 403
= 3563 3533
+ 112 8
+ 5 113
= 3565 3566
all 3567
spec 34 5 750
spec 3568 51 3569
spec 3564 1 3570
subst 3562 3293 3519 3531 3571
= 3508 25
refl 3494
law 3574
subst 3573 176 403 3279 3575
subst 3509 3560 3519 3572 3576
subst 3509 3519 7 3559 3577
subst 3509 7 3265 3518 3578
mp 3495 3507 3579
mp 3456 3493 3580
mp 89 750 3581
intro 3582
gen 3583
mp 170 750 3584
intro 3585
dne 3586
intro 3587
gen 3588
mp 173 3491 3589
intro 3590
= 374 159
imp 3592 89
all 3593
imp 3594 89
spec 3593 1 750
+ 234 5
= 3597 176
= 1 135
refl 25
law 3600
subst 3599 25 5 750 3601
subst 2631 5 25 3602 2757
= 3597 1
+ 51 42
s 25
s 135
= 1 3607
= 3607 1
+ 42 51
+ 5 112
+ 3611 51
= 3612 1
+ 1 3521
= 3560 3293
spec 34 1 750
spec 33 51 3616
spec 3615 17 3617
+ 1 3540
+ 5 3302
= 3620 8
= 113 2613
spec 15 17 750
spec 3622 51 3623
refl 3619
law 3625
subst 3621 3540 3521 3624 3626
+ 3611 1
= 3628 3566
spec 23 1 750
spec 22 17 3630
spec 3629 51 3631
subst 3613 3619 3614 3627 3632
subst 3613 3614 3605 3618 3633
s 42
= 1 3612
+ 42 0
s 3637
+ 3611 0
s 3639
= 3640 176
add0 42
law 3642
refl 3638
law 3644
subst 3641 3637 42 3643 3645
addS 42 0
law 3647
subst 3613 3638 3635 3646 3648
refl 3610
law 3650
subst 3636 3610 3635 3649 3651
= 3607 176
spec 3622 1 3623
refl 3606
law 3655
subst 3653 25 42 3654 3656
subst 3609 3635 3610 3652 3657
subst 3609 3610 3605 3634 3658
subst 3608 3606 3605 3659 3656
+ 3285 5
= 3661 1
+ 51 135
= 3663 403
refl 3533
law 3665
subst 3664 25 42 3654 3666
= 3286 3233
spec 3295 17 3296
spec 3668 1 3669
subst 3662 3533 3605 3667 3670
= 3597 13
= 234 1
= 1 3302
= 3302 1
= 3308 176
refl 3543
law 3677
subst 3676 3344 17 3346 3678
addS 17 0
law 3680
subst 3675 3543 159 3679 3681
refl 3540
law 3683
subst 3674 3540 159 3682 3684
subst 3673 3540 3521 3624 3685
refl 160
law 3687
subst 3672 159 3521 3686 3688
subst 3604 3532 3605 3671 3689
subst 3604 3605 3606 3660 3690
subst 3598 25 5 3603 3691
mp 161 3596 3692
intro 3693
mp 3595 750 3694
intro 3695
gen 3696
mp 107 750 3697
intro 3698
dne 3699
intro 3700
gen 3701
gen 3702
mp 167 3591 3703
intro 3704
* 213 112
+ 3706 1
= 3707 146
imp 3708 89
all 3709
imp 3710 89
* 350 127
+ 3712 1
= 3713 3706
imp 3714 89
all 3715
imp 3716 89
* 5 112
+ 3718 578
+ 3706 3719
= 3720 146
spec 3715 3719 750
* 17 127
+ 3723 64
+ 3712 3724
= 3725 536
+ 213 5
+ 350 17
= 1 3728
refl 3727
law 3730
subst 3729 3727 127 750 3731
subst 2587 127 3727 3732 2589
* 3728 5
+ 3723 3734
+ 3712 3735
* 3728 1
= 3736 3737
= 1 3234
refl 113
law 3740
subst 3739 113 17 750 3741
subst 1247 17 113 3742 1255
= 3736 1
* 112 213
+ 3718 3745
+ 1009 3746
+ 64 3747
* 3727 113
* 3728 3234
= 1 3750
= 3750 1
+ 5 213
* 3753 2613
+ 17 350
+ 5 127
* 3755 3756
= 3757 1
+ 64 3718
+ 1009 3745
+ 3759 3760
* 5 17
+ 3762 3723
* 127 350
+ 351 3764
+ 3763 3765
= 3766 1
+ 3718 3760
+ 64 3768
+ 3723 3765
+ 3762 3770
+ 3762 1
= 3771 3772
+ 351 1
+ 3723 3774
+ 3723 1
+ 351 3776
= 3775 3777
+ 3745 8
+ 3745 1
+ 5 3780
= 3779 3781
all 3782
spec 34 3718 750
spec 3783 1009 3784
spec 3778 3745 3785
refl 3769
law 3787
subst 3773 3768 3747 3786 3788
+ 3763 1
+ 3762 3776
= 3790 3791
* 17 112
+ 3793 5
+ 3794 1
+ 3793 8
= 3795 3796
all 3797
spec 23 64 750
spec 3798 3718 3799
spec 3792 3760 3800
subst 3767 3769 3748 3789 3801
* 5 2613
* 213 2613
+ 3803 3804
* 17 3756
* 350 3756
+ 3806 3807
= 3808 1
+ 3759 3804
+ 3763 3807
= 3811 3790
= 3807 1
* 213 1
+ 3814 3706
* 350 5
+ 3816 3712
= 3817 1
+ 1009 3706
+ 351 3712
= 3820 3774
* 350 1
= 3822 1063
spec 66 213 750
spec 3823 112 3824
refl 3819
law 3826
subst 3821 3706 3745 3825 3827
+ 1 3712
= 3817 3829
spec 3823 1 3824
refl 3815
law 3832
subst 3830 3814 1009 3831 3833
subst 3818 3819 3760 3828 3834
* 350 8
+ 3816 3822
= 3836 3837
* 437 8
* 437 5
* 437 1
+ 3840 3841
= 3839 3842
all 3843
spec 74 213 750
spec 3844 1 3845
spec 3838 112 3846
subst 3813 3815 3760 3835 3847
refl 3810
law 3849
subst 3812 3804 3760 3848 3850
+ 1 3807
= 3808 3852
= 3806 1
+ 59 3718
+ 69 3723
+ 1 3723
= 3856 3857
* 1 17
= 70 3859
spec 66 5 750
spec 3860 1 3861
refl 3855
law 3863
subst 3858 59 64 3862 3864
* 112 8
* 112 1
+ 148 3867
= 3866 3868
all 3869
spec 74 5 750
spec 3870 1 3871
spec 72 112 3872
subst 3854 3855 3759 3865 3873
refl 3805
law 3875
subst 3853 3803 3759 3874 3876
subst 3809 3810 3761 3851 3877
* 3755 1
+ 70 3822
= 3879 3880
* 135 1
+ 3867 59
= 3882 3883
all 3884
spec 80 5 750
spec 3885 213 3886
spec 3881 2613 3887
subst 3758 3805 3761 3878 3888
subst 3758 3761 3748 3802 3889
* 3753 113
* 3755 3234
= 3892 3879
refl 3891
law 3894
subst 3893 113 2613 3239 3895
* 1 3234
= 3750 3897
+ 350 1
+ 1 350
= 3899 3900
spec 15 213 750
spec 3901 5 3902
refl 3749
law 3904
subst 3898 3727 3753 3903 3905
subst 3752 3891 3754 3896 3906
subst 3752 3754 3748 3890 3907
subst 3751 3749 3748 3908 3905
+ 1009 3718
+ 64 3910
+ 3745 3911
+ 351 3723
+ 3762 3913
+ 3764 3914
= 3915 1
+ 3745 3910
+ 64 3917
+ 3764 3913
+ 3762 3919
= 3920 3772
= 3919 1
+ 3745 3718
+ 1009 3923
+ 3764 3723
+ 351 3925
= 3926 3774
+ 3764 1
+ 1 3764
= 3928 3929
spec 15 3745 750
spec 3930 3718 3931
refl 3924
law 3933
subst 3927 3923 3746 3932 3934
+ 3764 3774
+ 351 3928
= 3936 3937
* 213 437
+ 3939 8
+ 3939 1
+ 5 3941
= 3940 3942
all 3943
spec 34 3745 750
spec 3944 1009 3945
spec 3938 3718 3946
subst 3922 3924 3747 3935 3947
refl 3918
law 3949
subst 3921 3917 3747 3948 3950
+ 3764 3772
+ 3762 3928
= 3952 3953
spec 3944 64 3945
spec 3954 3910 3955
subst 3916 3918 3748 3951 3956
* 3727 1
+ 3718 3958
+ 3745 3959
+ 3764 3735
= 3961 3928
= 3735 1
+ 64 1009
+ 3718 3964
+ 3762 351
+ 3723 3966
= 3967 1
+ 3718 1009
+ 64 3969
+ 3723 351
+ 3762 3971
= 3972 3772
= 3776 3857
spec 15 3718 750
spec 3974 1009 3975
refl 3970
law 3977
subst 3973 3969 3910 3976 3978
+ 3723 3772
= 3980 3791
spec 3783 64 3784
spec 3981 1009 3982
subst 3968 3970 3911 3979 3983
= 3735 3776
= 3734 1
* 3753 1
* 3755 5
= 3988 1
+ 59 3814
+ 69 3816
= 3991 1
+ 64 3814
+ 3762 3816
= 3994 3772
refl 3993
law 3996
subst 3995 3814 1009 3831 3997
+ 1 3816
= 3991 3999
refl 3990
law 4001
subst 4000 59 64 3862 4002
subst 3992 3993 3964 3998 4003
spec 3881 1 3887
subst 3989 3990 3964 4004 4005
= 3734 64
refl 3958
law 4008
subst 4007 3727 3753 3903 4009
subst 3986 3987 3964 4006 4010
refl 3959
law 4012
subst 3985 3958 3964 4011 4013
subst 3963 3965 3911 3984 4014
refl 3960
law 4016
subst 3962 3959 3911 4015 4017
+ 1 3735
= 3736 4019
+ 3706 3959
refl 4021
law 4022
subst 4020 3706 3745 3825 4023
subst 3744 3960 3912 4018 4024
subst 3744 3912 3748 3957 4025
subst 3744 3748 3749 3909 4026
subst 3738 113 17 3743 4027
subst 3726 3727 127 3733 4028
mp 3721 3722 4029
intro 4030
mp 3717 750 4031
intro 4032
gen 4033
mp 116 750 4034
intro 4035
dne 4036
mp 3711 750 4037
intro 4038
gen 4039
mp 131 750 4040
intro 4041
dne 4042
intro 4043
intro 4044
gen 4045
gen 4046
gen 4047
gen 4048
mp 158 3705 4049
intro 4050
+ 213 112
+ 4052 1
= 4053 133
imp 4054 89
all 4055
imp 4056 89
+ 350 127
+ 4058 1
= 4059 4052
imp 4060 89
all 4061
imp 4062 89
+ 4052 8
= 4064 133
spec 4061 8 750
+ 4058 18
= 4067 2613
+ 3728 1
= 4067 4069
= 4067 1
+ 112 213
+ 5 4072
+ 1 4073
+ 3727 113
+ 3728 3234
= 1 4076
= 4076 1
+ 3753 2613
+ 3755 3756
= 4080 1
+ 1 4072
+ 5 4082
spec 3568 1 3569
spec 32 4072 4084
+ 213 2613
+ 5 4086
+ 350 3756
+ 17 4088
= 4089 25
= 4088 1
+ 1 4052
+ 5 4058
= 4093 8
spec 3901 112 3902
refl 4092
law 4096
subst 4094 4052 4072 4095 4097
+ 350 8
+ 5 3899
= 4099 4100
+ 437 8
+ 5 1630
= 4102 4103
all 4104
spec 34 213 750
spec 4105 1 4106
spec 4101 112 4107
subst 4091 4092 4082 4098 4108
refl 4087
law 4110
subst 4090 4086 4082 4109 4111
+ 3755 1
+ 17 3899
= 4113 4114
+ 135 1
= 4116 3565
all 4117
spec 23 5 750
spec 4118 213 4119
spec 4115 2613 4120
subst 4081 4087 4083 4112 4121
subst 4081 4083 4074 4085 4122
+ 3753 113
+ 3755 3234
= 4125 4113
refl 4124
law 4127
subst 4126 113 2613 3239 4128
+ 1 3234
= 4076 4130
refl 4075
law 4132
subst 4131 3727 3753 3903 4133
subst 4078 4124 4079 4129 4134
subst 4078 4079 4074 4123 4135
subst 4077 4075 4074 4136 4133
+ 4072 13
+ 127 350
+ 5 17
+ 4139 4140
= 4141 1
+ 1 3753
+ 112 4143
+ 5 3755
+ 127 4145
= 4146 1
+ 112 3753
+ 1 4148
+ 127 3755
+ 5 4150
= 4151 8
+ 127 25
+ 17 128
= 4153 4154
spec 3250 5 3251
spec 4155 213 4156
refl 4149
law 4158
subst 4152 4148 4073 4157 4159
+ 127 8
+ 5 128
= 4161 4162
spec 3250 1 3251
spec 4163 3753 4164
subst 4147 4149 4074 4160 4165
+ 213 13
+ 112 4167
+ 350 4140
+ 127 4169
= 4170 128
= 4169 1
+ 1 3727
+ 5 3728
= 4174 8
refl 4173
law 4176
subst 4175 3727 3753 3903 4177
spec 4101 5 4107
subst 4172 4173 4143 4178 4179
refl 4168
law 4181
subst 4171 4167 4143 4180 4182
+ 4139 1
+ 127 3899
= 4184 4185
+ 3727 1
= 4187 3246
all 4188
spec 23 112 750
spec 4189 213 4190
spec 4186 13 4191
subst 4142 4168 4144 4183 4192
subst 4142 4144 4074 4166 4193
+ 4072 8
+ 4139 18
= 4196 4184
refl 4195
law 4198
subst 4197 8 13 3528 4199
+ 1 18
= 4067 4201
refl 4064
law 4203
subst 4202 4052 4072 4095 4204
subst 4071 4195 4138 4200 4205
subst 4071 4138 4074 4194 4206
subst 4071 4074 4075 4137 4207
subst 4070 113 17 3743 4208
subst 4068 3727 127 3733 4209
mp 4065 4066 4210
intro 4211
mp 4063 750 4212
intro 4213
gen 4214
mp 116 750 4215
intro 4216
dne 4217
mp 4057 750 4218
intro 4219
gen 4220
mp 131 750 4221
intro 4222
dne 4223
intro 4224
intro 4225
gen 4226
gen 4227
gen 4228
gen 4229
mp 145 4051 4230
intro 4231
= 128 17
imp 4233 89
all 4234
imp 4235 89
= 3247 112
imp 4237 89
all 4238
imp 4239 89
= 4161 17
spec 4238 8 750
+ 213 18
= 4243 1
= 4243 13
= 1 127
+ 213 17
= 1 4247
refl 3234
law 4249
subst 4248 3234 112 750 4250
refl 112
law 4252
subst 4246 112 3234 4251 4253
+ 1 3756
+ 3234 1
+ 4247 5
= 1 4257
= 4257 1
+ 3756 1
+ 17 213
+ 4261 5
= 4262 1
+ 5 2612
spec 32 127 4084
+ 17 3727
= 4266 25
= 3247 2617
spec 15 127 750
spec 4268 1 4269
refl 4162
law 4271
subst 4267 128 2612 4270 4272
+ 4261 1
+ 17 3247
= 4274 4275
spec 4118 127 4119
spec 4276 1 4277
subst 4263 4162 4264 4273 4278
subst 4263 4264 4255 4265 4279
= 4257 13
spec 4268 5 4269
refl 4256
law 4283
subst 4281 3234 3756 4282 4284
subst 4259 4260 4255 4280 4285
subst 4258 4256 4255 4286 4284
+ 127 13
+ 213 4140
= 4289 1
+ 5 4247
= 4291 8
refl 4130
law 4293
subst 4292 3234 3756 4282 4294
all 4101
spec 34 127 750
spec 4296 1 4297
spec 3249 5 4298
subst 4290 4130 4255 4295 4299
= 4243 3247
refl 4161
law 4302
subst 4301 8 13 3528 4303
subst 4244 4288 4255 4300 4304
subst 4244 4255 4256 4287 4305
subst 4245 3234 112 4254 4306
subst 4244 113 17 3743 4307
mp 4241 4242 4308
intro 4309
mp 4240 750 4310
intro 4311
gen 4312
mp 116 750 4313
intro 4314
dne 4315
mp 4236 750 4316
intro 4317
gen 4318
mp 116 750 4319
intro 4320
dne 4321
intro 4322
intro 4323
gen 4324
gen 4325
gen 4326
mp 126 4232 4327
intro 4328
= 3265 1
spec 106 0 750
= 3344 1
subst 4332 5 1 750 3514
mp 4330 4331 4333
intro 4334
intro 4335
gen 4336
gen 4337
mp 111 4329 4338
intro 4339
= 3257 176
spec 100 51 750
= 1 6
subst 4343 176 403 3279 3483
subst 3262 403 176 4344 3259
mp 4341 4342 4345
intro 4346
gen 4347
mp 103 4340 4348
intro 4349
spec 95 1 750
spec 3 1 750
mp 3 4351 4352
intro 4353
gen 4354
mp 98 4350 4355
intro 4356
= 3263 1
spec 90 0 750
mp 4358 4359 3269
intro 4360
gen 4361
mp 93 4357 4362
intro 4363
* 69 176
* 5 176
* 17 4366
= 4365 4367
imp 84 4368
all 4369
* 59 0
* 1 0
* 5 4372
= 4371 4373
ind 84
* 69 0
= 4376 1
= 0 1
* 5 0
* 17 0
= 4380 70
= 1 4379
mul0 1
law 4383
refl 4372
law 4385
subst 4382 4372 0 4384 4386
refl 4379
law 4388
subst 4381 0 4372 4387 4389
= 1 4380
mul0 5
law 4392
subst 4391 4379 0 4393 4389
subst 4378 4379 4373 4390 4394
mul0 59
law 4396
subst 4377 0 4373 4395 4397
mp 4374 4375 4398
* 112 17
* 4400 6
= 4401 1
+ 82 69
* 4400 5
+ 4404 4400
= 4405 1
+ 83 69
* 112 69
+ 4408 4400
= 4409 1
+ 59 5
* 17 4411
+ 69 17
* 112 4413
= 4414 3867
* 17 6
= 1 4416
mulS 5 1
law 4418
refl 4366
law 4420
subst 4417 4366 4411 4419 4421
refl 4412
law 4423
subst 4415 4411 4366 4422 4424
= 1 4414
+ 69 1
* 112 4427
+ 4408 3867
= 4428 4429
* 127 8
* 127 5
+ 4432 578
= 4431 4433
all 4434
spec 74 17 750
spec 4435 59 4436
spec 4430 5 4437
subst 4426 4412 4407 4438 4424
subst 4410 4412 4367 4425 4439
+ 1 4400
= 4405 4441
refl 4403
law 4443
subst 4442 82 83 750 4444
subst 4406 4407 4367 4440 4445
mulS 69 1
law 4447
subst 4402 4403 4367 4446 4448
intro 4449
gen 4450
mp 4370 4399 4451
gen 4452
gen 4453
mp 87 4364 4454
intro 4455
+ 112 17
* 4457 5
= 4458 1
* 1 18
* 5 4457
= 4461 1
+ 3859 64
+ 3718 3762
= 4464 1
+ 70 64
+ 148 3762
+ 148 1
= 4467 4468
spec 66 1 750
spec 65 5 4470
refl 4466
law 4472
subst 4469 64 59 4471 4473
+ 1 3762
= 4464 4475
spec 65 17 4470
refl 4463
law 4478
subst 4476 3859 70 4477 4479
subst 4465 4466 77 4474 4480
* 5 113
+ 3718 59
= 4482 4483
spec 74 1 750
spec 73 17 4485
spec 4484 5 4486
subst 4462 4463 77 4481 4487
* 4457 1
* 1 4457
= 4489 4490
spec 66 18 750
spec 4491 1 4492
subst 4459 4460 77 4488 4493
gen 4494
gen 4495
gen 4496
mp 81 4456 4497
intro 4498
* 17 3494
* 17 176
+ 69 4501
= 4500 4502
imp 72 4503
all 4504
* 5 3263
+ 59 4379
= 4506 4507
ind 72
* 17 3265
= 4510 1
= 69 1
+ 59 0
+ 69 0
= 4514 4427
refl 4513
law 4516
subst 4515 0 4379 4394 4517
= 1 4514
add0 59
law 4520
subst 4519 4513 59 4521 4517
subst 4512 4513 4507 4518 4522
= 4510 70
refl 4506
law 4525
subst 4524 3263 1 3269 4526
subst 4511 59 4507 4523 4527
mp 4508 4509 4528
* 112 3508
= 4530 1
* 17 9
s 18
* 112 4533
= 4534 1
+ 68 17
* 112 18
+ 4537 112
= 4538 1
+ 71 17
+ 4400 148
+ 4541 112
= 4542 1
+ 70 17
+ 69 4544
+ 148 112
+ 4400 4546
+ 4400 1
= 4547 4548
* 112 6
= 1 4550
mulS 17 1
law 4552
refl 4501
law 4554
subst 4551 4501 4544 4553 4555
refl 4545
law 4557
subst 4549 4544 4501 4556 4558
+ 4541 1
+ 4400 4468
= 4560 4561
* 127 112
+ 4563 5
+ 4564 1
+ 4563 8
= 4565 4566
all 4567
spec 23 69 750
spec 4568 70 4569
spec 4562 17 4570
subst 4543 4545 4502 4559 4571
= 4538 2613
refl 4536
law 4574
subst 4573 68 71 750 4575
subst 4539 4540 4502 4572 4576
mulS 17 8
law 4578
subst 4535 4536 4502 4577 4579
= 4530 3867
addS 5 1
law 4582
refl 4500
law 4584
subst 4581 3494 9 4583 4585
subst 4531 4532 4502 4580 4586
intro 4587
gen 4588
mp 4505 4529 4589
gen 4590
gen 4591
mp 75 4499 4592
intro 4593
= 4366 1932
imp 65 4595
all 4596
= 4372 48
ind 65
= 4379 1
* 0 5
= 1 4601
spec 49 1 750
refl 48
law 4604
subst 4602 48 0 4603 4605
subst 4600 0 48 4606 4384
mp 4598 4599 4607
= 4416 1
= 4413 1
+ 64 5
* 6 17
= 1 4612
spec 62 1 750
spec 61 5 4614
refl 1932
law 4616
subst 4613 1932 4611 4615 4617
= 4413 42
refl 4411
law 4620
subst 4619 59 64 750 4621
subst 4610 4611 1932 4618 4622
subst 4609 4411 1932 4623 4419
intro 4624
gen 4625
mp 4597 4608 4626
gen 4627
mp 67 4594 4628
intro 4629
* 6 176
+ 4366 176
= 4631 4632
imp 61 4633
all 4634
+ 4372 0
= 2092 4636
ind 61
= 2096 1
+ 4379 0
= 1 4640
add0 4372
law 4642
refl 4636
law 4644
subst 4641 4636 4372 4643 4645
subst 4378 4372 4636 4646 4387
subst 4639 0 4636 4647 2100
mp 4637 4638 4648
* 159 6
= 4650 1
* 159 5
+ 4652 159
= 4653 1
+ 60 6
+ 69 5
+ 4656 159
= 4657 1
+ 60 5
s 4659
+ 4656 17
s 4661
= 4662 1
+ 4411 1
s 4664
+ 4413 5
s 4666
= 4667 1
+ 4411 176
+ 4413 6
= 4670 3496
refl 4669
law 4672
subst 4671 4411 4366 4422 4673
= 1 4670
addS 4411 1
law 4676
subst 4675 4669 4665 4677 4673
subst 4668 4669 4632 4674 4678
= 4662 176
+ 4656 1
+ 4427 5
= 4681 4682
+ 4400 5
+ 4684 1
+ 4548 5
= 4685 4686
all 4687
spec 29 59 750
spec 4688 1 4689
spec 4683 5 4690
refl 4660
law 4692
subst 4680 4659 4664 4691 4693
subst 4663 4665 4632 4679 4694
addS 60 5
law 4696
subst 4658 4660 4632 4695 4697
= 4653 3500
subst 4699 58 60 750 2243
subst 4654 4655 4632 4698 4700
mulS 6 1
law 4702
subst 4651 2241 4632 4701 4703
intro 4704
gen 4705
mp 4635 4649 4706
gen 4707
mp 63 4630 4708
intro 4709
* 51 176
= 4711 176
imp 56 4712
all 4713
* 51 0
= 4715 0
ind 56
mul0 51
law 4718
mp 4716 4717 4719
* 51 6
= 4721 1
+ 55 51
+ 331 51
= 4724 1
+ 55 0
s 4726
+ 331 0
s 4728
= 4729 1
s 55
= 332 176
refl 4731
law 4733
subst 4732 55 1 750 4734
= 4729 176
add0 55
law 4737
refl 4727
law 4739
subst 4736 4726 55 4738 4740
subst 4730 4731 176 4735 4741
addS 55 0
law 4743
subst 4725 4727 176 4742 4744
mulS 51 1
law 4746
subst 4722 4723 176 4745 4747
intro 4748
gen 4749
mp 4714 4720 4750
mp 57 4710 4751
intro 4752
* 5 51
= 4754 1
+ 4372 1
+ 4379 5
= 4757 1
= 4757 13
refl 4756
law 4760
subst 4759 4372 0 4384 4761
subst 4758 2 1 4352 4762
mulS 1 0
law 4764
subst 4755 4756 1 4763 4765
gen 4766
mp 54 4753 4767
intro 4768
* 0 176
= 4770 0
imp 49 4771
all 4772
* 0 0
= 4774 0
ind 49
mul0 0
law 4777
mp 4775 4776 4778
* 0 6
= 4780 1
+ 48 0
+ 4601 0
= 4783 1
add0 48
law 4785
subst 4784 48 0 750 4786
mulS 0 1
law 4788
subst 4781 4782 0 4787 4789
intro 4790
gen 4791
mp 4773 4779 4792
mp 50 4769 4793
intro 4794
= 113 25
imp 4796 1242
= 128 8
= 127 5
imp 4798 4799
all 4800
spec 40 17 750
spec 4801 5 4802
spec 4797 1 4803
= 135 1
= 3611 1
spec 14 5 3258
subst 4806 13 8 4807 750
subst 4805 42 8 4808 3654
mp 36 4804 4809
intro 4810
gen 4811
gen 4812
gen 4813
mp 47 4795 4814
intro 4815
+ 17 176
= 4817 3494
imp 4818 37
imp 38 4819
all 4820
= 3265 3263
imp 4822 104
ind 38
subst 4332 3263 1 3269 750
subst 680 3265 1 4825 3517
intro 4826
mp 4823 4824 4827
= 3606 9
inj 25 8
law 4830
+ 112 6
= 4832 1
subst 4833 3494 9 4583 750
= 1 4832
addS 17 1
law 4836
refl 4817
law 4838
subst 4835 4817 3606 4837 4839
subst 3609 4817 9 4834 4840
mp 4829 4831 4841
mp 36 750 4842
intro 4843
intro 4844
gen 4845
mp 4821 4828 4846
gen 4847
gen 4848
mp 41 4816 4849
intro 4850
+ 112 18
= 4852 1
+ 4457 5
= 4854 1
+ 4140 1
+ 17 112
+ 4857 1
+ 17 113
= 4858 4859
spec 4118 17 4119
spec 4860 1 4861
= 4854 13
spec 3622 5 3623
refl 19
law 4865
subst 4863 18 4140 4864 4866
subst 4855 4856 31 4862 4867
= 1 4854
+ 4457 1
+ 112 25
= 4870 4871
= 4256 4161
all 4873
spec 23 17 750
spec 4874 5 4875
spec 4872 1 4876
subst 4869 19 20 4877 4866
subst 4853 19 31 4868 4878
gen 4879
gen 4880
gen 4881
mp 35 4851 4882
intro 4883
+ 17 13
+ 135 17
= 1 4886
spec 4874 1 4875
spec 4117 5 4888
refl 26
law 4890
subst 4887 26 4885 4889 4891
= 4852 113
refl 20
law 4894
subst 4893 8 13 3528 4895
subst 4853 4885 26 4892 4896
subst 4855 20 26 4897 4877
gen 4898
gen 4899
gen 4900
mp 30 4884 4901
intro 4902
+ 18 176
+ 17 3494
= 4904 4905
imp 21 4906
all 4907
+ 8 0
+ 5 3263
= 4909 4910
ind 21
+ 18 0
= 4913 1
= 18 25
= 1 3265
refl 3263
law 4917
subst 4916 3263 1 3269 4918
refl 8
law 4920
subst 4915 1 3263 4919 4921
add0 8
law 4923
subst 4914 8 4910 4922 4924
mp 4911 4912 4925
+ 4457 6
= 4927 1
s 19
s 4854
= 4930 1
s 20
s 4852
= 4933 1
+ 17 9
+ 112 4533
= 4936 113
= 1 3508
subst 4938 3494 9 4583 3575
refl 4935
law 4940
subst 4937 9 3494 4939 4941
= 1 4936
addS 17 8
law 4944
subst 4943 4935 4932 4945 4941
subst 4934 4935 4905 4942 4946
= 4930 176
refl 4929
law 4949
subst 4948 19 20 750 4950
subst 4931 4932 4905 4947 4951
addS 18 1
law 4953
subst 4928 4929 4905 4952 4954
intro 4955
gen 4956
mp 4908 4926 4957
gen 4958
gen 4959
mp 24 4903 4960
intro 4961
+ 176 5
= 3494 4963
imp 14 4964
all 4965
= 3263 2
ind 14
+ 0 5
= 1 4969
refl 2
law 4971
subst 4970 2 1 4352 4972
subst 4330 1 2 4973 3269
mp 4967 4968 4974
= 4533 1
s 13
+ 6 17
= 1 4978
spec 11 1 750
spec 10 5 4980
refl 4963
law 4982
subst 4979 4963 4977 4981 4983
= 4533 176
refl 9
law 4986
subst 4985 8 13 750 4987
subst 4976 4977 4963 4984 4988
subst 3509 9 4963 4989 4583
intro 4990
gen 4991
mp 4966 4975 4992
gen 4993
mp 16 4962 4994
intro 4995
+ 6 176
s 3494
= 4997 4998
imp 10 4999
all 5000
+ 176 0
= 5002 3264
ind 10
+ 6 0
= 5005 1
subst 3458 1 3263 4919 3483
add0 176
law 5008
subst 5006 176 3264 5007 5009
mp 5003 5004 5010
+ 159 6
= 5012 1
s 7
s 3510
= 5015 1
s 9
s 4533
= 5018 176
refl 5017
law 5020
subst 5019 9 3494 4939 5021
= 5015 176
refl 5014
law 5024
subst 5023 7 9 750 5025
subst 5016 5017 4998 5022 5026
addS 6 1
law 5028
subst 5013 5014 4998 5027 5029
intro 5030
gen 5031
mp 5001 5011 5032
gen 5033
mp 12 4996 5034
intro 5035
+ 0 176
= 5037 176
imp 3 5038
all 5039
+ 0 0
= 5041 0
ind 3
add0 0
law 5044
mp 5042 5043 5045
+ 0 6
= 5047 1
s 2
s 4969
= 5050 176
refl 5049
law 5052
subst 5051 2 1 750 5053
addS 0 1
law 5055
subst 5048 5049 176 5054 5056
intro 5057
gen 5058
mp 5040 5046 5059
mp 4 5036 5060"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 * n2) = (n0 * n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((n0 * n2) = (n0 * n3)))))))) :=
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
