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
  peanis_table% "v n1
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
s 4
* 10 0
+ 11 1
= 12 3
= 0 3
= 1 3
imp 15 6
imp 14 16
imp 17 6
imp 13 18
imp 18 13
imp 20 6
imp 19 21
imp 22 6
imp 9 23
all 24
all 25"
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
imp 213 209
all 295
all 296
all 297
= 8 1
imp 299 176
imp 300 95
s 57
* 302 8
+ 303 0
= 304 1
imp 301 305
imp 305 301
hyp
= 11 57
imp 309 95
all 310
imp 311 95
= 239 8
imp 313 95
all 314
imp 315 95
+ 57 8
= 317 0
imp 316 318
imp 312 299
imp 320 95
imp 319 321
imp 322 95
= 239 20
imp 324 95
all 325
imp 326 95
imp 327 313
= 28 57
imp 329 95
all 330
imp 331 95
imp 332 175
imp 333 95
imp 328 334
imp 335 95
imp 336 333
spec 216 0 308
spec 215 57 338
spec 337 8 339
+ 57 20
= 11 341
imp 342 95
all 343
imp 344 95
+ 341 0
= 346 8
imp 347 95
all 348
imp 349 95
+ 57 113
+ 351 0
= 352 8
imp 353 95
all 354
imp 355 95
= 11 351
imp 357 95
all 358
imp 359 95
= 341 0
imp 360 361
imp 356 362
spec 203 317 308
spec 363 0 364
= 10 341
imp 366 95
all 367
imp 368 95
imp 369 95
spec 227 0 308
spec 226 317 371
+ 1 8
s 373
+ 374 0
= 375 373
imp 376 95
all 377
imp 378 95
spec 173 5 308
* 302 20
+ 381 8
+ 382 57
+ 383 0
= 384 373
imp 385 95
all 386
imp 387 95
= 375 383
imp 389 95
all 390
imp 391 95
+ 1 20
s 393
+ 394 0
* 302 113
+ 396 20
+ 397 57
= 395 398
imp 399 95
all 400
imp 401 95
+ 398 0
= 403 8
imp 404 95
all 405
imp 406 95
= 395 8
imp 408 95
all 409
imp 410 95
imp 407 411
imp 402 412
+ 1 113
s 414
+ 415 0
= 416 20
imp 417 95
all 418
imp 419 95
= 416 8
imp 421 95
all 422
imp 423 95
imp 109 424
imp 420 425
all 426
+ 304 57
s 5
spec 126 429 308
spec 427 428 430
spec 413 5 431
+ 429 303
= 433 428
spec 390 303 308
+ 374 381
= 436 0
+ 303 57
+ 61 438
= 0 383
= 383 0
+ 303 1
+ 61 442
* 1 8
+ 444 57
+ 54 445
+ 443 446
+ 442 445
= 448 438
+ 57 1
= 450 57
+ 381 1
+ 242 57
+ 452 453
+ 381 57
= 454 455
+ 61 452
+ 54 453
+ 457 458
+ 61 455
= 459 460
imp 456 461
imp 451 462
+ 396 1
* 1 113
+ 465 57
+ 464 466
= 467 8
+ 61 464
+ 54 466
+ 469 470
+ 61 8
= 471 472
imp 468 473
imp 451 474
all 475
= 450 20
* 302 128
+ 478 1
* 1 128
+ 480 57
+ 479 481
= 482 8
+ 61 479
+ 54 481
+ 484 485
= 486 260
imp 483 487
imp 477 488
all 489
all 490
* 302 250
+ 492 1
+ 493 113
= 494 8
+ 61 493
+ 54 113
+ 496 497
= 498 260
imp 495 499
imp 477 500
all 501
all 502
all 503
+ 61 128
+ 505 497
= 506 260
imp 254 507
imp 477 508
all 509
all 510
all 511
all 512
+ 57 250
= 514 20
+ 505 258
= 516 260
imp 254 517
imp 515 518
all 519
all 520
all 521
all 522
all 523
spec 269 57 308
spec 524 1 525
spec 513 442 526
spec 504 445 527
spec 491 57 528
spec 476 438 529
spec 463 0 530
spec 3 57 308
mp 451 531 532
+ 1 57
= 534 57
+ 302 1
= 536 302
* 302 0
+ 538 1
+ 54 57
+ 539 540
+ 538 57
= 541 542
imp 535 543
imp 537 544
= 534 8
+ 538 8
= 541 547
imp 546 548
imp 537 549
all 550
= 536 20
= 541 260
imp 546 553
imp 552 554
all 555
all 556
= 414 8
+ 539 497
= 559 260
imp 558 560
imp 552 561
all 562
all 563
all 564
+ 538 128
+ 566 497
= 567 260
imp 254 568
imp 552 569
all 570
all 571
all 572
all 573
+ 302 250
= 575 20
+ 566 258
= 577 260
imp 254 578
imp 576 579
all 580
all 581
all 582
all 583
all 584
spec 269 302 308
spec 585 1 586
spec 574 1 587
spec 565 57 588
spec 557 302 589
spec 551 57 590
spec 545 8 591
spec 3 302 308
mp 537 592 593
spec 6 57 308
mp 535 594 595
mp 449 533 596
= 57 446
= 304 443
* 57 8
+ 600 452
= 382 601
= 57 0
+ 601 0
= 383 604
imp 603 605
imp 602 606
= 397 8
= 398 11
imp 603 609
imp 608 610
all 611
+ 478 113
= 613 8
+ 613 20
= 615 11
imp 230 616
imp 614 617
all 618
all 619
spec 237 304 308
spec 620 57 621
spec 612 443 622
spec 607 446 623
= 382 0
+ 54 442
+ 444 1
+ 61 627
+ 626 628
+ 442 627
= 630 442
+ 242 1
+ 452 632
= 633 452
+ 54 452
+ 61 632
+ 635 636
= 637 457
imp 634 638
imp 535 639
+ 465 1
+ 464 641
= 642 8
+ 54 464
+ 61 641
+ 644 645
= 646 472
imp 643 647
imp 535 648
all 649
= 534 20
+ 480 1
+ 479 652
= 653 8
+ 54 479
+ 61 652
+ 655 656
= 657 260
imp 654 658
imp 651 659
all 660
all 661
+ 54 493
+ 61 113
+ 663 664
= 665 260
imp 495 666
imp 651 667
all 668
all 669
all 670
+ 54 128
+ 672 664
= 673 260
imp 254 674
imp 651 675
all 676
all 677
all 678
all 679
+ 1 250
= 681 20
+ 672 258
= 683 260
imp 254 684
imp 682 685
all 686
all 687
all 688
all 689
all 690
spec 269 1 308
spec 691 57 692
spec 680 442 693
spec 671 627 694
spec 662 57 695
spec 650 442 696
spec 640 0 697
mp 535 698 595
+ 1 1
= 700 1
+ 54 1
+ 539 702
= 703 539
imp 701 704
imp 537 705
= 700 8
= 703 547
imp 707 708
imp 537 709
all 710
= 703 260
imp 707 712
imp 552 713
all 714
all 715
spec 565 1 588
spec 716 302 717
spec 711 1 718
spec 706 8 719
mp 537 720 593
spec 3 1 308
mp 701 721 722
mp 631 699 723
= 0 628
= 303 626
+ 444 452
= 381 727
+ 727 0
= 382 729
imp 105 730
imp 728 731
= 396 8
= 397 11
imp 230 734
imp 733 735
all 736
= 478 8
+ 478 20
= 739 11
imp 230 740
imp 738 741
all 742
all 743
spec 237 303 308
spec 744 0 745
spec 737 626 746
spec 732 628 747
= 381 0
+ 600 1
+ 54 750
* 302 751
* 302 750
= 753 442
* 302 1
= 755 1
* 57 20
+ 757 1
* 302 758
= 759 452
+ 54 758
* 302 761
= 762 635
imp 760 763
imp 756 764
* 57 113
+ 766 1
* 302 767
= 768 8
+ 54 767
* 302 770
+ 54 8
= 771 772
imp 769 773
imp 756 774
all 775
= 755 20
* 57 128
+ 778 1
* 302 779
= 780 8
+ 54 779
* 302 782
= 783 260
imp 781 784
imp 777 785
all 786
all 787
* 302 497
= 789 260
imp 733 790
imp 777 791
all 792
all 793
all 794
= 478 20
* 302 284
= 797 260
imp 733 798
imp 796 799
all 800
all 801
all 802
all 803
spec 293 302 308
spec 804 1 805
spec 795 750 806
spec 788 1 807
spec 776 442 808
spec 765 0 809
spec 52 302 308
mp 756 810 811
* 302 57
= 813 302
+ 61 1
* 302 815
= 816 539
imp 756 817
imp 814 818
= 755 8
= 816 547
imp 820 821
imp 814 822
all 823
= 813 20
= 816 260
imp 820 826
imp 825 827
all 828
all 829
* 302 664
= 831 260
imp 733 832
imp 825 833
all 834
all 835
all 836
spec 804 57 805
spec 837 1 838
spec 830 302 839
spec 824 1 840
spec 819 8 841
spec 59 302 308
mp 814 842 843
mp 756 844 811
mp 754 812 845
= 8 751
= 302 302
= 381 538
imp 230 849
imp 848 850
= 302 8
= 113 0
= 396 65
imp 853 854
imp 852 855
all 856
= 381 65
imp 230 858
imp 852 859
all 860
all 861
spec 277 302 308
spec 862 8 863
spec 857 302 864
spec 851 751 865
refl 302
law 867
mp 848 866 868
+ 444 758
= 0 870
= 870 0
spec 6 8 308
+ 1 750
+ 1 758
= 875 5
= 758 0
+ 8 1
add0 8
law 879
= 758 2
spec 62 8 308
refl 750
law 883
subst 881 600 8 882 884
subst 877 878 8 880 885
refl 874
law 887
subst 876 750 8 886 888
+ 0 758
= 870 890
spec 55 0 308
refl 751
law 893
subst 891 54 1 892 894
subst 872 874 373 889 895
subst 872 373 8 873 896
subst 871 751 8 897 894
mp 847 869 898
subst 749 752 626 846 899
mp 726 748 900
+ 600 632
= 0 902
= 902 0
add0 0
law 905
+ 0 627
+ 8 632
= 908 11
= 632 0
add0 1
law 911
= 632 2
spec 55 8 308
refl 627
law 915
subst 913 444 1 914 916
subst 910 700 1 912 917
refl 907
law 919
subst 909 627 1 918 920
+ 0 632
= 902 922
spec 62 0 308
refl 628
law 925
subst 923 61 0 924 926
subst 904 907 2 921 927
subst 904 2 0 906 928
subst 903 628 0 929 926
mp 725 901 930
subst 625 629 443 724 931
mp 599 624 932
= 57 445
+ 444 0
= 57 935
imp 603 936
spec 247 0 308
spec 246 57 938
spec 937 445 939
= 57 57
= 57 243
imp 603 942
+ 465 0
= 8 944
imp 105 945
all 946
spec 247 8 308
spec 947 57 948
spec 943 57 949
refl 57
law 951
mp 941 950 952
mp 934 940 953
mp 598 933 954
subst 441 447 439 597 955
refl 428
law 957
subst 440 428 439 956 958
+ 61 445
+ 960 626
+ 445 442
= 962 438
+ 453 452
= 964 455
+ 61 453
+ 966 635
= 967 460
imp 965 968
imp 451 969
+ 466 464
= 971 8
+ 61 466
+ 973 644
= 974 472
imp 972 975
imp 451 976
all 977
+ 481 479
= 979 8
+ 61 481
+ 981 655
= 982 260
imp 980 983
imp 477 984
all 985
all 986
* 1 250
+ 988 57
+ 989 113
= 990 8
+ 61 989
+ 992 497
= 993 260
imp 991 994
imp 477 995
all 996
all 997
all 998
spec 513 445 526
spec 999 442 1000
spec 987 57 1001
spec 978 438 1002
spec 970 0 1003
mp 451 1004 532
+ 1 302
= 1006 302
+ 540 539
= 1008 542
imp 451 1009
imp 1007 1010
= 450 8
= 1008 547
imp 1012 1013
imp 1007 1014
all 1015
= 1006 20
= 1008 260
imp 1012 1018
imp 1017 1019
all 1020
all 1021
= 351 8
+ 538 113
+ 540 1024
= 1025 260
imp 1023 1026
imp 1017 1027
all 1028
all 1029
all 1030
+ 672 1024
= 1032 260
imp 254 1033
imp 1017 1034
all 1035
all 1036
all 1037
all 1038
spec 691 302 692
spec 1039 57 1040
spec 1031 1 1041
spec 1022 302 1042
spec 1016 57 1043
spec 1011 8 1044
spec 6 302 308
mp 1007 1045 1046
mp 451 1047 532
mp 963 1005 1048
= 429 960
+ 600 453
= 374 1051
+ 1051 0
= 436 1053
imp 749 1054
imp 1052 1055
= 394 8
= 396 0
+ 394 396
= 1059 11
imp 1058 1060
imp 1057 1061
all 1062
= 415 8
+ 415 20
= 1065 11
imp 230 1066
imp 1064 1067
all 1068
all 1069
spec 237 429 308
spec 1070 303 1071
spec 1063 960 1072
spec 1056 626 1073
= 374 0
+ 57 5
+ 57 373
= 1077 0
+ 446 628
+ 445 627
= 1080 445
+ 453 632
= 1082 453
+ 458 636
= 1084 966
imp 1083 1085
imp 535 1086
+ 466 641
= 1088 8
+ 470 645
= 1090 472
imp 1089 1091
imp 535 1092
all 1093
+ 481 652
= 1095 8
+ 485 656
= 1097 260
imp 1096 1098
imp 651 1099
all 1100
all 1101
+ 54 989
+ 1103 664
= 1104 260
imp 991 1105
imp 651 1106
all 1107
all 1108
all 1109
spec 680 445 693
spec 1110 627 1111
spec 1102 57 1112
spec 1094 445 1113
spec 1087 0 1114
mp 535 1115 595
+ 540 702
= 1117 540
imp 451 1118
imp 701 1119
= 1117 772
imp 1012 1121
imp 701 1122
all 1123
= 700 20
= 1117 260
imp 1012 1126
imp 1125 1127
all 1128
all 1129
+ 540 497
= 1131 260
imp 1023 1132
imp 1125 1133
all 1134
all 1135
all 1136
+ 672 497
= 1138 260
imp 254 1139
imp 1125 1140
all 1141
all 1142
all 1143
all 1144
spec 691 1 692
spec 1145 57 1146
spec 1137 1 1147
spec 1130 1 1148
spec 1124 57 1149
spec 1120 8 1150
mp 701 1151 722
mp 451 1152 532
mp 1081 1116 1153
= 5 628
+ 444 453
= 57 1156
= 373 0
+ 1156 0
= 1077 1159
imp 1158 1160
imp 1157 1161
= 57 8
= 393 0
+ 57 393
= 1165 11
imp 1164 1166
imp 1163 1167
all 1168
= 341 11
imp 230 1170
imp 1163 1171
all 1172
all 1173
spec 237 57 308
spec 1174 5 1175
spec 1169 446 1176
spec 1162 628 1177
mp 598 1178 954
+ 54 627
+ 1180 628
+ 627 627
= 1182 627
+ 632 632
= 1184 632
+ 54 632
+ 1186 636
= 1187 636
imp 1185 1188
imp 535 1189
+ 641 641
= 1191 8
+ 54 641
+ 1193 645
= 1194 472
imp 1192 1195
imp 535 1196
all 1197
+ 652 652
= 1199 8
+ 54 652
+ 1201 656
= 1202 260
imp 1200 1203
imp 651 1204
all 1205
all 1206
+ 988 1
+ 1208 113
= 1209 8
+ 54 1208
+ 1211 664
= 1212 260
imp 1210 1213
imp 651 1214
all 1215
all 1216
all 1217
spec 680 627 693
spec 1218 627 1219
spec 1207 57 1220
spec 1198 627 1221
spec 1190 0 1222
mp 535 1223 595
+ 702 702
= 1225 702
imp 701 1226
imp 701 1227
= 1225 772
imp 707 1229
imp 701 1230
all 1231
= 1225 260
imp 707 1233
imp 1125 1234
all 1235
all 1236
+ 702 497
= 1238 260
imp 558 1239
imp 1125 1240
all 1241
all 1242
all 1243
spec 1145 1 1146
spec 1244 1 1245
spec 1237 1 1246
spec 1232 1 1247
spec 1228 8 1248
mp 701 1249 722
mp 701 1250 722
mp 1183 1224 1251
= 1 1180
+ 444 632
= 1 1254
+ 1254 0
= 373 1256
imp 105 1257
imp 1255 1258
= 1 8
= 393 11
imp 230 1261
imp 1260 1262
all 1263
all 1264
spec 237 1 308
spec 1265 0 1266
spec 1264 1180 1267
spec 1259 628 1268
= 1 627
= 1 0
= 1 935
imp 1271 1272
spec 246 1 938
spec 1273 627 1274
= 1 1
= 1 243
imp 1271 1277
spec 947 1 948
spec 1278 1 1279
refl 1
law 1281
mp 1276 1280 1282
mp 1270 1275 1283
mp 1253 1269 1284
mp 725 1285 930
subst 1158 1181 628 1252 1286
mp 1155 1179 1287
subst 1078 1079 960 1154 1288
spec 240 5 308
subst 1075 1076 960 1289 1290
mp 1050 1074 1291
mp 726 1292 900
subst 437 961 439 1049 1293
subst 437 439 428 959 1294
mp 434 435 1295
intro 1296
mp 392 432 1297
+ 382 0
= 1299 1
imp 1300 95
all 1301
imp 1302 95
+ 397 0
= 1304 1
imp 1305 95
all 1306
imp 1307 95
= 403 373
imp 1309 95
all 1310
imp 1311 95
imp 316 1312
imp 1308 1313
+ 613 0
= 1315 1
imp 1316 95
all 1317
imp 1318 95
+ 615 0
= 1320 373
imp 1321 95
all 1322
imp 1323 95
imp 109 1324
imp 1319 1325
all 1326
+ 492 128
+ 1328 0
= 1329 113
imp 1330 95
all 1331
imp 1332 95
+ 1328 20
+ 1334 0
= 1335 136
imp 1336 95
all 1337
imp 1338 95
imp 109 1339
imp 1333 1340
all 1341
all 1342
spec 145 304 308
spec 1343 1 1344
spec 1327 57 1345
spec 1314 0 1346
= 1304 8
imp 1348 95
all 1349
imp 1350 95
imp 625 1351
spec 111 304 308
spec 1352 1 1353
mp 305 1354 308
mp 1303 1347 1355
mp 316 1356 308
mp 388 1298 1357
mp 379 380 1358
intro 1359
mp 370 372 1360
mp 350 365 1361
s 341
+ 1363 0
= 1364 8
imp 1365 95
all 1366
imp 1367 95
imp 1368 95
s 351
+ 1370 0
= 1371 8
imp 1372 95
all 1373
imp 1374 95
imp 1375 95
imp 1376 360
spec 227 317 308
spec 1377 0 1378
s 317
+ 1380 0
= 1381 317
imp 1382 95
all 1383
imp 1384 95
spec 173 239 308
+ 8 1363
+ 1387 0
= 1388 317
imp 1389 95
all 1390
imp 1391 95
= 1381 1387
imp 1393 95
all 1394
imp 1395 95
+ 20 1370
= 1364 1397
imp 1398 95
all 1399
imp 1400 95
+ 1397 0
= 1402 8
imp 1403 95
all 1404
imp 1405 95
imp 1406 1368
imp 1401 1407
= 1371 20
imp 1409 95
all 1410
imp 1411 95
imp 109 1375
imp 1412 1413
all 1414
+ 0 1380
s 239
spec 126 1417 308
spec 1415 1416 1418
spec 1408 239 1419
+ 1417 8
= 1421 1416
spec 1394 8 308
+ 1380 20
= 1424 0
+ 600 302
+ 61 1426
= 0 1387
= 1387 0
+ 54 1426
+ 628 1430
+ 627 1426
= 1432 1426
+ 757 302
+ 632 1434
= 1435 1434
+ 54 1434
+ 636 1437
+ 61 1434
= 1438 1439
imp 1436 1440
imp 451 1441
+ 766 302
+ 641 1443
= 1444 8
+ 54 1443
+ 645 1446
= 1447 472
imp 1445 1448
imp 451 1449
all 1450
+ 778 302
+ 652 1452
= 1453 8
+ 54 1452
+ 656 1455
= 1456 260
imp 1454 1457
imp 477 1458
all 1459
all 1460
+ 61 1208
+ 1462 497
= 1463 260
imp 1210 1464
imp 477 1465
all 1466
all 1467
all 1468
spec 513 627 526
spec 1469 1426 1470
spec 1461 57 1471
spec 1451 1426 1472
spec 1442 0 1473
mp 451 1474 532
+ 61 302
+ 702 1476
= 1477 1476
imp 1007 1478
imp 535 1479
= 1006 8
= 1477 472
imp 1481 1482
imp 535 1483
all 1484
= 1477 260
imp 1481 1486
imp 651 1487
all 1488
all 1489
+ 702 664
= 1491 260
imp 558 1492
imp 651 1493
all 1494
all 1495
all 1496
spec 680 1 693
spec 1497 302 1498
spec 1490 57 1499
spec 1485 302 1500
spec 1480 8 1501
mp 535 1502 595
mp 1007 1503 1046
mp 1433 1475 1504
= 1380 1430
= 8 902
= 1363 0
+ 902 0
= 1387 1509
imp 1508 1510
imp 1507 1511
= 1370 0
= 1397 11
imp 1513 1514
imp 40 1515
all 1516
spec 237 0 308
spec 236 1380 1518
spec 1517 628 1519
spec 1512 1430 1520
mp 725 1521 930
+ 57 317
+ 57 341
= 1524 0
+ 600 57
+ 54 1526
+ 446 1527
+ 445 1526
= 1529 1426
+ 757 57
+ 453 1531
= 1532 1434
+ 54 1531
+ 458 1534
= 1535 1437
imp 1533 1536
imp 701 1537
+ 766 57
+ 466 1539
= 1540 8
+ 54 1539
+ 470 1542
= 1543 772
imp 1541 1544
imp 701 1545
all 1546
+ 778 57
+ 481 1548
= 1549 8
+ 54 1548
+ 485 1551
= 1552 260
imp 1550 1553
imp 1125 1554
all 1555
all 1556
+ 1103 497
= 1558 260
imp 991 1559
imp 1125 1560
all 1561
all 1562
all 1563
spec 1145 445 1146
spec 1564 1526 1565
spec 1557 1 1566
spec 1547 1426 1567
spec 1538 0 1568
mp 701 1569 722
+ 57 57
= 1571 302
+ 61 57
+ 540 1573
= 1574 1476
imp 1572 1575
imp 535 1576
= 1571 8
= 1574 472
imp 1578 1579
imp 535 1580
all 1581
= 1574 260
imp 1578 1583
imp 651 1584
all 1585
all 1586
+ 540 664
= 1588 260
imp 1023 1589
imp 651 1590
all 1591
all 1592
all 1593
spec 680 57 693
spec 1594 57 1595
spec 1587 57 1596
spec 1582 302 1597
spec 1577 8 1598
mp 535 1599 595
= 1571 0
s 450
= 1602 177
refl 1602
law 1604
subst 1603 450 57 532 1605
addS 57 1
law 1607
subst 1601 1602 302 1606 1608
mp 1572 1600 1609
mp 1530 1570 1610
= 317 1527
= 1524 1159
imp 361 1613
imp 1157 1614
= 351 0
+ 57 351
= 1617 11
imp 1616 1618
imp 1163 1619
all 1620
spec 1174 317 1175
spec 1621 446 1622
spec 1615 1527 1623
mp 598 1624 954
+ 446 751
+ 445 750
= 1627 1526
+ 453 758
= 1629 1531
+ 458 761
= 1631 1534
imp 1630 1632
imp 701 1633
+ 466 767
= 1635 8
+ 470 770
= 1637 772
imp 1636 1638
imp 701 1639
all 1640
+ 481 779
= 1642 8
+ 485 782
= 1644 260
imp 1643 1645
imp 1125 1646
all 1647
all 1648
spec 1564 750 1565
spec 1649 1 1650
spec 1641 1526 1651
spec 1634 0 1652
mp 701 1653 722
+ 540 815
= 1655 1573
imp 451 1656
imp 535 1657
= 1655 472
imp 1012 1659
imp 535 1660
all 1661
= 1655 260
imp 1012 1663
imp 651 1664
all 1665
all 1666
spec 1594 1 1595
spec 1667 57 1668
spec 1662 57 1669
spec 1658 8 1670
mp 535 1671 595
mp 451 1672 532
mp 1628 1654 1673
= 341 1159
imp 230 1675
imp 1157 1676
= 351 11
imp 853 1678
imp 1163 1679
all 1680
spec 1174 8 1175
spec 1681 446 1682
spec 1677 751 1683
mp 598 1684 954
mp 847 1685 898
subst 361 1626 1527 1674 1686
mp 1612 1625 1687
subst 1525 1528 1430 1611 1688
spec 240 317 308
subst 1508 1523 1430 1689 1690
mp 1506 1522 1691
subst 1429 1431 1427 1505 1692
refl 1416
law 1694
subst 1428 1416 1427 1693 1695
+ 444 302
+ 61 1697
+ 1698 751
+ 1697 750
= 1700 1426
+ 242 302
+ 1702 758
= 1703 1434
+ 61 1702
+ 1705 761
= 1706 1439
imp 1704 1707
imp 451 1708
+ 465 302
+ 1710 767
= 1711 8
+ 61 1710
+ 1713 770
= 1714 472
imp 1712 1715
imp 451 1716
all 1717
+ 480 302
+ 1719 779
= 1720 8
+ 61 1719
+ 1722 782
= 1723 260
imp 1721 1724
imp 477 1725
all 1726
all 1727
+ 988 302
+ 1729 113
= 1730 8
+ 61 1729
+ 1732 497
= 1733 260
imp 1731 1734
imp 477 1735
all 1736
all 1737
all 1738
spec 513 1697 526
spec 1739 750 1740
spec 1728 57 1741
spec 1718 1426 1742
spec 1709 0 1743
mp 451 1744 532
+ 54 302
+ 1746 815
= 1747 1476
imp 537 1748
imp 535 1749
= 536 8
= 1747 472
imp 1751 1752
imp 535 1753
all 1754
= 1747 260
imp 1751 1756
imp 651 1757
all 1758
all 1759
+ 302 113
= 1761 8
+ 1746 664
= 1763 260
imp 1762 1764
imp 651 1765
all 1766
all 1767
all 1768
spec 680 302 693
spec 1769 1 1770
spec 1760 57 1771
spec 1755 302 1772
spec 1750 8 1773
mp 535 1774 595
mp 537 1775 593
mp 1701 1745 1776
= 1417 1698
+ 600 1702
= 1380 1779
+ 1779 0
= 1424 1781
imp 230 1782
imp 1780 1783
= 1363 8
+ 1363 113
= 1786 11
imp 853 1787
imp 1785 1788
all 1789
= 1370 8
+ 1370 20
= 1792 11
imp 230 1793
imp 1791 1794
all 1795
all 1796
spec 237 1417 308
spec 1797 8 1798
spec 1790 1698 1799
spec 1784 751 1800
= 1380 0
+ 57 239
= 1523 0
+ 446 960
+ 445 445
= 1806 1697
+ 453 453
= 1808 1702
+ 458 966
= 1810 1705
imp 1809 1811
imp 535 1812
+ 466 466
= 1814 8
+ 470 973
= 1816 472
imp 1815 1817
imp 535 1818
all 1819
+ 481 481
= 1821 8
+ 485 981
= 1823 260
imp 1822 1824
imp 651 1825
all 1826
all 1827
spec 1110 445 1111
spec 1828 57 1829
spec 1820 1697 1830
spec 1813 0 1831
mp 535 1832 595
+ 540 540
= 1834 1746
imp 1572 1835
imp 701 1836
= 1834 772
imp 1578 1838
imp 701 1839
all 1840
= 1834 260
imp 1578 1842
imp 1125 1843
all 1844
all 1845
spec 1137 57 1147
spec 1846 1 1847
spec 1841 302 1848
spec 1837 8 1849
mp 701 1850 722
mp 1572 1851 1609
mp 1807 1833 1852
= 239 960
= 1523 1159
imp 318 1855
imp 1157 1856
= 1524 11
imp 361 1858
imp 1163 1859
all 1860
spec 1174 239 1175
spec 1861 446 1862
spec 1857 960 1863
mp 598 1864 954
= 317 1159
imp 105 1866
imp 1157 1867
spec 1174 0 1175
spec 1173 446 1869
spec 1868 628 1870
mp 598 1871 954
mp 725 1872 930
subst 318 1079 960 1154 1873
mp 1854 1865 1874
subst 1804 1805 1698 1853 1875
spec 240 239 308
subst 1802 1803 1698 1876 1877
mp 1778 1801 1878
mp 847 1879 898
subst 1425 1699 1427 1777 1880
subst 1425 1427 1416 1696 1881
mp 1422 1423 1882
intro 1883
mp 1396 1420 1884
= 1402 317
imp 1886 95
all 1887
imp 1888 95
imp 1375 1889
imp 332 1890
= 114 57
imp 1892 95
all 1893
imp 1894 95
+ 231 0
= 1896 317
imp 1897 95
all 1898
imp 1899 95
imp 109 1900
imp 1895 1901
all 1902
spec 145 0 308
spec 144 57 1904
spec 1903 1380 1905
spec 1891 0 1906
mp 312 1907 308
mp 1368 1908 308
mp 1392 1885 1909
mp 1385 1386 1910
intro 1911
mp 1369 1379 1912
mp 345 1362 1913
intro 1914
mp 319 308 1915
= 5 20
imp 1917 95
all 1918
imp 1919 95
= 28 1
imp 1921 95
all 1922
imp 1923 95
= 11 113
imp 1925 95
all 1926
imp 1927 95
imp 1928 230
imp 122 1929
spec 203 8 308
spec 1930 1 1931
imp 327 95
imp 316 95
= 11 1
imp 1935 95
all 1936
imp 1937 95
imp 1934 1938
spec 227 1 308
spec 1939 8 1940
* 20 302
+ 1 1942
s 1943
+ 1944 0
= 1945 1943
imp 1946 95
all 1947
imp 1948 95
* 8 302
+ 1 1950
spec 173 1951 308
* 57 302
+ 382 1953
+ 1954 0
= 1955 1943
imp 1956 95
all 1957
imp 1958 95
= 1945 1954
imp 1960 95
all 1961
imp 1962 95
* 113 302
+ 1 1964
s 1965
+ 1966 0
+ 397 1953
= 1967 1968
imp 1969 95
all 1970
imp 1971 95
+ 1968 0
= 1973 8
imp 1974 95
all 1975
imp 1976 95
= 1967 8
imp 1978 95
all 1979
imp 1980 95
imp 1977 1981
imp 1972 1982
* 128 302
+ 1 1984
s 1985
+ 1986 0
= 1987 20
imp 1988 95
all 1989
imp 1990 95
= 1987 8
imp 1992 95
all 1993
imp 1994 95
imp 109 1995
imp 1991 1996
all 1997
+ 304 1953
s 1951
spec 126 2000 308
spec 1998 1999 2001
spec 1983 1951 2002
+ 2000 239
= 2004 1999
spec 1961 239 308
+ 1944 317
= 2007 0
+ 303 302
+ 61 2009
= 0 1954
= 1954 0
+ 54 1697
+ 443 2013
+ 442 1697
= 2015 2009
+ 452 1702
+ 381 302
= 2017 2018
+ 54 1702
+ 457 2020
+ 61 2018
= 2021 2022
imp 2019 2023
imp 451 2024
+ 464 1710
= 2026 8
+ 54 1710
+ 469 2028
= 2029 472
imp 2027 2030
imp 451 2031
all 2032
+ 479 1719
= 2034 8
+ 54 1719
+ 484 2036
= 2037 260
imp 2035 2038
imp 477 2039
all 2040
all 2041
spec 504 1697 527
spec 2042 57 2043
spec 2033 2009 2044
spec 2025 0 2045
mp 451 2046 532
+ 539 1746
+ 538 302
= 2048 2049
imp 1007 2050
imp 537 2051
= 2048 547
imp 1481 2053
imp 537 2054
all 2055
= 2048 260
imp 1481 2057
imp 552 2058
all 2059
all 2060
spec 565 302 588
spec 2061 302 2062
spec 2056 302 2063
spec 2052 8 2064
mp 537 2065 593
mp 1007 2066 1046
mp 2016 2047 2067
= 1953 2013
= 1953 0
= 1954 604
imp 2070 2071
imp 602 2072
= 1968 11
imp 2070 2074
imp 608 2075
all 2076
spec 620 1953 621
spec 2077 443 2078
spec 2073 2013 2079
mp 599 2080 932
* 57 2013
* 57 1697
= 2083 1697
* 57 1
= 2085 1
* 57 1702
= 2087 1702
* 57 2020
= 2089 2020
imp 2088 2090
imp 2086 2091
* 57 1710
= 2093 8
* 57 2028
= 2095 772
imp 2094 2096
imp 2086 2097
all 2098
= 2085 20
* 57 1719
= 2101 8
* 57 2036
= 2103 260
imp 2102 2104
imp 2100 2105
all 2106
all 2107
= 766 8
* 57 497
= 2110 260
imp 2109 2111
imp 2100 2112
all 2113
all 2114
all 2115
= 778 20
* 57 284
= 2118 260
imp 2109 2119
imp 2117 2120
all 2121
all 2122
all 2123
all 2124
spec 293 57 308
spec 2125 1 2126
spec 2116 1697 2127
spec 2108 1 2128
spec 2099 1697 2129
spec 2092 0 2130
spec 52 57 308
mp 2086 2131 2132
= 1953 302
* 57 1746
= 2135 1746
imp 2134 2136
imp 2086 2137
= 1953 8
= 2135 772
imp 2139 2140
imp 2086 2141
all 2142
= 2135 260
imp 2139 2144
imp 2100 2145
all 2146
all 2147
spec 2116 302 2127
spec 2148 1 2149
spec 2143 302 2150
spec 2138 8 2151
mp 2086 2152 2132
spec 62 302 308
mp 2134 2153 2154
mp 2084 2133 2155
= 302 2013
= 302 0
= 1953 61
imp 2158 2159
imp 941 2160
= 1953 65
imp 2158 2162
imp 1163 2163
all 2164
= 757 65
imp 230 2166
imp 1163 2167
all 2168
all 2169
spec 277 57 308
spec 2170 302 2171
spec 2165 57 2172
spec 2161 2013 2173
= 0 57
subst 2175 57 446 954 952
= 450 0
+ 446 1180
+ 458 1186
= 2179 458
imp 1083 2180
imp 701 2181
+ 470 1193
= 2183 772
imp 1089 2184
imp 701 2185
all 2186
+ 485 1201
= 2188 260
imp 1096 2189
imp 1125 2190
all 2191
all 2192
spec 1564 627 1565
spec 2193 1 2194
spec 2187 445 2195
spec 2182 0 2196
mp 701 2197 722
mp 1081 2198 1153
= 450 1159
imp 1271 2200
imp 1157 2201
= 450 11
imp 1271 2203
imp 1163 2204
all 2205
spec 1174 1 1175
spec 2206 446 2207
spec 2202 1180 2208
mp 598 2209 954
mp 1253 2210 1284
subst 2177 2178 446 2199 2211
spec 240 1 308
subst 603 450 446 2212 2213
subst 603 446 57 2176 2214
mp 941 2174 2215
= 302 1697
= 302 935
imp 2158 2218
spec 246 302 938
spec 2219 1697 2220
= 302 243
imp 2158 2222
spec 947 302 948
spec 2223 302 2224
mp 848 2225 868
mp 2217 2221 2226
mp 2157 2216 2227
subst 2070 2082 2013 2156 2228
mp 2069 2081 2229
subst 2012 2014 2010 2068 2230
refl 1999
law 2232
subst 2011 1999 2010 2231 2233
+ 54 438
+ 2235 960
+ 438 445
= 2237 2009
+ 455 453
= 2239 2018
+ 54 455
+ 2241 966
= 2242 2022
imp 2240 2243
imp 535 2244
+ 396 57
+ 2246 466
= 2247 8
+ 54 2246
+ 2249 973
= 2250 472
imp 2248 2251
imp 535 2252
all 2253
+ 478 57
+ 2255 481
= 2256 8
+ 54 2255
+ 2258 981
= 2259 260
imp 2257 2260
imp 651 2261
all 2262
all 2263
+ 492 57
+ 2265 113
= 2266 8
+ 54 2265
+ 2268 664
= 2269 260
imp 2267 2270
imp 651 2271
all 2272
all 2273
all 2274
spec 680 438 693
spec 2275 445 2276
spec 2264 57 2277
spec 2254 2009 2278
spec 2245 0 2279
mp 535 2280 595
+ 542 540
= 2282 2049
imp 1572 2283
imp 537 2284
= 2282 547
imp 1578 2286
imp 537 2287
all 2288
= 2282 260
imp 1578 2290
imp 552 2291
all 2292
all 2293
+ 542 497
= 2295 260
imp 1023 2296
imp 552 2297
all 2298
all 2299
all 2300
spec 574 57 587
spec 2301 57 2302
spec 2294 302 2303
spec 2289 302 2304
spec 2285 8 2305
mp 537 2306 593
mp 1572 2307 1609
mp 2238 2281 2308
= 2000 2235
+ 444 455
= 1944 2311
+ 2311 0
= 2007 2313
imp 318 2314
imp 2312 2315
= 1966 8
+ 1966 341
= 2318 11
imp 361 2319
imp 2317 2320
all 2321
= 1986 8
+ 1986 20
= 2324 11
imp 230 2325
imp 2323 2326
all 2327
all 2328
spec 237 2000 308
spec 2329 239 2330
spec 2322 2235 2331
spec 2316 960 2332
= 1944 0
+ 57 1951
+ 57 1943
= 2336 0
+ 446 626
+ 458 635
= 2339 2241
imp 965 2340
imp 701 2341
+ 470 644
= 2343 772
imp 972 2344
imp 701 2345
all 2346
+ 485 655
= 2348 260
imp 980 2349
imp 1125 2350
all 2351
all 2352
spec 1564 442 1565
spec 2353 1 2354
spec 2347 438 2355
spec 2342 0 2356
mp 701 2357 722
mp 963 2358 1048
= 1951 626
= 1943 0
= 2336 1159
imp 2361 2362
imp 1157 2363
= 1965 0
+ 57 1965
= 2366 11
imp 2365 2367
imp 1163 2368
all 2369
spec 1174 1951 1175
spec 2370 446 2371
spec 2364 626 2372
mp 598 2373 954
+ 1180 626
+ 627 442
= 2376 442
+ 632 452
= 2378 452
+ 1186 635
= 2380 635
imp 2379 2381
imp 701 2382
+ 641 464
= 2384 8
+ 1193 644
= 2386 772
imp 2385 2387
imp 701 2388
all 2389
+ 652 479
= 2391 8
+ 1201 655
= 2393 260
imp 2392 2394
imp 1125 2395
all 2396
all 2397
+ 1211 497
= 2399 260
imp 1210 2400
imp 1125 2401
all 2402
all 2403
all 2404
spec 1145 627 1146
spec 2405 442 2406
spec 2398 1 2407
spec 2390 442 2408
spec 2383 0 2409
mp 701 2410 722
+ 702 539
= 2412 539
imp 701 2413
imp 1007 2414
= 2412 547
imp 707 2416
imp 1007 2417
all 2418
= 2412 260
imp 707 2420
imp 1017 2421
all 2422
all 2423
+ 702 1024
= 2425 260
imp 558 2426
imp 1017 2427
all 2428
all 2429
all 2430
spec 1039 1 1040
spec 2431 1 2432
spec 2424 302 2433
spec 2419 1 2434
spec 2415 8 2435
mp 1007 2436 1046
mp 701 2437 722
mp 2377 2411 2438
= 1950 626
= 1942 0
= 1943 1256
imp 2441 2442
imp 1255 2443
= 1964 0
= 1965 11
imp 2445 2446
imp 1260 2447
all 2448
spec 1265 1950 1266
spec 2449 1180 2450
spec 2444 626 2451
mp 1253 2452 1284
* 0 20
= 76 2454
spec 72 8 308
spec 2455 302 2456
subst 2441 303 626 900 2457
mp 2440 2453 2458
subst 2361 2375 626 2439 2459
mp 2360 2374 2460
subst 2337 2338 2235 2359 2461
spec 240 1951 308
subst 2334 2335 2235 2462 2463
mp 2310 2333 2464
mp 1854 2465 1874
subst 2008 2236 2010 2309 2466
subst 2008 2010 1999 2234 2467
mp 2005 2006 2468
intro 2469
mp 1963 2003 2470
+ 1953 0
= 2472 1942
imp 2473 95
all 2474
imp 2475 95
= 2472 8
imp 2477 95
all 2478
imp 2479 95
= 1973 373
imp 2481 95
all 2482
imp 2483 95
imp 2480 2484
imp 1308 2485
spec 1327 1953 1345
spec 2486 1950 2487
mp 1303 2488 1355
+ 302 0
= 2490 302
imp 2491 95
all 2492
imp 2493 95
= 239 113
imp 2495 95
all 2496
imp 2497 95
= 2490 8
imp 2499 95
all 2500
imp 2501 95
= 2472 149
imp 2503 95
all 2504
imp 2505 95
imp 2502 2506
imp 2498 2507
= 239 128
imp 2509 95
all 2510
imp 2511 95
+ 757 0
* 128 8
= 2513 2514
imp 2515 95
all 2516
imp 2517 95
imp 109 2518
imp 2512 2519
all 2520
= 2513 149
imp 2522 95
all 2523
imp 2524 95
imp 109 2525
imp 2498 2526
all 2527
all 2528
spec 158 57 308
spec 2529 8 2530
spec 2521 302 2531
spec 2508 302 2532
mp 327 2533 308
spec 98 302 308
mp 2494 2534 2535
mp 2476 2489 2536
mp 1959 2471 2537
mp 1949 1952 2538
intro 2539
mp 1933 1941 2540
mp 1924 1932 2541
= 161 1
imp 2543 95
all 2544
imp 2545 95
imp 2546 95
s 113
+ 2548 0
= 2549 8
imp 2550 95
all 2551
imp 2552 95
imp 2553 95
imp 2554 1928
spec 227 8 308
spec 2555 1 2556
= 239 1
imp 2558 95
all 2559
imp 2560 95
spec 173 1 308
= 239 160
imp 2563 95
all 2564
imp 2565 95
= 239 2548
imp 2567 95
all 2568
imp 2569 95
imp 2553 316
imp 2570 2571
imp 109 316
imp 327 2573
all 2574
spec 126 57 308
spec 2575 9 2576
spec 2572 1 2577
= 317 9
spec 2564 8 308
= 0 160
= 160 0
spec 240 8 308
subst 2582 317 1527 1687 2583
refl 9
law 2585
subst 2581 9 1527 2584 2586
mp 598 1684 2214
mp 847 2588 898
subst 361 1626 1527 1674 2589
subst 361 1527 9 2587 2590
mp 2579 2580 2591
intro 2592
mp 2566 2578 2593
mp 2546 2594 308
mp 2561 2562 2595
intro 2596
mp 2547 2557 2597
mp 1920 2542 2598
intro 2599
mp 320 1916 2600
intro 2601
mp 323 340 2602
mp 312 2603 308
mp 299 308 2604
= 239 0
imp 316 2606
imp 312 175
imp 2608 95
imp 2607 2609
imp 2610 95
spec 337 0 339
= 11 317
imp 2613 95
all 2614
imp 2615 95
+ 317 0
= 2617 8
imp 2618 95
all 2619
imp 2620 95
imp 345 318
imp 350 2622
spec 203 239 308
spec 2623 0 2624
= 10 317
imp 2626 95
all 2627
imp 2628 95
imp 2629 95
spec 226 239 371
mp 2630 2631 1360
mp 2621 2625 2632
= 1381 8
imp 2634 95
all 2635
imp 2636 95
imp 2637 95
imp 1369 345
spec 227 239 308
spec 2639 0 2640
spec 173 0 308
= 10 1380
imp 2643 95
all 2644
imp 2645 95
= 161 1363
imp 2647 95
all 2648
imp 2649 95
imp 1368 196
imp 2650 2651
= 2549 20
imp 2653 95
all 2654
imp 2655 95
imp 109 2553
imp 2656 2657
all 2658
spec 126 177 308
spec 2659 1417 2660
spec 2652 0 2661
+ 177 57
= 2663 1417
spec 2644 57 308
+ 9 57
= 2666 0
= 0 1380
refl 1417
law 2669
subst 2668 1417 1698 1878 2670
+ 960 446
+ 966 458
= 2673 1705
imp 1809 2674
imp 451 2675
+ 973 470
= 2677 472
imp 1815 2678
imp 451 2679
all 2680
+ 981 485
= 2682 260
imp 1822 2683
imp 477 2684
all 2685
all 2686
spec 999 445 1000
spec 2687 57 2688
spec 2681 1697 2689
spec 2676 0 2690
mp 451 2691 532
mp 1807 2692 1852
= 177 960
= 9 1051
= 2666 1053
imp 603 2696
imp 2695 2697
= 160 8
+ 160 57
= 2700 11
imp 603 2701
imp 2699 2702
all 2703
= 2548 8
+ 2548 20
= 2706 11
imp 230 2707
imp 2705 2708
all 2709
all 2710
spec 237 177 308
spec 2711 57 2712
spec 2704 960 2713
spec 2698 446 2714
= 9 0
spec 240 0 308
subst 2716 239 960 1874 2717
mp 2694 2715 2718
mp 598 2719 954
subst 2667 2672 1698 2693 2720
subst 2667 1698 1417 2671 2721
mp 2664 2665 2722
intro 2723
mp 2646 2662 2724
mp 2637 2725 308
mp 172 2642 2726
intro 2727
mp 2638 2641 2728
mp 2616 2633 2729
intro 2730
mp 2607 308 2731
spec 203 0 308
spec 202 1 2733
spec 1939 0 1940
mp 598 933 2214
subst 441 447 439 597 2736
subst 440 428 439 2737 958
subst 437 439 428 2738 1294
mp 434 435 2739
intro 2740
mp 392 432 2741
mp 388 2742 1357
mp 379 380 2743
intro 2744
mp 1934 2735 2745
mp 1938 2734 2746
= 10 1
imp 2748 95
all 2749
imp 2750 95
imp 2751 95
spec 226 1 371
= 239 9
imp 2754 95
all 2755
imp 2756 95
imp 196 316
imp 2566 2758
spec 2575 177 2576
spec 2759 1 2760
= 239 177
spec 2755 0 308
= 0 9
refl 177
law 2765
subst 2764 177 960 2718 2766
mp 598 1871 2214
mp 725 2768 930
subst 318 1079 960 1154 2769
subst 318 960 177 2767 2770
mp 2762 2763 2771
intro 2772
mp 2757 2761 2773
mp 2751 2774 308
mp 2561 2562 2775
intro 2776
mp 2752 2753 2777
mp 103 2747 2778
intro 2779
mp 2608 2732 2780
intro 2781
mp 2611 2612 2782
mp 312 2783 308
mp 175 2605 2784
intro 2785
intro 2786
mp 307 308 2787
+ 381 0
= 2789 1
imp 2790 95
all 2791
imp 2792 95
imp 2793 305
= 5 381
imp 2795 95
all 2796
imp 2797 95
imp 2798 175
imp 2799 95
imp 2794 2800
imp 2801 95
+ 396 0
= 2803 1
imp 2804 95
all 2805
imp 2806 95
imp 2807 2790
= 5 396
imp 2809 95
all 2810
imp 2811 95
imp 2812 175
imp 2813 95
imp 2808 2814
imp 2815 95
imp 2816 2808
imp 1924 1935
imp 1920 175
imp 2819 95
imp 2818 2820
imp 2821 95
imp 2822 2818
all 2823
spec 297 1 308
spec 2824 303 2825
spec 2817 0 2826
= 5 382
imp 2828 95
all 2829
imp 2830 95
= 11 397
imp 2832 95
all 2833
imp 2834 95
imp 2835 625
imp 1351 2836
spec 203 304 308
spec 2837 1 2838
= 239 382
imp 2840 95
all 2841
imp 2842 95
imp 2843 95
spec 1939 304 1940
+ 700 382
s 2846
+ 2847 0
= 2848 2846
imp 2849 95
all 2850
imp 2851 95
+ 700 304
spec 173 2853 308
= 384 2846
imp 2855 95
all 2856
imp 2857 95
= 2848 383
imp 2859 95
all 2860
imp 2861 95
+ 700 397
s 2863
+ 2864 0
= 2865 398
imp 2866 95
all 2867
imp 2868 95
= 2865 8
imp 2870 95
all 2871
imp 2872 95
imp 407 2873
imp 2869 2874
+ 700 613
s 2876
+ 2877 0
= 2878 20
imp 2879 95
all 2880
imp 2881 95
= 2878 8
imp 2883 95
all 2884
imp 2885 95
imp 109 2886
imp 2882 2887
all 2888
s 2853
spec 126 2890 308
spec 2889 428 2891
spec 2875 2853 2892
+ 2890 1
= 2894 428
spec 2860 1 308
+ 2847 1
= 2897 0
+ 439 1180
+ 438 627
= 2900 438
+ 455 632
= 2902 455
+ 460 1186
= 2904 460
imp 2903 2905
imp 451 2906
+ 2246 641
= 2908 8
+ 61 2246
+ 2910 1193
= 2911 472
imp 2909 2912
imp 451 2913
all 2914
+ 2255 652
= 2916 8
+ 61 2255
+ 2918 1201
= 2919 260
imp 2917 2920
imp 477 2921
all 2922
all 2923
+ 61 2265
+ 2925 497
= 2926 260
imp 2267 2927
imp 477 2928
all 2929
all 2930
all 2931
spec 513 438 526
spec 2932 627 2933
spec 2924 57 2934
spec 2915 438 2935
spec 2907 0 2936
mp 451 2937 532
+ 542 702
= 2939 542
imp 451 2940
imp 537 2941
= 2939 547
imp 1012 2943
imp 537 2944
all 2945
= 2939 260
imp 1012 2947
imp 552 2948
all 2949
all 2950
spec 2301 1 2302
spec 2951 302 2952
spec 2946 57 2953
spec 2942 8 2954
mp 537 2955 593
mp 451 2956 532
mp 2901 2938 2957
= 2890 439
+ 600 455
= 2847 2960
+ 2960 0
= 2897 2962
imp 1271 2963
imp 2961 2964
= 2864 8
+ 2864 1
= 2967 11
imp 1271 2968
imp 2966 2969
all 2970
= 2877 8
+ 2877 20
= 2973 11
imp 230 2974
imp 2972 2975
all 2976
all 2977
spec 237 2890 308
spec 2978 1 2979
spec 2971 439 2980
spec 2965 1180 2981
= 2847 0
+ 57 2853
+ 57 2846
= 2985 0
+ 446 443
+ 458 457
= 2988 460
imp 965 2989
imp 535 2990
+ 470 469
= 2992 472
imp 972 2993
imp 535 2994
all 2995
+ 485 484
= 2997 260
imp 980 2998
imp 651 2999
all 3000
all 3001
spec 1110 442 1111
spec 3002 57 3003
spec 2996 438 3004
spec 2991 0 3005
mp 535 3006 595
mp 963 3007 1048
= 2853 443
= 2846 0
= 2985 1159
imp 3010 3011
imp 1157 3012
= 2863 0
+ 57 2863
= 3015 11
imp 3014 3016
imp 1163 3017
all 3018
spec 1174 2853 1175
spec 3019 446 3020
spec 3013 443 3021
mp 598 3022 954
+ 1180 443
+ 1186 457
= 3025 457
imp 2379 3026
imp 535 3027
+ 1193 469
= 3029 472
imp 2385 3030
imp 535 3031
all 3032
+ 1201 484
= 3034 260
imp 2392 3035
imp 651 3036
all 3037
all 3038
spec 1218 442 1219
spec 3039 57 3040
spec 3033 442 3041
spec 3028 0 3042
mp 535 3043 595
mp 2377 3044 2438
= 700 1180
= 700 1254
= 2846 1256
imp 625 3048
imp 3047 3049
= 397 0
= 2863 11
imp 3051 3052
imp 707 3053
all 3054
+ 700 20
= 3056 11
imp 230 3057
imp 707 3058
all 3059
all 3060
spec 237 700 308
spec 3061 304 3062
spec 3055 1180 3063
spec 3050 443 3064
= 700 0
+ 1180 1180
+ 1186 1186
= 3068 1186
imp 1185 3069
imp 701 3070
+ 1193 1193
= 3072 772
imp 1192 3073
imp 701 3074
all 3075
+ 1201 1201
= 3077 260
imp 1200 3078
imp 1125 3079
all 3080
all 3081
spec 2405 627 2406
spec 3082 1 3083
spec 3076 627 3084
spec 3071 0 3085
mp 701 3086 722
mp 1183 3087 1251
= 700 1256
imp 1271 3089
imp 1255 3090
= 700 11
imp 1271 3092
imp 1260 3093
all 3094
spec 1265 1 1266
spec 3095 1180 3096
spec 3091 1180 3097
mp 1253 3098 1284
mp 1253 3099 1284
subst 3066 3067 1180 3088 3100
mp 3046 3065 3101
mp 599 3102 932
subst 3010 3024 443 3045 3103
mp 3009 3023 3104
subst 2986 2987 439 3008 3105
spec 240 2853 308
subst 2983 2984 439 3106 3107
mp 2959 2982 3108
mp 1253 3109 1284
subst 2898 2899 439 2958 3110
subst 2898 439 428 2738 3111
mp 2895 2896 3112
intro 3113
mp 2862 2893 3114
= 1299 700
imp 3116 95
all 3117
imp 3118 95
= 1304 700
imp 3120 95
all 3121
imp 3122 95
+ 700 8
= 403 3124
imp 3125 95
all 3126
imp 3127 95
imp 316 3128
imp 3123 3129
= 1315 700
imp 3131 95
all 3132
imp 3133 95
= 1320 3124
imp 3135 95
all 3136
imp 3137 95
imp 109 3138
imp 3134 3139
all 3140
spec 1343 700 1344
spec 3141 57 3142
spec 3130 304 3143
= 1304 373
imp 3145 95
all 3146
imp 3147 95
imp 109 3148
imp 2807 3149
+ 478 0
= 3151 1
imp 3152 95
all 3153
imp 3154 95
+ 739 0
= 3156 373
imp 3157 95
all 3158
imp 3159 95
imp 109 3160
imp 3155 3161
all 3162
+ 492 0
= 3164 113
imp 3165 95
all 3166
imp 3167 95
+ 492 20
+ 3169 0
= 3170 136
imp 3171 95
all 3172
imp 3173 95
imp 109 3174
imp 3168 3175
all 3176
all 3177
spec 145 303 308
spec 3178 1 3179
spec 3163 0 3180
spec 3150 1 3181
mp 2793 3182 308
spec 111 0 308
spec 110 1 3184
mp 175 3185 308
mp 1938 3183 3186
mp 3119 3144 3187
mp 2843 3188 308
mp 2858 3115 3189
mp 2852 2854 3190
intro 3191
mp 2844 2845 3192
mp 1303 2839 3193
s 382
+ 3195 0
= 3196 1
imp 3197 95
all 3198
imp 3199 95
imp 3200 95
s 397
+ 3202 0
= 3203 8
imp 3204 95
all 3205
imp 3206 95
imp 3207 95
imp 3208 2835
spec 227 304 308
spec 3209 1 3210
= 239 3195
imp 3212 95
all 3213
imp 3214 95
= 239 3202
imp 3216 95
all 3217
imp 3218 95
imp 3207 316
imp 3219 3220
s 304
spec 2575 3222 2576
spec 3221 1 3223
+ 0 303
+ 57 3225
= 3226 3222
spec 3213 3225 308
+ 8 381
+ 57 3229
= 3230 0
= 0 3195
= 3195 0
+ 57 304
+ 57 382
= 3235 0
= 3235 1159
imp 625 3237
imp 1157 3238
+ 57 397
= 3240 11
imp 3051 3241
imp 1163 3242
all 3243
spec 1174 304 1175
spec 3244 446 3245
spec 3239 443 3246
mp 598 3247 954
mp 599 3248 932
subst 3236 2987 439 3008 3249
spec 240 304 308
subst 3233 3234 439 3250 3251
refl 3222
law 3253
subst 3232 3222 439 3252 3254
= 3225 443
= 3229 0
= 3230 1159
imp 3257 3258
imp 1157 3259
+ 20 396
= 3261 0
+ 57 3261
= 3263 11
imp 3262 3264
imp 1163 3265
all 3266
spec 1174 3225 1175
spec 3267 446 3268
spec 3260 443 3269
mp 598 3270 2214
+ 628 626
+ 636 635
= 3273 457
imp 2379 3274
imp 451 3275
+ 645 644
= 3277 472
imp 2385 3278
imp 451 3279
all 3280
+ 656 655
= 3282 260
imp 2392 3283
imp 477 3284
all 3285
all 3286
spec 1469 442 1470
spec 3287 57 3288
spec 3281 442 3289
spec 3276 0 3290
mp 451 3291 532
mp 2377 3292 2438
= 3229 1509
imp 749 3294
imp 1507 3295
= 3261 11
imp 1058 3297
imp 40 3298
all 3299
spec 236 303 1518
spec 3300 628 3301
spec 3296 626 3302
mp 725 3303 930
mp 726 3304 900
subst 3257 3272 443 3293 3305
mp 3256 3271 3306
subst 3231 2987 439 3008 3307
subst 3231 439 3222 3255 3308
mp 3227 3228 3309
intro 3310
mp 3215 3224 3311
mp 3200 3312 308
mp 2561 2562 3313
intro 3314
mp 3201 3211 3315
mp 2831 3194 3316
intro 3317
mp 175 308 308
intro 3319
intro 3320
mp 300 308 3321
intro 3322
dne 3323
mp 175 3318 3324
intro 3325
mp 299 308 308
intro 3327
intro 3328
mp 300 308 3329
intro 3330
dne 3331
mp 299 3326 3332
intro 3333
mp 2794 308 3334
intro 308
mp 175 3336 3324
intro 3337
mp 299 3338 3332
intro 3339
mp 2799 3335 3340
intro 3341
mp 2802 2827 3342
= 239 381
imp 3344 95
all 3345
imp 3346 95
imp 3347 95
spec 1939 303 1940
* 1 302
+ 3350 381
s 3351
+ 3352 0
= 3353 3351
imp 3354 95
all 3355
imp 3356 95
+ 3350 303
spec 173 3358 308
+ 1942 57
+ 3360 0
= 3361 3351
imp 3362 95
all 3363
imp 3364 95
= 3353 3360
imp 3366 95
all 3367
imp 3368 95
+ 3350 396
s 3370
+ 3371 0
+ 1964 57
= 3372 3373
imp 3374 95
all 3375
imp 3376 95
+ 3373 0
= 3378 8
imp 3379 95
all 3380
imp 3381 95
= 3372 8
imp 3383 95
all 3384
imp 3385 95
imp 3382 3386
imp 3377 3387
+ 3350 478
s 3389
+ 3390 0
= 3391 20
imp 3392 95
all 3393
imp 3394 95
= 3391 8
imp 3396 95
all 3397
imp 3398 95
imp 109 3399
imp 3395 3400
all 3401
+ 1950 57
s 3358
spec 126 3404 308
spec 3402 3403 3405
spec 3388 3358 3406
+ 3404 1
= 3408 3403
spec 3367 1 308
+ 3352 1
= 3411 0
= 0 3360
= 3360 0
+ 626 446
+ 635 458
= 3416 2241
imp 456 3417
imp 701 3418
+ 644 470
= 3420 772
imp 468 3421
imp 701 3422
all 3423
+ 655 485
= 3425 260
imp 483 3426
imp 1125 3427
all 3428
all 3429
+ 663 497
= 3431 260
imp 495 3432
imp 1125 3433
all 3434
all 3435
all 3436
spec 1145 442 1146
spec 3437 445 3438
spec 3430 1 3439
spec 3424 438 3440
spec 3419 0 3441
mp 701 3442 722
mp 449 3443 596
= 1942 727
= 3360 729
imp 603 3446
imp 3445 3447
= 1964 8
= 3373 11
imp 603 3450
imp 3449 3451
all 3452
= 1984 8
+ 1984 20
= 3455 11
imp 230 3456
imp 3454 3457
all 3458
all 3459
spec 237 1950 308
spec 3460 57 3461
spec 3453 626 3462
spec 3448 446 3463
mp 2440 3464 2458
mp 598 3465 2214
subst 3414 3415 2235 3444 3466
refl 3403
law 3468
subst 3413 3403 2235 3467 3469
+ 2235 1180
+ 2241 1186
= 3472 2241
imp 2903 3473
imp 701 3474
+ 2249 1193
= 3476 772
imp 2909 3477
imp 701 3478
all 3479
+ 2258 1201
= 3481 260
imp 2917 3482
imp 1125 3483
all 3484
all 3485
+ 2268 497
= 3487 260
imp 2267 3488
imp 1125 3489
all 3490
all 3491
all 3492
spec 1145 438 1146
spec 3493 627 3494
spec 3486 1 3495
spec 3480 438 3496
spec 3475 0 3497
mp 701 3498 722
mp 2901 3499 2957
= 3404 2235
= 3352 2311
= 3411 2313
imp 1271 3503
imp 3502 3504
= 3371 8
+ 3371 1
= 3507 11
imp 1271 3508
imp 3506 3509
all 3510
= 3390 8
+ 3390 20
= 3513 11
imp 230 3514
imp 3512 3515
all 3516
all 3517
spec 237 3404 308
spec 3518 1 3519
spec 3511 2235 3520
spec 3505 1180 3521
= 3352 0
+ 57 3358
+ 57 3351
= 3525 0
= 3358 626
= 3351 0
= 3525 1159
imp 3528 3529
imp 1157 3530
= 3370 0
+ 57 3370
= 3533 11
imp 3532 3534
imp 1163 3535
all 3536
spec 1174 3358 1175
spec 3537 446 3538
spec 3531 626 3539
mp 598 3540 954
= 3350 1180
= 3350 1254
= 3351 1256
imp 749 3544
imp 3543 3545
= 3350 8
= 3370 11
imp 1058 3548
imp 3547 3549
all 3550
+ 3350 20
= 3552 11
imp 230 3553
imp 3547 3554
all 3555
all 3556
spec 237 3350 308
spec 3557 303 3558
spec 3551 1180 3559
spec 3546 626 3560
= 3350 0
* 1 2013
* 1 1697
= 3564 627
* 1 1
= 3566 1
* 1 1702
= 3568 632
* 1 2020
= 3570 1186
imp 3569 3571
imp 3567 3572
* 1 1710
= 3574 8
* 1 2028
= 3576 772
imp 3575 3577
imp 3567 3578
all 3579
= 3566 20
* 1 1719
= 3582 8
* 1 2036
= 3584 260
imp 3583 3585
imp 3581 3586
all 3587
all 3588
= 465 8
* 1 497
= 3591 260
imp 3590 3592
imp 3581 3593
all 3594
all 3595
all 3596
= 480 20
* 1 284
= 3599 260
imp 3590 3600
imp 3598 3601
all 3602
all 3603
all 3604
all 3605
spec 293 1 308
spec 3606 1 3607
spec 3597 1697 3608
spec 3589 1 3609
spec 3580 627 3610
spec 3573 0 3611
spec 52 1 308
mp 3567 3612 3613
= 3350 1
* 1 1746
= 3616 702
imp 3615 3617
imp 3567 3618
= 3616 772
imp 3547 3620
imp 3567 3621
all 3622
= 3616 260
imp 3547 3624
imp 3581 3625
all 3626
all 3627
spec 3597 302 3608
spec 3628 1 3629
spec 3623 1 3630
spec 3619 8 3631
mp 3567 3632 3613
spec 55 302 308
mp 3615 3633 3634
mp 3565 3614 3635
= 3350 54
imp 2158 3637
imp 1276 3638
= 3350 65
imp 2158 3640
imp 1260 3641
all 3642
= 242 65
imp 230 3644
imp 1260 3645
all 3646
all 3647
spec 277 1 308
spec 3648 302 3649
spec 3643 1 3650
spec 3639 2013 3651
mp 1276 3652 1282
mp 2157 3653 2227
subst 3562 3563 1180 3636 3654
mp 3542 3561 3655
mp 726 3656 900
subst 3528 2375 626 2439 3657
mp 3527 3541 3658
subst 3526 2338 2235 2359 3659
spec 240 3358 308
subst 3523 3524 2235 3660 3661
mp 3501 3522 3662
mp 1253 3663 1284
subst 3412 3471 2235 3500 3664
subst 3412 2235 3403 3470 3665
mp 3409 3410 3666
intro 3667
mp 3369 3407 3668
+ 1942 0
= 3670 3350
imp 3671 95
all 3672
imp 3673 95
+ 1964 0
= 3675 3350
imp 3676 95
all 3677
imp 3678 95
+ 3350 8
= 3378 3680
imp 3681 95
all 3682
imp 3683 95
imp 316 3684
imp 3679 3685
+ 1984 0
= 3687 3350
imp 3688 95
all 3689
imp 3690 95
+ 3455 0
= 3692 3680
imp 3693 95
all 3694
imp 3695 95
imp 109 3696
imp 3691 3697
all 3698
* 250 302
+ 3700 0
= 3701 113
imp 3702 95
all 3703
imp 3704 95
+ 3700 20
+ 3706 0
= 3707 136
imp 3708 95
all 3709
imp 3710 95
imp 109 3711
imp 3705 3712
all 3713
all 3714
spec 145 1950 308
spec 3715 3350 3716
spec 3699 57 3717
spec 3686 303 3718
= 114 1
imp 3720 95
all 3721
imp 3722 95
= 3675 444
imp 3724 95
all 3725
imp 3726 95
imp 2502 3727
imp 3723 3728
= 129 1
imp 3730 95
all 3731
imp 3732 95
= 148 444
imp 3734 95
all 3735
imp 3736 95
imp 109 3737
imp 3733 3738
all 3739
+ 250 0
= 3741 113
imp 3742 95
all 3743
imp 3744 95
* 250 20
+ 3746 0
= 3747 149
imp 3748 95
all 3749
imp 3750 95
imp 109 3751
imp 3745 3752
all 3753
all 3754
spec 158 8 308
spec 3755 1 3756
spec 3740 302 3757
spec 3729 302 3758
imp 230 122
spec 111 8 308
spec 3760 1 3761
mp 299 3762 308
mp 1924 3759 3763
mp 2494 3764 2535
mp 3674 3719 3765
mp 3347 3766 308
mp 3365 3669 3767
mp 3357 3359 3768
intro 3769
mp 3348 3349 3770
intro 3771
mp 175 3772 3324
intro 3773
mp 299 3774 3332
mp 2793 3343 3775
intro 3776
mp 306 2788 3777
intro 3778
intro 3779
gen 3780
gen 3781
intro 3782
mp 209 308 308
intro 3784
intro 3785
mp 212 308 3786
intro 3787
dne 3788
mp 208 3789 308
intro 3790
intro 3791
gen 3792
gen 3793
gen 3794
mp 298 3783 3795
intro 3796
* 250 8
+ 3798 128
* 249 3799
= 3800 0
* 279 0
+ 3802 281
* 249 250
* 3804 8
* 249 128
+ 3805 3806
= 3807 0
+ 76 281
+ 149 3806
+ 149 0
= 3810 3811
refl 3809
law 3813
subst 3812 281 8 308 3814
+ 70 3806
= 3807 3816
refl 3803
law 3818
subst 3817 279 20 308 3819
subst 3808 3809 260 3815 3820
* 128 250
* 0 3822
* 113 250
+ 3823 3824
= 0 3807
+ 3823 281
* 250 249
* 8 3828
+ 3829 3806
+ 3829 0
= 3830 3831
* 0 249
= 255 3833
spec 72 250 308
spec 3834 113 3835
refl 3827
law 3837
subst 3832 281 3824 3836 3838
+ 0 3806
= 3807 3840
= 3805 0
* 3822 0
* 3828 8
= 3844 0
* 0 250
* 128 3846
* 8 249
* 250 3848
= 3849 0
* 0 128
* 3851 250
* 8 250
* 3853 0
* 8 257
= 3854 3855
spec 92 0 308
spec 91 128 3857
spec 3856 250 3858
* 283 250
* 3798 249
= 3861 3833
= 257 3846
spec 72 128 308
spec 3863 0 3864
refl 3860
law 3866
subst 3862 283 3851 3865 3867
= 0 3861
* 3798 0
* 250 65
= 3870 3871
* 249 8
* 3873 0
* 249 65
= 3874 3875
all 3876
spec 92 128 308
spec 3877 0 3878
spec 3872 250 3879
subst 3869 3860 3847 3880 3867
subst 3850 3860 3852 3868 3881
subst 3850 3852 3823 3859 3882
* 128 257
* 250 3873
= 3885 257
spec 3834 0 3835
refl 3884
law 3888
subst 3886 257 3846 3887 3889
* 3828 0
* 250 255
= 3891 3892
spec 3877 250 3878
spec 3893 0 3894
subst 3845 3884 3847 3890 3895
subst 3845 3847 3823 3883 3896
= 3805 70
spec 3834 128 3835
refl 3802
law 3900
subst 3898 279 3822 3899 3901
subst 3842 3843 3823 3897 3902
subst 3841 3802 3823 3903 3819
subst 3808 3827 3825 3839 3904
subst 3826 3803 3825 3905 3819
+ 3851 113
* 250 3907
+ 3853 128
* 249 3909
= 3910 0
* 250 3851
+ 3912 281
* 249 3853
+ 3914 3806
= 3915 0
= 3915 3840
= 3914 0
* 0 279
* 8 3804
= 3920 65
refl 3919
law 3922
subst 3921 279 3822 3899 3923
* 3846 128
* 3848 0
* 8 255
= 3926 3927
spec 91 250 3857
spec 3928 128 3929
* 257 128
* 3873 250
= 3932 3846
refl 3931
law 3934
subst 3933 257 3846 3887 3935
= 0 3932
v n7
* 3938 8
* 3939 0
* 3938 65
= 3940 3941
all 3942
spec 92 250 308
spec 3943 0 3944
spec 3876 128 3945
subst 3937 3931 3912 3946 3935
subst 3918 3931 3925 3936 3947
subst 3918 3925 3919 3930 3948
subst 3918 3919 3823 3924 3949
refl 3913
law 3951
subst 3917 3912 3823 3950 3952
subst 3916 3827 3825 3839 3953
+ 3853 0
* 249 3955
+ 3914 255
= 3956 3957
* 3938 11
* 3938 0
+ 3939 3960
= 3959 3961
all 3962
spec 80 250 308
spec 3963 3851 3964
spec 3958 113 3965
subst 3911 3913 3825 3954 3966
= 3800 255
+ 0 128
= 3799 3969
refl 284
law 3971
subst 3970 283 3851 3865 3972
refl 285
law 3974
subst 3968 284 3907 3973 3975
subst 3801 3908 3825 3967 3976
subst 3801 3825 3803 3906 3977
subst 3801 3803 260 3821 3978
intro 3979
intro 3980
gen 3981
gen 3982
gen 3983
gen 3984
gen 3985
gen 3986
mp 294 3797 3987
intro 3988
* 128 113
= 3990 0
* 8 20
* 20 113
= 3993 76
refl 3992
law 3995
subst 3994 20 0 308 3996
* 0 113
= 3990 3998
refl 271
law 4000
subst 3999 113 8 308 4001
subst 3991 3992 65 3997 4002
intro 4003
intro 4004
gen 4005
gen 4006
gen 4007
gen 4008
mp 278 3989 4009
intro 4010
+ 3939 250
+ 3873 128
+ 4012 4013
= 4014 0
* 251 0
+ 4016 253
+ 3938 249
* 4018 8
+ 250 128
+ 4019 4020
= 4021 0
+ 76 253
+ 149 4020
= 4024 3811
refl 4023
law 4026
subst 4025 253 8 308 4027
+ 70 4020
= 4021 4029
refl 4017
law 4031
subst 4030 251 20 308 4032
subst 4022 4023 260 4028 4033
+ 113 128
+ 3833 4035
+ 3846 4036
= 0 4021
+ 3846 3833
+ 4039 4035
* 8 3938
+ 3848 4041
+ 4042 0
+ 4041 0
+ 3848 4044
= 4043 4045
* 20 3938
+ 4047 8
+ 4048 0
+ 4047 11
= 4049 4050
all 4051
spec 26 3846 308
spec 4052 3833 4053
spec 4046 4035 4054
+ 4039 253
+ 4042 4020
= 4057 4043
+ 0 250
= 3741 4059
spec 18 128 308
spec 4060 113 4061
refl 4056
law 4063
subst 4058 253 4035 4062 4064
+ 0 4020
= 4021 4066
= 4019 0
+ 250 249
* 4069 0
+ 249 3938
* 4071 8
= 4072 0
+ 257 255
+ 3873 3939
= 4075 0
+ 3846 255
+ 3848 3939
+ 3848 0
= 4078 4079
* 0 3938
= 3960 4081
spec 72 249 308
spec 4082 0 4083
refl 4077
law 4085
subst 4080 255 3833 4084 4086
+ 0 3939
= 4075 4088
refl 4074
law 4090
subst 4089 257 3846 3887 4091
subst 4076 4077 4039 4087 4092
* 4071 0
+ 255 3960
= 4094 4095
+ 3938 8
* 4097 0
+ 3960 65
= 4098 4099
all 4100
spec 86 250 308
spec 4101 249 4102
spec 4096 0 4103
subst 4073 4074 4039 4093 4104
= 4019 70
+ 3938 0
+ 0 3938
= 4107 4108
spec 18 249 308
spec 4109 250 4110
refl 4016
law 4112
subst 4106 251 4069 4111 4113
subst 4068 4070 4039 4105 4114
subst 4067 4016 4039 4115 4032
subst 4022 4056 4040 4065 4116
subst 4022 4040 4037 4055 4117
subst 4038 4017 4037 4118 4032
+ 3833 128
+ 3846 113
+ 4120 4121
+ 4041 250
+ 3848 128
+ 4123 4124
= 4125 0
+ 3846 4035
+ 3833 4127
+ 4041 4079
= 4129 4045
v n8
* 20 4131
+ 4132 11
+ 4132 0
+ 8 4134
= 4133 4135
all 4136
spec 37 3833 308
spec 4137 3846 4138
spec 4130 4035 4139
+ 128 4121
+ 3833 4141
+ 250 4124
+ 4041 4143
= 4144 4044
= 4143 0
+ 3846 253
+ 3848 4020
= 4148 4079
refl 4147
law 4150
subst 4149 253 4035 4062 4151
+ 250 4079
+ 3848 3741
= 4153 4154
+ 249 11
+ 249 0
+ 8 4157
= 4156 4158
all 4159
spec 37 128 308
spec 4160 3846 4161
spec 4155 113 4162
subst 4146 4147 4127 4152 4163
refl 4142
law 4165
subst 4145 4141 4127 4164 4166
+ 4123 0
+ 4041 3741
= 4168 4169
+ 4132 8
+ 4171 0
= 4172 4133
all 4173
spec 26 3833 308
spec 4174 128 4175
spec 4170 4121 4176
subst 4126 4142 4128 4167 4177
subst 4126 4128 4037 4140 4178
+ 4120 258
+ 4123 4013
= 4181 4168
= 4013 3969
refl 258
law 4184
subst 4183 257 3846 3887 4185
refl 4180
law 4187
subst 4182 258 4121 4186 4188
+ 0 4013
= 4014 4190
= 4012 4059
refl 256
law 4193
subst 4192 255 3833 4084 4194
refl 259
law 4196
subst 4191 256 4120 4195 4197
subst 4015 4180 4122 4189 4198
subst 4015 4122 4037 4179 4199
subst 4015 4037 4017 4119 4200
subst 4015 4017 260 4034 4201
intro 4202
intro 4203
gen 4204
gen 4205
gen 4206
gen 4207
gen 4208
gen 4209
gen 4210
mp 270 4011 4211
intro 4212
+ 465 8
= 0 4214
= 4214 0
spec 6 0 308
= 4214 16
spec 55 20 308
refl 243
law 4220
subst 4218 242 1 4219 4221
subst 4216 5 0 4217 4222
subst 4215 243 0 4223 4221
subst 230 0 243 4224 308
intro 4225
gen 4226
gen 4227
gen 4228
mp 248 4213 4229
intro 4230
+ 0 57
spec 18 0 308
spec 17 57 4233
+ 8 57
= 0 4235
= 4235 0
s 2
s 878
= 4239 177
refl 4238
law 4241
subst 4240 2 0 906 4242
addS 0 1
law 4244
subst 4237 4238 177 4243 4245
refl 4232
law 4247
subst 4236 4232 177 4246 4248
subst 2716 4232 239 4234 4249
gen 4250
mp 241 4231 4251
intro 4252
= 253 0
+ 8 20
+ 20 113
= 4256 28
refl 4255
law 4258
subst 4257 20 0 308 4259
+ 0 113
= 253 4261
refl 231
law 4263
subst 4262 113 8 308 4264
subst 4254 4255 11 4260 4265
intro 4266
intro 4267
gen 4268
gen 4269
gen 4270
gen 4271
mp 238 4253 4272
intro 4273
imp 188 95
spec 223 0 308
spec 222 8 4276
mp 4275 4277 308
mp 196 308 4278
intro 4279
dne 4280
intro 4281
gen 4282
gen 4283
mp 228 4274 4284
intro 4285
= 0 8
imp 4287 95
spec 199 0 308
spec 198 8 4289
imp 122 95
imp 4291 1928
spec 190 8 308
spec 4292 0 4293
mp 184 4294 308
mp 188 4290 4295
spec 3760 0 3761
refl 0
law 4298
subst 4287 0 8 308 4299
mp 105 4297 4300
mp 109 308 4301
intro 4302
mp 4288 4296 4303
intro 4304
gen 4305
gen 4306
mp 224 4286 4307
intro 4308
mp 210 308 308
intro 4310
intro 4311
mp 212 308 4312
intro 4313
dne 4314
mp 118 4315 308
intro 4316
intro 4317
gen 4318
gen 4319
gen 4320
mp 217 4309 4321
intro 4322
= 161 20
imp 4324 95
all 4325
imp 4326 95
spec 173 8 308
s 128
+ 4329 0
= 4330 20
imp 4331 95
all 4332
imp 4333 95
= 4330 8
imp 4335 95
all 4336
imp 4337 95
imp 109 4338
imp 4334 4339
all 4340
spec 126 9 308
spec 4341 0 4342
spec 2658 8 4343
imp 230 95
imp 4345 2553
imp 122 4346
spec 199 8 308
spec 4347 0 4348
mp 109 4349 308
mp 192 4350 308
mp 196 4344 4351
mp 188 4352 308
mp 4327 4328 4353
intro 4354
dne 4355
intro 4356
intro 4357
gen 4358
gen 4359
mp 204 4323 4360
intro 4361
spec 182 0 308
mp 176 4363 308
= 4330 113
imp 4365 95
all 4366
imp 4367 95
spec 4366 0 308
+ 4329 8
= 4370 0
= 0 113
= 0 134
refl 136
law 4374
subst 4373 136 20 308 4375
refl 20
law 4377
subst 4372 20 136 4376 4378
= 4370 129
= 0 20
refl 8
law 4382
subst 4381 8 177 308 4383
+ 57 4261
+ 113 177
+ 128 9
= 0 4387
= 4387 0
+ 113 239
+ 128 317
= 4391 0
+ 57 114
+ 128 8
+ 57 4394
= 4395 239
= 129 3969
spec 18 113 308
spec 4397 0 4398
refl 4393
law 4400
subst 4396 114 4261 4399 4401
+ 128 239
+ 57 129
= 4403 4404
+ 250 11
+ 8 3741
= 4406 4407
all 4408
spec 37 113 308
spec 4409 57 4410
spec 4405 0 4411
subst 4392 4393 4385 4402 4412
= 4387 129
refl 4386
law 4415
subst 4414 177 239 4250 4416
subst 4389 4390 4385 4413 4417
subst 4388 4386 4385 4418 4416
+ 57 128
+ 4420 8
= 4421 0
+ 4420 0
= 4423 4404
+ 57 11
= 2617 4425
all 4426
spec 26 57 308
spec 4427 113 4428
spec 4424 0 4429
subst 4422 4393 4385 4402 4430
= 4370 16
= 4329 0
+ 113 57
spec 4397 57 4398
+ 128 57
= 0 4436
= 4436 0
+ 113 1
s 4439
+ 128 1
s 4441
= 4442 177
add0 113
law 4444
refl 4440
law 4446
subst 4443 4439 113 4445 4447
addS 113 1
law 4449
subst 4438 4440 2548 4448 4450
refl 4434
law 4452
subst 4437 4434 2548 4451 4453
subst 4433 4434 351 4435 4454
refl 2549
law 4456
subst 4432 2548 351 4455 4457
subst 4371 352 4385 4431 4458
subst 4371 4385 4386 4419 4459
subst 4380 177 8 4384 4460
subst 4371 136 20 4379 4461
mp 2653 4369 4462
intro 4463
mp 4368 308 4464
intro 4465
gen 4466
mp 180 4364 4467
intro 4468
dne 4469
mp 2656 308 4470
intro 4471
= 113 114
subst 4287 0 1 308 4299
= 0 4439
+ 20 1
add0 20
law 4477
refl 4476
law 4479
subst 4475 4476 20 4478 4480
subst 4473 1 0 4474 4481
subst 853 28 8 308 4482
mp 40 308 4483
intro 4484
dne 4485
mp 2656 308 4486
intro 4487
mp 176 4472 4488
intro 4489
dne 4490
mp 2656 308 4491
intro 4492
gen 4493
mp 108 308 4494
intro 4495
dne 4496
intro 4497
intro 4498
gen 4499
gen 4500
mp 200 4362 4501
intro 4502
= 11 160
imp 4504 95
all 4505
imp 4506 95
imp 225 4507
all 4508
imp 190 4509
all 4510
imp 103 95
imp 4512 1938
all 4513
ind 190
spec 103 0 308
mp 103 308 4516
intro 4517
dne 4518
intro 4519
gen 4520
mp 4514 4515 4521
= 28 2548
imp 4523 95
all 4524
imp 4525 95
= 11 4329
imp 4527 95
all 4528
imp 4529 95
spec 167 0 308
spec 166 20 4531
= 129 8
imp 4533 95
all 4534
imp 4535 95
imp 4536 95
= 11 128
imp 4538 95
all 4539
imp 4540 95
imp 4537 4541
spec 4542 0 308
= 4330 9
imp 4544 95
all 4545
imp 4546 95
imp 4536 4547
spec 167 20 308
spec 4548 0 4549
mp 122 4550 308
subst 4338 177 8 4384 4551
mp 2656 308 4552
intro 4553
mp 4291 4543 4554
mp 1928 4532 4555
subst 4530 177 8 4384 4556
mp 4526 308 4557
intro 4558
gen 4559
mp 180 4364 4560
intro 4561
dne 4562
mp 4507 308 4563
intro 4564
= 11 2548
imp 4566 95
all 4567
imp 4568 95
spec 103 9 308
subst 4569 1 0 4474 4570
mp 4507 308 4571
intro 4572
mp 176 4565 4573
intro 4574
dne 4575
intro 4576
gen 4577
intro 4578
gen 4579
mp 4511 4522 4580
mp 191 4503 4581
intro 4582
= 177 1
imp 4584 95
= 9 177
imp 4586 95
all 4587
imp 4588 95
imp 4585 4589
imp 182 4590
all 4591
imp 1276 95
= 1 177
imp 4594 95
all 4595
imp 4596 95
imp 4593 4597
ind 182
mp 1276 308 1282
intro 4600
dne 4601
intro 4602
mp 4598 4599 4603
= 177 177
spec 4587 0 308
mp 4605 4606 2766
intro 4607
intro 4608
intro 4609
gen 4610
mp 4592 4604 4611
mp 183 4583 4612
intro 4613
nz 0
law 4615
+ 8 177
= 4617 878
+ 0 9
= 4619 2
= 9 1
imp 4620 4621
+ 0 160
= 4623 16
imp 4624 2699
all 4625
spec 49 177 308
spec 4626 1 4627
spec 4622 8 4628
+ 20 9
= 4630 0
+ 160 8
= 4632 0
= 0 4476
refl 878
law 4635
subst 4634 878 8 880 4636
subst 4633 8 878 4637 308
+ 57 16
= 0 4632
+ 341 8
= 4641 0
+ 57 21
= 4643 239
= 28 45
spec 18 8 308
spec 4645 0 4646
refl 4425
law 4648
subst 4644 11 16 4647 4649
+ 57 28
= 346 4651
spec 4427 8 4428
spec 4652 0 4653
subst 4642 4425 4639 4650 4654
= 4632 16
spec 4645 57 4646
+ 20 57
= 0 4658
= 4658 0
s 4476
= 4661 177
refl 4239
law 4663
subst 4662 878 8 880 4664
addS 8 1
law 4666
subst 4660 4239 9 4665 4667
refl 4235
law 4669
subst 4659 4235 9 4668 4670
subst 2582 4235 317 4657 4671
refl 10
law 4673
subst 4656 9 317 4672 4674
subst 4633 2617 4639 4655 4675
subst 4640 10 4639 4676 4674
+ 8 239
+ 20 317
= 4679 0
+ 20 239
= 4681 4651
+ 113 11
+ 8 114
= 4683 4684
all 4685
spec 37 8 308
spec 4686 57 4687
spec 4682 0 4688
subst 4680 4425 4639 4650 4689
= 4630 28
refl 4617
law 4692
subst 4691 177 239 4250 4693
subst 4631 4678 4639 4690 4694
subst 4631 4639 10 4677 4695
subst 4631 10 878 4638 4696
mp 4618 4629 4697
mp 4584 4616 4698
mp 95 308 4699
intro 4700
gen 4701
mp 171 308 4702
intro 4703
dne 4704
intro 4705
gen 4706
mp 174 4614 4707
intro 4708
= 2549 160
imp 4710 95
all 4711
imp 4712 95
spec 4711 0 308
+ 2548 8
= 4715 177
= 0 136
refl 28
law 4718
subst 4717 28 8 308 4719
subst 4381 8 28 4720 4383
= 4715 0
+ 57 45
s 28
s 136
= 0 4725
= 4725 0
+ 45 57
+ 8 113
+ 4729 57
= 4730 0
+ 0 341
= 4678 4425
spec 37 0 308
spec 36 57 4734
spec 4733 20 4735
+ 0 4658
+ 8 4434
= 4738 11
= 114 4261
spec 18 20 308
spec 4740 57 4741
refl 4737
law 4743
subst 4739 4658 341 4742 4744
+ 4729 0
= 4746 4684
spec 26 0 308
spec 25 20 4748
spec 4747 57 4749
subst 4731 4737 4732 4745 4750
subst 4731 4732 4723 4736 4751
s 45
= 0 4730
+ 45 1
s 4755
+ 4729 1
s 4757
= 4758 177
add0 45
law 4760
refl 4756
law 4762
subst 4759 4755 45 4761 4763
addS 45 1
law 4765
subst 4731 4756 4753 4764 4766
refl 4728
law 4768
subst 4754 4728 4753 4767 4769
= 4725 177
spec 4740 0 4741
refl 4724
law 4773
subst 4771 28 45 4772 4774
subst 4727 4753 4728 4770 4775
subst 4727 4728 4723 4752 4776
subst 4726 4724 4723 4777 4774
+ 351 8
= 4779 0
+ 57 136
= 4781 239
refl 4651
law 4783
subst 4782 28 45 4772 4784
= 352 4393
spec 4427 20 4428
spec 4786 0 4787
subst 4780 4651 4723 4785 4788
= 4715 16
= 2548 0
= 0 4434
= 4434 0
= 4440 177
refl 4661
law 4795
subst 4794 4476 20 4478 4796
addS 20 1
law 4798
subst 4793 4661 160 4797 4799
refl 4658
law 4801
subst 4792 4658 160 4800 4802
subst 4791 4658 341 4742 4803
refl 161
law 4805
subst 4790 160 341 4804 4806
subst 4722 346 4723 4789 4807
subst 4722 4723 4724 4778 4808
subst 4716 28 8 4721 4809
mp 162 4714 4810
intro 4811
mp 4713 308 4812
intro 4813
gen 4814
mp 108 308 4815
intro 4816
dne 4817
intro 4818
gen 4819
gen 4820
mp 168 4709 4821
intro 4822
+ 281 0
= 4824 147
imp 4825 95
all 4826
imp 4827 95
+ 3806 0
= 4829 281
imp 4830 95
all 4831
imp 4832 95
* 8 113
+ 4834 283
+ 281 4835
= 4836 147
spec 4831 4835 308
* 20 128
+ 4839 70
+ 3806 4840
= 4841 3998
+ 250 8
= 0 250
+ 249 20
= 0 4845
refl 4843
law 4847
subst 4846 4843 128 308 4848
refl 128
law 4850
subst 4844 128 4843 4849 4851
* 4845 8
+ 4839 4853
+ 3806 4854
* 4845 0
= 4855 4856
= 0 4394
refl 114
law 4859
subst 4858 114 20 308 4860
subst 4372 20 114 4861 4378
= 4855 0
+ 4834 3824
+ 3846 4864
+ 70 4865
* 4843 114
* 4845 4394
= 0 4868
= 4868 0
+ 8 250
* 4871 4261
+ 20 249
+ 8 128
* 4873 4874
= 4875 0
+ 70 4834
+ 3846 3824
+ 4877 4878
+ 3992 4839
* 128 249
+ 3848 4881
+ 4880 4882
= 4883 0
+ 4834 4878
+ 70 4885
+ 4839 4882
+ 3992 4887
+ 3992 0
= 4888 4889
+ 4839 4079
+ 4839 0
+ 3848 4892
= 4891 4893
+ 3824 11
+ 3824 0
+ 8 4896
= 4895 4897
all 4898
spec 37 4834 308
spec 4899 3846 4900
spec 4894 3824 4901
refl 4886
law 4903
subst 4890 4885 4865 4902 4904
+ 4880 0
+ 3992 4892
= 4906 4907
+ 3993 8
+ 4909 0
+ 3993 11
= 4910 4911
all 4912
spec 26 70 308
spec 4913 4834 4914
spec 4908 4878 4915
subst 4884 4886 4866 4905 4916
* 8 4261
* 250 4261
+ 4918 4919
* 20 4874
* 249 4874
+ 4921 4922
= 4923 0
+ 4877 4919
+ 4880 4922
= 4926 4906
= 4922 0
+ 257 281
+ 3873 3806
= 4930 0
+ 3846 281
+ 3848 3806
= 4933 4079
refl 4932
law 4935
subst 4934 281 3824 3836 4936
= 4930 3840
refl 4929
law 4939
subst 4938 257 3846 3887 4940
subst 4931 4932 4878 4937 4941
* 249 11
+ 3873 255
= 4943 4944
spec 3963 0 3964
spec 4945 113 4946
subst 4928 4929 4878 4942 4947
refl 4925
law 4949
subst 4927 4919 4878 4948 4950
+ 0 4922
= 4923 4952
= 4921 0
+ 65 4834
+ 75 4839
+ 0 4839
= 4956 4957
spec 2455 0 2456
refl 4955
law 4960
subst 4958 65 70 4959 4961
* 113 11
* 113 0
+ 149 4964
= 4963 4965
all 4966
spec 80 8 308
spec 4967 0 4968
spec 78 113 4969
subst 4954 4955 4877 4962 4970
refl 4920
law 4972
subst 4953 4918 4877 4971 4973
subst 4924 4925 4879 4951 4974
* 4873 0
+ 76 255
= 4976 4977
* 136 0
+ 4964 65
= 4979 4980
all 4981
spec 86 8 308
spec 4982 250 4983
spec 4978 4261 4984
subst 4876 4920 4879 4975 4985
subst 4876 4879 4866 4917 4986
* 4871 114
* 4873 4394
= 4989 4976
refl 4988
law 4991
subst 4990 114 4261 4399 4992
* 0 4394
= 4868 4994
+ 0 249
= 4157 4996
spec 18 250 308
spec 4997 8 4998
refl 4867
law 5000
subst 4995 4843 4871 4999 5001
subst 4870 4988 4872 4993 5002
subst 4870 4872 4866 4987 5003
subst 4869 4867 4866 5004 5001
+ 3846 4834
+ 70 5006
+ 3824 5007
+ 3848 4839
+ 3992 5009
+ 4881 5010
= 5011 0
+ 3824 5006
+ 70 5013
+ 4881 5009
+ 3992 5015
= 5016 4889
= 5015 0
+ 3824 4834
+ 3846 5019
+ 4881 4839
+ 3848 5021
= 5022 4079
+ 4881 0
+ 0 4881
= 5024 5025
spec 18 3824 308
spec 5026 4834 5027
refl 5020
law 5029
subst 5023 5019 4864 5028 5030
+ 4881 4079
+ 3848 5024
= 5032 5033
* 250 3938
+ 5035 11
+ 5035 0
+ 8 5037
= 5036 5038
all 5039
spec 37 3824 308
spec 5040 3846 5041
spec 5034 4834 5042
subst 5018 5020 4865 5031 5043
refl 5014
law 5045
subst 5017 5013 4865 5044 5046
+ 4881 4889
+ 3992 5024
= 5048 5049
spec 5040 70 5041
spec 5050 5006 5051
subst 5012 5014 4866 5047 5052
* 4843 0
+ 4834 5054
+ 3824 5055
+ 4881 4854
= 5057 5024
= 4854 0
+ 70 3846
+ 4834 5060
+ 3992 3848
+ 4839 5062
= 5063 0
+ 4834 3846
+ 70 5065
+ 4839 3848
+ 3992 5067
= 5068 4889
= 4892 4957
spec 18 4834 308
spec 5070 3846 5071
refl 5066
law 5073
subst 5069 5065 5006 5072 5074
+ 4839 4889
= 5076 4907
spec 4899 70 4900
spec 5077 3846 5078
subst 5064 5066 5007 5075 5079
= 4854 4892
= 4853 0
* 4871 0
* 4873 8
= 5084 0
+ 65 257
+ 75 3873
= 5087 0
+ 70 257
+ 3992 3873
= 5090 4889
refl 5089
law 5092
subst 5091 257 3846 3887 5093
+ 0 3873
= 5087 5095
refl 5086
law 5097
subst 5096 65 70 4959 5098
subst 5088 5089 5060 5094 5099
spec 4978 0 4984
subst 5085 5086 5060 5100 5101
= 4853 70
refl 5054
law 5104
subst 5103 4843 4871 4999 5105
subst 5082 5083 5060 5102 5106
refl 5055
law 5108
subst 5081 5054 5060 5107 5109
subst 5059 5061 5007 5080 5110
refl 5056
law 5112
subst 5058 5055 5007 5111 5113
+ 0 4854
= 4855 5115
+ 281 5055
refl 5117
law 5118
subst 5116 281 3824 3836 5119
subst 4863 5056 5008 5114 5120
subst 4863 5008 4866 5053 5121
subst 4863 4866 4867 5005 5122
subst 4857 114 20 4862 5123
subst 4842 4843 128 4852 5124
mp 4837 4838 5125
intro 5126
mp 4833 308 5127
intro 5128
gen 5129
mp 117 308 5130
intro 5131
dne 5132
mp 4828 308 5133
intro 5134
gen 5135
mp 132 308 5136
intro 5137
dne 5138
intro 5139
intro 5140
gen 5141
gen 5142
gen 5143
gen 5144
mp 159 4823 5145
intro 5146
+ 250 113
+ 5148 0
= 5149 134
imp 5150 95
all 5151
imp 5152 95
+ 249 128
+ 5154 0
= 5155 5148
imp 5156 95
all 5157
imp 5158 95
+ 5148 11
= 5160 134
spec 5157 11 308
+ 5154 21
= 5163 4261
+ 4845 0
= 5163 5165
= 5163 0
+ 113 250
+ 8 5168
+ 0 5169
+ 4843 114
+ 4845 4394
= 0 5172
= 5172 0
+ 4871 4261
+ 4873 4874
= 5176 0
+ 0 5168
+ 8 5178
spec 4686 0 4687
spec 35 5168 5180
+ 250 4261
+ 8 5182
+ 249 4874
+ 20 5184
= 5185 28
= 5184 0
+ 0 5148
+ 8 5154
= 5189 11
spec 4997 113 4998
refl 5188
law 5192
subst 5190 5148 5168 5191 5193
+ 3938 11
+ 8 4107
= 5195 5196
all 5197
spec 37 250 308
spec 5198 0 5199
spec 4159 113 5200
subst 5187 5188 5178 5194 5201
refl 5183
law 5203
subst 5186 5182 5178 5202 5204
+ 4873 0
+ 20 4157
= 5206 5207
+ 136 0
= 5209 4683
all 5210
spec 26 8 308
spec 5211 250 5212
spec 5208 4261 5213
subst 5177 5183 5179 5205 5214
subst 5177 5179 5170 5181 5215
+ 4871 114
+ 4873 4394
= 5218 5206
refl 5217
law 5220
subst 5219 114 4261 4399 5221
+ 0 4394
= 5172 5223
refl 5171
law 5225
subst 5224 4843 4871 4999 5226
subst 5174 5217 5175 5222 5227
subst 5174 5175 5170 5216 5228
subst 5173 5171 5170 5229 5226
+ 5168 16
+ 128 249
+ 5232 4255
= 5233 0
+ 0 4871
+ 113 5235
+ 8 4873
+ 128 5237
= 5238 0
+ 113 4871
+ 0 5240
+ 128 4873
+ 8 5242
= 5243 11
+ 128 28
+ 20 129
= 5245 5246
spec 4409 8 4410
spec 5247 250 5248
refl 5241
law 5250
subst 5244 5240 5169 5249 5251
+ 128 11
+ 8 129
= 5253 5254
spec 4409 0 4410
spec 5255 4871 5256
subst 5239 5241 5170 5252 5257
+ 250 16
+ 113 5259
+ 249 4255
+ 128 5261
= 5262 129
= 5261 0
+ 0 4843
+ 8 4845
= 5266 11
refl 5265
law 5268
subst 5267 4843 4871 4999 5269
spec 4159 8 5200
subst 5264 5265 5235 5270 5271
refl 5260
law 5273
subst 5263 5259 5235 5272 5274
+ 5232 0
+ 128 4157
= 5276 5277
+ 4843 0
= 5279 4406
all 5280
spec 26 113 308
spec 5281 250 5282
spec 5278 16 5283
subst 5234 5260 5236 5275 5284
subst 5234 5236 5170 5258 5285
+ 5168 11
+ 5232 21
= 5288 5276
refl 5287
law 5290
subst 5289 11 16 4647 5291
+ 0 21
= 5163 5293
refl 5160
law 5295
subst 5294 5148 5168 5191 5296
subst 5167 5287 5231 5292 5297
subst 5167 5231 5170 5286 5298
subst 5167 5170 5171 5230 5299
subst 5166 114 20 4862 5300
subst 5164 4843 128 4852 5301
mp 5161 5162 5302
intro 5303
mp 5159 308 5304
intro 5305
gen 5306
mp 117 308 5307
intro 5308
dne 5309
mp 5153 308 5310
intro 5311
gen 5312
mp 132 308 5313
intro 5314
dne 5315
intro 5316
intro 5317
gen 5318
gen 5319
gen 5320
gen 5321
mp 146 5147 5322
intro 5323
= 129 20
imp 5325 95
all 5326
imp 5327 95
= 5253 20
spec 3743 11 308
+ 250 21
= 5331 0
= 5331 16
= 0 128
+ 250 20
= 0 5335
refl 4394
law 5337
subst 5336 4394 113 308 5338
refl 113
law 5340
subst 5334 113 4394 5339 5341
+ 0 4874
+ 4394 0
+ 5335 8
= 0 5345
= 5345 0
+ 4874 0
+ 20 250
+ 5349 8
= 5350 0
+ 8 3969
spec 35 128 5180
+ 20 4843
= 5354 28
spec 4060 0 4061
refl 5254
law 5357
subst 5355 129 3969 5356 5358
+ 5349 0
+ 20 3741
= 5360 5361
spec 5211 128 5212
spec 5362 0 5363
subst 5351 5254 5352 5359 5364
subst 5351 5352 5343 5353 5365
= 5345 16
spec 4060 8 4061
refl 5344
law 5369
subst 5367 4394 4874 5368 5370
subst 5347 5348 5343 5366 5371
subst 5346 5344 5343 5372 5370
+ 128 16
+ 250 4255
= 5375 0
+ 8 5335
= 5377 11
refl 5223
law 5379
subst 5378 4394 4874 5368 5380
spec 4160 0 4161
spec 4408 8 5382
subst 5376 5223 5343 5381 5383
= 5331 3741
refl 5253
law 5386
subst 5385 11 16 4647 5387
subst 5332 5374 5343 5384 5388
subst 5332 5343 5344 5373 5389
subst 5333 4394 113 5342 5390
subst 5332 114 20 4862 5391
mp 5329 5330 5392
intro 5393
mp 3745 308 5394
intro 5395
gen 5396
mp 117 308 5397
intro 5398
dne 5399
mp 5328 308 5400
intro 5401
gen 5402
mp 117 308 5403
intro 5404
dne 5405
intro 5406
intro 5407
gen 5408
gen 5409
gen 5410
mp 127 5324 5411
intro 5412
= 878 0
spec 107 1 308
= 4476 0
subst 5416 8 0 308 880
mp 5414 5415 5417
intro 5418
intro 5419
gen 5420
gen 5421
mp 112 5413 5422
intro 5423
spec 101 0 308
mp 6 5425 4217
intro 5426
gen 5427
mp 104 5424 5428
intro 5429
spec 96 1 308
mp 3 5431 906
intro 5432
gen 5433
mp 99 5430 5434
intro 5435
* 75 177
* 8 177
* 20 5438
= 5437 5439
imp 90 5440
all 5441
* 65 1
* 8 51
= 5443 5444
ind 90
* 75 1
= 5447 0
* 8 1
* 20 1
= 5450 76
= 0 5449
mul0 0
law 5453
refl 51
law 5455
subst 5452 51 1 5454 5456
refl 5449
law 5458
subst 5451 1 51 5457 5459
= 0 5450
mul0 8
law 5462
subst 5461 5449 1 5463 5459
subst 1271 5449 5444 5460 5464
mul0 65
law 5466
subst 5448 1 5444 5465 5467
mp 5445 5446 5468
* 271 9
= 5470 0
+ 88 75
* 271 8
+ 5473 271
= 5474 0
+ 89 75
* 113 75
+ 5477 271
= 5478 0
+ 65 8
* 20 5480
+ 75 20
* 113 5482
= 5483 4964
* 20 9
= 0 5485
mulS 8 0
law 5487
refl 5438
law 5489
subst 5486 5438 5480 5488 5490
refl 5481
law 5492
subst 5484 5480 5438 5491 5493
= 0 5483
+ 75 0
* 113 5496
+ 5477 4964
= 5497 5498
* 128 11
+ 2514 283
= 5500 5501
all 5502
spec 80 20 308
spec 5503 65 5504
spec 5499 8 5505
subst 5495 5481 5476 5506 5493
subst 5479 5481 5439 5494 5507
+ 0 271
= 5474 5509
refl 5472
law 5511
subst 5510 88 89 308 5512
subst 5475 5476 5439 5508 5513
mulS 75 0
law 5515
subst 5471 5472 5439 5514 5516
intro 5517
gen 5518
mp 5442 5469 5519
gen 5520
gen 5521
mp 93 5436 5522
intro 5523
* 231 8
= 5525 0
* 0 21
* 8 231
= 5528 0
+ 2454 70
+ 4834 3992
= 5531 0
+ 76 70
+ 149 3992
= 5534 3811
spec 72 0 308
spec 71 8 5536
refl 5533
law 5538
subst 5535 70 65 5537 5539
+ 0 3992
= 5531 5541
spec 71 20 5536
refl 5530
law 5544
subst 5542 2454 76 5543 5545
subst 5532 5533 83 5540 5546
* 8 114
+ 4834 65
= 5548 5549
spec 80 0 308
spec 79 20 5551
spec 5550 8 5552
subst 5529 5530 83 5547 5553
* 231 0
* 0 231
= 5555 5556
spec 72 21 308
spec 5557 0 5558
subst 5526 5527 83 5554 5559
gen 5560
gen 5561
gen 5562
mp 87 5524 5563
intro 5564
* 20 4617
* 20 177
+ 75 5567
= 5566 5568
imp 78 5569
all 5570
* 8 2
+ 65 5449
= 5572 5573
ind 78
* 20 878
= 5576 0
= 75 0
+ 65 1
+ 75 1
= 5580 5496
refl 5579
law 5582
subst 5581 1 5449 5464 5583
= 0 5580
add0 65
law 5586
subst 5585 5579 65 5587 5583
subst 5578 5579 5573 5584 5588
= 5576 76
refl 5572
law 5591
subst 5590 2 0 906 5592
subst 5577 65 5573 5589 5593
mp 5574 5575 5594
* 113 4630
= 5596 0
* 20 12
s 21
* 113 5599
= 5600 0
+ 74 20
* 113 21
+ 5603 113
= 5604 0
+ 77 20
+ 271 149
+ 5607 113
= 5608 0
+ 76 20
+ 75 5610
+ 149 113
+ 271 5612
+ 271 0
= 5613 5614
* 113 9
= 0 5616
mulS 20 0
law 5618
refl 5567
law 5620
subst 5617 5567 5610 5619 5621
refl 5611
law 5623
subst 5615 5610 5567 5622 5624
+ 5607 0
+ 271 3811
= 5626 5627
+ 3990 8
+ 5629 0
+ 3990 11
= 5630 5631
all 5632
spec 26 75 308
spec 5633 76 5634
spec 5628 20 5635
subst 5609 5611 5568 5625 5636
= 5604 4261
refl 5602
law 5639
subst 5638 74 77 308 5640
subst 5605 5606 5568 5637 5641
mulS 20 11
law 5643
subst 5601 5602 5568 5642 5644
= 5596 4964
addS 8 0
law 5647
refl 5566
law 5649
subst 5646 4617 12 5648 5650
subst 5597 5598 5568 5645 5651
intro 5652
gen 5653
mp 5571 5595 5654
gen 5655
gen 5656
mp 81 5565 5657
intro 5658
* 177 8
= 5438 5660
imp 71 5661
all 5662
= 51 54
ind 71
= 5449 0
= 0 444
refl 54
law 5668
subst 5667 54 1 892 5669
subst 5666 1 54 5670 5454
mp 5664 5665 5671
= 5485 0
= 5482 0
+ 70 8
* 9 20
= 0 5676
spec 68 0 308
spec 67 8 5678
refl 5660
law 5680
subst 5677 5660 5675 5679 5681
= 5482 45
refl 5480
law 5684
subst 5683 65 70 308 5685
subst 5674 5675 5660 5682 5686
subst 5673 5480 5660 5687 5488
intro 5688
gen 5689
mp 5663 5672 5690
gen 5691
mp 73 5659 5692
intro 5693
* 9 177
+ 5438 177
= 5695 5696
imp 67 5697
all 5698
* 177 1
+ 51 1
= 5700 5701
ind 67
* 9 1
= 5704 0
+ 5449 1
= 0 5706
add0 51
law 5708
refl 5701
law 5710
subst 5707 5701 51 5709 5711
subst 1271 51 5701 5712 5457
mul0 177
law 5714
subst 5705 1 5701 5713 5715
mp 5702 5703 5716
* 160 9
= 5718 0
+ 64 9
* 160 8
+ 5721 160
= 5722 0
+ 66 9
+ 75 8
+ 5725 160
= 5726 0
+ 66 8
s 5728
+ 5725 20
s 5730
= 5731 0
+ 5480 0
s 5733
+ 5482 8
s 5735
= 5736 0
+ 5480 177
+ 5482 9
= 5739 4619
refl 5738
law 5741
subst 5740 5480 5438 5491 5742
= 0 5739
addS 5480 0
law 5745
subst 5744 5738 5734 5746 5742
subst 5737 5738 5696 5743 5747
= 5731 177
+ 5725 0
+ 5496 8
= 5750 5751
+ 271 8
+ 5753 0
+ 5614 8
= 5754 5755
all 5756
spec 32 65 308
spec 5757 0 5758
spec 5752 8 5759
refl 5729
law 5761
subst 5749 5728 5733 5760 5762
subst 5732 5734 5696 5748 5763
addS 66 8
law 5765
subst 5727 5729 5696 5764 5766
= 5722 4623
refl 5720
law 5769
subst 5768 64 66 308 5770
subst 5723 5724 5696 5767 5771
mulS 9 0
law 5773
subst 5719 5720 5696 5772 5774
intro 5775
gen 5776
mp 5699 5717 5777
gen 5778
mp 69 5694 5779
intro 5780
* 57 177
= 5782 177
imp 62 5783
all 5784
ind 62
mul0 57
law 5787
mp 2086 5786 5788
* 57 9
= 5790 0
= 1526 0
s 815
s 750
= 5794 0
s 61
s 600
= 5797 177
refl 5796
law 5799
subst 5798 61 0 308 5800
= 5794 177
add0 61
law 5803
refl 5793
law 5805
subst 5802 815 61 5804 5806
subst 5795 5796 177 5801 5807
addS 61 1
law 5809
subst 5792 5793 177 5808 5810
mulS 57 0
law 5812
subst 5791 1573 177 5811 5813
intro 5814
gen 5815
mp 5785 5789 5816
mp 63 5781 5817
intro 5818
* 8 57
= 5820 0
+ 51 0
+ 5449 8
= 5823 0
= 5823 16
refl 5822
law 5826
subst 5825 51 1 5454 5827
subst 5824 5 0 4217 5828
mulS 0 1
law 5830
subst 5821 5822 0 5829 5831
gen 5832
mp 60 5819 5833
intro 5834
* 1 177
= 5836 1
imp 55 5837
all 5838
ind 55
mul0 1
law 5841
mp 3567 5840 5842
* 1 9
= 5844 0
= 627 0
add0 54
law 5847
subst 5846 54 1 308 5848
mulS 1 0
law 5850
subst 5845 702 1 5849 5851
intro 5852
gen 5853
mp 5839 5843 5854
mp 56 5835 5855
intro 5856
gen 5454
mp 53 5857 5858
intro 5859
= 114 28
= 113 20
imp 5861 5862
= 129 11
= 128 8
imp 5864 5865
all 5866
spec 43 20 308
spec 5867 8 5868
spec 5863 0 5869
= 136 0
= 4729 0
spec 17 8 4233
subst 5872 16 11 5873 308
subst 5871 45 11 5874 4772
mp 39 5870 5875
intro 5876
gen 5877
gen 5878
gen 5879
mp 50 5860 5880
intro 5881
+ 20 177
= 5883 4617
imp 5884 40
imp 41 5885
all 5886
= 878 2
imp 5888 105
ind 41
subst 5416 2 0 906 308
subst 230 878 0 5891 4637
intro 5892
mp 5889 5890 5893
= 4724 12
inj 28 11
law 5896
+ 113 9
= 5898 0
subst 5899 4617 12 5648 308
= 0 5898
addS 20 0
law 5902
refl 5883
law 5904
subst 5901 5883 4724 5903 5905
subst 4727 5883 12 5900 5906
mp 5895 5897 5907
mp 39 308 5908
intro 5909
intro 5910
gen 5911
mp 5887 5894 5912
gen 5913
gen 5914
mp 44 5882 5915
intro 5916
+ 113 21
= 5918 0
+ 231 8
= 5920 0
+ 4255 0
+ 4256 0
+ 20 114
= 5923 5924
spec 5211 20 5212
spec 5925 0 5926
= 5920 16
spec 4740 8 4741
refl 22
law 5930
subst 5928 21 4255 5929 5931
subst 5921 5922 34 5927 5932
= 0 5920
+ 113 28
= 1896 5935
= 5344 5253
all 5937
spec 26 20 308
spec 5938 8 5939
spec 5936 0 5940
subst 5934 22 23 5941 5931
subst 5919 22 34 5933 5942
gen 5943
gen 5944
gen 5945
mp 38 5917 5946
intro 5947
+ 20 16
+ 136 20
= 0 5950
spec 5938 0 5939
spec 5210 8 5952
refl 29
law 5954
subst 5951 29 5949 5953 5955
= 5918 114
refl 23
law 5958
subst 5957 11 16 4647 5959
subst 5919 5949 29 5956 5960
subst 5921 23 29 5961 5941
gen 5962
gen 5963
gen 5964
mp 33 5948 5965
intro 5966
+ 21 177
+ 20 4617
= 5968 5969
imp 24 5970
all 5971
+ 11 1
+ 8 2
= 5973 5974
ind 24
+ 21 1
= 5977 0
= 21 28
= 0 878
refl 2
law 5981
subst 5980 2 0 906 5982
refl 11
law 5984
subst 5979 0 2 5983 5985
add0 11
law 5987
subst 5978 11 5974 5986 5988
mp 5975 5976 5989
+ 231 9
= 5991 0
s 22
s 5920
= 5994 0
s 23
s 5918
= 5997 0
+ 20 12
+ 113 5599
= 6000 114
= 0 4630
subst 6002 4617 12 5648 4693
refl 5999
law 6004
subst 6001 12 4617 6003 6005
= 0 6000
addS 20 11
law 6008
subst 6007 5999 5996 6009 6005
subst 5998 5999 5969 6006 6010
= 5994 177
refl 5993
law 6013
subst 6012 22 23 308 6014
subst 5995 5996 5969 6011 6015
addS 21 0
law 6017
subst 5992 5993 5969 6016 6018
intro 6019
gen 6020
mp 5972 5990 6021
gen 6022
gen 6023
mp 27 5967 6024
intro 6025
+ 177 8
= 4617 6027
imp 17 6028
all 6029
= 2 5
ind 17
= 0 373
refl 5
law 6034
subst 6033 5 0 4217 6035
subst 5414 0 5 6036 906
mp 6031 6032 6037
= 5599 0
s 16
+ 9 20
= 0 6041
spec 14 0 308
spec 13 8 6043
refl 6027
law 6045
subst 6042 6027 6040 6044 6046
= 5599 177
refl 12
law 6049
subst 6048 11 16 308 6050
subst 6039 6040 6027 6047 6051
subst 4631 12 6027 6052 5648
intro 6053
gen 6054
mp 6030 6038 6055
gen 6056
mp 19 6026 6057
intro 6058
+ 9 177
s 4617
= 6060 6061
imp 13 6062
all 6063
+ 177 1
= 6065 4238
ind 13
+ 9 1
= 6068 0
subst 4586 0 2 5983 2766
add0 177
law 6071
subst 6069 177 4238 6070 6072
mp 6066 6067 6073
+ 160 9
= 6075 0
s 10
s 4632
= 6078 0
s 12
s 5599
= 6081 177
refl 6080
law 6083
subst 6082 12 4617 6003 6084
= 6078 177
refl 6077
law 6087
subst 6086 10 12 308 6088
subst 6079 6080 6061 6085 6089
addS 9 0
law 6091
subst 6076 6077 6061 6090 6092
intro 6093
gen 6094
mp 6064 6074 6095
gen 6096
mp 15 6059 6097
intro 6098
+ 1 177
= 6100 177
imp 6 6101
all 6102
ind 6
mp 701 6104 912
+ 1 9
= 6106 0
= 374 177
refl 429
law 6109
subst 6108 5 0 308 6110
addS 1 0
law 6112
subst 6107 429 177 6111 6113
intro 6114
gen 6115
mp 6103 6105 6116
mp 7 6099 6117
intro 6118
gen 906
mp 4 6119 6120"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 16 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False) → (((((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → (((n0 = 0) → ((n1 = 0) → False)) → False)) → (((((n0 = 0) → ((n1 = 0) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0))) → ((((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → ((n0 = 0) ∧ (n1 = 0))) ∧ (((n0 = 0) ∧ (n1 = 0)) → ((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0)))))) :=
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
