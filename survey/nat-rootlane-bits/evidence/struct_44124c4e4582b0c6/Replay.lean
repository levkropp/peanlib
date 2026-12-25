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
= 24 1
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
* 5 2
s 48
+ 49 3
s 23
* 51 31
s 52
= 50 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 48
= 38 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
imp 47 66
imp 28 67
all 68
all 69
v n5
s 71
+ 72 3
* 2 5
s 74
= 73 75
imp 76 9
all 77
imp 78 9
* 3 75
+ 80 71
= 13 81
imp 82 9
all 83
imp 84 9
imp 85 9
imp 79 86
imp 87 9
imp 88 9
imp 70 89
imp 90 9
imp 91 9
imp 22 92
imp 93 9
imp 94 9
all 95
imp 96 9
imp 97 9
all 98
imp 99 9
= 13 0
= 5 0
imp 101 102
+ 1 3
= 104 31
imp 105 9
all 106
imp 107 9
= 30 38
imp 109 9
all 110
imp 111 9
* 31 13
+ 113 3
= 114 38
imp 115 9
imp 112 116
imp 117 9
imp 118 9
all 119
imp 120 9
imp 108 121
imp 122 9
imp 103 123
imp 124 9
= 2 0
= 3 0
imp 126 127
= 104 2
imp 129 9
all 130
imp 131 9
= 30 2
imp 133 9
all 134
imp 135 9
+ 74 3
= 137 38
imp 138 9
imp 136 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 132 144
imp 145 9
imp 128 146
imp 147 9
= 5 3
imp 148 149
imp 125 150
imp 100 151
all 152
all 153
all 154
all 155"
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
+ 253 1
= 254 232
imp 255 89
all 256
imp 257 89
* 127 112
+ 259 17
= 260 232
imp 261 89
imp 258 262
imp 263 89
= 7 232
imp 265 89
all 266
imp 267 89
* 127 5
+ 269 1
= 270 232
imp 271 89
imp 268 272
imp 273 89
= 112 5
= 17 1
imp 276 89
imp 275 277
imp 278 89
imp 274 279
imp 264 280
all 281
all 282
all 283
all 284
all 285
all 286
= 17 0
= 5 0
imp 288 289
= 216 112
imp 291 89
all 292
imp 293 89
= 7 127
imp 295 89
all 296
imp 297 89
* 112 17
+ 299 1
= 300 127
imp 301 89
imp 298 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 294 307
imp 308 89
imp 290 309
imp 310 89
imp 288 191
+ 148 1
= 313 127
imp 314 89
imp 298 315
imp 316 89
imp 317 89
all 318
imp 319 89
imp 294 320
imp 321 89
imp 312 322
imp 323 89
imp 324 104
imp 311 325
all 326
all 327
all 328
all 329
= 169 253
imp 331 89
all 332
imp 333 89
* 253 1
+ 335 17
= 336 127
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
= 7 253
imp 344 89
all 345
imp 346 89
+ 335 5
= 348 127
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 355 104
imp 343 356
all 357
all 358
all 359
all 360
* 168 112
s 362
= 7 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 5
= 127 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
* 363 1
+ 377 5
= 378 127
imp 379 89
all 380
imp 381 89
imp 382 89
imp 367 383
imp 384 89
imp 376 385
all 386
all 387
all 388
all 389
* 253 127
s 391
= 169 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 17
= 232 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
= 7 392
imp 406 89
all 407
imp 408 89
+ 397 5
= 232 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 409 415
imp 416 89
imp 417 104
imp 405 418
all 419
all 420
all 421
all 422
all 423
s 51
+ 425 1
* 51 5
s 427
= 426 428
imp 429 89
all 430
imp 431 89
* 1 428
+ 433 51
= 17 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 432 439
imp 440 89
= 169 0
imp 442 89
all 443
imp 444 89
v n6
* 5 446
s 447
+ 448 1
s 168
* 450 112
s 451
= 449 452
imp 453 89
all 454
imp 455 89
* 1 452
+ 457 447
= 127 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 456 463
imp 464 89
imp 376 465
imp 445 466
all 467
all 468
= 254 428
imp 470 89
all 471
imp 472 89
+ 433 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 473 479
imp 480 89
imp 481 89
imp 469 482
imp 483 89
imp 484 89
imp 441 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
= 1 51
imp 493 494
all 495
all 496
= 216 6
imp 498 89
all 499
imp 500 89
all 501
= 348 17
imp 503 89
all 504
imp 505 89
imp 506 89
imp 347 507
imp 508 89
imp 509 89
all 510
imp 511 89
all 512
all 513
imp 385 376
all 515
all 516
all 517
all 518
imp 376 89
all 520
imp 521 89
all 522
all 523
all 524
s 446
= 169 526
imp 527 89
all 528
imp 529 89
v n7
* 5 531
s 532
+ 533 1
= 534 452
imp 535 89
all 536
imp 537 89
+ 457 532
= 127 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 538 544
imp 545 89
imp 376 546
imp 530 547
all 548
all 549
s 230
* 551 5
s 552
= 254 553
imp 554 89
all 555
imp 556 89
* 1 553
+ 558 112
= 17 559
imp 560 89
all 561
imp 562 89
imp 563 89
imp 557 564
imp 565 89
imp 566 89
imp 550 567
imp 568 89
imp 569 89
imp 441 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
= 169 531
imp 579 89
all 580
imp 581 89
v n8
* 5 583
s 584
+ 585 1
= 586 452
imp 587 89
all 588
imp 589 89
+ 457 584
= 127 591
imp 592 89
all 593
imp 594 89
imp 595 89
imp 590 596
imp 597 89
imp 376 598
imp 582 599
all 600
all 601
* 233 5
s 603
= 254 604
imp 605 89
all 606
imp 607 89
* 1 604
+ 609 112
= 17 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 608 615
imp 616 89
imp 617 89
imp 602 618
imp 619 89
imp 620 89
imp 441 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
* 1 112
= 5 630
imp 631 89
imp 629 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 578 637
all 638
all 639
all 640
= 231 604
imp 642 89
all 643
imp 644 89
+ 609 127
= 17 646
imp 647 89
all 648
imp 649 89
imp 650 89
imp 645 651
imp 652 89
imp 653 89
imp 602 654
imp 655 89
imp 656 89
imp 441 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 629 104
imp 665 666
all 667
all 668
all 669
all 670
= 216 17
imp 672 89
all 673
imp 674 89
= 216 69
imp 676 89
all 677
imp 678 89
imp 220 679
imp 675 680
all 681
all 682
* 112 1
= 684 17
imp 685 89
all 686
imp 687 89
= 684 69
imp 689 89
all 690
imp 691 89
imp 688 692
all 693
all 694
all 695
imp 173 108
all 697
all 698
= 25 69
imp 700 89
all 701
imp 702 89
imp 220 703
all 704
all 705
= 8 112
imp 707 89
all 708
imp 709 89
= 59 17
imp 711 89
all 712
imp 713 89
imp 710 714
imp 220 715
all 716
imp 121 89
imp 717 718
imp 719 89
imp 720 89
imp 220 721
imp 722 89
imp 723 89
all 724
imp 725 89
all 726
all 727
* 5 5
* 5 729
s 730
= 58 731
imp 732 89
all 733
imp 734 89
imp 220 735
all 736
* 299 59
* 148 70
= 738 739
all 740
all 741
all 742
all 743
= 216 127
imp 745 89
all 746
imp 747 89
= 8 127
imp 749 89
all 750
imp 751 89
= 59 232
imp 753 89
all 754
imp 755 89
imp 752 756
imp 220 757
all 758
= 25 112
imp 760 89
all 761
imp 762 89
* 168 232
s 764
* 765 5
* 253 232
s 767
* 768 1
s 769
= 766 770
imp 771 89
all 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 226 777
imp 763 778
imp 759 779
imp 748 780
all 781
all 782
all 783
all 784
s 70
* 5 786
+ 787 1
* 17 788
s 789
s 69
* 791 786
= 790 792
all 793
all 794
all 795
= 59 112
imp 797 89
all 798
imp 799 89
imp 204 800
imp 220 801
all 802
= 7 112
imp 804 89
all 805
imp 806 89
* 6 127
s 808
* 809 1
* 392 17
s 811
= 810 812
imp 813 89
all 814
imp 815 89
imp 807 816
all 817
imp 818 89
all 819
imp 820 89
imp 803 821
imp 675 822
all 823
all 824
s 335
+ 299 5
* 826 827
+ 17 828
* 1 827
+ 830 17
* 831 253
+ 832 5
= 829 833
all 834
all 835
all 836
all 837
* 392 1
= 839 5
imp 840 89
all 841
imp 842 89
+ 232 5
= 844 398
imp 845 89
all 846
imp 847 89
imp 848 89
imp 396 849
imp 850 89
imp 843 851
imp 405 852
all 853
all 854
all 855
all 856
all 857
= 59 127
imp 859 89
all 860
imp 861 89
imp 710 862
imp 220 863
all 864
= 5 398
imp 866 89
all 867
imp 868 89
imp 869 89
imp 396 870
imp 871 89
= 169 232
imp 873 89
all 874
imp 875 89
* 168 446
s 877
= 7 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 5
= 531 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 112 884
imp 892 89
all 893
imp 894 89
imp 895 89
imp 882 896
imp 897 89
imp 891 898
imp 876 899
all 900
all 901
imp 902 89
imp 872 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 710 908
imp 865 909
imp 294 910
all 911
all 912
all 913
all 914
imp 376 752
all 916
all 917
all 918
all 919
= 128 5
imp 921 89
all 922
imp 923 89
* 168 127
s 925
= 7 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 5
= 112 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 891 939
imp 876 940
all 941
all 942
imp 943 89
all 944
imp 945 89
imp 924 946
imp 717 947
imp 220 948
all 949
all 950
all 951
all 952
s 238
= 254 954
imp 955 89
all 956
imp 957 89
* 1 954
+ 959 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
= 169 446
imp 968 89
all 969
imp 970 89
* 168 531
s 972
= 7 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 5
= 583 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 376
imp 971 987
all 988
all 989
imp 990 89
imp 967 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
all 999
all 1000
all 1001
all 1002
* 168 583
s 1004
= 7 1005
imp 1006 89
all 1007
imp 1008 89
v n9
* 1 1005
+ 1011 5
= 1010 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1009 1017
imp 1018 89
imp 1019 891
imp 876 1020
all 1021
all 1022
= 169 112
imp 1024 89
all 1025
imp 1026 89
= 232 932
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 930 1032
imp 1033 89
imp 1034 891
imp 1027 1035
imp 1023 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
imp 971 547
all 1045
all 1046
imp 967 89
imp 1047 1048
imp 1049 89
imp 1050 89
imp 441 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
* 112 232
s 1060
+ 1061 1
= 1062 553
imp 1063 89
all 1064
imp 1065 89
+ 558 1060
= 17 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1066 1072
imp 1073 89
imp 1074 89
imp 550 1075
imp 1076 89
imp 1077 89
imp 441 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1059 1086
all 1087
all 1088
all 1089
* 5 232
s 1091
+ 1092 1
= 1093 452
imp 1094 89
all 1095
imp 1096 89
+ 457 1091
= 127 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 376 1105
imp 445 1106
all 1107
all 1108
imp 441 89
imp 1109 1110
imp 1111 89
imp 1112 89
imp 441 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
all 1121
= 169 51
imp 1123 89
all 1124
imp 1125 89
imp 1126 1106
all 1127
all 1128
* 425 5
s 1130
= 254 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 112
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1129 1145
imp 1146 89
imp 1147 89
imp 441 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
all 1156
= 425 0
imp 1158 191
= 216 425
imp 1160 89
all 1161
imp 1162 89
= 7 425
imp 1164 89
all 1165
imp 1166 89
+ 1130 1
= 1168 127
imp 1169 89
imp 1167 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1163 1175
imp 1176 89
imp 1159 1177
imp 1178 89
imp 1158 289
* 425 17
+ 1181 1
= 1182 127
imp 1183 89
imp 1167 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1163 1189
imp 1190 89
imp 1180 1191
imp 1192 89
imp 1158 288
* 425 112
+ 1195 1
= 1196 232
imp 1197 89
imp 1167 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1163 1203
imp 1204 89
imp 1194 1205
imp 1206 89
= 1168 232
imp 1208 89
imp 1167 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1163 1214
imp 1215 89
imp 1159 1216
imp 1217 89
imp 1218 276
imp 1207 1219
= 1182 446
imp 1221 89
imp 1167 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1163 1227
imp 1228 89
imp 1180 1229
imp 1230 89
= 1168 446
imp 1232 89
imp 1167 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1163 1238
imp 1239 89
imp 1159 1240
imp 1241 89
imp 1242 104
imp 1231 1243
all 1244
= 300 531
imp 1246 89
imp 298 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 294 1252
imp 1253 89
imp 290 1254
imp 1255 89
= 313 531
imp 1257 89
imp 298 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 294 1263
imp 1264 89
imp 312 1265
imp 1266 89
imp 1267 104
imp 1256 1268
all 1269
all 1270
hyp
spec 329 112 1272
spec 1271 425 1273
spec 1245 5 1274
spec 1220 1 1275
imp 191 288
* 5 112
+ 1278 1
= 1279 232
imp 1280 89
imp 226 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 220 1286
imp 1287 89
imp 1277 1288
imp 1289 89
* 5 425
s 1291
+ 1292 1
= 1293 452
imp 1294 89
all 1295
imp 1296 89
+ 457 1291
= 127 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1297 1303
imp 1304 89
imp 376 1305
imp 1126 1306
all 1307
all 1308
s 425
+ 1310 1
= 1311 1131
imp 1312 89
all 1313
imp 1314 89
+ 1136 425
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1323 89
imp 1309 1324
imp 1325 89
imp 1326 89
imp 441 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
+ 233 1
= 1336 1131
imp 1337 89
all 1338
imp 1339 89
+ 1136 232
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1309 1349
imp 1350 89
imp 1351 89
imp 441 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
+ 526 1
= 1361 1131
imp 1362 89
all 1363
imp 1364 89
+ 1136 446
= 17 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1365 1371
imp 1372 89
imp 1373 89
imp 1309 1374
imp 1375 89
imp 1376 89
imp 441 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1309 1145
imp 1386 89
imp 1387 89
imp 441 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
= 112 1
imp 1396 1397
imp 1385 1398
= 231 1131
imp 1400 89
all 1401
imp 1402 89
+ 1136 127
= 17 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1403 1409
imp 1410 89
imp 1411 89
imp 1309 1412
imp 1413 89
imp 1414 89
imp 441 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1396 104
imp 1423 1424
all 1425
imp 582 1306
all 1427
all 1428
imp 1429 654
imp 1430 89
imp 1431 89
imp 441 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1429 618
imp 1441 89
imp 1442 89
imp 441 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 104
imp 1440 1452
all 1453
all 1454
spec 670 425 1272
spec 1455 51 1456
spec 1426 17 1457
spec 1399 425 1458
mp 1360 1459 1272
spec 1156 425 1272
mp 1335 1460 1461
subst 1290 17 425 1462 1272
mp 1193 1276 1463
mp 1179 1464 1272
intro 1465
intro 1466
intro 1467
gen 1468
gen 1469
gen 1470
gen 1471
intro 1472
imp 1126 466
all 1474
all 1475
imp 1476 1145
imp 1477 89
imp 1478 89
imp 441 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
spec 56 1 1272
* 112 127
s 1489
+ 1490 1
= 1491 1131
imp 1492 89
all 1493
imp 1494 89
+ 1136 1489
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1476 1504
imp 1505 89
imp 1506 89
imp 441 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 493 1515
spec 1089 1 1272
spec 1088 0 1517
spec 1516 51 1518
spec 1121 1 1272
mp 1121 1519 1520
subst 1487 55 1 1488 1521
gen 1522
mp 1157 1473 1523
intro 1524
= 51 434
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 432 1530
imp 1531 89
= 51 369
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 367 1537
imp 1538 89
* 5 127
s 1540
+ 1541 1
= 1542 452
imp 1543 89
all 1544
imp 1545 89
+ 457 1540
= 51 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 1539 1554
imp 445 1555
all 1556
all 1557
imp 1532 89
imp 1558 1559
imp 1560 89
imp 1561 89
imp 1532 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
spec 1119 51 1272
* 51 51
s 1569
= 426 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 51
= 51 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
* 168 51
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 5
= 51 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
s 1278
+ 1599 1
* 450 51
s 1601
= 1600 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 1278
= 51 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1598 1615
imp 445 1616
all 1617
all 1618
imp 1583 89
imp 1619 1620
imp 1621 89
imp 1622 89
imp 1583 1623
imp 1624 89
spec 1565 51 1272
+ 425 0
= 1627 1570
spec 1572 0 1272
= 1627 1
+ 51 51
= 1 1570
= 1570 1
= 1 1631
= 1631 1
+ 51 0
s 1636
= 1637 193
add0 51
law 1639
refl 1637
law 1641
subst 1638 1636 51 1640 1642
addS 51 0
law 1644
subst 1635 1637 425 1643 1645
refl 1631
law 1647
subst 1634 1631 425 1646 1648
= 1570 193
spec 56 51 1272
refl 1570
law 1652
subst 1650 1569 51 1651 1653
subst 1633 425 1631 1649 1654
subst 1632 1570 1631 1655 1653
+ 1631 0
add0 1631
law 1658
+ 1 0
= 1627 1660
refl 1627
law 1662
subst 1661 425 1631 1649 1663
subst 1630 1657 1631 1659 1664
subst 1630 1631 1570 1656 1665
mp 1628 1629 1666
intro 1667
mp 1574 1272 1668
* 0 1570
+ 1670 51
= 51 1671
spec 1578 0 1272
= 1 1671
= 1671 1
+ 0 51
spec 3 51 1272
+ 1 51
= 1671 1678
= 1670 1
* 0 1631
spec 49 1631 1272
= 1670 48
refl 1670
law 1684
subst 1683 1570 1631 1655 1685
subst 1680 1681 0 1682 1686
refl 1671
law 1688
subst 1679 1670 0 1687 1689
subst 1675 1676 51 1677 1690
subst 1674 1671 51 1691 1689
mp 1672 1673 1692
intro 1693
mp 1580 1669 1694
intro 1695
mp 1583 1272 1696
= 169 17
imp 1698 89
all 1699
imp 1700 89
spec 181 5 1272
= 2 17
imp 1703 89
all 1704
imp 1705 89
= 254 0
imp 1707 89
all 1708
imp 1709 89
= 254 5
imp 1711 89
all 1712
imp 1713 89
imp 97 1714
imp 1710 1715
= 231 17
imp 1717 89
all 1718
imp 1719 89
= 231 5
imp 1721 89
all 1722
imp 1723 89
imp 108 1724
imp 1720 1725
all 1726
spec 125 6 1272
spec 1727 0 1728
spec 1716 5 1729
mp 445 1730 1272
spec 97 5 1272
mp 1706 1731 1732
mp 1701 1702 1733
intro 1734
dne 1735
intro 1736
intro 1737
gen 1738
gen 1739
mp 1619 1272 1740
mp 1583 1741 1696
intro 1742
mp 1622 1697 1743
intro 1744
mp 1625 1626 1745
intro 1746
mp 1567 1568 1747
intro 1748
gen 1749
mp 1122 1525 1750
intro 1751
s 531
= 169 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 599
all 1758
all 1759
* 127 446
s 1761
+ 1762 1
s 233
* 1764 5
s 1765
= 1763 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 1761
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1760 1780
imp 1781 89
imp 1782 89
imp 441 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
s 583
= 169 1792
imp 1793 89
all 1794
imp 1795 89
* 5 1010
s 1797
+ 1798 1
= 1799 452
imp 1800 89
all 1801
imp 1802 89
+ 457 1797
= 127 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1803 1809
imp 1810 89
imp 376 1811
imp 1796 1812
all 1813
all 1814
* 232 531
s 1816
+ 1817 1
s 526
* 1819 5
s 1820
= 1818 1821
imp 1822 89
all 1823
imp 1824 89
* 1 1821
+ 1826 1816
= 17 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1825 1832
imp 1833 89
imp 1834 89
imp 1815 1835
imp 1836 89
imp 1837 89
imp 441 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
= 7 765
imp 1847 89
all 1848
imp 1849 89
* 1 765
+ 1851 5
= 446 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
imp 1859 376
imp 1796 1860
all 1861
all 1862
imp 1863 89
imp 1834 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
s 1753
* 1872 5
s 1873
= 254 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 112
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
s 1010
= 169 1888
imp 1889 89
all 1890
imp 1891 89
imp 891 376
imp 1892 1893
all 1894
all 1895
imp 1896 89
imp 1887 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
* 17 127
= 1010 979
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 977 1911
imp 1912 89
imp 1913 376
imp 971 1914
all 1915
all 1916
imp 1917 89
imp 967 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
all 1926
all 1927
spec 1002 5 1272
spec 1928 1 1929
spec 1000 253 1930
spec 1905 1906 1931
v n10
* 5 1933
s 1934
+ 1935 1
= 1936 452
imp 1937 89
all 1938
imp 1939 89
+ 457 1934
= 127 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
imp 376 1948
imp 1892 1949
all 1950
all 1951
* 446 583
s 1953
+ 1954 1
= 1955 1874
imp 1956 89
all 1957
imp 1958 89
+ 1879 1953
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1959 1965
imp 1966 89
imp 1967 89
imp 1952 1968
imp 1969 89
imp 1970 89
imp 441 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
s 1933
= 169 1980
imp 1981 89
all 1982
imp 1983 89
v n11
* 5 1985
s 1986
+ 1987 1
= 1988 452
imp 1989 89
all 1990
imp 1991 89
+ 457 1986
= 127 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 376 2000
imp 1984 2001
all 2002
all 2003
* 531 1010
s 2005
+ 2006 1
s 1792
* 2008 5
s 2009
= 2007 2010
imp 2011 89
all 2012
imp 2013 89
* 1 2010
+ 2015 2005
= 17 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2014 2021
imp 2022 89
imp 2023 89
imp 2004 2024
imp 2025 89
imp 2026 89
imp 441 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
= 112 434
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 432 2040
imp 2041 89
= 232 369
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 367 2047
imp 2048 89
= 232 1941
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 1940 2054
imp 2055 89
imp 2049 2056
imp 1892 2057
all 2058
all 2059
= 112 1960
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 1959 2065
imp 2066 89
imp 2067 89
imp 2060 2068
imp 2069 89
imp 2070 89
imp 2042 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
spec 2033 5 1272
spec 2074 1 1272
* 51 112
s 2079
= 426 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 51
= 127 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
= 216 526
imp 2094 89
all 2095
imp 2096 89
= 216 1753
imp 2098 89
all 2099
imp 2100 89
* 51 127
s 2102
= 7 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 5
= 232 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
* 51 17
s 2117
= 7 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 5
= 112 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
imp 2116 2131
imp 2101 2132
spec 1862 0 1272
spec 2133 51 2134
spec 501 232 1272
mp 2097 2135 2136
mp 2093 2137 1272
mp 441 1272 2138
= 5 531
imp 2140 89
= 169 583
imp 2142 89
all 2143
imp 2144 89
* 450 232
s 2146
= 1799 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 1797
= 446 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
+ 450 1
= 2161 1792
imp 2162 89
all 2163
imp 2164 89
s 253
+ 2166 1
= 2167 1888
imp 2168 89
all 2169
imp 2170 89
* 2166 446
s 2172
= 7 2173
imp 2174 89
all 2175
imp 2176 89
* 1 2173
+ 2178 5
= 531 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2177 2184
imp 2185 89
* 2166 127
s 2187
= 7 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 5
= 232 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
imp 2186 2201
imp 2171 2202
* 1 583
imp 986 1859
imp 1984 2205
all 2206
spec 2207 6 1272
spec 2203 2204 2208
= 2167 6
imp 2210 89
all 2211
imp 2212 89
imp 1714 2213
spec 175 6 1272
spec 2214 531 2215
mp 2145 2216 1272
mp 2165 2209 2217
= 254 1010
imp 2219 89
all 2220
imp 2221 89
* 253 446
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 531 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
= 1936 2173
imp 2238 89
all 2239
imp 2240 89
+ 2178 1934
= 531 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
imp 2237 2249
imp 2222 2250
= 169 1933
imp 2252 89
all 2253
imp 2254 89
* 450 531
s 2256
= 1988 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 1986
= 583 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
imp 986 2270
imp 2255 2271
all 2272
spec 2273 5 1272
spec 2251 1 2274
mp 2145 2275 1272
all 2207
s 1985
= 169 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 1020
all 2283
all 2284
= 254 1888
imp 2286 89
all 2287
imp 2288 89
imp 417 2237
imp 2289 2290
imp 2285 2291
v n12
s 2293
= 169 2294
imp 2295 89
all 2296
imp 2297 89
* 168 1010
s 2299
= 7 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 5
= 1933 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
imp 2313 986
imp 2298 2314
all 2315
all 2316
imp 1859 986
imp 1984 2318
imp 2317 2319
all 2320
* 168 1933
s 2322
= 7 2323
imp 2324 89
all 2325
imp 2326 89
* 1 2323
+ 2328 5
= 1985 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2327 2334
imp 2335 89
imp 2336 1019
imp 876 2337
all 2338
all 2339
imp 891 1019
imp 1027 2341
imp 2340 2342
all 2343
all 2344
* 168 1985
s 2346
= 7 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 5
= 2293 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
= 1933 884
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 882 2365
imp 2366 89
imp 2360 2367
imp 876 2368
all 2369
all 2370
= 583 932
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 930 2376
imp 2377 89
imp 2378 2313
imp 1027 2379
imp 2371 2380
all 2381
all 2382
all 2383
* 168 2293
s 2385
= 7 2386
imp 2387 89
all 2388
imp 2389 89
v n13
* 1 2386
+ 2392 5
= 2391 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2390 2398
imp 2399 89
imp 2400 891
imp 876 2401
all 2402
all 2403
imp 1034 2336
imp 1027 2405
imp 2404 2406
all 2407
all 2408
all 2409
all 2410
v n14
= 2412 1012
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 1009 2417
imp 2418 89
imp 2419 891
imp 876 2420
all 2421
all 2422
= 2293 884
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 882 2428
imp 2429 89
imp 1034 2430
imp 1027 2431
imp 2423 2432
all 2433
all 2434
all 2435
all 2436
all 2437
spec 1043 232 1272
spec 2438 127 2439
spec 2411 112 2440
spec 2384 17 2441
spec 2345 1753 2442
spec 2321 5 2443
spec 2292 1 2444
mp 2277 2445 1272
mp 1796 2446 1272
mp 376 2447 1272
mp 1859 2276 2448
mp 2160 2218 2449
intro 2450
= 25 583
imp 2452 89
all 2453
imp 2454 89
imp 277 1714
imp 121 2456
spec 210 5 1272
spec 2457 531 2458
= 254 6
imp 2460 89
all 2461
imp 2462 89
imp 2463 121
spec 698 5 1272
spec 2464 531 2465
mp 1796 2466 1272
mp 2455 2459 2467
mp 2141 2468 1272
mp 2145 2451 2469
mp 1811 1272 2470
intro 2471
* 17 1933
s 2473
+ 2474 1
s 6
* 2476 127
s 2477
= 2475 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 2473
= 232 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
= 1 17
refl 5
law 2493
subst 2492 5 531 1272 2494
s 1888
* 2496 127
s 2497
= 1936 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 1934
= 232 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
* 1792 112
s 2512
= 7 2513
imp 2514 89
all 2515
imp 2516 89
* 1 2513
+ 2518 5
= 127 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2517 2524
imp 2525 89
+ 1753 1
= 2527 2513
imp 2528 89
all 2529
imp 2530 89
+ 2518 531
= 127 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
+ 1792 1
* 1888 127
s 2541
= 2540 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 583
= 232 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
= 7 2542
imp 2556 89
all 2557
imp 2558 89
+ 2547 5
= 232 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
= 531 1
imp 2567 2568
imp 2555 2569
* 1980 232
s 2571
= 169 2572
imp 2573 89
all 2574
imp 2575 89
* 1 2572
+ 2577 17
= 446 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2576 2583
imp 2584 89
= 7 2572
imp 2586 89
all 2587
imp 2588 89
+ 2577 5
= 446 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2589 2595
imp 2596 89
imp 2597 104
imp 2585 2598
all 2599
= 169 2224
imp 2601 89
all 2602
imp 2603 89
+ 2229 17
= 531 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
imp 2237 104
imp 2612 2613
all 2614
all 2615
= 583 398
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 396 2621
imp 2622 89
= 583 410
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 409 2628
imp 2629 89
imp 2630 104
imp 2623 2631
all 2632
all 2633
all 2634
spec 423 112 1272
spec 2635 17 2636
spec 2616 531 2637
spec 2600 446 2638
spec 2570 1 2639
* 1792 232
s 2641
= 2527 2642
imp 2643 89
all 2644
imp 2645 89
* 1 2642
+ 2647 531
= 446 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2646 2653
imp 2654 89
= 2540 1792
imp 2656 89
all 2657
imp 2658 89
+ 1888 1
= 2660 1888
imp 2661 89
all 2662
imp 2663 89
* 1888 446
s 2665
= 7 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 5
= 531 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
imp 2679 2567
imp 2664 2680
spec 2207 531 1272
spec 2681 446 2682
spec 92 1753 1272
mp 2659 2683 2684
mp 2655 2685 1272
mp 2539 2640 2686
= 169 809
imp 2688 89
all 2689
imp 2690 89
* 1 809
+ 2692 17
= 232 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
subst 2700 5 531 1272 1272
mp 2526 2687 2701
subst 2511 446 1 2702 1272
subst 2491 531 5 2495 2703
mp 1811 1272 2704
intro 2705
mp 2141 2472 2706
intro 2707
dne 2708
intro 2709
intro 2710
gen 2711
gen 2712
mp 1815 1272 2713
mp 1834 2714 1272
intro 2715
mp 1837 2139 2716
intro 2717
mp 1840 2078 2718
intro 2719
mp 2076 2077 2720
intro 2721
intro 2722
mp 1863 1272 1272
intro 2724
intro 2725
mp 1865 1272 2726
intro 2727
dne 2728
mp 1863 2723 2729
intro 2730
mp 1834 1272 1272
intro 2732
intro 2733
mp 1865 1272 2734
intro 2735
dne 2736
mp 1834 2731 2737
intro 2738
mp 1866 2739 1272
mp 2035 1272 2740
intro 2741
gen 2742
mp 1868 1272 2743
intro 2744
dne 2745
mp 1979 1272 2746
intro 2747
gen 2748
mp 1871 1932 2749
intro 2750
dne 2751
intro 2752
mp 967 1272 1272
intro 2754
intro 2755
mp 1049 1272 2756
intro 2757
dne 2758
mp 967 2753 2759
intro 2760
mp 1047 1272 1272
intro 2762
intro 2763
mp 1049 1272 2764
intro 2765
dne 2766
mp 1047 2761 2767
intro 2768
mp 1050 1272 1272
intro 2770
intro 2771
mp 1052 1272 2772
intro 2773
dne 2774
mp 1050 2769 2775
intro 2776
mp 441 1272 1272
intro 2778
intro 2779
mp 1052 1272 2780
intro 2781
dne 2782
mp 441 2777 2783
intro 2784
mp 1053 2785 1272
mp 1846 1272 2786
intro 2787
gen 2788
mp 1055 1272 2789
intro 2790
dne 2791
mp 1791 1272 2792
intro 2793
gen 2794
mp 1058 1272 2795
intro 2796
dne 2797
intro 2798
gen 2799
gen 2800
gen 2801
mp 1090 1752 2802
intro 2803
* 253 531
s 2805
= 7 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 5
= 583 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
imp 2819 89
all 2820
imp 1019 89
all 2822
imp 2823 89
= 1933 369
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 367 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
all 2834
spec 524 446 1272
spec 2835 232 2836
spec 2824 5 2837
= 169 2806
imp 2839 89
all 2840
imp 2841 89
+ 2811 17
= 583 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
* 230 583
s 2851
= 7 2852
imp 2853 89
all 2854
imp 2855 89
* 1 2852
+ 2857 5
= 1010 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
= 169 768
imp 2866 89
all 2867
imp 2868 89
* 1 768
+ 2870 17
= 446 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
= 7 768
imp 2879 89
all 2880
imp 2881 89
+ 2870 5
= 446 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
* 230 446
s 2891
= 169 2892
imp 2893 89
all 2894
imp 2895 89
* 1 2892
+ 2897 17
= 531 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2896 2903
imp 2904 89
= 7 2892
imp 2906 89
all 2907
imp 2908 89
+ 2897 5
= 531 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 2917 104
imp 2905 2918
* 233 531
s 2920
= 169 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 17
= 583 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
= 7 2921
imp 2935 89
all 2936
imp 2937 89
+ 2926 5
= 583 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2938 2944
imp 2945 89
imp 2946 104
imp 2934 2947
all 2948
* 253 583
s 2950
= 169 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 17
= 1010 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
= 7 2951
imp 2965 89
all 2966
imp 2967 89
+ 2956 5
= 1010 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 104
imp 2964 2977
all 2978
all 2979
= 1933 398
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 396 2985
imp 2986 89
= 1933 410
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 409 2992
imp 2993 89
imp 2994 104
imp 2987 2995
all 2996
all 2997
all 2998
spec 423 232 1272
spec 2999 127 3000
spec 2980 17 3001
spec 2949 1 3002
spec 2919 5 3003
= 254 127
imp 3005 89
all 3006
imp 3007 89
= 231 232
imp 3009 89
all 3010
imp 3011 89
imp 2865 2917
imp 3012 3013
imp 971 2314
all 3015
spec 3016 17 1272
spec 3014 1 3017
mp 3008 3018 1272
mp 2819 3019 1272
mp 2890 3004 3020
mp 2878 3021 1272
subst 2865 1 5 3022 1272
mp 2850 1272 3023
intro 3024
gen 3025
mp 2821 2838 3026
intro 3027
dne 3028
intro 3029
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
gen 3036
gen 3037
gen 3038
mp 1044 2804 3039
intro 3040
imp 752 714
imp 220 3042
all 3043
+ 232 17
+ 3045 1
= 3046 5
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
imp 3053 89
imp 220 3054
imp 3055 89
imp 3056 89
all 3057
+ 446 112
+ 3059 1
= 3060 5
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 717 3065
imp 3066 89
imp 3067 89
imp 220 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
spec 727 113 1272
spec 3073 5 3074
imp 1019 376
imp 582 3076
all 3077
all 3078
imp 3079 89
imp 653 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 986 939
imp 971 3089
all 3090
all 3091
imp 3092 89
all 3093
+ 232 1
= 3095 5
imp 3096 89
all 3097
imp 3098 89
= 8 232
imp 3100 89
all 3101
imp 3102 89
imp 3103 714
imp 220 3104
all 3105
+ 446 1
= 3107 5
imp 3108 89
all 3109
imp 3110 89
imp 1019 939
imp 582 3112
all 3113
all 3114
imp 3115 89
all 3116
imp 3117 89
imp 3111 3118
imp 3106 3119
imp 220 3120
+ 531 1
= 3122 5
imp 3123 89
all 3124
imp 3125 89
imp 2313 939
imp 876 3127
all 3128
all 3129
imp 3130 89
all 3131
imp 3132 89
imp 3126 3133
imp 717 3134
imp 220 3135
all 3136
+ 583 1
= 3138 5
imp 3139 89
all 3140
imp 3141 89
= 1985 884
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 882 3147
imp 3148 89
imp 3149 939
imp 876 3150
all 3151
all 3152
imp 3153 89
all 3154
imp 3155 89
imp 3142 3156
imp 717 3157
imp 220 3158
all 3159
all 3160
spec 952 127 1272
spec 3161 112 3162
spec 3137 17 3163
spec 3121 1 3164
mp 220 3165 1272
mp 3044 3166 1272
= 3095 3045
imp 3168 89
all 3169
imp 3170 89
= 3107 3059
imp 3172 89
all 3173
imp 3174 89
imp 3064 3111
imp 3175 3176
= 3122 17
imp 3178 89
all 3179
imp 3180 89
imp 108 3126
imp 3181 3182
all 3183
+ 127 5
spec 125 127 1272
spec 3184 3185 3186
spec 3177 1 3187
= 3185 3185
spec 3169 5 1272
refl 3185
law 3191
mp 3189 3190 3192
intro 3193
mp 3171 3188 3194
mp 3050 3195 1272
mp 3099 3167 3196
* 526 5
s 3198
= 1336 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 232
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
imp 2313 376
imp 2145 3213
all 3214
all 3215
imp 3216 89
imp 3212 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
* 233 112
s 3226
= 231 3227
imp 3228 89
all 3229
imp 3230 89
* 1 3227
+ 3232 127
= 5 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3231 3238
imp 3239 89
= 127 1852
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 1850 3245
imp 3246 89
= 112 1852
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 1850 3252
imp 3253 89
imp 3247 3254
imp 582 3255
all 3256
all 3257
imp 3258 89
imp 3240 3259
imp 3260 89
imp 3261 89
all 3262
imp 3103 800
imp 220 3264
all 3265
= 8 446
imp 3267 89
all 3268
imp 3269 89
imp 3270 862
imp 220 3271
all 3272
* 526 127
s 3274
= 169 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 17
= 5 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
= 232 884
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 882 3293
imp 3294 89
imp 3295 898
imp 2145 3296
all 3297
all 3298
imp 3299 89
imp 3288 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 710 3305
imp 3273 3306
imp 294 3307
imp 710 756
imp 220 3309
all 3310
= 5 2871
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 2869 3316
imp 3317 89
= 446 979
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 977 3323
imp 3324 89
= 112 979
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 977 3330
imp 3331 89
imp 3325 3332
imp 876 3333
all 3334
all 3335
imp 3336 89
imp 3318 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 752 3342
imp 3311 3343
imp 748 3344
all 3345
spec 914 1 1272
spec 913 5 3347
spec 3346 112 3348
spec 3308 17 3349
mp 675 3350 1272
mp 3266 3351 1272
= 3060 17
imp 3353 89
all 3354
imp 3355 89
= 113 3059
imp 3357 89
all 3358
imp 3359 89
+ 531 127
= 128 3361
imp 3362 89
all 3363
imp 3364 89
+ 3361 1
= 3366 5
imp 3367 89
all 3368
imp 3369 89
imp 3370 924
imp 3365 3371
= 3095 17
imp 3373 89
all 3374
imp 3375 89
imp 108 3099
imp 3376 3377
all 3378
spec 125 17 1272
spec 3379 3045 3380
spec 3372 5 3381
+ 17 232
= 3383 3045
spec 3358 232 1272
+ 1 112
= 113 3386
spec 15 17 1272
spec 3387 232 3388
mp 3384 3385 3389
intro 3390
mp 3360 3382 3391
mp 3356 3392 1272
mp 117 3352 3393
* 1753 5
s 3395
= 1361 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 446
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
= 169 1010
imp 3410 89
all 3411
imp 3412 89
imp 2336 376
imp 3413 3414
all 3415
all 3416
imp 3417 89
imp 3409 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
spec 3424 1 1272
imp 1019 3254
imp 582 3428
all 3429
all 3430
imp 3431 89
imp 3240 3432
imp 3433 89
spec 3220 17 1272
mp 3240 1272 1272
= 254 583
imp 3437 89
all 3438
imp 3439 89
= 232 2230
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 2228 3445
imp 3446 89
= 127 2230
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 2228 3452
imp 3453 89
imp 3447 3454
imp 3440 3455
= 232 979
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 977 3461
imp 3462 89
imp 3325 3463
imp 3413 3464
all 3465
spec 3466 5 1272
spec 3456 1 3467
mp 582 3468 1272
* 253 1010
s 3470
= 7 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 5
= 1933 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
imp 3484 3447
imp 3440 3485
imp 2336 3325
imp 3413 3487
all 3488
spec 3489 5 1272
spec 3486 1 3490
mp 582 3491 1272
mp 1019 3492 1272
mp 3247 3469 3493
intro 3494
intro 3495
gen 3496
gen 3497
mp 3431 3436 3498
intro 3499
mp 3434 3435 3500
intro 3501
mp 3222 3427 3502
intro 3503
intro 3504
mp 3258 1272 1272
intro 3506
intro 3507
mp 3260 1272 3508
intro 3509
dne 3510
mp 3258 3505 3511
intro 3512
intro 3436
intro 3514
mp 3260 1272 3515
intro 3516
dne 3517
mp 3240 3513 3518
intro 3519
mp 3261 3520 1272
mp 3426 1272 3521
intro 3522
gen 3523
mp 3263 3394 3524
intro 3525
dne 3526
mp 3225 1272 3527
intro 3528
gen 3529
mp 3094 3197 3530
intro 3531
dne 3532
intro 3533
mp 3050 1272 1272
intro 3535
intro 3536
mp 3052 1272 3537
intro 3538
dne 3539
mp 3050 3534 3540
intro 3541
mp 3044 1272 1272
intro 3543
intro 3544
mp 3052 1272 3545
intro 3546
dne 3547
mp 3044 3542 3548
intro 3549
mp 3053 1272 1272
intro 3551
intro 3552
mp 3055 1272 3553
intro 3554
dne 3555
mp 3053 3550 3556
intro 3557
mp 220 1272 1272
intro 3559
intro 3560
mp 3055 1272 3561
intro 3562
dne 3563
mp 220 3558 3564
intro 3565
mp 3056 3566 1272
mp 3088 1272 3567
intro 3568
gen 3569
mp 3058 3075 3570
intro 3571
dne 3572
gen 3573
gen 3574
gen 3575
gen 3576
mp 1003 3041 3577
intro 3578
= 169 127
imp 3580 89
all 3581
imp 3582 89
imp 986 3254
imp 3583 3584
all 3585
all 3586
imp 3587 89
all 3588
imp 3589 89
imp 710 3590
all 3591
= 25 17
imp 3593 89
all 3594
imp 3595 89
spec 3591 5 1272
spec 92 5 1272
mp 3596 3597 3598
intro 3599
= 169 230
imp 3601 89
all 3602
imp 3603 89
imp 3604 3584
all 3605
all 3606
imp 3607 89
all 3608
imp 3609 89
imp 807 3610
imp 3591 3611
all 3612
imp 445 940
all 3614
all 3615
imp 3616 89
all 3617
imp 3618 89
imp 1706 3619
ind 3591
= 0 369
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 367 3626
imp 3627 89
imp 1859 3628
imp 445 3629
all 3630
all 3631
spec 3617 0 1272
mp 3632 3633 1740
intro 3634
intro 3635
mp 3620 3621 3636
mp 710 1272 1272
= 169 233
imp 3639 89
all 3640
imp 3641 89
imp 1019 898
imp 3642 3643
all 3644
all 3645
imp 3646 89
all 3647
imp 3648 89
imp 2237 89
all 3650
imp 986 89
all 3652
imp 3653 89
= 1010 369
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 367 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
all 3664
spec 524 232 1272
spec 3665 127 3666
spec 3654 5 3667
imp 2313 3332
imp 530 3669
all 3670
all 3671
imp 3672 89
all 3673
imp 3674 89
* 230 232
s 3676
= 169 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 17
= 5 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3463 3332
imp 971 3691
all 3692
all 3693
imp 3694 89
imp 3690 3695
imp 3696 89
imp 3697 89
all 3698
= 216 232
imp 3700 89
all 3701
imp 3702 89
= 59 446
imp 3704 89
all 3705
imp 3706 89
imp 3103 3707
imp 220 3708
all 3709
* 233 446
s 3711
= 169 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 17
= 5 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
= 446 1012
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 1009 3730
imp 3731 89
= 112 1012
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 1009 3737
imp 3738 89
imp 3732 3739
imp 582 3740
all 3741
all 3742
imp 3743 89
imp 3725 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3103 3749
imp 3710 3750
imp 3703 3751
= 216 446
imp 3753 89
all 3754
imp 3755 89
= 59 531
imp 3757 89
all 3758
imp 3759 89
imp 710 3760
imp 220 3761
all 3762
= 5 2843
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 2842 3768
imp 3769 89
= 531 2306
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 2304 3775
imp 3776 89
= 112 2306
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 2304 3782
imp 3783 89
imp 3777 3784
imp 876 3785
all 3786
all 3787
imp 3788 89
imp 3770 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3270 3794
imp 3763 3795
imp 3756 3796
all 3797
= 583 884
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 882 3803
imp 3804 89
imp 3805 898
imp 876 3806
all 3807
all 3808
imp 3809 89
imp 872 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 710 3815
imp 865 3816
imp 294 3817
all 3818
all 3819
spec 914 5 1272
spec 3820 112 3821
spec 3798 17 3822
spec 3752 1 3823
mp 748 3824 1272
= 8 531
imp 3826 89
all 3827
imp 3828 89
imp 3829 3707
imp 220 3830
spec 3831 1 1272
mp 220 3832 1272
= 128 446
imp 3834 89
all 3835
imp 3836 89
= 25 232
imp 3838 89
all 3839
imp 3840 89
imp 3099 108
imp 3841 3842
spec 125 1 1272
spec 124 112 3844
spec 3843 232 3845
mp 752 3846 1272
mp 3837 3847 1272
mp 3270 3833 3848
intro 3849
intro 3850
gen 3851
mp 759 3825 3852
= 3122 127
imp 3854 89
all 3855
imp 3856 89
imp 3142 108
imp 2455 3858
spec 124 446 3844
spec 3859 112 3860
* 230 531
s 3862
= 7 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 5
= 583 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
= 8 583
imp 3877 89
all 3878
imp 3879 89
imp 3876 3880
= 8 1010
imp 3882 89
all 3883
imp 3884 89
imp 1019 3885
all 3886
= 8 1933
imp 3888 89
all 3889
imp 3890 89
imp 2831 3891
all 3892
all 3893
spec 919 446 1272
spec 3894 232 3895
spec 3887 17 3896
spec 3881 1 3897
mp 2237 3898 1272
mp 3829 3861 3899
mp 3857 3900 1272
mp 752 3853 3901
imp 2336 3739
imp 1757 3903
all 3904
all 3905
imp 3906 89
all 3907
imp 3908 89
spec 3907 1 1272
= 5 232
imp 3911 89
= 254 531
imp 3913 89
all 3914
imp 3915 89
= 446 2969
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 2968 3921
imp 3922 89
= 127 2969
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 2968 3928
imp 3929 89
imp 3923 3930
imp 3916 3931
= 232 2306
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 2304 3937
imp 3938 89
imp 3777 3939
imp 2145 3940
all 3941
spec 3942 5 1272
spec 3932 1 3943
mp 971 3944 1272
* 253 1933
s 3946
= 7 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 5
= 1985 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
imp 3960 3923
imp 3916 3961
imp 2360 3777
imp 2145 3963
all 3964
spec 3965 5 1272
spec 3962 1 3966
mp 971 3967 1272
mp 2313 3968 1272
mp 3463 3945 3969
intro 3970
= 25 446
imp 3972 89
all 3973
imp 3974 89
spec 2457 232 2458
spec 2464 232 2465
mp 530 3977 1272
mp 3975 3976 3978
mp 3912 3979 1272
mp 971 3971 3980
mp 3332 1272 3981
intro 3982
* 6 583
s 3984
= 169 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 17
= 127 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
subst 2492 5 232 1272 2494
* 526 1010
s 4000
= 7 4001
imp 4002 89
all 4003
imp 4004 89
* 1 4001
+ 4006 5
= 1933 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4005 4012
imp 4013 89
* 1753 583
s 4015
= 7 4016
imp 4017 89
all 4018
imp 4019 89
* 1 4016
+ 4021 5
= 127 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
= 231 4001
imp 4030 89
all 4031
imp 4032 89
+ 4006 127
= 1933 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4033 4039
imp 4040 89
* 1753 1933
s 4042
= 1336 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 232
= 1985 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
= 7 4043
imp 4057 89
all 4058
imp 4059 89
+ 4048 5
= 1985 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
= 127 1
imp 4068 4069
imp 4056 4070
* 1792 1985
s 4072
= 169 4073
imp 4074 89
all 4075
imp 4076 89
* 1 4073
+ 4078 17
= 2293 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4077 4084
imp 4085 89
= 7 4073
imp 4087 89
all 4088
imp 4089 89
+ 4078 5
= 2293 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 104
imp 4086 4099
all 4100
* 253 2293
s 4102
= 169 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 17
= 2391 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
= 7 4103
imp 4117 89
all 4118
imp 4119 89
+ 4108 5
= 2391 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 4128 104
imp 4116 4129
all 4130
all 4131
= 2412 398
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 396 4137
imp 4138 89
= 2412 410
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 409 4144
imp 4145 89
imp 4146 104
imp 4139 4147
all 4148
all 4149
all 4150
spec 423 1010 1272
spec 4151 583 4152
spec 4132 232 4153
spec 4101 112 4154
spec 4071 1 4155
mp 4041 4156 1272
mp 4014 4157 1272
subst 4029 112 1 4158 1272
intro 4159
* 6 1933
s 4161
= 169 4162
imp 4163 89
all 4164
imp 4165 89
* 1 4162
+ 4167 17
= 1985 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4166 4173
imp 4174 89
= 1 446
refl 232
law 4177
subst 4176 232 5 3999 4178
subst 4175 5 232 4179 1272
mp 4014 4160 4180
subst 3998 232 5 3999 4181
mp 3332 1272 4182
intro 4183
mp 3912 3983 4184
intro 4185
dne 4186
intro 4187
intro 4188
gen 4189
gen 4190
mp 3672 3910 4191
intro 4192
intro 4193
mp 3694 1272 1272
intro 4195
intro 4196
mp 3696 1272 4197
intro 4198
dne 4199
mp 3694 4194 4200
intro 4201
mp 3690 1272 1272
intro 4203
intro 4204
mp 3696 1272 4205
intro 4206
dne 4207
mp 3690 4202 4208
intro 4209
mp 3697 4210 1272
mp 3909 1272 4211
intro 4212
gen 4213
mp 3699 3902 4214
intro 4215
dne 4216
mp 3675 1272 4217
intro 4218
gen 4219
mp 3651 3668 4220
intro 4221
dne 4222
mp 3649 1272 4223
intro 4224
gen 4225
mp 3589 3638 4226
intro 4227
dne 4228
intro 4229
= 25 168
imp 4231 89
all 4232
imp 4233 89
imp 186 108
imp 4234 4235
spec 124 193 3844
spec 4236 17 4237
spec 102 1 1272
mp 102 4238 4239
mp 807 4240 1272
mp 710 4230 4241
intro 4242
intro 4243
gen 4244
mp 3613 3637 4245
mp 3592 3600 4246
intro 4247
intro 4248
intro 4249
gen 4250
gen 4251
gen 4252
gen 4253
mp 953 3579 4254
intro 4255
mp 373 1272 1272
intro 4257
intro 4258
mp 375 1272 4259
intro 4260
dne 4261
+ 5 368
= 4263 127
spec 3839 368 1272
* 5 392
+ 17 4266
= 4267 1
= 1 232
refl 127
law 4270
subst 4269 127 369 1272 4271
= 25 42
spec 15 5 1272
spec 4273 368 4274
subst 4268 369 127 4272 4275
mp 4264 4265 4276
intro 4277
mp 3841 1272 4278
intro 4279
gen 4280
mp 372 4262 4281
intro 4282
dne 4283
intro 4284
gen 4285
gen 4286
gen 4287
gen 4288
mp 920 4256 4289
intro 4290
* 6 232
s 4292
* 4293 1
* 3677 17
s 4295
= 4294 4296
imp 4297 89
all 4298
imp 4299 89
imp 298 4300
all 4301
imp 4302 89
all 4303
imp 204 756
imp 220 4305
all 4306
* 6 446
s 4308
* 4309 1
* 2224 17
s 4311
= 4310 4312
imp 4313 89
all 4314
imp 4315 89
imp 807 4316
all 4317
imp 4318 89
all 4319
imp 4320 89
imp 4307 4321
imp 748 4322
spec 824 17 1272
spec 4323 5 4324
mp 294 4325 1272
mp 865 4326 1272
= 254 3677
imp 4328 89
all 4329
imp 4330 89
+ 3682 112
= 5 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
imp 986 3332
imp 971 4340
all 4341
all 4342
imp 4343 89
imp 4339 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
* 392 5
s 4350
* 391 232
+ 4352 17
* 4351 4353
+ 232 4354
= 4355 398
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 396 4360
imp 4361 89
* 3712 112
s 4363
* 3711 531
+ 4365 127
* 4364 4366
+ 531 4367
= 4368 884
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 882 4373
imp 4374 89
imp 891 4375
imp 876 4376
all 4377
all 4378
imp 4379 89
imp 4362 4380
imp 4381 89
s 377
* 362 127
+ 4384 5
* 4383 4385
+ 127 4386
spec 4347 4387 1272
= 25 391
imp 4389 89
all 4390
imp 4391 89
imp 121 2463
spec 175 5 1272
spec 4393 362 4394
= 128 391
imp 4396 89
all 4397
imp 4398 89
= 25 127
imp 4400 89
all 4401
imp 4402 89
= 113 232
imp 4404 89
all 4405
imp 4406 89
imp 3099 121
imp 4407 4408
= 128 17
imp 4410 89
all 4411
imp 4412 89
imp 108 924
imp 4413 4414
all 4415
spec 125 5 1272
spec 4416 112 4417
spec 4409 362 4418
mp 4403 4419 1272
+ 2102 1
= 4421 391
imp 4422 89
all 4423
imp 4424 89
= 128 2102
imp 4426 89
all 4427
imp 4428 89
* 51 232
= 3095 4430
imp 4431 89
all 4432
imp 4433 89
+ 4430 1
= 4435 5
imp 4436 89
all 4437
imp 4438 89
imp 4439 3099
imp 4434 4440
= 3107 17
imp 4442 89
all 4443
imp 4444 89
imp 108 3111
imp 4445 4446
all 4447
spec 125 112 1272
spec 4448 2079 4449
spec 4441 362 4450
= 112 2079
imp 4069 3099
spec 110 112 1272
spec 4453 2079 4454
= 1 2102
spec 56 112 1272
refl 2079
law 4458
subst 4456 2079 112 4457 4459
mp 4452 4455 4460
mp 4429 4451 4461
= 128 127
imp 4463 89
all 4464
imp 4465 89
= 216 253
imp 4467 89
all 4468
imp 4469 89
= 216 230
imp 4471 89
all 4472
imp 4473 89
= 4435 238
imp 4475 89
all 4476
imp 4477 89
imp 3099 4478
imp 4474 4479
= 216 233
imp 4481 89
all 4482
imp 4483 89
+ 2117 1
= 4485 603
imp 4486 89
all 4487
imp 4488 89
imp 108 4489
imp 4484 4490
all 4491
= 4485 148
imp 4493 89
all 4494
imp 4495 89
imp 108 4496
imp 294 4497
all 4498
all 4499
spec 157 51 1272
spec 4500 168 4501
spec 4492 112 4502
spec 4480 112 4503
spec 501 17 1272
mp 4470 4504 4505
spec 92 112 1272
mp 4466 4506 4507
mp 4425 4462 4508
mp 4399 4420 4509
mp 4392 4395 4510
mp 396 1272 4511
* 1 4385
+ 4513 127
* 4514 363
+ 4515 5
= 4387 4516
spec 4357 4514 1272
s 839
* 4519 4353
+ 232 4520
* 1 4353
+ 4522 232
* 4523 392
+ 4524 17
= 4521 4525
* 3677 1
s 4527
* 3676 446
+ 4529 5
* 4528 4530
+ 446 4531
* 1 4530
+ 4533 446
* 4534 3677
+ 4535 5
= 4532 4536
all 4537
* 3712 1
s 4539
* 3711 17
+ 4541 5
* 4540 4542
+ 17 4543
* 1 4542
+ 4545 17
* 4546 3712
+ 4547 5
= 4544 4548
all 4549
all 4550
spec 837 362 1272
spec 4551 127 4552
spec 4538 5 4553
spec 4526 1 4554
mp 4517 4518 4555
intro 4556
mp 4359 4512 4557
intro 4558
mp 4362 1272 4559
* 878 1
= 4561 4367
imp 4562 89
all 4563
imp 4564 89
* 2806 1
= 4566 5
imp 4567 89
all 4568
imp 4569 89
+ 583 5
= 4571 2843
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 2842 4576
imp 4577 89
imp 4570 4578
imp 2850 4579
+ 4529 112
* 4296 4581
= 169 2852
imp 4583 89
all 4584
imp 4585 89
+ 2857 17
= 1010 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
* 2852 1
= 4595 5
imp 4596 89
all 4597
imp 4598 89
+ 1010 5
= 4600 4587
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4586 4605
imp 4606 89
imp 4599 4607
imp 4594 4608
all 4609
= 169 3471
imp 4611 89
all 4612
imp 4613 89
+ 3476 17
= 1933 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4614 4620
imp 4621 89
* 3471 1
= 4623 5
imp 4624 89
all 4625
imp 4626 89
+ 1933 5
= 4628 4615
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4614 4633
imp 4634 89
imp 4627 4635
imp 4622 4636
all 4637
all 4638
= 1985 398
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 396 4644
imp 4645 89
+ 1985 5
= 4647 398
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 396 4652
imp 4653 89
imp 843 4654
imp 4646 4655
all 4656
all 4657
all 4658
spec 857 446 1272
spec 4659 232 4660
spec 4639 5 4661
spec 4610 1 4662
spec 4580 4582 4663
mp 891 4664 1272
= 4561 4364
imp 4666 89
all 4667
imp 4668 89
* 526 531
s 4670
* 4671 127
s 4672
= 4566 4673
imp 4674 89
all 4675
imp 4676 89
* 4673 5
= 4566 4678
imp 4679 89
all 4680
imp 4681 89
imp 4677 4682
= 4595 17
imp 4684 89
all 4685
imp 4686 89
= 4595 69
imp 4688 89
all 4689
imp 4690 89
imp 4687 4691
all 4692
spec 695 4293 1272
spec 4693 4296 4694
spec 4683 4581 4695
= 7 446
imp 4697 89
all 4698
imp 4699 89
* 6 531
s 4701
* 4702 1
= 4703 4673
imp 4704 89
all 4705
imp 4706 89
imp 4700 4707
spec 4708 5 1272
mp 876 4709 1272
mp 4669 4696 4710
mp 4565 4665 4711
intro 4712
intro 4713
gen 4714
gen 4715
mp 4379 4560 4716
intro 4717
mp 4382 4388 4718
intro 4719
mp 4349 1272 4720
intro 4721
gen 4722
mp 4304 4327 4723
intro 4724
dne 4725
intro 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
gen 4732
mp 915 4291 4733
intro 4734
mp 396 1272 1272
intro 4736
intro 4737
mp 404 1272 4738
intro 4739
dne 4740
mp 396 1272 4741
mp 402 1272 1272
intro 4743
intro 4744
mp 404 1272 4745
intro 4746
dne 4747
+ 446 17
= 4749 4332
imp 4750 89
all 4751
imp 4752 89
= 4527 17
imp 4754 89
all 4755
+ 531 112
+ 3717 127
= 4757 4758
imp 4759 89
all 4760
imp 4761 89
* 8 3677
+ 4763 112
= 4749 4764
spec 4760 8 1272
* 18 3712
+ 4767 127
= 3386 4768
* 5 3677
+ 4770 112
= 1 531
refl 446
law 4773
subst 4772 446 4771 1272 4774
* 17 3712
+ 4776 127
+ 4777 1
= 4778 4768
= 1 112
* 3712 5
= 1 4781
refl 4527
law 4783
subst 4782 4527 17 1272 4784
refl 17
law 4786
subst 4780 17 4527 4785 4787
+ 4777 4781
= 4789 1
* 127 232
* 1 4791
* 1 232
* 5 4791
+ 1091 112
+ 4794 4795
+ 5 4796
+ 4793 4797
+ 4792 4798
+ 1 4799
= 1 4768
= 4768 1
+ 4794 1091
+ 5 4803
+ 4793 4804
+ 4792 4805
+ 1 4806
+ 4807 112
* 232 446
* 5 4809
* 17 4809
* 17 446
+ 4811 4812
+ 17 4813
+ 447 4814
+ 4810 4815
+ 5 4816
+ 4817 127
= 4818 1
+ 4806 112
+ 1 4820
+ 4816 127
+ 5 4822
= 4823 8
= 4822 1
+ 4805 112
+ 4792 4826
+ 4815 127
+ 4810 4828
+ 4810 1
= 4829 4830
= 4828 1
+ 4804 112
+ 4793 4833
+ 4814 127
+ 447 4835
+ 447 1
= 4836 4837
= 4835 1
+ 4803 112
+ 5 4840
+ 4813 127
+ 17 4842
= 4843 25
+ 4813 1
+ 4812 1
+ 4811 4846
= 4845 4847
* 446 531
* 112 4849
+ 4850 5
+ 4851 1
+ 4850 8
= 4852 4853
all 4854
spec 23 4794 1272
spec 4855 1091 4856
spec 4848 112 4857
refl 4841
law 4859
subst 4844 4840 4796 4858 4860
+ 4814 1
+ 17 4845
= 4862 4863
+ 112 8
= 159 4865
all 4866
spec 23 5 1272
spec 4867 4803 4868
spec 4864 112 4869
subst 4839 4841 4797 4861 4870
refl 4834
law 4872
subst 4838 4833 4797 4871 4873
+ 4815 1
+ 447 4862
= 4875 4876
* 17 531
+ 4878 5
+ 4879 1
+ 4878 8
= 4880 4881
all 4882
spec 23 4793 1272
spec 4883 4804 4884
spec 4877 112 4885
subst 4832 4834 4798 4874 4886
refl 4827
law 4888
subst 4831 4826 4798 4887 4889
+ 4816 1
+ 4810 4875
= 4891 4892
* 17 4849
+ 4894 5
+ 4895 1
+ 4894 8
= 4896 4897
all 4898
spec 23 4792 1272
spec 4899 4805 4900
spec 4893 112 4901
subst 4825 4827 4799 4890 4902
refl 4821
law 4904
subst 4824 4820 4799 4903 4905
+ 4817 1
+ 5 4891
= 4907 4908
spec 23 1 1272
spec 22 4806 4910
spec 4909 112 4911
subst 4819 4821 4800 4906 4912
+ 1 127
= 4768 4914
= 4767 1
+ 4791 232
+ 51 4917
* 13 4918
+ 5 17
+ 4809 446
+ 51 4921
* 4920 4922
= 4923 1
+ 4792 4793
+ 1 4925
+ 4926 4804
+ 4810 447
+ 5 4928
+ 4929 4814
= 4930 1
+ 4925 4804
+ 1 4932
+ 4928 4814
+ 5 4934
= 4935 8
+ 4928 1
+ 4810 4837
= 4937 4938
spec 4899 4793 4900
spec 4939 4804 4940
refl 4933
law 4942
subst 4936 4932 4806 4941 4943
+ 4929 1
+ 5 4937
= 4945 4946
spec 22 4925 4910
spec 4947 4804 4948
subst 4931 4933 4807 4944 4949
* 1 4918
* 5 4918
+ 4951 4952
* 5 4922
* 17 4922
+ 4954 4955
= 4956 1
+ 4926 4952
+ 4929 4955
= 4959 4945
= 4955 1
* 5 51
* 5 4917
+ 4962 4963
* 17 51
* 17 4921
+ 4965 4966
= 4967 1
+ 5 4963
+ 17 4966
= 4970 25
+ 4809 1
* 17 4972
+ 4811 70
= 4973 4974
* 112 8
+ 148 684
= 4976 4977
all 4978
spec 74 5 1272
spec 4979 4791 4980
spec 4975 232 4981
refl 4969
law 4983
subst 4971 4963 4803 4982 4984
+ 1 4966
= 4967 4986
spec 53 5 1272
refl 4964
law 4989
subst 4987 4962 5 4988 4990
subst 4968 4969 4804 4985 4991
* 17 216
+ 4965 70
= 4993 4994
spec 4979 51 4980
spec 4995 4917 4996
subst 4961 4964 4804 4992 4997
refl 4958
law 4999
subst 4960 4952 4804 4998 5000
+ 1 4955
= 4956 5002
= 4954 1
* 1 4917
+ 52 5005
* 5 4921
+ 4962 5007
= 5008 1
+ 1 5005
+ 5 5007
= 5011 8
* 5 4972
+ 4810 59
= 5013 5014
spec 74 1 1272
spec 73 4791 5016
spec 5015 232 5017
refl 5010
law 5019
subst 5012 5005 4925 5018 5020
+ 1 5007
= 5008 5022
spec 53 1 1272
refl 5006
law 5025
subst 5023 52 1 5024 5026
subst 5009 5010 4926 5021 5027
* 5 216
+ 4962 59
= 5029 5030
spec 73 51 5016
spec 5031 4917 5032
subst 5004 5006 4926 5028 5033
refl 4953
law 5035
subst 5003 4951 4926 5034 5036
subst 4957 4958 4927 5001 5037
* 4920 1
+ 59 70
= 5039 5040
spec 80 1 1272
spec 79 5 5042
spec 5041 4918 5043
subst 4924 4953 4927 5038 5044
subst 4924 4927 4807 4950 5045
* 13 3677
* 4920 3712
= 5048 5039
= 3712 1
+ 4917 51
+ 4921 51
= 5052 1
+ 51 232
+ 4791 5054
+ 4809 216
+ 51 4972
= 5056 5057
+ 4849 8
+ 4849 1
+ 5 5060
= 5059 5061
all 5062
spec 34 4791 1272
spec 5063 51 5064
spec 5058 232 5065
+ 232 51
+ 4791 5067
+ 446 51
+ 4809 5069
= 5070 4972
+ 1 446
= 3107 5072
spec 15 232 1272
spec 5073 51 5074
refl 5068
law 5076
subst 5071 5067 5054 5075 5077
+ 4921 1
+ 4809 3107
= 5079 5080
+ 4849 5
+ 5082 1
= 5083 5059
all 5084
spec 23 4791 1272
spec 5085 232 5086
spec 5081 51 5087
subst 5053 5068 5055 5078 5088
subst 5053 5055 4918 5066 5089
s 4917
= 1 5052
+ 4917 0
s 5093
+ 4921 0
s 5095
= 5096 193
add0 4917
law 5098
refl 5094
law 5100
subst 5097 5093 4917 5099 5101
addS 4917 0
law 5103
subst 5053 5094 5091 5102 5104
refl 5051
law 5106
subst 5092 5051 5091 5105 5107
= 3712 193
= 3711 1
+ 51 127
* 5111 232
* 5054 446
= 5113 1
+ 232 4791
spec 5073 4791 5074
+ 4430 4791
* 51 446
+ 5118 4809
+ 1 4809
= 5119 5120
spec 56 232 1272
refl 5117
law 5123
subst 5121 4430 232 5122 5124
* 5054 1
* 232 1
+ 55 5127
= 5126 5128
+ 51 5
* 5130 1
+ 55 59
= 5131 5132
all 5133
spec 80 51 1272
spec 5134 127 5135
spec 5129 232 5136
subst 5114 5117 5115 5125 5137
subst 5114 5115 4917 5116 5138
* 1 446
= 3711 5140
= 233 1
+ 127 51
+ 1 232
= 3095 5144
spec 15 127 1272
spec 5145 51 5146
= 1 5067
= 5067 1
+ 127 0
s 5150
+ 232 0
s 5152
= 5153 193
add0 127
law 5155
refl 5151
law 5157
subst 5154 5150 127 5156 5158
addS 127 0
law 5160
subst 5149 5151 230 5159 5161
refl 5143
law 5163
subst 5148 5143 230 5162 5164
subst 5142 5143 5111 5147 5165
refl 3676
law 5167
subst 5141 230 5111 5166 5168
subst 5110 5112 4917 5139 5169
refl 3677
law 5171
subst 5109 3676 4917 5170 5172
subst 5050 5091 5051 5108 5173
subst 5050 5051 4918 5090 5174
refl 5047
law 5176
subst 5049 3677 4918 5175 5177
= 4767 3717
spec 4273 1 4274
refl 4763
law 5181
subst 5179 8 13 5180 5182
subst 4916 5047 4919 5178 5183
subst 4916 4919 4807 5046 5184
refl 4764
law 5186
subst 4915 4763 4807 5185 5187
subst 4802 4808 4800 4913 5188
subst 4801 4764 4800 5189 5187
+ 4797 4926
+ 4812 127
+ 4811 5192
+ 17 5193
+ 5194 4929
= 5195 1
+ 4793 4796
+ 4792 5197
+ 1 5198
+ 5 5199
+ 447 5193
+ 4810 5201
+ 5 5202
+ 17 5203
= 5204 1
+ 5 5198
+ 1 5206
+ 17 5202
+ 5 5208
= 5209 8
= 5208 1
+ 5 5197
+ 4792 5212
+ 17 5201
+ 4810 5214
= 5215 4830
+ 17 4837
+ 447 25
= 5217 5218
+ 5 113
= 4865 5220
all 5221
spec 34 5 1272
spec 5222 4793 5223
spec 5219 4796 5224
refl 5213
law 5226
subst 5216 5212 4798 5225 5227
+ 17 4830
+ 4810 25
= 5229 5230
spec 5222 4792 5223
spec 5231 5197 5232
subst 5211 5213 4799 5228 5233
refl 5207
law 5235
subst 5210 5206 4799 5234 5236
spec 5222 1 5223
spec 32 5198 5238
subst 5205 5207 4800 5237 5239
+ 4796 4926
+ 5 5241
+ 5193 4929
+ 17 5243
= 5244 25
= 5243 1
+ 4793 4795
+ 4792 5247
+ 1 5248
+ 4794 5249
+ 447 5192
+ 4810 5251
+ 5 5252
+ 4811 5253
= 5254 1
+ 4794 5248
+ 1 5256
+ 4811 5252
+ 5 5258
= 5259 8
= 5258 1
+ 4794 5247
+ 4792 5262
+ 4811 5251
+ 4810 5264
= 5265 4830
+ 4811 4837
+ 4811 1
+ 447 5268
= 5267 5269
+ 4850 1
+ 5 5271
= 4853 5272
all 5273
spec 34 4794 1272
spec 5274 4793 5275
spec 5270 4795 5276
refl 5263
law 5278
subst 5266 5262 5197 5277 5279
+ 4811 4830
+ 4810 5268
= 5281 5282
spec 5274 4792 5275
spec 5283 5247 5284
subst 5261 5263 5198 5280 5285
refl 5257
law 5287
subst 5260 5256 5198 5286 5288
+ 4811 8
+ 5 5268
= 5290 5291
spec 5274 1 5275
spec 5292 5248 5293
subst 5255 5257 5199 5289 5294
+ 4795 4926
+ 4794 5296
+ 5192 4929
+ 4811 5298
= 5299 5268
= 5298 1
+ 4793 112
+ 4792 5302
+ 1 5303
+ 1091 5304
+ 447 127
+ 4810 5306
+ 5 5307
+ 4812 5308
= 5309 1
+ 1091 5303
+ 1 5311
+ 4812 5307
+ 5 5313
= 5314 8
= 5313 1
+ 1091 5302
+ 4792 5317
+ 4812 5306
+ 4810 5319
= 5320 4830
+ 4812 4837
+ 447 4846
= 5322 5323
* 112 531
+ 5325 8
+ 5325 1
+ 5 5327
= 5326 5328
all 5329
spec 34 1091 1272
spec 5330 4793 5331
spec 5324 112 5332
refl 5318
law 5334
subst 5321 5317 5247 5333 5335
+ 4812 4830
+ 4810 4846
= 5337 5338
spec 5330 4792 5331
spec 5339 5302 5340
subst 5316 5318 5248 5336 5341
refl 5312
law 5343
subst 5315 5311 5248 5342 5344
+ 4812 8
+ 5 4846
= 5346 5347
spec 5330 1 5331
spec 5348 5303 5349
subst 5310 5312 5249 5345 5350
+ 112 4926
+ 1091 5352
+ 127 4929
+ 4812 5354
= 5355 4846
= 5354 1
+ 112 4925
+ 1 5358
+ 127 4928
+ 5 5360
= 5361 8
= 5360 1
+ 112 4793
+ 4792 5364
+ 127 447
+ 4810 5366
= 5367 4830
= 128 4914
spec 15 112 1272
spec 5369 4793 5370
refl 5365
law 5372
subst 5368 5364 5302 5371 5373
+ 127 4830
+ 4810 128
= 5375 5376
+ 232 8
+ 5 3095
= 5378 5379
all 5380
spec 34 112 1272
spec 5381 4792 5382
spec 5377 4793 5383
subst 5363 5365 5303 5374 5384
refl 5359
law 5386
subst 5362 5358 5303 5385 5387
+ 127 8
+ 5 128
= 5389 5390
spec 5381 1 5382
spec 5391 4925 5392
subst 5357 5359 5304 5388 5393
refl 5353
law 5395
subst 5356 5352 5304 5394 5396
+ 5192 1
+ 4812 128
= 5398 5399
+ 5325 5
+ 5401 1
= 5402 5326
all 5403
spec 23 1091 1272
spec 5404 112 5405
spec 5400 4926 5406
subst 5301 5353 5305 5397 5407
subst 5301 5305 5249 5351 5408
refl 5297
law 5410
subst 5300 5296 5249 5409 5411
+ 5193 1
+ 4811 5398
= 5413 5414
spec 4855 4795 4856
spec 5415 4926 5416
subst 5246 5297 5250 5412 5417
subst 5246 5250 5199 5295 5418
refl 5242
law 5420
subst 5245 5241 5199 5419 5421
+ 5194 1
+ 17 5413
= 5423 5424
spec 4867 4796 4868
spec 5425 4926 5426
subst 5196 5242 5200 5422 5427
subst 5196 5200 4800 5240 5428
+ 4797 4527
+ 5194 4781
= 5431 5423
= 4781 1
* 4918 1
* 4922 5
= 5435 1
* 4917 1
+ 55 5437
* 4921 5
+ 427 5439
= 5440 1
+ 1 5437
+ 5 5439
= 5443 8
= 5439 1
* 4791 1
+ 5446 5127
* 4809 5
* 446 5
+ 5448 5449
= 5450 1
+ 4792 5127
+ 4810 5449
= 5453 4830
* 446 1
= 5455 5140
spec 66 232 1272
spec 5456 1 5457
refl 5452
law 5459
subst 5454 5127 4793 5458 5460
+ 1 5449
= 5450 5462
= 5448 1
* 127 4793
* 232 447
= 5466 1
* 1 127
* 5468 232
* 1091 1
* 5 5127
= 5470 5471
spec 86 1 1272
spec 85 127 5473
spec 5472 232 5474
* 127 1
* 5476 232
* 232 5
* 5478 446
= 5479 5140
= 5127 4793
spec 66 127 1272
spec 5481 1 5482
refl 5477
law 5484
subst 5480 5476 5468 5483 5485
= 1 5479
* 5478 1
* 232 59
= 5488 5489
* 5449 1
* 446 59
= 5491 5492
all 5493
spec 86 127 1272
spec 5494 1 5495
spec 5490 232 5496
subst 5487 5477 5465 5497 5485
subst 5467 5477 5469 5486 5498
subst 5467 5469 4792 5475 5499
* 127 5127
* 232 5449
= 5502 5127
refl 5501
law 5504
subst 5503 5127 4793 5458 5505
* 4809 1
* 232 5455
= 5507 5508
spec 5494 232 5495
spec 5509 1 5510
subst 5464 5501 5465 5506 5511
subst 5464 5465 4792 5500 5512
refl 5447
law 5514
subst 5463 5446 4792 5513 5515
subst 5451 5452 4925 5461 5516
* 4921 1
+ 5507 5455
= 5518 5519
* 5082 1
* 4849 1
+ 5522 59
= 5521 5523
all 5524
spec 80 4791 1272
spec 5525 232 5526
spec 5520 1 5527
subst 5445 5447 4925 5517 5528
refl 5442
law 5530
subst 5444 5437 4925 5529 5531
+ 1 5439
= 5440 5533
refl 5438
law 5535
subst 5534 55 1 1488 5536
subst 5441 5442 4926 5532 5537
* 4922 1
+ 55 5518
= 5539 5540
spec 5134 4917 5135
spec 5541 1 5542
subst 5436 5438 4926 5538 5543
= 4781 64
subst 5545 3677 4918 5175 4784
subst 5433 5434 4926 5544 5546
refl 5430
law 5548
subst 5432 4527 4926 5547 5549
+ 1 4781
= 4789 5551
= 4777 1
= 4777 4914
= 4776 1
= 4776 70
refl 4770
law 5557
subst 5556 3677 4918 5175 5558
subst 5555 4952 4804 4998 5559
refl 4771
law 5561
subst 5554 4770 4804 5560 5562
subst 5553 4833 4797 4871 5563
+ 4771 4527
refl 5565
law 5566
subst 5552 4771 4797 5564 5567
subst 4790 5430 5191 5550 5568
subst 4790 5191 4800 5429 5569
subst 4790 4800 4764 5190 5570
subst 4779 4527 17 4788 5571
subst 4769 4771 446 4775 5572
mp 4765 4766 5573
intro 5574
mp 4762 1272 5575
intro 5576
gen 5577
mp 4756 1272 5578
intro 5579
dne 5580
mp 4753 1272 5581
intro 5582
gen 5583
mp 401 4748 5584
intro 5585
dne 5586
mp 848 4742 5587
intro 5588
intro 5589
intro 5590
gen 5591
gen 5592
gen 5593
gen 5594
gen 5595
mp 858 4735 5596
intro 5597
* 954 260
+ 112 5599
= 5600 1
* 1 1278
* 17 112
* 1 5603
* 112 112
* 17 5605
* 1 5606
+ 17 5603
+ 5 5608
+ 5607 5609
+ 5604 5610
+ 5602 5611
+ 64 5612
* 5 260
+ 5614 112
* 5615 230
+ 5616 17
= 1 5617
= 5617 1
+ 5607 5608
+ 5604 5620
+ 5602 5621
+ 64 5622
+ 5623 5
* 5 17
* 5 1906
* 5 1489
* 127 127
* 112 5628
* 5 5629
+ 112 1489
+ 5630 5631
+ 5627 5632
+ 5626 5633
+ 5625 5634
+ 5635 17
= 5636 1
+ 5622 5
+ 64 5638
+ 5634 17
+ 5625 5640
+ 5625 1
= 5641 5642
= 5640 1
+ 5621 5
+ 5602 5645
+ 5633 17
+ 5626 5647
+ 5626 1
= 5648 5649
= 5647 1
+ 5620 5
+ 5604 5652
+ 5632 17
+ 5627 5654
+ 5627 1
= 5655 5656
= 5654 1
+ 5608 5
+ 5607 5659
+ 5631 17
+ 5630 5661
+ 5630 1
= 5662 5663
= 5661 1
+ 5 5603
+ 17 5666
+ 112 25
+ 17 113
= 5668 5669
all 5391
spec 34 17 1272
spec 5671 5 5672
spec 5670 5603 5673
+ 5603 5
+ 17 5675
+ 1489 17
+ 112 5677
= 5678 113
+ 1489 1
+ 1 1489
= 5680 5681
spec 15 5603 1272
spec 5682 5 5683
refl 5676
law 5685
subst 5679 5675 5666 5684 5686
+ 5631 1
+ 112 5680
= 5688 5689
+ 3185 1
= 5691 5389
all 5692
spec 23 17 1272
spec 5693 5603 5694
spec 5690 5 5695
subst 5665 5676 5667 5687 5696
subst 5665 5667 5609 5674 5697
refl 5660
law 5699
subst 5664 5659 5609 5698 5700
+ 5632 1
+ 5630 5688
= 5702 5703
* 232 232
* 127 5705
* 17 5706
+ 5707 5
+ 5708 1
+ 5707 8
= 5709 5710
all 5711
spec 23 5607 1272
spec 5712 5608 5713
spec 5704 5 5714
subst 5658 5660 5610 5701 5715
refl 5653
law 5717
subst 5657 5652 5610 5716 5718
+ 5633 1
+ 5627 5702
= 5720 5721
* 17 4791
+ 5723 5
+ 5724 1
+ 5723 8
= 5725 5726
all 5727
spec 23 5604 1272
spec 5728 5620 5729
spec 5722 5 5730
subst 5651 5653 5611 5719 5731
refl 5646
law 5733
subst 5650 5645 5611 5732 5734
+ 5634 1
+ 5626 5720
= 5736 5737
* 17 1060
+ 5739 5
+ 5740 1
+ 5739 8
= 5741 5742
all 5743
spec 23 5602 1272
spec 5744 5621 5745
spec 5738 5 5746
subst 5644 5646 5612 5735 5747
refl 5639
law 5749
subst 5643 5638 5612 5748 5750
+ 5635 1
+ 5625 5736
= 5752 5753
+ 5675 1
+ 5603 8
= 5755 5756
all 5757
spec 23 64 1272
spec 5758 5622 5759
spec 5754 5 5760
subst 5637 5639 5613 5751 5761
= 5617 42
= 5616 1
+ 5604 17
+ 64 5765
+ 51 112
* 5766 5767
+ 5627 112
+ 5625 5769
* 5770 5111
= 5771 1
+ 64 5602
+ 5773 5621
+ 5625 5626
+ 5775 1
+ 5625 5649
= 5776 5777
spec 5758 5602 5759
spec 5778 5621 5779
* 64 5767
* 5765 5767
+ 5781 5782
* 5625 5111
* 5769 5111
+ 5784 5785
= 5786 1
+ 5773 5782
+ 5775 5785
= 5789 5776
= 5785 1
+ 5604 5607
+ 5792 5608
+ 5627 5630
+ 5794 1
+ 5627 5663
= 5795 5796
spec 5728 5607 5729
spec 5797 5608 5798
* 5604 5767
* 17 5767
+ 5800 5801
* 5627 5111
* 112 5111
+ 5803 5804
= 5805 1
+ 5792 5801
+ 5794 5804
= 5808 5795
= 5804 1
+ 4965 5603
* 112 51
+ 5812 1489
= 5813 5681
spec 53 17 1272
refl 5811
law 5816
subst 5814 4965 17 5815 5817
* 112 216
+ 5812 684
= 5819 5820
* 127 8
+ 269 5476
= 5822 5823
all 5824
spec 74 17 1272
spec 5825 51 5826
spec 5821 112 5827
subst 5810 5811 5608 5818 5828
refl 5807
law 5830
subst 5809 5801 5608 5829 5831
+ 1 5804
= 5805 5833
= 5803 1
* 5604 51
* 5604 112
+ 5836 5837
* 5627 51
* 5627 127
+ 5839 5840
= 5841 1
+ 5604 5837
+ 5627 5840
= 5844 5656
= 5840 1
* 5603 112
* 1 5847
* 1489 127
* 5 5849
= 5850 59
* 1489 1
* 112 5476
= 5852 5853
* 269 1
* 127 59
= 5855 5856
all 5857
spec 86 17 1272
spec 5858 112 5859
spec 5854 112 5860
refl 5848
law 5862
subst 5851 5847 5606 5861 5863
* 5627 1
* 5 5852
= 5865 5866
spec 85 5603 5473
spec 5867 112 5868
subst 5846 5848 5607 5864 5869
refl 5843
law 5871
subst 5845 5837 5607 5870 5872
+ 1 5840
= 5841 5874
spec 53 5604 1272
refl 5838
law 5877
subst 5875 5836 5604 5876 5878
subst 5842 5843 5792 5873 5879
* 5627 216
+ 5839 5865
= 5881 5882
* 5723 8
* 5723 5
* 5723 1
+ 5885 5886
= 5884 5887
all 5888
spec 74 5604 1272
spec 5889 51 5890
spec 5883 112 5891
subst 5835 5838 5792 5880 5892
refl 5802
law 5894
subst 5834 5800 5792 5893 5895
subst 5806 5807 5793 5832 5896
* 5769 1
+ 5865 684
= 5898 5899
* 5724 1
+ 5886 59
= 5901 5902
all 5903
spec 80 5604 1272
spec 5904 17 5905
spec 5900 5767 5906
subst 5791 5802 5793 5897 5907
subst 5791 5793 5621 5799 5908
refl 5788
law 5910
subst 5790 5782 5621 5909 5911
+ 1 5785
= 5786 5913
= 5784 1
* 64 51
* 64 112
+ 5916 5917
* 5625 51
* 5625 127
+ 5919 5920
= 5921 1
+ 64 5917
+ 5625 5920
= 5924 5642
* 5625 1
* 5 70
= 5926 5927
spec 85 5 5473
spec 5928 112 5929
refl 5923
law 5931
subst 5925 5917 5602 5930 5932
+ 1 5920
= 5921 5934
spec 53 64 1272
refl 5918
law 5937
subst 5935 5916 64 5936 5938
subst 5922 5923 5773 5933 5939
* 5625 216
+ 5919 5926
= 5941 5942
* 5603 8
* 5603 5
* 5603 1
+ 5945 5946
= 5944 5947
all 5948
spec 74 64 1272
spec 5949 51 5950
spec 5943 112 5951
subst 5915 5918 5773 5940 5952
refl 5783
law 5954
subst 5914 5781 5773 5953 5955
subst 5787 5788 5774 5912 5956
* 5770 1
+ 5926 5898
= 5958 5959
* 5675 1
+ 5946 59
= 5961 5962
all 5963
spec 80 64 1272
spec 5964 5765 5965
spec 5960 5767 5966
subst 5772 5783 5774 5957 5967
subst 5772 5774 5623 5780 5968
* 5766 253
* 5770 230
= 5971 5958
= 230 1
+ 112 51
spec 5369 51 5370
= 1 5143
= 5143 1
+ 112 0
s 5978
= 5151 193
add0 112
law 5981
refl 5979
law 5983
subst 5980 5978 112 5982 5984
addS 112 0
law 5986
subst 5977 5979 253 5985 5987
refl 5974
law 5989
subst 5976 5974 253 5988 5990
subst 5973 5974 5767 5975 5991
refl 5970
law 5993
subst 5972 253 5767 5992 5994
* 1 230
= 5616 5996
= 5615 1
+ 64 5604
+ 5999 17
+ 5625 5627
+ 6001 1
+ 5625 5656
= 6002 6003
spec 5758 5604 5759
spec 6004 17 6005
= 5615 3386
= 5614 1
* 1 5666
* 5 25
+ 5625 59
= 6010 6011
spec 73 5 5016
spec 6012 5603 6013
= 5614 59
= 260 1
= 260 42
= 5476 5468
spec 66 112 1272
spec 6018 17 6019
refl 827
law 6021
subst 6017 299 5603 6020 6022
subst 6016 5675 5666 5684 6023
refl 830
law 6025
subst 6015 827 5666 6024 6026
subst 6008 6009 5999 6014 6027
refl 831
law 6029
subst 6007 830 5999 6028 6030
subst 5998 6000 5766 6006 6031
refl 832
law 6033
subst 5997 831 5766 6032 6034
subst 5764 5970 5768 5995 6035
subst 5764 5768 5623 5969 6036
refl 833
law 6038
subst 5763 832 5623 6037 6039
subst 5619 5624 5613 5762 6040
subst 5618 833 5613 6041 6039
+ 5607 5666
+ 5604 6043
+ 5602 6044
+ 64 6045
+ 17 6046
+ 17 1489
+ 5630 6048
+ 5627 6049
+ 5626 6050
+ 5625 6051
+ 112 6052
= 6053 1
+ 17 6045
+ 64 6055
+ 112 6051
+ 5625 6057
= 6058 5642
= 6057 1
+ 17 6044
+ 5602 6061
+ 112 6050
+ 5626 6063
= 6064 5649
= 6063 1
+ 17 6043
+ 5604 6067
+ 112 6049
+ 5627 6069
= 6070 5656
= 6069 1
+ 5607 5667
+ 112 6048
+ 5630 6074
= 6075 5663
refl 6073
law 6077
subst 6076 5667 5609 5674 6078
+ 112 5663
+ 5630 113
= 6080 6081
spec 5671 5607 5672
spec 6082 5666 6083
subst 6072 6073 5610 6079 6084
refl 6068
law 6086
subst 6071 6067 5610 6085 6087
+ 112 5656
+ 5627 113
= 6089 6090
spec 5671 5604 5672
spec 6091 6043 6092
subst 6066 6068 5611 6088 6093
refl 6062
law 6095
subst 6065 6061 5611 6094 6096
+ 112 5649
+ 5626 113
= 6098 6099
spec 5671 5602 5672
spec 6100 6044 6101
subst 6060 6062 5612 6097 6102
refl 6056
law 6104
subst 6059 6055 5612 6103 6105
+ 112 5642
+ 5625 113
= 6107 6108
spec 5671 64 5672
spec 6109 6045 6110
subst 6054 6056 5613 6106 6111
= 5600 113
= 5599 1
+ 1 630
+ 51 6115
* 6116 5666
+ 5 1540
+ 51 6118
* 6119 6048
= 6120 1
+ 5602 5792
+ 64 6122
+ 5666 6123
+ 5626 5794
+ 5625 6125
+ 6048 6126
= 6127 1
+ 5607 5603
+ 5604 6129
+ 5602 6130
+ 64 6131
+ 5 6132
+ 5630 1489
+ 5627 6134
+ 5626 6135
+ 5625 6136
+ 17 6137
= 6138 1
+ 5 6131
+ 64 6140
+ 17 6136
+ 5625 6142
= 6143 5642
= 6142 1
+ 5 6130
+ 5602 6146
+ 17 6135
+ 5626 6148
= 6149 5649
= 6148 1
+ 5 6129
+ 5604 6152
+ 17 6134
+ 5627 6154
= 6155 5656
+ 17 5663
+ 5630 25
= 6157 6158
spec 5222 5607 5223
spec 6159 5603 6160
refl 6153
law 6162
subst 6156 6152 6043 6161 6163
+ 17 5656
+ 5627 25
= 6165 6166
spec 5222 5604 5223
spec 6167 6129 6168
subst 6151 6153 6044 6164 6169
refl 6147
law 6171
subst 6150 6146 6044 6170 6172
+ 17 5649
+ 5626 25
= 6174 6175
spec 5222 5602 5223
spec 6176 6130 6177
subst 6145 6147 6045 6173 6178
refl 6141
law 6180
subst 6144 6140 6045 6179 6181
+ 17 5642
+ 5625 25
= 6183 6184
spec 5222 64 5223
spec 6185 6131 6186
subst 6139 6141 6046 6182 6187
+ 5603 6123
+ 5 6189
+ 1489 6126
+ 17 6191
= 6192 25
= 6191 1
+ 5603 6122
+ 64 6195
+ 1489 6125
+ 5625 6197
= 6198 5642
= 6197 1
+ 5603 5792
+ 5602 6201
+ 1489 5794
+ 5626 6203
= 6204 5649
= 6203 1
+ 5603 5607
+ 5604 6207
+ 1489 5630
+ 5627 6209
= 6210 5656
spec 5682 5607 5683
refl 6208
law 6213
subst 6211 6207 6129 6212 6214
+ 1489 5656
+ 5627 5680
= 6216 6217
+ 4791 8
+ 4791 1
+ 5 6220
= 6219 6221
all 6222
spec 34 5603 1272
spec 6223 5604 6224
spec 6218 5607 6225
subst 6206 6208 6130 6215 6226
refl 6202
law 6228
subst 6205 6201 6130 6227 6229
+ 1489 5649
+ 5626 5680
= 6231 6232
spec 6223 5602 6224
spec 6233 5792 6234
subst 6200 6202 6131 6230 6235
refl 6196
law 6237
subst 6199 6195 6131 6236 6238
+ 1489 5642
+ 5625 5680
= 6240 6241
spec 6223 64 6224
spec 6242 6122 6243
subst 6194 6196 6132 6239 6244
refl 6190
law 6246
subst 6193 6189 6132 6245 6247
+ 6048 1
+ 17 5680
= 6249 6250
spec 4867 5603 4868
spec 6251 6123 6252
subst 6128 6190 6133 6248 6253
subst 6128 6133 6046 6188 6254
* 51 5666
* 6115 5666
+ 6256 6257
* 51 6048
* 6118 6048
+ 6259 6260
= 6261 1
+ 5666 6257
+ 6048 6260
= 6264 6249
= 6260 1
+ 5602 5607
+ 5999 6267
+ 5626 5630
+ 6001 6269
= 6270 1
+ 5604 6267
+ 64 6272
+ 5627 6269
+ 5625 6274
= 6275 5642
+ 5627 5649
+ 5626 5656
= 6277 6278
+ 5723 1
+ 5 6280
= 5726 6281
all 6282
spec 34 5604 1272
spec 6283 5602 6284
spec 6279 5607 6285
refl 6273
law 6287
subst 6276 6272 6122 6286 6288
spec 6004 6267 6005
subst 6271 6273 6123 6289 6290
* 630 5666
+ 6009 6292
* 5 6048
* 1540 6048
+ 6294 6295
= 6296 1
+ 5999 6292
+ 6001 6295
= 6299 6002
= 6295 1
* 630 5
* 630 5603
+ 6302 6303
* 1540 17
* 1540 1489
+ 6305 6306
= 6307 1
+ 5602 6303
+ 5626 6306
= 6310 5649
= 6306 1
* 112 5603
* 1 6313
* 127 1489
* 5 6315
= 6316 59
= 6315 1
* 299 112
* 259 127
= 6320 5468
refl 6319
law 6322
subst 6321 299 5603 6020 6323
= 1 6320
* 259 1
* 127 684
= 6326 6327
all 5490
spec 86 112 1272
spec 6329 17 6330
spec 6328 112 6331
subst 6325 6319 6313 6332 6323
subst 6318 6319 5847 6324 6333
subst 6318 5847 5606 5861 6334
refl 6314
law 6336
subst 6317 6313 5606 6335 6337
* 1540 1
* 5 5476
= 6339 6340
spec 85 112 5473
spec 6341 5603 6342
subst 6312 6314 5607 6338 6343
refl 6309
law 6345
subst 6311 6303 5607 6344 6346
+ 1 6306
= 6307 6348
= 6305 1
* 1 148
* 5 146
= 6352 59
spec 6018 5 6019
refl 6351
law 6355
subst 6353 148 1278 6354 6356
spec 6341 5 6342
subst 6350 6351 5602 6357 6358
refl 6304
law 6360
subst 6349 6302 5602 6359 6361
subst 6308 6309 6267 6347 6362
* 1540 25
+ 6305 6339
= 6364 6365
* 17 232
* 6367 8
* 6367 5
* 6367 1
+ 6369 6370
= 6368 6371
all 6372
spec 74 630 1272
spec 6373 5 6374
spec 6366 5603 6375
subst 6301 6304 6267 6363 6376
refl 6298
law 6378
subst 6300 6292 6267 6377 6379
+ 1 6295
= 6296 6381
refl 6293
law 6383
subst 6382 6009 5999 6014 6384
subst 6297 6298 6268 6380 6385
* 6118 1
+ 59 6339
= 6387 6388
spec 79 630 5042
spec 6389 5666 6390
subst 6266 6293 6268 6386 6391
subst 6266 6268 6123 6291 6392
refl 6263
law 6394
subst 6265 6257 6123 6393 6395
+ 1 6260
= 6261 6397
= 6259 1
* 51 5603
+ 427 6400
* 51 1489
+ 2117 6402
= 6403 1
+ 5 6400
+ 17 6402
= 6406 25
spec 56 5603 1272
refl 6405
law 6409
subst 6407 6400 5603 6408 6410
+ 1 6402
= 6403 6412
spec 56 5 1272
refl 6401
law 6415
subst 6413 427 5 6414 6416
subst 6404 6405 5666 6411 6417
* 51 25
+ 2117 55
= 6419 6420
* 51 8
+ 427 55
= 6422 6423
all 6424
spec 74 51 1272
spec 6425 5 6426
spec 6421 5603 6427
subst 6399 6401 5666 6418 6428
refl 6258
law 6430
subst 6398 6256 5666 6429 6431
subst 6262 6263 6124 6396 6432
* 6119 1
+ 55 6387
= 6434 6435
spec 5134 6115 5135
spec 6436 5666 6437
subst 6121 6258 6124 6433 6438
subst 6121 6124 6046 6255 6439
* 6116 827
* 6119 260
= 6442 6434
refl 6441
law 6444
subst 6443 827 5666 6024 6445
* 1 260
= 5599 6447
= 954 1
+ 6115 51
+ 6118 51
= 6451 1
+ 51 630
+ 1 6453
+ 5 216
+ 51 8
= 6455 6456
spec 34 1 1272
spec 33 51 6458
spec 6457 630 6459
+ 630 51
+ 1 6461
+ 1540 51
+ 5 6463
= 6464 8
+ 1540 1
+ 1 1540
= 6466 6467
spec 15 630 1272
spec 6468 51 6469
refl 6462
law 6471
subst 6465 6461 6453 6470 6472
+ 6118 1
+ 5 6466
= 6474 6475
spec 22 630 4910
spec 6476 51 6477
subst 6452 6462 6454 6473 6478
subst 6452 6454 6116 6460 6479
s 6115
= 1 6451
+ 6115 0
s 6483
+ 6118 0
s 6485
= 6486 193
add0 6115
law 6488
refl 6484
law 6490
subst 6487 6483 6115 6489 6491
addS 6115 0
law 6493
subst 6452 6484 6481 6492 6494
refl 6450
law 6496
subst 6482 6450 6481 6495 6497
= 954 193
= 238 1
* 5767 1
* 5111 5
= 6502 1
+ 55 684
+ 427 269
= 6505 1
+ 1 684
+ 5 269
= 6508 8
spec 6018 1 6019
refl 6507
law 6511
subst 6509 684 630 6510 6512
+ 1 269
= 6505 6514
refl 6504
law 6516
subst 6515 55 1 1488 6517
subst 6506 6507 6115 6513 6518
* 5111 1
+ 55 5476
= 6520 6521
spec 5134 112 5135
spec 6522 1 6523
subst 6503 6504 6115 6519 6524
= 238 64
refl 335
law 6527
subst 6526 253 5767 5992 6528
subst 6500 6501 6115 6525 6529
refl 826
law 6531
subst 6499 335 6115 6530 6532
subst 6449 6481 6450 6498 6533
subst 6449 6450 6116 6480 6534
refl 828
law 6536
subst 6448 826 6116 6535 6537
subst 6114 6441 6117 6446 6538
subst 6114 6117 6046 6440 6539
refl 829
law 6541
subst 6113 828 6046 6540 6542
subst 5601 6047 5613 6112 6543
subst 5601 5613 833 6042 6544
gen 6545
gen 6546
gen 6547
gen 6548
mp 838 5598 6549
intro 6550
imp 807 4300
all 6552
imp 6553 89
all 6554
imp 6555 89
imp 204 6556
all 6557
spec 6557 1 1272
spec 92 1 1272
mp 92 6559 6560
intro 6561
imp 347 4300
all 6563
imp 6564 89
all 6565
imp 6566 89
imp 226 6567
imp 6557 6568
all 6569
= 7 0
imp 6571 89
all 6572
imp 6573 89
imp 6574 816
all 6575
imp 6576 89
all 6577
imp 6578 89
imp 97 6579
ind 6557
* 6 112
s 6582
* 6583 1
* 363 0
s 6585
= 6584 6586
imp 6587 89
all 6588
imp 6589 89
imp 6574 6590
all 6591
spec 6577 0 1272
spec 181 1 1272
imp 97 186
imp 445 6595
= 254 17
imp 6597 89
all 6598
imp 6599 89
imp 108 1714
imp 6600 6601
all 6602
spec 125 193 1272
spec 6603 0 6604
spec 6596 1 6605
mp 6574 6606 1272
spec 97 1 1272
mp 97 6607 6608
mp 180 6594 6609
intro 6610
dne 6611
intro 6612
gen 6613
mp 6592 6593 6614
intro 6615
intro 6616
mp 6580 6581 6617
spec 4236 5 4237
mp 102 6619 4239
mp 226 6620 1272
mp 204 1272 6621
= 7 230
imp 6623 89
all 6624
imp 6625 89
* 3712 17
s 6627
= 4310 6628
imp 6629 89
all 6630
imp 6631 89
imp 6626 6632
all 6633
imp 6634 89
all 6635
imp 6636 89
* 768 5
= 6638 4528
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
= 113 112
imp 6645 89
all 6646
imp 6647 89
* 878 5
= 6649 4540
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 298 6656
imp 4466 6657
imp 3710 6658
imp 3703 6659
imp 3270 3760
imp 220 6661
all 6662
* 973 5
s 4566
= 6664 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 226 6672
imp 3841 6673
imp 6663 6674
imp 3756 6675
all 6676
= 216 531
imp 6678 89
all 6679
imp 6680 89
= 59 583
imp 6682 89
all 6683
imp 6684 89
imp 752 6685
imp 220 6686
all 6687
* 1005 5
* 2951 1
s 6690
= 6689 6691
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 226 6698
imp 763 6699
imp 6688 6700
imp 6681 6701
all 6702
all 6703
spec 784 112 1272
spec 6704 17 6705
spec 6677 17 6706
spec 6660 5 6707
mp 748 6708 1272
mp 759 6709 1272
spec 92 17 1272
mp 6648 6710 6711
mp 1027 6712 1272
= 7 233
imp 6714 89
all 6715
imp 6716 89
* 4671 17
s 6718
= 4703 6719
imp 6720 89
all 6721
imp 6722 89
imp 6717 6723
all 6724
imp 6725 89
all 6726
imp 6727 89
= 7 526
imp 6729 89
all 6730
imp 6731 89
* 3985 1
* 4016 17
s 6734
= 6733 6735
imp 6736 89
all 6737
imp 6738 89
imp 6732 6739
all 6740
imp 6741 89
all 6742
imp 6743 89
* 127 6719
+ 6745 17
* 4671 6746
s 6747
= 4703 6748
imp 6749 89
all 6750
imp 6751 89
imp 6717 6752
all 6753
* 17 4528
+ 6755 1
spec 6742 6756 1272
* 1005 1
= 6758 5
imp 6759 89
all 6760
imp 6761 89
s 4781
* 4364 6763
* 112 6763
+ 6765 5
* 3712 6766
s 6767
= 1 6748
* 4671 1
s 6770
* 127 6771
+ 6772 1
* 4671 6773
s 6774
* 4673 6771
= 6775 6776
* 4016 1
s 6778
* 5 6779
+ 6780 1
* 4016 6781
s 6782
* 4016 5
s 6784
* 6785 6779
= 6783 6786
all 6787
spec 795 3712 1272
spec 6788 112 6789
spec 6777 5 6790
refl 6768
law 6792
subst 6769 6768 6764 6791 6793
= 1 127
imp 6795 89
* 4673 6719
= 4703 6797
imp 6798 89
all 6799
imp 6800 89
* 4016 232
s 6802
= 6758 6803
imp 6804 89
all 6805
imp 6806 89
* 6803 5
= 6758 6808
imp 6809 89
all 6810
imp 6811 89
imp 6807 6812
= 4623 17
imp 6814 89
all 6815
imp 6816 89
= 4623 69
imp 6818 89
all 6819
imp 6820 89
imp 6817 6821
all 6822
* 193 446
s 6824
spec 695 6825 1272
spec 6823 4364 6826
spec 6813 6763 6827
= 6733 6803
imp 6829 89
all 6830
imp 6831 89
imp 4700 6832
spec 6833 1 1272
spec 210 1 1272
spec 209 127 6835
spec 698 1 1272
spec 697 127 6837
mp 6717 6838 1272
mp 3103 6836 6839
mp 6796 6840 1272
mp 268 6834 6841
mp 4707 6828 6842
mp 6801 1272 6843
intro 6844
* 4016 112
s 6846
* 6803 6847
= 6733 6848
imp 6849 89
all 6850
imp 6851 89
= 1 5
refl 1
law 6854
subst 6853 1 127 1272 6855
* 526 583
s 6857
* 6858 1
= 6859 5
imp 6860 89
all 6861
imp 6862 89
* 6763 4364
= 1 6797
* 4673 1
* 1 4673
= 6866 6867
spec 66 4364 1272
spec 6868 6763 6869
refl 6764
law 6871
subst 6865 6764 6864 6870 6872
* 2921 1
= 6874 6719
imp 6875 89
all 6876
imp 6877 89
= 6859 6847
imp 6879 89
all 6880
imp 6881 89
* 6847 5
= 6859 6883
imp 6884 89
all 6885
imp 6886 89
imp 6882 6887
* 1753 1010
s 6889
* 6890 1
= 6891 17
imp 6892 89
all 6893
imp 6894 89
= 6891 69
imp 6896 89
all 6897
imp 6898 89
imp 6895 6899
all 6900
spec 695 2892 1272
spec 6901 6763 6902
spec 6888 4364 6903
* 2892 17
= 6905 6763
spec 6876 17 1272
mp 6906 6907 1272
intro 6908
mp 6878 6904 6909
subst 6863 6864 6764 6873 6910
subst 6852 127 1 6856 6911
mp 6801 1272 6912
intro 6913
mp 6796 6845 6914
intro 6915
dne 6916
subst 6762 6764 6768 6794 6917
intro 6918
gen 6919
mp 6754 6757 6920
intro 6921
mp 6744 1272 6922
intro 6923
gen 6924
mp 6641 1272 6925
intro 6926
dne 6927
mp 6728 1272 6928
intro 6929
gen 6930
mp 6644 6713 6931
intro 6932
dne 6933
mp 6637 1272 6934
intro 6935
gen 6936
mp 6555 6622 6937
intro 6938
dne 6939
intro 6940
intro 6941
gen 6942
mp 6570 6618 6943
mp 6558 6562 6944
intro 6945
intro 6946
gen 6947
gen 6948
mp 825 6551 6949
intro 6950
s 148
* 17 6952
+ 6953 5
* 112 6954
s 6955
= 6956 1
* 17 17
* 5 6958
* 1 6959
* 1 17
+ 6961 5625
+ 6960 6962
+ 51 6963
s 299
* 6965 6952
= 1 6966
= 6966 1
+ 51 5625
+ 51 6961
* 6969 6970
+ 51 5603
+ 51 1278
* 6972 6973
= 6974 1
+ 6960 5625
+ 6970 6976
* 5 5606
+ 6978 5603
+ 6973 6979
= 6980 1
+ 6961 6976
+ 51 6982
+ 1278 6979
+ 51 6984
= 6985 216
+ 6978 1
+ 1278 6987
+ 6978 1279
= 6988 6989
+ 1906 8
+ 1906 1
+ 5 6992
= 6991 6993
all 6994
spec 34 6961 1272
spec 6995 6960 6996
spec 6990 5625 6997
refl 6983
law 6999
subst 6986 6982 6963 6998 7000
+ 6973 1
+ 51 1279
= 7002 7003
+ 5130 1
= 7005 6456
all 7006
spec 23 51 1272
spec 7007 6961 7008
spec 7004 6976 7009
subst 6981 6983 6964 7001 7010
* 51 6970
* 5625 6970
+ 7012 7013
* 51 6973
* 5603 6973
+ 7015 7016
= 7017 1
+ 6970 7013
+ 6973 7016
= 7020 7002
= 7016 1
+ 5625 6960
+ 5603 1
+ 1 5603
= 7024 7025
spec 15 5625 1272
spec 7026 6960 7027
* 5625 6961
+ 5919 7029
* 5603 51
* 5603 1278
+ 7031 7032
= 7033 1
+ 5625 7029
+ 5603 7032
= 7036 7024
= 7032 1
* 1 6958
* 5 7039
* 5 5605
* 17 7041
= 7042 1
* 64 6958
spec 5928 6958 5929
* 59 6958
* 69 5605
* 1 5605
= 7047 7048
= 70 6961
spec 66 5 1272
spec 7050 1 7051
refl 7046
law 7053
subst 7049 59 64 7052 7054
= 1 7047
* 148 1
* 112 59
= 7057 7058
all 7059
spec 86 5 1272
spec 7060 1 7061
spec 84 6958 7062
subst 7056 7046 7040 7063 7054
subst 7043 7046 7044 7055 7064
subst 7043 7044 6960 7045 7065
* 17 6961
* 5 7067
* 112 1278
* 17 7069
= 7070 70
= 7069 1
* 6961 17
* 1278 1
* 5 684
= 7074 7075
spec 85 17 5473
spec 7076 17 7077
* 70 17
* 148 112
= 7080 630
= 684 630
spec 66 17 1272
spec 7082 1 7083
refl 7079
law 7085
subst 7081 70 6961 7084 7086
= 1 7080
spec 5858 1 5859
spec 7059 17 7089
subst 7088 7079 7067 7090 7086
subst 7072 7079 7073 7087 7091
subst 7072 7073 7039 7078 7092
refl 7068
law 7094
subst 7071 7067 7039 7093 7095
* 17 684
= 5946 7097
spec 7060 17 7061
spec 7098 6961 7099
subst 7038 7068 7040 7096 7100
subst 7038 7040 6960 7066 7101
refl 7035
law 7103
subst 7037 7029 6960 7102 7104
+ 1 7032
= 7033 7106
spec 53 5625 1272
refl 7030
law 7109
subst 7107 5919 5625 7108 7110
subst 7034 7035 7023 7105 7111
* 5603 216
+ 7031 5946
= 7113 7114
* 1489 8
* 1489 5
+ 7117 5852
= 7116 7118
all 7119
spec 74 5625 1272
spec 7120 51 7121
spec 7115 6961 7122
subst 7022 7030 7023 7112 7123
subst 7022 7023 6976 7028 7124
refl 7019
law 7126
subst 7021 7013 6976 7125 7127
+ 1 7016
= 7017 7129
= 7015 1
* 51 6961
+ 1569 7132
* 51 1278
+ 1569 7134
= 7135 1
+ 51 7132
+ 51 7134
= 7138 216
spec 56 6961 1272
refl 7137
law 7141
subst 7139 7132 6961 7140 7142
+ 1 7134
= 7135 7144
refl 7133
law 7146
subst 7145 1569 51 1651 7147
subst 7136 7137 6970 7143 7148
* 51 216
+ 1569 55
= 7150 7151
spec 6425 51 6426
spec 7152 6961 7153
subst 7131 7133 6970 7149 7154
refl 7014
law 7156
subst 7130 7012 6970 7155 7157
subst 7018 7019 6977 7128 7158
* 6972 1
+ 55 5946
= 7160 7161
spec 5134 5625 5135
spec 7162 6970 7163
subst 6975 7014 6977 7159 7164
subst 6975 6977 6964 7011 7165
* 6969 786
* 6972 6952
= 7168 7160
= 6952 1
+ 6961 51
+ 1 1278
= 1279 7172
spec 15 6961 1272
spec 7173 51 7174
s 6961
+ 1278 51
= 1 7177
= 7177 1
+ 6961 0
s 7180
+ 1278 0
s 7182
= 7183 193
add0 6961
law 7185
refl 7181
law 7187
subst 7184 7180 6961 7186 7188
addS 6961 0
law 7190
subst 7179 7181 7176 7189 7191
refl 7171
law 7193
subst 7178 7171 7176 7192 7194
= 6952 193
refl 786
law 7197
subst 7196 70 6961 7084 7198
subst 7170 7176 7171 7195 7199
subst 7170 7171 6970 7175 7200
refl 7167
law 7202
subst 7169 786 6970 7201 7203
* 1 6952
= 6966 7205
= 6965 1
+ 5625 51
spec 7026 51 7027
s 5625
+ 5603 51
= 1 7211
= 7211 1
+ 5625 0
s 7214
+ 5603 0
s 7216
= 7217 193
add0 5625
law 7219
refl 7215
law 7221
subst 7218 7214 5625 7220 7222
addS 5625 0
law 7224
subst 7213 7215 7210 7223 7225
refl 7208
law 7227
subst 7212 7208 7210 7226 7228
= 6965 193
spec 7082 5 7083
refl 791
law 7232
subst 7230 69 5625 7231 7233
subst 7207 7210 7208 7229 7234
subst 7207 7208 6969 7209 7235
refl 792
law 7237
subst 7206 791 6969 7236 7238
subst 6968 7167 6971 7204 7239
subst 6968 6971 6964 7166 7240
subst 6967 792 6964 7241 7238
+ 6963 51
+ 1278 5603
+ 6978 7244
+ 7245 51
= 7246 1
+ 51 6962
+ 6960 7248
+ 6978 216
+ 51 6987
= 7250 7251
* 17 5629
+ 7253 8
+ 7253 1
+ 5 7255
= 7254 7256
all 7257
spec 34 6960 1272
spec 7258 51 7259
spec 7252 6962 7260
+ 6962 51
+ 6960 7262
+ 7244 51
+ 6978 7264
= 7265 6987
= 7264 1
+ 6961 6969
+ 1278 216
= 7269 7003
spec 6995 51 6996
spec 7270 5625 7271
+ 6961 7208
+ 1278 7211
= 7274 1279
refl 7273
law 7276
subst 7275 7208 6969 7209 7277
+ 7244 1
+ 1278 7024
= 7279 7280
+ 1906 5
+ 7282 1
= 7283 6991
all 7284
spec 23 6961 1272
spec 7285 5625 7286
spec 7281 51 7287
subst 7267 7273 7268 7278 7288
subst 7267 7268 7248 7272 7289
refl 7263
law 7291
subst 7266 7262 7248 7290 7292
+ 7245 1
+ 6978 7279
= 7294 7295
+ 7253 5
+ 7297 1
= 7298 7254
all 7299
spec 23 6960 1272
spec 7300 6962 7301
spec 7296 51 7302
subst 7247 7263 7249 7293 7303
subst 7247 7249 6964 7261 7304
s 6963
= 1 7246
+ 6963 0
s 7308
+ 7245 0
s 7310
= 7311 193
add0 6963
law 7313
refl 7309
law 7315
subst 7312 7308 6963 7314 7316
addS 6963 0
law 7318
subst 7247 7309 7306 7317 7319
refl 7243
law 7321
subst 7307 7243 7306 7320 7322
= 6956 193
= 6955 1
* 1 5625
+ 7326 5
+ 1 7327
* 17 7328
* 5 5603
+ 7330 17
+ 5 7331
* 112 7332
= 7333 1
* 17 7327
+ 70 7335
* 112 7331
+ 148 7337
= 7338 1
+ 6961 7335
+ 1278 7337
= 7341 1279
= 7337 1
* 17 7326
+ 7344 69
* 112 7330
+ 7346 299
= 7347 1
+ 6960 69
+ 6978 299
= 7350 6987
refl 7349
law 7352
subst 7351 69 5625 7231 7353
+ 1 299
= 7347 7355
= 7346 1
* 17 5625
* 1 7358
* 5 6313
= 7360 59
= 6313 1
* 5625 17
spec 7098 17 7099
* 69 17
= 6319 630
refl 7365
law 7367
subst 7366 69 5625 7231 7368
= 1 6319
* 299 1
* 112 70
= 7371 7372
spec 5858 5 5859
spec 7373 17 7374
subst 7370 7365 7358 7375 7368
subst 7362 7365 7363 7369 7376
subst 7362 7363 6959 7364 7377
refl 7359
law 7379
subst 7361 7358 6959 7378 7380
* 6961 5625
spec 7076 5625 7077
* 70 5625
* 148 5603
= 7385 5604
refl 7384
law 7387
subst 7386 70 6961 7084 7388
= 1 7385
spec 7059 5625 7089
subst 7390 7384 7344 7391 7388
subst 7357 7384 7382 7389 7392
subst 7357 7382 7359 7383 7393
subst 7357 7359 6960 7381 7394
refl 7345
law 7396
subst 7356 7344 6960 7395 7397
subst 7348 7349 6976 7354 7398
+ 7330 1
* 112 7400
+ 7346 684
= 7401 7402
spec 5825 7326 5826
spec 7403 5 7404
subst 7343 7345 6976 7399 7405
refl 7340
law 7407
subst 7342 7335 6976 7406 7408
+ 1 7337
= 7338 7410
refl 7336
law 7412
subst 7411 70 6961 7084 7413
subst 7339 7340 6982 7409 7414
spec 5825 1 5826
spec 4978 7327 7416
subst 7334 7336 6982 7415 7417
subst 7334 6982 6963 6998 7418
= 6955 684
= 6954 1
+ 7327 1
+ 7331 5
= 7423 1
+ 7326 13
+ 7330 8
+ 5 7400
= 7426 7427
* 17 1489
+ 7429 8
+ 7429 1
+ 5 7431
= 7430 7432
all 7433
spec 34 7326 1272
spec 7434 1 7435
spec 7428 5 7436
+ 7326 8
+ 7330 18
= 7439 7400
refl 7438
law 7441
subst 7440 8 13 5180 7442
+ 7331 1
+ 7330 25
= 7444 7445
+ 7429 5
+ 7447 1
= 7448 7430
all 7449
spec 23 7326 1272
spec 7450 5 7451
spec 7446 1 7452
subst 7424 7438 7425 7443 7453
subst 7424 7425 7328 7437 7454
= 6954 13
= 6953 1
* 5 6970
* 17 6973
= 7459 1
+ 5 7326
spec 4273 7326 4274
* 5 6961
+ 4962 7463
* 17 1278
+ 4965 7465
= 7466 1
+ 5 7463
+ 17 7465
= 7469 25
= 7465 1
* 64 17
spec 5928 17 5929
* 59 17
* 69 112
= 7475 630
refl 7474
law 7477
subst 7476 59 64 7052 7478
= 1 7475
spec 84 17 7062
subst 7480 7474 7463 7481 7478
subst 7471 7474 7472 7479 7482
subst 7471 7472 7326 7473 7483
refl 7468
law 7485
subst 7470 7463 7326 7484 7486
+ 1 7465
= 7466 7488
refl 7464
law 7490
subst 7489 4962 5 4988 7491
subst 7467 7468 7461 7487 7492
spec 4995 6961 4996
subst 7460 7464 7461 7493 7494
subst 7460 7461 7327 7462 7495
= 6953 70
refl 787
law 7498
subst 7497 786 6970 7201 7499
subst 7457 7458 7327 7496 7500
refl 788
law 7502
subst 7456 787 7327 7501 7503
subst 7421 7422 7328 7455 7504
refl 789
law 7506
subst 7420 788 7328 7505 7507
subst 7325 7329 6963 7419 7508
refl 790
law 7510
subst 7324 789 6963 7509 7511
subst 6957 7306 7243 7323 7512
subst 6957 7243 6964 7305 7513
subst 6957 6964 792 7242 7514
gen 7515
gen 7516
gen 7517
mp 796 6951 7518
intro 7519
* 2224 5
* 2892 1
s 7522
= 7521 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
= 58 232
imp 7531 89
all 7532
spec 3709 193 1272
spec 501 1 1272
mp 501 7534 7535
= 113 127
imp 7537 89
all 7538
imp 7539 89
imp 924 186
imp 3583 7541
spec 6603 17 6604
spec 7542 112 7543
+ 193 5
= 7545 17
spec 805 5 1272
+ 6 17
= 7548 1
+ 51 13
+ 168 5
= 1 7551
= 7551 1
+ 51 17
+ 7554 5
= 7555 1
+ 51 18
= 7557 216
refl 6456
law 7559
subst 7558 8 13 5180 7560
+ 7554 1
+ 51 25
= 7562 7563
spec 7007 5 7008
spec 7564 1 7565
subst 7556 6456 7550 7561 7566
= 7551 13
= 168 1
+ 5 51
spec 4273 51 4274
+ 17 51
= 1 7572
= 7572 1
+ 5 0
s 7575
+ 17 0
s 7577
= 7578 193
add0 5
law 7580
refl 7576
law 7582
subst 7579 7575 5 7581 7583
addS 5 0
law 7585
subst 7574 7576 6 7584 7586
refl 7570
law 7588
subst 7573 7570 6 7587 7589
subst 7569 7570 5130 7571 7590
refl 7
law 7592
subst 7568 6 5130 7591 7593
subst 7553 7005 7550 7567 7594
subst 7552 7 7550 7595 7593
+ 216 5
spec 7007 1 7008
spec 7006 5 7598
= 7548 42
= 6 1
spec 15 1 1272
spec 14 51 7602
= 1 7570
= 7570 1
s 1660
= 7576 193
add0 1
law 7608
refl 7606
law 7610
subst 7607 1660 1 7609 7611
addS 1 0
law 7613
subst 7605 7606 193 7612 7614
refl 1678
law 7616
subst 7604 1678 193 7615 7617
subst 7601 1678 216 7603 7618
refl 7545
law 7620
subst 7600 193 216 7619 7621
subst 7549 7597 7550 7599 7622
subst 7549 7550 7 7596 7623
subst 7549 7 17 1272 7624
mp 7546 7547 7625
intro 7626
mp 807 7544 7627
mp 7540 7628 1272
mp 298 7536 7629
* 3863 5
s 6874
= 7631 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
* 2224 1
* 2223 2223
* 2223 7641
s 7642
= 7640 7643
imp 7644 89
all 7645
= 216 2223
imp 7647 89
all 7648
imp 7649 89
spec 736 764 1272
= 216 238
imp 7652 89
all 7653
imp 7654 89
imp 220 7655
imp 4474 7656
spec 682 168 1272
spec 7657 232 7658
mp 4470 7659 4505
mp 3756 7660 1272
mp 7650 7651 7661
* 233 583
s 7663
* 7664 5
s 6859
= 7665 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
* 230 17
* 230 3862
* 7674 7675
+ 7676 5
* 3863 7677
= 7678 7632
imp 7679 89
all 7680
imp 7681 89
* 253 5
* 253 2223
* 7683 7684
+ 7685 1
spec 7671 7686 1272
* 2224 7686
* 2892 7685
s 7689
= 7688 7690
spec 7680 7685 1272
= 7678 1
* 2224 7685
+ 7694 7640
* 3863 7676
+ 7696 7631
= 7697 1
+ 7694 7643
* 3862 3862
* 3862 7700
s 7701
+ 7696 7702
= 7703 1
* 877 7685
s 7705
+ 7694 7706
* 2805 7676
s 7708
+ 7696 7709
= 7710 1
+ 2224 877
* 7712 7685
s 7713
+ 3863 2805
* 7715 7676
s 7716
* 1 7676
s 7718
= 7717 7719
= 1 2921
= 2921 1
+ 253 168
* 7723 446
s 7724
+ 230 253
* 7726 531
s 7727
= 7728 1
+ 2223 877
s 7730
= 1 7715
+ 3863 1
+ 3862 1
s 7734
= 7733 7735
spec 11 2223 1272
spec 7736 877 7737
refl 7712
law 7739
subst 7732 7712 7731 7738 7740
= 7728 193
* 7726 1
+ 241 335
= 7743 7744
+ 233 5
* 7746 1
* 233 1
+ 7748 59
= 7747 7749
all 7750
spec 80 253 1272
spec 7751 168 7752
spec 7745 446 7753
refl 7725
law 7755
subst 7742 7724 7730 7754 7756
subst 7729 7731 7712 7741 7757
* 1 531
s 7759
= 2921 7760
+ 253 17
s 7762
= 1 7726
addS 253 17
law 7765
refl 7723
law 7767
subst 7764 7723 7763 7766 7768
= 233 193
+ 230 112
= 1 7771
refl 7762
law 7773
subst 7772 7762 127 1272 7774
refl 230
law 7776
subst 7770 127 7762 7775 7777
subst 5142 7763 7723 7769 7778
refl 2892
law 7780
subst 7761 230 7723 7779 7781
subst 7722 7725 7712 7758 7782
subst 7721 2892 7712 7783 7781
refl 7714
law 7785
subst 7720 7712 2892 7784 7786
+ 7694 7705
s 7788
+ 7696 7708
s 7790
= 7791 193
= 1 7716
* 7715 1
* 3863 1
* 2805 1
+ 7795 7796
= 7794 7797
+ 7664 5
* 7799 1
* 7664 1
+ 7801 59
= 7800 7802
all 7803
spec 80 2224 1272
spec 7804 877 7805
spec 7798 7685 7806
refl 7713
law 7808
subst 7793 7713 7788 7807 7809
refl 7789
law 7811
subst 7792 7788 7713 7810 7812
addS 7694 7705
law 7814
subst 7711 7789 7714 7813 7815
subst 7711 7714 7690 7787 7816
+ 7696 193
= 7703 7818
= 1 7708
= 7708 1
* 168 7683
* 446 7684
* 7822 7823
* 531 7675
* 1 7825
= 7826 7701
* 253 7674
= 1 7828
= 7828 1
* 168 5
* 253 7831
* 253 17
* 230 7833
= 7834 241
refl 7832
law 7836
subst 7835 7831 446 1272 7837
+ 7330 1278
+ 5625 7839
+ 5 7840
= 1 7834
= 7834 1
+ 5 5625
* 5767 7844
* 5111 5608
= 7846 1
+ 7844 7839
+ 5608 1
+ 17 7024
= 7849 7850
spec 4867 5625 4868
spec 7851 7839 7852
* 51 7844
* 112 7844
+ 7854 7855
* 51 5608
* 127 5608
+ 7857 7858
= 7859 1
+ 7844 7855
+ 5608 7858
= 7862 7849
= 7858 1
+ 1278 7330
+ 1 1906
= 6992 7866
spec 15 1278 1272
spec 7867 7330 7868
* 112 5625
+ 148 7870
* 127 5603
+ 146 7872
= 7873 1
+ 1278 7870
+ 1906 7872
= 7876 6992
= 7872 1
* 5 299
* 17 259
= 7880 70
refl 7879
law 7882
subst 7881 299 5603 6020 7883
* 1278 17
* 1906 1
* 17 5476
= 7886 7887
spec 7060 112 7061
spec 7888 17 7889
* 148 17
* 146 112
= 7892 630
refl 7891
law 7894
subst 7893 148 1278 6354 7895
= 1 7892
* 146 1
* 127 70
= 7898 7899
spec 6329 5 6330
spec 7900 17 7901
subst 7897 7891 7870 7902 7895
subst 7878 7891 7885 7896 7903
subst 7878 7885 7879 7890 7904
subst 7878 7879 7330 7884 7905
refl 7875
law 7907
subst 7877 7870 7330 7906 7908
+ 1 7872
= 7873 7910
refl 7871
law 7912
subst 7911 148 1278 6354 7913
subst 7874 7875 7865 7909 7914
* 127 25
+ 146 5476
= 7916 7917
* 232 8
+ 5478 5127
= 7919 7920
all 7921
spec 74 112 1272
spec 7922 5 7923
spec 7918 5625 7924
subst 7864 7871 7865 7915 7925
subst 7864 7865 7839 7869 7926
refl 7861
law 7928
subst 7863 7855 7839 7927 7929
+ 1 7858
= 7859 7931
= 7857 1
* 51 5625
+ 427 7934
+ 2117 6400
= 7936 1
+ 5 7934
+ 17 6400
= 7939 25
spec 56 5625 1272
refl 7938
law 7942
subst 7940 7934 5625 7941 7943
+ 1 6400
= 7936 7945
refl 7935
law 7947
subst 7946 427 5 6414 7948
subst 7937 7938 7844 7944 7949
spec 6421 5625 6427
subst 7933 7935 7844 7950 7951
refl 7856
law 7953
subst 7932 7854 7844 7952 7954
subst 7860 7861 7848 7930 7955
spec 6522 7844 6523
subst 7847 7856 7848 7956 7957
subst 7847 7848 7841 7853 7958
* 5767 7831
* 5111 7833
= 7961 6520
= 7833 1
* 7554 5
* 5767 17
= 7965 1
+ 427 69
+ 2117 299
= 7968 1
+ 5 69
+ 17 299
= 7971 25
refl 7970
law 7973
subst 7972 69 5625 7231 7974
= 7968 7355
refl 7967
law 7977
subst 7976 427 5 6414 7978
subst 7969 7970 7844 7975 7979
= 6501 6504
spec 5134 17 5135
spec 7981 5 7982
subst 7966 7967 7844 7980 7983
= 7833 6961
= 253 1
spec 3387 51 3388
= 1 5974
= 5974 1
= 5979 193
add0 17
law 7991
refl 7578
law 7993
subst 7990 7577 17 7992 7994
addS 17 0
law 7996
subst 7989 7578 168 7995 7997
refl 7572
law 7999
subst 7988 7572 168 7998 8000
subst 7986 7572 7554 7987 8001
refl 7831
law 8003
subst 7985 168 7554 8002 8004
subst 7963 7964 7844 7984 8005
refl 7960
law 8007
subst 7962 7831 7844 8006 8008
* 1 7833
= 7834 8010
subst 8011 253 5767 5992 7837
subst 7843 7960 7845 8009 8012
subst 7843 7845 7841 7959 8013
subst 7842 7832 7841 8014 7837
+ 5 1278
* 7554 8016
+ 17 1906
* 5767 8018
= 8019 1
+ 5625 7330
+ 8016 8021
+ 5603 7429
+ 8018 8023
= 8024 1
+ 1278 8021
+ 5 8026
+ 1906 8023
+ 17 8028
= 8029 25
= 8028 1
+ 5625 7865
+ 1906 7429
+ 5603 8033
= 8034 7024
refl 8032
law 8036
subst 8035 7865 7839 7869 8037
+ 1906 7024
+ 5603 6992
= 8039 8040
+ 1060 8
+ 1060 1
+ 5 8043
= 8042 8044
all 8045
spec 34 1278 1272
spec 8046 5625 8047
spec 8041 7330 8048
subst 8031 8032 7840 8038 8049
refl 8027
law 8051
subst 8030 8026 7840 8050 8052
+ 8018 1
+ 17 6992
= 8054 8055
spec 4867 1278 4868
spec 8056 8021 8057
subst 8025 8027 7841 8053 8058
* 51 8016
* 17 8016
+ 8060 8061
* 51 8018
* 112 8018
+ 8063 8064
= 8065 1
+ 8016 8061
+ 8018 8064
= 8068 8054
= 8064 1
+ 69 7465
* 112 1906
+ 299 8072
= 8073 1
+ 5625 7465
+ 5603 8072
= 8076 7024
= 8072 1
* 5625 112
spec 7098 112 7099
* 299 127
= 8081 5468
refl 7475
law 8083
subst 8082 69 5625 7231 8084
= 1 8081
spec 7373 112 7374
subst 8086 7475 7465 8087 8084
subst 8078 7475 8079 8085 8088
subst 8078 8079 7330 8080 8089
refl 8075
law 8091
subst 8077 7465 7330 8090 8092
+ 1 8072
= 8073 8094
refl 8071
law 8096
subst 8095 69 5625 7231 8097
subst 8074 8075 8021 8093 8098
* 112 25
+ 299 684
= 8100 8101
spec 5825 5 5826
spec 8102 1278 8103
subst 8070 8071 8021 8099 8104
refl 8067
law 8106
subst 8069 8061 8021 8105 8107
+ 1 8064
= 8065 8109
= 8063 1
+ 427 7134
* 51 1906
+ 2117 8113
= 8114 1
+ 5 7134
+ 17 8113
= 8117 25
spec 56 1278 1272
refl 8116
law 8120
subst 8118 7134 1278 8119 8121
+ 1 8113
= 8114 8123
refl 8112
law 8125
subst 8124 427 5 6414 8126
subst 8115 8116 8016 8122 8127
spec 6421 1278 6427
subst 8111 8112 8016 8128 8129
refl 8062
law 8131
subst 8110 8060 8016 8130 8132
subst 8066 8067 8022 8108 8133
spec 7981 8016 7982
subst 8020 8062 8022 8134 8135
subst 8020 8022 7841 8059 8136
* 7554 7683
* 5767 7674
= 8139 6501
= 7674 1
* 5767 5
* 5111 17
= 8143 1
+ 427 148
+ 2117 146
= 8146 1
+ 5 148
+ 17 146
= 8149 25
refl 8148
law 8151
subst 8150 148 1278 6354 8152
+ 1 146
= 8146 8154
refl 8145
law 8156
subst 8155 427 5 6414 8157
subst 8147 8148 8016 8153 8158
spec 6522 5 6523
subst 8144 8145 8016 8159 8160
= 7674 6961
refl 7683
law 8163
subst 8162 253 5767 5992 8164
subst 8141 8142 8016 8161 8165
refl 8138
law 8167
subst 8140 7683 8016 8166 8168
* 1 7674
= 7828 8170
refl 7822
law 8172
subst 8171 168 7554 8002 8173
subst 7830 8138 8017 8169 8174
subst 7830 8017 7841 8137 8175
subst 7830 7841 7832 8015 8176
subst 7830 7832 2223 7838 8177
subst 7829 7822 2223 8178 8173
* 3862 1
= 8180 7701
= 1 7825
= 7825 1
* 446 253
* 8184 2223
* 531 230
* 8186 3862
* 1 3862
= 8187 8188
* 531 1
= 8190 7759
spec 66 446 1272
spec 8191 253 8192
refl 8185
law 8194
subst 8189 8184 2223 8193 8195
= 1 8187
* 8186 1
* 531 241
= 8198 8199
* 583 5
* 8201 1
* 583 59
= 8202 8203
all 8204
spec 86 446 1272
spec 8205 253 8206
spec 8200 2223 8207
subst 8197 8185 7823 8208 8195
subst 8183 8185 7641 8196 8209
refl 7823
law 8211
subst 8182 7823 7641 8210 8212
refl 7642
law 8214
subst 8181 7641 7823 8213 8215
subst 7827 2223 7822 8179 8216
* 7674 1
* 2805 8218
* 7828 8190
= 8219 8220
* 2851 59
* 583 1
* 238 8223
= 8222 8224
all 8225
* 233 17
* 8227 59
* 603 70
= 8228 8229
all 8230
all 8231
spec 743 168 1272
spec 8232 446 8233
spec 8226 7683 8234
spec 8221 7684 8235
subst 7821 7824 7642 8217 8236
refl 7705
law 8238
subst 7820 7705 7642 8237 8239
refl 7699
law 8241
subst 7819 7642 7705 8240 8242
subst 7704 7707 7690 7817 8243
+ 7696 1
= 7697 8245
refl 7695
law 8247
subst 8246 7640 7643 1272 8248
subst 7698 7699 7690 8244 8249
+ 7676 1
* 3863 8251
+ 7696 7795
= 8252 8253
* 7664 8
+ 7665 7801
= 8255 8256
all 8257
spec 74 2224 1272
spec 8258 7685 8259
spec 8254 1 8260
subst 7693 7695 7690 8250 8261
mp 7691 7692 8262
intro 8263
mp 7682 7687 8264
intro 8265
mp 7673 1272 8266
intro 8267
gen 8268
mp 7646 7662 8269
intro 8270
dne 8271
mp 7639 1272 8272
intro 8273
gen 8274
mp 7533 7630 8275
intro 8276
dne 8277
mp 7530 1272 8278
intro 8279
gen 8280
mp 225 1272 8281
intro 8282
dne 8283
intro 8284
intro 8285
intro 8286
intro 8287
gen 8288
gen 8289
gen 8290
gen 8291
mp 785 7520 8292
intro 8293
* 259 69
= 8295 1
* 112 83
* 112 69
* 127 8298
= 8299 1
* 112 5927
* 146 148
= 1 8302
spec 7900 70 7901
refl 739
law 8305
subst 8303 739 8301 8304 8306
= 8299 5476
= 8298 1
* 17 148
= 1 8310
= 8310 1
= 8310 70
refl 5927
law 8314
subst 8313 70 6961 7084 8315
subst 8312 7463 7326 7484 8316
subst 8311 5927 7326 8317 8315
* 17 64
= 7870 1
* 1 69
= 7879 59
refl 8321
law 8323
subst 8322 69 5625 7231 8324
* 6961 5
spec 7076 5 7077
* 70 5
= 7891 6961
refl 8328
law 8330
subst 8329 70 6961 7084 8331
= 1 7891
spec 7059 5 7089
subst 8333 8328 8319 8334 8331
subst 8320 8328 8326 8332 8335
subst 8320 8326 8321 8327 8336
subst 8320 8321 7326 8325 8337
= 8298 684
refl 83
law 8340
subst 8339 59 64 7052 8341
subst 8309 8319 7326 8338 8342
subst 8309 7326 5927 8318 8343
refl 8297
law 8345
subst 8308 83 5927 8344 8346
subst 8300 8301 739 8307 8347
spec 6328 59 6331
subst 8296 8297 739 8348 8349
gen 8350
gen 8351
gen 8352
gen 8353
mp 744 8294 8354
intro 8355
spec 221 1 1272
mp 220 8357 1272
* 168 1
* 17 6958
s 8360
= 8359 8361
imp 8362 89
all 8363
imp 8364 89
s 59
* 6 8366
= 8367 731
spec 8363 8366 1272
s 64
* 193 8370
* 1 1
* 1 8372
s 8373
= 8371 8374
subst 2492 5 193 1272 2494
* 6 5
s 8377
* 2476 8378
= 8379 1
+ 8372 8373
+ 8372 8381
+ 8372 8382
+ 1 8383
+ 1 8384
+ 1 8385
+ 51 8386
+ 51 8387
* 193 193
* 193 8389
s 8390
* 6 6
* 6 8392
s 8393
= 1 8394
= 8394 1
+ 8387 51
+ 729 730
+ 729 8398
+ 729 8399
+ 5 8400
+ 5 8401
+ 5 8402
+ 51 8403
+ 8404 51
= 8405 1
+ 8386 51
+ 51 8407
+ 8403 51
+ 51 8409
= 8410 216
= 8409 1
+ 51 8385
+ 1 8413
spec 6457 8385 6459
+ 8385 51
+ 1 8416
+ 8402 51
+ 5 8418
= 8419 8
= 8418 1
+ 51 8384
+ 1 8422
spec 6457 8384 6459
+ 8384 51
+ 1 8425
+ 8401 51
+ 5 8427
= 8428 8
= 8427 1
+ 51 8383
+ 1 8431
spec 6457 8383 6459
+ 8383 51
+ 1 8434
+ 8400 51
+ 5 8436
= 8437 8
= 8436 1
+ 51 8382
+ 8372 8440
+ 729 216
+ 729 1
+ 51 8443
= 8442 8444
+ 6958 8
+ 6958 1
+ 5 8447
= 8446 8448
all 8449
spec 34 8372 1272
spec 8450 51 8451
spec 8445 8382 8452
+ 8382 51
+ 8372 8454
+ 8399 51
+ 729 8456
= 8457 8443
= 8456 1
+ 51 8381
+ 8372 8460
spec 8445 8381 8452
+ 8381 51
+ 8372 8463
+ 8398 51
+ 729 8465
= 8466 8443
= 8465 1
+ 51 8373
+ 8372 8469
spec 8445 8373 8452
+ 8373 51
+ 8372 8472
+ 730 51
+ 729 8474
= 8475 8443
+ 730 1
+ 1 730
= 8477 8478
spec 15 8373 1272
spec 8479 51 8480
refl 8473
law 8482
subst 8476 8472 8469 8481 8483
+ 8398 1
+ 729 8477
= 8485 8486
+ 6958 5
+ 8488 1
= 8489 8446
all 8490
spec 23 8372 1272
spec 8491 8373 8492
spec 8487 51 8493
subst 8468 8473 8470 8484 8494
subst 8468 8470 8460 8471 8495
refl 8464
law 8497
subst 8467 8463 8460 8496 8498
+ 8399 1
+ 729 8485
= 8500 8501
spec 8491 8381 8492
spec 8502 51 8503
subst 8459 8464 8461 8499 8504
subst 8459 8461 8440 8462 8505
refl 8455
law 8507
subst 8458 8454 8440 8506 8508
+ 8400 1
+ 729 8500
= 8510 8511
spec 8491 8382 8492
spec 8512 51 8513
subst 8439 8455 8441 8509 8514
subst 8439 8441 8431 8453 8515
refl 8435
law 8517
subst 8438 8434 8431 8516 8518
+ 8401 1
+ 5 8510
= 8520 8521
spec 22 8383 4910
spec 8522 51 8523
subst 8430 8435 8432 8519 8524
subst 8430 8432 8422 8433 8525
refl 8426
law 8527
subst 8429 8425 8422 8526 8528
+ 8402 1
+ 5 8520
= 8530 8531
spec 22 8384 4910
spec 8532 51 8533
subst 8421 8426 8423 8529 8534
subst 8421 8423 8413 8424 8535
refl 8417
law 8537
subst 8420 8416 8413 8536 8538
+ 8403 1
+ 5 8530
= 8540 8541
spec 22 8385 4910
spec 8542 51 8543
subst 8412 8417 8414 8539 8544
subst 8412 8414 8387 8415 8545
refl 8408
law 8547
subst 8411 8407 8387 8546 8548
+ 8404 1
+ 51 8540
= 8550 8551
spec 7007 8386 7008
spec 8552 51 8553
subst 8406 8408 8388 8549 8554
s 8387
= 1 8405
+ 8387 0
s 8558
+ 8404 0
s 8560
= 8561 193
add0 8387
law 8563
refl 8559
law 8565
subst 8562 8558 8387 8564 8566
addS 8387 0
law 8568
subst 8406 8559 8556 8567 8569
refl 8397
law 8571
subst 8557 8397 8556 8570 8572
= 8394 193
= 8393 1
+ 1 8372
+ 1 8576
+ 51 8577
* 216 8578
+ 5 729
+ 5 8580
+ 51 8581
* 5130 8582
= 8583 1
+ 1 8382
+ 8578 8585
+ 5 8399
+ 8582 8587
= 8588 1
+ 8577 8585
+ 51 8590
+ 8581 8587
+ 51 8592
= 8593 216
= 8592 1
+ 8576 8585
+ 1 8596
+ 8580 8587
+ 5 8598
= 8599 8
= 8598 1
+ 8372 8585
+ 1 8602
+ 729 8587
+ 5 8604
= 8605 8
+ 729 8
+ 5 8443
= 8607 8608
spec 8450 1 8451
spec 8609 8382 8610
refl 8603
law 8612
subst 8606 8602 8384 8611 8613
+ 8580 1
= 8615 8608
spec 22 8372 4910
spec 8616 8585 8617
subst 8601 8603 8385 8614 8618
refl 8597
law 8620
subst 8600 8596 8385 8619 8621
+ 8581 1
+ 5 8615
= 8623 8624
spec 22 8576 4910
spec 8625 8585 8626
subst 8595 8597 8386 8622 8627
refl 8591
law 8629
subst 8594 8590 8386 8628 8630
+ 8582 1
+ 51 8623
= 8632 8633
spec 7007 8577 7008
spec 8634 8585 8635
subst 8589 8591 8387 8631 8636
* 51 8578
* 1 8578
+ 8638 8639
* 51 8582
* 5 8582
+ 8641 8642
= 8643 1
+ 8578 8639
+ 8582 8642
= 8646 8632
= 8642 1
* 1 8577
+ 52 8649
* 5 8581
+ 4962 8651
= 8652 1
+ 1 8649
+ 5 8651
= 8655 8
= 8651 1
* 1 8576
+ 8372 8658
* 5 8580
+ 729 8660
= 8661 8443
* 5 8
+ 729 59
= 8663 8664
spec 73 1 5016
spec 8665 8372 8666
refl 8659
law 8668
subst 8662 8658 8381 8667 8669
spec 8665 8576 8666
subst 8657 8659 8382 8670 8671
refl 8654
law 8673
subst 8656 8649 8382 8672 8674
+ 1 8651
= 8652 8676
refl 8650
law 8678
subst 8677 52 1 5024 8679
subst 8653 8654 8585 8675 8680
spec 5031 8577 5032
subst 8648 8650 8585 8681 8682
refl 8645
law 8684
subst 8647 8639 8585 8683 8685
+ 1 8642
= 8643 8687
= 8641 1
* 51 8577
+ 1569 8690
* 51 8581
+ 1569 8692
= 8693 1
+ 51 8690
+ 51 8692
= 8696 216
= 8692 1
* 51 8576
+ 55 8699
* 51 8580
+ 427 8701
= 8702 1
+ 1 8699
+ 5 8701
= 8705 8
= 8701 1
* 51 8372
+ 55 8708
* 51 729
+ 427 8710
= 8711 1
+ 1 8708
+ 5 8710
= 8714 8
spec 56 8372 1272
refl 8713
law 8717
subst 8715 8708 8372 8716 8718
+ 1 8710
= 8711 8720
refl 8709
law 8722
subst 8721 55 1 1488 8723
subst 8712 8713 8576 8719 8724
spec 6425 1 6426
spec 6424 8372 8726
subst 8707 8709 8576 8725 8727
refl 8704
law 8729
subst 8706 8699 8576 8728 8730
+ 1 8701
= 8702 8732
refl 8700
law 8734
subst 8733 55 1 1488 8735
subst 8703 8704 8577 8731 8736
spec 6424 8576 8726
subst 8698 8700 8577 8737 8738
refl 8695
law 8740
subst 8697 8690 8577 8739 8741
+ 1 8692
= 8693 8743
refl 8691
law 8745
subst 8744 1569 51 1651 8746
subst 8694 8695 8578 8742 8747
spec 7152 8577 7153
subst 8689 8691 8578 8748 8749
refl 8640
law 8751
subst 8688 8638 8578 8750 8752
subst 8644 8645 8586 8686 8753
spec 5134 1 5135
spec 5133 8578 8755
subst 8584 8640 8586 8754 8756
subst 8584 8586 8387 8637 8757
* 216 8389
* 5130 8392
= 8760 5131
= 8392 1
* 216 216
* 5130 5130
= 8764 1
+ 216 8576
spec 7006 8576 7598
* 1 216
+ 7150 8768
* 51 5130
* 5 5130
+ 8770 8771
= 8772 1
+ 216 8768
+ 5130 8771
= 8775 7005
= 8771 1
+ 52 8372
+ 4962 729
+ 1 729
= 8779 8780
refl 8778
law 8782
subst 8781 52 1 5024 8783
spec 5031 1 5032
subst 8777 8778 8576 8784 8785
refl 8774
law 8787
subst 8776 8768 8576 8786 8788
+ 1 8771
= 8772 8790
= 8770 1
+ 1569 427
= 8793 1
+ 51 55
+ 51 427
= 8796 216
refl 8795
law 8798
subst 8797 55 1 1488 8799
+ 1 427
= 8793 8801
refl 7151
law 8803
subst 8802 1569 51 1651 8804
subst 8794 8795 216 8800 8805
spec 7152 1 7153
subst 8792 7151 216 8806 8807
refl 8769
law 8809
subst 8791 7150 216 8808 8810
subst 8773 8774 8766 8789 8811
spec 5133 216 8755
subst 8765 8769 8766 8812 8813
subst 8765 8766 8578 8767 8814
* 216 193
* 5130 6
= 8817 5131
refl 8816
law 8819
subst 8818 193 216 7619 8820
* 1 6
= 8392 8822
refl 8389
law 8824
subst 8823 193 216 7619 8825
subst 8762 8816 8763 8821 8826
subst 8762 8763 8578 8815 8827
refl 8759
law 8829
subst 8761 8389 8578 8828 8830
* 1 8392
= 8393 8832
refl 8390
law 8834
subst 8833 193 216 7619 8835
subst 8575 8759 8579 8831 8836
subst 8575 8579 8387 8758 8837
refl 8391
law 8839
subst 8574 8390 8387 8838 8840
subst 8396 8556 8397 8573 8841
subst 8396 8397 8388 8555 8842
subst 8395 8391 8388 8843 8840
+ 51 216
+ 51 8576
* 8845 8846
+ 51 5130
+ 51 8580
* 8848 8849
= 8850 1
+ 1 8585
+ 51 8852
+ 8846 8853
+ 5 8587
+ 51 8855
+ 8849 8856
= 8857 1
+ 8576 8853
+ 51 8859
+ 8580 8856
+ 51 8861
= 8862 216
= 8861 1
+ 8372 8853
+ 1 8865
+ 729 8856
+ 5 8867
= 8868 8
= 8867 1
+ 8372 8852
+ 51 8871
+ 729 8855
+ 51 8873
= 8874 216
= 8873 1
spec 8609 8585 8610
subst 8876 8603 8385 8614 8877
refl 8872
law 8879
subst 8875 8871 8385 8878 8880
spec 8445 8852 8452
subst 8870 8872 8413 8881 8882
refl 8866
law 8884
subst 8869 8865 8413 8883 8885
spec 8616 8853 8617
subst 8864 8866 8414 8886 8887
subst 8864 8414 8387 8415 8888
refl 8860
law 8890
subst 8863 8859 8387 8889 8891
+ 8849 1
+ 51 8615
= 8893 8894
spec 7007 8576 7008
spec 8895 8853 8896
subst 8858 8860 8388 8892 8897
* 51 8846
* 216 8846
+ 8899 8900
* 51 8849
* 5130 8849
+ 8902 8903
= 8904 1
+ 8846 8900
+ 8849 8903
= 8907 8893
= 8903 1
+ 1 8381
+ 8846 8910
+ 5 8398
+ 8849 8912
= 8913 1
+ 8576 8910
+ 51 8915
+ 8580 8912
+ 51 8917
= 8918 216
= 8917 1
+ 8372 8910
+ 1 8921
+ 729 8912
+ 5 8923
= 8924 8
spec 8609 8381 8610
refl 8922
law 8927
subst 8925 8921 8585 8926 8928
spec 8616 8910 8617
subst 8920 8922 8852 8929 8930
refl 8916
law 8932
subst 8919 8915 8852 8931 8933
spec 8895 8910 8896
subst 8914 8916 8853 8934 8935
* 1 8846
+ 8899 8937
* 5 8849
+ 8902 8939
= 8940 1
+ 8846 8937
+ 8849 8939
= 8943 8893
= 8939 1
+ 52 8658
+ 4962 8660
= 8947 1
+ 1 8658
+ 5 8660
= 8950 8
refl 8949
law 8952
subst 8951 8658 8381 8667 8953
+ 1 8660
= 8947 8955
refl 8946
law 8957
subst 8956 52 1 5024 8958
subst 8948 8949 8910 8954 8959
spec 5031 8576 5032
subst 8945 8946 8910 8960 8961
refl 8942
law 8963
subst 8944 8937 8910 8962 8964
+ 1 8939
= 8940 8966
= 8902 1
+ 1569 8699
+ 1569 8701
= 8970 1
+ 51 8699
+ 51 8701
= 8973 216
refl 8972
law 8975
subst 8974 8699 8576 8728 8976
= 8970 8732
refl 8969
law 8979
subst 8978 1569 51 1651 8980
subst 8971 8972 8846 8977 8981
spec 7152 8576 7153
subst 8968 8969 8846 8982 8983
refl 8938
law 8985
subst 8967 8899 8846 8984 8986
subst 8941 8942 8911 8965 8987
spec 5133 8846 8755
subst 8909 8938 8911 8988 8989
subst 8909 8911 8853 8936 8990
refl 8906
law 8992
subst 8908 8900 8853 8991 8993
+ 1 8903
= 8904 8995
refl 8901
law 8997
subst 8996 8899 8846 8984 8998
subst 8905 8906 8854 8994 8999
* 8848 1
+ 55 5131
= 9001 9002
spec 5134 216 5135
spec 9003 8846 9004
subst 8851 8901 8854 9000 9005
subst 8851 8854 8388 8898 9006
* 193 1
s 9008
* 8845 9009
* 8848 8378
= 9011 9001
= 8378 1
+ 8576 51
+ 8580 51
= 9015 1
+ 51 8372
+ 1 9017
spec 6457 8372 6459
+ 8372 51
+ 1 9020
+ 729 51
+ 5 9022
= 9023 8
= 8443 8780
spec 15 8372 1272
spec 9025 51 9026
refl 9021
law 9028
subst 9024 9020 9017 9027 9029
spec 8616 51 8617
subst 9016 9021 9018 9030 9031
subst 9016 9018 8846 9019 9032
s 8576
= 1 9015
+ 8576 0
s 9036
+ 8580 0
s 9038
= 9039 193
add0 8576
law 9041
refl 9037
law 9043
subst 9040 9036 8576 9042 9044
addS 8576 0
law 9046
subst 9016 9037 9034 9045 9047
refl 9014
law 9049
subst 9035 9014 9034 9048 9050
= 8378 193
= 8377 1
* 216 1
* 5130 5
= 9055 1
+ 55 8372
+ 427 729
= 9058 8780
refl 9057
law 9060
subst 9059 55 1 1488 9061
spec 5133 1 8755
subst 9056 9057 8576 9062 9063
= 8377 64
refl 9008
law 9066
subst 9065 193 216 7619 9067
subst 9053 9054 8576 9064 9068
refl 9009
law 9070
subst 9052 9008 8576 9069 9071
subst 9013 9034 9014 9051 9072
subst 9013 9014 8846 9033 9073
refl 9010
law 9075
subst 9012 9009 8846 9074 9076
* 1 8378
= 8379 9078
s 193
= 2476 1
+ 216 51
+ 5130 51
= 9083 1
+ 51 1678
+ 51 7570
= 9086 216
refl 9085
law 9088
subst 9087 1678 216 7603 9089
spec 7006 51 7598
subst 9084 9085 8845 9090 9091
s 216
= 1 9083
+ 216 0
s 9095
+ 5130 0
s 9097
= 9098 193
add0 216
law 9100
refl 9096
law 9102
subst 9099 9095 216 9101 9103
addS 216 0
law 9105
subst 9084 9096 9093 9104 9106
refl 9082
law 9108
subst 9094 9082 9093 9107 9109
= 2476 193
refl 9080
law 9112
subst 9111 193 216 7619 9113
subst 9081 9093 9082 9110 9114
subst 9081 9082 8845 9092 9115
* 9080 9009
refl 9117
law 9118
subst 9079 9080 8845 9116 9119
subst 8380 9010 8847 9077 9120
subst 8380 8847 8388 9007 9121
subst 8380 8388 8391 8844 9122
subst 8375 193 5 8376 9123
mp 8368 8369 9124
intro 9125
mp 8365 1272 9126
intro 9127
gen 9128
mp 196 8358 9129
intro 9130
dne 9131
intro 9132
gen 9133
mp 737 8356 9134
intro 9135
= 8 253
imp 9137 89
all 9138
imp 9139 89
imp 9140 714
imp 220 9141
all 9142
imp 9143 718
imp 9144 89
imp 9145 89
imp 220 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 726 9151
all 9152
= 8 0
imp 9154 89
all 9155
imp 9156 89
imp 9157 714
imp 220 9158
all 9159
imp 9160 200
imp 9161 89
imp 9162 89
imp 220 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
ind 726
= 59 168
imp 9170 89
all 9171
imp 9172 89
imp 9157 9173
imp 220 9174
all 9175
imp 102 89
imp 9176 9177
imp 9178 89
imp 9179 89
imp 501 9180
imp 9181 89
spec 9166 193 1272
mp 501 1272 7535
= 216 0
imp 9185 89
all 9186
imp 9187 89
spec 181 0 1272
imp 108 220
imp 675 9190
all 9191
spec 125 51 1272
spec 9192 1 9193
spec 9191 0 9194
mp 220 9195 1272
mp 9157 9196 1272
mp 9188 9189 9197
intro 9198
dne 9199
intro 9200
intro 9201
gen 9202
mp 9176 1272 9203
mp 102 9204 4239
intro 9205
mp 9179 9184 9206
intro 9207
mp 9182 9183 9208
intro 9209
mp 9168 9169 9210
= 8 230
imp 9212 89
all 9213
imp 9214 89
imp 9215 714
imp 220 9216
all 9217
imp 924 89
imp 9218 9219
imp 9220 89
imp 9221 89
imp 220 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
* 5 168
= 216 9228
imp 9229 89
all 9230
imp 9231 89
* 17 253
= 59 9233
imp 9234 89
all 9235
imp 9236 89
imp 9140 9237
imp 220 9238
all 9239
= 113 9228
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 9240 9245
imp 9246 89
imp 9247 89
imp 9232 9248
imp 9249 89
spec 9225 8822 1272
= 216 168
imp 9252 89
all 9253
imp 9254 89
spec 682 1 1272
spec 681 6 9256
mp 220 9257 1272
spec 501 5 1272
mp 9255 9258 9259
mp 9232 1272 9260
= 1 168
imp 9262 89
= 70 112
imp 9264 89
all 9265
imp 9266 89
= 70 148
imp 9268 89
all 9269
imp 9270 89
imp 9267 9271
spec 695 1 1272
spec 694 5 9273
spec 9272 168 9274
imp 752 800
imp 220 9276
spec 9277 1 1272
mp 220 9278 1272
spec 697 17 6837
spec 209 168 6835
mp 9140 9281 1272
mp 9263 9282 1272
mp 347 9280 9283
mp 710 9279 9284
mp 714 9275 9285
mp 9237 1272 9286
intro 9287
= 64 9228
spec 9235 5 1272
= 6961 9233
subst 6853 1 168 1272 6855
* 1 253
= 335 9293
spec 66 168 1272
spec 9294 5 9295
subst 9291 168 1 9292 9296
mp 9289 9290 9297
intro 9298
mp 9237 1272 9299
intro 9300
mp 9263 9288 9301
intro 9302
dne 9303
intro 9304
intro 9305
gen 9306
mp 9240 1272 9307
= 8 9228
imp 9309 89
all 9310
imp 9311 89
spec 3379 1 3380
spec 4415 8822 9313
mp 121 9314 1272
spec 705 1 1272
spec 704 6 9316
mp 9255 9317 9259
mp 9312 9315 9318
mp 9244 9308 9319
intro 9320
mp 9247 9261 9321
intro 9322
mp 9250 9251 9323
intro 9324
intro 9325
mp 121 1272 1272
intro 9327
intro 9328
mp 719 1272 9329
intro 9330
dne 9331
mp 121 9326 9332
intro 9333
mp 717 1272 1272
intro 9335
intro 9336
mp 719 1272 9337
intro 9338
dne 9339
mp 717 9334 9340
intro 9341
mp 720 1272 1272
intro 9343
intro 9344
mp 722 1272 9345
intro 9346
dne 9347
mp 720 9342 9348
intro 9349
mp 722 1272 3561
intro 9351
dne 9352
mp 220 9350 9353
intro 9354
mp 723 9355 1272
mp 9227 1272 9356
intro 9357
gen 9358
mp 725 1272 9359
intro 9360
dne 9361
intro 9362
gen 9363
mp 9153 9211 9364
gen 9365
mp 728 9136 9366
intro 9367
+ 4965 1
= 9369 69
imp 9370 89
all 9371
imp 9372 89
= 25 4965
imp 9374 89
all 9375
imp 9376 89
= 113 5812
imp 9378 89
all 9379
imp 9380 89
+ 5812 1
= 9382 5
imp 9383 89
all 9384
imp 9385 89
imp 9386 121
imp 9381 9387
spec 4416 4962 4417
spec 9388 59 9389
= 5 4962
imp 276 121
spec 110 5 1272
spec 9392 4962 9393
= 1 4965
refl 4962
law 9396
subst 9395 4962 5 4988 9397
mp 9391 9394 9398
mp 9377 9390 9399
= 9382 148
imp 9401 89
all 9402
imp 9403 89
imp 220 9404
imp 6648 9405
= 147 269
imp 9407 89
all 9408
imp 9409 89
imp 108 9410
imp 4466 9411
all 9412
= 3095 112
imp 9414 89
all 9415
imp 9416 89
* 232 17
+ 9418 1
= 9419 148
imp 9420 89
all 9421
imp 9422 89
imp 108 9423
imp 9417 9424
all 9425
all 9426
spec 157 5 1272
spec 9427 5 9428
spec 9413 51 9429
spec 9406 1 9430
mp 3596 9431 3598
mp 220 9432 1272
mp 9373 9400 9433
intro 9434
gen 9435
gen 9436
mp 706 9368 9437
intro 9438
+ 7572 1
= 9440 7570
imp 9441 89
all 9442
imp 9443 89
= 5691 18
imp 9445 89
all 9446
imp 9447 89
imp 9448 4413
all 9449
spec 166 5 1272
spec 9450 1 9451
spec 164 51 9452
= 169 7570
imp 9454 89
all 9455
imp 9456 89
= 9440 168
imp 9458 89
all 9459
imp 9460 89
+ 5974 1
= 9462 253
imp 9463 89
all 9464
imp 9465 89
= 9462 5
imp 9467 89
all 9468
imp 9469 89
imp 1714 9470
imp 9466 9471
+ 5143 1
= 9473 17
imp 9474 89
all 9475
imp 9476 89
= 9473 5
imp 9478 89
all 9479
imp 9480 89
imp 108 9481
imp 9477 9482
all 9483
spec 125 7570 1272
spec 9484 6 9485
spec 9472 1678 9486
= 7570 6
imp 7574 9470
spec 110 7570 1272
spec 9489 6 9490
refl 6
law 9492
subst 9262 6 5130 7591 9493
subst 7574 5130 6 9494 7571
mp 9488 9491 9495
mp 9461 9487 9496
= 7 7570
imp 9498 89
all 9499
imp 9500 89
= 254 168
imp 9502 89
all 9503
imp 9504 89
imp 186 1714
imp 9505 9506
spec 1727 193 1728
spec 9507 1678 9508
mp 173 9509 1272
= 193 1678
imp 7601 186
spec 110 193 1272
spec 9512 1678 9513
subst 7604 1678 216 7603 7617
subst 7601 216 1678 9515 7619
mp 9511 9514 9516
mp 9501 9510 9517
mp 9457 9497 9518
mp 9444 9453 9519
intro 9520
gen 9521
gen 9522
mp 699 9439 9523
intro 9524
= 5476 299
imp 9526 89
all 9527
imp 9528 89
* 112 64
= 9530 69
spec 9527 64 1272
* 127 5625
= 9533 1
* 684 5
* 269 17
= 9536 6961
refl 9535
law 9538
subst 9537 684 17 1272 9539
= 1 9536
spec 6329 1 6330
spec 5857 5 9542
subst 9541 9535 9530 9543 9539
subst 9534 9535 69 9540 9544
mp 9531 9532 9545
intro 9546
mp 9529 1272 9547
intro 9548
gen 9549
mp 687 1272 9550
intro 9551
dne 9552
intro 9553
gen 9554
gen 9555
gen 9556
mp 696 9525 9557
intro 9558
+ 1569 1
= 9560 69
imp 9561 89
all 9562
imp 9563 89
= 216 1569
imp 9565 89
all 9566
imp 9567 89
= 9560 5
imp 9569 89
all 9570
imp 9571 89
imp 9572 220
imp 9568 9573
spec 9192 1569 9193
spec 9574 59 9575
= 51 1569
= 51 1
imp 9578 220
spec 110 51 1272
spec 9579 1569 9580
= 1 1569
refl 1569
law 9583
subst 9582 1569 51 1651 9584
mp 9577 9581 9585
mp 9568 9576 9586
= 9560 148
imp 9588 89
all 9589
imp 9590 89
imp 220 9591
imp 294 9592
= 4485 269
imp 9594 89
all 9595
imp 9596 89
imp 108 9597
imp 748 9598
all 9599
spec 4500 5 4501
spec 9600 51 9601
spec 9593 1 9602
mp 675 9603 1272
mp 220 9604 1272
mp 9564 9587 9605
intro 9606
intro 9607
gen 9608
gen 9609
mp 683 9559 9610
intro 9611
= 231 1766
imp 9613 89
all 9614
imp 9615 89
+ 1771 127
= 17 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9616 9622
imp 9623 89
imp 9624 89
imp 1760 9625
imp 9626 89
imp 9627 89
imp 441 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
= 254 1766
imp 9637 89
all 9638
imp 9639 89
+ 1771 112
= 17 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9640 9646
imp 9647 89
imp 9648 89
imp 1760 9649
imp 9650 89
imp 9651 89
imp 441 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 104
imp 9636 9661
all 9662
all 9663
imp 669 9664
all 9665
imp 445 547
all 9667
all 9668
= 231 428
imp 9670 89
all 9671
imp 9672 89
+ 433 127
= 17 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9673 9679
imp 9680 89
imp 9681 89
imp 9669 9682
imp 9683 89
imp 9684 89
imp 441 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9669 482
imp 9694 89
imp 9695 89
imp 441 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 104
imp 9693 9705
all 9706
all 9707
ind 669
imp 445 599
all 9710
all 9711
imp 9712 482
imp 9713 89
imp 9714 89
imp 441 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 494
spec 496 17 1272
spec 9724 1 9725
mp 9704 9726 1272
subst 6853 1 51 9727 6855
spec 9724 5 9725
mp 9693 9729 1272
subst 276 51 1 9728 9730
intro 9731
intro 9732
gen 9733
gen 9734
mp 9708 9709 9735
imp 2145 1812
all 9737
all 9738
= 254 3199
imp 9740 89
all 9741
imp 9742 89
+ 3204 112
= 17 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
imp 9751 89
imp 9739 9752
imp 9753 89
imp 9754 89
imp 441 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
= 17 5468
imp 9764 89
imp 9763 9765
imp 9766 89
imp 9767 89
all 9768
= 254 1821
imp 9770 89
all 9771
imp 9772 89
+ 1826 112
= 17 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9773 9779
imp 9780 89
imp 9781 89
imp 1815 9782
imp 9783 89
imp 9784 89
imp 441 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 3413 1949
all 9794
all 9795
= 254 3396
imp 9797 89
all 9798
imp 9799 89
+ 3401 112
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9800 9806
imp 9807 89
imp 9808 89
imp 9796 9809
imp 9810 89
imp 9811 89
imp 441 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
= 5 4793
imp 9821 89
imp 9820 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9793 9827
imp 530 1949
all 9829
all 9830
imp 9831 567
imp 9832 89
imp 9833 89
imp 441 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 582 2001
all 9843
all 9844
imp 9845 618
imp 9846 89
imp 9847 89
imp 441 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
= 5 5140
imp 9857 89
imp 9856 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9842 9863
all 9864
spec 640 112 1272
spec 9865 17 9866
spec 9828 5 9867
mp 9636 9868 1272
= 17 4793
imp 9870 89
imp 9820 9871
imp 9872 89
imp 9873 89
all 9874
= 231 1821
imp 9876 89
all 9877
imp 9878 89
+ 1826 127
= 17 9880
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 9879 9885
imp 9886 89
imp 9887 89
imp 1815 9888
imp 9889 89
imp 9890 89
imp 441 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 1887 89
imp 1952 9900
imp 9901 89
imp 9902 89
imp 441 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 2255 2001
all 9912
all 9913
* 1792 5
s 9915
= 254 9916
imp 9917 89
all 9918
imp 9919 89
* 1 9916
+ 9921 112
= 17 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9920 9927
imp 9928 89
imp 9929 89
imp 9914 9930
imp 9931 89
imp 9932 89
imp 441 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 9858
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9911 9946
imp 530 2001
all 9948
all 9949
imp 9950 567
imp 9951 89
imp 9952 89
imp 441 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
* 5 2293
s 9962
+ 9963 1
= 9964 452
imp 9965 89
all 9966
imp 9967 89
+ 457 9962
= 127 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9968 9974
imp 9975 89
imp 376 9976
imp 582 9977
all 9978
all 9979
imp 9980 618
imp 9981 89
imp 9982 89
imp 441 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
= 5 7759
imp 9992 89
imp 9991 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9961 9998
all 9999
spec 640 127 1272
spec 10000 112 10001
spec 9947 5 10002
mp 9899 10003 1272
= 112 17
= 4812 1
mp 9870 1272 1272
intro 10007
intro 10008
mp 9872 1272 10009
intro 10010
dne 10011
subst 4780 17 4793 10012 4787
= 4812 5140
= 231 3396
imp 10015 89
all 10016
imp 10017 89
+ 3401 127
= 17 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10018 10024
imp 10025 89
imp 10026 89
imp 9796 10027
imp 10028 89
imp 10029 89
imp 441 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
= 1336 9916
imp 10039 89
all 10040
imp 10041 89
+ 9921 232
= 17 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10042 10048
imp 10049 89
imp 10050 89
imp 9914 10051
imp 10052 89
imp 10053 89
imp 441 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 9941 276
imp 10062 10063
= 169 1985
imp 10065 89
all 10066
imp 10067 89
imp 10068 9977
all 10069
all 10070
* 1888 5
s 10072
= 231 10073
imp 10074 89
all 10075
imp 10076 89
* 1 10073
+ 10078 127
= 17 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10077 10084
imp 10085 89
imp 10086 89
imp 10071 10087
imp 10088 89
imp 10089 89
imp 441 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
= 254 10073
imp 10099 89
all 10100
imp 10101 89
+ 10078 112
= 17 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
imp 10110 89
imp 10071 10111
imp 10112 89
imp 10113 89
imp 441 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 104
imp 10098 10123
all 10124
spec 10125 5 1272
spec 10064 1 10126
= 112 1091
imp 10128 89
imp 10038 10129
mp 10038 1272 1272
intro 10131
intro 10132
mp 10130 1272 10133
intro 10134
dne 10135
mp 10038 10127 10136
mp 9820 1272 1272
intro 10138
intro 10139
mp 9872 1272 10140
intro 10141
dne 10142
mp 9820 10137 10143
refl 1091
law 10145
subst 10014 5 1 10144 10146
subst 10006 4793 17 10013 10147
mp 10128 1272 1272
intro 10149
intro 10150
mp 10130 1272 10151
intro 10152
dne 10153
subst 4069 1091 17 10148 10154
mp 10005 1272 10155
intro 10156
gen 10157
mp 9875 10004 10158
intro 10159
dne 10160
mp 37 1272 10161
intro 10162
gen 10163
mp 9769 9869 10164
intro 10165
dne 10166
intro 10167
intro 10168
gen 10169
gen 10170
intro 10171
gen 10172
mp 9666 9736 10173
gen 10174
mp 671 9612 10175
intro 10176
imp 9769 89
= 112 4793
imp 10179 89
imp 9820 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
s 8227
= 7 10186
imp 10187 89
all 10188
imp 10189 89
* 1 10186
+ 10191 5
= 112 10192
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 10190 10197
imp 10198 89
imp 10199 89
all 10200
imp 2049 89
all 10202
imp 10203 89
all 10204
spec 524 5 1272
spec 10205 1 10206
spec 522 112 10207
= 127 5140
imp 10209 89
imp 9941 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
spec 10213 1 1272
= 127 434
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 432 10221
imp 10222 89
= 446 369
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 367 10228
imp 10229 89
= 446 1804
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 1803 10235
imp 10236 89
imp 10230 10237
imp 2145 10238
all 10239
all 10240
= 169 3199
imp 10242 89
all 10243
imp 10244 89
+ 3204 17
= 127 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10245 10251
imp 10252 89
imp 10253 89
imp 10241 10254
imp 10255 89
imp 10256 89
imp 10223 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
spec 9818 17 1272
= 426 2118
imp 10264 89
all 10265
imp 10266 89
+ 2123 51
= 112 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10267 10273
imp 10274 89
* 450 127
s 10276
= 586 10277
imp 10278 89
all 10279
imp 10280 89
* 1 10277
+ 10282 584
= 232 10283
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
imp 10281 10288
imp 10289 89
imp 1034 10290
imp 582 10291
all 10292
all 10293
imp 10294 10200
imp 10295 89
imp 10296 89
imp 10275 10297
imp 10298 89
spec 10260 5 1272
mp 10275 1272 1272
= 254 1792
imp 10302 89
all 10303
imp 10304 89
* 2166 232
s 10306
= 1799 10307
imp 10308 89
all 10309
imp 10310 89
* 1 10307
+ 10312 1797
= 446 10313
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 10311 10318
imp 10319 89
imp 2890 10320
imp 10305 10321
* 450 446
s 10323
= 1936 10324
imp 10325 89
all 10326
imp 10327 89
* 1 10324
+ 10329 1934
= 531 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10328 10335
imp 10336 89
imp 891 10337
imp 1892 10338
all 10339
spec 10340 5 1272
spec 10322 1 10341
= 3122 1753
imp 10343 89
all 10344
imp 10345 89
imp 3142 1714
imp 3440 10347
spec 1727 446 1728
spec 10348 526 10349
mp 582 10350 1272
spec 102 446 1272
mp 10346 10351 10352
mp 1757 10342 10353
mp 1034 10354 1272
intro 10355
intro 10356
gen 10357
gen 10358
mp 10294 1272 10359
mp 10199 10360 1272
intro 10361
mp 10296 10301 10362
intro 10363
mp 10299 10300 10364
intro 10365
mp 10262 10263 10366
intro 10367
mp 9820 1272 10368
* 1764 17
s 10370
= 449 10371
imp 10372 89
all 10373
imp 10374 89
* 1 10371
+ 10376 447
= 112 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10375 10382
imp 10383 89
= 231 10371
imp 10385 89
all 10386
imp 10387 89
+ 10376 127
= 112 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10388 10394
imp 10395 89
* 1819 112
s 10397
= 1336 10398
imp 10399 89
all 10400
imp 10401 89
* 1 10398
+ 10403 232
= 127 10404
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
imp 10402 10409
imp 10410 89
= 7 10398
imp 10412 89
all 10413
imp 10414 89
+ 10403 5
= 127 10416
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 10415 10421
imp 10422 89
imp 10423 4069
imp 10411 10424
* 1872 127
s 10426
= 169 10427
imp 10428 89
all 10429
imp 10430 89
* 1 10427
+ 10432 17
= 232 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10431 10438
imp 10439 89
= 7 10427
imp 10441 89
all 10442
imp 10443 89
+ 10432 5
= 232 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10452 104
imp 10440 10453
all 10454
imp 2890 104
imp 2878 10456
all 10457
all 10458
= 531 398
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 396 10464
imp 10465 89
= 531 410
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 409 10471
imp 10472 89
imp 10473 104
imp 10466 10474
all 10475
all 10476
all 10477
spec 423 17 1272
spec 10478 5 10479
spec 10459 230 10480
spec 10455 112 10481
spec 10425 4793 10482
mp 10396 10483 1272
= 1336 233
imp 10485 89
all 10486
imp 10487 89
= 1361 526
imp 10489 89
all 10490
imp 10491 89
* 526 112
s 10493
= 7 10494
imp 10495 89
all 10496
imp 10497 89
* 1 10494
+ 10499 5
= 127 10500
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 10498 10505
imp 10506 89
= 534 10398
imp 10508 89
all 10509
imp 10510 89
+ 10403 532
= 127 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 10511 10517
imp 10518 89
imp 10507 10519
imp 10492 10520
imp 1757 10291
all 10522
spec 10523 127 1272
spec 10521 1 10524
spec 92 230 1272
mp 10488 10525 10526
mp 10199 10527 1272
mp 10384 10484 10528
mp 10179 10369 10529
intro 10530
mp 10182 10216 10531
intro 10532
mp 10215 1272 10533
intro 10534
gen 10535
mp 10201 10208 10536
intro 10537
dne 10538
intro 10539
mp 566 1272 1272
intro 10541
intro 10542
mp 568 1272 10543
intro 10544
dne 10545
mp 566 10540 10546
intro 10547
mp 550 1272 1272
intro 10549
intro 10550
mp 568 1272 10551
intro 10552
dne 10553
mp 550 10548 10554
intro 10555
mp 569 1272 1272
intro 10557
intro 10558
mp 571 1272 10559
intro 10560
dne 10561
mp 569 10556 10562
intro 10563
mp 571 1272 2780
intro 10565
dne 10566
mp 441 10564 10567
intro 10568
mp 572 10569 1272
mp 10185 1272 10570
intro 10571
gen 10572
mp 574 1272 10573
intro 10574
dne 10575
mp 10178 1272 10576
intro 10577
gen 10578
mp 577 1272 10579
intro 10580
dne 10581
intro 10582
gen 10583
gen 10584
gen 10585
mp 641 10177 10586
intro 10587
imp 385 89
all 10589
+ 839 5
= 10591 17
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 409 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
* 193 5
spec 513 10602 1272
spec 10601 17 10603
imp 417 89
all 10605
imp 10606 89
spec 10605 1 1272
= 10591 232
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 409 10613
imp 10614 89
imp 10615 417
* 765 1
+ 10617 5
= 10618 446
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 1850 10623
imp 10624 89
imp 10625 1859
all 10626
= 378 531
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 367 10632
imp 10633 89
= 531 369
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 367 10639
imp 10640 89
imp 10634 10641
all 10642
all 10643
spec 518 112 1272
spec 10644 17 10645
spec 10627 5 10646
spec 10616 1 10647
mp 385 10648 1272
mp 376 10608 10649
intro 10650
mp 10607 1272 10651
intro 10652
gen 10653
mp 10590 10604 10654
intro 10655
dne 10656
gen 10657
gen 10658
gen 10659
mp 525 10588 10660
intro 10661
mp 367 1272 1272
intro 10663
intro 10664
mp 384 1272 10665
intro 10666
dne 10667
mp 367 1272 10668
mp 382 1272 1272
intro 10670
intro 10671
mp 384 1272 10672
intro 10673
dne 10674
spec 400 1 1272
= 232 1
+ 4350 17
= 10678 42
= 839 397
spec 66 363 1272
spec 10680 1 10681
refl 378
law 10683
subst 10679 377 368 10682 10684
= 1 10678
subst 10686 378 127 1272 10684
subst 10677 378 369 10685 10687
mp 370 10676 10688
intro 10689
mp 402 1272 10690
intro 10691
gen 10692
mp 381 10675 10693
intro 10694
dne 10695
mp 373 10669 10696
intro 10697
intro 10698
gen 10699
gen 10700
gen 10701
gen 10702
mp 519 10662 10703
intro 10704
= 348 168
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 347 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 512 10715
all 10716
= 7 168
imp 10718 89
all 10719
imp 10720 89
+ 8359 5
= 10722 0
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
ind 512
+ 58 0
= 10734 0
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 501 10739
imp 10740 89
spec 10730 0 1272
* 193 0
+ 10743 0
= 10744 0
spec 10736 0 1272
* 6 0
+ 10747 0
= 10748 1
mul0 193
law 10750
add0 10743
law 10752
subst 10749 10743 0 10751 10753
mp 10745 10746 10754
intro 10755
mp 10738 9184 10756
intro 10757
mp 10741 10742 10758
intro 10759
mp 10732 10733 10760
+ 241 5
= 10762 253
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 6626 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
mp 506 1272 1272
intro 10773
intro 10774
mp 508 1272 10775
intro 10776
dne 10777
+ 7748 5
= 10779 230
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 6717 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
= 6 253
imp 10790 89
= 2161 230
imp 10792 89
all 10793
imp 10794 89
+ 241 168
= 10796 253
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10795 10801
imp 10802 89
spec 10787 6 1272
imp 7569 89
= 2167 5
imp 10806 89
all 10807
imp 10808 89
imp 10805 10809
imp 1714 10810
spec 210 6 1272
spec 10811 253 10812
mp 3604 10813 1272
mp 10791 10814 1272
mp 10795 1272 10815
+ 335 6
= 10817 168
spec 10798 1 1272
+ 238 168
= 10820 1
s 348
+ 238 17
s 10823
= 10824 193
refl 10822
law 10826
subst 10825 348 17 1272 10827
addS 335 5
law 10829
subst 10821 10822 168 10828 10830
mp 10818 10819 10831
intro 10832
mp 10800 10816 10833
intro 10834
mp 10803 10804 10835
intro 10836
mp 10789 1272 10837
intro 10838
+ 241 0
= 10840 253
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 4474 10845
imp 10846 89
spec 10787 0 1272
spec 501 112 1272
mp 4474 1272 10849
* 253 193
+ 10851 0
= 10852 168
spec 10842 193 1272
* 230 6
+ 10855 0
= 10856 1
+ 335 253
+ 238 230
= 10859 1
+ 64 1
+ 64 168
= 10861 10862
= 1 230
subst 9262 6 253 1272 9493
refl 253
law 10866
subst 10864 253 6 10865 10867
+ 58 6
refl 10869
law 10870
subst 10863 6 253 10868 10871
subst 10860 10817 168 10831 10872
mulS 253 1
law 10874
add0 10851
law 10876
subst 10857 10851 10858 10875 10877
subst 10857 10858 168 10873 10878
mp 10853 10854 10879
intro 10880
mp 10844 10850 10881
intro 10882
mp 10847 10848 10883
intro 10884
mp 10789 1272 10885
intro 10886
mp 10791 10839 10887
intro 10888
dne 10889
mp 10789 1272 10890
intro 10891
gen 10892
mp 505 10778 10893
intro 10894
dne 10895
intro 10896
mp 347 1272 1272
intro 10898
intro 10899
mp 508 1272 10900
intro 10901
dne 10902
mp 347 10897 10903
mp 10772 1272 10904
intro 10905
gen 10906
mp 511 1272 10907
intro 10908
dne 10909
intro 10910
gen 10911
mp 10717 10761 10912
gen 10913
mp 514 10705 10914
intro 10915
imp 97 501
spec 175 0 1272
spec 10917 1 10918
mp 97 10919 6608
gen 10920
mp 502 10916 10921
intro 10922
= 5 51
= 17 51
= 231 2118
imp 10926 89
all 10927
imp 10928 89
+ 2123 127
= 112 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
imp 2131 1397
imp 10937 10938
= 169 2080
imp 10940 89
all 10941
imp 10942 89
+ 2085 17
= 127 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10943 10949
imp 10950 89
= 7 2080
imp 10952 89
all 10953
imp 10954 89
+ 2085 5
= 127 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10955 10961
imp 10962 89
imp 10963 104
imp 10951 10964
all 10965
= 446 398
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 396 10971
imp 10972 89
= 446 410
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 409 10978
imp 10979 89
imp 10980 104
imp 10973 10981
all 10982
all 10983
all 10984
spec 423 5 1272
spec 10985 1 10986
spec 421 0 10987
spec 10966 17 10988
spec 10939 51 10989
mp 481 10990 1272
mp 441 10991 1272
intro 10992
mp 481 1272 1272
intro 10994
intro 10995
mp 483 1272 10996
intro 10997
dne 10998
mp 481 10993 10999
intro 11000
mp 469 1272 1272
intro 11002
intro 11003
mp 483 1272 11004
intro 11005
dne 11006
mp 469 11001 11007
intro 11008
mp 484 1272 1272
intro 11010
intro 11011
mp 486 1272 11012
intro 11013
dne 11014
mp 484 11009 11015
intro 11016
mp 486 1272 2780
intro 11018
dne 11019
mp 441 11017 11020
intro 11021
mp 487 11022 1272
mp 10925 1272 11023
intro 11024
gen 11025
mp 489 1272 11026
intro 11027
dne 11028
mp 10924 1272 11029
intro 11030
gen 11031
mp 492 1272 11032
intro 11033
dne 11034
intro 11035
gen 11036
gen 11037
mp 497 10923 11038
intro 11039
+ 839 17
= 11041 232
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 396 11046
imp 11047 89
+ 4527 112
= 11049 446
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 4331 11054
imp 11055 89
= 7 3677
imp 11057 89
all 11058
imp 11059 89
+ 4527 5
= 11061 446
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11060 11066
imp 11067 89
imp 11068 276
imp 11056 11069
+ 4539 17
= 11071 531
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 3716 11076
imp 11077 89
= 7 3712
imp 11079 89
all 11080
imp 11081 89
+ 4539 5
= 11083 531
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11082 11088
imp 11089 89
imp 11090 104
imp 11078 11091
all 11092
= 336 583
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 334 11098
imp 11099 89
= 348 583
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 347 11105
imp 11106 89
imp 11107 104
imp 11100 11108
all 11109
all 11110
spec 360 127 1272
spec 11111 362 11112
spec 11093 5 11113
spec 11070 1 11114
+ 3682 5
= 446 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11060 11121
imp 11122 89
imp 11123 11068
+ 4561 5
= 11125 531
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 882 11130
imp 11131 89
imp 891 11132
all 11133
= 583 369
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 367 11139
imp 11140 89
= 378 583
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 367 11146
imp 11147 89
imp 11141 11148
all 11149
all 11150
spec 389 127 1272
spec 11151 112 11152
spec 11134 17 11153
spec 11124 5 11154
mp 405 11155 1272
mp 11048 11115 11156
spec 11124 1 11154
mp 417 11158 1272
mp 10615 11157 11159
intro 11160
intro 11161
gen 11162
gen 11163
gen 11164
gen 11165
gen 11166
mp 424 11040 11167
intro 11168
mp 375 1272 10665
intro 11170
dne 11171
mp 367 1272 11172
spec 11043 1 1272
= 10678 1
subst 11175 369 127 4272 10685
mp 379 11174 11176
intro 11177
mp 11045 1272 11178
intro 11179
gen 11180
mp 372 4262 11181
intro 11182
dne 11183
mp 382 11173 11184
intro 11185
intro 11186
gen 11187
gen 11188
gen 11189
gen 11190
mp 390 11169 11191
intro 11192
imp 243 89
all 11194
= 239 10823
= 4914 3386
= 127 112
imp 11197 11198
= 5144 13
= 232 5
imp 11200 11201
all 11202
spec 46 112 1272
spec 11203 17 11204
spec 11199 238 11205
+ 8227 127
= 11207 1
= 446 1
+ 7748 112
+ 8227 112
= 11210 11211
imp 710 276
imp 121 11213
spec 214 5 1272
spec 11214 1 11215
= 254 233
imp 11217 89
all 11218
imp 11219 89
= 231 526
imp 11221 89
all 11222
imp 11223 89
+ 603 112
= 11225 446
+ 7748 127
= 11227 446
imp 11228 204
imp 11226 11229
imp 11224 11230
= 1336 1753
imp 11232 89
all 11233
imp 11234 89
+ 3198 127
= 11236 531
* 526 1
+ 11238 232
= 11239 531
imp 11240 204
imp 11237 11241
imp 11235 11242
all 11243
= 1361 1792
imp 11245 89
all 11246
imp 11247 89
+ 3395 232
= 11249 583
* 1753 1
+ 11251 17
= 11252 583
imp 11253 204
imp 11250 11254
imp 11248 11255
all 11256
all 11257
= 231 1888
imp 11259 89
all 11260
imp 11261 89
+ 9915 112
= 11263 1010
* 1792 1
+ 11265 17
= 11266 1010
imp 11267 204
imp 11264 11268
imp 11262 11269
all 11270
all 11271
all 11272
= 239 1933
= 242 1933
imp 11275 204
imp 11274 11276
imp 237 11277
all 11278
all 11279
all 11280
all 11281
spec 251 232 1272
spec 11282 127 11283
spec 11273 17 11284
spec 11258 112 11285
spec 11244 1 11286
spec 11231 5 11287
mp 11220 11288 1272
mp 243 11289 1272
mp 240 11290 1272
mp 108 11216 11291
= 1336 526
imp 11293 89
all 11294
imp 11295 89
= 11207 446
= 11210 446
imp 11298 710
imp 11297 11299
imp 11296 11300
= 1361 1753
imp 11302 89
all 11303
imp 11304 89
+ 3198 232
= 11306 531
+ 11238 127
= 11308 531
imp 11309 204
imp 11307 11310
imp 11305 11311
all 11312
= 2527 1792
imp 11314 89
all 11315
imp 11316 89
+ 3395 446
= 11318 583
imp 11319 11254
imp 11317 11320
all 11321
all 11322
spec 11273 112 11284
spec 11323 17 11324
spec 11313 5 11325
spec 11301 1 11326
mp 237 11327 1272
mp 240 11328 1272
mp 243 11329 1272
mp 204 11292 11330
subst 2492 5 1 11331 2494
subst 6853 1 5 11332 6855
refl 10823
law 11334
subst 11212 5 1 11333 11335
= 1 11225
refl 242
law 11338
subst 11337 242 232 1272 11339
subst 11209 242 10823 11336 11340
subst 11208 232 10823 11341 1272
mp 11196 11206 11342
mp 10005 1272 11343
intro 11344
gen 11345
mp 11195 1272 11346
intro 11347
dne 11348
mp 37 1272 11349
intro 11350
gen 11351
mp 339 1272 11352
intro 11353
dne 11354
intro 11355
mp 352 1272 1272
intro 11357
intro 11358
mp 354 1272 11359
intro 11360
dne 11361
mp 352 11356 11362
intro 11363
mp 354 1272 10900
intro 11365
dne 11366
mp 347 11364 11367
intro 11368
mp 355 11369 1272
intro 11370
mp 340 1272 1272
intro 11372
intro 11373
mp 342 1272 11374
intro 11375
dne 11376
mp 340 11371 11377
intro 11378
mp 334 1272 1272
intro 11380
intro 11381
mp 342 1272 11382
intro 11383
dne 11384
mp 334 11379 11385
intro 11386
mp 343 11387 1272
intro 11388
intro 11389
gen 11390
gen 11391
gen 11392
gen 11393
mp 361 11193 11394
intro 11395
imp 288 89
mp 308 1272 1272
intro 11398
intro 11399
mp 310 1272 11400
intro 11401
dne 11402
= 0 17
imp 11404 89
= 2 112
imp 11406 89
all 11407
imp 11408 89
= 0 1
imp 11410 89
imp 11411 220
imp 97 11412
spec 210 0 1272
spec 11413 17 11414
spec 97 17 1272
mp 11409 11415 11416
refl 0
law 11418
subst 191 0 17 1272 11419
mp 288 1272 11420
intro 11421
mp 11405 11417 11422
mp 294 11403 11423
= 147 232
imp 11425 89
imp 268 11426
imp 11427 89
imp 11428 89
all 11429
= 112 0
imp 11431 289
imp 11430 89
imp 748 11433
imp 11434 89
imp 11432 11435
mp 11434 1272 1272
intro 11437
intro 11438
mp 11436 1272 11439
intro 11440
dne 11441
= 0 112
imp 11443 89
= 2 127
imp 11445 89
all 11446
imp 11447 89
spec 11413 112 11414
spec 97 112 1272
mp 11448 11449 11450
subst 191 0 112 1272 11419
mp 11431 1272 11452
intro 11453
mp 11444 11451 11454
mp 748 11442 11455
imp 10005 187
+ 259 5
= 11458 232
imp 11459 89
imp 876 11460
imp 11461 89
= 254 446
imp 11463 89
all 11464
imp 11465 89
* 232 127
+ 11467 17
= 11468 446
imp 11469 89
imp 11466 11470
imp 11471 89
* 232 112
+ 11473 1
= 11474 446
imp 11475 89
imp 4700 11476
imp 11477 89
imp 11198 277
imp 11479 89
imp 11478 11480
imp 11472 11481
= 231 531
imp 11483 89
all 11484
imp 11485 89
* 446 232
+ 11487 112
= 11488 531
imp 11489 89
imp 11486 11490
imp 11491 89
= 7 531
imp 11493 89
all 11494
imp 11495 89
+ 5449 1
= 11497 531
imp 11498 89
imp 11496 11499
imp 11500 89
imp 1397 89
imp 11201 11502
imp 11503 89
imp 11501 11504
imp 11492 11505
all 11506
* 531 446
+ 11508 17
= 11509 583
imp 11510 89
imp 3440 11511
imp 11512 89
= 7 583
imp 11514 89
all 11515
imp 11516 89
* 531 5
+ 11518 1
= 11519 583
imp 11520 89
imp 11517 11521
imp 11522 89
= 446 5
imp 11524 277
imp 11525 89
imp 11523 11526
imp 11513 11527
all 11528
all 11529
* 583 112
+ 11531 17
= 11532 1010
imp 11533 89
imp 2222 11534
imp 11535 89
= 7 1010
imp 11537 89
all 11538
imp 11539 89
+ 8201 1
= 11541 1010
imp 11542 89
imp 11540 11543
imp 11544 89
imp 11545 279
imp 11536 11546
all 11547
all 11548
all 11549
= 260 1933
imp 11551 89
imp 258 11552
imp 11553 89
= 270 1933
imp 11555 89
imp 268 11556
imp 11557 89
imp 11558 279
imp 11554 11559
all 11560
all 11561
all 11562
all 11563
spec 286 232 1272
spec 11564 127 11565
spec 11550 112 11566
spec 11530 5 11567
spec 11507 17 11568
spec 11482 1 11569
mp 11462 11570 1272
mp 11428 11571 1272
mp 10005 1272 1272
intro 11573
intro 11574
mp 11457 11572 11575
intro 11576
dne 11577
intro 11578
mp 11425 1272 1272
intro 11580
intro 11581
mp 11427 1272 11582
intro 11583
dne 11584
mp 11425 11579 11585
intro 11586
mp 268 1272 1272
intro 11588
intro 11589
mp 11427 1272 11590
intro 11591
dne 11592
mp 268 11587 11593
intro 11594
mp 11428 11595 1272
mp 10005 1272 11596
intro 11597
gen 11598
mp 11430 11456 11599
intro 11600
dne 11601
intro 11602
mp 301 1272 1272
intro 11604
intro 11605
mp 303 1272 11606
intro 11607
dne 11608
mp 301 11603 11609
intro 11610
mp 298 1272 1272
intro 11612
intro 11613
mp 303 1272 11614
intro 11615
dne 11616
mp 298 11611 11617
intro 11618
mp 304 11619 1272
mp 37 1272 11620
intro 11621
gen 11622
mp 306 11424 11623
intro 11624
dne 11625
mp 104 1272 11626
intro 11627
mp 312 1272 1272
intro 11629
intro 11630
mp 323 1272 11631
intro 11632
dne 11633
mp 288 11634 1272
subst 6853 1 0 11635 6855
mp 290 1272 1272
intro 11637
intro 11638
mp 310 1272 11639
intro 11640
dne 11641
mp 288 11642 1272
subst 276 0 1 11636 11643
mp 104 1272 11644
intro 11645
mp 11397 11628 11646
intro 11647
dne 11648
intro 11649
intro 11650
gen 11651
gen 11652
gen 11653
gen 11654
mp 330 11396 11655
intro 11656
= 232 193
imp 11658 89
all 11659
spec 221 127 1272
imp 1724 220
imp 4474 11662
spec 9192 168 9193
spec 11663 127 11664
spec 10917 17 10918
mp 11409 11666 11416
mp 4470 11665 11667
mp 258 1272 1272
intro 11669
intro 11670
mp 263 1272 11671
intro 11672
dne 11673
mp 258 11668 11674
mp 3703 11661 11675
= 127 17
imp 275 89
imp 11677 11678
imp 11679 89
= 231 6
imp 11681 89
all 11682
imp 11683 89
* 193 127
+ 11685 112
= 11686 446
imp 11687 89
imp 11684 11688
imp 11689 89
* 193 17
+ 11691 5
= 11692 446
imp 11693 89
imp 173 11694
imp 11695 89
imp 3270 10677
imp 3111 11697
spec 214 127 1272
spec 11698 17 11699
+ 6582 17
= 11701 531
+ 58 127
= 11703 531
imp 11704 752
imp 11702 11705
imp 9505 11706
= 231 253
imp 11708 89
all 11709
imp 11710 89
+ 7831 112
= 11712 583
+ 8359 232
= 11714 583
imp 11715 204
imp 11713 11716
imp 11711 11717
all 11718
= 1336 230
imp 11720 89
all 11721
imp 11722 89
+ 7683 127
= 11724 1010
= 336 1010
imp 11726 204
imp 11725 11727
imp 11723 11728
all 11729
all 11730
= 239 1985
= 242 1985
imp 11733 204
imp 11732 11734
imp 237 11735
all 11736
all 11737
all 11738
all 11739
spec 251 446 1272
spec 11740 1 11741
spec 11281 5 11742
spec 11731 112 11743
spec 11719 17 11744
spec 11707 127 11745
mp 173 11746 1272
mp 11693 11747 1272
mp 11687 11748 1272
mp 9417 11700 11749
= 1336 168
imp 11751 89
all 11752
imp 11753 89
+ 4292 127
= 11755 531
+ 58 17
= 11757 531
imp 11758 3270
imp 11756 11759
imp 11754 11760
= 1361 253
imp 11762 89
all 11763
imp 11764 89
+ 7831 232
= 11766 583
+ 8359 112
= 11768 583
imp 11769 204
imp 11767 11770
imp 11765 11771
all 11772
= 2527 230
imp 11774 89
all 11775
imp 11776 89
+ 7683 446
= 11778 1010
imp 11779 11727
imp 11777 11780
all 11781
all 11782
spec 11281 112 11742
spec 11783 5 11784
spec 11773 127 11785
spec 11761 17 11786
mp 11684 11787 1272
mp 11687 11788 1272
mp 11693 11789 1272
mp 4407 11750 11790
mp 11677 1272 11791
+ 11685 5
= 11686 11793
= 4914 42
imp 11795 11677
spec 11203 5 11204
spec 11796 11685 11797
= 11755 1
= 11701 11757
subst 4269 127 17 11791 4271
refl 11692
law 11802
subst 11800 17 127 11801 11803
= 1 11701
subst 11805 11692 446 1272 11803
subst 2568 11692 11793 11804 11806
subst 11799 446 11793 11807 1272
mp 11794 11798 11808
mp 275 11792 11809
intro 11810
intro 11811
mp 11693 1272 1272
intro 11813
intro 11814
mp 11695 1272 11815
intro 11816
dne 11817
mp 11693 11812 11818
intro 11819
mp 173 1272 1272
intro 11821
intro 11822
mp 11695 1272 11823
intro 11824
dne 11825
mp 173 11820 11826
intro 11827
+ 630 17
= 11829 531
imp 11830 89
imp 1714 11831
imp 11832 89
subst 11833 232 193 1272 1272
mp 11696 11828 11834
intro 11835
mp 11687 1272 1272
intro 11837
intro 11838
mp 11689 1272 11839
intro 11840
dne 11841
mp 11687 11836 11842
intro 11843
mp 11684 1272 1272
intro 11845
intro 11846
mp 11689 1272 11847
intro 11848
dne 11849
mp 11684 11844 11850
intro 11851
= 1336 5
imp 11853 89
all 11854
imp 11855 89
+ 4793 127
= 11857 531
imp 11858 89
imp 11856 11859
imp 11860 89
subst 11861 232 193 1272 1272
mp 11690 11852 11862
mp 11680 1272 11863
intro 11864
gen 11865
mp 11660 11676 11866
intro 11867
dne 11868
intro 11869
intro 11870
gen 11871
gen 11872
gen 11873
gen 11874
gen 11875
gen 11876
mp 287 11657 11877
intro 11878
s 11207
+ 11880 1
= 11881 11207
imp 11882 89
all 11883
imp 11884 89
spec 181 239 1272
+ 11225 1
= 11887 11207
imp 11888 89
all 11889
imp 11890 89
= 11881 11225
imp 11892 89
all 11893
imp 11894 89
+ 10493 232
s 11896
+ 11897 1
* 526 17
+ 11899 127
= 11898 11900
imp 11901 89
all 11902
imp 11903 89
+ 11900 1
= 11905 5
imp 11906 89
all 11907
imp 11908 89
= 11898 5
imp 11910 89
all 11911
imp 11912 89
imp 11909 11913
imp 11904 11914
* 1753 127
+ 11916 446
s 11917
+ 11918 1
= 11919 17
imp 11920 89
all 11921
imp 11922 89
= 11919 5
imp 11924 89
all 11925
imp 11926 89
imp 108 11927
imp 11923 11928
all 11929
s 239
spec 125 11931 1272
spec 11930 242 11932
spec 11915 239 11933
+ 8227 233
+ 11935 1
= 11936 11225
imp 11937 89
all 11938
imp 11939 89
= 11881 11935
imp 11941 89
all 11942
imp 11943 89
+ 10493 526
= 11898 11945
imp 11946 89
all 11947
imp 11948 89
+ 11945 1
= 11950 5
imp 11951 89
all 11952
imp 11953 89
imp 11954 11913
imp 11949 11955
spec 11930 10859 11932
spec 11956 242 11957
+ 8227 230
+ 11959 1
= 11960 11935
imp 11961 89
all 11962
imp 11963 89
= 11881 11959
imp 11965 89
all 11966
imp 11967 89
+ 10493 233
= 11898 11969
imp 11970 89
all 11971
imp 11972 89
+ 11969 1
= 11974 5
imp 11975 89
all 11976
imp 11977 89
imp 11978 11913
imp 11973 11979
+ 238 253
spec 11930 11981 11932
spec 11980 10859 11982
= 11931 11981
= 11880 1
imp 11985 11913
spec 110 11931 1272
spec 11986 11981 11987
= 1 11959
addS 238 112
law 11990
refl 11981
law 11992
subst 11989 11981 11931 11991 11993
mp 11984 11988 11994
mp 11968 11983 11995
+ 8227 1
= 11997 8227
imp 11998 89
all 11999
imp 12000 89
+ 10493 1
= 12002 10493
imp 12003 89
all 12004
imp 12005 89
+ 10493 5
= 11974 12007
imp 12008 89
all 12009
imp 12010 89
imp 11856 12011
imp 12006 12012
+ 11916 1
= 12014 11916
imp 12015 89
all 12016
imp 12017 89
+ 11916 17
+ 12019 1
+ 11916 5
= 12020 12021
imp 12022 89
all 12023
imp 12024 89
imp 108 12025
imp 12018 12026
all 12027
+ 2641 1
= 12029 112
imp 12030 89
all 12031
imp 12032 89
+ 2641 17
+ 12034 1
= 12035 135
imp 12036 89
all 12037
imp 12038 89
imp 108 12039
imp 12033 12040
all 12041
all 12042
spec 144 238 1272
spec 12043 238 12044
spec 12028 253 12045
spec 12013 230 12046
spec 92 238 1272
mp 12001 12047 12048
mp 237 12049 1272
mp 11964 11996 12050
mp 11944 11958 12051
+ 603 1
= 12053 11225
imp 12054 89
all 12055
imp 12056 89
= 11936 603
imp 12058 89
all 12059
imp 12060 89
= 11950 11899
imp 12062 89
all 12063
imp 12064 89
+ 11899 1
= 12066 5
imp 12067 89
all 12068
imp 12069 89
imp 12070 11954
imp 12065 12071
+ 11916 1753
+ 12073 1
= 12074 17
imp 12075 89
all 12076
imp 12077 89
= 12074 5
imp 12079 89
all 12080
imp 12081 89
imp 108 12082
imp 12078 12083
all 12084
spec 125 10859 1272
spec 12085 241 12086
spec 12072 242 12087
* 233 168
+ 12089 1
= 12090 603
imp 12091 89
all 12092
imp 12093 89
= 11936 12089
imp 12095 89
all 12096
imp 12097 89
* 526 253
= 11950 12099
imp 12100 89
all 12101
imp 12102 89
+ 12099 1
= 12104 5
imp 12105 89
all 12106
imp 12107 89
imp 12108 11954
imp 12103 12109
spec 12085 10855 12086
spec 12110 241 12111
= 10859 10855
= 11935 1
imp 12114 11954
spec 110 10859 1272
spec 12115 10855 12116
= 1 12089
mulS 230 5
law 12119
refl 10855
law 12121
subst 12118 10855 10859 12120 12122
mp 12113 12117 12123
mp 12098 12112 12124
= 12104 3198
imp 12126 89
all 12127
imp 12128 89
imp 1714 12129
imp 10492 12130
= 2527 1753
imp 12132 89
all 12133
imp 12134 89
* 1753 17
+ 12136 1
= 12137 3395
imp 12138 89
all 12139
imp 12140 89
imp 108 12141
imp 12135 12142
all 12143
= 2540 112
imp 12145 89
all 12146
imp 12147 89
* 1792 17
+ 12149 1
= 12150 148
imp 12151 89
all 12152
imp 12153 89
imp 108 12154
imp 12148 12155
all 12156
all 12157
spec 157 230 1272
spec 12158 230 12159
spec 12144 6 12160
spec 12131 1 12161
mp 10488 12162 10526
mp 186 12163 1272
mp 12094 12125 12164
mp 12061 12088 12165
= 242 242
spec 12055 17 1272
mp 12167 12168 11339
intro 12169
mp 12057 12166 12170
mp 11940 12052 12171
mp 11895 11934 12172
= 242 239
= 11225 1
imp 12175 11909
spec 110 242 1272
spec 12176 239 12177
= 1 11207
refl 239
law 12180
subst 12179 239 232 1272 12181
subst 12175 232 239 12182 1272
mp 12174 12178 12183
mp 11891 12173 12184
mp 11885 11886 12185
intro 12186
imp 204 89
spec 228 1 1272
spec 227 5 12189
mp 12188 12190 1272
mp 186 12187 12191
intro 12192
dne 12193
intro 12194
intro 12195
intro 12196
gen 12197
gen 12198
gen 12199
gen 12200
gen 12201
gen 12202
mp 252 11879 12203
intro 12204
imp 6853 89
spec 209 5 6835
imp 718 710
spec 206 5 1272
spec 12208 1 12209
mp 200 12210 1272
mp 204 12207 12211
spec 9392 1 9393
subst 6853 1 5 1272 6855
mp 104 12213 12214
mp 108 1272 12215
intro 12216
mp 12206 12212 12217
intro 12218
gen 12219
gen 12220
mp 229 12205 12221
intro 12222
spec 198 1 1272
imp 220 11411
spec 189 0 1272
spec 12225 1 12226
mp 220 12227 1272
subst 6853 1 0 1272 6855
mp 11410 12228 12229
intro 12230
mp 192 12224 12231
intro 12232
gen 12233
mp 222 12223 12234
intro 12235
spec 1727 1 1728
spec 6602 5 12237
spec 2457 1 2458
mp 108 12239 1272
mp 187 12240 1272
mp 186 12238 12241
mp 204 12242 1272
mp 1701 1702 12243
intro 12244
dne 12245
intro 12246
intro 12247
gen 12248
gen 12249
mp 215 12236 12250
intro 12251
mp 192 12224 1272
= 231 112
imp 12254 89
all 12255
imp 12256 89
spec 12255 1 1272
+ 230 5
= 12259 1
= 1 133
refl 135
law 12262
subst 12261 135 17 1272 12263
subst 4780 17 135 12264 4787
= 12259 128
+ 51 3386
+ 112 193
+ 127 6
= 1 12269
= 12269 1
+ 112 216
+ 127 5130
= 12273 1
+ 51 113
+ 51 3185
= 12276 216
spec 5369 1 5370
refl 12275
law 12279
subst 12277 113 3386 12278 12280
+ 127 216
+ 51 128
= 12282 12283
spec 5381 51 5382
spec 12284 1 12285
subst 12274 12275 12267 12281 12286
= 12269 128
refl 12268
law 12289
subst 12288 193 216 7619 12290
subst 12271 12272 12267 12287 12291
subst 12270 12268 12267 12292 12290
+ 5767 1
+ 5111 5
= 12295 1
+ 5111 1
= 12297 12283
spec 7007 112 7008
spec 12298 1 12299
subst 12296 12275 12267 12281 12300
= 12259 13
refl 254
law 12303
subst 12302 253 5767 5992 12304
subst 12260 12294 12267 12301 12305
subst 12260 12267 12268 12293 12306
subst 12266 193 5 8376 12307
subst 12260 135 17 12265 12308
mp 6597 12258 12309
intro 12310
mp 12257 1272 12311
intro 12312
gen 12313
mp 196 12253 12314
intro 12315
dne 12316
mp 6600 1272 12317
intro 12318
= 112 113
= 1 5978
refl 7577
law 12322
subst 12321 7577 17 7992 12323
subst 12320 0 1 12229 12324
subst 1397 25 5 1272 12325
mp 37 1272 12326
intro 12327
dne 12328
mp 6600 1272 12329
intro 12330
mp 192 12319 12331
intro 12332
dne 12333
mp 6600 1272 12334
intro 12335
gen 12336
mp 107 1272 12337
intro 12338
dne 12339
intro 12340
intro 12341
gen 12342
gen 12343
mp 211 12252 12344
intro 12345
imp 186 89
= 8 168
imp 12348 89
all 12349
imp 12350 89
imp 12347 12351
all 12352
imp 206 12353
all 12354
imp 97 89
imp 12356 9157
all 12357
ind 206
mp 97 1272 6608
intro 12360
dne 12361
intro 12362
gen 12363
mp 12358 12359 12364
= 25 253
imp 12366 89
all 12367
imp 12368 89
spec 175 1 1272
spec 174 17 12370
imp 9219 752
spec 12372 1 1272
imp 924 11684
spec 175 17 1272
spec 12374 1 12375
mp 121 12376 1272
subst 1724 193 5 8376 12377
mp 6600 1272 12378
intro 12379
mp 718 12373 12380
mp 710 12371 12381
subst 9215 193 5 8376 12382
mp 12369 1272 12383
intro 12384
gen 12385
mp 196 12253 12386
intro 12387
dne 12388
mp 12351 1272 12389
intro 12390
spec 97 6 1272
subst 9140 0 1 12229 12392
mp 12351 1272 12393
intro 12394
mp 192 12391 12395
intro 12396
dne 12397
intro 12398
gen 12399
intro 12400
gen 12401
mp 12355 12365 12402
mp 207 12346 12403
intro 12404
= 193 0
imp 12406 89
= 6 193
imp 12408 89
all 12409
imp 12410 89
imp 12407 12411
imp 198 12412
all 12413
= 0 0
imp 12415 89
= 0 193
imp 12417 89
all 12418
imp 12419 89
imp 12416 12420
ind 198
mp 12415 1272 11419
intro 12423
dne 12424
intro 12425
mp 12421 12422 12426
= 193 193
spec 12409 1 1272
refl 193
law 12430
mp 12428 12429 12431
intro 12432
intro 12433
intro 12434
gen 12435
mp 12414 12427 12436
mp 199 12405 12437
intro 12438
mp 186 12238 1272
spec 110 1 1272
spec 109 5 12441
subst 2492 5 1 1272 2494
mp 6853 12442 12443
mp 204 12440 12444
mp 1701 1702 12445
intro 12446
intro 12447
gen 12448
gen 12449
mp 190 12439 12450
intro 12451
nz 1
law 12453
+ 5 193
= 12455 7575
+ 1 6
= 12457 1660
= 6 0
imp 12458 12459
+ 1 168
= 12461 13
= 168 5
imp 12462 12463
all 12464
spec 46 193 1272
spec 12465 0 12466
spec 12460 5 12467
+ 17 6
= 12469 1
= 1 7577
refl 7575
law 12472
subst 12471 7575 5 7581 12473
subst 7553 5 7575 12474 1272
+ 17 5130
= 12476 1
+ 17 216
= 12478 7563
spec 5222 51 5223
spec 12479 1 12480
subst 12477 6456 7550 7561 12481
= 12469 25
refl 12455
law 12484
subst 12483 193 216 7619 12485
subst 12470 6455 7550 12482 12486
subst 12470 7550 7 7596 12487
subst 12470 7 7575 12475 12488
mp 12456 12468 12489
mp 12406 12454 12490
mp 89 1272 12491
intro 12492
gen 12493
mp 179 1272 12494
intro 12495
dne 12496
intro 12497
gen 12498
mp 182 12452 12499
intro 12500
spec 9503 1 1272
+ 253 5
= 12503 193
= 1 135
refl 25
law 12506
subst 12505 25 5 1272 12507
subst 2492 5 25 12508 2494
= 12503 1
+ 51 42
s 25
s 135
= 1 12513
= 12513 1
+ 42 51
+ 5 112
+ 12517 51
= 12518 1
+ 1 7554
spec 6457 17 6459
+ 1 7572
+ 5 5974
= 12523 8
refl 12522
law 12525
subst 12524 7572 7554 7987 12526
+ 12517 1
= 12528 5220
spec 22 17 4910
spec 12529 51 12530
subst 12519 12522 12520 12527 12531
subst 12519 12520 12511 12521 12532
s 42
= 1 12518
+ 42 0
s 12536
+ 12517 0
s 12538
= 12539 193
add0 42
law 12541
refl 12537
law 12543
subst 12540 12536 42 12542 12544
addS 42 0
law 12546
subst 12519 12537 12534 12545 12547
refl 12516
law 12549
subst 12535 12516 12534 12548 12550
= 12513 193
spec 3387 1 3388
refl 12512
law 12554
subst 12552 25 42 12553 12555
subst 12515 12534 12516 12551 12556
subst 12515 12516 12511 12533 12557
subst 12514 12512 12511 12558 12555
+ 5767 5
= 12560 1
+ 51 135
= 12562 216
refl 7563
law 12564
subst 12563 25 42 12553 12565
= 12294 12275
spec 7007 17 7008
spec 12567 1 12568
subst 12561 7563 12511 12566 12569
= 12503 13
refl 169
law 12572
subst 12571 168 7554 8002 12573
subst 12510 7562 12511 12570 12574
subst 12510 12511 12512 12559 12575
subst 12504 25 5 12509 12576
mp 170 12502 12577
intro 12578
mp 9505 1272 12579
intro 12580
gen 12581
mp 107 1272 12582
intro 12583
dne 12584
intro 12585
gen 12586
gen 12587
mp 176 12501 12588
intro 12589
spec 130 1 1272
+ 113 5
= 12592 18
= 5691 113
= 3185 112
imp 12594 12595
= 3046 8
= 3045 5
imp 12597 12598
all 12599
spec 40 113 1272
spec 12600 17 12601
spec 12596 5 12602
+ 3185 17
= 12604 1
+ 1 12517
+ 133 5
= 1 12607
= 12607 1
+ 17 127
+ 12610 5
= 12611 1
+ 5 3386
spec 32 112 5238
+ 17 3185
= 12615 25
refl 5220
law 12617
subst 12616 113 3386 12278 12618
+ 12610 1
+ 17 128
= 12620 12621
spec 4867 112 4868
spec 12622 1 12623
subst 12612 5220 12613 12619 12624
subst 12612 12613 12606 12614 12625
= 12607 13
spec 5369 5 5370
refl 159
law 12629
subst 12627 135 12517 12628 12630
subst 12609 12528 12606 12626 12631
subst 12608 159 12606 12632 12630
+ 3386 5
+ 5 127
+ 12635 17
= 12636 1
+ 1 135
+ 5 133
= 12639 8
refl 12638
law 12641
subst 12640 135 12517 12628 12642
+ 12635 1
= 12644 5390
spec 22 112 4910
spec 12645 5 12646
subst 12637 12638 12606 12643 12647
= 12604 42
refl 12592
law 12650
subst 12649 113 3386 12278 12651
subst 12605 12634 12606 12648 12652
subst 12605 12606 159 12633 12653
subst 12605 159 18 1272 12654
mp 12593 12603 12655
mp 114 12591 12656
intro 12657
mp 132 1272 12658
intro 12659
gen 12660
mp 162 1272 12661
intro 12662
dne 12663
intro 12664
gen 12665
gen 12666
gen 12667
mp 167 12590 12668
intro 12669
= 11474 146
imp 12671 89
all 12672
imp 12673 89
* 446 127
+ 12675 1
= 12676 11473
imp 12677 89
all 12678
imp 12679 89
+ 1278 5476
+ 11473 12681
= 12682 146
spec 12678 12681 1272
+ 1906 64
+ 12675 12685
= 12686 630
= 1 4749
refl 844
law 12689
subst 12688 844 127 1272 12690
subst 4269 127 844 12691 4271
* 4749 5
+ 1906 12693
+ 12675 12694
* 4749 1
= 12695 12696
= 1 3185
refl 113
law 12699
subst 12698 113 17 1272 12700
subst 4780 17 113 12701 4787
= 12695 1
+ 1278 1060
+ 4793 12704
+ 64 12705
* 844 113
* 4749 3185
= 1 12708
= 12708 1
+ 5 232
* 12711 3386
+ 17 446
* 12713 12635
= 12714 1
+ 64 1278
+ 4793 1060
+ 12716 12717
+ 5625 1906
+ 447 1761
+ 12719 12720
= 12721 1
+ 1278 12717
+ 64 12723
+ 1906 12720
+ 5625 12725
= 12726 5642
+ 1906 4837
+ 447 6992
= 12728 12729
spec 8046 4793 8047
spec 12730 1060 12731
refl 12724
law 12733
subst 12727 12723 12705 12732 12734
+ 12719 1
+ 5625 6992
= 12736 12737
spec 5758 1278 5759
spec 12738 12717 12739
subst 12722 12724 12706 12735 12740
* 5 3386
* 232 3386
+ 12742 12743
* 17 12635
* 446 12635
+ 12745 12746
= 12747 1
+ 12716 12743
+ 12719 12746
= 12750 12736
= 12746 1
+ 5127 11473
+ 5449 12675
= 12754 1
+ 4793 11473
+ 447 12675
= 12757 4837
spec 5456 112 5457
refl 12756
law 12760
subst 12758 11473 1060 12759 12761
+ 1 12675
= 12754 12763
refl 12753
law 12765
subst 12764 5127 4793 5458 12766
subst 12755 12756 12717 12762 12767
* 446 8
+ 5449 5455
= 12769 12770
* 531 8
+ 11518 8190
= 12772 12773
all 12774
spec 74 232 1272
spec 12775 1 12776
spec 12771 112 12777
subst 12752 12753 12717 12768 12778
refl 12749
law 12780
subst 12751 12743 12717 12779 12781
+ 1 12746
= 12747 12783
= 12745 1
+ 59 1278
+ 69 1906
= 12787 7866
refl 12786
law 12789
subst 12788 59 64 7052 12790
spec 4979 1 4980
spec 72 112 12792
subst 12785 12786 12716 12791 12793
refl 12744
law 12795
subst 12784 12742 12716 12794 12796
subst 12748 12749 12718 12782 12797
* 12713 1
+ 70 5455
= 12799 12800
* 135 1
+ 684 59
= 12802 12803
all 12804
spec 80 5 1272
spec 12805 232 12806
spec 12801 3386 12807
subst 12715 12744 12718 12798 12808
subst 12715 12718 12706 12741 12809
* 12711 113
* 12713 3185
= 12812 12799
refl 12811
law 12814
subst 12813 113 3386 12278 12815
* 1 3185
= 12708 12817
spec 5073 5 5074
refl 12707
law 12820
subst 12818 844 12711 12819 12821
subst 12710 12811 12712 12816 12822
subst 12710 12712 12706 12810 12823
subst 12709 12707 12706 12824 12821
+ 4793 1278
+ 64 12826
+ 1060 12827
+ 447 1906
+ 5625 12829
+ 1761 12830
= 12831 1
+ 1060 12826
+ 64 12833
+ 1761 12829
+ 5625 12835
= 12836 5642
= 12835 1
+ 1060 1278
+ 4793 12839
+ 1761 1906
+ 447 12841
= 12842 4837
+ 1761 1
+ 1 1761
= 12844 12845
spec 15 1060 1272
spec 12846 1278 12847
refl 12840
law 12849
subst 12843 12839 12704 12848 12850
+ 1761 4837
+ 447 12844
= 12852 12853
+ 1816 8
+ 1816 1
+ 5 12856
= 12855 12857
all 12858
spec 34 1060 1272
spec 12859 4793 12860
spec 12854 1278 12861
subst 12838 12840 12705 12851 12862
refl 12834
law 12864
subst 12837 12833 12705 12863 12865
+ 1761 5642
+ 5625 12844
= 12867 12868
spec 12859 64 12860
spec 12869 12826 12870
subst 12832 12834 12706 12866 12871
* 844 1
+ 1278 12873
+ 1060 12874
+ 1761 12694
= 12876 12844
= 12694 1
+ 64 4793
+ 1278 12879
+ 5625 447
+ 1906 12881
= 12882 1
+ 1278 4793
+ 64 12884
+ 1906 447
+ 5625 12886
= 12887 5642
spec 7867 4793 7868
refl 12885
law 12890
subst 12888 12884 12826 12889 12891
+ 1906 5642
= 12893 12737
spec 8046 64 8047
spec 12894 4793 12895
subst 12883 12885 12827 12892 12896
= 12694 6992
= 12693 1
* 12711 1
* 12713 5
= 12901 1
+ 59 5127
+ 69 5449
= 12904 1
+ 64 5127
+ 5625 5449
= 12907 5642
refl 12906
law 12909
subst 12908 5127 4793 5458 12910
= 12904 5462
refl 12903
law 12913
subst 12912 59 64 7052 12914
subst 12905 12906 12879 12911 12915
spec 12801 1 12807
subst 12902 12903 12879 12916 12917
= 12693 64
refl 12873
law 12920
subst 12919 844 12711 12819 12921
subst 12899 12900 12879 12918 12922
refl 12874
law 12924
subst 12898 12873 12879 12923 12925
subst 12878 12880 12827 12897 12926
refl 12875
law 12928
subst 12877 12874 12827 12927 12929
+ 1 12694
= 12695 12931
+ 11473 12874
refl 12933
law 12934
subst 12932 11473 1060 12759 12935
subst 12703 12875 12828 12930 12936
subst 12703 12828 12706 12872 12937
subst 12703 12706 12707 12825 12938
subst 12697 113 17 12702 12939
subst 12687 844 127 12692 12940
mp 12683 12684 12941
intro 12942
mp 12680 1272 12943
intro 12944
gen 12945
mp 116 1272 12946
intro 12947
dne 12948
mp 12674 1272 12949
intro 12950
gen 12951
mp 131 1272 12952
intro 12953
dne 12954
intro 12955
intro 12956
gen 12957
gen 12958
gen 12959
gen 12960
mp 158 12670 12961
intro 12962
+ 232 112
+ 12964 1
= 12965 133
imp 12966 89
all 12967
imp 12968 89
+ 446 127
+ 12970 1
= 12971 12964
imp 12972 89
all 12973
imp 12974 89
+ 12964 8
= 12976 133
spec 12973 8 1272
+ 12970 18
= 12979 3386
+ 4749 1
= 12979 12981
= 12979 1
+ 112 232
+ 5 12984
+ 1 12985
+ 844 113
+ 4749 3185
= 1 12988
= 12988 1
+ 12711 3386
+ 12713 12635
= 12992 1
+ 1 12984
+ 5 12994
spec 32 12984 5238
+ 232 3386
+ 5 12997
+ 446 12635
+ 17 12999
= 13000 25
= 12999 1
+ 1 12964
+ 5 12970
= 13004 8
spec 5073 112 5074
refl 13003
law 13007
subst 13005 12964 12984 13006 13008
+ 446 8
+ 5 3107
= 13010 13011
+ 531 8
+ 5 3122
= 13013 13014
all 13015
spec 34 232 1272
spec 13016 1 13017
spec 13012 112 13018
subst 13002 13003 12994 13009 13019
refl 12998
law 13021
subst 13001 12997 12994 13020 13022
+ 12713 1
+ 17 3107
= 13024 13025
spec 4867 232 4868
spec 13026 3386 13027
subst 12993 12998 12995 13023 13028
subst 12993 12995 12986 12996 13029
+ 12711 113
+ 12713 3185
= 13032 13024
refl 13031
law 13034
subst 13033 113 3386 12278 13035
+ 1 3185
= 12988 13037
refl 12987
law 13039
subst 13038 844 12711 12819 13040
subst 12990 13031 12991 13036 13041
subst 12990 12991 12986 13030 13042
subst 12989 12987 12986 13043 13040
+ 12984 13
+ 127 446
+ 13046 4920
= 13047 1
+ 1 12711
+ 112 13049
+ 5 12713
+ 127 13051
= 13052 1
+ 112 12711
+ 1 13054
+ 127 12713
+ 5 13056
= 13057 8
+ 127 25
= 13059 12621
spec 5381 5 5382
spec 13060 232 13061
refl 13055
law 13063
subst 13058 13054 12985 13062 13064
spec 5391 12711 5392
subst 13053 13055 12986 13065 13066
+ 232 13
+ 112 13068
+ 446 4920
+ 127 13070
= 13071 128
= 13070 1
+ 1 844
+ 5 4749
= 13075 8
refl 13074
law 13077
subst 13076 844 12711 12819 13078
spec 13012 5 13018
subst 13073 13074 13049 13079 13080
refl 13069
law 13082
subst 13072 13068 13049 13081 13083
+ 13046 1
+ 127 3107
= 13085 13086
+ 844 1
= 13088 5378
all 13089
spec 23 112 1272
spec 13090 232 13091
spec 13087 13 13092
subst 13048 13069 13050 13084 13093
subst 13048 13050 12986 13067 13094
+ 12984 8
+ 13046 18
= 13097 13085
refl 13096
law 13099
subst 13098 8 13 5180 13100
+ 1 18
= 12979 13102
refl 12976
law 13104
subst 13103 12964 12984 13006 13105
subst 12983 13096 13045 13101 13106
subst 12983 13045 12986 13095 13107
subst 12983 12986 12987 13044 13108
subst 12982 113 17 12702 13109
subst 12980 844 127 12692 13110
mp 12977 12978 13111
intro 13112
mp 12975 1272 13113
intro 13114
gen 13115
mp 116 1272 13116
intro 13117
dne 13118
mp 12969 1272 13119
intro 13120
gen 13121
mp 131 1272 13122
intro 13123
dne 13124
intro 13125
intro 13126
gen 13127
gen 13128
gen 13129
gen 13130
mp 145 12963 13131
intro 13132
= 5389 17
spec 9415 8 1272
+ 232 18
= 13136 1
= 13136 13
= 1 3045
subst 13139 3185 112 1272 3192
refl 112
law 13141
subst 6795 112 3185 13140 13142
+ 1 12635
+ 3045 5
= 1 13145
= 13145 1
+ 3383 5
= 13148 1
+ 5 4914
spec 32 127 5238
+ 17 844
= 13152 25
spec 5145 1 5146
refl 5390
law 13155
subst 13153 128 4914 13154 13156
+ 3383 1
+ 17 3095
= 13158 13159
spec 4867 127 4868
spec 13160 1 13161
subst 13149 5390 13150 13157 13162
subst 13149 13150 13144 13151 13163
= 13145 13
spec 5145 5 5146
refl 5691
law 13167
subst 13165 3185 12635 13166 13168
subst 13147 12644 13144 13164 13169
subst 13146 5691 13144 13170 13168
+ 127 13
+ 232 4920
= 13173 1
+ 5 3045
= 13175 8
refl 13037
law 13177
subst 13176 3185 12635 13166 13178
all 13012
spec 34 127 1272
spec 13180 1 13181
spec 5380 5 13182
subst 13174 13037 13144 13179 13183
= 13136 3095
refl 5389
law 13186
subst 13185 8 13 5180 13187
subst 13137 13172 13144 13184 13188
subst 13137 13144 5691 13171 13189
subst 13138 3185 112 13143 13190
subst 13137 113 17 12702 13191
mp 13134 13135 13192
intro 13193
mp 9417 1272 13194
intro 13195
gen 13196
mp 116 1272 13197
intro 13198
dne 13199
mp 4413 1272 13200
intro 13201
gen 13202
mp 116 1272 13203
intro 13204
dne 13205
intro 13206
intro 13207
gen 13208
gen 13209
gen 13210
mp 126 13133 13211
intro 13212
= 7575 1
spec 106 0 1272
= 7577 1
subst 13216 5 1 1272 7581
mp 13214 13215 13217
intro 13218
intro 13219
gen 13220
gen 13221
mp 111 13213 13222
intro 13223
= 1678 193
spec 100 51 1272
= 1 6
subst 13227 193 216 7619 12431
subst 7605 216 193 13228 7603
mp 13225 13226 13229
intro 13230
gen 13231
mp 103 13224 13232
intro 13233
spec 95 1 1272
spec 3 1 1272
mp 3 13235 13236
intro 13237
gen 13238
mp 98 13234 13239
intro 13240
= 1660 1
spec 90 0 1272
mp 13242 13243 7609
intro 13244
gen 13245
mp 93 13241 13246
intro 13247
* 69 193
* 5 193
* 17 13250
= 13249 13251
imp 84 13252
all 13253
* 59 0
* 1 0
* 5 13256
= 13255 13257
ind 84
* 69 0
= 13260 1
* 5 0
* 17 0
= 13263 70
= 1 13262
mul0 1
law 13266
refl 13256
law 13268
subst 13265 13256 0 13267 13269
refl 13262
law 13271
subst 13264 0 13256 13270 13272
= 1 13263
mul0 5
law 13275
subst 13274 13262 0 13276 13272
subst 11410 13262 13257 13273 13277
mul0 59
law 13279
subst 13261 0 13257 13278 13280
mp 13258 13259 13281
* 299 6
= 13283 1
+ 82 69
* 299 5
+ 13286 299
= 13287 1
+ 83 69
+ 8298 299
= 13290 1
+ 59 5
* 17 13292
+ 69 17
* 112 13294
= 13295 684
* 17 6
= 1 13297
mulS 5 1
law 13299
refl 13250
law 13301
subst 13298 13250 13292 13300 13302
refl 13293
law 13304
subst 13296 13292 13250 13303 13305
= 1 13295
+ 69 1
* 112 13308
+ 8298 684
= 13309 13310
spec 5825 59 5826
spec 13311 5 13312
subst 13307 13293 13289 13313 13305
subst 13291 13293 13251 13306 13314
= 13287 7355
refl 13285
law 13317
subst 13316 82 83 1272 13318
subst 13288 13289 13251 13315 13319
mulS 69 1
law 13321
subst 13284 13285 13251 13320 13322
intro 13323
gen 13324
mp 13254 13282 13325
gen 13326
gen 13327
mp 87 13248 13328
intro 13329
+ 112 17
* 13331 5
= 13332 1
* 1 18
* 5 13331
= 13335 1
+ 6961 64
+ 1278 5625
= 13338 1
+ 70 64
+ 148 5625
= 13341 313
spec 66 1 1272
spec 65 5 13343
refl 13340
law 13345
subst 13342 64 59 13344 13346
+ 1 5625
= 13338 13348
spec 65 17 13343
refl 13337
law 13351
subst 13349 6961 70 13350 13352
subst 13339 13340 77 13347 13353
* 5 113
+ 1278 59
= 13355 13356
spec 73 17 5016
spec 13357 5 13358
subst 13336 13337 77 13354 13359
* 13331 1
* 1 13331
= 13361 13362
spec 66 18 1272
spec 13363 1 13364
subst 13333 13334 77 13360 13365
gen 13366
gen 13367
gen 13368
mp 81 13330 13369
intro 13370
* 17 12455
* 17 193
+ 69 13373
= 13372 13374
imp 72 13375
all 13376
* 5 1660
+ 59 13262
= 13378 13379
ind 72
* 17 7575
= 13382 1
= 69 1
+ 59 0
+ 69 0
= 13386 13308
refl 13385
law 13388
subst 13387 0 13262 13277 13389
= 1 13386
add0 59
law 13392
subst 13391 13385 59 13393 13389
subst 13384 13385 13379 13390 13394
= 13382 70
refl 13378
law 13397
subst 13396 1660 1 7609 13398
subst 13383 59 13379 13395 13399
mp 13380 13381 13400
* 112 12469
= 13402 1
* 17 9
s 18
* 112 13405
= 13406 1
+ 68 17
* 112 18
+ 13409 112
= 13410 1
+ 71 17
+ 299 148
+ 13413 112
= 13414 1
+ 70 17
+ 69 13416
+ 148 112
+ 299 13418
= 13419 300
* 112 6
= 1 13421
mulS 17 1
law 13423
refl 13373
law 13425
subst 13422 13373 13416 13424 13426
refl 13417
law 13428
subst 13420 13416 13373 13427 13429
+ 13413 1
+ 299 313
= 13431 13432
+ 11458 1
+ 259 8
= 13434 13435
all 13436
spec 23 69 1272
spec 13437 70 13438
spec 13433 17 13439
subst 13415 13417 13374 13430 13440
= 13410 3386
refl 13408
law 13443
subst 13442 68 71 1272 13444
subst 13411 13412 13374 13441 13445
mulS 17 8
law 13447
subst 13407 13408 13374 13446 13448
= 13402 684
addS 5 1
law 13451
refl 13372
law 13453
subst 13450 12455 9 13452 13454
subst 13403 13404 13374 13449 13455
intro 13456
gen 13457
mp 13377 13401 13458
gen 13459
gen 13460
mp 75 13371 13461
intro 13462
= 13250 10602
imp 65 13464
all 13465
= 13256 48
ind 65
= 13262 1
* 0 5
= 1 13470
spec 49 1 1272
refl 48
law 13473
subst 13471 48 0 13472 13474
subst 13469 0 48 13475 13267
mp 13467 13468 13476
= 13297 1
= 13294 1
+ 64 5
* 6 17
= 1 13481
spec 62 1 1272
spec 61 5 13483
refl 10602
law 13485
subst 13482 10602 13480 13484 13486
= 13294 42
refl 13292
law 13489
subst 13488 59 64 1272 13490
subst 13479 13480 10602 13487 13491
subst 13478 13292 10602 13492 13300
intro 13493
gen 13494
mp 13466 13477 13495
gen 13496
mp 67 13463 13497
intro 13498
* 6 193
+ 13250 193
= 13500 13501
imp 61 13502
all 13503
+ 13256 0
= 10743 13505
ind 61
= 10747 1
+ 13262 0
= 1 13509
add0 13256
law 13511
refl 13505
law 13513
subst 13510 13505 13256 13512 13514
subst 11410 13256 13505 13515 13270
subst 13508 0 13505 13516 10751
mp 13506 13507 13517
* 168 6
= 13519 1
+ 7831 168
= 13521 1
+ 60 6
+ 69 5
+ 13524 168
= 13525 1
+ 60 5
s 13527
+ 13524 17
s 13529
= 13530 1
+ 13292 1
s 13532
+ 13294 5
s 13534
= 13535 1
+ 13292 193
+ 13294 6
= 13538 12457
refl 13537
law 13540
subst 13539 13292 13250 13303 13541
= 1 13538
addS 13292 1
law 13544
subst 13543 13537 13533 13545 13541
subst 13536 13537 13501 13542 13546
= 13530 193
+ 13524 1
+ 13308 5
= 13549 13550
+ 827 1
+ 300 5
= 13552 13553
all 13554
spec 29 59 1272
spec 13555 1 13556
spec 13551 5 13557
refl 13528
law 13559
subst 13548 13527 13532 13558 13560
subst 13531 13533 13501 13547 13561
addS 60 5
law 13563
subst 13526 13528 13501 13562 13564
= 13521 12461
subst 13566 58 60 1272 10871
subst 13522 13523 13501 13565 13567
mulS 6 1
law 13569
subst 13520 10869 13501 13568 13570
intro 13571
gen 13572
mp 13504 13518 13573
gen 13574
mp 63 13499 13575
intro 13576
* 51 193
= 13578 193
imp 56 13579
all 13580
* 51 0
= 13582 0
ind 56
mul0 51
law 13585
mp 13583 13584 13586
* 51 6
= 13588 1
+ 55 51
+ 427 51
= 13591 1
+ 55 0
s 13593
+ 427 0
s 13595
= 13596 1
s 55
= 428 193
refl 13598
law 13600
subst 13599 55 1 1272 13601
= 13596 193
add0 55
law 13604
refl 13594
law 13606
subst 13603 13593 55 13605 13607
subst 13597 13598 193 13602 13608
addS 55 0
law 13610
subst 13592 13594 193 13609 13611
mulS 51 1
law 13613
subst 13589 13590 193 13612 13614
intro 13615
gen 13616
mp 13581 13587 13617
mp 57 13577 13618
intro 13619
= 4962 1
+ 13256 1
+ 13262 5
= 13623 1
= 13623 13
refl 13622
law 13626
subst 13625 13256 0 13267 13627
subst 13624 2 1 13236 13628
mulS 1 0
law 13630
subst 13621 13622 1 13629 13631
gen 13632
mp 54 13620 13633
intro 13634
* 0 193
= 13636 0
imp 49 13637
all 13638
* 0 0
= 13640 0
ind 49
mul0 0
law 13643
mp 13641 13642 13644
* 0 6
= 13646 1
+ 48 0
+ 13470 0
= 13649 1
add0 48
law 13651
subst 13650 48 0 1272 13652
mulS 0 1
law 13654
subst 13647 13648 0 13653 13655
intro 13656
gen 13657
mp 13639 13645 13658
mp 50 13635 13659
intro 13660
= 113 25
imp 13662 10005
= 128 8
= 127 5
imp 13664 13665
all 13666
spec 40 17 1272
spec 13667 5 13668
spec 13663 1 13669
= 135 1
= 12517 1
spec 14 5 7602
subst 13672 13 8 13673 1272
subst 13671 42 8 13674 12553
mp 36 13670 13675
intro 13676
gen 13677
gen 13678
gen 13679
mp 47 13661 13680
intro 13681
+ 17 193
= 13683 12455
imp 13684 37
imp 38 13685
all 13686
= 7575 1660
imp 13688 104
ind 38
subst 13216 1660 1 7609 1272
subst 276 7575 1 13691 12474
intro 13692
mp 13689 13690 13693
= 12512 9
inj 25 8
law 13696
+ 112 6
= 13698 1
subst 13699 12455 9 13452 1272
= 1 13698
addS 17 1
law 13702
refl 13683
law 13704
subst 13701 13683 12512 13703 13705
subst 12515 13683 9 13700 13706
mp 13695 13697 13707
mp 36 1272 13708
intro 13709
intro 13710
gen 13711
mp 13687 13694 13712
gen 13713
gen 13714
mp 41 13682 13715
intro 13716
+ 112 18
= 13718 1
+ 13331 5
= 13720 1
+ 4920 1
+ 17 112
+ 13723 1
= 13724 5669
spec 4867 17 4868
spec 13725 1 13726
= 13720 13
spec 3387 5 3388
refl 19
law 13730
subst 13728 18 4920 13729 13731
subst 13721 13722 31 13727 13732
= 1 13720
+ 13331 1
= 13735 5668
spec 5693 5 5694
spec 13736 1 13737
subst 13734 19 20 13738 13731
subst 13719 19 31 13733 13739
gen 13740
gen 13741
gen 13742
mp 35 13717 13743
intro 13744
+ 17 13
+ 135 17
= 1 13747
spec 5693 1 5694
spec 4866 5 13749
refl 26
law 13751
subst 13748 26 13746 13750 13752
= 13718 113
refl 20
law 13755
subst 13754 8 13 5180 13756
subst 13719 13746 26 13753 13757
subst 13721 20 26 13758 13738
gen 13759
gen 13760
gen 13761
mp 30 13745 13762
intro 13763
+ 18 193
+ 17 12455
= 13765 13766
imp 21 13767
all 13768
+ 8 0
+ 5 1660
= 13770 13771
ind 21
+ 18 0
= 13774 1
= 18 25
= 1 7575
refl 1660
law 13778
subst 13777 1660 1 7609 13779
refl 8
law 13781
subst 13776 1 1660 13780 13782
add0 8
law 13784
subst 13775 8 13771 13783 13785
mp 13772 13773 13786
+ 13331 6
= 13788 1
s 19
s 13720
= 13791 1
s 20
s 13718
= 13794 1
+ 17 9
+ 112 13405
= 13797 113
= 1 12469
subst 13799 12455 9 13452 12485
refl 13796
law 13801
subst 13798 9 12455 13800 13802
= 1 13797
addS 17 8
law 13805
subst 13804 13796 13793 13806 13802
subst 13795 13796 13766 13803 13807
= 13791 193
refl 13790
law 13810
subst 13809 19 20 1272 13811
subst 13792 13793 13766 13808 13812
addS 18 1
law 13814
subst 13789 13790 13766 13813 13815
intro 13816
gen 13817
mp 13769 13787 13818
gen 13819
gen 13820
mp 24 13764 13821
intro 13822
= 12455 7545
imp 14 13824
all 13825
= 1660 2
ind 14
+ 0 5
= 1 13829
refl 2
law 13831
subst 13830 2 1 13236 13832
subst 13214 1 2 13833 7609
mp 13827 13828 13834
= 13405 1
s 13
= 1 7548
spec 11 1 1272
spec 10 5 13839
subst 13838 7545 13837 13840 7621
= 13405 193
refl 9
law 13843
subst 13842 8 13 1272 13844
subst 13836 13837 7545 13841 13845
subst 12470 9 7545 13846 13452
intro 13847
gen 13848
mp 13826 13835 13849
gen 13850
mp 16 13823 13851
intro 13852
+ 6 193
s 12455
= 13854 13855
imp 10 13856
all 13857
+ 193 0
= 13859 7606
ind 10
+ 6 0
= 13862 1
subst 12408 1 1660 13780 12431
add0 193
law 13865
subst 13863 193 7606 13864 13866
mp 13860 13861 13867
+ 168 6
= 13869 1
s 7
s 7551
= 13872 1
s 9
s 13405
= 13875 193
refl 13874
law 13877
subst 13876 9 12455 13800 13878
= 13872 193
refl 13871
law 13881
subst 13880 7 9 1272 13882
subst 13873 13874 13855 13879 13883
addS 6 1
law 13885
subst 13870 13871 13855 13884 13886
intro 13887
gen 13888
mp 13858 13868 13889
gen 13890
mp 12 13853 13891
intro 13892
+ 0 193
= 13894 193
imp 3 13895
all 13896
+ 0 0
= 13898 0
ind 3
add0 0
law 13901
mp 13899 13900 13902
+ 0 6
= 13904 1
s 2
s 13829
= 13907 193
refl 13906
law 13909
subst 13908 2 1 1272 13910
addS 0 1
law 13912
subst 13905 13906 193 13911 13913
intro 13914
gen 13915
mp 13897 13903 13916
mp 4 13893 13917"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ 0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ 0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = n0))))) → (n2 = n3)))))))) :=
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
