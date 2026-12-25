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
s 4
= 10 3
v n1
* 10 12
+ 13 0
= 1 14
imp 11 15
+ 4 1
= 17 10
imp 18 6
all 19
imp 20 6
s 12
+ 22 1
= 23 10
imp 24 6
all 25
imp 26 6
* 10 1
+ 28 12
* 10 0
v n3
+ 30 31
= 29 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 27 37
imp 38 6
imp 21 39
imp 40 6
imp 16 41
imp 42 6
= 1 3
imp 43 44
all 45
+ 31 1
= 47 4
imp 48 6
all 49
imp 50 6
imp 51 5
= 17 31
imp 53 6
all 54
imp 55 6
imp 56 44
imp 57 6
imp 52 58
imp 59 6
= 1 4
imp 60 61
all 62
imp 46 63
imp 63 46
imp 65 6
imp 64 66
imp 67 6
imp 9 68
all 69
all 70"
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
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
+ 117 1
= 141 18
imp 142 76
all 143
imp 144 76
imp 145 99
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 76
all 153
imp 154 76
imp 90 155
all 156
all 157
= 7 5
imp 159 76
all 160
imp 161 76
imp 162 76
all 163
= 151 5
imp 165 76
all 166
imp 167 76
imp 86 76
imp 168 169
all 170
all 171
= 1 0
imp 173 76
s 1
= 5 175
imp 176 76
all 177
imp 178 76
imp 174 179
all 180
imp 90 76
= 8 17
imp 183 76
all 184
imp 185 76
imp 182 186
all 187
all 188
imp 169 168
imp 90 190
all 191
all 192
imp 186 86
imp 90 194
all 195
all 196
s 0
+ 198 1
= 199 5
imp 200 76
all 201
imp 202 76
imp 203 179
all 204
= 199 6
imp 206 76
all 207
imp 208 76
all 209
s 94
= 7 211
imp 212 76
all 213
imp 214 76
* 211 1
+ 216 5
= 217 17
imp 218 76
all 219
imp 220 76
imp 221 76
imp 215 222
imp 223 76
imp 224 76
all 225
imp 226 76
all 227
all 228
= 7 94
imp 230 76
all 231
imp 232 76
+ 62 1
= 234 94
imp 235 76
imp 233 236
imp 237 76
imp 238 76
all 239
imp 240 76
imp 241 76
all 242
imp 243 76
imp 203 244
all 245
all 246
= 17 0
= 1 94
imp 248 249
= 199 94
imp 251 76
all 252
imp 253 76
* 94 1
+ 255 5
= 256 109
imp 257 76
all 258
imp 259 76
imp 260 76
imp 233 261
imp 262 76
imp 254 263
imp 264 76
imp 250 265
imp 266 76
imp 238 267
all 268
all 269
all 270
all 271
= 5 0
= 1 17
imp 273 274
= 199 17
imp 276 76
all 277
imp 278 76
= 7 17
imp 280 76
all 281
imp 282 76
+ 63 5
= 284 94
imp 285 76
all 286
imp 287 76
imp 288 76
imp 283 289
imp 290 76
imp 279 291
imp 292 76
imp 275 293
imp 294 76
imp 295 76
all 296
imp 297 76
all 298
all 299
imp 182 283
all 301
all 302
s 109
+ 304 1
v n5
s 306
= 305 307
imp 308 76
all 309
imp 310 76
* 304 5
+ 312 94
= 313 306
* 304 1
+ 315 17
= 316 306
imp 317 186
imp 314 318
imp 311 319
all 320
all 321
all 322
all 323
all 324
all 325
+ 211 1
= 327 306
imp 328 76
all 329
imp 330 76
* 109 94
+ 332 17
= 333 306
imp 334 76
imp 331 335
imp 336 76
= 7 306
imp 338 76
all 339
imp 340 76
* 109 5
+ 342 1
= 343 306
imp 344 76
imp 341 345
imp 346 76
= 94 5
= 17 1
imp 349 76
imp 348 350
imp 351 76
imp 347 352
imp 337 353
all 354
all 355
all 356
all 357
all 358
all 359
= 5 94
imp 248 361
= 151 94
imp 363 76
all 364
imp 365 76
+ 255 17
= 367 109
imp 368 76
all 369
imp 370 76
imp 371 76
imp 366 372
imp 373 76
imp 254 374
imp 375 76
imp 362 376
imp 377 76
imp 267 86
imp 378 379
all 380
all 381
all 382
all 383
= 2 17
imp 385 76
all 386
imp 387 76
imp 388 81
= 25 0
imp 390 76
all 391
imp 392 76
imp 393 173
imp 394 76
imp 389 395
imp 396 76
= 1 5
imp 397 398
all 399
all 400
= 25 94
imp 402 76
all 403
imp 404 76
imp 405 183
imp 99 173
imp 407 76
imp 406 408
imp 409 76
imp 410 76
all 411
imp 412 76
all 413
all 414
= 8 0
imp 416 76
all 417
imp 418 76
imp 419 173
all 420
imp 410 406
all 422
all 423
all 424
= 95 198
imp 426 76
all 427
imp 428 76
= 25 198
imp 429 430
imp 254 173
imp 432 76
imp 431 433
imp 434 76
= 1 198
imp 435 436
all 437
s 198
= 439 0
* 439 5
+ 441 17
= 1 442
imp 440 443
= 199 439
imp 445 76
all 446
imp 447 76
= 7 439
imp 449 76
all 450
imp 451 76
* 439 1
+ 453 5
* 439 17
+ 455 94
= 454 456
imp 457 76
all 458
imp 459 76
imp 460 76
imp 452 461
imp 462 76
imp 448 463
imp 464 76
imp 444 465
imp 466 76
imp 467 173
all 468
imp 438 469
imp 469 438
hyp
refl 198
law 473
= 2 198
imp 475 76
all 476
imp 477 76
imp 478 475
= 199 0
imp 480 76
all 481
imp 482 76
imp 483 173
imp 484 76
imp 479 485
imp 486 76
imp 487 436
spec 400 198 472
spec 488 1 489
= 8 198
imp 491 76
all 492
imp 493 76
= 13 198
imp 494 495
imp 203 273
imp 497 76
imp 496 498
imp 499 76
subst 500 17 0 472 472
mp 487 490 501
subst 86 198 198 474 502
intro 503
gen 504
intro 505
imp 467 76
all 507
= 1 456
imp 273 509
* 439 94
+ 511 109
= 284 512
imp 513 76
all 514
imp 515 76
imp 516 76
imp 283 517
imp 518 76
imp 279 519
imp 520 76
imp 510 521
imp 522 76
imp 523 76
all 524
imp 525 76
spec 299 454 472
spec 526 439 527
= 94 1
imp 440 509
= 454 512
imp 531 76
all 532
imp 533 76
imp 534 76
imp 452 535
imp 536 76
imp 448 537
imp 538 76
imp 530 539
imp 540 76
imp 541 173
spec 542 1 472
mp 467 543 472
= 17 442
imp 440 545
= 327 439
imp 547 76
all 548
imp 549 76
+ 453 94
= 551 456
imp 552 76
all 553
imp 554 76
imp 555 76
imp 550 556
imp 557 76
imp 448 558
imp 559 76
imp 546 560
imp 561 76
= 5 456
imp 440 563
= 151 439
imp 565 76
all 566
imp 567 76
+ 453 17
= 569 512
imp 570 76
all 571
imp 572 76
imp 573 76
imp 568 574
imp 575 76
imp 448 576
imp 577 76
imp 564 578
imp 579 76
imp 541 86
imp 580 581
= 5 512
imp 440 583
* 439 109
+ 585 306
= 569 586
imp 587 76
all 588
imp 589 76
imp 590 76
imp 568 591
imp 592 76
imp 448 593
imp 594 76
imp 584 595
imp 596 76
= 1 512
imp 440 598
= 454 586
imp 600 76
all 601
imp 602 76
imp 603 76
imp 452 604
imp 605 76
imp 448 606
imp 607 76
imp 599 608
imp 609 76
imp 610 86
imp 597 611
all 612
= 5 586
imp 248 614
* 439 306
v n6
+ 616 617
= 367 618
imp 619 76
all 620
imp 621 76
imp 622 76
imp 366 623
imp 624 76
imp 254 625
imp 626 76
imp 615 627
imp 628 76
= 1 586
imp 248 630
= 256 618
imp 632 76
all 633
imp 634 76
imp 635 76
imp 233 636
imp 637 76
imp 254 638
imp 639 76
imp 631 640
imp 641 76
imp 642 86
imp 629 643
all 644
all 645
spec 383 442 472
spec 646 439 647
spec 613 1 648
spec 582 17 649
mp 467 650 472
= 442 442
imp 652 76
imp 550 653
imp 654 76
+ 455 1
= 656 456
imp 657 76
imp 452 658
imp 659 76
imp 660 541
+ 441 1
= 662 512
imp 663 76
imp 452 664
imp 665 76
imp 666 610
all 667
= 234 586
imp 669 76
imp 233 670
imp 671 76
imp 672 642
all 673
all 674
spec 271 442 472
spec 675 439 676
spec 668 5 677
spec 661 17 678
= 110 5
imp 680 76
all 681
imp 682 76
= 305 6
imp 684 76
all 685
imp 686 76
imp 683 687
spec 157 17 472
spec 688 198 689
mp 429 690 472
mp 550 472 691
refl 442
law 693
mp 652 692 694
intro 695
mp 655 679 696
mp 562 651 697
refl 1
law 699
subst 398 1 17 698 700
subst 529 1 0 544 701
mp 248 472 702
intro 703
gen 704
mp 508 528 705
intro 706
dne 707
mp 273 506 708
intro 709
mp 471 472 710
subst 86 17 0 472 698
intro 712
gen 713
intro 714
imp 435 76
all 716
imp 430 76
all 718
imp 719 76
imp 720 491
imp 279 173
imp 722 76
imp 721 723
imp 724 76
imp 725 76
all 726
imp 727 76
spec 414 198 472
spec 728 5 729
= 95 0
imp 731 76
all 732
imp 733 76
spec 420 17 472
+ 94 198
+ 736 1
+ 0 198
= 737 738
imp 739 76
all 740
imp 741 76
+ 109 5
+ 743 1
+ 0 5
= 744 745
imp 746 76
all 747
imp 748 76
= 110 0
imp 750 76
all 751
imp 752 76
imp 749 753
+ 306 5
+ 755 1
= 756 18
imp 757 76
all 758
imp 759 76
+ 306 1
= 761 17
imp 762 76
all 763
imp 764 76
imp 760 765
all 766
spec 148 17 472
spec 767 0 768
spec 754 198 769
= 141 738
imp 771 76
all 772
imp 773 76
= 737 117
imp 775 76
all 776
imp 777 76
+ 109 198
+ 779 1
= 780 115
imp 781 76
all 782
imp 783 76
= 116 5
imp 785 76
all 786
imp 787 76
= 780 5
imp 789 76
all 790
imp 791 76
imp 788 792
imp 784 793
+ 306 198
+ 795 1
= 796 17
imp 797 76
all 798
imp 799 76
= 796 5
imp 801 76
all 802
imp 803 76
imp 90 804
imp 800 805
all 806
+ 17 198
spec 107 808 472
spec 807 25 809
spec 794 738 810
= 808 25
= 736 1
imp 813 792
spec 92 808 472
spec 814 25 815
= 736 95
subst 398 1 198 472 700
refl 808
law 819
subst 817 198 1 818 820
mp 812 816 821
mp 778 811 822
= 199 738
imp 824 76
all 825
imp 826 76
= 141 198
imp 828 76
all 829
imp 830 76
= 116 198
imp 832 76
all 833
imp 834 76
imp 203 788
imp 835 836
+ 306 94
+ 838 1
= 839 17
imp 840 76
all 841
imp 842 76
= 839 5
imp 844 76
all 845
imp 846 76
imp 90 847
imp 843 848
all 849
spec 107 25 472
spec 850 198 851
spec 837 738 852
= 117 1
imp 854 788
spec 92 25 472
spec 855 198 856
= 110 198
imp 858 76
all 859
imp 860 76
imp 861 426
= 199 109
imp 863 76
all 864
imp 865 76
imp 866 173
imp 867 76
imp 862 868
imp 869 76
imp 870 862
imp 725 721
all 872
spec 424 198 472
spec 873 17 874
spec 871 1 875
mp 435 876 472
mp 429 877 472
mp 430 857 878
mp 831 853 879
= 198 738
= 198 1
imp 882 203
spec 92 198 472
spec 883 738 884
= 1 738
spec 3 198 472
refl 738
law 888
subst 886 738 198 887 889
mp 881 885 890
mp 827 880 891
mp 774 823 892
mp 742 770 893
mp 734 735 894
intro 895
imp 870 436
spec 897 1 472
mp 435 898 472
mp 436 896 899
mp 248 472 900
intro 901
gen 902
mp 717 730 903
intro 904
dne 905
mp 273 715 906
intro 907
mp 470 711 908
intro 909
intro 910
gen 911
gen 912
intro 913
mp 406 472 472
intro 915
intro 916
mp 409 472 917
intro 918
dne 919
mp 405 920 472
intro 921
intro 922
gen 923
gen 924
gen 925
mp 425 914 926
intro 927
spec 196 1 472
spec 195 0 929
mp 419 930 472
spec 84 1 472
mp 84 931 932
intro 933
gen 934
mp 421 928 935
intro 936
imp 103 76
= 8 94
imp 939 76
all 940
imp 941 76
imp 938 942
spec 188 5 472
spec 943 1 944
mp 182 945 472
= 95 109
imp 947 76
all 948
imp 949 76
imp 950 402
imp 114 173
imp 952 76
imp 951 953
imp 954 76
imp 955 76
all 956
imp 957 76
spec 956 1 472
intro 472
mp 406 472 960
mp 99 472 472
intro 962
dne 963
intro 964
mp 407 961 965
intro 966
mp 410 959 967
intro 968
mp 958 472 969
intro 970
gen 971
mp 185 946 972
intro 973
dne 974
mp 413 472 975
intro 976
+ 1 0
= 978 5
imp 186 979
= 0 0
imp 90 981
imp 982 76
imp 980 983
imp 984 76
spec 411 0 472
+ 5 0
= 987 1
spec 195 5 929
mp 186 989 472
mp 90 990 472
add0 1
law 992
subst 988 1 5 991 993
intro 994
mp 980 472 995
refl 0
law 997
intro 998
mp 982 996 999
intro 1000
mp 985 986 1001
intro 1002
mp 413 472 1003
intro 1004
mp 182 977 1005
intro 1006
dne 1007
gen 1008
gen 1009
mp 415 937 1010
intro 1011
mp 389 472 472
intro 1013
intro 1014
mp 396 472 1015
intro 1016
dne 1017
spec 84 5 472
mp 388 1018 1019
= 1 745
spec 3 1 472
refl 2
law 1023
subst 1021 2 1 1022 1024
subst 86 2 5 1020 1025
intro 1026
gen 1027
gen 1028
mp 401 1012 1029
intro 1030
imp 248 76
= 327 109
imp 1033 76
all 1034
imp 1035 76
imp 1036 369
imp 1037 76
= 151 109
imp 1039 76
all 1040
imp 1041 76
* 109 1
+ 1043 17
= 1044 306
imp 1045 76
all 1046
imp 1047 76
imp 1048 76
imp 1042 1049
imp 1050 76
= 94 17
imp 331 1046
imp 1053 76
imp 1052 76
imp 86 1055
= 305 306
imp 1057 76
all 1058
imp 1059 76
+ 342 94
= 1061 306
imp 1062 76
imp 1060 1063
imp 1064 76
+ 307 1
= 1066 617
imp 1067 76
all 1068
imp 1069 76
* 306 17
+ 1071 109
= 1072 617
imp 1073 76
imp 1070 1074
imp 1075 76
= 7 617
imp 1077 76
all 1078
imp 1079 76
* 306 5
+ 1081 1
= 1082 617
imp 1083 76
imp 1080 1084
imp 1085 76
= 109 1
imp 1087 76
imp 37 1088
imp 1089 76
imp 1086 1090
imp 1076 1091
s 617
+ 1093 1
v n7
= 1094 1095
imp 1096 76
all 1097
imp 1098 76
* 617 94
+ 1100 306
= 1101 1095
imp 1102 76
imp 1099 1103
imp 1104 76
= 7 1095
imp 1106 76
all 1107
imp 1108 76
* 617 5
+ 1110 1
= 1111 1095
imp 1112 76
imp 1109 1113
imp 1114 76
= 306 1
imp 1116 76
imp 348 1117
imp 1118 76
imp 1115 1119
imp 1105 1120
all 1121
v n8
= 327 1123
imp 1124 76
all 1125
imp 1126 76
* 1095 109
+ 1128 17
= 1129 1123
imp 1130 76
imp 1127 1131
imp 1132 76
= 7 1123
imp 1134 76
all 1135
imp 1136 76
* 1095 5
+ 1138 1
= 1139 1123
imp 1140 76
imp 1137 1141
imp 1142 76
= 109 5
imp 1144 350
imp 1145 76
imp 1143 1146
imp 1133 1147
all 1148
all 1149
v n9
= 327 1151
imp 1152 76
all 1153
imp 1154 76
* 1123 94
+ 1156 17
= 1157 1151
imp 1158 76
imp 1155 1159
imp 1160 76
= 7 1151
imp 1162 76
all 1163
imp 1164 76
* 1123 5
+ 1166 1
= 1167 1151
imp 1168 76
imp 1165 1169
imp 1170 76
imp 1171 352
imp 1161 1172
all 1173
all 1174
all 1175
v n10
= 333 1177
imp 1178 76
imp 331 1179
imp 1180 76
= 343 1177
imp 1182 76
imp 341 1183
imp 1184 76
imp 1185 352
imp 1181 1186
all 1187
all 1188
all 1189
all 1190
spec 359 306 472
spec 1191 109 1192
spec 1176 5 1193
spec 1150 94 1194
spec 1122 1 1195
spec 1092 17 1196
mp 1065 1197 472
mp 1054 1198 472
mp 1052 472 472
intro 1200
intro 1201
mp 1056 1199 1202
intro 1203
dne 1204
intro 1205
mp 331 472 472
mp 1045 1207 472
intro 1208
mp 1054 1206 1209
mp 1052 472 1210
intro 1211
gen 1212
mp 1047 472 1213
intro 1214
dne 1215
intro 1216
mp 1048 472 472
intro 1218
intro 1219
mp 1050 472 1220
intro 1221
dne 1222
mp 1048 1217 1223
intro 1224
mp 1042 472 472
intro 1226
intro 1227
mp 1050 472 1228
intro 1229
dne 1230
mp 1042 1225 1231
intro 1232
= 94 0
= 5 109
imp 1234 1235
imp 866 1051
imp 1237 76
imp 1236 1238
mp 1237 472 472
intro 1240
intro 1241
mp 1239 472 1242
intro 1243
dne 1244
= 0 94
imp 1246 76
= 2 109
imp 1248 76
all 1249
imp 1250 76
= 0 1
imp 1252 76
imp 1253 203
imp 84 1254
spec 192 0 472
spec 1255 94 1256
spec 84 94 472
mp 1251 1257 1258
subst 173 0 94 472 998
mp 1234 472 1260
intro 1261
mp 1247 1259 1262
mp 866 1245 1263
mp 1051 1233 1264
intro 1265
mp 1036 472 472
mp 368 1267 472
intro 1268
mp 1038 1266 1269
mp 37 472 1270
intro 1271
gen 1272
mp 370 472 1273
intro 1274
dne 1275
intro 1276
mp 371 472 472
intro 1278
intro 1279
mp 373 472 1280
intro 1281
dne 1282
mp 371 1277 1283
intro 1284
mp 366 472 472
intro 1286
intro 1287
mp 373 472 1288
intro 1289
dne 1290
mp 366 1285 1291
intro 1292
mp 375 472 472
intro 1294
intro 1295
mp 377 472 1296
intro 1297
dne 1298
= 0 17
imp 1300 76
= 2 94
imp 1302 76
all 1303
imp 1304 76
spec 1255 17 1256
spec 84 17 472
mp 1305 1306 1307
subst 173 0 17 472 998
mp 248 472 1309
intro 1310
mp 1301 1308 1311
mp 254 1299 1312
mp 374 1293 1313
mp 86 472 1314
intro 1315
mp 250 472 472
intro 1317
intro 1318
mp 266 472 1319
intro 1320
dne 1321
mp 248 1322 472
subst 398 1 94 1323 700
mp 362 472 472
intro 1325
intro 1326
mp 377 472 1327
intro 1328
dne 1329
mp 248 1330 472
subst 349 94 1 1324 1331
mp 86 472 1332
intro 1333
mp 1032 1316 1334
intro 1335
dne 1336
intro 1337
intro 1338
gen 1339
gen 1340
gen 1341
gen 1342
mp 384 1031 1343
intro 1344
= 306 175
imp 1346 76
all 1347
= 199 306
imp 1349 76
all 1350
imp 1351 76
spec 204 109 472
= 199 211
imp 1354 76
all 1355
imp 1356 76
= 199 304
imp 1358 76
all 1359
imp 1360 76
= 305 5
imp 1362 76
all 1363
imp 1364 76
imp 1365 203
imp 1361 1366
imp 90 203
imp 279 1368
all 1369
spec 107 198 472
spec 1370 150 1371
spec 1367 109 1372
imp 84 209
spec 157 0 472
spec 1374 17 1375
mp 1305 1376 1307
mp 1357 1373 1377
intro 1207
intro 1379
mp 336 472 1380
intro 1381
dne 1382
mp 331 1378 1383
mp 1352 1353 1384
= 109 17
imp 348 76
imp 1386 1387
imp 1388 76
* 175 109
+ 1390 94
= 1391 617
imp 1392 76
imp 687 1393
imp 1394 76
* 175 17
+ 1396 5
= 1397 617
imp 1398 76
imp 155 1399
imp 1400 76
= 95 306
imp 1402 76
all 1403
imp 1404 76
= 761 94
imp 1406 76
all 1407
imp 1408 76
+ 617 1
= 1410 5
imp 1411 76
all 1412
imp 1413 76
= 8 617
imp 1415 76
all 1416
imp 1417 76
imp 1418 1116
imp 1414 1419
spec 196 109 472
spec 1420 17 1421
= 327 150
imp 1423 76
all 1424
imp 1425 76
* 6 94
+ 1427 17
= 1428 1095
+ 51 109
= 1430 1095
= 8 109
imp 1432 76
all 1433
imp 1434 76
imp 1431 1435
imp 1429 1436
imp 1426 1437
= 305 211
imp 1439 76
all 1440
imp 1441 76
* 150 5
+ 1443 94
= 1444 1123
* 150 1
+ 1446 306
= 1447 1123
imp 1448 186
imp 1445 1449
imp 1442 1450
all 1451
= 1066 304
imp 1453 76
all 1454
imp 1455 76
* 211 5
+ 1457 109
= 1458 1151
+ 216 17
= 1460 1151
imp 1461 186
imp 1459 1462
imp 1456 1463
all 1464
all 1465
= 313 1177
= 316 1177
imp 1468 186
imp 1467 1469
imp 311 1470
all 1471
all 1472
all 1473
v n11
= 313 1475
= 316 1475
imp 1477 186
imp 1476 1478
imp 311 1479
all 1480
all 1481
all 1482
all 1483
spec 325 617 472
spec 1484 1 1485
spec 1474 5 1486
spec 1466 94 1487
spec 1452 17 1488
spec 1438 109 1489
mp 155 1490 472
mp 1398 1491 472
mp 1392 1492 472
mp 1409 1422 1493
= 1066 150
imp 1495 76
all 1496
imp 1497 76
* 6 306
+ 1499 109
= 1500 1095
+ 51 17
= 1502 1095
imp 1503 1418
imp 1501 1504
imp 1498 1505
= 1094 211
imp 1507 76
all 1508
imp 1509 76
+ 1443 306
= 1511 1123
+ 1446 94
= 1513 1123
imp 1514 186
imp 1512 1515
imp 1510 1516
all 1517
s 1095
+ 1519 1
= 1520 304
imp 1521 76
all 1522
imp 1523 76
+ 1457 617
= 1525 1151
imp 1526 1462
imp 1524 1527
all 1528
all 1529
spec 1474 94 1486
spec 1530 5 1531
spec 1518 109 1532
spec 1506 17 1533
mp 687 1534 472
mp 1392 1535 472
mp 1398 1536 472
mp 1405 1494 1537
mp 1386 472 1538
+ 1390 5
= 1391 1540
+ 1 109
= 1542 42
imp 1543 1386
+ 1 306
= 1545 13
= 306 5
imp 1546 1547
all 1548
spec 46 94 472
spec 1549 5 1550
spec 1544 1390 1551
= 1500 1
= 1095 1
= 1428 1502
= 1 306
refl 109
law 1557
subst 1556 109 17 1538 1558
refl 1397
law 1560
subst 1555 17 109 1559 1561
= 1 1428
subst 1563 1397 617 472 1561
subst 1554 1397 1540 1562 1564
subst 1553 617 1540 1565 472
mp 1541 1552 1566
mp 348 1539 1567
intro 1568
intro 1569
mp 1398 472 472
intro 1571
intro 1572
mp 1400 472 1573
intro 1574
dne 1575
mp 1398 1570 1576
intro 1577
mp 155 472 472
intro 1579
intro 1580
mp 1400 472 1581
intro 1582
dne 1583
mp 155 1578 1584
intro 1585
= 327 5
imp 1587 76
all 1588
imp 1589 76
* 1 94
+ 1591 17
= 1592 1095
imp 1593 76
imp 1590 1594
imp 1595 76
subst 1596 306 175 472 472
mp 1401 1586 1597
intro 1598
mp 1392 472 472
intro 1600
intro 1601
mp 1394 472 1602
intro 1603
dne 1604
mp 1392 1599 1605
intro 1606
mp 687 472 472
intro 1608
intro 1609
mp 1394 472 1610
intro 1611
dne 1612
mp 687 1607 1613
intro 1614
= 1066 5
imp 1616 76
all 1617
imp 1618 76
* 1 306
+ 1620 109
= 1621 1095
imp 1622 76
imp 1619 1623
imp 1624 76
subst 1625 306 175 472 472
mp 1395 1615 1626
mp 1389 472 1627
intro 1628
gen 1629
mp 1348 1385 1630
intro 1631
dne 1632
intro 1633
intro 1634
gen 1635
gen 1636
gen 1637
gen 1638
gen 1639
gen 1640
mp 360 1345 1641
intro 1642
* 307 17
+ 1644 109
s 1645
+ 1646 1
= 1647 1645
imp 1648 76
all 1649
imp 1650 76
spec 163 313 472
* 307 5
+ 1653 94
+ 1654 1
= 1655 1645
imp 1656 76
all 1657
imp 1658 76
= 1647 1654
imp 1660 76
all 1661
imp 1662 76
* 1093 94
+ 1664 306
s 1665
+ 1666 1
* 1093 17
+ 1668 109
= 1667 1669
imp 1670 76
all 1671
imp 1672 76
+ 1669 1
= 1674 5
imp 1675 76
all 1676
imp 1677 76
= 1667 5
imp 1679 76
all 1680
imp 1681 76
imp 1678 1682
imp 1673 1683
* 1519 109
+ 1685 617
s 1686
+ 1687 1
= 1688 17
imp 1689 76
all 1690
imp 1691 76
= 1688 5
imp 1693 76
all 1694
imp 1695 76
imp 90 1696
imp 1692 1697
all 1698
s 313
spec 107 1700 472
spec 1699 316 1701
spec 1684 313 1702
+ 1644 307
+ 1704 1
= 1705 1654
imp 1706 76
all 1707
imp 1708 76
= 1647 1704
imp 1710 76
all 1711
imp 1712 76
+ 1664 1093
= 1667 1714
imp 1715 76
all 1716
imp 1717 76
+ 1714 1
= 1719 5
imp 1720 76
all 1721
imp 1722 76
imp 1723 1682
imp 1718 1724
+ 312 304
spec 1699 1726 1701
spec 1725 316 1727
+ 1644 304
+ 1729 1
= 1730 1704
imp 1731 76
all 1732
imp 1733 76
= 1647 1729
imp 1735 76
all 1736
imp 1737 76
+ 1664 307
= 1667 1739
imp 1740 76
all 1741
imp 1742 76
+ 1739 1
= 1744 5
imp 1745 76
all 1746
imp 1747 76
imp 1748 1682
imp 1743 1749
+ 312 211
spec 1699 1751 1701
spec 1750 1726 1752
= 1700 1751
= 1646 1
imp 1755 1682
spec 92 1700 472
spec 1756 1751 1757
= 1 1729
addS 312 94
law 1760
refl 1751
law 1762
subst 1759 1751 1700 1761 1763
mp 1754 1758 1764
mp 1738 1753 1765
+ 1644 1
= 1767 1644
imp 1768 76
all 1769
imp 1770 76
+ 1664 1
= 1772 1664
imp 1773 76
all 1774
imp 1775 76
+ 1664 5
= 1744 1777
imp 1778 76
all 1779
imp 1780 76
imp 1619 1781
imp 1776 1782
+ 1685 1
= 1784 1685
imp 1785 76
all 1786
imp 1787 76
+ 1685 17
+ 1789 1
+ 1685 5
= 1790 1791
imp 1792 76
all 1793
imp 1794 76
imp 90 1795
imp 1788 1796
all 1797
s 1123
* 1799 306
+ 1800 1
= 1801 94
imp 1802 76
all 1803
imp 1804 76
+ 1800 17
+ 1806 1
= 1807 117
imp 1808 76
all 1809
imp 1810 76
imp 90 1811
imp 1805 1812
all 1813
all 1814
spec 126 312 472
spec 1815 312 1816
spec 1798 211 1817
spec 1783 304 1818
spec 79 312 472
mp 1771 1819 1820
mp 311 1821 472
mp 1734 1766 1822
mp 1713 1728 1823
+ 1653 1
= 1825 1654
imp 1826 76
all 1827
imp 1828 76
= 1705 1653
imp 1830 76
all 1831
imp 1832 76
= 1719 1668
imp 1834 76
all 1835
imp 1836 76
+ 1668 1
= 1838 5
imp 1839 76
all 1840
imp 1841 76
imp 1842 1723
imp 1837 1843
+ 1685 1519
+ 1845 1
= 1846 17
imp 1847 76
all 1848
imp 1849 76
= 1846 5
imp 1851 76
all 1852
imp 1853 76
imp 90 1854
imp 1850 1855
all 1856
spec 107 1726 472
spec 1857 315 1858
spec 1844 316 1859
* 307 150
+ 1861 1
= 1862 1653
imp 1863 76
all 1864
imp 1865 76
= 1705 1861
imp 1867 76
all 1868
imp 1869 76
* 1093 211
= 1719 1871
imp 1872 76
all 1873
imp 1874 76
+ 1871 1
= 1876 5
imp 1877 76
all 1878
imp 1879 76
imp 1880 1723
imp 1875 1881
* 304 6
spec 1857 1883 1858
spec 1882 315 1884
= 1726 1883
= 1704 1
imp 1887 1723
spec 92 1726 472
spec 1888 1883 1889
= 1 1861
mulS 304 5
law 1892
refl 1883
law 1894
subst 1891 1883 1726 1893 1895
mp 1886 1890 1896
mp 1870 1885 1897
= 1066 307
imp 1899 76
all 1900
imp 1901 76
= 1094 1093
imp 1903 76
all 1904
imp 1905 76
* 1093 5
= 1876 1907
imp 1908 76
all 1909
imp 1910 76
imp 1590 1911
imp 1906 1912
= 1520 1519
imp 1914 76
all 1915
imp 1916 76
* 1519 17
+ 1918 1
* 1519 5
= 1919 1920
imp 1921 76
all 1922
imp 1923 76
imp 90 1924
imp 1917 1925
all 1926
+ 1799 1
= 1928 94
imp 1929 76
all 1930
imp 1931 76
* 1799 17
+ 1933 1
= 1934 130
imp 1935 76
all 1936
imp 1937 76
imp 90 1938
imp 1932 1939
all 1940
all 1941
spec 139 304 472
spec 1942 304 1943
spec 1927 6 1944
spec 1913 1 1945
spec 79 304 472
mp 1902 1946 1947
mp 168 1948 472
mp 1866 1898 1949
mp 1833 1860 1950
= 316 316
spec 1827 17 472
refl 316
law 1954
mp 1952 1953 1955
intro 1956
mp 1829 1951 1957
mp 1709 1824 1958
mp 1663 1703 1959
= 316 313
= 1654 1
imp 1962 1678
spec 92 316 472
spec 1963 313 1964
= 1 1645
refl 313
law 1967
subst 1966 313 306 472 1968
subst 1962 306 313 1969 472
mp 1961 1965 1970
mp 1659 1960 1971
mp 1651 1652 1972
intro 1973
imp 186 76
spec 302 1 472
spec 301 5 1976
mp 1975 1977 472
mp 168 1974 1978
intro 1979
dne 1980
intro 1981
intro 1982
intro 1983
gen 1984
gen 1985
gen 1986
gen 1987
gen 1988
gen 1989
mp 326 1643 1990
intro 1991
imp 398 76
spec 192 1 472
spec 191 5 1994
mp 186 1995 946
imp 349 103
spec 92 5 472
spec 1997 1 1998
subst 398 1 5 472 700
mp 86 1999 2000
mp 90 472 2001
intro 2002
mp 1993 1996 2003
intro 2004
gen 2005
gen 2006
mp 303 1992 2007
intro 2008
= 234 109
imp 2010 76
imp 233 2011
imp 2012 76
imp 2013 76
all 2014
imp 2015 76
imp 2016 76
all 2017
imp 2018 76
imp 203 2019
spec 246 5 472
spec 2020 1 2021
spec 1255 1 1256
mp 84 2023 932
subst 173 0 1 472 998
mp 173 472 2025
intro 2026
mp 1253 2024 2027
mp 203 2022 2028
imp 267 76
all 2030
imp 2031 76
= 1 109
imp 1234 2033
= 7 109
imp 2035 76
all 2036
imp 2037 76
+ 1043 5
= 2039 306
imp 2040 76
all 2041
imp 2042 76
imp 2043 76
imp 2038 2044
imp 2045 76
imp 866 2046
imp 2047 76
imp 2034 2048
imp 2049 76
imp 2050 76
all 2051
imp 2052 76
spec 2051 1 472
* 94 17
+ 2055 1
= 2056 109
imp 2057 76
imp 2038 2058
imp 2059 76
imp 2060 2050
= 109 0
imp 2062 1556
* 306 1
+ 2064 5
= 2065 617
imp 2066 76
all 2067
imp 2068 76
imp 2069 76
imp 341 2070
imp 2071 76
imp 1352 2072
imp 2073 76
imp 2063 2074
imp 2075 76
imp 347 2076
all 2077
= 234 617
imp 2079 76
imp 233 2080
imp 2081 76
= 1 617
imp 248 2083
= 256 1095
imp 2085 76
all 2086
imp 2087 76
imp 2088 76
imp 233 2089
imp 2090 76
imp 254 2091
imp 2092 76
imp 2084 2093
imp 2094 76
imp 2082 2095
all 2096
all 2097
spec 271 94 472
spec 2098 17 2099
spec 2078 5 2100
spec 2061 1 2101
mp 238 2102 472
mp 267 2054 2103
intro 2104
mp 2053 472 2105
intro 2106
gen 2107
mp 240 472 2108
intro 2109
dne 2110
mp 2032 472 2111
intro 2112
gen 2113
mp 243 2029 2114
intro 2115
dne 2116
mp 298 472 2117
intro 2118
= 5 5
imp 173 2120
+ 52 17
= 2122 17
imp 2123 76
all 2124
imp 2125 76
imp 2126 76
imp 168 2127
imp 2128 76
imp 203 2129
imp 2130 76
imp 2121 2131
imp 2132 76
spec 296 5 472
refl 5
law 2135
intro 2136
mp 2121 472 2137
imp 203 1253
spec 171 0 472
spec 2139 1 2140
mp 203 2141 472
subst 398 1 0 472 700
mp 1252 2142 2143
intro 2144
dne 2145
intro 2146
mp 2130 2138 2147
intro 2148
mp 2133 2134 2149
intro 2150
mp 298 472 2151
intro 2152
mp 174 2119 2153
intro 2154
dne 2155
gen 2156
gen 2157
mp 300 2009 2158
intro 2159
spec 2139 17 2140
= 199 150
imp 2162 76
all 2163
imp 2164 76
imp 168 203
imp 2165 2166
spec 1370 175 1371
spec 2167 17 2168
spec 1374 1 1375
mp 84 2170 932
mp 209 2169 2171
mp 233 472 472
intro 2173
intro 2174
mp 237 472 2175
intro 2176
dne 2177
mp 233 2172 2178
mp 254 2161 2179
refl 17
law 2181
subst 249 17 0 472 2182
mp 1300 2180 2183
intro 2184
dne 2185
intro 2186
mp 250 472 2187
mp 233 472 2178
spec 258 5 472
mp 235 472 472
intro 2191
intro 2192
mp 237 472 2193
intro 2194
dne 2195
mp 235 2190 2196
intro 2197
mp 260 2189 2198
intro 2199
intro 2200
mp 264 2188 2201
intro 2202
intro 2203
gen 2204
gen 2205
gen 2206
gen 2207
mp 272 2160 2208
intro 2209
spec 204 1 472
mp 203 2211 472
+ 130 1
= 2213 109
imp 2214 76
imp 2038 2215
imp 2216 76
imp 2217 76
all 2218
imp 2219 76
imp 2220 76
all 2221
imp 2222 76
= 234 306
imp 2224 76
imp 233 2225
imp 2226 76
imp 2227 76
all 2228
imp 2229 76
imp 2230 76
all 2231
imp 2232 76
subst 274 5 175 472 2136
= 7 150
imp 2235 76
all 2236
imp 2237 76
+ 1446 5
= 2239 109
imp 2240 76
all 2241
imp 2242 76
imp 2243 76
imp 2238 2244
imp 2245 76
imp 2246 76
all 2247
spec 228 1 472
spec 227 17 2249
= 7 304
imp 2251 76
all 2252
imp 2253 76
+ 1457 1
= 2255 306
imp 2256 76
imp 2254 2257
imp 2258 76
imp 2259 76
all 2260
imp 2261 76
imp 2262 76
all 2263
imp 2264 76
= 7 307
imp 2266 76
all 2267
imp 2268 76
+ 312 1
= 2270 617
imp 2271 76
imp 2269 2272
imp 2273 76
imp 2274 76
all 2275
imp 2276 76
imp 2277 76
all 2278
imp 2279 76
spec 2278 1 472
= 151 211
imp 2282 76
all 2283
imp 2284 76
imp 2285 2241
imp 2286 76
spec 2260 5 472
mp 2285 472 472
mp 2240 2289 472
intro 2290
mp 2287 2288 2291
intro 2292
mp 2262 2281 2293
intro 2294
mp 2280 472 2295
intro 2296
gen 2297
mp 2242 472 2298
intro 2299
dne 2300
intro 2301
mp 2243 472 472
intro 2303
intro 2304
mp 2245 472 2305
intro 2306
dne 2307
mp 2243 2302 2308
intro 2309
mp 2238 472 472
intro 2311
intro 2312
mp 2245 472 2313
intro 2314
dne 2315
mp 2238 2310 2316
intro 2317
mp 2246 2318 472
mp 2265 472 2319
intro 2320
gen 2321
mp 2248 2250 2322
intro 2323
dne 2324
subst 2233 175 5 2234 2325
mp 2223 472 2326
intro 2327
gen 2328
mp 178 2212 2329
intro 2330
dne 2331
intro 2332
gen 2333
gen 2334
mp 247 2210 2335
intro 2336
= 217 150
imp 2338 76
all 2339
imp 2340 76
imp 2341 76
imp 215 2342
imp 2343 76
imp 2344 76
all 2345
imp 2346 76
imp 227 2347
all 2348
= 2239 0
imp 2350 76
all 2351
imp 2352 76
imp 2353 76
imp 2238 2354
imp 2355 76
imp 2356 76
all 2357
imp 2358 76
ind 227
+ 51 0
= 2361 0
imp 2362 76
all 2363
imp 2364 76
imp 2365 76
imp 209 2366
imp 2367 76
spec 2357 0 472
spec 209 1 472
mp 209 472 2370
* 175 0
+ 2372 0
= 2373 0
spec 2363 0 472
* 6 0
+ 2376 0
= 2377 1
mul0 175
law 2379
add0 2372
law 2381
subst 2378 2372 0 2380 2382
mp 2374 2375 2383
intro 2384
mp 2365 2371 2385
intro 2386
mp 2368 2369 2387
intro 2388
mp 2359 2360 2389
+ 315 5
= 2391 211
imp 2392 76
all 2393
imp 2394 76
imp 2395 76
imp 2254 2396
imp 2397 76
imp 2398 76
all 2399
imp 2400 76
mp 221 472 472
intro 2402
intro 2403
mp 223 472 2404
intro 2405
dne 2406
* 307 1
+ 2408 5
= 2409 304
imp 2410 76
all 2411
imp 2412 76
imp 2413 76
imp 2269 2414
imp 2415 76
imp 2416 76
all 2417
imp 2418 76
= 6 211
imp 2420 76
s 150
+ 2422 1
= 2423 304
imp 2424 76
all 2425
imp 2426 76
+ 315 150
= 2428 211
imp 2429 76
all 2430
imp 2431 76
imp 2432 76
imp 2427 2433
imp 2434 76
spec 2417 6 472
= 151 304
imp 2437 76
all 2438
imp 2439 76
= 150 1
imp 2441 76
s 211
+ 2443 1
= 2444 5
imp 2445 76
all 2446
imp 2447 76
imp 2442 2448
imp 1590 2449
spec 192 6 472
spec 2450 211 2451
mp 2440 2452 472
mp 2421 2453 472
mp 2427 472 2454
+ 216 6
= 2456 150
spec 2430 1 472
+ 312 150
= 2459 1
s 217
+ 312 17
s 2462
= 2463 175
refl 2461
law 2465
subst 2464 217 17 472 2466
addS 216 5
law 2468
subst 2460 2461 150 2467 2469
mp 2457 2458 2470
intro 2471
mp 2432 2455 2472
intro 2473
mp 2435 2436 2474
intro 2475
mp 2419 472 2476
intro 2477
+ 315 0
= 2479 211
imp 2480 76
all 2481
imp 2482 76
imp 2483 76
imp 1361 2484
imp 2485 76
spec 2417 0 472
spec 209 94 472
mp 1361 472 2488
* 211 175
+ 2490 0
= 2491 150
spec 2481 175 472
+ 1883 0
= 2494 1
+ 216 211
= 1726 1
+ 57 1
+ 57 150
= 2498 2499
= 1 304
= 1 150
refl 6
law 2503
subst 2502 6 211 472 2504
refl 211
law 2506
subst 2501 211 6 2505 2507
+ 51 6
refl 2509
law 2510
subst 2500 6 211 2508 2511
subst 2497 2456 150 2470 2512
mulS 211 1
law 2514
add0 2490
law 2516
subst 2495 2490 2496 2515 2517
subst 2495 2496 150 2513 2518
mp 2492 2493 2519
intro 2520
mp 2483 2489 2521
intro 2522
mp 2486 2487 2523
intro 2524
mp 2419 472 2525
intro 2526
mp 2421 2478 2527
intro 2528
dne 2529
mp 2419 472 2530
intro 2531
gen 2532
mp 220 2407 2533
intro 2534
dne 2535
intro 2536
mp 215 472 472
intro 2538
intro 2539
mp 223 472 2540
intro 2541
dne 2542
mp 215 2537 2543
mp 2401 472 2544
intro 2545
gen 2546
mp 226 472 2547
intro 2548
dne 2549
intro 2550
gen 2551
mp 2349 2390 2552
gen 2553
mp 229 2337 2554
intro 2555
gen 2171
mp 210 2556 2557
intro 2558
spec 180 1 472
mp 174 2560 2145
intro 2561
gen 2562
mp 205 2559 2563
intro 2564
= 151 17
imp 2566 76
all 2567
imp 2568 76
spec 163 5 472
= 327 17
imp 2571 76
all 2572
imp 2573 76
imp 90 1590
imp 2574 2575
= 305 17
imp 2577 76
all 2578
imp 2579 76
imp 90 1365
imp 2580 2581
all 2582
spec 107 6 472
spec 2583 1 2584
spec 2576 5 2585
imp 350 1590
imp 103 2587
spec 192 5 472
spec 2588 1 2589
mp 90 2590 472
mp 169 2591 472
mp 168 2586 2592
mp 186 2593 472
mp 2569 2570 2594
intro 2595
dne 2596
intro 2597
intro 2598
gen 2599
gen 2600
mp 197 2565 2601
intro 2602
mp 174 2560 472
= 305 94
imp 2605 76
all 2606
imp 2607 76
spec 2606 1 472
+ 304 5
= 2610 1
= 1 115
refl 117
law 2613
subst 2612 117 17 472 2614
subst 249 17 117 2615 2182
= 2610 110
+ 1 94
+ 198 2618
+ 94 175
+ 109 6
= 1 2621
= 2621 1
+ 94 199
+ 198 5
+ 109 2625
= 2626 1
+ 198 95
+ 198 743
= 2629 199
= 110 1542
spec 15 94 472
spec 2631 1 2632
refl 2628
law 2634
subst 2630 95 2618 2633 2635
+ 109 199
+ 198 110
= 2637 2638
+ 306 8
+ 5 761
= 2640 2641
all 2642
spec 34 94 472
spec 2643 198 2644
spec 2639 1 2645
subst 2627 2628 2619 2636 2646
= 2621 110
= 6 1
+ 1 198
spec 15 1 472
spec 14 198 2651
+ 5 198
= 1 2653
= 2653 1
s 978
s 987
= 2657 175
refl 2656
law 2659
subst 2658 978 1 993 2660
addS 1 0
law 2662
subst 2655 2656 175 2661 2663
refl 2650
law 2665
subst 2654 2650 175 2664 2666
subst 2649 2650 199 2652 2667
refl 2620
law 2669
subst 2648 175 199 2668 2670
subst 2623 2624 2619 2647 2671
subst 2622 2620 2619 2672 2670
+ 198 94
+ 2674 1
+ 198 109
+ 2676 5
= 2677 1
+ 2676 1
= 2679 2638
+ 2625 1
+ 198 8
= 2681 2682
all 2683
spec 23 198 472
spec 2684 94 2685
spec 2680 1 2686
subst 2678 2628 2619 2636 2687
= 2610 13
= 304 1
spec 2631 198 2632
= 1 779
= 779 1
+ 94 0
s 2694
+ 109 0
s 2696
= 2697 175
add0 94
law 2699
refl 2695
law 2701
subst 2698 2694 94 2700 2702
addS 94 0
law 2704
subst 2693 2695 211 2703 2705
refl 736
law 2707
subst 2692 736 211 2706 2708
subst 2690 736 2674 2691 2709
refl 327
law 2711
subst 2689 211 2674 2710 2712
subst 2611 2675 2619 2688 2713
subst 2611 2619 2620 2673 2714
subst 2617 175 5 2234 2715
subst 2611 117 17 2616 2716
mp 2571 2609 2717
intro 2718
mp 2608 472 2719
intro 2720
gen 2721
mp 178 2604 2722
intro 2723
dne 2724
mp 2574 472 2725
intro 2726
= 94 95
= 1 2694
+ 17 0
add0 17
law 2731
refl 2730
law 2733
subst 2729 2730 17 2732 2734
subst 2728 0 1 2143 2735
subst 529 25 5 472 2736
mp 37 472 2737
intro 2738
dne 2739
mp 2574 472 2740
intro 2741
mp 174 2727 2742
intro 2743
dne 2744
mp 2574 472 2745
intro 2746
gen 2747
mp 89 472 2748
intro 2749
dne 2750
intro 2751
intro 2752
gen 2753
gen 2754
mp 193 2603 2755
intro 2756
imp 168 76
= 8 150
imp 2759 76
all 2760
imp 2761 76
imp 2758 2762
all 2763
imp 188 2764
all 2765
imp 84 76
imp 2767 419
all 2768
ind 188
mp 84 472 932
intro 2771
dne 2772
intro 2773
gen 2774
mp 2769 2770 2775
= 25 211
imp 2777 76
all 2778
imp 2779 76
= 8 304
imp 2781 76
all 2782
imp 2783 76
spec 157 1 472
spec 156 17 2785
imp 683 76
imp 2787 1435
spec 2788 1 472
spec 688 1 689
mp 103 2790 472
subst 1365 175 5 2234 2791
mp 2574 472 2792
intro 2793
mp 938 2789 2794
mp 942 2786 2795
subst 2784 175 5 2234 2796
mp 2780 472 2797
intro 2798
gen 2799
mp 178 2604 2800
intro 2801
dne 2802
mp 2762 472 2803
intro 2804
= 8 211
imp 2806 76
all 2807
imp 2808 76
spec 84 6 472
subst 2809 0 1 2143 2810
mp 2762 472 2811
intro 2812
mp 174 2805 2813
intro 2814
dne 2815
intro 2816
gen 2817
intro 2818
gen 2819
mp 2766 2776 2820
mp 189 2757 2821
intro 2822
= 175 0
imp 2824 76
= 6 175
imp 2826 76
all 2827
imp 2828 76
imp 2825 2829
imp 180 2830
all 2831
imp 981 76
= 0 175
imp 2834 76
all 2835
imp 2836 76
imp 2833 2837
ind 180
mp 981 472 998
intro 2840
dne 2841
intro 2842
mp 2838 2839 2843
= 175 175
spec 2827 1 472
refl 175
law 2847
mp 2845 2846 2848
intro 2849
intro 2850
intro 2851
gen 2852
mp 2832 2844 2853
mp 181 2823 2854
intro 2855
mp 168 2586 472
spec 92 1 472
spec 91 5 2858
subst 274 5 1 472 2136
mp 398 2859 2860
mp 186 2857 2861
mp 2569 2570 2862
intro 2863
intro 2864
gen 2865
gen 2866
mp 172 2856 2867
intro 2868
nz 1
law 2870
+ 5 175
= 2872 987
+ 1 6
= 2874 978
= 6 0
imp 2875 2876
+ 1 150
= 2878 13
= 150 5
imp 2879 2880
all 2881
spec 46 175 472
spec 2882 0 2883
spec 2877 5 2884
+ 17 6
= 2886 1
+ 150 5
= 2888 1
= 1 2730
add0 5
law 2891
refl 987
law 2893
subst 2890 987 5 2892 2894
subst 2889 5 987 2895 472
+ 198 13
= 1 2888
+ 198 17
+ 2899 5
= 2900 1
+ 198 18
= 2902 199
= 25 42
spec 15 5 472
spec 2904 1 2905
refl 2682
law 2907
subst 2903 8 13 2906 2908
+ 2899 1
+ 198 25
= 2910 2911
spec 2684 5 2685
spec 2912 1 2913
subst 2901 2682 2897 2909 2914
= 2888 13
spec 2904 198 2905
= 1 808
= 808 1
s 2730
= 2920 175
refl 2657
law 2922
subst 2921 987 5 2892 2923
addS 5 0
law 2925
subst 2919 2657 6 2924 2926
refl 2653
law 2928
subst 2918 2653 6 2927 2929
subst 2441 2653 2625 2917 2930
refl 7
law 2932
subst 2916 6 2625 2931 2933
subst 2889 2681 2897 2915 2934
subst 2898 7 2897 2935 2933
+ 5 199
+ 17 2625
= 2938 1
+ 17 199
= 2940 2911
+ 94 8
+ 5 95
= 2942 2943
all 2944
spec 34 5 472
spec 2945 198 2946
spec 2941 1 2947
subst 2939 2682 2897 2909 2948
= 2886 25
refl 2872
law 2951
subst 2950 175 199 2668 2952
subst 2887 2937 2897 2949 2953
subst 2887 2897 7 2936 2954
subst 2887 7 987 2896 2955
mp 2873 2885 2956
mp 2824 2871 2957
mp 76 472 2958
intro 2959
gen 2960
mp 161 472 2961
intro 2962
dne 2963
intro 2964
gen 2965
mp 164 2869 2966
intro 2967
spec 1424 1 472
+ 211 5
= 2970 175
= 1 117
refl 25
law 2973
subst 2972 25 5 472 2974
subst 274 5 25 2975 2136
= 2970 1
+ 198 42
s 25
s 117
= 1 2980
= 2980 1
+ 42 198
+ 5 94
+ 2984 198
= 2985 1
+ 1 2899
= 2937 2682
spec 34 1 472
spec 33 198 2989
spec 2988 17 2990
+ 1 808
+ 5 736
= 2993 8
= 95 2618
spec 15 17 472
spec 2995 198 2996
refl 2992
law 2998
subst 2994 808 2899 2997 2999
+ 2984 1
= 3001 2943
spec 23 1 472
spec 22 17 3003
spec 3002 198 3004
subst 2986 2992 2987 3000 3005
subst 2986 2987 2978 2991 3006
s 42
= 1 2985
+ 42 0
s 3010
+ 2984 0
s 3012
= 3013 175
add0 42
law 3015
refl 3011
law 3017
subst 3014 3010 42 3016 3018
addS 42 0
law 3020
subst 2986 3011 3008 3019 3021
refl 2983
law 3023
subst 3009 2983 3008 3022 3024
= 2980 175
spec 2995 1 2996
refl 2979
law 3028
subst 3026 25 42 3027 3029
subst 2982 3008 2983 3025 3030
subst 2982 2983 2978 3007 3031
subst 2981 2979 2978 3032 3029
+ 2674 5
= 3034 1
+ 198 117
= 3036 199
refl 2911
law 3038
subst 3037 25 42 3027 3039
= 2675 2628
spec 2684 17 2685
spec 3041 1 3042
subst 3035 2911 2978 3040 3043
= 2970 13
= 211 1
= 1 736
= 2695 175
refl 2920
law 3049
subst 3048 2730 17 2732 3050
addS 17 0
law 3052
subst 813 2920 150 3051 3053
subst 3047 808 150 3054 820
subst 3046 808 2899 2997 3055
refl 151
law 3057
subst 3045 150 2899 3056 3058
subst 2977 2910 2978 3044 3059
subst 2977 2978 2979 3033 3060
subst 2971 25 5 2976 3061
mp 152 2969 3062
intro 3063
mp 1426 472 3064
intro 3065
gen 3066
mp 89 472 3067
intro 3068
dne 3069
intro 3070
gen 3071
gen 3072
mp 158 2968 3073
intro 3074
spec 112 1 472
+ 95 5
= 3077 18
= 744 95
= 743 94
imp 3079 3080
+ 306 17
+ 3082 1
= 3083 8
= 3082 5
imp 3084 3085
all 3086
spec 40 95 472
spec 3087 17 3088
spec 3081 5 3089
+ 743 17
= 3091 1
+ 1 2984
+ 115 5
= 1 3094
= 3094 1
+ 17 109
+ 3097 5
= 3098 1
+ 5 2618
spec 2945 1 2946
spec 32 94 3101
+ 17 743
= 3103 25
refl 2943
law 3105
subst 3104 95 2618 2633 3106
+ 3097 1
+ 17 110
= 3108 3109
= 141 2942
all 3111
spec 23 5 472
spec 3112 94 3113
spec 3110 1 3114
subst 3099 2943 3100 3107 3115
subst 3099 3100 3093 3102 3116
= 3094 13
spec 2631 5 2632
refl 141
law 3120
subst 3118 117 2984 3119 3121
subst 3096 3001 3093 3117 3122
subst 3095 141 3093 3123 3121
+ 2618 5
+ 5 109
+ 3126 17
= 3127 1
+ 1 117
+ 5 115
= 3130 8
refl 3129
law 3132
subst 3131 117 2984 3119 3133
+ 3126 1
+ 5 110
= 3135 3136
spec 22 94 3003
spec 3137 5 3138
subst 3128 3129 3093 3134 3139
= 3091 42
refl 3077
law 3142
subst 3141 95 2618 2633 3143
subst 3092 3125 3093 3140 3144
subst 3092 3093 141 3124 3145
subst 3092 141 18 472 3146
mp 3078 3090 3147
mp 96 3076 3148
intro 3149
mp 114 472 3150
intro 3151
gen 3152
mp 144 472 3153
intro 3154
dne 3155
intro 3156
gen 3157
gen 3158
gen 3159
mp 149 3075 3160
intro 3161
* 306 94
+ 3163 1
= 3164 128
imp 3165 76
all 3166
imp 3167 76
* 617 109
+ 3169 1
= 3170 3163
imp 3171 76
all 3172
imp 3173 76
* 5 94
+ 3175 1043
+ 3163 3176
= 3177 128
spec 3172 3176 472
* 17 109
+ 3180 57
+ 3169 3181
= 3182 1591
+ 617 17
= 1 3184
refl 755
law 3186
subst 3185 755 109 472 3187
subst 1556 109 755 3188 1558
* 3184 5
+ 3180 3190
+ 3169 3191
* 3184 1
= 3192 3193
= 1 743
refl 95
law 3196
subst 3195 95 17 472 3197
subst 249 17 95 3198 2182
= 3192 1
* 94 306
+ 3175 3201
+ 1620 3202
+ 57 3203
* 755 95
* 3184 743
= 1 3206
= 3206 1
+ 5 306
* 3209 2618
+ 17 617
* 3211 3126
= 3212 1
+ 57 3175
+ 1620 3201
+ 3214 3215
* 5 17
+ 3217 3180
* 5 617
* 109 617
+ 3219 3220
+ 3218 3221
= 3222 1
+ 3175 3215
+ 57 3224
+ 3180 3221
+ 3217 3226
+ 3217 1
= 3227 3228
+ 3219 1
+ 3180 3230
+ 3180 1
+ 3219 3232
= 3231 3233
+ 3201 8
+ 3201 1
+ 5 3236
= 3235 3237
all 3238
spec 34 3175 472
spec 3239 1620 3240
spec 3234 3201 3241
refl 3225
law 3243
subst 3229 3224 3203 3242 3244
+ 3218 1
+ 3217 3232
= 3246 3247
* 17 94
+ 3249 5
+ 3250 1
+ 3249 8
= 3251 3252
all 3253
spec 23 57 472
spec 3254 3175 3255
spec 3248 3215 3256
subst 3223 3225 3204 3245 3257
* 5 2618
* 306 2618
+ 3259 3260
* 17 3126
* 617 3126
+ 3262 3263
= 3264 1
+ 3214 3260
+ 3218 3263
= 3267 3246
= 3263 1
+ 2064 3163
+ 1110 3169
= 3271 1
+ 1620 3163
+ 3219 3169
= 3274 3230
* 617 1
* 1 617
= 3276 3277
spec 59 306 472
spec 3278 94 3279
refl 3273
law 3281
subst 3275 3163 3201 3280 3282
+ 1 3169
= 3271 3284
spec 3278 1 3279
refl 3270
law 3287
subst 3285 2064 1620 3286 3288
subst 3272 3273 3215 3283 3289
* 617 8
+ 1110 3276
= 3291 3292
* 1095 8
* 1095 1
+ 1138 3295
= 3294 3296
all 3297
spec 67 306 472
spec 3298 1 3299
spec 3293 94 3300
subst 3269 3270 3215 3290 3301
refl 3266
law 3303
subst 3268 3260 3215 3302 3304
+ 1 3263
= 3264 3306
= 3262 1
+ 52 3175
+ 62 3180
+ 1 3180
= 3310 3311
* 1 17
= 63 3313
spec 59 5 472
spec 3314 1 3315
refl 3309
law 3317
subst 3312 52 57 3316 3318
* 94 8
+ 130 255
= 3320 3321
all 3322
spec 67 5 472
spec 3323 1 3324
spec 65 94 3325
subst 3308 3309 3214 3319 3326
refl 3261
law 3328
subst 3307 3259 3214 3327 3329
subst 3265 3266 3216 3305 3330
* 3211 1
+ 63 3276
= 3332 3333
* 117 1
+ 255 52
= 3335 3336
all 3337
spec 73 5 472
spec 3338 306 3339
spec 3334 2618 3340
subst 3213 3261 3216 3331 3341
subst 3213 3216 3204 3258 3342
* 3209 95
* 3211 743
= 3345 3332
refl 3344
law 3347
subst 3346 95 2618 2633 3348
* 1 743
= 3206 3350
+ 1 617
= 1410 3352
spec 15 306 472
spec 3353 5 3354
refl 3205
law 3356
subst 3351 755 3209 3355 3357
subst 3208 3344 3210 3349 3358
subst 3208 3210 3204 3343 3359
subst 3207 3205 3204 3360 3357
+ 1620 3175
+ 57 3362
+ 3201 3363
+ 3219 3180
+ 3217 3365
+ 3220 3366
= 3367 1
+ 3201 3362
+ 57 3369
+ 3220 3365
+ 3217 3371
= 3372 3228
= 3371 1
+ 3201 3175
+ 1620 3375
+ 3220 3180
+ 3219 3377
= 3378 3230
+ 3220 1
+ 1 3220
= 3380 3381
spec 15 3201 472
spec 3382 3175 3383
refl 3376
law 3385
subst 3379 3375 3202 3384 3386
+ 3220 3230
+ 3219 3380
= 3388 3389
* 306 1095
+ 3391 8
+ 3391 1
+ 5 3393
= 3392 3394
all 3395
spec 34 3201 472
spec 3396 1620 3397
spec 3390 3175 3398
subst 3374 3376 3203 3387 3399
refl 3370
law 3401
subst 3373 3369 3203 3400 3402
+ 3220 3228
+ 3217 3380
= 3404 3405
spec 3396 57 3397
spec 3406 3362 3407
subst 3368 3370 3204 3403 3408
* 755 1
+ 3175 3410
+ 3201 3411
+ 3220 3191
= 3413 3380
= 3191 1
+ 57 1620
+ 3175 3416
+ 3217 3219
+ 3180 3418
= 3419 1
+ 3175 1620
+ 57 3421
+ 3180 3219
+ 3217 3423
= 3424 3228
= 3232 3311
spec 15 3175 472
spec 3426 1620 3427
refl 3422
law 3429
subst 3425 3421 3362 3428 3430
+ 3180 3228
= 3432 3247
spec 3239 57 3240
spec 3433 1620 3434
subst 3420 3422 3363 3431 3435
= 3191 3232
= 3190 1
* 3209 1
* 3211 5
= 3440 1
+ 52 2064
+ 62 1110
= 3443 1
+ 57 2064
+ 3217 1110
= 3446 3228
refl 3445
law 3448
subst 3447 2064 1620 3286 3449
+ 1 1110
= 3443 3451
refl 3442
law 3453
subst 3452 52 57 3316 3454
subst 3444 3445 3416 3450 3455
spec 3334 1 3340
subst 3441 3442 3416 3456 3457
= 3190 57
refl 3410
law 3460
subst 3459 755 3209 3355 3461
subst 3438 3439 3416 3458 3462
refl 3411
law 3464
subst 3437 3410 3416 3463 3465
subst 3415 3417 3363 3436 3466
refl 3412
law 3468
subst 3414 3411 3363 3467 3469
+ 1 3191
= 3192 3471
+ 3163 3411
refl 3473
law 3474
subst 3472 3163 3201 3280 3475
subst 3200 3412 3364 3470 3476
subst 3200 3364 3204 3409 3477
subst 3200 3204 3205 3361 3478
subst 3194 95 17 3199 3479
subst 3183 755 109 3189 3480
mp 3178 3179 3481
intro 3482
mp 3174 472 3483
intro 3484
gen 3485
mp 98 472 3486
intro 3487
dne 3488
mp 3168 472 3489
intro 3490
gen 3491
mp 113 472 3492
intro 3493
dne 3494
intro 3495
intro 3496
gen 3497
gen 3498
gen 3499
gen 3500
mp 140 3162 3501
intro 3502
= 839 115
imp 3504 76
all 3505
imp 3506 76
+ 617 109
+ 3508 1
= 3509 838
imp 3510 76
all 3511
imp 3512 76
+ 838 8
= 3514 115
spec 3511 8 472
+ 3508 18
= 3517 2618
+ 3184 1
= 3517 3519
= 3517 1
+ 94 306
+ 5 3522
+ 1 3523
+ 755 95
+ 3184 743
= 1 3526
= 3526 1
+ 3209 2618
+ 3211 3126
= 3530 1
+ 1 3522
+ 5 3532
spec 32 3522 3101
+ 306 2618
+ 5 3535
+ 617 3126
+ 17 3537
= 3538 25
= 3537 1
+ 1 838
+ 5 3508
= 3542 8
spec 3353 94 3354
refl 3541
law 3545
subst 3543 838 3522 3544 3546
+ 617 8
+ 5 1410
= 3548 3549
+ 1095 8
+ 1095 1
+ 5 3552
= 3551 3553
all 3554
spec 34 306 472
spec 3555 1 3556
spec 3550 94 3557
subst 3540 3541 3532 3547 3558
refl 3536
law 3560
subst 3539 3535 3532 3559 3561
+ 3211 1
+ 17 1410
= 3563 3564
spec 3112 306 3113
spec 3565 2618 3566
subst 3531 3536 3533 3562 3567
subst 3531 3533 3524 3534 3568
+ 3209 95
+ 3211 743
= 3571 3563
refl 3570
law 3573
subst 3572 95 2618 2633 3574
+ 1 743
= 3526 3576
refl 3525
law 3578
subst 3577 755 3209 3355 3579
subst 3528 3570 3529 3575 3580
subst 3528 3529 3524 3569 3581
subst 3527 3525 3524 3582 3579
+ 3522 13
+ 109 617
+ 5 17
+ 3585 3586
= 3587 1
+ 1 3209
+ 94 3589
+ 5 3211
+ 109 3591
= 3592 1
+ 94 3209
+ 1 3594
+ 109 3211
+ 5 3596
= 3597 8
+ 109 25
= 3599 3109
spec 2643 5 2644
spec 3600 306 3601
refl 3595
law 3603
subst 3598 3594 3523 3602 3604
+ 109 8
= 3606 3136
spec 2643 1 2644
spec 3607 3209 3608
subst 3593 3595 3524 3605 3609
+ 306 13
+ 94 3611
+ 617 3586
+ 109 3613
= 3614 110
= 3613 1
+ 1 755
+ 5 3184
= 3618 8
refl 3617
law 3620
subst 3619 755 3209 3355 3621
spec 3550 5 3557
subst 3616 3617 3589 3622 3623
refl 3612
law 3625
subst 3615 3611 3589 3624 3626
+ 3585 1
+ 109 1410
= 3628 3629
= 756 2640
all 3631
spec 23 94 472
spec 3632 306 3633
spec 3630 13 3634
subst 3588 3612 3590 3627 3635
subst 3588 3590 3524 3610 3636
+ 3522 8
+ 3585 18
= 3639 3628
refl 3638
law 3641
subst 3640 8 13 2906 3642
+ 1 18
= 3517 3644
refl 3514
law 3646
subst 3645 838 3522 3544 3647
subst 3521 3638 3584 3643 3648
subst 3521 3584 3524 3637 3649
subst 3521 3524 3525 3583 3650
subst 3520 95 17 3199 3651
subst 3518 755 109 3189 3652
mp 3515 3516 3653
intro 3654
mp 3513 472 3655
intro 3656
gen 3657
mp 98 472 3658
intro 3659
dne 3660
mp 3507 472 3661
intro 3662
gen 3663
mp 113 472 3664
intro 3665
dne 3666
intro 3667
intro 3668
gen 3669
gen 3670
gen 3671
gen 3672
mp 127 3503 3673
intro 3674
= 110 17
imp 3676 76
all 3677
imp 3678 76
= 3606 17
spec 1407 8 472
+ 306 18
= 3682 1
= 3682 13
= 1 3082
refl 743
law 3686
subst 3685 743 94 472 3687
refl 94
law 3689
subst 2033 94 743 3688 3690
+ 1 3126
+ 3082 5
= 1 3693
= 3693 1
+ 17 306
+ 3696 5
= 3697 1
+ 5 1542
spec 32 109 3101
+ 17 755
= 3701 25
= 761 1545
spec 15 109 472
spec 3703 1 3704
refl 3136
law 3706
subst 3702 110 1542 3705 3707
+ 3696 1
+ 17 761
= 3709 3710
spec 3112 109 3113
spec 3711 1 3712
subst 3698 3136 3699 3708 3713
subst 3698 3699 3692 3700 3714
= 3693 13
spec 3703 5 3704
refl 744
law 3718
subst 3716 743 3126 3717 3719
subst 3695 3135 3692 3715 3720
subst 3694 744 3692 3721 3719
+ 109 13
+ 306 3586
= 3724 1
+ 5 3082
= 3726 8
refl 3576
law 3728
subst 3727 743 3126 3717 3729
all 3550
spec 34 109 472
spec 3731 1 3732
spec 2642 5 3733
subst 3725 3576 3692 3730 3734
= 3682 761
refl 3606
law 3737
subst 3736 8 13 2906 3738
subst 3683 3723 3692 3735 3739
subst 3683 3692 744 3722 3740
subst 3684 743 94 3691 3741
subst 3683 95 17 3199 3742
mp 3680 3681 3743
intro 3744
mp 1409 472 3745
intro 3746
gen 3747
mp 98 472 3748
intro 3749
dne 3750
mp 3679 472 3751
intro 3752
gen 3753
mp 98 472 3754
intro 3755
dne 3756
intro 3757
intro 3758
gen 3759
gen 3760
gen 3761
mp 108 3675 3762
intro 3763
spec 88 0 472
= 2730 1
subst 3766 5 1 472 2892
mp 988 3765 3767
intro 3768
intro 3769
gen 3770
gen 3771
mp 93 3764 3772
intro 3773
spec 82 1 472
mp 3 3775 1022
intro 3776
gen 3777
mp 85 3774 3778
intro 3779
= 978 1
spec 77 0 472
mp 3781 3782 993
intro 3783
gen 3784
mp 80 3780 3785
intro 3786
+ 94 17
* 3788 5
= 3789 1
* 1 18
* 5 3788
= 3792 1
+ 3313 57
+ 3175 3217
= 3795 1
+ 63 57
+ 130 3217
= 3798 2213
spec 59 1 472
spec 58 5 3800
refl 3797
law 3802
subst 3799 57 52 3801 3803
+ 1 3217
= 3795 3805
spec 58 17 3800
refl 3794
law 3808
subst 3806 3313 63 3807 3809
subst 3796 3797 70 3804 3810
* 5 95
+ 3175 52
= 3812 3813
spec 67 1 472
spec 66 17 3815
spec 3814 5 3816
subst 3793 3794 70 3811 3817
* 3788 1
* 1 3788
= 3819 3820
spec 59 18 472
spec 3821 1 3822
subst 3790 3791 70 3818 3823
gen 3824
gen 3825
gen 3826
mp 74 3787 3827
intro 3828
* 17 2872
* 17 175
+ 62 3831
= 3830 3832
imp 65 3833
all 3834
* 5 978
* 5 0
+ 52 3837
= 3836 3838
ind 65
* 17 987
= 3841 1
= 62 1
+ 52 0
+ 62 0
= 3845 234
* 17 0
= 1 3847
mul0 5
law 3849
refl 3837
law 3851
subst 3848 3837 0 3850 3852
refl 3844
law 3854
subst 3846 0 3837 3853 3855
= 1 3845
add0 52
law 3858
subst 3857 3844 52 3859 3855
subst 3843 3844 3838 3856 3860
= 3841 63
refl 3836
law 3863
subst 3862 978 1 993 3864
subst 3842 52 3838 3861 3865
mp 3839 3840 3866
* 94 2886
= 3868 1
* 17 9
s 18
* 94 3871
= 3872 1
+ 61 17
* 94 18
+ 3875 94
= 3876 1
+ 64 17
+ 2055 130
+ 3879 94
= 3880 1
+ 63 17
+ 62 3882
+ 130 94
+ 2055 3884
= 3885 2056
* 94 6
= 1 3887
mulS 17 1
law 3889
refl 3831
law 3891
subst 3888 3831 3882 3890 3892
refl 3883
law 3894
subst 3886 3882 3831 3893 3895
+ 3879 1
+ 2055 2213
= 3897 3898
+ 332 5
+ 3900 1
+ 332 8
= 3901 3902
all 3903
spec 23 62 472
spec 3904 63 3905
spec 3899 17 3906
subst 3881 3883 3832 3896 3907
= 3876 2618
refl 3874
law 3910
subst 3909 61 64 472 3911
subst 3877 3878 3832 3908 3912
mulS 17 8
law 3914
subst 3873 3874 3832 3913 3915
= 3868 255
addS 5 1
law 3918
refl 3830
law 3920
subst 3917 2872 9 3919 3921
subst 3869 3870 3832 3916 3922
intro 3923
gen 3924
mp 3835 3867 3925
gen 3926
gen 3927
mp 68 3829 3928
intro 3929
* 5 175
* 175 5
= 3931 3932
imp 58 3933
all 3934
* 1 0
= 3936 48
ind 58
= 3837 1
* 0 5
= 1 3940
spec 49 1 472
refl 48
law 3943
subst 3941 48 0 3942 3944
mul0 1
law 3946
subst 3939 0 48 3945 3947
mp 3937 3938 3948
* 17 6
= 3950 1
+ 52 5
+ 62 17
= 3953 1
+ 57 5
* 6 17
= 1 3956
spec 55 1 472
spec 54 5 3958
refl 3932
law 3960
subst 3957 3932 3955 3959 3961
= 3953 42
refl 3952
law 3964
subst 3963 52 57 472 3965
subst 3954 3955 3932 3962 3966
mulS 5 1
law 3968
subst 3951 3952 3932 3967 3969
intro 3970
gen 3971
mp 3935 3949 3972
gen 3973
mp 60 3930 3974
intro 3975
* 6 175
+ 3931 175
= 3977 3978
imp 54 3979
all 3980
+ 3936 0
= 2372 3982
ind 54
= 2376 1
+ 3837 0
= 1 3986
add0 3936
law 3988
refl 3982
law 3990
subst 3987 3982 3936 3989 3991
= 1 3837
refl 3936
law 3994
subst 3993 3936 0 3947 3995
subst 1252 3936 3982 3992 3996
subst 3985 0 3982 3997 2380
mp 3983 3984 3998
* 150 6
= 4000 1
+ 1443 150
= 4002 1
+ 53 6
+ 62 5
+ 4005 150
= 4006 1
+ 53 5
s 4008
+ 4005 17
s 4010
= 4011 1
+ 3952 1
s 4013
+ 3953 5
s 4015
= 4016 1
+ 3952 175
+ 3953 6
= 4019 2874
= 1 3950
refl 3931
law 4022
subst 4021 3931 3952 3969 4023
refl 4018
law 4025
subst 4020 3952 3931 4024 4026
= 1 4019
addS 3952 1
law 4029
subst 4028 4018 4014 4030 4026
subst 4017 4018 3978 4027 4031
= 4011 175
+ 4005 1
+ 234 5
= 4034 4035
+ 2055 5
+ 4037 1
+ 2056 5
= 4038 4039
all 4040
spec 29 52 472
spec 4041 1 4042
spec 4036 5 4043
refl 4009
law 4045
subst 4033 4008 4013 4044 4046
subst 4012 4014 3978 4032 4047
addS 53 5
law 4049
subst 4007 4009 3978 4048 4050
= 4002 2878
subst 4052 51 53 472 2511
subst 4003 4004 3978 4051 4053
mulS 6 1
law 4055
subst 4001 2509 3978 4054 4056
intro 4057
gen 4058
mp 3981 3999 4059
gen 4060
mp 56 3976 4061
intro 4062
* 0 175
= 4064 0
imp 49 4065
all 4066
* 0 0
= 4068 0
ind 49
mul0 0
law 4071
mp 4069 4070 4072
* 0 6
= 4074 1
+ 48 0
+ 3940 0
= 4077 1
add0 48
law 4079
subst 4078 48 0 472 4080
mulS 0 1
law 4082
subst 4075 4076 0 4081 4083
intro 4084
gen 4085
mp 4067 4073 4086
mp 50 4063 4087
intro 4088
= 95 25
imp 4090 1052
= 110 8
imp 4092 1144
all 4093
spec 40 17 472
spec 4094 5 4095
spec 4091 1 4096
= 2984 1
spec 14 5 2651
subst 4098 13 8 4099 472
subst 854 42 8 4100 3027
mp 36 4097 4101
intro 4102
gen 4103
gen 4104
gen 4105
mp 47 4089 4106
intro 4107
+ 17 175
= 4109 2872
imp 4110 37
imp 38 4111
all 4112
= 987 978
imp 4114 86
ind 38
subst 3766 978 1 993 472
subst 349 987 1 4117 2895
intro 4118
mp 4115 4116 4119
= 2979 9
inj 25 8
law 4122
+ 94 6
= 4124 1
subst 4125 2872 9 3919 472
= 1 4124
addS 17 1
law 4128
refl 4109
law 4130
subst 4127 4109 2979 4129 4131
subst 2982 4109 9 4126 4132
mp 4121 4123 4133
mp 36 472 4134
intro 4135
intro 4136
gen 4137
mp 4113 4120 4138
gen 4139
gen 4140
mp 41 4108 4141
intro 4142
+ 94 18
= 4144 1
+ 3788 5
= 4146 1
+ 3586 1
+ 17 94
+ 4149 1
+ 17 95
= 4150 4151
spec 3112 17 3113
spec 4152 1 4153
= 4146 13
spec 2995 5 2996
refl 19
law 4157
subst 4155 18 3586 4156 4158
subst 4147 4148 31 4154 4159
= 1 4146
+ 3788 1
+ 94 25
= 4162 4163
= 744 3606
all 4165
spec 23 17 472
spec 4166 5 4167
spec 4164 1 4168
subst 4161 19 20 4169 4158
subst 4145 19 31 4160 4170
gen 4171
gen 4172
gen 4173
mp 35 4143 4174
intro 4175
+ 17 13
+ 117 17
= 1 4178
spec 4166 1 4167
spec 3111 5 4180
refl 26
law 4182
subst 4179 26 4177 4181 4183
= 4144 95
refl 20
law 4186
subst 4185 8 13 2906 4187
subst 4145 4177 26 4184 4188
subst 4147 20 26 4189 4169
gen 4190
gen 4191
gen 4192
mp 30 4176 4193
intro 4194
+ 18 175
+ 17 2872
= 4196 4197
imp 21 4198
all 4199
+ 8 0
+ 5 978
= 4201 4202
ind 21
+ 18 0
= 4205 1
= 18 25
= 1 987
refl 978
law 4209
subst 4208 978 1 993 4210
refl 8
law 4212
subst 4207 1 978 4211 4213
add0 8
law 4215
subst 4206 8 4202 4214 4216
mp 4203 4204 4217
+ 3788 6
= 4219 1
s 19
s 4146
= 4222 1
s 20
s 4144
= 4225 1
+ 17 9
+ 94 3871
= 4228 95
= 1 2886
subst 4230 2872 9 3919 2952
refl 4227
law 4232
subst 4229 9 2872 4231 4233
= 1 4228
addS 17 8
law 4236
subst 4235 4227 4224 4237 4233
subst 4226 4227 4197 4234 4238
= 4222 175
refl 4221
law 4241
subst 4240 19 20 472 4242
subst 4223 4224 4197 4239 4243
addS 18 1
law 4245
subst 4220 4221 4197 4244 4246
intro 4247
gen 4248
mp 4200 4218 4249
gen 4250
gen 4251
mp 24 4195 4252
intro 4253
+ 175 5
= 2872 4255
imp 14 4256
all 4257
= 978 2
ind 14
subst 988 1 2 1025 993
mp 4259 4260 4261
= 3871 1
s 13
+ 6 17
= 1 4265
spec 11 1 472
spec 10 5 4267
refl 4255
law 4269
subst 4266 4255 4264 4268 4270
= 3871 175
refl 9
law 4273
subst 4272 8 13 472 4274
subst 4263 4264 4255 4271 4275
subst 2887 9 4255 4276 3919
intro 4277
gen 4278
mp 4258 4262 4279
gen 4280
mp 16 4254 4281
intro 4282
+ 6 175
s 2872
= 4284 4285
imp 10 4286
all 4287
+ 175 0
= 4289 2656
ind 10
+ 6 0
= 4292 1
subst 2826 1 978 4211 2848
add0 175
law 4295
subst 4293 175 2656 4294 4296
mp 4290 4291 4297
+ 150 6
= 4299 1
s 7
s 2888
= 4302 1
s 9
s 3871
= 4305 175
refl 4304
law 4307
subst 4306 9 2872 4231 4308
= 4302 175
refl 4301
law 4311
subst 4310 7 9 472 4312
subst 4303 4304 4285 4309 4313
addS 6 1
law 4315
subst 4300 4301 4285 4314 4316
intro 4317
gen 4318
mp 4288 4298 4319
gen 4320
mp 12 4283 4321
intro 4322
+ 0 175
= 4324 175
imp 3 4325
all 4326
+ 0 0
= 4328 0
ind 3
add0 0
law 4331
mp 4329 4330 4332
+ 0 6
= 4334 1
s 2
s 745
= 4337 175
refl 4336
law 4339
subst 4338 2 1 472 4340
addS 0 1
law 4342
subst 4335 4336 175 4341 4343
intro 4344
gen 4345
mp 4327 4333 4346
mp 4 4323 4347"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → ((n0 + n2) = (Nat.succ 0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → ((n0 + n2) = (Nat.succ 0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (n2 = (Nat.succ 0)))) → (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (n2 = 0))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → ((n0 + n2) = (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (n2 = 0))) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → ((n0 + n2) = (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (n2 = 0))) → (n2 = (Nat.succ 0)))) → (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n1) + n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (n2 = 0)))))))) :=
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
