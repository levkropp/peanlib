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
v n0
= 4 1
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 4
+ 20 13
= 21 1
imp 22 9
all 23
imp 24 9
imp 25 9
imp 19 26
imp 27 9
imp 12 28
imp 29 9
imp 6 30
imp 31 9
imp 32 5
all 33"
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
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
+ 62 1
= 310 94
imp 311 76
imp 291 312
imp 313 76
imp 314 303
all 315
all 316
all 317
all 318
s 189
= 320 0
= 189 189
imp 321 322
= 190 320
imp 324 76
all 325
imp 326 76
+ 320 1
= 328 320
imp 329 76
all 330
imp 331 76
* 320 1
+ 333 189
= 334 189
imp 335 76
all 336
imp 337 76
imp 338 76
imp 332 339
imp 340 76
imp 327 341
imp 342 76
imp 323 343
imp 344 76
= 1 189
imp 321 346
= 7 320
imp 348 76
all 349
imp 350 76
+ 333 5
= 352 189
imp 353 76
all 354
imp 355 76
imp 356 76
imp 351 357
imp 358 76
imp 327 359
imp 360 76
imp 347 361
imp 362 76
= 5 189
imp 321 364
= 142 320
imp 366 76
all 367
imp 368 76
+ 333 17
= 370 189
imp 371 76
all 372
imp 373 76
imp 374 76
imp 369 375
imp 376 76
imp 327 377
imp 378 76
imp 365 379
imp 380 76
imp 363 86
imp 381 382
all 383
imp 262 364
= 274 189
imp 386 76
all 387
imp 388 76
imp 389 76
imp 272 390
imp 391 76
imp 268 392
imp 393 76
imp 385 394
imp 395 76
imp 262 346
= 292 189
imp 398 76
all 399
imp 400 76
imp 401 76
imp 291 402
imp 403 76
imp 268 404
imp 405 76
imp 397 406
imp 407 76
imp 408 86
imp 396 409
all 410
all 411
hyp
spec 308 189 413
spec 412 320 414
spec 384 1 415
spec 383 189 416
mp 363 417 413
* 320 0
+ 419 189
= 420 189
imp 421 76
imp 332 422
imp 423 76
+ 419 1
= 425 189
imp 426 76
imp 351 427
imp 428 76
imp 429 363
* 320 5
+ 431 1
= 432 189
imp 433 76
imp 351 434
imp 435 76
imp 436 363
all 437
= 310 189
imp 439 76
imp 291 440
imp 441 76
imp 442 408
all 443
all 444
spec 318 189 413
spec 445 320 446
spec 438 0 447
spec 430 189 448
= 190 189
imp 450 76
all 451
imp 452 76
= 328 6
imp 454 76
all 455
imp 456 76
imp 194 457
spec 148 189 413
spec 458 189 459
spec 79 189 413
mp 453 460 461
mp 332 413 462
= 420 1
+ 0 189
spec 3 189 413
+ 1 189
= 420 467
= 419 1
+ 189 189
* 470 0
mul0 470
law 472
* 1 0
= 419 474
= 1 470
= 470 1
+ 189 0
s 478
= 479 166
add0 189
law 481
refl 479
law 483
subst 480 478 189 482 484
addS 189 0
law 486
subst 477 479 320 485 487
refl 470
law 489
subst 476 470 320 488 490
refl 419
law 492
subst 475 320 470 491 493
subst 469 471 0 473 494
refl 420
law 496
subst 468 419 0 495 497
subst 464 465 189 466 498
mp 421 463 499
intro 500
mp 424 449 501
mp 345 418 502
intro 503
gen 504
intro 505
= 0 17
= 0 1
imp 508 76
imp 194 509
spec 162 0 413
spec 510 17 511
= 190 6
imp 513 76
all 514
imp 515 76
= 190 141
imp 517 76
all 518
imp 519 76
imp 159 194
imp 520 521
= 190 17
imp 523 76
all 524
imp 525 76
imp 90 194
imp 526 527
all 528
spec 107 189 413
spec 529 166 530
spec 522 17 531
imp 84 516
spec 148 0 413
spec 533 1 534
spec 84 1 413
mp 84 535 536
mp 516 532 537
mp 291 413 413
intro 539
intro 540
mp 313 413 541
intro 542
dne 543
mp 291 538 544
mp 268 512 545
refl 17
law 547
subst 286 17 0 413 548
mp 507 546 549
intro 550
dne 551
intro 552
mp 287 413 553
mp 291 413 544
spec 294 5 413
mp 311 413 413
intro 557
intro 558
mp 313 413 559
intro 560
dne 561
mp 311 556 562
intro 563
mp 296 555 564
intro 565
intro 566
mp 300 554 567
intro 568
intro 569
gen 570
gen 571
gen 572
gen 573
mp 319 506 574
intro 575
imp 262 76
= 228 109
imp 578 76
all 579
imp 580 76
imp 581 276
imp 582 76
= 142 109
imp 584 76
all 585
imp 586 76
* 109 1
+ 588 17
= 589 206
imp 590 76
all 591
imp 592 76
imp 593 76
imp 587 594
imp 595 76
= 94 17
imp 232 591
imp 598 76
imp 597 76
imp 86 600
= 205 206
imp 602 76
all 603
imp 604 76
+ 243 94
= 606 206
imp 607 76
imp 605 608
imp 609 76
+ 207 1
v n6
= 611 612
imp 613 76
all 614
imp 615 76
* 206 17
+ 617 109
= 618 612
imp 619 76
imp 616 620
imp 621 76
= 7 612
imp 623 76
all 624
imp 625 76
* 206 5
+ 627 1
= 628 612
imp 629 76
imp 626 630
imp 631 76
= 109 1
imp 633 76
imp 37 634
imp 635 76
imp 632 636
imp 622 637
s 612
+ 639 1
v n7
= 640 641
imp 642 76
all 643
imp 644 76
* 612 94
+ 646 206
= 647 641
imp 648 76
imp 645 649
imp 650 76
= 7 641
imp 652 76
all 653
imp 654 76
* 612 5
+ 656 1
= 657 641
imp 658 76
imp 655 659
imp 660 76
= 206 1
imp 662 76
imp 249 663
imp 664 76
imp 661 665
imp 651 666
all 667
v n8
= 228 669
imp 670 76
all 671
imp 672 76
* 641 109
+ 674 17
= 675 669
imp 676 76
imp 673 677
imp 678 76
= 7 669
imp 680 76
all 681
imp 682 76
* 641 5
+ 684 1
= 685 669
imp 686 76
imp 683 687
imp 688 76
= 109 5
imp 690 251
imp 691 76
imp 689 692
imp 679 693
all 694
all 695
v n9
= 228 697
imp 698 76
all 699
imp 700 76
* 669 94
+ 702 17
= 703 697
imp 704 76
imp 701 705
imp 706 76
= 7 697
imp 708 76
all 709
imp 710 76
* 669 5
+ 712 1
= 713 697
imp 714 76
imp 711 715
imp 716 76
imp 717 253
imp 707 718
all 719
all 720
all 721
v n10
= 234 723
imp 724 76
imp 232 725
imp 726 76
= 244 723
imp 728 76
imp 242 729
imp 730 76
imp 731 253
imp 727 732
all 733
all 734
all 735
all 736
spec 260 206 413
spec 737 109 738
spec 722 5 739
spec 696 94 740
spec 668 1 741
spec 638 17 742
mp 610 743 413
mp 599 744 413
mp 597 413 413
intro 746
intro 747
mp 601 745 748
intro 749
dne 750
intro 751
mp 232 413 413
mp 590 753 413
intro 754
mp 599 752 755
mp 597 413 756
intro 757
gen 758
mp 592 413 759
intro 760
dne 761
intro 762
mp 593 413 413
intro 764
intro 765
mp 595 413 766
intro 767
dne 768
mp 593 763 769
intro 770
mp 587 413 413
intro 772
intro 773
mp 595 413 774
intro 775
dne 776
mp 587 771 777
intro 778
= 190 109
imp 780 76
all 781
imp 782 76
= 94 0
= 5 109
imp 784 785
imp 783 596
imp 787 76
imp 786 788
mp 787 413 413
intro 790
intro 791
mp 789 413 792
intro 793
dne 794
= 0 94
imp 796 76
= 2 109
imp 798 76
all 799
imp 800 76
imp 509 194
imp 84 802
spec 183 0 413
spec 803 94 804
spec 84 94 413
mp 801 805 806
refl 0
law 808
subst 164 0 94 413 809
mp 784 413 810
intro 811
mp 797 807 812
mp 783 795 813
mp 596 779 814
intro 815
mp 581 413 413
mp 275 817 413
intro 818
mp 583 816 819
mp 37 413 820
intro 821
gen 822
mp 277 413 823
intro 824
dne 825
intro 826
mp 278 413 413
intro 828
intro 829
mp 280 413 830
intro 831
dne 832
mp 278 827 833
intro 834
mp 272 413 413
intro 836
intro 837
mp 280 413 838
intro 839
dne 840
mp 272 835 841
intro 842
mp 282 413 413
intro 844
intro 845
mp 284 413 846
intro 847
dne 848
imp 507 76
= 2 94
imp 851 76
all 852
imp 853 76
spec 803 17 804
spec 84 17 413
mp 854 855 856
subst 164 0 17 413 809
mp 262 413 858
intro 859
mp 850 857 860
mp 268 849 861
mp 281 843 862
mp 86 413 863
intro 864
= 1 5
mp 287 413 413
intro 867
intro 868
mp 302 413 869
intro 870
dne 871
mp 262 872 413
refl 1
law 874
subst 866 1 94 873 875
mp 264 413 413
intro 877
intro 878
mp 284 413 879
intro 880
dne 881
mp 262 882 413
subst 250 94 1 876 883
mp 86 413 884
intro 885
mp 577 865 886
intro 887
dne 888
intro 889
intro 890
gen 891
gen 892
gen 893
gen 894
mp 309 576 895
intro 896
= 206 166
imp 898 76
all 899
= 190 206
imp 901 76
all 902
imp 903 76
spec 195 109 413
= 190 227
imp 906 76
all 907
imp 908 76
= 190 204
imp 910 76
all 911
imp 912 76
= 205 5
imp 914 76
all 915
imp 916 76
imp 917 194
imp 913 918
spec 529 141 530
spec 919 109 920
spec 533 17 534
mp 854 922 856
mp 909 921 923
intro 753
intro 925
mp 237 413 926
intro 927
dne 928
mp 232 924 929
mp 904 905 930
= 109 17
imp 249 76
imp 932 933
imp 934 76
= 205 6
imp 936 76
all 937
imp 938 76
* 166 109
+ 940 94
= 941 612
imp 942 76
imp 939 943
imp 944 76
* 166 17
+ 946 5
= 947 612
imp 948 76
imp 146 949
imp 950 76
= 95 206
imp 952 76
all 953
imp 954 76
+ 206 1
= 956 94
imp 957 76
all 958
imp 959 76
+ 612 1
= 961 5
imp 962 76
all 963
imp 964 76
= 8 612
imp 966 76
all 967
imp 968 76
imp 969 662
imp 965 970
spec 187 109 413
spec 971 17 972
= 228 141
imp 974 76
all 975
imp 976 76
* 6 94
+ 978 17
= 979 641
+ 51 109
= 981 641
= 8 109
imp 983 76
all 984
imp 985 76
imp 982 986
imp 980 987
imp 977 988
= 205 227
imp 990 76
all 991
imp 992 76
* 141 5
+ 994 94
= 995 669
* 141 1
+ 997 206
= 998 669
imp 999 177
imp 996 1000
imp 993 1001
all 1002
= 611 204
imp 1004 76
all 1005
imp 1006 76
* 227 5
+ 1008 109
= 1009 697
* 227 1
+ 1011 17
= 1012 697
imp 1013 177
imp 1010 1014
imp 1007 1015
all 1016
all 1017
= 213 723
= 216 723
imp 1020 177
imp 1019 1021
imp 211 1022
all 1023
all 1024
all 1025
v n11
= 213 1027
= 216 1027
imp 1029 177
imp 1028 1030
imp 211 1031
all 1032
all 1033
all 1034
all 1035
spec 225 612 413
spec 1036 1 1037
spec 1026 5 1038
spec 1018 94 1039
spec 1003 17 1040
spec 989 109 1041
mp 146 1042 413
mp 948 1043 413
mp 942 1044 413
mp 960 973 1045
= 611 141
imp 1047 76
all 1048
imp 1049 76
* 6 206
+ 1051 109
= 1052 641
+ 51 17
= 1054 641
imp 1055 969
imp 1053 1056
imp 1050 1057
= 640 227
imp 1059 76
all 1060
imp 1061 76
+ 994 206
= 1063 669
+ 997 94
= 1065 669
imp 1066 177
imp 1064 1067
imp 1062 1068
all 1069
s 641
+ 1071 1
= 1072 204
imp 1073 76
all 1074
imp 1075 76
+ 1008 612
= 1077 697
imp 1078 1014
imp 1076 1079
all 1080
all 1081
spec 1026 94 1038
spec 1082 5 1083
spec 1070 109 1084
spec 1058 17 1085
mp 939 1086 413
mp 942 1087 413
mp 948 1088 413
mp 955 1046 1089
mp 932 413 1090
+ 940 5
= 941 1092
+ 1 109
= 1094 42
imp 1095 932
+ 1 206
= 1097 13
= 206 5
imp 1098 1099
all 1100
spec 46 94 413
spec 1101 5 1102
spec 1096 940 1103
= 1052 1
= 641 1
= 979 1054
= 1 206
refl 109
law 1109
subst 1108 109 17 1090 1110
refl 947
law 1112
subst 1107 17 109 1111 1113
= 1 979
subst 1115 947 612 413 1113
subst 1106 947 1092 1114 1116
subst 1105 612 1092 1117 413
mp 1093 1104 1118
mp 249 1091 1119
intro 1120
intro 1121
mp 948 413 413
intro 1123
intro 1124
mp 950 413 1125
intro 1126
dne 1127
mp 948 1122 1128
intro 1129
mp 146 413 413
intro 1131
intro 1132
mp 950 413 1133
intro 1134
dne 1135
mp 146 1130 1136
intro 1137
= 228 5
imp 1139 76
all 1140
imp 1141 76
* 1 94
+ 1143 17
= 1144 641
imp 1145 76
imp 1142 1146
imp 1147 76
subst 1148 206 166 413 413
mp 951 1138 1149
intro 1150
mp 942 413 413
intro 1152
intro 1153
mp 944 413 1154
intro 1155
dne 1156
mp 942 1151 1157
intro 1158
mp 939 413 413
intro 1160
intro 1161
mp 944 413 1162
intro 1163
dne 1164
mp 939 1159 1165
intro 1166
= 611 5
imp 1168 76
all 1169
imp 1170 76
* 1 206
+ 1172 109
= 1173 641
imp 1174 76
imp 1171 1175
imp 1176 76
subst 1177 206 166 413 413
mp 945 1167 1178
mp 935 413 1179
intro 1180
gen 1181
mp 900 931 1182
intro 1183
dne 1184
intro 1185
intro 1186
gen 1187
gen 1188
gen 1189
gen 1190
gen 1191
gen 1192
mp 261 897 1193
intro 1194
* 207 17
+ 1196 109
s 1197
+ 1198 1
= 1199 1197
imp 1200 76
all 1201
imp 1202 76
spec 154 213 413
* 207 5
+ 1205 94
+ 1206 1
= 1207 1197
imp 1208 76
all 1209
imp 1210 76
= 1199 1206
imp 1212 76
all 1213
imp 1214 76
* 639 94
+ 1216 206
s 1217
+ 1218 1
* 639 17
+ 1220 109
= 1219 1221
imp 1222 76
all 1223
imp 1224 76
+ 1221 1
= 1226 5
imp 1227 76
all 1228
imp 1229 76
= 1219 5
imp 1231 76
all 1232
imp 1233 76
imp 1230 1234
imp 1225 1235
* 1071 109
+ 1237 612
s 1238
+ 1239 1
= 1240 17
imp 1241 76
all 1242
imp 1243 76
= 1240 5
imp 1245 76
all 1246
imp 1247 76
imp 90 1248
imp 1244 1249
all 1250
s 213
spec 107 1252 413
spec 1251 216 1253
spec 1236 213 1254
+ 1196 207
+ 1256 1
= 1257 1206
imp 1258 76
all 1259
imp 1260 76
= 1199 1256
imp 1262 76
all 1263
imp 1264 76
+ 1216 639
= 1219 1266
imp 1267 76
all 1268
imp 1269 76
+ 1266 1
= 1271 5
imp 1272 76
all 1273
imp 1274 76
imp 1275 1234
imp 1270 1276
+ 212 204
spec 1251 1278 1253
spec 1277 216 1279
+ 1196 204
+ 1281 1
= 1282 1256
imp 1283 76
all 1284
imp 1285 76
= 1199 1281
imp 1287 76
all 1288
imp 1289 76
+ 1216 207
= 1219 1291
imp 1292 76
all 1293
imp 1294 76
+ 1291 1
= 1296 5
imp 1297 76
all 1298
imp 1299 76
imp 1300 1234
imp 1295 1301
+ 212 227
spec 1251 1303 1253
spec 1302 1278 1304
= 1252 1303
= 1198 1
imp 1307 1234
spec 92 1252 413
spec 1308 1303 1309
= 1 1281
addS 212 94
law 1312
refl 1303
law 1314
subst 1311 1303 1252 1313 1315
mp 1306 1310 1316
mp 1290 1305 1317
+ 1196 1
= 1319 1196
imp 1320 76
all 1321
imp 1322 76
+ 1216 1
= 1324 1216
imp 1325 76
all 1326
imp 1327 76
+ 1216 5
= 1296 1329
imp 1330 76
all 1331
imp 1332 76
imp 1171 1333
imp 1328 1334
+ 1237 1
= 1336 1237
imp 1337 76
all 1338
imp 1339 76
+ 1237 17
+ 1341 1
+ 1237 5
= 1342 1343
imp 1344 76
all 1345
imp 1346 76
imp 90 1347
imp 1340 1348
all 1349
s 669
* 1351 206
+ 1352 1
= 1353 94
imp 1354 76
all 1355
imp 1356 76
+ 1352 17
+ 1358 1
= 1359 117
imp 1360 76
all 1361
imp 1362 76
imp 90 1363
imp 1357 1364
all 1365
all 1366
spec 126 212 413
spec 1367 212 1368
spec 1350 227 1369
spec 1335 204 1370
spec 79 212 413
mp 1323 1371 1372
mp 211 1373 413
mp 1286 1318 1374
mp 1265 1280 1375
+ 1205 1
= 1377 1206
imp 1378 76
all 1379
imp 1380 76
= 1257 1205
imp 1382 76
all 1383
imp 1384 76
= 1271 1220
imp 1386 76
all 1387
imp 1388 76
+ 1220 1
= 1390 5
imp 1391 76
all 1392
imp 1393 76
imp 1394 1275
imp 1389 1395
+ 1237 1071
+ 1397 1
= 1398 17
imp 1399 76
all 1400
imp 1401 76
= 1398 5
imp 1403 76
all 1404
imp 1405 76
imp 90 1406
imp 1402 1407
all 1408
spec 107 1278 413
spec 1409 215 1410
spec 1396 216 1411
* 207 141
+ 1413 1
= 1414 1205
imp 1415 76
all 1416
imp 1417 76
= 1257 1413
imp 1419 76
all 1420
imp 1421 76
* 639 227
= 1271 1423
imp 1424 76
all 1425
imp 1426 76
+ 1423 1
= 1428 5
imp 1429 76
all 1430
imp 1431 76
imp 1432 1275
imp 1427 1433
* 204 6
spec 1409 1435 1410
spec 1434 215 1436
= 1278 1435
= 1256 1
imp 1439 1275
spec 92 1278 413
spec 1440 1435 1441
= 1 1413
mulS 204 5
law 1444
refl 1435
law 1446
subst 1443 1435 1278 1445 1447
mp 1438 1442 1448
mp 1422 1437 1449
= 611 207
imp 1451 76
all 1452
imp 1453 76
= 640 639
imp 1455 76
all 1456
imp 1457 76
* 639 5
= 1428 1459
imp 1460 76
all 1461
imp 1462 76
imp 1142 1463
imp 1458 1464
= 1072 1071
imp 1466 76
all 1467
imp 1468 76
* 1071 17
+ 1470 1
* 1071 5
= 1471 1472
imp 1473 76
all 1474
imp 1475 76
imp 90 1476
imp 1469 1477
all 1478
+ 1351 1
= 1480 94
imp 1481 76
all 1482
imp 1483 76
* 1351 17
+ 1485 1
= 1486 130
imp 1487 76
all 1488
imp 1489 76
imp 90 1490
imp 1484 1491
all 1492
all 1493
spec 139 204 413
spec 1494 204 1495
spec 1479 6 1496
spec 1465 1 1497
spec 79 204 413
mp 1454 1498 1499
mp 159 1500 413
mp 1418 1450 1501
mp 1385 1412 1502
= 216 216
spec 1379 17 413
refl 216
law 1506
mp 1504 1505 1507
intro 1508
mp 1381 1503 1509
mp 1261 1376 1510
mp 1215 1255 1511
= 216 213
= 1206 1
imp 1514 1230
spec 92 216 413
spec 1515 213 1516
= 1 1197
refl 213
law 1519
subst 1518 213 206 413 1520
subst 1514 206 213 1521 413
mp 1513 1517 1522
mp 1211 1512 1523
mp 1203 1204 1524
intro 1525
imp 177 76
spec 202 1 413
spec 201 5 1528
mp 1527 1529 413
mp 159 1526 1530
intro 1531
dne 1532
intro 1533
intro 1534
intro 1535
gen 1536
gen 1537
gen 1538
gen 1539
gen 1540
gen 1541
mp 226 1195 1542
intro 1543
imp 866 76
spec 183 1 413
spec 182 5 1546
imp 103 76
= 8 94
imp 1549 76
all 1550
imp 1551 76
imp 1548 1552
spec 179 5 413
spec 1553 1 1554
mp 173 1555 413
mp 177 1547 1556
imp 250 103
spec 92 5 413
spec 1558 1 1559
subst 866 1 5 413 875
mp 86 1560 1561
mp 90 413 1562
intro 1563
mp 1545 1557 1564
intro 1565
gen 1566
gen 1567
mp 203 1544 1568
intro 1569
spec 171 1 413
spec 510 1 511
mp 194 1572 413
subst 866 1 0 413 875
mp 508 1573 1574
intro 1575
mp 165 1571 1576
intro 1577
gen 1578
mp 196 1570 1579
intro 1580
= 142 17
imp 1582 76
all 1583
imp 1584 76
spec 154 5 413
= 228 17
imp 1587 76
all 1588
imp 1589 76
imp 90 1142
imp 1590 1591
= 205 17
imp 1593 76
all 1594
imp 1595 76
imp 90 917
imp 1596 1597
all 1598
spec 107 6 413
spec 1599 1 1600
spec 1592 5 1601
imp 251 1142
imp 103 1603
spec 183 5 413
spec 1604 1 1605
mp 90 1606 413
mp 160 1607 413
mp 159 1602 1608
mp 177 1609 413
mp 1585 1586 1610
intro 1611
dne 1612
intro 1613
intro 1614
gen 1615
gen 1616
mp 188 1581 1617
intro 1618
mp 165 1571 413
= 205 94
imp 1621 76
all 1622
imp 1623 76
spec 1622 1 413
+ 204 5
= 1626 1
= 1 115
refl 117
law 1629
subst 1628 117 17 413 1630
subst 286 17 117 1631 548
= 1626 110
= 1 17
refl 5
law 1635
subst 1634 5 166 413 1636
+ 1 94
+ 189 1638
+ 94 166
+ 109 6
= 1 1641
= 1641 1
+ 94 190
+ 189 5
+ 109 1645
= 1646 1
+ 189 95
+ 109 5
+ 189 1649
= 1650 190
= 110 1094
spec 15 94 413
spec 1652 1 1653
refl 1648
law 1655
subst 1651 95 1638 1654 1656
+ 109 190
+ 189 110
= 1658 1659
+ 206 8
+ 5 956
= 1661 1662
all 1663
spec 34 94 413
spec 1664 189 1665
spec 1660 1 1666
subst 1647 1648 1639 1657 1667
= 1641 110
= 6 1
spec 15 1 413
spec 14 189 1671
+ 5 189
= 1 1673
= 1673 1
+ 1 0
s 1676
+ 5 0
s 1678
= 1679 166
add0 1
law 1681
refl 1677
law 1683
subst 1680 1676 1 1682 1684
addS 1 0
law 1686
subst 1675 1677 166 1685 1687
refl 467
law 1689
subst 1674 467 166 1688 1690
subst 1670 467 190 1672 1691
refl 1640
law 1693
subst 1669 166 190 1692 1694
subst 1643 1644 1639 1668 1695
subst 1642 1640 1639 1696 1694
+ 189 94
+ 1698 1
+ 189 109
+ 1700 5
= 1701 1
+ 1700 1
= 1703 1659
+ 1645 1
+ 189 8
= 1705 1706
all 1707
spec 23 189 413
spec 1708 94 1709
spec 1704 1 1710
subst 1702 1648 1639 1657 1711
= 1626 13
= 204 1
+ 94 189
spec 1652 189 1653
+ 109 189
= 1 1717
= 1717 1
+ 94 0
s 1720
+ 109 0
s 1722
= 1723 166
add0 94
law 1725
refl 1721
law 1727
subst 1724 1720 94 1726 1728
addS 94 0
law 1730
subst 1719 1721 227 1729 1731
refl 1715
law 1733
subst 1718 1715 227 1732 1734
subst 1714 1715 1698 1716 1735
refl 228
law 1737
subst 1713 227 1698 1736 1738
subst 1627 1699 1639 1712 1739
subst 1627 1639 1640 1697 1740
subst 1633 166 5 1637 1741
subst 1627 117 17 1632 1742
mp 1587 1625 1743
intro 1744
mp 1624 413 1745
intro 1746
gen 1747
mp 169 1620 1748
intro 1749
dne 1750
mp 1590 413 1751
intro 1752
= 94 1
= 94 95
= 1 1720
+ 17 0
add0 17
law 1758
refl 1757
law 1760
subst 1756 1757 17 1759 1761
subst 1755 0 1 1574 1762
subst 1754 25 5 413 1763
mp 37 413 1764
intro 1765
dne 1766
mp 1590 413 1767
intro 1768
mp 165 1753 1769
intro 1770
dne 1771
mp 1590 413 1772
intro 1773
gen 1774
mp 89 413 1775
intro 1776
dne 1777
intro 1778
intro 1779
gen 1780
gen 1781
mp 184 1619 1782
intro 1783
imp 159 76
= 8 141
imp 1786 76
all 1787
imp 1788 76
imp 1785 1789
all 1790
imp 179 1791
all 1792
imp 84 76
= 8 0
imp 1795 76
all 1796
imp 1797 76
imp 1794 1798
all 1799
ind 179
mp 84 413 536
intro 1802
dne 1803
intro 1804
gen 1805
mp 1800 1801 1806
= 25 227
imp 1808 76
all 1809
imp 1810 76
= 8 204
imp 1812 76
all 1813
imp 1814 76
spec 148 1 413
spec 147 17 1816
= 110 5
imp 1818 76
all 1819
imp 1820 76
imp 1821 76
imp 1822 986
spec 1823 1 413
imp 1821 939
spec 148 17 413
spec 1825 1 1826
mp 103 1827 413
subst 917 166 5 1637 1828
mp 1590 413 1829
intro 1830
mp 1548 1824 1831
mp 1552 1817 1832
subst 1815 166 5 1637 1833
mp 1811 413 1834
intro 1835
gen 1836
mp 169 1620 1837
intro 1838
dne 1839
mp 1789 413 1840
intro 1841
= 8 227
imp 1843 76
all 1844
imp 1845 76
spec 84 6 413
subst 1846 0 1 1574 1847
mp 1789 413 1848
intro 1849
mp 165 1842 1850
intro 1851
dne 1852
intro 1853
gen 1854
intro 1855
gen 1856
mp 1793 1807 1857
mp 180 1784 1858
intro 1859
= 166 0
imp 1861 76
= 6 166
imp 1863 76
all 1864
imp 1865 76
imp 1862 1866
imp 171 1867
all 1868
= 0 0
imp 1870 76
= 0 166
imp 1872 76
all 1873
imp 1874 76
imp 1871 1875
ind 171
mp 1870 413 809
intro 1878
dne 1879
intro 1880
mp 1876 1877 1881
= 166 166
spec 1864 1 413
refl 166
law 1885
mp 1883 1884 1886
intro 1887
intro 1888
intro 1889
gen 1890
mp 1869 1882 1891
mp 172 1860 1892
intro 1893
mp 159 1602 413
spec 92 1 413
spec 91 5 1896
subst 1634 5 1 413 1636
mp 866 1897 1898
mp 177 1895 1899
mp 1585 1586 1900
intro 1901
intro 1902
gen 1903
gen 1904
mp 163 1894 1905
intro 1906
nz 1
law 1908
+ 5 166
= 1910 1678
+ 1 6
= 1912 1676
= 6 0
imp 1913 1914
+ 1 141
= 1916 13
= 141 5
imp 1917 1918
all 1919
spec 46 166 413
spec 1920 0 1921
spec 1915 5 1922
+ 17 6
= 1924 1
+ 141 5
= 1926 1
= 1 1757
add0 5
law 1929
refl 1678
law 1931
subst 1928 1678 5 1930 1932
subst 1927 5 1678 1933 413
+ 189 13
= 1 1926
+ 189 17
+ 1937 5
= 1938 1
+ 189 18
= 1940 190
= 25 42
spec 15 5 413
spec 1942 1 1943
refl 1706
law 1945
subst 1941 8 13 1944 1946
+ 1937 1
+ 189 25
= 1948 1949
spec 1708 5 1709
spec 1950 1 1951
subst 1939 1706 1935 1947 1952
= 1926 13
= 141 1
spec 1942 189 1943
+ 17 189
= 1 1957
= 1957 1
s 1757
= 1960 166
refl 1679
law 1962
subst 1961 1678 5 1930 1963
addS 5 0
law 1965
subst 1959 1679 6 1964 1966
refl 1673
law 1968
subst 1958 1673 6 1967 1969
subst 1955 1673 1645 1956 1970
refl 7
law 1972
subst 1954 6 1645 1971 1973
subst 1927 1705 1935 1953 1974
subst 1936 7 1935 1975 1973
+ 5 190
+ 17 1645
= 1978 1
+ 17 190
= 1980 1949
+ 94 8
+ 5 95
= 1982 1983
all 1984
spec 34 5 413
spec 1985 189 1986
spec 1981 1 1987
subst 1979 1706 1935 1947 1988
= 1924 25
refl 1910
law 1991
subst 1990 166 190 1692 1992
subst 1925 1977 1935 1989 1993
subst 1925 1935 7 1976 1994
subst 1925 7 1678 1934 1995
mp 1911 1923 1996
mp 1861 1909 1997
mp 76 413 1998
intro 1999
gen 2000
mp 152 413 2001
intro 2002
dne 2003
intro 2004
gen 2005
mp 155 1907 2006
intro 2007
spec 975 1 413
+ 227 5
= 2010 166
= 1 117
refl 25
law 2013
subst 2012 25 5 413 2014
subst 1634 5 25 2015 1636
= 2010 1
+ 189 42
s 25
s 117
= 1 2020
= 2020 1
+ 42 189
+ 5 94
+ 2024 189
= 2025 1
+ 1 1937
= 1977 1706
spec 34 1 413
spec 33 189 2029
spec 2028 17 2030
+ 1 1957
+ 5 1715
= 2033 8
= 95 1638
spec 15 17 413
spec 2035 189 2036
refl 2032
law 2038
subst 2034 1957 1937 2037 2039
+ 2024 1
= 2041 1983
spec 23 1 413
spec 22 17 2043
spec 2042 189 2044
subst 2026 2032 2027 2040 2045
subst 2026 2027 2018 2031 2046
s 42
= 1 2025
+ 42 0
s 2050
+ 2024 0
s 2052
= 2053 166
add0 42
law 2055
refl 2051
law 2057
subst 2054 2050 42 2056 2058
addS 42 0
law 2060
subst 2026 2051 2048 2059 2061
refl 2023
law 2063
subst 2049 2023 2048 2062 2064
= 2020 166
spec 2035 1 2036
refl 2019
law 2068
subst 2066 25 42 2067 2069
subst 2022 2048 2023 2065 2070
subst 2022 2023 2018 2047 2071
subst 2021 2019 2018 2072 2069
+ 1698 5
= 2074 1
+ 189 117
= 2076 190
refl 1949
law 2078
subst 2077 25 42 2067 2079
= 1699 1648
spec 1708 17 1709
spec 2081 1 2082
subst 2075 1949 2018 2080 2083
= 2010 13
= 227 1
= 1 1715
= 1715 1
= 1721 166
refl 1960
law 2090
subst 2089 1757 17 1759 2091
addS 17 0
law 2093
subst 2088 1960 141 2092 2094
refl 1957
law 2096
subst 2087 1957 141 2095 2097
subst 2086 1957 1937 2037 2098
refl 142
law 2100
subst 2085 141 1937 2099 2101
subst 2017 1948 2018 2084 2102
subst 2017 2018 2019 2073 2103
subst 2011 25 5 2016 2104
mp 143 2009 2105
intro 2106
mp 977 413 2107
intro 2108
gen 2109
mp 89 413 2110
intro 2111
dne 2112
intro 2113
gen 2114
gen 2115
mp 149 2008 2116
intro 2117
* 206 94
+ 2119 1
= 2120 128
imp 2121 76
all 2122
imp 2123 76
* 612 109
+ 2125 1
= 2126 2119
imp 2127 76
all 2128
imp 2129 76
* 5 94
+ 2131 588
+ 2119 2132
= 2133 128
spec 2128 2132 413
* 17 109
+ 2136 57
+ 2125 2137
= 2138 1143
+ 206 5
+ 612 17
= 1 2141
refl 2140
law 2143
subst 2142 2140 109 413 2144
subst 1108 109 2140 2145 1110
* 2141 5
+ 2136 2147
+ 2125 2148
* 2141 1
= 2149 2150
= 1 1649
refl 95
law 2153
subst 2152 95 17 413 2154
subst 286 17 95 2155 548
= 2149 1
* 94 206
+ 2131 2158
+ 1172 2159
+ 57 2160
* 2140 95
* 2141 1649
= 1 2163
= 2163 1
+ 5 206
* 2166 1638
+ 17 612
+ 5 109
* 2168 2169
= 2170 1
+ 57 2131
+ 1172 2158
+ 2172 2173
* 5 17
+ 2175 2136
* 5 612
* 109 612
+ 2177 2178
+ 2176 2179
= 2180 1
+ 2131 2173
+ 57 2182
+ 2136 2179
+ 2175 2184
+ 2175 1
= 2185 2186
+ 2177 1
+ 2136 2188
+ 2136 1
+ 2177 2190
= 2189 2191
+ 2158 8
+ 2158 1
+ 5 2194
= 2193 2195
all 2196
spec 34 2131 413
spec 2197 1172 2198
spec 2192 2158 2199
refl 2183
law 2201
subst 2187 2182 2160 2200 2202
+ 2176 1
+ 2175 2190
= 2204 2205
* 17 94
+ 2207 5
+ 2208 1
+ 2207 8
= 2209 2210
all 2211
spec 23 57 413
spec 2212 2131 2213
spec 2206 2173 2214
subst 2181 2183 2161 2203 2215
* 5 1638
* 206 1638
+ 2217 2218
* 17 2169
* 612 2169
+ 2220 2221
= 2222 1
+ 2172 2218
+ 2176 2221
= 2225 2204
= 2221 1
* 206 1
+ 2228 2119
+ 656 2125
= 2230 1
+ 1172 2119
+ 2177 2125
= 2233 2188
* 612 1
* 1 612
= 2235 2236
spec 59 206 413
spec 2237 94 2238
refl 2232
law 2240
subst 2234 2119 2158 2239 2241
+ 1 2125
= 2230 2243
spec 2237 1 2238
refl 2229
law 2246
subst 2244 2228 1172 2245 2247
subst 2231 2232 2173 2242 2248
* 612 8
+ 656 2235
= 2250 2251
* 641 8
* 641 1
+ 684 2254
= 2253 2255
all 2256
spec 67 206 413
spec 2257 1 2258
spec 2252 94 2259
subst 2227 2229 2173 2249 2260
refl 2224
law 2262
subst 2226 2218 2173 2261 2263
+ 1 2221
= 2222 2265
= 2220 1
+ 52 2131
+ 62 2136
+ 1 2136
= 2269 2270
* 1 17
= 63 2272
spec 59 5 413
spec 2273 1 2274
refl 2268
law 2276
subst 2271 52 57 2275 2277
* 94 8
+ 130 273
= 2279 2280
all 2281
spec 67 5 413
spec 2282 1 2283
spec 65 94 2284
subst 2267 2268 2172 2278 2285
refl 2219
law 2287
subst 2266 2217 2172 2286 2288
subst 2223 2224 2174 2264 2289
* 2168 1
+ 63 2235
= 2291 2292
* 117 1
+ 273 52
= 2294 2295
all 2296
spec 73 5 413
spec 2297 206 2298
spec 2293 1638 2299
subst 2171 2219 2174 2290 2300
subst 2171 2174 2161 2216 2301
* 2166 95
* 2168 1649
= 2304 2291
refl 2303
law 2306
subst 2305 95 1638 1654 2307
* 1 1649
= 2163 2309
+ 1 612
= 961 2311
spec 15 206 413
spec 2312 5 2313
refl 2162
law 2315
subst 2310 2140 2166 2314 2316
subst 2165 2303 2167 2308 2317
subst 2165 2167 2161 2302 2318
subst 2164 2162 2161 2319 2316
+ 1172 2131
+ 57 2321
+ 2158 2322
+ 2177 2136
+ 2175 2324
+ 2178 2325
= 2326 1
+ 2158 2321
+ 57 2328
+ 2178 2324
+ 2175 2330
= 2331 2186
= 2330 1
+ 2158 2131
+ 1172 2334
+ 2178 2136
+ 2177 2336
= 2337 2188
+ 2178 1
+ 1 2178
= 2339 2340
spec 15 2158 413
spec 2341 2131 2342
refl 2335
law 2344
subst 2338 2334 2159 2343 2345
+ 2178 2188
+ 2177 2339
= 2347 2348
* 206 641
+ 2350 8
+ 2350 1
+ 5 2352
= 2351 2353
all 2354
spec 34 2158 413
spec 2355 1172 2356
spec 2349 2131 2357
subst 2333 2335 2160 2346 2358
refl 2329
law 2360
subst 2332 2328 2160 2359 2361
+ 2178 2186
+ 2175 2339
= 2363 2364
spec 2355 57 2356
spec 2365 2321 2366
subst 2327 2329 2161 2362 2367
* 2140 1
+ 2131 2369
+ 2158 2370
+ 2178 2148
= 2372 2339
= 2148 1
+ 57 1172
+ 2131 2375
+ 2175 2177
+ 2136 2377
= 2378 1
+ 2131 1172
+ 57 2380
+ 2136 2177
+ 2175 2382
= 2383 2186
= 2190 2270
spec 15 2131 413
spec 2385 1172 2386
refl 2381
law 2388
subst 2384 2380 2321 2387 2389
+ 2136 2186
= 2391 2205
spec 2197 57 2198
spec 2392 1172 2393
subst 2379 2381 2322 2390 2394
= 2148 2190
= 2147 1
* 2166 1
* 2168 5
= 2399 1
+ 52 2228
+ 62 656
= 2402 1
+ 57 2228
+ 2175 656
= 2405 2186
refl 2404
law 2407
subst 2406 2228 1172 2245 2408
+ 1 656
= 2402 2410
refl 2401
law 2412
subst 2411 52 57 2275 2413
subst 2403 2404 2375 2409 2414
spec 2293 1 2299
subst 2400 2401 2375 2415 2416
= 2147 57
refl 2369
law 2419
subst 2418 2140 2166 2314 2420
subst 2397 2398 2375 2417 2421
refl 2370
law 2423
subst 2396 2369 2375 2422 2424
subst 2374 2376 2322 2395 2425
refl 2371
law 2427
subst 2373 2370 2322 2426 2428
+ 1 2148
= 2149 2430
+ 2119 2370
refl 2432
law 2433
subst 2431 2119 2158 2239 2434
subst 2157 2371 2323 2429 2435
subst 2157 2323 2161 2368 2436
subst 2157 2161 2162 2320 2437
subst 2151 95 17 2156 2438
subst 2139 2140 109 2146 2439
mp 2134 2135 2440
intro 2441
mp 2130 413 2442
intro 2443
gen 2444
mp 98 413 2445
intro 2446
dne 2447
mp 2124 413 2448
intro 2449
gen 2450
mp 113 413 2451
intro 2452
dne 2453
intro 2454
intro 2455
gen 2456
gen 2457
gen 2458
gen 2459
mp 140 2118 2460
intro 2461
+ 206 94
+ 2463 1
= 2464 115
imp 2465 76
all 2466
imp 2467 76
+ 612 109
+ 2469 1
= 2470 2463
imp 2471 76
all 2472
imp 2473 76
+ 2463 8
= 2475 115
spec 2472 8 413
+ 2469 18
= 2478 1638
+ 2141 1
= 2478 2480
= 2478 1
+ 94 206
+ 5 2483
+ 1 2484
+ 2140 95
+ 2141 1649
= 1 2487
= 2487 1
+ 2166 1638
+ 2168 2169
= 2491 1
+ 1 2483
+ 5 2493
spec 1985 1 1986
spec 32 2483 2495
+ 206 1638
+ 5 2497
+ 612 2169
+ 17 2499
= 2500 25
= 2499 1
+ 1 2463
+ 5 2469
= 2504 8
spec 2312 94 2313
refl 2503
law 2507
subst 2505 2463 2483 2506 2508
+ 612 8
+ 5 961
= 2510 2511
+ 641 8
+ 641 1
+ 5 2514
= 2513 2515
all 2516
spec 34 206 413
spec 2517 1 2518
spec 2512 94 2519
subst 2502 2503 2493 2509 2520
refl 2498
law 2522
subst 2501 2497 2493 2521 2523
+ 2168 1
+ 17 961
= 2525 2526
+ 117 1
= 2528 1982
all 2529
spec 23 5 413
spec 2530 206 2531
spec 2527 1638 2532
subst 2492 2498 2494 2524 2533
subst 2492 2494 2485 2496 2534
+ 2166 95
+ 2168 1649
= 2537 2525
refl 2536
law 2539
subst 2538 95 1638 1654 2540
+ 1 1649
= 2487 2542
refl 2486
law 2544
subst 2543 2140 2166 2314 2545
subst 2489 2536 2490 2541 2546
subst 2489 2490 2485 2535 2547
subst 2488 2486 2485 2548 2545
+ 2483 13
+ 109 612
+ 5 17
+ 2551 2552
= 2553 1
+ 1 2166
+ 94 2555
+ 5 2168
+ 109 2557
= 2558 1
+ 94 2166
+ 1 2560
+ 109 2168
+ 5 2562
= 2563 8
+ 109 25
+ 17 110
= 2565 2566
spec 1664 5 1665
spec 2567 206 2568
refl 2561
law 2570
subst 2564 2560 2484 2569 2571
+ 109 8
+ 5 110
= 2573 2574
spec 1664 1 1665
spec 2575 2166 2576
subst 2559 2561 2485 2572 2577
+ 206 13
+ 94 2579
+ 612 2552
+ 109 2581
= 2582 110
= 2581 1
+ 1 2140
+ 5 2141
= 2586 8
refl 2585
law 2588
subst 2587 2140 2166 2314 2589
spec 2512 5 2519
subst 2584 2585 2555 2590 2591
refl 2580
law 2593
subst 2583 2579 2555 2592 2594
+ 2551 1
+ 109 961
= 2596 2597
+ 2140 1
= 2599 1661
all 2600
spec 23 94 413
spec 2601 206 2602
spec 2598 13 2603
subst 2554 2580 2556 2595 2604
subst 2554 2556 2485 2578 2605
+ 2483 8
+ 2551 18
= 2608 2596
refl 2607
law 2610
subst 2609 8 13 1944 2611
+ 1 18
= 2478 2613
refl 2475
law 2615
subst 2614 2463 2483 2506 2616
subst 2482 2607 2550 2612 2617
subst 2482 2550 2485 2606 2618
subst 2482 2485 2486 2549 2619
subst 2481 95 17 2156 2620
subst 2479 2140 109 2146 2621
mp 2476 2477 2622
intro 2623
mp 2474 413 2624
intro 2625
gen 2626
mp 98 413 2627
intro 2628
dne 2629
mp 2468 413 2630
intro 2631
gen 2632
mp 113 413 2633
intro 2634
dne 2635
intro 2636
intro 2637
gen 2638
gen 2639
gen 2640
gen 2641
mp 127 2462 2642
intro 2643
= 110 17
imp 2645 76
all 2646
imp 2647 76
= 2573 17
spec 958 8 413
+ 206 18
= 2651 1
= 2651 13
= 1 109
+ 206 17
= 1 2655
refl 1649
law 2657
subst 2656 1649 94 413 2658
refl 94
law 2660
subst 2654 94 1649 2659 2661
+ 1 2169
+ 1649 1
+ 2655 5
= 1 2665
= 2665 1
+ 2169 1
+ 17 206
+ 2669 5
= 2670 1
+ 5 1094
spec 32 109 2495
+ 17 2140
= 2674 25
= 956 1097
spec 15 109 413
spec 2676 1 2677
refl 2574
law 2679
subst 2675 110 1094 2678 2680
+ 2669 1
+ 17 956
= 2682 2683
spec 2530 109 2531
spec 2684 1 2685
subst 2671 2574 2672 2681 2686
subst 2671 2672 2663 2673 2687
= 2665 13
spec 2676 5 2677
refl 2664
law 2691
subst 2689 1649 2169 2690 2692
subst 2667 2668 2663 2688 2693
subst 2666 2664 2663 2694 2692
+ 109 13
+ 206 2552
= 2697 1
+ 5 2655
= 2699 8
refl 2542
law 2701
subst 2700 1649 2169 2690 2702
all 2512
spec 34 109 413
spec 2704 1 2705
spec 1663 5 2706
subst 2698 2542 2663 2703 2707
= 2651 956
refl 2573
law 2710
subst 2709 8 13 1944 2711
subst 2652 2696 2663 2708 2712
subst 2652 2663 2664 2695 2713
subst 2653 1649 94 2662 2714
subst 2652 95 17 2156 2715
mp 2649 2650 2716
intro 2717
mp 960 413 2718
intro 2719
gen 2720
mp 98 413 2721
intro 2722
dne 2723
mp 2648 413 2724
intro 2725
gen 2726
mp 98 413 2727
intro 2728
dne 2729
intro 2730
intro 2731
gen 2732
gen 2733
gen 2734
mp 108 2644 2735
intro 2736
= 1678 1
spec 88 0 413
= 1757 1
subst 2740 5 1 413 1930
mp 2738 2739 2741
intro 2742
intro 2743
gen 2744
gen 2745
mp 93 2737 2746
intro 2747
spec 82 1 413
spec 3 1 413
mp 3 2749 2750
intro 2751
gen 2752
mp 85 2748 2753
intro 2754
= 1676 1
spec 77 0 413
mp 2756 2757 1682
intro 2758
gen 2759
mp 80 2755 2760
intro 2761
+ 94 17
* 2763 5
= 2764 1
* 1 18
* 5 2763
= 2767 1
+ 2272 57
+ 2131 2175
= 2770 1
+ 63 57
+ 130 2175
+ 130 1
= 2773 2774
spec 59 1 413
spec 58 5 2776
refl 2772
law 2778
subst 2775 57 52 2777 2779
+ 1 2175
= 2770 2781
spec 58 17 2776
refl 2769
law 2784
subst 2782 2272 63 2783 2785
subst 2771 2772 70 2780 2786
* 5 95
+ 2131 52
= 2788 2789
spec 67 1 413
spec 66 17 2791
spec 2790 5 2792
subst 2768 2769 70 2787 2793
* 2763 1
* 1 2763
= 2795 2796
spec 59 18 413
spec 2797 1 2798
subst 2765 2766 70 2794 2799
gen 2800
gen 2801
gen 2802
mp 74 2762 2803
intro 2804
* 17 1910
* 17 166
+ 62 2807
= 2806 2808
imp 65 2809
all 2810
* 5 1676
* 5 0
+ 52 2813
= 2812 2814
ind 65
* 17 1678
= 2817 1
= 62 1
+ 52 0
+ 62 0
= 2821 310
* 17 0
= 1 2823
mul0 5
law 2825
refl 2813
law 2827
subst 2824 2813 0 2826 2828
refl 2820
law 2830
subst 2822 0 2813 2829 2831
= 1 2821
add0 52
law 2834
subst 2833 2820 52 2835 2831
subst 2819 2820 2814 2832 2836
= 2817 63
refl 2812
law 2839
subst 2838 1676 1 1682 2840
subst 2818 52 2814 2837 2841
mp 2815 2816 2842
* 94 1924
= 2844 1
* 17 9
s 18
* 94 2847
= 2848 1
+ 61 17
* 94 18
+ 2851 94
= 2852 1
+ 64 17
* 94 17
+ 2855 130
+ 2856 94
= 2857 1
+ 63 17
+ 62 2859
+ 130 94
+ 2855 2861
+ 2855 1
= 2862 2863
* 94 6
= 1 2865
mulS 17 1
law 2867
refl 2807
law 2869
subst 2866 2807 2859 2868 2870
refl 2860
law 2872
subst 2864 2859 2807 2871 2873
+ 2856 1
+ 2855 2774
= 2875 2876
+ 233 5
+ 2878 1
+ 233 8
= 2879 2880
all 2881
spec 23 62 413
spec 2882 63 2883
spec 2877 17 2884
subst 2858 2860 2808 2874 2885
= 2852 1638
refl 2850
law 2888
subst 2887 61 64 413 2889
subst 2853 2854 2808 2886 2890
mulS 17 8
law 2892
subst 2849 2850 2808 2891 2893
= 2844 273
addS 5 1
law 2896
refl 2806
law 2898
subst 2895 1910 9 2897 2899
subst 2845 2846 2808 2894 2900
intro 2901
gen 2902
mp 2811 2843 2903
gen 2904
gen 2905
mp 68 2805 2906
intro 2907
* 5 166
* 166 5
= 2909 2910
imp 58 2911
all 2912
= 474 48
ind 58
= 2813 1
* 0 5
= 1 2917
spec 49 1 413
refl 48
law 2920
subst 2918 48 0 2919 2921
mul0 1
law 2923
subst 2916 0 48 2922 2924
mp 2914 2915 2925
* 17 6
= 2927 1
+ 52 5
+ 62 17
= 2930 1
+ 57 5
* 6 17
= 1 2933
spec 55 1 413
spec 54 5 2935
refl 2910
law 2937
subst 2934 2910 2932 2936 2938
= 2930 42
refl 2929
law 2941
subst 2940 52 57 413 2942
subst 2931 2932 2910 2939 2943
mulS 5 1
law 2945
subst 2928 2929 2910 2944 2946
intro 2947
gen 2948
mp 2913 2926 2949
gen 2950
mp 60 2908 2951
intro 2952
* 6 166
+ 2909 166
= 2954 2955
imp 54 2956
all 2957
* 166 0
+ 474 0
= 2959 2960
ind 54
* 6 0
= 2963 1
+ 2813 0
= 1 2965
add0 474
law 2967
refl 2960
law 2969
subst 2966 2960 474 2968 2970
= 1 2813
refl 474
law 2973
subst 2972 474 0 2924 2974
subst 508 474 2960 2971 2975
mul0 166
law 2977
subst 2964 0 2960 2976 2978
mp 2961 2962 2979
* 141 6
= 2981 1
+ 51 6
+ 994 141
= 2984 1
+ 53 6
+ 62 5
+ 2987 141
= 2988 1
+ 53 5
s 2990
+ 2987 17
s 2992
= 2993 1
+ 2929 1
s 2995
+ 2930 5
s 2997
= 2998 1
+ 2929 166
+ 2930 6
= 3001 1912
= 1 2927
refl 2909
law 3004
subst 3003 2909 2929 2946 3005
refl 3000
law 3007
subst 3002 2929 2909 3006 3008
= 1 3001
addS 2929 1
law 3011
subst 3010 3000 2996 3012 3008
subst 2999 3000 2955 3009 3013
= 2993 166
+ 2987 1
+ 310 5
= 3016 3017
+ 2855 5
+ 3019 1
+ 2863 5
= 3020 3021
all 3022
spec 29 52 413
spec 3023 1 3024
spec 3018 5 3025
refl 2991
law 3027
subst 3015 2990 2995 3026 3028
subst 2994 2996 2955 3014 3029
addS 53 5
law 3031
subst 2989 2991 2955 3030 3032
= 2984 1916
refl 2983
law 3035
subst 3034 51 53 413 3036
subst 2985 2986 2955 3033 3037
mulS 6 1
law 3039
subst 2982 2983 2955 3038 3040
intro 3041
gen 3042
mp 2958 2980 3043
gen 3044
mp 56 2953 3045
intro 3046
* 0 166
= 3048 0
imp 49 3049
all 3050
* 0 0
= 3052 0
ind 49
mul0 0
law 3055
mp 3053 3054 3056
* 0 6
= 3058 1
+ 48 0
+ 2917 0
= 3061 1
add0 48
law 3063
subst 3062 48 0 413 3064
mulS 0 1
law 3066
subst 3059 3060 0 3065 3067
intro 3068
gen 3069
mp 3051 3057 3070
mp 50 3047 3071
intro 3072
= 95 25
imp 3074 597
= 110 8
imp 3076 690
all 3077
spec 40 17 413
spec 3078 5 3079
spec 3075 1 3080
= 117 1
= 2024 1
spec 14 5 1671
subst 3083 13 8 3084 413
subst 3082 42 8 3085 2067
mp 36 3081 3086
intro 3087
gen 3088
gen 3089
gen 3090
mp 47 3073 3091
intro 3092
+ 17 166
= 3094 1910
imp 3095 37
imp 38 3096
all 3097
= 1678 1676
imp 3099 86
ind 38
subst 2740 1676 1 1682 413
subst 250 1678 1 3102 1933
intro 3103
mp 3100 3101 3104
= 2019 9
inj 25 8
law 3107
+ 94 6
= 3109 1
subst 3110 1910 9 2897 413
= 1 3109
addS 17 1
law 3113
refl 3094
law 3115
subst 3112 3094 2019 3114 3116
subst 2022 3094 9 3111 3117
mp 3106 3108 3118
mp 36 413 3119
intro 3120
intro 3121
gen 3122
mp 3098 3105 3123
gen 3124
gen 3125
mp 41 3093 3126
intro 3127
+ 94 18
= 3129 1
+ 2763 5
= 3131 1
+ 2552 1
+ 17 94
+ 3134 1
+ 17 95
= 3135 3136
spec 2530 17 2531
spec 3137 1 3138
= 3131 13
spec 2035 5 2036
refl 19
law 3142
subst 3140 18 2552 3141 3143
subst 3132 3133 31 3139 3144
= 1 3131
+ 2763 1
+ 94 25
= 3147 3148
= 2664 2573
all 3150
spec 23 17 413
spec 3151 5 3152
spec 3149 1 3153
subst 3146 19 20 3154 3143
subst 3130 19 31 3145 3155
gen 3156
gen 3157
gen 3158
mp 35 3128 3159
intro 3160
+ 17 13
+ 117 17
= 1 3163
spec 3151 1 3152
spec 2529 5 3165
refl 26
law 3167
subst 3164 26 3162 3166 3168
= 3129 95
refl 20
law 3171
subst 3170 8 13 1944 3172
subst 3130 3162 26 3169 3173
subst 3132 20 26 3174 3154
gen 3175
gen 3176
gen 3177
mp 30 3161 3178
intro 3179
+ 18 166
+ 17 1910
= 3181 3182
imp 21 3183
all 3184
+ 8 0
+ 5 1676
= 3186 3187
ind 21
+ 18 0
= 3190 1
= 18 25
= 1 1678
refl 1676
law 3194
subst 3193 1676 1 1682 3195
refl 8
law 3197
subst 3192 1 1676 3196 3198
add0 8
law 3200
subst 3191 8 3187 3199 3201
mp 3188 3189 3202
+ 2763 6
= 3204 1
s 19
s 3131
= 3207 1
s 20
s 3129
= 3210 1
+ 17 9
+ 94 2847
= 3213 95
= 1 1924
subst 3215 1910 9 2897 1992
refl 3212
law 3217
subst 3214 9 1910 3216 3218
= 1 3213
addS 17 8
law 3221
subst 3220 3212 3209 3222 3218
subst 3211 3212 3182 3219 3223
= 3207 166
refl 3206
law 3226
subst 3225 19 20 413 3227
subst 3208 3209 3182 3224 3228
addS 18 1
law 3230
subst 3205 3206 3182 3229 3231
intro 3232
gen 3233
mp 3185 3203 3234
gen 3235
gen 3236
mp 24 3180 3237
intro 3238
+ 166 5
= 1910 3240
imp 14 3241
all 3242
= 1676 2
ind 14
+ 0 5
= 1 3246
refl 2
law 3248
subst 3247 2 1 2750 3249
subst 2738 1 2 3250 1682
mp 3244 3245 3251
= 2847 1
s 13
+ 6 17
= 1 3255
spec 11 1 413
spec 10 5 3257
refl 3240
law 3259
subst 3256 3240 3254 3258 3260
= 2847 166
refl 9
law 3263
subst 3262 8 13 413 3264
subst 3253 3254 3240 3261 3265
subst 1925 9 3240 3266 2897
intro 3267
gen 3268
mp 3243 3252 3269
gen 3270
mp 16 3239 3271
intro 3272
+ 6 166
s 1910
= 3274 3275
imp 10 3276
all 3277
+ 166 0
= 3279 1677
ind 10
+ 6 0
= 3282 1
subst 1863 1 1676 3196 1886
add0 166
law 3285
subst 3283 166 1677 3284 3286
mp 3280 3281 3287
+ 141 6
= 3289 1
s 7
s 1926
= 3292 1
s 9
s 2847
= 3295 166
refl 3294
law 3297
subst 3296 9 1910 3216 3298
= 3292 166
refl 3291
law 3301
subst 3300 7 9 413 3302
subst 3293 3294 3275 3299 3303
addS 6 1
law 3305
subst 3290 3291 3275 3304 3306
intro 3307
gen 3308
mp 3278 3288 3309
gen 3310
mp 12 3273 3311
intro 3312
+ 0 166
= 3314 166
imp 3 3315
all 3316
+ 0 0
= 3318 0
ind 3
add0 0
law 3321
mp 3319 3320 3322
+ 0 6
= 3324 1
s 2
s 3246
= 3327 166
refl 3326
law 3329
subst 3328 2 1 413 3330
addS 0 1
law 3332
subst 3325 3326 166 3331 3333
intro 3334
gen 3335
mp 3317 3323 3336
mp 4 3313 3337"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = (Nat.succ 0))) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n0) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = (Nat.succ 0))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + n0) = (Nat.succ 0)))))) → (n0 = (Nat.succ 0)))) :=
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
