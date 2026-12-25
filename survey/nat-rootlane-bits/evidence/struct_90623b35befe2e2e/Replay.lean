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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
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
v n1
+ 11 1
* 10 12
v n2
+ 13 14
* 10 11
+ 16 14
* 10 1
+ 18 3
+ 17 19
= 15 20
imp 9 21
all 22
all 23
all 24"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
s 39
* 67 18
v n3
+ 68 69
= 70 1
+ 5 17
+ 5 72
+ 1 73
+ 1 74
* 67 5
+ 76 17
* 67 1
+ 78 0
+ 77 79
* 67 17
+ 81 69
+ 76 0
+ 82 83
= 1 84
= 84 1
+ 1 1
+ 73 87
+ 17 69
+ 17 89
+ 5 5
+ 90 91
= 92 1
+ 1 72
+ 1 94
+ 5 95
+ 5 89
+ 5 97
+ 17 98
= 99 1
+ 5 94
+ 1 101
+ 17 97
+ 5 103
= 104 8
+ 69 8
+ 69 1
+ 5 107
= 106 108
all 109
hyp
spec 34 5 111
spec 110 1 112
spec 32 72 113
refl 102
law 115
subst 105 101 74 114 116
spec 32 94 113
subst 100 102 75 117 118
+ 72 87
+ 5 120
+ 89 91
+ 17 122
= 123 25
= 122 1
+ 1 17
+ 1 126
+ 5 127
+ 5 69
+ 5 129
+ 17 130
= 131 1
+ 5 126
+ 1 133
+ 17 129
+ 5 135
= 136 8
spec 32 17 113
refl 134
law 139
subst 137 133 94 138 140
spec 32 126 113
subst 132 134 95 141 142
+ 17 87
+ 5 144
+ 69 91
+ 17 146
= 147 25
= 146 1
+ 1 25
+ 69 5
+ 5 151
= 152 8
+ 1 69
= 107 154
spec 15 17 111
spec 155 1 156
refl 150
law 158
subst 153 25 126 157 159
v n4
+ 161 8
+ 161 1
+ 5 163
= 162 164
all 165
spec 34 17 111
spec 166 1 167
spec 109 1 168
subst 149 150 127 160 169
refl 145
law 171
subst 148 144 127 170 172
+ 89 1
+ 17 107
= 174 175
+ 151 1
= 177 106
all 178
spec 23 5 111
spec 179 17 180
spec 176 87 181
subst 125 145 128 173 182
subst 125 128 95 143 183
refl 121
law 185
subst 124 120 95 184 186
+ 90 1
+ 17 174
= 188 189
spec 179 72 180
spec 190 87 191
subst 93 121 96 187 192
subst 93 96 75 119 193
+ 73 79
+ 90 83
= 196 188
= 83 1
+ 87 0
add0 87
law 200
+ 1 0
= 83 202
= 76 1
+ 39 39
* 205 1
* 205 5
= 207 1
+ 40 40
* 39 5
+ 210 210
= 211 1
+ 1 40
+ 5 210
= 214 8
spec 41 1 111
refl 213
law 217
subst 215 40 1 216 218
+ 1 210
= 211 220
refl 209
law 222
subst 221 40 1 216 223
subst 212 213 87 219 224
= 206 209
+ 39 5
* 227 1
+ 40 44
= 228 229
all 230
spec 65 39 111
spec 231 39 232
spec 226 1 233
subst 208 209 87 225 234
= 76 49
= 1 205
= 205 1
+ 39 0
s 239
s 1
= 240 241
add0 39
law 243
refl 240
law 245
subst 242 239 39 244 246
addS 39 0
law 248
subst 238 240 67 247 249
refl 205
law 251
subst 237 205 67 250 252
refl 78
law 254
subst 236 67 205 253 255
subst 204 206 87 235 256
refl 79
law 258
subst 203 78 87 257 259
subst 198 199 87 201 260
refl 195
law 262
subst 197 79 87 261 263
+ 1 83
= 84 265
= 82 1
+ 91 17
+ 17 17
+ 269 1
+ 17 25
= 270 271
spec 179 5 180
spec 272 17 273
= 82 154
= 81 1
* 205 17
= 277 1
* 39 17
+ 279 279
= 280 1
+ 17 279
= 282 25
spec 41 5 111
refl 214
law 285
subst 283 210 5 284 286
+ 1 279
= 280 288
refl 211
law 290
subst 289 210 5 284 291
subst 281 214 91 287 292
spec 226 5 233
subst 278 211 91 293 294
* 1 17
= 81 296
refl 76
law 298
subst 297 67 205 253 299
subst 276 207 91 295 300
refl 77
law 302
subst 275 76 91 301 303
subst 267 268 73 274 304
refl 80
law 306
subst 266 77 73 305 307
subst 86 195 88 264 308
subst 86 88 75 194 309
subst 85 80 75 310 307
+ 1 91
+ 1 312
+ 313 17
+ 5 269
+ 5 315
+ 316 69
= 317 1
+ 312 17
+ 1 319
+ 315 69
+ 5 321
= 322 8
= 321 1
+ 1 268
+ 269 69
+ 5 326
= 327 8
refl 325
law 329
subst 328 268 73 274 330
+ 315 1
+ 5 270
= 332 333
spec 23 1 111
spec 22 91 335
spec 334 17 336
subst 324 325 74 331 337
refl 320
law 339
subst 323 319 74 338 340
+ 316 1
+ 5 332
= 342 343
spec 22 312 335
spec 344 17 345
subst 318 320 75 341 346
= 70 154
* 67 8
= 68 1
* 205 13
* 205 72
= 352 1
+ 13 13
+ 72 72
= 355 1
+ 5 13
+ 1 357
+ 17 72
+ 5 359
= 360 8
spec 32 5 113
refl 358
law 363
subst 361 357 312 362 364
+ 72 1
= 366 31
spec 22 5 335
spec 367 13 368
subst 356 358 313 365 369
* 39 13
+ 371 371
* 39 72
+ 373 373
= 374 1
+ 13 371
+ 72 373
= 377 366
= 373 1
+ 40 210
+ 210 279
= 381 1
+ 5 279
= 383 8
refl 220
law 385
subst 384 210 5 284 386
= 381 288
refl 380
law 389
subst 388 40 1 216 390
subst 382 220 13 387 391
* 39 8
+ 210 40
= 393 394
all 395
spec 59 39 111
spec 396 1 397
spec 395 5 398
subst 379 380 13 392 399
refl 376
law 401
subst 378 371 13 400 402
+ 1 373
= 374 404
refl 372
law 406
subst 405 371 13 400 407
subst 375 376 354 403 408
spec 226 13 233
subst 353 372 354 409 410
subst 353 354 313 370 411
* 205 8
* 205 18
= 414 206
= 25 126
spec 15 5 111
spec 416 1 417
refl 413
law 419
subst 415 8 13 418 420
* 1 18
= 68 422
refl 349
law 424
subst 423 67 205 253 425
subst 350 413 351 421 426
subst 350 351 313 412 427
+ 349 17
refl 429
law 430
subst 348 349 313 428 431
subst 71 314 75 347 432
subst 71 75 80 311 433
intro 434
gen 435
gen 436
gen 437
intro 438
+ 69 17
* 440 5
= 441 1
* 5 440
= 443 1
+ 296 49
* 5 69
* 5 17
+ 446 447
= 448 1
+ 55 49
* 69 5
+ 451 447
+ 451 1
= 452 453
spec 51 1 111
spec 50 5 455
refl 450
law 457
subst 454 49 44 456 458
+ 1 447
= 448 460
spec 50 17 455
refl 445
law 463
subst 461 296 55 462 464
subst 449 450 62 459 465
* 5 107
+ 446 44
= 467 468
spec 59 1 111
spec 58 17 470
spec 469 5 471
subst 444 445 62 466 472
* 440 1
* 1 440
= 474 475
spec 51 18 111
spec 476 1 477
subst 442 422 62 473 478
gen 479
gen 480
gen 481
mp 66 439 482
intro 483
+ 5 241
* 17 485
* 17 241
+ 54 487
= 486 488
imp 57 489
all 490
* 5 202
* 5 0
+ 44 493
= 492 494
ind 57
+ 5 0
* 17 497
= 498 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 502 503
* 17 0
= 1 505
mul0 5
law 507
refl 493
law 509
subst 506 493 0 508 510
refl 501
law 512
subst 504 0 493 511 513
= 1 502
add0 44
law 516
subst 515 501 44 517 513
subst 500 501 494 514 518
= 498 55
add0 1
law 521
refl 492
law 523
subst 520 202 1 522 524
subst 499 44 494 519 525
mp 495 496 526
+ 17 6
* 69 528
= 529 1
* 17 9
s 18
* 69 532
= 533 1
+ 53 17
* 69 18
+ 536 69
= 537 1
+ 56 17
* 69 17
+ 540 451
+ 541 69
= 542 1
+ 55 17
+ 54 544
+ 451 69
+ 540 546
+ 540 1
= 547 548
* 69 6
= 1 550
mulS 17 1
law 552
refl 487
law 554
subst 551 487 544 553 555
refl 545
law 557
subst 549 544 487 556 558
+ 541 1
+ 540 453
= 560 561
* 161 69
+ 563 5
+ 564 1
+ 563 8
= 565 566
all 567
spec 23 54 111
spec 568 55 569
spec 562 17 570
subst 543 545 488 559 571
= 537 154
refl 535
law 574
subst 573 53 56 111 575
subst 538 539 488 572 576
mulS 17 8
law 578
subst 534 535 488 577 579
* 69 1
= 529 581
addS 5 1
law 583
refl 486
law 585
subst 582 485 9 584 586
subst 530 531 488 580 587
intro 588
gen 589
mp 491 527 590
gen 591
gen 592
mp 60 484 593
intro 594
* 5 241
* 241 5
= 596 597
imp 50 598
all 599
* 1 0
= 601 36
ind 50
= 493 1
* 0 5
= 1 605
spec 37 1 111
refl 36
law 608
subst 606 36 0 607 609
mul0 1
law 611
subst 604 0 36 610 612
mp 602 603 613
* 17 6
= 615 1
+ 44 5
+ 54 17
= 618 1
+ 49 5
* 6 17
= 1 621
spec 47 1 111
spec 46 5 623
refl 597
law 625
subst 622 597 620 624 626
= 618 126
refl 617
law 629
subst 628 44 49 111 630
subst 619 620 597 627 631
mulS 5 1
law 633
subst 616 617 597 632 634
intro 635
gen 636
mp 600 614 637
gen 638
mp 52 595 639
intro 640
* 6 241
+ 596 241
= 642 643
imp 46 644
all 645
* 241 0
+ 601 0
= 647 648
ind 46
* 6 0
= 651 1
= 0 1
+ 493 0
= 1 654
add0 601
law 656
refl 648
law 658
subst 655 648 601 657 659
= 1 493
refl 601
law 662
subst 661 601 0 612 663
subst 653 601 648 660 664
mul0 241
law 666
subst 652 0 648 665 667
mp 649 650 668
s 17
* 670 6
= 671 1
+ 43 6
* 670 5
+ 674 670
= 675 1
+ 45 6
+ 54 5
+ 678 670
= 679 1
+ 45 5
s 681
+ 678 17
s 683
= 684 1
+ 617 1
s 686
+ 618 5
s 688
= 689 1
+ 617 241
+ 618 6
+ 1 6
= 692 693
= 1 615
refl 596
law 696
subst 695 596 617 634 697
refl 691
law 699
subst 694 617 596 698 700
= 1 692
addS 617 1
law 703
subst 702 691 687 704 700
subst 690 691 643 701 705
= 684 241
+ 678 1
+ 503 5
= 708 709
+ 540 5
+ 711 1
+ 548 5
= 712 713
all 714
spec 29 44 111
spec 715 1 716
spec 710 5 717
refl 682
law 719
subst 707 681 686 718 720
subst 685 687 643 706 721
addS 45 5
law 723
subst 680 682 643 722 724
+ 1 670
= 675 726
refl 673
law 728
subst 727 43 45 111 729
subst 676 677 643 725 730
mulS 6 1
law 732
subst 672 673 643 731 733
intro 734
gen 735
mp 646 669 736
gen 737
mp 48 641 738
intro 739
* 39 241
= 741 241
imp 41 742
all 743
* 39 0
= 745 0
ind 41
mul0 39
law 748
mp 746 747 749
* 39 6
= 751 1
+ 40 39
+ 210 39
= 754 1
+ 40 0
s 756
+ 210 0
s 758
= 759 1
s 40
s 210
= 762 241
refl 761
law 764
subst 763 40 1 111 765
= 759 241
add0 40
law 768
refl 757
law 770
subst 767 756 40 769 771
subst 760 761 241 766 772
addS 40 0
law 774
subst 755 757 241 773 775
mulS 39 1
law 777
subst 752 753 241 776 778
intro 779
gen 780
mp 744 750 781
mp 42 740 782
intro 783
* 0 241
= 785 0
imp 37 786
all 787
* 0 0
= 789 0
ind 37
mul0 0
law 792
mp 790 791 793
* 0 6
= 795 1
+ 36 0
+ 605 0
= 798 1
add0 36
law 800
subst 799 36 0 111 801
mulS 0 1
law 803
subst 796 797 0 802 804
intro 805
gen 806
mp 788 794 807
mp 38 784 808
intro 809
+ 69 18
= 811 1
+ 440 5
= 813 1
spec 176 1 181
= 813 13
spec 155 5 156
refl 19
law 818
subst 816 18 72 817 819
subst 814 366 31 815 820
= 1 813
+ 440 1
+ 69 25
= 823 824
+ 161 5
+ 826 1
= 827 162
all 828
spec 23 17 111
spec 829 5 830
spec 825 1 831
subst 822 19 20 832 819
subst 812 19 31 821 833
gen 834
gen 835
gen 836
mp 35 810 837
intro 838
+ 17 13
+ 151 17
= 1 841
spec 829 1 830
spec 178 5 843
refl 26
law 845
subst 842 26 840 844 846
= 811 107
refl 20
law 849
subst 848 8 13 418 850
subst 812 840 26 847 851
subst 814 20 26 852 832
gen 853
gen 854
gen 855
mp 30 839 856
intro 857
+ 18 241
+ 17 485
= 859 860
imp 21 861
all 862
+ 8 0
+ 5 202
= 864 865
ind 21
+ 18 0
= 868 1
= 18 25
= 1 497
refl 202
law 872
subst 871 202 1 522 873
refl 8
law 875
subst 870 1 202 874 876
add0 8
law 878
subst 869 8 865 877 879
mp 866 867 880
+ 440 6
= 882 1
s 19
s 813
= 885 1
s 20
s 811
= 888 1
+ 17 9
+ 69 532
= 891 107
= 1 528
refl 485
law 894
subst 893 485 9 584 895
refl 890
law 897
subst 892 9 485 896 898
= 1 891
addS 17 8
law 901
subst 900 890 887 902 898
subst 889 890 860 899 903
= 885 241
refl 884
law 906
subst 905 19 20 111 907
subst 886 887 860 904 908
addS 18 1
law 910
subst 883 884 860 909 911
intro 912
gen 913
mp 863 881 914
gen 915
gen 916
mp 24 858 917
intro 918
+ 241 5
= 485 920
imp 14 921
all 922
= 202 2
ind 14
= 497 1
+ 0 5
= 1 927
spec 3 1 111
refl 2
law 930
subst 928 2 1 929 931
subst 926 1 2 932 522
mp 924 925 933
= 528 1
= 532 1
s 13
+ 6 17
= 1 938
spec 11 1 111
spec 10 5 940
refl 920
law 942
subst 939 920 937 941 943
= 532 241
refl 9
law 946
subst 945 8 13 111 947
subst 936 937 920 944 948
subst 935 9 920 949 584
intro 950
gen 951
mp 923 934 952
gen 953
mp 16 919 954
intro 955
+ 6 241
s 485
= 957 958
imp 10 959
all 960
+ 241 0
s 202
= 962 963
ind 10
+ 6 0
= 966 1
= 6 241
refl 241
law 969
subst 968 1 202 874 970
add0 241
law 972
subst 967 241 963 971 973
mp 964 965 974
+ 670 6
= 976 1
s 7
+ 670 5
s 979
= 980 1
s 9
s 532
= 983 241
refl 982
law 985
subst 984 9 485 896 986
= 980 241
refl 978
law 989
subst 988 7 9 111 990
subst 981 982 958 987 991
addS 6 1
law 993
subst 977 978 958 992 994
intro 995
gen 996
mp 961 975 997
gen 998
mp 12 956 999
intro 1000
+ 0 241
= 1002 241
imp 3 1003
all 1004
+ 0 0
= 1006 0
ind 3
add0 0
law 1009
mp 1007 1008 1010
+ 0 6
= 1012 1
s 2
s 927
= 1015 241
refl 1014
law 1017
subst 1016 2 1 111 1018
addS 0 1
law 1020
subst 1013 1014 241 1019 1021
intro 1022
gen 1023
mp 1005 1011 1024
mp 4 1001 1025"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * (n1 + n2)) + n0) = ((((Nat.succ (Nat.succ 0)) * n1) + n0) + (((Nat.succ (Nat.succ 0)) * n2) + 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → ((((Nat.succ (Nat.succ 0)) * (n1 + n2)) + n0) = ((((Nat.succ (Nat.succ 0)) * n1) + n0) + (((Nat.succ (Nat.succ 0)) * n2) + 0))))))) :=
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
