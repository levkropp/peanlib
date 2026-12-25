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
+ 12 1
= 13 4
imp 14 6
all 15
imp 16 6
v n1
= 18 3
imp 17 19
* 12 0
v n3
+ 21 22
= 23 3
imp 24 19
= 13 12
imp 26 6
all 27
imp 28 6
+ 4 1
* 12 22
v n4
+ 31 32
= 30 33
imp 34 6
all 35
imp 36 6
* 4 18
s 38
= 13 39
imp 40 6
all 41
imp 42 6
* 1 39
+ 44 4
= 0 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 43 50
imp 51 6
s 0
+ 53 1
v n7
= 54 55
imp 56 6
all 57
imp 58 6
s 18
+ 60 1
* 53 22
s 62
= 61 63
imp 64 6
all 65
imp 66 6
* 1 63
+ 68 18
= 32 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
* 18 12
s 77
+ 78 1
s 53
* 80 22
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 1 82
+ 87 77
= 32 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 76 95
imp 59 96
all 97
all 98
s 22
+ 100 1
v n5
s 102
* 103 18
s 104
= 101 105
imp 106 6
all 107
imp 108 6
* 1 105
+ 110 22
= 0 111
imp 112 6
all 113
imp 114 6
imp 115 6
imp 109 116
imp 117 6
imp 118 6
imp 99 119
imp 120 6
imp 121 6
imp 52 122
imp 123 6
imp 124 6
all 125
imp 126 6
imp 127 6
all 128
imp 129 6
+ 18 1
* 12 32
+ 132 102
= 131 133
imp 134 6
all 135
imp 136 6
s 133
+ 138 1
= 139 77
imp 140 6
all 141
imp 142 6
imp 143 6
imp 137 144
imp 145 6
imp 146 6
imp 130 147
imp 148 6
imp 149 6
all 150
imp 151 6
imp 37 152
imp 29 153
imp 154 6
imp 25 155
imp 156 6
imp 157 6
imp 20 158
imp 159 6
imp 17 10
= 0 3
imp 162 10
= 30 22
imp 164 6
all 165
imp 166 6
v n6
= 54 168
imp 169 6
all 170
imp 171 6
imp 172 96
all 173
all 174
s 32
* 176 18
s 177
= 101 178
imp 179 6
all 180
imp 181 6
* 1 178
+ 183 22
= 0 184
imp 185 6
all 186
imp 187 6
imp 188 6
imp 182 189
imp 190 6
imp 191 6
imp 175 192
imp 193 6
imp 194 6
imp 52 195
imp 196 6
imp 197 6
all 198
imp 199 6
imp 200 6
all 201
imp 202 6
= 131 32
imp 204 6
all 205
imp 206 6
+ 176 1
= 208 77
imp 209 6
all 210
imp 211 6
imp 212 6
imp 207 213
imp 214 6
imp 215 6
imp 203 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 167 221
imp 29 222
imp 223 6
imp 163 224
imp 225 6
imp 226 6
imp 161 227
imp 228 6
+ 1 4
= 18 230
imp 229 231
imp 160 232
all 233
all 234
imp 11 235
imp 9 236
all 237
all 238"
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
= 25 112
imp 216 89
all 217
imp 218 89
imp 219 201
imp 117 191
imp 221 89
imp 220 222
imp 223 89
imp 224 89
all 225
imp 226 89
all 227
all 228
= 7 17
imp 230 89
all 231
imp 232 89
imp 200 233
all 234
all 235
s 51
+ 237 1
= 238 112
imp 239 89
all 240
imp 241 89
+ 51 1
= 243 17
imp 244 89
all 245
imp 246 89
= 113 51
imp 248 89
all 249
imp 250 89
imp 251 191
= 5 0
imp 253 191
* 51 5
s 255
= 238 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 17 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
v n6
= 169 270
imp 271 89
all 272
imp 273 89
* 168 112
s 275
= 7 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 5
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
v n8
* 5 290
s 291
+ 292 1
s 168
* 294 112
s 295
= 293 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 291
= 127 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
imp 289 309
imp 274 310
all 311
all 312
s 112
+ 314 1
s 127
* 316 5
s 317
= 315 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 112
= 17 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
imp 331 89
imp 313 332
imp 333 89
imp 334 89
imp 269 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
= 8 112
imp 344 89
all 345
imp 346 89
* 5 127
= 315 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 355 89
imp 343 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 247 361
imp 242 362
imp 363 89
imp 254 364
imp 365 89
imp 366 89
imp 252 367
imp 368 89
imp 369 361
imp 247 370
imp 242 371
all 372
all 373
all 374
= 243 5
imp 376 89
all 377
imp 378 89
= 25 69
imp 380 89
all 381
imp 382 89
imp 379 383
all 384
all 385
= 70 5
imp 387 89
all 388
imp 389 89
imp 192 108
imp 390 391
all 392
all 393
= 169 0
imp 395 89
all 396
imp 397 89
v n5
* 5 399
s 400
+ 401 1
= 402 296
imp 403 89
all 404
imp 405 89
+ 301 400
= 127 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 289 414
imp 398 415
all 416
all 417
imp 269 89
imp 418 419
imp 420 89
imp 421 89
imp 269 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
= 243 6
imp 432 89
all 433
imp 434 89
all 435
= 243 69
imp 437 89
all 438
imp 439 89
imp 379 440
imp 247 441
all 442
all 443
* 112 1
= 445 17
imp 446 89
all 447
imp 448 89
= 445 69
imp 450 89
all 451
imp 452 89
imp 449 453
all 454
all 455
all 456
imp 173 108
all 458
all 459
= 59 17
imp 461 89
all 462
imp 463 89
imp 347 464
imp 379 465
all 466
imp 121 89
imp 467 468
imp 469 89
imp 470 89
imp 379 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
= 7 314
imp 479 89
all 480
imp 481 89
* 314 1
+ 483 5
= 484 17
imp 485 89
all 486
imp 487 89
imp 488 89
imp 482 489
imp 490 89
imp 491 89
all 492
imp 493 89
all 494
all 495
* 276 1
+ 497 5
= 498 127
imp 499 89
all 500
imp 501 89
imp 502 89
imp 280 503
imp 504 89
imp 505 289
all 506
all 507
all 508
all 509
imp 289 89
all 511
imp 512 89
all 513
all 514
all 515
imp 379 197
all 517
* 5 5
* 5 519
s 520
= 58 521
imp 522 89
all 523
imp 524 89
imp 379 525
all 526
* 112 17
* 528 59
* 148 70
= 529 530
all 531
all 532
all 533
all 534
= 243 127
imp 536 89
all 537
imp 538 89
= 8 127
imp 540 89
all 541
imp 542 89
= 59 399
imp 544 89
all 545
imp 546 89
imp 543 547
imp 379 548
all 549
* 168 399
s 551
* 552 5
* 314 399
s 554
* 555 1
s 556
= 553 557
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 233 564
imp 219 565
imp 550 566
imp 539 567
all 568
all 569
all 570
all 571
s 70
* 5 573
+ 574 1
* 17 575
s 576
s 69
* 578 573
= 577 579
all 580
all 581
all 582
= 59 112
imp 584 89
all 585
imp 586 89
imp 204 587
imp 379 588
all 589
= 7 112
imp 591 89
all 592
imp 593 89
* 6 127
s 595
* 596 1
* 314 127
s 598
* 599 17
s 600
= 597 601
imp 602 89
all 603
imp 604 89
imp 594 605
all 606
imp 607 89
all 608
imp 609 89
imp 590 610
imp 247 611
all 612
all 613
s 483
+ 528 5
* 615 616
+ 17 617
* 1 616
+ 619 17
* 620 314
+ 621 5
= 618 622
all 623
all 624
all 625
all 626
= 169 599
imp 628 89
all 629
imp 630 89
* 1 599
+ 632 17
= 399 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
* 599 1
= 641 5
imp 642 89
all 643
imp 644 89
+ 399 5
= 646 633
imp 647 89
all 648
imp 649 89
imp 650 89
imp 631 651
imp 652 89
imp 645 653
imp 640 654
all 655
all 656
all 657
all 658
all 659
= 243 112
imp 661 89
all 662
imp 663 89
= 59 127
imp 665 89
all 666
imp 667 89
imp 347 668
imp 379 669
all 670
= 5 633
imp 672 89
all 673
imp 674 89
imp 675 89
imp 631 676
imp 677 89
= 169 399
imp 679 89
all 680
imp 681 89
* 168 270
s 683
= 7 684
imp 685 89
all 686
imp 687 89
v n7
* 1 684
+ 690 5
= 689 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 688 696
imp 697 89
= 112 691
imp 699 89
all 700
imp 701 89
imp 702 89
imp 688 703
imp 704 89
imp 698 705
imp 682 706
all 707
all 708
imp 709 89
imp 678 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 347 715
imp 671 716
imp 664 717
all 718
all 719
all 720
all 721
imp 289 543
all 723
all 724
all 725
all 726
+ 316 1
s 399
= 728 729
imp 730 89
all 731
imp 732 89
+ 317 112
= 734 399
* 316 1
+ 736 17
= 737 399
imp 738 204
imp 735 739
imp 733 740
all 741
all 742
all 743
all 744
all 745
all 746
= 169 314
imp 748 89
all 749
imp 750 89
+ 483 17
= 752 127
imp 753 89
all 754
imp 755 89
imp 756 89
imp 751 757
imp 758 89
= 484 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 482 764
imp 765 89
imp 766 104
imp 759 767
all 768
all 769
all 770
all 771
imp 289 505
all 773
all 774
all 775
all 776
= 7 599
imp 778 89
all 779
imp 780 89
+ 632 5
= 399 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 781 787
imp 788 89
imp 789 104
imp 640 790
all 791
all 792
all 793
all 794
all 795
= 128 5
imp 797 89
all 798
imp 799 89
* 168 127
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 112 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
imp 698 815
imp 682 816
all 817
all 818
imp 819 89
all 820
imp 821 89
imp 800 822
imp 467 823
imp 379 824
all 825
all 826
all 827
all 828
* 168 689
s 830
= 7 831
imp 832 89
all 833
imp 834 89
* 1 831
+ 836 5
= 290 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 835 842
imp 843 89
imp 844 289
imp 274 845
all 846
all 847
imp 848 89
imp 331 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
all 857
all 858
all 859
all 860
* 168 290
s 862
= 7 863
imp 864 89
all 865
imp 866 89
v n9
* 1 863
+ 869 5
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 867 875
imp 876 89
imp 877 698
imp 682 878
all 879
all 880
= 169 112
imp 882 89
all 883
imp 884 89
= 399 808
imp 886 89
all 887
imp 888 89
imp 889 89
imp 806 890
imp 891 89
imp 892 698
imp 885 893
imp 881 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
* 5 689
s 903
+ 904 1
= 905 296
imp 906 89
all 907
imp 908 89
+ 301 903
= 127 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 289 917
imp 274 918
all 919
all 920
imp 921 332
imp 922 89
imp 923 89
imp 269 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
s 270
= 169 933
imp 934 89
all 935
imp 936 89
imp 937 918
all 938
all 939
* 112 399
s 941
+ 942 1
s 316
* 944 5
s 945
= 943 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 941
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
imp 959 89
imp 940 960
imp 961 89
imp 962 89
imp 269 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 932 971
all 972
all 973
all 974
imp 932 89
all 976
imp 977 89
all 978
all 979
* 5 270
s 981
+ 982 1
= 983 296
imp 984 89
all 985
imp 986 89
+ 301 981
= 127 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 289 995
imp 398 996
all 997
all 998
= 315 256
imp 1000 89
all 1001
imp 1002 89
+ 261 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 1011 89
imp 999 1012
imp 1013 89
imp 1014 89
imp 269 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 1 51
imp 1023 1024
all 1025
all 1026
= 315 946
imp 1028 89
all 1029
imp 1030 89
+ 951 112
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 89
imp 940 1040
imp 1041 89
imp 1042 89
imp 269 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
= 169 689
imp 1052 89
all 1053
imp 1054 89
imp 1055 310
all 1056
all 1057
* 729 5
s 1059
= 315 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 269 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
* 1 112
= 5 1086
imp 1087 89
imp 1085 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1051 1093
all 1094
all 1095
all 1096
= 728 1060
imp 1098 89
all 1099
imp 1100 89
+ 1065 127
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 89
imp 1058 1110
imp 1111 89
imp 1112 89
imp 269 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1085 104
imp 1121 1122
all 1123
all 1124
all 1125
all 1126
* 5 868
s 1128
+ 1129 1
= 1130 296
imp 1131 89
all 1132
imp 1133 89
+ 301 1128
= 127 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1134 1140
imp 1141 89
imp 289 1142
imp 274 1143
all 1144
all 1145
imp 1146 332
imp 1147 89
imp 1148 89
imp 269 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
+ 290 270
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 1143
all 1163
all 1164
* 399 112
s 1166
+ 1167 1
+ 270 127
s 1169
* 1170 5
s 1171
= 1168 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 1166
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1165 1186
imp 1187 89
imp 1188 89
imp 269 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1157 1197
all 1198
all 1199
imp 932 1200
all 1201
all 1202
all 1203
= 169 290
imp 1205 89
all 1206
imp 1207 89
imp 1208 1143
all 1209
all 1210
* 933 5
s 1212
= 728 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1211 1227
imp 1228 89
imp 1229 89
imp 269 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1055 1143
all 1239
all 1240
imp 1241 1074
imp 1242 89
imp 1243 89
imp 269 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 390
imp 1238 1253
imp 132 1254
all 1255
all 1256
all 1257
all 1258
all 1259
imp 932 379
all 1261
all 1262
imp 379 1263
all 1264
= 243 399
imp 1266 89
all 1267
imp 1268 89
imp 1252 108
imp 1238 1270
imp 132 1271
imp 1269 1272
all 1273
all 1274
all 1275
all 1276
all 1277
= 238 399
imp 1279 89
all 1280
imp 1281 89
+ 399 1
= 1283 51
imp 1284 89
all 1285
imp 1286 89
= 17 0
imp 1287 1288
= 112 0
imp 1290 1288
v n10
* 5 1292
s 1293
+ 1294 1
= 1295 296
imp 1296 89
all 1297
imp 1298 89
+ 301 1293
= 127 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
imp 289 1307
imp 1208 1308
all 1309
all 1310
= 315 1213
imp 1312 89
all 1313
imp 1314 89
+ 1218 112
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1323 89
imp 1311 1324
imp 1325 89
imp 1326 89
imp 269 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
= 8 399
imp 1336 89
all 1337
imp 1338 89
+ 729 1
= 1340 981
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 89
imp 1335 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 539 1353
imp 1282 1354
imp 1355 89
imp 1291 1356
imp 1357 89
imp 1358 89
imp 1289 1359
imp 1360 89
= 315 17
imp 1362 89
all 1363
imp 1364 89
= 728 5
imp 1366 89
all 1367
imp 1368 89
imp 1157 1369
imp 1365 1370
imp 1361 1371
imp 539 1372
imp 1282 1373
all 1374
all 1375
all 1376
all 1377
all 1378
= 169 51
imp 1380 89
all 1381
imp 1382 89
imp 1383 415
all 1384
all 1385
* 237 5
s 1387
= 315 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 112
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1386 1402
imp 1403 89
imp 1404 89
imp 269 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
imp 369 379
imp 117 1415
imp 242 1416
all 1417
all 1418
all 1419
= 113 127
imp 1421 89
all 1422
imp 1423 89
= 18 112
imp 1424 1425
imp 132 253
imp 1427 89
imp 1426 1428
imp 1429 89
= 159 127
imp 1431 89
all 1432
imp 1433 89
imp 1434 204
imp 1430 1435
all 1436
all 1437
all 1438
all 1439
imp 186 89
imp 1441 204
all 1442
all 1443
imp 543 219
imp 1157 1445
imp 1361 1446
imp 1282 1447
all 1448
all 1449
all 1450
all 1451
all 1452
+ 69 1
= 1454 112
imp 1455 89
imp 594 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 379 1464
all 1465
all 1466
= 1 112
imp 1288 1468
+ 445 5
= 1470 127
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 594 1475
imp 1476 89
imp 664 1477
imp 1478 89
imp 1469 1479
imp 1480 89
imp 1458 1481
all 1482
all 1483
all 1484
all 1485
= 1 17
imp 253 1487
+ 70 5
= 1489 112
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 233 1494
imp 1495 89
imp 247 1496
imp 1497 89
imp 1488 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
all 1503
all 1504
= 315 399
imp 1506 89
all 1507
imp 1508 89
* 127 112
+ 1510 17
= 1511 399
imp 1512 89
imp 1509 1513
imp 1514 89
= 7 399
imp 1516 89
all 1517
imp 1518 89
* 127 5
+ 1520 1
= 1521 399
imp 1522 89
imp 1519 1523
imp 1524 89
= 112 5
= 17 1
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1525 1530
imp 1515 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
imp 1288 253
= 7 127
imp 1540 89
all 1541
imp 1542 89
+ 528 1
= 1544 127
imp 1545 89
imp 1543 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 664 1551
imp 1552 89
imp 1539 1553
imp 1554 89
imp 1481 1458
imp 1555 1556
imp 664 1557
all 1558
all 1559
all 1560
all 1561
imp 1481 1455
imp 1555 1563
all 1564
all 1565
all 1566
all 1567
imp 247 1461
imp 1569 89
imp 254 1570
imp 1571 89
all 1456
imp 1573 89
imp 1572 1574
all 1575
all 1576
all 1577
= 728 112
imp 1579 89
all 1580
imp 1581 89
s 133
+ 1583 1
= 1584 135
imp 1585 89
all 1586
imp 1587 89
imp 108 1588
imp 1582 1589
all 1590
all 1591
all 1592
all 1593
* 17 6
= 315 1595
imp 1596 89
all 1597
imp 1598 89
imp 1572 1599
imp 247 1600
all 1601
all 1602
all 1603
+ 148 1
= 1605 127
imp 1606 89
all 1607
imp 1608 89
imp 204 1609
imp 1609 204
imp 1611 89
imp 1610 1612
imp 1613 89
imp 1555 1614
imp 664 1615
all 1616
all 1617
all 1618
all 1619
imp 1157 543
imp 219 1621
imp 1361 1622
imp 539 1623
imp 1282 1624
all 1625
all 1626
all 1627
all 1628
all 1629
= 8 0
imp 1631 89
all 1632
imp 1633 89
imp 1634 191
all 1635
imp 369 191
imp 251 1637
all 1638
all 1639
all 1640
all 1624
all 1642
all 1643
all 1644
all 1645
= 25 51
imp 1647 89
all 1648
imp 1649 89
imp 1650 191
= 0 0
imp 1652 191
= 238 17
imp 1654 89
all 1655
imp 1656 89
= 243 0
imp 1658 89
all 1659
imp 1660 89
* 5 112
= 243 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1634 1667
imp 1668 89
imp 1669 89
imp 932 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1661 1675
imp 1657 1676
imp 1677 89
imp 1653 1678
imp 1679 89
imp 1680 89
imp 1651 1681
imp 1682 89
imp 1683 191
all 1684
all 1685
imp 1288 191
imp 1543 1607
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 664 1692
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 104
imp 1555 1697
all 1698
all 1699
all 1700
all 1701
= 1454 0
imp 1703 89
imp 594 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 247 1709
imp 1710 89
imp 254 1711
imp 1712 89
imp 1713 191
all 1714
all 1715
= 169 1292
imp 1717 89
all 1718
imp 1719 89
v n12
* 5 1721
s 1722
+ 1723 1
= 1724 296
imp 1725 89
all 1726
imp 1727 89
+ 301 1722
= 127 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 289 1736
imp 1720 1737
all 1738
all 1739
s 689
+ 1741 1
s 290
* 1743 5
s 1744
= 1742 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 689
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 89
imp 1740 1759
imp 1760 89
imp 1761 89
imp 269 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
= 127 0
imp 1771 1290
= 7 270
imp 1773 89
all 1774
imp 1775 89
* 399 127
+ 1777 1
= 1778 689
imp 1779 89
imp 1776 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1269 1785
imp 1786 89
imp 1772 1787
imp 1788 89
+ 290 1
= 1790 51
imp 1791 89
all 1792
imp 1793 89
imp 1794 1288
= 238 290
imp 1796 89
all 1797
imp 1798 89
v n13
* 5 1800
s 1801
+ 1802 1
= 1803 296
imp 1804 89
all 1805
imp 1806 89
+ 301 1801
= 127 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 289 1815
imp 1208 1816
all 1817
all 1818
imp 1819 1324
imp 1820 89
imp 1821 89
imp 269 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 1340 1128
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1339 1835
imp 1836 89
imp 1837 89
imp 1830 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 539 1843
imp 1799 1844
imp 1845 89
imp 1291 1846
imp 1847 89
imp 1848 89
imp 1795 1849
imp 1850 89
imp 1794 253
= 270 0
imp 1853 253
= 243 689
imp 1855 89
all 1856
imp 1857 89
imp 1055 1816
all 1859
all 1860
imp 1861 1074
imp 1862 89
imp 1863 89
imp 269 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 8 290
imp 1873 89
all 1874
imp 1875 89
+ 1743 1
= 1877 1128
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1872 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1858 1890
imp 1799 1891
imp 1892 89
imp 1854 1893
imp 1894 89
imp 1895 89
imp 1852 1896
imp 1897 89
+ 270 1
= 1899 17
imp 1900 89
all 1901
imp 1902 89
= 1283 5
imp 1903 1904
= 25 270
imp 1906 89
all 1907
imp 1908 89
imp 1909 191
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 1527
imp 1898 1914
imp 1851 1915
imp 1789 1916
imp 1770 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
all 1924
all 1925
= 399 0
imp 1927 1290
= 243 270
imp 1929 89
all 1930
imp 1931 89
= 7 689
imp 1933 89
all 1934
imp 1935 89
* 270 127
+ 1937 1
= 1938 399
imp 1939 89
imp 1936 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1932 1945
imp 1946 89
imp 1928 1947
imp 1948 89
= 1899 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 1288
= 238 270
imp 1955 89
all 1956
imp 1957 89
v n11
* 5 1959
s 1960
+ 1961 1
= 1962 296
imp 1963 89
all 1964
imp 1965 89
+ 301 1960
= 127 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 289 1974
imp 1208 1975
all 1976
all 1977
imp 1978 1324
imp 1979 89
imp 1980 89
imp 269 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 1340 903
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1339 1994
imp 1995 89
imp 1996 89
imp 1989 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 539 2002
imp 1958 2003
imp 2004 89
imp 1291 2005
imp 2006 89
imp 2007 89
imp 1954 2008
imp 2009 89
imp 1953 253
imp 1771 253
imp 1055 1975
all 2013
all 2014
imp 2015 1074
imp 2016 89
imp 2017 89
imp 269 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
= 8 270
imp 2027 89
all 2028
imp 2029 89
+ 933 1
= 2031 903
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 2026 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1269 2044
imp 1958 2045
imp 2046 89
imp 2012 2047
imp 2048 89
imp 2049 89
imp 2011 2050
imp 2051 89
imp 247 376
imp 1651 89
imp 2053 2054
imp 2055 89
imp 2056 1527
imp 2052 2057
imp 2010 2058
imp 1949 2059
all 2060
all 2061
all 2062
all 2063
all 2064
all 2065
= 1283 127
imp 2067 89
all 2068
imp 2069 89
imp 1771 1288
+ 1166 1
= 2072 127
imp 2073 89
imp 1776 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 1269 2079
imp 2080 89
imp 2071 2081
imp 2082 89
imp 1287 253
imp 1290 253
imp 1055 1308
all 2086
all 2087
imp 2088 1074
imp 2089 89
imp 2090 89
imp 269 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 1348
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 539 2104
imp 1282 2105
imp 2106 89
imp 2085 2107
imp 2108 89
imp 2109 89
imp 2084 2110
imp 2111 89
imp 1287 191
imp 274 1308
all 2114
all 2115
imp 2116 332
imp 2117 89
imp 2118 89
imp 269 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 728 981
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 543 2132
imp 2133 89
imp 2134 89
imp 2127 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 664 2140
imp 1282 2141
imp 2142 89
imp 1687 2143
imp 2144 89
imp 2145 89
imp 2113 2146
imp 2147 89
+ 1 51
= 5 2149
imp 2148 2150
imp 2112 2151
imp 2083 2152
imp 2070 2153
imp 1282 2154
all 2155
all 2156
all 2157
all 2158
all 2159
imp 1458 1555
all 2161
all 2162
all 2163
all 2164
= 238 51
imp 2166 89
all 2167
imp 2168 89
imp 2169 191
= 238 237
imp 2171 89
all 2172
imp 2173 89
* 5 237
s 2175
+ 2176 1
= 2177 296
imp 2178 89
all 2179
imp 2180 89
+ 301 2175
= 127 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 289 2189
imp 274 2190
all 2191
all 2192
imp 2193 332
imp 2194 89
imp 2195 89
imp 269 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
= 728 2175
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 543 2209
imp 2210 89
imp 2211 89
imp 2204 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 664 2217
imp 2174 2218
imp 2219 89
imp 1687 2220
imp 2221 89
imp 2222 89
imp 2170 2223
imp 2224 89
imp 2169 253
* 237 17
+ 2227 112
= 2228 0
imp 2229 253
* 237 112
+ 2231 127
= 243 2232
imp 2233 89
all 2234
imp 2235 89
imp 1055 2190
all 2237
all 2238
imp 2239 1074
imp 2240 89
imp 2241 89
imp 269 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
* 237 127
+ 2251 399
= 8 2252
imp 2253 89
all 2254
imp 2255 89
s 2252
+ 2257 1
= 2258 2175
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2250 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2236 2271
imp 2174 2272
imp 2273 89
imp 2230 2274
imp 2275 89
imp 2276 89
imp 2226 2277
imp 2278 89
= 237 0
imp 2280 1288
= 243 237
imp 2282 89
all 2283
imp 2284 89
= 7 237
imp 2286 89
all 2287
imp 2288 89
+ 2231 1
= 2290 2232
imp 2291 89
imp 2289 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2285 2297
imp 2298 89
imp 2281 2299
imp 2300 89
= 238 2232
imp 2302 89
all 2303
imp 2304 89
= 238 2252
imp 2306 89
all 2307
imp 2308 89
imp 2280 1290
+ 2251 1
= 2311 2252
imp 2312 89
imp 2289 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2285 2318
imp 2319 89
imp 2310 2320
imp 2321 89
imp 2169 1288
= 2232 0
imp 2324 1288
= 243 2252
imp 2326 89
all 2327
imp 2328 89
imp 1208 2190
all 2330
all 2331
imp 2332 1324
imp 2333 89
imp 2334 89
imp 269 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
* 237 399
+ 2344 270
= 8 2345
imp 2346 89
all 2347
imp 2348 89
s 2345
+ 2350 1
= 2351 2175
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
imp 2358 89
imp 2343 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2329 2364
imp 2174 2365
imp 2366 89
imp 2325 2367
imp 2368 89
imp 2369 89
imp 2323 2370
imp 2371 89
imp 1290 191
= 1340 2175
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 1339 2378
imp 2379 89
imp 2380 89
imp 2204 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 539 2386
imp 2174 2387
imp 2388 89
imp 2373 2389
imp 2390 89
imp 2391 89
imp 2170 2392
imp 2393 89
= 17 2149
imp 2394 2395
imp 2372 2396
imp 2322 2397
imp 2309 2398
imp 2174 2399
= 238 2345
imp 2401 89
all 2402
imp 2403 89
imp 2280 1771
+ 2344 1
= 2406 2345
imp 2407 89
imp 2289 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2285 2413
imp 2414 89
imp 2405 2415
imp 2416 89
= 2252 0
imp 2418 253
= 243 2345
imp 2420 89
all 2421
imp 2422 89
* 237 270
+ 2424 689
= 8 2425
imp 2426 89
all 2427
imp 2428 89
s 2425
+ 2430 1
= 2431 2175
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 89
imp 2250 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2423 2444
imp 2174 2445
imp 2446 89
imp 2419 2447
imp 2448 89
imp 2449 89
imp 2226 2450
imp 2451 89
imp 1771 191
= 2031 2175
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2030 2458
imp 2459 89
imp 2460 89
imp 2204 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 1269 2466
imp 2174 2467
imp 2468 89
imp 2453 2469
imp 2470 89
imp 2471 89
imp 2170 2472
imp 2473 89
imp 2474 2150
imp 2452 2475
imp 2417 2476
imp 2404 2477
imp 2174 2478
all 2479
= 238 2425
imp 2481 89
all 2482
imp 2483 89
= 2290 2425
imp 2485 89
imp 2289 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2285 2491
imp 2492 89
imp 2281 2493
imp 2494 89
= 2345 0
imp 2496 253
= 243 2425
imp 2498 89
all 2499
imp 2500 89
* 237 689
+ 2502 290
= 8 2503
imp 2504 89
all 2505
imp 2506 89
s 2503
+ 2508 1
= 2509 2175
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 89
imp 2250 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2501 2522
imp 2174 2523
imp 2524 89
imp 2497 2525
imp 2526 89
imp 2527 89
imp 2226 2528
imp 2529 89
imp 2225 2150
imp 2530 2531
imp 2495 2532
imp 2484 2533
imp 2174 2534
all 2535
all 2536
= 238 127
imp 2538 89
all 2539
imp 2540 89
= 2290 127
imp 2542 89
imp 2289 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2285 2548
imp 2549 89
imp 2281 2550
imp 2551 89
imp 2250 2381
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 539 2557
imp 2174 2558
imp 2559 89
imp 2085 2560
imp 2561 89
imp 2562 89
imp 2226 2563
imp 2564 89
imp 2565 2531
imp 2552 2566
imp 2541 2567
imp 2174 2568
all 2569
all 2570
all 2571
hyp
spec 2159 237 2573
spec 2572 2228 2574
spec 2537 17 2575
spec 2480 5 2576
spec 2400 1 2577
spec 92 237 2573
mp 2174 2578 2579
* 237 51
+ 2581 1
= 2582 2232
imp 2583 89
all 2584
imp 2585 89
= 238 2581
imp 2587 89
all 2588
imp 2589 89
= 2582 5
imp 2591 89
all 2592
imp 2593 89
= 238 5
imp 2595 89
all 2596
imp 2597 89
imp 2594 2598
imp 2590 2599
imp 108 2598
imp 1657 2601
all 2602
spec 125 237 2573
spec 2603 2581 2604
spec 2600 2228 2605
= 237 2581
= 237 1
imp 2608 2598
spec 110 237 2573
spec 2609 2581 2610
+ 51 51
= 1 2581
= 2581 1
* 2612 51
= 2615 1
* 51 51
+ 2617 2617
= 2618 1
+ 51 2617
= 2620 243
spec 56 51 2573
refl 2620
law 2623
subst 2621 2617 51 2622 2624
+ 1 2617
= 2618 2626
refl 2618
law 2628
subst 2627 2617 51 2622 2629
subst 2619 2620 2612 2625 2630
* 2612 1
+ 55 55
= 2632 2633
+ 51 5
* 2635 1
+ 55 59
= 2636 2637
all 2638
spec 80 51 2573
spec 2639 51 2640
spec 2634 51 2641
subst 2616 2618 2612 2631 2642
= 2581 52
= 1 2612
= 2612 1
+ 51 0
s 2647
= 2648 193
add0 51
law 2650
refl 2648
law 2652
subst 2649 2647 51 2651 2653
addS 51 0
law 2655
subst 2646 2648 237 2654 2656
refl 2612
law 2658
subst 2645 2612 237 2657 2659
refl 2581
law 2661
subst 2644 237 2612 2660 2662
subst 2614 2615 2612 2643 2663
subst 2613 2581 2612 2664 2662
subst 2608 2612 2581 2665 2660
mp 2607 2611 2666
mp 2590 2606 2667
+ 2232 1
= 2669 2232
imp 2670 89
all 2671
imp 2672 89
= 2582 2252
imp 2674 89
all 2675
imp 2676 89
+ 2252 1
= 2678 5
imp 2679 89
all 2680
imp 2681 89
imp 2682 2594
imp 2677 2683
= 2582 17
imp 2685 89
all 2686
imp 2687 89
imp 108 2594
imp 2688 2689
all 2690
spec 125 2581 2573
spec 2691 2228 2692
spec 2684 2228 2693
all 2292
imp 2695 89
= 2582 2231
imp 2697 89
all 2698
imp 2699 89
= 2582 2251
imp 2701 89
all 2702
imp 2703 89
= 2311 5
imp 2705 89
all 2706
imp 2707 89
imp 2708 2594
imp 2704 2709
spec 2691 2227 2692
spec 2710 2228 2711
= 2582 1387
imp 2713 89
all 2714
imp 2715 89
imp 379 2716
imp 2174 2717
+ 2227 1
= 2719 1387
imp 2720 89
all 2721
imp 2722 89
imp 108 2723
imp 2174 2724
all 2725
= 2719 148
imp 2727 89
all 2728
imp 2729 89
imp 108 2730
imp 242 2731
all 2732
all 2733
spec 157 237 2573
spec 2734 237 2735
spec 2726 51 2736
spec 2718 17 2737
mp 2174 2738 2579
= 0 17
imp 2740 89
= 2 112
imp 2742 89
all 2743
imp 2744 89
= 0 1
imp 2746 89
imp 2747 379
imp 97 2748
spec 210 0 2573
spec 2749 17 2750
spec 97 17 2573
mp 2745 2751 2752
refl 0
law 2754
subst 191 0 17 2573 2755
mp 1288 2573 2756
intro 2757
mp 2741 2753 2758
mp 664 2739 2759
mp 2700 2712 2760
+ 2231 0
+ 2762 1
= 2763 2232
imp 2764 89
all 2765
imp 2766 89
= 2290 2762
imp 2768 89
all 2769
imp 2770 89
+ 2251 0
= 2311 2772
imp 2773 89
all 2774
imp 2775 89
+ 2772 1
= 2777 5
imp 2778 89
all 2779
imp 2780 89
imp 2781 2708
imp 2776 2782
= 2406 17
imp 2784 89
all 2785
imp 2786 89
= 2406 5
imp 2788 89
all 2789
imp 2790 89
imp 108 2791
imp 2787 2792
all 2793
+ 2227 0
spec 125 2227 2573
spec 2794 2795 2796
spec 2783 2228 2797
= 2227 2795
= 2231 1
imp 2800 2708
spec 110 2227 2573
spec 2801 2795 2802
+ 17 17
= 1 2762
= 2762 1
+ 2804 0
add0 2804
law 2808
+ 1 0
= 2762 2810
* 2612 17
* 2612 112
= 2813 1
* 51 17
+ 2815 2815
* 51 112
+ 2817 2817
= 2818 1
+ 17 2815
+ 112 2817
= 2821 113
spec 56 17 2573
refl 2820
law 2824
subst 2822 2815 17 2823 2825
+ 1 2817
= 2818 2827
refl 2816
law 2829
subst 2828 2815 17 2823 2830
subst 2819 2820 2804 2826 2831
spec 2634 17 2641
subst 2814 2816 2804 2832 2833
= 2231 1086
refl 2227
law 2836
subst 2835 237 2612 2660 2837
subst 2800 2812 2804 2834 2838
refl 2795
law 2840
subst 2811 2227 2804 2839 2841
subst 2806 2807 2804 2809 2842
subst 2805 2795 2804 2843 2841
subst 2800 2804 2795 2844 2839
mp 2799 2803 2845
mp 2771 2798 2846
= 2777 2252
imp 2848 89
all 2849
imp 2850 89
imp 2682 2781
imp 2851 2852
+ 2344 0
+ 2854 1
= 2855 17
imp 2856 89
all 2857
imp 2858 89
= 2855 5
imp 2860 89
all 2861
imp 2862 89
imp 108 2863
imp 2859 2864
all 2865
spec 125 2795 2573
spec 2866 2228 2867
spec 2853 2228 2868
= 2 127
imp 2870 89
all 2871
imp 2872 89
= 2290 2231
imp 2874 89
all 2875
imp 2876 89
= 2311 2251
imp 2878 89
all 2879
imp 2880 89
+ 2251 5
= 2777 2882
imp 2883 89
all 2884
imp 2885 89
imp 97 2886
imp 2881 2887
= 2406 2344
imp 2889 89
all 2890
imp 2891 89
+ 2344 17
+ 2893 1
+ 2344 5
= 2894 2895
imp 2896 89
all 2897
imp 2898 89
imp 108 2899
imp 2892 2900
all 2901
+ 2424 1
= 2903 112
imp 2904 89
all 2905
imp 2906 89
+ 2424 17
+ 2908 1
= 2909 135
imp 2910 89
all 2911
imp 2912 89
imp 108 2913
imp 2907 2914
all 2915
all 2916
spec 144 2227 2573
spec 2917 2227 2918
spec 2902 0 2919
spec 2888 112 2920
spec 92 2227 2573
mp 2877 2921 2922
spec 97 112 2573
mp 2873 2923 2924
mp 2767 2869 2925
= 2228 2228
= 2232 1
imp 2928 2682
spec 110 2228 2573
spec 2929 2228 2930
refl 2228
law 2932
mp 2927 2931 2933
mp 2673 2926 2934
mp 2767 2847 2935
mp 2696 2761 2936
mp 2586 2694 2937
mp 2673 2938 2934
mp 2586 2668 2939
mp 2305 2580 2940
= 728 237
imp 2942 89
all 2943
imp 2944 89
imp 2927 89
imp 2945 2946
imp 2947 89
imp 2294 2322
+ 1387 1
= 2950 2252
imp 2951 89
imp 2289 2952
imp 2953 89
imp 2280 253
= 2719 2345
imp 2956 89
imp 2289 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2285 2962
imp 2963 89
imp 2955 2964
imp 2965 89
imp 2954 2966
all 2967
= 1454 2345
imp 2969 89
imp 594 2970
imp 2971 89
= 1544 2425
imp 2973 89
imp 1543 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 664 2979
imp 2980 89
imp 1539 2981
imp 2982 89
imp 2972 2983
all 2984
all 2985
spec 2164 2228 2573
spec 2986 237 2987
spec 2968 17 2988
spec 2949 112 2989
= 128 51
imp 2991 89
all 2992
imp 2993 89
imp 1904 89
all 2995
imp 2996 89
= 1340 6
imp 2998 89
all 2999
imp 3000 89
imp 2997 3001
spec 175 112 2573
spec 3002 51 3003
mp 2994 3004 2573
mp 2945 2573 3005
mp 2927 3006 2933
intro 3007
mp 2948 2990 3008
mp 2301 2941 3009
mp 2279 3010 2573
mp 2225 3011 2573
intro 3012
intro 3013
gen 3014
gen 3015
intro 3016
intro 3017
gen 3018
gen 3019
intro 3020
imp 379 2747
spec 189 0 2573
spec 3022 17 3023
= 243 168
imp 3025 89
all 3026
imp 3027 89
imp 186 379
imp 3028 3029
imp 108 379
imp 247 3031
all 3032
spec 125 51 2573
spec 3033 193 3034
spec 3030 17 3035
imp 97 435
spec 175 0 2573
spec 3037 1 3038
spec 97 1 2573
mp 97 3039 3040
mp 435 3036 3041
mp 594 2573 2573
intro 3043
intro 3044
mp 1457 2573 3045
intro 3046
dne 3047
mp 594 3042 3048
mp 664 3024 3049
refl 17
law 3051
subst 1468 17 0 2573 3052
mp 2740 3050 3053
intro 3054
dne 3055
intro 3056
mp 1539 2573 3057
spec 1549 1 2573
mp 1458 3059 2573
intro 3060
intro 3061
mp 1552 3058 3062
intro 3063
intro 3064
gen 3065
gen 3066
gen 3067
gen 3068
mp 2165 3021 3069
intro 3070
imp 664 244
imp 252 89
imp 3072 3073
imp 3074 89
imp 3075 89
all 3076
= 25 127
imp 3078 89
all 3079
imp 3080 89
imp 3081 344
= 128 17
imp 3083 89
all 3084
imp 3085 89
imp 3086 191
imp 3087 89
imp 3082 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
spec 228 5 2573
spec 3093 51 3094
+ 5 51
= 17 3096
= 112 1
= 2635 1
+ 17 51
= 1 3100
= 25 42
spec 15 5 2573
spec 3102 51 3103
refl 3096
law 3105
subst 3101 3096 2635 3104 3106
= 2635 243
imp 1989 2039
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 1269 3113
imp 1958 3114
imp 3115 89
imp 2071 3116
imp 3117 89
imp 3118 89
imp 1954 3119
imp 3120 89
imp 2026 1997
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 539 3126
imp 1958 3127
imp 3128 89
imp 2085 3129
imp 3130 89
imp 3131 89
imp 2011 3132
imp 3133 89
imp 1853 1771
= 7 290
imp 3136 89
all 3137
imp 3138 89
* 689 399
+ 3140 1
= 3141 270
imp 3142 89
imp 3139 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1858 3148
imp 3149 89
imp 3135 3150
imp 3151 89
+ 689 1
= 3153 51
imp 3154 89
all 3155
imp 3156 89
imp 3157 1288
= 238 689
imp 3159 89
all 3160
imp 3161 89
imp 1208 1737
all 3163
all 3164
imp 3165 1324
imp 3166 89
imp 3167 89
imp 269 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 2031 291
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 2030 3181
imp 3182 89
imp 3183 89
imp 3176 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 1269 3189
imp 3162 3190
imp 3191 89
imp 2071 3192
imp 3193 89
imp 3194 89
imp 3158 3195
imp 3196 89
imp 3157 1290
= 169 868
imp 3199 89
all 3200
imp 3201 89
imp 3202 1737
all 3203
all 3204
* 1741 5
s 3206
= 315 3207
imp 3208 89
all 3209
imp 3210 89
* 1 3207
+ 3212 112
= 17 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3211 3218
imp 3219 89
imp 3220 89
imp 3205 3221
imp 3222 89
imp 3223 89
imp 269 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
= 8 689
imp 3233 89
all 3234
imp 3235 89
= 1742 291
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3236 3241
imp 3242 89
imp 3243 89
imp 3232 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 1932 3249
imp 3162 3250
imp 3251 89
imp 1928 3252
imp 3253 89
imp 3254 89
imp 3198 3255
imp 3256 89
imp 539 661
imp 2994 191
imp 3259 89
imp 3258 3260
imp 3261 89
imp 3262 1527
imp 3257 3263
imp 3197 3264
imp 3152 3265
= 689 0
imp 3267 1927
= 243 290
imp 3269 89
all 3270
imp 3271 89
= 7 868
imp 3273 89
all 3274
imp 3275 89
* 290 270
+ 3277 1
= 3278 689
imp 3279 89
imp 3276 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3272 3285
imp 3286 89
imp 3268 3287
imp 3288 89
imp 1794 1290
imp 3202 1816
all 3291
all 3292
imp 3293 3221
imp 3294 89
imp 3295 89
imp 269 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
= 1742 1128
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3236 3309
imp 3310 89
imp 3311 89
imp 3304 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 1932 3317
imp 1799 3318
imp 3319 89
imp 1928 3320
imp 3321 89
imp 3322 89
imp 3290 3323
imp 3324 89
imp 2056 3098
imp 1898 3326
imp 3325 3327
imp 3289 3328
all 3329
= 290 0
imp 3331 1853
= 243 868
imp 3333 89
all 3334
imp 3335 89
= 7 1292
imp 3337 89
all 3338
imp 3339 89
* 868 689
+ 3341 1
= 3342 290
imp 3343 89
imp 3340 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3336 3349
imp 3350 89
imp 3332 3351
imp 3352 89
+ 868 1
= 3354 51
imp 3355 89
all 3356
imp 3357 89
imp 3358 1288
imp 1853 1288
= 238 868
imp 3361 89
all 3362
imp 3363 89
v n14
* 5 3365
s 3366
+ 3367 1
= 3368 296
imp 3369 89
all 3370
imp 3371 89
+ 301 3366
= 127 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 289 3380
imp 1208 3381
all 3382
all 3383
imp 3384 1324
imp 3385 89
imp 3386 89
imp 269 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 1877 1293
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 1876 3400
imp 3401 89
imp 3402 89
imp 3395 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 1858 3408
imp 3364 3409
imp 3410 89
imp 3360 3411
imp 3412 89
imp 3413 89
imp 3359 3414
imp 3415 89
imp 3358 253
imp 3267 253
imp 1055 3381
all 3419
all 3420
imp 3421 1074
imp 3422 89
imp 3423 89
imp 269 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
= 8 868
imp 3433 89
all 3434
imp 3435 89
s 868
+ 3437 1
= 3438 1293
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 89
imp 3432 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3272 3451
imp 3364 3452
imp 3453 89
imp 3418 3454
imp 3455 89
imp 3456 89
imp 3417 3457
imp 3458 89
imp 3459 2057
imp 3416 3460
imp 3353 3461
all 3462
all 3463
= 868 0
imp 3465 1290
= 243 1292
imp 3467 89
all 3468
imp 3469 89
= 7 1959
imp 3471 89
all 3472
imp 3473 89
* 1292 127
+ 3475 1
= 3476 868
imp 3477 89
imp 3474 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3470 3483
imp 3484 89
imp 3466 3485
imp 3486 89
+ 1292 1
= 3488 51
imp 3489 89
all 3490
imp 3491 89
imp 3492 1288
= 238 1292
imp 3494 89
all 3495
imp 3496 89
v n15
* 5 3498
s 3499
+ 3500 1
= 3501 296
imp 3502 89
all 3503
imp 3504 89
+ 301 3499
= 127 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3505 3511
imp 3512 89
imp 289 3513
imp 1208 3514
all 3515
all 3516
imp 3517 1324
imp 3518 89
imp 3519 89
imp 269 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 1340 1960
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 1339 3533
imp 3534 89
imp 3535 89
imp 3528 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 539 3541
imp 3497 3542
imp 3543 89
imp 1291 3544
imp 3545 89
imp 3546 89
imp 3493 3547
imp 3548 89
imp 3492 253
imp 3331 253
imp 1055 3514
all 3552
all 3553
imp 3554 1074
imp 3555 89
imp 3556 89
imp 269 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
= 8 1292
imp 3566 89
all 3567
imp 3568 89
s 1292
+ 3570 1
= 3571 1960
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
imp 3578 89
imp 3565 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3336 3584
imp 3497 3585
imp 3586 89
imp 3551 3587
imp 3588 89
imp 3589 89
imp 3550 3590
imp 3591 89
imp 3592 2057
imp 3549 3593
imp 3487 3594
all 3595
all 3596
all 3597
= 1292 0
imp 3599 1290
= 243 1959
imp 3601 89
all 3602
imp 3603 89
= 7 1721
imp 3605 89
all 3606
imp 3607 89
* 1959 127
+ 3609 1
= 3610 399
imp 3611 89
imp 3608 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3604 3617
imp 3618 89
imp 3600 3619
imp 3620 89
+ 1959 1
= 3622 51
imp 3623 89
all 3624
imp 3625 89
imp 3626 1288
= 238 1959
imp 3628 89
all 3629
imp 3630 89
v n16
* 5 3632
s 3633
+ 3634 1
= 3635 296
imp 3636 89
all 3637
imp 3638 89
+ 301 3633
= 127 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 289 3647
imp 1208 3648
all 3649
all 3650
imp 3651 1324
imp 3652 89
imp 3653 89
imp 269 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 1340 1722
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 1339 3667
imp 3668 89
imp 3669 89
imp 3662 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 539 3675
imp 3631 3676
imp 3677 89
imp 1291 3678
imp 3679 89
imp 3680 89
imp 3627 3681
imp 3682 89
imp 3626 253
imp 1055 3648
all 3685
all 3686
imp 3687 1074
imp 3688 89
imp 3689 89
imp 269 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
= 2031 1722
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 2030 3703
imp 3704 89
imp 3705 89
imp 3698 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 1269 3711
imp 3631 3712
imp 3713 89
imp 2012 3714
imp 3715 89
imp 3716 89
imp 3684 3717
imp 3718 89
imp 3719 2057
imp 3683 3720
imp 3621 3721
all 3722
all 3723
all 3724
all 3725
spec 2065 399 2573
spec 3726 127 3727
spec 3598 112 3728
spec 3464 5 3729
spec 3330 17 3730
spec 3266 1 3731
mp 1949 3732 2573
mp 3134 3733 2573
mp 3121 3734 2573
mp 3075 3735 2573
refl 5
law 3737
subst 1487 5 1 3736 3738
refl 243
law 3740
subst 3108 1 5 3739 3741
subst 3099 2635 3096 3107 3742
= 1 2635
mp 3072 2573 2573
intro 3745
intro 3746
mp 3074 2573 3747
intro 3748
dne 3749
= 1899 399
imp 3751 89
all 3752
imp 3753 89
= 3153 270
imp 3755 89
all 3756
imp 3757 89
imp 3157 191
imp 1927 191
imp 274 1737
all 3761
all 3762
imp 3763 332
imp 3764 89
imp 3765 89
imp 269 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 3244
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 1932 3779
imp 3162 3780
imp 3781 89
imp 3760 3782
imp 3783 89
imp 3784 89
imp 3759 3785
imp 3786 89
imp 3787 379
imp 3758 3788
imp 3162 3789
= 1790 17
imp 3791 89
all 3792
imp 3793 89
imp 1794 191
imp 274 1816
all 3796
all 3797
imp 3798 332
imp 3799 89
imp 3800 89
imp 269 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
= 315 1128
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 347 3814
imp 3815 89
imp 3816 89
imp 3809 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 247 3822
imp 1799 3823
imp 3824 89
imp 254 3825
imp 3826 89
imp 3827 89
imp 3795 3828
imp 3829 89
imp 3830 379
imp 3794 3831
imp 1799 3832
all 3833
spec 1419 399 2573
spec 3834 127 3835
spec 3790 17 3836
mp 1958 3837 2573
mp 3754 3838 2573
mp 3121 3839 2573
mp 664 3750 3840
subst 3744 243 17 3841 3741
subst 3098 243 3096 3743 3842
mp 3097 2573 3843
intro 3844
gen 3845
mp 3077 3095 3846
intro 3847
dne 3848
intro 3849
intro 3850
intro 3851
intro 3852
intro 3853
gen 3854
gen 3855
gen 3856
gen 3857
gen 3858
mp 2160 3071 3859
intro 3860
imp 1383 1308
all 3862
all 3863
= 1877 1388
imp 3865 89
all 3866
imp 3867 89
+ 1393 290
= 17 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
imp 3876 89
imp 3864 3877
imp 3878 89
imp 3879 89
imp 269 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 1383 1975
all 3889
all 3890
= 3438 1388
imp 3892 89
all 3893
imp 3894 89
+ 1393 868
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3903 89
imp 3891 3904
imp 3905 89
imp 3906 89
imp 269 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3232 3184
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 1269 3920
imp 3162 3921
imp 3922 89
imp 1772 3923
imp 3924 89
imp 3925 89
imp 3198 3926
imp 3927 89
imp 1927 1288
imp 3176 3244
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 1932 3934
imp 3162 3935
imp 3936 89
imp 3929 3937
imp 3938 89
imp 3939 89
imp 3158 3940
imp 3941 89
imp 3075 3098
imp 3942 3943
imp 3928 3944
imp 3152 3945
imp 3915 3946
imp 1383 1737
all 3948
all 3949
= 3571 1388
imp 3951 89
all 3952
imp 3953 89
+ 1393 1292
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3954 3960
imp 3961 89
imp 3962 89
imp 3950 3963
imp 3964 89
imp 3965 89
imp 269 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 1794 1771
imp 1927 1771
imp 1720 1816
all 3977
all 3978
= 315 1745
imp 3980 89
all 3981
imp 3982 89
+ 1750 112
= 17 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3983 3989
imp 3990 89
imp 3991 89
imp 3979 3992
imp 3993 89
imp 3994 89
imp 269 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 3312
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 1932 4008
imp 1799 4009
imp 4010 89
imp 3976 4011
imp 4012 89
imp 4013 89
imp 3975 4014
imp 4015 89
= 127 1
imp 2056 4017
imp 1898 4018
imp 4016 4019
imp 3289 4020
imp 3974 4021
all 4022
imp 1383 1816
all 4024
all 4025
s 1959
+ 4027 1
= 4028 1388
imp 4029 89
all 4030
imp 4031 89
+ 1393 1959
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
imp 4040 89
imp 4026 4041
imp 4042 89
imp 4043 89
imp 269 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 3462
all 4053
all 4054
imp 1383 3381
all 4056
all 4057
s 1721
+ 4059 1
= 4060 1388
imp 4061 89
all 4062
imp 4063 89
+ 1393 1721
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
imp 4072 89
imp 4058 4073
imp 4074 89
imp 4075 89
imp 269 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 3595
all 4085
all 4086
all 4087
imp 1383 3514
all 4089
all 4090
= 1742 1388
imp 4092 89
all 4093
imp 4094 89
+ 1393 689
= 17 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
imp 4095 4101
imp 4102 89
imp 4103 89
imp 4091 4104
imp 4105 89
imp 4106 89
imp 269 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
= 1778 1292
imp 4116 89
imp 1776 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 1269 4122
imp 4123 89
imp 1772 4124
imp 4125 89
imp 3465 253
= 8 1959
imp 4128 89
all 4129
imp 4130 89
= 4028 1722
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4131 4136
imp 4137 89
imp 4138 89
imp 3698 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 3470 4144
imp 3631 4145
imp 4146 89
imp 4127 4147
imp 4148 89
imp 4149 89
imp 3684 4150
imp 4151 89
imp 4152 2057
imp 3683 4153
imp 4126 4154
imp 4115 4155
all 4156
all 4157
all 4158
all 4159
imp 1720 3648
all 4161
all 4162
imp 4163 1759
imp 4164 89
imp 4165 89
imp 269 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
= 1778 1959
imp 4175 89
imp 1776 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 1269 4181
imp 4182 89
imp 1772 4183
imp 4184 89
+ 1721 1
= 4186 51
imp 4187 89
all 4188
imp 4189 89
imp 4190 1288
= 238 1721
imp 4192 89
all 4193
imp 4194 89
v n17
* 5 4196
s 4197
+ 4198 1
= 4199 296
imp 4200 89
all 4201
imp 4202 89
+ 301 4197
= 127 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 289 4211
imp 1208 4212
all 4213
all 4214
imp 4215 1324
imp 4216 89
imp 4217 89
imp 269 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
= 1340 1801
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 1339 4231
imp 4232 89
imp 4233 89
imp 4226 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 539 4239
imp 4195 4240
imp 4241 89
imp 1291 4242
imp 4243 89
imp 4244 89
imp 4191 4245
imp 4246 89
imp 4190 253
imp 3599 253
imp 1055 4212
all 4250
all 4251
imp 4252 1074
imp 4253 89
imp 4254 89
imp 269 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
= 8 1721
imp 4264 89
all 4265
imp 4266 89
= 4060 1801
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4267 4272
imp 4273 89
imp 4274 89
imp 4263 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 3604 4280
imp 4195 4281
imp 4282 89
imp 4249 4283
imp 4284 89
imp 4285 89
imp 4248 4286
imp 4287 89
imp 4288 1914
imp 4247 4289
imp 4185 4290
imp 4174 4291
all 4292
all 4293
all 4294
all 4295
all 4296
imp 1720 4212
all 4298
all 4299
imp 4300 1759
imp 4301 89
imp 4302 89
imp 269 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
+ 1800 1
= 4312 51
imp 4313 89
all 4314
imp 4315 89
imp 4316 1288
= 238 1800
imp 4318 89
all 4319
imp 4320 89
v n18
* 5 4322
s 4323
+ 4324 1
= 4325 296
imp 4326 89
all 4327
imp 4328 89
+ 301 4323
= 127 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 289 4337
imp 1208 4338
all 4339
all 4340
imp 4341 1324
imp 4342 89
imp 4343 89
imp 269 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
= 1340 3366
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 1339 4357
imp 4358 89
imp 4359 89
imp 4352 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 539 4365
imp 4321 4366
imp 4367 89
imp 1291 4368
imp 4369 89
imp 4370 89
imp 4317 4371
imp 4372 89
imp 4316 253
imp 1055 4338
all 4375
all 4376
imp 4377 1074
imp 4378 89
imp 4379 89
imp 269 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
= 1877 3366
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 1876 4393
imp 4394 89
imp 4395 89
imp 4388 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 1858 4401
imp 4321 4402
imp 4403 89
imp 1854 4404
imp 4405 89
imp 4406 89
imp 4374 4407
imp 4408 89
imp 4409 1914
imp 4373 4410
imp 1789 4411
imp 4311 4412
all 4413
all 4414
all 4415
all 4416
all 4417
all 4418
spec 1925 399 2573
spec 4419 127 4420
spec 4297 51 4421
spec 4160 399 4422
spec 4088 112 4423
spec 4055 17 4424
spec 4023 5 4425
spec 3947 1 4426
spec 1413 399 2573
mp 3888 4427 4428
mp 1949 4429 2573
mp 2010 4430 2573
mp 2052 4431 2573
mp 2056 4432 2573
intro 4433
intro 4434
intro 4435
intro 4436
gen 4437
gen 4438
gen 4439
gen 4440
gen 4441
gen 4442
mp 2066 3861 4443
intro 4444
imp 1794 89
imp 1853 89
imp 543 3098
imp 800 4448
spec 214 17 2573
spec 4449 1 4450
imp 1288 89
imp 1830 89
all 4453
imp 274 3381
all 4455
all 4456
imp 4457 332
imp 4458 89
imp 4459 89
imp 269 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
spec 979 689 2573
spec 4471 17 4472
+ 689 127
+ 4474 1
= 4475 112
imp 4476 89
all 4477
imp 4478 89
= 3153 112
imp 4480 89
all 4481
imp 4482 89
+ 270 5
= 4484 17
imp 4483 4485
= 113 689
imp 4487 89
all 4488
imp 4489 89
imp 4490 253
imp 4491 89
imp 4486 4492
imp 4493 89
= 1790 127
imp 4495 89
all 4496
imp 4497 89
+ 689 17
= 4499 112
imp 4498 4500
= 128 290
imp 4502 89
all 4503
imp 4504 89
imp 4505 1288
imp 4506 89
imp 4501 4507
imp 4508 89
+ 290 5
+ 4510 1
= 4511 127
imp 4512 89
all 4513
imp 4514 89
imp 4515 347
imp 4509 4516
= 3354 399
imp 4518 89
all 4519
imp 4520 89
= 4510 127
imp 4521 4522
= 1283 868
imp 4524 89
all 4525
imp 4526 89
imp 4527 253
imp 4528 89
imp 4523 4529
imp 4530 89
+ 868 5
+ 4532 1
= 4533 399
imp 4534 89
all 4535
imp 4536 89
imp 4537 204
imp 4531 4538
all 4539
= 113 270
imp 4541 89
all 4542
imp 4543 89
= 18 399
imp 4544 4545
= 1899 112
imp 4547 89
all 4548
imp 4549 89
imp 4550 253
imp 4551 89
imp 4546 4552
imp 4553 89
= 159 270
imp 4555 89
all 4556
imp 4557 89
imp 4558 204
imp 4554 4559
all 4560
all 4561
spec 1439 17 2573
spec 4562 270 4563
spec 4540 5 4564
spec 4517 112 4565
mp 4494 4566 2573
* 270 5
+ 4568 1
= 4569 290
imp 4570 89
all 4571
imp 4572 89
+ 1959 290
= 169 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 1816
all 4579
all 4580
* 290 112
s 4582
+ 4583 1
+ 868 270
s 4585
* 4586 5
s 4587
= 4584 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 4582
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 89
imp 4581 4602
imp 4603 89
imp 4604 89
imp 269 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 3267 1288
imp 3395 3446
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 3272 4619
imp 3364 4620
imp 4621 89
imp 4614 4622
imp 4623 89
imp 4624 89
imp 3359 4625
imp 4626 89
imp 3492 1290
imp 3331 1290
imp 3202 3514
all 4630
all 4631
imp 4632 3221
imp 4633 89
imp 4634 89
imp 269 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 3579
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 3336 4648
imp 3497 4649
imp 4650 89
imp 4629 4651
imp 4652 89
imp 4653 89
imp 4628 4654
imp 4655 89
+ 1721 868
= 169 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 3381
all 4662
all 4663
+ 1292 689
s 4665
* 4666 5
s 4667
= 315 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 112
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
imp 4681 89
imp 4664 4682
imp 4683 89
imp 4684 89
imp 269 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
+ 290 399
+ 4694 1
= 4695 127
imp 4696 89
all 4697
imp 4698 89
imp 3436 4699
imp 4693 4700
imp 4656 4701
imp 3497 4702
* 399 1
imp 3626 1771
imp 3465 1771
imp 4163 3992
imp 4707 89
imp 4708 89
imp 269 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 4139
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 3470 4722
imp 3631 4723
imp 4724 89
imp 4706 4725
imp 4726 89
imp 4727 89
imp 4705 4728
imp 4729 89
imp 274 3514
all 4731
all 4732
imp 4733 332
imp 4734 89
imp 4735 89
imp 269 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
= 25 399
imp 4745 89
all 4746
imp 4747 89
imp 3569 4748
imp 4744 4749
imp 4730 4750
imp 3631 4751
all 4752
+ 270 112
imp 3599 1288
imp 4226 4275
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 3604 4760
imp 4195 4761
imp 4762 89
imp 4755 4763
imp 4764 89
imp 4765 89
imp 4191 4766
imp 4767 89
imp 274 3648
all 4769
all 4770
imp 4771 332
imp 4772 89
imp 4773 89
imp 269 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4131 219
imp 4782 4783
imp 4768 4784
imp 4195 4785
all 4786
all 4787
imp 274 4212
all 4789
all 4790
imp 4791 332
imp 4792 89
imp 4793 89
imp 269 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 1445
imp 4373 4803
imp 4321 4804
all 4805
all 4806
all 4807
spec 1452 290 2573
spec 4808 689 4809
spec 4788 17 4810
spec 4753 4754 4811
spec 4703 4704 4812
mp 3364 4813 2573
mp 4627 4814 2573
imp 3202 3381
all 4816
all 4817
imp 4818 3221
imp 4819 89
imp 4820 89
imp 269 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
* 868 112
s 4830
+ 4831 1
= 4832 4668
imp 4833 89
all 4834
imp 4835 89
+ 4673 4830
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 89
imp 4664 4845
imp 4846 89
imp 4847 89
imp 269 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4829 4856
+ 1800 270
= 169 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 3514
all 4863
all 4864
* 1292 112
s 4866
+ 4867 1
+ 1959 127
s 4869
* 4870 5
s 4871
= 4868 4872
imp 4873 89
all 4874
imp 4875 89
* 1 4872
+ 4877 4866
= 17 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
imp 4885 89
imp 4865 4886
imp 4887 89
imp 4888 89
imp 269 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4744 4897
all 4898
= 169 1959
imp 4900 89
all 4901
imp 4902 89
imp 4903 1816
all 4904
all 4905
* 3437 5
s 4907
= 1877 4908
imp 4909 89
all 4910
imp 4911 89
* 1 4908
+ 4913 290
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4912 4919
imp 4920 89
imp 4921 89
imp 4906 4922
imp 4923 89
imp 4924 89
imp 269 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
= 169 1721
imp 4934 89
all 4935
imp 4936 89
imp 4937 3381
all 4938
all 4939
* 3570 5
s 4941
= 315 4942
imp 4943 89
all 4944
imp 4945 89
* 1 4942
+ 4947 112
= 17 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4946 4953
imp 4954 89
imp 4955 89
imp 4940 4956
imp 4957 89
imp 4958 89
imp 269 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
+ 3365 270
= 169 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 3648
all 4973
all 4974
+ 1721 127
s 4976
* 4977 5
s 4978
= 1168 4979
imp 4980 89
all 4981
imp 4982 89
* 1 4979
+ 4984 1166
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4983 4990
imp 4991 89
imp 4992 89
imp 4975 4993
imp 4994 89
imp 4995 89
imp 269 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 4782 5004
all 5005
all 5006
imp 4967 5007
imp 1162 4212
all 5009
all 5010
imp 5011 1186
imp 5012 89
imp 5013 89
imp 269 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 4802 5022
all 5023
all 5024
imp 4744 5025
all 5026
spec 1203 290 2573
spec 5027 270 5028
spec 5008 399 5029
mp 4933 5030 2573
spec 4899 112 5031
spec 4857 1 5032
mp 1830 5033 2573
mp 4613 4815 5034
imp 1339 4573
imp 4573 1339
imp 5037 89
imp 5036 5038
* 270 399
+ 5040 1
= 5041 290
imp 5042 89
imp 1936 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 1932 5048
imp 5049 89
imp 3976 5050
imp 5051 89
imp 1853 1927
* 689 270
+ 5054 1
= 5055 868
imp 5056 89
imp 3139 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 1858 5062
imp 5063 89
imp 5053 5064
imp 5065 89
* 689 5
+ 5067 1
= 5068 868
imp 5069 89
all 5070
imp 5071 89
imp 2030 5072
imp 5072 2030
imp 5074 89
imp 5073 5075
imp 5076 89
imp 5066 5077
imp 1858 5078
* 290 17
+ 5080 1
= 5081 1292
imp 5082 89
imp 3276 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 3272 5088
imp 5089 89
imp 3418 5090
imp 5091 89
* 290 5
+ 5093 1
= 5094 1292
imp 5095 89
all 5096
imp 5097 89
imp 204 5098
imp 5098 204
imp 5100 89
imp 5099 5101
imp 5102 89
imp 5092 5103
imp 3272 5104
all 5105
= 1544 1959
imp 5107 89
imp 1543 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 664 5113
imp 5114 89
imp 1539 5115
imp 5116 89
= 1605 1959
imp 5118 89
all 5119
imp 5120 89
imp 204 5121
imp 5121 204
imp 5123 89
imp 5122 5124
imp 5125 89
imp 5117 5126
imp 664 5127
all 5128
all 5129
spec 1619 689 2573
spec 5130 399 5131
spec 5106 127 5132
spec 5079 1 5133
imp 4967 379
imp 4744 379
all 5136
spec 1264 290 2573
imp 2598 379
imp 2285 5139
spec 3033 237 3034
spec 5140 290 5141
spec 102 51 2573
mp 2285 5142 5143
mp 3364 5144 2573
mp 3336 5138 5145
spec 5137 270 5146
spec 5135 399 5147
mp 4933 5148 2573
mp 1932 5134 5149
mp 5052 5150 2573
mp 5036 2573 2573
intro 5152
intro 5153
mp 5039 5151 5154
intro 5155
dne 5156
= 128 127
imp 5158 89
all 5159
imp 5160 89
imp 3358 1290
= 2031 1293
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 2030 5167
imp 5168 89
imp 5169 89
imp 4829 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 1269 5175
imp 3364 5176
imp 5177 89
imp 1772 5178
imp 5179 89
imp 5180 89
imp 5162 5181
imp 5182 89
imp 3492 1771
imp 1720 3514
all 5185
all 5186
imp 5187 3992
imp 5188 89
imp 5189 89
imp 269 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
= 1742 1960
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 3236 5203
imp 5204 89
imp 5205 89
imp 5198 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 1932 5211
imp 3497 5212
imp 5213 89
imp 3976 5214
imp 5215 89
imp 5216 89
imp 5184 5217
imp 5218 89
= 1283 399
imp 5220 89
all 5221
imp 5222 89
imp 4829 2030
imp 5223 5224
imp 5219 5225
imp 1932 5226
imp 3626 1927
imp 4903 3648
all 5229
all 5230
= 315 4908
imp 5232 89
all 5233
imp 5234 89
+ 4913 112
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 5231 5244
imp 5245 89
imp 5246 89
imp 269 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
= 1877 1722
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 1876 5260
imp 5261 89
imp 5262 89
imp 5255 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 1858 5268
imp 3631 5269
imp 5270 89
imp 5053 5271
imp 5272 89
imp 5273 89
imp 5228 5274
imp 5275 89
imp 4744 3236
imp 1909 5277
imp 5276 5278
imp 1858 5279
all 5280
= 3438 1801
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 3436 5286
imp 5287 89
imp 5288 89
imp 4226 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 3272 5294
imp 4195 5295
imp 5296 89
imp 4614 5297
imp 5298 89
imp 5299 89
imp 4191 5300
imp 5301 89
imp 4782 1876
imp 219 5303
imp 5302 5304
imp 3272 5305
all 5306
all 5307
imp 4802 543
imp 219 5309
imp 4373 5310
imp 539 5311
all 5312
all 5313
all 5314
spec 1645 290 2573
spec 5315 127 5316
spec 5308 112 5317
spec 5281 112 5318
spec 5227 1 5319
= 0 127
imp 5321 89
= 2 399
imp 5323 89
all 5324
imp 5325 89
spec 2749 127 2750
spec 97 127 2573
mp 5326 5327 5328
imp 1652 1290
= 243 1293
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 1634 5335
imp 5336 89
imp 5337 89
imp 4829 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 1661 5343
imp 3364 5344
imp 5345 89
imp 5330 5346
imp 5347 89
imp 5348 89
imp 5162 5349
imp 5350 89
imp 3492 191
= 243 1960
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 1634 5357
imp 5358 89
imp 5359 89
imp 4744 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 1661 5365
imp 3497 5366
imp 5367 89
imp 1653 5368
imp 5369 89
imp 5370 89
imp 5352 5371
imp 5372 89
imp 5373 191
spec 1685 290 2573
spec 5374 112 5375
imp 191 1771
= 169 1960
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 204 5382
imp 5383 89
imp 5384 89
imp 5198 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 379 5390
imp 3497 5391
imp 5392 89
imp 5377 5393
imp 5394 89
imp 5395 89
imp 5184 5396
imp 5397 89
subst 5398 127 0 2573 2573
mp 5351 5376 5399
mp 1290 2573 5400
intro 5401
subst 191 0 127 2573 2755
mp 1771 5402 5403
intro 5404
mp 5322 5329 5405
mp 1269 5320 5406
mp 5183 5407 2573
spec 92 112 2573
mp 5161 5408 5409
mp 1830 5410 2573
mp 1339 5157 5411
mp 4573 5035 5412
mp 4479 4567 5413
mp 3086 2573 5414
intro 5415
gen 5416
mp 4454 4473 5417
intro 5418
dne 5419
mp 121 2573 5420
intro 5421
subst 204 0 17 3053 3040
mp 121 2573 5423
intro 5424
mp 4452 5422 5425
intro 5426
dne 5427
mp 121 4451 5428
imp 3809 89
all 5430
spec 4471 1 4472
= 113 399
imp 5433 89
all 5434
imp 5435 89
imp 2030 5436
imp 3432 5437
imp 5219 5438
imp 3497 5439
imp 3236 1909
imp 4744 5441
imp 5276 5442
imp 3631 5443
all 5444
imp 1876 219
imp 4782 5446
imp 5302 5447
imp 4195 5448
all 5449
all 5450
spec 4808 127 4809
spec 5451 112 5452
spec 5445 5 5453
spec 5440 1 5454
mp 3364 5455 2573
mp 5183 5456 2573
mp 3809 5457 2573
mp 5037 2573 2573
intro 5459
intro 5460
mp 5039 5151 5461
intro 5462
dne 5463
= 4584 1060
imp 5465 89
all 5466
imp 5467 89
+ 1065 4582
= 17 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5476 89
imp 1861 5477
imp 5478 89
imp 5479 89
imp 269 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
= 113 112
imp 5489 89
all 5490
imp 5491 89
imp 3395 3436
imp 5161 5493
imp 4656 5494
imp 3336 5495
imp 4744 3569
imp 4748 5497
imp 4730 5498
imp 3470 5499
all 5500
imp 4782 4131
imp 219 5502
imp 4768 5503
imp 3604 5504
all 5505
all 5506
spec 5315 689 5316
spec 5507 17 5508
spec 5501 17 5509
spec 5496 4704 5510
= 0 689
imp 5512 89
= 2 290
imp 5514 89
all 5515
imp 5516 89
spec 2749 689 2750
spec 97 689 2573
mp 5517 5518 5519
subst 191 0 689 2573 2755
mp 3267 2573 5521
intro 5522
mp 5513 5520 5523
mp 3272 5511 5524
mp 4627 5525 2573
spec 92 17 2573
mp 5492 5526 5527
imp 682 3381
all 5529
all 5530
* 868 127
s 5532
+ 5533 1
* 314 5
s 5535
= 5534 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 5532
= 17 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
imp 5549 89
imp 5531 5550
imp 5551 89
imp 5552 89
imp 269 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
mp 4486 2573 2573
intro 5562
intro 5563
mp 4493 2573 5564
intro 5565
dne 5566
imp 4490 89
imp 800 89
imp 5569 543
spec 206 17 2573
spec 5570 270 5571
mp 4491 2573 2573
intro 5573
intro 5574
mp 4493 2573 5575
intro 5576
dne 5577
mp 4490 5578 2573
mp 253 2573 5579
intro 5580
mp 5568 5572 5581
mp 4483 5567 5582
+ 1721 689
= 169 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 3381
all 5589
all 5590
+ 1292 399
s 5592
* 5593 5
s 5594
= 4832 5595
imp 5596 89
all 5597
imp 5598 89
* 1 5595
+ 5600 4830
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 89
imp 5591 5609
imp 5610 89
imp 5611 89
imp 269 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 3432 5620
spec 4899 5 5031
spec 5621 1 5622
mp 3809 5623 2573
subst 5561 4484 17 5583 5624
mp 5488 5528 5625
mp 4573 5464 5626
mp 1339 5458 5627
mp 3081 2573 5628
intro 5629
gen 5630
mp 5431 5432 5631
intro 5632
dne 5633
mp 347 2573 5634
intro 5635
= 1 5
refl 1
law 5638
subst 5637 1 0 2573 5639
subst 543 0 1 5640 2752
mp 347 2573 5641
intro 5642
mp 192 5636 5643
intro 5644
dne 5645
mp 347 5429 5646
intro 5647
= 3354 5
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5653 3276
spec 235 689 2573
spec 5654 51 5655
mp 4446 5656 2573
mp 1799 5648 5657
mp 1527 2573 5658
intro 5659
mp 1910 2573 2573
intro 5661
intro 5662
mp 1912 2573 5663
intro 5664
dne 5665
imp 1652 253
= 243 1128
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 1634 5672
imp 5673 89
imp 5674 89
imp 1872 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 1661 5680
imp 1799 5681
imp 5682 89
imp 5667 5683
imp 5684 89
imp 5685 89
imp 1852 5686
imp 5687 89
imp 3358 191
imp 4468 5338
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 1661 5694
imp 3364 5695
imp 5696 89
imp 1653 5697
imp 5698 89
imp 5699 89
imp 5689 5700
imp 5701 89
imp 5702 191
spec 1685 689 2573
spec 5703 5 5704
imp 191 1288
= 169 1293
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 204 5711
imp 5712 89
imp 5713 89
imp 3395 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 379 5719
imp 3364 5720
imp 5721 89
imp 5706 5722
imp 5723 89
imp 5724 89
imp 3359 5725
imp 5726 89
subst 5727 270 0 2573 2573
mp 5688 5705 5728
subst 1487 5 0 5729 3738
spec 97 399 2573
subst 3236 0 5 5730 5731
mp 1909 5666 5732
subst 5637 1 0 5733 5639
imp 1652 1288
imp 1830 5675
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 1661 5740
imp 1799 5741
imp 5742 89
imp 5735 5743
imp 5744 89
imp 5745 89
imp 1795 5746
imp 5747 89
spec 5703 17 5704
imp 191 1290
imp 4829 5714
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 379 5755
imp 3364 5756
imp 5757 89
imp 5750 5758
imp 5759 89
imp 5760 89
imp 5162 5761
imp 5762 89
= 1778 0
imp 5764 89
imp 1776 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 1269 5770
imp 5771 89
imp 1772 5772
imp 5773 89
= 4569 0
imp 5775 89
imp 1936 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 1932 5781
imp 5782 89
imp 3760 5783
imp 5784 89
imp 5785 191
spec 1715 127 2573
spec 5786 112 5787
= 5041 5
imp 5789 89
imp 1936 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 1932 5795
imp 5796 89
imp 3976 5797
imp 5798 89
subst 5799 270 0 2573 2573
mp 5774 5788 5800
subst 5763 112 0 5801 2573
mp 5748 5749 5802
subst 3098 0 1 5734 5803
mp 1527 2573 5804
intro 5805
mp 4447 5660 5806
intro 5807
dne 5808
mp 1527 2573 5809
intro 5810
imp 3267 191
imp 4468 3446
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 3272 5817
imp 3364 5818
imp 5819 89
imp 5812 5820
imp 5821 89
imp 5822 89
imp 5689 5823
imp 5824 89
imp 5825 191
imp 3358 5826
= 315 1960
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 347 5832
imp 5833 89
imp 5834 89
imp 4744 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 247 5840
imp 3497 5841
imp 5842 89
imp 254 5843
imp 5844 89
imp 5845 89
imp 5352 5846
imp 5847 89
imp 5848 191
imp 3492 5849
all 5850
spec 1640 689 2573
spec 5851 270 5852
spec 5827 5 5853
mp 1794 5854 2573
mp 1898 5855 2573
subst 1487 5 0 5856 3738
subst 3236 0 5 5857 5731
mp 1909 5666 5858
subst 5637 1 0 5859 5639
imp 4468 5170
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 1269 5865
imp 3364 5866
imp 5867 89
imp 2453 5868
imp 5869 89
imp 5870 89
imp 5689 5871
imp 5872 89
imp 5873 191
imp 3358 5874
spec 5851 112 5852
spec 5875 17 5876
mp 1794 5877 2573
mp 1851 5878 2573
subst 3098 0 1 5860 5879
mp 1527 2573 5880
intro 5881
mp 4446 5811 5882
intro 5883
dne 5884
intro 5885
intro 5886
intro 5887
intro 5888
intro 5889
gen 5890
gen 5891
gen 5892
gen 5893
gen 5894
gen 5895
gen 5896
gen 5897
mp 1926 4445 5898
intro 5899
imp 253 1652
* 17 0
+ 5902 1
= 5903 0
imp 5904 89
imp 594 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 247 5910
imp 5911 89
imp 5901 5912
imp 5913 89
= 1544 0
imp 5915 89
imp 1543 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 664 5921
imp 5922 89
imp 1539 5923
imp 5924 89
= 1605 0
imp 5926 89
imp 1543 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 664 5932
imp 5933 89
imp 1687 5934
imp 5935 89
imp 5936 104
imp 5925 5937
= 147 0
imp 5939 89
imp 1519 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 539 5945
imp 5946 89
imp 2085 5947
imp 5948 89
= 1521 0
imp 5950 89
imp 1519 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 539 5956
imp 5957 89
imp 2373 5958
imp 5959 89
imp 5960 104
imp 5949 5961
all 5962
all 5938
all 5964
spec 1701 0 2573
spec 5965 5 5966
spec 5963 1 5967
spec 5938 0 5968
mp 1713 5969 2573
intro 2755
mp 5901 2573 5971
* 5 0
+ 5973 0
= 5974 0
imp 5975 89
imp 247 5976
imp 5977 89
spec 5908 0 2573
mp 247 2573 2573
+ 5902 0
= 5981 1
+ 0 0
add0 0
law 5984
= 5981 2810
mul0 5
law 5987
refl 5974
law 5989
subst 5986 5973 0 5988 5990
subst 5982 5983 0 5985 5991
mp 5975 5980 5992
intro 5993
mp 5978 5979 5994
intro 5995
intro 5996
mp 5911 5972 5997
intro 5998
mp 5914 5970 5999
intro 6000
gen 6001
gen 6002
mp 1716 5900 6003
intro 6004
mp 1552 2573 2573
intro 6006
intro 6007
mp 1554 2573 6008
intro 6009
dne 6010
mp 664 6011 2759
= 147 399
imp 6013 89
imp 1519 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 539 6019
imp 6020 89
imp 2085 6021
mp 6020 2573 2573
intro 6023
intro 6024
mp 6022 2573 6025
intro 6026
dne 6027
= 0 112
imp 6029 89
spec 2749 112 2750
mp 2873 6031 2924
subst 191 0 112 2573 2755
mp 1290 2573 6033
intro 6034
mp 6030 6032 6035
mp 539 6028 6036
= 112 17
imp 6038 187
+ 1510 5
= 6040 399
imp 6041 89
imp 682 6042
imp 6043 89
= 315 270
imp 6045 89
all 6046
imp 6047 89
+ 1777 17
= 6049 270
imp 6050 89
imp 6048 6051
imp 6052 89
= 2072 270
imp 6054 89
imp 1776 6055
imp 6056 89
= 127 112
imp 6058 1528
imp 6059 89
imp 6057 6060
imp 6053 6061
= 728 689
imp 6063 89
all 6064
imp 6065 89
+ 5040 112
= 6067 689
imp 6068 89
imp 6066 6069
imp 6070 89
= 4569 689
imp 6072 89
imp 1936 6073
imp 6074 89
= 399 5
imp 3098 89
imp 6076 6077
imp 6078 89
imp 6075 6079
imp 6071 6080
all 6081
= 315 290
imp 6083 89
all 6084
imp 6085 89
+ 5054 17
= 6087 290
imp 6088 89
imp 6086 6089
imp 6090 89
= 5068 290
imp 6092 89
imp 3139 6093
imp 6094 89
= 270 5
imp 6096 1528
imp 6097 89
imp 6095 6098
imp 6091 6099
all 6100
all 6101
= 315 868
imp 6103 89
all 6104
imp 6105 89
+ 4582 17
= 6107 868
imp 6108 89
imp 6106 6109
imp 6110 89
= 5094 868
imp 6112 89
imp 3276 6113
imp 6114 89
imp 6115 1530
imp 6111 6116
all 6117
all 6118
all 6119
= 1511 1292
imp 6121 89
imp 1509 6122
imp 6123 89
= 1521 1292
imp 6125 89
imp 1519 6126
imp 6127 89
imp 6128 1530
imp 6124 6129
all 6130
all 6131
all 6132
all 6133
spec 1537 399 2573
spec 6134 127 6135
spec 6120 112 6136
spec 6102 5 6137
spec 6082 17 6138
spec 6062 1 6139
mp 6044 6140 2573
mp 6016 6141 2573
mp 6038 2573 2573
intro 6143
intro 6144
mp 6039 6142 6145
intro 6146
dne 6147
intro 6148
mp 6013 2573 2573
intro 6150
intro 6151
mp 6015 2573 6152
intro 6153
dne 6154
mp 6013 6149 6155
intro 6156
mp 1519 2573 2573
intro 6158
intro 6159
mp 6015 2573 6160
intro 6161
dne 6162
mp 1519 6157 6163
intro 6164
mp 6016 6165 2573
mp 6038 2573 6166
intro 6167
gen 6168
mp 6018 6037 6169
intro 6170
dne 6171
intro 6172
mp 1545 2573 2573
intro 6174
intro 6175
mp 1547 2573 6176
intro 6177
dne 6178
mp 1545 6173 6179
intro 6180
mp 1543 2573 2573
intro 6182
intro 6183
mp 1547 2573 6184
intro 6185
dne 6186
mp 1543 6181 6187
intro 6188
mp 1548 6189 2573
mp 37 2573 6190
intro 6191
gen 6192
mp 1550 6012 6193
intro 6194
dne 6195
mp 104 2573 6196
intro 6197
mp 1687 2573 2573
intro 6199
intro 6200
mp 1695 2573 6201
intro 6202
dne 6203
mp 1288 6204 2573
subst 5637 1 0 6205 5639
mp 1539 2573 2573
intro 6207
intro 6208
mp 1554 2573 6209
intro 6210
dne 6211
mp 1288 6212 2573
subst 1527 0 1 6206 6213
mp 104 2573 6214
intro 6215
mp 4452 6198 6216
intro 6217
dne 6218
intro 6219
intro 6220
gen 6221
gen 6222
gen 6223
gen 6224
mp 1702 6005 6225
intro 6226
mp 1680 2573 2573
intro 6228
intro 6229
mp 1682 2573 6230
intro 6231
dne 6232
mp 1653 2573 2573
intro 6234
intro 6235
mp 1679 6233 6236
intro 6237
dne 6238
mp 1652 6239 2755
intro 6240
gen 6241
gen 6242
mp 1686 6227 6243
intro 6244
imp 1287 89
imp 1953 1290
imp 3202 1975
all 6248
all 6249
imp 6250 3221
imp 6251 89
imp 6252 89
imp 269 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 2039
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 1269 6266
imp 1958 6267
imp 6268 89
imp 1772 6269
imp 6270 89
imp 6271 89
imp 6247 6272
imp 6273 89
imp 2099 1339
imp 1424 6275
imp 6274 6276
imp 1269 6277
imp 1958 6278
imp 3157 1771
imp 1740 3992
imp 6281 89
imp 6282 89
imp 269 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 3244
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 1932 6296
imp 3162 6297
imp 6298 89
imp 3976 6299
imp 6300 89
imp 6301 89
imp 6280 6302
imp 6303 89
imp 274 1975
all 6305
all 6306
imp 6307 332
imp 6308 89
imp 6309 89
imp 269 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 2030
imp 4748 6319
imp 6304 6320
imp 1932 6321
imp 3162 6322
all 6323
imp 1830 1885
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 1858 6329
imp 1799 6330
imp 6331 89
imp 3360 6332
imp 6333 89
imp 6334 89
imp 1795 6335
imp 6336 89
imp 3774 3236
imp 219 6338
imp 6337 6339
imp 1858 6340
imp 1799 6341
all 6342
all 6343
= 1340 1293
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 1339 6349
imp 6350 89
imp 6351 89
imp 3395 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 539 6357
imp 3364 6358
imp 6359 89
imp 1291 6360
imp 6361 89
imp 6362 89
imp 3359 6363
imp 6364 89
imp 3809 543
imp 219 6366
imp 6365 6367
imp 539 6368
imp 3364 6369
all 6370
all 6371
all 6372
spec 1629 127 2573
spec 6373 112 6374
spec 6344 17 6375
spec 6324 5 6376
spec 6279 1 6377
= 1899 5
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6383 1776
spec 235 127 2573
spec 6384 51 6385
mp 6246 6386 2573
mp 1282 6378 6387
mp 539 6388 2573
mp 1361 6389 2573
mp 219 6390 2573
mp 1157 6391 2573
mp 543 2573 6392
intro 6393
imp 398 1143
all 6395
all 6396
imp 6397 1012
imp 6398 89
imp 6399 89
imp 269 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 398 1308
all 6409
all 6410
imp 6411 1012
imp 6412 89
imp 6413 89
imp 269 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 1024
spec 1026 127 2573
spec 6423 1 6424
imp 682 1308
all 6426
all 6427
= 728 5536
imp 6429 89
all 6430
imp 6431 89
+ 5541 127
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 89
imp 6428 6441
imp 6442 89
imp 6443 89
imp 269 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
= 25 0
imp 6453 89
all 6454
imp 6455 89
spec 1635 5 2573
imp 1953 191
imp 6318 2039
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 1269 6463
imp 1958 6464
imp 6465 89
imp 2453 6466
imp 6467 89
imp 6468 89
imp 6458 6469
imp 6470 89
imp 6471 191
imp 1953 6472
= 315 291
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 347 6478
imp 6479 89
imp 6480 89
imp 3774 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 247 6486
imp 3162 6487
imp 6488 89
imp 254 6489
imp 6490 89
imp 6491 89
imp 3759 6492
imp 6493 89
imp 6494 191
imp 3157 6495
all 6496
spec 1640 127 2573
spec 6497 112 6498
spec 6473 17 6499
mp 1287 6500 2573
mp 1361 6501 2573
subst 121 17 0 6502 2573
mp 6456 6457 6503
subst 6452 5 0 6504 2573
mp 6408 6425 6505
subst 5637 1 51 6506 5639
subst 1339 51 1 6507 2573
mp 543 2573 6508
intro 6509
mp 6246 6394 6510
intro 6511
dne 6512
intro 6513
intro 6514
intro 6515
intro 6516
gen 6517
gen 6518
gen 6519
gen 6520
gen 6521
mp 1646 6245 6522
intro 6523
mp 252 2573 2573
intro 6525
intro 6526
mp 368 2573 6527
intro 6528
dne 6529
mp 251 6530 2573
intro 6531
intro 6532
gen 6533
gen 6534
gen 6535
mp 1641 6524 6536
intro 6537
spec 214 1 2573
spec 213 0 6539
mp 1634 6540 2573
mp 97 6541 3040
intro 6542
gen 6543
mp 1636 6538 6544
intro 6545
imp 6471 6463
imp 1269 6547
imp 1958 6548
imp 6494 6486
imp 247 6550
imp 3162 6551
all 6552
spec 374 127 2573
spec 6553 112 6554
spec 6549 17 6555
mp 1282 6556 2573
mp 539 6557 2573
mp 1361 6558 2573
imp 108 800
imp 3086 6560
all 6561
spec 125 5 2573
spec 6562 1 6563
spec 123 127 6564
imp 2088 1110
imp 6566 89
imp 6567 89
imp 269 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
= 128 399
imp 6577 89
all 6578
imp 6579 89
= 1340 1213
imp 6581 89
all 6582
imp 6583 89
+ 1218 399
= 17 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
imp 6592 89
imp 1978 6593
imp 6594 89
imp 6595 89
imp 269 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6261 121
imp 6604 6605
imp 6580 6606
imp 1858 6607
= 1283 270
imp 6609 89
all 6610
imp 6611 89
= 728 3207
imp 6613 89
all 6614
imp 6615 89
+ 3212 127
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6616 6622
imp 6623 89
imp 6624 89
imp 3205 6625
imp 6626 89
imp 6627 89
imp 269 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6291 108
imp 6636 6637
imp 6612 6638
imp 3272 6639
all 6640
= 728 1745
imp 6642 89
all 6643
imp 6644 89
+ 1750 127
= 17 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
imp 6653 89
imp 3979 6654
imp 6655 89
imp 6656 89
imp 269 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 1872 108
imp 6665 6666
imp 4550 6667
imp 3336 6668
all 6669
all 6670
imp 3384 1227
imp 6672 89
imp 6673 89
imp 269 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 3432 108
imp 6682 6683
imp 132 6684
imp 3470 6685
all 6686
all 6687
all 6688
spec 1277 399 2573
spec 6689 17 6690
spec 6671 112 6691
spec 6641 5 6692
spec 6608 1 6693
spec 5140 399 5141
mp 2285 6695 5143
mp 1958 6696 2573
mp 1932 6694 6697
mp 1424 6698 2573
mp 6576 6699 2573
mp 1335 6700 2573
mp 108 6565 6701
mp 1339 6702 2573
intro 6703
mp 1344 2573 2573
intro 6705
intro 6706
mp 1346 2573 6707
intro 6708
dne 6709
mp 1344 6704 6710
intro 6711
mp 1339 2573 2573
intro 6713
intro 6714
mp 1346 2573 6715
intro 6716
dne 6717
mp 1339 6712 6718
intro 6719
mp 1347 2573 2573
intro 6721
intro 6722
mp 1349 2573 6723
intro 6724
dne 6725
mp 1347 6720 6726
intro 6727
mp 1335 2573 2573
intro 6729
intro 6730
mp 1349 2573 6731
intro 6732
dne 6733
mp 1335 6728 6734
intro 6735
mp 1350 6736 2573
mp 4748 2573 6737
intro 6738
gen 6739
mp 1352 6559 6740
intro 6741
dne 6742
intro 6743
intro 6744
intro 6745
intro 6746
intro 6747
gen 6748
gen 6749
gen 6750
gen 6751
gen 6752
mp 1630 6546 6753
intro 6754
all 1546
imp 6756 89
= 1605 528
imp 6758 89
all 6759
imp 6760 89
= 147 1510
imp 6762 89
all 6763
imp 6764 89
+ 1510 1
= 6766 5
imp 6767 89
all 6768
imp 6769 89
= 147 5
imp 6771 89
all 6772
imp 6773 89
imp 6770 6774
imp 6765 6775
= 2072 17
imp 6777 89
all 6778
imp 6779 89
= 2072 5
imp 6781 89
all 6782
imp 6783 89
imp 108 6784
imp 6780 6785
all 6786
spec 125 70 2573
spec 6787 69 6788
spec 6776 112 6789
= 147 1520
imp 6791 89
all 6792
imp 6793 89
imp 108 6794
imp 5161 6795
* 399 17
+ 6797 1
* 399 5
= 6798 6799
imp 6800 89
all 6801
imp 6802 89
imp 108 6803
imp 5223 6804
all 6805
* 270 17
+ 6807 1
= 6808 148
imp 6809 89
all 6810
imp 6811 89
imp 108 6812
imp 4550 6813
all 6814
all 6815
spec 157 17 2573
spec 6816 17 6817
spec 6806 1 6818
spec 6796 5 6819
mp 5492 6820 5527
mp 204 6821 2573
mp 6761 6790 6822
imp 1525 89
all 6824
imp 6825 89
imp 539 6826
imp 6827 89
imp 2373 6828
imp 6829 89
all 1523
imp 6831 89
imp 6830 6832
= 1454 270
imp 6834 89
imp 594 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 247 6840
imp 6841 89
imp 254 6842
imp 6843 89
all 6835
imp 6845 89
imp 6844 6846
all 6847
spec 1577 112 2573
spec 6848 17 6849
spec 6833 5 6850
mp 1555 6851 2573
mp 6757 6823 6852
intro 6853
mp 1610 2573 6854
= 728 127
imp 6856 89
all 6857
imp 6858 89
spec 181 112 2573
= 728 148
imp 6861 89
all 6862
imp 6863 89
= 1340 146
imp 6865 89
all 6866
imp 6867 89
= 1340 5
imp 6869 89
all 6870
imp 6871 89
imp 6774 6872
imp 6868 6873
= 2031 17
imp 6875 89
all 6876
imp 6877 89
= 2031 5
imp 6879 89
all 6880
imp 6881 89
imp 108 6882
imp 6878 6883
all 6884
spec 125 314 2573
spec 6885 70 6886
spec 6874 112 6887
* 112 168
+ 6889 1
= 6890 148
imp 6891 89
all 6892
imp 6893 89
= 728 6889
imp 6895 89
all 6896
imp 6897 89
* 127 314
= 1340 6899
imp 6900 89
all 6901
imp 6902 89
+ 6899 1
= 6904 5
imp 6905 89
all 6906
imp 6907 89
imp 6908 6872
imp 6903 6909
spec 6885 1595 6886
spec 6910 70 6911
* 127 6
= 1340 6913
imp 6914 89
all 6915
imp 6916 89
imp 6830 6917
imp 539 6918
= 2031 1595
imp 6920 89
all 6921
imp 6922 89
imp 6844 6923
imp 247 6924
all 6925
spec 1603 112 2573
spec 6926 17 6927
spec 6919 5 6928
mp 664 6929 2573
mp 1555 6930 2573
mp 6898 6912 6931
= 315 5
imp 6933 89
all 6934
imp 6935 89
= 6904 1520
imp 6937 89
all 6938
imp 6939 89
imp 6936 6940
imp 5161 6941
spec 6806 6 6818
spec 6942 1 6943
mp 5492 6944 5527
imp 204 89
spec 235 1 2573
spec 234 5 6947
mp 6946 6948 2573
mp 186 6945 6949
mp 6894 6932 6950
mp 6864 6888 6951
mp 1609 6952 2573
mp 6859 6860 6953
intro 6954
dne 6955
intro 6956
mp 1611 6855 6957
intro 6958
intro 6959
intro 6960
gen 6961
gen 6962
gen 6963
gen 6964
mp 1620 6755 6965
intro 6966
mp 1569 2573 2573
intro 6968
intro 6969
mp 1571 2573 6970
intro 6971
dne 6972
mp 247 6973 2573
+ 5 528
s 6975
+ 6976 1
= 6977 6889
imp 6978 89
all 6979
imp 6980 89
= 728 6976
imp 6982 89
all 6983
imp 6984 89
+ 17 1510
s 6986
= 1340 6987
imp 6988 89
all 6989
imp 6990 89
+ 6987 1
= 6992 5
imp 6993 89
all 6994
imp 6995 89
imp 6996 6872
imp 6991 6997
+ 1 69
s 6999
spec 6885 7000 6886
spec 6998 1595 7001
= 314 7000
= 316 1
imp 7004 6872
spec 110 314 2573
spec 7005 7000 7006
= 316 193
= 616 1
* 5 17
+ 1 7010
= 1 6975
= 6975 8
= 445 1086
spec 66 17 2573
spec 7014 5 7015
refl 6999
law 7017
subst 7013 69 7010 7016 7018
subst 7012 6999 7011 7019 7018
+ 7010 1
* 17 112
+ 7022 1
+ 1 7022
= 7023 7024
spec 15 7010 2573
spec 7025 1 7026
= 616 13
refl 1454
law 7029
subst 7028 69 7010 7016 7030
subst 7009 7021 7011 7027 7031
subst 7009 7011 6999 7020 7032
= 1 616
subst 7034 1454 112 2573 7030
subst 4017 1454 6999 7033 7035
refl 314
law 7037
subst 7008 112 6999 7036 7038
mp 7003 7007 7039
mp 6985 7002 7040
+ 112 528
+ 7042 1
= 7043 6889
imp 7044 89
all 7045
imp 7046 89
= 6977 7042
imp 7048 89
all 7049
imp 7050 89
+ 127 1510
= 6992 7052
imp 7053 89
all 7054
imp 7055 89
+ 7052 1
= 7057 5
imp 7058 89
all 7059
imp 7060 89
imp 7061 6996
imp 7056 7062
+ 112 1777
s 7064
+ 7065 1
= 7066 17
imp 7067 89
all 7068
imp 7069 89
= 7066 5
imp 7071 89
all 7072
imp 7073 89
imp 108 7074
imp 7070 7075
all 7076
+ 17 69
spec 125 7000 2573
spec 7077 7078 7079
spec 7063 1595 7080
= 1544 528
imp 7082 89
all 7083
imp 7084 89
= 169 127
imp 7086 89
all 7087
imp 7088 89
+ 127 5
= 6992 7090
imp 7091 89
all 7092
imp 7093 89
imp 6770 7094
imp 7089 7095
+ 112 17
s 7097
+ 7098 1
= 7099 646
imp 7100 89
all 7101
imp 7102 89
imp 108 7103
imp 1509 7104
all 7105
spec 1593 1 2573
spec 1592 17 7107
spec 7106 69 7108
spec 7096 69 7109
mp 594 7110 2573
spec 92 69 2573
mp 7085 7111 7112
mp 7051 7081 7113
= 7078 1595
= 7042 1
imp 7116 7061
spec 110 7078 2573
spec 7117 1595 7118
+ 7010 17
= 1 6889
= 6889 1
* 17 2635
+ 51 17
* 112 7124
= 7125 1
+ 17 7010
+ 1 112
= 113 7128
spec 15 17 2573
spec 7129 7010 7130
* 17 51
+ 7132 69
* 112 51
+ 7134 528
= 7135 1
= 7042 113
refl 7078
law 7138
subst 7137 69 7010 7016 7139
+ 1 528
= 7135 7141
spec 53 17 2573
refl 7133
law 7144
subst 7142 7132 17 7143 7145
subst 7136 7078 7127 7140 7146
* 112 243
+ 7134 445
= 7148 7149
* 127 8
* 127 1
+ 1520 7152
= 7151 7153
all 7154
spec 74 17 2573
spec 7155 51 7156
spec 7150 5 7157
subst 7126 7133 7127 7147 7158
subst 7126 7127 7120 7131 7159
= 6889 445
= 168 1
= 3100 1
+ 5 0
s 7164
+ 17 0
s 7166
= 7167 193
add0 5
law 7169
refl 7165
law 7171
subst 7168 7164 5 7170 7172
addS 5 0
law 7174
subst 7163 7165 6 7173 7175
subst 3101 3096 6 7176 3106
subst 7162 3096 2635 3104 7177
refl 1595
law 7179
subst 7161 6 2635 7178 7180
subst 7122 7123 7120 7160 7181
subst 7121 1595 7120 7182 7180
subst 7116 7127 7120 7131 7140
subst 7116 7120 1595 7183 7184
mp 7115 7119 7185
mp 7047 7114 7186
mp 6981 7041 7187
intro 7188
mp 1455 2573 2573
intro 7190
intro 7191
mp 1457 2573 7192
intro 7193
dne 7194
mp 1455 7189 7195
intro 7196
mp 594 7197 3048
intro 7198
mp 1458 7199 2573
mp 6898 2573 7200
intro 7201
gen 7202
mp 1460 6974 7203
intro 7204
dne 7205
intro 7206
intro 7207
gen 7208
gen 7209
gen 7210
mp 1604 6967 7211
intro 7212
+ 316 17
+ 7214 1
= 7215 135
imp 7216 89
all 7217
imp 7218 89
= 1584 7214
imp 7220 89
all 7221
imp 7222 89
+ 399 112
s 7224
+ 7225 1
+ 729 112
= 7226 7227
imp 7228 89
all 7229
imp 7230 89
+ 7227 1
= 7232 5
imp 7233 89
all 7234
imp 7235 89
= 7226 5
imp 7237 89
all 7238
imp 7239 89
imp 7236 7240
imp 7231 7241
+ 1170 1
= 7243 17
imp 7244 89
all 7245
imp 7246 89
= 7243 5
imp 7248 89
all 7249
imp 7250 89
imp 108 7251
imp 7247 7252
all 7253
+ 314 5
s 135
spec 125 7256 2573
spec 7254 7255 7257
spec 7242 25 7258
= 7256 7255
= 1583 1
imp 7261 7240
spec 110 7256 2573
spec 7262 7255 7263
= 1 7214
s 128
= 728 7266
spec 11 112 2573
spec 7267 5 7268
refl 7255
law 7270
subst 7265 7255 7256 7269 7271
mp 7260 7264 7272
mp 7223 7259 7273
= 1340 127
imp 7275 89
all 7276
imp 7277 89
= 7232 7090
imp 7279 89
all 7280
imp 7281 89
imp 121 7282
imp 7278 7283
= 2031 399
imp 7285 89
all 7286
imp 7287 89
+ 933 17
+ 7289 1
= 7290 646
imp 7291 89
all 7292
imp 7293 89
imp 108 7294
imp 7288 7295
all 7296
= 1742 112
imp 7298 89
all 7299
imp 7300 89
+ 1741 17
+ 7302 1
= 7303 135
imp 7304 89
all 7305
imp 7306 89
imp 108 7307
imp 7301 7308
all 7309
all 7310
spec 144 314 2573
spec 7311 17 7312
spec 7297 5 7313
spec 7284 1 7314
mp 1582 7315 2573
mp 108 7316 2573
mp 7219 7274 7317
intro 7318
intro 7319
gen 7320
gen 7321
gen 7322
gen 7323
mp 1594 7213 7324
intro 7325
imp 1481 89
all 7327
= 1 127
imp 253 7329
= 1489 399
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 233 7335
imp 7336 89
imp 247 7337
imp 7338 89
imp 7330 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
spec 1504 17 2573
spec 7344 5 7345
spec 1546 1 2573
= 6766 399
imp 7348 89
imp 1519 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 539 7354
imp 7355 89
imp 1291 7356
imp 7357 89
imp 1290 7329
+ 7152 5
= 7360 399
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 1543 7365
imp 7366 89
imp 539 7367
imp 7368 89
imp 7359 7369
imp 7370 89
imp 7371 1545
imp 7358 7372
= 6798 270
imp 7374 89
imp 1776 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 1269 7380
imp 7381 89
imp 2012 7382
imp 7383 89
= 1 399
imp 1771 7385
+ 4704 5
= 7387 270
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 1519 7392
imp 7393 89
imp 1269 7394
imp 7395 89
imp 7386 7396
imp 7397 89
imp 7398 1522
imp 7384 7399
all 7400
= 1544 689
imp 7402 89
imp 1543 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 664 7408
imp 7409 89
imp 1539 7410
imp 7411 89
= 1 270
imp 1288 7413
= 1470 689
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 594 7419
imp 7420 89
imp 664 7421
imp 7422 89
imp 7414 7423
imp 7424 89
imp 7425 6834
imp 7412 7426
all 7427
all 7428
spec 1567 112 2573
spec 7429 17 7430
spec 7401 5 7431
spec 7373 1 7432
mp 1555 7433 2573
mp 1481 7434 2573
mp 1455 7347 7435
intro 7436
mp 6757 2573 7437
intro 7438
gen 7439
mp 7328 7346 7440
intro 7441
dne 7442
intro 7443
gen 7444
gen 7445
gen 7446
mp 1578 7326 7447
intro 7448
imp 7371 1548
imp 7358 7450
imp 539 7451
imp 7398 1525
imp 7384 7453
imp 1269 7454
all 7455
imp 7425 6837
imp 7412 7457
imp 664 7458
all 7459
all 7460
spec 1561 112 2573
spec 7461 17 7462
spec 7456 5 7463
spec 7452 1 7464
mp 664 7465 2759
mp 1555 7466 2573
mp 1481 7467 2573
mp 1457 7468 7192
intro 7469
dne 7470
mp 1455 2573 7471
intro 7472
mp 1469 2573 2573
intro 7474
intro 7475
mp 1480 2573 7476
intro 7477
dne 7478
mp 1288 7479 2573
spec 3 1 2573
= 528 1
* 0 5
spec 49 5 2573
* 1 17
= 528 7485
refl 69
law 7487
subst 7486 17 0 2573 7488
subst 7482 7483 0 7484 7489
subst 7028 69 0 7490 7030
subst 7009 2 1 7481 7491
subst 7009 1 112 7480 7492
mp 1455 2573 7493
intro 7494
mp 4452 7473 7495
intro 7496
dne 7497
intro 7498
intro 7499
gen 7500
gen 7501
gen 7502
gen 7503
mp 1568 7449 7504
intro 7505
mp 664 6011 2573
= 616 127
imp 7508 89
imp 7089 7509
imp 7510 89
+ 7152 17
= 7512 399
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7089 7517
imp 7518 89
imp 1509 7514
imp 7520 89
= 1778 270
imp 7522 89
imp 1776 7523
imp 7524 89
= 5 17
imp 7526 89
imp 3098 7527
+ 6799 1
= 7529 270
imp 7530 89
imp 1776 7531
imp 7532 89
= 127 5
imp 7534 1528
imp 7535 89
imp 7533 7536
imp 6053 7537
spec 6082 1 6138
spec 7538 17 7539
mp 6044 7540 2573
mp 7521 7541 2573
mp 7526 2573 2573
intro 7543
intro 7544
mp 7528 7542 7545
intro 7546
dne 7547
subst 7525 5 17 7548 2573
intro 7549
mp 1509 2573 2573
mp 7513 7551 2573
intro 7552
mp 7521 7550 7553
mp 1515 2573 7554
intro 7555
gen 7556
mp 7515 2573 7557
intro 7558
dne 7559
intro 7560
mp 7516 2573 2573
intro 7562
intro 7563
mp 7518 2573 7564
intro 7565
dne 7566
mp 7516 7561 7567
intro 7568
mp 7089 2573 2573
intro 7570
intro 7571
mp 7518 2573 7572
intro 7573
dne 7574
mp 7089 7569 7575
intro 7576
= 5 127
imp 1290 7578
imp 539 7519
imp 7580 89
imp 7579 7581
mp 7580 2573 2573
intro 7583
intro 7584
mp 7582 2573 7585
intro 7586
dne 7587
mp 539 7588 2573
mp 7519 7577 7589
intro 7590
mp 1545 7591 6179
intro 7592
mp 1543 7593 6187
intro 7594
mp 1548 7595 2573
mp 7511 2573 7596
intro 7597
gen 7598
mp 1550 7507 7599
intro 7600
dne 7601
intro 7602
intro 7603
intro 7604
gen 7605
gen 7606
gen 7607
gen 7608
mp 1562 7506 7609
intro 7610
= 399 193
imp 7612 89
all 7613
spec 517 127 2573
= 243 314
imp 7616 89
all 7617
imp 7618 89
= 243 316
imp 7620 89
all 7621
imp 7622 89
imp 1369 379
imp 7623 7624
spec 3033 168 3034
spec 7625 127 7626
spec 3037 17 3038
mp 2745 7628 2752
mp 7619 7627 7629
intro 7551
intro 7631
mp 1514 2573 7632
intro 7633
dne 7634
mp 1509 7630 7635
mp 1269 7615 7636
= 127 17
imp 1526 89
imp 7638 7639
imp 7640 89
= 728 6
imp 7642 89
all 7643
imp 7644 89
* 193 127
+ 7646 112
= 7647 270
imp 7648 89
imp 7645 7649
imp 7650 89
* 193 17
+ 7652 5
= 7653 270
imp 7654 89
imp 173 7655
imp 7656 89
= 1283 112
imp 7658 89
all 7659
imp 7660 89
= 399 1
imp 2030 7662
imp 6382 7663
spec 214 127 2573
spec 7664 17 7665
= 315 168
imp 7667 89
all 7668
imp 7669 89
* 6 112
+ 7671 17
= 7672 689
+ 58 127
= 7674 689
imp 7675 543
imp 7673 7676
imp 7670 7677
= 728 314
imp 7679 89
all 7680
imp 7681 89
* 168 5
+ 7683 112
= 7684 290
* 168 1
+ 7686 399
= 7687 290
imp 7688 204
imp 7685 7689
imp 7682 7690
all 7691
= 1340 316
imp 7693 89
all 7694
imp 7695 89
+ 5535 127
= 7697 868
= 752 868
imp 7699 204
imp 7698 7700
imp 7696 7701
all 7702
all 7703
= 734 1292
= 737 1292
imp 7706 204
imp 7705 7707
imp 733 7708
all 7709
all 7710
all 7711
= 734 1959
= 737 1959
imp 7714 204
imp 7713 7715
imp 733 7716
all 7717
all 7718
all 7719
all 7720
spec 746 270 2573
spec 7721 1 7722
spec 7712 5 7723
spec 7704 112 7724
spec 7692 17 7725
spec 7678 127 7726
mp 173 7727 2573
mp 7654 7728 2573
mp 7648 7729 2573
mp 7661 7666 7730
= 1340 168
imp 7732 89
all 7733
imp 7734 89
* 6 399
+ 7736 127
= 7737 689
+ 58 17
= 7739 689
imp 7740 2030
imp 7738 7741
imp 7735 7742
= 2031 314
imp 7744 89
all 7745
imp 7746 89
+ 7683 399
= 7748 290
+ 7686 112
= 7750 290
imp 7751 204
imp 7749 7752
imp 7747 7753
all 7754
= 1742 316
imp 7756 89
all 7757
imp 7758 89
+ 5535 270
= 7760 868
imp 7761 7700
imp 7759 7762
all 7763
all 7764
spec 7712 112 7723
spec 7765 5 7766
spec 7755 127 7767
spec 7743 17 7768
mp 7645 7769 2573
mp 7648 7770 2573
mp 7654 7771 2573
mp 5436 7731 7772
mp 7638 2573 7773
+ 7646 5
= 7647 7775
+ 1 127
= 7777 42
imp 7778 7638
+ 1 399
= 7780 13
imp 7781 6076
all 7782
spec 46 112 2573
spec 7783 5 7784
spec 7779 7646 7785
= 7737 1
= 689 1
= 7672 7739
refl 127
law 7790
subst 7385 127 17 7773 7791
refl 7653
law 7793
subst 7789 17 127 7792 7794
= 1 7672
subst 7796 7653 270 2573 7794
subst 7788 7653 7775 7795 7797
subst 7787 270 7775 7798 2573
mp 7776 7786 7799
mp 1526 7774 7800
intro 7801
intro 7802
mp 7654 2573 2573
intro 7804
intro 7805
mp 7656 2573 7806
intro 7807
dne 7808
mp 7654 7803 7809
intro 7810
mp 173 2573 2573
intro 7812
intro 7813
mp 7656 2573 7814
intro 7815
dne 7816
mp 173 7811 7817
intro 7818
+ 1086 17
= 7820 689
imp 7821 89
imp 6936 7822
imp 7823 89
subst 7824 399 193 2573 2573
mp 7657 7819 7825
intro 7826
mp 7648 2573 2573
intro 7828
intro 7829
mp 7650 2573 7830
intro 7831
dne 7832
mp 7648 7827 7833
intro 7834
mp 7645 2573 2573
intro 7836
intro 7837
mp 7650 2573 7838
intro 7839
dne 7840
mp 7645 7835 7841
intro 7842
* 1 399
+ 7844 127
= 7845 689
imp 7846 89
imp 6872 7847
imp 7848 89
subst 7849 399 193 2573 2573
mp 7651 7843 7850
mp 7641 2573 7851
intro 7852
gen 7853
mp 7614 7637 7854
intro 7855
dne 7856
intro 7857
intro 7858
gen 7859
gen 7860
gen 7861
gen 7862
gen 7863
gen 7864
mp 1538 7611 7865
intro 7866
= 1454 127
imp 7868 89
imp 594 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 379 7877
spec 1466 5 2573
spec 7878 1 7879
spec 2749 1 2750
mp 97 7881 3040
subst 191 0 1 2573 2755
mp 191 2573 7883
intro 7884
mp 2747 7882 7885
mp 379 7880 7886
imp 7328 89
imp 7371 89
all 7889
imp 7890 89
spec 7889 1 2573
imp 1548 7371
imp 1525 7398
all 7894
imp 6837 7425
all 7896
all 7897
spec 1485 112 2573
spec 7898 17 7899
spec 7895 5 7900
spec 7893 1 7901
mp 1458 7902 2573
mp 1481 7892 7903
intro 7904
mp 7891 2573 7905
intro 7906
gen 7907
mp 1460 2573 7908
intro 7909
dne 7910
mp 7888 2573 7911
intro 7912
gen 7913
mp 1463 7887 7914
intro 7915
dne 7916
mp 1503 2573 7917
intro 7918
= 5 5
imp 191 7920
+ 59 17
= 7922 17
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 186 7927
imp 7928 89
imp 379 7929
imp 7930 89
imp 7921 7931
imp 7932 89
spec 1501 5 2573
intro 3738
mp 7921 2573 7935
spec 3022 1 3023
mp 379 7937 2573
mp 2746 7938 5640
intro 7939
dne 7940
intro 7941
mp 7930 7936 7942
intro 7943
mp 7933 7934 7944
intro 7945
mp 1503 2573 7946
intro 7947
mp 192 7919 7948
intro 7949
dne 7950
gen 7951
gen 7952
mp 1505 7867 7953
intro 7954
mp 1469 2573 3057
mp 594 2573 3048
spec 1472 5 2573
mp 1455 7958 7195
intro 7959
mp 1474 7957 7960
intro 7961
intro 7962
mp 1478 7956 7963
intro 7964
intro 7965
gen 7966
gen 7967
gen 7968
gen 7969
mp 1486 7955 7970
intro 7971
spec 517 1 2573
mp 379 7973 2573
imp 1692 89
all 7975
imp 7976 89
= 1454 399
imp 7978 89
imp 594 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
subst 1487 5 193 2573 3738
= 7 168
imp 7989 89
all 7990
imp 7991 89
+ 7686 5
= 7993 127
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
imp 7992 7998
imp 7999 89
imp 8000 89
all 8001
spec 495 1 2573
spec 494 17 8003
= 7 316
imp 8005 89
all 8006
imp 8007 89
+ 5535 1
= 8009 399
imp 8010 89
imp 8008 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
= 7 729
imp 8020 89
all 8021
imp 8022 89
+ 317 1
= 8024 270
imp 8025 89
imp 8023 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
spec 8032 1 2573
imp 751 7995
imp 8036 89
spec 8014 5 2573
mp 751 2573 2573
mp 7994 8039 2573
intro 8040
mp 8037 8038 8041
intro 8042
mp 8016 8035 8043
intro 8044
mp 8034 2573 8045
intro 8046
gen 8047
mp 7996 2573 8048
intro 8049
dne 8050
intro 8051
mp 7997 2573 2573
intro 8053
intro 8054
mp 7999 2573 8055
intro 8056
dne 8057
mp 7997 8052 8058
intro 8059
mp 7992 2573 2573
intro 8061
intro 8062
mp 7999 2573 8063
intro 8064
dne 8065
mp 7992 8060 8066
intro 8067
mp 8000 8068 2573
mp 8019 2573 8069
intro 8070
gen 8071
mp 8002 8004 8072
intro 8073
dne 8074
subst 7987 193 5 7988 8075
mp 7977 2573 8076
intro 8077
gen 8078
mp 196 7974 8079
intro 8080
dne 8081
intro 8082
gen 8083
gen 8084
mp 1467 7972 8085
intro 8086
imp 1365 89
imp 1369 89
imp 8089 543
spec 1443 17 2573
spec 8090 5 8091
= 1340 17
imp 8093 89
all 8094
imp 8095 89
imp 108 6872
imp 8096 8097
spec 6885 1 6886
spec 8098 112 8099
imp 2099 6872
imp 1582 8101
imp 6274 8102
imp 1269 8103
imp 1958 8104
imp 6318 6882
imp 8096 8106
imp 6304 8107
imp 1932 8108
imp 3162 8109
all 8110
= 1742 5
imp 8112 89
all 8113
imp 8114 89
imp 3774 8115
imp 1365 8116
imp 6337 8117
imp 1858 8118
imp 1799 8119
all 8120
all 8121
imp 3809 1369
imp 1365 8123
imp 6365 8124
imp 539 8125
imp 3364 8126
all 8127
all 8128
all 8129
spec 1378 127 2573
spec 8130 112 8131
spec 8122 17 8132
spec 8111 5 8133
spec 8105 1 8134
mp 1282 8135 2573
spec 3033 1 3034
spec 3032 112 8137
imp 2099 379
imp 6318 379
all 8140
spec 1264 127 2573
spec 5140 127 5141
mp 2285 8143 5143
mp 1282 8144 2573
mp 1269 8142 8145
spec 8141 5 8146
spec 8139 1 8147
mp 1157 8148 2573
mp 379 8138 8149
mp 543 8150 2573
mp 539 8136 8151
mp 1361 8152 2573
mp 1365 8153 2573
mp 1157 8154 2573
mp 1369 8100 8155
mp 543 8156 2573
mp 6859 6860 8157
intro 8158
mp 8088 8092 8159
intro 8160
intro 8161
intro 8162
intro 8163
gen 8164
gen 8165
gen 8166
gen 8167
gen 8168
mp 1453 8087 8169
intro 8170
mp 186 2573 6949
intro 8172
dne 8173
intro 8174
gen 8175
gen 8176
mp 1444 8171 8177
intro 8178
+ 5 112
+ 8180 1
+ 17 112
= 8181 8182
imp 8183 89
all 8184
imp 8185 89
= 19 135
imp 8187 89
all 8188
imp 8189 89
imp 8190 219
spec 166 1 2573
spec 165 5 8192
spec 8191 17 8193
= 159 8182
imp 8195 89
all 8196
imp 8197 89
= 8181 135
imp 8199 89
all 8200
imp 8201 89
+ 17 127
+ 8203 1
= 8204 133
imp 8205 89
all 8206
imp 8207 89
= 134 5
imp 8209 89
all 8210
imp 8211 89
= 8204 5
imp 8213 89
all 8214
imp 8215 89
imp 8212 8216
imp 8208 8217
+ 5 17
+ 112 399
+ 8220 1
= 8221 17
imp 8222 89
all 8223
imp 8224 89
= 8221 5
imp 8226 89
all 8227
imp 8228 89
imp 108 8229
imp 8225 8230
all 8231
spec 125 42 2573
spec 8232 25 8233
spec 8218 8219 8234
= 42 25
= 8180 1
imp 8237 8216
spec 110 42 2573
spec 8238 25 8239
= 1 135
spec 7129 1 7130
refl 25
law 8243
subst 8241 25 42 8242 8244
mp 8236 8240 8245
mp 8202 8235 8246
= 128 8182
imp 8248 89
all 8249
imp 8250 89
= 134 399
imp 8252 89
all 8253
imp 8254 89
imp 2997 8212
imp 8255 8256
+ 7224 1
= 8258 17
imp 8259 89
all 8260
imp 8261 89
= 8258 5
imp 8263 89
all 8264
imp 8265 89
imp 108 8266
imp 8262 8267
all 8268
spec 125 25 2573
spec 8269 112 8270
spec 8257 8219 8271
mp 1434 8272 2573
= 112 8219
imp 4017 2997
spec 110 112 2573
spec 8275 8219 8276
spec 7129 5 7130
= 1 7097
mp 1426 2573 2573
intro 8280
intro 8281
mp 1429 2573 8282
intro 8283
dne 8284
= 113 135
imp 8286 89
all 8287
imp 8288 89
= 128 133
imp 8290 89
all 8291
imp 8292 89
imp 8212 800
imp 8293 8294
= 1283 17
imp 8296 89
all 8297
imp 8298 89
imp 108 2997
imp 8299 8300
all 8301
spec 125 17 2573
spec 8302 25 8303
spec 8295 112 8304
= 25 25
spec 8287 1 2573
mp 8306 8307 8244
intro 8308
mp 8289 8305 8309
mp 1434 8310 2573
mp 1424 8285 8311
refl 18
law 8313
subst 8279 18 112 8312 8314
subst 4017 18 8219 8278 8315
mp 8274 8277 8316
mp 8251 8273 8317
mp 8198 8247 8318
mp 8186 8194 8319
intro 8320
intro 8321
gen 8322
gen 8323
gen 8324
gen 8325
mp 1440 8179 8326
intro 8327
imp 1634 89
spec 234 0 6947
= 169 17
imp 8331 89
all 8332
imp 8333 89
spec 181 5 2573
= 315 127
imp 8336 89
all 8337
imp 8338 89
imp 800 6936
imp 8339 8340
= 728 17
imp 8342 89
all 8343
imp 8344 89
imp 108 1369
imp 8345 8346
all 8347
spec 125 6 2573
spec 8348 17 8349
spec 8341 5 8350
imp 1383 918
all 8352
all 8353
= 1340 1388
imp 8355 89
all 8356
imp 8357 89
+ 1393 399
= 17 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 8366 89
imp 8354 8367
imp 8368 89
imp 8369 89
imp 269 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
= 7 51
imp 8379 89
all 8380
imp 8381 89
imp 2994 253
= 728 400
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 543 8388
imp 8389 89
imp 8390 89
imp 1252 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 664 8396
imp 2541 8397
imp 8398 89
imp 1539 8399
imp 8400 89
imp 8401 89
imp 8383 8402
imp 8403 89
imp 1383 310
all 8405
all 8406
imp 8407 1402
imp 8408 89
imp 8409 89
imp 269 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 6936
imp 1383 8419
imp 8404 8420
imp 664 8421
imp 2541 8422
imp 2127 6872
imp 1365 8424
imp 3121 8425
imp 1269 8426
imp 1958 8427
all 8428
all 8429
= 1340 291
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 1339 8435
imp 8436 89
imp 8437 89
imp 3176 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 539 8443
imp 3162 8444
imp 8445 89
imp 1291 8446
imp 8447 89
imp 8448 89
imp 3158 8449
imp 8450 89
imp 6318 1369
imp 1365 8452
imp 8451 8453
imp 539 8454
imp 3162 8455
all 8456
all 8457
all 8458
spec 1378 17 2573
spec 8459 5 8460
spec 8430 1 8461
spec 1375 51 8462
spec 8423 17 8463
mp 242 8464 2573
imp 800 379
imp 539 8466
spec 3033 17 3034
spec 8467 5 8468
spec 5140 17 5141
mp 2285 8470 5143
mp 242 8471 2573
mp 664 8469 8472
mp 117 8473 2573
mp 247 8465 8474
mp 369 8475 2573
spec 175 1 2573
spec 174 0 8477
mp 1634 8478 2573
mp 8382 8476 8479
spec 1413 17 2573
mp 8378 8480 8481
mp 885 8351 8482
mp 117 8483 2573
mp 8334 8335 8484
intro 8485
mp 8329 8330 8486
intro 8487
intro 8488
intro 8489
gen 8490
gen 8491
gen 8492
mp 1420 8328 8493
intro 8494
imp 1383 996
all 8496
all 8497
imp 8498 1402
imp 8499 89
imp 8500 89
imp 269 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
spec 56 1 2573
* 112 127
s 8511
+ 8512 1
= 8513 1388
imp 8514 89
all 8515
imp 8516 89
+ 1393 8511
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 8498 8526
imp 8527 89
imp 8528 89
imp 269 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 1023 8537
spec 974 1 2573
spec 973 0 8539
spec 8538 51 8540
spec 430 1 2573
mp 430 8541 8542
subst 8509 55 1 8510 8543
gen 8544
mp 1414 8495 8545
intro 8546
+ 981 1
= 8548 17
imp 8549 89
all 8550
imp 8551 89
* 17 689
= 2031 8553
imp 8554 89
all 8555
imp 8556 89
+ 8553 1
= 8558 5
imp 8559 89
all 8560
imp 8561 89
imp 8562 6882
imp 8557 8563
= 1742 17
imp 8565 89
all 8566
imp 8567 89
imp 108 8115
imp 8568 8569
all 8570
spec 125 316 2573
spec 8571 7844 8572
spec 8564 5 8573
mp 1344 8574 2573
= 169 1743
imp 8576 89
all 8577
imp 8578 89
imp 8579 1308
all 8580
all 8581
* 112 290
s 8583
+ 8584 1
s 933
* 8586 5
s 8587
= 8585 8588
imp 8589 89
all 8590
imp 8591 89
* 1 8588
+ 8593 8583
= 17 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8592 8599
imp 8600 89
imp 8601 89
imp 8582 8602
imp 8603 89
imp 8604 89
imp 269 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
= 169 3437
imp 8614 89
all 8615
imp 8616 89
imp 8617 1975
all 8618
all 8619
* 127 868
s 8621
+ 8622 1
s 1741
* 8624 5
s 8625
= 8623 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 8621
= 17 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
imp 8639 89
imp 8620 8640
imp 8641 89
imp 8642 89
imp 269 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 1989 8562
imp 8651 8652
imp 7278 8653
imp 1858 8654
= 169 3570
imp 8656 89
all 8657
imp 8658 89
imp 8659 1737
all 8660
all 8661
s 1743
* 8663 5
s 8664
= 728 8665
imp 8666 89
all 8667
imp 8668 89
* 1 8665
+ 8670 127
= 17 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8669 8676
imp 8677 89
imp 8678 89
imp 8662 8679
imp 8680 89
imp 8681 89
imp 269 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 3232 108
imp 8690 8691
imp 7288 8692
imp 3272 8693
all 8694
= 169 4027
imp 8696 89
all 8697
imp 8698 89
imp 8699 1816
all 8700
all 8701
s 3437
* 8703 5
s 8704
= 728 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 127
= 17 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
imp 8718 89
imp 8702 8719
imp 8720 89
imp 8721 89
imp 269 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 6666
imp 7301 8731
imp 3336 8732
all 8733
all 8734
spec 6689 314 6690
spec 8735 17 8736
spec 8695 7844 8737
spec 8655 5 8738
mp 1932 8739 6697
mp 1582 8740 2573
* 112 868
s 8742
+ 8743 1
= 8744 8626
imp 8745 89
all 8746
imp 8747 89
+ 8631 8742
= 17 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 8756 89
imp 8620 8757
imp 8758 89
imp 8759 89
imp 269 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 6261 8768
imp 937 1737
all 8770
all 8771
* 112 1292
s 8773
+ 8774 1
= 8775 946
imp 8776 89
all 8777
imp 8778 89
+ 951 8773
= 17 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8779 8785
imp 8786 89
imp 8787 89
imp 8772 8788
imp 8789 89
imp 8790 89
imp 269 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 3774 8799
all 8800
spec 974 399 2573
spec 8801 112 8802
spec 8769 1 8803
mp 1335 8804 2573
mp 8613 8741 8805
mp 6576 8806 2573
mp 8552 8575 8807
intro 8808
mp 1344 8809 6710
intro 8810
mp 1339 8811 6718
intro 8812
mp 1347 8813 6726
intro 8814
mp 1335 8815 6734
intro 8816
mp 1350 8817 2573
mp 8096 2573 8818
intro 8819
gen 8820
mp 1352 6559 8821
intro 8822
dne 8823
intro 8824
intro 8825
intro 8826
intro 8827
intro 8828
gen 8829
gen 8830
gen 8831
gen 8832
gen 8833
mp 1379 8547 8834
intro 8835
= 445 5
imp 8837 89
all 8838
imp 8839 89
imp 192 121
imp 8840 8841
spec 393 5 2573
spec 8842 1 8843
imp 3202 1308
all 8845
all 8846
= 1340 3207
imp 8848 89
all 8849
imp 8850 89
+ 3212 399
= 17 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8851 8857
imp 8858 89
imp 8859 89
imp 8847 8860
imp 8861 89
imp 8862 89
imp 269 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 1335 8840
imp 8871 8872
imp 2070 8873
imp 1720 1975
all 8875
all 8876
imp 8877 6654
imp 8878 89
imp 8879 89
imp 269 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 6261 390
imp 8888 8889
imp 3754 8890
all 8891
imp 4903 1737
all 8893
all 8894
= 728 4908
imp 8896 89
all 8897
imp 8898 89
+ 4913 127
= 17 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 89
imp 8895 8908
imp 8909 89
imp 8910 89
imp 269 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 1055 1737
all 8920
all 8921
imp 8922 1074
imp 8923 89
imp 8924 89
imp 269 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 390
imp 8919 8934
imp 4483 8935
all 8936
all 8937
imp 1819 1227
imp 8939 89
imp 8940 89
imp 269 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 1872 390
imp 8949 8950
imp 132 8951
all 8952
all 8953
all 8954
spec 1259 127 2573
spec 8955 112 8956
spec 8938 17 8957
spec 8892 5 8958
spec 8874 1 8959
mp 132 8960 2573
mp 1238 8961 2573
mp 1252 8962 2573
mp 390 8844 8963
imp 1335 379
mp 1269 8142 2573
spec 8141 17 8966
spec 8965 1 8967
mp 1252 8968 2573
mp 379 7937 8969
mp 2746 8970 5640
intro 8971
mp 192 8964 8972
intro 8973
intro 8974
intro 8975
intro 8976
gen 8977
gen 8978
gen 8979
gen 8980
gen 8981
mp 1278 8836 8982
intro 8983
imp 1051 379
all 8985
imp 1262 8986
all 8987
imp 1023 379
all 8989
ind 1262
imp 398 918
all 8992
all 8993
imp 8994 1012
imp 8995 89
imp 8996 89
imp 269 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 1024
spec 1026 5 2573
spec 9006 1 9007
mp 1023 9008 2573
subst 5637 1 51 9009 5639
spec 92 51 2573
subst 379 51 1 9010 9011
intro 9012
gen 9013
mp 8990 8991 9014
= 169 1741
imp 9016 89
all 9017
imp 9018 89
imp 9019 310
all 9020
all 9021
s 729
* 9023 5
s 9024
= 315 9025
imp 9026 89
all 9027
imp 9028 89
* 1 9025
+ 9030 112
= 17 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9029 9036
imp 9037 89
imp 9038 89
imp 9022 9039
imp 9040 89
imp 9041 89
imp 269 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 1211 1324
imp 9051 89
imp 9052 89
imp 269 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
* 1 127
= 5 9062
imp 9063 89
imp 9061 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9050 9069
imp 937 1143
all 9071
all 9072
imp 9073 1040
imp 9074 89
imp 9075 89
imp 269 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
= 5 7844
imp 9085 89
imp 2099 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9084 9091
all 9092
spec 1096 17 2573
spec 9093 5 9094
spec 9070 1 9095
mp 1051 9096 2573
mp 1087 2573 2573
intro 9098
intro 9099
mp 1089 2573 9100
intro 9101
dne 9102
subst 1487 5 1086 9103 3738
spec 443 1 2573
spec 442 112 9105
imp 9061 379
spec 9107 1 2573
mp 1085 2573 2573
intro 9109
intro 9110
mp 1089 2573 9111
intro 9112
dne 9113
mp 1085 9108 9114
mp 379 9106 9115
mp 539 9116 2573
subst 379 1086 5 9104 9117
mp 247 2573 9118
intro 9119
gen 9120
mp 1092 9097 9121
intro 9122
dne 9123
intro 9124
gen 9125
intro 9126
gen 9127
mp 8988 9015 9128
intro 9129
gen 9130
mp 1265 8984 9131
intro 9132
imp 6318 89
all 9134
imp 3774 89
all 9136
imp 9137 89
spec 979 399 2573
spec 9138 1 9139
= 7152 112
imp 9141 89
all 9142
imp 9143 89
= 4704 5
imp 9145 89
all 9146
imp 9147 89
imp 6250 8860
imp 9149 89
imp 9150 89
imp 269 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
* 270 112
s 9160
+ 9161 1
= 9162 3207
imp 9163 89
all 9164
imp 9165 89
+ 3212 9160
= 17 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9166 9172
imp 9173 89
imp 9174 89
imp 6250 9175
imp 9176 89
imp 9177 89
imp 269 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
* 689 127
s 9187
+ 9188 1
= 9189 1745
imp 9190 89
all 9191
imp 9192 89
+ 1750 9187
= 17 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9201 89
imp 1740 9202
imp 9203 89
imp 9204 89
imp 269 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
= 1520 1
imp 6291 9214
imp 9213 9215
imp 4906 8908
imp 9217 89
imp 9218 89
imp 269 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 4906 5244
imp 9228 89
imp 9229 89
imp 269 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 104
imp 9227 9239
all 9240
imp 3421 1110
imp 9242 89
imp 9243 89
imp 269 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 3432 104
imp 9252 9253
all 9254
all 9255
spec 1126 270 2573
spec 9256 127 9257
spec 9241 445 9258
spec 9216 17 9259
imp 682 1737
all 9261
all 9262
= 9189 5536
imp 9264 89
all 9265
imp 9266 89
+ 5541 9187
= 17 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9267 9273
imp 9274 89
imp 9275 89
imp 9263 9276
imp 9277 89
imp 9278 89
imp 269 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
+ 1959 689
= 169 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 1737
all 9293
all 9294
* 689 112
s 9296
+ 9297 1
+ 868 399
s 9299
* 9300 5
s 9301
= 9298 9302
imp 9303 89
all 9304
imp 9305 89
* 1 9302
+ 9307 9296
= 17 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 9306 9313
imp 9314 89
imp 9315 89
imp 9295 9316
imp 9317 89
imp 9318 89
imp 269 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 8933 9327
+ 1721 270
= 169 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 1816
all 9334
all 9335
+ 1292 127
s 9337
* 9338 5
s 9339
= 4584 9340
imp 9341 89
all 9342
imp 9343 89
* 1 9340
+ 9345 4582
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9344 9351
imp 9352 89
imp 9353 89
imp 9336 9354
imp 9355 89
imp 9356 89
imp 269 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 3809 9365
all 9366
= 2031 1745
imp 9368 89
all 9369
imp 9370 89
+ 1750 270
= 17 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9371 9377
imp 9378 89
imp 9379 89
imp 8877 9380
imp 9381 89
imp 9382 89
imp 269 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 8895 5244
imp 9392 89
imp 9393 89
imp 269 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 4862 3381
all 9403
all 9404
= 1168 4872
imp 9406 89
all 9407
imp 9408 89
+ 4877 1166
= 17 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9409 9415
imp 9416 89
imp 9417 89
imp 9405 9418
imp 9419 89
imp 9420 89
imp 269 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 4468 9429
all 9430
all 9431
imp 9402 9432
imp 1162 3514
all 9434
all 9435
imp 9436 1186
imp 9437 89
imp 9438 89
imp 269 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 4744 9447
all 9448
all 9449
imp 3809 9450
all 9451
spec 1203 270 2573
spec 9452 399 9453
spec 9433 112 9454
mp 9391 9455 2573
spec 9367 5 9456
spec 9328 1 9457
mp 6318 9458 2573
subst 9287 646 127 2573 9459
mp 9186 9260 9460
mp 9159 9461 2573
= 445 445
= 7152 1520
imp 9464 89
spec 9465 1 2573
refl 445
law 9467
mp 9463 9466 9468
intro 9469
subst 9148 445 17 9462 9470
mp 9144 2573 9471
intro 9472
gen 9473
mp 9135 9140 9474
intro 9475
dne 9476
mp 449 2573 9477
intro 9478
gen 9479
mp 131 2573 9480
intro 9481
dne 9482
intro 9483
intro 9484
intro 9485
gen 9486
gen 9487
gen 9488
gen 9489
gen 9490
mp 1260 9133 9491
intro 9492
+ 290 933
= 169 9494
imp 9495 89
all 9496
imp 9497 89
imp 9498 1143
all 9499
all 9500
+ 270 316
s 9502
* 9503 5
s 9504
= 1168 9505
imp 9506 89
all 9507
imp 9508 89
* 1 9505
+ 9510 1166
= 17 9511
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 9509 9516
imp 9517 89
imp 9518 89
imp 9501 9519
imp 9520 89
imp 9521 89
imp 269 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9084 9530
all 9531
imp 1199 9532
all 9533
imp 398 310
all 9535
all 9536
imp 9537 1012
imp 9538 89
imp 9539 89
imp 269 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
+ 689 0
= 169 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 310
all 9554
all 9555
s 1510
+ 9557 1
+ 399 0
s 9559
* 9560 5
s 9561
= 9558 9562
imp 9563 89
all 9564
imp 9565 89
* 1 9562
+ 9567 1510
= 17 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9566 9573
imp 9574 89
imp 9575 89
imp 9556 9576
imp 9577 89
imp 9578 89
imp 269 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9548 9587
all 9588
ind 1199
+ 290 0
= 169 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 1143
all 9596
all 9597
+ 270 0
s 9599
* 9600 5
s 9601
= 315 9602
imp 9603 89
all 9604
imp 9605 89
* 1 9602
+ 9607 112
= 17 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9606 9613
imp 9614 89
imp 9615 89
imp 9598 9616
imp 9617 89
imp 9618 89
imp 269 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
= 1 69
= 70 17
imp 6408 1024
spec 1026 112 2573
spec 9630 1 9631
mp 9548 9632 2573
subst 5637 1 51 9633 5639
spec 53 5 2573
subst 9629 51 1 9634 9635
refl 59
law 9637
subst 9628 59 5 9636 9638
imp 682 1143
all 9640
all 9641
= 1340 5536
imp 9643 89
all 9644
imp 9645 89
+ 5541 399
= 17 9647
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
imp 9646 9652
imp 9653 89
imp 9654 89
imp 9642 9655
imp 9656 89
imp 9657 89
imp 269 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
+ 112 0
= 1 9667
add0 17
law 9669
refl 7166
law 9671
subst 9668 7166 17 9670 9672
subst 9666 17 7166 9673 2573
subst 9627 5 59 9639 9674
intro 9675
gen 9676
mp 9589 9590 9677
imp 9019 1308
all 9679
all 9680
imp 9681 9039
imp 9682 89
imp 9683 89
imp 269 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
* 1 270
= 5 9693
imp 9694 89
imp 1989 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9692 9700
imp 937 1975
all 9702
all 9703
imp 9704 1040
imp 9705 89
imp 9706 89
imp 269 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
* 1 689
= 5 9716
imp 9717 89
imp 8933 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9715 9723
all 9724
spec 1096 127 2573
spec 9725 5 9726
spec 9701 1 9727
mp 9084 9728 2573
+ 868 1741
= 169 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 1308
all 9735
all 9736
s 1937
+ 9738 1
+ 689 729
s 9740
* 9741 5
s 9742
= 9739 9743
imp 9744 89
all 9745
imp 9746 89
* 1 9743
+ 9748 1937
= 17 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9747 9754
imp 9755 89
imp 9756 89
imp 9737 9757
imp 9758 89
imp 9759 89
imp 269 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
+ 1292 1743
= 169 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 1975
all 9774
all 9775
s 9494
* 9777 5
s 9778
= 315 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 112
= 17 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
imp 9792 89
imp 9776 9793
imp 9794 89
imp 9795 89
imp 269 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
* 445 399
* 1520 270
= 9806 1
* 112 7844
* 127 981
= 9809 7152
subst 1487 5 7844 2573 3738
refl 9808
law 9812
subst 9810 7844 5 9811 9813
* 1 941
= 1 9809
= 9809 1
* 1086 399
* 348 1
* 5 7152
= 9819 9820
spec 86 1 2573
spec 85 112 9822
spec 9821 399 9823
= 9806 9693
= 7152 9062
spec 66 112 2573
spec 9826 1 9827
refl 9805
law 9829
subst 9825 445 1086 9828 9830
= 1 9806
* 1520 1
* 127 59
= 9833 9834
* 6799 1
* 399 59
= 9836 9837
all 9838
spec 86 112 2573
spec 9839 1 9840
spec 9835 399 9841
subst 9832 9805 9808 9842 9830
subst 9817 9805 9818 9831 9843
subst 9817 9818 9815 9824 9844
subst 9816 9808 9815 9845 9813
subst 9807 9818 9815 9824 9831
subst 9807 9815 9808 9846 9847
subst 9807 9808 148 9814 9848
imp 682 1975
all 9850
all 9851
* 9187 868
s 9853
+ 9854 1
= 9855 5536
imp 9856 89
all 9857
imp 9858 89
+ 5541 9853
= 17 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
imp 9867 89
imp 9852 9868
imp 9869 89
imp 9870 89
imp 269 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
+ 127 168
= 7225 1
+ 51 8203
+ 399 314
= 1 9883
= 9883 1
+ 127 7124
+ 51 112
+ 399 9887
= 9888 1
+ 51 133
+ 51 7224
= 9891 243
= 1283 7780
spec 15 127 2573
spec 9893 17 9894
refl 9890
law 9896
subst 9892 133 8203 9895 9897
+ 399 243
+ 51 1283
= 9899 9900
+ 270 8
+ 5 1899
= 9902 9903
all 9904
spec 34 127 2573
spec 9905 51 9906
spec 9901 17 9907
subst 9889 9890 9882 9898 9908
= 9883 1283
= 314 1
spec 7129 51 7130
+ 112 51
= 1 9913
= 9913 1
s 9667
= 9916 193
refl 7167
law 9918
subst 9917 7166 17 9670 9919
addS 17 0
law 9921
subst 9915 7167 168 9920 9922
refl 3100
law 9924
subst 9914 3100 168 9923 9925
subst 9911 3100 7124 9912 9926
refl 9880
law 9928
subst 9910 168 7124 9927 9929
subst 9885 9886 9882 9909 9930
subst 9884 9880 9882 9931 9929
+ 8203 51
+ 8220 51
= 9934 1
+ 51 127
+ 17 9936
+ 112 243
+ 51 113
= 9938 9939
+ 127 8
+ 5 128
= 9941 9942
all 9943
spec 34 17 2573
spec 9944 51 9945
spec 9940 127 9946
+ 127 51
+ 17 9948
+ 399 51
+ 112 9950
= 9951 113
spec 9893 51 9894
refl 9949
law 9954
subst 9952 9948 9936 9953 9955
+ 112 1283
= 8221 9957
+ 7090 1
= 9959 9941
all 9960
spec 23 17 2573
spec 9961 127 9962
spec 9958 51 9963
subst 9935 9949 9937 9956 9964
subst 9935 9937 9882 9947 9965
s 8203
= 1 9934
+ 8203 0
s 9969
+ 8220 0
s 9971
= 9972 193
add0 8203
law 9974
refl 9970
law 9976
subst 9973 9969 8203 9975 9977
addS 8203 0
law 9979
subst 9935 9970 9967 9978 9980
refl 9933
law 9982
subst 9968 9933 9967 9981 9983
= 7225 193
refl 1583
law 9986
subst 9985 133 8203 9895 9987
subst 9881 9967 9933 9984 9988
subst 9881 9933 9882 9966 9989
subst 9881 9882 9880 9932 9990
+ 868 689
= 169 9992
imp 9993 89
all 9994
imp 9995 89
imp 9996 1308
all 9997
all 9998
+ 689 399
s 10000
* 10001 5
s 10002
= 9162 10003
imp 10004 89
all 10005
imp 10006 89
* 1 10003
+ 10008 9160
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10007 10014
imp 10015 89
imp 10016 89
imp 9999 10017
imp 10018 89
imp 10019 89
imp 269 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
+ 1292 290
= 169 10029
imp 10030 89
all 10031
imp 10032 89
imp 10033 1975
all 10034
all 10035
s 1158
* 10037 5
s 10038
= 315 10039
imp 10040 89
all 10041
imp 10042 89
* 1 10039
+ 10044 112
= 17 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10043 10050
imp 10051 89
imp 10052 89
imp 10036 10053
imp 10054 89
imp 10055 89
imp 269 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
s 10029
= 169 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 1975
all 10070
all 10071
s 10037
* 10073 5
s 10074
= 8744 10075
imp 10076 89
all 10077
imp 10078 89
* 1 10075
+ 10080 8742
= 17 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 10079 10086
imp 10087 89
imp 10088 89
imp 10072 10089
imp 10090 89
imp 10091 89
imp 269 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10064 10100
spec 8801 133 8802
spec 10101 445 10102
= 9298 10039
imp 10104 89
all 10105
imp 10106 89
+ 10044 9296
= 17 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10114 89
imp 10115 89
imp 10036 10116
imp 10117 89
imp 10118 89
imp 269 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 1989 10127
spec 10128 1 2573
mp 2099 10129 2573
mp 10028 10103 10130
subst 9879 1583 9880 9991 10131
subst 9804 9805 148 9849 10132
intro 10133
mp 9085 2573 2573
intro 10135
intro 10136
mp 9087 2573 10137
intro 10138
dne 10139
mp 9085 10134 10140
intro 10141
mp 2099 2573 2573
intro 10143
intro 10144
mp 9087 2573 10145
intro 10146
dne 10147
mp 2099 10142 10148
intro 10149
mp 9088 10150 2573
mp 9768 2573 10151
intro 10152
gen 10153
mp 9090 9729 10154
intro 10155
dne 10156
intro 10157
gen 10158
intro 10159
gen 10160
mp 9534 9678 10161
intro 10162
gen 10163
gen 10164
gen 10165
mp 1204 9493 10166
intro 10167
= 728 9025
imp 10169 89
all 10170
imp 10171 89
+ 9030 127
= 17 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10172 10178
imp 10179 89
imp 10180 89
imp 9022 10181
imp 10182 89
imp 10183 89
imp 269 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 9050 104
imp 10192 10193
all 10194
all 10195
imp 1125 10196
all 10197
= 728 256
imp 10199 89
all 10200
imp 10201 89
+ 261 127
= 17 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
imp 10210 89
imp 8994 10211
imp 10212 89
imp 10213 89
imp 269 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 9005 104
imp 10222 10223
all 10224
all 10225
ind 1125
imp 9548 1024
spec 1026 17 2573
spec 10228 1 10229
mp 9005 10230 2573
subst 5637 1 51 10231 5639
spec 10228 5 10229
mp 10222 10233 2573
subst 1527 51 1 10232 10234
intro 10235
intro 10236
gen 10237
gen 10238
mp 10226 10227 10239
= 17 9062
imp 10241 89
imp 9061 10242
imp 10243 89
imp 10244 89
all 10245
imp 8579 1143
all 10247
all 10248
= 315 8588
imp 10250 89
all 10251
imp 10252 89
+ 8593 112
= 17 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10253 10259
imp 10260 89
imp 10261 89
imp 10249 10262
imp 10263 89
imp 10264 89
imp 269 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 8847 3221
imp 10274 89
imp 10275 89
imp 269 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 9086
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10273 10289
imp 937 1308
all 10291
all 10292
imp 10293 1040
imp 10294 89
imp 10295 89
imp 269 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 2026 9695
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10304 10309
all 10310
spec 1096 112 2573
spec 10311 17 10312
spec 10290 5 10313
mp 10192 10314 2573
= 17 7844
imp 10316 89
imp 10284 10317
imp 10318 89
imp 10319 89
all 10320
= 728 8588
imp 10322 89
all 10323
imp 10324 89
+ 8593 127
= 17 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10325 10331
imp 10332 89
imp 10333 89
imp 10249 10334
imp 10335 89
imp 10336 89
imp 269 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 8617 1308
all 10346
all 10347
= 315 8626
imp 10349 89
all 10350
imp 10351 89
+ 8631 112
= 17 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 10352 10358
imp 10359 89
imp 10360 89
imp 10348 10361
imp 10362 89
imp 10363 89
imp 269 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 8877 3992
imp 10373 89
imp 10374 89
imp 269 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 9695
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10372 10388
spec 9725 112 9726
spec 10389 5 10390
mp 10345 10391 2573
* 17 270
= 10393 1
mp 10316 2573 2573
intro 10395
intro 10396
mp 10318 2573 10397
intro 10398
dne 10399
subst 1468 17 7844 10400 3052
= 10393 9693
imp 8847 6625
imp 10403 89
imp 10404 89
imp 269 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
= 1340 1745
imp 10414 89
all 10415
imp 10416 89
+ 1750 399
= 17 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10417 10423
imp 10424 89
imp 10425 89
imp 8877 10426
imp 10427 89
imp 10428 89
imp 269 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10383 1527
imp 10437 10438
imp 9402 104
imp 8919 10440
all 10441
spec 10442 5 2573
spec 10439 1 10443
= 112 400
imp 10445 89
imp 10413 10446
mp 10413 2573 2573
intro 10448
intro 10449
mp 10447 2573 10450
intro 10451
dne 10452
mp 10413 10444 10453
mp 10284 2573 2573
intro 10455
intro 10456
mp 10318 2573 10457
intro 10458
dne 10459
mp 10284 10454 10460
refl 400
law 10462
subst 10402 5 1 10461 10463
subst 10394 7844 17 10401 10464
mp 10445 2573 2573
intro 10466
intro 10467
mp 10447 2573 10468
intro 10469
dne 10470
subst 4017 400 17 10465 10471
mp 6038 2573 10472
intro 10473
gen 10474
mp 10321 10392 10475
intro 10476
dne 10477
mp 37 2573 10478
intro 10479
gen 10480
mp 10246 10315 10481
intro 10482
dne 10483
intro 10484
intro 10485
gen 10486
gen 10487
intro 10488
gen 10489
mp 10198 10240 10490
gen 10491
mp 1127 10168 10492
intro 10493
imp 10246 89
= 112 7844
imp 10496 89
imp 10284 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
* 729 17
s 10503
= 7 10504
imp 10505 89
all 10506
imp 10507 89
* 1 10504
+ 10509 5
= 112 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10508 10515
imp 10516 89
imp 10517 89
all 10518
= 399 282
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 280 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
all 10529
spec 515 5 2573
spec 10530 1 10531
spec 513 112 10532
= 127 9693
imp 10534 89
imp 10383 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
spec 10538 1 2573
= 127 262
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 260 10546
imp 10547 89
= 270 282
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 280 10553
imp 10554 89
= 270 1135
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 1134 10560
imp 10561 89
imp 10555 10562
imp 1208 10563
all 10564
all 10565
= 169 1213
imp 10567 89
all 10568
imp 10569 89
+ 1218 17
= 127 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 10570 10576
imp 10577 89
imp 10578 89
imp 10566 10579
imp 10580 89
imp 10581 89
imp 10548 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
spec 10282 17 2573
s 2815
= 238 10589
imp 10590 89
all 10591
imp 10592 89
* 1 10589
+ 10594 51
= 112 10595
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10593 10600
imp 10601 89
* 294 127
s 10603
= 293 10604
imp 10605 89
all 10606
imp 10607 89
* 1 10604
+ 10609 291
= 399 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10608 10615
imp 10616 89
imp 892 10617
imp 1055 10618
all 10619
all 10620
imp 10621 10518
imp 10622 89
imp 10623 89
imp 10602 10624
imp 10625 89
spec 10585 5 2573
mp 10602 2573 2573
= 315 1743
imp 10629 89
all 10630
imp 10631 89
= 7 555
imp 10633 89
all 10634
imp 10635 89
* 1 555
+ 10637 5
= 270 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10636 10643
imp 10644 89
s 314
* 10646 399
s 10647
= 1130 10648
imp 10649 89
all 10650
imp 10651 89
* 1 10648
+ 10653 1128
= 270 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10652 10659
imp 10660 89
imp 10645 10661
imp 10632 10662
* 294 270
s 10664
= 1295 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 1293
= 689 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
imp 698 10678
imp 8617 10679
all 10680
spec 10681 5 2573
spec 10663 1 10682
= 3153 1741
imp 10684 89
all 10685
imp 10686 89
= 1790 5
imp 10688 89
all 10689
imp 10690 89
imp 10691 6936
imp 6086 10692
spec 8348 270 8349
spec 10693 933 10694
mp 1055 10695 2573
spec 102 270 2573
mp 10687 10696 10697
mp 9019 10683 10698
mp 892 10699 2573
intro 10700
intro 10701
gen 10702
gen 10703
mp 10621 2573 10704
mp 10517 10705 2573
intro 10706
mp 10623 10628 10707
intro 10708
mp 10626 10627 10709
intro 10710
mp 10587 10588 10711
intro 10712
mp 10284 2573 10713
* 9023 17
s 10715
= 983 10716
imp 10717 89
all 10718
imp 10719 89
* 1 10716
+ 10721 981
= 112 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10720 10727
imp 10728 89
= 728 10716
imp 10730 89
all 10731
imp 10732 89
+ 10721 127
= 112 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
* 8586 112
s 10742
= 1340 10743
imp 10744 89
all 10745
imp 10746 89
* 1 10743
+ 10748 399
= 127 10749
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 10747 10754
imp 10755 89
= 7 10743
imp 10757 89
all 10758
imp 10759 89
+ 10748 5
= 127 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 10760 10766
imp 10767 89
imp 10768 4017
imp 10756 10769
* 8624 127
s 10771
= 169 10772
imp 10773 89
all 10774
imp 10775 89
* 1 10772
+ 10777 17
= 399 10778
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 10776 10783
imp 10784 89
= 7 10772
imp 10786 89
all 10787
imp 10788 89
+ 10777 5
= 399 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10789 10795
imp 10796 89
imp 10797 104
imp 10785 10798
all 10799
= 169 555
imp 10801 89
all 10802
imp 10803 89
+ 10637 17
= 270 10805
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10804 10810
imp 10811 89
imp 10645 104
imp 10812 10813
all 10814
all 10815
= 689 633
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 631 10821
imp 10822 89
= 689 782
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 781 10828
imp 10829 89
imp 10830 104
imp 10823 10831
all 10832
all 10833
all 10834
spec 795 17 2573
spec 10835 5 10836
spec 10816 316 10837
spec 10800 112 10838
spec 10770 7844 10839
mp 10741 10840 2573
= 1340 729
imp 10842 89
all 10843
imp 10844 89
= 2031 933
imp 10846 89
all 10847
imp 10848 89
* 933 112
s 10850
= 7 10851
imp 10852 89
all 10853
imp 10854 89
* 1 10851
+ 10856 5
= 127 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10855 10862
imp 10863 89
= 905 10743
imp 10865 89
all 10866
imp 10867 89
+ 10748 903
= 127 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10868 10874
imp 10875 89
imp 10864 10876
imp 10849 10877
imp 9019 10618
all 10879
spec 10880 127 2573
spec 10878 1 10881
spec 92 316 2573
mp 10845 10882 10883
mp 10517 10884 2573
mp 10729 10841 10885
mp 10496 10714 10886
intro 10887
mp 10499 10541 10888
intro 10889
mp 10540 2573 10890
intro 10891
gen 10892
mp 10519 10533 10893
intro 10894
dne 10895
intro 10896
mp 1039 2573 2573
intro 10898
intro 10899
mp 1041 2573 10900
intro 10901
dne 10902
mp 1039 10897 10903
intro 10904
mp 940 2573 2573
intro 10906
intro 10907
mp 1041 2573 10908
intro 10909
dne 10910
mp 940 10905 10911
intro 10912
mp 1042 2573 2573
intro 10914
intro 10915
mp 1044 2573 10916
intro 10917
dne 10918
mp 1042 10913 10919
intro 10920
mp 269 2573 2573
intro 10922
intro 10923
mp 1044 2573 10924
intro 10925
dne 10926
mp 269 10921 10927
intro 10928
mp 1045 10929 2573
mp 10502 2573 10930
intro 10931
gen 10932
mp 1047 2573 10933
intro 10934
dne 10935
mp 10495 2573 10936
intro 10937
gen 10938
mp 1050 2573 10939
intro 10940
dne 10941
intro 10942
gen 10943
gen 10944
gen 10945
mp 1097 10494 10946
intro 10947
= 5 51
= 17 51
= 728 10589
imp 10951 89
all 10952
imp 10953 89
+ 10594 127
= 112 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
= 7 10589
imp 10963 89
all 10964
imp 10965 89
+ 10594 5
= 112 10967
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 10966 10972
imp 10973 89
imp 10974 3098
imp 10962 10975
s 2817
= 169 10977
imp 10978 89
all 10979
imp 10980 89
* 1 10977
+ 10982 17
= 127 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10981 10988
imp 10989 89
= 7 10977
imp 10991 89
all 10992
imp 10993 89
+ 10982 5
= 127 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10994 11000
imp 11001 89
imp 11002 104
imp 10990 11003
all 11004
= 270 633
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 631 11010
imp 11011 89
= 270 782
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 781 11017
imp 11018 89
imp 11019 104
imp 11012 11020
all 11021
all 11022
all 11023
spec 795 5 2573
spec 11024 1 11025
spec 793 0 11026
spec 11005 17 11027
spec 10976 51 11028
mp 1011 11029 2573
mp 269 11030 2573
intro 11031
mp 1011 2573 2573
intro 11033
intro 11034
mp 1013 2573 11035
intro 11036
dne 11037
mp 1011 11032 11038
intro 11039
mp 999 2573 2573
intro 11041
intro 11042
mp 1013 2573 11043
intro 11044
dne 11045
mp 999 11040 11046
intro 11047
mp 1014 2573 2573
intro 11049
intro 11050
mp 1016 2573 11051
intro 11052
dne 11053
mp 1014 11048 11054
intro 11055
mp 1016 2573 10924
intro 11057
dne 11058
mp 269 11056 11059
intro 11060
mp 1017 11061 2573
mp 10950 2573 11062
intro 11063
gen 11064
mp 1019 2573 11065
intro 11066
dne 11067
mp 10949 2573 11068
intro 11069
gen 11070
mp 1022 2573 11071
intro 11072
dne 11073
intro 11074
gen 11075
gen 11076
mp 1027 10948 11077
intro 11078
imp 1051 89
all 11080
imp 11081 89
imp 978 11082
all 11083
imp 1023 89
all 11085
imp 11086 89
ind 978
spec 11085 51 2573
mp 430 11089 8542
intro 11090
mp 11087 11088 11091
imp 9050 89
all 11093
imp 11094 89
spec 11093 7485 2573
* 112 270
s 11097
+ 11098 1
= 11099 9025
imp 11100 89
all 11101
imp 11102 89
+ 9030 11097
= 17 11104
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 11103 11109
imp 11110 89
imp 11111 89
imp 9022 11112
imp 11113 89
imp 11114 89
imp 269 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 1085 11123
* 112 689
s 11125
+ 11126 1
= 11127 946
imp 11128 89
all 11129
imp 11130 89
+ 951 11125
= 17 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 11131 11137
imp 11138 89
imp 11139 89
imp 9073 11140
imp 11141 89
imp 11142 89
imp 269 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 1157 11151
all 11152
spec 974 17 2573
spec 11153 5 11154
spec 11124 1 11155
mp 932 11156 2573
mp 971 11096 11157
intro 11158
mp 11095 2573 11159
intro 11160
gen 11161
mp 977 2573 11162
intro 11163
dne 11164
intro 11165
gen 11166
mp 11084 11092 11167
gen 11168
mp 980 11079 11169
intro 11170
* 127 270
s 11172
+ 11173 1
= 11174 9025
imp 11175 89
all 11176
imp 11177 89
+ 9030 11172
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 89
imp 9022 11187
imp 11188 89
imp 11189 89
imp 269 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
* 399 689
s 11199
+ 11200 1
= 11201 8588
imp 11202 89
all 11203
imp 11204 89
+ 8593 11199
= 17 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
imp 11213 89
imp 10249 11214
imp 11215 89
imp 11216 89
imp 269 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
= 7 552
imp 11226 89
all 11227
imp 11228 89
* 1 552
+ 11230 5
= 270 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11229 11236
imp 11237 89
imp 11238 289
imp 8579 11239
all 11240
all 11241
imp 11242 89
imp 11213 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 698 289
imp 8617 11251
all 11252
all 11253
imp 11254 89
imp 10360 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
* 17 127
= 868 837
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 835 11269
imp 11270 89
imp 11271 289
imp 274 11272
all 11273
all 11274
imp 11275 89
imp 331 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
all 11284
all 11285
spec 860 5 2573
spec 11286 1 11287
spec 858 314 11288
spec 11263 11264 11289
* 270 290
s 11291
+ 11292 1
= 11293 8626
imp 11294 89
all 11295
imp 11296 89
+ 8631 11291
= 17 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11297 11303
imp 11304 89
imp 11305 89
imp 10348 11306
imp 11307 89
imp 11308 89
imp 269 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 8659 1975
all 11318
all 11319
* 689 868
s 11321
+ 11322 1
= 11323 8665
imp 11324 89
all 11325
imp 11326 89
+ 8670 11321
= 17 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11327 11333
imp 11334 89
imp 11335 89
imp 11320 11336
imp 11337 89
imp 11338 89
imp 269 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
= 112 262
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 260 11352
imp 11353 89
= 399 1300
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 1299 11359
imp 11360 89
imp 10526 11361
imp 8617 11362
all 11363
all 11364
= 112 11298
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 11297 11370
imp 11371 89
imp 11372 89
imp 11365 11373
imp 11374 89
imp 11375 89
imp 11354 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
spec 11345 5 2573
spec 11379 1 2573
= 238 10977
imp 11384 89
all 11385
imp 11386 89
+ 10982 51
= 127 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11387 11393
imp 11394 89
= 243 933
imp 11396 89
all 11397
imp 11398 89
= 243 1741
imp 11400 89
all 11401
imp 11402 89
* 51 127
s 11404
= 7 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 5
= 399 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 11418 10974
imp 11403 11419
spec 11241 0 2573
spec 11420 51 11421
spec 435 399 2573
mp 11399 11422 11423
mp 11395 11424 2573
mp 269 2573 11425
= 5 689
imp 11427 89
* 294 399
s 11429
= 1130 11430
imp 11431 89
all 11432
imp 11433 89
* 1 11430
+ 11435 1128
= 270 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11434 11441
imp 11442 89
+ 294 1
= 11444 1743
imp 11445 89
all 11446
imp 11447 89
+ 10646 1
= 11449 3437
imp 11450 89
all 11451
imp 11452 89
* 10646 270
s 11454
= 7 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 5
= 689 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
* 10646 127
s 11469
= 7 11470
imp 11471 89
all 11472
imp 11473 89
* 1 11470
+ 11475 5
= 399 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
imp 11468 11483
imp 11453 11484
* 1 290
imp 844 11238
imp 8659 11487
all 11488
spec 11489 6 2573
spec 11485 11486 11490
= 11449 6
imp 11492 89
all 11493
imp 11494 89
imp 6936 11495
spec 175 6 2573
spec 11496 689 11497
mp 1208 11498 2573
mp 11448 11491 11499
* 314 270
s 11501
= 7 11502
imp 11503 89
all 11504
imp 11505 89
* 1 11502
+ 11507 5
= 689 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11506 11513
imp 11514 89
= 1295 11455
imp 11516 89
all 11517
imp 11518 89
+ 11460 1293
= 689 11520
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
imp 11519 11525
imp 11526 89
imp 11515 11527
imp 6106 11528
* 294 689
s 11530
= 1962 11531
imp 11532 89
all 11533
imp 11534 89
* 1 11531
+ 11536 1960
= 290 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11535 11542
imp 11543 89
imp 844 11544
imp 1720 11545
all 11546
spec 11547 5 2573
spec 11529 1 11548
mp 1208 11549 2573
all 11489
imp 8699 878
all 11552
all 11553
= 315 3437
imp 11555 89
all 11556
imp 11557 89
imp 789 11515
imp 11558 11559
imp 11554 11560
= 169 4059
imp 11562 89
all 11563
imp 11564 89
* 168 868
s 11566
= 7 11567
imp 11568 89
all 11569
imp 11570 89
* 1 11567
+ 11572 5
= 1292 11573
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11571 11578
imp 11579 89
imp 11580 844
imp 11565 11581
all 11582
all 11583
imp 11238 844
imp 8659 11585
imp 11584 11586
all 11587
* 168 1292
s 11589
= 7 11590
imp 11591 89
all 11592
imp 11593 89
* 1 11590
+ 11595 5
= 1959 11596
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 11594 11601
imp 11602 89
imp 11603 877
imp 682 11604
all 11605
all 11606
imp 698 877
imp 885 11608
imp 11607 11609
all 11610
all 11611
* 168 1959
s 11613
= 7 11614
imp 11615 89
all 11616
imp 11617 89
* 1 11614
+ 11619 5
= 1721 11620
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 11618 11625
imp 11626 89
= 1292 691
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 688 11632
imp 11633 89
imp 11627 11634
imp 682 11635
all 11636
all 11637
= 290 808
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 806 11643
imp 11644 89
imp 11645 11580
imp 885 11646
imp 11638 11647
all 11648
all 11649
all 11650
* 168 1721
s 11652
= 7 11653
imp 11654 89
all 11655
imp 11656 89
* 1 11653
+ 11658 5
= 1800 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
imp 11657 11664
imp 11665 89
imp 11666 698
imp 682 11667
all 11668
all 11669
imp 892 11603
imp 885 11671
imp 11670 11672
all 11673
all 11674
all 11675
all 11676
= 3365 870
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
imp 867 11682
imp 11683 89
imp 11684 698
imp 682 11685
all 11686
all 11687
= 1721 691
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 688 11693
imp 11694 89
imp 892 11695
imp 885 11696
imp 11688 11697
all 11698
all 11699
all 11700
all 11701
all 11702
spec 901 399 2573
spec 11703 127 11704
spec 11677 112 11705
spec 11651 17 11706
spec 11612 1741 11707
spec 11588 5 11708
spec 11561 1 11709
mp 11551 11710 2573
mp 8579 11711 2573
mp 289 11712 2573
mp 11238 11550 11713
mp 11443 11500 11714
intro 11715
= 25 290
imp 11717 89
all 11718
imp 11719 89
imp 1528 6936
imp 121 11721
spec 210 5 2573
spec 11722 689 11723
= 315 6
imp 11725 89
all 11726
imp 11727 89
imp 11728 121
spec 459 5 2573
spec 11729 689 11730
mp 8579 11731 2573
mp 11720 11724 11732
mp 11428 11733 2573
mp 1208 11716 11734
mp 1142 2573 11735
intro 11736
* 17 1292
s 11738
+ 11739 1
s 6
* 11741 127
s 11742
= 11740 11743
imp 11744 89
all 11745
imp 11746 89
* 1 11743
+ 11748 11738
= 399 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11747 11754
imp 11755 89
subst 1487 5 689 2573 3738
* 8703 127
s 11758
= 1295 11759
imp 11760 89
all 11761
imp 11762 89
* 1 11759
+ 11764 1293
= 399 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
* 1743 112
s 11773
= 7 11774
imp 11775 89
all 11776
imp 11777 89
* 1 11774
+ 11779 5
= 127 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11778 11785
imp 11786 89
= 1742 11774
imp 11788 89
all 11789
imp 11790 89
+ 11779 689
= 127 11792
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 11791 11797
imp 11798 89
* 3437 127
s 11800
= 1877 11801
imp 11802 89
all 11803
imp 11804 89
* 1 11801
+ 11806 290
= 399 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
= 7 11801
imp 11815 89
all 11816
imp 11817 89
+ 11806 5
= 399 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11818 11824
imp 11825 89
imp 11826 7788
imp 11814 11827
* 3570 399
s 11829
= 169 11830
imp 11831 89
all 11832
imp 11833 89
* 1 11830
+ 11835 17
= 270 11836
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 11834 11841
imp 11842 89
= 7 11830
imp 11844 89
all 11845
imp 11846 89
+ 11835 5
= 270 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11847 11853
imp 11854 89
imp 11855 104
imp 11843 11856
all 11857
= 169 11502
imp 11859 89
all 11860
imp 11861 89
+ 11507 17
= 689 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11862 11868
imp 11869 89
imp 11515 104
imp 11870 11871
all 11872
all 11873
= 290 633
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 631 11879
imp 11880 89
= 290 782
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 781 11886
imp 11887 89
imp 11888 104
imp 11881 11889
all 11890
all 11891
all 11892
spec 795 112 2573
spec 11893 17 11894
spec 11874 689 11895
spec 11858 270 11896
spec 11828 1 11897
* 1743 399
s 11899
= 1742 11900
imp 11901 89
all 11902
imp 11903 89
* 1 11900
+ 11905 689
= 270 11906
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 11904 11911
imp 11912 89
= 1877 1743
imp 11914 89
all 11915
imp 11916 89
= 3438 3437
imp 11918 89
all 11919
imp 11920 89
* 3437 270
s 11922
= 7 11923
imp 11924 89
all 11925
imp 11926 89
* 1 11923
+ 11928 5
= 689 11929
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 11927 11934
imp 11935 89
imp 11936 11826
imp 11921 11937
spec 11489 689 2573
spec 11938 270 11939
spec 92 1741 2573
mp 11917 11940 11941
mp 11913 11942 2573
mp 11799 11898 11943
= 169 596
imp 11945 89
all 11946
imp 11947 89
* 1 596
+ 11949 17
= 399 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11948 11955
imp 11956 89
subst 11957 5 689 2573 2573
mp 11787 11944 11958
subst 11772 270 1 11959 2573
subst 11756 689 5 11757 11960
mp 1142 2573 11961
intro 11962
mp 11428 11737 11963
intro 11964
dne 11965
intro 11966
intro 11967
gen 11968
gen 11969
mp 10249 2573 11970
mp 11213 11971 2573
intro 11972
mp 11216 11426 11973
intro 11974
mp 11219 11383 11975
intro 11976
mp 11381 11382 11977
intro 11978
intro 11979
mp 11242 2573 2573
intro 11981
intro 11982
mp 11244 2573 11983
intro 11984
dne 11985
mp 11242 11980 11986
intro 11987
mp 11213 2573 2573
intro 11989
intro 11990
mp 11244 2573 11991
intro 11992
dne 11993
mp 11213 11988 11994
intro 11995
mp 11245 11996 2573
mp 11347 2573 11997
intro 11998
gen 11999
mp 11247 2573 12000
intro 12001
dne 12002
mp 11317 2573 12003
intro 12004
gen 12005
mp 11250 11290 12006
intro 12007
dne 12008
intro 12009
mp 331 2573 2573
intro 12011
intro 12012
mp 922 2573 12013
intro 12014
dne 12015
mp 331 12010 12016
intro 12017
mp 921 2573 2573
intro 12019
intro 12020
mp 922 2573 12021
intro 12022
dne 12023
mp 921 12018 12024
intro 12025
mp 923 2573 2573
intro 12027
intro 12028
mp 925 2573 12029
intro 12030
dne 12031
mp 923 12026 12032
intro 12033
mp 925 2573 10924
intro 12035
dne 12036
mp 269 12034 12037
intro 12038
mp 926 12039 2573
mp 11225 2573 12040
intro 12041
gen 12042
mp 928 2573 12043
intro 12044
dne 12045
mp 11198 2573 12046
intro 12047
gen 12048
mp 931 2573 12049
intro 12050
dne 12051
intro 12052
gen 12053
gen 12054
gen 12055
mp 975 11171 12056
intro 12057
* 314 689
s 12059
= 7 12060
imp 12061 89
all 12062
imp 12063 89
* 1 12060
+ 12065 5
= 290 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12064 12071
imp 12072 89
imp 12073 89
all 12074
imp 877 89
all 12076
imp 12077 89
= 1292 282
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 280 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
all 12088
spec 515 270 2573
spec 12089 399 12090
spec 12078 5 12091
= 169 12060
imp 12093 89
all 12094
imp 12095 89
+ 12065 17
= 290 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12096 12102
imp 12103 89
* 316 290
s 12105
= 7 12106
imp 12107 89
all 12108
imp 12109 89
* 1 12106
+ 12111 5
= 868 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12110 12117
imp 12118 89
* 316 270
s 12120
= 169 12121
imp 12122 89
all 12123
imp 12124 89
* 1 12121
+ 12126 17
= 689 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12125 12132
imp 12133 89
= 7 12121
imp 12135 89
all 12136
imp 12137 89
+ 12126 5
= 689 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12138 12144
imp 12145 89
imp 12146 104
imp 12134 12147
* 729 689
s 12149
= 169 12150
imp 12151 89
all 12152
imp 12153 89
* 1 12150
+ 12155 17
= 290 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12154 12161
imp 12162 89
= 7 12150
imp 12164 89
all 12165
imp 12166 89
+ 12155 5
= 290 12168
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12167 12173
imp 12174 89
imp 12175 104
imp 12163 12176
all 12177
* 314 290
s 12179
= 169 12180
imp 12181 89
all 12182
imp 12183 89
* 1 12180
+ 12185 17
= 868 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12184 12191
imp 12192 89
= 7 12180
imp 12194 89
all 12195
imp 12196 89
+ 12185 5
= 868 12198
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 12197 12203
imp 12204 89
imp 12205 104
imp 12193 12206
all 12207
all 12208
= 1292 633
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 631 12214
imp 12215 89
= 1292 782
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
imp 781 12221
imp 12222 89
imp 12223 104
imp 12216 12224
all 12225
all 12226
all 12227
spec 795 399 2573
spec 12228 127 12229
spec 12209 17 12230
spec 12178 1 12231
spec 12148 5 12232
= 728 399
imp 12234 89
all 12235
imp 12236 89
imp 12119 12146
imp 12237 12238
imp 274 11581
all 12240
spec 12241 17 2573
spec 12239 1 12242
mp 8339 12243 2573
mp 12073 12244 2573
mp 10645 12233 12245
mp 10812 12246 2573
subst 12119 1 5 12247 2573
mp 12104 2573 12248
intro 12249
gen 12250
mp 12075 12092 12251
intro 12252
dne 12253
intro 12254
intro 12255
intro 12256
gen 12257
gen 12258
gen 12259
gen 12260
gen 12261
gen 12262
gen 12263
mp 902 12058 12264
intro 12265
imp 543 464
imp 379 12267
all 12268
+ 399 17
+ 12270 1
= 12271 5
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12269 12276
imp 12277 89
imp 12278 89
imp 379 12279
imp 12280 89
imp 12281 89
all 12282
+ 4754 1
= 12284 5
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 467 12289
imp 12290 89
imp 12291 89
imp 379 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
spec 477 113 2573
spec 12297 5 12298
imp 877 289
imp 1055 12300
all 12301
all 12302
imp 12303 89
imp 1109 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 844 815
imp 274 12313
all 12314
all 12315
imp 12316 89
all 12317
imp 1339 464
imp 379 12319
all 12320
imp 877 815
imp 1055 12322
all 12323
all 12324
imp 12325 89
all 12326
imp 12327 89
imp 6382 12328
imp 12321 12329
imp 379 12330
= 3153 5
imp 12332 89
all 12333
imp 12334 89
imp 11580 815
imp 682 12336
all 12337
all 12338
imp 12339 89
all 12340
imp 12341 89
imp 12335 12342
imp 467 12343
imp 379 12344
all 12345
= 1959 691
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 688 12351
imp 12352 89
imp 12353 815
imp 682 12354
all 12355
all 12356
imp 12357 89
all 12358
imp 12359 89
imp 10691 12360
imp 467 12361
imp 379 12362
all 12363
all 12364
spec 828 127 2573
spec 12365 112 12366
spec 12346 17 12367
spec 12331 1 12368
mp 379 12369 2573
mp 12269 12370 2573
= 1283 12270
imp 12372 89
all 12373
imp 12374 89
= 1899 4754
imp 12376 89
all 12377
imp 12378 89
imp 12288 6382
imp 12379 12380
= 3153 17
imp 12382 89
all 12383
imp 12384 89
imp 108 12335
imp 12385 12386
all 12387
spec 125 127 2573
spec 12388 7090 12389
spec 12381 1 12390
= 7090 7090
spec 12373 5 2573
refl 7090
law 12394
mp 12392 12393 12395
intro 12396
mp 12375 12391 12397
mp 12275 12398 2573
mp 2997 12371 12399
imp 11580 289
imp 1208 12401
all 12402
all 12403
imp 12404 89
imp 6592 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
* 729 112
s 12414
= 728 12415
imp 12416 89
all 12417
imp 12418 89
* 1 12415
+ 12420 127
= 5 12421
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12419 12426
imp 12427 89
= 127 11231
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 11229 12433
imp 12434 89
= 112 11231
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 11229 12440
imp 12441 89
imp 12435 12442
imp 1055 12443
all 12444
all 12445
imp 12446 89
imp 12428 12447
imp 12448 89
imp 12449 89
all 12450
imp 1339 587
imp 379 12452
all 12453
imp 2030 668
imp 379 12455
all 12456
* 933 127
s 12458
= 169 12459
imp 12460 89
all 12461
imp 12462 89
* 1 12459
+ 12464 17
= 5 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12463 12470
imp 12471 89
= 399 691
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 688 12477
imp 12478 89
imp 12479 705
imp 1208 12480
all 12481
all 12482
imp 12483 89
imp 12472 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 347 12489
imp 12457 12490
imp 664 12491
imp 347 547
imp 379 12493
all 12494
= 5 10805
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 10804 12500
imp 12501 89
= 270 837
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 835 12507
imp 12508 89
= 112 837
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 835 12514
imp 12515 89
imp 12509 12516
imp 682 12517
all 12518
all 12519
imp 12520 89
imp 12502 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 543 12526
imp 12495 12527
imp 539 12528
all 12529
spec 721 1 2573
spec 720 5 12531
spec 12530 112 12532
spec 12492 17 12533
mp 247 12534 2573
mp 12454 12535 2573
= 12284 17
imp 12537 89
all 12538
imp 12539 89
= 113 4754
imp 12541 89
all 12542
imp 12543 89
= 128 4474
imp 12545 89
all 12546
imp 12547 89
= 4475 5
imp 12549 89
all 12550
imp 12551 89
imp 12552 800
imp 12548 12553
spec 8302 12270 8303
spec 12554 5 12555
+ 17 399
= 12557 12270
spec 12542 399 2573
spec 7129 399 7130
mp 12558 12559 12560
intro 12561
mp 12544 12556 12562
mp 12540 12563 2573
mp 117 12536 12564
= 2031 3207
imp 12566 89
all 12567
imp 12568 89
+ 3212 270
= 17 12570
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 12569 12575
imp 12576 89
imp 11603 289
imp 3202 12578
all 12579
all 12580
imp 12581 89
imp 12577 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
spec 12588 1 2573
imp 877 12442
imp 1055 12592
all 12593
all 12594
imp 12595 89
imp 12428 12596
imp 12597 89
spec 12408 17 2573
mp 12428 2573 2573
= 399 11508
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 11506 12605
imp 12606 89
= 127 11508
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 11506 12612
imp 12613 89
imp 12607 12614
imp 6086 12615
= 399 837
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 835 12621
imp 12622 89
imp 12509 12623
imp 3202 12624
all 12625
spec 12626 5 2573
spec 12616 1 12627
mp 1055 12628 2573
* 314 868
s 12630
= 7 12631
imp 12632 89
all 12633
imp 12634 89
* 1 12631
+ 12636 5
= 1292 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12635 12642
imp 12643 89
imp 12644 12607
imp 6086 12645
imp 11603 12509
imp 3202 12647
all 12648
spec 12649 5 2573
spec 12646 1 12650
mp 1055 12651 2573
mp 877 12652 2573
mp 12435 12629 12653
intro 12654
intro 12655
gen 12656
gen 12657
mp 12595 12600 12658
intro 12659
mp 12598 12599 12660
intro 12661
mp 12410 12591 12662
intro 12663
intro 12664
mp 12446 2573 2573
intro 12666
intro 12667
mp 12448 2573 12668
intro 12669
dne 12670
mp 12446 12665 12671
intro 12672
intro 12600
intro 12674
mp 12448 2573 12675
intro 12676
dne 12677
mp 12428 12673 12678
intro 12679
mp 12449 12680 2573
mp 12590 2573 12681
intro 12682
gen 12683
mp 12451 12565 12684
intro 12685
dne 12686
mp 12413 2573 12687
intro 12688
gen 12689
mp 12318 12400 12690
intro 12691
dne 12692
intro 12693
mp 12275 2573 2573
intro 12695
intro 12696
mp 12277 2573 12697
intro 12698
dne 12699
mp 12275 12694 12700
intro 12701
mp 12269 2573 2573
intro 12703
intro 12704
mp 12277 2573 12705
intro 12706
dne 12707
mp 12269 12702 12708
intro 12709
mp 12278 2573 2573
intro 12711
intro 12712
mp 12280 2573 12713
intro 12714
dne 12715
mp 12278 12710 12716
intro 12717
mp 379 2573 2573
intro 12719
intro 12720
mp 12280 2573 12721
intro 12722
dne 12723
mp 379 12718 12724
intro 12725
mp 12281 12726 2573
mp 12312 2573 12727
intro 12728
gen 12729
mp 12283 12299 12730
intro 12731
dne 12732
gen 12733
gen 12734
gen 12735
gen 12736
mp 861 12266 12737
intro 12738
imp 844 12442
imp 7089 12740
all 12741
all 12742
imp 12743 89
all 12744
imp 12745 89
imp 347 12746
all 12747
= 25 17
imp 12749 89
all 12750
imp 12751 89
spec 12747 5 2573
spec 92 5 2573
mp 12752 12753 12754
intro 12755
= 169 316
imp 12757 89
all 12758
imp 12759 89
imp 12760 12740
all 12761
all 12762
imp 12763 89
all 12764
imp 12765 89
imp 594 12766
imp 12747 12767
all 12768
= 2 17
imp 12770 89
all 12771
imp 12772 89
imp 398 816
all 12774
all 12775
imp 12776 89
all 12777
imp 12778 89
imp 12773 12779
ind 12747
= 0 282
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 280 12786
imp 12787 89
imp 11238 12788
imp 398 12789
all 12790
all 12791
spec 12777 0 2573
= 315 0
imp 12794 89
all 12795
imp 12796 89
imp 97 6936
imp 12797 12798
spec 8348 0 8349
spec 12799 5 12800
mp 398 12801 2573
spec 97 5 2573
mp 12773 12802 12803
mp 8334 8335 12804
intro 12805
dne 12806
intro 12807
intro 12808
gen 12809
gen 12810
mp 12792 12793 12811
intro 12812
intro 12813
mp 12780 12781 12814
mp 347 2573 2573
= 169 729
imp 12817 89
all 12818
imp 12819 89
imp 877 705
imp 12820 12821
all 12822
all 12823
imp 12824 89
all 12825
imp 12826 89
imp 11515 89
all 12828
imp 844 89
all 12830
imp 12831 89
= 868 282
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 280 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
all 12842
spec 515 399 2573
spec 12843 127 12844
spec 12832 5 12845
imp 11580 12516
imp 937 12847
all 12848
all 12849
imp 12850 89
all 12851
imp 12852 89
* 316 399
s 12854
= 169 12855
imp 12856 89
all 12857
imp 12858 89
* 1 12855
+ 12860 17
= 5 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 12859 12866
imp 12867 89
imp 12623 12516
imp 274 12869
all 12870
all 12871
imp 12872 89
imp 12868 12873
imp 12874 89
imp 12875 89
all 12876
= 59 270
imp 12878 89
all 12879
imp 12880 89
imp 1339 12881
imp 379 12882
all 12883
* 729 270
s 12885
= 169 12886
imp 12887 89
all 12888
imp 12889 89
* 1 12886
+ 12891 17
= 5 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12890 12897
imp 12898 89
= 270 870
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 867 12904
imp 12905 89
= 112 870
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 867 12911
imp 12912 89
imp 12906 12913
imp 1055 12914
all 12915
all 12916
imp 12917 89
imp 12899 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 1339 12923
imp 12884 12924
imp 1269 12925
= 59 689
imp 12927 89
all 12928
imp 12929 89
imp 347 12930
imp 379 12931
all 12932
= 5 12097
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 12096 12938
imp 12939 89
= 689 11573
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 11571 12945
imp 12946 89
= 112 11573
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 11571 12952
imp 12953 89
imp 12947 12954
imp 682 12955
all 12956
all 12957
imp 12958 89
imp 12940 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 2030 12964
imp 12933 12965
imp 1932 12966
all 12967
= 290 691
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 688 12973
imp 12974 89
imp 12975 705
imp 682 12976
all 12977
all 12978
imp 12979 89
imp 678 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 347 12985
imp 671 12986
imp 664 12987
all 12988
all 12989
spec 721 5 2573
spec 12990 112 12991
spec 12968 17 12992
spec 12926 1 12993
mp 539 12994 2573
imp 3236 12881
imp 379 12996
spec 12997 1 2573
mp 379 12998 2573
= 128 270
imp 13000 89
all 13001
imp 13002 89
imp 2997 108
imp 4748 13004
spec 125 1 2573
spec 124 112 13006
spec 13005 399 13007
mp 543 13008 2573
mp 13003 13009 2573
mp 2030 12999 13010
intro 13011
intro 13012
gen 13013
mp 550 12995 13014
= 3153 127
imp 13016 89
all 13017
imp 13018 89
imp 10691 108
imp 11720 13020
spec 124 270 13006
spec 13021 112 13022
* 316 689
s 13024
= 7 13025
imp 13026 89
all 13027
imp 13028 89
* 1 13025
+ 13030 5
= 290 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13029 13036
imp 13037 89
imp 13038 1876
imp 877 3436
all 13040
imp 12085 3569
all 13042
all 13043
spec 726 270 2573
spec 13044 399 13045
spec 13041 17 13046
spec 13039 1 13047
mp 11515 13048 2573
mp 3236 13023 13049
mp 13019 13050 2573
mp 543 13015 13051
imp 11603 12913
imp 9019 13053
all 13054
all 13055
imp 13056 89
all 13057
imp 13058 89
spec 13057 1 2573
= 5 399
imp 13061 89
= 315 689
imp 13063 89
all 13064
imp 13065 89
= 270 12198
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 12197 13071
imp 13072 89
= 127 12198
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 12197 13078
imp 13079 89
imp 13073 13080
imp 13066 13081
= 399 11573
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 11571 13087
imp 13088 89
imp 12947 13089
imp 1208 13090
all 13091
spec 13092 5 2573
spec 13082 1 13093
mp 274 13094 2573
* 314 1292
s 13096
= 7 13097
imp 13098 89
all 13099
imp 13100 89
* 1 13097
+ 13102 5
= 1959 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13101 13108
imp 13109 89
imp 13110 13073
imp 13066 13111
imp 11627 12947
imp 1208 13113
all 13114
spec 13115 5 2573
spec 13112 1 13116
mp 274 13117 2573
mp 11580 13118 2573
mp 12623 13095 13119
intro 13120
spec 11722 399 11723
spec 11729 399 11730
mp 937 13123 2573
mp 1909 13122 13124
mp 13062 13125 2573
mp 274 13121 13126
mp 12516 2573 13127
intro 13128
* 6 290
s 13130
= 169 13131
imp 13132 89
all 13133
imp 13134 89
* 1 13131
+ 13136 17
= 127 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13135 13142
imp 13143 89
subst 1487 5 399 2573 3738
* 933 868
s 13146
= 7 13147
imp 13148 89
all 13149
imp 13150 89
* 1 13147
+ 13152 5
= 1292 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13151 13158
imp 13159 89
* 1741 290
s 13161
= 7 13162
imp 13163 89
all 13164
imp 13165 89
* 1 13162
+ 13167 5
= 127 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13166 13173
imp 13174 89
= 728 13147
imp 13176 89
all 13177
imp 13178 89
+ 13152 127
= 1292 13180
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 13179 13185
imp 13186 89
* 1741 1292
s 13188
= 1340 13189
imp 13190 89
all 13191
imp 13192 89
* 1 13189
+ 13194 399
= 1959 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 13193 13200
imp 13201 89
= 7 13189
imp 13203 89
all 13204
imp 13205 89
+ 13194 5
= 1959 13207
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13206 13212
imp 13213 89
imp 13214 4017
imp 13202 13215
* 1743 1959
s 13217
= 169 13218
imp 13219 89
all 13220
imp 13221 89
* 1 13218
+ 13223 17
= 1721 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 13222 13229
imp 13230 89
= 7 13218
imp 13232 89
all 13233
imp 13234 89
+ 13223 5
= 1721 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13235 13241
imp 13242 89
imp 13243 104
imp 13231 13244
all 13245
* 314 1721
s 13247
= 169 13248
imp 13249 89
all 13250
imp 13251 89
* 1 13248
+ 13253 17
= 1800 13254
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 13252 13259
imp 13260 89
= 7 13248
imp 13262 89
all 13263
imp 13264 89
+ 13253 5
= 1800 13266
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
imp 13265 13271
imp 13272 89
imp 13273 104
imp 13261 13274
all 13275
all 13276
= 3365 633
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 631 13282
imp 13283 89
= 3365 782
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
imp 781 13289
imp 13290 89
imp 13291 104
imp 13284 13292
all 13293
all 13294
all 13295
spec 795 868 2573
spec 13296 290 13297
spec 13277 399 13298
spec 13246 112 13299
spec 13216 1 13300
mp 13187 13301 2573
mp 13160 13302 2573
subst 13175 112 1 13303 2573
intro 13304
* 6 1292
s 13306
= 169 13307
imp 13308 89
all 13309
imp 13310 89
* 1 13307
+ 13312 17
= 1959 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13311 13318
imp 13319 89
refl 399
law 13321
subst 7413 399 5 13145 13322
subst 13320 5 399 13323 2573
mp 13160 13305 13324
subst 13144 399 5 13145 13325
mp 12516 2573 13326
intro 13327
mp 13062 13129 13328
intro 13329
dne 13330
intro 13331
intro 13332
gen 13333
gen 13334
mp 12850 13060 13335
intro 13336
intro 13337
mp 12872 2573 2573
intro 13339
intro 13340
mp 12874 2573 13341
intro 13342
dne 13343
mp 12872 13338 13344
intro 13345
mp 12868 2573 2573
intro 13347
intro 13348
mp 12874 2573 13349
intro 13350
dne 13351
mp 12868 13346 13352
intro 13353
mp 12875 13354 2573
mp 13059 2573 13355
intro 13356
gen 13357
mp 12877 13052 13358
intro 13359
dne 13360
mp 12853 2573 13361
intro 13362
gen 13363
mp 12829 12846 13364
intro 13365
dne 13366
mp 12827 2573 13367
intro 13368
gen 13369
mp 12745 12816 13370
intro 13371
dne 13372
intro 13373
= 25 168
imp 13375 89
all 13376
imp 13377 89
imp 186 108
imp 13378 13379
spec 124 193 13006
spec 13380 17 13381
spec 102 1 2573
mp 102 13382 13383
mp 594 13384 2573
mp 347 13374 13385
intro 13386
intro 13387
gen 13388
mp 12769 12815 13389
mp 12748 12756 13390
intro 13391
intro 13392
intro 13393
gen 13394
gen 13395
gen 13396
gen 13397
mp 829 12739 13398
intro 13399
+ 641 5
= 13401 399
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 781 13406
imp 13407 89
+ 641 17
= 13409 399
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 631 13414
imp 13415 89
= 315 12855
imp 13417 89
all 13418
imp 13419 89
* 12855 1
+ 13421 112
= 13422 270
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 13420 13427
imp 13428 89
= 7 12855
imp 13430 89
all 13431
imp 13432 89
+ 13421 5
= 13434 270
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 13433 13439
imp 13440 89
imp 13441 1527
imp 13429 13442
* 12886 1
+ 13444 17
= 13445 689
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 12890 13450
imp 13451 89
= 7 12886
imp 13453 89
all 13454
imp 13455 89
+ 13444 5
= 13457 689
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 13456 13462
imp 13463 89
imp 13464 104
imp 13452 13465
all 13466
= 752 290
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 751 13472
imp 13473 89
= 484 290
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 482 13479
imp 13480 89
imp 13481 104
imp 13474 13482
all 13483
all 13484
spec 771 127 2573
spec 13485 275 13486
spec 13467 5 13487
spec 13443 1 13488
+ 12860 5
= 270 13490
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13433 13495
imp 13496 89
imp 13497 13441
* 684 1
+ 13499 5
= 13500 689
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 688 13505
imp 13506 89
imp 698 13507
all 13508
= 290 282
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 280 13514
imp 13515 89
= 498 290
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 280 13521
imp 13522 89
imp 13516 13523
all 13524
all 13525
spec 776 127 2573
spec 13526 112 13527
spec 13509 17 13528
spec 13498 5 13529
mp 640 13530 2573
mp 13416 13489 13531
spec 13498 1 13529
mp 789 13533 2573
mp 13408 13532 13534
intro 13535
intro 13536
gen 13537
gen 13538
gen 13539
gen 13540
gen 13541
mp 796 13400 13542
intro 13543
mp 280 2573 2573
intro 13545
intro 13546
mp 288 2573 13547
intro 13548
dne 13549
mp 280 2573 13550
mp 286 2573 2573
intro 13552
intro 13553
mp 288 2573 13554
intro 13555
dne 13556
spec 13411 1 2573
* 599 5
+ 13559 17
= 13560 1
subst 7385 127 282 2573 7791
= 13560 42
= 641 632
spec 66 276 2573
spec 13564 1 13565
refl 498
law 13567
subst 13563 497 281 13566 13568
subst 13561 282 127 13562 13569
mp 499 13558 13570
intro 13571
mp 13413 2573 13572
intro 13573
gen 13574
mp 285 13557 13575
intro 13576
dne 13577
mp 502 13551 13578
intro 13579
intro 13580
gen 13581
gen 13582
gen 13583
gen 13584
mp 777 13544 13585
intro 13586
imp 738 89
all 13588
+ 317 17
= 734 13590
= 7777 7128
imp 13592 6058
spec 7783 17 7784
spec 13593 317 13594
+ 10503 127
= 13596 1
= 270 1
* 729 1
+ 13599 112
+ 10503 112
= 13600 13601
imp 347 1527
imp 121 13603
spec 214 5 2573
spec 13604 1 13605
= 315 729
imp 13607 89
all 13608
imp 13609 89
= 728 933
imp 13611 89
all 13612
imp 13613 89
+ 1059 112
= 13615 270
+ 13599 127
= 13617 270
imp 13618 204
imp 13616 13619
imp 13614 13620
= 1340 1741
imp 13622 89
all 13623
imp 13624 89
+ 1212 127
= 13626 689
* 933 1
+ 13628 399
= 13629 689
imp 13630 204
imp 13627 13631
imp 13625 13632
all 13633
= 2031 1743
imp 13635 89
all 13636
imp 13637 89
+ 3206 399
= 13639 290
* 1741 1
+ 13641 17
= 13642 290
imp 13643 204
imp 13640 13644
imp 13638 13645
all 13646
all 13647
= 728 3437
imp 13649 89
all 13650
imp 13651 89
+ 1744 112
= 13653 868
* 1743 1
+ 13655 17
= 13656 868
imp 13657 204
imp 13654 13658
imp 13652 13659
all 13660
all 13661
all 13662
all 7712
spec 746 399 2573
spec 13664 127 13665
spec 13663 17 13666
spec 13648 112 13667
spec 13634 1 13668
spec 13621 5 13669
mp 13610 13670 2573
mp 738 13671 2573
mp 735 13672 2573
mp 108 13606 13673
= 1340 933
imp 13675 89
all 13676
imp 13677 89
= 13596 270
= 13600 270
imp 13680 347
imp 13679 13681
imp 13678 13682
= 2031 1741
imp 13684 89
all 13685
imp 13686 89
+ 1212 399
= 13688 689
+ 13628 127
= 13690 689
imp 13691 204
imp 13689 13692
imp 13687 13693
all 13694
= 1742 1743
imp 13696 89
all 13697
imp 13698 89
+ 3206 270
= 13700 290
imp 13701 13644
imp 13699 13702
all 13703
all 13704
spec 13663 112 13666
spec 13705 17 13706
spec 13695 5 13707
spec 13683 1 13708
mp 733 13709 2573
mp 735 13710 2573
mp 738 13711 2573
mp 204 13674 13712
subst 1487 5 1 13713 3738
subst 5637 1 5 13714 5639
refl 13590
law 13716
subst 13602 5 1 13715 13717
= 1 13615
refl 737
law 13720
subst 13719 737 399 2573 13721
subst 13598 737 13590 13718 13722
subst 13597 399 13590 13723 2573
mp 13591 13595 13724
mp 6038 2573 13725
intro 13726
gen 13727
mp 13589 2573 13728
intro 13729
dne 13730
mp 37 2573 13731
intro 13732
gen 13733
mp 755 2573 13734
intro 13735
dne 13736
intro 13737
mp 763 2573 2573
intro 13739
intro 13740
mp 765 2573 13741
intro 13742
dne 13743
mp 763 13738 13744
intro 13745
mp 482 2573 2573
intro 13747
intro 13748
mp 765 2573 13749
intro 13750
dne 13751
mp 482 13746 13752
intro 13753
mp 766 13754 2573
intro 13755
mp 756 2573 2573
intro 13757
intro 13758
mp 758 2573 13759
intro 13760
dne 13761
mp 756 13756 13762
intro 13763
intro 8039
intro 13765
mp 758 2573 13766
intro 13767
dne 13768
mp 751 13764 13769
intro 13770
mp 759 13771 2573
intro 13772
intro 13773
gen 13774
gen 13775
gen 13776
gen 13777
mp 772 13587 13778
intro 13779
s 13596
+ 13781 1
= 13782 13596
imp 13783 89
all 13784
imp 13785 89
spec 181 734 2573
+ 13615 1
= 13788 13596
imp 13789 89
all 13790
imp 13791 89
= 13782 13615
imp 13793 89
all 13794
imp 13795 89
+ 10850 399
s 13797
+ 13798 1
* 933 17
+ 13800 127
= 13799 13801
imp 13802 89
all 13803
imp 13804 89
+ 13801 1
= 13806 5
imp 13807 89
all 13808
imp 13809 89
= 13799 5
imp 13811 89
all 13812
imp 13813 89
imp 13810 13814
imp 13805 13815
* 1741 127
+ 13817 270
s 13818
+ 13819 1
= 13820 17
imp 13821 89
all 13822
imp 13823 89
= 13820 5
imp 13825 89
all 13826
imp 13827 89
imp 108 13828
imp 13824 13829
all 13830
s 734
spec 125 13832 2573
spec 13831 737 13833
spec 13816 734 13834
+ 10503 729
+ 13836 1
= 13837 13615
imp 13838 89
all 13839
imp 13840 89
= 13782 13836
imp 13842 89
all 13843
imp 13844 89
+ 10850 933
= 13799 13846
imp 13847 89
all 13848
imp 13849 89
+ 13846 1
= 13851 5
imp 13852 89
all 13853
imp 13854 89
imp 13855 13814
imp 13850 13856
+ 317 316
spec 13831 13858 13833
spec 13857 737 13859
+ 10503 316
+ 13861 1
= 13862 13836
imp 13863 89
all 13864
imp 13865 89
= 13782 13861
imp 13867 89
all 13868
imp 13869 89
+ 10850 729
= 13799 13871
imp 13872 89
all 13873
imp 13874 89
+ 13871 1
= 13876 5
imp 13877 89
all 13878
imp 13879 89
imp 13880 13814
imp 13875 13881
+ 317 314
spec 13831 13883 13833
spec 13882 13858 13884
= 13832 13883
= 13781 1
imp 13887 13814
spec 110 13832 2573
spec 13888 13883 13889
= 1 13861
addS 317 112
law 13892
refl 13883
law 13894
subst 13891 13883 13832 13893 13895
mp 13886 13890 13896
mp 13870 13885 13897
+ 10503 1
= 13899 10503
imp 13900 89
all 13901
imp 13902 89
+ 10850 1
= 13904 10850
imp 13905 89
all 13906
imp 13907 89
+ 10850 5
= 13876 13909
imp 13910 89
all 13911
imp 13912 89
imp 6872 13913
imp 13908 13914
+ 13817 1
= 13916 13817
imp 13917 89
all 13918
imp 13919 89
+ 13817 17
+ 13921 1
+ 13817 5
= 13922 13923
imp 13924 89
all 13925
imp 13926 89
imp 108 13927
imp 13920 13928
all 13929
+ 11899 1
= 13931 112
imp 13932 89
all 13933
imp 13934 89
+ 11899 17
+ 13936 1
= 13937 135
imp 13938 89
all 13939
imp 13940 89
imp 108 13941
imp 13935 13942
all 13943
all 13944
spec 144 317 2573
spec 13945 317 13946
spec 13930 314 13947
spec 13915 316 13948
spec 92 317 2573
mp 13903 13949 13950
mp 733 13951 2573
mp 13866 13898 13952
mp 13845 13860 13953
+ 1059 1
= 13955 13615
imp 13956 89
all 13957
imp 13958 89
= 13837 1059
imp 13960 89
all 13961
imp 13962 89
= 13851 13800
imp 13964 89
all 13965
imp 13966 89
+ 13800 1
= 13968 5
imp 13969 89
all 13970
imp 13971 89
imp 13972 13855
imp 13967 13973
+ 13817 1741
+ 13975 1
= 13976 17
imp 13977 89
all 13978
imp 13979 89
= 13976 5
imp 13981 89
all 13982
imp 13983 89
imp 108 13984
imp 13980 13985
all 13986
spec 125 13858 2573
spec 13987 736 13988
spec 13974 737 13989
* 729 168
+ 13991 1
= 13992 1059
imp 13993 89
all 13994
imp 13995 89
= 13837 13991
imp 13997 89
all 13998
imp 13999 89
* 933 314
= 13851 14001
imp 14002 89
all 14003
imp 14004 89
+ 14001 1
= 14006 5
imp 14007 89
all 14008
imp 14009 89
imp 14010 13855
imp 14005 14011
* 316 6
spec 13987 14013 13988
spec 14012 736 14014
= 13858 14013
= 13836 1
imp 14017 13855
spec 110 13858 2573
spec 14018 14013 14019
= 1 13991
mulS 316 5
law 14022
refl 14013
law 14024
subst 14021 14013 13858 14023 14025
mp 14016 14020 14026
mp 14000 14015 14027
= 14006 1212
imp 14029 89
all 14030
imp 14031 89
imp 6936 14032
imp 10849 14033
= 1742 1741
imp 14035 89
all 14036
imp 14037 89
* 1741 17
+ 14039 1
= 14040 3206
imp 14041 89
all 14042
imp 14043 89
imp 108 14044
imp 14038 14045
all 14046
= 1877 112
imp 14048 89
all 14049
imp 14050 89
* 1743 17
+ 14052 1
= 14053 148
imp 14054 89
all 14055
imp 14056 89
imp 108 14057
imp 14051 14058
all 14059
all 14060
spec 157 316 2573
spec 14061 316 14062
spec 14047 6 14063
spec 14034 1 14064
mp 10845 14065 10883
mp 186 14066 2573
mp 13996 14028 14067
mp 13963 13990 14068
= 737 737
spec 13957 17 2573
mp 14070 14071 13721
intro 14072
mp 13959 14069 14073
mp 13841 13954 14074
mp 13796 13835 14075
= 737 734
= 13615 1
imp 14078 13810
spec 110 737 2573
spec 14079 734 14080
= 1 13596
refl 734
law 14083
subst 14082 734 399 2573 14084
subst 14078 399 734 14085 2573
mp 14077 14081 14086
mp 13792 14076 14087
mp 13786 13787 14088
intro 14089
mp 186 14090 6949
intro 14091
dne 14092
intro 14093
intro 14094
intro 14095
gen 14096
gen 14097
gen 14098
gen 14099
gen 14100
gen 14101
mp 747 13780 14102
intro 14103
+ 5 281
= 14105 127
spec 4746 281 2573
* 5 599
+ 17 14108
= 14109 1
spec 3102 281 3103
subst 14110 282 127 13562 14111
mp 14106 14107 14112
intro 14113
mp 4748 2573 14114
intro 14115
gen 14116
mp 285 13557 14117
intro 14118
dne 14119
intro 14120
gen 14121
gen 14122
gen 14123
gen 14124
mp 727 14104 14125
intro 14126
s 7736
* 14128 1
* 12855 17
s 14130
= 14129 14131
imp 14132 89
all 14133
imp 14134 89
imp 1543 14135
all 14136
imp 14137 89
all 14138
imp 204 547
imp 379 14140
all 14141
* 6 270
s 14143
* 14144 1
* 11502 17
s 14146
= 14145 14147
imp 14148 89
all 14149
imp 14150 89
imp 594 14151
all 14152
imp 14153 89
all 14154
imp 14155 89
imp 14142 14156
imp 539 14157
spec 613 17 2573
spec 14158 5 14159
mp 664 14160 2573
mp 671 14161 2573
+ 12860 112
= 5 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 13420 14168
imp 14169 89
imp 844 12516
imp 274 14171
all 14172
all 14173
imp 14174 89
imp 14170 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
s 13559
* 598 399
+ 14182 17
* 14181 14183
+ 399 14184
= 14185 633
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 631 14190
imp 14191 89
* 12886 112
s 14193
* 12885 689
+ 14195 127
* 14194 14196
+ 689 14197
= 14198 691
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
imp 688 14203
imp 14204 89
imp 698 14205
imp 682 14206
all 14207
all 14208
imp 14209 89
imp 14192 14210
imp 14211 89
s 497
* 275 127
+ 14214 5
* 14213 14215
+ 127 14216
spec 14178 14217 2573
= 25 598
imp 14219 89
all 14220
imp 14221 89
imp 121 11728
spec 175 5 2573
spec 14223 275 14224
= 128 598
imp 14226 89
all 14227
imp 14228 89
imp 2997 121
imp 5436 14230
spec 6562 112 6563
spec 14231 275 14232
mp 3081 14233 2573
+ 11404 1
= 14235 598
imp 14236 89
all 14237
imp 14238 89
= 128 11404
imp 14240 89
all 14241
imp 14242 89
* 51 399
= 1283 14244
imp 14245 89
all 14246
imp 14247 89
+ 14244 1
= 14249 5
imp 14250 89
all 14251
imp 14252 89
imp 14253 2997
imp 14248 14254
imp 108 6382
imp 1903 14256
all 14257
spec 125 112 2573
spec 14258 2817 14259
spec 14255 275 14260
= 112 2817
spec 8275 2817 8276
= 1 11404
spec 56 112 2573
refl 2817
law 14266
subst 14264 2817 112 14265 14267
mp 14262 14263 14268
mp 14243 14261 14269
= 14249 317
imp 14271 89
all 14272
imp 14273 89
imp 2997 14274
imp 7623 14275
= 243 729
imp 14277 89
all 14278
imp 14279 89
+ 2815 1
= 14281 1059
imp 14282 89
all 14283
imp 14284 89
imp 108 14285
imp 14280 14286
all 14287
= 14281 148
imp 14289 89
all 14290
imp 14291 89
imp 108 14292
imp 664 14293
all 14294
all 14295
spec 157 51 2573
spec 14296 168 14297
spec 14288 112 14298
spec 14276 112 14299
spec 435 17 2573
mp 7619 14300 14301
mp 5161 14302 5409
mp 14239 14270 14303
mp 14229 14234 14304
mp 14222 14225 14305
mp 631 2573 14306
* 1 14215
+ 14308 127
* 14309 276
+ 14310 5
= 14217 14311
spec 14187 14309 2573
s 641
* 14314 14183
+ 399 14315
* 1 14183
+ 14317 399
* 14318 599
+ 14319 17
= 14316 14320
s 13421
* 12854 270
+ 14323 5
* 14322 14324
+ 270 14325
* 1 14324
+ 14327 270
* 14328 12855
+ 14329 5
= 14326 14330
all 14331
s 13444
* 12885 17
+ 14334 5
* 14333 14335
+ 17 14336
* 1 14335
+ 14338 17
* 14339 12886
+ 14340 5
= 14337 14341
all 14342
all 14343
spec 626 275 2573
spec 14344 127 14345
spec 14332 5 14346
spec 14321 1 14347
mp 14312 14313 14348
intro 14349
mp 14189 14307 14350
intro 14351
mp 14192 2573 14352
= 13499 14197
imp 14354 89
all 14355
imp 14356 89
* 12060 1
= 14358 5
imp 14359 89
all 14360
imp 14361 89
= 4510 12097
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
imp 12096 14367
imp 14368 89
imp 14362 14369
imp 12104 14370
+ 14323 112
* 14131 14372
= 169 12106
imp 14374 89
all 14375
imp 14376 89
+ 12111 17
= 868 14378
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 14377 14383
imp 14384 89
* 12106 1
= 14386 5
imp 14387 89
all 14388
imp 14389 89
= 4532 14378
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14377 14395
imp 14396 89
imp 14390 14397
imp 14385 14398
all 14399
= 169 12631
imp 14401 89
all 14402
imp 14403 89
+ 12636 17
= 1292 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14404 14410
imp 14411 89
* 12631 1
= 14413 5
imp 14414 89
all 14415
imp 14416 89
+ 1292 5
= 14418 14405
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 14404 14423
imp 14424 89
imp 14417 14425
imp 14412 14426
all 14427
all 14428
= 1959 633
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 631 14434
imp 14435 89
+ 1959 5
= 14437 633
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 631 14442
imp 14443 89
imp 645 14444
imp 14436 14445
all 14446
all 14447
all 14448
spec 659 270 2573
spec 14449 399 14450
spec 14429 5 14451
spec 14400 1 14452
spec 14371 14373 14453
mp 698 14454 2573
= 13499 14194
imp 14456 89
all 14457
imp 14458 89
* 933 689
s 14460
* 14461 127
s 14462
= 14358 14463
imp 14464 89
all 14465
imp 14466 89
* 14463 5
= 14358 14468
imp 14469 89
all 14470
imp 14471 89
imp 14467 14472
= 14386 17
imp 14474 89
all 14475
imp 14476 89
= 14386 69
imp 14478 89
all 14479
imp 14480 89
imp 14477 14481
all 14482
spec 456 14128 2573
spec 14483 14131 14484
spec 14473 14372 14485
* 6 689
s 14487
* 14488 1
= 14489 14463
imp 14490 89
all 14491
imp 14492 89
imp 1776 14493
spec 14494 5 2573
mp 682 14495 2573
mp 14459 14486 14496
mp 14357 14455 14497
intro 14498
intro 14499
gen 14500
gen 14501
mp 14209 14353 14502
intro 14503
mp 14212 14218 14504
intro 14505
mp 14180 2573 14506
intro 14507
gen 14508
mp 14139 14162 14509
intro 14510
dne 14511
intro 14512
intro 14513
intro 14514
gen 14515
gen 14516
gen 14517
gen 14518
mp 722 14127 14519
intro 14520
mp 631 2573 2573
intro 14522
intro 14523
mp 639 2573 14524
intro 14525
dne 14526
mp 631 2573 14527
mp 637 2573 2573
intro 14529
intro 14530
mp 639 2573 14531
intro 14532
dne 14533
+ 270 17
= 14535 14163
imp 14536 89
all 14537
imp 14538 89
= 13421 17
imp 14540 89
all 14541
+ 689 112
+ 12891 127
= 14543 14544
imp 14545 89
all 14546
imp 14547 89
* 8 12855
+ 14549 112
= 14535 14550
spec 14546 8 2573
* 18 12886
+ 14553 127
= 7128 14554
* 5 12855
+ 14556 112
= 1 689
refl 270
law 14559
subst 14558 270 14557 2573 14560
* 17 12886
+ 14562 127
+ 14563 1
= 14564 14554
* 12886 5
= 1 14566
refl 13421
law 14568
subst 14567 13421 17 2573 14569
subst 1468 17 13421 14570 3052
+ 14563 14566
= 14572 1
* 127 399
* 1 14574
* 5 14574
+ 400 112
+ 14576 14577
+ 5 14578
+ 7844 14579
+ 14575 14580
+ 1 14581
= 1 14554
= 14554 1
+ 14576 400
+ 5 14585
+ 7844 14586
+ 14575 14587
+ 1 14588
+ 14589 112
* 399 270
* 5 14591
* 17 14591
+ 14593 10393
+ 17 14594
+ 981 14595
+ 14592 14596
+ 5 14597
+ 14598 127
= 14599 1
+ 14588 112
+ 1 14601
+ 14597 127
+ 5 14603
= 14604 8
= 14603 1
+ 14587 112
+ 14575 14607
+ 14596 127
+ 14592 14609
+ 14592 1
= 14610 14611
= 14609 1
+ 14586 112
+ 7844 14614
+ 14595 127
+ 981 14616
= 14617 8548
= 14616 1
+ 14585 112
+ 5 14620
+ 14594 127
+ 17 14622
= 14623 25
+ 14594 1
+ 10393 1
+ 14593 14626
= 14625 14627
* 270 689
* 112 14629
+ 14630 5
+ 14631 1
+ 14630 8
= 14632 14633
all 14634
spec 23 14576 2573
spec 14635 400 14636
spec 14628 112 14637
refl 14621
law 14639
subst 14624 14620 14578 14638 14640
+ 14595 1
+ 17 14625
= 14642 14643
+ 112 8
= 159 14645
all 14646
spec 23 5 2573
spec 14647 14585 14648
spec 14644 112 14649
subst 14619 14621 14579 14641 14650
refl 14615
law 14652
subst 14618 14614 14579 14651 14653
+ 14596 1
+ 981 14642
= 14655 14656
+ 8553 5
+ 14658 1
+ 8553 8
= 14659 14660
all 14661
spec 23 7844 2573
spec 14662 14586 14663
spec 14657 112 14664
subst 14613 14615 14580 14654 14665
refl 14608
law 14667
subst 14612 14607 14580 14666 14668
+ 14597 1
+ 14592 14655
= 14670 14671
* 17 14629
+ 14673 5
+ 14674 1
+ 14673 8
= 14675 14676
all 14677
spec 23 14575 2573
spec 14678 14587 14679
spec 14672 112 14680
subst 14606 14608 14581 14669 14681
refl 14602
law 14683
subst 14605 14601 14581 14682 14684
+ 14598 1
+ 5 14670
= 14686 14687
spec 23 1 2573
spec 22 14588 14689
spec 14688 112 14690
subst 14600 14602 14582 14685 14691
= 14554 7777
= 14553 1
+ 14574 399
+ 51 14695
* 13 14696
+ 14591 270
+ 51 14698
* 8219 14699
= 14700 1
+ 14575 7844
+ 1 14702
+ 14703 14586
+ 14592 981
+ 5 14705
+ 14706 14595
= 14707 1
+ 14702 14586
+ 1 14709
+ 14705 14595
+ 5 14711
= 14712 8
+ 14705 1
+ 14592 8548
= 14714 14715
spec 14678 7844 14679
spec 14716 14586 14717
refl 14710
law 14719
subst 14713 14709 14588 14718 14720
+ 14706 1
+ 5 14714
= 14722 14723
spec 22 14702 14689
spec 14724 14586 14725
subst 14708 14710 14589 14721 14726
* 1 14696
* 5 14696
+ 14728 14729
* 5 14699
* 17 14699
+ 14731 14732
= 14733 1
+ 14703 14729
+ 14706 14732
= 14736 14722
= 14732 1
* 5 51
* 5 14695
+ 14739 14740
* 17 14698
+ 7132 14742
= 14743 1
+ 5 14740
+ 17 14742
= 14746 25
+ 14591 1
* 17 14748
+ 14593 70
= 14749 14750
* 112 8
+ 148 445
= 14752 14753
all 14754
spec 74 5 2573
spec 14755 14574 14756
spec 14751 399 14757
refl 14745
law 14759
subst 14747 14740 14585 14758 14760
+ 1 14742
= 14743 14762
refl 14741
law 14764
subst 14763 14739 5 9635 14765
subst 14744 14745 14586 14761 14766
* 17 243
+ 7132 70
= 14768 14769
spec 14755 51 14756
spec 14770 14695 14771
subst 14738 14741 14586 14767 14772
refl 14735
law 14774
subst 14737 14729 14586 14773 14775
+ 1 14732
= 14733 14777
= 14731 1
* 1 14695
+ 52 14780
* 5 14698
+ 14739 14782
= 14783 1
+ 1 14780
+ 5 14782
= 14786 8
* 5 14748
+ 14592 59
= 14788 14789
spec 74 1 2573
spec 73 14574 14791
spec 14790 399 14792
refl 14785
law 14794
subst 14787 14780 14702 14793 14795
+ 1 14782
= 14783 14797
spec 53 1 2573
refl 14781
law 14800
subst 14798 52 1 14799 14801
subst 14784 14785 14703 14796 14802
* 5 243
+ 14739 59
= 14804 14805
spec 73 51 14791
spec 14806 14695 14807
subst 14779 14781 14703 14803 14808
refl 14730
law 14810
subst 14778 14728 14703 14809 14811
subst 14734 14735 14704 14776 14812
* 8219 1
+ 59 70
= 14814 14815
spec 80 1 2573
spec 79 5 14817
spec 14816 14696 14818
subst 14701 14730 14704 14813 14819
subst 14701 14704 14589 14727 14820
* 13 12855
* 8219 12886
= 14823 14814
= 12886 1
+ 14695 51
+ 14698 51
= 14827 1
+ 51 399
+ 14574 14829
+ 14591 243
+ 51 14748
= 14831 14832
+ 14629 8
+ 14629 1
+ 5 14835
= 14834 14836
all 14837
spec 34 14574 2573
spec 14838 51 14839
spec 14833 399 14840
+ 14574 9950
+ 270 51
+ 14591 14843
= 14844 14748
+ 1 270
= 1899 14846
spec 15 399 2573
spec 14847 51 14848
refl 14842
law 14850
subst 14845 9950 14829 14849 14851
+ 14698 1
+ 14591 1899
= 14853 14854
+ 14629 5
+ 14856 1
= 14857 14834
all 14858
spec 23 14574 2573
spec 14859 399 14860
spec 14855 51 14861
subst 14828 14842 14830 14852 14862
subst 14828 14830 14696 14841 14863
s 14695
= 1 14827
+ 14695 0
s 14867
+ 14698 0
s 14869
= 14870 193
add0 14695
law 14872
refl 14868
law 14874
subst 14871 14867 14695 14873 14875
addS 14695 0
law 14877
subst 14828 14868 14865 14876 14878
refl 14826
law 14880
subst 14866 14826 14865 14879 14881
= 12886 193
= 12885 1
* 9936 399
* 14829 270
= 14886 1
+ 399 14574
spec 14847 14574 14848
+ 14244 14574
* 51 270
+ 14891 14591
+ 1 14591
= 14892 14893
spec 56 399 2573
refl 14890
law 14896
subst 14894 14244 399 14895 14897
* 14829 1
+ 55 4704
= 14899 14900
spec 2639 127 2640
spec 14901 399 14902
subst 14887 14890 14888 14898 14903
subst 14887 14888 14695 14889 14904
= 12885 9693
= 729 1
= 1 9950
= 9950 1
+ 127 0
s 14910
= 9560 193
add0 127
law 14913
refl 14911
law 14915
subst 14912 14910 127 14914 14916
addS 127 0
law 14918
subst 14909 14911 316 14917 14919
refl 9948
law 14921
subst 14908 9948 316 14920 14922
subst 14907 9948 9936 9953 14923
refl 12854
law 14925
subst 14906 316 9936 14924 14926
subst 14884 14885 14695 14905 14927
refl 12855
law 14929
subst 14883 12854 14695 14928 14930
subst 14825 14865 14826 14882 14931
subst 14825 14826 14696 14864 14932
refl 14822
law 14934
subst 14824 12855 14696 14933 14935
= 14553 12891
spec 3102 1 3103
refl 14549
law 14939
subst 14937 8 13 14938 14940
subst 14694 14822 14697 14936 14941
subst 14694 14697 14589 14821 14942
refl 14550
law 14944
subst 14693 14549 14589 14943 14945
subst 14584 14590 14582 14692 14946
subst 14583 14550 14582 14947 14945
+ 14579 14703
+ 10393 127
+ 14593 14950
+ 17 14951
+ 14952 14706
= 14953 1
+ 7844 14578
+ 14575 14955
+ 1 14956
+ 5 14957
+ 981 14951
+ 14592 14959
+ 5 14960
+ 17 14961
= 14962 1
+ 5 14956
+ 1 14964
+ 17 14960
+ 5 14966
= 14967 8
= 14966 1
+ 5 14955
+ 14575 14970
+ 17 14959
+ 14592 14972
= 14973 14611
+ 17 8548
+ 981 25
= 14975 14976
+ 5 113
= 14645 14978
all 14979
spec 34 5 2573
spec 14980 7844 14981
spec 14977 14578 14982
refl 14971
law 14984
subst 14974 14970 14580 14983 14985
+ 17 14611
+ 14592 25
= 14987 14988
spec 14980 14575 14981
spec 14989 14955 14990
subst 14969 14971 14581 14986 14991
refl 14965
law 14993
subst 14968 14964 14581 14992 14994
spec 14980 1 14981
spec 32 14956 14996
subst 14963 14965 14582 14995 14997
+ 14578 14703
+ 5 14999
+ 14951 14706
+ 17 15001
= 15002 25
= 15001 1
+ 7844 14577
+ 14575 15005
+ 1 15006
+ 14576 15007
+ 981 14950
+ 14592 15009
+ 5 15010
+ 14593 15011
= 15012 1
+ 14576 15006
+ 1 15014
+ 14593 15010
+ 5 15016
= 15017 8
= 15016 1
+ 14576 15005
+ 14575 15020
+ 14593 15009
+ 14592 15022
= 15023 14611
+ 14593 8548
+ 14593 1
+ 981 15026
= 15025 15027
+ 14630 1
+ 5 15029
= 14633 15030
all 15031
spec 34 14576 2573
spec 15032 7844 15033
spec 15028 14577 15034
refl 15021
law 15036
subst 15024 15020 14955 15035 15037
+ 14593 14611
+ 14592 15026
= 15039 15040
spec 15032 14575 15033
spec 15041 15005 15042
subst 15019 15021 14956 15038 15043
refl 15015
law 15045
subst 15018 15014 14956 15044 15046
+ 14593 8
+ 5 15026
= 15048 15049
spec 15032 1 15033
spec 15050 15006 15051
subst 15013 15015 14957 15047 15052
+ 14577 14703
+ 14576 15054
+ 14950 14706
+ 14593 15056
= 15057 15026
= 15056 1
+ 7844 112
+ 14575 15060
+ 1 15061
+ 400 15062
+ 981 127
+ 14592 15064
+ 5 15065
+ 10393 15066
= 15067 1
+ 400 15061
+ 1 15069
+ 10393 15065
+ 5 15071
= 15072 8
= 15071 1
+ 400 15060
+ 14575 15075
+ 10393 15064
+ 14592 15077
= 15078 14611
+ 10393 8548
+ 981 14626
= 15080 15081
+ 11125 8
+ 11125 1
+ 5 15084
= 15083 15085
all 15086
spec 34 400 2573
spec 15087 7844 15088
spec 15082 112 15089
refl 15076
law 15091
subst 15079 15075 15005 15090 15092
+ 10393 14611
+ 14592 14626
= 15094 15095
spec 15087 14575 15088
spec 15096 15060 15097
subst 15074 15076 15006 15093 15098
refl 15070
law 15100
subst 15073 15069 15006 15099 15101
+ 10393 8
+ 5 14626
= 15103 15104
spec 15087 1 15088
spec 15105 15061 15106
subst 15068 15070 15007 15102 15107
+ 112 14703
+ 400 15109
+ 127 14706
+ 10393 15111
= 15112 14626
= 15111 1
+ 112 14702
+ 1 15115
+ 127 14705
+ 5 15117
= 15118 8
= 15117 1
+ 112 7844
+ 14575 15121
+ 127 981
+ 14592 15123
= 15124 14611
= 128 7777
spec 15 112 2573
spec 15126 7844 15127
refl 15122
law 15129
subst 15125 15121 15060 15128 15130
+ 127 14611
+ 14592 128
= 15132 15133
+ 399 8
+ 5 1283
= 15135 15136
all 15137
spec 34 112 2573
spec 15138 14575 15139
spec 15134 7844 15140
subst 15120 15122 15061 15131 15141
refl 15116
law 15143
subst 15119 15115 15061 15142 15144
spec 15138 1 15139
spec 9943 14702 15146
subst 15114 15116 15062 15145 15147
refl 15110
law 15149
subst 15113 15109 15062 15148 15150
+ 14950 1
+ 10393 128
= 15152 15153
+ 11125 5
+ 15155 1
= 15156 15083
all 15157
spec 23 400 2573
spec 15158 112 15159
spec 15154 14703 15160
subst 15059 15110 15063 15151 15161
subst 15059 15063 15007 15108 15162
refl 15055
law 15164
subst 15058 15054 15007 15163 15165
+ 14951 1
+ 14593 15152
= 15167 15168
spec 14635 14577 14636
spec 15169 14703 15170
subst 15004 15055 15008 15166 15171
subst 15004 15008 14957 15053 15172
refl 15000
law 15174
subst 15003 14999 14957 15173 15175
+ 14952 1
+ 17 15167
= 15177 15178
spec 14647 14578 14648
spec 15179 14703 15180
subst 14954 15000 14958 15176 15181
subst 14954 14958 14582 14998 15182
+ 14579 13421
+ 14952 14566
= 15185 15177
= 14566 1
* 14696 1
* 14699 5
= 15189 1
* 14695 1
+ 55 15191
* 14698 5
+ 255 15193
= 15194 1
+ 1 15191
+ 5 15193
= 15197 8
= 15193 1
* 14574 1
+ 15200 4704
* 14591 5
+ 15202 4568
= 15203 1
+ 14575 4704
+ 14592 4568
= 15206 14611
* 270 1
= 15208 9693
spec 66 399 2573
spec 15209 1 15210
refl 15205
law 15212
subst 15207 4704 7844 15211 15213
+ 1 4568
= 15203 15215
= 15202 1
* 127 7844
* 399 981
= 15219 1
* 9062 399
* 400 1
* 5 4704
= 15222 15223
spec 85 127 9822
spec 15224 399 15225
* 7152 399
* 6799 270
= 15228 9693
= 4704 7844
spec 66 127 2573
spec 15230 1 15231
refl 15227
law 15233
subst 15229 7152 9062 15232 15234
= 1 15228
* 4568 1
* 270 59
= 15237 15238
all 15239
spec 86 127 2573
spec 15240 1 15241
spec 9838 399 15242
subst 15236 15227 15218 15243 15234
subst 15220 15227 15221 15235 15244
subst 15220 15221 14575 15226 15245
* 127 4704
* 399 4568
= 15248 4704
refl 15247
law 15250
subst 15249 4704 7844 15211 15251
* 14591 1
* 399 15208
= 15253 15254
spec 15240 399 15241
spec 15255 1 15256
subst 15217 15247 15218 15252 15257
subst 15217 15218 14575 15246 15258
refl 15201
law 15260
subst 15216 15200 14575 15259 15261
subst 15204 15205 14702 15214 15262
* 14698 1
+ 15253 15208
= 15264 15265
* 14856 1
* 14629 1
+ 15268 59
= 15267 15269
all 15270
spec 80 14574 2573
spec 15271 399 15272
spec 15266 1 15273
subst 15199 15201 14702 15263 15274
refl 15196
law 15276
subst 15198 15191 14702 15275 15277
+ 1 15193
= 15194 15279
refl 15192
law 15281
subst 15280 55 1 8510 15282
subst 15195 15196 14703 15278 15283
* 14699 1
+ 55 15264
= 15285 15286
spec 2639 14695 2640
spec 15287 1 15288
subst 15190 15192 14703 15284 15289
= 14566 64
subst 15291 12855 14696 14933 14569
subst 15187 15188 14703 15290 15292
refl 15184
law 15294
subst 15186 13421 14703 15293 15295
+ 1 14566
= 14572 15297
= 14563 1
= 14563 7777
= 14562 1
= 14562 70
refl 14556
law 15303
subst 15302 12855 14696 14933 15304
subst 15301 14729 14586 14773 15305
refl 14557
law 15307
subst 15300 14556 14586 15306 15308
subst 15299 14614 14579 14651 15309
+ 14557 13421
refl 15311
law 15312
subst 15298 14557 14579 15310 15313
subst 14573 15184 14949 15296 15314
subst 14573 14949 14582 15183 15315
subst 14573 14582 14550 14948 15316
subst 14565 13421 17 14571 15317
subst 14555 14557 270 14561 15318
mp 14551 14552 15319
intro 15320
mp 14548 2573 15321
intro 15322
gen 15323
mp 14542 2573 15324
intro 15325
dne 15326
mp 14539 2573 15327
intro 15328
gen 15329
mp 636 14534 15330
intro 15331
dne 15332
mp 650 14528 15333
intro 15334
intro 15335
intro 15336
gen 15337
gen 15338
gen 15339
gen 15340
gen 15341
mp 660 14521 15342
intro 15343
* 318 1511
+ 112 15345
= 15346 1
* 1 1662
* 1 7022
* 112 112
* 17 15350
* 1 15351
+ 17 7022
+ 5 15353
+ 15352 15354
+ 15349 15355
+ 15348 15356
+ 64 15357
* 5 1511
+ 15359 112
* 15360 316
+ 15361 17
= 1 15362
= 15362 1
+ 15352 15353
+ 15349 15365
+ 15348 15366
+ 64 15367
+ 15368 5
* 5 11264
* 5 8511
* 127 127
* 112 15372
* 5 15373
+ 112 8511
+ 15374 15375
+ 15371 15376
+ 15370 15377
+ 7010 15378
+ 15379 17
= 15380 1
+ 15367 5
+ 64 15382
+ 15378 17
+ 7010 15384
= 15385 7021
= 15384 1
+ 15366 5
+ 15348 15388
+ 15377 17
+ 15370 15390
+ 15370 1
= 15391 15392
= 15390 1
+ 15365 5
+ 15349 15395
+ 15376 17
+ 15371 15397
+ 15371 1
= 15398 15399
= 15397 1
+ 15353 5
+ 15352 15402
+ 15375 17
+ 15374 15404
+ 15374 1
= 15405 15406
= 15404 1
+ 5 7022
+ 17 15409
+ 112 25
+ 17 113
= 15411 15412
spec 9944 5 9945
spec 15413 7022 15414
+ 7022 5
+ 17 15416
+ 8511 17
+ 112 15418
= 15419 113
+ 8511 1
+ 1 8511
= 15421 15422
spec 15 7022 2573
spec 15423 5 15424
refl 15417
law 15426
subst 15420 15416 15409 15425 15427
+ 15375 1
+ 112 15421
= 15429 15430
spec 9961 7022 9962
spec 15431 5 15432
subst 15408 15417 15410 15428 15433
subst 15408 15410 15354 15415 15434
refl 15403
law 15436
subst 15407 15402 15354 15435 15437
+ 15376 1
+ 15374 15429
= 15439 15440
* 399 399
* 127 15442
* 17 15443
+ 15444 5
+ 15445 1
+ 15444 8
= 15446 15447
all 15448
spec 23 15352 2573
spec 15449 15353 15450
spec 15441 5 15451
subst 15401 15403 15355 15438 15452
refl 15396
law 15454
subst 15400 15395 15355 15453 15455
+ 15377 1
+ 15371 15439
= 15457 15458
* 17 14574
+ 15460 5
+ 15461 1
+ 15460 8
= 15462 15463
all 15464
spec 23 15349 2573
spec 15465 15365 15466
spec 15459 5 15467
subst 15394 15396 15356 15456 15468
refl 15389
law 15470
subst 15393 15388 15356 15469 15471
+ 15378 1
+ 15370 15457
= 15473 15474
* 17 941
+ 15476 5
+ 15477 1
+ 15476 8
= 15478 15479
all 15480
spec 23 15348 2573
spec 15481 15366 15482
spec 15475 5 15483
subst 15387 15389 15357 15472 15484
refl 15383
law 15486
subst 15386 15382 15357 15485 15487
+ 15379 1
+ 7010 15473
= 15489 15490
+ 15416 1
+ 7022 8
= 15492 15493
all 15494
spec 23 64 2573
spec 15495 15367 15496
spec 15491 5 15497
subst 15381 15383 15358 15488 15498
= 15362 42
= 15361 1
+ 15349 17
+ 64 15502
* 15503 9887
+ 15371 112
+ 7010 15505
* 15506 9936
= 15507 1
+ 64 15348
+ 15509 15366
+ 7010 15370
+ 15511 1
+ 7010 15392
= 15512 15513
spec 15495 15348 15496
spec 15514 15366 15515
* 64 9887
* 15502 9887
+ 15517 15518
* 7010 9936
* 15505 9936
+ 15520 15521
= 15522 1
+ 15509 15518
+ 15511 15521
= 15525 15512
= 15521 1
+ 15349 15352
+ 15528 15353
+ 15371 15374
+ 15530 1
+ 15371 15406
= 15531 15532
spec 15465 15352 15466
spec 15533 15353 15534
* 15349 9887
* 17 9887
+ 15536 15537
* 15371 9936
* 112 9936
+ 15539 15540
= 15541 1
+ 15528 15537
+ 15530 15540
= 15544 15531
= 15540 1
+ 7132 7022
+ 7134 8511
= 15548 15422
refl 15547
law 15550
subst 15549 7132 17 7143 15551
spec 7150 112 7157
subst 15546 15547 15353 15552 15553
refl 15543
law 15555
subst 15545 15537 15353 15554 15556
+ 1 15540
= 15541 15558
= 15539 1
* 15349 51
* 15349 112
+ 15561 15562
* 15371 51
* 15371 127
+ 15564 15565
= 15566 1
+ 15349 15562
+ 15371 15565
= 15569 15399
= 15565 1
* 7022 112
* 1 15572
* 8511 127
* 5 15574
= 15575 59
* 8511 1
* 112 7152
= 15577 15578
all 9835
spec 86 17 2573
spec 15580 112 15581
spec 15579 112 15582
refl 15573
law 15584
subst 15576 15572 15351 15583 15585
* 15371 1
* 5 15577
= 15587 15588
spec 85 7022 9822
spec 15589 112 15590
subst 15571 15573 15352 15586 15591
refl 15568
law 15593
subst 15570 15562 15352 15592 15594
+ 1 15565
= 15566 15596
spec 53 15349 2573
refl 15563
law 15599
subst 15597 15561 15349 15598 15600
subst 15567 15568 15528 15595 15601
* 15371 243
+ 15564 15587
= 15603 15604
* 15460 8
* 15460 5
* 15460 1
+ 15607 15608
= 15606 15609
all 15610
spec 74 15349 2573
spec 15611 51 15612
spec 15605 112 15613
subst 15560 15563 15528 15602 15614
refl 15538
law 15616
subst 15559 15536 15528 15615 15617
subst 15542 15543 15529 15557 15618
* 15505 1
+ 15587 445
= 15620 15621
* 15461 1
+ 15608 59
= 15623 15624
all 15625
spec 80 15349 2573
spec 15626 17 15627
spec 15622 9887 15628
subst 15527 15538 15529 15619 15629
subst 15527 15529 15366 15535 15630
refl 15524
law 15632
subst 15526 15518 15366 15631 15633
+ 1 15521
= 15522 15635
= 15520 1
* 64 51
* 64 112
+ 15638 15639
* 7010 51
* 7010 127
+ 15641 15642
= 15643 1
+ 64 15639
+ 7010 15642
= 15646 7021
* 7010 1
* 5 70
= 15648 15649
spec 85 5 9822
spec 15650 112 15651
refl 15645
law 15653
subst 15647 15639 15348 15652 15654
+ 1 15642
= 15643 15656
spec 53 64 2573
refl 15640
law 15659
subst 15657 15638 64 15658 15660
subst 15644 15645 15509 15655 15661
* 7010 243
+ 15641 15648
= 15663 15664
* 7022 8
* 7022 5
* 7022 1
+ 15667 15668
= 15666 15669
all 15670
spec 74 64 2573
spec 15671 51 15672
spec 15665 112 15673
subst 15637 15640 15509 15662 15674
refl 15519
law 15676
subst 15636 15517 15509 15675 15677
subst 15523 15524 15510 15634 15678
* 15506 1
+ 15648 15620
= 15680 15681
* 15416 1
+ 15668 59
= 15683 15684
all 15685
spec 80 64 2573
spec 15686 15502 15687
spec 15682 9887 15688
subst 15508 15519 15510 15679 15689
subst 15508 15510 15368 15516 15690
* 15503 314
* 15506 316
= 15693 15680
spec 15126 51 15127
= 1 9948
= 9948 1
= 14911 193
add0 112
law 15699
refl 9916
law 15701
subst 15698 9667 112 15700 15702
addS 112 0
law 15704
subst 15697 9916 314 15703 15705
refl 9913
law 15707
subst 15696 9913 314 15706 15708
subst 7004 9913 9887 15695 15709
refl 15692
law 15711
subst 15694 314 9887 15710 15712
* 1 316
= 15361 15714
= 15360 1
+ 64 15349
+ 15717 17
+ 7010 15371
+ 15719 1
+ 7010 15399
= 15720 15721
spec 15495 15349 15496
spec 15722 17 15723
= 15360 7128
= 15359 1
* 1 15409
* 5 25
+ 7010 59
= 15728 15729
spec 73 5 14791
spec 15730 7022 15731
= 15359 59
= 1511 1
= 1511 42
spec 9826 17 9827
refl 616
law 15737
subst 15735 528 7022 15736 15738
subst 15734 15416 15409 15425 15739
refl 619
law 15741
subst 15733 616 15409 15740 15742
subst 15726 15727 15717 15732 15743
refl 620
law 15745
subst 15725 619 15717 15744 15746
subst 15716 15718 15503 15724 15747
refl 621
law 15749
subst 15715 620 15503 15748 15750
subst 15501 15692 15504 15713 15751
subst 15501 15504 15368 15691 15752
refl 622
law 15754
subst 15500 621 15368 15753 15755
subst 15364 15369 15358 15499 15756
subst 15363 622 15358 15757 15755
+ 15352 15409
+ 15349 15759
+ 15348 15760
+ 64 15761
+ 17 15762
+ 17 8511
+ 15374 15764
+ 15371 15765
+ 15370 15766
+ 7010 15767
+ 112 15768
= 15769 1
+ 17 15761
+ 64 15771
+ 112 15767
+ 7010 15773
= 15774 7021
= 15773 1
+ 17 15760
+ 15348 15777
+ 112 15766
+ 15370 15779
= 15780 15392
= 15779 1
+ 17 15759
+ 15349 15783
+ 112 15765
+ 15371 15785
= 15786 15399
= 15785 1
+ 15352 15410
+ 112 15764
+ 15374 15790
= 15791 15406
refl 15789
law 15793
subst 15792 15410 15354 15415 15794
+ 112 15406
+ 15374 113
= 15796 15797
spec 9944 15352 9945
spec 15798 15409 15799
subst 15788 15789 15355 15795 15800
refl 15784
law 15802
subst 15787 15783 15355 15801 15803
+ 112 15399
+ 15371 113
= 15805 15806
spec 9944 15349 9945
spec 15807 15759 15808
subst 15782 15784 15356 15804 15809
refl 15778
law 15811
subst 15781 15777 15356 15810 15812
+ 112 15392
+ 15370 113
= 15814 15815
spec 9944 15348 9945
spec 15816 15760 15817
subst 15776 15778 15357 15813 15818
refl 15772
law 15820
subst 15775 15771 15357 15819 15821
+ 112 7021
+ 7010 113
= 15823 15824
spec 9944 64 9945
spec 15825 15761 15826
subst 15770 15772 15358 15822 15827
= 15346 113
= 15345 1
+ 1 1086
+ 51 15831
* 15832 15409
+ 5 348
+ 51 15834
* 15835 15764
= 15836 1
+ 15348 15528
+ 64 15838
+ 15409 15839
+ 15370 15530
+ 7010 15841
+ 15764 15842
= 15843 1
+ 15352 7022
+ 15349 15845
+ 15348 15846
+ 64 15847
+ 5 15848
+ 15374 8511
+ 15371 15850
+ 15370 15851
+ 7010 15852
+ 17 15853
= 15854 1
+ 5 15847
+ 64 15856
+ 17 15852
+ 7010 15858
= 15859 7021
= 15858 1
+ 5 15846
+ 15348 15862
+ 17 15851
+ 15370 15864
= 15865 15392
= 15864 1
+ 5 15845
+ 15349 15868
+ 17 15850
+ 15371 15870
= 15871 15399
+ 17 15406
+ 15374 25
= 15873 15874
spec 14980 15352 14981
spec 15875 7022 15876
refl 15869
law 15878
subst 15872 15868 15759 15877 15879
+ 17 15399
+ 15371 25
= 15881 15882
spec 14980 15349 14981
spec 15883 15845 15884
subst 15867 15869 15760 15880 15885
refl 15863
law 15887
subst 15866 15862 15760 15886 15888
+ 17 15392
+ 15370 25
= 15890 15891
spec 14980 15348 14981
spec 15892 15846 15893
subst 15861 15863 15761 15889 15894
refl 15857
law 15896
subst 15860 15856 15761 15895 15897
+ 17 7021
+ 7010 25
= 15899 15900
spec 14980 64 14981
spec 15901 15847 15902
subst 15855 15857 15762 15898 15903
+ 7022 15839
+ 5 15905
+ 8511 15842
+ 17 15907
= 15908 25
= 15907 1
+ 7022 15838
+ 64 15911
+ 8511 15841
+ 7010 15913
= 15914 7021
= 15913 1
+ 7022 15528
+ 15348 15917
+ 8511 15530
+ 15370 15919
= 15920 15392
= 15919 1
+ 7022 15352
+ 15349 15923
+ 8511 15374
+ 15371 15925
= 15926 15399
spec 15423 15352 15424
refl 15924
law 15929
subst 15927 15923 15845 15928 15930
+ 8511 15399
+ 15371 15421
= 15932 15933
+ 14574 8
+ 14574 1
+ 5 15936
= 15935 15937
all 15938
spec 34 7022 2573
spec 15939 15349 15940
spec 15934 15352 15941
subst 15922 15924 15846 15931 15942
refl 15918
law 15944
subst 15921 15917 15846 15943 15945
+ 8511 15392
+ 15370 15421
= 15947 15948
spec 15939 15348 15940
spec 15949 15528 15950
subst 15916 15918 15847 15946 15951
refl 15912
law 15953
subst 15915 15911 15847 15952 15954
+ 8511 7021
+ 7010 15421
= 15956 15957
spec 15939 64 15940
spec 15958 15838 15959
subst 15910 15912 15848 15955 15960
refl 15906
law 15962
subst 15909 15905 15848 15961 15963
+ 15764 1
+ 17 15421
= 15965 15966
spec 14647 7022 14648
spec 15967 15839 15968
subst 15844 15906 15849 15964 15969
subst 15844 15849 15762 15904 15970
* 51 15409
* 15831 15409
+ 15972 15973
* 51 15764
* 15834 15764
+ 15975 15976
= 15977 1
+ 15409 15973
+ 15764 15976
= 15980 15965
= 15976 1
+ 15348 15352
+ 15717 15983
+ 15370 15374
+ 15719 15985
= 15986 1
+ 15349 15983
+ 64 15988
+ 15371 15985
+ 7010 15990
= 15991 7021
+ 15371 15392
+ 15370 15399
= 15993 15994
+ 15460 1
+ 5 15996
= 15463 15997
all 15998
spec 34 15349 2573
spec 15999 15348 16000
spec 15995 15352 16001
refl 15989
law 16003
subst 15992 15988 15838 16002 16004
spec 15722 15983 15723
subst 15987 15989 15839 16005 16006
* 1086 15409
+ 15727 16008
* 5 15764
* 348 15764
+ 16010 16011
= 16012 1
+ 15717 16008
+ 15719 16011
= 16015 15720
= 16011 1
* 1086 5
* 1086 7022
+ 16018 16019
* 348 17
* 348 8511
+ 16021 16022
= 16023 1
+ 15348 16019
+ 15370 16022
= 16026 15392
= 16022 1
* 112 7022
* 1 16029
* 127 8511
* 5 16031
= 16032 59
= 16031 1
* 528 112
* 1510 127
= 16036 9062
refl 16035
law 16038
subst 16037 528 7022 15736 16039
= 1 16036
* 1510 1
* 127 445
= 16042 16043
spec 9839 17 9840
spec 16044 112 16045
subst 16041 16035 16029 16046 16039
subst 16034 16035 15572 16040 16047
subst 16034 15572 15351 15583 16048
refl 16030
law 16050
subst 16033 16029 15351 16049 16051
spec 9821 7022 9823
subst 16028 16030 15352 16052 16053
refl 16025
law 16055
subst 16027 16019 15352 16054 16056
+ 1 16022
= 16023 16058
= 16021 1
* 1 148
* 5 146
= 16062 59
spec 9826 5 9827
refl 16061
law 16065
subst 16063 148 1662 16064 16066
spec 9821 5 9823
subst 16060 16061 15348 16067 16068
refl 16020
law 16070
subst 16059 16018 15348 16069 16071
subst 16024 16025 15983 16057 16072
* 348 25
+ 16021 9819
= 16074 16075
* 17 399
* 16077 8
* 16077 5
* 16077 1
+ 16079 16080
= 16078 16081
all 16082
spec 74 1086 2573
spec 16083 5 16084
spec 16076 7022 16085
subst 16017 16020 15983 16073 16086
refl 16014
law 16088
subst 16016 16008 15983 16087 16089
+ 1 16011
= 16012 16091
refl 16009
law 16093
subst 16092 15727 15717 15732 16094
subst 16013 16014 15984 16090 16095
* 15834 1
+ 59 9819
= 16097 16098
spec 79 1086 14817
spec 16099 15409 16100
subst 15982 16009 15984 16096 16101
subst 15982 15984 15839 16007 16102
refl 15979
law 16104
subst 15981 15973 15839 16103 16105
+ 1 15976
= 15977 16107
= 15975 1
* 51 7022
+ 255 16110
* 51 8511
+ 2815 16112
= 16113 1
+ 5 16110
+ 17 16112
= 16116 25
spec 56 7022 2573
refl 16115
law 16119
subst 16117 16110 7022 16118 16120
+ 1 16112
= 16113 16122
spec 56 5 2573
refl 16111
law 16125
subst 16123 255 5 16124 16126
subst 16114 16115 15409 16121 16127
* 51 25
+ 2815 55
= 16129 16130
* 51 8
+ 255 55
= 16132 16133
all 16134
spec 74 51 2573
spec 16135 5 16136
spec 16131 7022 16137
subst 16109 16111 15409 16128 16138
refl 15974
law 16140
subst 16108 15972 15409 16139 16141
subst 15978 15979 15840 16106 16142
* 15835 1
+ 55 16097
= 16144 16145
spec 2639 15831 2640
spec 16146 15409 16147
subst 15837 15974 15840 16143 16148
subst 15837 15840 15762 15971 16149
* 15832 616
* 15835 1511
= 16152 16144
refl 16151
law 16154
subst 16153 616 15409 15740 16155
* 1 1511
= 15345 16157
= 318 1
+ 15831 51
+ 15834 51
= 16161 1
+ 51 1086
+ 1 16163
+ 5 243
+ 51 8
= 16165 16166
spec 34 1 2573
spec 33 51 16168
spec 16167 1086 16169
+ 1086 51
+ 1 16171
+ 348 51
+ 5 16173
= 16174 8
+ 348 1
+ 1 348
= 16176 16177
spec 15 1086 2573
spec 16178 51 16179
refl 16172
law 16181
subst 16175 16171 16163 16180 16182
+ 15834 1
+ 5 16176
= 16184 16185
spec 22 1086 14689
spec 16186 51 16187
subst 16162 16172 16164 16183 16188
subst 16162 16164 15832 16170 16189
s 15831
= 1 16161
+ 15831 0
s 16193
+ 15834 0
s 16195
= 16196 193
add0 15831
law 16198
refl 16194
law 16200
subst 16197 16193 15831 16199 16201
addS 15831 0
law 16203
subst 16162 16194 16191 16202 16204
refl 16160
law 16206
subst 16192 16160 16191 16205 16207
= 318 193
= 317 1
* 9887 1
* 9936 5
= 16212 1
+ 55 445
+ 255 1520
= 16215 1
+ 1 445
+ 5 1520
= 16218 8
refl 16217
law 16220
subst 16219 445 1086 9828 16221
+ 1 1520
= 16215 16223
refl 16214
law 16225
subst 16224 55 1 8510 16226
subst 16216 16217 15831 16222 16227
* 9936 1
+ 55 7152
= 16229 16230
spec 2639 112 2640
spec 16231 1 16232
subst 16213 16214 15831 16228 16233
= 317 64
refl 483
law 16236
subst 16235 314 9887 15710 16237
subst 16210 16211 15831 16234 16238
refl 615
law 16240
subst 16209 483 15831 16239 16241
subst 16159 16191 16160 16208 16242
subst 16159 16160 15832 16190 16243
refl 617
law 16245
subst 16158 615 15832 16244 16246
subst 15830 16151 15833 16156 16247
subst 15830 15833 15762 16150 16248
refl 618
law 16250
subst 15829 617 15762 16249 16251
subst 15347 15763 15358 15828 16252
subst 15347 15358 622 15758 16253
gen 16254
gen 16255
gen 16256
gen 16257
mp 627 15344 16258
intro 16259
imp 594 14135
all 16261
imp 16262 89
all 16263
imp 16264 89
imp 204 16265
all 16266
spec 16266 1 2573
spec 92 1 2573
mp 92 16268 16269
intro 16270
imp 482 14135
all 16272
imp 16273 89
all 16274
imp 16275 89
imp 233 16276
imp 16266 16277
all 16278
= 7 0
imp 16280 89
all 16281
imp 16282 89
imp 16283 605
all 16284
imp 16285 89
all 16286
imp 16287 89
imp 97 16288
ind 16266
s 7671
* 16291 1
* 276 0
s 16293
= 16292 16294
imp 16295 89
all 16296
imp 16297 89
imp 16283 16298
all 16299
spec 16286 0 2573
spec 181 1 2573
imp 97 186
imp 398 16303
imp 108 6936
imp 1365 16305
all 16306
spec 125 193 2573
spec 16307 0 16308
spec 16304 1 16309
mp 16283 16310 2573
mp 97 16311 3040
mp 180 16302 16312
intro 16313
dne 16314
intro 16315
gen 16316
mp 16300 16301 16317
intro 16318
intro 16319
mp 16289 16290 16320
spec 13380 5 13381
mp 102 16322 13383
mp 233 16323 2573
mp 204 2573 16324
* 12886 17
s 16326
= 14145 16327
imp 16328 89
all 16329
imp 16330 89
imp 8008 16331
all 16332
imp 16333 89
all 16334
imp 16335 89
* 555 5
= 16337 14322
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
* 684 5
= 16344 14333
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 1543 16351
imp 5161 16352
imp 12884 16353
imp 1269 16354
imp 2030 12930
imp 379 16356
all 16357
* 831 5
s 14358
= 16359 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 233 16367
imp 4748 16368
imp 16358 16369
imp 1932 16370
all 16371
= 59 290
imp 16373 89
all 16374
imp 16375 89
imp 543 16376
imp 379 16377
all 16378
* 863 5
* 12180 1
s 16381
= 16380 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
imp 233 16389
imp 219 16390
imp 16379 16391
imp 1858 16392
all 16393
all 16394
spec 571 112 2573
spec 16395 17 16396
spec 16372 17 16397
spec 16355 5 16398
mp 539 16399 2573
mp 550 16400 2573
mp 5492 16401 5527
mp 885 16402 2573
* 14461 17
s 16404
= 14489 16405
imp 16406 89
all 16407
imp 16408 89
imp 8023 16409
all 16410
imp 16411 89
all 16412
imp 16413 89
= 7 933
imp 16415 89
all 16416
imp 16417 89
* 13131 1
* 13162 17
s 16420
= 16419 16421
imp 16422 89
all 16423
imp 16424 89
imp 16418 16425
all 16426
imp 16427 89
all 16428
imp 16429 89
* 127 16405
+ 16431 17
* 14461 16432
s 16433
= 14489 16434
imp 16435 89
all 16436
imp 16437 89
imp 8023 16438
all 16439
* 17 14322
+ 16441 1
spec 16428 16442 2573
* 863 1
= 16444 5
imp 16445 89
all 16446
imp 16447 89
s 14566
* 14194 16449
* 112 16449
+ 16451 5
* 12886 16452
s 16453
= 1 16434
* 14461 1
s 16456
* 127 16457
+ 16458 1
* 14461 16459
s 16460
* 14463 16457
= 16461 16462
* 13162 1
s 16464
* 5 16465
+ 16466 1
* 13162 16467
s 16468
* 13162 5
s 16470
* 16471 16465
= 16469 16472
all 16473
spec 582 12886 2573
spec 16474 112 16475
spec 16463 5 16476
refl 16454
law 16478
subst 16455 16454 16450 16477 16479
imp 7329 89
* 14463 16405
= 14489 16482
imp 16483 89
all 16484
imp 16485 89
* 13162 399
s 16487
= 16444 16488
imp 16489 89
all 16490
imp 16491 89
* 16488 5
= 16444 16493
imp 16494 89
all 16495
imp 16496 89
imp 16492 16497
= 14413 17
imp 16499 89
all 16500
imp 16501 89
= 14413 69
imp 16503 89
all 16504
imp 16505 89
imp 16502 16506
all 16507
* 193 270
s 16509
spec 456 16510 2573
spec 16508 14194 16511
spec 16498 16449 16512
= 16419 16488
imp 16514 89
all 16515
imp 16516 89
imp 1776 16517
spec 16518 1 2573
spec 210 1 2573
spec 209 127 16520
spec 459 1 2573
spec 458 127 16522
mp 8023 16523 2573
mp 1339 16521 16524
mp 16481 16525 2573
mp 1519 16519 16526
mp 14493 16513 16527
mp 16486 2573 16528
intro 16529
* 13162 112
s 16531
* 16488 16532
= 16419 16533
imp 16534 89
all 16535
imp 16536 89
subst 5637 1 127 2573 5639
* 933 290
s 16539
* 16540 1
= 16541 5
imp 16542 89
all 16543
imp 16544 89
* 16449 14194
= 1 16482
* 14463 1
* 1 14463
= 16548 16549
spec 66 14194 2573
spec 16550 16449 16551
refl 16450
law 16553
subst 16547 16450 16546 16552 16554
* 12150 1
= 16556 16405
imp 16557 89
all 16558
imp 16559 89
= 16541 16532
imp 16561 89
all 16562
imp 16563 89
* 16532 5
= 16541 16565
imp 16566 89
all 16567
imp 16568 89
imp 16564 16569
* 1741 868
s 16571
* 16572 1
= 16573 17
imp 16574 89
all 16575
imp 16576 89
= 16573 69
imp 16578 89
all 16579
imp 16580 89
imp 16577 16581
all 16582
spec 456 12121 2573
spec 16583 16449 16584
spec 16570 14194 16585
* 12121 17
= 16587 16449
spec 16558 17 2573
mp 16588 16589 2573
intro 16590
mp 16560 16586 16591
subst 16545 16546 16450 16555 16592
subst 16537 127 1 16538 16593
mp 16486 2573 16594
intro 16595
mp 16481 16530 16596
intro 16597
dne 16598
subst 16448 16450 16454 16480 16599
intro 16600
gen 16601
mp 16440 16443 16602
intro 16603
mp 16430 2573 16604
intro 16605
gen 16606
mp 16340 2573 16607
intro 16608
dne 16609
mp 16414 2573 16610
intro 16611
gen 16612
mp 16343 16403 16613
intro 16614
dne 16615
mp 16336 2573 16616
intro 16617
gen 16618
mp 16264 16325 16619
intro 16620
dne 16621
intro 16622
intro 16623
gen 16624
mp 16279 16321 16625
mp 16267 16271 16626
intro 16627
intro 16628
gen 16629
gen 16630
mp 614 16260 16631
intro 16632
s 148
* 17 16634
+ 16635 5
* 112 16636
s 16637
= 16638 1
* 17 17
* 5 16640
* 1 16641
+ 7485 7010
+ 16642 16643
+ 51 16644
s 528
* 16646 16634
= 1 16647
= 16647 1
+ 51 7010
+ 51 7485
* 16650 16651
+ 51 7022
+ 51 1662
* 16653 16654
= 16655 1
+ 16642 7010
+ 16651 16657
* 5 15351
+ 16659 7022
+ 16654 16660
= 16661 1
+ 7485 16657
+ 51 16663
+ 1662 16660
+ 51 16665
= 16666 243
+ 16659 1
+ 1662 16668
+ 1662 1
+ 16659 16670
= 16669 16671
+ 11264 8
+ 11264 1
+ 5 16674
= 16673 16675
all 16676
spec 34 7485 2573
spec 16677 16642 16678
spec 16672 7010 16679
refl 16664
law 16681
subst 16667 16663 16644 16680 16682
+ 16654 1
+ 51 16670
= 16684 16685
+ 2635 1
= 16687 16166
all 16688
spec 23 51 2573
spec 16689 7485 16690
spec 16686 16657 16691
subst 16662 16664 16645 16683 16692
* 51 16651
* 7010 16651
+ 16694 16695
* 51 16654
* 7022 16654
+ 16697 16698
= 16699 1
+ 16651 16695
+ 16654 16698
= 16702 16684
= 16698 1
+ 7010 16642
spec 7025 16642 7026
* 7010 7485
+ 15641 16707
* 7022 51
* 7022 1662
+ 16709 16710
= 16711 1
+ 7010 16707
+ 7022 16710
= 16714 7023
= 16710 1
* 1 16640
* 5 16717
* 5 15350
* 17 16719
= 16720 1
* 64 16640
spec 15650 16640 15651
* 59 16640
* 69 15350
* 1 15350
= 16725 16726
= 70 7485
spec 66 5 2573
spec 16728 1 16729
refl 16724
law 16731
subst 16727 59 64 16730 16732
= 1 16725
* 148 1
* 112 59
= 16735 16736
all 16737
spec 86 5 2573
spec 16738 1 16739
spec 84 16640 16740
subst 16734 16724 16718 16741 16732
subst 16721 16724 16722 16733 16742
subst 16721 16722 16642 16723 16743
* 17 7485
* 5 16745
* 112 1662
* 17 16747
= 16748 70
= 16747 1
* 7485 17
* 1662 1
* 5 445
= 16752 16753
spec 85 17 9822
spec 16754 17 16755
* 70 17
* 148 112
= 16758 1086
spec 7014 1 7015
refl 16757
law 16761
subst 16759 70 7485 16760 16762
= 1 16758
spec 15580 1 15581
spec 16737 17 16765
subst 16764 16757 16745 16766 16762
subst 16750 16757 16751 16763 16767
subst 16750 16751 16717 16756 16768
refl 16746
law 16770
subst 16749 16745 16717 16769 16771
* 17 445
= 15668 16773
spec 16738 17 16739
spec 16774 7485 16775
subst 16716 16746 16718 16772 16776
subst 16716 16718 16642 16744 16777
refl 16713
law 16779
subst 16715 16707 16642 16778 16780
+ 1 16710
= 16711 16782
spec 53 7010 2573
refl 16708
law 16785
subst 16783 15641 7010 16784 16786
subst 16712 16713 16705 16781 16787
* 7022 243
+ 16709 15668
= 16789 16790
* 8511 8
* 8511 5
+ 16793 15577
= 16792 16794
all 16795
spec 74 7010 2573
spec 16796 51 16797
spec 16791 7485 16798
subst 16704 16708 16705 16788 16799
subst 16704 16705 16657 16706 16800
refl 16701
law 16802
subst 16703 16695 16657 16801 16803
+ 1 16698
= 16699 16805
= 16697 1
* 51 7485
+ 2617 16808
* 51 1662
+ 2617 16810
= 16811 1
+ 51 16808
+ 51 16810
= 16814 243
spec 56 7485 2573
refl 16813
law 16817
subst 16815 16808 7485 16816 16818
+ 1 16810
= 16811 16820
refl 16809
law 16822
subst 16821 2617 51 2622 16823
subst 16812 16813 16651 16819 16824
* 51 243
+ 2617 55
= 16826 16827
spec 16135 51 16136
spec 16828 7485 16829
subst 16807 16809 16651 16825 16830
refl 16696
law 16832
subst 16806 16694 16651 16831 16833
subst 16700 16701 16658 16804 16834
* 16653 1
+ 55 15668
= 16836 16837
spec 2639 7010 2640
spec 16838 16651 16839
subst 16656 16696 16658 16835 16840
subst 16656 16658 16645 16693 16841
* 16650 573
* 16653 16634
= 16844 16836
= 16634 1
+ 7485 51
+ 1 1662
= 16670 16848
spec 15 7485 2573
spec 16849 51 16850
s 7485
+ 1662 51
= 1 16853
= 16853 1
+ 7485 0
s 16856
+ 1662 0
s 16858
= 16859 193
add0 7485
law 16861
refl 16857
law 16863
subst 16860 16856 7485 16862 16864
addS 7485 0
law 16866
subst 16855 16857 16852 16865 16867
refl 16847
law 16869
subst 16854 16847 16852 16868 16870
= 16634 193
refl 573
law 16873
subst 16872 70 7485 16760 16874
subst 16846 16852 16847 16871 16875
subst 16846 16847 16651 16851 16876
refl 16843
law 16878
subst 16845 573 16651 16877 16879
* 1 16634
= 16647 16881
= 16646 1
+ 7010 51
spec 7025 51 7026
s 7010
+ 7022 51
= 1 16887
= 16887 1
+ 7010 0
s 16890
+ 7022 0
s 16892
= 16893 193
add0 7010
law 16895
refl 16891
law 16897
subst 16894 16890 7010 16896 16898
addS 7010 0
law 16900
subst 16889 16891 16886 16899 16901
refl 16884
law 16903
subst 16888 16884 16886 16902 16904
= 16646 193
refl 578
law 16907
subst 16906 69 7010 7016 16908
subst 16883 16886 16884 16905 16909
subst 16883 16884 16650 16885 16910
refl 579
law 16912
subst 16882 578 16650 16911 16913
subst 16649 16843 16652 16880 16914
subst 16649 16652 16645 16842 16915
subst 16648 579 16645 16916 16913
+ 16644 51
+ 1662 7022
+ 16659 16919
+ 16920 51
= 16921 1
+ 51 16643
+ 16642 16923
+ 16659 243
+ 51 16668
= 16925 16926
* 17 15373
+ 16928 8
+ 16928 1
+ 5 16930
= 16929 16931
all 16932
spec 34 16642 2573
spec 16933 51 16934
spec 16927 16643 16935
+ 16643 51
+ 16642 16937
+ 16919 51
+ 16659 16939
= 16940 16668
= 16939 1
+ 7485 16650
+ 1662 243
= 16944 16685
spec 16677 51 16678
spec 16945 7010 16946
+ 7485 16884
+ 1662 16887
= 16949 16670
refl 16948
law 16951
subst 16950 16884 16650 16885 16952
+ 16919 1
+ 1662 7023
= 16954 16955
+ 11264 5
+ 16957 1
= 16958 16673
all 16959
spec 23 7485 2573
spec 16960 7010 16961
spec 16956 51 16962
subst 16942 16948 16943 16953 16963
subst 16942 16943 16923 16947 16964
refl 16938
law 16966
subst 16941 16937 16923 16965 16967
+ 16920 1
+ 16659 16954
= 16969 16970
+ 16928 5
+ 16972 1
= 16973 16929
all 16974
spec 23 16642 2573
spec 16975 16643 16976
spec 16971 51 16977
subst 16922 16938 16924 16968 16978
subst 16922 16924 16645 16936 16979
s 16644
= 1 16921
+ 16644 0
s 16983
+ 16920 0
s 16985
= 16986 193
add0 16644
law 16988
refl 16984
law 16990
subst 16987 16983 16644 16989 16991
addS 16644 0
law 16993
subst 16922 16984 16981 16992 16994
refl 16918
law 16996
subst 16982 16918 16981 16995 16997
= 16638 193
= 16637 1
* 1 7010
+ 17001 5
+ 1 17002
* 17 17003
* 5 7022
+ 17005 17
+ 5 17006
* 112 17007
= 17008 1
* 17 17002
+ 70 17010
* 112 17006
+ 148 17012
= 17013 1
+ 7485 17010
+ 1662 17012
= 17016 16670
= 17012 1
* 17 17001
+ 17019 69
* 112 17005
+ 17021 528
= 17022 1
+ 16642 69
+ 16659 528
= 17025 16668
refl 17024
law 17027
subst 17026 69 7010 7016 17028
= 17022 7141
= 17021 1
* 17 7010
* 1 17032
* 5 16029
= 17034 59
= 16029 1
* 7010 17
spec 16774 17 16775
* 69 17
= 16035 1086
refl 17039
law 17041
subst 17040 69 7010 7016 17042
= 1 16035
* 528 1
* 112 70
= 17045 17046
spec 15580 5 15581
spec 17047 17 17048
subst 17044 17039 17032 17049 17042
subst 17036 17039 17037 17043 17050
subst 17036 17037 16641 17038 17051
refl 17033
law 17053
subst 17035 17032 16641 17052 17054
* 7485 7010
spec 16754 7010 16755
* 70 7010
* 148 7022
= 17059 15349
refl 17058
law 17061
subst 17060 70 7485 16760 17062
= 1 17059
spec 16737 7010 16765
subst 17064 17058 17019 17065 17062
subst 17031 17058 17056 17063 17066
subst 17031 17056 17033 17057 17067
subst 17031 17033 16642 17055 17068
refl 17020
law 17070
subst 17030 17019 16642 17069 17071
subst 17023 17024 16657 17029 17072
+ 17005 1
* 112 17074
+ 17021 445
= 17075 17076
spec 7155 17001 7156
spec 17077 5 17078
subst 17018 17020 16657 17073 17079
refl 17015
law 17081
subst 17017 17010 16657 17080 17082
+ 1 17012
= 17013 17084
refl 17011
law 17086
subst 17085 70 7485 16760 17087
subst 17014 17015 16663 17083 17088
spec 7155 1 7156
spec 14754 17002 17090
subst 17009 17011 16663 17089 17091
subst 17009 16663 16644 16680 17092
= 16637 445
= 16636 1
+ 17002 1
+ 17006 5
= 17097 1
+ 17001 13
+ 17005 8
+ 5 17074
= 17100 17101
* 17 8511
+ 17103 8
+ 17103 1
+ 5 17105
= 17104 17106
all 17107
spec 34 17001 2573
spec 17108 1 17109
spec 17102 5 17110
+ 17001 8
+ 17005 18
= 17113 17074
refl 17112
law 17115
subst 17114 8 13 14938 17116
+ 17006 1
+ 17005 25
= 17118 17119
+ 17103 5
+ 17121 1
= 17122 17104
all 17123
spec 23 17001 2573
spec 17124 5 17125
spec 17120 1 17126
subst 17098 17112 17099 17117 17127
subst 17098 17099 17003 17111 17128
= 16636 13
= 16635 1
* 5 16651
* 17 16654
= 17133 1
+ 5 17001
spec 3102 17001 3103
* 5 7485
+ 14739 17137
* 17 1662
+ 7132 17139
= 17140 1
+ 5 17137
+ 17 17139
= 17143 25
= 17139 1
* 64 17
spec 15650 17 15651
* 59 17
* 69 112
= 17149 1086
refl 17148
law 17151
subst 17150 59 64 16730 17152
= 1 17149
spec 84 17 16740
subst 17154 17148 17137 17155 17152
subst 17145 17148 17146 17153 17156
subst 17145 17146 17001 17147 17157
refl 17142
law 17159
subst 17144 17137 17001 17158 17160
+ 1 17139
= 17140 17162
refl 17138
law 17164
subst 17163 14739 5 9635 17165
subst 17141 17142 17135 17161 17166
spec 14770 7485 14771
subst 17134 17138 17135 17167 17168
subst 17134 17135 17002 17136 17169
= 16635 70
refl 574
law 17172
subst 17171 573 16651 16877 17173
subst 17131 17132 17002 17170 17174
refl 575
law 17176
subst 17130 574 17002 17175 17177
subst 17095 17096 17003 17129 17178
refl 576
law 17180
subst 17094 575 17003 17179 17181
subst 17000 17004 16644 17093 17182
refl 577
law 17184
subst 16999 576 16644 17183 17185
subst 16639 16981 16918 16998 17186
subst 16639 16918 16645 16980 17187
subst 16639 16645 579 16917 17188
gen 17189
gen 17190
gen 17191
mp 583 16633 17192
intro 17193
* 11502 5
* 12121 1
s 17196
= 17195 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
= 58 399
imp 17205 89
all 17206
spec 12883 193 2573
spec 435 1 2573
mp 435 17208 17209
imp 800 186
imp 7089 17211
spec 16307 17 16308
spec 17212 112 17213
+ 193 5
= 17215 17
spec 592 5 2573
+ 6 17
= 17218 1
+ 51 13
+ 168 5
= 1 17221
= 17221 1
+ 7124 5
= 17224 1
+ 51 18
= 17226 243
refl 16166
law 17228
subst 17227 8 13 14938 17229
+ 7124 1
+ 51 25
= 17231 17232
spec 16689 5 16690
spec 17233 1 17234
subst 17225 16166 17220 17230 17235
= 17221 13
refl 7
law 17238
subst 17237 6 2635 7178 17239
subst 17223 16687 17220 17236 17240
subst 17222 7 17220 17241 17239
+ 243 5
spec 16689 1 16690
spec 16688 5 17244
= 17218 42
= 6 1
spec 15 1 2573
spec 14 51 17248
= 1 3096
= 3096 1
s 2810
= 7165 193
add0 1
law 17254
refl 17252
law 17256
subst 17253 2810 1 17255 17257
addS 1 0
law 17259
subst 17251 17252 193 17258 17260
refl 2149
law 17262
subst 17250 2149 193 17261 17263
subst 17247 2149 243 17249 17264
refl 17215
law 17266
subst 17246 193 243 17265 17267
subst 17219 17243 17220 17245 17268
subst 17219 17220 7 17242 17269
subst 17219 7 17 2573 17270
mp 17216 17217 17271
intro 17272
mp 594 17214 17273
mp 1424 17274 2573
mp 1543 17210 17275
* 13025 5
s 16556
= 17277 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
* 11502 1
* 11501 11501
* 11501 17287
s 17288
= 17286 17289
imp 17290 89
all 17291
= 243 11501
imp 17293 89
all 17294
imp 17295 89
spec 526 551 2573
= 243 317
imp 17298 89
all 17299
imp 17300 89
imp 379 17301
imp 7623 17302
spec 443 168 2573
spec 17303 399 17304
mp 7619 17305 14301
mp 1932 17306 2573
mp 17296 17297 17307
* 729 290
s 17309
* 17310 5
s 16541
= 17311 17312
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
* 316 17
* 316 13024
* 17320 17321
+ 17322 5
* 13025 17323
= 17324 17278
imp 17325 89
all 17326
imp 17327 89
* 314 11501
* 5535 17329
+ 17330 1
spec 17317 17331 2573
* 11502 17331
* 12121 17330
s 17334
= 17333 17335
spec 17326 17330 2573
= 17324 1
* 11502 17330
+ 17339 17286
* 13025 17322
+ 17341 17277
= 17342 1
+ 17339 17289
* 13024 13024
* 13024 17345
s 17346
+ 17341 17347
= 17348 1
* 683 17330
s 17350
+ 17339 17351
* 12059 17322
s 17353
+ 17341 17354
= 17355 1
+ 11502 683
* 17357 17330
s 17358
+ 13025 12059
* 17360 17322
s 17361
* 1 17322
s 17363
= 17362 17364
= 1 12150
= 12150 1
+ 314 168
* 17368 270
s 17369
+ 316 314
* 17371 689
s 17372
= 17373 1
+ 11501 683
s 17375
= 1 17360
+ 13025 1
+ 13024 1
s 17379
= 17378 17380
spec 11 11501 2573
spec 17381 683 17382
refl 17357
law 17384
subst 17377 17357 17376 17383 17385
= 17373 193
* 17371 1
+ 736 483
= 17388 17389
+ 729 5
* 17391 1
+ 13599 59
= 17392 17393
all 17394
spec 80 314 2573
spec 17395 168 17396
spec 17390 270 17397
refl 17370
law 17399
subst 17387 17369 17375 17398 17400
subst 17374 17376 17357 17386 17401
s 9716
= 12150 17403
+ 314 17
s 17405
= 1 17371
addS 314 17
law 17408
refl 17368
law 17410
subst 17407 17368 17406 17409 17411
= 729 193
+ 316 112
= 1 17414
refl 17405
law 17416
subst 17415 17405 127 2573 17417
refl 316
law 17419
subst 17413 127 17405 17418 17420
subst 14907 17406 17368 17412 17421
refl 12121
law 17423
subst 17404 316 17368 17422 17424
subst 17367 17370 17357 17402 17425
subst 17366 12121 17357 17426 17424
refl 17359
law 17428
subst 17365 17357 12121 17427 17429
+ 17339 17350
s 17431
+ 17341 17353
s 17433
= 17434 193
= 1 17361
* 17360 1
* 13025 1
* 12059 1
+ 17438 17439
= 17437 17440
+ 17310 5
* 17442 1
* 17310 1
+ 17444 59
= 17443 17445
all 17446
spec 80 11502 2573
spec 17447 683 17448
spec 17441 17330 17449
refl 17358
law 17451
subst 17436 17358 17431 17450 17452
refl 17432
law 17454
subst 17435 17431 17358 17453 17455
addS 17339 17350
law 17457
subst 17356 17432 17359 17456 17458
subst 17356 17359 17335 17430 17459
+ 17341 193
= 17348 17461
= 1 17353
= 17353 1
* 168 5535
* 270 17329
* 17465 17466
* 689 17321
* 1 17468
= 17469 17346
* 314 17320
= 1 17471
= 17471 1
* 314 7683
* 314 17
* 316 17475
= 17476 736
refl 17474
law 17478
subst 17477 7683 270 2573 17479
+ 17005 1662
+ 7010 17481
+ 5 17482
= 1 17476
= 17476 1
+ 5 7010
* 9887 17486
* 9936 15353
= 17488 1
+ 17486 17481
+ 15353 1
+ 17 7023
= 17491 17492
spec 14647 7010 14648
spec 17493 17481 17494
* 51 17486
* 112 17486
+ 17496 17497
* 51 15353
* 127 15353
+ 17499 17500
= 17501 1
+ 17486 17497
+ 15353 17500
= 17504 17491
= 17500 1
+ 1662 17005
+ 1 11264
= 16674 17508
spec 15 1662 2573
spec 17509 17005 17510
* 112 7010
+ 148 17512
* 127 7022
+ 146 17514
= 17515 1
+ 1662 17512
+ 11264 17514
= 17518 16674
= 17514 1
* 5 528
* 17 1510
= 17522 70
refl 17521
law 17524
subst 17523 528 7022 15736 17525
* 1662 17
* 11264 1
* 17 7152
= 17528 17529
spec 16738 112 16739
spec 17530 17 17531
* 148 17
* 146 112
= 17534 1086
refl 17533
law 17536
subst 17535 148 1662 16064 17537
= 1 17534
* 146 1
* 127 70
= 17540 17541
spec 9839 5 9840
spec 17542 17 17543
subst 17539 17533 17512 17544 17537
subst 17520 17533 17527 17538 17545
subst 17520 17527 17521 17532 17546
subst 17520 17521 17005 17526 17547
refl 17517
law 17549
subst 17519 17512 17005 17548 17550
+ 1 17514
= 17515 17552
refl 17513
law 17554
subst 17553 148 1662 16064 17555
subst 17516 17517 17507 17551 17556
* 127 25
+ 146 7152
= 17558 17559
* 399 8
+ 6799 4704
= 17561 17562
all 17563
spec 74 112 2573
spec 17564 5 17565
spec 17560 7010 17566
subst 17506 17513 17507 17557 17567
subst 17506 17507 17481 17511 17568
refl 17503
law 17570
subst 17505 17497 17481 17569 17571
+ 1 17500
= 17501 17573
= 17499 1
* 51 7010
+ 255 17576
+ 2815 16110
= 17578 1
+ 5 17576
+ 17 16110
= 17581 25
spec 56 7010 2573
refl 17580
law 17584
subst 17582 17576 7010 17583 17585
+ 1 16110
= 17578 17587
refl 17577
law 17589
subst 17588 255 5 16124 17590
subst 17579 17580 17486 17586 17591
spec 16131 7010 16137
subst 17575 17577 17486 17592 17593
refl 17498
law 17595
subst 17574 17496 17486 17594 17596
subst 17502 17503 17490 17572 17597
spec 16231 17486 16232
subst 17489 17498 17490 17598 17599
subst 17489 17490 17483 17495 17600
* 9887 7683
* 9936 17475
= 17603 16229
= 17475 1
* 7124 5
* 9887 17
= 17607 1
+ 255 69
+ 2815 528
= 17610 1
+ 5 69
+ 17 528
= 17613 25
refl 17612
law 17615
subst 17614 69 7010 7016 17616
= 17610 7141
refl 17609
law 17619
subst 17618 255 5 16124 17620
subst 17611 17612 17486 17617 17621
= 16211 16214
spec 2639 17 2640
spec 17623 5 17624
subst 17608 17609 17486 17622 17625
= 17475 7485
refl 7683
law 17628
subst 17627 168 7124 9927 17629
subst 17605 17606 17486 17626 17630
refl 17602
law 17632
subst 17604 7683 17486 17631 17633
* 1 17475
= 17476 17635
subst 17636 314 9887 15710 17479
subst 17485 17602 17487 17634 17637
subst 17485 17487 17483 17601 17638
subst 17484 17474 17483 17639 17479
+ 5 1662
* 7124 17641
+ 17 11264
* 9887 17643
= 17644 1
+ 7010 17005
+ 17641 17646
+ 7022 17103
+ 17643 17648
= 17649 1
+ 1662 17646
+ 5 17651
+ 11264 17648
+ 17 17653
= 17654 25
= 17653 1
+ 7010 17507
+ 11264 17103
+ 7022 17658
= 17659 7023
refl 17657
law 17661
subst 17660 17507 17481 17511 17662
+ 11264 7023
+ 7022 16674
= 17664 17665
+ 941 8
+ 941 1
+ 5 17668
= 17667 17669
all 17670
spec 34 1662 2573
spec 17671 7010 17672
spec 17666 17005 17673
subst 17656 17657 17482 17663 17674
refl 17652
law 17676
subst 17655 17651 17482 17675 17677
+ 17643 1
+ 17 16674
= 17679 17680
spec 14647 1662 14648
spec 17681 17646 17682
subst 17650 17652 17483 17678 17683
* 51 17641
* 17 17641
+ 17685 17686
* 51 17643
* 112 17643
+ 17688 17689
= 17690 1
+ 17641 17686
+ 17643 17689
= 17693 17679
= 17689 1
+ 69 17139
* 112 11264
+ 528 17697
= 17698 1
+ 7010 17139
+ 7022 17697
= 17701 7023
= 17697 1
* 7010 112
spec 16774 112 16775
* 528 127
= 17706 9062
refl 17149
law 17708
subst 17707 69 7010 7016 17709
= 1 17706
spec 17047 112 17048
subst 17711 17149 17139 17712 17709
subst 17703 17149 17704 17710 17713
subst 17703 17704 17005 17705 17714
refl 17700
law 17716
subst 17702 17139 17005 17715 17717
+ 1 17697
= 17698 17719
refl 17696
law 17721
subst 17720 69 7010 7016 17722
subst 17699 17700 17646 17718 17723
* 112 25
+ 528 445
= 17725 17726
spec 7155 5 7156
spec 17727 1662 17728
subst 17695 17696 17646 17724 17729
refl 17692
law 17731
subst 17694 17686 17646 17730 17732
+ 1 17689
= 17690 17734
= 17688 1
+ 255 16810
* 51 11264
+ 2815 17738
= 17739 1
+ 5 16810
+ 17 17738
= 17742 25
spec 56 1662 2573
refl 17741
law 17745
subst 17743 16810 1662 17744 17746
+ 1 17738
= 17739 17748
refl 17737
law 17750
subst 17749 255 5 16124 17751
subst 17740 17741 17641 17747 17752
spec 16131 1662 16137
subst 17736 17737 17641 17753 17754
refl 17687
law 17756
subst 17735 17685 17641 17755 17757
subst 17691 17692 17647 17733 17758
spec 17623 17641 17624
subst 17645 17687 17647 17759 17760
subst 17645 17647 17483 17684 17761
* 7124 5535
* 9887 17320
= 17764 16211
= 17320 1
* 9887 5
* 9936 17
= 17768 1
+ 255 148
+ 2815 146
= 17771 1
+ 5 148
+ 17 146
= 17774 25
refl 17773
law 17776
subst 17775 148 1662 16064 17777
+ 1 146
= 17771 17779
refl 17770
law 17781
subst 17780 255 5 16124 17782
subst 17772 17773 17641 17778 17783
spec 16231 5 16232
subst 17769 17770 17641 17784 17785
= 17320 7485
refl 5535
law 17788
subst 17787 314 9887 15710 17789
subst 17766 17767 17641 17786 17790
refl 17763
law 17792
subst 17765 5535 17641 17791 17793
* 1 17320
= 17471 17795
refl 17465
law 17797
subst 17796 168 7124 9927 17798
subst 17473 17763 17642 17794 17799
subst 17473 17642 17483 17762 17800
subst 17473 17483 17474 17640 17801
subst 17473 17474 11501 17480 17802
subst 17472 17465 11501 17803 17798
* 13024 1
= 17805 17346
= 1 17468
= 17468 1
* 270 314
* 17809 11501
* 689 316
* 17811 13024
* 1 13024
= 17812 17813
* 689 1
= 17815 9716
spec 66 270 2573
spec 17816 314 17817
refl 17810
law 17819
subst 17814 17809 11501 17818 17820
= 1 17812
* 17811 1
* 689 736
= 17823 17824
* 5093 1
* 290 59
= 17826 17827
all 17828
spec 86 270 2573
spec 17829 314 17830
spec 17825 11501 17831
subst 17822 17810 17466 17832 17820
subst 17808 17810 17287 17821 17833
refl 17466
law 17835
subst 17807 17466 17287 17834 17836
refl 17288
law 17838
subst 17806 17287 17466 17837 17839
subst 17470 11501 17465 17804 17840
* 17320 1
* 12059 17842
* 17471 17815
= 17843 17844
* 12105 59
* 290 1
* 317 17847
= 17846 17848
all 17849
* 10503 59
* 1059 70
= 17851 17852
all 17853
all 17854
spec 534 168 2573
spec 17855 270 17856
spec 17850 5535 17857
spec 17845 17329 17858
subst 17464 17467 17288 17841 17859
refl 17350
law 17861
subst 17463 17350 17288 17860 17862
refl 17344
law 17864
subst 17462 17288 17350 17863 17865
subst 17349 17352 17335 17460 17866
+ 17341 1
= 17342 17868
refl 17340
law 17870
subst 17869 17286 17289 2573 17871
subst 17343 17344 17335 17867 17872
+ 17322 1
* 13025 17874
+ 17341 17438
= 17875 17876
* 17310 8
+ 17311 17444
= 17878 17879
all 17880
spec 74 11502 2573
spec 17881 17330 17882
spec 17877 1 17883
subst 17338 17340 17335 17873 17884
mp 17336 17337 17885
intro 17886
mp 17328 17332 17887
intro 17888
mp 17319 2573 17889
intro 17890
gen 17891
mp 17292 17308 17892
intro 17893
dne 17894
mp 17285 2573 17895
intro 17896
gen 17897
mp 17207 17276 17898
intro 17899
dne 17900
mp 17204 2573 17901
intro 17902
gen 17903
mp 232 2573 17904
intro 17905
dne 17906
intro 17907
intro 17908
intro 17909
intro 17910
gen 17911
gen 17912
gen 17913
gen 17914
mp 572 17194 17915
intro 17916
* 1510 69
= 17918 1
* 112 83
* 112 69
* 127 17921
= 17922 1
* 112 15649
* 146 148
= 1 17925
spec 17542 70 17543
refl 530
law 17928
subst 17926 530 17924 17927 17929
= 17922 7152
= 17921 1
* 17 148
= 1 17933
= 17933 1
= 17933 70
refl 15649
law 17937
subst 17936 70 7485 16760 17938
subst 17935 17137 17001 17158 17939
subst 17934 15649 17001 17940 17938
* 17 64
= 17512 1
* 1 69
= 17521 59
refl 17944
law 17946
subst 17945 69 7010 7016 17947
* 7485 5
spec 16754 5 16755
* 70 5
= 17533 7485
refl 17951
law 17953
subst 17952 70 7485 16760 17954
= 1 17533
spec 16737 5 16765
subst 17956 17951 17942 17957 17954
subst 17943 17951 17949 17955 17958
subst 17943 17949 17944 17950 17959
subst 17943 17944 17001 17948 17960
= 17921 445
refl 83
law 17963
subst 17962 59 64 16730 17964
subst 17932 17942 17001 17961 17965
subst 17932 17001 15649 17941 17966
refl 17920
law 17968
subst 17931 83 15649 17967 17969
subst 17923 17924 530 17930 17970
spec 16044 59 16045
subst 17919 17920 530 17971 17972
gen 17973
gen 17974
gen 17975
gen 17976
mp 535 17917 17977
intro 17978
* 17 16640
s 17980
= 7686 17981
imp 17982 89
all 17983
imp 17984 89
s 59
* 6 17986
= 17987 521
spec 17983 17986 2573
s 64
* 193 17990
* 1 1
* 1 17992
s 17993
= 17991 17994
* 6 5
s 17996
* 11741 17997
= 17998 1
+ 17992 17993
+ 17992 18000
+ 17992 18001
+ 1 18002
+ 1 18003
+ 1 18004
+ 51 18005
+ 51 18006
* 193 193
* 193 18008
s 18009
* 6 6
* 6 18011
s 18012
= 1 18013
= 18013 1
+ 18006 51
+ 519 520
+ 519 18017
+ 519 18018
+ 5 18019
+ 5 18020
+ 5 18021
+ 51 18022
+ 18023 51
= 18024 1
+ 18005 51
+ 51 18026
+ 18022 51
+ 51 18028
= 18029 243
= 18028 1
+ 51 18004
+ 1 18032
spec 16167 18004 16169
+ 18004 51
+ 1 18035
+ 18021 51
+ 5 18037
= 18038 8
= 18037 1
+ 51 18003
+ 1 18041
spec 16167 18003 16169
+ 18003 51
+ 1 18044
+ 18020 51
+ 5 18046
= 18047 8
= 18046 1
+ 51 18002
+ 1 18050
spec 16167 18002 16169
+ 18002 51
+ 1 18053
+ 18019 51
+ 5 18055
= 18056 8
= 18055 1
+ 51 18001
+ 17992 18059
+ 519 243
+ 519 1
+ 51 18062
= 18061 18063
+ 16640 8
+ 16640 1
+ 5 18066
= 18065 18067
all 18068
spec 34 17992 2573
spec 18069 51 18070
spec 18064 18001 18071
+ 18001 51
+ 17992 18073
+ 18018 51
+ 519 18075
= 18076 18062
= 18075 1
+ 51 18000
+ 17992 18079
spec 18064 18000 18071
+ 18000 51
+ 17992 18082
+ 18017 51
+ 519 18084
= 18085 18062
= 18084 1
+ 51 17993
+ 17992 18088
spec 18064 17993 18071
+ 17993 51
+ 17992 18091
+ 520 51
+ 519 18093
= 18094 18062
+ 520 1
+ 1 520
= 18096 18097
spec 15 17993 2573
spec 18098 51 18099
refl 18092
law 18101
subst 18095 18091 18088 18100 18102
+ 18017 1
+ 519 18096
= 18104 18105
+ 16640 5
+ 18107 1
= 18108 18065
all 18109
spec 23 17992 2573
spec 18110 17993 18111
spec 18106 51 18112
subst 18087 18092 18089 18103 18113
subst 18087 18089 18079 18090 18114
refl 18083
law 18116
subst 18086 18082 18079 18115 18117
+ 18018 1
+ 519 18104
= 18119 18120
spec 18110 18000 18111
spec 18121 51 18122
subst 18078 18083 18080 18118 18123
subst 18078 18080 18059 18081 18124
refl 18074
law 18126
subst 18077 18073 18059 18125 18127
+ 18019 1
+ 519 18119
= 18129 18130
spec 18110 18001 18111
spec 18131 51 18132
subst 18058 18074 18060 18128 18133
subst 18058 18060 18050 18072 18134
refl 18054
law 18136
subst 18057 18053 18050 18135 18137
+ 18020 1
+ 5 18129
= 18139 18140
spec 22 18002 14689
spec 18141 51 18142
subst 18049 18054 18051 18138 18143
subst 18049 18051 18041 18052 18144
refl 18045
law 18146
subst 18048 18044 18041 18145 18147
+ 18021 1
+ 5 18139
= 18149 18150
spec 22 18003 14689
spec 18151 51 18152
subst 18040 18045 18042 18148 18153
subst 18040 18042 18032 18043 18154
refl 18036
law 18156
subst 18039 18035 18032 18155 18157
+ 18022 1
+ 5 18149
= 18159 18160
spec 22 18004 14689
spec 18161 51 18162
subst 18031 18036 18033 18158 18163
subst 18031 18033 18006 18034 18164
refl 18027
law 18166
subst 18030 18026 18006 18165 18167
+ 18023 1
+ 51 18159
= 18169 18170
spec 16689 18005 16690
spec 18171 51 18172
subst 18025 18027 18007 18168 18173
s 18006
= 1 18024
+ 18006 0
s 18177
+ 18023 0
s 18179
= 18180 193
add0 18006
law 18182
refl 18178
law 18184
subst 18181 18177 18006 18183 18185
addS 18006 0
law 18187
subst 18025 18178 18175 18186 18188
refl 18016
law 18190
subst 18176 18016 18175 18189 18191
= 18013 193
= 18012 1
+ 1 17992
+ 1 18195
+ 51 18196
* 243 18197
+ 5 519
+ 5 18199
+ 51 18200
* 2635 18201
= 18202 1
+ 1 18001
+ 18197 18204
+ 5 18018
+ 18201 18206
= 18207 1
+ 18196 18204
+ 51 18209
+ 18200 18206
+ 51 18211
= 18212 243
= 18211 1
+ 18195 18204
+ 1 18215
+ 18199 18206
+ 5 18217
= 18218 8
= 18217 1
+ 17992 18204
+ 1 18221
+ 519 18206
+ 5 18223
= 18224 8
+ 519 8
+ 5 18062
= 18226 18227
spec 18069 1 18070
spec 18228 18001 18229
refl 18222
law 18231
subst 18225 18221 18003 18230 18232
+ 18199 1
= 18234 18227
spec 22 17992 14689
spec 18235 18204 18236
subst 18220 18222 18004 18233 18237
refl 18216
law 18239
subst 18219 18215 18004 18238 18240
+ 18200 1
+ 5 18234
= 18242 18243
spec 22 18195 14689
spec 18244 18204 18245
subst 18214 18216 18005 18241 18246
refl 18210
law 18248
subst 18213 18209 18005 18247 18249
+ 18201 1
+ 51 18242
= 18251 18252
spec 16689 18196 16690
spec 18253 18204 18254
subst 18208 18210 18006 18250 18255
* 51 18197
* 1 18197
+ 18257 18258
* 51 18201
* 5 18201
+ 18260 18261
= 18262 1
+ 18197 18258
+ 18201 18261
= 18265 18251
= 18261 1
* 1 18196
+ 52 18268
* 5 18200
+ 14739 18270
= 18271 1
+ 1 18268
+ 5 18270
= 18274 8
= 18270 1
* 1 18195
+ 17992 18277
* 5 18199
+ 519 18279
= 18280 18062
* 5 8
+ 519 59
= 18282 18283
spec 73 1 14791
spec 18284 17992 18285
refl 18278
law 18287
subst 18281 18277 18000 18286 18288
spec 18284 18195 18285
subst 18276 18278 18001 18289 18290
refl 18273
law 18292
subst 18275 18268 18001 18291 18293
+ 1 18270
= 18271 18295
refl 18269
law 18297
subst 18296 52 1 14799 18298
subst 18272 18273 18204 18294 18299
spec 14806 18196 14807
subst 18267 18269 18204 18300 18301
refl 18264
law 18303
subst 18266 18258 18204 18302 18304
+ 1 18261
= 18262 18306
= 18260 1
* 51 18196
+ 2617 18309
* 51 18200
+ 2617 18311
= 18312 1
+ 51 18309
+ 51 18311
= 18315 243
= 18311 1
* 51 18195
+ 55 18318
* 51 18199
+ 255 18320
= 18321 1
+ 1 18318
+ 5 18320
= 18324 8
= 18320 1
* 51 17992
+ 55 18327
* 51 519
+ 255 18329
= 18330 1
+ 1 18327
+ 5 18329
= 18333 8
spec 56 17992 2573
refl 18332
law 18336
subst 18334 18327 17992 18335 18337
+ 1 18329
= 18330 18339
refl 18328
law 18341
subst 18340 55 1 8510 18342
subst 18331 18332 18195 18338 18343
spec 16135 1 16136
spec 16134 17992 18345
subst 18326 18328 18195 18344 18346
refl 18323
law 18348
subst 18325 18318 18195 18347 18349
+ 1 18320
= 18321 18351
refl 18319
law 18353
subst 18352 55 1 8510 18354
subst 18322 18323 18196 18350 18355
spec 16134 18195 18345
subst 18317 18319 18196 18356 18357
refl 18314
law 18359
subst 18316 18309 18196 18358 18360
+ 1 18311
= 18312 18362
refl 18310
law 18364
subst 18363 2617 51 2622 18365
subst 18313 18314 18197 18361 18366
spec 16828 18196 16829
subst 18308 18310 18197 18367 18368
refl 18259
law 18370
subst 18307 18257 18197 18369 18371
subst 18263 18264 18205 18305 18372
spec 2639 1 2640
spec 2638 18197 18374
subst 18203 18259 18205 18373 18375
subst 18203 18205 18006 18256 18376
* 243 18008
* 2635 18011
= 18379 2636
= 18011 1
* 243 243
* 2635 2635
= 18383 1
+ 243 18195
spec 16688 18195 17244
* 1 243
+ 16826 18387
* 51 2635
* 5 2635
+ 18389 18390
= 18391 1
+ 243 18387
+ 2635 18390
= 18394 16687
= 18390 1
+ 52 17992
+ 14739 519
+ 1 519
= 18398 18399
refl 18397
law 18401
subst 18400 52 1 14799 18402
spec 14806 1 14807
subst 18396 18397 18195 18403 18404
refl 18393
law 18406
subst 18395 18387 18195 18405 18407
+ 1 18390
= 18391 18409
= 18389 1
+ 2617 255
= 18412 1
+ 51 55
+ 51 255
= 18415 243
refl 18414
law 18417
subst 18416 55 1 8510 18418
+ 1 255
= 18412 18420
refl 16827
law 18422
subst 18421 2617 51 2622 18423
subst 18413 18414 243 18419 18424
spec 16828 1 16829
subst 18411 16827 243 18425 18426
refl 18388
law 18428
subst 18410 16826 243 18427 18429
subst 18392 18393 18385 18408 18430
spec 2638 243 18374
subst 18384 18388 18385 18431 18432
subst 18384 18385 18197 18386 18433
* 243 193
* 2635 6
= 18436 2636
refl 18435
law 18438
subst 18437 193 243 17265 18439
* 1 6
= 18011 18441
refl 18008
law 18443
subst 18442 193 243 17265 18444
subst 18381 18435 18382 18440 18445
subst 18381 18382 18197 18434 18446
refl 18378
law 18448
subst 18380 18008 18197 18447 18449
* 1 18011
= 18012 18451
refl 18009
law 18453
subst 18452 193 243 17265 18454
subst 18194 18378 18198 18450 18455
subst 18194 18198 18006 18377 18456
refl 18010
law 18458
subst 18193 18009 18006 18457 18459
subst 18015 18175 18016 18192 18460
subst 18015 18016 18007 18174 18461
subst 18014 18010 18007 18462 18459
+ 51 243
+ 51 18195
* 18464 18465
+ 51 2635
+ 51 18199
* 18467 18468
= 18469 1
+ 1 18204
+ 51 18471
+ 18465 18472
+ 5 18206
+ 51 18474
+ 18468 18475
= 18476 1
+ 18195 18472
+ 51 18478
+ 18199 18475
+ 51 18480
= 18481 243
= 18480 1
+ 17992 18472
+ 1 18484
+ 519 18475
+ 5 18486
= 18487 8
= 18486 1
+ 17992 18471
+ 51 18490
+ 519 18474
+ 51 18492
= 18493 243
= 18492 1
spec 18228 18204 18229
subst 18495 18222 18004 18233 18496
refl 18491
law 18498
subst 18494 18490 18004 18497 18499
spec 18064 18471 18071
subst 18489 18491 18032 18500 18501
refl 18485
law 18503
subst 18488 18484 18032 18502 18504
spec 18235 18472 18236
subst 18483 18485 18033 18505 18506
subst 18483 18033 18006 18034 18507
refl 18479
law 18509
subst 18482 18478 18006 18508 18510
+ 18468 1
+ 51 18234
= 18512 18513
spec 16689 18195 16690
spec 18514 18472 18515
subst 18477 18479 18007 18511 18516
* 51 18465
* 243 18465
+ 18518 18519
* 51 18468
* 2635 18468
+ 18521 18522
= 18523 1
+ 18465 18519
+ 18468 18522
= 18526 18512
= 18522 1
+ 1 18000
+ 18465 18529
+ 5 18017
+ 18468 18531
= 18532 1
+ 18195 18529
+ 51 18534
+ 18199 18531
+ 51 18536
= 18537 243
= 18536 1
+ 17992 18529
+ 1 18540
+ 519 18531
+ 5 18542
= 18543 8
spec 18228 18000 18229
refl 18541
law 18546
subst 18544 18540 18204 18545 18547
spec 18235 18529 18236
subst 18539 18541 18471 18548 18549
refl 18535
law 18551
subst 18538 18534 18471 18550 18552
spec 18514 18529 18515
subst 18533 18535 18472 18553 18554
* 1 18465
+ 18518 18556
* 5 18468
+ 18521 18558
= 18559 1
+ 18465 18556
+ 18468 18558
= 18562 18512
= 18558 1
+ 52 18277
+ 14739 18279
= 18566 1
+ 1 18277
+ 5 18279
= 18569 8
refl 18568
law 18571
subst 18570 18277 18000 18286 18572
+ 1 18279
= 18566 18574
refl 18565
law 18576
subst 18575 52 1 14799 18577
subst 18567 18568 18529 18573 18578
spec 14806 18195 14807
subst 18564 18565 18529 18579 18580
refl 18561
law 18582
subst 18563 18556 18529 18581 18583
+ 1 18558
= 18559 18585
= 18521 1
+ 2617 18318
+ 2617 18320
= 18589 1
+ 51 18318
+ 51 18320
= 18592 243
refl 18591
law 18594
subst 18593 18318 18195 18347 18595
= 18589 18351
refl 18588
law 18598
subst 18597 2617 51 2622 18599
subst 18590 18591 18465 18596 18600
spec 16828 18195 16829
subst 18587 18588 18465 18601 18602
refl 18557
law 18604
subst 18586 18518 18465 18603 18605
subst 18560 18561 18530 18584 18606
spec 2638 18465 18374
subst 18528 18557 18530 18607 18608
subst 18528 18530 18472 18555 18609
refl 18525
law 18611
subst 18527 18519 18472 18610 18612
+ 1 18522
= 18523 18614
refl 18520
law 18616
subst 18615 18518 18465 18603 18617
subst 18524 18525 18473 18613 18618
* 18467 1
+ 55 2636
= 18620 18621
spec 2639 243 2640
spec 18622 18465 18623
subst 18470 18520 18473 18619 18624
subst 18470 18473 18007 18517 18625
* 193 1
s 18627
* 18464 18628
* 18467 17997
= 18630 18620
= 17997 1
+ 18195 51
+ 18199 51
= 18634 1
+ 51 17992
+ 1 18636
spec 16167 17992 16169
+ 17992 51
+ 1 18639
+ 519 51
+ 5 18641
= 18642 8
= 18062 18399
spec 15 17992 2573
spec 18644 51 18645
refl 18640
law 18647
subst 18643 18639 18636 18646 18648
spec 18235 51 18236
subst 18635 18640 18637 18649 18650
subst 18635 18637 18465 18638 18651
s 18195
= 1 18634
+ 18195 0
s 18655
+ 18199 0
s 18657
= 18658 193
add0 18195
law 18660
refl 18656
law 18662
subst 18659 18655 18195 18661 18663
addS 18195 0
law 18665
subst 18635 18656 18653 18664 18666
refl 18633
law 18668
subst 18654 18633 18653 18667 18669
= 17997 193
= 17996 1
* 243 1
* 2635 5
= 18674 1
+ 55 17992
+ 255 519
= 18677 18399
refl 18676
law 18679
subst 18678 55 1 8510 18680
spec 2638 1 18374
subst 18675 18676 18195 18681 18682
= 17996 64
refl 18627
law 18685
subst 18684 193 243 17265 18686
subst 18672 18673 18195 18683 18687
refl 18628
law 18689
subst 18671 18627 18195 18688 18690
subst 18632 18653 18633 18670 18691
subst 18632 18633 18465 18652 18692
refl 18629
law 18694
subst 18631 18628 18465 18693 18695
* 1 17997
= 17998 18697
s 193
= 11741 1
+ 243 51
+ 2635 51
= 18702 1
+ 51 2149
+ 51 3096
= 18705 243
refl 18704
law 18707
subst 18706 2149 243 17249 18708
spec 16688 51 17244
subst 18703 18704 18464 18709 18710
s 243
= 1 18702
+ 243 0
s 18714
+ 2635 0
s 18716
= 18717 193
add0 243
law 18719
refl 18715
law 18721
subst 18718 18714 243 18720 18722
addS 243 0
law 18724
subst 18703 18715 18712 18723 18725
refl 18701
law 18727
subst 18713 18701 18712 18726 18728
= 11741 193
refl 18699
law 18731
subst 18730 193 243 17265 18732
subst 18700 18712 18701 18729 18733
subst 18700 18701 18464 18711 18734
* 18699 18628
refl 18736
law 18737
subst 18698 18699 18464 18735 18738
subst 17999 18629 18466 18696 18739
subst 17999 18466 18007 18626 18740
subst 17999 18007 18010 18463 18741
subst 17995 193 5 7988 18742
mp 17988 17989 18743
intro 18744
mp 17985 2573 18745
intro 18746
gen 18747
mp 196 7974 18748
intro 18749
dne 18750
intro 18751
gen 18752
mp 527 17979 18753
intro 18754
spec 198 1 2573
mp 192 18756 7940
intro 18757
gen 18758
mp 518 18755 18759
intro 18760
imp 505 89
all 18762
= 13401 17
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
imp 781 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
* 193 5
spec 495 18774 2573
spec 18773 17 18775
imp 789 89
all 18777
imp 18778 89
spec 18777 1 2573
imp 13408 789
* 552 1
+ 18782 5
= 18783 270
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
imp 11229 18788
imp 18789 89
imp 18790 11238
all 18791
= 498 689
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
imp 280 18797
imp 18798 89
= 689 282
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
imp 280 18804
imp 18805 89
imp 18799 18806
all 18807
all 18808
spec 509 112 2573
spec 18809 17 18810
spec 18792 5 18811
spec 18781 1 18812
mp 505 18813 2573
mp 289 18780 18814
intro 18815
mp 18779 2573 18816
intro 18817
gen 18818
mp 18763 18776 18819
intro 18820
dne 18821
gen 18822
gen 18823
gen 18824
mp 516 18761 18825
intro 18826
mp 504 2573 13547
intro 18828
dne 18829
mp 280 2573 18830
mp 502 2573 2573
intro 18832
intro 18833
mp 504 2573 18834
intro 18835
dne 18836
spec 635 1 2573
= 1 13560
subst 18839 498 127 2573 13568
subst 7662 498 282 13569 18840
mp 283 18838 18841
intro 18842
mp 637 2573 18843
intro 18844
gen 18845
mp 501 18837 18846
intro 18847
dne 18848
mp 286 18831 18849
intro 18850
intro 18851
gen 18852
gen 18853
gen 18854
gen 18855
mp 510 18827 18856
intro 18857
= 484 168
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 482 18863
imp 18864 89
imp 18865 89
all 18866
imp 18867 89
imp 494 18868
all 18869
= 7993 0
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
imp 7992 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
ind 494
+ 58 0
= 18882 0
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
imp 435 18887
imp 18888 89
spec 18878 0 2573
mp 435 2573 17209
* 193 0
+ 18892 0
= 18893 0
spec 18884 0 2573
* 6 0
+ 18896 0
= 18897 1
mul0 193
law 18899
add0 18892
law 18901
subst 18898 18892 0 18900 18902
mp 18894 18895 18903
intro 18904
mp 18886 18891 18905
intro 18906
mp 18889 18890 18907
intro 18908
mp 18880 18881 18909
+ 736 5
= 18911 314
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
imp 8008 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
mp 488 2573 2573
intro 18922
intro 18923
mp 490 2573 18924
intro 18925
dne 18926
+ 13599 5
= 18928 316
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
imp 8023 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
= 6 314
imp 18939 89
= 11444 316
imp 18941 89
all 18942
imp 18943 89
+ 736 168
= 18945 314
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
imp 18944 18950
imp 18951 89
spec 18936 6 2573
imp 7162 89
= 11449 5
imp 18955 89
all 18956
imp 18957 89
imp 18954 18958
imp 6936 18959
spec 210 6 2573
spec 18960 314 18961
mp 12760 18962 2573
mp 18940 18963 2573
mp 18944 2573 18964
+ 483 6
= 18966 168
spec 18947 1 2573
+ 317 168
= 18969 1
s 484
s 13590
= 18972 193
refl 18971
law 18974
subst 18973 484 17 2573 18975
addS 483 5
law 18977
subst 18970 18971 168 18976 18978
mp 18967 18968 18979
intro 18980
mp 18949 18965 18981
intro 18982
mp 18952 18953 18983
intro 18984
mp 18938 2573 18985
intro 18986
+ 736 0
= 18988 314
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
imp 7623 18993
imp 18994 89
spec 18936 0 2573
spec 435 112 2573
mp 7623 2573 18997
* 314 193
+ 18999 0
= 19000 168
spec 18990 193 2573
+ 14013 0
= 19003 1
+ 483 314
= 13858 1
+ 64 1
+ 64 168
= 19007 19008
= 1 316
= 1 168
refl 6
law 19012
subst 19011 6 314 2573 19013
subst 19010 314 6 19014 7038
+ 58 6
refl 19016
law 19017
subst 19009 6 314 19015 19018
subst 19006 18966 168 18979 19019
mulS 314 1
law 19021
add0 18999
law 19023
subst 19004 18999 19005 19022 19024
subst 19004 19005 168 19020 19025
mp 19001 19002 19026
intro 19027
mp 18992 18998 19028
intro 19029
mp 18995 18996 19030
intro 19031
mp 18938 2573 19032
intro 19033
mp 18940 18987 19034
intro 19035
dne 19036
mp 18938 2573 19037
intro 19038
gen 19039
mp 487 18927 19040
intro 19041
dne 19042
intro 19043
mp 490 2573 13749
intro 19045
dne 19046
mp 482 19044 19047
mp 18921 2573 19048
intro 19049
gen 19050
mp 493 2573 19051
intro 19052
dne 19053
intro 19054
gen 19055
mp 18870 18910 19056
gen 19057
mp 496 18858 19058
intro 19059
= 8 314
imp 19061 89
all 19062
imp 19063 89
imp 19064 464
imp 379 19065
all 19066
imp 19067 468
imp 19068 89
imp 19069 89
imp 379 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 476 19075
all 19076
imp 1634 464
imp 379 19078
all 19079
imp 19080 200
imp 19081 89
imp 19082 89
imp 379 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
ind 476
= 59 168
imp 19090 89
all 19091
imp 19092 89
imp 1634 19093
imp 379 19094
all 19095
imp 102 89
imp 19096 19097
imp 19098 89
imp 19099 89
imp 435 19100
imp 19101 89
spec 19086 193 2573
spec 181 0 2573
spec 3032 0 8137
mp 379 19105 2573
mp 1634 19106 2573
mp 1661 19104 19107
intro 19108
dne 19109
intro 19110
intro 19111
gen 19112
mp 19096 2573 19113
mp 102 19114 13383
intro 19115
mp 19099 18891 19116
intro 19117
mp 19102 19103 19118
intro 19119
mp 19088 19089 19120
= 8 316
imp 19122 89
all 19123
imp 19124 89
imp 19125 464
imp 379 19126
all 19127
imp 19128 5569
imp 19129 89
imp 19130 89
imp 379 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
* 5 168
= 243 19137
imp 19138 89
all 19139
imp 19140 89
* 17 314
= 59 19142
imp 19143 89
all 19144
imp 19145 89
imp 19064 19146
imp 379 19147
all 19148
= 113 19137
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 19149 19154
imp 19155 89
imp 19156 89
imp 19141 19157
imp 19158 89
spec 19134 18441 2573
spec 442 6 9105
mp 379 19161 2573
spec 435 5 2573
mp 3028 19162 19163
mp 19141 2573 19164
imp 19011 89
= 70 112
imp 19167 89
all 19168
imp 19169 89
= 70 148
imp 19171 89
all 19172
imp 19173 89
imp 19170 19174
spec 456 1 2573
spec 455 5 19176
spec 19175 168 19177
imp 543 587
imp 379 19179
spec 19180 1 2573
mp 379 19181 2573
spec 458 17 16522
spec 209 168 16520
mp 19064 19184 2573
mp 19166 19185 2573
mp 482 19183 19186
mp 347 19182 19187
mp 464 19178 19188
mp 19146 2573 19189
intro 19190
= 64 19137
spec 19144 5 2573
= 7485 19142
subst 5637 1 168 2573 5639
* 1 314
= 483 19196
spec 66 168 2573
spec 19197 5 19198
subst 19194 168 1 19195 19199
mp 19192 19193 19200
intro 19201
mp 19146 2573 19202
intro 19203
mp 19166 19191 19204
intro 19205
dne 19206
intro 19207
intro 19208
gen 19209
mp 19149 2573 19210
= 8 19137
imp 19212 89
all 19213
imp 19214 89
spec 8302 1 8303
spec 6561 18441 19216
mp 121 19217 2573
spec 385 1 2573
spec 384 6 19219
mp 3028 19220 19163
mp 19215 19218 19221
mp 19153 19211 19222
intro 19223
mp 19156 19165 19224
intro 19225
mp 19159 19160 19226
intro 19227
intro 19228
mp 121 2573 2573
intro 19230
intro 19231
mp 469 2573 19232
intro 19233
dne 19234
mp 121 19229 19235
intro 19236
mp 467 2573 2573
intro 19238
intro 19239
mp 469 2573 19240
intro 19241
dne 19242
mp 467 19237 19243
intro 19244
mp 470 2573 2573
intro 19246
intro 19247
mp 472 2573 19248
intro 19249
dne 19250
mp 470 19245 19251
intro 19252
mp 472 2573 12721
intro 19254
dne 19255
mp 379 19253 19256
intro 19257
mp 473 19258 2573
mp 19136 2573 19259
intro 19260
gen 19261
mp 475 2573 19262
intro 19263
dne 19264
intro 19265
gen 19266
mp 19077 19121 19267
gen 19268
mp 478 19060 19269
intro 19270
+ 3100 1
= 19272 3096
imp 19273 89
all 19274
imp 19275 89
= 9959 18
imp 19277 89
all 19278
imp 19279 89
imp 19280 3086
all 19281
spec 166 5 2573
spec 19282 1 19283
spec 164 51 19284
= 169 3096
imp 19286 89
all 19287
imp 19288 89
= 19272 168
imp 19290 89
all 19291
imp 19292 89
+ 9913 1
= 19294 314
imp 19295 89
all 19296
imp 19297 89
= 19294 5
imp 19299 89
all 19300
imp 19301 89
imp 6936 19302
imp 19298 19303
+ 9948 1
= 19305 17
imp 19306 89
all 19307
imp 19308 89
= 19305 5
imp 19310 89
all 19311
imp 19312 89
imp 108 19313
imp 19309 19314
all 19315
spec 125 3096 2573
spec 19316 6 19317
spec 19304 2149 19318
= 3096 6
imp 7163 19302
spec 110 3096 2573
spec 19321 6 19322
subst 19011 6 2635 7178 19013
subst 7163 2635 6 19324 3104
mp 19320 19323 19325
mp 19293 19319 19326
= 7 3096
imp 19328 89
all 19329
imp 19330 89
imp 186 6936
imp 7670 19332
spec 8348 193 8349
spec 19333 2149 19334
mp 173 19335 2573
= 193 2149
imp 17247 186
spec 110 193 2573
spec 19338 2149 19339
subst 17250 2149 243 17249 17263
subst 17247 243 2149 19341 17265
mp 19337 19340 19342
mp 19331 19336 19343
mp 19289 19327 19344
mp 19276 19285 19345
intro 19346
gen 19347
gen 19348
mp 460 19271 19349
intro 19350
= 7152 528
imp 19352 89
all 19353
imp 19354 89
* 112 64
= 19356 69
spec 19353 64 2573
* 127 7010
= 19359 1
* 445 5
* 1520 17
= 19362 7485
refl 19361
law 19364
subst 19363 445 17 2573 19365
= 1 19362
spec 9835 5 9841
subst 19367 19361 19356 19368 19365
subst 19360 19361 69 19366 19369
mp 19357 19358 19370
intro 19371
mp 19355 2573 19372
intro 19373
gen 19374
mp 448 2573 19375
intro 19376
dne 19377
intro 19378
gen 19379
gen 19380
gen 19381
mp 457 19351 19382
intro 19383
+ 2617 1
= 19385 69
imp 19386 89
all 19387
imp 19388 89
= 243 2617
imp 19390 89
all 19391
imp 19392 89
= 19385 5
imp 19394 89
all 19395
imp 19396 89
imp 19397 379
imp 19393 19398
spec 3033 2617 3034
spec 19399 59 19400
= 51 2617
= 51 1
imp 19403 379
spec 110 51 2573
spec 19404 2617 19405
= 1 2617
refl 2617
law 19408
subst 19407 2617 51 2622 19409
mp 19402 19406 19410
mp 19393 19401 19411
= 19385 148
imp 19413 89
all 19414
imp 19415 89
imp 379 19416
imp 664 19417
= 14281 1520
imp 19419 89
all 19420
imp 19421 89
imp 108 19422
imp 539 19423
all 19424
spec 14296 5 14297
spec 19425 51 19426
spec 19418 1 19427
mp 247 19428 2573
mp 379 19429 2573
mp 19389 19412 19430
intro 19431
intro 19432
gen 19433
gen 19434
mp 444 19384 19435
intro 19436
gen 3041
mp 436 19437 19438
intro 19439
= 51 262
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 260 19445
imp 19446 89
= 51 282
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 280 19452
imp 19453 89
s 348
+ 19455 1
= 19456 296
imp 19457 89
all 19458
imp 19459 89
+ 301 348
= 51 19461
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
imp 19460 19466
imp 19467 89
imp 19454 19468
imp 398 19469
all 19470
all 19471
imp 19447 89
imp 19472 19473
imp 19474 89
imp 19475 89
imp 19447 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
spec 428 51 2573
s 2617
= 238 19483
imp 19484 89
all 19485
imp 19486 89
* 1 19483
+ 19488 51
= 51 19489
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
imp 19487 19494
imp 19495 89
* 168 51
s 19497
= 7 19498
imp 19499 89
all 19500
imp 19501 89
* 1 19498
+ 19503 5
= 51 19504
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
imp 19502 19509
imp 19510 89
s 1662
+ 19512 1
* 294 51
s 19514
= 19513 19515
imp 19516 89
all 19517
imp 19518 89
* 1 19515
+ 19520 1662
= 51 19521
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 19519 19526
imp 19527 89
imp 19511 19528
imp 398 19529
all 19530
all 19531
imp 19496 89
imp 19532 19533
imp 19534 89
imp 19535 89
imp 19496 19536
imp 19537 89
spec 19479 51 2573
+ 237 0
= 19540 19483
spec 19485 0 2573
= 19540 1
= 1 19483
= 19483 1
= 19483 193
refl 19483
law 19547
subst 19546 2617 51 2622 19548
subst 19545 237 2612 2660 19549
subst 19544 19483 2612 19550 19548
+ 2612 0
add0 2612
law 19553
= 19540 2810
refl 19540
law 19556
subst 19555 237 2612 2660 19557
subst 19543 19552 2612 19554 19558
subst 19543 2612 19483 19551 19559
mp 19541 19542 19560
intro 19561
mp 19487 2573 19562
* 0 19483
+ 19564 51
= 51 19565
spec 19491 0 2573
= 1 19565
= 19565 1
+ 0 51
spec 3 51 2573
= 19565 2149
= 19564 1
* 0 2612
spec 49 2612 2573
= 19564 48
refl 19564
law 19577
subst 19576 19483 2612 19550 19578
subst 19573 19574 0 19575 19579
refl 19565
law 19581
subst 19572 19564 0 19580 19582
subst 19569 19570 51 19571 19583
subst 19568 19565 51 19584 19582
mp 19566 19567 19585
intro 19586
mp 19493 19563 19587
intro 19588
mp 19496 2573 19589
mp 19532 2573 12811
mp 19496 19591 19589
intro 19592
mp 19535 19590 19593
intro 19594
mp 19538 19539 19595
intro 19596
mp 19481 19482 19597
intro 19598
gen 19599
mp 431 19440 19600
intro 19601
= 1605 17
imp 19603 89
all 19604
imp 19605 89
= 113 148
imp 19607 89
all 19608
imp 19609 89
= 128 146
imp 19611 89
all 19612
imp 19613 89
imp 6774 800
imp 19614 19615
spec 8302 70 8303
spec 19616 5 19617
= 128 1520
imp 19619 89
all 19620
imp 19621 89
imp 379 19622
spec 385 17 2573
spec 19623 1 19624
mp 379 19625 7886
mp 19610 19618 19626
= 148 1
imp 19628 6774
spec 110 70 2573
spec 19629 5 19630
mp 387 19631 2573
mp 19606 19627 19632
intro 19633
mul0 17
law 19635
= 148 445
refl 70
law 19638
subst 19637 1 0 2573 19639
subst 19628 5902 0 19636 19640
= 1 148
subst 19642 70 5 2573 19639
subst 1527 70 0 19641 19643
mp 253 2573 19644
intro 19645
mp 192 19634 19646
mp 117 2573 19647
intro 19648
gen 19649
mp 389 2573 19650
intro 19651
dne 19652
intro 19653
intro 19654
gen 19655
gen 19656
mp 394 19602 19657
intro 19658
+ 7132 1
= 19660 69
imp 19661 89
all 19662
imp 19663 89
= 25 7132
imp 19665 89
all 19666
imp 19667 89
= 113 7134
imp 19669 89
all 19670
imp 19671 89
+ 7134 1
= 19673 5
imp 19674 89
all 19675
imp 19676 89
imp 19677 121
imp 19672 19678
spec 6562 14739 6563
spec 19679 59 19680
= 5 14739
imp 1527 121
spec 110 5 2573
spec 19683 14739 19684
= 1 7132
refl 14739
law 19687
subst 19686 14739 5 9635 19688
mp 19682 19685 19689
mp 19668 19681 19690
= 19673 148
imp 19692 89
all 19693
imp 19694 89
imp 379 19695
imp 5492 19696
all 6796
= 6798 148
imp 19699 89
all 19700
imp 19701 89
imp 108 19702
imp 7661 19703
all 19704
all 19705
spec 157 5 2573
spec 19706 5 19707
spec 19698 51 19708
spec 19697 1 19709
mp 12752 19710 12754
mp 379 19711 2573
mp 19664 19691 19712
intro 19713
gen 19714
gen 19715
mp 386 19659 19716
intro 19717
mp 366 2573 2573
intro 19719
intro 19720
mp 368 2573 19721
intro 19722
dne 19723
mp 363 2573 2573
intro 19725
intro 19726
mp 365 19724 19727
intro 19728
dne 19729
mp 242 19730 2573
mp 247 19731 2573
intro 19732
intro 19733
intro 19734
gen 19735
gen 19736
gen 19737
mp 375 19718 19738
intro 19739
imp 5637 89
spec 209 5 16520
imp 468 347
spec 206 5 2573
spec 19743 1 19744
mp 200 19745 2573
mp 204 19742 19746
spec 19683 1 19684
subst 5637 1 5 2573 5639
mp 104 19748 19749
mp 108 2573 19750
intro 19751
mp 19741 19747 19752
intro 19753
gen 19754
gen 19755
mp 236 19740 19756
intro 19757
imp 1424 216
imp 132 191
imp 19760 89
imp 19759 19761
imp 19762 89
imp 19763 89
all 19764
imp 19765 89
spec 19764 1 2573
intro 2573
mp 220 2573 19768
mp 117 2573 2573
intro 19770
dne 19771
intro 19772
mp 221 19769 19773
intro 19774
mp 224 19767 19775
intro 19776
mp 19766 2573 19777
intro 19778
gen 19779
mp 203 19746 19780
intro 19781
dne 19782
mp 227 2573 19783
intro 19784
= 2810 5
imp 204 19786
imp 108 1652
imp 19788 89
imp 19787 19789
imp 19790 89
spec 225 0 2573
= 7164 1
spec 213 5 6539
mp 204 19794 2573
mp 108 19795 2573
subst 19793 1 5 19796 17255
intro 19797
mp 19787 2573 19798
mp 19788 19799 5971
intro 19800
mp 19791 19792 19801
intro 19802
mp 227 2573 19803
intro 19804
mp 200 19785 19805
intro 19806
dne 19807
gen 19808
gen 19809
mp 229 19758 19810
intro 19811
spec 8348 1 8349
spec 16306 5 19813
spec 11722 1 11723
mp 108 19815 2573
mp 187 19816 2573
mp 186 19814 19817
mp 204 19818 2573
mp 8334 8335 19819
intro 19820
dne 19821
intro 19822
intro 19823
gen 19824
gen 19825
mp 215 19812 19826
intro 19827
mp 192 18756 2573
spec 1580 1 2573
+ 316 5
= 19831 1
= 1 133
refl 135
law 19834
subst 19833 135 17 2573 19835
subst 1468 17 135 19836 3052
= 19831 128
+ 51 7128
+ 112 193
+ 127 6
= 1 19841
= 19841 1
+ 127 2635
= 19844 1
+ 51 7090
= 19846 243
spec 15126 1 15127
refl 9939
law 19849
subst 19847 113 7128 19848 19850
+ 127 243
+ 51 128
= 19852 19853
spec 15138 51 15139
spec 19854 1 19855
subst 19845 9939 19839 19851 19856
= 19841 128
refl 19840
law 19859
subst 19858 193 243 17265 19860
subst 19843 9938 19839 19857 19861
subst 19842 19840 19839 19862 19860
+ 9887 1
+ 9936 5
= 19865 1
+ 9936 1
= 19867 19853
spec 16689 112 16690
spec 19868 1 19869
subst 19866 9939 19839 19851 19870
= 19831 13
refl 315
law 19873
subst 19872 314 9887 15710 19874
subst 19832 19864 19839 19871 19875
subst 19832 19839 19840 19863 19876
subst 19838 193 5 7988 19877
subst 19832 135 17 19837 19878
mp 1362 19830 19879
intro 19880
mp 1582 2573 19881
intro 19882
gen 19883
mp 196 19829 19884
intro 19885
dne 19886
mp 1365 2573 19887
intro 19888
= 112 113
subst 19890 0 1 5640 9673
subst 3098 25 5 2573 19891
mp 37 2573 19892
intro 19893
dne 19894
mp 1365 2573 19895
intro 19896
mp 192 19889 19897
intro 19898
dne 19899
mp 1365 2573 19900
intro 19901
gen 19902
mp 107 2573 19903
intro 19904
dne 19905
intro 19906
intro 19907
gen 19908
gen 19909
mp 211 19828 19910
intro 19911
= 8 168
imp 19913 89
all 19914
imp 19915 89
imp 1441 19916
all 19917
imp 206 19918
all 19919
imp 97 89
imp 19921 1634
all 19922
ind 206
mp 97 2573 3040
intro 19925
dne 19926
intro 19927
gen 19928
mp 19923 19924 19929
= 25 314
imp 19931 89
all 19932
imp 19933 89
spec 174 17 8477
spec 5570 1 2573
imp 800 7645
spec 175 17 2573
spec 19937 1 19938
mp 121 19939 2573
subst 1369 193 5 7988 19940
mp 1365 2573 19941
intro 19942
mp 468 19936 19943
mp 347 19935 19944
subst 19125 193 5 7988 19945
mp 19934 2573 19946
intro 19947
gen 19948
mp 196 19829 19949
intro 19950
dne 19951
mp 19916 2573 19952
intro 19953
spec 97 6 2573
subst 19064 0 1 5640 19955
mp 19916 2573 19956
intro 19957
mp 192 19954 19958
intro 19959
dne 19960
intro 19961
gen 19962
intro 19963
gen 19964
mp 19920 19930 19965
mp 207 19912 19966
intro 19967
= 193 0
imp 19969 89
= 6 193
imp 19971 89
all 19972
imp 19973 89
imp 19970 19974
imp 198 19975
all 19976
imp 1652 89
= 0 193
imp 19979 89
all 19980
imp 19981 89
imp 19978 19982
ind 198
mp 1652 2573 2755
intro 19985
dne 19986
intro 19987
mp 19983 19984 19988
= 193 193
spec 19972 1 2573
refl 193
law 19992
mp 19990 19991 19993
intro 19994
intro 19995
intro 19996
gen 19997
mp 19977 19989 19998
mp 199 19968 19999
intro 20000
mp 186 19814 2573
spec 110 1 2573
spec 109 5 20003
subst 1487 5 1 2573 3738
mp 5637 20004 20005
mp 204 20002 20006
mp 8334 8335 20007
intro 20008
intro 20009
gen 20010
gen 20011
mp 190 20001 20012
intro 20013
nz 1
law 20015
+ 5 193
= 20017 7164
+ 1 6
= 20019 2810
= 6 0
imp 20020 20021
+ 1 168
= 20023 13
= 168 5
imp 20024 20025
all 20026
spec 46 193 2573
spec 20027 0 20028
spec 20022 5 20029
+ 17 6
= 20031 1
= 1 7166
refl 7164
law 20034
subst 20033 7164 5 7170 20035
subst 17223 5 7164 20036 2573
+ 17 2635
= 20038 1
+ 17 243
= 20040 17232
spec 14980 51 14981
spec 20041 1 20042
subst 20039 16166 17220 17230 20043
= 20031 25
refl 20017
law 20046
subst 20045 193 243 17265 20047
subst 20032 16165 17220 20044 20048
subst 20032 17220 7 17242 20049
subst 20032 7 7164 20037 20050
mp 20018 20030 20051
mp 19969 20016 20052
mp 89 2573 20053
intro 20054
gen 20055
mp 179 2573 20056
intro 20057
dne 20058
intro 20059
gen 20060
mp 182 20014 20061
intro 20062
spec 7668 1 2573
= 7255 193
subst 8241 25 5 2573 8244
subst 1487 5 25 20066 3738
= 7255 1
+ 51 42
s 25
= 1 7256
= 7256 1
+ 42 51
+ 8180 51
= 20074 1
+ 1 7124
spec 16167 17 16169
+ 1 3100
+ 5 9913
= 20079 8
refl 20078
law 20081
subst 20080 3100 7124 9912 20082
= 8181 14978
spec 22 17 14689
spec 20084 51 20085
subst 20075 20078 20076 20083 20086
subst 20075 20076 20069 20077 20087
s 42
= 1 20074
+ 42 0
s 20091
+ 8180 0
s 20093
= 20094 193
add0 42
law 20096
refl 20092
law 20098
subst 20095 20091 42 20097 20099
addS 42 0
law 20101
subst 20075 20092 20089 20100 20102
refl 20073
law 20104
subst 20090 20073 20089 20103 20105
= 7256 193
refl 20070
law 20108
subst 20107 25 42 8242 20109
subst 20072 20089 20073 20106 20110
subst 20072 20073 20069 20088 20111
subst 20071 20070 20069 20112 20109
+ 9887 5
= 20114 1
+ 51 135
= 20116 243
refl 17232
law 20118
subst 20117 25 42 8242 20119
= 19864 9939
spec 16689 17 16690
spec 20121 1 20122
subst 20115 17232 20069 20120 20123
= 7255 13
refl 169
law 20126
subst 20125 168 7124 9927 20127
subst 20068 17231 20069 20124 20128
subst 20068 20069 20070 20113 20129
subst 20065 25 5 20067 20130
mp 170 20064 20131
intro 20132
mp 7670 2573 20133
intro 20134
gen 20135
mp 107 2573 20136
intro 20137
dne 20138
intro 20139
gen 20140
gen 20141
mp 176 20063 20142
intro 20143
spec 130 1 2573
+ 113 5
= 20146 18
= 9959 113
= 7090 112
imp 20148 20149
= 12271 8
= 12270 5
imp 20151 20152
all 20153
spec 40 113 2573
spec 20154 17 20155
spec 20150 5 20156
+ 7090 17
= 20158 1
+ 1 8180
+ 133 5
= 1 20161
= 20161 1
+ 8203 5
= 20164 1
+ 5 7128
spec 32 112 14996
+ 17 7090
= 20168 25
refl 14978
law 20170
subst 20169 113 7128 19848 20171
+ 17 128
= 8204 20173
spec 14647 112 14648
spec 20174 1 20175
subst 20165 14978 20166 20172 20176
subst 20165 20166 20160 20167 20177
= 20161 13
spec 15126 5 15127
refl 159
law 20181
subst 20179 135 8180 20180 20182
subst 20163 8181 20160 20178 20183
subst 20162 159 20160 20184 20182
+ 7128 5
+ 5 127
+ 20187 17
= 20188 1
+ 1 135
+ 5 133
= 20191 8
refl 20190
law 20193
subst 20192 135 8180 20180 20194
+ 20187 1
= 20196 9942
spec 22 112 14689
spec 20197 5 20198
subst 20189 20190 20160 20195 20199
= 20158 42
refl 20146
law 20202
subst 20201 113 7128 19848 20203
subst 20159 20186 20160 20200 20204
subst 20159 20160 159 20185 20205
subst 20159 159 18 2573 20206
mp 20147 20157 20207
mp 114 20145 20208
intro 20209
mp 132 2573 20210
intro 20211
gen 20212
mp 162 2573 20213
intro 20214
dne 20215
intro 20216
gen 20217
gen 20218
gen 20219
mp 167 20144 20220
intro 20221
= 2072 146
imp 20223 89
all 20224
imp 20225 89
= 1938 1166
imp 20227 89
all 20228
imp 20229 89
+ 1662 7152
+ 1166 20231
= 20232 146
spec 20228 20231 2573
+ 11264 64
+ 1937 20235
= 20236 1086
= 1 14535
refl 646
law 20239
subst 20238 646 127 2573 20240
subst 7385 127 646 20241 7791
* 14535 5
+ 11264 20243
+ 1937 20244
* 14535 1
= 20245 20246
= 1 7090
refl 113
law 20249
subst 20248 113 17 2573 20250
subst 1468 17 113 20251 3052
= 20245 1
+ 1662 941
+ 7844 20254
+ 64 20255
* 646 113
* 14535 7090
= 1 20258
= 20258 1
+ 5 399
* 20261 7128
+ 17 270
* 20263 20187
= 20264 1
+ 64 1662
+ 7844 941
+ 20266 20267
+ 7010 11264
+ 981 11172
+ 20269 20270
= 20271 1
+ 1662 20267
+ 64 20273
+ 11264 20270
+ 7010 20275
= 20276 7021
+ 11264 8548
+ 981 16674
= 20278 20279
spec 17671 7844 17672
spec 20280 941 20281
refl 20274
law 20283
subst 20277 20273 20255 20282 20284
+ 20269 1
+ 7010 16674
= 20286 20287
spec 15495 1662 15496
spec 20288 20267 20289
subst 20272 20274 20256 20285 20290
* 5 7128
* 399 7128
+ 20292 20293
* 17 20187
* 270 20187
+ 20295 20296
= 20297 1
+ 20266 20293
+ 20269 20296
= 20300 20286
= 20296 1
+ 4704 1166
+ 4568 1937
= 20304 1
+ 7844 1166
+ 981 1937
= 20307 8548
spec 15209 112 15210
refl 20306
law 20310
subst 20308 1166 941 20309 20311
+ 1 1937
= 20304 20313
refl 20303
law 20315
subst 20314 4704 7844 15211 20316
subst 20305 20306 20267 20312 20317
* 270 8
+ 4568 15208
= 20319 20320
* 689 8
+ 5067 17815
= 20322 20323
all 20324
spec 74 399 2573
spec 20325 1 20326
spec 20321 112 20327
subst 20302 20303 20267 20318 20328
refl 20299
law 20330
subst 20301 20293 20267 20329 20331
+ 1 20296
= 20297 20333
= 20295 1
+ 59 1662
+ 69 11264
= 20337 17508
refl 20336
law 20339
subst 20338 59 64 16730 20340
spec 14755 1 14756
spec 72 112 20342
subst 20335 20336 20266 20341 20343
refl 20294
law 20345
subst 20334 20292 20266 20344 20346
subst 20298 20299 20268 20332 20347
* 20263 1
+ 70 15208
= 20349 20350
* 135 1
+ 445 59
= 20352 20353
all 20354
spec 80 5 2573
spec 20355 399 20356
spec 20351 7128 20357
subst 20265 20294 20268 20348 20358
subst 20265 20268 20256 20291 20359
* 20261 113
* 20263 7090
= 20362 20349
refl 20361
law 20364
subst 20363 113 7128 19848 20365
* 1 7090
= 20258 20367
spec 14847 5 14848
refl 20257
law 20370
subst 20368 646 20261 20369 20371
subst 20260 20361 20262 20366 20372
subst 20260 20262 20256 20360 20373
subst 20259 20257 20256 20374 20371
+ 7844 1662
+ 64 20376
+ 941 20377
+ 981 11264
+ 7010 20379
+ 11172 20380
= 20381 1
+ 941 20376
+ 64 20383
+ 11172 20379
+ 7010 20385
= 20386 7021
= 20385 1
+ 941 1662
+ 7844 20389
+ 11172 11264
+ 981 20391
= 20392 8548
+ 11172 1
+ 1 11172
= 20394 20395
spec 15 941 2573
spec 20396 1662 20397
refl 20390
law 20399
subst 20393 20389 20254 20398 20400
+ 11172 8548
+ 981 20394
= 20402 20403
+ 11199 8
+ 11199 1
+ 5 20406
= 20405 20407
all 20408
spec 34 941 2573
spec 20409 7844 20410
spec 20404 1662 20411
subst 20388 20390 20255 20401 20412
refl 20384
law 20414
subst 20387 20383 20255 20413 20415
+ 11172 7021
+ 7010 20394
= 20417 20418
spec 20409 64 20410
spec 20419 20376 20420
subst 20382 20384 20256 20416 20421
* 646 1
+ 1662 20423
+ 941 20424
+ 11172 20244
= 20426 20394
= 20244 1
+ 64 7844
+ 1662 20429
+ 7010 981
+ 11264 20431
= 20432 1
+ 1662 7844
+ 64 20434
+ 11264 981
+ 7010 20436
= 20437 7021
spec 17509 7844 17510
refl 20435
law 20440
subst 20438 20434 20376 20439 20441
+ 11264 7021
= 20443 20287
spec 17671 64 17672
spec 20444 7844 20445
subst 20433 20435 20377 20442 20446
= 20244 16674
= 20243 1
* 20261 1
* 20263 5
= 20451 1
+ 59 4704
+ 69 4568
= 20454 1
+ 64 4704
+ 7010 4568
= 20457 7021
refl 20456
law 20459
subst 20458 4704 7844 15211 20460
= 20454 15215
refl 20453
law 20463
subst 20462 59 64 16730 20464
subst 20455 20456 20429 20461 20465
spec 20351 1 20357
subst 20452 20453 20429 20466 20467
= 20243 64
refl 20423
law 20470
subst 20469 646 20261 20369 20471
subst 20449 20450 20429 20468 20472
refl 20424
law 20474
subst 20448 20423 20429 20473 20475
subst 20428 20430 20377 20447 20476
refl 20425
law 20478
subst 20427 20424 20377 20477 20479
+ 1 20244
= 20245 20481
+ 1166 20424
refl 20483
law 20484
subst 20482 1166 941 20309 20485
subst 20253 20425 20378 20480 20486
subst 20253 20378 20256 20422 20487
subst 20253 20256 20257 20375 20488
subst 20247 113 17 20252 20489
subst 20237 646 127 20242 20490
mp 20233 20234 20491
intro 20492
mp 20230 2573 20493
intro 20494
gen 20495
mp 116 2573 20496
intro 20497
dne 20498
mp 20226 2573 20499
intro 20500
gen 20501
mp 131 2573 20502
intro 20503
dne 20504
intro 20505
intro 20506
gen 20507
gen 20508
gen 20509
gen 20510
mp 158 20222 20511
intro 20512
= 8258 133
imp 20514 89
all 20515
imp 20516 89
+ 1169 1
= 20518 7224
imp 20519 89
all 20520
imp 20521 89
+ 7224 8
= 20523 133
spec 20520 8 2573
+ 1169 18
= 20526 7128
+ 14535 1
= 20526 20528
= 20526 1
+ 5 8220
+ 1 20531
+ 646 113
+ 14535 7090
= 1 20534
= 20534 1
+ 20261 7128
+ 20263 20187
= 20538 1
+ 1 8220
+ 5 20540
spec 32 8220 14996
+ 399 7128
+ 5 20543
+ 270 20187
+ 17 20545
= 20546 25
= 20545 1
+ 1 7224
+ 5 1169
= 20550 8
spec 14847 112 14848
refl 20549
law 20553
subst 20551 7224 8220 20552 20554
+ 689 8
+ 5 3153
= 20556 20557
all 20558
spec 34 399 2573
spec 20559 1 20560
spec 9904 112 20561
subst 20548 20549 20540 20555 20562
refl 20544
law 20564
subst 20547 20543 20540 20563 20565
+ 20263 1
+ 17 1899
= 20567 20568
spec 14647 399 14648
spec 20569 7128 20570
subst 20539 20544 20541 20566 20571
subst 20539 20541 20532 20542 20572
+ 20261 113
+ 20263 7090
= 20575 20567
refl 20574
law 20577
subst 20576 113 7128 19848 20578
+ 1 7090
= 20534 20580
refl 20533
law 20582
subst 20581 646 20261 20369 20583
subst 20536 20574 20537 20579 20584
subst 20536 20537 20532 20573 20585
subst 20535 20533 20532 20586 20583
+ 8220 13
+ 127 270
+ 20589 8219
= 20590 1
+ 1 20261
+ 112 20592
+ 5 20263
+ 127 20594
= 20595 1
+ 112 20261
+ 1 20597
+ 127 20263
+ 5 20599
= 20600 8
+ 127 25
= 20602 20173
spec 15138 5 15139
spec 20603 399 20604
refl 20598
law 20606
subst 20601 20597 20531 20605 20607
spec 9943 20261 15146
subst 20596 20598 20532 20608 20609
+ 399 13
+ 112 20611
+ 270 8219
+ 127 20613
= 20614 128
= 20613 1
+ 1 646
+ 5 14535
= 20618 8
refl 20617
law 20620
subst 20619 646 20261 20369 20621
spec 9904 5 20561
subst 20616 20617 20592 20622 20623
refl 20612
law 20625
subst 20615 20611 20592 20624 20626
+ 20589 1
+ 127 1899
= 20628 20629
+ 646 1
= 20631 15135
all 20632
spec 23 112 2573
spec 20633 399 20634
spec 20630 13 20635
subst 20591 20612 20593 20627 20636
subst 20591 20593 20532 20610 20637
+ 8220 8
+ 20589 18
= 20640 20628
refl 20639
law 20642
subst 20641 8 13 14938 20643
+ 1 18
= 20526 20645
refl 20523
law 20647
subst 20646 7224 8220 20552 20648
subst 20530 20639 20588 20644 20649
subst 20530 20588 20532 20638 20650
subst 20530 20532 20533 20587 20651
subst 20529 113 17 20252 20652
subst 20527 646 127 20242 20653
mp 20524 20525 20654
intro 20655
mp 20522 2573 20656
intro 20657
gen 20658
mp 116 2573 20659
intro 20660
dne 20661
mp 20517 2573 20662
intro 20663
gen 20664
mp 131 2573 20665
intro 20666
dne 20667
intro 20668
intro 20669
gen 20670
gen 20671
gen 20672
gen 20673
mp 145 20513 20674
intro 20675
= 9941 17
spec 7659 8 2573
+ 399 18
= 20679 1
= 20679 13
= 1 12270
subst 20682 7090 112 2573 12395
refl 112
law 20684
subst 7329 112 7090 20683 20685
+ 1 20187
+ 12270 5
= 1 20688
= 20688 1
+ 12557 5
= 20691 1
+ 5 7777
spec 32 127 14996
+ 17 646
= 20695 25
spec 9893 1 9894
refl 9942
law 20698
subst 20696 128 7777 20697 20699
+ 12557 1
+ 17 1283
= 20701 20702
spec 14647 127 14648
spec 20703 1 20704
subst 20692 9942 20693 20700 20705
subst 20692 20693 20687 20694 20706
= 20688 13
spec 9893 5 9894
refl 9959
law 20710
subst 20708 7090 20187 20709 20711
subst 20690 20196 20687 20707 20712
subst 20689 9959 20687 20713 20711
+ 127 13
+ 399 8219
= 20716 1
+ 5 12270
= 20718 8
refl 20580
law 20720
subst 20719 7090 20187 20709 20721
spec 9905 1 9906
spec 15137 5 20723
subst 20717 20580 20687 20722 20724
= 20679 1283
refl 9941
law 20727
subst 20726 8 13 14938 20728
subst 20680 20715 20687 20725 20729
subst 20680 20687 9959 20714 20730
subst 20681 7090 112 20686 20731
subst 20680 113 17 20252 20732
mp 20677 20678 20733
intro 20734
mp 7661 2573 20735
intro 20736
gen 20737
mp 116 2573 20738
intro 20739
dne 20740
mp 3086 2573 20741
intro 20742
gen 20743
mp 116 2573 20744
intro 20745
dne 20746
intro 20747
intro 20748
gen 20749
gen 20750
gen 20751
mp 126 20676 20752
intro 20753
spec 106 0 2573
= 7166 1
subst 20756 5 1 2573 7170
mp 19793 20755 20757
intro 20758
intro 20759
gen 20760
gen 20761
mp 111 20754 20762
intro 20763
= 2149 193
spec 100 51 2573
= 1 6
subst 20767 193 243 17265 19993
subst 17251 243 193 20768 17249
mp 20765 20766 20769
intro 20770
gen 20771
mp 103 20764 20772
intro 20773
spec 95 1 2573
mp 3 20775 7481
intro 20776
gen 20777
mp 98 20774 20778
intro 20779
= 2810 1
spec 90 0 2573
mp 20781 20782 17255
intro 20783
gen 20784
mp 93 20780 20785
intro 20786
* 69 193
* 5 193
* 17 20789
= 20788 20790
imp 84 20791
all 20792
* 59 0
* 1 0
* 5 20795
= 20794 20796
ind 84
* 69 0
= 20799 1
= 5902 70
= 1 5973
mul0 1
law 20803
refl 20795
law 20805
subst 20802 20795 0 20804 20806
refl 5973
law 20808
subst 20801 0 20795 20807 20809
= 1 5902
subst 20811 5973 0 5988 20809
subst 2746 5973 20796 20810 20812
mul0 59
law 20814
subst 20800 0 20796 20813 20815
mp 20797 20798 20816
* 528 6
= 20818 1
+ 82 69
* 528 5
+ 20821 528
= 20822 1
+ 83 69
+ 17921 528
= 20825 1
+ 59 5
* 17 20827
+ 69 17
* 112 20829
= 20830 445
= 1 1595
mulS 5 1
law 20833
refl 20789
law 20835
subst 20832 20789 20827 20834 20836
refl 20828
law 20838
subst 20831 20827 20789 20837 20839
= 1 20830
* 112 1454
+ 17921 445
= 20842 20843
spec 7155 59 7156
spec 20844 5 20845
subst 20841 20828 20824 20846 20839
subst 20826 20828 20790 20840 20847
= 20822 7141
refl 20820
law 20850
subst 20849 82 83 2573 20851
subst 20823 20824 20790 20848 20852
mulS 69 1
law 20854
subst 20819 20820 20790 20853 20855
intro 20856
gen 20857
mp 20793 20817 20858
gen 20859
gen 20860
mp 87 20787 20861
intro 20862
* 7097 5
= 20864 1
* 1 18
* 5 7097
= 20867 1
+ 7485 64
+ 1662 7010
= 20870 1
+ 70 64
+ 148 7010
= 20873 1605
spec 66 1 2573
spec 65 5 20875
refl 20872
law 20877
subst 20874 64 59 20876 20878
= 20870 7011
spec 65 17 20875
refl 20869
law 20882
subst 20880 7485 70 20881 20883
subst 20871 20872 77 20879 20884
* 5 113
+ 1662 59
= 20886 20887
spec 73 17 14791
spec 20888 5 20889
subst 20868 20869 77 20885 20890
* 7097 1
* 1 7097
= 20892 20893
spec 66 18 2573
spec 20894 1 20895
subst 20865 20866 77 20891 20896
gen 20897
gen 20898
gen 20899
mp 81 20863 20900
intro 20901
* 17 20017
* 17 193
+ 69 20904
= 20903 20905
imp 72 20906
all 20907
* 5 2810
+ 59 5973
= 20909 20910
ind 72
* 17 7164
= 20913 1
= 69 1
+ 59 0
+ 69 0
= 20917 1454
refl 20916
law 20919
subst 20918 0 5973 20812 20920
= 1 20917
add0 59
law 20923
subst 20922 20916 59 20924 20920
subst 20915 20916 20910 20921 20925
= 20913 70
refl 20909
law 20928
subst 20927 2810 1 17255 20929
subst 20914 59 20910 20926 20930
mp 20911 20912 20931
* 112 20031
= 20933 1
* 17 9
s 18
* 112 20936
= 20937 1
+ 68 17
* 112 18
+ 20940 112
= 20941 1
+ 71 17
+ 528 148
+ 20944 112
= 20945 1
+ 70 17
+ 69 20947
+ 148 112
+ 528 20949
= 20950 1544
* 112 6
= 1 20952
mulS 17 1
law 20954
refl 20904
law 20956
subst 20953 20904 20947 20955 20957
refl 20948
law 20959
subst 20951 20947 20904 20958 20960
+ 20944 1
+ 528 1605
= 20962 20963
+ 6040 1
+ 1510 8
= 20965 20966
all 20967
spec 23 69 2573
spec 20968 70 20969
spec 20964 17 20970
subst 20946 20948 20905 20961 20971
= 20941 7128
refl 20939
law 20974
subst 20973 68 71 2573 20975
subst 20942 20943 20905 20972 20976
mulS 17 8
law 20978
subst 20938 20939 20905 20977 20979
= 20933 445
addS 5 1
law 20982
refl 20903
law 20984
subst 20981 20017 9 20983 20985
subst 20934 20935 20905 20980 20986
intro 20987
gen 20988
mp 20908 20932 20989
gen 20990
gen 20991
mp 75 20902 20992
intro 20993
= 20789 18774
imp 65 20995
all 20996
= 20795 48
ind 65
= 5973 1
= 1 7483
spec 49 1 2573
refl 48
law 21003
subst 21001 48 0 21002 21004
subst 21000 0 48 21005 20804
mp 20998 20999 21006
= 1595 1
= 20829 1
+ 64 5
* 6 17
= 1 21011
spec 62 1 2573
spec 61 5 21013
refl 18774
law 21015
subst 21012 18774 21010 21014 21016
= 20829 42
refl 20827
law 21019
subst 21018 59 64 2573 21020
subst 21009 21010 18774 21017 21021
subst 21008 20827 18774 21022 20834
intro 21023
gen 21024
mp 20997 21007 21025
gen 21026
mp 67 20994 21027
intro 21028
* 6 193
+ 20789 193
= 21030 21031
imp 61 21032
all 21033
+ 20795 0
= 18892 21035
ind 61
= 18896 1
= 1 5974
add0 20795
law 21040
refl 21035
law 21042
subst 21039 21035 20795 21041 21043
subst 2746 20795 21035 21044 20807
subst 21038 0 21035 21045 18900
mp 21036 21037 21046
* 168 6
= 21048 1
+ 7683 168
= 21050 1
+ 60 6
+ 69 5
+ 21053 168
= 21054 1
+ 60 5
s 21056
+ 21053 17
s 21058
= 21059 1
+ 20827 1
s 21061
+ 20829 5
s 21063
= 21064 1
+ 20827 193
+ 20829 6
= 21067 20019
refl 21066
law 21069
subst 21068 20827 20789 20837 21070
= 1 21067
addS 20827 1
law 21073
subst 21072 21066 21062 21074 21070
subst 21065 21066 21031 21071 21075
= 21059 193
+ 21053 1
+ 1454 5
= 21078 21079
+ 616 1
+ 1544 5
= 21081 21082
all 21083
spec 29 59 2573
spec 21084 1 21085
spec 21080 5 21086
refl 21057
law 21088
subst 21077 21056 21061 21087 21089
subst 21060 21062 21031 21076 21090
addS 60 5
law 21092
subst 21055 21057 21031 21091 21093
= 21050 20023
subst 21095 58 60 2573 19018
subst 21051 21052 21031 21094 21096
mulS 6 1
law 21098
subst 21049 19016 21031 21097 21099
intro 21100
gen 21101
mp 21034 21047 21102
gen 21103
mp 63 21029 21104
intro 21105
* 51 193
= 21107 193
imp 56 21108
all 21109
* 51 0
= 21111 0
ind 56
mul0 51
law 21114
mp 21112 21113 21115
* 51 6
= 21117 1
+ 55 51
+ 255 51
= 21120 1
+ 55 0
s 21122
+ 255 0
s 21124
= 21125 1
s 55
= 256 193
refl 21127
law 21129
subst 21128 55 1 2573 21130
= 21125 193
add0 55
law 21133
refl 21123
law 21135
subst 21132 21122 55 21134 21136
subst 21126 21127 193 21131 21137
addS 55 0
law 21139
subst 21121 21123 193 21138 21140
mulS 51 1
law 21142
subst 21118 21119 193 21141 21143
intro 21144
gen 21145
mp 21110 21116 21146
mp 57 21106 21147
intro 21148
= 14739 1
+ 20795 1
+ 5973 5
= 21152 1
= 21152 13
refl 21151
law 21155
subst 21154 20795 0 20804 21156
subst 21153 2 1 7481 21157
mulS 1 0
law 21159
subst 21150 21151 1 21158 21160
gen 21161
mp 54 21149 21162
intro 21163
* 0 193
= 21165 0
imp 49 21166
all 21167
* 0 0
= 21169 0
ind 49
mul0 0
law 21172
mp 21170 21171 21173
* 0 6
= 21175 1
+ 48 0
+ 7483 0
= 21178 1
add0 48
law 21180
subst 21179 48 0 2573 21181
mulS 0 1
law 21183
subst 21176 21177 0 21182 21184
intro 21185
gen 21186
mp 21168 21174 21187
mp 50 21164 21188
intro 21189
= 113 25
imp 21191 6038
= 128 8
imp 21193 7534
all 21194
spec 40 17 2573
spec 21195 5 21196
spec 21192 1 21197
= 135 1
spec 14 5 17248
subst 8237 13 8 21200 2573
subst 21199 42 8 21201 8242
mp 36 21198 21202
intro 21203
gen 21204
gen 21205
gen 21206
mp 47 21190 21207
intro 21208
+ 17 193
= 21210 20017
imp 21211 37
imp 38 21212
all 21213
= 7164 2810
imp 21215 104
ind 38
subst 20756 2810 1 17255 2573
subst 1527 7164 1 21218 20036
intro 21219
mp 21216 21217 21220
= 20070 9
inj 25 8
law 21223
+ 112 6
= 21225 1
subst 21226 20017 9 20983 2573
= 1 21225
addS 17 1
law 21229
refl 21210
law 21231
subst 21228 21210 20070 21230 21232
subst 20072 21210 9 21227 21233
mp 21222 21224 21234
mp 36 2573 21235
intro 21236
intro 21237
gen 21238
mp 21214 21221 21239
gen 21240
gen 21241
mp 41 21209 21242
intro 21243
+ 112 18
= 21245 1
+ 7097 5
= 21247 1
+ 8219 1
+ 8182 1
= 21250 15412
spec 14647 17 14648
spec 21251 1 21252
= 21247 13
refl 19
law 21255
subst 21254 18 8219 8278 21256
subst 21248 21249 31 21253 21257
= 1 21247
+ 7097 1
= 21260 15411
spec 9961 5 9962
spec 21261 1 21262
subst 21259 19 20 21263 21256
subst 21246 19 31 21258 21264
gen 21265
gen 21266
gen 21267
mp 35 21244 21268
intro 21269
+ 17 13
+ 135 17
= 1 21272
spec 9961 1 9962
spec 14646 5 21274
refl 26
law 21276
subst 21273 26 21271 21275 21277
= 21245 113
refl 20
law 21280
subst 21279 8 13 14938 21281
subst 21246 21271 26 21278 21282
subst 21248 20 26 21283 21263
gen 21284
gen 21285
gen 21286
mp 30 21270 21287
intro 21288
+ 18 193
+ 17 20017
= 21290 21291
imp 21 21292
all 21293
+ 8 0
+ 5 2810
= 21295 21296
ind 21
+ 18 0
= 21299 1
= 18 25
= 1 7164
refl 2810
law 21303
subst 21302 2810 1 17255 21304
refl 8
law 21306
subst 21301 1 2810 21305 21307
add0 8
law 21309
subst 21300 8 21296 21308 21310
mp 21297 21298 21311
+ 7097 6
= 21313 1
s 19
s 21247
= 21316 1
s 20
s 21245
= 21319 1
+ 17 9
+ 112 20936
= 21322 113
= 1 20031
subst 21324 20017 9 20983 20047
refl 21321
law 21326
subst 21323 9 20017 21325 21327
= 1 21322
addS 17 8
law 21330
subst 21329 21321 21318 21331 21327
subst 21320 21321 21291 21328 21332
= 21316 193
refl 21315
law 21335
subst 21334 19 20 2573 21336
subst 21317 21318 21291 21333 21337
addS 18 1
law 21339
subst 21314 21315 21291 21338 21340
intro 21341
gen 21342
mp 21294 21312 21343
gen 21344
gen 21345
mp 24 21289 21346
intro 21347
= 20017 17215
imp 14 21349
all 21350
= 2810 2
ind 14
+ 0 5
= 1 21354
refl 2
law 21356
subst 21355 2 1 7481 21357
subst 19793 1 2 21358 17255
mp 21352 21353 21359
= 20936 1
s 13
= 1 17218
spec 11 1 2573
spec 10 5 21364
subst 21363 17215 21362 21365 17267
= 20936 193
refl 9
law 21368
subst 21367 8 13 2573 21369
subst 21361 21362 17215 21366 21370
subst 20032 9 17215 21371 20983
intro 21372
gen 21373
mp 21351 21360 21374
gen 21375
mp 16 21348 21376
intro 21377
+ 6 193
s 20017
= 21379 21380
imp 10 21381
all 21382
+ 193 0
= 21384 17252
ind 10
+ 6 0
= 21387 1
subst 19971 1 2810 21305 19993
add0 193
law 21390
subst 21388 193 17252 21389 21391
mp 21385 21386 21392
+ 168 6
= 21394 1
s 7
s 17221
= 21397 1
s 9
s 20936
= 21400 193
refl 21399
law 21402
subst 21401 9 20017 21325 21403
= 21397 193
refl 21396
law 21406
subst 21405 7 9 2573 21407
subst 21398 21399 21380 21404 21408
addS 6 1
law 21410
subst 21395 21396 21380 21409 21411
intro 21412
gen 21413
mp 21383 21393 21414
gen 21415
mp 12 21378 21416
intro 21417
+ 0 193
= 21419 193
imp 3 21420
all 21421
= 5983 0
ind 3
mp 21423 21424 5985
+ 0 6
= 21426 1
s 2
s 21354
= 21429 193
refl 21428
law 21431
subst 21430 2 1 2573 21432
addS 0 1
law 21434
subst 21427 21428 193 21433 21435
intro 21436
gen 21437
mp 21422 21425 21438
mp 4 21418 21439"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (n3 + (Nat.succ 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((((Nat.succ (Nat.succ 0)) * n1) + n0) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (((Nat.succ (Nat.succ 0)) * n1) + n0))) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = (((Nat.succ (Nat.succ 0)) * n1) + n0))) ∧ (∃ n5 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + n0)) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * (Nat.succ (Nat.succ 0)))))))))))) → (n2 = (n3 + (Nat.succ 0))))))))))) :=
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
