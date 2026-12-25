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
v n2
+ 10 1
v n1
= 11 12
imp 13 6
all 14
imp 15 6
s 4
* 17 10
+ 18 0
+ 19 1
* 17 12
+ 21 0
= 20 22
imp 23 6
all 24
imp 25 6
imp 16 26
imp 9 27
all 28
all 29
all 30"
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
= 10 20
imp 201 95
all 202
imp 203 95
imp 184 204
all 205
all 206
imp 196 95
imp 208 188
all 209
all 210
= 113 8
= 20 0
+ 113 20
= 214 11
imp 213 215
imp 212 216
all 217
all 218
all 219
all 220
+ 57 0
= 177 222
all 223
* 1 20
+ 225 0
= 8 226
imp 105 227
all 228
all 229
all 230
* 113 20
= 232 65
imp 213 233
imp 212 234
all 235
all 236
all 237
all 238
v n5
* 240 128
= 241 20
* 240 113
= 243 8
* 128 0
+ 245 113
* 240 246
+ 76 8
= 247 248
imp 244 249
imp 242 250
all 251
all 252
all 253
all 254
all 255
all 256
v n6
+ 258 240
= 259 20
+ 128 113
= 261 8
* 258 0
+ 263 128
* 240 0
+ 265 113
+ 264 266
= 267 248
imp 262 268
imp 260 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
s 57
* 278 8
+ 279 113
s 280
+ 281 0
* 278 20
+ 283 113
= 282 284
imp 285 95
all 286
imp 287 95
imp 288 95
+ 283 128
s 290
+ 291 0
= 292 8
imp 293 95
all 294
imp 295 95
imp 296 95
= 11 290
imp 298 95
all 299
imp 300 95
imp 297 301
+ 279 20
* 278 0
+ 304 20
hyp
spec 210 305 306
spec 302 303 307
* 8 278
+ 309 284
s 310
+ 311 0
= 312 310
imp 313 95
all 314
imp 315 95
* 0 278
+ 317 303
spec 173 318 306
* 20 278
+ 320 281
+ 321 0
= 322 310
imp 323 95
all 324
imp 325 95
= 312 321
imp 327 95
all 328
imp 329 95
* 278 113
+ 331 128
+ 320 332
s 333
+ 334 0
* 113 278
+ 336 291
= 335 337
imp 338 95
all 339
imp 340 95
+ 337 0
= 342 8
imp 343 95
all 344
imp 345 95
= 335 8
imp 347 95
all 348
imp 349 95
imp 346 350
imp 341 351
* 278 128
+ 353 240
+ 336 354
s 355
+ 356 0
= 357 20
imp 358 95
all 359
imp 360 95
= 357 8
imp 362 95
all 363
imp 364 95
imp 109 365
imp 361 366
all 367
s 305
+ 309 369
s 318
spec 126 371 306
spec 368 370 372
spec 352 318 373
+ 371 1
= 375 370
spec 328 1 306
+ 311 1
= 378 0
* 57 20
+ 380 57
+ 279 381
+ 304 382
= 0 321
= 321 0
+ 225 1
+ 279 386
+ 54 387
* 1 8
+ 389 381
+ 304 390
+ 388 391
+ 387 390
= 393 382
+ 1 278
= 395 278
* 1 113
+ 397 1
+ 283 398
* 57 113
+ 400 57
+ 225 401
+ 399 402
+ 283 401
= 403 404
+ 54 399
+ 304 402
+ 406 407
+ 304 404
= 408 409
imp 405 410
imp 396 411
* 1 128
+ 413 1
+ 331 414
* 57 128
+ 416 57
+ 397 417
+ 415 418
= 419 8
+ 54 415
+ 304 418
+ 421 422
+ 304 8
= 423 424
imp 420 425
imp 396 426
all 427
= 395 20
* 1 240
+ 430 1
+ 353 431
* 57 240
+ 433 57
+ 413 434
+ 432 435
= 436 8
+ 54 432
+ 304 435
+ 438 439
= 440 248
imp 437 441
imp 429 442
all 443
all 444
* 278 240
* 1 258
+ 447 1
+ 446 448
+ 449 113
= 450 8
+ 54 449
+ 304 113
+ 452 453
= 454 248
imp 451 455
imp 429 456
all 457
all 458
all 459
+ 54 128
+ 461 453
= 462 248
imp 262 463
imp 429 464
all 465
all 466
all 467
all 468
+ 1 240
= 470 20
+ 461 266
= 472 248
imp 262 473
imp 471 474
all 475
all 476
all 477
all 478
all 479
spec 276 1 306
spec 480 278 481
spec 469 387 482
spec 460 390 483
spec 445 278 484
spec 428 382 485
spec 412 0 486
spec 6 278 306
mp 396 487 488
+ 386 381
= 490 381
+ 278 1
= 492 278
+ 398 401
= 494 401
+ 304 398
+ 54 401
+ 496 497
+ 304 401
= 498 499
imp 495 500
imp 493 501
+ 414 417
= 503 8
+ 304 414
+ 54 417
+ 505 506
= 507 424
imp 504 508
imp 493 509
all 510
= 492 20
+ 431 434
= 513 8
+ 304 431
+ 54 434
+ 515 516
= 517 248
imp 514 518
imp 512 519
all 520
all 521
+ 448 113
= 523 8
+ 304 448
+ 54 113
+ 525 526
= 527 248
imp 524 528
imp 512 529
all 530
all 531
all 532
+ 304 128
+ 534 526
= 535 248
imp 262 536
imp 512 537
all 538
all 539
all 540
all 541
+ 278 240
= 543 20
+ 534 266
= 545 248
imp 262 546
imp 544 547
all 548
all 549
all 550
all 551
all 552
spec 276 278 306
spec 553 1 554
spec 542 386 555
spec 533 381 556
spec 522 278 557
spec 511 381 558
spec 502 8 559
spec 3 278 306
mp 493 560 561
+ 1 57
= 563 57
+ 54 1
+ 61 57
+ 565 566
= 567 566
imp 564 568
imp 564 569
= 563 8
+ 61 8
= 567 572
imp 571 573
imp 564 574
all 575
= 563 20
= 567 248
imp 571 578
imp 577 579
all 580
all 581
+ 1 113
= 583 8
+ 61 113
+ 565 585
= 586 248
imp 584 587
imp 577 588
all 589
all 590
all 591
+ 461 585
= 593 248
imp 262 594
imp 577 595
all 596
all 597
all 598
all 599
spec 480 57 481
spec 600 1 601
spec 592 57 602
spec 582 57 603
spec 576 57 604
spec 570 20 605
spec 6 57 306
mp 564 606 607
mp 564 608 607
mp 491 562 609
mp 394 489 610
= 369 391
= 309 388
+ 389 399
= 320 614
= 281 0
+ 614 0
= 321 617
imp 616 618
imp 615 619
= 336 8
= 291 0
= 337 11
imp 622 623
imp 621 624
all 625
* 128 278
= 627 8
+ 627 20
= 629 11
imp 213 630
imp 628 631
all 632
all 633
spec 220 309 306
spec 634 369 635
spec 626 388 636
spec 620 391 637
= 320 0
= 283 0
* 57 8
+ 641 386
+ 54 642
* 278 643
* 278 642
= 645 387
* 278 1
= 647 1
+ 380 398
* 278 649
= 650 399
+ 54 649
* 278 652
= 653 406
imp 651 654
imp 648 655
+ 400 414
* 278 657
= 658 8
+ 54 657
* 278 660
+ 54 8
= 661 662
imp 659 663
imp 648 664
all 665
= 647 20
+ 416 431
* 278 668
= 669 8
+ 54 668
* 278 671
= 672 248
imp 670 673
imp 667 674
all 675
all 676
= 331 8
* 278 526
= 679 248
imp 678 680
imp 667 681
all 682
all 683
all 684
= 353 20
* 278 246
= 687 248
imp 678 688
imp 686 689
all 690
all 691
all 692
all 693
spec 256 278 306
spec 694 1 695
spec 685 642 696
spec 677 1 697
spec 666 387 698
spec 656 0 699
spec 52 278 306
mp 648 700 701
* 278 386
= 703 386
* 278 57
= 705 278
* 278 398
= 707 398
+ 61 398
* 278 709
= 710 496
imp 708 711
imp 706 712
* 278 414
= 714 8
+ 61 414
* 278 716
= 717 424
imp 715 718
imp 706 719
all 720
= 705 20
* 278 431
= 723 8
+ 61 431
* 278 725
= 726 248
imp 724 727
imp 722 728
all 729
all 730
* 278 585
= 732 248
imp 678 733
imp 722 734
all 735
all 736
all 737
spec 694 57 695
spec 738 386 739
spec 731 278 740
spec 721 386 741
spec 713 8 742
spec 59 278 306
mp 706 743 744
* 278 565
= 746 565
imp 648 747
imp 648 748
= 647 8
= 746 662
imp 750 751
imp 648 752
all 753
= 746 248
imp 750 755
imp 667 756
all 757
all 758
spec 685 1 696
spec 759 1 760
spec 754 1 761
spec 749 20 762
mp 648 763 701
mp 648 764 701
mp 704 745 765
mp 646 702 766
= 8 643
= 278 278
= 283 304
imp 213 770
imp 769 771
= 278 8
= 113 0
= 331 65
imp 774 775
imp 773 776
all 777
= 283 65
imp 213 779
imp 773 780
all 781
all 782
spec 238 278 306
spec 783 8 784
spec 778 278 785
spec 772 643 786
refl 278
law 788
mp 769 787 789
+ 389 649
= 0 791
= 791 0
+ 1 8
spec 6 8 306
+ 1 642
+ 1 649
= 797 5
= 649 0
+ 8 1
add0 8
law 801
+ 8 386
+ 20 398
= 804 28
= 398 0
+ 1 1
add0 1
law 808
= 398 2
spec 55 20 306
refl 386
law 812
subst 810 225 1 811 813
subst 806 807 1 809 814
refl 803
law 816
subst 805 386 1 815 817
+ 0 398
= 649 819
spec 62 8 306
refl 642
law 822
subst 820 641 8 821 823
subst 799 803 800 818 824
subst 799 800 8 802 825
refl 796
law 827
subst 798 642 8 826 828
+ 0 649
= 791 830
spec 55 0 306
refl 643
law 833
subst 831 54 1 832 834
subst 793 796 794 829 835
subst 793 794 8 795 836
subst 792 643 8 837 834
mp 768 790 838
subst 640 644 388 767 839
* 0 20
= 76 841
spec 72 8 306
spec 842 278 843
subst 639 279 388 840 844
mp 613 638 845
+ 57 305
+ 57 280
= 848 0
+ 225 57
+ 389 850
+ 54 851
+ 380 1
+ 389 853
+ 304 854
+ 852 855
+ 851 854
= 857 390
+ 397 57
+ 225 859
+ 400 1
+ 225 861
+ 860 862
= 863 402
+ 54 860
+ 304 862
+ 865 866
= 867 407
imp 864 868
imp 396 869
+ 413 57
+ 397 871
+ 416 1
+ 397 873
+ 872 874
= 875 8
+ 54 872
+ 304 874
+ 877 878
= 879 424
imp 876 880
imp 396 881
all 882
+ 430 57
+ 413 884
+ 433 1
+ 413 886
+ 885 887
= 888 8
+ 54 885
+ 304 887
+ 890 891
= 892 248
imp 889 893
imp 429 894
all 895
all 896
+ 447 57
+ 430 898
+ 899 113
= 900 8
+ 54 899
+ 902 453
= 903 248
imp 901 904
imp 429 905
all 906
all 907
all 908
spec 469 851 482
spec 909 854 910
spec 897 278 911
spec 883 390 912
spec 870 0 913
mp 396 914 488
+ 850 853
= 916 381
= 807 1
+ 859 861
= 919 401
+ 54 859
+ 54 861
+ 921 922
= 923 497
imp 920 924
imp 918 925
+ 871 873
= 927 8
+ 54 871
+ 54 873
+ 929 930
= 931 662
imp 928 932
imp 918 933
all 934
= 807 20
+ 884 886
= 937 8
+ 54 884
+ 54 886
+ 939 940
= 941 248
imp 938 942
imp 936 943
all 944
all 945
+ 898 113
= 947 8
+ 54 898
+ 949 526
= 950 248
imp 948 951
imp 936 952
all 953
all 954
all 955
+ 461 526
= 957 248
imp 262 958
imp 936 959
all 960
all 961
all 962
all 963
spec 480 1 481
spec 964 850 965
spec 956 853 966
spec 946 1 967
spec 935 381 968
spec 926 8 969
spec 3 1 306
mp 918 970 971
+ 57 1
= 973 57
+ 54 57
+ 61 1
+ 975 976
= 977 566
imp 974 978
imp 564 979
= 973 8
= 977 572
imp 981 982
imp 564 983
all 984
= 977 248
imp 981 986
imp 577 987
all 988
all 989
+ 57 113
= 991 8
+ 975 585
= 993 248
imp 992 994
imp 577 995
all 996
all 997
all 998
spec 600 57 601
spec 999 1 1000
spec 990 57 1001
spec 985 57 1002
spec 980 20 1003
mp 564 1004 607
spec 3 57 306
mp 974 1005 1006
mp 917 972 1007
mp 858 915 1008
= 305 855
= 57 852
+ 389 860
= 57 1012
= 280 0
+ 1012 0
= 848 1015
imp 1014 1016
imp 1013 1017
= 57 8
= 290 0
+ 57 290
= 1021 11
imp 1020 1022
imp 1019 1023
all 1024
+ 57 20
= 1026 11
imp 213 1027
imp 1019 1028
all 1029
all 1030
spec 220 57 306
spec 1031 305 1032
spec 1025 852 1033
spec 1018 855 1034
= 57 851
= 57 0
+ 389 0
= 57 1038
imp 1037 1039
spec 230 0 306
spec 229 57 1041
spec 1040 851 1042
= 57 850
= 57 226
imp 1037 1045
+ 397 0
= 8 1047
imp 105 1048
all 1049
spec 230 8 306
spec 1050 57 1051
spec 1046 850 1052
= 57 57
= 57 1047
imp 1037 1055
+ 413 0
= 8 1057
imp 105 1058
all 1059
spec 230 20 306
spec 1060 57 1061
spec 1056 57 1062
refl 57
law 1064
mp 1054 1063 1065
mp 1044 1053 1066
mp 1036 1043 1067
mp 1011 1035 1068
+ 389 386
+ 304 1070
+ 54 854
+ 1071 1072
+ 1070 854
= 1074 854
+ 225 398
+ 1076 862
= 1077 862
+ 304 1076
+ 54 862
+ 1079 1080
= 1081 866
imp 1078 1082
imp 493 1083
+ 397 414
+ 1085 874
= 1086 8
+ 304 1085
+ 54 874
+ 1088 1089
= 1090 424
imp 1087 1091
imp 493 1092
all 1093
+ 413 431
+ 1095 887
= 1096 8
+ 304 1095
+ 54 887
+ 1098 1099
= 1100 248
imp 1097 1101
imp 512 1102
all 1103
all 1104
+ 430 448
+ 1106 113
= 1107 8
+ 304 1106
+ 1109 526
= 1110 248
imp 1108 1111
imp 512 1112
all 1113
all 1114
all 1115
spec 542 1070 555
spec 1116 854 1117
spec 1105 278 1118
spec 1094 854 1119
spec 1084 0 1120
mp 493 1121 561
+ 386 853
= 1123 853
+ 398 861
= 1125 861
+ 54 398
+ 1127 922
= 1128 922
imp 1126 1129
imp 918 1130
+ 414 873
= 1132 8
+ 54 414
+ 1134 930
= 1135 662
imp 1133 1136
imp 918 1137
all 1138
+ 431 886
= 1140 8
+ 54 431
+ 1142 940
= 1143 248
imp 1141 1144
imp 936 1145
all 1146
all 1147
+ 54 448
+ 1149 526
= 1150 248
imp 524 1151
imp 936 1152
all 1153
all 1154
all 1155
spec 964 386 965
spec 1156 853 1157
spec 1148 1 1158
spec 1139 853 1159
spec 1131 8 1160
mp 918 1161 971
+ 565 976
= 1163 976
imp 918 1164
imp 564 1165
= 807 8
= 1163 572
imp 1167 1168
imp 564 1169
all 1170
= 1163 248
imp 1167 1172
imp 577 1173
all 1174
all 1175
spec 592 1 602
spec 1176 57 1177
spec 1171 1 1178
spec 1166 20 1179
mp 564 1180 607
mp 918 1181 971
mp 1124 1162 1182
mp 1075 1122 1183
= 20 1072
= 304 1071
+ 279 1076
= 279 1187
+ 1187 0
= 280 1189
imp 774 1190
imp 1188 1191
= 283 8
= 128 0
= 290 11
imp 1194 1195
imp 1193 1196
all 1197
+ 331 20
= 1199 11
imp 213 1200
imp 678 1201
all 1202
all 1203
spec 220 304 306
spec 1204 20 1205
spec 1198 1071 1206
spec 1192 1072 1207
= 279 0
+ 61 1070
* 278 1210
* 278 1070
= 1212 1070
* 278 1076
= 1214 1076
+ 61 1076
* 278 1216
= 1217 1079
imp 1215 1218
imp 706 1219
* 278 1085
= 1221 8
+ 61 1085
* 278 1223
= 1224 424
imp 1222 1225
imp 706 1226
all 1227
* 278 1095
= 1229 8
+ 61 1095
* 278 1231
= 1232 248
imp 1230 1233
imp 722 1234
all 1235
all 1236
spec 738 1070 739
spec 1237 278 1238
spec 1228 1070 1239
spec 1220 0 1240
mp 706 1241 744
* 278 1127
= 1243 1127
imp 708 1244
imp 648 1245
* 278 1134
= 1247 662
imp 715 1248
imp 648 1249
all 1250
* 278 1142
= 1252 248
imp 724 1253
imp 667 1254
all 1255
all 1256
spec 685 386 696
spec 1257 1 1258
spec 1251 386 1259
spec 1246 8 1260
mp 648 1261 701
mp 704 1262 765
mp 1213 1242 1263
= 0 1210
= 279 304
imp 105 1266
imp 769 1267
spec 783 0 784
spec 782 278 1269
spec 1268 1210 1270
mp 769 1271 789
+ 641 1076
= 0 1273
= 1273 0
add0 0
law 1276
+ 0 1070
+ 8 1076
= 1279 11
= 1076 0
+ 1 386
+ 1 398
= 1283 5
refl 1282
law 1285
subst 1284 386 1 815 1286
= 1076 819
spec 55 8 306
refl 1070
law 1290
subst 1288 389 1 1289 1291
subst 1281 1282 807 1287 1292
subst 1281 807 1 809 1293
refl 1278
law 1295
subst 1280 1070 1 1294 1296
+ 0 1076
= 1273 1298
spec 62 0 306
refl 1210
law 1301
subst 1299 61 0 1300 1302
subst 1275 1278 2 1297 1303
subst 1275 2 0 1277 1304
subst 1274 1210 0 1305 1302
mp 1265 1272 1306
subst 1209 1211 1071 1264 1307
mp 1186 1208 1308
+ 389 862
= 0 1310
= 1310 0
+ 1 20
spec 6 20 306
+ 1 854
+ 1 862
= 1316 5
= 862 0
+ 1 853
+ 1 861
= 1320 5
= 861 0
+ 20 1
add0 20
law 1324
= 861 2
spec 62 20 306
refl 853
law 1328
subst 1326 380 20 1327 1329
subst 1322 1323 20 1325 1330
refl 1319
law 1332
subst 1321 853 20 1331 1333
+ 0 861
= 862 1335
refl 854
law 1337
subst 1336 389 1 1289 1338
subst 1318 1319 1313 1334 1339
subst 1318 1313 20 1314 1340
refl 1315
law 1342
subst 1317 854 20 1341 1343
+ 0 862
= 1310 1345
refl 1072
law 1347
subst 1346 54 1 832 1348
subst 1312 1315 1313 1344 1349
subst 1312 1313 20 1314 1350
subst 1311 1072 20 1351 1348
mp 1185 1309 1352
subst 1014 1073 855 1184 1353
mp 1010 1069 1354
subst 849 856 391 1009 1355
spec 223 305 306
subst 616 847 391 1356 1357
mp 612 846 1358
subst 385 392 383 611 1359
refl 370
law 1361
subst 384 370 383 1360 1362
+ 54 1070
+ 383 1364
+ 382 1070
= 1366 382
+ 404 1076
= 1368 404
+ 54 1076
+ 409 1370
= 1371 409
imp 1369 1372
imp 493 1373
+ 331 417
+ 1375 1085
= 1376 8
+ 304 1375
+ 54 1085
+ 1378 1379
= 1380 424
imp 1377 1381
imp 493 1382
all 1383
+ 353 434
+ 1385 1095
= 1386 8
+ 304 1385
+ 54 1095
+ 1388 1389
= 1390 248
imp 1387 1391
imp 512 1392
all 1393
all 1394
* 57 258
+ 1396 57
+ 446 1397
+ 1398 113
= 1399 8
+ 304 1398
+ 1401 526
= 1402 248
imp 1400 1403
imp 512 1404
all 1405
all 1406
all 1407
spec 542 382 555
spec 1408 1070 1409
spec 1395 278 1410
spec 1384 382 1411
spec 1374 0 1412
mp 493 1413 561
+ 381 386
= 1415 381
+ 401 398
= 1417 401
+ 499 1127
= 1419 499
imp 1418 1420
imp 493 1421
+ 417 414
= 1423 8
+ 304 417
+ 1425 1134
= 1426 424
imp 1424 1427
imp 493 1428
all 1429
+ 434 431
= 1431 8
+ 304 434
+ 1433 1142
= 1434 248
imp 1432 1435
imp 512 1436
all 1437
all 1438
+ 1397 113
= 1440 8
+ 304 1397
+ 1442 526
= 1443 248
imp 1441 1444
imp 512 1445
all 1446
all 1447
all 1448
spec 542 381 555
spec 1449 386 1450
spec 1439 278 1451
spec 1430 381 1452
spec 1422 8 1453
mp 493 1454 561
+ 566 565
= 1456 566
imp 974 1457
imp 974 1458
= 1456 572
imp 981 1460
imp 974 1461
all 1462
= 973 20
= 1456 248
imp 981 1465
imp 1464 1466
all 1467
all 1468
+ 566 526
= 1470 248
imp 992 1471
imp 1464 1472
all 1473
all 1474
all 1475
+ 61 128
+ 1477 526
= 1478 248
imp 262 1479
imp 1464 1480
all 1481
all 1482
all 1483
all 1484
+ 57 240
= 1486 20
+ 1477 266
= 1488 248
imp 262 1489
imp 1487 1490
all 1491
all 1492
all 1493
all 1494
all 1495
spec 276 57 306
spec 1496 1 1497
spec 1485 57 1498
spec 1476 1 1499
spec 1469 57 1500
spec 1463 57 1501
spec 1459 20 1502
mp 974 1503 1006
mp 974 1504 1006
mp 1416 1455 1505
mp 1367 1414 1506
= 1 1364
= 371 383
+ 279 404
= 311 1510
= 1 0
+ 1510 0
= 378 1513
imp 1512 1514
imp 1511 1515
= 334 8
+ 334 1
= 1518 11
imp 1512 1519
imp 1517 1520
all 1521
= 356 8
+ 356 20
= 1524 11
imp 213 1525
imp 1523 1526
all 1527
all 1528
spec 220 371 306
spec 1529 1 1530
spec 1522 383 1531
spec 1516 1364 1532
= 311 0
+ 57 318
+ 57 310
= 1536 0
+ 279 853
+ 304 1538
+ 852 1539
+ 851 1538
= 1541 382
+ 283 861
+ 860 1543
= 1544 404
+ 304 1543
+ 865 1546
= 1547 409
imp 1545 1548
imp 396 1549
+ 331 873
+ 872 1551
= 1552 8
+ 304 1551
+ 877 1554
= 1555 424
imp 1553 1556
imp 396 1557
all 1558
+ 353 886
+ 885 1560
= 1561 8
+ 304 1560
+ 890 1563
= 1564 248
imp 1562 1565
imp 429 1566
all 1567
all 1568
spec 909 1538 910
spec 1569 278 1570
spec 1559 382 1571
spec 1550 0 1572
mp 396 1573 488
+ 304 861
+ 921 1575
= 1576 499
imp 920 1577
imp 396 1578
+ 304 873
+ 929 1580
= 1581 424
imp 928 1582
imp 396 1583
all 1584
+ 304 886
+ 939 1586
= 1587 248
imp 938 1588
imp 429 1589
all 1590
all 1591
+ 949 453
= 1593 248
imp 948 1594
imp 429 1595
all 1596
all 1597
all 1598
spec 469 850 482
spec 1599 853 1600
spec 1592 278 1601
spec 1585 381 1602
spec 1579 8 1603
mp 396 1604 488
mp 917 1605 1007
mp 1542 1574 1606
= 318 1539
= 310 0
= 1536 1015
imp 1609 1610
imp 1013 1611
= 333 0
+ 57 333
= 1614 11
imp 1613 1615
imp 1019 1616
all 1617
spec 1031 318 1032
spec 1618 852 1619
spec 1612 1539 1620
mp 1011 1621 1068
+ 54 1538
+ 1071 1623
+ 1070 1538
= 1625 1538
+ 1076 1543
= 1627 1543
+ 54 1543
+ 1079 1629
= 1630 1546
imp 1628 1631
imp 493 1632
+ 1085 1551
= 1634 8
+ 54 1551
+ 1088 1636
= 1637 424
imp 1635 1638
imp 493 1639
all 1640
+ 1095 1560
= 1642 8
+ 54 1560
+ 1098 1644
= 1645 248
imp 1643 1646
imp 512 1647
all 1648
all 1649
spec 1116 1538 1117
spec 1650 278 1651
spec 1641 1538 1652
spec 1633 0 1653
mp 493 1654 561
+ 1127 1575
= 1656 1575
imp 1126 1657
imp 396 1658
+ 1134 1580
= 1660 424
imp 1133 1661
imp 396 1662
all 1663
+ 1142 1586
= 1665 248
imp 1141 1666
imp 429 1667
all 1668
all 1669
+ 1149 453
= 1671 248
imp 524 1672
imp 429 1673
all 1674
all 1675
all 1676
spec 469 386 482
spec 1677 853 1678
spec 1670 278 1679
spec 1664 853 1680
spec 1659 8 1681
mp 396 1682 488
mp 1124 1683 1182
mp 1626 1655 1684
= 303 1623
= 317 1071
= 309 1187
= 284 0
= 310 1189
imp 1689 1690
imp 1688 1691
= 320 8
= 332 0
= 333 11
imp 1694 1695
imp 1693 1696
all 1697
+ 336 20
= 1699 11
imp 213 1700
imp 621 1701
all 1702
all 1703
spec 220 317 306
spec 1704 303 1705
spec 1698 1071 1706
spec 1692 1623 1707
= 309 0
spec 72 0 306
spec 71 278 1710
subst 1709 304 1071 1308 1711
mp 1687 1708 1712
+ 388 1072
+ 387 854
= 1715 1538
+ 399 862
= 1717 1543
+ 406 1080
= 1719 1629
imp 1718 1720
imp 918 1721
+ 415 874
= 1723 8
+ 421 1089
= 1725 662
imp 1724 1726
imp 918 1727
all 1728
+ 432 887
= 1730 8
+ 438 1099
= 1732 248
imp 1731 1733
imp 936 1734
all 1735
all 1736
+ 452 526
= 1738 248
imp 451 1739
imp 936 1740
all 1741
all 1742
all 1743
spec 964 387 965
spec 1744 854 1745
spec 1737 1 1746
spec 1729 1538 1747
spec 1722 0 1748
mp 918 1749 971
+ 496 922
= 1751 1575
imp 1126 1752
imp 493 1753
+ 505 930
= 1755 424
imp 1133 1756
imp 493 1757
all 1758
+ 515 940
= 1760 248
imp 1141 1761
imp 512 1762
all 1763
all 1764
spec 533 853 556
spec 1765 278 1766
spec 1759 853 1767
spec 1754 8 1768
mp 493 1769 561
mp 1124 1770 1182
mp 1716 1750 1771
= 279 388
= 283 614
= 284 617
imp 774 1775
imp 1774 1776
= 332 11
imp 1194 1778
imp 678 1779
all 1780
= 353 8
+ 353 20
= 1783 11
imp 213 1784
imp 1782 1785
all 1786
all 1787
spec 220 279 306
spec 1788 20 1789
spec 1781 388 1790
spec 1777 1072 1791
mp 1773 1792 840
mp 1185 1793 1352
subst 1689 1714 1623 1772 1794
mp 1686 1713 1795
subst 1609 1624 1539 1685 1796
mp 1608 1622 1797
subst 1537 1540 383 1607 1798
spec 223 318 306
subst 1534 1535 383 1799 1800
mp 1509 1533 1801
= 1 1070
= 1 1038
imp 1512 1804
spec 229 1 1041
spec 1805 1070 1806
= 1 386
= 1 226
imp 1512 1809
spec 1050 1 1051
spec 1810 386 1811
= 1 1
= 1 1047
imp 1512 1814
spec 1060 1 1061
spec 1815 1 1816
refl 1
law 1818
mp 1813 1817 1819
mp 1808 1812 1820
mp 1803 1807 1821
mp 1508 1802 1822
subst 379 1365 383 1507 1823
subst 379 383 370 1363 1824
mp 376 377 1825
intro 1826
mp 330 374 1827
+ 320 0
= 1829 309
imp 1830 95
all 1831
imp 1832 95
+ 336 0
= 1834 320
imp 1835 95
all 1836
imp 1837 95
+ 320 8
= 342 1839
imp 1840 95
all 1841
imp 1842 95
imp 296 1843
imp 1838 1844
+ 627 0
= 1846 336
imp 1847 95
all 1848
imp 1849 95
+ 629 0
+ 336 8
= 1851 1852
imp 1853 95
all 1854
imp 1855 95
imp 109 1856
imp 1850 1857
all 1858
* 240 278
+ 1860 0
= 1861 113
imp 1862 95
all 1863
imp 1864 95
+ 1860 20
+ 1866 0
= 1867 136
imp 1868 95
all 1869
imp 1870 95
imp 109 1871
imp 1865 1872
all 1873
all 1874
spec 145 309 306
spec 1875 317 1876
spec 1859 369 1877
spec 1845 303 1878
+ 278 0
= 1880 278
imp 1881 95
all 1882
imp 1883 95
= 1880 8
imp 1885 95
all 1886
imp 1887 95
= 1834 75
imp 1889 95
all 1890
imp 1891 95
imp 1888 1892
imp 118 1893
+ 240 0
= 1895 113
imp 1896 95
all 1897
imp 1898 95
* 240 20
+ 1900 0
= 1901 149
imp 1902 95
all 1903
imp 1904 95
imp 109 1905
imp 1899 1906
all 1907
all 1908
spec 158 8 306
spec 1909 0 1910
spec 156 278 1911
spec 1894 278 1912
mp 109 1913 306
spec 98 278 306
mp 1884 1914 1915
mp 1833 1879 1916
mp 288 1917 306
mp 326 1828 1918
mp 316 319 1919
intro 1920
mp 289 308 1921
intro 1922
intro 1923
gen 1924
gen 1925
gen 1926
intro 1927
v n7
* 1929 8
+ 1930 240
* 258 8
+ 1932 128
+ 1931 1933
= 1934 0
* 259 0
+ 1936 261
+ 1929 258
* 1938 8
+ 240 128
+ 1939 1940
= 1941 0
+ 76 261
+ 149 1940
+ 149 0
= 1944 1945
refl 1943
law 1947
subst 1946 261 8 306 1948
+ 70 1940
= 1941 1950
refl 1937
law 1952
subst 1951 259 20 306 1953
subst 1942 1943 248 1949 1954
* 0 240
* 0 258
+ 113 128
+ 1957 1958
+ 1956 1959
= 0 1941
+ 1956 1957
+ 1962 1958
* 8 258
* 8 1929
+ 1964 1965
+ 1966 0
+ 1965 0
+ 1964 1968
= 1967 1969
* 20 1929
+ 1971 8
+ 1972 0
+ 1971 11
= 1973 1974
all 1975
spec 26 1956 306
spec 1976 1957 1977
spec 1970 1958 1978
+ 1962 261
+ 1966 1940
= 1981 1967
+ 0 240
= 1895 1983
spec 18 128 306
spec 1984 113 1985
refl 1980
law 1987
subst 1982 261 1958 1986 1988
+ 0 1940
= 1941 1990
= 1939 0
+ 240 258
* 1993 0
+ 258 1929
* 1995 8
= 1996 0
+ 265 263
+ 1932 1930
= 1999 0
+ 1956 263
+ 1964 1930
+ 1964 0
= 2002 2003
* 1929 0
* 0 1929
= 2005 2006
spec 72 258 306
spec 2007 0 2008
refl 2001
law 2010
subst 2004 263 1957 2009 2011
+ 0 1930
= 1999 2013
= 263 1957
spec 72 240 306
spec 2015 0 2016
refl 1998
law 2018
subst 2014 265 1956 2017 2019
subst 2000 2001 1962 2012 2020
* 1995 0
+ 263 2005
= 2022 2023
+ 1929 8
* 2025 0
+ 2005 65
= 2026 2027
all 2028
spec 86 240 306
spec 2029 258 2030
spec 2024 0 2031
subst 1997 1998 1962 2021 2032
= 1939 70
+ 1929 0
+ 0 1929
= 2035 2036
spec 18 258 306
spec 2037 240 2038
refl 1936
law 2040
subst 2034 259 1993 2039 2041
subst 1992 1994 1962 2033 2042
subst 1991 1936 1962 2043 1953
subst 1942 1980 1963 1989 2044
subst 1942 1963 1960 1979 2045
subst 1961 1937 1960 2046 1953
+ 1957 128
+ 1956 113
+ 2048 2049
+ 1965 240
+ 1964 128
+ 2051 2052
= 2053 0
+ 1956 1958
+ 1957 2055
+ 1965 2003
= 2057 1969
v n8
* 20 2059
+ 2060 11
+ 2060 0
+ 8 2062
= 2061 2063
all 2064
spec 37 1957 306
spec 2065 1956 2066
spec 2058 1958 2067
+ 128 2049
+ 1957 2069
+ 240 2052
+ 1965 2071
= 2072 1968
= 2071 0
+ 1956 261
+ 1964 1940
= 2076 2003
refl 2075
law 2078
subst 2077 261 1958 1986 2079
+ 240 2003
+ 1964 1895
= 2081 2082
+ 258 11
+ 258 0
+ 8 2085
= 2084 2086
all 2087
spec 37 128 306
spec 2088 1956 2089
spec 2083 113 2090
subst 2074 2075 2055 2080 2091
refl 2070
law 2093
subst 2073 2069 2055 2092 2094
+ 2051 0
+ 1965 1895
= 2096 2097
+ 2060 8
+ 2099 0
= 2100 2061
all 2101
spec 26 1957 306
spec 2102 128 2103
spec 2098 2049 2104
subst 2054 2070 2056 2095 2105
subst 2054 2056 1960 2068 2106
+ 2048 266
+ 2051 1933
= 2109 2096
+ 0 128
= 1933 2111
refl 266
law 2113
subst 2112 265 1956 2017 2114
refl 2108
law 2116
subst 2110 266 2049 2115 2117
+ 0 1933
= 1934 2119
= 1931 1983
refl 264
law 2122
subst 2121 263 1957 2009 2123
refl 267
law 2125
subst 2120 264 2048 2124 2126
subst 1935 2108 2050 2118 2127
subst 1935 2050 1960 2107 2128
subst 1935 1960 1937 2047 2129
subst 1935 1937 248 1955 2130
intro 2131
intro 2132
gen 2133
gen 2134
gen 2135
gen 2136
gen 2137
gen 2138
gen 2139
mp 277 1928 2140
intro 2141
* 240 8
+ 2143 128
* 258 2144
= 2145 0
* 241 0
+ 2147 243
* 258 240
* 2149 8
* 258 128
+ 2150 2151
= 2152 0
+ 76 243
+ 149 2151
= 2155 1945
refl 2154
law 2157
subst 2156 243 8 306 2158
+ 70 2151
= 2152 2160
refl 2148
law 2162
subst 2161 241 20 306 2163
subst 2153 2154 248 2159 2164
* 128 240
* 0 2166
* 113 240
+ 2167 2168
= 0 2152
+ 2167 243
* 240 258
* 8 2172
+ 2173 2151
+ 2173 0
= 2174 2175
spec 2015 113 2016
refl 2171
law 2178
subst 2176 243 2168 2177 2179
+ 0 2151
= 2152 2181
= 2150 0
* 2166 0
* 2172 8
= 2185 0
* 128 1956
* 240 1964
= 2188 0
* 0 128
* 2190 240
* 8 240
* 2192 0
* 8 265
= 2193 2194
spec 92 0 306
spec 91 128 2196
spec 2195 240 2197
* 245 240
* 2143 258
= 2200 1957
= 265 1956
spec 72 128 306
spec 2202 0 2203
refl 2199
law 2205
subst 2201 245 2190 2204 2206
= 0 2200
* 2143 0
* 240 65
= 2209 2210
* 1932 0
* 258 65
= 2212 2213
all 2214
spec 92 128 306
spec 2215 0 2216
spec 2211 240 2217
subst 2208 2199 2187 2218 2206
subst 2189 2199 2191 2207 2219
subst 2189 2191 2167 2198 2220
* 128 265
* 240 1932
= 2223 265
refl 2222
law 2225
subst 2224 265 1956 2017 2226
* 2172 0
* 240 263
= 2228 2229
spec 2215 240 2216
spec 2230 0 2231
subst 2186 2222 2187 2227 2232
subst 2186 2187 2167 2221 2233
= 2150 70
spec 2015 128 2016
refl 2147
law 2237
subst 2235 241 2166 2236 2238
subst 2183 2184 2167 2234 2239
subst 2182 2147 2167 2240 2163
subst 2153 2171 2169 2180 2241
subst 2170 2148 2169 2242 2163
+ 2190 113
* 240 2244
+ 2192 128
* 258 2246
= 2247 0
* 240 2190
+ 2249 243
* 258 2192
+ 2251 2151
= 2252 0
= 2252 2181
= 2251 0
* 0 241
* 8 2149
= 2257 65
refl 2256
law 2259
subst 2258 241 2166 2236 2260
* 1956 128
* 1964 0
* 8 263
= 2263 2264
spec 91 240 2196
spec 2265 128 2266
* 265 128
* 1932 240
= 2269 1956
refl 2268
law 2271
subst 2270 265 1956 2017 2272
= 0 2269
* 1930 0
* 1929 65
= 2275 2276
all 2277
spec 92 240 306
spec 2278 0 2279
spec 2214 128 2280
subst 2274 2268 2249 2281 2272
subst 2255 2268 2262 2273 2282
subst 2255 2262 2256 2267 2283
subst 2255 2256 2167 2261 2284
refl 2250
law 2286
subst 2254 2249 2167 2285 2287
subst 2253 2171 2169 2180 2288
+ 2192 0
* 258 2290
+ 2251 263
= 2291 2292
* 1929 11
+ 1930 2005
= 2294 2295
all 2296
spec 80 240 306
spec 2297 2190 2298
spec 2293 113 2299
subst 2248 2250 2169 2289 2300
= 2145 263
= 2144 2111
refl 246
law 2304
subst 2303 245 2190 2204 2305
refl 247
law 2307
subst 2302 246 2244 2306 2308
subst 2146 2245 2169 2301 2309
subst 2146 2169 2148 2243 2310
subst 2146 2148 248 2165 2311
intro 2312
intro 2313
gen 2314
gen 2315
gen 2316
gen 2317
gen 2318
gen 2319
mp 257 2142 2320
intro 2321
* 128 113
= 2323 0
* 8 20
* 20 113
= 2326 76
refl 2325
law 2328
subst 2327 20 0 306 2329
* 0 113
= 2323 2331
refl 232
law 2333
subst 2332 113 8 306 2334
subst 2324 2325 65 2330 2335
intro 2336
intro 2337
gen 2338
gen 2339
gen 2340
gen 2341
mp 239 2322 2342
intro 2343
+ 397 8
= 0 2345
= 2345 0
spec 6 0 306
= 2345 16
refl 226
law 2350
subst 2349 225 1 811 2351
subst 2347 5 0 2348 2352
subst 2346 226 0 2353 2351
subst 213 0 226 2354 306
intro 2355
gen 2356
gen 2357
gen 2358
mp 231 2344 2359
intro 2360
= 9 0
+ 0 57
spec 18 0 306
spec 17 57 2364
+ 8 57
= 0 2366
= 2366 0
s 2
s 800
= 2370 177
refl 2369
law 2372
subst 2371 2 0 1277 2373
addS 0 1
law 2375
subst 2368 2369 177 2374 2376
refl 2363
law 2378
subst 2367 2363 177 2377 2379
subst 2362 2363 222 2365 2380
gen 2381
mp 224 2361 2382
intro 2383
= 261 0
+ 8 20
+ 20 113
= 2387 28
refl 2386
law 2389
subst 2388 20 0 306 2390
+ 0 113
= 261 2392
refl 214
law 2394
subst 2393 113 8 306 2395
subst 2385 2386 11 2391 2396
intro 2397
intro 2398
gen 2399
gen 2400
gen 2401
gen 2402
mp 221 2384 2403
intro 2404
imp 188 95
spec 206 0 306
spec 205 8 2407
mp 2406 2408 306
mp 196 306 2409
intro 2410
dne 2411
intro 2412
gen 2413
gen 2414
mp 211 2405 2415
intro 2416
= 0 8
imp 2418 95
spec 199 0 306
spec 198 8 2420
imp 122 95
= 11 113
imp 2423 95
all 2424
imp 2425 95
imp 2422 2426
spec 190 8 306
spec 2427 0 2428
mp 184 2429 306
mp 188 2421 2430
imp 213 122
spec 111 8 306
spec 2432 0 2433
refl 0
law 2435
subst 2418 0 8 306 2436
mp 105 2434 2437
mp 109 306 2438
intro 2439
mp 2419 2431 2440
intro 2441
gen 2442
gen 2443
mp 207 2417 2444
intro 2445
s 113
+ 2447 0
= 2448 20
imp 2449 95
all 2450
imp 2451 95
spec 182 0 306
mp 176 2453 306
s 128
+ 2455 0
= 2456 113
imp 2457 95
all 2458
imp 2459 95
spec 2458 0 306
+ 2455 8
= 2462 0
= 0 113
= 0 134
refl 136
law 2466
subst 2465 136 20 306 2467
refl 20
law 2469
subst 2464 20 136 2468 2470
= 2462 129
= 0 20
refl 8
law 2474
subst 2473 8 177 306 2475
+ 57 2392
+ 113 177
+ 128 9
= 0 2479
= 2479 0
+ 113 222
+ 57 8
+ 128 2483
= 2484 0
+ 57 114
+ 128 8
+ 57 2487
= 2488 222
= 129 2111
spec 18 113 306
spec 2490 0 2491
refl 2486
law 2493
subst 2489 114 2392 2492 2494
+ 128 222
+ 57 129
= 2496 2497
+ 240 11
+ 8 1895
= 2499 2500
all 2501
spec 37 113 306
spec 2502 57 2503
spec 2498 0 2504
subst 2485 2486 2477 2495 2505
= 2479 129
refl 2478
law 2508
subst 2507 177 222 2381 2509
subst 2481 2482 2477 2506 2510
subst 2480 2478 2477 2511 2509
+ 991 0
+ 57 128
+ 2514 8
= 2515 0
+ 2514 0
= 2517 2497
+ 2483 0
+ 57 11
= 2519 2520
all 2521
spec 26 57 306
spec 2522 113 2523
spec 2518 0 2524
subst 2516 2486 2477 2495 2525
= 2462 16
= 2455 0
+ 113 57
spec 2490 57 2491
+ 128 57
= 0 2531
= 2531 0
+ 113 1
s 2534
+ 128 1
s 2536
= 2537 177
add0 113
law 2539
refl 2535
law 2541
subst 2538 2534 113 2540 2542
addS 113 1
law 2544
subst 2533 2535 2447 2543 2545
refl 2529
law 2547
subst 2532 2529 2447 2546 2548
subst 2528 2529 991 2530 2549
refl 2448
law 2551
subst 2527 2447 991 2550 2552
subst 2463 2513 2477 2526 2553
subst 2463 2477 2478 2512 2554
subst 2472 177 8 2476 2555
subst 2463 136 20 2471 2556
mp 2449 2461 2557
intro 2558
mp 2460 306 2559
intro 2560
gen 2561
mp 180 2454 2562
intro 2563
dne 2564
mp 2452 306 2565
intro 2566
= 113 114
subst 2418 0 1 306 2436
= 0 2534
refl 1323
law 2571
subst 2570 1323 20 1325 2572
subst 2568 1 0 2569 2573
subst 774 28 8 306 2574
mp 40 306 2575
intro 2576
dne 2577
mp 2452 306 2578
intro 2579
mp 176 2567 2580
intro 2581
dne 2582
mp 2452 306 2583
intro 2584
gen 2585
mp 108 306 2586
intro 2587
dne 2588
intro 2589
intro 2590
gen 2591
gen 2592
mp 200 2446 2593
intro 2594
= 11 160
imp 2596 95
all 2597
imp 2598 95
imp 208 2599
all 2600
imp 190 2601
all 2602
imp 103 95
= 11 1
imp 2605 95
all 2606
imp 2607 95
imp 2604 2608
all 2609
ind 190
spec 103 0 306
mp 103 306 2612
intro 2613
dne 2614
intro 2615
gen 2616
mp 2610 2611 2617
= 28 2447
imp 2619 95
all 2620
imp 2621 95
= 11 2455
imp 2623 95
all 2624
imp 2625 95
spec 167 0 306
spec 166 20 2627
= 129 8
imp 2629 95
all 2630
imp 2631 95
imp 2632 95
= 11 128
imp 2634 95
all 2635
imp 2636 95
imp 2633 2637
spec 2638 0 306
= 2456 8
imp 2640 95
all 2641
imp 2642 95
= 2456 9
imp 2644 95
all 2645
imp 2646 95
imp 2632 2647
spec 167 20 306
spec 2648 0 2649
mp 122 2650 306
subst 2643 177 8 2476 2651
mp 2452 306 2652
intro 2653
mp 2422 2639 2654
mp 2426 2628 2655
subst 2626 177 8 2476 2656
mp 2622 306 2657
intro 2658
gen 2659
mp 180 2454 2660
intro 2661
dne 2662
mp 2599 306 2663
intro 2664
= 11 2447
imp 2666 95
all 2667
imp 2668 95
spec 103 9 306
subst 2669 1 0 2569 2670
mp 2599 306 2671
intro 2672
mp 176 2665 2673
intro 2674
dne 2675
intro 2676
gen 2677
intro 2678
gen 2679
mp 2603 2618 2680
mp 191 2595 2681
intro 2682
= 177 1
imp 2684 95
= 9 177
imp 2686 95
all 2687
imp 2688 95
imp 2685 2689
imp 182 2690
all 2691
imp 1813 95
= 1 177
imp 2694 95
all 2695
imp 2696 95
imp 2693 2697
ind 182
mp 1813 306 1819
intro 2700
dne 2701
intro 2702
mp 2698 2699 2703
= 177 177
spec 2687 0 306
refl 177
law 2707
mp 2705 2706 2708
intro 2709
intro 2710
intro 2711
gen 2712
mp 2692 2704 2713
mp 183 2683 2714
intro 2715
nz 0
law 2717
+ 8 177
= 2719 800
+ 0 9
= 2721 2
= 9 1
imp 2722 2723
+ 0 160
= 2725 16
= 160 8
imp 2726 2727
all 2728
spec 49 177 306
spec 2729 1 2730
spec 2724 8 2731
+ 20 9
= 2733 0
+ 160 8
= 2735 0
= 0 1323
refl 800
law 2738
subst 2737 800 8 802 2739
subst 2736 8 800 2740 306
+ 57 16
= 0 2735
+ 1026 8
= 2744 0
+ 57 21
= 2746 222
= 28 45
spec 18 8 306
spec 2748 0 2749
refl 2520
law 2751
subst 2747 11 16 2750 2752
+ 1026 0
+ 57 28
= 2754 2755
spec 2522 8 2523
spec 2756 0 2757
subst 2745 2520 2742 2753 2758
= 2735 16
= 160 0
spec 2748 57 2749
+ 20 57
= 0 2763
= 2763 0
s 1323
= 2766 177
refl 2370
law 2768
subst 2767 800 8 802 2769
addS 8 1
law 2771
subst 2765 2370 9 2770 2772
refl 2366
law 2774
subst 2764 2366 9 2773 2775
subst 2761 2366 2483 2762 2776
refl 10
law 2778
subst 2760 9 2483 2777 2779
subst 2736 2519 2742 2759 2780
subst 2743 10 2742 2781 2779
+ 8 222
+ 20 2483
= 2784 0
+ 20 222
= 2786 2755
+ 113 11
+ 8 114
= 2788 2789
all 2790
spec 37 8 306
spec 2791 57 2792
spec 2787 0 2793
subst 2785 2520 2742 2753 2794
= 2733 28
refl 2719
law 2797
subst 2796 177 222 2381 2798
subst 2734 2783 2742 2795 2799
subst 2734 2742 10 2782 2800
subst 2734 10 800 2741 2801
mp 2720 2732 2802
mp 2684 2718 2803
mp 95 306 2804
intro 2805
gen 2806
mp 171 306 2807
intro 2808
dne 2809
intro 2810
gen 2811
mp 174 2716 2812
intro 2813
= 2448 160
imp 2815 95
all 2816
imp 2817 95
spec 2816 0 306
+ 2447 8
= 2820 177
= 0 136
refl 28
law 2823
subst 2822 28 8 306 2824
subst 2473 8 28 2825 2475
= 2820 0
+ 57 45
s 28
s 136
= 0 2830
= 2830 0
+ 45 57
+ 8 113
+ 2834 57
= 2835 0
+ 0 1026
= 2783 2520
spec 37 0 306
spec 36 57 2839
spec 2838 20 2840
+ 0 2763
+ 8 2529
= 2843 11
= 114 2392
spec 18 20 306
spec 2845 57 2846
refl 2842
law 2848
subst 2844 2763 1026 2847 2849
+ 2834 0
= 2851 2789
spec 26 0 306
spec 25 20 2853
spec 2852 57 2854
subst 2836 2842 2837 2850 2855
subst 2836 2837 2828 2841 2856
s 45
= 0 2835
+ 45 1
s 2860
+ 2834 1
s 2862
= 2863 177
add0 45
law 2865
refl 2861
law 2867
subst 2864 2860 45 2866 2868
addS 45 1
law 2870
subst 2836 2861 2858 2869 2871
refl 2833
law 2873
subst 2859 2833 2858 2872 2874
= 2830 177
spec 2845 0 2846
refl 2829
law 2878
subst 2876 28 45 2877 2879
subst 2832 2858 2833 2875 2880
subst 2832 2833 2828 2857 2881
subst 2831 2829 2828 2882 2879
+ 991 8
= 2884 0
+ 57 136
= 2886 222
refl 2755
law 2888
subst 2887 28 45 2877 2889
= 2513 2486
spec 2522 20 2523
spec 2891 0 2892
subst 2885 2755 2828 2890 2893
= 2820 16
= 2447 0
= 0 2529
= 2529 0
= 2535 177
refl 2766
law 2900
subst 2899 1323 20 1325 2901
addS 20 1
law 2903
subst 2898 2766 160 2902 2904
refl 2763
law 2906
subst 2897 2763 160 2905 2907
subst 2896 2763 1026 2847 2908
refl 161
law 2910
subst 2895 160 1026 2909 2911
subst 2827 2754 2828 2894 2912
subst 2827 2828 2829 2883 2913
subst 2821 28 8 2826 2914
mp 162 2819 2915
intro 2916
mp 2818 306 2917
intro 2918
gen 2919
mp 108 306 2920
intro 2921
dne 2922
intro 2923
gen 2924
gen 2925
mp 168 2814 2926
intro 2927
+ 243 0
= 2929 147
imp 2930 95
all 2931
imp 2932 95
+ 2151 0
= 2934 243
imp 2935 95
all 2936
imp 2937 95
* 8 113
+ 2939 245
+ 243 2940
= 2941 147
spec 2936 2940 306
* 20 128
+ 2944 70
+ 2151 2945
= 2946 2331
+ 240 8
= 0 240
+ 258 20
= 0 2950
refl 2948
law 2952
subst 2951 2948 128 306 2953
refl 128
law 2955
subst 2949 128 2948 2954 2956
* 2950 8
+ 2944 2958
+ 2151 2959
* 2950 0
= 2960 2961
= 0 2487
refl 114
law 2964
subst 2963 114 20 306 2965
subst 2464 20 114 2966 2470
= 2960 0
+ 2939 2168
+ 1956 2969
+ 70 2970
* 2948 114
* 2950 2487
= 0 2973
= 2973 0
+ 8 240
* 2976 2392
+ 20 258
+ 8 128
* 2978 2979
= 2980 0
+ 70 2939
+ 1956 2168
+ 2982 2983
+ 2325 2944
* 128 258
+ 1964 2986
+ 2985 2987
= 2988 0
+ 2939 2983
+ 70 2990
+ 2944 2987
+ 2325 2992
+ 2325 0
= 2993 2994
+ 2944 2003
+ 2944 0
+ 1964 2997
= 2996 2998
+ 2168 11
+ 2168 0
+ 8 3001
= 3000 3002
all 3003
spec 37 2939 306
spec 3004 1956 3005
spec 2999 2168 3006
refl 2991
law 3008
subst 2995 2990 2970 3007 3009
+ 2985 0
+ 2325 2997
= 3011 3012
+ 2326 8
+ 3014 0
+ 2326 11
= 3015 3016
all 3017
spec 26 70 306
spec 3018 2939 3019
spec 3013 2983 3020
subst 2989 2991 2971 3010 3021
* 8 2392
* 240 2392
+ 3023 3024
* 20 2979
* 258 2979
+ 3026 3027
= 3028 0
+ 2982 3024
+ 2985 3027
= 3031 3011
= 3027 0
+ 265 243
+ 1932 2151
= 3035 0
+ 1956 243
+ 1964 2151
= 3038 2003
refl 3037
law 3040
subst 3039 243 2168 2177 3041
= 3035 2181
refl 3034
law 3044
subst 3043 265 1956 2017 3045
subst 3036 3037 2983 3042 3046
* 258 11
+ 1932 263
= 3048 3049
spec 2297 0 2298
spec 3050 113 3051
subst 3033 3034 2983 3047 3052
refl 3030
law 3054
subst 3032 3024 2983 3053 3055
+ 0 3027
= 3028 3057
= 3026 0
+ 65 2939
+ 75 2944
+ 0 2944
= 3061 3062
spec 842 0 843
refl 3060
law 3065
subst 3063 65 70 3064 3066
* 113 11
* 113 0
+ 149 3069
= 3068 3070
all 3071
spec 80 8 306
spec 3072 0 3073
spec 78 113 3074
subst 3059 3060 2982 3067 3075
refl 3025
law 3077
subst 3058 3023 2982 3076 3078
subst 3029 3030 2984 3056 3079
* 2978 0
+ 76 263
= 3081 3082
* 136 0
+ 3069 65
= 3084 3085
all 3086
spec 86 8 306
spec 3087 240 3088
spec 3083 2392 3089
subst 2981 3025 2984 3080 3090
subst 2981 2984 2971 3022 3091
* 2976 114
* 2978 2487
= 3094 3081
refl 3093
law 3096
subst 3095 114 2392 2492 3097
* 0 2487
= 2973 3099
+ 0 258
= 2085 3101
spec 18 240 306
spec 3102 8 3103
refl 2972
law 3105
subst 3100 2948 2976 3104 3106
subst 2975 3093 2977 3098 3107
subst 2975 2977 2971 3092 3108
subst 2974 2972 2971 3109 3106
+ 1956 2939
+ 70 3111
+ 2168 3112
+ 1964 2944
+ 2325 3114
+ 2986 3115
= 3116 0
+ 2168 3111
+ 70 3118
+ 2986 3114
+ 2325 3120
= 3121 2994
= 3120 0
+ 2168 2939
+ 1956 3124
+ 2986 2944
+ 1964 3126
= 3127 2003
+ 2986 0
+ 0 2986
= 3129 3130
spec 18 2168 306
spec 3131 2939 3132
refl 3125
law 3134
subst 3128 3124 2969 3133 3135
+ 2986 2003
+ 1964 3129
= 3137 3138
* 240 1929
+ 3140 11
+ 3140 0
+ 8 3142
= 3141 3143
all 3144
spec 37 2168 306
spec 3145 1956 3146
spec 3139 2939 3147
subst 3123 3125 2970 3136 3148
refl 3119
law 3150
subst 3122 3118 2970 3149 3151
+ 2986 2994
+ 2325 3129
= 3153 3154
spec 3145 70 3146
spec 3155 3111 3156
subst 3117 3119 2971 3152 3157
* 2948 0
+ 2939 3159
+ 2168 3160
+ 2986 2959
= 3162 3129
= 2959 0
+ 70 1956
+ 2939 3165
+ 2325 1964
+ 2944 3167
= 3168 0
+ 2939 1956
+ 70 3170
+ 2944 1964
+ 2325 3172
= 3173 2994
= 2997 3062
spec 18 2939 306
spec 3175 1956 3176
refl 3171
law 3178
subst 3174 3170 3111 3177 3179
+ 2944 2994
= 3181 3012
spec 3004 70 3005
spec 3182 1956 3183
subst 3169 3171 3112 3180 3184
= 2959 2997
= 2958 0
* 2976 0
* 2978 8
= 3189 0
+ 65 265
+ 75 1932
= 3192 0
+ 70 265
+ 2325 1932
= 3195 2994
refl 3194
law 3197
subst 3196 265 1956 2017 3198
+ 0 1932
= 3192 3200
refl 3191
law 3202
subst 3201 65 70 3064 3203
subst 3193 3194 3165 3199 3204
spec 3083 0 3089
subst 3190 3191 3165 3205 3206
= 2958 70
refl 3159
law 3209
subst 3208 2948 2976 3104 3210
subst 3187 3188 3165 3207 3211
refl 3160
law 3213
subst 3186 3159 3165 3212 3214
subst 3164 3166 3112 3185 3215
refl 3161
law 3217
subst 3163 3160 3112 3216 3218
+ 0 2959
= 2960 3220
+ 243 3160
refl 3222
law 3223
subst 3221 243 2168 2177 3224
subst 2968 3161 3113 3219 3225
subst 2968 3113 2971 3158 3226
subst 2968 2971 2972 3110 3227
subst 2962 114 20 2967 3228
subst 2947 2948 128 2957 3229
mp 2942 2943 3230
intro 3231
mp 2938 306 3232
intro 3233
gen 3234
mp 117 306 3235
intro 3236
dne 3237
mp 2933 306 3238
intro 3239
gen 3240
mp 132 306 3241
intro 3242
dne 3243
intro 3244
intro 3245
gen 3246
gen 3247
gen 3248
gen 3249
mp 159 2928 3250
intro 3251
+ 240 113
+ 3253 0
= 3254 134
imp 3255 95
all 3256
imp 3257 95
+ 258 128
+ 3259 0
= 3260 3253
imp 3261 95
all 3262
imp 3263 95
+ 3253 11
= 3265 134
spec 3262 11 306
+ 3259 21
= 3268 2392
+ 2950 0
= 3268 3270
= 3268 0
+ 113 240
+ 8 3273
+ 0 3274
+ 2948 114
+ 2950 2487
= 0 3277
= 3277 0
+ 2976 2392
+ 2978 2979
= 3281 0
+ 0 3273
+ 8 3283
spec 2791 0 2792
spec 35 3273 3285
+ 240 2392
+ 8 3287
+ 258 2979
+ 20 3289
= 3290 28
= 3289 0
+ 0 3253
+ 8 3259
= 3294 11
spec 3102 113 3103
refl 3293
law 3297
subst 3295 3253 3273 3296 3298
+ 1929 11
+ 8 2035
= 3300 3301
all 3302
spec 37 240 306
spec 3303 0 3304
spec 2087 113 3305
subst 3292 3293 3283 3299 3306
refl 3288
law 3308
subst 3291 3287 3283 3307 3309
+ 2978 0
+ 20 2085
= 3311 3312
+ 136 0
= 3314 2788
all 3315
spec 26 8 306
spec 3316 240 3317
spec 3313 2392 3318
subst 3282 3288 3284 3310 3319
subst 3282 3284 3275 3286 3320
+ 2976 114
+ 2978 2487
= 3323 3311
refl 3322
law 3325
subst 3324 114 2392 2492 3326
+ 0 2487
= 3277 3328
refl 3276
law 3330
subst 3329 2948 2976 3104 3331
subst 3279 3322 3280 3327 3332
subst 3279 3280 3275 3321 3333
subst 3278 3276 3275 3334 3331
+ 3273 16
+ 128 258
+ 3337 2386
= 3338 0
+ 0 2976
+ 113 3340
+ 8 2978
+ 128 3342
= 3343 0
+ 113 2976
+ 0 3345
+ 128 2978
+ 8 3347
= 3348 11
+ 128 28
+ 20 129
= 3350 3351
spec 2502 8 2503
spec 3352 240 3353
refl 3346
law 3355
subst 3349 3345 3274 3354 3356
+ 128 11
+ 8 129
= 3358 3359
spec 2502 0 2503
spec 3360 2976 3361
subst 3344 3346 3275 3357 3362
+ 240 16
+ 113 3364
+ 258 2386
+ 128 3366
= 3367 129
= 3366 0
+ 0 2948
+ 8 2950
= 3371 11
refl 3370
law 3373
subst 3372 2948 2976 3104 3374
spec 2087 8 3305
subst 3369 3370 3340 3375 3376
refl 3365
law 3378
subst 3368 3364 3340 3377 3379
+ 3337 0
+ 128 2085
= 3381 3382
+ 2948 0
= 3384 2499
all 3385
spec 26 113 306
spec 3386 240 3387
spec 3383 16 3388
subst 3339 3365 3341 3380 3389
subst 3339 3341 3275 3363 3390
+ 3273 11
+ 3337 21
= 3393 3381
refl 3392
law 3395
subst 3394 11 16 2750 3396
+ 0 21
= 3268 3398
refl 3265
law 3400
subst 3399 3253 3273 3296 3401
subst 3272 3392 3336 3397 3402
subst 3272 3336 3275 3391 3403
subst 3272 3275 3276 3335 3404
subst 3271 114 20 2967 3405
subst 3269 2948 128 2957 3406
mp 3266 3267 3407
intro 3408
mp 3264 306 3409
intro 3410
gen 3411
mp 117 306 3412
intro 3413
dne 3414
mp 3258 306 3415
intro 3416
gen 3417
mp 132 306 3418
intro 3419
dne 3420
intro 3421
intro 3422
gen 3423
gen 3424
gen 3425
gen 3426
mp 146 3252 3427
intro 3428
= 129 20
imp 3430 95
all 3431
imp 3432 95
= 3358 20
spec 1897 11 306
+ 240 21
= 3436 0
= 3436 16
= 0 128
+ 240 20
= 0 3440
refl 2487
law 3442
subst 3441 2487 113 306 3443
refl 113
law 3445
subst 3439 113 2487 3444 3446
+ 0 2979
+ 2487 0
+ 3440 8
= 0 3450
= 3450 0
+ 2979 0
+ 20 240
+ 3454 8
= 3455 0
+ 8 2111
spec 35 128 3285
+ 20 2948
= 3459 28
spec 1984 0 1985
refl 3359
law 3462
subst 3460 129 2111 3461 3463
+ 3454 0
+ 20 1895
= 3465 3466
spec 3316 128 3317
spec 3467 0 3468
subst 3456 3359 3457 3464 3469
subst 3456 3457 3448 3458 3470
= 3450 16
spec 1984 8 1985
refl 3449
law 3474
subst 3472 2487 2979 3473 3475
subst 3452 3453 3448 3471 3476
subst 3451 3449 3448 3477 3475
+ 128 16
+ 240 2386
= 3480 0
+ 8 3440
= 3482 11
refl 3328
law 3484
subst 3483 2487 2979 3473 3485
spec 2088 0 2089
spec 2501 8 3487
subst 3481 3328 3448 3486 3488
= 3436 1895
refl 3358
law 3491
subst 3490 11 16 2750 3492
subst 3437 3479 3448 3489 3493
subst 3437 3448 3449 3478 3494
subst 3438 2487 113 3447 3495
subst 3437 114 20 2967 3496
mp 3434 3435 3497
intro 3498
mp 1899 306 3499
intro 3500
gen 3501
mp 117 306 3502
intro 3503
dne 3504
mp 3433 306 3505
intro 3506
gen 3507
mp 117 306 3508
intro 3509
dne 3510
intro 3511
intro 3512
gen 3513
gen 3514
gen 3515
mp 127 3429 3516
intro 3517
= 800 0
spec 107 1 306
= 1323 0
subst 3521 8 0 306 802
mp 3519 3520 3522
intro 3523
intro 3524
gen 3525
gen 3526
mp 112 3518 3527
intro 3528
spec 101 0 306
mp 6 3530 2348
intro 3531
gen 3532
mp 104 3529 3533
intro 3534
spec 96 1 306
mp 3 3536 1277
intro 3537
gen 3538
mp 99 3535 3539
intro 3540
* 75 177
* 8 177
* 20 3543
= 3542 3544
imp 90 3545
all 3546
* 65 1
* 8 51
= 3548 3549
ind 90
* 75 1
= 3552 0
* 8 1
* 20 1
= 3555 76
= 0 3554
mul0 0
law 3558
refl 51
law 3560
subst 3557 51 1 3559 3561
refl 3554
law 3563
subst 3556 1 51 3562 3564
= 0 3555
mul0 8
law 3567
subst 3566 3554 1 3568 3564
subst 1512 3554 3549 3565 3569
mul0 65
law 3571
subst 3553 1 3549 3570 3572
mp 3550 3551 3573
* 232 9
= 3575 0
+ 88 75
* 232 8
+ 3578 232
= 3579 0
+ 89 75
* 113 75
+ 3582 232
= 3583 0
+ 65 8
* 20 3585
+ 75 20
* 113 3587
= 3588 3069
* 20 9
= 0 3590
mulS 8 0
law 3592
refl 3543
law 3594
subst 3591 3543 3585 3593 3595
refl 3586
law 3597
subst 3589 3585 3543 3596 3598
= 0 3588
+ 75 0
* 113 3601
+ 3582 3069
= 3602 3603
* 128 11
* 128 8
+ 3606 245
= 3605 3607
all 3608
spec 80 20 306
spec 3609 65 3610
spec 3604 8 3611
subst 3600 3586 3581 3612 3598
subst 3584 3586 3544 3599 3613
+ 0 232
= 3579 3615
refl 3577
law 3617
subst 3616 88 89 306 3618
subst 3580 3581 3544 3614 3619
mulS 75 0
law 3621
subst 3576 3577 3544 3620 3622
intro 3623
gen 3624
mp 3547 3574 3625
gen 3626
gen 3627
mp 93 3541 3628
intro 3629
* 214 8
= 3631 0
* 0 21
* 8 214
= 3634 0
+ 841 70
+ 2939 2325
= 3637 0
+ 76 70
+ 149 2325
= 3640 1945
spec 71 8 1710
refl 3639
law 3643
subst 3641 70 65 3642 3644
+ 0 2325
= 3637 3646
spec 71 20 1710
refl 3636
law 3649
subst 3647 841 76 3648 3650
subst 3638 3639 83 3645 3651
* 8 114
+ 2939 65
= 3653 3654
spec 80 0 306
spec 79 20 3656
spec 3655 8 3657
subst 3635 3636 83 3652 3658
* 214 0
* 0 214
= 3660 3661
spec 72 21 306
spec 3662 0 3663
subst 3632 3633 83 3659 3664
gen 3665
gen 3666
gen 3667
mp 87 3630 3668
intro 3669
* 20 2719
* 20 177
+ 75 3672
= 3671 3673
imp 78 3674
all 3675
* 8 2
+ 65 3554
= 3677 3678
ind 78
* 20 800
= 3681 0
= 75 0
+ 65 1
+ 75 1
= 3685 3601
refl 3684
law 3687
subst 3686 1 3554 3569 3688
= 0 3685
add0 65
law 3691
subst 3690 3684 65 3692 3688
subst 3683 3684 3678 3689 3693
= 3681 76
refl 3677
law 3696
subst 3695 2 0 1277 3697
subst 3682 65 3678 3694 3698
mp 3679 3680 3699
* 113 2733
= 3701 0
* 20 12
s 21
* 113 3704
= 3705 0
+ 74 20
* 113 21
+ 3708 113
= 3709 0
+ 77 20
+ 232 149
+ 3712 113
= 3713 0
+ 76 20
+ 75 3715
+ 149 113
+ 232 3717
+ 232 0
= 3718 3719
* 113 9
= 0 3721
mulS 20 0
law 3723
refl 3672
law 3725
subst 3722 3672 3715 3724 3726
refl 3716
law 3728
subst 3720 3715 3672 3727 3729
+ 3712 0
+ 232 1945
= 3731 3732
+ 2323 8
+ 3734 0
+ 2323 11
= 3735 3736
all 3737
spec 26 75 306
spec 3738 76 3739
spec 3733 20 3740
subst 3714 3716 3673 3730 3741
= 3709 2392
refl 3707
law 3744
subst 3743 74 77 306 3745
subst 3710 3711 3673 3742 3746
mulS 20 11
law 3748
subst 3706 3707 3673 3747 3749
= 3701 3069
addS 8 0
law 3752
refl 3671
law 3754
subst 3751 2719 12 3753 3755
subst 3702 3703 3673 3750 3756
intro 3757
gen 3758
mp 3676 3700 3759
gen 3760
gen 3761
mp 81 3670 3762
intro 3763
* 177 8
= 3543 3765
imp 71 3766
all 3767
= 51 54
ind 71
= 3554 0
= 0 389
refl 54
law 3773
subst 3772 54 1 832 3774
subst 3771 1 54 3775 3559
mp 3769 3770 3776
= 3590 0
= 3587 0
+ 70 8
* 9 20
= 0 3781
spec 68 0 306
spec 67 8 3783
refl 3765
law 3785
subst 3782 3765 3780 3784 3786
= 3587 45
refl 3585
law 3789
subst 3788 65 70 306 3790
subst 3779 3780 3765 3787 3791
subst 3778 3585 3765 3792 3593
intro 3793
gen 3794
mp 3768 3777 3795
gen 3796
mp 73 3764 3797
intro 3798
* 9 177
+ 3543 177
= 3800 3801
imp 67 3802
all 3803
* 177 1
+ 51 1
= 3805 3806
ind 67
* 9 1
= 3809 0
+ 3554 1
= 0 3811
add0 51
law 3813
refl 3806
law 3815
subst 3812 3806 51 3814 3816
subst 1512 51 3806 3817 3562
mul0 177
law 3819
subst 3810 1 3806 3818 3820
mp 3807 3808 3821
* 160 9
= 3823 0
+ 64 9
* 160 8
+ 3826 160
= 3827 0
+ 66 9
+ 75 8
+ 3830 160
= 3831 0
+ 66 8
s 3833
+ 3830 20
s 3835
= 3836 0
+ 3585 0
s 3838
+ 3587 8
s 3840
= 3841 0
+ 3585 177
+ 3587 9
= 3844 2721
refl 3843
law 3846
subst 3845 3585 3543 3596 3847
= 0 3844
addS 3585 0
law 3850
subst 3849 3843 3839 3851 3847
subst 3842 3843 3801 3848 3852
= 3836 177
+ 3830 0
+ 3601 8
= 3855 3856
+ 232 8
+ 3858 0
+ 3719 8
= 3859 3860
all 3861
spec 32 65 306
spec 3862 0 3863
spec 3857 8 3864
refl 3834
law 3866
subst 3854 3833 3838 3865 3867
subst 3837 3839 3801 3853 3868
addS 66 8
law 3870
subst 3832 3834 3801 3869 3871
= 3827 2725
refl 3825
law 3874
subst 3873 64 66 306 3875
subst 3828 3829 3801 3872 3876
mulS 9 0
law 3878
subst 3824 3825 3801 3877 3879
intro 3880
gen 3881
mp 3804 3822 3882
gen 3883
mp 69 3799 3884
intro 3885
* 57 177
= 3887 177
imp 62 3888
all 3889
* 57 1
= 3891 1
ind 62
mul0 57
law 3894
mp 3892 3893 3895
* 57 9
= 3897 0
+ 641 57
= 3899 0
s 976
+ 641 1
s 3902
= 3903 0
s 61
s 641
= 3906 177
refl 3905
law 3908
subst 3907 61 0 306 3909
= 3903 177
add0 61
law 3912
refl 3901
law 3914
subst 3911 976 61 3913 3915
subst 3904 3905 177 3910 3916
addS 61 1
law 3918
subst 3900 3901 177 3917 3919
mulS 57 0
law 3921
subst 3898 566 177 3920 3922
intro 3923
gen 3924
mp 3890 3896 3925
mp 63 3886 3926
intro 3927
* 8 57
= 3929 0
+ 51 0
+ 3554 8
= 3932 0
= 3932 16
refl 3931
law 3935
subst 3934 51 1 3559 3936
subst 3933 5 0 2348 3937
mulS 0 1
law 3939
subst 3930 3931 0 3938 3940
gen 3941
mp 60 3928 3942
intro 3943
* 1 177
= 3945 1
imp 55 3946
all 3947
* 1 1
= 3949 1
ind 55
mul0 1
law 3952
mp 3950 3951 3953
* 1 9
= 3955 0
+ 389 1
= 3957 0
add0 54
law 3959
subst 3958 54 1 306 3960
mulS 1 0
law 3962
subst 3956 565 1 3961 3963
intro 3964
gen 3965
mp 3948 3954 3966
mp 56 3944 3967
intro 3968
gen 3559
mp 53 3969 3970
intro 3971
= 114 28
= 113 20
imp 3973 3974
= 129 11
= 128 8
imp 3976 3977
all 3978
spec 43 20 306
spec 3979 8 3980
spec 3975 0 3981
= 136 0
= 2834 0
spec 17 8 2364
subst 3984 16 11 3985 306
subst 3983 45 11 3986 2877
mp 39 3982 3987
intro 3988
gen 3989
gen 3990
gen 3991
mp 50 3972 3992
intro 3993
+ 20 177
= 3995 2719
imp 3996 40
imp 41 3997
all 3998
= 800 2
imp 4000 105
ind 41
subst 3521 2 0 1277 306
subst 213 800 0 4003 2740
intro 4004
mp 4001 4002 4005
= 2829 12
inj 28 11
law 4008
+ 113 9
= 4010 0
subst 4011 2719 12 3753 306
= 0 4010
addS 20 0
law 4014
refl 3995
law 4016
subst 4013 3995 2829 4015 4017
subst 2832 3995 12 4012 4018
mp 4007 4009 4019
mp 39 306 4020
intro 4021
intro 4022
gen 4023
mp 3999 4006 4024
gen 4025
gen 4026
mp 44 3994 4027
intro 4028
+ 113 21
= 4030 0
+ 214 8
= 4032 0
+ 2386 0
+ 2387 0
+ 20 114
= 4035 4036
spec 3316 20 3317
spec 4037 0 4038
= 4032 16
spec 2845 8 2846
refl 22
law 4042
subst 4040 21 2386 4041 4043
subst 4033 4034 34 4039 4044
= 0 4032
+ 214 0
+ 113 28
= 4047 4048
= 3449 3358
all 4050
spec 26 20 306
spec 4051 8 4052
spec 4049 0 4053
subst 4046 22 23 4054 4043
subst 4031 22 34 4045 4055
gen 4056
gen 4057
gen 4058
mp 38 4029 4059
intro 4060
+ 20 16
+ 136 20
= 0 4063
spec 4051 0 4052
spec 3315 8 4065
refl 29
law 4067
subst 4064 29 4062 4066 4068
= 4030 114
refl 23
law 4071
subst 4070 11 16 2750 4072
subst 4031 4062 29 4069 4073
subst 4033 23 29 4074 4054
gen 4075
gen 4076
gen 4077
mp 33 4061 4078
intro 4079
+ 21 177
+ 20 2719
= 4081 4082
imp 24 4083
all 4084
+ 11 1
+ 8 2
= 4086 4087
ind 24
+ 21 1
= 4090 0
= 21 28
= 0 800
refl 2
law 4094
subst 4093 2 0 1277 4095
refl 11
law 4097
subst 4092 0 2 4096 4098
add0 11
law 4100
subst 4091 11 4087 4099 4101
mp 4088 4089 4102
+ 214 9
= 4104 0
s 22
s 4032
= 4107 0
s 23
s 4030
= 4110 0
+ 20 12
+ 113 3704
= 4113 114
= 0 2733
subst 4115 2719 12 3753 2798
refl 4112
law 4117
subst 4114 12 2719 4116 4118
= 0 4113
addS 20 11
law 4121
subst 4120 4112 4109 4122 4118
subst 4111 4112 4082 4119 4123
= 4107 177
refl 4106
law 4126
subst 4125 22 23 306 4127
subst 4108 4109 4082 4124 4128
addS 21 0
law 4130
subst 4105 4106 4082 4129 4131
intro 4132
gen 4133
mp 4085 4103 4134
gen 4135
gen 4136
mp 27 4080 4137
intro 4138
+ 177 8
= 2719 4140
imp 17 4141
all 4142
= 2 5
ind 17
= 0 794
refl 5
law 4147
subst 4146 5 0 2348 4148
subst 3519 0 5 4149 1277
mp 4144 4145 4150
= 3704 0
s 16
+ 9 20
= 0 4154
spec 14 0 306
spec 13 8 4156
refl 4140
law 4158
subst 4155 4140 4153 4157 4159
= 3704 177
refl 12
law 4162
subst 4161 11 16 306 4163
subst 4152 4153 4140 4160 4164
subst 2734 12 4140 4165 3753
intro 4166
gen 4167
mp 4143 4151 4168
gen 4169
mp 19 4139 4170
intro 4171
+ 9 177
s 2719
= 4173 4174
imp 13 4175
all 4176
+ 177 1
= 4178 2369
ind 13
+ 9 1
= 4181 0
subst 2686 0 2 4096 2708
add0 177
law 4184
subst 4182 177 2369 4183 4185
mp 4179 4180 4186
+ 160 9
= 4188 0
s 10
s 2735
= 4191 0
s 12
s 3704
= 4194 177
refl 4193
law 4196
subst 4195 12 2719 4116 4197
= 4191 177
refl 4190
law 4200
subst 4199 10 12 306 4201
subst 4192 4193 4174 4198 4202
addS 9 0
law 4204
subst 4189 4190 4174 4203 4205
intro 4206
gen 4207
mp 4177 4187 4208
gen 4209
mp 15 4172 4210
intro 4211
+ 1 177
= 4213 177
imp 6 4214
all 4215
ind 6
mp 918 4217 809
+ 1 9
= 4219 0
s 5
s 794
= 4222 177
refl 4221
law 4224
subst 4223 5 0 306 4225
addS 1 0
law 4227
subst 4220 4221 177 4226 4228
intro 4229
gen 4230
mp 4216 4218 4231
mp 7 4212 4232
intro 4233
gen 1277
mp 4 4234 4235"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + n0) + n3) = (((Nat.succ (Nat.succ 0)) * n2) + n0)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + n0) + n3) = (((Nat.succ (Nat.succ 0)) * n2) + n0)))))))) :=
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
