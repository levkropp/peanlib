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
v n1
v n2
= 4 5
imp 3 6
v n0
+ 1 8
= 9 2
bot
imp 10 11
all 12
imp 13 11
s 5
+ 15 8
= 16 2
imp 17 11
all 18
imp 19 11
* 2 8
+ 21 5
v n3
= 22 23
imp 24 11
all 25
imp 26 11
imp 27 11
imp 20 28
imp 29 11
imp 14 30
imp 31 11
imp 7 32
imp 33 11
= 8 0
imp 3 35
s 4
+ 37 8
= 38 2
imp 39 11
all 40
imp 41 11
* 2 4
+ 43 8
= 44 23
imp 45 11
imp 42 46
imp 47 11
imp 48 11
all 49
imp 50 11
imp 14 51
imp 52 11
imp 36 53
imp 54 11
+ 4 21
= 56 5
imp 55 57
imp 34 58
all 59
all 60
all 61"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 7 17
imp 200 80
all 201
imp 202 80
imp 177 203
all 204
all 205
s 113
+ 207 1
v n5
s 209
= 208 210
imp 211 80
all 212
imp 213 80
* 207 5
+ 215 98
= 216 209
* 207 1
+ 218 17
= 219 209
imp 220 181
imp 217 221
imp 214 222
all 223
all 224
all 225
all 226
all 227
all 228
s 98
+ 230 1
= 231 209
imp 232 80
all 233
imp 234 80
* 113 98
+ 236 17
= 237 209
imp 238 80
imp 235 239
imp 240 80
= 7 209
imp 242 80
all 243
imp 244 80
* 113 5
+ 246 1
= 247 209
imp 248 80
imp 245 249
imp 250 80
= 98 5
= 17 1
imp 253 80
imp 252 254
imp 255 80
imp 251 256
imp 241 257
all 258
all 259
all 260
all 261
all 262
all 263
= 193 98
imp 265 80
all 266
imp 267 80
= 17 0
= 5 0
imp 269 270
= 7 113
imp 272 80
all 273
imp 274 80
* 98 17
+ 276 1
= 277 113
imp 278 80
imp 275 279
imp 280 80
imp 281 80
all 282
imp 283 80
imp 268 284
imp 285 80
imp 271 286
imp 287 80
= 1 98
imp 269 289
= 7 98
imp 291 80
all 292
imp 293 80
* 98 1
+ 295 5
= 296 113
imp 297 80
all 298
imp 299 80
imp 300 80
imp 294 301
imp 302 80
imp 268 303
imp 304 80
imp 290 305
imp 306 80
+ 66 1
= 308 98
imp 309 80
imp 294 310
imp 311 80
imp 307 312
imp 288 313
imp 268 314
all 315
all 316
all 317
all 318
imp 307 309
imp 288 320
all 321
all 322
all 323
all 324
s 51
* 326 5
+ 17 327
= 328 1
* 326 1
+ 330 5
= 326 0
= 5 17
imp 332 333
= 193 326
imp 335 80
all 336
imp 337 80
= 146 326
imp 339 80
all 340
imp 341 80
+ 330 17
= 343 98
imp 344 80
all 345
imp 346 80
imp 347 80
imp 342 348
imp 349 80
imp 338 350
imp 351 80
imp 334 352
imp 353 80
imp 332 168
= 7 326
imp 356 80
all 357
imp 358 80
+ 327 1
= 360 98
imp 361 80
imp 359 362
imp 363 80
imp 364 80
all 365
imp 366 80
imp 338 367
imp 368 80
imp 355 369
imp 370 80
imp 332 270
* 326 17
+ 373 1
= 374 113
imp 375 80
imp 359 376
imp 377 80
imp 378 80
all 379
imp 380 80
imp 338 381
imp 382 80
imp 372 383
imp 384 80
imp 332 289
= 331 113
imp 387 80
all 388
imp 389 80
imp 390 80
imp 359 391
imp 392 80
imp 338 393
imp 394 80
imp 386 395
imp 396 80
imp 397 361
imp 385 398
= 374 209
imp 400 80
imp 359 401
imp 402 80
imp 403 80
all 404
imp 405 80
imp 338 406
imp 407 80
imp 372 408
imp 409 80
= 1 113
imp 332 411
= 331 209
imp 413 80
all 414
imp 415 80
imp 416 80
imp 359 417
imp 418 80
imp 338 419
imp 420 80
imp 412 421
imp 422 80
= 360 113
imp 423 424
imp 410 425
all 426
v n6
= 277 428
imp 429 80
imp 275 430
imp 431 80
imp 432 80
all 433
imp 434 80
imp 268 435
imp 436 80
imp 271 437
imp 438 80
= 1 209
imp 269 440
= 296 428
imp 442 80
all 443
imp 444 80
imp 445 80
imp 294 446
imp 447 80
imp 268 448
imp 449 80
imp 441 450
imp 451 80
= 308 209
imp 452 453
imp 439 454
all 455
all 456
hyp
spec 324 17 458
spec 457 326 459
spec 427 1 460
spec 399 5 461
mp 371 462 458
mp 354 463 458
+ 1 13
+ 327 17
= 1 466
= 466 1
+ 1 1
+ 469 5
+ 5 5
+ 471 1
+ 5 8
= 472 473
spec 23 1 458
spec 22 1 475
spec 474 5 476
= 466 42
= 327 1
+ 51 51
* 480 1
* 480 5
= 482 1
+ 52 52
* 51 5
+ 485 485
= 486 1
+ 1 52
+ 5 485
= 489 8
spec 53 1 458
refl 488
law 492
subst 490 52 1 491 493
+ 1 485
= 486 495
refl 484
law 497
subst 496 52 1 491 498
subst 487 488 469 494 499
= 481 484
+ 51 5
* 502 1
+ 52 56
= 503 504
all 505
spec 77 51 458
spec 506 51 507
spec 501 1 508
subst 483 484 469 500 509
= 327 61
= 1 480
= 480 1
+ 51 0
s 514
= 515 170
add0 51
law 517
refl 515
law 519
subst 516 514 51 518 520
addS 51 0
law 522
subst 513 515 326 521 523
refl 480
law 525
subst 512 480 326 524 526
refl 330
law 528
subst 511 326 480 527 529
subst 479 481 469 510 530
refl 331
law 532
subst 478 330 469 531 533
subst 468 470 465 477 534
subst 467 331 465 535 533
+ 5 469
+ 17 471
= 538 1
+ 1 8
+ 5 18
= 541 8
= 25 42
spec 15 5 458
spec 543 1 544
refl 540
law 546
subst 542 8 13 545 547
+ 98 8
+ 5 99
= 549 550
all 551
spec 34 5 458
spec 552 1 553
spec 32 1 554
subst 539 540 465 548 555
= 328 25
+ 5 330
refl 558
law 559
subst 557 330 469 531 560
subst 329 537 465 556 561
subst 329 465 331 536 562
subst 329 331 17 464 563
intro 564
intro 565
gen 566
gen 567
gen 568
intro 569
imp 269 80
= 193 113
imp 572 80
all 573
imp 574 80
= 98 0
imp 576 269
+ 236 1
= 578 209
imp 579 80
imp 245 580
imp 581 80
imp 582 80
all 583
imp 584 80
imp 575 585
imp 586 80
imp 577 587
imp 588 80
imp 576 411
* 113 1
+ 591 5
= 592 209
imp 593 80
all 594
imp 595 80
imp 596 80
imp 275 597
imp 598 80
imp 575 599
imp 600 80
imp 590 601
imp 602 80
imp 603 281
imp 589 604
imp 575 605
= 193 209
imp 607 80
all 608
imp 609 80
= 113 0
imp 611 270
= 7 428
imp 613 80
all 614
imp 615 80
* 209 17
+ 617 1
= 618 428
imp 619 80
imp 616 620
imp 621 80
imp 622 80
all 623
imp 624 80
imp 610 625
imp 626 80
imp 612 627
imp 628 80
imp 611 440
* 209 1
+ 631 5
= 632 428
imp 633 80
all 634
imp 635 80
imp 636 80
imp 245 637
imp 638 80
imp 610 639
imp 640 80
imp 630 641
imp 642 80
imp 643 251
imp 629 644
imp 610 645
all 646
v n7
= 277 648
imp 649 80
imp 275 650
imp 651 80
imp 652 80
all 653
imp 654 80
imp 268 655
imp 656 80
imp 271 657
imp 658 80
= 1 428
imp 269 660
= 296 648
imp 662 80
all 663
imp 664 80
imp 665 80
imp 294 666
imp 667 80
imp 268 668
imp 669 80
imp 661 670
imp 671 80
= 308 428
imp 673 80
imp 294 674
imp 675 80
imp 672 676
imp 659 677
imp 268 678
all 679
all 680
spec 318 98 458
spec 681 17 682
spec 647 5 683
spec 606 1 684
= 0 17
imp 686 80
= 2 98
imp 688 80
all 689
imp 690 80
= 0 1
imp 692 80
imp 693 197
imp 88 694
spec 187 0 458
spec 695 17 696
spec 88 17 458
mp 691 697 698
refl 0
law 700
subst 168 0 17 458 701
mp 269 458 702
intro 703
mp 687 699 704
mp 268 685 705
mp 288 706 458
mp 307 707 458
mp 309 458 458
intro 709
intro 710
mp 311 708 711
intro 712
dne 713
mp 309 458 714
intro 715
+ 276 5
= 717 1
mp 290 458 458
intro 719
intro 720
mp 306 458 721
intro 722
dne 723
mp 269 724 458
spec 3 1 458
= 717 13
= 276 1
* 0 5
spec 49 5 458
* 1 17
= 276 731
refl 66
law 733
subst 732 17 0 458 734
subst 728 729 0 730 735
refl 308
law 737
subst 727 66 0 736 738
subst 718 2 1 726 739
subst 718 1 98 725 740
mp 309 458 741
intro 742
mp 571 716 743
intro 744
dne 745
intro 746
intro 747
gen 748
gen 749
gen 750
gen 751
mp 325 570 752
intro 753
mp 285 458 458
intro 755
intro 756
mp 287 458 757
intro 758
dne 759
mp 268 760 458
= 146 113
imp 762 80
all 763
imp 764 80
= 717 113
imp 766 80
imp 765 767
imp 768 80
+ 591 17
= 770 209
imp 771 80
all 772
imp 773 80
imp 774 80
imp 765 775
imp 776 80
imp 235 772
imp 778 80
* 209 113
+ 780 1
= 781 428
imp 782 80
imp 616 783
imp 784 80
= 98 1
imp 333 80
imp 786 787
= 146 209
imp 789 80
all 790
imp 791 80
+ 236 5
= 793 209
imp 794 80
imp 792 795
imp 796 80
= 231 428
imp 798 80
all 799
imp 800 80
+ 780 17
= 802 428
imp 803 80
imp 801 804
imp 805 80
* 209 5
+ 807 1
= 808 428
imp 809 80
imp 616 810
imp 811 80
= 113 5
imp 813 254
imp 814 80
imp 812 815
imp 806 816
= 208 648
imp 818 80
all 819
imp 820 80
* 428 209
+ 822 98
= 823 648
imp 824 80
imp 821 825
imp 826 80
= 7 648
imp 828 80
all 829
imp 830 80
* 428 5
+ 832 1
= 833 648
imp 834 80
imp 831 835
imp 836 80
= 209 5
imp 786 80
imp 838 839
imp 840 80
imp 837 841
imp 827 842
all 843
v n8
= 231 845
imp 846 80
all 847
imp 848 80
* 648 428
+ 850 17
= 851 845
imp 852 80
imp 849 853
imp 854 80
= 7 845
imp 856 80
all 857
imp 858 80
* 648 5
+ 860 1
= 861 845
imp 862 80
imp 859 863
imp 864 80
= 428 5
imp 866 254
imp 867 80
imp 865 868
imp 855 869
all 870
all 871
v n9
= 231 873
imp 874 80
all 875
imp 876 80
* 845 98
+ 878 17
= 879 873
imp 880 80
imp 877 881
imp 882 80
= 7 873
imp 884 80
all 885
imp 886 80
* 845 5
+ 888 1
= 889 873
imp 890 80
imp 887 891
imp 892 80
imp 893 256
imp 883 894
all 895
all 896
all 897
v n10
= 237 899
imp 900 80
imp 235 901
imp 902 80
= 247 899
imp 904 80
imp 245 905
imp 906 80
imp 907 256
imp 903 908
all 909
all 910
all 911
all 912
spec 263 209 458
spec 913 113 914
spec 898 98 915
spec 872 5 916
spec 844 1 917
spec 817 17 918
mp 797 919 458
mp 779 920 458
mp 333 458 458
intro 922
intro 923
mp 788 921 924
intro 925
dne 926
subst 785 5 17 927 458
intro 928
mp 235 458 458
mp 771 930 458
intro 931
mp 779 929 932
mp 241 458 933
intro 934
gen 935
mp 773 458 936
intro 937
dne 938
intro 939
mp 774 458 458
intro 941
intro 942
mp 776 458 943
intro 944
dne 945
mp 774 940 946
intro 947
mp 765 458 458
intro 949
intro 950
mp 776 458 951
intro 952
dne 953
mp 765 948 954
intro 955
= 5 113
imp 576 957
imp 575 777
imp 959 80
imp 958 960
mp 959 458 458
intro 962
intro 963
mp 961 458 964
intro 965
dne 966
mp 575 967 458
mp 777 956 968
intro 969
mp 278 458 458
intro 971
intro 972
mp 280 458 973
intro 974
dne 975
mp 278 970 976
intro 977
mp 275 458 458
intro 979
intro 980
mp 280 458 981
intro 982
dne 983
mp 275 978 984
intro 985
mp 281 986 458
mp 769 458 987
intro 988
gen 989
mp 283 761 990
intro 991
dne 992
intro 993
intro 994
intro 995
gen 996
gen 997
gen 998
gen 999
mp 319 754 1000
intro 1001
= 209 170
imp 1003 80
all 1004
spec 198 113 458
= 193 230
imp 1007 80
all 1008
imp 1009 80
= 193 207
imp 1011 80
all 1012
imp 1013 80
= 208 5
imp 1015 80
all 1016
imp 1017 80
imp 1018 197
imp 1014 1019
= 193 17
imp 1021 80
all 1022
imp 1023 80
imp 94 197
imp 1024 1025
all 1026
spec 111 51 458
spec 1027 145 1028
spec 1020 113 1029
= 193 6
imp 1031 80
all 1032
imp 1033 80
imp 88 1034
spec 152 0 458
spec 1035 17 1036
mp 691 1037 698
mp 1010 1030 1038
intro 930
intro 1040
mp 240 458 1041
intro 1042
dne 1043
mp 235 1039 1044
mp 610 1006 1045
= 113 17
imp 252 80
imp 1047 1048
imp 1049 80
= 208 6
imp 1051 80
all 1052
imp 1053 80
* 170 113
+ 1055 98
= 1056 428
imp 1057 80
imp 1054 1058
imp 1059 80
* 170 17
+ 1061 5
= 1062 428
imp 1063 80
imp 150 1064
imp 1065 80
= 99 209
imp 1067 80
all 1068
imp 1069 80
+ 209 1
= 1071 98
imp 1072 80
all 1073
imp 1074 80
+ 428 1
= 1076 5
imp 1077 80
all 1078
imp 1079 80
= 8 428
imp 1081 80
all 1082
imp 1083 80
= 209 1
imp 1084 1085
imp 1080 1086
spec 191 113 458
spec 1087 17 1088
= 231 145
imp 1090 80
all 1091
imp 1092 80
* 6 98
+ 1094 17
= 1095 648
+ 55 113
= 1097 648
= 8 113
imp 1099 80
all 1100
imp 1101 80
imp 1098 1102
imp 1096 1103
imp 1093 1104
= 208 230
imp 1106 80
all 1107
imp 1108 80
* 145 5
+ 1110 98
= 1111 845
* 145 1
+ 1113 209
= 1114 845
imp 1115 181
imp 1112 1116
imp 1109 1117
all 1118
+ 210 1
= 1120 207
imp 1121 80
all 1122
imp 1123 80
* 230 5
+ 1125 113
= 1126 873
* 230 1
+ 1128 17
= 1129 873
imp 1130 181
imp 1127 1131
imp 1124 1132
all 1133
all 1134
= 216 899
= 219 899
imp 1137 181
imp 1136 1138
imp 214 1139
all 1140
all 1141
all 1142
v n11
= 216 1144
= 219 1144
imp 1146 181
imp 1145 1147
imp 214 1148
all 1149
all 1150
all 1151
all 1152
spec 228 428 458
spec 1153 1 1154
spec 1143 5 1155
spec 1135 98 1156
spec 1119 17 1157
spec 1105 113 1158
mp 150 1159 458
mp 1063 1160 458
mp 1057 1161 458
mp 1075 1089 1162
= 1120 145
imp 1164 80
all 1165
imp 1166 80
* 6 209
+ 1168 113
= 1169 648
+ 55 17
= 1171 648
imp 1172 1084
imp 1170 1173
imp 1167 1174
s 428
+ 1176 1
= 1177 230
imp 1178 80
all 1179
imp 1180 80
+ 1110 209
= 1182 845
+ 1113 98
= 1184 845
imp 1185 181
imp 1183 1186
imp 1181 1187
all 1188
s 648
+ 1190 1
= 1191 207
imp 1192 80
all 1193
imp 1194 80
+ 1125 428
= 1196 873
imp 1197 1131
imp 1195 1198
all 1199
all 1200
spec 1143 98 1155
spec 1201 5 1202
spec 1189 113 1203
spec 1175 17 1204
mp 1054 1205 458
mp 1057 1206 458
mp 1063 1207 458
mp 1070 1163 1208
mp 1047 458 1209
+ 1055 5
= 1056 1211
+ 1 113
= 1213 42
imp 1214 1047
+ 1 209
= 1216 13
imp 1217 838
all 1218
spec 46 98 458
spec 1219 5 1220
spec 1215 1055 1221
= 1169 1
= 648 1
= 1095 1171
refl 113
law 1226
subst 440 113 17 1209 1227
refl 1062
law 1229
subst 1225 17 113 1228 1230
= 1 1095
subst 1232 1062 428 458 1230
subst 1224 1062 1211 1231 1233
subst 1223 428 1211 1234 458
mp 1212 1222 1235
mp 252 1210 1236
intro 1237
intro 1238
mp 1063 458 458
intro 1240
intro 1241
mp 1065 458 1242
intro 1243
dne 1244
mp 1063 1239 1245
intro 1246
mp 150 458 458
intro 1248
intro 1249
mp 1065 458 1250
intro 1251
dne 1252
mp 150 1247 1253
intro 1254
= 231 5
imp 1256 80
all 1257
imp 1258 80
* 1 98
+ 1260 17
= 1261 648
imp 1262 80
imp 1259 1263
imp 1264 80
subst 1265 209 170 458 458
mp 1066 1255 1266
intro 1267
mp 1057 458 458
intro 1269
intro 1270
mp 1059 458 1271
intro 1272
dne 1273
mp 1057 1268 1274
intro 1275
mp 1054 458 458
intro 1277
intro 1278
mp 1059 458 1279
intro 1280
dne 1281
mp 1054 1276 1282
intro 1283
= 1120 5
imp 1285 80
all 1286
imp 1287 80
* 1 209
+ 1289 113
= 1290 648
imp 1291 80
imp 1288 1292
imp 1293 80
subst 1294 209 170 458 458
mp 1060 1284 1295
mp 1050 458 1296
intro 1297
gen 1298
mp 1005 1046 1299
intro 1300
dne 1301
intro 1302
intro 1303
gen 1304
gen 1305
gen 1306
gen 1307
gen 1308
gen 1309
mp 264 1002 1310
intro 1311
* 210 17
+ 1313 113
s 1314
+ 1315 1
= 1316 1314
imp 1317 80
all 1318
imp 1319 80
spec 158 216 458
* 210 5
+ 1322 98
+ 1323 1
= 1324 1314
imp 1325 80
all 1326
imp 1327 80
= 1316 1323
imp 1329 80
all 1330
imp 1331 80
* 1176 98
+ 1333 209
s 1334
+ 1335 1
* 1176 17
+ 1337 113
= 1336 1338
imp 1339 80
all 1340
imp 1341 80
+ 1338 1
= 1343 5
imp 1344 80
all 1345
imp 1346 80
= 1336 5
imp 1348 80
all 1349
imp 1350 80
imp 1347 1351
imp 1342 1352
* 1190 113
+ 1354 428
s 1355
+ 1356 1
= 1357 17
imp 1358 80
all 1359
imp 1360 80
= 1357 5
imp 1362 80
all 1363
imp 1364 80
imp 94 1365
imp 1361 1366
all 1367
s 216
spec 111 1369 458
spec 1368 219 1370
spec 1353 216 1371
+ 1313 210
+ 1373 1
= 1374 1323
imp 1375 80
all 1376
imp 1377 80
= 1316 1373
imp 1379 80
all 1380
imp 1381 80
+ 1333 1176
= 1336 1383
imp 1384 80
all 1385
imp 1386 80
+ 1383 1
= 1388 5
imp 1389 80
all 1390
imp 1391 80
imp 1392 1351
imp 1387 1393
+ 215 207
spec 1368 1395 1370
spec 1394 219 1396
+ 1313 207
+ 1398 1
= 1399 1373
imp 1400 80
all 1401
imp 1402 80
= 1316 1398
imp 1404 80
all 1405
imp 1406 80
+ 1333 210
= 1336 1408
imp 1409 80
all 1410
imp 1411 80
+ 1408 1
= 1413 5
imp 1414 80
all 1415
imp 1416 80
imp 1417 1351
imp 1412 1418
+ 215 230
spec 1368 1420 1370
spec 1419 1395 1421
= 1369 1420
= 1315 1
imp 1424 1351
spec 96 1369 458
spec 1425 1420 1426
= 1 1398
addS 215 98
law 1429
refl 1420
law 1431
subst 1428 1420 1369 1430 1432
mp 1423 1427 1433
mp 1407 1422 1434
+ 1313 1
= 1436 1313
imp 1437 80
all 1438
imp 1439 80
+ 1333 1
= 1441 1333
imp 1442 80
all 1443
imp 1444 80
+ 1333 5
= 1413 1446
imp 1447 80
all 1448
imp 1449 80
imp 1288 1450
imp 1445 1451
+ 1354 1
= 1453 1354
imp 1454 80
all 1455
imp 1456 80
+ 1354 17
+ 1458 1
+ 1354 5
= 1459 1460
imp 1461 80
all 1462
imp 1463 80
imp 94 1464
imp 1457 1465
all 1466
s 845
* 1468 209
+ 1469 1
= 1470 98
imp 1471 80
all 1472
imp 1473 80
+ 1469 17
+ 1475 1
= 1476 121
imp 1477 80
all 1478
imp 1479 80
imp 94 1480
imp 1474 1481
all 1482
all 1483
spec 130 215 458
spec 1484 215 1485
spec 1467 230 1486
spec 1452 207 1487
spec 83 215 458
mp 1440 1488 1489
mp 214 1490 458
mp 1403 1435 1491
mp 1382 1397 1492
+ 1322 1
= 1494 1323
imp 1495 80
all 1496
imp 1497 80
= 1374 1322
imp 1499 80
all 1500
imp 1501 80
= 1388 1337
imp 1503 80
all 1504
imp 1505 80
+ 1337 1
= 1507 5
imp 1508 80
all 1509
imp 1510 80
imp 1511 1392
imp 1506 1512
+ 1354 1190
+ 1514 1
= 1515 17
imp 1516 80
all 1517
imp 1518 80
= 1515 5
imp 1520 80
all 1521
imp 1522 80
imp 94 1523
imp 1519 1524
all 1525
spec 111 1395 458
spec 1526 218 1527
spec 1513 219 1528
* 210 145
+ 1530 1
= 1531 1322
imp 1532 80
all 1533
imp 1534 80
= 1374 1530
imp 1536 80
all 1537
imp 1538 80
* 1176 230
= 1388 1540
imp 1541 80
all 1542
imp 1543 80
+ 1540 1
= 1545 5
imp 1546 80
all 1547
imp 1548 80
imp 1549 1392
imp 1544 1550
* 207 6
spec 1526 1552 1527
spec 1551 218 1553
= 1395 1552
= 1373 1
imp 1556 1392
spec 96 1395 458
spec 1557 1552 1558
= 1 1530
mulS 207 5
law 1561
refl 1552
law 1563
subst 1560 1552 1395 1562 1564
mp 1555 1559 1565
mp 1539 1554 1566
= 1120 210
imp 1568 80
all 1569
imp 1570 80
= 1177 1176
imp 1572 80
all 1573
imp 1574 80
* 1176 5
= 1545 1576
imp 1577 80
all 1578
imp 1579 80
imp 1259 1580
imp 1575 1581
= 1191 1190
imp 1583 80
all 1584
imp 1585 80
* 1190 17
+ 1587 1
* 1190 5
= 1588 1589
imp 1590 80
all 1591
imp 1592 80
imp 94 1593
imp 1586 1594
all 1595
+ 1468 1
= 1597 98
imp 1598 80
all 1599
imp 1600 80
* 1468 17
+ 1602 1
= 1603 134
imp 1604 80
all 1605
imp 1606 80
imp 94 1607
imp 1601 1608
all 1609
all 1610
spec 143 207 458
spec 1611 207 1612
spec 1596 6 1613
spec 1582 1 1614
spec 83 207 458
mp 1571 1615 1616
mp 163 1617 458
mp 1535 1567 1618
mp 1502 1529 1619
= 219 219
spec 1496 17 458
refl 219
law 1623
mp 1621 1622 1624
intro 1625
mp 1498 1620 1626
mp 1378 1493 1627
mp 1332 1372 1628
= 219 216
= 1323 1
imp 1631 1347
spec 96 219 458
spec 1632 216 1633
= 1 1314
refl 216
law 1636
subst 1635 216 209 458 1637
subst 1631 209 216 1638 458
mp 1630 1634 1639
mp 1328 1629 1640
mp 1320 1321 1641
intro 1642
imp 181 80
spec 205 1 458
spec 204 5 1645
mp 1644 1646 458
mp 163 1643 1647
intro 1648
dne 1649
intro 1650
intro 1651
intro 1652
gen 1653
gen 1654
gen 1655
gen 1656
gen 1657
gen 1658
mp 229 1312 1659
intro 1660
= 1 5
imp 1662 80
spec 187 1 458
spec 186 5 1664
imp 107 80
= 8 98
imp 1667 80
all 1668
imp 1669 80
imp 1666 1670
spec 183 5 458
spec 1671 1 1672
mp 177 1673 458
mp 181 1665 1674
imp 253 107
spec 96 5 458
spec 1676 1 1677
refl 1
law 1679
subst 1662 1 5 458 1680
mp 90 1678 1681
mp 94 458 1682
intro 1683
mp 1663 1675 1684
intro 1685
gen 1686
gen 1687
mp 206 1661 1688
intro 1689
spec 175 1 458
imp 197 693
spec 166 0 458
spec 1692 1 1693
mp 197 1694 458
subst 1662 1 0 458 1680
mp 692 1695 1696
intro 1697
mp 169 1691 1698
intro 1699
gen 1700
mp 199 1690 1701
intro 1702
= 146 17
imp 1704 80
all 1705
imp 1706 80
spec 158 5 458
= 231 17
imp 1709 80
all 1710
imp 1711 80
imp 94 1259
imp 1712 1713
= 208 17
imp 1715 80
all 1716
imp 1717 80
imp 94 1018
imp 1718 1719
all 1720
spec 111 6 458
spec 1721 1 1722
spec 1714 5 1723
imp 254 1259
imp 107 1725
spec 187 5 458
spec 1726 1 1727
mp 94 1728 458
mp 164 1729 458
mp 163 1724 1730
mp 181 1731 458
mp 1707 1708 1732
intro 1733
dne 1734
intro 1735
intro 1736
gen 1737
gen 1738
mp 192 1703 1739
intro 1740
mp 169 1691 458
= 208 98
imp 1743 80
all 1744
imp 1745 80
spec 1744 1 458
+ 207 5
= 1748 1
= 1 119
refl 121
law 1751
subst 1750 121 17 458 1752
refl 17
law 1754
subst 289 17 121 1753 1755
= 1748 114
= 1 17
refl 5
law 1759
subst 1758 5 170 458 1760
+ 1 98
+ 51 1762
+ 98 170
+ 113 6
= 1 1765
= 1765 1
+ 98 193
+ 113 502
= 1769 1
+ 51 99
+ 113 5
+ 51 1772
= 1773 193
= 114 1213
spec 15 98 458
spec 1775 1 1776
refl 1771
law 1778
subst 1774 99 1762 1777 1779
+ 113 193
+ 51 114
= 1781 1782
+ 209 8
+ 5 1071
= 1784 1785
all 1786
spec 34 98 458
spec 1787 51 1788
spec 1783 1 1789
subst 1770 1771 1763 1780 1790
= 1765 114
= 6 1
+ 1 51
spec 15 1 458
spec 14 51 1795
+ 5 51
= 1 1797
= 1797 1
+ 1 0
s 1800
+ 5 0
s 1802
= 1803 170
add0 1
law 1805
refl 1801
law 1807
subst 1804 1800 1 1806 1808
addS 1 0
law 1810
subst 1799 1801 170 1809 1811
refl 1794
law 1813
subst 1798 1794 170 1812 1814
subst 1793 1794 193 1796 1815
refl 1764
law 1817
subst 1792 170 193 1816 1818
subst 1767 1768 1763 1791 1819
subst 1766 1764 1763 1820 1818
+ 51 98
+ 1822 1
+ 51 113
+ 1824 5
= 1825 1
+ 1824 1
= 1827 1782
+ 502 1
+ 51 8
= 1829 1830
all 1831
spec 23 51 458
spec 1832 98 1833
spec 1828 1 1834
subst 1826 1771 1763 1780 1835
= 1748 13
= 207 1
+ 98 51
spec 1775 51 1776
+ 113 51
= 1 1841
= 1841 1
+ 98 0
s 1844
+ 113 0
s 1846
= 1847 170
add0 98
law 1849
refl 1845
law 1851
subst 1848 1844 98 1850 1852
addS 98 0
law 1854
subst 1843 1845 230 1853 1855
refl 1839
law 1857
subst 1842 1839 230 1856 1858
subst 1838 1839 1822 1840 1859
refl 231
law 1861
subst 1837 230 1822 1860 1862
subst 1749 1823 1763 1836 1863
subst 1749 1763 1764 1821 1864
subst 1757 170 5 1761 1865
subst 1749 121 17 1756 1866
mp 1709 1747 1867
intro 1868
mp 1746 458 1869
intro 1870
gen 1871
mp 173 1742 1872
intro 1873
dne 1874
mp 1712 458 1875
intro 1876
= 98 99
= 1 1844
+ 17 0
add0 17
law 1881
refl 1880
law 1883
subst 1879 1880 17 1882 1884
subst 1878 0 1 1696 1885
subst 786 25 5 458 1886
mp 37 458 1887
intro 1888
dne 1889
mp 1712 458 1890
intro 1891
mp 169 1877 1892
intro 1893
dne 1894
mp 1712 458 1895
intro 1896
gen 1897
mp 93 458 1898
intro 1899
dne 1900
intro 1901
intro 1902
gen 1903
gen 1904
mp 188 1741 1905
intro 1906
imp 163 80
= 8 145
imp 1909 80
all 1910
imp 1911 80
imp 1908 1912
all 1913
imp 183 1914
all 1915
imp 88 80
= 8 0
imp 1918 80
all 1919
imp 1920 80
imp 1917 1921
all 1922
ind 183
spec 88 1 458
mp 88 458 1925
intro 1926
dne 1927
intro 1928
gen 1929
mp 1923 1924 1930
= 25 230
imp 1932 80
all 1933
imp 1934 80
= 8 207
imp 1936 80
all 1937
imp 1938 80
spec 152 1 458
spec 151 17 1940
= 114 5
imp 1942 80
all 1943
imp 1944 80
imp 1945 80
imp 1946 1102
spec 1947 1 458
imp 1945 1054
spec 152 17 458
spec 1949 1 1950
mp 107 1951 458
subst 1018 170 5 1761 1952
mp 1712 458 1953
intro 1954
mp 1666 1948 1955
mp 1670 1941 1956
subst 1939 170 5 1761 1957
mp 1935 458 1958
intro 1959
gen 1960
mp 173 1742 1961
intro 1962
dne 1963
mp 1912 458 1964
intro 1965
= 8 230
imp 1967 80
all 1968
imp 1969 80
spec 88 6 458
subst 1970 0 1 1696 1971
mp 1912 458 1972
intro 1973
mp 169 1966 1974
intro 1975
dne 1976
intro 1977
gen 1978
intro 1979
gen 1980
mp 1916 1931 1981
mp 184 1907 1982
intro 1983
= 170 0
imp 1985 80
= 6 170
imp 1987 80
all 1988
imp 1989 80
imp 1986 1990
imp 175 1991
all 1992
= 0 0
imp 1994 80
= 0 170
imp 1996 80
all 1997
imp 1998 80
imp 1995 1999
ind 175
mp 1994 458 701
intro 2002
dne 2003
intro 2004
mp 2000 2001 2005
= 170 170
spec 1988 1 458
refl 170
law 2009
mp 2007 2008 2010
intro 2011
intro 2012
intro 2013
gen 2014
mp 1993 2006 2015
mp 176 1984 2016
intro 2017
mp 163 1724 458
spec 96 1 458
spec 95 5 2020
subst 1758 5 1 458 1760
mp 1662 2021 2022
mp 181 2019 2023
mp 1707 1708 2024
intro 2025
intro 2026
gen 2027
gen 2028
mp 167 2018 2029
intro 2030
nz 1
law 2032
+ 5 170
= 2034 1802
+ 1 6
= 2036 1800
= 6 0
imp 2037 2038
+ 1 145
= 2040 13
= 145 5
imp 2041 2042
all 2043
spec 46 170 458
spec 2044 0 2045
spec 2039 5 2046
+ 17 6
= 2048 1
+ 145 5
= 2050 1
= 1 1880
add0 5
law 2053
refl 1802
law 2055
subst 2052 1802 5 2054 2056
subst 2051 5 1802 2057 458
+ 51 13
= 1 2050
+ 51 17
+ 2061 5
= 2062 1
+ 51 18
= 2064 193
refl 1830
law 2066
subst 2065 8 13 545 2067
+ 2061 1
+ 51 25
= 2069 2070
spec 1832 5 1833
spec 2071 1 2072
subst 2063 1830 2059 2068 2073
= 2050 13
= 145 1
spec 543 51 544
+ 17 51
= 1 2078
= 2078 1
s 1880
= 2081 170
refl 1803
law 2083
subst 2082 1802 5 2054 2084
addS 5 0
law 2086
subst 2080 1803 6 2085 2087
refl 1797
law 2089
subst 2079 1797 6 2088 2090
subst 2076 1797 502 2077 2091
refl 7
law 2093
subst 2075 6 502 2092 2094
subst 2051 1829 2059 2074 2095
subst 2060 7 2059 2096 2094
+ 5 193
+ 17 502
= 2099 1
+ 17 193
= 2101 2070
spec 552 51 553
spec 2102 1 2103
subst 2100 1830 2059 2068 2104
= 2048 25
refl 2034
law 2107
subst 2106 170 193 1816 2108
subst 2049 2098 2059 2105 2109
subst 2049 2059 7 2097 2110
subst 2049 7 1802 2058 2111
mp 2035 2047 2112
mp 1985 2033 2113
mp 80 458 2114
intro 2115
gen 2116
mp 156 458 2117
intro 2118
dne 2119
intro 2120
gen 2121
mp 159 2031 2122
intro 2123
spec 1091 1 458
+ 230 5
= 2126 170
= 1 121
refl 25
law 2129
subst 2128 25 5 458 2130
subst 1758 5 25 2131 1760
= 2126 1
+ 51 42
s 25
s 121
= 1 2136
= 2136 1
+ 42 51
+ 5 98
+ 2140 51
= 2141 1
+ 1 2061
= 2098 1830
spec 34 1 458
spec 33 51 2145
spec 2144 17 2146
+ 1 2078
+ 5 1839
= 2149 8
= 99 1762
spec 15 17 458
spec 2151 51 2152
refl 2148
law 2154
subst 2150 2078 2061 2153 2155
+ 2140 1
= 2157 550
spec 22 17 475
spec 2158 51 2159
subst 2142 2148 2143 2156 2160
subst 2142 2143 2134 2147 2161
s 42
= 1 2141
+ 42 0
s 2165
+ 2140 0
s 2167
= 2168 170
add0 42
law 2170
refl 2166
law 2172
subst 2169 2165 42 2171 2173
addS 42 0
law 2175
subst 2142 2166 2163 2174 2176
refl 2139
law 2178
subst 2164 2139 2163 2177 2179
= 2136 170
spec 2151 1 2152
refl 2135
law 2183
subst 2181 25 42 2182 2184
subst 2138 2163 2139 2180 2185
subst 2138 2139 2134 2162 2186
subst 2137 2135 2134 2187 2184
+ 1822 5
= 2189 1
+ 51 121
= 2191 193
refl 2070
law 2193
subst 2192 25 42 2182 2194
= 1823 1771
spec 1832 17 1833
spec 2196 1 2197
subst 2190 2070 2134 2195 2198
= 2126 13
= 230 1
= 1 1839
= 1839 1
= 1845 170
refl 2081
law 2205
subst 2204 1880 17 1882 2206
addS 17 0
law 2208
subst 2203 2081 145 2207 2209
refl 2078
law 2211
subst 2202 2078 145 2210 2212
subst 2201 2078 2061 2153 2213
refl 146
law 2215
subst 2200 145 2061 2214 2216
subst 2133 2069 2134 2199 2217
subst 2133 2134 2135 2188 2218
subst 2127 25 5 2132 2219
mp 147 2125 2220
intro 2221
mp 1093 458 2222
intro 2223
gen 2224
mp 93 458 2225
intro 2226
dne 2227
intro 2228
gen 2229
gen 2230
mp 153 2124 2231
intro 2232
* 209 98
+ 2234 1
= 2235 132
imp 2236 80
all 2237
imp 2238 80
* 428 113
+ 2240 1
= 2241 2234
imp 2242 80
all 2243
imp 2244 80
* 5 98
+ 2246 591
+ 2234 2247
= 2248 132
spec 2243 2247 458
* 17 113
+ 2251 61
+ 2240 2252
= 2253 1260
+ 209 5
+ 428 17
= 1 2256
refl 2255
law 2258
subst 2257 2255 113 458 2259
subst 440 113 2255 2260 1227
* 2256 5
+ 2251 2262
+ 2240 2263
* 2256 1
= 2264 2265
= 1 1772
refl 99
law 2268
subst 2267 99 17 458 2269
subst 289 17 99 2270 1755
= 2264 1
* 98 209
+ 2246 2273
+ 1289 2274
+ 61 2275
* 2255 99
* 2256 1772
= 1 2278
= 2278 1
+ 5 209
* 2281 1762
+ 17 428
+ 5 113
* 2283 2284
= 2285 1
+ 61 2246
+ 1289 2273
+ 2287 2288
* 5 17
+ 2290 2251
* 5 428
* 113 428
+ 2292 2293
+ 2291 2294
= 2295 1
+ 2246 2288
+ 61 2297
+ 2251 2294
+ 2290 2299
+ 2290 1
= 2300 2301
+ 2292 1
+ 2251 2303
+ 2251 1
+ 2292 2305
= 2304 2306
+ 2273 8
+ 2273 1
+ 5 2309
= 2308 2310
all 2311
spec 34 2246 458
spec 2312 1289 2313
spec 2307 2273 2314
refl 2298
law 2316
subst 2302 2297 2275 2315 2317
+ 2291 1
+ 2290 2305
= 2319 2320
* 17 98
+ 2322 5
+ 2323 1
+ 2322 8
= 2324 2325
all 2326
spec 23 61 458
spec 2327 2246 2328
spec 2321 2288 2329
subst 2296 2298 2276 2318 2330
* 5 1762
* 209 1762
+ 2332 2333
* 17 2284
* 428 2284
+ 2335 2336
= 2337 1
+ 2287 2333
+ 2291 2336
= 2340 2319
= 2336 1
+ 631 2234
+ 832 2240
= 2344 1
+ 1289 2234
+ 2292 2240
= 2347 2303
* 428 1
* 1 428
= 2349 2350
spec 63 209 458
spec 2351 98 2352
refl 2346
law 2354
subst 2348 2234 2273 2353 2355
+ 1 2240
= 2344 2357
spec 2351 1 2352
refl 2343
law 2360
subst 2358 631 1289 2359 2361
subst 2345 2346 2288 2356 2362
* 428 8
+ 832 2349
= 2364 2365
* 648 8
* 648 1
+ 860 2368
= 2367 2369
all 2370
spec 71 209 458
spec 2371 1 2372
spec 2366 98 2373
subst 2342 2343 2288 2363 2374
refl 2339
law 2376
subst 2341 2333 2288 2375 2377
+ 1 2336
= 2337 2379
= 2335 1
+ 56 2246
+ 66 2251
+ 1 2251
= 2383 2384
= 67 731
spec 63 5 458
spec 2386 1 2387
refl 2382
law 2389
subst 2385 56 61 2388 2390
* 98 8
+ 134 295
= 2392 2393
all 2394
spec 71 5 458
spec 2395 1 2396
spec 69 98 2397
subst 2381 2382 2287 2391 2398
refl 2334
law 2400
subst 2380 2332 2287 2399 2401
subst 2338 2339 2289 2378 2402
* 2283 1
+ 67 2349
= 2404 2405
* 121 1
+ 295 56
= 2407 2408
all 2409
spec 77 5 458
spec 2410 209 2411
spec 2406 1762 2412
subst 2286 2334 2289 2403 2413
subst 2286 2289 2276 2331 2414
* 2281 99
* 2283 1772
= 2417 2404
refl 2416
law 2419
subst 2418 99 1762 1777 2420
* 1 1772
= 2278 2422
+ 1 428
= 1076 2424
spec 15 209 458
spec 2425 5 2426
refl 2277
law 2428
subst 2423 2255 2281 2427 2429
subst 2280 2416 2282 2421 2430
subst 2280 2282 2276 2415 2431
subst 2279 2277 2276 2432 2429
+ 1289 2246
+ 61 2434
+ 2273 2435
+ 2292 2251
+ 2290 2437
+ 2293 2438
= 2439 1
+ 2273 2434
+ 61 2441
+ 2293 2437
+ 2290 2443
= 2444 2301
= 2443 1
+ 2273 2246
+ 1289 2447
+ 2293 2251
+ 2292 2449
= 2450 2303
+ 2293 1
+ 1 2293
= 2452 2453
spec 15 2273 458
spec 2454 2246 2455
refl 2448
law 2457
subst 2451 2447 2274 2456 2458
+ 2293 2303
+ 2292 2452
= 2460 2461
* 209 648
+ 2463 8
+ 2463 1
+ 5 2465
= 2464 2466
all 2467
spec 34 2273 458
spec 2468 1289 2469
spec 2462 2246 2470
subst 2446 2448 2275 2459 2471
refl 2442
law 2473
subst 2445 2441 2275 2472 2474
+ 2293 2301
+ 2290 2452
= 2476 2477
spec 2468 61 2469
spec 2478 2434 2479
subst 2440 2442 2276 2475 2480
* 2255 1
+ 2246 2482
+ 2273 2483
+ 2293 2263
= 2485 2452
= 2263 1
+ 61 1289
+ 2246 2488
+ 2290 2292
+ 2251 2490
= 2491 1
+ 2246 1289
+ 61 2493
+ 2251 2292
+ 2290 2495
= 2496 2301
= 2305 2384
spec 15 2246 458
spec 2498 1289 2499
refl 2494
law 2501
subst 2497 2493 2434 2500 2502
+ 2251 2301
= 2504 2320
spec 2312 61 2313
spec 2505 1289 2506
subst 2492 2494 2435 2503 2507
= 2263 2305
= 2262 1
* 2281 1
* 2283 5
= 2512 1
+ 56 631
+ 66 832
= 2515 1
+ 61 631
+ 2290 832
= 2518 2301
refl 2517
law 2520
subst 2519 631 1289 2359 2521
+ 1 832
= 2515 2523
refl 2514
law 2525
subst 2524 56 61 2388 2526
subst 2516 2517 2488 2522 2527
spec 2406 1 2412
subst 2513 2514 2488 2528 2529
= 2262 61
refl 2482
law 2532
subst 2531 2255 2281 2427 2533
subst 2510 2511 2488 2530 2534
refl 2483
law 2536
subst 2509 2482 2488 2535 2537
subst 2487 2489 2435 2508 2538
refl 2484
law 2540
subst 2486 2483 2435 2539 2541
+ 1 2263
= 2264 2543
+ 2234 2483
refl 2545
law 2546
subst 2544 2234 2273 2353 2547
subst 2272 2484 2436 2542 2548
subst 2272 2436 2276 2481 2549
subst 2272 2276 2277 2433 2550
subst 2266 99 17 2271 2551
subst 2254 2255 113 2261 2552
mp 2249 2250 2553
intro 2554
mp 2245 458 2555
intro 2556
gen 2557
mp 102 458 2558
intro 2559
dne 2560
mp 2239 458 2561
intro 2562
gen 2563
mp 117 458 2564
intro 2565
dne 2566
intro 2567
intro 2568
gen 2569
gen 2570
gen 2571
gen 2572
mp 144 2233 2573
intro 2574
+ 209 98
+ 2576 1
= 2577 119
imp 2578 80
all 2579
imp 2580 80
+ 428 113
+ 2582 1
= 2583 2576
imp 2584 80
all 2585
imp 2586 80
+ 2576 8
= 2588 119
spec 2585 8 458
+ 2582 18
= 2591 1762
+ 2256 1
= 2591 2593
= 2591 1
+ 98 209
+ 5 2596
+ 1 2597
+ 2255 99
+ 2256 1772
= 1 2600
= 2600 1
+ 2281 1762
+ 2283 2284
= 2604 1
+ 1 2596
+ 5 2606
spec 32 2596 554
+ 209 1762
+ 5 2609
+ 428 2284
+ 17 2611
= 2612 25
= 2611 1
+ 1 2576
+ 5 2582
= 2616 8
spec 2425 98 2426
refl 2615
law 2619
subst 2617 2576 2596 2618 2620
+ 428 8
+ 5 1076
= 2622 2623
+ 648 8
+ 648 1
+ 5 2626
= 2625 2627
all 2628
spec 34 209 458
spec 2629 1 2630
spec 2624 98 2631
subst 2614 2615 2606 2621 2632
refl 2610
law 2634
subst 2613 2609 2606 2633 2635
+ 2283 1
+ 17 1076
= 2637 2638
+ 121 1
= 2640 549
all 2641
spec 23 5 458
spec 2642 209 2643
spec 2639 1762 2644
subst 2605 2610 2607 2636 2645
subst 2605 2607 2598 2608 2646
+ 2281 99
+ 2283 1772
= 2649 2637
refl 2648
law 2651
subst 2650 99 1762 1777 2652
+ 1 1772
= 2600 2654
refl 2599
law 2656
subst 2655 2255 2281 2427 2657
subst 2602 2648 2603 2653 2658
subst 2602 2603 2598 2647 2659
subst 2601 2599 2598 2660 2657
+ 2596 13
+ 113 428
+ 5 17
+ 2663 2664
= 2665 1
+ 1 2281
+ 98 2667
+ 5 2283
+ 113 2669
= 2670 1
+ 98 2281
+ 1 2672
+ 113 2283
+ 5 2674
= 2675 8
+ 113 25
+ 17 114
= 2677 2678
spec 1787 5 1788
spec 2679 209 2680
refl 2673
law 2682
subst 2676 2672 2597 2681 2683
+ 113 8
+ 5 114
= 2685 2686
spec 1787 1 1788
spec 2687 2281 2688
subst 2671 2673 2598 2684 2689
+ 209 13
+ 98 2691
+ 428 2664
+ 113 2693
= 2694 114
= 2693 1
+ 1 2255
+ 5 2256
= 2698 8
refl 2697
law 2700
subst 2699 2255 2281 2427 2701
spec 2624 5 2631
subst 2696 2697 2667 2702 2703
refl 2692
law 2705
subst 2695 2691 2667 2704 2706
+ 2663 1
+ 113 1076
= 2708 2709
+ 2255 1
= 2711 1784
all 2712
spec 23 98 458
spec 2713 209 2714
spec 2710 13 2715
subst 2666 2692 2668 2707 2716
subst 2666 2668 2598 2690 2717
+ 2596 8
+ 2663 18
= 2720 2708
refl 2719
law 2722
subst 2721 8 13 545 2723
+ 1 18
= 2591 2725
refl 2588
law 2727
subst 2726 2576 2596 2618 2728
subst 2595 2719 2662 2724 2729
subst 2595 2662 2598 2718 2730
subst 2595 2598 2599 2661 2731
subst 2594 99 17 2271 2732
subst 2592 2255 113 2261 2733
mp 2589 2590 2734
intro 2735
mp 2587 458 2736
intro 2737
gen 2738
mp 102 458 2739
intro 2740
dne 2741
mp 2581 458 2742
intro 2743
gen 2744
mp 117 458 2745
intro 2746
dne 2747
intro 2748
intro 2749
gen 2750
gen 2751
gen 2752
gen 2753
mp 131 2575 2754
intro 2755
= 114 17
imp 2757 80
all 2758
imp 2759 80
= 2685 17
spec 1073 8 458
+ 209 18
= 2763 1
= 2763 13
+ 209 17
= 1 2766
refl 1772
law 2768
subst 2767 1772 98 458 2769
refl 98
law 2771
subst 411 98 1772 2770 2772
+ 1 2284
+ 1772 1
+ 2766 5
= 1 2776
= 2776 1
+ 2284 1
+ 17 209
+ 2780 5
= 2781 1
+ 5 1213
spec 32 113 554
+ 17 2255
= 2785 25
= 1071 1216
spec 15 113 458
spec 2787 1 2788
refl 2686
law 2790
subst 2786 114 1213 2789 2791
+ 2780 1
+ 17 1071
= 2793 2794
spec 2642 113 2643
spec 2795 1 2796
subst 2782 2686 2783 2792 2797
subst 2782 2783 2774 2784 2798
= 2776 13
spec 2787 5 2788
refl 2775
law 2802
subst 2800 1772 2284 2801 2803
subst 2778 2779 2774 2799 2804
subst 2777 2775 2774 2805 2803
+ 113 13
+ 209 2664
= 2808 1
+ 5 2766
= 2810 8
refl 2654
law 2812
subst 2811 1772 2284 2801 2813
all 2624
spec 34 113 458
spec 2815 1 2816
spec 1786 5 2817
subst 2809 2654 2774 2814 2818
= 2763 1071
refl 2685
law 2821
subst 2820 8 13 545 2822
subst 2764 2807 2774 2819 2823
subst 2764 2774 2775 2806 2824
subst 2765 1772 98 2773 2825
subst 2764 99 17 2271 2826
mp 2761 2762 2827
intro 2828
mp 1075 458 2829
intro 2830
gen 2831
mp 102 458 2832
intro 2833
dne 2834
mp 2760 458 2835
intro 2836
gen 2837
mp 102 458 2838
intro 2839
dne 2840
intro 2841
intro 2842
gen 2843
gen 2844
gen 2845
mp 112 2756 2846
intro 2847
= 1802 1
spec 92 0 458
= 1880 1
subst 2851 5 1 458 2054
mp 2849 2850 2852
intro 2853
intro 2854
gen 2855
gen 2856
mp 97 2848 2857
intro 2858
spec 86 1 458
mp 3 2860 726
intro 2861
gen 2862
mp 89 2859 2863
intro 2864
= 1800 1
spec 81 0 458
mp 2866 2867 1806
intro 2868
gen 2869
mp 84 2865 2870
intro 2871
+ 98 17
* 2873 5
= 2874 1
* 1 18
* 5 2873
= 2877 1
+ 731 61
+ 2246 2290
= 2880 1
+ 67 61
+ 134 2290
+ 134 1
= 2883 2884
spec 63 1 458
spec 62 5 2886
refl 2882
law 2888
subst 2885 61 56 2887 2889
+ 1 2290
= 2880 2891
spec 62 17 2886
refl 2879
law 2894
subst 2892 731 67 2893 2895
subst 2881 2882 74 2890 2896
* 5 99
+ 2246 56
= 2898 2899
spec 71 1 458
spec 70 17 2901
spec 2900 5 2902
subst 2878 2879 74 2897 2903
* 2873 1
* 1 2873
= 2905 2906
spec 63 18 458
spec 2907 1 2908
subst 2875 2876 74 2904 2909
gen 2910
gen 2911
gen 2912
mp 78 2872 2913
intro 2914
* 17 2034
* 17 170
+ 66 2917
= 2916 2918
imp 69 2919
all 2920
* 5 1800
* 5 0
+ 56 2923
= 2922 2924
ind 69
* 17 1802
= 2927 1
= 66 1
+ 56 0
+ 66 0
= 2931 308
* 17 0
= 1 2933
mul0 5
law 2935
refl 2923
law 2937
subst 2934 2923 0 2936 2938
refl 2930
law 2940
subst 2932 0 2923 2939 2941
= 1 2931
add0 56
law 2944
subst 2943 2930 56 2945 2941
subst 2929 2930 2924 2942 2946
= 2927 67
refl 2922
law 2949
subst 2948 1800 1 1806 2950
subst 2928 56 2924 2947 2951
mp 2925 2926 2952
* 98 2048
= 2954 1
* 17 9
s 18
* 98 2957
= 2958 1
+ 65 17
* 98 18
+ 2961 98
= 2962 1
+ 68 17
+ 276 134
+ 2965 98
= 2966 1
+ 67 17
+ 66 2968
+ 134 98
+ 276 2970
= 2971 277
* 98 6
= 1 2973
mulS 17 1
law 2975
refl 2917
law 2977
subst 2974 2917 2968 2976 2978
refl 2969
law 2980
subst 2972 2968 2917 2979 2981
+ 2965 1
+ 276 2884
= 2983 2984
+ 793 1
+ 236 8
= 2986 2987
all 2988
spec 23 66 458
spec 2989 67 2990
spec 2985 17 2991
subst 2967 2969 2918 2982 2992
= 2962 1762
refl 2960
law 2995
subst 2994 65 68 458 2996
subst 2963 2964 2918 2993 2997
mulS 17 8
law 2999
subst 2959 2960 2918 2998 3000
= 2954 295
addS 5 1
law 3003
refl 2916
law 3005
subst 3002 2034 9 3004 3006
subst 2955 2956 2918 3001 3007
intro 3008
gen 3009
mp 2921 2953 3010
gen 3011
gen 3012
mp 72 2915 3013
intro 3014
* 5 170
* 170 5
= 3016 3017
imp 62 3018
all 3019
* 1 0
= 3021 48
ind 62
= 2923 1
= 1 729
spec 49 1 458
refl 48
law 3027
subst 3025 48 0 3026 3028
mul0 1
law 3030
subst 3024 0 48 3029 3031
mp 3022 3023 3032
* 17 6
= 3034 1
+ 56 5
+ 66 17
= 3037 1
+ 61 5
* 6 17
= 1 3040
spec 59 1 458
spec 58 5 3042
refl 3017
law 3044
subst 3041 3017 3039 3043 3045
= 3037 42
refl 3036
law 3048
subst 3047 56 61 458 3049
subst 3038 3039 3017 3046 3050
mulS 5 1
law 3052
subst 3035 3036 3017 3051 3053
intro 3054
gen 3055
mp 3020 3033 3056
gen 3057
mp 64 3015 3058
intro 3059
* 6 170
+ 3016 170
= 3061 3062
imp 58 3063
all 3064
* 170 0
+ 3021 0
= 3066 3067
ind 58
* 6 0
= 3070 1
+ 2923 0
= 1 3072
add0 3021
law 3074
refl 3067
law 3076
subst 3073 3067 3021 3075 3077
= 1 2923
refl 3021
law 3080
subst 3079 3021 0 3031 3081
subst 692 3021 3067 3078 3082
mul0 170
law 3084
subst 3071 0 3067 3083 3085
mp 3068 3069 3086
* 145 6
= 3088 1
+ 55 6
+ 1110 145
= 3091 1
+ 57 6
+ 66 5
+ 3094 145
= 3095 1
+ 57 5
s 3097
+ 3094 17
s 3099
= 3100 1
+ 3036 1
s 3102
+ 3037 5
s 3104
= 3105 1
+ 3036 170
+ 3037 6
= 3108 2036
= 1 3034
refl 3016
law 3111
subst 3110 3016 3036 3053 3112
refl 3107
law 3114
subst 3109 3036 3016 3113 3115
= 1 3108
addS 3036 1
law 3118
subst 3117 3107 3103 3119 3115
subst 3106 3107 3062 3116 3120
= 3100 170
+ 3094 1
+ 308 5
= 3123 3124
+ 717 1
+ 277 5
= 3126 3127
all 3128
spec 29 56 458
spec 3129 1 3130
spec 3125 5 3131
refl 3098
law 3133
subst 3122 3097 3102 3132 3134
subst 3101 3103 3062 3121 3135
addS 57 5
law 3137
subst 3096 3098 3062 3136 3138
= 3091 2040
refl 3090
law 3141
subst 3140 55 57 458 3142
subst 3092 3093 3062 3139 3143
mulS 6 1
law 3145
subst 3089 3090 3062 3144 3146
intro 3147
gen 3148
mp 3065 3087 3149
gen 3150
mp 60 3060 3151
intro 3152
* 51 170
= 3154 170
imp 53 3155
all 3156
* 51 0
= 3158 0
ind 53
mul0 51
law 3161
mp 3159 3160 3162
* 51 6
= 3164 1
+ 52 51
+ 485 51
= 3167 1
+ 52 0
s 3169
+ 485 0
s 3171
= 3172 1
s 52
s 485
= 3175 170
refl 3174
law 3177
subst 3176 52 1 458 3178
= 3172 170
add0 52
law 3181
refl 3170
law 3183
subst 3180 3169 52 3182 3184
subst 3173 3174 170 3179 3185
addS 52 0
law 3187
subst 3168 3170 170 3186 3188
mulS 51 1
law 3190
subst 3165 3166 170 3189 3191
intro 3192
gen 3193
mp 3157 3163 3194
mp 54 3153 3195
intro 3196
* 0 170
= 3198 0
imp 49 3199
all 3200
* 0 0
= 3202 0
ind 49
mul0 0
law 3205
mp 3203 3204 3206
* 0 6
= 3208 1
+ 48 0
+ 729 0
= 3211 1
add0 48
law 3213
subst 3212 48 0 458 3214
mulS 0 1
law 3216
subst 3209 3210 0 3215 3217
intro 3218
gen 3219
mp 3201 3207 3220
mp 50 3197 3221
intro 3222
= 99 25
= 98 17
imp 3224 3225
= 114 8
imp 3227 813
all 3228
spec 40 17 458
spec 3229 5 3230
spec 3226 1 3231
= 121 1
= 2140 1
spec 14 5 1795
subst 3234 13 8 3235 458
subst 3233 42 8 3236 2182
mp 36 3232 3237
intro 3238
gen 3239
gen 3240
gen 3241
mp 47 3223 3242
intro 3243
+ 17 170
= 3245 2034
imp 3246 37
imp 38 3247
all 3248
= 1802 1800
imp 3250 90
ind 38
subst 2851 1800 1 1806 458
subst 253 1802 1 3253 2057
intro 3254
mp 3251 3252 3255
= 2135 9
inj 25 8
law 3258
+ 98 6
= 3260 1
subst 3261 2034 9 3004 458
= 1 3260
addS 17 1
law 3264
refl 3245
law 3266
subst 3263 3245 2135 3265 3267
subst 2138 3245 9 3262 3268
mp 3257 3259 3269
mp 36 458 3270
intro 3271
intro 3272
gen 3273
mp 3249 3256 3274
gen 3275
gen 3276
mp 41 3244 3277
intro 3278
+ 98 18
= 3280 1
+ 2873 5
= 3282 1
+ 2664 1
+ 17 98
+ 3285 1
+ 17 99
= 3286 3287
spec 2642 17 2643
spec 3288 1 3289
= 3282 13
spec 2151 5 2152
refl 19
law 3293
subst 3291 18 2664 3292 3294
subst 3283 3284 31 3290 3295
= 1 3282
+ 2873 1
+ 98 25
= 3298 3299
= 2775 2685
all 3301
spec 23 17 458
spec 3302 5 3303
spec 3300 1 3304
subst 3297 19 20 3305 3294
subst 3281 19 31 3296 3306
gen 3307
gen 3308
gen 3309
mp 35 3279 3310
intro 3311
+ 17 13
+ 121 17
= 1 3314
spec 3302 1 3303
spec 2641 5 3316
refl 26
law 3318
subst 3315 26 3313 3317 3319
= 3280 99
refl 20
law 3322
subst 3321 8 13 545 3323
subst 3281 3313 26 3320 3324
subst 3283 20 26 3325 3305
gen 3326
gen 3327
gen 3328
mp 30 3312 3329
intro 3330
+ 18 170
+ 17 2034
= 3332 3333
imp 21 3334
all 3335
+ 8 0
+ 5 1800
= 3337 3338
ind 21
+ 18 0
= 3341 1
= 18 25
= 1 1802
refl 1800
law 3345
subst 3344 1800 1 1806 3346
refl 8
law 3348
subst 3343 1 1800 3347 3349
add0 8
law 3351
subst 3342 8 3338 3350 3352
mp 3339 3340 3353
+ 2873 6
= 3355 1
s 19
s 3282
= 3358 1
s 20
s 3280
= 3361 1
+ 17 9
+ 98 2957
= 3364 99
= 1 2048
subst 3366 2034 9 3004 2108
refl 3363
law 3368
subst 3365 9 2034 3367 3369
= 1 3364
addS 17 8
law 3372
subst 3371 3363 3360 3373 3369
subst 3362 3363 3333 3370 3374
= 3358 170
refl 3357
law 3377
subst 3376 19 20 458 3378
subst 3359 3360 3333 3375 3379
addS 18 1
law 3381
subst 3356 3357 3333 3380 3382
intro 3383
gen 3384
mp 3336 3354 3385
gen 3386
gen 3387
mp 24 3331 3388
intro 3389
+ 170 5
= 2034 3391
imp 14 3392
all 3393
= 1800 2
ind 14
+ 0 5
= 1 3397
refl 2
law 3399
subst 3398 2 1 726 3400
subst 2849 1 2 3401 1806
mp 3395 3396 3402
= 2957 1
s 13
+ 6 17
= 1 3406
spec 11 1 458
spec 10 5 3408
refl 3391
law 3410
subst 3407 3391 3405 3409 3411
= 2957 170
refl 9
law 3414
subst 3413 8 13 458 3415
subst 3404 3405 3391 3412 3416
subst 2049 9 3391 3417 3004
intro 3418
gen 3419
mp 3394 3403 3420
gen 3421
mp 16 3390 3422
intro 3423
+ 6 170
s 2034
= 3425 3426
imp 10 3427
all 3428
+ 170 0
= 3430 1801
ind 10
+ 6 0
= 3433 1
subst 1987 1 1800 3347 2010
add0 170
law 3436
subst 3434 170 1801 3435 3437
mp 3431 3432 3438
+ 145 6
= 3440 1
s 7
s 2050
= 3443 1
s 9
s 2957
= 3446 170
refl 3445
law 3448
subst 3447 9 2034 3367 3449
= 3443 170
refl 3442
law 3452
subst 3451 7 9 458 3453
subst 3444 3445 3426 3450 3454
addS 6 1
law 3456
subst 3441 3442 3426 3455 3457
intro 3458
gen 3459
mp 3429 3439 3460
gen 3461
mp 12 3424 3462
intro 3463
+ 0 170
= 3465 170
imp 3 3466
all 3467
+ 0 0
= 3469 0
ind 3
add0 0
law 3472
mp 3470 3471 3473
+ 0 6
= 3475 1
s 2
s 3397
= 3478 170
refl 3477
law 3480
subst 3479 2 1 458 3481
addS 0 1
law 3483
subst 3476 3477 170 3482 3484
intro 3485
gen 3486
mp 3468 3474 3487
mp 4 3464 3488"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 + ((Nat.succ (Nat.succ 0)) * n2)) = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n3) = n0))))) → ((n1 + ((Nat.succ (Nat.succ 0)) * n2)) = n0)))))) :=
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
