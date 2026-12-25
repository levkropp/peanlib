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
imp 13 6
= 0 3
= 1 4
imp 15 16
imp 14 17
imp 17 14
imp 19 6
imp 18 20
imp 21 6
imp 9 22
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
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 151 5
imp 165 80
all 166
imp 167 80
imp 95 80
imp 168 169
all 170
all 171
= 1 0
imp 173 80
s 1
= 5 175
imp 176 80
all 177
imp 178 80
imp 174 179
all 180
imp 169 168
imp 99 182
all 183
all 184
= 8 17
imp 186 80
all 187
imp 188 80
imp 189 95
imp 99 190
all 191
all 192
+ 51 1
= 194 6
imp 195 80
all 196
imp 197 80
all 198
= 8 0
imp 200 80
all 201
imp 202 80
imp 203 173
all 204
= 5 0
= 1 51
imp 206 207
s 51
* 209 5
+ 210 1
= 211 0
imp 212 80
imp 208 213
imp 213 208
hyp
= 194 5
imp 217 80
all 218
imp 219 80
= 8 51
imp 221 80
all 222
imp 223 80
spec 192 1 216
spec 191 51 225
mp 224 226 216
= 0 1
imp 228 80
imp 229 220
imp 88 230
spec 184 0 216
spec 231 1 232
spec 88 1 216
mp 88 233 234
* 209 17
+ 236 1
= 237 0
= 1 5
refl 1
law 240
subst 239 1 0 216 241
* 209 1
+ 243 0
= 244 0
= 1 17
refl 5
law 247
subst 246 5 0 216 248
* 209 0
+ 250 0
= 251 1
+ 0 0
add0 0
law 254
+ 1 0
= 251 256
= 250 1
+ 51 51
* 259 0
mul0 259
law 261
* 1 0
= 250 263
= 1 259
= 259 1
+ 51 0
s 267
= 268 175
add0 51
law 270
refl 268
law 272
subst 269 267 51 271 273
addS 51 0
law 275
subst 266 268 209 274 276
refl 259
law 278
subst 265 259 209 277 279
refl 250
law 281
subst 264 209 259 280 282
subst 258 260 0 262 283
refl 251
law 285
subst 257 250 0 284 286
subst 252 253 0 255 287
subst 245 0 5 249 288
subst 238 0 1 242 289
mp 212 216 290
intro 291
refl 0
law 293
subst 173 0 1 216 294
mp 173 292 295
intro 296
mp 229 235 297
mp 220 227 298
intro 299
intro 300
mp 215 216 301
= 0 51
= 194 51
imp 304 80
all 305
imp 306 80
imp 220 229
spec 171 0 216
spec 308 51 309
spec 198 0 216
mp 307 310 311
spec 204 1 216
+ 0 5
+ 314 1
+ 236 5
= 315 316
imp 317 80
all 318
imp 319 80
= 8 314
imp 321 80
all 322
imp 323 80
+ 0 17
= 25 325
imp 326 80
all 327
imp 328 80
+ 325 1
= 330 5
imp 331 80
all 332
imp 333 80
imp 334 99
imp 329 335
spec 116 1 216
spec 115 2 337
spec 336 211 338
= 1 2
spec 101 1 216
spec 100 2 341
= 1 314
spec 3 1 216
refl 2
law 345
subst 343 2 1 344 346
mp 340 342 347
mp 324 339 348
+ 316 1
= 350 316
imp 351 80
all 352
imp 353 80
* 209 103
+ 355 17
= 330 356
imp 357 80
all 358
imp 359 80
+ 356 1
= 361 5
imp 362 80
all 363
imp 364 80
imp 365 334
imp 360 366
+ 0 103
+ 368 1
= 369 17
imp 370 80
all 371
imp 372 80
= 369 5
imp 374 80
all 375
imp 376 80
imp 99 377
imp 373 378
all 379
spec 116 2 216
spec 380 211 381
spec 367 211 382
= 2 236
imp 384 80
all 385
imp 386 80
= 2 355
imp 388 80
all 389
imp 390 80
+ 355 5
= 330 392
imp 393 80
all 394
imp 395 80
imp 99 396
imp 391 397
* 209 118
= 2 399
imp 400 80
all 401
imp 402 80
+ 399 5
= 330 404
imp 405 80
all 406
imp 407 80
imp 99 408
imp 403 409
all 410
= 2 103
imp 412 80
all 413
imp 414 80
= 330 126
imp 416 80
all 417
imp 418 80
imp 99 419
imp 415 420
all 421
all 422
spec 135 0 216
spec 423 210 424
spec 411 1 425
spec 398 1 426
spec 88 210 216
mp 387 427 428
spec 83 1 216
mp 83 429 430
mp 320 383 431
= 211 211
= 316 1
imp 434 365
spec 101 211 216
spec 435 211 436
refl 211
law 438
mp 433 437 439
mp 354 432 440
mp 320 349 441
subst 99 211 0 216 442
mp 203 313 443
subst 239 1 0 444 241
subst 228 1 51 216 445
mp 303 312 446
intro 447
= 25 0
imp 449 80
all 450
imp 451 80
spec 204 5 216
* 51 17
+ 454 0
+ 455 1
= 456 316
imp 457 80
all 458
imp 459 80
= 25 455
imp 461 80
all 462
imp 463 80
* 51 103
+ 465 0
= 104 466
imp 467 80
all 468
imp 469 80
+ 466 1
= 471 5
imp 472 80
all 473
imp 474 80
imp 475 112
imp 470 476
= 119 17
imp 478 80
all 479
imp 480 80
= 119 5
imp 482 80
all 483
imp 484 80
imp 99 485
imp 481 486
all 487
* 51 5
+ 489 0
spec 116 5 216
spec 488 490 491
spec 477 211 492
= 5 490
= 17 1
imp 495 112
spec 101 5 216
spec 496 490 497
= 1 455
= 455 1
+ 5 0
add0 5
law 502
= 455 256
spec 53 5 216
refl 490
law 506
subst 504 489 5 505 507
subst 500 501 5 503 508
subst 499 490 5 509 507
mp 494 498 510
mp 464 493 511
= 471 356
imp 513 80
all 514
imp 515 80
imp 365 475
imp 516 517
* 51 118
+ 519 0
+ 520 1
= 521 17
imp 522 80
all 523
imp 524 80
= 521 5
imp 526 80
all 527
imp 528 80
imp 99 529
imp 525 530
all 531
spec 116 490 216
spec 532 211 533
spec 518 211 534
+ 454 1
= 536 236
imp 537 80
all 538
imp 539 80
+ 465 1
= 541 355
imp 542 80
all 543
imp 544 80
= 471 392
imp 546 80
all 547
imp 548 80
imp 88 549
imp 545 550
+ 519 1
= 552 399
imp 553 80
all 554
imp 555 80
+ 519 17
+ 557 1
= 558 404
imp 559 80
all 560
imp 561 80
imp 99 562
imp 556 563
all 564
v n5
* 51 566
+ 567 1
= 568 103
imp 569 80
all 570
imp 571 80
+ 567 17
+ 573 1
= 574 126
imp 575 80
all 576
imp 577 80
imp 99 578
imp 572 579
all 580
all 581
spec 135 489 216
spec 582 210 583
spec 565 0 584
spec 551 1 585
= 25 17
imp 587 80
all 588
imp 589 80
= 194 209
imp 591 80
all 592
imp 593 80
= 541 210
imp 595 80
all 596
imp 597 80
imp 112 598
imp 594 599
= 536 210
imp 601 80
all 602
imp 603 80
imp 99 604
imp 594 605
all 606
= 194 103
imp 608 80
all 609
imp 610 80
= 536 139
imp 612 80
all 613
imp 614 80
imp 99 615
imp 611 616
all 617
all 618
spec 148 51 216
spec 619 209 620
spec 607 5 621
spec 600 5 622
+ 209 1
= 624 209
imp 625 80
all 626
imp 627 80
= 624 5
imp 629 80
all 630
imp 631 80
imp 632 220
imp 594 633
= 194 17
imp 635 80
all 636
imp 637 80
imp 99 220
imp 638 639
all 640
spec 116 51 216
spec 641 209 642
spec 634 209 643
spec 93 51 216
mp 594 644 645
spec 83 209 216
mp 628 646 647
mp 594 623 648
spec 83 5 216
mp 590 649 650
mp 540 586 651
mp 88 652 234
mp 460 535 653
mp 354 654 440
mp 460 512 655
subst 112 211 0 216 656
mp 452 453 657
mp 206 216 658
mp 207 448 659
intro 660
intro 661
mp 214 302 662
intro 663
intro 664
gen 665
gen 666
intro 667
spec 191 0 225
mp 203 669 216
mp 88 670 234
intro 671
gen 672
mp 205 668 673
intro 674
imp 88 198
spec 157 0 216
spec 676 1 677
mp 88 678 234
gen 679
mp 199 675 680
intro 681
= 151 17
imp 683 80
all 684
imp 685 80
spec 163 5 216
s 103
+ 688 1
= 689 17
imp 690 80
all 691
imp 692 80
= 689 5
imp 694 80
all 695
imp 696 80
imp 99 697
imp 693 698
s 118
+ 700 1
= 701 17
imp 702 80
all 703
imp 704 80
= 701 5
imp 706 80
all 707
imp 708 80
imp 99 709
imp 705 710
all 711
spec 116 6 216
spec 712 1 713
spec 699 5 714
imp 495 80
imp 716 697
imp 112 717
spec 184 5 216
spec 718 1 719
mp 99 720 216
mp 169 721 216
mp 168 715 722
mp 189 723 216
mp 686 687 724
intro 725
dne 726
intro 727
intro 728
gen 729
gen 730
mp 193 682 731
intro 732
spec 180 1 216
mp 174 734 216
= 701 103
imp 736 80
all 737
imp 738 80
spec 737 1 216
+ 700 5
= 741 1
= 1 103
= 1 124
refl 126
law 745
subst 744 126 17 216 746
refl 17
law 748
subst 743 17 126 747 749
= 741 119
subst 246 5 175 216 248
+ 1 103
+ 51 753
+ 103 175
+ 118 6
= 1 756
= 756 1
+ 103 194
+ 51 5
+ 118 760
= 761 1
+ 51 104
+ 118 5
+ 51 764
= 765 194
+ 1 118
= 119 767
spec 15 103 216
spec 768 1 769
refl 763
law 771
subst 766 104 753 770 772
+ 118 194
+ 51 119
= 774 775
+ 566 8
+ 566 1
+ 5 778
= 777 779
all 780
spec 34 103 216
spec 781 51 782
spec 776 1 783
subst 762 763 754 773 784
= 756 119
= 6 1
+ 1 51
spec 15 1 216
spec 14 51 789
+ 5 51
= 1 791
= 791 1
s 256
s 501
= 795 175
add0 1
law 797
refl 794
law 799
subst 796 256 1 798 800
addS 1 0
law 802
subst 793 794 175 801 803
refl 788
law 805
subst 792 788 175 804 806
subst 787 788 194 790 807
refl 755
law 809
subst 786 175 194 808 810
subst 758 759 754 785 811
subst 757 755 754 812 810
+ 51 103
+ 814 1
+ 51 118
+ 816 5
= 817 1
+ 816 1
= 819 775
+ 760 1
+ 51 8
= 821 822
all 823
spec 23 51 216
spec 824 103 825
spec 820 1 826
subst 818 763 754 773 827
= 741 13
= 700 1
+ 103 51
spec 768 51 769
+ 118 51
= 1 833
= 833 1
+ 103 0
s 836
+ 118 0
s 838
= 839 175
add0 103
law 841
refl 837
law 843
subst 840 836 103 842 844
addS 103 0
law 846
subst 835 837 688 845 847
refl 831
law 849
subst 834 831 688 848 850
subst 830 831 814 832 851
refl 689
law 853
subst 829 688 814 852 854
subst 742 815 754 828 855
subst 742 754 755 813 856
subst 751 175 5 752 857
subst 742 126 17 750 858
mp 690 740 859
intro 860
mp 739 216 861
intro 862
gen 863
mp 178 735 864
intro 865
dne 866
mp 693 216 867
intro 868
= 103 1
= 103 104
= 1 836
+ 17 0
add0 17
law 874
refl 873
law 876
subst 872 873 17 875 877
subst 871 0 1 242 878
subst 870 25 5 216 879
mp 37 216 880
intro 881
dne 882
mp 693 216 883
intro 884
mp 174 869 885
intro 886
dne 887
mp 693 216 888
intro 889
gen 890
mp 98 216 891
intro 892
dne 893
intro 894
intro 895
gen 896
gen 897
mp 185 733 898
intro 899
= 175 0
imp 901 80
= 6 175
imp 903 80
all 904
imp 905 80
imp 902 906
imp 180 907
all 908
= 0 0
imp 910 80
= 0 175
imp 912 80
all 913
imp 914 80
imp 911 915
ind 180
mp 910 216 294
intro 918
dne 919
intro 920
mp 916 917 921
= 175 175
spec 904 1 216
refl 175
law 925
mp 923 924 926
intro 927
intro 928
intro 929
gen 930
mp 909 922 931
mp 181 900 932
intro 933
mp 168 715 216
spec 100 5 341
subst 246 5 1 216 248
mp 239 936 937
mp 189 935 938
mp 686 687 939
intro 940
intro 941
gen 942
gen 943
mp 172 934 944
intro 945
nz 1
law 947
+ 5 175
= 949 501
+ 1 6
= 951 256
= 6 0
imp 952 953
+ 1 150
= 955 13
= 150 5
imp 956 957
all 958
spec 46 175 216
spec 959 0 960
spec 954 5 961
+ 17 6
= 963 1
+ 150 5
= 965 1
= 1 873
refl 501
law 968
subst 967 501 5 503 969
subst 966 5 501 970 216
+ 51 13
= 1 965
+ 51 17
+ 974 5
= 975 1
+ 51 18
= 977 194
= 25 42
spec 15 5 216
spec 979 1 980
refl 822
law 982
subst 978 8 13 981 983
+ 974 1
+ 51 25
= 985 986
spec 824 5 825
spec 987 1 988
subst 976 822 972 984 989
= 965 13
= 150 1
spec 979 51 980
+ 17 51
= 1 994
= 994 1
s 873
= 997 175
refl 795
law 999
subst 998 501 5 503 1000
addS 5 0
law 1002
subst 996 795 6 1001 1003
refl 791
law 1005
subst 995 791 6 1004 1006
subst 992 791 760 993 1007
refl 7
law 1009
subst 991 6 760 1008 1010
subst 966 821 972 990 1011
subst 973 7 972 1012 1010
+ 5 194
+ 17 760
= 1015 1
+ 17 194
= 1017 986
+ 103 8
+ 5 104
= 1019 1020
all 1021
spec 34 5 216
spec 1022 51 1023
spec 1018 1 1024
subst 1016 822 972 984 1025
= 963 25
refl 949
law 1028
subst 1027 175 194 808 1029
subst 964 1014 972 1026 1030
subst 964 972 7 1013 1031
subst 964 7 501 971 1032
mp 950 962 1033
mp 901 948 1034
mp 80 216 1035
intro 1036
gen 1037
mp 161 216 1038
intro 1039
dne 1040
intro 1041
gen 1042
mp 164 946 1043
intro 1044
= 689 150
imp 1046 80
all 1047
imp 1048 80
spec 1047 1 216
+ 688 5
= 1051 175
= 1 126
refl 25
law 1054
subst 1053 25 5 216 1055
subst 246 5 25 1056 248
= 1051 1
+ 51 42
s 25
s 126
= 1 1061
= 1061 1
+ 42 51
+ 5 103
+ 1065 51
= 1066 1
+ 1 974
= 1014 822
spec 34 1 216
spec 33 51 1070
spec 1069 17 1071
+ 1 994
+ 5 831
= 1074 8
= 104 753
spec 15 17 216
spec 1076 51 1077
refl 1073
law 1079
subst 1075 994 974 1078 1080
+ 1065 1
= 1082 1020
spec 23 1 216
spec 22 17 1084
spec 1083 51 1085
subst 1067 1073 1068 1081 1086
subst 1067 1068 1059 1072 1087
s 42
= 1 1066
+ 42 0
s 1091
+ 1065 0
s 1093
= 1094 175
add0 42
law 1096
refl 1092
law 1098
subst 1095 1091 42 1097 1099
addS 42 0
law 1101
subst 1067 1092 1089 1100 1102
refl 1064
law 1104
subst 1090 1064 1089 1103 1105
= 1061 175
spec 1076 1 1077
refl 1060
law 1109
subst 1107 25 42 1108 1110
subst 1063 1089 1064 1106 1111
subst 1063 1064 1059 1088 1112
subst 1062 1060 1059 1113 1110
+ 814 5
= 1115 1
+ 51 126
= 1117 194
refl 986
law 1119
subst 1118 25 42 1108 1120
= 815 763
spec 824 17 825
spec 1122 1 1123
subst 1116 986 1059 1121 1124
= 1051 13
= 688 1
= 1 831
= 831 1
= 837 175
refl 997
law 1131
subst 1130 873 17 875 1132
addS 17 0
law 1134
subst 1129 997 150 1133 1135
refl 994
law 1137
subst 1128 994 150 1136 1138
subst 1127 994 974 1078 1139
refl 151
law 1141
subst 1126 150 974 1140 1142
subst 1058 985 1059 1125 1143
subst 1058 1059 1060 1114 1144
subst 1052 25 5 1057 1145
mp 152 1050 1146
intro 1147
mp 1049 216 1148
intro 1149
gen 1150
mp 98 216 1151
intro 1152
dne 1153
intro 1154
gen 1155
gen 1156
mp 158 1045 1157
intro 1158
* 566 103
+ 1160 1
= 1161 137
imp 1162 80
all 1163
imp 1164 80
v n6
* 1166 118
+ 1167 1
= 1168 1160
imp 1169 80
all 1170
imp 1171 80
* 5 103
* 118 1
+ 1173 1174
+ 1160 1175
= 1176 137
spec 1170 1175 216
* 17 118
+ 1179 61
+ 1167 1180
* 1 103
= 1181 1182
+ 566 5
= 1 566
+ 1166 17
= 1 1186
refl 1184
law 1188
subst 1187 1184 118 216 1189
refl 118
law 1191
subst 1185 118 1184 1190 1192
* 1186 5
+ 1179 1194
+ 1167 1195
* 1186 1
= 1196 1197
= 1 764
refl 104
law 1200
subst 1199 104 17 216 1201
subst 743 17 104 1202 749
= 1196 1
* 1 566
* 103 566
+ 1173 1206
+ 1205 1207
+ 61 1208
* 1184 104
* 1186 764
= 1 1211
= 1211 1
+ 5 566
* 1214 753
+ 17 1166
+ 5 118
* 1216 1217
= 1218 1
+ 61 1173
+ 1205 1206
+ 1220 1221
* 5 17
+ 1223 1179
* 5 1166
* 118 1166
+ 1225 1226
+ 1224 1227
= 1228 1
+ 1173 1221
+ 61 1230
+ 1179 1227
+ 1223 1232
+ 1223 1
= 1233 1234
+ 1225 1
+ 1179 1236
+ 1179 1
+ 1225 1238
= 1237 1239
+ 1206 8
+ 1206 1
+ 5 1242
= 1241 1243
all 1244
spec 34 1173 216
spec 1245 1205 1246
spec 1240 1206 1247
refl 1231
law 1249
subst 1235 1230 1208 1248 1250
+ 1224 1
+ 1223 1238
= 1252 1253
* 17 103
+ 1255 5
+ 1256 1
+ 1255 8
= 1257 1258
all 1259
spec 23 61 216
spec 1260 1173 1261
spec 1254 1221 1262
subst 1229 1231 1209 1251 1263
* 5 753
* 566 753
+ 1265 1266
* 17 1217
* 1166 1217
+ 1268 1269
= 1270 1
+ 1220 1266
+ 1224 1269
= 1273 1252
= 1269 1
* 566 1
+ 1276 1160
* 1166 5
+ 1278 1167
= 1279 1
+ 1205 1160
+ 1225 1167
= 1282 1236
* 1166 1
* 1 1166
= 1284 1285
spec 63 566 216
spec 1286 103 1287
refl 1281
law 1289
subst 1283 1160 1206 1288 1290
+ 1 1167
= 1279 1292
spec 1286 1 1287
refl 1277
law 1295
subst 1293 1276 1205 1294 1296
subst 1280 1281 1221 1291 1297
* 1166 8
+ 1278 1284
= 1299 1300
v n7
* 1302 8
* 1302 5
* 1302 1
+ 1304 1305
= 1303 1306
all 1307
spec 71 566 216
spec 1308 1 1309
spec 1301 103 1310
subst 1275 1277 1221 1298 1311
refl 1272
law 1313
subst 1274 1266 1221 1312 1314
+ 1 1269
= 1270 1316
= 1268 1
+ 56 1173
+ 66 1179
+ 1 1179
= 1320 1321
* 1 17
= 67 1323
spec 63 5 216
spec 1324 1 1325
refl 1319
law 1327
subst 1322 56 61 1326 1328
* 103 8
* 103 1
+ 139 1331
= 1330 1332
all 1333
spec 71 5 216
spec 1334 1 1335
spec 69 103 1336
subst 1318 1319 1220 1329 1337
refl 1267
law 1339
subst 1317 1265 1220 1338 1340
subst 1271 1272 1222 1315 1341
* 1216 1
+ 67 1284
= 1343 1344
* 126 1
+ 1331 56
= 1346 1347
all 1348
spec 77 5 216
spec 1349 566 1350
spec 1345 753 1351
subst 1219 1267 1222 1342 1352
subst 1219 1222 1209 1264 1353
* 1214 104
* 1216 764
= 1356 1343
refl 1355
law 1358
subst 1357 104 753 770 1359
* 1 764
= 1211 1361
+ 1166 1
+ 1 1166
= 1363 1364
spec 15 566 216
spec 1365 5 1366
refl 1210
law 1368
subst 1362 1184 1214 1367 1369
subst 1213 1355 1215 1360 1370
subst 1213 1215 1209 1354 1371
subst 1212 1210 1209 1372 1369
+ 1205 1173
+ 61 1374
+ 1206 1375
+ 1225 1179
+ 1223 1377
+ 1226 1378
= 1379 1
+ 1206 1374
+ 61 1381
+ 1226 1377
+ 1223 1383
= 1384 1234
= 1383 1
+ 1206 1173
+ 1205 1387
+ 1226 1179
+ 1225 1389
= 1390 1236
+ 1226 1
+ 1 1226
= 1392 1393
spec 15 1206 216
spec 1394 1173 1395
refl 1388
law 1397
subst 1391 1387 1207 1396 1398
+ 1226 1236
+ 1225 1392
= 1400 1401
* 566 1302
+ 1403 8
+ 1403 1
+ 5 1405
= 1404 1406
all 1407
spec 34 1206 216
spec 1408 1205 1409
spec 1402 1173 1410
subst 1386 1388 1208 1399 1411
refl 1382
law 1413
subst 1385 1381 1208 1412 1414
+ 1226 1234
+ 1223 1392
= 1416 1417
spec 1408 61 1409
spec 1418 1374 1419
subst 1380 1382 1209 1415 1420
* 1184 1
+ 1173 1422
+ 1206 1423
+ 1226 1195
= 1425 1392
= 1195 1
+ 61 1205
+ 1173 1428
+ 1223 1225
+ 1179 1430
= 1431 1
+ 1173 1205
+ 61 1433
+ 1179 1225
+ 1223 1435
= 1436 1234
= 1238 1321
spec 15 1173 216
spec 1438 1205 1439
refl 1434
law 1441
subst 1437 1433 1374 1440 1442
+ 1179 1234
= 1444 1253
spec 1245 61 1246
spec 1445 1205 1446
subst 1432 1434 1375 1443 1447
= 1195 1238
= 1194 1
* 1214 1
* 1216 5
= 1452 1
+ 56 1276
+ 66 1278
= 1455 1
+ 61 1276
+ 1223 1278
= 1458 1234
refl 1457
law 1460
subst 1459 1276 1205 1294 1461
+ 1 1278
= 1455 1463
refl 1454
law 1465
subst 1464 56 61 1326 1466
subst 1456 1457 1428 1462 1467
spec 1345 1 1351
subst 1453 1454 1428 1468 1469
= 1194 61
refl 1422
law 1472
subst 1471 1184 1214 1367 1473
subst 1450 1451 1428 1470 1474
refl 1423
law 1476
subst 1449 1422 1428 1475 1477
subst 1427 1429 1375 1448 1478
refl 1424
law 1480
subst 1426 1423 1375 1479 1481
+ 1 1195
= 1196 1483
+ 1160 1423
refl 1485
law 1486
subst 1484 1160 1206 1288 1487
subst 1204 1424 1376 1482 1488
subst 1204 1376 1209 1421 1489
subst 1204 1209 1210 1373 1490
subst 1198 104 17 1203 1491
subst 1183 1184 118 1193 1492
mp 1177 1178 1493
intro 1494
mp 1172 216 1495
intro 1496
gen 1497
mp 107 216 1498
intro 1499
dne 1500
mp 1165 216 1501
intro 1502
gen 1503
mp 122 216 1504
intro 1505
dne 1506
intro 1507
intro 1508
gen 1509
gen 1510
gen 1511
gen 1512
mp 149 1159 1513
intro 1514
+ 566 103
+ 1516 1
= 1517 124
imp 1518 80
all 1519
imp 1520 80
+ 1166 118
+ 1522 1
= 1523 1516
imp 1524 80
all 1525
imp 1526 80
+ 1516 8
= 1528 124
spec 1525 8 216
+ 1522 18
= 1531 753
+ 1186 1
= 1531 1533
= 1531 1
+ 103 566
+ 5 1536
+ 1 1537
+ 1184 104
+ 1186 764
= 1 1540
= 1540 1
+ 1214 753
+ 1216 1217
= 1544 1
+ 1 1536
+ 5 1546
spec 1022 1 1023
spec 32 1536 1548
+ 566 753
+ 5 1550
+ 1166 1217
+ 17 1552
= 1553 25
= 1552 1
+ 1 1516
+ 5 1522
= 1557 8
spec 1365 103 1366
refl 1556
law 1560
subst 1558 1516 1536 1559 1561
+ 1166 8
+ 5 1363
= 1563 1564
+ 1302 8
+ 1302 1
+ 5 1567
= 1566 1568
all 1569
spec 34 566 216
spec 1570 1 1571
spec 1565 103 1572
subst 1555 1556 1546 1562 1573
refl 1551
law 1575
subst 1554 1550 1546 1574 1576
+ 1216 1
+ 17 1363
= 1578 1579
+ 126 1
= 1581 1019
all 1582
spec 23 5 216
spec 1583 566 1584
spec 1580 753 1585
subst 1545 1551 1547 1577 1586
subst 1545 1547 1538 1549 1587
+ 1214 104
+ 1216 764
= 1590 1578
refl 1589
law 1592
subst 1591 104 753 770 1593
+ 1 764
= 1540 1595
refl 1539
law 1597
subst 1596 1184 1214 1367 1598
subst 1542 1589 1543 1594 1599
subst 1542 1543 1538 1588 1600
subst 1541 1539 1538 1601 1598
+ 1536 13
+ 118 1166
+ 5 17
+ 1604 1605
= 1606 1
+ 1 1214
+ 103 1608
+ 5 1216
+ 118 1610
= 1611 1
+ 103 1214
+ 1 1613
+ 118 1216
+ 5 1615
= 1616 8
+ 118 25
+ 17 119
= 1618 1619
spec 781 5 782
spec 1620 566 1621
refl 1614
law 1623
subst 1617 1613 1537 1622 1624
+ 118 8
+ 5 119
= 1626 1627
spec 781 1 782
spec 1628 1214 1629
subst 1612 1614 1538 1625 1630
+ 566 13
+ 103 1632
+ 1166 1605
+ 118 1634
= 1635 119
= 1634 1
+ 1 1184
+ 5 1186
= 1639 8
refl 1638
law 1641
subst 1640 1184 1214 1367 1642
spec 1565 5 1572
subst 1637 1638 1608 1643 1644
refl 1633
law 1646
subst 1636 1632 1608 1645 1647
+ 1604 1
+ 118 1363
= 1649 1650
+ 1184 1
= 1652 777
all 1653
spec 23 103 216
spec 1654 566 1655
spec 1651 13 1656
subst 1607 1633 1609 1648 1657
subst 1607 1609 1538 1631 1658
+ 1536 8
+ 1604 18
= 1661 1649
refl 1660
law 1663
subst 1662 8 13 981 1664
+ 1 18
= 1531 1666
refl 1528
law 1668
subst 1667 1516 1536 1559 1669
subst 1535 1660 1603 1665 1670
subst 1535 1603 1538 1659 1671
subst 1535 1538 1539 1602 1672
subst 1534 104 17 1203 1673
subst 1532 1184 118 1193 1674
mp 1529 1530 1675
intro 1676
mp 1527 216 1677
intro 1678
gen 1679
mp 107 216 1680
intro 1681
dne 1682
mp 1521 216 1683
intro 1684
gen 1685
mp 122 216 1686
intro 1687
dne 1688
intro 1689
intro 1690
gen 1691
gen 1692
gen 1693
gen 1694
mp 136 1515 1695
intro 1696
= 778 103
imp 1698 80
all 1699
imp 1700 80
= 1626 17
spec 1699 8 216
+ 566 18
= 1704 1
= 1704 13
= 1 118
+ 566 17
= 1 1708
refl 764
law 1710
subst 1709 764 103 216 1711
refl 103
law 1713
subst 1707 103 764 1712 1714
+ 1 1217
+ 764 1
+ 1708 5
= 1 1718
= 1718 1
+ 1217 1
+ 17 566
+ 1722 5
= 1723 1
+ 5 767
spec 32 118 1548
+ 17 1184
= 1727 25
+ 1 566
= 778 1729
spec 15 118 216
spec 1730 1 1731
refl 1627
law 1733
subst 1728 119 767 1732 1734
+ 1722 1
+ 17 778
= 1736 1737
spec 1583 118 1584
spec 1738 1 1739
subst 1724 1627 1725 1735 1740
subst 1724 1725 1716 1726 1741
= 1718 13
spec 1730 5 1731
refl 1717
law 1745
subst 1743 764 1217 1744 1746
subst 1720 1721 1716 1742 1747
subst 1719 1717 1716 1748 1746
+ 118 13
+ 566 1605
= 1751 1
+ 5 1708
= 1753 8
refl 1595
law 1755
subst 1754 764 1217 1744 1756
all 1565
spec 34 118 216
spec 1758 1 1759
spec 780 5 1760
subst 1752 1595 1716 1757 1761
= 1704 778
refl 1626
law 1764
subst 1763 8 13 981 1765
subst 1705 1750 1716 1762 1766
subst 1705 1716 1717 1749 1767
subst 1706 764 103 1715 1768
subst 1705 104 17 1203 1769
mp 1702 1703 1770
intro 1771
mp 1701 216 1772
intro 1773
gen 1774
mp 107 216 1775
intro 1776
dne 1777
mp 481 216 1778
intro 1779
gen 1780
mp 107 216 1781
intro 1782
dne 1783
intro 1784
intro 1785
gen 1786
gen 1787
gen 1788
mp 117 1697 1789
intro 1790
= 501 1
spec 97 0 216
= 873 1
subst 1794 5 1 216 503
mp 1792 1793 1795
intro 1796
intro 1797
gen 1798
gen 1799
mp 102 1791 1800
intro 1801
= 788 175
spec 91 51 216
= 1 6
subst 1805 175 194 808 926
subst 793 194 175 1806 790
mp 1803 1804 1807
intro 1808
gen 1809
mp 94 1802 1810
intro 1811
spec 86 1 216
mp 3 1813 344
intro 1814
gen 1815
mp 89 1812 1816
intro 1817
= 256 1
spec 81 0 216
mp 1819 1820 798
intro 1821
gen 1822
mp 84 1818 1823
intro 1824
+ 103 17
* 1826 5
= 1827 1
* 1 18
* 5 1826
= 1830 1
+ 1323 61
+ 1173 1223
= 1833 1
+ 67 61
+ 139 1223
+ 139 1
= 1836 1837
spec 63 1 216
spec 62 5 1839
refl 1835
law 1841
subst 1838 61 56 1840 1842
+ 1 1223
= 1833 1844
spec 62 17 1839
refl 1832
law 1847
subst 1845 1323 67 1846 1848
subst 1834 1835 74 1843 1849
* 5 104
+ 1173 56
= 1851 1852
spec 71 1 216
spec 70 17 1854
spec 1853 5 1855
subst 1831 1832 74 1850 1856
* 1826 1
* 1 1826
= 1858 1859
spec 63 18 216
spec 1860 1 1861
subst 1828 1829 74 1857 1862
gen 1863
gen 1864
gen 1865
mp 78 1825 1866
intro 1867
* 17 949
* 17 175
+ 66 1870
= 1869 1871
imp 69 1872
all 1873
* 5 256
* 5 0
+ 56 1876
= 1875 1877
ind 69
* 17 501
= 1880 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1884 1885
* 17 0
= 1 1887
mul0 5
law 1889
refl 1876
law 1891
subst 1888 1876 0 1890 1892
refl 1883
law 1894
subst 1886 0 1876 1893 1895
= 1 1884
add0 56
law 1898
subst 1897 1883 56 1899 1895
subst 1882 1883 1877 1896 1900
= 1880 67
refl 1875
law 1903
subst 1902 256 1 798 1904
subst 1881 56 1877 1901 1905
mp 1878 1879 1906
* 103 963
= 1908 1
* 17 9
s 18
* 103 1911
= 1912 1
+ 65 17
* 103 18
+ 1915 103
= 1916 1
+ 68 17
* 103 17
+ 1919 139
+ 1920 103
= 1921 1
+ 67 17
+ 66 1923
+ 139 103
+ 1919 1925
+ 1919 1
= 1926 1927
* 103 6
= 1 1929
mulS 17 1
law 1931
refl 1870
law 1933
subst 1930 1870 1923 1932 1934
refl 1924
law 1936
subst 1928 1923 1870 1935 1937
+ 1920 1
+ 1919 1837
= 1939 1940
* 118 103
+ 1942 5
+ 1943 1
+ 1942 8
= 1944 1945
all 1946
spec 23 66 216
spec 1947 67 1948
spec 1941 17 1949
subst 1922 1924 1871 1938 1950
= 1916 753
refl 1914
law 1953
subst 1952 65 68 216 1954
subst 1917 1918 1871 1951 1955
mulS 17 8
law 1957
subst 1913 1914 1871 1956 1958
= 1908 1331
addS 5 1
law 1961
refl 1869
law 1963
subst 1960 949 9 1962 1964
subst 1909 1910 1871 1959 1965
intro 1966
gen 1967
mp 1874 1907 1968
gen 1969
gen 1970
mp 72 1868 1971
intro 1972
* 5 175
* 175 5
= 1974 1975
imp 62 1976
all 1977
= 263 48
ind 62
= 1876 1
* 0 5
= 1 1982
spec 49 1 216
refl 48
law 1985
subst 1983 48 0 1984 1986
mul0 1
law 1988
subst 1981 0 48 1987 1989
mp 1979 1980 1990
* 17 6
= 1992 1
+ 56 5
+ 66 17
= 1995 1
+ 61 5
* 6 17
= 1 1998
spec 59 1 216
spec 58 5 2000
refl 1975
law 2002
subst 1999 1975 1997 2001 2003
= 1995 42
refl 1994
law 2006
subst 2005 56 61 216 2007
subst 1996 1997 1975 2004 2008
mulS 5 1
law 2010
subst 1993 1994 1975 2009 2011
intro 2012
gen 2013
mp 1978 1991 2014
gen 2015
mp 64 1973 2016
intro 2017
* 6 175
+ 1974 175
= 2019 2020
imp 58 2021
all 2022
* 175 0
+ 263 0
= 2024 2025
ind 58
* 6 0
= 2028 1
+ 1876 0
= 1 2030
add0 263
law 2032
refl 2025
law 2034
subst 2031 2025 263 2033 2035
= 1 1876
refl 263
law 2038
subst 2037 263 0 1989 2039
subst 228 263 2025 2036 2040
mul0 175
law 2042
subst 2029 0 2025 2041 2043
mp 2026 2027 2044
* 150 6
= 2046 1
+ 55 6
* 150 5
+ 2049 150
= 2050 1
+ 57 6
+ 66 5
+ 2053 150
= 2054 1
+ 57 5
s 2056
+ 2053 17
s 2058
= 2059 1
+ 1994 1
s 2061
+ 1995 5
s 2063
= 2064 1
+ 1994 175
+ 1995 6
= 2067 951
= 1 1992
refl 1974
law 2070
subst 2069 1974 1994 2011 2071
refl 2066
law 2073
subst 2068 1994 1974 2072 2074
= 1 2067
addS 1994 1
law 2077
subst 2076 2066 2062 2078 2074
subst 2065 2066 2020 2075 2079
= 2059 175
+ 2053 1
+ 1885 5
= 2082 2083
+ 1919 5
+ 2085 1
+ 1927 5
= 2086 2087
all 2088
spec 29 56 216
spec 2089 1 2090
spec 2084 5 2091
refl 2057
law 2093
subst 2081 2056 2061 2092 2094
subst 2060 2062 2020 2080 2095
addS 57 5
law 2097
subst 2055 2057 2020 2096 2098
= 2050 955
refl 2048
law 2101
subst 2100 55 57 216 2102
subst 2051 2052 2020 2099 2103
mulS 6 1
law 2105
subst 2047 2048 2020 2104 2106
intro 2107
gen 2108
mp 2023 2045 2109
gen 2110
mp 60 2018 2111
intro 2112
* 51 175
= 2114 175
imp 53 2115
all 2116
* 51 0
= 2118 0
ind 53
mul0 51
law 2121
mp 2119 2120 2122
* 51 6
= 2124 1
+ 52 51
+ 489 51
= 2127 1
+ 52 0
s 2129
s 490
= 2131 1
s 52
s 489
= 2134 175
refl 2133
law 2136
subst 2135 52 1 216 2137
= 2131 175
add0 52
law 2140
refl 2130
law 2142
subst 2139 2129 52 2141 2143
subst 2132 2133 175 2138 2144
addS 52 0
law 2146
subst 2128 2130 175 2145 2147
mulS 51 1
law 2149
subst 2125 2126 175 2148 2150
intro 2151
gen 2152
mp 2117 2123 2153
mp 54 2113 2154
intro 2155
* 0 175
= 2157 0
imp 49 2158
all 2159
* 0 0
= 2161 0
ind 49
mul0 0
law 2164
mp 2162 2163 2165
* 0 6
= 2167 1
+ 48 0
+ 1982 0
= 2170 1
add0 48
law 2172
subst 2171 48 0 216 2173
mulS 0 1
law 2175
subst 2168 2169 0 2174 2176
intro 2177
gen 2178
mp 2160 2166 2179
mp 50 2156 2180
intro 2181
= 104 25
= 103 17
imp 2183 2184
= 119 8
= 118 5
imp 2186 2187
all 2188
spec 40 17 216
spec 2189 5 2190
spec 2185 1 2191
= 126 1
= 1065 1
spec 14 5 789
subst 2194 13 8 2195 216
subst 2193 42 8 2196 1108
mp 36 2192 2197
intro 2198
gen 2199
gen 2200
gen 2201
mp 47 2182 2202
intro 2203
+ 17 175
= 2205 949
imp 2206 37
imp 38 2207
all 2208
= 501 256
imp 2210 95
ind 38
subst 1794 256 1 798 216
subst 495 501 1 2213 970
intro 2214
mp 2211 2212 2215
= 1060 9
inj 25 8
law 2218
+ 103 6
= 2220 1
subst 2221 949 9 1962 216
= 1 2220
addS 17 1
law 2224
refl 2205
law 2226
subst 2223 2205 1060 2225 2227
subst 1063 2205 9 2222 2228
mp 2217 2219 2229
mp 36 216 2230
intro 2231
intro 2232
gen 2233
mp 2209 2216 2234
gen 2235
gen 2236
mp 41 2204 2237
intro 2238
+ 103 18
= 2240 1
+ 1826 5
= 2242 1
+ 1605 1
+ 17 103
+ 2245 1
+ 17 104
= 2246 2247
spec 1583 17 1584
spec 2248 1 2249
= 2242 13
spec 1076 5 1077
refl 19
law 2253
subst 2251 18 1605 2252 2254
subst 2243 2244 31 2250 2255
= 1 2242
+ 1826 1
+ 103 25
= 2258 2259
= 1717 1626
all 2261
spec 23 17 216
spec 2262 5 2263
spec 2260 1 2264
subst 2257 19 20 2265 2254
subst 2241 19 31 2256 2266
gen 2267
gen 2268
gen 2269
mp 35 2239 2270
intro 2271
+ 17 13
+ 126 17
= 1 2274
spec 2262 1 2263
spec 1582 5 2276
refl 26
law 2278
subst 2275 26 2273 2277 2279
= 2240 104
refl 20
law 2282
subst 2281 8 13 981 2283
subst 2241 2273 26 2280 2284
subst 2243 20 26 2285 2265
gen 2286
gen 2287
gen 2288
mp 30 2272 2289
intro 2290
+ 18 175
+ 17 949
= 2292 2293
imp 21 2294
all 2295
+ 8 0
+ 5 256
= 2297 2298
ind 21
+ 18 0
= 2301 1
= 18 25
= 1 501
refl 256
law 2305
subst 2304 256 1 798 2306
refl 8
law 2308
subst 2303 1 256 2307 2309
add0 8
law 2311
subst 2302 8 2298 2310 2312
mp 2299 2300 2313
+ 1826 6
= 2315 1
s 19
s 2242
= 2318 1
s 20
s 2240
= 2321 1
+ 17 9
+ 103 1911
= 2324 104
= 1 963
subst 2326 949 9 1962 1029
refl 2323
law 2328
subst 2325 9 949 2327 2329
= 1 2324
addS 17 8
law 2332
subst 2331 2323 2320 2333 2329
subst 2322 2323 2293 2330 2334
= 2318 175
refl 2317
law 2337
subst 2336 19 20 216 2338
subst 2319 2320 2293 2335 2339
addS 18 1
law 2341
subst 2316 2317 2293 2340 2342
intro 2343
gen 2344
mp 2296 2314 2345
gen 2346
gen 2347
mp 24 2291 2348
intro 2349
+ 175 5
= 949 2351
imp 14 2352
all 2353
= 256 2
ind 14
subst 1792 1 2 347 798
mp 2355 2356 2357
= 1911 1
s 13
+ 6 17
= 1 2361
spec 11 1 216
spec 10 5 2363
refl 2351
law 2365
subst 2362 2351 2360 2364 2366
= 1911 175
refl 9
law 2369
subst 2368 8 13 216 2370
subst 2359 2360 2351 2367 2371
subst 964 9 2351 2372 1962
intro 2373
gen 2374
mp 2354 2358 2375
gen 2376
mp 16 2350 2377
intro 2378
+ 6 175
s 949
= 2380 2381
imp 10 2382
all 2383
+ 175 0
= 2385 794
ind 10
+ 6 0
= 2388 1
subst 903 1 256 2307 926
add0 175
law 2391
subst 2389 175 794 2390 2392
mp 2386 2387 2393
+ 150 6
= 2395 1
s 7
s 965
= 2398 1
s 9
s 1911
= 2401 175
refl 2400
law 2403
subst 2402 9 949 2327 2404
= 2398 175
refl 2397
law 2407
subst 2406 7 9 216 2408
subst 2399 2400 2381 2405 2409
addS 6 1
law 2411
subst 2396 2397 2381 2410 2412
intro 2413
gen 2414
mp 2384 2394 2415
gen 2416
mp 12 2379 2417
intro 2418
+ 0 175
= 2420 175
imp 3 2421
all 2422
= 253 0
ind 3
mp 2424 2425 255
+ 0 6
= 2427 1
s 2
s 314
= 2430 175
refl 2429
law 2432
subst 2431 2 1 216 2433
addS 0 1
law 2435
subst 2428 2429 175 2434 2436
intro 2437
gen 2438
mp 2423 2426 2439
mp 4 2419 2440"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False) → ((((((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → False) → ((n0 = 0) → (n1 = (Nat.succ 0)))) → ((((n0 = 0) → (n1 = (Nat.succ 0))) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0))) → ((((((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → False) → ((n0 = 0) → (n1 = (Nat.succ 0)))) → (((n0 = 0) → (n1 = (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0))) → False)))) :=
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
