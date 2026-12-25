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
+ 10 1
v n1
* 4 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
* 1 14
+ 19 4
= 0 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 18 25
imp 26 6
s 0
+ 28 1
= 29 4
imp 30 6
all 31
imp 32 6
s 12
+ 34 1
v n3
* 28 36
s 37
= 35 38
imp 39 6
all 40
imp 41 6
v n4
* 1 38
+ 44 12
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
* 12 10
s 53
+ 54 1
s 28
* 56 36
s 57
= 55 58
imp 59 6
all 60
imp 61 6
* 1 58
+ 63 53
= 43 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
imp 52 71
imp 33 72
all 73
all 74
s 43
+ 76 1
* 10 12
s 78
= 77 79
imp 80 6
all 81
imp 82 6
* 1 79
+ 84 43
= 0 85
imp 86 6
all 87
imp 88 6
imp 89 6
imp 83 90
imp 91 6
imp 92 6
imp 75 93
imp 94 6
imp 95 6
imp 27 96
imp 97 6
imp 98 6
all 99
imp 100 6
imp 101 6
all 102
imp 103 6
= 12 3
= 1 3
imp 105 106
+ 4 1
= 108 0
imp 109 6
all 110
imp 111 6
= 35 36
imp 113 6
all 114
imp 115 6
* 0 12
+ 117 1
* 10 36
+ 119 43
= 118 120
imp 121 6
imp 116 122
imp 123 6
imp 124 6
all 125
imp 126 6
imp 112 127
imp 128 6
imp 107 129
imp 130 6
= 1 0
imp 131 132
imp 104 133
all 134
all 135
imp 9 136
all 137
all 138"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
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
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 386 225
imp 1087 89
all 1088
imp 1089 89
* 127 112
+ 1091 17
= 1092 225
imp 1093 89
imp 1090 1094
imp 1095 89
= 7 225
imp 1097 89
all 1098
imp 1099 89
* 127 5
+ 1101 1
= 1102 225
imp 1103 89
imp 1100 1104
imp 1105 89
= 112 5
= 17 1
imp 1108 89
imp 1107 1109
imp 1110 89
imp 1106 1111
imp 1096 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
= 17 0
= 5 0
imp 1120 1121
= 7 127
imp 1123 89
all 1124
imp 1125 89
+ 662 1
= 1127 127
imp 1128 89
imp 1126 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 787 1134
imp 1135 89
imp 1122 1136
imp 1137 89
imp 1120 191
+ 148 1
= 1140 127
imp 1141 89
imp 1126 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 787 1147
imp 1148 89
imp 1139 1149
imp 1150 89
imp 1151 104
imp 1138 1152
all 1153
all 1154
all 1155
all 1156
+ 69 1
= 1158 112
imp 1159 89
imp 732 1160
imp 1161 89
imp 1162 1138
all 1163
all 1164
all 1165
all 1166
= 341 0
imp 1168 191
= 415 341
imp 1170 89
all 1171
imp 1172 89
= 7 341
imp 1174 89
all 1175
imp 1176 89
+ 1059 1
* 341 112
+ 1179 127
= 1178 1180
imp 1181 89
imp 1177 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1173 1187
imp 1188 89
imp 1169 1189
imp 1190 89
imp 1168 1120
+ 1179 1
= 1193 1180
imp 1194 89
imp 1177 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1173 1200
imp 1201 89
imp 1192 1202
imp 1203 89
imp 1168 1121
* 341 17
+ 1206 1
* 341 127
+ 1208 225
= 1207 1209
imp 1210 89
imp 1177 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1173 1216
imp 1217 89
imp 1205 1218
imp 1219 89
= 1178 1209
imp 1221 89
imp 1177 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1173 1227
imp 1228 89
imp 1169 1229
imp 1230 89
imp 1231 104
imp 1220 1232
* 341 225
+ 1234 362
= 1207 1235
imp 1236 89
imp 1177 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1173 1242
imp 1243 89
imp 1205 1244
imp 1245 89
= 1178 1235
imp 1247 89
imp 1177 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1173 1253
imp 1254 89
imp 1169 1255
imp 1256 89
imp 1257 104
imp 1246 1258
all 1259
* 341 362
+ 1261 449
= 1127 1262
imp 1263 89
imp 1126 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 787 1269
imp 1270 89
imp 1122 1271
imp 1272 89
= 1140 1262
imp 1274 89
imp 1126 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 787 1280
imp 1281 89
imp 1139 1282
imp 1283 89
imp 1284 104
imp 1273 1285
all 1286
all 1287
+ 1206 112
hyp
spec 1156 1289 1290
spec 1288 341 1291
spec 1260 1 1292
spec 1233 17 1293
mp 1191 1294 1290
= 224 341
imp 1296 89
all 1297
imp 1298 89
= 1289 1289
imp 1300 89
imp 1299 1301
imp 1302 89
= 112 0
imp 1168 1304
+ 1208 1
= 1306 1209
imp 1307 89
imp 1177 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1173 1313
imp 1314 89
imp 1305 1315
imp 1316 89
imp 1197 1317
imp 1224 1246
all 1319
= 1158 1235
imp 1321 89
imp 732 1322
imp 1323 89
imp 1324 1273
all 1325
all 1326
spec 1166 1289 1290
spec 1327 341 1328
spec 1320 17 1329
spec 1318 112 1330
= 128 51
imp 1332 89
all 1333
imp 1334 89
+ 225 1
= 1336 5
imp 1337 89
all 1338
imp 1339 89
+ 226 1
= 1341 6
imp 1342 89
all 1343
imp 1344 89
imp 1340 1345
spec 175 112 1290
spec 1346 51 1347
mp 1335 1348 1290
mp 1299 1290 1349
refl 1289
law 1351
mp 1300 1350 1352
intro 1353
mp 1303 1331 1354
mp 1204 1295 1355
intro 1356
imp 191 1121
* 5 17
+ 1359 1
= 1360 1209
imp 1361 89
imp 219 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 597 1367
imp 1368 89
imp 1358 1369
imp 1370 89
* 5 341
s 1372
+ 1373 1
= 1374 368
imp 1375 89
all 1376
imp 1377 89
+ 373 1372
= 127 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 292 1386
imp 1055 1387
all 1388
all 1389
s 341
+ 1391 1
= 1392 1060
imp 1393 89
all 1394
imp 1395 89
+ 1065 341
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 1404 89
imp 1390 1405
imp 1406 89
imp 1407 89
imp 357 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
= 224 1060
imp 1417 89
all 1418
imp 1419 89
+ 1065 127
= 17 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1420 1426
imp 1427 89
imp 1428 89
imp 1390 1429
imp 1430 89
imp 1431 89
imp 357 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
= 1341 1060
imp 1441 89
all 1442
imp 1443 89
+ 1065 225
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1390 1453
imp 1454 89
imp 1455 89
imp 357 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1390 1074
imp 1465 89
imp 1466 89
imp 357 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 1108
imp 1464 1476
imp 1475 104
imp 1440 1478
all 1479
imp 500 1387
all 1481
all 1482
imp 1483 572
imp 1484 89
imp 1485 89
imp 357 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1483 536
imp 1495 89
imp 1496 89
imp 357 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 104
imp 1494 1506
all 1507
all 1508
spec 588 341 1290
spec 1509 51 1510
spec 1480 5 1511
spec 1477 341 1512
mp 1440 1513 1290
spec 1085 341 1290
mp 1416 1514 1515
subst 1371 5 341 1516 1290
mp 1191 1357 1517
intro 1518
intro 1519
gen 1520
gen 1521
intro 1522
gen 1523
gen 1524
intro 1525
= 0 17
= 0 1
imp 1528 89
imp 597 1529
spec 189 0 1290
spec 1530 17 1531
= 415 168
imp 1533 89
all 1534
imp 1535 89
imp 186 597
imp 1536 1537
imp 108 597
imp 593 1539
all 1540
spec 125 51 1290
spec 1541 193 1542
spec 1538 17 1543
imp 97 419
spec 175 0 1290
spec 1545 1 1546
spec 97 1 1290
mp 97 1547 1548
mp 419 1544 1549
mp 732 1290 1290
intro 1551
intro 1552
mp 1161 1290 1553
intro 1554
dne 1555
mp 732 1550 1556
mp 787 1532 1557
= 1 112
refl 17
law 1560
subst 1559 17 0 1290 1561
mp 1527 1558 1562
intro 1563
dne 1564
intro 1565
mp 1122 1290 1566
spec 1132 1 1290
mp 1162 1568 1290
intro 1569
intro 1570
mp 1135 1567 1571
intro 1572
intro 1573
gen 1574
gen 1575
gen 1576
gen 1577
mp 1167 1526 1578
intro 1579
imp 1120 89
mp 1135 1290 1290
intro 1582
intro 1583
mp 1137 1290 1584
intro 1585
dne 1586
imp 1527 89
= 2 112
imp 1589 89
all 1590
imp 1591 89
imp 1529 597
imp 97 1593
spec 210 0 1290
spec 1594 17 1595
spec 97 17 1290
mp 1592 1596 1597
refl 0
law 1599
subst 191 0 17 1290 1600
mp 1120 1290 1601
intro 1602
mp 1588 1598 1603
mp 787 1587 1604
= 147 225
imp 1606 89
imp 1100 1607
imp 1608 89
imp 1609 89
all 1610
imp 1304 1121
imp 1611 89
imp 673 1613
imp 1614 89
imp 1612 1615
mp 1614 1290 1290
intro 1617
intro 1618
mp 1616 1290 1619
intro 1620
dne 1621
= 0 112
imp 1623 89
= 2 127
imp 1625 89
all 1626
imp 1627 89
spec 1594 112 1595
spec 97 112 1290
mp 1628 1629 1630
subst 191 0 112 1290 1600
mp 1304 1290 1632
intro 1633
mp 1624 1631 1634
mp 673 1622 1635
= 112 17
imp 1637 187
+ 1091 5
= 1639 225
imp 1640 89
imp 805 1641
imp 1642 89
= 386 362
imp 1644 89
all 1645
imp 1646 89
* 225 127
+ 1648 17
= 1649 362
imp 1650 89
imp 1647 1651
imp 1652 89
= 7 362
imp 1654 89
all 1655
imp 1656 89
* 225 112
+ 1658 1
= 1659 362
imp 1660 89
imp 1657 1661
imp 1662 89
= 127 112
imp 1664 1109
imp 1665 89
imp 1663 1666
imp 1653 1667
= 224 449
imp 1669 89
all 1670
imp 1671 89
* 362 225
+ 1673 112
= 1674 449
imp 1675 89
imp 1672 1676
imp 1677 89
= 7 449
imp 1679 89
all 1680
imp 1681 89
* 362 5
+ 1683 1
= 1684 449
imp 1685 89
imp 1682 1686
imp 1687 89
= 225 5
= 112 1
imp 1690 89
imp 1689 1691
imp 1692 89
imp 1688 1693
imp 1678 1694
all 1695
= 386 501
imp 1697 89
all 1698
imp 1699 89
* 449 362
+ 1701 17
= 1702 501
imp 1703 89
imp 1700 1704
imp 1705 89
= 7 501
imp 1707 89
all 1708
imp 1709 89
* 449 5
+ 1711 1
= 1712 501
imp 1713 89
imp 1710 1714
imp 1715 89
= 362 5
imp 1717 1109
imp 1718 89
imp 1716 1719
imp 1706 1720
all 1721
all 1722
= 386 939
imp 1724 89
all 1725
imp 1726 89
* 501 112
+ 1728 17
= 1729 939
imp 1730 89
imp 1727 1731
imp 1732 89
= 7 939
imp 1734 89
all 1735
imp 1736 89
* 501 5
+ 1738 1
= 1739 939
imp 1740 89
imp 1737 1741
imp 1742 89
imp 1743 1111
imp 1733 1744
all 1745
all 1746
all 1747
v n10
= 1092 1749
imp 1750 89
imp 1090 1751
imp 1752 89
= 1102 1749
imp 1754 89
imp 1100 1755
imp 1756 89
imp 1757 1111
imp 1753 1758
all 1759
all 1760
all 1761
all 1762
spec 1118 225 1290
spec 1763 127 1764
spec 1748 112 1765
spec 1723 5 1766
spec 1696 17 1767
spec 1668 1 1768
mp 1643 1769 1290
mp 1609 1770 1290
mp 1637 1290 1290
intro 1772
intro 1773
mp 1638 1771 1774
intro 1775
dne 1776
intro 1777
mp 1606 1290 1290
intro 1779
intro 1780
mp 1608 1290 1781
intro 1782
dne 1783
mp 1606 1778 1784
intro 1785
mp 1100 1290 1290
intro 1787
intro 1788
mp 1608 1290 1789
intro 1790
dne 1791
mp 1100 1786 1792
intro 1793
mp 1609 1794 1290
mp 1637 1290 1795
intro 1796
gen 1797
mp 1611 1636 1798
intro 1799
dne 1800
intro 1801
mp 1128 1290 1290
intro 1803
intro 1804
mp 1130 1290 1805
intro 1806
dne 1807
mp 1128 1802 1808
intro 1809
mp 1126 1290 1290
intro 1811
intro 1812
mp 1130 1290 1813
intro 1814
dne 1815
mp 1126 1810 1816
intro 1817
mp 1131 1818 1290
mp 37 1290 1819
intro 1820
gen 1821
mp 1133 1605 1822
intro 1823
dne 1824
mp 104 1290 1825
intro 1826
= 1 5
mp 1139 1290 1290
intro 1829
intro 1830
mp 1150 1290 1831
intro 1832
dne 1833
mp 1120 1834 1290
refl 1
law 1836
subst 1828 1 0 1835 1837
mp 1122 1290 1290
intro 1839
intro 1840
mp 1137 1290 1841
intro 1842
dne 1843
mp 1120 1844 1290
subst 1108 0 1 1838 1845
mp 104 1290 1846
intro 1847
mp 1581 1827 1848
intro 1849
dne 1850
intro 1851
intro 1852
gen 1853
gen 1854
gen 1855
gen 1856
mp 1157 1580 1857
intro 1858
= 225 193
imp 1860 89
all 1861
= 415 225
imp 1863 89
all 1864
imp 1865 89
spec 651 127 1290
= 415 246
imp 1868 89
all 1869
imp 1870 89
= 415 223
imp 1872 89
all 1873
imp 1874 89
= 224 5
imp 1876 89
all 1877
imp 1878 89
imp 1879 597
imp 1875 1880
spec 1541 168 1542
spec 1881 127 1882
spec 1545 17 1546
mp 1592 1884 1597
mp 1871 1883 1885
mp 1090 1290 1290
intro 1887
intro 1888
mp 1095 1290 1889
intro 1890
dne 1891
mp 1090 1886 1892
mp 1866 1867 1893
= 127 17
imp 1107 89
imp 1895 1896
imp 1897 89
= 224 6
imp 1899 89
all 1900
imp 1901 89
* 193 127
+ 1903 112
= 1904 362
imp 1905 89
imp 1902 1906
imp 1907 89
* 193 17
+ 1909 5
= 1910 362
imp 1911 89
imp 173 1912
imp 1913 89
= 113 225
imp 1915 89
all 1916
imp 1917 89
= 1336 112
imp 1919 89
all 1920
imp 1921 89
+ 362 1
= 1923 5
imp 1924 89
all 1925
imp 1926 89
= 8 362
imp 1928 89
all 1929
imp 1930 89
= 225 1
imp 1931 1932
imp 1927 1933
spec 214 127 1290
spec 1934 17 1935
= 386 168
imp 1937 89
all 1938
imp 1939 89
* 6 112
+ 1941 17
= 1942 449
+ 58 127
= 1944 449
imp 1945 677
imp 1943 1946
imp 1940 1947
= 224 246
imp 1949 89
all 1950
imp 1951 89
* 168 5
+ 1953 112
= 1954 501
* 168 1
+ 1956 225
= 1957 501
imp 1958 204
imp 1955 1959
imp 1952 1960
all 1961
= 1341 223
imp 1963 89
all 1964
imp 1965 89
* 246 5
+ 1967 127
= 1968 939
= 252 939
imp 1970 204
imp 1969 1971
imp 1966 1972
all 1973
all 1974
= 232 1749
= 235 1749
imp 1977 204
imp 1976 1978
imp 230 1979
all 1980
all 1981
all 1982
v n11
= 232 1984
= 235 1984
imp 1986 204
imp 1985 1987
imp 230 1988
all 1989
all 1990
all 1991
all 1992
spec 244 362 1290
spec 1993 1 1994
spec 1983 5 1995
spec 1975 112 1996
spec 1962 17 1997
spec 1948 127 1998
mp 173 1999 1290
mp 1911 2000 1290
mp 1905 2001 1290
mp 1922 1936 2002
= 1341 168
imp 2004 89
all 2005
imp 2006 89
* 6 225
+ 2008 127
= 2009 449
+ 58 17
= 2011 449
imp 2012 1931
imp 2010 2013
imp 2007 2014
+ 444 1
= 2016 246
imp 2017 89
all 2018
imp 2019 89
+ 1953 225
= 2021 501
+ 1956 112
= 2023 501
imp 2024 204
imp 2022 2025
imp 2020 2026
all 2027
s 449
+ 2029 1
= 2030 223
imp 2031 89
all 2032
imp 2033 89
+ 1967 362
= 2035 939
imp 2036 1971
imp 2034 2037
all 2038
all 2039
spec 1983 112 1995
spec 2040 5 2041
spec 2028 127 2042
spec 2015 17 2043
mp 1902 2044 1290
mp 1905 2045 1290
mp 1911 2046 1290
mp 1918 2003 2047
mp 1895 1290 2048
+ 1903 5
= 1904 2050
+ 1 127
= 2052 42
imp 2053 1895
+ 1 225
= 2055 13
imp 2056 1689
all 2057
spec 46 112 1290
spec 2058 5 2059
spec 2054 1903 2060
= 2009 1
= 449 1
= 1942 2011
= 1 225
refl 127
law 2066
subst 2065 127 17 2048 2067
refl 1910
law 2069
subst 2064 17 127 2068 2070
= 1 1942
subst 2072 1910 362 1290 2070
subst 2063 1910 2050 2071 2073
subst 2062 362 2050 2074 1290
mp 2051 2061 2075
mp 1107 2049 2076
intro 2077
intro 2078
mp 1911 1290 1290
intro 2080
intro 2081
mp 1913 1290 2082
intro 2083
dne 2084
mp 1911 2079 2085
intro 2086
mp 173 1290 1290
intro 2088
intro 2089
mp 1913 1290 2090
intro 2091
dne 2092
mp 173 2087 2093
intro 2094
= 386 5
imp 2096 89
all 2097
imp 2098 89
+ 548 17
= 2100 449
imp 2101 89
imp 2099 2102
imp 2103 89
subst 2104 225 193 1290 1290
mp 1914 2095 2105
intro 2106
mp 1905 1290 1290
intro 2108
intro 2109
mp 1907 1290 2110
intro 2111
dne 2112
mp 1905 2107 2113
intro 2114
mp 1902 1290 1290
intro 2116
intro 2117
mp 1907 1290 2118
intro 2119
dne 2120
mp 1902 2115 2121
intro 2122
= 1341 5
imp 2124 89
all 2125
imp 2126 89
* 1 225
+ 2128 127
= 2129 449
imp 2130 89
imp 2127 2131
imp 2132 89
subst 2133 225 193 1290 1290
mp 1908 2123 2134
mp 1898 1290 2135
intro 2136
gen 2137
mp 1862 1894 2138
intro 2139
dne 2140
intro 2141
intro 2142
gen 2143
gen 2144
gen 2145
gen 2146
gen 2147
gen 2148
mp 1119 1859 2149
intro 2150
imp 1055 382
all 2152
all 2153
imp 2154 1074
imp 2155 89
imp 2156 89
imp 357 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
spec 56 1 1290
* 112 127
s 2167
+ 2168 1
= 2169 1060
imp 2170 89
all 2171
imp 2172 89
+ 1065 2167
= 17 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2180 89
imp 2181 89
imp 2154 2182
imp 2183 89
imp 2184 89
imp 357 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 410 2193
spec 1018 1 1290
spec 1017 0 2195
spec 2194 51 2196
spec 1050 1 1290
mp 1050 2197 2198
subst 2165 55 1 2166 2199
gen 2200
mp 1086 2151 2201
intro 2202
= 51 350
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 348 2208
imp 2209 89
= 51 285
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 283 2215
imp 2216 89
* 5 127
s 2218
+ 2219 1
= 2220 368
imp 2221 89
all 2222
imp 2223 89
+ 373 2218
= 51 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2217 2232
imp 361 2233
all 2234
all 2235
imp 2210 89
imp 2236 2237
imp 2238 89
imp 2239 89
imp 2210 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
spec 1048 51 1290
* 51 51
s 2247
= 342 2248
imp 2249 89
all 2250
imp 2251 89
* 1 2248
+ 2253 51
= 51 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2252 2259
imp 2260 89
* 168 51
s 2262
= 7 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 5
= 51 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
* 5 112
s 2277
+ 2278 1
* 366 51
s 2280
= 2279 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 2277
= 51 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2276 2294
imp 361 2295
all 2296
all 2297
imp 2261 89
imp 2298 2299
imp 2300 89
imp 2301 89
imp 2261 2302
imp 2303 89
spec 2243 51 1290
+ 341 0
= 2306 2248
spec 2250 0 1290
= 2306 1
+ 51 51
= 1 2248
= 2248 1
= 1 2310
= 2310 1
+ 51 0
s 2315
= 2316 193
add0 51
law 2318
refl 2316
law 2320
subst 2317 2315 51 2319 2321
addS 51 0
law 2323
subst 2314 2316 341 2322 2324
refl 2310
law 2326
subst 2313 2310 341 2325 2327
= 2248 193
spec 56 51 1290
refl 2248
law 2331
subst 2329 2247 51 2330 2332
subst 2312 341 2310 2328 2333
subst 2311 2248 2310 2334 2332
+ 2310 0
add0 2310
law 2337
+ 1 0
= 2306 2339
refl 2306
law 2341
subst 2340 341 2310 2328 2342
subst 2309 2336 2310 2338 2343
subst 2309 2310 2248 2335 2344
mp 2307 2308 2345
intro 2346
mp 2252 1290 2347
* 0 2248
+ 2349 51
= 51 2350
spec 2256 0 1290
= 1 2350
= 2350 1
+ 0 51
spec 3 51 1290
+ 1 51
= 2350 2357
= 2349 1
* 0 2310
spec 49 2310 1290
= 2349 48
refl 2349
law 2363
subst 2362 2248 2310 2334 2364
subst 2359 2360 0 2361 2365
refl 2350
law 2367
subst 2358 2349 0 2366 2368
subst 2354 2355 51 2356 2369
subst 2353 2350 51 2370 2368
mp 2351 2352 2371
intro 2372
mp 2258 2348 2373
intro 2374
mp 2261 1290 2375
= 169 17
imp 2377 89
all 2378
imp 2379 89
spec 181 5 1290
= 2 17
imp 2382 89
all 2383
imp 2384 89
= 386 0
imp 2386 89
all 2387
imp 2388 89
imp 97 2099
imp 2389 2390
= 224 17
imp 2392 89
all 2393
imp 2394 89
imp 108 1879
imp 2395 2396
all 2397
spec 125 6 1290
spec 2398 0 2399
spec 2391 5 2400
mp 361 2401 1290
spec 97 5 1290
mp 2385 2402 2403
mp 2380 2381 2404
intro 2405
dne 2406
intro 2407
intro 2408
gen 2409
gen 2410
mp 2298 1290 2411
mp 2261 2412 2375
intro 2413
mp 2301 2376 2414
intro 2415
mp 2304 2305 2416
intro 2417
mp 2245 2246 2418
intro 2419
gen 2420
mp 1051 2203 2421
intro 2422
= 169 2029
imp 2424 89
all 2425
imp 2426 89
imp 2427 517
all 2428
all 2429
* 127 362
s 2431
+ 2432 1
s 226
* 2434 5
s 2435
= 2433 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 2431
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2430 2450
imp 2451 89
imp 2452 89
imp 357 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
s 501
= 169 2462
imp 2463 89
all 2464
imp 2465 89
* 5 939
s 2467
+ 2468 1
= 2469 368
imp 2470 89
all 2471
imp 2472 89
+ 373 2467
= 127 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 292 2481
imp 2466 2482
all 2483
all 2484
* 225 449
s 2486
+ 2487 1
s 444
* 2489 5
s 2490
= 2488 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 2486
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2485 2505
imp 2506 89
imp 2507 89
imp 357 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
= 7 690
imp 2517 89
all 2518
imp 2519 89
* 1 690
+ 2521 5
= 362 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2520 2527
imp 2528 89
imp 2529 292
imp 2466 2530
all 2531
all 2532
imp 2533 89
imp 2504 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
s 2029
* 2542 5
s 2543
= 386 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 112
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
s 939
= 169 2558
imp 2559 89
all 2560
imp 2561 89
imp 820 292
imp 2562 2563
all 2564
all 2565
imp 2566 89
imp 2557 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
* 17 127
= 939 908
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 906 2581
imp 2582 89
imp 2583 292
imp 900 2584
all 2585
all 2586
imp 2587 89
imp 896 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
all 2596
all 2597
spec 931 5 1290
spec 2598 1 2599
spec 929 246 2600
spec 2575 2576 2601
* 5 1749
s 2603
+ 2604 1
= 2605 368
imp 2606 89
all 2607
imp 2608 89
+ 373 2603
= 127 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
imp 292 2617
imp 2562 2618
all 2619
all 2620
* 362 501
s 2622
+ 2623 1
= 2624 2544
imp 2625 89
all 2626
imp 2627 89
+ 2549 2622
= 17 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2628 2634
imp 2635 89
imp 2636 89
imp 2621 2637
imp 2638 89
imp 2639 89
imp 357 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
s 1749
= 169 2649
imp 2650 89
all 2651
imp 2652 89
* 5 1984
s 2654
+ 2655 1
= 2656 368
imp 2657 89
all 2658
imp 2659 89
+ 373 2654
= 127 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2660 2666
imp 2667 89
imp 292 2668
imp 2653 2669
all 2670
all 2671
* 449 939
s 2673
+ 2674 1
s 2462
* 2676 5
s 2677
= 2675 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 2673
= 17 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
imp 2691 89
imp 2672 2692
imp 2693 89
imp 2694 89
imp 357 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
= 112 350
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 348 2708
imp 2709 89
= 225 285
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 283 2715
imp 2716 89
= 225 2610
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2609 2722
imp 2723 89
imp 2717 2724
imp 2562 2725
all 2726
all 2727
= 112 2629
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2628 2733
imp 2734 89
imp 2735 89
imp 2728 2736
imp 2737 89
imp 2738 89
imp 2710 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
spec 2701 5 1290
spec 2742 1 1290
* 51 112
s 2747
= 342 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 51
= 127 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
= 415 444
imp 2762 89
all 2763
imp 2764 89
= 415 2029
imp 2766 89
all 2767
imp 2768 89
* 51 127
s 2770
= 7 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 5
= 225 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
* 51 17
s 2785
= 7 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 5
= 112 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
imp 2784 2799
imp 2769 2800
spec 2532 0 1290
spec 2801 51 2802
spec 419 225 1290
mp 2765 2803 2804
mp 2761 2805 1290
mp 357 1290 2806
= 5 449
imp 2808 89
= 169 501
imp 2810 89
all 2811
imp 2812 89
* 366 225
s 2814
= 2469 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 2467
= 362 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
+ 366 1
= 2829 2462
imp 2830 89
all 2831
imp 2832 89
s 246
+ 2834 1
= 2835 2558
imp 2836 89
all 2837
imp 2838 89
* 2834 362
s 2840
= 7 2841
imp 2842 89
all 2843
imp 2844 89
* 1 2841
+ 2846 5
= 449 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2845 2852
imp 2853 89
* 2834 127
s 2855
= 7 2856
imp 2857 89
all 2858
imp 2859 89
* 1 2856
+ 2861 5
= 225 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
imp 2854 2869
imp 2839 2870
* 1 501
imp 915 2529
imp 2653 2873
all 2874
spec 2875 6 1290
spec 2871 2872 2876
= 2835 6
imp 2878 89
all 2879
imp 2880 89
imp 2099 2881
spec 175 6 1290
spec 2882 449 2883
mp 2813 2884 1290
mp 2833 2877 2885
* 246 362
s 2887
= 7 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 5
= 449 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
= 2605 2841
imp 2902 89
all 2903
imp 2904 89
+ 2846 2603
= 449 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
imp 2901 2913
imp 1727 2914
= 169 1749
imp 2916 89
all 2917
imp 2918 89
* 366 449
s 2920
= 2656 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 2654
= 501 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
imp 915 2934
imp 2919 2935
all 2936
spec 2937 5 1290
spec 2915 1 2938
mp 2813 2939 1290
all 2875
s 1984
= 169 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 949
all 2947
all 2948
= 386 2558
imp 2950 89
all 2951
imp 2952 89
imp 333 2901
imp 2953 2954
imp 2949 2955
v n12
s 2957
= 169 2958
imp 2959 89
all 2960
imp 2961 89
* 168 939
s 2963
= 7 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 5
= 1749 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
imp 2977 915
imp 2962 2978
all 2979
all 2980
imp 2529 915
imp 2653 2982
imp 2981 2983
all 2984
* 168 1749
s 2986
= 7 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 5
= 1984 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
imp 3000 948
imp 805 3001
all 3002
all 3003
imp 820 948
imp 956 3005
imp 3004 3006
all 3007
all 3008
* 168 1984
s 3010
= 7 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 5
= 2957 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
= 1749 813
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 811 3029
imp 3030 89
imp 3024 3031
imp 805 3032
all 3033
all 3034
= 501 861
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 859 3040
imp 3041 89
imp 3042 2977
imp 956 3043
imp 3035 3044
all 3045
all 3046
all 3047
* 168 2957
s 3049
= 7 3050
imp 3051 89
all 3052
imp 3053 89
v n13
* 1 3050
+ 3056 5
= 3055 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3054 3062
imp 3063 89
imp 3064 820
imp 805 3065
all 3066
all 3067
imp 963 3000
imp 956 3069
imp 3068 3070
all 3071
all 3072
all 3073
all 3074
v n14
= 3076 941
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 938 3081
imp 3082 89
imp 3083 820
imp 805 3084
all 3085
all 3086
= 2957 813
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 811 3092
imp 3093 89
imp 963 3094
imp 956 3095
imp 3087 3096
all 3097
all 3098
all 3099
all 3100
all 3101
spec 972 225 1290
spec 3102 127 3103
spec 3075 112 3104
spec 3048 17 3105
spec 3009 2029 3106
spec 2985 5 3107
spec 2956 1 3108
mp 2941 3109 1290
mp 2466 3110 1290
mp 292 3111 1290
mp 2529 2940 3112
mp 2828 2886 3113
intro 3114
= 25 501
imp 3116 89
all 3117
imp 3118 89
imp 1109 2099
imp 121 3120
spec 210 5 1290
spec 3121 449 3122
= 386 6
imp 3124 89
all 3125
imp 3126 89
imp 3127 121
spec 620 5 1290
spec 3128 449 3129
mp 2466 3130 1290
mp 3119 3123 3131
mp 2809 3132 1290
mp 2813 3115 3133
mp 2481 1290 3134
intro 3135
* 17 1749
s 3137
+ 3138 1
s 6
* 3140 127
s 3141
= 3139 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 3137
= 225 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
= 1 17
refl 5
law 3157
subst 3156 5 449 1290 3158
s 2558
* 3160 127
s 3161
= 2605 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 2603
= 225 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
* 2462 112
s 3176
= 7 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 5
= 127 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
= 2030 3177
imp 3191 89
all 3192
imp 3193 89
+ 3182 449
= 127 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
+ 2462 1
* 2558 127
s 3204
= 3203 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 501
= 225 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
= 7 3205
imp 3219 89
all 3220
imp 3221 89
+ 3210 5
= 225 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
imp 3230 2063
imp 3218 3231
* 2649 225
s 3233
= 169 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 17
= 362 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
= 7 3234
imp 3248 89
all 3249
imp 3250 89
+ 3239 5
= 362 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
imp 3259 104
imp 3247 3260
all 3261
= 169 2888
imp 3263 89
all 3264
imp 3265 89
+ 2893 17
= 449 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3266 3272
imp 3273 89
imp 2901 104
imp 3274 3275
all 3276
all 3277
= 501 314
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 312 3283
imp 3284 89
= 501 326
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 325 3290
imp 3291 89
imp 3292 104
imp 3285 3293
all 3294
all 3295
all 3296
spec 339 112 1290
spec 3297 17 3298
spec 3278 449 3299
spec 3262 362 3300
spec 3232 1 3301
* 2462 225
s 3303
= 2030 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 449
= 362 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
= 3203 2462
imp 3318 89
all 3319
imp 3320 89
+ 2558 1
= 3322 2558
imp 3323 89
all 3324
imp 3325 89
* 2558 362
s 3327
= 7 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 5
= 449 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 3341 3230
imp 3326 3342
spec 2875 449 1290
spec 3343 362 3344
spec 92 2029 1290
mp 3321 3345 3346
mp 3317 3347 1290
mp 3202 3302 3348
= 169 734
imp 3350 89
all 3351
imp 3352 89
* 1 734
+ 3354 17
= 225 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
subst 3362 5 449 1290 1290
mp 3190 3349 3363
subst 3175 362 1 3364 1290
subst 3155 449 5 3159 3365
mp 2481 1290 3366
intro 3367
mp 2809 3136 3368
intro 3369
dne 3370
intro 3371
intro 3372
gen 3373
gen 3374
mp 2485 1290 3375
mp 2504 3376 1290
intro 3377
mp 2507 2807 3378
intro 3379
mp 2510 2746 3380
intro 3381
mp 2744 2745 3382
intro 3383
intro 3384
mp 2533 1290 1290
intro 3386
intro 3387
mp 2535 1290 3388
intro 3389
dne 3390
mp 2533 3385 3391
intro 3392
mp 2504 1290 1290
intro 3394
intro 3395
mp 2535 1290 3396
intro 3397
dne 3398
mp 2504 3393 3399
intro 3400
mp 2536 3401 1290
mp 2703 1290 3402
intro 3403
gen 3404
mp 2538 1290 3405
intro 3406
dne 3407
mp 2648 1290 3408
intro 3409
gen 3410
mp 2541 2602 3411
intro 3412
dne 3413
intro 3414
mp 896 1290 1290
intro 3416
intro 3417
mp 978 1290 3418
intro 3419
dne 3420
mp 896 3415 3421
intro 3422
mp 976 1290 1290
intro 3424
intro 3425
mp 978 1290 3426
intro 3427
dne 3428
mp 976 3423 3429
intro 3430
mp 979 1290 1290
intro 3432
intro 3433
mp 981 1290 3434
intro 3435
dne 3436
mp 979 3431 3437
intro 3438
mp 357 1290 1290
intro 3440
intro 3441
mp 981 1290 3442
intro 3443
dne 3444
mp 357 3439 3445
intro 3446
mp 982 3447 1290
mp 2516 1290 3448
intro 3449
gen 3450
mp 984 1290 3451
intro 3452
dne 3453
mp 2461 1290 3454
intro 3455
gen 3456
mp 987 1290 3457
intro 3458
dne 3459
intro 3460
gen 3461
gen 3462
gen 3463
mp 1019 2423 3464
intro 3465
* 246 449
s 3467
= 7 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 5
= 501 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
imp 3481 89
all 3482
imp 948 89
all 3484
imp 3485 89
= 1749 285
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 283 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
all 3496
spec 442 362 1290
spec 3497 225 3498
spec 3486 5 3499
= 169 3468
imp 3501 89
all 3502
imp 3503 89
+ 3473 17
= 501 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3504 3510
imp 3511 89
* 223 501
s 3513
= 7 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 5
= 939 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
= 169 693
imp 3528 89
all 3529
imp 3530 89
* 1 693
+ 3532 17
= 362 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
= 7 693
imp 3541 89
all 3542
imp 3543 89
+ 3532 5
= 362 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
* 223 362
s 3553
= 169 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 17
= 449 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
= 7 3554
imp 3568 89
all 3569
imp 3570 89
+ 3559 5
= 449 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3571 3577
imp 3578 89
imp 3579 104
imp 3567 3580
* 226 449
s 3582
= 169 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 17
= 501 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
= 7 3583
imp 3597 89
all 3598
imp 3599 89
+ 3588 5
= 501 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3600 3606
imp 3607 89
imp 3608 104
imp 3596 3609
all 3610
* 246 501
s 3612
= 169 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 17
= 939 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
= 7 3613
imp 3627 89
all 3628
imp 3629 89
+ 3618 5
= 939 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 3638 104
imp 3626 3639
all 3640
all 3641
= 1749 314
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 312 3647
imp 3648 89
= 1749 326
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 325 3654
imp 3655 89
imp 3656 104
imp 3649 3657
all 3658
all 3659
all 3660
spec 339 225 1290
spec 3661 127 3662
spec 3642 17 3663
spec 3611 1 3664
spec 3581 5 3665
= 386 127
imp 3667 89
all 3668
imp 3669 89
= 224 225
imp 3671 89
all 3672
imp 3673 89
imp 3527 3579
imp 3674 3675
imp 900 2978
all 3677
spec 3678 17 1290
spec 3676 1 3679
mp 3670 3680 1290
mp 3481 3681 1290
mp 3552 3666 3682
mp 3540 3683 1290
subst 3527 1 5 3684 1290
mp 3512 1290 3685
intro 3686
gen 3687
mp 3483 3500 3688
intro 3689
dne 3690
intro 3691
intro 3692
intro 3693
gen 3694
gen 3695
gen 3696
gen 3697
gen 3698
gen 3699
gen 3700
mp 973 3466 3701
intro 3702
imp 677 636
imp 597 3704
all 3705
+ 225 17
+ 3707 1
= 3708 5
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
imp 3715 89
imp 597 3716
imp 3717 89
imp 3718 89
all 3719
+ 362 112
+ 3721 1
= 3722 5
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 639 3727
imp 3728 89
imp 3729 89
imp 597 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
spec 649 113 1290
spec 3735 5 3736
imp 948 292
imp 500 3738
all 3739
all 3740
imp 3741 89
imp 571 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 915 868
imp 900 3751
all 3752
all 3753
imp 3754 89
all 3755
= 8 225
imp 3757 89
all 3758
imp 3759 89
imp 3760 636
imp 597 3761
all 3762
imp 948 868
imp 500 3764
all 3765
all 3766
imp 3767 89
all 3768
imp 3769 89
imp 1927 3770
imp 3763 3771
imp 597 3772
+ 449 1
= 3774 5
imp 3775 89
all 3776
imp 3777 89
imp 2977 868
imp 805 3779
all 3780
all 3781
imp 3782 89
all 3783
imp 3784 89
imp 3778 3785
imp 639 3786
imp 597 3787
all 3788
+ 501 1
= 3790 5
imp 3791 89
all 3792
imp 3793 89
= 1984 813
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 811 3799
imp 3800 89
imp 3801 868
imp 805 3802
all 3803
all 3804
imp 3805 89
all 3806
imp 3807 89
imp 3794 3808
imp 639 3809
imp 597 3810
all 3811
all 3812
spec 881 127 1290
spec 3813 112 3814
spec 3789 17 3815
spec 3773 1 3816
mp 597 3817 1290
mp 3706 3818 1290
= 1336 3707
imp 3820 89
all 3821
imp 3822 89
= 1923 3721
imp 3824 89
all 3825
imp 3826 89
imp 3726 1927
imp 3827 3828
= 3774 17
imp 3830 89
all 3831
imp 3832 89
imp 108 3778
imp 3833 3834
all 3835
+ 127 5
spec 125 127 1290
spec 3836 3837 3838
spec 3829 1 3839
= 3837 3837
spec 3821 5 1290
refl 3837
law 3843
mp 3841 3842 3844
intro 3845
mp 3823 3840 3846
mp 3712 3847 1290
mp 1340 3819 3848
* 444 5
s 3850
= 1341 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 225
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
imp 2977 292
imp 2813 3865
all 3866
all 3867
imp 3868 89
imp 3864 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
* 226 112
s 3878
= 224 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 127
= 5 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
= 127 2522
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 2520 3897
imp 3898 89
= 112 2522
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 2520 3904
imp 3905 89
imp 3899 3906
imp 500 3907
all 3908
all 3909
imp 3910 89
imp 3892 3911
imp 3912 89
imp 3913 89
all 3914
imp 3760 725
imp 597 3916
all 3917
imp 1931 791
imp 597 3919
all 3920
* 444 127
s 3922
= 169 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 17
= 5 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
= 225 813
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 811 3941
imp 3942 89
imp 3943 827
imp 2813 3944
all 3945
all 3946
imp 3947 89
imp 3936 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 632 3953
imp 3921 3954
imp 787 3955
imp 632 681
imp 597 3957
all 3958
= 5 3533
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3531 3964
imp 3965 89
= 362 908
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 906 3971
imp 3972 89
= 112 908
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 906 3978
imp 3979 89
imp 3973 3980
imp 805 3981
all 3982
all 3983
imp 3984 89
imp 3966 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 677 3990
imp 3959 3991
imp 673 3992
all 3993
spec 843 1 1290
spec 842 5 3995
spec 3994 112 3996
spec 3956 17 3997
mp 593 3998 1290
mp 3918 3999 1290
= 3722 17
imp 4001 89
all 4002
imp 4003 89
= 113 3721
imp 4005 89
all 4006
imp 4007 89
+ 449 127
= 128 4009
imp 4010 89
all 4011
imp 4012 89
+ 4009 1
= 4014 5
imp 4015 89
all 4016
imp 4017 89
imp 4018 853
imp 4013 4019
= 1336 17
imp 4021 89
all 4022
imp 4023 89
imp 108 1340
imp 4024 4025
all 4026
spec 125 17 1290
spec 4027 3707 4028
spec 4020 5 4029
+ 17 225
= 4031 3707
spec 4006 225 1290
+ 1 112
= 113 4034
spec 15 17 1290
spec 4035 225 4036
mp 4032 4033 4037
intro 4038
mp 4008 4030 4039
mp 4004 4040 1290
mp 117 4000 4041
* 2029 5
s 4043
= 2016 4044
imp 4045 89
all 4046
imp 4047 89
* 1 4044
+ 4049 362
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4048 4055
imp 4056 89
= 169 939
imp 4058 89
all 4059
imp 4060 89
imp 3000 292
imp 4061 4062
all 4063
all 4064
imp 4065 89
imp 4057 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
spec 4072 1 1290
imp 948 3906
imp 500 4076
all 4077
all 4078
imp 4079 89
imp 3892 4080
imp 4081 89
spec 3872 17 1290
mp 3892 1290 1290
= 225 2894
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 2892 4089
imp 4090 89
= 127 2894
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 2892 4096
imp 4097 89
imp 4091 4098
imp 1700 4099
= 225 908
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 906 4105
imp 4106 89
imp 3973 4107
imp 4061 4108
all 4109
spec 4110 5 1290
spec 4100 1 4111
mp 500 4112 1290
* 246 939
s 4114
= 7 4115
imp 4116 89
all 4117
imp 4118 89
* 1 4115
+ 4120 5
= 1749 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4119 4126
imp 4127 89
imp 4128 4091
imp 1700 4129
imp 3000 3973
imp 4061 4131
all 4132
spec 4133 5 1290
spec 4130 1 4134
mp 500 4135 1290
mp 948 4136 1290
mp 3899 4113 4137
intro 4138
intro 4139
gen 4140
gen 4141
mp 4079 4084 4142
intro 4143
mp 4082 4083 4144
intro 4145
mp 3874 4075 4146
intro 4147
intro 4148
mp 3910 1290 1290
intro 4150
intro 4151
mp 3912 1290 4152
intro 4153
dne 4154
mp 3910 4149 4155
intro 4156
intro 4084
intro 4158
mp 3912 1290 4159
intro 4160
dne 4161
mp 3892 4157 4162
intro 4163
mp 3913 4164 1290
mp 4074 1290 4165
intro 4166
gen 4167
mp 3915 4042 4168
intro 4169
dne 4170
mp 3877 1290 4171
intro 4172
gen 4173
mp 3756 3849 4174
intro 4175
dne 4176
intro 4177
mp 3712 1290 1290
intro 4179
intro 4180
mp 3714 1290 4181
intro 4182
dne 4183
mp 3712 4178 4184
intro 4185
mp 3706 1290 1290
intro 4187
intro 4188
mp 3714 1290 4189
intro 4190
dne 4191
mp 3706 4186 4192
intro 4193
mp 3715 1290 1290
intro 4195
intro 4196
mp 3717 1290 4197
intro 4198
dne 4199
mp 3715 4194 4200
intro 4201
mp 597 1290 1290
intro 4203
intro 4204
mp 3717 1290 4205
intro 4206
dne 4207
mp 597 4202 4208
intro 4209
mp 3718 4210 1290
mp 3750 1290 4211
intro 4212
gen 4213
mp 3720 3737 4214
intro 4215
dne 4216
gen 4217
gen 4218
gen 4219
gen 4220
mp 932 3703 4221
intro 4222
= 169 127
imp 4224 89
all 4225
imp 4226 89
imp 915 3906
imp 4227 4228
all 4229
all 4230
imp 4231 89
all 4232
imp 4233 89
imp 632 4234
all 4235
= 25 17
imp 4237 89
all 4238
imp 4239 89
spec 4235 5 1290
spec 92 5 1290
mp 4240 4241 4242
intro 4243
= 169 223
imp 4245 89
all 4246
imp 4247 89
imp 4248 4228
all 4249
all 4250
imp 4251 89
all 4252
imp 4253 89
imp 732 4254
imp 4235 4255
all 4256
imp 361 869
all 4258
all 4259
imp 4260 89
all 4261
imp 4262 89
imp 2385 4263
ind 4235
= 0 285
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 283 4270
imp 4271 89
imp 2529 4272
imp 361 4273
all 4274
all 4275
spec 4261 0 1290
mp 4276 4277 2411
intro 4278
intro 4279
mp 4264 4265 4280
mp 632 1290 1290
= 169 226
imp 4283 89
all 4284
imp 4285 89
imp 948 827
imp 4286 4287
all 4288
all 4289
imp 4290 89
all 4291
imp 4292 89
imp 2901 89
all 4294
imp 915 89
all 4296
imp 4297 89
= 939 285
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 283 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
all 4308
spec 442 225 1290
spec 4309 127 4310
spec 4298 5 4311
imp 2977 3980
imp 448 4313
all 4314
all 4315
imp 4316 89
all 4317
imp 4318 89
* 223 225
s 4320
= 169 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 17
= 5 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
imp 4107 3980
imp 900 4335
all 4336
all 4337
imp 4338 89
imp 4334 4339
imp 4340 89
imp 4341 89
all 4342
= 59 362
imp 4344 89
all 4345
imp 4346 89
imp 3760 4347
imp 597 4348
all 4349
* 226 362
s 4351
= 169 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 17
= 5 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
= 362 941
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 938 4370
imp 4371 89
= 112 941
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 938 4377
imp 4378 89
imp 4372 4379
imp 500 4380
all 4381
all 4382
imp 4383 89
imp 4365 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 3760 4389
imp 4350 4390
imp 1866 4391
= 415 362
imp 4393 89
all 4394
imp 4395 89
= 59 449
imp 4397 89
all 4398
imp 4399 89
imp 632 4400
imp 597 4401
all 4402
= 5 3505
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 3504 4408
imp 4409 89
= 449 2970
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 2968 4415
imp 4416 89
= 112 2970
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 2968 4422
imp 4423 89
imp 4417 4424
imp 805 4425
all 4426
all 4427
imp 4428 89
imp 4410 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 1931 4434
imp 4403 4435
imp 4396 4436
all 4437
= 501 813
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 811 4443
imp 4444 89
imp 4445 827
imp 805 4446
all 4447
all 4448
imp 4449 89
imp 801 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 632 4455
imp 794 4456
imp 787 4457
all 4458
all 4459
spec 843 5 1290
spec 4460 112 4461
spec 4438 17 4462
spec 4392 1 4463
mp 673 4464 1290
= 8 449
imp 4466 89
all 4467
imp 4468 89
imp 4469 4347
imp 597 4470
spec 4471 1 1290
mp 597 4472 1290
= 128 362
imp 4474 89
all 4475
imp 4476 89
= 25 225
imp 4478 89
all 4479
imp 4480 89
imp 1340 108
imp 4481 4482
spec 125 1 1290
spec 124 112 4484
spec 4483 225 4485
mp 677 4486 1290
mp 4477 4487 1290
mp 1931 4473 4488
intro 4489
intro 4490
gen 4491
mp 684 4465 4492
= 3774 127
imp 4494 89
all 4495
imp 4496 89
imp 3794 108
imp 3119 4498
spec 124 362 4484
spec 4499 112 4500
* 223 449
s 4502
= 7 4503
imp 4504 89
all 4505
imp 4506 89
* 1 4503
+ 4508 5
= 501 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4507 4514
imp 4515 89
= 8 501
imp 4517 89
all 4518
imp 4519 89
imp 4516 4520
= 8 939
imp 4522 89
all 4523
imp 4524 89
imp 948 4525
all 4526
= 8 1749
imp 4528 89
all 4529
imp 4530 89
imp 3493 4531
all 4532
all 4533
spec 848 362 1290
spec 4534 225 4535
spec 4527 17 4536
spec 4521 1 4537
mp 2901 4538 1290
mp 4469 4501 4539
mp 4497 4540 1290
mp 677 4493 4541
imp 3000 4379
imp 2427 4543
all 4544
all 4545
imp 4546 89
all 4547
imp 4548 89
spec 4547 1 1290
= 5 225
imp 4551 89
= 386 449
imp 4553 89
all 4554
imp 4555 89
= 362 3631
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 3630 4561
imp 4562 89
= 127 3631
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 3630 4568
imp 4569 89
imp 4563 4570
imp 4556 4571
= 225 2970
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 2968 4577
imp 4578 89
imp 4417 4579
imp 2813 4580
all 4581
spec 4582 5 1290
spec 4572 1 4583
mp 900 4584 1290
* 246 1749
s 4586
= 7 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 5
= 1984 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
imp 4600 4563
imp 4556 4601
imp 3024 4417
imp 2813 4603
all 4604
spec 4605 5 1290
spec 4602 1 4606
mp 900 4607 1290
mp 2977 4608 1290
mp 4107 4585 4609
intro 4610
= 25 362
imp 4612 89
all 4613
imp 4614 89
spec 3121 225 3122
spec 3128 225 3129
mp 448 4617 1290
mp 4615 4616 4618
mp 4552 4619 1290
mp 900 4611 4620
mp 3980 1290 4621
intro 4622
* 6 501
s 4624
= 169 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 17
= 127 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
subst 3156 5 225 1290 3158
* 444 939
s 4640
= 7 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 5
= 1749 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
* 2029 501
s 4655
= 7 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 5
= 127 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
= 224 4641
imp 4670 89
all 4671
imp 4672 89
+ 4646 127
= 1749 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
* 2029 1749
s 4682
= 1341 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 225
= 1984 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
= 7 4683
imp 4697 89
all 4698
imp 4699 89
+ 4688 5
= 1984 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4700 4706
imp 4707 89
= 127 1
imp 4708 4709
imp 4696 4710
* 2462 1984
s 4712
= 169 4713
imp 4714 89
all 4715
imp 4716 89
* 1 4713
+ 4718 17
= 2957 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4717 4724
imp 4725 89
= 7 4713
imp 4727 89
all 4728
imp 4729 89
+ 4718 5
= 2957 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 104
imp 4726 4739
all 4740
* 246 2957
s 4742
= 169 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 17
= 3055 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
= 7 4743
imp 4757 89
all 4758
imp 4759 89
+ 4748 5
= 3055 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4760 4766
imp 4767 89
imp 4768 104
imp 4756 4769
all 4770
all 4771
= 3076 314
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 312 4777
imp 4778 89
= 3076 326
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 325 4784
imp 4785 89
imp 4786 104
imp 4779 4787
all 4788
all 4789
all 4790
spec 339 939 1290
spec 4791 501 4792
spec 4772 225 4793
spec 4741 112 4794
spec 4711 1 4795
mp 4681 4796 1290
mp 4654 4797 1290
subst 4669 112 1 4798 1290
intro 4799
* 6 1749
s 4801
= 169 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 17
= 1984 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
= 1 362
refl 225
law 4817
subst 4816 225 5 4639 4818
subst 4815 5 225 4819 1290
mp 4654 4800 4820
subst 4638 225 5 4639 4821
mp 3980 1290 4822
intro 4823
mp 4552 4623 4824
intro 4825
dne 4826
intro 4827
intro 4828
gen 4829
gen 4830
mp 4316 4550 4831
intro 4832
intro 4833
mp 4338 1290 1290
intro 4835
intro 4836
mp 4340 1290 4837
intro 4838
dne 4839
mp 4338 4834 4840
intro 4841
mp 4334 1290 1290
intro 4843
intro 4844
mp 4340 1290 4845
intro 4846
dne 4847
mp 4334 4842 4848
intro 4849
mp 4341 4850 1290
mp 4549 1290 4851
intro 4852
gen 4853
mp 4343 4542 4854
intro 4855
dne 4856
mp 4319 1290 4857
intro 4858
gen 4859
mp 4295 4312 4860
intro 4861
dne 4862
mp 4293 1290 4863
intro 4864
gen 4865
mp 4233 4282 4866
intro 4867
dne 4868
intro 4869
= 25 168
imp 4871 89
all 4872
imp 4873 89
imp 186 108
imp 4874 4875
spec 124 193 4484
spec 4876 17 4877
spec 102 1 1290
mp 102 4878 4879
mp 732 4880 1290
mp 632 4870 4881
intro 4882
intro 4883
gen 4884
mp 4257 4281 4885
mp 4236 4244 4886
intro 4887
intro 4888
intro 4889
gen 4890
gen 4891
gen 4892
gen 4893
mp 882 4223 4894
intro 4895
mp 289 1290 1290
intro 4897
intro 4898
mp 291 1290 4899
intro 4900
dne 4901
+ 5 284
= 4903 127
spec 4479 284 1290
* 5 308
+ 17 4906
= 4907 1
subst 2065 127 285 1290 2067
= 25 42
spec 15 5 1290
spec 4910 284 4911
subst 4908 285 127 4909 4912
mp 4904 4905 4913
intro 4914
mp 4481 1290 4915
intro 4916
gen 4917
mp 288 4902 4918
intro 4919
dne 4920
intro 4921
gen 4922
gen 4923
gen 4924
gen 4925
mp 849 4896 4926
intro 4927
s 2008
* 4929 1
* 4321 17
s 4931
= 4930 4932
imp 4933 89
all 4934
imp 4935 89
imp 1126 4936
all 4937
imp 4938 89
all 4939
imp 204 681
imp 597 4941
all 4942
* 6 362
s 4944
* 4945 1
* 2888 17
s 4947
= 4946 4948
imp 4949 89
all 4950
imp 4951 89
imp 732 4952
all 4953
imp 4954 89
all 4955
imp 4956 89
imp 4943 4957
imp 673 4958
spec 749 17 1290
spec 4959 5 4960
mp 787 4961 1290
mp 794 4962 1290
= 386 4321
imp 4964 89
all 4965
imp 4966 89
+ 4326 112
= 5 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4967 4973
imp 4974 89
imp 915 3980
imp 900 4976
all 4977
all 4978
imp 4979 89
imp 4975 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
* 308 5
s 4986
* 307 225
+ 4988 17
* 4987 4989
+ 225 4990
= 4991 314
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 312 4996
imp 4997 89
* 4352 112
s 4999
* 4351 449
+ 5001 127
* 5000 5002
+ 449 5003
= 5004 813
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 811 5009
imp 5010 89
imp 820 5011
imp 805 5012
all 5013
all 5014
imp 5015 89
imp 4998 5016
imp 5017 89
s 293
* 278 127
+ 5020 5
* 5019 5021
+ 127 5022
spec 4983 5023 1290
= 25 307
imp 5025 89
all 5026
imp 5027 89
imp 121 3127
spec 175 5 1290
spec 5029 278 5030
= 128 307
imp 5032 89
all 5033
imp 5034 89
= 25 127
imp 5036 89
all 5037
imp 5038 89
imp 1340 121
imp 1918 5040
= 128 17
imp 5042 89
all 5043
imp 5044 89
imp 108 853
imp 5045 5046
all 5047
spec 125 5 1290
spec 5048 112 5049
spec 5041 278 5050
mp 5039 5051 1290
+ 2770 1
= 5053 307
imp 5054 89
all 5055
imp 5056 89
= 128 2770
imp 5058 89
all 5059
imp 5060 89
* 51 225
= 1336 5062
imp 5063 89
all 5064
imp 5065 89
+ 5062 1
= 5067 5
imp 5068 89
all 5069
imp 5070 89
imp 5071 1340
imp 5066 5072
= 1923 17
imp 5074 89
all 5075
imp 5076 89
imp 108 1927
imp 5077 5078
all 5079
spec 125 112 1290
spec 5080 2747 5081
spec 5073 278 5082
= 112 2747
imp 4709 1340
spec 110 112 1290
spec 5085 2747 5086
= 1 2770
spec 56 112 1290
refl 2747
law 5090
subst 5088 2747 112 5089 5091
mp 5084 5087 5092
mp 5061 5083 5093
= 128 127
imp 5095 89
all 5096
imp 5097 89
= 5067 231
imp 5099 89
all 5100
imp 5101 89
imp 1340 5102
imp 1875 5103
= 415 226
imp 5105 89
all 5106
imp 5107 89
+ 2785 1
= 5109 521
imp 5110 89
all 5111
imp 5112 89
imp 108 5113
imp 5108 5114
all 5115
= 5109 148
imp 5117 89
all 5118
imp 5119 89
imp 108 5120
imp 787 5121
all 5122
all 5123
spec 157 51 1290
spec 5124 168 5125
spec 5116 112 5126
spec 5104 112 5127
spec 419 17 1290
mp 1871 5128 5129
spec 92 112 1290
mp 5098 5130 5131
mp 5057 5094 5132
mp 5035 5052 5133
mp 5028 5031 5134
mp 312 1290 5135
* 1 5021
+ 5137 127
* 5138 279
+ 5139 5
= 5023 5140
spec 4993 5138 1290
s 764
* 5143 4989
+ 225 5144
* 1 4989
+ 5146 225
* 5147 308
+ 5148 17
= 5145 5149
* 4321 1
s 5151
* 4320 362
+ 5153 5
* 5152 5154
+ 362 5155
* 1 5154
+ 5157 362
* 5158 4321
+ 5159 5
= 5156 5160
all 5161
* 4352 1
s 5163
* 4351 17
+ 5165 5
* 5164 5166
+ 17 5167
* 1 5166
+ 5169 17
* 5170 4352
+ 5171 5
= 5168 5172
all 5173
all 5174
spec 762 278 1290
spec 5175 127 5176
spec 5162 5 5177
spec 5150 1 5178
mp 5141 5142 5179
intro 5180
mp 4995 5136 5181
intro 5182
mp 4998 1290 5183
* 807 1
= 5185 5003
imp 5186 89
all 5187
imp 5188 89
* 3468 1
= 5190 5
imp 5191 89
all 5192
imp 5193 89
+ 501 5
= 5195 3505
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 3504 5200
imp 5201 89
imp 5194 5202
imp 3512 5203
+ 5153 112
* 4932 5205
= 169 3514
imp 5207 89
all 5208
imp 5209 89
+ 3519 17
= 939 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
* 3514 1
= 5219 5
imp 5220 89
all 5221
imp 5222 89
+ 939 5
= 5224 5211
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5210 5229
imp 5230 89
imp 5223 5231
imp 5218 5232
all 5233
= 169 4115
imp 5235 89
all 5236
imp 5237 89
+ 4120 17
= 1749 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5238 5244
imp 5245 89
* 4115 1
= 5247 5
imp 5248 89
all 5249
imp 5250 89
+ 1749 5
= 5252 5239
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5238 5257
imp 5258 89
imp 5251 5259
imp 5246 5260
all 5261
all 5262
= 1984 314
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 312 5268
imp 5269 89
+ 1984 5
= 5271 314
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 312 5276
imp 5277 89
imp 768 5278
imp 5270 5279
all 5280
all 5281
all 5282
spec 782 362 1290
spec 5283 225 5284
spec 5263 5 5285
spec 5234 1 5286
spec 5204 5206 5287
mp 820 5288 1290
= 5185 5000
imp 5290 89
all 5291
imp 5292 89
* 444 449
s 5294
* 5295 127
s 5296
= 5190 5297
imp 5298 89
all 5299
imp 5300 89
* 5297 5
= 5190 5302
imp 5303 89
all 5304
imp 5305 89
imp 5301 5306
= 5219 17
imp 5308 89
all 5309
imp 5310 89
= 5219 69
imp 5312 89
all 5313
imp 5314 89
imp 5311 5315
all 5316
spec 617 4929 1290
spec 5317 4932 5318
spec 5307 5205 5319
* 6 449
s 5321
* 5322 1
= 5323 5297
imp 5324 89
all 5325
imp 5326 89
imp 1657 5327
spec 5328 5 1290
mp 805 5329 1290
mp 5293 5320 5330
mp 5189 5289 5331
intro 5332
intro 5333
gen 5334
gen 5335
mp 5015 5184 5336
intro 5337
mp 5018 5024 5338
intro 5339
mp 4985 1290 5340
intro 5341
gen 5342
mp 4940 4963 5343
intro 5344
dne 5345
intro 5346
intro 5347
intro 5348
gen 5349
gen 5350
gen 5351
gen 5352
mp 844 4928 5353
intro 5354
mp 312 1290 1290
intro 5356
intro 5357
mp 320 1290 5358
intro 5359
dne 5360
mp 312 1290 5361
mp 318 1290 1290
intro 5363
intro 5364
mp 320 1290 5365
intro 5366
dne 5367
+ 362 17
= 5369 4968
imp 5370 89
all 5371
imp 5372 89
= 5151 17
imp 5374 89
all 5375
+ 449 112
+ 4357 127
= 5377 5378
imp 5379 89
all 5380
imp 5381 89
* 8 4321
+ 5383 112
= 5369 5384
spec 5380 8 1290
* 18 4352
+ 5387 127
= 4034 5388
* 5 4321
+ 5390 112
= 1 449
refl 362
law 5393
subst 5392 362 5391 1290 5394
* 17 4352
+ 5396 127
+ 5397 1
= 5398 5388
* 4352 5
= 1 5400
refl 5151
law 5402
subst 5401 5151 17 1290 5403
subst 1559 17 5151 5404 1561
+ 5397 5400
= 5406 1
* 127 225
* 1 5408
* 5 5408
+ 1020 112
+ 5410 5411
+ 5 5412
+ 2128 5413
+ 5409 5414
+ 1 5415
= 1 5388
= 5388 1
+ 5410 1020
+ 5 5419
+ 2128 5420
+ 5409 5421
+ 1 5422
+ 5423 112
* 225 362
* 5 5425
* 17 5425
* 17 362
+ 5427 5428
+ 17 5429
+ 363 5430
+ 5426 5431
+ 5 5432
+ 5433 127
= 5434 1
+ 5422 112
+ 1 5436
+ 5432 127
+ 5 5438
= 5439 8
= 5438 1
+ 5421 112
+ 5409 5442
+ 5431 127
+ 5426 5444
+ 5426 1
= 5445 5446
= 5444 1
+ 5420 112
+ 2128 5449
+ 5430 127
+ 363 5451
+ 363 1
= 5452 5453
= 5451 1
+ 5419 112
+ 5 5456
+ 5429 127
+ 17 5458
= 5459 25
+ 5429 1
+ 5428 1
+ 5427 5462
= 5461 5463
* 362 449
* 112 5465
+ 5466 5
+ 5467 1
+ 5466 8
= 5468 5469
all 5470
spec 23 5410 1290
spec 5471 1020 5472
spec 5464 112 5473
refl 5457
law 5475
subst 5460 5456 5412 5474 5476
+ 5430 1
+ 17 5461
= 5478 5479
+ 112 8
= 159 5481
all 5482
spec 23 5 1290
spec 5483 5419 5484
spec 5480 112 5485
subst 5455 5457 5413 5477 5486
refl 5450
law 5488
subst 5454 5449 5413 5487 5489
+ 5431 1
+ 363 5478
= 5491 5492
* 17 449
+ 5494 5
+ 5495 1
+ 5494 8
= 5496 5497
all 5498
spec 23 2128 1290
spec 5499 5420 5500
spec 5493 112 5501
subst 5448 5450 5414 5490 5502
refl 5443
law 5504
subst 5447 5442 5414 5503 5505
+ 5432 1
+ 5426 5491
= 5507 5508
* 17 5465
+ 5510 5
+ 5511 1
+ 5510 8
= 5512 5513
all 5514
spec 23 5409 1290
spec 5515 5421 5516
spec 5509 112 5517
subst 5441 5443 5415 5506 5518
refl 5437
law 5520
subst 5440 5436 5415 5519 5521
+ 5433 1
+ 5 5507
= 5523 5524
spec 23 1 1290
spec 22 5422 5526
spec 5525 112 5527
subst 5435 5437 5416 5522 5528
= 5388 2052
= 5387 1
+ 5408 225
+ 51 5532
* 13 5533
+ 5 17
+ 5425 362
+ 51 5536
* 5535 5537
= 5538 1
+ 5409 2128
+ 1 5540
+ 5541 5420
+ 5426 363
+ 5 5543
+ 5544 5430
= 5545 1
+ 5540 5420
+ 1 5547
+ 5543 5430
+ 5 5549
= 5550 8
+ 5543 1
+ 5426 5453
= 5552 5553
spec 5515 2128 5516
spec 5554 5420 5555
refl 5548
law 5557
subst 5551 5547 5422 5556 5558
+ 5544 1
+ 5 5552
= 5560 5561
spec 22 5540 5526
spec 5562 5420 5563
subst 5546 5548 5423 5559 5564
* 1 5533
* 5 5533
+ 5566 5567
* 5 5537
* 17 5537
+ 5569 5570
= 5571 1
+ 5541 5567
+ 5544 5570
= 5574 5560
= 5570 1
* 5 51
* 5 5532
+ 5577 5578
* 17 51
* 17 5536
+ 5580 5581
= 5582 1
+ 5 5578
+ 17 5581
= 5585 25
+ 5425 1
* 17 5587
+ 5427 70
= 5588 5589
* 112 8
+ 148 606
= 5591 5592
all 5593
spec 74 5 1290
spec 5594 5408 5595
spec 5590 225 5596
refl 5584
law 5598
subst 5586 5578 5419 5597 5599
+ 1 5581
= 5582 5601
spec 53 5 1290
refl 5579
law 5604
subst 5602 5577 5 5603 5605
subst 5583 5584 5420 5600 5606
* 17 415
+ 5580 70
= 5608 5609
spec 5594 51 5595
spec 5610 5532 5611
subst 5576 5579 5420 5607 5612
refl 5573
law 5614
subst 5575 5567 5420 5613 5615
+ 1 5570
= 5571 5617
= 5569 1
* 1 5532
+ 52 5620
* 5 5536
+ 5577 5622
= 5623 1
+ 1 5620
+ 5 5622
= 5626 8
* 5 5587
+ 5426 59
= 5628 5629
spec 74 1 1290
spec 73 5408 5631
spec 5630 225 5632
refl 5625
law 5634
subst 5627 5620 5540 5633 5635
+ 1 5622
= 5623 5637
spec 53 1 1290
refl 5621
law 5640
subst 5638 52 1 5639 5641
subst 5624 5625 5541 5636 5642
* 5 415
+ 5577 59
= 5644 5645
spec 73 51 5631
spec 5646 5532 5647
subst 5619 5621 5541 5643 5648
refl 5568
law 5650
subst 5618 5566 5541 5649 5651
subst 5572 5573 5542 5616 5652
* 5535 1
+ 59 70
= 5654 5655
spec 80 1 1290
spec 79 5 5657
spec 5656 5533 5658
subst 5539 5568 5542 5653 5659
subst 5539 5542 5423 5565 5660
* 13 4321
* 5535 4352
= 5663 5654
= 4352 1
+ 5532 51
+ 5536 51
= 5667 1
+ 51 225
+ 5408 5669
+ 5425 415
+ 51 5587
= 5671 5672
+ 5465 8
+ 5465 1
+ 5 5675
= 5674 5676
all 5677
spec 34 5408 1290
spec 5678 51 5679
spec 5673 225 5680
+ 225 51
+ 5408 5682
+ 362 51
+ 5425 5684
= 5685 5587
+ 1 362
= 1923 5687
spec 15 225 1290
spec 5688 51 5689
refl 5683
law 5691
subst 5686 5682 5669 5690 5692
+ 5536 1
+ 5425 1923
= 5694 5695
+ 5465 5
+ 5697 1
= 5698 5674
all 5699
spec 23 5408 1290
spec 5700 225 5701
spec 5696 51 5702
subst 5668 5683 5670 5693 5703
subst 5668 5670 5533 5681 5704
s 5532
= 1 5667
+ 5532 0
s 5708
+ 5536 0
s 5710
= 5711 193
add0 5532
law 5713
refl 5709
law 5715
subst 5712 5708 5532 5714 5716
addS 5532 0
law 5718
subst 5668 5709 5706 5717 5719
refl 5666
law 5721
subst 5707 5666 5706 5720 5722
= 4352 193
= 4351 1
+ 51 127
* 5726 225
* 5669 362
= 5728 1
+ 225 5408
spec 5688 5408 5689
+ 5062 5408
* 51 362
+ 5733 5425
+ 1 5425
= 5734 5735
spec 56 225 1290
refl 5732
law 5738
subst 5736 5062 225 5737 5739
* 5669 1
* 225 1
+ 55 5742
= 5741 5743
+ 51 5
* 5745 1
+ 55 59
= 5746 5747
all 5748
spec 80 51 1290
spec 5749 127 5750
spec 5744 225 5751
subst 5729 5732 5730 5740 5752
subst 5729 5730 5532 5731 5753
* 1 362
= 4351 5755
= 226 1
+ 127 51
= 1336 2055
spec 15 127 1290
spec 5759 51 5760
= 1 5682
= 5682 1
+ 127 0
s 5764
+ 225 0
s 5766
= 5767 193
add0 127
law 5769
refl 5765
law 5771
subst 5768 5764 127 5770 5772
addS 127 0
law 5774
subst 5763 5765 223 5773 5775
refl 5758
law 5777
subst 5762 5758 223 5776 5778
subst 5757 5758 5726 5761 5779
refl 4320
law 5781
subst 5756 223 5726 5780 5782
subst 5725 5727 5532 5754 5783
refl 4321
law 5785
subst 5724 4320 5532 5784 5786
subst 5665 5706 5666 5723 5787
subst 5665 5666 5533 5705 5788
refl 5662
law 5790
subst 5664 4321 5533 5789 5791
= 5387 4357
spec 4910 1 4911
refl 5383
law 5795
subst 5793 8 13 5794 5796
subst 5531 5662 5534 5792 5797
subst 5531 5534 5423 5661 5798
refl 5384
law 5800
subst 5530 5383 5423 5799 5801
subst 5418 5424 5416 5529 5802
subst 5417 5384 5416 5803 5801
+ 5413 5541
+ 5428 127
+ 5427 5806
+ 17 5807
+ 5808 5544
= 5809 1
+ 2128 5412
+ 5409 5811
+ 1 5812
+ 5 5813
+ 363 5807
+ 5426 5815
+ 5 5816
+ 17 5817
= 5818 1
+ 5 5812
+ 1 5820
+ 17 5816
+ 5 5822
= 5823 8
= 5822 1
+ 5 5811
+ 5409 5826
+ 17 5815
+ 5426 5828
= 5829 5446
+ 17 5453
+ 363 25
= 5831 5832
+ 5 113
= 5481 5834
all 5835
spec 34 5 1290
spec 5836 2128 5837
spec 5833 5412 5838
refl 5827
law 5840
subst 5830 5826 5414 5839 5841
+ 17 5446
+ 5426 25
= 5843 5844
spec 5836 5409 5837
spec 5845 5811 5846
subst 5825 5827 5415 5842 5847
refl 5821
law 5849
subst 5824 5820 5415 5848 5850
spec 5836 1 5837
spec 32 5812 5852
subst 5819 5821 5416 5851 5853
+ 5412 5541
+ 5 5855
+ 5807 5544
+ 17 5857
= 5858 25
= 5857 1
+ 2128 5411
+ 5409 5861
+ 1 5862
+ 5410 5863
+ 363 5806
+ 5426 5865
+ 5 5866
+ 5427 5867
= 5868 1
+ 5410 5862
+ 1 5870
+ 5427 5866
+ 5 5872
= 5873 8
= 5872 1
+ 5410 5861
+ 5409 5876
+ 5427 5865
+ 5426 5878
= 5879 5446
+ 5427 5453
+ 5427 1
+ 363 5882
= 5881 5883
+ 5466 1
+ 5 5885
= 5469 5886
all 5887
spec 34 5410 1290
spec 5888 2128 5889
spec 5884 5411 5890
refl 5877
law 5892
subst 5880 5876 5811 5891 5893
+ 5427 5446
+ 5426 5882
= 5895 5896
spec 5888 5409 5889
spec 5897 5861 5898
subst 5875 5877 5812 5894 5899
refl 5871
law 5901
subst 5874 5870 5812 5900 5902
+ 5427 8
+ 5 5882
= 5904 5905
spec 5888 1 5889
spec 5906 5862 5907
subst 5869 5871 5813 5903 5908
+ 5411 5541
+ 5410 5910
+ 5806 5544
+ 5427 5912
= 5913 5882
= 5912 1
+ 2128 112
+ 5409 5916
+ 1 5917
+ 1020 5918
+ 363 127
+ 5426 5920
+ 5 5921
+ 5428 5922
= 5923 1
+ 1020 5917
+ 1 5925
+ 5428 5921
+ 5 5927
= 5928 8
= 5927 1
+ 1020 5916
+ 5409 5931
+ 5428 5920
+ 5426 5933
= 5934 5446
+ 5428 5453
+ 363 5462
= 5936 5937
* 112 449
+ 5939 8
+ 5939 1
+ 5 5941
= 5940 5942
all 5943
spec 34 1020 1290
spec 5944 2128 5945
spec 5938 112 5946
refl 5932
law 5948
subst 5935 5931 5861 5947 5949
+ 5428 5446
+ 5426 5462
= 5951 5952
spec 5944 5409 5945
spec 5953 5916 5954
subst 5930 5932 5862 5950 5955
refl 5926
law 5957
subst 5929 5925 5862 5956 5958
+ 5428 8
+ 5 5462
= 5960 5961
spec 5944 1 5945
spec 5962 5917 5963
subst 5924 5926 5863 5959 5964
+ 112 5541
+ 1020 5966
+ 127 5544
+ 5428 5968
= 5969 5462
= 5968 1
+ 112 5540
+ 1 5972
+ 127 5543
+ 5 5974
= 5975 8
= 5974 1
+ 112 2128
+ 5409 5978
+ 127 363
+ 5426 5980
= 5981 5446
= 128 2052
spec 15 112 1290
spec 5983 2128 5984
refl 5979
law 5986
subst 5982 5978 5916 5985 5987
+ 127 5446
+ 5426 128
= 5989 5990
+ 225 8
+ 5 1336
= 5992 5993
all 5994
spec 34 112 1290
spec 5995 5409 5996
spec 5991 2128 5997
subst 5977 5979 5917 5988 5998
refl 5973
law 6000
subst 5976 5972 5917 5999 6001
+ 127 8
+ 5 128
= 6003 6004
spec 5995 1 5996
spec 6005 5540 6006
subst 5971 5973 5918 6002 6007
refl 5967
law 6009
subst 5970 5966 5918 6008 6010
+ 5806 1
+ 5428 128
= 6012 6013
+ 5939 5
+ 6015 1
= 6016 5940
all 6017
spec 23 1020 1290
spec 6018 112 6019
spec 6014 5541 6020
subst 5915 5967 5919 6011 6021
subst 5915 5919 5863 5965 6022
refl 5911
law 6024
subst 5914 5910 5863 6023 6025
+ 5807 1
+ 5427 6012
= 6027 6028
spec 5471 5411 5472
spec 6029 5541 6030
subst 5860 5911 5864 6026 6031
subst 5860 5864 5813 5909 6032
refl 5856
law 6034
subst 5859 5855 5813 6033 6035
+ 5808 1
+ 17 6027
= 6037 6038
spec 5483 5412 5484
spec 6039 5541 6040
subst 5810 5856 5814 6036 6041
subst 5810 5814 5416 5854 6042
+ 5413 5151
+ 5808 5400
= 6045 6037
= 5400 1
* 5533 1
* 5537 5
= 6049 1
* 5532 1
+ 55 6051
* 5536 5
+ 343 6053
= 6054 1
+ 1 6051
+ 5 6053
= 6057 8
= 6053 1
* 5408 1
+ 6060 5742
* 5425 5
+ 6062 1683
= 6063 1
+ 5409 5742
+ 5426 1683
= 6066 5446
* 362 1
= 6068 5755
spec 66 225 1290
spec 6069 1 6070
refl 6065
law 6072
subst 6067 5742 2128 6071 6073
+ 1 1683
= 6063 6075
= 6062 1
* 127 2128
* 225 363
= 6079 1
* 1 127
* 6081 225
* 1020 1
* 5 5742
= 6083 6084
spec 86 1 1290
spec 85 127 6086
spec 6085 225 6087
* 127 1
* 6089 225
* 225 5
* 6091 362
= 6092 5755
= 5742 2128
spec 66 127 1290
spec 6094 1 6095
refl 6090
law 6097
subst 6093 6089 6081 6096 6098
= 1 6092
* 6091 1
* 225 59
= 6101 6102
* 1683 1
* 362 59
= 6104 6105
all 6106
spec 86 127 1290
spec 6107 1 6108
spec 6103 225 6109
subst 6100 6090 6078 6110 6098
subst 6080 6090 6082 6099 6111
subst 6080 6082 5409 6088 6112
* 127 5742
* 225 1683
= 6115 5742
refl 6114
law 6117
subst 6116 5742 2128 6071 6118
* 5425 1
* 225 6068
= 6120 6121
spec 6107 225 6108
spec 6122 1 6123
subst 6077 6114 6078 6119 6124
subst 6077 6078 5409 6113 6125
refl 6061
law 6127
subst 6076 6060 5409 6126 6128
subst 6064 6065 5540 6074 6129
* 5536 1
+ 6120 6068
= 6131 6132
* 5697 1
* 5465 1
+ 6135 59
= 6134 6136
all 6137
spec 80 5408 1290
spec 6138 225 6139
spec 6133 1 6140
subst 6059 6061 5540 6130 6141
refl 6056
law 6143
subst 6058 6051 5540 6142 6144
+ 1 6053
= 6054 6146
refl 6052
law 6148
subst 6147 55 1 2166 6149
subst 6055 6056 5541 6145 6150
* 5537 1
+ 55 6131
= 6152 6153
spec 5749 5532 5750
spec 6154 1 6155
subst 6050 6052 5541 6151 6156
= 5400 64
subst 6158 4321 5533 5789 5403
subst 6047 6048 5541 6157 6159
refl 6044
law 6161
subst 6046 5151 5541 6160 6162
+ 1 5400
= 5406 6164
= 5397 1
= 5397 2052
= 5396 1
= 5396 70
refl 5390
law 6170
subst 6169 4321 5533 5789 6171
subst 6168 5567 5420 5613 6172
refl 5391
law 6174
subst 6167 5390 5420 6173 6175
subst 6166 5449 5413 5487 6176
+ 5391 5151
refl 6178
law 6179
subst 6165 5391 5413 6177 6180
subst 5407 6044 5805 6163 6181
subst 5407 5805 5416 6043 6182
subst 5407 5416 5384 5804 6183
subst 5399 5151 17 5405 6184
subst 5389 5391 362 5395 6185
mp 5385 5386 6186
intro 6187
mp 5382 1290 6188
intro 6189
gen 6190
mp 5376 1290 6191
intro 6192
dne 6193
mp 5373 1290 6194
intro 6195
gen 6196
mp 317 5368 6197
intro 6198
dne 6199
mp 773 5362 6200
intro 6201
intro 6202
intro 6203
gen 6204
gen 6205
gen 6206
gen 6207
gen 6208
mp 783 5355 6209
intro 6210
* 883 1092
+ 112 6212
= 6213 1
* 1 2277
* 17 112
* 1 6216
* 112 112
* 17 6218
* 1 6219
+ 17 6216
+ 5 6221
+ 6220 6222
+ 6217 6223
+ 6215 6224
+ 64 6225
* 5 1092
+ 6227 112
* 6228 223
+ 6229 17
= 1 6230
= 6230 1
+ 6220 6221
+ 6217 6233
+ 6215 6234
+ 64 6235
+ 6236 5
* 5 2576
* 5 2167
* 127 127
* 112 6240
* 5 6241
+ 112 2167
+ 6242 6243
+ 6239 6244
+ 6238 6245
+ 1359 6246
+ 6247 17
= 6248 1
+ 6235 5
+ 64 6250
+ 6246 17
+ 1359 6252
= 6253 1360
= 6252 1
+ 6234 5
+ 6215 6256
+ 6245 17
+ 6238 6258
+ 6238 1
= 6259 6260
= 6258 1
+ 6233 5
+ 6217 6263
+ 6244 17
+ 6239 6265
+ 6239 1
= 6266 6267
= 6265 1
+ 6221 5
+ 6220 6270
+ 6243 17
+ 6242 6272
+ 6242 1
= 6273 6274
= 6272 1
+ 5 6216
+ 17 6277
+ 112 25
+ 17 113
= 6279 6280
all 6005
spec 34 17 1290
spec 6282 5 6283
spec 6281 6216 6284
+ 6216 5
+ 17 6286
+ 2167 17
+ 112 6288
= 6289 113
+ 2167 1
+ 1 2167
= 6291 6292
spec 15 6216 1290
spec 6293 5 6294
refl 6287
law 6296
subst 6290 6286 6277 6295 6297
+ 6243 1
+ 112 6291
= 6299 6300
+ 3837 1
= 6302 6003
all 6303
spec 23 17 1290
spec 6304 6216 6305
spec 6301 5 6306
subst 6276 6287 6278 6298 6307
subst 6276 6278 6222 6285 6308
refl 6271
law 6310
subst 6275 6270 6222 6309 6311
+ 6244 1
+ 6242 6299
= 6313 6314
* 225 225
* 127 6316
* 17 6317
+ 6318 5
+ 6319 1
+ 6318 8
= 6320 6321
all 6322
spec 23 6220 1290
spec 6323 6221 6324
spec 6315 5 6325
subst 6269 6271 6223 6312 6326
refl 6264
law 6328
subst 6268 6263 6223 6327 6329
+ 6245 1
+ 6239 6313
= 6331 6332
* 17 5408
+ 6334 5
+ 6335 1
+ 6334 8
= 6336 6337
all 6338
spec 23 6217 1290
spec 6339 6233 6340
spec 6333 5 6341
subst 6262 6264 6224 6330 6342
refl 6257
law 6344
subst 6261 6256 6224 6343 6345
+ 6246 1
+ 6238 6331
= 6347 6348
* 17 989
+ 6350 5
+ 6351 1
+ 6350 8
= 6352 6353
all 6354
spec 23 6215 1290
spec 6355 6234 6356
spec 6349 5 6357
subst 6255 6257 6225 6346 6358
refl 6251
law 6360
subst 6254 6250 6225 6359 6361
+ 6247 1
+ 1359 6347
= 6363 6364
+ 6286 1
+ 6216 8
= 6366 6367
all 6368
spec 23 64 1290
spec 6369 6235 6370
spec 6365 5 6371
subst 6249 6251 6226 6362 6372
= 6230 42
= 6229 1
+ 6217 17
+ 64 6376
+ 51 112
* 6377 6378
+ 6239 112
+ 1359 6380
* 6381 5726
= 6382 1
+ 64 6215
+ 6384 6234
+ 1359 6238
+ 6386 1
+ 1359 6260
= 6387 6388
spec 6369 6215 6370
spec 6389 6234 6390
* 64 6378
* 6376 6378
+ 6392 6393
* 1359 5726
* 6380 5726
+ 6395 6396
= 6397 1
+ 6384 6393
+ 6386 6396
= 6400 6387
= 6396 1
+ 6217 6220
+ 6403 6221
+ 6239 6242
+ 6405 1
+ 6239 6274
= 6406 6407
spec 6339 6220 6340
spec 6408 6221 6409
* 6217 6378
* 17 6378
+ 6411 6412
* 6239 5726
* 112 5726
+ 6414 6415
= 6416 1
+ 6403 6412
+ 6405 6415
= 6419 6406
= 6415 1
+ 5580 6216
* 112 51
+ 6423 2167
= 6424 6292
spec 53 17 1290
refl 6422
law 6427
subst 6425 5580 17 6426 6428
* 112 415
+ 6423 606
= 6430 6431
* 127 8
+ 1101 6089
= 6433 6434
all 6435
spec 74 17 1290
spec 6436 51 6437
spec 6432 112 6438
subst 6421 6422 6221 6429 6439
refl 6418
law 6441
subst 6420 6412 6221 6440 6442
+ 1 6415
= 6416 6444
= 6414 1
* 6217 51
* 6217 112
+ 6447 6448
* 6239 51
* 6239 127
+ 6450 6451
= 6452 1
+ 6217 6448
+ 6239 6451
= 6455 6267
= 6451 1
* 6216 112
* 1 6458
* 2167 127
* 5 6460
= 6461 59
* 2167 1
* 112 6089
= 6463 6464
* 1101 1
* 127 59
= 6466 6467
all 6468
spec 86 17 1290
spec 6469 112 6470
spec 6465 112 6471
refl 6459
law 6473
subst 6462 6458 6219 6472 6474
* 6239 1
* 5 6463
= 6476 6477
spec 85 6216 6086
spec 6478 112 6479
subst 6457 6459 6220 6475 6480
refl 6454
law 6482
subst 6456 6448 6220 6481 6483
+ 1 6451
= 6452 6485
spec 53 6217 1290
refl 6449
law 6488
subst 6486 6447 6217 6487 6489
subst 6453 6454 6403 6484 6490
* 6239 415
+ 6450 6476
= 6492 6493
* 6334 8
* 6334 5
* 6334 1
+ 6496 6497
= 6495 6498
all 6499
spec 74 6217 1290
spec 6500 51 6501
spec 6494 112 6502
subst 6446 6449 6403 6491 6503
refl 6413
law 6505
subst 6445 6411 6403 6504 6506
subst 6417 6418 6404 6443 6507
* 6380 1
+ 6476 606
= 6509 6510
* 6335 1
+ 6497 59
= 6512 6513
all 6514
spec 80 6217 1290
spec 6515 17 6516
spec 6511 6378 6517
subst 6402 6413 6404 6508 6518
subst 6402 6404 6234 6410 6519
refl 6399
law 6521
subst 6401 6393 6234 6520 6522
+ 1 6396
= 6397 6524
= 6395 1
* 64 51
* 64 112
+ 6527 6528
* 1359 51
* 1359 127
+ 6530 6531
= 6532 1
+ 64 6528
+ 1359 6531
= 6535 1360
* 1359 1
* 5 70
= 6537 6538
spec 85 5 6086
spec 6539 112 6540
refl 6534
law 6542
subst 6536 6528 6215 6541 6543
+ 1 6531
= 6532 6545
spec 53 64 1290
refl 6529
law 6548
subst 6546 6527 64 6547 6549
subst 6533 6534 6384 6544 6550
* 1359 415
+ 6530 6537
= 6552 6553
* 6216 8
* 6216 5
* 6216 1
+ 6556 6557
= 6555 6558
all 6559
spec 74 64 1290
spec 6560 51 6561
spec 6554 112 6562
subst 6526 6529 6384 6551 6563
refl 6394
law 6565
subst 6525 6392 6384 6564 6566
subst 6398 6399 6385 6523 6567
* 6381 1
+ 6537 6509
= 6569 6570
* 6286 1
+ 6557 59
= 6572 6573
all 6574
spec 80 64 1290
spec 6575 6376 6576
spec 6571 6378 6577
subst 6383 6394 6385 6568 6578
subst 6383 6385 6236 6391 6579
* 6377 246
* 6381 223
= 6582 6569
= 223 1
+ 112 51
spec 5983 51 5984
= 1 5758
= 5758 1
+ 112 0
s 6589
= 5765 193
add0 112
law 6592
refl 6590
law 6594
subst 6591 6589 112 6593 6595
addS 112 0
law 6597
subst 6588 6590 246 6596 6598
refl 6585
law 6600
subst 6587 6585 246 6599 6601
subst 6584 6585 6378 6586 6602
refl 6581
law 6604
subst 6583 246 6378 6603 6605
* 1 223
= 6229 6607
= 6228 1
+ 64 6217
+ 6610 17
+ 1359 6239
+ 6612 1
+ 1359 6267
= 6613 6614
spec 6369 6217 6370
spec 6615 17 6616
= 6228 4034
= 6227 1
* 1 6277
* 5 25
+ 1359 59
= 6621 6622
spec 73 5 5631
spec 6623 6216 6624
= 6227 59
= 1092 1
= 1092 42
= 6089 6081
spec 66 112 1290
spec 6629 17 6630
refl 752
law 6632
subst 6628 662 6216 6631 6633
subst 6627 6286 6277 6295 6634
refl 755
law 6636
subst 6626 752 6277 6635 6637
subst 6619 6620 6610 6625 6638
refl 756
law 6640
subst 6618 755 6610 6639 6641
subst 6609 6611 6377 6617 6642
refl 757
law 6644
subst 6608 756 6377 6643 6645
subst 6375 6581 6379 6606 6646
subst 6375 6379 6236 6580 6647
refl 758
law 6649
subst 6374 757 6236 6648 6650
subst 6232 6237 6226 6373 6651
subst 6231 758 6226 6652 6650
+ 6220 6277
+ 6217 6654
+ 6215 6655
+ 64 6656
+ 17 6657
+ 17 2167
+ 6242 6659
+ 6239 6660
+ 6238 6661
+ 1359 6662
+ 112 6663
= 6664 1
+ 17 6656
+ 64 6666
+ 112 6662
+ 1359 6668
= 6669 1360
= 6668 1
+ 17 6655
+ 6215 6672
+ 112 6661
+ 6238 6674
= 6675 6260
= 6674 1
+ 17 6654
+ 6217 6678
+ 112 6660
+ 6239 6680
= 6681 6267
= 6680 1
+ 6220 6278
+ 112 6659
+ 6242 6685
= 6686 6274
refl 6684
law 6688
subst 6687 6278 6222 6285 6689
+ 112 6274
+ 6242 113
= 6691 6692
spec 6282 6220 6283
spec 6693 6277 6694
subst 6683 6684 6223 6690 6695
refl 6679
law 6697
subst 6682 6678 6223 6696 6698
+ 112 6267
+ 6239 113
= 6700 6701
spec 6282 6217 6283
spec 6702 6654 6703
subst 6677 6679 6224 6699 6704
refl 6673
law 6706
subst 6676 6672 6224 6705 6707
+ 112 6260
+ 6238 113
= 6709 6710
spec 6282 6215 6283
spec 6711 6655 6712
subst 6671 6673 6225 6708 6713
refl 6667
law 6715
subst 6670 6666 6225 6714 6716
+ 112 1360
+ 1359 113
= 6718 6719
spec 6282 64 6283
spec 6720 6656 6721
subst 6665 6667 6226 6717 6722
= 6213 113
= 6212 1
+ 1 548
+ 51 6726
* 6727 6277
+ 5 2218
+ 51 6729
* 6730 6659
= 6731 1
+ 6215 6403
+ 64 6733
+ 6277 6734
+ 6238 6405
+ 1359 6736
+ 6659 6737
= 6738 1
+ 6220 6216
+ 6217 6740
+ 6215 6741
+ 64 6742
+ 5 6743
+ 6242 2167
+ 6239 6745
+ 6238 6746
+ 1359 6747
+ 17 6748
= 6749 1
+ 5 6742
+ 64 6751
+ 17 6747
+ 1359 6753
= 6754 1360
= 6753 1
+ 5 6741
+ 6215 6757
+ 17 6746
+ 6238 6759
= 6760 6260
= 6759 1
+ 5 6740
+ 6217 6763
+ 17 6745
+ 6239 6765
= 6766 6267
+ 17 6274
+ 6242 25
= 6768 6769
spec 5836 6220 5837
spec 6770 6216 6771
refl 6764
law 6773
subst 6767 6763 6654 6772 6774
+ 17 6267
+ 6239 25
= 6776 6777
spec 5836 6217 5837
spec 6778 6740 6779
subst 6762 6764 6655 6775 6780
refl 6758
law 6782
subst 6761 6757 6655 6781 6783
+ 17 6260
+ 6238 25
= 6785 6786
spec 5836 6215 5837
spec 6787 6741 6788
subst 6756 6758 6656 6784 6789
refl 6752
law 6791
subst 6755 6751 6656 6790 6792
+ 17 1360
+ 1359 25
= 6794 6795
spec 5836 64 5837
spec 6796 6742 6797
subst 6750 6752 6657 6793 6798
+ 6216 6734
+ 5 6800
+ 2167 6737
+ 17 6802
= 6803 25
= 6802 1
+ 6216 6733
+ 64 6806
+ 2167 6736
+ 1359 6808
= 6809 1360
= 6808 1
+ 6216 6403
+ 6215 6812
+ 2167 6405
+ 6238 6814
= 6815 6260
= 6814 1
+ 6216 6220
+ 6217 6818
+ 2167 6242
+ 6239 6820
= 6821 6267
spec 6293 6220 6294
refl 6819
law 6824
subst 6822 6818 6740 6823 6825
+ 2167 6267
+ 6239 6291
= 6827 6828
+ 5408 8
+ 5408 1
+ 5 6831
= 6830 6832
all 6833
spec 34 6216 1290
spec 6834 6217 6835
spec 6829 6220 6836
subst 6817 6819 6741 6826 6837
refl 6813
law 6839
subst 6816 6812 6741 6838 6840
+ 2167 6260
+ 6238 6291
= 6842 6843
spec 6834 6215 6835
spec 6844 6403 6845
subst 6811 6813 6742 6841 6846
refl 6807
law 6848
subst 6810 6806 6742 6847 6849
+ 2167 1360
+ 1359 6291
= 6851 6852
spec 6834 64 6835
spec 6853 6733 6854
subst 6805 6807 6743 6850 6855
refl 6801
law 6857
subst 6804 6800 6743 6856 6858
+ 6659 1
+ 17 6291
= 6860 6861
spec 5483 6216 5484
spec 6862 6734 6863
subst 6739 6801 6744 6859 6864
subst 6739 6744 6657 6799 6865
* 51 6277
* 6726 6277
+ 6867 6868
* 51 6659
* 6729 6659
+ 6870 6871
= 6872 1
+ 6277 6868
+ 6659 6871
= 6875 6860
= 6871 1
+ 6215 6220
+ 6610 6878
+ 6238 6242
+ 6612 6880
= 6881 1
+ 6217 6878
+ 64 6883
+ 6239 6880
+ 1359 6885
= 6886 1360
+ 6239 6260
+ 6238 6267
= 6888 6889
+ 6334 1
+ 5 6891
= 6337 6892
all 6893
spec 34 6217 1290
spec 6894 6215 6895
spec 6890 6220 6896
refl 6884
law 6898
subst 6887 6883 6733 6897 6899
spec 6615 6878 6616
subst 6882 6884 6734 6900 6901
* 548 6277
+ 6620 6903
* 5 6659
* 2218 6659
+ 6905 6906
= 6907 1
+ 6610 6903
+ 6612 6906
= 6910 6613
= 6906 1
* 548 5
* 548 6216
+ 6913 6914
* 2218 17
* 2218 2167
+ 6916 6917
= 6918 1
+ 6215 6914
+ 6238 6917
= 6921 6260
= 6917 1
* 112 6216
* 1 6924
* 127 2167
* 5 6926
= 6927 59
= 6926 1
* 662 112
* 1091 127
= 6931 6081
refl 6930
law 6933
subst 6932 662 6216 6631 6934
= 1 6931
* 1091 1
* 127 606
= 6937 6938
all 6103
spec 86 112 1290
spec 6940 17 6941
spec 6939 112 6942
subst 6936 6930 6924 6943 6934
subst 6929 6930 6458 6935 6944
subst 6929 6458 6219 6472 6945
refl 6925
law 6947
subst 6928 6924 6219 6946 6948
* 2218 1
* 5 6089
= 6950 6951
spec 85 112 6086
spec 6952 6216 6953
subst 6923 6925 6220 6949 6954
refl 6920
law 6956
subst 6922 6914 6220 6955 6957
+ 1 6917
= 6918 6959
= 6916 1
* 1 148
* 5 146
= 6963 59
spec 6629 5 6630
refl 6962
law 6966
subst 6964 148 2277 6965 6967
spec 6952 5 6953
subst 6961 6962 6215 6968 6969
refl 6915
law 6971
subst 6960 6913 6215 6970 6972
subst 6919 6920 6878 6958 6973
* 2218 25
+ 6916 6950
= 6975 6976
* 17 225
* 6978 8
* 6978 5
* 6978 1
+ 6980 6981
= 6979 6982
all 6983
spec 74 548 1290
spec 6984 5 6985
spec 6977 6216 6986
subst 6912 6915 6878 6974 6987
refl 6909
law 6989
subst 6911 6903 6878 6988 6990
+ 1 6906
= 6907 6992
refl 6904
law 6994
subst 6993 6620 6610 6625 6995
subst 6908 6909 6879 6991 6996
* 6729 1
+ 59 6950
= 6998 6999
spec 79 548 5657
spec 7000 6277 7001
subst 6877 6904 6879 6997 7002
subst 6877 6879 6734 6902 7003
refl 6874
law 7005
subst 6876 6868 6734 7004 7006
+ 1 6871
= 6872 7008
= 6870 1
* 51 6216
+ 343 7011
* 51 2167
+ 2785 7013
= 7014 1
+ 5 7011
+ 17 7013
= 7017 25
spec 56 6216 1290
refl 7016
law 7020
subst 7018 7011 6216 7019 7021
+ 1 7013
= 7014 7023
spec 56 5 1290
refl 7012
law 7026
subst 7024 343 5 7025 7027
subst 7015 7016 6277 7022 7028
* 51 25
+ 2785 55
= 7030 7031
* 51 8
+ 343 55
= 7033 7034
all 7035
spec 74 51 1290
spec 7036 5 7037
spec 7032 6216 7038
subst 7010 7012 6277 7029 7039
refl 6869
law 7041
subst 7009 6867 6277 7040 7042
subst 6873 6874 6735 7007 7043
* 6730 1
+ 55 6998
= 7045 7046
spec 5749 6726 5750
spec 7047 6277 7048
subst 6732 6869 6735 7044 7049
subst 6732 6735 6657 6866 7050
* 6727 752
* 6730 1092
= 7053 7045
refl 7052
law 7055
subst 7054 752 6277 6635 7056
* 1 1092
= 6212 7058
= 883 1
+ 6726 51
+ 6729 51
= 7062 1
+ 51 548
+ 1 7064
+ 5 415
+ 51 8
= 7066 7067
spec 34 1 1290
spec 33 51 7069
spec 7068 548 7070
+ 548 51
+ 1 7072
+ 2218 51
+ 5 7074
= 7075 8
+ 2218 1
+ 1 2218
= 7077 7078
spec 15 548 1290
spec 7079 51 7080
refl 7073
law 7082
subst 7076 7072 7064 7081 7083
+ 6729 1
+ 5 7077
= 7085 7086
spec 22 548 5526
spec 7087 51 7088
subst 7063 7073 7065 7084 7089
subst 7063 7065 6727 7071 7090
s 6726
= 1 7062
+ 6726 0
s 7094
+ 6729 0
s 7096
= 7097 193
add0 6726
law 7099
refl 7095
law 7101
subst 7098 7094 6726 7100 7102
addS 6726 0
law 7104
subst 7063 7095 7092 7103 7105
refl 7061
law 7107
subst 7093 7061 7092 7106 7108
= 883 193
= 231 1
* 6378 1
* 5726 5
= 7113 1
+ 55 606
+ 343 1101
= 7116 1
+ 1 606
+ 5 1101
= 7119 8
spec 6629 1 6630
refl 7118
law 7122
subst 7120 606 548 7121 7123
+ 1 1101
= 7116 7125
refl 7115
law 7127
subst 7126 55 1 2166 7128
subst 7117 7118 6726 7124 7129
* 5726 1
+ 55 6089
= 7131 7132
spec 5749 112 5750
spec 7133 1 7134
subst 7114 7115 6726 7130 7135
= 231 64
refl 251
law 7138
subst 7137 246 6378 6603 7139
subst 7111 7112 6726 7136 7140
refl 751
law 7142
subst 7110 251 6726 7141 7143
subst 7060 7092 7061 7109 7144
subst 7060 7061 6727 7091 7145
refl 753
law 7147
subst 7059 751 6727 7146 7148
subst 6725 7052 6728 7057 7149
subst 6725 6728 6657 7051 7150
refl 754
law 7152
subst 6724 753 6657 7151 7153
subst 6214 6658 6226 6723 7154
subst 6214 6226 758 6653 7155
gen 7156
gen 7157
gen 7158
gen 7159
mp 763 6211 7160
intro 7161
imp 732 4936
all 7163
imp 7164 89
all 7165
imp 7166 89
imp 204 7167
all 7168
spec 7168 1 1290
spec 92 1 1290
mp 92 7170 7171
intro 7172
imp 263 4936
all 7174
imp 7175 89
all 7176
imp 7177 89
imp 219 7178
imp 7168 7179
all 7180
= 7 0
imp 7182 89
all 7183
imp 7184 89
imp 7185 741
all 7186
imp 7187 89
all 7188
imp 7189 89
imp 97 7190
ind 7168
s 1941
* 7193 1
* 279 0
s 7195
= 7194 7196
imp 7197 89
all 7198
imp 7199 89
imp 7185 7200
all 7201
spec 7188 0 1290
spec 181 1 1290
imp 97 186
imp 361 7205
= 386 17
imp 7207 89
all 7208
imp 7209 89
imp 108 2099
imp 7210 7211
all 7212
spec 125 193 1290
spec 7213 0 7214
spec 7206 1 7215
mp 7185 7216 1290
mp 97 7217 1548
mp 180 7204 7218
intro 7219
dne 7220
intro 7221
gen 7222
mp 7202 7203 7223
intro 7224
intro 7225
mp 7191 7192 7226
spec 4876 5 4877
mp 102 7228 4879
mp 219 7229 1290
mp 204 1290 7230
= 7 223
imp 7232 89
all 7233
imp 7234 89
* 4352 17
s 7236
= 4946 7237
imp 7238 89
all 7239
imp 7240 89
imp 7235 7241
all 7242
imp 7243 89
all 7244
imp 7245 89
* 693 5
= 7247 5152
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
= 113 112
imp 7254 89
all 7255
imp 7256 89
* 807 5
= 7258 5164
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 1126 7265
imp 5098 7266
imp 4350 7267
imp 1866 7268
imp 1931 4400
imp 597 7270
all 7271
* 902 5
s 5190
= 7273 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 219 7281
imp 4481 7282
imp 7272 7283
imp 4396 7284
all 7285
= 415 449
imp 7287 89
all 7288
imp 7289 89
= 59 501
imp 7291 89
all 7292
imp 7293 89
imp 677 7294
imp 597 7295
all 7296
* 934 5
* 3613 1
s 7299
= 7298 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 219 7307
imp 688 7308
imp 7297 7309
imp 7290 7310
all 7311
all 7312
spec 709 112 1290
spec 7313 17 7314
spec 7286 17 7315
spec 7269 5 7316
mp 673 7317 1290
mp 684 7318 1290
spec 92 17 1290
mp 7257 7319 7320
mp 956 7321 1290
= 7 226
imp 7323 89
all 7324
imp 7325 89
* 5295 17
s 7327
= 5323 7328
imp 7329 89
all 7330
imp 7331 89
imp 7326 7332
all 7333
imp 7334 89
all 7335
imp 7336 89
= 7 444
imp 7338 89
all 7339
imp 7340 89
* 4625 1
* 4656 17
s 7343
= 7342 7344
imp 7345 89
all 7346
imp 7347 89
imp 7341 7348
all 7349
imp 7350 89
all 7351
imp 7352 89
* 127 7328
+ 7354 17
* 5295 7355
s 7356
= 5323 7357
imp 7358 89
all 7359
imp 7360 89
imp 7326 7361
all 7362
* 17 5152
+ 7364 1
spec 7351 7365 1290
* 934 1
= 7367 5
imp 7368 89
all 7369
imp 7370 89
s 5400
* 5000 7372
* 112 7372
+ 7374 5
* 4352 7375
s 7376
= 1 7357
* 5295 1
s 7379
* 127 7380
+ 7381 1
* 5295 7382
s 7383
* 5297 7380
= 7384 7385
* 4656 1
s 7387
* 5 7388
+ 7389 1
* 4656 7390
s 7391
* 4656 5
s 7393
* 7394 7388
= 7392 7395
all 7396
spec 720 4352 1290
spec 7397 112 7398
spec 7386 5 7399
refl 7377
law 7401
subst 7378 7377 7373 7400 7402
= 1 127
imp 7404 89
* 5297 7328
= 5323 7406
imp 7407 89
all 7408
imp 7409 89
* 4656 225
s 7411
= 7367 7412
imp 7413 89
all 7414
imp 7415 89
* 7412 5
= 7367 7417
imp 7418 89
all 7419
imp 7420 89
imp 7416 7421
= 5247 17
imp 7423 89
all 7424
imp 7425 89
= 5247 69
imp 7427 89
all 7428
imp 7429 89
imp 7426 7430
all 7431
* 193 362
s 7433
spec 617 7434 1290
spec 7432 5000 7435
spec 7422 7372 7436
= 7342 7412
imp 7438 89
all 7439
imp 7440 89
imp 1657 7441
spec 7442 1 1290
spec 210 1 1290
spec 209 127 7444
spec 620 1 1290
spec 619 127 7446
mp 7326 7447 1290
mp 3760 7445 7448
mp 7405 7449 1290
mp 1100 7443 7450
mp 5327 7437 7451
mp 7410 1290 7452
intro 7453
* 4656 112
s 7455
* 7412 7456
= 7342 7457
imp 7458 89
all 7459
imp 7460 89
subst 1828 1 127 1290 1837
* 444 501
s 7463
* 7464 1
= 7465 5
imp 7466 89
all 7467
imp 7468 89
* 7372 5000
= 1 7406
* 5297 1
* 1 5297
= 7472 7473
spec 66 5000 1290
spec 7474 7372 7475
refl 7373
law 7477
subst 7471 7373 7470 7476 7478
* 3583 1
= 7480 7328
imp 7481 89
all 7482
imp 7483 89
= 7465 7456
imp 7485 89
all 7486
imp 7487 89
* 7456 5
= 7465 7489
imp 7490 89
all 7491
imp 7492 89
imp 7488 7493
* 2029 939
s 7495
* 7496 1
= 7497 17
imp 7498 89
all 7499
imp 7500 89
= 7497 69
imp 7502 89
all 7503
imp 7504 89
imp 7501 7505
all 7506
spec 617 3554 1290
spec 7507 7372 7508
spec 7494 5000 7509
* 3554 17
= 7511 7372
spec 7482 17 1290
mp 7512 7513 1290
intro 7514
mp 7484 7510 7515
subst 7469 7470 7373 7479 7516
subst 7461 127 1 7462 7517
mp 7410 1290 7518
intro 7519
mp 7405 7454 7520
intro 7521
dne 7522
subst 7371 7373 7377 7403 7523
intro 7524
gen 7525
mp 7363 7366 7526
intro 7527
mp 7353 1290 7528
intro 7529
gen 7530
mp 7250 1290 7531
intro 7532
dne 7533
mp 7337 1290 7534
intro 7535
gen 7536
mp 7253 7322 7537
intro 7538
dne 7539
mp 7246 1290 7540
intro 7541
gen 7542
mp 7166 7231 7543
intro 7544
dne 7545
intro 7546
intro 7547
gen 7548
mp 7181 7227 7549
mp 7169 7173 7550
intro 7551
intro 7552
gen 7553
gen 7554
mp 750 7162 7555
intro 7556
s 148
* 17 7558
+ 7559 5
* 112 7560
s 7561
= 7562 1
* 17 17
* 5 7564
* 1 7565
* 1 17
+ 7567 1359
+ 7566 7568
+ 51 7569
s 662
* 7571 7558
= 1 7572
= 7572 1
+ 51 1359
+ 51 7567
* 7575 7576
+ 51 6216
+ 51 2277
* 7578 7579
= 7580 1
+ 7566 1359
+ 7576 7582
* 5 6219
+ 7584 6216
+ 7579 7585
= 7586 1
+ 7567 7582
+ 51 7588
+ 2277 7585
+ 51 7590
= 7591 415
+ 7584 1
+ 2277 7593
+ 2277 1
+ 7584 7595
= 7594 7596
+ 2576 8
+ 2576 1
+ 5 7599
= 7598 7600
all 7601
spec 34 7567 1290
spec 7602 7566 7603
spec 7597 1359 7604
refl 7589
law 7606
subst 7592 7588 7569 7605 7607
+ 7579 1
+ 51 7595
= 7609 7610
+ 5745 1
= 7612 7067
all 7613
spec 23 51 1290
spec 7614 7567 7615
spec 7611 7582 7616
subst 7587 7589 7570 7608 7617
* 51 7576
* 1359 7576
+ 7619 7620
* 51 7579
* 6216 7579
+ 7622 7623
= 7624 1
+ 7576 7620
+ 7579 7623
= 7627 7609
= 7623 1
+ 1359 7566
+ 6216 1
+ 1 6216
= 7631 7632
spec 15 1359 1290
spec 7633 7566 7634
* 1359 7567
+ 6530 7636
* 6216 51
* 6216 2277
+ 7638 7639
= 7640 1
+ 1359 7636
+ 6216 7639
= 7643 7631
= 7639 1
* 1 7564
* 5 7646
* 5 6218
* 17 7648
= 7649 1
* 64 7564
spec 6539 7564 6540
* 59 7564
* 69 6218
* 1 6218
= 7654 7655
= 70 7567
spec 66 5 1290
spec 7657 1 7658
refl 7653
law 7660
subst 7656 59 64 7659 7661
= 1 7654
* 148 1
* 112 59
= 7664 7665
all 7666
spec 86 5 1290
spec 7667 1 7668
spec 84 7564 7669
subst 7663 7653 7647 7670 7661
subst 7650 7653 7651 7662 7671
subst 7650 7651 7566 7652 7672
* 17 7567
* 5 7674
* 112 2277
* 17 7676
= 7677 70
= 7676 1
* 7567 17
* 2277 1
* 5 606
= 7681 7682
spec 85 17 6086
spec 7683 17 7684
* 70 17
* 148 112
= 7687 548
= 606 548
spec 66 17 1290
spec 7689 1 7690
refl 7686
law 7692
subst 7688 70 7567 7691 7693
= 1 7687
spec 6469 1 6470
spec 7666 17 7696
subst 7695 7686 7674 7697 7693
subst 7679 7686 7680 7694 7698
subst 7679 7680 7646 7685 7699
refl 7675
law 7701
subst 7678 7674 7646 7700 7702
* 17 606
= 6557 7704
spec 7667 17 7668
spec 7705 7567 7706
subst 7645 7675 7647 7703 7707
subst 7645 7647 7566 7673 7708
refl 7642
law 7710
subst 7644 7636 7566 7709 7711
+ 1 7639
= 7640 7713
spec 53 1359 1290
refl 7637
law 7716
subst 7714 6530 1359 7715 7717
subst 7641 7642 7630 7712 7718
* 6216 415
+ 7638 6557
= 7720 7721
* 2167 8
* 2167 5
+ 7724 6463
= 7723 7725
all 7726
spec 74 1359 1290
spec 7727 51 7728
spec 7722 7567 7729
subst 7629 7637 7630 7719 7730
subst 7629 7630 7582 7635 7731
refl 7626
law 7733
subst 7628 7620 7582 7732 7734
+ 1 7623
= 7624 7736
= 7622 1
* 51 7567
+ 2247 7739
* 51 2277
+ 2247 7741
= 7742 1
+ 51 7739
+ 51 7741
= 7745 415
spec 56 7567 1290
refl 7744
law 7748
subst 7746 7739 7567 7747 7749
+ 1 7741
= 7742 7751
refl 7740
law 7753
subst 7752 2247 51 2330 7754
subst 7743 7744 7576 7750 7755
* 51 415
+ 2247 55
= 7757 7758
spec 7036 51 7037
spec 7759 7567 7760
subst 7738 7740 7576 7756 7761
refl 7621
law 7763
subst 7737 7619 7576 7762 7764
subst 7625 7626 7583 7735 7765
* 7578 1
+ 55 6557
= 7767 7768
spec 5749 1359 5750
spec 7769 7576 7770
subst 7581 7621 7583 7766 7771
subst 7581 7583 7570 7618 7772
* 7575 711
* 7578 7558
= 7775 7767
= 7558 1
+ 7567 51
+ 1 2277
= 7595 7779
spec 15 7567 1290
spec 7780 51 7781
s 7567
+ 2277 51
= 1 7784
= 7784 1
+ 7567 0
s 7787
+ 2277 0
s 7789
= 7790 193
add0 7567
law 7792
refl 7788
law 7794
subst 7791 7787 7567 7793 7795
addS 7567 0
law 7797
subst 7786 7788 7783 7796 7798
refl 7778
law 7800
subst 7785 7778 7783 7799 7801
= 7558 193
refl 711
law 7804
subst 7803 70 7567 7691 7805
subst 7777 7783 7778 7802 7806
subst 7777 7778 7576 7782 7807
refl 7774
law 7809
subst 7776 711 7576 7808 7810
* 1 7558
= 7572 7812
= 7571 1
+ 1359 51
spec 7633 51 7634
s 1359
+ 6216 51
= 1 7818
= 7818 1
+ 1359 0
s 7821
+ 6216 0
s 7823
= 7824 193
add0 1359
law 7826
refl 7822
law 7828
subst 7825 7821 1359 7827 7829
addS 1359 0
law 7831
subst 7820 7822 7817 7830 7832
refl 7815
law 7834
subst 7819 7815 7817 7833 7835
= 7571 193
spec 7689 5 7690
refl 716
law 7839
subst 7837 69 1359 7838 7840
subst 7814 7817 7815 7836 7841
subst 7814 7815 7575 7816 7842
refl 717
law 7844
subst 7813 716 7575 7843 7845
subst 7574 7774 7577 7811 7846
subst 7574 7577 7570 7773 7847
subst 7573 717 7570 7848 7845
+ 7569 51
+ 2277 6216
+ 7584 7851
+ 7852 51
= 7853 1
+ 51 7568
+ 7566 7855
+ 7584 415
+ 51 7593
= 7857 7858
* 17 6241
+ 7860 8
+ 7860 1
+ 5 7862
= 7861 7863
all 7864
spec 34 7566 1290
spec 7865 51 7866
spec 7859 7568 7867
+ 7568 51
+ 7566 7869
+ 7851 51
+ 7584 7871
= 7872 7593
= 7871 1
+ 7567 7575
+ 2277 415
= 7876 7610
spec 7602 51 7603
spec 7877 1359 7878
+ 7567 7815
+ 2277 7818
= 7881 7595
refl 7880
law 7883
subst 7882 7815 7575 7816 7884
+ 7851 1
+ 2277 7631
= 7886 7887
+ 2576 5
+ 7889 1
= 7890 7598
all 7891
spec 23 7567 1290
spec 7892 1359 7893
spec 7888 51 7894
subst 7874 7880 7875 7885 7895
subst 7874 7875 7855 7879 7896
refl 7870
law 7898
subst 7873 7869 7855 7897 7899
+ 7852 1
+ 7584 7886
= 7901 7902
+ 7860 5
+ 7904 1
= 7905 7861
all 7906
spec 23 7566 1290
spec 7907 7568 7908
spec 7903 51 7909
subst 7854 7870 7856 7900 7910
subst 7854 7856 7570 7868 7911
s 7569
= 1 7853
+ 7569 0
s 7915
+ 7852 0
s 7917
= 7918 193
add0 7569
law 7920
refl 7916
law 7922
subst 7919 7915 7569 7921 7923
addS 7569 0
law 7925
subst 7854 7916 7913 7924 7926
refl 7850
law 7928
subst 7914 7850 7913 7927 7929
= 7562 193
= 7561 1
* 1 1359
+ 7933 5
+ 1 7934
* 17 7935
* 5 6216
+ 7937 17
+ 5 7938
* 112 7939
= 7940 1
* 17 7934
+ 70 7942
* 112 7938
+ 148 7944
= 7945 1
+ 7567 7942
+ 2277 7944
= 7948 7595
= 7944 1
* 17 7933
+ 7951 69
* 112 7937
+ 7953 662
= 7954 1
+ 7566 69
+ 7584 662
= 7957 7593
refl 7956
law 7959
subst 7958 69 1359 7838 7960
+ 1 662
= 7954 7962
= 7953 1
* 17 1359
* 1 7965
* 5 6924
= 7967 59
= 6924 1
* 1359 17
spec 7705 17 7706
* 69 17
= 6930 548
refl 7972
law 7974
subst 7973 69 1359 7838 7975
= 1 6930
* 662 1
* 112 70
= 7978 7979
spec 6469 5 6470
spec 7980 17 7981
subst 7977 7972 7965 7982 7975
subst 7969 7972 7970 7976 7983
subst 7969 7970 7565 7971 7984
refl 7966
law 7986
subst 7968 7965 7565 7985 7987
* 7567 1359
spec 7683 1359 7684
* 70 1359
* 148 6216
= 7992 6217
refl 7991
law 7994
subst 7993 70 7567 7691 7995
= 1 7992
spec 7666 1359 7696
subst 7997 7991 7951 7998 7995
subst 7964 7991 7989 7996 7999
subst 7964 7989 7966 7990 8000
subst 7964 7966 7566 7988 8001
refl 7952
law 8003
subst 7963 7951 7566 8002 8004
subst 7955 7956 7582 7961 8005
+ 7937 1
* 112 8007
+ 7953 606
= 8008 8009
spec 6436 7933 6437
spec 8010 5 8011
subst 7950 7952 7582 8006 8012
refl 7947
law 8014
subst 7949 7942 7582 8013 8015
+ 1 7944
= 7945 8017
refl 7943
law 8019
subst 8018 70 7567 7691 8020
subst 7946 7947 7588 8016 8021
spec 6436 1 6437
spec 5593 7934 8023
subst 7941 7943 7588 8022 8024
subst 7941 7588 7569 7605 8025
= 7561 606
= 7560 1
+ 7934 1
+ 7938 5
= 8030 1
+ 7933 13
+ 7937 8
+ 5 8007
= 8033 8034
* 17 2167
+ 8036 8
+ 8036 1
+ 5 8038
= 8037 8039
all 8040
spec 34 7933 1290
spec 8041 1 8042
spec 8035 5 8043
+ 7933 8
+ 7937 18
= 8046 8007
refl 8045
law 8048
subst 8047 8 13 5794 8049
+ 7938 1
+ 7937 25
= 8051 8052
+ 8036 5
+ 8054 1
= 8055 8037
all 8056
spec 23 7933 1290
spec 8057 5 8058
spec 8053 1 8059
subst 8031 8045 8032 8050 8060
subst 8031 8032 7935 8044 8061
= 7560 13
= 7559 1
* 5 7576
* 17 7579
= 8066 1
+ 5 7933
spec 4910 7933 4911
* 5 7567
+ 5577 8070
* 17 2277
+ 5580 8072
= 8073 1
+ 5 8070
+ 17 8072
= 8076 25
= 8072 1
* 64 17
spec 6539 17 6540
* 59 17
* 69 112
= 8082 548
refl 8081
law 8084
subst 8083 59 64 7659 8085
= 1 8082
spec 84 17 7669
subst 8087 8081 8070 8088 8085
subst 8078 8081 8079 8086 8089
subst 8078 8079 7933 8080 8090
refl 8075
law 8092
subst 8077 8070 7933 8091 8093
+ 1 8072
= 8073 8095
refl 8071
law 8097
subst 8096 5577 5 5603 8098
subst 8074 8075 8068 8094 8099
spec 5610 7567 5611
subst 8067 8071 8068 8100 8101
subst 8067 8068 7934 8069 8102
= 7559 70
refl 712
law 8105
subst 8104 711 7576 7808 8106
subst 8064 8065 7934 8103 8107
refl 713
law 8109
subst 8063 712 7934 8108 8110
subst 8028 8029 7935 8062 8111
refl 714
law 8113
subst 8027 713 7935 8112 8114
subst 7932 7936 7569 8026 8115
refl 715
law 8117
subst 7931 714 7569 8116 8118
subst 7563 7913 7850 7930 8119
subst 7563 7850 7570 7912 8120
subst 7563 7570 717 7849 8121
gen 8122
gen 8123
gen 8124
mp 721 7557 8125
intro 8126
* 2888 5
* 3554 1
s 8129
= 8128 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
= 58 225
imp 8138 89
all 8139
spec 4349 193 1290
spec 419 1 1290
mp 419 8141 8142
= 113 127
imp 8144 89
all 8145
imp 8146 89
imp 853 186
imp 4227 8148
spec 7213 17 7214
spec 8149 112 8150
+ 193 5
= 8152 17
spec 730 5 1290
+ 6 17
= 8155 1
+ 51 13
+ 168 5
= 1 8158
= 8158 1
+ 51 17
+ 8161 5
= 8162 1
+ 51 18
= 8164 415
refl 7067
law 8166
subst 8165 8 13 5794 8167
+ 8161 1
+ 51 25
= 8169 8170
spec 7614 5 7615
spec 8171 1 8172
subst 8163 7067 8157 8168 8173
= 8158 13
= 168 1
+ 5 51
spec 4910 51 4911
+ 17 51
= 1 8179
= 8179 1
+ 5 0
s 8182
+ 17 0
s 8184
= 8185 193
add0 5
law 8187
refl 8183
law 8189
subst 8186 8182 5 8188 8190
addS 5 0
law 8192
subst 8181 8183 6 8191 8193
refl 8177
law 8195
subst 8180 8177 6 8194 8196
subst 8176 8177 5745 8178 8197
refl 7
law 8199
subst 8175 6 5745 8198 8200
subst 8160 7612 8157 8174 8201
subst 8159 7 8157 8202 8200
+ 415 5
spec 7614 1 7615
spec 7613 5 8205
= 8155 42
= 6 1
spec 15 1 1290
spec 14 51 8209
= 1 8177
= 8177 1
s 2339
= 8183 193
add0 1
law 8215
refl 8213
law 8217
subst 8214 2339 1 8216 8218
addS 1 0
law 8220
subst 8212 8213 193 8219 8221
refl 2357
law 8223
subst 8211 2357 193 8222 8224
subst 8208 2357 415 8210 8225
refl 8152
law 8227
subst 8207 193 415 8226 8228
subst 8156 8204 8157 8206 8229
subst 8156 8157 7 8203 8230
subst 8156 7 17 1290 8231
mp 8153 8154 8232
intro 8233
mp 732 8151 8234
mp 8147 8235 1290
mp 1126 8143 8236
* 4503 5
s 7480
= 8238 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
* 2888 1
* 2887 2887
* 2887 8248
s 8249
= 8247 8250
imp 8251 89
all 8252
= 415 2887
imp 8254 89
all 8255
imp 8256 89
spec 660 689 1290
= 415 231
imp 8259 89
all 8260
imp 8261 89
imp 597 8262
imp 1875 8263
spec 604 168 1290
spec 8264 225 8265
mp 1871 8266 5129
mp 4396 8267 1290
mp 8257 8258 8268
* 226 501
s 8270
* 8271 5
s 7465
= 8272 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
* 223 17
* 223 4502
* 8281 8282
+ 8283 5
* 4503 8284
= 8285 8239
imp 8286 89
all 8287
imp 8288 89
* 246 2887
* 1967 8290
+ 8291 1
spec 8278 8292 1290
* 2888 8292
* 3554 8291
s 8295
= 8294 8296
spec 8287 8291 1290
= 8285 1
* 2888 8291
+ 8300 8247
* 4503 8283
+ 8302 8238
= 8303 1
+ 8300 8250
* 4502 4502
* 4502 8306
s 8307
+ 8302 8308
= 8309 1
* 806 8291
s 8311
+ 8300 8312
* 3467 8283
s 8314
+ 8302 8315
= 8316 1
+ 2888 806
* 8318 8291
s 8319
+ 4503 3467
* 8321 8283
s 8322
* 1 8283
s 8324
= 8323 8325
= 1 3583
= 3583 1
+ 246 168
* 8329 362
s 8330
+ 223 246
* 8332 449
s 8333
= 8334 1
+ 2887 806
s 8336
= 1 8321
+ 4503 1
+ 4502 1
s 8340
= 8339 8341
spec 11 2887 1290
spec 8342 806 8343
refl 8318
law 8345
subst 8338 8318 8337 8344 8346
= 8334 193
* 8332 1
+ 234 251
= 8349 8350
+ 226 5
* 8352 1
* 226 1
+ 8354 59
= 8353 8355
all 8356
spec 80 246 1290
spec 8357 168 8358
spec 8351 362 8359
refl 8331
law 8361
subst 8348 8330 8336 8360 8362
subst 8335 8337 8318 8347 8363
* 1 449
s 8365
= 3583 8366
+ 246 17
s 8368
= 1 8332
addS 246 17
law 8371
refl 8329
law 8373
subst 8370 8329 8369 8372 8374
= 226 193
+ 223 112
= 1 8377
refl 8368
law 8379
subst 8378 8368 127 1290 8380
refl 223
law 8382
subst 8376 127 8368 8381 8383
subst 5757 8369 8329 8375 8384
refl 3554
law 8386
subst 8367 223 8329 8385 8387
subst 8328 8331 8318 8364 8388
subst 8327 3554 8318 8389 8387
refl 8320
law 8391
subst 8326 8318 3554 8390 8392
+ 8300 8311
s 8394
+ 8302 8314
s 8396
= 8397 193
= 1 8322
* 8321 1
* 4503 1
* 3467 1
+ 8401 8402
= 8400 8403
+ 8271 5
* 8405 1
* 8271 1
+ 8407 59
= 8406 8408
all 8409
spec 80 2888 1290
spec 8410 806 8411
spec 8404 8291 8412
refl 8319
law 8414
subst 8399 8319 8394 8413 8415
refl 8395
law 8417
subst 8398 8394 8319 8416 8418
addS 8300 8311
law 8420
subst 8317 8395 8320 8419 8421
subst 8317 8320 8296 8393 8422
+ 8302 193
= 8309 8424
= 1 8314
= 8314 1
* 168 1967
* 362 8290
* 8428 8429
* 449 8282
* 1 8431
= 8432 8307
* 246 8281
= 1 8434
= 8434 1
* 246 1953
* 246 17
* 223 8438
= 8439 234
refl 8437
law 8441
subst 8440 1953 362 1290 8442
+ 7937 2277
+ 1359 8444
+ 5 8445
= 1 8439
= 8439 1
+ 5 1359
* 6378 8449
* 5726 6221
= 8451 1
+ 8449 8444
+ 6221 1
+ 17 7631
= 8454 8455
spec 5483 1359 5484
spec 8456 8444 8457
* 51 8449
* 112 8449
+ 8459 8460
* 51 6221
* 127 6221
+ 8462 8463
= 8464 1
+ 8449 8460
+ 6221 8463
= 8467 8454
= 8463 1
+ 2277 7937
+ 1 2576
= 7599 8471
spec 15 2277 1290
spec 8472 7937 8473
* 112 1359
+ 148 8475
* 127 6216
+ 146 8477
= 8478 1
+ 2277 8475
+ 2576 8477
= 8481 7599
= 8477 1
* 5 662
* 17 1091
= 8485 70
refl 8484
law 8487
subst 8486 662 6216 6631 8488
* 2277 17
* 2576 1
* 17 6089
= 8491 8492
spec 7667 112 7668
spec 8493 17 8494
* 148 17
* 146 112
= 8497 548
refl 8496
law 8499
subst 8498 148 2277 6965 8500
= 1 8497
* 146 1
* 127 70
= 8503 8504
spec 6940 5 6941
spec 8505 17 8506
subst 8502 8496 8475 8507 8500
subst 8483 8496 8490 8501 8508
subst 8483 8490 8484 8495 8509
subst 8483 8484 7937 8489 8510
refl 8480
law 8512
subst 8482 8475 7937 8511 8513
+ 1 8477
= 8478 8515
refl 8476
law 8517
subst 8516 148 2277 6965 8518
subst 8479 8480 8470 8514 8519
* 127 25
+ 146 6089
= 8521 8522
* 225 8
+ 6091 5742
= 8524 8525
all 8526
spec 74 112 1290
spec 8527 5 8528
spec 8523 1359 8529
subst 8469 8476 8470 8520 8530
subst 8469 8470 8444 8474 8531
refl 8466
law 8533
subst 8468 8460 8444 8532 8534
+ 1 8463
= 8464 8536
= 8462 1
* 51 1359
+ 343 8539
+ 2785 7011
= 8541 1
+ 5 8539
+ 17 7011
= 8544 25
spec 56 1359 1290
refl 8543
law 8547
subst 8545 8539 1359 8546 8548
+ 1 7011
= 8541 8550
refl 8540
law 8552
subst 8551 343 5 7025 8553
subst 8542 8543 8449 8549 8554
spec 7032 1359 7038
subst 8538 8540 8449 8555 8556
refl 8461
law 8558
subst 8537 8459 8449 8557 8559
subst 8465 8466 8453 8535 8560
spec 7133 8449 7134
subst 8452 8461 8453 8561 8562
subst 8452 8453 8446 8458 8563
* 6378 1953
* 5726 8438
= 8566 7131
= 8438 1
* 8161 5
* 6378 17
= 8570 1
+ 343 69
+ 2785 662
= 8573 1
+ 5 69
+ 17 662
= 8576 25
refl 8575
law 8578
subst 8577 69 1359 7838 8579
= 8573 7962
refl 8572
law 8582
subst 8581 343 5 7025 8583
subst 8574 8575 8449 8580 8584
= 7112 7115
spec 5749 17 5750
spec 8586 5 8587
subst 8571 8572 8449 8585 8588
= 8438 7567
= 246 1
spec 4035 51 4036
= 1 6585
= 6585 1
= 6590 193
add0 17
law 8596
refl 8185
law 8598
subst 8595 8184 17 8597 8599
addS 17 0
law 8601
subst 8594 8185 168 8600 8602
refl 8179
law 8604
subst 8593 8179 168 8603 8605
subst 8591 8179 8161 8592 8606
refl 1953
law 8608
subst 8590 168 8161 8607 8609
subst 8568 8569 8449 8589 8610
refl 8565
law 8612
subst 8567 1953 8449 8611 8613
* 1 8438
= 8439 8615
subst 8616 246 6378 6603 8442
subst 8448 8565 8450 8614 8617
subst 8448 8450 8446 8564 8618
subst 8447 8437 8446 8619 8442
+ 5 2277
* 8161 8621
+ 17 2576
* 6378 8623
= 8624 1
+ 1359 7937
+ 8621 8626
+ 6216 8036
+ 8623 8628
= 8629 1
+ 2277 8626
+ 5 8631
+ 2576 8628
+ 17 8633
= 8634 25
= 8633 1
+ 1359 8470
+ 2576 8036
+ 6216 8638
= 8639 7631
refl 8637
law 8641
subst 8640 8470 8444 8474 8642
+ 2576 7631
+ 6216 7599
= 8644 8645
+ 989 8
+ 989 1
+ 5 8648
= 8647 8649
all 8650
spec 34 2277 1290
spec 8651 1359 8652
spec 8646 7937 8653
subst 8636 8637 8445 8643 8654
refl 8632
law 8656
subst 8635 8631 8445 8655 8657
+ 8623 1
+ 17 7599
= 8659 8660
spec 5483 2277 5484
spec 8661 8626 8662
subst 8630 8632 8446 8658 8663
* 51 8621
* 17 8621
+ 8665 8666
* 51 8623
* 112 8623
+ 8668 8669
= 8670 1
+ 8621 8666
+ 8623 8669
= 8673 8659
= 8669 1
+ 69 8072
* 112 2576
+ 662 8677
= 8678 1
+ 1359 8072
+ 6216 8677
= 8681 7631
= 8677 1
* 1359 112
spec 7705 112 7706
* 662 127
= 8686 6081
refl 8082
law 8688
subst 8687 69 1359 7838 8689
= 1 8686
spec 7980 112 7981
subst 8691 8082 8072 8692 8689
subst 8683 8082 8684 8690 8693
subst 8683 8684 7937 8685 8694
refl 8680
law 8696
subst 8682 8072 7937 8695 8697
+ 1 8677
= 8678 8699
refl 8676
law 8701
subst 8700 69 1359 7838 8702
subst 8679 8680 8626 8698 8703
* 112 25
+ 662 606
= 8705 8706
spec 6436 5 6437
spec 8707 2277 8708
subst 8675 8676 8626 8704 8709
refl 8672
law 8711
subst 8674 8666 8626 8710 8712
+ 1 8669
= 8670 8714
= 8668 1
+ 343 7741
* 51 2576
+ 2785 8718
= 8719 1
+ 5 7741
+ 17 8718
= 8722 25
spec 56 2277 1290
refl 8721
law 8725
subst 8723 7741 2277 8724 8726
+ 1 8718
= 8719 8728
refl 8717
law 8730
subst 8729 343 5 7025 8731
subst 8720 8721 8621 8727 8732
spec 7032 2277 7038
subst 8716 8717 8621 8733 8734
refl 8667
law 8736
subst 8715 8665 8621 8735 8737
subst 8671 8672 8627 8713 8738
spec 8586 8621 8587
subst 8625 8667 8627 8739 8740
subst 8625 8627 8446 8664 8741
* 8161 1967
* 6378 8281
= 8744 7112
= 8281 1
* 6378 5
* 5726 17
= 8748 1
+ 343 148
+ 2785 146
= 8751 1
+ 5 148
+ 17 146
= 8754 25
refl 8753
law 8756
subst 8755 148 2277 6965 8757
+ 1 146
= 8751 8759
refl 8750
law 8761
subst 8760 343 5 7025 8762
subst 8752 8753 8621 8758 8763
spec 7133 5 7134
subst 8749 8750 8621 8764 8765
= 8281 7567
refl 1967
law 8768
subst 8767 246 6378 6603 8769
subst 8746 8747 8621 8766 8770
refl 8743
law 8772
subst 8745 1967 8621 8771 8773
* 1 8281
= 8434 8775
refl 8428
law 8777
subst 8776 168 8161 8607 8778
subst 8436 8743 8622 8774 8779
subst 8436 8622 8446 8742 8780
subst 8436 8446 8437 8620 8781
subst 8436 8437 2887 8443 8782
subst 8435 8428 2887 8783 8778
* 4502 1
= 8785 8307
= 1 8431
= 8431 1
* 362 246
* 8789 2887
* 449 223
* 8791 4502
* 1 4502
= 8792 8793
* 449 1
= 8795 8365
spec 66 362 1290
spec 8796 246 8797
refl 8790
law 8799
subst 8794 8789 2887 8798 8800
= 1 8792
* 8791 1
* 449 234
= 8803 8804
* 1738 1
* 501 59
= 8806 8807
all 8808
spec 86 362 1290
spec 8809 246 8810
spec 8805 2887 8811
subst 8802 8790 8429 8812 8800
subst 8788 8790 8248 8801 8813
refl 8429
law 8815
subst 8787 8429 8248 8814 8816
refl 8249
law 8818
subst 8786 8248 8429 8817 8819
subst 8433 2887 8428 8784 8820
* 8281 1
* 3467 8822
* 8434 8795
= 8823 8824
* 3513 59
* 501 1
* 231 8827
= 8826 8828
all 8829
* 226 17
* 8831 59
* 521 70
= 8832 8833
all 8834
all 8835
spec 668 168 1290
spec 8836 362 8837
spec 8830 1967 8838
spec 8825 8290 8839
subst 8427 8430 8249 8821 8840
refl 8311
law 8842
subst 8426 8311 8249 8841 8843
refl 8305
law 8845
subst 8425 8249 8311 8844 8846
subst 8310 8313 8296 8423 8847
+ 8302 1
= 8303 8849
refl 8301
law 8851
subst 8850 8247 8250 1290 8852
subst 8304 8305 8296 8848 8853
+ 8283 1
* 4503 8855
+ 8302 8401
= 8856 8857
* 8271 8
+ 8272 8407
= 8859 8860
all 8861
spec 74 2888 1290
spec 8862 8291 8863
spec 8858 1 8864
subst 8299 8301 8296 8854 8865
mp 8297 8298 8866
intro 8867
mp 8289 8293 8868
intro 8869
mp 8280 1290 8870
intro 8871
gen 8872
mp 8253 8269 8873
intro 8874
dne 8875
mp 8246 1290 8876
intro 8877
gen 8878
mp 8140 8237 8879
intro 8880
dne 8881
mp 8137 1290 8882
intro 8883
gen 8884
mp 218 1290 8885
intro 8886
dne 8887
intro 8888
intro 8889
intro 8890
intro 8891
gen 8892
gen 8893
gen 8894
gen 8895
mp 710 8127 8896
intro 8897
* 1091 69
= 8899 1
* 112 83
* 112 69
* 127 8902
= 8903 1
* 112 6538
* 146 148
= 1 8906
spec 8505 70 8506
refl 664
law 8909
subst 8907 664 8905 8908 8910
= 8903 6089
= 8902 1
* 17 148
= 1 8914
= 8914 1
= 8914 70
refl 6538
law 8918
subst 8917 70 7567 7691 8919
subst 8916 8070 7933 8091 8920
subst 8915 6538 7933 8921 8919
* 17 64
= 8475 1
* 1 69
= 8484 59
refl 8925
law 8927
subst 8926 69 1359 7838 8928
* 7567 5
spec 7683 5 7684
* 70 5
= 8496 7567
refl 8932
law 8934
subst 8933 70 7567 7691 8935
= 1 8496
spec 7666 5 7696
subst 8937 8932 8923 8938 8935
subst 8924 8932 8930 8936 8939
subst 8924 8930 8925 8931 8940
subst 8924 8925 7933 8929 8941
= 8902 606
refl 83
law 8944
subst 8943 59 64 7659 8945
subst 8913 8923 7933 8942 8946
subst 8913 7933 6538 8922 8947
refl 8901
law 8949
subst 8912 83 6538 8948 8950
subst 8904 8905 664 8911 8951
spec 6939 59 6942
subst 8900 8901 664 8952 8953
gen 8954
gen 8955
gen 8956
gen 8957
mp 669 8898 8958
intro 8959
spec 651 1 1290
mp 597 8961 1290
* 17 7564
s 8963
= 1956 8964
imp 8965 89
all 8966
imp 8967 89
s 59
* 6 8969
= 8970 655
spec 8966 8969 1290
s 64
* 193 8973
* 1 1
* 1 8975
s 8976
= 8974 8977
subst 3156 5 193 1290 3158
* 6 5
s 8980
* 3140 8981
= 8982 1
+ 8975 8976
+ 8975 8984
+ 8975 8985
+ 1 8986
+ 1 8987
+ 1 8988
+ 51 8989
+ 51 8990
* 193 193
* 193 8992
s 8993
* 6 6
* 6 8995
s 8996
= 1 8997
= 8997 1
+ 8990 51
+ 653 654
+ 653 9001
+ 653 9002
+ 5 9003
+ 5 9004
+ 5 9005
+ 51 9006
+ 9007 51
= 9008 1
+ 8989 51
+ 51 9010
+ 9006 51
+ 51 9012
= 9013 415
= 9012 1
+ 51 8988
+ 1 9016
spec 7068 8988 7070
+ 8988 51
+ 1 9019
+ 9005 51
+ 5 9021
= 9022 8
= 9021 1
+ 51 8987
+ 1 9025
spec 7068 8987 7070
+ 8987 51
+ 1 9028
+ 9004 51
+ 5 9030
= 9031 8
= 9030 1
+ 51 8986
+ 1 9034
spec 7068 8986 7070
+ 8986 51
+ 1 9037
+ 9003 51
+ 5 9039
= 9040 8
= 9039 1
+ 51 8985
+ 8975 9043
+ 653 415
+ 653 1
+ 51 9046
= 9045 9047
+ 7564 8
+ 7564 1
+ 5 9050
= 9049 9051
all 9052
spec 34 8975 1290
spec 9053 51 9054
spec 9048 8985 9055
+ 8985 51
+ 8975 9057
+ 9002 51
+ 653 9059
= 9060 9046
= 9059 1
+ 51 8984
+ 8975 9063
spec 9048 8984 9055
+ 8984 51
+ 8975 9066
+ 9001 51
+ 653 9068
= 9069 9046
= 9068 1
+ 51 8976
+ 8975 9072
spec 9048 8976 9055
+ 8976 51
+ 8975 9075
+ 654 51
+ 653 9077
= 9078 9046
+ 654 1
+ 1 654
= 9080 9081
spec 15 8976 1290
spec 9082 51 9083
refl 9076
law 9085
subst 9079 9075 9072 9084 9086
+ 9001 1
+ 653 9080
= 9088 9089
+ 7564 5
+ 9091 1
= 9092 9049
all 9093
spec 23 8975 1290
spec 9094 8976 9095
spec 9090 51 9096
subst 9071 9076 9073 9087 9097
subst 9071 9073 9063 9074 9098
refl 9067
law 9100
subst 9070 9066 9063 9099 9101
+ 9002 1
+ 653 9088
= 9103 9104
spec 9094 8984 9095
spec 9105 51 9106
subst 9062 9067 9064 9102 9107
subst 9062 9064 9043 9065 9108
refl 9058
law 9110
subst 9061 9057 9043 9109 9111
+ 9003 1
+ 653 9103
= 9113 9114
spec 9094 8985 9095
spec 9115 51 9116
subst 9042 9058 9044 9112 9117
subst 9042 9044 9034 9056 9118
refl 9038
law 9120
subst 9041 9037 9034 9119 9121
+ 9004 1
+ 5 9113
= 9123 9124
spec 22 8986 5526
spec 9125 51 9126
subst 9033 9038 9035 9122 9127
subst 9033 9035 9025 9036 9128
refl 9029
law 9130
subst 9032 9028 9025 9129 9131
+ 9005 1
+ 5 9123
= 9133 9134
spec 22 8987 5526
spec 9135 51 9136
subst 9024 9029 9026 9132 9137
subst 9024 9026 9016 9027 9138
refl 9020
law 9140
subst 9023 9019 9016 9139 9141
+ 9006 1
+ 5 9133
= 9143 9144
spec 22 8988 5526
spec 9145 51 9146
subst 9015 9020 9017 9142 9147
subst 9015 9017 8990 9018 9148
refl 9011
law 9150
subst 9014 9010 8990 9149 9151
+ 9007 1
+ 51 9143
= 9153 9154
spec 7614 8989 7615
spec 9155 51 9156
subst 9009 9011 8991 9152 9157
s 8990
= 1 9008
+ 8990 0
s 9161
+ 9007 0
s 9163
= 9164 193
add0 8990
law 9166
refl 9162
law 9168
subst 9165 9161 8990 9167 9169
addS 8990 0
law 9171
subst 9009 9162 9159 9170 9172
refl 9000
law 9174
subst 9160 9000 9159 9173 9175
= 8997 193
= 8996 1
+ 1 8975
+ 1 9179
+ 51 9180
* 415 9181
+ 5 653
+ 5 9183
+ 51 9184
* 5745 9185
= 9186 1
+ 1 8985
+ 9181 9188
+ 5 9002
+ 9185 9190
= 9191 1
+ 9180 9188
+ 51 9193
+ 9184 9190
+ 51 9195
= 9196 415
= 9195 1
+ 9179 9188
+ 1 9199
+ 9183 9190
+ 5 9201
= 9202 8
= 9201 1
+ 8975 9188
+ 1 9205
+ 653 9190
+ 5 9207
= 9208 8
+ 653 8
+ 5 9046
= 9210 9211
spec 9053 1 9054
spec 9212 8985 9213
refl 9206
law 9215
subst 9209 9205 8987 9214 9216
+ 9183 1
= 9218 9211
spec 22 8975 5526
spec 9219 9188 9220
subst 9204 9206 8988 9217 9221
refl 9200
law 9223
subst 9203 9199 8988 9222 9224
+ 9184 1
+ 5 9218
= 9226 9227
spec 22 9179 5526
spec 9228 9188 9229
subst 9198 9200 8989 9225 9230
refl 9194
law 9232
subst 9197 9193 8989 9231 9233
+ 9185 1
+ 51 9226
= 9235 9236
spec 7614 9180 7615
spec 9237 9188 9238
subst 9192 9194 8990 9234 9239
* 51 9181
* 1 9181
+ 9241 9242
* 51 9185
* 5 9185
+ 9244 9245
= 9246 1
+ 9181 9242
+ 9185 9245
= 9249 9235
= 9245 1
* 1 9180
+ 52 9252
* 5 9184
+ 5577 9254
= 9255 1
+ 1 9252
+ 5 9254
= 9258 8
= 9254 1
* 1 9179
+ 8975 9261
* 5 9183
+ 653 9263
= 9264 9046
* 5 8
+ 653 59
= 9266 9267
spec 73 1 5631
spec 9268 8975 9269
refl 9262
law 9271
subst 9265 9261 8984 9270 9272
spec 9268 9179 9269
subst 9260 9262 8985 9273 9274
refl 9257
law 9276
subst 9259 9252 8985 9275 9277
+ 1 9254
= 9255 9279
refl 9253
law 9281
subst 9280 52 1 5639 9282
subst 9256 9257 9188 9278 9283
spec 5646 9180 5647
subst 9251 9253 9188 9284 9285
refl 9248
law 9287
subst 9250 9242 9188 9286 9288
+ 1 9245
= 9246 9290
= 9244 1
* 51 9180
+ 2247 9293
* 51 9184
+ 2247 9295
= 9296 1
+ 51 9293
+ 51 9295
= 9299 415
= 9295 1
* 51 9179
+ 55 9302
* 51 9183
+ 343 9304
= 9305 1
+ 1 9302
+ 5 9304
= 9308 8
= 9304 1
* 51 8975
+ 55 9311
* 51 653
+ 343 9313
= 9314 1
+ 1 9311
+ 5 9313
= 9317 8
spec 56 8975 1290
refl 9316
law 9320
subst 9318 9311 8975 9319 9321
+ 1 9313
= 9314 9323
refl 9312
law 9325
subst 9324 55 1 2166 9326
subst 9315 9316 9179 9322 9327
spec 7036 1 7037
spec 7035 8975 9329
subst 9310 9312 9179 9328 9330
refl 9307
law 9332
subst 9309 9302 9179 9331 9333
+ 1 9304
= 9305 9335
refl 9303
law 9337
subst 9336 55 1 2166 9338
subst 9306 9307 9180 9334 9339
spec 7035 9179 9329
subst 9301 9303 9180 9340 9341
refl 9298
law 9343
subst 9300 9293 9180 9342 9344
+ 1 9295
= 9296 9346
refl 9294
law 9348
subst 9347 2247 51 2330 9349
subst 9297 9298 9181 9345 9350
spec 7759 9180 7760
subst 9292 9294 9181 9351 9352
refl 9243
law 9354
subst 9291 9241 9181 9353 9355
subst 9247 9248 9189 9289 9356
spec 5749 1 5750
spec 5748 9181 9358
subst 9187 9243 9189 9357 9359
subst 9187 9189 8990 9240 9360
* 415 8992
* 5745 8995
= 9363 5746
= 8995 1
* 415 415
* 5745 5745
= 9367 1
+ 415 9179
spec 7613 9179 8205
* 1 415
+ 7757 9371
* 51 5745
* 5 5745
+ 9373 9374
= 9375 1
+ 415 9371
+ 5745 9374
= 9378 7612
= 9374 1
+ 52 8975
+ 5577 653
+ 1 653
= 9382 9383
refl 9381
law 9385
subst 9384 52 1 5639 9386
spec 5646 1 5647
subst 9380 9381 9179 9387 9388
refl 9377
law 9390
subst 9379 9371 9179 9389 9391
+ 1 9374
= 9375 9393
= 9373 1
+ 2247 343
= 9396 1
+ 51 55
+ 51 343
= 9399 415
refl 9398
law 9401
subst 9400 55 1 2166 9402
+ 1 343
= 9396 9404
refl 7758
law 9406
subst 9405 2247 51 2330 9407
subst 9397 9398 415 9403 9408
spec 7759 1 7760
subst 9395 7758 415 9409 9410
refl 9372
law 9412
subst 9394 7757 415 9411 9413
subst 9376 9377 9369 9392 9414
spec 5748 415 9358
subst 9368 9372 9369 9415 9416
subst 9368 9369 9181 9370 9417
* 415 193
* 5745 6
= 9420 5746
refl 9419
law 9422
subst 9421 193 415 8226 9423
* 1 6
= 8995 9425
refl 8992
law 9427
subst 9426 193 415 8226 9428
subst 9365 9419 9366 9424 9429
subst 9365 9366 9181 9418 9430
refl 9362
law 9432
subst 9364 8992 9181 9431 9433
* 1 8995
= 8996 9435
refl 8993
law 9437
subst 9436 193 415 8226 9438
subst 9178 9362 9182 9434 9439
subst 9178 9182 8990 9361 9440
refl 8994
law 9442
subst 9177 8993 8990 9441 9443
subst 8999 9159 9000 9176 9444
subst 8999 9000 8991 9158 9445
subst 8998 8994 8991 9446 9443
+ 51 415
+ 51 9179
* 9448 9449
+ 51 5745
+ 51 9183
* 9451 9452
= 9453 1
+ 1 9188
+ 51 9455
+ 9449 9456
+ 5 9190
+ 51 9458
+ 9452 9459
= 9460 1
+ 9179 9456
+ 51 9462
+ 9183 9459
+ 51 9464
= 9465 415
= 9464 1
+ 8975 9456
+ 1 9468
+ 653 9459
+ 5 9470
= 9471 8
= 9470 1
+ 8975 9455
+ 51 9474
+ 653 9458
+ 51 9476
= 9477 415
= 9476 1
spec 9212 9188 9213
subst 9479 9206 8988 9217 9480
refl 9475
law 9482
subst 9478 9474 8988 9481 9483
spec 9048 9455 9055
subst 9473 9475 9016 9484 9485
refl 9469
law 9487
subst 9472 9468 9016 9486 9488
spec 9219 9456 9220
subst 9467 9469 9017 9489 9490
subst 9467 9017 8990 9018 9491
refl 9463
law 9493
subst 9466 9462 8990 9492 9494
+ 9452 1
+ 51 9218
= 9496 9497
spec 7614 9179 7615
spec 9498 9456 9499
subst 9461 9463 8991 9495 9500
* 51 9449
* 415 9449
+ 9502 9503
* 51 9452
* 5745 9452
+ 9505 9506
= 9507 1
+ 9449 9503
+ 9452 9506
= 9510 9496
= 9506 1
+ 1 8984
+ 9449 9513
+ 5 9001
+ 9452 9515
= 9516 1
+ 9179 9513
+ 51 9518
+ 9183 9515
+ 51 9520
= 9521 415
= 9520 1
+ 8975 9513
+ 1 9524
+ 653 9515
+ 5 9526
= 9527 8
spec 9212 8984 9213
refl 9525
law 9530
subst 9528 9524 9188 9529 9531
spec 9219 9513 9220
subst 9523 9525 9455 9532 9533
refl 9519
law 9535
subst 9522 9518 9455 9534 9536
spec 9498 9513 9499
subst 9517 9519 9456 9537 9538
* 1 9449
+ 9502 9540
* 5 9452
+ 9505 9542
= 9543 1
+ 9449 9540
+ 9452 9542
= 9546 9496
= 9542 1
+ 52 9261
+ 5577 9263
= 9550 1
+ 1 9261
+ 5 9263
= 9553 8
refl 9552
law 9555
subst 9554 9261 8984 9270 9556
+ 1 9263
= 9550 9558
refl 9549
law 9560
subst 9559 52 1 5639 9561
subst 9551 9552 9513 9557 9562
spec 5646 9179 5647
subst 9548 9549 9513 9563 9564
refl 9545
law 9566
subst 9547 9540 9513 9565 9567
+ 1 9542
= 9543 9569
= 9505 1
+ 2247 9302
+ 2247 9304
= 9573 1
+ 51 9302
+ 51 9304
= 9576 415
refl 9575
law 9578
subst 9577 9302 9179 9331 9579
= 9573 9335
refl 9572
law 9582
subst 9581 2247 51 2330 9583
subst 9574 9575 9449 9580 9584
spec 7759 9179 7760
subst 9571 9572 9449 9585 9586
refl 9541
law 9588
subst 9570 9502 9449 9587 9589
subst 9544 9545 9514 9568 9590
spec 5748 9449 9358
subst 9512 9541 9514 9591 9592
subst 9512 9514 9456 9539 9593
refl 9509
law 9595
subst 9511 9503 9456 9594 9596
+ 1 9506
= 9507 9598
refl 9504
law 9600
subst 9599 9502 9449 9587 9601
subst 9508 9509 9457 9597 9602
* 9451 1
+ 55 5746
= 9604 9605
spec 5749 415 5750
spec 9606 9449 9607
subst 9454 9504 9457 9603 9608
subst 9454 9457 8991 9501 9609
* 193 1
s 9611
* 9448 9612
* 9451 8981
= 9614 9604
= 8981 1
+ 9179 51
+ 9183 51
= 9618 1
+ 51 8975
+ 1 9620
spec 7068 8975 7070
+ 8975 51
+ 1 9623
+ 653 51
+ 5 9625
= 9626 8
= 9046 9383
spec 15 8975 1290
spec 9628 51 9629
refl 9624
law 9631
subst 9627 9623 9620 9630 9632
spec 9219 51 9220
subst 9619 9624 9621 9633 9634
subst 9619 9621 9449 9622 9635
s 9179
= 1 9618
+ 9179 0
s 9639
+ 9183 0
s 9641
= 9642 193
add0 9179
law 9644
refl 9640
law 9646
subst 9643 9639 9179 9645 9647
addS 9179 0
law 9649
subst 9619 9640 9637 9648 9650
refl 9617
law 9652
subst 9638 9617 9637 9651 9653
= 8981 193
= 8980 1
* 415 1
* 5745 5
= 9658 1
+ 55 8975
+ 343 653
= 9661 9383
refl 9660
law 9663
subst 9662 55 1 2166 9664
spec 5748 1 9358
subst 9659 9660 9179 9665 9666
= 8980 64
refl 9611
law 9669
subst 9668 193 415 8226 9670
subst 9656 9657 9179 9667 9671
refl 9612
law 9673
subst 9655 9611 9179 9672 9674
subst 9616 9637 9617 9654 9675
subst 9616 9617 9449 9636 9676
refl 9613
law 9678
subst 9615 9612 9449 9677 9679
* 1 8981
= 8982 9681
s 193
= 3140 1
+ 415 51
+ 5745 51
= 9686 1
+ 51 2357
+ 51 8177
= 9689 415
refl 9688
law 9691
subst 9690 2357 415 8210 9692
spec 7613 51 8205
subst 9687 9688 9448 9693 9694
s 415
= 1 9686
+ 415 0
s 9698
+ 5745 0
s 9700
= 9701 193
add0 415
law 9703
refl 9699
law 9705
subst 9702 9698 415 9704 9706
addS 415 0
law 9708
subst 9687 9699 9696 9707 9709
refl 9685
law 9711
subst 9697 9685 9696 9710 9712
= 3140 193
refl 9683
law 9715
subst 9714 193 415 8226 9716
subst 9684 9696 9685 9713 9717
subst 9684 9685 9448 9695 9718
* 9683 9612
refl 9720
law 9721
subst 9682 9683 9448 9719 9722
subst 8983 9613 9450 9680 9723
subst 8983 9450 8991 9610 9724
subst 8983 8991 8994 9447 9725
subst 8978 193 5 8979 9726
mp 8971 8972 9727
intro 9728
mp 8968 1290 9729
intro 9730
gen 9731
mp 196 8962 9732
intro 9733
dne 9734
intro 9735
gen 9736
mp 661 8960 9737
intro 9738
spec 198 1 1290
spec 1530 1 1531
mp 597 9741 1290
subst 1828 1 0 1290 1837
mp 1528 9742 9743
intro 9744
mp 192 9740 9745
intro 9746
gen 9747
mp 652 9739 9748
intro 9749
= 8 246
imp 9751 89
all 9752
imp 9753 89
imp 9754 636
imp 597 9755
all 9756
imp 9757 640
imp 9758 89
imp 9759 89
imp 597 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 648 9765
all 9766
= 8 0
imp 9768 89
all 9769
imp 9770 89
imp 9771 636
imp 597 9772
all 9773
imp 9774 200
imp 9775 89
imp 9776 89
imp 597 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
ind 648
= 59 168
imp 9784 89
all 9785
imp 9786 89
imp 9771 9787
imp 597 9788
all 9789
imp 102 89
imp 9790 9791
imp 9792 89
imp 9793 89
imp 419 9794
imp 9795 89
spec 9780 193 1290
mp 419 1290 8142
= 415 0
imp 9799 89
all 9800
imp 9801 89
spec 181 0 1290
spec 1541 1 1542
spec 1540 0 9804
mp 597 9805 1290
mp 9771 9806 1290
mp 9802 9803 9807
intro 9808
dne 9809
intro 9810
intro 9811
gen 9812
mp 9790 1290 9813
mp 102 9814 4879
intro 9815
mp 9793 9798 9816
intro 9817
mp 9796 9797 9818
intro 9819
mp 9782 9783 9820
= 8 223
imp 9822 89
all 9823
imp 9824 89
imp 9825 636
imp 597 9826
all 9827
imp 853 89
imp 9828 9829
imp 9830 89
imp 9831 89
imp 597 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
* 5 168
= 415 9838
imp 9839 89
all 9840
imp 9841 89
* 17 246
= 59 9843
imp 9844 89
all 9845
imp 9846 89
imp 9754 9847
imp 597 9848
all 9849
= 113 9838
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9850 9855
imp 9856 89
imp 9857 89
imp 9842 9858
imp 9859 89
spec 9835 9425 1290
spec 604 1 1290
spec 603 6 9862
mp 597 9863 1290
spec 419 5 1290
mp 1536 9864 9865
mp 9842 1290 9866
= 1 168
imp 9868 89
= 70 112
imp 9870 89
all 9871
imp 9872 89
= 70 148
imp 9874 89
all 9875
imp 9876 89
imp 9873 9877
spec 617 1 1290
spec 616 5 9879
spec 9878 168 9880
imp 677 725
imp 597 9882
spec 9883 1 1290
mp 597 9884 1290
spec 619 17 7446
spec 209 168 7444
mp 9754 9887 1290
mp 9869 9888 1290
mp 263 9886 9889
mp 632 9885 9890
mp 636 9881 9891
mp 9847 1290 9892
intro 9893
= 64 9838
spec 9845 5 1290
= 7567 9843
subst 1828 1 168 1290 1837
* 1 246
= 251 9899
spec 66 168 1290
spec 9900 5 9901
subst 9897 168 1 9898 9902
mp 9895 9896 9903
intro 9904
mp 9847 1290 9905
intro 9906
mp 9869 9894 9907
intro 9908
dne 9909
intro 9910
intro 9911
gen 9912
mp 9850 1290 9913
= 8 9838
imp 9915 89
all 9916
imp 9917 89
spec 4027 1 4028
spec 5047 9425 9919
mp 121 9920 1290
spec 627 1 1290
spec 626 6 9922
mp 1536 9923 9865
mp 9918 9921 9924
mp 9854 9914 9925
intro 9926
mp 9857 9867 9927
intro 9928
mp 9860 9861 9929
intro 9930
intro 9931
mp 121 1290 1290
intro 9933
intro 9934
mp 641 1290 9935
intro 9936
dne 9937
mp 121 9932 9938
intro 9939
mp 639 1290 1290
intro 9941
intro 9942
mp 641 1290 9943
intro 9944
dne 9945
mp 639 9940 9946
intro 9947
mp 642 1290 1290
intro 9949
intro 9950
mp 644 1290 9951
intro 9952
dne 9953
mp 642 9948 9954
intro 9955
mp 644 1290 4205
intro 9957
dne 9958
mp 597 9956 9959
intro 9960
mp 645 9961 1290
mp 9837 1290 9962
intro 9963
gen 9964
mp 647 1290 9965
intro 9966
dne 9967
intro 9968
gen 9969
mp 9767 9821 9970
gen 9971
mp 650 9750 9972
intro 9973
+ 5580 1
= 9975 69
imp 9976 89
all 9977
imp 9978 89
= 25 5580
imp 9980 89
all 9981
imp 9982 89
= 113 6423
imp 9984 89
all 9985
imp 9986 89
+ 6423 1
= 9988 5
imp 9989 89
all 9990
imp 9991 89
imp 9992 121
imp 9987 9993
spec 5048 5577 5049
spec 9994 59 9995
= 5 5577
imp 1108 121
spec 110 5 1290
spec 9998 5577 9999
= 1 5580
refl 5577
law 10002
subst 10001 5577 5 5603 10003
mp 9997 10000 10004
mp 9983 9996 10005
= 9988 148
imp 10007 89
all 10008
imp 10009 89
imp 597 10010
imp 7257 10011
= 147 1101
imp 10013 89
all 10014
imp 10015 89
imp 108 10016
imp 5098 10017
all 10018
* 225 17
+ 10020 1
= 10021 148
imp 10022 89
all 10023
imp 10024 89
imp 108 10025
imp 1922 10026
all 10027
all 10028
spec 157 5 1290
spec 10029 5 10030
spec 10019 51 10031
spec 10012 1 10032
mp 4240 10033 4242
mp 597 10034 1290
mp 9979 10006 10035
intro 10036
gen 10037
gen 10038
mp 628 9974 10039
intro 10040
+ 8179 1
= 10042 8177
imp 10043 89
all 10044
imp 10045 89
= 6302 18
imp 10047 89
all 10048
imp 10049 89
imp 10050 5045
all 10051
spec 166 5 1290
spec 10052 1 10053
spec 164 51 10054
= 169 8177
imp 10056 89
all 10057
imp 10058 89
= 10042 168
imp 10060 89
all 10061
imp 10062 89
+ 6585 1
= 10064 246
imp 10065 89
all 10066
imp 10067 89
= 10064 5
imp 10069 89
all 10070
imp 10071 89
imp 2099 10072
imp 10068 10073
+ 5758 1
= 10075 17
imp 10076 89
all 10077
imp 10078 89
= 10075 5
imp 10080 89
all 10081
imp 10082 89
imp 108 10083
imp 10079 10084
all 10085
spec 125 8177 1290
spec 10086 6 10087
spec 10074 2357 10088
= 8177 6
imp 8181 10072
spec 110 8177 1290
spec 10091 6 10092
refl 6
law 10094
subst 9868 6 5745 8198 10095
subst 8181 5745 6 10096 8178
mp 10090 10093 10097
mp 10063 10089 10098
= 7 8177
imp 10100 89
all 10101
imp 10102 89
imp 186 2099
imp 1940 10104
spec 2398 193 2399
spec 10105 2357 10106
mp 173 10107 1290
= 193 2357
imp 8208 186
spec 110 193 1290
spec 10110 2357 10111
subst 8211 2357 415 8210 8224
subst 8208 415 2357 10113 8226
mp 10109 10112 10114
mp 10103 10108 10115
mp 10059 10099 10116
mp 10046 10055 10117
intro 10118
gen 10119
gen 10120
mp 621 10041 10121
intro 10122
= 6089 662
imp 10124 89
all 10125
imp 10126 89
* 112 64
= 10128 69
spec 10125 64 1290
* 127 1359
= 10131 1
* 606 5
* 1101 17
= 10134 7567
refl 10133
law 10136
subst 10135 606 17 1290 10137
= 1 10134
spec 6940 1 6941
spec 6468 5 10140
subst 10139 10133 10128 10141 10137
subst 10132 10133 69 10138 10142
mp 10129 10130 10143
intro 10144
mp 10127 1290 10145
intro 10146
gen 10147
mp 609 1290 10148
intro 10149
dne 10150
intro 10151
gen 10152
gen 10153
gen 10154
mp 618 10123 10155
intro 10156
+ 2247 1
= 10158 69
imp 10159 89
all 10160
imp 10161 89
= 415 2247
imp 10163 89
all 10164
imp 10165 89
= 10158 5
imp 10167 89
all 10168
imp 10169 89
imp 10170 597
imp 10166 10171
spec 1541 2247 1542
spec 10172 59 10173
= 51 2247
= 51 1
imp 10176 597
spec 110 51 1290
spec 10177 2247 10178
= 1 2247
refl 2247
law 10181
subst 10180 2247 51 2330 10182
mp 10175 10179 10183
mp 10166 10174 10184
= 10158 148
imp 10186 89
all 10187
imp 10188 89
imp 597 10189
imp 787 10190
= 5109 1101
imp 10192 89
all 10193
imp 10194 89
imp 108 10195
imp 673 10196
all 10197
spec 5124 5 5125
spec 10198 51 10199
spec 10191 1 10200
mp 593 10201 1290
mp 597 10202 1290
mp 10162 10185 10203
intro 10204
intro 10205
gen 10206
gen 10207
mp 605 10157 10208
intro 10209
= 224 2436
imp 10211 89
all 10212
imp 10213 89
+ 2441 127
= 17 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10214 10220
imp 10221 89
imp 10222 89
imp 2430 10223
imp 10224 89
imp 10225 89
imp 357 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
= 386 2436
imp 10235 89
all 10236
imp 10237 89
+ 2441 112
= 17 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10238 10244
imp 10245 89
imp 10246 89
imp 2430 10247
imp 10248 89
imp 10249 89
imp 357 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 104
imp 10234 10259
all 10260
all 10261
imp 587 10262
all 10263
imp 361 465
all 10265
all 10266
= 224 344
imp 10268 89
all 10269
imp 10270 89
+ 349 127
= 17 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 10271 10277
imp 10278 89
imp 10279 89
imp 10267 10280
imp 10281 89
imp 10282 89
imp 357 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10267 399
imp 10292 89
imp 10293 89
imp 357 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 104
imp 10291 10303
all 10304
all 10305
ind 587
imp 361 517
all 10308
all 10309
imp 10310 399
imp 10311 89
imp 10312 89
imp 357 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 411
spec 413 17 1290
spec 10322 1 10323
mp 10302 10324 1290
subst 1828 1 51 10325 1837
spec 10322 5 10323
mp 10291 10327 1290
subst 1108 51 1 10326 10328
intro 10329
intro 10330
gen 10331
gen 10332
mp 10306 10307 10333
imp 2813 2482
all 10335
all 10336
= 386 3851
imp 10338 89
all 10339
imp 10340 89
+ 3856 112
= 17 10342
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 10341 10347
imp 10348 89
imp 10349 89
imp 10337 10350
imp 10351 89
imp 10352 89
imp 357 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
= 17 6081
imp 10362 89
imp 10361 10363
imp 10364 89
imp 10365 89
all 10366
= 386 2491
imp 10368 89
all 10369
imp 10370 89
+ 2496 112
= 17 10372
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 10371 10377
imp 10378 89
imp 10379 89
imp 2485 10380
imp 10381 89
imp 10382 89
imp 357 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 4061 2618
all 10392
all 10393
= 386 4044
imp 10395 89
all 10396
imp 10397 89
+ 4049 112
= 17 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10398 10404
imp 10405 89
imp 10406 89
imp 10394 10407
imp 10408 89
imp 10409 89
imp 357 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
= 5 2128
imp 10419 89
imp 10418 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10391 10425
imp 448 2618
all 10427
all 10428
imp 10429 485
imp 10430 89
imp 10431 89
imp 357 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 500 2669
all 10441
all 10442
imp 10443 536
imp 10444 89
imp 10445 89
imp 357 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
= 5 5755
imp 10455 89
imp 10454 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10440 10461
all 10462
spec 558 112 1290
spec 10463 17 10464
spec 10426 5 10465
mp 10234 10466 1290
= 17 2128
imp 10468 89
imp 10418 10469
imp 10470 89
imp 10471 89
all 10472
= 224 2491
imp 10474 89
all 10475
imp 10476 89
+ 2496 127
= 17 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10477 10483
imp 10484 89
imp 10485 89
imp 2485 10486
imp 10487 89
imp 10488 89
imp 357 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 2557 89
imp 2621 10498
imp 10499 89
imp 10500 89
imp 357 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 2919 2669
all 10510
all 10511
* 2462 5
s 10513
= 386 10514
imp 10515 89
all 10516
imp 10517 89
* 1 10514
+ 10519 112
= 17 10520
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 10518 10525
imp 10526 89
imp 10527 89
imp 10512 10528
imp 10529 89
imp 10530 89
imp 357 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 10456
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10509 10544
imp 448 2669
all 10546
all 10547
imp 10548 485
imp 10549 89
imp 10550 89
imp 357 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
* 5 2957
s 10560
+ 10561 1
= 10562 368
imp 10563 89
all 10564
imp 10565 89
+ 373 10560
= 127 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10566 10572
imp 10573 89
imp 292 10574
imp 500 10575
all 10576
all 10577
imp 10578 536
imp 10579 89
imp 10580 89
imp 357 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
= 5 8365
imp 10590 89
imp 10589 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10559 10596
all 10597
spec 558 127 1290
spec 10598 112 10599
spec 10545 5 10600
mp 10497 10601 1290
= 5428 1
mp 10468 1290 1290
intro 10604
intro 10605
mp 10470 1290 10606
intro 10607
dne 10608
subst 1559 17 2128 10609 1561
= 5428 5755
= 224 4044
imp 10612 89
all 10613
imp 10614 89
+ 4049 127
= 17 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 10615 10621
imp 10622 89
imp 10623 89
imp 10394 10624
imp 10625 89
imp 10626 89
imp 357 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
= 1341 10514
imp 10636 89
all 10637
imp 10638 89
+ 10519 225
= 17 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
imp 10647 89
imp 10512 10648
imp 10649 89
imp 10650 89
imp 357 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10539 1108
imp 10659 10660
= 169 1984
imp 10662 89
all 10663
imp 10664 89
imp 10665 10575
all 10666
all 10667
* 2558 5
s 10669
= 224 10670
imp 10671 89
all 10672
imp 10673 89
* 1 10670
+ 10675 127
= 17 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10674 10681
imp 10682 89
imp 10683 89
imp 10668 10684
imp 10685 89
imp 10686 89
imp 357 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
= 386 10670
imp 10696 89
all 10697
imp 10698 89
+ 10675 112
= 17 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10699 10705
imp 10706 89
imp 10707 89
imp 10668 10708
imp 10709 89
imp 10710 89
imp 357 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 104
imp 10695 10720
all 10721
spec 10722 5 1290
spec 10661 1 10723
= 112 1020
imp 10725 89
imp 10635 10726
mp 10635 1290 1290
intro 10728
intro 10729
mp 10727 1290 10730
intro 10731
dne 10732
mp 10635 10724 10733
mp 10418 1290 1290
intro 10735
intro 10736
mp 10470 1290 10737
intro 10738
dne 10739
mp 10418 10734 10740
refl 1020
law 10742
subst 10611 5 1 10741 10743
subst 10603 2128 17 10610 10744
mp 10725 1290 1290
intro 10746
intro 10747
mp 10727 1290 10748
intro 10749
dne 10750
subst 4709 1020 17 10745 10751
mp 1637 1290 10752
intro 10753
gen 10754
mp 10473 10602 10755
intro 10756
dne 10757
mp 37 1290 10758
intro 10759
gen 10760
mp 10367 10467 10761
intro 10762
dne 10763
intro 10764
intro 10765
gen 10766
gen 10767
intro 10768
gen 10769
mp 10264 10334 10770
gen 10771
mp 589 10210 10772
intro 10773
imp 10367 89
= 112 2128
imp 10776 89
imp 10418 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
s 8831
= 7 10783
imp 10784 89
all 10785
imp 10786 89
* 1 10783
+ 10788 5
= 112 10789
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 10787 10794
imp 10795 89
imp 10796 89
all 10797
imp 2717 89
all 10799
imp 10800 89
all 10801
spec 442 5 1290
spec 10802 1 10803
spec 440 112 10804
= 127 5755
imp 10806 89
imp 10539 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
spec 10810 1 1290
= 127 350
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 348 10818
imp 10819 89
= 362 285
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 283 10825
imp 10826 89
= 362 2474
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
imp 2473 10832
imp 10833 89
imp 10827 10834
imp 2813 10835
all 10836
all 10837
= 169 3851
imp 10839 89
all 10840
imp 10841 89
+ 3856 17
= 127 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10842 10848
imp 10849 89
imp 10850 89
imp 10838 10851
imp 10852 89
imp 10853 89
imp 10820 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
spec 10416 17 1290
= 342 2786
imp 10861 89
all 10862
imp 10863 89
+ 2791 51
= 112 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10864 10870
imp 10871 89
* 366 127
s 10873
= 504 10874
imp 10875 89
all 10876
imp 10877 89
* 1 10874
+ 10879 502
= 225 10880
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 10878 10885
imp 10886 89
imp 963 10887
imp 500 10888
all 10889
all 10890
imp 10891 10797
imp 10892 89
imp 10893 89
imp 10872 10894
imp 10895 89
spec 10857 5 1290
mp 10872 1290 1290
= 386 2462
imp 10899 89
all 10900
imp 10901 89
* 2834 225
s 10903
= 2469 10904
imp 10905 89
all 10906
imp 10907 89
* 1 10904
+ 10909 2467
= 362 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10908 10915
imp 10916 89
imp 3552 10917
imp 10902 10918
* 366 362
s 10920
= 2605 10921
imp 10922 89
all 10923
imp 10924 89
* 1 10921
+ 10926 2603
= 449 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10925 10932
imp 10933 89
imp 820 10934
imp 2562 10935
all 10936
spec 10937 5 1290
spec 10919 1 10938
= 3774 2029
imp 10940 89
all 10941
imp 10942 89
imp 3794 2099
imp 1700 10944
spec 2398 362 2399
spec 10945 444 10946
mp 500 10947 1290
spec 102 362 1290
mp 10943 10948 10949
mp 2427 10939 10950
mp 963 10951 1290
intro 10952
intro 10953
gen 10954
gen 10955
mp 10891 1290 10956
mp 10796 10957 1290
intro 10958
mp 10893 10898 10959
intro 10960
mp 10896 10897 10961
intro 10962
mp 10859 10860 10963
intro 10964
mp 10418 1290 10965
* 2434 17
s 10967
= 365 10968
imp 10969 89
all 10970
imp 10971 89
* 1 10968
+ 10973 363
= 112 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10972 10979
imp 10980 89
= 224 10968
imp 10982 89
all 10983
imp 10984 89
+ 10973 127
= 112 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10985 10991
imp 10992 89
* 2489 112
s 10994
= 1341 10995
imp 10996 89
all 10997
imp 10998 89
* 1 10995
+ 11000 225
= 127 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 10999 11006
imp 11007 89
= 7 10995
imp 11009 89
all 11010
imp 11011 89
+ 11000 5
= 127 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 4709
imp 11008 11021
* 2542 127
s 11023
= 169 11024
imp 11025 89
all 11026
imp 11027 89
* 1 11024
+ 11029 17
= 225 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11028 11035
imp 11036 89
= 7 11024
imp 11038 89
all 11039
imp 11040 89
+ 11029 5
= 225 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 11049 104
imp 11037 11050
all 11051
imp 3552 104
imp 3540 11053
all 11054
all 11055
= 449 314
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 312 11061
imp 11062 89
= 449 326
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 325 11068
imp 11069 89
imp 11070 104
imp 11063 11071
all 11072
all 11073
all 11074
spec 339 17 1290
spec 11075 5 11076
spec 11056 223 11077
spec 11052 112 11078
spec 11022 2128 11079
mp 10993 11080 1290
= 1341 226
imp 11082 89
all 11083
imp 11084 89
= 2016 444
imp 11086 89
all 11087
imp 11088 89
* 444 112
s 11090
= 7 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 5
= 127 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
= 452 10995
imp 11105 89
all 11106
imp 11107 89
+ 11000 450
= 127 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11108 11114
imp 11115 89
imp 11104 11116
imp 11089 11117
imp 2427 10888
all 11119
spec 11120 127 1290
spec 11118 1 11121
spec 92 223 1290
mp 11085 11122 11123
mp 10796 11124 1290
mp 10981 11081 11125
mp 10776 10966 11126
intro 11127
mp 10779 10813 11128
intro 11129
mp 10812 1290 11130
intro 11131
gen 11132
mp 10798 10805 11133
intro 11134
dne 11135
intro 11136
mp 484 1290 1290
intro 11138
intro 11139
mp 486 1290 11140
intro 11141
dne 11142
mp 484 11137 11143
intro 11144
mp 468 1290 1290
intro 11146
intro 11147
mp 486 1290 11148
intro 11149
dne 11150
mp 468 11145 11151
intro 11152
mp 487 1290 1290
intro 11154
intro 11155
mp 489 1290 11156
intro 11157
dne 11158
mp 487 11153 11159
intro 11160
mp 489 1290 3442
intro 11162
dne 11163
mp 357 11161 11164
intro 11165
mp 490 11166 1290
mp 10782 1290 11167
intro 11168
gen 11169
mp 492 1290 11170
intro 11171
dne 11172
mp 10775 1290 11173
intro 11174
gen 11175
mp 495 1290 11176
intro 11177
dne 11178
intro 11179
gen 11180
gen 11181
gen 11182
mp 559 10774 11183
intro 11184
imp 301 89
all 11186
+ 764 5
= 11188 17
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 325 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
* 193 5
spec 431 11199 1290
spec 11198 17 11200
imp 333 89
all 11202
imp 11203 89
spec 11202 1 1290
= 11188 225
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 325 11210
imp 11211 89
imp 11212 333
* 690 1
+ 11214 5
= 11215 362
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 2520 11220
imp 11221 89
imp 11222 2529
all 11223
= 294 449
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 283 11229
imp 11230 89
= 449 285
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 283 11236
imp 11237 89
imp 11231 11238
all 11239
all 11240
spec 436 112 1290
spec 11241 17 11242
spec 11224 5 11243
spec 11213 1 11244
mp 301 11245 1290
mp 292 11205 11246
intro 11247
mp 11204 1290 11248
intro 11249
gen 11250
mp 11187 11201 11251
intro 11252
dne 11253
gen 11254
gen 11255
gen 11256
mp 443 11185 11257
intro 11258
mp 283 1290 1290
intro 11260
intro 11261
mp 300 1290 11262
intro 11263
dne 11264
mp 283 1290 11265
mp 298 1290 1290
intro 11267
intro 11268
mp 300 1290 11269
intro 11270
dne 11271
spec 316 1 1290
+ 4986 17
= 11274 42
= 764 313
spec 66 279 1290
spec 11276 1 11277
refl 294
law 11279
subst 11275 293 284 11278 11280
= 1 11274
subst 11282 294 127 1290 11280
subst 1932 294 285 11281 11283
mp 286 11273 11284
intro 11285
mp 318 1290 11286
intro 11287
gen 11288
mp 297 11272 11289
intro 11290
dne 11291
mp 289 11266 11292
intro 11293
intro 11294
gen 11295
gen 11296
gen 11297
gen 11298
mp 437 11259 11299
intro 11300
= 264 168
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 263 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 430 11311
all 11312
= 7 168
imp 11314 89
all 11315
imp 11316 89
+ 1956 5
= 11318 0
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
ind 430
+ 58 0
= 11330 0
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 419 11335
imp 11336 89
spec 11326 0 1290
* 193 0
+ 11339 0
= 11340 0
spec 11332 0 1290
* 6 0
+ 11343 0
= 11344 1
mul0 193
law 11346
add0 11339
law 11348
subst 11345 11339 0 11347 11349
mp 11341 11342 11350
intro 11351
mp 11334 9798 11352
intro 11353
mp 11337 11338 11354
intro 11355
mp 11328 11329 11356
+ 234 5
= 11358 246
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 7235 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
mp 424 1290 1290
intro 11369
intro 11370
mp 426 1290 11371
intro 11372
dne 11373
+ 8354 5
= 11375 223
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 7326 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
= 6 246
imp 11386 89
= 2829 223
imp 11388 89
all 11389
imp 11390 89
+ 234 168
= 11392 246
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 11391 11397
imp 11398 89
spec 11383 6 1290
imp 8176 89
= 2835 5
imp 11402 89
all 11403
imp 11404 89
imp 11401 11405
imp 2099 11406
spec 210 6 1290
spec 11407 246 11408
mp 4248 11409 1290
mp 11387 11410 1290
mp 11391 1290 11411
+ 251 6
= 11413 168
spec 11394 1 1290
+ 231 168
= 11416 1
s 264
+ 231 17
s 11419
= 11420 193
refl 11418
law 11422
subst 11421 264 17 1290 11423
addS 251 5
law 11425
subst 11417 11418 168 11424 11426
mp 11414 11415 11427
intro 11428
mp 11396 11412 11429
intro 11430
mp 11399 11400 11431
intro 11432
mp 11385 1290 11433
intro 11434
+ 234 0
= 11436 246
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 1875 11441
imp 11442 89
spec 11383 0 1290
spec 419 112 1290
mp 1875 1290 11445
* 246 193
+ 11447 0
= 11448 168
spec 11438 193 1290
* 223 6
+ 11451 0
= 11452 1
+ 251 246
+ 231 223
= 11455 1
+ 64 1
+ 64 168
= 11457 11458
= 1 223
subst 9868 6 246 1290 10095
refl 246
law 11462
subst 11460 246 6 11461 11463
+ 58 6
refl 11465
law 11466
subst 11459 6 246 11464 11467
subst 11456 11413 168 11427 11468
mulS 246 1
law 11470
add0 11447
law 11472
subst 11453 11447 11454 11471 11473
subst 11453 11454 168 11469 11474
mp 11449 11450 11475
intro 11476
mp 11440 11446 11477
intro 11478
mp 11443 11444 11479
intro 11480
mp 11385 1290 11481
intro 11482
mp 11387 11435 11483
intro 11484
dne 11485
mp 11385 1290 11486
intro 11487
gen 11488
mp 423 11374 11489
intro 11490
dne 11491
intro 11492
mp 263 1290 1290
intro 11494
intro 11495
mp 426 1290 11496
intro 11497
dne 11498
mp 263 11493 11499
mp 11368 1290 11500
intro 11501
gen 11502
mp 429 1290 11503
intro 11504
dne 11505
intro 11506
gen 11507
mp 11313 11357 11508
gen 11509
mp 432 11301 11510
intro 11511
gen 1549
mp 420 11512 11513
intro 11514
= 5 51
= 17 51
= 224 2786
imp 11518 89
all 11519
imp 11520 89
+ 2791 127
= 112 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11521 11527
imp 11528 89
imp 2799 1690
imp 11529 11530
= 169 2748
imp 11532 89
all 11533
imp 11534 89
+ 2753 17
= 127 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11535 11541
imp 11542 89
= 7 2748
imp 11544 89
all 11545
imp 11546 89
+ 2753 5
= 127 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11547 11553
imp 11554 89
imp 11555 104
imp 11543 11556
all 11557
= 362 314
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 312 11563
imp 11564 89
= 362 326
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 325 11570
imp 11571 89
imp 11572 104
imp 11565 11573
all 11574
all 11575
all 11576
spec 339 5 1290
spec 11577 1 11578
spec 337 0 11579
spec 11558 17 11580
spec 11531 51 11581
mp 398 11582 1290
mp 357 11583 1290
intro 11584
mp 398 1290 1290
intro 11586
intro 11587
mp 400 1290 11588
intro 11589
dne 11590
mp 398 11585 11591
intro 11592
mp 385 1290 1290
intro 11594
intro 11595
mp 400 1290 11596
intro 11597
dne 11598
mp 385 11593 11599
intro 11600
mp 401 1290 1290
intro 11602
intro 11603
mp 403 1290 11604
intro 11605
dne 11606
mp 401 11601 11607
intro 11608
mp 403 1290 3442
intro 11610
dne 11611
mp 357 11609 11612
intro 11613
mp 404 11614 1290
mp 11517 1290 11615
intro 11616
gen 11617
mp 406 1290 11618
intro 11619
dne 11620
mp 11516 1290 11621
intro 11622
gen 11623
mp 409 1290 11624
intro 11625
dne 11626
intro 11627
gen 11628
gen 11629
mp 414 11515 11630
intro 11631
+ 764 17
= 11633 225
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 312 11638
imp 11639 89
+ 5151 112
= 11641 362
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 4967 11646
imp 11647 89
= 7 4321
imp 11649 89
all 11650
imp 11651 89
+ 5151 5
= 11653 362
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11652 11658
imp 11659 89
imp 11660 1108
imp 11648 11661
+ 5163 17
= 11663 449
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 4356 11668
imp 11669 89
= 7 4352
imp 11671 89
all 11672
imp 11673 89
+ 5163 5
= 11675 449
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 11674 11680
imp 11681 89
imp 11682 104
imp 11670 11683
all 11684
= 252 501
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 250 11690
imp 11691 89
= 264 501
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 263 11697
imp 11698 89
imp 11699 104
imp 11692 11700
all 11701
all 11702
spec 276 127 1290
spec 11703 278 11704
spec 11685 5 11705
spec 11662 1 11706
+ 4326 5
= 362 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11652 11713
imp 11714 89
imp 11715 11660
+ 5185 5
= 11717 449
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 811 11722
imp 11723 89
imp 820 11724
all 11725
= 501 285
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 283 11731
imp 11732 89
= 294 501
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 283 11738
imp 11739 89
imp 11733 11740
all 11741
all 11742
spec 305 127 1290
spec 11743 112 11744
spec 11726 17 11745
spec 11716 5 11746
mp 321 11747 1290
mp 11640 11707 11748
spec 11716 1 11746
mp 333 11750 1290
mp 11212 11749 11751
intro 11752
intro 11753
gen 11754
gen 11755
gen 11756
gen 11757
gen 11758
mp 340 11632 11759
intro 11760
mp 291 1290 11262
intro 11762
dne 11763
mp 283 1290 11764
spec 11635 1 1290
= 11274 1
subst 11767 285 127 4909 11281
mp 295 11766 11768
intro 11769
mp 11637 1290 11770
intro 11771
gen 11772
mp 288 4902 11773
intro 11774
dne 11775
mp 298 11765 11776
intro 11777
intro 11778
gen 11779
gen 11780
gen 11781
gen 11782
mp 306 11761 11783
intro 11784
imp 236 89
all 11786
= 232 11419
= 2052 4034
imp 11789 1664
spec 2058 17 2059
spec 11790 231 11791
+ 8831 127
= 11793 1
= 362 1
+ 8354 112
+ 8831 112
= 11796 11797
imp 632 1108
imp 121 11799
spec 214 5 1290
spec 11800 1 11801
= 386 226
imp 11803 89
all 11804
imp 11805 89
= 224 444
imp 11807 89
all 11808
imp 11809 89
+ 521 112
= 11811 362
+ 8354 127
= 11813 362
imp 11814 204
imp 11812 11815
imp 11810 11816
= 1341 2029
imp 11818 89
all 11819
imp 11820 89
+ 3850 127
= 11822 449
* 444 1
+ 11824 225
= 11825 449
imp 11826 204
imp 11823 11827
imp 11821 11828
all 11829
= 2016 2462
imp 11831 89
all 11832
imp 11833 89
+ 4043 225
= 11835 501
* 2029 1
+ 11837 17
= 11838 501
imp 11839 204
imp 11836 11840
imp 11834 11841
all 11842
all 11843
= 224 2558
imp 11845 89
all 11846
imp 11847 89
+ 10513 112
= 11849 939
* 2462 1
+ 11851 17
= 11852 939
imp 11853 204
imp 11850 11854
imp 11848 11855
all 11856
all 11857
all 11858
all 1983
spec 244 225 1290
spec 11860 127 11861
spec 11859 17 11862
spec 11844 112 11863
spec 11830 1 11864
spec 11817 5 11865
mp 11806 11866 1290
mp 236 11867 1290
mp 233 11868 1290
mp 108 11802 11869
= 1341 444
imp 11871 89
all 11872
imp 11873 89
= 11793 362
= 11796 362
imp 11876 632
imp 11875 11877
imp 11874 11878
= 2016 2029
imp 11880 89
all 11881
imp 11882 89
+ 3850 225
= 11884 449
+ 11824 127
= 11886 449
imp 11887 204
imp 11885 11888
imp 11883 11889
all 11890
= 2030 2462
imp 11892 89
all 11893
imp 11894 89
+ 4043 362
= 11896 501
imp 11897 11840
imp 11895 11898
all 11899
all 11900
spec 11859 112 11862
spec 11901 17 11902
spec 11891 5 11903
spec 11879 1 11904
mp 230 11905 1290
mp 233 11906 1290
mp 236 11907 1290
mp 204 11870 11908
subst 3156 5 1 11909 3158
subst 1828 1 5 11910 1837
refl 11419
law 11912
subst 11798 5 1 11911 11913
= 1 11811
refl 235
law 11916
subst 11915 235 225 1290 11917
subst 11795 235 11419 11914 11918
subst 11794 225 11419 11919 1290
mp 11788 11792 11920
mp 1637 1290 11921
intro 11922
gen 11923
mp 11787 1290 11924
intro 11925
dne 11926
mp 37 1290 11927
intro 11928
gen 11929
mp 255 1290 11930
intro 11931
dne 11932
intro 11933
mp 268 1290 1290
intro 11935
intro 11936
mp 270 1290 11937
intro 11938
dne 11939
mp 268 11934 11940
intro 11941
mp 270 1290 11496
intro 11943
dne 11944
mp 263 11942 11945
intro 11946
mp 271 11947 1290
intro 11948
mp 256 1290 1290
intro 11950
intro 11951
mp 258 1290 11952
intro 11953
dne 11954
mp 256 11949 11955
intro 11956
mp 250 1290 1290
intro 11958
intro 11959
mp 258 1290 11960
intro 11961
dne 11962
mp 250 11957 11963
intro 11964
mp 259 11965 1290
intro 11966
intro 11967
gen 11968
gen 11969
gen 11970
gen 11971
mp 277 11785 11972
intro 11973
s 11793
+ 11975 1
= 11976 11793
imp 11977 89
all 11978
imp 11979 89
spec 181 232 1290
+ 11811 1
= 11982 11793
imp 11983 89
all 11984
imp 11985 89
= 11976 11811
imp 11987 89
all 11988
imp 11989 89
+ 11090 225
s 11991
+ 11992 1
* 444 17
+ 11994 127
= 11993 11995
imp 11996 89
all 11997
imp 11998 89
+ 11995 1
= 12000 5
imp 12001 89
all 12002
imp 12003 89
= 11993 5
imp 12005 89
all 12006
imp 12007 89
imp 12004 12008
imp 11999 12009
* 2029 127
+ 12011 362
s 12012
+ 12013 1
= 12014 17
imp 12015 89
all 12016
imp 12017 89
= 12014 5
imp 12019 89
all 12020
imp 12021 89
imp 108 12022
imp 12018 12023
all 12024
s 232
spec 125 12026 1290
spec 12025 235 12027
spec 12010 232 12028
+ 8831 226
+ 12030 1
= 12031 11811
imp 12032 89
all 12033
imp 12034 89
= 11976 12030
imp 12036 89
all 12037
imp 12038 89
+ 11090 444
= 11993 12040
imp 12041 89
all 12042
imp 12043 89
+ 12040 1
= 12045 5
imp 12046 89
all 12047
imp 12048 89
imp 12049 12008
imp 12044 12050
spec 12025 11455 12027
spec 12051 235 12052
+ 8831 223
+ 12054 1
= 12055 12030
imp 12056 89
all 12057
imp 12058 89
= 11976 12054
imp 12060 89
all 12061
imp 12062 89
+ 11090 226
= 11993 12064
imp 12065 89
all 12066
imp 12067 89
+ 12064 1
= 12069 5
imp 12070 89
all 12071
imp 12072 89
imp 12073 12008
imp 12068 12074
+ 231 246
spec 12025 12076 12027
spec 12075 11455 12077
= 12026 12076
= 11975 1
imp 12080 12008
spec 110 12026 1290
spec 12081 12076 12082
= 1 12054
addS 231 112
law 12085
refl 12076
law 12087
subst 12084 12076 12026 12086 12088
mp 12079 12083 12089
mp 12063 12078 12090
+ 8831 1
= 12092 8831
imp 12093 89
all 12094
imp 12095 89
+ 11090 1
= 12097 11090
imp 12098 89
all 12099
imp 12100 89
+ 11090 5
= 12069 12102
imp 12103 89
all 12104
imp 12105 89
imp 2127 12106
imp 12101 12107
+ 12011 1
= 12109 12011
imp 12110 89
all 12111
imp 12112 89
+ 12011 17
+ 12114 1
+ 12011 5
= 12115 12116
imp 12117 89
all 12118
imp 12119 89
imp 108 12120
imp 12113 12121
all 12122
+ 3303 1
= 12124 112
imp 12125 89
all 12126
imp 12127 89
+ 3303 17
+ 12129 1
= 12130 135
imp 12131 89
all 12132
imp 12133 89
imp 108 12134
imp 12128 12135
all 12136
all 12137
spec 144 231 1290
spec 12138 231 12139
spec 12123 246 12140
spec 12108 223 12141
spec 92 231 1290
mp 12096 12142 12143
mp 230 12144 1290
mp 12059 12091 12145
mp 12039 12053 12146
+ 521 1
= 12148 11811
imp 12149 89
all 12150
imp 12151 89
= 12031 521
imp 12153 89
all 12154
imp 12155 89
= 12045 11994
imp 12157 89
all 12158
imp 12159 89
+ 11994 1
= 12161 5
imp 12162 89
all 12163
imp 12164 89
imp 12165 12049
imp 12160 12166
+ 12011 2029
+ 12168 1
= 12169 17
imp 12170 89
all 12171
imp 12172 89
= 12169 5
imp 12174 89
all 12175
imp 12176 89
imp 108 12177
imp 12173 12178
all 12179
spec 125 11455 1290
spec 12180 234 12181
spec 12167 235 12182
* 226 168
+ 12184 1
= 12185 521
imp 12186 89
all 12187
imp 12188 89
= 12031 12184
imp 12190 89
all 12191
imp 12192 89
* 444 246
= 12045 12194
imp 12195 89
all 12196
imp 12197 89
+ 12194 1
= 12199 5
imp 12200 89
all 12201
imp 12202 89
imp 12203 12049
imp 12198 12204
spec 12180 11451 12181
spec 12205 234 12206
= 11455 11451
= 12030 1
imp 12209 12049
spec 110 11455 1290
spec 12210 11451 12211
= 1 12184
mulS 223 5
law 12214
refl 11451
law 12216
subst 12213 11451 11455 12215 12217
mp 12208 12212 12218
mp 12193 12207 12219
= 12199 3850
imp 12221 89
all 12222
imp 12223 89
imp 2099 12224
imp 11089 12225
= 2030 2029
imp 12227 89
all 12228
imp 12229 89
* 2029 17
+ 12231 1
= 12232 4043
imp 12233 89
all 12234
imp 12235 89
imp 108 12236
imp 12230 12237
all 12238
= 3203 112
imp 12240 89
all 12241
imp 12242 89
* 2462 17
+ 12244 1
= 12245 148
imp 12246 89
all 12247
imp 12248 89
imp 108 12249
imp 12243 12250
all 12251
all 12252
spec 157 223 1290
spec 12253 223 12254
spec 12239 6 12255
spec 12226 1 12256
mp 11085 12257 11123
mp 186 12258 1290
mp 12189 12220 12259
mp 12156 12183 12260
= 235 235
spec 12150 17 1290
mp 12262 12263 11917
intro 12264
mp 12152 12261 12265
mp 12035 12147 12266
mp 11990 12029 12267
= 235 232
= 11811 1
imp 12270 12004
spec 110 235 1290
spec 12271 232 12272
= 1 11793
refl 232
law 12275
subst 12274 232 225 1290 12276
subst 12270 225 232 12277 1290
mp 12269 12273 12278
mp 11986 12268 12279
mp 11980 11981 12280
intro 12281
imp 204 89
spec 221 1 1290
spec 220 5 12284
mp 12283 12285 1290
mp 186 12282 12286
intro 12287
dne 12288
intro 12289
intro 12290
intro 12291
gen 12292
gen 12293
gen 12294
gen 12295
gen 12296
gen 12297
mp 245 11974 12298
intro 12299
imp 1828 89
spec 209 5 7444
imp 640 632
spec 206 5 1290
spec 12303 1 12304
mp 200 12305 1290
mp 204 12302 12306
spec 9998 1 9999
subst 1828 1 5 1290 1837
mp 104 12308 12309
mp 108 1290 12310
intro 12311
mp 12301 12307 12312
intro 12313
gen 12314
gen 12315
mp 222 12300 12316
intro 12317
spec 2398 1 2399
spec 7212 5 12319
spec 3121 1 3122
mp 108 12321 1290
mp 187 12322 1290
mp 186 12320 12323
mp 204 12324 1290
mp 2380 2381 12325
intro 12326
dne 12327
intro 12328
intro 12329
gen 12330
gen 12331
mp 215 12318 12332
intro 12333
mp 192 9740 1290
= 224 112
imp 12336 89
all 12337
imp 12338 89
spec 12337 1 1290
+ 223 5
= 12341 1
= 1 133
refl 135
law 12344
subst 12343 135 17 1290 12345
subst 1559 17 135 12346 1561
= 12341 128
+ 51 4034
+ 112 193
+ 127 6
= 1 12351
= 12351 1
+ 112 415
+ 127 5745
= 12355 1
+ 51 113
+ 51 3837
= 12358 415
spec 5983 1 5984
refl 12357
law 12361
subst 12359 113 4034 12360 12362
+ 127 415
+ 51 128
= 12364 12365
spec 5995 51 5996
spec 12366 1 12367
subst 12356 12357 12349 12363 12368
= 12351 128
refl 12350
law 12371
subst 12370 193 415 8226 12372
subst 12353 12354 12349 12369 12373
subst 12352 12350 12349 12374 12372
+ 6378 1
+ 5726 5
= 12377 1
+ 5726 1
= 12379 12365
spec 7614 112 7615
spec 12380 1 12381
subst 12378 12357 12349 12363 12382
= 12341 13
refl 386
law 12385
subst 12384 246 6378 6603 12386
subst 12342 12376 12349 12383 12387
subst 12342 12349 12350 12375 12388
subst 12348 193 5 8979 12389
subst 12342 135 17 12347 12390
mp 7207 12340 12391
intro 12392
mp 12339 1290 12393
intro 12394
gen 12395
mp 196 12335 12396
intro 12397
dne 12398
mp 7210 1290 12399
intro 12400
= 112 113
= 1 6589
refl 8184
law 12404
subst 12403 8184 17 8597 12405
subst 12402 0 1 9743 12406
subst 1690 25 5 1290 12407
mp 37 1290 12408
intro 12409
dne 12410
mp 7210 1290 12411
intro 12412
mp 192 12401 12413
intro 12414
dne 12415
mp 7210 1290 12416
intro 12417
gen 12418
mp 107 1290 12419
intro 12420
dne 12421
intro 12422
intro 12423
gen 12424
gen 12425
mp 211 12334 12426
intro 12427
imp 186 89
= 8 168
imp 12430 89
all 12431
imp 12432 89
imp 12429 12433
all 12434
imp 206 12435
all 12436
imp 97 89
imp 12438 9771
all 12439
ind 206
mp 97 1290 1548
intro 12442
dne 12443
intro 12444
gen 12445
mp 12440 12441 12446
= 25 246
imp 12448 89
all 12449
imp 12450 89
spec 175 1 1290
spec 174 17 12452
imp 9829 677
spec 12454 1 1290
imp 853 1902
spec 175 17 1290
spec 12456 1 12457
mp 121 12458 1290
subst 1879 193 5 8979 12459
mp 7210 1290 12460
intro 12461
mp 640 12455 12462
mp 632 12453 12463
subst 9825 193 5 8979 12464
mp 12451 1290 12465
intro 12466
gen 12467
mp 196 12335 12468
intro 12469
dne 12470
mp 12433 1290 12471
intro 12472
spec 97 6 1290
subst 9754 0 1 9743 12474
mp 12433 1290 12475
intro 12476
mp 192 12473 12477
intro 12478
dne 12479
intro 12480
gen 12481
intro 12482
gen 12483
mp 12437 12447 12484
mp 207 12428 12485
intro 12486
= 193 0
imp 12488 89
= 6 193
imp 12490 89
all 12491
imp 12492 89
imp 12489 12493
imp 198 12494
all 12495
= 0 0
imp 12497 89
= 0 193
imp 12499 89
all 12500
imp 12501 89
imp 12498 12502
ind 198
mp 12497 1290 1600
intro 12505
dne 12506
intro 12507
mp 12503 12504 12508
= 193 193
spec 12491 1 1290
refl 193
law 12512
mp 12510 12511 12513
intro 12514
intro 12515
intro 12516
gen 12517
mp 12496 12509 12518
mp 199 12487 12519
intro 12520
mp 186 12320 1290
spec 110 1 1290
spec 109 5 12523
subst 3156 5 1 1290 3158
mp 1828 12524 12525
mp 204 12522 12526
mp 2380 2381 12527
intro 12528
intro 12529
gen 12530
gen 12531
mp 190 12521 12532
intro 12533
nz 1
law 12535
+ 5 193
= 12537 8182
+ 1 6
= 12539 2339
= 6 0
imp 12540 12541
+ 1 168
= 12543 13
= 168 5
imp 12544 12545
all 12546
spec 46 193 1290
spec 12547 0 12548
spec 12542 5 12549
+ 17 6
= 12551 1
= 1 8184
refl 8182
law 12554
subst 12553 8182 5 8188 12555
subst 8160 5 8182 12556 1290
+ 17 5745
= 12558 1
+ 17 415
= 12560 8170
spec 5836 51 5837
spec 12561 1 12562
subst 12559 7067 8157 8168 12563
= 12551 25
refl 12537
law 12566
subst 12565 193 415 8226 12567
subst 12552 7066 8157 12564 12568
subst 12552 8157 7 8203 12569
subst 12552 7 8182 12557 12570
mp 12538 12550 12571
mp 12488 12536 12572
mp 89 1290 12573
intro 12574
gen 12575
mp 179 1290 12576
intro 12577
dne 12578
intro 12579
gen 12580
mp 182 12534 12581
intro 12582
spec 1938 1 1290
+ 246 5
= 12585 193
= 1 135
refl 25
law 12588
subst 12587 25 5 1290 12589
subst 3156 5 25 12590 3158
= 12585 1
+ 51 42
s 25
s 135
= 1 12595
= 12595 1
+ 42 51
+ 5 112
+ 12599 51
= 12600 1
+ 1 8161
spec 7068 17 7070
+ 1 8179
+ 5 6585
= 12605 8
refl 12604
law 12607
subst 12606 8179 8161 8592 12608
+ 12599 1
= 12610 5834
spec 22 17 5526
spec 12611 51 12612
subst 12601 12604 12602 12609 12613
subst 12601 12602 12593 12603 12614
s 42
= 1 12600
+ 42 0
s 12618
+ 12599 0
s 12620
= 12621 193
add0 42
law 12623
refl 12619
law 12625
subst 12622 12618 42 12624 12626
addS 42 0
law 12628
subst 12601 12619 12616 12627 12629
refl 12598
law 12631
subst 12617 12598 12616 12630 12632
= 12595 193
spec 4035 1 4036
refl 12594
law 12636
subst 12634 25 42 12635 12637
subst 12597 12616 12598 12633 12638
subst 12597 12598 12593 12615 12639
subst 12596 12594 12593 12640 12637
+ 6378 5
= 12642 1
+ 51 135
= 12644 415
refl 8170
law 12646
subst 12645 25 42 12635 12647
= 12376 12357
spec 7614 17 7615
spec 12649 1 12650
subst 12643 8170 12593 12648 12651
= 12585 13
refl 169
law 12654
subst 12653 168 8161 8607 12655
subst 12592 8169 12593 12652 12656
subst 12592 12593 12594 12641 12657
subst 12586 25 5 12591 12658
mp 170 12584 12659
intro 12660
mp 1940 1290 12661
intro 12662
gen 12663
mp 107 1290 12664
intro 12665
dne 12666
intro 12667
gen 12668
gen 12669
mp 176 12583 12670
intro 12671
spec 130 1 1290
+ 113 5
= 12674 18
= 6302 113
= 3837 112
imp 12676 12677
= 3708 8
= 3707 5
imp 12679 12680
all 12681
spec 40 113 1290
spec 12682 17 12683
spec 12678 5 12684
+ 3837 17
= 12686 1
+ 1 12599
+ 133 5
= 1 12689
= 12689 1
+ 17 127
+ 12692 5
= 12693 1
+ 5 4034
spec 32 112 5852
+ 17 3837
= 12697 25
refl 5834
law 12699
subst 12698 113 4034 12360 12700
+ 12692 1
+ 17 128
= 12702 12703
spec 5483 112 5484
spec 12704 1 12705
subst 12694 5834 12695 12701 12706
subst 12694 12695 12688 12696 12707
= 12689 13
spec 5983 5 5984
refl 159
law 12711
subst 12709 135 12599 12710 12712
subst 12691 12610 12688 12708 12713
subst 12690 159 12688 12714 12712
+ 4034 5
+ 5 127
+ 12717 17
= 12718 1
+ 1 135
+ 5 133
= 12721 8
refl 12720
law 12723
subst 12722 135 12599 12710 12724
+ 12717 1
= 12726 6004
spec 22 112 5526
spec 12727 5 12728
subst 12719 12720 12688 12725 12729
= 12686 42
refl 12674
law 12732
subst 12731 113 4034 12360 12733
subst 12687 12716 12688 12730 12734
subst 12687 12688 159 12715 12735
subst 12687 159 18 1290 12736
mp 12675 12685 12737
mp 114 12673 12738
intro 12739
mp 132 1290 12740
intro 12741
gen 12742
mp 162 1290 12743
intro 12744
dne 12745
intro 12746
gen 12747
gen 12748
gen 12749
mp 167 12672 12750
intro 12751
= 1659 146
imp 12753 89
all 12754
imp 12755 89
* 362 127
+ 12757 1
= 12758 1658
imp 12759 89
all 12760
imp 12761 89
+ 2277 6089
+ 1658 12763
= 12764 146
spec 12760 12763 1290
+ 2576 64
+ 12757 12767
= 12768 548
= 1 5369
refl 769
law 12771
subst 12770 769 127 1290 12772
subst 2065 127 769 12773 2067
* 5369 5
+ 2576 12775
+ 12757 12776
* 5369 1
= 12777 12778
= 1 3837
refl 113
law 12781
subst 12780 113 17 1290 12782
subst 1559 17 113 12783 1561
= 12777 1
+ 2277 989
+ 2128 12786
+ 64 12787
* 769 113
* 5369 3837
= 1 12790
= 12790 1
+ 5 225
* 12793 4034
+ 17 362
* 12795 12717
= 12796 1
+ 64 2277
+ 2128 989
+ 12798 12799
+ 1359 2576
+ 363 2431
+ 12801 12802
= 12803 1
+ 2277 12799
+ 64 12805
+ 2576 12802
+ 1359 12807
= 12808 1360
+ 2576 5453
+ 363 7599
= 12810 12811
spec 8651 2128 8652
spec 12812 989 12813
refl 12806
law 12815
subst 12809 12805 12787 12814 12816
+ 12801 1
+ 1359 7599
= 12818 12819
spec 6369 2277 6370
spec 12820 12799 12821
subst 12804 12806 12788 12817 12822
* 5 4034
* 225 4034
+ 12824 12825
* 17 12717
* 362 12717
+ 12827 12828
= 12829 1
+ 12798 12825
+ 12801 12828
= 12832 12818
= 12828 1
+ 5742 1658
+ 1683 12757
= 12836 1
+ 2128 1658
+ 363 12757
= 12839 5453
spec 6069 112 6070
refl 12838
law 12842
subst 12840 1658 989 12841 12843
+ 1 12757
= 12836 12845
refl 12835
law 12847
subst 12846 5742 2128 6071 12848
subst 12837 12838 12799 12844 12849
* 362 8
+ 1683 6068
= 12851 12852
* 449 8
+ 1711 8795
= 12854 12855
all 12856
spec 74 225 1290
spec 12857 1 12858
spec 12853 112 12859
subst 12834 12835 12799 12850 12860
refl 12831
law 12862
subst 12833 12825 12799 12861 12863
+ 1 12828
= 12829 12865
= 12827 1
+ 59 2277
+ 69 2576
= 12869 8471
refl 12868
law 12871
subst 12870 59 64 7659 12872
spec 5594 1 5595
spec 72 112 12874
subst 12867 12868 12798 12873 12875
refl 12826
law 12877
subst 12866 12824 12798 12876 12878
subst 12830 12831 12800 12864 12879
* 12795 1
+ 70 6068
= 12881 12882
* 135 1
+ 606 59
= 12884 12885
all 12886
spec 80 5 1290
spec 12887 225 12888
spec 12883 4034 12889
subst 12797 12826 12800 12880 12890
subst 12797 12800 12788 12823 12891
* 12793 113
* 12795 3837
= 12894 12881
refl 12893
law 12896
subst 12895 113 4034 12360 12897
* 1 3837
= 12790 12899
spec 5688 5 5689
refl 12789
law 12902
subst 12900 769 12793 12901 12903
subst 12792 12893 12794 12898 12904
subst 12792 12794 12788 12892 12905
subst 12791 12789 12788 12906 12903
+ 2128 2277
+ 64 12908
+ 989 12909
+ 363 2576
+ 1359 12911
+ 2431 12912
= 12913 1
+ 989 12908
+ 64 12915
+ 2431 12911
+ 1359 12917
= 12918 1360
= 12917 1
+ 989 2277
+ 2128 12921
+ 2431 2576
+ 363 12923
= 12924 5453
+ 2431 1
+ 1 2431
= 12926 12927
spec 15 989 1290
spec 12928 2277 12929
refl 12922
law 12931
subst 12925 12921 12786 12930 12932
+ 2431 5453
+ 363 12926
= 12934 12935
+ 2486 8
+ 2486 1
+ 5 12938
= 12937 12939
all 12940
spec 34 989 1290
spec 12941 2128 12942
spec 12936 2277 12943
subst 12920 12922 12787 12933 12944
refl 12916
law 12946
subst 12919 12915 12787 12945 12947
+ 2431 1360
+ 1359 12926
= 12949 12950
spec 12941 64 12942
spec 12951 12908 12952
subst 12914 12916 12788 12948 12953
* 769 1
+ 2277 12955
+ 989 12956
+ 2431 12776
= 12958 12926
= 12776 1
+ 64 2128
+ 2277 12961
+ 1359 363
+ 2576 12963
= 12964 1
+ 2277 2128
+ 64 12966
+ 2576 363
+ 1359 12968
= 12969 1360
spec 8472 2128 8473
refl 12967
law 12972
subst 12970 12966 12908 12971 12973
+ 2576 1360
= 12975 12819
spec 8651 64 8652
spec 12976 2128 12977
subst 12965 12967 12909 12974 12978
= 12776 7599
= 12775 1
* 12793 1
* 12795 5
= 12983 1
+ 59 5742
+ 69 1683
= 12986 1
+ 64 5742
+ 1359 1683
= 12989 1360
refl 12988
law 12991
subst 12990 5742 2128 6071 12992
= 12986 6075
refl 12985
law 12995
subst 12994 59 64 7659 12996
subst 12987 12988 12961 12993 12997
spec 12883 1 12889
subst 12984 12985 12961 12998 12999
= 12775 64
refl 12955
law 13002
subst 13001 769 12793 12901 13003
subst 12981 12982 12961 13000 13004
refl 12956
law 13006
subst 12980 12955 12961 13005 13007
subst 12960 12962 12909 12979 13008
refl 12957
law 13010
subst 12959 12956 12909 13009 13011
+ 1 12776
= 12777 13013
+ 1658 12956
refl 13015
law 13016
subst 13014 1658 989 12841 13017
subst 12785 12957 12910 13012 13018
subst 12785 12910 12788 12954 13019
subst 12785 12788 12789 12907 13020
subst 12779 113 17 12784 13021
subst 12769 769 127 12774 13022
mp 12765 12766 13023
intro 13024
mp 12762 1290 13025
intro 13026
gen 13027
mp 116 1290 13028
intro 13029
dne 13030
mp 12756 1290 13031
intro 13032
gen 13033
mp 131 1290 13034
intro 13035
dne 13036
intro 13037
intro 13038
gen 13039
gen 13040
gen 13041
gen 13042
mp 158 12752 13043
intro 13044
+ 225 112
+ 13046 1
= 13047 133
imp 13048 89
all 13049
imp 13050 89
+ 362 127
+ 13052 1
= 13053 13046
imp 13054 89
all 13055
imp 13056 89
+ 13046 8
= 13058 133
spec 13055 8 1290
+ 13052 18
= 13061 4034
+ 5369 1
= 13061 13063
= 13061 1
+ 112 225
+ 5 13066
+ 1 13067
+ 769 113
+ 5369 3837
= 1 13070
= 13070 1
+ 12793 4034
+ 12795 12717
= 13074 1
+ 1 13066
+ 5 13076
spec 32 13066 5852
+ 225 4034
+ 5 13079
+ 362 12717
+ 17 13081
= 13082 25
= 13081 1
+ 1 13046
+ 5 13052
= 13086 8
spec 5688 112 5689
refl 13085
law 13089
subst 13087 13046 13066 13088 13090
+ 362 8
+ 5 1923
= 13092 13093
+ 449 8
+ 5 3774
= 13095 13096
all 13097
spec 34 225 1290
spec 13098 1 13099
spec 13094 112 13100
subst 13084 13085 13076 13091 13101
refl 13080
law 13103
subst 13083 13079 13076 13102 13104
+ 12795 1
+ 17 1923
= 13106 13107
spec 5483 225 5484
spec 13108 4034 13109
subst 13075 13080 13077 13105 13110
subst 13075 13077 13068 13078 13111
+ 12793 113
+ 12795 3837
= 13114 13106
refl 13113
law 13116
subst 13115 113 4034 12360 13117
+ 1 3837
= 13070 13119
refl 13069
law 13121
subst 13120 769 12793 12901 13122
subst 13072 13113 13073 13118 13123
subst 13072 13073 13068 13112 13124
subst 13071 13069 13068 13125 13122
+ 13066 13
+ 127 362
+ 13128 5535
= 13129 1
+ 1 12793
+ 112 13131
+ 5 12795
+ 127 13133
= 13134 1
+ 112 12793
+ 1 13136
+ 127 12795
+ 5 13138
= 13139 8
+ 127 25
= 13141 12703
spec 5995 5 5996
spec 13142 225 13143
refl 13137
law 13145
subst 13140 13136 13067 13144 13146
spec 6005 12793 6006
subst 13135 13137 13068 13147 13148
+ 225 13
+ 112 13150
+ 362 5535
+ 127 13152
= 13153 128
= 13152 1
+ 1 769
+ 5 5369
= 13157 8
refl 13156
law 13159
subst 13158 769 12793 12901 13160
spec 13094 5 13100
subst 13155 13156 13131 13161 13162
refl 13151
law 13164
subst 13154 13150 13131 13163 13165
+ 13128 1
+ 127 1923
= 13167 13168
+ 769 1
= 13170 5992
all 13171
spec 23 112 1290
spec 13172 225 13173
spec 13169 13 13174
subst 13130 13151 13132 13166 13175
subst 13130 13132 13068 13149 13176
+ 13066 8
+ 13128 18
= 13179 13167
refl 13178
law 13181
subst 13180 8 13 5794 13182
+ 1 18
= 13061 13184
refl 13058
law 13186
subst 13185 13046 13066 13088 13187
subst 13065 13178 13127 13183 13188
subst 13065 13127 13068 13177 13189
subst 13065 13068 13069 13126 13190
subst 13064 113 17 12784 13191
subst 13062 769 127 12774 13192
mp 13059 13060 13193
intro 13194
mp 13057 1290 13195
intro 13196
gen 13197
mp 116 1290 13198
intro 13199
dne 13200
mp 13051 1290 13201
intro 13202
gen 13203
mp 131 1290 13204
intro 13205
dne 13206
intro 13207
intro 13208
gen 13209
gen 13210
gen 13211
gen 13212
mp 145 13045 13213
intro 13214
= 6003 17
spec 1920 8 1290
+ 225 18
= 13218 1
= 13218 13
= 1 3707
subst 13221 3837 112 1290 3844
refl 112
law 13223
subst 7404 112 3837 13222 13224
+ 1 12717
+ 3707 5
= 1 13227
= 13227 1
+ 4031 5
= 13230 1
+ 5 2052
spec 32 127 5852
+ 17 769
= 13234 25
spec 5759 1 5760
refl 6004
law 13237
subst 13235 128 2052 13236 13238
+ 4031 1
+ 17 1336
= 13240 13241
spec 5483 127 5484
spec 13242 1 13243
subst 13231 6004 13232 13239 13244
subst 13231 13232 13226 13233 13245
= 13227 13
spec 5759 5 5760
refl 6302
law 13249
subst 13247 3837 12717 13248 13250
subst 13229 12726 13226 13246 13251
subst 13228 6302 13226 13252 13250
+ 127 13
+ 225 5535
= 13255 1
+ 5 3707
= 13257 8
refl 13119
law 13259
subst 13258 3837 12717 13248 13260
all 13094
spec 34 127 1290
spec 13262 1 13263
spec 5994 5 13264
subst 13256 13119 13226 13261 13265
= 13218 1336
refl 6003
law 13268
subst 13267 8 13 5794 13269
subst 13219 13254 13226 13266 13270
subst 13219 13226 6302 13253 13271
subst 13220 3837 112 13225 13272
subst 13219 113 17 12784 13273
mp 13216 13217 13274
intro 13275
mp 1922 1290 13276
intro 13277
gen 13278
mp 116 1290 13279
intro 13280
dne 13281
mp 5045 1290 13282
intro 13283
gen 13284
mp 116 1290 13285
intro 13286
dne 13287
intro 13288
intro 13289
gen 13290
gen 13291
gen 13292
mp 126 13215 13293
intro 13294
= 8182 1
spec 106 0 1290
= 8184 1
subst 13298 5 1 1290 8188
mp 13296 13297 13299
intro 13300
intro 13301
gen 13302
gen 13303
mp 111 13295 13304
intro 13305
= 2357 193
spec 100 51 1290
= 1 6
subst 13309 193 415 8226 12513
subst 8212 415 193 13310 8210
mp 13307 13308 13311
intro 13312
gen 13313
mp 103 13306 13314
intro 13315
spec 95 1 1290
spec 3 1 1290
mp 3 13317 13318
intro 13319
gen 13320
mp 98 13316 13321
intro 13322
= 2339 1
spec 90 0 1290
mp 13324 13325 8216
intro 13326
gen 13327
mp 93 13323 13328
intro 13329
* 69 193
* 5 193
* 17 13332
= 13331 13333
imp 84 13334
all 13335
* 59 0
* 1 0
* 5 13338
= 13337 13339
ind 84
* 69 0
= 13342 1
* 5 0
* 17 0
= 13345 70
= 1 13344
mul0 1
law 13348
refl 13338
law 13350
subst 13347 13338 0 13349 13351
refl 13344
law 13353
subst 13346 0 13338 13352 13354
= 1 13345
mul0 5
law 13357
subst 13356 13344 0 13358 13354
subst 1528 13344 13339 13355 13359
mul0 59
law 13361
subst 13343 0 13339 13360 13362
mp 13340 13341 13363
* 662 6
= 13365 1
+ 82 69
* 662 5
+ 13368 662
= 13369 1
+ 83 69
+ 8902 662
= 13372 1
+ 59 5
* 17 13374
+ 69 17
* 112 13376
= 13377 606
* 17 6
= 1 13379
mulS 5 1
law 13381
refl 13332
law 13383
subst 13380 13332 13374 13382 13384
refl 13375
law 13386
subst 13378 13374 13332 13385 13387
= 1 13377
* 112 1158
+ 8902 606
= 13390 13391
spec 6436 59 6437
spec 13392 5 13393
subst 13389 13375 13371 13394 13387
subst 13373 13375 13333 13388 13395
= 13369 7962
refl 13367
law 13398
subst 13397 82 83 1290 13399
subst 13370 13371 13333 13396 13400
mulS 69 1
law 13402
subst 13366 13367 13333 13401 13403
intro 13404
gen 13405
mp 13336 13364 13406
gen 13407
gen 13408
mp 87 13330 13409
intro 13410
+ 112 17
* 13412 5
= 13413 1
* 1 18
* 5 13412
= 13416 1
+ 7567 64
+ 2277 1359
= 13419 1
+ 70 64
+ 148 1359
= 13422 1140
spec 66 1 1290
spec 65 5 13424
refl 13421
law 13426
subst 13423 64 59 13425 13427
+ 1 1359
= 13419 13429
spec 65 17 13424
refl 13418
law 13432
subst 13430 7567 70 13431 13433
subst 13420 13421 77 13428 13434
* 5 113
+ 2277 59
= 13436 13437
spec 73 17 5631
spec 13438 5 13439
subst 13417 13418 77 13435 13440
* 13412 1
* 1 13412
= 13442 13443
spec 66 18 1290
spec 13444 1 13445
subst 13414 13415 77 13441 13446
gen 13447
gen 13448
gen 13449
mp 81 13411 13450
intro 13451
* 17 12537
* 17 193
+ 69 13454
= 13453 13455
imp 72 13456
all 13457
* 5 2339
+ 59 13344
= 13459 13460
ind 72
* 17 8182
= 13463 1
= 69 1
+ 59 0
+ 69 0
= 13467 1158
refl 13466
law 13469
subst 13468 0 13344 13359 13470
= 1 13467
add0 59
law 13473
subst 13472 13466 59 13474 13470
subst 13465 13466 13460 13471 13475
= 13463 70
refl 13459
law 13478
subst 13477 2339 1 8216 13479
subst 13464 59 13460 13476 13480
mp 13461 13462 13481
* 112 12551
= 13483 1
* 17 9
s 18
* 112 13486
= 13487 1
+ 68 17
* 112 18
+ 13490 112
= 13491 1
+ 71 17
+ 662 148
+ 13494 112
= 13495 1
+ 70 17
+ 69 13497
+ 148 112
+ 662 13499
= 13500 1127
* 112 6
= 1 13502
mulS 17 1
law 13504
refl 13454
law 13506
subst 13503 13454 13497 13505 13507
refl 13498
law 13509
subst 13501 13497 13454 13508 13510
+ 13494 1
+ 662 1140
= 13512 13513
+ 1639 1
+ 1091 8
= 13515 13516
all 13517
spec 23 69 1290
spec 13518 70 13519
spec 13514 17 13520
subst 13496 13498 13455 13511 13521
= 13491 4034
refl 13489
law 13524
subst 13523 68 71 1290 13525
subst 13492 13493 13455 13522 13526
mulS 17 8
law 13528
subst 13488 13489 13455 13527 13529
= 13483 606
addS 5 1
law 13532
refl 13453
law 13534
subst 13531 12537 9 13533 13535
subst 13484 13485 13455 13530 13536
intro 13537
gen 13538
mp 13458 13482 13539
gen 13540
gen 13541
mp 75 13452 13542
intro 13543
= 13332 11199
imp 65 13545
all 13546
= 13338 48
ind 65
= 13344 1
* 0 5
= 1 13551
spec 49 1 1290
refl 48
law 13554
subst 13552 48 0 13553 13555
subst 13550 0 48 13556 13349
mp 13548 13549 13557
= 13379 1
= 13376 1
+ 64 5
* 6 17
= 1 13562
spec 62 1 1290
spec 61 5 13564
refl 11199
law 13566
subst 13563 11199 13561 13565 13567
= 13376 42
refl 13374
law 13570
subst 13569 59 64 1290 13571
subst 13560 13561 11199 13568 13572
subst 13559 13374 11199 13573 13382
intro 13574
gen 13575
mp 13547 13558 13576
gen 13577
mp 67 13544 13578
intro 13579
* 6 193
+ 13332 193
= 13581 13582
imp 61 13583
all 13584
+ 13338 0
= 11339 13586
ind 61
= 11343 1
+ 13344 0
= 1 13590
add0 13338
law 13592
refl 13586
law 13594
subst 13591 13586 13338 13593 13595
subst 1528 13338 13586 13596 13352
subst 13589 0 13586 13597 11347
mp 13587 13588 13598
* 168 6
= 13600 1
+ 1953 168
= 13602 1
+ 60 6
+ 69 5
+ 13605 168
= 13606 1
+ 60 5
s 13608
+ 13605 17
s 13610
= 13611 1
+ 13374 1
s 13613
+ 13376 5
s 13615
= 13616 1
+ 13374 193
+ 13376 6
= 13619 12539
refl 13618
law 13621
subst 13620 13374 13332 13385 13622
= 1 13619
addS 13374 1
law 13625
subst 13624 13618 13614 13626 13622
subst 13617 13618 13582 13623 13627
= 13611 193
+ 13605 1
+ 1158 5
= 13630 13631
+ 752 1
+ 1127 5
= 13633 13634
all 13635
spec 29 59 1290
spec 13636 1 13637
spec 13632 5 13638
refl 13609
law 13640
subst 13629 13608 13613 13639 13641
subst 13612 13614 13582 13628 13642
addS 60 5
law 13644
subst 13607 13609 13582 13643 13645
= 13602 12543
subst 13647 58 60 1290 11467
subst 13603 13604 13582 13646 13648
mulS 6 1
law 13650
subst 13601 11465 13582 13649 13651
intro 13652
gen 13653
mp 13585 13599 13654
gen 13655
mp 63 13580 13656
intro 13657
* 51 193
= 13659 193
imp 56 13660
all 13661
* 51 0
= 13663 0
ind 56
mul0 51
law 13666
mp 13664 13665 13667
* 51 6
= 13669 1
+ 55 51
+ 343 51
= 13672 1
+ 55 0
s 13674
+ 343 0
s 13676
= 13677 1
s 55
= 344 193
refl 13679
law 13681
subst 13680 55 1 1290 13682
= 13677 193
add0 55
law 13685
refl 13675
law 13687
subst 13684 13674 55 13686 13688
subst 13678 13679 193 13683 13689
addS 55 0
law 13691
subst 13673 13675 193 13690 13692
mulS 51 1
law 13694
subst 13670 13671 193 13693 13695
intro 13696
gen 13697
mp 13662 13668 13698
mp 57 13658 13699
intro 13700
= 5577 1
+ 13338 1
+ 13344 5
= 13704 1
= 13704 13
refl 13703
law 13707
subst 13706 13338 0 13349 13708
subst 13705 2 1 13318 13709
mulS 1 0
law 13711
subst 13702 13703 1 13710 13712
gen 13713
mp 54 13701 13714
intro 13715
* 0 193
= 13717 0
imp 49 13718
all 13719
* 0 0
= 13721 0
ind 49
mul0 0
law 13724
mp 13722 13723 13725
* 0 6
= 13727 1
+ 48 0
+ 13551 0
= 13730 1
add0 48
law 13732
subst 13731 48 0 1290 13733
mulS 0 1
law 13735
subst 13728 13729 0 13734 13736
intro 13737
gen 13738
mp 13720 13726 13739
mp 50 13716 13740
intro 13741
= 113 25
imp 13743 1637
= 128 8
= 127 5
imp 13745 13746
all 13747
spec 40 17 1290
spec 13748 5 13749
spec 13744 1 13750
= 135 1
= 12599 1
spec 14 5 8209
subst 13753 13 8 13754 1290
subst 13752 42 8 13755 12635
mp 36 13751 13756
intro 13757
gen 13758
gen 13759
gen 13760
mp 47 13742 13761
intro 13762
+ 17 193
= 13764 12537
imp 13765 37
imp 38 13766
all 13767
= 8182 2339
imp 13769 104
ind 38
subst 13298 2339 1 8216 1290
subst 1108 8182 1 13772 12556
intro 13773
mp 13770 13771 13774
= 12594 9
inj 25 8
law 13777
+ 112 6
= 13779 1
subst 13780 12537 9 13533 1290
= 1 13779
addS 17 1
law 13783
refl 13764
law 13785
subst 13782 13764 12594 13784 13786
subst 12597 13764 9 13781 13787
mp 13776 13778 13788
mp 36 1290 13789
intro 13790
intro 13791
gen 13792
mp 13768 13775 13793
gen 13794
gen 13795
mp 41 13763 13796
intro 13797
+ 112 18
= 13799 1
+ 13412 5
= 13801 1
+ 5535 1
+ 17 112
+ 13804 1
= 13805 6280
spec 5483 17 5484
spec 13806 1 13807
= 13801 13
spec 4035 5 4036
refl 19
law 13811
subst 13809 18 5535 13810 13812
subst 13802 13803 31 13808 13813
= 1 13801
+ 13412 1
= 13816 6279
spec 6304 5 6305
spec 13817 1 13818
subst 13815 19 20 13819 13812
subst 13800 19 31 13814 13820
gen 13821
gen 13822
gen 13823
mp 35 13798 13824
intro 13825
+ 17 13
+ 135 17
= 1 13828
spec 6304 1 6305
spec 5482 5 13830
refl 26
law 13832
subst 13829 26 13827 13831 13833
= 13799 113
refl 20
law 13836
subst 13835 8 13 5794 13837
subst 13800 13827 26 13834 13838
subst 13802 20 26 13839 13819
gen 13840
gen 13841
gen 13842
mp 30 13826 13843
intro 13844
+ 18 193
+ 17 12537
= 13846 13847
imp 21 13848
all 13849
+ 8 0
+ 5 2339
= 13851 13852
ind 21
+ 18 0
= 13855 1
= 18 25
= 1 8182
refl 2339
law 13859
subst 13858 2339 1 8216 13860
refl 8
law 13862
subst 13857 1 2339 13861 13863
add0 8
law 13865
subst 13856 8 13852 13864 13866
mp 13853 13854 13867
+ 13412 6
= 13869 1
s 19
s 13801
= 13872 1
s 20
s 13799
= 13875 1
+ 17 9
+ 112 13486
= 13878 113
= 1 12551
subst 13880 12537 9 13533 12567
refl 13877
law 13882
subst 13879 9 12537 13881 13883
= 1 13878
addS 17 8
law 13886
subst 13885 13877 13874 13887 13883
subst 13876 13877 13847 13884 13888
= 13872 193
refl 13871
law 13891
subst 13890 19 20 1290 13892
subst 13873 13874 13847 13889 13893
addS 18 1
law 13895
subst 13870 13871 13847 13894 13896
intro 13897
gen 13898
mp 13850 13868 13899
gen 13900
gen 13901
mp 24 13845 13902
intro 13903
= 12537 8152
imp 14 13905
all 13906
= 2339 2
ind 14
+ 0 5
= 1 13910
refl 2
law 13912
subst 13911 2 1 13318 13913
subst 13296 1 2 13914 8216
mp 13908 13909 13915
= 13486 1
s 13
= 1 8155
spec 11 1 1290
spec 10 5 13920
subst 13919 8152 13918 13921 8228
= 13486 193
refl 9
law 13924
subst 13923 8 13 1290 13925
subst 13917 13918 8152 13922 13926
subst 12552 9 8152 13927 13533
intro 13928
gen 13929
mp 13907 13916 13930
gen 13931
mp 16 13904 13932
intro 13933
+ 6 193
s 12537
= 13935 13936
imp 10 13937
all 13938
+ 193 0
= 13940 8213
ind 10
+ 6 0
= 13943 1
subst 12490 1 2339 13861 12513
add0 193
law 13946
subst 13944 193 8213 13945 13947
mp 13941 13942 13948
+ 168 6
= 13950 1
s 7
s 8158
= 13953 1
s 9
s 13486
= 13956 193
refl 13955
law 13958
subst 13957 9 12537 13881 13959
= 13953 193
refl 13952
law 13962
subst 13961 7 9 1290 13963
subst 13954 13955 13936 13960 13964
addS 6 1
law 13966
subst 13951 13952 13936 13965 13967
intro 13968
gen 13969
mp 13939 13949 13970
gen 13971
mp 12 13934 13972
intro 13973
+ 0 193
= 13975 193
imp 3 13976
all 13977
+ 0 0
= 13979 0
ind 3
add0 0
law 13982
mp 13980 13981 13983
+ 0 6
= 13985 1
s 2
s 13910
= 13988 193
refl 13987
law 13990
subst 13989 2 1 1290 13991
addS 0 1
law 13993
subst 13986 13987 193 13992 13994
intro 13995
gen 13996
mp 13978 13984 13997
mp 4 13974 13998"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ 0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n3) + n4) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ 0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n3) + n4) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (n3 = n1)))))))) :=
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
