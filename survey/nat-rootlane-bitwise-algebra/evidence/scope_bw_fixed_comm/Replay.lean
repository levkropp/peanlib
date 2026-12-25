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
  peanis_table% "v n6
v n5
= 0 1
z
s 3
s 4
v n0
+ 5 6
v n1
* 4 8
s 9
= 7 10
bot
imp 11 12
all 13
imp 14 12
v n2
* 6 10
+ 17 4
= 16 18
imp 19 12
all 20
imp 21 12
imp 22 12
imp 15 23
imp 24 12
s 16
+ 26 6
v n12
= 27 28
imp 29 12
all 30
imp 31 12
s 8
+ 33 6
v n3
* 26 35
s 36
= 34 37
imp 38 12
all 39
imp 40 12
v n4
* 6 37
+ 43 8
= 42 44
imp 45 12
all 46
imp 47 12
imp 48 12
imp 41 49
imp 50 12
* 8 5
s 52
+ 53 6
s 26
* 55 35
s 56
= 54 57
imp 58 12
all 59
imp 60 12
* 6 57
+ 62 52
= 42 63
imp 64 12
all 65
imp 66 12
imp 67 12
imp 61 68
imp 69 12
imp 51 70
imp 32 71
all 72
all 73
v n9
s 75
+ 76 6
v n10
s 78
* 79 8
s 80
= 77 81
imp 82 12
all 83
imp 84 12
* 6 81
+ 86 75
= 16 87
imp 88 12
all 89
imp 90 12
imp 91 12
imp 85 92
imp 93 12
imp 94 12
imp 74 95
imp 96 12
imp 97 12
imp 25 98
imp 99 12
imp 100 12
all 101
imp 102 12
imp 103 12
all 104
imp 105 12
= 0 3
= 1 3
imp 107 108
+ 4 6
v n7
= 110 111
imp 112 12
all 113
imp 114 12
v n8
= 34 116
imp 117 12
all 118
imp 119 12
* 111 0
+ 121 6
= 122 28
imp 123 12
imp 120 124
imp 125 12
imp 126 12
all 127
imp 128 12
imp 115 129
imp 130 12
imp 109 131
imp 132 12
= 42 3
imp 107 134
* 111 1
+ 136 6
v n11
= 137 138
imp 139 12
imp 120 140
imp 141 12
imp 142 12
all 143
imp 144 12
imp 115 145
imp 146 12
imp 135 147
imp 148 12
= 35 3
imp 107 150
* 111 42
+ 152 6
= 153 78
imp 154 12
imp 120 155
imp 156 12
imp 157 12
all 158
imp 159 12
imp 115 160
imp 161 12
imp 151 162
imp 163 12
= 5 3
= 16 1
imp 165 166
= 110 5
imp 168 12
all 169
imp 170 12
s 35
+ 172 6
= 173 5
imp 174 12
all 175
imp 176 12
* 5 6
+ 178 35
= 179 0
imp 180 12
all 181
imp 182 12
imp 183 12
imp 177 184
imp 185 12
imp 171 186
imp 187 12
imp 167 188
imp 189 12
= 8 42
imp 165 191
= 27 5
imp 193 12
all 194
imp 195 12
+ 178 16
= 197 1
imp 198 12
all 199
imp 200 12
imp 201 12
imp 196 202
imp 203 12
imp 171 204
imp 205 12
imp 192 206
imp 207 12
= 6 35
imp 165 209
= 34 5
imp 211 12
all 212
imp 213 12
+ 178 8
= 215 42
imp 216 12
all 217
imp 218 12
imp 219 12
imp 214 220
imp 221 12
imp 171 222
imp 223 12
imp 210 224
imp 225 12
v n14
* 227 8
= 6 228
imp 108 229
v n13
* 231 16
= 6 232
imp 134 233
imp 108 12
imp 134 12
= 16 3
= 8 3
v n15
= 6 239
imp 238 240
imp 237 241
imp 236 242
imp 235 243
= 8 4
= 6 227
imp 245 246
imp 237 247
imp 236 248
imp 235 249
= 16 4
= 6 231
imp 238 252
imp 251 253
imp 236 254
imp 235 255
= 6 28
imp 245 257
imp 251 258
imp 236 259
imp 235 260
imp 261 12
imp 256 262
imp 263 12
imp 264 12
imp 250 265
imp 266 12
imp 267 12
imp 244 268
imp 269 12
imp 270 12
imp 234 271
imp 272 12
imp 273 12
imp 230 274
imp 275 12
imp 226 276
imp 208 277
imp 190 278
imp 164 279
imp 149 280
imp 133 281
imp 106 282
all 283
all 284
all 285
all 286
all 287
all 288
all 289
all 290
= 122 138
imp 292 12
imp 120 293
imp 294 12
imp 295 12
all 296
imp 297 12
imp 115 298
imp 299 12
imp 109 300
imp 301 12
= 137 28
imp 303 12
imp 120 304
imp 305 12
imp 306 12
all 307
imp 308 12
imp 115 309
imp 310 12
imp 135 311
imp 312 12
= 153 75
imp 314 12
imp 120 315
imp 316 12
imp 317 12
all 318
imp 319 12
imp 115 320
imp 321 12
imp 151 322
imp 323 12
imp 324 279
imp 313 325
imp 302 326
imp 106 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334
all 335
= 8 6
imp 336 337
imp 291 338
imp 2 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347"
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
imp 173 108
all 216
all 217
+ 51 1
= 219 5
imp 220 89
all 221
imp 222 89
imp 223 197
all 224
= 219 6
imp 226 89
all 227
imp 228 89
all 229
s 112
= 7 231
imp 232 89
all 233
imp 234 89
* 231 1
+ 236 5
= 237 17
imp 238 89
all 239
imp 240 89
imp 241 89
imp 235 242
imp 243 89
imp 244 89
all 245
imp 246 89
all 247
all 248
= 7 112
imp 250 89
all 251
imp 252 89
+ 69 1
= 254 112
imp 255 89
imp 253 256
imp 257 89
imp 258 89
all 259
imp 260 89
imp 261 89
all 262
imp 263 89
imp 223 264
all 265
all 266
= 17 0
= 5 0
imp 268 269
= 219 112
imp 271 89
all 272
imp 273 89
= 7 127
imp 275 89
all 276
imp 277 89
* 112 17
+ 279 1
= 280 127
imp 281 89
imp 278 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 274 287
imp 288 89
imp 270 289
imp 290 89
imp 258 291
all 292
all 293
all 294
all 295
imp 269 191
= 219 17
imp 298 89
all 299
imp 300 89
imp 301 261
imp 302 89
imp 297 303
imp 304 89
imp 305 89
all 306
imp 307 89
all 308
all 309
= 1 112
imp 268 311
* 112 1
+ 313 5
= 314 127
imp 315 89
all 316
imp 317 89
imp 318 89
imp 253 319
imp 320 89
imp 274 321
imp 322 89
imp 312 323
imp 324 89
imp 258 325
all 326
all 327
all 328
all 329
= 1 17
imp 269 331
= 7 17
imp 333 89
all 334
imp 335 89
+ 70 5
= 337 112
imp 338 89
all 339
imp 340 89
imp 341 89
imp 336 342
imp 343 89
imp 301 344
imp 345 89
imp 332 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
imp 200 336
all 354
all 355
s 127
+ 357 1
v n5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 357 5
+ 365 112
= 366 359
* 357 1
+ 368 17
= 369 359
imp 370 204
imp 367 371
imp 364 372
all 373
all 374
all 375
all 376
all 377
all 378
+ 231 1
= 380 359
imp 381 89
all 382
imp 383 89
* 127 112
+ 385 17
= 386 359
imp 387 89
imp 384 388
imp 389 89
= 7 359
imp 391 89
all 392
imp 393 89
* 127 5
+ 395 1
= 396 359
imp 397 89
imp 394 398
imp 399 89
= 112 5
= 17 1
imp 402 89
imp 401 403
imp 404 89
imp 400 405
imp 390 406
all 407
all 408
all 409
all 410
all 411
all 412
imp 325 258
imp 291 414
imp 274 415
all 416
all 417
all 418
all 419
imp 325 255
imp 291 421
all 422
all 423
all 424
all 425
= 358 112
imp 427 89
all 428
imp 429 89
s 146
+ 431 1
= 432 148
imp 433 89
all 434
imp 435 89
imp 108 436
imp 301 437
imp 430 438
all 439
all 440
all 441
all 442
all 256
imp 444 89
imp 305 445
all 446
all 447
all 448
s 51
+ 450 1
* 51 5
s 452
= 451 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 51
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
= 169 0
imp 467 89
all 468
imp 469 89
* 168 112
s 471
= 7 472
imp 473 89
all 474
imp 475 89
* 1 472
+ 477 5
= 127 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 476 483
imp 484 89
* 5 359
s 486
+ 487 1
s 168
* 489 112
s 490
= 488 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 486
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 485 504
imp 470 505
all 506
all 507
imp 466 89
imp 508 509
imp 510 89
imp 511 89
imp 466 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
= 219 69
imp 522 89
all 523
imp 524 89
imp 223 525
imp 301 526
all 527
all 528
= 313 17
imp 530 89
all 531
imp 532 89
= 313 69
imp 534 89
all 535
imp 536 89
imp 533 537
all 538
all 539
all 540
= 25 69
imp 542 89
all 543
imp 544 89
imp 223 545
all 546
all 547
= 8 112
imp 549 89
all 550
imp 551 89
= 59 17
imp 553 89
all 554
imp 555 89
imp 552 556
imp 223 557
all 558
imp 121 89
imp 559 560
imp 561 89
imp 562 89
imp 223 563
imp 564 89
imp 565 89
all 566
imp 567 89
all 568
all 569
* 472 1
+ 571 5
= 572 127
imp 573 89
all 574
imp 575 89
imp 576 89
imp 476 577
imp 578 89
imp 579 485
all 580
all 581
all 582
all 583
imp 485 89
all 585
imp 586 89
all 587
all 588
all 589
* 5 5
* 5 591
s 592
= 58 593
imp 594 89
all 595
imp 596 89
imp 223 597
all 598
* 279 59
* 148 70
= 600 601
all 602
all 603
all 604
all 605
= 219 127
imp 607 89
all 608
imp 609 89
= 8 127
imp 611 89
all 612
imp 613 89
= 59 359
imp 615 89
all 616
imp 617 89
imp 614 618
imp 223 619
all 620
= 25 112
imp 622 89
all 623
imp 624 89
* 168 359
s 626
* 627 5
* 231 359
s 629
* 630 1
s 631
= 628 632
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 336 639
imp 625 640
imp 621 641
imp 610 642
all 643
all 644
all 645
all 646
s 70
* 5 648
+ 649 1
* 17 650
s 651
s 69
* 653 648
= 652 654
all 655
all 656
all 657
= 59 112
imp 659 89
all 660
imp 661 89
imp 204 662
imp 223 663
all 664
* 6 127
s 666
* 667 1
* 231 127
s 669
* 670 17
s 671
= 668 672
imp 673 89
all 674
imp 675 89
imp 253 676
all 677
imp 678 89
all 679
imp 680 89
imp 665 681
imp 301 682
all 683
all 684
s 236
+ 279 5
* 686 687
+ 17 688
* 1 687
+ 690 17
* 691 231
+ 692 5
= 689 693
all 694
all 695
all 696
all 697
= 169 670
imp 699 89
all 700
imp 701 89
* 1 670
+ 703 17
= 359 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
* 670 1
= 712 5
imp 713 89
all 714
imp 715 89
+ 359 5
= 717 704
imp 718 89
all 719
imp 720 89
imp 721 89
imp 702 722
imp 723 89
imp 716 724
imp 711 725
all 726
all 727
all 728
all 729
all 730
= 59 127
imp 732 89
all 733
imp 734 89
imp 552 735
imp 223 736
all 737
= 5 704
imp 739 89
all 740
imp 741 89
imp 742 89
imp 702 743
imp 744 89
= 169 359
imp 746 89
all 747
imp 748 89
v n6
* 168 750
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n7
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
= 112 759
imp 767 89
all 768
imp 769 89
imp 770 89
imp 756 771
imp 772 89
imp 766 773
imp 749 774
all 775
all 776
imp 777 89
imp 745 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 552 783
imp 738 784
imp 274 785
all 786
all 787
all 788
all 789
imp 485 614
all 791
all 792
all 793
all 794
= 169 231
imp 796 89
all 797
imp 798 89
+ 236 17
= 800 127
imp 801 89
all 802
imp 803 89
imp 804 89
imp 799 805
imp 806 89
= 237 127
imp 808 89
all 809
imp 810 89
imp 811 89
imp 235 812
imp 813 89
imp 814 104
imp 807 815
all 816
all 817
all 818
all 819
imp 485 579
all 821
all 822
all 823
all 824
= 7 670
imp 826 89
all 827
imp 828 89
+ 703 5
= 359 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 829 835
imp 836 89
imp 837 104
imp 711 838
all 839
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 766 863
imp 749 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 559 871
imp 223 872
all 873
all 874
all 875
all 876
s 365
= 380 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 750
imp 892 89
all 893
imp 894 89
* 168 757
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 485
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 766
imp 749 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 359 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 766
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
* 5 757
s 970
+ 971 1
= 972 491
imp 973 89
all 974
imp 975 89
+ 496 970
= 127 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 976 982
imp 983 89
imp 485 984
imp 895 985
all 986
all 987
imp 891 89
imp 988 989
imp 990 89
imp 991 89
imp 466 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
s 750
= 169 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 985
all 1006
all 1007
* 112 359
s 1009
+ 1010 1
s 357
* 1012 5
s 1013
= 1011 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 1009
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 1027 89
imp 1008 1028
imp 1029 89
imp 1030 89
imp 466 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1000 1039
all 1040
all 1041
all 1042
imp 1000 89
all 1044
imp 1045 89
all 1046
all 1047
= 5 112
imp 268 1049
+ 313 17
= 1051 127
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 952 1056
imp 1057 89
imp 274 1058
imp 1059 89
imp 1050 1060
imp 1061 89
imp 325 104
imp 1062 1063
all 1064
all 1065
all 1066
all 1067
imp 268 191
+ 148 1
= 1070 127
imp 1071 89
imp 278 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 274 1077
imp 1078 89
imp 1069 1079
imp 1080 89
imp 1081 104
imp 291 1082
all 1083
all 1084
all 1085
all 1086
* 5 750
s 1088
+ 1089 1
= 1090 491
imp 1091 89
all 1092
imp 1093 89
+ 496 1088
= 127 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 485 1102
imp 470 1103
all 1104
all 1105
= 380 453
imp 1107 89
all 1108
imp 1109 89
+ 458 112
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1110 1116
imp 1117 89
imp 1118 89
imp 1106 1119
imp 1120 89
imp 1121 89
imp 466 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
= 1 51
imp 1130 1131
all 1132
all 1133
= 380 1014
imp 1135 89
all 1136
imp 1137 89
+ 1019 112
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1008 1147
imp 1148 89
imp 1149 89
imp 466 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
= 169 757
imp 1159 89
all 1160
imp 1161 89
* 5 902
s 1163
+ 1164 1
= 1165 491
imp 1166 89
all 1167
imp 1168 89
+ 496 1163
= 127 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 485 1177
imp 1162 1178
all 1179
all 1180
* 360 5
s 1182
= 380 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 112
= 17 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
imp 1196 89
imp 1181 1197
imp 1198 89
imp 1199 89
imp 466 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
* 1 112
= 5 1209
imp 1210 89
imp 1208 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1158 1216
all 1217
all 1218
all 1219
= 358 1183
imp 1221 89
all 1222
imp 1223 89
+ 1188 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 1232 89
imp 1181 1233
imp 1234 89
imp 1235 89
imp 466 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1208 104
imp 1244 1245
all 1246
all 1247
all 1248
all 1249
* 5 935
s 1251
+ 1252 1
= 1253 491
imp 1254 89
all 1255
imp 1256 89
+ 496 1251
= 127 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 485 1265
imp 895 1266
all 1267
all 1268
imp 1269 989
imp 1270 89
imp 1271 89
imp 466 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
+ 902 750
= 169 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 1266
all 1286
all 1287
* 359 112
s 1289
+ 1290 1
+ 750 127
s 1292
* 1293 5
s 1294
= 1291 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 1289
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1288 1309
imp 1310 89
imp 1311 89
imp 466 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1280 1320
all 1321
all 1322
imp 1000 1323
all 1324
all 1325
all 1326
= 112 0
imp 1328 269
= 147 359
imp 1330 89
imp 394 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 610 1336
imp 1337 89
imp 1329 1338
imp 1339 89
= 1070 17
imp 1341 89
imp 278 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 274 1347
imp 1348 89
imp 1069 1349
imp 1350 89
= 279 0
imp 1352 191
= 219 385
imp 1354 89
all 1355
imp 1356 89
* 359 127
= 7 1358
imp 1359 89
all 1360
imp 1361 89
* 385 5
+ 1363 1
= 1364 359
imp 1365 89
imp 1362 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1357 1371
imp 1372 89
imp 1353 1373
imp 1374 89
imp 1351 1375
imp 1340 1376
imp 274 1377
imp 610 1378
all 1379
all 1380
all 1381
all 1382
all 1383
imp 1000 223
all 1385
all 1386
imp 223 1387
all 1388
v n12
= 169 1390
imp 1391 89
all 1392
imp 1393 89
* 5 450
s 1395
+ 1396 1
= 1397 491
imp 1398 89
all 1399
imp 1400 89
+ 496 1395
= 127 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 485 1409
imp 1394 1410
all 1411
all 1412
s 902
+ 1414 1
v n10
s 1416
* 1417 5
s 1418
= 1415 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 902
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1413 1433
imp 1434 89
imp 1435 89
imp 466 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 359 0
= 127 0
imp 1445 1446
= 219 750
imp 1448 89
all 1449
imp 1450 89
= 7 757
imp 1452 89
all 1453
imp 1454 89
* 750 359
+ 1456 1
= 1457 935
imp 1458 89
imp 1455 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1451 1464
imp 1465 89
imp 1447 1466
imp 1467 89
v n11
= 169 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 1410
all 1474
all 1475
+ 1001 1
s 935
* 1478 5
s 1479
= 1477 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 750
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1476 1494
imp 1495 89
imp 1496 89
imp 466 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1328 268
+ 385 1
= 1507 359
imp 1508 89
imp 394 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 610 1514
imp 1515 89
imp 1506 1516
imp 1517 89
+ 1390 1469
= 169 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 1410
all 1524
all 1525
+ 1416 935
s 1527
* 1528 5
s 1529
= 358 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 127
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1526 1544
imp 1545 89
imp 1546 89
imp 466 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 254 935
imp 1556 89
imp 253 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 301 1562
imp 1563 89
imp 297 1564
imp 1565 89
imp 1566 402
imp 1555 1567
imp 1518 1568
imp 1505 1569
imp 1468 1570
imp 1444 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
= 169 902
imp 1582 89
all 1583
imp 1584 89
imp 1585 1410
all 1586
all 1587
+ 360 1
* 1001 5
s 1590
= 1589 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 359
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
imp 1604 89
imp 1588 1605
imp 1606 89
imp 1607 89
imp 466 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
= 280 750
imp 1617 89
imp 278 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 274 1623
imp 1624 89
imp 270 1625
imp 1626 89
= 1070 359
imp 1628 89
imp 278 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 274 1634
imp 1635 89
imp 1069 1636
imp 1637 89
v n15
+ 1639 1469
= 169 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 1410
all 1645
all 1646
v n13
+ 1648 935
s 1649
* 1650 5
s 1651
= 1415 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 902
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1647 1666
imp 1667 89
imp 1668 89
imp 466 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
= 1457 1648
imp 1678 89
imp 1455 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1451 1684
imp 1685 89
imp 1447 1686
imp 1687 89
= 450 0
= 112 127
imp 1689 1690
= 219 450
imp 1692 89
all 1693
imp 1694 89
= 358 450
imp 1696 89
all 1697
imp 1698 89
* 450 1
+ 1700 127
= 1701 359
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1695 1708
imp 1709 89
imp 1691 1710
imp 1711 89
= 1589 1652
imp 1713 89
all 1714
imp 1715 89
+ 1657 359
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1647 1725
imp 1726 89
imp 1727 89
imp 466 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 280 1390
imp 1737 89
imp 278 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 274 1743
imp 1744 89
imp 270 1745
imp 1746 89
= 1 5
imp 1689 1748
= 7 450
imp 1750 89
all 1751
imp 1752 89
+ 1700 5
= 1754 17
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1695 1761
imp 1762 89
imp 1749 1763
imp 1764 89
= 112 1
imp 1765 1766
imp 1747 1767
imp 1736 1768
imp 1712 1769
imp 1688 1770
imp 1677 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
= 1415 1480
imp 1780 89
all 1781
imp 1782 89
+ 1485 902
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1476 1792
imp 1793 89
imp 1794 89
imp 466 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
= 1589 1480
imp 1804 89
all 1805
imp 1806 89
+ 1485 359
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1476 1816
imp 1817 89
imp 1818 89
imp 466 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 280 902
imp 1828 89
imp 278 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 274 1834
imp 1835 89
imp 270 1836
imp 1837 89
imp 1838 1767
imp 1827 1839
imp 1712 1840
imp 1468 1841
imp 1803 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
imp 1779 1850
imp 1638 1851
imp 1627 1852
imp 1616 1853
all 1854
all 1855
all 1856
all 1857
all 1858
all 1859
= 169 51
imp 1861 89
all 1862
imp 1863 89
imp 1864 505
all 1865
all 1866
* 450 5
s 1868
= 380 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 112
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1882 89
imp 1867 1883
imp 1884 89
imp 1885 89
imp 466 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
all 1894
= 25 51
imp 1896 89
all 1897
imp 1898 89
= 0 0
imp 1899 1900
imp 191 1900
= 451 17
imp 1903 89
all 1904
imp 1905 89
imp 470 985
all 1907
all 1908
imp 1909 1119
imp 1910 89
imp 1911 89
imp 466 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
* 5 112
= 169 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 204 1926
imp 1927 89
imp 1928 89
imp 1920 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 223 1934
imp 1906 1935
imp 1936 89
imp 1902 1937
imp 1938 89
imp 1939 89
imp 1901 1940
imp 1941 89
imp 336 1942
all 1943
all 1944
= 451 112
imp 1946 89
all 1947
imp 1948 89
= 113 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 191
imp 895 1178
all 1955
all 1956
imp 1957 989
imp 1958 89
imp 1959 89
imp 466 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
* 5 127
= 380 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 552 1974
imp 1975 89
imp 1976 89
imp 1968 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 301 1982
imp 1949 1983
imp 1984 89
imp 297 1985
imp 1986 89
imp 1987 89
imp 1954 1988
imp 1989 89
imp 1990 1982
imp 301 1991
imp 1949 1992
all 1993
all 1994
all 1995
imp 186 89
imp 1997 204
all 1998
all 1999
= 451 127
imp 2001 89
all 2002
imp 2003 89
= 128 51
imp 2005 89
all 2006
imp 2007 89
imp 2008 269
imp 1162 1266
all 2010
all 2011
imp 2012 1197
imp 2013 89
imp 2014 89
imp 466 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 358 486
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 614 2028
imp 2029 89
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 274 2036
imp 2004 2037
imp 2038 89
imp 270 2039
imp 2040 89
imp 2041 89
imp 2009 2042
imp 2043 89
imp 1973 2044
imp 552 2045
imp 1968 2046
imp 274 2047
imp 2004 2048
all 2049
all 2050
all 2051
all 2052
imp 1953 269
imp 191 269
= 169 1969
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 204 2060
imp 2061 89
imp 2062 89
imp 1208 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 223 2068
imp 1949 2069
imp 2070 89
imp 2055 2071
imp 2072 89
imp 2073 89
imp 2054 2074
imp 2075 89
imp 1000 2076
imp 1949 2077
all 2078
all 2079
all 2080
= 451 5
imp 2082 89
all 2083
imp 2084 89
= 6 0
imp 2086 191
= 219 168
imp 2088 89
all 2089
imp 2090 89
= 8 231
imp 2092 89
all 2093
imp 2094 89
s 231
+ 2096 1
= 2097 1969
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 1968 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2091 2110
imp 1949 2111
imp 2112 89
imp 2087 2113
imp 2114 89
imp 2115 89
imp 1954 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
all 2121
imp 2085 2122
all 2123
= 8 51
imp 2125 89
all 2126
imp 2127 89
imp 2128 1900
imp 1900 1900
= 219 0
imp 2131 89
all 2132
imp 2133 89
= 8 0
imp 2135 89
all 2136
imp 2137 89
* 5 17
= 219 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1130 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2134 2152
imp 2085 2153
imp 2154 89
imp 2130 2155
imp 2156 89
imp 2157 89
imp 2129 2158
imp 2159 89
all 2160
imp 1899 1942
all 2162
all 2163
imp 1990 89
all 2165
imp 2166 89
all 2167
all 2168
imp 1689 1131
= 1754 51
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 1753 2175
imp 2176 89
imp 1695 2177
imp 2178 89
imp 2170 2179
imp 2180 89
imp 2181 1131
all 2182
= 70 5
imp 2184 89
all 2185
imp 2186 89
imp 192 108
imp 2187 2188
all 2189
all 2190
imp 1585 1266
all 2192
all 2193
= 358 1591
imp 2195 89
all 2196
imp 2197 89
+ 1596 127
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2194 2207
imp 2208 89
imp 2209 89
imp 466 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2023 2187
imp 2218 2219
imp 132 2220
all 2221
all 2222
all 2223
all 2224
all 2225
= 219 359
imp 2227 89
all 2228
imp 2229 89
imp 2023 108
imp 2218 2231
imp 132 2232
imp 2230 2233
all 2234
all 2235
all 2236
all 2237
all 2238
= 451 359
imp 2240 89
all 2241
imp 2242 89
+ 359 1
= 2244 51
imp 2245 89
all 2246
imp 2247 89
imp 2248 268
* 5 1416
s 2250
+ 2251 1
= 2252 491
imp 2253 89
all 2254
imp 2255 89
+ 496 2250
= 127 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 485 2264
imp 1585 2265
all 2266
all 2267
= 380 1591
imp 2269 89
all 2270
imp 2271 89
+ 1596 112
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 2268 2281
imp 2282 89
imp 2283 89
imp 466 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
= 8 359
imp 2293 89
all 2294
imp 2295 89
= 1589 1088
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2296 2301
imp 2302 89
imp 2303 89
imp 2292 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 610 2309
imp 2243 2310
imp 2311 89
imp 1506 2312
imp 2313 89
imp 2314 89
imp 2249 2315
imp 2316 89
= 380 17
imp 2318 89
all 2319
imp 2320 89
= 358 5
imp 2322 89
all 2323
imp 2324 89
imp 1280 2325
imp 2321 2326
imp 2317 2327
imp 610 2328
imp 2243 2329
all 2330
all 2331
all 2332
all 2333
all 2334
imp 614 625
imp 1280 2336
imp 2317 2337
imp 2243 2338
all 2339
all 2340
all 2341
all 2342
all 2343
imp 2243 2328
all 2345
all 2346
all 2347
all 2348
all 2349
s 133
+ 2351 1
= 2352 135
imp 2353 89
all 2354
imp 2355 89
imp 108 2356
imp 430 2357
all 2358
all 2359
all 2360
all 2361
* 17 6
= 380 2363
imp 2364 89
all 2365
imp 2366 89
imp 305 2367
imp 301 2368
all 2369
all 2370
all 2371
all 1072
imp 2373 89
imp 204 2374
imp 2374 204
imp 2376 89
imp 2375 2377
imp 2378 89
imp 291 2379
imp 274 2380
all 2381
all 2382
all 2383
all 2384
imp 1280 614
imp 625 2386
imp 2317 2387
imp 610 2388
imp 2243 2389
all 2390
all 2391
all 2392
all 2393
all 2394
imp 2138 191
all 2396
imp 1990 191
imp 1953 2398
all 2399
all 2400
all 2401
all 2389
all 2403
all 2404
all 2405
all 2406
imp 269 89
= 451 51
imp 2409 89
all 2410
imp 2411 89
imp 2412 191
= 451 450
imp 2414 89
all 2415
imp 2416 89
imp 895 1410
all 2418
all 2419
imp 2420 989
imp 2421 89
imp 2422 89
imp 466 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 380 1395
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 552 2436
imp 2437 89
imp 2438 89
imp 2431 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 301 2444
imp 2417 2445
imp 2446 89
imp 297 2447
imp 2448 89
imp 2449 89
imp 2413 2450
imp 2451 89
= 280 359
imp 2453 89
imp 278 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 274 2459
imp 2460 89
imp 270 2461
imp 2462 89
imp 1765 1131
imp 2463 2464
imp 1616 2465
all 2466
all 2467
all 2468
imp 2452 2469
imp 2408 2470
all 2471
all 2472
imp 1765 191
imp 2463 2474
imp 1616 2475
all 2476
all 2477
all 2478
all 2479
imp 2480 191
all 2481
= 337 0
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 336 2487
imp 2488 89
imp 301 2489
imp 2490 89
imp 297 2491
imp 2492 89
imp 2493 191
all 2494
all 2495
= 254 0
imp 2497 89
imp 253 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 301 2503
imp 2504 89
imp 297 2505
imp 2506 89
imp 2507 191
all 2508
all 2509
= 1457 0
imp 2511 89
imp 1455 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 1451 2517
imp 2518 89
imp 1447 2519
imp 2520 89
imp 2521 1841
imp 1803 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
= 0 1
imp 2530 2531
all 2532
imp 1850 104
all 2534
all 2535
= 902 757
* 902 17
= 5 2538
imp 1445 2539
* 757 112
= 5 2541
imp 1446 2542
imp 1445 89
imp 1446 89
= 5 935
imp 268 2546
imp 1328 2547
imp 2545 2548
imp 2544 2549
= 17 51
= 5 902
imp 2551 2552
imp 1328 2553
imp 2545 2554
imp 2544 2555
= 112 51
= 5 757
imp 268 2558
imp 2557 2559
imp 2545 2560
imp 2544 2561
= 5 750
imp 2551 2563
imp 2557 2564
imp 2545 2565
imp 2544 2566
imp 2567 89
imp 2562 2568
imp 2569 89
imp 2570 89
imp 2556 2571
imp 2572 89
imp 2573 89
imp 2550 2574
imp 2575 89
imp 2576 89
imp 2543 2577
imp 2578 89
imp 2579 89
imp 2540 2580
imp 2581 89
* 902 112
= 1 2583
imp 1446 2584
* 757 17
= 1 2586
imp 1445 2587
= 1 935
imp 1328 2589
imp 268 2590
imp 2544 2591
imp 2545 2592
= 1 902
imp 2557 2594
imp 268 2595
imp 2544 2596
imp 2545 2597
= 1 757
imp 1328 2599
imp 2551 2600
imp 2544 2601
imp 2545 2602
= 1 750
imp 2557 2604
imp 2551 2605
imp 2544 2606
imp 2545 2607
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2611 89
imp 2598 2612
imp 2613 89
imp 2614 89
imp 2593 2615
imp 2616 89
imp 2617 89
imp 2588 2618
imp 2619 89
imp 2620 89
imp 2585 2621
imp 2622 89
imp 2623 104
imp 2582 2624
imp 1953 2625
imp 2008 2626
imp 2537 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
all 2634
all 2635
all 2636
all 2637
= 1457 1416
imp 2639 89
imp 1455 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 1451 2645
imp 2646 89
imp 1447 2647
imp 2648 89
imp 2649 1841
imp 1803 2650
all 2651
all 2652
all 2653
all 2654
all 2655
all 2656
all 2657
imp 2658 402
hyp
spec 2535 5 2660
spec 2659 1 2661
= 750 0
imp 2663 191
= 219 757
imp 2665 89
all 2666
imp 2667 89
= 7 902
imp 2669 89
all 2670
imp 2671 89
* 757 5
+ 2673 1
= 2674 1390
imp 2675 89
imp 2672 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2668 2681
imp 2682 89
imp 2664 2683
imp 2684 89
imp 2685 89
all 2686
= 254 1648
imp 2688 89
imp 253 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 301 2694
imp 2695 89
imp 297 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
spec 309 1416 2660
spec 2701 359 2702
= 127 5
= 757 0
imp 2705 191
= 219 902
imp 2707 89
all 2708
imp 2709 89
= 7 935
imp 2711 89
all 2712
imp 2713 89
* 902 5
+ 2715 1
= 2716 1390
imp 2717 89
imp 2714 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2710 2723
imp 2724 89
imp 2706 2725
imp 2726 89
imp 2727 89
all 2728
spec 2701 750 2702
= 359 17
imp 1689 331
= 1754 112
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 1753 2737
imp 2738 89
imp 1695 2739
imp 2740 89
imp 2732 2741
imp 2742 89
imp 2743 89
all 2744
imp 269 311
= 337 127
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 336 2751
imp 2752 89
imp 301 2753
imp 2754 89
imp 2746 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
spec 352 5 2660
spec 2760 450 2761
= 750 112
= 757 127
v n17
* 2765 5
= 127 2766
imp 268 2767
v n16
* 2769 1
= 127 2770
imp 1328 2771
imp 268 89
imp 1328 89
v n18
= 127 2775
imp 269 2776
imp 191 2777
imp 2774 2778
imp 2773 2779
= 5 51
= 127 2765
imp 2781 2782
imp 191 2783
imp 2774 2784
imp 2773 2785
= 127 2769
imp 269 2787
imp 1131 2788
imp 2774 2789
imp 2773 2790
= 127 1639
imp 2781 2792
imp 1131 2793
imp 2774 2794
imp 2773 2795
imp 2796 89
imp 2791 2797
imp 2798 89
imp 2799 89
imp 2786 2800
imp 2801 89
imp 2802 89
imp 2780 2803
imp 2804 89
imp 2805 89
imp 2772 2806
imp 2807 89
imp 2808 89
imp 2768 2809
imp 2810 89
* 2765 1
= 757 2812
imp 1328 2813
* 2769 5
= 757 2815
imp 268 2816
= 757 2775
imp 191 2818
imp 269 2819
imp 2773 2820
imp 2774 2821
= 757 2765
imp 1131 2823
imp 269 2824
imp 2773 2825
imp 2774 2826
= 757 2769
imp 191 2828
imp 2781 2829
imp 2773 2830
imp 2774 2831
= 757 1639
imp 1131 2833
imp 2781 2834
imp 2773 2835
imp 2774 2836
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2840 89
imp 2827 2841
imp 2842 89
imp 2843 89
imp 2822 2844
imp 2845 89
imp 2846 89
imp 2817 2847
imp 2848 89
imp 2849 89
imp 2814 2850
imp 2851 89
= 2765 2769
= 2775 2765
* 2775 5
= 902 2855
imp 1446 2856
* 2765 17
= 902 2858
imp 1328 2859
v n19
= 902 2861
imp 269 2862
imp 268 2863
imp 2774 2864
imp 2545 2865
= 902 2775
imp 2781 2867
imp 268 2868
imp 2774 2869
imp 2545 2870
= 902 2765
imp 269 2872
imp 2551 2873
imp 2774 2874
imp 2545 2875
= 902 2769
imp 2781 2877
imp 2551 2878
imp 2774 2879
imp 2545 2880
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2871 2885
imp 2886 89
imp 2887 89
imp 2866 2888
imp 2889 89
imp 2890 89
imp 2860 2891
imp 2892 89
imp 2893 89
imp 2857 2894
imp 2895 89
* 2775 17
= 1 2897
imp 1328 2898
= 1 2766
imp 1446 2900
= 1 2861
imp 268 2902
imp 269 2903
imp 2545 2904
imp 2774 2905
= 1 2775
imp 2551 2907
imp 269 2908
imp 2545 2909
imp 2774 2910
= 1 2765
imp 268 2912
imp 2781 2913
imp 2545 2914
imp 2774 2915
= 1 2769
imp 2551 2917
imp 2781 2918
imp 2545 2919
imp 2774 2920
imp 2921 89
imp 2916 2922
imp 2923 89
imp 2924 89
imp 2911 2925
imp 2926 89
imp 2927 89
imp 2906 2928
imp 2929 89
imp 2930 89
imp 2901 2931
imp 2932 89
imp 2933 89
imp 2899 2934
imp 2935 89
= 902 1
imp 2936 2937
imp 2896 2938
imp 1899 2939
imp 1953 2940
imp 2854 2941
= 2861 2775
* 2861 17
= 5 2944
imp 1445 2945
* 2775 112
= 5 2947
imp 1446 2948
v n20
= 5 2950
imp 268 2951
imp 1328 2952
imp 2545 2953
imp 2544 2954
= 5 2861
imp 2551 2956
imp 1328 2957
imp 2545 2958
imp 2544 2959
= 5 2775
imp 268 2961
imp 2557 2962
imp 2545 2963
imp 2544 2964
= 5 2765
imp 2551 2966
imp 2557 2967
imp 2545 2968
imp 2544 2969
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2973 89
imp 2960 2974
imp 2975 89
imp 2976 89
imp 2955 2977
imp 2978 89
imp 2979 89
imp 2949 2980
imp 2981 89
imp 2982 89
imp 2946 2983
imp 2984 89
* 2861 112
= 1 2986
imp 1446 2987
imp 1445 2898
= 1 2950
imp 1328 2990
imp 268 2991
imp 2544 2992
imp 2545 2993
imp 2557 2902
imp 268 2995
imp 2544 2996
imp 2545 2997
imp 1328 2907
imp 2551 2999
imp 2544 3000
imp 2545 3001
imp 2557 2912
imp 2551 3003
imp 2544 3004
imp 2545 3005
imp 3006 89
imp 3002 3007
imp 3008 89
imp 3009 89
imp 2998 3010
imp 3011 89
imp 3012 89
imp 2994 3013
imp 3014 89
imp 3015 89
imp 2989 3016
imp 3017 89
imp 3018 89
imp 2988 3019
imp 3020 89
imp 3021 104
imp 2985 3022
imp 1953 3023
imp 2008 3024
imp 2943 3025
all 3026
= 2950 2861
* 2950 17
= 5 3029
imp 2663 3030
* 2861 127
= 5 3032
imp 1445 3033
imp 2663 89
v n21
= 5 3036
imp 268 3037
imp 1446 3038
imp 2544 3039
imp 3035 3040
imp 2551 2951
imp 1446 3042
imp 2544 3043
imp 3035 3044
= 127 51
imp 268 2956
imp 3046 3047
imp 2544 3048
imp 3035 3049
imp 2551 2961
imp 3046 3051
imp 2544 3052
imp 3035 3053
imp 3054 89
imp 3050 3055
imp 3056 89
imp 3057 89
imp 3045 3058
imp 3059 89
imp 3060 89
imp 3041 3061
imp 3062 89
imp 3063 89
imp 3034 3064
imp 3065 89
imp 3066 89
imp 3031 3067
imp 3068 89
* 2950 127
= 1 3070
imp 1445 3071
= 1 2944
imp 2663 3073
= 1 3036
imp 1446 3075
imp 268 3076
imp 3035 3077
imp 2544 3078
imp 3046 2990
imp 268 3080
imp 3035 3081
imp 2544 3082
imp 1446 2902
imp 2551 3084
imp 3035 3085
imp 2544 3086
imp 3046 2907
imp 2551 3088
imp 3035 3089
imp 2544 3090
imp 3091 89
imp 3087 3092
imp 3093 89
imp 3094 89
imp 3083 3095
imp 3096 89
imp 3097 89
imp 3079 3098
imp 3099 89
imp 3100 89
imp 3074 3101
imp 3102 89
imp 3103 89
imp 3072 3104
imp 3105 89
imp 3106 104
imp 3069 3107
imp 1953 3108
imp 2248 3109
imp 3028 3110
all 3111
all 3112
= 3036 2950
* 3036 17
= 5 3115
imp 2705 3116
* 2950 112
= 5 3118
imp 2663 3119
imp 2705 89
v n22
= 5 3122
imp 268 3123
imp 1328 3124
imp 3035 3125
imp 3121 3126
imp 2551 3037
imp 1328 3128
imp 3035 3129
imp 3121 3130
imp 2557 2952
imp 3035 3132
imp 3121 3133
imp 2557 2957
imp 3035 3135
imp 3121 3136
imp 3137 89
imp 3134 3138
imp 3139 89
imp 3140 89
imp 3131 3141
imp 3142 89
imp 3143 89
imp 3127 3144
imp 3145 89
imp 3146 89
imp 3120 3147
imp 3148 89
imp 3149 89
imp 3117 3150
imp 3151 89
* 3036 112
= 1 3153
imp 2663 3154
= 1 3029
imp 2705 3156
= 1 3122
imp 1328 3158
imp 268 3159
imp 3121 3160
imp 3035 3161
imp 2557 3075
imp 268 3163
imp 3121 3164
imp 3035 3165
imp 2551 2991
imp 3121 3167
imp 3035 3168
imp 2551 2995
imp 3121 3170
imp 3035 3171
imp 3172 89
imp 3169 3173
imp 3174 89
imp 3175 89
imp 3166 3176
imp 3177 89
imp 3178 89
imp 3162 3179
imp 3180 89
imp 3181 89
imp 3157 3182
imp 3183 89
imp 3184 89
imp 3155 3185
imp 3186 89
imp 3187 104
imp 3152 3188
imp 1953 3189
imp 2008 3190
imp 3114 3191
all 3192
all 3193
all 3194
= 3122 3036
= 902 0
* 3122 17
= 5 3198
imp 3197 3199
= 5 3153
imp 1446 3201
imp 3197 89
v n23
= 5 3204
imp 268 3205
imp 1328 3206
imp 2545 3207
imp 3203 3208
imp 2551 3123
imp 1328 3210
imp 2545 3211
imp 3203 3212
imp 2557 3038
imp 2545 3214
imp 3203 3215
imp 2557 3042
imp 2545 3217
imp 3203 3218
imp 3219 89
imp 3216 3220
imp 3221 89
imp 3222 89
imp 3213 3223
imp 3224 89
imp 3225 89
imp 3209 3226
imp 3227 89
imp 3228 89
imp 3202 3229
imp 3230 89
imp 3231 89
imp 3200 3232
imp 3233 89
* 3122 112
= 1 3235
imp 1446 3236
= 1 3115
imp 3197 3238
= 1 3204
imp 1328 3240
imp 268 3241
imp 3203 3242
imp 2545 3243
imp 2557 3158
imp 268 3245
imp 3203 3246
imp 2545 3247
imp 1328 3075
imp 2551 3249
imp 3203 3250
imp 2545 3251
imp 2557 2990
imp 2551 3253
imp 3203 3254
imp 2545 3255
imp 3256 89
imp 3252 3257
imp 3258 89
imp 3259 89
imp 3248 3260
imp 3261 89
imp 3262 89
imp 3244 3263
imp 3264 89
imp 3265 89
imp 3239 3266
imp 3267 89
imp 3268 89
imp 3237 3269
imp 3270 89
imp 3271 104
imp 3234 3272
imp 1953 3273
imp 2008 3274
imp 3196 3275
all 3276
all 3277
all 3278
all 3279
= 3204 3122
* 3204 17
= 5 3282
imp 1445 3283
= 5 3235
imp 1446 3285
v n24
= 5 3287
imp 268 3288
imp 1328 3289
imp 2545 3290
imp 2544 3291
imp 2551 3205
imp 1328 3293
imp 2545 3294
imp 2544 3295
imp 2557 3124
imp 2545 3297
imp 2544 3298
imp 2557 3128
imp 2545 3300
imp 2544 3301
imp 3302 89
imp 3299 3303
imp 3304 89
imp 3305 89
imp 3296 3306
imp 3307 89
imp 3308 89
imp 3292 3309
imp 3310 89
imp 3311 89
imp 3286 3312
imp 3313 89
imp 3314 89
imp 3284 3315
imp 3316 89
* 3204 112
= 1 3318
imp 1446 3319
= 1 3198
imp 1445 3321
= 1 3287
imp 1328 3323
imp 268 3324
imp 2544 3325
imp 2545 3326
imp 2557 3240
imp 268 3328
imp 2544 3329
imp 2545 3330
imp 2551 3159
imp 2544 3332
imp 2545 3333
imp 2551 3163
imp 2544 3335
imp 2545 3336
imp 3337 89
imp 3334 3338
imp 3339 89
imp 3340 89
imp 3331 3341
imp 3342 89
imp 3343 89
imp 3327 3344
imp 3345 89
imp 3346 89
imp 3322 3347
imp 3348 89
imp 3349 89
imp 3320 3350
imp 3351 89
imp 3352 104
imp 3317 3353
imp 1953 3354
imp 2008 3355
imp 3281 3356
all 3357
all 3358
all 3359
all 3360
all 3361
= 3287 3204
* 3287 17
= 5 3364
imp 1445 3365
= 5 3318
imp 1446 3367
v n25
= 5 3369
imp 268 3370
imp 1328 3371
imp 2545 3372
imp 2544 3373
imp 2551 3288
imp 1328 3375
imp 2545 3376
imp 2544 3377
imp 2557 3206
imp 2545 3379
imp 2544 3380
imp 3381 2568
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 3374 3387
imp 3388 89
imp 3389 89
imp 3368 3390
imp 3391 89
imp 3392 89
imp 3366 3393
imp 3394 89
* 3287 112
= 1 3396
imp 1446 3397
= 1 3282
imp 1445 3399
= 1 3369
imp 1328 3401
imp 268 3402
imp 2544 3403
imp 2545 3404
imp 2557 3323
imp 268 3406
imp 2544 3407
imp 2545 3408
imp 2551 3241
imp 2544 3410
imp 2545 3411
imp 3412 2609
imp 3413 89
imp 3414 89
imp 3409 3415
imp 3416 89
imp 3417 89
imp 3405 3418
imp 3419 89
imp 3420 89
imp 3400 3421
imp 3422 89
imp 3423 89
imp 3398 3424
imp 3425 89
imp 3426 104
imp 3395 3427
imp 1953 3428
imp 2008 3429
imp 3363 3430
all 3431
all 3432
all 3433
all 3434
all 3435
all 3436
= 3369 757
* 3369 17
= 5 3439
imp 1445 3440
v n26
= 5 3442
imp 268 3443
imp 1328 3444
imp 2545 3445
imp 2544 3446
imp 2551 3370
imp 1328 3448
imp 2545 3449
imp 2544 3450
imp 3451 2571
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
imp 3456 89
imp 2543 3457
imp 3458 89
imp 3459 89
imp 3441 3460
imp 3461 89
* 3369 112
= 1 3463
imp 1446 3464
= 1 3442
imp 1328 3466
imp 268 3467
imp 2544 3468
imp 2545 3469
imp 2557 3401
imp 268 3471
imp 2544 3472
imp 2545 3473
imp 3474 2612
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
imp 3479 89
imp 2588 3480
imp 3481 89
imp 3482 89
imp 3465 3483
imp 3484 89
imp 3485 104
imp 3462 3486
imp 1953 3487
imp 2008 3488
imp 3438 3489
all 3490
all 3491
all 3492
all 3493
all 3494
all 3495
all 3496
v n27
= 5 3498
imp 268 3499
imp 1328 3500
imp 2545 3501
imp 2544 3502
imp 3503 2574
imp 3504 89
imp 3505 89
imp 2543 3506
imp 3507 89
imp 3508 89
imp 2540 3509
imp 3510 89
= 1 3498
imp 1328 3512
imp 268 3513
imp 2544 3514
imp 2545 3515
imp 3516 2615
imp 3517 89
imp 3518 89
imp 2588 3519
imp 3520 89
imp 3521 89
imp 2585 3522
imp 3523 89
imp 3524 104
imp 3511 3525
imp 1953 3526
imp 2008 3527
imp 2537 3528
all 3529
all 3530
all 3531
all 3532
all 3533
all 3534
all 3535
all 3536
spec 2637 2775 2660
spec 3537 2765 3538
spec 3497 2769 3539
spec 3437 1639 3540
spec 3362 112 3541
spec 3280 17 3542
spec 3195 5 3543
spec 3113 1 3544
spec 3027 757 3545
spec 2942 127 3546
mp 2853 3547 2660
= 169 450
imp 3549 89
all 3550
imp 3551 89
= 380 6
imp 3553 89
all 3554
imp 3555 89
imp 3556 121
spec 217 5 2660
spec 3557 51 3558
+ 1700 17
= 3560 127
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3552 3565
imp 1689 1049
imp 3566 89
imp 1695 3568
imp 3569 89
imp 3567 3570
mp 3569 2660 2660
intro 3572
intro 3573
mp 3571 2660 3574
intro 3575
dne 3576
spec 229 51 2660
mp 1695 3577 3578
mp 3552 2660 2660
intro 3580
intro 3581
mp 3566 3579 3582
intro 3583
dne 3584
mp 3552 3559 3585
mp 1899 3548 3586
spec 217 1 2660
spec 216 51 3588
mp 2740 2660 2660
intro 3590
intro 3591
mp 2742 2660 3592
intro 3593
dne 3594
mp 1695 3595 3578
mp 1753 2660 2660
intro 3597
intro 3598
mp 2738 3596 3599
intro 3600
dne 3601
mp 1753 3589 3602
mp 2128 3587 3603
= 757 902
imp 1689 3605
= 1415 450
imp 3607 89
all 3608
imp 3609 89
+ 1700 902
= 3611 935
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3610 3616
imp 3617 89
imp 1695 3618
imp 3619 89
imp 3606 3620
imp 3621 89
imp 3571 89
= 935 0
imp 3624 3197
= 219 1416
imp 3626 89
all 3627
imp 3628 89
= 7 1469
imp 3630 89
all 3631
imp 3632 89
* 1416 935
+ 3634 1
= 3635 1648
imp 3636 89
imp 3633 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3629 3642
imp 3643 89
imp 3625 3644
imp 3645 89
imp 3624 268
* 1416 112
+ 3648 1
v n14
= 3649 3650
imp 3651 89
imp 3633 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3629 3657
imp 3658 89
imp 3647 3659
imp 3660 89
imp 3624 1328
* 1416 127
+ 3663 1
= 3664 1639
imp 3665 89
imp 3633 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3629 3671
imp 3672 89
imp 3662 3673
imp 3674 89
= 169 1639
imp 3676 89
all 3677
imp 3678 89
imp 3679 1410
all 3680
all 3681
s 1390
+ 3683 1
s 1648
* 3685 5
s 3686
= 3684 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 1390
= 17 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
imp 3700 89
imp 3682 3701
imp 3702 89
imp 3703 89
imp 466 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
= 169 2769
imp 3713 89
all 3714
imp 3715 89
imp 3716 1410
all 3717
all 3718
+ 3685 1
s 3650
* 3721 5
s 3722
= 3720 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 1648
= 17 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
imp 3736 89
imp 3719 3737
imp 3738 89
imp 3739 89
imp 466 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
= 1416 0
imp 3749 1446
= 219 1469
imp 3751 89
all 3752
imp 3753 89
= 7 1390
imp 3755 89
all 3756
imp 3757 89
* 1469 359
+ 3759 1
= 3760 2769
imp 3761 89
imp 3758 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3754 3767
imp 3768 89
imp 3750 3769
imp 3770 89
imp 3749 1328
* 1469 127
+ 3773 1
= 3774 1639
imp 3775 89
imp 3758 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3754 3781
imp 3782 89
imp 3772 3783
imp 3784 89
imp 3749 3624
* 1469 1416
+ 3787 1
= 3788 3650
imp 3789 89
imp 3758 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3754 3795
imp 3796 89
imp 3786 3797
imp 3798 89
= 17 127
imp 1689 3800
= 380 450
imp 3802 89
all 3803
imp 3804 89
+ 1700 112
= 3806 359
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
imp 1695 3813
imp 3814 89
imp 3801 3815
imp 3816 89
imp 1689 2589
= 1754 1416
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 1753 3823
imp 3824 89
imp 1695 3825
imp 3826 89
imp 3818 3827
imp 3828 89
= 1 2855
imp 1446 3830
= 1 2858
imp 1328 3832
imp 269 2902
imp 268 3834
imp 2774 3835
imp 2545 3836
imp 2781 2907
imp 268 3838
imp 2774 3839
imp 2545 3840
imp 269 2912
imp 2551 3842
imp 2774 3843
imp 2545 3844
imp 2781 2917
imp 2551 3846
imp 2774 3847
imp 2545 3848
imp 3849 89
imp 3845 3850
imp 3851 89
imp 3852 89
imp 3841 3853
imp 3854 89
imp 3855 89
imp 3837 3856
imp 3857 89
imp 3858 89
imp 3833 3859
imp 3860 89
imp 3861 89
imp 3831 3862
imp 3863 89
imp 3829 3864
imp 3623 3865
imp 3817 3866
imp 3799 3867
imp 3785 3868
imp 3771 3869
imp 3748 3870
= 169 2765
imp 3872 89
all 3873
imp 3874 89
imp 3875 1410
all 3876
all 3877
+ 3721 1
s 1639
* 3880 5
s 3881
= 3879 3882
imp 3883 89
all 3884
imp 3885 89
* 1 3882
+ 3887 3650
= 17 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3886 3893
imp 3894 89
imp 3895 89
imp 3878 3896
imp 3897 89
imp 3898 89
imp 466 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
= 1469 0
imp 3908 1445
= 219 1390
imp 3910 89
all 3911
imp 3912 89
= 7 1648
imp 3914 89
all 3915
imp 3916 89
* 1390 750
+ 3918 1
= 3919 2765
imp 3920 89
imp 3917 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3913 3926
imp 3927 89
imp 3909 3928
imp 3929 89
imp 3908 1446
* 1390 359
+ 3932 1
= 3933 2769
imp 3934 89
imp 3917 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3913 3940
imp 3941 89
imp 3931 3942
imp 3943 89
imp 3908 3749
* 1390 1469
+ 3946 1
= 3947 1639
imp 3948 89
imp 3917 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3913 3954
imp 3955 89
imp 3945 3956
imp 3957 89
= 112 359
imp 1689 3959
= 1701 750
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 1699 3965
imp 3966 89
imp 1695 3967
imp 3968 89
imp 3960 3969
imp 3970 89
= 5 127
imp 1689 3972
= 3560 359
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3552 3978
imp 3979 89
imp 1695 3980
imp 3981 89
imp 3973 3982
imp 3983 89
= 1 1416
imp 1689 3985
= 1754 1469
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 1753 3991
imp 3992 89
imp 1695 3993
imp 3994 89
imp 3986 3995
imp 3996 89
* 2861 5
= 1 3998
imp 1445 3999
= 1 2947
imp 1446 4001
imp 269 2990
imp 1328 4003
imp 2545 4004
imp 2544 4005
imp 2781 2902
imp 1328 4007
imp 2545 4008
imp 2544 4009
imp 269 2907
imp 2557 4011
imp 2545 4012
imp 2544 4013
imp 2781 2912
imp 2557 4015
imp 2545 4016
imp 2544 4017
imp 4018 89
imp 4014 4019
imp 4020 89
imp 4021 89
imp 4010 4022
imp 4023 89
imp 4024 89
imp 4006 4025
imp 4026 89
imp 4027 89
imp 4002 4028
imp 4029 89
imp 4030 89
imp 4000 4031
imp 4032 89
imp 3997 4033
imp 3984 4034
imp 3971 4035
imp 3958 4036
imp 3944 4037
imp 3930 4038
imp 3907 4039
all 4040
= 169 2775
imp 4042 89
all 4043
imp 4044 89
imp 4045 1410
all 4046
all 4047
+ 3880 1
s 2769
* 4050 5
s 4051
= 4049 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 1639
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
imp 4065 89
imp 4048 4066
imp 4067 89
imp 4068 89
imp 466 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
= 1390 0
imp 4078 2663
= 219 1648
imp 4080 89
all 4081
imp 4082 89
= 7 3650
imp 4084 89
all 4085
imp 4086 89
* 1648 757
+ 4088 1
= 4089 2775
imp 4090 89
imp 4087 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4083 4096
imp 4097 89
imp 4079 4098
imp 4099 89
imp 4078 1445
* 1648 750
+ 4102 1
= 4103 2765
imp 4104 89
imp 4087 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4083 4110
imp 4111 89
imp 4101 4112
imp 4113 89
imp 4078 3908
* 1648 1390
+ 4116 1
= 4117 2769
imp 4118 89
imp 4087 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4083 4124
imp 4125 89
imp 4115 4126
imp 4127 89
= 17 750
imp 1689 4129
= 3806 757
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 3805 4135
imp 4136 89
imp 1695 4137
imp 4138 89
imp 4130 4139
imp 4140 89
= 5 359
imp 1689 4142
= 3560 750
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 3552 4148
imp 4149 89
imp 1695 4150
imp 4151 89
imp 4143 4152
imp 4153 89
= 1 1469
imp 1689 4155
= 1754 1390
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 1753 4161
imp 4162 89
imp 1695 4163
imp 4164 89
imp 4156 4165
imp 4166 89
* 2950 5
= 1 4168
imp 2663 4169
imp 1445 3073
imp 269 3075
imp 268 4172
imp 2544 4173
imp 3035 4174
imp 2781 2990
imp 268 4176
imp 2544 4177
imp 3035 4178
imp 2551 3834
imp 2544 4180
imp 3035 4181
imp 2551 3838
imp 2544 4183
imp 3035 4184
imp 4185 89
imp 4182 4186
imp 4187 89
imp 4188 89
imp 4179 4189
imp 4190 89
imp 4191 89
imp 4175 4192
imp 4193 89
imp 4194 89
imp 4171 4195
imp 4196 89
imp 4197 89
imp 4170 4198
imp 4199 89
imp 4167 4200
imp 4154 4201
imp 4141 4202
imp 4128 4203
imp 4114 4204
imp 4100 4205
imp 4077 4206
all 4207
all 4208
= 169 2861
imp 4210 89
all 4211
imp 4212 89
imp 4213 1410
all 4214
all 4215
+ 4050 1
s 2765
* 4218 5
s 4219
= 4217 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 2769
= 17 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
imp 4233 89
imp 4216 4234
imp 4235 89
imp 4236 89
imp 466 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
= 1648 0
imp 4246 2705
= 219 3650
imp 4248 89
all 4249
imp 4250 89
= 7 1639
imp 4252 89
all 4253
imp 4254 89
* 3650 902
+ 4256 1
= 4257 2861
imp 4258 89
imp 4255 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4251 4264
imp 4265 89
imp 4247 4266
imp 4267 89
imp 4246 2663
* 3650 757
+ 4270 1
= 4271 2775
imp 4272 89
imp 4255 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4251 4278
imp 4279 89
imp 4269 4280
imp 4281 89
imp 4246 1328
* 3650 127
+ 4284 1
= 4285 2765
imp 4286 89
imp 4255 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4251 4292
imp 4293 89
imp 4283 4294
imp 4295 89
= 17 757
imp 1689 4297
= 3806 902
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 3805 4303
imp 4304 89
imp 1695 4305
imp 4306 89
imp 4298 4307
imp 4308 89
imp 1689 2563
= 3560 757
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 3552 4315
imp 4316 89
imp 1695 4317
imp 4318 89
imp 4310 4319
imp 4320 89
imp 1689 311
= 1754 127
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 1753 4327
imp 4328 89
imp 1695 4329
imp 4330 89
imp 4322 4331
imp 4332 89
* 3036 5
= 1 4334
imp 2705 4335
imp 2663 3156
imp 269 3158
imp 268 4338
imp 3035 4339
imp 3121 4340
imp 2781 3075
imp 268 4342
imp 3035 4343
imp 3121 4344
imp 2551 4003
imp 3035 4346
imp 3121 4347
imp 2551 4007
imp 3035 4349
imp 3121 4350
imp 4351 89
imp 4348 4352
imp 4353 89
imp 4354 89
imp 4345 4355
imp 4356 89
imp 4357 89
imp 4341 4358
imp 4359 89
imp 4360 89
imp 4337 4361
imp 4362 89
imp 4363 89
imp 4336 4364
imp 4365 89
imp 4333 4366
imp 4321 4367
imp 4309 4368
imp 4296 4369
imp 4282 4370
imp 4268 4371
imp 4245 4372
all 4373
all 4374
all 4375
= 169 2950
imp 4377 89
all 4378
imp 4379 89
imp 4380 1410
all 4381
all 4382
+ 4218 1
s 2775
* 4385 5
s 4386
= 4384 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 2765
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 4400 89
imp 4383 4401
imp 4402 89
imp 4403 89
imp 466 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
= 3650 0
imp 4413 3197
= 219 1639
imp 4415 89
all 4416
imp 4417 89
= 7 2769
imp 4419 89
all 4420
imp 4421 89
* 1639 935
+ 4423 1
= 4424 2950
imp 4425 89
imp 4422 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4418 4431
imp 4432 89
imp 4414 4433
imp 4434 89
imp 4413 1446
* 1639 359
+ 4437 1
= 4438 2861
imp 4439 89
imp 4422 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4418 4445
imp 4446 89
imp 4436 4447
imp 4448 89
imp 4413 1328
* 1639 127
+ 4451 1
= 4452 2775
imp 4453 89
imp 4422 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4418 4459
imp 4460 89
imp 4450 4461
imp 4462 89
= 17 902
imp 1689 4464
= 3806 935
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 3805 4470
imp 4471 89
imp 1695 4472
imp 4473 89
imp 4465 4474
imp 4475 89
* 3122 5
= 1 4477
imp 3197 4478
imp 1446 3238
imp 269 3240
imp 268 4481
imp 2545 4482
imp 3203 4483
imp 2781 3158
imp 268 4485
imp 2545 4486
imp 3203 4487
imp 2551 4172
imp 2545 4489
imp 3203 4490
imp 2551 4176
imp 2545 4492
imp 3203 4493
imp 4494 89
imp 4491 4495
imp 4496 89
imp 4497 89
imp 4488 4498
imp 4499 89
imp 4500 89
imp 4484 4501
imp 4502 89
imp 4503 89
imp 4480 4504
imp 4505 89
imp 4506 89
imp 4479 4507
imp 4508 89
imp 4333 4509
imp 3984 4510
imp 4476 4511
imp 4463 4512
imp 4449 4513
imp 4435 4514
imp 4412 4515
all 4516
all 4517
all 4518
all 4519
= 169 3036
imp 4521 89
all 4522
imp 4523 89
imp 4524 1410
all 4525
all 4526
+ 4385 1
s 2861
* 4529 5
s 4530
= 4528 4531
imp 4532 89
all 4533
imp 4534 89
* 1 4531
+ 4536 2775
= 17 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4535 4542
imp 4543 89
imp 4544 89
imp 4527 4545
imp 4546 89
imp 4547 89
imp 466 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
= 1639 0
imp 4557 1445
= 219 2769
imp 4559 89
all 4560
imp 4561 89
= 7 2765
imp 4563 89
all 4564
imp 4565 89
* 2769 750
+ 4567 1
= 4568 3036
imp 4569 89
imp 4566 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4562 4575
imp 4576 89
imp 4558 4577
imp 4578 89
imp 4557 1446
* 2769 359
+ 4581 1
= 4582 2950
imp 4583 89
imp 4566 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4562 4589
imp 4590 89
imp 4580 4591
imp 4592 89
imp 4557 1328
* 2769 127
+ 4595 1
= 4596 2861
imp 4597 89
imp 4566 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4562 4603
imp 4604 89
imp 4594 4605
imp 4606 89
= 17 359
imp 1689 4608
= 3806 750
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 3805 4614
imp 4615 89
imp 1695 4616
imp 4617 89
imp 4609 4618
imp 4619 89
* 3204 5
= 1 4621
imp 1445 4622
imp 1446 3321
imp 269 3323
imp 268 4625
imp 2545 4626
imp 2544 4627
imp 2781 3240
imp 268 4629
imp 2545 4630
imp 2544 4631
imp 2551 4338
imp 2545 4633
imp 2544 4634
imp 2551 4342
imp 2545 4636
imp 2544 4637
imp 4638 89
imp 4635 4639
imp 4640 89
imp 4641 89
imp 4632 4642
imp 4643 89
imp 4644 89
imp 4628 4645
imp 4646 89
imp 4647 89
imp 4624 4648
imp 4649 89
imp 4650 89
imp 4623 4651
imp 4652 89
imp 4333 4653
imp 3984 4654
imp 4620 4655
imp 4607 4656
imp 4593 4657
imp 4579 4658
imp 4556 4659
all 4660
all 4661
all 4662
all 4663
all 4664
= 169 3122
imp 4666 89
all 4667
imp 4668 89
imp 4669 1410
all 4670
all 4671
+ 1478 1
s 2950
* 4674 5
s 4675
= 4673 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 935
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
imp 4689 89
imp 4672 4690
imp 4691 89
imp 4692 89
imp 466 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 2663 1445
* 757 750
+ 4703 1
= 4704 3122
imp 4705 89
imp 2672 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 2668 4711
imp 4712 89
imp 4702 4713
imp 4714 89
imp 2663 1446
* 757 359
+ 4717 1
= 4718 3036
imp 4719 89
imp 2672 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 2668 4725
imp 4726 89
imp 4716 4727
imp 4728 89
imp 2663 1328
* 757 127
+ 4731 1
= 4732 2950
imp 4733 89
imp 2672 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 2668 4739
imp 4740 89
imp 4730 4741
imp 4742 89
* 3287 5
= 1 4744
imp 1445 4745
imp 1446 3399
imp 269 3401
imp 268 4748
imp 2545 4749
imp 2544 4750
imp 2781 3323
imp 268 4752
imp 2545 4753
imp 2544 4754
imp 2551 4481
imp 2545 4756
imp 2544 4757
imp 2551 4485
imp 2545 4759
imp 2544 4760
imp 4761 89
imp 4758 4762
imp 4763 89
imp 4764 89
imp 4755 4765
imp 4766 89
imp 4767 89
imp 4751 4768
imp 4769 89
imp 4770 89
imp 4747 4771
imp 4772 89
imp 4773 89
imp 4746 4774
imp 4775 89
imp 4333 4776
imp 3984 4777
imp 4620 4778
imp 4743 4779
imp 4729 4780
imp 4715 4781
imp 4701 4782
all 4783
all 4784
all 4785
all 4786
all 4787
all 4788
= 4673 1419
imp 4790 89
all 4791
imp 4792 89
+ 1424 935
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 1413 4802
imp 4803 89
imp 4804 89
imp 466 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
= 4704 3204
imp 4814 89
imp 2672 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 2668 4820
imp 4821 89
imp 4702 4822
imp 4823 89
= 4718 3122
imp 4825 89
imp 2672 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 2668 4831
imp 4832 89
imp 4716 4833
imp 4834 89
= 4732 3036
imp 4836 89
imp 2672 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 2668 4842
imp 4843 89
imp 4730 4844
imp 4845 89
* 3369 5
= 1 4847
imp 1445 4848
= 1 3364
imp 1446 4850
imp 269 3466
imp 268 4852
imp 2545 4853
imp 2544 4854
imp 2781 3401
imp 268 4856
imp 2545 4857
imp 2544 4858
imp 2551 4625
imp 2545 4860
imp 2544 4861
imp 2551 4629
imp 2545 4863
imp 2544 4864
imp 4865 89
imp 4862 4866
imp 4867 89
imp 4868 89
imp 4859 4869
imp 4870 89
imp 4871 89
imp 4855 4872
imp 4873 89
imp 4874 89
imp 4851 4875
imp 4876 89
imp 4877 89
imp 4849 4878
imp 4879 89
imp 4333 4880
imp 3984 4881
imp 4620 4882
imp 4846 4883
imp 4835 4884
imp 4824 4885
imp 4813 4886
all 4887
all 4888
all 4889
all 4890
all 4891
all 4892
all 4893
spec 4894 1416 2660
spec 4789 935 4895
spec 4665 112 4896
spec 4520 17 4897
spec 4376 902 4898
spec 4209 5 4899
spec 4041 1 4900
spec 3871 757 4901
mp 3712 4902 2660
mp 3675 4903 2660
mp 3661 4904 2660
mp 3646 4905 2660
mp 3623 4906 2660
mp 2743 4907 2660
mp 3622 4908 2660
mp 2852 3604 4909
= 127 359
imp 1689 4911
= 1589 450
imp 4913 89
all 4914
imp 4915 89
+ 1700 359
= 4917 750
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4916 4922
imp 4923 89
imp 1695 4924
imp 4925 89
imp 4912 4926
imp 4927 89
imp 3624 1445
* 1416 750
+ 4930 1
= 4931 1390
imp 4932 89
imp 3633 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 3629 4938
imp 4939 89
imp 4929 4940
imp 4941 89
imp 3749 2663
* 1469 757
+ 4944 1
= 4945 1648
imp 4946 89
imp 3758 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 3754 4952
imp 4953 89
imp 4943 4954
imp 4955 89
imp 1689 2604
= 1754 757
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 1753 4962
imp 4963 89
imp 1695 4964
imp 4965 89
imp 4957 4966
imp 4967 89
imp 4968 2936
imp 3817 4969
imp 3623 4970
imp 4956 4971
imp 3771 4972
imp 3785 4973
imp 3748 4974
imp 3908 2705
* 1390 902
+ 4977 1
= 4978 3650
imp 4979 89
imp 3917 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 3913 4985
imp 4986 89
imp 4976 4987
imp 4988 89
imp 1689 2599
= 1754 902
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 1753 4995
imp 4996 89
imp 1695 4997
imp 4998 89
imp 4990 4999
imp 5000 89
imp 1446 3999
imp 268 4003
imp 2544 5003
imp 2545 5004
imp 268 4007
imp 2544 5006
imp 2545 5007
imp 2551 4011
imp 2544 5009
imp 2545 5010
imp 2551 4015
imp 2544 5012
imp 2545 5013
imp 5014 89
imp 5011 5015
imp 5016 89
imp 5017 89
imp 5008 5018
imp 5019 89
imp 5020 89
imp 5005 5021
imp 5022 89
imp 5023 89
imp 2989 5024
imp 5025 89
imp 5026 89
imp 5002 5027
imp 5028 89
imp 5001 5029
imp 4154 5030
imp 3817 5031
imp 4989 5032
imp 3930 5033
imp 3944 5034
imp 3907 5035
all 5036
imp 4078 3197
* 1648 935
+ 5039 1
= 5040 1639
imp 5041 89
imp 4087 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 4083 5047
imp 5048 89
imp 5038 5049
imp 5050 89
imp 1689 2594
= 1754 935
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 1753 5057
imp 5058 89
imp 1695 5059
imp 5060 89
imp 5052 5061
imp 5062 89
imp 1445 4169
imp 3035 4173
imp 2544 5065
imp 3035 4177
imp 2544 5067
imp 3035 4180
imp 2544 5069
imp 3035 4183
imp 2544 5071
imp 5072 89
imp 5070 5073
imp 5074 89
imp 5075 89
imp 5068 5076
imp 5077 89
imp 5078 89
imp 5066 5079
imp 5080 89
imp 5081 89
imp 3074 5082
imp 5083 89
imp 5084 89
imp 5064 5085
imp 5086 89
imp 5063 5087
imp 4321 5088
imp 4620 5089
imp 5051 5090
imp 4100 5091
imp 4114 5092
imp 4077 5093
all 5094
all 5095
= 4285 2769
imp 5097 89
imp 4255 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 4251 5103
imp 5104 89
imp 4283 5105
imp 5106 89
imp 1689 2558
= 3560 902
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 3552 5113
imp 5114 89
imp 1695 5115
imp 5116 89
imp 5108 5117
imp 5118 89
imp 2663 4335
imp 3121 4339
imp 3035 5121
imp 3121 4343
imp 3035 5123
imp 3121 4346
imp 3035 5125
imp 3121 4349
imp 3035 5127
imp 5128 89
imp 5126 5129
imp 5130 89
imp 5131 89
imp 5124 5132
imp 5133 89
imp 5134 89
imp 5122 5135
imp 5136 89
imp 5137 89
imp 3157 5138
imp 5139 89
imp 5140 89
imp 5120 5141
imp 5142 89
imp 4333 5143
imp 5119 5144
imp 4141 5145
imp 5107 5146
imp 4268 5147
imp 4282 5148
imp 4245 5149
all 5150
all 5151
all 5152
imp 4413 2705
* 1639 902
+ 5155 1
= 5156 2861
imp 5157 89
imp 4422 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 4418 5163
imp 5164 89
imp 5154 5165
imp 5166 89
= 4438 2950
imp 5168 89
imp 4422 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 4418 5174
imp 5175 89
imp 4436 5176
imp 5177 89
= 4452 2765
imp 5179 89
imp 4422 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 4418 5185
imp 5186 89
imp 4450 5187
imp 5188 89
imp 2705 4478
imp 3121 4483
imp 3121 4487
imp 3121 4490
imp 3121 4493
imp 5194 89
imp 5193 5195
imp 5196 89
imp 5197 89
imp 5192 5198
imp 5199 89
imp 5200 89
imp 5191 5201
imp 5202 89
imp 5203 89
imp 4480 5204
imp 5205 89
imp 5206 89
imp 5190 5207
imp 5208 89
imp 4333 5209
imp 3984 5210
imp 4309 5211
imp 5189 5212
imp 5178 5213
imp 5167 5214
imp 4412 5215
all 5216
all 5217
all 5218
all 5219
= 4568 2950
imp 5221 89
imp 4566 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 4562 5227
imp 5228 89
imp 4558 5229
imp 5230 89
= 4582 3036
imp 5232 89
imp 4566 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 4562 5238
imp 5239 89
imp 4580 5240
imp 5241 89
= 4596 2775
imp 5243 89
imp 4566 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 4562 5249
imp 5250 89
imp 4594 5251
imp 5252 89
imp 5253 4656
imp 5242 5254
imp 5231 5255
imp 4556 5256
all 5257
all 5258
all 5259
all 5260
all 5261
= 4704 3036
imp 5263 89
imp 2672 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 2668 5269
imp 5270 89
imp 4702 5271
imp 5272 89
= 4732 2861
imp 5274 89
imp 2672 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 2668 5280
imp 5281 89
imp 4730 5282
imp 5283 89
imp 5284 4779
imp 4835 5285
imp 5273 5286
imp 4701 5287
all 5288
all 5289
all 5290
all 5291
all 5292
all 5293
= 4718 3204
imp 5295 89
imp 2672 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 2668 5301
imp 5302 89
imp 4716 5303
imp 5304 89
imp 4743 4883
imp 5305 5306
imp 4715 5307
imp 4813 5308
all 5309
all 5310
all 5311
all 5312
all 5313
all 5314
all 5315
spec 5316 1416 2660
spec 5294 935 5317
spec 5262 17 5318
spec 5220 112 5319
spec 5153 359 5320
spec 5096 1 5321
spec 5037 5 5322
spec 4975 127 5323
mp 3712 5324 2660
mp 3661 5325 2660
mp 3675 5326 2660
imp 191 2663
+ 970 1
= 5329 1648
imp 5330 89
imp 336 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 223 5336
imp 5337 89
imp 5328 5338
imp 5339 89
= 4673 3687
imp 5341 89
all 5342
imp 5343 89
+ 3692 935
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 5352 89
imp 3682 5353
imp 5354 89
imp 5355 89
imp 466 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
+ 1417 1
= 5365 3723
imp 5366 89
all 5367
imp 5368 89
+ 3728 1416
= 17 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 5377 89
imp 3719 5378
imp 5379 89
imp 5380 89
imp 466 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
= 380 3723
imp 5390 89
all 5391
imp 5392 89
+ 3728 112
= 17 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 89
imp 3719 5402
imp 5403 89
imp 5404 89
imp 466 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
= 757 1
imp 5413 5414
imp 5389 5415
= 358 3882
imp 5417 89
all 5418
imp 5419 89
+ 3887 127
= 17 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5420 5426
imp 5427 89
imp 5428 89
imp 3878 5429
imp 5430 89
imp 5431 89
imp 466 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
= 380 3882
imp 5441 89
all 5442
imp 5443 89
+ 3887 112
= 17 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5452 89
imp 3878 5453
imp 5454 89
imp 5455 89
imp 466 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 104
imp 5440 5465
all 5466
imp 1162 1410
all 5468
all 5469
imp 5470 1233
imp 5471 89
imp 5472 89
imp 466 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5470 1197
imp 5482 89
imp 5483 89
imp 466 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 104
imp 5481 5493
all 5494
all 5495
spec 1249 450 2660
spec 5496 1416 5497
spec 5467 750 5498
spec 5416 935 5499
mp 5364 5500 2660
mp 3712 5501 2660
subst 5340 750 935 5502 2660
mp 4942 5327 5503
mp 2743 5504 2660
mp 3623 5505 2660
mp 4928 5506 2660
mp 2811 4910 5507
mp 2764 2660 5508
intro 5509
gen 5510
mp 2745 2762 5511
intro 5512
dne 5513
mp 2763 2660 5514
intro 5515
gen 5516
mp 2745 2762 5517
intro 5518
dne 5519
mp 2731 2660 5520
intro 5521
gen 5522
mp 2729 2730 5523
intro 5524
dne 5525
mp 2704 2660 5526
intro 5527
gen 5528
mp 2687 2703 5529
intro 5530
dne 5531
intro 5532
intro 5533
intro 5534
intro 5535
intro 5536
intro 5537
gen 5538
gen 5539
gen 5540
gen 5541
gen 5542
gen 5543
gen 5544
mp 1850 2662 5545
intro 5546
intro 5547
intro 5548
gen 5549
gen 5550
gen 5551
gen 5552
gen 5553
gen 5554
gen 5555
gen 5556
intro 5557
mp 2620 2660 2660
intro 5559
intro 5560
mp 2622 2660 5561
intro 5562
dne 5563
mp 2617 2660 2660
intro 5565
intro 5566
mp 2619 5564 5567
intro 5568
dne 5569
mp 2614 2660 2660
intro 5571
intro 5572
mp 2616 5570 5573
intro 5574
dne 5575
mp 2611 2660 2660
intro 5577
intro 5578
mp 2613 5576 5579
intro 5580
dne 5581
mp 2608 2660 2660
intro 5583
intro 5584
mp 2610 5582 5585
intro 5586
dne 5587
mp 2545 5588 2660
mp 2544 5589 2660
mp 2551 5590 2660
mp 2557 5591 2660
refl 1
law 5593
subst 1748 1 750 5592 5594
refl 750
law 5596
subst 5414 750 1 5595 5597
mp 2579 2660 2660
intro 5599
intro 5600
mp 2581 2660 5601
intro 5602
dne 5603
mp 2576 2660 2660
intro 5605
intro 5606
mp 2578 5604 5607
intro 5608
dne 5609
mp 2573 2660 2660
intro 5611
intro 5612
mp 2575 5610 5613
intro 5614
dne 5615
mp 2570 2660 2660
intro 5617
intro 5618
mp 2572 5616 5619
intro 5620
dne 5621
mp 2567 2660 2660
intro 5623
intro 5624
mp 2569 5622 5625
intro 5626
dne 5627
mp 2544 5628 2660
mp 2545 5629 2660
mp 2557 5630 2660
mp 2551 5631 2660
subst 402 750 1 5598 5632
intro 5633
imp 614 1766
imp 848 5635
spec 214 17 2660
spec 5636 51 5637
mp 1953 5638 2660
= 0 17
imp 5640 89
= 2 112
imp 5642 89
all 5643
imp 5644 89
imp 2531 89
imp 5646 223
imp 97 5647
spec 210 0 2660
spec 5648 17 5649
spec 97 17 2660
mp 5645 5650 5651
refl 0
law 5653
subst 191 0 17 2660 5654
mp 268 2660 5655
intro 5656
mp 5641 5652 5657
mp 274 5639 5658
mp 2551 5634 5659
mp 104 2660 5660
intro 5661
mp 2598 2660 2660
intro 5663
intro 5664
mp 2613 5576 5665
intro 5666
dne 5667
mp 2545 5668 2660
mp 2544 5669 2660
mp 268 5670 2660
mp 2557 5671 2660
subst 1748 1 902 5672 5594
refl 902
law 5674
subst 2589 902 757 2660 5675
subst 2937 902 1 5673 5676
mp 2562 2660 2660
intro 5678
intro 5679
mp 2569 5622 5680
intro 5681
dne 5682
mp 2544 5683 2660
mp 2545 5684 2660
mp 2557 5685 2660
mp 268 5686 2660
subst 402 757 1 5677 5687
mp 104 2660 5688
intro 5689
mp 2773 5662 5690
intro 5691
dne 5692
intro 5693
= 2244 5
imp 5695 89
all 5696
imp 5697 89
= 127 1
imp 2296 5699
imp 5698 5700
spec 214 112 2660
spec 5701 51 5702
mp 2008 5703 2660
= 0 112
imp 5705 89
= 2 127
imp 5707 89
all 5708
imp 5709 89
spec 5648 112 5649
spec 97 112 2660
mp 5710 5711 5712
subst 191 0 112 2660 5654
mp 1328 2660 5714
intro 5715
mp 5706 5713 5716
mp 610 5704 5717
mp 2557 5694 5718
mp 104 2660 5719
intro 5720
= 935 1
mp 2603 2660 2660
intro 5723
intro 5724
mp 2610 5582 5725
intro 5726
dne 5727
mp 2545 5728 2660
mp 2544 5729 2660
mp 2551 5730 2660
mp 1328 5731 2660
subst 1748 1 757 5732 5594
subst 5722 757 1 5733 2660
mp 2556 2660 2660
intro 5735
intro 5736
mp 2572 5616 5737
intro 5738
dne 5739
mp 2544 5740 2660
mp 2545 5741 2660
mp 1328 5742 2660
mp 2551 5743 2660
subst 402 902 1 5734 5744
intro 5745
mp 2551 5746 5659
mp 104 2660 5747
intro 5748
= 1416 1
mp 2593 2660 2660
intro 5751
intro 5752
mp 2616 5570 5753
intro 5754
dne 5755
mp 2545 5756 2660
mp 2544 5757 2660
mp 268 5758 2660
mp 1328 5759 2660
subst 1748 1 935 5760 5594
refl 935
law 5762
subst 5750 935 1 5761 5763
mp 2550 2660 2660
intro 5765
intro 5766
mp 2575 5610 5767
intro 5768
dne 5769
mp 2544 5770 2660
mp 2545 5771 2660
mp 1328 5772 2660
mp 268 5773 2660
subst 402 935 1 5764 5774
mp 104 2660 5775
intro 5776
mp 2773 5749 5777
intro 5778
dne 5779
mp 104 2660 5780
intro 5781
mp 2774 5721 5782
intro 5783
dne 5784
mp 104 2660 5785
intro 5786
* 902 127
= 5788 1
mp 2585 2660 2660
intro 5790
intro 5791
mp 2622 2660 5792
intro 5793
dne 5794
mp 1446 5795 2660
subst 1748 1 2583 5796 5594
* 1 127
* 935 127
= 5798 5799
refl 757
law 5801
subst 2594 757 902 5676 5802
refl 2583
law 5804
subst 5800 902 757 5803 5805
subst 5789 2583 1 5797 5806
mp 2543 2660 2660
intro 5808
intro 5809
mp 2578 5604 5810
intro 5811
dne 5812
mp 1446 5813 2660
subst 402 2541 1 5807 5814
mp 104 2660 5815
intro 5816
mp 2545 5787 5817
intro 5818
dne 5819
mp 104 2660 5820
intro 5821
* 935 112
= 5823 1
mp 2588 2660 2660
intro 5825
intro 5826
mp 2619 5564 5827
intro 5828
dne 5829
mp 1445 5830 2660
subst 1748 1 2586 5831 5594
= 1209 2583
refl 2586
law 5834
subst 5833 757 902 5676 5835
subst 5824 2586 1 5832 5836
mp 2540 2660 2660
intro 5838
intro 5839
mp 2581 2660 5840
intro 5841
dne 5842
mp 1445 5843 2660
subst 402 2538 1 5837 5844
mp 104 2660 5845
intro 5846
mp 2544 5822 5847
intro 5848
dne 5849
intro 5850
intro 5851
intro 5852
intro 5853
intro 5854
gen 5855
gen 5856
gen 5857
gen 5858
gen 5859
gen 5860
gen 5861
gen 5862
gen 5863
gen 5864
mp 2638 5558 5865
intro 5866
imp 336 2535
all 5868
all 5869
= 7 6
imp 5871 89
all 5872
imp 5873 89
= 7 168
imp 5875 89
all 5876
imp 5877 89
imp 5878 2535
spec 5869 193 2660
spec 5879 1 5880
spec 92 193 2660
mp 5874 5881 5882
gen 5883
intro 5884
all 5879
imp 5869 5886
all 5887
= 7 0
imp 5889 89
all 5890
imp 5891 89
imp 5892 2535
all 5893
ind 5869
spec 181 1 2660
imp 97 186
imp 470 5897
= 380 5
imp 5899 89
all 5900
imp 5901 89
imp 108 5902
imp 2321 5903
all 5904
spec 125 193 2660
spec 5905 0 5906
spec 5898 1 5907
mp 5892 5908 2660
spec 97 1 2660
mp 97 5909 5910
mp 180 5896 5911
intro 5912
dne 5913
intro 5914
gen 5915
mp 5894 5895 5916
imp 1689 191
+ 1868 1
= 5919 112
imp 5920 89
imp 1753 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 1695 5926
imp 5927 89
imp 5918 5928
imp 5929 89
imp 5930 89
all 5931
= 254 127
imp 5933 89
imp 253 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 301 5939
imp 5940 89
imp 297 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
spec 309 5 2660
spec 5946 450 5947
= 112 17
= 1 127
imp 1689 5950
= 1754 359
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 1753 5956
imp 5957 89
imp 1695 5958
imp 5959 89
imp 5951 5960
imp 5961 89
imp 5962 89
all 5963
= 1 359
imp 269 5965
= 337 750
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 336 5971
imp 5972 89
imp 301 5973
imp 5974 89
imp 5966 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
spec 352 112 2660
spec 5980 450 5981
= 127 112
= 359 127
= 750 1
* 450 112
+ 5986 5
* 450 127
+ 5988 17
= 5989 1
* 450 17
+ 5991 1
imp 1689 268
+ 5986 1
= 5994 359
imp 5995 89
imp 1753 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 1695 6001
imp 6002 89
imp 5993 6003
imp 6004 89
imp 1689 1328
+ 5988 1
= 6007 750
imp 6008 89
imp 1753 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 1695 6014
imp 6015 89
imp 6006 6016
imp 6017 89
imp 1689 5965
= 1754 750
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 1753 6024
imp 6025 89
imp 1695 6026
imp 6027 89
imp 6019 6028
imp 6029 89
imp 6030 5995
imp 6018 6031
imp 1689 269
= 5992 757
imp 6034 89
imp 1753 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 1695 6040
imp 6041 89
imp 6033 6042
imp 6043 89
= 5919 750
imp 4968 6045
imp 6044 6046
all 6047
imp 268 2599
= 314 902
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 253 6054
imp 6055 89
imp 274 6056
imp 6057 89
imp 6049 6058
imp 6059 89
= 254 757
imp 6060 6061
imp 1838 6062
all 6063
all 6064
spec 425 127 2660
spec 6065 450 6066
spec 6048 17 6067
spec 6032 1 6068
mp 6005 6069 2660
mp 5962 6070 2660
= 3560 5987
= 1457 1469
imp 6073 89
imp 1455 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 1451 6079
imp 6080 89
imp 1447 6081
imp 6082 89
= 280 1416
imp 6084 89
imp 278 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 274 6090
imp 6091 89
imp 270 6092
imp 6093 89
imp 6094 1767
imp 1827 6095
imp 1712 6096
imp 6083 6097
imp 1803 6098
all 6099
all 6100
all 6101
all 6102
all 6103
all 6104
all 6105
= 1457 1390
imp 6107 89
imp 1455 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 1451 6113
imp 6114 89
imp 1447 6115
imp 6116 89
imp 6117 1841
imp 1803 6118
all 6119
all 6120
all 6121
all 6122
all 6123
all 6124
all 6125
imp 6126 5699
= 358 750
imp 6128 89
all 6129
imp 6130 89
imp 1455 2535
spec 6132 112 2660
all 6009
imp 6134 89
= 358 5988
imp 6136 89
all 6137
imp 6138 89
* 450 359
= 1589 6140
imp 6141 89
all 6142
imp 6143 89
+ 6140 1
= 6145 5
imp 6146 89
all 6147
imp 6148 89
= 1589 5
imp 6150 89
all 6151
imp 6152 89
imp 6149 6153
imp 6144 6154
= 1477 17
imp 6156 89
all 6157
imp 6158 89
= 1477 5
imp 6160 89
all 6161
imp 6162 89
imp 108 6163
imp 6159 6164
all 6165
spec 125 231 2660
spec 6166 5986 6167
spec 6155 359 6168
* 51 127
s 6170
+ 6171 1
= 6172 5988
imp 6173 89
all 6174
imp 6175 89
= 358 6171
imp 6177 89
all 6178
imp 6179 89
* 51 359
s 6181
= 1589 6182
imp 6183 89
all 6184
imp 6185 89
+ 6182 1
= 6187 5
imp 6188 89
all 6189
imp 6190 89
imp 6191 6153
imp 6186 6192
* 51 112
s 6194
spec 6166 6195 6167
spec 6193 5986 6196
= 231 6195
= 357 1
imp 6199 6153
spec 110 231 2660
spec 6200 6195 6201
+ 51 112
= 1 6171
= 6171 1
+ 112 51
+ 1 127
= 128 6207
spec 15 112 2660
spec 6208 51 6209
+ 127 51
= 1 6211
= 6211 1
+ 112 0
s 6214
+ 127 0
s 6216
= 6217 193
add0 112
law 6219
refl 6215
law 6221
subst 6218 6214 112 6220 6222
addS 112 0
law 6224
subst 6213 6215 231 6223 6225
refl 6206
law 6227
subst 6212 6206 231 6226 6228
= 6171 193
spec 56 112 2660
refl 6195
law 6232
subst 6230 6194 112 6231 6233
subst 6205 231 6206 6229 6234
subst 6205 6206 6203 6210 6235
subst 6204 6195 6203 6236 6233
subst 6199 6206 6203 6210 6229
subst 6199 6203 6195 6237 6238
mp 6198 6202 6239
mp 6180 6197 6240
= 6007 5988
imp 6242 89
all 6243
imp 6244 89
= 6187 6140
imp 6246 89
all 6247
imp 6248 89
imp 6149 6191
imp 6249 6250
* 51 750
s 6252
+ 6253 1
= 6254 17
imp 6255 89
all 6256
imp 6257 89
= 6254 5
imp 6259 89
all 6260
imp 6261 89
imp 108 6262
imp 6258 6263
all 6264
spec 125 6195 2660
spec 6265 5986 6266
spec 6251 5986 6267
= 128 127
imp 6269 89
all 6270
imp 6271 89
= 6187 1868
imp 6273 89
all 6274
imp 6275 89
imp 5698 6276
imp 2230 6277
imp 2417 6278
* 51 17
s 6280
+ 6281 1
= 6282 1868
imp 6283 89
all 6284
imp 6285 89
imp 108 6286
imp 301 6287
imp 2417 6288
all 6289
= 6282 148
imp 6291 89
all 6292
imp 6293 89
imp 108 6294
imp 301 6295
imp 1949 6296
all 6297
all 6298
spec 442 51 2660
spec 6299 450 6300
spec 6290 112 6301
spec 6279 112 6302
spec 92 450 2660
mp 2417 6303 6304
mp 610 6305 5717
spec 92 112 2660
mp 6272 6306 6307
mp 6176 6268 6308
= 5986 5986
= 5988 1
imp 6311 6149
spec 110 5986 2660
spec 6312 5986 6313
refl 5986
law 6315
mp 6310 6314 6316
mp 6245 6309 6317
mp 6176 6241 6318
mp 6139 6169 6319
= 5919 757
imp 6321 89
imp 1753 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 1695 6327
imp 6328 89
imp 5918 6329
imp 6330 89
all 6322
imp 6332 89
imp 6331 6333
= 254 902
imp 6335 89
imp 253 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 301 6341
imp 6342 89
imp 297 6343
imp 6344 89
all 6336
imp 6346 89
imp 6345 6347
all 6348
spec 448 359 2660
spec 6349 450 6350
spec 6334 112 6351
mp 6018 6352 2660
mp 6135 6320 6353
mp 6131 2660 6354
intro 6355
refl 112
law 6357
subst 5950 112 0 2660 6358
= 0 359
imp 6360 89
= 2 750
imp 6362 89
all 6363
imp 6364 89
spec 5648 359 5649
spec 97 359 2660
mp 6365 6366 6367
subst 191 0 359 2660 5654
mp 1445 2660 6369
intro 6370
mp 6361 6368 6371
subst 1455 0 112 6359 6372
mp 6131 2660 6373
intro 6374
mp 2774 6356 6375
intro 6376
dne 6377
mp 6131 6133 6378
spec 6127 17 6379
+ 51 1469
= 169 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 1410
all 6386
all 6387
+ 51 935
s 6389
* 6390 5
s 6391
= 1415 6392
imp 6393 89
all 6394
imp 6395 89
* 1 6392
+ 6397 902
= 17 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6396 6403
imp 6404 89
imp 6405 89
imp 6388 6406
imp 6407 89
imp 6408 89
imp 466 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
= 1589 6392
imp 6418 89
all 6419
imp 6420 89
+ 6397 359
= 17 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6421 6427
imp 6428 89
imp 6429 89
imp 6388 6430
imp 6431 89
imp 6432 89
imp 466 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 1768
imp 1712 6442
imp 1688 6443
imp 6417 6444
all 6445
all 6446
all 6447
all 6448
all 6449
all 6450
all 6451
imp 1864 1410
all 6453
all 6454
s 450
+ 6456 1
= 6457 1869
imp 6458 89
all 6459
imp 6460 89
+ 1874 450
= 17 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6461 6467
imp 6468 89
imp 6469 89
imp 6455 6470
imp 6471 89
imp 6472 89
imp 466 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 1689 1446
= 6145 757
imp 6483 89
imp 1753 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 1695 6489
imp 6490 89
imp 6482 6491
imp 6492 89
imp 6045 89
imp 1753 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 1695 6499
imp 6500 89
imp 5918 6501
imp 6502 89
= 1457 3650
imp 6504 89
imp 1455 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 1451 6510
imp 6511 89
imp 1447 6512
imp 6513 89
= 280 1648
imp 6515 89
imp 278 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 274 6521
imp 6522 89
imp 270 6523
imp 6524 89
imp 6525 1767
imp 6441 6526
imp 1712 6527
imp 6514 6528
imp 6417 6529
all 6530
all 6531
all 6532
all 6533
all 6534
all 6535
all 6536
imp 6537 6126
imp 6503 6538
imp 6493 6539
imp 6481 6540
= 5992 902
imp 6542 89
imp 1753 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 1695 6548
imp 6549 89
imp 6033 6550
imp 6551 89
= 1457 1639
imp 6553 89
imp 1455 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 1451 6559
imp 6560 89
imp 1447 6561
imp 6562 89
= 280 3650
imp 6564 89
imp 278 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 274 6570
imp 6571 89
imp 270 6572
imp 6573 89
imp 6574 1767
imp 6441 6575
imp 1712 6576
imp 6563 6577
imp 6417 6578
all 6579
all 6580
all 6581
all 6582
all 6583
all 6584
all 6585
imp 6586 1850
imp 6331 6587
imp 6552 6588
imp 6481 6589
all 6590
= 1589 1869
imp 6592 89
all 6593
imp 6594 89
+ 1874 359
= 17 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
imp 6603 89
imp 6455 6604
imp 6605 89
imp 6606 89
imp 466 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
= 280 935
imp 6616 89
imp 278 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 274 6622
imp 6623 89
imp 270 6624
imp 6625 89
= 1070 902
imp 6627 89
imp 278 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 274 6633
imp 6634 89
imp 1069 6635
imp 6636 89
= 1457 2769
imp 6638 89
imp 1455 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 1451 6644
imp 6645 89
imp 1447 6646
imp 6647 89
= 280 1639
imp 6649 89
imp 278 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 274 6655
imp 6656 89
imp 270 6657
imp 6658 89
imp 6659 1767
imp 6441 6660
imp 1712 6661
imp 6648 6662
imp 6417 6663
all 6664
all 6665
all 6666
all 6667
all 6668
all 6669
all 6670
imp 6671 1850
imp 6637 6672
imp 6626 6673
imp 6615 6674
all 6675
all 6676
= 1070 935
imp 6678 89
imp 278 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 274 6684
imp 6685 89
imp 1069 6686
imp 6687 89
= 1457 2765
imp 6689 89
imp 1455 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 1451 6695
imp 6696 89
imp 1447 6697
imp 6698 89
= 280 2769
imp 6700 89
imp 278 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 274 6706
imp 6707 89
imp 270 6708
imp 6709 89
imp 6710 1767
imp 1736 6711
imp 1712 6712
imp 6699 6713
imp 1677 6714
all 6715
all 6716
all 6717
all 6718
all 6719
all 6720
all 6721
imp 6722 1850
imp 6688 6723
imp 6094 6724
imp 1616 6725
all 6726
all 6727
all 6728
= 280 1469
imp 6730 89
imp 278 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 274 6736
imp 6737 89
imp 270 6738
imp 6739 89
= 1457 2775
imp 6741 89
imp 1455 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 1451 6747
imp 6748 89
imp 1447 6749
imp 6750 89
imp 6751 1770
imp 1677 6752
all 6753
all 6754
all 6755
all 6756
all 6757
all 6758
all 6759
imp 6760 1850
imp 1638 6761
imp 6740 6762
imp 1616 6763
all 6764
all 6765
all 6766
all 6767
spec 1859 359 2660
spec 6768 127 6769
spec 6729 51 6770
spec 6677 450 6771
spec 6591 112 6772
spec 6541 17 6773
spec 1894 450 2660
mp 6481 6774 6775
mp 6018 6776 2660
mp 6005 6777 2660
imp 1827 6526
imp 1712 6779
imp 6514 6780
imp 1803 6781
all 6782
all 6783
all 6784
all 6785
all 6786
all 6787
spec 6788 219 2660
gen 6789
mp 6452 6778 6790
mp 6106 6380 6791
subst 5950 112 17 6792 6358
= 5994 5987
= 51 0
imp 6795 1446
= 219 51
imp 6797 89
all 6798
imp 6799 89
= 7 51
imp 6801 89
all 6802
imp 6803 89
+ 6181 1
= 6805 359
imp 6806 89
imp 6804 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6800 6812
imp 6813 89
imp 6796 6814
imp 6815 89
imp 470 1410
all 6817
all 6818
imp 6819 509
imp 6820 89
imp 6821 89
imp 466 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6795 1445
+ 6252 1
= 6832 750
imp 6833 89
imp 6804 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6800 6839
imp 6840 89
imp 6831 6841
imp 6842 89
imp 6795 2663
* 51 757
+ 6845 1
= 6846 757
imp 6847 89
imp 6804 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6800 6853
imp 6854 89
imp 6844 6855
imp 6856 89
imp 6030 402
imp 6843 6858
imp 6830 6859
imp 4141 6860
imp 6857 6861
imp 6830 6862
imp 6795 2705
* 51 902
+ 6865 1
= 6866 902
imp 6867 89
imp 6804 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6800 6873
imp 6874 89
imp 6864 6875
imp 6876 89
= 112 757
imp 1689 6878
= 1701 902
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 1699 6884
imp 6885 89
imp 1695 6886
imp 6887 89
imp 6879 6888
imp 6889 89
imp 6795 269
+ 6280 1
= 6892 757
imp 6893 89
imp 6804 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6800 6899
imp 6900 89
imp 6891 6901
imp 6902 89
imp 6903 1767
imp 6830 6904
imp 6890 6905
imp 6877 6906
imp 6830 6907
all 6908
imp 6795 3197
* 51 935
+ 6911 1
= 6912 935
imp 6913 89
imp 6804 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6800 6919
imp 6920 89
imp 6910 6921
imp 6922 89
= 127 902
imp 1689 6924
= 4917 935
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 4916 6930
imp 6931 89
imp 1695 6932
imp 6933 89
imp 6925 6934
imp 6935 89
= 1589 453
imp 6937 89
all 6938
imp 6939 89
+ 458 359
= 17 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
imp 6948 89
imp 6819 6949
imp 6950 89
imp 6951 89
imp 466 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 1765 5699
imp 1838 6961
imp 6960 6962
imp 6936 6963
imp 6923 6964
imp 6830 6965
all 6966
all 6967
imp 6795 3624
* 51 1416
+ 6970 1
= 6971 1416
imp 6972 89
imp 6804 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6800 6978
imp 6979 89
imp 6969 6980
imp 6981 89
= 112 935
imp 1689 6983
= 1701 1416
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 1699 6989
imp 6990 89
imp 1695 6991
imp 6992 89
imp 6984 6993
imp 6994 89
imp 6626 1767
imp 6960 6996
imp 6995 6997
imp 6982 6998
imp 6830 6999
all 7000
all 7001
all 7002
= 6805 1469
imp 7004 89
imp 6804 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 6800 7010
imp 7011 89
imp 6796 7012
imp 7013 89
imp 6960 6095
imp 1712 7015
imp 7014 7016
imp 6830 7017
all 7018
all 7019
all 7020
all 7021
= 1415 453
imp 7023 89
all 7024
imp 7025 89
+ 458 902
= 17 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7026 7032
imp 7033 89
imp 7034 89
imp 6819 7035
imp 7036 89
imp 7037 89
imp 466 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 6740 1767
imp 6960 7047
imp 1712 7048
imp 6117 7049
imp 7046 7050
all 7051
all 7052
all 7053
all 7054
all 7055
imp 1827 1768
imp 1712 7057
imp 1688 7058
imp 1803 7059
all 7060
all 7061
all 7062
all 7063
all 7064
all 7065
spec 7066 0 2660
spec 7056 51 7067
spec 7022 359 7068
spec 7003 5 7069
spec 6968 51 7070
spec 6909 127 7071
spec 6863 1 7072
spec 520 450 2660
mp 6830 7073 7074
+ 6181 0
= 7076 359
imp 7077 89
imp 6800 7078
imp 7079 89
imp 6836 6857
+ 452 1
= 7082 757
imp 7083 89
imp 6804 7084
imp 7085 89
= 6892 902
imp 7087 89
imp 6804 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 6800 7093
imp 7094 89
imp 6891 7095
imp 7096 89
imp 7086 7097
all 7098
imp 6338 6626
all 7100
all 7101
spec 295 359 2660
spec 7102 51 7103
spec 7099 359 7104
spec 7081 0 7105
spec 229 0 2660
mp 6800 2660 7107
+ 6252 0
= 7109 1
+ 359 0
add0 359
law 7112
+ 1 0
= 7109 7114
spec 56 359 2660
refl 7076
law 7117
subst 7115 6181 359 7116 7118
subst 7110 7111 359 7113 7119
mp 7077 7108 7120
intro 7121
mp 7080 7106 7122
mp 6843 7075 7123
mp 4154 7124 2660
mp 6830 7125 7074
+ 6170 0
= 7127 127
imp 7128 89
imp 6800 7129
imp 7130 89
imp 6809 6843
= 7082 750
imp 7133 89
imp 6804 7134
imp 7135 89
imp 7136 6903
all 7137
imp 6061 89
imp 253 7139
imp 7140 89
imp 7141 1838
all 7142
all 7143
spec 295 127 2660
spec 7144 51 7145
spec 7138 127 7146
spec 7132 0 7147
= 7076 1
add0 127
law 7150
= 7076 7114
spec 56 127 2660
refl 7127
law 7154
subst 7152 6170 127 7153 7155
subst 7149 6216 127 7151 7156
mp 7128 7108 7157
intro 7158
mp 7131 7148 7159
mp 6816 7126 7160
mp 5962 7161 2660
refl 5
law 7163
subst 331 5 1 7162 7164
refl 5992
law 7166
subst 6794 1 5 7165 7167
subst 6072 17 112 6793 7168
subst 5990 5992 127 6071 7169
= 1 5989
imp 4968 6008
imp 6493 7172
imp 5001 6321
imp 6552 7174
all 7175
imp 268 2594
= 314 935
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 253 7182
imp 7183 89
imp 274 7184
imp 7185 89
imp 7177 7186
imp 7187 89
imp 7188 6335
imp 6626 7189
all 7190
all 7191
spec 425 359 2660
spec 7192 450 7193
spec 7176 112 7194
spec 7173 5 7195
mp 6018 7196 2660
mp 4154 7197 2660
refl 5987
law 7199
subst 7171 5987 359 7198 7200
subst 5985 5987 127 7170 7201
mp 5984 2660 7202
intro 7203
gen 7204
mp 5964 5982 7205
intro 7206
dne 7207
mp 5983 2660 7208
intro 7209
gen 7210
mp 5964 5982 7211
intro 7212
dne 7213
mp 5949 2660 7214
intro 7215
gen 7216
mp 5932 5948 7217
intro 7218
dne 7219
mp 37 2660 7220
intro 7221
gen 7222
mp 5932 5948 7223
intro 7224
dne 7225
mp 104 2660 7226
intro 7227
spec 2532 1 2660
= 1457 902
imp 7230 89
imp 1455 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 1451 7236
imp 7237 89
imp 1447 7238
imp 7239 89
imp 1827 6996
imp 1712 7241
imp 7240 7242
imp 1803 7243
all 7244
all 7245
all 7246
all 7247
all 7248
all 7249
all 7250
subst 7251 5 0 2660 2660
mp 2530 7229 7252
subst 402 0 1 7253 2660
mp 104 2660 7254
intro 7255
mp 2408 7228 7256
intro 7257
dne 7258
intro 7259
gen 7260
intro 7261
imp 278 2535
spec 7263 1 2660
imp 121 186
imp 952 7265
spec 5905 5 5906
spec 7266 17 7267
mp 336 7268 2660
spec 3557 17 3558
mp 799 7270 2660
mp 625 7269 7271
mp 253 7264 7272
intro 7273
gen 7274
mp 5869 7262 7275
intro 7276
gen 7277
intro 7278
gen 7279
mp 5888 5917 7280
mp 5870 5885 7281
mp 2536 5867 7282
intro 7283
spec 2481 1 2660
= 169 935
imp 7286 89
all 7287
imp 7288 89
imp 7289 1410
all 7290
all 7291
s 757
* 7293 5
s 7294
= 380 7295
imp 7296 89
all 7297
imp 7298 89
* 1 7295
+ 7300 112
= 17 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7299 7306
imp 7307 89
imp 7308 89
imp 7292 7309
imp 7310 89
imp 7311 89
imp 466 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 2431 89
all 7323
imp 7324 89
spec 1047 450 2660
spec 7325 112 7326
imp 2507 89
all 7328
imp 7329 89
spec 309 0 2660
spec 7330 1 7331
imp 1765 89
all 7333
spec 352 1 2660
spec 351 450 7335
= 1754 0
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 1753 7341
imp 7342 89
imp 1695 7343
imp 7344 89
imp 5918 7345
imp 7346 89
imp 7347 191
spec 2495 450 2660
spec 7348 1 7349
imp 1689 104
= 3560 5
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 3552 7356
imp 7357 89
imp 1695 7358
imp 7359 89
imp 7351 7360
imp 7361 89
= 280 0
imp 7363 89
imp 278 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 274 7369
imp 7370 89
imp 270 7371
imp 7372 89
imp 1328 191
= 396 0
imp 7375 89
imp 394 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 610 7381
imp 7382 89
imp 7374 7383
imp 7384 89
imp 7385 191
spec 2509 17 2660
spec 7386 5 7387
mp 7373 7388 2660
subst 7362 5 0 7389 2660
mp 7347 7350 7390
= 1477 1419
imp 7392 89
all 7393
imp 7394 89
+ 1424 750
= 17 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7403 89
imp 1413 7404
imp 7405 89
imp 7406 89
imp 466 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
= 1507 0
imp 7416 89
imp 394 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 610 7422
imp 7423 89
imp 1506 7424
imp 7425 89
= 5 17
imp 1689 7427
= 3560 112
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 3552 7433
imp 7434 89
imp 1695 7435
imp 7436 89
imp 7428 7437
imp 7438 89
= 4704 935
imp 7440 89
imp 2672 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 2668 7446
imp 7447 89
imp 4702 7448
imp 7449 89
imp 6030 104
imp 7450 7451
imp 4813 7452
imp 7439 7453
imp 7426 7454
imp 7415 7455
= 169 1648
imp 7457 89
all 7458
imp 7459 89
imp 7460 1410
all 7461
all 7462
+ 7293 1
s 1469
* 7465 5
s 7466
= 7464 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 757
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
imp 7480 89
imp 7463 7481
imp 7482 89
imp 7483 89
imp 466 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 1446 1328
= 7 750
imp 7494 89
all 7495
imp 7496 89
+ 1358 1
= 7498 0
imp 7499 89
imp 7497 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 2230 7505
imp 7506 89
imp 7493 7507
imp 7508 89
= 17 112
imp 1689 7510
= 3806 127
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 3805 7516
imp 7517 89
imp 1695 7518
imp 7519 89
imp 7511 7520
imp 7521 89
= 5365 7467
imp 7523 89
all 7524
imp 7525 89
+ 7472 1416
= 17 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7526 7532
imp 7533 89
imp 7534 89
imp 7463 7535
imp 7536 89
imp 7537 89
imp 466 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 2705 269
+ 2538 1
= 7548 1416
imp 7549 89
imp 2714 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 2710 7555
imp 7556 89
imp 7547 7557
imp 7558 89
imp 1765 402
imp 7559 7560
imp 7546 7561
imp 7522 7562
imp 7509 7563
imp 7492 7564
all 7565
= 169 3650
imp 7567 89
all 7568
imp 7569 89
imp 7570 1410
all 7571
all 7572
* 3683 5
s 7574
= 1415 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 902
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
imp 7588 89
imp 7573 7589
imp 7590 89
imp 7591 89
imp 466 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
= 1589 7575
imp 7601 89
all 7602
imp 7603 89
+ 7580 359
= 17 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
imp 7573 7613
imp 7614 89
imp 7615 89
imp 466 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 7047
imp 1712 7625
imp 2521 7626
imp 7600 7627
all 7628
all 7629
= 4704 0
imp 7631 89
imp 2672 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 2668 7637
imp 7638 89
imp 4702 7639
imp 7640 89
= 1589 3687
imp 7642 89
all 7643
imp 7644 89
+ 3692 359
= 17 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 7645 7651
imp 7652 89
imp 7653 89
imp 3682 7654
imp 7655 89
imp 7656 89
imp 466 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 1768
imp 3971 7666
imp 7641 7667
imp 5364 7668
all 7669
all 7670
all 7671
imp 2705 1446
* 902 359
+ 7674 1
= 7675 0
imp 7676 89
imp 2714 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 2710 7682
imp 7683 89
imp 7673 7684
imp 7685 89
= 1589 3723
imp 7687 89
all 7688
imp 7689 89
+ 3728 359
= 17 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7690 7696
imp 7697 89
imp 7698 89
imp 3719 7699
imp 7700 89
imp 7701 89
imp 466 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 6526
imp 1712 7711
imp 7686 7712
imp 5389 7713
all 7714
all 7715
all 7716
all 7717
= 1415 3882
imp 7719 89
all 7720
imp 7721 89
+ 3887 902
= 17 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7722 7728
imp 7729 89
imp 7730 89
imp 3878 7731
imp 7732 89
imp 7733 89
imp 466 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
= 1589 3882
imp 7743 89
all 7744
imp 7745 89
+ 3887 359
= 17 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7746 7752
imp 7753 89
imp 7754 89
imp 3878 7755
imp 7756 89
imp 7757 89
imp 466 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 6575
imp 1712 7767
imp 2521 7768
imp 7742 7769
all 7770
all 7771
all 7772
all 7773
all 7774
imp 1827 6660
imp 1712 7776
imp 2521 7777
imp 1803 7778
all 7779
all 7780
all 7781
all 7782
all 7783
all 7784
spec 7785 750 2660
spec 7775 17 7786
spec 7718 5 7787
spec 7672 1 7788
spec 7630 359 7789
spec 7566 127 7790
spec 7456 112 7791
mp 1827 7792 2660
mp 7373 7793 2660
mp 1765 7794 2660
mp 1803 7795 2660
mp 7240 7796 2660
mp 1712 7797 2660
subst 1748 1 112 7798 5594
subst 5699 1 0 7391 7799
mp 1328 2660 7800
intro 7801
gen 7802
mp 7334 7336 7803
intro 7804
dne 7805
mp 268 2660 7806
intro 7807
gen 7808
mp 7329 7332 7809
intro 7810
dne 7811
mp 269 2660 7812
intro 7813
gen 7814
mp 7322 7327 7815
intro 7816
dne 7817
intro 7818
intro 7819
intro 7820
gen 7821
gen 7822
gen 7823
gen 7824
mp 2480 7285 7825
subst 1748 1 0 7826 5594
intro 7827
gen 7828
mp 2533 7284 7829
intro 7830
imp 269 1900
* 17 0
+ 7833 1
= 7834 0
imp 7835 89
imp 253 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 301 7841
imp 7842 89
imp 7832 7843
imp 7844 89
= 1070 0
imp 7846 89
imp 278 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 274 7852
imp 7853 89
imp 1069 7854
imp 7855 89
imp 7856 104
imp 7373 7857
= 147 0
imp 7859 89
imp 394 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 610 7865
imp 7866 89
imp 1329 7867
imp 7868 89
imp 7385 104
imp 7869 7870
all 7871
all 7858
all 7873
spec 1086 0 2660
spec 7874 5 7875
spec 7872 1 7876
spec 7858 0 7877
mp 2507 7878 2660
intro 5654
mp 7832 2660 7880
* 5 0
+ 7882 0
= 7883 0
imp 7884 89
imp 301 7885
imp 7886 89
spec 7839 0 2660
mp 301 2660 2660
+ 7833 0
= 7890 1
+ 0 0
add0 0
law 7893
= 7890 7114
mul0 5
law 7896
refl 7883
law 7898
subst 7895 7882 0 7897 7899
subst 7891 7892 0 7894 7900
mp 7884 7889 7901
intro 7902
mp 7887 7888 7903
intro 7904
intro 7905
mp 7842 7881 7906
intro 7907
mp 7845 7879 7908
intro 7909
gen 7910
gen 7911
mp 2510 7831 7912
intro 7913
+ 70 0
= 7915 0
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 301 7920
imp 7921 89
imp 301 7922
imp 7923 89
imp 7832 7924
imp 7925 89
= 1051 0
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 952 7931
imp 7932 89
imp 274 7933
imp 7934 89
imp 270 7935
imp 7936 89
= 314 0
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 253 7942
imp 7943 89
imp 274 7944
imp 7945 89
imp 1069 7946
imp 7947 89
imp 7948 104
imp 7937 7949
= 169 127
imp 7951 89
all 7952
imp 7953 89
* 127 1
+ 7955 17
= 7956 0
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
imp 610 7963
imp 7964 89
imp 1329 7965
imp 7966 89
+ 7955 5
= 7968 0
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 278 7973
imp 7974 89
imp 610 7975
imp 7976 89
imp 7374 7977
imp 7978 89
imp 7979 104
imp 7967 7980
all 7981
all 7950
all 7983
spec 1067 0 2660
spec 7984 5 7985
spec 7982 1 7986
spec 7950 0 7987
mp 2493 7988 2660
spec 7917 0 2660
mp 7884 7990 7901
intro 7991
mp 7919 7889 7992
intro 7993
intro 7994
mp 7923 7881 7995
intro 7996
mp 7926 7989 7997
intro 7998
gen 7999
gen 8000
mp 2496 7914 8001
intro 8002
imp 2452 89
all 8004
imp 8005 89
spec 2168 450 2660
spec 8006 1 8007
spec 7325 1 7326
= 254 359
imp 8010 89
imp 253 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 301 8016
imp 8017 89
imp 297 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
spec 309 17 2660
spec 8023 1 8024
= 0 51
imp 223 5646
spec 189 0 2660
spec 8027 51 8028
mp 6800 8029 7107
= 1477 7295
imp 8031 89
all 8032
imp 8033 89
+ 7300 750
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
imp 8042 89
imp 7292 8043
imp 8044 89
imp 8045 89
imp 466 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
= 1507 750
imp 8055 89
imp 394 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 610 8061
imp 8062 89
imp 1506 8063
imp 8064 89
imp 2743 1131
imp 8065 8066
imp 8054 8067
= 169 1416
imp 8069 89
all 8070
imp 8071 89
imp 8072 1410
all 8073
all 8074
* 1414 5
s 8076
= 7464 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 757
= 17 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
imp 8090 89
imp 8075 8091
imp 8092 89
imp 8093 89
imp 466 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 1446 269
* 359 17
+ 8104 1
= 8105 757
imp 8106 89
imp 7497 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 2230 8112
imp 8113 89
imp 8103 8114
imp 8115 89
imp 8116 2464
imp 8102 8117
all 8118
imp 1838 2464
imp 1827 8120
all 8121
all 8122
imp 2412 1328
= 8 750
imp 8125 89
all 8126
imp 8127 89
= 1477 1395
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8128 8133
imp 8134 89
imp 8135 89
imp 7320 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 2230 8141
imp 2417 8142
imp 8143 89
imp 7493 8144
imp 8145 89
imp 8146 89
imp 8124 8147
imp 8148 89
imp 1445 191
= 8 757
imp 8151 89
all 8152
imp 8153 89
= 7464 1395
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8154 8159
imp 8160 89
imp 8161 89
imp 2431 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 1451 8167
imp 2417 8168
imp 8169 89
imp 8150 8170
imp 8171 89
imp 8172 89
imp 2413 8173
imp 8174 89
imp 6626 2464
imp 1616 8176
all 8177
all 8178
all 8179
imp 8175 8180
imp 2544 8181
spec 2472 127 2660
spec 8182 112 8183
mp 2545 8184 2660
mp 8149 8185 2660
spec 8123 17 8186
spec 8119 5 8187
spec 8068 1 8188
mp 1616 8189 2660
mp 2463 8190 2660
mp 1765 8191 2660
imp 2743 191
imp 8065 8193
imp 8054 8194
imp 8116 2474
imp 8102 8196
all 8197
imp 1838 2474
imp 1827 8199
all 8200
all 8201
imp 6626 2474
imp 1616 8203
all 8204
all 8205
all 8206
spec 8207 112 2660
spec 8202 17 8208
spec 8198 5 8209
spec 8195 1 8210
mp 1616 8211 2660
mp 2463 8212 2660
mp 1765 8213 2660
subst 1748 1 0 8214 5594
subst 2531 1 51 8192 8215
mp 8026 8030 8216
mp 89 2660 8217
intro 8218
gen 8219
mp 7334 7336 8220
intro 8221
dne 8222
mp 89 2660 8223
intro 8224
gen 8225
mp 5945 8025 8226
intro 8227
dne 8228
mp 89 2660 8229
intro 8230
gen 8231
mp 7324 8009 8232
intro 8233
dne 8234
mp 89 2660 8235
intro 8236
gen 8237
mp 8005 8008 8238
intro 8239
dne 8240
intro 8241
dne 8242
intro 8243
gen 8244
mp 2482 8003 8245
intro 8246
spec 2182 1 2660
imp 552 402
imp 121 8249
spec 214 5 2660
spec 8250 51 8251
imp 1906 89
imp 2085 89
imp 8254 2128
spec 1999 51 2660
spec 8255 5 8256
= 1589 359
imp 8258 89
all 8259
imp 8260 89
spec 181 127 2660
* 112 450
+ 8263 1
= 8264 359
imp 8265 89
all 8266
imp 8267 89
= 1589 8263
imp 8269 89
all 8270
imp 8271 89
* 127 450
= 1477 8273
imp 8274 89
all 8275
imp 8276 89
+ 8273 1
= 8278 5
imp 8279 89
all 8280
imp 8281 89
imp 8282 6163
imp 8277 8283
= 7464 17
imp 8285 89
all 8286
imp 8287 89
= 7464 5
imp 8289 89
all 8290
imp 8291 89
imp 108 8292
imp 8288 8293
all 8294
* 17 450
spec 125 357 2660
spec 8295 8296 8297
spec 8284 127 8298
= 5986 1
+ 17 17
= 1 8263
= 8263 1
+ 51 51
* 17 8304
* 112 8304
= 8306 1
* 17 51
+ 8308 8308
* 112 51
+ 8310 8310
= 8311 1
+ 17 8308
+ 112 8310
= 8314 113
spec 53 17 2660
refl 8313
law 8317
subst 8315 8308 17 8316 8318
+ 1 8310
= 8311 8320
refl 8309
law 8322
subst 8321 8308 17 8316 8323
subst 8312 8313 8301 8319 8324
* 112 219
+ 8310 313
= 8326 8327
* 127 8
+ 395 7955
= 8329 8330
all 8331
spec 74 17 2660
spec 8332 51 8333
spec 8328 51 8334
subst 8307 8309 8301 8325 8335
= 8263 313
= 1 8304
= 8304 1
+ 51 0
s 8340
= 8341 193
add0 51
law 8343
refl 8341
law 8345
subst 8342 8340 51 8344 8346
addS 51 0
law 8348
subst 8339 8341 450 8347 8349
refl 8304
law 8351
subst 8338 8304 450 8350 8352
refl 8296
law 8354
subst 8337 450 8304 8353 8355
subst 8303 8305 8301 8336 8356
subst 8302 8296 8301 8357 8355
* 8304 17
* 8304 112
= 8360 1
+ 6280 6280
+ 6194 6194
= 8363 1
+ 17 6280
+ 112 6194
= 8366 113
spec 56 17 2660
refl 8365
law 8369
subst 8367 6280 17 8368 8370
+ 1 6194
= 8363 8372
refl 8362
law 8374
subst 8373 6280 17 8368 8375
subst 8364 8365 8301 8371 8376
* 8304 1
+ 55 55
= 8378 8379
+ 51 5
* 8381 1
+ 55 59
= 8382 8383
all 8384
spec 80 51 2660
spec 8385 51 8386
spec 8380 17 8387
subst 8361 8362 8301 8377 8388
= 5986 1209
refl 5991
law 8391
subst 8390 450 8304 8353 8392
subst 8300 8359 8301 8389 8393
subst 8300 8301 8296 8358 8394
= 1 5986
subst 8396 5991 8301 8394 8392
subst 8303 8301 5991 8397 8357
= 169 1414
imp 8399 89
all 8400
imp 8401 89
imp 8402 1410
all 8403
all 8404
* 359 450
s 8406
+ 8407 1
s 1001
* 8409 5
s 8410
= 8408 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 8406
= 17 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
imp 8424 89
imp 8405 8425
imp 8426 89
imp 8427 89
imp 466 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
= 358 357
imp 8437 89
all 8438
imp 8439 89
imp 2412 1446
= 380 8077
imp 8442 89
all 8443
imp 8444 89
+ 8082 112
= 17 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8445 8451
imp 8452 89
imp 8453 89
imp 8075 8454
imp 8455 89
imp 8456 89
imp 466 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 8162
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 1451 8470
imp 2417 8471
imp 8472 89
imp 1447 8473
imp 8474 89
imp 8475 89
imp 8441 8476
imp 8477 89
= 1589 360
imp 8479 89
all 8480
imp 8481 89
= 169 1478
imp 8483 89
all 8484
imp 8485 89
imp 8486 1410
all 8487
all 8488
s 7293
* 8490 5
s 8491
= 380 8492
imp 8493 89
all 8494
imp 8495 89
* 1 8492
+ 8497 112
= 17 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8496 8503
imp 8504 89
imp 8505 89
imp 8489 8506
imp 8507 89
imp 8508 89
imp 466 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 6163
imp 8482 8518
imp 8478 8519
imp 2417 8520
imp 2412 1445
= 380 1480
imp 8523 89
all 8524
imp 8525 89
+ 1485 112
= 17 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8526 8532
imp 8533 89
imp 8534 89
imp 1476 8535
imp 8536 89
imp 8537 89
imp 466 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
= 8 902
imp 8547 89
all 8548
imp 8549 89
= 1415 1395
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8550 8555
imp 8556 89
imp 8557 89
imp 8546 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 2668 8563
imp 2417 8564
imp 8565 89
imp 4702 8566
imp 8567 89
imp 8568 89
imp 8522 8569
imp 8570 89
imp 2431 8292
imp 6159 8572
imp 8571 8573
imp 2417 8574
all 8575
imp 2412 268
imp 2705 268
imp 1588 2281
imp 8579 89
imp 8580 89
imp 466 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
= 8 935
imp 8590 89
all 8591
imp 8592 89
= 4673 1395
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8593 8598
imp 8599 89
imp 8600 89
imp 8589 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 2710 8606
imp 2417 8607
imp 8608 89
imp 8578 8609
imp 8610 89
imp 8611 89
imp 8577 8612
imp 8613 89
= 1415 5
imp 8615 89
all 8616
imp 8617 89
imp 2431 8618
imp 2321 8619
imp 8614 8620
imp 2417 8621
all 8622
all 8623
= 1589 1395
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 2296 8629
imp 8630 89
imp 8631 89
imp 8589 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 610 8637
imp 2417 8638
imp 8639 89
imp 1506 8640
imp 8641 89
imp 8642 89
imp 8577 8643
imp 8644 89
imp 2431 2325
imp 2321 8646
imp 8645 8647
imp 2417 8648
all 8649
all 8650
all 8651
spec 2349 450 2660
spec 8652 127 8653
spec 8624 112 8654
spec 8576 231 8655
spec 8521 8296 8656
mp 2417 8657 6304
mp 8149 8658 2660
spec 92 231 2660
mp 8440 8659 8660
s 8263
+ 8662 1
= 8663 8492
imp 8664 89
all 8665
imp 8666 89
+ 8497 8263
= 17 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8667 8673
imp 8674 89
imp 8675 89
imp 8489 8676
imp 8677 89
imp 8678 89
imp 466 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 7320 8687
imp 1005 1410
all 8689
all 8690
= 8663 1014
imp 8692 89
all 8693
imp 8694 89
+ 1019 8263
= 17 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8695 8701
imp 8702 89
imp 8703 89
imp 8691 8704
imp 8705 89
imp 8706 89
imp 466 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 2431 8715
all 8716
spec 1042 450 2660
spec 8717 112 8718
spec 8688 17 8719
mp 1616 8720 2660
mp 8436 8661 8721
subst 6163 8296 5991 8398 8722
subst 6163 5991 8296 8395 8723
mp 8272 8299 8724
imp 1906 8268
imp 8268 1906
imp 8727 89
imp 8726 8728
= 396 750
imp 8730 89
all 8731
imp 8732 89
imp 552 8733
imp 8733 552
imp 8735 89
imp 8734 8736
imp 8737 89
imp 8065 8738
imp 610 8739
* 359 5
+ 8741 1
= 8742 757
imp 8743 89
all 8744
imp 8745 89
imp 204 8746
imp 8746 204
imp 8748 89
imp 8747 8749
imp 8750 89
imp 8116 8751
imp 2230 8752
all 8753
all 6628
imp 8755 89
imp 204 8756
imp 8756 204
imp 8758 89
imp 8757 8759
imp 8760 89
imp 1838 8761
imp 274 8762
all 8763
all 8764
spec 2384 127 2660
spec 8765 17 8766
spec 8754 5 8767
spec 8740 450 8768
imp 7320 223
imp 2431 223
all 8771
spec 1388 450 2660
mp 1695 8773 3578
spec 8772 112 8774
spec 8770 17 8775
mp 1616 8776 2660
mp 274 8769 8777
mp 2463 8778 2660
mp 8726 2660 2660
intro 8780
intro 8781
mp 8729 8779 8782
intro 8783
dne 8784
mp 1906 8785 2660
mp 8268 8725 8786
mp 8261 8262 8787
intro 8788
mp 8253 8257 8789
mp 1899 8252 8790
+ 8310 1
= 8792 359
imp 8793 89
all 8794
imp 8795 89
imp 301 8796
imp 8796 301
imp 8798 89
imp 8797 8799
spec 8740 51 8768
mp 274 8801 8777
mp 2463 8802 2660
mp 8798 2660 2660
intro 8804
intro 8805
mp 8800 8803 8806
intro 8807
dne 8808
= 113 359
imp 8810 89
all 8811
imp 8812 89
= 8792 112
imp 8814 89
all 8815
imp 8816 89
* 127 51
+ 8818 1
= 8819 127
imp 8820 89
all 8821
imp 8822 89
= 8819 5
imp 8824 89
all 8825
imp 8826 89
imp 848 8827
imp 8823 8828
* 359 51
+ 8830 1
= 8831 17
imp 8832 89
all 8833
imp 8834 89
= 8831 5
imp 8836 89
all 8837
imp 8838 89
imp 108 8839
imp 8835 8840
all 8841
spec 125 8308 2660
spec 8842 17 8843
spec 8829 127 8844
= 8308 17
= 8310 1
imp 8847 8827
spec 110 8308 2660
spec 8848 17 8849
mp 8846 8850 8316
mp 8817 8845 8851
= 2244 359
imp 8853 89
all 8854
imp 8855 89
= 128 750
imp 8857 89
all 8858
imp 8859 89
+ 750 1
= 8861 5
imp 8862 89
all 8863
imp 8864 89
imp 8865 848
imp 8860 8866
= 2244 17
imp 8868 89
all 8869
imp 8870 89
imp 108 5698
imp 8871 8872
all 8873
spec 125 17 2660
spec 8874 127 8875
spec 8867 127 8876
imp 7320 8128
imp 8856 8878
imp 8478 8879
imp 1451 8880
= 25 750
imp 8882 89
all 8883
imp 8884 89
imp 2431 8154
imp 8885 8886
imp 8571 8887
imp 2668 8888
all 8889
imp 2431 8550
imp 625 8891
imp 8614 8892
imp 2710 8893
all 8894
all 8895
imp 2431 614
imp 625 8897
imp 8645 8898
imp 610 8899
all 8900
all 8901
all 8902
spec 2406 450 2660
spec 8903 127 8904
spec 8896 112 8905
spec 8890 112 8906
spec 8881 17 8907
= 0 127
imp 8909 89
= 2 359
imp 8911 89
all 8912
imp 8913 89
spec 5648 127 5649
spec 97 127 2660
mp 8914 8915 8916
subst 191 0 127 2660 5654
mp 1446 2660 8918
intro 8919
mp 8910 8917 8920
mp 2230 8908 8921
mp 8149 8922 2660
mp 6272 8923 6307
mp 1616 8924 2660
mp 8813 8877 8925
= 127 127
= 359 1
imp 8928 8865
spec 110 127 2660
spec 8929 127 8930
refl 127
law 8932
mp 8927 8931 8933
mp 8856 8926 8934
mp 8813 8852 8935
mp 8796 8809 8936
mp 301 8791 8937
subst 7362 5 51 8938 2660
mp 2181 8248 8939
intro 8940
intro 8941
intro 8942
gen 8943
gen 8944
gen 8945
intro 8946
intro 8947
gen 8948
gen 8949
mp 2473 8247 8950
intro 8951
imp 2248 89
= 451 750
imp 8954 89
all 8955
imp 8956 89
= 8861 51
imp 8958 89
all 8959
imp 8960 89
imp 8961 1328
* 5 1469
s 8963
+ 8964 1
= 8965 491
imp 8966 89
all 8967
imp 8968 89
+ 496 8963
= 127 8970
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 8969 8975
imp 8976 89
imp 485 8977
imp 7289 8978
all 8979
all 8980
imp 8981 7309
imp 8982 89
imp 8983 89
imp 466 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
= 1477 970
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8128 8997
imp 8998 89
imp 8999 89
imp 8992 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 2230 9005
imp 8957 9006
imp 9007 89
imp 7493 9008
imp 9009 89
imp 9010 89
imp 8962 9011
imp 9012 89
= 113 127
imp 9014 89
all 9015
imp 9016 89
imp 1162 2265
all 9018
all 9019
imp 9020 1197
imp 9021 89
imp 9022 89
imp 466 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 2296
imp 9017 9032
imp 9013 9033
imp 2230 9034
imp 8957 9035
= 451 757
imp 9037 89
all 9038
imp 9039 89
+ 757 1
= 9041 51
imp 9042 89
all 9043
imp 9044 89
imp 9045 1446
* 5 1390
s 9047
+ 9048 1
= 9049 491
imp 9050 89
all 9051
imp 9052 89
+ 496 9047
= 127 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9053 9059
imp 9060 89
imp 485 9061
imp 8072 9062
all 9063
all 9064
imp 9065 8454
imp 9066 89
imp 9067 89
imp 466 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 7464 1163
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 8154 9081
imp 9082 89
imp 9083 89
imp 9076 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 1451 9089
imp 9040 9090
imp 9091 89
imp 1447 9092
imp 9093 89
imp 9094 89
imp 9046 9095
imp 9096 89
= 25 359
imp 9098 89
all 9099
imp 9100 89
imp 895 8978
all 9102
all 9103
imp 9104 989
imp 9105 89
imp 9106 89
imp 466 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 8128
imp 9101 9116
imp 9097 9117
imp 1451 9118
imp 9040 9119
all 9120
= 451 902
imp 9122 89
all 9123
imp 9124 89
+ 902 1
= 9126 51
imp 9127 89
all 9128
imp 9129 89
imp 9130 268
imp 2663 268
* 5 1648
s 9133
+ 9134 1
= 9135 491
imp 9136 89
all 9137
imp 9138 89
+ 496 9133
= 127 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9139 9145
imp 9146 89
imp 485 9147
imp 1585 9148
all 9149
all 9150
imp 9151 2281
imp 9152 89
imp 9153 89
imp 466 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
= 1415 1251
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 8550 9167
imp 9168 89
imp 9169 89
imp 9162 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 2668 9175
imp 9125 9176
imp 9177 89
imp 9132 9178
imp 9179 89
imp 9180 89
imp 9131 9181
imp 9182 89
imp 895 9062
all 9184
all 9185
imp 9186 989
imp 9187 89
imp 9188 89
imp 466 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 8154
imp 625 9198
imp 9183 9199
imp 2668 9200
imp 9125 9201
all 9202
all 9203
= 451 935
imp 9205 89
all 9206
imp 9207 89
+ 935 1
= 9209 51
imp 9210 89
all 9211
imp 9212 89
imp 9213 268
* 5 3650
s 9215
+ 9216 1
= 9217 491
imp 9218 89
all 9219
imp 9220 89
+ 496 9215
= 127 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9221 9227
imp 9228 89
imp 485 9229
imp 1585 9230
all 9231
all 9232
imp 9233 2281
imp 9234 89
imp 9235 89
imp 466 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
= 1589 2250
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 2296 9249
imp 9250 89
imp 9251 89
imp 9244 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 610 9257
imp 9208 9258
imp 9259 89
imp 1506 9260
imp 9261 89
imp 9262 89
imp 9214 9263
imp 9264 89
imp 895 9148
all 9266
all 9267
imp 9268 989
imp 9269 89
imp 9270 89
imp 466 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 614
imp 625 9280
imp 9265 9281
imp 610 9282
imp 9208 9283
all 9284
all 9285
all 9286
spec 2394 127 2660
spec 9287 112 9288
spec 9204 17 9289
spec 9121 5 9290
spec 9036 1 9291
imp 8865 89
imp 9293 7497
spec 355 127 2660
spec 9294 51 9295
mp 8953 9296 2660
mp 2243 9292 9297
mp 610 9298 2660
mp 2317 9299 2660
mp 625 9300 2660
mp 1280 9301 2660
mp 614 2660 9302
intro 9303
imp 470 1266
all 9305
all 9306
imp 9307 1119
imp 9308 89
imp 9309 89
imp 466 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 470 2265
all 9319
all 9320
imp 9321 1119
imp 9322 89
imp 9323 89
imp 466 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 1131
spec 1133 127 2660
spec 9333 1 9334
imp 749 2265
all 9336
all 9337
* 231 5
s 9339
= 358 9340
imp 9341 89
all 9342
imp 9343 89
* 1 9340
+ 9345 127
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9344 9351
imp 9352 89
imp 9353 89
imp 9338 9354
imp 9355 89
imp 9356 89
imp 466 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
= 25 0
imp 9366 89
all 9367
imp 9368 89
spec 2396 5 2660
imp 8961 191
imp 1446 191
imp 9115 9000
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 2230 9377
imp 8957 9378
imp 9379 89
imp 9372 9380
imp 9381 89
imp 9382 89
imp 9371 9383
imp 9384 89
imp 9385 191
imp 8961 9386
imp 9045 191
= 380 1163
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 552 9393
imp 9394 89
imp 9395 89
imp 9197 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 301 9401
imp 9040 9402
imp 9403 89
imp 297 9404
imp 9405 89
imp 9406 89
imp 9388 9407
imp 9408 89
imp 9409 191
imp 9045 9410
all 9411
spec 2401 127 2660
spec 9412 112 9413
spec 9387 17 9414
mp 2248 9415 2660
mp 2317 9416 2660
subst 121 17 0 9417 2660
mp 9369 9370 9418
subst 9365 5 0 9419 2660
mp 9318 9335 9420
subst 1748 1 51 9421 5594
subst 2296 51 1 9422 2660
mp 614 2660 9423
intro 9424
mp 8953 9304 9425
intro 9426
dne 9427
intro 9428
intro 9429
intro 9430
intro 9431
gen 9432
gen 9433
gen 9434
gen 9435
gen 9436
mp 2407 8952 9437
intro 9438
mp 1954 2660 2660
intro 9440
intro 9441
mp 1989 2660 9442
intro 9443
dne 9444
mp 1953 9445 2660
intro 9446
intro 9447
gen 9448
gen 9449
gen 9450
mp 2402 9439 9451
intro 9452
spec 214 1 2660
spec 213 0 9454
mp 2138 9455 2660
mp 97 9456 5910
intro 9457
gen 9458
mp 2397 9453 9459
intro 9460
imp 9385 9377
imp 2230 9462
imp 8957 9463
imp 9409 9401
imp 301 9465
imp 9040 9466
all 9467
spec 1995 127 2660
spec 9468 112 9469
spec 9464 17 9470
mp 2243 9471 2660
mp 610 9472 2660
mp 2317 9473 2660
= 128 17
imp 9475 89
all 9476
imp 9477 89
imp 108 848
imp 9478 9479
all 9480
spec 125 5 2660
spec 9481 1 9482
spec 123 127 9483
imp 9020 1233
imp 9485 89
imp 9486 89
imp 466 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
= 128 359
imp 9496 89
all 9497
imp 9498 89
imp 1585 8978
all 9500
all 9501
imp 9502 1605
imp 9503 89
imp 9504 89
imp 466 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 8992 121
imp 9513 9514
imp 9499 9515
imp 2668 9516
= 2244 750
imp 9518 89
all 9519
imp 9520 89
imp 7289 9062
all 9522
all 9523
= 358 7295
imp 9525 89
all 9526
imp 9527 89
+ 7300 127
= 17 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9528 9534
imp 9535 89
imp 9536 89
imp 9524 9537
imp 9538 89
imp 9539 89
imp 466 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9076 108
imp 9548 9549
imp 9521 9550
imp 2710 9551
all 9552
= 219 935
imp 9554 89
all 9555
imp 9556 89
= 8861 112
imp 9558 89
all 9559
imp 9560 89
imp 8072 9148
all 9562
all 9563
= 358 8077
imp 9565 89
all 9566
imp 9567 89
+ 8082 127
= 17 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9568 9574
imp 9575 89
imp 9576 89
imp 9564 9577
imp 9578 89
imp 9579 89
imp 466 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 1162 9148
all 9589
all 9590
imp 9591 1197
imp 9592 89
imp 9593 89
imp 466 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 108
imp 9588 9603
imp 9561 9604
imp 9557 9605
all 9606
all 9607
imp 9233 2207
imp 9609 89
imp 9610 89
imp 466 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 1162 9230
all 9620
all 9621
imp 9622 1197
imp 9623 89
imp 9624 89
imp 466 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 108
imp 9619 9634
imp 132 9635
imp 3629 9636
all 9637
all 9638
all 9639
spec 2238 359 2660
spec 9640 17 9641
spec 9608 112 9642
spec 9553 5 9643
spec 9517 1 9644
imp 2085 223
imp 1695 9646
imp 108 223
imp 301 9648
all 9649
spec 125 51 2660
spec 9650 450 9651
spec 9647 359 9652
spec 102 51 2660
mp 1695 9653 9654
mp 8957 9655 2660
mp 1451 9645 9656
mp 9017 9657 2660
mp 9495 9658 2660
mp 2292 9659 2660
mp 108 9484 9660
mp 2296 9661 2660
intro 9662
mp 2300 2660 2660
intro 9664
intro 9665
mp 2302 2660 9666
intro 9667
dne 9668
mp 2300 9663 9669
intro 9670
mp 2296 2660 2660
intro 9672
intro 9673
mp 2302 2660 9674
intro 9675
dne 9676
mp 2296 9671 9677
intro 9678
mp 2303 2660 2660
intro 9680
intro 9681
mp 2305 2660 9682
intro 9683
dne 9684
mp 2303 9679 9685
intro 9686
mp 2292 2660 2660
intro 9688
intro 9689
mp 2305 2660 9690
intro 9691
dne 9692
mp 2292 9687 9693
intro 9694
mp 2306 9695 2660
mp 9101 2660 9696
intro 9697
gen 9698
mp 2308 9474 9699
intro 9700
dne 9701
intro 9702
intro 9703
intro 9704
intro 9705
intro 9706
gen 9707
gen 9708
gen 9709
gen 9710
gen 9711
mp 2395 9461 9712
intro 9713
all 282
imp 9715 89
= 1070 279
imp 9717 89
all 9718
imp 9719 89
= 147 385
imp 9721 89
all 9722
imp 9723 89
= 1507 5
imp 9725 89
all 9726
imp 9727 89
= 147 5
imp 9729 89
all 9730
imp 9731 89
imp 9728 9732
imp 9724 9733
+ 1289 1
= 9735 17
imp 9736 89
all 9737
imp 9738 89
= 9735 5
imp 9740 89
all 9741
imp 9742 89
imp 108 9743
imp 9739 9744
all 9745
spec 125 70 2660
spec 9746 69 9747
spec 9734 112 9748
= 113 112
imp 9750 89
all 9751
imp 9752 89
= 147 395
imp 9754 89
all 9755
imp 9756 89
imp 108 9757
imp 6272 9758
= 8105 8741
imp 9760 89
all 9761
imp 9762 89
imp 108 9763
imp 8856 9764
all 9765
* 750 17
+ 9767 1
= 9768 148
imp 9769 89
all 9770
imp 9771 89
imp 108 9772
imp 9561 9773
all 9774
all 9775
spec 157 17 2660
spec 9776 17 9777
spec 9766 1 9778
spec 9759 5 9779
spec 92 17 2660
mp 9753 9780 9781
mp 204 9782 2660
mp 9720 9749 9783
imp 400 89
all 9785
imp 9786 89
imp 610 9787
imp 9788 89
imp 7374 9789
imp 9790 89
all 398
imp 9792 89
imp 9791 9793
= 254 750
imp 9795 89
imp 253 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 301 9801
imp 9802 89
imp 297 9803
imp 9804 89
all 9796
imp 9806 89
imp 9805 9807
all 9808
spec 448 112 2660
spec 9809 17 9810
spec 9794 5 9811
mp 291 9812 2660
mp 9716 9784 9813
intro 9814
mp 2375 2660 9815
= 358 127
imp 9817 89
all 9818
imp 9819 89
spec 181 112 2660
= 358 148
imp 9822 89
all 9823
imp 9824 89
= 1589 146
imp 9826 89
all 9827
imp 9828 89
imp 9732 6153
imp 9829 9830
spec 6166 70 6167
spec 9831 112 9832
* 112 168
+ 9834 1
= 9835 148
imp 9836 89
all 9837
imp 9838 89
= 358 9834
imp 9840 89
all 9841
imp 9842 89
* 127 231
= 1589 9844
imp 9845 89
all 9846
imp 9847 89
+ 9844 1
= 9849 5
imp 9850 89
all 9851
imp 9852 89
imp 9853 6153
imp 9848 9854
spec 6166 2363 6167
spec 9855 70 9856
* 127 6
= 1589 9858
imp 9859 89
all 9860
imp 9861 89
imp 9791 9862
imp 610 9863
= 1477 2363
imp 9865 89
all 9866
imp 9867 89
imp 9805 9868
imp 301 9869
all 9870
spec 2371 112 2660
spec 9871 17 9872
spec 9864 5 9873
mp 274 9874 2660
mp 291 9875 2660
mp 9843 9857 9876
= 9849 395
imp 9878 89
all 9879
imp 9880 89
imp 5902 9881
imp 6272 9882
spec 9766 6 9778
spec 9883 1 9884
mp 9753 9885 9781
imp 204 89
spec 355 1 2660
spec 354 5 9888
mp 9887 9889 2660
mp 186 9886 9890
mp 9839 9877 9891
mp 9825 9833 9892
mp 2374 9893 2660
mp 9820 9821 9894
intro 9895
dne 9896
intro 9897
mp 2376 9816 9898
intro 9899
intro 9900
intro 9901
gen 9902
gen 9903
gen 9904
gen 9905
mp 2385 9714 9906
intro 9907
mp 302 2660 2660
intro 9909
intro 9910
mp 304 2660 9911
intro 9912
dne 9913
mp 301 9914 2660
+ 5 279
s 9916
+ 9917 1
= 9918 9834
imp 9919 89
all 9920
imp 9921 89
= 358 9917
imp 9923 89
all 9924
imp 9925 89
+ 17 385
s 9927
= 1589 9928
imp 9929 89
all 9930
imp 9931 89
+ 9928 1
= 9933 5
imp 9934 89
all 9935
imp 9936 89
imp 9937 6153
imp 9932 9938
+ 1 69
s 9940
spec 6166 9941 6167
spec 9939 2363 9942
= 231 9941
spec 6200 9941 6201
= 357 193
= 687 1
+ 1 2139
= 1 9916
= 9916 8
= 313 1209
spec 66 17 2660
spec 9951 5 9952
refl 9940
law 9954
subst 9950 69 2139 9953 9955
subst 9949 9940 9948 9956 9955
+ 2139 1
* 17 112
+ 9959 1
+ 1 9959
= 9960 9961
spec 15 2139 2660
spec 9962 1 9963
= 687 13
refl 254
law 9966
subst 9965 69 2139 9953 9967
subst 9947 9958 9948 9964 9968
subst 9947 9948 9940 9957 9969
= 1 687
subst 9971 254 112 2660 9967
subst 5699 254 9940 9970 9972
refl 231
law 9974
subst 9946 112 9940 9973 9975
mp 9944 9945 9976
mp 9926 9943 9977
+ 112 279
+ 9979 1
= 9980 9834
imp 9981 89
all 9982
imp 9983 89
= 9918 9979
imp 9985 89
all 9986
imp 9987 89
+ 127 385
= 9933 9989
imp 9990 89
all 9991
imp 9992 89
+ 9989 1
= 9994 5
imp 9995 89
all 9996
imp 9997 89
imp 9998 9937
imp 9993 9999
+ 112 1358
s 10001
+ 10002 1
= 10003 17
imp 10004 89
all 10005
imp 10006 89
= 10003 5
imp 10008 89
all 10009
imp 10010 89
imp 108 10011
imp 10007 10012
all 10013
+ 17 69
spec 125 9941 2660
spec 10014 10015 10016
spec 10000 2363 10017
= 280 279
imp 10019 89
all 10020
imp 10021 89
+ 127 5
= 9933 10023
imp 10024 89
all 10025
imp 10026 89
imp 9728 10027
imp 7954 10028
+ 112 17
s 10030
+ 10031 1
= 10032 717
imp 10033 89
all 10034
imp 10035 89
imp 108 10036
imp 384 10037
all 10038
spec 2361 1 2660
spec 2360 17 10040
spec 10039 69 10041
spec 10029 69 10042
mp 253 10043 2660
spec 92 69 2660
mp 10022 10044 10045
mp 9988 10018 10046
= 10015 2363
= 9979 1
imp 10049 9998
spec 110 10015 2660
spec 10050 2363 10051
+ 2139 17
= 1 9834
= 9834 1
* 17 8381
+ 51 17
* 112 10057
= 10058 1
+ 17 2139
+ 1 112
= 113 10061
spec 15 17 2660
spec 10062 2139 10063
+ 8308 69
+ 8310 279
= 10066 1
= 9979 113
refl 10015
law 10069
subst 10068 69 2139 9953 10070
+ 1 279
= 10066 10072
refl 10065
law 10074
subst 10073 8308 17 8316 10075
subst 10067 10015 10060 10071 10076
spec 8328 5 8334
subst 10059 10065 10060 10077 10078
subst 10059 10060 10053 10064 10079
= 9834 313
= 168 1
+ 5 51
= 25 42
spec 15 5 2660
spec 10084 51 10085
+ 17 51
= 1 10087
= 10087 1
+ 5 0
s 10090
+ 17 0
s 10092
= 10093 193
add0 5
law 10095
refl 10091
law 10097
subst 10094 10090 5 10096 10098
addS 5 0
law 10100
subst 10089 10091 6 10099 10101
refl 10083
law 10103
subst 10088 10083 6 10102 10104
subst 10082 10083 8381 10086 10105
refl 2363
law 10107
subst 10081 6 8381 10106 10108
subst 10055 10056 10053 10080 10109
subst 10054 2363 10053 10110 10108
subst 10049 10060 10053 10064 10071
subst 10049 10053 2363 10111 10112
mp 10048 10052 10113
mp 9984 10047 10114
mp 9922 9978 10115
intro 10116
mp 255 2660 2660
intro 10118
intro 10119
mp 257 2660 10120
intro 10121
dne 10122
mp 255 10117 10123
intro 10124
mp 253 2660 2660
intro 10126
intro 10127
mp 257 2660 10128
intro 10129
dne 10130
mp 253 10125 10131
intro 10132
mp 258 10133 2660
mp 9843 2660 10134
intro 10135
gen 10136
mp 260 9915 10137
intro 10138
dne 10139
intro 10140
intro 10141
gen 10142
gen 10143
gen 10144
mp 2372 9908 10145
intro 10146
+ 357 17
+ 10148 1
= 10149 135
imp 10150 89
all 10151
imp 10152 89
= 2352 10148
imp 10154 89
all 10155
imp 10156 89
+ 359 112
s 10158
+ 10159 1
+ 360 112
= 10160 10161
imp 10162 89
all 10163
imp 10164 89
+ 10161 1
= 10166 5
imp 10167 89
all 10168
imp 10169 89
= 10160 5
imp 10171 89
all 10172
imp 10173 89
imp 10170 10174
imp 10165 10175
+ 1293 1
= 10177 17
imp 10178 89
all 10179
imp 10180 89
= 10177 5
imp 10182 89
all 10183
imp 10184 89
imp 108 10185
imp 10181 10186
all 10187
+ 231 5
s 135
spec 125 10190 2660
spec 10188 10189 10191
spec 10176 25 10192
= 10190 10189
= 2351 1
imp 10195 10174
spec 110 10190 2660
spec 10196 10189 10197
= 1 10148
s 128
= 358 10200
spec 11 112 2660
spec 10201 5 10202
refl 10189
law 10204
subst 10199 10189 10190 10203 10205
mp 10194 10198 10206
mp 10157 10193 10207
= 1589 127
imp 10209 89
all 10210
imp 10211 89
= 10166 10023
imp 10213 89
all 10214
imp 10215 89
imp 121 10216
imp 10212 10217
= 1477 359
imp 10219 89
all 10220
imp 10221 89
+ 1001 17
+ 10223 1
= 10224 717
imp 10225 89
all 10226
imp 10227 89
imp 108 10228
imp 10222 10229
all 10230
= 7464 112
imp 10232 89
all 10233
imp 10234 89
+ 7293 17
+ 10236 1
= 10237 135
imp 10238 89
all 10239
imp 10240 89
imp 108 10241
imp 10235 10242
all 10243
all 10244
spec 144 231 2660
spec 10245 17 10246
spec 10231 5 10247
spec 10218 1 10248
mp 430 10249 2660
mp 108 10250 2660
mp 10153 10208 10251
intro 10252
intro 10253
gen 10254
gen 10255
gen 10256
gen 10257
mp 2362 10147 10258
intro 10259
imp 614 89
spec 354 112 9888
= 380 112
imp 10263 89
all 10264
imp 10265 89
spec 181 17 2660
imp 121 2325
imp 430 10268
= 1589 17
imp 10270 89
all 10271
imp 10272 89
imp 108 6153
imp 10273 10274
all 10275
spec 125 168 2660
spec 10276 5 10277
spec 10269 17 10278
mp 2321 10279 2660
imp 2296 9017
imp 9031 10281
imp 9013 10282
imp 8957 10283
imp 8128 9101
imp 9115 10285
imp 9097 10286
imp 9040 10287
all 10288
imp 8154 625
imp 9197 10290
imp 9183 10291
imp 9125 10292
all 10293
all 10294
imp 9279 2336
imp 9265 10296
imp 9208 10297
all 10298
all 10299
all 10300
spec 2343 127 2660
spec 10301 112 10302
spec 10295 17 10303
spec 10289 5 10304
spec 10284 1 10305
mp 2243 10306 2660
mp 2317 10307 2660
mp 1280 10308 2660
mp 614 10309 2660
mp 625 10280 10310
mp 10266 10267 10311
intro 10312
mp 10261 10262 10313
intro 10314
intro 10315
intro 10316
intro 10317
gen 10318
gen 10319
gen 10320
gen 10321
gen 10322
mp 2350 10260 10323
intro 10324
imp 2321 89
imp 2325 89
imp 10327 614
spec 1999 17 2660
spec 10328 5 10329
spec 6166 1 6167
spec 10275 112 10331
imp 9031 6153
imp 430 10333
imp 9013 10334
imp 2230 10335
imp 8957 10336
imp 9115 6163
imp 10273 10338
imp 9097 10339
imp 1451 10340
imp 9040 10341
all 10342
imp 9197 8292
imp 2321 10344
imp 9183 10345
imp 2668 10346
imp 9125 10347
all 10348
all 10349
imp 9279 2325
imp 2321 10351
imp 9265 10352
imp 610 10353
imp 9208 10354
all 10355
all 10356
all 10357
spec 2334 127 2660
spec 10358 112 10359
spec 10350 17 10360
spec 10343 5 10361
spec 10337 1 10362
mp 2243 10363 2660
spec 9650 1 9651
spec 9649 112 10365
imp 9031 223
imp 9115 223
all 10368
spec 1388 127 2660
spec 9647 127 9652
mp 1695 10371 9654
mp 2243 10372 2660
mp 2230 10370 10373
spec 10369 5 10374
spec 10367 1 10375
mp 1280 10376 2660
mp 223 10366 10377
mp 614 10378 2660
mp 610 10364 10379
mp 2317 10380 2660
mp 2321 10381 2660
mp 1280 10382 2660
mp 2325 10332 10383
mp 614 10384 2660
mp 9820 9821 10385
intro 10386
mp 10326 10330 10387
intro 10388
intro 10389
intro 10390
intro 10391
gen 10392
gen 10393
gen 10394
gen 10395
gen 10396
mp 2344 10325 10397
intro 10398
+ 1088 1
= 10400 17
imp 10401 89
all 10402
imp 10403 89
* 17 757
= 1477 10405
imp 10406 89
all 10407
imp 10408 89
+ 10405 1
= 10410 5
imp 10411 89
all 10412
imp 10413 89
imp 10414 6163
imp 10409 10415
* 1 359
spec 8295 10417 8297
spec 10416 5 10418
mp 2300 10419 2660
imp 8402 2265
all 10421
all 10422
* 112 902
s 10424
+ 10425 1
= 10426 8411
imp 10427 89
all 10428
imp 10429 89
+ 8416 10424
= 17 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10430 10436
imp 10437 89
imp 10438 89
imp 10423 10439
imp 10440 89
imp 10441 89
imp 466 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 8486 8978
all 10451
all 10452
* 127 935
s 10454
+ 10455 1
= 10456 8492
imp 10457 89
all 10458
imp 10459 89
+ 8497 10454
= 17 10461
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 10460 10466
imp 10467 89
imp 10468 89
imp 10453 10469
imp 10470 89
imp 10471 89
imp 466 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 9502 2281
imp 10481 89
imp 10482 89
imp 466 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 10414
imp 10480 10492
imp 10212 10493
imp 2668 10494
= 169 1417
imp 10496 89
all 10497
imp 10498 89
imp 10499 9062
all 10500
all 10501
s 1414
* 10503 5
s 10504
= 358 10505
imp 10506 89
all 10507
imp 10508 89
* 1 10505
+ 10510 127
= 17 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10509 10516
imp 10517 89
imp 10518 89
imp 10502 10519
imp 10520 89
imp 10521 89
imp 466 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 9524 7309
imp 10531 89
imp 10532 89
imp 466 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 108
imp 10530 10542
imp 10222 10543
imp 2710 10544
all 10545
= 169 7465
imp 10547 89
all 10548
imp 10549 89
imp 10550 9148
all 10551
all 10552
s 1478
* 10554 5
s 10555
= 358 10556
imp 10557 89
all 10558
imp 10559 89
* 1 10556
+ 10561 127
= 17 10562
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
imp 10560 10567
imp 10568 89
imp 10569 89
imp 10553 10570
imp 10571 89
imp 10572 89
imp 466 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 9603
imp 10235 10582
imp 9557 10583
all 10584
all 10585
spec 9640 231 9641
spec 10586 17 10587
spec 10546 10417 10588
spec 10495 5 10589
mp 1451 10590 9656
mp 430 10591 2660
* 112 935
s 10593
+ 10594 1
= 10595 8492
imp 10596 89
all 10597
imp 10598 89
+ 8497 10593
= 17 10600
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 10599 10605
imp 10606 89
imp 10607 89
imp 10453 10608
imp 10609 89
imp 10610 89
imp 466 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 8992 10619
imp 1005 9062
all 10621
all 10622
* 112 1416
s 10624
+ 10625 1
= 10626 1014
imp 10627 89
all 10628
imp 10629 89
+ 1019 10624
= 17 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
imp 10638 89
imp 10623 10639
imp 10640 89
imp 10641 89
imp 466 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 9197 10650
all 10651
spec 1042 359 2660
spec 10652 112 10653
spec 10620 1 10654
mp 2292 10655 2660
mp 10450 10592 10656
mp 9495 10657 2660
mp 10404 10420 10658
intro 10659
mp 2300 10660 9669
intro 10661
mp 2296 10662 9677
intro 10663
mp 2303 10664 9685
intro 10665
mp 2292 10666 9693
intro 10667
mp 2306 10668 2660
mp 10273 2660 10669
intro 10670
gen 10671
mp 2308 9474 10672
intro 10673
dne 10674
intro 10675
intro 10676
intro 10677
intro 10678
intro 10679
gen 10680
gen 10681
gen 10682
gen 10683
gen 10684
mp 2335 10399 10685
intro 10686
= 313 5
imp 10688 89
all 10689
imp 10690 89
imp 192 121
imp 10691 10692
spec 2190 5 2660
spec 10693 1 10694
= 2244 127
imp 10696 89
all 10697
imp 10698 89
imp 7289 2265
all 10700
all 10701
= 1589 7295
imp 10703 89
all 10704
imp 10705 89
+ 7300 359
= 17 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10706 10712
imp 10713 89
imp 10714 89
imp 10702 10715
imp 10716 89
imp 10717 89
imp 466 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 2292 10691
imp 10726 10727
imp 10699 10728
= 8861 359
imp 10730 89
all 10731
imp 10732 89
imp 8072 8978
all 10734
all 10735
imp 10736 9577
imp 10737 89
imp 10738 89
imp 466 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 8992 2187
imp 10747 10748
imp 10733 10749
all 10750
= 9041 112
imp 10752 89
all 10753
imp 10754 89
imp 1473 9062
all 10756
all 10757
= 358 1480
imp 10759 89
all 10760
imp 10761 89
+ 1485 127
= 17 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10762 10768
imp 10769 89
imp 10770 89
imp 10758 10771
imp 10772 89
imp 10773 89
imp 466 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 1162 9062
all 10783
all 10784
imp 10785 1197
imp 10786 89
imp 10787 89
imp 466 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 2187
imp 10782 10797
imp 10755 10798
all 10799
all 10800
imp 9151 2207
imp 10802 89
imp 10803 89
imp 466 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 9602 2187
imp 10812 10813
imp 132 10814
all 10815
all 10816
all 10817
spec 2225 127 2660
spec 10818 112 10819
spec 10801 17 10820
spec 10751 5 10821
spec 10729 1 10822
mp 132 10823 2660
mp 2218 10824 2660
mp 2023 10825 2660
mp 2187 10695 10826
spec 8027 1 8028
imp 2292 223
mp 2230 10370 2660
spec 10369 17 10830
spec 10829 1 10831
mp 2023 10832 2660
mp 223 10828 10833
subst 1748 1 0 2660 5594
mp 2531 10834 10835
intro 10836
mp 192 10827 10837
intro 10838
intro 10839
intro 10840
intro 10841
gen 10842
gen 10843
gen 10844
gen 10845
gen 10846
mp 2239 10687 10847
intro 10848
imp 9115 89
all 10850
imp 9197 89
all 10852
imp 10853 89
spec 1047 359 2660
spec 10854 1 10855
= 7955 112
imp 10857 89
all 10858
imp 10859 89
* 359 1
= 10861 5
imp 10862 89
all 10863
imp 10864 89
imp 8981 10715
imp 10866 89
imp 10867 89
imp 466 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
* 750 112
s 10877
+ 10878 1
= 10879 7295
imp 10880 89
all 10881
imp 10882 89
+ 7300 10877
= 17 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10883 10889
imp 10890 89
imp 10891 89
imp 8981 10892
imp 10893 89
imp 10894 89
imp 466 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
s 4731
+ 10904 1
= 10905 8077
imp 10906 89
all 10907
imp 10908 89
+ 8082 4731
= 17 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10909 10915
imp 10916 89
imp 10917 89
imp 9065 10918
imp 10919 89
imp 10920 89
imp 466 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
= 395 1
imp 9076 10930
imp 10929 10931
imp 1473 9148
all 10933
all 10934
imp 10935 10771
imp 10936 89
imp 10937 89
imp 466 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10935 8535
imp 10947 89
imp 10948 89
imp 466 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 104
imp 10946 10958
all 10959
imp 9622 1233
imp 10961 89
imp 10962 89
imp 466 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 9633 104
imp 10971 10972
all 10973
all 10974
spec 1249 750 2660
spec 10975 127 10976
spec 10960 313 10977
spec 10932 17 10978
imp 749 9062
all 10980
all 10981
= 10905 9340
imp 10983 89
all 10984
imp 10985 89
+ 9345 4731
= 17 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10986 10992
imp 10993 89
imp 10994 89
imp 10982 10995
imp 10996 89
imp 10997 89
imp 466 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
+ 1469 757
= 169 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 9062
all 11012
all 11013
s 2541
+ 11015 1
+ 935 359
s 11017
* 11018 5
s 11019
= 11016 11020
imp 11021 89
all 11022
imp 11023 89
* 1 11020
+ 11025 2541
= 17 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
imp 11024 11031
imp 11032 89
imp 11033 89
imp 11014 11034
imp 11035 89
imp 11036 89
imp 466 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 10796 11045
+ 1390 750
= 169 11047
imp 11048 89
all 11049
imp 11050 89
imp 11051 9148
all 11052
all 11053
s 2583
+ 11055 1
+ 1416 127
s 11057
* 11058 5
s 11059
= 11056 11060
imp 11061 89
all 11062
imp 11063 89
* 1 11060
+ 11065 2583
= 17 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11064 11071
imp 11072 89
imp 11073 89
imp 11054 11074
imp 11075 89
imp 11076 89
imp 466 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 9279 11085
all 11086
= 1477 8077
imp 11088 89
all 11089
imp 11090 89
+ 8082 750
= 17 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11091 11097
imp 11098 89
imp 11099 89
imp 10736 11100
imp 11101 89
imp 11102 89
imp 466 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 10758 8535
imp 11112 89
imp 11113 89
imp 466 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 895 9230
all 11123
all 11124
imp 11125 989
imp 11126 89
imp 11127 89
imp 466 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
+ 1648 750
= 169 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 9230
all 11142
all 11143
+ 1469 127
s 11145
* 11146 5
s 11147
= 1291 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 1289
= 17 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
imp 11161 89
imp 11144 11162
imp 11163 89
imp 11164 89
imp 466 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11136 11173
all 11174
all 11175
imp 11122 11176
* 5 1639
s 11178
+ 11179 1
= 11180 491
imp 11181 89
all 11182
imp 11183 89
+ 496 11178
= 127 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11184 11190
imp 11191 89
imp 485 11192
imp 895 11193
all 11194
all 11195
imp 11196 989
imp 11197 89
imp 11198 89
imp 466 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 1285 11193
all 11208
all 11209
imp 11210 1309
imp 11211 89
imp 11212 89
imp 466 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11207 11221
all 11222
all 11223
imp 9279 11224
all 11225
spec 1326 750 2660
spec 11226 359 11227
spec 11177 112 11228
mp 11111 11229 2660
spec 11087 5 11230
spec 11046 1 11231
mp 9115 11232 2660
subst 11006 717 127 2660 11233
mp 10903 10979 11234
mp 10876 11235 2660
= 313 313
= 7955 395
imp 11238 89
spec 11239 1 2660
refl 313
law 11241
mp 11237 11240 11242
intro 11243
subst 10865 313 17 11236 11244
mp 10860 2660 11245
intro 11246
gen 11247
mp 10851 10856 11248
intro 11249
dne 11250
mp 533 2660 11251
intro 11252
gen 11253
mp 131 2660 11254
intro 11255
dne 11256
intro 11257
intro 11258
intro 11259
gen 11260
gen 11261
gen 11262
gen 11263
gen 11264
mp 2226 10849 11265
intro 11266
all 1342
imp 11268 89
= 113 148
imp 11270 89
all 11271
imp 11272 89
= 128 146
imp 11274 89
all 11275
imp 11276 89
imp 9732 848
imp 11277 11278
spec 8874 70 8875
spec 11279 5 11280
= 128 395
imp 11282 89
all 11283
imp 11284 89
imp 223 11285
spec 547 17 2660
spec 11286 1 11287
spec 5648 1 5649
mp 97 11289 5910
subst 191 0 1 2660 5654
mp 191 2660 11291
intro 11292
mp 5646 11290 11293
mp 223 11288 11294
mp 11273 11281 11295
= 148 1
imp 11297 9732
spec 110 70 2660
spec 11298 5 11299
mp 2184 11300 2660
mp 11269 11296 11301
intro 11302
mul0 17
law 11304
= 148 313
refl 70
law 11307
subst 11306 1 0 2660 11308
subst 11297 7833 0 11305 11309
= 1 148
subst 11311 70 5 2660 11308
subst 402 70 0 11310 11312
mp 269 2660 11313
intro 11314
mp 192 11303 11315
mp 117 2660 11316
intro 11317
gen 11318
mp 2186 2660 11319
intro 11320
dne 11321
intro 11322
intro 11323
gen 11324
gen 11325
mp 2191 11267 11326
intro 11327
= 51 51
imp 1689 11329
+ 1700 51
= 11331 51
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 2417 11336
imp 11337 89
imp 1695 11338
imp 11339 89
imp 11330 11340
imp 11341 89
imp 1689 2781
= 3560 51
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 3552 11348
imp 11349 89
imp 1695 11350
imp 11351 89
imp 11343 11352
imp 11353 89
imp 2181 104
imp 11354 11355
all 11356
imp 268 2781
= 1051 51
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 952 11363
imp 11364 89
imp 274 11365
imp 11366 89
imp 11358 11367
imp 11368 89
imp 268 1131
= 314 51
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 253 11375
imp 11376 89
imp 274 11377
imp 11378 89
imp 11370 11379
imp 11380 89
imp 11381 104
imp 11369 11382
all 11383
all 11384
spec 1067 51 2660
spec 11385 450 11386
spec 11357 1 11387
spec 11356 51 11388
mp 2181 11389 2660
* 450 0
+ 11391 51
= 11392 51
imp 11393 89
imp 2417 11394
imp 11395 89
+ 11391 1
= 11397 51
imp 11398 89
imp 1753 11399
imp 11400 89
imp 11401 2181
= 5919 51
imp 11403 89
imp 1753 11404
imp 11405 89
imp 11406 2181
all 11407
= 254 51
imp 11409 89
imp 253 11410
imp 11411 89
imp 11412 11381
all 11413
all 11414
spec 329 51 2660
spec 11415 450 11416
spec 11408 0 11417
spec 11402 51 11418
= 451 6
imp 11420 89
all 11421
imp 11422 89
imp 223 11423
spec 175 51 2660
spec 11424 51 11425
spec 92 51 2660
mp 6800 11426 11427
mp 2417 2660 11428
= 11392 1
+ 0 51
spec 3 51 2660
+ 1 51
= 11392 11433
= 11391 1
* 8304 0
mul0 8304
law 11437
* 1 0
= 11391 11439
refl 11391
law 11441
subst 11440 450 8304 8353 11442
subst 11435 11436 0 11438 11443
refl 11392
law 11445
subst 11434 11391 0 11444 11446
subst 11430 11431 51 11432 11447
mp 11393 11429 11448
intro 11449
mp 11396 11419 11450
mp 11342 11390 11451
intro 11452
gen 11453
mp 2183 11328 11454
intro 11455
imp 1899 89
spec 198 1 2660
mp 192 11458 2660
imp 2008 191
imp 1280 2031
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 274 11465
imp 2004 11466
imp 11467 89
imp 1069 11468
imp 11469 89
imp 11470 89
imp 11460 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 2248 191
imp 895 2265
all 11478
all 11479
imp 11480 989
imp 11481 89
imp 11482 89
imp 466 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
= 380 1088
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 552 11496
imp 11497 89
imp 11498 89
imp 11491 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 301 11504
imp 2243 11505
imp 11506 89
imp 297 11507
imp 11508 89
imp 11509 89
imp 11477 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
subst 331 5 193 2660 7164
= 2097 1088
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
imp 2095 11521
imp 11522 89
imp 11523 89
imp 11491 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 2091 11529
imp 2243 11530
imp 11531 89
imp 2087 11532
imp 11533 89
imp 11534 89
imp 11477 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
spec 2123 17 2660
imp 1953 89
imp 848 89
imp 11543 278
spec 355 17 2660
spec 11544 51 11545
mp 11542 11546 2660
mp 1949 11541 11547
spec 11540 1 11548
subst 11515 193 5 11516 11549
mp 11476 2660 11550
intro 11551
gen 11552
mp 196 11459 11553
intro 11554
dne 11555
mp 2167 2660 11556
intro 11557
spec 2165 0 2660
imp 1953 1900
imp 470 1178
all 11561
all 11562
imp 11563 1119
imp 11564 89
imp 11565 89
imp 466 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 2063
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 223 11579
imp 1949 11580
imp 11581 89
imp 1902 11582
imp 11583 89
imp 11584 89
imp 11560 11585
imp 11586 89
spec 2160 5 2660
subst 11587 0 1 10835 11588
mp 1942 11559 11589
intro 11590
mp 2167 2660 11591
intro 11592
mp 192 11558 11593
intro 11594
dne 11595
mp 2167 2660 11596
intro 11597
imp 1953 11587
spec 2163 5 2660
spec 11599 1 11600
mp 1899 11601 2660
mp 1942 11559 11602
intro 11603
mp 2167 2660 11604
intro 11605
mp 11457 11598 11606
intro 11607
dne 11608
gen 11609
gen 11610
mp 2169 11456 11611
intro 11612
mp 1901 2660 7880
mp 1902 2660 7880
spec 181 51 2660
imp 121 2085
imp 1949 11617
imp 108 2085
imp 1906 11619
all 11620
spec 125 450 2660
spec 11621 5 11622
spec 11618 51 11623
mp 1906 11624 2660
mp 1899 11625 2660
mp 2412 11616 11626
intro 11627
dne 11628
intro 11629
intro 11630
mp 1936 11615 11631
intro 11632
mp 1939 11614 11633
intro 11634
intro 11635
gen 11636
gen 11637
mp 2164 11613 11638
intro 11639
mp 2129 2660 7880
mp 2130 2660 7880
spec 181 0 2660
= 2 0
imp 11644 89
all 11645
imp 11646 89
imp 97 223
imp 2134 11648
spec 9650 0 9651
spec 11649 0 11650
mp 2134 11651 2660
spec 92 0 2660
mp 11647 11652 11653
mp 2134 11643 11654
intro 11655
dne 11656
intro 11657
intro 11658
mp 2154 11642 11659
intro 11660
mp 2157 11641 11661
intro 11662
gen 11663
mp 2161 11640 11664
intro 11665
s 6
= 11667 0
imp 11668 191
= 219 489
imp 11670 89
all 11671
imp 11672 89
= 8 2096
imp 11674 89
all 11675
imp 11676 89
s 2096
+ 11678 1
= 11679 1969
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 11677 11684
imp 11685 89
imp 11686 89
imp 1968 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11673 11692
imp 1949 11693
imp 11694 89
imp 11669 11695
imp 11696 89
imp 11697 89
imp 1954 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 2121 11703
all 11704
imp 1899 191
imp 6795 191
= 451 1921
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 2128 11712
imp 11713 89
imp 11714 89
imp 1000 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 6800 11720
imp 1906 11721
imp 11722 89
imp 11707 11723
imp 11724 89
imp 11725 89
imp 11706 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
ind 2121
imp 6795 1900
= 451 2139
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 2128 11738
imp 11739 89
imp 11740 89
imp 1130 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 6800 11746
imp 2085 11747
imp 11748 89
imp 11733 11749
imp 11750 89
imp 11751 89
imp 2129 11752
imp 11753 89
spec 11729 0 2660
spec 1944 1 2660
spec 1943 51 11756
mp 2085 11757 2660
mp 11754 11755 11758
intro 11759
mp 11731 11732 11760
= 489 0
imp 11762 191
= 219 2096
imp 11764 89
all 11765
imp 11766 89
= 8 1012
imp 11768 89
all 11769
imp 11770 89
s 1012
+ 11772 1
= 11773 486
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11771 11778
imp 11779 89
imp 11780 89
imp 1280 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11767 11786
imp 2004 11787
imp 11788 89
imp 11763 11789
imp 11790 89
imp 11791 89
imp 11460 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
= 219 231
imp 11798 89
all 11799
imp 11800 89
= 168 0
imp 11802 191
= 8 357
imp 11804 89
all 11805
imp 11806 89
+ 1012 1
= 11808 486
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11807 11813
imp 11814 89
imp 11815 89
imp 1280 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11801 11821
imp 2004 11822
imp 11823 89
imp 11803 11824
imp 11825 89
imp 11826 89
imp 11460 11827
imp 11828 89
imp 11829 11821
imp 11801 11830
imp 2004 11831
imp 11512 11504
imp 301 11833
imp 2243 11834
all 11835
spec 1995 17 2660
spec 11836 6 11837
spec 11832 1 11838
mp 1949 11839 2660
spec 229 5 2660
mp 2091 11840 11841
mp 2118 11842 2660
= 2096 0
imp 11844 191
= 219 1012
imp 11846 89
all 11847
imp 11848 89
s 360
= 8 11850
imp 11851 89
all 11852
imp 11853 89
s 11850
+ 11855 1
= 11856 1088
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 11854 11861
imp 11862 89
imp 11863 89
imp 11491 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11849 11869
imp 2243 11870
imp 11871 89
imp 11845 11872
imp 11873 89
imp 11874 89
imp 11477 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 2008 2086
imp 11762 2086
= 169 7293
imp 11883 89
all 11884
imp 11885 89
imp 11886 1266
all 11887
all 11888
* 11850 5
s 11890
= 380 11891
imp 11892 89
all 11893
imp 11894 89
* 1 11891
+ 11896 112
= 17 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11895 11902
imp 11903 89
imp 11904 89
imp 11889 11905
imp 11906 89
imp 11907 89
imp 466 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 11781
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11767 11921
imp 2004 11922
imp 11923 89
imp 11882 11924
imp 11925 89
imp 11926 89
imp 11881 11927
imp 11928 89
spec 11878 6 2660
imp 2248 11802
imp 191 11802
= 380 8411
imp 11933 89
all 11934
imp 11935 89
+ 8416 112
= 17 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11936 11942
imp 11943 89
imp 11944 89
imp 10423 11945
imp 11946 89
imp 11947 89
imp 466 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
= 169 1088
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 204 11961
imp 11962 89
imp 11963 89
imp 11956 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 223 11969
imp 2243 11970
imp 11971 89
imp 11932 11972
imp 11973 89
imp 11974 89
imp 11931 11975
imp 11976 89
+ 1969 1
= 11978 2096
imp 11979 89
all 11980
imp 11981 89
* 17 359
+ 11983 1
= 11984 5
imp 11985 89
all 11986
imp 11987 89
= 8 11983
imp 11989 89
all 11990
imp 11991 89
= 1969 1
imp 11992 11993
imp 11988 11994
spec 214 1209 2660
spec 11995 489 11996
= 11773 5
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 12002 11771
spec 1999 489 2660
spec 12003 1209 12004
mp 11684 12005 2660
mp 11982 11997 12006
mp 2101 12007 2660
imp 1005 1178
all 12009
all 12010
* 112 750
s 12012
+ 12013 1
= 12014 1014
imp 12015 89
all 12016
imp 12017 89
+ 1019 12012
= 17 12019
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12018 12024
imp 12025 89
imp 12026 89
imp 12011 12027
imp 12028 89
imp 12029 89
imp 466 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 11916 11977
imp 2243 12039
imp 8961 269
imp 1162 8978
all 12042
all 12043
imp 12044 1197
imp 12045 89
imp 12046 89
imp 466 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
= 169 970
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 204 12060
imp 12061 89
imp 12062 89
imp 12055 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 223 12068
imp 8957 12069
imp 12070 89
imp 2055 12071
imp 12072 89
imp 12073 89
imp 12041 12074
imp 12075 89
imp 11491 12076
imp 8957 12077
all 12078
spec 2080 112 2660
spec 12079 6 12080
spec 12040 1209 12081
mp 2004 12082 2660
* 112 757
s 12084
+ 12085 1
= 12086 11891
imp 12087 89
all 12088
imp 12089 89
+ 11896 12084
= 17 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 12090 12096
imp 12097 89
imp 12098 89
imp 11889 12099
imp 12100 89
imp 12101 89
imp 466 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 2023 12110
imp 1005 2265
all 12112
all 12113
= 10426 1014
imp 12115 89
all 12116
imp 12117 89
+ 1019 10424
= 17 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12118 12124
imp 12125 89
imp 12126 89
imp 12114 12127
imp 12128 89
imp 12129 89
imp 466 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 11491 12138
all 12139
spec 1042 112 2660
spec 12140 5 12141
spec 12111 1 12142
mp 1968 12143 2660
mp 12038 12083 12144
subst 11977 1209 489 12008 12145
mp 11929 11930 12146
intro 12147
mp 11880 2660 12148
intro 12149
imp 11762 269
imp 2023 11781
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 11767 12156
imp 2004 12157
imp 12158 89
imp 12151 12159
imp 12160 89
imp 12161 89
imp 2009 12162
imp 12163 89
spec 11878 5 2660
imp 11844 268
imp 2292 11864
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 11849 12171
imp 2243 12172
imp 12173 89
imp 12166 12174
imp 12175 89
imp 12176 89
imp 2249 12177
imp 12178 89
imp 11777 12179
imp 11771 12180
imp 2023 12181
imp 11849 12182
imp 2243 12183
= 219 11850
imp 12185 89
all 12186
imp 12187 89
= 1012 0
imp 12189 269
= 8 8409
imp 12191 89
all 12192
imp 12193 89
s 8409
+ 12195 1
= 12196 970
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 12194 12201
imp 12202 89
imp 12203 89
imp 12055 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12188 12209
imp 8957 12210
imp 12211 89
imp 12190 12212
imp 12213 89
imp 12214 89
imp 12041 12215
imp 12216 89
imp 11860 12217
imp 11854 12218
imp 11491 12219
imp 12188 12220
imp 8957 12221
all 12222
= 380 970
imp 12224 89
all 12225
imp 12226 89
imp 9045 269
= 358 1163
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 614 12233
imp 12234 89
imp 12235 89
imp 10796 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 274 12241
imp 9040 12242
imp 12243 89
imp 270 12244
imp 12245 89
imp 12246 89
imp 12228 12247
imp 12248 89
imp 12227 12249
imp 552 12250
imp 9115 12251
imp 274 12252
imp 9040 12253
all 12254
all 12255
spec 2052 112 2660
spec 12256 489 12257
spec 12223 5 12258
spec 12184 1 12259
mp 2004 12260 2660
spec 229 168 2660
mp 11767 12261 12262
mp 1968 12263 2660
= 380 2096
imp 12265 89
all 12266
imp 12267 89
= 25 357
imp 12269 89
all 12270
imp 12271 89
imp 2325 108
imp 12272 12273
spec 125 1 2660
spec 124 168 12275
spec 12274 489 12276
mp 2095 12277 2660
spec 102 168 2660
mp 12268 12278 12279
mp 11677 12264 12280
mp 11683 12281 2660
mp 12164 12165 12282
intro 12283
mp 11880 2660 12284
intro 12285
mp 11684 12150 12286
intro 12287
dne 12288
intro 12289
mp 2101 2660 2660
intro 12291
intro 12292
mp 2103 2660 12293
intro 12294
dne 12295
mp 2101 12290 12296
intro 12297
mp 2095 2660 2660
intro 12299
intro 12300
mp 2103 2660 12301
intro 12302
dne 12303
mp 2095 12298 12304
intro 12305
mp 2104 2660 2660
intro 12307
intro 12308
mp 2106 2660 12309
intro 12310
dne 12311
mp 2104 12306 12312
intro 12313
mp 1968 2660 2660
intro 12315
intro 12316
mp 2106 2660 12317
intro 12318
dne 12319
mp 1968 12314 12320
intro 12321
mp 2107 12322 2660
mp 11880 2660 12323
intro 12324
gen 12325
mp 2109 11843 12326
intro 12327
dne 12328
mp 11797 2660 12329
intro 12330
gen 12331
mp 2120 2660 12332
intro 12333
dne 12334
intro 12335
gen 12336
mp 11705 11761 12337
intro 12338
gen 12339
mp 2124 11666 12340
intro 12341
= 7 1921
imp 12343 89
all 12344
imp 12345 89
imp 2008 268
imp 269 268
imp 2194 2281
imp 12349 89
imp 12350 89
imp 466 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
= 380 486
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 552 12364
imp 12365 89
imp 12366 89
imp 12359 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 301 12372
imp 2004 12373
imp 12374 89
imp 12348 12375
imp 12376 89
imp 12377 89
imp 12347 12378
imp 12379 89
imp 2059 12380
imp 204 12381
imp 1208 12382
imp 301 12383
imp 2004 12384
imp 2248 269
= 358 1088
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 614 12391
imp 12392 89
imp 12393 89
imp 9031 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 274 12399
imp 2243 12400
imp 12401 89
imp 270 12402
imp 12403 89
imp 12404 89
imp 12386 12405
imp 12406 89
imp 12363 12407
imp 552 12408
imp 1280 12409
imp 274 12410
imp 2243 12411
all 12412
= 358 970
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 614 12418
imp 12419 89
imp 12420 89
imp 12055 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 274 12426
imp 8957 12427
imp 12428 89
imp 270 12429
imp 12430 89
imp 12431 89
imp 12041 12432
imp 12433 89
imp 11495 12434
imp 552 12435
imp 11491 12436
imp 274 12437
imp 8957 12438
all 12439
all 12440
spec 2052 17 2660
spec 12441 1 12442
spec 12413 5 12443
spec 12385 1 12444
mp 1949 12445 2660
imp 1208 223
imp 1280 223
all 12448
spec 1388 17 2660
spec 9647 17 9652
mp 1695 12451 9654
mp 1949 12452 2660
mp 274 12450 12453
spec 12449 5 12454
spec 12447 1 12455
mp 1000 12456 2660
mp 223 12446 12457
mp 1000 12458 2660
spec 92 1 2660
mp 92 12459 12460
+ 453 1
= 12462 1921
imp 12463 89
all 12464
imp 12465 89
= 7 453
imp 12467 89
all 12468
imp 12469 89
= 169 6281
imp 12471 89
all 12472
imp 12473 89
= 6282 5
imp 12475 89
all 12476
imp 12477 89
imp 12478 186
imp 12474 12479
* 1 17
s 55
spec 5905 12482 5906
spec 12480 12481 12483
= 193 12482
= 6 1
imp 12486 186
spec 110 193 2660
spec 12487 12482 12488
= 1 453
= 453 1
spec 15 1 2660
spec 14 51 12492
= 1 10083
= 10083 1
s 7114
= 10091 193
add0 1
law 12498
refl 12496
law 12500
subst 12497 7114 1 12499 12501
addS 1 0
law 12503
subst 12495 12496 193 12502 12504
refl 11433
law 12506
subst 12494 11433 193 12505 12507
= 453 193
spec 56 1 2660
refl 12482
law 12511
subst 12509 55 1 12510 12512
subst 12491 193 11433 12508 12513
subst 12491 11433 219 12493 12514
subst 12490 12482 219 12515 12512
subst 12486 11433 219 12493 12508
subst 12486 219 12482 12516 12517
mp 12485 12489 12518
mp 12470 12484 12519
= 1070 1921
imp 12521 89
all 12522
imp 12523 89
= 12462 148
imp 12525 89
all 12526
imp 12527 89
= 6282 146
imp 12529 89
all 12530
imp 12531 89
imp 9732 12478
imp 12532 12533
+ 6195 1
= 12535 17
imp 12536 89
all 12537
imp 12538 89
= 12535 5
imp 12540 89
all 12541
imp 12542 89
imp 108 12543
imp 12539 12544
all 12545
spec 125 12482 2660
spec 12546 70 12547
spec 12534 12481 12548
= 6282 395
imp 12550 89
all 12551
imp 12552 89
imp 108 12553
imp 301 12554
imp 2004 12555
= 6282 8741
imp 12557 89
all 12558
imp 12559 89
imp 108 12560
imp 301 12561
imp 2243 12562
all 12563
spec 6299 17 6300
spec 12564 1 12565
spec 12556 1 12566
mp 1949 12567 2660
mp 223 12568 12457
mp 92 12569 12460
mp 12528 12549 12570
= 70 12481
spec 11298 12481 11299
spec 9951 1 9952
mp 12572 12573 12574
mp 12524 12571 12575
mp 12466 12520 12576
mp 12346 12461 12577
intro 12578
intro 12579
gen 12580
gen 12581
gen 12582
mp 2081 12342 12583
intro 12584
imp 5698 2085
imp 2243 12586
spec 11621 112 11622
spec 12587 51 12588
mp 2004 12589 2660
mp 2008 12590 2660
mp 2412 11616 12591
intro 12592
dne 12593
intro 12594
mp 2009 2660 12595
= 113 0
imp 12597 89
all 12598
imp 12599 89
imp 848 223
imp 610 12601
spec 9650 17 9651
spec 12602 0 12603
mp 274 12604 2660
imp 1766 848
spec 110 17 2660
spec 12606 0 12607
mp 268 12608 2660
mp 12600 12605 12609
mp 2134 11643 12610
intro 12611
dne 12612
intro 12613
mp 270 2660 12614
spec 2034 1 2660
mp 552 2660 2660
mp 1973 12617 2660
intro 12618
mp 1976 12315 12619
intro 12620
mp 1979 12616 12621
intro 12622
intro 12623
intro 12624
mp 2038 12615 12625
intro 12626
mp 2041 12596 12627
intro 12628
intro 12629
intro 12630
intro 12631
intro 12632
intro 12633
gen 12634
gen 12635
gen 12636
gen 12637
mp 2053 12585 12638
intro 12639
mp 186 2660 9890
intro 12641
dne 12642
intro 12643
gen 12644
gen 12645
mp 2000 12640 12646
intro 12647
mp 1987 2660 2660
intro 12649
intro 12650
mp 1989 2660 12651
intro 12652
dne 12653
mp 1984 2660 2660
intro 12655
intro 12656
mp 1986 12654 12657
intro 12658
dne 12659
mp 1949 12660 2660
mp 301 12661 2660
intro 12662
intro 12663
intro 12664
gen 12665
gen 12666
gen 12667
mp 1996 12648 12668
intro 12669
imp 1106 509
imp 12671 89
imp 12672 89
imp 466 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
= 7 6280
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 223 12686
imp 12687 89
imp 12688 89
imp 12681 12689
imp 12690 89
spec 1932 51 2660
spec 520 5 2660
mp 12681 2660 12693
mp 223 2660 2660
= 1 6280
spec 56 5 2660
refl 452
law 12698
subst 12696 452 5 12697 12699
subst 186 5 452 12700 2660
mp 12685 12695 12701
intro 12702
mp 12688 12694 12703
intro 12704
mp 12691 12692 12705
intro 12706
intro 12707
intro 12708
mp 1936 11615 12709
intro 12710
mp 1939 11614 12711
intro 12712
intro 12713
gen 12714
gen 12715
mp 1945 12670 12716
intro 12717
imp 1864 1103
all 12719
all 12720
imp 12721 1883
imp 12722 89
imp 12723 89
imp 466 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
* 112 127
s 12733
+ 12734 1
= 12735 1869
imp 12736 89
all 12737
imp 12738 89
+ 1874 12733
= 17 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12739 12745
imp 12746 89
imp 12747 89
imp 12721 12748
imp 12749 89
imp 12750 89
imp 466 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 1130 12759
spec 1042 1 2660
spec 1041 0 12761
spec 12760 51 12762
spec 520 1 2660
mp 520 12763 12764
subst 12732 55 1 12510 12765
gen 12766
mp 1895 12718 12767
intro 12768
+ 2769 1390
= 169 12770
imp 12771 89
all 12772
imp 12773 89
imp 12774 1410
all 12775
all 12776
+ 3650 1416
s 12778
* 12779 5
s 12780
= 380 12781
imp 12782 89
all 12783
imp 12784 89
* 1 12781
+ 12786 112
= 17 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12785 12792
imp 12793 89
imp 12794 89
imp 12777 12795
imp 12796 89
imp 12797 89
imp 466 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
+ 1416 750
spec 7325 12809 7326
= 254 1639
imp 12811 89
imp 253 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 301 12817
imp 12818 89
imp 297 12819
imp 12820 89
imp 12821 89
all 12822
= 254 2769
imp 12824 89
imp 253 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 301 12830
imp 12831 89
imp 297 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
spec 309 1648 2660
spec 12837 1 12838
+ 2861 1639
= 169 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 1410
all 12845
all 12846
+ 2765 1648
s 12848
* 12849 5
s 12850
= 380 12851
imp 12852 89
all 12853
imp 12854 89
* 1 12851
+ 12856 112
= 17 12857
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 12855 12862
imp 12863 89
imp 12864 89
imp 12847 12865
imp 12866 89
imp 12867 89
imp 466 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
spec 7325 1649 7326
= 254 2765
imp 12880 89
imp 253 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 301 12886
imp 12887 89
imp 297 12888
imp 12889 89
imp 12890 89
all 12891
= 254 2775
imp 12893 89
imp 253 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 301 12899
imp 12900 89
imp 297 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
spec 309 1639 2660
spec 12906 1 12907
= 902 359
= 935 750
= 750 5
imp 1689 12911
= 7464 450
imp 12913 89
all 12914
imp 12915 89
+ 1700 757
= 12917 17
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 12916 12922
imp 12923 89
imp 1695 12924
imp 12925 89
imp 12912 12926
imp 12927 89
= 757 17
imp 1689 12929
= 3611 112
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 3610 12935
imp 12936 89
imp 1695 12937
imp 12938 89
imp 12930 12939
imp 12940 89
imp 2743 5414
imp 12941 12942
imp 4333 104
imp 3623 12944
all 12945
imp 268 3972
= 1051 359
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 952 12952
imp 12953 89
imp 274 12954
imp 12955 89
imp 12947 12956
imp 12957 89
imp 268 5950
= 314 359
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 253 12964
imp 12965 89
imp 274 12966
imp 12967 89
imp 12959 12968
imp 12969 89
imp 12970 104
imp 12958 12971
all 12972
all 12973
spec 1067 5 2660
spec 12974 450 12975
spec 12946 750 12976
spec 12943 1 12977
imp 1689 5414
= 3611 5
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 3610 12984
imp 12985 89
imp 1695 12986
imp 12987 89
imp 12979 12988
imp 12989 89
= 280 2775
imp 12991 89
imp 278 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 274 12997
imp 12998 89
imp 270 12999
imp 13000 89
+ 3036 2765
= 169 13002
imp 13003 89
all 13004
imp 13005 89
imp 13006 1410
all 13007
all 13008
s 12840
* 13010 5
s 13011
= 1589 13012
imp 13013 89
all 13014
imp 13015 89
* 1 13012
+ 13017 359
= 17 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 13016 13023
imp 13024 89
imp 13025 89
imp 13009 13026
imp 13027 89
imp 13028 89
imp 466 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 3197 2705
= 7 1416
imp 13039 89
all 13040
imp 13041 89
* 935 902
+ 13043 1
= 13044 3650
imp 13045 89
imp 13042 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 9557 13051
imp 13052 89
imp 13038 13053
imp 13054 89
+ 7465 1
= 13056 3882
imp 13057 89
all 13058
imp 13059 89
+ 3887 1469
= 17 13061
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 13060 13066
imp 13067 89
imp 13068 89
imp 3878 13069
imp 13070 89
imp 13071 89
imp 466 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 4557 4246
* 2769 3650
+ 13082 1
= 13083 2775
imp 13084 89
imp 4566 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 4562 13090
imp 13091 89
imp 13081 13092
imp 13093 89
+ 4529 1
= 13095 4676
imp 13096 89
all 13097
imp 13098 89
+ 4681 2861
= 17 13100
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
imp 13099 13105
imp 13106 89
imp 13107 89
imp 4672 13108
imp 13109 89
imp 13110 89
imp 466 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
= 2769 0
imp 13120 4413
= 219 2765
imp 13122 89
all 13123
imp 13124 89
= 7 2775
imp 13126 89
all 13127
imp 13128 89
* 2765 1639
+ 13130 1
= 13131 2861
imp 13132 89
imp 13129 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13125 13138
imp 13139 89
imp 13121 13140
imp 13141 89
= 3684 4052
imp 13143 89
all 13144
imp 13145 89
+ 4057 1390
= 17 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
imp 13154 89
imp 4048 13155
imp 13156 89
imp 13157 89
imp 466 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
= 3635 1639
imp 13167 89
imp 3633 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 3629 13173
imp 13174 89
imp 3625 13175
imp 13176 89
+ 3122 2775
= 169 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 1410
all 13183
all 13184
+ 2950 2769
s 13186
* 13187 5
s 13188
= 1477 13189
imp 13190 89
all 13191
imp 13192 89
* 1 13189
+ 13194 750
= 17 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 13193 13200
imp 13201 89
imp 13202 89
imp 13185 13203
imp 13204 89
imp 13205 89
imp 466 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
= 396 2861
imp 13215 89
imp 394 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 610 13221
imp 13222 89
imp 7374 13223
imp 13224 89
imp 13225 2937
imp 13214 13226
imp 13177 13227
imp 13166 13228
imp 13142 13229
imp 13119 13230
= 169 3204
imp 13232 89
all 13233
imp 13234 89
imp 13235 1410
all 13236
all 13237
+ 4674 1
s 3036
* 13240 5
s 13241
= 13239 13242
imp 13243 89
all 13244
imp 13245 89
* 1 13242
+ 13247 2950
= 17 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13246 13253
imp 13254 89
imp 13255 89
imp 13238 13256
imp 13257 89
imp 13258 89
imp 466 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
= 2765 0
imp 13268 4557
= 219 2775
imp 13270 89
all 13271
imp 13272 89
= 7 2861
imp 13274 89
all 13275
imp 13276 89
* 2775 2769
+ 13278 1
= 13279 2950
imp 13280 89
imp 13277 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13273 13286
imp 13287 89
imp 13269 13288
imp 13289 89
= 3720 4220
imp 13291 89
all 13292
imp 13293 89
+ 4225 1648
= 17 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13294 13300
imp 13301 89
imp 13302 89
imp 4216 13303
imp 13304 89
imp 13305 89
imp 466 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
= 3788 2769
imp 13315 89
imp 3758 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 3754 13321
imp 13322 89
imp 3786 13323
imp 13324 89
+ 3204 2861
= 169 13326
imp 13327 89
all 13328
imp 13329 89
imp 13330 1410
all 13331
all 13332
s 13002
* 13334 5
s 13335
= 358 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 127
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
imp 13349 89
imp 13333 13350
imp 13351 89
imp 13352 89
imp 466 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
= 254 2950
imp 13362 89
imp 253 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 301 13368
imp 13369 89
imp 297 13370
imp 13371 89
imp 13372 5722
imp 13361 13373
imp 13325 13374
imp 13314 13375
imp 13290 13376
imp 13267 13377
all 13378
= 169 3287
imp 13380 89
all 13381
imp 13382 89
imp 13383 1410
all 13384
all 13385
+ 13240 1
s 3122
* 13388 5
s 13389
= 13387 13390
imp 13391 89
all 13392
imp 13393 89
* 1 13390
+ 13395 3036
= 17 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 13394 13401
imp 13402 89
imp 13403 89
imp 13386 13404
imp 13405 89
imp 13406 89
imp 466 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
= 2775 0
imp 13416 13120
= 219 2861
imp 13418 89
all 13419
imp 13420 89
= 7 2950
imp 13422 89
all 13423
imp 13424 89
* 2861 2765
+ 13426 1
= 13427 3036
imp 13428 89
imp 13425 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13421 13434
imp 13435 89
imp 13417 13436
imp 13437 89
= 3879 4387
imp 13439 89
all 13440
imp 13441 89
+ 4392 3650
= 17 13443
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 13442 13448
imp 13449 89
imp 13450 89
imp 4383 13451
imp 13452 89
imp 13453 89
imp 466 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 3908 268
* 1390 112
+ 13464 1
= 13465 2765
imp 13466 89
imp 3917 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
imp 3913 13472
imp 13473 89
imp 13463 13474
imp 13475 89
+ 3287 2950
= 169 13477
imp 13478 89
all 13479
imp 13480 89
imp 13481 1410
all 13482
all 13483
s 13178
* 13485 5
s 13486
= 358 13487
imp 13488 89
all 13489
imp 13490 89
* 1 13487
+ 13492 127
= 17 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13491 13498
imp 13499 89
imp 13500 89
imp 13484 13501
imp 13502 89
imp 13503 89
imp 466 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
= 254 3036
imp 13513 89
imp 253 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 301 13519
imp 13520 89
imp 297 13521
imp 13522 89
imp 13523 402
imp 13512 13524
imp 13476 13525
imp 13462 13526
imp 13438 13527
imp 13415 13528
all 13529
all 13530
= 169 3369
imp 13532 89
all 13533
imp 13534 89
imp 13535 1410
all 13536
all 13537
+ 13388 1
s 3204
* 13540 5
s 13541
= 13539 13542
imp 13543 89
all 13544
imp 13545 89
* 1 13542
+ 13547 3122
= 17 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13546 13553
imp 13554 89
imp 13555 89
imp 13538 13556
imp 13557 89
imp 13558 89
imp 466 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
= 2861 0
imp 13568 13268
= 219 2950
imp 13570 89
all 13571
imp 13572 89
= 7 3036
imp 13574 89
all 13575
imp 13576 89
* 2950 2775
+ 13578 1
= 13579 3122
imp 13580 89
imp 13577 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13573 13586
imp 13587 89
imp 13569 13588
imp 13589 89
= 1477 4531
imp 13591 89
all 13592
imp 13593 89
+ 4536 750
= 17 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13594 13600
imp 13601 89
imp 13602 89
imp 4527 13603
imp 13604 89
imp 13605 89
imp 466 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
= 1507 2775
imp 13615 89
imp 394 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 610 13621
imp 13622 89
imp 1506 13623
imp 13624 89
+ 3369 3036
= 169 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 1410
all 13631
all 13632
s 13326
* 13634 5
s 13635
= 358 13636
imp 13637 89
all 13638
imp 13639 89
* 1 13636
+ 13641 127
= 17 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13640 13647
imp 13648 89
imp 13649 89
imp 13633 13650
imp 13651 89
imp 13652 89
imp 466 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
= 254 3122
imp 13662 89
imp 253 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 301 13668
imp 13669 89
imp 297 13670
imp 13671 89
imp 13672 402
imp 13661 13673
imp 13625 13674
imp 13614 13675
imp 13590 13676
imp 13567 13677
all 13678
all 13679
all 13680
= 169 3442
imp 13682 89
all 13683
imp 13684 89
imp 13685 1410
all 13686
all 13687
+ 13540 1
s 3287
* 13690 5
s 13691
= 13689 13692
imp 13693 89
all 13694
imp 13695 89
* 1 13692
+ 13697 3204
= 17 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 13696 13703
imp 13704 89
imp 13705 89
imp 13688 13706
imp 13707 89
imp 13708 89
imp 466 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
= 2950 0
imp 13718 1446
= 219 3036
imp 13720 89
all 13721
imp 13722 89
= 7 3122
imp 13724 89
all 13725
imp 13726 89
* 3036 359
+ 13728 1
= 13729 3204
imp 13730 89
imp 13727 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13723 13736
imp 13737 89
imp 13719 13738
imp 13739 89
= 1477 4676
imp 13741 89
all 13742
imp 13743 89
+ 4681 750
= 17 13745
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 13744 13750
imp 13751 89
imp 13752 89
imp 4672 13753
imp 13754 89
imp 13755 89
imp 466 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
+ 3442 3122
= 169 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 1410
all 13770
all 13771
s 13477
* 13773 5
s 13774
= 358 13775
imp 13776 89
all 13777
imp 13778 89
* 1 13775
+ 13780 127
= 17 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
imp 13788 89
imp 13772 13789
imp 13790 89
imp 13791 89
imp 466 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
= 254 3204
imp 13801 89
imp 253 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 301 13807
imp 13808 89
imp 297 13809
imp 13810 89
imp 13811 402
imp 13800 13812
imp 1518 13813
imp 13764 13814
imp 13740 13815
imp 13717 13816
all 13817
all 13818
all 13819
all 13820
= 169 3498
imp 13822 89
all 13823
imp 13824 89
imp 13825 1410
all 13826
all 13827
s 3369
* 13829 5
s 13830
= 1415 13831
imp 13832 89
all 13833
imp 13834 89
* 1 13831
+ 13836 902
= 17 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13835 13842
imp 13843 89
imp 13844 89
imp 13828 13845
imp 13846 89
imp 13847 89
imp 466 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
all 13854
imp 13855 89
= 1457 3287
imp 13857 89
imp 1455 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 1451 13863
imp 13864 89
imp 1447 13865
imp 13866 89
= 1477 13242
imp 13868 89
all 13869
imp 13870 89
+ 13247 750
= 17 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13871 13877
imp 13878 89
imp 13879 89
imp 13238 13880
imp 13881 89
imp 13882 89
imp 466 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
+ 3498 3204
= 169 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 1410
all 13897
all 13898
s 13626
* 13900 5
s 13901
= 358 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 127
= 17 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
imp 13915 89
imp 13899 13916
imp 13917 89
imp 13918 89
imp 466 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
= 254 3287
imp 13928 89
imp 253 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 301 13934
imp 13935 89
imp 297 13936
imp 13937 89
imp 13938 402
imp 13927 13939
imp 1518 13940
imp 13891 13941
imp 13867 13942
imp 13856 13943
all 13944
all 13945
all 13946
all 13947
all 13948
v n28
= 169 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 1410
all 13955
all 13956
s 3442
* 13958 5
s 13959
= 1415 13960
imp 13961 89
all 13962
imp 13963 89
* 1 13960
+ 13965 902
= 17 13966
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 13964 13971
imp 13972 89
imp 13973 89
imp 13957 13974
imp 13975 89
imp 13976 89
imp 466 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
= 1457 3369
imp 13986 89
imp 1455 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 1451 13992
imp 13993 89
imp 1447 13994
imp 13995 89
+ 13950 1469
= 169 13997
imp 13998 89
all 13999
imp 14000 89
imp 14001 1410
all 14002
all 14003
+ 3442 935
s 14005
* 14006 5
s 14007
= 358 14008
imp 14009 89
all 14010
imp 14011 89
* 1 14008
+ 14013 127
= 17 14014
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14012 14019
imp 14020 89
imp 14021 89
imp 14004 14022
imp 14023 89
imp 14024 89
imp 466 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
= 254 3369
imp 14034 89
imp 253 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 301 14040
imp 14041 89
imp 297 14042
imp 14043 89
imp 14044 402
imp 14033 14045
imp 1518 14046
imp 1505 14047
imp 13996 14048
imp 13985 14049
all 14050
all 14051
all 14052
all 14053
all 14054
all 14055
= 1457 3442
imp 14057 89
imp 1455 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
imp 1451 14063
imp 14064 89
imp 1447 14065
imp 14066 89
= 254 3442
imp 14068 89
imp 253 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 301 14074
imp 14075 89
imp 297 14076
imp 14077 89
imp 14078 402
imp 1555 14079
imp 1518 14080
imp 1505 14081
imp 14067 14082
imp 1444 14083
all 14084
all 14085
all 14086
all 14087
all 14088
all 14089
all 14090
spec 1580 2765 2660
spec 14091 2769 14092
spec 14056 1390 14093
spec 13949 1639 14094
spec 13821 1648 14095
spec 13681 902 14096
spec 13531 757 14097
spec 13379 17 14098
spec 13231 5 14099
mp 4556 14100 2660
mp 13094 14101 2660
mp 13080 14102 2660
mp 13055 14103 2660
mp 13037 14104 2660
mp 13001 14105 2660
subst 12990 757 5 14106 2660
mp 12928 12978 14107
mp 1765 14108 2660
subst 2599 750 1 14109 5597
= 1457 2861
imp 14111 89
imp 1455 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 1451 14117
imp 14118 89
imp 1447 14119
imp 14120 89
= 1415 13012
imp 14122 89
all 14123
imp 14124 89
+ 13017 902
= 17 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
imp 14133 89
imp 13009 14134
imp 14135 89
imp 14136 89
imp 466 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
= 4673 13189
imp 14146 89
all 14147
imp 14148 89
+ 13194 935
= 17 14150
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 14149 14155
imp 14156 89
imp 14157 89
imp 13185 14158
imp 14159 89
imp 14160 89
imp 466 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
= 4704 2950
imp 14170 89
imp 2672 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 2668 14176
imp 14177 89
imp 4702 14178
imp 14179 89
= 1507 2861
imp 14181 89
imp 394 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 610 14187
imp 14188 89
imp 1506 14189
imp 14190 89
imp 2743 5699
imp 14191 14192
imp 13214 14193
imp 4928 14194
imp 14180 14195
imp 14169 14196
= 5365 13336
imp 14198 89
all 14199
imp 14200 89
+ 13341 1416
= 17 14202
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14201 14207
imp 14208 89
imp 14209 89
imp 13333 14210
imp 14211 89
imp 14212 89
imp 466 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 2705 2663
* 902 757
+ 14223 1
= 14224 3036
imp 14225 89
imp 2714 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 2710 14231
imp 14232 89
imp 14222 14233
imp 14234 89
= 359 750
imp 1689 14236
= 1477 450
imp 14238 89
all 14239
imp 14240 89
+ 1700 750
= 14242 757
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
imp 1695 14249
imp 14250 89
imp 14237 14251
imp 14252 89
= 7464 13336
imp 14254 89
all 14255
imp 14256 89
+ 13341 757
= 17 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14257 14263
imp 14264 89
imp 14265 89
imp 13333 14266
imp 14267 89
imp 14268 89
imp 466 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
= 8105 2950
imp 14278 89
imp 7497 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 2230 14284
imp 14285 89
imp 8103 14286
imp 14287 89
imp 1765 8928
imp 14288 14289
imp 14277 14290
imp 14253 14291
imp 14235 14292
imp 14221 14293
all 14294
= 13056 13487
imp 14296 89
all 14297
imp 14298 89
+ 13492 1469
= 17 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 14299 14305
imp 14306 89
imp 14307 89
imp 13484 14308
imp 14309 89
imp 14310 89
imp 466 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
= 13044 3122
imp 14320 89
imp 13042 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 9557 14326
imp 14327 89
imp 13038 14328
imp 14329 89
= 750 757
imp 1689 14331
= 12917 902
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 12916 14337
imp 14338 89
imp 1695 14339
imp 14340 89
imp 14332 14341
imp 14342 89
= 1589 13487
imp 14344 89
all 14345
imp 14346 89
+ 13492 359
= 17 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
imp 14355 89
imp 13484 14356
imp 14357 89
imp 14358 89
imp 466 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
= 280 3036
imp 14368 89
imp 278 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 274 14374
imp 14375 89
imp 270 14376
imp 14377 89
imp 1765 5985
imp 14378 14379
imp 14367 14380
imp 14343 14381
imp 14330 14382
imp 14319 14383
all 14384
all 14385
= 3684 13636
imp 14387 89
all 14388
imp 14389 89
+ 13641 1390
= 17 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14390 14396
imp 14397 89
imp 14398 89
imp 13633 14399
imp 14400 89
imp 14401 89
imp 466 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
= 3635 3204
imp 14411 89
imp 3633 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 3629 14417
imp 14418 89
imp 3625 14419
imp 14420 89
= 112 902
imp 1689 14422
= 1701 935
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 1699 14428
imp 14429 89
imp 1695 14430
imp 14431 89
imp 14423 14432
imp 14433 89
= 1589 13636
imp 14435 89
all 14436
imp 14437 89
+ 13641 359
= 17 14439
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 14438 14444
imp 14445 89
imp 14446 89
imp 13633 14447
imp 14448 89
imp 14449 89
imp 466 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
= 280 3122
imp 14459 89
imp 278 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 274 14465
imp 14466 89
imp 270 14467
imp 14468 89
imp 14469 1767
imp 14458 14470
imp 14434 14471
imp 14421 14472
imp 14410 14473
all 14474
all 14475
all 14476
= 3720 13775
imp 14478 89
all 14479
imp 14480 89
+ 13780 1648
= 17 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14481 14487
imp 14488 89
imp 14489 89
imp 13772 14490
imp 14491 89
imp 14492 89
imp 466 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
= 3760 3287
imp 14502 89
imp 3758 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 3754 14508
imp 14509 89
imp 3750 14510
imp 14511 89
= 1589 13775
imp 14513 89
all 14514
imp 14515 89
+ 13780 359
= 17 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 14516 14522
imp 14523 89
imp 14524 89
imp 13772 14525
imp 14526 89
imp 14527 89
imp 466 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
= 280 3204
imp 14537 89
imp 278 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 274 14543
imp 14544 89
imp 270 14545
imp 14546 89
imp 14547 1767
imp 14536 14548
imp 1712 14549
imp 14512 14550
imp 14501 14551
all 14552
all 14553
all 14554
all 14555
= 1415 13902
imp 14557 89
all 14558
imp 14559 89
+ 13907 902
= 17 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14560 14566
imp 14567 89
imp 14568 89
imp 13899 14569
imp 14570 89
imp 14571 89
imp 466 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
= 1589 13902
imp 14581 89
all 14582
imp 14583 89
+ 13907 359
= 17 14585
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 14584 14590
imp 14591 89
imp 14592 89
imp 13899 14593
imp 14594 89
imp 14595 89
imp 466 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
= 280 3287
imp 14605 89
imp 278 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 274 14611
imp 14612 89
imp 270 14613
imp 14614 89
imp 14615 1767
imp 14604 14616
imp 1712 14617
imp 13996 14618
imp 14580 14619
all 14620
all 14621
all 14622
all 14623
all 14624
= 1415 14008
imp 14626 89
all 14627
imp 14628 89
+ 14013 902
= 17 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14629 14635
imp 14636 89
imp 14637 89
imp 14004 14638
imp 14639 89
imp 14640 89
imp 466 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
= 1589 14008
imp 14650 89
all 14651
imp 14652 89
+ 14013 359
= 17 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14653 14659
imp 14660 89
imp 14661 89
imp 14004 14662
imp 14663 89
imp 14664 89
imp 466 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
= 280 3369
imp 14674 89
imp 278 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 274 14680
imp 14681 89
imp 270 14682
imp 14683 89
imp 14684 1767
imp 14673 14685
imp 1712 14686
imp 14067 14687
imp 14649 14688
all 14689
all 14690
all 14691
all 14692
all 14693
all 14694
spec 14695 1390 2660
spec 14625 359 14696
spec 14556 127 14697
spec 14477 112 14698
spec 14386 17 14699
spec 14295 5 14700
spec 14197 1 14701
mp 14145 14702 2660
mp 14121 14703 2660
mp 1712 14704 2660
mp 13037 14705 2660
mp 13001 14706 2660
mp 1765 14707 2660
subst 5699 1 750 14110 14708
= 935 127
imp 1689 14710
= 5365 450
imp 14712 89
all 14713
imp 14714 89
+ 1700 1416
= 14716 359
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
imp 14715 14721
imp 14722 89
imp 1695 14723
imp 14724 89
imp 14711 14725
imp 14726 89
= 1416 359
imp 1689 14728
= 13056 450
imp 14730 89
all 14731
imp 14732 89
+ 1700 1469
= 14734 750
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
imp 14733 14739
imp 14740 89
imp 1695 14741
imp 14742 89
imp 14729 14743
imp 14744 89
imp 6030 5750
imp 14745 14746
imp 4968 104
imp 4321 14748
all 14749
= 1051 902
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
imp 952 14755
imp 14756 89
imp 274 14757
imp 14758 89
imp 2559 14759
imp 14760 89
imp 6060 104
imp 14761 14762
all 14763
all 14764
spec 1067 127 2660
spec 14765 450 14766
spec 14750 935 14767
spec 14747 112 14768
imp 1689 5750
= 14734 5
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14733 14775
imp 14776 89
imp 1695 14777
imp 14778 89
imp 14770 14779
imp 14780 89
imp 4557 4413
* 2769 1639
+ 14783 1
= 14784 2861
imp 14785 89
imp 4566 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 4562 14791
imp 14792 89
imp 14782 14793
imp 14794 89
imp 13120 4557
* 2765 2769
+ 14797 1
= 14798 2950
imp 14799 89
imp 13129 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 13125 14805
imp 14806 89
imp 14796 14807
imp 14808 89
= 2674 2950
imp 14810 89
imp 2672 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 2668 14816
imp 14817 89
imp 2664 14818
imp 14819 89
= 1469 1
imp 14820 14821
imp 14169 14822
imp 4128 14823
imp 4077 14824
imp 14809 14825
imp 13119 14826
imp 13268 13120
* 2775 2765
+ 14829 1
= 14830 3036
imp 14831 89
imp 13277 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 13273 14837
imp 14838 89
imp 14828 14839
imp 14840 89
imp 4246 4078
* 3650 1648
+ 14843 1
= 14844 2765
imp 14845 89
imp 4255 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 4251 14851
imp 14852 89
imp 14842 14853
imp 14854 89
= 1390 1
imp 13523 14856
imp 13361 14857
imp 14855 14858
imp 4245 14859
imp 14841 14860
imp 13267 14861
all 14862
imp 13416 13268
* 2861 2775
+ 14865 1
= 14866 3122
imp 14867 89
imp 13425 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 13421 14873
imp 14874 89
imp 14864 14875
imp 14876 89
imp 4413 268
* 1639 112
+ 14879 1
= 14880 2775
imp 14881 89
imp 4422 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 4418 14887
imp 14888 89
imp 14878 14889
imp 14890 89
imp 13512 13673
imp 14891 14892
imp 4412 14893
imp 14877 14894
imp 13415 14895
all 14896
all 14897
imp 13568 13416
* 2950 2861
+ 14900 1
= 14901 3204
imp 14902 89
imp 13577 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 13573 14908
imp 14909 89
imp 14899 14910
imp 14911 89
imp 13661 13812
imp 14191 14913
imp 13614 14914
imp 14912 14915
imp 13567 14916
all 14917
all 14918
all 14919
= 13729 3287
imp 14921 89
imp 13727 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 13723 14927
imp 14928 89
imp 13719 14929
imp 14930 89
imp 13800 13939
imp 1518 14932
imp 13764 14933
imp 14931 14934
imp 13717 14935
all 14936
all 14937
all 14938
all 14939
imp 13927 14045
imp 1518 14941
imp 13891 14942
imp 13996 14943
imp 13856 14944
all 14945
all 14946
all 14947
all 14948
all 14949
imp 14033 14079
imp 1518 14951
imp 1505 14952
imp 14067 14953
imp 13985 14954
all 14955
all 14956
all 14957
all 14958
all 14959
all 14960
= 1457 3498
imp 14962 89
imp 1455 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 1451 14968
imp 14969 89
imp 1447 14970
imp 14971 89
= 254 3498
imp 14973 89
imp 253 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 301 14979
imp 14980 89
imp 297 14981
imp 14982 89
imp 14983 402
imp 1555 14984
imp 1518 14985
imp 1505 14986
imp 14972 14987
imp 1444 14988
all 14989
all 14990
all 14991
all 14992
all 14993
all 14994
all 14995
spec 1580 2775 2660
spec 14996 2769 14997
spec 14961 1390 14998
spec 14950 1639 14999
spec 14940 3650 15000
spec 14920 1469 15001
spec 14898 1416 15002
spec 14863 359 15003
spec 14827 127 15004
mp 4556 15005 2660
mp 14795 15006 2660
mp 3907 15007 2660
mp 3958 15008 2660
mp 14145 15009 2660
mp 14121 15010 2660
subst 14781 1416 127 15011 2660
mp 14727 14769 15012
mp 1712 15013 2660
subst 5750 112 750 14709 15014
mp 12910 2660 15015
intro 15016
gen 15017
mp 7334 7336 15018
intro 15019
dne 15020
mp 12909 2660 15021
intro 15022
gen 15023
mp 12892 12908 15024
intro 15025
dne 15026
mp 2764 2660 15027
intro 15028
gen 15029
mp 12878 12879 15030
intro 15031
dne 15032
mp 2763 2660 15033
intro 15034
gen 15035
mp 7334 7336 15036
intro 15037
dne 15038
mp 2731 2660 15039
intro 15040
gen 15041
mp 12823 12839 15042
intro 15043
dne 15044
mp 2704 2660 15045
intro 15046
gen 15047
mp 12808 12810 15048
intro 15049
dne 15050
intro 15051
intro 15052
intro 15053
intro 15054
intro 15055
intro 15056
gen 15057
gen 15058
gen 15059
gen 15060
gen 15061
gen 15062
gen 15063
intro 15064
intro 15065
intro 15066
intro 15067
gen 15068
gen 15069
gen 15070
gen 15071
gen 15072
gen 15073
mp 1860 12769 15074
intro 15075
= 9960 935
imp 15077 89
imp 253 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 301 15083
imp 15084 89
imp 12348 15085
imp 15086 89
imp 268 1328
+ 12733 1
= 15089 1416
imp 15090 89
imp 278 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 274 15096
imp 15097 89
imp 15088 15098
imp 15099 89
= 1070 1416
imp 15101 89
imp 278 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 274 15107
imp 15108 89
imp 1069 15109
imp 15110 89
imp 15111 1766
imp 15100 15112
= 147 1469
imp 15114 89
imp 394 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 610 15120
imp 15121 89
imp 1329 15122
imp 15123 89
= 396 1469
imp 15125 89
imp 394 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 610 15131
imp 15132 89
imp 7374 15133
imp 15134 89
imp 15135 104
imp 15124 15136
all 15137
= 1070 1390
imp 15139 89
imp 278 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 274 15145
imp 15146 89
imp 1069 15147
imp 15148 89
imp 15149 104
imp 1747 15150
all 15151
all 15152
spec 1086 902 2660
spec 15153 5 15154
spec 15138 17 15155
spec 15113 1 15156
imp 191 1328
= 11978 1416
imp 15159 89
imp 336 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 223 15165
imp 15166 89
imp 15158 15167
imp 15168 89
* 902 750
s 15170
+ 15171 1
= 15172 1530
imp 15173 89
all 15174
imp 15175 89
+ 1535 15170
= 17 15177
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 15176 15182
imp 15183 89
imp 15184 89
imp 1526 15185
imp 15186 89
imp 15187 89
imp 466 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
+ 1648 1390
= 169 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 1410
all 15202
all 15203
+ 1469 1416
s 15205
* 15206 5
s 15207
= 1589 15208
imp 15209 89
all 15210
imp 15211 89
* 1 15208
+ 15213 359
= 17 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 15212 15219
imp 15220 89
imp 15221 89
imp 15204 15222
imp 15223 89
imp 15224 89
imp 466 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
= 380 15208
imp 15234 89
all 15235
imp 15236 89
+ 15213 112
= 17 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 15237 15243
imp 15244 89
imp 15245 89
imp 15204 15246
imp 15247 89
imp 15248 89
imp 466 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15257 402
imp 15233 15258
+ 3650 1648
= 169 15260
imp 15261 89
all 15262
imp 15263 89
imp 15264 1410
all 15265
all 15266
s 1519
* 15268 5
s 15269
= 358 15270
imp 15271 89
all 15272
imp 15273 89
* 1 15270
+ 15275 127
= 17 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15274 15281
imp 15282 89
imp 15283 89
imp 15267 15284
imp 15285 89
imp 15286 89
imp 466 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
= 380 15270
imp 15296 89
all 15297
imp 15298 89
+ 15275 112
= 17 15300
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15299 15305
imp 15306 89
imp 15307 89
imp 15267 15308
imp 15309 89
imp 15310 89
imp 466 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 15319 104
imp 15295 15320
all 15321
+ 757 750
spec 5496 15323 5497
spec 15322 5 15324
spec 15259 1289 15325
mp 1555 15326 2660
= 380 1419
imp 15328 89
all 15329
imp 15330 89
+ 1424 112
= 17 15332
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
imp 15331 15337
imp 15338 89
imp 15339 89
imp 1413 15340
imp 15341 89
imp 15342 89
imp 466 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
s 5823
+ 15352 1
= 15353 15208
imp 15354 89
all 15355
imp 15356 89
+ 15213 5823
= 17 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15357 15363
imp 15364 89
imp 15365 89
imp 15204 15366
imp 15367 89
imp 15368 89
imp 466 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15351 15377
+ 3650 750
= 169 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 1410
all 15384
all 15385
s 3648
+ 15387 1
+ 1390 127
s 15389
* 15390 5
s 15391
= 15388 15392
imp 15393 89
all 15394
imp 15395 89
* 1 15392
+ 15397 3648
= 17 15398
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
imp 15396 15403
imp 15404 89
imp 15405 89
imp 15386 15406
imp 15407 89
imp 15408 89
imp 466 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
imp 2431 15417
all 15418
= 380 7467
imp 15420 89
all 15421
imp 15422 89
+ 7472 112
= 17 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15423 15429
imp 15430 89
imp 15431 89
imp 7463 15432
imp 15433 89
imp 15434 89
imp 466 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
+ 1639 750
= 169 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 1410
all 15449
all 15450
+ 1648 127
s 15452
* 15453 5
s 15454
= 1291 15455
imp 15456 89
all 15457
imp 15458 89
* 1 15455
+ 15460 1289
= 17 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15459 15466
imp 15467 89
imp 15468 89
imp 15451 15469
imp 15470 89
imp 15471 89
imp 466 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 2431 15480
all 15481
all 15482
imp 15443 15483
imp 1285 1410
all 15485
all 15486
imp 15487 1309
imp 15488 89
imp 15489 89
imp 466 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 2431 15498
all 15499
all 15500
imp 2431 15501
all 15502
spec 1326 450 2660
spec 15503 757 15504
spec 15484 359 15505
mp 1444 15506 2660
spec 15419 750 15507
spec 15378 112 15508
mp 1505 15509 2660
mp 15196 15327 15510
subst 331 5 1289 15511 7164
= 4704 1416
imp 15513 89
imp 2672 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 2668 15519
imp 15520 89
imp 4702 15521
imp 15522 89
= 8742 750
imp 15524 89
imp 7497 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 2230 15530
imp 15531 89
imp 9372 15532
imp 15533 89
* 750 127
= 15535 0
imp 15536 191
= 219 4717
imp 15538 89
all 15539
imp 15540 89
= 7 15170
imp 15542 89
all 15543
imp 15544 89
* 4717 5
+ 15546 1
= 15547 1416
imp 15548 89
imp 15545 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15541 15554
imp 15555 89
imp 15537 15556
imp 15557 89
imp 15534 15558
imp 15523 15559
imp 2230 15560
imp 2668 15561
= 7548 1469
imp 15563 89
imp 2714 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 2710 15569
imp 15570 89
imp 7547 15571
imp 15572 89
* 750 5
+ 15574 1
= 15575 17
imp 15576 89
imp 1455 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 1451 15582
imp 15583 89
imp 8150 15584
imp 15585 89
= 4717 0
imp 15587 191
= 219 15170
imp 15589 89
all 15590
imp 15591 89
* 935 757
= 7 15593
imp 15594 89
all 15595
imp 15596 89
* 15170 5
+ 15598 1
= 15599 1469
imp 15600 89
imp 15597 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15592 15606
imp 15607 89
imp 15588 15608
imp 15609 89
imp 15586 15610
imp 15573 15611
imp 1451 15612
imp 2710 15613
all 15614
imp 3197 269
* 935 17
+ 15617 1
= 15618 1390
imp 15619 89
imp 13042 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 9557 15625
imp 15626 89
imp 15616 15627
imp 15628 89
= 2538 0
imp 15630 191
= 219 5823
imp 15632 89
all 15633
imp 15634 89
= 7 3663
imp 15636 89
all 15637
imp 15638 89
* 5823 5
+ 15640 1
= 15641 1390
imp 15642 89
imp 15639 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15635 15648
imp 15649 89
imp 15631 15650
imp 15651 89
imp 1351 15652
imp 15629 15653
imp 274 15654
imp 9557 15655
all 15656
all 15657
= 147 1648
imp 15659 89
imp 394 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 610 15665
imp 15666 89
imp 1329 15667
imp 15668 89
= 1364 1648
imp 15670 89
imp 1362 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 1357 15676
imp 15677 89
imp 1353 15678
imp 15679 89
imp 1351 15680
imp 15669 15681
imp 274 15682
imp 610 15683
all 15684
all 15685
all 15686
spec 1383 902 2660
spec 15687 359 15688
spec 15658 112 15689
spec 15615 127 15690
spec 15562 17 15691
imp 15443 223
spec 8772 757 8774
spec 15693 359 15694
mp 1444 15695 2660
mp 1451 15692 15696
imp 15351 223
spec 8772 750 8774
spec 15698 112 15699
mp 1505 15700 2660
mp 610 15697 15701
mp 1468 15702 2660
mp 1518 15703 2660
subst 15169 1289 5 15512 15704
mp 15087 15157 15705
mp 1566 15706 2660
intro 15707
intro 15708
intro 15709
intro 15710
intro 15711
intro 15712
gen 15713
gen 15714
gen 15715
gen 15716
gen 15717
gen 15718
gen 15719
gen 15720
gen 15721
mp 1581 15076 15722
intro 15723
imp 1158 223
all 15725
imp 1386 15726
all 15727
imp 1130 223
all 15729
ind 1386
imp 1920 1131
spec 1133 5 2660
spec 15732 1 15733
mp 1130 15734 2660
subst 1748 1 51 15735 5594
subst 223 51 1 15736 11427
intro 15737
gen 15738
mp 15730 15731 15739
imp 11886 1178
all 15741
all 15742
imp 15743 11905
imp 15744 89
imp 15745 89
imp 466 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
= 5 5798
imp 15755 89
imp 12359 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15754 15761
imp 1005 1266
all 15763
all 15764
imp 15765 1147
imp 15766 89
imp 15767 89
imp 466 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
= 5 10417
imp 15777 89
imp 9031 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 15776 15783
all 15784
spec 1219 17 2660
spec 15785 5 15786
spec 15762 1 15787
mp 1158 15788 2660
mp 1210 2660 2660
intro 15790
intro 15791
mp 1212 2660 15792
intro 15793
dne 15794
subst 331 5 1209 15795 7164
spec 528 1 2660
spec 527 112 15797
imp 12359 223
spec 15799 1 2660
mp 1208 2660 2660
intro 15801
intro 15802
mp 1212 2660 15803
intro 15804
dne 15805
mp 1208 15800 15806
mp 223 15798 15807
mp 610 15808 2660
subst 223 1209 5 15796 15809
mp 301 2660 15810
intro 15811
gen 15812
mp 1215 15789 15813
intro 15814
dne 15815
intro 15816
gen 15817
intro 15818
gen 15819
mp 15728 15740 15820
intro 15821
gen 15822
mp 1389 15724 15823
intro 15824
mp 1337 2660 2660
intro 15826
intro 15827
mp 1339 2660 15828
intro 15829
dne 15830
mp 610 15831 2660
= 385 0
imp 15833 269
= 219 1358
imp 15835 89
all 15836
imp 15837 89
= 7 1456
imp 15839 89
all 15840
imp 15841 89
* 1358 17
+ 15843 1
= 15844 750
imp 15845 89
imp 15842 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15838 15851
imp 15852 89
imp 15834 15853
imp 15854 89
= 147 112
imp 15856 89
imp 394 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 610 15862
imp 15863 89
imp 1329 15864
mp 15863 2660 2660
intro 15866
intro 15867
mp 15865 2660 15868
intro 15869
dne 15870
mp 610 15871 2660
= 1358 0
imp 15873 268
= 219 1456
imp 15875 89
all 15876
imp 15877 89
= 7 4703
imp 15879 89
all 15880
imp 15881 89
* 1456 112
+ 15883 1
= 15884 757
imp 15885 89
imp 15882 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15878 15891
imp 15892 89
imp 15874 15893
imp 15894 89
+ 15574 17
s 15896
+ 15897 1
= 15898 1456
imp 15899 89
all 15900
imp 15901 89
+ 10861 5
+ 15843 15903
= 15904 750
imp 15905 89
imp 15902 15906
imp 15907 89
= 1456 0
imp 15909 1328
= 219 4703
imp 15911 89
all 15912
imp 15913 89
= 7 14223
imp 15915 89
all 15916
imp 15917 89
* 4703 127
+ 15919 1
= 15920 902
imp 15921 89
imp 15918 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15914 15927
imp 15928 89
imp 15910 15929
imp 15930 89
imp 15888 15931
* 4703 5
+ 15933 1
= 15934 902
imp 15935 89
imp 15918 15936
imp 15937 89
= 4703 0
imp 15939 269
= 219 14223
imp 15941 89
all 15942
imp 15943 89
= 7 13043
imp 15945 89
all 15946
imp 15947 89
* 14223 17
+ 15949 1
= 15950 935
imp 15951 89
imp 15948 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15944 15957
imp 15958 89
imp 15940 15959
imp 15960 89
imp 15938 15961
all 15962
imp 1559 6094
all 15964
all 15965
spec 295 750 2660
spec 15966 1358 15967
spec 15963 17 15968
spec 15932 15903 15969
* 750 6
+ 15971 1
= 15972 1456
imp 15973 89
all 15974
imp 15975 89
= 15898 15971
imp 15977 89
all 15978
imp 15979 89
+ 2586 112
s 15981
+ 15982 1
* 757 168
= 15983 15984
imp 15985 89
all 15986
imp 15987 89
+ 15984 1
= 15989 5
imp 15990 89
all 15991
imp 15992 89
= 15983 5
imp 15994 89
all 15995
imp 15996 89
imp 15993 15997
imp 15988 15998
+ 2583 127
s 16000
+ 16001 1
= 16002 17
imp 16003 89
all 16004
imp 16005 89
= 16002 5
imp 16007 89
all 16008
imp 16009 89
imp 108 16010
imp 16006 16011
all 16012
* 359 193
s 15903
spec 125 16015 2660
spec 16013 16014 16016
spec 15999 1358 16017
+ 15574 168
+ 16019 1
= 16020 15971
imp 16021 89
all 16022
imp 16023 89
= 15898 16019
imp 16025 89
all 16026
imp 16027 89
+ 2586 231
= 15983 16029
imp 16030 89
all 16031
imp 16032 89
+ 16029 1
= 16034 5
imp 16035 89
all 16036
imp 16037 89
imp 16038 15997
imp 16033 16039
+ 10861 6
spec 16013 16041 16016
spec 16040 16014 16042
= 16015 16041
= 15897 1
imp 16045 15997
spec 110 16015 2660
spec 16046 16041 16047
+ 10417 5
+ 51 16049
= 1 16019
= 16019 1
+ 10417 8381
+ 1088 219
+ 51 10400
= 16054 16055
+ 10405 8
+ 5 10410
= 16057 16058
all 16059
spec 34 10417 2660
spec 16060 51 16061
spec 16056 5 16062
+ 10417 6
+ 1088 168
= 16065 10400
refl 16064
law 16067
subst 16066 6 8381 10106 16068
+ 1 168
= 16019 16070
* 750 1
* 1 750
= 16072 16073
spec 66 359 2660
spec 16074 1 16075
refl 16041
law 16077
subst 16071 10861 10417 16076 16078
subst 16052 16064 16053 16069 16079
subst 16052 16053 16050 16063 16080
subst 16051 16041 16050 16081 16078
+ 16049 51
+ 1088 17
+ 16084 51
= 16085 1
+ 10417 10083
+ 1088 10087
= 16088 10400
refl 16087
law 16090
subst 16089 10083 8381 10086 16091
+ 16084 1
+ 1088 25
= 16093 16094
+ 10405 5
+ 16096 1
= 16097 16057
all 16098
spec 23 10417 2660
spec 16099 5 16100
spec 16095 51 16101
subst 16086 16087 16053 16092 16102
subst 16086 16053 16050 16063 16103
s 16049
= 1 16085
+ 16049 0
s 16107
+ 16084 0
s 16109
= 16110 193
add0 16049
law 16112
refl 16108
law 16114
subst 16111 16107 16049 16113 16115
addS 16049 0
law 16117
subst 16086 16108 16105 16116 16118
refl 16083
law 16120
subst 16106 16083 16105 16119 16121
= 15897 193
= 15896 42
refl 15903
law 16125
subst 16124 10861 10417 16076 16126
refl 16015
law 16128
subst 16123 15903 16049 16127 16129
subst 16045 16105 16083 16122 16130
subst 16045 16083 16050 16104 16131
subst 16045 16050 16041 16082 16132
mp 16044 16048 16133
mp 16028 16043 16134
+ 15574 750
+ 16136 1
= 16137 15971
imp 16138 89
all 16139
imp 16140 89
= 16020 16136
imp 16142 89
all 16143
imp 16144 89
+ 2586 757
= 16034 16146
imp 16147 89
all 16148
imp 16149 89
+ 16146 1
= 16151 5
imp 16152 89
all 16153
imp 16154 89
imp 16155 16038
imp 16150 16156
+ 2583 357
+ 16158 1
= 16159 17
imp 16160 89
all 16161
imp 16162 89
= 16159 5
imp 16164 89
all 16165
imp 16166 89
imp 108 16167
imp 16163 16168
all 16169
+ 10861 359
spec 125 16041 2660
spec 16170 16171 16172
spec 16157 16014 16173
= 15575 15574
imp 16175 89
all 16176
imp 16177 89
+ 2586 1
= 16179 2586
imp 16180 89
all 16181
imp 16182 89
+ 2586 5
= 16034 16184
imp 16185 89
all 16186
imp 16187 89
imp 5902 16188
imp 16183 16189
+ 2583 1
= 16191 2583
imp 16192 89
all 16193
imp 16194 89
+ 2583 17
+ 16196 1
+ 2583 5
= 16197 16198
imp 16199 89
all 16200
imp 16201 89
imp 108 16202
imp 16195 16203
all 16204
+ 5799 1
= 16206 112
imp 16207 89
all 16208
imp 16209 89
+ 5799 17
+ 16211 1
= 16212 135
imp 16213 89
all 16214
imp 16215 89
imp 108 16216
imp 16210 16217
all 16218
all 16219
spec 144 10861 2660
spec 16220 10861 16221
spec 16205 6 16222
spec 16190 359 16223
spec 92 10861 2660
mp 16178 16224 16225
mp 895 16226 2660
mp 16145 16174 16227
= 16171 16014
= 16136 1
imp 16230 16155
spec 110 16171 2660
spec 16231 16014 16232
+ 10417 359
= 1 15971
= 15971 1
* 359 219
* 750 8381
= 16238 1
+ 359 10417
+ 1 750
= 8861 16241
spec 15 359 2660
spec 16242 10417 16243
+ 8830 10861
* 750 51
+ 16246 15574
= 16247 1
+ 359 10861
+ 750 15574
= 16250 8861
refl 16249
law 16252
subst 16251 10861 10417 16076 16253
+ 1 15574
= 16247 16255
spec 53 359 2660
refl 16245
law 16258
subst 16256 8830 359 16257 16259
subst 16248 16249 16240 16254 16260
* 750 219
+ 16246 16072
= 16262 16263
* 757 8
* 757 1
+ 2673 16266
= 16265 16267
all 16268
spec 74 359 2660
spec 16269 51 16270
spec 16264 1 16271
subst 16239 16245 16240 16261 16272
subst 16239 16240 16234 16244 16273
= 15971 16072
refl 16014
law 16276
subst 16275 193 219 12517 16277
subst 16236 16237 16234 16274 16278
subst 16235 16014 16234 16279 16277
= 16136 16241
refl 16171
law 16282
subst 16281 10861 10417 16076 16283
subst 16230 16234 16014 16280 16284
mp 16229 16233 16285
mp 16141 16228 16286
mp 16024 16135 16287
mp 15980 16018 16288
= 8861 750
imp 16290 89
all 16291
imp 16292 89
= 9041 757
imp 16294 89
all 16295
imp 16296 89
= 15989 2673
imp 16298 89
all 16299
imp 16300 89
imp 186 16301
imp 16297 16302
= 9126 902
imp 16304 89
all 16305
imp 16306 89
= 7548 2715
imp 16308 89
all 16309
imp 16310 89
imp 108 16311
imp 16307 16312
all 16313
= 9209 112
imp 16315 89
all 16316
imp 16317 89
= 15618 148
imp 16319 89
all 16320
imp 16321 89
imp 108 16322
imp 16318 16323
all 16324
all 16325
spec 157 359 2660
spec 16326 359 16327
spec 16314 193 16328
spec 16303 127 16329
spec 92 359 2660
mp 16293 16330 16331
mp 394 16332 2660
mp 15976 16289 16333
mp 15902 2660 16334
+ 15883 15896
= 16336 1
* 359 147
+ 16338 5
+ 1289 5
* 750 16340
+ 16341 17
= 16342 1
+ 16072 17
= 16342 16344
refl 16339
law 16346
subst 16345 147 112 2660 16347
subst 16343 16340 750 2660 16348
* 127 359
* 17 16350
+ 5 16351
+ 10417 16352
= 1 16342
+ 10417 16351
+ 16355 5
* 359 750
* 112 16357
+ 1088 16358
+ 16359 17
= 16360 1
+ 16351 5
+ 10417 16362
+ 16358 17
+ 1088 16364
= 16365 10400
+ 16358 1
+ 1 16358
= 16367 16368
spec 15 16351 2660
spec 16369 5 16370
refl 16363
law 16372
subst 16366 16362 16352 16371 16373
+ 16359 1
+ 1088 16367
= 16375 16376
spec 16099 16351 16100
spec 16377 5 16378
subst 16361 16363 16353 16374 16379
= 16342 42
= 16341 1
* 17 127
+ 1 16383
* 359 16384
+ 5 1009
* 750 16386
= 16387 1
* 359 16383
+ 10861 16389
* 750 1009
+ 15574 16391
= 16392 1
+ 10417 16389
+ 1088 16391
= 16395 10400
= 16391 1
* 17 1358
* 112 1456
= 16399 313
spec 16074 127 16075
refl 16398
law 16402
subst 16400 1358 16350 16401 16403
* 11983 127
* 12012 1
* 112 16072
= 16406 16407
* 395 1
* 127 59
= 16409 16410
all 16411
spec 86 17 2660
spec 16412 359 16413
spec 16408 127 16414
* 8104 127
* 10877 359
= 16417 10417
spec 16074 17 16075
refl 16416
law 16420
subst 16418 8104 11983 16419 16421
= 1 16417
* 10877 1
* 750 313
= 16424 16425
* 2673 1
* 757 59
= 16427 16428
all 16429
spec 86 359 2660
spec 16430 17 16431
spec 16426 127 16432
subst 16423 16416 16389 16433 16421
subst 16397 16416 16405 16422 16434
subst 16397 16405 16398 16415 16435
subst 16397 16398 16351 16404 16436
refl 16394
law 16438
subst 16396 16389 16351 16437 16439
+ 1 16391
= 16392 16441
refl 16390
law 16443
subst 16442 10861 10417 16076 16444
subst 16393 16394 16355 16440 16445
* 750 8
+ 15574 16072
= 16447 16448
spec 16269 1 16270
spec 16449 16383 16450
subst 16388 16390 16355 16446 16451
= 16341 16072
= 16340 1
+ 16383 1
+ 1009 1
+ 1 1009
= 16456 16457
spec 15 16383 2660
spec 16458 1 16459
= 16340 13
= 10861 10417
spec 66 127 2660
spec 16462 17 16463
refl 147
law 16465
subst 16461 146 16383 16464 16466
subst 16454 16455 16384 16460 16467
refl 16338
law 16469
subst 16453 147 16384 16468 16470
subst 16382 16385 16355 16452 16471
subst 16381 16338 16355 16472 16347
subst 16343 16356 16353 16380 16473
subst 16354 16339 16353 16474 16347
+ 16351 16049
+ 16358 16084
= 16477 1
+ 16358 10400
= 16479 16376
* 750 757
* 127 16481
+ 16482 8
+ 16482 1
+ 5 16484
= 16483 16485
all 16486
spec 34 16351 2660
spec 16487 10417 16488
spec 16480 5 16489
subst 16478 16363 16353 16374 16490
+ 16351 15903
+ 16358 15896
= 16493 16367
refl 16492
law 16495
subst 16494 15903 16049 16127 16496
+ 1 15896
= 16336 16498
= 15883 1
* 16350 17
* 16357 112
= 16502 1
* 127 11983
* 359 12012
= 16505 1
* 16383 359
* 1009 1
* 112 10861
= 16508 16509
spec 16412 127 16413
spec 16510 359 16511
* 146 359
* 1289 750
= 16514 16073
refl 16513
law 16516
subst 16515 146 16383 16464 16517
= 1 16514
* 1289 1
* 359 313
= 16520 16521
* 15574 1
* 750 59
= 16523 16524
all 16525
spec 86 127 2660
spec 16526 17 16527
spec 16522 359 16528
subst 16519 16513 16504 16529 16517
subst 16506 16513 16507 16518 16530
subst 16506 16507 16351 16512 16531
* 127 8104
* 359 10877
= 16534 10861
refl 16533
law 16536
subst 16535 8104 11983 16419 16537
* 16357 1
* 359 16072
= 16539 16540
spec 16526 359 16527
spec 16541 17 16542
subst 16503 16533 16504 16538 16543
subst 16503 16504 16351 16532 16544
= 15883 1209
refl 15843
law 16547
subst 16546 1358 16350 16401 16548
subst 16500 16501 16351 16545 16549
refl 15904
law 16551
subst 16499 15843 16351 16550 16552
subst 16337 16492 16476 16497 16553
subst 16337 16476 16353 16491 16554
subst 16337 16353 16339 16475 16555
subst 16337 16339 750 16349 16556
mp 15905 16335 16557
intro 16558
mp 15908 15970 16559
intro 16560
mp 15856 2660 2660
intro 16562
intro 16563
mp 15858 2660 16564
intro 16565
dne 16566
mp 15856 16561 16567
intro 16568
mp 394 2660 2660
intro 16570
intro 16571
mp 15858 2660 16572
intro 16573
dne 16574
mp 394 16569 16575
intro 16576
mp 15859 16577 2660
mp 15895 2660 16578
intro 16579
gen 16580
mp 15861 15872 16581
intro 16582
dne 16583
intro 16584
mp 1330 2660 2660
intro 16586
intro 16587
mp 1332 2660 16588
intro 16589
dne 16590
mp 1330 16585 16591
intro 16592
mp 1332 2660 16572
intro 16594
dne 16595
mp 394 16593 16596
intro 16597
mp 1333 16598 2660
mp 15855 2660 16599
intro 16600
gen 16601
mp 1335 15832 16602
intro 16603
dne 16604
intro 16605
intro 16606
intro 16607
intro 16608
gen 16609
gen 16610
gen 16611
gen 16612
gen 16613
mp 1384 15825 16614
intro 16615
+ 902 1001
= 169 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 1266
all 16622
all 16623
+ 750 357
s 16625
* 16626 5
s 16627
= 1291 16628
imp 16629 89
all 16630
imp 16631 89
* 1 16628
+ 16633 1289
= 17 16634
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 16632 16639
imp 16640 89
imp 16641 89
imp 16624 16642
imp 16643 89
imp 16644 89
imp 466 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 15776 16653
all 16654
imp 1322 16655
all 16656
+ 757 0
= 169 16658
imp 16659 89
all 16660
imp 16661 89
imp 16662 1178
all 16663
all 16664
s 385
+ 16666 1
s 7111
* 16668 5
s 16669
= 16667 16670
imp 16671 89
all 16672
imp 16673 89
* 1 16670
+ 16675 385
= 17 16676
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 16674 16681
imp 16682 89
imp 16683 89
imp 16665 16684
imp 16685 89
imp 16686 89
imp 466 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 11574 16695
all 16696
ind 1322
+ 902 0
= 169 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 1266
all 16704
all 16705
+ 750 0
s 16707
* 16708 5
s 16709
= 380 16710
imp 16711 89
all 16712
imp 16713 89
* 1 16710
+ 16715 112
= 17 16716
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
imp 16714 16721
imp 16722 89
imp 16723 89
imp 16706 16724
imp 16725 89
imp 16726 89
imp 466 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
= 1 69
= 70 17
imp 9318 1131
spec 1133 112 2660
spec 16738 1 16739
mp 11574 16740 2660
subst 1748 1 51 16741 5594
spec 53 5 2660
subst 16737 51 1 16742 16743
refl 59
law 16745
subst 16736 59 5 16744 16746
imp 749 1266
all 16748
all 16749
= 1589 9340
imp 16751 89
all 16752
imp 16753 89
+ 9345 359
= 17 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16754 16760
imp 16761 89
imp 16762 89
imp 16750 16763
imp 16764 89
imp 16765 89
imp 466 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
= 1 6214
add0 17
law 16776
refl 10092
law 16778
subst 16775 10092 17 16777 16779
subst 16774 17 10092 16780 2660
subst 16735 5 59 16747 16781
intro 16782
gen 16783
mp 16697 16698 16784
imp 11886 2265
all 16786
all 16787
imp 16788 11905
imp 16789 89
imp 16790 89
imp 466 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
= 5 16073
imp 16800 89
imp 10491 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 16799 16806
imp 1005 8978
all 16808
all 16809
imp 16810 1147
imp 16811 89
imp 16812 89
imp 466 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
* 1 757
= 5 16822
imp 16823 89
imp 10796 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16821 16829
all 16830
spec 1219 127 2660
spec 16831 5 16832
spec 16807 1 16833
mp 15776 16834 2660
+ 935 7293
= 169 16836
imp 16837 89
all 16838
imp 16839 89
imp 16840 2265
all 16841
all 16842
s 15535
+ 16844 1
+ 757 360
s 16846
* 16847 5
s 16848
= 16845 16849
imp 16850 89
all 16851
imp 16852 89
* 1 16849
+ 16854 15535
= 17 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16853 16860
imp 16861 89
imp 16862 89
imp 16843 16863
imp 16864 89
imp 16865 89
imp 466 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
+ 1416 1414
= 169 16875
imp 16876 89
all 16877
imp 16878 89
imp 16879 8978
all 16880
all 16881
s 16617
* 16883 5
s 16884
= 380 16885
imp 16886 89
all 16887
imp 16888 89
* 1 16885
+ 16890 112
= 17 16891
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 16889 16896
imp 16897 89
imp 16898 89
imp 16882 16899
imp 16900 89
imp 16901 89
imp 466 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
* 313 359
* 395 750
= 16912 1
* 112 10417
* 127 1088
= 16915 7955
subst 331 5 10417 2660 7164
refl 16914
law 16918
subst 16916 10417 5 16917 16919
* 1 1009
= 1 16915
= 16915 1
* 1209 359
* 1969 1
* 5 7955
= 16925 16926
spec 86 1 2660
spec 85 112 16928
spec 16927 359 16929
= 16912 16073
= 7955 5798
spec 66 112 2660
spec 16932 1 16933
refl 16911
law 16935
subst 16931 313 1209 16934 16936
= 1 16912
* 8741 1
* 359 59
= 16939 16940
all 16941
spec 86 112 2660
spec 16942 1 16943
spec 16411 359 16944
subst 16938 16911 16914 16945 16936
subst 16923 16911 16924 16937 16946
subst 16923 16924 16921 16930 16947
subst 16922 16914 16921 16948 16919
subst 16913 16924 16921 16930 16937
subst 16913 16921 16914 16949 16950
subst 16913 16914 148 16920 16951
imp 749 8978
all 16953
all 16954
* 4731 935
s 16956
+ 16957 1
= 16958 9340
imp 16959 89
all 16960
imp 16961 89
+ 9345 16956
= 17 16963
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 16962 16968
imp 16969 89
imp 16970 89
imp 16955 16971
imp 16972 89
imp 16973 89
imp 466 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
+ 127 168
= 10159 1
+ 17 127
+ 51 16985
+ 359 231
= 1 16987
= 16987 1
+ 127 10057
+ 359 6203
= 16991 1
+ 51 133
+ 51 10158
= 16994 219
+ 1 359
= 2244 16996
spec 15 127 2660
spec 16997 17 16998
refl 16993
law 17000
subst 16995 133 16985 16999 17001
+ 359 219
+ 51 2244
= 17003 17004
+ 750 8
+ 5 8861
= 17006 17007
all 17008
spec 34 127 2660
spec 17009 51 17010
spec 17005 17 17011
subst 16992 16993 16986 17002 17012
= 16987 2244
= 231 1
spec 10062 51 10063
= 1 6206
= 6206 1
= 6215 193
refl 10093
law 17020
subst 17019 10092 17 16777 17021
addS 17 0
law 17023
subst 17018 10093 168 17022 17024
refl 10087
law 17026
subst 17017 10087 168 17025 17027
subst 17015 10087 10057 17016 17028
refl 16983
law 17030
subst 17014 168 10057 17029 17031
subst 16989 16990 16986 17013 17032
subst 16988 16983 16986 17033 17031
+ 16985 51
+ 112 359
+ 17036 51
= 17037 1
+ 51 127
+ 17 17039
+ 112 219
+ 51 113
= 17041 17042
+ 127 8
+ 5 128
= 17044 17045
all 17046
spec 34 17 2660
spec 17047 51 17048
spec 17043 127 17049
+ 17 6211
+ 359 51
+ 112 17052
= 17053 113
spec 16997 51 16998
refl 17051
law 17056
subst 17054 6211 17039 17055 17057
+ 17036 1
+ 112 2244
= 17059 17060
+ 10023 1
= 17062 17044
all 17063
spec 23 17 2660
spec 17064 127 17065
spec 17061 51 17066
subst 17038 17051 17040 17058 17067
subst 17038 17040 16986 17050 17068
s 16985
= 1 17037
+ 16985 0
s 17072
+ 17036 0
s 17074
= 17075 193
add0 16985
law 17077
refl 17073
law 17079
subst 17076 17072 16985 17078 17080
addS 16985 0
law 17082
subst 17038 17073 17070 17081 17083
refl 17035
law 17085
subst 17071 17035 17070 17084 17086
= 10159 193
refl 2351
law 17089
subst 17088 133 16985 16999 17090
subst 16984 17070 17035 17087 17091
subst 16984 17035 16986 17069 17092
subst 16984 16986 16983 17034 17093
+ 935 757
= 169 17095
imp 17096 89
all 17097
imp 17098 89
imp 17099 2265
all 17100
all 17101
+ 757 359
s 17103
* 17104 5
s 17105
= 10879 17106
imp 17107 89
all 17108
imp 17109 89
* 1 17106
+ 17111 10877
= 17 17112
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
imp 17110 17117
imp 17118 89
imp 17119 89
imp 17102 17120
imp 17121 89
imp 17122 89
imp 466 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
+ 1416 902
= 169 17132
imp 17133 89
all 17134
imp 17135 89
imp 17136 8978
all 17137
all 17138
s 1281
* 17140 5
s 17141
= 380 17142
imp 17143 89
all 17144
imp 17145 89
* 1 17142
+ 17147 112
= 17 17148
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
imp 17146 17153
imp 17154 89
imp 17155 89
imp 17139 17156
imp 17157 89
imp 17158 89
imp 466 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
s 17132
= 169 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 8978
all 17173
all 17174
s 17140
* 17176 5
s 17177
= 10595 17178
imp 17179 89
all 17180
imp 17181 89
* 1 17178
+ 17183 10593
= 17 17184
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
imp 17182 17189
imp 17190 89
imp 17191 89
imp 17175 17192
imp 17193 89
imp 17194 89
imp 466 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17167 17203
spec 10652 133 10653
spec 17204 313 17205
= 11016 17142
imp 17207 89
all 17208
imp 17209 89
+ 17147 2541
= 17 17211
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 17210 17216
imp 17217 89
imp 17218 89
imp 17139 17219
imp 17220 89
imp 17221 89
imp 466 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 10491 17230
spec 17231 1 2660
mp 9031 17232 2660
mp 17131 17206 17233
subst 16982 2351 16983 17094 17234
subst 16910 16911 148 16952 17235
intro 17236
mp 15777 2660 2660
intro 17238
intro 17239
mp 15779 2660 17240
intro 17241
dne 17242
mp 15777 17237 17243
intro 17244
mp 9031 2660 2660
intro 17246
intro 17247
mp 15779 2660 17248
intro 17249
dne 17250
mp 9031 17245 17251
intro 17252
mp 15780 17253 2660
mp 16874 2660 17254
intro 17255
gen 17256
mp 15782 16835 17257
intro 17258
dne 17259
intro 17260
gen 17261
intro 17262
gen 17263
mp 16657 16785 17264
intro 17265
gen 17266
gen 17267
gen 17268
mp 1327 16616 17269
intro 17270
= 358 11891
imp 17272 89
all 17273
imp 17274 89
+ 11896 127
= 17 17276
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 17275 17281
imp 17282 89
imp 17283 89
imp 15743 17284
imp 17285 89
imp 17286 89
imp 466 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 15754 104
imp 17295 17296
all 17297
all 17298
imp 1248 17299
all 17300
= 358 453
imp 17302 89
all 17303
imp 17304 89
+ 458 127
= 17 17306
imp 17307 89
all 17308
imp 17309 89
imp 17310 89
imp 17305 17311
imp 17312 89
imp 17313 89
imp 1909 17314
imp 17315 89
imp 17316 89
imp 466 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 1920 104
imp 17325 17326
all 17327
all 17328
ind 1248
imp 11574 1131
spec 1133 17 2660
spec 17331 1 17332
mp 1920 17333 2660
subst 1748 1 51 17334 5594
spec 17331 5 17332
mp 17325 17336 2660
subst 402 51 1 17335 17337
intro 17338
intro 17339
gen 17340
gen 17341
mp 17329 17330 17342
= 17 5798
imp 17344 89
imp 12359 17345
imp 17346 89
imp 17347 89
all 17348
imp 8402 1266
all 17350
all 17351
imp 17352 11945
imp 17353 89
imp 17354 89
imp 466 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 10702 7309
imp 17364 89
imp 17365 89
imp 466 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 15778
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17363 17379
imp 12114 1147
imp 17381 89
imp 17382 89
imp 466 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 12055 16801
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17391 17396
all 17397
spec 1219 112 2660
spec 17398 17 17399
spec 17380 5 17400
mp 17295 17401 2660
= 17 10417
imp 17403 89
imp 17374 17404
imp 17405 89
imp 17406 89
all 17407
= 358 8411
imp 17409 89
all 17410
imp 17411 89
+ 8416 127
= 17 17413
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
imp 17412 17418
imp 17419 89
imp 17420 89
imp 17352 17421
imp 17422 89
imp 17423 89
imp 466 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 8486 2265
all 17433
all 17434
imp 17435 8506
imp 17436 89
imp 17437 89
imp 466 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 10736 8454
imp 17447 89
imp 17448 89
imp 466 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 16801
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17446 17462
spec 16831 112 16832
spec 17463 5 17464
mp 17432 17465 2660
* 17 750
= 17467 1
mp 17403 2660 2660
intro 17469
intro 17470
mp 17405 2660 17471
intro 17472
dne 17473
refl 17
law 17475
subst 311 17 10417 17474 17476
= 17467 16073
imp 10702 9537
imp 17479 89
imp 17480 89
imp 466 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
= 1589 8077
imp 17490 89
all 17491
imp 17492 89
+ 8082 359
= 17 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
imp 17493 17499
imp 17500 89
imp 17501 89
imp 10736 17502
imp 17503 89
imp 17504 89
imp 466 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17457 402
imp 17513 17514
imp 11122 104
imp 10782 17516
all 17517
spec 17518 5 2660
spec 17515 1 17519
= 112 486
imp 17521 89
imp 17489 17522
mp 17489 2660 2660
intro 17524
intro 17525
mp 17523 2660 17526
intro 17527
dne 17528
mp 17489 17520 17529
mp 17374 2660 2660
intro 17531
intro 17532
mp 17405 2660 17533
intro 17534
dne 17535
mp 17374 17530 17536
refl 486
law 17538
subst 17478 5 1 17537 17539
subst 17468 10417 17 17477 17540
mp 17521 2660 2660
intro 17542
intro 17543
mp 17523 2660 17544
intro 17545
dne 17546
subst 5699 486 17 17541 17547
mp 5949 2660 17548
intro 17549
gen 17550
mp 17408 17466 17551
intro 17552
dne 17553
mp 37 2660 17554
intro 17555
gen 17556
mp 17349 17402 17557
intro 17558
dne 17559
intro 17560
intro 17561
gen 17562
gen 17563
intro 17564
gen 17565
mp 17301 17343 17566
gen 17567
mp 1250 17271 17568
intro 17569
imp 17349 89
= 112 10417
imp 17572 89
imp 17374 17573
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
* 360 17
s 17579
= 7 17580
imp 17581 89
all 17582
imp 17583 89
* 1 17580
+ 17585 5
= 112 17586
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 17584 17591
imp 17592 89
imp 17593 89
all 17594
= 359 478
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
imp 476 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
all 17605
spec 589 5 2660
spec 17606 1 17607
spec 587 112 17608
= 127 16073
imp 17610 89
imp 17457 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
spec 17614 1 2660
= 127 459
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 457 17622
imp 17623 89
= 750 478
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 476 17629
imp 17630 89
= 750 1258
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
imp 1257 17636
imp 17637 89
imp 17631 17638
imp 1585 17639
all 17640
all 17641
= 169 1591
imp 17643 89
all 17644
imp 17645 89
+ 1596 17
= 127 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17646 17652
imp 17653 89
imp 17654 89
imp 17642 17655
imp 17656 89
imp 17657 89
imp 17624 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
spec 17372 17 2660
= 451 6281
imp 17665 89
all 17666
imp 17667 89
* 1 6281
+ 17669 51
= 112 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 17668 17675
imp 17676 89
* 489 127
s 17678
= 1165 17679
imp 17680 89
all 17681
imp 17682 89
* 1 17679
+ 17684 1163
= 359 17685
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
imp 17683 17690
imp 17691 89
imp 959 17692
imp 1162 17693
all 17694
all 17695
imp 17696 17594
imp 17697 89
imp 17698 89
imp 17677 17699
imp 17700 89
spec 17661 5 2660
mp 17677 2660 2660
= 380 1414
imp 17704 89
all 17705
imp 17706 89
= 7 630
imp 17708 89
all 17709
imp 17710 89
* 1 630
+ 17712 5
= 750 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17711 17718
imp 17719 89
* 2096 359
s 17721
= 1253 17722
imp 17723 89
all 17724
imp 17725 89
* 1 17722
+ 17727 1251
= 750 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17726 17733
imp 17734 89
imp 17720 17735
imp 17707 17736
* 489 750
s 17738
= 2252 17739
imp 17740 89
all 17741
imp 17742 89
* 1 17739
+ 17744 2250
= 757 17745
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
imp 17743 17750
imp 17751 89
imp 766 17752
imp 8486 17753
all 17754
spec 17755 5 2660
spec 17737 1 17756
= 9041 7293
imp 17758 89
all 17759
imp 17760 89
= 380 902
imp 17762 89
all 17763
imp 17764 89
= 9126 5
imp 17766 89
all 17767
imp 17768 89
imp 17769 5902
imp 17765 17770
= 358 17
imp 17772 89
all 17773
imp 17774 89
imp 108 2325
imp 17775 17776
all 17777
spec 125 6 2660
spec 17778 750 17779
spec 17771 1001 17780
mp 1162 17781 2660
spec 102 750 2660
mp 17761 17782 17783
mp 11886 17757 17784
mp 959 17785 2660
intro 17786
intro 17787
gen 17788
gen 17789
mp 17696 2660 17790
mp 17593 17791 2660
intro 17792
mp 17698 17703 17793
intro 17794
mp 17701 17702 17795
intro 17796
mp 17663 17664 17797
intro 17798
mp 17374 2660 17799
* 11850 17
s 17801
= 1090 17802
imp 17803 89
all 17804
imp 17805 89
* 1 17802
+ 17807 1088
= 112 17808
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 17806 17813
imp 17814 89
= 358 17802
imp 17816 89
all 17817
imp 17818 89
+ 17807 127
= 112 17820
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
imp 17819 17825
imp 17826 89
* 8409 112
s 17828
= 1589 17829
imp 17830 89
all 17831
imp 17832 89
* 1 17829
+ 17834 359
= 127 17835
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
imp 17833 17840
imp 17841 89
= 7 17829
imp 17843 89
all 17844
imp 17845 89
+ 17834 5
= 127 17847
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17846 17852
imp 17853 89
imp 17854 5699
imp 17842 17855
* 8490 127
s 17857
= 169 17858
imp 17859 89
all 17860
imp 17861 89
* 1 17858
+ 17863 17
= 359 17864
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
imp 17862 17869
imp 17870 89
= 7 17858
imp 17872 89
all 17873
imp 17874 89
+ 17863 5
= 359 17876
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
imp 17875 17881
imp 17882 89
imp 17883 104
imp 17871 17884
all 17885
= 169 630
imp 17887 89
all 17888
imp 17889 89
+ 17712 17
= 750 17891
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
imp 17890 17896
imp 17897 89
imp 17720 104
imp 17898 17899
all 17900
all 17901
= 757 704
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 702 17907
imp 17908 89
= 757 830
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
imp 829 17914
imp 17915 89
imp 17916 104
imp 17909 17917
all 17918
all 17919
all 17920
spec 843 17 2660
spec 17921 5 17922
spec 17902 357 17923
spec 17886 112 17924
spec 17856 10417 17925
mp 17827 17926 2660
= 1477 1001
imp 17928 89
all 17929
imp 17930 89
* 1001 112
s 17932
= 7 17933
imp 17934 89
all 17935
imp 17936 89
* 1 17933
+ 17938 5
= 127 17939
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 17937 17944
imp 17945 89
= 972 17829
imp 17947 89
all 17948
imp 17949 89
+ 17834 970
= 127 17951
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
imp 17950 17956
imp 17957 89
imp 17946 17958
imp 17931 17959
imp 11886 17693
all 17961
spec 17962 127 2660
spec 17960 1 17963
spec 92 357 2660
mp 8482 17964 17965
mp 17593 17966 2660
mp 17815 17927 17967
mp 17572 17800 17968
intro 17969
mp 17575 17617 17970
intro 17971
mp 17616 2660 17972
intro 17973
gen 17974
mp 17595 17609 17975
intro 17976
dne 17977
intro 17978
mp 1146 2660 2660
intro 17980
intro 17981
mp 1148 2660 17982
intro 17983
dne 17984
mp 1146 17979 17985
intro 17986
mp 1008 2660 2660
intro 17988
intro 17989
mp 1148 2660 17990
intro 17991
dne 17992
mp 1008 17987 17993
intro 17994
mp 1149 2660 2660
intro 17996
intro 17997
mp 1151 2660 17998
intro 17999
dne 18000
mp 1149 17995 18001
intro 18002
mp 466 2660 2660
intro 18004
intro 18005
mp 1151 2660 18006
intro 18007
dne 18008
mp 466 18003 18009
intro 18010
mp 1152 18011 2660
mp 17578 2660 18012
intro 18013
gen 18014
mp 1154 2660 18015
intro 18016
dne 18017
mp 17571 2660 18018
intro 18019
gen 18020
mp 1157 2660 18021
intro 18022
dne 18023
intro 18024
gen 18025
gen 18026
gen 18027
mp 1220 17570 18028
intro 18029
= 358 6281
imp 18031 89
all 18032
imp 18033 89
+ 17669 127
= 112 18035
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
imp 18034 18040
imp 18041 89
= 7 6281
imp 18043 89
all 18044
imp 18045 89
+ 17669 5
= 112 18047
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
imp 18046 18052
imp 18053 89
imp 18054 1766
imp 18042 18055
= 169 6195
imp 18057 89
all 18058
imp 18059 89
* 1 6195
+ 18061 17
= 127 18062
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
imp 18060 18067
imp 18068 89
= 7 6195
imp 18070 89
all 18071
imp 18072 89
+ 18061 5
= 127 18074
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 18073 18079
imp 18080 89
imp 18081 104
imp 18069 18082
all 18083
= 750 704
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 702 18089
imp 18090 89
= 750 830
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
imp 829 18096
imp 18097 89
imp 18098 104
imp 18091 18099
all 18100
all 18101
all 18102
spec 843 5 2660
spec 18103 1 18104
spec 841 0 18105
spec 18084 17 18106
spec 18056 51 18107
mp 1118 18108 2660
mp 466 18109 2660
intro 18110
mp 1118 2660 2660
intro 18112
intro 18113
mp 1120 2660 18114
intro 18115
dne 18116
mp 1118 18111 18117
intro 18118
mp 1106 2660 2660
intro 18120
intro 18121
mp 1120 2660 18122
intro 18123
dne 18124
mp 1106 18119 18125
intro 18126
mp 1121 2660 2660
intro 18128
intro 18129
mp 1123 2660 18130
intro 18131
dne 18132
mp 1121 18127 18133
intro 18134
mp 1123 2660 18006
intro 18136
dne 18137
mp 466 18135 18138
intro 18139
mp 1124 18140 2660
mp 2551 2660 18141
intro 18142
gen 18143
mp 1126 2660 18144
intro 18145
dne 18146
mp 2781 2660 18147
intro 18148
gen 18149
mp 1129 2660 18150
intro 18151
dne 18152
intro 18153
gen 18154
gen 18155
mp 1134 18030 18156
intro 18157
mp 288 2660 2660
intro 18159
intro 18160
mp 290 2660 18161
intro 18162
dne 18163
mp 274 18164 5658
mp 610 15831 5717
imp 5949 187
+ 385 5
= 18168 359
imp 18169 89
imp 749 18170
imp 18171 89
= 380 750
imp 18173 89
all 18174
imp 18175 89
+ 1358 17
= 18177 750
imp 18178 89
imp 18176 18179
imp 18180 89
= 9735 750
imp 18182 89
imp 7497 18183
imp 18184 89
imp 5983 403
imp 18186 89
imp 18185 18187
imp 18181 18188
= 358 757
imp 18190 89
all 18191
imp 18192 89
+ 1456 112
= 18194 757
imp 18195 89
imp 18193 18196
imp 18197 89
= 15575 757
imp 18199 89
imp 1455 18200
imp 18201 89
= 359 5
imp 1766 89
imp 18203 18204
imp 18205 89
imp 18202 18206
imp 18198 18207
all 18208
+ 4703 17
= 18210 902
imp 18211 89
imp 17765 18212
imp 18213 89
= 2674 902
imp 18215 89
imp 2672 18216
imp 18217 89
imp 12911 403
imp 18219 89
imp 18218 18220
imp 18214 18221
all 18222
all 18223
= 380 935
imp 18225 89
all 18226
imp 18227 89
= 16196 935
imp 18229 89
imp 18228 18230
imp 18231 89
= 2716 935
imp 18233 89
imp 2714 18234
imp 18235 89
imp 18236 405
imp 18232 18237
all 18238
all 18239
all 18240
= 386 1416
imp 18242 89
imp 384 18243
imp 18244 89
= 396 1416
imp 18246 89
imp 394 18247
imp 18248 89
imp 18249 405
imp 18245 18250
all 18251
all 18252
all 18253
all 18254
spec 412 359 2660
spec 18255 127 18256
spec 18241 112 18257
spec 18224 5 18258
spec 18209 17 18259
spec 18189 1 18260
mp 18172 18261 2660
mp 1333 18262 2660
mp 5949 2660 2660
intro 18264
intro 18265
mp 18167 18263 18266
intro 18267
dne 18268
intro 18269
mp 1330 18270 16591
intro 18271
mp 394 18272 16596
intro 18273
mp 1333 18274 2660
mp 5949 2660 18275
intro 18276
gen 18277
mp 1335 18166 18278
intro 18279
dne 18280
intro 18281
mp 281 2660 2660
intro 18283
intro 18284
mp 283 2660 18285
intro 18286
dne 18287
mp 281 18282 18288
intro 18289
mp 278 2660 2660
intro 18291
intro 18292
mp 283 2660 18293
intro 18294
dne 18295
mp 278 18290 18296
intro 18297
mp 284 18298 2660
mp 37 2660 18299
intro 18300
gen 18301
mp 286 18165 18302
intro 18303
dne 18304
mp 104 2660 18305
intro 18306
mp 1069 2660 2660
intro 18308
intro 18309
mp 1080 2660 18310
intro 18311
dne 18312
mp 268 18313 2660
subst 1748 1 0 18314 5594
mp 270 2660 2660
intro 18316
intro 18317
mp 290 2660 18318
intro 18319
dne 18320
mp 268 18321 2660
subst 402 0 1 18315 18322
mp 104 2660 18323
intro 18324
mp 2773 18307 18325
intro 18326
dne 18327
intro 18328
intro 18329
gen 18330
gen 18331
gen 18332
gen 18333
mp 1087 18158 18334
intro 18335
= 380 127
imp 18337 89
all 18338
imp 18339 89
imp 18340 1053
imp 18341 89
= 7956 359
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 7954 18347
imp 18348 89
imp 384 18344
imp 18350 89
imp 5949 89
imp 104 18352
= 358 359
imp 18354 89
all 18355
imp 18356 89
+ 395 112
= 18358 359
imp 18359 89
imp 18357 18360
imp 18361 89
= 1589 750
imp 18363 89
all 18364
imp 18365 89
+ 8104 127
= 18367 750
imp 18368 89
imp 18366 18369
imp 18370 89
imp 5699 89
imp 37 18372
imp 18373 89
imp 15527 18374
imp 18371 18375
= 1477 757
imp 18377 89
all 18378
imp 18379 89
+ 10877 359
= 18381 757
imp 18382 89
imp 18380 18383
imp 18384 89
imp 8928 89
imp 401 18386
imp 18387 89
imp 18202 18388
imp 18385 18389
all 18390
+ 4731 17
= 18392 902
imp 18393 89
imp 17765 18394
imp 18395 89
imp 2704 403
imp 18397 89
imp 18218 18398
imp 18396 18399
all 18400
all 18401
spec 18241 5 18257
spec 18402 112 18403
spec 18391 1 18404
spec 18376 17 18405
mp 18362 18406 2660
mp 18351 18407 2660
mp 18353 18408 18266
intro 18409
dne 18410
intro 18411
mp 384 2660 2660
mp 18343 18413 2660
intro 18414
mp 18351 18412 18415
mp 5949 2660 18416
intro 18417
gen 18418
mp 18345 2660 18419
intro 18420
dne 18421
intro 18422
mp 18346 2660 2660
intro 18424
intro 18425
mp 18348 2660 18426
intro 18427
dne 18428
mp 18346 18423 18429
intro 18430
mp 7954 2660 2660
intro 18432
intro 18433
mp 18348 2660 18434
intro 18435
dne 18436
mp 7954 18431 18437
intro 18438
imp 1328 3972
imp 610 18349
imp 18441 89
imp 18440 18442
mp 18441 2660 2660
intro 18444
intro 18445
mp 18443 2660 18446
intro 18447
dne 18448
mp 610 18449 5717
mp 18349 18439 18450
intro 18451
mp 18340 2660 2660
mp 1052 18453 2660
intro 18454
mp 18342 18452 18455
mp 37 2660 18456
intro 18457
gen 18458
mp 1054 2660 18459
intro 18460
dne 18461
intro 18462
mp 1055 2660 2660
intro 18464
intro 18465
mp 1057 2660 18466
intro 18467
dne 18468
mp 1055 18463 18469
intro 18470
mp 952 2660 2660
intro 18472
intro 18473
mp 1057 2660 18474
intro 18475
dne 18476
mp 952 18471 18477
intro 18478
mp 1059 2660 2660
intro 18480
intro 18481
mp 1061 2660 18482
intro 18483
dne 18484
mp 274 18485 5658
mp 1058 18479 18486
mp 104 2660 18487
intro 18488
mp 312 2660 2660
intro 18490
intro 18491
mp 324 2660 18492
intro 18493
dne 18494
mp 268 18495 2660
subst 1748 1 112 18496 5594
mp 1050 2660 2660
intro 18498
intro 18499
mp 1061 2660 18500
intro 18501
dne 18502
mp 268 18503 2660
subst 402 112 1 18497 18504
mp 104 2660 18505
intro 18506
mp 2773 18489 18507
intro 18508
dne 18509
intro 18510
intro 18511
gen 18512
gen 18513
gen 18514
gen 18515
mp 1068 18336 18516
intro 18517
imp 1158 89
all 18519
imp 18520 89
imp 1046 18521
all 18522
imp 1130 89
all 18524
imp 18525 89
ind 1046
spec 18524 51 2660
mp 520 18528 12764
intro 18529
mp 18526 18527 18530
imp 15754 89
all 18532
imp 18533 89
spec 18532 12481 2660
= 12014 11891
imp 18536 89
all 18537
imp 18538 89
+ 11896 12012
= 17 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18539 18545
imp 18546 89
imp 18547 89
imp 15743 18548
imp 18549 89
imp 18550 89
imp 466 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
imp 1208 18559
= 12086 1014
imp 18561 89
all 18562
imp 18563 89
+ 1019 12084
= 17 18565
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
imp 18564 18570
imp 18571 89
imp 18572 89
imp 15765 18573
imp 18574 89
imp 18575 89
imp 466 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 1280 18584
all 18585
spec 1042 17 2660
spec 18586 5 18587
spec 18560 1 18588
mp 1000 18589 2660
mp 1039 18535 18590
intro 18591
mp 18534 2660 18592
intro 18593
gen 18594
mp 1045 2660 18595
intro 18596
dne 18597
intro 18598
gen 18599
mp 18523 18531 18600
gen 18601
mp 1048 18518 18602
intro 18603
* 127 750
s 18605
+ 18606 1
= 18607 11891
imp 18608 89
all 18609
imp 18610 89
+ 11896 18605
= 17 18612
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 18611 18617
imp 18618 89
imp 18619 89
imp 15743 18620
imp 18621 89
imp 18622 89
imp 466 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
* 359 757
s 18632
+ 18633 1
= 18634 8411
imp 18635 89
all 18636
imp 18637 89
+ 8416 18632
= 17 18639
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18638 18644
imp 18645 89
imp 18646 89
imp 17352 18647
imp 18648 89
imp 18649 89
imp 466 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
= 7 627
imp 18659 89
all 18660
imp 18661 89
* 1 627
+ 18663 5
= 750 18664
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18662 18669
imp 18670 89
imp 18671 485
imp 8402 18672
all 18673
all 18674
imp 18675 89
imp 18646 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 766 485
imp 8486 18684
all 18685
all 18686
imp 18687 89
imp 8505 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
= 935 904
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 901 18701
imp 18702 89
imp 18703 485
imp 895 18704
all 18705
all 18706
imp 18707 89
imp 891 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
all 18716
all 18717
spec 927 5 2660
spec 18718 1 18719
spec 925 231 18720
spec 18696 16383 18721
* 750 902
s 18723
+ 18724 1
= 18725 8492
imp 18726 89
all 18727
imp 18728 89
+ 8497 18723
= 17 18730
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
imp 18729 18735
imp 18736 89
imp 18737 89
imp 17435 18738
imp 18739 89
imp 18740 89
imp 466 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 10499 8978
all 18750
all 18751
* 757 935
s 18753
+ 18754 1
= 18755 10505
imp 18756 89
all 18757
imp 18758 89
+ 10510 18753
= 17 18760
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 18759 18765
imp 18766 89
imp 18767 89
imp 18752 18768
imp 18769 89
imp 18770 89
imp 466 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
all 18777
imp 18778 89
= 112 459
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
imp 457 18784
imp 18785 89
= 359 2257
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 2256 18791
imp 18792 89
imp 17602 18793
imp 8486 18794
all 18795
all 18796
= 112 18730
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
imp 18729 18802
imp 18803 89
imp 18804 89
imp 18797 18805
imp 18806 89
imp 18807 89
imp 18786 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
spec 18777 5 2660
spec 18811 1 2660
= 451 6195
imp 18816 89
all 18817
imp 18818 89
+ 18061 51
= 127 18820
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 18819 18825
imp 18826 89
= 219 1001
imp 18828 89
all 18829
imp 18830 89
= 219 7293
imp 18832 89
all 18833
imp 18834 89
= 7 6171
imp 18836 89
all 18837
imp 18838 89
* 1 6171
+ 18840 5
= 359 18841
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 18839 18846
imp 18847 89
imp 18848 18054
imp 18835 18849
spec 18674 0 2660
spec 18850 51 18851
spec 229 359 2660
mp 18831 18852 18853
mp 18827 18854 2660
mp 466 2660 18855
imp 2558 89
* 489 359
s 18858
= 1253 18859
imp 18860 89
all 18861
imp 18862 89
* 1 18859
+ 18864 1251
= 750 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 18863 18870
imp 18871 89
+ 489 1
= 18873 1414
imp 18874 89
all 18875
imp 18876 89
= 2097 1478
imp 18878 89
all 18879
imp 18880 89
* 2096 750
s 18882
= 7 18883
imp 18884 89
all 18885
imp 18886 89
* 1 18883
+ 18888 5
= 757 18889
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 18887 18894
imp 18895 89
* 2096 127
s 18897
= 7 18898
imp 18899 89
all 18900
imp 18901 89
* 1 18898
+ 18903 5
= 359 18904
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
imp 18902 18909
imp 18910 89
imp 18896 18911
imp 18881 18912
* 1 902
imp 911 18671
imp 10499 18915
all 18916
spec 18917 6 2660
spec 18913 18914 18918
= 2097 6
imp 18920 89
all 18921
imp 18922 89
imp 5902 18923
spec 175 6 2660
spec 18924 757 18925
mp 1585 18926 2660
mp 18877 18919 18927
* 231 750
s 18929
= 7 18930
imp 18931 89
all 18932
imp 18933 89
* 1 18930
+ 18935 5
= 757 18936
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
imp 18934 18941
imp 18942 89
= 2252 18883
imp 18944 89
all 18945
imp 18946 89
+ 18888 2250
= 757 18948
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
imp 18947 18953
imp 18954 89
imp 18943 18955
imp 18228 18956
* 489 757
s 18958
= 8965 18959
imp 18960 89
all 18961
imp 18962 89
* 1 18959
+ 18964 8963
= 902 18965
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 18963 18970
imp 18971 89
imp 911 18972
imp 8072 18973
all 18974
spec 18975 5 2660
spec 18957 1 18976
mp 1585 18977 2660
all 18917
imp 10550 945
all 18980
all 18981
= 380 1478
imp 18983 89
all 18984
imp 18985 89
imp 837 18943
imp 18986 18987
imp 18982 18988
= 169 3683
imp 18990 89
all 18991
imp 18992 89
* 168 935
s 18994
= 7 18995
imp 18996 89
all 18997
imp 18998 89
* 1 18995
+ 19000 5
= 1416 19001
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
imp 18999 19006
imp 19007 89
imp 19008 911
imp 18993 19009
all 19010
all 19011
imp 18671 911
imp 10499 19013
imp 19012 19014
all 19015
* 168 1416
s 19017
= 7 19018
imp 19019 89
all 19020
imp 19021 89
* 1 19018
+ 19023 5
= 1469 19024
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
imp 19022 19029
imp 19030 89
imp 19031 944
imp 749 19032
all 19033
all 19034
imp 766 944
imp 952 19036
imp 19035 19037
all 19038
all 19039
* 168 1469
s 19041
= 7 19042
imp 19043 89
all 19044
imp 19045 89
* 1 19042
+ 19047 5
= 1390 19048
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 19046 19053
imp 19054 89
= 1416 759
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
imp 756 19060
imp 19061 89
imp 19055 19062
imp 749 19063
all 19064
all 19065
= 902 856
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
imp 854 19071
imp 19072 89
imp 19073 19008
imp 952 19074
imp 19066 19075
all 19076
all 19077
all 19078
* 168 1390
s 19080
= 7 19081
imp 19082 89
all 19083
imp 19084 89
* 1 19081
+ 19086 5
= 1648 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 19085 19092
imp 19093 89
imp 19094 766
imp 749 19095
all 19096
all 19097
imp 959 19031
imp 952 19099
imp 19098 19100
all 19101
all 19102
all 19103
all 19104
= 3650 937
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
imp 934 19110
imp 19111 89
imp 19112 766
imp 749 19113
all 19114
all 19115
= 1390 759
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
imp 756 19121
imp 19122 89
imp 959 19123
imp 952 19124
imp 19116 19125
all 19126
all 19127
all 19128
all 19129
all 19130
spec 968 359 2660
spec 19131 127 19132
spec 19105 112 19133
spec 19079 17 19134
spec 19040 7293 19135
spec 19016 5 19136
spec 18989 1 19137
mp 18979 19138 2660
mp 8402 19139 2660
mp 485 19140 2660
mp 18671 18978 19141
mp 18872 18928 19142
intro 19143
= 25 902
imp 19145 89
all 19146
imp 19147 89
imp 403 5902
imp 121 19149
spec 210 5 2660
spec 19150 757 19151
spec 3557 757 3558
mp 8402 19153 2660
mp 19148 19152 19154
mp 18857 19155 2660
mp 1585 19144 19156
mp 1265 2660 19157
intro 19158
* 17 1416
s 19160
+ 19161 1
* 11667 127
s 19163
= 19162 19164
imp 19165 89
all 19166
imp 19167 89
* 1 19164
+ 19169 19160
= 359 19170
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
imp 19168 19175
imp 19176 89
subst 331 5 757 2660 7164
* 10554 127
s 19179
= 2252 19180
imp 19181 89
all 19182
imp 19183 89
* 1 19180
+ 19185 2250
= 359 19186
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 19184 19191
imp 19192 89
* 1414 112
s 19194
= 7 19195
imp 19196 89
all 19197
imp 19198 89
* 1 19195
+ 19200 5
= 127 19201
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
imp 19199 19206
imp 19207 89
= 7464 19195
imp 19209 89
all 19210
imp 19211 89
+ 19200 757
= 127 19213
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 19212 19218
imp 19219 89
* 1478 127
s 19221
= 1415 19222
imp 19223 89
all 19224
imp 19225 89
* 1 19222
+ 19227 902
= 359 19228
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
imp 19226 19233
imp 19234 89
= 7 19222
imp 19236 89
all 19237
imp 19238 89
+ 19227 5
= 359 19240
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
imp 19239 19245
imp 19246 89
imp 19247 5414
imp 19235 19248
* 1417 359
s 19250
= 169 19251
imp 19252 89
all 19253
imp 19254 89
* 1 19251
+ 19256 17
= 750 19257
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 19255 19262
imp 19263 89
= 7 19251
imp 19265 89
all 19266
imp 19267 89
+ 19256 5
= 750 19269
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
imp 19268 19274
imp 19275 89
imp 19276 104
imp 19264 19277
all 19278
= 169 18930
imp 19280 89
all 19281
imp 19282 89
+ 18935 17
= 757 19284
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
imp 19283 19289
imp 19290 89
imp 18943 104
imp 19291 19292
all 19293
all 19294
= 902 704
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
imp 702 19300
imp 19301 89
= 902 830
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
imp 829 19307
imp 19308 89
imp 19309 104
imp 19302 19310
all 19311
all 19312
all 19313
spec 843 112 2660
spec 19314 17 19315
spec 19295 757 19316
spec 19279 750 19317
spec 19249 1 19318
* 1414 359
s 19320
= 7464 19321
imp 19322 89
all 19323
imp 19324 89
* 1 19321
+ 19326 757
= 750 19327
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 19325 19332
imp 19333 89
= 1415 1414
imp 19335 89
all 19336
imp 19337 89
= 4673 1478
imp 19339 89
all 19340
imp 19341 89
* 1478 750
s 19343
= 7 19344
imp 19345 89
all 19346
imp 19347 89
* 1 19344
+ 19349 5
= 757 19350
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
imp 19348 19355
imp 19356 89
imp 19357 19247
imp 19342 19358
spec 18917 757 2660
spec 19359 750 19360
spec 92 7293 2660
mp 19338 19361 19362
mp 19334 19363 2660
mp 19220 19319 19364
= 169 667
imp 19366 89
all 19367
imp 19368 89
* 1 667
+ 19370 17
= 359 19371
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
imp 19369 19376
imp 19377 89
subst 19378 5 757 2660 2660
mp 19208 19365 19379
subst 19193 750 1 19380 2660
subst 19177 757 5 19178 19381
mp 1265 2660 19382
intro 19383
mp 18857 19159 19384
intro 19385
dne 19386
intro 19387
intro 19388
gen 19389
gen 19390
mp 17352 2660 19391
mp 18646 19392 2660
intro 19393
mp 18649 18856 19394
intro 19395
mp 18652 18815 19396
intro 19397
mp 18813 18814 19398
intro 19399
intro 19400
mp 18675 2660 2660
intro 19402
intro 19403
mp 18677 2660 19404
intro 19405
dne 19406
mp 18675 19401 19407
intro 19408
mp 18646 2660 2660
intro 19410
intro 19411
mp 18677 2660 19412
intro 19413
dne 19414
mp 18646 19409 19415
intro 19416
mp 18678 19417 2660
mp 18779 2660 19418
intro 19419
gen 19420
mp 18680 2660 19421
intro 19422
dne 19423
mp 18749 2660 19424
intro 19425
gen 19426
mp 18683 18722 19427
intro 19428
dne 19429
intro 19430
mp 891 2660 2660
intro 19432
intro 19433
mp 990 2660 19434
intro 19435
dne 19436
mp 891 19431 19437
intro 19438
mp 988 2660 2660
intro 19440
intro 19441
mp 990 2660 19442
intro 19443
dne 19444
mp 988 19439 19445
intro 19446
mp 991 2660 2660
intro 19448
intro 19449
mp 993 2660 19450
intro 19451
dne 19452
mp 991 19447 19453
intro 19454
mp 993 2660 18006
intro 19456
dne 19457
mp 466 19455 19458
intro 19459
mp 994 19460 2660
mp 18658 2660 19461
intro 19462
gen 19463
mp 996 2660 19464
intro 19465
dne 19466
mp 18631 2660 19467
intro 19468
gen 19469
mp 999 2660 19470
intro 19471
dne 19472
intro 19473
gen 19474
gen 19475
gen 19476
mp 1043 18604 19477
intro 19478
* 231 757
s 19480
= 7 19481
imp 19482 89
all 19483
imp 19484 89
* 1 19481
+ 19486 5
= 902 19487
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 19485 19492
imp 19493 89
imp 19494 89
all 19495
imp 944 89
all 19497
imp 19498 89
= 1416 478
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
imp 476 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
all 19509
spec 589 750 2660
spec 19510 359 19511
spec 19499 5 19512
= 169 19481
imp 19514 89
all 19515
imp 19516 89
+ 19486 17
= 902 19518
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 19517 19523
imp 19524 89
* 357 902
s 19526
= 7 19527
imp 19528 89
all 19529
imp 19530 89
* 1 19527
+ 19532 5
= 935 19533
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
imp 19531 19538
imp 19539 89
* 357 750
s 19541
= 169 19542
imp 19543 89
all 19544
imp 19545 89
* 1 19542
+ 19547 17
= 757 19548
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
imp 19546 19553
imp 19554 89
= 7 19542
imp 19556 89
all 19557
imp 19558 89
+ 19547 5
= 757 19560
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
imp 19559 19565
imp 19566 89
imp 19567 104
imp 19555 19568
* 360 757
s 19570
= 169 19571
imp 19572 89
all 19573
imp 19574 89
* 1 19571
+ 19576 17
= 902 19577
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 19575 19582
imp 19583 89
= 7 19571
imp 19585 89
all 19586
imp 19587 89
+ 19576 5
= 902 19589
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
imp 19588 19594
imp 19595 89
imp 19596 104
imp 19584 19597
all 19598
* 231 902
s 19600
= 169 19601
imp 19602 89
all 19603
imp 19604 89
* 1 19601
+ 19606 17
= 935 19607
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
imp 19605 19612
imp 19613 89
= 7 19601
imp 19615 89
all 19616
imp 19617 89
+ 19606 5
= 935 19619
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
imp 19618 19624
imp 19625 89
imp 19626 104
imp 19614 19627
all 19628
all 19629
= 1416 704
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
imp 702 19635
imp 19636 89
= 1416 830
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
imp 829 19642
imp 19643 89
imp 19644 104
imp 19637 19645
all 19646
all 19647
all 19648
spec 843 359 2660
spec 19649 127 19650
spec 19630 17 19651
spec 19599 1 19652
spec 19569 5 19653
imp 19540 19567
imp 18357 19655
imp 895 19009
all 19657
spec 19658 17 2660
spec 19656 1 19659
mp 18340 19660 2660
mp 19494 19661 2660
mp 17720 19654 19662
mp 17898 19663 2660
subst 19540 1 5 19664 2660
mp 19525 2660 19665
intro 19666
gen 19667
mp 19496 19513 19668
intro 19669
dne 19670
intro 19671
intro 19672
intro 19673
gen 19674
gen 19675
gen 19676
gen 19677
gen 19678
gen 19679
gen 19680
mp 969 19479 19681
intro 19682
imp 614 556
imp 223 19684
all 19685
+ 359 17
+ 19687 1
= 19688 5
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 19686 19693
imp 19694 89
imp 19695 89
imp 223 19696
imp 19697 89
imp 19698 89
all 19699
+ 750 112
+ 19701 1
= 19702 5
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 559 19707
imp 19708 89
imp 19709 89
imp 223 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
spec 569 113 2660
spec 19715 5 19716
imp 944 485
imp 1162 19718
all 19719
all 19720
imp 19721 89
imp 1232 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 911 863
imp 895 19731
all 19732
all 19733
imp 19734 89
all 19735
imp 2296 556
imp 223 19737
all 19738
imp 944 863
imp 1162 19740
all 19741
all 19742
imp 19743 89
all 19744
imp 19745 89
imp 8865 19746
imp 19739 19747
imp 223 19748
= 9041 5
imp 19750 89
all 19751
imp 19752 89
imp 19008 863
imp 749 19754
all 19755
all 19756
imp 19757 89
all 19758
imp 19759 89
imp 19753 19760
imp 559 19761
imp 223 19762
all 19763
= 1469 759
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 756 19769
imp 19770 89
imp 19771 863
imp 749 19772
all 19773
all 19774
imp 19775 89
all 19776
imp 19777 89
imp 17769 19778
imp 559 19779
imp 223 19780
all 19781
all 19782
spec 876 127 2660
spec 19783 112 19784
spec 19764 17 19785
spec 19749 1 19786
mp 223 19787 2660
mp 19686 19788 2660
= 2244 19687
imp 19790 89
all 19791
imp 19792 89
= 8861 19701
imp 19794 89
all 19795
imp 19796 89
imp 19706 8865
imp 19797 19798
= 9041 17
imp 19800 89
all 19801
imp 19802 89
imp 108 19753
imp 19803 19804
all 19805
spec 125 127 2660
spec 19806 10023 19807
spec 19799 1 19808
= 10023 10023
spec 19791 5 2660
refl 10023
law 19812
mp 19810 19811 19813
intro 19814
mp 19793 19809 19815
mp 19692 19816 2660
mp 5698 19789 19817
imp 19008 485
imp 1585 19819
all 19820
all 19821
imp 19822 89
imp 1604 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
* 360 112
s 19832
= 358 19833
imp 19834 89
all 19835
imp 19836 89
* 1 19833
+ 19838 127
= 5 19839
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 19837 19844
imp 19845 89
= 127 18664
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
imp 18662 19851
imp 19852 89
= 112 18664
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
imp 18662 19858
imp 19859 89
imp 19853 19860
imp 1162 19861
all 19862
all 19863
imp 19864 89
imp 19846 19865
imp 19866 89
imp 19867 89
all 19868
imp 2296 662
imp 223 19870
all 19871
imp 8128 735
imp 223 19873
all 19874
* 1001 127
s 19876
= 169 19877
imp 19878 89
all 19879
imp 19880 89
* 1 19877
+ 19882 17
= 5 19883
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 19881 19888
imp 19889 89
= 359 759
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 756 19895
imp 19896 89
imp 19897 773
imp 1585 19898
all 19899
all 19900
imp 19901 89
imp 19890 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
imp 552 19907
imp 19875 19908
imp 274 19909
imp 552 618
imp 223 19911
all 19912
= 5 17891
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 17890 19918
imp 19919 89
= 750 904
imp 19921 89
all 19922
imp 19923 89
imp 19924 89
imp 901 19925
imp 19926 89
= 112 904
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 901 19932
imp 19933 89
imp 19927 19934
imp 749 19935
all 19936
all 19937
imp 19938 89
imp 19920 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 614 19944
imp 19913 19945
imp 610 19946
all 19947
spec 789 1 2660
spec 788 5 19949
spec 19948 112 19950
spec 19910 17 19951
mp 301 19952 2660
mp 19872 19953 2660
= 19702 17
imp 19955 89
all 19956
imp 19957 89
= 113 19701
imp 19959 89
all 19960
imp 19961 89
+ 757 127
= 128 19963
imp 19964 89
all 19965
imp 19966 89
+ 19963 1
= 19968 5
imp 19969 89
all 19970
imp 19971 89
imp 19972 848
imp 19967 19973
spec 8874 19687 8875
spec 19974 5 19975
+ 17 359
= 19977 19687
spec 19960 359 2660
spec 10062 359 10063
mp 19978 19979 19980
intro 19981
mp 19962 19976 19982
mp 19958 19983 2660
mp 117 19954 19984
imp 19031 485
imp 7289 19986
all 19987
all 19988
imp 19989 89
imp 8042 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
spec 19996 1 2660
imp 944 19860
imp 1162 20000
all 20001
all 20002
imp 20003 89
imp 19846 20004
imp 20005 89
spec 19826 17 2660
mp 19846 2660 2660
= 359 18936
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
imp 18934 20013
imp 20014 89
= 127 18936
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 18934 20020
imp 20021 89
imp 20015 20022
imp 17765 20023
= 359 904
imp 20025 89
all 20026
imp 20027 89
imp 20028 89
imp 901 20029
imp 20030 89
imp 19927 20031
imp 7289 20032
all 20033
spec 20034 5 2660
spec 20024 1 20035
mp 1162 20036 2660
* 231 935
s 20038
= 7 20039
imp 20040 89
all 20041
imp 20042 89
* 1 20039
+ 20044 5
= 1416 20045
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
imp 20043 20050
imp 20051 89
imp 20052 20015
imp 17765 20053
imp 19031 19927
imp 7289 20055
all 20056
spec 20057 5 2660
spec 20054 1 20058
mp 1162 20059 2660
mp 944 20060 2660
mp 19853 20037 20061
intro 20062
intro 20063
gen 20064
gen 20065
mp 20003 20008 20066
intro 20067
mp 20006 20007 20068
intro 20069
mp 19828 19999 20070
intro 20071
intro 20072
mp 19864 2660 2660
intro 20074
intro 20075
mp 19866 2660 20076
intro 20077
dne 20078
mp 19864 20073 20079
intro 20080
intro 20008
intro 20082
mp 19866 2660 20083
intro 20084
dne 20085
mp 19846 20081 20086
intro 20087
mp 19867 20088 2660
mp 19998 2660 20089
intro 20090
gen 20091
mp 19869 19985 20092
intro 20093
dne 20094
mp 19831 2660 20095
intro 20096
gen 20097
mp 19736 19818 20098
intro 20099
dne 20100
intro 20101
mp 19692 2660 2660
intro 20103
intro 20104
mp 19694 2660 20105
intro 20106
dne 20107
mp 19692 20102 20108
intro 20109
mp 19686 2660 2660
intro 20111
intro 20112
mp 19694 2660 20113
intro 20114
dne 20115
mp 19686 20110 20116
intro 20117
mp 19695 2660 2660
intro 20119
intro 20120
mp 19697 2660 20121
intro 20122
dne 20123
mp 19695 20118 20124
intro 20125
intro 12695
intro 20127
mp 19697 2660 20128
intro 20129
dne 20130
mp 223 20126 20131
intro 20132
mp 19698 20133 2660
mp 19730 2660 20134
intro 20135
gen 20136
mp 19700 19717 20137
intro 20138
dne 20139
gen 20140
gen 20141
gen 20142
gen 20143
mp 928 19683 20144
intro 20145
imp 911 19860
imp 7954 20147
all 20148
all 20149
imp 20150 89
all 20151
imp 20152 89
imp 552 20153
all 20154
= 25 17
imp 20156 89
all 20157
imp 20158 89
spec 20154 5 2660
spec 92 5 2660
mp 20159 20160 20161
intro 20162
= 169 357
imp 20164 89
all 20165
imp 20166 89
imp 20167 20147
all 20168
all 20169
imp 20170 89
all 20171
imp 20172 89
imp 253 20173
imp 20154 20174
all 20175
= 2 17
imp 20177 89
all 20178
imp 20179 89
imp 470 864
all 20181
all 20182
imp 20183 89
all 20184
imp 20185 89
imp 20180 20186
ind 20154
= 0 478
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
imp 476 20193
imp 20194 89
imp 18671 20195
imp 470 20196
all 20197
all 20198
spec 20184 0 2660
= 169 17
imp 20201 89
all 20202
imp 20203 89
spec 181 5 2660
= 380 0
imp 20206 89
all 20207
imp 20208 89
imp 97 5902
imp 20209 20210
spec 17778 0 17779
spec 20211 5 20212
mp 470 20213 2660
spec 97 5 2660
mp 20180 20214 20215
mp 20204 20205 20216
intro 20217
dne 20218
intro 20219
intro 20220
gen 20221
gen 20222
mp 20199 20200 20223
intro 20224
intro 20225
mp 20187 20188 20226
= 169 360
imp 20228 89
all 20229
imp 20230 89
imp 944 773
imp 20231 20232
all 20233
all 20234
imp 20235 89
all 20236
imp 20237 89
imp 18943 89
all 20239
imp 911 89
all 20241
imp 20242 89
= 935 478
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 476 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
all 20253
spec 589 359 2660
spec 20254 127 20255
spec 20243 5 20256
imp 19008 19934
imp 1005 20258
all 20259
all 20260
imp 20261 89
all 20262
imp 20263 89
* 357 359
s 20265
= 169 20266
imp 20267 89
all 20268
imp 20269 89
* 1 20266
+ 20271 17
= 5 20272
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
imp 20270 20277
imp 20278 89
imp 20031 19934
imp 895 20280
all 20281
all 20282
imp 20283 89
imp 20279 20284
imp 20285 89
imp 20286 89
all 20287
= 59 750
imp 20289 89
all 20290
imp 20291 89
imp 2296 20292
imp 223 20293
all 20294
* 360 750
s 20296
= 169 20297
imp 20298 89
all 20299
imp 20300 89
* 1 20297
+ 20302 17
= 5 20303
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 20301 20308
imp 20309 89
= 750 937
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
imp 934 20315
imp 20316 89
= 112 937
imp 20318 89
all 20319
imp 20320 89
imp 20321 89
imp 934 20322
imp 20323 89
imp 20317 20324
imp 1162 20325
all 20326
all 20327
imp 20328 89
imp 20310 20329
imp 20330 89
imp 20331 89
all 20332
imp 20333 89
imp 2296 20334
imp 20295 20335
imp 2230 20336
= 59 757
imp 20338 89
all 20339
imp 20340 89
imp 552 20341
imp 223 20342
all 20343
= 5 19518
imp 20345 89
all 20346
imp 20347 89
imp 20348 89
imp 19517 20349
imp 20350 89
= 757 19001
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 18999 20356
imp 20357 89
= 112 19001
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 18999 20363
imp 20364 89
imp 20358 20365
imp 749 20366
all 20367
all 20368
imp 20369 89
imp 20351 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 8128 20375
imp 20344 20376
imp 1451 20377
all 20378
= 902 759
imp 20380 89
all 20381
imp 20382 89
imp 20383 89
imp 756 20384
imp 20385 89
imp 20386 773
imp 749 20387
all 20388
all 20389
imp 20390 89
imp 745 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 552 20396
imp 738 20397
imp 274 20398
all 20399
all 20400
spec 789 5 2660
spec 20401 112 20402
spec 20379 17 20403
spec 20337 1 20404
mp 610 20405 2660
imp 8154 20292
imp 223 20407
spec 20408 1 2660
mp 223 20409 2660
imp 5698 108
imp 9101 20411
spec 124 112 12275
spec 20412 359 20413
mp 614 20414 2660
mp 8860 20415 2660
mp 8128 20410 20416
intro 20417
intro 20418
gen 20419
mp 621 20406 20420
= 9041 127
imp 20422 89
all 20423
imp 20424 89
imp 17769 108
imp 19148 20426
spec 124 750 12275
spec 20427 112 20428
* 357 757
s 20430
= 7 20431
imp 20432 89
all 20433
imp 20434 89
* 1 20431
+ 20436 5
= 902 20437
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
imp 20435 20442
imp 20443 89
imp 20444 8550
imp 944 8593
all 20446
= 8 1416
imp 20448 89
all 20449
imp 20450 89
imp 19506 20451
all 20452
all 20453
spec 794 750 2660
spec 20454 359 20455
spec 20447 17 20456
spec 20445 1 20457
mp 18943 20458 2660
mp 8154 20429 20459
mp 20425 20460 2660
mp 614 20421 20461
imp 19031 20324
imp 11886 20463
all 20464
all 20465
imp 20466 89
all 20467
imp 20468 89
spec 20467 1 2660
imp 4142 89
= 380 757
imp 20472 89
all 20473
imp 20474 89
= 750 19619
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
imp 19618 20480
imp 20481 89
= 127 19619
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
imp 19618 20487
imp 20488 89
imp 20482 20489
imp 20475 20490
= 359 19001
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
imp 18999 20496
imp 20497 89
imp 20358 20498
imp 1585 20499
all 20500
spec 20501 5 2660
spec 20491 1 20502
mp 895 20503 2660
* 231 1416
s 20505
= 7 20506
imp 20507 89
all 20508
imp 20509 89
* 1 20506
+ 20511 5
= 1469 20512
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 20510 20517
imp 20518 89
imp 20519 20482
imp 20475 20520
imp 19055 20358
imp 1585 20522
all 20523
spec 20524 5 2660
spec 20521 1 20525
mp 895 20526 2660
mp 19008 20527 2660
mp 20031 20504 20528
intro 20529
spec 19150 359 19151
spec 3557 359 3558
mp 1005 20532 2660
mp 8885 20531 20533
mp 20471 20534 2660
mp 895 20530 20535
mp 19934 2660 20536
intro 20537
* 6 902
s 20539
= 169 20540
imp 20541 89
all 20542
imp 20543 89
* 1 20540
+ 20545 17
= 127 20546
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
imp 20544 20551
imp 20552 89
subst 331 5 359 2660 7164
* 1001 935
s 20555
= 7 20556
imp 20557 89
all 20558
imp 20559 89
* 1 20556
+ 20561 5
= 1416 20562
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
imp 20560 20567
imp 20568 89
* 7293 902
s 20570
= 7 20571
imp 20572 89
all 20573
imp 20574 89
* 1 20571
+ 20576 5
= 127 20577
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
imp 20575 20582
imp 20583 89
= 358 20556
imp 20585 89
all 20586
imp 20587 89
+ 20561 127
= 1416 20589
imp 20590 89
all 20591
imp 20592 89
imp 20593 89
imp 20588 20594
imp 20595 89
* 7293 1416
s 20597
= 1589 20598
imp 20599 89
all 20600
imp 20601 89
* 1 20598
+ 20603 359
= 1469 20604
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
imp 20602 20609
imp 20610 89
= 7 20598
imp 20612 89
all 20613
imp 20614 89
+ 20603 5
= 1469 20616
imp 20617 89
all 20618
imp 20619 89
imp 20620 89
imp 20615 20621
imp 20622 89
imp 20623 5699
imp 20611 20624
* 1414 1469
s 20626
= 169 20627
imp 20628 89
all 20629
imp 20630 89
* 1 20627
+ 20632 17
= 1390 20633
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
imp 20631 20638
imp 20639 89
= 7 20627
imp 20641 89
all 20642
imp 20643 89
+ 20632 5
= 1390 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
imp 20644 20650
imp 20651 89
imp 20652 104
imp 20640 20653
all 20654
* 231 1390
s 20656
= 169 20657
imp 20658 89
all 20659
imp 20660 89
* 1 20657
+ 20662 17
= 1648 20663
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
imp 20661 20668
imp 20669 89
= 7 20657
imp 20671 89
all 20672
imp 20673 89
+ 20662 5
= 1648 20675
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
imp 20674 20680
imp 20681 89
imp 20682 104
imp 20670 20683
all 20684
all 20685
= 3650 704
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 702 20691
imp 20692 89
= 3650 830
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
imp 829 20698
imp 20699 89
imp 20700 104
imp 20693 20701
all 20702
all 20703
all 20704
spec 843 935 2660
spec 20705 902 20706
spec 20686 359 20707
spec 20655 112 20708
spec 20625 1 20709
mp 20596 20710 2660
mp 20569 20711 2660
subst 20584 112 1 20712 2660
intro 20713
* 6 1416
s 20715
= 169 20716
imp 20717 89
all 20718
imp 20719 89
* 1 20716
+ 20721 17
= 1469 20722
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 20720 20727
imp 20728 89
refl 359
law 20730
subst 2604 359 5 20554 20731
subst 20729 5 359 20732 2660
mp 20569 20714 20733
subst 20553 359 5 20554 20734
mp 19934 2660 20735
intro 20736
mp 20471 20538 20737
intro 20738
dne 20739
intro 20740
intro 20741
gen 20742
gen 20743
mp 20261 20470 20744
intro 20745
intro 20746
mp 20283 2660 2660
intro 20748
intro 20749
mp 20285 2660 20750
intro 20751
dne 20752
mp 20283 20747 20753
intro 20754
mp 20279 2660 2660
intro 20756
intro 20757
mp 20285 2660 20758
intro 20759
dne 20760
mp 20279 20755 20761
intro 20762
mp 20286 20763 2660
mp 20469 2660 20764
intro 20765
gen 20766
mp 20288 20462 20767
intro 20768
dne 20769
mp 20264 2660 20770
intro 20771
gen 20772
mp 20240 20257 20773
intro 20774
dne 20775
mp 20238 2660 20776
intro 20777
gen 20778
mp 20152 12617 20779
intro 20780
dne 20781
intro 20782
= 25 168
imp 20784 89
all 20785
imp 20786 89
imp 186 108
imp 20787 20788
spec 124 193 12275
spec 20789 17 20790
spec 102 1 2660
mp 102 20791 20792
mp 253 20793 2660
mp 552 20783 20794
intro 20795
intro 20796
gen 20797
mp 20176 20227 20798
mp 20155 20163 20799
intro 20800
intro 20801
intro 20802
gen 20803
gen 20804
gen 20805
gen 20806
mp 877 20146 20807
intro 20808
+ 712 5
= 20810 359
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
imp 829 20815
imp 20816 89
+ 712 17
= 20818 359
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
imp 702 20823
imp 20824 89
= 380 20266
imp 20826 89
all 20827
imp 20828 89
* 20266 1
+ 20830 112
= 20831 750
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20829 20836
imp 20837 89
= 7 20266
imp 20839 89
all 20840
imp 20841 89
+ 20830 5
= 20843 750
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
imp 20842 20848
imp 20849 89
imp 20850 402
imp 20838 20851
* 20297 1
+ 20853 17
= 20854 757
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 20301 20859
imp 20860 89
= 7 20297
imp 20862 89
all 20863
imp 20864 89
+ 20853 5
= 20866 757
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
imp 20865 20871
imp 20872 89
imp 20873 104
imp 20861 20874
all 20875
= 800 902
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
imp 799 20881
imp 20882 89
= 237 902
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
imp 235 20888
imp 20889 89
imp 20890 104
imp 20883 20891
all 20892
all 20893
spec 819 127 2660
spec 20894 471 20895
spec 20876 5 20896
spec 20852 1 20897
+ 20271 5
= 750 20899
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
imp 20842 20904
imp 20905 89
imp 20906 20850
* 752 1
+ 20908 5
= 20909 757
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 756 20914
imp 20915 89
imp 766 20916
all 20917
= 902 478
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
imp 476 20923
imp 20924 89
= 572 902
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
imp 476 20930
imp 20931 89
imp 20925 20932
all 20933
all 20934
spec 824 127 2660
spec 20935 112 20936
spec 20918 17 20937
spec 20907 5 20938
mp 711 20939 2660
mp 20825 20898 20940
spec 20907 1 20938
mp 837 20942 2660
mp 20817 20941 20943
intro 20944
intro 20945
gen 20946
gen 20947
gen 20948
gen 20949
gen 20950
mp 844 20809 20951
intro 20952
mp 476 2660 2660
intro 20954
intro 20955
mp 484 2660 20956
intro 20957
dne 20958
mp 476 2660 20959
mp 482 2660 2660
intro 20961
intro 20962
mp 484 2660 20963
intro 20964
dne 20965
spec 20820 1 2660
* 670 5
+ 20968 17
= 20969 1
subst 5965 127 478 2660 8933
= 20969 42
= 712 703
spec 66 472 2660
spec 20973 1 20974
refl 572
law 20976
subst 20972 571 477 20975 20977
subst 20970 478 127 20971 20978
mp 573 20967 20979
intro 20980
mp 20822 2660 20981
intro 20982
gen 20983
mp 481 20966 20984
intro 20985
dne 20986
mp 576 20960 20987
intro 20988
intro 20989
gen 20990
gen 20991
gen 20992
gen 20993
mp 825 20953 20994
intro 20995
imp 370 89
all 20997
+ 365 17
= 366 20999
= 6207 10061
imp 21001 5983
= 16996 13
imp 21003 18203
all 21004
spec 46 112 2660
spec 21005 17 21006
spec 21002 365 21007
+ 17579 127
= 21009 1
* 360 1
+ 21011 112
+ 17579 112
= 21012 21013
spec 8250 1 8251
= 380 360
imp 21016 89
all 21017
imp 21018 89
= 358 1001
imp 21020 89
all 21021
imp 21022 89
+ 1182 112
= 21024 750
+ 21011 127
= 21026 750
imp 21027 204
imp 21025 21028
imp 21023 21029
= 1589 7293
imp 21031 89
all 21032
imp 21033 89
+ 1590 127
= 21035 757
* 1001 1
+ 21037 359
= 21038 757
imp 21039 204
imp 21036 21040
imp 21034 21041
all 21042
= 1477 1414
imp 21044 89
all 21045
imp 21046 89
+ 7294 359
= 21048 902
* 7293 1
+ 21050 17
= 21051 902
imp 21052 204
imp 21049 21053
imp 21047 21054
all 21055
all 21056
= 358 1478
imp 21058 89
all 21059
imp 21060 89
+ 8076 112
= 21062 935
* 1414 1
+ 21064 17
= 21065 935
imp 21066 204
imp 21063 21067
imp 21061 21068
all 21069
all 21070
all 21071
= 366 1416
= 369 1416
imp 21074 204
imp 21073 21075
imp 364 21076
all 21077
all 21078
all 21079
all 21080
spec 378 359 2660
spec 21081 127 21082
spec 21072 17 21083
spec 21057 112 21084
spec 21043 1 21085
spec 21030 5 21086
mp 21019 21087 2660
mp 370 21088 2660
mp 367 21089 2660
mp 108 21015 21090
= 1589 1001
imp 21092 89
all 21093
imp 21094 89
= 21009 750
= 21012 750
imp 21097 552
imp 21096 21098
imp 21095 21099
= 1477 7293
imp 21101 89
all 21102
imp 21103 89
+ 1590 359
= 21105 757
+ 21037 127
= 21107 757
imp 21108 204
imp 21106 21109
imp 21104 21110
all 21111
= 7464 1414
imp 21113 89
all 21114
imp 21115 89
+ 7294 750
= 21117 902
imp 21118 21053
imp 21116 21119
all 21120
all 21121
spec 21072 112 21083
spec 21122 17 21123
spec 21112 5 21124
spec 21100 1 21125
mp 364 21126 2660
mp 367 21127 2660
mp 370 21128 2660
mp 204 21091 21129
subst 331 5 1 21130 7164
subst 1748 1 5 21131 5594
refl 20999
law 21133
subst 21014 5 1 21132 21134
= 1 21024
refl 369
law 21137
subst 21136 369 359 2660 21138
subst 5985 369 20999 21135 21139
subst 21010 359 20999 21140 2660
mp 21000 21008 21141
mp 5949 2660 21142
intro 21143
gen 21144
mp 20998 2660 21145
intro 21146
dne 21147
mp 37 2660 21148
intro 21149
gen 21150
mp 803 2660 21151
intro 21152
dne 21153
intro 21154
mp 811 2660 2660
intro 21156
intro 21157
mp 813 2660 21158
intro 21159
dne 21160
mp 811 21155 21161
intro 21162
mp 235 2660 2660
intro 21164
intro 21165
mp 813 2660 21166
intro 21167
dne 21168
mp 235 21163 21169
intro 21170
mp 814 21171 2660
intro 21172
mp 804 2660 2660
intro 21174
intro 21175
mp 806 2660 21176
intro 21177
dne 21178
mp 804 21173 21179
intro 21180
mp 799 2660 2660
intro 21182
intro 21183
mp 806 2660 21184
intro 21185
dne 21186
mp 799 21181 21187
intro 21188
mp 807 21189 2660
intro 21190
intro 21191
gen 21192
gen 21193
gen 21194
gen 21195
mp 820 20996 21196
intro 21197
+ 5 477
= 21199 127
spec 9099 477 2660
* 5 670
+ 17 21202
= 21203 1
spec 10084 477 10085
subst 21204 478 127 20971 21205
mp 21200 21201 21206
intro 21207
mp 9101 2660 21208
intro 21209
gen 21210
mp 481 20966 21211
intro 21212
dne 21213
intro 21214
gen 21215
gen 21216
gen 21217
gen 21218
mp 795 21198 21219
intro 21220
* 6 359
s 21222
* 21223 1
* 20266 17
s 21225
= 21224 21226
imp 21227 89
all 21228
imp 21229 89
imp 278 21230
all 21231
imp 21232 89
all 21233
imp 204 618
imp 223 21235
all 21236
* 6 750
s 21238
* 21239 1
* 18930 17
s 21241
= 21240 21242
imp 21243 89
all 21244
imp 21245 89
imp 253 21246
all 21247
imp 21248 89
all 21249
imp 21250 89
imp 21237 21251
imp 610 21252
spec 684 17 2660
spec 21253 5 21254
mp 274 21255 2660
mp 738 21256 2660
+ 20271 112
= 5 21258
imp 21259 89
all 21260
imp 21261 89
imp 21262 89
imp 20829 21263
imp 21264 89
imp 911 19934
imp 895 21266
all 21267
all 21268
imp 21269 89
imp 21265 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
s 20968
* 669 359
+ 21277 17
* 21276 21278
+ 359 21279
= 21280 704
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
imp 702 21285
imp 21286 89
* 20297 112
s 21288
* 20296 757
+ 21290 127
* 21289 21291
+ 757 21292
= 21293 759
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 756 21298
imp 21299 89
imp 766 21300
imp 749 21301
all 21302
all 21303
imp 21304 89
imp 21287 21305
imp 21306 89
s 571
* 471 127
+ 21309 5
* 21308 21310
+ 127 21311
spec 21273 21312 2660
= 25 669
imp 21314 89
all 21315
imp 21316 89
imp 121 3556
spec 175 5 2660
spec 21318 471 21319
= 128 669
imp 21321 89
all 21322
imp 21323 89
= 25 127
imp 21325 89
all 21326
imp 21327 89
imp 5698 121
imp 8813 21329
spec 9481 112 9482
spec 21330 471 21331
mp 21328 21332 2660
+ 6170 1
= 21334 669
imp 21335 89
all 21336
imp 21337 89
= 128 6170
imp 21339 89
all 21340
imp 21341 89
= 2244 6181
imp 21343 89
all 21344
imp 21345 89
= 6805 5
imp 21347 89
all 21348
imp 21349 89
imp 21350 5698
imp 21346 21351
= 8861 17
imp 21353 89
all 21354
imp 21355 89
imp 108 8865
imp 21356 21357
all 21358
spec 125 112 2660
spec 21359 6194 21360
spec 21352 471 21361
= 112 6194
imp 5699 5698
spec 110 112 2660
spec 21364 6194 21365
= 1 6170
refl 6194
law 21368
subst 21367 6194 112 6231 21369
mp 21363 21366 21370
mp 21342 21362 21371
= 219 357
imp 21373 89
all 21374
imp 21375 89
= 6805 365
imp 21377 89
all 21378
imp 21379 89
imp 5698 21380
imp 21376 21381
= 219 360
imp 21383 89
all 21384
imp 21385 89
= 6892 1182
imp 21387 89
all 21388
imp 21389 89
imp 108 21390
imp 21386 21391
all 21392
= 6892 148
imp 21394 89
all 21395
imp 21396 89
imp 108 21397
imp 274 21398
all 21399
all 21400
spec 157 51 2660
spec 21401 168 21402
spec 21393 112 21403
spec 21382 112 21404
spec 229 17 2660
mp 11801 21405 21406
mp 6272 21407 6307
mp 21338 21372 21408
mp 21324 21333 21409
mp 21317 21320 21410
mp 702 2660 21411
* 1 21310
+ 21413 127
* 21414 472
+ 21415 5
= 21312 21416
spec 21282 21414 2660
s 712
* 21419 21278
+ 359 21420
* 1 21278
+ 21422 359
* 21423 670
+ 21424 17
= 21421 21425
s 20830
* 20265 750
+ 21428 5
* 21427 21429
+ 750 21430
* 1 21429
+ 21432 750
* 21433 20266
+ 21434 5
= 21431 21435
all 21436
s 20853
* 20296 17
+ 21439 5
* 21438 21440
+ 17 21441
* 1 21440
+ 21443 17
* 21444 20297
+ 21445 5
= 21442 21446
all 21447
all 21448
spec 697 471 2660
spec 21449 127 21450
spec 21437 5 21451
spec 21426 1 21452
mp 21417 21418 21453
intro 21454
mp 21284 21412 21455
intro 21456
mp 21287 2660 21457
= 20908 21292
imp 21459 89
all 21460
imp 21461 89
* 19481 1
= 21463 5
imp 21464 89
all 21465
imp 21466 89
+ 902 5
= 21468 19518
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
imp 19517 21473
imp 21474 89
imp 21467 21475
imp 19525 21476
+ 21428 112
* 21226 21478
= 169 19527
imp 21480 89
all 21481
imp 21482 89
+ 19532 17
= 935 21484
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
imp 21483 21489
imp 21490 89
* 19527 1
= 21492 5
imp 21493 89
all 21494
imp 21495 89
+ 935 5
= 21497 21484
imp 21498 89
all 21499
imp 21500 89
imp 21501 89
imp 21483 21502
imp 21503 89
imp 21496 21504
imp 21491 21505
all 21506
= 169 20039
imp 21508 89
all 21509
imp 21510 89
+ 20044 17
= 1416 21512
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
imp 21511 21517
imp 21518 89
* 20039 1
= 21520 5
imp 21521 89
all 21522
imp 21523 89
+ 1416 5
= 21525 21512
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
imp 21511 21530
imp 21531 89
imp 21524 21532
imp 21519 21533
all 21534
all 21535
= 1469 704
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
imp 702 21541
imp 21542 89
+ 1469 5
= 21544 704
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 702 21549
imp 21550 89
imp 716 21551
imp 21543 21552
all 21553
all 21554
all 21555
spec 730 750 2660
spec 21556 359 21557
spec 21536 5 21558
spec 21507 1 21559
spec 21477 21479 21560
mp 766 21561 2660
= 20908 21289
imp 21563 89
all 21564
imp 21565 89
* 1001 757
s 21567
* 21568 127
s 21569
= 21463 21570
imp 21571 89
all 21572
imp 21573 89
* 21570 5
= 21463 21575
imp 21576 89
all 21577
imp 21578 89
imp 21574 21579
= 21492 17
imp 21581 89
all 21582
imp 21583 89
= 21492 69
imp 21585 89
all 21586
imp 21587 89
imp 21584 21588
all 21589
spec 540 21223 2660
spec 21590 21226 21591
spec 21580 21478 21592
* 6 757
s 21594
* 21595 1
= 21596 21570
imp 21597 89
all 21598
imp 21599 89
imp 7497 21600
spec 21601 5 2660
mp 749 21602 2660
mp 21566 21593 21603
mp 21462 21562 21604
intro 21605
intro 21606
gen 21607
gen 21608
mp 21304 21458 21609
intro 21610
mp 21307 21313 21611
intro 21612
mp 21275 2660 21613
intro 21614
gen 21615
mp 21234 21257 21616
intro 21617
dne 21618
intro 21619
intro 21620
intro 21621
gen 21622
gen 21623
gen 21624
gen 21625
mp 790 21221 21626
intro 21627
mp 702 2660 2660
intro 21629
intro 21630
mp 710 2660 21631
intro 21632
dne 21633
mp 702 2660 21634
mp 708 2660 2660
intro 21636
intro 21637
mp 710 2660 21638
intro 21639
dne 21640
+ 750 17
= 21642 21258
imp 21643 89
all 21644
imp 21645 89
= 20830 17
imp 21647 89
all 21648
+ 757 112
+ 20302 127
= 21650 21651
imp 21652 89
all 21653
imp 21654 89
* 8 20266
+ 21656 112
= 21642 21657
spec 21653 8 2660
* 18 20297
+ 21660 127
= 10061 21661
* 5 20266
+ 21663 112
subst 2599 750 21664 2660 5597
* 17 20297
+ 21666 127
+ 21667 1
= 21668 21661
* 20297 5
= 1 21670
refl 20830
law 21672
subst 21671 20830 17 2660 21673
subst 311 17 20830 21674 17476
+ 21667 21670
= 21676 1
* 1 16350
* 5 16350
+ 486 112
+ 21679 21680
+ 5 21681
+ 10417 21682
+ 21678 21683
+ 1 21684
= 1 21661
= 21661 1
+ 21679 486
+ 5 21688
+ 10417 21689
+ 21678 21690
+ 1 21691
+ 21692 112
* 5 16357
* 17 16357
+ 21695 17467
+ 17 21696
+ 1088 21697
+ 21694 21698
+ 5 21699
+ 21700 127
= 21701 1
+ 21691 112
+ 1 21703
+ 21699 127
+ 5 21705
= 21706 8
= 21705 1
+ 21690 112
+ 21678 21709
+ 21698 127
+ 21694 21711
+ 21694 1
= 21712 21713
= 21711 1
+ 21689 112
+ 10417 21716
+ 21697 127
+ 1088 21718
= 21719 10400
= 21718 1
+ 21688 112
+ 5 21722
+ 21696 127
+ 17 21724
= 21725 25
+ 21696 1
+ 17467 1
+ 21695 21728
= 21727 21729
* 112 16481
+ 21731 5
+ 21732 1
+ 21731 8
= 21733 21734
all 21735
spec 23 21679 2660
spec 21736 486 21737
spec 21730 112 21738
refl 21723
law 21740
subst 21726 21722 21681 21739 21741
+ 21697 1
+ 17 21727
= 21743 21744
+ 112 8
= 159 21746
all 21747
spec 23 5 2660
spec 21748 21688 21749
spec 21745 112 21750
subst 21721 21723 21682 21742 21751
refl 21717
law 21753
subst 21720 21716 21682 21752 21754
+ 21698 1
+ 1088 21743
= 21756 21757
spec 16099 21689 16100
spec 21758 112 21759
subst 21715 21717 21683 21755 21760
refl 21710
law 21762
subst 21714 21709 21683 21761 21763
+ 21699 1
+ 21694 21756
= 21765 21766
* 17 16481
+ 21768 5
+ 21769 1
+ 21768 8
= 21770 21771
all 21772
spec 23 21678 2660
spec 21773 21690 21774
spec 21767 112 21775
subst 21708 21710 21684 21764 21776
refl 21704
law 21778
subst 21707 21703 21684 21777 21779
+ 21700 1
+ 5 21765
= 21781 21782
spec 23 1 2660
spec 22 21691 21784
spec 21783 112 21785
subst 21702 21704 21685 21780 21786
= 21661 6207
= 21660 1
+ 16350 359
+ 51 21790
* 13 21791
+ 5 17
+ 16357 750
+ 51 21794
* 21793 21795
= 21796 1
+ 21678 10417
+ 1 21798
+ 21799 21689
+ 21694 1088
+ 5 21801
+ 21802 21697
= 21803 1
+ 21798 21689
+ 1 21805
+ 21801 21697
+ 5 21807
= 21808 8
+ 21801 1
+ 21694 10400
= 21810 21811
spec 21773 10417 21774
spec 21812 21689 21813
refl 21806
law 21815
subst 21809 21805 21691 21814 21816
+ 21802 1
+ 5 21810
= 21818 21819
spec 22 21798 21784
spec 21820 21689 21821
subst 21804 21806 21692 21817 21822
* 1 21791
* 5 21791
+ 21824 21825
* 5 21795
* 17 21795
+ 21827 21828
= 21829 1
+ 21799 21825
+ 21802 21828
= 21832 21818
= 21828 1
* 5 51
* 5 21790
+ 21835 21836
* 17 21794
+ 8308 21838
= 21839 1
+ 5 21836
+ 17 21838
= 21842 25
+ 16357 1
* 17 21844
+ 21695 70
= 21845 21846
* 112 8
+ 148 313
= 21848 21849
all 21850
spec 74 5 2660
spec 21851 16350 21852
spec 21847 359 21853
refl 21841
law 21855
subst 21843 21836 21688 21854 21856
+ 1 21838
= 21839 21858
refl 21837
law 21860
subst 21859 21835 5 16743 21861
subst 21840 21841 21689 21857 21862
* 17 219
+ 8308 70
= 21864 21865
spec 21851 51 21852
spec 21866 21790 21867
subst 21834 21837 21689 21863 21868
refl 21831
law 21870
subst 21833 21825 21689 21869 21871
+ 1 21828
= 21829 21873
= 21827 1
* 1 21790
+ 52 21876
* 5 21794
+ 21835 21878
= 21879 1
+ 1 21876
+ 5 21878
= 21882 8
* 5 21844
+ 21694 59
= 21884 21885
spec 74 1 2660
spec 73 16350 21887
spec 21886 359 21888
refl 21881
law 21890
subst 21883 21876 21798 21889 21891
+ 1 21878
= 21879 21893
spec 53 1 2660
refl 21877
law 21896
subst 21894 52 1 21895 21897
subst 21880 21881 21799 21892 21898
* 5 219
+ 21835 59
= 21900 21901
spec 73 51 21887
spec 21902 21790 21903
subst 21875 21877 21799 21899 21904
refl 21826
law 21906
subst 21874 21824 21799 21905 21907
subst 21830 21831 21800 21872 21908
* 21793 1
+ 59 70
= 21910 21911
spec 80 1 2660
spec 79 5 21913
spec 21912 21791 21914
subst 21797 21826 21800 21909 21915
subst 21797 21800 21692 21823 21916
* 13 20266
* 21793 20297
= 21919 21910
= 20297 1
+ 21790 51
+ 21794 51
= 21923 1
+ 51 359
+ 16350 21925
+ 16357 219
+ 51 21844
= 21927 21928
+ 16481 8
+ 16481 1
+ 5 21931
= 21930 21932
all 21933
spec 34 16350 2660
spec 21934 51 21935
spec 21929 359 21936
+ 16350 17052
+ 750 51
+ 16357 21939
= 21940 21844
spec 16242 51 16243
refl 21938
law 21943
subst 21941 17052 21925 21942 21944
+ 21794 1
+ 16357 8861
= 21946 21947
+ 16481 5
+ 21949 1
= 21950 21930
all 21951
spec 23 16350 2660
spec 21952 359 21953
spec 21948 51 21954
subst 21924 21938 21926 21945 21955
subst 21924 21926 21791 21937 21956
s 21790
= 1 21923
+ 21790 0
s 21960
+ 21794 0
s 21962
= 21963 193
add0 21790
law 21965
refl 21961
law 21967
subst 21964 21960 21790 21966 21968
addS 21790 0
law 21970
subst 21924 21961 21958 21969 21971
refl 21922
law 21973
subst 21959 21922 21958 21972 21974
= 20297 193
= 20296 1
* 17039 359
* 21925 750
= 21979 1
+ 359 16350
spec 16242 16350 16243
+ 6181 16350
+ 6252 16357
+ 1 16357
= 21984 21985
refl 21983
law 21987
subst 21986 6181 359 7116 21988
* 21925 1
+ 55 10861
= 21990 21991
spec 8385 127 8386
spec 21992 359 21993
subst 21980 21983 21981 21989 21994
subst 21980 21981 21790 21982 21995
= 20296 16073
= 360 1
= 1 17052
= 17052 1
= 16668 193
refl 6217
law 22002
subst 22001 6216 127 7151 22003
addS 127 0
law 22005
subst 22000 6217 357 22004 22006
refl 6211
law 22008
subst 21999 6211 357 22007 22009
subst 21998 6211 17039 17055 22010
refl 20265
law 22012
subst 21997 357 17039 22011 22013
subst 21977 21978 21790 21996 22014
refl 20266
law 22016
subst 21976 20265 21790 22015 22017
subst 21921 21958 21922 21975 22018
subst 21921 21922 21791 21957 22019
refl 21918
law 22021
subst 21920 20266 21791 22020 22022
= 21660 20302
spec 10084 1 10085
refl 21656
law 22026
subst 22024 8 13 22025 22027
subst 21789 21918 21792 22023 22028
subst 21789 21792 21692 21917 22029
refl 21657
law 22031
subst 21788 21656 21692 22030 22032
subst 21687 21693 21685 21787 22033
subst 21686 21657 21685 22034 22032
+ 21682 21799
+ 17467 127
+ 21695 22037
+ 17 22038
+ 22039 21802
= 22040 1
+ 10417 21681
+ 21678 22042
+ 1 22043
+ 5 22044
+ 1088 22038
+ 21694 22046
+ 5 22047
+ 17 22048
= 22049 1
+ 5 22043
+ 1 22051
+ 17 22047
+ 5 22053
= 22054 8
= 22053 1
+ 5 22042
+ 21678 22057
+ 17 22046
+ 21694 22059
= 22060 21713
+ 17 10400
= 22062 16094
+ 5 113
= 21746 22064
all 22065
spec 34 5 2660
spec 22066 10417 22067
spec 22063 21681 22068
refl 22058
law 22070
subst 22061 22057 21683 22069 22071
+ 17 21713
+ 21694 25
= 22073 22074
spec 22066 21678 22067
spec 22075 22042 22076
subst 22056 22058 21684 22072 22077
refl 22052
law 22079
subst 22055 22051 21684 22078 22080
spec 22066 1 22067
spec 32 22043 22082
subst 22050 22052 21685 22081 22083
+ 21681 21799
+ 5 22085
+ 22038 21802
+ 17 22087
= 22088 25
= 22087 1
+ 10417 21680
+ 21678 22091
+ 1 22092
+ 21679 22093
+ 1088 22037
+ 21694 22095
+ 5 22096
+ 21695 22097
= 22098 1
+ 21679 22092
+ 1 22100
+ 21695 22096
+ 5 22102
= 22103 8
= 22102 1
+ 21679 22091
+ 21678 22106
+ 21695 22095
+ 21694 22108
= 22109 21713
+ 21695 10400
+ 21695 1
+ 1088 22112
= 22111 22113
+ 21731 1
+ 5 22115
= 21734 22116
all 22117
spec 34 21679 2660
spec 22118 10417 22119
spec 22114 21680 22120
refl 22107
law 22122
subst 22110 22106 22042 22121 22123
+ 21695 21713
+ 21694 22112
= 22125 22126
spec 22118 21678 22119
spec 22127 22091 22128
subst 22105 22107 22043 22124 22129
refl 22101
law 22131
subst 22104 22100 22043 22130 22132
+ 21695 8
+ 5 22112
= 22134 22135
spec 22118 1 22119
spec 22136 22092 22137
subst 22099 22101 22044 22133 22138
+ 21680 21799
+ 21679 22140
+ 22037 21802
+ 21695 22142
= 22143 22112
= 22142 1
+ 10417 112
+ 21678 22146
+ 1 22147
+ 486 22148
+ 1088 127
+ 21694 22150
+ 5 22151
+ 17467 22152
= 22153 1
+ 486 22147
+ 1 22155
+ 17467 22151
+ 5 22157
= 22158 8
= 22157 1
+ 486 22146
+ 21678 22161
+ 17467 22150
+ 21694 22163
= 22164 21713
+ 17467 10400
+ 1088 21728
= 22166 22167
+ 12084 8
+ 12084 1
+ 5 22170
= 22169 22171
all 22172
spec 34 486 2660
spec 22173 10417 22174
spec 22168 112 22175
refl 22162
law 22177
subst 22165 22161 22091 22176 22178
+ 17467 21713
+ 21694 21728
= 22180 22181
spec 22173 21678 22174
spec 22182 22146 22183
subst 22160 22162 22092 22179 22184
refl 22156
law 22186
subst 22159 22155 22092 22185 22187
+ 17467 8
+ 5 21728
= 22189 22190
spec 22173 1 22174
spec 22191 22147 22192
subst 22154 22156 22093 22188 22193
+ 112 21799
+ 486 22195
+ 127 21802
+ 17467 22197
= 22198 21728
= 22197 1
+ 112 21798
+ 1 22201
+ 127 21801
+ 5 22203
= 22204 8
= 22203 1
+ 112 10417
+ 21678 22207
+ 127 1088
+ 21694 22209
= 22210 21713
spec 6208 10417 6209
refl 22208
law 22213
subst 22211 22207 22146 22212 22214
+ 127 21713
+ 21694 128
= 22216 22217
+ 359 8
+ 5 2244
= 22219 22220
all 22221
spec 34 112 2660
spec 22222 21678 22223
spec 22218 10417 22224
subst 22206 22208 22147 22215 22225
refl 22202
law 22227
subst 22205 22201 22147 22226 22228
spec 22222 1 22223
spec 17046 21798 22230
subst 22200 22202 22148 22229 22231
refl 22196
law 22233
subst 22199 22195 22148 22232 22234
+ 22037 1
+ 17467 128
= 22236 22237
+ 12084 5
+ 22239 1
= 22240 22169
all 22241
spec 23 486 2660
spec 22242 112 22243
spec 22238 21799 22244
subst 22145 22196 22149 22235 22245
subst 22145 22149 22093 22194 22246
refl 22141
law 22248
subst 22144 22140 22093 22247 22249
+ 22038 1
+ 21695 22236
= 22251 22252
spec 21736 21680 21737
spec 22253 21799 22254
subst 22090 22141 22094 22250 22255
subst 22090 22094 22044 22139 22256
refl 22086
law 22258
subst 22089 22085 22044 22257 22259
+ 22039 1
+ 17 22251
= 22261 22262
spec 21748 21681 21749
spec 22263 21799 22264
subst 22041 22086 22045 22260 22265
subst 22041 22045 21685 22084 22266
+ 21682 20830
+ 22039 21670
= 22269 22261
= 21670 1
* 21791 1
* 21795 5
= 22273 1
* 21790 1
+ 55 22275
* 21794 5
+ 452 22277
= 22278 1
+ 1 22275
+ 5 22277
= 22281 8
= 22277 1
* 16350 1
+ 22284 10861
* 16357 5
+ 22286 15574
= 22287 1
+ 21678 10861
+ 21694 15574
= 22290 21713
refl 22289
law 22292
subst 22291 10861 10417 16076 22293
= 22287 16255
= 22286 1
* 127 10417
* 359 1088
= 22298 1
* 5798 359
* 486 1
* 5 10861
= 22301 22302
spec 85 127 16928
spec 22303 359 22304
* 7955 359
* 8741 750
= 22307 16073
spec 16462 1 16463
refl 22306
law 22310
subst 22308 7955 5798 22309 22311
= 1 22307
spec 16526 1 16527
spec 16941 359 22314
subst 22313 22306 22297 22315 22311
subst 22299 22306 22300 22312 22316
subst 22299 22300 21678 22305 22317
* 127 10861
* 359 15574
= 22320 10861
refl 22319
law 22322
subst 22321 10861 10417 16076 22323
spec 16541 1 16542
subst 22296 22319 22297 22324 22325
subst 22296 22297 21678 22318 22326
refl 22285
law 22328
subst 22295 22284 21678 22327 22329
subst 22288 22289 21798 22294 22330
* 21794 1
+ 16539 16072
= 22332 22333
* 21949 1
* 16481 1
+ 22336 59
= 22335 22337
all 22338
spec 80 16350 2660
spec 22339 359 22340
spec 22334 1 22341
subst 22283 22285 21798 22331 22342
refl 22280
law 22344
subst 22282 22275 21798 22343 22345
+ 1 22277
= 22278 22347
refl 22276
law 22349
subst 22348 55 1 12510 22350
subst 22279 22280 21799 22346 22351
* 21795 1
+ 55 22332
= 22353 22354
spec 8385 21790 8386
spec 22355 1 22356
subst 22274 22276 21799 22352 22357
= 21670 64
subst 22359 20266 21791 22020 21673
subst 22271 22272 21799 22358 22360
refl 22268
law 22362
subst 22270 20830 21799 22361 22363
+ 1 21670
= 21676 22365
= 21667 1
= 21667 6207
= 21666 1
= 21666 70
refl 21663
law 22371
subst 22370 20266 21791 22020 22372
subst 22369 21825 21689 21869 22373
refl 21664
law 22375
subst 22368 21663 21689 22374 22376
subst 22367 21716 21682 21752 22377
+ 21664 20830
refl 22379
law 22380
subst 22366 21664 21682 22378 22381
subst 21677 22268 22036 22364 22382
subst 21677 22036 21685 22267 22383
subst 21677 21685 21657 22035 22384
subst 21669 20830 17 21675 22385
subst 21662 21664 750 21665 22386
mp 21658 21659 22387
intro 22388
mp 21655 2660 22389
intro 22390
gen 22391
mp 21649 2660 22392
intro 22393
dne 22394
mp 21646 2660 22395
intro 22396
gen 22397
mp 707 21641 22398
intro 22399
dne 22400
mp 721 21635 22401
intro 22402
intro 22403
intro 22404
gen 22405
gen 22406
gen 22407
gen 22408
gen 22409
mp 731 21628 22410
intro 22411
* 878 386
+ 112 22413
= 22414 1
* 1 1921
* 1 9959
* 112 112
* 17 22418
* 1 22419
+ 17 9959
+ 5 22421
+ 22420 22422
+ 22417 22423
+ 22416 22424
+ 64 22425
* 5 386
+ 22427 112
* 22428 357
+ 22429 17
= 1 22430
= 22430 1
+ 22420 22421
+ 22417 22433
+ 22416 22434
+ 64 22435
+ 22436 5
* 5 16383
* 5 12733
* 127 127
* 112 22440
* 5 22441
+ 112 12733
+ 22442 22443
+ 22439 22444
+ 22438 22445
+ 2139 22446
+ 22447 17
= 22448 1
+ 22435 5
+ 64 22450
+ 22446 17
+ 2139 22452
= 22453 9958
= 22452 1
+ 22434 5
+ 22416 22456
+ 22445 17
+ 22438 22458
+ 22438 1
= 22459 22460
= 22458 1
+ 22433 5
+ 22417 22463
+ 22444 17
+ 22439 22465
+ 22439 1
= 22466 22467
= 22465 1
+ 22421 5
+ 22420 22470
+ 22443 17
+ 22442 22472
+ 22442 1
= 22473 22474
= 22472 1
+ 5 9959
+ 17 22477
+ 112 25
+ 17 113
= 22479 22480
spec 17047 5 17048
spec 22481 9959 22482
+ 9959 5
+ 17 22484
+ 12733 17
+ 112 22486
= 22487 113
+ 1 12733
= 15089 22489
spec 15 9959 2660
spec 22490 5 22491
refl 22485
law 22493
subst 22488 22484 22477 22492 22494
+ 22443 1
+ 112 15089
= 22496 22497
spec 17064 9959 17065
spec 22498 5 22499
subst 22476 22485 22478 22495 22500
subst 22476 22478 22422 22483 22501
refl 22471
law 22503
subst 22475 22470 22422 22502 22504
+ 22444 1
+ 22442 22496
= 22506 22507
* 359 359
* 127 22509
* 17 22510
+ 22511 5
+ 22512 1
+ 22511 8
= 22513 22514
all 22515
spec 23 22420 2660
spec 22516 22421 22517
spec 22508 5 22518
subst 22469 22471 22423 22505 22519
refl 22464
law 22521
subst 22468 22463 22423 22520 22522
+ 22445 1
+ 22439 22506
= 22524 22525
+ 16362 1
+ 16351 8
= 22527 22528
all 22529
spec 23 22417 2660
spec 22530 22433 22531
spec 22526 5 22532
subst 22462 22464 22424 22523 22533
refl 22457
law 22535
subst 22461 22456 22424 22534 22536
+ 22446 1
+ 22438 22524
= 22538 22539
* 17 1009
+ 22541 5
+ 22542 1
+ 22541 8
= 22543 22544
all 22545
spec 23 22416 2660
spec 22546 22434 22547
spec 22540 5 22548
subst 22455 22457 22425 22537 22549
refl 22451
law 22551
subst 22454 22450 22425 22550 22552
+ 22447 1
+ 2139 22538
= 22554 22555
+ 22484 1
+ 9959 8
= 22557 22558
all 22559
spec 23 64 2660
spec 22560 22435 22561
spec 22556 5 22562
subst 22449 22451 22426 22553 22563
= 22430 42
= 22429 1
+ 22417 17
+ 64 22567
* 22568 6203
+ 22439 112
+ 2139 22570
* 22571 17039
= 22572 1
+ 64 22416
+ 22574 22434
+ 2139 22438
+ 22576 1
+ 2139 22460
= 22577 22578
spec 22560 22416 22561
spec 22579 22434 22580
* 64 6203
* 22567 6203
+ 22582 22583
* 2139 17039
* 22570 17039
+ 22585 22586
= 22587 1
+ 22574 22583
+ 22576 22586
= 22590 22577
= 22586 1
+ 22417 22420
+ 22593 22421
+ 22439 22442
+ 22595 1
+ 22439 22474
= 22596 22597
spec 22530 22420 22531
spec 22598 22421 22599
* 22417 6203
* 17 6203
+ 22601 22602
* 22439 17039
* 112 17039
+ 22604 22605
= 22606 1
+ 22593 22602
+ 22595 22605
= 22609 22596
= 22605 1
+ 8308 9959
+ 8310 12733
= 22613 22489
refl 22612
law 22615
subst 22614 8308 17 8316 22616
spec 8328 112 8334
subst 22611 22612 22421 22617 22618
refl 22608
law 22620
subst 22610 22602 22421 22619 22621
+ 1 22605
= 22606 22623
= 22604 1
* 22417 51
* 22417 112
+ 22626 22627
* 22439 51
* 22439 127
+ 22629 22630
= 22631 1
+ 22417 22627
+ 22439 22630
= 22634 22467
= 22630 1
* 9959 112
* 1 22637
* 12733 127
* 5 22639
= 22640 59
* 12733 1
* 112 7955
= 22642 22643
spec 16412 112 16413
spec 22644 112 22645
refl 22638
law 22647
subst 22641 22637 22419 22646 22648
* 22439 1
* 5 22642
= 22650 22651
spec 85 9959 16928
spec 22652 112 22653
subst 22636 22638 22420 22649 22654
refl 22633
law 22656
subst 22635 22627 22420 22655 22657
+ 1 22630
= 22631 22659
spec 53 22417 2660
refl 22628
law 22662
subst 22660 22626 22417 22661 22663
subst 22632 22633 22593 22658 22664
* 22439 219
+ 22629 22650
= 22666 22667
* 16351 8
* 16351 5
* 16351 1
+ 22670 22671
= 22669 22672
all 22673
spec 74 22417 2660
spec 22674 51 22675
spec 22668 112 22676
subst 22625 22628 22593 22665 22677
refl 22603
law 22679
subst 22624 22601 22593 22678 22680
subst 22607 22608 22594 22622 22681
* 22570 1
+ 22650 313
= 22683 22684
* 16362 1
+ 22671 59
= 22686 22687
all 22688
spec 80 22417 2660
spec 22689 17 22690
spec 22685 6203 22691
subst 22592 22603 22594 22682 22692
subst 22592 22594 22434 22600 22693
refl 22589
law 22695
subst 22591 22583 22434 22694 22696
+ 1 22586
= 22587 22698
= 22585 1
* 64 51
* 64 112
+ 22701 22702
* 2139 51
* 2139 127
+ 22704 22705
= 22706 1
+ 64 22702
+ 2139 22705
= 22709 9958
* 2139 1
* 5 70
= 22711 22712
spec 85 5 16928
spec 22713 112 22714
refl 22708
law 22716
subst 22710 22702 22416 22715 22717
+ 1 22705
= 22706 22719
spec 53 64 2660
refl 22703
law 22722
subst 22720 22701 64 22721 22723
subst 22707 22708 22574 22718 22724
* 2139 219
+ 22704 22711
= 22726 22727
* 9959 8
* 9959 5
* 9959 1
+ 22730 22731
= 22729 22732
all 22733
spec 74 64 2660
spec 22734 51 22735
spec 22728 112 22736
subst 22700 22703 22574 22725 22737
refl 22584
law 22739
subst 22699 22582 22574 22738 22740
subst 22588 22589 22575 22697 22741
* 22571 1
+ 22711 22683
= 22743 22744
* 22484 1
+ 22731 59
= 22746 22747
all 22748
spec 80 64 2660
spec 22749 22567 22750
spec 22745 6203 22751
subst 22573 22584 22575 22742 22752
subst 22573 22575 22436 22581 22753
* 22568 231
* 22571 357
= 22756 22743
refl 22755
law 22758
subst 22757 231 6203 6238 22759
* 1 357
= 22429 22761
= 22428 1
+ 64 22417
+ 22764 17
+ 2139 22439
+ 22766 1
+ 2139 22467
= 22767 22768
spec 22560 22417 22561
spec 22769 17 22770
= 22428 10061
= 22427 1
* 1 22477
* 5 25
+ 2139 59
= 22775 22776
spec 73 5 21887
spec 22777 9959 22778
= 22427 59
= 386 1
= 386 42
spec 16932 17 16933
refl 687
law 22784
subst 22782 279 9959 22783 22785
subst 22781 22484 22477 22492 22786
refl 690
law 22788
subst 22780 687 22477 22787 22789
subst 22773 22774 22764 22779 22790
refl 691
law 22792
subst 22772 690 22764 22791 22793
subst 22763 22765 22568 22771 22794
refl 692
law 22796
subst 22762 691 22568 22795 22797
subst 22566 22755 22569 22760 22798
subst 22566 22569 22436 22754 22799
refl 693
law 22801
subst 22565 692 22436 22800 22802
subst 22432 22437 22426 22564 22803
subst 22431 693 22426 22804 22802
+ 22420 22477
+ 22417 22806
+ 22416 22807
+ 64 22808
+ 17 22809
+ 17 12733
+ 22442 22811
+ 22439 22812
+ 22438 22813
+ 2139 22814
+ 112 22815
= 22816 1
+ 17 22808
+ 64 22818
+ 112 22814
+ 2139 22820
= 22821 9958
= 22820 1
+ 17 22807
+ 22416 22824
+ 112 22813
+ 22438 22826
= 22827 22460
= 22826 1
+ 17 22806
+ 22417 22830
+ 112 22812
+ 22439 22832
= 22833 22467
= 22832 1
+ 22420 22478
+ 112 22811
+ 22442 22837
= 22838 22474
refl 22836
law 22840
subst 22839 22478 22422 22483 22841
+ 112 22474
+ 22442 113
= 22843 22844
spec 17047 22420 17048
spec 22845 22477 22846
subst 22835 22836 22423 22842 22847
refl 22831
law 22849
subst 22834 22830 22423 22848 22850
+ 112 22467
+ 22439 113
= 22852 22853
spec 17047 22417 17048
spec 22854 22806 22855
subst 22829 22831 22424 22851 22856
refl 22825
law 22858
subst 22828 22824 22424 22857 22859
+ 112 22460
+ 22438 113
= 22861 22862
spec 17047 22416 17048
spec 22863 22807 22864
subst 22823 22825 22425 22860 22865
refl 22819
law 22867
subst 22822 22818 22425 22866 22868
+ 112 9958
+ 2139 113
= 22870 22871
spec 17047 64 17048
spec 22872 22808 22873
subst 22817 22819 22426 22869 22874
= 22414 113
= 22413 1
+ 1 1209
+ 51 22878
* 22879 22477
+ 5 1969
+ 51 22881
* 22882 22811
= 22883 1
+ 22416 22593
+ 64 22885
+ 22477 22886
+ 22438 22595
+ 2139 22888
+ 22811 22889
= 22890 1
+ 22420 9959
+ 22417 22892
+ 22416 22893
+ 64 22894
+ 5 22895
+ 22442 12733
+ 22439 22897
+ 22438 22898
+ 2139 22899
+ 17 22900
= 22901 1
+ 5 22894
+ 64 22903
+ 17 22899
+ 2139 22905
= 22906 9958
= 22905 1
+ 5 22893
+ 22416 22909
+ 17 22898
+ 22438 22911
= 22912 22460
= 22911 1
+ 5 22892
+ 22417 22915
+ 17 22897
+ 22439 22917
= 22918 22467
+ 17 22474
+ 22442 25
= 22920 22921
spec 22066 22420 22067
spec 22922 9959 22923
refl 22916
law 22925
subst 22919 22915 22806 22924 22926
+ 17 22467
+ 22439 25
= 22928 22929
spec 22066 22417 22067
spec 22930 22892 22931
subst 22914 22916 22807 22927 22932
refl 22910
law 22934
subst 22913 22909 22807 22933 22935
+ 17 22460
+ 22438 25
= 22937 22938
spec 22066 22416 22067
spec 22939 22893 22940
subst 22908 22910 22808 22936 22941
refl 22904
law 22943
subst 22907 22903 22808 22942 22944
+ 17 9958
+ 2139 25
= 22946 22947
spec 22066 64 22067
spec 22948 22894 22949
subst 22902 22904 22809 22945 22950
+ 9959 22886
+ 5 22952
+ 12733 22889
+ 17 22954
= 22955 25
= 22954 1
+ 9959 22885
+ 64 22958
+ 12733 22888
+ 2139 22960
= 22961 9958
= 22960 1
+ 9959 22593
+ 22416 22964
+ 12733 22595
+ 22438 22966
= 22967 22460
= 22966 1
+ 9959 22420
+ 22417 22970
+ 12733 22442
+ 22439 22972
= 22973 22467
spec 22490 22420 22491
refl 22971
law 22976
subst 22974 22970 22892 22975 22977
+ 12733 22467
+ 22439 15089
= 22979 22980
+ 16350 8
+ 16350 1
+ 5 22983
= 22982 22984
all 22985
spec 34 9959 2660
spec 22986 22417 22987
spec 22981 22420 22988
subst 22969 22971 22893 22978 22989
refl 22965
law 22991
subst 22968 22964 22893 22990 22992
+ 12733 22460
+ 22438 15089
= 22994 22995
spec 22986 22416 22987
spec 22996 22593 22997
subst 22963 22965 22894 22993 22998
refl 22959
law 23000
subst 22962 22958 22894 22999 23001
+ 12733 9958
+ 2139 15089
= 23003 23004
spec 22986 64 22987
spec 23005 22885 23006
subst 22957 22959 22895 23002 23007
refl 22953
law 23009
subst 22956 22952 22895 23008 23010
+ 22811 1
+ 17 15089
= 23012 23013
spec 21748 9959 21749
spec 23014 22886 23015
subst 22891 22953 22896 23011 23016
subst 22891 22896 22809 22951 23017
* 51 22477
* 22878 22477
+ 23019 23020
* 51 22811
* 22881 22811
+ 23022 23023
= 23024 1
+ 22477 23020
+ 22811 23023
= 23027 23012
= 23023 1
+ 22416 22420
+ 22764 23030
+ 22438 22442
+ 22766 23032
= 23033 1
+ 22417 23030
+ 64 23035
+ 22439 23032
+ 2139 23037
= 23038 9958
+ 22439 22460
+ 22438 22467
= 23040 23041
+ 16351 1
+ 5 23043
= 22528 23044
all 23045
spec 34 22417 2660
spec 23046 22416 23047
spec 23042 22420 23048
refl 23036
law 23050
subst 23039 23035 22885 23049 23051
spec 22769 23030 22770
subst 23034 23036 22886 23052 23053
* 1209 22477
+ 22774 23055
* 5 22811
* 1969 22811
+ 23057 23058
= 23059 1
+ 22764 23055
+ 22766 23058
= 23062 22767
= 23058 1
* 1209 5
* 1209 9959
+ 23065 23066
* 1969 17
* 1969 12733
+ 23068 23069
= 23070 1
+ 22416 23066
+ 22438 23069
= 23073 22460
= 23069 1
* 112 9959
* 1 23076
* 127 12733
* 5 23078
= 23079 59
= 23078 1
* 279 112
* 385 127
= 23083 5798
refl 23082
law 23085
subst 23084 279 9959 22783 23086
= 1 23083
* 385 1
* 127 313
= 23089 23090
spec 16942 17 16943
spec 23091 112 23092
subst 23088 23082 23076 23093 23086
subst 23081 23082 22637 23087 23094
subst 23081 22637 22419 22646 23095
refl 23077
law 23097
subst 23080 23076 22419 23096 23098
spec 16927 9959 16929
subst 23075 23077 22420 23099 23100
refl 23072
law 23102
subst 23074 23066 22420 23101 23103
+ 1 23069
= 23070 23105
= 23068 1
* 1 148
* 5 146
= 23109 59
spec 16932 5 16933
refl 23108
law 23112
subst 23110 148 1921 23111 23113
spec 16927 5 16929
subst 23107 23108 22416 23114 23115
refl 23067
law 23117
subst 23106 23065 22416 23116 23118
subst 23071 23072 23030 23104 23119
* 1969 25
+ 23068 16925
= 23121 23122
* 11983 8
* 11983 5
* 11983 1
+ 23125 23126
= 23124 23127
all 23128
spec 74 1209 2660
spec 23129 5 23130
spec 23123 9959 23131
subst 23064 23067 23030 23120 23132
refl 23061
law 23134
subst 23063 23055 23030 23133 23135
+ 1 23058
= 23059 23137
refl 23056
law 23139
subst 23138 22774 22764 22779 23140
subst 23060 23061 23031 23136 23141
* 22881 1
+ 59 16925
= 23143 23144
spec 79 1209 21913
spec 23145 22477 23146
subst 23029 23056 23031 23142 23147
subst 23029 23031 22886 23054 23148
refl 23026
law 23150
subst 23028 23020 22886 23149 23151
+ 1 23023
= 23024 23153
= 23022 1
* 51 9959
+ 452 23156
* 51 12733
+ 6280 23158
= 23159 1
+ 5 23156
+ 17 23158
= 23162 25
spec 56 9959 2660
refl 23161
law 23165
subst 23163 23156 9959 23164 23166
+ 1 23158
= 23159 23168
refl 23157
law 23170
subst 23169 452 5 12697 23171
subst 23160 23161 22477 23167 23172
* 51 25
+ 6280 55
= 23174 23175
* 51 8
+ 452 55
= 23177 23178
all 23179
spec 74 51 2660
spec 23180 5 23181
spec 23176 9959 23182
subst 23155 23157 22477 23173 23183
refl 23021
law 23185
subst 23154 23019 22477 23184 23186
subst 23025 23026 22887 23152 23187
* 22882 1
+ 55 23143
= 23189 23190
spec 8385 22878 8386
spec 23191 22477 23192
subst 22884 23021 22887 23188 23193
subst 22884 22887 22809 23018 23194
* 22879 687
* 22882 386
= 23197 23189
refl 23196
law 23199
subst 23198 687 22477 22787 23200
* 1 386
= 22413 23202
= 878 1
+ 22878 51
+ 22881 51
= 23206 1
+ 51 1209
+ 1 23208
+ 5 219
+ 51 8
= 23210 23211
spec 34 1 2660
spec 33 51 23213
spec 23212 1209 23214
+ 1209 51
+ 1 23216
+ 1969 51
+ 5 23218
= 23219 8
+ 1 1969
= 11978 23221
spec 15 1209 2660
spec 23222 51 23223
refl 23217
law 23225
subst 23220 23216 23208 23224 23226
+ 22881 1
+ 5 11978
= 23228 23229
spec 22 1209 21784
spec 23230 51 23231
subst 23207 23217 23209 23227 23232
subst 23207 23209 22879 23215 23233
s 22878
= 1 23206
+ 22878 0
s 23237
+ 22881 0
s 23239
= 23240 193
add0 22878
law 23242
refl 23238
law 23244
subst 23241 23237 22878 23243 23245
addS 22878 0
law 23247
subst 23207 23238 23235 23246 23248
refl 23205
law 23250
subst 23236 23205 23235 23249 23251
= 878 193
= 365 1
* 6203 1
* 17039 5
= 23256 1
+ 55 313
+ 452 395
= 23259 1
+ 1 313
+ 5 395
= 23262 8
refl 23261
law 23264
subst 23263 313 1209 16934 23265
+ 1 395
= 23259 23267
refl 23258
law 23269
subst 23268 55 1 12510 23270
subst 23260 23261 22878 23266 23271
* 17039 1
+ 55 7955
= 23273 23274
spec 8385 112 8386
spec 23275 1 23276
subst 23257 23258 22878 23272 23277
= 365 64
refl 236
law 23280
subst 23279 231 6203 6238 23281
subst 23254 23255 22878 23278 23282
refl 686
law 23284
subst 23253 236 22878 23283 23285
subst 23204 23235 23205 23252 23286
subst 23204 23205 22879 23234 23287
refl 688
law 23289
subst 23203 686 22879 23288 23290
subst 22877 23196 22880 23201 23291
subst 22877 22880 22809 23195 23292
refl 689
law 23294
subst 22876 688 22809 23293 23295
subst 22415 22810 22426 22875 23296
subst 22415 22426 693 22805 23297
gen 23298
gen 23299
gen 23300
gen 23301
mp 698 22412 23302
intro 23303
imp 253 21230
all 23305
imp 23306 89
all 23307
imp 23308 89
imp 204 23309
all 23310
spec 23310 1 2660
mp 92 23312 12460
intro 23313
imp 235 21230
all 23315
imp 23316 89
all 23317
imp 23318 89
imp 336 23319
imp 23310 23320
all 23321
imp 5892 676
all 23323
imp 23324 89
all 23325
imp 23326 89
imp 97 23327
ind 23310
* 6 112
s 23330
* 23331 1
* 472 0
s 23333
= 23332 23334
imp 23335 89
all 23336
imp 23337 89
imp 5892 23338
all 23339
spec 23325 0 2660
mp 23340 23341 5916
intro 23342
intro 23343
mp 23328 23329 23344
spec 20789 5 20790
mp 102 23346 20792
mp 336 23347 2660
mp 204 2660 23348
= 7 357
imp 23350 89
all 23351
imp 23352 89
* 20297 17
s 23354
= 21240 23355
imp 23356 89
all 23357
imp 23358 89
imp 23353 23359
all 23360
imp 23361 89
all 23362
imp 23363 89
* 630 5
= 23365 21427
imp 23366 89
all 23367
imp 23368 89
imp 23369 89
all 23370
* 752 5
= 23372 21438
imp 23373 89
all 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 278 23379
imp 6272 23380
imp 20295 23381
imp 2230 23382
imp 8128 20341
imp 223 23384
all 23385
* 897 5
s 21463
= 23387 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
imp 336 23395
imp 9101 23396
imp 23386 23397
imp 1451 23398
all 23399
= 59 902
imp 23401 89
all 23402
imp 23403 89
imp 614 23404
imp 223 23405
all 23406
* 930 5
* 19601 1
s 23409
= 23408 23410
imp 23411 89
all 23412
imp 23413 89
imp 23414 89
all 23415
imp 23416 89
imp 336 23417
imp 625 23418
imp 23407 23419
imp 2668 23420
all 23421
all 23422
spec 646 112 2660
spec 23423 17 23424
spec 23400 17 23425
spec 23383 5 23426
mp 610 23427 2660
mp 621 23428 2660
mp 9753 23429 9781
mp 952 23430 2660
= 7 360
imp 23432 89
all 23433
imp 23434 89
* 21568 17
s 23436
= 21596 23437
imp 23438 89
all 23439
imp 23440 89
imp 23435 23441
all 23442
imp 23443 89
all 23444
imp 23445 89
= 7 1001
imp 23447 89
all 23448
imp 23449 89
* 20540 1
* 20571 17
s 23452
= 23451 23453
imp 23454 89
all 23455
imp 23456 89
imp 23450 23457
all 23458
imp 23459 89
all 23460
imp 23461 89
* 127 23437
+ 23463 17
* 21568 23464
s 23465
= 21596 23466
imp 23467 89
all 23468
imp 23469 89
imp 23435 23470
all 23471
* 17 21427
+ 23473 1
spec 23460 23474 2660
* 930 1
= 23476 5
imp 23477 89
all 23478
imp 23479 89
s 21670
* 21289 23481
* 112 23481
+ 23483 5
* 20297 23484
s 23485
= 1 23466
* 21568 1
s 23488
* 127 23489
+ 23490 1
* 21568 23491
s 23492
* 21570 23489
= 23493 23494
* 20571 1
s 23496
* 5 23497
+ 23498 1
* 20571 23499
s 23500
* 20571 5
s 23502
* 23503 23497
= 23501 23504
all 23505
spec 657 20297 2660
spec 23506 112 23507
spec 23495 5 23508
refl 23486
law 23510
subst 23487 23486 23482 23509 23511
imp 5950 89
* 21570 23437
= 21596 23514
imp 23515 89
all 23516
imp 23517 89
* 20571 359
s 23519
= 23476 23520
imp 23521 89
all 23522
imp 23523 89
* 23520 5
= 23476 23525
imp 23526 89
all 23527
imp 23528 89
imp 23524 23529
= 21520 17
imp 23531 89
all 23532
imp 23533 89
= 21520 69
imp 23535 89
all 23536
imp 23537 89
imp 23534 23538
all 23539
* 193 750
s 23541
spec 540 23542 2660
spec 23540 21289 23543
spec 23530 23481 23544
= 23451 23520
imp 23546 89
all 23547
imp 23548 89
imp 7497 23549
spec 23550 1 2660
spec 210 1 2660
spec 209 127 23552
spec 216 127 3588
mp 23435 23554 2660
mp 2296 23553 23555
mp 23513 23556 2660
mp 394 23551 23557
mp 21600 23545 23558
mp 23518 2660 23559
intro 23560
* 20571 112
s 23562
* 23520 23563
= 23451 23564
imp 23565 89
all 23566
imp 23567 89
subst 1748 1 127 2660 5594
* 1001 902
s 23570
* 23571 1
= 23572 5
imp 23573 89
all 23574
imp 23575 89
* 23481 21289
= 1 23514
* 21570 1
* 1 21570
= 23579 23580
spec 66 21289 2660
spec 23581 23481 23582
refl 23482
law 23584
subst 23578 23482 23577 23583 23585
* 19571 1
= 23587 23437
imp 23588 89
all 23589
imp 23590 89
= 23572 23563
imp 23592 89
all 23593
imp 23594 89
* 23563 5
= 23572 23596
imp 23597 89
all 23598
imp 23599 89
imp 23595 23600
* 7293 935
s 23602
* 23603 1
= 23604 17
imp 23605 89
all 23606
imp 23607 89
= 23604 69
imp 23609 89
all 23610
imp 23611 89
imp 23608 23612
all 23613
spec 540 19542 2660
spec 23614 23481 23615
spec 23601 21289 23616
* 19542 17
= 23618 23481
spec 23589 17 2660
mp 23619 23620 2660
intro 23621
mp 23591 23617 23622
subst 23576 23577 23482 23586 23623
subst 23568 127 1 23569 23624
mp 23518 2660 23625
intro 23626
mp 23513 23561 23627
intro 23628
dne 23629
subst 23480 23482 23486 23512 23630
intro 23631
gen 23632
mp 23472 23475 23633
intro 23634
mp 23462 2660 23635
intro 23636
gen 23637
mp 23368 2660 23638
intro 23639
dne 23640
mp 23446 2660 23641
intro 23642
gen 23643
mp 23371 23431 23644
intro 23645
dne 23646
mp 23364 2660 23647
intro 23648
gen 23649
mp 23308 23349 23650
intro 23651
dne 23652
intro 23653
intro 23654
gen 23655
mp 23322 23345 23656
mp 23311 23314 23657
intro 23658
intro 23659
gen 23660
gen 23661
mp 685 23304 23662
intro 23663
s 148
* 17 23665
+ 23666 5
* 112 23667
s 23668
= 23669 1
* 17 17
* 5 23671
* 1 23672
+ 12481 2139
+ 23673 23674
+ 51 23675
s 279
* 23677 23665
= 1 23678
= 23678 1
+ 51 2139
+ 51 12481
* 23681 23682
+ 51 9959
+ 51 1921
* 23684 23685
= 23686 1
+ 23673 2139
+ 23682 23688
* 5 22419
+ 23690 9959
+ 23685 23691
= 23692 1
+ 12481 23688
+ 51 23694
+ 1921 23691
+ 51 23696
= 23697 219
+ 23690 1
+ 1921 23699
+ 1921 1
+ 23690 23701
= 23700 23702
+ 16383 8
+ 5 16455
= 23704 23705
all 23706
spec 34 12481 2660
spec 23707 23673 23708
spec 23703 2139 23709
refl 23695
law 23711
subst 23698 23694 23675 23710 23712
+ 23685 1
+ 51 23701
= 23714 23715
+ 8381 1
= 23717 23211
all 23718
spec 23 51 2660
spec 23719 12481 23720
spec 23716 23688 23721
subst 23693 23695 23676 23713 23722
* 51 23682
* 2139 23682
+ 23724 23725
* 51 23685
* 9959 23685
+ 23727 23728
= 23729 1
+ 23682 23725
+ 23685 23728
= 23732 23714
= 23728 1
+ 2139 23673
spec 9962 23673 9963
* 2139 12481
+ 22704 23737
* 9959 51
* 9959 1921
+ 23739 23740
= 23741 1
+ 2139 23737
+ 9959 23740
= 23744 9960
= 23740 1
* 1 23671
* 5 23747
* 5 22418
* 17 23749
= 23750 1
* 64 23671
spec 22713 23671 22714
* 59 23671
* 69 22418
* 1 22418
= 23755 23756
spec 66 5 2660
spec 12572 1 23758
refl 23754
law 23760
subst 23757 59 64 23759 23761
= 1 23755
* 148 1
* 112 59
= 23764 23765
all 23766
spec 86 5 2660
spec 23767 1 23768
spec 84 23671 23769
subst 23763 23754 23748 23770 23761
subst 23751 23754 23752 23762 23771
subst 23751 23752 23673 23753 23772
* 17 12481
* 5 23774
* 112 1921
* 17 23776
= 23777 70
= 23776 1
* 12481 17
* 1921 1
* 5 313
= 23781 23782
spec 85 17 16928
spec 23783 17 23784
* 70 17
* 148 112
= 23787 1209
refl 23786
law 23789
subst 23788 70 12481 12574 23790
= 1 23787
spec 16412 1 16413
spec 23766 17 23793
subst 23792 23786 23774 23794 23790
subst 23779 23786 23780 23791 23795
subst 23779 23780 23747 23785 23796
refl 23775
law 23798
subst 23778 23774 23747 23797 23799
* 17 313
= 22731 23801
spec 23767 17 23768
spec 23802 12481 23803
subst 23746 23775 23748 23800 23804
subst 23746 23748 23673 23773 23805
refl 23743
law 23807
subst 23745 23737 23673 23806 23808
+ 1 23740
= 23741 23810
spec 53 2139 2660
refl 23738
law 23813
subst 23811 22704 2139 23812 23814
subst 23742 23743 23735 23809 23815
* 9959 219
+ 23739 22731
= 23817 23818
* 12733 8
* 12733 5
+ 23821 22642
= 23820 23822
all 23823
spec 74 2139 2660
spec 23824 51 23825
spec 23819 12481 23826
subst 23734 23738 23735 23816 23827
subst 23734 23735 23688 23736 23828
refl 23731
law 23830
subst 23733 23725 23688 23829 23831
+ 1 23728
= 23729 23833
= 23727 1
* 51 51
* 51 12481
+ 23836 23837
* 51 1921
+ 23836 23839
= 23840 1
+ 51 23837
+ 51 23839
= 23843 219
spec 56 12481 2660
refl 23842
law 23846
subst 23844 23837 12481 23845 23847
+ 1 23839
= 23840 23849
spec 56 51 2660
refl 23838
law 23852
subst 23850 23836 51 23851 23853
subst 23841 23842 23682 23848 23854
* 51 219
+ 23836 55
= 23856 23857
spec 23180 51 23181
spec 23858 12481 23859
subst 23835 23838 23682 23855 23860
refl 23726
law 23862
subst 23834 23724 23682 23861 23863
subst 23730 23731 23689 23832 23864
* 23684 1
+ 55 22731
= 23866 23867
spec 8385 2139 8386
spec 23868 23682 23869
subst 23687 23726 23689 23865 23870
subst 23687 23689 23676 23723 23871
* 23681 648
* 23684 23665
= 23874 23866
= 23665 1
+ 12481 51
+ 1 1921
= 23701 23878
spec 15 12481 2660
spec 23879 51 23880
s 12481
+ 1921 51
= 1 23883
= 23883 1
+ 12481 0
s 23886
+ 1921 0
s 23888
= 23889 193
add0 12481
law 23891
refl 23887
law 23893
subst 23890 23886 12481 23892 23894
addS 12481 0
law 23896
subst 23885 23887 23882 23895 23897
refl 23877
law 23899
subst 23884 23877 23882 23898 23900
= 23665 193
refl 648
law 23903
subst 23902 70 12481 12574 23904
subst 23876 23882 23877 23901 23905
subst 23876 23877 23682 23881 23906
refl 23873
law 23908
subst 23875 648 23682 23907 23909
* 1 23665
= 23678 23911
= 23677 1
+ 2139 51
spec 9962 51 9963
s 2139
+ 9959 51
= 1 23917
= 23917 1
+ 2139 0
s 23920
+ 9959 0
s 23922
= 23923 193
add0 2139
law 23925
refl 23921
law 23927
subst 23924 23920 2139 23926 23928
addS 2139 0
law 23930
subst 23919 23921 23916 23929 23931
refl 23914
law 23933
subst 23918 23914 23916 23932 23934
= 23677 193
refl 653
law 23937
subst 23936 69 2139 9953 23938
subst 23913 23916 23914 23935 23939
subst 23913 23914 23681 23915 23940
refl 654
law 23942
subst 23912 653 23681 23941 23943
subst 23680 23873 23683 23910 23944
subst 23680 23683 23676 23872 23945
subst 23679 654 23676 23946 23943
+ 23675 51
+ 1921 9959
+ 23690 23949
+ 23950 51
= 23951 1
+ 51 23674
+ 23673 23953
+ 23690 219
+ 51 23699
= 23955 23956
* 17 22441
+ 23958 8
+ 23958 1
+ 5 23960
= 23959 23961
all 23962
spec 34 23673 2660
spec 23963 51 23964
spec 23957 23674 23965
+ 23674 51
+ 23673 23967
+ 23949 51
+ 23690 23969
= 23970 23699
= 23969 1
+ 12481 23681
+ 1921 219
= 23974 23715
spec 23707 51 23708
spec 23975 2139 23976
+ 12481 23914
+ 1921 23917
= 23979 23701
refl 23978
law 23981
subst 23980 23914 23681 23915 23982
+ 23949 1
+ 1921 9960
= 23984 23985
+ 16383 5
+ 23987 1
= 23988 23704
all 23989
spec 23 12481 2660
spec 23990 2139 23991
spec 23986 51 23992
subst 23972 23978 23973 23983 23993
subst 23972 23973 23953 23977 23994
refl 23968
law 23996
subst 23971 23967 23953 23995 23997
+ 23950 1
+ 23690 23984
= 23999 24000
+ 23958 5
+ 24002 1
= 24003 23959
all 24004
spec 23 23673 2660
spec 24005 23674 24006
spec 24001 51 24007
subst 23952 23968 23954 23998 24008
subst 23952 23954 23676 23966 24009
s 23675
= 1 23951
+ 23675 0
s 24013
+ 23950 0
s 24015
= 24016 193
add0 23675
law 24018
refl 24014
law 24020
subst 24017 24013 23675 24019 24021
addS 23675 0
law 24023
subst 23952 24014 24011 24022 24024
refl 23948
law 24026
subst 24012 23948 24011 24025 24027
= 23669 193
= 23668 1
* 1 2139
+ 24031 5
+ 1 24032
* 17 24033
* 5 9959
+ 24035 17
+ 5 24036
* 112 24037
= 24038 1
* 17 24032
+ 70 24040
* 112 24036
+ 148 24042
= 24043 1
+ 12481 24040
+ 1921 24042
= 24046 23701
= 24042 1
* 17 24031
+ 24049 69
* 112 24035
+ 24051 279
= 24052 1
+ 23673 69
+ 23690 279
= 24055 23699
refl 24054
law 24057
subst 24056 69 2139 9953 24058
= 24052 10072
= 24051 1
* 17 2139
* 1 24062
* 5 23076
= 24064 59
= 23076 1
* 2139 17
spec 23802 17 23803
* 69 17
= 23082 1209
refl 24069
law 24071
subst 24070 69 2139 9953 24072
= 1 23082
* 279 1
* 112 70
= 24075 24076
spec 16412 5 16413
spec 24077 17 24078
subst 24074 24069 24062 24079 24072
subst 24066 24069 24067 24073 24080
subst 24066 24067 23672 24068 24081
refl 24063
law 24083
subst 24065 24062 23672 24082 24084
* 12481 2139
spec 23783 2139 23784
* 70 2139
* 148 9959
= 24089 22417
refl 24088
law 24091
subst 24090 70 12481 12574 24092
= 1 24089
spec 23766 2139 23793
subst 24094 24088 24049 24095 24092
subst 24061 24088 24086 24093 24096
subst 24061 24086 24063 24087 24097
subst 24061 24063 23673 24085 24098
refl 24050
law 24100
subst 24060 24049 23673 24099 24101
subst 24053 24054 23688 24059 24102
+ 24035 1
* 112 24104
+ 24051 313
= 24105 24106
spec 8332 24031 8333
spec 24107 5 24108
subst 24048 24050 23688 24103 24109
refl 24045
law 24111
subst 24047 24040 23688 24110 24112
+ 1 24042
= 24043 24114
refl 24041
law 24116
subst 24115 70 12481 12574 24117
subst 24044 24045 23694 24113 24118
spec 8332 1 8333
spec 21850 24032 24120
subst 24039 24041 23694 24119 24121
subst 24039 23694 23675 23710 24122
= 23668 313
= 23667 1
+ 24032 1
+ 24036 5
= 24127 1
+ 24031 13
+ 24035 8
+ 5 24104
= 24130 24131
* 17 12733
+ 24133 8
+ 24133 1
+ 5 24135
= 24134 24136
all 24137
spec 34 24031 2660
spec 24138 1 24139
spec 24132 5 24140
+ 24031 8
+ 24035 18
= 24143 24104
refl 24142
law 24145
subst 24144 8 13 22025 24146
+ 24036 1
+ 24035 25
= 24148 24149
+ 24133 5
+ 24151 1
= 24152 24134
all 24153
spec 23 24031 2660
spec 24154 5 24155
spec 24150 1 24156
subst 24128 24142 24129 24147 24157
subst 24128 24129 24033 24141 24158
= 23667 13
= 23666 1
* 5 23682
* 17 23685
= 24163 1
+ 5 24031
spec 10084 24031 10085
* 5 12481
+ 21835 24167
* 17 1921
+ 8308 24169
= 24170 1
+ 5 24167
+ 17 24169
= 24173 25
= 24169 1
* 64 17
spec 22713 17 22714
* 59 17
* 69 112
= 24179 1209
refl 24178
law 24181
subst 24180 59 64 23759 24182
= 1 24179
spec 84 17 23769
subst 24184 24178 24167 24185 24182
subst 24175 24178 24176 24183 24186
subst 24175 24176 24031 24177 24187
refl 24172
law 24189
subst 24174 24167 24031 24188 24190
+ 1 24169
= 24170 24192
refl 24168
law 24194
subst 24193 21835 5 16743 24195
subst 24171 24172 24165 24191 24196
spec 21866 12481 21867
subst 24164 24168 24165 24197 24198
subst 24164 24165 24032 24166 24199
= 23666 70
refl 649
law 24202
subst 24201 648 23682 23907 24203
subst 24161 24162 24032 24200 24204
refl 650
law 24206
subst 24160 649 24032 24205 24207
subst 24125 24126 24033 24159 24208
refl 651
law 24210
subst 24124 650 24033 24209 24211
subst 24030 24034 23675 24123 24212
refl 652
law 24214
subst 24029 651 23675 24213 24215
subst 23670 24011 23948 24028 24216
subst 23670 23948 23676 24010 24217
subst 23670 23676 654 23947 24218
gen 24219
gen 24220
gen 24221
mp 658 23664 24222
intro 24223
* 18930 5
* 19542 1
s 24226
= 24225 24227
imp 24228 89
all 24229
imp 24230 89
imp 24231 89
all 24232
imp 24233 89
= 58 359
imp 24235 89
all 24236
spec 20294 193 2660
spec 229 1 2660
mp 229 24238 24239
imp 848 186
imp 7954 24241
spec 5905 17 5906
spec 24242 112 24243
+ 193 5
= 24245 17
spec 251 5 2660
+ 6 17
= 24248 1
+ 51 13
+ 168 5
= 1 24251
= 24251 1
+ 10057 5
= 24254 1
+ 51 18
= 24256 219
refl 23211
law 24258
subst 24257 8 13 22025 24259
+ 10057 1
+ 51 25
= 24261 24262
spec 23719 5 23720
spec 24263 1 24264
subst 24255 23211 24250 24260 24265
= 24251 13
refl 7
law 24268
subst 24267 6 8381 10106 24269
subst 24253 23717 24250 24266 24270
subst 24252 7 24250 24271 24269
+ 219 5
spec 23719 1 23720
spec 23718 5 24274
= 24248 42
refl 24245
law 24277
subst 24276 193 219 12517 24278
subst 24249 24273 24250 24275 24279
subst 24249 24250 7 24272 24280
subst 24249 7 17 2660 24281
mp 24246 24247 24282
intro 24283
mp 253 24244 24284
mp 9017 24285 2660
mp 278 24240 24286
* 20431 5
s 23587
= 24288 24289
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
* 18930 1
* 18929 18929
* 18929 24298
s 24299
= 24297 24300
imp 24301 89
all 24302
= 219 18929
imp 24304 89
all 24305
imp 24306 89
spec 598 626 2660
= 219 365
imp 24309 89
all 24310
imp 24311 89
imp 223 24312
imp 21376 24313
spec 528 168 2660
spec 24314 359 24315
mp 11801 24316 21406
mp 1451 24317 2660
mp 24307 24308 24318
* 360 902
s 24320
* 24321 5
s 23572
= 24322 24323
imp 24324 89
all 24325
imp 24326 89
imp 24327 89
all 24328
imp 24329 89
* 357 17
* 357 20430
* 24331 24332
+ 24333 5
* 20431 24334
= 24335 24289
imp 24336 89
all 24337
imp 24338 89
* 231 18929
* 9339 24340
+ 24341 1
spec 24328 24342 2660
* 18930 24342
* 19542 24341
s 24345
= 24344 24346
spec 24337 24341 2660
= 24335 1
* 18930 24341
+ 24350 24297
* 20431 24333
+ 24352 24288
= 24353 1
+ 24350 24300
* 20430 20430
* 20430 24356
s 24357
+ 24352 24358
= 24359 1
* 751 24341
s 24361
+ 24350 24362
* 19480 24333
s 24364
+ 24352 24365
= 24366 1
+ 18930 751
* 24368 24341
s 24369
+ 20431 19480
* 24371 24333
s 24372
* 1 24333
s 24374
= 24373 24375
= 1 19571
= 19571 1
+ 231 168
* 24379 750
s 24380
+ 357 231
* 24382 757
s 24383
= 24384 1
+ 18929 751
s 24386
= 1 24371
+ 20431 1
+ 20430 1
s 24390
= 24389 24391
spec 11 18929 2660
spec 24392 751 24393
refl 24368
law 24395
subst 24388 24368 24387 24394 24396
= 24384 193
* 24382 1
+ 368 236
= 24399 24400
+ 360 5
* 24402 1
+ 21011 59
= 24403 24404
all 24405
spec 80 231 2660
spec 24406 168 24407
spec 24401 750 24408
refl 24381
law 24410
subst 24398 24380 24386 24409 24411
subst 24385 24387 24368 24397 24412
s 16822
= 19571 24414
+ 231 17
s 24416
= 1 24382
addS 231 17
law 24419
refl 24379
law 24421
subst 24418 24379 24417 24420 24422
= 360 193
+ 357 112
= 1 24425
refl 24416
law 24427
subst 24426 24416 127 2660 24428
refl 357
law 24430
subst 24424 127 24416 24429 24431
subst 21998 24417 24379 24423 24432
refl 19542
law 24434
subst 24415 357 24379 24433 24435
subst 24378 24381 24368 24413 24436
subst 24377 19542 24368 24437 24435
refl 24370
law 24439
subst 24376 24368 19542 24438 24440
+ 24350 24361
s 24442
+ 24352 24364
s 24444
= 24445 193
= 1 24372
* 24371 1
* 20431 1
* 19480 1
+ 24449 24450
= 24448 24451
+ 24321 5
* 24453 1
* 24321 1
+ 24455 59
= 24454 24456
all 24457
spec 80 18930 2660
spec 24458 751 24459
spec 24452 24341 24460
refl 24369
law 24462
subst 24447 24369 24442 24461 24463
refl 24443
law 24465
subst 24446 24442 24369 24464 24466
addS 24350 24361
law 24468
subst 24367 24443 24370 24467 24469
subst 24367 24370 24346 24441 24470
+ 24352 193
= 24359 24472
= 1 24364
= 24364 1
* 168 9339
* 750 24340
* 24476 24477
* 757 24332
* 1 24479
= 24480 24357
* 231 24331
= 1 24482
= 24482 1
* 168 5
* 231 24485
* 231 17
* 357 24487
= 24488 368
refl 24486
law 24490
subst 24489 24485 750 2660 24491
+ 24035 1921
+ 2139 24493
+ 5 24494
= 1 24488
= 24488 1
+ 5 2139
* 6203 24498
* 17039 22421
= 24500 1
+ 24498 24493
+ 22421 1
+ 17 9960
= 24503 24504
spec 21748 2139 21749
spec 24505 24493 24506
* 51 24498
* 112 24498
+ 24508 24509
* 51 22421
* 127 22421
+ 24511 24512
= 24513 1
+ 24498 24509
+ 22421 24512
= 24516 24503
= 24512 1
+ 1921 24035
= 16455 16384
spec 15 1921 2660
spec 24520 24035 24521
* 112 2139
+ 148 24523
* 127 9959
+ 146 24525
= 24526 1
+ 1921 24523
+ 16383 24525
= 24529 16455
= 24525 1
* 5 279
* 17 385
= 24533 70
refl 24532
law 24535
subst 24534 279 9959 22783 24536
* 1921 17
* 16383 1
* 17 7955
= 24539 24540
spec 23767 112 23768
spec 24541 17 24542
* 148 17
* 146 112
= 24545 1209
refl 24544
law 24547
subst 24546 148 1921 23111 24548
= 1 24545
* 146 1
* 127 70
= 24551 24552
spec 16942 5 16943
spec 24553 17 24554
subst 24550 24544 24523 24555 24548
subst 24531 24544 24538 24549 24556
subst 24531 24538 24532 24543 24557
subst 24531 24532 24035 24537 24558
refl 24528
law 24560
subst 24530 24523 24035 24559 24561
+ 1 24525
= 24526 24563
refl 24524
law 24565
subst 24564 148 1921 23111 24566
subst 24527 24528 24519 24562 24567
* 127 25
+ 146 7955
= 24569 24570
* 359 8
+ 8741 10861
= 24572 24573
all 24574
spec 74 112 2660
spec 24575 5 24576
spec 24571 2139 24577
subst 24518 24524 24519 24568 24578
subst 24518 24519 24493 24522 24579
refl 24515
law 24581
subst 24517 24509 24493 24580 24582
+ 1 24512
= 24513 24584
= 24511 1
* 51 2139
+ 452 24587
+ 6280 23156
= 24589 1
+ 5 24587
+ 17 23156
= 24592 25
spec 56 2139 2660
refl 24591
law 24595
subst 24593 24587 2139 24594 24596
+ 1 23156
= 24589 24598
refl 24588
law 24600
subst 24599 452 5 12697 24601
subst 24590 24591 24498 24597 24602
spec 23176 2139 23182
subst 24586 24588 24498 24603 24604
refl 24510
law 24606
subst 24585 24508 24498 24605 24607
subst 24514 24515 24502 24583 24608
spec 23275 24498 23276
subst 24501 24510 24502 24609 24610
subst 24501 24502 24495 24507 24611
* 6203 24485
* 17039 24487
= 24614 23273
= 24487 1
* 10057 5
* 6203 17
= 24618 1
+ 452 69
+ 6280 279
= 24621 1
+ 5 69
+ 17 279
= 24624 25
refl 24623
law 24626
subst 24625 69 2139 9953 24627
= 24621 10072
refl 24620
law 24630
subst 24629 452 5 12697 24631
subst 24622 24623 24498 24628 24632
= 23255 23258
spec 8385 17 8386
spec 24634 5 24635
subst 24619 24620 24498 24633 24636
= 24487 12481
refl 24485
law 24639
subst 24638 168 10057 17029 24640
subst 24616 24617 24498 24637 24641
refl 24613
law 24643
subst 24615 24485 24498 24642 24644
* 1 24487
= 24488 24646
subst 24647 231 6203 6238 24491
subst 24497 24613 24499 24645 24648
subst 24497 24499 24495 24612 24649
subst 24496 24486 24495 24650 24491
+ 5 1921
* 10057 24652
+ 17 16383
* 6203 24654
= 24655 1
+ 2139 24035
+ 24652 24657
+ 9959 24133
+ 24654 24659
= 24660 1
+ 1921 24657
+ 5 24662
+ 16383 24659
+ 17 24664
= 24665 25
= 24664 1
+ 2139 24519
+ 16383 24133
+ 9959 24669
= 24670 9960
refl 24668
law 24672
subst 24671 24519 24493 24522 24673
+ 16383 9960
+ 9959 16455
= 24675 24676
+ 1009 8
+ 5 16456
= 24678 24679
all 24680
spec 34 1921 2660
spec 24681 2139 24682
spec 24677 24035 24683
subst 24667 24668 24494 24674 24684
refl 24663
law 24686
subst 24666 24662 24494 24685 24687
+ 24654 1
+ 17 16455
= 24689 24690
spec 21748 1921 21749
spec 24691 24657 24692
subst 24661 24663 24495 24688 24693
* 51 24652
* 17 24652
+ 24695 24696
* 51 24654
* 112 24654
+ 24698 24699
= 24700 1
+ 24652 24696
+ 24654 24699
= 24703 24689
= 24699 1
+ 69 24169
* 112 16383
+ 279 24707
= 24708 1
+ 2139 24169
+ 9959 24707
= 24711 9960
= 24707 1
* 2139 112
spec 23802 112 23803
* 279 127
= 24716 5798
refl 24179
law 24718
subst 24717 69 2139 9953 24719
= 1 24716
spec 24077 112 24078
subst 24721 24179 24169 24722 24719
subst 24713 24179 24714 24720 24723
subst 24713 24714 24035 24715 24724
refl 24710
law 24726
subst 24712 24169 24035 24725 24727
+ 1 24707
= 24708 24729
refl 24706
law 24731
subst 24730 69 2139 9953 24732
subst 24709 24710 24657 24728 24733
* 112 25
+ 279 313
= 24735 24736
spec 8332 5 8333
spec 24737 1921 24738
subst 24705 24706 24657 24734 24739
refl 24702
law 24741
subst 24704 24696 24657 24740 24742
+ 1 24699
= 24700 24744
= 24698 1
+ 452 23839
* 51 16383
+ 6280 24748
= 24749 1
+ 5 23839
+ 17 24748
= 24752 25
spec 56 1921 2660
refl 24751
law 24755
subst 24753 23839 1921 24754 24756
+ 1 24748
= 24749 24758
refl 24747
law 24760
subst 24759 452 5 12697 24761
subst 24750 24751 24652 24757 24762
spec 23176 1921 23182
subst 24746 24747 24652 24763 24764
refl 24697
law 24766
subst 24745 24695 24652 24765 24767
subst 24701 24702 24658 24743 24768
spec 24634 24652 24635
subst 24656 24697 24658 24769 24770
subst 24656 24658 24495 24694 24771
* 10057 9339
* 6203 24331
= 24774 23255
= 24331 1
* 6203 5
* 17039 17
= 24778 1
+ 452 148
+ 6280 146
= 24781 1
+ 5 148
+ 17 146
= 24784 25
refl 24783
law 24786
subst 24785 148 1921 23111 24787
+ 1 146
= 24781 24789
refl 24780
law 24791
subst 24790 452 5 12697 24792
subst 24782 24783 24652 24788 24793
spec 23275 5 23276
subst 24779 24780 24652 24794 24795
= 24331 12481
refl 9339
law 24798
subst 24797 231 6203 6238 24799
subst 24776 24777 24652 24796 24800
refl 24773
law 24802
subst 24775 9339 24652 24801 24803
* 1 24331
= 24482 24805
refl 24476
law 24807
subst 24806 168 10057 17029 24808
subst 24484 24773 24653 24804 24809
subst 24484 24653 24495 24772 24810
subst 24484 24495 24486 24651 24811
subst 24484 24486 18929 24492 24812
subst 24483 24476 18929 24813 24808
* 20430 1
= 24815 24357
= 1 24479
= 24479 1
* 750 231
* 24819 18929
* 757 357
* 24821 20430
* 1 20430
= 24822 24823
= 16266 16822
spec 66 750 2660
spec 24825 231 24826
refl 24820
law 24828
subst 24824 24819 18929 24827 24829
= 1 24822
* 24821 1
* 757 368
= 24832 24833
* 2715 1
* 902 59
= 24835 24836
all 24837
spec 86 750 2660
spec 24838 231 24839
spec 24834 18929 24840
subst 24831 24820 24477 24841 24829
subst 24818 24820 24298 24830 24842
refl 24477
law 24844
subst 24817 24477 24298 24843 24845
refl 24299
law 24847
subst 24816 24298 24477 24846 24848
subst 24481 18929 24476 24814 24849
* 24331 1
* 19480 24851
* 24482 16266
= 24852 24853
* 19526 59
* 902 1
* 365 24856
= 24855 24857
all 24858
* 17579 59
* 1182 70
= 24860 24861
all 24862
all 24863
spec 605 168 2660
spec 24864 750 24865
spec 24859 9339 24866
spec 24854 24340 24867
subst 24475 24478 24299 24850 24868
refl 24361
law 24870
subst 24474 24361 24299 24869 24871
refl 24355
law 24873
subst 24473 24299 24361 24872 24874
subst 24360 24363 24346 24471 24875
+ 24352 1
= 24353 24877
refl 24351
law 24879
subst 24878 24297 24300 2660 24880
subst 24354 24355 24346 24876 24881
+ 24333 1
* 20431 24883
+ 24352 24449
= 24884 24885
* 24321 8
+ 24322 24455
= 24887 24888
all 24889
spec 74 18930 2660
spec 24890 24341 24891
spec 24886 1 24892
subst 24349 24351 24346 24882 24893
mp 24347 24348 24894
intro 24895
mp 24339 24343 24896
intro 24897
mp 24330 2660 24898
intro 24899
gen 24900
mp 24303 24319 24901
intro 24902
dne 24903
mp 24296 2660 24904
intro 24905
gen 24906
mp 24237 24287 24907
intro 24908
dne 24909
mp 24234 2660 24910
intro 24911
gen 24912
mp 335 2660 24913
intro 24914
dne 24915
intro 24916
intro 24917
intro 24918
intro 24919
gen 24920
gen 24921
gen 24922
gen 24923
mp 647 24224 24924
intro 24925
* 385 69
= 24927 1
* 112 83
* 112 69
* 127 24930
= 24931 1
* 112 22712
* 146 148
= 1 24934
spec 24553 70 24554
refl 601
law 24937
subst 24935 601 24933 24936 24938
= 24931 7955
= 24930 1
* 17 148
= 1 24942
= 24942 1
= 24942 70
refl 22712
law 24946
subst 24945 70 12481 12574 24947
subst 24944 24167 24031 24188 24948
subst 24943 22712 24031 24949 24947
* 17 64
= 24523 1
* 1 69
= 24532 59
refl 24953
law 24955
subst 24954 69 2139 9953 24956
* 12481 5
spec 23783 5 23784
* 70 5
= 24544 12481
refl 24960
law 24962
subst 24961 70 12481 12574 24963
= 1 24544
spec 23766 5 23793
subst 24965 24960 24951 24966 24963
subst 24952 24960 24958 24964 24967
subst 24952 24958 24953 24959 24968
subst 24952 24953 24031 24957 24969
= 24930 313
refl 83
law 24972
subst 24971 59 64 23759 24973
subst 24941 24951 24031 24970 24974
subst 24941 24031 22712 24950 24975
refl 24929
law 24977
subst 24940 83 22712 24976 24978
subst 24932 24933 601 24939 24979
spec 23091 59 23092
subst 24928 24929 601 24980 24981
gen 24982
gen 24983
gen 24984
gen 24985
mp 606 24926 24986
intro 24987
spec 224 1 2660
mp 223 24989 2660
* 168 1
* 17 23671
s 24992
= 24991 24993
imp 24994 89
all 24995
imp 24996 89
s 59
* 6 24998
= 24999 593
spec 24995 24998 2660
s 64
* 193 25002
* 1 1
* 1 25004
s 25005
= 25003 25006
* 6 5
s 25008
* 11667 25009
= 25010 1
+ 25004 25005
+ 25004 25012
+ 25004 25013
+ 1 25014
+ 1 25015
+ 1 25016
+ 51 25017
+ 51 25018
* 193 193
* 193 25020
s 25021
* 6 6
* 6 25023
s 25024
= 1 25025
= 25025 1
+ 25018 51
+ 591 592
+ 591 25029
+ 591 25030
+ 5 25031
+ 5 25032
+ 5 25033
+ 51 25034
+ 25035 51
= 25036 1
+ 25017 51
+ 51 25038
+ 25034 51
+ 51 25040
= 25041 219
= 25040 1
+ 51 25016
+ 1 25044
spec 23212 25016 23214
+ 25016 51
+ 1 25047
+ 25033 51
+ 5 25049
= 25050 8
= 25049 1
+ 51 25015
+ 1 25053
spec 23212 25015 23214
+ 25015 51
+ 1 25056
+ 25032 51
+ 5 25058
= 25059 8
= 25058 1
+ 51 25014
+ 1 25062
spec 23212 25014 23214
+ 25014 51
+ 1 25065
+ 25031 51
+ 5 25067
= 25068 8
= 25067 1
+ 51 25013
+ 25004 25071
+ 591 219
+ 591 1
+ 51 25074
= 25073 25075
+ 23671 8
+ 23671 1
+ 5 25078
= 25077 25079
all 25080
spec 34 25004 2660
spec 25081 51 25082
spec 25076 25013 25083
+ 25013 51
+ 25004 25085
+ 25030 51
+ 591 25087
= 25088 25074
= 25087 1
+ 51 25012
+ 25004 25091
spec 25076 25012 25083
+ 25012 51
+ 25004 25094
+ 25029 51
+ 591 25096
= 25097 25074
= 25096 1
+ 51 25005
+ 25004 25100
spec 25076 25005 25083
+ 25005 51
+ 25004 25103
+ 592 51
+ 591 25105
= 25106 25074
+ 592 1
+ 1 592
= 25108 25109
spec 15 25005 2660
spec 25110 51 25111
refl 25104
law 25113
subst 25107 25103 25100 25112 25114
+ 25029 1
+ 591 25108
= 25116 25117
+ 23671 5
+ 25119 1
= 25120 25077
all 25121
spec 23 25004 2660
spec 25122 25005 25123
spec 25118 51 25124
subst 25099 25104 25101 25115 25125
subst 25099 25101 25091 25102 25126
refl 25095
law 25128
subst 25098 25094 25091 25127 25129
+ 25030 1
+ 591 25116
= 25131 25132
spec 25122 25012 25123
spec 25133 51 25134
subst 25090 25095 25092 25130 25135
subst 25090 25092 25071 25093 25136
refl 25086
law 25138
subst 25089 25085 25071 25137 25139
+ 25031 1
+ 591 25131
= 25141 25142
spec 25122 25013 25123
spec 25143 51 25144
subst 25070 25086 25072 25140 25145
subst 25070 25072 25062 25084 25146
refl 25066
law 25148
subst 25069 25065 25062 25147 25149
+ 25032 1
+ 5 25141
= 25151 25152
spec 22 25014 21784
spec 25153 51 25154
subst 25061 25066 25063 25150 25155
subst 25061 25063 25053 25064 25156
refl 25057
law 25158
subst 25060 25056 25053 25157 25159
+ 25033 1
+ 5 25151
= 25161 25162
spec 22 25015 21784
spec 25163 51 25164
subst 25052 25057 25054 25160 25165
subst 25052 25054 25044 25055 25166
refl 25048
law 25168
subst 25051 25047 25044 25167 25169
+ 25034 1
+ 5 25161
= 25171 25172
spec 22 25016 21784
spec 25173 51 25174
subst 25043 25048 25045 25170 25175
subst 25043 25045 25018 25046 25176
refl 25039
law 25178
subst 25042 25038 25018 25177 25179
+ 25035 1
+ 51 25171
= 25181 25182
spec 23719 25017 23720
spec 25183 51 25184
subst 25037 25039 25019 25180 25185
s 25018
= 1 25036
+ 25018 0
s 25189
+ 25035 0
s 25191
= 25192 193
add0 25018
law 25194
refl 25190
law 25196
subst 25193 25189 25018 25195 25197
addS 25018 0
law 25199
subst 25037 25190 25187 25198 25200
refl 25028
law 25202
subst 25188 25028 25187 25201 25203
= 25025 193
= 25024 1
+ 1 25004
+ 1 25207
+ 51 25208
* 219 25209
+ 5 591
+ 5 25211
+ 51 25212
* 8381 25213
= 25214 1
+ 1 25013
+ 25209 25216
+ 5 25030
+ 25213 25218
= 25219 1
+ 25208 25216
+ 51 25221
+ 25212 25218
+ 51 25223
= 25224 219
= 25223 1
+ 25207 25216
+ 1 25227
+ 25211 25218
+ 5 25229
= 25230 8
= 25229 1
+ 25004 25216
+ 1 25233
+ 591 25218
+ 5 25235
= 25236 8
+ 591 8
+ 5 25074
= 25238 25239
spec 25081 1 25082
spec 25240 25013 25241
refl 25234
law 25243
subst 25237 25233 25015 25242 25244
+ 25211 1
= 25246 25239
spec 22 25004 21784
spec 25247 25216 25248
subst 25232 25234 25016 25245 25249
refl 25228
law 25251
subst 25231 25227 25016 25250 25252
+ 25212 1
+ 5 25246
= 25254 25255
spec 22 25207 21784
spec 25256 25216 25257
subst 25226 25228 25017 25253 25258
refl 25222
law 25260
subst 25225 25221 25017 25259 25261
+ 25213 1
+ 51 25254
= 25263 25264
spec 23719 25208 23720
spec 25265 25216 25266
subst 25220 25222 25018 25262 25267
* 51 25209
* 1 25209
+ 25269 25270
* 51 25213
* 5 25213
+ 25272 25273
= 25274 1
+ 25209 25270
+ 25213 25273
= 25277 25263
= 25273 1
* 1 25208
+ 52 25280
* 5 25212
+ 21835 25282
= 25283 1
+ 1 25280
+ 5 25282
= 25286 8
= 25282 1
* 1 25207
+ 25004 25289
* 5 25211
+ 591 25291
= 25292 25074
* 5 8
+ 591 59
= 25294 25295
spec 73 1 21887
spec 25296 25004 25297
refl 25290
law 25299
subst 25293 25289 25012 25298 25300
spec 25296 25207 25297
subst 25288 25290 25013 25301 25302
refl 25285
law 25304
subst 25287 25280 25013 25303 25305
+ 1 25282
= 25283 25307
refl 25281
law 25309
subst 25308 52 1 21895 25310
subst 25284 25285 25216 25306 25311
spec 21902 25208 21903
subst 25279 25281 25216 25312 25313
refl 25276
law 25315
subst 25278 25270 25216 25314 25316
+ 1 25273
= 25274 25318
= 25272 1
* 51 25208
+ 23836 25321
* 51 25212
+ 23836 25323
= 25324 1
+ 51 25321
+ 51 25323
= 25327 219
= 25323 1
* 51 25207
+ 55 25330
* 51 25211
+ 452 25332
= 25333 1
+ 1 25330
+ 5 25332
= 25336 8
= 25332 1
* 51 25004
+ 55 25339
* 51 591
+ 452 25341
= 25342 1
+ 1 25339
+ 5 25341
= 25345 8
spec 56 25004 2660
refl 25344
law 25348
subst 25346 25339 25004 25347 25349
+ 1 25341
= 25342 25351
refl 25340
law 25353
subst 25352 55 1 12510 25354
subst 25343 25344 25207 25350 25355
spec 23180 1 23181
spec 23179 25004 25357
subst 25338 25340 25207 25356 25358
refl 25335
law 25360
subst 25337 25330 25207 25359 25361
+ 1 25332
= 25333 25363
refl 25331
law 25365
subst 25364 55 1 12510 25366
subst 25334 25335 25208 25362 25367
spec 23179 25207 25357
subst 25329 25331 25208 25368 25369
refl 25326
law 25371
subst 25328 25321 25208 25370 25372
+ 1 25323
= 25324 25374
refl 25322
law 25376
subst 25375 23836 51 23851 25377
subst 25325 25326 25209 25373 25378
spec 23858 25208 23859
subst 25320 25322 25209 25379 25380
refl 25271
law 25382
subst 25319 25269 25209 25381 25383
subst 25275 25276 25217 25317 25384
spec 8385 1 8386
spec 8384 25209 25386
subst 25215 25271 25217 25385 25387
subst 25215 25217 25018 25268 25388
* 219 25020
* 8381 25023
= 25391 8382
= 25023 1
* 219 219
* 8381 8381
= 25395 1
+ 219 25207
spec 23718 25207 24274
* 1 219
+ 23856 25399
* 51 8381
* 5 8381
+ 25401 25402
= 25403 1
+ 219 25399
+ 8381 25402
= 25406 23717
= 25402 1
+ 52 25004
+ 21835 591
+ 1 591
= 25410 25411
refl 25409
law 25413
subst 25412 52 1 21895 25414
spec 21902 1 21903
subst 25408 25409 25207 25415 25416
refl 25405
law 25418
subst 25407 25399 25207 25417 25419
+ 1 25402
= 25403 25421
= 25401 1
+ 23836 452
= 25424 1
+ 51 55
+ 51 452
= 25427 219
refl 25426
law 25429
subst 25428 55 1 12510 25430
+ 1 452
= 25424 25432
refl 23857
law 25434
subst 25433 23836 51 23851 25435
subst 25425 25426 219 25431 25436
spec 23858 1 23859
subst 25423 23857 219 25437 25438
refl 25400
law 25440
subst 25422 23856 219 25439 25441
subst 25404 25405 25397 25420 25442
spec 8384 219 25386
subst 25396 25400 25397 25443 25444
subst 25396 25397 25209 25398 25445
* 219 193
* 8381 6
= 25448 8382
refl 25447
law 25450
subst 25449 193 219 12517 25451
* 1 6
= 25023 25453
refl 25020
law 25455
subst 25454 193 219 12517 25456
subst 25393 25447 25394 25452 25457
subst 25393 25394 25209 25446 25458
refl 25390
law 25460
subst 25392 25020 25209 25459 25461
* 1 25023
= 25024 25463
refl 25021
law 25465
subst 25464 193 219 12517 25466
subst 25206 25390 25210 25462 25467
subst 25206 25210 25018 25389 25468
refl 25022
law 25470
subst 25205 25021 25018 25469 25471
subst 25027 25187 25028 25204 25472
subst 25027 25028 25019 25186 25473
subst 25026 25022 25019 25474 25471
+ 51 219
+ 51 25207
* 25476 25477
+ 51 8381
+ 51 25211
* 25479 25480
= 25481 1
+ 1 25216
+ 51 25483
+ 25477 25484
+ 5 25218
+ 51 25486
+ 25480 25487
= 25488 1
+ 25207 25484
+ 51 25490
+ 25211 25487
+ 51 25492
= 25493 219
= 25492 1
+ 25004 25484
+ 1 25496
+ 591 25487
+ 5 25498
= 25499 8
= 25498 1
+ 25004 25483
+ 51 25502
+ 591 25486
+ 51 25504
= 25505 219
= 25504 1
spec 25240 25216 25241
subst 25507 25234 25016 25245 25508
refl 25503
law 25510
subst 25506 25502 25016 25509 25511
spec 25076 25483 25083
subst 25501 25503 25044 25512 25513
refl 25497
law 25515
subst 25500 25496 25044 25514 25516
spec 25247 25484 25248
subst 25495 25497 25045 25517 25518
subst 25495 25045 25018 25046 25519
refl 25491
law 25521
subst 25494 25490 25018 25520 25522
+ 25480 1
+ 51 25246
= 25524 25525
spec 23719 25207 23720
spec 25526 25484 25527
subst 25489 25491 25019 25523 25528
* 51 25477
* 219 25477
+ 25530 25531
* 51 25480
* 8381 25480
+ 25533 25534
= 25535 1
+ 25477 25531
+ 25480 25534
= 25538 25524
= 25534 1
+ 1 25012
+ 25477 25541
+ 5 25029
+ 25480 25543
= 25544 1
+ 25207 25541
+ 51 25546
+ 25211 25543
+ 51 25548
= 25549 219
= 25548 1
+ 25004 25541
+ 1 25552
+ 591 25543
+ 5 25554
= 25555 8
spec 25240 25012 25241
refl 25553
law 25558
subst 25556 25552 25216 25557 25559
spec 25247 25541 25248
subst 25551 25553 25483 25560 25561
refl 25547
law 25563
subst 25550 25546 25483 25562 25564
spec 25526 25541 25527
subst 25545 25547 25484 25565 25566
* 1 25477
+ 25530 25568
* 5 25480
+ 25533 25570
= 25571 1
+ 25477 25568
+ 25480 25570
= 25574 25524
= 25570 1
+ 52 25289
+ 21835 25291
= 25578 1
+ 1 25289
+ 5 25291
= 25581 8
refl 25580
law 25583
subst 25582 25289 25012 25298 25584
+ 1 25291
= 25578 25586
refl 25577
law 25588
subst 25587 52 1 21895 25589
subst 25579 25580 25541 25585 25590
spec 21902 25207 21903
subst 25576 25577 25541 25591 25592
refl 25573
law 25594
subst 25575 25568 25541 25593 25595
+ 1 25570
= 25571 25597
= 25533 1
+ 23836 25330
+ 23836 25332
= 25601 1
+ 51 25330
+ 51 25332
= 25604 219
refl 25603
law 25606
subst 25605 25330 25207 25359 25607
= 25601 25363
refl 25600
law 25610
subst 25609 23836 51 23851 25611
subst 25602 25603 25477 25608 25612
spec 23858 25207 23859
subst 25599 25600 25477 25613 25614
refl 25569
law 25616
subst 25598 25530 25477 25615 25617
subst 25572 25573 25542 25596 25618
spec 8384 25477 25386
subst 25540 25569 25542 25619 25620
subst 25540 25542 25484 25567 25621
refl 25537
law 25623
subst 25539 25531 25484 25622 25624
+ 1 25534
= 25535 25626
refl 25532
law 25628
subst 25627 25530 25477 25615 25629
subst 25536 25537 25485 25625 25630
* 25479 1
+ 55 8382
= 25632 25633
spec 8385 219 8386
spec 25634 25477 25635
subst 25482 25532 25485 25631 25636
subst 25482 25485 25019 25529 25637
* 193 1
s 25639
* 25476 25640
* 25479 25009
= 25642 25632
= 25009 1
+ 25207 51
+ 25211 51
= 25646 1
+ 51 25004
+ 1 25648
spec 23212 25004 23214
+ 25004 51
+ 1 25651
+ 591 51
+ 5 25653
= 25654 8
= 25074 25411
spec 15 25004 2660
spec 25656 51 25657
refl 25652
law 25659
subst 25655 25651 25648 25658 25660
spec 25247 51 25248
subst 25647 25652 25649 25661 25662
subst 25647 25649 25477 25650 25663
s 25207
= 1 25646
+ 25207 0
s 25667
+ 25211 0
s 25669
= 25670 193
add0 25207
law 25672
refl 25668
law 25674
subst 25671 25667 25207 25673 25675
addS 25207 0
law 25677
subst 25647 25668 25665 25676 25678
refl 25645
law 25680
subst 25666 25645 25665 25679 25681
= 25009 193
= 25008 1
* 219 1
* 8381 5
= 25686 1
+ 55 25004
+ 452 591
= 25689 25411
refl 25688
law 25691
subst 25690 55 1 12510 25692
spec 8384 1 25386
subst 25687 25688 25207 25693 25694
= 25008 64
refl 25639
law 25697
subst 25696 193 219 12517 25698
subst 25684 25685 25207 25695 25699
refl 25640
law 25701
subst 25683 25639 25207 25700 25702
subst 25644 25665 25645 25682 25703
subst 25644 25645 25477 25664 25704
refl 25641
law 25706
subst 25643 25640 25477 25705 25707
* 1 25009
= 25010 25709
s 193
= 11667 1
+ 219 51
+ 8381 51
= 25714 1
+ 51 11433
+ 51 10083
= 25717 219
refl 25716
law 25719
subst 25718 11433 219 12493 25720
spec 23718 51 24274
subst 25715 25716 25476 25721 25722
s 219
= 1 25714
+ 219 0
s 25726
+ 8381 0
s 25728
= 25729 193
add0 219
law 25731
refl 25727
law 25733
subst 25730 25726 219 25732 25734
addS 219 0
law 25736
subst 25715 25727 25724 25735 25737
refl 25713
law 25739
subst 25725 25713 25724 25738 25740
= 11667 193
refl 25711
law 25743
subst 25742 193 219 12517 25744
subst 25712 25724 25713 25741 25745
subst 25712 25713 25476 25723 25746
* 25711 25640
refl 25748
law 25749
subst 25710 25711 25476 25747 25750
subst 25011 25641 25478 25708 25751
subst 25011 25478 25019 25638 25752
subst 25011 25019 25022 25475 25753
subst 25007 193 5 11516 25754
mp 25000 25001 25755
intro 25756
mp 24997 2660 25757
intro 25758
gen 25759
mp 196 24990 25760
intro 25761
dne 25762
intro 25763
gen 25764
mp 599 24988 25765
intro 25766
imp 579 89
all 25768
= 20810 17
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 829 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
* 193 5
spec 248 25780 2660
spec 25779 17 25781
imp 837 89
all 25783
imp 25784 89
spec 25783 1 2660
imp 20817 837
* 627 1
+ 25788 5
= 25789 750
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
imp 18662 25794
imp 25795 89
imp 25796 18671
all 25797
= 572 757
imp 25799 89
all 25800
imp 25801 89
imp 25802 89
imp 476 25803
imp 25804 89
= 757 478
imp 25806 89
all 25807
imp 25808 89
imp 25809 89
imp 476 25810
imp 25811 89
imp 25805 25812
all 25813
all 25814
spec 583 112 2660
spec 25815 17 25816
spec 25798 5 25817
spec 25787 1 25818
mp 579 25819 2660
mp 485 25786 25820
intro 25821
mp 25785 2660 25822
intro 25823
gen 25824
mp 25769 25782 25825
intro 25826
dne 25827
gen 25828
gen 25829
gen 25830
mp 590 25767 25831
intro 25832
mp 578 2660 20956
intro 25834
dne 25835
mp 476 2660 25836
mp 576 2660 2660
intro 25838
intro 25839
mp 578 2660 25840
intro 25841
dne 25842
spec 706 1 2660
= 1 20969
subst 25845 572 127 2660 20977
subst 8928 572 478 20978 25846
mp 479 25844 25847
intro 25848
mp 708 2660 25849
intro 25850
gen 25851
mp 575 25843 25852
intro 25853
dne 25854
mp 482 25837 25855
intro 25856
intro 25857
gen 25858
gen 25859
gen 25860
gen 25861
mp 584 25833 25862
intro 25863
imp 2095 556
imp 223 25865
all 25866
imp 25867 560
imp 25868 89
imp 25869 89
imp 223 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 568 25875
all 25876
imp 2138 556
imp 223 25878
all 25879
imp 25880 200
imp 25881 89
imp 25882 89
imp 223 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
ind 568
= 59 168
imp 25890 89
all 25891
imp 25892 89
imp 2138 25893
imp 223 25894
all 25895
imp 102 89
imp 25896 25897
imp 25898 89
imp 25899 89
imp 229 25900
imp 25901 89
spec 25886 193 2660
mp 229 2660 24239
spec 9649 0 10365
mp 223 25905 2660
mp 2138 25906 2660
mp 2134 11643 25907
intro 25908
dne 25909
intro 25910
intro 25911
gen 25912
mp 25896 2660 25913
mp 102 25914 20792
intro 25915
mp 25899 25904 25916
intro 25917
mp 25902 25903 25918
intro 25919
mp 25888 25889 25920
imp 11807 556
imp 223 25922
all 25923
imp 25924 11543
imp 25925 89
imp 25926 89
imp 223 25927
imp 25928 89
imp 25929 89
all 25930
imp 25931 89
* 5 168
= 219 25933
imp 25934 89
all 25935
imp 25936 89
* 17 231
= 59 25938
imp 25939 89
all 25940
imp 25941 89
imp 2095 25942
imp 223 25943
all 25944
= 113 25933
imp 25946 89
all 25947
imp 25948 89
imp 25949 89
imp 25945 25950
imp 25951 89
imp 25952 89
imp 25937 25953
imp 25954 89
spec 25930 25453 2660
spec 527 6 15797
mp 223 25957 2660
mp 2091 25958 11841
mp 25937 2660 25959
= 1 168
imp 25961 89
= 70 112
imp 25963 89
all 25964
imp 25965 89
= 70 148
imp 25967 89
all 25968
imp 25969 89
imp 25966 25970
spec 540 1 2660
spec 539 5 25972
spec 25971 168 25973
imp 614 662
imp 223 25975
spec 25976 1 2660
mp 223 25977 2660
spec 216 17 3588
spec 209 168 23552
mp 2095 25980 2660
mp 25962 25981 2660
mp 235 25979 25982
mp 552 25978 25983
mp 556 25974 25984
mp 25942 2660 25985
intro 25986
= 64 25933
spec 25940 5 2660
= 12481 25938
subst 1748 1 168 2660 5594
* 1 231
= 236 25992
spec 66 168 2660
spec 25993 5 25994
subst 25990 168 1 25991 25995
mp 25988 25989 25996
intro 25997
mp 25942 2660 25998
intro 25999
mp 25962 25987 26000
intro 26001
dne 26002
intro 26003
intro 26004
gen 26005
mp 25945 2660 26006
= 8 25933
imp 26008 89
all 26009
imp 26010 89
spec 8874 1 8875
spec 9480 25453 26012
mp 121 26013 2660
spec 547 1 2660
spec 546 6 26015
mp 2091 26016 11841
mp 26011 26014 26017
mp 25949 26007 26018
intro 26019
mp 25952 25960 26020
intro 26021
mp 25955 25956 26022
intro 26023
intro 26024
mp 121 2660 2660
intro 26026
intro 26027
mp 561 2660 26028
intro 26029
dne 26030
mp 121 26025 26031
intro 26032
mp 559 2660 2660
intro 26034
intro 26035
mp 561 2660 26036
intro 26037
dne 26038
mp 559 26033 26039
intro 26040
mp 562 2660 2660
intro 26042
intro 26043
mp 564 2660 26044
intro 26045
dne 26046
mp 562 26041 26047
intro 26048
mp 564 2660 20128
intro 26050
dne 26051
mp 223 26049 26052
intro 26053
mp 565 26054 2660
mp 25932 2660 26055
intro 26056
gen 26057
mp 567 2660 26058
intro 26059
dne 26060
intro 26061
gen 26062
mp 25877 25921 26063
gen 26064
mp 570 25864 26065
intro 26066
+ 8308 1
= 26068 69
imp 26069 89
all 26070
imp 26071 89
= 25 8308
imp 26073 89
all 26074
imp 26075 89
= 113 8310
imp 26077 89
all 26078
imp 26079 89
= 8792 5
imp 26081 89
all 26082
imp 26083 89
imp 26084 121
imp 26080 26085
spec 9481 21835 9482
spec 26086 59 26087
= 5 21835
imp 402 121
spec 110 5 2660
spec 26090 21835 26091
= 1 8308
refl 21835
law 26094
subst 26093 21835 5 16743 26095
mp 26089 26092 26096
mp 26076 26088 26097
= 8792 148
imp 26099 89
all 26100
imp 26101 89
imp 223 26102
imp 9753 26103
all 9759
= 2244 112
imp 26106 89
all 26107
imp 26108 89
= 8105 148
imp 26110 89
all 26111
imp 26112 89
imp 108 26113
imp 26109 26114
all 26115
all 26116
spec 157 5 2660
spec 26117 5 26118
spec 26105 51 26119
spec 26104 1 26120
mp 20159 26121 20161
mp 223 26122 2660
mp 26072 26098 26123
intro 26124
gen 26125
gen 26126
mp 548 26067 26127
intro 26128
= 7955 279
imp 26130 89
all 26131
imp 26132 89
* 112 64
= 26134 69
spec 26131 64 2660
* 127 2139
= 26137 1
* 313 5
* 395 17
= 26140 12481
refl 26139
law 26142
subst 26141 313 17 2660 26143
= 1 26140
spec 16411 5 16944
subst 26145 26139 26134 26146 26143
subst 26138 26139 69 26144 26147
mp 26135 26136 26148
intro 26149
mp 26133 2660 26150
intro 26151
gen 26152
mp 532 2660 26153
intro 26154
dne 26155
intro 26156
gen 26157
gen 26158
gen 26159
mp 541 26129 26160
intro 26161
+ 23836 1
= 26163 69
imp 26164 89
all 26165
imp 26166 89
= 219 23836
imp 26168 89
all 26169
imp 26170 89
= 26163 5
imp 26172 89
all 26173
imp 26174 89
imp 26175 223
imp 26171 26176
spec 9650 23836 9651
spec 26177 59 26178
= 51 23836
= 51 1
imp 26181 223
spec 110 51 2660
spec 26182 23836 26183
= 1 23836
refl 23836
law 26186
subst 26185 23836 51 23851 26187
mp 26180 26184 26188
mp 26171 26179 26189
= 26163 148
imp 26191 89
all 26192
imp 26193 89
imp 223 26194
imp 274 26195
= 6892 395
imp 26197 89
all 26198
imp 26199 89
imp 108 26200
imp 610 26201
all 26202
spec 21401 5 21402
spec 26203 51 26204
spec 26196 1 26205
mp 301 26206 2660
mp 223 26207 2660
mp 26167 26190 26208
intro 26209
intro 26210
gen 26211
gen 26212
mp 529 26162 26213
intro 26214
= 51 459
imp 26216 89
all 26217
imp 26218 89
imp 26219 89
imp 457 26220
imp 26221 89
= 51 478
imp 26223 89
all 26224
imp 26225 89
imp 26226 89
imp 476 26227
imp 26228 89
s 1969
+ 26230 1
= 26231 491
imp 26232 89
all 26233
imp 26234 89
+ 496 1969
= 51 26236
imp 26237 89
all 26238
imp 26239 89
imp 26240 89
imp 26235 26241
imp 26242 89
imp 26229 26243
imp 470 26244
all 26245
all 26246
imp 26222 89
imp 26247 26248
imp 26249 89
imp 26250 89
imp 26222 26251
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
spec 518 51 2660
s 23836
= 451 26258
imp 26259 89
all 26260
imp 26261 89
* 1 26258
+ 26263 51
= 51 26264
imp 26265 89
all 26266
imp 26267 89
imp 26268 89
imp 26262 26269
imp 26270 89
* 168 51
s 26272
= 7 26273
imp 26274 89
all 26275
imp 26276 89
* 1 26273
+ 26278 5
= 51 26279
imp 26280 89
all 26281
imp 26282 89
imp 26283 89
imp 26277 26284
imp 26285 89
s 1921
+ 26287 1
* 489 51
s 26289
= 26288 26290
imp 26291 89
all 26292
imp 26293 89
* 1 26290
+ 26295 1921
= 51 26296
imp 26297 89
all 26298
imp 26299 89
imp 26300 89
imp 26294 26301
imp 26302 89
imp 26286 26303
imp 470 26304
all 26305
all 26306
imp 26271 89
imp 26307 26308
imp 26309 89
imp 26310 89
imp 26271 26311
imp 26312 89
spec 26254 51 2660
+ 450 0
= 26315 26258
spec 26260 0 2660
= 26315 1
= 1 26258
= 26258 1
= 26258 193
refl 26258
law 26322
subst 26321 23836 51 23851 26323
subst 26320 450 8304 8353 26324
subst 26319 26258 8304 26325 26323
+ 8304 0
add0 8304
law 26328
= 26315 7114
refl 26315
law 26331
subst 26330 450 8304 8353 26332
subst 26318 26327 8304 26329 26333
subst 26318 8304 26258 26326 26334
mp 26316 26317 26335
intro 26336
mp 26262 2660 26337
* 0 26258
+ 26339 51
= 51 26340
spec 26266 0 2660
= 1 26340
= 26340 1
= 26340 11433
= 26339 1
* 0 8304
spec 49 8304 2660
= 26339 48
refl 26339
law 26350
subst 26349 26258 8304 26325 26351
subst 26346 26347 0 26348 26352
refl 26340
law 26354
subst 26345 26339 0 26353 26355
subst 26344 11431 51 11432 26356
subst 26343 26340 51 26357 26355
mp 26341 26342 26358
intro 26359
mp 26268 26338 26360
intro 26361
mp 26271 2660 26362
mp 26307 2660 20223
mp 26271 26364 26362
intro 26365
mp 26310 26363 26366
intro 26367
mp 26313 26314 26368
intro 26369
mp 26256 26257 26370
intro 26371
gen 26372
mp 521 26215 26373
intro 26374
imp 325 89
all 26376
imp 269 5950
= 337 359
imp 26379 89
all 26380
imp 26381 89
imp 26382 89
imp 336 26383
imp 26384 89
imp 301 26385
imp 26386 89
imp 26378 26387
imp 26388 89
imp 26389 89
all 26390
imp 26391 89
spec 352 17 2660
spec 26392 5 26393
spec 282 1 2660
imp 1328 5950
= 7968 359
imp 26397 89
all 26398
imp 26399 89
imp 26400 89
imp 278 26401
imp 26402 89
imp 610 26403
imp 26404 89
imp 26396 26405
imp 26406 89
imp 26407 281
imp 1518 26408
= 8105 750
imp 26410 89
imp 7497 26411
imp 26412 89
imp 26413 89
all 26414
imp 26415 89
imp 2230 26416
imp 26417 89
imp 8103 26418
imp 26419 89
imp 1446 5965
= 15903 750
imp 26422 89
all 26423
imp 26424 89
imp 26425 89
imp 394 26426
imp 26427 89
imp 2230 26428
imp 26429 89
imp 26421 26430
imp 26431 89
imp 26432 397
imp 26420 26433
all 26434
= 280 757
imp 26436 89
imp 278 26437
imp 26438 89
imp 26439 89
all 26440
imp 26441 89
imp 274 26442
imp 26443 89
imp 270 26444
imp 26445 89
imp 268 2604
= 314 757
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
imp 253 26452
imp 26453 89
imp 274 26454
imp 26455 89
imp 26447 26456
imp 26457 89
imp 26458 9795
imp 26446 26459
all 26460
all 26461
spec 425 112 2660
spec 26462 17 26463
spec 26435 5 26464
spec 26409 1 26465
mp 291 26466 2660
mp 325 26467 2660
mp 255 26395 26468
intro 26469
mp 9716 2660 26470
intro 26471
gen 26472
mp 26377 26394 26473
intro 26474
dne 26475
intro 26476
gen 26477
gen 26478
gen 26479
mp 449 26375 26480
intro 26481
+ 24331 1
= 26483 148
imp 26484 89
all 26485
imp 26486 89
= 432 24331
imp 26488 89
all 26489
imp 26490 89
= 1291 19832
imp 26492 89
all 26493
imp 26494 89
+ 19832 1
= 26496 5
imp 26497 89
all 26498
imp 26499 89
= 1291 5
imp 26501 89
all 26502
imp 26503 89
imp 26500 26504
imp 26495 26505
= 16845 17
imp 26507 89
all 26508
imp 26509 89
= 16845 5
imp 26511 89
all 26512
imp 26513 89
imp 108 26514
imp 26510 26515
all 26516
spec 125 23665 2660
spec 26517 9339 26518
spec 26506 70 26519
+ 146 51
+ 26521 1
= 26522 24331
imp 26523 89
all 26524
imp 26525 89
= 432 26521
imp 26527 89
all 26528
imp 26529 89
+ 1289 51
= 1291 26531
imp 26532 89
all 26533
imp 26534 89
+ 26531 1
= 26536 5
imp 26537 89
all 26538
imp 26539 89
imp 26540 26504
imp 26535 26541
+ 148 51
spec 26517 26543 26518
spec 26542 9339 26544
= 23665 26543
= 431 1
imp 26547 26504
spec 110 23665 2660
spec 26548 26543 26549
= 1 26521
= 26521 1
spec 24520 51 24521
= 26521 11433
refl 26543
law 26555
subst 26554 148 1921 23111 26556
subst 26552 23883 23685 26553 26557
subst 26551 26543 23685 26558 26556
+ 16383 51
= 1 26560
= 26560 1
+ 16383 0
s 26563
= 26564 193
add0 1921
law 26566
refl 23889
law 26568
subst 26565 23888 1921 26567 26569
addS 1921 0
law 26571
subst 26562 23889 26287 26570 26572
refl 23883
law 26574
subst 26561 23883 26287 26573 26575
= 431 193
refl 23665
law 26578
subst 26577 148 1921 23111 26579
subst 26547 26287 23883 26576 26580
subst 26547 23883 23685 26553 26581
subst 26547 23685 26543 26559 26582
mp 26546 26550 26583
mp 26530 26545 26584
+ 146 17
+ 26586 1
= 26587 24331
imp 26588 89
all 26589
imp 26590 89
= 26522 26586
imp 26592 89
all 26593
imp 26594 89
+ 1289 112
= 26536 26596
imp 26597 89
all 26598
imp 26599 89
+ 26596 1
= 26601 5
imp 26602 89
all 26603
imp 26604 89
imp 26605 26540
imp 26600 26606
+ 15535 51
+ 26608 1
= 26609 17
imp 26610 89
all 26611
imp 26612 89
= 26609 5
imp 26614 89
all 26615
imp 26616 89
imp 108 26617
imp 26613 26618
all 26619
+ 148 5
spec 125 26543 2660
spec 26620 26621 26622
spec 26607 9339 26623
= 147 146
imp 26625 89
all 26626
imp 26627 89
= 9735 1289
imp 26629 89
all 26630
imp 26631 89
= 26536 16340
imp 26633 89
all 26634
imp 26635 89
imp 223 26636
imp 26632 26637
+ 15535 1
= 26639 15535
imp 26640 89
all 26641
imp 26642 89
+ 15535 17
+ 26644 1
+ 15535 5
= 26645 26646
imp 26647 89
all 26648
imp 26649 89
imp 108 26650
imp 26643 26651
all 26652
= 4718 112
imp 26654 89
all 26655
imp 26656 89
+ 4717 17
+ 26658 1
= 26659 135
imp 26660 89
all 26661
imp 26662 89
imp 108 26663
imp 26657 26664
all 26665
all 26666
spec 144 148 2660
spec 26667 148 26668
spec 26653 51 26669
spec 26638 5 26670
spec 92 148 2660
mp 26628 26671 26672
mp 301 26673 2660
mp 26595 26624 26674
= 26621 9339
= 26586 1
imp 26677 26605
spec 110 26621 2660
spec 26678 9339 26679
= 1 24331
subst 26681 9339 24652 24801 24799
+ 1921 5
spec 24520 5 24521
= 26586 42
refl 26621
law 26686
subst 26685 148 1921 23111 26687
subst 26677 26683 24652 26684 26688
subst 26677 24652 9339 26682 26689
mp 26676 26680 26690
mp 26591 26675 26691
mp 26526 26585 26692
mp 26491 26520 26693
= 26496 395
imp 26695 89
all 26696
imp 26697 89
imp 121 26698
imp 10212 26699
* 1001 17
+ 26701 1
= 26702 8741
imp 26703 89
all 26704
imp 26705 89
imp 108 26706
imp 10222 26707
all 26708
* 7293 17
+ 26710 1
= 26711 148
imp 26712 89
all 26713
imp 26714 89
imp 108 26715
imp 10235 26716
all 26717
all 26718
spec 157 231 2660
spec 26719 17 26720
spec 26709 5 26721
spec 26700 1 26722
mp 430 26723 2660
mp 108 26724 2660
mp 26487 26694 26725
intro 26726
intro 26727
intro 26728
gen 26729
gen 26730
gen 26731
gen 26732
mp 443 26482 26733
intro 26734
imp 26407 284
imp 1518 26736
imp 610 26737
imp 26432 400
imp 26420 26739
imp 2230 26740
all 26741
imp 26458 9798
imp 26446 26743
imp 274 26744
all 26745
all 26746
spec 419 112 2660
spec 26747 17 26748
spec 26742 5 26749
spec 26738 1 26750
mp 274 26751 5658
mp 291 26752 2660
mp 325 26753 2660
mp 257 26754 10120
intro 26755
dne 26756
mp 255 2660 26757
intro 26758
spec 3 1 2660
= 279 1
* 0 5
spec 49 5 2660
= 279 12481
refl 69
law 26765
subst 26764 17 0 2660 26766
subst 26761 26762 0 26763 26767
subst 9965 69 0 26768 9967
subst 9947 2 1 26760 26769
subst 9947 1 112 18496 26770
mp 255 2660 26771
intro 26772
mp 2773 26759 26773
intro 26774
dne 26775
intro 26776
intro 26777
gen 26778
gen 26779
gen 26780
gen 26781
mp 426 26735 26782
intro 26783
mp 274 18164 2660
= 687 127
imp 26786 89
imp 7954 26787
imp 26788 89
= 7498 750
imp 26790 89
imp 7497 26791
imp 26792 89
imp 7427 89
imp 1766 26794
imp 15527 18398
imp 18181 26796
spec 18209 1 18259
spec 26797 17 26798
mp 18172 26799 2660
mp 18351 26800 2660
mp 7427 2660 2660
intro 26802
intro 26803
mp 26795 26801 26804
intro 26805
dne 26806
subst 26793 5 17 26807 2660
intro 26808
mp 18351 26809 18415
mp 390 2660 26810
intro 26811
gen 26812
mp 18345 2660 26813
intro 26814
dne 26815
intro 26816
mp 18346 26817 18429
intro 26818
mp 7954 26819 18437
intro 26820
mp 610 18449 2660
mp 18349 26821 26822
intro 26823
mp 281 26824 18288
intro 26825
mp 278 26826 18296
intro 26827
mp 284 26828 2660
mp 26789 2660 26829
intro 26830
gen 26831
mp 286 26785 26832
intro 26833
dne 26834
intro 26835
intro 26836
intro 26837
gen 26838
gen 26839
gen 26840
gen 26841
mp 420 26784 26842
intro 26843
= 359 193
imp 26845 89
all 26846
spec 224 127 2660
imp 2325 223
imp 21376 26849
spec 9650 168 9651
spec 26850 127 26851
imp 97 229
spec 175 0 2660
spec 26853 17 26854
mp 5645 26855 5651
mp 11801 26852 26856
intro 18413
intro 26858
mp 389 2660 26859
intro 26860
dne 26861
mp 384 26857 26862
mp 2230 26848 26863
= 127 17
imp 401 89
imp 26865 26866
imp 26867 89
= 358 6
imp 26869 89
all 26870
imp 26871 89
* 193 127
+ 26873 112
= 26874 750
imp 26875 89
imp 26872 26876
imp 26877 89
* 193 17
+ 26879 5
= 26880 750
imp 26881 89
imp 173 26882
imp 26883 89
imp 8128 8928
imp 8865 26885
spec 214 127 2660
spec 26886 17 26887
= 380 168
imp 26889 89
all 26890
imp 26891 89
+ 23330 17
= 26893 757
+ 58 127
= 26895 757
imp 26896 614
imp 26894 26897
imp 26892 26898
= 358 231
imp 26900 89
all 26901
imp 26902 89
+ 24485 112
= 26904 902
+ 24991 359
= 26906 902
imp 26907 204
imp 26905 26908
imp 26903 26909
all 26910
= 1589 357
imp 26912 89
all 26913
imp 26914 89
+ 9339 127
= 26916 935
= 800 935
imp 26918 204
imp 26917 26919
imp 26915 26920
all 26921
all 26922
= 366 1469
= 369 1469
imp 26925 204
imp 26924 26926
imp 364 26927
all 26928
all 26929
all 26930
all 26931
spec 378 750 2660
spec 26932 1 26933
spec 21080 5 26934
spec 26923 112 26935
spec 26911 17 26936
spec 26899 127 26937
mp 173 26938 2660
mp 26881 26939 2660
mp 26875 26940 2660
mp 26109 26888 26941
= 1589 168
imp 26943 89
all 26944
imp 26945 89
+ 21222 127
= 26947 757
+ 58 17
= 26949 757
imp 26950 8128
imp 26948 26951
imp 26946 26952
= 1477 231
imp 26954 89
all 26955
imp 26956 89
+ 24485 359
= 26958 902
+ 24991 112
= 26960 902
imp 26961 204
imp 26959 26962
imp 26957 26963
all 26964
= 7464 357
imp 26966 89
all 26967
imp 26968 89
+ 9339 750
= 26970 935
imp 26971 26919
imp 26969 26972
all 26973
all 26974
spec 21080 112 26934
spec 26975 5 26976
spec 26965 127 26977
spec 26953 17 26978
mp 26872 26979 2660
mp 26875 26980 2660
mp 26881 26981 2660
mp 8813 26942 26982
mp 26865 2660 26983
+ 26873 5
= 26874 26985
= 6207 42
imp 26987 26865
spec 21005 5 21006
spec 26988 26873 26989
= 26947 1
= 26893 26949
subst 5965 127 17 26983 8933
refl 26880
law 26994
subst 26992 17 127 26993 26995
= 1 26893
subst 26997 26880 750 2660 26995
subst 5414 26880 26985 26996 26998
subst 26991 750 26985 26999 2660
mp 26986 26990 27000
mp 401 26984 27001
intro 27002
intro 27003
mp 26881 2660 2660
intro 27005
intro 27006
mp 26883 2660 27007
intro 27008
dne 27009
mp 26881 27004 27010
intro 27011
mp 173 2660 2660
intro 27013
intro 27014
mp 26883 2660 27015
intro 27016
dne 27017
mp 173 27012 27018
intro 27019
+ 1209 17
= 27021 757
imp 27022 89
imp 5902 27023
imp 27024 89
subst 27025 359 193 2660 2660
mp 26884 27020 27026
intro 27027
mp 26875 2660 2660
intro 27029
intro 27030
mp 26877 2660 27031
intro 27032
dne 27033
mp 26875 27028 27034
intro 27035
mp 26872 2660 2660
intro 27037
intro 27038
mp 26877 2660 27039
intro 27040
dne 27041
mp 26872 27036 27042
intro 27043
+ 10417 127
= 27045 757
imp 27046 89
imp 6153 27047
imp 27048 89
subst 27049 359 193 2660 2660
mp 26878 27044 27050
mp 26868 2660 27051
intro 27052
gen 27053
mp 26847 26864 27054
intro 27055
dne 27056
intro 27057
intro 27058
gen 27059
gen 27060
gen 27061
gen 27062
gen 27063
gen 27064
mp 413 26844 27065
intro 27066
s 21009
+ 27068 1
= 27069 21009
imp 27070 89
all 27071
imp 27072 89
spec 181 366 2660
+ 21024 1
= 27075 21009
imp 27076 89
all 27077
imp 27078 89
= 27069 21024
imp 27080 89
all 27081
imp 27082 89
+ 17932 359
s 27084
+ 27085 1
+ 26701 127
= 27086 27087
imp 27088 89
all 27089
imp 27090 89
+ 27087 1
= 27092 5
imp 27093 89
all 27094
imp 27095 89
= 27086 5
imp 27097 89
all 27098
imp 27099 89
imp 27096 27100
imp 27091 27101
* 7293 127
+ 27103 750
s 27104
+ 27105 1
= 27106 17
imp 27107 89
all 27108
imp 27109 89
= 27106 5
imp 27111 89
all 27112
imp 27113 89
imp 108 27114
imp 27110 27115
all 27116
s 366
spec 125 27118 2660
spec 27117 369 27119
spec 27102 366 27120
+ 17579 360
+ 27122 1
= 27123 21024
imp 27124 89
all 27125
imp 27126 89
= 27069 27122
imp 27128 89
all 27129
imp 27130 89
+ 17932 1001
= 27086 27132
imp 27133 89
all 27134
imp 27135 89
+ 27132 1
= 27137 5
imp 27138 89
all 27139
imp 27140 89
imp 27141 27100
imp 27136 27142
+ 365 357
spec 27117 27144 27119
spec 27143 369 27145
+ 17579 357
+ 27147 1
= 27148 27122
imp 27149 89
all 27150
imp 27151 89
= 27069 27147
imp 27153 89
all 27154
imp 27155 89
+ 17932 360
= 27086 27157
imp 27158 89
all 27159
imp 27160 89
+ 27157 1
= 27162 5
imp 27163 89
all 27164
imp 27165 89
imp 27166 27100
imp 27161 27167
+ 365 231
spec 27117 27169 27119
spec 27168 27144 27170
= 27118 27169
= 27068 1
imp 27173 27100
spec 110 27118 2660
spec 27174 27169 27175
= 1 27147
addS 365 112
law 27178
refl 27169
law 27180
subst 27177 27169 27118 27179 27181
mp 27172 27176 27182
mp 27156 27171 27183
+ 17579 1
= 27185 17579
imp 27186 89
all 27187
imp 27188 89
+ 17932 1
= 27190 17932
imp 27191 89
all 27192
imp 27193 89
+ 17932 5
= 27162 27195
imp 27196 89
all 27197
imp 27198 89
imp 6153 27199
imp 27194 27200
+ 27103 1
= 27202 27103
imp 27203 89
all 27204
imp 27205 89
+ 27103 17
+ 27207 1
+ 27103 5
= 27208 27209
imp 27210 89
all 27211
imp 27212 89
imp 108 27213
imp 27206 27214
all 27215
+ 19320 1
= 27217 112
imp 27218 89
all 27219
imp 27220 89
+ 19320 17
+ 27222 1
= 27223 135
imp 27224 89
all 27225
imp 27226 89
imp 108 27227
imp 27221 27228
all 27229
all 27230
spec 144 365 2660
spec 27231 365 27232
spec 27216 231 27233
spec 27201 357 27234
spec 92 365 2660
mp 27189 27235 27236
mp 364 27237 2660
mp 27152 27184 27238
mp 27131 27146 27239
+ 1182 1
= 27241 21024
imp 27242 89
all 27243
imp 27244 89
= 27123 1182
imp 27246 89
all 27247
imp 27248 89
= 27137 26701
imp 27250 89
all 27251
imp 27252 89
= 26702 5
imp 27254 89
all 27255
imp 27256 89
imp 27257 27141
imp 27253 27258
+ 27103 7293
+ 27260 1
= 27261 17
imp 27262 89
all 27263
imp 27264 89
= 27261 5
imp 27266 89
all 27267
imp 27268 89
imp 108 27269
imp 27265 27270
all 27271
spec 125 27144 2660
spec 27272 368 27273
spec 27259 369 27274
* 360 168
+ 27276 1
= 27277 1182
imp 27278 89
all 27279
imp 27280 89
= 27123 27276
imp 27282 89
all 27283
imp 27284 89
* 1001 231
= 27137 27286
imp 27287 89
all 27288
imp 27289 89
+ 27286 1
= 27291 5
imp 27292 89
all 27293
imp 27294 89
imp 27295 27141
imp 27290 27296
* 357 6
spec 27272 27298 27273
spec 27297 368 27299
= 27144 27298
= 27122 1
imp 27302 27141
spec 110 27144 2660
spec 27303 27298 27304
= 1 27276
mulS 357 5
law 27307
refl 27298
law 27309
subst 27306 27298 27144 27308 27310
mp 27301 27305 27311
mp 27285 27300 27312
= 27291 1590
imp 27314 89
all 27315
imp 27316 89
imp 5902 27317
imp 17931 27318
= 7464 7293
imp 27320 89
all 27321
imp 27322 89
= 26711 7294
imp 27324 89
all 27325
imp 27326 89
imp 108 27327
imp 27323 27328
all 27329
= 1415 112
imp 27331 89
all 27332
imp 27333 89
* 1414 17
+ 27335 1
= 27336 148
imp 27337 89
all 27338
imp 27339 89
imp 108 27340
imp 27334 27341
all 27342
all 27343
spec 157 357 2660
spec 27344 357 27345
spec 27330 6 27346
spec 27319 1 27347
mp 8482 27348 17965
mp 186 27349 2660
mp 27281 27313 27350
mp 27249 27275 27351
= 369 369
spec 27243 17 2660
mp 27353 27354 21138
intro 27355
mp 27245 27352 27356
mp 27127 27240 27357
mp 27083 27121 27358
= 369 366
= 21024 1
imp 27361 27096
spec 110 369 2660
spec 27362 366 27363
= 1 21009
refl 366
law 27366
subst 27365 366 359 2660 27367
subst 27361 359 366 27368 2660
mp 27360 27364 27369
mp 27079 27359 27370
mp 27073 27074 27371
intro 27372
mp 186 27373 9890
intro 27374
dne 27375
intro 27376
intro 27377
intro 27378
gen 27379
gen 27380
gen 27381
gen 27382
gen 27383
gen 27384
mp 379 27067 27385
intro 27386
imp 1748 89
spec 209 5 23552
imp 560 552
spec 206 5 2660
spec 27390 1 27391
mp 200 27392 2660
mp 204 27389 27393
spec 26090 1 26091
subst 1748 1 5 2660 5594
mp 104 27395 27396
mp 108 2660 27397
intro 27398
mp 27388 27394 27399
intro 27400
gen 27401
gen 27402
mp 356 27387 27403
intro 27404
imp 5939 89
all 27406
imp 27407 89
imp 223 27408
spec 266 5 2660
spec 27409 1 27410
mp 223 27411 11294
imp 26377 89
imp 26407 89
all 27414
imp 27415 89
spec 27414 1 2660
imp 284 26407
imp 400 26432
all 27419
imp 9798 26458
all 27421
all 27422
spec 329 112 2660
spec 27423 17 27424
spec 27420 5 27425
spec 27418 1 27426
mp 258 27427 2660
mp 325 27417 27428
intro 27429
mp 27416 2660 27430
intro 27431
gen 27432
mp 260 2660 27433
intro 27434
dne 27435
mp 27413 2660 27436
intro 27437
gen 27438
mp 263 27412 27439
intro 27440
dne 27441
mp 351 2660 27442
intro 27443
= 5 5
imp 191 27445
+ 59 17
= 27447 17
imp 27448 89
all 27449
imp 27450 89
imp 27451 89
imp 186 27452
imp 27453 89
imp 223 27454
imp 27455 89
imp 27446 27456
imp 27457 89
spec 349 5 2660
intro 7164
mp 27446 2660 27460
mp 223 10828 2660
mp 2531 27462 10835
intro 27463
dne 27464
intro 27465
mp 27455 27461 27466
intro 27467
mp 27458 27459 27468
intro 27469
mp 351 2660 27470
intro 27471
mp 192 27444 27472
intro 27473
dne 27474
gen 27475
gen 27476
mp 353 27405 27477
intro 27478
spec 8027 17 8028
imp 186 223
imp 2091 27481
spec 9650 193 9651
spec 27482 17 27483
spec 26853 1 26854
mp 97 27485 5910
mp 229 27484 27486
mp 253 27487 10131
mp 274 27480 27488
subst 311 17 0 2660 17476
mp 5640 27489 27490
intro 27491
dne 27492
intro 27493
mp 312 2660 27494
mp 253 2660 10131
spec 316 5 2660
mp 255 27497 10123
intro 27498
mp 318 27496 27499
intro 27500
intro 27501
mp 322 27495 27502
intro 27503
intro 27504
gen 27505
gen 27506
gen 27507
gen 27508
mp 330 27479 27509
intro 27510
imp 1081 89
all 27512
imp 27513 89
imp 9791 89
all 27515
imp 27516 89
spec 27515 5 2660
imp 284 1518
imp 400 26420
all 27520
imp 9798 26446
all 27522
all 27523
spec 295 112 2660
spec 27524 17 27525
spec 27521 5 27526
spec 27519 1 27527
mp 258 27528 2660
mp 291 27518 27529
intro 27530
mp 27517 2660 27531
intro 27532
gen 27533
mp 260 2660 27534
intro 27535
dne 27536
mp 27514 2660 27537
intro 27538
gen 27539
mp 263 27412 27540
intro 27541
dne 27542
mp 308 2660 27543
intro 27544
+ 7882 1
= 27546 17
imp 27547 89
imp 336 27548
imp 27549 89
imp 27550 89
all 27551
imp 27552 89
imp 223 27553
imp 27554 89
imp 1902 27555
imp 27556 89
spec 306 0 2660
mp 27554 11615 27466
intro 27559
mp 27557 27558 27560
intro 27561
mp 308 2660 27562
intro 27563
mp 192 27545 27564
intro 27565
dne 27566
gen 27567
gen 27568
mp 310 27511 27569
intro 27570
mp 270 2660 27494
spec 285 1 2660
mp 258 27573 2660
intro 27574
intro 27575
mp 288 27572 27576
intro 27577
intro 27578
gen 27579
gen 27580
gen 27581
gen 27582
mp 296 27571 27583
intro 27584
imp 1077 89
all 27586
imp 27587 89
imp 8016 89
all 27589
imp 27590 89
+ 24991 5
= 27592 127
imp 27593 89
all 27594
imp 27595 89
imp 27596 89
imp 5878 27597
imp 27598 89
imp 27599 89
all 27600
spec 248 1 2660
spec 247 17 27602
+ 9339 1
= 27604 359
imp 27605 89
imp 23353 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
+ 365 1
= 27615 750
imp 27616 89
imp 23435 27617
imp 27618 89
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
all 27623
imp 27624 89
spec 27623 1 2660
imp 799 27594
imp 27627 89
spec 27609 5 2660
mp 27593 21182 2660
intro 27630
mp 27628 27629 27631
intro 27632
mp 27611 27626 27633
intro 27634
mp 27625 2660 27635
intro 27636
gen 27637
mp 27595 2660 27638
intro 27639
dne 27640
intro 27641
mp 27596 2660 2660
intro 27643
intro 27644
mp 27598 2660 27645
intro 27646
dne 27647
mp 27596 27642 27648
intro 27649
mp 5878 2660 2660
intro 27651
intro 27652
mp 27598 2660 27653
intro 27654
dne 27655
mp 5878 27650 27656
intro 27657
mp 27599 27658 2660
mp 27614 2660 27659
intro 27660
gen 27661
mp 27601 27603 27662
intro 27663
dne 27664
subst 27591 193 5 11516 27665
mp 27588 2660 27666
intro 27667
gen 27668
mp 196 24990 27669
intro 27670
dne 27671
intro 27672
gen 27673
gen 27674
mp 267 27585 27675
intro 27676
= 237 168
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
imp 235 27682
imp 27683 89
imp 27684 89
all 27685
imp 27686 89
imp 247 27687
all 27688
= 27592 0
imp 27690 89
all 27691
imp 27692 89
imp 27693 89
imp 5878 27694
imp 27695 89
imp 27696 89
all 27697
imp 27698 89
ind 247
+ 58 0
= 27701 0
imp 27702 89
all 27703
imp 27704 89
imp 27705 89
imp 229 27706
imp 27707 89
spec 27697 0 2660
* 193 0
+ 27710 0
= 27711 0
spec 27703 0 2660
* 6 0
+ 27714 0
= 27715 1
mul0 193
law 27717
add0 27710
law 27719
subst 27716 27710 0 27718 27720
mp 27712 27713 27721
intro 27722
mp 27705 25904 27723
intro 27724
mp 27708 27709 27725
intro 27726
mp 27699 27700 27727
+ 368 5
= 27729 231
imp 27730 89
all 27731
imp 27732 89
imp 27733 89
imp 23353 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
mp 241 2660 2660
intro 27740
intro 27741
mp 243 2660 27742
intro 27743
dne 27744
+ 21011 5
= 27746 357
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
imp 23435 27751
imp 27752 89
imp 27753 89
all 27754
imp 27755 89
= 6 231
imp 27757 89
= 18873 357
imp 27759 89
all 27760
imp 27761 89
+ 368 168
= 27763 231
imp 27764 89
all 27765
imp 27766 89
imp 27767 89
imp 27762 27768
imp 27769 89
spec 27754 6 2660
imp 10082 89
= 2097 5
imp 27773 89
all 27774
imp 27775 89
imp 27772 27776
imp 5902 27777
spec 210 6 2660
spec 27778 231 27779
mp 20167 27780 2660
mp 27758 27781 2660
mp 27762 2660 27782
+ 236 6
= 27784 168
spec 27765 1 2660
+ 365 168
= 27787 1
s 237
s 20999
= 27790 193
refl 27789
law 27792
subst 27791 237 17 2660 27793
addS 236 5
law 27795
subst 27788 27789 168 27794 27796
mp 27785 27786 27797
intro 27798
mp 27767 27783 27799
intro 27800
mp 27770 27771 27801
intro 27802
mp 27756 2660 27803
intro 27804
+ 368 0
= 27806 231
imp 27807 89
all 27808
imp 27809 89
imp 27810 89
imp 21376 27811
imp 27812 89
spec 27754 0 2660
spec 229 112 2660
mp 21376 2660 27815
* 231 193
+ 27817 0
= 27818 168
spec 27808 193 2660
+ 27298 0
= 27821 1
+ 236 231
= 27144 1
+ 64 1
+ 64 168
= 27825 27826
= 1 357
refl 6
law 27829
subst 25961 6 231 2660 27830
subst 27828 231 6 27831 9975
+ 58 6
refl 27833
law 27834
subst 27827 6 231 27832 27835
subst 27824 27784 168 27797 27836
mulS 231 1
law 27838
add0 27817
law 27840
subst 27822 27817 27823 27839 27841
subst 27822 27823 168 27837 27842
mp 27819 27820 27843
intro 27844
mp 27810 27816 27845
intro 27846
mp 27813 27814 27847
intro 27848
mp 27756 2660 27849
intro 27850
mp 27758 27805 27851
intro 27852
dne 27853
mp 27756 2660 27854
intro 27855
gen 27856
mp 240 27745 27857
intro 27858
dne 27859
intro 27860
mp 243 2660 21166
intro 27862
dne 27863
mp 235 27861 27864
mp 27739 2660 27865
intro 27866
gen 27867
mp 246 2660 27868
intro 27869
dne 27870
intro 27871
gen 27872
mp 27689 27728 27873
gen 27874
mp 249 27677 27875
intro 27876
gen 27486
mp 230 27877 27878
intro 27879
mp 192 11458 27464
intro 27881
gen 27882
mp 225 27880 27883
intro 27884
+ 10087 1
= 27886 10083
imp 27887 89
all 27888
imp 27889 89
= 17062 18
imp 27891 89
all 27892
imp 27893 89
imp 27894 9478
all 27895
spec 166 5 2660
spec 27896 1 27897
spec 164 51 27898
= 169 10083
imp 27900 89
all 27901
imp 27902 89
= 27886 168
imp 27904 89
all 27905
imp 27906 89
+ 6206 1
= 27908 231
imp 27909 89
all 27910
imp 27911 89
= 27908 5
imp 27913 89
all 27914
imp 27915 89
imp 5902 27916
imp 27912 27917
+ 6211 1
= 27919 17
imp 27920 89
all 27921
imp 27922 89
= 27919 5
imp 27924 89
all 27925
imp 27926 89
imp 108 27927
imp 27923 27928
all 27929
spec 125 10083 2660
spec 27930 6 27931
spec 27918 11433 27932
= 10083 6
imp 10089 27916
spec 110 10083 2660
spec 27935 6 27936
subst 25961 6 8381 10106 27830
subst 10089 8381 6 27938 10086
mp 27934 27937 27939
mp 27907 27933 27940
= 7 10083
imp 27942 89
all 27943
imp 27944 89
imp 186 5902
imp 26892 27946
spec 17778 193 17779
spec 27947 11433 27948
mp 173 27949 2660
= 193 11433
spec 12487 11433 12488
subst 12494 11433 219 12493 12507
subst 12486 219 11433 27953 12517
mp 27951 27952 27954
mp 27945 27950 27955
mp 27903 27941 27956
mp 27890 27899 27957
intro 27958
gen 27959
gen 27960
mp 218 27885 27961
intro 27962
spec 17778 1 17779
spec 5904 5 27964
spec 19150 1 19151
mp 108 27966 2660
mp 187 27967 2660
mp 186 27965 27968
mp 204 27969 2660
mp 20204 20205 27970
intro 27971
dne 27972
intro 27973
intro 27974
gen 27975
gen 27976
mp 215 27963 27977
intro 27978
spec 428 1 2660
+ 357 5
= 27981 1
= 1 133
refl 135
law 27984
subst 27983 135 17 2660 27985
subst 311 17 135 27986 17476
= 27981 128
+ 51 10061
+ 112 193
+ 127 6
= 1 27991
= 27991 1
+ 127 8381
= 27994 1
+ 51 10023
= 27996 219
spec 6208 1 6209
refl 17042
law 27999
subst 27997 113 10061 27998 28000
+ 127 219
+ 51 128
= 28002 28003
spec 22222 51 22223
spec 28004 1 28005
subst 27995 17042 27989 28001 28006
= 27991 128
refl 27990
law 28009
subst 28008 193 219 12517 28010
subst 27993 17041 27989 28007 28011
subst 27992 27990 27989 28012 28010
+ 6203 1
+ 17039 5
= 28015 1
+ 17039 1
= 28017 28003
spec 23719 112 23720
spec 28018 1 28019
subst 28016 17042 27989 28001 28020
= 27981 13
refl 380
law 28023
subst 28022 231 6203 6238 28024
subst 27982 28014 27989 28021 28025
subst 27982 27989 27990 28013 28026
subst 27988 193 5 11516 28027
subst 27982 135 17 27987 28028
mp 2318 27980 28029
intro 28030
mp 430 2660 28031
intro 28032
gen 28033
mp 196 11459 28034
intro 28035
dne 28036
mp 2321 2660 28037
intro 28038
= 112 113
subst 28040 0 1 10835 16780
subst 1766 25 5 2660 28041
mp 37 2660 28042
intro 28043
dne 28044
mp 2321 2660 28045
intro 28046
mp 192 28039 28047
intro 28048
dne 28049
mp 2321 2660 28050
intro 28051
gen 28052
mp 107 2660 28053
intro 28054
dne 28055
intro 28056
intro 28057
gen 28058
gen 28059
mp 211 27979 28060
intro 28061
= 8 168
imp 28063 89
all 28064
imp 28065 89
imp 1997 28066
all 28067
imp 206 28068
all 28069
imp 97 89
imp 28071 2138
all 28072
ind 206
mp 97 2660 5910
intro 28075
dne 28076
intro 28077
gen 28078
mp 28073 28074 28079
= 25 231
imp 28081 89
all 28082
imp 28083 89
spec 175 1 2660
spec 174 17 28085
imp 11543 614
spec 28087 1 2660
imp 848 26872
spec 175 17 2660
spec 28089 1 28090
mp 121 28091 2660
subst 2325 193 5 11516 28092
mp 2321 2660 28093
intro 28094
mp 560 28088 28095
mp 552 28086 28096
subst 11807 193 5 11516 28097
mp 28084 2660 28098
intro 28099
gen 28100
mp 196 11459 28101
intro 28102
dne 28103
mp 28066 2660 28104
intro 28105
spec 97 6 2660
subst 2095 0 1 10835 28107
mp 28066 2660 28108
intro 28109
mp 192 28106 28110
intro 28111
dne 28112
intro 28113
gen 28114
intro 28115
gen 28116
mp 28070 28080 28117
mp 207 28062 28118
intro 28119
= 193 0
imp 28121 89
= 6 193
imp 28123 89
all 28124
imp 28125 89
imp 28122 28126
imp 198 28127
all 28128
imp 1900 89
= 0 193
imp 28131 89
all 28132
imp 28133 89
imp 28130 28134
ind 198
mp 1900 2660 5654
intro 28137
dne 28138
intro 28139
mp 28135 28136 28140
= 193 193
spec 28124 1 2660
refl 193
law 28144
mp 28142 28143 28145
intro 28146
intro 28147
intro 28148
gen 28149
mp 28129 28141 28150
mp 199 28120 28151
intro 28152
mp 186 27965 2660
spec 110 1 2660
spec 109 5 28155
subst 331 5 1 2660 7164
mp 1748 28156 28157
mp 204 28154 28158
mp 20204 20205 28159
intro 28160
intro 28161
gen 28162
gen 28163
mp 190 28153 28164
intro 28165
nz 1
law 28167
+ 5 193
= 28169 10090
+ 1 6
= 28171 7114
imp 28172 2086
= 16070 13
= 168 5
imp 28174 28175
all 28176
spec 46 193 2660
spec 28177 0 28178
spec 28173 5 28179
+ 17 6
= 28181 1
= 1 10092
refl 10090
law 28184
subst 28183 10090 5 10096 28185
subst 24253 5 10090 28186 2660
+ 17 8381
= 28188 1
+ 17 219
= 28190 24262
spec 22066 51 22067
spec 28191 1 28192
subst 28189 23211 24250 24260 28193
= 28181 25
refl 28169
law 28196
subst 28195 193 219 12517 28197
subst 28182 23210 24250 28194 28198
subst 28182 24250 7 24272 28199
subst 28182 7 10090 28187 28200
mp 28170 28180 28201
mp 28121 28168 28202
mp 89 2660 28203
intro 28204
gen 28205
mp 179 2660 28206
intro 28207
dne 28208
intro 28209
gen 28210
mp 182 28166 28211
intro 28212
spec 26890 1 2660
= 10189 193
= 1 135
refl 25
law 28217
subst 28216 25 5 2660 28218
subst 331 5 25 28219 7164
= 10189 1
+ 51 42
s 25
= 1 10190
= 10190 1
+ 42 51
+ 5 112
+ 28227 51
= 28228 1
+ 1 10057
spec 23212 17 23214
+ 1 10087
+ 5 6206
= 28233 8
refl 28232
law 28235
subst 28234 10087 10057 17016 28236
+ 28227 1
= 28238 22064
spec 22 17 21784
spec 28239 51 28240
subst 28229 28232 28230 28237 28241
subst 28229 28230 28222 28231 28242
s 42
= 1 28228
+ 42 0
s 28246
+ 28227 0
s 28248
= 28249 193
add0 42
law 28251
refl 28247
law 28253
subst 28250 28246 42 28252 28254
addS 42 0
law 28256
subst 28229 28247 28244 28255 28257
refl 28226
law 28259
subst 28245 28226 28244 28258 28260
= 10190 193
spec 10062 1 10063
refl 28223
law 28264
subst 28262 25 42 28263 28265
subst 28225 28244 28226 28261 28266
subst 28225 28226 28222 28243 28267
subst 28224 28223 28222 28268 28265
+ 6203 5
= 28270 1
+ 51 135
= 28272 219
refl 24262
law 28274
subst 28273 25 42 28263 28275
= 28014 17042
spec 23719 17 23720
spec 28277 1 28278
subst 28271 24262 28222 28276 28279
= 10189 13
refl 169
law 28282
subst 28281 168 10057 17029 28283
subst 28221 24261 28222 28280 28284
subst 28221 28222 28223 28269 28285
subst 28215 25 5 28220 28286
mp 170 28214 28287
intro 28288
mp 26892 2660 28289
intro 28290
gen 28291
mp 107 2660 28292
intro 28293
dne 28294
intro 28295
gen 28296
gen 28297
mp 176 28213 28298
intro 28299
spec 130 1 2660
+ 113 5
= 28302 18
= 17062 113
= 10023 112
imp 28304 28305
= 19688 8
= 19687 5
imp 28307 28308
all 28309
spec 40 113 2660
spec 28310 17 28311
spec 28306 5 28312
+ 10023 17
= 28314 1
+ 1 28227
+ 133 5
= 1 28317
= 28317 1
+ 16985 5
= 28320 1
+ 5 10061
spec 32 112 22082
+ 17 10023
= 28324 25
refl 22064
law 28326
subst 28325 113 10061 27998 28327
+ 16985 1
+ 17 128
= 28329 28330
spec 21748 112 21749
spec 28331 1 28332
subst 28321 22064 28322 28328 28333
subst 28321 28322 28316 28323 28334
= 28317 13
spec 6208 5 6209
refl 159
law 28338
subst 28336 135 28227 28337 28339
subst 28319 28238 28316 28335 28340
subst 28318 159 28316 28341 28339
+ 10061 5
+ 5 127
+ 28344 17
= 28345 1
+ 1 135
+ 5 133
= 28348 8
refl 28347
law 28350
subst 28349 135 28227 28337 28351
+ 28344 1
= 28353 17045
spec 22 112 21784
spec 28354 5 28355
subst 28346 28347 28316 28352 28356
= 28314 42
refl 28302
law 28359
subst 28358 113 10061 27998 28360
subst 28315 28343 28316 28357 28361
subst 28315 28316 159 28342 28362
subst 28315 159 18 2660 28363
mp 28303 28313 28364
mp 114 28301 28365
intro 28366
mp 132 2660 28367
intro 28368
gen 28369
mp 162 2660 28370
intro 28371
dne 28372
intro 28373
gen 28374
gen 28375
gen 28376
mp 167 28300 28377
intro 28378
= 9735 146
imp 28380 89
all 28381
imp 28382 89
= 26639 1289
imp 28384 89
all 28385
imp 28386 89
+ 1921 7955
+ 1289 28388
= 28389 146
spec 28385 28388 2660
+ 16383 64
+ 15535 28392
= 28393 1209
= 1 21642
refl 717
law 28396
subst 28395 717 127 2660 28397
subst 5965 127 717 28398 8933
* 21642 5
+ 16383 28400
+ 15535 28401
* 21642 1
= 28402 28403
= 1 10023
refl 113
law 28406
subst 28405 113 17 2660 28407
subst 311 17 113 28408 17476
= 28402 1
+ 1921 1009
+ 10417 28411
+ 64 28412
* 717 113
* 21642 10023
= 1 28415
= 28415 1
+ 5 359
* 28418 10061
+ 17 750
* 28420 28344
= 28421 1
+ 64 1921
+ 10417 1009
+ 28423 28424
+ 2139 16383
+ 1088 18605
+ 28426 28427
= 28428 1
+ 1921 28424
+ 64 28430
+ 16383 28427
+ 2139 28432
= 28433 9958
+ 16383 10400
+ 1088 16455
= 28435 28436
spec 24681 10417 24682
spec 28437 1009 28438
refl 28431
law 28440
subst 28434 28430 28412 28439 28441
+ 28426 1
+ 2139 16455
= 28443 28444
spec 22560 1921 22561
spec 28445 28424 28446
subst 28429 28431 28413 28442 28447
* 5 10061
* 359 10061
+ 28449 28450
* 17 28344
* 750 28344
+ 28452 28453
= 28454 1
+ 28423 28450
+ 28426 28453
= 28457 28443
= 28453 1
+ 10861 1289
+ 15574 15535
= 28461 1
+ 10417 1289
+ 1088 15535
= 28464 10400
spec 16074 112 16075
refl 28463
law 28467
subst 28465 1289 1009 28466 28468
+ 1 15535
= 28461 28470
refl 28460
law 28472
subst 28471 10861 10417 16076 28473
subst 28462 28463 28424 28469 28474
spec 16449 112 16450
subst 28459 28460 28424 28475 28476
refl 28456
law 28478
subst 28458 28450 28424 28477 28479
+ 1 28453
= 28454 28481
= 28452 1
+ 59 1921
+ 69 16383
= 28485 16384
refl 28484
law 28487
subst 28486 59 64 23759 28488
spec 21851 1 21852
spec 72 112 28490
subst 28483 28484 28423 28489 28491
refl 28451
law 28493
subst 28482 28449 28423 28492 28494
subst 28455 28456 28425 28480 28495
* 28420 1
+ 70 16072
= 28497 28498
* 135 1
+ 313 59
= 28500 28501
all 28502
spec 80 5 2660
spec 28503 359 28504
spec 28499 10061 28505
subst 28422 28451 28425 28496 28506
subst 28422 28425 28413 28448 28507
* 28418 113
* 28420 10023
= 28510 28497
refl 28509
law 28512
subst 28511 113 10061 27998 28513
* 1 10023
= 28415 28515
spec 16242 5 16243
refl 28414
law 28518
subst 28516 717 28418 28517 28519
subst 28417 28509 28419 28514 28520
subst 28417 28419 28413 28508 28521
subst 28416 28414 28413 28522 28519
+ 10417 1921
+ 64 28524
+ 1009 28525
+ 1088 16383
+ 2139 28527
+ 18605 28528
= 28529 1
+ 1009 28524
+ 64 28531
+ 18605 28527
+ 2139 28533
= 28534 9958
= 28533 1
+ 1009 1921
+ 10417 28537
+ 18605 16383
+ 1088 28539
= 28540 10400
+ 18605 1
+ 1 18605
= 28542 28543
spec 15 1009 2660
spec 28544 1921 28545
refl 28538
law 28547
subst 28541 28537 28411 28546 28548
+ 18605 10400
+ 1088 28542
= 28550 28551
+ 18632 8
+ 18632 1
+ 5 28554
= 28553 28555
all 28556
spec 34 1009 2660
spec 28557 10417 28558
spec 28552 1921 28559
subst 28536 28538 28412 28549 28560
refl 28532
law 28562
subst 28535 28531 28412 28561 28563
+ 18605 9958
+ 2139 28542
= 28565 28566
spec 28557 64 28558
spec 28567 28524 28568
subst 28530 28532 28413 28564 28569
* 717 1
+ 1921 28571
+ 1009 28572
+ 18605 28401
= 28574 28542
= 28401 1
+ 64 10417
+ 1921 28577
+ 2139 1088
+ 16383 28579
= 28580 1
+ 1921 10417
+ 64 28582
+ 16383 1088
+ 2139 28584
= 28585 9958
spec 24520 10417 24521
refl 28583
law 28588
subst 28586 28582 28524 28587 28589
+ 16383 9958
= 28591 28444
spec 24681 64 24682
spec 28592 10417 28593
subst 28581 28583 28525 28590 28594
= 28401 16455
= 28400 1
* 28418 1
* 28420 5
= 28599 1
+ 59 10861
+ 69 15574
= 28602 1
+ 64 10861
+ 2139 15574
= 28605 9958
refl 28604
law 28607
subst 28606 10861 10417 16076 28608
= 28602 16255
refl 28601
law 28611
subst 28610 59 64 23759 28612
subst 28603 28604 28577 28609 28613
spec 28499 1 28505
subst 28600 28601 28577 28614 28615
= 28400 64
refl 28571
law 28618
subst 28617 717 28418 28517 28619
subst 28597 28598 28577 28616 28620
refl 28572
law 28622
subst 28596 28571 28577 28621 28623
subst 28576 28578 28525 28595 28624
refl 28573
law 28626
subst 28575 28572 28525 28625 28627
+ 1 28401
= 28402 28629
+ 1289 28572
refl 28631
law 28632
subst 28630 1289 1009 28466 28633
subst 28410 28573 28526 28628 28634
subst 28410 28526 28413 28570 28635
subst 28410 28413 28414 28523 28636
subst 28404 113 17 28409 28637
subst 28394 717 127 28399 28638
mp 28390 28391 28639
intro 28640
mp 28387 2660 28641
intro 28642
gen 28643
mp 116 2660 28644
intro 28645
dne 28646
mp 28383 2660 28647
intro 28648
gen 28649
mp 131 2660 28650
intro 28651
dne 28652
intro 28653
intro 28654
gen 28655
gen 28656
gen 28657
gen 28658
mp 158 28379 28659
intro 28660
+ 10158 1
= 28662 133
imp 28663 89
all 28664
imp 28665 89
+ 1292 1
= 28667 10158
imp 28668 89
all 28669
imp 28670 89
+ 10158 8
= 28672 133
spec 28669 8 2660
+ 1292 18
= 28675 10061
+ 21642 1
= 28675 28677
= 28675 1
+ 5 17036
+ 1 28680
+ 717 113
+ 21642 10023
= 1 28683
= 28683 1
+ 28418 10061
+ 28420 28344
= 28687 1
+ 1 17036
+ 5 28689
spec 32 17036 22082
+ 359 10061
+ 5 28692
+ 750 28344
+ 17 28694
= 28695 25
= 28694 1
+ 1 10158
+ 5 1292
= 28699 8
spec 16242 112 16243
refl 28698
law 28702
subst 28700 10158 17036 28701 28703
+ 757 8
+ 5 9041
= 28705 28706
all 28707
spec 34 359 2660
spec 28708 1 28709
spec 17008 112 28710
subst 28697 28698 28689 28704 28711
refl 28693
law 28713
subst 28696 28692 28689 28712 28714
+ 28420 1
+ 17 8861
= 28716 28717
spec 21748 359 21749
spec 28718 10061 28719
subst 28688 28693 28690 28715 28720
subst 28688 28690 28681 28691 28721
+ 28418 113
+ 28420 10023
= 28724 28716
refl 28723
law 28726
subst 28725 113 10061 27998 28727
+ 1 10023
= 28683 28729
refl 28682
law 28731
subst 28730 717 28418 28517 28732
subst 28685 28723 28686 28728 28733
subst 28685 28686 28681 28722 28734
subst 28684 28682 28681 28735 28732
+ 17036 13
+ 127 750
+ 28738 21793
= 28739 1
+ 1 28418
+ 112 28741
+ 5 28420
+ 127 28743
= 28744 1
+ 112 28418
+ 1 28746
+ 127 28420
+ 5 28748
= 28749 8
+ 127 25
= 28751 28330
spec 22222 5 22223
spec 28752 359 28753
refl 28747
law 28755
subst 28750 28746 28680 28754 28756
spec 17046 28418 22230
subst 28745 28747 28681 28757 28758
+ 359 13
+ 112 28760
+ 750 21793
+ 127 28762
= 28763 128
= 28762 1
+ 1 717
+ 5 21642
= 28767 8
refl 28766
law 28769
subst 28768 717 28418 28517 28770
spec 17008 5 28710
subst 28765 28766 28741 28771 28772
refl 28761
law 28774
subst 28764 28760 28741 28773 28775
+ 28738 1
+ 127 8861
= 28777 28778
+ 717 1
= 28780 22219
all 28781
spec 23 112 2660
spec 28782 359 28783
spec 28779 13 28784
subst 28740 28761 28742 28776 28785
subst 28740 28742 28681 28759 28786
+ 17036 8
+ 28738 18
= 28789 28777
refl 28788
law 28791
subst 28790 8 13 22025 28792
+ 1 18
= 28675 28794
refl 28672
law 28796
subst 28795 10158 17036 28701 28797
subst 28679 28788 28737 28793 28798
subst 28679 28737 28681 28787 28799
subst 28679 28681 28682 28736 28800
subst 28678 113 17 28409 28801
subst 28676 717 127 28399 28802
mp 28673 28674 28803
intro 28804
mp 28671 2660 28805
intro 28806
gen 28807
mp 116 2660 28808
intro 28809
dne 28810
mp 28666 2660 28811
intro 28812
gen 28813
mp 131 2660 28814
intro 28815
dne 28816
intro 28817
intro 28818
gen 28819
gen 28820
gen 28821
gen 28822
mp 145 28661 28823
intro 28824
= 17044 17
spec 26107 8 2660
+ 359 18
= 28828 1
= 28828 13
= 1 19687
subst 28831 10023 112 2660 19813
subst 5950 112 10023 28832 6358
+ 1 28344
+ 19687 5
= 1 28835
= 28835 1
+ 19977 5
= 28838 1
+ 5 6207
spec 32 127 22082
+ 17 717
= 28842 25
spec 16997 1 16998
refl 17045
law 28845
subst 28843 128 6207 28844 28846
+ 19977 1
+ 17 2244
= 28848 28849
spec 21748 127 21749
spec 28850 1 28851
subst 28839 17045 28840 28847 28852
subst 28839 28840 28834 28841 28853
= 28835 13
spec 16997 5 16998
refl 17062
law 28857
subst 28855 10023 28344 28856 28858
subst 28837 28353 28834 28854 28859
subst 28836 17062 28834 28860 28858
+ 127 13
+ 359 21793
= 28863 1
+ 5 19687
= 28865 8
refl 28729
law 28867
subst 28866 10023 28344 28856 28868
spec 17009 1 17010
spec 22221 5 28870
subst 28864 28729 28834 28869 28871
= 28828 2244
refl 17044
law 28874
subst 28873 8 13 22025 28875
subst 28829 28862 28834 28872 28876
subst 28829 28834 17062 28861 28877
subst 28830 10023 112 28833 28878
subst 28829 113 17 28409 28879
mp 28826 28827 28880
intro 28881
mp 26109 2660 28882
intro 28883
gen 28884
mp 116 2660 28885
intro 28886
dne 28887
mp 9478 2660 28888
intro 28889
gen 28890
mp 116 2660 28891
intro 28892
dne 28893
intro 28894
intro 28895
gen 28896
gen 28897
gen 28898
mp 126 28825 28899
intro 28900
= 10090 1
spec 106 0 2660
= 10092 1
subst 28904 5 1 2660 10096
mp 28902 28903 28905
intro 28906
intro 28907
gen 28908
gen 28909
mp 111 28901 28910
intro 28911
= 11433 193
spec 100 51 2660
= 1 6
subst 28915 193 219 12517 28145
subst 12495 219 193 28916 12493
mp 28913 28914 28917
intro 28918
gen 28919
mp 103 28912 28920
intro 28921
spec 95 1 2660
mp 3 28923 26760
intro 28924
gen 28925
mp 98 28922 28926
intro 28927
= 7114 1
spec 90 0 2660
mp 28929 28930 12499
intro 28931
gen 28932
mp 93 28928 28933
intro 28934
* 69 193
* 5 193
* 17 28937
= 28936 28938
imp 84 28939
all 28940
* 59 0
* 5 11439
= 28942 28943
ind 84
* 69 0
= 28946 1
= 7833 70
= 1 7882
mul0 1
law 28950
refl 11439
law 28952
subst 28949 11439 0 28951 28953
refl 7882
law 28955
subst 28948 0 11439 28954 28956
= 1 7833
subst 28958 7882 0 7897 28956
subst 2531 7882 28943 28957 28959
mul0 59
law 28961
subst 28947 0 28943 28960 28962
mp 28944 28945 28963
* 279 6
= 28965 1
+ 82 69
* 279 5
+ 28968 279
= 28969 1
+ 83 69
+ 24930 279
= 28972 1
+ 59 5
* 17 28974
+ 69 17
* 112 28976
= 28977 313
= 1 2363
mulS 5 1
law 28980
refl 28937
law 28982
subst 28979 28937 28974 28981 28983
refl 28975
law 28985
subst 28978 28974 28937 28984 28986
= 1 28977
* 112 254
+ 24930 313
= 28989 28990
spec 8332 59 8333
spec 28991 5 28992
subst 28988 28975 28971 28993 28986
subst 28973 28975 28938 28987 28994
= 28969 10072
refl 28967
law 28997
subst 28996 82 83 2660 28998
subst 28970 28971 28938 28995 28999
mulS 69 1
law 29001
subst 28966 28967 28938 29000 29002
intro 29003
gen 29004
mp 28941 28964 29005
gen 29006
gen 29007
mp 87 28935 29008
intro 29009
* 10030 5
= 29011 1
* 1 18
* 5 10030
= 29014 1
+ 12481 64
+ 1921 2139
= 29017 1
+ 70 64
+ 148 2139
= 29020 1070
spec 66 1 2660
spec 65 5 29022
refl 29019
law 29024
subst 29021 64 59 29023 29025
= 29017 9948
spec 65 17 29022
refl 29016
law 29029
subst 29027 12481 70 29028 29030
subst 29018 29019 77 29026 29031
* 5 113
+ 1921 59
= 29033 29034
spec 73 17 21887
spec 29035 5 29036
subst 29015 29016 77 29032 29037
* 10030 1
* 1 10030
= 29039 29040
spec 66 18 2660
spec 29041 1 29042
subst 29012 29013 77 29038 29043
gen 29044
gen 29045
gen 29046
mp 81 29010 29047
intro 29048
* 17 28169
* 17 193
+ 69 29051
= 29050 29052
imp 72 29053
all 29054
* 5 7114
+ 59 7882
= 29056 29057
ind 72
* 17 10090
= 29060 1
= 69 1
+ 59 0
+ 69 0
= 29064 254
refl 29063
law 29066
subst 29065 0 7882 28959 29067
= 1 29064
add0 59
law 29070
subst 29069 29063 59 29071 29067
subst 29062 29063 29057 29068 29072
= 29060 70
refl 29056
law 29075
subst 29074 7114 1 12499 29076
subst 29061 59 29057 29073 29077
mp 29058 29059 29078
* 112 28181
= 29080 1
* 17 9
s 18
* 112 29083
= 29084 1
+ 68 17
* 112 18
+ 29087 112
= 29088 1
+ 71 17
+ 279 148
+ 29091 112
= 29092 1
+ 70 17
+ 69 29094
+ 148 112
+ 279 29096
= 29097 280
* 112 6
= 1 29099
mulS 17 1
law 29101
refl 29051
law 29103
subst 29100 29051 29094 29102 29104
refl 29095
law 29106
subst 29098 29094 29051 29105 29107
+ 29091 1
+ 279 1070
= 29109 29110
+ 18168 1
+ 385 8
= 29112 29113
all 29114
spec 23 69 2660
spec 29115 70 29116
spec 29111 17 29117
subst 29093 29095 29052 29108 29118
= 29088 10061
refl 29086
law 29121
subst 29120 68 71 2660 29122
subst 29089 29090 29052 29119 29123
mulS 17 8
law 29125
subst 29085 29086 29052 29124 29126
= 29080 313
addS 5 1
law 29129
refl 29050
law 29131
subst 29128 28169 9 29130 29132
subst 29081 29082 29052 29127 29133
intro 29134
gen 29135
mp 29055 29079 29136
gen 29137
gen 29138
mp 75 29049 29139
intro 29140
= 28937 25780
imp 65 29142
all 29143
= 11439 48
ind 65
= 7882 1
= 1 26762
spec 49 1 2660
refl 48
law 29150
subst 29148 48 0 29149 29151
subst 29147 0 48 29152 28951
mp 29145 29146 29153
= 2363 1
= 28976 1
+ 64 5
* 6 17
= 1 29158
spec 62 1 2660
spec 61 5 29160
refl 25780
law 29162
subst 29159 25780 29157 29161 29163
= 28976 42
refl 28974
law 29166
subst 29165 59 64 2660 29167
subst 29156 29157 25780 29164 29168
subst 29155 28974 25780 29169 28981
intro 29170
gen 29171
mp 29144 29154 29172
gen 29173
mp 67 29141 29174
intro 29175
* 6 193
+ 28937 193
= 29177 29178
imp 61 29179
all 29180
+ 11439 0
= 27710 29182
ind 61
= 27714 1
= 1 7883
add0 11439
law 29187
refl 29182
law 29189
subst 29186 29182 11439 29188 29190
subst 2531 11439 29182 29191 28954
subst 29185 0 29182 29192 27718
mp 29183 29184 29193
* 168 6
= 29195 1
+ 24485 168
= 29197 1
+ 60 6
+ 69 5
+ 29200 168
= 29201 1
+ 60 5
s 29203
+ 29200 17
s 29205
= 29206 1
+ 28974 1
s 29208
+ 28976 5
s 29210
= 29211 1
+ 28974 193
+ 28976 6
= 29214 28171
refl 29213
law 29216
subst 29215 28974 28937 28984 29217
= 1 29214
addS 28974 1
law 29220
subst 29219 29213 29209 29221 29217
subst 29212 29213 29178 29218 29222
= 29206 193
+ 29200 1
+ 254 5
= 29225 29226
+ 687 1
+ 280 5
= 29228 29229
all 29230
spec 29 59 2660
spec 29231 1 29232
spec 29227 5 29233
refl 29204
law 29235
subst 29224 29203 29208 29234 29236
subst 29207 29209 29178 29223 29237
addS 60 5
law 29239
subst 29202 29204 29178 29238 29240
= 29197 16070
subst 29242 58 60 2660 27835
subst 29198 29199 29178 29241 29243
mulS 6 1
law 29245
subst 29196 27833 29178 29244 29246
intro 29247
gen 29248
mp 29181 29194 29249
gen 29250
mp 63 29176 29251
intro 29252
* 51 193
= 29254 193
imp 56 29255
all 29256
* 51 0
= 29258 0
ind 56
mul0 51
law 29261
mp 29259 29260 29262
* 51 6
= 29264 1
+ 55 51
+ 452 51
= 29267 1
+ 55 0
s 29269
+ 452 0
s 29271
= 29272 1
subst 12509 55 1 2660 12512
= 29272 193
add0 55
law 29276
refl 29270
law 29278
subst 29275 29269 55 29277 29279
subst 29273 12482 193 29274 29280
addS 55 0
law 29282
subst 29268 29270 193 29281 29283
mulS 51 1
law 29285
subst 29265 29266 193 29284 29286
intro 29287
gen 29288
mp 29257 29263 29289
mp 57 29253 29290
intro 29291
= 21835 1
+ 11439 1
+ 7882 5
= 29295 1
= 29295 13
refl 29294
law 29298
subst 29297 11439 0 28951 29299
subst 29296 2 1 26760 29300
mulS 1 0
law 29302
subst 29293 29294 1 29301 29303
gen 29304
mp 54 29292 29305
intro 29306
* 0 193
= 29308 0
imp 49 29309
all 29310
* 0 0
= 29312 0
ind 49
mul0 0
law 29315
mp 29313 29314 29316
* 0 6
= 29318 1
+ 48 0
+ 26762 0
= 29321 1
add0 48
law 29323
subst 29322 48 0 2660 29324
mulS 0 1
law 29326
subst 29319 29320 0 29325 29327
intro 29328
gen 29329
mp 29311 29317 29330
mp 50 29307 29331
intro 29332
= 113 25
imp 29334 5949
= 128 8
imp 29336 2704
all 29337
spec 40 17 2660
spec 29338 5 29339
spec 29335 1 29340
= 135 1
= 28227 1
spec 14 5 12492
subst 29343 13 8 29344 2660
subst 29342 42 8 29345 28263
mp 36 29341 29346
intro 29347
gen 29348
gen 29349
gen 29350
mp 47 29333 29351
intro 29352
+ 17 193
= 29354 28169
imp 29355 37
imp 38 29356
all 29357
= 10090 7114
imp 29359 104
ind 38
subst 28904 7114 1 12499 2660
subst 402 10090 1 29362 28186
intro 29363
mp 29360 29361 29364
= 28223 9
inj 25 8
law 29367
+ 112 6
= 29369 1
subst 29370 28169 9 29130 2660
= 1 29369
addS 17 1
law 29373
refl 29354
law 29375
subst 29372 29354 28223 29374 29376
subst 28225 29354 9 29371 29377
mp 29366 29368 29378
mp 36 2660 29379
intro 29380
intro 29381
gen 29382
mp 29358 29365 29383
gen 29384
gen 29385
mp 41 29353 29386
intro 29387
+ 112 18
= 29389 1
+ 10030 5
= 29391 1
+ 21793 1
+ 17 112
+ 29394 1
= 29395 22480
spec 21748 17 21749
spec 29396 1 29397
= 29391 13
spec 10062 5 10063
refl 19
law 29401
subst 29399 18 21793 29400 29402
subst 29392 29393 31 29398 29403
= 1 29391
+ 10030 1
= 29406 22479
spec 17064 5 17065
spec 29407 1 29408
subst 29405 19 20 29409 29402
subst 29390 19 31 29404 29410
gen 29411
gen 29412
gen 29413
mp 35 29388 29414
intro 29415
+ 17 13
+ 135 17
= 1 29418
spec 17064 1 17065
spec 21747 5 29420
refl 26
law 29422
subst 29419 26 29417 29421 29423
= 29389 113
refl 20
law 29426
subst 29425 8 13 22025 29427
subst 29390 29417 26 29424 29428
subst 29392 20 26 29429 29409
gen 29430
gen 29431
gen 29432
mp 30 29416 29433
intro 29434
+ 18 193
+ 17 28169
= 29436 29437
imp 21 29438
all 29439
+ 8 0
+ 5 7114
= 29441 29442
ind 21
+ 18 0
= 29445 1
= 18 25
= 1 10090
refl 7114
law 29449
subst 29448 7114 1 12499 29450
refl 8
law 29452
subst 29447 1 7114 29451 29453
add0 8
law 29455
subst 29446 8 29442 29454 29456
mp 29443 29444 29457
+ 10030 6
= 29459 1
s 19
s 29391
= 29462 1
s 20
s 29389
= 29465 1
+ 17 9
+ 112 29083
= 29468 113
= 1 28181
subst 29470 28169 9 29130 28197
refl 29467
law 29472
subst 29469 9 28169 29471 29473
= 1 29468
addS 17 8
law 29476
subst 29475 29467 29464 29477 29473
subst 29466 29467 29437 29474 29478
= 29462 193
refl 29461
law 29481
subst 29480 19 20 2660 29482
subst 29463 29464 29437 29479 29483
addS 18 1
law 29485
subst 29460 29461 29437 29484 29486
intro 29487
gen 29488
mp 29440 29458 29489
gen 29490
gen 29491
mp 24 29435 29492
intro 29493
= 28169 24245
imp 14 29495
all 29496
= 7114 2
ind 14
+ 0 5
= 1 29500
refl 2
law 29502
subst 29501 2 1 26760 29503
subst 28902 1 2 29504 12499
mp 29498 29499 29505
= 29083 1
s 13
= 1 24248
spec 11 1 2660
spec 10 5 29510
subst 29509 24245 29508 29511 24278
= 29083 193
refl 9
law 29514
subst 29513 8 13 2660 29515
subst 29507 29508 24245 29512 29516
subst 28182 9 24245 29517 29130
intro 29518
gen 29519
mp 29497 29506 29520
gen 29521
mp 16 29494 29522
intro 29523
+ 6 193
s 28169
= 29525 29526
imp 10 29527
all 29528
+ 193 0
= 29530 12496
ind 10
+ 6 0
= 29533 1
subst 28123 1 7114 29451 28145
add0 193
law 29536
subst 29534 193 12496 29535 29537
mp 29531 29532 29538
+ 168 6
= 29540 1
s 7
s 24251
= 29543 1
s 9
s 29083
= 29546 193
refl 29545
law 29548
subst 29547 9 28169 29471 29549
= 29543 193
refl 29542
law 29552
subst 29551 7 9 2660 29553
subst 29544 29545 29526 29550 29554
addS 6 1
law 29556
subst 29541 29542 29526 29555 29557
intro 29558
gen 29559
mp 29529 29539 29560
gen 29561
mp 12 29524 29562
intro 29563
+ 0 193
= 29565 193
imp 3 29566
all 29567
= 7892 0
ind 3
mp 29569 29570 7894
+ 0 6
= 29572 1
s 2
s 29500
= 29575 193
refl 29574
law 29577
subst 29576 2 1 2660 29578
addS 0 1
law 29580
subst 29573 29574 193 29579 29581
intro 29582
gen 29583
mp 29568 29571 29584
mp 4 29564 29585"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 1 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((n1 = n2) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = (n1 * n14))) → (((((n11 = 0) → (n15 = (n2 * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = (n1 * n14))) → (((((n11 = 0) → (n15 = (n2 * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n6 = n7)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((n1 = n2) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n4))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n5))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = (n1 * n14))) ∧ (((n11 = 0) → (n15 = (n2 * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))))))))))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n5))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n4))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = (n1 * n14))) ∧ (((n11 = 0) → (n15 = (n2 * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))))))))))))))))))))))) → (n6 = n7)))))))))))) :=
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
