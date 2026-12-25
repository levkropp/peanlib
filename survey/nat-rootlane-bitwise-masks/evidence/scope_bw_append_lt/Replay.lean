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
v n10
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n6
s 72
+ 73 3
v n8
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n9
= 24 104
imp 105 9
all 106
imp 107 9
imp 108 68
all 109
all 110
v n5
s 112
+ 113 3
v n7
s 115
* 116 5
s 117
= 114 118
imp 119 9
all 120
imp 121 9
* 3 118
+ 123 112
= 13 124
imp 125 9
all 126
imp 127 9
imp 128 9
imp 122 129
imp 130 9
imp 131 9
imp 111 132
imp 133 9
imp 134 9
imp 22 135
imp 136 9
imp 137 9
all 138
imp 139 9
imp 140 9
all 141
imp 142 9
+ 25 104
= 24 144
imp 145 9
all 146
imp 147 9
imp 148 68
all 149
all 150
s 39
+ 152 3
+ 75 115
s 154
* 155 5
s 156
= 153 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 39
= 13 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 151 171
imp 172 9
imp 173 9
imp 22 174
imp 175 9
imp 176 9
all 177
imp 178 9
imp 179 9
all 180
imp 181 9
+ 76 3
= 183 39
imp 184 9
all 185
imp 186 9
+ 116 3
= 188 32
imp 189 9
all 190
imp 191 9
v n12
= 24 193
imp 194 9
all 195
imp 196 9
imp 197 68
all 198
all 199
s 104
+ 201 3
s 25
* 203 5
s 204
= 202 205
imp 206 9
all 207
imp 208 9
* 3 205
+ 210 104
= 13 211
imp 212 9
all 213
imp 214 9
imp 215 9
imp 209 216
imp 217 9
imp 218 9
imp 200 219
imp 220 9
imp 221 9
imp 22 222
imp 223 9
imp 224 9
all 225
imp 226 9
imp 227 9
all 228
imp 229 9
= 72 0
= 112 0
imp 231 232
+ 1 3
= 234 115
imp 235 9
all 236
imp 237 9
= 31 75
imp 239 9
all 240
imp 241 9
* 115 72
+ 243 3
v n15
* 245 193
= 244 246
imp 247 9
imp 242 248
imp 249 9
imp 250 9
all 251
imp 252 9
imp 238 253
imp 254 9
imp 233 255
imp 256 9
= 39 0
imp 231 258
* 115 112
+ 260 3
v n16
= 261 262
imp 263 9
imp 242 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 238 269
imp 270 9
imp 259 271
imp 272 9
= 32 0
imp 231 274
* 115 39
+ 276 3
= 277 104
imp 278 9
imp 242 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 238 284
imp 285 9
imp 275 286
imp 287 9
= 2 0
= 13 112
imp 289 290
= 234 2
imp 292 9
all 293
imp 294 9
s 32
+ 296 3
= 297 2
imp 298 9
all 299
imp 300 9
* 2 3
+ 302 32
= 303 72
imp 304 9
all 305
imp 306 9
imp 307 9
imp 301 308
imp 309 9
imp 295 310
imp 311 9
imp 291 312
imp 313 9
= 5 39
imp 289 315
= 24 2
imp 317 9
all 318
imp 319 9
+ 302 13
= 321 112
imp 322 9
all 323
imp 324 9
imp 325 9
imp 320 326
imp 327 9
imp 295 328
imp 329 9
imp 316 330
imp 331 9
= 3 32
imp 289 333
= 31 2
imp 335 9
all 336
imp 337 9
+ 302 5
= 339 39
imp 340 9
all 341
imp 342 9
imp 343 9
imp 338 344
imp 345 9
imp 295 346
imp 347 9
imp 334 348
imp 349 9
= 3 6
imp 232 351
* 1 13
= 3 353
imp 258 354
imp 232 9
imp 258 9
= 13 0
= 5 0
= 3 0
imp 359 360
imp 358 361
imp 357 362
imp 356 363
= 5 1
= 3 1
imp 365 366
imp 358 367
imp 357 368
imp 356 369
= 13 1
imp 359 366
imp 371 372
imp 357 373
imp 356 374
imp 371 367
imp 357 376
imp 356 377
imp 378 9
imp 375 379
imp 380 9
imp 381 9
imp 370 382
imp 383 9
imp 384 9
imp 364 385
imp 386 9
imp 387 9
imp 355 388
imp 389 9
imp 390 9
imp 352 391
imp 392 9
imp 350 393
imp 332 394
imp 314 395
imp 288 396
imp 273 397
imp 257 398
imp 230 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
= 31 13
imp 409 9
all 410
imp 411 9
imp 408 412
imp 192 413
imp 187 414
imp 182 415
imp 143 416
imp 103 417
all 418
all 419
all 420
all 421
all 422
all 423
all 424
all 425"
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
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
* 51 5
s 229
= 228 230
imp 231 89
all 232
imp 233 89
* 1 230
+ 235 51
= 17 236
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
= 169 0
imp 244 89
all 245
imp 246 89
* 168 112
s 248
= 7 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 5
= 127 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
v n5
* 5 263
s 264
+ 265 1
s 168
* 267 112
s 268
= 266 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 264
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
imp 262 282
imp 247 283
all 284
all 285
imp 243 89
imp 286 287
imp 288 89
imp 289 89
imp 243 290
imp 291 89
imp 292 89
all 293
imp 294 89
imp 295 89
all 296
imp 297 89
all 298
= 25 51
imp 300 89
all 301
imp 302 89
= 0 0
imp 303 304
imp 191 304
= 228 17
imp 307 89
all 308
imp 309 89
+ 51 1
= 311 5
imp 312 89
all 313
imp 314 89
v n7
* 5 316
s 317
+ 318 1
= 319 269
imp 320 89
all 321
imp 322 89
+ 274 317
= 127 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 323 329
imp 330 89
imp 262 331
imp 247 332
all 333
all 334
s 112
+ 336 1
= 337 230
imp 338 89
all 339
imp 340 89
+ 235 112
= 17 342
imp 343 89
all 344
imp 345 89
imp 346 89
imp 341 347
imp 348 89
imp 349 89
imp 335 350
imp 351 89
imp 352 89
imp 243 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
* 5 112
= 169 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 204 367
imp 368 89
imp 369 89
imp 361 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 315 375
imp 310 376
imp 377 89
imp 306 378
imp 379 89
imp 380 89
imp 305 381
imp 382 89
imp 219 383
all 384
all 385
= 228 112
imp 387 89
all 388
imp 389 89
= 311 17
imp 391 89
all 392
imp 393 89
= 113 51
imp 395 89
all 396
imp 397 89
imp 398 191
= 5 0
imp 400 191
v n6
= 169 402
imp 403 89
all 404
imp 405 89
v n8
* 5 407
s 408
+ 409 1
= 410 269
imp 411 89
all 412
imp 413 89
+ 274 408
= 127 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 414 420
imp 421 89
imp 262 422
imp 406 423
all 424
all 425
s 127
* 427 5
s 428
= 337 429
imp 430 89
all 431
imp 432 89
* 1 429
+ 434 112
= 17 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
imp 426 443
imp 444 89
imp 445 89
imp 243 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
= 8 112
imp 455 89
all 456
imp 457 89
* 5 127
= 337 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
imp 466 89
imp 454 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 394 472
imp 390 473
imp 474 89
imp 401 475
imp 476 89
imp 477 89
imp 399 478
imp 479 89
imp 480 472
imp 394 481
imp 390 482
all 483
all 484
all 485
= 311 6
imp 487 89
all 488
imp 489 89
all 490
= 228 127
imp 492 89
all 493
imp 494 89
= 311 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 400
= 17 0
imp 505 400
= 169 316
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 269
imp 515 89
all 516
imp 517 89
+ 274 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 262 526
imp 510 527
all 528
all 529
s 263
* 531 5
s 532
= 337 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 243 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 427 1
= 563 264
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 463 584
imp 458 585
imp 454 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 428 112
= 598 263
* 427 1
+ 600 17
= 601 263
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 336
imp 612 89
all 613
imp 614 89
* 336 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 336
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 249 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 253 649
imp 650 89
imp 262 651
all 652
all 653
all 654
all 655
* 336 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 263 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 263 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 402
s 691
+ 692 1
= 693 269
imp 694 89
all 695
imp 696 89
+ 274 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 262 705
imp 247 706
all 707
all 708
imp 709 350
imp 710 89
imp 711 89
imp 243 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 262
all 737
all 738
all 739
all 740
imp 262 89
all 742
imp 743 89
all 744
all 745
all 746
s 402
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 332
all 753
all 754
s 427
* 756 5
s 757
= 337 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 243 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 423
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 243 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 311 69
imp 810 89
all 811
imp 812 89
imp 315 813
imp 394 814
all 815
all 816
imp 406 332
all 818
all 819
imp 820 443
imp 821 89
imp 822 89
imp 243 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 315
all 832
all 833
imp 315 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 394 847
imp 840 848
all 849
all 850
all 851
all 852
imp 398 400
imp 191 400
= 169 459
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 315 868
imp 390 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 390 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 315 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 458 908
imp 315 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 315 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 315 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 315 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 311 127
imp 942 89
all 943
imp 944 89
= 59 263
imp 946 89
all 947
imp 948 89
imp 562 949
imp 315 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 263
s 957
* 958 5
* 336 263
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 219 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 315 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 394 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 336
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 263 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 458 1055
imp 315 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 263
imp 1066 89
all 1067
imp 1068 89
* 168 402
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 316 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 458 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 262 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 315 1141
all 1142
all 1143
all 1144
all 1145
* 168 316
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 407 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 262
imp 406 1162
all 1163
all 1164
imp 1165 89
imp 442 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 407
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 263 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 263
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 243 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 228 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 311 168
imp 1256 89
all 1257
imp 1258 89
= 8 336
imp 1260 89
all 1261
imp 1262 89
s 336
+ 1264 1
= 1265 459
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 454 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 390 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 399 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 304
imp 304 304
= 311 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 311 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 303 383
all 1330
all 1331
imp 480 89
all 1333
imp 1334 89
all 1335
all 1336
imp 831 89
all 1338
imp 1339 89
all 1340
all 1341
+ 69 1
= 1343 112
imp 1344 89
imp 1000 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 315 1353
all 1354
all 1355
= 7 127
imp 1357 89
all 1358
imp 1359 89
+ 934 1
= 1361 127
imp 1362 89
imp 1360 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 499 1368
imp 1369 89
imp 506 1370
imp 1371 89
imp 1347 1372
all 1373
all 1374
all 1375
all 1376
imp 394 1350
imp 1378 89
imp 401 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
all 1384
all 1385
= 1 112
imp 505 1387
+ 882 5
= 1389 127
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1000 1394
imp 1395 89
imp 499 1396
imp 1397 89
imp 1388 1398
imp 1399 89
imp 1347 1400
all 1401
all 1402
all 1403
all 1404
= 1 17
imp 400 1406
+ 70 5
= 1408 112
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 219 1413
imp 1414 89
imp 394 1415
imp 1416 89
imp 1407 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
all 1422
all 1423
= 337 263
imp 1425 89
all 1426
imp 1427 89
* 127 112
+ 1429 17
= 1430 263
imp 1431 89
imp 1428 1432
imp 1433 89
= 7 263
imp 1435 89
all 1436
imp 1437 89
* 127 5
+ 1439 1
= 1440 263
imp 1441 89
imp 1438 1442
imp 1443 89
= 112 5
= 17 1
imp 1446 89
imp 1445 1447
imp 1448 89
imp 1444 1449
imp 1434 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
= 5 112
imp 505 1458
+ 882 17
= 1460 127
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1201 1465
imp 1466 89
imp 499 1467
imp 1468 89
imp 1459 1469
imp 1470 89
imp 1400 104
imp 1471 1472
all 1473
all 1474
all 1475
all 1476
= 1408 0
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 219 1482
imp 1483 89
imp 394 1484
imp 1485 89
imp 401 1486
imp 1487 89
imp 1488 191
all 1489
all 1490
= 407 0
= 227 0
= 17 127
imp 1493 1494
= 311 227
imp 1496 89
all 1497
imp 1498 89
= 337 227
imp 1500 89
all 1501
imp 1502 89
* 227 1
+ 1504 112
= 1505 263
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1499 1512
imp 1513 89
imp 1495 1514
imp 1515 89
imp 1493 1458
= 169 227
imp 1518 89
all 1519
imp 1520 89
+ 1504 17
= 1522 127
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 1499 1529
imp 1530 89
imp 1517 1531
imp 1532 89
= 127 0
* 316 5
= 1 1535
imp 1534 1536
= 112 0
* 402 17
= 1 1539
imp 1538 1540
imp 1534 89
imp 1538 89
= 1 407
imp 400 1544
imp 505 1545
imp 1543 1546
imp 1542 1547
= 5 51
= 1 316
imp 1549 1550
imp 505 1551
imp 1543 1552
imp 1542 1553
= 17 51
= 1 402
imp 400 1556
imp 1555 1557
imp 1543 1558
imp 1542 1559
= 1 263
imp 1549 1561
imp 1555 1562
imp 1543 1563
imp 1542 1564
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1554 1569
imp 1570 89
imp 1571 89
imp 1548 1572
imp 1573 89
imp 1574 89
imp 1541 1575
imp 1576 89
imp 1577 89
imp 1537 1578
imp 1579 89
imp 1563 89
imp 1558 1581
imp 1582 89
imp 1583 89
imp 1552 1584
imp 1585 89
imp 1586 89
imp 1546 1587
imp 1588 89
imp 1580 1589
imp 1533 1590
imp 1516 1591
imp 1492 1592
all 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
imp 505 191
+ 148 1
= 1604 127
imp 1605 89
imp 1360 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 499 1611
imp 1612 89
imp 1603 1613
imp 1614 89
imp 1615 104
imp 1372 1616
all 1617
all 1618
all 1619
all 1620
= 169 407
imp 1622 89
all 1623
imp 1624 89
* 5 227
s 1626
+ 1627 1
= 1628 269
imp 1629 89
all 1630
imp 1631 89
+ 274 1626
= 127 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 262 1640
imp 1625 1641
all 1642
all 1643
+ 531 1
* 748 5
s 1646
= 1645 1647
imp 1648 89
all 1649
imp 1650 89
* 1 1647
+ 1652 263
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1651 1658
imp 1659 89
imp 1660 89
imp 1644 1661
imp 1662 89
imp 1663 89
imp 243 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
= 1645 112
imp 1673 89
all 1674
imp 1675 89
= 1361 263
imp 1677 89
imp 1360 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 499 1683
imp 1684 89
imp 506 1685
imp 1686 89
= 1 5
imp 1493 1688
= 7 227
imp 1690 89
all 1691
imp 1692 89
+ 1504 5
= 1694 17
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1499 1701
imp 1702 89
imp 1689 1703
imp 1704 89
imp 1705 191
imp 1687 1706
imp 1676 1707
imp 1672 1708
all 1709
all 1710
all 1711
all 1712
all 1713
= 70 5
imp 1715 89
all 1716
imp 1717 89
imp 192 108
imp 1718 1719
all 1720
all 1721
= 563 533
imp 1723 89
all 1724
imp 1725 89
+ 538 127
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 1734 89
imp 786 1735
imp 1736 89
imp 1737 89
imp 243 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 797 104
imp 1746 1747
all 1748
all 1749
all 1750
all 1751
imp 406 527
all 1753
all 1754
imp 1755 443
imp 1756 89
imp 1757 89
imp 243 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
+ 407 402
= 169 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 527
all 1772
all 1773
* 263 112
s 1775
+ 1776 1
+ 402 127
s 1778
* 1779 5
s 1780
= 1777 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 1775
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 89
imp 1774 1795
imp 1796 89
imp 1797 89
imp 243 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1766 1806
all 1807
all 1808
imp 831 1809
all 1810
all 1811
all 1812
imp 1625 527
all 1814
all 1815
= 563 1647
imp 1817 89
all 1818
imp 1819 89
+ 1652 127
= 17 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 1828 89
imp 1816 1829
imp 1830 89
imp 1831 89
imp 243 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 558 1718
imp 1840 1841
imp 132 1842
all 1843
all 1844
all 1845
all 1846
all 1847
= 311 263
imp 1849 89
all 1850
imp 1851 89
imp 558 108
imp 1840 1853
imp 132 1854
imp 1852 1855
all 1856
all 1857
all 1858
all 1859
all 1860
= 228 263
imp 1862 89
all 1863
imp 1864 89
+ 263 1
= 1866 51
imp 1867 89
all 1868
imp 1869 89
imp 1870 505
imp 1538 505
v n10
* 5 1873
s 1874
+ 1875 1
= 1876 269
imp 1877 89
all 1878
imp 1879 89
+ 274 1874
= 127 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 262 1888
imp 1625 1889
all 1890
all 1891
= 337 1647
imp 1893 89
all 1894
imp 1895 89
+ 1652 112
= 17 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 1904 89
imp 1892 1905
imp 1906 89
imp 1907 89
imp 243 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
= 8 263
imp 1917 89
all 1918
imp 1919 89
= 1645 691
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1920 1925
imp 1926 89
imp 1927 89
imp 1916 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 945 1933
imp 1865 1934
imp 1935 89
imp 1872 1936
imp 1937 89
imp 1938 89
imp 1871 1939
imp 1940 89
= 337 17
imp 1942 89
all 1943
imp 1944 89
= 563 5
imp 1946 89
all 1947
imp 1948 89
imp 1766 1949
imp 1945 1950
imp 1941 1951
imp 945 1952
imp 1865 1953
all 1954
all 1955
all 1956
all 1957
all 1958
imp 562 956
imp 1766 1960
imp 1941 1961
imp 1865 1962
all 1963
all 1964
all 1965
all 1966
all 1967
imp 1865 1952
all 1969
all 1970
all 1971
all 1972
all 1973
imp 1493 721
= 1694 51
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1693 1980
imp 1981 89
imp 1499 1982
imp 1983 89
imp 1975 1984
imp 1985 89
imp 1986 721
all 1987
imp 1400 1347
imp 1372 1989
imp 499 1990
all 1991
all 1992
all 1993
all 1994
imp 1400 1344
imp 1372 1996
all 1997
all 1998
all 1999
all 2000
all 1345
imp 2002 89
imp 1381 2003
all 2004
all 2005
all 2006
s 133
+ 2008 1
= 2009 135
imp 2010 89
all 2011
imp 2012 89
imp 108 2013
imp 840 2014
all 2015
all 2016
all 2017
all 2018
* 17 6
= 337 2020
imp 2021 89
all 2022
imp 2023 89
imp 1381 2024
imp 394 2025
all 2026
all 2027
all 2028
all 1606
imp 2030 89
imp 204 2031
imp 2031 204
imp 2033 89
imp 2032 2034
imp 2035 89
imp 1372 2036
imp 499 2037
all 2038
all 2039
all 2040
all 2041
imp 1766 562
imp 956 2043
imp 1941 2044
imp 945 2045
imp 1865 2046
all 2047
all 2048
all 2049
all 2050
all 2051
imp 1306 191
all 2053
imp 480 191
imp 398 2055
all 2056
all 2057
all 2058
all 2046
all 2060
all 2061
all 2062
all 2063
imp 400 89
= 228 51
imp 2066 89
all 2067
imp 2068 89
imp 2069 191
= 228 227
imp 2071 89
all 2072
imp 2073 89
imp 406 1641
all 2075
all 2076
imp 2077 443
imp 2078 89
imp 2079 89
imp 243 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
= 337 1626
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 458 2093
imp 2094 89
imp 2095 89
imp 2088 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 394 2101
imp 2074 2102
imp 2103 89
imp 401 2104
imp 2105 89
imp 2106 89
imp 2070 2107
imp 2108 89
imp 1705 721
imp 1687 2110
imp 1672 2111
all 2112
all 2113
all 2114
imp 2109 2115
imp 2065 2116
all 2117
all 2118
= 1645 5
imp 2120 89
all 2121
imp 2122 89
v n12
= 169 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 1641
all 2129
all 2130
s 511
+ 2132 1
s 1873
* 2134 5
s 2135
= 2133 2136
imp 2137 89
all 2138
imp 2139 89
* 1 2136
+ 2141 511
= 17 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2140 2147
imp 2148 89
imp 2149 89
imp 2131 2150
imp 2151 89
imp 2152 89
imp 243 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 402 0
= 263 0
imp 2162 2163
= 311 316
imp 2165 89
all 2166
imp 2167 89
= 7 407
imp 2169 89
all 2170
imp 2171 89
* 316 402
+ 2173 1
v n13
= 2174 2175
imp 2176 89
imp 2172 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2168 2182
imp 2183 89
imp 2164 2184
imp 2185 89
imp 2162 1534
* 316 263
+ 2188 1
= 2189 2124
imp 2190 89
imp 2172 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2168 2196
imp 2197 89
imp 2187 2198
imp 2199 89
imp 2162 1538
* 316 127
+ 2202 1
v n11
= 2203 2204
imp 2205 89
imp 2172 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2168 2211
imp 2212 89
imp 2201 2213
imp 2214 89
= 17 263
imp 1493 2216
= 1505 402
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 1503 2222
imp 2223 89
imp 1499 2224
imp 2225 89
imp 2217 2226
imp 2227 89
= 5 127
imp 1493 2229
= 1522 263
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 1521 2235
imp 2236 89
imp 1499 2237
imp 2238 89
imp 2230 2239
imp 2240 89
imp 1493 1387
= 1694 127
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 1693 2247
imp 2248 89
imp 1499 2249
imp 2250 89
imp 2242 2251
imp 2252 89
= 1 229
imp 2163 2254
* 51 17
= 1 2256
imp 1534 2257
imp 2163 89
imp 505 401
imp 1542 2260
imp 2259 2261
imp 1549 721
imp 505 2263
imp 1542 2264
imp 2259 2265
imp 400 721
imp 1555 2267
imp 1542 2268
imp 2259 2269
imp 1555 2263
imp 1542 2271
imp 2259 2272
imp 2273 89
imp 2270 2274
imp 2275 89
imp 2276 89
imp 2266 2277
imp 2278 89
imp 2279 89
imp 2262 2280
imp 2281 89
imp 2282 89
imp 2258 2283
imp 2284 89
imp 2285 89
imp 2255 2286
imp 2287 89
imp 2253 2288
imp 2241 2289
imp 2228 2290
imp 2215 2291
imp 2200 2292
imp 2186 2293
imp 2161 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
all 2301
all 2302
= 337 5
imp 2304 89
all 2305
imp 2306 89
imp 2303 2307
imp 1949 2308
imp 2123 2309
imp 2088 2310
all 2311
all 2312
all 2313
all 2314
all 2315
v n15
* 2317 2124
= 2174 2318
imp 2319 89
imp 2172 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2168 2325
imp 2326 89
imp 2164 2327
imp 2328 89
v n16
= 2189 2330
imp 2331 89
imp 2172 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2168 2337
imp 2338 89
imp 2187 2339
imp 2340 89
= 2203 511
imp 2342 89
imp 2172 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2168 2348
imp 2349 89
imp 2201 2350
imp 2351 89
imp 2352 2291
imp 2341 2353
imp 2329 2354
imp 2161 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
all 2362
all 2363
s 407
+ 2365 1
= 2366 17
imp 2367 89
all 2368
imp 2369 89
s 2202
+ 2371 1
= 2372 17
imp 2373 89
all 2374
imp 2375 89
+ 1873 511
= 169 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 1641
all 2382
all 2383
+ 407 316
s 2385
* 2386 5
s 2387
= 563 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 127
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 2384 2402
imp 2403 89
imp 2404 89
imp 243 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
+ 2204 1873
= 169 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 1641
all 2419
all 2420
+ 511 407
s 2422
* 2423 5
s 2424
= 337 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 112
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 89
imp 2421 2439
imp 2440 89
imp 2441 89
imp 243 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
* 407 263
s 2451
+ 2452 1
= 2453 5
imp 2454 89
all 2455
imp 2456 89
= 2133 5
imp 2458 89
all 2459
imp 2460 89
* 2330 2175
= 2174 2462
imp 2463 89
imp 2172 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2168 2469
imp 2470 89
imp 2164 2471
imp 2472 89
v n17
= 2189 2474
imp 2475 89
imp 2172 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2168 2481
imp 2482 89
imp 2187 2483
imp 2484 89
= 2203 1873
imp 2486 89
imp 2172 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2168 2492
imp 2493 89
imp 2201 2494
imp 2495 89
imp 2496 2291
imp 2485 2497
imp 2473 2498
imp 2161 2499
all 2500
all 2501
all 2502
all 2503
all 2504
all 2505
all 2506
all 2507
imp 2508 186
imp 2461 2509
imp 2457 2510
imp 2450 2511
* 511 402
s 2513
+ 2514 1
= 2515 5
imp 2516 89
all 2517
imp 2518 89
+ 2134 1
= 2520 5
imp 2521 89
all 2522
imp 2523 89
v n14
* 2474 2525
= 2174 2526
imp 2527 89
imp 2172 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2168 2533
imp 2534 89
imp 2164 2535
imp 2536 89
v n18
= 2189 2538
imp 2539 89
imp 2172 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2168 2545
imp 2546 89
imp 2187 2547
imp 2548 89
imp 2549 2292
imp 2537 2550
imp 2161 2551
all 2552
all 2553
all 2554
all 2555
all 2556
all 2557
all 2558
all 2559
imp 2560 2307
imp 2524 2561
imp 2519 2562
imp 2088 2563
all 2564
+ 263 127
* 1873 316
s 2567
+ 2568 1
= 2569 5
imp 2570 89
all 2571
imp 2572 89
s 2204
+ 2574 1
= 2575 5
imp 2576 89
all 2577
imp 2578 89
* 2538 2317
= 2174 2580
imp 2581 89
imp 2172 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2168 2587
imp 2588 89
imp 2164 2589
imp 2590 89
v n19
= 2189 2592
imp 2593 89
imp 2172 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2168 2599
imp 2600 89
imp 2187 2601
imp 2602 89
imp 2603 2292
imp 2591 2604
imp 2161 2605
all 2606
all 2607
all 2608
all 2609
all 2610
all 2611
all 2612
all 2613
imp 2614 2307
imp 2579 2615
imp 2573 2616
imp 2088 2617
all 2618
all 2619
* 2204 407
s 2621
+ 2622 1
= 2623 5
imp 2624 89
all 2625
imp 2626 89
* 2592 2330
= 2174 2628
imp 2629 89
imp 2172 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2168 2635
imp 2636 89
imp 2164 2637
imp 2638 89
imp 2639 2293
imp 2161 2640
all 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
all 2648
imp 2649 2307
imp 1949 2650
imp 2627 2651
imp 2088 2652
all 2653
all 2654
all 2655
* 402 112
hyp
spec 2315 2657 2658
spec 2656 316 2659
spec 2620 1 2660
spec 2565 2566 2661
spec 2512 5 2662
mp 2413 2663 2658
* 17 112
* 112 127
= 2666 1
* 402 263
s 2668
+ 2669 1
= 2670 2388
imp 2671 89
all 2672
imp 2673 89
+ 2393 2668
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 2384 2683
imp 2684 89
imp 2685 89
imp 243 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
s 2173
+ 2695 1
= 2696 2425
imp 2697 89
all 2698
imp 2699 89
+ 2430 2173
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 2421 2709
imp 2710 89
imp 2711 89
imp 243 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 1429 1
imp 2450 2721
imp 2720 2722
+ 2124 2204
= 169 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 1641
all 2729
all 2730
s 2377
* 2732 5
s 2733
= 563 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 127
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2731 2748
imp 2749 89
imp 2750 89
imp 243 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
= 337 2734
imp 2760 89
all 2761
imp 2762 89
+ 2739 112
= 17 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 2771 89
imp 2731 2772
imp 2773 89
imp 2774 89
imp 243 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 104
imp 2759 2784
all 2785
imp 510 1641
all 2787
all 2788
imp 2789 1735
imp 2790 89
imp 2791 89
imp 243 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2789 547
imp 2801 89
imp 2802 89
imp 243 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 104
imp 2800 2812
all 2813
all 2814
spec 1751 227 2658
spec 2815 2566 2816
spec 2786 934 2817
spec 2723 5 2818
= 169 511
imp 2820 89
all 2821
imp 2822 89
imp 2823 1641
all 2824
all 2825
s 316
* 2827 5
s 2828
= 1645 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 263
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 89
imp 2826 2843
imp 2844 89
imp 2845 89
imp 243 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
= 169 1873
imp 2855 89
all 2856
imp 2857 89
imp 2858 1641
all 2859
all 2860
* 2365 5
s 2862
= 337 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 112
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 89
imp 2861 2877
imp 2878 89
imp 2879 89
imp 243 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
* 316 112
s 2889
+ 2890 1
= 2891 2425
imp 2892 89
all 2893
imp 2894 89
+ 2430 2889
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 2421 2904
imp 2905 89
imp 2906 89
imp 243 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2888 2915
+ 2124 402
= 169 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 1641
all 2922
all 2923
* 407 112
s 2925
+ 2926 1
+ 1873 127
s 2928
* 2929 5
s 2930
= 2927 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 2925
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2924 2945
imp 2946 89
imp 2947 89
imp 243 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2088 2956
all 2957
+ 748 1
= 2959 2863
imp 2960 89
all 2961
imp 2962 89
+ 2868 402
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
imp 2861 2972
imp 2973 89
imp 2974 89
imp 243 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
= 169 2204
imp 2984 89
all 2985
imp 2986 89
imp 2987 1641
all 2988
all 2989
* 2132 5
s 2991
= 337 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 112
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
imp 3005 89
imp 2990 3006
imp 3007 89
imp 3008 89
imp 243 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
+ 2175 402
= 169 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 1641
all 3023
all 3024
+ 2204 127
s 3026
* 3027 5
s 3028
= 1777 3029
imp 3030 89
all 3031
imp 3032 89
* 1 3029
+ 3034 1775
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3033 3040
imp 3041 89
imp 3042 89
imp 3025 3043
imp 3044 89
imp 3045 89
imp 243 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 2088 3054
all 3055
all 3056
imp 3017 3057
imp 1771 1641
all 3059
all 3060
imp 3061 1795
imp 3062 89
imp 3063 89
imp 243 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 2088 3072
all 3073
all 3074
imp 2088 3075
all 3076
spec 1812 227 2658
spec 3077 263 3078
spec 3058 112 3079
mp 2983 3080 2658
spec 2958 127 3081
spec 2916 17 3082
mp 2854 3083 2658
mp 2694 2819 3084
mp 2413 3085 2658
= 1 1429
* 127 1
* 1 127
= 3088 3089
spec 66 112 2658
spec 3090 17 3091
refl 934
law 3093
subst 3087 934 2665 3092 3094
subst 2667 934 5 3086 3095
= 128 127
imp 3097 89
all 3098
imp 3099 89
+ 2827 1
= 3101 112
imp 3102 89
all 3103
imp 3104 89
= 2366 127
imp 3106 89
all 3107
imp 3108 89
= 1866 5
imp 3110 89
all 3111
imp 3112 89
= 2453 1439
imp 3114 89
all 3115
imp 3116 89
imp 3113 3117
imp 1852 3118
imp 3109 3119
= 2133 263
imp 3121 89
all 3122
imp 3123 89
* 511 17
s 3125
+ 3126 1
* 263 5
= 3127 3128
imp 3129 89
all 3130
imp 3131 89
imp 108 3132
imp 394 3133
imp 3124 3134
all 3135
= 2520 112
imp 3137 89
all 3138
imp 3139 89
* 1873 17
s 3141
+ 3142 1
= 3143 148
imp 3144 89
all 3145
imp 3146 89
imp 108 3147
imp 394 3148
imp 3140 3149
all 3150
all 3151
spec 852 402 2658
spec 3152 17 3153
spec 3136 112 3154
spec 3120 112 3155
mp 3105 3156 2658
imp 3017 315
imp 2088 315
all 3159
spec 835 227 2658
spec 490 51 2658
mp 1499 3161 3162
spec 3160 263 3163
spec 3158 112 3164
mp 2983 3165 2658
mp 945 3157 3166
spec 92 112 2658
mp 3100 3167 3168
subst 2457 2665 5 3096 3169
mp 2376 2664 3170
= 128 17
imp 3172 89
all 3173
imp 3174 89
imp 3113 2461
imp 3124 3176
= 2520 17
imp 3178 89
all 3179
imp 3180 89
imp 108 2524
imp 3181 3182
all 3183
spec 125 2827 2658
spec 3184 112 3185
spec 3177 5 3186
mp 3109 3187 2658
+ 402 1
+ 402 263
= 3189 3190
imp 3191 89
all 3192
imp 3193 89
+ 316 1
+ 316 402
= 3195 3196
imp 3197 89
all 3198
imp 3199 89
= 3101 2992
imp 3201 89
all 3202
imp 3203 89
+ 2997 316
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 2990 3213
imp 3214 89
imp 3215 89
imp 243 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 2450 3113
imp 3224 3225
imp 3200 3226
imp 1499 3227
+ 407 1
= 3229 2385
imp 3230 89
all 3231
imp 3232 89
= 563 2136
imp 3234 89
all 3235
imp 3236 89
+ 2141 127
= 17 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3237 3243
imp 3244 89
imp 3245 89
imp 2131 3246
imp 3247 89
imp 3248 89
imp 243 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 2783 108
imp 3257 3258
imp 3233 3259
imp 1499 3260
all 3261
+ 511 1
= 3263 112
imp 3264 89
all 3265
imp 3266 89
= 169 2175
imp 3268 89
all 3269
imp 3270 89
imp 3271 1641
all 3272
all 3273
* 2574 5
s 3275
= 563 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 127
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3289 89
imp 3274 3290
imp 3291 89
imp 3292 89
imp 243 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 2811 108
imp 3301 3302
imp 3267 3303
imp 1499 3304
all 3305
all 3306
imp 1644 1829
imp 3308 89
imp 3309 89
imp 243 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 3302
imp 132 3319
imp 1499 3320
all 3321
all 3322
all 3323
spec 1860 227 2658
spec 3324 263 3325
spec 3307 2566 3326
spec 3262 112 3327
spec 3228 5 3328
mp 1499 3329 3162
= 2566 2566
spec 3192 127 2658
refl 2566
law 3333
mp 3331 3332 3334
intro 3335
mp 3194 3330 3336
mp 2983 3337 2658
mp 2413 3338 2658
mp 3175 3188 3339
mp 2370 3171 3340
mp 2364 3341 2658
intro 3342
intro 3343
intro 3344
intro 3345
intro 3346
intro 3347
gen 3348
gen 3349
gen 3350
gen 3351
gen 3352
gen 3353
gen 3354
gen 3355
intro 3356
imp 1538 191
= 1645 1626
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 1920 3363
imp 3364 89
imp 3365 89
imp 2088 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 945 3371
imp 2074 3372
imp 3373 89
imp 3358 3374
imp 3375 89
imp 3376 89
imp 2070 3377
imp 3378 89
imp 3379 89
all 3380
imp 2109 89
all 3382
imp 3383 89
spec 1336 227 2658
spec 3384 17 3385
imp 2088 89
all 3387
imp 3388 89
spec 1341 227 2658
spec 3389 1 3390
= 1343 407
imp 3392 89
imp 1000 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 394 3398
imp 3399 89
imp 401 3400
imp 3401 89
imp 3402 89
all 3403
= 1343 511
imp 3405 89
imp 1000 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 394 3411
imp 3412 89
imp 401 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
spec 1385 402 2658
spec 3418 1 3419
= 1604 407
imp 3421 89
imp 1360 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 499 3427
imp 3428 89
imp 1603 3429
imp 3430 89
imp 3431 89
all 3432
spec 3418 5 3419
= 1440 407
imp 3435 89
imp 1438 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 945 3441
imp 3442 89
imp 3358 3443
imp 3444 89
imp 3445 89
all 3446
spec 3418 17 3419
imp 2253 89
all 3449
= 1 127
imp 400 3451
= 1408 263
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 219 3457
imp 3458 89
imp 394 3459
imp 3460 89
imp 3452 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
spec 1423 17 2658
spec 3466 227 3467
= 0 51
= 311 51
imp 3470 89
all 3471
imp 3472 89
= 0 1
imp 3474 89
imp 315 3475
spec 189 0 2658
spec 3476 51 3477
spec 490 0 2658
mp 3473 3478 3479
= 2520 3276
imp 3481 89
all 3482
imp 3483 89
+ 3281 1873
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3484 3490
imp 3491 89
imp 3492 89
imp 3274 3493
imp 3494 89
imp 3495 89
imp 243 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
= 316 0
imp 3505 1534
= 311 407
imp 3507 89
all 3508
imp 3509 89
= 7 511
imp 3511 89
all 3512
imp 3513 89
+ 2451 1
= 3515 2124
imp 3516 89
imp 3514 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3510 3522
imp 3523 89
imp 3506 3524
imp 3525 89
imp 1493 3451
= 1694 263
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 1693 3532
imp 3533 89
imp 1499 3534
imp 3535 89
imp 3527 3536
imp 3537 89
imp 3538 721
imp 3526 3539
imp 3504 3540
= 169 2525
imp 3542 89
all 3543
imp 3544 89
imp 3545 1641
all 3546
all 3547
s 2124
* 3549 5
s 3550
= 2575 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 2204
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
imp 3564 89
imp 3548 3565
imp 3566 89
imp 3567 89
imp 243 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 1492 400
= 311 511
imp 3578 89
all 3579
imp 3580 89
= 7 1873
imp 3582 89
all 3583
imp 3584 89
+ 3125 1
= 3586 2175
imp 3587 89
imp 3585 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3581 3593
imp 3594 89
imp 3577 3595
imp 3596 89
imp 3597 2110
imp 3576 3598
all 3599
= 169 2317
imp 3601 89
all 3602
imp 3603 89
imp 3604 1641
all 3605
all 3606
s 2175
* 3608 5
s 3609
= 1645 3610
imp 3611 89
all 3612
imp 3613 89
* 1 3610
+ 3615 263
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3614 3621
imp 3622 89
imp 3623 89
imp 3607 3624
imp 3625 89
imp 3626 89
imp 243 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 1361 2525
imp 3636 89
imp 1360 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 499 3642
imp 3643 89
imp 506 3644
imp 3645 89
imp 3646 2110
imp 3635 3647
all 3648
all 3649
imp 2069 3505
= 1873 0
imp 3652 3505
= 311 2204
imp 3654 89
all 3655
imp 3656 89
= 337 3276
imp 3658 89
all 3659
imp 3660 89
+ 3281 112
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
imp 3669 89
imp 3274 3670
imp 3671 89
imp 3672 89
imp 243 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
= 8 2124
imp 3682 89
all 3683
imp 3684 89
+ 3549 1
= 3686 1626
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3685 3691
imp 3692 89
imp 3693 89
imp 3681 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3657 3699
imp 2074 3700
imp 3701 89
imp 3653 3702
imp 3703 89
imp 3704 89
imp 3651 3705
imp 3706 89
imp 3652 89
= 2204 0
imp 3709 89
imp 3709 191
= 311 2124
imp 3712 89
all 3713
imp 3714 89
= 8 2175
imp 3716 89
all 3717
imp 3718 89
+ 3608 1
= 3720 1626
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3719 3725
imp 3726 89
imp 3727 89
imp 2088 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3715 3733
imp 2074 3734
imp 3735 89
imp 3711 3736
imp 3737 89
imp 3738 89
imp 2070 3739
imp 3740 89
= 1361 2317
imp 3742 89
imp 1360 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 499 3748
imp 3749 89
imp 506 3750
imp 3751 89
imp 3752 2110
imp 1672 3753
all 3754
all 3755
all 3756
imp 3741 3757
imp 3710 3758
spec 2118 1873 2658
spec 3759 316 3760
spec 181 0 2658
= 0 1873
imp 3763 89
= 2 2204
imp 3765 89
all 3766
imp 3767 89
imp 3475 315
imp 97 3769
spec 210 0 2658
spec 3770 1873 3771
spec 97 1873 2658
mp 3768 3772 3773
= 3263 0
imp 3775 89
all 3776
imp 3777 89
= 311 1873
imp 3779 89
all 3780
imp 3781 89
+ 1873 1
= 3783 5
imp 3784 89
all 3785
imp 3786 89
imp 3787 315
imp 3782 3788
imp 108 315
imp 394 3790
all 3791
spec 125 51 2658
spec 3792 407 3793
spec 3789 0 3794
= 337 3610
imp 3796 89
all 3797
imp 3798 89
+ 3615 112
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
imp 3807 89
imp 3607 3808
imp 3809 89
imp 3810 89
imp 243 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 315
spec 3160 511 3163
spec 3820 407 3821
mp 3576 3822 2658
mp 3581 3795 3823
subst 3787 1873 0 2658 2658
mp 3778 3824 3825
mp 1302 3762 3826
intro 3827
refl 0
law 3829
subst 191 0 1873 2658 3830
mp 3652 3828 3831
intro 3832
mp 3764 3774 3833
subst 315 1873 0 2658 3834
mp 1302 3762 3835
intro 3836
mp 3708 3761 3837
mp 3707 3838 2658
spec 3650 402 3839
spec 3600 112 3840
spec 3541 1 3841
mp 2161 3842 2658
mp 2215 3843 2658
mp 2253 3844 2658
imp 2271 89
imp 2268 3846
imp 3847 89
imp 3848 89
imp 2264 3849
imp 3850 89
imp 3851 89
imp 2260 3852
= 112 402
imp 1493 3854
= 563 227
imp 3856 89
all 3857
imp 3858 89
+ 1504 127
= 3860 316
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3859 3865
imp 3866 89
imp 1499 3867
imp 3868 89
imp 3855 3869
imp 3870 89
imp 2162 2257
* 51 112
= 1 3873
imp 2163 3874
imp 2162 89
imp 1538 1603
imp 2259 3877
imp 3876 3878
imp 1555 721
imp 1538 3880
imp 2259 3881
imp 3876 3882
= 112 51
imp 505 721
imp 3884 3885
imp 2259 3886
imp 3876 3887
imp 3884 3880
imp 2259 3889
imp 3876 3890
imp 3891 89
imp 3888 3892
imp 3893 89
imp 3894 89
imp 3883 3895
imp 3896 89
imp 3897 89
imp 3879 3898
imp 3899 89
imp 3900 89
imp 3875 3901
imp 3902 89
imp 3903 89
imp 3872 3904
imp 3905 89
imp 3889 89
imp 3886 3907
imp 3908 89
imp 3909 89
imp 3881 3910
imp 3911 89
imp 3912 89
imp 3877 3913
imp 3914 89
imp 3906 3915
imp 2228 3916
imp 3871 3917
imp 304 3918
= 127 316
imp 1493 3920
= 1645 227
imp 3922 89
all 3923
imp 3924 89
+ 1504 263
= 3926 407
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3925 3931
imp 3932 89
imp 1499 3933
imp 3934 89
imp 3921 3935
imp 3936 89
= 5 402
imp 1493 3938
= 1522 316
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 1521 3944
imp 3945 89
imp 1499 3946
imp 3947 89
imp 3939 3948
imp 3949 89
imp 3505 2254
* 51 127
= 1 3952
imp 2162 3953
imp 3505 89
imp 1534 401
imp 3876 3956
imp 3955 3957
imp 1534 2263
imp 3876 3959
imp 3955 3960
= 127 51
imp 3962 2267
imp 3876 3963
imp 3955 3964
imp 3962 2263
imp 3876 3966
imp 3955 3967
imp 3968 89
imp 3965 3969
imp 3970 89
imp 3971 89
imp 3961 3972
imp 3973 89
imp 3974 89
imp 3958 3975
imp 3976 89
imp 3977 89
imp 3954 3978
imp 3979 89
imp 3980 89
imp 3951 3981
imp 3982 89
imp 3966 89
imp 3963 3984
imp 3985 89
imp 3986 89
imp 3959 3987
imp 3988 89
imp 3989 89
imp 3956 3990
imp 3991 89
imp 3983 3992
imp 3950 3993
imp 3937 3994
imp 304 3995
all 3996
= 17 407
imp 1493 3998
= 1505 511
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 1503 4004
imp 4005 89
imp 1499 4006
imp 4007 89
imp 3999 4008
imp 4009 89
= 5 316
imp 1493 4011
= 1522 407
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 1521 4017
imp 4018 89
imp 1499 4019
imp 4020 89
imp 4012 4021
imp 4022 89
imp 1492 2254
imp 3505 2257
imp 1492 89
imp 3955 2260
imp 4026 4027
imp 3955 2264
imp 4026 4029
imp 3955 2268
imp 4026 4031
imp 3955 2271
imp 4026 4033
imp 4034 89
imp 4032 4035
imp 4036 89
imp 4037 89
imp 4030 4038
imp 4039 89
imp 4040 89
imp 4028 4041
imp 4042 89
imp 4043 89
imp 4025 4044
imp 4045 89
imp 4046 89
imp 4024 4047
imp 4048 89
imp 3853 89
imp 4049 4050
imp 4023 4051
imp 4010 4052
imp 304 4053
all 4054
all 4055
= 17 511
imp 1493 4057
= 1505 1873
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 1503 4063
imp 4064 89
imp 1499 4065
imp 4066 89
imp 4058 4067
imp 4068 89
= 511 0
imp 4070 2254
imp 1538 2257
imp 4070 89
imp 1543 2260
imp 4073 4074
imp 1543 2264
imp 4073 4076
imp 1543 2268
imp 4073 4078
imp 1543 2271
imp 4073 4080
imp 4081 89
imp 4079 4082
imp 4083 89
imp 4084 89
imp 4077 4085
imp 4086 89
imp 4087 89
imp 4075 4088
imp 4089 89
imp 4090 89
imp 4072 4091
imp 4092 89
imp 4093 89
imp 4071 4094
imp 4095 89
imp 4096 4050
imp 1533 4097
imp 4069 4098
imp 304 4099
all 4100
all 4101
all 4102
imp 1534 2254
imp 1542 4074
imp 1542 4076
imp 1542 4078
imp 1542 4080
imp 4108 89
imp 4107 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 89
imp 4105 4115
imp 4116 89
imp 4117 89
imp 4072 4118
imp 4119 89
imp 4120 89
imp 4104 4121
imp 4122 89
imp 4123 4050
imp 1533 4124
imp 1516 4125
imp 304 4126
all 4127
all 4128
all 4129
all 4130
imp 4107 1566
imp 4132 89
imp 4133 89
imp 4106 4134
imp 4135 89
imp 4136 89
imp 4105 4137
imp 4138 89
imp 4139 89
imp 4072 4140
imp 4141 89
imp 4142 89
imp 4104 4143
imp 4144 89
imp 2268 1581
imp 4146 89
imp 4147 89
imp 2264 4148
imp 4149 89
imp 4150 89
imp 2260 4151
imp 4152 89
imp 4145 4153
imp 1533 4154
imp 1516 4155
imp 304 4156
all 4157
all 4158
all 4159
all 4160
all 4161
imp 4106 1569
imp 4163 89
imp 4164 89
imp 4105 4165
imp 4166 89
imp 4167 89
imp 1541 4168
imp 4169 89
imp 4170 89
imp 4104 4171
imp 4172 89
imp 2264 1584
imp 4174 89
imp 4175 89
imp 2260 4176
imp 4177 89
imp 4173 4178
imp 1533 4179
imp 1516 4180
imp 304 4181
all 4182
all 4183
all 4184
all 4185
all 4186
all 4187
imp 4105 1572
imp 4189 89
imp 4190 89
imp 1541 4191
imp 4192 89
imp 4193 89
imp 1537 4194
imp 4195 89
imp 2260 1587
imp 4197 89
imp 4196 4198
imp 1533 4199
imp 1516 4200
imp 304 4201
all 4202
all 4203
all 4204
all 4205
all 4206
all 4207
all 4208
spec 1601 0 2658
spec 4209 51 4210
spec 4188 51 4211
spec 4162 51 4212
spec 4131 263 4213
spec 4103 127 4214
spec 4056 17 4215
spec 3997 5 4216
spec 3919 1 4217
mp 304 4218 3830
mp 2228 4219 2658
mp 2241 4220 2658
imp 3505 2162
* 407 316
+ 4223 1
= 4224 2525
imp 4225 89
imp 3514 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 3510 4231
imp 4232 89
imp 4222 4233
imp 4234 89
imp 3505 2163
* 407 402
+ 4237 1
= 4238 2175
imp 4239 89
imp 3514 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 3510 4245
imp 4246 89
imp 4236 4247
imp 4248 89
imp 3538 3906
imp 2228 4250
imp 3871 4251
imp 3526 4252
imp 4249 4253
imp 4235 4254
imp 3504 4255
imp 1492 3505
* 511 407
+ 4258 1
= 4259 2317
imp 4260 89
imp 3585 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 3581 4266
imp 4267 89
imp 4257 4268
imp 4269 89
imp 1492 2162
* 511 316
+ 4272 1
= 4273 2525
imp 4274 89
imp 3585 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 3581 4280
imp 4281 89
imp 4271 4282
imp 4283 89
imp 1492 2163
+ 2513 1
= 4286 2175
imp 4287 89
imp 3585 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 3581 4293
imp 4294 89
imp 4285 4295
imp 4296 89
imp 1493 1561
= 1694 402
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 1693 4303
imp 4304 89
imp 1499 4305
imp 4306 89
imp 4298 4307
imp 4308 89
imp 4309 3983
imp 3950 4310
imp 3937 4311
imp 4297 4312
imp 4284 4313
imp 4270 4314
imp 3576 4315
all 4316
= 3686 3610
imp 4318 89
all 4319
imp 4320 89
+ 3615 2124
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
imp 4329 89
imp 3607 4330
imp 4331 89
imp 4332 89
imp 243 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4070 1492
= 7 2204
imp 4343 89
all 4344
imp 4345 89
* 1873 511
+ 4347 1
= 4348 2330
imp 4349 89
imp 4346 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 3782 4355
imp 4356 89
imp 4342 4357
imp 4358 89
imp 4070 3505
* 1873 407
+ 4361 1
= 4362 2317
imp 4363 89
imp 4346 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 3782 4369
imp 4370 89
imp 4360 4371
imp 4372 89
imp 4070 2162
+ 2567 1
= 4375 2525
imp 4376 89
imp 4346 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 3782 4382
imp 4383 89
imp 4374 4384
imp 4385 89
imp 1493 1556
= 1694 316
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 1693 4392
imp 4393 89
imp 1499 4394
imp 4395 89
imp 4387 4396
imp 4397 89
imp 4398 4049
imp 4023 4399
imp 4010 4400
imp 4386 4401
imp 4373 4402
imp 4359 4403
imp 4341 4404
all 4405
all 4406
= 169 2330
imp 4408 89
all 4409
imp 4410 89
imp 4411 1641
all 4412
all 4413
s 2525
* 4415 5
s 4416
= 3720 4417
imp 4418 89
all 4419
imp 4420 89
* 1 4417
+ 4422 2175
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
imp 4430 89
imp 4414 4431
imp 4432 89
imp 4433 89
imp 243 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 3652 4070
= 7 2124
imp 4444 89
all 4445
imp 4446 89
* 2204 1873
+ 4448 1
= 4449 2474
imp 4450 89
imp 4447 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 3657 4456
imp 4457 89
imp 4443 4458
imp 4459 89
imp 3652 1492
* 2204 511
+ 4462 1
= 4463 2330
imp 4464 89
imp 4447 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 3657 4470
imp 4471 89
imp 4461 4472
imp 4473 89
imp 3652 1538
* 2204 127
+ 4476 1
= 4477 2317
imp 4478 89
imp 4447 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 3657 4484
imp 4485 89
imp 4475 4486
imp 4487 89
= 5 407
imp 1493 4489
= 1522 511
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 1521 4495
imp 4496 89
imp 1499 4497
imp 4498 89
imp 4490 4499
imp 4500 89
imp 1492 2257
imp 4026 2260
imp 4073 4503
imp 4026 2264
imp 4073 4505
imp 4026 2268
imp 4073 4507
imp 4026 2271
imp 4073 4509
imp 4510 89
imp 4508 4511
imp 4512 89
imp 4513 89
imp 4506 4514
imp 4515 89
imp 4516 89
imp 4504 4517
imp 4518 89
imp 4519 89
imp 4502 4520
imp 4521 89
imp 4522 89
imp 4071 4523
imp 4524 89
imp 2253 4525
imp 4501 4526
imp 4069 4527
imp 4488 4528
imp 4474 4529
imp 4460 4530
imp 4442 4531
all 4532
all 4533
all 4534
= 169 2474
imp 4536 89
all 4537
imp 4538 89
imp 4539 1641
all 4540
all 4541
+ 4415 1
s 2317
* 4544 5
s 4545
= 4543 4546
imp 4547 89
all 4548
imp 4549 89
* 1 4546
+ 4551 2525
= 17 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4550 4557
imp 4558 89
imp 4559 89
imp 4542 4560
imp 4561 89
imp 4562 89
imp 243 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 3709 3652
= 7 2175
imp 4573 89
all 4574
imp 4575 89
* 2124 2204
+ 4577 1
= 4578 2538
imp 4579 89
imp 4576 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 3715 4585
imp 4586 89
imp 4572 4587
imp 4588 89
imp 3709 1534
* 2124 263
+ 4591 1
= 4592 2474
imp 4593 89
imp 4576 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 3715 4599
imp 4600 89
imp 4590 4601
imp 4602 89
imp 3709 1538
* 2124 127
+ 4605 1
= 4606 2330
imp 4607 89
imp 4576 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 3715 4613
imp 4614 89
imp 4604 4615
imp 4616 89
= 17 1873
imp 1493 4618
= 1505 2204
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 1503 4624
imp 4625 89
imp 1499 4626
imp 4627 89
imp 4619 4628
imp 4629 89
imp 3652 2254
imp 3708 2261
imp 3708 2265
imp 3708 2269
imp 3708 2272
imp 4635 89
imp 4634 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
imp 4641 89
imp 4632 4642
imp 4643 89
imp 4644 89
imp 2258 4645
imp 4646 89
imp 4647 89
imp 4631 4648
imp 4649 89
imp 2253 4650
imp 2241 4651
imp 4630 4652
imp 4617 4653
imp 4603 4654
imp 4589 4655
imp 4571 4656
all 4657
all 4658
all 4659
all 4660
= 169 2538
imp 4662 89
all 4663
imp 4664 89
imp 4665 1641
all 4666
all 4667
+ 4544 1
s 2330
* 4670 5
s 4671
= 4669 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 2317
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
imp 4685 89
imp 4668 4686
imp 4687 89
imp 4688 89
imp 243 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
= 2124 0
imp 4698 2163
= 311 2175
imp 4700 89
all 4701
imp 4702 89
= 7 2525
imp 4704 89
all 4705
imp 4706 89
* 2175 402
+ 4708 1
= 4709 2592
imp 4710 89
imp 4707 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4703 4716
imp 4717 89
imp 4699 4718
imp 4719 89
imp 4698 1534
* 2175 263
+ 4722 1
= 4723 2538
imp 4724 89
imp 4707 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4703 4730
imp 4731 89
imp 4721 4732
imp 4733 89
imp 4698 1538
* 2175 127
+ 4736 1
= 4737 2474
imp 4738 89
imp 4707 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4703 4744
imp 4745 89
imp 4735 4746
imp 4747 89
imp 4748 2291
imp 4734 4749
imp 4720 4750
imp 4697 4751
all 4752
all 4753
all 4754
all 4755
all 4756
= 169 2592
imp 4758 89
all 4759
imp 4760 89
imp 4761 1641
all 4762
all 4763
s 2474
* 4765 5
s 4766
= 2133 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 511
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
imp 4780 89
imp 4764 4781
imp 4782 89
imp 4783 89
imp 243 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
v n20
= 2174 4793
imp 4794 89
imp 2172 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 2168 4800
imp 4801 89
imp 2164 4802
imp 4803 89
= 2203 2538
imp 4805 89
imp 2172 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 2168 4811
imp 4812 89
imp 2201 4813
imp 4814 89
imp 4815 2291
imp 2603 4816
imp 4804 4817
imp 4792 4818
all 4819
all 4820
all 4821
all 4822
all 4823
all 4824
v n21
= 2174 4826
imp 4827 89
imp 2172 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 2168 4833
imp 4834 89
imp 2164 4835
imp 4836 89
= 2189 4793
imp 4838 89
imp 2172 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 2168 4844
imp 4845 89
imp 2187 4846
imp 4847 89
= 2203 2592
imp 4849 89
imp 2172 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 2168 4855
imp 4856 89
imp 2201 4857
imp 4858 89
imp 4859 2291
imp 4848 4860
imp 4837 4861
imp 2161 4862
all 4863
all 4864
all 4865
all 4866
all 4867
all 4868
all 4869
spec 4870 316 2658
spec 4825 402 4871
spec 4757 263 4872
spec 4661 127 4873
spec 4535 112 4874
spec 4407 17 4875
spec 4317 5 4876
spec 4256 1 4877
mp 2161 4878 2658
mp 2186 4879 2658
mp 2200 4880 2658
mp 2215 4881 2658
mp 2228 4882 2658
mp 2241 4883 2658
mp 2253 4884 2658
mp 2288 4221 4885
mp 2260 2658 2658
intro 4887
intro 4888
mp 3853 4886 4889
intro 4890
dne 4891
= 3720 316
imp 4893 89
all 4894
imp 4895 89
= 4543 407
imp 4897 89
all 4898
imp 4899 89
imp 4398 191
imp 4235 4901
imp 4900 4902
imp 3504 4903
= 4669 511
imp 4905 89
all 4906
imp 4907 89
= 3586 2317
imp 4909 89
imp 3585 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 3581 4915
imp 4916 89
imp 3577 4917
imp 4918 89
imp 4919 1706
imp 4908 4920
imp 3576 4921
all 4922
+ 4670 1
= 4924 112
imp 4925 89
all 4926
imp 4927 89
= 1361 2330
imp 4929 89
imp 1360 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 499 4935
imp 4936 89
imp 506 4937
imp 4938 89
imp 4939 1706
imp 4928 4940
imp 3635 4941
all 4942
all 4943
+ 4765 1
= 4945 112
imp 4946 89
all 4947
imp 4948 89
= 1361 2474
imp 4950 89
imp 1360 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 499 4956
imp 4957 89
imp 506 4958
imp 4959 89
imp 4960 1706
imp 4949 4961
imp 1672 4962
all 4963
all 4964
all 4965
spec 1713 2124 2658
spec 4966 316 4967
spec 4944 402 4968
spec 4923 263 4969
spec 4904 17 4970
mp 2161 4971 2658
= 3263 316
imp 4973 89
all 4974
imp 4975 89
= 3720 511
imp 4977 89
all 4978
imp 4979 89
= 4543 1873
imp 4981 89
all 4982
imp 4983 89
= 4543 5
imp 4985 89
all 4986
imp 4987 89
imp 3787 4988
imp 4984 4989
= 4669 17
imp 4991 89
all 4992
imp 4993 89
= 4669 5
imp 4995 89
all 4996
imp 4997 89
imp 108 4998
imp 4994 4999
all 5000
spec 125 3549 2658
spec 5001 407 5002
spec 4990 402 5003
mp 4980 5004 2658
= 3783 407
imp 5006 89
all 5007
imp 5008 89
+ 2204 1
= 5010 511
imp 5011 89
all 5012
imp 5013 89
imp 3681 3787
imp 4341 5015
imp 5014 5016
imp 1499 5017
+ 2124 1
= 5019 1873
imp 5020 89
all 5021
imp 5022 89
= 563 4417
imp 5024 89
all 5025
imp 5026 89
+ 4422 127
= 17 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5027 5033
imp 5034 89
imp 5035 89
imp 4414 5036
imp 5037 89
imp 5038 89
imp 243 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
= 337 3551
imp 5048 89
all 5049
imp 5050 89
+ 3556 112
= 17 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
imp 5059 89
imp 3548 5060
imp 5061 89
imp 5062 89
imp 243 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 108
imp 5047 5072
imp 5023 5073
imp 1499 5074
all 5075
+ 2175 1
= 5077 112
imp 5078 89
all 5079
imp 5080 89
= 563 4546
imp 5082 89
all 5083
imp 5084 89
+ 4551 127
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 89
imp 4542 5094
imp 5095 89
imp 5096 89
imp 243 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 3302
imp 5081 5106
imp 1499 5107
all 5108
all 5109
spec 3324 511 3325
spec 5110 316 5111
spec 5076 407 5112
spec 5018 402 5113
mp 1499 5114 3162
= 2366 1873
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 2461 89
= 8 511
imp 5122 89
all 5123
imp 5124 89
imp 5121 5125
spec 225 316 2658
spec 5126 511 5127
= 2575 2204
imp 5129 89
all 5130
imp 5131 89
spec 181 1873 2658
= 3263 2204
imp 5134 89
all 5135
imp 5136 89
= 2575 511
imp 5138 89
all 5139
imp 5140 89
= 3686 1873
imp 5142 89
all 5143
imp 5144 89
= 3686 5
imp 5146 89
all 5147
imp 5148 89
imp 3787 5149
imp 5145 5150
= 3720 17
imp 5152 89
all 5153
imp 5154 89
= 3720 5
imp 5156 89
all 5157
imp 5158 89
imp 108 5159
imp 5155 5160
all 5161
spec 125 2134 2658
spec 5162 407 5163
spec 5151 1873 5164
imp 2069 1492
imp 3709 1492
imp 5071 3728
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 3715 5172
imp 2074 5173
imp 5174 89
imp 5167 5175
imp 5176 89
imp 5177 89
imp 5166 5178
imp 5179 89
= 2133 2204
imp 5181 89
all 5182
imp 5183 89
imp 3819 5149
imp 5184 5185
imp 5180 5186
imp 2074 5187
imp 2069 4070
imp 4698 4070
= 8 2525
imp 5191 89
all 5192
imp 5193 89
= 4543 1626
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5194 5199
imp 5200 89
imp 5201 89
imp 3819 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 4703 5207
imp 2074 5208
imp 5209 89
imp 5190 5210
imp 5211 89
imp 5212 89
imp 5189 5213
imp 5214 89
imp 2088 5159
imp 3181 5216
imp 5215 5217
imp 2074 5218
all 5219
imp 2069 505
= 2175 0
imp 5222 505
= 311 2525
imp 5224 89
all 5225
imp 5226 89
imp 1644 1905
imp 5228 89
imp 5229 89
imp 243 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
= 8 2317
imp 5239 89
all 5240
imp 5241 89
= 4669 1626
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5242 5247
imp 5248 89
imp 5249 89
imp 5238 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5227 5255
imp 2074 5256
imp 5257 89
imp 5223 5258
imp 5259 89
imp 5260 89
imp 5221 5261
imp 5262 89
imp 2088 4988
imp 1945 5264
imp 5263 5265
imp 2074 5266
all 5267
all 5268
imp 5238 3366
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 945 5274
imp 2074 5275
imp 5276 89
imp 1872 5277
imp 5278 89
imp 5279 89
imp 5221 5280
imp 5281 89
imp 2088 1949
imp 1945 5283
imp 5282 5284
imp 2074 5285
all 5286
all 5287
all 5288
spec 1973 227 2658
spec 5289 1873 5290
spec 5269 316 5291
spec 5220 511 5292
spec 5188 407 5293
spec 92 227 2658
mp 2074 5294 5295
mp 3707 5296 2658
mp 5119 5297 2658
mp 3576 5298 2658
mp 5141 5165 5299
mp 5137 5300 2658
mp 5132 5133 5301
intro 5302
mp 5120 5128 5303
mp 5009 5115 5304
mp 3576 5305 2658
mp 2161 5306 2658
mp 4976 5005 5307
mp 4896 4972 5308
mp 2186 5309 2658
mp 2228 5310 2658
mp 505 4892 5311
= 3686 316
imp 5313 89
all 5314
imp 5315 89
= 3720 407
imp 5317 89
all 5318
imp 5319 89
imp 4309 191
imp 4249 5321
imp 5320 5322
imp 3504 5323
= 4543 511
imp 5325 89
all 5326
imp 5327 89
= 3586 2525
imp 5329 89
imp 3585 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 3581 5335
imp 5336 89
imp 3577 5337
imp 5338 89
imp 5339 1706
imp 5328 5340
imp 3576 5341
all 5342
= 4669 112
imp 5344 89
all 5345
imp 5346 89
imp 3752 1706
imp 5347 5348
imp 3635 5349
all 5350
all 5351
imp 1672 4941
all 5353
all 5354
all 5355
spec 1713 2204 2658
spec 5356 316 5357
spec 5352 402 5358
spec 5343 127 5359
spec 5324 5 5360
mp 2161 5361 2658
= 3686 511
imp 5363 89
all 5364
imp 5365 89
= 3720 1873
imp 5367 89
all 5368
imp 5369 89
imp 3787 5159
imp 5370 5371
= 4543 17
imp 5373 89
all 5374
imp 5375 89
imp 108 4988
imp 5376 5377
all 5378
spec 125 2574 2658
spec 5379 407 5380
spec 5372 402 5381
mp 5366 5382 2658
mp 4976 5383 5307
mp 5316 5362 5384
mp 2200 5385 2658
mp 2241 5386 2658
mp 400 5312 5387
refl 1
law 5389
subst 1688 1 0 5388 5390
subst 3474 1 51 3845 5391
mp 3469 3480 5392
mp 89 2658 5393
intro 5394
gen 5395
mp 3450 3468 5396
intro 5397
dne 5398
mp 89 2658 5399
intro 5400
gen 5401
mp 3450 3468 5402
intro 5403
dne 5404
mp 89 2658 5405
intro 5406
gen 5407
mp 3450 3468 5408
intro 5409
dne 5410
mp 89 2658 5411
intro 5412
gen 5413
mp 3447 3448 5414
intro 5415
dne 5416
mp 89 2658 5417
intro 5418
gen 5419
mp 3433 3434 5420
intro 5421
dne 5422
mp 89 2658 5423
intro 5424
gen 5425
mp 3404 3420 5426
intro 5427
dne 5428
mp 89 2658 5429
intro 5430
gen 5431
mp 3388 3391 5432
intro 5433
dne 5434
mp 89 2658 5435
intro 5436
gen 5437
mp 3381 3386 5438
intro 5439
dne 5440
intro 5441
imp 2307 89
imp 1949 89
imp 5444 562
spec 225 17 2658
spec 5445 1 5446
mp 5443 5447 2658
mp 458 5442 5448
intro 5449
dne 5450
intro 5451
intro 5452
intro 5453
intro 5454
gen 5455
gen 5456
gen 5457
gen 5458
gen 5459
mp 2316 3357 5460
intro 5461
spec 1987 1 2658
imp 1493 104
= 1522 5
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 1521 5469
imp 5470 89
imp 1499 5471
imp 5472 89
imp 5464 5473
imp 5474 89
imp 458 1446
imp 121 5476
spec 214 5 2658
spec 5477 51 5478
imp 310 89
imp 1253 89
imp 5481 1296
spec 225 51 2658
spec 5482 5 5483
= 1645 263
imp 5485 89
all 5486
imp 5487 89
spec 181 127 2658
* 112 227
+ 5490 1
= 5491 263
imp 5492 89
all 5493
imp 5494 89
= 1645 5490
imp 5496 89
all 5497
imp 5498 89
* 127 227
= 2959 5500
imp 5501 89
all 5502
imp 5503 89
+ 5500 1
= 5505 5
imp 5506 89
all 5507
imp 5508 89
= 2959 5
imp 5510 89
all 5511
imp 5512 89
imp 5509 5513
imp 5504 5514
= 3101 17
imp 5516 89
all 5517
imp 5518 89
= 3101 5
imp 5520 89
all 5521
imp 5522 89
imp 108 5523
imp 5519 5524
all 5525
* 17 227
spec 125 427 2658
spec 5526 5527 5528
spec 5515 127 5529
* 227 17
* 227 112
= 5532 1
+ 17 17
= 1 5490
= 5490 1
+ 51 51
* 17 5537
* 112 5537
= 5539 1
* 17 51
+ 5541 5541
* 112 51
+ 5543 5543
= 5544 1
+ 17 5541
+ 112 5543
= 5547 113
spec 53 17 2658
refl 5546
law 5550
subst 5548 5541 17 5549 5551
+ 1 5543
= 5544 5553
refl 5542
law 5555
subst 5554 5541 17 5549 5556
subst 5545 5546 5534 5552 5557
* 112 311
+ 5543 882
= 5559 5560
* 127 8
+ 1439 3088
= 5562 5563
all 5564
spec 74 17 2658
spec 5565 51 5566
spec 5561 51 5567
subst 5540 5542 5534 5558 5568
= 5490 882
= 1 5537
= 5537 1
+ 51 0
s 5573
= 5574 193
add0 51
law 5576
refl 5574
law 5578
subst 5575 5573 51 5577 5579
addS 51 0
law 5581
subst 5572 5574 227 5580 5582
refl 5537
law 5584
subst 5571 5537 227 5583 5585
refl 5527
law 5587
subst 5570 227 5537 5586 5588
subst 5536 5538 5534 5569 5589
subst 5535 5527 5534 5590 5588
* 5537 17
* 5537 112
= 5593 1
+ 2256 2256
+ 3873 3873
= 5596 1
+ 17 2256
+ 112 3873
= 5599 113
spec 56 17 2658
refl 5598
law 5602
subst 5600 2256 17 5601 5603
+ 1 3873
= 5596 5605
refl 5595
law 5607
subst 5606 2256 17 5601 5608
subst 5597 5598 5534 5604 5609
* 5537 1
+ 55 55
= 5611 5612
+ 51 5
* 5614 1
+ 55 59
= 5615 5616
all 5617
spec 80 51 2658
spec 5618 51 5619
spec 5613 17 5620
subst 5594 5595 5534 5610 5621
= 5532 798
refl 5531
law 5624
subst 5623 227 5537 5586 5625
subst 5533 5592 5534 5622 5626
subst 5533 5534 5527 5591 5627
= 1 5532
subst 5629 5531 5534 5627 5625
subst 5536 5534 5531 5630 5590
= 169 2365
imp 5632 89
all 5633
imp 5634 89
imp 5635 1641
all 5636
all 5637
* 263 227
s 5639
+ 5640 1
s 748
* 5642 5
s 5643
= 5641 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 5639
= 17 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 89
imp 5638 5658
imp 5659 89
imp 5660 89
imp 243 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
= 563 427
imp 5670 89
all 5671
imp 5672 89
imp 2069 1538
imp 1534 1538
= 337 2829
imp 5676 89
all 5677
imp 5678 89
+ 2834 112
= 17 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 5687 89
imp 2826 5688
imp 5689 89
imp 5690 89
imp 243 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
= 8 402
imp 5700 89
all 5701
imp 5702 89
= 2959 1626
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5703 5708
imp 5709 89
imp 5710 89
imp 5699 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 1852 5716
imp 2074 5717
imp 5718 89
imp 5675 5719
imp 5720 89
imp 5721 89
imp 5674 5722
imp 5723 89
imp 2069 1534
imp 2163 1534
= 311 402
imp 5727 89
all 5728
imp 5729 89
= 8 316
imp 5731 89
all 5732
imp 5733 89
= 3101 1626
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5734 5739
imp 5740 89
imp 5741 89
imp 2888 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5730 5747
imp 2074 5748
imp 5749 89
imp 5726 5750
imp 5751 89
imp 5752 89
imp 5725 5753
imp 5754 89
= 1645 531
imp 5756 89
all 5757
imp 5758 89
= 169 2132
imp 5760 89
all 5761
imp 5762 89
imp 5763 1641
all 5764
all 5765
s 2827
* 5767 5
s 5768
= 337 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 112
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
imp 5782 89
imp 5766 5783
imp 5784 89
imp 5785 89
imp 243 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 5513
imp 5759 5795
imp 5755 5796
imp 2074 5797
imp 2069 2163
= 8 407
imp 5800 89
all 5801
imp 5802 89
= 2366 1626
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5803 5808
imp 5809 89
imp 5810 89
imp 3017 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 2168 5816
imp 2074 5817
imp 5818 89
imp 2164 5819
imp 5820 89
imp 5821 89
imp 5799 5822
imp 5823 89
= 2959 17
imp 5825 89
all 5826
imp 5827 89
imp 2088 5523
imp 5828 5829
imp 5824 5830
imp 2074 5831
all 5832
imp 3505 505
= 2133 1626
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5125 5839
imp 5840 89
imp 5841 89
imp 5238 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 3510 5847
imp 2074 5848
imp 5849 89
imp 5834 5850
imp 5851 89
imp 5852 89
imp 5221 5853
imp 5854 89
= 2366 5
imp 5856 89
all 5857
imp 5858 89
imp 2088 5859
imp 1945 5860
imp 5855 5861
imp 2074 5862
all 5863
all 5864
spec 5289 127 5290
spec 5865 112 5866
spec 5833 336 5867
spec 5798 5527 5868
mp 2074 5869 5295
mp 5724 5870 2658
spec 92 336 2658
mp 5673 5871 5872
s 5490
+ 5874 1
= 5875 5769
imp 5876 89
all 5877
imp 5878 89
+ 5774 5490
= 17 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5879 5885
imp 5886 89
imp 5887 89
imp 5766 5888
imp 5889 89
imp 5890 89
imp 243 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5699 5899
imp 752 1641
all 5901
all 5902
= 5875 758
imp 5904 89
all 5905
imp 5906 89
+ 763 5490
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 5903 5916
imp 5917 89
imp 5918 89
imp 243 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 2088 5927
all 5928
spec 1248 227 2658
spec 5929 112 5930
spec 5900 17 5931
mp 1672 5932 2658
mp 5669 5873 5933
subst 5513 5527 5531 5631 5934
subst 5513 5531 5527 5628 5935
mp 5499 5530 5936
imp 310 5495
imp 5495 310
imp 5939 89
imp 5938 5940
+ 1429 1
= 5942 402
imp 5943 89
imp 1438 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 945 5949
imp 5950 89
imp 1872 5951
imp 5952 89
= 1440 402
imp 5954 89
all 5955
imp 5956 89
imp 458 5957
imp 5957 458
imp 5959 89
imp 5958 5960
imp 5961 89
imp 5953 5962
imp 945 5963
imp 1534 400
= 7 402
imp 5966 89
all 5967
imp 5968 89
* 263 17
+ 5970 1
= 5971 316
imp 5972 89
imp 5969 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 1852 5978
imp 5979 89
imp 5965 5980
imp 5981 89
+ 3128 1
= 5983 316
imp 5984 89
all 5985
imp 5986 89
imp 204 5987
imp 5987 204
imp 5989 89
imp 5988 5990
imp 5991 89
imp 5982 5992
imp 1852 5993
all 5994
= 1361 407
imp 5996 89
imp 1360 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 499 6002
imp 6003 89
imp 506 6004
imp 6005 89
all 3422
imp 6007 89
imp 204 6008
imp 6008 204
imp 6010 89
imp 6009 6011
imp 6012 89
imp 6006 6013
imp 499 6014
all 6015
all 6016
spec 2041 127 2658
spec 6017 17 6018
spec 5995 5 6019
spec 5964 227 6020
imp 5699 315
spec 3160 112 3163
spec 6022 17 6023
mp 1672 6024 2658
mp 499 6021 6025
mp 1687 6026 2658
mp 5938 2658 2658
intro 6028
intro 6029
mp 5941 6027 6030
intro 6031
dne 6032
mp 310 6033 2658
mp 5495 5937 6034
mp 5488 5489 6035
intro 6036
mp 5480 5484 6037
mp 303 5479 6038
+ 5543 1
= 6040 263
imp 6041 89
all 6042
imp 6043 89
imp 394 6044
imp 6044 394
imp 6046 89
imp 6045 6047
spec 5964 51 6020
mp 499 6049 6025
mp 1687 6050 2658
mp 6046 2658 2658
intro 6052
intro 6053
mp 6048 6051 6054
intro 6055
dne 6056
= 113 263
imp 6058 89
all 6059
imp 6060 89
= 6040 112
imp 6062 89
all 6063
imp 6064 89
* 127 51
+ 6066 1
= 6067 127
imp 6068 89
all 6069
imp 6070 89
= 6067 5
imp 6072 89
all 6073
imp 6074 89
imp 1117 6075
imp 6071 6076
* 263 51
+ 6078 1
= 6079 17
imp 6080 89
all 6081
imp 6082 89
= 6079 5
imp 6084 89
all 6085
imp 6086 89
imp 108 6087
imp 6083 6088
all 6089
spec 125 5541 2658
spec 6090 17 6091
spec 6077 127 6092
= 5541 17
= 5543 1
imp 6095 6075
spec 110 5541 2658
spec 6096 17 6097
mp 6094 6098 5549
mp 6065 6093 6099
= 1866 263
imp 6101 89
all 6102
imp 6103 89
= 128 402
imp 6105 89
all 6106
imp 6107 89
= 3189 5
imp 6109 89
all 6110
imp 6111 89
imp 6112 1117
imp 6108 6113
= 1866 17
imp 6115 89
all 6116
imp 6117 89
imp 108 3113
imp 6118 6119
all 6120
spec 125 17 2658
spec 6121 127 6122
spec 6114 127 6123
imp 5699 5703
imp 6104 6125
imp 5755 6126
imp 5730 6127
= 25 402
imp 6129 89
all 6130
imp 6131 89
imp 2088 5734
imp 6132 6133
imp 5824 6134
imp 2168 6135
all 6136
imp 2088 5803
imp 956 6138
imp 5855 6139
imp 3510 6140
all 6141
all 6142
imp 2088 562
imp 956 6144
imp 5282 6145
imp 945 6146
all 6147
all 6148
all 6149
spec 2063 227 2658
spec 6150 127 6151
spec 6143 112 6152
spec 6137 112 6153
spec 6128 17 6154
= 0 127
imp 6156 89
= 2 263
imp 6158 89
all 6159
imp 6160 89
spec 3770 127 3771
spec 97 127 2658
mp 6161 6162 6163
subst 191 0 127 2658 3830
mp 1534 2658 6165
intro 6166
mp 6157 6164 6167
mp 1852 6155 6168
mp 5724 6169 2658
mp 3100 6170 3168
mp 1672 6171 2658
mp 6061 6124 6172
= 127 127
= 263 1
imp 6175 6112
spec 110 127 2658
spec 6176 127 6177
refl 127
law 6179
mp 6174 6178 6180
mp 6104 6173 6181
mp 6061 6100 6182
mp 6044 6057 6183
mp 394 6039 6184
subst 5475 5 51 6185 2658
mp 1986 5463 6186
intro 6187
intro 6188
intro 6189
gen 6190
gen 6191
gen 6192
intro 6193
intro 6194
gen 6195
gen 6196
mp 2119 5462 6197
intro 6198
imp 1870 89
= 228 402
imp 6201 89
all 6202
imp 6203 89
= 3189 51
imp 6205 89
all 6206
imp 6207 89
imp 6208 1538
* 5 2204
s 6210
+ 6211 1
= 6212 269
imp 6213 89
all 6214
imp 6215 89
+ 274 6210
= 127 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 262 6224
imp 2823 6225
all 6226
all 6227
imp 6228 5688
imp 6229 89
imp 6230 89
imp 243 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
= 2959 317
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 5703 6244
imp 6245 89
imp 6246 89
imp 6239 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 1852 6252
imp 6204 6253
imp 6254 89
imp 5675 6255
imp 6256 89
imp 6257 89
imp 6209 6258
imp 6259 89
= 113 127
imp 6261 89
all 6262
imp 6263 89
imp 510 1889
all 6265
all 6266
imp 6267 547
imp 6268 89
imp 6269 89
imp 243 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 1920
imp 6264 6279
imp 6260 6280
imp 1852 6281
imp 6204 6282
= 228 316
imp 6284 89
all 6285
imp 6286 89
= 3195 51
imp 6288 89
all 6289
imp 6290 89
imp 6291 1534
* 5 2124
s 6293
+ 6294 1
= 6295 269
imp 6296 89
all 6297
imp 6298 89
+ 274 6293
= 127 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6299 6305
imp 6306 89
imp 262 6307
imp 2858 6308
all 6309
all 6310
imp 6311 2877
imp 6312 89
imp 6313 89
imp 243 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
= 3101 408
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 5734 6327
imp 6328 89
imp 6329 89
imp 6322 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 5730 6335
imp 6287 6336
imp 6337 89
imp 5726 6338
imp 6339 89
imp 6340 89
imp 6292 6341
imp 6342 89
= 25 263
imp 6344 89
all 6345
imp 6346 89
imp 406 6225
all 6348
all 6349
imp 6350 443
imp 6351 89
imp 6352 89
imp 243 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 5703
imp 6347 6362
imp 6343 6363
imp 5730 6364
imp 6287 6365
all 6366
= 228 407
imp 6368 89
all 6369
imp 6370 89
= 3229 51
imp 6372 89
all 6373
imp 6374 89
imp 6375 505
imp 2162 505
* 5 2175
s 6378
+ 6379 1
= 6380 269
imp 6381 89
all 6382
imp 6383 89
+ 274 6378
= 127 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 262 6392
imp 1625 6393
all 6394
all 6395
imp 6396 1905
imp 6397 89
imp 6398 89
imp 243 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
= 2366 512
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 5803 6412
imp 6413 89
imp 6414 89
imp 6407 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 2168 6420
imp 6371 6421
imp 6422 89
imp 6377 6423
imp 6424 89
imp 6425 89
imp 6376 6426
imp 6427 89
imp 406 6308
all 6429
all 6430
imp 6431 443
imp 6432 89
imp 6433 89
imp 243 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 5734
imp 956 6443
imp 6428 6444
imp 2168 6445
imp 6371 6446
all 6447
all 6448
= 228 511
imp 6450 89
all 6451
imp 6452 89
= 3263 51
imp 6454 89
all 6455
imp 6456 89
imp 6457 505
* 5 2525
s 6459
+ 6460 1
= 6461 269
imp 6462 89
all 6463
imp 6464 89
+ 274 6459
= 127 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 262 6473
imp 1625 6474
all 6475
all 6476
imp 6477 1905
imp 6478 89
imp 6479 89
imp 243 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
= 1645 1874
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 1920 6493
imp 6494 89
imp 6495 89
imp 6488 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 945 6501
imp 6453 6502
imp 6503 89
imp 1872 6504
imp 6505 89
imp 6506 89
imp 6458 6507
imp 6508 89
imp 406 6393
all 6510
all 6511
imp 6512 443
imp 6513 89
imp 6514 89
imp 243 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 562
imp 956 6524
imp 6509 6525
imp 945 6526
imp 6453 6527
all 6528
all 6529
all 6530
spec 2051 127 2658
spec 6531 112 6532
spec 6449 17 6533
spec 6367 5 6534
spec 6283 1 6535
imp 6112 89
imp 6537 5969
spec 221 127 2658
spec 6538 51 6539
mp 6200 6540 2658
mp 1865 6536 6541
mp 945 6542 2658
mp 1941 6543 2658
mp 956 6544 2658
mp 1766 6545 2658
mp 562 2658 6546
intro 6547
imp 247 527
all 6549
all 6550
imp 6551 350
imp 6552 89
imp 6553 89
imp 243 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 247 1889
all 6563
all 6564
imp 6565 350
imp 6566 89
imp 6567 89
imp 243 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 721
spec 723 127 2658
spec 6577 1 6578
imp 1069 1889
all 6580
all 6581
* 336 5
s 6583
= 563 6584
imp 6585 89
all 6586
imp 6587 89
* 1 6584
+ 6589 127
= 17 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6588 6595
imp 6596 89
imp 6597 89
imp 6582 6598
imp 6599 89
imp 6600 89
imp 243 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
= 25 0
imp 6610 89
all 6611
imp 6612 89
spec 2053 5 2658
imp 6208 191
imp 1534 191
imp 6361 6247
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 1852 6621
imp 6204 6622
imp 6623 89
imp 6616 6624
imp 6625 89
imp 6626 89
imp 6615 6627
imp 6628 89
imp 6629 191
imp 6208 6630
imp 6291 191
= 337 408
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 458 6637
imp 6638 89
imp 6639 89
imp 6442 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 394 6645
imp 6287 6646
imp 6647 89
imp 401 6648
imp 6649 89
imp 6650 89
imp 6632 6651
imp 6652 89
imp 6653 191
imp 6291 6654
all 6655
spec 2058 127 2658
spec 6656 112 6657
spec 6631 17 6658
mp 1870 6659 2658
mp 1941 6660 2658
subst 121 17 0 6661 2658
mp 6613 6614 6662
subst 6609 5 0 6663 2658
mp 6562 6579 6664
subst 1688 1 51 6665 5390
subst 1920 51 1 6666 2658
mp 562 2658 6667
intro 6668
mp 6200 6548 6669
intro 6670
dne 6671
intro 6672
intro 6673
intro 6674
intro 6675
gen 6676
gen 6677
gen 6678
gen 6679
gen 6680
mp 2064 6199 6681
intro 6682
mp 399 2658 2658
intro 6684
intro 6685
mp 479 2658 6686
intro 6687
dne 6688
mp 398 6689 2658
intro 6690
intro 6691
gen 6692
gen 6693
gen 6694
mp 2059 6683 6695
intro 6696
spec 214 1 2658
spec 213 0 6698
mp 1306 6699 2658
spec 97 1 2658
mp 97 6700 6701
intro 6702
gen 6703
mp 2054 6697 6704
intro 6705
imp 6629 6621
imp 1852 6707
imp 6204 6708
imp 6653 6645
imp 394 6710
imp 6287 6711
all 6712
spec 485 127 2658
spec 6713 112 6714
spec 6709 17 6715
mp 1865 6716 2658
mp 945 6717 2658
mp 1941 6718 2658
imp 108 1117
imp 3175 6720
all 6721
spec 125 5 2658
spec 6722 1 6723
spec 123 127 6724
imp 6267 1735
imp 6726 89
imp 6727 89
imp 243 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
= 128 263
imp 6737 89
all 6738
imp 6739 89
imp 1625 6225
all 6741
all 6742
imp 6743 1661
imp 6744 89
imp 6745 89
imp 243 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6239 121
imp 6754 6755
imp 6740 6756
imp 2168 6757
= 1866 402
imp 6759 89
all 6760
imp 6761 89
imp 2823 6308
all 6763
all 6764
= 563 2829
imp 6766 89
all 6767
imp 6768 89
+ 2834 127
= 17 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6769 6775
imp 6776 89
imp 6777 89
imp 6765 6778
imp 6779 89
imp 6780 89
imp 243 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6322 108
imp 6789 6790
imp 6762 6791
imp 3510 6792
all 6793
= 3189 112
imp 6795 89
all 6796
imp 6797 89
imp 2858 6393
all 6799
all 6800
= 563 2863
imp 6802 89
all 6803
imp 6804 89
+ 2868 127
= 17 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 89
imp 6801 6814
imp 6815 89
imp 6816 89
imp 243 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 510 6393
all 6826
all 6827
imp 6828 547
imp 6829 89
imp 6830 89
imp 243 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 108
imp 6825 6840
imp 6798 6841
imp 3581 6842
all 6843
all 6844
imp 6477 1829
imp 6846 89
imp 6847 89
imp 243 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 510 6474
all 6857
all 6858
imp 6859 547
imp 6860 89
imp 6861 89
imp 243 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 108
imp 6856 6871
imp 132 6872
imp 3782 6873
all 6874
all 6875
all 6876
spec 1860 263 2658
spec 6877 17 6878
spec 6845 112 6879
spec 6794 5 6880
spec 6758 1 6881
imp 1253 315
imp 1499 6883
spec 3792 227 3793
spec 6884 263 6885
spec 102 51 2658
mp 1499 6886 6887
mp 6204 6888 2658
mp 5730 6882 6889
mp 6264 6890 2658
mp 6736 6891 2658
mp 1916 6892 2658
mp 108 6725 6893
mp 1920 6894 2658
intro 6895
mp 1924 2658 2658
intro 6897
intro 6898
mp 1926 2658 6899
intro 6900
dne 6901
mp 1924 6896 6902
intro 6903
mp 1920 2658 2658
intro 6905
intro 6906
mp 1926 2658 6907
intro 6908
dne 6909
mp 1920 6904 6910
intro 6911
mp 1927 2658 2658
intro 6913
intro 6914
mp 1929 2658 6915
intro 6916
dne 6917
mp 1927 6912 6918
intro 6919
mp 1916 2658 2658
intro 6921
intro 6922
mp 1929 2658 6923
intro 6924
dne 6925
mp 1916 6920 6926
intro 6927
mp 1930 6928 2658
mp 6347 2658 6929
intro 6930
gen 6931
mp 1932 6719 6932
intro 6933
dne 6934
intro 6935
intro 6936
intro 6937
intro 6938
intro 6939
gen 6940
gen 6941
gen 6942
gen 6943
gen 6944
mp 2052 6706 6945
intro 6946
all 1363
imp 6948 89
= 1604 934
imp 6950 89
all 6951
imp 6952 89
= 147 1429
imp 6954 89
all 6955
imp 6956 89
= 5942 5
imp 6958 89
all 6959
imp 6960 89
= 147 5
imp 6962 89
all 6963
imp 6964 89
imp 6961 6965
imp 6957 6966
+ 1775 1
= 6968 17
imp 6969 89
all 6970
imp 6971 89
= 6968 5
imp 6973 89
all 6974
imp 6975 89
imp 108 6976
imp 6972 6977
all 6978
spec 125 70 2658
spec 6979 69 6980
spec 6967 112 6981
= 113 112
imp 6983 89
all 6984
imp 6985 89
= 147 1439
imp 6987 89
all 6988
imp 6989 89
imp 108 6990
imp 3100 6991
= 5971 3128
imp 6993 89
all 6994
imp 6995 89
imp 108 6996
imp 6104 6997
all 6998
+ 1539 1
= 7000 148
imp 7001 89
all 7002
imp 7003 89
imp 108 7004
imp 6798 7005
all 7006
all 7007
spec 157 17 2658
spec 7008 17 7009
spec 6999 1 7010
spec 6992 5 7011
spec 92 17 2658
mp 6986 7012 7013
mp 204 7014 2658
mp 6953 6982 7015
imp 1444 89
all 7017
imp 7018 89
imp 945 7019
imp 7020 89
imp 3358 7021
imp 7022 89
all 1442
imp 7024 89
imp 7023 7025
= 1343 402
imp 7027 89
imp 1000 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 394 7033
imp 7034 89
imp 401 7035
imp 7036 89
all 7028
imp 7038 89
imp 7037 7039
all 7040
spec 2006 112 2658
spec 7041 17 7042
spec 7026 5 7043
mp 1372 7044 2658
mp 6949 7016 7045
intro 7046
mp 2032 2658 7047
= 563 127
imp 7049 89
all 7050
imp 7051 89
spec 181 112 2658
= 563 148
imp 7054 89
all 7055
imp 7056 89
= 1645 146
imp 7058 89
all 7059
imp 7060 89
imp 6965 2123
imp 7061 7062
imp 108 5513
imp 5828 7064
all 7065
spec 125 336 2658
spec 7066 70 7067
spec 7063 112 7068
* 112 168
+ 7070 1
= 7071 148
imp 7072 89
all 7073
imp 7074 89
= 563 7070
imp 7076 89
all 7077
imp 7078 89
* 127 336
= 1645 7080
imp 7081 89
all 7082
imp 7083 89
+ 7080 1
= 7085 5
imp 7086 89
all 7087
imp 7088 89
imp 7089 2123
imp 7084 7090
spec 7066 2020 7067
spec 7091 70 7092
* 127 6
= 1645 7094
imp 7095 89
all 7096
imp 7097 89
imp 7023 7098
imp 945 7099
= 2959 2020
imp 7101 89
all 7102
imp 7103 89
imp 7037 7104
imp 394 7105
all 7106
spec 2028 112 2658
spec 7107 17 7108
spec 7100 5 7109
mp 499 7110 2658
mp 1372 7111 2658
mp 7079 7093 7112
= 7085 1439
imp 7114 89
all 7115
imp 7116 89
imp 2307 7117
imp 3100 7118
spec 6999 6 7010
spec 7119 1 7120
mp 6986 7121 7013
imp 204 89
spec 221 1 2658
spec 220 5 7124
mp 7123 7125 2658
mp 186 7122 7126
mp 7075 7113 7127
mp 7057 7069 7128
mp 2031 7129 2658
mp 7052 7053 7130
intro 7131
dne 7132
intro 7133
mp 2033 7048 7134
intro 7135
intro 7136
intro 7137
gen 7138
gen 7139
gen 7140
gen 7141
mp 2042 6947 7142
intro 7143
mp 1378 2658 2658
intro 7145
intro 7146
mp 1380 2658 7147
intro 7148
dne 7149
mp 394 7150 2658
+ 5 934
s 7152
+ 7153 1
= 7154 7070
imp 7155 89
all 7156
imp 7157 89
= 563 7153
imp 7159 89
all 7160
imp 7161 89
+ 17 1429
s 7163
= 1645 7164
imp 7165 89
all 7166
imp 7167 89
+ 7164 1
= 7169 5
imp 7170 89
all 7171
imp 7172 89
imp 7173 2123
imp 7168 7174
+ 1 69
s 7176
spec 7066 7177 7067
spec 7175 2020 7178
= 336 7177
= 427 1
imp 7181 2123
spec 110 336 2658
spec 7182 7177 7183
= 427 193
= 127 1
= 1020 1
+ 1 1307
= 1 7152
= 7152 8
= 882 798
spec 66 17 2658
spec 7191 5 7192
refl 7176
law 7194
subst 7190 69 1307 7193 7195
subst 7189 7176 7188 7196 7195
+ 1307 1
+ 2665 1
+ 1 2665
= 7199 7200
spec 15 1307 2658
spec 7201 1 7202
= 1020 13
refl 1343
law 7205
subst 7204 69 1307 7193 7206
subst 7187 7198 7188 7203 7207
subst 7187 7188 7176 7197 7208
= 1 1020
subst 7210 1343 112 2658 7206
subst 7186 1343 7176 7209 7211
refl 336
law 7213
subst 7185 112 7176 7212 7214
mp 7180 7184 7215
mp 7162 7179 7216
+ 112 934
+ 7218 1
= 7219 7070
imp 7220 89
all 7221
imp 7222 89
= 7154 7218
imp 7224 89
all 7225
imp 7226 89
+ 127 1429
= 7169 7228
imp 7229 89
all 7230
imp 7231 89
+ 7228 1
= 7233 5
imp 7234 89
all 7235
imp 7236 89
imp 7237 7173
imp 7232 7238
* 263 127
+ 112 7240
s 7241
+ 7242 1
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
+ 17 69
spec 125 7177 2658
spec 7254 7255 7256
spec 7239 2020 7257
= 1361 934
imp 7259 89
all 7260
imp 7261 89
= 169 127
imp 7263 89
all 7264
imp 7265 89
+ 127 5
= 7169 7267
imp 7268 89
all 7269
imp 7270 89
imp 6961 7271
imp 7266 7272
+ 112 17
s 7274
+ 7275 1
= 7276 1037
imp 7277 89
all 7278
imp 7279 89
imp 108 7280
imp 1428 7281
all 7282
spec 2018 1 2658
spec 2017 17 7284
spec 7283 69 7285
spec 7273 69 7286
mp 1000 7287 2658
spec 92 69 2658
mp 7262 7288 7289
mp 7227 7258 7290
= 7255 2020
= 7218 1
imp 7293 7237
spec 110 7255 2658
spec 7294 2020 7295
+ 1307 17
= 1 7070
= 7070 1
* 17 5614
+ 51 17
* 112 7301
= 7302 1
+ 17 1307
+ 1 112
= 113 7305
spec 15 17 2658
spec 7306 1307 7307
+ 5541 69
+ 5543 934
= 7310 1
= 7218 113
refl 7255
law 7313
subst 7312 69 1307 7193 7314
+ 1 934
= 7310 7316
refl 7309
law 7318
subst 7317 5541 17 5549 7319
subst 7311 7255 7304 7315 7320
spec 5561 5 5567
subst 7303 7309 7304 7321 7322
subst 7303 7304 7297 7308 7323
= 7070 882
= 168 1
+ 5 51
= 25 42
spec 15 5 2658
spec 7328 51 7329
+ 17 51
= 1 7331
= 7331 1
+ 5 0
s 7334
+ 17 0
s 7336
= 7337 193
add0 5
law 7339
refl 7335
law 7341
subst 7338 7334 5 7340 7342
addS 5 0
law 7344
subst 7333 7335 6 7343 7345
refl 7327
law 7347
subst 7332 7327 6 7346 7348
subst 7326 7327 5614 7330 7349
refl 2020
law 7351
subst 7325 6 5614 7350 7352
subst 7299 7300 7297 7324 7353
subst 7298 2020 7297 7354 7352
subst 7293 7304 7297 7308 7315
subst 7293 7297 2020 7355 7356
mp 7292 7296 7357
mp 7223 7291 7358
mp 7158 7217 7359
intro 7360
mp 1344 2658 2658
intro 7362
intro 7363
mp 1346 2658 7364
intro 7365
dne 7366
mp 1344 7361 7367
intro 7368
mp 1000 2658 2658
intro 7370
intro 7371
mp 1346 2658 7372
intro 7373
dne 7374
mp 1000 7369 7375
intro 7376
mp 1347 7377 2658
mp 7079 2658 7378
intro 7379
gen 7380
mp 1349 7151 7381
intro 7382
dne 7383
intro 7384
intro 7385
gen 7386
gen 7387
gen 7388
mp 2029 7144 7389
intro 7390
+ 427 17
+ 7392 1
= 7393 135
imp 7394 89
all 7395
imp 7396 89
= 2009 7392
imp 7398 89
all 7399
imp 7400 89
+ 263 112
s 7402
+ 7403 1
+ 531 112
= 7404 7405
imp 7406 89
all 7407
imp 7408 89
+ 7405 1
= 7410 5
imp 7411 89
all 7412
imp 7413 89
= 7404 5
imp 7415 89
all 7416
imp 7417 89
imp 7414 7418
imp 7409 7419
+ 1779 1
= 7421 17
imp 7422 89
all 7423
imp 7424 89
= 7421 5
imp 7426 89
all 7427
imp 7428 89
imp 108 7429
imp 7425 7430
all 7431
+ 336 5
s 135
spec 125 7434 2658
spec 7432 7433 7435
spec 7420 25 7436
= 7434 7433
= 2008 1
imp 7439 7418
spec 110 7434 2658
spec 7440 7433 7441
= 1 7392
s 128
= 563 7444
spec 11 112 2658
spec 7445 5 7446
refl 7433
law 7448
subst 7443 7433 7434 7447 7449
mp 7438 7442 7450
mp 7401 7437 7451
= 1645 127
imp 7453 89
all 7454
imp 7455 89
= 7410 7267
imp 7457 89
all 7458
imp 7459 89
imp 121 7460
imp 7456 7461
= 2959 263
imp 7463 89
all 7464
imp 7465 89
+ 748 17
+ 7467 1
= 7468 1037
imp 7469 89
all 7470
imp 7471 89
imp 108 7472
imp 7466 7473
all 7474
+ 2827 17
+ 7476 1
= 7477 135
imp 7478 89
all 7479
imp 7480 89
imp 108 7481
imp 3105 7482
all 7483
all 7484
spec 144 336 2658
spec 7485 17 7486
spec 7475 5 7487
spec 7462 1 7488
mp 840 7489 2658
mp 108 7490 2658
mp 7397 7452 7491
intro 7492
intro 7493
gen 7494
gen 7495
gen 7496
gen 7497
mp 2019 7391 7498
intro 7499
imp 1400 89
all 7501
spec 3466 5 3467
spec 1363 1 2658
= 5942 263
imp 7505 89
imp 1438 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 945 7511
imp 7512 89
imp 1872 7513
imp 7514 89
imp 1538 3451
+ 3088 5
= 7517 263
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 1360 7522
imp 7523 89
imp 945 7524
imp 7525 89
imp 7516 7526
imp 7527 89
imp 7528 1362
imp 7515 7529
= 5971 402
imp 7531 89
imp 5969 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 1852 7537
imp 7538 89
imp 5965 7539
imp 7540 89
imp 1534 1561
* 263 1
+ 7543 5
= 7544 402
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 1438 7549
imp 7550 89
imp 1852 7551
imp 7552 89
imp 7542 7553
imp 7554 89
imp 7555 1441
imp 7541 7556
all 7557
= 1361 316
imp 7559 89
imp 1360 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 499 7565
imp 7566 89
imp 506 7567
imp 7568 89
imp 505 1556
= 1389 316
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 1000 7575
imp 7576 89
imp 499 7577
imp 7578 89
imp 7570 7579
imp 7580 89
imp 7581 7027
imp 7569 7582
all 7583
all 7584
spec 2000 112 2658
spec 7585 17 7586
spec 7558 5 7587
spec 7530 1 7588
mp 1372 7589 2658
mp 1400 7590 2658
mp 1344 7504 7591
intro 7592
mp 6949 2658 7593
intro 7594
gen 7595
mp 7502 7503 7596
intro 7597
dne 7598
intro 7599
gen 7600
gen 7601
gen 7602
mp 2007 7500 7603
intro 7604
imp 505 89
imp 7528 1365
imp 7515 7607
imp 945 7608
imp 7555 1444
imp 7541 7610
imp 1852 7611
all 7612
imp 7581 7030
imp 7569 7614
imp 499 7615
all 7616
all 7617
spec 1994 112 2658
spec 7618 17 7619
spec 7613 5 7620
spec 7609 1 7621
= 0 17
imp 7623 89
= 2 112
imp 7625 89
all 7626
imp 7627 89
spec 3770 17 3771
spec 97 17 2658
mp 7628 7629 7630
subst 191 0 17 2658 3830
mp 505 2658 7632
intro 7633
mp 7624 7631 7634
mp 499 7622 7635
mp 1372 7636 2658
mp 1400 7637 2658
mp 1346 7638 7364
intro 7639
dne 7640
mp 1344 2658 7641
intro 7642
mp 1388 2658 2658
intro 7644
intro 7645
mp 1399 2658 7646
intro 7647
dne 7648
mp 505 7649 2658
spec 3 1 2658
= 934 1
* 0 5
spec 49 5 2658
* 1 17
= 934 7655
refl 69
law 7657
subst 7656 17 0 2658 7658
subst 7652 7653 0 7654 7659
subst 7204 69 0 7660 7206
subst 7187 2 1 7651 7661
subst 7187 1 112 7650 7662
mp 1344 2658 7663
intro 7664
mp 7606 7643 7665
intro 7666
dne 7667
intro 7668
intro 7669
gen 7670
gen 7671
gen 7672
gen 7673
mp 2001 7605 7674
intro 7675
mp 1369 2658 2658
intro 7677
intro 7678
mp 1371 2658 7679
intro 7680
dne 7681
mp 499 7682 2658
= 1020 127
imp 7684 89
imp 7266 7685
imp 7686 89
+ 3088 17
= 7688 263
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7266 7693
imp 7694 89
imp 1428 7690
imp 7696 89
+ 7240 1
= 7698 402
imp 7699 89
imp 5969 7700
imp 7701 89
= 112 1
= 5 17
imp 7704 89
imp 7703 7705
+ 1429 5
= 7707 263
imp 7708 89
imp 1069 7709
imp 7710 89
= 337 402
imp 7712 89
all 7713
imp 7714 89
+ 7240 17
= 7716 402
imp 7717 89
imp 7715 7718
imp 7719 89
= 5983 402
imp 7721 89
imp 5969 7722
imp 7723 89
= 127 5
imp 7725 1447
imp 7726 89
imp 7724 7727
imp 7720 7728
= 563 316
imp 7730 89
all 7731
imp 7732 89
+ 2668 112
= 7734 316
imp 7735 89
imp 7733 7736
imp 7737 89
= 7 316
imp 7739 89
all 7740
imp 7741 89
* 402 5
+ 7743 1
= 7744 316
imp 7745 89
imp 7742 7746
imp 7747 89
= 263 5
imp 7703 89
imp 7749 7750
imp 7751 89
imp 7748 7752
imp 7738 7753
all 7754
= 337 407
imp 7756 89
all 7757
imp 7758 89
+ 2173 17
= 7760 407
imp 7761 89
imp 7759 7762
imp 7763 89
+ 1535 1
= 7765 407
imp 7766 89
imp 2172 7767
imp 7768 89
= 402 5
imp 7770 1447
imp 7771 89
imp 7769 7772
imp 7764 7773
all 7774
all 7775
= 337 511
imp 7777 89
all 7778
imp 7779 89
+ 2925 17
= 7781 511
imp 7782 89
imp 7780 7783
imp 7784 89
* 407 5
+ 7786 1
= 7787 511
imp 7788 89
imp 3514 7789
imp 7790 89
imp 7791 1449
imp 7785 7792
all 7793
all 7794
all 7795
= 1430 1873
imp 7797 89
imp 1428 7798
imp 7799 89
= 1440 1873
imp 7801 89
imp 1438 7802
imp 7803 89
imp 7804 1449
imp 7800 7805
all 7806
all 7807
all 7808
all 7809
spec 1456 263 2658
spec 7810 127 7811
spec 7796 112 7812
spec 7776 5 7813
spec 7755 1 7814
spec 7729 17 7815
mp 7711 7816 2658
mp 7697 7817 2658
mp 7704 2658 2658
intro 7819
intro 7820
mp 7706 7818 7821
intro 7822
dne 7823
subst 7702 5 17 7824 2658
intro 7825
mp 1428 2658 2658
mp 7689 7827 2658
intro 7828
mp 7697 7826 7829
mp 1434 2658 7830
intro 7831
gen 7832
mp 7691 2658 7833
intro 7834
dne 7835
intro 7836
mp 7692 2658 2658
intro 7838
intro 7839
mp 7694 2658 7840
intro 7841
dne 7842
mp 7692 7837 7843
intro 7844
mp 7266 2658 2658
intro 7846
intro 7847
mp 7694 2658 7848
intro 7849
dne 7850
mp 7266 7845 7851
intro 7852
imp 1538 2229
imp 945 7695
imp 7855 89
imp 7854 7856
mp 7855 2658 2658
intro 7858
intro 7859
mp 7857 2658 7860
intro 7861
dne 7862
mp 945 7863 2658
mp 7695 7853 7864
intro 7865
mp 1362 2658 2658
intro 7867
intro 7868
mp 1364 2658 7869
intro 7870
dne 7871
mp 1362 7866 7872
intro 7873
mp 1360 2658 2658
intro 7875
intro 7876
mp 1364 2658 7877
intro 7878
dne 7879
mp 1360 7874 7880
intro 7881
mp 1365 7882 2658
mp 7687 2658 7883
intro 7884
gen 7885
mp 1367 7683 7886
intro 7887
dne 7888
intro 7889
intro 7890
intro 7891
gen 7892
gen 7893
gen 7894
gen 7895
mp 1995 7676 7896
intro 7897
= 51 51
imp 1493 7899
+ 1504 51
= 7901 51
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 2074 7906
imp 7907 89
imp 1499 7908
imp 7909 89
imp 7900 7910
imp 7911 89
imp 1493 1549
= 1522 51
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 1521 7918
imp 7919 89
imp 1499 7920
imp 7921 89
imp 7913 7922
imp 7923 89
imp 1986 104
imp 7924 7925
all 7926
imp 505 1549
= 1460 51
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 1201 7933
imp 7934 89
imp 499 7935
imp 7936 89
imp 7928 7937
imp 7938 89
= 1389 51
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 1000 7944
imp 7945 89
imp 499 7946
imp 7947 89
imp 3885 7948
imp 7949 89
imp 7950 104
imp 7939 7951
all 7952
all 7953
spec 1476 51 2658
spec 7954 227 7955
spec 7927 1 7956
spec 7926 51 7957
mp 1986 7958 2658
* 227 0
+ 7960 51
= 7961 51
imp 7962 89
imp 2074 7963
imp 7964 89
+ 7960 1
= 7966 51
imp 7967 89
imp 1693 7968
imp 7969 89
imp 7970 1986
* 227 5
+ 7972 1
= 7973 51
imp 7974 89
imp 1693 7975
imp 7976 89
imp 7977 1986
all 7978
= 1343 51
imp 7980 89
imp 1000 7981
imp 7982 89
imp 7983 7950
all 7984
all 7985
spec 1404 51 2658
spec 7986 227 7987
spec 7979 0 7988
spec 7971 51 7989
= 228 6
imp 7991 89
all 7992
imp 7993 89
imp 315 7994
spec 175 51 2658
spec 7995 51 7996
spec 92 51 2658
mp 3473 7997 7998
mp 2074 2658 7999
= 7961 1
+ 0 51
spec 3 51 2658
+ 1 51
= 7961 8004
= 7960 1
* 5537 0
mul0 5537
law 8008
* 1 0
= 7960 8010
refl 7960
law 8012
subst 8011 227 5537 5586 8013
subst 8006 8007 0 8009 8014
refl 7961
law 8016
subst 8005 7960 0 8015 8017
subst 8001 8002 51 8003 8018
mp 7962 8000 8019
intro 8020
mp 7965 7990 8021
mp 7912 7959 8022
intro 8023
gen 8024
mp 1988 7898 8025
intro 8026
imp 562 89
spec 220 112 7124
= 337 112
imp 8030 89
all 8031
imp 8032 89
spec 181 17 2658
imp 121 1949
imp 840 8035
= 1645 17
imp 8037 89
all 8038
imp 8039 89
imp 108 2123
imp 8040 8041
all 8042
spec 125 168 2658
spec 8043 5 8044
spec 8036 17 8045
mp 1945 8046 2658
imp 1920 6264
imp 6278 8048
imp 6260 8049
imp 6204 8050
imp 5703 6347
imp 6361 8052
imp 6343 8053
imp 6287 8054
all 8055
imp 5734 956
imp 6442 8057
imp 6428 8058
imp 6371 8059
all 8060
all 8061
imp 6523 1960
imp 6509 8063
imp 6453 8064
all 8065
all 8066
all 8067
spec 1967 127 2658
spec 8068 112 8069
spec 8062 17 8070
spec 8056 5 8071
spec 8051 1 8072
mp 1865 8073 2658
mp 1941 8074 2658
mp 1766 8075 2658
mp 562 8076 2658
mp 956 8047 8077
mp 8033 8034 8078
intro 8079
mp 8028 8029 8080
intro 8081
intro 8082
intro 8083
intro 8084
gen 8085
gen 8086
gen 8087
gen 8088
gen 8089
mp 1974 8027 8090
intro 8091
imp 1945 89
spec 5445 5 5446
spec 7066 1 7067
spec 8042 112 8095
imp 6278 2123
imp 840 8097
imp 6260 8098
imp 1852 8099
imp 6204 8100
imp 6361 5513
imp 8040 8102
imp 6343 8103
imp 5730 8104
imp 6287 8105
all 8106
imp 6442 5523
imp 1945 8108
imp 6428 8109
imp 2168 8110
imp 6371 8111
all 8112
all 8113
imp 6523 1949
imp 1945 8115
imp 6509 8116
imp 945 8117
imp 6453 8118
all 8119
all 8120
all 8121
spec 1958 127 2658
spec 8122 112 8123
spec 8114 17 8124
spec 8107 5 8125
spec 8101 1 8126
mp 1865 8127 2658
spec 3792 1 3793
spec 3791 112 8129
imp 6278 315
imp 6361 315
all 8132
spec 835 127 2658
spec 6884 127 6885
mp 1499 8135 6887
mp 1865 8136 2658
mp 1852 8134 8137
spec 8133 5 8138
spec 8131 1 8139
mp 1766 8140 2658
mp 315 8130 8141
mp 562 8142 2658
mp 945 8128 8143
mp 1941 8144 2658
mp 1945 8145 2658
mp 1766 8146 2658
mp 1949 8096 8147
mp 562 8148 2658
mp 7052 7053 8149
intro 8150
mp 8093 8094 8151
intro 8152
intro 8153
intro 8154
intro 8155
gen 8156
gen 8157
gen 8158
gen 8159
gen 8160
mp 1968 8092 8161
intro 8162
+ 691 1
= 8164 17
imp 8165 89
all 8166
imp 8167 89
* 17 316
= 2959 8169
imp 8170 89
all 8171
imp 8172 89
+ 8169 1
= 8174 5
imp 8175 89
all 8176
imp 8177 89
imp 8178 5513
imp 8173 8179
* 1 263
spec 5526 8181 5528
spec 8180 5 8182
mp 1924 8183 2658
imp 5635 1889
all 8185
all 8186
* 112 407
s 8188
+ 8189 1
= 8190 5644
imp 8191 89
all 8192
imp 8193 89
+ 5649 8188
= 17 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8194 8200
imp 8201 89
imp 8202 89
imp 8187 8203
imp 8204 89
imp 8205 89
imp 243 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 5763 6225
all 8215
all 8216
* 127 511
s 8218
+ 8219 1
= 8220 5769
imp 8221 89
all 8222
imp 8223 89
+ 5774 8218
= 17 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8224 8230
imp 8231 89
imp 8232 89
imp 8217 8233
imp 8234 89
imp 8235 89
imp 243 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 6743 1905
imp 8245 89
imp 8246 89
imp 243 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 8178
imp 8244 8256
imp 7456 8257
imp 2168 8258
= 169 2134
imp 8260 89
all 8261
imp 8262 89
imp 8263 6308
all 8264
all 8265
s 2365
* 8267 5
s 8268
= 563 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 127
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
imp 8282 89
imp 8266 8283
imp 8284 89
imp 8285 89
imp 243 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 6765 5688
imp 8295 89
imp 8296 89
imp 243 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 108
imp 8294 8306
imp 7466 8307
imp 3510 8308
all 8309
= 169 2574
imp 8311 89
all 8312
imp 8313 89
imp 8314 6393
all 8315
all 8316
s 2132
* 8318 5
s 8319
= 563 8320
imp 8321 89
all 8322
imp 8323 89
* 1 8320
+ 8325 127
= 17 8326
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
imp 8324 8331
imp 8332 89
imp 8333 89
imp 8317 8334
imp 8335 89
imp 8336 89
imp 243 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 6840
imp 3105 8346
imp 3581 8347
all 8348
all 8349
spec 6877 336 6878
spec 8350 17 8351
spec 8310 8181 8352
spec 8259 5 8353
mp 5730 8354 6889
mp 840 8355 2658
* 112 511
s 8357
+ 8358 1
= 8359 5769
imp 8360 89
all 8361
imp 8362 89
+ 5774 8357
= 17 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
imp 8371 89
imp 8217 8372
imp 8373 89
imp 8374 89
imp 243 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 6239 8383
imp 752 6308
all 8385
all 8386
* 112 1873
s 8388
+ 8389 1
= 8390 758
imp 8391 89
all 8392
imp 8393 89
+ 763 8388
= 17 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 89
imp 8387 8403
imp 8404 89
imp 8405 89
imp 243 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 6442 8414
all 8415
spec 1248 263 2658
spec 8416 112 8417
spec 8384 1 8418
mp 1916 8419 2658
mp 8214 8356 8420
mp 6736 8421 2658
mp 8168 8184 8422
intro 8423
mp 1924 8424 6902
intro 8425
mp 1920 8426 6910
intro 8427
mp 1927 8428 6918
intro 8429
mp 1916 8430 6926
intro 8431
mp 1930 8432 2658
mp 8040 2658 8433
intro 8434
gen 8435
mp 1932 6719 8436
intro 8437
dne 8438
intro 8439
intro 8440
intro 8441
intro 8442
intro 8443
gen 8444
gen 8445
gen 8446
gen 8447
gen 8448
mp 1959 8163 8449
intro 8450
= 882 5
imp 8452 89
all 8453
imp 8454 89
imp 192 121
imp 8455 8456
spec 1721 5 2658
spec 8457 1 8458
= 1866 127
imp 8460 89
all 8461
imp 8462 89
imp 2823 1889
all 8464
all 8465
imp 8466 2843
imp 8467 89
imp 8468 89
imp 243 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 1916 8455
imp 8477 8478
imp 8463 8479
= 3189 263
imp 8481 89
all 8482
imp 8483 89
imp 2858 6225
all 8485
all 8486
imp 8487 6814
imp 8488 89
imp 8489 89
imp 243 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 6239 1718
imp 8498 8499
imp 8484 8500
all 8501
= 3195 112
imp 8503 89
all 8504
imp 8505 89
imp 2987 6308
all 8507
all 8508
= 563 2992
imp 8510 89
all 8511
imp 8512 89
+ 2997 127
= 17 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8513 8519
imp 8520 89
imp 8521 89
imp 8509 8522
imp 8523 89
imp 8524 89
imp 243 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 510 6308
all 8534
all 8535
imp 8536 547
imp 8537 89
imp 8538 89
imp 243 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 1718
imp 8533 8548
imp 8506 8549
all 8550
all 8551
imp 6396 1829
imp 8553 89
imp 8554 89
imp 243 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 6839 1718
imp 8563 8564
imp 132 8565
all 8566
all 8567
all 8568
spec 1847 127 2658
spec 8569 112 8570
spec 8552 17 8571
spec 8502 5 8572
spec 8480 1 8573
mp 132 8574 2658
mp 1840 8575 2658
mp 558 8576 2658
mp 1718 8459 8577
spec 3476 1 3477
imp 1916 315
mp 1852 8134 2658
spec 8133 17 8581
spec 8580 1 8582
mp 558 8583 2658
mp 315 8579 8584
subst 1688 1 0 2658 5390
mp 3474 8585 8586
intro 8587
mp 192 8578 8588
intro 8589
intro 8590
intro 8591
intro 8592
gen 8593
gen 8594
gen 8595
gen 8596
gen 8597
mp 1861 8451 8598
intro 8599
imp 6361 89
all 8601
imp 6442 89
all 8603
imp 8604 89
spec 1341 263 2658
spec 8605 1 8606
= 3088 112
imp 8608 89
all 8609
imp 8610 89
= 7543 5
imp 8612 89
all 8613
imp 8614 89
imp 6228 2843
imp 8616 89
imp 8617 89
imp 243 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
s 2657
+ 8627 1
= 8628 2829
imp 8629 89
all 8630
imp 8631 89
+ 2834 2657
= 17 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
imp 8640 89
imp 6228 8641
imp 8642 89
imp 8643 89
imp 243 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
= 2372 2863
imp 8653 89
all 8654
imp 8655 89
+ 2868 2202
= 17 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8656 8662
imp 8663 89
imp 8664 89
imp 6311 8665
imp 8666 89
imp 8667 89
imp 243 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
= 1439 1
imp 6322 8677
imp 8676 8678
imp 2987 6393
all 8680
all 8681
imp 8682 8522
imp 8683 89
imp 8684 89
imp 243 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8682 3006
imp 8694 89
imp 8695 89
imp 243 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 104
imp 8693 8705
all 8706
imp 6859 1735
imp 8708 89
imp 8709 89
imp 243 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 6870 104
imp 8718 8719
all 8720
all 8721
spec 1751 402 2658
spec 8722 127 8723
spec 8707 882 8724
spec 8679 17 8725
imp 1069 6308
all 8727
all 8728
= 2372 6584
imp 8730 89
all 8731
imp 8732 89
+ 6589 2202
= 17 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8733 8739
imp 8740 89
imp 8741 89
imp 8729 8742
imp 8743 89
imp 8744 89
imp 243 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
+ 2204 316
= 169 8754
imp 8755 89
all 8756
imp 8757 89
imp 8758 6308
all 8759
all 8760
+ 511 263
s 8762
* 8763 5
s 8764
= 2891 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 2889
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 89
imp 8761 8779
imp 8780 89
imp 8781 89
imp 243 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8547 8790
imp 2921 6393
all 8792
all 8793
imp 8794 2945
imp 8795 89
imp 8796 89
imp 243 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 6523 8805
all 8806
imp 8487 2972
imp 8808 89
imp 8809 89
imp 243 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8509 3006
imp 8819 89
imp 8820 89
imp 243 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 406 6474
all 8830
all 8831
imp 8832 443
imp 8833 89
imp 8834 89
imp 243 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 3022 6474
all 8844
all 8845
imp 8846 3043
imp 8847 89
imp 8848 89
imp 243 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8843 8857
all 8858
all 8859
imp 8829 8860
* 5 2317
s 8862
+ 8863 1
= 8864 269
imp 8865 89
all 8866
imp 8867 89
+ 274 8862
= 127 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
imp 262 8876
imp 406 8877
all 8878
all 8879
imp 8880 443
imp 8881 89
imp 8882 89
imp 243 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 1771 8877
all 8892
all 8893
imp 8894 1795
imp 8895 89
imp 8896 89
imp 243 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8891 8905
all 8906
all 8907
imp 6523 8908
all 8909
spec 1812 402 2658
spec 8910 263 8911
spec 8861 112 8912
mp 8818 8913 2658
spec 8807 5 8914
spec 8791 1 8915
mp 6361 8916 2658
subst 8753 1037 127 2658 8917
mp 8652 8726 8918
mp 8626 8919 2658
= 882 882
= 3088 1439
imp 8922 89
spec 8923 1 2658
refl 882
law 8925
mp 8921 8924 8926
intro 8927
subst 8615 882 17 8920 8928
mp 8611 2658 8929
intro 8930
gen 8931
mp 8602 8607 8932
intro 8933
dne 8934
mp 886 2658 8935
intro 8936
gen 8937
mp 131 2658 8938
intro 8939
dne 8940
intro 8941
intro 8942
intro 8943
gen 8944
gen 8945
gen 8946
gen 8947
gen 8948
mp 1848 8600 8949
intro 8950
imp 752 527
all 8952
all 8953
imp 8954 772
imp 8955 89
imp 8956 89
imp 243 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
+ 407 748
= 169 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 527
all 8971
all 8972
+ 402 427
s 8974
* 8975 5
s 8976
= 1777 8977
imp 8978 89
all 8979
imp 8980 89
* 1 8977
+ 8982 1775
= 17 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8981 8988
imp 8989 89
imp 8990 89
imp 8973 8991
imp 8992 89
imp 8993 89
imp 243 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 8965 9002
all 9003
imp 1808 9004
all 9005
imp 247 423
all 9007
all 9008
imp 9009 350
imp 9010 89
imp 9011 89
imp 243 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
+ 316 0
= 169 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 423
all 9026
all 9027
s 1429
+ 9029 1
+ 263 0
s 9031
* 9032 5
s 9033
= 9030 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 1429
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
imp 9047 89
imp 9028 9048
imp 9049 89
imp 9050 89
imp 243 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9020 9059
all 9060
ind 1808
+ 407 0
= 169 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 527
all 9068
all 9069
+ 402 0
s 9071
* 9072 5
s 9073
= 337 9074
imp 9075 89
all 9076
imp 9077 89
* 1 9074
+ 9079 112
= 17 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9078 9085
imp 9086 89
imp 9087 89
imp 9070 9088
imp 9089 89
imp 9090 89
imp 243 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
= 1 69
= 70 17
imp 6562 721
spec 723 112 2658
spec 9102 1 9103
mp 9020 9104 2658
subst 1688 1 51 9105 5390
spec 53 5 2658
subst 9101 51 1 9106 9107
refl 59
law 9109
subst 9100 59 5 9108 9110
imp 1069 527
all 9112
all 9113
= 1645 6584
imp 9115 89
all 9116
imp 9117 89
+ 6589 263
= 17 9119
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 9118 9124
imp 9125 89
imp 9126 89
imp 9114 9127
imp 9128 89
imp 9129 89
imp 243 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
+ 112 0
= 1 9139
add0 17
law 9141
refl 7336
law 9143
subst 9140 7336 17 9142 9144
subst 9138 17 7336 9145 2658
subst 9099 5 59 9111 9146
intro 9147
gen 9148
mp 9061 9062 9149
= 5 8181
imp 9151 89
imp 6278 9152
imp 9153 89
imp 9154 89
all 9155
= 169 2827
imp 9157 89
all 9158
imp 9159 89
imp 9160 1889
all 9161
all 9162
s 531
* 9164 5
s 9165
= 337 9166
imp 9167 89
all 9168
imp 9169 89
* 1 9166
+ 9171 112
= 17 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9170 9177
imp 9178 89
imp 9179 89
imp 9163 9180
imp 9181 89
imp 9182 89
imp 243 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
* 1 402
= 5 9192
imp 9193 89
imp 8255 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9191 9199
imp 752 6225
all 9201
all 9202
imp 9203 772
imp 9204 89
imp 9205 89
imp 243 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
* 1 316
= 5 9215
imp 9216 89
imp 8547 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9214 9222
all 9223
spec 808 127 2658
spec 9224 5 9225
spec 9200 1 9226
mp 8965 9227 2658
+ 511 2827
= 169 9229
imp 9230 89
all 9231
imp 9232 89
imp 9233 1889
all 9234
all 9235
* 402 127
s 9237
+ 9238 1
+ 316 531
s 9240
* 9241 5
s 9242
= 9239 9243
imp 9244 89
all 9245
imp 9246 89
* 1 9243
+ 9248 9237
= 17 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9247 9254
imp 9255 89
imp 9256 89
imp 9236 9257
imp 9258 89
imp 9259 89
imp 243 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
+ 1873 2365
= 169 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 6225
all 9274
all 9275
s 8966
* 9277 5
s 9278
= 337 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 112
= 17 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
imp 9292 89
imp 9276 9293
imp 9294 89
imp 9295 89
imp 243 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
* 882 263
* 1439 402
= 9306 1
* 112 8181
* 127 691
= 9309 3088
refl 5
law 9311
subst 1406 5 8181 2658 9312
refl 9308
law 9314
subst 9310 8181 5 9313 9315
* 1 1219
= 1 9309
= 9309 1
* 798 263
* 459 1
* 5 3088
= 9321 9322
spec 86 1 2658
spec 85 112 9324
spec 9323 263 9325
= 9306 9192
spec 3090 1 3091
refl 9305
law 9329
subst 9327 882 798 9328 9330
= 1 9306
* 1439 1
* 127 59
= 9333 9334
* 3128 1
* 263 59
= 9336 9337
all 9338
spec 86 112 2658
spec 9339 1 9340
spec 9335 263 9341
subst 9332 9305 9308 9342 9330
subst 9319 9305 9320 9331 9343
subst 9319 9320 9317 9326 9344
subst 9318 9308 9317 9345 9315
subst 9307 9320 9317 9326 9331
subst 9307 9317 9308 9346 9347
subst 9307 9308 148 9316 9348
imp 1069 6225
all 9350
all 9351
* 2202 511
s 9353
+ 9354 1
= 9355 6584
imp 9356 89
all 9357
imp 9358 89
+ 6589 9353
= 17 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9359 9365
imp 9366 89
imp 9367 89
imp 9352 9368
imp 9369 89
imp 9370 89
imp 243 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
+ 127 168
= 7403 1
+ 17 127
+ 51 9382
+ 263 336
= 1 9384
= 9384 1
+ 127 7301
+ 51 112
+ 263 9388
= 9389 1
+ 51 133
+ 51 7402
= 9392 311
+ 1 263
= 1866 9394
spec 15 127 2658
spec 9395 17 9396
refl 9391
law 9398
subst 9393 133 9382 9397 9399
+ 263 311
+ 51 1866
= 9401 9402
+ 402 8
+ 5 3189
= 9404 9405
all 9406
spec 34 127 2658
spec 9407 51 9408
spec 9403 17 9409
subst 9390 9391 9383 9400 9410
= 9384 1866
= 336 1
spec 7306 51 7307
+ 112 51
= 1 9415
= 9415 1
s 9139
= 9418 193
refl 7337
law 9420
subst 9419 7336 17 9142 9421
addS 17 0
law 9423
subst 9417 7337 168 9422 9424
refl 7331
law 9426
subst 9416 7331 168 9425 9427
subst 9413 7331 7301 9414 9428
refl 9380
law 9430
subst 9412 168 7301 9429 9431
subst 9386 9387 9383 9411 9432
subst 9385 9380 9383 9433 9431
+ 9382 51
+ 112 263
+ 9436 51
= 9437 1
+ 51 127
+ 17 9439
+ 112 311
+ 51 113
= 9441 9442
+ 127 8
+ 5 128
= 9444 9445
all 9446
spec 34 17 2658
spec 9447 51 9448
spec 9443 127 9449
+ 127 51
+ 17 9451
+ 263 51
+ 112 9453
= 9454 113
spec 9395 51 9396
refl 9452
law 9457
subst 9455 9451 9439 9456 9458
+ 9436 1
+ 112 1866
= 9460 9461
+ 7267 1
= 9463 9444
all 9464
spec 23 17 2658
spec 9465 127 9466
spec 9462 51 9467
subst 9438 9452 9440 9459 9468
subst 9438 9440 9383 9450 9469
s 9382
= 1 9437
+ 9382 0
s 9473
+ 9436 0
s 9475
= 9476 193
add0 9382
law 9478
refl 9474
law 9480
subst 9477 9473 9382 9479 9481
addS 9382 0
law 9483
subst 9438 9474 9471 9482 9484
refl 9435
law 9486
subst 9472 9435 9471 9485 9487
= 7403 193
refl 2008
law 9490
subst 9489 133 9382 9397 9491
subst 9381 9471 9435 9488 9492
subst 9381 9435 9383 9470 9493
subst 9381 9383 9380 9434 9494
+ 511 316
= 169 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 1889
all 9501
all 9502
+ 316 263
s 9504
* 9505 5
s 9506
= 8628 9507
imp 9508 89
all 9509
imp 9510 89
* 1 9507
+ 9512 2657
= 17 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9511 9518
imp 9519 89
imp 9520 89
imp 9503 9521
imp 9522 89
imp 9523 89
imp 243 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
+ 1873 407
= 169 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 6225
all 9538
all 9539
s 1767
* 9541 5
s 9542
= 337 9543
imp 9544 89
all 9545
imp 9546 89
* 1 9543
+ 9548 112
= 17 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9547 9554
imp 9555 89
imp 9556 89
imp 9540 9557
imp 9558 89
imp 9559 89
imp 243 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
s 9533
= 169 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 6225
all 9574
all 9575
s 9541
* 9577 5
s 9578
= 8359 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 8357
= 17 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
imp 9592 89
imp 9576 9593
imp 9594 89
imp 9595 89
imp 243 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9568 9604
spec 8416 133 8417
spec 9605 882 9606
= 2891 9543
imp 9608 89
all 9609
imp 9610 89
+ 9548 2889
= 17 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9611 9617
imp 9618 89
imp 9619 89
imp 9540 9620
imp 9621 89
imp 9622 89
imp 243 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 8255 9631
spec 9632 1 2658
mp 6278 9633 2658
mp 9532 9607 9634
subst 9379 2008 9380 9495 9635
subst 9304 9305 148 9349 9636
intro 9637
mp 9151 2658 2658
intro 9639
intro 9640
mp 9153 2658 9641
intro 9642
dne 9643
mp 9151 9638 9644
intro 9645
mp 6278 2658 2658
intro 9647
intro 9648
mp 9153 2658 9649
intro 9650
dne 9651
mp 6278 9646 9652
intro 9653
mp 9154 9654 2658
mp 9268 2658 9655
intro 9656
gen 9657
mp 9156 9228 9658
intro 9659
dne 9660
intro 9661
gen 9662
intro 9663
gen 9664
mp 9006 9150 9665
intro 9666
gen 9667
gen 9668
gen 9669
mp 1813 8951 9670
intro 9671
imp 9160 423
all 9673
all 9674
= 563 9166
imp 9676 89
all 9677
imp 9678 89
+ 9171 127
= 17 9680
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 9679 9685
imp 9686 89
imp 9687 89
imp 9675 9688
imp 9689 89
imp 9690 89
imp 243 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9675 9180
imp 9700 89
imp 9701 89
imp 243 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 104
imp 9699 9711
all 9712
all 9713
imp 1750 9714
all 9715
= 563 230
imp 9717 89
all 9718
imp 9719 89
+ 235 127
= 17 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9720 9726
imp 9727 89
imp 9728 89
imp 335 9729
imp 9730 89
imp 9731 89
imp 243 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 361 104
imp 9740 9741
all 9742
all 9743
ind 1750
imp 9020 721
spec 723 17 2658
spec 9746 1 9747
mp 361 9748 2658
subst 1688 1 51 9749 5390
spec 9746 5 9747
mp 9740 9751 2658
subst 1446 51 1 9750 9752
intro 9753
intro 9754
gen 9755
gen 9756
mp 9744 9745 9757
imp 1816 1905
imp 9759 89
imp 9760 89
imp 243 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
= 17 3089
imp 9770 89
imp 9769 9771
imp 9772 89
imp 9773 89
all 9774
imp 5635 527
all 9776
all 9777
= 337 5644
imp 9779 89
all 9780
imp 9781 89
+ 5649 112
= 17 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9782 9788
imp 9789 89
imp 9790 89
imp 9778 9791
imp 9792 89
imp 9793 89
imp 243 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 8466 5688
imp 9803 89
imp 9804 89
imp 243 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 9152
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9802 9818
imp 752 1889
all 9820
all 9821
imp 9822 772
imp 9823 89
imp 9824 89
imp 243 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 510 6225
all 9834
all 9835
imp 9836 547
imp 9837 89
imp 9838 89
imp 243 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 9194
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9833 9852
all 9853
spec 808 112 2658
spec 9854 17 9855
spec 9819 5 9856
mp 9699 9857 2658
= 17 8181
imp 9859 89
imp 9813 9860
imp 9861 89
imp 9862 89
all 9863
= 563 5644
imp 9865 89
all 9866
imp 9867 89
+ 5649 127
= 17 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 9868 9874
imp 9875 89
imp 9876 89
imp 9778 9877
imp 9878 89
imp 9879 89
imp 243 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 5763 1889
all 9889
all 9890
imp 9891 5783
imp 9892 89
imp 9893 89
imp 243 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 8487 2877
imp 9903 89
imp 9904 89
imp 243 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 9194
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9902 9918
spec 9224 112 9225
spec 9919 5 9920
mp 9888 9921 2658
= 112 17
* 17 402
= 9924 1
mp 9859 2658 2658
intro 9926
intro 9927
mp 9861 2658 9928
intro 9929
dne 9930
refl 17
law 9932
subst 1387 17 8181 9931 9933
= 9924 9192
imp 8466 6778
imp 9936 89
imp 9937 89
imp 243 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
= 1645 2863
imp 9947 89
all 9948
imp 9949 89
+ 2868 263
= 17 9951
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 9950 9956
imp 9957 89
imp 9958 89
imp 8487 9959
imp 9960 89
imp 9961 89
imp 243 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9913 1446
imp 9970 9971
imp 8829 104
imp 8533 9973
all 9974
spec 9975 5 2658
spec 9972 1 9976
= 112 264
imp 9978 89
imp 9946 9979
mp 9946 2658 2658
intro 9981
intro 9982
mp 9980 2658 9983
intro 9984
dne 9985
mp 9946 9977 9986
mp 9813 2658 2658
intro 9988
intro 9989
mp 9861 2658 9990
intro 9991
dne 9992
mp 9813 9987 9993
refl 264
law 9995
subst 9935 5 1 9994 9996
subst 9925 8181 17 9934 9997
mp 9978 2658 2658
intro 9999
intro 10000
mp 9980 2658 10001
intro 10002
dne 10003
subst 7186 264 17 9998 10004
mp 9923 2658 10005
intro 10006
gen 10007
mp 9864 9922 10008
intro 10009
dne 10010
mp 37 2658 10011
intro 10012
gen 10013
mp 9775 9858 10014
intro 10015
dne 10016
intro 10017
intro 10018
gen 10019
gen 10020
intro 10021
gen 10022
mp 9716 9758 10023
gen 10024
mp 1752 9672 10025
intro 10026
= 1604 17
imp 10028 89
all 10029
imp 10030 89
= 113 148
imp 10032 89
all 10033
imp 10034 89
= 128 146
imp 10036 89
all 10037
imp 10038 89
imp 6965 1117
imp 10039 10040
spec 6121 70 6122
spec 10041 5 10042
= 128 1439
imp 10044 89
all 10045
imp 10046 89
imp 315 10047
spec 903 17 2658
spec 10048 1 10049
spec 3770 1 3771
mp 97 10051 6701
subst 191 0 1 2658 3830
mp 191 2658 10053
intro 10054
mp 3475 10052 10055
mp 315 10050 10056
mp 10035 10043 10057
= 148 1
imp 10059 6965
spec 110 70 2658
spec 10060 5 10061
mp 1715 10062 2658
mp 10031 10058 10063
intro 10064
* 17 0
mul0 17
law 10067
= 148 882
refl 70
law 10070
subst 10069 1 0 2658 10071
subst 10059 10066 0 10068 10072
= 1 148
subst 10074 70 5 2658 10071
subst 1446 70 0 10073 10075
mp 400 2658 10076
intro 10077
mp 192 10065 10078
mp 117 2658 10079
intro 10080
gen 10081
mp 1717 2658 10082
intro 10083
dne 10084
intro 10085
intro 10086
gen 10087
gen 10088
mp 1722 10027 10089
intro 10090
imp 1493 191
= 1694 0
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 1693 10097
imp 10098 89
imp 1499 10099
imp 10100 89
imp 10092 10101
imp 10102 89
imp 10103 191
spec 1490 227 2658
spec 10104 1 10105
imp 505 304
* 112 0
+ 10108 1
= 10109 263
imp 10110 89
imp 1360 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 499 10116
imp 10117 89
imp 10107 10118
imp 10119 89
imp 1438 5955
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 945 10125
imp 10126 89
imp 3358 10127
imp 10128 89
imp 10129 1446
imp 5953 10130
imp 5969 5985
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 1852 10136
imp 10137 89
imp 6616 10138
imp 10139 89
imp 10140 104
imp 5982 10141
all 10142
imp 3431 104
imp 6006 10144
all 10145
all 10146
spec 1620 127 2658
spec 10147 17 10148
spec 10143 5 10149
spec 10131 0 10150
mp 1687 10151 2658
+ 10066 127
= 10153 127
imp 10154 89
imp 1676 10155
imp 10156 89
imp 1538 304
* 127 0
+ 10159 1
= 10160 402
imp 10161 89
imp 1438 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 945 10167
imp 10168 89
imp 10158 10169
imp 10170 89
imp 10113 10171
imp 10122 5982
all 10173
= 1343 316
imp 10175 89
imp 1000 10176
imp 10177 89
imp 10178 6006
all 10179
all 10180
spec 1376 127 2658
spec 10181 17 10182
spec 10174 0 10183
spec 10172 127 10184
mp 1676 2658 2658
+ 10108 263
= 10187 1
+ 0 127
spec 3 127 2658
= 10187 9394
refl 10153
law 10192
subst 10191 10066 0 10068 10193
subst 10188 10189 127 10190 10194
mp 10154 10186 10195
intro 10196
mp 10157 10185 10197
mp 10120 10152 10198
subst 5475 5 0 10199 2658
mp 10103 10106 10200
intro 10201
intro 10202
intro 10203
intro 10204
gen 10205
gen 10206
gen 10207
gen 10208
gen 10209
mp 1714 10091 10210
intro 10211
mp 499 7682 7635
= 147 263
imp 10214 89
imp 1438 10215
imp 10216 89
imp 10217 89
all 10218
imp 1538 400
imp 10219 89
imp 945 10221
imp 10222 89
imp 10220 10223
mp 10222 2658 2658
intro 10225
intro 10226
mp 10224 2658 10227
intro 10228
dne 10229
= 0 112
imp 10231 89
= 2 127
imp 10233 89
all 10234
imp 10235 89
spec 3770 112 3771
spec 97 112 2658
mp 10236 10237 10238
subst 191 0 112 2658 3830
mp 1538 2658 10240
intro 10241
mp 10232 10239 10242
mp 945 10230 10243
imp 9923 187
= 6968 402
imp 10246 89
imp 5969 10247
imp 10248 89
= 127 112
imp 10250 1447
imp 10251 89
imp 10249 10252
imp 7720 10253
spec 7755 17 7814
spec 10254 1 10255
mp 7711 10256 2658
mp 10217 10257 2658
mp 9923 2658 2658
intro 10259
intro 10260
mp 10245 10258 10261
intro 10262
dne 10263
intro 10264
mp 10214 2658 2658
intro 10266
intro 10267
mp 10216 2658 10268
intro 10269
dne 10270
mp 10214 10265 10271
intro 10272
mp 1438 2658 2658
intro 10274
intro 10275
mp 10216 2658 10276
intro 10277
dne 10278
mp 1438 10273 10279
intro 10280
mp 10217 10281 2658
mp 9923 2658 10282
intro 10283
gen 10284
mp 10219 10244 10285
intro 10286
dne 10287
intro 10288
mp 1362 10289 7872
intro 10290
mp 1360 10291 7880
intro 10292
mp 1365 10293 2658
mp 37 2658 10294
intro 10295
gen 10296
mp 1367 10213 10297
intro 10298
dne 10299
mp 104 2658 10300
intro 10301
mp 1603 2658 2658
intro 10303
intro 10304
mp 1614 2658 10305
intro 10306
dne 10307
mp 505 10308 2658
subst 1688 1 0 10309 5390
mp 506 2658 2658
intro 10311
intro 10312
mp 1371 2658 10313
intro 10314
dne 10315
mp 505 10316 2658
subst 1446 0 1 10310 10317
mp 104 2658 10318
intro 10319
mp 7606 10302 10320
intro 10321
dne 10322
intro 10323
intro 10324
gen 10325
gen 10326
gen 10327
gen 10328
mp 1621 10212 10329
intro 10330
mp 1577 2658 2658
intro 10332
intro 10333
mp 1579 2658 10334
intro 10335
dne 10336
mp 1574 2658 2658
intro 10338
intro 10339
mp 1576 10337 10340
intro 10341
dne 10342
mp 1548 2658 2658
intro 10344
intro 10345
mp 1573 10343 10346
intro 10347
dne 10348
mp 1542 10349 2658
mp 1543 10350 2658
mp 505 10351 2658
mp 400 10352 2658
mp 1544 2658 10353
intro 10354
* 316 1
= 10356 511
subst 1387 17 0 2658 9933
* 316 0
= 10359 1
= 1 511
refl 407
law 10362
subst 10361 407 0 2658 10363
mul0 402
law 10365
subst 10360 0 407 10364 10366
subst 10357 0 17 10358 10367
mp 1541 2658 2658
intro 10369
intro 10370
mp 1576 10337 10371
intro 10372
dne 10373
mp 1538 10374 2658
subst 104 1539 407 10368 10375
mp 1544 2658 10376
intro 10377
mp 1543 10355 10378
intro 10379
dne 10380
mp 1544 2658 10381
intro 10382
* 407 1
= 10384 511
subst 1406 5 0 2658 9312
* 407 0
= 10387 1
mul0 316
law 10389
subst 10388 0 407 10364 10390
subst 10385 0 5 10386 10391
mp 1537 2658 2658
intro 10393
intro 10394
mp 1579 2658 10395
intro 10396
dne 10397
mp 1534 10398 2658
subst 104 1535 407 10392 10399
mp 1544 2658 10400
intro 10401
mp 1542 10383 10402
intro 10403
dne 10404
intro 10405
intro 10406
mp 1546 2658 10407
mp 1571 2658 2658
intro 10409
intro 10410
mp 1573 10343 10411
intro 10412
dne 10413
mp 1554 2658 2658
intro 10415
intro 10416
mp 1570 10414 10417
intro 10418
dne 10419
mp 1542 10420 2658
mp 1543 10421 2658
mp 505 10422 2658
mp 1549 10423 2658
mp 1550 2658 10424
intro 10425
imp 1493 400
= 1522 0
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 1521 10432
imp 10433 89
imp 1499 10434
imp 10435 89
imp 10427 10436
imp 10437 89
spec 10104 5 10105
imp 1493 1446
= 1505 5
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 1503 10445
imp 10446 89
imp 1499 10447
imp 10448 89
imp 10440 10449
imp 10450 89
subst 10451 112 0 2658 2658
mp 10438 10439 10452
subst 1406 5 0 10453 9312
subst 3474 5 51 2658 10454
mp 3469 3480 10455
intro 10456
dne 10457
mp 1550 2658 10458
intro 10459
mp 1543 10426 10460
intro 10461
dne 10462
mp 1550 2658 10463
intro 10464
= 10384 407
subst 1406 5 51 2658 9312
spec 53 316 2658
subst 10466 51 5 10467 10468
subst 104 1535 316 10469 10399
mp 1550 2658 10470
intro 10471
mp 1542 10465 10472
intro 10473
dne 10474
intro 10475
intro 10476
mp 1552 2658 10477
mp 1568 2658 2658
intro 10479
intro 10480
mp 1570 10414 10481
intro 10482
dne 10483
mp 1560 2658 2658
intro 10485
intro 10486
mp 1567 10484 10487
intro 10488
dne 10489
mp 1542 10490 2658
mp 1543 10491 2658
mp 1555 10492 2658
mp 400 10493 2658
mp 1556 2658 10494
intro 10495
= 10356 316
subst 1387 17 51 2658 9933
spec 53 402 2658
subst 10497 51 17 10498 10499
subst 104 1539 402 10500 10375
mp 1556 2658 10501
intro 10502
mp 1543 10496 10503
intro 10504
dne 10505
mp 1556 2658 10506
intro 10507
imp 1493 505
= 1505 0
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 1503 10514
imp 10515 89
imp 1499 10516
imp 10517 89
imp 10509 10518
imp 10519 89
spec 10104 17 10105
imp 1493 7703
= 3860 5
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 3859 10527
imp 10528 89
imp 1499 10529
imp 10530 89
imp 10522 10531
imp 10532 89
subst 10533 127 0 2658 2658
mp 10520 10521 10534
subst 1387 17 0 10535 9933
subst 3474 17 51 2658 10536
mp 3469 3480 10537
intro 10538
dne 10539
mp 1556 2658 10540
intro 10541
mp 1542 10508 10542
intro 10543
dne 10544
intro 10545
intro 10546
mp 1558 2658 10547
mp 1565 2658 2658
intro 10549
intro 10550
mp 1567 10484 10551
intro 10552
dne 10553
mp 1542 10554 2658
mp 1543 10555 2658
mp 1555 10556 2658
mp 1549 10557 2658
mp 1561 2658 10558
intro 10559
mp 1561 2658 10458
intro 10561
mp 1543 10560 10562
intro 10563
dne 10564
mp 1561 2658 10565
intro 10566
mp 1561 2658 10540
intro 10568
mp 1542 10567 10569
intro 10570
dne 10571
intro 10572
intro 10573
mp 1563 10548 10574
intro 10575
mp 1583 10478 10576
intro 10577
mp 1586 10408 10578
intro 10579
intro 10580
intro 10581
intro 10582
intro 10583
gen 10584
gen 10585
gen 10586
gen 10587
gen 10588
gen 10589
gen 10590
gen 10591
gen 10592
mp 1602 10331 10593
intro 10594
imp 400 304
+ 70 0
= 10597 0
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 394 10602
imp 10603 89
imp 394 10604
imp 10605 89
imp 10596 10606
imp 10607 89
= 1460 0
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 1201 10613
imp 10614 89
imp 499 10615
imp 10616 89
imp 506 10617
imp 10618 89
= 1389 0
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 1000 10624
imp 10625 89
imp 499 10626
imp 10627 89
imp 1603 10628
imp 10629 89
imp 10630 104
imp 10619 10631
= 7688 0
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 7266 10637
imp 10638 89
imp 945 10639
imp 10640 89
imp 10220 10641
imp 10642 89
= 7517 0
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 1360 10648
imp 10649 89
imp 945 10650
imp 10651 89
imp 3358 10652
imp 10653 89
imp 10654 104
imp 10643 10655
all 10656
all 10632
all 10658
spec 1476 0 2658
spec 10659 5 10660
spec 10657 1 10661
spec 10632 0 10662
mp 1488 10663 2658
intro 3830
mp 10596 2658 10665
mp 394 2658 2658
* 5 0
+ 10668 0
= 10669 0
spec 10599 0 2658
+ 10066 0
= 10672 1
+ 0 0
add0 0
law 10675
+ 1 0
= 10672 10677
mul0 5
law 10679
refl 10669
law 10681
subst 10678 10668 0 10680 10682
subst 10673 10674 0 10676 10683
mp 10670 10671 10684
intro 10685
mp 10601 10667 10686
intro 10687
intro 10688
mp 10605 10666 10689
intro 10690
mp 10608 10664 10691
intro 10692
gen 10693
gen 10694
mp 1491 10595 10695
intro 10696
= 337 127
imp 10698 89
all 10699
imp 10700 89
imp 10701 1462
imp 10702 89
imp 9923 89
imp 104 10704
= 563 263
imp 10706 89
all 10707
imp 10708 89
+ 1439 112
= 10710 263
imp 10711 89
imp 10709 10712
imp 10713 89
= 1645 402
imp 10715 89
all 10716
imp 10717 89
+ 5970 127
= 10719 402
imp 10720 89
imp 10718 10721
imp 10722 89
imp 7186 89
imp 37 10724
imp 10725 89
imp 7724 10726
imp 10723 10727
= 2959 316
imp 10729 89
all 10730
imp 10731 89
+ 2657 263
= 10733 316
imp 10734 89
imp 10732 10735
imp 10736 89
imp 6175 89
imp 1445 10738
imp 10739 89
imp 7748 10740
imp 10737 10741
all 10742
+ 2202 17
= 10744 407
imp 10745 89
imp 7759 10746
imp 10747 89
imp 7769 7727
imp 10748 10749
all 10750
all 10751
spec 7796 5 7812
spec 10752 112 10753
spec 10743 1 10754
spec 10728 17 10755
mp 10714 10756 2658
mp 7697 10757 2658
mp 10705 10758 10261
intro 10759
dne 10760
intro 10761
mp 7697 10762 7829
mp 9923 2658 10763
intro 10764
gen 10765
mp 7691 2658 10766
intro 10767
dne 10768
intro 10769
mp 7692 10770 7843
intro 10771
mp 7266 10772 7851
intro 10773
mp 945 7863 10243
mp 7695 10774 10775
intro 10776
mp 10701 2658 2658
mp 1461 10778 2658
intro 10779
mp 10703 10777 10780
mp 37 2658 10781
intro 10782
gen 10783
mp 1463 2658 10784
intro 10785
dne 10786
intro 10787
mp 1464 2658 2658
intro 10789
intro 10790
mp 1466 2658 10791
intro 10792
dne 10793
mp 1464 10788 10794
intro 10795
mp 1201 2658 2658
intro 10797
intro 10798
mp 1466 2658 10799
intro 10800
dne 10801
mp 1201 10796 10802
intro 10803
mp 1468 2658 2658
intro 10805
intro 10806
mp 1470 2658 10807
intro 10808
dne 10809
mp 499 10810 7635
mp 1467 10804 10811
mp 104 2658 10812
intro 10813
subst 1688 1 112 7650 5390
mp 1459 2658 2658
intro 10816
intro 10817
mp 1470 2658 10818
intro 10819
dne 10820
mp 505 10821 2658
subst 1446 112 1 10815 10822
mp 104 2658 10823
intro 10824
mp 7606 10814 10825
intro 10826
dne 10827
intro 10828
intro 10829
gen 10830
gen 10831
gen 10832
gen 10833
mp 1477 10697 10834
intro 10835
= 263 193
imp 10837 89
all 10838
spec 923 127 2658
= 311 336
imp 10841 89
all 10842
imp 10843 89
= 311 427
imp 10845 89
all 10846
imp 10847 89
imp 1949 315
imp 10848 10849
spec 3792 168 3793
spec 10850 127 10851
imp 97 490
spec 175 0 2658
spec 10853 17 10854
mp 7628 10855 7630
mp 10844 10852 10856
intro 7827
intro 10858
mp 1433 2658 10859
intro 10860
dne 10861
mp 1428 10857 10862
mp 1852 10840 10863
= 127 17
imp 1445 89
imp 10865 10866
imp 10867 89
= 563 6
imp 10869 89
all 10870
imp 10871 89
* 193 127
+ 10873 112
= 10874 402
imp 10875 89
imp 10872 10876
imp 10877 89
* 193 17
+ 10879 5
= 10880 402
imp 10881 89
imp 173 10882
imp 10883 89
= 1866 112
imp 10885 89
all 10886
imp 10887 89
imp 5703 6175
imp 6112 10889
spec 214 127 2658
spec 10890 17 10891
= 337 168
imp 10893 89
all 10894
imp 10895 89
* 6 112
+ 10897 17
= 10898 316
+ 58 127
= 10900 316
imp 10901 562
imp 10899 10902
imp 10896 10903
= 563 336
imp 10905 89
all 10906
imp 10907 89
* 168 5
+ 10909 112
= 10910 407
* 168 1
+ 10912 263
= 10913 407
imp 10914 204
imp 10911 10915
imp 10908 10916
all 10917
= 1645 427
imp 10919 89
all 10920
imp 10921 89
+ 6583 127
= 10923 511
= 617 511
imp 10925 204
imp 10924 10926
imp 10922 10927
all 10928
all 10929
= 598 1873
= 601 1873
imp 10932 204
imp 10931 10933
imp 597 10934
all 10935
all 10936
all 10937
= 598 2204
= 601 2204
imp 10940 204
imp 10939 10941
imp 597 10942
all 10943
all 10944
all 10945
all 10946
spec 610 402 2658
spec 10947 1 10948
spec 10938 5 10949
spec 10930 112 10950
spec 10918 17 10951
spec 10904 127 10952
mp 173 10953 2658
mp 10881 10954 2658
mp 10875 10955 2658
mp 10888 10892 10956
= 1645 168
imp 10958 89
all 10959
imp 10960 89
* 6 263
+ 10962 127
= 10963 316
+ 58 17
= 10965 316
imp 10966 5703
imp 10964 10967
imp 10961 10968
= 2959 336
imp 10970 89
all 10971
imp 10972 89
+ 10909 263
= 10974 407
+ 10912 112
= 10976 407
imp 10977 204
imp 10975 10978
imp 10973 10979
all 10980
= 3101 427
imp 10982 89
all 10983
imp 10984 89
+ 6583 402
= 10986 511
imp 10987 10926
imp 10985 10988
all 10989
all 10990
spec 10938 112 10949
spec 10991 5 10992
spec 10981 127 10993
spec 10969 17 10994
mp 10872 10995 2658
mp 10875 10996 2658
mp 10881 10997 2658
mp 6061 10957 10998
mp 10865 2658 10999
+ 10873 5
= 10874 11001
+ 1 127
= 11003 42
imp 11004 10865
= 9394 13
imp 11006 7749
all 11007
spec 46 112 2658
spec 11008 5 11009
spec 11005 10873 11010
= 10963 1
= 316 1
= 10898 10965
subst 1561 127 17 10999 6180
refl 10880
law 11016
subst 11014 17 127 11015 11017
= 1 10898
subst 11019 10880 402 2658 11017
subst 11013 10880 11001 11018 11020
subst 11012 402 11001 11021 2658
mp 11002 11011 11022
mp 1445 11000 11023
intro 11024
intro 11025
mp 10881 2658 2658
intro 11027
intro 11028
mp 10883 2658 11029
intro 11030
dne 11031
mp 10881 11026 11032
intro 11033
mp 173 2658 2658
intro 11035
intro 11036
mp 10883 2658 11037
intro 11038
dne 11039
mp 173 11034 11040
intro 11041
+ 798 17
= 11043 316
imp 11044 89
imp 2307 11045
imp 11046 89
subst 11047 263 193 2658 2658
mp 10884 11042 11048
intro 11049
mp 10875 2658 2658
intro 11051
intro 11052
mp 10877 2658 11053
intro 11054
dne 11055
mp 10875 11050 11056
intro 11057
mp 10872 2658 2658
intro 11059
intro 11060
mp 10877 2658 11061
intro 11062
dne 11063
mp 10872 11058 11064
intro 11065
+ 8181 127
= 11067 316
imp 11068 89
imp 2123 11069
imp 11070 89
subst 11071 263 193 2658 2658
mp 10878 11066 11072
mp 10868 2658 11073
intro 11074
gen 11075
mp 10839 10864 11076
intro 11077
dne 11078
intro 11079
intro 11080
gen 11081
gen 11082
gen 11083
gen 11084
gen 11085
gen 11086
mp 1457 10836 11087
intro 11088
= 1343 127
imp 11090 89
imp 1000 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 315 11099
spec 1355 5 2658
spec 11100 1 11101
mp 315 11102 10056
imp 7502 89
imp 7528 89
all 11105
imp 11106 89
spec 11105 1 2658
imp 1365 7528
imp 1444 7555
all 11110
imp 7030 7581
all 11112
all 11113
spec 1404 112 2658
spec 11114 17 11115
spec 11111 5 11116
spec 11109 1 11117
mp 1347 11118 2658
mp 1400 11108 11119
intro 11120
mp 11107 2658 11121
intro 11122
gen 11123
mp 1349 2658 11124
intro 11125
dne 11126
mp 11104 2658 11127
intro 11128
gen 11129
mp 1352 11103 11130
intro 11131
dne 11132
mp 1422 2658 11133
intro 11134
= 5 5
imp 191 11136
+ 59 17
= 11138 17
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 186 11143
imp 11144 89
imp 315 11145
imp 11146 89
imp 11137 11147
imp 11148 89
spec 1420 5 2658
intro 9312
mp 11137 2658 11151
mp 315 8579 2658
mp 3474 11153 8586
intro 11154
dne 11155
intro 11156
mp 11146 11152 11157
intro 11158
mp 11149 11150 11159
intro 11160
mp 1422 2658 11161
intro 11162
mp 192 11135 11163
intro 11164
dne 11165
gen 11166
gen 11167
mp 1424 11089 11168
intro 11169
spec 3476 17 3477
imp 186 315
imp 1259 11172
spec 3792 193 3793
spec 11173 17 11174
spec 10853 1 10854
mp 97 11176 6701
mp 490 11175 11177
mp 1000 11178 7375
mp 499 11171 11179
mp 7623 11180 10358
intro 11181
dne 11182
intro 11183
mp 1388 2658 11184
mp 1000 2658 7375
spec 1391 5 2658
mp 1344 11187 7367
intro 11188
mp 1393 11186 11189
intro 11190
intro 11191
mp 1397 11185 11192
intro 11193
intro 11194
gen 11195
gen 11196
gen 11197
gen 11198
mp 1405 11170 11199
intro 11200
imp 1615 89
all 11202
imp 11203 89
imp 7023 89
all 11205
imp 11206 89
spec 11205 5 2658
imp 1365 7515
imp 1444 7541
all 11210
imp 7030 7569
all 11212
all 11213
spec 1376 112 2658
spec 11214 17 11215
spec 11211 5 11216
spec 11209 1 11217
mp 1347 11218 2658
mp 1372 11208 11219
intro 11220
mp 11207 2658 11221
intro 11222
gen 11223
mp 1349 2658 11224
intro 11225
dne 11226
mp 11204 2658 11227
intro 11228
gen 11229
mp 1352 11103 11230
intro 11231
dne 11232
mp 1384 2658 11233
intro 11234
+ 10668 1
= 11236 17
imp 11237 89
imp 219 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 315 11243
imp 11244 89
imp 306 11245
imp 11246 89
spec 1382 0 2658
mp 306 2658 10665
mp 11244 11249 11157
intro 11250
mp 11247 11248 11251
intro 11252
mp 1384 2658 11253
intro 11254
mp 192 11235 11255
intro 11256
dne 11257
gen 11258
gen 11259
mp 1386 11201 11260
intro 11261
mp 506 2658 11184
spec 1366 1 2658
mp 1347 11264 2658
intro 11265
intro 11266
mp 1369 11263 11267
intro 11268
intro 11269
gen 11270
gen 11271
gen 11272
gen 11273
mp 1377 11262 11274
intro 11275
spec 923 1 2658
mp 315 11277 2658
imp 1611 89
all 11279
imp 11280 89
= 1343 263
imp 11282 89
imp 1000 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
subst 1406 5 193 2658 9312
= 7 168
imp 11293 89
all 11294
imp 11295 89
+ 10912 5
= 11297 127
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 11296 11302
imp 11303 89
imp 11304 89
all 11305
spec 735 1 2658
spec 734 17 11307
= 7 427
imp 11309 89
all 11310
imp 11311 89
+ 6583 1
= 11313 263
imp 11314 89
imp 11312 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
= 7 531
imp 11324 89
all 11325
imp 11326 89
+ 428 1
= 11328 402
imp 11329 89
imp 11327 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
spec 11336 1 2658
imp 615 11299
imp 11340 89
spec 11318 5 2658
mp 615 2658 2658
mp 11298 11343 2658
intro 11344
mp 11341 11342 11345
intro 11346
mp 11320 11339 11347
intro 11348
mp 11338 2658 11349
intro 11350
gen 11351
mp 11300 2658 11352
intro 11353
dne 11354
intro 11355
mp 11301 2658 2658
intro 11357
intro 11358
mp 11303 2658 11359
intro 11360
dne 11361
mp 11301 11356 11362
intro 11363
mp 11296 2658 2658
intro 11365
intro 11366
mp 11303 2658 11367
intro 11368
dne 11369
mp 11296 11364 11370
intro 11371
mp 11304 11372 2658
mp 11323 2658 11373
intro 11374
gen 11375
mp 11306 11308 11376
intro 11377
dne 11378
subst 11291 193 5 11292 11379
mp 11281 2658 11380
intro 11381
gen 11382
mp 196 11278 11383
intro 11384
dne 11385
intro 11386
gen 11387
gen 11388
mp 1356 11276 11389
intro 11390
imp 783 89
all 11392
imp 11393 89
imp 1340 11394
all 11395
imp 720 89
all 11397
imp 11398 89
ind 1340
spec 11397 51 2658
spec 298 1 2658
mp 298 11401 11402
intro 11403
mp 11399 11400 11404
imp 9710 89
all 11406
imp 11407 89
spec 11406 7655 2658
* 112 402
s 11410
+ 11411 1
= 11412 9166
imp 11413 89
all 11414
imp 11415 89
+ 9171 11410
= 17 11417
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 11416 11422
imp 11423 89
imp 11424 89
imp 9675 11425
imp 11426 89
imp 11427 89
imp 243 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 797 11436
* 112 316
s 11438
+ 11439 1
= 11440 758
imp 11441 89
all 11442
imp 11443 89
+ 763 11438
= 17 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11444 11450
imp 11451 89
imp 11452 89
imp 8954 11453
imp 11454 89
imp 11455 89
imp 243 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 1766 11464
all 11465
spec 1248 17 2658
spec 11466 5 11467
spec 11437 1 11468
mp 831 11469 2658
mp 1245 11409 11470
intro 11471
mp 11408 2658 11472
intro 11473
gen 11474
mp 1339 2658 11475
intro 11476
dne 11477
intro 11478
gen 11479
mp 11396 11405 11480
gen 11481
mp 1342 11391 11482
intro 11483
imp 303 89
spec 198 1 2658
mp 192 11486 2658
imp 503 191
imp 1766 571
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 499 11493
imp 495 11494
imp 11495 89
imp 1603 11496
imp 11497 89
imp 11498 89
imp 11488 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 1870 191
imp 406 1889
all 11506
all 11507
imp 11508 443
imp 11509 89
imp 11510 89
imp 243 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
= 337 691
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 458 11524
imp 11525 89
imp 11526 89
imp 11519 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 394 11532
imp 1865 11533
imp 11534 89
imp 401 11535
imp 11536 89
imp 11537 89
imp 11505 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
= 1265 691
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 1263 11548
imp 11549 89
imp 11550 89
imp 11519 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 1259 11556
imp 1865 11557
imp 11558 89
imp 1255 11559
imp 11560 89
imp 11561 89
imp 11505 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
spec 1291 17 2658
imp 398 89
imp 1117 89
imp 11570 1360
spec 221 17 2658
spec 11571 51 11572
mp 11569 11573 2658
mp 390 11568 11574
spec 11567 1 11575
subst 11543 193 5 11292 11576
mp 11504 2658 11577
intro 11578
gen 11579
mp 196 11487 11580
intro 11581
dne 11582
mp 1335 2658 11583
intro 11584
spec 1333 0 2658
imp 398 304
imp 9020 863
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 315 11592
imp 390 11593
imp 11594 89
imp 306 11595
imp 11596 89
imp 11597 89
imp 11587 11598
imp 11599 89
spec 1328 5 2658
subst 11600 0 1 8586 11601
mp 383 11586 11602
intro 11603
mp 1335 2658 11604
intro 11605
mp 192 11585 11606
intro 11607
dne 11608
mp 1335 2658 11609
intro 11610
imp 398 11600
spec 1331 5 2658
spec 11612 1 11613
mp 303 11614 2658
mp 383 11586 11615
intro 11616
mp 1335 2658 11617
intro 11618
mp 11485 11611 11619
intro 11620
dne 11621
gen 11622
gen 11623
mp 1337 11484 11624
intro 11625
mp 305 2658 10665
spec 181 51 2658
imp 121 1253
imp 390 11629
imp 108 1253
imp 310 11631
all 11632
spec 125 227 2658
spec 11633 5 11634
spec 11630 51 11635
mp 310 11636 2658
mp 303 11637 2658
mp 2069 11628 11638
intro 11639
dne 11640
intro 11641
intro 11642
mp 377 11249 11643
intro 11644
mp 380 11627 11645
intro 11646
intro 11647
gen 11648
gen 11649
mp 1332 11626 11650
intro 11651
mp 1297 2658 10665
mp 1298 2658 10665
= 2 0
imp 11655 89
all 11656
imp 11657 89
imp 97 315
imp 1302 11659
spec 3792 0 3793
spec 11660 0 11661
mp 1302 11662 2658
spec 92 0 2658
mp 11658 11663 11664
mp 1302 3762 11665
intro 11666
dne 11667
intro 11668
intro 11669
mp 1322 11654 11670
intro 11671
mp 1325 11653 11672
intro 11673
gen 11674
mp 1329 11652 11675
intro 11676
s 6
= 11678 0
imp 11679 191
= 311 267
imp 11681 89
all 11682
imp 11683 89
= 8 1264
imp 11685 89
all 11686
imp 11687 89
s 1264
+ 11689 1
= 11690 459
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 11688 11695
imp 11696 89
imp 11697 89
imp 454 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11684 11703
imp 390 11704
imp 11705 89
imp 11680 11706
imp 11707 89
imp 11708 89
imp 399 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 1289 11714
all 11715
imp 303 191
= 51 0
imp 11718 191
= 228 362
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 1296 11724
imp 11725 89
imp 11726 89
imp 831 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 3473 11732
imp 310 11733
imp 11734 89
imp 11719 11735
imp 11736 89
imp 11737 89
imp 11717 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
ind 1289
imp 11718 304
= 228 1307
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 1296 11750
imp 11751 89
imp 11752 89
imp 720 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 3473 11758
imp 1253 11759
imp 11760 89
imp 11745 11761
imp 11762 89
imp 11763 89
imp 1297 11764
imp 11765 89
spec 11741 0 2658
spec 385 1 2658
spec 384 51 11768
mp 1253 11769 2658
mp 11766 11767 11770
intro 11771
mp 11743 11744 11772
= 267 0
imp 11774 191
= 311 1264
imp 11776 89
all 11777
imp 11778 89
= 8 756
imp 11780 89
all 11781
imp 11782 89
s 756
+ 11784 1
= 11785 264
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
imp 11792 89
imp 1766 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11779 11798
imp 495 11799
imp 11800 89
imp 11775 11801
imp 11802 89
imp 11803 89
imp 11488 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
= 168 0
imp 11810 191
= 8 427
imp 11812 89
all 11813
imp 11814 89
+ 756 1
= 11816 264
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11815 11821
imp 11822 89
imp 11823 89
imp 1766 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 10844 11829
imp 495 11830
imp 11831 89
imp 11811 11832
imp 11833 89
imp 11834 89
imp 11488 11835
imp 11836 89
imp 11837 11829
imp 10844 11838
imp 495 11839
imp 11540 11532
imp 394 11841
imp 1865 11842
all 11843
spec 485 17 2658
spec 11844 6 11845
spec 11840 1 11846
mp 390 11847 2658
spec 490 5 2658
mp 1259 11848 11849
mp 1286 11850 2658
= 1264 0
imp 11852 191
= 311 756
imp 11854 89
all 11855
imp 11856 89
= 8 9164
imp 11858 89
all 11859
imp 11860 89
s 9164
+ 11862 1
= 11863 691
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11861 11868
imp 11869 89
imp 11870 89
imp 11519 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11857 11876
imp 1865 11877
imp 11878 89
imp 11853 11879
imp 11880 89
imp 11881 89
imp 11505 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 503 1254
imp 11774 1254
imp 9160 527
all 11890
all 11891
imp 11892 9180
imp 11893 89
imp 11894 89
imp 243 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 11793
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11779 11908
imp 495 11909
imp 11910 89
imp 11889 11911
imp 11912 89
imp 11913 89
imp 11888 11914
imp 11915 89
spec 11885 6 2658
imp 1870 11810
imp 191 11810
imp 8187 9791
imp 11920 89
imp 11921 89
imp 243 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
= 169 691
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 204 11935
imp 11936 89
imp 11937 89
imp 11930 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 315 11943
imp 1865 11944
imp 11945 89
imp 11919 11946
imp 11947 89
imp 11948 89
imp 11918 11949
imp 11950 89
+ 459 1
= 11952 1264
imp 11953 89
all 11954
imp 11955 89
* 17 263
+ 11957 1
= 11958 5
imp 11959 89
all 11960
imp 11961 89
= 8 11957
imp 11963 89
all 11964
imp 11965 89
= 459 1
imp 11966 11967
imp 11962 11968
spec 214 798 2658
spec 11969 267 11970
= 11785 5
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 11976 11783
spec 225 267 2658
spec 11977 798 11978
mp 11695 11979 2658
mp 11956 11971 11980
mp 1269 11981 2658
imp 752 423
all 11983
all 11984
= 11412 758
imp 11986 89
all 11987
imp 11988 89
+ 763 11410
= 17 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 11989 11995
imp 11996 89
imp 11997 89
imp 11985 11998
imp 11999 89
imp 12000 89
imp 243 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 11903 11951
imp 1865 12010
imp 6208 400
= 169 317
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 204 12017
imp 12018 89
imp 12019 89
imp 9847 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 315 12025
imp 6204 12026
imp 12027 89
imp 855 12028
imp 12029 89
imp 12030 89
imp 12012 12031
imp 12032 89
imp 11519 12033
imp 6204 12034
all 12035
spec 880 112 2658
spec 12036 6 12037
spec 12011 798 12038
mp 495 12039 2658
= 11440 9166
imp 12041 89
all 12042
imp 12043 89
+ 9171 11438
= 17 12045
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 12044 12050
imp 12051 89
imp 12052 89
imp 11892 12053
imp 12054 89
imp 12055 89
imp 243 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 558 12064
= 8190 758
imp 12066 89
all 12067
imp 12068 89
+ 763 8188
= 17 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12069 12075
imp 12076 89
imp 12077 89
imp 9822 12078
imp 12079 89
imp 12080 89
imp 243 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 11519 12089
all 12090
spec 1248 112 2658
spec 12091 5 12092
spec 12065 1 12093
mp 454 12094 2658
mp 12009 12040 12095
subst 11951 798 267 11982 12096
mp 11916 11917 12097
intro 12098
mp 11887 2658 12099
intro 12100
imp 11774 400
imp 558 11793
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 11779 12107
imp 495 12108
imp 12109 89
imp 12102 12110
imp 12111 89
imp 12112 89
imp 504 12113
imp 12114 89
spec 11885 5 2658
imp 11852 505
imp 1916 11871
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 11857 12122
imp 1865 12123
imp 12124 89
imp 12117 12125
imp 12126 89
imp 12127 89
imp 1871 12128
imp 12129 89
imp 11789 12130
imp 11783 12131
imp 558 12132
imp 11857 12133
imp 1865 12134
= 311 9164
imp 12136 89
all 12137
imp 12138 89
= 756 0
imp 12140 400
= 8 5642
imp 12142 89
all 12143
imp 12144 89
s 5642
+ 12146 1
= 12147 317
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12145 12152
imp 12153 89
imp 12154 89
imp 9847 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12139 12160
imp 6204 12161
imp 12162 89
imp 12141 12163
imp 12164 89
imp 12165 89
imp 12012 12166
imp 12167 89
imp 11867 12168
imp 11861 12169
imp 11519 12170
imp 12139 12171
imp 6204 12172
all 12173
= 337 317
imp 12175 89
all 12176
imp 12177 89
imp 6291 400
= 563 408
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 562 12184
imp 12185 89
imp 12186 89
imp 8547 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 499 12192
imp 6287 12193
imp 12194 89
imp 506 12195
imp 12196 89
imp 12197 89
imp 12179 12198
imp 12199 89
imp 12178 12200
imp 458 12201
imp 6361 12202
imp 499 12203
imp 6287 12204
all 12205
all 12206
spec 592 112 2658
spec 12207 267 12208
spec 12174 5 12209
spec 12135 1 12210
mp 495 12211 2658
spec 490 168 2658
mp 11779 12212 12213
mp 454 12214 2658
= 337 1264
imp 12216 89
all 12217
imp 12218 89
= 25 427
imp 12220 89
all 12221
imp 12222 89
imp 1949 108
imp 12223 12224
spec 125 1 2658
spec 124 168 12226
spec 12225 267 12227
mp 1263 12228 2658
spec 102 168 2658
mp 12219 12229 12230
mp 11688 12215 12231
mp 11694 12232 2658
mp 12115 12116 12233
intro 12234
mp 11887 2658 12235
intro 12236
mp 11695 12101 12237
intro 12238
dne 12239
intro 12240
mp 1269 2658 2658
intro 12242
intro 12243
mp 1271 2658 12244
intro 12245
dne 12246
mp 1269 12241 12247
intro 12248
mp 1263 2658 2658
intro 12250
intro 12251
mp 1271 2658 12252
intro 12253
dne 12254
mp 1263 12249 12255
intro 12256
mp 1272 2658 2658
intro 12258
intro 12259
mp 1274 2658 12260
intro 12261
dne 12262
mp 1272 12257 12263
intro 12264
mp 454 2658 2658
intro 12266
intro 12267
mp 1274 2658 12268
intro 12269
dne 12270
mp 454 12265 12271
intro 12272
mp 1275 12273 2658
mp 11887 2658 12274
intro 12275
gen 12276
mp 1277 11851 12277
intro 12278
dne 12279
mp 11809 2658 12280
intro 12281
gen 12282
mp 1288 2658 12283
intro 12284
dne 12285
intro 12286
gen 12287
mp 11716 11773 12288
intro 12289
gen 12290
mp 1292 11677 12291
intro 12292
* 127 402
s 12294
+ 12295 1
= 12296 9166
imp 12297 89
all 12298
imp 12299 89
+ 9171 12294
= 17 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12300 12306
imp 12307 89
imp 12308 89
imp 9675 12309
imp 12310 89
imp 12311 89
imp 243 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
* 263 316
s 12321
+ 12322 1
= 12323 5644
imp 12324 89
all 12325
imp 12326 89
+ 5649 12321
= 17 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 12327 12333
imp 12334 89
imp 12335 89
imp 9778 12336
imp 12337 89
imp 12338 89
imp 243 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
= 7 958
imp 12348 89
all 12349
imp 12350 89
* 1 958
+ 12352 5
= 402 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 12351 12358
imp 12359 89
imp 12360 262
imp 5635 12361
all 12362
all 12363
imp 12364 89
imp 12335 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
all 12371
imp 1084 262
imp 5763 12373
all 12374
all 12375
imp 12376 89
imp 5782 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
* 17 127
= 511 1154
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 1152 12391
imp 12392 89
imp 12393 262
imp 406 12394
all 12395
all 12396
imp 12397 89
imp 442 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
all 12406
all 12407
spec 1177 5 2658
spec 12408 1 12409
spec 1175 336 12410
spec 12385 12386 12411
* 402 407
s 12413
+ 12414 1
= 12415 5769
imp 12416 89
all 12417
imp 12418 89
+ 5774 12413
= 17 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12419 12425
imp 12426 89
imp 12427 89
imp 9891 12428
imp 12429 89
imp 12430 89
imp 243 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 8263 6225
all 12440
all 12441
* 316 511
s 12443
+ 12444 1
= 12445 8269
imp 12446 89
all 12447
imp 12448 89
+ 8274 12443
= 17 12450
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 12449 12455
imp 12456 89
imp 12457 89
imp 12442 12458
imp 12459 89
imp 12460 89
imp 243 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
= 112 236
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 234 12474
imp 12475 89
= 263 255
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 253 12481
imp 12482 89
= 263 1881
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 1880 12488
imp 12489 89
imp 12483 12490
imp 5763 12491
all 12492
all 12493
= 112 12420
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12419 12499
imp 12500 89
imp 12501 89
imp 12494 12502
imp 12503 89
imp 12504 89
imp 12476 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
spec 12467 5 2658
spec 12508 1 2658
s 3873
= 228 12513
imp 12514 89
all 12515
imp 12516 89
* 1 12513
+ 12518 51
= 127 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12517 12524
imp 12525 89
= 311 748
imp 12527 89
all 12528
imp 12529 89
= 311 2827
imp 12531 89
all 12532
imp 12533 89
s 3952
= 7 12535
imp 12536 89
all 12537
imp 12538 89
* 1 12535
+ 12540 5
= 263 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12539 12546
imp 12547 89
s 2256
= 7 12549
imp 12550 89
all 12551
imp 12552 89
* 1 12549
+ 12554 5
= 112 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12553 12560
imp 12561 89
imp 12548 12562
imp 12534 12563
spec 12363 0 2658
spec 12564 51 12565
spec 490 263 2658
mp 12530 12566 12567
mp 12526 12568 2658
mp 243 2658 12569
imp 4011 89
* 267 263
s 12572
= 514 12573
imp 12574 89
all 12575
imp 12576 89
* 1 12573
+ 12578 512
= 402 12579
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 12577 12584
imp 12585 89
+ 267 1
= 12587 2365
imp 12588 89
all 12589
imp 12590 89
= 1265 2132
imp 12592 89
all 12593
imp 12594 89
* 1264 402
s 12596
= 7 12597
imp 12598 89
all 12599
imp 12600 89
* 1 12597
+ 12602 5
= 316 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12601 12608
imp 12609 89
* 1264 127
s 12611
= 7 12612
imp 12613 89
all 12614
imp 12615 89
* 1 12612
+ 12617 5
= 263 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12616 12623
imp 12624 89
imp 12610 12625
imp 12595 12626
* 1 407
imp 1161 12360
imp 8263 12629
all 12630
spec 12631 6 2658
spec 12627 12628 12632
= 1265 6
imp 12634 89
all 12635
imp 12636 89
imp 2307 12637
spec 175 6 2658
spec 12638 316 12639
mp 1625 12640 2658
mp 12591 12633 12641
* 336 402
s 12643
= 7 12644
imp 12645 89
all 12646
imp 12647 89
* 1 12644
+ 12649 5
= 316 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12648 12655
imp 12656 89
= 1876 12597
imp 12658 89
all 12659
imp 12660 89
+ 12602 1874
= 316 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12661 12667
imp 12668 89
imp 12657 12669
imp 7780 12670
* 267 316
s 12672
= 6212 12673
imp 12674 89
all 12675
imp 12676 89
* 1 12673
+ 12678 6210
= 407 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 12677 12684
imp 12685 89
imp 1161 12686
imp 2858 12687
all 12688
spec 12689 5 2658
spec 12671 1 12690
mp 1625 12691 2658
all 12631
imp 8314 1194
all 12694
all 12695
= 337 2132
imp 12697 89
all 12698
imp 12699 89
imp 683 12657
imp 12700 12701
imp 12696 12702
= 169 3549
imp 12704 89
all 12705
imp 12706 89
* 168 511
s 12708
= 7 12709
imp 12710 89
all 12711
imp 12712 89
* 1 12709
+ 12714 5
= 1873 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12713 12720
imp 12721 89
imp 12722 1161
imp 12707 12723
all 12724
all 12725
imp 12360 1161
imp 8263 12727
imp 12726 12728
all 12729
* 168 1873
s 12731
= 7 12732
imp 12733 89
all 12734
imp 12735 89
* 1 12732
+ 12737 5
= 2204 12738
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 12736 12743
imp 12744 89
imp 12745 1193
imp 1069 12746
all 12747
all 12748
imp 1084 1193
imp 1201 12750
imp 12749 12751
all 12752
all 12753
* 168 2204
s 12755
= 7 12756
imp 12757 89
all 12758
imp 12759 89
* 1 12756
+ 12761 5
= 2124 12762
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 12760 12767
imp 12768 89
= 1873 1077
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 1075 12774
imp 12775 89
imp 12769 12776
imp 1069 12777
all 12778
all 12779
= 407 1125
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 1123 12785
imp 12786 89
imp 12787 12722
imp 1201 12788
imp 12780 12789
all 12790
all 12791
all 12792
* 168 2124
s 12794
= 7 12795
imp 12796 89
all 12797
imp 12798 89
* 1 12795
+ 12800 5
= 2175 12801
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 12799 12806
imp 12807 89
imp 12808 1084
imp 1069 12809
all 12810
all 12811
imp 1208 12745
imp 1201 12813
imp 12812 12814
all 12815
all 12816
all 12817
all 12818
= 2525 1186
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 1184 12824
imp 12825 89
imp 12826 1084
imp 1069 12827
all 12828
all 12829
= 2124 1077
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 1075 12835
imp 12836 89
imp 1208 12837
imp 1201 12838
imp 12830 12839
all 12840
all 12841
all 12842
all 12843
all 12844
spec 1217 263 2658
spec 12845 127 12846
spec 12819 112 12847
spec 12793 17 12848
spec 12754 2827 12849
spec 12730 5 12850
spec 12703 1 12851
mp 12693 12852 2658
mp 5635 12853 2658
mp 262 12854 2658
mp 12360 12692 12855
mp 12586 12642 12856
intro 12857
= 25 407
imp 12859 89
all 12860
imp 12861 89
imp 1447 2307
imp 121 12863
spec 210 5 2658
spec 12864 316 12865
= 337 6
imp 12867 89
all 12868
imp 12869 89
imp 12870 121
spec 896 5 2658
spec 12871 316 12872
mp 5635 12873 2658
mp 12862 12866 12874
mp 12571 12875 2658
mp 1625 12858 12876
mp 526 2658 12877
intro 12878
* 17 1873
s 12880
+ 12881 1
* 11678 127
s 12883
= 12882 12884
imp 12885 89
all 12886
imp 12887 89
* 1 12884
+ 12889 12880
= 263 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12888 12895
imp 12896 89
subst 1406 5 316 2658 9312
* 8318 127
s 12899
= 1876 12900
imp 12901 89
all 12902
imp 12903 89
* 1 12900
+ 12905 1874
= 263 12906
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12904 12911
imp 12912 89
* 2365 112
s 12914
= 7 12915
imp 12916 89
all 12917
imp 12918 89
* 1 12915
+ 12920 5
= 127 12921
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 12919 12926
imp 12927 89
= 3101 12915
imp 12929 89
all 12930
imp 12931 89
+ 12920 316
= 127 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 12932 12938
imp 12939 89
* 2132 127
s 12941
= 2366 12942
imp 12943 89
all 12944
imp 12945 89
* 1 12942
+ 12947 407
= 263 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12946 12953
imp 12954 89
= 7 12942
imp 12956 89
all 12957
imp 12958 89
+ 12947 5
= 263 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12959 12965
imp 12966 89
imp 12967 11013
imp 12955 12968
* 2134 263
s 12970
= 169 12971
imp 12972 89
all 12973
imp 12974 89
* 1 12971
+ 12976 17
= 402 12977
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
imp 12975 12982
imp 12983 89
= 7 12971
imp 12985 89
all 12986
imp 12987 89
+ 12976 5
= 402 12989
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 12988 12994
imp 12995 89
imp 12996 104
imp 12984 12997
all 12998
= 169 12644
imp 13000 89
all 13001
imp 13002 89
+ 12649 17
= 316 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13003 13009
imp 13010 89
imp 12657 104
imp 13011 13012
all 13013
all 13014
= 407 664
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 662 13020
imp 13021 89
= 407 676
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
imp 675 13027
imp 13028 89
imp 13029 104
imp 13022 13030
all 13031
all 13032
all 13033
spec 689 112 2658
spec 13034 17 13035
spec 13015 316 13036
spec 12999 402 13037
spec 12969 1 13038
* 2365 263
s 13040
= 3101 13041
imp 13042 89
all 13043
imp 13044 89
* 1 13041
+ 13046 316
= 402 13047
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13045 13052
imp 13053 89
= 2366 2365
imp 13055 89
all 13056
imp 13057 89
= 2133 2132
imp 13059 89
all 13060
imp 13061 89
* 2132 402
s 13063
= 7 13064
imp 13065 89
all 13066
imp 13067 89
* 1 13064
+ 13069 5
= 316 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13068 13075
imp 13076 89
imp 13077 12967
imp 13062 13078
spec 12631 316 2658
spec 13079 402 13080
spec 92 2827 2658
mp 13058 13081 13082
mp 13054 13083 2658
mp 12940 13039 13084
= 169 1002
imp 13086 89
all 13087
imp 13088 89
* 1 1002
+ 13090 17
= 263 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13089 13096
imp 13097 89
subst 13098 5 316 2658 2658
mp 12928 13085 13099
subst 12913 402 1 13100 2658
subst 12897 316 5 12898 13101
mp 526 2658 13102
intro 13103
mp 12571 12879 13104
intro 13105
dne 13106
intro 13107
intro 13108
gen 13109
gen 13110
mp 9778 2658 13111
mp 12335 13112 2658
intro 13113
mp 12338 12570 13114
intro 13115
mp 12341 12512 13116
intro 13117
mp 12510 12511 13118
intro 13119
intro 13120
mp 12364 2658 2658
intro 13122
intro 13123
mp 12366 2658 13124
intro 13125
dne 13126
mp 12364 13121 13127
intro 13128
mp 12335 2658 2658
intro 13130
intro 13131
mp 12366 2658 13132
intro 13133
dne 13134
mp 12335 13129 13135
intro 13136
mp 12367 13137 2658
mp 12469 2658 13138
intro 13139
gen 13140
mp 12369 2658 13141
intro 13142
dne 13143
mp 12439 2658 13144
intro 13145
gen 13146
mp 12372 12412 13147
intro 13148
dne 13149
intro 13150
mp 442 2658 2658
intro 13152
intro 13153
mp 821 2658 13154
intro 13155
dne 13156
mp 442 13151 13157
intro 13158
mp 820 2658 2658
intro 13160
intro 13161
mp 821 2658 13162
intro 13163
dne 13164
mp 820 13159 13165
intro 13166
mp 822 2658 2658
intro 13168
intro 13169
mp 824 2658 13170
intro 13171
dne 13172
mp 822 13167 13173
intro 13174
mp 243 2658 2658
intro 13176
intro 13177
mp 824 2658 13178
intro 13179
dne 13180
mp 243 13175 13181
intro 13182
mp 825 13183 2658
mp 12347 2658 13184
intro 13185
gen 13186
mp 827 2658 13187
intro 13188
dne 13189
mp 12320 2658 13190
intro 13191
gen 13192
mp 830 2658 13193
intro 13194
dne 13195
intro 13196
gen 13197
gen 13198
gen 13199
mp 1249 12293 13200
intro 13201
* 336 316
s 13203
= 7 13204
imp 13205 89
all 13206
imp 13207 89
* 1 13204
+ 13209 5
= 407 13210
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 13208 13215
imp 13216 89
imp 13217 89
all 13218
imp 1193 89
all 13220
imp 13221 89
= 1873 255
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 253 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
all 13232
spec 746 402 2658
spec 13233 263 13234
spec 13222 5 13235
= 169 13204
imp 13237 89
all 13238
imp 13239 89
+ 13209 17
= 407 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13240 13246
imp 13247 89
* 427 407
s 13249
= 7 13250
imp 13251 89
all 13252
imp 13253 89
* 1 13250
+ 13255 5
= 511 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13254 13261
imp 13262 89
= 169 961
imp 13264 89
all 13265
imp 13266 89
* 1 961
+ 13268 17
= 402 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13267 13274
imp 13275 89
= 7 961
imp 13277 89
all 13278
imp 13279 89
+ 13268 5
= 402 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13280 13286
imp 13287 89
* 427 402
s 13289
= 169 13290
imp 13291 89
all 13292
imp 13293 89
* 1 13290
+ 13295 17
= 316 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 13294 13301
imp 13302 89
= 7 13290
imp 13304 89
all 13305
imp 13306 89
+ 13295 5
= 316 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 13307 13313
imp 13314 89
imp 13315 104
imp 13303 13316
* 531 316
s 13318
= 169 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 17
= 407 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
= 7 13319
imp 13333 89
all 13334
imp 13335 89
+ 13324 5
= 407 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
imp 13336 13342
imp 13343 89
imp 13344 104
imp 13332 13345
all 13346
* 336 407
s 13348
= 169 13349
imp 13350 89
all 13351
imp 13352 89
* 1 13349
+ 13354 17
= 511 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13353 13360
imp 13361 89
= 7 13349
imp 13363 89
all 13364
imp 13365 89
+ 13354 5
= 511 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13366 13372
imp 13373 89
imp 13374 104
imp 13362 13375
all 13376
all 13377
= 1873 664
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 662 13383
imp 13384 89
= 1873 676
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 675 13390
imp 13391 89
imp 13392 104
imp 13385 13393
all 13394
all 13395
all 13396
spec 689 263 2658
spec 13397 127 13398
spec 13378 17 13399
spec 13347 1 13400
spec 13317 5 13401
imp 13263 13315
imp 10709 13403
imp 406 12723
all 13405
spec 13406 17 2658
spec 13404 1 13407
mp 10701 13408 2658
mp 13217 13409 2658
mp 13288 13402 13410
mp 13276 13411 2658
subst 13263 1 5 13412 2658
mp 13248 2658 13413
intro 13414
gen 13415
mp 13219 13236 13416
intro 13417
dne 13418
intro 13419
intro 13420
intro 13421
gen 13422
gen 13423
gen 13424
gen 13425
gen 13426
gen 13427
gen 13428
mp 1218 13202 13429
intro 13430
imp 562 908
imp 315 13432
all 13433
+ 263 17
+ 13435 1
= 13436 5
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13434 13441
imp 13442 89
imp 13443 89
imp 315 13444
imp 13445 89
imp 13446 89
all 13447
+ 402 112
+ 13449 1
= 13450 5
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 911 13455
imp 13456 89
imp 13457 89
imp 315 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
spec 921 113 2658
spec 13463 5 13464
imp 1193 262
imp 510 13466
all 13467
all 13468
imp 13469 89
imp 1734 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 1161 1132
imp 406 13479
all 13480
all 13481
imp 13482 89
all 13483
imp 1920 908
imp 315 13485
all 13486
imp 1193 1132
imp 510 13488
all 13489
all 13490
imp 13491 89
all 13492
imp 13493 89
imp 6112 13494
imp 13487 13495
imp 315 13496
= 3195 5
imp 13498 89
all 13499
imp 13500 89
imp 12722 1132
imp 1069 13502
all 13503
all 13504
imp 13505 89
all 13506
imp 13507 89
imp 13501 13508
imp 911 13509
imp 315 13510
all 13511
= 3229 5
imp 13513 89
all 13514
imp 13515 89
= 2204 1077
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 1075 13521
imp 13522 89
imp 13523 1132
imp 1069 13524
all 13525
all 13526
imp 13527 89
all 13528
imp 13529 89
imp 13516 13530
imp 911 13531
imp 315 13532
all 13533
all 13534
spec 1145 127 2658
spec 13535 112 13536
spec 13512 17 13537
spec 13497 1 13538
mp 315 13539 2658
mp 13434 13540 2658
= 1866 13435
imp 13542 89
all 13543
imp 13544 89
= 3189 13449
imp 13546 89
all 13547
imp 13548 89
imp 13454 6112
imp 13549 13550
= 3195 17
imp 13552 89
all 13553
imp 13554 89
imp 108 13501
imp 13555 13556
all 13557
spec 125 127 2658
spec 13558 7267 13559
spec 13551 1 13560
= 7267 7267
spec 13543 5 2658
refl 7267
law 13564
mp 13562 13563 13565
intro 13566
mp 13545 13561 13567
mp 13440 13568 2658
mp 3113 13541 13569
imp 12722 262
imp 1625 13571
all 13572
all 13573
imp 13574 89
imp 1660 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
* 531 112
s 13584
= 563 13585
imp 13586 89
all 13587
imp 13588 89
* 1 13585
+ 13590 127
= 5 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13589 13596
imp 13597 89
= 127 12353
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 12351 13603
imp 13604 89
= 112 12353
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 12351 13610
imp 13611 89
imp 13605 13612
imp 510 13613
all 13614
all 13615
imp 13616 89
imp 13598 13617
imp 13618 89
imp 13619 89
all 13620
imp 1920 993
imp 315 13622
all 13623
imp 5703 1055
imp 315 13625
all 13626
* 748 127
s 13628
= 169 13629
imp 13630 89
all 13631
imp 13632 89
* 1 13629
+ 13634 17
= 5 13635
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
imp 13633 13640
imp 13641 89
= 263 1077
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 1075 13647
imp 13648 89
imp 13649 1091
imp 1625 13650
all 13651
all 13652
imp 13653 89
imp 13642 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 458 13659
imp 13627 13660
imp 499 13661
imp 458 949
imp 315 13663
all 13664
= 5 13269
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 13267 13670
imp 13671 89
= 402 1154
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 1152 13677
imp 13678 89
= 112 1154
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 1152 13684
imp 13685 89
imp 13679 13686
imp 1069 13687
all 13688
all 13689
imp 13690 89
imp 13672 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 562 13696
imp 13665 13697
imp 945 13698
all 13699
spec 1107 1 2658
spec 1106 5 13701
spec 13700 112 13702
spec 13662 17 13703
mp 394 13704 2658
mp 13624 13705 2658
= 13450 17
imp 13707 89
all 13708
imp 13709 89
= 113 13449
imp 13711 89
all 13712
imp 13713 89
+ 316 127
= 128 13715
imp 13716 89
all 13717
imp 13718 89
+ 13715 1
= 13720 5
imp 13721 89
all 13722
imp 13723 89
imp 13724 1117
imp 13719 13725
spec 6121 13435 6122
spec 13726 5 13727
+ 17 263
= 13729 13435
spec 13712 263 2658
spec 7306 263 7307
mp 13730 13731 13732
intro 13733
mp 13714 13728 13734
mp 13710 13735 2658
mp 117 13706 13736
= 2959 2829
imp 13738 89
all 13739
imp 13740 89
+ 2834 402
= 17 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13741 13747
imp 13748 89
imp 12745 262
imp 2823 13750
all 13751
all 13752
imp 13753 89
imp 13749 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
spec 13760 1 2658
imp 1193 13612
imp 510 13764
all 13765
all 13766
imp 13767 89
imp 13598 13768
imp 13769 89
spec 13578 17 2658
mp 13598 2658 2658
= 263 12650
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 12648 13777
imp 13778 89
= 127 12650
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 12648 13784
imp 13785 89
imp 13779 13786
imp 7759 13787
= 263 1154
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 1152 13793
imp 13794 89
imp 13679 13795
imp 2823 13796
all 13797
spec 13798 5 2658
spec 13788 1 13799
mp 510 13800 2658
* 336 511
s 13802
= 7 13803
imp 13804 89
all 13805
imp 13806 89
* 1 13803
+ 13808 5
= 1873 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 13807 13814
imp 13815 89
imp 13816 13779
imp 7759 13817
imp 12745 13679
imp 2823 13819
all 13820
spec 13821 5 2658
spec 13818 1 13822
mp 510 13823 2658
mp 1193 13824 2658
mp 13605 13801 13825
intro 13826
intro 13827
gen 13828
gen 13829
mp 13767 13772 13830
intro 13831
mp 13770 13771 13832
intro 13833
mp 13580 13763 13834
intro 13835
intro 13836
mp 13616 2658 2658
intro 13838
intro 13839
mp 13618 2658 13840
intro 13841
dne 13842
mp 13616 13837 13843
intro 13844
intro 13772
intro 13846
mp 13618 2658 13847
intro 13848
dne 13849
mp 13598 13845 13850
intro 13851
mp 13619 13852 2658
mp 13762 2658 13853
intro 13854
gen 13855
mp 13621 13737 13856
intro 13857
dne 13858
mp 13583 2658 13859
intro 13860
gen 13861
mp 13484 13570 13862
intro 13863
dne 13864
intro 13865
mp 13440 2658 2658
intro 13867
intro 13868
mp 13442 2658 13869
intro 13870
dne 13871
mp 13440 13866 13872
intro 13873
mp 13434 2658 2658
intro 13875
intro 13876
mp 13442 2658 13877
intro 13878
dne 13879
mp 13434 13874 13880
intro 13881
mp 13443 2658 2658
intro 13883
intro 13884
mp 13445 2658 13885
intro 13886
dne 13887
mp 13443 13882 13888
intro 13889
mp 315 2658 2658
intro 13891
intro 13892
mp 13445 2658 13893
intro 13894
dne 13895
mp 315 13890 13896
intro 13897
mp 13446 13898 2658
mp 13478 2658 13899
intro 13900
gen 13901
mp 13448 13465 13902
intro 13903
dne 13904
gen 13905
gen 13906
gen 13907
gen 13908
mp 1178 13431 13909
intro 13910
imp 1161 13612
imp 7266 13912
all 13913
all 13914
imp 13915 89
all 13916
imp 13917 89
imp 458 13918
all 13919
= 25 17
imp 13921 89
all 13922
imp 13923 89
spec 13919 5 2658
spec 92 5 2658
mp 13924 13925 13926
intro 13927
= 169 427
imp 13929 89
all 13930
imp 13931 89
imp 13932 13912
all 13933
all 13934
imp 13935 89
all 13936
imp 13937 89
imp 1000 13938
imp 13919 13939
all 13940
= 2 17
imp 13942 89
all 13943
imp 13944 89
imp 247 1133
all 13946
all 13947
imp 13948 89
all 13949
imp 13950 89
imp 13945 13951
ind 13919
= 0 255
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 253 13958
imp 13959 89
imp 12360 13960
imp 247 13961
all 13962
all 13963
spec 13949 0 2658
= 169 17
imp 13966 89
all 13967
imp 13968 89
spec 181 5 2658
= 337 0
imp 13971 89
all 13972
imp 13973 89
imp 97 2307
imp 13974 13975
= 563 17
imp 13977 89
all 13978
imp 13979 89
imp 108 1949
imp 13980 13981
all 13982
spec 125 6 2658
spec 13983 0 13984
spec 13976 5 13985
mp 247 13986 2658
spec 97 5 2658
mp 13945 13987 13988
mp 13969 13970 13989
intro 13990
dne 13991
intro 13992
intro 13993
gen 13994
gen 13995
mp 13964 13965 13996
intro 13997
intro 13998
mp 13952 13953 13999
mp 458 2658 2658
= 169 531
imp 14002 89
all 14003
imp 14004 89
imp 1193 1091
imp 14005 14006
all 14007
all 14008
imp 14009 89
all 14010
imp 14011 89
imp 12657 89
all 14013
imp 1161 89
all 14015
imp 14016 89
= 511 255
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 253 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
all 14027
spec 746 263 2658
spec 14028 127 14029
spec 14017 5 14030
imp 12722 13686
imp 752 14032
all 14033
all 14034
imp 14035 89
all 14036
imp 14037 89
* 427 263
s 14039
= 169 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 17
= 5 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
imp 13795 13686
imp 406 14054
all 14055
all 14056
imp 14057 89
imp 14053 14058
imp 14059 89
imp 14060 89
all 14061
= 59 402
imp 14063 89
all 14064
imp 14065 89
imp 1920 14066
imp 315 14067
all 14068
* 531 402
s 14070
= 169 14071
imp 14072 89
all 14073
imp 14074 89
* 1 14071
+ 14076 17
= 5 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14075 14082
imp 14083 89
= 402 1186
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 1184 14089
imp 14090 89
= 112 1186
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 1184 14096
imp 14097 89
imp 14091 14098
imp 510 14099
all 14100
all 14101
imp 14102 89
imp 14084 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 1920 14108
imp 14069 14109
imp 1852 14110
= 59 316
imp 14112 89
all 14113
imp 14114 89
imp 458 14115
imp 315 14116
all 14117
= 5 13241
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
imp 13240 14123
imp 14124 89
= 316 12715
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 12713 14130
imp 14131 89
= 112 12715
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 12713 14137
imp 14138 89
imp 14132 14139
imp 1069 14140
all 14141
all 14142
imp 14143 89
imp 14125 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 5703 14149
imp 14118 14150
imp 5730 14151
all 14152
= 407 1077
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 1075 14158
imp 14159 89
imp 14160 1091
imp 1069 14161
all 14162
all 14163
imp 14164 89
imp 1065 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 458 14170
imp 1058 14171
imp 499 14172
all 14173
all 14174
spec 1107 5 2658
spec 14175 112 14176
spec 14153 17 14177
spec 14111 1 14178
mp 945 14179 2658
imp 5734 14066
imp 315 14181
spec 14182 1 2658
mp 315 14183 2658
imp 3113 108
imp 6347 14185
spec 124 112 12226
spec 14186 263 14187
mp 562 14188 2658
mp 6108 14189 2658
mp 5703 14184 14190
intro 14191
intro 14192
gen 14193
mp 952 14180 14194
= 3195 127
imp 14196 89
all 14197
imp 14198 89
imp 13516 108
imp 12862 14200
spec 124 402 12226
spec 14201 112 14202
* 427 316
s 14204
= 7 14205
imp 14206 89
all 14207
imp 14208 89
* 1 14205
+ 14210 5
= 407 14211
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 14209 14216
imp 14217 89
imp 14218 5803
imp 1193 5125
all 14220
= 8 1873
imp 14222 89
all 14223
imp 14224 89
imp 13229 14225
all 14226
all 14227
spec 1112 402 2658
spec 14228 263 14229
spec 14221 17 14230
spec 14219 1 14231
mp 12657 14232 2658
mp 5734 14203 14233
mp 14199 14234 2658
mp 562 14195 14235
imp 12745 14098
imp 9160 14237
all 14238
all 14239
imp 14240 89
all 14241
imp 14242 89
spec 14241 1 2658
= 5 263
imp 14245 89
= 337 316
imp 14247 89
all 14248
imp 14249 89
= 402 13367
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 13366 14255
imp 14256 89
= 127 13367
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 13366 14262
imp 14263 89
imp 14257 14264
imp 14250 14265
= 263 12715
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 12713 14271
imp 14272 89
imp 14132 14273
imp 1625 14274
all 14275
spec 14276 5 2658
spec 14266 1 14277
mp 406 14278 2658
* 336 1873
s 14280
= 7 14281
imp 14282 89
all 14283
imp 14284 89
* 1 14281
+ 14286 5
= 2204 14287
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 14285 14292
imp 14293 89
imp 14294 14257
imp 14250 14295
imp 12769 14132
imp 1625 14297
all 14298
spec 14299 5 2658
spec 14296 1 14300
mp 406 14301 2658
mp 12722 14302 2658
mp 13795 14279 14303
intro 14304
spec 12864 263 12865
spec 12871 263 12872
mp 752 14307 2658
mp 6132 14306 14308
mp 14246 14309 2658
mp 406 14305 14310
mp 13686 2658 14311
intro 14312
* 6 407
s 14314
= 169 14315
imp 14316 89
all 14317
imp 14318 89
* 1 14315
+ 14320 17
= 127 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14319 14326
imp 14327 89
subst 1406 5 263 2658 9312
* 748 511
s 14330
= 7 14331
imp 14332 89
all 14333
imp 14334 89
* 1 14331
+ 14336 5
= 1873 14337
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 14335 14342
imp 14343 89
* 2827 407
s 14345
= 7 14346
imp 14347 89
all 14348
imp 14349 89
* 1 14346
+ 14351 5
= 127 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 14350 14357
imp 14358 89
= 563 14331
imp 14360 89
all 14361
imp 14362 89
+ 14336 127
= 1873 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14363 14369
imp 14370 89
* 2827 1873
s 14372
= 1645 14373
imp 14374 89
all 14375
imp 14376 89
* 1 14373
+ 14378 263
= 2204 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14377 14384
imp 14385 89
= 7 14373
imp 14387 89
all 14388
imp 14389 89
+ 14378 5
= 2204 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14390 14396
imp 14397 89
imp 14398 7186
imp 14386 14399
* 2365 2204
s 14401
= 169 14402
imp 14403 89
all 14404
imp 14405 89
* 1 14402
+ 14407 17
= 2124 14408
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 14406 14413
imp 14414 89
= 7 14402
imp 14416 89
all 14417
imp 14418 89
+ 14407 5
= 2124 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14419 14425
imp 14426 89
imp 14427 104
imp 14415 14428
all 14429
* 336 2124
s 14431
= 169 14432
imp 14433 89
all 14434
imp 14435 89
* 1 14432
+ 14437 17
= 2175 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 14436 14443
imp 14444 89
= 7 14432
imp 14446 89
all 14447
imp 14448 89
+ 14437 5
= 2175 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
imp 14457 104
imp 14445 14458
all 14459
all 14460
= 2525 664
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 662 14466
imp 14467 89
= 2525 676
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 675 14473
imp 14474 89
imp 14475 104
imp 14468 14476
all 14477
all 14478
all 14479
spec 689 511 2658
spec 14480 407 14481
spec 14461 263 14482
spec 14430 112 14483
spec 14400 1 14484
mp 14371 14485 2658
mp 14344 14486 2658
subst 14359 112 1 14487 2658
intro 14488
* 6 1873
s 14490
= 169 14491
imp 14492 89
all 14493
imp 14494 89
* 1 14491
+ 14496 17
= 2204 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14495 14502
imp 14503 89
refl 263
law 14505
subst 1556 263 5 14329 14506
subst 14504 5 263 14507 2658
mp 14344 14489 14508
subst 14328 263 5 14329 14509
mp 13686 2658 14510
intro 14511
mp 14246 14313 14512
intro 14513
dne 14514
intro 14515
intro 14516
gen 14517
gen 14518
mp 14035 14244 14519
intro 14520
intro 14521
mp 14057 2658 2658
intro 14523
intro 14524
mp 14059 2658 14525
intro 14526
dne 14527
mp 14057 14522 14528
intro 14529
mp 14053 2658 2658
intro 14531
intro 14532
mp 14059 2658 14533
intro 14534
dne 14535
mp 14053 14530 14536
intro 14537
mp 14060 14538 2658
mp 14243 2658 14539
intro 14540
gen 14541
mp 14062 14236 14542
intro 14543
dne 14544
mp 14038 2658 14545
intro 14546
gen 14547
mp 14014 14031 14548
intro 14549
dne 14550
mp 14012 2658 14551
intro 14552
gen 14553
mp 13917 14001 14554
intro 14555
dne 14556
intro 14557
= 25 168
imp 14559 89
all 14560
imp 14561 89
imp 186 108
imp 14562 14563
spec 124 193 12226
spec 14564 17 14565
spec 102 1 2658
mp 102 14566 14567
mp 1000 14568 2658
mp 458 14558 14569
intro 14570
intro 14571
gen 14572
mp 13941 14000 14573
mp 13920 13928 14574
intro 14575
intro 14576
intro 14577
gen 14578
gen 14579
gen 14580
gen 14581
mp 1146 13911 14582
intro 14583
mp 259 2658 2658
intro 14585
intro 14586
mp 261 2658 14587
intro 14588
dne 14589
+ 5 254
= 14591 127
spec 6345 254 2658
* 5 658
+ 17 14594
= 14595 1
subst 1561 127 255 2658 6180
spec 7328 254 7329
subst 14596 255 127 14597 14598
mp 14592 14593 14599
intro 14600
mp 6347 2658 14601
intro 14602
gen 14603
mp 258 14590 14604
intro 14605
dne 14606
intro 14607
gen 14608
gen 14609
gen 14610
gen 14611
mp 1113 14584 14612
intro 14613
s 10962
* 14615 1
* 14040 17
s 14617
= 14616 14618
imp 14619 89
all 14620
imp 14621 89
imp 1360 14622
all 14623
imp 14624 89
all 14625
imp 204 949
imp 315 14627
all 14628
* 6 402
s 14630
* 14631 1
* 12644 17
s 14633
= 14632 14634
imp 14635 89
all 14636
imp 14637 89
imp 1000 14638
all 14639
imp 14640 89
all 14641
imp 14642 89
imp 14629 14643
imp 945 14644
spec 1017 17 2658
spec 14645 5 14646
mp 499 14647 2658
mp 1058 14648 2658
= 337 14040
imp 14650 89
all 14651
imp 14652 89
+ 14045 112
= 5 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14653 14659
imp 14660 89
imp 1161 13686
imp 406 14662
all 14663
all 14664
imp 14665 89
imp 14661 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
* 658 5
s 14672
* 657 263
+ 14674 17
* 14673 14675
+ 263 14676
= 14677 664
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 662 14682
imp 14683 89
* 14071 112
s 14685
* 14070 316
+ 14687 127
* 14686 14688
+ 316 14689
= 14690 1077
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 1075 14695
imp 14696 89
imp 1084 14697
imp 1069 14698
all 14699
all 14700
imp 14701 89
imp 14684 14702
imp 14703 89
s 643
* 248 127
+ 14706 5
* 14705 14707
+ 127 14708
spec 14669 14709 2658
= 25 657
imp 14711 89
all 14712
imp 14713 89
imp 121 12870
spec 175 5 2658
spec 14715 248 14716
= 128 657
imp 14718 89
all 14719
imp 14720 89
= 25 127
imp 14722 89
all 14723
imp 14724 89
imp 3113 121
imp 6061 14726
spec 6722 112 6723
spec 14727 248 14728
mp 14725 14729 2658
+ 3952 1
= 14731 657
imp 14732 89
all 14733
imp 14734 89
= 128 3952
imp 14736 89
all 14737
imp 14738 89
* 51 263
= 1866 14740
imp 14741 89
all 14742
imp 14743 89
+ 14740 1
= 14745 5
imp 14746 89
all 14747
imp 14748 89
imp 14749 3113
imp 14744 14750
= 3189 17
imp 14752 89
all 14753
imp 14754 89
imp 108 6112
imp 14755 14756
all 14757
spec 125 112 2658
spec 14758 3873 14759
spec 14751 248 14760
= 112 3873
imp 7186 3113
spec 110 112 2658
spec 14763 3873 14764
spec 56 112 2658
refl 3873
law 14767
subst 3953 3873 112 14766 14768
mp 14762 14765 14769
mp 14739 14761 14770
= 14745 428
imp 14772 89
all 14773
imp 14774 89
imp 3113 14775
imp 10848 14776
= 311 531
imp 14778 89
all 14779
imp 14780 89
+ 2256 1
= 14782 532
imp 14783 89
all 14784
imp 14785 89
imp 108 14786
imp 14781 14787
all 14788
= 14782 148
imp 14790 89
all 14791
imp 14792 89
imp 108 14793
imp 499 14794
all 14795
all 14796
spec 157 51 2658
spec 14797 168 14798
spec 14789 112 14799
spec 14777 112 14800
spec 490 17 2658
mp 10844 14801 14802
mp 3100 14803 3168
mp 14735 14771 14804
mp 14721 14730 14805
mp 14714 14717 14806
mp 662 2658 14807
* 1 14707
+ 14809 127
* 14810 249
+ 14811 5
= 14709 14812
spec 14679 14810 2658
s 1032
* 14815 14675
+ 263 14816
* 1 14675
+ 14818 263
* 14819 658
+ 14820 17
= 14817 14821
* 14040 1
s 14823
* 14039 402
+ 14825 5
* 14824 14826
+ 402 14827
* 1 14826
+ 14829 402
* 14830 14040
+ 14831 5
= 14828 14832
all 14833
* 14071 1
s 14835
* 14070 17
+ 14837 5
* 14836 14838
+ 17 14839
* 1 14838
+ 14841 17
* 14842 14071
+ 14843 5
= 14840 14844
all 14845
all 14846
spec 1030 248 2658
spec 14847 127 14848
spec 14834 5 14849
spec 14822 1 14850
mp 14813 14814 14851
intro 14852
mp 14681 14808 14853
intro 14854
mp 14684 2658 14855
* 1071 1
= 14857 14689
imp 14858 89
all 14859
imp 14860 89
* 13204 1
= 14862 5
imp 14863 89
all 14864
imp 14865 89
+ 407 5
= 14867 13241
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 13240 14872
imp 14873 89
imp 14866 14874
imp 13248 14875
+ 14825 112
* 14618 14877
= 169 13250
imp 14879 89
all 14880
imp 14881 89
+ 13255 17
= 511 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14882 14888
imp 14889 89
* 13250 1
= 14891 5
imp 14892 89
all 14893
imp 14894 89
+ 511 5
= 14896 14883
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
imp 14882 14901
imp 14902 89
imp 14895 14903
imp 14890 14904
all 14905
= 169 13803
imp 14907 89
all 14908
imp 14909 89
+ 13808 17
= 1873 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 14910 14916
imp 14917 89
* 13803 1
= 14919 5
imp 14920 89
all 14921
imp 14922 89
+ 1873 5
= 14924 14911
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14910 14929
imp 14930 89
imp 14923 14931
imp 14918 14932
all 14933
all 14934
= 2204 664
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 662 14940
imp 14941 89
+ 2204 5
= 14943 664
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 662 14948
imp 14949 89
imp 1036 14950
imp 14942 14951
all 14952
all 14953
all 14954
spec 1050 402 2658
spec 14955 263 14956
spec 14935 5 14957
spec 14906 1 14958
spec 14876 14878 14959
mp 1084 14960 2658
= 14857 14686
imp 14962 89
all 14963
imp 14964 89
* 748 316
s 14966
* 14967 127
s 14968
= 14862 14969
imp 14970 89
all 14971
imp 14972 89
* 14969 5
= 14862 14974
imp 14975 89
all 14976
imp 14977 89
imp 14973 14978
= 14891 17
imp 14980 89
all 14981
imp 14982 89
= 14891 69
imp 14984 89
all 14985
imp 14986 89
imp 14983 14987
all 14988
spec 893 14615 2658
spec 14989 14618 14990
spec 14979 14877 14991
* 6 316
s 14993
* 14994 1
= 14995 14969
imp 14996 89
all 14997
imp 14998 89
imp 5969 14999
spec 15000 5 2658
mp 1069 15001 2658
mp 14965 14992 15002
mp 14861 14961 15003
intro 15004
intro 15005
gen 15006
gen 15007
mp 14701 14856 15008
intro 15009
mp 14704 14710 15010
intro 15011
mp 14671 2658 15012
intro 15013
gen 15014
mp 14626 14649 15015
intro 15016
dne 15017
intro 15018
intro 15019
intro 15020
gen 15021
gen 15022
gen 15023
gen 15024
mp 1108 14614 15025
intro 15026
mp 662 2658 2658
intro 15028
intro 15029
mp 670 2658 15030
intro 15031
dne 15032
mp 662 2658 15033
mp 668 2658 2658
intro 15035
intro 15036
mp 670 2658 15037
intro 15038
dne 15039
+ 402 17
= 15041 14654
imp 15042 89
all 15043
imp 15044 89
= 14823 17
imp 15046 89
all 15047
+ 316 112
+ 14076 127
= 15049 15050
imp 15051 89
all 15052
imp 15053 89
* 8 14040
+ 15055 112
= 15041 15056
spec 15052 8 2658
* 18 14071
+ 15059 127
= 7305 15060
* 5 14040
+ 15062 112
refl 402
law 15064
subst 1550 402 15063 2658 15065
* 17 14071
+ 15067 127
+ 15068 1
= 15069 15060
* 14071 5
= 1 15071
refl 14823
law 15073
subst 15072 14823 17 2658 15074
subst 1387 17 14823 15075 9933
+ 15068 15071
= 15077 1
* 127 263
* 1 15079
* 5 15079
+ 264 112
+ 15081 15082
+ 5 15083
+ 8181 15084
+ 15080 15085
+ 1 15086
= 1 15060
= 15060 1
+ 15081 264
+ 5 15090
+ 8181 15091
+ 15080 15092
+ 1 15093
+ 15094 112
* 263 402
* 5 15096
* 17 15096
+ 15098 9924
+ 17 15099
+ 691 15100
+ 15097 15101
+ 5 15102
+ 15103 127
= 15104 1
+ 15093 112
+ 1 15106
+ 15102 127
+ 5 15108
= 15109 8
= 15108 1
+ 15092 112
+ 15080 15112
+ 15101 127
+ 15097 15114
+ 15097 1
= 15115 15116
= 15114 1
+ 15091 112
+ 8181 15119
+ 15100 127
+ 691 15121
= 15122 8164
= 15121 1
+ 15090 112
+ 5 15125
+ 15099 127
+ 17 15127
= 15128 25
+ 15099 1
+ 9924 1
+ 15098 15131
= 15130 15132
* 402 316
* 112 15134
+ 15135 5
+ 15136 1
+ 15135 8
= 15137 15138
all 15139
spec 23 15081 2658
spec 15140 264 15141
spec 15133 112 15142
refl 15126
law 15144
subst 15129 15125 15083 15143 15145
+ 15100 1
+ 17 15130
= 15147 15148
+ 112 8
= 159 15150
all 15151
spec 23 5 2658
spec 15152 15090 15153
spec 15149 112 15154
subst 15124 15126 15084 15146 15155
refl 15120
law 15157
subst 15123 15119 15084 15156 15158
+ 15101 1
+ 691 15147
= 15160 15161
+ 8169 5
+ 15163 1
+ 8169 8
= 15164 15165
all 15166
spec 23 8181 2658
spec 15167 15091 15168
spec 15162 112 15169
subst 15118 15120 15085 15159 15170
refl 15113
law 15172
subst 15117 15112 15085 15171 15173
+ 15102 1
+ 15097 15160
= 15175 15176
* 17 15134
+ 15178 5
+ 15179 1
+ 15178 8
= 15180 15181
all 15182
spec 23 15080 2658
spec 15183 15092 15184
spec 15177 112 15185
subst 15111 15113 15086 15174 15186
refl 15107
law 15188
subst 15110 15106 15086 15187 15189
+ 15103 1
+ 5 15175
= 15191 15192
spec 23 1 2658
spec 22 15093 15194
spec 15193 112 15195
subst 15105 15107 15087 15190 15196
= 15060 11003
= 15059 1
+ 15079 263
+ 51 15200
* 13 15201
+ 5 17
+ 15096 402
+ 51 15204
* 15203 15205
= 15206 1
+ 15080 8181
+ 1 15208
+ 15209 15091
+ 15097 691
+ 5 15211
+ 15212 15100
= 15213 1
+ 15208 15091
+ 1 15215
+ 15211 15100
+ 5 15217
= 15218 8
+ 15211 1
+ 15097 8164
= 15220 15221
spec 15183 8181 15184
spec 15222 15091 15223
refl 15216
law 15225
subst 15219 15215 15093 15224 15226
+ 15212 1
+ 5 15220
= 15228 15229
spec 22 15208 15194
spec 15230 15091 15231
subst 15214 15216 15094 15227 15232
* 1 15201
* 5 15201
+ 15234 15235
* 5 15205
* 17 15205
+ 15237 15238
= 15239 1
+ 15209 15235
+ 15212 15238
= 15242 15228
= 15238 1
* 5 51
* 5 15200
+ 15245 15246
* 17 15204
+ 5541 15248
= 15249 1
+ 5 15246
+ 17 15248
= 15252 25
+ 15096 1
* 17 15254
+ 15098 70
= 15255 15256
* 112 8
+ 148 882
= 15258 15259
all 15260
spec 74 5 2658
spec 15261 15079 15262
spec 15257 263 15263
refl 15251
law 15265
subst 15253 15246 15090 15264 15266
+ 1 15248
= 15249 15268
refl 15247
law 15270
subst 15269 15245 5 9107 15271
subst 15250 15251 15091 15267 15272
* 17 311
+ 5541 70
= 15274 15275
spec 15261 51 15262
spec 15276 15200 15277
subst 15244 15247 15091 15273 15278
refl 15241
law 15280
subst 15243 15235 15091 15279 15281
+ 1 15238
= 15239 15283
= 15237 1
* 1 15200
+ 52 15286
* 5 15204
+ 15245 15288
= 15289 1
+ 1 15286
+ 5 15288
= 15292 8
* 5 15254
+ 15097 59
= 15294 15295
spec 74 1 2658
spec 73 15079 15297
spec 15296 263 15298
refl 15291
law 15300
subst 15293 15286 15208 15299 15301
+ 1 15288
= 15289 15303
spec 53 1 2658
refl 15287
law 15306
subst 15304 52 1 15305 15307
subst 15290 15291 15209 15302 15308
* 5 311
+ 15245 59
= 15310 15311
spec 73 51 15297
spec 15312 15200 15313
subst 15285 15287 15209 15309 15314
refl 15236
law 15316
subst 15284 15234 15209 15315 15317
subst 15240 15241 15210 15282 15318
* 15203 1
+ 59 70
= 15320 15321
spec 80 1 2658
spec 79 5 15323
spec 15322 15201 15324
subst 15207 15236 15210 15319 15325
subst 15207 15210 15094 15233 15326
* 13 14040
* 15203 14071
= 15329 15320
= 14071 1
+ 15200 51
+ 15204 51
= 15333 1
+ 51 263
+ 15079 15335
+ 15096 311
+ 51 15254
= 15337 15338
+ 15134 8
+ 15134 1
+ 5 15341
= 15340 15342
all 15343
spec 34 15079 2658
spec 15344 51 15345
spec 15339 263 15346
+ 15079 9453
+ 402 51
+ 15096 15349
= 15350 15254
+ 1 402
= 3189 15352
spec 15 263 2658
spec 15353 51 15354
refl 15348
law 15356
subst 15351 9453 15335 15355 15357
+ 15204 1
+ 15096 3189
= 15359 15360
+ 15134 5
+ 15362 1
= 15363 15340
all 15364
spec 23 15079 2658
spec 15365 263 15366
spec 15361 51 15367
subst 15334 15348 15336 15358 15368
subst 15334 15336 15201 15347 15369
s 15200
= 1 15333
+ 15200 0
s 15373
+ 15204 0
s 15375
= 15376 193
add0 15200
law 15378
refl 15374
law 15380
subst 15377 15373 15200 15379 15381
addS 15200 0
law 15383
subst 15334 15374 15371 15382 15384
refl 15332
law 15386
subst 15372 15332 15371 15385 15387
= 14071 193
= 14070 1
* 9439 263
* 15335 402
= 15392 1
+ 263 15079
spec 15353 15079 15354
+ 14740 15079
* 51 402
+ 15397 15096
+ 1 15096
= 15398 15399
spec 56 263 2658
refl 15396
law 15402
subst 15400 14740 263 15401 15403
* 15335 1
+ 55 7543
= 15405 15406
spec 5618 127 5619
spec 15407 263 15408
subst 15393 15396 15394 15404 15409
subst 15393 15394 15200 15395 15410
= 14070 9192
= 531 1
= 1 9453
= 9453 1
+ 127 0
s 15416
= 9032 193
add0 127
law 15419
refl 15417
law 15421
subst 15418 15416 127 15420 15422
addS 127 0
law 15424
subst 15415 15417 427 15423 15425
refl 9451
law 15427
subst 15414 9451 427 15426 15428
subst 15413 9451 9439 9456 15429
refl 14039
law 15431
subst 15412 427 9439 15430 15432
subst 15390 15391 15200 15411 15433
refl 14040
law 15435
subst 15389 14039 15200 15434 15436
subst 15331 15371 15332 15388 15437
subst 15331 15332 15201 15370 15438
refl 15328
law 15440
subst 15330 14040 15201 15439 15441
= 15059 14076
spec 7328 1 7329
refl 15055
law 15445
subst 15443 8 13 15444 15446
subst 15199 15328 15202 15442 15447
subst 15199 15202 15094 15327 15448
refl 15056
law 15450
subst 15198 15055 15094 15449 15451
subst 15089 15095 15087 15197 15452
subst 15088 15056 15087 15453 15451
+ 15084 15209
+ 9924 127
+ 15098 15456
+ 17 15457
+ 15458 15212
= 15459 1
+ 8181 15083
+ 15080 15461
+ 1 15462
+ 5 15463
+ 691 15457
+ 15097 15465
+ 5 15466
+ 17 15467
= 15468 1
+ 5 15462
+ 1 15470
+ 17 15466
+ 5 15472
= 15473 8
= 15472 1
+ 5 15461
+ 15080 15476
+ 17 15465
+ 15097 15478
= 15479 15116
+ 17 8164
+ 691 25
= 15481 15482
+ 5 113
= 15150 15484
all 15485
spec 34 5 2658
spec 15486 8181 15487
spec 15483 15083 15488
refl 15477
law 15490
subst 15480 15476 15085 15489 15491
+ 17 15116
+ 15097 25
= 15493 15494
spec 15486 15080 15487
spec 15495 15461 15496
subst 15475 15477 15086 15492 15497
refl 15471
law 15499
subst 15474 15470 15086 15498 15500
spec 15486 1 15487
spec 32 15462 15502
subst 15469 15471 15087 15501 15503
+ 15083 15209
+ 5 15505
+ 15457 15212
+ 17 15507
= 15508 25
= 15507 1
+ 8181 15082
+ 15080 15511
+ 1 15512
+ 15081 15513
+ 691 15456
+ 15097 15515
+ 5 15516
+ 15098 15517
= 15518 1
+ 15081 15512
+ 1 15520
+ 15098 15516
+ 5 15522
= 15523 8
= 15522 1
+ 15081 15511
+ 15080 15526
+ 15098 15515
+ 15097 15528
= 15529 15116
+ 15098 8164
+ 15098 1
+ 691 15532
= 15531 15533
+ 15135 1
+ 5 15535
= 15138 15536
all 15537
spec 34 15081 2658
spec 15538 8181 15539
spec 15534 15082 15540
refl 15527
law 15542
subst 15530 15526 15461 15541 15543
+ 15098 15116
+ 15097 15532
= 15545 15546
spec 15538 15080 15539
spec 15547 15511 15548
subst 15525 15527 15462 15544 15549
refl 15521
law 15551
subst 15524 15520 15462 15550 15552
+ 15098 8
+ 5 15532
= 15554 15555
spec 15538 1 15539
spec 15556 15512 15557
subst 15519 15521 15463 15553 15558
+ 15082 15209
+ 15081 15560
+ 15456 15212
+ 15098 15562
= 15563 15532
= 15562 1
+ 8181 112
+ 15080 15566
+ 1 15567
+ 264 15568
+ 691 127
+ 15097 15570
+ 5 15571
+ 9924 15572
= 15573 1
+ 264 15567
+ 1 15575
+ 9924 15571
+ 5 15577
= 15578 8
= 15577 1
+ 264 15566
+ 15080 15581
+ 9924 15570
+ 15097 15583
= 15584 15116
+ 9924 8164
+ 691 15131
= 15586 15587
+ 11438 8
+ 11438 1
+ 5 15590
= 15589 15591
all 15592
spec 34 264 2658
spec 15593 8181 15594
spec 15588 112 15595
refl 15582
law 15597
subst 15585 15581 15511 15596 15598
+ 9924 15116
+ 15097 15131
= 15600 15601
spec 15593 15080 15594
spec 15602 15566 15603
subst 15580 15582 15512 15599 15604
refl 15576
law 15606
subst 15579 15575 15512 15605 15607
+ 9924 8
+ 5 15131
= 15609 15610
spec 15593 1 15594
spec 15611 15567 15612
subst 15574 15576 15513 15608 15613
+ 112 15209
+ 264 15615
+ 127 15212
+ 9924 15617
= 15618 15131
= 15617 1
+ 112 15208
+ 1 15621
+ 127 15211
+ 5 15623
= 15624 8
= 15623 1
+ 112 8181
+ 15080 15627
+ 127 691
+ 15097 15629
= 15630 15116
= 128 11003
spec 15 112 2658
spec 15632 8181 15633
refl 15628
law 15635
subst 15631 15627 15566 15634 15636
+ 127 15116
+ 15097 128
= 15638 15639
+ 263 8
+ 5 1866
= 15641 15642
all 15643
spec 34 112 2658
spec 15644 15080 15645
spec 15640 8181 15646
subst 15626 15628 15567 15637 15647
refl 15622
law 15649
subst 15625 15621 15567 15648 15650
spec 15644 1 15645
spec 9446 15208 15652
subst 15620 15622 15568 15651 15653
refl 15616
law 15655
subst 15619 15615 15568 15654 15656
+ 15456 1
+ 9924 128
= 15658 15659
+ 11438 5
+ 15661 1
= 15662 15589
all 15663
spec 23 264 2658
spec 15664 112 15665
spec 15660 15209 15666
subst 15565 15616 15569 15657 15667
subst 15565 15569 15513 15614 15668
refl 15561
law 15670
subst 15564 15560 15513 15669 15671
+ 15457 1
+ 15098 15658
= 15673 15674
spec 15140 15082 15141
spec 15675 15209 15676
subst 15510 15561 15514 15672 15677
subst 15510 15514 15463 15559 15678
refl 15506
law 15680
subst 15509 15505 15463 15679 15681
+ 15458 1
+ 17 15673
= 15683 15684
spec 15152 15083 15153
spec 15685 15209 15686
subst 15460 15506 15464 15682 15687
subst 15460 15464 15087 15504 15688
+ 15084 14823
+ 15458 15071
= 15691 15683
= 15071 1
* 15201 1
* 15205 5
= 15695 1
* 15200 1
+ 55 15697
* 15204 5
+ 229 15699
= 15700 1
+ 1 15697
+ 5 15699
= 15703 8
= 15699 1
* 15079 1
+ 15706 7543
* 15096 5
+ 15708 7743
= 15709 1
+ 15080 7543
+ 15097 7743
= 15712 15116
* 402 1
= 15714 9192
spec 66 263 2658
spec 15715 1 15716
refl 15711
law 15718
subst 15713 7543 8181 15717 15719
+ 1 7743
= 15709 15721
= 15708 1
* 127 8181
* 263 691
= 15725 1
* 3089 263
* 264 1
* 5 7543
= 15728 15729
spec 85 127 9324
spec 15730 263 15731
* 3088 263
* 3128 402
= 15734 9192
= 7543 8181
spec 66 127 2658
spec 15736 1 15737
refl 15733
law 15739
subst 15735 3088 3089 15738 15740
= 1 15734
* 7743 1
* 402 59
= 15743 15744
all 15745
spec 86 127 2658
spec 15746 1 15747
spec 9338 263 15748
subst 15742 15733 15724 15749 15740
subst 15726 15733 15727 15741 15750
subst 15726 15727 15080 15732 15751
* 127 7543
* 263 7743
= 15754 7543
refl 15753
law 15756
subst 15755 7543 8181 15717 15757
* 15096 1
* 263 15714
= 15759 15760
spec 15746 263 15747
spec 15761 1 15762
subst 15723 15753 15724 15758 15763
subst 15723 15724 15080 15752 15764
refl 15707
law 15766
subst 15722 15706 15080 15765 15767
subst 15710 15711 15208 15720 15768
* 15204 1
+ 15759 15714
= 15770 15771
* 15362 1
* 15134 1
+ 15774 59
= 15773 15775
all 15776
spec 80 15079 2658
spec 15777 263 15778
spec 15772 1 15779
subst 15705 15707 15208 15769 15780
refl 15702
law 15782
subst 15704 15697 15208 15781 15783
+ 1 15699
= 15700 15785
spec 56 1 2658
refl 15698
law 15788
subst 15786 55 1 15787 15789
subst 15701 15702 15209 15784 15790
* 15205 1
+ 55 15770
= 15792 15793
spec 5618 15200 5619
spec 15794 1 15795
subst 15696 15698 15209 15791 15796
= 15071 64
subst 15798 14040 15201 15439 15074
subst 15693 15694 15209 15797 15799
refl 15690
law 15801
subst 15692 14823 15209 15800 15802
+ 1 15071
= 15077 15804
= 15068 1
= 15068 11003
= 15067 1
= 15067 70
refl 15062
law 15810
subst 15809 14040 15201 15439 15811
subst 15808 15235 15091 15279 15812
refl 15063
law 15814
subst 15807 15062 15091 15813 15815
subst 15806 15119 15084 15156 15816
+ 15063 14823
refl 15818
law 15819
subst 15805 15063 15084 15817 15820
subst 15078 15690 15455 15803 15821
subst 15078 15455 15087 15689 15822
subst 15078 15087 15056 15454 15823
subst 15070 14823 17 15076 15824
subst 15061 15063 402 15066 15825
mp 15057 15058 15826
intro 15827
mp 15054 2658 15828
intro 15829
gen 15830
mp 15048 2658 15831
intro 15832
dne 15833
mp 15045 2658 15834
intro 15835
gen 15836
mp 667 15040 15837
intro 15838
dne 15839
mp 1041 15034 15840
intro 15841
intro 15842
intro 15843
gen 15844
gen 15845
gen 15846
gen 15847
gen 15848
mp 1051 15027 15849
intro 15850
* 429 1430
+ 112 15852
= 15853 1
* 1 362
* 1 2665
* 112 112
* 17 15857
* 1 15858
+ 17 2665
+ 5 15860
+ 15859 15861
+ 15856 15862
+ 15855 15863
+ 64 15864
* 5 1430
+ 15866 112
* 15867 427
+ 15868 17
= 1 15869
= 15869 1
+ 15859 15860
+ 15856 15872
+ 15855 15873
+ 64 15874
+ 15875 5
* 5 12386
* 5 2666
* 127 127
* 112 15879
* 5 15880
+ 112 2666
+ 15881 15882
+ 15878 15883
+ 15877 15884
+ 1307 15885
+ 15886 17
= 15887 1
+ 15874 5
+ 64 15889
+ 15885 17
+ 1307 15891
= 15892 7198
= 15891 1
+ 15873 5
+ 15855 15895
+ 15884 17
+ 15877 15897
+ 15877 1
= 15898 15899
= 15897 1
+ 15872 5
+ 15856 15902
+ 15883 17
+ 15878 15904
+ 15878 1
= 15905 15906
= 15904 1
+ 15860 5
+ 15859 15909
+ 15882 17
+ 15881 15911
+ 15881 1
= 15912 15913
= 15911 1
+ 5 2665
+ 17 15916
+ 112 25
+ 17 113
= 15918 15919
spec 9447 5 9448
spec 15920 2665 15921
+ 2665 5
+ 17 15923
+ 2666 17
+ 112 15925
= 15926 113
+ 2666 1
+ 1 2666
= 15928 15929
spec 15 2665 2658
spec 15930 5 15931
refl 15924
law 15933
subst 15927 15923 15916 15932 15934
+ 15882 1
+ 112 15928
= 15936 15937
spec 9465 2665 9466
spec 15938 5 15939
subst 15915 15924 15917 15935 15940
subst 15915 15917 15861 15922 15941
refl 15910
law 15943
subst 15914 15909 15861 15942 15944
+ 15883 1
+ 15881 15936
= 15946 15947
* 263 263
* 127 15949
* 17 15950
+ 15951 5
+ 15952 1
+ 15951 8
= 15953 15954
all 15955
spec 23 15859 2658
spec 15956 15860 15957
spec 15948 5 15958
subst 15908 15910 15862 15945 15959
refl 15903
law 15961
subst 15907 15902 15862 15960 15962
+ 15884 1
+ 15878 15946
= 15964 15965
* 17 15079
+ 15967 5
+ 15968 1
+ 15967 8
= 15969 15970
all 15971
spec 23 15856 2658
spec 15972 15872 15973
spec 15966 5 15974
subst 15901 15903 15863 15963 15975
refl 15896
law 15977
subst 15900 15895 15863 15976 15978
+ 15885 1
+ 15877 15964
= 15980 15981
* 17 1219
+ 15983 5
+ 15984 1
+ 15983 8
= 15985 15986
all 15987
spec 23 15855 2658
spec 15988 15873 15989
spec 15982 5 15990
subst 15894 15896 15864 15979 15991
refl 15890
law 15993
subst 15893 15889 15864 15992 15994
+ 15886 1
+ 1307 15980
= 15996 15997
+ 15923 1
+ 2665 8
= 15999 16000
all 16001
spec 23 64 2658
spec 16002 15874 16003
spec 15998 5 16004
subst 15888 15890 15865 15995 16005
= 15869 42
= 15868 1
+ 15856 17
+ 64 16009
* 16010 9388
+ 15878 112
+ 1307 16012
* 16013 9439
= 16014 1
+ 64 15855
+ 16016 15873
+ 1307 15877
+ 16018 1
+ 1307 15899
= 16019 16020
spec 16002 15855 16003
spec 16021 15873 16022
* 64 9388
* 16009 9388
+ 16024 16025
* 1307 9439
* 16012 9439
+ 16027 16028
= 16029 1
+ 16016 16025
+ 16018 16028
= 16032 16019
= 16028 1
+ 15856 15859
+ 16035 15860
+ 15878 15881
+ 16037 1
+ 15878 15913
= 16038 16039
spec 15972 15859 15973
spec 16040 15860 16041
* 15856 9388
* 17 9388
+ 16043 16044
* 15878 9439
* 112 9439
+ 16046 16047
= 16048 1
+ 16035 16044
+ 16037 16047
= 16051 16038
= 16047 1
+ 5541 2665
+ 5543 2666
= 16055 15929
refl 16054
law 16057
subst 16056 5541 17 5549 16058
spec 5561 112 5567
subst 16053 16054 15860 16059 16060
refl 16050
law 16062
subst 16052 16044 15860 16061 16063
+ 1 16047
= 16048 16065
= 16046 1
* 15856 51
* 15856 112
+ 16068 16069
* 15878 51
* 15878 127
+ 16071 16072
= 16073 1
+ 15856 16069
+ 15878 16072
= 16076 15906
= 16072 1
* 2665 112
* 1 16079
* 2666 127
* 5 16081
= 16082 59
* 2666 1
* 112 3088
= 16084 16085
all 9335
spec 86 17 2658
spec 16087 112 16088
spec 16086 112 16089
refl 16080
law 16091
subst 16083 16079 15858 16090 16092
* 15878 1
* 5 16084
= 16094 16095
spec 85 2665 9324
spec 16096 112 16097
subst 16078 16080 15859 16093 16098
refl 16075
law 16100
subst 16077 16069 15859 16099 16101
+ 1 16072
= 16073 16103
spec 53 15856 2658
refl 16070
law 16106
subst 16104 16068 15856 16105 16107
subst 16074 16075 16035 16102 16108
* 15878 311
+ 16071 16094
= 16110 16111
* 15967 8
* 15967 5
* 15967 1
+ 16114 16115
= 16113 16116
all 16117
spec 74 15856 2658
spec 16118 51 16119
spec 16112 112 16120
subst 16067 16070 16035 16109 16121
refl 16045
law 16123
subst 16066 16043 16035 16122 16124
subst 16049 16050 16036 16064 16125
* 16012 1
+ 16094 882
= 16127 16128
* 15968 1
+ 16115 59
= 16130 16131
all 16132
spec 80 15856 2658
spec 16133 17 16134
spec 16129 9388 16135
subst 16034 16045 16036 16126 16136
subst 16034 16036 15873 16042 16137
refl 16031
law 16139
subst 16033 16025 15873 16138 16140
+ 1 16028
= 16029 16142
= 16027 1
* 64 51
* 64 112
+ 16145 16146
* 1307 51
* 1307 127
+ 16148 16149
= 16150 1
+ 64 16146
+ 1307 16149
= 16153 7198
* 1307 1
* 5 70
= 16155 16156
spec 85 5 9324
spec 16157 112 16158
refl 16152
law 16160
subst 16154 16146 15855 16159 16161
+ 1 16149
= 16150 16163
spec 53 64 2658
refl 16147
law 16166
subst 16164 16145 64 16165 16167
subst 16151 16152 16016 16162 16168
* 1307 311
+ 16148 16155
= 16170 16171
* 2665 8
* 2665 5
* 2665 1
+ 16174 16175
= 16173 16176
all 16177
spec 74 64 2658
spec 16178 51 16179
spec 16172 112 16180
subst 16144 16147 16016 16169 16181
refl 16026
law 16183
subst 16143 16024 16016 16182 16184
subst 16030 16031 16017 16141 16185
* 16013 1
+ 16155 16127
= 16187 16188
* 15923 1
+ 16175 59
= 16190 16191
all 16192
spec 80 64 2658
spec 16193 16009 16194
spec 16189 9388 16195
subst 16015 16026 16017 16186 16196
subst 16015 16017 15875 16023 16197
* 16010 336
* 16013 427
= 16200 16187
spec 15632 51 15633
= 1 9451
= 9451 1
= 15417 193
add0 112
law 16206
refl 9418
law 16208
subst 16205 9139 112 16207 16209
addS 112 0
law 16211
subst 16204 9418 336 16210 16212
refl 9415
law 16214
subst 16203 9415 336 16213 16215
subst 7181 9415 9388 16202 16216
refl 16199
law 16218
subst 16201 336 9388 16217 16219
* 1 427
= 15868 16221
= 15867 1
+ 64 15856
+ 16224 17
+ 1307 15878
+ 16226 1
+ 1307 15906
= 16227 16228
spec 16002 15856 16003
spec 16229 17 16230
= 15867 7305
= 15866 1
* 1 15916
* 5 25
+ 1307 59
= 16235 16236
spec 73 5 15297
spec 16237 2665 16238
= 15866 59
= 1430 1
= 1430 42
refl 1020
law 16243
subst 16242 934 2665 3092 16244
subst 16241 15923 15916 15932 16245
refl 1023
law 16247
subst 16240 1020 15916 16246 16248
subst 16233 16234 16224 16239 16249
refl 1024
law 16251
subst 16232 1023 16224 16250 16252
subst 16223 16225 16010 16231 16253
refl 1025
law 16255
subst 16222 1024 16010 16254 16256
subst 16008 16199 16011 16220 16257
subst 16008 16011 15875 16198 16258
refl 1026
law 16260
subst 16007 1025 15875 16259 16261
subst 15871 15876 15865 16006 16262
subst 15870 1026 15865 16263 16261
+ 15859 15916
+ 15856 16265
+ 15855 16266
+ 64 16267
+ 17 16268
+ 17 2666
+ 15881 16270
+ 15878 16271
+ 15877 16272
+ 1307 16273
+ 112 16274
= 16275 1
+ 17 16267
+ 64 16277
+ 112 16273
+ 1307 16279
= 16280 7198
= 16279 1
+ 17 16266
+ 15855 16283
+ 112 16272
+ 15877 16285
= 16286 15899
= 16285 1
+ 17 16265
+ 15856 16289
+ 112 16271
+ 15878 16291
= 16292 15906
= 16291 1
+ 15859 15917
+ 112 16270
+ 15881 16296
= 16297 15913
refl 16295
law 16299
subst 16298 15917 15861 15922 16300
+ 112 15913
+ 15881 113
= 16302 16303
spec 9447 15859 9448
spec 16304 15916 16305
subst 16294 16295 15862 16301 16306
refl 16290
law 16308
subst 16293 16289 15862 16307 16309
+ 112 15906
+ 15878 113
= 16311 16312
spec 9447 15856 9448
spec 16313 16265 16314
subst 16288 16290 15863 16310 16315
refl 16284
law 16317
subst 16287 16283 15863 16316 16318
+ 112 15899
+ 15877 113
= 16320 16321
spec 9447 15855 9448
spec 16322 16266 16323
subst 16282 16284 15864 16319 16324
refl 16278
law 16326
subst 16281 16277 15864 16325 16327
+ 112 7198
+ 1307 113
= 16329 16330
spec 9447 64 9448
spec 16331 16267 16332
subst 16276 16278 15865 16328 16333
= 15853 113
= 15852 1
+ 1 798
+ 51 16337
* 16338 15916
+ 5 459
+ 51 16340
* 16341 16270
= 16342 1
+ 15855 16035
+ 64 16344
+ 15916 16345
+ 15877 16037
+ 1307 16347
+ 16270 16348
= 16349 1
+ 15859 2665
+ 15856 16351
+ 15855 16352
+ 64 16353
+ 5 16354
+ 15881 2666
+ 15878 16356
+ 15877 16357
+ 1307 16358
+ 17 16359
= 16360 1
+ 5 16353
+ 64 16362
+ 17 16358
+ 1307 16364
= 16365 7198
= 16364 1
+ 5 16352
+ 15855 16368
+ 17 16357
+ 15877 16370
= 16371 15899
= 16370 1
+ 5 16351
+ 15856 16374
+ 17 16356
+ 15878 16376
= 16377 15906
+ 17 15913
+ 15881 25
= 16379 16380
spec 15486 15859 15487
spec 16381 2665 16382
refl 16375
law 16384
subst 16378 16374 16265 16383 16385
+ 17 15906
+ 15878 25
= 16387 16388
spec 15486 15856 15487
spec 16389 16351 16390
subst 16373 16375 16266 16386 16391
refl 16369
law 16393
subst 16372 16368 16266 16392 16394
+ 17 15899
+ 15877 25
= 16396 16397
spec 15486 15855 15487
spec 16398 16352 16399
subst 16367 16369 16267 16395 16400
refl 16363
law 16402
subst 16366 16362 16267 16401 16403
+ 17 7198
+ 1307 25
= 16405 16406
spec 15486 64 15487
spec 16407 16353 16408
subst 16361 16363 16268 16404 16409
+ 2665 16345
+ 5 16411
+ 2666 16348
+ 17 16413
= 16414 25
= 16413 1
+ 2665 16344
+ 64 16417
+ 2666 16347
+ 1307 16419
= 16420 7198
= 16419 1
+ 2665 16035
+ 15855 16423
+ 2666 16037
+ 15877 16425
= 16426 15899
= 16425 1
+ 2665 15859
+ 15856 16429
+ 2666 15881
+ 15878 16431
= 16432 15906
spec 15930 15859 15931
refl 16430
law 16435
subst 16433 16429 16351 16434 16436
+ 2666 15906
+ 15878 15928
= 16438 16439
+ 15079 8
+ 15079 1
+ 5 16442
= 16441 16443
all 16444
spec 34 2665 2658
spec 16445 15856 16446
spec 16440 15859 16447
subst 16428 16430 16352 16437 16448
refl 16424
law 16450
subst 16427 16423 16352 16449 16451
+ 2666 15899
+ 15877 15928
= 16453 16454
spec 16445 15855 16446
spec 16455 16035 16456
subst 16422 16424 16353 16452 16457
refl 16418
law 16459
subst 16421 16417 16353 16458 16460
+ 2666 7198
+ 1307 15928
= 16462 16463
spec 16445 64 16446
spec 16464 16344 16465
subst 16416 16418 16354 16461 16466
refl 16412
law 16468
subst 16415 16411 16354 16467 16469
+ 16270 1
+ 17 15928
= 16471 16472
spec 15152 2665 15153
spec 16473 16345 16474
subst 16350 16412 16355 16470 16475
subst 16350 16355 16268 16410 16476
* 51 15916
* 16337 15916
+ 16478 16479
* 51 16270
* 16340 16270
+ 16481 16482
= 16483 1
+ 15916 16479
+ 16270 16482
= 16486 16471
= 16482 1
+ 15855 15859
+ 16224 16489
+ 15877 15881
+ 16226 16491
= 16492 1
+ 15856 16489
+ 64 16494
+ 15878 16491
+ 1307 16496
= 16497 7198
+ 15878 15899
+ 15877 15906
= 16499 16500
+ 15967 1
+ 5 16502
= 15970 16503
all 16504
spec 34 15856 2658
spec 16505 15855 16506
spec 16501 15859 16507
refl 16495
law 16509
subst 16498 16494 16344 16508 16510
spec 16229 16489 16230
subst 16493 16495 16345 16511 16512
* 798 15916
+ 16234 16514
* 5 16270
* 459 16270
+ 16516 16517
= 16518 1
+ 16224 16514
+ 16226 16517
= 16521 16227
= 16517 1
* 798 5
* 798 2665
+ 16524 16525
* 459 17
* 459 2666
+ 16527 16528
= 16529 1
+ 15855 16525
+ 15877 16528
= 16532 15899
= 16528 1
* 112 2665
* 1 16535
* 127 2666
* 5 16537
= 16538 59
= 16537 1
* 934 112
* 1429 127
= 16542 3089
refl 16541
law 16544
subst 16543 934 2665 3092 16545
= 1 16542
* 1429 1
* 127 882
= 16548 16549
spec 9339 17 9340
spec 16550 112 16551
subst 16547 16541 16535 16552 16545
subst 16540 16541 16079 16546 16553
subst 16540 16079 15858 16090 16554
refl 16536
law 16556
subst 16539 16535 15858 16555 16557
spec 9323 2665 9325
subst 16534 16536 15859 16558 16559
refl 16531
law 16561
subst 16533 16525 15859 16560 16562
+ 1 16528
= 16529 16564
= 16527 1
* 1 148
* 5 146
= 16568 59
spec 3090 5 3091
refl 16567
law 16571
subst 16569 148 362 16570 16572
spec 9323 5 9325
subst 16566 16567 15855 16573 16574
refl 16526
law 16576
subst 16565 16524 15855 16575 16577
subst 16530 16531 16489 16563 16578
* 459 25
+ 16527 9321
= 16580 16581
* 11957 8
* 11957 5
* 11957 1
+ 16584 16585
= 16583 16586
all 16587
spec 74 798 2658
spec 16588 5 16589
spec 16582 2665 16590
subst 16523 16526 16489 16579 16591
refl 16520
law 16593
subst 16522 16514 16489 16592 16594
+ 1 16517
= 16518 16596
refl 16515
law 16598
subst 16597 16234 16224 16239 16599
subst 16519 16520 16490 16595 16600
* 16340 1
+ 59 9321
= 16602 16603
spec 79 798 15323
spec 16604 15916 16605
subst 16488 16515 16490 16601 16606
subst 16488 16490 16345 16513 16607
refl 16485
law 16609
subst 16487 16479 16345 16608 16610
+ 1 16482
= 16483 16612
= 16481 1
* 51 2665
+ 229 16615
* 51 2666
+ 2256 16617
= 16618 1
+ 5 16615
+ 17 16617
= 16621 25
spec 56 2665 2658
refl 16620
law 16624
subst 16622 16615 2665 16623 16625
+ 1 16617
= 16618 16627
spec 56 5 2658
refl 16616
law 16630
subst 16628 229 5 16629 16631
subst 16619 16620 15916 16626 16632
* 51 25
+ 2256 55
= 16634 16635
* 51 8
+ 229 55
= 16637 16638
all 16639
spec 74 51 2658
spec 16640 5 16641
spec 16636 2665 16642
subst 16614 16616 15916 16633 16643
refl 16480
law 16645
subst 16613 16478 15916 16644 16646
subst 16484 16485 16346 16611 16647
* 16341 1
+ 55 16602
= 16649 16650
spec 5618 16337 5619
spec 16651 15916 16652
subst 16343 16480 16346 16648 16653
subst 16343 16346 16268 16477 16654
* 16338 1020
* 16341 1430
= 16657 16649
refl 16656
law 16659
subst 16658 1020 15916 16246 16660
* 1 1430
= 15852 16662
= 429 1
+ 16337 51
+ 16340 51
= 16666 1
+ 51 798
+ 1 16668
+ 5 311
+ 51 8
= 16670 16671
spec 34 1 2658
spec 33 51 16673
spec 16672 798 16674
+ 798 51
+ 1 16676
+ 459 51
+ 5 16678
= 16679 8
+ 1 459
= 11952 16681
spec 15 798 2658
spec 16682 51 16683
refl 16677
law 16685
subst 16680 16676 16668 16684 16686
+ 16340 1
+ 5 11952
= 16688 16689
spec 22 798 15194
spec 16690 51 16691
subst 16667 16677 16669 16687 16692
subst 16667 16669 16338 16675 16693
s 16337
= 1 16666
+ 16337 0
s 16697
+ 16340 0
s 16699
= 16700 193
add0 16337
law 16702
refl 16698
law 16704
subst 16701 16697 16337 16703 16705
addS 16337 0
law 16707
subst 16667 16698 16695 16706 16708
refl 16665
law 16710
subst 16696 16665 16695 16709 16711
= 429 193
= 428 1
* 9388 1
* 9439 5
= 16716 1
+ 55 882
+ 229 1439
= 16719 1
+ 1 882
+ 5 1439
= 16722 8
refl 16721
law 16724
subst 16723 882 798 9328 16725
+ 1 1439
= 16719 16727
refl 16718
law 16729
subst 16728 55 1 15787 16730
subst 16720 16721 16337 16726 16731
* 9439 1
+ 55 3088
= 16733 16734
spec 5618 112 5619
spec 16735 1 16736
subst 16717 16718 16337 16732 16737
= 428 64
refl 616
law 16740
subst 16739 336 9388 16217 16741
subst 16714 16715 16337 16738 16742
refl 1019
law 16744
subst 16713 616 16337 16743 16745
subst 16664 16695 16665 16712 16746
subst 16664 16665 16338 16694 16747
refl 1021
law 16749
subst 16663 1019 16338 16748 16750
subst 16336 16656 16339 16661 16751
subst 16336 16339 16268 16655 16752
refl 1022
law 16754
subst 16335 1021 16268 16753 16755
subst 15854 16269 15865 16334 16756
subst 15854 15865 1026 16264 16757
gen 16758
gen 16759
gen 16760
gen 16761
mp 1031 15851 16762
intro 16763
imp 1000 14622
all 16765
imp 16766 89
all 16767
imp 16768 89
imp 204 16769
all 16770
spec 16770 1 2658
spec 92 1 2658
mp 92 16772 16773
intro 16774
imp 628 14622
all 16776
imp 16777 89
all 16778
imp 16779 89
imp 219 16780
imp 16770 16781
all 16782
= 7 0
imp 16784 89
all 16785
imp 16786 89
imp 16787 1009
all 16788
imp 16789 89
all 16790
imp 16791 89
imp 97 16792
ind 16770
s 10897
* 16795 1
* 249 0
s 16797
= 16796 16798
imp 16799 89
all 16800
imp 16801 89
imp 16787 16802
all 16803
spec 16790 0 2658
spec 181 1 2658
imp 97 186
imp 247 16807
imp 108 2307
imp 1945 16809
all 16810
spec 125 193 2658
spec 16811 0 16812
spec 16808 1 16813
mp 16787 16814 2658
mp 97 16815 6701
mp 180 16806 16816
intro 16817
dne 16818
intro 16819
gen 16820
mp 16804 16805 16821
intro 16822
intro 16823
mp 16793 16794 16824
spec 14564 5 14565
mp 102 16826 14567
mp 219 16827 2658
mp 204 2658 16828
* 14071 17
s 16830
= 14632 16831
imp 16832 89
all 16833
imp 16834 89
imp 11312 16835
all 16836
imp 16837 89
all 16838
imp 16839 89
* 961 5
= 16841 14824
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
* 1071 5
= 16848 14836
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 1360 16855
imp 3100 16856
imp 14069 16857
imp 1852 16858
imp 5703 14115
imp 315 16860
all 16861
* 1148 5
s 14862
= 16863 16864
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
imp 219 16871
imp 6347 16872
imp 16862 16873
imp 5730 16874
all 16875
= 59 407
imp 16877 89
all 16878
imp 16879 89
imp 562 16880
imp 315 16881
all 16882
* 1180 5
* 13349 1
s 16885
= 16884 16886
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 219 16893
imp 956 16894
imp 16883 16895
imp 2168 16896
all 16897
all 16898
spec 977 112 2658
spec 16899 17 16900
spec 16876 17 16901
spec 16859 5 16902
mp 945 16903 2658
mp 952 16904 2658
mp 6986 16905 7013
mp 1201 16906 2658
* 14967 17
s 16908
= 14995 16909
imp 16910 89
all 16911
imp 16912 89
imp 11327 16913
all 16914
imp 16915 89
all 16916
imp 16917 89
= 7 748
imp 16919 89
all 16920
imp 16921 89
* 14315 1
* 14346 17
s 16924
= 16923 16925
imp 16926 89
all 16927
imp 16928 89
imp 16922 16929
all 16930
imp 16931 89
all 16932
imp 16933 89
* 127 16909
+ 16935 17
* 14967 16936
s 16937
= 14995 16938
imp 16939 89
all 16940
imp 16941 89
imp 11327 16942
all 16943
* 17 14824
+ 16945 1
spec 16932 16946 2658
* 1180 1
= 16948 5
imp 16949 89
all 16950
imp 16951 89
s 15071
* 14686 16953
* 112 16953
+ 16955 5
* 14071 16956
s 16957
= 1 16938
* 14967 1
s 16960
* 127 16961
+ 16962 1
* 14967 16963
s 16964
* 14969 16961
= 16965 16966
* 14346 1
s 16968
* 5 16969
+ 16970 1
* 14346 16971
s 16972
* 14346 5
s 16974
* 16975 16969
= 16973 16976
all 16977
spec 988 14071 2658
spec 16978 112 16979
spec 16967 5 16980
refl 16958
law 16982
subst 16959 16958 16954 16981 16983
imp 3451 89
* 14969 16909
= 14995 16986
imp 16987 89
all 16988
imp 16989 89
* 14346 263
s 16991
= 16948 16992
imp 16993 89
all 16994
imp 16995 89
* 16992 5
= 16948 16997
imp 16998 89
all 16999
imp 17000 89
imp 16996 17001
= 14919 17
imp 17003 89
all 17004
imp 17005 89
= 14919 69
imp 17007 89
all 17008
imp 17009 89
imp 17006 17010
all 17011
* 193 402
s 17013
spec 893 17014 2658
spec 17012 14686 17015
spec 17002 16953 17016
= 16923 16992
imp 17018 89
all 17019
imp 17020 89
imp 5969 17021
spec 17022 1 2658
spec 210 1 2658
spec 209 127 17024
spec 896 1 2658
spec 895 127 17026
mp 11327 17027 2658
mp 1920 17025 17028
mp 16985 17029 2658
mp 1438 17023 17030
mp 14999 17017 17031
mp 16990 2658 17032
intro 17033
* 14346 112
s 17035
* 16992 17036
= 16923 17037
imp 17038 89
all 17039
imp 17040 89
subst 1688 1 127 2658 5390
* 748 407
s 17043
* 17044 1
= 17045 5
imp 17046 89
all 17047
imp 17048 89
* 16953 14686
= 1 16986
* 14969 1
* 1 14969
= 17052 17053
spec 66 14686 2658
spec 17054 16953 17055
refl 16954
law 17057
subst 17051 16954 17050 17056 17058
* 13319 1
= 17060 16909
imp 17061 89
all 17062
imp 17063 89
= 17045 17036
imp 17065 89
all 17066
imp 17067 89
* 17036 5
= 17045 17069
imp 17070 89
all 17071
imp 17072 89
imp 17068 17073
* 2827 511
s 17075
* 17076 1
= 17077 17
imp 17078 89
all 17079
imp 17080 89
= 17077 69
imp 17082 89
all 17083
imp 17084 89
imp 17081 17085
all 17086
spec 893 13290 2658
spec 17087 16953 17088
spec 17074 14686 17089
* 13290 17
= 17091 16953
spec 17062 17 2658
mp 17092 17093 2658
intro 17094
mp 17064 17090 17095
subst 17049 17050 16954 17059 17096
subst 17041 127 1 17042 17097
mp 16990 2658 17098
intro 17099
mp 16985 17034 17100
intro 17101
dne 17102
subst 16952 16954 16958 16984 17103
intro 17104
gen 17105
mp 16944 16947 17106
intro 17107
mp 16934 2658 17108
intro 17109
gen 17110
mp 16844 2658 17111
intro 17112
dne 17113
mp 16918 2658 17114
intro 17115
gen 17116
mp 16847 16907 17117
intro 17118
dne 17119
mp 16840 2658 17120
intro 17121
gen 17122
mp 16768 16829 17123
intro 17124
dne 17125
intro 17126
intro 17127
gen 17128
mp 16783 16825 17129
mp 16771 16775 17130
intro 17131
intro 17132
gen 17133
gen 17134
mp 1018 16764 17135
intro 17136
s 148
* 17 17138
+ 17139 5
* 112 17140
s 17141
= 17142 1
* 17 17
* 5 17144
* 1 17145
+ 7655 1307
+ 17146 17147
+ 51 17148
s 934
* 17150 17138
= 1 17151
= 17151 1
+ 51 1307
+ 51 7655
* 17154 17155
+ 51 2665
+ 51 362
* 17157 17158
= 17159 1
+ 17146 1307
+ 17155 17161
* 5 15858
+ 17163 2665
+ 17158 17164
= 17165 1
+ 7655 17161
+ 51 17167
+ 362 17164
+ 51 17169
= 17170 311
+ 17163 1
+ 362 17172
+ 362 1
+ 17163 17174
= 17173 17175
+ 12386 8
+ 12386 1
+ 5 17178
= 17177 17179
all 17180
spec 34 7655 2658
spec 17181 17146 17182
spec 17176 1307 17183
refl 17168
law 17185
subst 17171 17167 17148 17184 17186
+ 17158 1
+ 51 17174
= 17188 17189
+ 5614 1
= 17191 16671
all 17192
spec 23 51 2658
spec 17193 7655 17194
spec 17190 17161 17195
subst 17166 17168 17149 17187 17196
* 51 17155
* 1307 17155
+ 17198 17199
* 51 17158
* 2665 17158
+ 17201 17202
= 17203 1
+ 17155 17199
+ 17158 17202
= 17206 17188
= 17202 1
+ 1307 17146
spec 7201 17146 7202
* 1307 7655
+ 16148 17211
* 2665 51
* 2665 362
+ 17213 17214
= 17215 1
+ 1307 17211
+ 2665 17214
= 17218 7199
= 17214 1
* 1 17144
* 5 17221
* 5 15857
* 17 17223
= 17224 1
* 64 17144
spec 16157 17144 16158
* 59 17144
* 69 15857
* 1 15857
= 17229 17230
= 70 7655
spec 66 5 2658
spec 17232 1 17233
refl 17228
law 17235
subst 17231 59 64 17234 17236
= 1 17229
* 148 1
* 112 59
= 17239 17240
all 17241
spec 86 5 2658
spec 17242 1 17243
spec 84 17144 17244
subst 17238 17228 17222 17245 17236
subst 17225 17228 17226 17237 17246
subst 17225 17226 17146 17227 17247
* 17 7655
* 5 17249
* 112 362
* 17 17251
= 17252 70
= 17251 1
* 7655 17
* 362 1
* 5 882
= 17256 17257
spec 85 17 9324
spec 17258 17 17259
* 70 17
* 148 112
= 17262 798
spec 7191 1 7192
refl 17261
law 17265
subst 17263 70 7655 17264 17266
= 1 17262
spec 16087 1 16088
spec 17241 17 17269
subst 17268 17261 17249 17270 17266
subst 17254 17261 17255 17267 17271
subst 17254 17255 17221 17260 17272
refl 17250
law 17274
subst 17253 17249 17221 17273 17275
* 17 882
= 16175 17277
spec 17242 17 17243
spec 17278 7655 17279
subst 17220 17250 17222 17276 17280
subst 17220 17222 17146 17248 17281
refl 17217
law 17283
subst 17219 17211 17146 17282 17284
+ 1 17214
= 17215 17286
spec 53 1307 2658
refl 17212
law 17289
subst 17287 16148 1307 17288 17290
subst 17216 17217 17209 17285 17291
* 2665 311
+ 17213 16175
= 17293 17294
* 2666 8
* 2666 5
+ 17297 16084
= 17296 17298
all 17299
spec 74 1307 2658
spec 17300 51 17301
spec 17295 7655 17302
subst 17208 17212 17209 17292 17303
subst 17208 17209 17161 17210 17304
refl 17205
law 17306
subst 17207 17199 17161 17305 17307
+ 1 17202
= 17203 17309
= 17201 1
* 51 51
* 51 7655
+ 17312 17313
* 51 362
+ 17312 17315
= 17316 1
+ 51 17313
+ 51 17315
= 17319 311
spec 56 7655 2658
refl 17318
law 17322
subst 17320 17313 7655 17321 17323
+ 1 17315
= 17316 17325
spec 56 51 2658
refl 17314
law 17328
subst 17326 17312 51 17327 17329
subst 17317 17318 17155 17324 17330
* 51 311
+ 17312 55
= 17332 17333
spec 16640 51 16641
spec 17334 7655 17335
subst 17311 17314 17155 17331 17336
refl 17200
law 17338
subst 17310 17198 17155 17337 17339
subst 17204 17205 17162 17308 17340
* 17157 1
+ 55 16175
= 17342 17343
spec 5618 1307 5619
spec 17344 17155 17345
subst 17160 17200 17162 17341 17346
subst 17160 17162 17149 17197 17347
* 17154 979
* 17157 17138
= 17350 17342
= 17138 1
+ 7655 51
+ 1 362
= 17174 17354
spec 15 7655 2658
spec 17355 51 17356
s 7655
+ 362 51
= 1 17359
= 17359 1
+ 7655 0
s 17362
+ 362 0
s 17364
= 17365 193
add0 7655
law 17367
refl 17363
law 17369
subst 17366 17362 7655 17368 17370
addS 7655 0
law 17372
subst 17361 17363 17358 17371 17373
refl 17353
law 17375
subst 17360 17353 17358 17374 17376
= 17138 193
refl 979
law 17379
subst 17378 70 7655 17264 17380
subst 17352 17358 17353 17377 17381
subst 17352 17353 17155 17357 17382
refl 17349
law 17384
subst 17351 979 17155 17383 17385
* 1 17138
= 17151 17387
= 17150 1
+ 1307 51
spec 7201 51 7202
s 1307
+ 2665 51
= 1 17393
= 17393 1
+ 1307 0
s 17396
+ 2665 0
s 17398
= 17399 193
add0 1307
law 17401
refl 17397
law 17403
subst 17400 17396 1307 17402 17404
addS 1307 0
law 17406
subst 17395 17397 17392 17405 17407
refl 17390
law 17409
subst 17394 17390 17392 17408 17410
= 17150 193
refl 984
law 17413
subst 17412 69 1307 7193 17414
subst 17389 17392 17390 17411 17415
subst 17389 17390 17154 17391 17416
refl 985
law 17418
subst 17388 984 17154 17417 17419
subst 17153 17349 17156 17386 17420
subst 17153 17156 17149 17348 17421
subst 17152 985 17149 17422 17419
+ 17148 51
+ 362 2665
+ 17163 17425
+ 17426 51
= 17427 1
+ 51 17147
+ 17146 17429
+ 17163 311
+ 51 17172
= 17431 17432
* 17 15880
+ 17434 8
+ 17434 1
+ 5 17436
= 17435 17437
all 17438
spec 34 17146 2658
spec 17439 51 17440
spec 17433 17147 17441
+ 17147 51
+ 17146 17443
+ 17425 51
+ 17163 17445
= 17446 17172
= 17445 1
+ 7655 17154
+ 362 311
= 17450 17189
spec 17181 51 17182
spec 17451 1307 17452
+ 7655 17390
+ 362 17393
= 17455 17174
refl 17454
law 17457
subst 17456 17390 17154 17391 17458
+ 17425 1
+ 362 7199
= 17460 17461
+ 12386 5
+ 17463 1
= 17464 17177
all 17465
spec 23 7655 2658
spec 17466 1307 17467
spec 17462 51 17468
subst 17448 17454 17449 17459 17469
subst 17448 17449 17429 17453 17470
refl 17444
law 17472
subst 17447 17443 17429 17471 17473
+ 17426 1
+ 17163 17460
= 17475 17476
+ 17434 5
+ 17478 1
= 17479 17435
all 17480
spec 23 17146 2658
spec 17481 17147 17482
spec 17477 51 17483
subst 17428 17444 17430 17474 17484
subst 17428 17430 17149 17442 17485
s 17148
= 1 17427
+ 17148 0
s 17489
+ 17426 0
s 17491
= 17492 193
add0 17148
law 17494
refl 17490
law 17496
subst 17493 17489 17148 17495 17497
addS 17148 0
law 17499
subst 17428 17490 17487 17498 17500
refl 17424
law 17502
subst 17488 17424 17487 17501 17503
= 17142 193
= 17141 1
* 1 1307
+ 17507 5
+ 1 17508
* 17 17509
* 5 2665
+ 17511 17
+ 5 17512
* 112 17513
= 17514 1
* 17 17508
+ 70 17516
* 112 17512
+ 148 17518
= 17519 1
+ 7655 17516
+ 362 17518
= 17522 17174
= 17518 1
* 17 17507
+ 17525 69
* 112 17511
+ 17527 934
= 17528 1
+ 17146 69
+ 17163 934
= 17531 17172
refl 17530
law 17533
subst 17532 69 1307 7193 17534
= 17528 7316
= 17527 1
* 17 1307
* 1 17538
* 5 16535
= 17540 59
= 16535 1
* 1307 17
spec 17278 17 17279
* 69 17
= 16541 798
refl 17545
law 17547
subst 17546 69 1307 7193 17548
= 1 16541
* 934 1
* 112 70
= 17551 17552
spec 16087 5 16088
spec 17553 17 17554
subst 17550 17545 17538 17555 17548
subst 17542 17545 17543 17549 17556
subst 17542 17543 17145 17544 17557
refl 17539
law 17559
subst 17541 17538 17145 17558 17560
* 7655 1307
spec 17258 1307 17259
* 70 1307
* 148 2665
= 17565 15856
refl 17564
law 17567
subst 17566 70 7655 17264 17568
= 1 17565
spec 17241 1307 17269
subst 17570 17564 17525 17571 17568
subst 17537 17564 17562 17569 17572
subst 17537 17562 17539 17563 17573
subst 17537 17539 17146 17561 17574
refl 17526
law 17576
subst 17536 17525 17146 17575 17577
subst 17529 17530 17161 17535 17578
+ 17511 1
* 112 17580
+ 17527 882
= 17581 17582
spec 5565 17507 5566
spec 17583 5 17584
subst 17524 17526 17161 17579 17585
refl 17521
law 17587
subst 17523 17516 17161 17586 17588
+ 1 17518
= 17519 17590
refl 17517
law 17592
subst 17591 70 7655 17264 17593
subst 17520 17521 17167 17589 17594
spec 5565 1 5566
spec 15260 17508 17596
subst 17515 17517 17167 17595 17597
subst 17515 17167 17148 17184 17598
= 17141 882
= 17140 1
+ 17508 1
+ 17512 5
= 17603 1
+ 17507 13
+ 17511 8
+ 5 17580
= 17606 17607
* 17 2666
+ 17609 8
+ 17609 1
+ 5 17611
= 17610 17612
all 17613
spec 34 17507 2658
spec 17614 1 17615
spec 17608 5 17616
+ 17507 8
+ 17511 18
= 17619 17580
refl 17618
law 17621
subst 17620 8 13 15444 17622
+ 17512 1
+ 17511 25
= 17624 17625
+ 17609 5
+ 17627 1
= 17628 17610
all 17629
spec 23 17507 2658
spec 17630 5 17631
spec 17626 1 17632
subst 17604 17618 17605 17623 17633
subst 17604 17605 17509 17617 17634
= 17140 13
= 17139 1
* 5 17155
* 17 17158
= 17639 1
+ 5 17507
spec 7328 17507 7329
* 5 7655
+ 15245 17643
* 17 362
+ 5541 17645
= 17646 1
+ 5 17643
+ 17 17645
= 17649 25
= 17645 1
* 64 17
spec 16157 17 16158
* 59 17
* 69 112
= 17655 798
refl 17654
law 17657
subst 17656 59 64 17234 17658
= 1 17655
spec 84 17 17244
subst 17660 17654 17643 17661 17658
subst 17651 17654 17652 17659 17662
subst 17651 17652 17507 17653 17663
refl 17648
law 17665
subst 17650 17643 17507 17664 17666
+ 1 17645
= 17646 17668
refl 17644
law 17670
subst 17669 15245 5 9107 17671
subst 17647 17648 17641 17667 17672
spec 15276 7655 15277
subst 17640 17644 17641 17673 17674
subst 17640 17641 17508 17642 17675
= 17139 70
refl 980
law 17678
subst 17677 979 17155 17383 17679
subst 17637 17638 17508 17676 17680
refl 981
law 17682
subst 17636 980 17508 17681 17683
subst 17601 17602 17509 17635 17684
refl 982
law 17686
subst 17600 981 17509 17685 17687
subst 17506 17510 17148 17599 17688
refl 983
law 17690
subst 17505 982 17148 17689 17691
subst 17143 17487 17424 17504 17692
subst 17143 17424 17149 17486 17693
subst 17143 17149 985 17423 17694
gen 17695
gen 17696
gen 17697
mp 989 17137 17698
intro 17699
* 12644 5
* 13290 1
s 17702
= 17701 17703
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
all 17708
imp 17709 89
= 58 263
imp 17711 89
all 17712
spec 14068 193 2658
spec 490 1 2658
mp 490 17714 17715
imp 1117 186
imp 7266 17717
spec 16811 17 16812
spec 17718 112 17719
+ 193 5
= 17721 17
spec 998 5 2658
+ 6 17
= 17724 1
+ 51 13
+ 168 5
= 1 17727
= 17727 1
+ 7301 5
= 17730 1
+ 51 18
= 17732 311
refl 16671
law 17734
subst 17733 8 13 15444 17735
+ 7301 1
+ 51 25
= 17737 17738
spec 17193 5 17194
spec 17739 1 17740
subst 17731 16671 17726 17736 17741
= 17727 13
refl 7
law 17744
subst 17743 6 5614 7350 17745
subst 17729 17191 17726 17742 17746
subst 17728 7 17726 17747 17745
+ 311 5
spec 17193 1 17194
spec 17192 5 17750
= 17724 42
= 6 1
spec 15 1 2658
spec 14 51 17754
= 1 7327
= 7327 1
s 10677
= 7335 193
add0 1
law 17760
refl 17758
law 17762
subst 17759 10677 1 17761 17763
addS 1 0
law 17765
subst 17757 17758 193 17764 17766
refl 8004
law 17768
subst 17756 8004 193 17767 17769
subst 17753 8004 311 17755 17770
refl 17721
law 17772
subst 17752 193 311 17771 17773
subst 17725 17749 17726 17751 17774
subst 17725 17726 7 17748 17775
subst 17725 7 17 2658 17776
mp 17722 17723 17777
intro 17778
mp 1000 17720 17779
mp 6264 17780 2658
mp 1360 17716 17781
* 14205 5
s 17060
= 17783 17784
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
* 12644 1
* 12643 12643
* 12643 17793
s 17794
= 17792 17795
imp 17796 89
all 17797
= 311 12643
imp 17799 89
all 17800
imp 17801 89
spec 932 957 2658
= 311 428
imp 17804 89
all 17805
imp 17806 89
imp 315 17807
imp 10848 17808
spec 816 168 2658
spec 17809 263 17810
mp 10844 17811 14802
mp 5730 17812 2658
mp 17802 17803 17813
* 531 407
s 17815
* 17816 5
s 17045
= 17817 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
* 427 17
* 427 14204
* 17826 17827
+ 17828 5
* 14205 17829
= 17830 17784
imp 17831 89
all 17832
imp 17833 89
* 336 12643
* 6583 17835
+ 17836 1
spec 17823 17837 2658
* 12644 17837
* 13290 17836
s 17840
= 17839 17841
spec 17832 17836 2658
= 17830 1
* 12644 17836
+ 17845 17792
* 14205 17828
+ 17847 17783
= 17848 1
+ 17845 17795
* 14204 14204
* 14204 17851
s 17852
+ 17847 17853
= 17854 1
* 1070 17836
s 17856
+ 17845 17857
* 13203 17828
s 17859
+ 17847 17860
= 17861 1
+ 12644 1070
* 17863 17836
s 17864
+ 14205 13203
* 17866 17828
s 17867
* 1 17828
s 17869
= 17868 17870
= 1 13319
= 13319 1
+ 336 168
* 17874 402
s 17875
+ 427 336
* 17877 316
s 17878
= 17879 1
+ 12643 1070
s 17881
= 1 17866
+ 14205 1
+ 14204 1
s 17885
= 17884 17886
spec 11 12643 2658
spec 17887 1070 17888
refl 17863
law 17890
subst 17883 17863 17882 17889 17891
= 17879 193
* 17877 1
+ 600 616
= 17894 17895
+ 531 5
* 17897 1
* 531 1
+ 17899 59
= 17898 17900
all 17901
spec 80 336 2658
spec 17902 168 17903
spec 17896 402 17904
refl 17876
law 17906
subst 17893 17875 17881 17905 17907
subst 17880 17882 17863 17892 17908
s 9215
= 13319 17910
+ 336 17
s 17912
= 1 17877
addS 336 17
law 17915
refl 17874
law 17917
subst 17914 17874 17913 17916 17918
= 531 193
+ 427 112
= 1 17921
refl 17912
law 17923
subst 17922 17912 127 2658 17924
refl 427
law 17926
subst 17920 127 17912 17925 17927
subst 15413 17913 17874 17919 17928
refl 13290
law 17930
subst 17911 427 17874 17929 17931
subst 17873 17876 17863 17909 17932
subst 17872 13290 17863 17933 17931
refl 17865
law 17935
subst 17871 17863 13290 17934 17936
+ 17845 17856
s 17938
+ 17847 17859
s 17940
= 17941 193
= 1 17867
* 17866 1
* 14205 1
* 13203 1
+ 17945 17946
= 17944 17947
+ 17816 5
* 17949 1
* 17816 1
+ 17951 59
= 17950 17952
all 17953
spec 80 12644 2658
spec 17954 1070 17955
spec 17948 17836 17956
refl 17864
law 17958
subst 17943 17864 17938 17957 17959
refl 17939
law 17961
subst 17942 17938 17864 17960 17962
addS 17845 17856
law 17964
subst 17862 17939 17865 17963 17965
subst 17862 17865 17841 17937 17966
+ 17847 193
= 17854 17968
= 1 17859
= 17859 1
* 168 6583
* 402 17835
* 17972 17973
* 316 17827
* 1 17975
= 17976 17852
* 336 17826
= 1 17978
= 17978 1
* 336 10909
* 336 17
* 427 17982
= 17983 600
refl 17981
law 17985
subst 17984 10909 402 2658 17986
+ 17511 362
+ 1307 17988
+ 5 17989
= 1 17983
= 17983 1
+ 5 1307
* 9388 17993
* 9439 15860
= 17995 1
+ 17993 17988
+ 15860 1
+ 17 7199
= 17998 17999
spec 15152 1307 15153
spec 18000 17988 18001
* 51 17993
* 112 17993
+ 18003 18004
* 51 15860
* 127 15860
+ 18006 18007
= 18008 1
+ 17993 18004
+ 15860 18007
= 18011 17998
= 18007 1
+ 362 17511
+ 1 12386
= 17178 18015
spec 15 362 2658
spec 18016 17511 18017
* 112 1307
+ 148 18019
* 127 2665
+ 146 18021
= 18022 1
+ 362 18019
+ 12386 18021
= 18025 17178
= 18021 1
* 5 934
* 17 1429
= 18029 70
refl 18028
law 18031
subst 18030 934 2665 3092 18032
* 362 17
* 12386 1
* 17 3088
= 18035 18036
spec 17242 112 17243
spec 18037 17 18038
* 148 17
* 146 112
= 18041 798
refl 18040
law 18043
subst 18042 148 362 16570 18044
= 1 18041
* 146 1
* 127 70
= 18047 18048
spec 9339 5 9340
spec 18049 17 18050
subst 18046 18040 18019 18051 18044
subst 18027 18040 18034 18045 18052
subst 18027 18034 18028 18039 18053
subst 18027 18028 17511 18033 18054
refl 18024
law 18056
subst 18026 18019 17511 18055 18057
+ 1 18021
= 18022 18059
refl 18020
law 18061
subst 18060 148 362 16570 18062
subst 18023 18024 18014 18058 18063
* 127 25
+ 146 3088
= 18065 18066
* 263 8
+ 3128 7543
= 18068 18069
all 18070
spec 74 112 2658
spec 18071 5 18072
spec 18067 1307 18073
subst 18013 18020 18014 18064 18074
subst 18013 18014 17988 18018 18075
refl 18010
law 18077
subst 18012 18004 17988 18076 18078
+ 1 18007
= 18008 18080
= 18006 1
* 51 1307
+ 229 18083
+ 2256 16615
= 18085 1
+ 5 18083
+ 17 16615
= 18088 25
spec 56 1307 2658
refl 18087
law 18091
subst 18089 18083 1307 18090 18092
+ 1 16615
= 18085 18094
refl 18084
law 18096
subst 18095 229 5 16629 18097
subst 18086 18087 17993 18093 18098
spec 16636 1307 16642
subst 18082 18084 17993 18099 18100
refl 18005
law 18102
subst 18081 18003 17993 18101 18103
subst 18009 18010 17997 18079 18104
spec 16735 17993 16736
subst 17996 18005 17997 18105 18106
subst 17996 17997 17990 18002 18107
* 9388 10909
* 9439 17982
= 18110 16733
= 17982 1
* 7301 5
* 9388 17
= 18114 1
+ 229 69
+ 2256 934
= 18117 1
+ 5 69
+ 17 934
= 18120 25
refl 18119
law 18122
subst 18121 69 1307 7193 18123
= 18117 7316
refl 18116
law 18126
subst 18125 229 5 16629 18127
subst 18118 18119 17993 18124 18128
= 16715 16718
spec 5618 17 5619
spec 18130 5 18131
subst 18115 18116 17993 18129 18132
= 17982 7655
refl 10909
law 18135
subst 18134 168 7301 9429 18136
subst 18112 18113 17993 18133 18137
refl 18109
law 18139
subst 18111 10909 17993 18138 18140
* 1 17982
= 17983 18142
subst 18143 336 9388 16217 17986
subst 17992 18109 17994 18141 18144
subst 17992 17994 17990 18108 18145
subst 17991 17981 17990 18146 17986
+ 5 362
* 7301 18148
+ 17 12386
* 9388 18150
= 18151 1
+ 1307 17511
+ 18148 18153
+ 2665 17609
+ 18150 18155
= 18156 1
+ 362 18153
+ 5 18158
+ 12386 18155
+ 17 18160
= 18161 25
= 18160 1
+ 1307 18014
+ 12386 17609
+ 2665 18165
= 18166 7199
refl 18164
law 18168
subst 18167 18014 17988 18018 18169
+ 12386 7199
+ 2665 17178
= 18171 18172
+ 1219 8
+ 1219 1
+ 5 18175
= 18174 18176
all 18177
spec 34 362 2658
spec 18178 1307 18179
spec 18173 17511 18180
subst 18163 18164 17989 18170 18181
refl 18159
law 18183
subst 18162 18158 17989 18182 18184
+ 18150 1
+ 17 17178
= 18186 18187
spec 15152 362 15153
spec 18188 18153 18189
subst 18157 18159 17990 18185 18190
* 51 18148
* 17 18148
+ 18192 18193
* 51 18150
* 112 18150
+ 18195 18196
= 18197 1
+ 18148 18193
+ 18150 18196
= 18200 18186
= 18196 1
+ 69 17645
* 112 12386
+ 934 18204
= 18205 1
+ 1307 17645
+ 2665 18204
= 18208 7199
= 18204 1
* 1307 112
spec 17278 112 17279
* 934 127
= 18213 3089
refl 17655
law 18215
subst 18214 69 1307 7193 18216
= 1 18213
spec 17553 112 17554
subst 18218 17655 17645 18219 18216
subst 18210 17655 18211 18217 18220
subst 18210 18211 17511 18212 18221
refl 18207
law 18223
subst 18209 17645 17511 18222 18224
+ 1 18204
= 18205 18226
refl 18203
law 18228
subst 18227 69 1307 7193 18229
subst 18206 18207 18153 18225 18230
* 112 25
+ 934 882
= 18232 18233
spec 5565 5 5566
spec 18234 362 18235
subst 18202 18203 18153 18231 18236
refl 18199
law 18238
subst 18201 18193 18153 18237 18239
+ 1 18196
= 18197 18241
= 18195 1
+ 229 17315
* 51 12386
+ 2256 18245
= 18246 1
+ 5 17315
+ 17 18245
= 18249 25
spec 56 362 2658
refl 18248
law 18252
subst 18250 17315 362 18251 18253
+ 1 18245
= 18246 18255
refl 18244
law 18257
subst 18256 229 5 16629 18258
subst 18247 18248 18148 18254 18259
spec 16636 362 16642
subst 18243 18244 18148 18260 18261
refl 18194
law 18263
subst 18242 18192 18148 18262 18264
subst 18198 18199 18154 18240 18265
spec 18130 18148 18131
subst 18152 18194 18154 18266 18267
subst 18152 18154 17990 18191 18268
* 7301 6583
* 9388 17826
= 18271 16715
= 17826 1
* 9388 5
* 9439 17
= 18275 1
+ 229 148
+ 2256 146
= 18278 1
+ 5 148
+ 17 146
= 18281 25
refl 18280
law 18283
subst 18282 148 362 16570 18284
+ 1 146
= 18278 18286
refl 18277
law 18288
subst 18287 229 5 16629 18289
subst 18279 18280 18148 18285 18290
spec 16735 5 16736
subst 18276 18277 18148 18291 18292
= 17826 7655
refl 6583
law 18295
subst 18294 336 9388 16217 18296
subst 18273 18274 18148 18293 18297
refl 18270
law 18299
subst 18272 6583 18148 18298 18300
* 1 17826
= 17978 18302
refl 17972
law 18304
subst 18303 168 7301 9429 18305
subst 17980 18270 18149 18301 18306
subst 17980 18149 17990 18269 18307
subst 17980 17990 17981 18147 18308
subst 17980 17981 12643 17987 18309
subst 17979 17972 12643 18310 18305
* 14204 1
= 18312 17852
= 1 17975
= 17975 1
* 402 336
* 18316 12643
* 316 427
* 18318 14204
* 1 14204
= 18319 18320
= 10356 9215
spec 66 402 2658
spec 18322 336 18323
refl 18317
law 18325
subst 18321 18316 12643 18324 18326
= 1 18319
* 18318 1
* 316 600
= 18329 18330
* 7786 1
* 407 59
= 18332 18333
all 18334
spec 86 402 2658
spec 18335 336 18336
spec 18331 12643 18337
subst 18328 18317 17973 18338 18326
subst 18315 18317 17793 18327 18339
refl 17973
law 18341
subst 18314 17973 17793 18340 18342
refl 17794
law 18344
subst 18313 17793 17973 18343 18345
subst 17977 12643 17972 18311 18346
* 17826 1
* 13203 18348
* 17978 10356
= 18349 18350
* 13249 59
* 428 10384
= 18352 18353
all 18354
* 531 17
* 18356 59
* 532 70
= 18357 18358
all 18359
all 18360
spec 940 168 2658
spec 18361 402 18362
spec 18355 6583 18363
spec 18351 17835 18364
subst 17971 17974 17794 18347 18365
refl 17856
law 18367
subst 17970 17856 17794 18366 18368
refl 17850
law 18370
subst 17969 17794 17856 18369 18371
subst 17855 17858 17841 17967 18372
+ 17847 1
= 17848 18374
refl 17846
law 18376
subst 18375 17792 17795 2658 18377
subst 17849 17850 17841 18373 18378
+ 17828 1
* 14205 18380
+ 17847 17945
= 18381 18382
* 17816 8
+ 17817 17951
= 18384 18385
all 18386
spec 74 12644 2658
spec 18387 17836 18388
spec 18383 1 18389
subst 17844 17846 17841 18379 18390
mp 17842 17843 18391
intro 18392
mp 17834 17838 18393
intro 18394
mp 17825 2658 18395
intro 18396
gen 18397
mp 17798 17814 18398
intro 18399
dne 18400
mp 17791 2658 18401
intro 18402
gen 18403
mp 17713 17782 18404
intro 18405
dne 18406
mp 17710 2658 18407
intro 18408
gen 18409
mp 218 2658 18410
intro 18411
dne 18412
intro 18413
intro 18414
intro 18415
intro 18416
gen 18417
gen 18418
gen 18419
gen 18420
mp 978 17700 18421
intro 18422
* 1429 69
= 18424 1
* 112 83
* 112 69
* 127 18427
= 18428 1
* 112 16156
* 146 148
= 1 18431
spec 18049 70 18050
refl 936
law 18434
subst 18432 936 18430 18433 18435
= 18428 3088
= 18427 1
* 17 148
= 1 18439
= 18439 1
= 18439 70
refl 16156
law 18443
subst 18442 70 7655 17264 18444
subst 18441 17643 17507 17664 18445
subst 18440 16156 17507 18446 18444
* 17 64
= 18019 1
* 1 69
= 18028 59
refl 18450
law 18452
subst 18451 69 1307 7193 18453
* 7655 5
spec 17258 5 17259
* 70 5
= 18040 7655
refl 18457
law 18459
subst 18458 70 7655 17264 18460
= 1 18040
spec 17241 5 17269
subst 18462 18457 18448 18463 18460
subst 18449 18457 18455 18461 18464
subst 18449 18455 18450 18456 18465
subst 18449 18450 17507 18454 18466
= 18427 882
refl 83
law 18469
subst 18468 59 64 17234 18470
subst 18438 18448 17507 18467 18471
subst 18438 17507 16156 18447 18472
refl 18426
law 18474
subst 18437 83 16156 18473 18475
subst 18429 18430 936 18436 18476
spec 16550 59 16551
subst 18425 18426 936 18477 18478
gen 18479
gen 18480
gen 18481
gen 18482
mp 941 18423 18483
intro 18484
* 17 17144
s 18486
= 10912 18487
imp 18488 89
all 18489
imp 18490 89
s 59
* 6 18492
= 18493 927
spec 18489 18492 2658
s 64
* 193 18496
* 1 1
* 1 18498
s 18499
= 18497 18500
* 6 5
s 18502
* 11678 18503
= 18504 1
+ 18498 18499
+ 18498 18506
+ 18498 18507
+ 1 18508
+ 1 18509
+ 1 18510
+ 51 18511
+ 51 18512
* 193 193
* 193 18514
s 18515
* 6 6
* 6 18517
s 18518
= 1 18519
= 18519 1
+ 18512 51
+ 925 926
+ 925 18523
+ 925 18524
+ 5 18525
+ 5 18526
+ 5 18527
+ 51 18528
+ 18529 51
= 18530 1
+ 18511 51
+ 51 18532
+ 18528 51
+ 51 18534
= 18535 311
= 18534 1
+ 51 18510
+ 1 18538
spec 16672 18510 16674
+ 18510 51
+ 1 18541
+ 18527 51
+ 5 18543
= 18544 8
= 18543 1
+ 51 18509
+ 1 18547
spec 16672 18509 16674
+ 18509 51
+ 1 18550
+ 18526 51
+ 5 18552
= 18553 8
= 18552 1
+ 51 18508
+ 1 18556
spec 16672 18508 16674
+ 18508 51
+ 1 18559
+ 18525 51
+ 5 18561
= 18562 8
= 18561 1
+ 51 18507
+ 18498 18565
+ 925 311
+ 925 1
+ 51 18568
= 18567 18569
+ 17144 8
+ 17144 1
+ 5 18572
= 18571 18573
all 18574
spec 34 18498 2658
spec 18575 51 18576
spec 18570 18507 18577
+ 18507 51
+ 18498 18579
+ 18524 51
+ 925 18581
= 18582 18568
= 18581 1
+ 51 18506
+ 18498 18585
spec 18570 18506 18577
+ 18506 51
+ 18498 18588
+ 18523 51
+ 925 18590
= 18591 18568
= 18590 1
+ 51 18499
+ 18498 18594
spec 18570 18499 18577
+ 18499 51
+ 18498 18597
+ 926 51
+ 925 18599
= 18600 18568
+ 926 1
+ 1 926
= 18602 18603
spec 15 18499 2658
spec 18604 51 18605
refl 18598
law 18607
subst 18601 18597 18594 18606 18608
+ 18523 1
+ 925 18602
= 18610 18611
+ 17144 5
+ 18613 1
= 18614 18571
all 18615
spec 23 18498 2658
spec 18616 18499 18617
spec 18612 51 18618
subst 18593 18598 18595 18609 18619
subst 18593 18595 18585 18596 18620
refl 18589
law 18622
subst 18592 18588 18585 18621 18623
+ 18524 1
+ 925 18610
= 18625 18626
spec 18616 18506 18617
spec 18627 51 18628
subst 18584 18589 18586 18624 18629
subst 18584 18586 18565 18587 18630
refl 18580
law 18632
subst 18583 18579 18565 18631 18633
+ 18525 1
+ 925 18625
= 18635 18636
spec 18616 18507 18617
spec 18637 51 18638
subst 18564 18580 18566 18634 18639
subst 18564 18566 18556 18578 18640
refl 18560
law 18642
subst 18563 18559 18556 18641 18643
+ 18526 1
+ 5 18635
= 18645 18646
spec 22 18508 15194
spec 18647 51 18648
subst 18555 18560 18557 18644 18649
subst 18555 18557 18547 18558 18650
refl 18551
law 18652
subst 18554 18550 18547 18651 18653
+ 18527 1
+ 5 18645
= 18655 18656
spec 22 18509 15194
spec 18657 51 18658
subst 18546 18551 18548 18654 18659
subst 18546 18548 18538 18549 18660
refl 18542
law 18662
subst 18545 18541 18538 18661 18663
+ 18528 1
+ 5 18655
= 18665 18666
spec 22 18510 15194
spec 18667 51 18668
subst 18537 18542 18539 18664 18669
subst 18537 18539 18512 18540 18670
refl 18533
law 18672
subst 18536 18532 18512 18671 18673
+ 18529 1
+ 51 18665
= 18675 18676
spec 17193 18511 17194
spec 18677 51 18678
subst 18531 18533 18513 18674 18679
s 18512
= 1 18530
+ 18512 0
s 18683
+ 18529 0
s 18685
= 18686 193
add0 18512
law 18688
refl 18684
law 18690
subst 18687 18683 18512 18689 18691
addS 18512 0
law 18693
subst 18531 18684 18681 18692 18694
refl 18522
law 18696
subst 18682 18522 18681 18695 18697
= 18519 193
= 18518 1
+ 1 18498
+ 1 18701
+ 51 18702
* 311 18703
+ 5 925
+ 5 18705
+ 51 18706
* 5614 18707
= 18708 1
+ 1 18507
+ 18703 18710
+ 5 18524
+ 18707 18712
= 18713 1
+ 18702 18710
+ 51 18715
+ 18706 18712
+ 51 18717
= 18718 311
= 18717 1
+ 18701 18710
+ 1 18721
+ 18705 18712
+ 5 18723
= 18724 8
= 18723 1
+ 18498 18710
+ 1 18727
+ 925 18712
+ 5 18729
= 18730 8
+ 925 8
+ 5 18568
= 18732 18733
spec 18575 1 18576
spec 18734 18507 18735
refl 18728
law 18737
subst 18731 18727 18509 18736 18738
+ 18705 1
= 18740 18733
spec 22 18498 15194
spec 18741 18710 18742
subst 18726 18728 18510 18739 18743
refl 18722
law 18745
subst 18725 18721 18510 18744 18746
+ 18706 1
+ 5 18740
= 18748 18749
spec 22 18701 15194
spec 18750 18710 18751
subst 18720 18722 18511 18747 18752
refl 18716
law 18754
subst 18719 18715 18511 18753 18755
+ 18707 1
+ 51 18748
= 18757 18758
spec 17193 18702 17194
spec 18759 18710 18760
subst 18714 18716 18512 18756 18761
* 51 18703
* 1 18703
+ 18763 18764
* 51 18707
* 5 18707
+ 18766 18767
= 18768 1
+ 18703 18764
+ 18707 18767
= 18771 18757
= 18767 1
* 1 18702
+ 52 18774
* 5 18706
+ 15245 18776
= 18777 1
+ 1 18774
+ 5 18776
= 18780 8
= 18776 1
* 1 18701
+ 18498 18783
* 5 18705
+ 925 18785
= 18786 18568
* 5 8
+ 925 59
= 18788 18789
spec 73 1 15297
spec 18790 18498 18791
refl 18784
law 18793
subst 18787 18783 18506 18792 18794
spec 18790 18701 18791
subst 18782 18784 18507 18795 18796
refl 18779
law 18798
subst 18781 18774 18507 18797 18799
+ 1 18776
= 18777 18801
refl 18775
law 18803
subst 18802 52 1 15305 18804
subst 18778 18779 18710 18800 18805
spec 15312 18702 15313
subst 18773 18775 18710 18806 18807
refl 18770
law 18809
subst 18772 18764 18710 18808 18810
+ 1 18767
= 18768 18812
= 18766 1
* 51 18702
+ 17312 18815
* 51 18706
+ 17312 18817
= 18818 1
+ 51 18815
+ 51 18817
= 18821 311
= 18817 1
* 51 18701
+ 55 18824
* 51 18705
+ 229 18826
= 18827 1
+ 1 18824
+ 5 18826
= 18830 8
= 18826 1
* 51 18498
+ 55 18833
* 51 925
+ 229 18835
= 18836 1
+ 1 18833
+ 5 18835
= 18839 8
spec 56 18498 2658
refl 18838
law 18842
subst 18840 18833 18498 18841 18843
+ 1 18835
= 18836 18845
refl 18834
law 18847
subst 18846 55 1 15787 18848
subst 18837 18838 18701 18844 18849
spec 16640 1 16641
spec 16639 18498 18851
subst 18832 18834 18701 18850 18852
refl 18829
law 18854
subst 18831 18824 18701 18853 18855
+ 1 18826
= 18827 18857
refl 18825
law 18859
subst 18858 55 1 15787 18860
subst 18828 18829 18702 18856 18861
spec 16639 18701 18851
subst 18823 18825 18702 18862 18863
refl 18820
law 18865
subst 18822 18815 18702 18864 18866
+ 1 18817
= 18818 18868
refl 18816
law 18870
subst 18869 17312 51 17327 18871
subst 18819 18820 18703 18867 18872
spec 17334 18702 17335
subst 18814 18816 18703 18873 18874
refl 18765
law 18876
subst 18813 18763 18703 18875 18877
subst 18769 18770 18711 18811 18878
spec 5618 1 5619
spec 5617 18703 18880
subst 18709 18765 18711 18879 18881
subst 18709 18711 18512 18762 18882
* 311 18514
* 5614 18517
= 18885 5615
= 18517 1
* 311 311
* 5614 5614
= 18889 1
+ 311 18701
spec 17192 18701 17750
* 1 311
+ 17332 18893
* 51 5614
* 5 5614
+ 18895 18896
= 18897 1
+ 311 18893
+ 5614 18896
= 18900 17191
= 18896 1
+ 52 18498
+ 15245 925
+ 1 925
= 18904 18905
refl 18903
law 18907
subst 18906 52 1 15305 18908
spec 15312 1 15313
subst 18902 18903 18701 18909 18910
refl 18899
law 18912
subst 18901 18893 18701 18911 18913
+ 1 18896
= 18897 18915
= 18895 1
+ 17312 229
= 18918 1
+ 51 55
+ 51 229
= 18921 311
refl 18920
law 18923
subst 18922 55 1 15787 18924
+ 1 229
= 18918 18926
refl 17333
law 18928
subst 18927 17312 51 17327 18929
subst 18919 18920 311 18925 18930
spec 17334 1 17335
subst 18917 17333 311 18931 18932
refl 18894
law 18934
subst 18916 17332 311 18933 18935
subst 18898 18899 18891 18914 18936
spec 5617 311 18880
subst 18890 18894 18891 18937 18938
subst 18890 18891 18703 18892 18939
* 311 193
* 5614 6
= 18942 5615
refl 18941
law 18944
subst 18943 193 311 17771 18945
* 1 6
= 18517 18947
refl 18514
law 18949
subst 18948 193 311 17771 18950
subst 18887 18941 18888 18946 18951
subst 18887 18888 18703 18940 18952
refl 18884
law 18954
subst 18886 18514 18703 18953 18955
* 1 18517
= 18518 18957
refl 18515
law 18959
subst 18958 193 311 17771 18960
subst 18700 18884 18704 18956 18961
subst 18700 18704 18512 18883 18962
refl 18516
law 18964
subst 18699 18515 18512 18963 18965
subst 18521 18681 18522 18698 18966
subst 18521 18522 18513 18680 18967
subst 18520 18516 18513 18968 18965
+ 51 311
+ 51 18701
* 18970 18971
+ 51 5614
+ 51 18705
* 18973 18974
= 18975 1
+ 1 18710
+ 51 18977
+ 18971 18978
+ 5 18712
+ 51 18980
+ 18974 18981
= 18982 1
+ 18701 18978
+ 51 18984
+ 18705 18981
+ 51 18986
= 18987 311
= 18986 1
+ 18498 18978
+ 1 18990
+ 925 18981
+ 5 18992
= 18993 8
= 18992 1
+ 18498 18977
+ 51 18996
+ 925 18980
+ 51 18998
= 18999 311
= 18998 1
spec 18734 18710 18735
subst 19001 18728 18510 18739 19002
refl 18997
law 19004
subst 19000 18996 18510 19003 19005
spec 18570 18977 18577
subst 18995 18997 18538 19006 19007
refl 18991
law 19009
subst 18994 18990 18538 19008 19010
spec 18741 18978 18742
subst 18989 18991 18539 19011 19012
subst 18989 18539 18512 18540 19013
refl 18985
law 19015
subst 18988 18984 18512 19014 19016
+ 18974 1
+ 51 18740
= 19018 19019
spec 17193 18701 17194
spec 19020 18978 19021
subst 18983 18985 18513 19017 19022
* 51 18971
* 311 18971
+ 19024 19025
* 51 18974
* 5614 18974
+ 19027 19028
= 19029 1
+ 18971 19025
+ 18974 19028
= 19032 19018
= 19028 1
+ 1 18506
+ 18971 19035
+ 5 18523
+ 18974 19037
= 19038 1
+ 18701 19035
+ 51 19040
+ 18705 19037
+ 51 19042
= 19043 311
= 19042 1
+ 18498 19035
+ 1 19046
+ 925 19037
+ 5 19048
= 19049 8
spec 18734 18506 18735
refl 19047
law 19052
subst 19050 19046 18710 19051 19053
spec 18741 19035 18742
subst 19045 19047 18977 19054 19055
refl 19041
law 19057
subst 19044 19040 18977 19056 19058
spec 19020 19035 19021
subst 19039 19041 18978 19059 19060
* 1 18971
+ 19024 19062
* 5 18974
+ 19027 19064
= 19065 1
+ 18971 19062
+ 18974 19064
= 19068 19018
= 19064 1
+ 52 18783
+ 15245 18785
= 19072 1
+ 1 18783
+ 5 18785
= 19075 8
refl 19074
law 19077
subst 19076 18783 18506 18792 19078
+ 1 18785
= 19072 19080
refl 19071
law 19082
subst 19081 52 1 15305 19083
subst 19073 19074 19035 19079 19084
spec 15312 18701 15313
subst 19070 19071 19035 19085 19086
refl 19067
law 19088
subst 19069 19062 19035 19087 19089
+ 1 19064
= 19065 19091
= 19027 1
+ 17312 18824
+ 17312 18826
= 19095 1
+ 51 18824
+ 51 18826
= 19098 311
refl 19097
law 19100
subst 19099 18824 18701 18853 19101
= 19095 18857
refl 19094
law 19104
subst 19103 17312 51 17327 19105
subst 19096 19097 18971 19102 19106
spec 17334 18701 17335
subst 19093 19094 18971 19107 19108
refl 19063
law 19110
subst 19092 19024 18971 19109 19111
subst 19066 19067 19036 19090 19112
spec 5617 18971 18880
subst 19034 19063 19036 19113 19114
subst 19034 19036 18978 19061 19115
refl 19031
law 19117
subst 19033 19025 18978 19116 19118
+ 1 19028
= 19029 19120
refl 19026
law 19122
subst 19121 19024 18971 19109 19123
subst 19030 19031 18979 19119 19124
* 18973 1
+ 55 5615
= 19126 19127
spec 5618 311 5619
spec 19128 18971 19129
subst 18976 19026 18979 19125 19130
subst 18976 18979 18513 19023 19131
* 193 1
s 19133
* 18970 19134
* 18973 18503
= 19136 19126
= 18503 1
+ 18701 51
+ 18705 51
= 19140 1
+ 51 18498
+ 1 19142
spec 16672 18498 16674
+ 18498 51
+ 1 19145
+ 925 51
+ 5 19147
= 19148 8
= 18568 18905
spec 15 18498 2658
spec 19150 51 19151
refl 19146
law 19153
subst 19149 19145 19142 19152 19154
spec 18741 51 18742
subst 19141 19146 19143 19155 19156
subst 19141 19143 18971 19144 19157
s 18701
= 1 19140
+ 18701 0
s 19161
+ 18705 0
s 19163
= 19164 193
add0 18701
law 19166
refl 19162
law 19168
subst 19165 19161 18701 19167 19169
addS 18701 0
law 19171
subst 19141 19162 19159 19170 19172
refl 19139
law 19174
subst 19160 19139 19159 19173 19175
= 18503 193
= 18502 1
* 311 1
* 5614 5
= 19180 1
+ 55 18498
+ 229 925
= 19183 18905
refl 19182
law 19185
subst 19184 55 1 15787 19186
spec 5617 1 18880
subst 19181 19182 18701 19187 19188
= 18502 64
refl 19133
law 19191
subst 19190 193 311 17771 19192
subst 19178 19179 18701 19189 19193
refl 19134
law 19195
subst 19177 19133 18701 19194 19196
subst 19138 19159 19139 19176 19197
subst 19138 19139 18971 19158 19198
refl 19135
law 19200
subst 19137 19134 18971 19199 19201
* 1 18503
= 18504 19203
s 193
= 11678 1
+ 311 51
+ 5614 51
= 19208 1
+ 51 8004
+ 51 7327
= 19211 311
refl 19210
law 19213
subst 19212 8004 311 17755 19214
spec 17192 51 17750
subst 19209 19210 18970 19215 19216
s 311
= 1 19208
+ 311 0
s 19220
+ 5614 0
s 19222
= 19223 193
add0 311
law 19225
refl 19221
law 19227
subst 19224 19220 311 19226 19228
addS 311 0
law 19230
subst 19209 19221 19218 19229 19231
refl 19207
law 19233
subst 19219 19207 19218 19232 19234
= 11678 193
refl 19205
law 19237
subst 19236 193 311 17771 19238
subst 19206 19218 19207 19235 19239
subst 19206 19207 18970 19217 19240
* 19205 19134
refl 19242
law 19243
subst 19204 19205 18970 19241 19244
subst 18505 19135 18972 19202 19245
subst 18505 18972 18513 19132 19246
subst 18505 18513 18516 18969 19247
subst 18501 193 5 11292 19248
mp 18494 18495 19249
intro 19250
mp 18491 2658 19251
intro 19252
gen 19253
mp 196 11278 19254
intro 19255
dne 19256
intro 19257
gen 19258
mp 933 18485 19259
intro 19260
mp 192 11486 11155
intro 19262
gen 19263
mp 924 19261 19264
intro 19265
imp 1263 908
imp 315 19267
all 19268
imp 19269 912
imp 19270 89
imp 19271 89
imp 315 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 920 19277
all 19278
imp 1306 908
imp 315 19280
all 19281
imp 19282 200
imp 19283 89
imp 19284 89
imp 315 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
ind 920
= 59 168
imp 19292 89
all 19293
imp 19294 89
imp 1306 19295
imp 315 19296
all 19297
imp 102 89
imp 19298 19299
imp 19300 89
imp 19301 89
imp 490 19302
imp 19303 89
spec 19288 193 2658
mp 490 2658 17715
spec 3791 0 8129
mp 315 19307 2658
mp 1306 19308 2658
mp 1302 3762 19309
intro 19310
dne 19311
intro 19312
intro 19313
gen 19314
mp 19298 2658 19315
mp 102 19316 14567
intro 19317
mp 19301 19306 19318
intro 19319
mp 19304 19305 19320
intro 19321
mp 19290 19291 19322
imp 11815 908
imp 315 19324
all 19325
imp 19326 11570
imp 19327 89
imp 19328 89
imp 315 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
* 5 168
= 311 19335
imp 19336 89
all 19337
imp 19338 89
* 17 336
= 59 19340
imp 19341 89
all 19342
imp 19343 89
imp 1263 19344
imp 315 19345
all 19346
= 113 19335
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 19347 19352
imp 19353 89
imp 19354 89
imp 19339 19355
imp 19356 89
spec 19332 18947 2658
spec 816 1 2658
spec 815 6 19359
mp 315 19360 2658
mp 1259 19361 11849
mp 19339 2658 19362
= 1 168
imp 19364 89
= 70 112
imp 19366 89
all 19367
imp 19368 89
= 70 148
imp 19370 89
all 19371
imp 19372 89
imp 19369 19373
spec 893 1 2658
spec 892 5 19375
spec 19374 168 19376
imp 562 993
imp 315 19378
spec 19379 1 2658
mp 315 19380 2658
spec 895 17 17026
spec 209 168 17024
mp 1263 19383 2658
mp 19365 19384 2658
mp 628 19382 19385
mp 458 19381 19386
mp 908 19377 19387
mp 19344 2658 19388
intro 19389
= 64 19335
spec 19342 5 2658
= 7655 19340
subst 1688 1 168 2658 5390
* 1 336
= 616 19395
spec 66 168 2658
spec 19396 5 19397
subst 19393 168 1 19394 19398
mp 19391 19392 19399
intro 19400
mp 19344 2658 19401
intro 19402
mp 19365 19390 19403
intro 19404
dne 19405
intro 19406
intro 19407
gen 19408
mp 19347 2658 19409
= 8 19335
imp 19411 89
all 19412
imp 19413 89
spec 6121 1 6122
spec 6721 18947 19415
mp 121 19416 2658
spec 903 1 2658
spec 902 6 19418
mp 1259 19419 11849
mp 19414 19417 19420
mp 19351 19410 19421
intro 19422
mp 19354 19363 19423
intro 19424
mp 19357 19358 19425
intro 19426
intro 19427
mp 121 2658 2658
intro 19429
intro 19430
mp 913 2658 19431
intro 19432
dne 19433
mp 121 19428 19434
intro 19435
mp 911 2658 2658
intro 19437
intro 19438
mp 913 2658 19439
intro 19440
dne 19441
mp 911 19436 19442
intro 19443
mp 914 2658 2658
intro 19445
intro 19446
mp 916 2658 19447
intro 19448
dne 19449
mp 914 19444 19450
intro 19451
mp 916 2658 13893
intro 19453
dne 19454
mp 315 19452 19455
intro 19456
mp 917 19457 2658
mp 19334 2658 19458
intro 19459
gen 19460
mp 919 2658 19461
intro 19462
dne 19463
intro 19464
gen 19465
mp 19279 19323 19466
gen 19467
mp 922 19266 19468
intro 19469
+ 5541 1
= 19471 69
imp 19472 89
all 19473
imp 19474 89
= 25 5541
imp 19476 89
all 19477
imp 19478 89
= 113 5543
imp 19480 89
all 19481
imp 19482 89
= 6040 5
imp 19484 89
all 19485
imp 19486 89
imp 19487 121
imp 19483 19488
spec 6722 15245 6723
spec 19489 59 19490
= 5 15245
imp 1446 121
spec 110 5 2658
spec 19493 15245 19494
= 1 5541
refl 15245
law 19497
subst 19496 15245 5 9107 19498
mp 19492 19495 19499
mp 19479 19491 19500
= 6040 148
imp 19502 89
all 19503
imp 19504 89
imp 315 19505
imp 6986 19506
all 6992
= 5971 148
imp 19509 89
all 19510
imp 19511 89
imp 108 19512
imp 10888 19513
all 19514
all 19515
spec 157 5 2658
spec 19516 5 19517
spec 19508 51 19518
spec 19507 1 19519
mp 13924 19520 13926
mp 315 19521 2658
mp 19475 19501 19522
intro 19523
gen 19524
gen 19525
mp 904 19470 19526
intro 19527
+ 7331 1
= 19529 7327
imp 19530 89
all 19531
imp 19532 89
= 9463 18
imp 19534 89
all 19535
imp 19536 89
imp 19537 3175
all 19538
spec 166 5 2658
spec 19539 1 19540
spec 164 51 19541
= 169 7327
imp 19543 89
all 19544
imp 19545 89
= 19529 168
imp 19547 89
all 19548
imp 19549 89
+ 9415 1
= 19551 336
imp 19552 89
all 19553
imp 19554 89
= 19551 5
imp 19556 89
all 19557
imp 19558 89
imp 2307 19559
imp 19555 19560
+ 9451 1
= 19562 17
imp 19563 89
all 19564
imp 19565 89
= 19562 5
imp 19567 89
all 19568
imp 19569 89
imp 108 19570
imp 19566 19571
all 19572
spec 125 7327 2658
spec 19573 6 19574
spec 19561 8004 19575
= 7327 6
imp 7333 19559
spec 110 7327 2658
spec 19578 6 19579
refl 6
law 19581
subst 19364 6 5614 7350 19582
subst 7333 5614 6 19583 7330
mp 19577 19580 19584
mp 19550 19576 19585
= 7 7327
imp 19587 89
all 19588
imp 19589 89
imp 186 2307
imp 10896 19591
spec 13983 193 13984
spec 19592 8004 19593
mp 173 19594 2658
= 193 8004
imp 17753 186
spec 110 193 2658
spec 19597 8004 19598
subst 17756 8004 311 17755 17769
subst 17753 311 8004 19600 17771
mp 19596 19599 19601
mp 19590 19595 19602
mp 19546 19586 19603
mp 19533 19542 19604
intro 19605
gen 19606
gen 19607
mp 897 19528 19608
intro 19609
= 3088 934
imp 19611 89
all 19612
imp 19613 89
* 112 64
= 19615 69
spec 19612 64 2658
* 127 1307
= 19618 1
* 882 5
* 1439 17
= 19621 7655
refl 19620
law 19623
subst 19622 882 17 2658 19624
= 1 19621
spec 9335 5 9341
subst 19626 19620 19615 19627 19624
subst 19619 19620 69 19625 19628
mp 19616 19617 19629
intro 19630
mp 19614 2658 19631
intro 19632
gen 19633
mp 885 2658 19634
intro 19635
dne 19636
intro 19637
gen 19638
gen 19639
gen 19640
mp 894 19610 19641
intro 19642
= 7 362
imp 19644 89
all 19645
imp 19646 89
imp 503 505
imp 400 505
= 337 264
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
imp 458 19654
imp 19655 89
imp 19656 89
imp 9769 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 394 19662
imp 495 19663
imp 19664 89
imp 19649 19665
imp 19666 89
imp 19667 89
imp 19648 19668
imp 19669 89
imp 859 19670
imp 204 19671
imp 797 19672
imp 394 19673
imp 495 19674
imp 1870 400
= 563 691
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
imp 562 19681
imp 19682 89
imp 19683 89
imp 6278 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
imp 499 19689
imp 1865 19690
imp 19691 89
imp 506 19692
imp 19693 89
imp 19694 89
imp 19676 19695
imp 19696 89
imp 19653 19697
imp 458 19698
imp 1766 19699
imp 499 19700
imp 1865 19701
all 19702
= 563 317
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 562 19708
imp 19709 89
imp 19710 89
imp 9847 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 499 19716
imp 6204 19717
imp 19718 89
imp 506 19719
imp 19720 89
imp 19721 89
imp 12012 19722
imp 19723 89
imp 11523 19724
imp 458 19725
imp 11519 19726
imp 499 19727
imp 6204 19728
all 19729
all 19730
spec 592 17 2658
spec 19731 1 19732
spec 19703 5 19733
spec 19675 1 19734
mp 390 19735 2658
imp 797 315
imp 1766 315
all 19738
spec 835 17 2658
spec 6884 17 6885
mp 1499 19741 6887
mp 390 19742 2658
mp 499 19740 19743
spec 19739 5 19744
spec 19737 1 19745
mp 831 19746 2658
mp 315 19736 19747
mp 831 19748 2658
mp 92 19749 16773
+ 230 1
= 19751 362
imp 19752 89
all 19753
imp 19754 89
= 7 230
imp 19756 89
all 19757
imp 19758 89
= 169 12549
imp 19760 89
all 19761
imp 19762 89
+ 12549 1
= 19764 5
imp 19765 89
all 19766
imp 19767 89
imp 19768 186
imp 19763 19769
s 55
spec 16811 19771 16812
spec 19770 7655 19772
= 193 19771
spec 19597 19771 19598
= 1 230
= 230 1
= 230 193
refl 19771
law 19779
subst 19778 55 1 15787 19780
subst 19777 193 8004 17770 19781
subst 19777 8004 311 17755 19782
subst 19776 19771 311 19783 19780
subst 17753 311 19771 19784 17771
mp 19774 19775 19785
mp 19759 19773 19786
= 1604 362
imp 19788 89
all 19789
imp 19790 89
= 19751 148
imp 19792 89
all 19793
imp 19794 89
= 19764 146
imp 19796 89
all 19797
imp 19798 89
imp 6965 19768
imp 19799 19800
+ 12513 1
= 19802 17
imp 19803 89
all 19804
imp 19805 89
= 19802 5
imp 19807 89
all 19808
imp 19809 89
imp 108 19810
imp 19806 19811
all 19812
spec 125 19771 2658
spec 19813 70 19814
spec 19801 7655 19815
= 19764 1439
imp 19817 89
all 19818
imp 19819 89
imp 108 19820
imp 394 19821
imp 495 19822
= 19764 3128
imp 19824 89
all 19825
imp 19826 89
imp 108 19827
imp 394 19828
imp 1865 19829
all 19830
= 19764 148
imp 19832 89
all 19833
imp 19834 89
imp 108 19835
imp 394 19836
imp 390 19837
all 19838
all 19839
spec 852 51 2658
spec 19840 17 19841
spec 19831 1 19842
spec 19823 1 19843
mp 390 19844 2658
mp 315 19845 19747
mp 92 19846 16773
mp 19795 19816 19847
spec 10060 7655 10061
mp 17232 19849 17264
mp 19791 19848 19850
mp 19755 19787 19851
mp 19647 19750 19852
intro 19853
intro 19854
gen 19855
gen 19856
gen 19857
mp 881 19643 19858
intro 19859
+ 17826 1
= 19861 148
imp 19862 89
all 19863
imp 19864 89
= 842 17826
imp 19866 89
all 19867
imp 19868 89
= 1777 13584
imp 19870 89
all 19871
imp 19872 89
+ 13584 1
= 19874 5
imp 19875 89
all 19876
imp 19877 89
= 1777 5
imp 19879 89
all 19880
imp 19881 89
imp 19878 19882
imp 19873 19883
= 9239 17
imp 19885 89
all 19886
imp 19887 89
= 9239 5
imp 19889 89
all 19890
imp 19891 89
imp 108 19892
imp 19888 19893
all 19894
spec 125 17138 2658
spec 19895 6583 19896
spec 19884 70 19897
+ 146 51
+ 19899 1
= 19900 17826
imp 19901 89
all 19902
imp 19903 89
= 842 19899
imp 19905 89
all 19906
imp 19907 89
+ 1775 51
= 1777 19909
imp 19910 89
all 19911
imp 19912 89
+ 19909 1
= 19914 5
imp 19915 89
all 19916
imp 19917 89
imp 19918 19882
imp 19913 19919
+ 148 51
spec 19895 19921 19896
spec 19920 6583 19922
= 17138 19921
= 841 1
imp 19925 19882
spec 110 17138 2658
spec 19926 19921 19927
= 1 19899
= 19899 1
spec 18016 51 18017
= 19899 8004
refl 19921
law 19933
subst 19932 148 362 16570 19934
subst 19930 17359 17158 19931 19935
subst 19929 19921 17158 19936 19934
s 362
+ 12386 51
= 1 19939
= 19939 1
+ 12386 0
s 19942
= 19943 193
add0 362
law 19945
refl 17365
law 19947
subst 19944 17364 362 19946 19948
addS 362 0
law 19950
subst 19941 17365 19938 19949 19951
refl 17359
law 19953
subst 19940 17359 19938 19952 19954
= 841 193
refl 17138
law 19957
subst 19956 148 362 16570 19958
subst 19925 19938 17359 19955 19959
subst 19925 17359 17158 19931 19960
subst 19925 17158 19921 19937 19961
mp 19924 19928 19962
mp 19908 19923 19963
+ 146 17
+ 19965 1
= 19966 17826
imp 19967 89
all 19968
imp 19969 89
= 19900 19965
imp 19971 89
all 19972
imp 19973 89
+ 1775 112
= 19914 19975
imp 19976 89
all 19977
imp 19978 89
+ 19975 1
= 19980 5
imp 19981 89
all 19982
imp 19983 89
imp 19984 19918
imp 19979 19985
+ 9237 51
+ 19987 1
= 19988 17
imp 19989 89
all 19990
imp 19991 89
= 19988 5
imp 19993 89
all 19994
imp 19995 89
imp 108 19996
imp 19992 19997
all 19998
+ 148 5
spec 125 19921 2658
spec 19999 20000 20001
spec 19986 6583 20002
= 147 146
imp 20004 89
all 20005
imp 20006 89
= 6968 1775
imp 20008 89
all 20009
imp 20010 89
+ 1775 5
= 19914 20012
imp 20013 89
all 20014
imp 20015 89
imp 315 20016
imp 20011 20017
+ 9237 1
= 20019 9237
imp 20020 89
all 20021
imp 20022 89
+ 9237 17
+ 20024 1
+ 9237 5
= 20025 20026
imp 20027 89
all 20028
imp 20029 89
imp 108 20030
imp 20023 20031
all 20032
= 2189 112
imp 20034 89
all 20035
imp 20036 89
+ 2188 17
+ 20038 1
= 20039 135
imp 20040 89
all 20041
imp 20042 89
imp 108 20043
imp 20037 20044
all 20045
all 20046
spec 144 148 2658
spec 20047 148 20048
spec 20033 51 20049
spec 20018 5 20050
spec 92 148 2658
mp 20007 20051 20052
mp 394 20053 2658
mp 19974 20003 20054
= 20000 6583
= 19965 1
imp 20057 19984
spec 110 20000 2658
spec 20058 6583 20059
= 1 17826
subst 20061 6583 18148 18298 18296
+ 362 5
spec 18016 5 18017
= 19965 42
refl 20000
law 20066
subst 20065 148 362 16570 20067
subst 20057 20063 18148 20064 20068
subst 20057 18148 6583 20062 20069
mp 20056 20060 20070
mp 19970 20055 20071
mp 19904 19964 20072
mp 19869 19898 20073
= 19874 1439
imp 20075 89
all 20076
imp 20077 89
imp 121 20078
imp 7456 20079
* 748 17
+ 20081 1
= 20082 3128
imp 20083 89
all 20084
imp 20085 89
imp 108 20086
imp 7466 20087
all 20088
* 2827 17
+ 20090 1
= 20091 148
imp 20092 89
all 20093
imp 20094 89
imp 108 20095
imp 3105 20096
all 20097
all 20098
spec 157 336 2658
spec 20099 17 20100
spec 20089 5 20101
spec 20080 1 20102
mp 840 20103 2658
mp 108 20104 2658
mp 19865 20074 20105
intro 20106
intro 20107
intro 20108
gen 20109
gen 20110
gen 20111
gen 20112
mp 853 19860 20113
intro 20114
imp 783 315
all 20116
imp 833 20117
all 20118
imp 720 315
all 20120
ind 833
imp 361 721
spec 723 5 2658
spec 20123 1 20124
mp 720 20125 2658
subst 1688 1 51 20126 5390
subst 315 51 1 20127 7998
intro 20128
gen 20129
mp 20121 20122 20130
= 5 3089
imp 20132 89
imp 9769 20133
imp 20134 89
imp 20135 89
all 20136
imp 20137 89
imp 9710 20138
imp 9156 89
imp 8965 20140
all 20141
spec 808 17 2658
spec 20142 5 20143
spec 20139 1 20144
mp 783 20145 2658
mp 799 2658 2658
intro 20147
intro 20148
mp 801 2658 20149
intro 20150
dne 20151
subst 1406 5 798 20152 9312
spec 815 112 19359
imp 9769 315
spec 20155 1 2658
mp 797 2658 2658
intro 20157
intro 20158
mp 801 2658 20159
intro 20160
dne 20161
mp 797 20156 20162
mp 315 20154 20163
mp 945 20164 2658
subst 315 798 5 20153 20165
mp 394 2658 20166
intro 20167
gen 20168
mp 804 20146 20169
intro 20170
dne 20171
intro 20172
gen 20173
intro 20174
gen 20175
mp 20119 20131 20176
intro 20177
gen 20178
mp 836 20115 20179
intro 20180
+ 17312 1
= 20182 69
imp 20183 89
all 20184
imp 20185 89
= 311 17312
imp 20187 89
all 20188
imp 20189 89
= 20182 5
imp 20191 89
all 20192
imp 20193 89
imp 20194 315
imp 20190 20195
spec 3792 17312 3793
spec 20196 59 20197
= 51 17312
= 51 1
imp 20200 315
spec 110 51 2658
spec 20201 17312 20202
= 1 17312
refl 17312
law 20205
subst 20204 17312 51 17327 20206
mp 20199 20203 20207
mp 20190 20198 20208
= 20182 148
imp 20210 89
all 20211
imp 20212 89
imp 315 20213
imp 499 20214
= 14782 1439
imp 20216 89
all 20217
imp 20218 89
imp 108 20219
imp 945 20220
all 20221
spec 14797 5 14798
spec 20222 51 20223
spec 20215 1 20224
mp 394 20225 2658
mp 315 20226 2658
mp 20186 20209 20227
intro 20228
intro 20229
gen 20230
gen 20231
mp 817 20181 20232
intro 20233
imp 9775 89
= 112 8181
imp 20236 89
imp 9813 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
s 18356
= 7 20243
imp 20244 89
all 20245
imp 20246 89
* 1 20243
+ 20248 5
= 112 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20247 20254
imp 20255 89
imp 20256 89
all 20257
imp 12483 89
all 20259
imp 20260 89
all 20261
spec 746 5 2658
spec 20262 1 20263
spec 744 112 20264
= 127 9192
imp 20266 89
imp 9913 20267
imp 20268 89
imp 20269 89
all 20270
imp 20271 89
spec 20270 1 2658
= 127 236
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
imp 234 20278
imp 20279 89
= 402 255
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
imp 253 20285
imp 20286 89
= 402 519
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 518 20292
imp 20293 89
imp 20287 20294
imp 1625 20295
all 20296
all 20297
= 169 1647
imp 20299 89
all 20300
imp 20301 89
+ 1652 17
= 127 20303
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 20302 20308
imp 20309 89
imp 20310 89
imp 20298 20311
imp 20312 89
imp 20313 89
imp 20280 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
spec 9811 17 2658
= 228 12549
imp 20321 89
all 20322
imp 20323 89
+ 12554 51
= 112 20325
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 20324 20330
imp 20331 89
* 267 127
s 20333
= 410 20334
imp 20335 89
all 20336
imp 20337 89
* 1 20334
+ 20339 408
= 263 20340
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
imp 20338 20345
imp 20346 89
imp 1208 20347
imp 510 20348
all 20349
all 20350
imp 20351 20257
imp 20352 89
imp 20353 89
imp 20332 20354
imp 20355 89
spec 20317 5 2658
mp 20332 2658 2658
= 337 2365
imp 20359 89
all 20360
imp 20361 89
* 1264 263
s 20363
= 514 20364
imp 20365 89
all 20366
imp 20367 89
* 1 20364
+ 20369 512
= 402 20370
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
imp 20368 20375
imp 20376 89
imp 13288 20377
imp 20362 20378
* 267 402
s 20380
= 1876 20381
imp 20382 89
all 20383
imp 20384 89
* 1 20381
+ 20386 1874
= 316 20387
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
imp 20385 20392
imp 20393 89
imp 1084 20394
imp 5763 20395
all 20396
spec 20397 5 2658
spec 20379 1 20398
= 3195 2827
imp 20400 89
all 20401
imp 20402 89
imp 13516 2307
imp 7759 20404
spec 13983 402 13984
spec 20405 748 20406
mp 510 20407 2658
spec 102 402 2658
mp 20403 20408 20409
mp 9160 20399 20410
mp 1208 20411 2658
intro 20412
intro 20413
gen 20414
gen 20415
mp 20351 2658 20416
mp 20256 20417 2658
intro 20418
mp 20353 20358 20419
intro 20420
mp 20356 20357 20421
intro 20422
mp 20319 20320 20423
intro 20424
mp 9813 2658 20425
* 9164 17
s 20427
= 693 20428
imp 20429 89
all 20430
imp 20431 89
* 1 20428
+ 20433 691
= 112 20434
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 20432 20439
imp 20440 89
= 563 20428
imp 20442 89
all 20443
imp 20444 89
+ 20433 127
= 112 20446
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
imp 20445 20451
imp 20452 89
* 5642 112
s 20454
= 1645 20455
imp 20456 89
all 20457
imp 20458 89
* 1 20455
+ 20460 263
= 127 20461
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
imp 20459 20466
imp 20467 89
= 7 20455
imp 20469 89
all 20470
imp 20471 89
+ 20460 5
= 127 20473
imp 20474 89
all 20475
imp 20476 89
imp 20477 89
imp 20472 20478
imp 20479 89
imp 20480 7186
imp 20468 20481
* 5767 127
s 20483
= 169 20484
imp 20485 89
all 20486
imp 20487 89
* 1 20484
+ 20489 17
= 263 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 20488 20495
imp 20496 89
= 7 20484
imp 20498 89
all 20499
imp 20500 89
+ 20489 5
= 263 20502
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 20501 20507
imp 20508 89
imp 20509 104
imp 20497 20510
all 20511
imp 13288 104
imp 13276 20513
all 20514
all 20515
= 316 664
imp 20517 89
all 20518
imp 20519 89
imp 20520 89
imp 662 20521
imp 20522 89
= 316 676
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
imp 675 20528
imp 20529 89
imp 20530 104
imp 20523 20531
all 20532
all 20533
all 20534
spec 689 17 2658
spec 20535 5 20536
spec 20516 427 20537
spec 20512 112 20538
spec 20482 8181 20539
mp 20453 20540 2658
= 2959 748
imp 20542 89
all 20543
imp 20544 89
* 748 112
s 20546
= 7 20547
imp 20548 89
all 20549
imp 20550 89
* 1 20547
+ 20552 5
= 127 20553
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
imp 20551 20558
imp 20559 89
= 319 20455
imp 20561 89
all 20562
imp 20563 89
+ 20460 317
= 127 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20564 20570
imp 20571 89
imp 20560 20572
imp 20545 20573
imp 9160 20348
all 20575
spec 20576 127 2658
spec 20574 1 20577
spec 92 427 2658
mp 5759 20578 20579
mp 20256 20580 2658
mp 20441 20541 20581
mp 20236 20426 20582
intro 20583
mp 20239 20273 20584
intro 20585
mp 20272 2658 20586
intro 20587
gen 20588
mp 20258 20265 20589
intro 20590
dne 20591
intro 20592
mp 771 2658 2658
intro 20594
intro 20595
mp 773 2658 20596
intro 20597
dne 20598
mp 771 20593 20599
intro 20600
mp 755 2658 2658
intro 20602
intro 20603
mp 773 2658 20604
intro 20605
dne 20606
mp 755 20601 20607
intro 20608
mp 774 2658 2658
intro 20610
intro 20611
mp 776 2658 20612
intro 20613
dne 20614
mp 774 20609 20615
intro 20616
mp 776 2658 13178
intro 20618
dne 20619
mp 243 20617 20620
intro 20621
mp 777 20622 2658
mp 20242 2658 20623
intro 20624
gen 20625
mp 779 2658 20626
intro 20627
dne 20628
mp 20235 2658 20629
intro 20630
gen 20631
mp 782 2658 20632
intro 20633
dne 20634
intro 20635
gen 20636
gen 20637
gen 20638
mp 809 20234 20639
intro 20640
imp 651 89
all 20642
+ 1032 5
= 20644 17
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 675 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
* 193 5
spec 735 20655 2658
spec 20654 17 20656
imp 683 89
all 20658
imp 20659 89
spec 20658 1 2658
= 20644 263
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 675 20666
imp 20667 89
imp 20668 683
* 958 1
+ 20670 5
= 20671 402
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 12351 20676
imp 20677 89
imp 20678 12360
all 20679
= 644 316
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 253 20685
imp 20686 89
= 316 255
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
imp 253 20692
imp 20693 89
imp 20687 20694
all 20695
all 20696
spec 740 112 2658
spec 20697 17 20698
spec 20680 5 20699
spec 20669 1 20700
mp 651 20701 2658
mp 262 20661 20702
intro 20703
mp 20660 2658 20704
intro 20705
gen 20706
mp 20643 20657 20707
intro 20708
dne 20709
gen 20710
gen 20711
gen 20712
mp 747 20641 20713
intro 20714
mp 253 2658 2658
intro 20716
intro 20717
mp 650 2658 20718
intro 20719
dne 20720
mp 253 2658 20721
mp 648 2658 2658
intro 20723
intro 20724
mp 650 2658 20725
intro 20726
dne 20727
spec 666 1 2658
+ 14672 17
= 20730 42
= 1032 663
spec 66 249 2658
spec 20732 1 20733
refl 644
law 20735
subst 20731 643 254 20734 20736
= 1 20730
subst 20738 644 127 2658 20736
subst 6175 644 255 20737 20739
mp 256 20729 20740
intro 20741
mp 668 2658 20742
intro 20743
gen 20744
mp 647 20728 20745
intro 20746
dne 20747
mp 259 20722 20748
intro 20749
intro 20750
gen 20751
gen 20752
gen 20753
gen 20754
mp 741 20715 20755
intro 20756
= 629 168
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 628 20762
imp 20763 89
imp 20764 89
all 20765
imp 20766 89
imp 734 20767
all 20768
= 11297 0
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
imp 11296 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
ind 734
+ 58 0
= 20781 0
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 490 20786
imp 20787 89
spec 20777 0 2658
* 193 0
+ 20790 0
= 20791 0
spec 20783 0 2658
* 6 0
+ 20794 0
= 20795 1
mul0 193
law 20797
add0 20790
law 20799
subst 20796 20790 0 20798 20800
mp 20792 20793 20801
intro 20802
mp 20785 19306 20803
intro 20804
mp 20788 20789 20805
intro 20806
mp 20779 20780 20807
+ 600 5
= 20809 336
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
imp 11312 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
mp 728 2658 2658
intro 20820
intro 20821
mp 730 2658 20822
intro 20823
dne 20824
+ 17899 5
= 20826 427
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
imp 11327 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
= 6 336
imp 20837 89
= 12587 427
imp 20839 89
all 20840
imp 20841 89
+ 600 168
= 20843 336
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
imp 20842 20848
imp 20849 89
spec 20834 6 2658
imp 7326 89
= 1265 5
imp 20853 89
all 20854
imp 20855 89
imp 20852 20856
imp 2307 20857
spec 210 6 2658
spec 20858 336 20859
mp 13932 20860 2658
mp 20838 20861 2658
mp 20842 2658 20862
+ 616 6
= 20864 168
spec 20845 1 2658
+ 428 168
= 20867 1
s 629
+ 428 17
s 20870
= 20871 193
refl 20869
law 20873
subst 20872 629 17 2658 20874
addS 616 5
law 20876
subst 20868 20869 168 20875 20877
mp 20865 20866 20878
intro 20879
mp 20847 20863 20880
intro 20881
mp 20850 20851 20882
intro 20883
mp 20836 2658 20884
intro 20885
+ 600 0
= 20887 336
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 10848 20892
imp 20893 89
spec 20834 0 2658
spec 490 112 2658
mp 10848 2658 20896
* 336 193
+ 20898 0
= 20899 168
spec 20889 193 2658
* 427 6
+ 20902 0
= 20903 1
+ 616 336
+ 428 427
= 20906 1
+ 64 1
+ 64 168
= 20908 20909
= 1 427
subst 19364 6 336 2658 19582
subst 20911 336 6 20912 7214
+ 58 6
refl 20914
law 20915
subst 20910 6 336 20913 20916
subst 20907 20864 168 20878 20917
mulS 336 1
law 20919
add0 20898
law 20921
subst 20904 20898 20905 20920 20922
subst 20904 20905 168 20918 20923
mp 20900 20901 20924
intro 20925
mp 20891 20897 20926
intro 20927
mp 20894 20895 20928
intro 20929
mp 20836 2658 20930
intro 20931
mp 20838 20886 20932
intro 20933
dne 20934
mp 20836 2658 20935
intro 20936
gen 20937
mp 727 20825 20938
intro 20939
dne 20940
intro 20941
mp 628 2658 2658
intro 20943
intro 20944
mp 730 2658 20945
intro 20946
dne 20947
mp 628 20942 20948
mp 20819 2658 20949
intro 20950
gen 20951
mp 733 2658 20952
intro 20953
dne 20954
intro 20955
gen 20956
mp 20769 20808 20957
gen 20958
mp 736 20757 20959
intro 20960
= 563 12549
imp 20962 89
all 20963
imp 20964 89
+ 12554 127
= 112 20966
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 20965 20971
imp 20972 89
imp 12562 7703
imp 20973 20974
= 169 12513
imp 20976 89
all 20977
imp 20978 89
+ 12518 17
= 127 20980
imp 20981 89
all 20982
imp 20983 89
imp 20984 89
imp 20979 20985
imp 20986 89
= 7 12513
imp 20988 89
all 20989
imp 20990 89
+ 12518 5
= 127 20992
imp 20993 89
all 20994
imp 20995 89
imp 20996 89
imp 20991 20997
imp 20998 89
imp 20999 104
imp 20987 21000
all 21001
= 402 664
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 662 21007
imp 21008 89
= 402 676
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
imp 675 21014
imp 21015 89
imp 21016 104
imp 21009 21017
all 21018
all 21019
all 21020
spec 689 5 2658
spec 21021 1 21022
spec 687 0 21023
spec 21002 17 21024
spec 20975 51 21025
mp 349 21026 2658
mp 243 21027 2658
intro 21028
mp 349 2658 2658
intro 21030
intro 21031
mp 710 2658 21032
intro 21033
dne 21034
mp 349 21029 21035
intro 21036
mp 709 2658 2658
intro 21038
intro 21039
mp 710 2658 21040
intro 21041
dne 21042
mp 709 21037 21043
intro 21044
mp 711 2658 2658
intro 21046
intro 21047
mp 713 2658 21048
intro 21049
dne 21050
mp 711 21045 21051
intro 21052
mp 713 2658 13178
intro 21054
dne 21055
mp 243 21053 21056
intro 21057
mp 714 21058 2658
mp 1555 2658 21059
intro 21060
gen 21061
mp 716 2658 21062
intro 21063
dne 21064
mp 1549 2658 21065
intro 21066
gen 21067
mp 719 2658 21068
intro 21069
dne 21070
intro 21071
gen 21072
gen 21073
mp 724 20961 21074
intro 21075
+ 1032 17
= 21077 263
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 662 21082
imp 21083 89
+ 14823 112
= 21085 402
imp 21086 89
all 21087
imp 21088 89
imp 21089 89
imp 14653 21090
imp 21091 89
= 7 14040
imp 21093 89
all 21094
imp 21095 89
+ 14823 5
= 21097 402
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
imp 21096 21102
imp 21103 89
imp 21104 1446
imp 21092 21105
+ 14835 17
= 21107 316
imp 21108 89
all 21109
imp 21110 89
imp 21111 89
imp 14075 21112
imp 21113 89
= 7 14071
imp 21115 89
all 21116
imp 21117 89
+ 14835 5
= 21119 316
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
imp 21118 21124
imp 21125 89
imp 21126 104
imp 21114 21127
all 21128
= 617 407
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
imp 615 21134
imp 21135 89
= 629 407
imp 21137 89
all 21138
imp 21139 89
imp 21140 89
imp 628 21141
imp 21142 89
imp 21143 104
imp 21136 21144
all 21145
all 21146
spec 641 127 2658
spec 21147 248 21148
spec 21129 5 21149
spec 21106 1 21150
+ 14045 5
= 402 21152
imp 21153 89
all 21154
imp 21155 89
imp 21156 89
imp 21096 21157
imp 21158 89
imp 21159 21104
+ 14857 5
= 21161 316
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
imp 1075 21166
imp 21167 89
imp 1084 21168
all 21169
= 407 255
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
imp 253 21175
imp 21176 89
= 644 407
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
imp 253 21182
imp 21183 89
imp 21177 21184
all 21185
all 21186
spec 655 127 2658
spec 21187 112 21188
spec 21170 17 21189
spec 21160 5 21190
mp 671 21191 2658
mp 21084 21151 21192
spec 21160 1 21190
mp 683 21194 2658
mp 20668 21193 21195
intro 21196
intro 21197
gen 21198
gen 21199
gen 21200
gen 21201
gen 21202
mp 690 21076 21203
intro 21204
mp 261 2658 20718
intro 21206
dne 21207
mp 253 2658 21208
spec 21079 1 2658
= 20730 1
subst 21211 255 127 14597 20737
mp 645 21210 21212
intro 21213
mp 21081 2658 21214
intro 21215
gen 21216
mp 258 14590 21217
intro 21218
dne 21219
mp 648 21209 21220
intro 21221
intro 21222
gen 21223
gen 21224
gen 21225
gen 21226
mp 656 21205 21227
intro 21228
imp 602 89
all 21230
= 598 20870
= 11003 7305
imp 21233 10250
spec 11008 17 11009
spec 21234 428 21235
+ 18356 127
= 21237 1
= 402 1
+ 17899 112
+ 18356 112
= 21240 21241
spec 5477 1 5478
= 337 531
imp 21244 89
all 21245
imp 21246 89
= 563 748
imp 21248 89
all 21249
imp 21250 89
+ 532 112
= 21252 402
+ 17899 127
= 21254 402
imp 21255 204
imp 21253 21256
imp 21251 21257
= 1645 2827
imp 21259 89
all 21260
imp 21261 89
+ 1646 127
= 21263 316
* 748 1
+ 21265 263
= 21266 316
imp 21267 204
imp 21264 21268
imp 21262 21269
all 21270
= 2959 2365
imp 21272 89
all 21273
imp 21274 89
+ 2828 263
= 21276 407
* 2827 1
+ 21278 17
= 21279 407
imp 21280 204
imp 21277 21281
imp 21275 21282
all 21283
all 21284
= 563 2132
imp 21286 89
all 21287
imp 21288 89
+ 2862 112
= 21290 511
* 2365 1
+ 21292 17
= 21293 511
imp 21294 204
imp 21291 21295
imp 21289 21296
all 21297
all 21298
all 21299
all 10938
spec 610 263 2658
spec 21301 127 21302
spec 21300 17 21303
spec 21285 112 21304
spec 21271 1 21305
spec 21258 5 21306
mp 21247 21307 2658
mp 602 21308 2658
mp 599 21309 2658
mp 108 21243 21310
= 1645 748
imp 21312 89
all 21313
imp 21314 89
= 21237 402
= 21240 402
imp 21317 458
imp 21316 21318
imp 21315 21319
= 2959 2827
imp 21321 89
all 21322
imp 21323 89
+ 1646 263
= 21325 316
+ 21265 127
= 21327 316
imp 21328 204
imp 21326 21329
imp 21324 21330
all 21331
= 3101 2365
imp 21333 89
all 21334
imp 21335 89
+ 2828 402
= 21337 407
imp 21338 21281
imp 21336 21339
all 21340
all 21341
spec 21300 112 21303
spec 21342 17 21343
spec 21332 5 21344
spec 21320 1 21345
mp 597 21346 2658
mp 599 21347 2658
mp 602 21348 2658
mp 204 21311 21349
subst 1406 5 1 21350 9312
subst 1688 1 5 21351 5390
refl 20870
law 21353
subst 21242 5 1 21352 21354
= 1 21252
refl 601
law 21357
subst 21356 601 263 2658 21358
subst 21239 601 20870 21355 21359
subst 21238 263 20870 21360 2658
mp 21232 21236 21361
mp 9923 2658 21362
intro 21363
gen 21364
mp 21231 2658 21365
intro 21366
dne 21367
mp 37 2658 21368
intro 21369
gen 21370
mp 620 2658 21371
intro 21372
dne 21373
intro 21374
mp 633 2658 2658
intro 21376
intro 21377
mp 635 2658 21378
intro 21379
dne 21380
mp 633 21375 21381
intro 21382
mp 635 2658 20945
intro 21384
dne 21385
mp 628 21383 21386
intro 21387
mp 636 21388 2658
intro 21389
mp 621 2658 2658
intro 21391
intro 21392
mp 623 2658 21393
intro 21394
dne 21395
mp 621 21390 21396
intro 21397
intro 11343
intro 21399
mp 623 2658 21400
intro 21401
dne 21402
mp 615 21398 21403
intro 21404
mp 624 21405 2658
intro 21406
intro 21407
gen 21408
gen 21409
gen 21410
gen 21411
mp 642 21229 21412
intro 21413
s 21237
+ 21415 1
= 21416 21237
imp 21417 89
all 21418
imp 21419 89
spec 181 598 2658
+ 21252 1
= 21422 21237
imp 21423 89
all 21424
imp 21425 89
= 21416 21252
imp 21427 89
all 21428
imp 21429 89
+ 20546 263
s 21431
+ 21432 1
+ 20081 127
= 21433 21434
imp 21435 89
all 21436
imp 21437 89
+ 21434 1
= 21439 5
imp 21440 89
all 21441
imp 21442 89
= 21433 5
imp 21444 89
all 21445
imp 21446 89
imp 21443 21447
imp 21438 21448
* 2827 127
+ 21450 402
s 21451
+ 21452 1
= 21453 17
imp 21454 89
all 21455
imp 21456 89
= 21453 5
imp 21458 89
all 21459
imp 21460 89
imp 108 21461
imp 21457 21462
all 21463
s 598
spec 125 21465 2658
spec 21464 601 21466
spec 21449 598 21467
+ 18356 531
+ 21469 1
= 21470 21252
imp 21471 89
all 21472
imp 21473 89
= 21416 21469
imp 21475 89
all 21476
imp 21477 89
+ 20546 748
= 21433 21479
imp 21480 89
all 21481
imp 21482 89
+ 21479 1
= 21484 5
imp 21485 89
all 21486
imp 21487 89
imp 21488 21447
imp 21483 21489
spec 21464 20906 21466
spec 21490 601 21491
+ 18356 427
+ 21493 1
= 21494 21469
imp 21495 89
all 21496
imp 21497 89
= 21416 21493
imp 21499 89
all 21500
imp 21501 89
+ 20546 531
= 21433 21503
imp 21504 89
all 21505
imp 21506 89
+ 21503 1
= 21508 5
imp 21509 89
all 21510
imp 21511 89
imp 21512 21447
imp 21507 21513
+ 428 336
spec 21464 21515 21466
spec 21514 20906 21516
= 21465 21515
= 21415 1
imp 21519 21447
spec 110 21465 2658
spec 21520 21515 21521
= 1 21493
addS 428 112
law 21524
refl 21515
law 21526
subst 21523 21515 21465 21525 21527
mp 21518 21522 21528
mp 21502 21517 21529
+ 18356 1
= 21531 18356
imp 21532 89
all 21533
imp 21534 89
+ 20546 1
= 21536 20546
imp 21537 89
all 21538
imp 21539 89
+ 20546 5
= 21508 21541
imp 21542 89
all 21543
imp 21544 89
imp 2123 21545
imp 21540 21546
+ 21450 1
= 21548 21450
imp 21549 89
all 21550
imp 21551 89
+ 21450 17
+ 21553 1
+ 21450 5
= 21554 21555
imp 21556 89
all 21557
imp 21558 89
imp 108 21559
imp 21552 21560
all 21561
+ 13040 1
= 21563 112
imp 21564 89
all 21565
imp 21566 89
+ 13040 17
+ 21568 1
= 21569 135
imp 21570 89
all 21571
imp 21572 89
imp 108 21573
imp 21567 21574
all 21575
all 21576
spec 144 428 2658
spec 21577 428 21578
spec 21562 336 21579
spec 21547 427 21580
spec 92 428 2658
mp 21535 21581 21582
mp 597 21583 2658
mp 21498 21530 21584
mp 21478 21492 21585
+ 532 1
= 21587 21252
imp 21588 89
all 21589
imp 21590 89
= 21470 532
imp 21592 89
all 21593
imp 21594 89
= 21484 20081
imp 21596 89
all 21597
imp 21598 89
= 20082 5
imp 21600 89
all 21601
imp 21602 89
imp 21603 21488
imp 21599 21604
+ 21450 2827
+ 21606 1
= 21607 17
imp 21608 89
all 21609
imp 21610 89
= 21607 5
imp 21612 89
all 21613
imp 21614 89
imp 108 21615
imp 21611 21616
all 21617
spec 125 20906 2658
spec 21618 600 21619
spec 21605 601 21620
* 531 168
+ 21622 1
= 21623 532
imp 21624 89
all 21625
imp 21626 89
= 21470 21622
imp 21628 89
all 21629
imp 21630 89
* 748 336
= 21484 21632
imp 21633 89
all 21634
imp 21635 89
+ 21632 1
= 21637 5
imp 21638 89
all 21639
imp 21640 89
imp 21641 21488
imp 21636 21642
spec 21618 20902 21619
spec 21643 600 21644
= 20906 20902
= 21469 1
imp 21647 21488
spec 110 20906 2658
spec 21648 20902 21649
= 1 21622
mulS 427 5
law 21652
refl 20902
law 21654
subst 21651 20902 20906 21653 21655
mp 21646 21650 21656
mp 21631 21645 21657
= 21637 1646
imp 21659 89
all 21660
imp 21661 89
imp 2307 21662
imp 20545 21663
= 3101 2827
imp 21665 89
all 21666
imp 21667 89
= 20091 2828
imp 21669 89
all 21670
imp 21671 89
imp 108 21672
imp 21668 21673
all 21674
= 2366 112
imp 21676 89
all 21677
imp 21678 89
* 2365 17
+ 21680 1
= 21681 148
imp 21682 89
all 21683
imp 21684 89
imp 108 21685
imp 21679 21686
all 21687
all 21688
spec 157 427 2658
spec 21689 427 21690
spec 21675 6 21691
spec 21664 1 21692
mp 5759 21693 20579
mp 186 21694 2658
mp 21627 21658 21695
mp 21595 21621 21696
= 601 601
spec 21589 17 2658
mp 21698 21699 21358
intro 21700
mp 21591 21697 21701
mp 21474 21586 21702
mp 21430 21468 21703
= 601 598
= 21252 1
imp 21706 21443
spec 110 601 2658
spec 21707 598 21708
= 1 21237
refl 598
law 21711
subst 21710 598 263 2658 21712
subst 21706 263 598 21713 2658
mp 21705 21709 21714
mp 21426 21704 21715
mp 21420 21421 21716
intro 21717
mp 186 21718 7126
intro 21719
dne 21720
intro 21721
intro 21722
intro 21723
gen 21724
gen 21725
gen 21726
gen 21727
gen 21728
gen 21729
mp 611 21414 21730
intro 21731
imp 3113 1253
imp 1865 21733
spec 11633 112 11634
spec 21734 51 21735
mp 495 21736 2658
mp 503 21737 2658
mp 2069 11628 21738
intro 21739
dne 21740
intro 21741
mp 504 2658 21742
= 113 0
imp 21744 89
all 21745
imp 21746 89
imp 1117 315
imp 945 21748
spec 3792 17 3793
spec 21749 0 21750
mp 499 21751 2658
imp 7703 1117
spec 110 17 2658
spec 21753 0 21754
mp 505 21755 2658
mp 21747 21752 21756
mp 1302 3762 21757
intro 21758
dne 21759
intro 21760
mp 506 2658 21761
spec 574 1 2658
mp 463 14001 2658
intro 21764
mp 466 12266 21765
intro 21766
mp 469 21763 21767
intro 21768
intro 21769
intro 21770
mp 578 21762 21771
intro 21772
mp 581 21743 21773
intro 21774
intro 21775
intro 21776
intro 21777
intro 21778
intro 21779
gen 21780
gen 21781
gen 21782
gen 21783
mp 593 21732 21784
intro 21785
gen 11177
mp 491 21786 21787
intro 21788
mp 477 2658 2658
intro 21790
intro 21791
mp 479 2658 21792
intro 21793
dne 21794
mp 474 2658 2658
intro 21796
intro 21797
mp 476 21795 21798
intro 21799
dne 21800
mp 390 21801 2658
mp 394 21802 2658
intro 21803
intro 21804
intro 21805
gen 21806
gen 21807
gen 21808
mp 486 21789 21809
intro 21810
imp 709 287
imp 21812 89
imp 21813 89
imp 243 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
= 7 2256
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
imp 315 21827
imp 21828 89
imp 21829 89
imp 21822 21830
imp 21831 89
spec 373 51 2658
spec 298 5 2658
mp 21822 2658 21834
refl 229
law 21836
subst 2257 229 5 16629 21837
subst 186 5 229 21838 2658
mp 21826 13891 21839
intro 21840
mp 21829 21835 21841
intro 21842
mp 21832 21833 21843
intro 21844
intro 21845
intro 21846
mp 377 11249 21847
intro 21848
mp 380 11627 21849
intro 21850
intro 21851
gen 21852
gen 21853
mp 386 21811 21854
intro 21855
= 51 236
imp 21857 89
all 21858
imp 21859 89
imp 21860 89
imp 234 21861
imp 21862 89
= 51 255
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
imp 253 21868
imp 21869 89
s 459
+ 21871 1
= 21872 269
imp 21873 89
all 21874
imp 21875 89
+ 274 459
= 51 21877
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
imp 21876 21882
imp 21883 89
imp 21870 21884
imp 247 21885
all 21886
all 21887
imp 21863 89
imp 21888 21889
imp 21890 89
imp 21891 89
imp 21863 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
spec 296 51 2658
s 17312
= 228 21899
imp 21900 89
all 21901
imp 21902 89
* 1 21899
+ 21904 51
= 51 21905
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
imp 21903 21910
imp 21911 89
* 168 51
s 21913
= 7 21914
imp 21915 89
all 21916
imp 21917 89
* 1 21914
+ 21919 5
= 51 21920
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 21918 21925
imp 21926 89
+ 19938 1
* 267 51
s 21929
= 21928 21930
imp 21931 89
all 21932
imp 21933 89
* 1 21930
+ 21935 362
= 51 21936
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
imp 21934 21941
imp 21942 89
imp 21927 21943
imp 247 21944
all 21945
all 21946
imp 21912 89
imp 21947 21948
imp 21949 89
imp 21950 89
imp 21912 21951
imp 21952 89
spec 21895 51 2658
+ 227 0
= 21955 21899
spec 21901 0 2658
= 21955 1
= 1 21899
= 21899 1
= 21899 193
refl 21899
law 21962
subst 21961 17312 51 17327 21963
subst 21960 227 5537 5586 21964
subst 21959 21899 5537 21965 21963
+ 5537 0
add0 5537
law 21968
= 21955 10677
refl 21955
law 21971
subst 21970 227 5537 5586 21972
subst 21958 21967 5537 21969 21973
subst 21958 5537 21899 21966 21974
mp 21956 21957 21975
intro 21976
mp 21903 2658 21977
* 0 21899
+ 21979 51
= 51 21980
spec 21907 0 2658
= 1 21980
= 21980 1
= 21980 8004
= 21979 1
* 0 5537
spec 49 5537 2658
= 21979 48
refl 21979
law 21990
subst 21989 21899 5537 21965 21991
subst 21986 21987 0 21988 21992
refl 21980
law 21994
subst 21985 21979 0 21993 21995
subst 21984 8002 51 8003 21996
subst 21983 21980 51 21997 21995
mp 21981 21982 21998
intro 21999
mp 21909 21978 22000
intro 22001
mp 21912 2658 22002
mp 21947 2658 13996
mp 21912 22004 22002
intro 22005
mp 21950 22003 22006
intro 22007
mp 21953 21954 22008
intro 22009
mp 21897 21898 22010
intro 22011
gen 22012
mp 299 21856 22013
intro 22014
mp 186 2658 7126
intro 22016
dne 22017
intro 22018
gen 22019
gen 22020
mp 226 22015 22021
intro 22022
imp 1688 89
spec 209 5 17024
imp 912 458
spec 206 5 2658
spec 22026 1 22027
mp 200 22028 2658
mp 204 22025 22029
spec 19493 1 19494
subst 1688 1 5 2658 5390
mp 104 22031 22032
mp 108 2658 22033
intro 22034
mp 22024 22030 22035
intro 22036
gen 22037
gen 22038
mp 222 22023 22039
intro 22040
spec 13983 1 13984
spec 16810 5 22042
spec 12864 1 12865
mp 108 22044 2658
mp 187 22045 2658
mp 186 22043 22046
mp 204 22047 2658
mp 13969 13970 22048
intro 22049
dne 22050
intro 22051
intro 22052
gen 22053
gen 22054
mp 215 22041 22055
intro 22056
spec 838 1 2658
+ 427 5
= 22059 1
= 1 133
refl 135
law 22062
subst 22061 135 17 2658 22063
subst 1387 17 135 22064 9933
= 22059 128
+ 51 7305
+ 112 193
+ 127 6
= 1 22069
= 22069 1
+ 127 5614
= 22072 1
+ 51 7267
= 22074 311
spec 15632 1 15633
refl 9442
law 22077
subst 22075 113 7305 22076 22078
+ 127 311
+ 51 128
= 22080 22081
spec 15644 51 15645
spec 22082 1 22083
subst 22073 9442 22067 22079 22084
= 22069 128
refl 22068
law 22087
subst 22086 193 311 17771 22088
subst 22071 9441 22067 22085 22089
subst 22070 22068 22067 22090 22088
+ 9388 1
+ 9439 5
= 22093 1
+ 9439 1
= 22095 22081
spec 17193 112 17194
spec 22096 1 22097
subst 22094 9442 22067 22079 22098
= 22059 13
refl 337
law 22101
subst 22100 336 9388 16217 22102
subst 22060 22092 22067 22099 22103
subst 22060 22067 22068 22091 22104
subst 22066 193 5 11292 22105
subst 22060 135 17 22065 22106
mp 1942 22058 22107
intro 22108
mp 840 2658 22109
intro 22110
gen 22111
mp 196 11487 22112
intro 22113
dne 22114
mp 1945 2658 22115
intro 22116
= 112 113
subst 22118 0 1 8586 9145
subst 7703 25 5 2658 22119
mp 37 2658 22120
intro 22121
dne 22122
mp 1945 2658 22123
intro 22124
mp 192 22117 22125
intro 22126
dne 22127
mp 1945 2658 22128
intro 22129
gen 22130
mp 107 2658 22131
intro 22132
dne 22133
intro 22134
intro 22135
gen 22136
gen 22137
mp 211 22057 22138
intro 22139
= 8 168
imp 22141 89
all 22142
imp 22143 89
imp 223 22144
all 22145
imp 206 22146
all 22147
imp 97 89
imp 22149 1306
all 22150
ind 206
mp 97 2658 6701
intro 22153
dne 22154
intro 22155
gen 22156
mp 22151 22152 22157
= 25 336
imp 22159 89
all 22160
imp 22161 89
spec 175 1 2658
spec 174 17 22163
imp 11570 562
spec 22165 1 2658
imp 1117 10872
spec 175 17 2658
spec 22167 1 22168
mp 121 22169 2658
subst 1949 193 5 11292 22170
mp 1945 2658 22171
intro 22172
mp 912 22166 22173
mp 458 22164 22174
subst 11815 193 5 11292 22175
mp 22162 2658 22176
intro 22177
gen 22178
mp 196 11487 22179
intro 22180
dne 22181
mp 22144 2658 22182
intro 22183
spec 97 6 2658
subst 1263 0 1 8586 22185
mp 22144 2658 22186
intro 22187
mp 192 22184 22188
intro 22189
dne 22190
intro 22191
gen 22192
intro 22193
gen 22194
mp 22148 22158 22195
mp 207 22140 22196
intro 22197
= 193 0
imp 22199 89
= 6 193
imp 22201 89
all 22202
imp 22203 89
imp 22200 22204
imp 198 22205
all 22206
imp 304 89
= 0 193
imp 22209 89
all 22210
imp 22211 89
imp 22208 22212
ind 198
mp 304 2658 3830
intro 22215
dne 22216
intro 22217
mp 22213 22214 22218
= 193 193
spec 22202 1 2658
refl 193
law 22222
mp 22220 22221 22223
intro 22224
intro 22225
intro 22226
gen 22227
mp 22207 22219 22228
mp 199 22198 22229
intro 22230
mp 186 22043 2658
spec 110 1 2658
spec 109 5 22233
subst 1406 5 1 2658 9312
mp 1688 22234 22235
mp 204 22232 22236
mp 13969 13970 22237
intro 22238
intro 22239
gen 22240
gen 22241
mp 190 22231 22242
intro 22243
nz 1
law 22245
+ 5 193
= 22247 7334
+ 1 6
= 22249 10677
imp 22250 1254
+ 1 168
= 22252 13
= 168 5
imp 22253 22254
all 22255
spec 46 193 2658
spec 22256 0 22257
spec 22251 5 22258
+ 17 6
= 22260 1
= 1 7336
refl 7334
law 22263
subst 22262 7334 5 7340 22264
subst 17729 5 7334 22265 2658
+ 17 5614
= 22267 1
+ 17 311
= 22269 17738
spec 15486 51 15487
spec 22270 1 22271
subst 22268 16671 17726 17736 22272
= 22260 25
refl 22247
law 22275
subst 22274 193 311 17771 22276
subst 22261 16670 17726 22273 22277
subst 22261 17726 7 17748 22278
subst 22261 7 7334 22266 22279
mp 22248 22259 22280
mp 22199 22246 22281
mp 89 2658 22282
intro 22283
gen 22284
mp 179 2658 22285
intro 22286
dne 22287
intro 22288
gen 22289
mp 182 22244 22290
intro 22291
spec 10894 1 2658
= 7433 193
= 1 135
refl 25
law 22296
subst 22295 25 5 2658 22297
subst 1406 5 25 22298 9312
= 7433 1
+ 51 42
s 25
= 1 7434
= 7434 1
+ 42 51
+ 5 112
+ 22306 51
= 22307 1
+ 1 7301
spec 16672 17 16674
+ 1 7331
+ 5 9415
= 22312 8
refl 22311
law 22314
subst 22313 7331 7301 9414 22315
+ 22306 1
= 22317 15484
spec 22 17 15194
spec 22318 51 22319
subst 22308 22311 22309 22316 22320
subst 22308 22309 22301 22310 22321
s 42
= 1 22307
+ 42 0
s 22325
+ 22306 0
s 22327
= 22328 193
add0 42
law 22330
refl 22326
law 22332
subst 22329 22325 42 22331 22333
addS 42 0
law 22335
subst 22308 22326 22323 22334 22336
refl 22305
law 22338
subst 22324 22305 22323 22337 22339
= 7434 193
spec 7306 1 7307
refl 22302
law 22343
subst 22341 25 42 22342 22344
subst 22304 22323 22305 22340 22345
subst 22304 22305 22301 22322 22346
subst 22303 22302 22301 22347 22344
+ 9388 5
= 22349 1
+ 51 135
= 22351 311
refl 17738
law 22353
subst 22352 25 42 22342 22354
= 22092 9442
spec 17193 17 17194
spec 22356 1 22357
subst 22350 17738 22301 22355 22358
= 7433 13
refl 169
law 22361
subst 22360 168 7301 9429 22362
subst 22300 17737 22301 22359 22363
subst 22300 22301 22302 22348 22364
subst 22294 25 5 22299 22365
mp 170 22293 22366
intro 22367
mp 10896 2658 22368
intro 22369
gen 22370
mp 107 2658 22371
intro 22372
dne 22373
intro 22374
gen 22375
gen 22376
mp 176 22292 22377
intro 22378
spec 130 1 2658
+ 113 5
= 22381 18
= 9463 113
= 7267 112
imp 22383 22384
= 13436 8
= 13435 5
imp 22386 22387
all 22388
spec 40 113 2658
spec 22389 17 22390
spec 22385 5 22391
+ 7267 17
= 22393 1
+ 1 22306
+ 133 5
= 1 22396
= 22396 1
+ 9382 5
= 22399 1
+ 5 7305
spec 32 112 15502
+ 17 7267
= 22403 25
refl 15484
law 22405
subst 22404 113 7305 22076 22406
+ 9382 1
+ 17 128
= 22408 22409
spec 15152 112 15153
spec 22410 1 22411
subst 22400 15484 22401 22407 22412
subst 22400 22401 22395 22402 22413
= 22396 13
spec 15632 5 15633
refl 159
law 22417
subst 22415 135 22306 22416 22418
subst 22398 22317 22395 22414 22419
subst 22397 159 22395 22420 22418
+ 7305 5
+ 5 127
+ 22423 17
= 22424 1
+ 1 135
+ 5 133
= 22427 8
refl 22426
law 22429
subst 22428 135 22306 22416 22430
+ 22423 1
= 22432 9445
spec 22 112 15194
spec 22433 5 22434
subst 22425 22426 22395 22431 22435
= 22393 42
refl 22381
law 22438
subst 22437 113 7305 22076 22439
subst 22394 22422 22395 22436 22440
subst 22394 22395 159 22421 22441
subst 22394 159 18 2658 22442
mp 22382 22392 22443
mp 114 22380 22444
intro 22445
mp 132 2658 22446
intro 22447
gen 22448
mp 162 2658 22449
intro 22450
dne 22451
intro 22452
gen 22453
gen 22454
gen 22455
mp 167 22379 22456
intro 22457
= 6968 146
imp 22459 89
all 22460
imp 22461 89
= 20019 1775
imp 22463 89
all 22464
imp 22465 89
+ 362 3088
+ 1775 22467
= 22468 146
spec 22464 22467 2658
+ 12386 64
+ 9237 22471
= 22472 798
= 1 15041
refl 1037
law 22475
subst 22474 1037 127 2658 22476
subst 1561 127 1037 22477 6180
* 15041 5
+ 12386 22479
+ 9237 22480
* 15041 1
= 22481 22482
= 1 7267
refl 113
law 22485
subst 22484 113 17 2658 22486
subst 1387 17 113 22487 9933
= 22481 1
+ 362 1219
+ 8181 22490
+ 64 22491
* 1037 113
* 15041 7267
= 1 22494
= 22494 1
+ 5 263
* 22497 7305
+ 17 402
* 22499 22423
= 22500 1
+ 64 362
+ 8181 1219
+ 22502 22503
+ 1307 12386
+ 691 12294
+ 22505 22506
= 22507 1
+ 362 22503
+ 64 22509
+ 12386 22506
+ 1307 22511
= 22512 7198
+ 12386 8164
+ 691 17178
= 22514 22515
spec 18178 8181 18179
spec 22516 1219 22517
refl 22510
law 22519
subst 22513 22509 22491 22518 22520
+ 22505 1
+ 1307 17178
= 22522 22523
spec 16002 362 16003
spec 22524 22503 22525
subst 22508 22510 22492 22521 22526
* 5 7305
* 263 7305
+ 22528 22529
* 17 22423
* 402 22423
+ 22531 22532
= 22533 1
+ 22502 22529
+ 22505 22532
= 22536 22522
= 22532 1
+ 7543 1775
+ 7743 9237
= 22540 1
+ 8181 1775
+ 691 9237
= 22543 8164
spec 15715 112 15716
refl 22542
law 22546
subst 22544 1775 1219 22545 22547
+ 1 9237
= 22540 22549
refl 22539
law 22551
subst 22550 7543 8181 15717 22552
subst 22541 22542 22503 22548 22553
* 402 8
+ 7743 15714
= 22555 22556
* 316 8
+ 1535 10356
= 22558 22559
all 22560
spec 74 263 2658
spec 22561 1 22562
spec 22557 112 22563
subst 22538 22539 22503 22554 22564
refl 22535
law 22566
subst 22537 22529 22503 22565 22567
+ 1 22532
= 22533 22569
= 22531 1
+ 59 362
+ 69 12386
= 22573 18015
refl 22572
law 22575
subst 22574 59 64 17234 22576
spec 15261 1 15262
spec 72 112 22578
subst 22571 22572 22502 22577 22579
refl 22530
law 22581
subst 22570 22528 22502 22580 22582
subst 22534 22535 22504 22568 22583
* 22499 1
+ 70 15714
= 22585 22586
* 135 1
+ 882 59
= 22588 22589
all 22590
spec 80 5 2658
spec 22591 263 22592
spec 22587 7305 22593
subst 22501 22530 22504 22584 22594
subst 22501 22504 22492 22527 22595
* 22497 113
* 22499 7267
= 22598 22585
refl 22597
law 22600
subst 22599 113 7305 22076 22601
* 1 7267
= 22494 22603
spec 15353 5 15354
refl 22493
law 22606
subst 22604 1037 22497 22605 22607
subst 22496 22597 22498 22602 22608
subst 22496 22498 22492 22596 22609
subst 22495 22493 22492 22610 22607
+ 8181 362
+ 64 22612
+ 1219 22613
+ 691 12386
+ 1307 22615
+ 12294 22616
= 22617 1
+ 1219 22612
+ 64 22619
+ 12294 22615
+ 1307 22621
= 22622 7198
= 22621 1
+ 1219 362
+ 8181 22625
+ 12294 12386
+ 691 22627
= 22628 8164
+ 12294 1
+ 1 12294
= 22630 22631
spec 15 1219 2658
spec 22632 362 22633
refl 22626
law 22635
subst 22629 22625 22490 22634 22636
+ 12294 8164
+ 691 22630
= 22638 22639
+ 12321 8
+ 12321 1
+ 5 22642
= 22641 22643
all 22644
spec 34 1219 2658
spec 22645 8181 22646
spec 22640 362 22647
subst 22624 22626 22491 22637 22648
refl 22620
law 22650
subst 22623 22619 22491 22649 22651
+ 12294 7198
+ 1307 22630
= 22653 22654
spec 22645 64 22646
spec 22655 22612 22656
subst 22618 22620 22492 22652 22657
* 1037 1
+ 362 22659
+ 1219 22660
+ 12294 22480
= 22662 22630
= 22480 1
+ 64 8181
+ 362 22665
+ 1307 691
+ 12386 22667
= 22668 1
+ 362 8181
+ 64 22670
+ 12386 691
+ 1307 22672
= 22673 7198
spec 18016 8181 18017
refl 22671
law 22676
subst 22674 22670 22612 22675 22677
+ 12386 7198
= 22679 22523
spec 18178 64 18179
spec 22680 8181 22681
subst 22669 22671 22613 22678 22682
= 22480 17178
= 22479 1
* 22497 1
* 22499 5
= 22687 1
+ 59 7543
+ 69 7743
= 22690 1
+ 64 7543
+ 1307 7743
= 22693 7198
refl 22692
law 22695
subst 22694 7543 8181 15717 22696
= 22690 15721
refl 22689
law 22699
subst 22698 59 64 17234 22700
subst 22691 22692 22665 22697 22701
spec 22587 1 22593
subst 22688 22689 22665 22702 22703
= 22479 64
refl 22659
law 22706
subst 22705 1037 22497 22605 22707
subst 22685 22686 22665 22704 22708
refl 22660
law 22710
subst 22684 22659 22665 22709 22711
subst 22664 22666 22613 22683 22712
refl 22661
law 22714
subst 22663 22660 22613 22713 22715
+ 1 22480
= 22481 22717
+ 1775 22660
refl 22719
law 22720
subst 22718 1775 1219 22545 22721
subst 22489 22661 22614 22716 22722
subst 22489 22614 22492 22658 22723
subst 22489 22492 22493 22611 22724
subst 22483 113 17 22488 22725
subst 22473 1037 127 22478 22726
mp 22469 22470 22727
intro 22728
mp 22466 2658 22729
intro 22730
gen 22731
mp 116 2658 22732
intro 22733
dne 22734
mp 22462 2658 22735
intro 22736
gen 22737
mp 131 2658 22738
intro 22739
dne 22740
intro 22741
intro 22742
gen 22743
gen 22744
gen 22745
gen 22746
mp 158 22458 22747
intro 22748
+ 7402 1
= 22750 133
imp 22751 89
all 22752
imp 22753 89
+ 1778 1
= 22755 7402
imp 22756 89
all 22757
imp 22758 89
+ 7402 8
= 22760 133
spec 22757 8 2658
+ 1778 18
= 22763 7305
+ 15041 1
= 22763 22765
= 22763 1
+ 5 9436
+ 1 22768
+ 1037 113
+ 15041 7267
= 1 22771
= 22771 1
+ 22497 7305
+ 22499 22423
= 22775 1
+ 1 9436
+ 5 22777
spec 32 9436 15502
+ 263 7305
+ 5 22780
+ 402 22423
+ 17 22782
= 22783 25
= 22782 1
+ 1 7402
+ 5 1778
= 22787 8
spec 15353 112 15354
refl 22786
law 22790
subst 22788 7402 9436 22789 22791
+ 316 8
+ 5 3195
= 22793 22794
all 22795
spec 34 263 2658
spec 22796 1 22797
spec 9406 112 22798
subst 22785 22786 22777 22792 22799
refl 22781
law 22801
subst 22784 22780 22777 22800 22802
+ 22499 1
+ 17 3189
= 22804 22805
spec 15152 263 15153
spec 22806 7305 22807
subst 22776 22781 22778 22803 22808
subst 22776 22778 22769 22779 22809
+ 22497 113
+ 22499 7267
= 22812 22804
refl 22811
law 22814
subst 22813 113 7305 22076 22815
+ 1 7267
= 22771 22817
refl 22770
law 22819
subst 22818 1037 22497 22605 22820
subst 22773 22811 22774 22816 22821
subst 22773 22774 22769 22810 22822
subst 22772 22770 22769 22823 22820
+ 9436 13
+ 127 402
+ 22826 15203
= 22827 1
+ 1 22497
+ 112 22829
+ 5 22499
+ 127 22831
= 22832 1
+ 112 22497
+ 1 22834
+ 127 22499
+ 5 22836
= 22837 8
+ 127 25
= 22839 22409
spec 15644 5 15645
spec 22840 263 22841
refl 22835
law 22843
subst 22838 22834 22768 22842 22844
spec 9446 22497 15652
subst 22833 22835 22769 22845 22846
+ 263 13
+ 112 22848
+ 402 15203
+ 127 22850
= 22851 128
= 22850 1
+ 1 1037
+ 5 15041
= 22855 8
refl 22854
law 22857
subst 22856 1037 22497 22605 22858
spec 9406 5 22798
subst 22853 22854 22829 22859 22860
refl 22849
law 22862
subst 22852 22848 22829 22861 22863
+ 22826 1
+ 127 3189
= 22865 22866
+ 1037 1
= 22868 15641
all 22869
spec 23 112 2658
spec 22870 263 22871
spec 22867 13 22872
subst 22828 22849 22830 22864 22873
subst 22828 22830 22769 22847 22874
+ 9436 8
+ 22826 18
= 22877 22865
refl 22876
law 22879
subst 22878 8 13 15444 22880
+ 1 18
= 22763 22882
refl 22760
law 22884
subst 22883 7402 9436 22789 22885
subst 22767 22876 22825 22881 22886
subst 22767 22825 22769 22875 22887
subst 22767 22769 22770 22824 22888
subst 22766 113 17 22488 22889
subst 22764 1037 127 22478 22890
mp 22761 22762 22891
intro 22892
mp 22759 2658 22893
intro 22894
gen 22895
mp 116 2658 22896
intro 22897
dne 22898
mp 22754 2658 22899
intro 22900
gen 22901
mp 131 2658 22902
intro 22903
dne 22904
intro 22905
intro 22906
gen 22907
gen 22908
gen 22909
gen 22910
mp 145 22749 22911
intro 22912
= 9444 17
spec 10886 8 2658
+ 263 18
= 22916 1
= 22916 13
= 1 13435
subst 22919 7267 112 2658 13565
refl 112
law 22921
subst 3451 112 7267 22920 22922
+ 1 22423
+ 13435 5
= 1 22925
= 22925 1
+ 13729 5
= 22928 1
+ 5 11003
spec 32 127 15502
+ 17 1037
= 22932 25
spec 9395 1 9396
refl 9445
law 22935
subst 22933 128 11003 22934 22936
+ 13729 1
+ 17 1866
= 22938 22939
spec 15152 127 15153
spec 22940 1 22941
subst 22929 9445 22930 22937 22942
subst 22929 22930 22924 22931 22943
= 22925 13
spec 9395 5 9396
refl 9463
law 22947
subst 22945 7267 22423 22946 22948
subst 22927 22432 22924 22944 22949
subst 22926 9463 22924 22950 22948
+ 127 13
+ 263 15203
= 22953 1
+ 5 13435
= 22955 8
refl 22817
law 22957
subst 22956 7267 22423 22946 22958
spec 9407 1 9408
spec 15643 5 22960
subst 22954 22817 22924 22959 22961
= 22916 1866
refl 9444
law 22964
subst 22963 8 13 15444 22965
subst 22917 22952 22924 22962 22966
subst 22917 22924 9463 22951 22967
subst 22918 7267 112 22923 22968
subst 22917 113 17 22488 22969
mp 22914 22915 22970
intro 22971
mp 10888 2658 22972
intro 22973
gen 22974
mp 116 2658 22975
intro 22976
dne 22977
mp 3175 2658 22978
intro 22979
gen 22980
mp 116 2658 22981
intro 22982
dne 22983
intro 22984
intro 22985
gen 22986
gen 22987
gen 22988
mp 126 22913 22989
intro 22990
= 7334 1
spec 106 0 2658
= 7336 1
subst 22994 5 1 2658 7340
mp 22992 22993 22995
intro 22996
intro 22997
gen 22998
gen 22999
mp 111 22991 23000
intro 23001
= 8004 193
spec 100 51 2658
= 1 6
subst 23005 193 311 17771 22223
subst 17757 311 193 23006 17755
mp 23003 23004 23007
intro 23008
gen 23009
mp 103 23002 23010
intro 23011
spec 95 1 2658
mp 3 23013 7651
intro 23014
gen 23015
mp 98 23012 23016
intro 23017
= 10677 1
spec 90 0 2658
mp 23019 23020 17761
intro 23021
gen 23022
mp 93 23018 23023
intro 23024
* 69 193
* 5 193
* 17 23027
= 23026 23028
imp 84 23029
all 23030
* 59 0
* 5 8010
= 23032 23033
ind 84
* 69 0
= 23036 1
= 10066 70
= 1 10668
mul0 1
law 23040
refl 8010
law 23042
subst 23039 8010 0 23041 23043
refl 10668
law 23045
subst 23038 0 8010 23044 23046
= 1 10066
subst 23048 10668 0 10680 23046
subst 3474 10668 23033 23047 23049
mul0 59
law 23051
subst 23037 0 23033 23050 23052
mp 23034 23035 23053
* 934 6
= 23055 1
+ 82 69
* 934 5
+ 23058 934
= 23059 1
+ 83 69
+ 18427 934
= 23062 1
+ 59 5
* 17 23064
+ 69 17
* 112 23066
= 23067 882
= 1 2020
mulS 5 1
law 23070
refl 23027
law 23072
subst 23069 23027 23064 23071 23073
refl 23065
law 23075
subst 23068 23064 23027 23074 23076
= 1 23067
* 112 1343
+ 18427 882
= 23079 23080
spec 5565 59 5566
spec 23081 5 23082
subst 23078 23065 23061 23083 23076
subst 23063 23065 23028 23077 23084
= 23059 7316
refl 23057
law 23087
subst 23086 82 83 2658 23088
subst 23060 23061 23028 23085 23089
mulS 69 1
law 23091
subst 23056 23057 23028 23090 23092
intro 23093
gen 23094
mp 23031 23054 23095
gen 23096
gen 23097
mp 87 23025 23098
intro 23099
* 7274 5
= 23101 1
* 1 18
* 5 7274
= 23104 1
+ 7655 64
+ 362 1307
= 23107 1
+ 70 64
+ 148 1307
= 23110 1604
spec 66 1 2658
spec 65 5 23112
refl 23109
law 23114
subst 23111 64 59 23113 23115
= 23107 7188
spec 65 17 23112
refl 23106
law 23119
subst 23117 7655 70 23118 23120
subst 23108 23109 77 23116 23121
* 5 113
+ 362 59
= 23123 23124
spec 73 17 15297
spec 23125 5 23126
subst 23105 23106 77 23122 23127
* 7274 1
* 1 7274
= 23129 23130
spec 66 18 2658
spec 23131 1 23132
subst 23102 23103 77 23128 23133
gen 23134
gen 23135
gen 23136
mp 81 23100 23137
intro 23138
* 17 22247
* 17 193
+ 69 23141
= 23140 23142
imp 72 23143
all 23144
* 5 10677
+ 59 10668
= 23146 23147
ind 72
* 17 7334
= 23150 1
= 69 1
+ 59 0
+ 69 0
= 23154 1343
refl 23153
law 23156
subst 23155 0 10668 23049 23157
= 1 23154
add0 59
law 23160
subst 23159 23153 59 23161 23157
subst 23152 23153 23147 23158 23162
= 23150 70
refl 23146
law 23165
subst 23164 10677 1 17761 23166
subst 23151 59 23147 23163 23167
mp 23148 23149 23168
* 112 22260
= 23170 1
* 17 9
s 18
* 112 23173
= 23174 1
+ 68 17
* 112 18
+ 23177 112
= 23178 1
+ 71 17
+ 934 148
+ 23181 112
= 23182 1
+ 70 17
+ 69 23184
+ 148 112
+ 934 23186
= 23187 1361
* 112 6
= 1 23189
mulS 17 1
law 23191
refl 23141
law 23193
subst 23190 23141 23184 23192 23194
refl 23185
law 23196
subst 23188 23184 23141 23195 23197
+ 23181 1
+ 934 1604
= 23199 23200
+ 7707 1
+ 1429 8
= 23202 23203
all 23204
spec 23 69 2658
spec 23205 70 23206
spec 23201 17 23207
subst 23183 23185 23142 23198 23208
= 23178 7305
refl 23176
law 23211
subst 23210 68 71 2658 23212
subst 23179 23180 23142 23209 23213
mulS 17 8
law 23215
subst 23175 23176 23142 23214 23216
= 23170 882
addS 5 1
law 23219
refl 23140
law 23221
subst 23218 22247 9 23220 23222
subst 23171 23172 23142 23217 23223
intro 23224
gen 23225
mp 23145 23169 23226
gen 23227
gen 23228
mp 75 23139 23229
intro 23230
= 23027 20655
imp 65 23232
all 23233
= 8010 48
ind 65
= 10668 1
= 1 7653
spec 49 1 2658
refl 48
law 23240
subst 23238 48 0 23239 23241
subst 23237 0 48 23242 23041
mp 23235 23236 23243
= 2020 1
= 23066 1
+ 64 5
* 6 17
= 1 23248
spec 62 1 2658
spec 61 5 23250
refl 20655
law 23252
subst 23249 20655 23247 23251 23253
= 23066 42
refl 23064
law 23256
subst 23255 59 64 2658 23257
subst 23246 23247 20655 23254 23258
subst 23245 23064 20655 23259 23071
intro 23260
gen 23261
mp 23234 23244 23262
gen 23263
mp 67 23231 23264
intro 23265
* 6 193
+ 23027 193
= 23267 23268
imp 61 23269
all 23270
+ 8010 0
= 20790 23272
ind 61
= 20794 1
= 1 10669
add0 8010
law 23277
refl 23272
law 23279
subst 23276 23272 8010 23278 23280
subst 3474 8010 23272 23281 23044
subst 23275 0 23272 23282 20798
mp 23273 23274 23283
* 168 6
= 23285 1
+ 10909 168
= 23287 1
+ 60 6
+ 69 5
+ 23290 168
= 23291 1
+ 60 5
s 23293
+ 23290 17
s 23295
= 23296 1
+ 23064 1
s 23298
+ 23066 5
s 23300
= 23301 1
+ 23064 193
+ 23066 6
= 23304 22249
refl 23303
law 23306
subst 23305 23064 23027 23074 23307
= 1 23304
addS 23064 1
law 23310
subst 23309 23303 23299 23311 23307
subst 23302 23303 23268 23308 23312
= 23296 193
+ 23290 1
+ 1343 5
= 23315 23316
+ 1020 1
+ 1361 5
= 23318 23319
all 23320
spec 29 59 2658
spec 23321 1 23322
spec 23317 5 23323
refl 23294
law 23325
subst 23314 23293 23298 23324 23326
subst 23297 23299 23268 23313 23327
addS 60 5
law 23329
subst 23292 23294 23268 23328 23330
= 23287 22252
subst 23332 58 60 2658 20916
subst 23288 23289 23268 23331 23333
mulS 6 1
law 23335
subst 23286 20914 23268 23334 23336
intro 23337
gen 23338
mp 23271 23284 23339
gen 23340
mp 63 23266 23341
intro 23342
* 51 193
= 23344 193
imp 56 23345
all 23346
* 51 0
= 23348 0
ind 56
mul0 51
law 23351
mp 23349 23350 23352
* 51 6
= 23354 1
+ 55 51
+ 229 51
= 23357 1
+ 55 0
s 23359
+ 229 0
s 23361
= 23362 1
subst 19778 55 1 2658 19780
= 23362 193
add0 55
law 23366
refl 23360
law 23368
subst 23365 23359 55 23367 23369
subst 23363 19771 193 23364 23370
addS 55 0
law 23372
subst 23358 23360 193 23371 23373
mulS 51 1
law 23375
subst 23355 23356 193 23374 23376
intro 23377
gen 23378
mp 23347 23353 23379
mp 57 23343 23380
intro 23381
= 15245 1
+ 8010 1
+ 10668 5
= 23385 1
= 23385 13
refl 23384
law 23388
subst 23387 8010 0 23041 23389
subst 23386 2 1 7651 23390
mulS 1 0
law 23392
subst 23383 23384 1 23391 23393
gen 23394
mp 54 23382 23395
intro 23396
* 0 193
= 23398 0
imp 49 23399
all 23400
* 0 0
= 23402 0
ind 49
mul0 0
law 23405
mp 23403 23404 23406
* 0 6
= 23408 1
+ 48 0
+ 7653 0
= 23411 1
add0 48
law 23413
subst 23412 48 0 2658 23414
mulS 0 1
law 23416
subst 23409 23410 0 23415 23417
intro 23418
gen 23419
mp 23401 23407 23420
mp 50 23397 23421
intro 23422
= 113 25
imp 23424 9923
= 128 8
imp 23426 7725
all 23427
spec 40 17 2658
spec 23428 5 23429
spec 23425 1 23430
= 135 1
= 22306 1
spec 14 5 17754
subst 23433 13 8 23434 2658
subst 23432 42 8 23435 22342
mp 36 23431 23436
intro 23437
gen 23438
gen 23439
gen 23440
mp 47 23423 23441
intro 23442
+ 17 193
= 23444 22247
imp 23445 37
imp 38 23446
all 23447
= 7334 10677
imp 23449 104
ind 38
subst 22994 10677 1 17761 2658
subst 1446 7334 1 23452 22265
intro 23453
mp 23450 23451 23454
= 22302 9
inj 25 8
law 23457
+ 112 6
= 23459 1
subst 23460 22247 9 23220 2658
= 1 23459
addS 17 1
law 23463
refl 23444
law 23465
subst 23462 23444 22302 23464 23466
subst 22304 23444 9 23461 23467
mp 23456 23458 23468
mp 36 2658 23469
intro 23470
intro 23471
gen 23472
mp 23448 23455 23473
gen 23474
gen 23475
mp 41 23443 23476
intro 23477
+ 112 18
= 23479 1
+ 7274 5
= 23481 1
+ 15203 1
+ 17 112
+ 23484 1
= 23485 15919
spec 15152 17 15153
spec 23486 1 23487
= 23481 13
spec 7306 5 7307
refl 19
law 23491
subst 23489 18 15203 23490 23492
subst 23482 23483 31 23488 23493
= 1 23481
+ 7274 1
= 23496 15918
spec 9465 5 9466
spec 23497 1 23498
subst 23495 19 20 23499 23492
subst 23480 19 31 23494 23500
gen 23501
gen 23502
gen 23503
mp 35 23478 23504
intro 23505
+ 17 13
+ 135 17
= 1 23508
spec 9465 1 9466
spec 15151 5 23510
refl 26
law 23512
subst 23509 26 23507 23511 23513
= 23479 113
refl 20
law 23516
subst 23515 8 13 15444 23517
subst 23480 23507 26 23514 23518
subst 23482 20 26 23519 23499
gen 23520
gen 23521
gen 23522
mp 30 23506 23523
intro 23524
+ 18 193
+ 17 22247
= 23526 23527
imp 21 23528
all 23529
+ 8 0
+ 5 10677
= 23531 23532
ind 21
+ 18 0
= 23535 1
= 18 25
= 1 7334
refl 10677
law 23539
subst 23538 10677 1 17761 23540
refl 8
law 23542
subst 23537 1 10677 23541 23543
add0 8
law 23545
subst 23536 8 23532 23544 23546
mp 23533 23534 23547
+ 7274 6
= 23549 1
s 19
s 23481
= 23552 1
s 20
s 23479
= 23555 1
+ 17 9
+ 112 23173
= 23558 113
= 1 22260
subst 23560 22247 9 23220 22276
refl 23557
law 23562
subst 23559 9 22247 23561 23563
= 1 23558
addS 17 8
law 23566
subst 23565 23557 23554 23567 23563
subst 23556 23557 23527 23564 23568
= 23552 193
refl 23551
law 23571
subst 23570 19 20 2658 23572
subst 23553 23554 23527 23569 23573
addS 18 1
law 23575
subst 23550 23551 23527 23574 23576
intro 23577
gen 23578
mp 23530 23548 23579
gen 23580
gen 23581
mp 24 23525 23582
intro 23583
= 22247 17721
imp 14 23585
all 23586
= 10677 2
ind 14
+ 0 5
= 1 23590
refl 2
law 23592
subst 23591 2 1 7651 23593
subst 22992 1 2 23594 17761
mp 23588 23589 23595
= 23173 1
s 13
= 1 17724
spec 11 1 2658
spec 10 5 23600
subst 23599 17721 23598 23601 17773
= 23173 193
refl 9
law 23604
subst 23603 8 13 2658 23605
subst 23597 23598 17721 23602 23606
subst 22261 9 17721 23607 23220
intro 23608
gen 23609
mp 23587 23596 23610
gen 23611
mp 16 23584 23612
intro 23613
+ 6 193
s 22247
= 23615 23616
imp 10 23617
all 23618
+ 193 0
= 23620 17758
ind 10
+ 6 0
= 23623 1
subst 22201 1 10677 23541 22223
add0 193
law 23626
subst 23624 193 17758 23625 23627
mp 23621 23622 23628
+ 168 6
= 23630 1
s 7
s 17727
= 23633 1
s 9
s 23173
= 23636 193
refl 23635
law 23638
subst 23637 9 22247 23561 23639
= 23633 193
refl 23632
law 23642
subst 23641 7 9 2658 23643
subst 23634 23635 23616 23640 23644
addS 6 1
law 23646
subst 23631 23632 23616 23645 23647
intro 23648
gen 23649
mp 23619 23629 23650
gen 23651
mp 12 23614 23652
intro 23653
+ 0 193
= 23655 193
imp 3 23656
all 23657
= 10674 0
ind 3
mp 23659 23660 10676
+ 0 6
= 23662 1
s 2
s 23590
= 23665 193
refl 23664
law 23667
subst 23666 2 1 2658 23668
addS 0 1
law 23670
subst 23663 23664 193 23669 23671
intro 23672
gen 23673
mp 23658 23661 23674
mp 4 23654 23675"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n2 + n3)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n2 + n3)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n2 + n3)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = (n1 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) → (((((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n6) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n4)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n2 + n3))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n2 + n3)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n2 + n3)) * n9))) + n6)))))))) → ((∃ n8 : Nat, (((Nat.succ n0) + n8) = n4)) → ((∃ n8 : Nat, (((Nat.succ n1) + n8) = n5)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = (n1 * n4)))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n0))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) ∧ (((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))))))))))))))))))))))) → (∃ n8 : Nat, (((Nat.succ n7) + n8) = n6)))))))))))))))) :=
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
