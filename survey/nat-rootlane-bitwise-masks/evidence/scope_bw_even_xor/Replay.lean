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
v n12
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
v n9
s 72
+ 73 3
v n10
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
v n6
= 104 0
v n5
= 106 0
imp 105 107
+ 1 3
v n7
= 109 110
imp 111 9
all 112
imp 113 9
v n8
= 31 115
imp 116 9
all 117
imp 118 9
* 110 104
+ 120 3
v n11
= 121 122
imp 123 9
imp 119 124
imp 125 9
imp 126 9
all 127
imp 128 9
imp 114 129
imp 130 9
imp 108 131
imp 132 9
= 39 0
imp 105 134
* 110 106
+ 136 3
= 137 75
imp 138 9
imp 119 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 114 144
imp 145 9
imp 135 146
imp 147 9
= 32 0
imp 105 149
* 110 39
+ 151 3
= 152 72
imp 153 9
imp 119 154
imp 155 9
imp 156 9
all 157
imp 158 9
imp 114 159
imp 160 9
imp 150 161
imp 162 9
= 2 0
= 13 106
imp 164 165
= 109 2
imp 167 9
all 168
imp 169 9
s 32
+ 171 3
= 172 2
imp 173 9
all 174
imp 175 9
* 2 3
+ 177 32
= 178 104
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 170 185
imp 186 9
imp 166 187
imp 188 9
= 5 39
imp 164 190
= 24 2
imp 192 9
all 193
imp 194 9
+ 177 13
= 196 106
imp 197 9
all 198
imp 199 9
imp 200 9
imp 195 201
imp 202 9
imp 170 203
imp 204 9
imp 191 205
imp 206 9
= 3 32
imp 164 208
= 31 2
imp 210 9
all 211
imp 212 9
+ 177 5
= 214 39
imp 215 9
all 216
imp 217 9
imp 218 9
imp 213 219
imp 220 9
imp 170 221
imp 222 9
imp 209 223
imp 224 9
= 3 6
imp 107 226
* 1 13
= 3 228
imp 134 229
imp 107 9
imp 134 9
= 13 0
= 5 0
= 3 0
imp 234 235
imp 233 236
imp 232 237
imp 231 238
= 5 1
= 3 1
imp 240 241
imp 233 242
imp 232 243
imp 231 244
= 13 1
imp 234 241
imp 246 247
imp 232 248
imp 231 249
imp 240 235
imp 246 251
imp 232 252
imp 231 253
imp 254 9
imp 250 255
imp 256 9
imp 257 9
imp 245 258
imp 259 9
imp 260 9
imp 239 261
imp 262 9
imp 263 9
imp 230 264
imp 265 9
imp 266 9
imp 227 267
imp 268 9
imp 225 269
imp 207 270
imp 189 271
imp 163 272
imp 148 273
imp 133 274
imp 103 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
all 283
+ 3 3
= 5 285
imp 286 9
all 287
imp 288 9
= 32 285
imp 290 9
all 291
imp 292 9
= 13 285
imp 294 9
all 295
imp 296 9
imp 293 297
imp 297 293
imp 299 9
imp 298 300
imp 301 9
imp 289 302
imp 302 289
imp 304 9
imp 303 305
imp 306 9
imp 284 307
all 308
all 309
all 310"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 1 1
= 5 215
imp 216 83
all 217
imp 218 83
s 51
* 220 1
= 221 5
imp 222 83
all 223
imp 224 83
imp 219 225
imp 225 219
imp 227 83
imp 226 228
imp 229 83
all 230
= 8 0
imp 232 83
all 233
imp 234 83
imp 235 190
all 236
* 111 1
= 238 17
imp 239 83
all 240
imp 241 83
= 238 18
imp 243 83
all 244
imp 245 83
= 238 5
imp 247 83
all 248
imp 249 83
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 147
+ 0 238
= 261 262
imp 263 83
all 264
imp 265 83
imp 266 83
all 267
imp 268 83
= 70 5
imp 270 83
all 271
imp 272 83
imp 269 273
all 274
all 275
v n5
* 277 5
+ 126 278
* 277 1
+ 111 280
= 279 281
imp 282 83
all 283
imp 284 83
imp 285 83
all 286
imp 287 83
+ 111 278
+ 17 280
= 289 290
imp 291 83
all 292
imp 293 83
imp 294 83
all 295
imp 296 83
= 279 290
imp 298 83
all 299
imp 300 83
imp 301 83
all 302
imp 303 83
imp 297 304
imp 288 305
all 306
all 307
all 308
all 309
* 126 5
+ 111 311
* 126 1
+ 17 313
= 312 314
imp 315 83
all 316
imp 317 83
imp 318 83
all 319
imp 320 83
+ 17 311
+ 111 313
= 322 323
imp 324 83
all 325
imp 326 83
imp 327 83
all 328
imp 329 83
imp 321 330
all 331
all 332
all 333
imp 273 269
all 335
all 336
+ 51 1
= 338 5
imp 339 83
all 340
imp 341 83
imp 342 196
all 343
= 338 6
imp 345 83
all 346
imp 347 83
all 348
s 111
= 7 350
imp 351 83
all 352
imp 353 83
* 350 1
+ 355 5
= 356 17
imp 357 83
all 358
imp 359 83
imp 360 83
imp 354 361
imp 362 83
imp 363 83
all 364
imp 365 83
all 366
all 367
= 7 111
imp 369 83
all 370
imp 371 83
+ 69 1
= 373 111
imp 374 83
imp 372 375
imp 376 83
imp 377 83
all 378
imp 379 83
imp 380 83
all 381
imp 382 83
imp 342 383
all 384
all 385
= 17 0
= 1 111
imp 387 388
= 338 111
imp 390 83
all 391
imp 392 83
+ 238 5
= 394 126
imp 395 83
all 396
imp 397 83
imp 398 83
imp 372 399
imp 400 83
imp 393 401
imp 402 83
imp 389 403
imp 404 83
imp 377 405
all 406
all 407
all 408
all 409
= 5 0
= 1 17
imp 411 412
= 338 17
imp 414 83
all 415
imp 416 83
= 7 17
imp 418 83
all 419
imp 420 83
+ 70 5
= 422 111
imp 423 83
all 424
imp 425 83
imp 426 83
imp 421 427
imp 428 83
imp 417 429
imp 430 83
imp 413 431
imp 432 83
imp 433 83
all 434
imp 435 83
all 436
all 437
imp 172 107
all 439
all 440
= 220 0
= 1 5
imp 442 443
= 338 220
imp 445 83
all 446
imp 447 83
= 7 220
imp 449 83
all 450
imp 451 83
+ 221 5
= 453 17
imp 454 83
all 455
imp 456 83
imp 457 83
imp 452 458
imp 459 83
imp 448 460
imp 461 83
imp 444 462
imp 463 83
= 1 51
imp 191 465
imp 464 466
all 467
all 468
imp 387 411
= 7 126
imp 471 83
all 472
imp 473 83
* 111 17
+ 475 1
= 476 126
imp 477 83
imp 474 478
imp 479 83
imp 480 83
all 481
imp 482 83
imp 393 483
imp 484 83
imp 470 485
imp 486 83
imp 377 487
all 488
all 489
all 490
all 491
imp 411 190
imp 417 380
imp 494 83
imp 493 495
imp 496 83
imp 497 83
all 498
imp 499 83
all 500
all 501
imp 199 421
all 503
all 504
s 126
+ 506 1
s 277
= 507 508
imp 509 83
all 510
imp 511 83
* 506 5
+ 513 111
= 514 277
* 506 1
+ 516 17
= 517 277
imp 518 203
imp 515 519
imp 512 520
all 521
all 522
all 523
all 524
all 525
all 526
+ 350 1
= 528 277
imp 529 83
all 530
imp 531 83
* 126 111
+ 533 17
= 534 277
imp 535 83
imp 532 536
imp 537 83
= 7 277
imp 539 83
all 540
imp 541 83
+ 311 1
= 543 277
imp 544 83
imp 542 545
imp 546 83
= 111 5
= 17 1
imp 549 83
imp 548 550
imp 551 83
imp 547 552
imp 538 553
all 554
all 555
all 556
all 557
all 558
all 559
imp 405 377
imp 487 561
imp 393 562
all 563
all 564
all 565
all 566
imp 405 374
imp 487 568
all 569
all 570
all 571
all 572
+ 126 238
= 261 574
imp 575 83
all 576
imp 577 83
imp 578 83
all 579
imp 580 83
imp 433 581
all 582
all 583
all 584
= 25 69
imp 586 83
all 587
imp 588 83
imp 342 589
all 590
all 591
imp 191 107
imp 273 593
all 594
all 595
+ 17 126
+ 597 278
+ 17 111
+ 599 280
= 598 600
imp 601 83
all 602
imp 603 83
imp 604 83
all 605
imp 606 83
imp 607 288
all 608
all 609
all 610
all 611
imp 288 607
all 613
all 614
all 615
all 616
+ 111 17
+ 618 313
= 312 619
imp 620 83
all 621
imp 622 83
imp 623 83
all 624
imp 625 83
imp 626 250
imp 250 626
imp 628 83
imp 627 629
imp 630 83
all 631
all 632
all 633
+ 599 1
= 635 5
imp 636 83
all 637
imp 638 83
imp 185 639
imp 321 640
all 641
all 642
all 643
+ 5 111
= 168 645
imp 646 83
all 647
imp 648 83
imp 649 107
imp 321 650
all 651
all 652
all 653
= 168 111
imp 655 83
all 656
imp 657 83
imp 372 103
imp 658 659
imp 321 660
all 661
all 662
all 663
+ 17 238
= 261 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 338 277
imp 695 83
all 696
imp 697 83
= 168 277
imp 699 83
all 700
imp 701 83
+ 280 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 412
+ 280 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 542 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 277 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 387 693
+ 238 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 658 758
imp 759 83
imp 393 760
imp 761 83
imp 752 762
imp 763 83
imp 405 103
imp 764 765
all 766
all 767
all 768
all 769
= 422 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 421 775
imp 776 83
imp 417 777
imp 778 83
imp 493 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 433 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 411 388
= 422 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 421 812
imp 813 83
imp 417 814
imp 815 83
imp 807 816
imp 817 83
imp 818 412
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 464 190
all 826
imp 219 827
imp 827 219
imp 829 83
imp 828 830
imp 831 83
all 832
imp 219 83
imp 464 465
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 220 5
+ 111 843
+ 17 221
= 844 845
imp 846 83
all 847
imp 848 83
imp 849 83
all 850
imp 851 83
= 17 215
imp 853 83
all 854
imp 855 83
imp 856 219
imp 219 856
imp 858 83
imp 857 859
imp 860 83
imp 852 861
imp 861 852
imp 863 83
imp 862 864
imp 865 83
all 866
all 867
+ 132 278
+ 618 280
= 869 870
imp 871 83
all 872
imp 873 83
imp 874 83
all 875
imp 876 83
imp 877 288
all 878
all 879
all 880
all 881
imp 288 877
all 883
all 884
all 885
all 886
= 18 215
imp 888 83
all 889
imp 890 83
imp 891 861
imp 861 891
imp 893 83
imp 892 894
imp 895 83
all 896
all 897
v n8
= 899 0
= 17 126
imp 442 901
= 528 220
imp 903 83
all 904
imp 905 83
+ 221 111
= 907 277
imp 908 83
all 909
imp 910 83
imp 911 83
imp 906 912
imp 913 83
imp 448 914
imp 915 83
imp 902 916
imp 917 83
imp 442 693
= 168 220
imp 920 83
all 921
imp 922 83
+ 221 17
= 924 126
imp 925 83
all 926
imp 927 83
imp 928 83
imp 923 929
imp 930 83
imp 448 931
imp 932 83
imp 919 933
imp 934 83
v n7
* 936 5
= 1 937
imp 692 938
= 111 0
* 728 17
= 1 941
imp 940 942
imp 692 83
imp 940 83
= 1 899
imp 411 946
imp 387 947
imp 945 948
imp 944 949
= 5 51
= 1 936
imp 951 952
imp 387 953
imp 945 954
imp 944 955
= 17 51
= 1 728
imp 411 958
imp 957 959
imp 945 960
imp 944 961
= 1 277
imp 951 963
imp 957 964
imp 945 965
imp 944 966
imp 967 83
imp 962 968
imp 969 83
imp 970 83
imp 956 971
imp 972 83
imp 973 83
imp 950 974
imp 975 83
imp 976 83
imp 943 977
imp 978 83
imp 979 83
imp 939 980
imp 981 83
imp 965 83
imp 960 983
imp 984 83
imp 985 83
imp 954 986
imp 987 83
imp 988 83
imp 948 989
imp 990 83
imp 982 991
imp 935 992
imp 918 993
imp 900 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
all 1003
+ 220 1
* 51 5
s 1006
= 1005 1007
imp 1008 83
all 1009
imp 1010 83
* 1 1007
+ 1012 51
= 17 1013
imp 1014 83
all 1015
imp 1016 83
imp 1017 83
imp 1011 1018
imp 1019 83
= 168 0
imp 1021 83
all 1022
imp 1023 83
* 167 111
s 1025
= 7 1026
imp 1027 83
all 1028
imp 1029 83
* 1 1026
+ 1031 5
= 126 1032
imp 1033 83
all 1034
imp 1035 83
imp 1036 83
imp 1030 1037
imp 1038 83
* 5 277
s 1040
+ 1041 1
s 167
* 1043 111
s 1044
= 1042 1045
imp 1046 83
all 1047
imp 1048 83
* 1 1045
+ 1050 1040
= 126 1051
imp 1052 83
all 1053
imp 1054 83
imp 1055 83
imp 1049 1056
imp 1057 83
imp 1039 1058
imp 1024 1059
all 1060
all 1061
imp 1020 83
imp 1062 1063
imp 1064 83
imp 1065 83
imp 1020 1066
imp 1067 83
imp 1068 83
all 1069
imp 1070 83
imp 1071 83
all 1072
imp 1073 83
all 1074
+ 111 729
+ 17 731
= 1076 1077
imp 1078 83
all 1079
imp 1080 83
imp 1081 83
all 1082
imp 1083 83
+ 277 111
+ 1085 729
+ 132 731
= 1086 1087
imp 1088 83
all 1089
imp 1090 83
imp 1091 83
all 1092
imp 1093 83
imp 1084 1094
imp 739 1095
all 1096
all 1097
all 1098
all 1099
all 1100
+ 277 126
= 111 1102
imp 442 1103
= 507 220
imp 1105 83
all 1106
imp 1107 83
+ 221 126
+ 728 277
= 1109 1110
imp 1111 83
all 1112
imp 1113 83
imp 1114 83
imp 1108 1115
imp 1116 83
imp 448 1117
imp 1118 83
imp 1104 1119
imp 1120 83
= 17 277
imp 442 1122
= 907 728
imp 1124 83
all 1125
imp 1126 83
imp 1127 83
imp 906 1128
imp 1129 83
imp 448 1130
imp 1131 83
imp 1123 1132
imp 1133 83
= 5 126
imp 442 1135
= 924 277
imp 1137 83
all 1138
imp 1139 83
imp 1140 83
imp 923 1141
imp 1142 83
imp 448 1143
imp 1144 83
imp 1136 1145
imp 1146 83
= 1 18
imp 442 1148
= 453 618
imp 1150 83
all 1151
imp 1152 83
imp 1153 83
imp 452 1154
imp 1155 83
imp 448 1156
imp 1157 83
imp 1149 1158
imp 1159 83
= 111 1
imp 1160 1161
imp 1147 1162
imp 1134 1163
imp 1121 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
v n12
= 168 1172
imp 1173 83
all 1174
imp 1175 83
* 5 220
s 1177
+ 1178 1
= 1179 1045
imp 1180 83
all 1181
imp 1182 83
+ 1050 1177
= 126 1184
imp 1185 83
all 1186
imp 1187 83
imp 1188 83
imp 1183 1189
imp 1190 83
imp 1039 1191
imp 1176 1192
all 1193
all 1194
v n9
s 1196
+ 1197 1
v n10
s 1199
* 1200 5
s 1201
= 1198 1202
imp 1203 83
all 1204
imp 1205 83
* 1 1202
+ 1207 1196
= 17 1208
imp 1209 83
all 1210
imp 1211 83
imp 1212 83
imp 1206 1213
imp 1214 83
imp 1215 83
imp 1195 1216
imp 1217 83
imp 1218 83
imp 1020 1219
imp 1220 83
imp 1221 83
all 1222
imp 1223 83
imp 1224 83
all 1225
imp 1226 83
= 728 0
= 277 0
imp 1228 1229
= 338 936
imp 1231 83
all 1232
imp 1233 83
= 7 899
imp 1235 83
all 1236
imp 1237 83
* 936 728
+ 1239 1
v n13
= 1240 1241
imp 1242 83
imp 1238 1243
imp 1244 83
imp 1245 83
all 1246
imp 1247 83
imp 1234 1248
imp 1249 83
imp 1230 1250
imp 1251 83
imp 1228 692
* 936 277
+ 1254 1
= 1255 1172
imp 1256 83
imp 1238 1257
imp 1258 83
imp 1259 83
all 1260
imp 1261 83
imp 1234 1262
imp 1263 83
imp 1253 1264
imp 1265 83
imp 1228 940
* 936 126
+ 1268 1
v n11
= 1269 1270
imp 1271 83
imp 1238 1272
imp 1273 83
imp 1274 83
all 1275
imp 1276 83
imp 1234 1277
imp 1278 83
imp 1267 1279
imp 1280 83
imp 442 388
= 453 126
imp 1283 83
all 1284
imp 1285 83
imp 1286 83
imp 452 1287
imp 1288 83
imp 448 1289
imp 1290 83
imp 1282 1291
imp 1292 83
= 1 1006
imp 1229 1294
* 51 17
= 1 1296
imp 692 1297
imp 1229 83
imp 387 493
imp 944 1300
imp 1299 1301
imp 951 465
imp 387 1303
imp 944 1304
imp 1299 1305
imp 411 465
imp 957 1307
imp 944 1308
imp 1299 1309
imp 951 190
imp 957 1311
imp 944 1312
imp 1299 1313
imp 1314 83
imp 1310 1315
imp 1316 83
imp 1317 83
imp 1306 1318
imp 1319 83
imp 1320 83
imp 1302 1321
imp 1322 83
imp 1323 83
imp 1298 1324
imp 1325 83
imp 1326 83
imp 1295 1327
imp 1328 83
imp 1293 1329
imp 1147 1330
imp 1134 1331
imp 1281 1332
imp 1266 1333
imp 1252 1334
imp 1227 1335
all 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
= 5 17
imp 442 1345
= 924 111
imp 1347 83
all 1348
imp 1349 83
imp 1350 83
imp 923 1351
imp 1352 83
imp 448 1353
imp 1354 83
imp 1346 1355
imp 1356 83
+ 126 111
= 1 1358
imp 442 1359
= 453 1102
imp 1361 83
all 1362
imp 1363 83
imp 1364 83
imp 452 1365
imp 1366 83
imp 448 1367
imp 1368 83
imp 1360 1369
imp 1370 83
imp 1371 103
imp 1357 1372
imp 1344 1373
all 1374
all 1375
all 1376
all 1377
all 1378
= 111 215
imp 1380 83
all 1381
imp 1382 83
imp 1383 856
imp 856 1383
imp 1385 83
imp 1384 1386
imp 1387 83
imp 1388 219
imp 219 1388
hyp
= 618 215
imp 1392 83
all 1393
imp 1394 83
imp 1395 1388
imp 1388 1395
imp 1397 83
imp 1396 1398
+ 126 5
= 1400 215
imp 1401 83
all 1402
imp 1403 83
= 126 215
imp 1405 83
all 1406
imp 1407 83
imp 1408 219
imp 219 1408
imp 1410 83
imp 1409 1411
imp 1412 83
imp 1404 1413
imp 1413 1404
imp 1415 83
imp 1414 1416
imp 1417 83
spec 897 17 1391
spec 1418 5 1419
mp 1396 1391 1391
intro 1421
intro 1422
mp 1399 1420 1423
intro 1424
dne 1425
= 1 618
imp 442 1427
= 453 1358
imp 1429 83
all 1430
imp 1431 83
imp 1432 83
imp 452 1433
imp 1434 83
imp 448 1435
imp 1436 83
imp 1428 1437
imp 1438 83
imp 1439 190
all 1440
imp 1395 1441
imp 1441 1395
imp 1443 83
imp 1442 1444
spec 832 18 1391
mp 1443 1391 1391
intro 1447
intro 1448
mp 1445 1446 1449
intro 1450
dne 1451
imp 442 412
= 453 111
imp 1454 83
all 1455
imp 1456 83
imp 1457 83
imp 452 1458
imp 1459 83
imp 448 1460
imp 1461 83
imp 1453 1462
imp 1463 83
imp 1464 83
all 1465
imp 818 83
all 1467
imp 1468 83
spec 437 5 1391
spec 1469 220 1470
imp 1293 190
all 1472
imp 1383 1473
imp 1473 1383
imp 1475 83
imp 1474 1476
spec 832 17 1391
mp 1474 1391 1391
intro 1479
intro 1480
mp 1477 1478 1481
intro 1482
dne 1483
mp 1383 1484 1391
spec 1472 1 1485
mp 1464 1486 1391
= 5 1358
imp 442 1488
= 924 1102
imp 1490 83
all 1491
imp 1492 83
imp 1493 83
imp 923 1494
imp 1495 83
imp 448 1496
imp 1497 83
imp 1489 1498
imp 1499 83
v n14
= 1240 1501
imp 1502 83
imp 1238 1503
imp 1504 83
imp 1505 83
all 1506
imp 1507 83
imp 1234 1508
imp 1509 83
imp 1230 1510
imp 1511 83
= 1255 1241
imp 1513 83
imp 1238 1514
imp 1515 83
imp 1516 83
all 1517
imp 1518 83
imp 1234 1519
imp 1520 83
imp 1253 1521
imp 1522 83
= 1269 1172
imp 1524 83
imp 1238 1525
imp 1526 83
imp 1527 83
all 1528
imp 1529 83
imp 1234 1530
imp 1531 83
imp 1267 1532
imp 1533 83
imp 1534 1332
imp 1523 1535
imp 1512 1536
imp 1227 1537
all 1538
all 1539
all 1540
all 1541
all 1542
all 1543
all 1544
all 1545
= 1 1102
imp 442 1547
= 453 1110
imp 1549 83
all 1550
imp 1551 83
imp 1552 83
imp 452 1553
imp 1554 83
imp 448 1555
imp 1556 83
imp 1548 1557
imp 1558 83
imp 1559 103
imp 935 1560
imp 1546 1561
v n15
= 1240 1563
imp 1564 83
imp 1238 1565
imp 1566 83
imp 1567 83
all 1568
imp 1569 83
imp 1234 1570
imp 1571 83
imp 1230 1572
imp 1573 83
= 1255 1501
imp 1575 83
imp 1238 1576
imp 1577 83
imp 1578 83
all 1579
imp 1580 83
imp 1234 1581
imp 1582 83
imp 1253 1583
imp 1584 83
= 1269 1241
imp 1586 83
imp 1238 1587
imp 1588 83
imp 1589 83
all 1590
imp 1591 83
imp 1234 1592
imp 1593 83
imp 1267 1594
imp 1595 83
imp 1596 1332
imp 1585 1597
imp 1574 1598
imp 1227 1599
all 1600
all 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
= 1 1110
imp 442 1609
+ 936 728
= 453 1611
imp 1612 83
all 1613
imp 1614 83
imp 1615 83
imp 452 1616
imp 1617 83
imp 448 1618
imp 1619 83
imp 1610 1620
imp 1621 83
imp 1622 103
imp 1147 1623
imp 1608 1624
all 1625
v n16
= 1240 1627
imp 1628 83
imp 1238 1629
imp 1630 83
imp 1631 83
all 1632
imp 1633 83
imp 1234 1634
imp 1635 83
imp 1230 1636
imp 1637 83
= 1255 1563
imp 1639 83
imp 1238 1640
imp 1641 83
imp 1642 83
all 1643
imp 1644 83
imp 1234 1645
imp 1646 83
imp 1253 1647
imp 1648 83
imp 1649 1333
imp 1638 1650
imp 1227 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
all 1658
all 1659
= 1 1611
imp 442 1661
+ 899 936
= 453 1663
imp 1664 83
all 1665
imp 1666 83
imp 1667 83
imp 452 1668
imp 1669 83
imp 448 1670
imp 1671 83
imp 1662 1672
imp 1673 83
imp 1674 103
imp 1357 1675
imp 1660 1676
all 1677
all 1678
v n17
= 1240 1680
imp 1681 83
imp 1238 1682
imp 1683 83
imp 1684 83
all 1685
imp 1686 83
imp 1234 1687
imp 1688 83
imp 1230 1689
imp 1690 83
imp 1691 1334
imp 1227 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
+ 899 111
= 1 1702
imp 442 1703
+ 1196 126
= 453 1705
imp 1706 83
all 1707
imp 1708 83
imp 1709 83
imp 452 1710
imp 1711 83
imp 448 1712
imp 1713 83
imp 1704 1714
imp 1715 83
imp 1716 103
imp 1357 1717
imp 1701 1718
all 1719
all 1720
all 1721
spec 1378 126 1391
spec 1722 111 1723
spec 1679 17 1724
spec 1626 1 1725
spec 1562 5 1726
mp 1344 1727 1391
mp 1464 1728 1391
mp 1500 1729 1391
refl 1
law 1731
subst 443 1 5 1730 1732
subst 549 1 0 1487 1733
mp 411 1391 1734
intro 1735
gen 1736
mp 1466 1471 1737
intro 1738
dne 1739
intro 1740
gen 1741
mp 1441 1452 1742
mp 1395 1426 1743
intro 1744
mp 1390 1391 1745
spec 832 1 1391
mp 829 1391 1391
intro 1748
intro 1749
mp 831 1747 1750
intro 1751
dne 1752
imp 1371 83
all 1754
imp 411 1547
= 422 1110
imp 1757 83
all 1758
imp 1759 83
imp 1760 83
imp 421 1761
imp 1762 83
imp 417 1763
imp 1764 83
imp 1756 1765
imp 1766 83
imp 1767 83
all 1768
imp 1769 83
spec 437 618 1391
spec 1770 220 1771
imp 1559 190
= 1102 215
imp 1774 83
all 1775
imp 1776 83
all 1773
imp 1777 1778
imp 1778 1777
imp 1780 83
imp 1779 1781
spec 832 1358 1391
mp 1779 1391 1391
intro 1784
intro 1785
mp 1782 1783 1786
intro 1787
dne 1788
mp 1777 1789 1391
spec 1773 1 1790
mp 1371 1791 1391
= 17 111
imp 442 1793
= 907 126
imp 1795 83
all 1796
imp 1797 83
imp 1798 83
imp 906 1799
imp 1800 83
imp 448 1801
imp 1802 83
imp 1794 1803
imp 1804 83
imp 1559 549
imp 1805 1806
imp 1546 1807
spec 1626 5 1725
spec 1808 1 1809
mp 1344 1810 1391
mp 1357 1811 1391
mp 1371 1812 1391
subst 549 1 0 1792 1813
mp 411 1391 1814
intro 1815
gen 1816
mp 1755 1772 1817
intro 1818
dne 1819
intro 1820
gen 1821
mp 827 1753 1822
intro 1823
mp 1397 1391 1391
intro 1825
intro 1826
mp 1399 1420 1827
intro 1828
dne 1829
mp 1388 1830 1391
mp 1395 1824 1831
intro 1832
mp 1389 1746 1833
intro 1834
intro 1835
gen 1836
gen 1837
gen 1838
intro 1839
imp 442 963
= 453 728
imp 1842 83
all 1843
imp 1844 83
imp 1845 83
imp 452 1846
imp 1847 83
imp 448 1848
imp 1849 83
imp 1841 1850
imp 1851 83
imp 1852 83
all 1853
= 422 936
imp 1855 83
all 1856
imp 1857 83
imp 1858 83
imp 421 1859
imp 1860 83
imp 417 1861
imp 1862 83
imp 959 1863
imp 1864 83
imp 1865 83
all 1866
imp 1867 83
spec 437 126 1391
spec 1868 220 1869
= 111 17
imp 1160 83
all 1872
imp 411 1427
= 422 1358
imp 1875 83
all 1876
imp 1877 83
imp 1878 83
imp 421 1879
imp 1880 83
imp 417 1881
imp 1882 83
imp 1874 1883
imp 1884 83
imp 1885 83
all 1886
imp 1887 83
spec 437 8 1391
spec 1888 220 1889
= 126 111
imp 387 83
imp 411 83
= 277 1
= 0 1
= 1 126
= 5 728
imp 442 1897
= 924 936
imp 1899 83
all 1900
imp 1901 83
imp 1902 83
imp 923 1903
imp 1904 83
imp 448 1905
imp 1906 83
imp 1898 1907
imp 1908 83
= 17 936
imp 442 1910
= 907 899
imp 1912 83
all 1913
imp 1914 83
imp 1915 83
imp 906 1916
imp 1917 83
imp 448 1918
imp 1919 83
imp 1911 1920
imp 1921 83
= 111 1611
imp 442 1923
= 1109 1663
imp 1925 83
all 1926
imp 1927 83
imp 1928 83
imp 1108 1929
imp 1930 83
imp 448 1931
imp 1932 83
imp 1924 1933
imp 1934 83
= 126 1663
imp 442 1936
+ 508 1
= 1938 220
imp 1939 83
all 1940
imp 1941 83
+ 221 277
+ 1196 899
= 1943 1944
imp 1945 83
all 1946
imp 1947 83
imp 1948 83
imp 1942 1949
imp 1950 83
imp 448 1951
imp 1952 83
imp 1937 1953
imp 1954 83
= 111 899
imp 442 1956
= 1109 1196
imp 1958 83
all 1959
imp 1960 83
imp 1961 83
imp 1108 1962
imp 1963 83
imp 448 1964
imp 1965 83
imp 1957 1966
imp 1967 83
= 126 1
imp 1439 1969
imp 1922 1970
imp 1968 1971
imp 1955 1972
= 277 1944
imp 442 1974
s 728
+ 1976 1
= 1977 220
imp 1978 83
all 1979
imp 1980 83
+ 221 728
+ 1199 1196
= 1982 1983
imp 1984 83
all 1985
imp 1986 83
imp 1987 83
imp 1981 1988
imp 1989 83
imp 448 1990
imp 1991 83
imp 1975 1992
imp 1993 83
= 126 1196
imp 442 1995
= 1943 1199
imp 1997 83
all 1998
imp 1999 83
imp 2000 83
imp 1942 2001
imp 2002 83
imp 448 2003
imp 2004 83
imp 1996 2005
imp 2006 83
= 5 899
imp 442 2008
= 924 1196
imp 2010 83
all 2011
imp 2012 83
imp 2013 83
imp 923 2014
imp 2015 83
imp 448 2016
imp 2017 83
imp 2009 2018
imp 2019 83
= 1 1400
imp 442 2021
+ 277 17
= 453 2023
imp 2024 83
all 2025
imp 2026 83
imp 2027 83
imp 452 2028
imp 2029 83
imp 448 2030
imp 2031 83
imp 2022 2032
imp 2033 83
imp 2034 1894
imp 2020 2035
imp 2007 2036
imp 1994 2037
all 2038
= 728 1983
imp 442 2040
s 936
+ 2042 1
= 2043 220
imp 2044 83
all 2045
imp 2046 83
+ 221 936
+ 1270 1199
= 2048 2049
imp 2050 83
all 2051
imp 2052 83
imp 2053 83
imp 2047 2054
imp 2055 83
imp 448 2056
imp 2057 83
imp 2041 2058
imp 2059 83
= 17 1199
imp 442 2061
= 907 1270
imp 2063 83
all 2064
imp 2065 83
imp 2066 83
imp 906 2067
imp 2068 83
imp 448 2069
imp 2070 83
imp 2062 2071
imp 2072 83
= 5 1196
imp 442 2074
= 924 1199
imp 2076 83
all 2077
imp 2078 83
imp 2079 83
imp 923 2080
imp 2081 83
imp 448 2082
imp 2083 83
imp 2075 2084
imp 2085 83
= 728 1
imp 1160 2087
imp 2086 2088
imp 2073 2089
imp 2060 2090
all 2091
all 2092
= 111 2049
imp 442 2094
+ 1172 1270
= 1109 2096
imp 2097 83
all 2098
imp 2099 83
imp 2100 83
imp 1108 2101
imp 2102 83
imp 448 2103
imp 2104 83
imp 2095 2105
imp 2106 83
= 17 1270
imp 442 2108
= 907 1172
imp 2110 83
all 2111
imp 2112 83
imp 2113 83
imp 906 2114
imp 2115 83
imp 448 2116
imp 2117 83
imp 2109 2118
imp 2119 83
= 5 1199
imp 442 2121
= 924 1270
imp 2123 83
all 2124
imp 2125 83
imp 2126 83
imp 923 2127
imp 2128 83
imp 448 2129
imp 2130 83
imp 2122 2131
imp 2132 83
imp 2133 1162
imp 2120 2134
imp 2107 2135
all 2136
all 2137
all 2138
+ 1172 126
= 111 2140
imp 442 2141
+ 1241 277
= 1109 2143
imp 2144 83
all 2145
imp 2146 83
imp 2147 83
imp 1108 2148
imp 2149 83
imp 448 2150
imp 2151 83
imp 2142 2152
imp 2153 83
= 17 1172
imp 442 2155
= 907 1241
imp 2157 83
all 2158
imp 2159 83
imp 2160 83
imp 906 2161
imp 2162 83
imp 448 2163
imp 2164 83
imp 2156 2165
imp 2166 83
imp 2167 1163
imp 2154 2168
all 2169
all 2170
all 2171
all 2172
spec 1170 936 1391
spec 2173 728 2174
spec 2139 111 2175
spec 2093 17 2176
spec 2039 5 2177
spec 1973 1 2178
mp 1935 2179 1391
mp 1922 2180 1391
mp 1909 2181 1391
mp 1160 2182 1391
refl 111
law 2184
subst 1896 111 1 2183 2185
= 0 220
imp 442 2187
+ 221 0
= 2189 220
imp 2190 83
all 2191
imp 2192 83
imp 2193 83
imp 448 2194
imp 2195 83
imp 448 2196
imp 2197 83
imp 2188 2198
imp 2199 83
= 1 220
imp 442 2201
= 453 220
imp 2203 83
all 2204
imp 2205 83
imp 2206 83
imp 452 2207
imp 2208 83
imp 448 2209
imp 2210 83
imp 2202 2211
imp 2212 83
= 5 220
imp 442 2214
= 924 220
imp 2216 83
all 2217
imp 2218 83
imp 2219 83
imp 923 2220
imp 2221 83
imp 448 2222
imp 2223 83
imp 2215 2224
imp 2225 83
imp 2213 103
imp 2226 2227
all 2228
imp 387 2214
= 753 220
imp 2231 83
all 2232
imp 2233 83
imp 2234 83
imp 658 2235
imp 2236 83
imp 393 2237
imp 2238 83
imp 2230 2239
imp 2240 83
imp 387 2201
= 394 220
imp 2243 83
all 2244
imp 2245 83
imp 2246 83
imp 372 2247
imp 2248 83
imp 393 2249
imp 2250 83
imp 2242 2251
imp 2252 83
imp 2253 103
imp 2241 2254
all 2255
all 2256
spec 769 220 1391
spec 2257 220 2258
spec 2229 1 2259
spec 2228 0 2260
imp 442 103
= 924 5
imp 2263 83
all 2264
imp 2265 83
imp 2266 83
imp 923 2267
imp 2268 83
imp 448 2269
imp 2270 83
imp 2262 2271
imp 2272 83
= 42 220
refl 17
law 2275
subst 388 17 51 1391 2276
refl 5
law 2278
subst 412 5 51 1391 2279
+ 51 51
= 1 2281
= 2281 1
+ 51 0
s 2284
= 2285 192
add0 51
law 2287
refl 2285
law 2289
subst 2286 2284 51 2288 2290
addS 51 0
law 2292
subst 2283 2285 220 2291 2293
refl 2281
law 2295
subst 2282 2281 220 2294 2296
refl 220
law 2298
subst 2201 220 2281 2297 2299
subst 445 51 5 2280 2300
subst 2274 51 17 2277 2301
subst 2273 18 220 2302 1391
mp 2213 2261 2303
* 220 51
+ 2305 0
= 2306 220
imp 2307 83
imp 448 2308
imp 2309 83
+ 2305 1
= 2311 220
imp 2312 83
imp 452 2313
imp 2314 83
imp 2315 2213
+ 843 1
= 2317 220
imp 2318 83
imp 452 2319
imp 2320 83
imp 2321 2213
all 2322
= 373 220
imp 2324 83
imp 372 2325
imp 2326 83
imp 2327 2253
all 2328
all 2329
spec 409 220 1391
spec 2330 220 2331
spec 2323 51 2332
spec 2316 0 2333
spec 348 51 1391
mp 448 1391 2335
= 2306 1
+ 2281 0
add0 2281
law 2339
+ 1 0
= 2306 2341
= 2305 1
* 2281 51
= 2344 1
* 51 51
+ 2346 2346
= 2347 1
+ 51 2346
= 2349 338
spec 56 51 1391
refl 2349
law 2352
subst 2350 2346 51 2351 2353
+ 1 2346
= 2347 2355
refl 2347
law 2357
subst 2356 2346 51 2351 2358
subst 2348 2349 2281 2354 2359
* 2281 1
+ 55 55
= 2361 2362
+ 51 5
* 2364 1
+ 55 59
= 2365 2366
all 2367
spec 80 51 1391
spec 2368 51 2369
spec 2363 51 2370
subst 2345 2347 2281 2360 2371
= 2305 52
refl 2305
law 2374
subst 2373 220 2281 2297 2375
subst 2343 2344 2281 2372 2376
refl 2306
law 2378
subst 2342 2305 2281 2377 2379
subst 2337 2338 2281 2340 2380
subst 2337 2281 220 2300 2381
mp 2307 2336 2382
intro 2383
mp 2310 2334 2384
mp 2200 2304 2385
subst 443 1 0 2386 1732
subst 1895 1 111 2186 2387
= 126 51
imp 411 2389
imp 957 2390
imp 951 692
imp 957 2392
imp 2393 83
imp 2391 2394
imp 951 2389
imp 387 2396
imp 2395 83
imp 2398 83
imp 2397 2399
imp 411 692
imp 387 2401
imp 2400 83
imp 2403 83
imp 2402 2404
= 936 0
= 126 1006
imp 2406 2407
= 126 1296
imp 1228 2409
imp 2406 83
imp 1228 83
imp 2412 2402
imp 2411 2413
imp 2412 2397
imp 2411 2415
imp 2412 2391
imp 2411 2417
imp 2412 2393
imp 2411 2419
imp 2420 83
imp 2418 2421
imp 2422 83
imp 2423 83
imp 2416 2424
imp 2425 83
imp 2426 83
imp 2414 2427
imp 2428 83
imp 2429 83
imp 2410 2430
imp 2431 83
imp 2432 83
imp 2408 2433
imp 2434 83
= 0 0
imp 900 1297
* 51 111
= 1 2438
imp 2406 2439
imp 900 83
imp 387 190
imp 940 2442
imp 2411 2443
imp 2441 2444
imp 957 465
imp 940 2446
imp 2411 2447
imp 2441 2448
= 111 51
imp 387 465
imp 2450 2451
imp 2411 2452
imp 2441 2453
imp 957 190
imp 2450 2455
imp 2411 2456
imp 2441 2457
imp 2458 83
imp 2454 2459
imp 2460 83
imp 2461 83
imp 2449 2462
imp 2463 83
imp 2464 83
imp 2445 2465
imp 2466 83
imp 2467 83
imp 2440 2468
imp 2469 83
imp 2470 83
imp 2437 2471
imp 2472 83
imp 2456 83
imp 2452 2474
imp 2475 83
imp 2476 83
imp 2447 2477
imp 2478 83
imp 2479 83
imp 2443 2480
imp 2481 83
imp 2473 2482
imp 1922 2483
imp 1968 2484
imp 2436 2485
= 1196 0
imp 2487 1294
* 51 126
= 1 2489
imp 900 2490
imp 2487 83
imp 692 493
imp 2441 2493
imp 2492 2494
imp 692 1303
imp 2441 2496
imp 2492 2497
imp 2389 1307
imp 2441 2499
imp 2492 2500
imp 2389 1311
imp 2441 2502
imp 2492 2503
imp 2504 83
imp 2501 2505
imp 2506 83
imp 2507 83
imp 2498 2508
imp 2509 83
imp 2510 83
imp 2495 2511
imp 2512 83
imp 2513 83
imp 2491 2514
imp 2515 83
imp 2516 83
imp 2488 2517
imp 2518 83
imp 2502 83
imp 2499 2520
imp 2521 83
imp 2522 83
imp 2496 2523
imp 2524 83
imp 2525 83
imp 2493 2526
imp 2527 83
imp 2519 2528
imp 2020 2529
imp 2007 2530
imp 2436 2531
all 2532
= 1199 0
imp 2534 1294
imp 2487 1297
imp 2534 83
imp 2492 1300
imp 2537 2538
imp 2492 1304
imp 2537 2540
imp 2492 1308
imp 2537 2542
imp 2492 1312
imp 2537 2544
imp 2545 83
imp 2543 2546
imp 2547 83
imp 2548 83
imp 2541 2549
imp 2550 83
imp 2551 83
imp 2539 2552
imp 2553 83
imp 2554 83
imp 2536 2555
imp 2556 83
imp 2557 83
imp 2535 2558
imp 2559 83
imp 1312 83
imp 1308 2561
imp 2562 83
imp 2563 83
imp 1304 2564
imp 2565 83
imp 2566 83
imp 1300 2567
imp 2568 83
imp 2560 2569
imp 2086 2570
imp 2073 2571
imp 2436 2572
all 2573
all 2574
= 1270 0
imp 2576 1294
imp 940 1297
imp 2576 83
imp 945 1300
imp 2579 2580
imp 945 1304
imp 2579 2582
imp 945 1308
imp 2579 2584
imp 945 1312
imp 2579 2586
imp 2587 83
imp 2585 2588
imp 2589 83
imp 2590 83
imp 2583 2591
imp 2592 83
imp 2593 83
imp 2581 2594
imp 2595 83
imp 2596 83
imp 2578 2597
imp 2598 83
imp 2599 83
imp 2577 2600
imp 2601 83
imp 2602 2569
imp 935 2603
imp 2120 2604
imp 2436 2605
all 2606
all 2607
all 2608
imp 692 1294
imp 944 2580
imp 944 2582
imp 944 2584
imp 944 2586
imp 2614 83
imp 2613 2615
imp 2616 83
imp 2617 83
imp 2612 2618
imp 2619 83
imp 2620 83
imp 2611 2621
imp 2622 83
imp 2623 83
imp 2578 2624
imp 2625 83
imp 2626 83
imp 2610 2627
imp 2628 83
imp 2629 2569
imp 935 2630
imp 918 2631
imp 2436 2632
all 2633
all 2634
all 2635
all 2636
imp 2613 968
imp 2638 83
imp 2639 83
imp 2612 2640
imp 2641 83
imp 2642 83
imp 2611 2643
imp 2644 83
imp 2645 83
imp 2578 2646
imp 2647 83
imp 2648 83
imp 2610 2649
imp 2650 83
imp 1308 983
imp 2652 83
imp 2653 83
imp 1304 2654
imp 2655 83
imp 2656 83
imp 1300 2657
imp 2658 83
imp 2651 2659
imp 935 2660
imp 918 2661
imp 2436 2662
all 2663
all 2664
all 2665
all 2666
all 2667
imp 2612 971
imp 2669 83
imp 2670 83
imp 2611 2671
imp 2672 83
imp 2673 83
imp 943 2674
imp 2675 83
imp 2676 83
imp 2610 2677
imp 2678 83
imp 1304 986
imp 2680 83
imp 2681 83
imp 1300 2682
imp 2683 83
imp 2679 2684
imp 935 2685
imp 918 2686
imp 2436 2687
all 2688
all 2689
all 2690
all 2691
all 2692
all 2693
imp 2611 974
imp 2695 83
imp 2696 83
imp 943 2697
imp 2698 83
imp 2699 83
imp 939 2700
imp 2701 83
imp 1300 989
imp 2703 83
imp 2702 2704
imp 935 2705
imp 918 2706
imp 2436 2707
all 2708
all 2709
all 2710
all 2711
all 2712
all 2713
all 2714
spec 1003 0 1391
spec 2715 51 2716
spec 2694 51 2717
spec 2668 0 2718
spec 2637 936 2719
spec 2609 728 2720
spec 2575 17 2721
spec 2533 5 2722
spec 2486 126 2723
refl 0
law 2725
mp 2436 2724 2726
mp 1922 2727 1391
mp 1909 2728 1391
= 126 277
imp 442 2730
= 1943 728
imp 2732 83
all 2733
imp 2734 83
imp 2735 83
imp 1942 2736
imp 2737 83
imp 448 2738
imp 2739 83
imp 2731 2740
imp 2741 83
= 51 0
imp 2743 1229
= 338 51
imp 2745 83
all 2746
imp 2747 83
= 7 51
imp 2749 83
all 2750
imp 2751 83
* 51 728
+ 2753 1
= 2754 728
imp 2755 83
imp 2752 2756
imp 2757 83
imp 2758 83
all 2759
imp 2760 83
imp 2748 2761
imp 2762 83
imp 2744 2763
imp 2764 83
imp 2743 1228
* 51 936
+ 2767 1
= 2768 936
imp 2769 83
imp 2752 2770
imp 2771 83
imp 2772 83
all 2773
imp 2774 83
imp 2748 2775
imp 2776 83
imp 2766 2777
imp 2778 83
imp 2743 2406
* 51 899
+ 2781 1
= 2782 899
imp 2783 83
imp 2752 2784
imp 2785 83
imp 2786 83
all 2787
imp 2788 83
imp 2748 2789
imp 2790 83
imp 2780 2791
imp 2792 83
imp 1024 1192
all 2794
all 2795
imp 2796 1063
imp 2797 83
imp 2798 83
imp 1020 2799
imp 2800 83
imp 2801 83
all 2802
imp 2803 83
imp 2804 83
all 2805
imp 2806 83
imp 2743 900
* 51 1196
+ 2809 1
= 2810 1196
imp 2811 83
imp 2752 2812
imp 2813 83
imp 2814 83
all 2815
imp 2816 83
imp 2748 2817
imp 2818 83
imp 2808 2819
imp 2820 83
imp 442 958
= 453 936
imp 2823 83
all 2824
imp 2825 83
imp 2826 83
imp 452 2827
imp 2828 83
imp 448 2829
imp 2830 83
imp 2822 2831
imp 2832 83
imp 2833 2473
imp 1922 2834
imp 1968 2835
imp 2779 2836
imp 2793 2837
imp 2821 2838
imp 2807 2839
imp 2743 2487
* 51 1199
+ 2842 1
= 2843 1199
imp 2844 83
imp 2752 2845
imp 2846 83
imp 2847 83
all 2848
imp 2849 83
imp 2748 2850
imp 2851 83
imp 2841 2852
imp 2853 83
imp 442 952
= 453 899
imp 2856 83
all 2857
imp 2858 83
imp 2859 83
imp 452 2860
imp 2861 83
imp 448 2862
imp 2863 83
imp 2855 2864
imp 2865 83
imp 2866 2519
imp 2020 2867
imp 2007 2868
imp 2793 2869
imp 2821 2870
imp 2854 2871
imp 2807 2872
all 2873
imp 2743 2534
* 51 1270
+ 2876 1
= 2877 1270
imp 2878 83
imp 2752 2879
imp 2880 83
imp 2881 83
all 2882
imp 2883 83
imp 2748 2884
imp 2885 83
imp 2875 2886
imp 2887 83
imp 442 946
= 453 1196
imp 2890 83
all 2891
imp 2892 83
imp 2893 83
imp 452 2894
imp 2895 83
imp 448 2896
imp 2897 83
imp 2889 2898
imp 2899 83
imp 2900 2560
imp 2086 2901
imp 2073 2902
imp 2821 2903
imp 2854 2904
imp 2888 2905
imp 2807 2906
all 2907
all 2908
imp 2743 2576
* 51 1172
+ 2911 1
= 2912 1172
imp 2913 83
imp 2752 2914
imp 2915 83
imp 2916 83
all 2917
imp 2918 83
imp 2748 2919
imp 2920 83
imp 2910 2921
imp 2922 83
imp 2743 940
+ 2489 1
= 2925 1199
imp 2926 83
imp 2752 2927
imp 2928 83
imp 2929 83
all 2930
imp 2931 83
imp 2748 2932
imp 2933 83
imp 2924 2934
imp 2935 83
imp 2534 1297
imp 2537 1300
imp 2579 2938
imp 2537 1304
imp 2579 2940
imp 2537 1308
imp 2579 2942
imp 2537 1312
imp 2579 2944
imp 2945 83
imp 2943 2946
imp 2947 83
imp 2948 83
imp 2941 2949
imp 2950 83
imp 2951 83
imp 2939 2952
imp 2953 83
imp 2954 83
imp 2937 2955
imp 2956 83
imp 2957 83
imp 2577 2958
imp 2959 83
imp 1293 2960
imp 2133 2961
imp 2120 2962
imp 2936 2963
imp 2888 2964
imp 2923 2965
imp 2807 2966
all 2967
all 2968
all 2969
= 1172 0
imp 2743 2971
* 51 1241
+ 2973 1
= 2974 1241
imp 2975 83
imp 2752 2976
imp 2977 83
imp 2978 83
all 2979
imp 2980 83
imp 2748 2981
imp 2982 83
imp 2972 2983
imp 2984 83
imp 2743 692
* 51 277
+ 2987 1
= 2988 1172
imp 2989 83
imp 2752 2990
imp 2991 83
imp 2992 83
all 2993
imp 2994 83
imp 2748 2995
imp 2996 83
imp 2986 2997
imp 2998 83
= 2925 1270
imp 3000 83
imp 2752 3001
imp 3002 83
imp 3003 83
all 3004
imp 3005 83
imp 2748 3006
imp 3007 83
imp 2924 3008
imp 3009 83
imp 2971 1294
imp 2971 83
imp 3012 1301
imp 3012 1305
imp 3012 1309
imp 3012 1313
imp 3016 83
imp 3015 3017
imp 3018 83
imp 3019 83
imp 3014 3020
imp 3021 83
imp 3022 83
imp 3013 3023
imp 3024 83
imp 3025 83
imp 1298 3026
imp 3027 83
imp 3028 83
imp 3011 3029
imp 3030 83
imp 1293 3031
imp 1147 3032
imp 2167 3033
imp 3010 3034
imp 2999 3035
imp 2985 3036
imp 2807 3037
all 3038
all 3039
all 3040
all 3041
= 2754 1501
imp 3043 83
imp 2752 3044
imp 3045 83
imp 3046 83
all 3047
imp 3048 83
imp 2748 3049
imp 3050 83
imp 2744 3051
imp 3052 83
= 2988 1241
imp 3054 83
imp 2752 3055
imp 3056 83
imp 3057 83
all 3058
imp 3059 83
imp 2748 3060
imp 3061 83
imp 2986 3062
imp 3063 83
= 2925 1172
imp 3065 83
imp 2752 3066
imp 3067 83
imp 3068 83
all 3069
imp 3070 83
imp 2748 3071
imp 3072 83
imp 2924 3073
imp 3074 83
imp 3075 1332
imp 3064 3076
imp 3053 3077
imp 2807 3078
all 3079
all 3080
all 3081
all 3082
all 3083
= 1198 1007
imp 3085 83
all 3086
imp 3087 83
+ 1012 1196
= 17 3089
imp 3090 83
all 3091
imp 3092 83
imp 3093 83
imp 3088 3094
imp 3095 83
imp 3096 83
imp 2796 3097
imp 3098 83
imp 3099 83
imp 1020 3100
imp 3101 83
imp 3102 83
all 3103
imp 3104 83
imp 3105 83
all 3106
imp 3107 83
imp 3108 1599
all 3109
all 3110
all 3111
all 3112
all 3113
all 3114
= 1269 1501
imp 3116 83
imp 1238 3117
imp 3118 83
imp 3119 83
all 3120
imp 3121 83
imp 1234 3122
imp 3123 83
imp 1267 3124
imp 3125 83
imp 3126 1332
imp 1649 3127
imp 1638 3128
imp 1227 3129
all 3130
all 3131
all 3132
all 3133
all 3134
all 3135
all 3136
spec 3137 0 1391
spec 3115 51 3138
spec 3084 936 3139
spec 3042 728 3140
spec 2970 277 3141
spec 2909 17 3142
spec 2874 5 3143
spec 2840 126 3144
spec 1074 220 1391
mp 2807 3145 3146
+ 2767 0
= 3148 936
imp 3149 83
imp 2748 3150
imp 3151 83
imp 2786 2821
+ 1006 1
= 3154 1196
imp 3155 83
imp 2752 3156
imp 3157 83
imp 2743 411
+ 1296 1
= 3160 1199
imp 3161 83
imp 2752 3162
imp 3163 83
imp 3164 83
all 3165
imp 3166 83
imp 2748 3167
imp 3168 83
imp 3159 3169
imp 3170 83
imp 3158 3171
all 3172
= 373 1199
imp 3174 83
imp 372 3175
imp 3176 83
= 476 1270
imp 3178 83
imp 474 3179
imp 3180 83
imp 3181 83
all 3182
imp 3183 83
imp 393 3184
imp 3185 83
imp 470 3186
imp 3187 83
imp 3177 3188
all 3189
all 3190
spec 491 936 1391
spec 3191 51 3192
spec 3173 936 3193
spec 3153 0 3194
spec 348 0 1391
mp 2748 1391 3196
+ 2781 0
= 3198 1
+ 936 0
add0 936
law 3201
= 3198 2341
spec 56 936 1391
refl 3148
law 3205
subst 3203 2767 936 3204 3206
subst 3199 3200 936 3202 3207
mp 3149 3197 3208
intro 3209
mp 3152 3195 3210
mp 2793 3147 3211
+ 2753 0
= 3213 728
imp 3214 83
imp 2748 3215
imp 3216 83
imp 2772 2793
= 3154 899
imp 3219 83
imp 2752 3220
imp 3221 83
= 3160 1196
imp 3223 83
imp 2752 3224
imp 3225 83
imp 3226 83
all 3227
imp 3228 83
imp 2748 3229
imp 3230 83
imp 3159 3231
imp 3232 83
imp 3222 3233
all 3234
= 373 1196
imp 3236 83
imp 372 3237
imp 3238 83
= 476 1199
imp 3240 83
imp 474 3241
imp 3242 83
imp 3243 83
all 3244
imp 3245 83
imp 393 3246
imp 3247 83
imp 470 3248
imp 3249 83
imp 3239 3250
all 3251
all 3252
spec 491 728 1391
spec 3253 51 3254
spec 3235 728 3255
spec 3218 0 3256
= 3148 1
+ 728 0
add0 728
law 3260
= 3148 2341
spec 56 728 1391
refl 3213
law 3264
subst 3262 2753 728 3263 3265
subst 3258 3259 728 3261 3266
mp 3214 3197 3267
intro 3268
mp 3217 3257 3269
mp 2779 3212 3270
+ 2987 0
= 3272 277
imp 3273 83
imp 2748 3274
imp 3275 83
imp 2758 2779
= 3154 936
imp 3278 83
imp 2752 3279
imp 3280 83
= 3160 899
imp 3282 83
imp 2752 3283
imp 3284 83
imp 3285 83
all 3286
imp 3287 83
imp 2748 3288
imp 3289 83
imp 3159 3290
imp 3291 83
imp 3281 3292
all 3293
= 373 899
imp 3295 83
imp 372 3296
imp 3297 83
= 476 1196
imp 3299 83
imp 474 3300
imp 3301 83
imp 3302 83
all 3303
imp 3304 83
imp 393 3305
imp 3306 83
imp 470 3307
imp 3308 83
imp 3298 3309
all 3310
all 3311
spec 491 277 1391
spec 3312 51 3313
spec 3294 277 3314
spec 3277 0 3315
= 3213 1
+ 277 0
add0 277
law 3319
= 3213 2341
spec 56 277 1391
refl 3272
law 3323
subst 3321 2987 277 3322 3324
subst 3317 3318 277 3320 3325
mp 3273 3197 3326
intro 3327
mp 3276 3316 3328
mp 2765 3271 3329
mp 1922 3330 1391
mp 1909 3331 1391
mp 2742 3332 1391
mp 2435 2729 3333
mp 2403 1391 1391
intro 3335
intro 3336
mp 2405 3334 3337
intro 3338
dne 3339
mp 2398 1391 1391
intro 3341
intro 3342
mp 2400 3340 3343
intro 3344
dne 3345
mp 2393 1391 1391
intro 3347
intro 3348
mp 2395 3346 3349
intro 3350
dne 3351
mp 957 3352 1391
mp 951 3353 1391
subst 1894 0 111 2388 3354
intro 3355
= 25 51
imp 3357 83
all 3358
imp 3359 83
= 8 111
imp 3361 83
all 3362
imp 3363 83
imp 3364 549
imp 120 3365
spec 213 5 1391
spec 3366 51 3367
= 528 6
imp 3369 83
all 3370
imp 3371 83
imp 3372 120
spec 440 5 1391
spec 3373 51 3374
mp 1906 1391 1391
intro 3376
intro 3377
mp 1908 1391 3378
intro 3379
dne 3380
mp 448 3381 2335
mp 923 1391 1391
intro 3383
intro 3384
mp 1904 3382 3385
intro 3386
dne 3387
mp 923 3375 3388
mp 3360 3368 3389
= 0 5
imp 3391 83
= 2 17
imp 3393 83
all 3394
imp 3395 83
imp 1895 83
imp 3397 342
imp 96 3398
spec 209 0 1391
spec 3399 5 3400
spec 96 5 1391
mp 3396 3401 3402
subst 190 0 5 1391 2726
mp 411 1391 3404
intro 3405
mp 3392 3403 3406
mp 417 3390 3407
mp 951 3356 3408
mp 1891 1391 3409
intro 3410
= 51 1
= 51 51
imp 442 3413
= 1005 220
imp 3415 83
all 3416
imp 3417 83
+ 221 51
= 3419 51
imp 3420 83
all 3421
imp 3422 83
imp 3423 83
imp 3418 3424
imp 3425 83
imp 448 3426
imp 3427 83
imp 3414 3428
imp 3429 83
imp 442 465
= 453 51
imp 3432 83
all 3433
imp 3434 83
imp 3435 83
imp 452 3436
imp 3437 83
imp 448 3438
imp 3439 83
imp 3431 3440
imp 3441 83
imp 442 951
= 924 51
imp 3444 83
all 3445
imp 3446 83
imp 3447 83
imp 923 3448
imp 3449 83
imp 448 3450
imp 3451 83
imp 3443 3452
imp 3453 83
imp 3442 103
imp 3454 3455
all 3456
imp 387 951
= 753 51
imp 3459 83
all 3460
imp 3461 83
imp 3462 83
imp 658 3463
imp 3464 83
imp 393 3465
imp 3466 83
imp 3458 3467
imp 3468 83
= 394 51
imp 3470 83
all 3471
imp 3472 83
imp 3473 83
imp 372 3474
imp 3475 83
imp 393 3476
imp 3477 83
imp 2451 3478
imp 3479 83
imp 3480 103
imp 3469 3481
all 3482
all 3483
spec 769 51 1391
spec 3484 220 3485
spec 3457 1 3486
spec 3456 51 3487
= 42 51
subst 412 5 0 1391 2279
subst 2745 0 5 3490 2288
subst 3489 51 17 2277 3491
subst 2273 18 51 3492 1391
mp 3442 3488 3493
* 220 0
+ 3495 51
= 3496 51
imp 3497 83
imp 3418 3498
imp 3499 83
+ 3495 1
= 3501 51
imp 3502 83
imp 452 3503
imp 3504 83
imp 3505 3442
= 2317 51
imp 3507 83
imp 452 3508
imp 3509 83
imp 3510 3442
all 3511
= 373 51
imp 3513 83
imp 372 3514
imp 3515 83
imp 3516 3480
all 3517
all 3518
spec 409 51 1391
spec 3519 220 3520
spec 3512 0 3521
spec 3506 51 3522
spec 91 220 1391
mp 3418 1391 3524
= 3496 1
+ 0 51
spec 3 51 1391
+ 1 51
= 3496 3529
= 3495 1
* 2281 0
mul0 2281
law 3533
* 1 0
= 3495 3535
refl 3495
law 3537
subst 3536 220 2281 2297 3538
subst 3531 3532 0 3534 3539
refl 3496
law 3541
subst 3530 3495 0 3540 3542
subst 3526 3527 51 3528 3543
mp 3497 3525 3544
intro 3545
mp 3500 3523 3546
mp 3430 3494 3547
subst 443 1 51 3548 1732
subst 3412 1 111 2186 3549
mp 2391 1391 1391
intro 3551
intro 3552
mp 2395 3346 3553
intro 3554
dne 3555
mp 957 3556 1391
mp 411 3557 1391
subst 1894 51 111 3550 3558
mp 1891 1391 3559
intro 3560
mp 1893 3411 3561
intro 3562
dne 3563
intro 3564
= 112 51
imp 3566 83
all 3567
imp 3568 83
= 127 5
imp 3570 83
all 3571
imp 3572 83
= 8 126
imp 3574 83
all 3575
imp 3576 83
imp 3577 1161
imp 3573 3578
spec 213 17 1391
spec 3579 51 3580
= 507 6
imp 3582 83
all 3583
imp 3584 83
imp 3585 3573
spec 440 17 1391
spec 3586 51 3587
mp 1919 1391 1391
intro 3589
intro 3590
mp 1921 1391 3591
intro 3592
dne 3593
mp 448 3594 2335
mp 906 1391 1391
intro 3596
intro 3597
mp 1917 3595 3598
intro 3599
dne 3600
mp 906 3588 3601
mp 3569 3581 3602
= 0 17
imp 3604 83
= 2 111
imp 3606 83
all 3607
imp 3608 83
spec 3399 17 3400
spec 96 17 1391
mp 3609 3610 3611
subst 190 0 17 1391 2726
mp 387 1391 3613
intro 3614
mp 3605 3612 3615
mp 393 3603 3616
mp 957 3565 3617
mp 1891 1391 3618
intro 3619
subst 388 17 0 1391 2276
= 2 51
subst 3622 51 5 2280 3528
subst 3489 0 17 3621 3623
subst 2273 18 51 3624 1391
mp 3442 3488 3625
mp 3430 3626 3547
subst 443 1 51 3627 1732
subst 3412 1 111 2186 3628
mp 2397 1391 1391
intro 3630
intro 3631
mp 2400 3340 3632
intro 3633
dne 3634
mp 387 3635 1391
mp 951 3636 1391
subst 1894 51 111 3629 3637
intro 3638
mp 951 3639 3408
mp 1891 1391 3640
intro 3641
imp 442 2436
= 2189 0
imp 3644 83
all 3645
imp 3646 83
imp 3647 83
imp 448 3648
imp 3649 83
imp 448 3650
imp 3651 83
imp 3643 3652
imp 3653 83
imp 442 190
= 453 0
imp 3656 83
all 3657
imp 3658 83
imp 3659 83
imp 452 3660
imp 3661 83
imp 448 3662
imp 3663 83
imp 3655 3664
imp 3665 83
imp 442 411
= 924 0
imp 3668 83
all 3669
imp 3670 83
imp 3671 83
imp 923 3672
imp 3673 83
imp 448 3674
imp 3675 83
imp 3667 3676
imp 3677 83
imp 3666 103
imp 3678 3679
all 3680
= 753 0
imp 3682 83
all 3683
imp 3684 83
imp 3685 83
imp 658 3686
imp 3687 83
imp 393 3688
imp 3689 83
imp 470 3690
imp 3691 83
= 394 0
imp 3693 83
all 3694
imp 3695 83
imp 3696 83
imp 372 3697
imp 3698 83
imp 393 3699
imp 3700 83
imp 2442 3701
imp 3702 83
imp 3703 103
imp 3692 3704
all 3705
all 3706
spec 769 0 1391
spec 3707 220 3708
spec 3681 1 3709
spec 3680 0 3710
= 42 0
= 2 0
add0 0
law 3714
subst 3713 0 5 3490 3715
subst 3712 0 17 3621 3716
subst 2273 18 0 3717 1391
mp 3666 3711 3718
+ 3495 0
= 3720 0
imp 3721 83
imp 448 3722
imp 3723 83
= 3501 0
imp 3725 83
imp 452 3726
imp 3727 83
imp 3728 3666
= 2317 0
imp 3730 83
imp 452 3731
imp 3732 83
imp 3733 3666
all 3734
= 373 0
imp 3736 83
imp 372 3737
imp 3738 83
imp 3739 3703
all 3740
all 3741
spec 409 0 1391
spec 3742 220 3743
spec 3735 0 3744
spec 3729 0 3745
= 3720 1
+ 0 0
= 3720 2341
refl 3720
law 3750
subst 3749 3495 0 3540 3751
subst 3747 3748 0 3715 3752
mp 3721 2336 3753
intro 3754
mp 3724 3746 3755
mp 3654 3719 3756
subst 443 1 0 3757 1732
subst 1895 1 111 2186 3758
mp 2402 1391 1391
intro 3760
intro 3761
mp 2405 3334 3762
intro 3763
dne 3764
mp 387 3765 1391
mp 411 3766 1391
subst 1894 0 111 3759 3767
mp 1891 1391 3768
intro 3769
mp 1893 3642 3770
intro 3771
dne 3772
mp 1891 1391 3773
intro 3774
mp 1892 3620 3775
intro 3776
dne 3777
mp 1891 1391 3778
intro 3779
gen 3780
mp 1873 1890 3781
intro 3782
dne 3783
mp 1871 1391 3784
intro 3785
gen 3786
mp 1854 1870 3787
intro 3788
dne 3789
mp 37 1391 3790
intro 3791
gen 3792
mp 1854 1870 3793
intro 3794
dne 3795
intro 3796
intro 3797
intro 3798
gen 3799
gen 3800
gen 3801
gen 3802
gen 3803
mp 1379 1840 3804
intro 3805
+ 1611 843
+ 1358 221
= 3807 3808
imp 3809 83
all 3810
imp 3811 83
imp 3812 83
all 3813
imp 3814 83
imp 3815 1161
imp 1161 3815
imp 3817 83
imp 3816 3818
= 126 1110
imp 442 3820
= 1943 1611
imp 3822 83
all 3823
imp 3824 83
imp 3825 83
imp 1942 3826
imp 3827 83
imp 448 3828
imp 3829 83
imp 3821 3830
imp 3831 83
+ 1663 843
+ 1102 221
= 3833 3834
imp 3835 83
all 3836
imp 3837 83
imp 3838 83
all 3839
imp 3840 83
imp 3841 1969
imp 1969 3841
imp 3843 83
imp 3842 3844
imp 3845 83
imp 1439 3846
imp 3832 3847
= 5 1611
imp 442 3849
= 924 1663
imp 3851 83
all 3852
imp 3853 83
imp 3854 83
imp 923 3855
imp 3856 83
imp 448 3857
imp 3858 83
imp 3850 3859
imp 3860 83
+ 1944 843
+ 1110 221
= 3862 3863
imp 3864 83
all 3865
imp 3866 83
imp 3867 83
all 3868
imp 3869 83
imp 3870 103
imp 103 3870
imp 3872 83
imp 3871 3873
imp 3874 83
imp 1371 3875
imp 3861 3876
all 3877
= 5 1663
imp 442 3879
= 924 1944
imp 3881 83
all 3882
imp 3883 83
imp 3884 83
imp 923 3885
imp 3886 83
imp 448 3887
imp 3888 83
imp 3880 3889
imp 3890 83
+ 1983 843
+ 126 221
= 3892 3893
imp 3894 83
all 3895
imp 3896 83
imp 3897 83
all 3898
imp 3899 83
imp 3900 103
imp 103 3900
imp 3902 83
imp 3901 3903
imp 3904 83
imp 1464 3905
imp 3891 3906
all 3907
all 3908
+ 277 843
= 3910 3893
imp 3911 83
all 3912
imp 3913 83
imp 3914 83
all 3915
imp 3916 83
imp 3917 103
imp 103 3917
imp 3919 83
imp 3918 3920
imp 3921 83
imp 1464 3922
imp 935 3923
all 3924
all 3925
all 3926
spec 750 220 1391
spec 3927 1102 3928
spec 3909 18 3929
spec 3878 111 3930
spec 3848 1 3931
mp 1121 3932 1391
mp 1160 3933 1391
mp 3816 1391 1391
intro 3935
intro 3936
mp 3819 3934 3937
intro 3938
dne 3939
+ 728 843
+ 111 221
= 3941 3942
imp 3943 83
all 3944
imp 3945 83
imp 3946 83
all 3947
imp 3948 83
+ 936 843
= 3950 3893
imp 3951 83
all 3952
imp 3953 83
imp 3954 83
all 3955
imp 3956 83
+ 899 843
+ 277 221
= 3958 3959
imp 3960 83
all 3961
imp 3962 83
imp 3963 83
all 3964
imp 3965 83
= 3950 845
imp 3967 83
all 3968
imp 3969 83
imp 3970 83
all 3971
imp 3972 83
+ 2023 221
= 3833 3974
imp 3975 83
all 3976
imp 3977 83
imp 3978 83
all 3979
imp 3980 83
imp 3973 3981
imp 3966 3982
+ 1196 843
+ 728 221
= 3984 3985
imp 3986 83
all 3987
imp 3988 83
imp 3989 83
all 3990
imp 3991 83
+ 1196 111
+ 3993 843
+ 728 17
+ 3995 221
= 3994 3996
imp 3997 83
all 3998
imp 3999 83
imp 4000 83
all 4001
imp 4002 83
imp 852 4003
imp 3992 4004
all 4005
+ 1199 843
= 4007 3893
imp 4008 83
all 4009
imp 4010 83
imp 4011 83
all 4012
imp 4013 83
+ 1199 111
+ 4015 843
+ 132 221
= 4016 4017
imp 4018 83
all 4019
imp 4020 83
imp 4021 83
all 4022
imp 4023 83
imp 852 4024
imp 4014 4025
all 4026
all 4027
+ 1085 843
= 4029 4017
imp 4030 83
all 4031
imp 4032 83
imp 4033 83
all 4034
imp 4035 83
imp 852 4036
imp 3917 4037
all 4038
all 4039
all 4040
spec 1100 220 1391
spec 4041 277 4042
spec 4028 17 4043
spec 4006 126 4044
spec 3983 5 4045
= 17 17
imp 3957 4047
imp 4047 3957
imp 4049 83
imp 4048 4050
imp 442 4047
= 907 111
imp 4053 83
all 4054
imp 4055 83
imp 4056 83
imp 906 4057
imp 4058 83
imp 448 4059
imp 4060 83
imp 4052 4061
imp 4062 83
= 111 728
imp 442 4064
= 1109 936
imp 4066 83
all 4067
imp 4068 83
imp 4069 83
imp 1108 4070
imp 4071 83
imp 448 4072
imp 4073 83
imp 4065 4074
imp 4075 83
imp 3966 1161
imp 1161 3966
imp 4078 83
imp 4077 4079
imp 4080 83
imp 1293 4081
imp 4076 4082
= 5 936
imp 442 4084
= 924 899
imp 4086 83
all 4087
imp 4088 83
imp 4089 83
imp 923 4090
imp 4091 83
imp 448 4092
imp 4093 83
imp 4085 4094
imp 4095 83
imp 442 1896
= 453 277
imp 4098 83
all 4099
imp 4100 83
imp 4101 83
imp 452 4102
imp 4103 83
imp 448 4104
imp 4105 83
imp 4097 4106
imp 4107 83
imp 3992 103
imp 103 3992
imp 4110 83
imp 4109 4111
imp 4112 83
imp 4108 4113
imp 4096 4114
all 4115
imp 4014 103
imp 103 4014
imp 4118 83
imp 4117 4119
imp 4120 83
imp 1464 4121
imp 2020 4122
all 4123
all 4124
spec 3927 277 3928
spec 4125 17 4126
spec 4116 17 4127
spec 4083 17 4128
mp 1134 4129 1391
+ 3495 17
= 4131 17
imp 4132 83
imp 906 4133
imp 4134 83
= 3501 111
imp 4136 83
imp 452 4137
imp 4138 83
imp 4139 1293
= 2317 126
imp 4141 83
imp 452 4142
imp 4143 83
imp 4144 4108
all 4145
= 373 277
imp 4147 83
imp 372 4148
imp 4149 83
imp 387 963
= 394 728
imp 4152 83
all 4153
imp 4154 83
imp 4155 83
imp 372 4156
imp 4157 83
imp 393 4158
imp 4159 83
imp 4151 4160
imp 4161 83
imp 4150 4162
all 4163
all 4164
spec 409 17 1391
spec 4165 220 4166
spec 4146 0 4167
spec 4140 17 4168
imp 3573 3585
spec 174 17 1391
spec 4170 51 4171
mp 1131 1391 1391
intro 4173
intro 4174
mp 1133 1391 4175
intro 4176
dne 4177
mp 448 4178 2335
mp 1129 4179 3598
intro 4180
dne 4181
mp 906 3588 4182
mp 3569 4172 4183
mp 906 1391 4184
+ 3495 111
= 4186 1
+ 0 17
spec 3 17 1391
+ 1 111
= 4186 4190
refl 4131
law 4192
subst 4191 3495 0 3540 4193
subst 4187 4188 17 4189 4194
mp 4132 4185 4195
intro 4196
mp 4135 4169 4197
mp 4063 4130 4198
mp 4049 1391 1391
intro 4200
intro 4201
mp 4051 4199 4202
intro 4203
dne 4204
mp 4047 4205 2276
mp 3957 4046 4206
= 5 5
imp 3949 4208
imp 4208 3949
imp 4210 83
imp 4209 4211
imp 442 4208
= 924 17
imp 4214 83
all 4215
imp 4216 83
imp 4217 83
imp 923 4218
imp 4219 83
imp 448 4220
imp 4221 83
imp 4213 4222
imp 4223 83
imp 3957 549
imp 549 3957
imp 4226 83
imp 4225 4227
imp 4228 83
imp 1464 4229
imp 1134 4230
imp 3966 103
imp 103 3966
imp 4233 83
imp 4232 4234
imp 4235 83
imp 1293 4236
imp 1909 4237
all 4238
= 3984 3893
imp 4240 83
all 4241
imp 4242 83
imp 4243 83
all 4244
imp 4245 83
imp 4246 103
imp 103 4246
imp 4248 83
imp 4247 4249
imp 4250 83
imp 1464 4251
imp 4096 4252
all 4253
all 4254
spec 3927 126 3928
spec 4255 5 4256
spec 4239 5 4257
spec 4231 5 4258
mp 1147 4259 1391
+ 3495 5
= 4261 5
imp 4262 83
imp 923 4263
imp 4264 83
= 3501 17
imp 4266 83
imp 452 4267
imp 4268 83
imp 4269 1464
= 2317 111
imp 4271 83
imp 452 4272
imp 4273 83
imp 4274 1293
all 4275
= 373 126
imp 4277 83
imp 372 4278
imp 4279 83
imp 387 1896
= 394 277
imp 4282 83
all 4283
imp 4284 83
imp 4285 83
imp 372 4286
imp 4287 83
imp 393 4288
imp 4289 83
imp 4281 4290
imp 4291 83
imp 4280 4292
all 4293
all 4294
spec 409 5 1391
spec 4295 220 4296
spec 4276 0 4297
spec 4270 5 4298
imp 120 3372
spec 174 5 1391
spec 4300 51 4301
mp 1144 1391 1391
intro 4303
intro 4304
mp 1146 1391 4305
intro 4306
dne 4307
mp 448 4308 2335
mp 1142 4309 3385
intro 4310
dne 4311
mp 923 3375 4312
mp 3360 4302 4313
mp 923 1391 4314
= 4131 1
+ 0 5
spec 3 5 1391
= 4131 42
refl 4261
law 4320
subst 4319 3495 0 3540 4321
subst 4316 4317 5 4318 4322
mp 4262 4315 4323
intro 4324
mp 4265 4299 4325
mp 4224 4260 4326
mp 4210 1391 1391
intro 4328
intro 4329
mp 4212 4327 4330
intro 4331
dne 4332
mp 4208 4333 2279
mp 3949 4207 4334
mp 3815 3940 4335
intro 4336
intro 4337
intro 4338
intro 4339
gen 4340
gen 4341
gen 4342
gen 4343
gen 4344
gen 4345
mp 1171 3806 4346
intro 4347
+ 1358 729
= 4349 1087
imp 4350 83
all 4351
imp 4352 83
imp 4353 83
all 4354
imp 4355 83
+ 1358 731
= 1086 4357
imp 4358 83
all 4359
imp 4360 83
imp 4361 83
all 4362
imp 4363 83
+ 728 126
+ 4365 937
* 936 1
+ 1102 4367
= 4366 4368
imp 4369 83
all 4370
imp 4371 83
imp 4372 83
all 4373
imp 4374 83
+ 1102 937
+ 17 4367
= 4376 4377
imp 4378 83
all 4379
imp 4380 83
imp 4381 83
all 4382
imp 4383 83
= 4366 4377
imp 4385 83
all 4386
imp 4387 83
imp 4388 83
all 4389
imp 4390 83
imp 4384 4391
imp 4375 4392
+ 936 277
* 899 5
+ 4394 4395
* 899 1
+ 111 4397
= 4396 4398
imp 4399 83
all 4400
imp 4401 83
imp 4402 83
all 4403
imp 4404 83
+ 111 4395
+ 17 4397
= 4406 4407
imp 4408 83
all 4409
imp 4410 83
imp 4411 83
all 4412
imp 4413 83
= 4396 4407
imp 4415 83
all 4416
imp 4417 83
imp 4418 83
all 4419
imp 4420 83
imp 4414 4421
imp 4405 4422
all 4423
* 1196 5
+ 126 4425
* 1196 1
+ 111 4427
= 4426 4428
imp 4429 83
all 4430
imp 4431 83
imp 4432 83
all 4433
imp 4434 83
+ 111 4425
+ 17 4427
= 4436 4437
imp 4438 83
all 4439
imp 4440 83
imp 4441 83
all 4442
imp 4443 83
= 4426 4437
imp 4445 83
all 4446
imp 4447 83
imp 4448 83
all 4449
imp 4450 83
imp 4444 4451
imp 4435 4452
all 4453
all 4454
spec 309 126 1391
spec 4455 134 4456
spec 4424 18 4457
spec 4393 25 4458
+ 728 937
+ 277 4367
= 4460 4461
imp 4462 83
all 4463
imp 4464 83
imp 4465 83
all 4466
imp 4467 83
+ 3995 937
+ 2023 4367
= 4469 4470
imp 4471 83
all 4472
imp 4473 83
imp 4474 83
all 4475
imp 4476 83
imp 4468 4477
+ 936 4395
= 4479 4398
imp 4480 83
all 4481
imp 4482 83
imp 4483 83
all 4484
imp 4485 83
+ 936 17
+ 4487 4395
+ 618 4397
= 4488 4489
imp 4490 83
all 4491
imp 4492 83
imp 4493 83
all 4494
imp 4495 83
imp 4486 4496
all 4497
+ 132 4425
+ 618 4427
= 4499 4500
imp 4501 83
all 4502
imp 4503 83
imp 4504 83
all 4505
imp 4506 83
imp 4435 4507
all 4508
all 4509
spec 886 126 1391
spec 4510 111 4511
spec 4498 17 4512
spec 4478 5 4513
mp 739 4514 1391
mp 4364 4459 4515
+ 126 937
+ 111 4367
= 4517 4518
imp 4519 83
all 4520
imp 4521 83
imp 4522 83
all 4523
imp 4524 83
+ 597 937
+ 599 4367
= 4526 4527
imp 4528 83
all 4529
imp 4530 83
imp 4531 83
all 4532
imp 4533 83
imp 4525 4534
+ 277 4395
= 4536 4398
imp 4537 83
all 4538
imp 4539 83
imp 4540 83
all 4541
imp 4542 83
+ 17 277
+ 4544 4395
+ 599 4397
= 4545 4546
imp 4547 83
all 4548
imp 4549 83
imp 4550 83
all 4551
imp 4552 83
imp 4543 4553
all 4554
+ 597 4425
+ 599 4427
= 4556 4557
imp 4558 83
all 4559
imp 4560 83
imp 4561 83
all 4562
imp 4563 83
imp 4435 4564
all 4565
all 4566
spec 616 126 1391
spec 4567 5 4568
spec 4555 1 4569
spec 4535 17 4570
mp 1084 4571 1391
mp 4356 4516 4572
intro 4573
intro 4574
gen 4575
gen 4576
gen 4577
gen 4578
gen 4579
mp 1101 4348 4580
intro 4581
= 51 1013
imp 4583 83
all 4584
imp 4585 83
imp 4586 83
imp 1011 4587
imp 4588 83
= 51 1032
imp 4590 83
all 4591
imp 4592 83
imp 4593 83
imp 1030 4594
imp 4595 83
* 5 126
s 4597
+ 4598 1
= 4599 1045
imp 4600 83
all 4601
imp 4602 83
+ 1050 4597
= 51 4604
imp 4605 83
all 4606
imp 4607 83
imp 4608 83
imp 4603 4609
imp 4610 83
imp 4596 4611
imp 1024 4612
all 4613
all 4614
imp 4589 83
imp 4615 4616
imp 4617 83
imp 4618 83
imp 4589 4619
imp 4620 83
imp 4621 83
all 4622
imp 4623 83
spec 1072 51 1391
s 2346
= 1005 4626
imp 4627 83
all 4628
imp 4629 83
* 1 4626
+ 4631 51
= 51 4632
imp 4633 83
all 4634
imp 4635 83
imp 4636 83
imp 4630 4637
imp 4638 83
* 167 51
s 4640
= 7 4641
imp 4642 83
all 4643
imp 4644 83
* 1 4641
+ 4646 5
= 51 4647
imp 4648 83
all 4649
imp 4650 83
imp 4651 83
imp 4645 4652
imp 4653 83
* 5 111
s 4655
+ 4656 1
* 1043 51
s 4658
= 4657 4659
imp 4660 83
all 4661
imp 4662 83
* 1 4659
+ 4664 4655
= 51 4665
imp 4666 83
all 4667
imp 4668 83
imp 4669 83
imp 4663 4670
imp 4671 83
imp 4654 4672
imp 1024 4673
all 4674
all 4675
imp 4639 83
imp 4676 4677
imp 4678 83
imp 4679 83
imp 4639 4680
imp 4681 83
spec 4622 51 1391
+ 220 0
= 4684 4626
spec 4628 0 1391
= 4684 1
= 1 4626
= 4626 1
= 4626 192
refl 4626
law 4691
subst 4690 2346 51 2351 4692
subst 4689 220 2281 2297 4693
subst 4688 4626 2281 4694 4692
= 4684 2341
refl 4684
law 4697
subst 4696 220 2281 2297 4698
subst 4687 2338 2281 2340 4699
subst 4687 2281 4626 4695 4700
mp 4685 4686 4701
intro 4702
mp 4630 1391 4703
* 0 4626
+ 4705 51
= 51 4706
spec 4634 0 1391
= 1 4706
= 4706 1
= 4706 3529
= 4705 1
* 0 2281
spec 49 2281 1391
= 4705 48
refl 4705
law 4716
subst 4715 4626 2281 4694 4717
subst 4712 4713 0 4714 4718
refl 4706
law 4720
subst 4711 4705 0 4719 4721
subst 4710 3527 51 3528 4722
subst 4709 4706 51 4723 4721
mp 4707 4708 4724
intro 4725
mp 4636 4704 4726
intro 4727
mp 4639 1391 4728
= 168 17
imp 4730 83
all 4731
imp 4732 83
spec 180 5 1391
= 528 0
imp 4735 83
all 4736
imp 4737 83
= 528 5
imp 4739 83
all 4740
imp 4741 83
imp 96 4742
imp 4738 4743
= 507 17
imp 4745 83
all 4746
imp 4747 83
= 507 5
imp 4749 83
all 4750
imp 4751 83
imp 107 4752
imp 4748 4753
all 4754
spec 124 6 1391
spec 4755 0 4756
spec 4744 5 4757
mp 1024 4758 1391
mp 3396 4759 3402
mp 4733 4734 4760
intro 4761
dne 4762
intro 4763
intro 4764
gen 4765
gen 4766
mp 4676 1391 4767
mp 4639 4768 4728
intro 4769
mp 4679 4729 4770
intro 4771
mp 4682 4683 4772
intro 4773
mp 4624 4625 4774
intro 4775
gen 4776
mp 1075 4582 4777
intro 4778
mp 979 1391 1391
intro 4780
intro 4781
mp 981 1391 4782
intro 4783
dne 4784
mp 976 1391 1391
intro 4786
intro 4787
mp 978 4785 4788
intro 4789
dne 4790
mp 950 1391 1391
intro 4792
intro 4793
mp 975 4791 4794
intro 4795
dne 4796
mp 944 4797 1391
mp 945 4798 1391
mp 387 4799 1391
mp 411 4800 1391
mp 946 1391 4801
intro 4802
= 4367 1196
* 936 0
= 4805 1
= 1 1196
refl 899
law 4808
subst 4807 899 0 1391 4809
mul0 728
law 4811
subst 4806 0 899 4810 4812
subst 4804 0 17 3621 4813
mp 943 1391 1391
intro 4815
intro 4816
mp 978 4785 4817
intro 4818
dne 4819
mp 940 4820 1391
subst 103 941 899 4814 4821
mp 946 1391 4822
intro 4823
mp 945 4803 4824
intro 4825
dne 4826
mp 946 1391 4827
intro 4828
= 4397 1196
* 899 0
= 4831 1
mul0 936
law 4833
subst 4832 0 899 4810 4834
subst 4830 0 5 3490 4835
mp 939 1391 1391
intro 4837
intro 4838
mp 981 1391 4839
intro 4840
dne 4841
mp 692 4842 1391
subst 103 937 899 4836 4843
mp 946 1391 4844
intro 4845
mp 944 4829 4846
intro 4847
dne 4848
intro 4849
intro 4850
mp 948 1391 4851
mp 973 1391 1391
intro 4853
intro 4854
mp 975 4791 4855
intro 4856
dne 4857
mp 956 1391 1391
intro 4859
intro 4860
mp 972 4858 4861
intro 4862
dne 4863
mp 944 4864 1391
mp 945 4865 1391
mp 387 4866 1391
mp 951 4867 1391
mp 952 1391 4868
intro 4869
= 0 51
imp 342 3397
spec 188 0 1391
spec 4872 51 4873
mp 2748 4874 3196
imp 3666 190
spec 783 220 1391
spec 4876 5 4877
imp 442 549
= 907 5
imp 4880 83
all 4881
imp 4882 83
imp 4883 83
imp 906 4884
imp 4885 83
imp 448 4886
imp 4887 83
imp 4879 4888
imp 4889 83
subst 4890 111 0 1391 1391
mp 3678 4878 4891
subst 412 5 0 4892 2279
subst 1895 5 51 1391 4893
mp 4871 4875 4894
intro 4895
dne 4896
mp 952 1391 4897
intro 4898
mp 945 4870 4899
intro 4900
dne 4901
mp 952 1391 4902
intro 4903
= 4397 899
spec 53 936 1391
subst 4905 51 5 2280 4906
subst 103 937 936 4907 4843
mp 952 1391 4908
intro 4909
mp 944 4904 4910
intro 4911
dne 4912
intro 4913
intro 4914
mp 954 1391 4915
mp 970 1391 1391
intro 4917
intro 4918
mp 972 4858 4919
intro 4920
dne 4921
mp 962 1391 1391
intro 4923
intro 4924
mp 969 4922 4925
intro 4926
dne 4927
mp 944 4928 1391
mp 945 4929 1391
mp 957 4930 1391
mp 411 4931 1391
mp 958 1391 4932
intro 4933
= 4367 936
spec 53 728 1391
subst 4935 51 17 2277 4936
subst 103 941 728 4937 4821
mp 958 1391 4938
intro 4939
mp 945 4934 4940
intro 4941
dne 4942
mp 958 1391 4943
intro 4944
imp 442 387
= 907 0
imp 4947 83
all 4948
imp 4949 83
imp 4950 83
imp 906 4951
imp 4952 83
imp 448 4953
imp 4954 83
imp 4946 4955
imp 4956 83
spec 4876 17 4877
imp 442 1161
= 1109 5
imp 4960 83
all 4961
imp 4962 83
imp 4963 83
imp 1108 4964
imp 4965 83
imp 448 4966
imp 4967 83
imp 4959 4968
imp 4969 83
subst 4970 126 0 1391 1391
mp 4957 4958 4971
subst 388 17 0 4972 2276
subst 1895 17 51 1391 4973
mp 4871 4875 4974
intro 4975
dne 4976
mp 958 1391 4977
intro 4978
mp 944 4945 4979
intro 4980
dne 4981
intro 4982
intro 4983
mp 960 1391 4984
mp 967 1391 1391
intro 4986
intro 4987
mp 969 4922 4988
intro 4989
dne 4990
mp 944 4991 1391
mp 945 4992 1391
mp 957 4993 1391
mp 951 4994 1391
mp 963 1391 4995
intro 4996
mp 963 1391 4897
intro 4998
mp 945 4997 4999
intro 5000
dne 5001
mp 963 1391 5002
intro 5003
mp 963 1391 4977
intro 5005
mp 944 5004 5006
intro 5007
dne 5008
intro 5009
intro 5010
mp 965 4985 5011
intro 5012
mp 985 4916 5013
intro 5014
mp 988 4852 5015
intro 5016
intro 5017
intro 5018
intro 5019
intro 5020
gen 5021
gen 5022
gen 5023
gen 5024
gen 5025
gen 5026
gen 5027
gen 5028
gen 5029
mp 1004 4779 5030
intro 5031
+ 126 843
= 5033 845
imp 5034 83
all 5035
imp 5036 83
imp 5037 83
all 5038
imp 5039 83
imp 1383 219
imp 219 1383
imp 5042 83
imp 5041 5043
imp 5044 83
imp 5040 5045
imp 5045 5040
imp 5047 83
imp 5046 5048
imp 5049 83
spec 867 5 1391
spec 5050 1 5051
mp 862 1391 1391
intro 5053
intro 5054
mp 865 5052 5055
intro 5056
dne 5057
+ 618 843
+ 17 17
+ 5060 221
= 5059 5061
imp 5062 83
all 5063
imp 5064 83
imp 5065 83
all 5066
imp 5067 83
+ 132 843
+ 618 221
= 5069 5070
imp 5071 83
all 5072
imp 5073 83
imp 5074 83
all 5075
imp 5076 83
= 5033 3942
imp 5078 83
all 5079
imp 5080 83
imp 5081 83
all 5082
imp 5083 83
imp 5077 5084
+ 2023 843
= 5086 5070
imp 5087 83
all 5088
imp 5089 83
imp 5090 83
all 5091
imp 5092 83
= 3910 3942
imp 5094 83
all 5095
imp 5096 83
imp 5097 83
all 5098
imp 5099 83
imp 5093 5100
all 5101
all 5085
all 5103
spec 881 220 1391
spec 5104 5 5105
spec 5102 1 5106
spec 5085 1 5107
+ 0 843
= 5109 5061
imp 5110 83
all 5111
imp 5112 83
imp 5113 83
all 5114
imp 5115 83
+ 0 221
= 5059 5117
imp 5118 83
all 5119
imp 5120 83
imp 5121 83
all 5122
imp 5123 83
+ 1358 843
= 5125 5117
imp 5126 83
all 5127
imp 5128 83
imp 5129 83
all 5130
imp 5131 83
= 5109 845
imp 5133 83
all 5134
imp 5135 83
imp 5136 83
all 5137
imp 5138 83
= 5125 845
imp 5140 83
all 5141
imp 5142 83
imp 5143 83
all 5144
imp 5145 83
imp 5139 5146
imp 5132 5147
+ 1102 843
= 5149 3942
imp 5150 83
all 5151
imp 5152 83
imp 5153 83
all 5154
imp 5155 83
= 5149 845
imp 5157 83
all 5158
imp 5159 83
imp 5160 83
all 5161
imp 5162 83
imp 852 5163
imp 5156 5164
all 5165
imp 852 5040
imp 5084 5167
all 5168
all 5169
spec 309 220 1391
spec 5170 8 5171
spec 5166 0 5172
spec 5148 215 5173
= 221 18
imp 5175 83
all 5176
imp 5177 83
+ 17 843
= 5179 5117
imp 5180 83
all 5181
imp 5182 83
imp 5183 83
all 5184
imp 5185 83
imp 225 5186
spec 336 220 1391
spec 5187 8 5188
imp 891 5178
imp 5178 891
imp 5191 83
imp 5190 5192
spec 230 8 1391
mp 5190 1391 1391
intro 5195
intro 5196
mp 5193 5194 5197
intro 5198
dne 5199
mp 891 5200 1391
mp 5178 5189 5201
mp 5124 5174 5202
+ 5060 843
= 5204 5117
imp 5205 83
all 5206
imp 5207 83
imp 5208 83
all 5209
imp 5210 83
+ 111 111
+ 5212 843
= 5213 845
imp 5214 83
all 5215
imp 5216 83
imp 5217 83
all 5218
imp 5219 83
+ 5212 221
= 5179 5221
imp 5222 83
all 5223
imp 5224 83
imp 5225 83
all 5226
imp 5227 83
imp 5220 5228
= 5179 3942
imp 5230 83
all 5231
imp 5232 83
imp 5233 83
all 5234
imp 5235 83
imp 852 5236
all 5237
spec 333 220 1391
spec 5238 215 5239
spec 5229 0 5240
+ 5 5
= 221 5242
imp 5243 83
all 5244
imp 5245 83
spec 5187 215 5188
= 5242 215
imp 5248 83
all 5249
imp 5250 83
imp 5251 5246
imp 5246 5251
imp 5253 83
imp 5252 5254
spec 230 215 1391
mp 5252 1391 1391
intro 5257
intro 5258
mp 5255 5256 5259
intro 5260
dne 5261
= 215 215
spec 5249 1 1391
refl 215
law 5265
mp 5263 5264 5266
intro 5267
mp 5251 5262 5268
mp 5246 5247 5269
mp 5211 5241 5270
mp 5116 5203 5271
mp 5068 5108 5272
mp 852 5058 5273
intro 5274
mp 892 1391 5275
mp 5191 1391 1391
intro 5277
intro 5278
mp 5193 5194 5279
intro 5280
dne 5281
imp 5186 225
spec 275 220 1391
spec 5283 8 5284
= 5125 5221
imp 5286 83
all 5287
imp 5288 83
imp 5289 83
all 5290
imp 5291 83
imp 5220 5146
imp 5292 5293
spec 5166 215 5172
spec 5294 0 5295
imp 5084 5077
imp 5100 5093
all 5298
all 5297
all 5300
spec 886 220 1391
spec 5301 5 5302
spec 5299 1 5303
spec 5297 1 5304
mp 863 1391 1391
intro 5306
intro 5307
mp 865 5052 5308
intro 5309
dne 5310
mp 861 5311 1391
mp 852 5305 5312
mp 5068 5296 5313
mp 5211 5314 5270
mp 5124 5285 5315
mp 5178 5282 5316
intro 5317
mp 893 5276 5318
intro 5319
gen 5320
gen 5321
mp 898 5032 5322
intro 5323
+ 1085 941
= 5325 4357
imp 5326 83
all 5327
imp 5328 83
spec 4373 5 1391
spec 5327 1 1391
= 5325 1
+ 279 17
+ 277 941
+ 5334 111
= 5335 1
+ 281 17
+ 126 729
+ 5338 111
= 5339 1
* 1 277
+ 5341 599
= 1 4349
= 4349 1
+ 599 5341
+ 111 126
* 5 728
+ 5346 5347
= 5348 1
+ 5341 111
+ 17 5350
+ 5347 1
+ 111 5352
+ 5347 112
= 5353 5354
+ 126 8
+ 5 127
= 5356 5357
all 5358
spec 34 17 1391
spec 5359 5341 5360
spec 5355 111 5361
+ 111 5341
+ 17 5363
+ 126 5347
+ 111 5365
= 5366 112
+ 1 126
= 127 5368
spec 15 111 1391
spec 5369 5341 5370
refl 5364
law 5372
subst 5367 5363 5350 5371 5373
+ 5346 1
+ 111 127
= 5375 5376
+ 1400 1
= 5378 5356
all 5379
spec 23 17 1391
spec 5380 111 5381
spec 5377 5341 5382
subst 5349 5364 5351 5374 5383
subst 5349 5351 5342 5362 5384
+ 5346 729
= 5386 5375
* 1 728
= 731 5388
spec 66 277 1391
spec 5389 1 5390
refl 600
law 5392
subst 5387 280 5341 5391 5393
+ 1 729
= 4349 5395
spec 5369 17 5370
refl 870
law 5398
subst 5396 618 599 5397 5399
subst 5344 600 5345 5394 5400
subst 5344 5345 5342 5385 5401
subst 5343 870 5342 5402 5399
+ 5350 17
+ 5347 126
+ 5405 111
= 5406 1
+ 5341 618
+ 5347 1358
= 5409 5352
refl 5408
law 5411
subst 5410 618 599 5397 5412
+ 5405 1
+ 5347 127
= 5414 5415
* 17 936
+ 5417 5
+ 5418 1
+ 5417 8
= 5419 5420
all 5421
spec 23 5341 1391
spec 5422 111 5423
spec 5416 17 5424
subst 5407 5408 5342 5413 5425
= 5339 4190
= 5338 1
= 5338 127
refl 281
law 5430
subst 5429 280 5341 5391 5431
subst 5428 5363 5350 5371 5432
refl 5337
law 5434
subst 5427 281 5350 5433 5435
subst 5340 5404 5342 5426 5436
subst 5340 5342 870 5403 5437
= 5335 4190
refl 5333
law 5440
subst 5439 279 281 1391 5441
subst 5336 5337 870 5438 5442
+ 1040 597
= 1 5335
+ 1040 126
+ 5446 17
* 17 728
+ 5448 277
+ 5449 111
= 5450 1
+ 1040 132
+ 5448 1085
+ 5448 1
= 5453 5454
+ 277 1
+ 1 277
= 5456 5457
spec 15 126 1391
spec 5458 17 5459
refl 5452
law 5461
subst 5455 132 597 5460 5462
+ 5449 1
+ 5448 5456
= 5464 5465
* 111 936
+ 5467 5
+ 5468 1
+ 5467 8
= 5469 5470
all 5471
spec 23 1040 1391
spec 5472 126 5473
spec 5466 17 5474
subst 5451 5452 5444 5463 5475
= 5334 1
+ 126 1040
spec 5458 1040 5459
= 5334 5456
spec 5389 5 5390
refl 279
law 5482
subst 5480 278 1040 5481 5483
subst 5477 5478 5446 5479 5484
subst 5439 279 5446 5485 5441
subst 5336 5447 5444 5476 5486
subst 5445 5333 5444 5487 5441
+ 597 1040
+ 111 277
+ 5490 5448
= 5491 1
+ 17 5446
+ 111 5454
+ 5448 112
= 5494 5495
spec 5359 1040 5360
spec 5496 126 5497
+ 17 5478
+ 277 5448
+ 111 5500
= 5501 112
refl 5499
law 5503
subst 5502 5478 5446 5479 5504
+ 5490 1
+ 111 5456
= 5506 5507
spec 5380 126 5381
spec 5508 1040 5509
subst 5492 5499 5493 5505 5510
subst 5492 5493 5444 5498 5511
+ 5490 941
= 5513 5506
refl 598
law 5515
subst 5514 278 1040 5481 5516
+ 1 941
= 5325 5518
refl 869
law 5520
subst 5519 132 597 5460 5521
subst 5332 598 5489 5517 5522
subst 5332 5489 5444 5512 5523
subst 5332 5444 5333 5488 5524
subst 5332 5333 870 5443 5525
mp 871 5331 5526
intro 5527
mp 5329 5330 5528
intro 5529
mp 4375 1391 5530
intro 5531
gen 5532
mp 284 1391 5533
intro 5534
dne 5535
mp 4364 1391 5536
intro 5537
gen 5538
mp 287 1391 5539
intro 5540
dne 5541
intro 5542
gen 5543
gen 5544
gen 5545
gen 5546
mp 887 5324 5547
intro 5548
= 5334 732
imp 5550 83
all 5551
imp 5552 83
spec 4466 5 1391
spec 5551 1 1391
+ 17 279
+ 17 281
= 5556 5557
+ 1 5334
+ 1 5338
= 5559 5560
= 5334 5338
imp 5561 5562
* 936 111
+ 728 5564
+ 1 5565
= 5566 13
= 5565 5
imp 5567 5568
all 5569
spec 46 279 1391
spec 5570 281 5571
spec 5563 17 5572
+ 111 5334
= 5574 1
+ 111 5338
= 1 5576
= 5576 1
= 5576 112
refl 5557
law 5580
subst 5579 281 5350 5433 5581
subst 5578 5351 5342 5362 5582
subst 5577 5557 5342 5583 5581
subst 5344 5342 5557 5584 5402
subst 5332 870 5557 5585 1391
= 1 5325
subst 5587 869 5444 5524 5521
= 5574 112
refl 5556
law 5590
subst 5589 279 5446 5485 5591
subst 5575 5493 5444 5498 5592
subst 5575 5444 869 5588 5593
subst 5575 869 5557 5586 5594
mp 5558 5573 5595
mp 282 5555 5596
intro 5597
mp 5553 5554 5598
intro 5599
mp 4468 1391 5600
intro 5601
gen 5602
mp 873 1391 5603
intro 5604
dne 5605
mp 739 1391 5606
intro 5607
gen 5608
mp 876 1391 5609
intro 5610
dne 5611
intro 5612
gen 5613
gen 5614
gen 5615
gen 5616
mp 882 5549 5617
intro 5618
spec 230 1 1391
mp 227 1391 1391
intro 5621
intro 5622
mp 229 5620 5623
intro 5624
dne 5625
spec 5283 1 5284
= 844 5117
imp 5628 83
all 5629
imp 5630 83
imp 5631 83
all 5632
imp 5633 83
= 844 3893
imp 5635 83
all 5636
imp 5637 83
imp 5638 83
all 5639
imp 5640 83
imp 5040 852
imp 5641 5642
spec 5170 1 5171
spec 5169 5 5644
spec 5643 0 5645
= 5179 3893
imp 5647 83
all 5648
imp 5649 83
imp 5650 83
all 5651
imp 5652 83
imp 5040 5653
spec 5238 5 5239
spec 5654 1 5655
mp 852 5656 1391
mp 5236 5646 5657
= 221 17
imp 5659 83
all 5660
imp 5661 83
spec 5187 5 5188
imp 856 5662
imp 5662 856
imp 5665 83
imp 5664 5666
spec 230 5 1391
mp 5664 1391 1391
intro 5669
intro 5670
mp 5667 5668 5671
intro 5672
dne 5673
mp 856 5674 1391
mp 5662 5663 5675
mp 5634 5658 5676
mp 5186 5627 5677
mp 225 5626 5678
intro 5679
mp 857 1391 5680
mp 5665 1391 1391
intro 5682
intro 5683
mp 5667 5668 5684
intro 5685
dne 5686
spec 5283 5 5284
= 3910 845
imp 5689 83
all 5690
imp 5691 83
imp 5692 83
all 5693
imp 5694 83
imp 852 5695
imp 5100 5696
all 5697
spec 5170 5 5171
spec 5698 1 5699
spec 5168 0 5700
spec 5238 1 5239
spec 5237 5 5702
mp 5236 5703 5657
mp 852 5701 5704
spec 5187 1 5188
mp 226 1391 1391
intro 5707
intro 5708
mp 229 5620 5709
intro 5710
dne 5711
mp 219 5712 1391
mp 225 5706 5713
mp 5186 5705 5714
mp 5634 5688 5715
mp 5662 5687 5716
intro 5717
mp 858 5681 5718
intro 5719
intro 5720
mp 862 1391 5721
imp 856 83
+ 51 843
= 5724 845
imp 5725 83
all 5726
imp 5727 83
imp 5728 83
all 5729
imp 5730 83
+ 51 221
= 844 5732
imp 5733 83
all 5734
imp 5735 83
imp 5736 83
all 5737
imp 5738 83
= 5033 5732
imp 5740 83
all 5741
imp 5742 83
imp 5743 83
all 5744
imp 5745 83
imp 5731 5040
imp 5746 5747
spec 5698 51 5699
spec 5748 1 5749
imp 1293 465
imp 1383 83
all 5751
imp 5752 5753
imp 5753 5752
imp 5755 83
imp 5754 5756
spec 841 17 1391
mp 5754 1391 1391
intro 5759
intro 5760
mp 5757 5758 5761
intro 5762
dne 5763
mp 5752 5764 1391
spec 5751 1 5765
mp 1464 5766 1391
spec 5237 17 5702
= 5179 3959
imp 5769 83
all 5770
imp 5771 83
imp 5772 83
all 5773
imp 5774 83
imp 1293 5775
imp 411 1896
= 422 277
imp 5778 83
all 5779
imp 5780 83
imp 5781 83
imp 421 5782
imp 5783 83
imp 417 5784
imp 5785 83
imp 5777 5786
imp 5787 83
+ 728 238
= 261 5789
imp 5790 83
all 5791
imp 5792 83
imp 5793 83
all 5794
imp 5795 83
imp 5788 5796
all 5797
spec 584 17 1391
spec 5798 220 5799
spec 5776 1 5800
mp 1464 5801 1391
mp 5653 5768 5802
subst 5695 1 51 5767 5803
mp 5746 1391 5804
intro 5805
gen 5806
mp 1466 1471 5807
intro 5808
dne 5809
mp 5739 5750 5810
= 5179 5732
imp 5812 83
all 5813
imp 5814 83
imp 5815 83
all 5816
imp 5817 83
spec 5237 51 5702
imp 464 83
all 5820
spec 437 1 1391
spec 436 220 5822
imp 1464 465
all 5824
imp 5723 5825
imp 5825 5723
imp 5827 83
imp 5826 5828
spec 841 5 1391
mp 5826 1391 1391
intro 5831
intro 5832
mp 5829 5830 5833
intro 5834
dne 5835
mp 1385 1391 1391
intro 5837
intro 5838
mp 1387 1391 5839
intro 5840
dne 5841
mp 856 5842 1391
mp 1383 1391 5843
intro 5844
mp 5723 5836 5845
spec 5824 1 5846
mp 464 5847 1391
imp 1464 5653
+ 277 238
= 261 5850
imp 5851 83
all 5852
imp 5853 83
imp 5854 83
all 5855
imp 5856 83
imp 818 5857
all 5858
spec 584 5 1391
spec 5859 220 5860
spec 5849 1 5861
mp 464 5862 1391
mp 5236 5703 5863
subst 5040 1 51 5848 5864
mp 5739 1391 5865
intro 5866
gen 5867
mp 5821 5823 5868
intro 5869
dne 5870
mp 5818 5819 5871
mp 5731 5811 5872
mp 852 1391 5873
intro 5874
= 5033 5117
imp 5876 83
all 5877
imp 5878 83
imp 5879 83
all 5880
imp 5881 83
imp 5139 5040
imp 5882 5883
spec 5698 0 5699
spec 5884 1 5885
mp 5634 5886 5676
spec 5237 0 5702
mp 857 1391 1391
intro 5889
intro 5890
mp 860 1391 5891
intro 5892
dne 5893
mp 856 5894 1391
mp 219 5712 5895
mp 225 5706 5896
mp 5186 5888 5897
mp 5139 5887 5898
mp 852 1391 5899
intro 5900
mp 5723 5875 5901
intro 5902
dne 5903
intro 5904
mp 863 5722 5905
intro 5906
gen 5907
gen 5908
mp 868 5619 5909
intro 5910
imp 1464 466
spec 468 5 1391
spec 5912 1 5913
mp 464 5914 1391
imp 190 5662
imp 5662 190
imp 5917 83
imp 5916 5918
= 221 111
imp 5920 83
all 5921
imp 5922 83
imp 190 5923
imp 5923 190
imp 5925 83
imp 5924 5926
imp 5927 83
imp 1464 5928
= 70 126
imp 5930 83
all 5931
imp 5932 83
imp 190 5933
imp 5933 190
imp 5935 83
imp 5934 5936
imp 5937 83
imp 818 5938
all 5939
spec 796 5 1391
spec 5940 220 5941
spec 5929 1 5942
mp 464 5943 1391
mp 5916 1391 1391
intro 5945
intro 5946
mp 5919 5944 5947
intro 5948
dne 5949
mp 190 5950 1391
mp 5662 5687 5951
mp 856 1391 5952
intro 5953
mp 191 5915 5954
intro 5955
gen 5956
intro 5957
mp 837 1391 5958
spec 5824 1 1391
mp 464 5960 1391
imp 1464 190
all 5962
imp 856 5963
imp 5963 856
imp 5965 83
imp 5964 5966
spec 832 5 1391
mp 5964 1391 1391
intro 5969
intro 5970
mp 5967 5968 5971
intro 5972
dne 5973
mp 856 5974 1391
spec 5962 1 5975
mp 464 5976 1391
subst 443 1 0 5977 1732
subst 1895 1 51 5961 5978
mp 4871 4875 5979
mp 83 1391 5980
intro 5981
gen 5982
mp 5821 5823 5983
intro 5984
dne 5985
intro 5986
intro 5987
mp 838 5959 5988
intro 5989
gen 5990
mp 842 5911 5991
intro 5992
+ 111 69
+ 0 70
= 5994 5995
imp 5996 83
all 5997
imp 5998 83
imp 5999 83
all 6000
imp 6001 83
imp 433 190
all 6003
imp 342 6004
imp 6002 6005
spec 824 1 1391
spec 823 0 6007
spec 6006 220 6008
mp 5186 6009 5714
= 2281 220
spec 446 51 1391
mp 6011 6012 2300
intro 6013
mp 448 6010 6014
intro 6015
mp 828 1391 6016
spec 5962 1 1391
mp 464 6018 1391
subst 5040 1 0 6019 5864
mp 5634 1391 6020
intro 6021
gen 6022
mp 5821 5823 6023
intro 6024
dne 6025
mp 5186 5627 6026
mp 225 5626 6027
intro 6028
mp 829 6017 6029
intro 6030
gen 6031
mp 833 5993 6032
intro 6033
= 528 17
imp 6035 83
all 6036
imp 6037 83
= 168 126
imp 6039 83
all 6040
imp 6041 83
imp 474 103
imp 6042 6043
imp 297 6044
all 6045
spec 663 5 1391
spec 6046 1 6047
spec 661 17 6048
+ 277 147
= 6050 574
imp 6051 83
all 6052
imp 6053 83
imp 6054 83
all 6055
imp 6056 83
+ 728 313
= 312 6058
imp 6059 83
all 6060
imp 6061 83
imp 6062 83
all 6063
imp 6064 83
+ 728 311
= 6066 314
imp 6067 83
all 6068
imp 6069 83
imp 6070 83
all 6071
imp 6072 83
imp 6073 321
imp 6065 6074
+ 111 731
= 5338 6076
imp 6077 83
all 6078
imp 6079 83
imp 6080 83
all 6081
imp 6082 83
= 5338 1077
imp 6084 83
all 6085
imp 6086 83
imp 6087 83
all 6088
imp 6089 83
imp 1084 6090
imp 6083 6091
all 6092
all 6093
spec 309 5 1391
spec 6094 1 6095
spec 307 111 6096
spec 6075 17 6097
= 322 6058
imp 6099 83
all 6100
imp 6101 83
imp 6102 83
all 6103
imp 6104 83
imp 4292 6105
imp 411 963
= 422 728
imp 6108 83
all 6109
imp 6110 83
imp 6111 83
imp 421 6112
imp 6113 83
imp 417 6114
imp 6115 83
imp 6107 6116
imp 6117 83
+ 936 238
= 261 6119
imp 6120 83
all 6121
imp 6122 83
imp 6123 83
all 6124
imp 6125 83
imp 6118 6126
all 6127
spec 584 111 1391
spec 6128 5 6129
spec 6106 1 6130
mp 818 6131 1391
mp 5857 6098 6132
mp 6057 6133 1391
mp 581 6049 6134
mp 815 1391 1391
intro 6136
intro 6137
mp 817 1391 6138
intro 6139
dne 6140
= 338 350
imp 6142 83
all 6143
imp 6144 83
= 338 506
imp 6146 83
all 6147
imp 6148 83
imp 4752 342
imp 6149 6150
imp 107 342
imp 417 6152
all 6153
spec 124 51 1391
spec 6154 167 6155
spec 6151 5 6156
imp 96 348
spec 174 0 1391
spec 6158 17 6159
mp 3609 6160 3611
mp 6145 6157 6161
mp 6038 6162 1391
mp 417 6141 6163
mp 421 1391 1391
intro 6165
intro 6166
mp 813 6164 6167
intro 6168
dne 6169
mp 421 6135 6170
mp 6038 6171 1391
intro 6172
gen 6173
intro 6174
intro 6175
gen 6176
gen 6177
gen 6178
mp 825 6034 6179
intro 6180
+ 126 147
= 6182 262
imp 6183 83
all 6184
imp 6185 83
imp 6186 83
all 6187
imp 6188 83
+ 0 313
= 322 6190
imp 6191 83
all 6192
imp 6193 83
imp 6194 83
all 6195
imp 6196 83
imp 6197 250
spec 275 5 1391
spec 6198 17 6199
+ 277 311
= 6201 314
imp 6202 83
all 6203
imp 6204 83
imp 6205 83
all 6206
imp 6207 83
+ 17 278
= 6209 281
imp 6210 83
all 6211
imp 6212 83
imp 6213 83
all 6214
imp 6215 83
imp 297 6216
all 6217
spec 333 5 1391
spec 6218 1 6219
spec 331 17 6220
+ 277 313
= 322 6222
imp 6223 83
all 6224
imp 6225 83
imp 6226 83
all 6227
imp 6228 83
imp 405 6229
spec 5798 5 5799
spec 6230 1 6231
mp 433 6232 1391
mp 581 6221 6233
subst 6208 1 0 1391 6234
mp 6189 6200 6235
intro 6236
mp 789 1391 6237
imp 3703 83
all 6239
imp 781 83
all 6241
imp 6242 83
spec 437 0 1391
spec 6243 5 6244
imp 940 190
= 338 126
imp 6247 83
all 6248
imp 6249 83
+ 313 5
= 6251 0
imp 6252 83
all 6253
imp 6254 83
imp 6255 83
imp 474 6256
imp 6257 83
imp 6250 6258
imp 6259 83
imp 6246 6260
imp 6261 83
imp 6262 190
spec 783 17 1391
spec 6263 1 6264
mp 3703 6265 1391
= 6201 6190
imp 6267 83
all 6268
imp 6269 83
imp 6270 83
all 6271
imp 6272 83
imp 6273 103
imp 103 6273
imp 6275 83
imp 6274 6276
imp 940 901
= 528 126
imp 6279 83
all 6280
imp 6281 83
+ 313 111
= 6283 277
imp 6284 83
all 6285
imp 6286 83
imp 6287 83
imp 6282 6288
imp 6289 83
imp 6250 6290
imp 6291 83
imp 6278 6292
imp 6293 83
+ 728 278
+ 0 280
= 6295 6296
imp 6297 83
all 6298
imp 6299 83
imp 6300 83
all 6301
imp 6302 83
imp 6303 549
imp 549 6303
imp 6305 83
imp 6304 6306
imp 6307 83
imp 6262 6308
imp 6294 6309
= 5 277
imp 692 6311
= 703 728
imp 6313 83
all 6314
imp 6315 83
imp 6316 83
imp 702 6317
imp 6318 83
imp 698 6319
imp 6320 83
imp 6312 6321
imp 6322 83
imp 692 190
= 716 0
imp 6325 83
all 6326
imp 6327 83
imp 6328 83
imp 542 6329
imp 6330 83
imp 698 6331
imp 6332 83
imp 6324 6333
imp 6334 83
+ 936 729
+ 0 731
= 6336 6337
imp 6338 83
all 6339
imp 6340 83
imp 6341 83
all 6342
imp 6343 83
imp 6344 103
imp 103 6344
imp 6346 83
imp 6345 6347
imp 6348 83
imp 6335 6349
imp 6323 6350
all 6351
imp 1229 1897
= 338 728
imp 6354 83
all 6355
imp 6356 83
= 168 728
imp 6358 83
all 6359
imp 6360 83
+ 731 17
= 6362 936
imp 6363 83
all 6364
imp 6365 83
imp 6366 83
imp 6361 6367
imp 6368 83
imp 6357 6369
imp 6370 83
imp 6353 6371
imp 6372 83
imp 1229 412
= 7 728
imp 6375 83
all 6376
imp 6377 83
+ 731 5
= 6379 111
imp 6380 83
all 6381
imp 6382 83
imp 6383 83
imp 6378 6384
imp 6385 83
imp 6357 6386
imp 6387 83
imp 6374 6388
imp 6389 83
+ 899 937
+ 126 4367
= 6391 6392
imp 6393 83
all 6394
imp 6395 83
imp 6396 83
all 6397
imp 6398 83
imp 6399 103
imp 103 6399
imp 6401 83
imp 6400 6402
imp 6403 83
imp 6390 6404
imp 6373 6405
all 6406
all 6407
imp 1228 693
= 168 936
imp 6410 83
all 6411
imp 6412 83
+ 4367 17
= 6414 126
imp 6415 83
all 6416
imp 6417 83
imp 6418 83
imp 6413 6419
imp 6420 83
imp 1234 6421
imp 6422 83
imp 6409 6423
imp 6424 83
imp 1228 412
= 7 936
imp 6427 83
all 6428
imp 6429 83
+ 4367 5
= 6431 111
imp 6432 83
all 6433
imp 6434 83
imp 6435 83
imp 6430 6436
imp 6437 83
imp 1234 6438
imp 6439 83
imp 6426 6440
imp 6441 83
+ 126 4397
= 4536 6443
imp 6444 83
all 6445
imp 6446 83
imp 6447 83
all 6448
imp 6449 83
imp 6450 103
imp 103 6450
imp 6452 83
imp 6451 6453
imp 6454 83
imp 6442 6455
imp 6425 6456
all 6457
all 6458
all 6459
spec 750 17 1391
spec 6460 111 6461
spec 6408 0 6462
spec 6352 5 6463
spec 6310 1 6464
mp 764 6465 1391
mp 3703 6466 1391
mp 6274 1391 1391
intro 6468
intro 6469
mp 6277 6467 6470
intro 6471
dne 6472
= 238 126
imp 6474 83
all 6475
imp 6476 83
= 313 5
imp 6478 83
all 6479
imp 6480 83
= 6209 6296
imp 6482 83
all 6483
imp 6484 83
imp 6485 83
all 6486
imp 6487 83
imp 6481 6488
spec 336 17 1391
spec 6489 111 6490
mp 6477 6491 1391
mp 6273 6473 6492
subst 549 1 0 6266 6493
mp 411 1391 6494
intro 6495
gen 6496
mp 6240 6245 6497
intro 6498
dne 6499
intro 6500
mp 790 6238 6501
intro 6502
intro 6503
gen 6504
gen 6505
gen 6506
mp 797 6181 6507
intro 6508
imp 411 2436
+ 70 0
= 6511 0
imp 6512 83
all 6513
imp 6514 83
imp 6515 83
imp 417 6516
imp 6517 83
imp 417 6518
imp 6519 83
imp 6510 6520
imp 6521 83
imp 940 411
+ 313 17
= 6524 0
imp 6525 83
all 6526
imp 6527 83
imp 6528 83
imp 6042 6529
imp 6530 83
imp 6250 6531
imp 6532 83
imp 6523 6533
imp 6534 83
imp 6262 103
imp 6535 6536
all 6537
spec 3707 5 3708
spec 6538 1 6539
spec 3705 0 6540
mp 781 6541 1391
intro 2726
mp 6510 1391 6543
mp 417 1391 1391
* 5 0
+ 6546 0
= 6547 0
spec 6513 0 1391
* 17 0
+ 6550 0
= 6551 1
= 6551 2341
mul0 5
law 6554
refl 6547
law 6556
subst 6553 6546 0 6555 6557
subst 6552 3748 0 3715 6558
mp 6548 6549 6559
intro 6560
mp 6515 6545 6561
intro 6562
intro 6563
mp 6519 6544 6564
intro 6565
mp 6522 6542 6566
intro 6567
gen 6568
gen 6569
mp 784 6509 6570
intro 6571
imp 6282 755
imp 6573 83
= 6524 277
imp 6575 83
all 6576
imp 6577 83
imp 6578 83
imp 6042 6579
imp 6580 83
imp 532 6576
imp 6582 83
imp 1871 83
imp 103 6584
= 507 277
imp 6586 83
all 6587
imp 6588 83
+ 311 111
= 6590 277
imp 6591 83
imp 6589 6592
imp 6593 83
= 1938 728
imp 6595 83
all 6596
imp 6597 83
* 277 17
+ 6599 126
= 6600 728
imp 6601 83
imp 6598 6602
imp 6603 83
+ 278 1
= 6605 728
imp 6606 83
imp 6378 6607
imp 6608 83
imp 1969 83
imp 37 6610
imp 6611 83
imp 6609 6612
imp 6604 6613
= 1977 936
imp 6615 83
all 6616
imp 6617 83
* 728 111
+ 6619 277
= 6620 936
imp 6621 83
imp 6618 6622
imp 6623 83
+ 729 1
= 6625 936
imp 6626 83
imp 6430 6627
imp 6628 83
imp 1894 83
imp 548 6630
imp 6631 83
imp 6629 6632
imp 6624 6633
all 6634
= 528 899
imp 6636 83
all 6637
imp 6638 83
+ 1268 17
= 6640 899
imp 6641 83
imp 6639 6642
imp 6643 83
+ 937 1
= 6645 899
imp 6646 83
imp 1238 6647
imp 6648 83
= 126 5
imp 6650 550
imp 6651 83
imp 6649 6652
imp 6644 6653
all 6654
all 6655
= 528 1196
imp 6657 83
all 6658
imp 6659 83
* 899 111
+ 6661 17
= 6662 1196
imp 6663 83
imp 6660 6664
imp 6665 83
= 7 1196
imp 6667 83
all 6668
imp 6669 83
+ 4395 1
= 6671 1196
imp 6672 83
imp 6670 6673
imp 6674 83
imp 6675 552
imp 6666 6676
all 6677
all 6678
all 6679
= 534 1199
imp 6681 83
imp 532 6682
imp 6683 83
= 543 1199
imp 6685 83
imp 542 6686
imp 6687 83
imp 6688 552
imp 6684 6689
all 6690
all 6691
all 6692
all 6693
spec 559 277 1391
spec 6694 126 6695
spec 6680 5 6696
spec 6656 111 6697
spec 6635 1 6698
spec 6614 17 6699
mp 6594 6700 1391
mp 6583 6701 1391
mp 1871 1391 1391
intro 6703
intro 6704
mp 6585 6702 6705
intro 6706
dne 6707
intro 6708
mp 532 1391 1391
mp 6575 6710 1391
intro 6711
mp 6583 6709 6712
mp 1871 1391 6713
intro 6714
gen 6715
mp 6577 1391 6716
intro 6717
dne 6718
intro 6719
mp 6578 1391 1391
intro 6721
intro 6722
mp 6580 1391 6723
intro 6724
dne 6725
mp 6578 6720 6726
intro 6727
mp 6042 1391 1391
intro 6729
intro 6730
mp 6580 1391 6731
intro 6732
dne 6733
mp 6042 6728 6734
intro 6735
imp 940 1135
imp 6250 6581
imp 6738 83
imp 6737 6739
mp 6738 1391 1391
intro 6741
intro 6742
mp 6740 1391 6743
intro 6744
dne 6745
= 0 111
imp 6747 83
= 2 126
imp 6749 83
all 6750
imp 6751 83
spec 3399 111 3400
spec 96 111 1391
mp 6752 6753 6754
subst 190 0 111 1391 2726
mp 940 1391 6756
intro 6757
mp 6748 6755 6758
mp 6250 6746 6759
mp 6581 6736 6760
intro 6761
mp 6282 1391 1391
mp 754 6763 1391
intro 6764
mp 6574 6762 6765
mp 37 1391 6766
intro 6767
gen 6768
mp 756 1391 6769
intro 6770
dne 6771
intro 6772
mp 757 1391 1391
intro 6774
intro 6775
mp 759 1391 6776
intro 6777
dne 6778
mp 757 6773 6779
intro 6780
mp 658 1391 1391
intro 6782
intro 6783
mp 759 1391 6784
intro 6785
dne 6786
mp 658 6781 6787
intro 6788
mp 761 1391 1391
intro 6790
intro 6791
mp 763 1391 6792
intro 6793
dne 6794
mp 393 6795 3616
mp 760 6789 6796
mp 103 1391 6797
intro 6798
mp 389 1391 1391
intro 6800
intro 6801
mp 404 1391 6802
intro 6803
dne 6804
mp 387 6805 1391
subst 443 1 111 6806 1732
mp 752 1391 1391
intro 6808
intro 6809
mp 763 1391 6810
intro 6811
dne 6812
mp 387 6813 1391
subst 549 111 1 6807 6814
mp 103 1391 6815
intro 6816
mp 1892 6799 6817
intro 6818
dne 6819
intro 6820
intro 6821
gen 6822
gen 6823
gen 6824
gen 6825
mp 770 6572 6826
intro 6827
= 4517 4377
imp 6829 83
all 6830
imp 6831 83
imp 6832 83
all 6833
imp 6834 83
= 528 728
imp 6836 83
all 6837
imp 6838 83
imp 6378 549
imp 6839 6840
imp 6835 6841
imp 6430 103
imp 6413 6843
imp 4414 6844
all 6845
spec 663 126 1391
spec 6846 5 6847
spec 6842 1 6848
= 730 1077
imp 6850 83
all 6851
imp 6852 83
imp 6853 83
all 6854
imp 6855 83
+ 277 731
= 1076 6857
imp 6858 83
all 6859
imp 6860 83
imp 6861 83
all 6862
imp 6863 83
+ 728 4367
= 4517 6865
imp 6866 83
all 6867
imp 6868 83
imp 6869 83
all 6870
imp 6871 83
= 4460 4377
imp 6873 83
all 6874
imp 6875 83
imp 6876 83
all 6877
imp 6878 83
imp 6879 6835
imp 6872 6880
= 4536 4407
imp 6882 83
all 6883
imp 6884 83
imp 6885 83
all 6886
imp 6887 83
imp 4414 6888
imp 4543 6889
all 6890
spec 4455 5 4456
spec 6891 111 6892
spec 6881 1 6893
imp 1229 1896
= 6379 277
imp 6896 83
all 6897
imp 6898 83
imp 6899 83
imp 6378 6900
imp 6901 83
imp 6357 6902
imp 6903 83
imp 6895 6904
imp 6905 83
+ 17 937
= 6907 6865
imp 6908 83
all 6909
imp 6910 83
imp 6911 83
all 6912
imp 6913 83
imp 6906 6914
spec 6128 126 6129
spec 6915 5 6916
mp 714 6917 1391
mp 6864 6894 6918
+ 277 937
= 6920 4377
imp 6921 83
all 6922
imp 6923 83
imp 6924 83
all 6925
imp 6926 83
imp 6927 6879
imp 4468 6928
= 4479 4407
imp 6930 83
all 6931
imp 6932 83
imp 6933 83
all 6934
imp 6935 83
imp 4414 6936
imp 4486 6937
all 6938
spec 4455 111 4456
spec 6939 17 6940
spec 6929 1 6941
mp 739 6942 1391
+ 17 729
= 6944 732
imp 6945 83
all 6946
imp 6947 83
imp 6948 83
all 6949
imp 6950 83
+ 111 937
= 6952 4377
imp 6953 83
all 6954
imp 6955 83
imp 6956 83
all 6957
imp 6958 83
= 6907 4518
imp 6960 83
all 6961
imp 6962 83
imp 6963 83
all 6964
imp 6965 83
imp 6959 6966
+ 17 4395
= 6968 4398
imp 6969 83
all 6970
imp 6971 83
imp 6972 83
all 6973
imp 6974 83
imp 4414 6975
all 6976
spec 333 126 1391
spec 6977 1 6978
spec 6967 17 6979
imp 1229 388
= 6379 126
imp 6982 83
all 6983
imp 6984 83
imp 6985 83
imp 6378 6986
imp 6987 83
imp 6357 6988
imp 6989 83
imp 6981 6990
imp 6991 83
= 6907 4461
imp 6993 83
all 6994
imp 6995 83
imp 6996 83
all 6997
imp 6998 83
imp 6992 6999
spec 5798 126 5799
spec 7000 1 7001
mp 727 7002 1391
mp 6951 6980 7003
mp 6090 6943 7004
mp 6856 6919 7005
mp 1084 6849 7006
mp 711 1391 1391
intro 7008
intro 7009
mp 713 1391 7010
intro 7011
dne 7012
= 0 126
imp 7014 83
= 2 277
imp 7016 83
all 7017
imp 7018 83
spec 3399 126 3400
spec 96 126 1391
mp 7019 7020 7021
subst 190 0 126 1391 2726
mp 692 1391 7023
intro 7024
mp 7015 7022 7025
mp 698 7013 7026
mp 702 1391 1391
intro 7028
intro 7029
mp 709 7027 7030
intro 7031
dne 7032
mp 702 7007 7033
mp 724 1391 1391
intro 7035
intro 7036
mp 726 1391 7037
intro 7038
dne 7039
mp 698 7040 7026
mp 542 1391 1391
intro 7042
intro 7043
mp 722 7041 7044
intro 7045
dne 7046
mp 542 7034 7047
mp 103 1391 7048
intro 7049
mp 715 1391 1391
intro 7051
intro 7052
mp 726 1391 7053
intro 7054
dne 7055
mp 692 7056 1391
subst 443 1 17 7057 1732
+ 277 675
+ 126 48
= 7059 7060
imp 7061 83
all 7062
imp 7063 83
imp 7064 83
all 7065
imp 7066 83
imp 7067 1871
imp 1871 7067
imp 7069 83
imp 7068 7070
+ 728 675
= 7072 677
imp 7073 83
all 7074
imp 7075 83
imp 7076 83
all 7077
imp 7078 83
imp 7079 1969
imp 1969 7079
imp 7081 83
imp 7080 7082
imp 7083 83
spec 690 111 1391
spec 7084 17 7085
mp 7068 1391 1391
intro 7087
intro 7088
mp 7071 7086 7089
intro 7090
dne 7091
+ 728 69
+ 277 70
= 7093 7094
imp 7095 83
all 7096
imp 7097 83
imp 7098 83
all 7099
imp 7100 83
subst 7101 126 0 1391 1391
mp 7067 7092 7102
subst 1969 17 1 7058 7103
mp 694 1391 1391
intro 7105
intro 7106
mp 713 1391 7107
intro 7108
dne 7109
mp 692 7110 1391
subst 549 111 1 7104 7111
mp 103 1391 7112
intro 7113
mp 944 7050 7114
intro 7115
dne 7116
intro 7117
mp 740 1391 7118
= 1076 732
imp 7120 83
all 7121
imp 7122 83
imp 7123 83
all 7124
imp 7125 83
= 730 6076
imp 7127 83
all 7128
imp 7129 83
imp 7130 83
all 7131
imp 7132 83
= 4460 6392
imp 7134 83
all 7135
imp 7136 83
imp 7137 83
all 7138
imp 7139 83
imp 6835 6879
imp 7140 7141
spec 6939 5 6940
spec 7142 17 7143
= 6907 6392
imp 7145 83
all 7146
imp 7147 83
imp 7148 83
all 7149
imp 7150 83
imp 6835 7151
spec 6977 5 6978
spec 7152 111 7153
mp 6864 7154 6918
mp 7133 7144 7155
subst 412 5 1 1391 2279
subst 6999 1 5 7157 7003
mp 7126 7156 7158
intro 7159
mp 741 7119 7160
intro 7161
intro 7162
intro 7163
gen 7164
gen 7165
gen 7166
gen 7167
gen 7168
mp 751 6828 7169
intro 7170
* 0 17
+ 126 7172
= 7173 1
= 676 1
+ 17 0
add0 17
law 7177
= 676 112
spec 49 1 1391
refl 677
law 7181
subst 7179 48 0 7180 7182
subst 7175 7176 17 7178 7183
subst 7174 677 17 7184 1391
= 1 7173
+ 111 0
add0 111
law 7188
= 7173 127
spec 49 5 1391
refl 676
law 7192
subst 7190 675 0 7191 7193
subst 7174 7187 111 7189 7194
subst 7186 676 111 7195 7193
subst 1969 676 17 7185 7196
mp 1871 1391 7197
intro 7198
gen 7199
mp 680 1391 7200
intro 7201
dne 7202
mp 37 1391 7203
intro 7204
gen 7205
mp 683 1391 7206
intro 7207
dne 7208
intro 7209
mp 685 1391 7210
+ 126 675
= 7212 677
imp 7213 83
all 7214
imp 7215 83
imp 7216 83
all 7217
imp 7218 83
+ 17 675
= 7220 677
imp 7221 83
all 7222
imp 7223 83
imp 7224 83
all 7225
imp 7226 83
spec 673 0 1391
spec 7227 5 7228
subst 7219 5 1 1391 7229
intro 7230
mp 686 7211 7231
intro 7232
gen 7233
gen 7234
mp 691 7171 7235
intro 7236
+ 5 6550
+ 5 70
= 7238 7239
imp 7240 83
all 7241
imp 7242 83
spec 670 0 1391
+ 1 6546
= 7245 7245
spec 7241 0 1391
refl 7245
law 7248
mp 7246 7247 7249
intro 7250
mp 7243 7244 7251
intro 7252
gen 7253
gen 7254
mp 674 7237 7255
intro 7256
spec 3366 1 3367
+ 5 126
= 528 7259
imp 7260 83
all 7261
imp 7262 83
imp 7263 120
imp 304 7264
+ 5 277
= 168 7266
imp 7267 83
all 7268
imp 7269 83
imp 7270 107
imp 1084 7271
all 7272
spec 653 17 1391
spec 7273 5 7274
spec 7265 1 7275
mp 321 7276 1391
= 112 645
imp 7278 83
all 7279
imp 7280 83
imp 3573 4742
imp 6282 7282
spec 4755 17 4756
spec 7283 42 7284
mp 658 7285 1391
= 25 42
spec 7279 1 1391
= 112 4190
spec 15 17 1391
spec 7289 1 7290
mp 7287 7288 7291
intro 7292
mp 7281 7286 7293
mp 649 7277 7294
mp 107 7258 7295
= 7 599
imp 7297 83
all 7298
imp 7299 83
= 168 7259
imp 7301 83
all 7302
imp 7303 83
imp 7304 107
imp 297 7305
spec 7273 1 7274
spec 7306 5 7307
+ 126 280
= 6209 7309
imp 7310 83
all 7311
imp 7312 83
imp 7313 83
all 7314
imp 7315 83
imp 304 7316
= 6944 6076
imp 7318 83
all 7319
imp 7320 83
imp 7321 83
all 7322
imp 7323 83
imp 1084 7324
all 7325
spec 333 17 1391
spec 7326 5 7327
spec 7317 1 7328
mp 321 7329 1391
mp 330 7308 7330
= 112 599
imp 7332 83
all 7333
imp 7334 83
imp 3573 185
imp 6042 7336
+ 5 17
imp 107 4742
imp 6038 7339
all 7340
spec 124 192 1391
spec 7341 17 7342
spec 7337 7338 7343
mp 372 7344 1391
= 18 7338
spec 7333 5 1391
spec 7289 5 7290
mp 7346 7347 7348
intro 7349
mp 7335 7345 7350
mp 7300 7331 7351
mp 203 7296 7352
intro 7353
intro 7354
intro 7355
gen 7356
gen 7357
gen 7358
mp 664 7257 7359
intro 7360
+ 645 1
= 7362 17
imp 7363 83
all 7364
imp 7365 83
= 528 597
imp 7367 83
all 7368
imp 7369 83
+ 597 1
= 7371 5
imp 7372 83
all 7373
imp 7374 83
imp 7375 4742
imp 7370 7376
spec 4755 42 4756
spec 7377 5 7378
mp 649 7379 1391
imp 185 7375
imp 297 7381
+ 4544 1
= 7383 5
imp 7384 83
all 7385
imp 7386 83
imp 185 7387
imp 1084 7388
all 7389
spec 643 17 1391
spec 7390 1 7391
spec 7382 5 7392
mp 330 7393 7330
imp 120 83
imp 7395 372
spec 504 5 1391
spec 7396 1 7397
mp 199 7398 1391
mp 421 7394 7399
mp 7366 7380 7400
mp 4733 4734 7401
intro 7402
dne 7403
intro 7404
intro 7405
gen 7406
gen 7407
gen 7408
mp 654 7361 7409
intro 7410
= 25 167
imp 7412 83
all 7413
imp 7414 83
= 112 350
imp 7416 83
all 7417
imp 7418 83
imp 4742 120
imp 7419 7420
= 127 17
imp 7422 83
all 7423
imp 7424 83
imp 107 3573
imp 7425 7426
all 7427
spec 124 5 1391
spec 7428 6 7429
spec 7421 1 7430
spec 101 5 1391
mp 7415 7431 7432
mp 185 7433 1391
= 5375 17
imp 7435 83
all 7436
imp 7437 83
= 158 17
imp 7439 83
all 7440
imp 7441 83
= 5375 134
imp 7443 83
all 7444
imp 7445 83
+ 126 277
+ 7447 1
= 7448 132
imp 7449 83
all 7450
imp 7451 83
= 133 5
imp 7453 83
all 7454
imp 7455 83
= 7448 5
imp 7457 83
all 7458
imp 7459 83
imp 7456 7460
imp 7452 7461
+ 277 728
+ 7463 1
= 7464 17
imp 7465 83
all 7466
imp 7467 83
= 7464 5
imp 7469 83
all 7470
imp 7471 83
imp 107 7472
imp 7468 7473
all 7474
spec 124 599 1391
spec 7475 25 7476
spec 7462 5 7477
= 112 111
imp 7479 83
all 7480
imp 7481 83
= 127 126
imp 7483 83
all 7484
imp 7485 83
= 5456 5
imp 7487 83
all 7488
imp 7489 83
= 7448 1400
imp 7491 83
all 7492
imp 7493 83
imp 7490 7494
imp 7486 7495
= 5456 277
imp 7497 83
all 7498
imp 7499 83
+ 2023 1
+ 277 5
= 7501 7502
imp 7503 83
all 7504
imp 7505 83
imp 107 7506
imp 7500 7507
all 7508
+ 728 1
= 7510 111
imp 7511 83
all 7512
imp 7513 83
+ 3995 1
= 7515 134
imp 7516 83
all 7517
imp 7518 83
imp 107 7519
imp 7514 7520
all 7521
all 7522
spec 143 17 1391
spec 7523 17 7524
spec 7509 111 7525
spec 7496 1 7526
spec 91 17 1391
mp 7482 7527 7528
= 280 5
imp 7530 83
all 7531
imp 7532 83
imp 191 7490
imp 7533 7534
spec 595 111 1391
spec 7535 1 7536
+ 132 280
= 279 7538
imp 7539 83
all 7540
imp 7541 83
imp 7542 83
all 7543
imp 7544 83
imp 7545 6481
imp 6481 7545
imp 7547 83
imp 7546 7548
+ 2023 731
= 730 7550
imp 7551 83
all 7552
imp 7553 83
imp 7554 83
all 7555
imp 7556 83
imp 7557 7533
imp 7533 7557
imp 7559 83
imp 7558 7560
imp 7561 83
+ 618 4367
= 6952 7563
imp 7564 83
all 7565
imp 7566 83
imp 7567 83
all 7568
imp 7569 83
= 731 5
imp 7571 83
all 7572
imp 7573 83
imp 7570 7574
imp 7574 7570
imp 7576 83
imp 7575 7577
imp 7578 83
all 7579
spec 633 111 1391
spec 7580 17 7581
spec 7562 1 7582
mp 7546 1391 1391
intro 7584
intro 7585
mp 7549 7583 7586
intro 7587
dne 7588
= 1 134
refl 25
law 7591
subst 7590 25 5 1391 7592
subst 6856 5 25 7593 1391
mp 7545 7589 7594
mp 6481 7537 7595
mp 191 7596 1391
mp 3573 7529 7597
mp 7446 7478 7598
= 134 1
imp 7600 7456
spec 109 25 1391
spec 7601 5 7602
mp 104 7603 1391
mp 7442 7599 7604
intro 7605
imp 1161 83
imp 4752 7607
spec 188 17 1391
spec 7608 5 7609
mp 6038 7610 1391
= 7187 1
= 7187 112
subst 443 1 0 1391 1732
refl 7176
law 7615
subst 7613 0 1 7614 7616
subst 7612 25 5 1391 7617
= 1 7187
subst 7619 7176 17 7178 7616
subst 1161 7176 5 7618 7620
mp 37 7611 7621
intro 7622
mp 191 7606 7623
mp 7438 1391 7624
intro 7625
gen 7626
mp 106 7434 7627
intro 7628
dne 7629
intro 7630
intro 7631
gen 7632
gen 7633
gen 7634
mp 644 7411 7635
intro 7636
imp 6488 6481
spec 275 17 1391
spec 7638 1 7639
+ 618 311
+ 7187 313
= 7641 7642
imp 7643 83
all 7644
imp 7645 83
imp 7646 83
all 7647
imp 7648 83
+ 599 278
+ 7176 280
= 7650 7651
imp 7652 83
all 7653
imp 7654 83
imp 7655 83
all 7656
imp 7657 83
= 289 6296
imp 7659 83
all 7660
imp 7661 83
imp 7662 83
all 7663
imp 7664 83
imp 7658 7665
+ 597 729
+ 599 731
= 7667 7668
imp 7669 83
all 7670
imp 7671 83
imp 7672 83
all 7673
imp 7674 83
imp 7675 6083
all 7676
imp 4534 4525
all 7678
all 7679
spec 611 17 1391
spec 7680 1 7681
spec 7677 0 7682
spec 7666 5 7683
+ 1358 278
= 7685 290
imp 7686 83
all 7687
imp 7688 83
imp 7689 83
all 7690
imp 7691 83
+ 5 0
= 1 7176
add0 5
law 7695
refl 7693
law 7697
subst 7694 7693 5 7696 7698
refl 8
law 7700
spec 7317 8 7328
mp 626 7702 1391
subst 7316 8 8 7701 7703
subst 7692 5 7693 7699 7704
mp 7649 7684 7705
mp 6197 7640 7706
intro 7707
mp 627 1391 7708
= 7641 323
imp 7710 83
all 7711
imp 7712 83
imp 7713 83
all 7714
imp 7715 83
+ 1358 280
= 6209 7717
imp 7718 83
all 7719
imp 7720 83
imp 7721 83
all 7722
imp 7723 83
imp 7692 7724
spec 7326 8 7327
spec 7725 5 7726
+ 126 0
+ 7728 280
= 6209 7729
imp 7730 83
all 7731
imp 7732 83
imp 7733 83
all 7734
imp 7735 83
imp 7665 7658
imp 6083 7675
all 7738
all 4535
all 7740
spec 616 17 1391
spec 7741 1 7742
spec 7739 0 7743
spec 7737 5 7744
spec 6489 1 6490
mp 250 7746 1391
mp 6197 7745 7747
subst 7736 8 8 7701 7748
subst 7692 7693 5 7696 7749
mp 7716 7727 7750
intro 7751
mp 628 7709 7752
intro 7753
gen 7754
gen 7755
gen 7756
mp 634 7637 7757
intro 7758
+ 5490 729
+ 5346 731
= 7760 7761
imp 7762 83
all 7763
imp 7764 83
imp 7765 83
all 7766
imp 7767 83
+ 126 728
+ 7769 937
+ 7447 4367
= 7770 7771
imp 7772 83
all 7773
imp 7774 83
imp 7775 83
all 7776
imp 7777 83
= 5513 7761
imp 7779 83
all 7780
imp 7781 83
spec 7776 5 1391
spec 7780 1 1391
= 5513 1
= 1 5386
= 5386 1
subst 7787 5345 5342 5385 5394
subst 7786 600 5342 7788 5393
subst 5578 5342 600 7789 5583
subst 5589 279 281 1391 5591
subst 5575 5557 600 7790 7791
= 1 5574
subst 7793 5556 5444 5593 5591
subst 7785 5489 5444 5512 5517
subst 7785 5444 5556 7794 7795
subst 7785 5556 600 7792 7796
mp 601 7784 7797
intro 7798
mp 7782 7783 7799
intro 7800
mp 7778 1391 7801
intro 7802
gen 7803
mp 284 1391 7804
intro 7805
dne 7806
mp 7768 1391 7807
intro 7808
gen 7809
mp 287 1391 7810
intro 7811
dne 7812
intro 7813
gen 7814
gen 7815
gen 7816
gen 7817
mp 617 7759 7818
intro 7819
subst 7787 5342 5557 5584 7788
subst 7785 600 5557 7821 1391
= 1 5513
subst 7823 598 5444 7795 5516
subst 5575 5444 598 7824 5593
subst 5575 598 5557 7822 7825
mp 5558 5573 7826
mp 282 5555 7827
intro 7828
mp 5553 5554 7829
intro 7830
mp 4468 1391 7831
intro 7832
gen 7833
mp 603 1391 7834
intro 7835
dne 7836
mp 739 1391 7837
intro 7838
gen 7839
mp 606 1391 7840
intro 7841
dne 7842
intro 7843
gen 7844
gen 7845
gen 7846
gen 7847
mp 612 7820 7848
intro 7849
+ 147 1
= 7851 17
imp 7852 83
all 7853
imp 7854 83
= 112 147
imp 7856 83
all 7857
imp 7858 83
= 127 145
imp 7860 83
all 7861
imp 7862 83
= 146 5
imp 7864 83
all 7865
imp 7866 83
imp 7867 3573
imp 7863 7868
= 5456 17
imp 7870 83
all 7871
imp 7872 83
imp 107 7490
imp 7873 7874
all 7875
spec 124 17 1391
spec 7876 70 7877
spec 7869 5 7878
= 127 311
imp 7880 83
all 7881
imp 7882 83
imp 342 7883
spec 591 17 1391
spec 7884 1 7885
spec 3399 1 3400
spec 96 1 1391
mp 96 7887 7888
subst 190 0 1 1391 2726
mp 190 1391 7890
intro 7891
mp 3397 7889 7892
mp 342 7886 7893
mp 7859 7879 7894
= 147 1
imp 7896 7867
spec 109 70 1391
spec 7897 5 7898
mp 270 7899 1391
mp 7855 7895 7900
intro 7901
mul0 17
law 7903
= 147 238
refl 70
law 7906
subst 7905 1 0 1391 7907
subst 7896 6550 0 7904 7908
= 1 147
subst 7910 70 5 1391 7907
subst 549 70 0 7909 7911
mp 411 1391 7912
intro 7913
mp 191 7902 7914
mp 116 1391 7915
intro 7916
gen 7917
mp 272 1391 7918
intro 7919
dne 7920
intro 7921
intro 7922
gen 7923
gen 7924
mp 596 7850 7925
intro 7926
* 17 51
+ 7928 1
= 7929 69
imp 7930 83
all 7931
imp 7932 83
= 25 7928
imp 7934 83
all 7935
imp 7936 83
* 111 51
= 112 7938
imp 7939 83
all 7940
imp 7941 83
+ 7938 1
= 7943 5
imp 7944 83
all 7945
imp 7946 83
imp 7947 120
imp 7942 7948
* 5 51
spec 7428 7950 7429
spec 7949 59 7951
= 5 7950
imp 549 120
spec 109 5 1391
spec 7954 7950 7955
= 1 7928
spec 53 5 1391
refl 7950
law 7959
subst 7957 7950 5 7958 7960
mp 7953 7956 7961
mp 7937 7952 7962
= 25 17
imp 7964 83
all 7965
imp 7966 83
= 7943 147
imp 7968 83
all 7969
imp 7970 83
imp 342 7971
imp 7482 7972
= 146 311
imp 7974 83
all 7975
imp 7976 83
imp 107 7977
imp 7486 7978
all 7979
= 5456 111
imp 7981 83
all 7982
imp 7983 83
+ 6599 1
= 7985 147
imp 7986 83
all 7987
imp 7988 83
imp 107 7989
imp 7984 7990
all 7991
all 7992
spec 156 5 1391
spec 7993 5 7994
spec 7980 51 7995
spec 7973 1 7996
spec 91 5 1391
mp 7967 7997 7998
mp 342 7999 1391
mp 7933 7963 8000
intro 8001
gen 8002
gen 8003
mp 592 7927 8004
intro 8005
= 7851 126
imp 8007 83
imp 474 8008
imp 8009 83
imp 8010 83
all 8011
imp 8012 83
imp 393 8013
imp 8014 83
imp 2442 8015
imp 8016 83
imp 8017 83
all 8018
imp 4150 83
all 8020
imp 8021 83
imp 417 8022
imp 8023 83
imp 493 8024
imp 8025 83
imp 8026 83
all 8027
imp 8028 83
spec 501 17 1391
spec 8029 5 8030
= 312 6222
imp 8032 83
all 8033
imp 8034 83
imp 8035 83
all 8036
imp 8037 83
spec 8036 1 1391
+ 111 6550
= 7239 8040
spec 576 0 1391
= 261 1
+ 147 17
= 8044 1
* 111 0
+ 126 8046
= 1 8047
= 8047 1
= 8047 127
refl 8040
law 8051
subst 8050 6550 0 7904 8052
subst 8049 7187 111 7189 8053
subst 8048 8040 111 8054 8052
= 146 277
imp 8056 83
imp 542 8057
imp 8058 83
imp 8059 83
all 8060
imp 8061 83
imp 6250 8062
imp 8063 83
imp 6523 8064
imp 8065 83
imp 940 1896
= 6251 277
imp 8068 83
all 8069
imp 8070 83
imp 8071 83
imp 474 8072
imp 8073 83
imp 6250 8074
imp 8075 83
imp 8067 8076
imp 8077 83
imp 8078 8007
imp 8066 8079
imp 692 411
= 7985 728
imp 8082 83
imp 6378 8083
imp 8084 83
imp 8085 83
all 8086
imp 8087 83
imp 698 8088
imp 8089 83
imp 8081 8090
imp 8091 83
imp 692 963
= 716 728
imp 8094 83
all 8095
imp 8096 83
imp 8097 83
imp 542 8098
imp 8099 83
imp 698 8100
imp 8101 83
imp 8093 8102
imp 8103 83
imp 8104 544
imp 8092 8105
all 8106
= 476 936
imp 8108 83
imp 474 8109
imp 8110 83
imp 8111 83
all 8112
imp 8113 83
imp 393 8114
imp 8115 83
imp 470 8116
imp 8117 83
imp 387 958
= 394 936
imp 8120 83
all 8121
imp 8122 83
imp 8123 83
imp 372 8124
imp 8125 83
imp 393 8126
imp 8127 83
imp 8119 8128
imp 8129 83
= 373 728
imp 8130 8131
imp 8118 8132
all 8133
all 8134
spec 572 111 1391
spec 8135 17 8136
spec 8107 1 8137
spec 8080 5 8138
mp 8017 8139 1391
mp 764 8140 1391
subst 8045 111 8040 8055 8141
* 1 17
+ 8143 5
= 1 8044
= 8044 42
* 1 111
= 238 8147
spec 66 17 1391
spec 8148 1 8149
refl 422
law 8151
subst 8146 70 8143 8150 8152
subst 8145 422 8144 8153 8152
+ 5 8143
spec 15 5 1391
spec 7287 8143 8156
= 261 25
refl 7239
law 8159
subst 8158 70 8143 8150 8160
subst 8043 8155 8144 8157 8161
subst 8043 8144 422 8154 8162
subst 8043 422 8040 8142 8163
mp 8041 8042 8164
intro 8165
mp 578 8039 8166
intro 8167
mp 8038 1391 8168
intro 8169
gen 8170
mp 8019 8031 8171
intro 8172
dne 8173
intro 8174
gen 8175
gen 8176
gen 8177
mp 585 8006 8178
intro 8179
imp 940 387
+ 533 1
= 8182 277
imp 8183 83
imp 542 8184
imp 8185 83
imp 8186 83
all 8187
imp 8188 83
imp 6250 8189
imp 8190 83
imp 8181 8191
imp 8192 83
imp 8078 480
imp 8193 8194
imp 6250 8195
imp 8104 547
imp 8092 8197
imp 698 8198
all 8199
imp 8131 83
imp 372 8201
imp 8202 83
imp 8130 8203
imp 8118 8204
imp 393 8205
all 8206
all 8207
spec 566 111 1391
spec 8208 17 8209
spec 8200 5 8210
spec 8196 1 8211
mp 393 8212 3616
mp 487 8213 1391
mp 405 8214 1391
mp 374 1391 1391
intro 8216
intro 8217
mp 376 8215 8218
intro 8219
dne 8220
mp 374 1391 8221
intro 8222
+ 475 5
= 8224 1
spec 3 1 1391
= 8224 13
= 475 1
= 475 8143
refl 69
law 8230
subst 8229 17 0 1391 8231
subst 8228 675 0 7191 8232
refl 373
law 8234
subst 8227 69 0 8233 8235
subst 8225 2 1 8226 8236
subst 8225 1 111 6806 8237
mp 374 1391 8238
intro 8239
mp 1892 8223 8240
intro 8241
dne 8242
intro 8243
intro 8244
gen 8245
gen 8246
gen 8247
gen 8248
mp 573 8180 8249
intro 8250
mp 484 1391 1391
intro 8252
intro 8253
mp 486 1391 8254
intro 8255
dne 8256
mp 393 8257 1391
= 8224 126
imp 8259 83
imp 6042 8260
imp 8261 83
* 277 126
+ 8263 1
= 8264 728
imp 8265 83
imp 6378 8266
imp 8267 83
imp 1345 83
imp 1161 8269
+ 533 5
= 8271 277
imp 8272 83
imp 702 8273
imp 8274 83
+ 8263 17
= 8276 728
imp 8277 83
imp 6839 8278
imp 8279 83
imp 6609 6652
imp 8280 8281
= 507 936
imp 8283 83
all 8284
imp 8285 83
* 728 277
+ 8287 111
= 8288 936
imp 8289 83
imp 8286 8290
imp 8291 83
= 277 5
imp 8293 7607
imp 8294 83
imp 6629 8295
imp 8292 8296
all 8297
+ 1239 17
= 8299 899
imp 8300 83
imp 6639 8301
imp 8302 83
= 728 5
imp 8304 550
imp 8305 83
imp 6649 8306
imp 8303 8307
all 8308
all 8309
spec 6680 111 6696
spec 8310 5 8311
spec 8298 1 8312
spec 8282 17 8313
mp 8275 8314 1391
mp 6583 8315 1391
mp 1345 1391 1391
intro 8317
intro 8318
mp 8270 8316 8319
intro 8320
dne 8321
subst 8268 5 17 8322 1391
intro 8323
mp 6583 8324 6712
mp 538 1391 8325
intro 8326
gen 8327
mp 6577 1391 8328
intro 8329
dne 8330
intro 8331
mp 6578 8332 6726
intro 8333
mp 6042 8334 6734
intro 8335
mp 6250 6746 1391
mp 6581 8336 8337
intro 8338
mp 477 1391 1391
intro 8340
intro 8341
mp 479 1391 8342
intro 8343
dne 8344
mp 477 8339 8345
intro 8346
mp 474 1391 1391
intro 8348
intro 8349
mp 479 1391 8350
intro 8351
dne 8352
mp 474 8347 8353
intro 8354
mp 480 8355 1391
mp 8262 1391 8356
intro 8357
gen 8358
mp 482 8258 8359
intro 8360
dne 8361
intro 8362
intro 8363
intro 8364
gen 8365
gen 8366
gen 8367
gen 8368
mp 567 8251 8369
intro 8370
= 277 192
imp 8372 83
all 8373
spec 343 126 1391
spec 6151 126 6156
mp 6145 8376 6161
intro 6710
intro 8378
mp 537 1391 8379
intro 8380
dne 8381
mp 532 8377 8382
mp 698 8375 8383
= 126 17
imp 548 83
imp 8385 8386
imp 8387 83
* 192 126
+ 8389 111
= 8390 728
imp 8391 83
imp 3585 8392
imp 8393 83
* 192 17
+ 8395 5
= 8396 728
imp 8397 83
imp 172 8398
imp 8399 83
= 112 277
imp 8401 83
all 8402
imp 8403 83
= 7510 5
imp 8405 83
all 8406
imp 8407 83
= 8 728
imp 8409 83
all 8410
imp 8411 83
imp 8412 1894
imp 8408 8413
spec 213 126 1391
spec 8414 17 8415
= 528 167
imp 8417 83
all 8418
imp 8419 83
* 6 111
+ 8421 17
= 8422 936
+ 58 126
= 8424 936
imp 8425 3577
imp 8423 8426
imp 8420 8427
= 507 350
imp 8429 83
all 8430
imp 8431 83
* 167 5
+ 8433 111
= 8434 899
* 167 1
+ 8436 277
= 8437 899
imp 8438 203
imp 8435 8439
imp 8432 8440
all 8441
= 1938 506
imp 8443 83
all 8444
imp 8445 83
* 350 5
+ 8447 126
= 8448 1196
+ 355 17
= 8450 1196
imp 8451 203
imp 8449 8452
imp 8446 8453
all 8454
all 8455
= 514 1199
= 517 1199
imp 8458 203
imp 8457 8459
imp 512 8460
all 8461
all 8462
all 8463
= 514 1270
= 517 1270
imp 8466 203
imp 8465 8467
imp 512 8468
all 8469
all 8470
all 8471
all 8472
spec 526 728 1391
spec 8473 1 8474
spec 8464 5 8475
spec 8456 111 8476
spec 8442 17 8477
spec 8428 126 8478
mp 172 8479 1391
mp 8397 8480 1391
mp 8391 8481 1391
mp 7984 8416 8482
= 1938 167
imp 8484 83
all 8485
imp 8486 83
* 6 277
+ 8488 126
= 8489 936
+ 58 17
= 8491 936
imp 8492 8412
imp 8490 8493
imp 8487 8494
= 1977 350
imp 8496 83
all 8497
imp 8498 83
+ 8433 277
= 8500 899
+ 8436 111
= 8502 899
imp 8503 203
imp 8501 8504
imp 8499 8505
all 8506
= 2043 506
imp 8508 83
all 8509
imp 8510 83
+ 8447 728
= 8512 1196
imp 8513 8452
imp 8511 8514
all 8515
all 8516
spec 8464 111 8475
spec 8517 5 8518
spec 8507 126 8519
spec 8495 17 8520
mp 3585 8521 1391
mp 8391 8522 1391
mp 8397 8523 1391
mp 8404 8483 8524
mp 8385 1391 8525
+ 8389 5
= 8390 8527
= 5368 42
imp 8529 8385
= 5457 13
imp 8531 8293
all 8532
spec 46 111 1391
spec 8533 5 8534
spec 8530 8389 8535
= 8489 1
= 936 1
= 8422 8491
refl 126
law 8540
subst 963 126 17 8525 8541
refl 8396
law 8543
subst 8539 17 126 8542 8544
= 1 8422
subst 8546 8396 728 1391 8544
subst 8538 8396 8527 8545 8547
subst 8537 728 8527 8548 1391
mp 8528 8536 8549
mp 548 8526 8550
intro 8551
intro 8552
mp 8397 1391 1391
intro 8554
intro 8555
mp 8399 1391 8556
intro 8557
dne 8558
mp 8397 8553 8559
intro 8560
mp 172 1391 1391
intro 8562
intro 8563
mp 8399 1391 8564
intro 8565
dne 8566
mp 172 8561 8567
intro 8568
+ 8147 17
= 8570 936
imp 8571 83
imp 4742 8572
imp 8573 83
subst 8574 277 192 1391 1391
mp 8400 8569 8575
intro 8576
mp 8391 1391 1391
intro 8578
intro 8579
mp 8393 1391 8580
intro 8581
dne 8582
mp 8391 8577 8583
intro 8584
mp 3585 1391 1391
intro 8586
intro 8587
mp 8393 1391 8588
intro 8589
dne 8590
mp 3585 8585 8591
intro 8592
= 1938 5
imp 8594 83
all 8595
imp 8596 83
+ 5341 126
= 8598 936
imp 8599 83
imp 8597 8600
imp 8601 83
subst 8602 277 192 1391 1391
mp 8394 8593 8603
mp 8388 1391 8604
intro 8605
gen 8606
mp 8374 8384 8607
intro 8608
dne 8609
intro 8610
intro 8611
gen 8612
gen 8613
gen 8614
gen 8615
gen 8616
gen 8617
mp 560 8371 8618
intro 8619
* 508 17
+ 8621 126
s 8622
+ 8623 1
= 8624 8622
imp 8625 83
all 8626
imp 8627 83
spec 180 514 1391
* 508 5
+ 8630 111
+ 8631 1
= 8632 8622
imp 8633 83
all 8634
imp 8635 83
= 8624 8631
imp 8637 83
all 8638
imp 8639 83
* 1976 111
+ 8641 277
s 8642
+ 8643 1
* 1976 17
+ 8645 126
= 8644 8646
imp 8647 83
all 8648
imp 8649 83
+ 8646 1
= 8651 5
imp 8652 83
all 8653
imp 8654 83
= 8644 5
imp 8656 83
all 8657
imp 8658 83
imp 8655 8659
imp 8650 8660
* 2042 126
+ 8662 728
s 8663
+ 8664 1
= 8665 17
imp 8666 83
all 8667
imp 8668 83
= 8665 5
imp 8670 83
all 8671
imp 8672 83
imp 107 8673
imp 8669 8674
all 8675
s 514
spec 124 8677 1391
spec 8676 517 8678
spec 8661 514 8679
+ 8621 508
+ 8681 1
= 8682 8631
imp 8683 83
all 8684
imp 8685 83
= 8624 8681
imp 8687 83
all 8688
imp 8689 83
+ 8641 1976
= 8644 8691
imp 8692 83
all 8693
imp 8694 83
+ 8691 1
= 8696 5
imp 8697 83
all 8698
imp 8699 83
imp 8700 8659
imp 8695 8701
+ 513 506
spec 8676 8703 8678
spec 8702 517 8704
+ 8621 506
+ 8706 1
= 8707 8681
imp 8708 83
all 8709
imp 8710 83
= 8624 8706
imp 8712 83
all 8713
imp 8714 83
+ 8641 508
= 8644 8716
imp 8717 83
all 8718
imp 8719 83
+ 8716 1
= 8721 5
imp 8722 83
all 8723
imp 8724 83
imp 8725 8659
imp 8720 8726
+ 513 350
spec 8676 8728 8678
spec 8727 8703 8729
= 8677 8728
= 8623 1
imp 8732 8659
spec 109 8677 1391
spec 8733 8728 8734
= 1 8706
addS 513 111
law 8737
refl 8728
law 8739
subst 8736 8728 8677 8738 8740
mp 8731 8735 8741
mp 8715 8730 8742
+ 8621 1
= 8744 8621
imp 8745 83
all 8746
imp 8747 83
+ 8641 1
= 8749 8641
imp 8750 83
all 8751
imp 8752 83
+ 8641 5
= 8721 8754
imp 8755 83
all 8756
imp 8757 83
imp 8597 8758
imp 8753 8759
+ 8662 1
= 8761 8662
imp 8762 83
all 8763
imp 8764 83
+ 8662 17
+ 8766 1
+ 8662 5
= 8767 8768
imp 8769 83
all 8770
imp 8771 83
imp 107 8772
imp 8765 8773
all 8774
s 899
* 8776 277
+ 8777 1
= 8778 111
imp 8779 83
all 8780
imp 8781 83
+ 8777 17
+ 8783 1
= 8784 134
imp 8785 83
all 8786
imp 8787 83
imp 107 8788
imp 8782 8789
all 8790
all 8791
spec 143 513 1391
spec 8792 513 8793
spec 8775 350 8794
spec 8760 506 8795
spec 91 513 1391
mp 8748 8796 8797
mp 512 8798 1391
mp 8711 8743 8799
mp 8690 8705 8800
+ 8630 1
= 8802 8631
imp 8803 83
all 8804
imp 8805 83
= 8682 8630
imp 8807 83
all 8808
imp 8809 83
= 8696 8645
imp 8811 83
all 8812
imp 8813 83
+ 8645 1
= 8815 5
imp 8816 83
all 8817
imp 8818 83
imp 8819 8700
imp 8814 8820
+ 8662 2042
+ 8822 1
= 8823 17
imp 8824 83
all 8825
imp 8826 83
= 8823 5
imp 8828 83
all 8829
imp 8830 83
imp 107 8831
imp 8827 8832
all 8833
spec 124 8703 1391
spec 8834 516 8835
spec 8821 517 8836
* 508 167
+ 8838 1
= 8839 8630
imp 8840 83
all 8841
imp 8842 83
= 8682 8838
imp 8844 83
all 8845
imp 8846 83
* 1976 350
= 8696 8848
imp 8849 83
all 8850
imp 8851 83
+ 8848 1
= 8853 5
imp 8854 83
all 8855
imp 8856 83
imp 8857 8700
imp 8852 8858
* 506 6
spec 8834 8860 8835
spec 8859 516 8861
= 8703 8860
= 8681 1
imp 8864 8700
spec 109 8703 1391
spec 8865 8860 8866
= 1 8838
mulS 506 5
law 8869
refl 8860
law 8871
subst 8868 8860 8703 8870 8872
mp 8863 8867 8873
mp 8847 8862 8874
= 1938 508
imp 8876 83
all 8877
imp 8878 83
= 1977 1976
imp 8880 83
all 8881
imp 8882 83
* 1976 5
= 8853 8884
imp 8885 83
all 8886
imp 8887 83
imp 4742 8888
imp 8883 8889
= 2043 2042
imp 8891 83
all 8892
imp 8893 83
* 2042 17
+ 8895 1
* 2042 5
= 8896 8897
imp 8898 83
all 8899
imp 8900 83
imp 107 8901
imp 8894 8902
all 8903
+ 8776 1
= 8905 111
imp 8906 83
all 8907
imp 8908 83
* 8776 17
+ 8910 1
= 8911 147
imp 8912 83
all 8913
imp 8914 83
imp 107 8915
imp 8909 8916
all 8917
all 8918
spec 156 506 1391
spec 8919 506 8920
spec 8904 6 8921
spec 8890 1 8922
spec 91 506 1391
mp 8879 8923 8924
mp 185 8925 1391
mp 8843 8875 8926
mp 8810 8837 8927
= 517 517
spec 8804 17 1391
refl 517
law 8931
mp 8929 8930 8932
intro 8933
mp 8806 8928 8934
mp 8686 8801 8935
mp 8640 8680 8936
= 517 514
= 8631 1
imp 8939 8655
spec 109 517 1391
spec 8940 514 8941
= 1 8622
refl 514
law 8944
subst 8943 514 277 1391 8945
subst 8939 277 514 8946 1391
mp 8938 8942 8947
mp 8636 8937 8948
mp 8628 8629 8949
intro 8950
imp 203 83
spec 504 1 1391
spec 503 5 8953
mp 8952 8954 1391
mp 185 8951 8955
intro 8956
dne 8957
intro 8958
intro 8959
intro 8960
gen 8961
gen 8962
gen 8963
gen 8964
gen 8965
gen 8966
mp 527 8620 8967
intro 8968
imp 443 83
spec 209 1 1391
spec 208 5 8971
imp 7395 3364
spec 205 5 1391
spec 8973 1 8974
mp 199 8975 1391
mp 203 8972 8976
spec 7954 1 7955
subst 443 1 5 1391 1732
mp 103 8978 8979
mp 107 1391 8980
intro 8981
mp 8970 8977 8982
intro 8983
gen 8984
gen 8985
mp 505 8969 8986
intro 8987
imp 4280 83
all 8989
imp 8990 83
imp 8991 83
all 8992
imp 8993 83
imp 342 8994
spec 385 5 1391
spec 8995 1 8996
mp 342 8997 7893
imp 8019 83
imp 547 83
all 9000
imp 9001 83
imp 6250 9002
imp 9003 83
imp 6246 9004
imp 9005 83
imp 9006 83
all 9007
imp 9008 83
spec 9007 5 1391
imp 480 8193
imp 547 8092
all 9012
imp 8203 8118
all 9014
all 9015
spec 491 111 1391
spec 9016 17 9017
spec 9013 5 9018
spec 9011 1 9019
mp 377 9020 1391
mp 487 9010 9021
intro 9022
mp 9009 1391 9023
intro 9024
gen 9025
mp 379 1391 9026
intro 9027
dne 9028
mp 8999 1391 9029
intro 9030
gen 9031
mp 382 8998 9032
intro 9033
dne 9034
mp 500 1391 9035
intro 9036
imp 190 2436
+ 6546 1
= 9039 17
imp 9040 83
imp 421 9041
imp 9042 83
imp 9043 83
all 9044
imp 9045 83
imp 342 9046
imp 9047 83
imp 9038 9048
imp 9049 83
spec 498 0 1391
mp 9038 1391 6543
spec 4872 1 4873
mp 342 9053 1391
mp 1895 9054 7614
intro 9055
dne 9056
intro 9057
mp 9047 9052 9058
intro 9059
mp 9050 9051 9060
intro 9061
mp 500 1391 9062
intro 9063
mp 191 9037 9064
intro 9065
dne 9066
gen 9067
gen 9068
mp 502 8988 9069
intro 9070
spec 4872 17 4873
= 338 167
imp 9073 83
all 9074
imp 9075 83
imp 185 342
imp 9076 9077
spec 6154 192 6155
spec 9078 17 9079
spec 6158 1 6159
mp 96 9081 7888
mp 348 9080 9082
mp 372 1391 1391
intro 9084
intro 9085
mp 376 1391 9086
intro 9087
dne 9088
mp 372 9083 9089
mp 393 9072 9090
mp 3604 9091 3621
intro 9092
dne 9093
intro 9094
mp 470 1391 9095
spec 481 1 1391
mp 377 9097 1391
intro 9098
intro 9099
mp 484 9096 9100
intro 9101
intro 9102
gen 9103
gen 9104
gen 9105
gen 9106
mp 492 9071 9107
intro 9108
= 8 51
imp 9110 83
all 9111
imp 9112 83
spec 213 1 1391
spec 212 51 9114
spec 440 1 1391
spec 439 51 9116
mp 461 1391 1391
intro 9118
intro 9119
mp 463 1391 9120
intro 9121
dne 9122
mp 448 9123 2335
mp 452 1391 1391
intro 9125
intro 9126
mp 459 9124 9127
intro 9128
dne 9129
mp 452 9117 9130
mp 9113 9115 9131
mp 342 9132 7893
intro 9133
intro 9134
gen 9135
gen 9136
mp 469 9109 9137
intro 9138
+ 17 51
+ 9140 1
+ 5 51
= 9141 9142
imp 9143 83
all 9144
imp 9145 83
= 5378 18
imp 9147 83
all 9148
imp 9149 83
imp 9150 7425
all 9151
spec 165 5 1391
spec 9152 1 9153
spec 163 51 9154
= 168 9142
imp 9156 83
all 9157
imp 9158 83
= 9141 167
imp 9160 83
all 9161
imp 9162 83
+ 111 51
+ 9164 1
= 9165 350
imp 9166 83
all 9167
imp 9168 83
= 9165 5
imp 9170 83
all 9171
imp 9172 83
imp 4742 9173
imp 9169 9174
+ 126 51
+ 9176 1
= 9177 17
imp 9178 83
all 9179
imp 9180 83
= 9177 5
imp 9182 83
all 9183
imp 9184 83
imp 107 9185
imp 9181 9186
all 9187
spec 124 9142 1391
spec 9188 6 9189
spec 9175 3529 9190
= 9142 6
= 9140 1
imp 9193 9173
spec 109 9142 1391
spec 9194 6 9195
= 1 167
= 167 1
spec 7287 51 8156
= 1 9140
s 7693
s 7176
= 9202 192
refl 9201
law 9204
subst 9203 7693 5 7696 9205
addS 5 0
law 9207
subst 9193 9201 6 9206 9208
refl 9142
law 9210
subst 9200 9142 6 9209 9211
subst 9198 9142 2364 9199 9212
refl 6
law 9214
subst 9197 6 2364 9213 9215
subst 9193 2364 6 9216 9199
mp 9192 9196 9217
mp 9163 9191 9218
= 7 9142
imp 9220 83
all 9221
imp 9222 83
imp 185 4742
imp 8420 9224
spec 4755 192 4756
spec 9225 3529 9226
mp 172 9227 1391
= 192 3529
= 6 1
imp 9230 185
spec 109 192 1391
spec 9231 3529 9232
= 1 9142
spec 15 1 1391
spec 14 51 9235
refl 3529
law 9237
subst 9234 3529 338 9236 9238
= 9142 1
s 2341
= 9201 192
add0 1
law 9243
refl 9241
law 9245
subst 9242 2341 1 9244 9246
addS 1 0
law 9248
subst 9240 9241 192 9247 9249
subst 9234 3529 192 9250 9238
subst 9230 3529 338 9236 9251
subst 9230 338 3529 9239 9252
mp 9229 9233 9253
mp 9223 9228 9254
mp 9159 9219 9255
mp 9146 9155 9256
intro 9257
gen 9258
gen 9259
mp 441 9139 9260
intro 9261
imp 405 83
all 9263
imp 9264 83
imp 8078 83
all 9266
imp 9267 83
spec 9266 1 1391
imp 480 8078
imp 547 8104
all 9271
imp 8203 8130
all 9273
all 9274
spec 409 111 1391
spec 9275 17 9276
spec 9272 5 9277
spec 9270 1 9278
mp 377 9279 1391
mp 405 9269 9280
intro 9281
mp 9268 1391 9282
intro 9283
gen 9284
mp 379 1391 9285
intro 9286
dne 9287
mp 9265 1391 9288
intro 9289
gen 9290
mp 382 8998 9291
intro 9292
dne 9293
mp 436 1391 9294
intro 9295
imp 190 4208
+ 59 17
= 9298 17
imp 9299 83
all 9300
imp 9301 83
imp 9302 83
imp 185 9303
imp 9304 83
imp 342 9305
imp 9306 83
imp 9297 9307
imp 9308 83
spec 434 5 1391
intro 2279
mp 9297 1391 9311
mp 9306 9312 9058
intro 9313
mp 9309 9310 9314
intro 9315
mp 436 1391 9316
intro 9317
mp 191 9296 9318
intro 9319
dne 9320
gen 9321
gen 9322
mp 438 9262 9323
intro 9324
mp 389 1391 9095
mp 372 1391 9089
spec 396 5 1391
mp 376 1391 8218
intro 9329
dne 9330
mp 374 9328 9331
intro 9332
mp 398 9327 9333
intro 9334
intro 9335
mp 402 9326 9336
intro 9337
intro 9338
gen 9339
gen 9340
gen 9341
gen 9342
mp 410 9325 9343
intro 9344
spec 343 1 1391
mp 342 9346 1391
imp 8013 83
all 9348
imp 9349 83
imp 8022 83
all 9351
imp 9352 83
subst 412 5 192 1391 2279
= 7 167
imp 9355 83
all 9356
imp 9357 83
+ 8436 5
= 9359 126
imp 9360 83
all 9361
imp 9362 83
imp 9363 83
imp 9358 9364
imp 9365 83
imp 9366 83
all 9367
spec 367 1 1391
spec 366 17 9369
= 7 506
imp 9371 83
all 9372
imp 9373 83
+ 8447 1
= 9375 277
imp 9376 83
imp 9374 9377
imp 9378 83
imp 9379 83
all 9380
imp 9381 83
imp 9382 83
all 9383
imp 9384 83
= 7 508
imp 9386 83
all 9387
imp 9388 83
+ 513 1
= 9390 728
imp 9391 83
imp 9389 9392
imp 9393 83
imp 9394 83
all 9395
imp 9396 83
imp 9397 83
all 9398
imp 9399 83
spec 9398 1 1391
= 168 350
imp 9402 83
all 9403
imp 9404 83
imp 9405 9361
imp 9406 83
spec 9380 5 1391
mp 9405 1391 1391
mp 9360 9409 1391
intro 9410
mp 9407 9408 9411
intro 9412
mp 9382 9401 9413
intro 9414
mp 9400 1391 9415
intro 9416
gen 9417
mp 9362 1391 9418
intro 9419
dne 9420
intro 9421
mp 9363 1391 1391
intro 9423
intro 9424
mp 9365 1391 9425
intro 9426
dne 9427
mp 9363 9422 9428
intro 9429
mp 9358 1391 1391
intro 9431
intro 9432
mp 9365 1391 9433
intro 9434
dne 9435
mp 9358 9430 9436
intro 9437
mp 9366 9438 1391
mp 9385 1391 9439
intro 9440
gen 9441
mp 9368 9370 9442
intro 9443
dne 9444
subst 9353 192 5 9354 9445
mp 9350 1391 9446
intro 9447
gen 9448
mp 195 9347 9449
intro 9450
dne 9451
intro 9452
gen 9453
gen 9454
mp 386 9345 9455
intro 9456
= 356 167
imp 9458 83
all 9459
imp 9460 83
imp 9461 83
imp 354 9462
imp 9463 83
imp 9464 83
all 9465
imp 9466 83
imp 366 9467
all 9468
= 9359 0
imp 9470 83
all 9471
imp 9472 83
imp 9473 83
imp 9358 9474
imp 9475 83
imp 9476 83
all 9477
imp 9478 83
ind 366
+ 58 0
= 9481 0
imp 9482 83
all 9483
imp 9484 83
imp 9485 83
imp 348 9486
imp 9487 83
spec 9477 0 1391
spec 348 1 1391
mp 348 1391 9490
* 192 0
+ 9492 0
= 9493 0
spec 9483 0 1391
* 6 0
+ 9496 0
= 9497 1
mul0 192
law 9499
add0 9492
law 9501
subst 9498 9492 0 9500 9502
mp 9494 9495 9503
intro 9504
mp 9485 9491 9505
intro 9506
mp 9488 9489 9507
intro 9508
mp 9479 9480 9509
+ 516 5
= 9511 350
imp 9512 83
all 9513
imp 9514 83
imp 9515 83
imp 9374 9516
imp 9517 83
imp 9518 83
all 9519
imp 9520 83
mp 360 1391 1391
intro 9522
intro 9523
mp 362 1391 9524
intro 9525
dne 9526
* 508 1
+ 9528 5
= 9529 506
imp 9530 83
all 9531
imp 9532 83
imp 9533 83
imp 9389 9534
imp 9535 83
imp 9536 83
all 9537
imp 9538 83
= 6 350
imp 9540 83
+ 1043 1
= 9542 506
imp 9543 83
all 9544
imp 9545 83
+ 516 167
= 9547 350
imp 9548 83
all 9549
imp 9550 83
imp 9551 83
imp 9546 9552
imp 9553 83
spec 9537 6 1391
= 168 506
imp 9556 83
all 9557
imp 9558 83
imp 9198 83
s 350
+ 9561 1
= 9562 5
imp 9563 83
all 9564
imp 9565 83
imp 9560 9566
imp 4742 9567
spec 209 6 1391
spec 9568 350 9569
mp 9559 9570 1391
mp 9541 9571 1391
mp 9546 1391 9572
+ 355 6
= 9574 167
spec 9549 1 1391
+ 513 167
= 9577 1
s 356
+ 513 17
s 9580
= 9581 192
refl 9579
law 9583
subst 9582 356 17 1391 9584
addS 355 5
law 9586
subst 9578 9579 167 9585 9587
mp 9575 9576 9588
intro 9589
mp 9551 9573 9590
intro 9591
mp 9554 9555 9592
intro 9593
mp 9539 1391 9594
intro 9595
+ 516 0
= 9597 350
imp 9598 83
all 9599
imp 9600 83
imp 9601 83
imp 6149 9602
imp 9603 83
spec 9537 0 1391
spec 348 111 1391
mp 6149 1391 9606
* 350 192
+ 9608 0
= 9609 167
spec 9599 192 1391
+ 8860 0
= 9612 1
+ 355 350
= 8703 1
+ 64 1
+ 64 167
= 9616 9617
= 1 506
subst 9197 6 350 1391 9215
refl 350
law 9621
subst 9619 350 6 9620 9622
+ 58 6
refl 9624
law 9625
subst 9618 6 350 9623 9626
subst 9615 9574 167 9588 9627
mulS 350 1
law 9629
add0 9608
law 9631
subst 9613 9608 9614 9630 9632
subst 9613 9614 167 9628 9633
mp 9610 9611 9634
intro 9635
mp 9601 9607 9636
intro 9637
mp 9604 9605 9638
intro 9639
mp 9539 1391 9640
intro 9641
mp 9541 9596 9642
intro 9643
dne 9644
mp 9539 1391 9645
intro 9646
gen 9647
mp 359 9527 9648
intro 9649
dne 9650
intro 9651
mp 354 1391 1391
intro 9653
intro 9654
mp 362 1391 9655
intro 9656
dne 9657
mp 354 9652 9658
mp 9521 1391 9659
intro 9660
gen 9661
mp 365 1391 9662
intro 9663
dne 9664
intro 9665
gen 9666
mp 9469 9510 9667
gen 9668
mp 368 9457 9669
intro 9670
gen 9082
mp 349 9671 9672
intro 9673
spec 197 1 1391
mp 191 9675 9056
intro 9676
gen 9677
mp 344 9674 9678
intro 9679
= 312 6190
imp 9681 83
all 9682
imp 9683 83
imp 9684 83
all 9685
imp 9686 83
+ 17 8046
= 9688 262
imp 9689 83
all 9690
imp 9691 83
spec 9685 0 1391
= 7238 5995
spec 9690 1 1391
= 9688 1
+ 0 147
= 1 9697
= 9697 1
+ 0 8143
spec 3 8143 1391
= 9697 2
refl 5995
law 9703
subst 9702 70 8143 8150 9704
subst 9699 9700 8143 9701 9705
subst 9698 5995 8143 9706 9704
subst 7896 8143 5995 9707 8150
subst 549 70 5995 9708 7911
= 9688 25
refl 7238
law 9711
subst 9710 6550 0 7904 9712
subst 9696 7693 5 7696 9713
subst 9696 5 5995 9709 9714
mp 9694 9695 9715
intro 9716
mp 9692 9693 9717
intro 9718
mp 9687 1391 9719
intro 9720
gen 9721
mp 272 1391 9722
intro 9723
dne 9724
intro 9725
gen 9726
gen 9727
mp 337 9680 9728
intro 9729
= 289 7309
imp 9731 83
all 9732
imp 9733 83
imp 9734 83
all 9735
imp 9736 83
= 5338 6857
imp 9738 83
all 9739
imp 9740 83
imp 9741 83
all 9742
imp 9743 83
spec 9742 1 1391
= 314 312
spec 9732 5 1391
+ 126 6599
= 1 9748
refl 312
law 9750
subst 9749 312 314 1391 9751
mp 9746 9747 9752
intro 9753
mp 9734 9745 9754
intro 9755
mp 9744 1391 9756
intro 9757
gen 9758
mp 317 1391 9759
intro 9760
dne 9761
mp 9737 1391 9762
intro 9763
gen 9764
mp 320 1391 9765
intro 9766
dne 9767
intro 9768
gen 9769
gen 9770
gen 9771
mp 334 9730 9772
intro 9773
= 6920 6392
imp 9775 83
all 9776
imp 9777 83
imp 9778 83
all 9779
+ 277 4397
= 4479 9781
imp 9782 83
all 9783
imp 9784 83
imp 9785 83
all 9786
imp 9787 83
+ 899 4425
+ 728 4427
= 9789 9790
imp 9791 83
all 9792
imp 9793 83
imp 9794 83
all 9795
imp 9796 83
* 899 132
+ 936 9798
= 9799 9781
imp 9800 83
all 9801
imp 9802 83
spec 9795 134 1391
* 936 134
+ 728 9805
* 936 25
+ 126 9807
= 9806 9808
spec 9801 25 1391
= 9799 1
+ 5565 937
* 899 126
+ 936 9813
* 899 17
+ 9814 9815
= 9816 1
* 936 17
+ 277 9818
+ 9819 937
+ 728 6661
+ 9821 9815
= 9822 1
+ 6920 9818
+ 728 9815
+ 9825 6661
= 9826 1
+ 6392 9818
+ 4536 6661
= 9829 1
* 1 936
+ 5417 126
+ 9831 9832
* 899 134
+ 277 9834
= 1 9835
= 9835 1
+ 9831 5417
+ 126 9838
* 5 899
* 111 899
+ 9840 9841
+ 277 9842
= 9843 1
+ 126 5417
+ 9831 9845
+ 277 9841
+ 9840 9847
+ 9840 1
= 9848 9849
spec 5458 5417 5459
refl 9846
law 9852
subst 9850 9845 9832 9851 9853
+ 277 9849
+ 9840 5456
= 9855 9856
+ 728 8
+ 5 7510
= 9858 9859
all 9860
spec 34 126 1391
spec 9861 9831 9862
spec 9857 5417 9863
subst 9844 9846 9833 9854 9864
= 9835 5456
= 9834 1
* 936 42
* 899 645
= 9869 1
+ 4367 9818
+ 4395 6661
= 9872 1
+ 9831 9818
+ 9840 6661
= 9875 9849
* 1 899
= 4397 9877
spec 66 936 1391
spec 9878 17 9879
refl 9874
law 9881
subst 9876 9818 5417 9880 9882
+ 1 6661
= 9872 9884
spec 9878 1 9879
refl 9871
law 9887
subst 9885 4367 9831 9886 9888
subst 9873 9874 9838 9883 9889
* 899 8
+ 4395 4397
= 9891 9892
* 1196 8
+ 4425 4427
= 9894 9895
all 9896
spec 74 936 1391
spec 9897 1 9898
spec 9893 17 9899
subst 9870 9871 9838 9890 9900
= 9834 4397
refl 9807
law 9903
subst 9902 25 42 7291 9904
subst 9867 9868 9838 9901 9905
refl 9808
law 9907
subst 9866 9807 9838 9906 9908
subst 9837 9839 9833 9865 9909
subst 9836 9808 9833 9910 9908
+ 9831 126
+ 9912 5417
+ 9840 277
+ 9914 9841
= 9915 1
+ 9914 1
= 9917 9856
* 17 1196
+ 9919 5
+ 9920 1
+ 9919 8
= 9921 9922
all 9923
spec 23 9831 1391
spec 9924 126 9925
spec 9918 5417 9926
subst 9916 9846 9833 9854 9927
+ 9912 9818
+ 9914 6661
= 9930 9917
refl 9929
law 9932
subst 9931 9818 5417 9880 9933
= 9829 9884
= 4536 1
+ 126 9831
spec 5458 9831 5459
= 4536 5456
refl 6392
law 9940
subst 9939 4367 9831 9886 9941
subst 9936 9937 9912 9938 9942
refl 9828
law 9944
subst 9935 6392 9912 9943 9945
subst 9830 9929 9913 9934 9946
subst 9830 9913 9833 9928 9947
subst 9830 9833 9808 9911 9948
= 9826 9884
refl 9824
law 9951
subst 9950 6920 6392 1391 9952
subst 9827 9828 9808 9949 9953
* 5 936
+ 5417 277
+ 9955 9956
= 1 9826
+ 9955 277
+ 9959 5417
* 17 899
+ 9961 728
+ 9962 9841
= 9963 1
+ 277 5417
+ 9955 9965
+ 728 9841
+ 9961 9967
+ 9961 1
= 9968 9969
+ 1 728
= 7510 9971
spec 15 277 1391
spec 9972 5417 9973
refl 9966
law 9975
subst 9970 9965 9956 9974 9976
+ 9962 1
+ 9961 7510
= 9978 9979
* 111 1196
+ 9981 5
+ 9982 1
+ 9981 8
= 9983 9984
all 9985
spec 23 9955 1391
spec 9986 277 9987
spec 9980 5417 9988
subst 9964 9966 9957 9977 9989
+ 9959 9818
+ 9962 6661
= 9992 9978
refl 9991
law 9994
subst 9993 9818 5417 9880 9995
= 9825 1
+ 277 9955
spec 9972 9955 9973
= 9825 7510
spec 9878 5 9879
refl 6920
law 10002
subst 10000 937 9955 10001 10003
subst 9997 9998 9959 9999 10004
subst 9950 6920 9959 10005 9952
subst 9827 9991 9960 9996 10006
subst 9827 9960 9957 9990 10007
subst 9958 9824 9957 10008 9952
+ 9956 9955
+ 9841 728
+ 10011 9961
= 10012 1
+ 5417 9959
+ 9841 9969
+ 9841 1
+ 9961 10016
= 10015 10017
* 126 1196
+ 10019 8
+ 10019 1
+ 5 10021
= 10020 10022
all 10023
spec 34 5417 1391
spec 10024 9955 10025
spec 10018 277 10026
+ 5417 9998
+ 728 9961
+ 9841 10029
= 10030 10016
refl 10028
law 10032
subst 10031 9998 9959 9999 10033
+ 10011 1
+ 9841 7510
= 10035 10036
+ 10019 5
+ 10038 1
= 10039 10020
all 10040
spec 23 5417 1391
spec 10041 277 10042
spec 10037 9955 10043
subst 10013 10028 10014 10034 10044
subst 10013 10014 9957 10027 10045
+ 9956 937
+ 10011 9815
= 10048 10035
refl 10047
law 10050
subst 10049 937 9955 10001 10051
+ 1 9815
= 9822 10053
= 9821 1
= 9821 7510
refl 9819
law 10057
subst 10056 9818 5417 9880 10058
subst 10055 9965 9956 9974 10059
refl 9820
law 10061
subst 10054 9819 9956 10060 10062
subst 9823 10047 10010 10052 10063
subst 9823 10010 9957 10046 10064
subst 9823 9957 9824 10009 10065
subst 9823 9824 9808 9954 10066
= 9816 10053
refl 9812
law 10069
subst 10068 5565 9819 1391 10070
subst 9817 9820 9808 10067 10071
+ 5467 728
+ 9955 10073
= 1 9816
+ 10073 9955
* 126 899
+ 10077 936
+ 10078 9961
= 10079 1
+ 9955 728
+ 5467 10081
+ 10077 9969
+ 10077 1
+ 9961 10084
= 10083 10085
* 277 1196
+ 10087 8
+ 10087 1
+ 5 10089
= 10088 10090
all 10091
spec 34 5467 1391
spec 10092 9955 10093
spec 10086 728 10094
+ 728 9955
+ 5467 10096
+ 936 9961
+ 10077 10098
= 10099 10084
+ 936 1
+ 1 936
= 10101 10102
spec 15 728 1391
spec 10103 9955 10104
refl 10097
law 10106
subst 10100 10096 10081 10105 10107
+ 10078 1
+ 10077 10101
= 10109 10110
+ 10087 5
+ 10112 1
= 10113 10088
all 10114
spec 23 5467 1391
spec 10115 728 10116
spec 10111 9955 10117
subst 10080 10097 10082 10108 10118
subst 10080 10082 10074 10095 10119
+ 10073 937
+ 10078 9815
= 10122 10109
refl 10121
law 10124
subst 10123 937 9955 10001 10125
= 9814 1
+ 728 5467
spec 10103 5467 10104
= 9814 10101
spec 9878 111 9879
refl 5565
law 10132
subst 10130 5564 5467 10131 10133
subst 10127 10128 10073 10129 10134
subst 10068 5565 10073 10135 10070
subst 9817 10121 10076 10126 10136
subst 9817 10076 10074 10120 10137
subst 10075 9812 10074 10138 10070
+ 9955 5467
+ 728 10140
+ 9961 10077
+ 936 10142
= 10143 1
+ 9955 10128
+ 936 10077
+ 9961 10146
= 10147 9969
refl 10145
law 10149
subst 10148 10128 10073 10129 10150
+ 936 9969
+ 9961 10101
= 10152 10153
+ 899 8
+ 899 1
+ 5 10156
= 10155 10157
all 10158
spec 34 728 1391
spec 10159 9955 10160
spec 10154 5467 10161
subst 10144 10145 10074 10151 10162
= 9799 10101
= 9798 1
* 936 645
* 899 597
= 10167 1
+ 937 5564
+ 9815 9813
= 10170 1
+ 9955 5564
+ 9961 9813
= 10173 9969
refl 10172
law 10175
subst 10174 5564 5467 10131 10176
+ 1 9813
= 10170 10178
refl 10169
law 10180
subst 10179 937 9955 10001 10181
subst 10171 10172 10140 10177 10182
* 899 25
+ 9815 4397
= 10184 10185
spec 9897 5 9898
spec 10186 111 10187
subst 10168 10169 10140 10183 10188
= 9798 4397
spec 5369 5 5370
refl 9805
law 10192
subst 10190 134 645 10191 10193
subst 10165 10166 10140 10189 10194
refl 9806
law 10196
subst 10164 9805 10140 10195 10197
subst 9811 10141 10074 10163 10198
subst 9811 10074 9812 10139 10199
subst 9811 9812 9808 10072 10200
mp 9809 9810 10201
intro 10202
mp 9803 9804 10203
intro 10204
mp 9797 1391 10205
intro 10206
gen 10207
mp 9777 1391 10208
intro 10209
dne 10210
mp 9788 1391 10211
intro 10212
gen 10213
mp 9780 1391 10214
intro 10215
dne 10216
mp 7140 1391 10217
intro 10218
gen 10219
mp 284 1391 10220
intro 10221
dne 10222
mp 7133 1391 10223
intro 10224
gen 10225
mp 287 1391 10226
intro 10227
dne 10228
intro 10229
intro 10230
gen 10231
gen 10232
gen 10233
gen 10234
mp 310 9774 10235
intro 10236
= 313 111
imp 10238 83
all 10239
imp 10240 83
+ 111 145
= 313 10242
imp 10243 83
all 10244
imp 10245 83
= 313 145
imp 10247 83
all 10248
imp 10249 83
= 280 1400
imp 10251 83
all 10252
imp 10253 83
= 280 126
imp 10255 83
all 10256
imp 10257 83
imp 10254 10258
imp 7533 10259
= 731 18
imp 10261 83
all 10262
imp 10263 83
= 731 17
imp 10265 83
all 10266
imp 10267 83
imp 10264 10268
imp 7574 10269
all 10270
spec 259 111 1391
spec 10271 17 10272
spec 10260 147 10273
= 147 147
spec 10248 5 1391
refl 147
law 10277
mp 10275 10276 10278
intro 10279
mp 10250 10274 10280
= 238 261
spec 10244 1 1391
= 311 1
= 1 10242
refl 261
law 10286
subst 10285 261 262 1391 10287
+ 0 311
= 1 10289
= 10289 1
+ 0 8147
spec 3 8147 1391
= 10289 2
* 1 126
= 313 10295
spec 66 111 1391
spec 10296 1 10297
refl 262
law 10299
subst 10294 238 8147 10298 10300
subst 10291 10292 8147 10293 10301
subst 10290 262 8147 10302 10300
subst 10284 8147 262 10303 10298
subst 10284 262 261 10288 10304
mp 10282 10283 10305
intro 10306
mp 10246 10281 10307
mp 10241 1391 10308
intro 10309
gen 10310
mp 265 1391 10311
intro 10312
dne 10313
mp 242 1391 10314
intro 10315
gen 10316
mp 268 1391 10317
intro 10318
dne 10319
intro 10320
gen 10321
gen 10322
mp 276 10237 10323
intro 10324
= 238 7338
imp 10326 83
all 10327
imp 10328 83
= 313 17
imp 10330 83
all 10331
imp 10332 83
= 313 18
imp 10334 83
all 10335
imp 10336 83
imp 10337 6481
imp 10333 10338
= 280 17
imp 10340 83
all 10341
imp 10342 83
= 280 18
imp 10344 83
all 10345
imp 10346 83
imp 10347 7533
imp 10343 10348
all 10349
spec 254 17 1391
spec 10350 1 10351
spec 10339 5 10352
mp 250 10353 1391
spec 7287 1 8156
subst 6481 8 13 10355 1391
mp 10329 10354 10356
intro 10357
intro 10358
gen 10359
gen 10360
gen 10361
mp 260 10325 10362
intro 10363
= 313 618
imp 10365 83
all 10366
= 280 111
imp 10368 83
all 10369
imp 10370 83
+ 1358 1
= 10372 126
imp 10373 83
all 10374
imp 10375 83
spec 86 126 1391
subst 7574 0 17 3621 10377
intro 10378
= 112 0
imp 10380 83
all 10381
imp 10382 83
spec 236 17 1391
+ 0 126
= 5375 10385
imp 10386 83
all 10387
imp 10388 83
= 5378 4317
imp 10390 83
all 10391
imp 10392 83
= 127 0
imp 10394 83
all 10395
imp 10396 83
imp 10393 10397
+ 7502 1
= 10399 18
imp 10400 83
all 10401
imp 10402 83
imp 10403 7873
all 10404
spec 165 17 1391
spec 10405 0 10406
spec 10398 111 10407
= 10372 10385
imp 10409 83
all 10410
imp 10411 83
= 5375 1358
imp 10413 83
all 10414
imp 10415 83
= 7448 1102
imp 10417 83
all 10418
imp 10419 83
+ 1102 1
= 10421 5
imp 10422 83
all 10423
imp 10424 83
imp 10425 7460
imp 10420 10426
+ 0 111
spec 7475 618 7476
spec 10427 10428 10429
= 599 618
= 5346 1
imp 10432 7460
spec 109 599 1391
spec 10433 618 10434
refl 618
law 10436
subst 1359 618 599 5397 10437
mp 10431 10435 10438
mp 10416 10430 10439
= 127 10385
imp 10441 83
all 10442
imp 10443 83
= 10421 277
imp 10445 83
all 10446
imp 10447 83
imp 7490 10425
imp 10448 10449
+ 1110 1
= 10451 17
imp 10452 83
all 10453
imp 10454 83
= 10451 5
imp 10456 83
all 10457
imp 10458 83
imp 107 10459
imp 10455 10460
all 10461
spec 124 618 1391
spec 10462 111 10463
spec 10450 10428 10464
mp 10376 10465 1391
= 111 10428
imp 1969 7490
spec 109 111 1391
spec 10468 10428 10469
= 1 10385
spec 3 111 1391
refl 10428
law 10473
subst 10471 10428 111 10472 10474
mp 10467 10470 10475
mp 10444 10466 10476
mp 10412 10440 10477
mp 10389 10408 10478
mp 10383 10384 10479
mp 387 10379 10480
intro 10481
= 6605 126
imp 10483 83
all 10484
imp 10485 83
= 10372 278
imp 10487 83
all 10488
imp 10489 83
= 10421 941
imp 10491 83
all 10492
imp 10493 83
+ 941 1
= 10495 5
imp 10496 83
all 10497
imp 10498 83
imp 10499 10425
imp 10494 10500
spec 10462 313 10463
spec 10501 111 10502
= 618 313
= 1358 1
imp 10505 10425
spec 109 618 1391
spec 10506 313 10507
= 1 278
refl 313
law 10510
subst 10509 313 618 1391 10511
mp 10504 10508 10512
mp 10490 10503 10513
= 7985 126
imp 10515 83
all 10516
imp 10517 83
= 6605 6599
imp 10519 83
all 10520
imp 10521 83
= 10495 6619
imp 10523 83
all 10524
imp 10525 83
+ 6619 1
= 10527 5
imp 10528 83
all 10529
imp 10530 83
imp 10531 10499
imp 10526 10532
+ 5564 1
= 10534 17
imp 10535 83
all 10536
imp 10537 83
= 10534 5
imp 10539 83
all 10540
imp 10541 83
imp 107 10542
imp 10538 10543
all 10544
spec 124 313 1391
spec 10545 311 10546
spec 10533 111 10547
= 7510 728
imp 10549 83
all 10550
imp 10551 83
= 10495 729
imp 10553 83
all 10554
imp 10555 83
imp 107 10556
imp 10552 10557
= 10101 936
imp 10559 83
all 10560
imp 10561 83
+ 9818 1
= 10563 937
imp 10564 83
all 10565
imp 10566 83
imp 107 10567
imp 10562 10568
all 10569
= 10156 111
imp 10571 83
all 10572
imp 10573 83
+ 9815 1
= 10575 147
imp 10576 83
all 10577
imp 10578 83
imp 107 10579
imp 10574 10580
all 10581
all 10582
spec 156 126 1391
spec 10583 126 10584
spec 10570 1 10585
spec 10558 5 10586
spec 91 126 1391
mp 7500 10587 10588
mp 203 10589 8976
mp 10522 10548 10590
= 311 111
= 6599 1
imp 10593 10531
spec 109 311 1391
spec 10594 111 10595
mp 10592 10596 1391
mp 10518 10591 10597
mp 10486 10514 10598
mp 10376 10482 10599
mp 10371 1391 10600
intro 10601
= 731 126
imp 10603 83
all 10604
imp 10605 83
spec 10604 1 1391
= 7309 1358
= 5395 5368
= 729 126
imp 10609 10610
+ 1 9818
= 10612 13
= 9818 5
imp 10613 10614
all 10615
spec 46 280 1391
spec 10616 111 10617
spec 10611 126 10618
= 730 1
+ 6599 280
+ 6619 729
= 10622 1
* 277 25
* 728 134
= 10625 1
= 10625 731
refl 10624
law 10628
subst 10627 25 5 1391 10629
subst 10626 278 1358 1391 10630
= 1 10625
* 728 112
+ 6619 731
= 10633 10634
* 936 8
+ 937 4367
= 10636 10637
all 10638
spec 74 277 1391
spec 10639 17 10640
spec 10635 1 10641
subst 10632 10624 10621 10642 10629
subst 10623 10624 1358 10631 10643
= 730 5395
= 1 6619
refl 6599
law 10647
subst 10646 6599 126 1391 10648
refl 7309
law 10650
subst 10645 126 6599 10649 10651
subst 10620 10621 1358 10644 10652
mp 10608 10619 10653
mp 10368 10607 10654
intro 10655
mp 10606 1391 10656
intro 10657
gen 10658
mp 106 1391 10659
intro 10660
dne 10661
mp 10371 1391 10662
intro 10663
mp 199 10602 10664
intro 10665
dne 10666
mp 10371 1391 10667
intro 10668
gen 10669
mp 10367 1391 10670
intro 10671
dne 10672
mp 10333 1391 10673
intro 10674
gen 10675
mp 241 1391 10676
intro 10677
dne 10678
intro 10679
intro 10680
gen 10681
gen 10682
gen 10683
mp 255 10364 10684
intro 10685
spec 212 0 9114
mp 235 10687 1391
mp 96 10688 7888
intro 10689
gen 10690
mp 237 10686 10691
intro 10692
spec 5660 1 1391
= 843 1
subst 412 5 215 1391 2279
* 2281 5
= 10697 1
+ 1006 1006
= 10699 1
+ 1 55
+ 5 1006
= 10702 8
spec 56 1 1391
refl 10701
law 10705
subst 10703 55 1 10704 10706
+ 1 1006
= 10699 10708
refl 2362
law 10710
subst 10709 55 1 10704 10711
subst 10700 10701 215 10707 10712
spec 2363 1 2370
subst 10698 2362 215 10713 10714
= 843 64
refl 221
law 10717
subst 10716 220 2281 2297 10718
subst 10695 2361 215 10715 10719
subst 10695 215 5 10696 10720
mp 222 10694 10721
intro 10722
mp 5662 1391 10723
intro 10724
gen 10725
mp 218 1391 10726
intro 10727
dne 10728
intro 10729
mp 226 1391 10730
spec 854 1 1391
= 1 843
subst 10733 221 5 1391 10718
subst 549 221 215 10720 10734
mp 216 10732 10735
intro 10736
mp 856 1391 10737
intro 10738
gen 10739
mp 224 1391 10740
intro 10741
dne 10742
intro 10743
mp 227 10731 10744
intro 10745
gen 10746
mp 231 10693 10747
intro 10748
spec 4755 1 4756
spec 7340 5 10750
imp 550 4742
imp 120 10752
spec 209 5 1391
spec 10753 1 10754
mp 107 10755 1391
mp 186 10756 1391
mp 185 10751 10757
mp 203 10758 1391
mp 4733 4734 10759
intro 10760
dne 10761
intro 10762
intro 10763
gen 10764
gen 10765
mp 214 10749 10766
intro 10767
mp 191 9675 1391
= 507 111
imp 10770 83
all 10771
imp 10772 83
spec 10771 1 1391
+ 506 5
= 10775 1
= 1 132
refl 134
law 10778
subst 10777 134 17 1391 10779
subst 388 17 134 10780 2276
= 10775 127
+ 51 4190
+ 111 192
+ 126 6
= 1 10785
= 10785 1
+ 111 338
+ 126 2364
= 10789 1
+ 51 112
+ 51 1400
= 10792 338
spec 5369 1 5370
refl 10791
law 10795
subst 10793 112 4190 10794 10796
+ 126 338
+ 51 127
= 10798 10799
+ 277 8
+ 5 5456
= 10801 10802
all 10803
spec 34 111 1391
spec 10804 51 10805
spec 10800 1 10806
subst 10790 10791 10783 10797 10807
= 10785 127
refl 10784
law 10810
subst 10809 192 338 9252 10811
subst 10787 10788 10783 10808 10812
subst 10786 10784 10783 10813 10811
+ 51 111
+ 10815 1
+ 51 126
+ 10817 5
= 10818 1
+ 10817 1
= 10820 10799
+ 2364 1
+ 51 8
= 10822 10823
all 10824
spec 23 51 1391
spec 10825 111 10826
spec 10821 1 10827
subst 10819 10791 10783 10797 10828
= 10775 13
= 506 1
spec 5369 51 5370
= 1 9176
= 9176 1
s 7187
s 7728
= 10836 192
refl 10835
law 10838
subst 10837 7187 111 7189 10839
addS 111 0
law 10841
subst 10834 10835 350 10840 10842
refl 9164
law 10844
subst 10833 9164 350 10843 10845
subst 10831 9164 10815 10832 10846
refl 528
law 10848
subst 10830 350 10815 10847 10849
subst 10776 10816 10783 10829 10850
subst 10776 10783 10784 10814 10851
subst 10782 192 5 9354 10852
subst 10776 134 17 10781 10853
mp 6035 10774 10854
intro 10855
mp 10773 1391 10856
intro 10857
gen 10858
mp 195 10769 10859
intro 10860
dne 10861
mp 6038 1391 10862
intro 10863
= 111 112
subst 10865 0 1 7614 7620
subst 1161 25 5 1391 10866
mp 37 1391 10867
intro 10868
dne 10869
mp 6038 1391 10870
intro 10871
mp 191 10864 10872
intro 10873
dne 10874
mp 6038 1391 10875
intro 10876
gen 10877
mp 106 1391 10878
intro 10879
dne 10880
intro 10881
intro 10882
gen 10883
gen 10884
mp 210 10768 10885
intro 10886
imp 185 83
= 8 167
imp 10889 83
all 10890
imp 10891 83
imp 10888 10892
all 10893
imp 205 10894
all 10895
imp 96 83
imp 10897 235
all 10898
ind 205
mp 96 1391 7888
intro 10901
dne 10902
intro 10903
gen 10904
mp 10899 10900 10905
= 25 350
imp 10907 83
all 10908
imp 10909 83
= 8 506
imp 10911 83
all 10912
imp 10913 83
spec 174 1 1391
spec 173 17 10915
imp 3573 83
imp 10917 3577
spec 10918 1 1391
spec 4170 1 4171
mp 120 10920 1391
subst 4752 192 5 9354 10921
mp 6038 1391 10922
intro 10923
mp 7395 10919 10924
mp 3364 10916 10925
subst 10914 192 5 9354 10926
mp 10910 1391 10927
intro 10928
gen 10929
mp 195 10769 10930
intro 10931
dne 10932
mp 10892 1391 10933
intro 10934
= 8 350
imp 10936 83
all 10937
imp 10938 83
spec 96 6 1391
subst 10939 0 1 7614 10940
mp 10892 1391 10941
intro 10942
mp 191 10935 10943
intro 10944
dne 10945
intro 10946
gen 10947
intro 10948
gen 10949
mp 10896 10906 10950
mp 206 10887 10951
intro 10952
= 192 0
imp 10954 83
= 6 192
imp 10956 83
all 10957
imp 10958 83
imp 10955 10959
imp 197 10960
all 10961
imp 2436 83
= 0 192
imp 10964 83
all 10965
imp 10966 83
imp 10963 10967
ind 197
mp 2436 1391 2726
intro 10970
dne 10971
intro 10972
mp 10968 10969 10973
= 192 192
spec 10957 1 1391
refl 192
law 10977
mp 10975 10976 10978
intro 10979
intro 10980
intro 10981
gen 10982
mp 10962 10974 10983
mp 198 10953 10984
intro 10985
mp 185 10751 1391
spec 109 1 1391
spec 108 5 10988
mp 443 10989 7157
mp 203 10987 10990
mp 4733 4734 10991
intro 10992
intro 10993
gen 10994
gen 10995
mp 189 10986 10996
intro 10997
nz 1
law 10999
+ 5 192
= 11001 7693
+ 1 6
= 11003 2341
= 6 0
imp 11004 11005
+ 1 167
= 11007 13
= 167 5
imp 11008 11009
all 11010
spec 46 192 1391
spec 11011 0 11012
spec 11006 5 11013
+ 17 6
= 11015 1
+ 167 5
= 11017 1
subst 11018 5 7693 7699 1391
+ 51 13
= 1 11017
+ 51 17
+ 11022 5
= 11023 1
+ 51 18
= 11025 338
refl 10823
law 11027
subst 11026 8 13 10355 11028
+ 11022 1
+ 51 25
= 11030 11031
spec 10825 5 10826
spec 11032 1 11033
subst 11024 10823 11020 11029 11034
= 11017 13
refl 7
law 11037
subst 11036 6 2364 9213 11038
subst 11018 10822 11020 11035 11039
subst 11021 7 11020 11040 11038
+ 5 338
+ 17 2364
= 11043 1
+ 17 338
= 11045 11031
+ 111 8
+ 5 112
= 11047 11048
all 11049
spec 34 5 1391
spec 11050 51 11051
spec 11046 1 11052
subst 11044 10823 11020 11029 11053
= 11015 25
refl 11001
law 11056
subst 11055 192 338 9252 11057
subst 11016 11042 11020 11054 11058
subst 11016 11020 7 11041 11059
subst 11016 7 7693 11019 11060
mp 11002 11014 11061
mp 10954 11000 11062
mp 83 1391 11063
intro 11064
gen 11065
mp 178 1391 11066
intro 11067
dne 11068
intro 11069
gen 11070
mp 181 10998 11071
intro 11072
spec 8418 1 1391
+ 350 5
= 11075 192
subst 412 5 25 7593 2279
= 11075 1
+ 51 42
s 25
s 134
= 1 11081
= 11081 1
+ 42 51
+ 645 51
= 11085 1
+ 1 11022
= 11042 10823
spec 34 1 1391
spec 33 51 11089
spec 11088 17 11090
+ 1 9140
+ 5 9164
= 11093 8
spec 7289 51 7290
refl 11092
law 11096
subst 11094 9140 11022 11095 11097
= 7362 11048
spec 23 1 1391
spec 22 17 11100
spec 11099 51 11101
subst 11086 11092 11087 11098 11102
subst 11086 11087 11079 11091 11103
s 42
= 1 11085
+ 42 0
s 11107
+ 645 0
s 11109
= 11110 192
add0 42
law 11112
refl 11108
law 11114
subst 11111 11107 42 11113 11115
addS 42 0
law 11117
subst 11086 11108 11105 11116 11118
refl 11084
law 11120
subst 11106 11084 11105 11119 11121
= 11081 192
refl 11080
law 11124
subst 11123 25 42 7291 11125
subst 11083 11105 11084 11122 11126
subst 11083 11084 11079 11104 11127
subst 11082 11080 11079 11128 11125
+ 10815 5
= 11130 1
+ 51 134
= 11132 338
refl 11031
law 11134
subst 11133 25 42 7291 11135
= 10816 10791
spec 10825 17 10826
spec 11137 1 11138
subst 11131 11031 11079 11136 11139
= 11075 13
= 350 1
= 1 9164
= 9164 1
= 10835 192
refl 9202
law 11146
subst 11145 7176 17 7178 11147
addS 17 0
law 11149
subst 11144 9202 167 11148 11150
refl 9140
law 11152
subst 11143 9140 167 11151 11153
subst 11142 9140 11022 11095 11154
refl 168
law 11156
subst 11141 167 11022 11155 11157
subst 11078 11030 11079 11140 11158
subst 11078 11079 11080 11129 11159
subst 11076 25 5 11077 11160
mp 169 11074 11161
intro 11162
mp 8420 1391 11163
intro 11164
gen 11165
mp 106 1391 11166
intro 11167
dne 11168
intro 11169
gen 11170
gen 11171
mp 175 11073 11172
intro 11173
spec 129 1 1391
+ 112 5
= 11176 18
= 5378 112
= 1400 111
imp 11178 11179
= 7501 8
= 2023 5
imp 11181 11182
all 11183
spec 40 112 1391
spec 11184 17 11185
spec 11180 5 11186
+ 1400 17
= 11188 1
+ 1 645
+ 132 5
= 1 11191
= 11191 1
+ 597 5
= 11194 1
+ 5 4190
spec 11050 1 11051
spec 32 111 11197
+ 17 1400
= 11199 25
refl 11048
law 11201
subst 11200 112 4190 10794 11202
+ 17 127
= 7371 11204
= 158 11047
all 11206
spec 23 5 1391
spec 11207 111 11208
spec 11205 1 11209
subst 11195 11048 11196 11203 11210
subst 11195 11196 11190 11198 11211
= 11191 13
refl 158
law 11214
subst 11213 134 645 10191 11215
subst 11193 7362 11190 11212 11216
subst 11192 158 11190 11217 11215
+ 4190 5
+ 7259 17
= 11220 1
+ 1 134
+ 5 132
= 11223 8
refl 11222
law 11225
subst 11224 134 645 10191 11226
+ 7259 1
= 11228 5357
spec 22 111 11100
spec 11229 5 11230
subst 11221 11222 11190 11227 11231
= 11188 42
refl 11176
law 11234
subst 11233 112 4190 10794 11235
subst 11189 11219 11190 11232 11236
subst 11189 11190 158 11218 11237
subst 11189 158 18 1391 11238
mp 11177 11187 11239
mp 113 11175 11240
intro 11241
mp 131 1391 11242
intro 11243
gen 11244
mp 161 1391 11245
intro 11246
dne 11247
intro 11248
gen 11249
gen 11250
gen 11251
mp 166 11174 11252
intro 11253
* 277 111
+ 11255 1
= 11256 145
imp 11257 83
all 11258
imp 11259 83
* 728 126
+ 11261 1
= 11262 11255
imp 11263 83
all 11264
imp 11265 83
+ 4655 313
+ 11255 11267
= 11268 145
spec 11264 11267 1391
* 17 126
+ 11271 64
+ 11261 11272
= 11273 8147
= 1 3995
refl 7502
law 11276
subst 11275 7502 126 1391 11277
subst 963 126 7502 11278 8541
* 3995 5
+ 11271 11280
+ 11261 11281
* 3995 1
= 11282 11283
refl 112
law 11285
subst 2021 112 17 1391 11286
subst 388 17 112 11287 2276
= 11282 1
* 111 277
+ 4655 11290
+ 5341 11291
+ 64 11292
* 7502 112
* 3995 1400
= 1 11295
= 11295 1
* 7266 4190
+ 17 728
* 11299 7259
= 11300 1
+ 64 4655
+ 5341 11290
+ 11302 11303
* 5 17
+ 11305 11271
* 126 728
+ 5347 11307
+ 11306 11308
= 11309 1
+ 4655 11303
+ 64 11311
+ 11271 11308
+ 11305 11313
+ 11305 1
= 11314 11315
+ 11271 5352
+ 11271 1
+ 5347 11318
= 11317 11319
+ 11290 8
+ 11290 1
+ 5 11322
= 11321 11323
all 11324
spec 34 4655 1391
spec 11325 5341 11326
spec 11320 11290 11327
refl 11312
law 11329
subst 11316 11311 11292 11328 11330
+ 11306 1
+ 11305 11318
= 11332 11333
* 17 111
+ 11335 5
+ 11336 1
+ 11335 8
= 11337 11338
all 11339
spec 23 64 1391
spec 11340 4655 11341
spec 11334 11303 11342
subst 11310 11312 11293 11331 11343
* 5 4190
* 277 4190
+ 11345 11346
* 17 7259
* 728 7259
+ 11348 11349
= 11350 1
+ 11302 11346
+ 11306 11349
= 11353 11332
= 11349 1
+ 280 11255
+ 729 11261
= 11357 1
+ 5341 11255
+ 5347 11261
= 11360 5352
spec 5389 111 5390
refl 11359
law 11363
subst 11361 11255 11290 11362 11364
+ 1 11261
= 11357 11366
refl 11356
law 11368
subst 11367 280 5341 5391 11369
subst 11358 11359 11303 11365 11370
* 728 8
+ 729 731
= 11372 11373
spec 10639 1 10640
spec 11374 111 11375
subst 11355 11356 11303 11371 11376
refl 11352
law 11378
subst 11354 11346 11303 11377 11379
+ 1 11349
= 11350 11381
= 11348 1
+ 59 4655
+ 69 11271
+ 1 11271
= 11385 11386
= 70 8143
spec 66 5 1391
spec 11388 1 11389
refl 11384
law 11391
subst 11387 59 64 11390 11392
* 111 8
+ 147 238
= 11394 11395
all 11396
spec 74 5 1391
spec 11397 1 11398
spec 72 111 11399
subst 11383 11384 11302 11393 11400
refl 11347
law 11402
subst 11382 11345 11302 11401 11403
subst 11351 11352 11304 11380 11404
* 11299 1
+ 70 731
= 11406 11407
* 134 1
+ 238 59
= 11409 11410
all 11411
spec 80 5 1391
spec 11412 277 11413
spec 11408 4190 11414
subst 11301 11347 11304 11405 11415
subst 11301 11304 11293 11344 11416
* 7266 112
* 11299 1400
= 11419 11406
refl 11418
law 11421
subst 11420 112 4190 10794 11422
* 1 1400
= 11295 11424
spec 9972 5 9973
refl 11294
law 11427
subst 11425 7502 7266 11426 11428
subst 11297 11418 11298 11423 11429
subst 11297 11298 11293 11417 11430
subst 11296 11294 11293 11431 11428
+ 5341 4655
+ 64 11433
+ 11290 11434
+ 5347 11271
+ 11305 11436
+ 11307 11437
= 11438 1
+ 11290 11433
+ 64 11440
+ 11307 11436
+ 11305 11442
= 11443 11315
= 11442 1
+ 11290 4655
+ 5341 11446
+ 11307 11271
+ 5347 11448
= 11449 5352
+ 11307 1
+ 1 11307
= 11451 11452
spec 15 11290 1391
spec 11453 4655 11454
refl 11447
law 11456
subst 11450 11446 11291 11455 11457
+ 11307 5352
+ 5347 11451
= 11459 11460
* 277 936
+ 11462 8
+ 11462 1
+ 5 11464
= 11463 11465
all 11466
spec 34 11290 1391
spec 11467 5341 11468
spec 11461 4655 11469
subst 11445 11447 11292 11458 11470
refl 11441
law 11472
subst 11444 11440 11292 11471 11473
+ 11307 11315
+ 11305 11451
= 11475 11476
spec 11467 64 11468
spec 11477 11433 11478
subst 11439 11441 11293 11474 11479
* 7502 1
+ 4655 11481
+ 11290 11482
+ 11307 11281
= 11484 11451
= 11281 1
+ 64 5341
+ 4655 11487
+ 11305 5347
+ 11271 11489
= 11490 1
+ 4655 5341
+ 64 11492
+ 11271 5347
+ 11305 11494
= 11495 11315
= 11318 11386
spec 15 4655 1391
spec 11497 5341 11498
refl 11493
law 11500
subst 11496 11492 11433 11499 11501
+ 11271 11315
= 11503 11333
spec 11325 64 11326
spec 11504 5341 11505
subst 11491 11493 11434 11502 11506
= 11281 11318
= 11280 1
* 7266 1
* 11299 5
= 11511 1
+ 59 280
+ 69 729
= 11514 1
+ 64 280
+ 11305 729
= 11517 11315
refl 11516
law 11519
subst 11518 280 5341 5391 11520
= 11514 5395
refl 11513
law 11523
subst 11522 59 64 11390 11524
subst 11515 11516 11487 11521 11525
spec 11408 1 11414
subst 11512 11513 11487 11526 11527
= 11280 64
refl 11481
law 11530
subst 11529 7502 7266 11426 11531
subst 11509 11510 11487 11528 11532
refl 11482
law 11534
subst 11508 11481 11487 11533 11535
subst 11486 11488 11434 11507 11536
refl 11483
law 11538
subst 11485 11482 11434 11537 11539
+ 1 11281
= 11282 11541
+ 11255 11482
refl 11543
law 11544
subst 11542 11255 11290 11362 11545
subst 11289 11483 11435 11540 11546
subst 11289 11435 11293 11480 11547
subst 11289 11293 11294 11432 11548
subst 11284 112 17 11288 11549
subst 11274 7502 126 11279 11550
mp 11269 11270 11551
intro 11552
mp 11266 1391 11553
intro 11554
gen 11555
mp 115 1391 11556
intro 11557
dne 11558
mp 11260 1391 11559
intro 11560
gen 11561
mp 130 1391 11562
intro 11563
dne 11564
intro 11565
intro 11566
gen 11567
gen 11568
gen 11569
gen 11570
mp 157 11254 11571
intro 11572
+ 1085 1
= 11574 132
imp 11575 83
all 11576
imp 11577 83
+ 4365 1
= 11579 1085
imp 11580 83
all 11581
imp 11582 83
+ 1085 8
= 11584 132
spec 11581 8 1391
+ 4365 18
= 11587 4190
= 11587 7515
= 11587 1
+ 5 5490
+ 1 11591
+ 7502 112
+ 3995 1400
= 1 11594
= 11594 1
+ 7266 4190
+ 11299 7259
= 11598 1
+ 1 5490
+ 5 11600
spec 32 5490 11197
+ 277 4190
+ 5 11603
+ 728 7259
+ 17 11605
= 11606 25
= 11605 1
+ 1 1085
+ 5 4365
= 11610 8
spec 9972 111 9973
refl 11609
law 11613
subst 11611 1085 5490 11612 11614
+ 936 8
+ 5 10101
= 11616 11617
all 11618
spec 34 277 1391
spec 11619 1 11620
spec 9860 111 11621
subst 11608 11609 11600 11615 11622
refl 11604
law 11624
subst 11607 11603 11600 11623 11625
+ 11299 1
+ 17 7510
= 11627 11628
spec 11207 277 11208
spec 11629 4190 11630
subst 11599 11604 11601 11626 11631
subst 11599 11601 11592 11602 11632
+ 7266 112
+ 11299 1400
= 11635 11627
refl 11634
law 11637
subst 11636 112 4190 10794 11638
+ 1 1400
= 11594 11640
refl 11593
law 11642
subst 11641 7502 7266 11426 11643
subst 11596 11634 11597 11639 11644
subst 11596 11597 11592 11633 11645
subst 11595 11593 11592 11646 11643
+ 5490 13
+ 7769 7338
= 11649 1
+ 1 7266
+ 111 11651
+ 5 11299
+ 126 11653
= 11654 1
+ 111 7266
+ 1 11656
+ 126 11299
+ 5 11658
= 11659 8
+ 126 25
= 11661 11204
spec 10804 5 10805
spec 11662 277 11663
refl 11657
law 11665
subst 11660 11656 11591 11664 11666
spec 10804 1 10805
spec 5358 7266 11668
subst 11655 11657 11592 11667 11669
+ 277 13
+ 111 11671
+ 728 7338
+ 126 11673
= 11674 127
= 11673 1
+ 1 7502
+ 5 3995
= 11678 8
refl 11677
law 11680
subst 11679 7502 7266 11426 11681
spec 9860 5 11621
subst 11676 11677 11651 11682 11683
refl 11672
law 11685
subst 11675 11671 11651 11684 11686
+ 7769 1
+ 126 7510
= 11688 11689
= 10399 10801
all 11691
spec 23 111 1391
spec 11692 277 11693
spec 11690 13 11694
subst 11650 11672 11652 11687 11695
subst 11650 11652 11592 11670 11696
+ 5490 8
+ 7769 18
= 11699 11688
refl 11698
law 11701
subst 11700 8 13 10355 11702
+ 1 18
= 11587 11704
refl 11584
law 11706
subst 11705 1085 5490 11612 11707
subst 11590 11698 11648 11703 11708
subst 11590 11648 11592 11697 11709
subst 11590 11592 11593 11647 11710
subst 11589 112 17 11288 11711
subst 11588 7502 126 11279 11712
mp 11585 11586 11713
intro 11714
mp 11583 1391 11715
intro 11716
gen 11717
mp 115 1391 11718
intro 11719
dne 11720
mp 11578 1391 11721
intro 11722
gen 11723
mp 130 1391 11724
intro 11725
dne 11726
intro 11727
intro 11728
gen 11729
gen 11730
gen 11731
gen 11732
mp 144 11573 11733
intro 11734
= 5356 17
spec 7982 8 1391
+ 277 18
= 11738 1
= 11738 13
= 1 2023
refl 1400
law 11742
subst 11741 1400 111 1391 11743
subst 1896 111 1400 11744 2185
+ 1 7259
+ 2023 5
= 1 11747
= 11747 1
+ 4544 5
= 11750 1
+ 5 5368
spec 32 126 11197
+ 17 7502
= 11754 25
spec 5458 1 5459
refl 5357
law 11757
subst 11755 127 5368 11756 11758
+ 17 5456
= 7383 11760
spec 11207 126 11208
spec 11761 1 11762
subst 11751 5357 11752 11759 11763
subst 11751 11752 11746 11753 11764
= 11747 13
spec 5458 5 5459
refl 5378
law 11768
subst 11766 1400 7259 11767 11769
subst 11749 11228 11746 11765 11770
subst 11748 5378 11746 11771 11769
+ 126 13
+ 277 7338
= 11774 1
+ 5 2023
= 11776 8
refl 11640
law 11778
subst 11777 1400 7259 11767 11779
spec 9861 1 9862
spec 10803 5 11781
subst 11775 11640 11746 11780 11782
= 11738 5456
refl 5356
law 11785
subst 11784 8 13 10355 11786
subst 11739 11773 11746 11783 11787
subst 11739 11746 5378 11772 11788
subst 11740 1400 111 11745 11789
subst 11739 112 17 11288 11790
mp 11736 11737 11791
intro 11792
mp 7984 1391 11793
intro 11794
gen 11795
mp 115 1391 11796
intro 11797
dne 11798
mp 7425 1391 11799
intro 11800
gen 11801
mp 115 1391 11802
intro 11803
dne 11804
intro 11805
intro 11806
gen 11807
gen 11808
gen 11809
mp 125 11735 11810
intro 11811
= 7693 1
spec 105 0 1391
= 7176 1
subst 11815 5 1 1391 7696
mp 11813 11814 11816
intro 11817
intro 11818
gen 11819
gen 11820
mp 110 11812 11821
intro 11822
= 3529 192
spec 99 51 1391
= 1 6
subst 11826 192 338 9252 10978
subst 9240 338 192 11827 9236
mp 11824 11825 11828
intro 11829
gen 11830
mp 102 11823 11831
intro 11832
spec 94 1 1391
mp 3 11834 8226
intro 11835
gen 11836
mp 97 11833 11837
intro 11838
= 2341 1
spec 89 0 1391
mp 11840 11841 9244
intro 11842
gen 11843
mp 92 11839 11844
intro 11845
= 3535 0
spec 84 0 1391
mul0 1
law 11849
mp 11847 11848 11850
intro 11851
gen 11852
mp 87 11846 11853
intro 11854
* 618 5
= 11856 1
* 1 18
* 5 618
= 11859 1
+ 8143 64
+ 4655 11305
= 11862 1
+ 70 64
+ 147 11305
= 11865 7851
spec 66 1 1391
spec 65 5 11867
refl 11864
law 11869
subst 11866 64 59 11868 11870
+ 1 11305
= 11862 11872
spec 65 17 11867
refl 11861
law 11875
subst 11873 8143 70 11874 11876
subst 11863 11864 77 11871 11877
* 5 112
+ 4655 59
= 11879 11880
spec 74 1 1391
spec 73 17 11882
spec 11881 5 11883
subst 11860 11861 77 11878 11884
* 618 1
* 1 618
= 11886 11887
spec 66 18 1391
spec 11888 1 11889
subst 11857 11858 77 11885 11890
gen 11891
gen 11892
gen 11893
mp 81 11855 11894
intro 11895
* 17 11001
* 17 192
+ 69 11898
= 11897 11899
imp 72 11900
all 11901
* 5 2341
+ 59 6546
= 11903 11904
ind 72
* 17 7693
= 11907 1
= 69 1
+ 59 0
+ 69 0
= 11911 373
= 1 6550
refl 6546
law 11914
subst 11913 6546 0 6555 11915
refl 11910
law 11917
subst 11912 0 6546 11916 11918
= 1 11911
add0 59
law 11921
subst 11920 11910 59 11922 11918
subst 11909 11910 11904 11919 11923
= 11907 70
refl 11903
law 11926
subst 11925 2341 1 9244 11927
subst 11908 59 11904 11924 11928
mp 11905 11906 11929
* 111 11015
= 11931 1
* 17 9
s 18
* 111 11934
= 11935 1
+ 68 17
* 111 18
+ 11938 111
= 11939 1
+ 71 17
+ 475 147
+ 11942 111
= 11943 1
+ 70 17
+ 69 11945
+ 147 111
+ 475 11947
= 11948 476
* 111 6
= 1 11950
mulS 17 1
law 11952
refl 11898
law 11954
subst 11951 11898 11945 11953 11955
refl 11946
law 11957
subst 11949 11945 11898 11956 11958
+ 11942 1
+ 475 7851
= 11960 11961
+ 8271 1
+ 533 8
= 11963 11964
all 11965
spec 23 69 1391
spec 11966 70 11967
spec 11962 17 11968
subst 11944 11946 11899 11959 11969
= 11939 4190
refl 11937
law 11972
subst 11971 68 71 1391 11973
subst 11940 11941 11899 11970 11974
mulS 17 8
law 11976
subst 11936 11937 11899 11975 11977
= 11931 238
addS 5 1
law 11980
refl 11897
law 11982
subst 11979 11001 9 11981 11983
subst 11932 11933 11899 11978 11984
intro 11985
gen 11986
mp 11902 11930 11987
gen 11988
gen 11989
mp 75 11896 11990
intro 11991
* 5 192
* 192 5
= 11993 11994
imp 65 11995
all 11996
= 3535 48
ind 65
= 6546 1
= 1 675
refl 48
law 12002
subst 12001 48 0 7180 12003
subst 12000 0 48 12004 11850
mp 11998 11999 12005
* 17 6
= 12007 1
+ 59 5
+ 69 17
= 12010 1
+ 64 5
* 6 17
= 1 12013
spec 62 1 1391
spec 61 5 12015
refl 11994
law 12017
subst 12014 11994 12012 12016 12018
= 12010 42
refl 12009
law 12021
subst 12020 59 64 1391 12022
subst 12011 12012 11994 12019 12023
mulS 5 1
law 12025
subst 12008 12009 11994 12024 12026
intro 12027
gen 12028
mp 11997 12006 12029
gen 12030
mp 67 11992 12031
intro 12032
* 6 192
+ 11993 192
= 12034 12035
imp 61 12036
all 12037
+ 3535 0
= 9492 12039
ind 61
= 9496 1
= 1 6547
add0 3535
law 12044
refl 12039
law 12046
subst 12043 12039 3535 12045 12047
= 1 6546
refl 3535
law 12050
subst 12049 3535 0 11850 12051
subst 1895 3535 12039 12048 12052
subst 12042 0 12039 12053 9500
mp 12040 12041 12054
* 167 6
= 12056 1
+ 8433 167
= 12058 1
+ 60 6
+ 69 5
+ 12061 167
= 12062 1
+ 60 5
s 12064
+ 12061 17
s 12066
= 12067 1
+ 12009 1
s 12069
+ 12010 5
s 12071
= 12072 1
+ 12009 192
+ 12010 6
= 12075 11003
= 1 12007
refl 11993
law 12078
subst 12077 11993 12009 12026 12079
refl 12074
law 12081
subst 12076 12009 11993 12080 12082
= 1 12075
addS 12009 1
law 12085
subst 12084 12074 12070 12086 12082
subst 12073 12074 12035 12083 12087
= 12067 192
+ 12061 1
+ 373 5
= 12090 12091
+ 8224 1
+ 476 5
= 12093 12094
all 12095
spec 29 59 1391
spec 12096 1 12097
spec 12092 5 12098
refl 12065
law 12100
subst 12089 12064 12069 12099 12101
subst 12068 12070 12035 12088 12102
addS 60 5
law 12104
subst 12063 12065 12035 12103 12105
= 12058 11007
subst 12107 58 60 1391 9626
subst 12059 12060 12035 12106 12108
mulS 6 1
law 12110
subst 12057 9624 12035 12109 12111
intro 12112
gen 12113
mp 12038 12055 12114
gen 12115
mp 63 12033 12116
intro 12117
* 51 192
= 12119 192
imp 56 12120
all 12121
* 51 0
= 12123 0
ind 56
mul0 51
law 12126
mp 12124 12125 12127
* 51 6
= 12129 1
+ 55 51
+ 1006 51
= 12132 1
+ 55 0
s 12134
+ 1006 0
s 12136
= 12137 1
s 55
= 1007 192
refl 12139
law 12141
subst 12140 55 1 1391 12142
= 12137 192
add0 55
law 12145
refl 12135
law 12147
subst 12144 12134 55 12146 12148
subst 12138 12139 192 12143 12149
addS 55 0
law 12151
subst 12133 12135 192 12150 12152
mulS 51 1
law 12154
subst 12130 12131 192 12153 12155
intro 12156
gen 12157
mp 12122 12128 12158
mp 57 12118 12159
intro 12160
= 7950 1
+ 3535 1
+ 6546 5
= 12164 1
= 12164 13
refl 12163
law 12167
subst 12166 3535 0 11850 12168
subst 12165 2 1 8226 12169
mulS 1 0
law 12171
subst 12162 12163 1 12170 12172
gen 12173
mp 54 12161 12174
intro 12175
* 0 192
= 12177 0
imp 49 12178
all 12179
* 0 0
= 12181 0
ind 49
mul0 0
law 12184
mp 12182 12183 12185
* 0 6
= 12187 1
+ 48 0
+ 675 0
= 12190 1
add0 48
law 12192
subst 12191 48 0 1391 12193
mulS 0 1
law 12195
subst 12188 12189 0 12194 12196
intro 12197
gen 12198
mp 12180 12186 12199
mp 50 12176 12200
intro 12201
= 112 25
imp 12203 1871
= 127 8
imp 12205 6650
all 12206
spec 40 17 1391
spec 12207 5 12208
spec 12204 1 12209
= 645 1
spec 14 5 9235
subst 12211 13 8 12212 1391
subst 7600 42 8 12213 7291
mp 36 12210 12214
intro 12215
gen 12216
gen 12217
gen 12218
mp 47 12202 12219
intro 12220
+ 17 192
= 12222 11001
imp 12223 37
imp 38 12224
all 12225
= 7693 2341
imp 12227 103
ind 38
subst 11815 2341 1 9244 1391
subst 549 7693 1 12230 7699
intro 12231
mp 12228 12229 12232
= 11080 9
inj 25 8
law 12235
+ 111 6
= 12237 1
subst 12238 11001 9 11981 1391
= 1 12237
addS 17 1
law 12241
refl 12222
law 12243
subst 12240 12222 11080 12242 12244
subst 11083 12222 9 12239 12245
mp 12234 12236 12246
mp 36 1391 12247
intro 12248
intro 12249
gen 12250
mp 12226 12233 12251
gen 12252
gen 12253
mp 41 12221 12254
intro 12255
+ 111 18
= 12257 1
+ 618 5
= 12259 1
+ 7338 1
+ 17 112
= 635 12262
spec 11207 17 11208
spec 12263 1 12264
= 12259 13
refl 19
law 12267
subst 12266 18 7338 7348 12268
subst 12260 12261 31 12265 12269
= 1 12259
+ 618 1
+ 111 25
= 12272 12273
spec 5380 5 5381
spec 12274 1 12275
subst 12271 19 20 12276 12268
subst 12258 19 31 12270 12277
gen 12278
gen 12279
gen 12280
mp 35 12256 12281
intro 12282
+ 17 13
+ 134 17
= 1 12285
spec 5380 1 5381
spec 11206 5 12287
refl 26
law 12289
subst 12286 26 12284 12288 12290
= 12257 112
refl 20
law 12293
subst 12292 8 13 10355 12294
subst 12258 12284 26 12291 12295
subst 12260 20 26 12296 12276
gen 12297
gen 12298
gen 12299
mp 30 12283 12300
intro 12301
+ 18 192
+ 17 11001
= 12303 12304
imp 21 12305
all 12306
+ 8 0
+ 5 2341
= 12308 12309
ind 21
+ 18 0
= 12312 1
= 18 25
= 1 7693
refl 2341
law 12316
subst 12315 2341 1 9244 12317
subst 12314 1 2341 12318 7701
add0 8
law 12320
subst 12313 8 12309 12319 12321
mp 12310 12311 12322
+ 618 6
= 12324 1
s 19
s 12259
= 12327 1
s 20
s 12257
= 12330 1
+ 17 9
+ 111 11934
= 12333 112
= 1 11015
subst 12335 11001 9 11981 11057
refl 12332
law 12337
subst 12334 9 11001 12336 12338
= 1 12333
addS 17 8
law 12341
subst 12340 12332 12329 12342 12338
subst 12331 12332 12304 12339 12343
= 12327 192
refl 12326
law 12346
subst 12345 19 20 1391 12347
subst 12328 12329 12304 12344 12348
addS 18 1
law 12350
subst 12325 12326 12304 12349 12351
intro 12352
gen 12353
mp 12307 12323 12354
gen 12355
gen 12356
mp 24 12302 12357
intro 12358
+ 192 5
= 11001 12360
imp 14 12361
all 12362
= 2341 2
ind 14
= 1 4317
refl 2
law 12367
subst 12366 2 1 8226 12368
subst 11813 1 2 12369 9244
mp 12364 12365 12370
= 11934 1
s 13
+ 6 17
= 1 12374
spec 11 1 1391
spec 10 5 12376
refl 12360
law 12378
subst 12375 12360 12373 12377 12379
= 11934 192
refl 9
law 12382
subst 12381 8 13 1391 12383
subst 12372 12373 12360 12380 12384
subst 11016 9 12360 12385 11981
intro 12386
gen 12387
mp 12363 12371 12388
gen 12389
mp 16 12359 12390
intro 12391
+ 6 192
s 11001
= 12393 12394
imp 10 12395
all 12396
+ 192 0
= 12398 9241
ind 10
+ 6 0
= 12401 1
subst 10956 1 2341 12318 10978
add0 192
law 12404
subst 12402 192 9241 12403 12405
mp 12399 12400 12406
+ 167 6
= 12408 1
s 7
s 11017
= 12411 1
s 9
s 11934
= 12414 192
refl 12413
law 12416
subst 12415 9 11001 12336 12417
= 12411 192
refl 12410
law 12420
subst 12419 7 9 1391 12421
subst 12412 12413 12394 12418 12422
addS 6 1
law 12424
subst 12409 12410 12394 12423 12425
intro 12426
gen 12427
mp 12397 12407 12428
gen 12429
mp 12 12392 12430
intro 12431
+ 0 192
= 12433 192
imp 3 12434
all 12435
= 3748 0
ind 3
mp 12437 12438 3715
+ 0 6
= 12440 1
s 2
s 4317
= 12443 192
refl 12442
law 12445
subst 12444 2 1 1391 12446
addS 0 1
law 12448
subst 12441 12442 192 12447 12449
intro 12450
gen 12451
mp 12436 12439 12452
mp 4 12432 12453"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n5 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n4) → False)) → False) → ((((n4 * n5) + n11) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n4 = 0) → (n6 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n4) → False)) → False) → ((((n4 * n6) + n11) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n4 = 0) → (n7 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n4) → False)) → False) → ((((n4 * n7) + n11) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n11 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + n8) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n11 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n11 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((n5 = 0) → (n10 = ((Nat.succ 0) * n9))) → (((((n6 = 0) → (n10 = ((Nat.succ 0) * n8))) → ((((((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = 0) → ((n9 = 0) → (n10 = 0))))) → ((((((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = 0) → ((n9 = (Nat.succ 0)) → (n10 = (Nat.succ 0)))))) → ((((((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = (Nat.succ 0)) → ((n9 = 0) → (n10 = (Nat.succ 0)))))) → ((((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = (Nat.succ 0)) → ((n9 = (Nat.succ 0)) → (n10 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (((((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False) → (((((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n1 = (n3 + n3)) → False)) → False)) → ((((∀ n3 : Nat, ((n1 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False)) → False)) → False)) → (((((((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n1 = (n3 + n3)) → False)) → False)) → ((((∀ n3 : Nat, ((n1 = (n3 + n3)) → False)) → False) → ((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * (Nat.succ (Nat.succ 0)))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n4)))))))) → ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n4)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n4)) ∧ (((n4 * n5) + n11) = n0))))) → ((((n4 = 0) → (n6 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n4)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n4)) ∧ (((n4 * n6) + n11) = n1))))) → ((((n4 = 0) → (n7 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n4)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n4)) ∧ (((n4 * n7) + n11) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n5)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ (Nat.succ 0)))) → ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n11 : Nat, ((((Nat.succ (Nat.succ 0)) * n11) + n8) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ (Nat.succ 0)))) → ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n11 : Nat, ((((Nat.succ (Nat.succ 0)) * n11) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ (Nat.succ 0)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n11 : Nat, ((((Nat.succ (Nat.succ 0)) * n11) + n10) = n7))))) → (((n5 = 0) → (n10 = ((Nat.succ 0) * n9))) ∧ (((n6 = 0) → (n10 = ((Nat.succ 0) * n8))) ∧ ((((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = 0) → ((n9 = 0) → (n10 = 0))))) ∧ ((((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = 0) → ((n9 = (Nat.succ 0)) → (n10 = (Nat.succ 0)))))) ∧ ((((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = (Nat.succ 0)) → ((n9 = 0) → (n10 = (Nat.succ 0)))))) ∧ (((n5 = 0) → False) → (((n6 = 0) → False) → ((n8 = (Nat.succ 0)) → ((n9 = (Nat.succ 0)) → (n10 = 0))))))))))))))))))))))))) → (((∃ n3 : Nat, (n2 = (n3 + n3))) → (((∃ n3 : Nat, (n0 = (n3 + n3))) → (∃ n3 : Nat, (n1 = (n3 + n3)))) ∧ ((∃ n3 : Nat, (n1 = (n3 + n3))) → (∃ n3 : Nat, (n0 = (n3 + n3)))))) ∧ ((((∃ n3 : Nat, (n0 = (n3 + n3))) → (∃ n3 : Nat, (n1 = (n3 + n3)))) ∧ ((∃ n3 : Nat, (n1 = (n3 + n3))) → (∃ n3 : Nat, (n0 = (n3 + n3))))) → (∃ n3 : Nat, (n2 = (n3 + n3))))))))) :=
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
