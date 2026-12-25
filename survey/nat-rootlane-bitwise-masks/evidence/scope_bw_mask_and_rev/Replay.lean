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
v n9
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
v n7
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
v n12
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
v n10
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
= 13 0
= 5 0
imp 144 145
+ 1 3
= 147 32
imp 148 9
all 149
imp 150 9
= 31 39
imp 152 9
all 153
imp 154 9
* 32 13
+ 156 3
= 157 25
imp 158 9
imp 155 159
imp 160 9
imp 161 9
all 162
imp 163 9
imp 151 164
imp 165 9
imp 146 166
imp 167 9
= 2 0
= 3 5
imp 169 170
= 147 2
imp 172 9
all 173
imp 174 9
= 31 2
imp 176 9
all 177
imp 178 9
* 2 3
+ 180 5
= 181 13
imp 182 9
all 183
imp 184 9
imp 185 9
imp 179 186
imp 187 9
imp 175 188
imp 189 9
imp 171 190
imp 191 9
= 3 32
imp 192 193
imp 168 194
imp 143 195
all 196
all 197
all 198
s 25
+ 200 3
= 201 118
imp 202 9
all 203
imp 204 9
+ 123 25
= 13 206
imp 207 9
all 208
imp 209 9
imp 210 9
imp 205 211
imp 212 9
imp 213 9
imp 111 214
imp 215 9
imp 216 9
imp 22 217
imp 218 9
imp 219 9
all 220
imp 221 9
imp 222 9
all 223
imp 224 9
= 72 0
= 112 0
imp 226 227
= 147 75
imp 229 9
all 230
imp 231 9
v n8
= 31 233
imp 234 9
all 235
imp 236 9
* 75 72
+ 238 3
v n14
= 239 240
imp 241 9
imp 237 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 232 247
imp 248 9
imp 228 249
imp 250 9
= 39 0
imp 226 252
* 75 112
+ 254 3
= 255 104
imp 256 9
imp 237 257
imp 258 9
imp 259 9
all 260
imp 261 9
imp 232 262
imp 263 9
imp 253 264
imp 265 9
= 32 0
imp 226 267
* 75 39
+ 269 3
= 270 115
imp 271 9
imp 237 272
imp 273 9
imp 274 9
all 275
imp 276 9
imp 232 277
imp 278 9
imp 268 279
imp 280 9
= 13 112
imp 169 282
s 32
+ 284 3
= 285 2
imp 286 9
all 287
imp 288 9
+ 180 32
= 290 72
imp 291 9
all 292
imp 293 9
imp 294 9
imp 289 295
imp 296 9
imp 175 297
imp 298 9
imp 283 299
imp 300 9
= 5 39
imp 169 302
= 24 2
imp 304 9
all 305
imp 306 9
+ 180 13
= 308 112
imp 309 9
all 310
imp 311 9
imp 312 9
imp 307 313
imp 314 9
imp 175 315
imp 316 9
imp 303 317
imp 318 9
imp 169 193
= 181 39
imp 321 9
all 322
imp 323 9
imp 324 9
imp 179 325
imp 326 9
imp 175 327
imp 328 9
imp 320 329
imp 330 9
* 0 5
= 3 332
imp 227 333
* 0 13
= 3 335
imp 252 336
imp 227 9
imp 252 9
= 3 0
imp 145 340
imp 144 341
imp 339 342
imp 338 343
= 5 1
imp 345 340
imp 144 346
imp 339 347
imp 338 348
= 13 1
imp 350 341
imp 339 351
imp 338 352
= 3 1
imp 345 354
imp 350 355
imp 339 356
imp 338 357
imp 358 9
imp 353 359
imp 360 9
imp 361 9
imp 349 362
imp 363 9
imp 364 9
imp 344 365
imp 366 9
imp 367 9
imp 337 368
imp 369 9
imp 370 9
imp 334 371
imp 372 9
imp 331 373
imp 319 374
imp 301 375
imp 281 376
imp 266 377
imp 251 378
imp 225 379
all 380
all 381
all 382
all 383
all 384
all 385
all 386
all 387
= 239 104
imp 389 9
imp 237 390
imp 391 9
imp 392 9
all 393
imp 394 9
imp 232 395
imp 396 9
imp 228 397
imp 398 9
= 255 240
imp 400 9
imp 237 401
imp 402 9
imp 403 9
all 404
imp 405 9
imp 232 406
imp 407 9
imp 253 408
imp 409 9
v n11
= 270 411
imp 412 9
imp 237 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 232 418
imp 419 9
imp 268 420
imp 421 9
imp 422 376
imp 410 423
imp 399 424
imp 225 425
all 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
+ 5 3
= 435 1
imp 436 9
all 437
imp 438 9
* 3 32
= 13 440
imp 439 441
imp 434 442
imp 388 443
imp 199 444
imp 103 445
all 446
all 447
all 448
all 449
all 450
all 451"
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
= 750 359
+ 1478 1
= 2640 1419
imp 2641 89
all 2642
imp 2643 89
+ 1424 935
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2644 2650
imp 2651 89
imp 2652 89
imp 1413 2653
imp 2654 89
imp 2655 89
imp 466 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
= 750 0
imp 2665 1445
= 219 757
imp 2667 89
all 2668
imp 2669 89
= 7 902
imp 2671 89
all 2672
imp 2673 89
* 757 750
+ 2675 1
= 2676 1390
imp 2677 89
imp 2674 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2670 2683
imp 2684 89
imp 2666 2685
imp 2686 89
imp 2665 1446
* 757 359
+ 2689 1
= 2690 1469
imp 2691 89
imp 2674 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2670 2697
imp 2698 89
imp 2688 2699
imp 2700 89
imp 2665 1328
* 757 127
+ 2703 1
= 2704 1416
imp 2705 89
imp 2674 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2670 2711
imp 2712 89
imp 2702 2713
imp 2714 89
= 17 359
imp 1689 2716
= 380 450
imp 2718 89
all 2719
imp 2720 89
+ 1700 112
= 2722 750
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 1695 2729
imp 2730 89
imp 2717 2731
imp 2732 89
= 5 127
imp 1689 2734
= 169 450
imp 2736 89
all 2737
imp 2738 89
+ 1700 17
= 2740 359
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
imp 1695 2747
imp 2748 89
imp 2735 2749
imp 2750 89
imp 1689 311
= 1754 127
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 1753 2757
imp 2758 89
imp 1695 2759
imp 2760 89
imp 2752 2761
imp 2762 89
v n14
* 2764 5
= 1 2765
imp 1445 2766
* 1648 17
= 1 2768
imp 1446 2769
= 1 1639
imp 269 2771
imp 268 2772
imp 2545 2773
imp 2544 2774
= 5 51
= 1 2764
imp 2776 2777
imp 268 2778
imp 2545 2779
imp 2544 2780
= 1 1648
imp 269 2782
imp 2551 2783
imp 2545 2784
imp 2544 2785
= 1 1390
imp 2776 2787
imp 2551 2788
imp 2545 2789
imp 2544 2790
imp 2791 89
imp 2786 2792
imp 2793 89
imp 2794 89
imp 2781 2795
imp 2796 89
imp 2797 89
imp 2775 2798
imp 2799 89
imp 2800 89
imp 2770 2801
imp 2802 89
imp 2803 89
imp 2767 2804
imp 2805 89
imp 2763 2806
imp 2751 2807
imp 2733 2808
imp 2715 2809
imp 2701 2810
imp 2687 2811
imp 2664 2812
all 2813
all 2814
all 2815
all 2816
all 2817
all 2818
all 2819
all 2820
= 2676 1469
imp 2822 89
imp 2674 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2670 2828
imp 2829 89
imp 2666 2830
imp 2831 89
= 2690 1390
imp 2833 89
imp 2674 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2670 2839
imp 2840 89
imp 2688 2841
imp 2842 89
= 2704 935
imp 2844 89
imp 2674 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2670 2850
imp 2851 89
imp 2702 2852
imp 2853 89
imp 2854 2809
imp 2843 2855
imp 2832 2856
imp 2664 2857
all 2858
all 2859
all 2860
all 2861
all 2862
all 2863
all 2864
all 2865
imp 2866 104
imp 2821 2867
imp 2639 2868
all 2869
all 2870
all 2871
all 2872
all 2873
all 2874
all 2875
all 2876
imp 268 297
imp 2776 191
imp 268 2879
imp 2551 297
imp 2776 1131
imp 2551 2882
imp 2883 89
imp 2881 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2878 2890
imp 2891 89
imp 2892 331
imp 2776 2893
imp 1953 2894
all 2895
all 2896
all 2897
= 169 1416
imp 2899 89
all 2900
imp 2901 89
imp 2902 1410
all 2903
all 2904
* 1414 5
s 2906
= 1477 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 750
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 89
imp 2905 2921
imp 2922 89
imp 2923 89
imp 466 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
= 169 935
imp 2933 89
all 2934
imp 2935 89
imp 2936 1410
all 2937
all 2938
s 757
* 2940 5
s 2941
= 1589 2942
imp 2943 89
all 2944
imp 2945 89
* 1 2942
+ 2947 359
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2946 2953
imp 2954 89
imp 2955 89
imp 2939 2956
imp 2957 89
imp 2958 89
imp 466 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 359 127
imp 291 2464
imp 2968 2969
imp 2967 2970
imp 2932 2971
all 2972
all 2973
all 2974
all 2975
all 2976
all 2977
= 902 0
= 17 127
imp 1689 2980
= 2722 359
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2721 2986
imp 2987 89
imp 1695 2988
imp 2989 89
imp 2981 2990
imp 2991 89
imp 1689 1049
= 2740 127
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2739 2998
imp 2999 89
imp 1695 3000
imp 3001 89
imp 2993 3002
imp 3003 89
* 757 5
= 1 3005
imp 1446 3006
* 750 17
= 1 3008
imp 1328 3009
imp 1328 89
imp 269 2594
imp 268 3012
imp 3011 3013
imp 2545 3014
imp 2776 2599
imp 268 3016
imp 3011 3017
imp 2545 3018
imp 269 2604
imp 2551 3020
imp 3011 3021
imp 2545 3022
= 1 359
imp 2776 3024
imp 2551 3025
imp 3011 3026
imp 2545 3027
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 89
imp 3019 3032
imp 3033 89
imp 3034 89
imp 3015 3035
imp 3036 89
imp 3037 89
imp 3010 3038
imp 3039 89
imp 3040 89
imp 3007 3041
imp 3042 89
imp 3026 89
imp 3021 3044
imp 3045 89
imp 3046 89
imp 3017 3047
imp 3048 89
imp 3049 89
imp 3013 3050
imp 3051 89
imp 3043 3052
imp 3004 3053
imp 2992 3054
imp 2979 3055
all 3056
all 3057
all 3058
all 3059
all 3060
all 3061
all 3062
all 3063
all 3064
imp 2892 191
imp 269 3066
imp 1953 3067
all 3068
all 3069
all 3070
= 1589 112
imp 3072 89
all 3073
imp 3074 89
imp 3075 2475
imp 1616 3076
all 3077
all 3078
all 3079
all 3080
all 3081
imp 2023 186
imp 2218 3083
imp 430 3084
imp 2243 3085
all 3086
all 3087
all 3088
all 3089
all 3090
= 1477 359
imp 3092 89
all 3093
imp 3094 89
imp 291 2474
imp 3095 3096
imp 2967 3097
imp 2932 3098
all 3099
all 3100
all 3101
all 3102
all 3103
all 3104
= 1589 750
imp 3106 89
all 3107
imp 3108 89
imp 3109 3096
imp 2967 3110
imp 2932 3111
all 3112
all 3113
all 3114
all 3115
all 3116
all 3117
= 127 359
imp 3119 89
imp 3120 3096
imp 2967 3121
imp 2932 3122
all 3123
all 3124
all 3125
all 3126
all 3127
all 3128
v n16
= 169 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 1410
all 3135
all 3136
s 1648
+ 3138 1
s 2764
* 3140 5
s 3141
= 3139 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 1648
= 17 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
imp 3155 89
imp 3137 3156
imp 3157 89
imp 3158 89
imp 466 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
v n19
= 169 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 1410
all 3173
all 3174
v n17
s 3176
* 3177 5
s 3178
= 1589 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 359
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
imp 3192 89
imp 3175 3193
imp 3194 89
imp 3195 89
imp 466 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
= 280 3130
imp 3205 89
imp 278 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 274 3211
imp 3212 89
imp 270 3213
imp 3214 89
= 1 1469
imp 1765 3216
imp 3215 3217
imp 3204 3218
all 3219
all 3220
all 3221
v n21
= 2676 3223
imp 3224 89
imp 2674 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 2670 3230
imp 3231 89
imp 2666 3232
imp 3233 89
= 2690 3168
imp 3235 89
imp 2674 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 2670 3241
imp 3242 89
imp 2688 3243
imp 3244 89
v n18
= 2704 3246
imp 3247 89
imp 2674 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 2670 3253
imp 3254 89
imp 2702 3255
imp 3256 89
* 0 5
= 1 3258
imp 1445 3259
* 0 17
= 1 3261
imp 1446 3262
imp 2545 2878
imp 2544 3264
imp 2545 2880
imp 2544 3266
imp 2545 2881
imp 2544 3268
imp 2545 2883
imp 2544 3270
imp 3271 89
imp 3269 3272
imp 3273 89
imp 3274 89
imp 3267 3275
imp 3276 89
imp 3277 89
imp 3265 3278
imp 3279 89
imp 3280 89
imp 3263 3281
imp 3282 89
imp 3283 89
imp 3260 3284
imp 3285 89
imp 2763 3286
imp 2751 3287
imp 2733 3288
imp 3257 3289
imp 3245 3290
imp 3234 3291
imp 2664 3292
all 3293
all 3294
all 3295
all 3296
all 3297
all 3298
all 3299
all 3300
= 2676 1648
imp 3302 89
imp 2674 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 2670 3308
imp 3309 89
imp 2666 3310
imp 3311 89
= 757 1469
imp 3313 2594
imp 3313 89
imp 3315 191
imp 3316 89
imp 3314 3317
imp 3318 89
imp 2763 3319
imp 2751 3320
imp 2733 3321
imp 2715 3322
imp 2701 3323
imp 3312 3324
imp 2664 3325
imp 3301 3326
imp 3222 3327
imp 3167 3328
all 3329
all 3330
all 3331
all 3332
all 3333
all 3334
all 3335
all 3336
all 3337
all 3338
all 3339
all 3340
all 3341
imp 1765 311
imp 1838 3343
imp 1827 3344
all 3345
all 3346
all 3347
imp 2715 3289
imp 2701 3349
imp 3312 3350
imp 2664 3351
all 3352
all 3353
all 3354
all 3355
all 3356
all 3357
all 3358
all 3359
* 1 17
= 5 3361
imp 2128 3362
imp 3360 3363
imp 3348 3364
imp 1616 3365
all 3366
all 3367
all 3368
all 3369
all 3370
= 2676 2764
imp 3372 89
imp 2674 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 2670 3378
imp 3379 89
imp 2666 3380
imp 3381 89
imp 2843 3349
imp 3382 3383
imp 2664 3384
all 3385
all 3386
all 3387
all 3388
all 3389
all 3390
all 3391
all 3392
= 1589 1419
imp 3394 89
all 3395
imp 3396 89
+ 1424 359
= 17 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 3405 89
imp 1413 3406
imp 3407 89
imp 3408 89
imp 466 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 280 935
imp 3418 89
imp 278 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 274 3424
imp 3425 89
imp 270 3426
imp 3427 89
imp 3428 3343
imp 3417 3429
all 3430
all 3431
all 3432
= 1477 2942
imp 3434 89
all 3435
imp 3436 89
+ 2947 750
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 2939 3446
imp 3447 89
imp 3448 89
imp 466 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
+ 2940 1
= 3458 2907
imp 3459 89
all 3460
imp 3461 89
+ 2912 757
= 17 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3462 3468
imp 3469 89
imp 3470 89
imp 2905 3471
imp 3472 89
imp 3473 89
imp 466 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
= 169 1648
imp 3483 89
all 3484
imp 3485 89
imp 3486 1410
all 3487
all 3488
s 1469
* 3490 5
s 3491
= 1589 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 359
= 17 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3505 89
imp 3489 3506
imp 3507 89
imp 3508 89
imp 466 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
= 280 1416
imp 3518 89
imp 278 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 274 3524
imp 3525 89
imp 270 3526
imp 3527 89
imp 3528 3343
imp 3517 3529
all 3530
all 3531
all 3532
= 2676 1639
imp 3534 89
imp 2674 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 2670 3540
imp 3541 89
imp 2666 3542
imp 3543 89
= 2690 1648
imp 3545 89
imp 2674 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 2670 3551
imp 3552 89
imp 2688 3553
imp 3554 89
= 2704 1469
imp 3556 89
imp 2674 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 2670 3562
imp 3563 89
imp 2702 3564
imp 3565 89
imp 3566 3289
imp 3555 3567
imp 3544 3568
imp 2664 3569
all 3570
all 3571
all 3572
all 3573
all 3574
all 3575
all 3576
all 3577
* 1 127
= 17 3579
imp 2128 3580
imp 3578 3581
imp 3533 3582
imp 3482 3583
= 169 2764
imp 3585 89
all 3586
imp 3587 89
imp 3588 1410
all 3589
all 3590
s 1390
* 3592 5
s 3593
= 1589 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 359
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 89
imp 3591 3608
imp 3609 89
imp 3610 89
imp 466 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
= 280 1469
imp 3620 89
imp 278 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 274 3626
imp 3627 89
imp 270 3628
imp 3629 89
imp 3630 3343
imp 3619 3631
all 3632
all 3633
all 3634
= 2676 3130
imp 3636 89
imp 2674 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 2670 3642
imp 3643 89
imp 2666 3644
imp 3645 89
= 2690 2764
imp 3647 89
imp 2674 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 2670 3653
imp 3654 89
imp 2688 3655
imp 3656 89
imp 3657 3349
imp 3646 3658
imp 2664 3659
all 3660
all 3661
all 3662
all 3663
all 3664
all 3665
all 3666
all 3667
* 1 359
= 5 3669
imp 2128 3670
imp 3668 3671
imp 3635 3672
imp 1803 3673
all 3674
= 169 1639
imp 3676 89
all 3677
imp 3678 89
imp 3679 1410
all 3680
all 3681
* 3138 5
s 3683
= 1589 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 359
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
imp 3697 89
imp 3682 3698
imp 3699 89
imp 3700 89
imp 466 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 1747 3343
imp 3709 3710
all 3711
all 3712
all 3713
= 2676 3176
imp 3715 89
imp 2674 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 2670 3721
imp 3722 89
imp 2666 3723
imp 3724 89
imp 3725 3350
imp 2664 3726
all 3727
all 3728
all 3729
all 3730
all 3731
all 3732
all 3733
all 3734
imp 3735 3363
imp 3714 3736
imp 3417 3737
all 3738
all 3739
= 280 1648
imp 3741 89
imp 278 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 274 3747
imp 3748 89
imp 270 3749
imp 3750 89
imp 3751 3343
imp 1827 3752
all 3753
all 3754
all 3755
= 2676 3246
imp 3757 89
imp 2674 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 2670 3763
imp 3764 89
imp 2666 3765
imp 3766 89
imp 3767 3350
imp 2664 3768
all 3769
all 3770
all 3771
all 3772
all 3773
all 3774
all 3775
all 3776
imp 3777 3363
imp 3756 3778
imp 1616 3779
all 3780
all 3781
all 3782
hyp
spec 3370 359 3784
spec 3783 127 3785
spec 3740 112 3786
spec 3675 5 3787
spec 3584 1 3788
mp 3457 3789 3784
mp 3433 3790 3784
mp 3393 3791 3784
mp 2128 3792 3784
imp 3657 3567
imp 2687 3794
imp 2664 3795
all 3796
all 3797
all 3798
all 3799
all 3800
all 3801
all 3802
all 3803
= 2690 1639
imp 3805 89
imp 2674 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 2670 3811
imp 3812 89
imp 2688 3813
imp 3814 89
= 2704 1390
imp 3816 89
imp 2674 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 2670 3822
imp 3823 89
imp 2702 3824
imp 3825 89
imp 3826 3289
imp 3815 3827
imp 3312 3828
imp 2664 3829
all 3830
all 3831
all 3832
all 3833
all 3834
all 3835
all 3836
all 3837
imp 2854 3289
imp 3555 3839
imp 3544 3840
imp 2664 3841
all 3842
all 3843
all 3844
all 3845
all 3846
all 3847
all 3848
all 3849
imp 3850 1766
imp 3838 3851
imp 1900 3852
= 2690 3130
imp 3854 89
imp 2674 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 2670 3860
imp 3861 89
imp 2688 3862
imp 3863 89
imp 3864 3349
imp 3382 3865
imp 2664 3866
all 3867
all 3868
all 3869
all 3870
all 3871
all 3872
all 3873
all 3874
imp 3657 3839
imp 3646 3876
imp 2664 3877
all 3878
all 3879
all 3880
all 3881
all 3882
all 3883
all 3884
all 3885
imp 3886 104
imp 3875 3887
imp 1900 3888
all 3889
imp 3544 3350
imp 2664 3891
all 3892
all 3893
all 3894
all 3895
all 3896
all 3897
all 3898
all 3899
imp 3815 3839
imp 2832 3901
imp 2664 3902
all 3903
all 3904
all 3905
all 3906
all 3907
all 3908
all 3909
all 3910
imp 3911 104
imp 3900 3912
imp 1900 3913
all 3914
all 3915
imp 2687 3350
imp 2664 3917
all 3918
all 3919
all 3920
all 3921
all 3922
all 3923
all 3924
all 3925
imp 2843 3839
imp 2832 3927
imp 2664 3928
all 3929
all 3930
all 3931
all 3932
all 3933
all 3934
all 3935
all 3936
imp 3937 104
imp 3926 3938
imp 1900 3939
all 3940
all 3941
all 3942
imp 3269 2792
imp 3944 89
imp 3945 89
imp 3267 3946
imp 3947 89
imp 3948 89
imp 3265 3949
imp 3950 89
imp 3951 89
imp 3263 3952
imp 3953 89
imp 3954 89
imp 3260 3955
imp 3956 89
imp 2763 3957
imp 2751 3958
imp 2733 3959
imp 2715 3960
imp 2701 3961
imp 2687 3962
imp 2664 3963
all 3964
all 3965
all 3966
all 3967
all 3968
all 3969
all 3970
all 3971
imp 2854 3960
imp 2843 3973
imp 2832 3974
imp 2664 3975
all 3976
all 3977
all 3978
all 3979
all 3980
all 3981
all 3982
all 3983
imp 3984 104
imp 3972 3985
imp 1900 3986
all 3987
all 3988
all 3989
all 3990
= 0 359
imp 3267 2795
imp 3993 89
imp 3994 89
imp 3265 3995
imp 3996 89
imp 3997 89
imp 2770 3998
imp 3999 89
imp 4000 89
imp 3260 4001
imp 4002 89
imp 2763 4003
imp 2751 4004
imp 2733 4005
imp 2715 4006
imp 2701 4007
imp 2687 4008
imp 2664 4009
all 4010
all 4011
all 4012
all 4013
all 4014
all 4015
all 4016
all 4017
imp 2854 4006
imp 2843 4019
imp 2832 4020
imp 2664 4021
all 4022
all 4023
all 4024
all 4025
all 4026
all 4027
all 4028
all 4029
imp 4030 104
imp 4018 4031
imp 3992 4032
all 4033
all 4034
all 4035
all 4036
all 4037
imp 3265 2798
imp 4039 89
imp 4040 89
imp 2770 4041
imp 4042 89
imp 4043 89
imp 2767 4044
imp 4045 89
imp 2763 4046
imp 2751 4047
imp 2733 4048
imp 2715 4049
imp 2701 4050
imp 2687 4051
imp 2664 4052
all 4053
all 4054
all 4055
all 4056
all 4057
all 4058
all 4059
all 4060
imp 2854 4049
imp 2843 4062
imp 2832 4063
imp 2664 4064
all 4065
all 4066
all 4067
all 4068
all 4069
all 4070
all 4071
all 4072
imp 4073 104
imp 4061 4074
imp 2639 4075
all 4076
all 4077
all 4078
all 4079
all 4080
all 4081
spec 2876 0 3784
spec 4082 0 4083
spec 4038 0 4084
spec 3991 51 4085
spec 3943 112 4086
spec 3916 359 4087
spec 3890 17 4088
spec 3853 5 4089
refl 0
law 4091
mp 1900 4090 4092
mp 3804 4093 3784
mp 3393 4094 3784
subst 1766 5 1209 3793 4095
intro 4096
intro 4097
intro 4098
intro 4099
intro 4100
gen 4101
gen 4102
gen 4103
gen 4104
gen 4105
gen 4106
intro 4107
= 112 1209
refl 1
law 4110
subst 1748 1 51 3784 4111
* 51 112
= 1 4113
* 51 17
spec 56 17 3784
refl 4115
law 4117
subst 4114 4115 17 4116 4118
subst 4109 51 1 4112 4119
imp 3528 1767
imp 1827 4121
imp 1712 4122
imp 1468 4123
imp 1803 4124
all 4125
all 4126
all 4127
all 4128
all 4129
all 4130
all 4131
= 1457 1416
imp 4133 89
imp 1455 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 1451 4139
imp 4140 89
imp 1447 4141
imp 4142 89
imp 4143 1841
imp 1803 4144
all 4145
all 4146
all 4147
all 4148
all 4149
all 4150
all 4151
imp 4152 402
spec 2535 5 3784
spec 4153 17 4154
imp 1445 269
+ 3008 1
= 4157 1416
imp 4158 89
imp 1455 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 1451 4164
imp 4165 89
imp 4156 4166
imp 4167 89
imp 2665 191
+ 3005 1
= 4170 1648
imp 4171 89
imp 2674 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 2670 4177
imp 4178 89
imp 4169 4179
imp 4180 89
imp 4181 89
all 4182
= 254 2764
imp 4184 89
imp 253 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 301 4190
imp 4191 89
imp 297 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
spec 309 1469 3784
spec 4197 359 4198
= 127 5
imp 1765 89
all 4201
spec 352 1 3784
spec 351 450 4203
= 359 17
= 902 1390
imp 4206 89
= 750 1
= 17 112
imp 1689 4209
= 2722 127
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 2721 4215
imp 4216 89
imp 1695 4217
imp 4218 89
imp 4210 4219
imp 4220 89
= 757 0
imp 4222 1328
= 219 902
imp 4224 89
all 4225
imp 4226 89
= 7 935
imp 4228 89
all 4229
imp 4230 89
* 902 127
+ 4232 1
= 4233 1390
imp 4234 89
imp 4231 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4227 4240
imp 4241 89
imp 4223 4242
imp 4243 89
+ 1417 1
= 4245 3492
imp 4246 89
all 4247
imp 4248 89
+ 3497 1416
= 17 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4249 4255
imp 4256 89
imp 4257 89
imp 3489 4258
imp 4259 89
imp 4260 89
imp 466 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
= 169 3176
imp 4270 89
all 4271
imp 4272 89
imp 4273 1410
all 4274
all 4275
+ 3140 1
s 1639
* 4278 5
s 4279
= 4277 4280
imp 4281 89
all 4282
imp 4283 89
* 1 4280
+ 4285 2764
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4284 4291
imp 4292 89
imp 4293 89
imp 4276 4294
imp 4295 89
imp 4296 89
imp 466 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
= 169 3246
imp 4306 89
all 4307
imp 4308 89
imp 4309 1410
all 4310
all 4311
+ 4278 1
s 3130
* 4314 5
s 4315
= 4313 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 1639
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4329 89
imp 4312 4330
imp 4331 89
imp 4332 89
imp 466 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
+ 3490 1
= 4342 3594
imp 4343 89
all 4344
imp 4345 89
+ 3599 1469
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
imp 4354 89
imp 3591 4355
imp 4356 89
imp 4357 89
imp 466 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
= 935 1648
imp 4367 89
imp 2979 1446
= 219 935
imp 4370 89
all 4371
imp 4372 89
= 7 1416
imp 4374 89
all 4375
imp 4376 89
* 935 359
+ 4378 1
= 4379 1648
imp 4380 89
imp 4377 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4373 4386
imp 4387 89
imp 4369 4388
imp 4389 89
= 1 127
imp 1689 4391
= 1754 359
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 1753 4397
imp 4398 89
imp 1695 4399
imp 4400 89
imp 4392 4401
imp 4402 89
imp 4403 191
imp 4390 4404
imp 4368 4405
imp 4366 4406
imp 4341 4407
+ 4314 1
= 4409 3179
imp 4410 89
all 4411
imp 4412 89
+ 3184 3130
= 17 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 4421 89
imp 3175 4422
imp 4423 89
imp 4424 89
imp 466 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
+ 3592 1
= 4434 3684
imp 4435 89
all 4436
imp 4437 89
+ 3689 1390
= 17 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4438 4444
imp 4445 89
imp 4446 89
imp 3682 4447
imp 4448 89
imp 4449 89
imp 466 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
= 1416 2764
imp 4459 89
= 935 0
imp 4461 269
= 219 1416
imp 4463 89
all 4464
imp 4465 89
= 7 1469
imp 4467 89
all 4468
imp 4469 89
* 1416 17
+ 4471 1
= 4472 2764
imp 4473 89
imp 4470 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4466 4479
imp 4480 89
imp 4462 4481
imp 4482 89
imp 4483 2474
imp 4460 4484
imp 4458 4485
imp 4433 4486
all 4487
v n20
= 169 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 1410
all 4494
all 4495
+ 3177 1
s 3246
* 4498 5
s 4499
= 4497 4500
imp 4501 89
all 4502
imp 4503 89
* 1 4500
+ 4505 3176
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
imp 4513 89
imp 4496 4514
imp 4515 89
imp 4516 89
imp 466 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
= 1589 3142
imp 4526 89
all 4527
imp 4528 89
+ 3147 359
= 17 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 89
imp 3137 4538
imp 4539 89
imp 4540 89
imp 466 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
= 1469 1639
imp 4550 89
= 280 1639
imp 4552 89
imp 278 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 274 4558
imp 4559 89
imp 270 4560
imp 4561 89
imp 4562 2474
imp 4551 4563
imp 4549 4564
imp 4525 4565
all 4566
all 4567
= 169 3223
imp 4569 89
all 4570
imp 4571 89
imp 4572 1410
all 4573
all 4574
s 3168
* 4576 5
s 4577
= 1477 4578
imp 4579 89
all 4580
imp 4581 89
* 1 4578
+ 4583 750
= 17 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4582 4589
imp 4590 89
imp 4591 89
imp 4575 4592
imp 4593 89
imp 4594 89
imp 466 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
= 1589 4280
imp 4604 89
all 4605
imp 4606 89
+ 4285 359
= 17 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4607 4613
imp 4614 89
imp 4615 89
imp 4276 4616
imp 4617 89
imp 4618 89
imp 466 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
= 1390 3130
imp 4628 89
imp 4629 3096
imp 4627 4630
imp 4603 4631
all 4632
all 4633
all 4634
v n22
= 169 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 1410
all 4641
all 4642
s 4489
* 4644 5
s 4645
= 1477 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 750
= 17 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 4659 89
imp 4643 4660
imp 4661 89
imp 4662 89
imp 466 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
= 127 3176
imp 4672 89
imp 4673 3096
imp 2967 4674
imp 4671 4675
all 4676
all 4677
all 4678
all 4679
spec 3128 1390 3784
spec 4680 902 4681
spec 4635 1469 4682
spec 4568 757 4683
spec 4488 112 4684
spec 4408 17 4685
mp 4305 4686 3784
mp 4269 4687 3784
mp 4207 4688 3784
mp 4244 4689 3784
mp 4221 4690 3784
refl 17
law 4692
subst 311 17 0 4691 4693
= 359 935
imp 4206 4695
imp 4207 1445
imp 4697 89
imp 4696 4698
= 359 750
imp 1689 4700
= 1477 450
imp 4702 89
all 4703
imp 4704 89
+ 1700 750
= 4706 757
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 1695 4713
imp 4714 89
imp 4701 4715
imp 4716 89
imp 4222 2665
* 902 757
+ 4719 1
= 4720 1469
imp 4721 89
imp 4231 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4227 4727
imp 4728 89
imp 4718 4729
imp 4730 89
imp 4222 269
+ 2538 1
= 4733 2764
imp 4734 89
imp 4231 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4227 4740
imp 4741 89
imp 4732 4742
imp 4743 89
= 2676 4636
imp 4745 89
imp 2674 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 2670 4751
imp 4752 89
imp 2666 4753
imp 4754 89
= 2690 4489
imp 4756 89
imp 2674 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 2670 4762
imp 4763 89
imp 2688 4764
imp 4765 89
= 2704 3168
imp 4767 89
imp 2674 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 2670 4773
imp 4774 89
imp 2702 4775
imp 4776 89
imp 4777 3289
imp 4766 4778
imp 4755 4779
imp 2664 4780
all 4781
all 4782
all 4783
all 4784
all 4785
all 4786
all 4787
all 4788
= 1589 4500
imp 4790 89
all 4791
imp 4792 89
+ 4505 359
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 4496 4802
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
= 280 3176
imp 4814 89
imp 278 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 274 4820
imp 4821 89
imp 270 4822
imp 4823 89
imp 1765 2787
imp 4824 4825
imp 4813 4826
all 4827
all 4828
all 4829
= 1589 4578
imp 4831 89
all 4832
imp 4833 89
+ 4583 359
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4842 89
imp 4575 4843
imp 4844 89
imp 4845 89
imp 466 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
= 280 3246
imp 4855 89
imp 278 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 274 4861
imp 4862 89
imp 270 4863
imp 4864 89
imp 1765 2782
imp 4865 4866
imp 4854 4867
all 4868
all 4869
all 4870
v n23
= 2676 4872
imp 4873 89
imp 2674 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 2670 4879
imp 4880 89
imp 2666 4881
imp 4882 89
= 2690 3223
imp 4884 89
imp 2674 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 2670 4890
imp 4891 89
imp 2688 4892
imp 4893 89
= 2704 4489
imp 4895 89
imp 2674 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 2670 4901
imp 4902 89
imp 2702 4903
imp 4904 89
imp 4905 3289
imp 4894 4906
imp 4883 4907
imp 2664 4908
all 4909
all 4910
all 4911
all 4912
all 4913
all 4914
all 4915
all 4916
imp 2979 268
* 935 112
+ 4919 1
= 4920 1639
imp 4921 89
imp 4377 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4373 4927
imp 4928 89
imp 4918 4929
imp 4930 89
imp 2979 4222
* 935 902
+ 4933 1
= 4934 1390
imp 4935 89
imp 4377 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4373 4941
imp 4942 89
imp 4932 4943
imp 4944 89
= 5 17
imp 1689 4946
= 2740 112
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 2739 4952
imp 4953 89
imp 1695 4954
imp 4955 89
imp 4947 4956
imp 4957 89
imp 1689 2599
= 1754 902
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 1753 4964
imp 4965 89
imp 1695 4966
imp 4967 89
imp 4959 4968
imp 4969 89
= 1 1416
imp 4367 4971
imp 4368 191
imp 4973 89
imp 4972 4974
imp 4975 89
imp 4970 4976
imp 1712 4977
imp 4958 4978
imp 4945 4979
imp 4390 4980
imp 4931 4981
imp 4366 4982
imp 4917 4983
imp 4871 4984
imp 4341 4985
= 1589 4646
imp 4987 89
all 4988
imp 4989 89
+ 4651 359
= 17 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 89
imp 4643 4999
imp 5000 89
imp 5001 89
imp 466 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
= 280 3168
imp 5011 89
imp 278 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 274 5017
imp 5018 89
imp 270 5019
imp 5020 89
imp 1765 2777
imp 5021 5022
imp 5010 5023
all 5024
all 5025
all 5026
v n24
= 2676 5028
imp 5029 89
imp 2674 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 2670 5035
imp 5036 89
imp 2666 5037
imp 5038 89
= 2690 4636
imp 5040 89
imp 2674 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 2670 5046
imp 5047 89
imp 2688 5048
imp 5049 89
= 2704 3223
imp 5051 89
imp 2674 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 2670 5057
imp 5058 89
imp 2702 5059
imp 5060 89
imp 5061 3289
imp 5050 5062
imp 5039 5063
imp 2664 5064
all 5065
all 5066
all 5067
all 5068
all 5069
all 5070
all 5071
all 5072
imp 4461 1328
* 1416 127
+ 5075 1
= 5076 3130
imp 5077 89
imp 4470 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 4466 5083
imp 5084 89
imp 5074 5085
imp 5086 89
imp 4461 1445
* 1416 750
+ 5089 1
= 5090 2764
imp 5091 89
imp 4470 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 4466 5097
imp 5098 89
imp 5088 5099
imp 5100 89
imp 4461 2979
* 1416 935
+ 5103 1
= 5104 1648
imp 5105 89
imp 4470 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 4466 5111
imp 5112 89
imp 5102 5113
imp 5114 89
= 5 359
imp 1689 5116
= 2740 750
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 2739 5122
imp 5123 89
imp 1695 5124
imp 5125 89
imp 5117 5126
imp 5127 89
imp 1689 2594
= 1754 935
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 1753 5134
imp 5135 89
imp 1695 5136
imp 5137 89
imp 5129 5138
imp 5139 89
imp 4459 3216
imp 4460 191
imp 5142 89
imp 5141 5143
imp 5144 89
imp 5140 5145
imp 5128 5146
imp 4221 5147
imp 5115 5148
imp 5101 5149
imp 5087 5150
imp 4458 5151
imp 5073 5152
imp 5027 5153
imp 4433 5154
all 5155
= 169 4872
imp 5157 89
all 5158
imp 5159 89
imp 5160 1410
all 5161
all 5162
s 3223
* 5164 5
s 5165
= 1589 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 359
= 17 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
imp 5179 89
imp 5163 5180
imp 5181 89
imp 5182 89
imp 466 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
= 280 4489
imp 5192 89
imp 278 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 274 5198
imp 5199 89
imp 270 5200
imp 5201 89
imp 1765 2771
imp 5202 5203
imp 5191 5204
all 5205
all 5206
all 5207
v n25
= 2676 5209
imp 5210 89
imp 2674 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 2670 5216
imp 5217 89
imp 2666 5218
imp 5219 89
= 2690 4872
imp 5221 89
imp 2674 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 2670 5227
imp 5228 89
imp 2688 5229
imp 5230 89
= 2704 4636
imp 5232 89
imp 2674 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 2670 5238
imp 5239 89
imp 2702 5240
imp 5241 89
imp 5242 3289
imp 5231 5243
imp 5220 5244
imp 2664 5245
all 5246
all 5247
all 5248
all 5249
all 5250
all 5251
all 5252
all 5253
= 1416 0
imp 5255 1446
= 219 1469
imp 5257 89
all 5258
imp 5259 89
= 7 1390
imp 5261 89
all 5262
imp 5263 89
* 1469 359
+ 5265 1
= 5266 3176
imp 5267 89
imp 5264 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5260 5273
imp 5274 89
imp 5256 5275
imp 5276 89
imp 5255 2665
* 1469 757
+ 5279 1
= 5280 1639
imp 5281 89
imp 5264 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5260 5287
imp 5288 89
imp 5278 5289
imp 5290 89
imp 5255 4461
* 1469 1416
+ 5293 1
= 5294 2764
imp 5295 89
imp 5264 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5260 5301
imp 5302 89
imp 5292 5303
imp 5304 89
imp 1689 2563
= 2740 757
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 2739 5311
imp 5312 89
imp 1695 5313
imp 5314 89
imp 5306 5315
imp 5316 89
imp 1689 2589
= 1754 1416
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 1753 5323
imp 5324 89
imp 1695 5325
imp 5326 89
imp 5318 5327
imp 5328 89
imp 4550 2787
imp 4551 191
imp 5331 89
imp 5330 5332
imp 5333 89
imp 5329 5334
imp 5317 5335
imp 2992 5336
imp 5305 5337
imp 5291 5338
imp 5277 5339
imp 3167 5340
imp 5254 5341
imp 5208 5342
imp 4525 5343
all 5344
all 5345
+ 4498 1
= 5347 4578
imp 5348 89
all 5349
imp 5350 89
+ 4583 3246
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 5359 89
imp 4575 5360
imp 5361 89
imp 5362 89
imp 466 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
= 169 5028
imp 5372 89
all 5373
imp 5374 89
imp 5375 1410
all 5376
all 5377
s 4636
* 5379 5
s 5380
= 1589 5381
imp 5382 89
all 5383
imp 5384 89
* 1 5381
+ 5386 359
= 17 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5385 5392
imp 5393 89
imp 5394 89
imp 5378 5395
imp 5396 89
imp 5397 89
imp 466 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
= 280 3223
imp 5407 89
imp 278 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 274 5413
imp 5414 89
imp 270 5415
imp 5416 89
= 1 3130
imp 1765 5418
imp 5417 5419
imp 5406 5420
all 5421
all 5422
all 5423
v n26
= 2676 5425
imp 5426 89
imp 2674 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 2670 5432
imp 5433 89
imp 2666 5434
imp 5435 89
= 2690 5028
imp 5437 89
imp 2674 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 2670 5443
imp 5444 89
imp 2688 5445
imp 5446 89
= 2704 4872
imp 5448 89
imp 2674 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 2670 5454
imp 5455 89
imp 2702 5456
imp 5457 89
imp 5458 3289
imp 5447 5459
imp 5436 5460
imp 2664 5461
all 5462
all 5463
all 5464
all 5465
all 5466
all 5467
all 5468
all 5469
= 1469 0
imp 5471 1445
= 219 1390
imp 5473 89
all 5474
imp 5475 89
= 7 1648
imp 5477 89
all 5478
imp 5479 89
* 1390 750
+ 5481 1
= 5482 3246
imp 5483 89
imp 5480 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5476 5489
imp 5490 89
imp 5472 5491
imp 5492 89
imp 5471 4222
* 1390 902
+ 5495 1
= 5496 3130
imp 5497 89
imp 5480 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5476 5503
imp 5504 89
imp 5494 5505
imp 5506 89
imp 5471 1328
* 1390 127
+ 5509 1
= 5510 1639
imp 5511 89
imp 5480 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5476 5517
imp 5518 89
imp 5508 5519
imp 5520 89
imp 1689 2558
= 2740 902
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 2739 5527
imp 5528 89
imp 1695 5529
imp 5530 89
imp 5522 5531
imp 5532 89
imp 4628 2782
imp 4629 191
imp 5535 89
imp 5534 5536
imp 5537 89
imp 2763 5538
imp 5533 5539
imp 2733 5540
imp 5521 5541
imp 5507 5542
imp 5493 5543
imp 4305 5544
imp 5470 5545
imp 5424 5546
imp 5371 5547
all 5548
all 5549
all 5550
+ 4576 1
= 5552 4646
imp 5553 89
all 5554
imp 5555 89
+ 4651 3168
= 17 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5556 5562
imp 5563 89
imp 5564 89
imp 4643 5565
imp 5566 89
imp 5567 89
imp 466 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
= 169 5209
imp 5577 89
all 5578
imp 5579 89
imp 5580 1410
all 5581
all 5582
s 4872
* 5584 5
s 5585
= 1589 5586
imp 5587 89
all 5588
imp 5589 89
* 1 5586
+ 5591 359
= 17 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5590 5597
imp 5598 89
imp 5599 89
imp 5583 5600
imp 5601 89
imp 5602 89
imp 466 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
= 280 4636
imp 5612 89
imp 278 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 274 5618
imp 5619 89
imp 270 5620
imp 5621 89
= 1 3176
imp 1765 5623
imp 5622 5624
imp 5611 5625
all 5626
all 5627
all 5628
v n27
= 2676 5630
imp 5631 89
imp 2674 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 2670 5637
imp 5638 89
imp 2666 5639
imp 5640 89
= 2690 5209
imp 5642 89
imp 2674 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 2670 5648
imp 5649 89
imp 2688 5650
imp 5651 89
= 2704 5028
imp 5653 89
imp 2674 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 2670 5659
imp 5660 89
imp 2702 5661
imp 5662 89
imp 5663 3289
imp 5652 5664
imp 5641 5665
imp 2664 5666
all 5667
all 5668
all 5669
all 5670
all 5671
all 5672
all 5673
all 5674
= 1390 0
imp 5676 2665
= 219 1648
imp 5678 89
all 5679
imp 5680 89
= 7 2764
imp 5682 89
all 5683
imp 5684 89
* 1648 757
+ 5686 1
= 5687 3168
imp 5688 89
imp 5685 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5681 5694
imp 5695 89
imp 5677 5696
imp 5697 89
imp 5676 1446
* 1648 359
+ 5700 1
= 5701 3176
imp 5702 89
imp 5685 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5681 5708
imp 5709 89
imp 5699 5710
imp 5711 89
imp 5676 1328
* 1648 127
+ 5714 1
= 5715 3130
imp 5716 89
imp 5685 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5681 5722
imp 5723 89
imp 5713 5724
imp 5725 89
= 17 750
imp 1689 5727
= 2722 757
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 2721 5733
imp 5734 89
imp 1695 5735
imp 5736 89
imp 5728 5737
imp 5738 89
= 1648 3176
imp 5740 2777
imp 5740 89
imp 5742 191
imp 5743 89
imp 5741 5744
imp 5745 89
imp 2763 5746
imp 2751 5747
imp 5739 5748
imp 5726 5749
imp 5712 5750
imp 5698 5751
imp 4341 5752
imp 5675 5753
imp 5629 5754
imp 5576 5755
all 5756
all 5757
all 5758
all 5759
+ 4644 1
= 5761 5166
imp 5762 89
all 5763
imp 5764 89
+ 5171 4489
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 5163 5774
imp 5775 89
imp 5776 89
imp 466 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
= 169 5425
imp 5786 89
all 5787
imp 5788 89
imp 5789 1410
all 5790
all 5791
s 5028
* 5793 5
s 5794
= 1589 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 359
= 17 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
imp 5808 89
imp 5792 5809
imp 5810 89
imp 5811 89
imp 466 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
= 280 4872
imp 5821 89
imp 278 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 274 5827
imp 5828 89
imp 270 5829
imp 5830 89
= 1 3246
imp 1765 5832
imp 5831 5833
imp 5820 5834
all 5835
all 5836
all 5837
v n28
= 2676 5839
imp 5840 89
imp 2674 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 2670 5846
imp 5847 89
imp 2666 5848
imp 5849 89
= 2690 5425
imp 5851 89
imp 2674 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 2670 5857
imp 5858 89
imp 2688 5859
imp 5860 89
= 2704 5209
imp 5862 89
imp 2674 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 2670 5868
imp 5869 89
imp 2702 5870
imp 5871 89
imp 5872 3289
imp 5861 5873
imp 5850 5874
imp 2664 5875
all 5876
all 5877
all 5878
all 5879
all 5880
all 5881
all 5882
all 5883
= 1648 0
imp 5885 1445
= 219 2764
imp 5887 89
all 5888
imp 5889 89
= 7 1639
imp 5891 89
all 5892
imp 5893 89
* 2764 750
+ 5895 1
= 5896 4489
imp 5897 89
imp 5894 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5890 5903
imp 5904 89
imp 5886 5905
imp 5906 89
imp 5885 1446
* 2764 359
+ 5909 1
= 5910 3246
imp 5911 89
imp 5894 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5890 5917
imp 5918 89
imp 5908 5919
imp 5920 89
imp 5885 1328
* 2764 127
+ 5923 1
= 5924 3176
imp 5925 89
imp 5894 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5890 5931
imp 5932 89
imp 5922 5933
imp 5934 89
= 2764 3246
imp 5936 2771
imp 5936 89
imp 5938 191
imp 5939 89
imp 5937 5940
imp 5941 89
imp 2763 5942
imp 2751 5943
imp 2733 5944
imp 5935 5945
imp 5921 5946
imp 5907 5947
imp 4433 5948
imp 5884 5949
imp 5838 5950
imp 5785 5951
all 5952
all 5953
all 5954
all 5955
all 5956
+ 5164 1
= 5958 5381
imp 5959 89
all 5960
imp 5961 89
+ 5386 3223
= 17 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5962 5968
imp 5969 89
imp 5970 89
imp 5378 5971
imp 5972 89
imp 5973 89
imp 466 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
= 169 5630
imp 5983 89
all 5984
imp 5985 89
imp 5986 1410
all 5987
all 5988
s 5209
* 5990 5
s 5991
= 1589 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 359
= 17 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
imp 6005 89
imp 5989 6006
imp 6007 89
imp 6008 89
imp 466 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
= 280 5028
imp 6018 89
imp 278 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 274 6024
imp 6025 89
imp 270 6026
imp 6027 89
= 1 3168
imp 1765 6029
imp 6028 6030
imp 6017 6031
all 6032
all 6033
all 6034
v n29
= 2676 6036
imp 6037 89
imp 2674 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 2670 6043
imp 6044 89
imp 2666 6045
imp 6046 89
= 2690 5630
imp 6048 89
imp 2674 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 2670 6054
imp 6055 89
imp 2688 6056
imp 6057 89
= 2704 5425
imp 6059 89
imp 2674 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 2670 6065
imp 6066 89
imp 2702 6067
imp 6068 89
imp 6069 3289
imp 6058 6070
imp 6047 6071
imp 2664 6072
all 6073
all 6074
all 6075
all 6076
all 6077
all 6078
all 6079
all 6080
= 2640 4500
imp 6082 89
all 6083
imp 6084 89
+ 4505 935
= 17 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6085 6091
imp 6092 89
imp 6093 89
imp 4496 6094
imp 6095 89
imp 6096 89
imp 466 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
= 1639 3168
imp 6106 5418
imp 6106 89
imp 6108 191
imp 6109 89
imp 6107 6110
imp 6111 89
imp 2763 6112
imp 2751 6113
imp 2733 6114
imp 3257 6115
imp 3245 6116
imp 3234 6117
imp 6105 6118
imp 6081 6119
imp 6035 6120
imp 5982 6121
all 6122
all 6123
all 6124
all 6125
all 6126
all 6127
+ 5379 1
= 6129 5586
imp 6130 89
all 6131
imp 6132 89
+ 5591 4636
= 17 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6133 6139
imp 6140 89
imp 6141 89
imp 5583 6142
imp 6143 89
imp 6144 89
imp 466 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
= 169 5839
imp 6154 89
all 6155
imp 6156 89
imp 6157 1410
all 6158
all 6159
s 5425
* 6161 5
s 6162
= 1589 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 359
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
imp 6176 89
imp 6160 6177
imp 6178 89
imp 6179 89
imp 466 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
= 280 5209
imp 6189 89
imp 278 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 274 6195
imp 6196 89
imp 270 6197
imp 6198 89
= 1 4489
imp 1765 6200
imp 6199 6201
imp 6188 6202
all 6203
all 6204
all 6205
v n30
= 2676 6207
imp 6208 89
imp 2674 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 2670 6214
imp 6215 89
imp 2666 6216
imp 6217 89
= 2690 5839
imp 6219 89
imp 2674 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 2670 6225
imp 6226 89
imp 2688 6227
imp 6228 89
= 2704 5630
imp 6230 89
imp 2674 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 2670 6236
imp 6237 89
imp 2702 6238
imp 6239 89
imp 6240 3289
imp 6229 6241
imp 6218 6242
imp 2664 6243
all 6244
all 6245
all 6246
all 6247
all 6248
all 6249
all 6250
all 6251
= 757 4489
imp 6253 5623
imp 6253 89
imp 6255 191
imp 6256 89
imp 6254 6257
imp 6258 89
imp 2763 6259
imp 2751 6260
imp 2733 6261
imp 4777 6262
imp 4766 6263
imp 4755 6264
imp 2664 6265
imp 6252 6266
imp 6206 6267
imp 6153 6268
all 6269
all 6270
all 6271
all 6272
all 6273
all 6274
all 6275
+ 5584 1
= 6277 5795
imp 6278 89
all 6279
imp 6280 89
+ 5800 4872
= 17 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6281 6287
imp 6288 89
imp 6289 89
imp 5792 6290
imp 6291 89
imp 6292 89
imp 466 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
= 169 6036
imp 6302 89
all 6303
imp 6304 89
imp 6305 1410
all 6306
all 6307
s 5630
* 6309 5
s 6310
= 1589 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 359
= 17 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
imp 6324 89
imp 6308 6325
imp 6326 89
imp 6327 89
imp 466 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
= 280 5425
imp 6337 89
imp 278 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 274 6343
imp 6344 89
imp 270 6345
imp 6346 89
imp 6347 3217
imp 6336 6348
all 6349
all 6350
all 6351
v n31
= 2676 6353
imp 6354 89
imp 2674 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 2670 6360
imp 6361 89
imp 2666 6362
imp 6363 89
= 2690 6036
imp 6365 89
imp 2674 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 2670 6371
imp 6372 89
imp 2688 6373
imp 6374 89
= 2704 5839
imp 6376 89
imp 2674 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 2670 6382
imp 6383 89
imp 2702 6384
imp 6385 89
imp 6386 3289
imp 6375 6387
imp 6364 6388
imp 2664 6389
all 6390
all 6391
all 6392
all 6393
all 6394
all 6395
all 6396
all 6397
= 757 3223
imp 6399 2594
imp 6399 89
imp 6401 191
imp 6402 89
imp 6400 6403
imp 6404 89
imp 2763 6405
imp 2751 6406
imp 2733 6407
imp 4905 6408
imp 4894 6409
imp 4883 6410
imp 2664 6411
imp 6398 6412
imp 6352 6413
imp 6301 6414
all 6415
all 6416
all 6417
all 6418
all 6419
all 6420
all 6421
all 6422
+ 5793 1
= 6424 5992
imp 6425 89
all 6426
imp 6427 89
+ 5997 5028
= 17 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6436 89
imp 5989 6437
imp 6438 89
imp 6439 89
imp 466 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
= 169 6207
imp 6449 89
all 6450
imp 6451 89
imp 6452 1410
all 6453
all 6454
s 5839
* 6456 5
s 6457
= 1589 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 359
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 89
imp 6455 6472
imp 6473 89
imp 6474 89
imp 466 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
= 280 5630
imp 6484 89
imp 278 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 274 6490
imp 6491 89
imp 270 6492
imp 6493 89
imp 6494 3217
imp 6483 6495
all 6496
all 6497
all 6498
v n32
= 2676 6500
imp 6501 89
imp 2674 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 2670 6507
imp 6508 89
imp 2666 6509
imp 6510 89
= 2690 6207
imp 6512 89
imp 2674 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 2670 6518
imp 6519 89
imp 2688 6520
imp 6521 89
imp 6522 3290
imp 6511 6523
imp 2664 6524
all 6525
all 6526
all 6527
all 6528
all 6529
all 6530
all 6531
all 6532
= 757 4636
imp 6534 2594
imp 6534 89
imp 6536 191
imp 6537 89
imp 6535 6538
imp 6539 89
imp 2763 6540
imp 2751 6541
imp 2733 6542
imp 2715 6543
imp 5050 6544
imp 5039 6545
imp 2664 6546
imp 6533 6547
imp 6499 6548
imp 6448 6549
all 6550
all 6551
all 6552
all 6553
all 6554
all 6555
all 6556
all 6557
all 6558
= 3139 6163
imp 6560 89
all 6561
imp 6562 89
+ 6168 1648
= 17 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
imp 6160 6572
imp 6573 89
imp 6574 89
imp 466 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
= 169 6353
imp 6584 89
all 6585
imp 6586 89
imp 6587 1410
all 6588
all 6589
s 6036
* 6591 5
s 6592
= 1589 6593
imp 6594 89
all 6595
imp 6596 89
* 1 6593
+ 6598 359
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6597 6604
imp 6605 89
imp 6606 89
imp 6590 6607
imp 6608 89
imp 6609 89
imp 466 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
= 280 5839
imp 6619 89
imp 278 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 274 6625
imp 6626 89
imp 270 6627
imp 6628 89
imp 6629 3217
imp 6618 6630
all 6631
all 6632
all 6633
v n33
= 2676 6635
imp 6636 89
imp 2674 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 2670 6642
imp 6643 89
imp 2666 6644
imp 6645 89
imp 6646 3291
imp 2664 6647
all 6648
all 6649
all 6650
all 6651
all 6652
all 6653
all 6654
all 6655
= 757 4872
imp 6657 2594
imp 6657 89
imp 6659 191
imp 6660 89
imp 6658 6661
imp 6662 89
imp 2763 6663
imp 2751 6664
imp 2733 6665
imp 2715 6666
imp 2701 6667
imp 5220 6668
imp 2664 6669
imp 6656 6670
imp 6634 6671
imp 6583 6672
all 6673
all 6674
all 6675
all 6676
all 6677
all 6678
all 6679
all 6680
all 6681
all 6682
= 280 6036
imp 6684 89
imp 278 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 274 6690
imp 6691 89
imp 270 6692
imp 6693 89
imp 6694 3217
imp 3204 6695
all 6696
all 6697
all 6698
v n34
= 2676 6700
imp 6701 89
imp 2674 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 2670 6707
imp 6708 89
imp 2666 6709
imp 6710 89
imp 6711 3291
imp 2664 6712
all 6713
all 6714
all 6715
all 6716
all 6717
all 6718
all 6719
all 6720
imp 5436 3324
imp 2664 6722
imp 6721 6723
imp 6699 6724
imp 3167 6725
all 6726
all 6727
all 6728
all 6729
all 6730
all 6731
all 6732
all 6733
all 6734
all 6735
all 6736
spec 3341 1648 3784
spec 6737 1390 6738
spec 6683 1469 6739
spec 6559 1416 6740
spec 6423 935 6741
spec 6276 902 6742
spec 6128 757 6743
spec 5957 5 6744
spec 5760 112 6745
spec 5551 750 6746
spec 5346 1 6747
spec 5156 17 6748
spec 4986 359 6749
mp 4305 6750 3784
mp 4830 6751 3784
mp 4789 6752 3784
mp 4269 6753 3784
mp 4744 6754 3784
mp 4244 6755 3784
mp 4731 6756 3784
mp 1765 6757 3784
mp 4221 6758 3784
mp 4717 6759 3784
mp 4697 3784 3784
intro 6761
intro 6762
mp 4699 6760 6763
intro 6764
dne 6765
mp 4207 6766 3784
subst 4208 0 17 4694 6767
mp 4205 3784 6768
intro 6769
= 1416 1
= 1390 902
= 1648 935
imp 4403 1131
imp 4390 6774
imp 6773 6775
imp 4366 6776
imp 4341 6777
= 2764 1416
imp 4483 2464
imp 6779 6780
imp 4458 6781
imp 4433 6782
all 6783
= 1639 1469
imp 4562 2464
imp 6785 6786
imp 4549 6787
imp 4525 6788
all 6789
all 6790
= 3130 1390
imp 6792 2969
imp 4627 6793
imp 4603 6794
all 6795
all 6796
all 6797
= 3176 127
imp 6799 2969
imp 2967 6800
imp 4671 6801
all 6802
all 6803
all 6804
all 6805
spec 2977 1390 3784
spec 6806 902 6807
spec 6798 1469 6808
spec 6791 757 6809
spec 6784 112 6810
spec 6778 17 6811
mp 4305 6812 3784
mp 4269 6813 3784
refl 902
law 6815
subst 2589 902 1390 3784 6816
mp 6772 6814 6817
mp 4244 6818 3784
mp 4221 6819 3784
subst 311 17 51 6820 4693
subst 6771 51 17 6821 3784
mp 4696 3784 3784
intro 6823
intro 6824
mp 4699 6760 6825
intro 6826
dne 6827
mp 4206 6828 3784
subst 4208 935 17 6822 6829
mp 4205 3784 6830
intro 6831
mp 4207 6770 6832
intro 6833
dne 6834
mp 4205 3784 6835
intro 6836
gen 6837
mp 4202 4204 6838
intro 6839
dne 6840
mp 4200 3784 6841
intro 6842
gen 6843
mp 4183 4199 6844
intro 6845
dne 6846
intro 6847
imp 191 268
+ 1921 1
= 6850 1469
imp 6851 89
imp 336 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 223 6857
imp 6858 89
imp 6849 6859
imp 6860 89
= 1477 1419
imp 6862 89
all 6863
imp 6864 89
+ 1424 750
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 1413 6874
imp 6875 89
imp 6876 89
imp 466 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
= 380 1419
imp 6886 89
all 6887
imp 6888 89
+ 1424 112
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 89
imp 1413 6898
imp 6899 89
imp 6900 89
imp 466 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 1766
imp 6885 6910
= 358 3492
imp 6912 89
all 6913
imp 6914 89
+ 3497 127
= 17 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 89
imp 3489 6924
imp 6925 89
imp 6926 89
imp 466 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
= 380 3492
imp 6936 89
all 6937
imp 6938 89
+ 3497 112
= 17 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6939 6945
imp 6946 89
imp 6947 89
imp 3489 6948
imp 6949 89
imp 6950 89
imp 466 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 104
imp 6935 6960
all 6961
imp 1162 1410
all 6963
all 6964
imp 6965 1233
imp 6966 89
imp 6967 89
imp 466 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6965 1197
imp 6977 89
imp 6978 89
imp 466 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 104
imp 6976 6988
all 6989
all 6990
spec 1249 450 3784
spec 6991 750 6992
spec 6962 17 6993
spec 6911 359 6994
mp 1827 6995 3784
mp 1803 6996 3784
subst 6861 17 359 6997 3784
mp 4168 6848 6998
intro 6999
intro 7000
intro 7001
intro 7002
intro 7003
intro 7004
gen 7005
gen 7006
gen 7007
gen 7008
gen 7009
gen 7010
gen 7011
mp 4132 4155 7012
subst 402 17 3361 4120 7013
intro 7014
spec 214 1 3784
spec 213 51 7016
mp 2128 7017 3784
imp 2531 89
imp 7019 223
imp 97 7020
spec 210 0 3784
spec 7021 1 7022
spec 97 1 3784
mp 97 7023 7024
subst 191 0 1 3784 4092
mp 191 3784 7026
intro 7027
mp 7019 7025 7028
mp 223 7018 7029
mp 1131 7015 7030
mp 3362 3784 7031
intro 7032
= 0 1209
subst 1748 1 0 3784 4111
* 0 112
= 1 7036
spec 49 17 3784
refl 3261
law 7039
subst 7037 3261 0 7038 7040
subst 7034 0 1 7035 7041
imp 1627 2474
imp 1616 7043
all 7044
all 7045
all 7046
all 7047
spec 2481 5 3784
imp 1328 191
= 396 1416
imp 7051 89
imp 394 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 610 7057
imp 7058 89
imp 7050 7059
imp 7060 89
imp 7061 89
all 7062
= 254 1469
imp 7064 89
imp 253 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 301 7070
imp 7071 89
imp 297 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
spec 309 902 3784
spec 7077 17 7078
imp 1446 191
= 7 750
imp 7081 89
all 7082
imp 7083 89
* 359 5
+ 7085 1
= 7086 935
imp 7087 89
imp 7084 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 2230 7093
imp 7094 89
imp 7080 7095
imp 7096 89
imp 7097 89
all 7098
= 254 1416
imp 7100 89
imp 253 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 301 7106
imp 7107 89
imp 297 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
spec 309 757 3784
spec 7113 112 7114
imp 1689 331
= 1754 112
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 1753 7121
imp 7122 89
imp 1695 7123
imp 7124 89
imp 7116 7125
imp 7126 89
imp 7127 89
all 7128
imp 269 311
= 337 127
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 336 7135
imp 7136 89
imp 301 7137
imp 7138 89
imp 7130 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
spec 352 5 3784
spec 7144 450 7145
= 127 902
imp 3313 7147
imp 3315 1446
imp 7149 89
imp 7148 7150
imp 1689 3119
= 1589 450
imp 7153 89
all 7154
imp 7155 89
+ 1700 359
= 7157 750
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7156 7162
imp 7163 89
imp 1695 7164
imp 7165 89
imp 7152 7166
imp 7167 89
= 2676 1416
imp 7169 89
imp 2674 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 2670 7175
imp 7176 89
imp 2666 7177
imp 7178 89
imp 2665 268
+ 2541 1
= 7181 1469
imp 7182 89
imp 2674 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 2670 7188
imp 7189 89
imp 7180 7190
imp 7191 89
= 2704 1648
imp 7193 89
imp 2674 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 2670 7199
imp 7200 89
imp 2702 7201
imp 7202 89
imp 4222 1446
* 902 359
+ 7205 1
= 7206 2764
imp 7207 89
imp 4231 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 4227 7213
imp 7214 89
imp 7204 7215
imp 7216 89
imp 1689 2604
= 1754 757
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 1753 7223
imp 7224 89
imp 1695 7225
imp 7226 89
imp 7218 7227
imp 7228 89
imp 4206 2589
imp 4207 191
imp 7231 89
imp 7230 7232
imp 7233 89
imp 7229 7234
imp 3004 7235
imp 2992 7236
imp 4731 7237
imp 4244 7238
imp 7217 7239
imp 4269 7240
imp 4789 7241
imp 4830 7242
imp 4305 7243
imp 2979 1445
* 935 750
+ 7246 1
= 7247 1639
imp 7248 89
imp 4377 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 4373 7254
imp 7255 89
imp 7245 7256
imp 7257 89
= 112 359
imp 1689 7259
= 1701 750
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 1699 7265
imp 7266 89
imp 1695 7267
imp 7268 89
imp 7260 7269
imp 7270 89
imp 2751 4977
imp 7271 7272
imp 4945 7273
imp 4390 7274
imp 7258 7275
imp 4366 7276
imp 4917 7277
imp 4871 7278
imp 4341 7279
all 7280
imp 4461 2665
* 1416 757
+ 7283 1
= 7284 3130
imp 7285 89
imp 4470 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 4466 7291
imp 7292 89
imp 7282 7293
imp 7294 89
imp 5739 5147
imp 5115 7296
imp 5101 7297
imp 7295 7298
imp 4458 7299
imp 5073 7300
imp 5027 7301
imp 4433 7302
all 7303
all 7304
imp 5255 4222
* 1469 902
+ 7307 1
= 7308 3176
imp 7309 89
imp 5264 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 5260 7315
imp 7316 89
imp 7306 7317
imp 7318 89
imp 5255 1328
* 1469 127
+ 7321 1
= 7322 2764
imp 7323 89
imp 5264 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 5260 7329
imp 7330 89
imp 7320 7331
imp 7332 89
= 17 757
imp 1689 7334
= 2722 902
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 2721 7340
imp 7341 89
imp 1695 7342
imp 7343 89
imp 7335 7344
imp 7345 89
imp 2763 5334
imp 5317 7347
imp 7346 7348
imp 7333 7349
imp 5291 7350
imp 7319 7351
imp 3167 7352
imp 5254 7353
imp 5208 7354
imp 4525 7355
all 7356
all 7357
all 7358
imp 5471 2979
* 1390 935
+ 7361 1
= 7362 3246
imp 7363 89
imp 5480 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 5476 7369
imp 7370 89
imp 7360 7371
imp 7372 89
imp 5471 1446
* 1390 359
+ 7375 1
= 7376 3130
imp 7377 89
imp 5480 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 5476 7383
imp 7384 89
imp 7374 7385
imp 7386 89
= 17 902
imp 1689 7388
= 2722 935
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 2721 7394
imp 7395 89
imp 1695 7396
imp 7397 89
imp 7389 7398
imp 7399 89
imp 2751 5539
imp 7400 7401
imp 5521 7402
imp 7387 7403
imp 7373 7404
imp 4305 7405
imp 5470 7406
imp 5424 7407
imp 5371 7408
all 7409
all 7410
all 7411
all 7412
imp 5676 1445
* 1648 750
+ 7415 1
= 7416 3168
imp 7417 89
imp 5685 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 5681 7423
imp 7424 89
imp 7414 7425
imp 7426 89
imp 2733 5748
imp 5726 7428
imp 5712 7429
imp 7427 7430
imp 4341 7431
imp 5675 7432
imp 5629 7433
imp 5576 7434
all 7435
all 7436
all 7437
all 7438
all 7439
= 2640 3179
imp 7441 89
all 7442
imp 7443 89
+ 3184 935
= 17 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7444 7450
imp 7451 89
imp 7452 89
imp 3175 7453
imp 7454 89
imp 7455 89
imp 466 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
= 2676 4489
imp 7465 89
imp 2674 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 2670 7471
imp 7472 89
imp 2666 7473
imp 7474 89
= 2690 3246
imp 7476 89
imp 2674 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 2670 7482
imp 7483 89
imp 2688 7484
imp 7485 89
= 2704 3176
imp 7487 89
imp 2674 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 2670 7493
imp 7494 89
imp 2702 7495
imp 7496 89
imp 7497 5945
imp 7486 7498
imp 7475 7499
imp 7464 7500
imp 5884 7501
imp 5838 7502
imp 5785 7503
all 7504
all 7505
all 7506
all 7507
all 7508
all 7509
= 757 3168
imp 7511 5418
imp 7511 89
imp 7513 191
imp 7514 89
imp 7512 7515
imp 7516 89
imp 2763 7517
imp 2751 7518
imp 2733 7519
imp 3257 7520
imp 3245 7521
imp 3234 7522
imp 2664 7523
imp 6081 7524
imp 6035 7525
imp 5982 7526
all 7527
all 7528
all 7529
all 7530
all 7531
all 7532
all 7533
imp 6199 3217
imp 6188 7535
all 7536
all 7537
all 7538
imp 6253 2594
imp 7540 6257
imp 7541 89
imp 2763 7542
imp 2751 7543
imp 2733 7544
imp 4777 7545
imp 4766 7546
imp 4755 7547
imp 2664 7548
imp 6252 7549
imp 7539 7550
imp 6153 7551
all 7552
all 7553
all 7554
all 7555
all 7556
all 7557
all 7558
all 7559
imp 6375 3290
imp 6364 7561
imp 2664 7562
all 7563
all 7564
all 7565
all 7566
all 7567
all 7568
all 7569
all 7570
imp 2715 6408
imp 4894 7572
imp 4883 7573
imp 2664 7574
imp 7571 7575
imp 6352 7576
imp 6301 7577
all 7578
all 7579
all 7580
all 7581
all 7582
all 7583
all 7584
all 7585
all 7586
= 3139 5992
imp 7588 89
all 7589
imp 7590 89
+ 5997 1648
= 17 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 7599 89
imp 5989 7600
imp 7601 89
imp 7602 89
imp 466 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 6511 3291
imp 2664 7612
all 7613
all 7614
all 7615
all 7616
all 7617
all 7618
all 7619
all 7620
imp 2701 6544
imp 5039 7622
imp 2664 7623
imp 7621 7624
imp 6499 7625
imp 7611 7626
all 7627
all 7628
all 7629
all 7630
all 7631
all 7632
all 7633
all 7634
all 7635
all 7636
imp 3204 6630
all 7638
all 7639
all 7640
imp 5220 3324
imp 2664 7642
imp 6656 7643
imp 7641 7644
imp 3167 7645
all 7646
all 7647
all 7648
all 7649
all 7650
all 7651
all 7652
all 7653
all 7654
all 7655
all 7656
spec 3341 1390 3784
spec 7657 1469 7658
spec 7637 1416 7659
spec 7587 935 7660
spec 7560 902 7661
spec 7534 757 7662
spec 7510 750 7663
spec 7440 112 7664
spec 7413 17 7665
spec 7359 359 7666
spec 7305 5 7667
spec 7281 1 7668
spec 7244 127 7669
mp 3167 7670 3784
mp 3222 7671 3784
mp 3301 7672 3784
mp 2664 7673 3784
mp 7203 7674 3784
mp 7192 7675 3784
mp 7179 7676 3784
mp 3004 7677 3784
mp 7127 7678 3784
mp 7168 7679 3784
mp 7149 3784 3784
intro 7681
intro 7682
mp 7151 7680 7683
intro 7684
dne 7685
mp 3315 7686 3784
mp 1446 3784 7687
intro 7688
= 359 1
mp 7148 3784 3784
intro 7691
intro 7692
mp 7151 7680 7693
intro 7694
dne 7695
mp 3313 7696 3784
subst 7690 902 0 3784 7697
mp 1446 3784 7698
intro 7699
mp 3315 7689 7700
intro 7701
dne 7702
mp 1446 3784 7703
intro 7704
gen 7705
mp 7129 7146 7706
intro 7707
dne 7708
mp 1328 3784 7709
intro 7710
gen 7711
mp 7129 7146 7712
intro 7713
dne 7714
mp 268 3784 7715
intro 7716
gen 7717
mp 7099 7115 7718
intro 7719
dne 7720
mp 269 3784 7721
intro 7722
gen 7723
mp 7063 7079 7724
intro 7725
dne 7726
intro 7727
intro 7728
intro 7729
gen 7730
gen 7731
gen 7732
gen 7733
mp 7048 7049 7734
subst 402 0 3361 7042 7735
mp 3362 3784 7736
intro 7737
mp 192 7033 7738
intro 7739
dne 7740
intro 7741
intro 7742
intro 7743
intro 7744
gen 7745
gen 7746
gen 7747
gen 7748
gen 7749
mp 3371 4108 7750
intro 7751
= 2640 3142
imp 7753 89
all 7754
imp 7755 89
+ 3147 935
= 17 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
imp 7764 89
imp 3137 7765
imp 7766 89
imp 7767 89
imp 466 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
= 4245 4280
imp 7777 89
all 7778
imp 7779 89
+ 4285 1416
= 17 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 89
imp 4276 7789
imp 7790 89
imp 7791 89
imp 466 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
= 4720 2764
imp 7801 89
imp 4231 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 4227 7807
imp 7808 89
imp 4718 7809
imp 7810 89
imp 7229 2589
imp 7811 7812
imp 7800 7813
= 4342 4316
imp 7815 89
all 7816
imp 7817 89
+ 4321 1469
= 17 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7818 7824
imp 7825 89
imp 7826 89
imp 4312 7827
imp 7828 89
imp 7829 89
imp 466 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 2979 269
* 935 17
+ 7840 1
= 7841 1639
imp 7842 89
imp 4377 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 4373 7848
imp 7849 89
imp 7839 7850
imp 7851 89
imp 1765 4971
imp 7852 7853
imp 7838 7854
all 7855
spec 3221 750 3784
spec 7856 359 7857
spec 7814 17 7858
imp 749 1410
all 7860
all 7861
* 231 5
s 7863
= 4245 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 1416
= 17 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 89
imp 7862 7878
imp 7879 89
imp 7880 89
imp 466 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
subst 7889 757 1469 3784 3784
mp 7776 7859 7890
mp 3312 7891 3784
mp 2733 7892 3784
imp 1328 1069
imp 2551 191
imp 1328 7895
imp 2557 1069
imp 2551 1131
imp 2557 7898
imp 7899 89
imp 7897 7900
imp 7901 89
imp 7902 89
imp 7896 7903
imp 7904 89
imp 7905 89
imp 7894 7906
imp 7907 89
imp 7908 311
imp 2551 7909
imp 2008 7910
imp 1446 297
imp 1446 2879
= 127 51
imp 7914 297
imp 7914 2882
imp 7916 89
imp 7915 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
imp 7922 89
imp 7912 7923
imp 7924 89
imp 7925 4391
imp 2776 7926
imp 2248 7927
all 7928
spec 2897 17 3784
spec 7929 5 7930
spec 7911 1 7931
= 358 6
imp 7933 89
all 7934
imp 7935 89
imp 7936 848
spec 217 17 3784
spec 7937 51 7938
mp 2730 3784 3784
intro 7940
intro 7941
mp 2732 3784 7942
intro 7943
dne 7944
spec 229 51 3784
mp 1695 7945 7946
mp 2721 3784 3784
intro 7948
intro 7949
mp 2728 7947 7950
intro 7951
dne 7952
mp 2721 7939 7953
mp 1953 7932 7954
= 1469 757
imp 4222 1445
* 902 750
+ 7958 1
= 7959 1390
imp 7960 89
imp 4231 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 4227 7966
imp 7967 89
imp 7957 7968
imp 7969 89
imp 1689 3024
= 1754 750
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 1753 7976
imp 7977 89
imp 1695 7978
imp 7979 89
imp 7971 7980
imp 7981 89
imp 7982 1131
imp 7970 7983
imp 6772 7984
imp 4269 7985
imp 4305 7986
= 7841 1648
imp 7988 89
imp 4377 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 4373 7994
imp 7995 89
imp 7839 7996
imp 7997 89
imp 7998 2464
imp 6773 7999
imp 4366 8000
imp 4341 8001
all 8002
= 280 2764
imp 8004 89
imp 278 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 274 8010
imp 8011 89
imp 270 8012
imp 8013 89
imp 8014 2464
imp 6779 8015
imp 3709 8016
imp 4433 8017
all 8018
all 8019
= 1477 4500
imp 8021 89
all 8022
imp 8023 89
+ 4505 750
= 17 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8024 8030
imp 8031 89
imp 8032 89
imp 4496 8033
imp 8034 89
imp 8035 89
imp 466 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 6785 2969
imp 4549 8045
imp 8044 8046
all 8047
all 8048
all 8049
= 3130 127
imp 8051 2969
imp 2967 8052
imp 4603 8053
all 8054
all 8055
all 8056
all 8057
spec 2977 1469 3784
spec 8058 757 8059
spec 8050 1416 8060
spec 8020 750 8061
spec 8003 127 8062
spec 7987 5 8063
mp 3167 8064 3784
mp 2664 8065 3784
refl 757
law 8067
subst 2594 757 1469 3784 8068
mp 7956 8066 8069
mp 2701 8070 3784
mp 2751 8071 3784
mp 2776 7955 8072
= 112 750
imp 1689 8074
= 1701 757
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 1699 8080
imp 8081 89
imp 1695 8082
imp 8083 89
imp 8075 8084
imp 8085 89
imp 2665 3262
imp 1445 7037
imp 2665 89
imp 2544 7894
imp 8089 8090
imp 2544 7896
imp 8089 8092
imp 2544 7897
imp 8089 8094
imp 2544 7899
imp 8089 8096
imp 8097 89
imp 8095 8098
imp 8099 89
imp 8100 89
imp 8093 8101
imp 8102 89
imp 8103 89
imp 8091 8104
imp 8105 89
imp 8106 89
imp 8088 8107
imp 8108 89
imp 8109 89
imp 8087 8110
imp 8111 89
imp 8112 7908
imp 2733 8113
imp 8086 8114
imp 1900 8115
= 127 757
imp 1689 8117
= 7157 902
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 7156 8123
imp 8124 89
imp 1695 8125
imp 8126 89
imp 8118 8127
imp 8128 89
imp 4222 3259
* 0 127
= 1 8131
imp 2665 8132
imp 4222 89
imp 8089 7912
imp 8134 8135
imp 8089 7913
imp 8134 8137
imp 8089 7915
imp 8134 8139
imp 8089 7916
imp 8134 8141
imp 8142 89
imp 8140 8143
imp 8144 89
imp 8145 89
imp 8138 8146
imp 8147 89
imp 8148 89
imp 8136 8149
imp 8150 89
imp 8151 89
imp 8133 8152
imp 8153 89
imp 8154 89
imp 8130 8155
imp 8156 89
imp 8157 7925
imp 5317 8158
imp 8129 8159
imp 1900 8160
all 8161
imp 2979 3259
imp 4222 3262
imp 2979 89
imp 8134 2878
imp 8165 8166
imp 8134 2880
imp 8165 8168
imp 8134 2881
imp 8165 8170
imp 8134 2883
imp 8165 8172
imp 8173 89
imp 8171 8174
imp 8175 89
imp 8176 89
imp 8169 8177
imp 8178 89
imp 8179 89
imp 8167 8180
imp 8181 89
imp 8182 89
imp 8164 8183
imp 8184 89
imp 8185 89
imp 8163 8186
imp 8187 89
imp 8188 2892
imp 5533 8189
imp 7400 8190
imp 1900 8191
all 8192
all 8193
= 17 935
imp 1689 8195
= 2722 1416
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 2721 8201
imp 8202 89
imp 1695 8203
imp 8204 89
imp 8196 8205
imp 8206 89
imp 4461 3259
imp 1328 3262
imp 4461 89
imp 3011 2878
imp 8210 8211
imp 3011 2880
imp 8210 8213
imp 3011 2881
imp 8210 8215
imp 3011 2883
imp 8210 8217
imp 8218 89
imp 8216 8219
imp 8220 89
imp 8221 89
imp 8214 8222
imp 8223 89
imp 8224 89
imp 8212 8225
imp 8226 89
imp 8227 89
imp 8209 8228
imp 8229 89
imp 8230 89
imp 8208 8231
imp 8232 89
imp 8233 2892
imp 3004 8234
imp 8207 8235
imp 1900 8236
all 8237
all 8238
all 8239
imp 1446 3259
imp 2545 8211
imp 2545 8213
imp 2545 8215
imp 2545 8217
imp 8245 89
imp 8244 8246
imp 8247 89
imp 8248 89
imp 8243 8249
imp 8250 89
imp 8251 89
imp 8242 8252
imp 8253 89
imp 8254 89
imp 8209 8255
imp 8256 89
imp 8257 89
imp 8241 8258
imp 8259 89
imp 8260 2892
imp 3004 8261
imp 2992 8262
imp 1900 8263
all 8264
all 8265
all 8266
all 8267
imp 8244 3029
imp 8269 89
imp 8270 89
imp 8243 8271
imp 8272 89
imp 8273 89
imp 8242 8274
imp 8275 89
imp 8276 89
imp 8209 8277
imp 8278 89
imp 8279 89
imp 8241 8280
imp 8281 89
imp 2881 3044
imp 8283 89
imp 8284 89
imp 2880 8285
imp 8286 89
imp 8287 89
imp 2878 8288
imp 8289 89
imp 8282 8290
imp 3004 8291
imp 2992 8292
imp 1900 8293
all 8294
all 8295
all 8296
all 8297
all 8298
imp 8243 3032
imp 8300 89
imp 8301 89
imp 8242 8302
imp 8303 89
imp 8304 89
imp 3010 8305
imp 8306 89
imp 8307 89
imp 8241 8308
imp 8309 89
imp 2880 3047
imp 8311 89
imp 8312 89
imp 2878 8313
imp 8314 89
imp 8310 8315
imp 3004 8316
imp 2992 8317
imp 1900 8318
all 8319
all 8320
all 8321
all 8322
all 8323
all 8324
imp 8242 3035
imp 8326 89
imp 8327 89
imp 3010 8328
imp 8329 89
imp 8330 89
imp 3007 8331
imp 8332 89
imp 2878 3050
imp 8334 89
imp 8333 8335
imp 3004 8336
imp 2992 8337
imp 1900 8338
all 8339
all 8340
all 8341
all 8342
all 8343
all 8344
all 8345
spec 3064 0 3784
spec 8346 0 8347
spec 8325 0 8348
spec 8299 51 8349
spec 8268 359 8350
spec 8240 127 8351
spec 8194 17 8352
spec 8162 5 8353
spec 8116 1 8354
mp 1900 8355 4092
mp 2733 8356 3784
mp 2751 8357 3784
= 7206 1469
imp 8359 89
imp 4231 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 4227 8365
imp 8366 89
imp 7204 8367
imp 8368 89
imp 4403 8112
imp 2733 8370
imp 8086 8371
imp 8369 8372
imp 7970 8373
imp 7811 8374
imp 4269 8375
= 4934 1639
imp 8377 89
imp 4377 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 4373 8383
imp 8384 89
imp 4932 8385
imp 8386 89
imp 2979 2665
* 935 757
+ 8389 1
= 8390 1648
imp 8391 89
imp 4377 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 4373 8397
imp 8398 89
imp 8388 8399
imp 8400 89
= 7247 1390
imp 8402 89
imp 4377 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 4373 8408
imp 8409 89
imp 7245 8410
imp 8411 89
imp 7982 8157
imp 5317 8413
imp 8129 8414
imp 8412 8415
imp 8401 8416
imp 8387 8417
imp 4366 8418
all 8419
= 5104 3130
imp 8421 89
imp 4470 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 4466 8427
imp 8428 89
imp 5102 8429
imp 8430 89
imp 4461 4222
* 1416 902
+ 8433 1
= 8434 2764
imp 8435 89
imp 4470 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 4466 8441
imp 8442 89
imp 8432 8443
imp 8444 89
= 7284 1648
imp 8446 89
imp 4470 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 4466 8452
imp 8453 89
imp 7282 8454
imp 8455 89
imp 7229 8188
imp 5533 8457
imp 7400 8458
imp 8456 8459
imp 8445 8460
imp 8431 8461
imp 4458 8462
all 8463
all 8464
= 5294 3176
imp 8466 89
imp 5264 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 5260 8472
imp 8473 89
imp 5292 8474
imp 8475 89
imp 5255 2979
* 1469 935
+ 8478 1
= 8479 1639
imp 8480 89
imp 5264 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 5260 8486
imp 8487 89
imp 8477 8488
imp 8489 89
imp 1689 2552
= 2740 935
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 2739 8496
imp 8497 89
imp 1695 8498
imp 8499 89
imp 8491 8500
imp 8501 89
imp 2979 3262
imp 8165 2878
imp 8210 8504
imp 8165 2880
imp 8210 8506
imp 8165 2881
imp 8210 8508
imp 8165 2883
imp 8210 8510
imp 8511 89
imp 8509 8512
imp 8513 89
imp 8514 89
imp 8507 8515
imp 8516 89
imp 8517 89
imp 8505 8518
imp 8519 89
imp 8520 89
imp 8503 8521
imp 8522 89
imp 8523 89
imp 8208 8524
imp 8525 89
imp 2763 8526
imp 8502 8527
imp 8207 8528
imp 7333 8529
imp 8490 8530
imp 8476 8531
imp 3167 8532
all 8533
all 8534
all 8535
imp 5471 5255
* 1390 1469
+ 8538 1
= 8539 3246
imp 8540 89
imp 5480 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 5476 8546
imp 8547 89
imp 8537 8548
imp 8549 89
= 17 1416
imp 1689 8551
= 2722 1469
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 2721 8557
imp 8558 89
imp 1695 8559
imp 8560 89
imp 8552 8561
imp 8562 89
imp 5255 3259
imp 5255 89
imp 8565 3264
imp 8565 3266
imp 8565 3268
imp 8565 3270
imp 8569 89
imp 8568 8570
imp 8571 89
imp 8572 89
imp 8567 8573
imp 8574 89
imp 8575 89
imp 8566 8576
imp 8577 89
imp 8578 89
imp 3263 8579
imp 8580 89
imp 8581 89
imp 8564 8582
imp 8583 89
imp 2763 8584
imp 2751 8585
imp 8563 8586
imp 5521 8587
imp 7387 8588
imp 8550 8589
imp 4305 8590
all 8591
all 8592
all 8593
all 8594
imp 5726 3289
imp 5712 8596
imp 7427 8597
imp 4341 8598
all 8599
all 8600
all 8601
all 8602
all 8603
imp 7497 3289
imp 7486 8605
imp 7475 8606
imp 7464 8607
all 8608
all 8609
all 8610
all 8611
all 8612
all 8613
spec 3300 757 3784
spec 8614 750 8615
spec 8604 359 8616
spec 8595 127 8617
spec 8536 112 8618
spec 8465 17 8619
spec 8420 5 8620
spec 8376 1 8621
mp 2664 8622 3784
mp 3312 8623 3784
mp 2701 8624 3784
mp 2715 8625 3784
mp 2733 8626 3784
mp 2751 8627 3784
mp 2763 8628 3784
mp 3286 8358 8629
mp 2892 8073 8630
subst 104 17 902 7893 8631
intro 8632
mp 3314 3784 8633
imp 7908 191
imp 268 8635
imp 2008 8636
imp 7925 191
imp 269 8638
imp 2248 8639
all 8640
spec 3070 17 3784
spec 8641 5 8642
spec 8637 1 8643
mp 1953 8644 7954
imp 7982 191
imp 7970 8646
imp 4207 8647
imp 4269 8648
imp 4305 8649
imp 7998 2474
imp 4368 8651
imp 4366 8652
imp 4341 8653
all 8654
imp 8014 2474
imp 4460 8656
imp 3709 8657
imp 4433 8658
all 8659
all 8660
imp 4551 3096
imp 4549 8662
imp 8044 8663
all 8664
all 8665
all 8666
= 127 3130
imp 8668 89
imp 8669 3096
imp 2967 8670
imp 4603 8671
all 8672
all 8673
all 8674
all 8675
spec 3128 1469 3784
spec 8676 757 8677
spec 8667 1416 8678
spec 8661 750 8679
spec 8655 127 8680
spec 8650 5 8681
mp 3167 8682 3784
mp 2664 8683 3784
mp 3315 8684 3784
mp 2701 8685 3784
mp 2751 8686 3784
mp 269 8645 8687
mp 2892 8688 8630
intro 8689
mp 3316 8634 8690
intro 8691
intro 8692
intro 8693
intro 8694
intro 8695
intro 8696
intro 8697
intro 8698
intro 8699
intro 8700
intro 8701
gen 8702
gen 8703
gen 8704
gen 8705
gen 8706
gen 8707
gen 8708
gen 8709
gen 8710
gen 8711
gen 8712
gen 8713
gen 8714
mp 3342 7752 8715
intro 8716
imp 3109 89
= 3458 1480
imp 8719 89
all 8720
imp 8721 89
+ 1485 757
= 17 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8722 8728
imp 8729 89
imp 8730 89
imp 1476 8731
imp 8732 89
imp 8733 89
imp 466 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
= 3458 750
imp 8743 89
all 8744
imp 8745 89
imp 7127 191
imp 1518 8747
imp 8746 8748
imp 2932 8749
imp 8742 8750
= 1415 757
imp 8752 89
all 8753
imp 8754 89
imp 1446 269
* 359 17
+ 8757 1
= 8758 750
imp 8759 89
imp 7084 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 2230 8765
imp 8766 89
imp 8756 8767
imp 8768 89
imp 8769 2474
imp 8755 8770
imp 8742 8771
imp 1444 8772
all 8773
= 2640 3492
imp 8775 89
all 8776
imp 8777 89
+ 3497 935
= 17 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 8786 89
imp 3489 8787
imp 8788 89
imp 8789 89
imp 466 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
= 2640 902
imp 8799 89
all 8800
imp 8801 89
= 280 757
imp 8803 89
imp 278 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 274 8809
imp 8810 89
imp 270 8811
imp 8812 89
imp 8813 2474
imp 8802 8814
imp 3417 8815
imp 8798 8816
all 8817
all 8818
= 1477 3594
imp 8820 89
all 8821
imp 8822 89
+ 3599 750
= 17 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 8823 8829
imp 8830 89
imp 8831 89
imp 3591 8832
imp 8833 89
imp 8834 89
imp 466 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
= 4245 935
imp 8844 89
all 8845
imp 8846 89
imp 8847 3096
imp 3517 8848
imp 8843 8849
all 8850
all 8851
all 8852
= 1477 3684
imp 8854 89
all 8855
imp 8856 89
+ 3689 750
= 17 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 8857 8863
imp 8864 89
imp 8865 89
imp 3682 8866
imp 8867 89
imp 8868 89
imp 466 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
= 4342 359
imp 8878 89
all 8879
imp 8880 89
imp 8881 3096
imp 2967 8882
imp 8877 8883
all 8884
all 8885
all 8886
all 8887
spec 3104 359 3784
spec 8888 127 8889
spec 8853 112 8890
spec 8819 17 8891
spec 8774 5 8892
spec 8751 1 8893
mp 2932 8894 3784
mp 2967 8895 3784
imp 2968 89
+ 750 1
= 8898 359
imp 8899 89
all 8900
imp 8901 89
+ 757 1
= 8903 5
imp 8904 89
all 8905
imp 8906 89
imp 4208 89
= 3458 5
imp 8909 89
all 8910
imp 8911 89
imp 8908 8912
imp 8907 8913
spec 210 359 3784
spec 8914 127 8915
= 1477 5
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
= 8 750
imp 8922 89
all 8923
imp 8924 89
imp 8921 8925
spec 1999 127 3784
spec 8926 359 8927
mp 8718 8928 3784
mp 8902 8916 8929
refl 359
law 8931
subst 2604 359 127 3784 8932
mp 3119 3784 8933
intro 8934
mp 8897 8930 8935
mp 3095 8896 8936
mp 291 8937 3784
mp 1765 8938 3784
mp 191 3784 8939
intro 8940
= 1477 757
imp 8942 89
all 8943
imp 8944 89
imp 8945 8748
imp 2932 8946
imp 8742 8947
= 3458 902
imp 8949 89
all 8950
imp 8951 89
imp 8952 8770
imp 8742 8953
imp 1444 8954
all 8955
= 1415 935
imp 8957 89
all 8958
imp 8959 89
imp 8960 8814
imp 3417 8961
imp 8798 8962
all 8963
all 8964
= 2640 1416
imp 8966 89
all 8967
imp 8968 89
imp 8969 3096
imp 3517 8970
imp 8843 8971
all 8972
all 8973
all 8974
= 1589 1469
imp 8976 89
all 8977
imp 8978 89
imp 8979 3096
imp 2967 8980
imp 8877 8981
all 8982
all 8983
all 8984
all 8985
spec 3117 359 3784
spec 8986 127 8987
spec 8975 112 8988
spec 8965 17 8989
spec 8956 5 8990
spec 8948 1 8991
mp 2932 8992 3784
mp 2967 8993 3784
mp 3109 8994 3784
mp 291 8995 3784
mp 1765 8996 3784
mp 191 3784 8997
intro 8998
mp 8718 8941 8999
intro 9000
dne 9001
intro 9002
intro 9003
intro 9004
intro 9005
intro 9006
gen 9007
gen 9008
gen 9009
gen 9010
gen 9011
gen 9012
mp 3129 8717 9013
intro 9014
imp 2431 89
all 9016
imp 9017 89
spec 1047 450 3784
spec 9018 1 9019
= 0 112
imp 1689 9021
+ 1700 0
= 9023 127
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 1695 9028
imp 9029 89
imp 1695 9030
imp 9031 89
imp 9022 9032
imp 9033 89
imp 4403 1766
imp 1712 9035
imp 7982 104
imp 5128 9037
all 9038
imp 268 2563
= 1051 757
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 952 9045
imp 9046 89
imp 274 9047
imp 9048 89
imp 9040 9049
imp 9050 89
imp 268 2604
= 314 757
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 253 9057
imp 9058 89
imp 274 9059
imp 9060 89
imp 9052 9061
imp 9062 89
imp 9063 104
imp 9051 9064
all 9065
all 9066
spec 1067 112 3784
spec 9067 450 9068
spec 9039 17 9069
spec 9036 0 9070
mp 4221 9071 3784
imp 1689 2531
= 9023 5
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 1695 9078
imp 9079 89
imp 1695 9080
imp 9081 89
imp 9073 9082
imp 9083 89
= 1868 1
* 1 450
= 9086 0
imp 1446 9087
* 359 1395
+ 9089 1
= 9090 750
imp 9091 89
imp 7084 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 2230 9097
imp 9098 89
imp 9088 9099
imp 9100 89
imp 1446 1328
+ 1358 1
= 9103 750
imp 9104 89
imp 7084 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 2230 9110
imp 9111 89
imp 9102 9112
imp 9113 89
= 1457 757
imp 9115 89
imp 1455 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 1451 9121
imp 9122 89
imp 1447 9123
imp 9124 89
imp 1445 191
* 750 5
+ 9127 1
= 9128 757
imp 9129 89
imp 1455 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 1451 9135
imp 9136 89
imp 9126 9137
imp 9138 89
= 127 1
imp 9139 9140
imp 9125 9141
imp 2665 269
+ 2586 1
= 9144 902
imp 9145 89
imp 2674 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 2670 9151
imp 9152 89
imp 9143 9153
imp 9154 89
= 4170 902
imp 9156 89
imp 2674 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 2670 9162
imp 9163 89
imp 4169 9164
imp 9165 89
imp 9166 104
imp 9155 9167
all 9168
= 1070 935
imp 9170 89
imp 278 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 274 9176
imp 9177 89
imp 1069 9178
imp 9179 89
imp 9180 104
imp 3428 9181
all 9182
all 9183
spec 1086 359 3784
spec 9184 127 9185
spec 9169 112 9186
spec 9142 9086 9187
mp 9114 9188 3784
* 127 9086
+ 9190 0
= 9191 359
imp 9192 89
imp 2230 9193
imp 9194 89
= 1395 0
imp 1445 9196
* 17 450
* 750 9198
+ 9199 1
= 9200 757
imp 9201 89
imp 1455 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 1451 9207
imp 9208 89
imp 9197 9209
imp 9210 89
imp 9094 9211
imp 9132 9155
all 9213
= 254 902
imp 9215 89
imp 253 9216
imp 9217 89
imp 9218 3428
all 9219
all 9220
spec 295 359 3784
spec 9221 127 9222
spec 9214 9086 9223
spec 9212 0 9224
imp 6909 223
imp 2431 223
all 9227
spec 1388 450 3784
mp 1695 9229 7946
spec 9228 750 9230
spec 9226 127 9231
mp 8742 9232 3784
mp 2230 3784 9233
+ 9089 0
= 9235 1
* 112 450
* 757 9237
s 9238
+ 9239 1
= 9240 1419
imp 9241 89
all 9242
imp 9243 89
+ 1424 9238
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9244 9250
imp 9251 89
imp 9252 89
imp 1413 9253
imp 9254 89
imp 9255 89
imp 466 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
* 127 450
* 902 9265
s 9266
+ 9267 1
= 9268 3492
imp 9269 89
all 9270
imp 9271 89
+ 3497 9266
= 17 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 9272 9278
imp 9279 89
imp 9280 89
imp 3489 9281
imp 9282 89
imp 9283 89
imp 466 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
= 9089 1
imp 6959 9293
imp 9292 9294
= 358 3594
imp 9296 89
all 9297
imp 9298 89
+ 3599 127
= 17 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9299 9305
imp 9306 89
imp 9307 89
imp 3591 9308
imp 9309 89
imp 9310 89
imp 466 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
= 380 3594
imp 9320 89
all 9321
imp 9322 89
+ 3599 112
= 17 9324
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 9323 9329
imp 9330 89
imp 9331 89
imp 3591 9332
imp 9333 89
imp 9334 89
imp 466 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 104
imp 9319 9344
all 9345
spec 6991 757 6992
spec 9346 9190 9347
spec 9295 359 9348
= 9268 7864
imp 9350 89
all 9351
imp 9352 89
+ 7869 9266
= 17 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9353 9359
imp 9360 89
imp 9361 89
imp 7862 9362
imp 9363 89
imp 9364 89
imp 466 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
+ 750 6
+ 757 168
= 9375 1
+ 1001 5
+ 5 750
+ 51 9378
+ 2940 17
= 1 9380
= 9380 1
+ 51 750
+ 9383 5
+ 51 757
+ 9385 17
= 9386 1
+ 750 5
+ 51 9388
+ 757 17
+ 51 9390
= 9391 219
+ 1 757
= 8903 9393
spec 15 750 3784
spec 9394 5 9395
refl 9389
law 9397
subst 9392 9388 9378 9396 9398
+ 9385 1
+ 51 8903
= 9400 9401
+ 51 5
+ 9403 1
+ 51 8
= 9404 9405
all 9406
spec 23 51 3784
spec 9407 750 9408
spec 9402 5 9409
subst 9387 9389 9379 9399 9410
= 9380 42
= 2940 1
+ 750 51
spec 9394 51 9395
+ 757 51
= 1 9416
= 9416 1
+ 750 0
s 9419
+ 757 0
s 9421
= 9422 193
add0 750
law 9424
refl 9420
law 9426
subst 9423 9419 750 9425 9427
addS 750 0
law 9429
subst 9418 9420 1001 9428 9430
refl 9414
law 9432
subst 9417 9414 1001 9431 9433
subst 9413 9414 9383 9415 9434
refl 9377
law 9436
subst 9412 1001 9383 9435 9437
subst 9382 9384 9379 9411 9438
subst 9381 9377 9379 9439 9437
+ 750 9403
+ 51 17
+ 757 9442
= 9443 1
+ 757 219
= 9445 9401
+ 902 8
+ 902 1
+ 5 9448
= 9447 9449
all 9450
spec 34 750 3784
spec 9451 51 9452
spec 9446 5 9453
subst 9444 9389 9379 9399 9454
= 9375 8903
= 168 1
+ 5 51
= 25 42
spec 15 5 3784
spec 9459 51 9460
+ 17 51
= 1 9462
= 9462 1
+ 5 0
s 9465
+ 17 0
s 9467
= 9468 193
add0 5
law 9470
refl 9466
law 9472
subst 9469 9465 5 9471 9473
addS 5 0
law 9475
subst 9464 9466 6 9474 9476
refl 9458
law 9478
subst 9463 9458 6 9477 9479
subst 9457 9458 9403 9461 9480
refl 9374
law 9482
subst 9456 6 9403 9481 9483
subst 9376 9441 9379 9455 9484
subst 9376 9379 9377 9440 9485
subst 9376 9377 757 3784 9486
imp 1005 1410
all 9488
all 9489
s 9237
+ 9491 1
= 9492 1014
imp 9493 89
all 9494
imp 9495 89
+ 1019 9237
= 17 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9496 9502
imp 9503 89
imp 9504 89
imp 9490 9505
imp 9506 89
imp 9507 89
imp 466 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
= 169 2940
imp 9517 89
all 9518
imp 9519 89
imp 9520 1410
all 9521
all 9522
s 360
* 9524 5
s 9525
= 380 9526
imp 9527 89
all 9528
imp 9529 89
* 1 9526
+ 9531 112
= 17 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9530 9537
imp 9538 89
imp 9539 89
imp 9523 9540
imp 9541 89
imp 9542 89
imp 466 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
+ 1390 2940
= 169 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 1410
all 9557
all 9558
s 2583
+ 9560 1
+ 1416 360
s 9562
* 9563 5
s 9564
= 9561 9565
imp 9566 89
all 9567
imp 9568 89
* 1 9565
+ 9570 2583
= 17 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9569 9576
imp 9577 89
imp 9578 89
imp 9559 9579
imp 9580 89
imp 9581 89
imp 466 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9551 9590
+ 1648 750
= 169 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 1410
all 9597
all 9598
s 4919
+ 9600 1
+ 1469 127
s 9602
* 9603 5
s 9604
= 9601 9605
imp 9606 89
all 9607
imp 9608 89
* 1 9605
+ 9610 4919
= 17 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9609 9616
imp 9617 89
imp 9618 89
imp 9599 9619
imp 9620 89
imp 9621 89
imp 466 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 2431 9630
all 9631
+ 2764 750
= 169 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 1410
all 9638
all 9639
+ 1390 127
s 9641
* 9642 5
s 9643
= 1291 9644
imp 9645 89
all 9646
imp 9647 89
* 1 9644
+ 9649 1289
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9648 9655
imp 9656 89
imp 9657 89
imp 9640 9658
imp 9659 89
imp 9660 89
imp 466 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 2431 9669
all 9670
all 9671
imp 6909 9672
imp 1285 1410
all 9674
all 9675
imp 9676 1309
imp 9677 89
imp 9678 89
imp 466 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 2431 9687
all 9688
all 9689
imp 2431 9690
all 9691
spec 1326 450 3784
spec 9692 750 9693
spec 9673 127 9694
mp 8742 9695 3784
spec 9632 6 9696
spec 9591 9086 9697
= 9492 9526
imp 9699 89
all 9700
imp 9701 89
+ 9531 9237
= 17 9703
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 9702 9708
imp 9709 89
imp 9710 89
imp 9523 9711
imp 9712 89
imp 9713 89
imp 466 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 6987 9722
imp 2431 9516
all 9724
spec 1042 450 3784
spec 9725 5 9726
spec 9723 1 9727
mp 2431 9728 3784
mp 9516 9698 9729
subst 9373 9374 757 9487 9730
mp 9264 9349 9731
mp 1444 9732 3784
+ 3579 3579
= 1 9089
+ 1 1
* 127 9736
+ 5 5
* 359 9738
= 9739 1
* 127 1
+ 9741 9741
+ 7085 7085
= 9743 1
+ 3579 9741
+ 486 7085
+ 486 1
= 9746 9747
* 359 1
= 9749 3669
spec 66 127 3784
spec 9750 1 9751
refl 9745
law 9753
subst 9748 9741 3579 9752 9754
+ 1 7085
= 9743 9756
refl 9742
law 9758
subst 9757 9741 3579 9752 9759
subst 9744 9745 9734 9755 9760
* 359 8
+ 7085 9749
= 9762 9763
* 750 8
* 750 1
+ 9127 9766
= 9765 9767
all 9768
spec 74 127 3784
spec 9769 1 9770
spec 9764 1 9771
subst 9740 9742 9734 9761 9772
= 9089 9749
= 1395 1
+ 51 51
* 1 9776
* 5 9776
= 9778 1
+ 52 52
* 5 51
+ 9781 9781
= 9782 1
+ 1 52
+ 5 9781
= 9785 8
spec 53 1 3784
refl 9784
law 9788
subst 9786 52 1 9787 9789
+ 1 9781
= 9782 9791
refl 9780
law 9793
subst 9792 52 1 9787 9794
subst 9783 9784 9736 9790 9795
* 5 219
+ 9781 59
= 9797 9798
spec 74 1 3784
spec 73 51 9800
spec 9799 51 9801
subst 9779 9780 9736 9796 9802
= 1395 59
= 1 9776
= 9776 1
+ 51 0
s 9807
= 9808 193
add0 51
law 9810
refl 9808
law 9812
subst 9809 9807 51 9811 9813
addS 51 0
law 9815
subst 9806 9808 450 9814 9816
refl 9776
law 9818
subst 9805 9776 450 9817 9819
refl 9086
law 9821
subst 9804 450 9776 9820 9822
subst 9775 9777 9736 9803 9823
refl 9190
law 9825
subst 9774 9086 9736 9824 9826
subst 9293 9737 9734 9773 9827
subst 9735 9190 9734 9828 9826
+ 9734 0
add0 9734
law 9831
+ 1 0
= 9235 9833
refl 9191
law 9835
subst 9834 9190 9734 9828 9836
subst 9236 9830 9734 9832 9837
subst 9236 9734 9190 9829 9838
subst 9236 9190 359 9733 9839
mp 9192 9234 9840
intro 9841
mp 9195 9225 9842
mp 9101 9189 9843
refl 112
law 9845
subst 4391 112 9086 9844 9846
= 1 1395
subst 9848 9086 9736 9824 9822
* 9776 1
* 9776 5
= 9851 1
+ 55 55
+ 452 452
= 9854 1
+ 1 55
+ 5 452
= 9857 8
spec 56 1 3784
refl 9856
law 9860
subst 9858 55 1 9859 9861
+ 1 452
= 9854 9863
refl 9853
law 9865
subst 9864 55 1 9859 9866
subst 9855 9856 9736 9862 9867
= 9850 9853
* 9403 1
+ 55 59
= 9870 9871
all 9872
spec 80 51 3784
spec 9873 51 9874
spec 9869 1 9875
subst 9852 9853 9736 9868 9876
= 1868 64
refl 1700
law 9879
subst 9878 450 9776 9820 9880
subst 9085 9850 9736 9877 9881
subst 9085 9736 9086 9849 9882
subst 9085 9086 112 9847 9883
= 9023 1700
imp 9885 89
imp 1695 9886
imp 9887 89
+ 1868 1
= 9889 1868
imp 9890 89
imp 1753 9891
imp 9892 89
= 1 1868
imp 1689 9894
* 450 17
= 1754 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 1753 9901
imp 9902 89
imp 1695 9903
imp 9904 89
imp 9895 9905
imp 9906 89
imp 9893 9907
= 9889 9896
imp 9909 89
imp 1753 9910
imp 9911 89
= 1 9896
imp 1689 9913
* 450 112
= 1754 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 1753 9920
imp 9921 89
imp 1695 9922
imp 9923 89
imp 9914 9924
imp 9925 89
imp 9912 9926
all 9927
= 254 9915
imp 9929 89
imp 253 9930
imp 9931 89
= 1 9915
imp 268 9933
* 450 127
= 314 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 253 9940
imp 9941 89
imp 274 9942
imp 9943 89
imp 9934 9944
imp 9945 89
imp 9932 9946
all 9947
all 9948
spec 329 1700 3784
spec 9949 450 9950
spec 9928 1 9951
spec 9908 0 9952
mp 1695 3784 7946
+ 1868 0
= 9955 1
subst 9894 1700 9736 9882 9880
+ 9736 0
add0 9736
law 9959
= 9955 9833
refl 9023
law 9962
subst 9961 1700 9736 9882 9963
subst 9956 9958 9736 9960 9964
subst 9956 9736 1700 9957 9965
mp 9885 9954 9966
intro 9967
mp 9888 9953 9968
subst 9084 1700 112 9884 9969
mp 9034 9072 9970
mp 268 3784 9971
intro 9972
gen 9973
mp 9017 9020 9974
intro 9975
dne 9976
mp 269 3784 9977
intro 9978
gen 9979
mp 3108 3784 9980
intro 9981
dne 9982
intro 9983
intro 9984
intro 9985
intro 9986
intro 9987
gen 9988
gen 9989
gen 9990
gen 9991
gen 9992
gen 9993
mp 3118 9015 9994
intro 9995
= 1589 127
imp 9997 89
all 9998
imp 9999 89
imp 10000 8748
imp 2932 10001
imp 3095 8770
imp 8742 10003
all 10004
= 3458 112
imp 10006 89
all 10007
imp 10008 89
imp 10009 8814
imp 3417 10010
all 10011
all 10012
= 1415 112
imp 10014 89
all 10015
imp 10016 89
imp 1838 2474
imp 10017 10018
imp 1616 10019
all 10020
all 10021
all 10022
spec 3081 112 3784
spec 10023 127 10024
spec 10013 17 10025
spec 10005 5 10026
spec 10002 1 10027
mp 2967 10028 3784
= 380 2907
imp 10030 89
all 10031
imp 10032 89
+ 2912 112
= 17 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10033 10039
imp 10040 89
imp 10041 89
imp 2905 10042
imp 10043 89
imp 10044 89
imp 466 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
= 1589 5
imp 10054 89
all 10055
imp 10056 89
imp 10053 10057
imp 8742 10058
imp 8746 10059
imp 2417 10060
= 358 1419
imp 10062 89
all 10063
imp 10064 89
+ 1424 127
= 17 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10065 10071
imp 10072 89
imp 10073 89
imp 1413 10074
imp 10075 89
imp 10076 89
imp 466 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
= 380 1480
imp 10086 89
all 10087
imp 10088 89
+ 1485 112
= 17 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10089 10095
imp 10096 89
imp 10097 89
imp 1476 10098
imp 10099 89
imp 10100 89
imp 466 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 186
imp 10085 10110
imp 8755 10111
imp 2417 10112
all 10113
= 2640 112
imp 10115 89
all 10116
imp 10117 89
imp 6987 186
imp 6935 10119
imp 10118 10120
imp 2417 10121
all 10122
all 10123
imp 1588 2207
imp 10125 89
imp 10126 89
imp 466 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 10119
imp 430 10136
imp 2417 10137
all 10138
all 10139
all 10140
spec 3090 450 3784
spec 10141 359 10142
spec 10124 127 10143
spec 10114 112 10144
spec 10061 17 10145
spec 92 450 3784
mp 2417 10146 10147
mp 3095 10148 3784
mp 2932 10149 3784
mp 2967 10150 3784
mp 430 10029 10151
mp 291 10152 3784
mp 1765 10153 3784
intro 10154
intro 10155
intro 10156
intro 10157
intro 10158
gen 10159
gen 10160
gen 10161
gen 10162
gen 10163
gen 10164
mp 3105 9996 10165
intro 10166
* 17 359
+ 10168 1
= 10169 5
imp 10170 89
all 10171
imp 10172 89
= 169 10168
imp 10174 89
all 10175
imp 10176 89
* 112 750
= 380 10178
imp 10179 89
all 10180
imp 10181 89
+ 10178 1
= 10183 5
imp 10184 89
all 10185
imp 10186 89
= 380 5
imp 10188 89
all 10189
imp 10190 89
imp 10187 10191
imp 10182 10192
= 358 17
imp 10194 89
all 10195
imp 10196 89
imp 108 2325
imp 10197 10198
all 10199
spec 125 6 3784
spec 10200 1969 10201
spec 10193 1 10202
s 4115
+ 10204 1
= 10205 10168
imp 10206 89
all 10207
imp 10208 89
= 169 10204
imp 10210 89
all 10211
imp 10212 89
s 4113
= 380 10214
imp 10215 89
all 10216
imp 10217 89
+ 10214 1
= 10219 5
imp 10220 89
all 10221
imp 10222 89
imp 10223 10191
imp 10218 10224
spec 10200 453 10201
spec 10225 1969 10226
= 6 453
imp 9457 10191
spec 110 6 3784
spec 10229 453 10230
= 1 10204
= 10204 1
= 10204 193
spec 56 5 3784
refl 453
law 10236
subst 10234 452 5 10235 10237
subst 10233 6 9458 9480 10238
subst 10233 9458 9403 9461 10239
subst 10232 453 9403 10240 10237
subst 9457 9403 453 10241 9481
mp 10228 10231 10242
mp 10213 10227 10243
= 8758 10168
imp 10245 89
all 10246
imp 10247 89
= 10205 8757
imp 10249 89
all 10250
imp 10251 89
* 750 112
= 10219 10253
imp 10254 89
all 10255
imp 10256 89
+ 10253 1
= 10258 5
imp 10259 89
all 10260
imp 10261 89
imp 10262 10223
imp 10257 10263
* 51 127
s 10265
+ 10266 1
= 10267 17
imp 10268 89
all 10269
imp 10270 89
= 10267 5
imp 10272 89
all 10273
imp 10274 89
imp 108 10275
imp 10271 10276
all 10277
spec 125 453 3784
spec 10278 395 10279
spec 10264 1969 10280
= 25 17
imp 10282 89
all 10283
imp 10284 89
= 451 750
imp 10286 89
all 10287
imp 10288 89
= 10219 9127
imp 10290 89
all 10291
imp 10292 89
imp 121 10293
imp 274 10294
imp 10289 10295
= 451 757
imp 10297 89
all 10298
imp 10299 89
= 10205 3005
imp 10301 89
all 10302
imp 10303 89
imp 108 10304
imp 301 10305
imp 10300 10306
all 10307
= 10205 148
imp 10309 89
all 10310
imp 10311 89
imp 108 10312
imp 301 10313
imp 1949 10314
all 10315
all 10316
spec 442 51 3784
spec 10317 127 10318
spec 10308 5 10319
spec 10296 5 10320
mp 2243 10321 3784
imp 2936 2265
all 10323
all 10324
= 380 2942
imp 10326 89
all 10327
imp 10328 89
+ 2947 112
= 17 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10329 10335
imp 10336 89
imp 10337 89
imp 10325 10338
imp 10339 89
imp 10340 89
imp 466 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 223
* 5 1469
s 10351
+ 10352 1
= 10353 491
imp 10354 89
all 10355
imp 10356 89
+ 496 10351
= 127 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10357 10363
imp 10364 89
imp 485 10365
imp 895 10366
all 10367
all 10368
imp 10369 989
imp 10370 89
imp 10371 89
imp 466 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 223
all 10381
spec 1388 127 3784
imp 2085 223
imp 1695 10384
imp 108 223
imp 301 10386
all 10387
spec 125 51 3784
spec 10388 450 10389
spec 10385 127 10390
spec 102 51 3784
mp 1695 10391 10392
mp 2243 10393 3784
mp 2230 10383 10394
spec 10382 112 10395
spec 10350 5 10396
mp 2218 10397 3784
mp 301 10322 10398
spec 92 5 3784
mp 10285 10399 10400
mp 10252 10281 10401
= 395 1969
= 8757 1
imp 10404 10262
spec 110 395 3784
spec 10405 1969 10406
spec 9750 5 9751
mp 10403 10407 10408
mp 10248 10402 10409
mp 10209 10244 10410
mp 10177 10203 10411
= 169 1414
imp 10413 89
all 10414
imp 10415 89
imp 10416 1266
all 10417
all 10418
* 127 757
s 10420
+ 10421 1
s 1001
* 10423 5
s 10424
= 10422 10425
imp 10426 89
all 10427
imp 10428 89
* 1 10425
+ 10430 10420
= 17 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 10429 10436
imp 10437 89
imp 10438 89
imp 10419 10439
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
= 169 1478
imp 10451 89
all 10452
imp 10453 89
imp 10454 2265
all 10455
all 10456
* 359 902
s 10458
+ 10459 1
s 2940
* 10461 5
s 10462
= 10460 10463
imp 10464 89
all 10465
imp 10466 89
* 1 10463
+ 10468 10458
= 17 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10467 10474
imp 10475 89
imp 10476 89
imp 10457 10477
imp 10478 89
imp 10479 89
imp 466 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 2292 10187
imp 10488 10489
imp 10000 10490
imp 1451 10491
= 169 1417
imp 10493 89
all 10494
imp 10495 89
imp 10496 10366
all 10497
all 10498
s 1414
* 10500 5
s 10501
= 358 10502
imp 10503 89
all 10504
imp 10505 89
* 1 10502
+ 10507 127
= 17 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10506 10513
imp 10514 89
imp 10515 89
imp 10499 10516
imp 10517 89
imp 10518 89
imp 466 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 2936 10366
all 10528
all 10529
imp 10530 10338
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
imp 10527 10542
imp 3095 10543
imp 2670 10544
all 10545
= 169 3490
imp 10547 89
all 10548
imp 10549 89
* 5 1390
s 10551
+ 10552 1
= 10553 491
imp 10554 89
all 10555
imp 10556 89
+ 496 10551
= 127 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
imp 485 10565
imp 10550 10566
all 10567
all 10568
s 1478
* 10570 5
s 10571
= 358 10572
imp 10573 89
all 10574
imp 10575 89
* 1 10572
+ 10577 127
= 17 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10576 10583
imp 10584 89
imp 10585 89
imp 10569 10586
imp 10587 89
imp 10588 89
imp 466 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 1162 10566
all 10598
all 10599
imp 10600 1197
imp 10601 89
imp 10602 89
imp 466 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 108
imp 10597 10612
imp 10009 10613
imp 4227 10614
all 10615
all 10616
* 5 1648
s 10618
+ 10619 1
= 10620 491
imp 10621 89
all 10622
imp 10623 89
+ 496 10618
= 127 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10624 10630
imp 10631 89
imp 485 10632
imp 1585 10633
all 10634
all 10635
imp 10636 2207
imp 10637 89
imp 10638 89
imp 466 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 1162 10633
all 10648
all 10649
imp 10650 1197
imp 10651 89
imp 10652 89
imp 466 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 108
imp 10647 10662
imp 132 10663
imp 4373 10664
all 10665
all 10666
all 10667
spec 2238 127 3784
spec 10668 231 10669
spec 10617 17 10670
spec 10546 1969 10671
spec 10492 1 10672
mp 2230 10673 10394
mp 430 10674 3784
* 112 902
s 10676
+ 10677 1
= 10678 10463
imp 10679 89
all 10680
imp 10681 89
+ 10468 10676
= 17 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 10682 10688
imp 10689 89
imp 10690 89
imp 10457 10691
imp 10692 89
imp 10693 89
imp 466 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10349 10702
imp 1005 10366
all 10704
all 10705
* 112 935
s 10707
+ 10708 1
= 10709 1014
imp 10710 89
all 10711
imp 10712 89
+ 1019 10707
= 17 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10713 10719
imp 10720 89
imp 10721 89
imp 10706 10722
imp 10723 89
imp 10724 89
imp 466 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10380 10733
all 10734
spec 1042 127 3784
spec 10735 112 10736
spec 10703 5 10737
mp 2218 10738 3784
mp 10450 10675 10739
mp 2023 10740 3784
mp 10173 10412 10741
intro 10742
intro 10743
intro 10744
intro 10745
gen 10746
gen 10747
gen 10748
gen 10749
gen 10750
mp 3091 10167 10751
intro 10752
imp 1689 191
= 1754 0
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 1753 10759
imp 10760 89
imp 1695 10761
imp 10762 89
imp 10754 10763
imp 10764 89
imp 10765 191
spec 2495 450 3784
spec 10766 1 10767
imp 1689 104
= 2740 5
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 2739 10774
imp 10775 89
imp 1695 10776
imp 10777 89
imp 10769 10778
imp 10779 89
imp 268 1900
* 112 0
+ 10782 1
= 10783 359
imp 10784 89
imp 278 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 274 10790
imp 10791 89
imp 10781 10792
imp 10793 89
= 1507 750
imp 10795 89
imp 394 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 610 10801
imp 10802 89
imp 1506 10803
imp 10804 89
= 396 750
imp 10806 89
imp 394 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 610 10812
imp 10813 89
imp 7050 10814
imp 10815 89
imp 10816 402
imp 10805 10817
= 8758 757
imp 10819 89
imp 7084 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 2230 10825
imp 10826 89
imp 8756 10827
imp 10828 89
= 7086 757
imp 10830 89
imp 7084 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 2230 10836
imp 10837 89
imp 7080 10838
imp 10839 89
imp 10840 104
imp 10829 10841
all 10842
= 1070 902
imp 10844 89
imp 278 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 274 10850
imp 10851 89
imp 1069 10852
imp 10853 89
imp 10854 104
imp 1838 10855
all 10856
all 10857
spec 1086 127 3784
spec 10858 17 10859
spec 10843 5 10860
spec 10818 0 10861
mp 2463 10862 3784
* 17 0
+ 10864 127
= 10865 127
imp 10866 89
imp 3075 10867
imp 10868 89
imp 1328 1900
* 127 0
+ 10871 1
= 10872 750
imp 10873 89
imp 394 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 610 10879
imp 10880 89
imp 10870 10881
imp 10882 89
imp 10787 10883
imp 10809 10829
all 10885
= 254 757
imp 10887 89
imp 253 10888
imp 10889 89
imp 10890 1838
all 10891
all 10892
spec 295 127 3784
spec 10893 17 10894
spec 10886 0 10895
spec 10884 127 10896
mp 3075 3784 3784
+ 10782 359
= 10899 1
+ 0 127
spec 3 127 3784
+ 1 359
= 10899 10903
mul0 17
law 10905
refl 10865
law 10907
subst 10904 10864 0 10906 10908
subst 10900 10901 127 10902 10909
mp 10866 10898 10910
intro 10911
mp 10869 10897 10912
mp 10794 10863 10913
subst 10780 5 0 10914 3784
mp 10765 10768 10915
intro 10916
intro 10917
intro 10918
intro 10919
gen 10920
gen 10921
gen 10922
gen 10923
gen 10924
mp 3082 10753 10925
intro 10926
imp 268 89
mp 2889 3784 3784
intro 10929
intro 10930
mp 2891 3784 10931
intro 10932
dne 10933
mp 2886 3784 3784
intro 10935
intro 10936
mp 2888 10934 10937
intro 10938
dne 10939
mp 2881 3784 3784
intro 10941
intro 10942
mp 2885 10940 10943
intro 10944
dne 10945
mp 2551 10946 3784
mp 269 10947 3784
intro 10948
imp 614 1766
imp 848 10950
spec 214 17 3784
spec 10951 51 10952
mp 1953 10953 3784
= 0 17
imp 10955 89
= 2 112
imp 10957 89
all 10958
imp 10959 89
spec 7021 17 7022
spec 97 17 3784
mp 10960 10961 10962
subst 191 0 17 3784 4092
mp 268 3784 10964
intro 10965
mp 10956 10963 10966
mp 274 10954 10967
mp 2551 10949 10968
mp 191 3784 10969
intro 10970
mp 2878 3784 3784
intro 10972
intro 10973
mp 2891 3784 10974
intro 10975
dne 10976
mp 268 10977 3784
mp 269 10978 3784
mp 191 3784 10979
intro 10980
mp 10928 10971 10981
intro 10982
dne 10983
intro 10984
intro 10985
intro 10986
gen 10987
gen 10988
gen 10989
mp 3071 10927 10990
intro 10991
mp 3040 3784 3784
intro 10993
intro 10994
mp 3042 3784 10995
intro 10996
dne 10997
mp 3037 3784 3784
intro 10999
intro 11000
mp 3039 10998 11001
intro 11002
dne 11003
mp 3015 3784 3784
intro 11005
intro 11006
mp 3036 11004 11007
intro 11008
dne 11009
mp 2545 11010 3784
mp 3011 11011 3784
mp 268 11012 3784
mp 269 11013 3784
mp 2594 3784 11014
intro 11015
* 757 1
= 11017 935
subst 311 17 0 3784 4693
* 757 0
= 11020 1
subst 2589 902 0 3784 6816
mul0 750
law 11023
subst 11021 0 902 11022 11024
subst 11018 0 17 11019 11025
mp 3010 3784 3784
intro 11027
intro 11028
mp 3039 10998 11029
intro 11030
dne 11031
mp 1328 11032 3784
subst 104 3008 902 11026 11033
mp 2594 3784 11034
intro 11035
mp 3011 11016 11036
intro 11037
dne 11038
mp 2594 3784 11039
intro 11040
* 902 1
= 11042 935
refl 5
law 11044
subst 331 5 0 3784 11045
* 902 0
= 11047 1
mul0 757
law 11049
subst 11048 0 902 11022 11050
subst 11043 0 5 11046 11051
mp 3007 3784 3784
intro 11053
intro 11054
mp 3042 3784 11055
intro 11056
dne 11057
mp 1446 11058 3784
subst 104 3005 902 11052 11059
mp 2594 3784 11060
intro 11061
mp 2545 11041 11062
intro 11063
dne 11064
intro 11065
intro 11066
mp 3013 3784 11067
mp 3034 3784 3784
intro 11069
intro 11070
mp 3036 11004 11071
intro 11072
dne 11073
mp 3019 3784 3784
intro 11075
intro 11076
mp 3033 11074 11077
intro 11078
dne 11079
mp 2545 11080 3784
mp 3011 11081 3784
mp 268 11082 3784
mp 2776 11083 3784
mp 2599 3784 11084
intro 11085
= 0 51
= 219 51
imp 11088 89
all 11089
imp 11090 89
imp 223 7019
spec 189 0 3784
spec 11092 51 11093
spec 229 0 3784
mp 11091 11094 11095
imp 1689 269
= 2740 0
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 2739 11102
imp 11103 89
imp 1695 11104
imp 11105 89
imp 11097 11106
imp 11107 89
spec 10766 5 10767
imp 1689 402
= 2722 5
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 2721 11115
imp 11116 89
imp 1695 11117
imp 11118 89
imp 11110 11119
imp 11120 89
subst 11121 112 0 3784 3784
mp 11108 11109 11122
subst 331 5 0 11123 11045
subst 2531 5 51 3784 11124
mp 11087 11096 11125
intro 11126
dne 11127
mp 2599 3784 11128
intro 11129
mp 3011 11086 11130
intro 11131
dne 11132
mp 2599 3784 11133
intro 11134
= 11042 902
subst 331 5 51 3784 11045
spec 53 757 3784
subst 11136 51 5 11137 11138
subst 104 3005 757 11139 11059
mp 2599 3784 11140
intro 11141
mp 2545 11135 11142
intro 11143
dne 11144
intro 11145
intro 11146
mp 3017 3784 11147
mp 3031 3784 3784
intro 11149
intro 11150
mp 3033 11074 11151
intro 11152
dne 11153
mp 3023 3784 3784
intro 11155
intro 11156
mp 3030 11154 11157
intro 11158
dne 11159
mp 2545 11160 3784
mp 3011 11161 3784
mp 2551 11162 3784
mp 269 11163 3784
mp 2604 3784 11164
intro 11165
= 11017 757
subst 311 17 51 3784 4693
spec 53 750 3784
subst 11167 51 17 11168 11169
subst 104 3008 750 11170 11033
mp 2604 3784 11171
intro 11172
mp 3011 11166 11173
intro 11174
dne 11175
mp 2604 3784 11176
intro 11177
imp 1689 268
= 2722 0
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 2721 11184
imp 11185 89
imp 1695 11186
imp 11187 89
imp 11179 11188
imp 11189 89
spec 10766 17 10767
imp 1689 1766
= 1701 5
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 1699 11197
imp 11198 89
imp 1695 11199
imp 11200 89
imp 11192 11201
imp 11202 89
subst 11203 127 0 3784 3784
mp 11190 11191 11204
subst 311 17 0 11205 4693
subst 2531 17 51 3784 11206
mp 11087 11096 11207
intro 11208
dne 11209
mp 2604 3784 11210
intro 11211
mp 2545 11178 11212
intro 11213
dne 11214
intro 11215
intro 11216
mp 3021 3784 11217
mp 3028 3784 3784
intro 11219
intro 11220
mp 3030 11154 11221
intro 11222
dne 11223
mp 2545 11224 3784
mp 3011 11225 3784
mp 2551 11226 3784
mp 2776 11227 3784
mp 3024 3784 11228
intro 11229
mp 3024 3784 11128
intro 11231
mp 3011 11230 11232
intro 11233
dne 11234
mp 3024 3784 11235
intro 11236
mp 3024 3784 11210
intro 11238
mp 2545 11237 11239
intro 11240
dne 11241
intro 11242
intro 11243
mp 3026 11218 11244
intro 11245
mp 3046 11148 11246
intro 11247
mp 3049 11068 11248
intro 11249
intro 11250
intro 11251
intro 11252
intro 11253
gen 11254
gen 11255
gen 11256
gen 11257
gen 11258
gen 11259
gen 11260
gen 11261
gen 11262
mp 3065 10992 11263
intro 11264
spec 2182 1 3784
= 51 0
imp 268 11267
* 112 51
+ 11269 1
= 11270 127
imp 11271 89
imp 278 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 274 11277
imp 11278 89
imp 11268 11279
imp 11280 89
imp 400 89
all 11282
imp 11283 89
imp 610 11284
imp 11285 89
imp 7050 11286
imp 11287 89
imp 11288 402
imp 1518 11289
= 7086 750
imp 11291 89
imp 7084 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 2230 11297
imp 11298 89
imp 7080 11299
imp 11300 89
imp 11301 104
imp 8769 11302
all 11303
= 1070 757
imp 11305 89
imp 278 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 274 11311
imp 11312 89
imp 1069 11313
imp 11314 89
imp 11315 104
imp 8813 11316
all 11317
all 11318
spec 1086 112 3784
spec 11319 17 11320
spec 11304 5 11321
spec 11290 51 11322
mp 291 11323 3784
* 17 51
+ 11325 0
= 11326 112
imp 11327 89
imp 274 11328
imp 11329 89
imp 1328 11267
* 127 51
+ 11332 1
= 11333 359
imp 11334 89
imp 394 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 610 11340
imp 11341 89
imp 11331 11342
imp 11343 89
imp 11274 11344
imp 400 8769
all 11346
= 254 750
imp 11348 89
imp 253 11349
imp 11350 89
imp 11351 8813
all 11352
all 11353
spec 295 112 3784
spec 11354 17 11355
spec 11347 51 11356
spec 11345 0 11357
imp 10053 223
spec 9228 127 9230
spec 11359 17 11360
mp 2967 11361 3784
mp 274 3784 11362
+ 11269 0
= 11364 1
imp 10053 9140
imp 3482 11366
= 358 1480
imp 11368 89
all 11369
imp 11370 89
+ 1485 127
= 17 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11371 11377
imp 11378 89
imp 11379 89
imp 1476 11380
imp 11381 89
imp 11382 89
imp 466 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 10109 104
imp 11391 11392
all 11393
spec 6991 127 6992
spec 11394 112 11395
spec 11367 17 11396
= 3458 7864
imp 11398 89
all 11399
imp 11400 89
+ 7869 757
= 17 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 11401 11407
imp 11408 89
imp 11409 89
imp 7862 11410
imp 11411 89
imp 11412 89
imp 466 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
subst 11421 359 127 3784 3784
mp 3457 11397 11422
mp 2967 11423 3784
subst 4391 112 17 11424 9846
add0 17
law 11426
= 11364 9833
spec 53 17 3784
refl 11326
law 11430
subst 11428 11325 17 11429 11431
subst 11365 9467 17 11427 11432
subst 11365 17 112 11425 11433
mp 11327 11363 11434
intro 11435
mp 11330 11358 11436
mp 11281 11324 11437
subst 10780 5 51 11438 3784
mp 2181 11266 11439
intro 11440
intro 11441
intro 11442
intro 11443
intro 11444
gen 11445
gen 11446
gen 11447
gen 11448
gen 11449
gen 11450
mp 2978 11265 11451
intro 11452
mp 2883 3784 3784
intro 11454
intro 11455
mp 2885 10940 11456
intro 11457
dne 11458
mp 2551 11459 3784
mp 2776 11460 3784
subst 104 51 17 11168 11461
intro 11462
mp 2551 11463 10968
mp 331 3784 11464
intro 11465
mp 2880 3784 3784
intro 11467
intro 11468
mp 2888 10934 11469
intro 11470
dne 11471
mp 268 11472 3784
mp 2776 11473 3784
subst 104 0 17 11019 11474
mp 331 3784 11475
intro 11476
mp 10928 11466 11477
intro 11478
dne 11479
intro 11480
intro 11481
intro 11482
gen 11483
gen 11484
gen 11485
mp 2898 11453 11486
intro 11487
spec 4153 1 4154
= 4170 1390
imp 11490 89
imp 2674 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 2670 11496
imp 11497 89
imp 4169 11498
imp 11499 89
imp 11500 89
all 11501
= 254 1648
imp 11503 89
imp 253 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 301 11509
imp 11510 89
imp 297 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
spec 309 1416 3784
spec 11516 359 11517
imp 4222 191
* 902 5
+ 11520 1
= 11521 1390
imp 11522 89
imp 4231 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 4227 11528
imp 11529 89
imp 11519 11530
imp 11531 89
imp 11532 89
all 11533
spec 11516 750 11517
= 750 112
= 757 127
* 3176 5
= 127 11538
imp 268 11539
* 3130 1
= 127 11541
imp 1328 11542
= 127 3246
imp 269 11544
imp 191 11545
imp 3011 11546
imp 10928 11547
imp 2776 4672
imp 191 11549
imp 3011 11550
imp 10928 11551
imp 269 8668
imp 1131 11553
imp 3011 11554
imp 10928 11555
= 127 1639
imp 2776 11557
imp 1131 11558
imp 3011 11559
imp 10928 11560
imp 11561 89
imp 11556 11562
imp 11563 89
imp 11564 89
imp 11552 11565
imp 11566 89
imp 11567 89
imp 11548 11568
imp 11569 89
imp 11570 89
imp 11543 11571
imp 11572 89
imp 11573 89
imp 11540 11574
imp 11575 89
* 3176 1
= 757 11577
imp 1328 11578
* 3130 5
= 757 11580
imp 268 11581
= 757 3246
imp 191 11583
imp 269 11584
imp 10928 11585
imp 3011 11586
= 757 3176
imp 1131 11588
imp 269 11589
imp 10928 11590
imp 3011 11591
= 757 3130
imp 191 11593
imp 2776 11594
imp 10928 11595
imp 3011 11596
= 757 1639
imp 1131 11598
imp 2776 11599
imp 10928 11600
imp 3011 11601
imp 11602 89
imp 11597 11603
imp 11604 89
imp 11605 89
imp 11592 11606
imp 11607 89
imp 11608 89
imp 11587 11609
imp 11610 89
imp 11611 89
imp 11582 11612
imp 11613 89
imp 11614 89
imp 11579 11615
imp 11616 89
= 3176 3130
= 3246 3176
* 3246 5
= 902 11620
imp 1446 11621
* 3176 17
= 902 11623
imp 1328 11624
= 902 3168
imp 269 11626
imp 268 11627
imp 3011 11628
imp 2545 11629
= 902 3246
imp 2776 11631
imp 268 11632
imp 3011 11633
imp 2545 11634
= 902 3176
imp 269 11636
imp 2551 11637
imp 3011 11638
imp 2545 11639
= 902 3130
imp 2776 11641
imp 2551 11642
imp 3011 11643
imp 2545 11644
imp 11645 89
imp 11640 11646
imp 11647 89
imp 11648 89
imp 11635 11649
imp 11650 89
imp 11651 89
imp 11630 11652
imp 11653 89
imp 11654 89
imp 11625 11655
imp 11656 89
imp 11657 89
imp 11622 11658
imp 11659 89
* 3246 17
= 1 11661
imp 1328 11662
= 1 11538
imp 1446 11664
imp 268 6029
imp 269 11666
imp 2545 11667
imp 3011 11668
imp 2551 5832
imp 269 11670
imp 2545 11671
imp 3011 11672
imp 268 5623
imp 2776 11674
imp 2545 11675
imp 3011 11676
imp 2551 5418
imp 2776 11678
imp 2545 11679
imp 3011 11680
imp 11681 89
imp 11677 11682
imp 11683 89
imp 11684 89
imp 11673 11685
imp 11686 89
imp 11687 89
imp 11669 11688
imp 11689 89
imp 11690 89
imp 11665 11691
imp 11692 89
imp 11693 89
imp 11663 11694
imp 11695 89
= 902 1
imp 11696 11697
imp 11660 11698
imp 1899 11699
imp 1953 11700
imp 11619 11701
= 3168 3246
* 3168 17
= 5 11704
imp 1445 11705
* 3246 112
= 5 11707
imp 1446 11708
= 5 4489
imp 268 11710
imp 1328 11711
imp 2545 11712
imp 2544 11713
= 5 3168
imp 2551 11715
imp 1328 11716
imp 2545 11717
imp 2544 11718
= 5 3246
imp 268 11720
imp 2557 11721
imp 2545 11722
imp 2544 11723
= 5 3176
imp 2551 11725
imp 2557 11726
imp 2545 11727
imp 2544 11728
imp 11729 89
imp 11724 11730
imp 11731 89
imp 11732 89
imp 11719 11733
imp 11734 89
imp 11735 89
imp 11714 11736
imp 11737 89
imp 11738 89
imp 11709 11739
imp 11740 89
imp 11741 89
imp 11706 11742
imp 11743 89
* 3168 112
= 1 11745
imp 1446 11746
imp 1445 11662
imp 1328 6200
imp 268 11749
imp 2544 11750
imp 2545 11751
imp 2557 6029
imp 268 11753
imp 2544 11754
imp 2545 11755
imp 1328 5832
imp 2551 11757
imp 2544 11758
imp 2545 11759
imp 2557 5623
imp 2551 11761
imp 2544 11762
imp 2545 11763
imp 11764 89
imp 11760 11765
imp 11766 89
imp 11767 89
imp 11756 11768
imp 11769 89
imp 11770 89
imp 11752 11771
imp 11772 89
imp 11773 89
imp 11748 11774
imp 11775 89
imp 11776 89
imp 11747 11777
imp 11778 89
imp 11779 104
imp 11744 11780
imp 1953 11781
imp 2008 11782
imp 11703 11783
all 11784
= 4489 3168
* 4489 17
= 5 11787
imp 2665 11788
* 3168 127
= 5 11790
imp 1445 11791
= 5 3223
imp 268 11793
imp 1446 11794
imp 2544 11795
imp 8089 11796
imp 2551 11710
imp 1446 11798
imp 2544 11799
imp 8089 11800
imp 268 11715
imp 7914 11802
imp 2544 11803
imp 8089 11804
imp 2551 11720
imp 7914 11806
imp 2544 11807
imp 8089 11808
imp 11809 89
imp 11805 11810
imp 11811 89
imp 11812 89
imp 11801 11813
imp 11814 89
imp 11815 89
imp 11797 11816
imp 11817 89
imp 11818 89
imp 11792 11819
imp 11820 89
imp 11821 89
imp 11789 11822
imp 11823 89
* 4489 127
= 1 11825
imp 1445 11826
= 1 11704
imp 2665 11828
= 1 3223
imp 1446 11830
imp 268 11831
imp 8089 11832
imp 2544 11833
imp 7914 6200
imp 268 11835
imp 8089 11836
imp 2544 11837
imp 1446 6029
imp 2551 11839
imp 8089 11840
imp 2544 11841
imp 7914 5832
imp 2551 11843
imp 8089 11844
imp 2544 11845
imp 11846 89
imp 11842 11847
imp 11848 89
imp 11849 89
imp 11838 11850
imp 11851 89
imp 11852 89
imp 11834 11853
imp 11854 89
imp 11855 89
imp 11829 11856
imp 11857 89
imp 11858 89
imp 11827 11859
imp 11860 89
imp 11861 104
imp 11824 11862
imp 1953 11863
imp 2248 11864
imp 11786 11865
all 11866
all 11867
= 3223 4489
* 3223 17
= 5 11870
imp 4222 11871
* 4489 112
= 5 11873
imp 2665 11874
= 5 4636
imp 268 11876
imp 1328 11877
imp 8089 11878
imp 8134 11879
imp 2551 11793
imp 1328 11881
imp 8089 11882
imp 8134 11883
imp 2557 11711
imp 8089 11885
imp 8134 11886
imp 2557 11716
imp 8089 11888
imp 8134 11889
imp 11890 89
imp 11887 11891
imp 11892 89
imp 11893 89
imp 11884 11894
imp 11895 89
imp 11896 89
imp 11880 11897
imp 11898 89
imp 11899 89
imp 11875 11900
imp 11901 89
imp 11902 89
imp 11872 11903
imp 11904 89
* 3223 112
= 1 11906
imp 2665 11907
= 1 11787
imp 4222 11909
= 1 4636
imp 1328 11911
imp 268 11912
imp 8134 11913
imp 8089 11914
imp 2557 11830
imp 268 11916
imp 8134 11917
imp 8089 11918
imp 2551 11749
imp 8134 11920
imp 8089 11921
imp 2551 11753
imp 8134 11923
imp 8089 11924
imp 11925 89
imp 11922 11926
imp 11927 89
imp 11928 89
imp 11919 11929
imp 11930 89
imp 11931 89
imp 11915 11932
imp 11933 89
imp 11934 89
imp 11910 11935
imp 11936 89
imp 11937 89
imp 11908 11938
imp 11939 89
imp 11940 104
imp 11905 11941
imp 1953 11942
imp 2008 11943
imp 11869 11944
all 11945
all 11946
all 11947
= 4636 3223
* 4636 17
= 5 11950
imp 2979 11951
= 5 11906
imp 1446 11953
= 5 4872
imp 268 11955
imp 1328 11956
imp 2545 11957
imp 8165 11958
imp 2551 11876
imp 1328 11960
imp 2545 11961
imp 8165 11962
imp 2557 11794
imp 2545 11964
imp 8165 11965
imp 2557 11798
imp 2545 11967
imp 8165 11968
imp 11969 89
imp 11966 11970
imp 11971 89
imp 11972 89
imp 11963 11973
imp 11974 89
imp 11975 89
imp 11959 11976
imp 11977 89
imp 11978 89
imp 11954 11979
imp 11980 89
imp 11981 89
imp 11952 11982
imp 11983 89
* 4636 112
= 1 11985
imp 1446 11986
= 1 11870
imp 2979 11988
= 1 4872
imp 1328 11990
imp 268 11991
imp 8165 11992
imp 2545 11993
imp 2557 11911
imp 268 11995
imp 8165 11996
imp 2545 11997
imp 1328 11830
imp 2551 11999
imp 8165 12000
imp 2545 12001
imp 2557 6200
imp 2551 12003
imp 8165 12004
imp 2545 12005
imp 12006 89
imp 12002 12007
imp 12008 89
imp 12009 89
imp 11998 12010
imp 12011 89
imp 12012 89
imp 11994 12013
imp 12014 89
imp 12015 89
imp 11989 12016
imp 12017 89
imp 12018 89
imp 11987 12019
imp 12020 89
imp 12021 104
imp 11984 12022
imp 1953 12023
imp 2008 12024
imp 11949 12025
all 12026
all 12027
all 12028
all 12029
= 4872 4636
* 4872 17
= 5 12032
imp 1445 12033
= 5 11985
imp 1446 12035
= 5 5028
imp 268 12037
imp 1328 12038
imp 2545 12039
imp 2544 12040
imp 2551 11955
imp 1328 12042
imp 2545 12043
imp 2544 12044
imp 2557 11877
imp 2545 12046
imp 2544 12047
imp 2557 11881
imp 2545 12049
imp 2544 12050
imp 12051 89
imp 12048 12052
imp 12053 89
imp 12054 89
imp 12045 12055
imp 12056 89
imp 12057 89
imp 12041 12058
imp 12059 89
imp 12060 89
imp 12036 12061
imp 12062 89
imp 12063 89
imp 12034 12064
imp 12065 89
* 4872 112
= 1 12067
imp 1446 12068
= 1 11950
imp 1445 12070
= 1 5028
imp 1328 12072
imp 268 12073
imp 2544 12074
imp 2545 12075
imp 2557 11990
imp 268 12077
imp 2544 12078
imp 2545 12079
imp 2551 11912
imp 2544 12081
imp 2545 12082
imp 2551 11916
imp 2544 12084
imp 2545 12085
imp 12086 89
imp 12083 12087
imp 12088 89
imp 12089 89
imp 12080 12090
imp 12091 89
imp 12092 89
imp 12076 12093
imp 12094 89
imp 12095 89
imp 12071 12096
imp 12097 89
imp 12098 89
imp 12069 12099
imp 12100 89
imp 12101 104
imp 12066 12102
imp 1953 12103
imp 2008 12104
imp 12031 12105
all 12106
all 12107
all 12108
all 12109
all 12110
= 5028 4872
* 5028 17
= 5 12113
imp 1445 12114
= 5 12067
imp 1446 12116
= 5 5209
imp 268 12118
imp 1328 12119
imp 2545 12120
imp 2544 12121
imp 2551 12037
imp 1328 12123
imp 2545 12124
imp 2544 12125
imp 2557 11956
imp 2545 12127
imp 2544 12128
imp 12129 2568
imp 12130 89
imp 12131 89
imp 12126 12132
imp 12133 89
imp 12134 89
imp 12122 12135
imp 12136 89
imp 12137 89
imp 12117 12138
imp 12139 89
imp 12140 89
imp 12115 12141
imp 12142 89
* 5028 112
= 1 12144
imp 1446 12145
= 1 12032
imp 1445 12147
= 1 5209
imp 1328 12149
imp 268 12150
imp 2544 12151
imp 2545 12152
imp 2557 12072
imp 268 12154
imp 2544 12155
imp 2545 12156
imp 2551 11991
imp 2544 12158
imp 2545 12159
imp 12160 2609
imp 12161 89
imp 12162 89
imp 12157 12163
imp 12164 89
imp 12165 89
imp 12153 12166
imp 12167 89
imp 12168 89
imp 12148 12169
imp 12170 89
imp 12171 89
imp 12146 12172
imp 12173 89
imp 12174 104
imp 12143 12175
imp 1953 12176
imp 2008 12177
imp 12112 12178
all 12179
all 12180
all 12181
all 12182
all 12183
all 12184
= 5209 757
* 5209 17
= 5 12187
imp 1445 12188
= 5 5425
imp 268 12190
imp 1328 12191
imp 2545 12192
imp 2544 12193
imp 2551 12118
imp 1328 12195
imp 2545 12196
imp 2544 12197
imp 12198 2571
imp 12199 89
imp 12200 89
imp 12194 12201
imp 12202 89
imp 12203 89
imp 2543 12204
imp 12205 89
imp 12206 89
imp 12189 12207
imp 12208 89
* 5209 112
= 1 12210
imp 1446 12211
= 1 5425
imp 1328 12213
imp 268 12214
imp 2544 12215
imp 2545 12216
imp 2557 12149
imp 268 12218
imp 2544 12219
imp 2545 12220
imp 12221 2612
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
imp 12226 89
imp 2588 12227
imp 12228 89
imp 12229 89
imp 12212 12230
imp 12231 89
imp 12232 104
imp 12209 12233
imp 1953 12234
imp 2008 12235
imp 12186 12236
all 12237
all 12238
all 12239
all 12240
all 12241
all 12242
all 12243
= 5 5630
imp 268 12245
imp 1328 12246
imp 2545 12247
imp 2544 12248
imp 12249 2574
imp 12250 89
imp 12251 89
imp 2543 12252
imp 12253 89
imp 12254 89
imp 2540 12255
imp 12256 89
= 1 5630
imp 1328 12258
imp 268 12259
imp 2544 12260
imp 2545 12261
imp 12262 2615
imp 12263 89
imp 12264 89
imp 2588 12265
imp 12266 89
imp 12267 89
imp 2585 12268
imp 12269 89
imp 12270 104
imp 12257 12271
imp 1953 12272
imp 2008 12273
imp 2537 12274
all 12275
all 12276
all 12277
all 12278
all 12279
all 12280
all 12281
all 12282
spec 2637 3246 3784
spec 12283 3176 12284
spec 12244 3130 12285
spec 12185 1639 12286
spec 12111 112 12287
spec 12030 17 12288
spec 11948 5 12289
spec 11868 1 12290
spec 11785 757 12291
spec 11702 127 12292
mp 11618 12293 3784
= 380 6
imp 12295 89
all 12296
imp 12297 89
imp 12298 121
spec 217 5 3784
spec 12299 51 12300
mp 3001 3784 3784
intro 12302
intro 12303
mp 3003 3784 12304
intro 12305
dne 12306
mp 1695 12307 7946
mp 2739 3784 3784
intro 12309
intro 12310
mp 2999 12308 12311
intro 12312
dne 12313
mp 2739 12301 12314
mp 1899 12294 12315
spec 217 1 3784
spec 216 51 12317
mp 7124 3784 3784
intro 12319
intro 12320
mp 7126 3784 12321
intro 12322
dne 12323
mp 1695 12324 7946
mp 1753 3784 3784
intro 12326
intro 12327
mp 7122 12325 12328
intro 12329
dne 12330
mp 1753 12318 12331
mp 2128 12316 12332
= 757 902
imp 1689 12334
= 1415 450
imp 12336 89
all 12337
imp 12338 89
+ 1700 902
= 12340 935
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 12339 12345
imp 12346 89
imp 1695 12347
imp 12348 89
imp 12335 12349
imp 12350 89
imp 4461 268
* 1416 112
+ 12353 1
= 12354 2764
imp 12355 89
imp 4470 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 4466 12361
imp 12362 89
imp 12352 12363
imp 12364 89
= 5076 1639
imp 12366 89
imp 4470 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 4466 12372
imp 12373 89
imp 5074 12374
imp 12375 89
= 5266 3130
imp 12377 89
imp 5264 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 5260 12383
imp 12384 89
imp 5256 12385
imp 12386 89
= 7322 1639
imp 12388 89
imp 5264 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 5260 12394
imp 12395 89
imp 7320 12396
imp 12397 89
= 1 11620
imp 1446 12399
= 1 11623
imp 1328 12401
imp 269 6029
imp 268 12403
imp 3011 12404
imp 2545 12405
imp 2776 5832
imp 268 12407
imp 3011 12408
imp 2545 12409
imp 269 5623
imp 2551 12411
imp 3011 12412
imp 2545 12413
imp 2776 5418
imp 2551 12415
imp 3011 12416
imp 2545 12417
imp 12418 89
imp 12414 12419
imp 12420 89
imp 12421 89
imp 12410 12422
imp 12423 89
imp 12424 89
imp 12406 12425
imp 12426 89
imp 12427 89
imp 12402 12428
imp 12429 89
imp 12430 89
imp 12400 12431
imp 12432 89
imp 5329 12433
imp 3004 12434
imp 2992 12435
imp 5305 12436
imp 12398 12437
imp 12387 12438
imp 3167 12439
= 5482 3176
imp 12441 89
imp 5480 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 5476 12447
imp 12448 89
imp 5472 12449
imp 12450 89
= 8539 1639
imp 12452 89
imp 5480 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 5476 12458
imp 12459 89
imp 8537 12460
imp 12461 89
imp 1689 4971
= 1754 1469
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 1753 12468
imp 12469 89
imp 1695 12470
imp 12471 89
imp 12463 12472
imp 12473 89
* 3168 5
= 1 12475
imp 1445 12476
= 1 11707
imp 1446 12478
imp 269 6200
imp 1328 12480
imp 2545 12481
imp 2544 12482
imp 2776 6029
imp 1328 12484
imp 2545 12485
imp 2544 12486
imp 269 5832
imp 2557 12488
imp 2545 12489
imp 2544 12490
imp 2776 5623
imp 2557 12492
imp 2545 12493
imp 2544 12494
imp 12495 89
imp 12491 12496
imp 12497 89
imp 12498 89
imp 12487 12499
imp 12500 89
imp 12501 89
imp 12483 12502
imp 12503 89
imp 12504 89
imp 12479 12505
imp 12506 89
imp 12507 89
imp 12477 12508
imp 12509 89
imp 12474 12510
imp 2751 12511
imp 7271 12512
imp 12462 12513
imp 7387 12514
imp 12451 12515
imp 4305 12516
all 12517
= 5687 3246
imp 12519 89
imp 5685 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 5681 12525
imp 12526 89
imp 5677 12527
imp 12528 89
= 7416 3176
imp 12530 89
imp 5685 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 5681 12536
imp 12537 89
imp 7414 12538
imp 12539 89
imp 5676 5471
* 1648 1390
+ 12542 1
= 12543 3130
imp 12544 89
imp 5685 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 5681 12550
imp 12551 89
imp 12541 12552
imp 12553 89
imp 1689 3216
= 1754 1390
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 1753 12560
imp 12561 89
imp 1695 12562
imp 12563 89
imp 12555 12564
imp 12565 89
* 4489 5
= 1 12567
imp 2665 12568
imp 1445 11828
imp 269 11830
imp 268 12571
imp 2544 12572
imp 8089 12573
imp 2776 6200
imp 268 12575
imp 2544 12576
imp 8089 12577
imp 2551 12403
imp 2544 12579
imp 8089 12580
imp 2551 12407
imp 2544 12582
imp 8089 12583
imp 12584 89
imp 12581 12585
imp 12586 89
imp 12587 89
imp 12578 12588
imp 12589 89
imp 12590 89
imp 12574 12591
imp 12592 89
imp 12593 89
imp 12570 12594
imp 12595 89
imp 12596 89
imp 12569 12597
imp 12598 89
imp 12566 12599
imp 5128 12600
imp 5739 12601
imp 12554 12602
imp 12540 12603
imp 12529 12604
imp 4341 12605
all 12606
all 12607
imp 5885 4222
* 2764 902
+ 12610 1
= 12611 3168
imp 12612 89
imp 5894 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 5890 12618
imp 12619 89
imp 12609 12620
imp 12621 89
imp 5885 2665
* 2764 757
+ 12624 1
= 12625 3246
imp 12626 89
imp 5894 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 5890 12632
imp 12633 89
imp 12623 12634
imp 12635 89
* 3223 5
= 1 12637
imp 4222 12638
imp 2665 11909
imp 269 11911
imp 268 12641
imp 8089 12642
imp 8134 12643
imp 2776 11830
imp 268 12645
imp 8089 12646
imp 8134 12647
imp 2551 12480
imp 8089 12649
imp 8134 12650
imp 2551 12484
imp 8089 12652
imp 8134 12653
imp 12654 89
imp 12651 12655
imp 12656 89
imp 12657 89
imp 12648 12658
imp 12659 89
imp 12660 89
imp 12644 12661
imp 12662 89
imp 12663 89
imp 12640 12664
imp 12665 89
imp 12666 89
imp 12639 12667
imp 12668 89
imp 2763 12669
imp 5317 12670
imp 7346 12671
imp 5935 12672
imp 12636 12673
imp 12622 12674
imp 4433 12675
all 12676
all 12677
all 12678
= 2764 0
imp 12680 2979
= 219 1639
imp 12682 89
all 12683
imp 12684 89
= 7 3130
imp 12686 89
all 12687
imp 12688 89
* 1639 935
+ 12690 1
= 12691 4489
imp 12692 89
imp 12689 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12685 12698
imp 12699 89
imp 12681 12700
imp 12701 89
imp 12680 1446
* 1639 359
+ 12704 1
= 12705 3168
imp 12706 89
imp 12689 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12685 12712
imp 12713 89
imp 12703 12714
imp 12715 89
imp 12680 1328
* 1639 127
+ 12718 1
= 12719 3246
imp 12720 89
imp 12689 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12685 12726
imp 12727 89
imp 12717 12728
imp 12729 89
* 4636 5
= 1 12731
imp 2979 12732
imp 1446 11988
imp 269 11990
imp 268 12735
imp 2545 12736
imp 8165 12737
imp 2776 11911
imp 268 12739
imp 2545 12740
imp 8165 12741
imp 2551 12571
imp 2545 12743
imp 8165 12744
imp 2551 12575
imp 2545 12746
imp 8165 12747
imp 12748 89
imp 12745 12749
imp 12750 89
imp 12751 89
imp 12742 12752
imp 12753 89
imp 12754 89
imp 12738 12755
imp 12756 89
imp 12757 89
imp 12734 12758
imp 12759 89
imp 12760 89
imp 12733 12761
imp 12762 89
imp 2763 12763
imp 2751 12764
imp 7400 12765
imp 12730 12766
imp 12716 12767
imp 12702 12768
imp 4525 12769
all 12770
all 12771
all 12772
all 12773
= 1639 0
imp 12775 1445
= 219 3130
imp 12777 89
all 12778
imp 12779 89
= 7 3176
imp 12781 89
all 12782
imp 12783 89
* 3130 750
+ 12785 1
= 12786 3223
imp 12787 89
imp 12784 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12780 12793
imp 12794 89
imp 12776 12795
imp 12796 89
imp 12775 1446
* 3130 359
+ 12799 1
= 12800 4489
imp 12801 89
imp 12784 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12780 12807
imp 12808 89
imp 12798 12809
imp 12810 89
imp 12775 1328
* 3130 127
+ 12813 1
= 12814 3168
imp 12815 89
imp 12784 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12780 12821
imp 12822 89
imp 12812 12823
imp 12824 89
* 4872 5
= 1 12826
imp 1445 12827
imp 1446 12070
imp 269 12072
imp 268 12830
imp 2545 12831
imp 2544 12832
imp 2776 11990
imp 268 12834
imp 2545 12835
imp 2544 12836
imp 2551 12641
imp 2545 12838
imp 2544 12839
imp 2551 12645
imp 2545 12841
imp 2544 12842
imp 12843 89
imp 12840 12844
imp 12845 89
imp 12846 89
imp 12837 12847
imp 12848 89
imp 12849 89
imp 12833 12850
imp 12851 89
imp 12852 89
imp 12829 12853
imp 12854 89
imp 12855 89
imp 12828 12856
imp 12857 89
imp 2763 12858
imp 2751 12859
imp 2733 12860
imp 12825 12861
imp 12811 12862
imp 12797 12863
imp 5371 12864
all 12865
all 12866
all 12867
all 12868
all 12869
= 2640 4646
imp 12871 89
all 12872
imp 12873 89
+ 4651 935
= 17 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12874 12880
imp 12881 89
imp 12882 89
imp 4643 12883
imp 12884 89
imp 12885 89
imp 466 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
* 5028 5
= 1 12895
imp 1445 12896
imp 1446 12147
imp 269 12149
imp 268 12899
imp 2545 12900
imp 2544 12901
imp 2776 12072
imp 268 12903
imp 2545 12904
imp 2544 12905
imp 2551 12735
imp 2545 12907
imp 2544 12908
imp 2551 12739
imp 2545 12910
imp 2544 12911
imp 12912 89
imp 12909 12913
imp 12914 89
imp 12915 89
imp 12906 12916
imp 12917 89
imp 12918 89
imp 12902 12919
imp 12920 89
imp 12921 89
imp 12898 12922
imp 12923 89
imp 12924 89
imp 12897 12925
imp 12926 89
imp 2763 12927
imp 2751 12928
imp 2733 12929
imp 4905 12930
imp 4894 12931
imp 4755 12932
imp 12894 12933
all 12934
all 12935
all 12936
all 12937
all 12938
all 12939
* 5209 5
= 1 12941
imp 1445 12942
= 1 12113
imp 1446 12944
imp 269 12213
imp 268 12946
imp 2545 12947
imp 2544 12948
imp 2776 12149
imp 268 12950
imp 2545 12951
imp 2544 12952
imp 2551 12830
imp 2545 12954
imp 2544 12955
imp 2551 12834
imp 2545 12957
imp 2544 12958
imp 12959 89
imp 12956 12960
imp 12961 89
imp 12962 89
imp 12953 12963
imp 12964 89
imp 12965 89
imp 12949 12966
imp 12967 89
imp 12968 89
imp 12945 12969
imp 12970 89
imp 12971 89
imp 12943 12972
imp 12973 89
imp 2763 12974
imp 2751 12975
imp 2733 12976
imp 5061 12977
imp 5050 12978
imp 4883 12979
imp 2664 12980
all 12981
all 12982
all 12983
all 12984
all 12985
all 12986
all 12987
spec 12988 1416 3784
spec 12940 935 12989
spec 12870 112 12990
spec 12774 17 12991
spec 12679 902 12992
spec 12608 5 12993
spec 12518 1 12994
spec 12440 757 12995
mp 4458 12996 3784
mp 12376 12997 3784
mp 12365 12998 3784
mp 5115 12999 3784
mp 3004 13000 3784
mp 7127 13001 3784
mp 12351 13002 3784
mp 11617 12333 13003
= 5090 1390
imp 13005 89
imp 4470 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 4466 13011
imp 13012 89
imp 5088 13013
imp 13014 89
= 5280 1648
imp 13016 89
imp 5264 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 5260 13022
imp 13023 89
imp 5278 13024
imp 13025 89
imp 7229 11696
imp 2992 13027
imp 3004 13028
imp 13026 13029
imp 12387 13030
imp 12398 13031
imp 3167 13032
= 5496 2764
imp 13034 89
imp 5480 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 5476 13040
imp 13041 89
imp 5494 13042
imp 13043 89
imp 1446 12476
imp 268 12480
imp 2544 13046
imp 2545 13047
imp 268 12484
imp 2544 13049
imp 2545 13050
imp 2551 12488
imp 2544 13052
imp 2545 13053
imp 2551 12492
imp 2544 13055
imp 2545 13056
imp 13057 89
imp 13054 13058
imp 13059 89
imp 13060 89
imp 13051 13061
imp 13062 89
imp 13063 89
imp 13048 13064
imp 13065 89
imp 13066 89
imp 11748 13067
imp 13068 89
imp 13069 89
imp 13045 13070
imp 13071 89
imp 4970 13072
imp 5128 13073
imp 2992 13074
imp 13044 13075
imp 12451 13076
imp 7387 13077
imp 4305 13078
all 13079
imp 5676 2979
* 1648 935
+ 13082 1
= 13083 1639
imp 13084 89
imp 5685 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 5681 13090
imp 13091 89
imp 13081 13092
imp 13093 89
imp 1445 12568
imp 8089 12572
imp 2544 13096
imp 8089 12576
imp 2544 13098
imp 8089 12579
imp 2544 13100
imp 8089 12582
imp 2544 13102
imp 13103 89
imp 13101 13104
imp 13105 89
imp 13106 89
imp 13099 13107
imp 13108 89
imp 13109 89
imp 13097 13110
imp 13111 89
imp 13112 89
imp 11829 13113
imp 13114 89
imp 13115 89
imp 13095 13116
imp 13117 89
imp 5140 13118
imp 5317 13119
imp 2733 13120
imp 13094 13121
imp 12529 13122
imp 12540 13123
imp 4341 13124
all 13125
all 13126
= 5924 3130
imp 13128 89
imp 5894 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 5890 13134
imp 13135 89
imp 5922 13136
imp 13137 89
imp 2665 12638
imp 8134 12642
imp 8089 13140
imp 8134 12646
imp 8089 13142
imp 8134 12649
imp 8089 13144
imp 8134 12652
imp 8089 13146
imp 13147 89
imp 13145 13148
imp 13149 89
imp 13150 89
imp 13143 13151
imp 13152 89
imp 13153 89
imp 13141 13154
imp 13155 89
imp 13156 89
imp 11910 13157
imp 13158 89
imp 13159 89
imp 13139 13160
imp 13161 89
imp 2763 13162
imp 5533 13163
imp 5739 13164
imp 13138 13165
imp 12622 13166
imp 12636 13167
imp 4433 13168
all 13169
all 13170
all 13171
imp 12680 4222
* 1639 902
+ 13174 1
= 13175 3168
imp 13176 89
imp 12689 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 12685 13182
imp 13183 89
imp 13173 13184
imp 13185 89
= 12705 4489
imp 13187 89
imp 12689 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 12685 13193
imp 13194 89
imp 12703 13195
imp 13196 89
= 12719 3176
imp 13198 89
imp 12689 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 12685 13204
imp 13205 89
imp 12717 13206
imp 13207 89
imp 4222 12732
imp 8134 12737
imp 8134 12741
imp 8134 12744
imp 8134 12747
imp 13213 89
imp 13212 13214
imp 13215 89
imp 13216 89
imp 13211 13217
imp 13218 89
imp 13219 89
imp 13210 13220
imp 13221 89
imp 13222 89
imp 12734 13223
imp 13224 89
imp 13225 89
imp 13209 13226
imp 13227 89
imp 2763 13228
imp 2751 13229
imp 7346 13230
imp 13208 13231
imp 13197 13232
imp 13186 13233
imp 4525 13234
all 13235
all 13236
all 13237
all 13238
= 12786 4489
imp 13240 89
imp 12784 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 12780 13246
imp 13247 89
imp 12776 13248
imp 13249 89
= 12800 3223
imp 13251 89
imp 12784 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 12780 13257
imp 13258 89
imp 12798 13259
imp 13260 89
= 12814 3246
imp 13262 89
imp 12784 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 12780 13268
imp 13269 89
imp 12812 13270
imp 13271 89
imp 13272 12861
imp 13261 13273
imp 13250 13274
imp 5371 13275
all 13276
all 13277
all 13278
all 13279
all 13280
imp 4777 12930
imp 5050 13282
imp 3234 13283
imp 12894 13284
all 13285
all 13286
all 13287
all 13288
all 13289
all 13290
imp 4905 12977
imp 5231 13292
imp 4755 13293
imp 2664 13294
all 13295
all 13296
all 13297
all 13298
all 13299
all 13300
all 13301
spec 13302 1416 3784
spec 13291 935 13303
spec 13281 17 13304
spec 13239 112 13305
spec 13172 359 13306
spec 13127 1 13307
spec 13080 5 13308
spec 13033 127 13309
mp 4458 13310 3784
mp 12365 13311 3784
mp 12376 13312 3784
imp 191 2665
+ 970 1
= 13315 1648
imp 13316 89
imp 336 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 223 13322
imp 13323 89
imp 13314 13324
imp 13325 89
= 2640 3684
imp 13327 89
all 13328
imp 13329 89
+ 3689 935
= 17 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13330 13336
imp 13337 89
imp 13338 89
imp 3682 13339
imp 13340 89
imp 13341 89
imp 466 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
= 4245 3142
imp 13351 89
all 13352
imp 13353 89
+ 3147 1416
= 17 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13354 13360
imp 13361 89
imp 13362 89
imp 3137 13363
imp 13364 89
imp 13365 89
imp 466 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
= 380 3142
imp 13375 89
all 13376
imp 13377 89
+ 3147 112
= 17 13379
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 13378 13384
imp 13385 89
imp 13386 89
imp 3137 13387
imp 13388 89
imp 13389 89
imp 466 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
= 757 1
imp 13398 13399
imp 13374 13400
= 358 4280
imp 13402 89
all 13403
imp 13404 89
+ 4285 127
= 17 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 13405 13411
imp 13412 89
imp 13413 89
imp 4276 13414
imp 13415 89
imp 13416 89
imp 466 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
= 380 4280
imp 13426 89
all 13427
imp 13428 89
+ 4285 112
= 17 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13429 13435
imp 13436 89
imp 13437 89
imp 4276 13438
imp 13439 89
imp 13440 89
imp 466 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 104
imp 13425 13450
all 13451
spec 6991 1416 6992
spec 13452 750 13453
spec 13401 935 13454
mp 13350 13455 3784
mp 4458 13456 3784
subst 13326 750 935 13457 3784
mp 13015 13313 13458
mp 7127 13459 3784
mp 3004 13460 3784
mp 7168 13461 3784
mp 11576 13004 13462
mp 11537 3784 13463
intro 13464
gen 13465
mp 7129 7146 13466
intro 13467
dne 13468
mp 11536 3784 13469
intro 13470
gen 13471
mp 7129 7146 13472
intro 13473
dne 13474
mp 4205 3784 13475
intro 13476
gen 13477
mp 11534 11535 13478
intro 13479
dne 13480
mp 4200 3784 13481
intro 13482
gen 13483
mp 11502 11518 13484
intro 13485
dne 13486
intro 13487
intro 13488
intro 13489
intro 13490
intro 13491
intro 13492
gen 13493
gen 13494
gen 13495
gen 13496
gen 13497
gen 13498
gen 13499
mp 1850 11489 13500
intro 13501
intro 13502
intro 13503
gen 13504
gen 13505
gen 13506
gen 13507
gen 13508
gen 13509
gen 13510
gen 13511
mp 2877 11488 13512
intro 13513
mp 2620 3784 3784
intro 13515
intro 13516
mp 2622 3784 13517
intro 13518
dne 13519
mp 2617 3784 3784
intro 13521
intro 13522
mp 2619 13520 13523
intro 13524
dne 13525
mp 2614 3784 3784
intro 13527
intro 13528
mp 2616 13526 13529
intro 13530
dne 13531
mp 2611 3784 3784
intro 13533
intro 13534
mp 2613 13532 13535
intro 13536
dne 13537
mp 2608 3784 3784
intro 13539
intro 13540
mp 2610 13538 13541
intro 13542
dne 13543
mp 2545 13544 3784
mp 2544 13545 3784
mp 2551 13546 3784
mp 2557 13547 3784
subst 1748 1 750 13548 4111
refl 750
law 13550
subst 13399 750 1 13549 13551
mp 2579 3784 3784
intro 13553
intro 13554
mp 2581 3784 13555
intro 13556
dne 13557
mp 2576 3784 3784
intro 13559
intro 13560
mp 2578 13558 13561
intro 13562
dne 13563
mp 2573 3784 3784
intro 13565
intro 13566
mp 2575 13564 13567
intro 13568
dne 13569
mp 2570 3784 3784
intro 13571
intro 13572
mp 2572 13570 13573
intro 13574
dne 13575
mp 2567 3784 3784
intro 13577
intro 13578
mp 2569 13576 13579
intro 13580
dne 13581
mp 2544 13582 3784
mp 2545 13583 3784
mp 2557 13584 3784
mp 2551 13585 3784
subst 402 750 1 13552 13586
intro 13587
mp 2551 13588 10968
mp 104 3784 13589
intro 13590
mp 2598 3784 3784
intro 13592
intro 13593
mp 2613 13532 13594
intro 13595
dne 13596
mp 2545 13597 3784
mp 2544 13598 3784
mp 268 13599 3784
mp 2557 13600 3784
subst 1748 1 902 13601 4111
subst 2589 902 757 3784 6816
subst 11697 902 1 13602 13603
mp 2562 3784 3784
intro 13605
intro 13606
mp 2569 13576 13607
intro 13608
dne 13609
mp 2544 13610 3784
mp 2545 13611 3784
mp 2557 13612 3784
mp 268 13613 3784
subst 402 757 1 13604 13614
mp 104 3784 13615
intro 13616
mp 10928 13591 13617
intro 13618
dne 13619
intro 13620
= 2244 5
imp 13622 89
all 13623
imp 13624 89
imp 2296 9140
imp 13625 13626
spec 214 112 3784
spec 13627 51 13628
mp 2008 13629 3784
imp 9021 89
= 2 127
imp 13632 89
all 13633
imp 13634 89
spec 7021 112 7022
spec 97 112 3784
mp 13635 13636 13637
subst 191 0 112 3784 4092
mp 1328 3784 13639
intro 13640
mp 13631 13638 13641
mp 610 13630 13642
mp 2557 13621 13643
mp 104 3784 13644
intro 13645
= 935 1
mp 2603 3784 3784
intro 13648
intro 13649
mp 2610 13538 13650
intro 13651
dne 13652
mp 2545 13653 3784
mp 2544 13654 3784
mp 2551 13655 3784
mp 1328 13656 3784
subst 1748 1 757 13657 4111
subst 13647 757 1 13658 3784
mp 2556 3784 3784
intro 13660
intro 13661
mp 2572 13570 13662
intro 13663
dne 13664
mp 2544 13665 3784
mp 2545 13666 3784
mp 1328 13667 3784
mp 2551 13668 3784
subst 402 902 1 13659 13669
intro 13670
mp 2551 13671 10968
mp 104 3784 13672
intro 13673
mp 2593 3784 3784
intro 13675
intro 13676
mp 2616 13526 13677
intro 13678
dne 13679
mp 2545 13680 3784
mp 2544 13681 3784
mp 268 13682 3784
mp 1328 13683 3784
subst 1748 1 935 13684 4111
refl 935
law 13686
subst 6771 935 1 13685 13687
mp 2550 3784 3784
intro 13689
intro 13690
mp 2575 13564 13691
intro 13692
dne 13693
mp 2544 13694 3784
mp 2545 13695 3784
mp 1328 13696 3784
mp 268 13697 3784
subst 402 935 1 13688 13698
mp 104 3784 13699
intro 13700
mp 10928 13674 13701
intro 13702
dne 13703
mp 104 3784 13704
intro 13705
mp 3011 13646 13706
intro 13707
dne 13708
mp 104 3784 13709
intro 13710
= 4232 1
mp 2585 3784 3784
intro 13713
intro 13714
mp 2622 3784 13715
intro 13716
dne 13717
mp 1446 13718 3784
subst 1748 1 2583 13719 4111
* 935 127
= 3579 13721
subst 2594 757 902 13603 8068
refl 2583
law 13724
subst 13722 902 757 13723 13725
subst 13712 2583 1 13720 13726
mp 2543 3784 3784
intro 13728
intro 13729
mp 2578 13558 13730
intro 13731
dne 13732
mp 1446 13733 3784
subst 402 2541 1 13727 13734
mp 104 3784 13735
intro 13736
mp 2545 13711 13737
intro 13738
dne 13739
mp 104 3784 13740
intro 13741
= 4919 1
mp 2588 3784 3784
intro 13744
intro 13745
mp 2619 13520 13746
intro 13747
dne 13748
mp 1445 13749 3784
subst 1748 1 2586 13750 4111
= 1209 2583
refl 2586
law 13753
subst 13752 757 902 13603 13754
subst 13743 2586 1 13751 13755
mp 2540 3784 3784
intro 13757
intro 13758
mp 2581 3784 13759
intro 13760
dne 13761
mp 1445 13762 3784
subst 402 2538 1 13756 13763
mp 104 3784 13764
intro 13765
mp 2544 13742 13766
intro 13767
dne 13768
intro 13769
intro 13770
intro 13771
intro 13772
intro 13773
gen 13774
gen 13775
gen 13776
gen 13777
gen 13778
gen 13779
gen 13780
gen 13781
gen 13782
gen 13783
mp 2638 13514 13784
intro 13785
imp 336 2535
all 13787
all 13788
= 7 6
imp 13790 89
all 13791
imp 13792 89
= 7 168
imp 13794 89
all 13795
imp 13796 89
imp 13797 2535
spec 13788 193 3784
spec 13798 1 13799
spec 92 193 3784
mp 13793 13800 13801
gen 13802
intro 13803
all 13798
imp 13788 13805
all 13806
= 7 0
imp 13808 89
all 13809
imp 13810 89
imp 13811 2535
all 13812
ind 13788
spec 181 1 3784
imp 97 186
imp 470 13816
imp 108 10191
imp 2321 13818
all 13819
spec 125 193 3784
spec 13820 0 13821
spec 13817 1 13822
mp 13811 13823 3784
mp 97 13824 7024
mp 180 13815 13825
intro 13826
dne 13827
intro 13828
gen 13829
mp 13813 13814 13830
= 9889 112
imp 13832 89
imp 1753 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 1695 13838
imp 13839 89
imp 10754 13840
imp 13841 89
imp 13842 89
all 13843
= 254 127
imp 13845 89
imp 253 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 301 13851
imp 13852 89
imp 297 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
spec 309 5 3784
spec 13858 450 13859
= 112 17
imp 4403 89
all 13862
imp 269 3024
= 337 750
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 336 13869
imp 13870 89
imp 301 13871
imp 13872 89
imp 13864 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
spec 352 112 3784
spec 13878 450 13879
= 127 112
+ 9915 5
+ 9935 17
= 13883 1
+ 9896 1
+ 9915 1
= 13886 359
imp 13887 89
imp 1753 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 1695 13893
imp 13894 89
imp 11179 13895
imp 13896 89
imp 1689 1328
+ 9935 1
= 13899 750
imp 13900 89
imp 1753 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 1695 13906
imp 13907 89
imp 13898 13908
imp 13909 89
imp 7982 13887
imp 13910 13911
= 13885 757
imp 13913 89
imp 1753 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 1695 13919
imp 13920 89
imp 11097 13921
imp 13922 89
= 9889 750
imp 7229 13924
imp 13923 13925
all 13926
imp 268 2599
= 314 902
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 253 13933
imp 13934 89
imp 274 13935
imp 13936 89
imp 13928 13937
imp 13938 89
imp 13939 10887
imp 1838 13940
all 13941
all 13942
spec 425 127 3784
spec 13943 450 13944
spec 13927 17 13945
spec 13912 1 13946
mp 13897 13947 3784
mp 4403 13948 3784
= 2740 13882
= 1457 1469
imp 13951 89
imp 1455 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 1451 13957
imp 13958 89
imp 1447 13959
imp 13960 89
imp 13961 4123
imp 1803 13962
all 13963
all 13964
all 13965
all 13966
all 13967
all 13968
all 13969
= 1457 1390
imp 13971 89
imp 1455 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 1451 13977
imp 13978 89
imp 1447 13979
imp 13980 89
imp 13981 1841
imp 1803 13982
all 13983
all 13984
all 13985
all 13986
all 13987
all 13988
all 13989
imp 13990 9140
= 358 750
imp 13992 89
all 13993
imp 13994 89
imp 1455 2535
spec 13996 112 3784
all 13901
imp 13998 89
= 358 9935
imp 14000 89
all 14001
imp 14002 89
* 450 359
= 1589 14004
imp 14005 89
all 14006
imp 14007 89
+ 14004 1
= 14009 5
imp 14010 89
all 14011
imp 14012 89
imp 14013 10057
imp 14008 14014
= 1477 17
imp 14016 89
all 14017
imp 14018 89
imp 108 8920
imp 14019 14020
all 14021
spec 125 231 3784
spec 14022 9915 14023
spec 14015 359 14024
= 10267 9935
imp 14026 89
all 14027
imp 14028 89
= 358 10266
imp 14030 89
all 14031
imp 14032 89
* 51 359
s 14034
= 1589 14035
imp 14036 89
all 14037
imp 14038 89
+ 14035 1
= 14040 5
imp 14041 89
all 14042
imp 14043 89
imp 14044 10057
imp 14039 14045
spec 14022 10214 14023
spec 14046 9915 14047
= 231 10214
= 357 1
imp 14050 10057
spec 110 231 3784
spec 14051 10214 14052
+ 51 112
= 1 10266
= 10266 1
+ 112 51
+ 1 127
= 128 14058
spec 15 112 3784
spec 14059 51 14060
+ 127 51
= 1 14062
= 14062 1
+ 112 0
s 14065
+ 127 0
s 14067
= 14068 193
add0 112
law 14070
refl 14066
law 14072
subst 14069 14065 112 14071 14073
addS 112 0
law 14075
subst 14064 14066 231 14074 14076
refl 14057
law 14078
subst 14063 14057 231 14077 14079
= 10266 193
spec 56 112 3784
refl 10214
law 14083
subst 14081 4113 112 14082 14084
subst 14056 231 14057 14080 14085
subst 14056 14057 14054 14061 14086
subst 14055 10214 14054 14087 14084
subst 14050 14057 14054 14061 14080
subst 14050 14054 10214 14088 14089
mp 14049 14053 14090
mp 14033 14048 14091
= 13899 9935
imp 14093 89
all 14094
imp 14095 89
= 14040 14004
imp 14097 89
all 14098
imp 14099 89
imp 14013 14044
imp 14100 14101
* 51 750
s 14103
+ 14104 1
= 14105 17
imp 14106 89
all 14107
imp 14108 89
= 14105 5
imp 14110 89
all 14111
imp 14112 89
imp 108 14113
imp 14109 14114
all 14115
spec 125 10214 3784
spec 14116 9915 14117
spec 14102 9915 14118
= 128 127
imp 14120 89
all 14121
imp 14122 89
= 14040 1868
imp 14124 89
all 14125
imp 14126 89
imp 13625 14127
imp 2230 14128
imp 2417 14129
= 10205 1868
imp 14131 89
all 14132
imp 14133 89
imp 108 14134
imp 301 14135
imp 2417 14136
all 14137
spec 10317 450 10318
spec 14138 112 14139
spec 14130 112 14140
mp 2417 14141 10147
mp 610 14142 13642
spec 92 112 3784
mp 14123 14143 14144
mp 14029 14119 14145
= 9915 9915
= 9935 1
imp 14148 14013
spec 110 9915 3784
spec 14149 9915 14150
refl 9915
law 14152
mp 14147 14151 14153
mp 14096 14146 14154
mp 14029 14092 14155
mp 14003 14025 14156
= 9889 757
imp 14158 89
imp 1753 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 1695 14164
imp 14165 89
imp 10754 14166
imp 14167 89
all 14159
imp 14169 89
imp 14168 14170
imp 9218 89
all 14172
imp 14173 89
imp 301 14174
imp 14175 89
imp 297 14176
imp 14177 89
all 9216
imp 14179 89
imp 14178 14180
all 14181
spec 448 359 3784
spec 14182 450 14183
spec 14171 112 14184
mp 13910 14185 3784
mp 13999 14157 14186
mp 13995 3784 14187
intro 14188
subst 4391 112 0 3784 9846
imp 3992 89
= 2 750
imp 14192 89
all 14193
imp 14194 89
spec 7021 359 7022
spec 97 359 3784
mp 14195 14196 14197
subst 191 0 359 3784 4092
mp 1445 3784 14199
intro 14200
mp 14191 14198 14201
subst 1455 0 112 14190 14202
mp 13995 3784 14203
intro 14204
mp 3011 14189 14205
intro 14206
dne 14207
mp 13995 13997 14208
spec 13991 17 14209
+ 51 1469
= 169 14211
imp 14212 89
all 14213
imp 14214 89
imp 14215 1410
all 14216
all 14217
+ 51 935
s 14219
* 14220 5
s 14221
= 1415 14222
imp 14223 89
all 14224
imp 14225 89
* 1 14222
+ 14227 902
= 17 14228
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
imp 14226 14233
imp 14234 89
imp 14235 89
imp 14218 14236
imp 14237 89
imp 14238 89
imp 466 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
= 1589 14222
imp 14248 89
all 14249
imp 14250 89
+ 14227 359
= 17 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14251 14257
imp 14258 89
imp 14259 89
imp 14218 14260
imp 14261 89
imp 14262 89
imp 466 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 1768
imp 1712 14272
imp 1688 14273
imp 14247 14274
all 14275
all 14276
all 14277
all 14278
all 14279
all 14280
all 14281
imp 1864 1410
all 14283
all 14284
s 450
+ 14286 1
= 14287 1869
imp 14288 89
all 14289
imp 14290 89
+ 1874 450
= 17 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14291 14297
imp 14298 89
imp 14299 89
imp 14285 14300
imp 14301 89
imp 14302 89
imp 466 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 1689 1446
= 14009 757
imp 14313 89
imp 1753 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 1695 14319
imp 14320 89
imp 14312 14321
imp 14322 89
imp 13924 89
imp 1753 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
imp 1695 14329
imp 14330 89
imp 10754 14331
imp 14332 89
= 1457 2764
imp 14334 89
imp 1455 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 1451 14340
imp 14341 89
imp 1447 14342
imp 14343 89
imp 3751 1767
imp 14271 14345
imp 1712 14346
imp 14344 14347
imp 14247 14348
all 14349
all 14350
all 14351
all 14352
all 14353
all 14354
all 14355
imp 14356 13990
imp 14333 14357
imp 14323 14358
imp 14311 14359
= 13885 902
imp 14361 89
imp 1753 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 1695 14367
imp 14368 89
imp 11097 14369
imp 14370 89
= 1457 1639
imp 14372 89
imp 1455 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 1451 14378
imp 14379 89
imp 1447 14380
imp 14381 89
imp 8014 1767
imp 14271 14383
imp 1712 14384
imp 14382 14385
imp 14247 14386
all 14387
all 14388
all 14389
all 14390
all 14391
all 14392
all 14393
imp 14394 1850
imp 14168 14395
imp 14371 14396
imp 14311 14397
all 14398
= 1589 1869
imp 14400 89
all 14401
imp 14402 89
+ 1874 359
= 17 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14403 14409
imp 14410 89
imp 14411 89
imp 14285 14412
imp 14413 89
imp 14414 89
imp 466 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
= 1457 3130
imp 14424 89
imp 1455 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 1451 14430
imp 14431 89
imp 1447 14432
imp 14433 89
imp 4562 1767
imp 14271 14435
imp 1712 14436
imp 14434 14437
imp 14247 14438
all 14439
all 14440
all 14441
all 14442
all 14443
all 14444
all 14445
imp 14446 1850
imp 10854 14447
imp 3428 14448
imp 14423 14449
all 14450
all 14451
= 1457 3176
imp 14453 89
imp 1455 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 1451 14459
imp 14460 89
imp 1447 14461
imp 14462 89
imp 3215 1767
imp 1736 14464
imp 1712 14465
imp 14463 14466
imp 1677 14467
all 14468
all 14469
all 14470
all 14471
all 14472
all 14473
all 14474
imp 14475 1850
imp 9180 14476
imp 3528 14477
imp 1616 14478
all 14479
all 14480
all 14481
= 1457 3246
imp 14483 89
imp 1455 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 1451 14489
imp 14490 89
imp 1447 14491
imp 14492 89
imp 14493 1770
imp 1677 14494
all 14495
all 14496
all 14497
all 14498
all 14499
all 14500
all 14501
imp 14502 1850
imp 1638 14503
imp 3630 14504
imp 1616 14505
all 14506
all 14507
all 14508
all 14509
spec 1859 359 3784
spec 14510 127 14511
spec 14482 51 14512
spec 14452 450 14513
spec 14399 112 14514
spec 14360 17 14515
spec 1894 450 3784
mp 14311 14516 14517
mp 13910 14518 3784
mp 13897 14519 3784
imp 1827 14345
imp 1712 14521
imp 14344 14522
imp 1803 14523
all 14524
all 14525
all 14526
all 14527
all 14528
all 14529
spec 14530 219 3784
gen 14531
mp 14282 14520 14532
mp 13970 14210 14533
subst 4391 112 17 14534 9846
= 13886 13882
imp 11267 1446
= 7 51
imp 14538 89
all 14539
imp 14540 89
+ 14034 1
= 14542 359
imp 14543 89
imp 14541 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 11091 14549
imp 14550 89
imp 14537 14551
imp 14552 89
imp 470 1410
all 14554
all 14555
imp 14556 509
imp 14557 89
imp 14558 89
imp 466 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 11267 1445
+ 14103 1
= 14569 750
imp 14570 89
imp 14541 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 11091 14576
imp 14577 89
imp 14568 14578
imp 14579 89
imp 11267 2665
* 51 757
+ 14582 1
= 14583 757
imp 14584 89
imp 14541 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 11091 14590
imp 14591 89
imp 14581 14592
imp 14593 89
imp 7982 402
imp 14580 14595
imp 14567 14596
imp 5739 14597
imp 14594 14598
imp 14567 14599
imp 11267 4222
* 51 902
+ 14602 1
= 14603 902
imp 14604 89
imp 14541 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 11091 14610
imp 14611 89
imp 14601 14612
imp 14613 89
= 112 757
imp 1689 14615
= 1701 902
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 1699 14621
imp 14622 89
imp 1695 14623
imp 14624 89
imp 14616 14625
imp 14626 89
imp 11267 269
+ 4115 1
= 14629 757
imp 14630 89
imp 14541 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 11091 14636
imp 14637 89
imp 14628 14638
imp 14639 89
imp 14640 1767
imp 14567 14641
imp 14627 14642
imp 14614 14643
imp 14567 14644
all 14645
imp 11267 2979
* 51 935
+ 14648 1
= 14649 935
imp 14650 89
imp 14541 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 11091 14656
imp 14657 89
imp 14647 14658
imp 14659 89
imp 1689 7147
= 7157 935
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 7156 14666
imp 14667 89
imp 1695 14668
imp 14669 89
imp 14661 14670
imp 14671 89
= 1589 453
imp 14673 89
all 14674
imp 14675 89
+ 458 359
= 17 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 14676 14682
imp 14683 89
imp 14684 89
imp 14556 14685
imp 14686 89
imp 14687 89
imp 466 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 1765 9140
imp 1838 14697
imp 14696 14698
imp 14672 14699
imp 14660 14700
imp 14567 14701
all 14702
all 14703
imp 11267 4461
* 51 1416
+ 14706 1
= 14707 1416
imp 14708 89
imp 14541 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 11091 14714
imp 14715 89
imp 14705 14716
imp 14717 89
= 112 935
imp 1689 14719
= 1701 1416
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 1699 14725
imp 14726 89
imp 1695 14727
imp 14728 89
imp 14720 14729
imp 14730 89
imp 3428 1767
imp 14696 14732
imp 14731 14733
imp 14718 14734
imp 14567 14735
all 14736
all 14737
all 14738
= 14542 1469
imp 14740 89
imp 14541 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 11091 14746
imp 14747 89
imp 14537 14748
imp 14749 89
imp 14696 4121
imp 1712 14751
imp 14750 14752
imp 14567 14753
all 14754
all 14755
all 14756
all 14757
= 1415 453
imp 14759 89
all 14760
imp 14761 89
+ 458 902
= 17 14763
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 14762 14768
imp 14769 89
imp 14770 89
imp 14556 14771
imp 14772 89
imp 14773 89
imp 466 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 3630 1767
imp 14696 14783
imp 1712 14784
imp 13981 14785
imp 14782 14786
all 14787
all 14788
all 14789
all 14790
all 14791
imp 1827 1768
imp 1712 14793
imp 1688 14794
imp 1803 14795
all 14796
all 14797
all 14798
all 14799
all 14800
all 14801
spec 14802 0 3784
spec 14792 51 14803
spec 14758 359 14804
spec 14739 5 14805
spec 14704 51 14806
spec 14646 127 14807
spec 14600 1 14808
spec 520 450 3784
mp 14567 14809 14810
+ 14034 0
= 14812 359
imp 14813 89
imp 11091 14814
imp 14815 89
imp 14573 14594
+ 452 1
= 14818 757
imp 14819 89
imp 14541 14820
imp 14821 89
= 14629 902
imp 14823 89
imp 14541 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 11091 14829
imp 14830 89
imp 14628 14831
imp 14832 89
imp 14822 14833
all 14834
spec 9221 51 9222
spec 14835 359 14836
spec 14817 0 14837
mp 11091 3784 11095
+ 14103 0
= 14840 1
+ 359 0
add0 359
law 14843
= 14840 9833
spec 56 359 3784
refl 14812
law 14847
subst 14845 14034 359 14846 14848
subst 14841 14842 359 14844 14849
mp 14813 14839 14850
intro 14851
mp 14816 14838 14852
mp 14580 14811 14853
mp 5128 14854 3784
mp 14567 14855 14810
+ 10265 0
= 14857 127
imp 14858 89
imp 11091 14859
imp 14860 89
imp 14546 14580
= 14818 750
imp 14863 89
imp 14541 14864
imp 14865 89
imp 14866 14640
all 14867
spec 10893 51 10894
spec 14868 127 14869
spec 14862 0 14870
= 14812 1
add0 127
law 14873
= 14812 9833
spec 56 127 3784
refl 14857
law 14877
subst 14875 10265 127 14876 14878
subst 14872 14067 127 14874 14879
mp 14858 14839 14880
intro 14881
mp 14861 14871 14882
mp 14553 14856 14883
mp 4403 14884 3784
subst 331 5 1 14885 11045
refl 13885
law 14887
subst 14536 1 5 14886 14888
subst 13950 17 112 14535 14889
subst 13884 13885 127 13949 14890
= 1 13883
imp 7229 13900
imp 14323 14893
imp 4970 14158
imp 14371 14895
all 14896
imp 268 2594
= 314 935
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 253 14903
imp 14904 89
imp 274 14905
imp 14906 89
imp 14898 14907
imp 14908 89
imp 14909 9215
imp 3428 14910
all 14911
all 14912
spec 425 359 3784
spec 14913 450 14914
spec 14897 112 14915
spec 14894 5 14916
mp 13910 14917 3784
mp 5128 14918 3784
refl 13882
law 14920
subst 14892 13882 359 14919 14921
subst 4208 13882 127 14891 14922
mp 2968 3784 14923
intro 14924
gen 14925
mp 13863 13880 14926
intro 14927
dne 14928
mp 13881 3784 14929
intro 14930
gen 14931
mp 13863 13880 14932
intro 14933
dne 14934
mp 13861 3784 14935
intro 14936
gen 14937
mp 13844 13860 14938
intro 14939
dne 14940
mp 37 3784 14941
intro 14942
gen 14943
mp 13844 13860 14944
intro 14945
dne 14946
mp 104 3784 14947
intro 14948
spec 2532 1 3784
= 1457 902
imp 14951 89
imp 1455 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 1451 14957
imp 14958 89
imp 1447 14959
imp 14960 89
imp 1827 14732
imp 1712 14962
imp 14961 14963
imp 1803 14964
all 14965
all 14966
all 14967
all 14968
all 14969
all 14970
all 14971
subst 14972 5 0 3784 3784
mp 2530 14950 14973
subst 402 0 1 14974 3784
mp 104 3784 14975
intro 14976
mp 2408 14949 14977
intro 14978
dne 14979
intro 14980
gen 14981
intro 14982
imp 278 2535
spec 14984 1 3784
imp 121 186
imp 952 14986
spec 13820 5 13821
spec 14987 17 14988
mp 336 14989 3784
spec 12299 17 12300
mp 799 14991 3784
mp 625 14990 14992
mp 253 14985 14993
intro 14994
gen 14995
mp 13788 14983 14996
intro 14997
gen 14998
intro 14999
gen 15000
mp 13807 13831 15001
mp 13789 13804 15002
mp 2536 13786 15003
intro 15004
spec 2481 1 3784
imp 2939 10338
imp 15007 89
imp 15008 89
imp 466 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
spec 9018 112 9019
imp 2507 89
all 15021
imp 15022 89
spec 309 0 3784
spec 15023 1 15024
= 280 0
imp 15026 89
imp 278 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 274 15032
imp 15033 89
imp 270 15034
imp 15035 89
= 396 0
imp 15037 89
imp 394 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 610 15043
imp 15044 89
imp 7050 15045
imp 15046 89
imp 15047 191
spec 2509 17 3784
spec 15048 5 15049
mp 15036 15050 3784
subst 10780 5 0 15051 3784
mp 10765 10768 15052
= 1507 0
imp 15054 89
imp 394 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 610 15060
imp 15061 89
imp 1506 15062
imp 15063 89
= 2676 935
imp 15065 89
imp 2674 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 2670 15071
imp 15072 89
imp 2666 15073
imp 15074 89
imp 15075 9037
imp 2664 15076
imp 4958 15077
imp 15064 15078
imp 6885 15079
= 3458 3492
imp 15081 89
all 15082
imp 15083 89
+ 3497 757
= 17 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15084 15090
imp 15091 89
imp 15092 89
imp 3489 15093
imp 15094 89
imp 15095 89
imp 466 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
= 9103 0
imp 15105 89
imp 7084 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 2230 15111
imp 15112 89
imp 9102 15113
imp 15114 89
= 4733 1416
imp 15116 89
imp 4231 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 4227 15122
imp 15123 89
imp 4732 15124
imp 15125 89
imp 1765 402
imp 15126 15127
imp 4269 15128
imp 4221 15129
imp 15115 15130
imp 15104 15131
all 15132
= 1415 3594
imp 15134 89
all 15135
imp 15136 89
+ 3599 902
= 17 15138
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 15137 15143
imp 15144 89
imp 15145 89
imp 3591 15146
imp 15147 89
imp 15148 89
imp 466 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 3619 14783
imp 1712 15158
imp 2521 15159
imp 15157 15160
all 15161
all 15162
= 2676 0
imp 15164 89
imp 2674 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 2670 15170
imp 15171 89
imp 2666 15172
imp 15173 89
imp 3709 1768
imp 7271 15175
imp 15174 15176
imp 13350 15177
all 15178
all 15179
all 15180
= 7206 0
imp 15182 89
imp 4231 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 4227 15188
imp 15189 89
imp 7204 15190
imp 15191 89
imp 4549 14345
imp 1712 15193
imp 15192 15194
imp 13374 15195
all 15196
all 15197
all 15198
all 15199
= 1415 4280
imp 15201 89
all 15202
imp 15203 89
+ 4285 902
= 17 15205
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 15204 15210
imp 15211 89
imp 15212 89
imp 4276 15213
imp 15214 89
imp 15215 89
imp 466 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 4627 14383
imp 1712 15225
imp 2521 15226
imp 15224 15227
all 15228
all 15229
all 15230
all 15231
all 15232
imp 1827 14435
imp 1712 15234
imp 2521 15235
imp 1803 15236
all 15237
all 15238
all 15239
all 15240
all 15241
all 15242
spec 15243 750 3784
spec 15233 17 15244
spec 15200 5 15245
spec 15181 1 15246
spec 15163 359 15247
spec 15133 127 15248
spec 15080 112 15249
mp 1827 15250 3784
mp 15036 15251 3784
mp 1765 15252 3784
mp 1803 15253 3784
mp 14961 15254 3784
mp 1712 15255 3784
subst 1748 1 112 15256 4111
subst 9140 1 0 15053 15257
mp 1328 3784 15258
intro 15259
gen 15260
mp 4202 4204 15261
intro 15262
dne 15263
mp 268 3784 15264
intro 15265
gen 15266
mp 15022 15025 15267
intro 15268
dne 15269
mp 269 3784 15270
intro 15271
gen 15272
mp 15019 15020 15273
intro 15274
dne 15275
intro 15276
intro 15277
intro 15278
gen 15279
gen 15280
gen 15281
gen 15282
mp 2480 15006 15283
subst 1748 1 0 15284 4111
intro 15285
gen 15286
mp 2533 15005 15287
intro 15288
imp 269 1900
+ 10864 1
= 15291 0
imp 15292 89
imp 253 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 301 15298
imp 15299 89
imp 15290 15300
imp 15301 89
= 1070 0
imp 15303 89
imp 278 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 274 15309
imp 15310 89
imp 1069 15311
imp 15312 89
imp 15313 104
imp 15036 15314
= 147 0
imp 15316 89
imp 394 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 610 15322
imp 15323 89
imp 1329 15324
imp 15325 89
imp 15047 104
imp 15326 15327
all 15328
all 15315
all 15330
spec 1086 0 3784
spec 15331 5 15332
spec 15329 1 15333
spec 15315 0 15334
mp 2507 15335 3784
intro 4092
mp 15290 3784 15337
* 5 0
+ 15339 0
= 15340 0
imp 15341 89
imp 301 15342
imp 15343 89
spec 15296 0 3784
mp 301 3784 3784
+ 10864 0
= 15347 1
+ 0 0
add0 0
law 15350
= 15347 9833
mul0 5
law 15353
refl 15340
law 15355
subst 15352 15339 0 15354 15356
subst 15348 15349 0 15351 15357
mp 15341 15346 15358
intro 15359
mp 15344 15345 15360
intro 15361
intro 15362
mp 15299 15338 15363
intro 15364
mp 15302 15336 15365
intro 15366
gen 15367
gen 15368
mp 2510 15289 15369
intro 15370
+ 70 0
= 15372 0
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 301 15377
imp 15378 89
imp 301 15379
imp 15380 89
imp 15290 15381
imp 15382 89
= 1051 0
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
imp 952 15388
imp 15389 89
imp 274 15390
imp 15391 89
imp 270 15392
imp 15393 89
= 314 0
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 253 15399
imp 15400 89
imp 274 15401
imp 15402 89
imp 1069 15403
imp 15404 89
imp 15405 104
imp 15394 15406
= 169 127
imp 15408 89
all 15409
imp 15410 89
+ 9741 17
= 15412 0
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15411 15417
imp 15418 89
imp 610 15419
imp 15420 89
imp 1329 15421
imp 15422 89
+ 9741 5
= 15424 0
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 278 15429
imp 15430 89
imp 610 15431
imp 15432 89
imp 7050 15433
imp 15434 89
imp 15435 104
imp 15423 15436
all 15437
all 15407
all 15439
spec 1067 0 3784
spec 15440 5 15441
spec 15438 1 15442
spec 15407 0 15443
mp 2493 15444 3784
spec 15374 0 3784
mp 15341 15446 15358
intro 15447
mp 15376 15346 15448
intro 15449
intro 15450
mp 15380 15338 15451
intro 15452
mp 15383 15445 15453
intro 15454
gen 15455
gen 15456
mp 2496 15371 15457
intro 15458
imp 2452 89
all 15460
imp 15461 89
spec 2168 450 3784
spec 15462 1 15463
= 254 359
imp 15465 89
imp 253 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 301 15471
imp 15472 89
imp 297 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
spec 309 17 3784
spec 15478 1 15479
imp 7127 1131
imp 10805 15481
imp 3457 15482
imp 10829 2464
imp 3482 15484
all 15485
imp 1838 2464
imp 1827 15487
all 15488
all 15489
imp 2412 1328
= 1477 1395
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 8925 15496
imp 15497 89
imp 15498 89
imp 15017 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 2230 15504
imp 2417 15505
imp 15506 89
imp 9102 15507
imp 15508 89
imp 15509 89
imp 15491 15510
imp 15511 89
= 8 757
imp 15513 89
all 15514
imp 15515 89
= 3458 1395
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15516 15521
imp 15522 89
imp 15523 89
imp 2431 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 1451 15529
imp 2417 15530
imp 15531 89
imp 9126 15532
imp 15533 89
imp 15534 89
imp 2413 15535
imp 15536 89
imp 3428 2464
imp 1616 15538
all 15539
all 15540
all 15541
imp 15537 15542
imp 2544 15543
spec 2472 127 3784
spec 15544 112 15545
mp 2545 15546 3784
mp 15512 15547 3784
spec 15490 17 15548
spec 15486 5 15549
spec 15483 1 15550
mp 1616 15551 3784
mp 2463 15552 3784
mp 1765 15553 3784
imp 10805 8747
imp 3457 15555
imp 10829 2474
imp 3482 15557
all 15558
imp 1827 10018
all 15560
all 15561
imp 3428 2474
imp 1616 15563
all 15564
all 15565
all 15566
spec 15567 112 3784
spec 15562 17 15568
spec 15559 5 15569
spec 15556 1 15570
mp 1616 15571 3784
mp 2463 15572 3784
mp 1765 15573 3784
subst 1748 1 0 15574 4111
subst 2531 1 51 15554 15575
mp 11087 11096 15576
mp 89 3784 15577
intro 15578
gen 15579
mp 4202 4204 15580
intro 15581
dne 15582
mp 89 3784 15583
intro 15584
gen 15585
mp 13857 15480 15586
intro 15587
dne 15588
mp 89 3784 15589
intro 15590
gen 15591
mp 9017 9020 15592
intro 15593
dne 15594
mp 89 3784 15595
intro 15596
gen 15597
mp 15461 15464 15598
intro 15599
dne 15600
intro 15601
dne 15602
intro 15603
gen 15604
mp 2482 15459 15605
intro 15606
imp 552 402
imp 121 15608
spec 214 5 3784
spec 15609 51 15610
imp 1906 89
imp 2085 89
imp 15613 2128
spec 1999 51 3784
spec 15614 5 15615
= 1589 359
imp 15617 89
all 15618
imp 15619 89
spec 181 127 3784
+ 9237 1
= 15622 359
imp 15623 89
all 15624
imp 15625 89
= 1589 9237
imp 15627 89
all 15628
imp 15629 89
= 1477 9265
imp 15631 89
all 15632
imp 15633 89
+ 9265 1
= 15635 5
imp 15636 89
all 15637
imp 15638 89
imp 15639 8920
imp 15634 15640
= 3458 17
imp 15642 89
all 15643
imp 15644 89
imp 108 8912
imp 15645 15646
all 15647
spec 125 357 3784
spec 15648 9198 15649
spec 15641 127 15650
= 9915 1
+ 17 17
= 1 9237
= 9237 1
* 17 9776
* 112 9776
= 15657 1
+ 11325 11325
+ 11269 11269
= 15660 1
+ 17 11325
+ 112 11269
= 15663 113
refl 15662
law 15665
subst 15664 11325 17 11429 15666
+ 1 11269
= 15660 15668
refl 15659
law 15670
subst 15669 11325 17 11429 15671
subst 15661 15662 15653 15667 15672
* 112 219
+ 11269 313
= 15674 15675
* 127 8
+ 395 9741
= 15677 15678
all 15679
spec 74 17 3784
spec 15680 51 15681
spec 15676 51 15682
subst 15658 15659 15653 15673 15683
= 9237 313
refl 9198
law 15686
subst 15685 450 9776 9820 15687
subst 15655 15656 15653 15684 15688
subst 15654 9198 15653 15689 15687
* 9776 17
* 9776 112
= 15692 1
+ 4115 4115
+ 4113 4113
= 15695 1
+ 17 4115
+ 112 4113
= 15698 113
refl 15697
law 15700
subst 15699 4115 17 4116 15701
+ 1 4113
= 15695 15703
refl 15694
law 15705
subst 15704 4115 17 4116 15706
subst 15696 15697 15653 15702 15707
spec 9869 17 9875
subst 15693 15694 15653 15708 15709
= 9915 1209
refl 9896
law 15712
subst 15711 450 9776 9820 15713
subst 15652 15691 15653 15710 15714
subst 15652 15653 9198 15690 15715
subst 9933 9896 15653 15715 15713
subst 15655 15653 9896 15717 15689
imp 10416 1410
all 15719
all 15720
* 359 450
s 15722
+ 15723 1
= 15724 10425
imp 15725 89
all 15726
imp 15727 89
+ 10430 15722
= 17 15729
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 15728 15734
imp 15735 89
imp 15736 89
imp 15721 15737
imp 15738 89
imp 15739 89
imp 466 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
= 358 357
imp 15749 89
all 15750
imp 15751 89
imp 2412 1446
imp 10053 15524
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 1451 15758
imp 2417 15759
imp 15760 89
imp 1447 15761
imp 15762 89
imp 15763 89
imp 15753 15764
imp 15765 89
= 1589 360
imp 15767 89
all 15768
imp 15769 89
imp 10454 1410
all 15771
all 15772
= 380 10463
imp 15774 89
all 15775
imp 15776 89
+ 10468 112
= 17 15778
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15777 15783
imp 15784 89
imp 15785 89
imp 15773 15786
imp 15787 89
imp 15788 89
imp 466 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 15797 8920
imp 15770 15798
imp 15766 15799
imp 2417 15800
imp 2412 1445
= 8 902
imp 15803 89
all 15804
imp 15805 89
= 1415 1395
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 15806 15811
imp 15812 89
imp 15813 89
imp 10109 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 2670 15819
imp 2417 15820
imp 15821 89
imp 2666 15822
imp 15823 89
imp 15824 89
imp 15802 15825
imp 15826 89
imp 2431 8912
imp 14019 15828
imp 15827 15829
imp 2417 15830
all 15831
imp 2412 268
imp 4222 268
imp 1588 2281
imp 15835 89
imp 15836 89
imp 466 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
= 8 935
imp 15846 89
all 15847
imp 15848 89
= 2640 1395
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15849 15854
imp 15855 89
imp 15856 89
imp 15845 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 4227 15862
imp 2417 15863
imp 15864 89
imp 15834 15865
imp 15866 89
imp 15867 89
imp 15833 15868
imp 15869 89
= 1415 5
imp 15871 89
all 15872
imp 15873 89
imp 2431 15874
imp 2321 15875
imp 15870 15876
imp 2417 15877
all 15878
all 15879
= 1589 1395
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 2296 15885
imp 15886 89
imp 15887 89
imp 15845 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 610 15893
imp 2417 15894
imp 15895 89
imp 1506 15896
imp 15897 89
imp 15898 89
imp 15833 15899
imp 15900 89
imp 2431 2325
imp 2321 15902
imp 15901 15903
imp 2417 15904
all 15905
all 15906
all 15907
spec 2349 450 3784
spec 15908 127 15909
spec 15880 112 15910
spec 15832 231 15911
spec 15801 9198 15912
mp 2417 15913 10147
mp 15512 15914 3784
spec 92 231 3784
mp 15752 15915 15916
= 9492 10463
imp 15918 89
all 15919
imp 15920 89
+ 10468 9237
= 17 15922
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 15921 15927
imp 15928 89
imp 15929 89
imp 15773 15930
imp 15931 89
imp 15932 89
imp 466 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15017 15941
spec 9725 112 9726
spec 15942 17 15943
mp 1616 15944 3784
mp 15748 15917 15945
subst 8920 9198 9896 15718 15946
subst 8920 9896 9198 15716 15947
mp 15630 15651 15948
imp 1906 15626
imp 15626 1906
imp 15951 89
imp 15950 15952
all 10807
imp 15954 89
imp 552 15955
imp 15955 552
imp 15957 89
imp 15956 15958
imp 15959 89
imp 10805 15960
imp 610 15961
all 10831
imp 15963 89
imp 204 15964
imp 15964 204
imp 15966 89
imp 15965 15967
imp 15968 89
imp 10829 15969
imp 2230 15970
all 15971
all 10845
imp 15973 89
imp 204 15974
imp 15974 204
imp 15976 89
imp 15975 15977
imp 15978 89
imp 1838 15979
imp 274 15980
all 15981
all 15982
spec 2384 127 3784
spec 15983 17 15984
spec 15972 5 15985
spec 15962 450 15986
imp 15017 223
spec 9228 112 9230
spec 15988 17 15989
mp 1616 15990 3784
mp 274 15987 15991
mp 2463 15992 3784
mp 15950 3784 3784
intro 15994
intro 15995
mp 15953 15993 15996
intro 15997
dne 15998
mp 1906 15999 3784
mp 15626 15949 16000
mp 15620 15621 16001
intro 16002
mp 15612 15616 16003
mp 1899 15611 16004
= 11270 359
imp 16006 89
all 16007
imp 16008 89
imp 301 16009
imp 16009 301
imp 16011 89
imp 16010 16012
spec 15962 51 15986
mp 274 16014 15991
mp 2463 16015 3784
mp 16011 3784 3784
intro 16017
intro 16018
mp 16013 16016 16019
intro 16020
dne 16021
= 113 359
imp 16023 89
all 16024
imp 16025 89
= 11270 112
imp 16027 89
all 16028
imp 16029 89
= 11333 127
imp 16031 89
all 16032
imp 16033 89
= 11333 5
imp 16035 89
all 16036
imp 16037 89
imp 848 16038
imp 16034 16039
* 359 51
+ 16041 1
= 16042 17
imp 16043 89
all 16044
imp 16045 89
= 16042 5
imp 16047 89
all 16048
imp 16049 89
imp 108 16050
imp 16046 16051
all 16052
spec 125 11325 3784
spec 16053 17 16054
spec 16040 127 16055
= 11325 17
= 11269 1
imp 16058 16038
spec 110 11325 3784
spec 16059 17 16060
mp 16057 16061 11429
mp 16030 16056 16062
= 2244 359
imp 16064 89
all 16065
imp 16066 89
= 128 750
imp 16068 89
all 16069
imp 16070 89
= 8898 5
imp 16072 89
all 16073
imp 16074 89
imp 16075 848
imp 16071 16076
= 2244 17
imp 16078 89
all 16079
imp 16080 89
imp 108 13625
imp 16081 16082
all 16083
spec 125 17 3784
spec 16084 127 16085
spec 16077 127 16086
imp 15017 8925
imp 16067 16088
imp 15766 16089
imp 1451 16090
= 25 750
imp 16092 89
all 16093
imp 16094 89
imp 2431 15516
imp 16095 16096
imp 15827 16097
imp 2670 16098
all 16099
imp 2431 15806
imp 625 16101
imp 15870 16102
imp 4227 16103
all 16104
all 16105
imp 2431 614
imp 625 16107
imp 15901 16108
imp 610 16109
all 16110
all 16111
all 16112
spec 2406 450 3784
spec 16113 127 16114
spec 16106 112 16115
spec 16100 112 16116
spec 16091 17 16117
= 0 127
imp 16119 89
= 2 359
imp 16121 89
all 16122
imp 16123 89
spec 7021 127 7022
spec 97 127 3784
mp 16124 16125 16126
subst 191 0 127 3784 4092
mp 1446 3784 16128
intro 16129
mp 16120 16127 16130
mp 2230 16118 16131
mp 15512 16132 3784
mp 14123 16133 14144
mp 1616 16134 3784
mp 16026 16087 16135
= 127 127
imp 7690 16075
spec 110 127 3784
spec 16138 127 16139
refl 127
law 16141
mp 16137 16140 16142
mp 16067 16136 16143
mp 16026 16063 16144
mp 16009 16022 16145
mp 301 16005 16146
subst 10780 5 51 16147 3784
mp 2181 11266 16148
intro 16149
intro 16150
intro 16151
gen 16152
gen 16153
gen 16154
intro 16155
intro 16156
gen 16157
gen 16158
mp 2473 15607 16159
intro 16160
imp 2248 89
= 8898 51
imp 16163 89
all 16164
imp 16165 89
imp 16166 1328
= 1477 970
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
imp 8925 16172
imp 16173 89
imp 16174 89
imp 10541 16175
imp 16176 89
imp 16177 89
all 16178
imp 16179 89
imp 2230 16180
imp 10289 16181
imp 16182 89
imp 9102 16183
imp 16184 89
imp 16185 89
imp 16167 16186
imp 16187 89
= 113 127
imp 16189 89
all 16190
imp 16191 89
imp 1162 2265
all 16193
all 16194
imp 16195 1197
imp 16196 89
imp 16197 89
imp 466 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 2296
imp 16192 16207
imp 16188 16208
imp 2230 16209
imp 10289 16210
= 8903 51
imp 16212 89
all 16213
imp 16214 89
imp 16215 1446
imp 2902 10566
all 16217
all 16218
imp 16219 10042
imp 16220 89
imp 16221 89
imp 466 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
= 3458 1163
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 15516 16235
imp 16236 89
imp 16237 89
imp 16230 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 1451 16243
imp 10300 16244
imp 16245 89
imp 1447 16246
imp 16247 89
imp 16248 89
imp 16216 16249
imp 16250 89
= 25 359
imp 16252 89
all 16253
imp 16254 89
imp 10380 8925
imp 16255 16256
imp 16251 16257
imp 1451 16258
imp 10300 16259
all 16260
= 451 902
imp 16262 89
all 16263
imp 16264 89
= 9448 51
imp 16266 89
all 16267
imp 16268 89
imp 16269 268
imp 10636 2281
imp 16271 89
imp 16272 89
imp 466 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
= 1415 1251
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 15806 16286
imp 16287 89
imp 16288 89
imp 16281 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 2670 16294
imp 16265 16295
imp 16296 89
imp 7180 16297
imp 16298 89
imp 16299 89
imp 16270 16300
imp 16301 89
imp 895 10566
all 16303
all 16304
imp 16305 989
imp 16306 89
imp 16307 89
imp 466 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
all 16314
imp 16315 89
imp 16316 15516
imp 625 16317
imp 16302 16318
imp 2670 16319
imp 16265 16320
all 16321
all 16322
= 451 935
imp 16324 89
all 16325
imp 16326 89
+ 935 1
= 16328 51
imp 16329 89
all 16330
imp 16331 89
imp 16332 268
* 5 2764
s 16334
+ 16335 1
= 16336 491
imp 16337 89
all 16338
imp 16339 89
+ 496 16334
= 127 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 16340 16346
imp 16347 89
imp 485 16348
imp 1585 16349
all 16350
all 16351
imp 16352 2281
imp 16353 89
imp 16354 89
imp 466 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
= 1589 2250
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 2296 16368
imp 16369 89
imp 16370 89
imp 16363 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 610 16376
imp 16327 16377
imp 16378 89
imp 1506 16379
imp 16380 89
imp 16381 89
imp 16333 16382
imp 16383 89
imp 895 10633
all 16385
all 16386
imp 16387 989
imp 16388 89
imp 16389 89
imp 466 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 614
imp 625 16399
imp 16384 16400
imp 610 16401
imp 16327 16402
all 16403
all 16404
all 16405
spec 2394 127 3784
spec 16406 112 16407
spec 16323 17 16408
spec 16261 5 16409
spec 16211 1 16410
imp 16075 89
imp 16412 7084
spec 355 127 3784
spec 16413 51 16414
mp 16162 16415 3784
mp 2243 16411 16416
mp 610 16417 3784
mp 2317 16418 3784
mp 625 16419 3784
mp 1280 16420 3784
mp 614 3784 16421
intro 16422
imp 470 1266
all 16424
all 16425
imp 16426 1119
imp 16427 89
imp 16428 89
imp 466 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 470 2265
all 16438
all 16439
imp 16440 1119
imp 16441 89
imp 16442 89
imp 466 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16451 1131
spec 1133 127 3784
spec 16452 1 16453
imp 749 2265
all 16455
all 16456
= 358 7864
imp 16458 89
all 16459
imp 16460 89
+ 7869 127
= 17 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16461 16467
imp 16468 89
imp 16469 89
imp 16457 16470
imp 16471 89
imp 16472 89
imp 466 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
= 25 0
imp 16482 89
all 16483
imp 16484 89
spec 2396 5 3784
imp 16166 191
imp 10380 16175
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 2230 16492
imp 10289 16493
imp 16494 89
imp 7080 16495
imp 16496 89
imp 16497 89
imp 16487 16498
imp 16499 89
imp 16500 191
imp 16166 16501
imp 16215 191
= 380 1163
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 552 16508
imp 16509 89
imp 16510 89
imp 16316 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 301 16516
imp 10300 16517
imp 16518 89
imp 297 16519
imp 16520 89
imp 16521 89
imp 16503 16522
imp 16523 89
imp 16524 191
imp 16215 16525
all 16526
spec 2401 127 3784
spec 16527 112 16528
spec 16502 17 16529
mp 2248 16530 3784
mp 2317 16531 3784
subst 121 17 0 16532 3784
mp 16485 16486 16533
subst 16481 5 0 16534 3784
mp 16437 16454 16535
subst 1748 1 51 16536 4111
subst 2296 51 1 16537 3784
mp 614 3784 16538
intro 16539
mp 16162 16423 16540
intro 16541
dne 16542
intro 16543
intro 16544
intro 16545
intro 16546
gen 16547
gen 16548
gen 16549
gen 16550
gen 16551
mp 2407 16161 16552
intro 16553
mp 1954 3784 3784
intro 16555
intro 16556
mp 1989 3784 16557
intro 16558
dne 16559
mp 1953 16560 3784
intro 16561
intro 16562
gen 16563
gen 16564
gen 16565
mp 2402 16554 16566
intro 16567
spec 213 0 7016
mp 2138 16569 3784
mp 97 16570 7024
intro 16571
gen 16572
mp 2397 16568 16573
intro 16574
imp 16500 16492
imp 2230 16576
imp 10289 16577
imp 16524 16516
imp 301 16579
imp 10300 16580
all 16581
spec 1995 127 3784
spec 16582 112 16583
spec 16578 17 16584
mp 2243 16585 3784
mp 610 16586 3784
mp 2317 16587 3784
= 128 17
imp 16589 89
all 16590
imp 16591 89
imp 108 848
imp 16592 16593
all 16594
spec 125 5 3784
spec 16595 1 16596
spec 123 127 16597
imp 16195 1233
imp 16599 89
imp 16600 89
imp 466 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
= 128 359
imp 16610 89
all 16611
imp 16612 89
imp 1585 10366
all 16614
all 16615
imp 16616 1605
imp 16617 89
imp 16618 89
imp 466 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 10541 121
imp 16627 16628
imp 16613 16629
imp 2670 16630
= 2244 750
imp 16632 89
all 16633
imp 16634 89
imp 2936 10566
all 16636
all 16637
= 358 2942
imp 16639 89
all 16640
imp 16641 89
+ 2947 127
= 17 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16642 16648
imp 16649 89
imp 16650 89
imp 16638 16651
imp 16652 89
imp 16653 89
imp 466 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16230 108
imp 16662 16663
imp 16635 16664
imp 4227 16665
all 16666
= 8898 112
imp 16668 89
all 16669
imp 16670 89
imp 2902 10633
all 16672
all 16673
= 358 2907
imp 16675 89
all 16676
imp 16677 89
+ 2912 127
= 17 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 16678 16684
imp 16685 89
imp 16686 89
imp 16674 16687
imp 16688 89
imp 16689 89
imp 466 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 10662
imp 16671 16699
imp 4373 16700
all 16701
all 16702
imp 16352 2207
imp 16704 89
imp 16705 89
imp 466 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 1162 16349
all 16715
all 16716
imp 16717 1197
imp 16718 89
imp 16719 89
imp 466 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 108
imp 16714 16729
imp 132 16730
imp 4466 16731
all 16732
all 16733
all 16734
spec 2238 359 3784
spec 16735 17 16736
spec 16703 112 16737
spec 16667 5 16738
spec 16631 1 16739
spec 10385 359 10390
mp 1695 16741 10392
mp 10289 16742 3784
mp 1451 16740 16743
mp 16192 16744 3784
mp 16609 16745 3784
mp 2292 16746 3784
mp 108 16598 16747
mp 2296 16748 3784
intro 16749
mp 2300 3784 3784
intro 16751
intro 16752
mp 2302 3784 16753
intro 16754
dne 16755
mp 2300 16750 16756
intro 16757
mp 2296 3784 3784
intro 16759
intro 16760
mp 2302 3784 16761
intro 16762
dne 16763
mp 2296 16758 16764
intro 16765
mp 2303 3784 3784
intro 16767
intro 16768
mp 2305 3784 16769
intro 16770
dne 16771
mp 2303 16766 16772
intro 16773
mp 2292 3784 3784
intro 16775
intro 16776
mp 2305 3784 16777
intro 16778
dne 16779
mp 2292 16774 16780
intro 16781
mp 2306 16782 3784
mp 16255 3784 16783
intro 16784
gen 16785
mp 2308 16588 16786
intro 16787
dne 16788
intro 16789
intro 16790
intro 16791
intro 16792
intro 16793
gen 16794
gen 16795
gen 16796
gen 16797
gen 16798
mp 2395 16575 16799
intro 16800
all 282
imp 16802 89
= 1070 279
imp 16804 89
all 16805
imp 16806 89
= 147 385
imp 16808 89
all 16809
imp 16810 89
= 1507 5
imp 16812 89
all 16813
imp 16814 89
= 147 5
imp 16816 89
all 16817
imp 16818 89
imp 16815 16819
imp 16811 16820
+ 1289 1
= 16822 17
imp 16823 89
all 16824
imp 16825 89
= 16822 5
imp 16827 89
all 16828
imp 16829 89
imp 108 16830
imp 16826 16831
all 16832
spec 125 70 3784
spec 16833 69 16834
spec 16821 112 16835
= 113 112
imp 16837 89
all 16838
imp 16839 89
= 147 395
imp 16841 89
all 16842
imp 16843 89
imp 108 16844
imp 14123 16845
= 8758 7085
imp 16847 89
all 16848
imp 16849 89
imp 108 16850
imp 16067 16851
all 16852
= 4157 148
imp 16854 89
all 16855
imp 16856 89
imp 108 16857
imp 16671 16858
all 16859
all 16860
spec 157 17 3784
spec 16861 17 16862
spec 16853 1 16863
spec 16846 5 16864
spec 92 17 3784
mp 16840 16865 16866
mp 204 16867 3784
mp 16807 16836 16868
all 398
imp 16870 89
imp 11288 16871
imp 11351 89
all 16873
imp 16874 89
imp 301 16875
imp 16876 89
imp 297 16877
imp 16878 89
all 11349
imp 16880 89
imp 16879 16881
all 16882
spec 448 112 3784
spec 16883 17 16884
spec 16872 5 16885
mp 291 16886 3784
mp 16803 16869 16887
intro 16888
mp 2375 3784 16889
= 358 127
imp 16891 89
all 16892
imp 16893 89
spec 181 112 3784
= 358 148
imp 16896 89
all 16897
imp 16898 89
= 1589 146
imp 16900 89
all 16901
imp 16902 89
imp 16819 10057
imp 16903 16904
spec 14022 70 14023
spec 16905 112 16906
* 112 168
+ 16908 1
= 16909 148
imp 16910 89
all 16911
imp 16912 89
= 358 16908
imp 16914 89
all 16915
imp 16916 89
* 127 231
= 1589 16918
imp 16919 89
all 16920
imp 16921 89
+ 16918 1
= 16923 5
imp 16924 89
all 16925
imp 16926 89
imp 16927 10057
imp 16922 16928
spec 14022 2363 14023
spec 16929 70 16930
* 127 6
= 1589 16932
imp 16933 89
all 16934
imp 16935 89
imp 11288 16936
imp 610 16937
= 1477 2363
imp 16939 89
all 16940
imp 16941 89
imp 16879 16942
imp 301 16943
all 16944
spec 2371 112 3784
spec 16945 17 16946
spec 16938 5 16947
mp 274 16948 3784
mp 291 16949 3784
mp 16917 16931 16950
= 16923 395
imp 16952 89
all 16953
imp 16954 89
imp 10191 16955
imp 14123 16956
spec 16853 6 16863
spec 16957 1 16958
mp 16840 16959 16866
imp 204 89
spec 355 1 3784
spec 354 5 16962
mp 16961 16963 3784
mp 186 16960 16964
mp 16913 16951 16965
mp 16899 16907 16966
mp 2374 16967 3784
mp 16894 16895 16968
intro 16969
dne 16970
intro 16971
mp 2376 16890 16972
intro 16973
intro 16974
intro 16975
gen 16976
gen 16977
gen 16978
gen 16979
mp 2385 16801 16980
intro 16981
mp 302 3784 3784
intro 16983
intro 16984
mp 304 3784 16985
intro 16986
dne 16987
mp 301 16988 3784
+ 5 279
s 16990
+ 16991 1
= 16992 16908
imp 16993 89
all 16994
imp 16995 89
= 358 16991
imp 16997 89
all 16998
imp 16999 89
+ 17 385
s 17001
= 1589 17002
imp 17003 89
all 17004
imp 17005 89
+ 17002 1
= 17007 5
imp 17008 89
all 17009
imp 17010 89
imp 17011 10057
imp 17006 17012
+ 1 69
s 17014
spec 14022 17015 14023
spec 17013 2363 17016
= 231 17015
spec 14051 17015 14052
= 357 193
= 687 1
+ 1 2139
= 1 16990
= 16990 8
= 313 1209
spec 66 17 3784
spec 17025 5 17026
refl 17014
law 17028
subst 17024 69 2139 17027 17029
subst 17023 17014 17022 17030 17029
+ 2139 1
* 17 112
+ 17033 1
+ 1 17033
= 17034 17035
spec 15 2139 3784
spec 17036 1 17037
= 687 13
refl 254
law 17040
subst 17039 69 2139 17027 17041
subst 17021 17032 17022 17038 17042
subst 17021 17022 17014 17031 17043
= 1 687
subst 17045 254 112 3784 17041
subst 9140 254 17014 17044 17046
refl 231
law 17048
subst 17020 112 17014 17047 17049
mp 17018 17019 17050
mp 17000 17017 17051
+ 112 279
+ 17053 1
= 17054 16908
imp 17055 89
all 17056
imp 17057 89
= 16992 17053
imp 17059 89
all 17060
imp 17061 89
+ 127 385
= 17007 17063
imp 17064 89
all 17065
imp 17066 89
+ 17063 1
= 17068 5
imp 17069 89
all 17070
imp 17071 89
imp 17072 17011
imp 17067 17073
+ 112 1358
s 17075
+ 17076 1
= 17077 17
imp 17078 89
all 17079
imp 17080 89
= 17077 5
imp 17082 89
all 17083
imp 17084 89
imp 108 17085
imp 17081 17086
all 17087
+ 17 69
spec 125 17015 3784
spec 17088 17089 17090
spec 17074 2363 17091
= 280 279
imp 17093 89
all 17094
imp 17095 89
+ 127 5
= 17007 17097
imp 17098 89
all 17099
imp 17100 89
imp 16815 17101
imp 15411 17102
+ 112 17
s 17104
+ 17105 1
= 17106 717
imp 17107 89
all 17108
imp 17109 89
imp 108 17110
imp 384 17111
all 17112
spec 2361 1 3784
spec 2360 17 17114
spec 17113 69 17115
spec 17103 69 17116
mp 253 17117 3784
spec 92 69 3784
mp 17096 17118 17119
mp 17062 17092 17120
= 17089 2363
= 17053 1
imp 17123 17072
spec 110 17089 3784
spec 17124 2363 17125
+ 2139 17
= 1 16908
= 16908 1
* 17 9403
* 112 9442
= 17131 1
+ 17 2139
+ 1 112
= 113 17134
spec 15 17 3784
spec 17135 2139 17136
+ 11325 69
+ 11269 279
= 17139 1
= 17053 113
refl 17089
law 17142
subst 17141 69 2139 17027 17143
+ 1 279
= 17139 17145
refl 17138
law 17147
subst 17146 11325 17 11429 17148
subst 17140 17089 17133 17144 17149
spec 15676 5 15682
subst 17132 17138 17133 17150 17151
subst 17132 17133 17127 17137 17152
= 16908 313
refl 2363
law 17155
subst 17154 6 9403 9481 17156
subst 17129 17130 17127 17153 17157
subst 17128 2363 17127 17158 17156
subst 17123 17133 17127 17137 17144
subst 17123 17127 2363 17159 17160
mp 17122 17126 17161
mp 17058 17121 17162
mp 16996 17052 17163
intro 17164
mp 255 3784 3784
intro 17166
intro 17167
mp 257 3784 17168
intro 17169
dne 17170
mp 255 17165 17171
intro 17172
mp 253 3784 3784
intro 17174
intro 17175
mp 257 3784 17176
intro 17177
dne 17178
mp 253 17173 17179
intro 17180
mp 258 17181 3784
mp 16917 3784 17182
intro 17183
gen 17184
mp 260 16989 17185
intro 17186
dne 17187
intro 17188
intro 17189
gen 17190
gen 17191
gen 17192
mp 2372 16982 17193
intro 17194
+ 357 17
+ 17196 1
= 17197 135
imp 17198 89
all 17199
imp 17200 89
= 2352 17196
imp 17202 89
all 17203
imp 17204 89
+ 359 112
s 17206
+ 17207 1
+ 360 112
= 17208 17209
imp 17210 89
all 17211
imp 17212 89
+ 17209 1
= 17214 5
imp 17215 89
all 17216
imp 17217 89
= 17208 5
imp 17219 89
all 17220
imp 17221 89
imp 17218 17222
imp 17213 17223
+ 1293 1
= 17225 17
imp 17226 89
all 17227
imp 17228 89
= 17225 5
imp 17230 89
all 17231
imp 17232 89
imp 108 17233
imp 17229 17234
all 17235
+ 231 5
s 135
spec 125 17238 3784
spec 17236 17237 17239
spec 17224 25 17240
= 17238 17237
= 2351 1
imp 17243 17222
spec 110 17238 3784
spec 17244 17237 17245
= 1 17196
s 128
= 358 17248
spec 11 112 3784
spec 17249 5 17250
refl 17237
law 17252
subst 17247 17237 17238 17251 17253
mp 17242 17246 17254
mp 17205 17241 17255
= 17214 17097
imp 17257 89
all 17258
imp 17259 89
imp 121 17260
imp 10000 17261
+ 1001 17
+ 17263 1
= 17264 717
imp 17265 89
all 17266
imp 17267 89
imp 108 17268
imp 3095 17269
all 17270
+ 9380 1
= 17272 135
imp 17273 89
all 17274
imp 17275 89
imp 108 17276
imp 10009 17277
all 17278
all 17279
spec 144 231 3784
spec 17280 17 17281
spec 17271 5 17282
spec 17262 1 17283
mp 430 17284 3784
mp 108 17285 3784
mp 17201 17256 17286
intro 17287
intro 17288
gen 17289
gen 17290
gen 17291
gen 17292
mp 2362 17195 17293
intro 17294
imp 614 89
spec 354 112 16962
= 380 112
imp 17298 89
all 17299
imp 17300 89
spec 181 17 3784
imp 121 2325
imp 430 17303
= 1589 17
imp 17305 89
all 17306
imp 17307 89
imp 108 10057
imp 17308 17309
all 17310
spec 125 168 3784
spec 17311 5 17312
spec 17304 17 17313
mp 2321 17314 3784
imp 2296 16192
imp 16206 17316
imp 16188 17317
imp 10289 17318
imp 8925 16255
imp 10380 17320
imp 16251 17321
imp 10300 17322
all 17323
imp 15516 625
imp 16316 17325
imp 16302 17326
imp 16265 17327
all 17328
all 17329
imp 16398 2336
imp 16384 17331
imp 16327 17332
all 17333
all 17334
all 17335
spec 2343 127 3784
spec 17336 112 17337
spec 17330 17 17338
spec 17324 5 17339
spec 17319 1 17340
mp 2243 17341 3784
mp 2317 17342 3784
mp 1280 17343 3784
mp 614 17344 3784
mp 625 17315 17345
mp 17301 17302 17346
intro 17347
mp 17296 17297 17348
intro 17349
intro 17350
intro 17351
intro 17352
gen 17353
gen 17354
gen 17355
gen 17356
gen 17357
mp 2350 17295 17358
intro 17359
imp 2321 89
imp 2325 89
imp 17362 614
spec 1999 17 3784
spec 17363 5 17364
spec 14022 1 14023
spec 17310 112 17366
imp 16206 10057
imp 430 17368
imp 16188 17369
imp 2230 17370
imp 10289 17371
imp 10380 8920
imp 17308 17373
imp 16251 17374
imp 1451 17375
imp 10300 17376
all 17377
imp 16316 8912
imp 2321 17379
imp 16302 17380
imp 2670 17381
imp 16265 17382
all 17383
all 17384
imp 16398 2325
imp 2321 17386
imp 16384 17387
imp 610 17388
imp 16327 17389
all 17390
all 17391
all 17392
spec 2334 127 3784
spec 17393 112 17394
spec 17385 17 17395
spec 17378 5 17396
spec 17372 1 17397
mp 2243 17398 3784
spec 10388 1 10389
spec 10387 112 17400
imp 16206 223
spec 10382 5 10395
spec 17402 1 17403
mp 1280 17404 3784
mp 223 17401 17405
mp 614 17406 3784
mp 610 17399 17407
mp 2317 17408 3784
mp 2321 17409 3784
mp 1280 17410 3784
mp 2325 17367 17411
mp 614 17412 3784
mp 16894 16895 17413
intro 17414
mp 17361 17365 17415
intro 17416
intro 17417
intro 17418
intro 17419
gen 17420
gen 17421
gen 17422
gen 17423
gen 17424
mp 2344 17360 17425
intro 17426
+ 1088 1
= 17428 17
imp 17429 89
all 17430
imp 17431 89
* 17 757
= 1477 17433
imp 17434 89
all 17435
imp 17436 89
+ 17433 1
= 17438 5
imp 17439 89
all 17440
imp 17441 89
imp 17442 8920
imp 17437 17443
spec 15648 3669 15649
spec 17444 5 17445
mp 2300 17446 3784
imp 10416 2265
all 17448
all 17449
= 10678 10425
imp 17451 89
all 17452
imp 17453 89
+ 10430 10676
= 17 17455
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 17454 17460
imp 17461 89
imp 17462 89
imp 17450 17463
imp 17464 89
imp 17465 89
imp 466 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 10454 10366
all 17475
all 17476
* 127 935
s 17478
+ 17479 1
= 17480 10463
imp 17481 89
all 17482
imp 17483 89
+ 10468 17478
= 17 17485
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
imp 17484 17490
imp 17491 89
imp 17492 89
imp 17477 17493
imp 17494 89
imp 17495 89
imp 466 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 16616 2281
imp 17505 89
imp 17506 89
imp 466 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
imp 17515 17442
imp 17504 17516
imp 10000 17517
imp 2670 17518
imp 10496 10566
all 17520
all 17521
imp 17522 10516
imp 17523 89
imp 17524 89
imp 466 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
imp 16638 10338
imp 17534 89
imp 17535 89
imp 466 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17544 108
imp 17533 17545
imp 3095 17546
imp 4227 17547
all 17548
imp 10550 10633
all 17550
all 17551
imp 17552 10586
imp 17553 89
imp 17554 89
imp 466 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 17563 10662
imp 10009 17564
imp 4373 17565
all 17566
all 17567
spec 16735 231 16736
spec 17568 17 17569
spec 17549 3669 17570
spec 17519 5 17571
mp 1451 17572 16743
mp 430 17573 3784
= 10709 10463
imp 17575 89
all 17576
imp 17577 89
+ 10468 10707
= 17 17579
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
imp 17578 17584
imp 17585 89
imp 17586 89
imp 17477 17587
imp 17588 89
imp 17589 89
imp 466 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
imp 10541 17598
imp 1005 10566
all 17600
all 17601
* 112 1416
s 17603
+ 17604 1
= 17605 1014
imp 17606 89
all 17607
imp 17608 89
+ 1019 17603
= 17 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17609 17615
imp 17616 89
imp 17617 89
imp 17602 17618
imp 17619 89
imp 17620 89
imp 466 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 16316 17629
all 17630
spec 1042 359 3784
spec 17631 112 17632
spec 17599 1 17633
mp 2292 17634 3784
mp 17474 17574 17635
mp 16609 17636 3784
mp 17432 17447 17637
intro 17638
mp 2300 17639 16756
intro 17640
mp 2296 17641 16764
intro 17642
mp 2303 17643 16772
intro 17644
mp 2292 17645 16780
intro 17646
mp 2306 17647 3784
mp 17308 3784 17648
intro 17649
gen 17650
mp 2308 16588 17651
intro 17652
dne 17653
intro 17654
intro 17655
intro 17656
intro 17657
intro 17658
gen 17659
gen 17660
gen 17661
gen 17662
gen 17663
mp 2335 17427 17664
intro 17665
= 313 5
imp 17667 89
all 17668
imp 17669 89
imp 192 121
imp 17670 17671
spec 2190 5 3784
spec 17672 1 17673
= 2244 127
imp 17675 89
all 17676
imp 17677 89
imp 10325 2956
imp 17679 89
imp 17680 89
imp 466 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 2292 17670
imp 17689 17690
imp 17678 17691
imp 2902 10366
all 17693
all 17694
imp 17695 16687
imp 17696 89
imp 17697 89
imp 466 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 10541 2187
imp 17706 17707
imp 8902 17708
all 17709
= 8903 112
imp 17711 89
all 17712
imp 17713 89
imp 1473 10566
all 17715
all 17716
imp 17717 11380
imp 17718 89
imp 17719 89
imp 466 17720
imp 17721 89
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 10611 2187
imp 17728 17729
imp 17714 17730
all 17731
all 17732
imp 10661 2187
imp 10647 17734
imp 132 17735
all 17736
all 17737
all 17738
spec 2225 127 3784
spec 17739 112 17740
spec 17733 17 17741
spec 17710 5 17742
spec 17692 1 17743
mp 132 17744 3784
mp 2218 17745 3784
mp 2023 17746 3784
mp 2187 17674 17747
spec 11092 1 11093
imp 2292 223
mp 2230 10383 3784
spec 10382 17 17751
spec 17750 1 17752
mp 2023 17753 3784
mp 223 17749 17754
mp 2531 17755 7035
intro 17756
mp 192 17748 17757
intro 17758
intro 17759
intro 17760
intro 17761
gen 17762
gen 17763
gen 17764
gen 17765
gen 17766
mp 2239 17666 17767
intro 17768
imp 10380 89
all 17770
imp 16316 89
all 17772
imp 17773 89
spec 1047 359 3784
spec 17774 1 17775
= 9741 112
imp 17777 89
all 17778
imp 17779 89
= 9749 5
imp 17781 89
all 17782
imp 17783 89
imp 10530 2956
imp 17785 89
imp 17786 89
imp 466 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
s 10253
+ 17796 1
= 17797 2942
imp 17798 89
all 17799
imp 17800 89
+ 2947 10253
= 17 17802
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
imp 17801 17807
imp 17808 89
imp 17809 89
imp 10530 17810
imp 17811 89
imp 17812 89
imp 466 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
all 17819
imp 17820 89
s 2703
+ 17822 1
= 17823 2907
imp 17824 89
all 17825
imp 17826 89
+ 2912 2703
= 17 17828
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
imp 17827 17833
imp 17834 89
imp 17835 89
imp 16219 17836
imp 17837 89
imp 17838 89
imp 466 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
= 395 1
imp 16230 17848
imp 17847 17849
imp 1473 10633
all 17851
all 17852
imp 17853 11380
imp 17854 89
imp 17855 89
imp 466 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17853 10098
imp 17865 89
imp 17866 89
imp 466 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 104
imp 17864 17876
all 17877
imp 16717 1233
imp 17879 89
imp 17880 89
imp 466 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 16728 104
imp 17889 17890
all 17891
all 17892
spec 1249 750 3784
spec 17893 127 17894
spec 17878 313 17895
spec 17850 17 17896
imp 749 10566
all 17898
all 17899
= 17823 7864
imp 17901 89
all 17902
imp 17903 89
+ 7869 2703
= 17 17905
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 17904 17910
imp 17911 89
imp 17912 89
imp 17900 17913
imp 17914 89
imp 17915 89
imp 466 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
+ 1469 757
= 169 17925
imp 17926 89
all 17927
imp 17928 89
imp 17929 10566
all 17930
all 17931
s 2541
+ 17933 1
+ 935 359
s 17935
* 17936 5
s 17937
= 17934 17938
imp 17939 89
all 17940
imp 17941 89
* 1 17938
+ 17943 2541
= 17 17944
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 17942 17949
imp 17950 89
imp 17951 89
imp 17932 17952
imp 17953 89
imp 17954 89
imp 466 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 10611 17963
+ 1390 750
= 169 17965
imp 17966 89
all 17967
imp 17968 89
imp 17969 10633
all 17970
all 17971
+ 1416 127
s 17973
* 17974 5
s 17975
= 9561 17976
imp 17977 89
all 17978
imp 17979 89
* 1 17976
+ 17981 2583
= 17 17982
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
imp 17980 17987
imp 17988 89
imp 17989 89
imp 17972 17990
imp 17991 89
imp 17992 89
imp 466 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 16398 18001
all 18002
imp 17695 2921
imp 18004 89
imp 18005 89
imp 466 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 17717 10098
imp 18015 89
imp 18016 89
imp 466 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 895 16349
all 18026
all 18027
imp 18028 989
imp 18029 89
imp 18030 89
imp 466 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 9596 16349
all 18040
all 18041
= 1291 9605
imp 18043 89
all 18044
imp 18045 89
+ 9610 1289
= 17 18047
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
imp 18046 18052
imp 18053 89
imp 18054 89
imp 18042 18055
imp 18056 89
imp 18057 89
imp 466 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18039 18066
all 18067
all 18068
imp 18025 18069
* 5 1639
s 18071
+ 18072 1
= 18073 491
imp 18074 89
all 18075
imp 18076 89
+ 496 18071
= 127 18078
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
imp 18077 18083
imp 18084 89
imp 485 18085
imp 895 18086
all 18087
all 18088
imp 18089 989
imp 18090 89
imp 18091 89
imp 466 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
all 18098
imp 18099 89
imp 1285 18086
all 18101
all 18102
imp 18103 1309
imp 18104 89
imp 18105 89
imp 466 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18100 18114
all 18115
all 18116
imp 16398 18117
all 18118
spec 1326 750 3784
spec 18119 359 18120
spec 18070 112 18121
mp 18014 18122 3784
spec 18003 5 18123
spec 17964 1 18124
mp 10380 18125 3784
subst 17924 717 127 3784 18126
mp 17821 17897 18127
mp 17795 18128 3784
= 313 313
= 9741 395
imp 18131 89
spec 18132 1 3784
refl 313
law 18134
mp 18130 18133 18135
intro 18136
subst 17784 313 17 18129 18137
mp 17780 3784 18138
intro 18139
gen 18140
mp 17771 17776 18141
intro 18142
dne 18143
mp 533 3784 18144
intro 18145
gen 18146
mp 131 3784 18147
intro 18148
dne 18149
intro 18150
intro 18151
intro 18152
gen 18153
gen 18154
gen 18155
gen 18156
gen 18157
mp 2226 17769 18158
intro 18159
all 1342
imp 18161 89
= 113 148
imp 18163 89
all 18164
imp 18165 89
= 128 146
imp 18167 89
all 18168
imp 18169 89
imp 16819 848
imp 18170 18171
spec 16084 70 16085
spec 18172 5 18173
= 128 395
imp 18175 89
all 18176
imp 18177 89
imp 223 18178
spec 547 17 3784
spec 18179 1 18180
mp 223 18181 7029
mp 18166 18174 18182
= 148 1
imp 18184 16819
spec 110 70 3784
spec 18185 5 18186
mp 2184 18187 3784
mp 18162 18183 18188
intro 18189
= 148 313
refl 70
law 18192
subst 18191 1 0 3784 18193
subst 18184 10864 0 10906 18194
= 1 148
subst 18196 70 5 3784 18193
subst 402 70 0 18195 18197
mp 269 3784 18198
intro 18199
mp 192 18190 18200
mp 117 3784 18201
intro 18202
gen 18203
mp 2186 3784 18204
intro 18205
dne 18206
intro 18207
intro 18208
gen 18209
gen 18210
mp 2191 18160 18211
intro 18212
= 51 51
imp 1689 18214
+ 1700 51
= 18216 51
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
imp 2417 18221
imp 18222 89
imp 1695 18223
imp 18224 89
imp 18215 18225
imp 18226 89
imp 1689 2776
= 2740 51
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 2739 18233
imp 18234 89
imp 1695 18235
imp 18236 89
imp 18228 18237
imp 18238 89
imp 2181 104
imp 18239 18240
all 18241
imp 268 2776
= 1051 51
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 952 18248
imp 18249 89
imp 274 18250
imp 18251 89
imp 18243 18252
imp 18253 89
imp 268 1131
= 314 51
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
imp 253 18260
imp 18261 89
imp 274 18262
imp 18263 89
imp 18255 18264
imp 18265 89
imp 18266 104
imp 18254 18267
all 18268
all 18269
spec 1067 51 3784
spec 18270 450 18271
spec 18242 1 18272
spec 18241 51 18273
mp 2181 18274 3784
* 450 0
+ 18276 51
= 18277 51
imp 18278 89
imp 2417 18279
imp 18280 89
+ 18276 1
= 18282 51
imp 18283 89
imp 1753 18284
imp 18285 89
imp 18286 2181
= 9889 51
imp 18288 89
imp 1753 18289
imp 18290 89
imp 18291 2181
all 18292
= 254 51
imp 18294 89
imp 253 18295
imp 18296 89
imp 18297 18266
all 18298
all 18299
spec 329 51 3784
spec 18300 450 18301
spec 18293 0 18302
spec 18287 51 18303
= 451 6
imp 18305 89
all 18306
imp 18307 89
imp 223 18308
spec 175 51 3784
spec 18309 51 18310
spec 92 51 3784
mp 11091 18311 18312
mp 2417 3784 18313
= 18277 1
+ 0 51
spec 3 51 3784
+ 1 51
= 18277 18318
= 18276 1
* 9776 0
mul0 9776
law 18322
* 1 0
= 18276 18324
refl 18276
law 18326
subst 18325 450 9776 9820 18327
subst 18320 18321 0 18323 18328
refl 18277
law 18330
subst 18319 18276 0 18329 18331
subst 18315 18316 51 18317 18332
mp 18278 18314 18333
intro 18334
mp 18281 18304 18335
mp 18227 18275 18336
intro 18337
gen 18338
mp 2183 18213 18339
intro 18340
imp 1899 89
spec 198 1 3784
mp 192 18343 3784
imp 2008 191
imp 1280 2031
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 274 18350
imp 2004 18351
imp 18352 89
imp 1069 18353
imp 18354 89
imp 18355 89
imp 18345 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 2248 191
imp 895 2265
all 18363
all 18364
imp 18365 989
imp 18366 89
imp 18367 89
imp 466 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
all 18374
imp 18375 89
= 380 1088
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
imp 552 18381
imp 18382 89
imp 18383 89
imp 18376 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 301 18389
imp 2243 18390
imp 18391 89
imp 297 18392
imp 18393 89
imp 18394 89
imp 18362 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
subst 331 5 193 3784 11045
= 2097 1088
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 2095 18406
imp 18407 89
imp 18408 89
imp 18376 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
imp 2091 18414
imp 2243 18415
imp 18416 89
imp 2087 18417
imp 18418 89
imp 18419 89
imp 18362 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
spec 2123 17 3784
imp 1953 89
imp 848 89
imp 18428 278
spec 355 17 3784
spec 18429 51 18430
mp 18427 18431 3784
mp 1949 18426 18432
spec 18425 1 18433
subst 18400 193 5 18401 18434
mp 18361 3784 18435
intro 18436
gen 18437
mp 196 18344 18438
intro 18439
dne 18440
mp 2167 3784 18441
intro 18442
spec 2165 0 3784
imp 1953 1900
imp 470 1178
all 18446
all 18447
imp 18448 1119
imp 18449 89
imp 18450 89
imp 466 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 18459 2063
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 223 18464
imp 1949 18465
imp 18466 89
imp 1902 18467
imp 18468 89
imp 18469 89
imp 18445 18470
imp 18471 89
spec 2160 5 3784
subst 18472 0 1 7035 18473
mp 1942 18444 18474
intro 18475
mp 2167 3784 18476
intro 18477
mp 192 18443 18478
intro 18479
dne 18480
mp 2167 3784 18481
intro 18482
imp 1953 18472
spec 2163 5 3784
spec 18484 1 18485
mp 1899 18486 3784
mp 1942 18444 18487
intro 18488
mp 2167 3784 18489
intro 18490
mp 18342 18483 18491
intro 18492
dne 18493
gen 18494
gen 18495
mp 2169 18341 18496
intro 18497
mp 1901 3784 15337
mp 1902 3784 15337
spec 181 51 3784
imp 121 2085
imp 1949 18502
imp 108 2085
imp 1906 18504
all 18505
spec 125 450 3784
spec 18506 5 18507
spec 18503 51 18508
mp 1906 18509 3784
mp 1899 18510 3784
mp 2412 18501 18511
intro 18512
dne 18513
intro 18514
intro 18515
mp 1936 18500 18516
intro 18517
mp 1939 18499 18518
intro 18519
intro 18520
gen 18521
gen 18522
mp 2164 18498 18523
intro 18524
mp 2129 3784 15337
mp 2130 3784 15337
spec 181 0 3784
= 2 0
imp 18529 89
all 18530
imp 18531 89
imp 97 223
imp 2134 18533
spec 10388 0 10389
spec 18534 0 18535
mp 2134 18536 3784
spec 92 0 3784
mp 18532 18537 18538
mp 2134 18528 18539
intro 18540
dne 18541
intro 18542
intro 18543
mp 2154 18527 18544
intro 18545
mp 2157 18526 18546
intro 18547
gen 18548
mp 2161 18525 18549
intro 18550
s 6
= 18552 0
imp 18553 191
= 219 489
imp 18555 89
all 18556
imp 18557 89
= 8 2096
imp 18559 89
all 18560
imp 18561 89
s 2096
+ 18563 1
= 18564 1969
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
imp 18562 18569
imp 18570 89
imp 18571 89
imp 1968 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18558 18577
imp 1949 18578
imp 18579 89
imp 18554 18580
imp 18581 89
imp 18582 89
imp 1954 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 2121 18588
all 18589
imp 1899 191
imp 11267 191
= 451 1921
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
imp 2128 18597
imp 18598 89
imp 18599 89
imp 1000 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 11091 18605
imp 1906 18606
imp 18607 89
imp 18592 18608
imp 18609 89
imp 18610 89
imp 18591 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
ind 2121
imp 11267 1900
= 451 2139
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
imp 2128 18623
imp 18624 89
imp 18625 89
imp 1130 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 11091 18631
imp 2085 18632
imp 18633 89
imp 18618 18634
imp 18635 89
imp 18636 89
imp 2129 18637
imp 18638 89
spec 18614 0 3784
spec 1944 1 3784
spec 1943 51 18641
mp 2085 18642 3784
mp 18639 18640 18643
intro 18644
mp 18616 18617 18645
= 489 0
imp 18647 191
= 219 2096
imp 18649 89
all 18650
imp 18651 89
= 8 1012
imp 18653 89
all 18654
imp 18655 89
s 1012
+ 18657 1
= 18658 486
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 18656 18663
imp 18664 89
imp 18665 89
imp 1280 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18652 18671
imp 2004 18672
imp 18673 89
imp 18648 18674
imp 18675 89
imp 18676 89
imp 18345 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
= 219 231
imp 18683 89
all 18684
imp 18685 89
= 168 0
imp 18687 191
= 8 357
imp 18689 89
all 18690
imp 18691 89
+ 1012 1
= 18693 486
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
imp 18692 18698
imp 18699 89
imp 18700 89
imp 1280 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18686 18706
imp 2004 18707
imp 18708 89
imp 18688 18709
imp 18710 89
imp 18711 89
imp 18345 18712
imp 18713 89
imp 18714 18706
imp 18686 18715
imp 2004 18716
imp 18397 18389
imp 301 18718
imp 2243 18719
all 18720
spec 1995 17 3784
spec 18721 6 18722
spec 18717 1 18723
mp 1949 18724 3784
spec 229 5 3784
mp 2091 18725 18726
mp 2118 18727 3784
= 2096 0
imp 18729 191
= 219 1012
imp 18731 89
all 18732
imp 18733 89
= 8 9524
imp 18735 89
all 18736
imp 18737 89
s 9524
+ 18739 1
= 18740 1088
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
imp 18738 18745
imp 18746 89
imp 18747 89
imp 18376 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18734 18753
imp 2243 18754
imp 18755 89
imp 18730 18756
imp 18757 89
imp 18758 89
imp 18362 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 2008 2086
imp 18647 2086
imp 9520 1266
all 18767
all 18768
imp 18769 9540
imp 18770 89
imp 18771 89
imp 466 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 18666
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18652 18785
imp 2004 18786
imp 18787 89
imp 18766 18788
imp 18789 89
imp 18790 89
imp 18765 18791
imp 18792 89
spec 18762 6 3784
imp 2248 18687
imp 191 18687
= 380 10425
imp 18797 89
all 18798
imp 18799 89
+ 10430 112
= 17 18801
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 18800 18806
imp 18807 89
imp 18808 89
imp 17450 18809
imp 18810 89
imp 18811 89
imp 466 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
= 169 1088
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 204 18825
imp 18826 89
imp 18827 89
imp 18820 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 223 18833
imp 2243 18834
imp 18835 89
imp 18796 18836
imp 18837 89
imp 18838 89
imp 18795 18839
imp 18840 89
+ 1969 1
= 18842 2096
imp 18843 89
all 18844
imp 18845 89
= 8 10168
imp 18847 89
all 18848
imp 18849 89
= 1969 1
imp 18850 18851
imp 10173 18852
spec 214 1209 3784
spec 18853 489 18854
= 18658 5
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 18860 18656
spec 1999 489 3784
spec 18861 1209 18862
mp 18569 18863 3784
mp 18846 18855 18864
mp 2101 18865 3784
imp 1005 1178
all 18867
all 18868
s 10178
+ 18870 1
= 18871 1014
imp 18872 89
all 18873
imp 18874 89
+ 1019 10178
= 17 18876
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
imp 18875 18881
imp 18882 89
imp 18883 89
imp 18869 18884
imp 18885 89
imp 18886 89
imp 466 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
imp 18780 18841
imp 2243 18896
imp 16166 269
imp 1162 10366
all 18899
all 18900
imp 18901 1197
imp 18902 89
imp 18903 89
imp 466 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
= 169 970
imp 18913 89
all 18914
imp 18915 89
imp 18916 89
imp 204 18917
imp 18918 89
imp 18919 89
imp 18912 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 223 18925
imp 10289 18926
imp 18927 89
imp 2055 18928
imp 18929 89
imp 18930 89
imp 18898 18931
imp 18932 89
imp 18376 18933
imp 10289 18934
all 18935
spec 2080 112 3784
spec 18936 6 18937
spec 18897 1209 18938
mp 2004 18939 3784
* 112 757
s 18941
+ 18942 1
= 18943 9526
imp 18944 89
all 18945
imp 18946 89
+ 9531 18941
= 17 18948
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
imp 18947 18953
imp 18954 89
imp 18955 89
imp 18769 18956
imp 18957 89
imp 18958 89
imp 466 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 2023 18967
imp 1005 2265
all 18969
all 18970
= 10678 1014
imp 18972 89
all 18973
imp 18974 89
+ 1019 10676
= 17 18976
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 18975 18981
imp 18982 89
imp 18983 89
imp 18971 18984
imp 18985 89
imp 18986 89
imp 466 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 18376 18995
all 18996
spec 1042 112 3784
spec 18997 5 18998
spec 18968 1 18999
mp 1968 19000 3784
mp 18895 18940 19001
subst 18841 1209 489 18866 19002
mp 18793 18794 19003
intro 19004
mp 18764 3784 19005
intro 19006
imp 18647 269
imp 2023 18666
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 18652 19013
imp 2004 19014
imp 19015 89
imp 19008 19016
imp 19017 89
imp 19018 89
imp 2009 19019
imp 19020 89
spec 18762 5 3784
imp 18729 268
imp 2292 18748
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 18734 19028
imp 2243 19029
imp 19030 89
imp 19023 19031
imp 19032 89
imp 19033 89
imp 2249 19034
imp 19035 89
imp 18662 19036
imp 18656 19037
imp 2023 19038
imp 18734 19039
imp 2243 19040
= 219 9524
imp 19042 89
all 19043
imp 19044 89
= 1012 0
imp 19046 269
= 8 10423
imp 19048 89
all 19049
imp 19050 89
s 10423
+ 19052 1
= 19053 970
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
imp 19051 19058
imp 19059 89
imp 19060 89
imp 18912 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 19045 19066
imp 10289 19067
imp 19068 89
imp 19047 19069
imp 19070 89
imp 19071 89
imp 18898 19072
imp 19073 89
imp 18744 19074
imp 18738 19075
imp 18376 19076
imp 19045 19077
imp 10289 19078
all 19079
= 380 970
imp 19081 89
all 19082
imp 19083 89
imp 16215 269
= 358 1163
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
imp 614 19090
imp 19091 89
imp 19092 89
imp 10611 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 274 19098
imp 10300 19099
imp 19100 89
imp 270 19101
imp 19102 89
imp 19103 89
imp 19085 19104
imp 19105 89
imp 19084 19106
imp 552 19107
imp 10380 19108
imp 274 19109
imp 10300 19110
all 19111
all 19112
spec 2052 112 3784
spec 19113 489 19114
spec 19080 5 19115
spec 19041 1 19116
mp 2004 19117 3784
spec 229 168 3784
mp 18652 19118 19119
mp 1968 19120 3784
= 380 2096
imp 19122 89
all 19123
imp 19124 89
= 25 357
imp 19126 89
all 19127
imp 19128 89
imp 2325 108
imp 19129 19130
spec 125 1 3784
spec 124 168 19132
spec 19131 489 19133
mp 2095 19134 3784
spec 102 168 3784
mp 19125 19135 19136
mp 18562 19121 19137
mp 18568 19138 3784
mp 19021 19022 19139
intro 19140
mp 18764 3784 19141
intro 19142
mp 18569 19007 19143
intro 19144
dne 19145
intro 19146
mp 2101 3784 3784
intro 19148
intro 19149
mp 2103 3784 19150
intro 19151
dne 19152
mp 2101 19147 19153
intro 19154
mp 2095 3784 3784
intro 19156
intro 19157
mp 2103 3784 19158
intro 19159
dne 19160
mp 2095 19155 19161
intro 19162
mp 2104 3784 3784
intro 19164
intro 19165
mp 2106 3784 19166
intro 19167
dne 19168
mp 2104 19163 19169
intro 19170
mp 1968 3784 3784
intro 19172
intro 19173
mp 2106 3784 19174
intro 19175
dne 19176
mp 1968 19171 19177
intro 19178
mp 2107 19179 3784
mp 18764 3784 19180
intro 19181
gen 19182
mp 2109 18728 19183
intro 19184
dne 19185
mp 18682 3784 19186
intro 19187
gen 19188
mp 2120 3784 19189
intro 19190
dne 19191
intro 19192
gen 19193
mp 18590 18646 19194
intro 19195
gen 19196
mp 2124 18551 19197
intro 19198
= 7 1921
imp 19200 89
all 19201
imp 19202 89
imp 2008 268
imp 269 268
imp 2194 2281
imp 19206 89
imp 19207 89
imp 466 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
= 380 486
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 552 19221
imp 19222 89
imp 19223 89
imp 19216 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 301 19229
imp 2004 19230
imp 19231 89
imp 19205 19232
imp 19233 89
imp 19234 89
imp 19204 19235
imp 19236 89
imp 2059 19237
imp 204 19238
imp 1208 19239
imp 301 19240
imp 2004 19241
imp 2248 269
= 358 1088
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
imp 614 19248
imp 19249 89
imp 19250 89
imp 16206 19251
imp 19252 89
imp 19253 89
all 19254
imp 19255 89
imp 274 19256
imp 2243 19257
imp 19258 89
imp 270 19259
imp 19260 89
imp 19261 89
imp 19243 19262
imp 19263 89
imp 19220 19264
imp 552 19265
imp 1280 19266
imp 274 19267
imp 2243 19268
all 19269
= 358 970
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
imp 614 19275
imp 19276 89
imp 19277 89
imp 18912 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 274 19283
imp 10289 19284
imp 19285 89
imp 270 19286
imp 19287 89
imp 19288 89
imp 18898 19289
imp 19290 89
imp 18380 19291
imp 552 19292
imp 18376 19293
imp 274 19294
imp 10289 19295
all 19296
all 19297
spec 2052 17 3784
spec 19298 1 19299
spec 19270 5 19300
spec 19242 1 19301
mp 1949 19302 3784
imp 1208 223
imp 1280 223
all 19305
spec 1388 17 3784
spec 10385 17 10390
mp 1695 19308 10392
mp 1949 19309 3784
mp 274 19307 19310
spec 19306 5 19311
spec 19304 1 19312
mp 1000 19313 3784
mp 223 19303 19314
mp 1000 19315 3784
spec 92 1 3784
mp 92 19316 19317
+ 453 1
= 19319 1921
imp 19320 89
all 19321
imp 19322 89
= 7 453
imp 19324 89
all 19325
imp 19326 89
= 10205 5
imp 19328 89
all 19329
imp 19330 89
imp 19331 186
imp 10213 19332
s 55
spec 13820 19334 13821
spec 19333 3361 19335
= 193 19334
= 6 1
imp 19338 186
spec 110 193 3784
spec 19339 19334 19340
= 1 453
= 453 1
spec 15 1 3784
spec 14 51 19344
= 1 9458
= 9458 1
s 9833
= 9466 193
add0 1
law 19350
refl 19348
law 19352
subst 19349 9833 1 19351 19353
addS 1 0
law 19355
subst 19347 19348 193 19354 19356
refl 18318
law 19358
subst 19346 18318 193 19357 19359
= 453 193
refl 19334
law 19362
subst 19361 55 1 9859 19363
subst 19343 193 18318 19360 19364
subst 19343 18318 219 19345 19365
subst 19342 19334 219 19366 19363
subst 19338 18318 219 19345 19360
subst 19338 219 19334 19367 19368
mp 19337 19341 19369
mp 19327 19336 19370
= 1070 1921
imp 19372 89
all 19373
imp 19374 89
= 19319 148
imp 19376 89
all 19377
imp 19378 89
= 10205 146
imp 19380 89
all 19381
imp 19382 89
imp 16819 19331
imp 19383 19384
= 10219 17
imp 19386 89
all 19387
imp 19388 89
imp 108 10223
imp 19389 19390
all 19391
spec 125 19334 3784
spec 19392 70 19393
spec 19385 3361 19394
= 10205 395
imp 19396 89
all 19397
imp 19398 89
imp 108 19399
imp 301 19400
imp 2004 19401
= 10205 7085
imp 19403 89
all 19404
imp 19405 89
imp 108 19406
imp 301 19407
imp 2243 19408
all 19409
spec 10317 17 10318
spec 19410 1 19411
spec 19402 1 19412
mp 1949 19413 3784
mp 223 19414 19314
mp 92 19415 19317
mp 19379 19395 19416
= 70 3361
spec 18185 3361 18186
spec 17025 1 17026
mp 19418 19419 19420
mp 19375 19417 19421
mp 19323 19371 19422
mp 19203 19318 19423
intro 19424
intro 19425
gen 19426
gen 19427
gen 19428
mp 2081 19199 19429
intro 19430
imp 13625 2085
imp 2243 19432
spec 18506 112 18507
spec 19433 51 19434
mp 2004 19435 3784
mp 2008 19436 3784
mp 2412 18501 19437
intro 19438
dne 19439
intro 19440
mp 2009 3784 19441
= 113 0
imp 19443 89
all 19444
imp 19445 89
imp 848 223
imp 610 19447
spec 10388 17 10389
spec 19448 0 19449
mp 274 19450 3784
imp 1766 848
spec 110 17 3784
spec 19452 0 19453
mp 268 19454 3784
mp 19446 19451 19455
mp 2134 18528 19456
intro 19457
dne 19458
intro 19459
mp 270 3784 19460
spec 2034 1 3784
mp 552 3784 3784
mp 1973 19463 3784
intro 19464
mp 1976 19172 19465
intro 19466
mp 1979 19462 19467
intro 19468
intro 19469
intro 19470
mp 2038 19461 19471
intro 19472
mp 2041 19442 19473
intro 19474
intro 19475
intro 19476
intro 19477
intro 19478
intro 19479
gen 19480
gen 19481
gen 19482
gen 19483
mp 2053 19431 19484
intro 19485
mp 186 3784 16964
intro 19487
dne 19488
intro 19489
gen 19490
gen 19491
mp 2000 19486 19492
intro 19493
mp 1987 3784 3784
intro 19495
intro 19496
mp 1989 3784 19497
intro 19498
dne 19499
mp 1984 3784 3784
intro 19501
intro 19502
mp 1986 19500 19503
intro 19504
dne 19505
mp 1949 19506 3784
mp 301 19507 3784
intro 19508
intro 19509
intro 19510
gen 19511
gen 19512
gen 19513
mp 1996 19494 19514
intro 19515
imp 1106 509
imp 19517 89
imp 19518 89
imp 466 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
= 7 4115
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
imp 223 19532
imp 19533 89
imp 19534 89
imp 19527 19535
imp 19536 89
spec 1932 51 3784
spec 520 5 3784
mp 19527 3784 19539
mp 223 3784 3784
= 1 4115
refl 452
law 19543
subst 19542 452 5 10235 19544
subst 186 5 452 19545 3784
mp 19531 19541 19546
intro 19547
mp 19534 19540 19548
intro 19549
mp 19537 19538 19550
intro 19551
intro 19552
intro 19553
mp 1936 18500 19554
intro 19555
mp 1939 18499 19556
intro 19557
intro 19558
gen 19559
gen 19560
mp 1945 19516 19561
intro 19562
imp 1864 1103
all 19564
all 19565
imp 19566 1883
imp 19567 89
imp 19568 89
imp 466 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
* 112 127
s 19578
+ 19579 1
= 19580 1869
imp 19581 89
all 19582
imp 19583 89
+ 1874 19578
= 17 19585
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
imp 19584 19590
imp 19591 89
imp 19592 89
imp 19566 19593
imp 19594 89
imp 19595 89
imp 466 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 1130 19604
spec 1042 1 3784
spec 1041 0 19606
spec 19605 51 19607
spec 520 1 3784
mp 520 19608 19609
subst 19577 55 1 9859 19610
gen 19611
mp 1895 19563 19612
intro 19613
+ 3130 1390
= 169 19615
imp 19616 89
all 19617
imp 19618 89
imp 19619 1410
all 19620
all 19621
+ 2764 1416
s 19623
* 19624 5
s 19625
= 380 19626
imp 19627 89
all 19628
imp 19629 89
* 1 19626
+ 19631 112
= 17 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19630 19637
imp 19638 89
imp 19639 89
imp 19622 19640
imp 19641 89
imp 19642 89
imp 466 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
all 19652
+ 1416 750
spec 9018 19654 9019
= 254 1639
imp 19656 89
imp 253 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 301 19662
imp 19663 89
imp 297 19664
imp 19665 89
imp 19666 89
all 19667
= 254 3130
imp 19669 89
imp 253 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 301 19675
imp 19676 89
imp 297 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
spec 309 1648 3784
spec 19682 1 19683
+ 3168 1639
= 169 19685
imp 19686 89
all 19687
imp 19688 89
imp 19689 1410
all 19690
all 19691
+ 3176 1648
s 19693
* 19694 5
s 19695
= 380 19696
imp 19697 89
all 19698
imp 19699 89
* 1 19696
+ 19701 112
= 17 19702
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19700 19707
imp 19708 89
imp 19709 89
imp 19692 19710
imp 19711 89
imp 19712 89
imp 466 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
spec 9018 1649 9019
= 254 3176
imp 19725 89
imp 253 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 301 19731
imp 19732 89
imp 297 19733
imp 19734 89
imp 19735 89
all 19736
= 254 3246
imp 19738 89
imp 253 19739
imp 19740 89
imp 19741 89
all 19742
imp 19743 89
imp 301 19744
imp 19745 89
imp 297 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
spec 309 1639 3784
spec 19751 1 19752
= 902 359
= 935 750
= 750 5
imp 1689 19756
= 3458 450
imp 19758 89
all 19759
imp 19760 89
+ 1700 757
= 19762 17
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
imp 19761 19767
imp 19768 89
imp 1695 19769
imp 19770 89
imp 19757 19771
imp 19772 89
= 757 17
imp 1689 19774
= 12340 112
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
imp 12339 19780
imp 19781 89
imp 1695 19782
imp 19783 89
imp 19775 19784
imp 19785 89
imp 7127 13399
imp 19786 19787
imp 2763 104
imp 3004 19789
all 19790
imp 268 2734
= 1051 359
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 952 19797
imp 19798 89
imp 274 19799
imp 19800 89
imp 19792 19801
imp 19802 89
imp 268 4391
= 314 359
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 253 19809
imp 19810 89
imp 274 19811
imp 19812 89
imp 19804 19813
imp 19814 89
imp 19815 104
imp 19803 19816
all 19817
all 19818
spec 1067 5 3784
spec 19819 450 19820
spec 19791 750 19821
spec 19788 1 19822
imp 1689 13399
= 12340 5
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 12339 19829
imp 19830 89
imp 1695 19831
imp 19832 89
imp 19824 19833
imp 19834 89
+ 3223 3176
= 169 19836
imp 19837 89
all 19838
imp 19839 89
imp 19840 1410
all 19841
all 19842
s 19685
* 19844 5
s 19845
= 1589 19846
imp 19847 89
all 19848
imp 19849 89
* 1 19846
+ 19851 359
= 17 19852
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
imp 19850 19857
imp 19858 89
imp 19859 89
imp 19843 19860
imp 19861 89
imp 19862 89
imp 466 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
= 4934 2764
imp 19872 89
imp 4377 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
imp 4373 19878
imp 19879 89
imp 4932 19880
imp 19881 89
= 4342 4280
imp 19883 89
all 19884
imp 19885 89
+ 4285 1469
= 17 19887
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
imp 19886 19892
imp 19893 89
imp 19894 89
imp 4276 19895
imp 19896 89
imp 19897 89
imp 466 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 12775 5885
* 3130 2764
+ 19908 1
= 19909 3246
imp 19910 89
imp 12784 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 12780 19916
imp 19917 89
imp 19907 19918
imp 19919 89
= 3130 0
imp 19921 12680
= 219 3176
imp 19923 89
all 19924
imp 19925 89
= 7 3246
imp 19927 89
all 19928
imp 19929 89
* 3176 1639
+ 19931 1
= 19932 3168
imp 19933 89
imp 19930 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19926 19939
imp 19940 89
imp 19922 19941
imp 19942 89
= 4434 4316
imp 19944 89
all 19945
imp 19946 89
+ 4321 1390
= 17 19948
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
imp 19947 19953
imp 19954 89
imp 19955 89
imp 4312 19956
imp 19957 89
imp 19958 89
imp 466 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
= 5104 1639
imp 19968 89
imp 4470 19969
imp 19970 89
imp 19971 89
all 19972
imp 19973 89
imp 4466 19974
imp 19975 89
imp 5102 19976
imp 19977 89
+ 4636 3246
= 169 19979
imp 19980 89
all 19981
imp 19982 89
imp 19983 1410
all 19984
all 19985
+ 4489 3130
s 19987
* 19988 5
s 19989
= 1477 19990
imp 19991 89
all 19992
imp 19993 89
* 1 19990
+ 19995 750
= 17 19996
imp 19997 89
all 19998
imp 19999 89
imp 20000 89
imp 19994 20001
imp 20002 89
imp 20003 89
imp 19986 20004
imp 20005 89
imp 20006 89
imp 466 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
= 396 3168
imp 20016 89
imp 394 20017
imp 20018 89
imp 20019 89
all 20020
imp 20021 89
imp 610 20022
imp 20023 89
imp 7050 20024
imp 20025 89
imp 20026 11697
imp 20015 20027
imp 19978 20028
imp 19967 20029
imp 19943 20030
imp 5576 20031
= 3176 0
imp 20033 12775
= 219 3246
imp 20035 89
all 20036
imp 20037 89
= 7 3168
imp 20039 89
all 20040
imp 20041 89
* 3246 3130
+ 20043 1
= 20044 4489
imp 20045 89
imp 20042 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 20038 20051
imp 20052 89
imp 20034 20053
imp 20054 89
= 3139 3179
imp 20056 89
all 20057
imp 20058 89
+ 3184 1648
= 17 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20059 20065
imp 20066 89
imp 20067 89
imp 3175 20068
imp 20069 89
imp 20070 89
imp 466 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
= 5294 3130
imp 20080 89
imp 5264 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 5260 20086
imp 20087 89
imp 5292 20088
imp 20089 89
+ 4872 3168
= 169 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 1410
all 20096
all 20097
s 19836
* 20099 5
s 20100
= 358 20101
imp 20102 89
all 20103
imp 20104 89
* 1 20101
+ 20106 127
= 17 20107
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 20105 20112
imp 20113 89
imp 20114 89
imp 20098 20115
imp 20116 89
imp 20117 89
imp 466 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
= 254 4489
imp 20127 89
imp 253 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 301 20133
imp 20134 89
imp 297 20135
imp 20136 89
imp 20137 13647
imp 20126 20138
imp 20090 20139
imp 20079 20140
imp 20055 20141
imp 5785 20142
all 20143
= 3246 0
imp 20145 19921
= 219 3168
imp 20147 89
all 20148
imp 20149 89
= 7 4489
imp 20151 89
all 20152
imp 20153 89
* 3168 3176
+ 20155 1
= 20156 3223
imp 20157 89
imp 20154 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20150 20163
imp 20164 89
imp 20146 20165
imp 20166 89
= 4277 4500
imp 20168 89
all 20169
imp 20170 89
+ 4505 2764
= 17 20172
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
imp 20171 20177
imp 20178 89
imp 20179 89
imp 4496 20180
imp 20181 89
imp 20182 89
imp 466 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 5471 268
* 1390 112
+ 20193 1
= 20194 3176
imp 20195 89
imp 5480 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 5476 20201
imp 20202 89
imp 20192 20203
imp 20204 89
+ 5028 4489
= 169 20206
imp 20207 89
all 20208
imp 20209 89
imp 20210 1410
all 20211
all 20212
s 19979
* 20214 5
s 20215
= 358 20216
imp 20217 89
all 20218
imp 20219 89
* 1 20216
+ 20221 127
= 17 20222
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
imp 20220 20227
imp 20228 89
imp 20229 89
imp 20213 20230
imp 20231 89
imp 20232 89
imp 466 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
= 254 3223
imp 20242 89
imp 253 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 301 20248
imp 20249 89
imp 297 20250
imp 20251 89
imp 20252 402
imp 20241 20253
imp 20205 20254
imp 20191 20255
imp 20167 20256
imp 5982 20257
all 20258
all 20259
= 3168 0
imp 20261 20033
= 219 4489
imp 20263 89
all 20264
imp 20265 89
= 7 3223
imp 20267 89
all 20268
imp 20269 89
* 4489 3246
+ 20271 1
= 20272 4636
imp 20273 89
imp 20270 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20266 20279
imp 20280 89
imp 20262 20281
imp 20282 89
= 1507 3246
imp 20284 89
imp 394 20285
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
imp 610 20290
imp 20291 89
imp 1506 20292
imp 20293 89
+ 5209 3223
= 169 20295
imp 20296 89
all 20297
imp 20298 89
imp 20299 1410
all 20300
all 20301
s 20091
* 20303 5
s 20304
= 358 20305
imp 20306 89
all 20307
imp 20308 89
* 1 20305
+ 20310 127
= 17 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20309 20316
imp 20317 89
imp 20318 89
imp 20302 20319
imp 20320 89
imp 20321 89
imp 466 20322
imp 20323 89
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
all 20328
imp 20329 89
= 254 4636
imp 20331 89
imp 253 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 301 20337
imp 20338 89
imp 297 20339
imp 20340 89
imp 20341 402
imp 20330 20342
imp 20294 20343
imp 4603 20344
imp 20283 20345
imp 6153 20346
all 20347
all 20348
all 20349
= 4489 0
imp 20351 1446
= 219 3223
imp 20353 89
all 20354
imp 20355 89
= 7 4636
imp 20357 89
all 20358
imp 20359 89
* 3223 359
+ 20361 1
= 20362 4872
imp 20363 89
imp 20360 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20356 20369
imp 20370 89
imp 20352 20371
imp 20372 89
+ 5425 4636
= 169 20374
imp 20375 89
all 20376
imp 20377 89
imp 20378 1410
all 20379
all 20380
s 20206
* 20382 5
s 20383
= 358 20384
imp 20385 89
all 20386
imp 20387 89
* 1 20384
+ 20389 127
= 17 20390
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 20388 20395
imp 20396 89
imp 20397 89
imp 20381 20398
imp 20399 89
imp 20400 89
imp 466 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 20406 89
all 20407
imp 20408 89
= 254 4872
imp 20410 89
imp 253 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 301 20416
imp 20417 89
imp 297 20418
imp 20419 89
imp 20420 402
imp 20409 20421
imp 1518 20422
imp 4671 20423
imp 20373 20424
imp 6301 20425
all 20426
all 20427
all 20428
all 20429
= 1415 5992
imp 20431 89
all 20432
imp 20433 89
+ 5997 902
= 17 20435
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
imp 20434 20440
imp 20441 89
imp 20442 89
imp 5989 20443
imp 20444 89
imp 20445 89
imp 466 20446
imp 20447 89
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
all 20452
imp 20453 89
= 1457 5028
imp 20455 89
imp 1455 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
imp 1451 20461
imp 20462 89
imp 1447 20463
imp 20464 89
= 1477 5166
imp 20466 89
all 20467
imp 20468 89
+ 5171 750
= 17 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20469 20475
imp 20476 89
imp 20477 89
imp 5163 20478
imp 20479 89
imp 20480 89
imp 466 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
+ 5630 4872
= 169 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 1410
all 20495
all 20496
s 20295
* 20498 5
s 20499
= 358 20500
imp 20501 89
all 20502
imp 20503 89
* 1 20500
+ 20505 127
= 17 20506
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 20504 20511
imp 20512 89
imp 20513 89
imp 20497 20514
imp 20515 89
imp 20516 89
imp 466 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
= 254 5028
imp 20526 89
imp 253 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 301 20532
imp 20533 89
imp 297 20534
imp 20535 89
imp 20536 402
imp 20525 20537
imp 1518 20538
imp 20489 20539
imp 20465 20540
imp 20454 20541
all 20542
all 20543
all 20544
all 20545
all 20546
= 1415 6163
imp 20548 89
all 20549
imp 20550 89
+ 6168 902
= 17 20552
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
imp 20551 20557
imp 20558 89
imp 20559 89
imp 6160 20560
imp 20561 89
imp 20562 89
imp 466 20563
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
= 1457 5209
imp 20572 89
imp 1455 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 1451 20578
imp 20579 89
imp 1447 20580
imp 20581 89
+ 5839 1469
= 169 20583
imp 20584 89
all 20585
imp 20586 89
imp 20587 1410
all 20588
all 20589
+ 5425 935
s 20591
* 20592 5
s 20593
= 358 20594
imp 20595 89
all 20596
imp 20597 89
* 1 20594
+ 20599 127
= 17 20600
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 20598 20605
imp 20606 89
imp 20607 89
imp 20590 20608
imp 20609 89
imp 20610 89
imp 466 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
= 254 5209
imp 20620 89
imp 253 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 301 20626
imp 20627 89
imp 297 20628
imp 20629 89
imp 20630 402
imp 20619 20631
imp 1518 20632
imp 1505 20633
imp 20582 20634
imp 20571 20635
all 20636
all 20637
all 20638
all 20639
all 20640
all 20641
= 1457 5425
imp 20643 89
imp 1455 20644
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
imp 1451 20649
imp 20650 89
imp 1447 20651
imp 20652 89
= 254 5425
imp 20654 89
imp 253 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 301 20660
imp 20661 89
imp 297 20662
imp 20663 89
imp 20664 402
imp 1555 20665
imp 1518 20666
imp 1505 20667
imp 20653 20668
imp 1444 20669
all 20670
all 20671
all 20672
all 20673
all 20674
all 20675
all 20676
spec 1580 3176 3784
spec 20677 3130 20678
spec 20642 1390 20679
spec 20547 1639 20680
spec 20430 1648 20681
spec 20350 902 20682
spec 20260 757 20683
spec 20144 17 20684
spec 20032 5 20685
mp 5371 20686 3784
mp 19920 20687 3784
mp 19906 20688 3784
mp 19882 20689 3784
mp 19871 20690 3784
mp 4865 20691 3784
subst 19835 757 5 20692 3784
mp 19773 19823 20693
mp 1765 20694 3784
subst 2599 750 1 20695 13551
= 1457 3168
imp 20697 89
imp 1455 20698
imp 20699 89
imp 20700 89
all 20701
imp 20702 89
imp 1451 20703
imp 20704 89
imp 1447 20705
imp 20706 89
= 1415 19846
imp 20708 89
all 20709
imp 20710 89
+ 19851 902
= 17 20712
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 20711 20717
imp 20718 89
imp 20719 89
imp 19843 20720
imp 20721 89
imp 20722 89
imp 466 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
= 2640 19990
imp 20732 89
all 20733
imp 20734 89
+ 19995 935
= 17 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20735 20741
imp 20742 89
imp 20743 89
imp 19986 20744
imp 20745 89
imp 20746 89
imp 466 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
= 1507 3168
imp 20756 89
imp 394 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 610 20762
imp 20763 89
imp 1506 20764
imp 20765 89
imp 7127 9140
imp 20766 20767
imp 20015 20768
imp 7168 20769
imp 7475 20770
imp 20755 20771
= 4245 20101
imp 20773 89
all 20774
imp 20775 89
+ 20106 1416
= 17 20777
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
imp 20776 20782
imp 20783 89
imp 20784 89
imp 20098 20785
imp 20786 89
imp 20787 89
imp 466 20788
imp 20789 89
imp 20790 89
all 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
= 4720 3223
imp 20797 89
imp 4231 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 4227 20803
imp 20804 89
imp 4718 20805
imp 20806 89
= 3458 20101
imp 20808 89
all 20809
imp 20810 89
+ 20106 757
= 17 20812
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
imp 20811 20817
imp 20818 89
imp 20819 89
imp 20098 20820
imp 20821 89
imp 20822 89
imp 466 20823
imp 20824 89
imp 20825 89
all 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
= 8758 4489
imp 20832 89
imp 7084 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 2230 20838
imp 20839 89
imp 8756 20840
imp 20841 89
imp 1765 7690
imp 20842 20843
imp 20831 20844
imp 4717 20845
imp 20807 20846
imp 20796 20847
all 20848
= 4342 20216
imp 20850 89
all 20851
imp 20852 89
+ 20221 1469
= 17 20854
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 20853 20859
imp 20860 89
imp 20861 89
imp 20213 20862
imp 20863 89
imp 20864 89
imp 466 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
= 4934 4636
imp 20874 89
imp 4377 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 4373 20880
imp 20881 89
imp 4932 20882
imp 20883 89
= 750 757
imp 1689 20885
= 19762 902
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
imp 19761 20891
imp 20892 89
imp 1695 20893
imp 20894 89
imp 20886 20895
imp 20896 89
= 1589 20216
imp 20898 89
all 20899
imp 20900 89
+ 20221 359
= 17 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
imp 20901 20907
imp 20908 89
imp 20909 89
imp 20213 20910
imp 20911 89
imp 20912 89
imp 466 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 1765 4208
imp 5417 20922
imp 20921 20923
imp 20897 20924
imp 20884 20925
imp 20873 20926
all 20927
all 20928
= 4434 20305
imp 20930 89
all 20931
imp 20932 89
+ 20310 1390
= 17 20934
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
imp 20933 20939
imp 20940 89
imp 20941 89
imp 20302 20942
imp 20943 89
imp 20944 89
imp 466 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
= 5104 4872
imp 20954 89
imp 4470 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 4466 20960
imp 20961 89
imp 5102 20962
imp 20963 89
= 112 902
imp 1689 20965
= 1701 935
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 1699 20971
imp 20972 89
imp 1695 20973
imp 20974 89
imp 20966 20975
imp 20976 89
= 1589 20305
imp 20978 89
all 20979
imp 20980 89
+ 20310 359
= 17 20982
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
imp 20981 20987
imp 20988 89
imp 20989 89
imp 20302 20990
imp 20991 89
imp 20992 89
imp 466 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 5622 1767
imp 21001 21002
imp 20977 21003
imp 20964 21004
imp 20953 21005
all 21006
all 21007
all 21008
= 3139 20384
imp 21010 89
all 21011
imp 21012 89
+ 20389 1648
= 17 21014
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
imp 21013 21019
imp 21020 89
imp 21021 89
imp 20381 21022
imp 21023 89
imp 21024 89
imp 466 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
= 5266 5028
imp 21034 89
imp 5264 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 5260 21040
imp 21041 89
imp 5256 21042
imp 21043 89
= 1589 20384
imp 21045 89
all 21046
imp 21047 89
+ 20389 359
= 17 21049
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 21048 21054
imp 21055 89
imp 21056 89
imp 20381 21057
imp 21058 89
imp 21059 89
imp 466 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 5831 1767
imp 21068 21069
imp 1712 21070
imp 21044 21071
imp 21033 21072
all 21073
all 21074
all 21075
all 21076
= 1415 20500
imp 21078 89
all 21079
imp 21080 89
+ 20505 902
= 17 21082
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
imp 21081 21087
imp 21088 89
imp 21089 89
imp 20497 21090
imp 21091 89
imp 21092 89
imp 466 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
= 1589 20500
imp 21102 89
all 21103
imp 21104 89
+ 20505 359
= 17 21106
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
imp 21105 21111
imp 21112 89
imp 21113 89
imp 20497 21114
imp 21115 89
imp 21116 89
imp 466 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
imp 6028 1767
imp 21125 21126
imp 1712 21127
imp 20582 21128
imp 21101 21129
all 21130
all 21131
all 21132
all 21133
all 21134
= 1415 20594
imp 21136 89
all 21137
imp 21138 89
+ 20599 902
= 17 21140
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
imp 21139 21145
imp 21146 89
imp 21147 89
imp 20590 21148
imp 21149 89
imp 21150 89
imp 466 21151
imp 21152 89
imp 21153 89
all 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
= 1589 20594
imp 21160 89
all 21161
imp 21162 89
+ 20599 359
= 17 21164
imp 21165 89
all 21166
imp 21167 89
imp 21168 89
imp 21163 21169
imp 21170 89
imp 21171 89
imp 20590 21172
imp 21173 89
imp 21174 89
imp 466 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 6199 1767
imp 21183 21184
imp 1712 21185
imp 20653 21186
imp 21159 21187
all 21188
all 21189
all 21190
all 21191
all 21192
all 21193
spec 21194 1390 3784
spec 21135 359 21195
spec 21077 127 21196
spec 21009 112 21197
spec 20929 17 21198
spec 20849 5 21199
spec 20772 1 21200
mp 20731 21201 3784
mp 20707 21202 3784
mp 1712 21203 3784
mp 19871 21204 3784
mp 4865 21205 3784
mp 1765 21206 3784
subst 9140 1 750 20696 21207
= 935 127
imp 1689 21209
= 4245 450
imp 21211 89
all 21212
imp 21213 89
+ 1700 1416
= 21215 359
imp 21216 89
all 21217
imp 21218 89
imp 21219 89
imp 21214 21220
imp 21221 89
imp 1695 21222
imp 21223 89
imp 21210 21224
imp 21225 89
= 1416 359
imp 1689 21227
= 4342 450
imp 21229 89
all 21230
imp 21231 89
+ 1700 1469
= 21233 750
imp 21234 89
all 21235
imp 21236 89
imp 21237 89
imp 21232 21238
imp 21239 89
imp 1695 21240
imp 21241 89
imp 21228 21242
imp 21243 89
imp 7982 6771
imp 21244 21245
imp 7229 104
imp 5317 21247
all 21248
= 1051 902
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
imp 952 21254
imp 21255 89
imp 274 21256
imp 21257 89
imp 2559 21258
imp 21259 89
imp 13939 104
imp 21260 21261
all 21262
all 21263
spec 1067 127 3784
spec 21264 450 21265
spec 21249 935 21266
spec 21246 112 21267
imp 1689 6771
= 21233 5
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
imp 21232 21274
imp 21275 89
imp 1695 21276
imp 21277 89
imp 21269 21278
imp 21279 89
imp 12775 12680
* 3130 1639
+ 21282 1
= 21283 3168
imp 21284 89
imp 12784 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 12780 21290
imp 21291 89
imp 21281 21292
imp 21293 89
imp 19921 12775
* 3176 3130
+ 21296 1
= 21297 4489
imp 21298 89
imp 19930 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 19926 21304
imp 21305 89
imp 21295 21306
imp 21307 89
= 4170 4489
imp 21309 89
imp 2674 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 2670 21315
imp 21316 89
imp 4169 21317
imp 21318 89
= 1469 1
imp 21319 21320
imp 20755 21321
imp 12554 21322
imp 4341 21323
imp 21308 21324
imp 5576 21325
imp 20033 19921
* 3246 3176
+ 21328 1
= 21329 3223
imp 21330 89
imp 20042 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
imp 20038 21336
imp 21337 89
imp 21327 21338
imp 21339 89
imp 5885 5676
* 2764 1648
+ 21342 1
= 21343 3176
imp 21344 89
imp 5894 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 5890 21350
imp 21351 89
imp 21341 21352
imp 21353 89
= 1390 1
imp 20252 21355
imp 20126 21356
imp 21354 21357
imp 4433 21358
imp 21340 21359
imp 5785 21360
all 21361
imp 20145 20033
* 3168 3246
+ 21364 1
= 21365 4636
imp 21366 89
imp 20154 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 20150 21372
imp 21373 89
imp 21363 21374
imp 21375 89
imp 12680 268
* 1639 112
+ 21378 1
= 21379 3246
imp 21380 89
imp 12689 21381
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
imp 12685 21386
imp 21387 89
imp 21377 21388
imp 21389 89
imp 20241 20342
imp 21390 21391
imp 4525 21392
imp 21376 21393
imp 5982 21394
all 21395
all 21396
imp 20261 20145
* 4489 3168
+ 21399 1
= 21400 4872
imp 21401 89
imp 20270 21402
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
imp 20266 21407
imp 21408 89
imp 21398 21409
imp 21410 89
imp 20330 20421
imp 20766 21412
imp 4603 21413
imp 21411 21414
imp 6153 21415
all 21416
all 21417
all 21418
= 20362 5028
imp 21420 89
imp 20360 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 20356 21426
imp 21427 89
imp 20352 21428
imp 21429 89
imp 20409 20537
imp 1518 21431
imp 4671 21432
imp 21430 21433
imp 6301 21434
all 21435
all 21436
all 21437
all 21438
imp 20525 20631
imp 1518 21440
imp 20489 21441
imp 20582 21442
imp 20454 21443
all 21444
all 21445
all 21446
all 21447
all 21448
imp 20619 20665
imp 1518 21450
imp 1505 21451
imp 20653 21452
imp 20571 21453
all 21454
all 21455
all 21456
all 21457
all 21458
all 21459
= 1457 5630
imp 21461 89
imp 1455 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 1451 21467
imp 21468 89
imp 1447 21469
imp 21470 89
= 254 5630
imp 21472 89
imp 253 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
imp 301 21478
imp 21479 89
imp 297 21480
imp 21481 89
imp 21482 402
imp 1555 21483
imp 1518 21484
imp 1505 21485
imp 21471 21486
imp 1444 21487
all 21488
all 21489
all 21490
all 21491
all 21492
all 21493
all 21494
spec 1580 3246 3784
spec 21495 3130 21496
spec 21460 1390 21497
spec 21449 1639 21498
spec 21439 2764 21499
spec 21419 1469 21500
spec 21397 1416 21501
spec 21362 359 21502
spec 21326 127 21503
mp 5371 21504 3784
mp 21294 21505 3784
mp 4305 21506 3784
mp 12462 21507 3784
mp 20731 21508 3784
mp 20707 21509 3784
subst 21280 1416 127 21510 3784
mp 21226 21268 21511
mp 1712 21512 3784
subst 6771 112 750 21208 21513
mp 19755 3784 21514
intro 21515
gen 21516
mp 4202 4204 21517
intro 21518
dne 21519
mp 19754 3784 21520
intro 21521
gen 21522
mp 19737 19753 21523
intro 21524
dne 21525
mp 11537 3784 21526
intro 21527
gen 21528
mp 19723 19724 21529
intro 21530
dne 21531
mp 11536 3784 21532
intro 21533
gen 21534
mp 4202 4204 21535
intro 21536
dne 21537
mp 4205 3784 21538
intro 21539
gen 21540
mp 19668 19684 21541
intro 21542
dne 21543
mp 4200 3784 21544
intro 21545
gen 21546
mp 19653 19655 21547
intro 21548
dne 21549
intro 21550
intro 21551
intro 21552
intro 21553
intro 21554
intro 21555
gen 21556
gen 21557
gen 21558
gen 21559
gen 21560
gen 21561
gen 21562
intro 21563
intro 21564
intro 21565
intro 21566
gen 21567
gen 21568
gen 21569
gen 21570
gen 21571
gen 21572
mp 1860 19614 21573
intro 21574
= 17034 935
imp 21576 89
imp 253 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
imp 301 21582
imp 21583 89
imp 19205 21584
imp 21585 89
imp 268 1328
+ 19578 1
= 21588 1416
imp 21589 89
imp 278 21590
imp 21591 89
imp 21592 89
all 21593
imp 21594 89
imp 274 21595
imp 21596 89
imp 21587 21597
imp 21598 89
= 1070 1416
imp 21600 89
imp 278 21601
imp 21602 89
imp 21603 89
all 21604
imp 21605 89
imp 274 21606
imp 21607 89
imp 1069 21608
imp 21609 89
imp 21610 1766
imp 21599 21611
= 147 1469
imp 21613 89
imp 394 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 610 21619
imp 21620 89
imp 1329 21621
imp 21622 89
= 396 1469
imp 21624 89
imp 394 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 610 21630
imp 21631 89
imp 7050 21632
imp 21633 89
imp 21634 104
imp 21623 21635
all 21636
= 1070 1390
imp 21638 89
imp 278 21639
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
imp 274 21644
imp 21645 89
imp 1069 21646
imp 21647 89
imp 21648 104
imp 1747 21649
all 21650
all 21651
spec 1086 902 3784
spec 21652 5 21653
spec 21637 17 21654
spec 21612 1 21655
imp 191 1328
= 18842 1416
imp 21658 89
imp 336 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 223 21664
imp 21665 89
imp 21657 21666
imp 21667 89
s 7958
+ 21669 1
= 21670 1530
imp 21671 89
all 21672
imp 21673 89
+ 1535 7958
= 17 21675
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
imp 21674 21680
imp 21681 89
imp 21682 89
imp 1526 21683
imp 21684 89
imp 21685 89
imp 466 21686
imp 21687 89
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
all 21692
imp 21693 89
+ 1648 1390
= 169 21695
imp 21696 89
all 21697
imp 21698 89
imp 21699 1410
all 21700
all 21701
+ 1469 1416
s 21703
* 21704 5
s 21705
= 1589 21706
imp 21707 89
all 21708
imp 21709 89
* 1 21706
+ 21711 359
= 17 21712
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
imp 21710 21717
imp 21718 89
imp 21719 89
imp 21702 21720
imp 21721 89
imp 21722 89
imp 466 21723
imp 21724 89
imp 21725 89
all 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
= 380 21706
imp 21732 89
all 21733
imp 21734 89
+ 21711 112
= 17 21736
imp 21737 89
all 21738
imp 21739 89
imp 21740 89
imp 21735 21741
imp 21742 89
imp 21743 89
imp 21702 21744
imp 21745 89
imp 21746 89
imp 466 21747
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
imp 21755 402
imp 21731 21756
+ 2764 1648
= 169 21758
imp 21759 89
all 21760
imp 21761 89
imp 21762 1410
all 21763
all 21764
s 1519
* 21766 5
s 21767
= 358 21768
imp 21769 89
all 21770
imp 21771 89
* 1 21768
+ 21773 127
= 17 21774
imp 21775 89
all 21776
imp 21777 89
imp 21778 89
imp 21772 21779
imp 21780 89
imp 21781 89
imp 21765 21782
imp 21783 89
imp 21784 89
imp 466 21785
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
all 21791
imp 21792 89
= 380 21768
imp 21794 89
all 21795
imp 21796 89
+ 21773 112
= 17 21798
imp 21799 89
all 21800
imp 21801 89
imp 21802 89
imp 21797 21803
imp 21804 89
imp 21805 89
imp 21765 21806
imp 21807 89
imp 21808 89
imp 466 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21817 104
imp 21793 21818
all 21819
+ 757 750
spec 6991 21821 6992
spec 21820 5 21822
spec 21757 1289 21823
mp 1555 21824 3784
= 9601 21706
imp 21826 89
all 21827
imp 21828 89
+ 21711 4919
= 17 21830
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
imp 21829 21835
imp 21836 89
imp 21837 89
imp 21702 21838
imp 21839 89
imp 21840 89
imp 466 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
imp 6909 21849
s 12353
+ 21851 1
= 21852 9644
imp 21853 89
all 21854
imp 21855 89
+ 9649 12353
= 17 21857
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 21856 21862
imp 21863 89
imp 21864 89
imp 9640 21865
imp 21866 89
imp 21867 89
imp 466 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 2431 21876
all 21877
+ 1639 750
= 169 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 1410
all 21884
all 21885
+ 1648 127
s 21887
* 21888 5
s 21889
= 1291 21890
imp 21891 89
all 21892
imp 21893 89
* 1 21890
+ 21895 1289
= 17 21896
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
imp 21894 21901
imp 21902 89
imp 21903 89
imp 21886 21904
imp 21905 89
imp 21906 89
imp 466 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
imp 2431 21915
all 21916
all 21917
imp 6959 21918
spec 9692 757 9693
spec 21919 359 21920
mp 1444 21921 3784
spec 21878 750 21922
spec 21850 112 21923
mp 1505 21924 3784
mp 21694 21825 21925
subst 331 5 1289 21926 11045
* 750 127
= 21928 0
imp 21929 191
= 219 2689
imp 21931 89
all 21932
imp 21933 89
= 7 7958
imp 21935 89
all 21936
imp 21937 89
* 2689 5
+ 21939 1
= 21940 1416
imp 21941 89
imp 21938 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 21934 21947
imp 21948 89
imp 21930 21949
imp 21950 89
imp 11301 21951
imp 7179 21952
imp 2230 21953
imp 2670 21954
= 4733 1469
imp 21956 89
imp 4231 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
imp 4227 21962
imp 21963 89
imp 4732 21964
imp 21965 89
= 9128 17
imp 21967 89
imp 1455 21968
imp 21969 89
imp 21970 89
all 21971
imp 21972 89
imp 1451 21973
imp 21974 89
imp 9126 21975
imp 21976 89
= 2689 0
imp 21978 191
= 219 7958
imp 21980 89
all 21981
imp 21982 89
= 7 8389
imp 21984 89
all 21985
imp 21986 89
* 7958 5
+ 21988 1
= 21989 1469
imp 21990 89
imp 21987 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21983 21996
imp 21997 89
imp 21979 21998
imp 21999 89
imp 21977 22000
imp 21966 22001
imp 1451 22002
imp 4227 22003
all 22004
= 7841 1390
imp 22006 89
imp 4377 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
imp 4373 22012
imp 22013 89
imp 7839 22014
imp 22015 89
= 2538 0
imp 22017 191
= 219 4919
imp 22019 89
all 22020
imp 22021 89
= 7 5075
imp 22023 89
all 22024
imp 22025 89
* 4919 5
+ 22027 1
= 22028 1390
imp 22029 89
imp 22026 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 22022 22035
imp 22036 89
imp 22018 22037
imp 22038 89
imp 1351 22039
imp 22016 22040
imp 274 22041
imp 4373 22042
all 22043
all 22044
= 147 1648
imp 22046 89
imp 394 22047
imp 22048 89
imp 22049 89
all 22050
imp 22051 89
imp 610 22052
imp 22053 89
imp 1329 22054
imp 22055 89
= 1364 1648
imp 22057 89
imp 1362 22058
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
imp 1357 22063
imp 22064 89
imp 1353 22065
imp 22066 89
imp 1351 22067
imp 22056 22068
imp 274 22069
imp 610 22070
all 22071
all 22072
all 22073
spec 1383 902 3784
spec 22074 359 22075
spec 22045 112 22076
spec 22005 127 22077
spec 21955 17 22078
imp 6959 223
spec 9228 757 9230
spec 22080 359 22081
mp 1444 22082 3784
mp 1451 22079 22083
spec 9226 112 9231
mp 1505 22085 3784
mp 610 22084 22086
mp 1468 22087 3784
mp 1518 22088 3784
subst 21668 1289 5 21927 22089
mp 21586 21656 22090
mp 1566 22091 3784
intro 22092
intro 22093
intro 22094
intro 22095
intro 22096
intro 22097
gen 22098
gen 22099
gen 22100
gen 22101
gen 22102
gen 22103
gen 22104
gen 22105
gen 22106
mp 1581 21575 22107
intro 22108
imp 1158 223
all 22110
imp 1386 22111
all 22112
imp 1130 223
all 22114
ind 1386
imp 1920 1131
spec 1133 5 3784
spec 22117 1 22118
mp 1130 22119 3784
subst 1748 1 51 22120 4111
subst 223 51 1 22121 18312
intro 22122
gen 22123
mp 22115 22116 22124
imp 9520 1178
all 22126
all 22127
imp 22128 9540
imp 22129 89
imp 22130 89
imp 466 22131
imp 22132 89
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
= 5 3579
imp 22140 89
imp 19216 22141
imp 22142 89
imp 22143 89
all 22144
imp 22145 89
imp 22139 22146
imp 1005 1266
all 22148
all 22149
imp 22150 1147
imp 22151 89
imp 22152 89
imp 466 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 3670 89
imp 16206 22162
imp 22163 89
imp 22164 89
all 22165
imp 22166 89
imp 22161 22167
all 22168
spec 1219 17 3784
spec 22169 5 22170
spec 22147 1 22171
mp 1158 22172 3784
mp 1210 3784 3784
intro 22174
intro 22175
mp 1212 3784 22176
intro 22177
dne 22178
subst 331 5 1209 22179 11045
spec 528 1 3784
spec 527 112 22181
imp 19216 223
spec 22183 1 3784
mp 1208 3784 3784
intro 22185
intro 22186
mp 1212 3784 22187
intro 22188
dne 22189
mp 1208 22184 22190
mp 223 22182 22191
mp 610 22192 3784
subst 223 1209 5 22180 22193
mp 301 3784 22194
intro 22195
gen 22196
mp 1215 22173 22197
intro 22198
dne 22199
intro 22200
gen 22201
intro 22202
gen 22203
mp 22113 22125 22204
intro 22205
gen 22206
mp 1389 22109 22207
intro 22208
mp 1337 3784 3784
intro 22210
intro 22211
mp 1339 3784 22212
intro 22213
dne 22214
mp 610 22215 3784
= 385 0
imp 22217 269
= 219 1358
imp 22219 89
all 22220
imp 22221 89
= 7 1456
imp 22223 89
all 22224
imp 22225 89
* 1358 17
+ 22227 1
= 22228 750
imp 22229 89
imp 22226 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 22222 22235
imp 22236 89
imp 22218 22237
imp 22238 89
= 147 112
imp 22240 89
imp 394 22241
imp 22242 89
imp 22243 89
all 22244
imp 22245 89
imp 610 22246
imp 22247 89
imp 1329 22248
mp 22247 3784 3784
intro 22250
intro 22251
mp 22249 3784 22252
intro 22253
dne 22254
mp 610 22255 3784
= 1358 0
imp 22257 268
= 219 1456
imp 22259 89
all 22260
imp 22261 89
= 7 2675
imp 22263 89
all 22264
imp 22265 89
* 1456 112
+ 22267 1
= 22268 757
imp 22269 89
imp 22266 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 22262 22275
imp 22276 89
imp 22258 22277
imp 22278 89
+ 9127 17
s 22280
+ 22281 1
= 22282 1456
imp 22283 89
all 22284
imp 22285 89
+ 9749 5
+ 22227 22287
= 22288 750
imp 22289 89
imp 22286 22290
imp 22291 89
= 1456 0
imp 22293 1328
= 219 2675
imp 22295 89
all 22296
imp 22297 89
= 7 4719
imp 22299 89
all 22300
imp 22301 89
* 2675 127
+ 22303 1
= 22304 902
imp 22305 89
imp 22302 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 22298 22311
imp 22312 89
imp 22294 22313
imp 22314 89
imp 22272 22315
* 2675 5
+ 22317 1
= 22318 902
imp 22319 89
imp 22302 22320
imp 22321 89
= 2675 0
imp 22323 269
= 219 4719
imp 22325 89
all 22326
imp 22327 89
= 7 4933
imp 22329 89
all 22330
imp 22331 89
* 4719 17
+ 22333 1
= 22334 935
imp 22335 89
imp 22332 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 22328 22341
imp 22342 89
imp 22324 22343
imp 22344 89
imp 22322 22345
all 22346
imp 1559 3528
all 22348
all 22349
spec 295 750 3784
spec 22350 1358 22351
spec 22347 17 22352
spec 22316 22287 22353
* 750 6
+ 22355 1
= 22356 1456
imp 22357 89
all 22358
imp 22359 89
= 22282 22355
imp 22361 89
all 22362
imp 22363 89
+ 2586 112
s 22365
+ 22366 1
* 757 168
= 22367 22368
imp 22369 89
all 22370
imp 22371 89
+ 22368 1
= 22373 5
imp 22374 89
all 22375
imp 22376 89
= 22367 5
imp 22378 89
all 22379
imp 22380 89
imp 22377 22381
imp 22372 22382
+ 2583 127
s 22384
+ 22385 1
= 22386 17
imp 22387 89
all 22388
imp 22389 89
= 22386 5
imp 22391 89
all 22392
imp 22393 89
imp 108 22394
imp 22390 22395
all 22396
* 359 193
s 22287
spec 125 22399 3784
spec 22397 22398 22400
spec 22383 1358 22401
+ 9127 168
+ 22403 1
= 22404 22355
imp 22405 89
all 22406
imp 22407 89
= 22282 22403
imp 22409 89
all 22410
imp 22411 89
+ 2586 231
= 22367 22413
imp 22414 89
all 22415
imp 22416 89
+ 22413 1
= 22418 5
imp 22419 89
all 22420
imp 22421 89
imp 22422 22381
imp 22417 22423
+ 9749 6
spec 22397 22425 22400
spec 22424 22398 22426
= 22399 22425
= 22281 1
imp 22429 22381
spec 110 22399 3784
spec 22430 22425 22431
+ 3669 5
+ 51 22433
= 1 22403
= 22403 1
+ 3669 9403
+ 1088 219
+ 51 17428
= 22438 22439
+ 17433 8
+ 5 17438
= 22441 22442
all 22443
spec 34 3669 3784
spec 22444 51 22445
spec 22440 5 22446
+ 3669 6
+ 1088 168
= 22449 17428
refl 22448
law 22451
subst 22450 6 9403 9481 22452
+ 1 168
= 22403 22454
* 1 750
= 9766 22456
spec 66 359 3784
spec 22457 1 22458
refl 22425
law 22460
subst 22455 9749 3669 22459 22461
subst 22436 22448 22437 22453 22462
subst 22436 22437 22434 22447 22463
subst 22435 22425 22434 22464 22461
+ 22433 51
+ 1088 17
+ 22467 51
= 22468 1
+ 3669 9458
+ 1088 9462
= 22471 17428
refl 22470
law 22473
subst 22472 9458 9403 9461 22474
+ 22467 1
+ 1088 25
= 22476 22477
+ 17433 5
+ 22479 1
= 22480 22441
all 22481
spec 23 3669 3784
spec 22482 5 22483
spec 22478 51 22484
subst 22469 22470 22437 22475 22485
subst 22469 22437 22434 22447 22486
s 22433
= 1 22468
+ 22433 0
s 22490
+ 22467 0
s 22492
= 22493 193
add0 22433
law 22495
refl 22491
law 22497
subst 22494 22490 22433 22496 22498
addS 22433 0
law 22500
subst 22469 22491 22488 22499 22501
refl 22466
law 22503
subst 22489 22466 22488 22502 22504
= 22281 193
= 22280 42
refl 22287
law 22508
subst 22507 9749 3669 22459 22509
refl 22399
law 22511
subst 22506 22287 22433 22510 22512
subst 22429 22488 22466 22505 22513
subst 22429 22466 22434 22487 22514
subst 22429 22434 22425 22465 22515
mp 22428 22432 22516
mp 22412 22427 22517
+ 9127 750
+ 22519 1
= 22520 22355
imp 22521 89
all 22522
imp 22523 89
= 22404 22519
imp 22525 89
all 22526
imp 22527 89
+ 2586 757
= 22418 22529
imp 22530 89
all 22531
imp 22532 89
+ 22529 1
= 22534 5
imp 22535 89
all 22536
imp 22537 89
imp 22538 22422
imp 22533 22539
+ 2583 357
+ 22541 1
= 22542 17
imp 22543 89
all 22544
imp 22545 89
= 22542 5
imp 22547 89
all 22548
imp 22549 89
imp 108 22550
imp 22546 22551
all 22552
+ 9749 359
spec 125 22425 3784
spec 22553 22554 22555
spec 22540 22398 22556
= 9128 9127
imp 22558 89
all 22559
imp 22560 89
= 9144 2586
imp 22562 89
all 22563
imp 22564 89
+ 2586 5
= 22418 22566
imp 22567 89
all 22568
imp 22569 89
imp 10191 22570
imp 22565 22571
+ 2583 1
= 22573 2583
imp 22574 89
all 22575
imp 22576 89
+ 2583 17
+ 22578 1
+ 2583 5
= 22579 22580
imp 22581 89
all 22582
imp 22583 89
imp 108 22584
imp 22577 22585
all 22586
+ 13721 1
= 22588 112
imp 22589 89
all 22590
imp 22591 89
+ 13721 17
+ 22593 1
= 22594 135
imp 22595 89
all 22596
imp 22597 89
imp 108 22598
imp 22592 22599
all 22600
all 22601
spec 144 9749 3784
spec 22602 9749 22603
spec 22587 6 22604
spec 22572 359 22605
spec 92 9749 3784
mp 22561 22606 22607
mp 895 22608 3784
mp 22528 22557 22609
= 22554 22398
= 22519 1
imp 22612 22538
spec 110 22554 3784
spec 22613 22398 22614
+ 3669 359
= 1 22355
= 22355 1
* 359 219
* 750 9403
= 22620 1
+ 359 3669
+ 1 750
= 8898 22623
spec 15 359 3784
spec 22624 3669 22625
+ 16041 9749
* 750 51
+ 22628 9127
= 22629 1
+ 359 9749
+ 750 9127
= 22632 8898
refl 22631
law 22634
subst 22633 9749 3669 22459 22635
+ 1 9127
= 22629 22637
spec 53 359 3784
refl 22627
law 22640
subst 22638 16041 359 22639 22641
subst 22630 22631 22622 22636 22642
* 750 219
+ 22628 9766
= 22644 22645
* 757 8
+ 3005 11017
= 22647 22648
all 22649
spec 74 359 3784
spec 22650 51 22651
spec 22646 1 22652
subst 22621 22627 22622 22643 22653
subst 22621 22622 22616 22626 22654
= 22355 9766
refl 22398
law 22657
subst 22656 193 219 19368 22658
subst 22618 22619 22616 22655 22659
subst 22617 22398 22616 22660 22658
= 22519 22623
refl 22554
law 22663
subst 22662 9749 3669 22459 22664
subst 22612 22616 22398 22661 22665
mp 22611 22615 22666
mp 22524 22610 22667
mp 22408 22518 22668
mp 22364 22402 22669
= 8898 750
imp 22671 89
all 22672
imp 22673 89
= 8903 757
imp 22675 89
all 22676
imp 22677 89
= 22373 3005
imp 22679 89
all 22680
imp 22681 89
imp 186 22682
imp 22678 22683
= 9448 902
imp 22685 89
all 22686
imp 22687 89
= 4733 11520
imp 22689 89
all 22690
imp 22691 89
imp 108 22692
imp 22688 22693
all 22694
= 16328 112
imp 22696 89
all 22697
imp 22698 89
= 7841 148
imp 22700 89
all 22701
imp 22702 89
imp 108 22703
imp 22699 22704
all 22705
all 22706
spec 157 359 3784
spec 22707 359 22708
spec 22695 193 22709
spec 22684 127 22710
spec 92 359 3784
mp 22674 22711 22712
mp 394 22713 3784
mp 22360 22670 22714
mp 22286 3784 22715
+ 22267 22280
= 22717 1
* 359 147
+ 22719 5
+ 1289 5
* 750 22721
+ 22722 17
= 22723 1
+ 9766 17
= 22723 22725
refl 22720
law 22727
subst 22726 147 112 3784 22728
subst 22724 22721 750 3784 22729
* 127 359
* 17 22731
+ 5 22732
+ 3669 22733
= 1 22723
+ 3669 22732
+ 22736 5
* 359 750
* 112 22738
+ 1088 22739
+ 22740 17
= 22741 1
+ 22732 5
+ 3669 22743
+ 22739 17
+ 1088 22745
= 22746 17428
+ 22739 1
+ 1 22739
= 22748 22749
spec 15 22732 3784
spec 22750 5 22751
refl 22744
law 22753
subst 22747 22743 22733 22752 22754
+ 22740 1
+ 1088 22748
= 22756 22757
spec 22482 22732 22483
spec 22758 5 22759
subst 22742 22744 22734 22755 22760
= 22723 42
= 22722 1
* 17 127
+ 1 22764
* 359 22765
+ 5 1009
* 750 22767
= 22768 1
* 359 22764
+ 9749 22770
* 750 1009
+ 9127 22772
= 22773 1
+ 3669 22770
+ 1088 22772
= 22776 17428
= 22772 1
* 17 1358
* 112 1456
= 22780 313
spec 22457 127 22458
refl 22779
law 22783
subst 22781 1358 22731 22782 22784
* 10168 127
* 10178 1
* 112 9766
= 22787 22788
* 395 1
* 127 59
= 22790 22791
all 22792
spec 86 17 3784
spec 22793 359 22794
spec 22789 127 22795
* 8757 127
* 10253 359
= 22798 3669
spec 22457 17 22458
refl 22797
law 22801
subst 22799 8757 10168 22800 22802
= 1 22798
* 10253 1
* 750 313
= 22805 22806
* 3005 1
* 757 59
= 22808 22809
all 22810
spec 86 359 3784
spec 22811 17 22812
spec 22807 127 22813
subst 22804 22797 22770 22814 22802
subst 22778 22797 22786 22803 22815
subst 22778 22786 22779 22796 22816
subst 22778 22779 22732 22785 22817
refl 22775
law 22819
subst 22777 22770 22732 22818 22820
+ 1 22772
= 22773 22822
refl 22771
law 22824
subst 22823 9749 3669 22459 22825
subst 22774 22775 22736 22821 22826
spec 22650 1 22651
spec 9768 22764 22828
subst 22769 22771 22736 22827 22829
= 22722 9766
= 22721 1
+ 22764 1
+ 1009 1
+ 1 1009
= 22834 22835
spec 15 22764 3784
spec 22836 1 22837
= 22721 13
spec 9750 17 9751
refl 147
law 22841
subst 22839 146 22764 22840 22842
subst 22832 22833 22765 22838 22843
refl 22719
law 22845
subst 22831 147 22765 22844 22846
subst 22763 22766 22736 22830 22847
subst 22762 22719 22736 22848 22728
subst 22724 22737 22734 22761 22849
subst 22735 22720 22734 22850 22728
+ 22732 22433
+ 22739 22467
= 22853 1
+ 22739 17428
= 22855 22757
* 750 757
* 127 22857
+ 22858 8
+ 22858 1
+ 5 22860
= 22859 22861
all 22862
spec 34 22732 3784
spec 22863 3669 22864
spec 22856 5 22865
subst 22854 22744 22734 22755 22866
+ 22732 22287
+ 22739 22280
= 22869 22748
refl 22868
law 22871
subst 22870 22287 22433 22510 22872
+ 1 22280
= 22717 22874
= 22267 1
* 22731 17
* 22738 112
= 22878 1
* 127 10168
* 359 10178
= 22881 1
* 22764 359
* 1009 1
* 112 9749
= 22884 22885
spec 22793 127 22794
spec 22886 359 22887
* 146 359
* 1289 750
= 22890 22456
refl 22889
law 22892
subst 22891 146 22764 22840 22893
= 1 22890
* 1289 1
* 359 313
= 22896 22897
* 9127 1
* 750 59
= 22899 22900
all 22901
spec 86 127 3784
spec 22902 17 22903
spec 22898 359 22904
subst 22895 22889 22880 22905 22893
subst 22882 22889 22883 22894 22906
subst 22882 22883 22732 22888 22907
* 127 8757
* 359 10253
= 22910 9749
refl 22909
law 22912
subst 22911 8757 10168 22800 22913
* 22738 1
* 359 9766
= 22915 22916
spec 22902 359 22903
spec 22917 17 22918
subst 22879 22909 22880 22914 22919
subst 22879 22880 22732 22908 22920
= 22267 1209
refl 22227
law 22923
subst 22922 1358 22731 22782 22924
subst 22876 22877 22732 22921 22925
refl 22288
law 22927
subst 22875 22227 22732 22926 22928
subst 22718 22868 22852 22873 22929
subst 22718 22852 22734 22867 22930
subst 22718 22734 22720 22851 22931
subst 22718 22720 750 22730 22932
mp 22289 22716 22933
intro 22934
mp 22292 22354 22935
intro 22936
mp 22240 3784 3784
intro 22938
intro 22939
mp 22242 3784 22940
intro 22941
dne 22942
mp 22240 22937 22943
intro 22944
mp 394 3784 3784
intro 22946
intro 22947
mp 22242 3784 22948
intro 22949
dne 22950
mp 394 22945 22951
intro 22952
mp 22243 22953 3784
mp 22279 3784 22954
intro 22955
gen 22956
mp 22245 22256 22957
intro 22958
dne 22959
intro 22960
mp 1330 3784 3784
intro 22962
intro 22963
mp 1332 3784 22964
intro 22965
dne 22966
mp 1330 22961 22967
intro 22968
mp 1332 3784 22948
intro 22970
dne 22971
mp 394 22969 22972
intro 22973
mp 1333 22974 3784
mp 22239 3784 22975
intro 22976
gen 22977
mp 1335 22216 22978
intro 22979
dne 22980
intro 22981
intro 22982
intro 22983
intro 22984
gen 22985
gen 22986
gen 22987
gen 22988
gen 22989
mp 1384 22209 22990
intro 22991
+ 902 1001
= 169 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 1266
all 22998
all 22999
+ 750 357
s 23001
* 23002 5
s 23003
= 1291 23004
imp 23005 89
all 23006
imp 23007 89
* 1 23004
+ 23009 1289
= 17 23010
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
imp 23008 23015
imp 23016 89
imp 23017 89
imp 23000 23018
imp 23019 89
imp 23020 89
imp 466 23021
imp 23022 89
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 22161 23029
all 23030
imp 1322 23031
all 23032
= 169 9421
imp 23034 89
all 23035
imp 23036 89
imp 23037 1178
all 23038
all 23039
s 385
+ 23041 1
s 14842
* 23043 5
s 23044
= 23042 23045
imp 23046 89
all 23047
imp 23048 89
* 1 23045
+ 23050 385
= 17 23051
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
imp 23049 23056
imp 23057 89
imp 23058 89
imp 23040 23059
imp 23060 89
imp 23061 89
imp 466 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
imp 18459 23070
all 23071
ind 1322
+ 902 0
= 169 23074
imp 23075 89
all 23076
imp 23077 89
imp 23078 1266
all 23079
all 23080
* 9420 5
s 23082
= 380 23083
imp 23084 89
all 23085
imp 23086 89
* 1 23083
+ 23088 112
= 17 23089
imp 23090 89
all 23091
imp 23092 89
imp 23093 89
imp 23087 23094
imp 23095 89
imp 23096 89
imp 23081 23097
imp 23098 89
imp 23099 89
imp 466 23100
imp 23101 89
imp 23102 89
all 23103
imp 23104 89
imp 23105 89
all 23106
imp 23107 89
= 1 69
= 70 17
imp 16437 1131
spec 1133 112 3784
spec 23111 1 23112
mp 18459 23113 3784
subst 1748 1 51 23114 4111
spec 53 5 3784
subst 23110 51 1 23115 23116
refl 59
law 23118
subst 23109 59 5 23117 23119
imp 749 1266
all 23121
all 23122
= 1589 7864
imp 23124 89
all 23125
imp 23126 89
+ 7869 359
= 17 23128
imp 23129 89
all 23130
imp 23131 89
imp 23132 89
imp 23127 23133
imp 23134 89
imp 23135 89
imp 23123 23136
imp 23137 89
imp 23138 89
imp 466 23139
imp 23140 89
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
= 1 14065
refl 9467
law 23149
subst 23148 9467 17 11427 23150
subst 23147 17 9467 23151 3784
subst 23108 5 59 23120 23152
intro 23153
gen 23154
mp 23072 23073 23155
imp 9520 2265
all 23157
all 23158
imp 23159 9540
imp 23160 89
imp 23161 89
imp 466 23162
imp 23163 89
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
= 5 22456
imp 23171 89
imp 17515 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
imp 23170 23177
imp 10706 1147
imp 23179 89
imp 23180 89
imp 466 23181
imp 23182 89
imp 23183 89
all 23184
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
* 1 757
= 5 23190
imp 23191 89
imp 10611 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23189 23197
all 23198
spec 1219 127 3784
spec 23199 5 23200
spec 23178 1 23201
mp 22161 23202 3784
+ 935 2940
= 169 23204
imp 23205 89
all 23206
imp 23207 89
imp 23208 2265
all 23209
all 23210
s 21928
+ 23212 1
+ 757 360
s 23214
* 23215 5
s 23216
= 23213 23217
imp 23218 89
all 23219
imp 23220 89
* 1 23217
+ 23222 21928
= 17 23223
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
imp 23221 23228
imp 23229 89
imp 23230 89
imp 23211 23231
imp 23232 89
imp 23233 89
imp 466 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
+ 1416 1414
= 169 23243
imp 23244 89
all 23245
imp 23246 89
imp 23247 10366
all 23248
all 23249
s 22993
* 23251 5
s 23252
= 380 23253
imp 23254 89
all 23255
imp 23256 89
* 1 23253
+ 23258 112
= 17 23259
imp 23260 89
all 23261
imp 23262 89
imp 23263 89
imp 23257 23264
imp 23265 89
imp 23266 89
imp 23250 23267
imp 23268 89
imp 23269 89
imp 466 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
* 313 359
* 395 750
= 23280 1
* 112 3669
* 127 1088
= 23283 9741
subst 331 5 3669 3784 11045
refl 23282
law 23286
subst 23284 3669 5 23285 23287
* 1 1009
= 1 23283
= 23283 1
* 1209 359
* 1969 1
* 5 9741
= 23293 23294
spec 86 1 3784
spec 85 112 23296
spec 23295 359 23297
= 23280 22456
= 9741 3579
spec 66 112 3784
spec 23300 1 23301
refl 23279
law 23303
subst 23299 313 1209 23302 23304
= 1 23280
* 7085 1
* 359 59
= 23307 23308
all 23309
spec 86 112 3784
spec 23310 1 23311
spec 22792 359 23312
subst 23306 23279 23282 23313 23304
subst 23291 23279 23292 23305 23314
subst 23291 23292 23289 23298 23315
subst 23290 23282 23289 23316 23287
subst 23281 23292 23289 23298 23305
subst 23281 23289 23282 23317 23318
subst 23281 23282 148 23288 23319
imp 749 10366
all 23321
all 23322
* 2703 935
s 23324
+ 23325 1
= 23326 7864
imp 23327 89
all 23328
imp 23329 89
+ 7869 23324
= 17 23331
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
imp 23330 23336
imp 23337 89
imp 23338 89
imp 23323 23339
imp 23340 89
imp 23341 89
imp 466 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
+ 127 168
= 17207 1
+ 17 127
+ 51 23353
+ 359 231
= 1 23355
= 23355 1
+ 127 9442
+ 359 14054
= 23359 1
+ 51 133
+ 51 17206
= 23362 219
= 2244 10903
spec 15 127 3784
spec 23364 17 23365
refl 23361
law 23367
subst 23363 133 23353 23366 23368
+ 359 219
+ 51 2244
= 23370 23371
+ 750 8
+ 5 8898
= 23373 23374
all 23375
spec 34 127 3784
spec 23376 51 23377
spec 23372 17 23378
subst 23360 23361 23354 23369 23379
= 23355 2244
= 231 1
spec 17135 51 17136
= 1 14057
= 14057 1
= 14066 193
refl 9468
law 23387
subst 23386 9467 17 11427 23388
addS 17 0
law 23390
subst 23385 9468 168 23389 23391
refl 9462
law 23393
subst 23384 9462 168 23392 23394
subst 23382 9462 9442 23383 23395
refl 23351
law 23397
subst 23381 168 9442 23396 23398
subst 23357 23358 23354 23380 23399
subst 23356 23351 23354 23400 23398
+ 23353 51
+ 112 359
+ 23403 51
= 23404 1
+ 51 127
+ 17 23406
+ 112 219
+ 51 113
= 23408 23409
+ 127 8
+ 5 128
= 23411 23412
all 23413
spec 34 17 3784
spec 23414 51 23415
spec 23410 127 23416
+ 17 14062
+ 359 51
+ 112 23419
= 23420 113
spec 23364 51 23365
refl 23418
law 23423
subst 23421 14062 23406 23422 23424
+ 23403 1
+ 112 2244
= 23426 23427
+ 17097 1
= 23429 23411
all 23430
spec 23 17 3784
spec 23431 127 23432
spec 23428 51 23433
subst 23405 23418 23407 23425 23434
subst 23405 23407 23354 23417 23435
s 23353
= 1 23404
+ 23353 0
s 23439
+ 23403 0
s 23441
= 23442 193
add0 23353
law 23444
refl 23440
law 23446
subst 23443 23439 23353 23445 23447
addS 23353 0
law 23449
subst 23405 23440 23437 23448 23450
refl 23402
law 23452
subst 23438 23402 23437 23451 23453
= 17207 193
refl 2351
law 23456
subst 23455 133 23353 23366 23457
subst 23352 23437 23402 23454 23458
subst 23352 23402 23354 23436 23459
subst 23352 23354 23351 23401 23460
+ 935 757
= 169 23462
imp 23463 89
all 23464
imp 23465 89
imp 23466 2265
all 23467
all 23468
+ 757 359
s 23470
* 23471 5
s 23472
= 17797 23473
imp 23474 89
all 23475
imp 23476 89
* 1 23473
+ 23478 10253
= 17 23479
imp 23480 89
all 23481
imp 23482 89
imp 23483 89
imp 23477 23484
imp 23485 89
imp 23486 89
imp 23469 23487
imp 23488 89
imp 23489 89
imp 466 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
+ 1416 902
= 169 23499
imp 23500 89
all 23501
imp 23502 89
imp 23503 10366
all 23504
all 23505
s 1281
* 23507 5
s 23508
= 380 23509
imp 23510 89
all 23511
imp 23512 89
* 1 23509
+ 23514 112
= 17 23515
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 23513 23520
imp 23521 89
imp 23522 89
imp 23506 23523
imp 23524 89
imp 23525 89
imp 466 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
s 23499
= 169 23535
imp 23536 89
all 23537
imp 23538 89
imp 23539 10366
all 23540
all 23541
s 23507
* 23543 5
s 23544
= 10709 23545
imp 23546 89
all 23547
imp 23548 89
* 1 23545
+ 23550 10707
= 17 23551
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
imp 23549 23556
imp 23557 89
imp 23558 89
imp 23542 23559
imp 23560 89
imp 23561 89
imp 466 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23534 23570
spec 17631 133 17632
spec 23571 313 23572
= 17934 23509
imp 23574 89
all 23575
imp 23576 89
+ 23514 2541
= 17 23578
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
imp 23577 23583
imp 23584 89
imp 23585 89
imp 23506 23586
imp 23587 89
imp 23588 89
imp 466 23589
imp 23590 89
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
imp 17515 23597
spec 23598 1 3784
mp 16206 23599 3784
mp 23498 23573 23600
subst 23350 2351 23351 23461 23601
subst 23278 23279 148 23320 23602
intro 23603
mp 3670 3784 3784
intro 23605
intro 23606
mp 22163 3784 23607
intro 23608
dne 23609
mp 3670 23604 23610
intro 23611
mp 16206 3784 3784
intro 23613
intro 23614
mp 22163 3784 23615
intro 23616
dne 23617
mp 16206 23612 23618
intro 23619
mp 22164 23620 3784
mp 23242 3784 23621
intro 23622
gen 23623
mp 22166 23203 23624
intro 23625
dne 23626
intro 23627
gen 23628
intro 23629
gen 23630
mp 23033 23156 23631
intro 23632
gen 23633
gen 23634
gen 23635
mp 1327 22992 23636
intro 23637
= 358 9526
imp 23639 89
all 23640
imp 23641 89
+ 9531 127
= 17 23643
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
imp 23642 23648
imp 23649 89
imp 23650 89
imp 22128 23651
imp 23652 89
imp 23653 89
imp 466 23654
imp 23655 89
imp 23656 89
all 23657
imp 23658 89
imp 23659 89
all 23660
imp 23661 89
imp 22139 104
imp 23662 23663
all 23664
all 23665
imp 1248 23666
all 23667
= 358 453
imp 23669 89
all 23670
imp 23671 89
+ 458 127
= 17 23673
imp 23674 89
all 23675
imp 23676 89
imp 23677 89
imp 23672 23678
imp 23679 89
imp 23680 89
imp 1909 23681
imp 23682 89
imp 23683 89
imp 466 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 1920 104
imp 23692 23693
all 23694
all 23695
ind 1248
imp 18459 1131
spec 1133 17 3784
spec 23698 1 23699
mp 1920 23700 3784
subst 1748 1 51 23701 4111
spec 23698 5 23699
mp 23692 23703 3784
subst 402 51 1 23702 23704
intro 23705
intro 23706
gen 23707
gen 23708
mp 23696 23697 23709
imp 3580 89
imp 19216 23711
imp 23712 89
imp 23713 89
all 23714
imp 10419 18809
imp 23716 89
imp 23717 89
imp 466 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 10349 22162
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 23726 23731
imp 18971 1147
imp 23733 89
imp 23734 89
imp 466 23735
imp 23736 89
imp 23737 89
all 23738
imp 23739 89
imp 23740 89
all 23741
imp 23742 89
imp 18912 23172
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
imp 23743 23748
all 23749
spec 1219 112 3784
spec 23750 17 23751
spec 23732 5 23752
mp 23662 23753 3784
= 17 3669
imp 23755 89
imp 10349 23756
imp 23757 89
imp 23758 89
all 23759
= 358 10425
imp 23761 89
all 23762
imp 23763 89
+ 10430 127
= 17 23765
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 23764 23770
imp 23771 89
imp 23772 89
imp 10419 23773
imp 23774 89
imp 23775 89
imp 466 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
imp 10457 15786
imp 23785 89
imp 23786 89
imp 466 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
imp 17695 10042
imp 23796 89
imp 23797 89
imp 466 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 23806 23172
imp 23807 89
imp 23808 89
all 23809
imp 23810 89
imp 23795 23811
spec 23199 112 23200
spec 23812 5 23813
mp 23784 23814 3784
* 17 750
= 23816 1
mp 23755 3784 3784
intro 23818
intro 23819
mp 23757 3784 23820
intro 23821
dne 23822
subst 311 17 3669 23823 4693
= 23816 22456
imp 10325 16651
imp 23826 89
imp 23827 89
imp 466 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
= 1589 2907
imp 23837 89
all 23838
imp 23839 89
+ 2912 359
= 17 23841
imp 23842 89
all 23843
imp 23844 89
imp 23845 89
imp 23840 23846
imp 23847 89
imp 23848 89
imp 17695 23849
imp 23850 89
imp 23851 89
imp 466 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23806 402
imp 23860 23861
imp 18025 104
imp 17728 23863
all 23864
spec 23865 5 3784
spec 23862 1 23866
= 112 486
imp 23868 89
imp 23836 23869
mp 23836 3784 3784
intro 23871
intro 23872
mp 23870 3784 23873
intro 23874
dne 23875
mp 23836 23867 23876
mp 10349 3784 3784
intro 23878
intro 23879
mp 23757 3784 23880
intro 23881
dne 23882
mp 10349 23877 23883
refl 486
law 23885
subst 23825 5 1 23884 23886
subst 23817 3669 17 23824 23887
mp 23868 3784 3784
intro 23889
intro 23890
mp 23870 3784 23891
intro 23892
dne 23893
subst 9140 486 17 23888 23894
mp 13861 3784 23895
intro 23896
gen 23897
mp 23760 23815 23898
intro 23899
dne 23900
mp 37 3784 23901
intro 23902
gen 23903
mp 23715 23754 23904
intro 23905
dne 23906
intro 23907
intro 23908
gen 23909
gen 23910
intro 23911
gen 23912
mp 23668 23710 23913
gen 23914
mp 1250 23638 23915
intro 23916
imp 23715 89
= 112 3669
imp 23919 89
imp 10349 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
* 360 17
s 23926
= 7 23927
imp 23928 89
all 23929
imp 23930 89
* 1 23927
+ 23932 5
= 112 23933
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
imp 23931 23938
imp 23939 89
imp 23940 89
all 23941
= 359 478
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
imp 476 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
all 23952
spec 589 5 3784
spec 23953 1 23954
spec 587 112 23955
= 127 22456
imp 23957 89
imp 23806 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
spec 23961 1 3784
= 127 459
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
imp 457 23969
imp 23970 89
= 750 478
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 476 23976
imp 23977 89
= 750 1258
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
imp 1257 23983
imp 23984 89
imp 23978 23985
imp 1585 23986
all 23987
all 23988
= 169 1591
imp 23990 89
all 23991
imp 23992 89
+ 1596 17
= 127 23994
imp 23995 89
all 23996
imp 23997 89
imp 23998 89
imp 23993 23999
imp 24000 89
imp 24001 89
imp 23989 24002
imp 24003 89
imp 24004 89
imp 23971 24005
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
spec 10347 17 3784
= 451 10204
imp 24012 89
all 24013
imp 24014 89
* 1 10204
+ 24016 51
= 112 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24015 24022
imp 24023 89
* 489 127
s 24025
= 1165 24026
imp 24027 89
all 24028
imp 24029 89
* 1 24026
+ 24031 1163
= 359 24032
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
imp 24030 24037
imp 24038 89
imp 959 24039
imp 1162 24040
all 24041
all 24042
imp 24043 23941
imp 24044 89
imp 24045 89
imp 24024 24046
imp 24047 89
spec 24008 5 3784
mp 24024 3784 3784
= 380 1414
imp 24051 89
all 24052
imp 24053 89
= 7 630
imp 24055 89
all 24056
imp 24057 89
* 1 630
+ 24059 5
= 750 24060
imp 24061 89
all 24062
imp 24063 89
imp 24064 89
imp 24058 24065
imp 24066 89
* 2096 359
s 24068
= 1253 24069
imp 24070 89
all 24071
imp 24072 89
* 1 24069
+ 24074 1251
= 750 24075
imp 24076 89
all 24077
imp 24078 89
imp 24079 89
imp 24073 24080
imp 24081 89
imp 24067 24082
imp 24054 24083
* 489 750
s 24085
= 2252 24086
imp 24087 89
all 24088
imp 24089 89
* 1 24086
+ 24091 2250
= 757 24092
imp 24093 89
all 24094
imp 24095 89
imp 24096 89
imp 24090 24097
imp 24098 89
imp 766 24099
imp 10454 24100
all 24101
spec 24102 5 3784
spec 24084 1 24103
= 8903 2940
imp 24105 89
all 24106
imp 24107 89
= 380 902
imp 24109 89
all 24110
imp 24111 89
= 9448 5
imp 24113 89
all 24114
imp 24115 89
imp 24116 10191
imp 24112 24117
spec 10200 750 10201
spec 24118 1001 24119
mp 1162 24120 3784
spec 102 750 3784
mp 24108 24121 24122
mp 9520 24104 24123
mp 959 24124 3784
intro 24125
intro 24126
gen 24127
gen 24128
mp 24043 3784 24129
mp 23940 24130 3784
intro 24131
mp 24045 24050 24132
intro 24133
mp 24048 24049 24134
intro 24135
mp 24010 24011 24136
intro 24137
mp 10349 3784 24138
* 9524 17
s 24140
= 1090 24141
imp 24142 89
all 24143
imp 24144 89
* 1 24141
+ 24146 1088
= 112 24147
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
imp 24145 24152
imp 24153 89
= 358 24141
imp 24155 89
all 24156
imp 24157 89
+ 24146 127
= 112 24159
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
imp 24158 24164
imp 24165 89
* 10423 112
s 24167
= 1589 24168
imp 24169 89
all 24170
imp 24171 89
* 1 24168
+ 24173 359
= 127 24174
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
imp 24172 24179
imp 24180 89
= 7 24168
imp 24182 89
all 24183
imp 24184 89
+ 24173 5
= 127 24186
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
imp 24185 24191
imp 24192 89
imp 24193 9140
imp 24181 24194
* 10461 127
s 24196
= 169 24197
imp 24198 89
all 24199
imp 24200 89
* 1 24197
+ 24202 17
= 359 24203
imp 24204 89
all 24205
imp 24206 89
imp 24207 89
imp 24201 24208
imp 24209 89
= 7 24197
imp 24211 89
all 24212
imp 24213 89
+ 24202 5
= 359 24215
imp 24216 89
all 24217
imp 24218 89
imp 24219 89
imp 24214 24220
imp 24221 89
imp 24222 104
imp 24210 24223
all 24224
= 169 630
imp 24226 89
all 24227
imp 24228 89
+ 24059 17
= 750 24230
imp 24231 89
all 24232
imp 24233 89
imp 24234 89
imp 24229 24235
imp 24236 89
imp 24067 104
imp 24237 24238
all 24239
all 24240
= 757 704
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
imp 702 24246
imp 24247 89
= 757 830
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
imp 829 24253
imp 24254 89
imp 24255 104
imp 24248 24256
all 24257
all 24258
all 24259
spec 843 17 3784
spec 24260 5 24261
spec 24241 357 24262
spec 24225 112 24263
spec 24195 3669 24264
mp 24166 24265 3784
= 1477 1001
imp 24267 89
all 24268
imp 24269 89
* 1001 112
s 24271
= 7 24272
imp 24273 89
all 24274
imp 24275 89
* 1 24272
+ 24277 5
= 127 24278
imp 24279 89
all 24280
imp 24281 89
imp 24282 89
imp 24276 24283
imp 24284 89
= 972 24168
imp 24286 89
all 24287
imp 24288 89
+ 24173 970
= 127 24290
imp 24291 89
all 24292
imp 24293 89
imp 24294 89
imp 24289 24295
imp 24296 89
imp 24285 24297
imp 24270 24298
imp 9520 24040
all 24300
spec 24301 127 3784
spec 24299 1 24302
spec 92 357 3784
mp 15770 24303 24304
mp 23940 24305 3784
mp 24154 24266 24306
mp 23919 24139 24307
intro 24308
mp 23922 23964 24309
intro 24310
mp 23963 3784 24311
intro 24312
gen 24313
mp 23942 23956 24314
intro 24315
dne 24316
intro 24317
mp 1146 3784 3784
intro 24319
intro 24320
mp 1148 3784 24321
intro 24322
dne 24323
mp 1146 24318 24324
intro 24325
mp 1008 3784 3784
intro 24327
intro 24328
mp 1148 3784 24329
intro 24330
dne 24331
mp 1008 24326 24332
intro 24333
mp 1149 3784 3784
intro 24335
intro 24336
mp 1151 3784 24337
intro 24338
dne 24339
mp 1149 24334 24340
intro 24341
mp 466 3784 3784
intro 24343
intro 24344
mp 1151 3784 24345
intro 24346
dne 24347
mp 466 24342 24348
intro 24349
mp 1152 24350 3784
mp 23925 3784 24351
intro 24352
gen 24353
mp 1154 3784 24354
intro 24355
dne 24356
mp 23918 3784 24357
intro 24358
gen 24359
mp 1157 3784 24360
intro 24361
dne 24362
intro 24363
gen 24364
gen 24365
gen 24366
mp 1220 23917 24367
intro 24368
= 358 10204
imp 24370 89
all 24371
imp 24372 89
+ 24016 127
= 112 24374
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
imp 24373 24379
imp 24380 89
= 7 10204
imp 24382 89
all 24383
imp 24384 89
+ 24016 5
= 112 24386
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 24385 24391
imp 24392 89
imp 24393 1766
imp 24381 24394
= 169 10214
imp 24396 89
all 24397
imp 24398 89
* 1 10214
+ 24400 17
= 127 24401
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
imp 24399 24406
imp 24407 89
= 7 10214
imp 24409 89
all 24410
imp 24411 89
+ 24400 5
= 127 24413
imp 24414 89
all 24415
imp 24416 89
imp 24417 89
imp 24412 24418
imp 24419 89
imp 24420 104
imp 24408 24421
all 24422
= 750 704
imp 24424 89
all 24425
imp 24426 89
imp 24427 89
imp 702 24428
imp 24429 89
= 750 830
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 829 24435
imp 24436 89
imp 24437 104
imp 24430 24438
all 24439
all 24440
all 24441
spec 843 5 3784
spec 24442 1 24443
spec 841 0 24444
spec 24423 17 24445
spec 24395 51 24446
mp 1118 24447 3784
mp 466 24448 3784
intro 24449
mp 1118 3784 3784
intro 24451
intro 24452
mp 1120 3784 24453
intro 24454
dne 24455
mp 1118 24450 24456
intro 24457
mp 1106 3784 3784
intro 24459
intro 24460
mp 1120 3784 24461
intro 24462
dne 24463
mp 1106 24458 24464
intro 24465
mp 1121 3784 3784
intro 24467
intro 24468
mp 1123 3784 24469
intro 24470
dne 24471
mp 1121 24466 24472
intro 24473
mp 1123 3784 24345
intro 24475
dne 24476
mp 466 24474 24477
intro 24478
mp 1124 24479 3784
mp 2551 3784 24480
intro 24481
gen 24482
mp 1126 3784 24483
intro 24484
dne 24485
mp 2776 3784 24486
intro 24487
gen 24488
mp 1129 3784 24489
intro 24490
dne 24491
intro 24492
gen 24493
gen 24494
mp 1134 24369 24495
intro 24496
mp 288 3784 3784
intro 24498
intro 24499
mp 290 3784 24500
intro 24501
dne 24502
mp 274 24503 10967
mp 610 22215 13642
imp 13861 187
+ 385 5
= 24507 359
imp 24508 89
imp 749 24509
imp 24510 89
= 380 750
imp 24512 89
all 24513
imp 24514 89
+ 1358 17
= 24516 750
imp 24517 89
imp 24515 24518
imp 24519 89
= 16822 750
imp 24521 89
imp 7084 24522
imp 24523 89
imp 13881 403
imp 24525 89
imp 24524 24526
imp 24520 24527
= 358 757
imp 24529 89
all 24530
imp 24531 89
+ 1456 112
= 24533 757
imp 24534 89
imp 24532 24535
imp 24536 89
= 359 5
imp 1766 89
imp 24538 24539
imp 24540 89
imp 9132 24541
imp 24537 24542
all 24543
+ 2675 17
= 24545 902
imp 24546 89
imp 24112 24547
imp 24548 89
imp 19756 403
imp 24550 89
imp 9159 24551
imp 24549 24552
all 24553
all 24554
= 380 935
imp 24556 89
all 24557
imp 24558 89
= 22578 935
imp 24560 89
imp 24559 24561
imp 24562 89
= 11521 935
imp 24564 89
imp 4231 24565
imp 24566 89
imp 24567 405
imp 24563 24568
all 24569
all 24570
all 24571
= 386 1416
imp 24573 89
imp 384 24574
imp 24575 89
imp 7054 405
imp 24576 24577
all 24578
all 24579
all 24580
all 24581
spec 412 359 3784
spec 24582 127 24583
spec 24572 112 24584
spec 24555 5 24585
spec 24544 17 24586
spec 24528 1 24587
mp 24511 24588 3784
mp 1333 24589 3784
mp 13861 3784 3784
intro 24591
intro 24592
mp 24506 24590 24593
intro 24594
dne 24595
intro 24596
mp 1330 24597 22967
intro 24598
mp 394 24599 22972
intro 24600
mp 1333 24601 3784
mp 13861 3784 24602
intro 24603
gen 24604
mp 1335 24505 24605
intro 24606
dne 24607
intro 24608
mp 281 3784 3784
intro 24610
intro 24611
mp 283 3784 24612
intro 24613
dne 24614
mp 281 24609 24615
intro 24616
mp 278 3784 3784
intro 24618
intro 24619
mp 283 3784 24620
intro 24621
dne 24622
mp 278 24617 24623
intro 24624
mp 284 24625 3784
mp 37 3784 24626
intro 24627
gen 24628
mp 286 24504 24629
intro 24630
dne 24631
mp 104 3784 24632
intro 24633
mp 1069 3784 3784
intro 24635
intro 24636
mp 1080 3784 24637
intro 24638
dne 24639
mp 268 24640 3784
subst 1748 1 0 24641 4111
mp 270 3784 3784
intro 24643
intro 24644
mp 290 3784 24645
intro 24646
dne 24647
mp 268 24648 3784
subst 402 0 1 24642 24649
mp 104 3784 24650
intro 24651
mp 10928 24634 24652
intro 24653
dne 24654
intro 24655
intro 24656
gen 24657
gen 24658
gen 24659
gen 24660
mp 1087 24497 24661
intro 24662
= 380 127
imp 24664 89
all 24665
imp 24666 89
imp 24667 1053
imp 24668 89
= 15412 359
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
imp 15411 24674
imp 24675 89
imp 384 24671
imp 24677 89
imp 13861 89
imp 104 24679
= 358 359
imp 24681 89
all 24682
imp 24683 89
+ 395 112
= 24685 359
imp 24686 89
imp 24684 24687
imp 24688 89
+ 8757 127
= 24690 750
imp 24691 89
imp 3109 24692
imp 24693 89
imp 9140 89
imp 37 24695
imp 24696 89
imp 11294 24697
imp 24694 24698
+ 10253 359
= 24700 757
imp 24701 89
imp 8945 24702
imp 24703 89
imp 7690 89
imp 401 24705
imp 24706 89
imp 9132 24707
imp 24704 24708
all 24709
+ 2703 17
= 24711 902
imp 24712 89
imp 24112 24713
imp 24714 89
imp 4200 403
imp 24716 89
imp 9159 24717
imp 24715 24718
all 24719
all 24720
spec 24572 5 24584
spec 24721 112 24722
spec 24710 1 24723
spec 24699 17 24724
mp 24689 24725 3784
mp 24678 24726 3784
mp 24680 24727 24593
intro 24728
dne 24729
intro 24730
mp 384 3784 3784
mp 24670 24732 3784
intro 24733
mp 24678 24731 24734
mp 13861 3784 24735
intro 24736
gen 24737
mp 24672 3784 24738
intro 24739
dne 24740
intro 24741
mp 24673 3784 3784
intro 24743
intro 24744
mp 24675 3784 24745
intro 24746
dne 24747
mp 24673 24742 24748
intro 24749
mp 15411 3784 3784
intro 24751
intro 24752
mp 24675 3784 24753
intro 24754
dne 24755
mp 15411 24750 24756
intro 24757
imp 1328 2734
imp 610 24676
imp 24760 89
imp 24759 24761
mp 24760 3784 3784
intro 24763
intro 24764
mp 24762 3784 24765
intro 24766
dne 24767
mp 610 24768 13642
mp 24676 24758 24769
intro 24770
mp 24667 3784 3784
mp 1052 24772 3784
intro 24773
mp 24669 24771 24774
mp 37 3784 24775
intro 24776
gen 24777
mp 1054 3784 24778
intro 24779
dne 24780
intro 24781
mp 1055 3784 3784
intro 24783
intro 24784
mp 1057 3784 24785
intro 24786
dne 24787
mp 1055 24782 24788
intro 24789
mp 952 3784 3784
intro 24791
intro 24792
mp 1057 3784 24793
intro 24794
dne 24795
mp 952 24790 24796
intro 24797
mp 1059 3784 3784
intro 24799
intro 24800
mp 1061 3784 24801
intro 24802
dne 24803
mp 274 24804 10967
mp 1058 24798 24805
mp 104 3784 24806
intro 24807
mp 312 3784 3784
intro 24809
intro 24810
mp 324 3784 24811
intro 24812
dne 24813
mp 268 24814 3784
subst 1748 1 112 24815 4111
mp 1050 3784 3784
intro 24817
intro 24818
mp 1061 3784 24819
intro 24820
dne 24821
mp 268 24822 3784
subst 402 112 1 24816 24823
mp 104 3784 24824
intro 24825
mp 10928 24808 24826
intro 24827
dne 24828
intro 24829
intro 24830
gen 24831
gen 24832
gen 24833
gen 24834
mp 1068 24663 24835
intro 24836
imp 1158 89
all 24838
imp 24839 89
imp 1046 24840
all 24841
imp 1130 89
all 24843
imp 24844 89
ind 1046
spec 24843 51 3784
mp 520 24847 19609
intro 24848
mp 24845 24846 24849
imp 22139 89
all 24851
imp 24852 89
spec 24851 3361 3784
= 18871 9526
imp 24855 89
all 24856
imp 24857 89
+ 9531 10178
= 17 24859
imp 24860 89
all 24861
imp 24862 89
imp 24863 89
imp 24858 24864
imp 24865 89
imp 24866 89
imp 22128 24867
imp 24868 89
imp 24869 89
imp 466 24870
imp 24871 89
imp 24872 89
all 24873
imp 24874 89
imp 24875 89
all 24876
imp 24877 89
imp 1208 24878
= 18943 1014
imp 24880 89
all 24881
imp 24882 89
+ 1019 18941
= 17 24884
imp 24885 89
all 24886
imp 24887 89
imp 24888 89
imp 24883 24889
imp 24890 89
imp 24891 89
imp 22150 24892
imp 24893 89
imp 24894 89
imp 466 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 24900 89
all 24901
imp 24902 89
imp 1280 24903
all 24904
spec 1042 17 3784
spec 24905 5 24906
spec 24879 1 24907
mp 1000 24908 3784
mp 1039 24854 24909
intro 24910
mp 24853 3784 24911
intro 24912
gen 24913
mp 1045 3784 24914
intro 24915
dne 24916
intro 24917
gen 24918
mp 24842 24850 24919
gen 24920
mp 1048 24837 24921
intro 24922
* 127 750
s 24924
+ 24925 1
= 24926 9526
imp 24927 89
all 24928
imp 24929 89
+ 9531 24924
= 17 24931
imp 24932 89
all 24933
imp 24934 89
imp 24935 89
imp 24930 24936
imp 24937 89
imp 24938 89
imp 22128 24939
imp 24940 89
imp 24941 89
imp 466 24942
imp 24943 89
imp 24944 89
all 24945
imp 24946 89
imp 24947 89
all 24948
imp 24949 89
* 359 757
s 24951
+ 24952 1
= 24953 10425
imp 24954 89
all 24955
imp 24956 89
+ 10430 24951
= 17 24958
imp 24959 89
all 24960
imp 24961 89
imp 24962 89
imp 24957 24963
imp 24964 89
imp 24965 89
imp 10419 24966
imp 24967 89
imp 24968 89
imp 466 24969
imp 24970 89
imp 24971 89
all 24972
imp 24973 89
imp 24974 89
all 24975
imp 24976 89
= 7 627
imp 24978 89
all 24979
imp 24980 89
* 1 627
+ 24982 5
= 750 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
imp 24981 24988
imp 24989 89
imp 24990 485
imp 10416 24991
all 24992
all 24993
imp 24994 89
imp 24965 24995
imp 24996 89
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
all 25001
imp 766 485
imp 10454 25003
all 25004
all 25005
imp 25006 89
imp 15785 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
all 25013
imp 25014 89
= 935 904
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
imp 901 25020
imp 25021 89
imp 25022 485
imp 895 25023
all 25024
all 25025
imp 25026 89
imp 891 25027
imp 25028 89
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
all 25033
imp 25034 89
all 25035
all 25036
spec 927 5 3784
spec 25037 1 25038
spec 925 231 25039
spec 25015 22764 25040
* 750 902
s 25042
+ 25043 1
= 25044 10463
imp 25045 89
all 25046
imp 25047 89
+ 10468 25042
= 17 25049
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 25048 25054
imp 25055 89
imp 25056 89
imp 10457 25057
imp 25058 89
imp 25059 89
imp 466 25060
imp 25061 89
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
all 25066
imp 25067 89
* 757 935
s 25069
+ 25070 1
= 25071 10502
imp 25072 89
all 25073
imp 25074 89
+ 10507 25069
= 17 25076
imp 25077 89
all 25078
imp 25079 89
imp 25080 89
imp 25075 25081
imp 25082 89
imp 25083 89
imp 10499 25084
imp 25085 89
imp 25086 89
imp 466 25087
imp 25088 89
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
= 112 459
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 457 25100
imp 25101 89
= 359 2257
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
imp 2256 25107
imp 25108 89
imp 23949 25109
imp 10454 25110
all 25111
all 25112
= 112 25049
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
imp 25048 25118
imp 25119 89
imp 25120 89
imp 25113 25121
imp 25122 89
imp 25123 89
imp 25102 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
spec 25093 5 3784
spec 25127 1 3784
= 451 10214
imp 25132 89
all 25133
imp 25134 89
+ 24400 51
= 127 25136
imp 25137 89
all 25138
imp 25139 89
imp 25140 89
imp 25135 25141
imp 25142 89
= 219 1001
imp 25144 89
all 25145
imp 25146 89
= 219 2940
imp 25148 89
all 25149
imp 25150 89
= 7 10266
imp 25152 89
all 25153
imp 25154 89
* 1 10266
+ 25156 5
= 359 25157
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
imp 25155 25162
imp 25163 89
imp 25164 24393
imp 25151 25165
spec 24993 0 3784
spec 25166 51 25167
spec 229 359 3784
mp 25147 25168 25169
mp 25143 25170 3784
mp 466 3784 25171
imp 2558 89
* 489 359
s 25174
= 1253 25175
imp 25176 89
all 25177
imp 25178 89
* 1 25175
+ 25180 1251
= 750 25181
imp 25182 89
all 25183
imp 25184 89
imp 25185 89
imp 25179 25186
imp 25187 89
+ 489 1
= 25189 1414
imp 25190 89
all 25191
imp 25192 89
= 2097 1478
imp 25194 89
all 25195
imp 25196 89
* 2096 750
s 25198
= 7 25199
imp 25200 89
all 25201
imp 25202 89
* 1 25199
+ 25204 5
= 757 25205
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
imp 25203 25210
imp 25211 89
* 2096 127
s 25213
= 7 25214
imp 25215 89
all 25216
imp 25217 89
* 1 25214
+ 25219 5
= 359 25220
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
imp 25218 25225
imp 25226 89
imp 25212 25227
imp 25197 25228
* 1 902
imp 911 24990
imp 10496 25231
all 25232
spec 25233 6 3784
spec 25229 25230 25234
= 2097 6
imp 25236 89
all 25237
imp 25238 89
imp 10191 25239
spec 175 6 3784
spec 25240 757 25241
mp 1585 25242 3784
mp 25193 25235 25243
* 231 750
s 25245
= 7 25246
imp 25247 89
all 25248
imp 25249 89
* 1 25246
+ 25251 5
= 757 25252
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
imp 25250 25257
imp 25258 89
= 2252 25199
imp 25260 89
all 25261
imp 25262 89
+ 25204 2250
= 757 25264
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
imp 25263 25269
imp 25270 89
imp 25259 25271
imp 24559 25272
* 489 757
s 25274
= 10353 25275
imp 25276 89
all 25277
imp 25278 89
* 1 25275
+ 25280 10351
= 902 25281
imp 25282 89
all 25283
imp 25284 89
imp 25285 89
imp 25279 25286
imp 25287 89
imp 911 25288
imp 2902 25289
all 25290
spec 25291 5 3784
spec 25273 1 25292
mp 1585 25293 3784
all 25233
imp 10550 945
all 25296
all 25297
= 380 1478
imp 25299 89
all 25300
imp 25301 89
imp 837 25259
imp 25302 25303
imp 25298 25304
= 169 3592
imp 25306 89
all 25307
imp 25308 89
* 168 935
s 25310
= 7 25311
imp 25312 89
all 25313
imp 25314 89
* 1 25311
+ 25316 5
= 1416 25317
imp 25318 89
all 25319
imp 25320 89
imp 25321 89
imp 25315 25322
imp 25323 89
imp 25324 911
imp 25309 25325
all 25326
all 25327
imp 24990 911
imp 10496 25329
imp 25328 25330
all 25331
* 168 1416
s 25333
= 7 25334
imp 25335 89
all 25336
imp 25337 89
* 1 25334
+ 25339 5
= 1469 25340
imp 25341 89
all 25342
imp 25343 89
imp 25344 89
imp 25338 25345
imp 25346 89
imp 25347 944
imp 749 25348
all 25349
all 25350
imp 766 944
imp 952 25352
imp 25351 25353
all 25354
all 25355
* 168 1469
s 25357
= 7 25358
imp 25359 89
all 25360
imp 25361 89
* 1 25358
+ 25363 5
= 1390 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25362 25369
imp 25370 89
= 1416 759
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 756 25376
imp 25377 89
imp 25371 25378
imp 749 25379
all 25380
all 25381
= 902 856
imp 25383 89
all 25384
imp 25385 89
imp 25386 89
imp 854 25387
imp 25388 89
imp 25389 25324
imp 952 25390
imp 25382 25391
all 25392
all 25393
all 25394
* 168 1390
s 25396
= 7 25397
imp 25398 89
all 25399
imp 25400 89
* 1 25397
+ 25402 5
= 1648 25403
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
imp 25401 25408
imp 25409 89
imp 25410 766
imp 749 25411
all 25412
all 25413
imp 959 25347
imp 952 25415
imp 25414 25416
all 25417
all 25418
all 25419
all 25420
= 2764 937
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
imp 934 25426
imp 25427 89
imp 25428 766
imp 749 25429
all 25430
all 25431
= 1390 759
imp 25433 89
all 25434
imp 25435 89
imp 25436 89
imp 756 25437
imp 25438 89
imp 959 25439
imp 952 25440
imp 25432 25441
all 25442
all 25443
all 25444
all 25445
all 25446
spec 968 359 3784
spec 25447 127 25448
spec 25421 112 25449
spec 25395 17 25450
spec 25356 2940 25451
spec 25332 5 25452
spec 25305 1 25453
mp 25295 25454 3784
mp 10416 25455 3784
mp 485 25456 3784
mp 24990 25294 25457
mp 25188 25244 25458
intro 25459
= 25 902
imp 25461 89
all 25462
imp 25463 89
imp 403 10191
imp 121 25465
spec 210 5 3784
spec 25466 757 25467
spec 12299 757 12300
mp 10416 25469 3784
mp 25464 25468 25470
mp 25173 25471 3784
mp 1585 25460 25472
mp 1265 3784 25473
intro 25474
* 17 1416
s 25476
+ 25477 1
* 18552 127
s 25479
= 25478 25480
imp 25481 89
all 25482
imp 25483 89
* 1 25480
+ 25485 25476
= 359 25486
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
imp 25484 25491
imp 25492 89
subst 331 5 757 3784 11045
* 10570 127
s 25495
= 2252 25496
imp 25497 89
all 25498
imp 25499 89
* 1 25496
+ 25501 2250
= 359 25502
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
imp 25500 25507
imp 25508 89
* 1414 112
s 25510
= 7 25511
imp 25512 89
all 25513
imp 25514 89
* 1 25511
+ 25516 5
= 127 25517
imp 25518 89
all 25519
imp 25520 89
imp 25521 89
imp 25515 25522
imp 25523 89
= 3458 25511
imp 25525 89
all 25526
imp 25527 89
+ 25516 757
= 127 25529
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
imp 25528 25534
imp 25535 89
* 1478 127
s 25537
= 1415 25538
imp 25539 89
all 25540
imp 25541 89
* 1 25538
+ 25543 902
= 359 25544
imp 25545 89
all 25546
imp 25547 89
imp 25548 89
imp 25542 25549
imp 25550 89
= 7 25538
imp 25552 89
all 25553
imp 25554 89
+ 25543 5
= 359 25556
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 25555 25561
imp 25562 89
imp 25563 13399
imp 25551 25564
* 1417 359
s 25566
= 169 25567
imp 25568 89
all 25569
imp 25570 89
* 1 25567
+ 25572 17
= 750 25573
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
imp 25571 25578
imp 25579 89
= 7 25567
imp 25581 89
all 25582
imp 25583 89
+ 25572 5
= 750 25585
imp 25586 89
all 25587
imp 25588 89
imp 25589 89
imp 25584 25590
imp 25591 89
imp 25592 104
imp 25580 25593
all 25594
= 169 25246
imp 25596 89
all 25597
imp 25598 89
+ 25251 17
= 757 25600
imp 25601 89
all 25602
imp 25603 89
imp 25604 89
imp 25599 25605
imp 25606 89
imp 25259 104
imp 25607 25608
all 25609
all 25610
= 902 704
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
imp 702 25616
imp 25617 89
= 902 830
imp 25619 89
all 25620
imp 25621 89
imp 25622 89
imp 829 25623
imp 25624 89
imp 25625 104
imp 25618 25626
all 25627
all 25628
all 25629
spec 843 112 3784
spec 25630 17 25631
spec 25611 757 25632
spec 25595 750 25633
spec 25565 1 25634
* 1414 359
s 25636
= 3458 25637
imp 25638 89
all 25639
imp 25640 89
* 1 25637
+ 25642 757
= 750 25643
imp 25644 89
all 25645
imp 25646 89
imp 25647 89
imp 25641 25648
imp 25649 89
= 1415 1414
imp 25651 89
all 25652
imp 25653 89
= 2640 1478
imp 25655 89
all 25656
imp 25657 89
* 1478 750
s 25659
= 7 25660
imp 25661 89
all 25662
imp 25663 89
* 1 25660
+ 25665 5
= 757 25666
imp 25667 89
all 25668
imp 25669 89
imp 25670 89
imp 25664 25671
imp 25672 89
imp 25673 25563
imp 25658 25674
spec 25233 757 3784
spec 25675 750 25676
spec 92 2940 3784
mp 25654 25677 25678
mp 25650 25679 3784
mp 25536 25635 25680
= 169 667
imp 25682 89
all 25683
imp 25684 89
* 1 667
+ 25686 17
= 359 25687
imp 25688 89
all 25689
imp 25690 89
imp 25691 89
imp 25685 25692
imp 25693 89
subst 25694 5 757 3784 3784
mp 25524 25681 25695
subst 25509 750 1 25696 3784
subst 25493 757 5 25494 25697
mp 1265 3784 25698
intro 25699
mp 25173 25475 25700
intro 25701
dne 25702
intro 25703
intro 25704
gen 25705
gen 25706
mp 10419 3784 25707
mp 24965 25708 3784
intro 25709
mp 24968 25172 25710
intro 25711
mp 24971 25131 25712
intro 25713
mp 25129 25130 25714
intro 25715
intro 25716
mp 24994 3784 3784
intro 25718
intro 25719
mp 24996 3784 25720
intro 25721
dne 25722
mp 24994 25717 25723
intro 25724
mp 24965 3784 3784
intro 25726
intro 25727
mp 24996 3784 25728
intro 25729
dne 25730
mp 24965 25725 25731
intro 25732
mp 24997 25733 3784
mp 25095 3784 25734
intro 25735
gen 25736
mp 24999 3784 25737
intro 25738
dne 25739
mp 25068 3784 25740
intro 25741
gen 25742
mp 25002 25041 25743
intro 25744
dne 25745
intro 25746
mp 891 3784 3784
intro 25748
intro 25749
mp 990 3784 25750
intro 25751
dne 25752
mp 891 25747 25753
intro 25754
mp 988 3784 3784
intro 25756
intro 25757
mp 990 3784 25758
intro 25759
dne 25760
mp 988 25755 25761
intro 25762
mp 991 3784 3784
intro 25764
intro 25765
mp 993 3784 25766
intro 25767
dne 25768
mp 991 25763 25769
intro 25770
mp 993 3784 24345
intro 25772
dne 25773
mp 466 25771 25774
intro 25775
mp 994 25776 3784
mp 24977 3784 25777
intro 25778
gen 25779
mp 996 3784 25780
intro 25781
dne 25782
mp 24950 3784 25783
intro 25784
gen 25785
mp 999 3784 25786
intro 25787
dne 25788
intro 25789
gen 25790
gen 25791
gen 25792
mp 1043 24923 25793
intro 25794
* 231 757
s 25796
= 7 25797
imp 25798 89
all 25799
imp 25800 89
* 1 25797
+ 25802 5
= 902 25803
imp 25804 89
all 25805
imp 25806 89
imp 25807 89
imp 25801 25808
imp 25809 89
imp 25810 89
all 25811
imp 944 89
all 25813
imp 25814 89
= 1416 478
imp 25816 89
all 25817
imp 25818 89
imp 25819 89
imp 476 25820
imp 25821 89
imp 25822 89
all 25823
imp 25824 89
all 25825
spec 589 750 3784
spec 25826 359 25827
spec 25815 5 25828
= 169 25797
imp 25830 89
all 25831
imp 25832 89
+ 25802 17
= 902 25834
imp 25835 89
all 25836
imp 25837 89
imp 25838 89
imp 25833 25839
imp 25840 89
* 357 902
s 25842
= 7 25843
imp 25844 89
all 25845
imp 25846 89
* 1 25843
+ 25848 5
= 935 25849
imp 25850 89
all 25851
imp 25852 89
imp 25853 89
imp 25847 25854
imp 25855 89
* 357 750
s 25857
= 169 25858
imp 25859 89
all 25860
imp 25861 89
* 1 25858
+ 25863 17
= 757 25864
imp 25865 89
all 25866
imp 25867 89
imp 25868 89
imp 25862 25869
imp 25870 89
= 7 25858
imp 25872 89
all 25873
imp 25874 89
+ 25863 5
= 757 25876
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
imp 25875 25881
imp 25882 89
imp 25883 104
imp 25871 25884
* 360 757
s 25886
= 169 25887
imp 25888 89
all 25889
imp 25890 89
* 1 25887
+ 25892 17
= 902 25893
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
imp 25891 25898
imp 25899 89
= 7 25887
imp 25901 89
all 25902
imp 25903 89
+ 25892 5
= 902 25905
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
imp 25904 25910
imp 25911 89
imp 25912 104
imp 25900 25913
all 25914
* 231 902
s 25916
= 169 25917
imp 25918 89
all 25919
imp 25920 89
* 1 25917
+ 25922 17
= 935 25923
imp 25924 89
all 25925
imp 25926 89
imp 25927 89
imp 25921 25928
imp 25929 89
= 7 25917
imp 25931 89
all 25932
imp 25933 89
+ 25922 5
= 935 25935
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
imp 25934 25940
imp 25941 89
imp 25942 104
imp 25930 25943
all 25944
all 25945
= 1416 704
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
imp 702 25951
imp 25952 89
= 1416 830
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
imp 829 25958
imp 25959 89
imp 25960 104
imp 25953 25961
all 25962
all 25963
all 25964
spec 843 359 3784
spec 25965 127 25966
spec 25946 17 25967
spec 25915 1 25968
spec 25885 5 25969
imp 25856 25883
imp 24684 25971
imp 895 25325
all 25973
spec 25974 17 3784
spec 25972 1 25975
mp 24667 25976 3784
mp 25810 25977 3784
mp 24067 25970 25978
mp 24237 25979 3784
subst 25856 1 5 25980 3784
mp 25841 3784 25981
intro 25982
gen 25983
mp 25812 25829 25984
intro 25985
dne 25986
intro 25987
intro 25988
intro 25989
gen 25990
gen 25991
gen 25992
gen 25993
gen 25994
gen 25995
gen 25996
mp 969 25795 25997
intro 25998
imp 614 556
imp 223 26000
all 26001
+ 359 17
+ 26003 1
= 26004 5
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
imp 26002 26009
imp 26010 89
imp 26011 89
imp 223 26012
imp 26013 89
imp 26014 89
all 26015
+ 750 112
+ 26017 1
= 26018 5
imp 26019 89
all 26020
imp 26021 89
imp 26022 89
imp 559 26023
imp 26024 89
imp 26025 89
imp 223 26026
imp 26027 89
imp 26028 89
all 26029
imp 26030 89
spec 569 113 3784
spec 26031 5 26032
imp 944 485
imp 1162 26034
all 26035
all 26036
imp 26037 89
imp 1232 26038
imp 26039 89
imp 26040 89
all 26041
imp 26042 89
imp 26043 89
all 26044
imp 26045 89
imp 911 863
imp 895 26047
all 26048
all 26049
imp 26050 89
all 26051
imp 2296 556
imp 223 26053
all 26054
imp 944 863
imp 1162 26056
all 26057
all 26058
imp 26059 89
all 26060
imp 26061 89
imp 16075 26062
imp 26055 26063
imp 223 26064
imp 25324 863
imp 749 26066
all 26067
all 26068
imp 26069 89
all 26070
imp 26071 89
imp 8907 26072
imp 559 26073
imp 223 26074
all 26075
= 1469 759
imp 26077 89
all 26078
imp 26079 89
imp 26080 89
imp 756 26081
imp 26082 89
imp 26083 863
imp 749 26084
all 26085
all 26086
imp 26087 89
all 26088
imp 26089 89
imp 24116 26090
imp 559 26091
imp 223 26092
all 26093
all 26094
spec 876 127 3784
spec 26095 112 26096
spec 26076 17 26097
spec 26065 1 26098
mp 223 26099 3784
mp 26002 26100 3784
= 2244 26003
imp 26102 89
all 26103
imp 26104 89
= 8898 26017
imp 26106 89
all 26107
imp 26108 89
imp 26022 16075
imp 26109 26110
= 8903 17
imp 26112 89
all 26113
imp 26114 89
imp 108 8907
imp 26115 26116
all 26117
spec 125 127 3784
spec 26118 17097 26119
spec 26111 1 26120
= 17097 17097
spec 26103 5 3784
refl 17097
law 26124
mp 26122 26123 26125
intro 26126
mp 26105 26121 26127
mp 26008 26128 3784
mp 13625 26101 26129
imp 25324 485
imp 1585 26131
all 26132
all 26133
imp 26134 89
imp 1604 26135
imp 26136 89
imp 26137 89
all 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
* 360 112
s 26144
= 358 26145
imp 26146 89
all 26147
imp 26148 89
* 1 26145
+ 26150 127
= 5 26151
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
imp 26149 26156
imp 26157 89
= 127 24983
imp 26159 89
all 26160
imp 26161 89
imp 26162 89
imp 24981 26163
imp 26164 89
= 112 24983
imp 26166 89
all 26167
imp 26168 89
imp 26169 89
imp 24981 26170
imp 26171 89
imp 26165 26172
imp 1162 26173
all 26174
all 26175
imp 26176 89
imp 26158 26177
imp 26178 89
imp 26179 89
all 26180
imp 2296 662
imp 223 26182
all 26183
imp 8925 735
imp 223 26185
all 26186
* 1001 127
s 26188
= 169 26189
imp 26190 89
all 26191
imp 26192 89
* 1 26189
+ 26194 17
= 5 26195
imp 26196 89
all 26197
imp 26198 89
imp 26199 89
imp 26193 26200
imp 26201 89
= 359 759
imp 26203 89
all 26204
imp 26205 89
imp 26206 89
imp 756 26207
imp 26208 89
imp 26209 773
imp 1585 26210
all 26211
all 26212
imp 26213 89
imp 26202 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 552 26219
imp 26187 26220
imp 274 26221
imp 552 618
imp 223 26223
all 26224
= 5 24230
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
imp 24229 26230
imp 26231 89
= 750 904
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
imp 901 26237
imp 26238 89
= 112 904
imp 26240 89
all 26241
imp 26242 89
imp 26243 89
imp 901 26244
imp 26245 89
imp 26239 26246
imp 749 26247
all 26248
all 26249
imp 26250 89
imp 26232 26251
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
imp 614 26256
imp 26225 26257
imp 610 26258
all 26259
spec 789 1 3784
spec 788 5 26261
spec 26260 112 26262
spec 26222 17 26263
mp 301 26264 3784
mp 26184 26265 3784
= 26018 17
imp 26267 89
all 26268
imp 26269 89
= 113 26017
imp 26271 89
all 26272
imp 26273 89
+ 757 127
= 128 26275
imp 26276 89
all 26277
imp 26278 89
+ 26275 1
= 26280 5
imp 26281 89
all 26282
imp 26283 89
imp 26284 848
imp 26279 26285
spec 16084 26003 16085
spec 26286 5 26287
+ 17 359
= 26289 26003
spec 26272 359 3784
spec 17135 359 17136
mp 26290 26291 26292
intro 26293
mp 26274 26288 26294
mp 26270 26295 3784
mp 117 26266 26296
imp 25347 485
imp 2936 26298
all 26299
all 26300
imp 26301 89
imp 3445 26302
imp 26303 89
imp 26304 89
all 26305
imp 26306 89
imp 26307 89
all 26308
imp 26309 89
spec 26308 1 3784
imp 944 26172
imp 1162 26312
all 26313
all 26314
imp 26315 89
imp 26158 26316
imp 26317 89
spec 26138 17 3784
mp 26158 3784 3784
= 359 25252
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
imp 25250 26325
imp 26326 89
= 127 25252
imp 26328 89
all 26329
imp 26330 89
imp 26331 89
imp 25250 26332
imp 26333 89
imp 26327 26334
imp 24112 26335
= 359 904
imp 26337 89
all 26338
imp 26339 89
imp 26340 89
imp 901 26341
imp 26342 89
imp 26239 26343
imp 2936 26344
all 26345
spec 26346 5 3784
spec 26336 1 26347
mp 1162 26348 3784
* 231 935
s 26350
= 7 26351
imp 26352 89
all 26353
imp 26354 89
* 1 26351
+ 26356 5
= 1416 26357
imp 26358 89
all 26359
imp 26360 89
imp 26361 89
imp 26355 26362
imp 26363 89
imp 26364 26327
imp 24112 26365
imp 25347 26239
imp 2936 26367
all 26368
spec 26369 5 3784
spec 26366 1 26370
mp 1162 26371 3784
mp 944 26372 3784
mp 26165 26349 26373
intro 26374
intro 26375
gen 26376
gen 26377
mp 26315 26320 26378
intro 26379
mp 26318 26319 26380
intro 26381
mp 26140 26311 26382
intro 26383
intro 26384
mp 26176 3784 3784
intro 26386
intro 26387
mp 26178 3784 26388
intro 26389
dne 26390
mp 26176 26385 26391
intro 26392
intro 26320
intro 26394
mp 26178 3784 26395
intro 26396
dne 26397
mp 26158 26393 26398
intro 26399
mp 26179 26400 3784
mp 26310 3784 26401
intro 26402
gen 26403
mp 26181 26297 26404
intro 26405
dne 26406
mp 26143 3784 26407
intro 26408
gen 26409
mp 26052 26130 26410
intro 26411
dne 26412
intro 26413
mp 26008 3784 3784
intro 26415
intro 26416
mp 26010 3784 26417
intro 26418
dne 26419
mp 26008 26414 26420
intro 26421
mp 26002 3784 3784
intro 26423
intro 26424
mp 26010 3784 26425
intro 26426
dne 26427
mp 26002 26422 26428
intro 26429
mp 26011 3784 3784
intro 26431
intro 26432
mp 26013 3784 26433
intro 26434
dne 26435
mp 26011 26430 26436
intro 26437
intro 19541
intro 26439
mp 26013 3784 26440
intro 26441
dne 26442
mp 223 26438 26443
intro 26444
mp 26014 26445 3784
mp 26046 3784 26446
intro 26447
gen 26448
mp 26016 26033 26449
intro 26450
dne 26451
gen 26452
gen 26453
gen 26454
gen 26455
mp 928 25999 26456
intro 26457
imp 911 26172
imp 15411 26459
all 26460
all 26461
imp 26462 89
all 26463
imp 26464 89
imp 552 26465
all 26466
spec 26466 5 3784
mp 10285 26468 10400
intro 26469
= 169 357
imp 26471 89
all 26472
imp 26473 89
imp 26474 26459
all 26475
all 26476
imp 26477 89
all 26478
imp 26479 89
imp 253 26480
imp 26466 26481
all 26482
= 2 17
imp 26484 89
all 26485
imp 26486 89
imp 470 864
all 26488
all 26489
imp 26490 89
all 26491
imp 26492 89
imp 26487 26493
ind 26466
= 0 478
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
imp 476 26500
imp 26501 89
imp 24990 26502
imp 470 26503
all 26504
all 26505
spec 26491 0 3784
= 169 17
imp 26508 89
all 26509
imp 26510 89
spec 181 5 3784
= 380 0
imp 26513 89
all 26514
imp 26515 89
imp 97 10191
imp 26516 26517
spec 10200 0 10201
spec 26518 5 26519
mp 470 26520 3784
spec 97 5 3784
mp 26487 26521 26522
mp 26511 26512 26523
intro 26524
dne 26525
intro 26526
intro 26527
gen 26528
gen 26529
mp 26506 26507 26530
intro 26531
intro 26532
mp 26494 26495 26533
= 169 360
imp 26535 89
all 26536
imp 26537 89
imp 944 773
imp 26538 26539
all 26540
all 26541
imp 26542 89
all 26543
imp 26544 89
imp 25259 89
all 26546
imp 911 89
all 26548
imp 26549 89
= 935 478
imp 26551 89
all 26552
imp 26553 89
imp 26554 89
imp 476 26555
imp 26556 89
imp 26557 89
all 26558
imp 26559 89
all 26560
spec 589 359 3784
spec 26561 127 26562
spec 26550 5 26563
imp 25324 26246
imp 1005 26565
all 26566
all 26567
imp 26568 89
all 26569
imp 26570 89
* 357 359
s 26572
= 169 26573
imp 26574 89
all 26575
imp 26576 89
* 1 26573
+ 26578 17
= 5 26579
imp 26580 89
all 26581
imp 26582 89
imp 26583 89
imp 26577 26584
imp 26585 89
imp 26343 26246
imp 895 26587
all 26588
all 26589
imp 26590 89
imp 26586 26591
imp 26592 89
imp 26593 89
all 26594
= 59 750
imp 26596 89
all 26597
imp 26598 89
imp 2296 26599
imp 223 26600
all 26601
* 360 750
s 26603
= 169 26604
imp 26605 89
all 26606
imp 26607 89
* 1 26604
+ 26609 17
= 5 26610
imp 26611 89
all 26612
imp 26613 89
imp 26614 89
imp 26608 26615
imp 26616 89
= 750 937
imp 26618 89
all 26619
imp 26620 89
imp 26621 89
imp 934 26622
imp 26623 89
= 112 937
imp 26625 89
all 26626
imp 26627 89
imp 26628 89
imp 934 26629
imp 26630 89
imp 26624 26631
imp 1162 26632
all 26633
all 26634
imp 26635 89
imp 26617 26636
imp 26637 89
imp 26638 89
all 26639
imp 26640 89
imp 2296 26641
imp 26602 26642
imp 2230 26643
= 59 757
imp 26645 89
all 26646
imp 26647 89
imp 552 26648
imp 223 26649
all 26650
= 5 25834
imp 26652 89
all 26653
imp 26654 89
imp 26655 89
imp 25833 26656
imp 26657 89
= 757 25317
imp 26659 89
all 26660
imp 26661 89
imp 26662 89
imp 25315 26663
imp 26664 89
= 112 25317
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
imp 25315 26670
imp 26671 89
imp 26665 26672
imp 749 26673
all 26674
all 26675
imp 26676 89
imp 26658 26677
imp 26678 89
imp 26679 89
all 26680
imp 26681 89
imp 8925 26682
imp 26651 26683
imp 1451 26684
all 26685
= 902 759
imp 26687 89
all 26688
imp 26689 89
imp 26690 89
imp 756 26691
imp 26692 89
imp 26693 773
imp 749 26694
all 26695
all 26696
imp 26697 89
imp 745 26698
imp 26699 89
imp 26700 89
all 26701
imp 26702 89
imp 552 26703
imp 738 26704
imp 274 26705
all 26706
all 26707
spec 789 5 3784
spec 26708 112 26709
spec 26686 17 26710
spec 26644 1 26711
mp 610 26712 3784
imp 15516 26599
imp 223 26714
spec 26715 1 3784
mp 223 26716 3784
imp 13625 108
imp 16255 26718
spec 124 112 19132
spec 26719 359 26720
mp 614 26721 3784
mp 16071 26722 3784
mp 8925 26717 26723
intro 26724
intro 26725
gen 26726
mp 621 26713 26727
= 8903 127
imp 26729 89
all 26730
imp 26731 89
imp 24116 108
imp 25464 26733
spec 124 750 19132
spec 26734 112 26735
* 357 757
s 26737
= 7 26738
imp 26739 89
all 26740
imp 26741 89
* 1 26738
+ 26743 5
= 902 26744
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
imp 26742 26749
imp 26750 89
imp 26751 15806
imp 944 15849
all 26753
= 8 1416
imp 26755 89
all 26756
imp 26757 89
imp 25822 26758
all 26759
all 26760
spec 794 750 3784
spec 26761 359 26762
spec 26754 17 26763
spec 26752 1 26764
mp 25259 26765 3784
mp 15516 26736 26766
mp 26732 26767 3784
mp 614 26728 26768
imp 25347 26631
imp 9520 26770
all 26771
all 26772
imp 26773 89
all 26774
imp 26775 89
spec 26774 1 3784
imp 5116 89
= 380 757
imp 26779 89
all 26780
imp 26781 89
= 750 25935
imp 26783 89
all 26784
imp 26785 89
imp 26786 89
imp 25934 26787
imp 26788 89
= 127 25935
imp 26790 89
all 26791
imp 26792 89
imp 26793 89
imp 25934 26794
imp 26795 89
imp 26789 26796
imp 26782 26797
= 359 25317
imp 26799 89
all 26800
imp 26801 89
imp 26802 89
imp 25315 26803
imp 26804 89
imp 26665 26805
imp 1585 26806
all 26807
spec 26808 5 3784
spec 26798 1 26809
mp 895 26810 3784
* 231 1416
s 26812
= 7 26813
imp 26814 89
all 26815
imp 26816 89
* 1 26813
+ 26818 5
= 1469 26819
imp 26820 89
all 26821
imp 26822 89
imp 26823 89
imp 26817 26824
imp 26825 89
imp 26826 26789
imp 26782 26827
imp 25371 26665
imp 1585 26829
all 26830
spec 26831 5 3784
spec 26828 1 26832
mp 895 26833 3784
mp 25324 26834 3784
mp 26343 26811 26835
intro 26836
spec 25466 359 25467
spec 12299 359 12300
mp 1005 26839 3784
mp 16095 26838 26840
mp 26778 26841 3784
mp 895 26837 26842
mp 26246 3784 26843
intro 26844
* 6 902
s 26846
= 169 26847
imp 26848 89
all 26849
imp 26850 89
* 1 26847
+ 26852 17
= 127 26853
imp 26854 89
all 26855
imp 26856 89
imp 26857 89
imp 26851 26858
imp 26859 89
subst 331 5 359 3784 11045
* 1001 935
s 26862
= 7 26863
imp 26864 89
all 26865
imp 26866 89
* 1 26863
+ 26868 5
= 1416 26869
imp 26870 89
all 26871
imp 26872 89
imp 26873 89
imp 26867 26874
imp 26875 89
* 2940 902
s 26877
= 7 26878
imp 26879 89
all 26880
imp 26881 89
* 1 26878
+ 26883 5
= 127 26884
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
imp 26882 26889
imp 26890 89
= 358 26863
imp 26892 89
all 26893
imp 26894 89
+ 26868 127
= 1416 26896
imp 26897 89
all 26898
imp 26899 89
imp 26900 89
imp 26895 26901
imp 26902 89
* 2940 1416
s 26904
= 1589 26905
imp 26906 89
all 26907
imp 26908 89
* 1 26905
+ 26910 359
= 1469 26911
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
imp 26909 26916
imp 26917 89
= 7 26905
imp 26919 89
all 26920
imp 26921 89
+ 26910 5
= 1469 26923
imp 26924 89
all 26925
imp 26926 89
imp 26927 89
imp 26922 26928
imp 26929 89
imp 26930 9140
imp 26918 26931
* 1414 1469
s 26933
= 169 26934
imp 26935 89
all 26936
imp 26937 89
* 1 26934
+ 26939 17
= 1390 26940
imp 26941 89
all 26942
imp 26943 89
imp 26944 89
imp 26938 26945
imp 26946 89
= 7 26934
imp 26948 89
all 26949
imp 26950 89
+ 26939 5
= 1390 26952
imp 26953 89
all 26954
imp 26955 89
imp 26956 89
imp 26951 26957
imp 26958 89
imp 26959 104
imp 26947 26960
all 26961
* 231 1390
s 26963
= 169 26964
imp 26965 89
all 26966
imp 26967 89
* 1 26964
+ 26969 17
= 1648 26970
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
imp 26968 26975
imp 26976 89
= 7 26964
imp 26978 89
all 26979
imp 26980 89
+ 26969 5
= 1648 26982
imp 26983 89
all 26984
imp 26985 89
imp 26986 89
imp 26981 26987
imp 26988 89
imp 26989 104
imp 26977 26990
all 26991
all 26992
= 2764 704
imp 26994 89
all 26995
imp 26996 89
imp 26997 89
imp 702 26998
imp 26999 89
= 2764 830
imp 27001 89
all 27002
imp 27003 89
imp 27004 89
imp 829 27005
imp 27006 89
imp 27007 104
imp 27000 27008
all 27009
all 27010
all 27011
spec 843 935 3784
spec 27012 902 27013
spec 26993 359 27014
spec 26962 112 27015
spec 26932 1 27016
mp 26903 27017 3784
mp 26876 27018 3784
subst 26891 112 1 27019 3784
intro 27020
* 6 1416
s 27022
= 169 27023
imp 27024 89
all 27025
imp 27026 89
* 1 27023
+ 27028 17
= 1469 27029
imp 27030 89
all 27031
imp 27032 89
imp 27033 89
imp 27027 27034
imp 27035 89
subst 2604 359 5 26861 8932
subst 27036 5 359 27037 3784
mp 26876 27021 27038
subst 26860 359 5 26861 27039
mp 26246 3784 27040
intro 27041
mp 26778 26845 27042
intro 27043
dne 27044
intro 27045
intro 27046
gen 27047
gen 27048
mp 26568 26777 27049
intro 27050
intro 27051
mp 26590 3784 3784
intro 27053
intro 27054
mp 26592 3784 27055
intro 27056
dne 27057
mp 26590 27052 27058
intro 27059
mp 26586 3784 3784
intro 27061
intro 27062
mp 26592 3784 27063
intro 27064
dne 27065
mp 26586 27060 27066
intro 27067
mp 26593 27068 3784
mp 26776 3784 27069
intro 27070
gen 27071
mp 26595 26769 27072
intro 27073
dne 27074
mp 26571 3784 27075
intro 27076
gen 27077
mp 26547 26564 27078
intro 27079
dne 27080
mp 26545 3784 27081
intro 27082
gen 27083
mp 26464 19463 27084
intro 27085
dne 27086
intro 27087
= 25 168
imp 27089 89
all 27090
imp 27091 89
imp 186 108
imp 27092 27093
spec 124 193 19132
spec 27094 17 27095
spec 102 1 3784
mp 102 27096 27097
mp 253 27098 3784
mp 552 27088 27099
intro 27100
intro 27101
gen 27102
mp 26483 26534 27103
mp 26467 26470 27104
intro 27105
intro 27106
intro 27107
gen 27108
gen 27109
gen 27110
gen 27111
mp 877 26458 27112
intro 27113
+ 712 5
= 27115 359
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
imp 829 27120
imp 27121 89
+ 712 17
= 27123 359
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
imp 702 27128
imp 27129 89
= 380 26573
imp 27131 89
all 27132
imp 27133 89
* 26573 1
+ 27135 112
= 27136 750
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
imp 27134 27141
imp 27142 89
= 7 26573
imp 27144 89
all 27145
imp 27146 89
+ 27135 5
= 27148 750
imp 27149 89
all 27150
imp 27151 89
imp 27152 89
imp 27147 27153
imp 27154 89
imp 27155 402
imp 27143 27156
* 26604 1
+ 27158 17
= 27159 757
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 26608 27164
imp 27165 89
= 7 26604
imp 27167 89
all 27168
imp 27169 89
+ 27158 5
= 27171 757
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
imp 27170 27176
imp 27177 89
imp 27178 104
imp 27166 27179
all 27180
= 800 902
imp 27182 89
all 27183
imp 27184 89
imp 27185 89
imp 799 27186
imp 27187 89
= 237 902
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
imp 235 27193
imp 27194 89
imp 27195 104
imp 27188 27196
all 27197
all 27198
spec 819 127 3784
spec 27199 471 27200
spec 27181 5 27201
spec 27157 1 27202
+ 26578 5
= 750 27204
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
imp 27147 27209
imp 27210 89
imp 27211 27155
* 752 1
+ 27213 5
= 27214 757
imp 27215 89
all 27216
imp 27217 89
imp 27218 89
imp 756 27219
imp 27220 89
imp 766 27221
all 27222
= 902 478
imp 27224 89
all 27225
imp 27226 89
imp 27227 89
imp 476 27228
imp 27229 89
= 572 902
imp 27231 89
all 27232
imp 27233 89
imp 27234 89
imp 476 27235
imp 27236 89
imp 27230 27237
all 27238
all 27239
spec 824 127 3784
spec 27240 112 27241
spec 27223 17 27242
spec 27212 5 27243
mp 711 27244 3784
mp 27130 27203 27245
spec 27212 1 27243
mp 837 27247 3784
mp 27122 27246 27248
intro 27249
intro 27250
gen 27251
gen 27252
gen 27253
gen 27254
gen 27255
mp 844 27114 27256
intro 27257
mp 476 3784 3784
intro 27259
intro 27260
mp 484 3784 27261
intro 27262
dne 27263
mp 476 3784 27264
mp 482 3784 3784
intro 27266
intro 27267
mp 484 3784 27268
intro 27269
dne 27270
spec 27125 1 3784
* 670 5
+ 27273 17
= 27274 1
subst 3024 127 478 3784 16142
= 27274 42
= 712 703
spec 66 472 3784
spec 27278 1 27279
refl 572
law 27281
subst 27277 571 477 27280 27282
subst 27275 478 127 27276 27283
mp 573 27272 27284
intro 27285
mp 27127 3784 27286
intro 27287
gen 27288
mp 481 27271 27289
intro 27290
dne 27291
mp 576 27265 27292
intro 27293
intro 27294
gen 27295
gen 27296
gen 27297
gen 27298
mp 825 27258 27299
intro 27300
imp 370 89
all 27302
+ 365 17
= 366 27304
= 14058 17134
imp 27306 13881
= 10903 13
imp 27308 24538
all 27309
spec 46 112 3784
spec 27310 17 27311
spec 27307 365 27312
+ 23926 127
= 27314 1
* 360 1
+ 27316 112
+ 23926 112
= 27317 27318
spec 15609 1 15610
= 380 360
imp 27321 89
all 27322
imp 27323 89
= 358 1001
imp 27325 89
all 27326
imp 27327 89
+ 1182 112
= 27329 750
+ 27316 127
= 27331 750
imp 27332 204
imp 27330 27333
imp 27328 27334
= 1589 2940
imp 27336 89
all 27337
imp 27338 89
+ 1590 127
= 27340 757
* 1001 1
+ 27342 359
= 27343 757
imp 27344 204
imp 27341 27345
imp 27339 27346
all 27347
= 1477 1414
imp 27349 89
all 27350
imp 27351 89
+ 2941 359
= 27353 902
* 2940 1
+ 27355 17
= 27356 902
imp 27357 204
imp 27354 27358
imp 27352 27359
all 27360
all 27361
= 358 1478
imp 27363 89
all 27364
imp 27365 89
+ 2906 112
= 27367 935
* 1414 1
+ 27369 17
= 27370 935
imp 27371 204
imp 27368 27372
imp 27366 27373
all 27374
all 27375
all 27376
= 366 1416
= 369 1416
imp 27379 204
imp 27378 27380
imp 364 27381
all 27382
all 27383
all 27384
all 27385
spec 378 359 3784
spec 27386 127 27387
spec 27377 17 27388
spec 27362 112 27389
spec 27348 1 27390
spec 27335 5 27391
mp 27324 27392 3784
mp 370 27393 3784
mp 367 27394 3784
mp 108 27320 27395
= 1589 1001
imp 27397 89
all 27398
imp 27399 89
= 27314 750
= 27317 750
imp 27402 552
imp 27401 27403
imp 27400 27404
= 1477 2940
imp 27406 89
all 27407
imp 27408 89
+ 1590 359
= 27410 757
+ 27342 127
= 27412 757
imp 27413 204
imp 27411 27414
imp 27409 27415
all 27416
= 3458 1414
imp 27418 89
all 27419
imp 27420 89
+ 2941 750
= 27422 902
imp 27423 27358
imp 27421 27424
all 27425
all 27426
spec 27377 112 27388
spec 27427 17 27428
spec 27417 5 27429
spec 27405 1 27430
mp 364 27431 3784
mp 367 27432 3784
mp 370 27433 3784
mp 204 27396 27434
subst 331 5 1 27435 11045
subst 1748 1 5 27436 4111
refl 27304
law 27438
subst 27319 5 1 27437 27439
= 1 27329
refl 369
law 27442
subst 27441 369 359 3784 27443
subst 4208 369 27304 27440 27444
subst 27315 359 27304 27445 3784
mp 27305 27313 27446
mp 13861 3784 27447
intro 27448
gen 27449
mp 27303 3784 27450
intro 27451
dne 27452
mp 37 3784 27453
intro 27454
gen 27455
mp 803 3784 27456
intro 27457
dne 27458
intro 27459
mp 811 3784 3784
intro 27461
intro 27462
mp 813 3784 27463
intro 27464
dne 27465
mp 811 27460 27466
intro 27467
mp 235 3784 3784
intro 27469
intro 27470
mp 813 3784 27471
intro 27472
dne 27473
mp 235 27468 27474
intro 27475
mp 814 27476 3784
intro 27477
mp 804 3784 3784
intro 27479
intro 27480
mp 806 3784 27481
intro 27482
dne 27483
mp 804 27478 27484
intro 27485
mp 799 3784 3784
intro 27487
intro 27488
mp 806 3784 27489
intro 27490
dne 27491
mp 799 27486 27492
intro 27493
mp 807 27494 3784
intro 27495
intro 27496
gen 27497
gen 27498
gen 27499
gen 27500
mp 820 27301 27501
intro 27502
+ 5 477
= 27504 127
spec 16253 477 3784
* 5 670
+ 17 27507
= 27508 1
spec 9459 477 9460
subst 27509 478 127 27276 27510
mp 27505 27506 27511
intro 27512
mp 16255 3784 27513
intro 27514
gen 27515
mp 481 27271 27516
intro 27517
dne 27518
intro 27519
gen 27520
gen 27521
gen 27522
gen 27523
mp 795 27503 27524
intro 27525
* 6 359
s 27527
* 27528 1
* 26573 17
s 27530
= 27529 27531
imp 27532 89
all 27533
imp 27534 89
imp 278 27535
all 27536
imp 27537 89
all 27538
imp 204 618
imp 223 27540
all 27541
* 6 750
s 27543
* 27544 1
* 25246 17
s 27546
= 27545 27547
imp 27548 89
all 27549
imp 27550 89
imp 253 27551
all 27552
imp 27553 89
all 27554
imp 27555 89
imp 27542 27556
imp 610 27557
spec 684 17 3784
spec 27558 5 27559
mp 274 27560 3784
mp 738 27561 3784
+ 26578 112
= 5 27563
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
imp 27134 27568
imp 27569 89
imp 911 26246
imp 895 27571
all 27572
all 27573
imp 27574 89
imp 27570 27575
imp 27576 89
imp 27577 89
all 27578
imp 27579 89
s 27273
* 669 359
+ 27582 17
* 27581 27583
+ 359 27584
= 27585 704
imp 27586 89
all 27587
imp 27588 89
imp 27589 89
imp 702 27590
imp 27591 89
* 26604 112
s 27593
* 26603 757
+ 27595 127
* 27594 27596
+ 757 27597
= 27598 759
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
imp 756 27603
imp 27604 89
imp 766 27605
imp 749 27606
all 27607
all 27608
imp 27609 89
imp 27592 27610
imp 27611 89
s 571
* 471 127
+ 27614 5
* 27613 27615
+ 127 27616
spec 27578 27617 3784
= 25 669
imp 27619 89
all 27620
imp 27621 89
imp 121 12298
spec 175 5 3784
spec 27623 471 27624
= 128 669
imp 27626 89
all 27627
imp 27628 89
= 25 127
imp 27630 89
all 27631
imp 27632 89
imp 13625 121
imp 16026 27634
spec 16595 112 16596
spec 27635 471 27636
mp 27633 27637 3784
+ 10265 1
= 27639 669
imp 27640 89
all 27641
imp 27642 89
= 128 10265
imp 27644 89
all 27645
imp 27646 89
= 2244 14034
imp 27648 89
all 27649
imp 27650 89
= 14542 5
imp 27652 89
all 27653
imp 27654 89
imp 27655 13625
imp 27651 27656
= 8898 17
imp 27658 89
all 27659
imp 27660 89
imp 108 16075
imp 27661 27662
all 27663
spec 125 112 3784
spec 27664 4113 27665
spec 27657 471 27666
= 112 4113
imp 9140 13625
spec 110 112 3784
spec 27669 4113 27670
= 1 10265
refl 4113
law 27673
subst 27672 4113 112 14082 27674
mp 27668 27671 27675
mp 27647 27667 27676
= 219 357
imp 27678 89
all 27679
imp 27680 89
= 14542 365
imp 27682 89
all 27683
imp 27684 89
imp 13625 27685
imp 27681 27686
= 219 360
imp 27688 89
all 27689
imp 27690 89
= 14629 1182
imp 27692 89
all 27693
imp 27694 89
imp 108 27695
imp 27691 27696
all 27697
= 14629 148
imp 27699 89
all 27700
imp 27701 89
imp 108 27702
imp 274 27703
all 27704
all 27705
spec 157 51 3784
spec 27706 168 27707
spec 27698 112 27708
spec 27687 112 27709
spec 229 17 3784
mp 18686 27710 27711
mp 14123 27712 14144
mp 27643 27677 27713
mp 27629 27638 27714
mp 27622 27625 27715
mp 702 3784 27716
* 1 27615
+ 27718 127
* 27719 472
+ 27720 5
= 27617 27721
spec 27587 27719 3784
s 712
* 27724 27583
+ 359 27725
* 1 27583
+ 27727 359
* 27728 670
+ 27729 17
= 27726 27730
s 27135
* 26572 750
+ 27733 5
* 27732 27734
+ 750 27735
* 1 27734
+ 27737 750
* 27738 26573
+ 27739 5
= 27736 27740
all 27741
s 27158
* 26603 17
+ 27744 5
* 27743 27745
+ 17 27746
* 1 27745
+ 27748 17
* 27749 26604
+ 27750 5
= 27747 27751
all 27752
all 27753
spec 697 471 3784
spec 27754 127 27755
spec 27742 5 27756
spec 27731 1 27757
mp 27722 27723 27758
intro 27759
mp 27589 27717 27760
intro 27761
mp 27592 3784 27762
= 27213 27597
imp 27764 89
all 27765
imp 27766 89
* 25797 1
= 27768 5
imp 27769 89
all 27770
imp 27771 89
+ 902 5
= 27773 25834
imp 27774 89
all 27775
imp 27776 89
imp 27777 89
imp 25833 27778
imp 27779 89
imp 27772 27780
imp 25841 27781
+ 27733 112
* 27531 27783
= 169 25843
imp 27785 89
all 27786
imp 27787 89
+ 25848 17
= 935 27789
imp 27790 89
all 27791
imp 27792 89
imp 27793 89
imp 27788 27794
imp 27795 89
* 25843 1
= 27797 5
imp 27798 89
all 27799
imp 27800 89
+ 935 5
= 27802 27789
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
imp 27788 27807
imp 27808 89
imp 27801 27809
imp 27796 27810
all 27811
= 169 26351
imp 27813 89
all 27814
imp 27815 89
+ 26356 17
= 1416 27817
imp 27818 89
all 27819
imp 27820 89
imp 27821 89
imp 27816 27822
imp 27823 89
* 26351 1
= 27825 5
imp 27826 89
all 27827
imp 27828 89
+ 1416 5
= 27830 27817
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
imp 27816 27835
imp 27836 89
imp 27829 27837
imp 27824 27838
all 27839
all 27840
= 1469 704
imp 27842 89
all 27843
imp 27844 89
imp 27845 89
imp 702 27846
imp 27847 89
+ 1469 5
= 27849 704
imp 27850 89
all 27851
imp 27852 89
imp 27853 89
imp 702 27854
imp 27855 89
imp 716 27856
imp 27848 27857
all 27858
all 27859
all 27860
spec 730 750 3784
spec 27861 359 27862
spec 27841 5 27863
spec 27812 1 27864
spec 27782 27784 27865
mp 766 27866 3784
= 27213 27594
imp 27868 89
all 27869
imp 27870 89
* 1001 757
s 27872
* 27873 127
s 27874
= 27768 27875
imp 27876 89
all 27877
imp 27878 89
* 27875 5
= 27768 27880
imp 27881 89
all 27882
imp 27883 89
imp 27879 27884
= 27797 17
imp 27886 89
all 27887
imp 27888 89
= 27797 69
imp 27890 89
all 27891
imp 27892 89
imp 27889 27893
all 27894
spec 540 27528 3784
spec 27895 27531 27896
spec 27885 27783 27897
* 6 757
s 27899
* 27900 1
= 27901 27875
imp 27902 89
all 27903
imp 27904 89
imp 7084 27905
spec 27906 5 3784
mp 749 27907 3784
mp 27871 27898 27908
mp 27767 27867 27909
intro 27910
intro 27911
gen 27912
gen 27913
mp 27609 27763 27914
intro 27915
mp 27612 27618 27916
intro 27917
mp 27580 3784 27918
intro 27919
gen 27920
mp 27539 27562 27921
intro 27922
dne 27923
intro 27924
intro 27925
intro 27926
gen 27927
gen 27928
gen 27929
gen 27930
mp 790 27526 27931
intro 27932
mp 702 3784 3784
intro 27934
intro 27935
mp 710 3784 27936
intro 27937
dne 27938
mp 702 3784 27939
mp 708 3784 3784
intro 27941
intro 27942
mp 710 3784 27943
intro 27944
dne 27945
+ 750 17
= 27947 27563
imp 27948 89
all 27949
imp 27950 89
= 27135 17
imp 27952 89
all 27953
+ 757 112
+ 26609 127
= 27955 27956
imp 27957 89
all 27958
imp 27959 89
* 8 26573
+ 27961 112
= 27947 27962
spec 27958 8 3784
* 18 26604
+ 27965 127
= 17134 27966
* 5 26573
+ 27968 112
subst 2599 750 27969 3784 13551
* 17 26604
+ 27971 127
+ 27972 1
= 27973 27966
* 26604 5
= 1 27975
refl 27135
law 27977
subst 27976 27135 17 3784 27978
subst 311 17 27135 27979 4693
+ 27972 27975
= 27981 1
* 1 22731
* 5 22731
+ 486 112
+ 27984 27985
+ 5 27986
+ 3669 27987
+ 27983 27988
+ 1 27989
= 1 27966
= 27966 1
+ 27984 486
+ 5 27993
+ 3669 27994
+ 27983 27995
+ 1 27996
+ 27997 112
* 5 22738
* 17 22738
+ 28000 23816
+ 17 28001
+ 1088 28002
+ 27999 28003
+ 5 28004
+ 28005 127
= 28006 1
+ 27996 112
+ 1 28008
+ 28004 127
+ 5 28010
= 28011 8
= 28010 1
+ 27995 112
+ 27983 28014
+ 28003 127
+ 27999 28016
+ 27999 1
= 28017 28018
= 28016 1
+ 27994 112
+ 3669 28021
+ 28002 127
+ 1088 28023
= 28024 17428
= 28023 1
+ 27993 112
+ 5 28027
+ 28001 127
+ 17 28029
= 28030 25
+ 28001 1
+ 23816 1
+ 28000 28033
= 28032 28034
* 112 22857
+ 28036 5
+ 28037 1
+ 28036 8
= 28038 28039
all 28040
spec 23 27984 3784
spec 28041 486 28042
spec 28035 112 28043
refl 28028
law 28045
subst 28031 28027 27986 28044 28046
+ 28002 1
+ 17 28032
= 28048 28049
+ 112 8
= 159 28051
all 28052
spec 23 5 3784
spec 28053 27993 28054
spec 28050 112 28055
subst 28026 28028 27987 28047 28056
refl 28022
law 28058
subst 28025 28021 27987 28057 28059
+ 28003 1
+ 1088 28048
= 28061 28062
spec 22482 27994 22483
spec 28063 112 28064
subst 28020 28022 27988 28060 28065
refl 28015
law 28067
subst 28019 28014 27988 28066 28068
+ 28004 1
+ 27999 28061
= 28070 28071
* 17 22857
+ 28073 5
+ 28074 1
+ 28073 8
= 28075 28076
all 28077
spec 23 27983 3784
spec 28078 27995 28079
spec 28072 112 28080
subst 28013 28015 27989 28069 28081
refl 28009
law 28083
subst 28012 28008 27989 28082 28084
+ 28005 1
+ 5 28070
= 28086 28087
spec 23 1 3784
spec 22 27996 28089
spec 28088 112 28090
subst 28007 28009 27990 28085 28091
= 27966 14058
= 27965 1
+ 22731 359
+ 51 28095
* 13 28096
+ 5 17
+ 22738 750
+ 51 28099
* 28098 28100
= 28101 1
+ 27983 3669
+ 1 28103
+ 28104 27994
+ 27999 1088
+ 5 28106
+ 28107 28002
= 28108 1
+ 28103 27994
+ 1 28110
+ 28106 28002
+ 5 28112
= 28113 8
+ 28106 1
+ 27999 17428
= 28115 28116
spec 28078 3669 28079
spec 28117 27994 28118
refl 28111
law 28120
subst 28114 28110 27996 28119 28121
+ 28107 1
+ 5 28115
= 28123 28124
spec 22 28103 28089
spec 28125 27994 28126
subst 28109 28111 27997 28122 28127
* 1 28096
* 5 28096
+ 28129 28130
* 5 28100
* 17 28100
+ 28132 28133
= 28134 1
+ 28104 28130
+ 28107 28133
= 28137 28123
= 28133 1
* 5 28095
+ 9781 28140
* 17 28099
+ 11325 28142
= 28143 1
+ 5 28140
+ 17 28142
= 28146 25
+ 22738 1
* 17 28148
+ 28000 70
= 28149 28150
* 112 8
+ 148 313
= 28152 28153
all 28154
spec 74 5 3784
spec 28155 22731 28156
spec 28151 359 28157
refl 28145
law 28159
subst 28147 28140 27993 28158 28160
+ 1 28142
= 28143 28162
refl 28141
law 28164
subst 28163 9781 5 23116 28165
subst 28144 28145 27994 28161 28166
* 17 219
+ 11325 70
= 28168 28169
spec 28155 51 28156
spec 28170 28095 28171
subst 28139 28141 27994 28167 28172
refl 28136
law 28174
subst 28138 28130 27994 28173 28175
+ 1 28133
= 28134 28177
= 28132 1
* 1 28095
+ 52 28180
* 5 28099
+ 9781 28182
= 28183 1
+ 1 28180
+ 5 28182
= 28186 8
* 5 28148
+ 27999 59
= 28188 28189
spec 73 22731 9800
spec 28190 359 28191
refl 28185
law 28193
subst 28187 28180 28103 28192 28194
+ 1 28182
= 28183 28196
refl 28181
law 28198
subst 28197 52 1 9787 28199
subst 28184 28185 28104 28195 28200
spec 9799 28095 9801
subst 28179 28181 28104 28201 28202
refl 28131
law 28204
subst 28178 28129 28104 28203 28205
subst 28135 28136 28105 28176 28206
* 28098 1
+ 59 70
= 28208 28209
spec 80 1 3784
spec 79 5 28211
spec 28210 28096 28212
subst 28102 28131 28105 28207 28213
subst 28102 28105 27997 28128 28214
* 13 26573
* 28098 26604
= 28217 28208
= 26604 1
+ 28095 51
+ 28099 51
= 28221 1
+ 51 359
+ 22731 28223
+ 22738 219
+ 51 28148
= 28225 28226
+ 22857 8
+ 22857 1
+ 5 28229
= 28228 28230
all 28231
spec 34 22731 3784
spec 28232 51 28233
spec 28227 359 28234
+ 22731 23419
+ 22738 9414
= 28237 28148
spec 22624 51 22625
refl 28236
law 28240
subst 28238 23419 28223 28239 28241
+ 28099 1
+ 22738 8898
= 28243 28244
+ 22857 5
+ 28246 1
= 28247 28228
all 28248
spec 23 22731 3784
spec 28249 359 28250
spec 28245 51 28251
subst 28222 28236 28224 28242 28252
subst 28222 28224 28096 28235 28253
s 28095
= 1 28221
+ 28095 0
s 28257
+ 28099 0
s 28259
= 28260 193
add0 28095
law 28262
refl 28258
law 28264
subst 28261 28257 28095 28263 28265
addS 28095 0
law 28267
subst 28222 28258 28255 28266 28268
refl 28220
law 28270
subst 28256 28220 28255 28269 28271
= 26604 193
= 26603 1
* 23406 359
* 28223 750
= 28276 1
+ 359 22731
spec 22624 22731 22625
+ 14034 22731
+ 14103 22738
+ 1 22738
= 28281 28282
refl 28280
law 28284
subst 28283 14034 359 14846 28285
* 28223 1
+ 55 9749
= 28287 28288
spec 9873 127 9874
spec 28289 359 28290
subst 28277 28280 28278 28286 28291
subst 28277 28278 28095 28279 28292
= 26603 22456
= 360 1
= 1 23419
= 23419 1
= 23043 193
refl 14068
law 28299
subst 28298 14067 127 14874 28300
addS 127 0
law 28302
subst 28297 14068 357 28301 28303
refl 14062
law 28305
subst 28296 14062 357 28304 28306
subst 28295 14062 23406 23422 28307
refl 26572
law 28309
subst 28294 357 23406 28308 28310
subst 28274 28275 28095 28293 28311
refl 26573
law 28313
subst 28273 26572 28095 28312 28314
subst 28219 28255 28220 28272 28315
subst 28219 28220 28096 28254 28316
refl 28216
law 28318
subst 28218 26573 28096 28317 28319
= 27965 26609
spec 9459 1 9460
refl 27961
law 28323
subst 28321 8 13 28322 28324
subst 28094 28216 28097 28320 28325
subst 28094 28097 27997 28215 28326
refl 27962
law 28328
subst 28093 27961 27997 28327 28329
subst 27992 27998 27990 28092 28330
subst 27991 27962 27990 28331 28329
+ 27987 28104
+ 23816 127
+ 28000 28334
+ 17 28335
+ 28336 28107
= 28337 1
+ 3669 27986
+ 27983 28339
+ 1 28340
+ 5 28341
+ 1088 28335
+ 27999 28343
+ 5 28344
+ 17 28345
= 28346 1
+ 5 28340
+ 1 28348
+ 17 28344
+ 5 28350
= 28351 8
= 28350 1
+ 5 28339
+ 27983 28354
+ 17 28343
+ 27999 28356
= 28357 28018
+ 17 17428
= 28359 22477
+ 5 113
= 28051 28361
all 28362
spec 34 5 3784
spec 28363 3669 28364
spec 28360 27986 28365
refl 28355
law 28367
subst 28358 28354 27988 28366 28368
+ 17 28018
+ 27999 25
= 28370 28371
spec 28363 27983 28364
spec 28372 28339 28373
subst 28353 28355 27989 28369 28374
refl 28349
law 28376
subst 28352 28348 27989 28375 28377
spec 28363 1 28364
spec 32 28340 28379
subst 28347 28349 27990 28378 28380
+ 27986 28104
+ 5 28382
+ 28335 28107
+ 17 28384
= 28385 25
= 28384 1
+ 3669 27985
+ 27983 28388
+ 1 28389
+ 27984 28390
+ 1088 28334
+ 27999 28392
+ 5 28393
+ 28000 28394
= 28395 1
+ 27984 28389
+ 1 28397
+ 28000 28393
+ 5 28399
= 28400 8
= 28399 1
+ 27984 28388
+ 27983 28403
+ 28000 28392
+ 27999 28405
= 28406 28018
+ 28000 17428
+ 28000 1
+ 1088 28409
= 28408 28410
+ 28036 1
+ 5 28412
= 28039 28413
all 28414
spec 34 27984 3784
spec 28415 3669 28416
spec 28411 27985 28417
refl 28404
law 28419
subst 28407 28403 28339 28418 28420
+ 28000 28018
+ 27999 28409
= 28422 28423
spec 28415 27983 28416
spec 28424 28388 28425
subst 28402 28404 28340 28421 28426
refl 28398
law 28428
subst 28401 28397 28340 28427 28429
+ 28000 8
+ 5 28409
= 28431 28432
spec 28415 1 28416
spec 28433 28389 28434
subst 28396 28398 28341 28430 28435
+ 27985 28104
+ 27984 28437
+ 28334 28107
+ 28000 28439
= 28440 28409
= 28439 1
+ 3669 112
+ 27983 28443
+ 1 28444
+ 486 28445
+ 1088 127
+ 27999 28447
+ 5 28448
+ 23816 28449
= 28450 1
+ 486 28444
+ 1 28452
+ 23816 28448
+ 5 28454
= 28455 8
= 28454 1
+ 486 28443
+ 27983 28458
+ 23816 28447
+ 27999 28460
= 28461 28018
+ 23816 17428
+ 1088 28033
= 28463 28464
+ 18941 8
+ 18941 1
+ 5 28467
= 28466 28468
all 28469
spec 34 486 3784
spec 28470 3669 28471
spec 28465 112 28472
refl 28459
law 28474
subst 28462 28458 28388 28473 28475
+ 23816 28018
+ 27999 28033
= 28477 28478
spec 28470 27983 28471
spec 28479 28443 28480
subst 28457 28459 28389 28476 28481
refl 28453
law 28483
subst 28456 28452 28389 28482 28484
+ 23816 8
+ 5 28033
= 28486 28487
spec 28470 1 28471
spec 28488 28444 28489
subst 28451 28453 28390 28485 28490
+ 112 28104
+ 486 28492
+ 127 28107
+ 23816 28494
= 28495 28033
= 28494 1
+ 112 28103
+ 1 28498
+ 127 28106
+ 5 28500
= 28501 8
= 28500 1
+ 112 3669
+ 27983 28504
+ 127 1088
+ 27999 28506
= 28507 28018
spec 14059 3669 14060
refl 28505
law 28510
subst 28508 28504 28443 28509 28511
+ 127 28018
+ 27999 128
= 28513 28514
+ 359 8
+ 5 2244
= 28516 28517
all 28518
spec 34 112 3784
spec 28519 27983 28520
spec 28515 3669 28521
subst 28503 28505 28444 28512 28522
refl 28499
law 28524
subst 28502 28498 28444 28523 28525
spec 28519 1 28520
spec 23413 28103 28527
subst 28497 28499 28445 28526 28528
refl 28493
law 28530
subst 28496 28492 28445 28529 28531
+ 28334 1
+ 23816 128
= 28533 28534
+ 18941 5
+ 28536 1
= 28537 28466
all 28538
spec 23 486 3784
spec 28539 112 28540
spec 28535 28104 28541
subst 28442 28493 28446 28532 28542
subst 28442 28446 28390 28491 28543
refl 28438
law 28545
subst 28441 28437 28390 28544 28546
+ 28335 1
+ 28000 28533
= 28548 28549
spec 28041 27985 28042
spec 28550 28104 28551
subst 28387 28438 28391 28547 28552
subst 28387 28391 28341 28436 28553
refl 28383
law 28555
subst 28386 28382 28341 28554 28556
+ 28336 1
+ 17 28548
= 28558 28559
spec 28053 27986 28054
spec 28560 28104 28561
subst 28338 28383 28342 28557 28562
subst 28338 28342 27990 28381 28563
+ 27987 27135
+ 28336 27975
= 28566 28558
= 27975 1
* 28096 1
* 28100 5
= 28570 1
* 28095 1
+ 55 28572
* 28099 5
+ 452 28574
= 28575 1
+ 1 28572
+ 5 28574
= 28578 8
= 28574 1
* 22731 1
+ 28581 9749
* 22738 5
+ 28583 9127
= 28584 1
+ 27983 9749
+ 27999 9127
= 28587 28018
refl 28586
law 28589
subst 28588 9749 3669 22459 28590
= 28584 22637
= 28583 1
* 127 3669
* 359 1088
= 28595 1
* 3579 359
* 486 1
* 5 9749
= 28598 28599
spec 85 127 23296
spec 28600 359 28601
* 9741 359
* 7085 750
= 28604 22456
refl 28603
law 28606
subst 28605 9741 3579 9752 28607
= 1 28604
spec 22902 1 22903
spec 23309 359 28610
subst 28609 28603 28594 28611 28607
subst 28596 28603 28597 28608 28612
subst 28596 28597 27983 28602 28613
* 127 9749
* 359 9127
= 28616 9749
refl 28615
law 28618
subst 28617 9749 3669 22459 28619
spec 22917 1 22918
subst 28593 28615 28594 28620 28621
subst 28593 28594 27983 28614 28622
refl 28582
law 28624
subst 28592 28581 27983 28623 28625
subst 28585 28586 28103 28591 28626
* 28099 1
+ 22915 9766
= 28628 28629
* 28246 1
* 22857 1
+ 28632 59
= 28631 28633
all 28634
spec 80 22731 3784
spec 28635 359 28636
spec 28630 1 28637
subst 28580 28582 28103 28627 28638
refl 28577
law 28640
subst 28579 28572 28103 28639 28641
+ 1 28574
= 28575 28643
refl 28573
law 28645
subst 28644 55 1 9859 28646
subst 28576 28577 28104 28642 28647
* 28100 1
+ 55 28628
= 28649 28650
spec 9873 28095 9874
spec 28651 1 28652
subst 28571 28573 28104 28648 28653
= 27975 64
subst 28655 26573 28096 28317 27978
subst 28568 28569 28104 28654 28656
refl 28565
law 28658
subst 28567 27135 28104 28657 28659
+ 1 27975
= 27981 28661
= 27972 1
= 27972 14058
= 27971 1
= 27971 70
refl 27968
law 28667
subst 28666 26573 28096 28317 28668
subst 28665 28130 27994 28173 28669
refl 27969
law 28671
subst 28664 27968 27994 28670 28672
subst 28663 28021 27987 28057 28673
+ 27969 27135
refl 28675
law 28676
subst 28662 27969 27987 28674 28677
subst 27982 28565 28333 28660 28678
subst 27982 28333 27990 28564 28679
subst 27982 27990 27962 28332 28680
subst 27974 27135 17 27980 28681
subst 27967 27969 750 27970 28682
mp 27963 27964 28683
intro 28684
mp 27960 3784 28685
intro 28686
gen 28687
mp 27954 3784 28688
intro 28689
dne 28690
mp 27951 3784 28691
intro 28692
gen 28693
mp 707 27946 28694
intro 28695
dne 28696
mp 721 27940 28697
intro 28698
intro 28699
intro 28700
gen 28701
gen 28702
gen 28703
gen 28704
gen 28705
mp 731 27933 28706
intro 28707
* 878 386
+ 112 28709
= 28710 1
* 1 1921
* 1 17033
* 112 112
* 17 28714
* 1 28715
+ 17 17033
+ 5 28717
+ 28716 28718
+ 28713 28719
+ 28712 28720
+ 64 28721
* 5 386
+ 28723 112
* 28724 357
+ 28725 17
= 1 28726
= 28726 1
+ 28716 28717
+ 28713 28729
+ 28712 28730
+ 64 28731
+ 28732 5
* 5 22764
* 5 19578
* 127 127
* 112 28736
* 5 28737
+ 112 19578
+ 28738 28739
+ 28735 28740
+ 28734 28741
+ 2139 28742
+ 28743 17
= 28744 1
+ 28731 5
+ 64 28746
+ 28742 17
+ 2139 28748
= 28749 17032
= 28748 1
+ 28730 5
+ 28712 28752
+ 28741 17
+ 28734 28754
+ 28734 1
= 28755 28756
= 28754 1
+ 28729 5
+ 28713 28759
+ 28740 17
+ 28735 28761
+ 28735 1
= 28762 28763
= 28761 1
+ 28717 5
+ 28716 28766
+ 28739 17
+ 28738 28768
+ 28738 1
= 28769 28770
= 28768 1
+ 5 17033
+ 17 28773
+ 112 25
+ 17 113
= 28775 28776
spec 23414 5 23415
spec 28777 17033 28778
+ 17033 5
+ 17 28780
+ 19578 17
+ 112 28782
= 28783 113
+ 1 19578
= 21588 28785
spec 15 17033 3784
spec 28786 5 28787
refl 28781
law 28789
subst 28784 28780 28773 28788 28790
+ 28739 1
+ 112 21588
= 28792 28793
spec 23431 17033 23432
spec 28794 5 28795
subst 28772 28781 28774 28791 28796
subst 28772 28774 28718 28779 28797
refl 28767
law 28799
subst 28771 28766 28718 28798 28800
+ 28740 1
+ 28738 28792
= 28802 28803
* 359 359
* 127 28805
* 17 28806
+ 28807 5
+ 28808 1
+ 28807 8
= 28809 28810
all 28811
spec 23 28716 3784
spec 28812 28717 28813
spec 28804 5 28814
subst 28765 28767 28719 28801 28815
refl 28760
law 28817
subst 28764 28759 28719 28816 28818
+ 28741 1
+ 28735 28802
= 28820 28821
+ 22743 1
+ 22732 8
= 28823 28824
all 28825
spec 23 28713 3784
spec 28826 28729 28827
spec 28822 5 28828
subst 28758 28760 28720 28819 28829
refl 28753
law 28831
subst 28757 28752 28720 28830 28832
+ 28742 1
+ 28734 28820
= 28834 28835
* 17 1009
+ 28837 5
+ 28838 1
+ 28837 8
= 28839 28840
all 28841
spec 23 28712 3784
spec 28842 28730 28843
spec 28836 5 28844
subst 28751 28753 28721 28833 28845
refl 28747
law 28847
subst 28750 28746 28721 28846 28848
+ 28743 1
+ 2139 28834
= 28850 28851
+ 28780 1
+ 17033 8
= 28853 28854
all 28855
spec 23 64 3784
spec 28856 28731 28857
spec 28852 5 28858
subst 28745 28747 28722 28849 28859
= 28726 42
= 28725 1
+ 28713 17
+ 64 28863
* 28864 14054
+ 28735 112
+ 2139 28866
* 28867 23406
= 28868 1
+ 64 28712
+ 28870 28730
+ 2139 28734
+ 28872 1
+ 2139 28756
= 28873 28874
spec 28856 28712 28857
spec 28875 28730 28876
* 64 14054
* 28863 14054
+ 28878 28879
* 2139 23406
* 28866 23406
+ 28881 28882
= 28883 1
+ 28870 28879
+ 28872 28882
= 28886 28873
= 28882 1
+ 28713 28716
+ 28889 28717
+ 28735 28738
+ 28891 1
+ 28735 28770
= 28892 28893
spec 28826 28716 28827
spec 28894 28717 28895
* 28713 14054
* 17 14054
+ 28897 28898
* 28735 23406
* 112 23406
+ 28900 28901
= 28902 1
+ 28889 28898
+ 28891 28901
= 28905 28892
= 28901 1
+ 11325 17033
+ 11269 19578
= 28909 28785
refl 28908
law 28911
subst 28910 11325 17 11429 28912
spec 15676 112 15682
subst 28907 28908 28717 28913 28914
refl 28904
law 28916
subst 28906 28898 28717 28915 28917
+ 1 28901
= 28902 28919
= 28900 1
* 28713 51
* 28713 112
+ 28922 28923
* 28735 51
* 28735 127
+ 28925 28926
= 28927 1
+ 28713 28923
+ 28735 28926
= 28930 28763
= 28926 1
* 17033 112
* 1 28933
* 19578 127
* 5 28935
= 28936 59
* 19578 1
* 112 9741
= 28938 28939
spec 22793 112 22794
spec 28940 112 28941
refl 28934
law 28943
subst 28937 28933 28715 28942 28944
* 28735 1
* 5 28938
= 28946 28947
spec 85 17033 23296
spec 28948 112 28949
subst 28932 28934 28716 28945 28950
refl 28929
law 28952
subst 28931 28923 28716 28951 28953
+ 1 28926
= 28927 28955
spec 53 28713 3784
refl 28924
law 28958
subst 28956 28922 28713 28957 28959
subst 28928 28929 28889 28954 28960
* 28735 219
+ 28925 28946
= 28962 28963
* 22732 8
* 22732 5
* 22732 1
+ 28966 28967
= 28965 28968
all 28969
spec 74 28713 3784
spec 28970 51 28971
spec 28964 112 28972
subst 28921 28924 28889 28961 28973
refl 28899
law 28975
subst 28920 28897 28889 28974 28976
subst 28903 28904 28890 28918 28977
* 28866 1
+ 28946 313
= 28979 28980
* 22743 1
+ 28967 59
= 28982 28983
all 28984
spec 80 28713 3784
spec 28985 17 28986
spec 28981 14054 28987
subst 28888 28899 28890 28978 28988
subst 28888 28890 28730 28896 28989
refl 28885
law 28991
subst 28887 28879 28730 28990 28992
+ 1 28882
= 28883 28994
= 28881 1
* 64 51
* 64 112
+ 28997 28998
* 2139 51
* 2139 127
+ 29000 29001
= 29002 1
+ 64 28998
+ 2139 29001
= 29005 17032
* 2139 1
* 5 70
= 29007 29008
spec 85 5 23296
spec 29009 112 29010
refl 29004
law 29012
subst 29006 28998 28712 29011 29013
+ 1 29001
= 29002 29015
spec 53 64 3784
refl 28999
law 29018
subst 29016 28997 64 29017 29019
subst 29003 29004 28870 29014 29020
* 2139 219
+ 29000 29007
= 29022 29023
* 17033 8
* 17033 5
* 17033 1
+ 29026 29027
= 29025 29028
all 29029
spec 74 64 3784
spec 29030 51 29031
spec 29024 112 29032
subst 28996 28999 28870 29021 29033
refl 28880
law 29035
subst 28995 28878 28870 29034 29036
subst 28884 28885 28871 28993 29037
* 28867 1
+ 29007 28979
= 29039 29040
* 28780 1
+ 29027 59
= 29042 29043
all 29044
spec 80 64 3784
spec 29045 28863 29046
spec 29041 14054 29047
subst 28869 28880 28871 29038 29048
subst 28869 28871 28732 28877 29049
* 28864 231
* 28867 357
= 29052 29039
refl 29051
law 29054
subst 29053 231 14054 14089 29055
* 1 357
= 28725 29057
= 28724 1
+ 64 28713
+ 29060 17
+ 2139 28735
+ 29062 1
+ 2139 28763
= 29063 29064
spec 28856 28713 28857
spec 29065 17 29066
= 28724 17134
= 28723 1
* 1 28773
* 5 25
+ 2139 59
= 29071 29072
spec 73 5 9800
spec 29073 17033 29074
= 28723 59
= 386 1
= 386 42
spec 23300 17 23301
refl 687
law 29080
subst 29078 279 17033 29079 29081
subst 29077 28780 28773 28788 29082
refl 690
law 29084
subst 29076 687 28773 29083 29085
subst 29069 29070 29060 29075 29086
refl 691
law 29088
subst 29068 690 29060 29087 29089
subst 29059 29061 28864 29067 29090
refl 692
law 29092
subst 29058 691 28864 29091 29093
subst 28862 29051 28865 29056 29094
subst 28862 28865 28732 29050 29095
refl 693
law 29097
subst 28861 692 28732 29096 29098
subst 28728 28733 28722 28860 29099
subst 28727 693 28722 29100 29098
+ 28716 28773
+ 28713 29102
+ 28712 29103
+ 64 29104
+ 17 29105
+ 17 19578
+ 28738 29107
+ 28735 29108
+ 28734 29109
+ 2139 29110
+ 112 29111
= 29112 1
+ 17 29104
+ 64 29114
+ 112 29110
+ 2139 29116
= 29117 17032
= 29116 1
+ 17 29103
+ 28712 29120
+ 112 29109
+ 28734 29122
= 29123 28756
= 29122 1
+ 17 29102
+ 28713 29126
+ 112 29108
+ 28735 29128
= 29129 28763
= 29128 1
+ 28716 28774
+ 112 29107
+ 28738 29133
= 29134 28770
refl 29132
law 29136
subst 29135 28774 28718 28779 29137
+ 112 28770
+ 28738 113
= 29139 29140
spec 23414 28716 23415
spec 29141 28773 29142
subst 29131 29132 28719 29138 29143
refl 29127
law 29145
subst 29130 29126 28719 29144 29146
+ 112 28763
+ 28735 113
= 29148 29149
spec 23414 28713 23415
spec 29150 29102 29151
subst 29125 29127 28720 29147 29152
refl 29121
law 29154
subst 29124 29120 28720 29153 29155
+ 112 28756
+ 28734 113
= 29157 29158
spec 23414 28712 23415
spec 29159 29103 29160
subst 29119 29121 28721 29156 29161
refl 29115
law 29163
subst 29118 29114 28721 29162 29164
+ 112 17032
+ 2139 113
= 29166 29167
spec 23414 64 23415
spec 29168 29104 29169
subst 29113 29115 28722 29165 29170
= 28710 113
= 28709 1
+ 1 1209
+ 51 29174
* 29175 28773
+ 5 1969
+ 51 29177
* 29178 29107
= 29179 1
+ 28712 28889
+ 64 29181
+ 28773 29182
+ 28734 28891
+ 2139 29184
+ 29107 29185
= 29186 1
+ 28716 17033
+ 28713 29188
+ 28712 29189
+ 64 29190
+ 5 29191
+ 28738 19578
+ 28735 29193
+ 28734 29194
+ 2139 29195
+ 17 29196
= 29197 1
+ 5 29190
+ 64 29199
+ 17 29195
+ 2139 29201
= 29202 17032
= 29201 1
+ 5 29189
+ 28712 29205
+ 17 29194
+ 28734 29207
= 29208 28756
= 29207 1
+ 5 29188
+ 28713 29211
+ 17 29193
+ 28735 29213
= 29214 28763
+ 17 28770
+ 28738 25
= 29216 29217
spec 28363 28716 28364
spec 29218 17033 29219
refl 29212
law 29221
subst 29215 29211 29102 29220 29222
+ 17 28763
+ 28735 25
= 29224 29225
spec 28363 28713 28364
spec 29226 29188 29227
subst 29210 29212 29103 29223 29228
refl 29206
law 29230
subst 29209 29205 29103 29229 29231
+ 17 28756
+ 28734 25
= 29233 29234
spec 28363 28712 28364
spec 29235 29189 29236
subst 29204 29206 29104 29232 29237
refl 29200
law 29239
subst 29203 29199 29104 29238 29240
+ 17 17032
+ 2139 25
= 29242 29243
spec 28363 64 28364
spec 29244 29190 29245
subst 29198 29200 29105 29241 29246
+ 17033 29182
+ 5 29248
+ 19578 29185
+ 17 29250
= 29251 25
= 29250 1
+ 17033 29181
+ 64 29254
+ 19578 29184
+ 2139 29256
= 29257 17032
= 29256 1
+ 17033 28889
+ 28712 29260
+ 19578 28891
+ 28734 29262
= 29263 28756
= 29262 1
+ 17033 28716
+ 28713 29266
+ 19578 28738
+ 28735 29268
= 29269 28763
spec 28786 28716 28787
refl 29267
law 29272
subst 29270 29266 29188 29271 29273
+ 19578 28763
+ 28735 21588
= 29275 29276
+ 22731 8
+ 22731 1
+ 5 29279
= 29278 29280
all 29281
spec 34 17033 3784
spec 29282 28713 29283
spec 29277 28716 29284
subst 29265 29267 29189 29274 29285
refl 29261
law 29287
subst 29264 29260 29189 29286 29288
+ 19578 28756
+ 28734 21588
= 29290 29291
spec 29282 28712 29283
spec 29292 28889 29293
subst 29259 29261 29190 29289 29294
refl 29255
law 29296
subst 29258 29254 29190 29295 29297
+ 19578 17032
+ 2139 21588
= 29299 29300
spec 29282 64 29283
spec 29301 29181 29302
subst 29253 29255 29191 29298 29303
refl 29249
law 29305
subst 29252 29248 29191 29304 29306
+ 29107 1
+ 17 21588
= 29308 29309
spec 28053 17033 28054
spec 29310 29182 29311
subst 29187 29249 29192 29307 29312
subst 29187 29192 29105 29247 29313
* 51 28773
* 29174 28773
+ 29315 29316
* 51 29107
* 29177 29107
+ 29318 29319
= 29320 1
+ 28773 29316
+ 29107 29319
= 29323 29308
= 29319 1
+ 28712 28716
+ 29060 29326
+ 28734 28738
+ 29062 29328
= 29329 1
+ 28713 29326
+ 64 29331
+ 28735 29328
+ 2139 29333
= 29334 17032
+ 28735 28756
+ 28734 28763
= 29336 29337
+ 22732 1
+ 5 29339
= 28824 29340
all 29341
spec 34 28713 3784
spec 29342 28712 29343
spec 29338 28716 29344
refl 29332
law 29346
subst 29335 29331 29181 29345 29347
spec 29065 29326 29066
subst 29330 29332 29182 29348 29349
* 1209 28773
+ 29070 29351
* 5 29107
* 1969 29107
+ 29353 29354
= 29355 1
+ 29060 29351
+ 29062 29354
= 29358 29063
= 29354 1
* 1209 5
* 1209 17033
+ 29361 29362
* 1969 17
* 1969 19578
+ 29364 29365
= 29366 1
+ 28712 29362
+ 28734 29365
= 29369 28756
= 29365 1
* 112 17033
* 1 29372
* 127 19578
* 5 29374
= 29375 59
= 29374 1
* 279 112
* 385 127
= 29379 3579
refl 29378
law 29381
subst 29380 279 17033 29079 29382
= 1 29379
* 385 1
* 127 313
= 29385 29386
spec 23310 17 23311
spec 29387 112 29388
subst 29384 29378 29372 29389 29382
subst 29377 29378 28933 29383 29390
subst 29377 28933 28715 28942 29391
refl 29373
law 29393
subst 29376 29372 28715 29392 29394
spec 23295 17033 23297
subst 29371 29373 28716 29395 29396
refl 29368
law 29398
subst 29370 29362 28716 29397 29399
+ 1 29365
= 29366 29401
= 29364 1
* 1 148
* 5 146
= 29405 59
spec 23300 5 23301
refl 29404
law 29408
subst 29406 148 1921 29407 29409
spec 23295 5 23297
subst 29403 29404 28712 29410 29411
refl 29363
law 29413
subst 29402 29361 28712 29412 29414
subst 29367 29368 29326 29400 29415
* 1969 25
+ 29364 23293
= 29417 29418
* 10168 8
* 10168 5
* 10168 1
+ 29421 29422
= 29420 29423
all 29424
spec 74 1209 3784
spec 29425 5 29426
spec 29419 17033 29427
subst 29360 29363 29326 29416 29428
refl 29357
law 29430
subst 29359 29351 29326 29429 29431
+ 1 29354
= 29355 29433
refl 29352
law 29435
subst 29434 29070 29060 29075 29436
subst 29356 29357 29327 29432 29437
* 29177 1
+ 59 23293
= 29439 29440
spec 79 1209 28211
spec 29441 28773 29442
subst 29325 29352 29327 29438 29443
subst 29325 29327 29182 29350 29444
refl 29322
law 29446
subst 29324 29316 29182 29445 29447
+ 1 29319
= 29320 29449
= 29318 1
* 51 17033
+ 452 29452
* 51 19578
+ 4115 29454
= 29455 1
+ 5 29452
+ 17 29454
= 29458 25
spec 56 17033 3784
refl 29457
law 29461
subst 29459 29452 17033 29460 29462
+ 1 29454
= 29455 29464
refl 29453
law 29466
subst 29465 452 5 10235 29467
subst 29456 29457 28773 29463 29468
* 51 25
+ 4115 55
= 29470 29471
* 51 8
+ 452 55
= 29473 29474
all 29475
spec 74 51 3784
spec 29476 5 29477
spec 29472 17033 29478
subst 29451 29453 28773 29469 29479
refl 29317
law 29481
subst 29450 29315 28773 29480 29482
subst 29321 29322 29183 29448 29483
* 29178 1
+ 55 29439
= 29485 29486
spec 9873 29174 9874
spec 29487 28773 29488
subst 29180 29317 29183 29484 29489
subst 29180 29183 29105 29314 29490
* 29175 687
* 29178 386
= 29493 29485
refl 29492
law 29495
subst 29494 687 28773 29083 29496
* 1 386
= 28709 29498
= 878 1
+ 29174 51
+ 29177 51
= 29502 1
+ 51 1209
+ 1 29504
+ 5 219
= 29506 9405
spec 34 1 3784
spec 33 51 29508
spec 29507 1209 29509
+ 1209 51
+ 1 29511
+ 1969 51
+ 5 29513
= 29514 8
+ 1 1969
= 18842 29516
spec 15 1209 3784
spec 29517 51 29518
refl 29512
law 29520
subst 29515 29511 29504 29519 29521
+ 29177 1
+ 5 18842
= 29523 29524
spec 22 1209 28089
spec 29525 51 29526
subst 29503 29512 29505 29522 29527
subst 29503 29505 29175 29510 29528
s 29174
= 1 29502
+ 29174 0
s 29532
+ 29177 0
s 29534
= 29535 193
add0 29174
law 29537
refl 29533
law 29539
subst 29536 29532 29174 29538 29540
addS 29174 0
law 29542
subst 29503 29533 29530 29541 29543
refl 29501
law 29545
subst 29531 29501 29530 29544 29546
= 878 193
= 365 1
* 14054 1
* 23406 5
= 29551 1
+ 55 313
+ 452 395
= 29554 1
+ 1 313
+ 5 395
= 29557 8
refl 29556
law 29559
subst 29558 313 1209 23302 29560
+ 1 395
= 29554 29562
refl 29553
law 29564
subst 29563 55 1 9859 29565
subst 29555 29556 29174 29561 29566
* 23406 1
+ 55 9741
= 29568 29569
spec 9873 112 9874
spec 29570 1 29571
subst 29552 29553 29174 29567 29572
= 365 64
refl 236
law 29575
subst 29574 231 14054 14089 29576
subst 29549 29550 29174 29573 29577
refl 686
law 29579
subst 29548 236 29174 29578 29580
subst 29500 29530 29501 29547 29581
subst 29500 29501 29175 29529 29582
refl 688
law 29584
subst 29499 686 29175 29583 29585
subst 29173 29492 29176 29497 29586
subst 29173 29176 29105 29491 29587
refl 689
law 29589
subst 29172 688 29105 29588 29590
subst 28711 29106 28722 29171 29591
subst 28711 28722 693 29101 29592
gen 29593
gen 29594
gen 29595
gen 29596
mp 698 28708 29597
intro 29598
imp 253 27535
all 29600
imp 29601 89
all 29602
imp 29603 89
imp 204 29604
all 29605
spec 29605 1 3784
mp 92 29607 19317
intro 29608
imp 235 27535
all 29610
imp 29611 89
all 29612
imp 29613 89
imp 336 29614
imp 29605 29615
all 29616
imp 13811 676
all 29618
imp 29619 89
all 29620
imp 29621 89
imp 97 29622
ind 29605
* 6 112
s 29625
* 29626 1
* 472 0
s 29628
= 29627 29629
imp 29630 89
all 29631
imp 29632 89
imp 13811 29633
all 29634
spec 29620 0 3784
mp 29635 29636 13830
intro 29637
intro 29638
mp 29623 29624 29639
spec 27094 5 27095
mp 102 29641 27097
mp 336 29642 3784
mp 204 3784 29643
= 7 357
imp 29645 89
all 29646
imp 29647 89
* 26604 17
s 29649
= 27545 29650
imp 29651 89
all 29652
imp 29653 89
imp 29648 29654
all 29655
imp 29656 89
all 29657
imp 29658 89
* 630 5
= 29660 27732
imp 29661 89
all 29662
imp 29663 89
imp 29664 89
all 29665
* 752 5
= 29667 27743
imp 29668 89
all 29669
imp 29670 89
imp 29671 89
all 29672
imp 29673 89
imp 278 29674
imp 14123 29675
imp 26602 29676
imp 2230 29677
imp 8925 26648
imp 223 29679
all 29680
* 897 5
s 27768
= 29682 29683
imp 29684 89
all 29685
imp 29686 89
imp 29687 89
all 29688
imp 29689 89
imp 336 29690
imp 16255 29691
imp 29681 29692
imp 1451 29693
all 29694
= 59 902
imp 29696 89
all 29697
imp 29698 89
imp 614 29699
imp 223 29700
all 29701
* 930 5
* 25917 1
s 29704
= 29703 29705
imp 29706 89
all 29707
imp 29708 89
imp 29709 89
all 29710
imp 29711 89
imp 336 29712
imp 625 29713
imp 29702 29714
imp 2670 29715
all 29716
all 29717
spec 646 112 3784
spec 29718 17 29719
spec 29695 17 29720
spec 29678 5 29721
mp 610 29722 3784
mp 621 29723 3784
mp 16840 29724 16866
mp 952 29725 3784
= 7 360
imp 29727 89
all 29728
imp 29729 89
* 27873 17
s 29731
= 27901 29732
imp 29733 89
all 29734
imp 29735 89
imp 29730 29736
all 29737
imp 29738 89
all 29739
imp 29740 89
= 7 1001
imp 29742 89
all 29743
imp 29744 89
* 26847 1
* 26878 17
s 29747
= 29746 29748
imp 29749 89
all 29750
imp 29751 89
imp 29745 29752
all 29753
imp 29754 89
all 29755
imp 29756 89
* 127 29732
+ 29758 17
* 27873 29759
s 29760
= 27901 29761
imp 29762 89
all 29763
imp 29764 89
imp 29730 29765
all 29766
* 17 27732
+ 29768 1
spec 29755 29769 3784
* 930 1
= 29771 5
imp 29772 89
all 29773
imp 29774 89
s 27975
* 27594 29776
* 112 29776
+ 29778 5
* 26604 29779
s 29780
= 1 29761
* 27873 1
s 29783
* 127 29784
+ 29785 1
* 27873 29786
s 29787
* 27875 29784
= 29788 29789
* 26878 1
s 29791
* 5 29792
+ 29793 1
* 26878 29794
s 29795
* 26878 5
s 29797
* 29798 29792
= 29796 29799
all 29800
spec 657 26604 3784
spec 29801 112 29802
spec 29790 5 29803
refl 29781
law 29805
subst 29782 29781 29777 29804 29806
imp 4391 89
* 27875 29732
= 27901 29809
imp 29810 89
all 29811
imp 29812 89
* 26878 359
s 29814
= 29771 29815
imp 29816 89
all 29817
imp 29818 89
* 29815 5
= 29771 29820
imp 29821 89
all 29822
imp 29823 89
imp 29819 29824
= 27825 17
imp 29826 89
all 29827
imp 29828 89
= 27825 69
imp 29830 89
all 29831
imp 29832 89
imp 29829 29833
all 29834
* 193 750
s 29836
spec 540 29837 3784
spec 29835 27594 29838
spec 29825 29776 29839
= 29746 29815
imp 29841 89
all 29842
imp 29843 89
imp 7084 29844
spec 29845 1 3784
spec 210 1 3784
spec 209 127 29847
spec 216 127 12317
mp 29730 29849 3784
mp 2296 29848 29850
mp 29808 29851 3784
mp 394 29846 29852
mp 27905 29840 29853
mp 29813 3784 29854
intro 29855
* 26878 112
s 29857
* 29815 29858
= 29746 29859
imp 29860 89
all 29861
imp 29862 89
subst 1748 1 127 3784 4111
* 1001 902
s 29865
* 29866 1
= 29867 5
imp 29868 89
all 29869
imp 29870 89
* 29776 27594
= 1 29809
* 27875 1
* 1 27875
= 29874 29875
spec 66 27594 3784
spec 29876 29776 29877
refl 29777
law 29879
subst 29873 29777 29872 29878 29880
* 25887 1
= 29882 29732
imp 29883 89
all 29884
imp 29885 89
= 29867 29858
imp 29887 89
all 29888
imp 29889 89
* 29858 5
= 29867 29891
imp 29892 89
all 29893
imp 29894 89
imp 29890 29895
* 2940 935
s 29897
* 29898 1
= 29899 17
imp 29900 89
all 29901
imp 29902 89
= 29899 69
imp 29904 89
all 29905
imp 29906 89
imp 29903 29907
all 29908
spec 540 25858 3784
spec 29909 29776 29910
spec 29896 27594 29911
* 25858 17
= 29913 29776
spec 29884 17 3784
mp 29914 29915 3784
intro 29916
mp 29886 29912 29917
subst 29871 29872 29777 29881 29918
subst 29863 127 1 29864 29919
mp 29813 3784 29920
intro 29921
mp 29808 29856 29922
intro 29923
dne 29924
subst 29775 29777 29781 29807 29925
intro 29926
gen 29927
mp 29767 29770 29928
intro 29929
mp 29757 3784 29930
intro 29931
gen 29932
mp 29663 3784 29933
intro 29934
dne 29935
mp 29741 3784 29936
intro 29937
gen 29938
mp 29666 29726 29939
intro 29940
dne 29941
mp 29659 3784 29942
intro 29943
gen 29944
mp 29603 29644 29945
intro 29946
dne 29947
intro 29948
intro 29949
gen 29950
mp 29617 29640 29951
mp 29606 29609 29952
intro 29953
intro 29954
gen 29955
gen 29956
mp 685 29599 29957
intro 29958
s 148
* 17 29960
+ 29961 5
* 112 29962
s 29963
= 29964 1
* 17 17
* 5 29966
* 1 29967
+ 3361 2139
+ 29968 29969
+ 51 29970
s 279
* 29972 29960
= 1 29973
= 29973 1
+ 51 2139
+ 51 3361
* 29976 29977
+ 51 17033
+ 51 1921
* 29979 29980
= 29981 1
+ 29968 2139
+ 29977 29983
* 5 28715
+ 29985 17033
+ 29980 29986
= 29987 1
+ 3361 29983
+ 51 29989
+ 1921 29986
+ 51 29991
= 29992 219
+ 29985 1
+ 1921 29994
+ 29985 6850
= 29995 29996
+ 22764 8
+ 5 22833
= 29998 29999
all 30000
spec 34 3361 3784
spec 30001 29968 30002
spec 29997 2139 30003
refl 29990
law 30005
subst 29993 29989 29970 30004 30006
+ 29980 1
+ 51 6850
= 30008 30009
spec 9407 3361 9408
spec 30010 29983 30011
subst 29988 29990 29971 30007 30012
* 51 29977
* 2139 29977
+ 30014 30015
* 51 29980
* 17033 29980
+ 30017 30018
= 30019 1
+ 29977 30015
+ 29980 30018
= 30022 30008
= 30018 1
+ 2139 29968
spec 17036 29968 17037
* 2139 3361
+ 29000 30027
* 17033 51
* 17033 1921
+ 30029 30030
= 30031 1
+ 2139 30027
+ 17033 30030
= 30034 17034
= 30030 1
* 1 29966
* 5 30037
* 5 28714
* 17 30039
= 30040 1
* 64 29966
spec 29009 29966 29010
* 59 29966
* 69 28714
* 1 28714
= 30045 30046
spec 66 5 3784
spec 19418 1 30048
refl 30044
law 30050
subst 30047 59 64 30049 30051
= 1 30045
* 148 1
* 112 59
= 30054 30055
all 30056
spec 86 5 3784
spec 30057 1 30058
spec 84 29966 30059
subst 30053 30044 30038 30060 30051
subst 30041 30044 30042 30052 30061
subst 30041 30042 29968 30043 30062
* 17 3361
* 5 30064
* 112 1921
* 17 30066
= 30067 70
= 30066 1
* 3361 17
* 1921 1
* 5 313
= 30071 30072
spec 85 17 23296
spec 30073 17 30074
* 70 17
* 148 112
= 30077 1209
refl 30076
law 30079
subst 30078 70 3361 19420 30080
= 1 30077
spec 22793 1 22794
spec 30056 17 30083
subst 30082 30076 30064 30084 30080
subst 30069 30076 30070 30081 30085
subst 30069 30070 30037 30075 30086
refl 30065
law 30088
subst 30068 30064 30037 30087 30089
* 17 313
= 29027 30091
spec 30057 17 30058
spec 30092 3361 30093
subst 30036 30065 30038 30090 30094
subst 30036 30038 29968 30063 30095
refl 30033
law 30097
subst 30035 30027 29968 30096 30098
+ 1 30030
= 30031 30100
spec 53 2139 3784
refl 30028
law 30103
subst 30101 29000 2139 30102 30104
subst 30032 30033 30025 30099 30105
* 17033 219
+ 30029 29027
= 30107 30108
* 19578 8
* 19578 5
+ 30111 28938
= 30110 30112
all 30113
spec 74 2139 3784
spec 30114 51 30115
spec 30109 3361 30116
subst 30024 30028 30025 30106 30117
subst 30024 30025 29983 30026 30118
refl 30021
law 30120
subst 30023 30015 29983 30119 30121
+ 1 30018
= 30019 30123
= 30017 1
* 51 51
* 51 3361
+ 30126 30127
* 51 1921
+ 30126 30129
= 30130 1
+ 51 30127
+ 51 30129
= 30133 219
spec 56 3361 3784
refl 30132
law 30136
subst 30134 30127 3361 30135 30137
+ 1 30129
= 30130 30139
spec 56 51 3784
refl 30128
law 30142
subst 30140 30126 51 30141 30143
subst 30131 30132 29977 30138 30144
* 51 219
+ 30126 55
= 30146 30147
spec 29476 51 29477
spec 30148 3361 30149
subst 30125 30128 29977 30145 30150
refl 30016
law 30152
subst 30124 30014 29977 30151 30153
subst 30020 30021 29984 30122 30154
* 29979 1
+ 55 29027
= 30156 30157
spec 9873 2139 9874
spec 30158 29977 30159
subst 29982 30016 29984 30155 30160
subst 29982 29984 29971 30013 30161
* 29976 648
* 29979 29960
= 30164 30156
= 29960 1
+ 3361 51
+ 1 1921
= 6850 30168
spec 15 3361 3784
spec 30169 51 30170
s 3361
+ 1921 51
= 1 30173
= 30173 1
+ 3361 0
s 30176
+ 1921 0
s 30178
= 30179 193
add0 3361
law 30181
refl 30177
law 30183
subst 30180 30176 3361 30182 30184
addS 3361 0
law 30186
subst 30175 30177 30172 30185 30187
refl 30167
law 30189
subst 30174 30167 30172 30188 30190
= 29960 193
refl 648
law 30193
subst 30192 70 3361 19420 30194
subst 30166 30172 30167 30191 30195
subst 30166 30167 29977 30171 30196
refl 30163
law 30198
subst 30165 648 29977 30197 30199
* 1 29960
= 29973 30201
= 29972 1
+ 2139 51
spec 17036 51 17037
s 2139
+ 17033 51
= 1 30207
= 30207 1
+ 2139 0
s 30210
+ 17033 0
s 30212
= 30213 193
add0 2139
law 30215
refl 30211
law 30217
subst 30214 30210 2139 30216 30218
addS 2139 0
law 30220
subst 30209 30211 30206 30219 30221
refl 30204
law 30223
subst 30208 30204 30206 30222 30224
= 29972 193
refl 653
law 30227
subst 30226 69 2139 17027 30228
subst 30203 30206 30204 30225 30229
subst 30203 30204 29976 30205 30230
refl 654
law 30232
subst 30202 653 29976 30231 30233
subst 29975 30163 29978 30200 30234
subst 29975 29978 29971 30162 30235
subst 29974 654 29971 30236 30233
+ 29970 51
+ 1921 17033
+ 29985 30239
+ 30240 51
= 30241 1
+ 51 29969
+ 29968 30243
+ 29985 219
+ 51 29994
= 30245 30246
* 17 28737
+ 30248 8
+ 30248 1
+ 5 30250
= 30249 30251
all 30252
spec 34 29968 3784
spec 30253 51 30254
spec 30247 29969 30255
+ 29969 51
+ 29968 30257
+ 30239 51
+ 29985 30259
= 30260 29994
= 30259 1
+ 3361 29976
+ 1921 219
= 30264 30009
spec 30001 51 30002
spec 30265 2139 30266
+ 3361 30204
+ 1921 30207
= 30269 6850
refl 30268
law 30271
subst 30270 30204 29976 30205 30272
+ 30239 1
+ 1921 17034
= 30274 30275
+ 22764 5
+ 30277 1
= 30278 29998
all 30279
spec 23 3361 3784
spec 30280 2139 30281
spec 30276 51 30282
subst 30262 30268 30263 30273 30283
subst 30262 30263 30243 30267 30284
refl 30258
law 30286
subst 30261 30257 30243 30285 30287
+ 30240 1
+ 29985 30274
= 30289 30290
+ 30248 5
+ 30292 1
= 30293 30249
all 30294
spec 23 29968 3784
spec 30295 29969 30296
spec 30291 51 30297
subst 30242 30258 30244 30288 30298
subst 30242 30244 29971 30256 30299
s 29970
= 1 30241
+ 29970 0
s 30303
+ 30240 0
s 30305
= 30306 193
add0 29970
law 30308
refl 30304
law 30310
subst 30307 30303 29970 30309 30311
addS 29970 0
law 30313
subst 30242 30304 30301 30312 30314
refl 30238
law 30316
subst 30302 30238 30301 30315 30317
= 29964 193
= 29963 1
* 1 2139
+ 30321 5
+ 1 30322
* 17 30323
* 5 17033
+ 30325 17
+ 5 30326
* 112 30327
= 30328 1
* 17 30322
+ 70 30330
* 112 30326
+ 148 30332
= 30333 1
+ 3361 30330
+ 1921 30332
= 30336 6850
= 30332 1
* 17 30321
+ 30339 69
* 112 30325
+ 30341 279
= 30342 1
+ 29968 69
+ 29985 279
= 30345 29994
refl 30344
law 30347
subst 30346 69 2139 17027 30348
= 30342 17145
= 30341 1
* 17 2139
* 1 30352
* 5 29372
= 30354 59
= 29372 1
* 2139 17
spec 30092 17 30093
* 69 17
= 29378 1209
refl 30359
law 30361
subst 30360 69 2139 17027 30362
= 1 29378
* 279 1
* 112 70
= 30365 30366
spec 22793 5 22794
spec 30367 17 30368
subst 30364 30359 30352 30369 30362
subst 30356 30359 30357 30363 30370
subst 30356 30357 29967 30358 30371
refl 30353
law 30373
subst 30355 30352 29967 30372 30374
* 3361 2139
spec 30073 2139 30074
* 70 2139
* 148 17033
= 30379 28713
refl 30378
law 30381
subst 30380 70 3361 19420 30382
= 1 30379
spec 30056 2139 30083
subst 30384 30378 30339 30385 30382
subst 30351 30378 30376 30383 30386
subst 30351 30376 30353 30377 30387
subst 30351 30353 29968 30375 30388
refl 30340
law 30390
subst 30350 30339 29968 30389 30391
subst 30343 30344 29983 30349 30392
+ 30325 1
* 112 30394
+ 30341 313
= 30395 30396
spec 15680 30321 15681
spec 30397 5 30398
subst 30338 30340 29983 30393 30399
refl 30335
law 30401
subst 30337 30330 29983 30400 30402
+ 1 30332
= 30333 30404
refl 30331
law 30406
subst 30405 70 3361 19420 30407
subst 30334 30335 29989 30403 30408
spec 15680 1 15681
spec 28154 30322 30410
subst 30329 30331 29989 30409 30411
subst 30329 29989 29970 30004 30412
= 29963 313
= 29962 1
+ 30322 1
+ 30326 5
= 30417 1
+ 30321 13
+ 30325 8
+ 5 30394
= 30420 30421
* 17 19578
+ 30423 8
+ 30423 1
+ 5 30425
= 30424 30426
all 30427
spec 34 30321 3784
spec 30428 1 30429
spec 30422 5 30430
+ 30321 8
+ 30325 18
= 30433 30394
refl 30432
law 30435
subst 30434 8 13 28322 30436
+ 30326 1
+ 30325 25
= 30438 30439
+ 30423 5
+ 30441 1
= 30442 30424
all 30443
spec 23 30321 3784
spec 30444 5 30445
spec 30440 1 30446
subst 30418 30432 30419 30437 30447
subst 30418 30419 30323 30431 30448
= 29962 13
= 29961 1
* 5 29977
* 17 29980
= 30453 1
+ 5 30321
spec 9459 30321 9460
* 5 3361
+ 9781 30457
* 17 1921
+ 11325 30459
= 30460 1
+ 5 30457
+ 17 30459
= 30463 25
= 30459 1
* 64 17
spec 29009 17 29010
* 59 17
* 69 112
= 30469 1209
refl 30468
law 30471
subst 30470 59 64 30049 30472
= 1 30469
spec 84 17 30059
subst 30474 30468 30457 30475 30472
subst 30465 30468 30466 30473 30476
subst 30465 30466 30321 30467 30477
refl 30462
law 30479
subst 30464 30457 30321 30478 30480
+ 1 30459
= 30460 30482
refl 30458
law 30484
subst 30483 9781 5 23116 30485
subst 30461 30462 30455 30481 30486
spec 28170 3361 28171
subst 30454 30458 30455 30487 30488
subst 30454 30455 30322 30456 30489
= 29961 70
refl 649
law 30492
subst 30491 648 29977 30197 30493
subst 30451 30452 30322 30490 30494
refl 650
law 30496
subst 30450 649 30322 30495 30497
subst 30415 30416 30323 30449 30498
refl 651
law 30500
subst 30414 650 30323 30499 30501
subst 30320 30324 29970 30413 30502
refl 652
law 30504
subst 30319 651 29970 30503 30505
subst 29965 30301 30238 30318 30506
subst 29965 30238 29971 30300 30507
subst 29965 29971 654 30237 30508
gen 30509
gen 30510
gen 30511
mp 658 29959 30512
intro 30513
* 25246 5
* 25858 1
s 30516
= 30515 30517
imp 30518 89
all 30519
imp 30520 89
imp 30521 89
all 30522
imp 30523 89
= 58 359
imp 30525 89
all 30526
spec 26601 193 3784
spec 229 1 3784
mp 229 30528 30529
imp 848 186
imp 15411 30531
spec 13820 17 13821
spec 30532 112 30533
+ 193 5
= 30535 17
spec 251 5 3784
+ 6 17
= 30538 1
+ 51 13
+ 168 5
= 1 30541
= 30541 1
+ 9442 5
= 30544 1
+ 51 18
= 30546 219
refl 9405
law 30548
subst 30547 8 13 28322 30549
+ 9442 1
+ 51 25
= 30551 30552
spec 9407 5 9408
spec 30553 1 30554
subst 30545 9405 30540 30550 30555
= 30541 13
refl 7
law 30558
subst 30557 6 9403 9481 30559
subst 30543 9404 30540 30556 30560
subst 30542 7 30540 30561 30559
+ 219 5
spec 9407 1 9408
spec 9406 5 30564
= 30538 42
refl 30535
law 30567
subst 30566 193 219 19368 30568
subst 30539 30563 30540 30565 30569
subst 30539 30540 7 30562 30570
subst 30539 7 17 3784 30571
mp 30536 30537 30572
intro 30573
mp 253 30534 30574
mp 16192 30575 3784
mp 278 30530 30576
* 26738 5
s 29882
= 30578 30579
imp 30580 89
all 30581
imp 30582 89
imp 30583 89
all 30584
imp 30585 89
* 25246 1
* 25245 25245
* 25245 30588
s 30589
= 30587 30590
imp 30591 89
all 30592
= 219 25245
imp 30594 89
all 30595
imp 30596 89
spec 598 626 3784
= 219 365
imp 30599 89
all 30600
imp 30601 89
imp 223 30602
imp 27681 30603
spec 528 168 3784
spec 30604 359 30605
mp 18686 30606 27711
mp 1451 30607 3784
mp 30597 30598 30608
* 360 902
s 30610
* 30611 5
s 29867
= 30612 30613
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
* 357 17
* 357 26737
* 30621 30622
+ 30623 5
* 26738 30624
= 30625 30579
imp 30626 89
all 30627
imp 30628 89
* 231 25245
* 7863 30630
+ 30631 1
spec 30618 30632 3784
* 25246 30632
* 25858 30631
s 30635
= 30634 30636
spec 30627 30631 3784
= 30625 1
* 25246 30631
+ 30640 30587
* 26738 30623
+ 30642 30578
= 30643 1
+ 30640 30590
* 26737 26737
* 26737 30646
s 30647
+ 30642 30648
= 30649 1
* 751 30631
s 30651
+ 30640 30652
* 25796 30623
s 30654
+ 30642 30655
= 30656 1
+ 25246 751
* 30658 30631
s 30659
+ 26738 25796
* 30661 30623
s 30662
* 1 30623
s 30664
= 30663 30665
= 1 25887
= 25887 1
+ 231 168
* 30669 750
s 30670
+ 357 231
* 30672 757
s 30673
= 30674 1
+ 25245 751
s 30676
= 1 30661
+ 26738 1
+ 26737 1
s 30680
= 30679 30681
spec 11 25245 3784
spec 30682 751 30683
refl 30658
law 30685
subst 30678 30658 30677 30684 30686
= 30674 193
* 30672 1
+ 368 236
= 30689 30690
+ 360 5
* 30692 1
+ 27316 59
= 30693 30694
all 30695
spec 80 231 3784
spec 30696 168 30697
spec 30691 750 30698
refl 30671
law 30700
subst 30688 30670 30676 30699 30701
subst 30675 30677 30658 30687 30702
s 23190
= 25887 30704
+ 231 17
s 30706
= 1 30672
addS 231 17
law 30709
refl 30669
law 30711
subst 30708 30669 30707 30710 30712
= 360 193
+ 357 112
= 1 30715
refl 30706
law 30717
subst 30716 30706 127 3784 30718
refl 357
law 30720
subst 30714 127 30706 30719 30721
subst 28295 30707 30669 30713 30722
refl 25858
law 30724
subst 30705 357 30669 30723 30725
subst 30668 30671 30658 30703 30726
subst 30667 25858 30658 30727 30725
refl 30660
law 30729
subst 30666 30658 25858 30728 30730
+ 30640 30651
s 30732
+ 30642 30654
s 30734
= 30735 193
= 1 30662
* 30661 1
* 26738 1
* 25796 1
+ 30739 30740
= 30738 30741
+ 30611 5
* 30743 1
* 30611 1
+ 30745 59
= 30744 30746
all 30747
spec 80 25246 3784
spec 30748 751 30749
spec 30742 30631 30750
refl 30659
law 30752
subst 30737 30659 30732 30751 30753
refl 30733
law 30755
subst 30736 30732 30659 30754 30756
addS 30640 30651
law 30758
subst 30657 30733 30660 30757 30759
subst 30657 30660 30636 30731 30760
+ 30642 193
= 30649 30762
= 1 30654
= 30654 1
* 168 7863
* 750 30630
* 30766 30767
* 757 30622
* 1 30769
= 30770 30647
* 231 30621
= 1 30772
= 30772 1
* 168 5
* 231 30775
* 231 17
* 357 30777
= 30778 368
refl 30776
law 30780
subst 30779 30775 750 3784 30781
+ 30325 1921
+ 2139 30783
+ 5 30784
= 1 30778
= 30778 1
+ 5 2139
* 14054 30788
* 23406 28717
= 30790 1
+ 30788 30783
+ 28717 1
+ 17 17034
= 30793 30794
spec 28053 2139 28054
spec 30795 30783 30796
* 51 30788
* 112 30788
+ 30798 30799
* 51 28717
* 127 28717
+ 30801 30802
= 30803 1
+ 30788 30799
+ 28717 30802
= 30806 30793
= 30802 1
+ 1921 30325
= 22833 22765
spec 15 1921 3784
spec 30810 30325 30811
* 112 2139
+ 148 30813
* 127 17033
+ 146 30815
= 30816 1
+ 1921 30813
+ 22764 30815
= 30819 22833
= 30815 1
* 5 279
* 17 385
= 30823 70
refl 30822
law 30825
subst 30824 279 17033 29079 30826
* 1921 17
* 22764 1
* 17 9741
= 30829 30830
spec 30057 112 30058
spec 30831 17 30832
* 148 17
* 146 112
= 30835 1209
refl 30834
law 30837
subst 30836 148 1921 29407 30838
= 1 30835
* 146 1
* 127 70
= 30841 30842
spec 23310 5 23311
spec 30843 17 30844
subst 30840 30834 30813 30845 30838
subst 30821 30834 30828 30839 30846
subst 30821 30828 30822 30833 30847
subst 30821 30822 30325 30827 30848
refl 30818
law 30850
subst 30820 30813 30325 30849 30851
+ 1 30815
= 30816 30853
refl 30814
law 30855
subst 30854 148 1921 29407 30856
subst 30817 30818 30809 30852 30857
* 127 25
+ 146 9741
= 30859 30860
all 9764
spec 74 112 3784
spec 30862 5 30863
spec 30861 2139 30864
subst 30808 30814 30809 30858 30865
subst 30808 30809 30783 30812 30866
refl 30805
law 30868
subst 30807 30799 30783 30867 30869
+ 1 30802
= 30803 30871
= 30801 1
* 51 2139
+ 452 30874
+ 4115 29452
= 30876 1
+ 5 30874
+ 17 29452
= 30879 25
spec 56 2139 3784
refl 30878
law 30882
subst 30880 30874 2139 30881 30883
+ 1 29452
= 30876 30885
refl 30875
law 30887
subst 30886 452 5 10235 30888
subst 30877 30878 30788 30884 30889
spec 29472 2139 29478
subst 30873 30875 30788 30890 30891
refl 30800
law 30893
subst 30872 30798 30788 30892 30894
subst 30804 30805 30792 30870 30895
spec 29570 30788 29571
subst 30791 30800 30792 30896 30897
subst 30791 30792 30785 30797 30898
* 14054 30775
* 23406 30777
= 30901 29568
= 30777 1
* 9442 5
* 14054 17
= 30905 1
+ 452 69
+ 4115 279
= 30908 1
+ 5 69
+ 17 279
= 30911 25
refl 30910
law 30913
subst 30912 69 2139 17027 30914
= 30908 17145
refl 30907
law 30917
subst 30916 452 5 10235 30918
subst 30909 30910 30788 30915 30919
= 29550 29553
spec 9873 17 9874
spec 30921 5 30922
subst 30906 30907 30788 30920 30923
= 30777 3361
refl 30775
law 30926
subst 30925 168 9442 23396 30927
subst 30903 30904 30788 30924 30928
refl 30900
law 30930
subst 30902 30775 30788 30929 30931
* 1 30777
= 30778 30933
subst 30934 231 14054 14089 30781
subst 30787 30900 30789 30932 30935
subst 30787 30789 30785 30899 30936
subst 30786 30776 30785 30937 30781
+ 5 1921
* 9442 30939
+ 17 22764
* 14054 30941
= 30942 1
+ 2139 30325
+ 30939 30944
+ 17033 30423
+ 30941 30946
= 30947 1
+ 1921 30944
+ 5 30949
+ 22764 30946
+ 17 30951
= 30952 25
= 30951 1
+ 2139 30809
+ 22764 30423
+ 17033 30956
= 30957 17034
refl 30955
law 30959
subst 30958 30809 30783 30812 30960
+ 22764 17034
+ 17033 22833
= 30962 30963
+ 1009 8
+ 5 22834
= 30965 30966
all 30967
spec 34 1921 3784
spec 30968 2139 30969
spec 30964 30325 30970
subst 30954 30955 30784 30961 30971
refl 30950
law 30973
subst 30953 30949 30784 30972 30974
+ 30941 1
+ 17 22833
= 30976 30977
spec 28053 1921 28054
spec 30978 30944 30979
subst 30948 30950 30785 30975 30980
* 51 30939
* 17 30939
+ 30982 30983
* 51 30941
* 112 30941
+ 30985 30986
= 30987 1
+ 30939 30983
+ 30941 30986
= 30990 30976
= 30986 1
+ 69 30459
* 112 22764
+ 279 30994
= 30995 1
+ 2139 30459
+ 17033 30994
= 30998 17034
= 30994 1
* 2139 112
spec 30092 112 30093
* 279 127
= 31003 3579
refl 30469
law 31005
subst 31004 69 2139 17027 31006
= 1 31003
spec 30367 112 30368
subst 31008 30469 30459 31009 31006
subst 31000 30469 31001 31007 31010
subst 31000 31001 30325 31002 31011
refl 30997
law 31013
subst 30999 30459 30325 31012 31014
+ 1 30994
= 30995 31016
refl 30993
law 31018
subst 31017 69 2139 17027 31019
subst 30996 30997 30944 31015 31020
* 112 25
+ 279 313
= 31022 31023
spec 15680 5 15681
spec 31024 1921 31025
subst 30992 30993 30944 31021 31026
refl 30989
law 31028
subst 30991 30983 30944 31027 31029
+ 1 30986
= 30987 31031
= 30985 1
+ 452 30129
* 51 22764
+ 4115 31035
= 31036 1
+ 5 30129
+ 17 31035
= 31039 25
spec 56 1921 3784
refl 31038
law 31042
subst 31040 30129 1921 31041 31043
+ 1 31035
= 31036 31045
refl 31034
law 31047
subst 31046 452 5 10235 31048
subst 31037 31038 30939 31044 31049
spec 29472 1921 29478
subst 31033 31034 30939 31050 31051
refl 30984
law 31053
subst 31032 30982 30939 31052 31054
subst 30988 30989 30945 31030 31055
spec 30921 30939 30922
subst 30943 30984 30945 31056 31057
subst 30943 30945 30785 30981 31058
* 9442 7863
* 14054 30621
= 31061 29550
= 30621 1
* 14054 5
* 23406 17
= 31065 1
+ 452 148
+ 4115 146
= 31068 1
+ 5 148
+ 17 146
= 31071 25
refl 31070
law 31073
subst 31072 148 1921 29407 31074
+ 1 146
= 31068 31076
refl 31067
law 31078
subst 31077 452 5 10235 31079
subst 31069 31070 30939 31075 31080
spec 29570 5 29571
subst 31066 31067 30939 31081 31082
= 30621 3361
refl 7863
law 31085
subst 31084 231 14054 14089 31086
subst 31063 31064 30939 31083 31087
refl 31060
law 31089
subst 31062 7863 30939 31088 31090
* 1 30621
= 30772 31092
refl 30766
law 31094
subst 31093 168 9442 23396 31095
subst 30774 31060 30940 31091 31096
subst 30774 30940 30785 31059 31097
subst 30774 30785 30776 30938 31098
subst 30774 30776 25245 30782 31099
subst 30773 30766 25245 31100 31095
* 26737 1
= 31102 30647
= 1 30769
= 30769 1
* 750 231
* 31106 25245
* 757 357
* 31108 26737
* 1 26737
= 31109 31110
= 11017 23190
spec 66 750 3784
spec 31112 231 31113
refl 31107
law 31115
subst 31111 31106 25245 31114 31116
= 1 31109
* 31108 1
* 757 368
= 31119 31120
* 11520 1
* 902 59
= 31122 31123
all 31124
spec 86 750 3784
spec 31125 231 31126
spec 31121 25245 31127
subst 31118 31107 30767 31128 31116
subst 31105 31107 30588 31117 31129
refl 30767
law 31131
subst 31104 30767 30588 31130 31132
refl 30589
law 31134
subst 31103 30588 30767 31133 31135
subst 30771 25245 30766 31101 31136
* 30621 1
* 25796 31138
* 30772 11017
= 31139 31140
* 25842 59
* 365 11042
= 31142 31143
all 31144
* 23926 59
* 1182 70
= 31146 31147
all 31148
all 31149
spec 605 168 3784
spec 31150 750 31151
spec 31145 7863 31152
spec 31141 30630 31153
subst 30765 30768 30589 31137 31154
refl 30651
law 31156
subst 30764 30651 30589 31155 31157
refl 30645
law 31159
subst 30763 30589 30651 31158 31160
subst 30650 30653 30636 30761 31161
+ 30642 1
= 30643 31163
refl 30641
law 31165
subst 31164 30587 30590 3784 31166
subst 30644 30645 30636 31162 31167
+ 30623 1
* 26738 31169
+ 30642 30739
= 31170 31171
* 30611 8
+ 30612 30745
= 31173 31174
all 31175
spec 74 25246 3784
spec 31176 30631 31177
spec 31172 1 31178
subst 30639 30641 30636 31168 31179
mp 30637 30638 31180
intro 31181
mp 30629 30633 31182
intro 31183
mp 30620 3784 31184
intro 31185
gen 31186
mp 30593 30609 31187
intro 31188
dne 31189
mp 30586 3784 31190
intro 31191
gen 31192
mp 30527 30577 31193
intro 31194
dne 31195
mp 30524 3784 31196
intro 31197
gen 31198
mp 335 3784 31199
intro 31200
dne 31201
intro 31202
intro 31203
intro 31204
intro 31205
gen 31206
gen 31207
gen 31208
gen 31209
mp 647 30514 31210
intro 31211
* 385 69
= 31213 1
* 112 83
* 112 69
* 127 31216
= 31217 1
* 112 29008
* 146 148
= 1 31220
spec 30843 70 30844
refl 601
law 31223
subst 31221 601 31219 31222 31224
= 31217 9741
= 31216 1
* 17 148
= 1 31228
= 31228 1
= 31228 70
refl 29008
law 31232
subst 31231 70 3361 19420 31233
subst 31230 30457 30321 30478 31234
subst 31229 29008 30321 31235 31233
* 17 64
= 30813 1
* 1 69
= 30822 59
refl 31239
law 31241
subst 31240 69 2139 17027 31242
* 3361 5
spec 30073 5 30074
* 70 5
= 30834 3361
refl 31246
law 31248
subst 31247 70 3361 19420 31249
= 1 30834
spec 30056 5 30083
subst 31251 31246 31237 31252 31249
subst 31238 31246 31244 31250 31253
subst 31238 31244 31239 31245 31254
subst 31238 31239 30321 31243 31255
= 31216 313
refl 83
law 31258
subst 31257 59 64 30049 31259
subst 31227 31237 30321 31256 31260
subst 31227 30321 29008 31236 31261
refl 31215
law 31263
subst 31226 83 29008 31262 31264
subst 31218 31219 601 31225 31265
spec 29387 59 29388
subst 31214 31215 601 31266 31267
gen 31268
gen 31269
gen 31270
gen 31271
mp 606 31212 31272
intro 31273
spec 224 1 3784
mp 223 31275 3784
* 168 1
* 17 29966
s 31278
= 31277 31279
imp 31280 89
all 31281
imp 31282 89
s 59
* 6 31284
= 31285 593
spec 31281 31284 3784
s 64
* 193 31288
* 1 1
* 1 31290
s 31291
= 31289 31292
* 6 5
s 31294
* 18552 31295
= 31296 1
+ 31290 31291
+ 31290 31298
+ 31290 31299
+ 1 31300
+ 1 31301
+ 1 31302
+ 51 31303
+ 51 31304
* 193 193
* 193 31306
s 31307
* 6 6
* 6 31309
s 31310
= 1 31311
= 31311 1
+ 31304 51
+ 591 592
+ 591 31315
+ 591 31316
+ 5 31317
+ 5 31318
+ 5 31319
+ 51 31320
+ 31321 51
= 31322 1
+ 31303 51
+ 51 31324
+ 31320 51
+ 51 31326
= 31327 219
= 31326 1
+ 51 31302
+ 1 31330
spec 29507 31302 29509
+ 31302 51
+ 1 31333
+ 31319 51
+ 5 31335
= 31336 8
= 31335 1
+ 51 31301
+ 1 31339
spec 29507 31301 29509
+ 31301 51
+ 1 31342
+ 31318 51
+ 5 31344
= 31345 8
= 31344 1
+ 51 31300
+ 1 31348
spec 29507 31300 29509
+ 31300 51
+ 1 31351
+ 31317 51
+ 5 31353
= 31354 8
= 31353 1
+ 51 31299
+ 31290 31357
+ 591 219
+ 591 1
+ 51 31360
= 31359 31361
+ 29966 8
+ 29966 1
+ 5 31364
= 31363 31365
all 31366
spec 34 31290 3784
spec 31367 51 31368
spec 31362 31299 31369
+ 31299 51
+ 31290 31371
+ 31316 51
+ 591 31373
= 31374 31360
= 31373 1
+ 51 31298
+ 31290 31377
spec 31362 31298 31369
+ 31298 51
+ 31290 31380
+ 31315 51
+ 591 31382
= 31383 31360
= 31382 1
+ 51 31291
+ 31290 31386
spec 31362 31291 31369
+ 31291 51
+ 31290 31389
+ 592 51
+ 591 31391
= 31392 31360
+ 592 1
+ 1 592
= 31394 31395
spec 15 31291 3784
spec 31396 51 31397
refl 31390
law 31399
subst 31393 31389 31386 31398 31400
+ 31315 1
+ 591 31394
= 31402 31403
+ 29966 5
+ 31405 1
= 31406 31363
all 31407
spec 23 31290 3784
spec 31408 31291 31409
spec 31404 51 31410
subst 31385 31390 31387 31401 31411
subst 31385 31387 31377 31388 31412
refl 31381
law 31414
subst 31384 31380 31377 31413 31415
+ 31316 1
+ 591 31402
= 31417 31418
spec 31408 31298 31409
spec 31419 51 31420
subst 31376 31381 31378 31416 31421
subst 31376 31378 31357 31379 31422
refl 31372
law 31424
subst 31375 31371 31357 31423 31425
+ 31317 1
+ 591 31417
= 31427 31428
spec 31408 31299 31409
spec 31429 51 31430
subst 31356 31372 31358 31426 31431
subst 31356 31358 31348 31370 31432
refl 31352
law 31434
subst 31355 31351 31348 31433 31435
+ 31318 1
+ 5 31427
= 31437 31438
spec 22 31300 28089
spec 31439 51 31440
subst 31347 31352 31349 31436 31441
subst 31347 31349 31339 31350 31442
refl 31343
law 31444
subst 31346 31342 31339 31443 31445
+ 31319 1
+ 5 31437
= 31447 31448
spec 22 31301 28089
spec 31449 51 31450
subst 31338 31343 31340 31446 31451
subst 31338 31340 31330 31341 31452
refl 31334
law 31454
subst 31337 31333 31330 31453 31455
+ 31320 1
+ 5 31447
= 31457 31458
spec 22 31302 28089
spec 31459 51 31460
subst 31329 31334 31331 31456 31461
subst 31329 31331 31304 31332 31462
refl 31325
law 31464
subst 31328 31324 31304 31463 31465
+ 31321 1
+ 51 31457
= 31467 31468
spec 9407 31303 9408
spec 31469 51 31470
subst 31323 31325 31305 31466 31471
s 31304
= 1 31322
+ 31304 0
s 31475
+ 31321 0
s 31477
= 31478 193
add0 31304
law 31480
refl 31476
law 31482
subst 31479 31475 31304 31481 31483
addS 31304 0
law 31485
subst 31323 31476 31473 31484 31486
refl 31314
law 31488
subst 31474 31314 31473 31487 31489
= 31311 193
= 31310 1
+ 1 31290
+ 1 31493
+ 51 31494
* 219 31495
+ 5 591
+ 5 31497
+ 51 31498
* 9403 31499
= 31500 1
+ 1 31299
+ 31495 31502
+ 5 31316
+ 31499 31504
= 31505 1
+ 31494 31502
+ 51 31507
+ 31498 31504
+ 51 31509
= 31510 219
= 31509 1
+ 31493 31502
+ 1 31513
+ 31497 31504
+ 5 31515
= 31516 8
= 31515 1
+ 31290 31502
+ 1 31519
+ 591 31504
+ 5 31521
= 31522 8
+ 591 8
+ 5 31360
= 31524 31525
spec 31367 1 31368
spec 31526 31299 31527
refl 31520
law 31529
subst 31523 31519 31301 31528 31530
+ 31497 1
= 31532 31525
spec 22 31290 28089
spec 31533 31502 31534
subst 31518 31520 31302 31531 31535
refl 31514
law 31537
subst 31517 31513 31302 31536 31538
+ 31498 1
+ 5 31532
= 31540 31541
spec 22 31493 28089
spec 31542 31502 31543
subst 31512 31514 31303 31539 31544
refl 31508
law 31546
subst 31511 31507 31303 31545 31547
+ 31499 1
+ 51 31540
= 31549 31550
spec 9407 31494 9408
spec 31551 31502 31552
subst 31506 31508 31304 31548 31553
* 51 31495
* 1 31495
+ 31555 31556
* 51 31499
* 5 31499
+ 31558 31559
= 31560 1
+ 31495 31556
+ 31499 31559
= 31563 31549
= 31559 1
* 1 31494
+ 52 31566
* 5 31498
+ 9781 31568
= 31569 1
+ 1 31566
+ 5 31568
= 31572 8
= 31568 1
* 1 31493
+ 31290 31575
* 5 31497
+ 591 31577
= 31578 31360
* 5 8
+ 591 59
= 31580 31581
spec 73 1 9800
spec 31582 31290 31583
refl 31576
law 31585
subst 31579 31575 31298 31584 31586
spec 31582 31493 31583
subst 31574 31576 31299 31587 31588
refl 31571
law 31590
subst 31573 31566 31299 31589 31591
+ 1 31568
= 31569 31593
refl 31567
law 31595
subst 31594 52 1 9787 31596
subst 31570 31571 31502 31592 31597
spec 9799 31494 9801
subst 31565 31567 31502 31598 31599
refl 31562
law 31601
subst 31564 31556 31502 31600 31602
+ 1 31559
= 31560 31604
= 31558 1
* 51 31494
+ 30126 31607
* 51 31498
+ 30126 31609
= 31610 1
+ 51 31607
+ 51 31609
= 31613 219
= 31609 1
* 51 31493
+ 55 31616
* 51 31497
+ 452 31618
= 31619 1
+ 1 31616
+ 5 31618
= 31622 8
= 31618 1
* 51 31290
+ 55 31625
* 51 591
+ 452 31627
= 31628 1
+ 1 31625
+ 5 31627
= 31631 8
spec 56 31290 3784
refl 31630
law 31634
subst 31632 31625 31290 31633 31635
+ 1 31627
= 31628 31637
refl 31626
law 31639
subst 31638 55 1 9859 31640
subst 31629 31630 31493 31636 31641
spec 29476 1 29477
spec 29475 31290 31643
subst 31624 31626 31493 31642 31644
refl 31621
law 31646
subst 31623 31616 31493 31645 31647
+ 1 31618
= 31619 31649
refl 31617
law 31651
subst 31650 55 1 9859 31652
subst 31620 31621 31494 31648 31653
spec 29475 31493 31643
subst 31615 31617 31494 31654 31655
refl 31612
law 31657
subst 31614 31607 31494 31656 31658
+ 1 31609
= 31610 31660
refl 31608
law 31662
subst 31661 30126 51 30141 31663
subst 31611 31612 31495 31659 31664
spec 30148 31494 30149
subst 31606 31608 31495 31665 31666
refl 31557
law 31668
subst 31605 31555 31495 31667 31669
subst 31561 31562 31503 31603 31670
spec 9873 1 9874
spec 9872 31495 31672
subst 31501 31557 31503 31671 31673
subst 31501 31503 31304 31554 31674
* 219 31306
* 9403 31309
= 31677 9870
= 31309 1
* 219 219
* 9403 9403
= 31681 1
+ 219 31493
spec 9406 31493 30564
* 1 219
+ 30146 31685
* 51 9403
* 5 9403
+ 31687 31688
= 31689 1
+ 219 31685
+ 9403 31688
= 31692 9404
= 31688 1
+ 52 31290
+ 9781 591
+ 1 591
= 31696 31697
refl 31695
law 31699
subst 31698 52 1 9787 31700
spec 9799 1 9801
subst 31694 31695 31493 31701 31702
refl 31691
law 31704
subst 31693 31685 31493 31703 31705
+ 1 31688
= 31689 31707
= 31687 1
+ 30126 452
= 31710 1
+ 51 55
+ 51 452
= 31713 219
refl 31712
law 31715
subst 31714 55 1 9859 31716
= 31710 9863
refl 30147
law 31719
subst 31718 30126 51 30141 31720
subst 31711 31712 219 31717 31721
spec 30148 1 30149
subst 31709 30147 219 31722 31723
refl 31686
law 31725
subst 31708 30146 219 31724 31726
subst 31690 31691 31683 31706 31727
spec 9872 219 31672
subst 31682 31686 31683 31728 31729
subst 31682 31683 31495 31684 31730
* 219 193
* 9403 6
= 31733 9870
refl 31732
law 31735
subst 31734 193 219 19368 31736
* 1 6
= 31309 31738
refl 31306
law 31740
subst 31739 193 219 19368 31741
subst 31679 31732 31680 31737 31742
subst 31679 31680 31495 31731 31743
refl 31676
law 31745
subst 31678 31306 31495 31744 31746
* 1 31309
= 31310 31748
refl 31307
law 31750
subst 31749 193 219 19368 31751
subst 31492 31676 31496 31747 31752
subst 31492 31496 31304 31675 31753
refl 31308
law 31755
subst 31491 31307 31304 31754 31756
subst 31313 31473 31314 31490 31757
subst 31313 31314 31305 31472 31758
subst 31312 31308 31305 31759 31756
+ 51 219
+ 51 31493
* 31761 31762
+ 51 9403
+ 51 31497
* 31764 31765
= 31766 1
+ 1 31502
+ 51 31768
+ 31762 31769
+ 5 31504
+ 51 31771
+ 31765 31772
= 31773 1
+ 31493 31769
+ 51 31775
+ 31497 31772
+ 51 31777
= 31778 219
= 31777 1
+ 31290 31769
+ 1 31781
+ 591 31772
+ 5 31783
= 31784 8
= 31783 1
+ 31290 31768
+ 51 31787
+ 591 31771
+ 51 31789
= 31790 219
= 31789 1
spec 31526 31502 31527
subst 31792 31520 31302 31531 31793
refl 31788
law 31795
subst 31791 31787 31302 31794 31796
spec 31362 31768 31369
subst 31786 31788 31330 31797 31798
refl 31782
law 31800
subst 31785 31781 31330 31799 31801
spec 31533 31769 31534
subst 31780 31782 31331 31802 31803
subst 31780 31331 31304 31332 31804
refl 31776
law 31806
subst 31779 31775 31304 31805 31807
+ 31765 1
+ 51 31532
= 31809 31810
spec 9407 31493 9408
spec 31811 31769 31812
subst 31774 31776 31305 31808 31813
* 51 31762
* 219 31762
+ 31815 31816
* 51 31765
* 9403 31765
+ 31818 31819
= 31820 1
+ 31762 31816
+ 31765 31819
= 31823 31809
= 31819 1
+ 1 31298
+ 31762 31826
+ 5 31315
+ 31765 31828
= 31829 1
+ 31493 31826
+ 51 31831
+ 31497 31828
+ 51 31833
= 31834 219
= 31833 1
+ 31290 31826
+ 1 31837
+ 591 31828
+ 5 31839
= 31840 8
spec 31526 31298 31527
refl 31838
law 31843
subst 31841 31837 31502 31842 31844
spec 31533 31826 31534
subst 31836 31838 31768 31845 31846
refl 31832
law 31848
subst 31835 31831 31768 31847 31849
spec 31811 31826 31812
subst 31830 31832 31769 31850 31851
* 1 31762
+ 31815 31853
* 5 31765
+ 31818 31855
= 31856 1
+ 31762 31853
+ 31765 31855
= 31859 31809
= 31855 1
+ 52 31575
+ 9781 31577
= 31863 1
+ 1 31575
+ 5 31577
= 31866 8
refl 31865
law 31868
subst 31867 31575 31298 31584 31869
+ 1 31577
= 31863 31871
refl 31862
law 31873
subst 31872 52 1 9787 31874
subst 31864 31865 31826 31870 31875
spec 9799 31493 9801
subst 31861 31862 31826 31876 31877
refl 31858
law 31879
subst 31860 31853 31826 31878 31880
+ 1 31855
= 31856 31882
= 31818 1
+ 30126 31616
+ 30126 31618
= 31886 1
+ 51 31616
+ 51 31618
= 31889 219
refl 31888
law 31891
subst 31890 31616 31493 31645 31892
= 31886 31649
refl 31885
law 31895
subst 31894 30126 51 30141 31896
subst 31887 31888 31762 31893 31897
spec 30148 31493 30149
subst 31884 31885 31762 31898 31899
refl 31854
law 31901
subst 31883 31815 31762 31900 31902
subst 31857 31858 31827 31881 31903
spec 9872 31762 31672
subst 31825 31854 31827 31904 31905
subst 31825 31827 31769 31852 31906
refl 31822
law 31908
subst 31824 31816 31769 31907 31909
+ 1 31819
= 31820 31911
refl 31817
law 31913
subst 31912 31815 31762 31900 31914
subst 31821 31822 31770 31910 31915
* 31764 1
+ 55 9870
= 31917 31918
spec 9873 219 9874
spec 31919 31762 31920
subst 31767 31817 31770 31916 31921
subst 31767 31770 31305 31814 31922
* 193 1
s 31924
* 31761 31925
* 31764 31295
= 31927 31917
= 31295 1
+ 31493 51
+ 31497 51
= 31931 1
+ 51 31290
+ 1 31933
spec 29507 31290 29509
+ 31290 51
+ 1 31936
+ 591 51
+ 5 31938
= 31939 8
= 31360 31697
spec 15 31290 3784
spec 31941 51 31942
refl 31937
law 31944
subst 31940 31936 31933 31943 31945
spec 31533 51 31534
subst 31932 31937 31934 31946 31947
subst 31932 31934 31762 31935 31948
s 31493
= 1 31931
+ 31493 0
s 31952
+ 31497 0
s 31954
= 31955 193
add0 31493
law 31957
refl 31953
law 31959
subst 31956 31952 31493 31958 31960
addS 31493 0
law 31962
subst 31932 31953 31950 31961 31963
refl 31930
law 31965
subst 31951 31930 31950 31964 31966
= 31295 193
= 31294 1
* 219 1
* 9403 5
= 31971 1
+ 55 31290
+ 452 591
= 31974 31697
refl 31973
law 31976
subst 31975 55 1 9859 31977
spec 9872 1 31672
subst 31972 31973 31493 31978 31979
= 31294 64
refl 31924
law 31982
subst 31981 193 219 19368 31983
subst 31969 31970 31493 31980 31984
refl 31925
law 31986
subst 31968 31924 31493 31985 31987
subst 31929 31950 31930 31967 31988
subst 31929 31930 31762 31949 31989
refl 31926
law 31991
subst 31928 31925 31762 31990 31992
* 1 31295
= 31296 31994
s 193
= 18552 1
+ 219 51
+ 9403 51
= 31999 1
+ 51 18318
+ 51 9458
= 32002 219
refl 32001
law 32004
subst 32003 18318 219 19345 32005
spec 9406 51 30564
subst 32000 32001 31761 32006 32007
s 219
= 1 31999
+ 219 0
s 32011
+ 9403 0
s 32013
= 32014 193
add0 219
law 32016
refl 32012
law 32018
subst 32015 32011 219 32017 32019
addS 219 0
law 32021
subst 32000 32012 32009 32020 32022
refl 31998
law 32024
subst 32010 31998 32009 32023 32025
= 18552 193
refl 31996
law 32028
subst 32027 193 219 19368 32029
subst 31997 32009 31998 32026 32030
subst 31997 31998 31761 32008 32031
* 31996 31925
refl 32033
law 32034
subst 31995 31996 31761 32032 32035
subst 31297 31926 31763 31993 32036
subst 31297 31763 31305 31923 32037
subst 31297 31305 31308 31760 32038
subst 31293 193 5 18401 32039
mp 31286 31287 32040
intro 32041
mp 31283 3784 32042
intro 32043
gen 32044
mp 196 31276 32045
intro 32046
dne 32047
intro 32048
gen 32049
mp 599 31274 32050
intro 32051
imp 579 89
all 32053
= 27115 17
imp 32055 89
all 32056
imp 32057 89
imp 32058 89
imp 829 32059
imp 32060 89
imp 32061 89
all 32062
imp 32063 89
* 193 5
spec 248 32065 3784
spec 32064 17 32066
imp 837 89
all 32068
imp 32069 89
spec 32068 1 3784
imp 27122 837
* 627 1
+ 32073 5
= 32074 750
imp 32075 89
all 32076
imp 32077 89
imp 32078 89
imp 24981 32079
imp 32080 89
imp 32081 24990
all 32082
= 572 757
imp 32084 89
all 32085
imp 32086 89
imp 32087 89
imp 476 32088
imp 32089 89
= 757 478
imp 32091 89
all 32092
imp 32093 89
imp 32094 89
imp 476 32095
imp 32096 89
imp 32090 32097
all 32098
all 32099
spec 583 112 3784
spec 32100 17 32101
spec 32083 5 32102
spec 32072 1 32103
mp 579 32104 3784
mp 485 32071 32105
intro 32106
mp 32070 3784 32107
intro 32108
gen 32109
mp 32054 32067 32110
intro 32111
dne 32112
gen 32113
gen 32114
gen 32115
mp 590 32052 32116
intro 32117
mp 578 3784 27261
intro 32119
dne 32120
mp 476 3784 32121
mp 576 3784 3784
intro 32123
intro 32124
mp 578 3784 32125
intro 32126
dne 32127
spec 706 1 3784
= 1 27274
subst 32130 572 127 3784 27282
subst 7690 572 478 27283 32131
mp 479 32129 32132
intro 32133
mp 708 3784 32134
intro 32135
gen 32136
mp 575 32128 32137
intro 32138
dne 32139
mp 482 32122 32140
intro 32141
intro 32142
gen 32143
gen 32144
gen 32145
gen 32146
mp 584 32118 32147
intro 32148
imp 2095 556
imp 223 32150
all 32151
imp 32152 560
imp 32153 89
imp 32154 89
imp 223 32155
imp 32156 89
imp 32157 89
all 32158
imp 32159 89
imp 568 32160
all 32161
imp 2138 556
imp 223 32163
all 32164
imp 32165 200
imp 32166 89
imp 32167 89
imp 223 32168
imp 32169 89
imp 32170 89
all 32171
imp 32172 89
ind 568
= 59 168
imp 32175 89
all 32176
imp 32177 89
imp 2138 32178
imp 223 32179
all 32180
imp 102 89
imp 32181 32182
imp 32183 89
imp 32184 89
imp 229 32185
imp 32186 89
spec 32171 193 3784
mp 229 3784 30529
spec 10387 0 17400
mp 223 32190 3784
mp 2138 32191 3784
mp 2134 18528 32192
intro 32193
dne 32194
intro 32195
intro 32196
gen 32197
mp 32181 3784 32198
mp 102 32199 27097
intro 32200
mp 32184 32189 32201
intro 32202
mp 32187 32188 32203
intro 32204
mp 32173 32174 32205
imp 18692 556
imp 223 32207
all 32208
imp 32209 18428
imp 32210 89
imp 32211 89
imp 223 32212
imp 32213 89
imp 32214 89
all 32215
imp 32216 89
* 5 168
= 219 32218
imp 32219 89
all 32220
imp 32221 89
* 17 231
= 59 32223
imp 32224 89
all 32225
imp 32226 89
imp 2095 32227
imp 223 32228
all 32229
= 113 32218
imp 32231 89
all 32232
imp 32233 89
imp 32234 89
imp 32230 32235
imp 32236 89
imp 32237 89
imp 32222 32238
imp 32239 89
spec 32215 31738 3784
spec 527 6 22181
mp 223 32242 3784
mp 2091 32243 18726
mp 32222 3784 32244
= 1 168
imp 32246 89
= 70 112
imp 32248 89
all 32249
imp 32250 89
= 70 148
imp 32252 89
all 32253
imp 32254 89
imp 32251 32255
spec 540 1 3784
spec 539 5 32257
spec 32256 168 32258
imp 614 662
imp 223 32260
spec 32261 1 3784
mp 223 32262 3784
spec 216 17 12317
spec 209 168 29847
mp 2095 32265 3784
mp 32247 32266 3784
mp 235 32264 32267
mp 552 32263 32268
mp 556 32259 32269
mp 32227 3784 32270
intro 32271
= 64 32218
spec 32225 5 3784
= 3361 32223
subst 1748 1 168 3784 4111
* 1 231
= 236 32277
spec 66 168 3784
spec 32278 5 32279
subst 32275 168 1 32276 32280
mp 32273 32274 32281
intro 32282
mp 32227 3784 32283
intro 32284
mp 32247 32272 32285
intro 32286
dne 32287
intro 32288
intro 32289
gen 32290
mp 32230 3784 32291
= 8 32218
imp 32293 89
all 32294
imp 32295 89
spec 16084 1 16085
spec 16594 31738 32297
mp 121 32298 3784
spec 547 1 3784
spec 546 6 32300
mp 2091 32301 18726
mp 32296 32299 32302
mp 32234 32292 32303
intro 32304
mp 32237 32245 32305
intro 32306
mp 32240 32241 32307
intro 32308
intro 32309
mp 121 3784 3784
intro 32311
intro 32312
mp 561 3784 32313
intro 32314
dne 32315
mp 121 32310 32316
intro 32317
mp 559 3784 3784
intro 32319
intro 32320
mp 561 3784 32321
intro 32322
dne 32323
mp 559 32318 32324
intro 32325
mp 562 3784 3784
intro 32327
intro 32328
mp 564 3784 32329
intro 32330
dne 32331
mp 562 32326 32332
intro 32333
mp 564 3784 26440
intro 32335
dne 32336
mp 223 32334 32337
intro 32338
mp 565 32339 3784
mp 32217 3784 32340
intro 32341
gen 32342
mp 567 3784 32343
intro 32344
dne 32345
intro 32346
gen 32347
mp 32162 32206 32348
gen 32349
mp 570 32149 32350
intro 32351
+ 11325 1
= 32353 69
imp 32354 89
all 32355
imp 32356 89
= 25 11325
imp 32358 89
all 32359
imp 32360 89
= 113 11269
imp 32362 89
all 32363
imp 32364 89
= 11270 5
imp 32366 89
all 32367
imp 32368 89
imp 32369 121
imp 32365 32370
spec 16595 9781 16596
spec 32371 59 32372
= 5 9781
imp 402 121
spec 110 5 3784
spec 32375 9781 32376
= 1 11325
refl 9781
law 32379
subst 32378 9781 5 23116 32380
mp 32374 32377 32381
mp 32361 32373 32382
= 11270 148
imp 32384 89
all 32385
imp 32386 89
imp 223 32387
imp 16840 32388
all 16846
= 2244 112
imp 32391 89
all 32392
imp 32393 89
= 8758 148
imp 32395 89
all 32396
imp 32397 89
imp 108 32398
imp 32394 32399
all 32400
all 32401
spec 157 5 3784
spec 32402 5 32403
spec 32390 51 32404
spec 32389 1 32405
mp 10285 32406 10400
mp 223 32407 3784
mp 32357 32383 32408
intro 32409
gen 32410
gen 32411
mp 548 32352 32412
intro 32413
= 9741 279
imp 32415 89
all 32416
imp 32417 89
* 112 64
= 32419 69
spec 32416 64 3784
* 127 2139
= 32422 1
* 313 5
* 395 17
= 32425 3361
refl 32424
law 32427
subst 32426 313 17 3784 32428
= 1 32425
spec 22792 5 23312
subst 32430 32424 32419 32431 32428
subst 32423 32424 69 32429 32432
mp 32420 32421 32433
intro 32434
mp 32418 3784 32435
intro 32436
gen 32437
mp 532 3784 32438
intro 32439
dne 32440
intro 32441
gen 32442
gen 32443
gen 32444
mp 541 32414 32445
intro 32446
+ 30126 1
= 32448 69
imp 32449 89
all 32450
imp 32451 89
= 219 30126
imp 32453 89
all 32454
imp 32455 89
= 32448 5
imp 32457 89
all 32458
imp 32459 89
imp 32460 223
imp 32456 32461
spec 10388 30126 10389
spec 32462 59 32463
= 51 30126
= 51 1
imp 32466 223
spec 110 51 3784
spec 32467 30126 32468
= 1 30126
refl 30126
law 32471
subst 32470 30126 51 30141 32472
mp 32465 32469 32473
mp 32456 32464 32474
= 32448 148
imp 32476 89
all 32477
imp 32478 89
imp 223 32479
imp 274 32480
= 14629 395
imp 32482 89
all 32483
imp 32484 89
imp 108 32485
imp 610 32486
all 32487
spec 27706 5 27707
spec 32488 51 32489
spec 32481 1 32490
mp 301 32491 3784
mp 223 32492 3784
mp 32452 32475 32493
intro 32494
intro 32495
gen 32496
gen 32497
mp 529 32447 32498
intro 32499
= 51 459
imp 32501 89
all 32502
imp 32503 89
imp 32504 89
imp 457 32505
imp 32506 89
= 51 478
imp 32508 89
all 32509
imp 32510 89
imp 32511 89
imp 476 32512
imp 32513 89
s 1969
+ 32515 1
= 32516 491
imp 32517 89
all 32518
imp 32519 89
+ 496 1969
= 51 32521
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
imp 32520 32526
imp 32527 89
imp 32514 32528
imp 470 32529
all 32530
all 32531
imp 32507 89
imp 32532 32533
imp 32534 89
imp 32535 89
imp 32507 32536
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
spec 518 51 3784
s 30126
= 451 32543
imp 32544 89
all 32545
imp 32546 89
* 1 32543
+ 32548 51
= 51 32549
imp 32550 89
all 32551
imp 32552 89
imp 32553 89
imp 32547 32554
imp 32555 89
* 168 51
s 32557
= 7 32558
imp 32559 89
all 32560
imp 32561 89
* 1 32558
+ 32563 5
= 51 32564
imp 32565 89
all 32566
imp 32567 89
imp 32568 89
imp 32562 32569
imp 32570 89
s 1921
+ 32572 1
* 489 51
s 32574
= 32573 32575
imp 32576 89
all 32577
imp 32578 89
* 1 32575
+ 32580 1921
= 51 32581
imp 32582 89
all 32583
imp 32584 89
imp 32585 89
imp 32579 32586
imp 32587 89
imp 32571 32588
imp 470 32589
all 32590
all 32591
imp 32556 89
imp 32592 32593
imp 32594 89
imp 32595 89
imp 32556 32596
imp 32597 89
spec 32539 51 3784
+ 450 0
= 32600 32543
spec 32545 0 3784
= 32600 1
= 1 32543
= 32543 1
= 32543 193
refl 32543
law 32607
subst 32606 30126 51 30141 32608
subst 32605 450 9776 9820 32609
subst 32604 32543 9776 32610 32608
+ 9776 0
add0 9776
law 32613
= 32600 9833
refl 32600
law 32616
subst 32615 450 9776 9820 32617
subst 32603 32612 9776 32614 32618
subst 32603 9776 32543 32611 32619
mp 32601 32602 32620
intro 32621
mp 32547 3784 32622
* 0 32543
+ 32624 51
= 51 32625
spec 32551 0 3784
= 1 32625
= 32625 1
= 32625 18318
= 32624 1
* 0 9776
spec 49 9776 3784
= 32624 48
refl 32624
law 32635
subst 32634 32543 9776 32610 32636
subst 32631 32632 0 32633 32637
refl 32625
law 32639
subst 32630 32624 0 32638 32640
subst 32629 18316 51 18317 32641
subst 32628 32625 51 32642 32640
mp 32626 32627 32643
intro 32644
mp 32553 32623 32645
intro 32646
mp 32556 3784 32647
mp 32592 3784 26530
mp 32556 32649 32647
intro 32650
mp 32595 32648 32651
intro 32652
mp 32598 32599 32653
intro 32654
mp 32541 32542 32655
intro 32656
gen 32657
mp 521 32500 32658
intro 32659
imp 325 89
all 32661
imp 269 4391
= 337 359
imp 32664 89
all 32665
imp 32666 89
imp 32667 89
imp 336 32668
imp 32669 89
imp 301 32670
imp 32671 89
imp 32663 32672
imp 32673 89
imp 32674 89
all 32675
imp 32676 89
spec 352 17 3784
spec 32677 5 32678
spec 282 1 3784
imp 1328 4391
= 15424 359
imp 32682 89
all 32683
imp 32684 89
imp 32685 89
imp 278 32686
imp 32687 89
imp 610 32688
imp 32689 89
imp 32681 32690
imp 32691 89
imp 32692 281
imp 1518 32693
imp 1446 3024
= 22287 750
imp 32696 89
all 32697
imp 32698 89
imp 32699 89
imp 394 32700
imp 32701 89
imp 2230 32702
imp 32703 89
imp 32695 32704
imp 32705 89
imp 32706 397
imp 8769 32707
all 32708
imp 9063 11348
imp 8813 32710
all 32711
all 32712
spec 425 112 3784
spec 32713 17 32714
spec 32709 5 32715
spec 32694 1 32716
mp 291 32717 3784
mp 325 32718 3784
mp 255 32680 32719
intro 32720
mp 16803 3784 32721
intro 32722
gen 32723
mp 32662 32679 32724
intro 32725
dne 32726
intro 32727
gen 32728
gen 32729
gen 32730
mp 449 32660 32731
intro 32732
+ 30621 1
= 32734 148
imp 32735 89
all 32736
imp 32737 89
= 432 30621
imp 32739 89
all 32740
imp 32741 89
= 1291 26144
imp 32743 89
all 32744
imp 32745 89
+ 26144 1
= 32747 5
imp 32748 89
all 32749
imp 32750 89
= 1291 5
imp 32752 89
all 32753
imp 32754 89
imp 32751 32755
imp 32746 32756
= 23213 17
imp 32758 89
all 32759
imp 32760 89
= 23213 5
imp 32762 89
all 32763
imp 32764 89
imp 108 32765
imp 32761 32766
all 32767
spec 125 29960 3784
spec 32768 7863 32769
spec 32757 70 32770
+ 146 51
+ 32772 1
= 32773 30621
imp 32774 89
all 32775
imp 32776 89
= 432 32772
imp 32778 89
all 32779
imp 32780 89
+ 1289 51
= 1291 32782
imp 32783 89
all 32784
imp 32785 89
+ 32782 1
= 32787 5
imp 32788 89
all 32789
imp 32790 89
imp 32791 32755
imp 32786 32792
+ 148 51
spec 32768 32794 32769
spec 32793 7863 32795
= 29960 32794
= 431 1
imp 32798 32755
spec 110 29960 3784
spec 32799 32794 32800
= 1 32772
= 32772 1
spec 30810 51 30811
= 32772 18318
refl 32794
law 32806
subst 32805 148 1921 29407 32807
subst 32803 30173 29980 32804 32808
subst 32802 32794 29980 32809 32807
+ 22764 51
= 1 32811
= 32811 1
+ 22764 0
s 32814
= 32815 193
add0 1921
law 32817
refl 30179
law 32819
subst 32816 30178 1921 32818 32820
addS 1921 0
law 32822
subst 32813 30179 32572 32821 32823
refl 30173
law 32825
subst 32812 30173 32572 32824 32826
= 431 193
refl 29960
law 32829
subst 32828 148 1921 29407 32830
subst 32798 32572 30173 32827 32831
subst 32798 30173 29980 32804 32832
subst 32798 29980 32794 32810 32833
mp 32797 32801 32834
mp 32781 32796 32835
+ 146 17
+ 32837 1
= 32838 30621
imp 32839 89
all 32840
imp 32841 89
= 32773 32837
imp 32843 89
all 32844
imp 32845 89
+ 1289 112
= 32787 32847
imp 32848 89
all 32849
imp 32850 89
+ 32847 1
= 32852 5
imp 32853 89
all 32854
imp 32855 89
imp 32856 32791
imp 32851 32857
+ 21928 51
+ 32859 1
= 32860 17
imp 32861 89
all 32862
imp 32863 89
= 32860 5
imp 32865 89
all 32866
imp 32867 89
imp 108 32868
imp 32864 32869
all 32870
+ 148 5
spec 125 32794 3784
spec 32871 32872 32873
spec 32858 7863 32874
= 147 146
imp 32876 89
all 32877
imp 32878 89
= 16822 1289
imp 32880 89
all 32881
imp 32882 89
= 32787 22721
imp 32884 89
all 32885
imp 32886 89
imp 223 32887
imp 32883 32888
+ 21928 1
= 32890 21928
imp 32891 89
all 32892
imp 32893 89
+ 21928 17
+ 32895 1
+ 21928 5
= 32896 32897
imp 32898 89
all 32899
imp 32900 89
imp 108 32901
imp 32894 32902
all 32903
= 2690 112
imp 32905 89
all 32906
imp 32907 89
+ 2689 17
+ 32909 1
= 32910 135
imp 32911 89
all 32912
imp 32913 89
imp 108 32914
imp 32908 32915
all 32916
all 32917
spec 144 148 3784
spec 32918 148 32919
spec 32904 51 32920
spec 32889 5 32921
spec 92 148 3784
mp 32879 32922 32923
mp 301 32924 3784
mp 32846 32875 32925
= 32872 7863
= 32837 1
imp 32928 32856
spec 110 32872 3784
spec 32929 7863 32930
= 1 30621
subst 32932 7863 30939 31088 31086
+ 1921 5
spec 30810 5 30811
= 32837 42
refl 32872
law 32937
subst 32936 148 1921 29407 32938
subst 32928 32934 30939 32935 32939
subst 32928 30939 7863 32933 32940
mp 32927 32931 32941
mp 32842 32926 32942
mp 32777 32836 32943
mp 32742 32771 32944
= 32747 395
imp 32946 89
all 32947
imp 32948 89
imp 121 32949
imp 10000 32950
* 1001 17
+ 32952 1
= 32953 7085
imp 32954 89
all 32955
imp 32956 89
imp 108 32957
imp 3095 32958
all 32959
* 2940 17
+ 32961 1
= 32962 148
imp 32963 89
all 32964
imp 32965 89
imp 108 32966
imp 10009 32967
all 32968
all 32969
spec 157 231 3784
spec 32970 17 32971
spec 32960 5 32972
spec 32951 1 32973
mp 430 32974 3784
mp 108 32975 3784
mp 32738 32945 32976
intro 32977
intro 32978
intro 32979
gen 32980
gen 32981
gen 32982
gen 32983
mp 443 32733 32984
intro 32985
imp 32692 284
imp 1518 32987
imp 610 32988
imp 32706 400
imp 8769 32990
imp 2230 32991
all 32992
imp 9063 11351
imp 8813 32994
imp 274 32995
all 32996
all 32997
spec 419 112 3784
spec 32998 17 32999
spec 32993 5 33000
spec 32989 1 33001
mp 274 33002 10967
mp 291 33003 3784
mp 325 33004 3784
mp 257 33005 17168
intro 33006
dne 33007
mp 255 3784 33008
intro 33009
spec 3 1 3784
= 279 1
spec 49 5 3784
= 279 3361
refl 69
law 33015
subst 33014 17 0 3784 33016
subst 33012 3258 0 33013 33017
subst 17039 69 0 33018 17041
subst 17021 2 1 33011 33019
subst 17021 1 112 24815 33020
mp 255 3784 33021
intro 33022
mp 10928 33010 33023
intro 33024
dne 33025
intro 33026
intro 33027
gen 33028
gen 33029
gen 33030
gen 33031
mp 426 32986 33032
intro 33033
mp 274 24503 3784
= 687 127
imp 33036 89
imp 15411 33037
imp 33038 89
imp 4946 89
imp 1766 33040
imp 11294 24717
imp 24520 33042
spec 24544 1 24586
spec 33043 17 33044
mp 24511 33045 3784
mp 24678 33046 3784
mp 4946 3784 3784
intro 33048
intro 33049
mp 33041 33047 33050
intro 33051
dne 33052
subst 9107 5 17 33053 3784
intro 33054
mp 24678 33055 24734
mp 390 3784 33056
intro 33057
gen 33058
mp 24672 3784 33059
intro 33060
dne 33061
intro 33062
mp 24673 33063 24748
intro 33064
mp 15411 33065 24756
intro 33066
mp 610 24768 3784
mp 24676 33067 33068
intro 33069
mp 281 33070 24615
intro 33071
mp 278 33072 24623
intro 33073
mp 284 33074 3784
mp 33039 3784 33075
intro 33076
gen 33077
mp 286 33035 33078
intro 33079
dne 33080
intro 33081
intro 33082
intro 33083
gen 33084
gen 33085
gen 33086
gen 33087
mp 420 33034 33088
intro 33089
= 359 193
imp 33091 89
all 33092
spec 224 127 3784
imp 2325 223
imp 27681 33095
spec 10388 168 10389
spec 33096 127 33097
imp 97 229
spec 175 0 3784
spec 33099 17 33100
mp 10960 33101 10962
mp 18686 33098 33102
intro 24732
intro 33104
mp 389 3784 33105
intro 33106
dne 33107
mp 384 33103 33108
mp 2230 33094 33109
= 127 17
imp 401 89
imp 33111 33112
imp 33113 89
* 193 127
+ 33115 112
= 33116 750
imp 33117 89
imp 7936 33118
imp 33119 89
* 193 17
+ 33121 5
= 33122 750
imp 33123 89
imp 173 33124
imp 33125 89
imp 8925 7690
imp 16075 33127
spec 214 127 3784
spec 33128 17 33129
= 380 168
imp 33131 89
all 33132
imp 33133 89
+ 29625 17
= 33135 757
+ 58 127
= 33137 757
imp 33138 614
imp 33136 33139
imp 33134 33140
= 358 231
imp 33142 89
all 33143
imp 33144 89
+ 30775 112
= 33146 902
+ 31277 359
= 33148 902
imp 33149 204
imp 33147 33150
imp 33145 33151
all 33152
= 1589 357
imp 33154 89
all 33155
imp 33156 89
+ 7863 127
= 33158 935
= 800 935
imp 33160 204
imp 33159 33161
imp 33157 33162
all 33163
all 33164
= 366 1469
= 369 1469
imp 33167 204
imp 33166 33168
imp 364 33169
all 33170
all 33171
all 33172
all 33173
spec 378 750 3784
spec 33174 1 33175
spec 27385 5 33176
spec 33165 112 33177
spec 33153 17 33178
spec 33141 127 33179
mp 173 33180 3784
mp 33123 33181 3784
mp 33117 33182 3784
mp 32394 33130 33183
= 1589 168
imp 33185 89
all 33186
imp 33187 89
+ 27527 127
= 33189 757
+ 58 17
= 33191 757
imp 33192 8925
imp 33190 33193
imp 33188 33194
= 1477 231
imp 33196 89
all 33197
imp 33198 89
+ 30775 359
= 33200 902
+ 31277 112
= 33202 902
imp 33203 204
imp 33201 33204
imp 33199 33205
all 33206
= 3458 357
imp 33208 89
all 33209
imp 33210 89
+ 7863 750
= 33212 935
imp 33213 33161
imp 33211 33214
all 33215
all 33216
spec 27385 112 33176
spec 33217 5 33218
spec 33207 127 33219
spec 33195 17 33220
mp 7936 33221 3784
mp 33117 33222 3784
mp 33123 33223 3784
mp 16026 33184 33224
mp 33111 3784 33225
+ 33115 5
= 33116 33227
= 14058 42
imp 33229 33111
spec 27310 5 27311
spec 33230 33115 33231
= 33189 1
= 33135 33191
subst 3024 127 17 33225 16142
refl 33122
law 33236
subst 33234 17 127 33235 33237
= 1 33135
subst 33239 33122 750 3784 33237
subst 13399 33122 33227 33238 33240
subst 33233 750 33227 33241 3784
mp 33228 33232 33242
mp 401 33226 33243
intro 33244
intro 33245
mp 33123 3784 3784
intro 33247
intro 33248
mp 33125 3784 33249
intro 33250
dne 33251
mp 33123 33246 33252
intro 33253
mp 173 3784 3784
intro 33255
intro 33256
mp 33125 3784 33257
intro 33258
dne 33259
mp 173 33254 33260
intro 33261
+ 1209 17
= 33263 757
imp 33264 89
imp 10191 33265
imp 33266 89
subst 33267 359 193 3784 3784
mp 33126 33262 33268
intro 33269
mp 33117 3784 3784
intro 33271
intro 33272
mp 33119 3784 33273
intro 33274
dne 33275
mp 33117 33270 33276
intro 33277
mp 7936 3784 3784
intro 33279
intro 33280
mp 33119 3784 33281
intro 33282
dne 33283
mp 7936 33278 33284
intro 33285
+ 3669 127
= 33287 757
imp 33288 89
imp 10057 33289
imp 33290 89
subst 33291 359 193 3784 3784
mp 33120 33286 33292
mp 33114 3784 33293
intro 33294
gen 33295
mp 33093 33110 33296
intro 33297
dne 33298
intro 33299
intro 33300
gen 33301
gen 33302
gen 33303
gen 33304
gen 33305
gen 33306
mp 413 33090 33307
intro 33308
s 27314
+ 33310 1
= 33311 27314
imp 33312 89
all 33313
imp 33314 89
spec 181 366 3784
+ 27329 1
= 33317 27314
imp 33318 89
all 33319
imp 33320 89
= 33311 27329
imp 33322 89
all 33323
imp 33324 89
+ 24271 359
s 33326
+ 33327 1
+ 32952 127
= 33328 33329
imp 33330 89
all 33331
imp 33332 89
+ 33329 1
= 33334 5
imp 33335 89
all 33336
imp 33337 89
= 33328 5
imp 33339 89
all 33340
imp 33341 89
imp 33338 33342
imp 33333 33343
* 2940 127
+ 33345 750
s 33346
+ 33347 1
= 33348 17
imp 33349 89
all 33350
imp 33351 89
= 33348 5
imp 33353 89
all 33354
imp 33355 89
imp 108 33356
imp 33352 33357
all 33358
s 366
spec 125 33360 3784
spec 33359 369 33361
spec 33344 366 33362
+ 23926 360
+ 33364 1
= 33365 27329
imp 33366 89
all 33367
imp 33368 89
= 33311 33364
imp 33370 89
all 33371
imp 33372 89
+ 24271 1001
= 33328 33374
imp 33375 89
all 33376
imp 33377 89
+ 33374 1
= 33379 5
imp 33380 89
all 33381
imp 33382 89
imp 33383 33342
imp 33378 33384
+ 365 357
spec 33359 33386 33361
spec 33385 369 33387
+ 23926 357
+ 33389 1
= 33390 33364
imp 33391 89
all 33392
imp 33393 89
= 33311 33389
imp 33395 89
all 33396
imp 33397 89
+ 24271 360
= 33328 33399
imp 33400 89
all 33401
imp 33402 89
+ 33399 1
= 33404 5
imp 33405 89
all 33406
imp 33407 89
imp 33408 33342
imp 33403 33409
+ 365 231
spec 33359 33411 33361
spec 33410 33386 33412
= 33360 33411
= 33310 1
imp 33415 33342
spec 110 33360 3784
spec 33416 33411 33417
= 1 33389
addS 365 112
law 33420
refl 33411
law 33422
subst 33419 33411 33360 33421 33423
mp 33414 33418 33424
mp 33398 33413 33425
+ 23926 1
= 33427 23926
imp 33428 89
all 33429
imp 33430 89
+ 24271 1
= 33432 24271
imp 33433 89
all 33434
imp 33435 89
+ 24271 5
= 33404 33437
imp 33438 89
all 33439
imp 33440 89
imp 10057 33441
imp 33436 33442
+ 33345 1
= 33444 33345
imp 33445 89
all 33446
imp 33447 89
+ 33345 17
+ 33449 1
+ 33345 5
= 33450 33451
imp 33452 89
all 33453
imp 33454 89
imp 108 33455
imp 33448 33456
all 33457
+ 25636 1
= 33459 112
imp 33460 89
all 33461
imp 33462 89
+ 25636 17
+ 33464 1
= 33465 135
imp 33466 89
all 33467
imp 33468 89
imp 108 33469
imp 33463 33470
all 33471
all 33472
spec 144 365 3784
spec 33473 365 33474
spec 33458 231 33475
spec 33443 357 33476
spec 92 365 3784
mp 33431 33477 33478
mp 364 33479 3784
mp 33394 33426 33480
mp 33373 33388 33481
+ 1182 1
= 33483 27329
imp 33484 89
all 33485
imp 33486 89
= 33365 1182
imp 33488 89
all 33489
imp 33490 89
= 33379 32952
imp 33492 89
all 33493
imp 33494 89
= 32953 5
imp 33496 89
all 33497
imp 33498 89
imp 33499 33383
imp 33495 33500
+ 33345 2940
+ 33502 1
= 33503 17
imp 33504 89
all 33505
imp 33506 89
= 33503 5
imp 33508 89
all 33509
imp 33510 89
imp 108 33511
imp 33507 33512
all 33513
spec 125 33386 3784
spec 33514 368 33515
spec 33501 369 33516
* 360 168
+ 33518 1
= 33519 1182
imp 33520 89
all 33521
imp 33522 89
= 33365 33518
imp 33524 89
all 33525
imp 33526 89
* 1001 231
= 33379 33528
imp 33529 89
all 33530
imp 33531 89
+ 33528 1
= 33533 5
imp 33534 89
all 33535
imp 33536 89
imp 33537 33383
imp 33532 33538
* 357 6
spec 33514 33540 33515
spec 33539 368 33541
= 33386 33540
= 33364 1
imp 33544 33383
spec 110 33386 3784
spec 33545 33540 33546
= 1 33518
mulS 357 5
law 33549
refl 33540
law 33551
subst 33548 33540 33386 33550 33552
mp 33543 33547 33553
mp 33527 33542 33554
= 33533 1590
imp 33556 89
all 33557
imp 33558 89
imp 10191 33559
imp 24270 33560
= 3458 2940
imp 33562 89
all 33563
imp 33564 89
= 32962 2941
imp 33566 89
all 33567
imp 33568 89
imp 108 33569
imp 33565 33570
all 33571
* 1414 17
+ 33573 1
= 33574 148
imp 33575 89
all 33576
imp 33577 89
imp 108 33578
imp 10017 33579
all 33580
all 33581
spec 157 357 3784
spec 33582 357 33583
spec 33572 6 33584
spec 33561 1 33585
mp 15770 33586 24304
mp 186 33587 3784
mp 33523 33555 33588
mp 33491 33517 33589
= 369 369
spec 33485 17 3784
mp 33591 33592 27443
intro 33593
mp 33487 33590 33594
mp 33369 33482 33595
mp 33325 33363 33596
= 369 366
= 27329 1
imp 33599 33338
spec 110 369 3784
spec 33600 366 33601
= 1 27314
refl 366
law 33604
subst 33603 366 359 3784 33605
subst 33599 359 366 33606 3784
mp 33598 33602 33607
mp 33321 33597 33608
mp 33315 33316 33609
intro 33610
mp 186 33611 16964
intro 33612
dne 33613
intro 33614
intro 33615
intro 33616
gen 33617
gen 33618
gen 33619
gen 33620
gen 33621
gen 33622
mp 379 33309 33623
intro 33624
imp 1748 89
spec 209 5 29847
imp 560 552
spec 206 5 3784
spec 33628 1 33629
mp 200 33630 3784
mp 204 33627 33631
spec 32375 1 32376
subst 1748 1 5 3784 4111
mp 104 33633 33634
mp 108 3784 33635
intro 33636
mp 33626 33632 33637
intro 33638
gen 33639
gen 33640
mp 356 33625 33641
intro 33642
imp 13851 89
all 33644
imp 33645 89
imp 223 33646
spec 266 5 3784
spec 33647 1 33648
mp 223 33649 7029
imp 32662 89
imp 32692 89
all 33652
imp 33653 89
spec 33652 1 3784
imp 284 32692
imp 400 32706
all 33657
imp 11351 9063
all 33659
all 33660
spec 329 112 3784
spec 33661 17 33662
spec 33658 5 33663
spec 33656 1 33664
mp 258 33665 3784
mp 325 33655 33666
intro 33667
mp 33654 3784 33668
intro 33669
gen 33670
mp 260 3784 33671
intro 33672
dne 33673
mp 33651 3784 33674
intro 33675
gen 33676
mp 263 33650 33677
intro 33678
dne 33679
mp 351 3784 33680
intro 33681
= 5 5
imp 191 33683
+ 59 17
= 33685 17
imp 33686 89
all 33687
imp 33688 89
imp 33689 89
imp 186 33690
imp 33691 89
imp 223 33692
imp 33693 89
imp 33684 33694
imp 33695 89
spec 349 5 3784
intro 11045
mp 33684 3784 33698
mp 223 17749 3784
mp 2531 33700 7035
intro 33701
dne 33702
intro 33703
mp 33693 33699 33704
intro 33705
mp 33696 33697 33706
intro 33707
mp 351 3784 33708
intro 33709
mp 192 33682 33710
intro 33711
dne 33712
gen 33713
gen 33714
mp 353 33643 33715
intro 33716
spec 11092 17 11093
imp 186 223
imp 2091 33719
spec 10388 193 10389
spec 33720 17 33721
spec 33099 1 33100
mp 97 33723 7024
mp 229 33722 33724
mp 253 33725 17179
mp 274 33718 33726
mp 10955 33727 11019
intro 33728
dne 33729
intro 33730
mp 312 3784 33731
mp 253 3784 17179
spec 316 5 3784
mp 255 33734 17171
intro 33735
mp 318 33733 33736
intro 33737
intro 33738
mp 322 33732 33739
intro 33740
intro 33741
gen 33742
gen 33743
gen 33744
gen 33745
mp 330 33717 33746
intro 33747
imp 1081 89
all 33749
imp 33750 89
imp 11288 89
all 33752
imp 33753 89
spec 33752 5 3784
imp 284 1518
spec 11347 5 11356
spec 33756 1 33757
mp 258 33758 3784
mp 291 33755 33759
intro 33760
mp 33754 3784 33761
intro 33762
gen 33763
mp 260 3784 33764
intro 33765
dne 33766
mp 33751 3784 33767
intro 33768
gen 33769
mp 263 33650 33770
intro 33771
dne 33772
mp 308 3784 33773
intro 33774
+ 15339 1
= 33776 17
imp 33777 89
imp 336 33778
imp 33779 89
imp 33780 89
all 33781
imp 33782 89
imp 223 33783
imp 33784 89
imp 1902 33785
imp 33786 89
spec 306 0 3784
mp 33784 18500 33704
intro 33789
mp 33787 33788 33790
intro 33791
mp 308 3784 33792
intro 33793
mp 192 33775 33794
intro 33795
dne 33796
gen 33797
gen 33798
mp 310 33748 33799
intro 33800
mp 270 3784 33731
spec 285 1 3784
mp 258 33803 3784
intro 33804
intro 33805
mp 288 33802 33806
intro 33807
intro 33808
gen 33809
gen 33810
gen 33811
gen 33812
mp 296 33801 33813
intro 33814
imp 1077 89
all 33816
imp 33817 89
imp 15471 89
all 33819
imp 33820 89
+ 31277 5
= 33822 127
imp 33823 89
all 33824
imp 33825 89
imp 33826 89
imp 13797 33827
imp 33828 89
imp 33829 89
all 33830
spec 248 1 3784
spec 247 17 33832
+ 7863 1
= 33834 359
imp 33835 89
imp 29648 33836
imp 33837 89
imp 33838 89
all 33839
imp 33840 89
imp 33841 89
all 33842
imp 33843 89
+ 365 1
= 33845 750
imp 33846 89
imp 29730 33847
imp 33848 89
imp 33849 89
all 33850
imp 33851 89
imp 33852 89
all 33853
imp 33854 89
spec 33853 1 3784
imp 799 33824
imp 33857 89
spec 33839 5 3784
mp 33823 27487 3784
intro 33860
mp 33858 33859 33861
intro 33862
mp 33841 33856 33863
intro 33864
mp 33855 3784 33865
intro 33866
gen 33867
mp 33825 3784 33868
intro 33869
dne 33870
intro 33871
mp 33826 3784 3784
intro 33873
intro 33874
mp 33828 3784 33875
intro 33876
dne 33877
mp 33826 33872 33878
intro 33879
mp 13797 3784 3784
intro 33881
intro 33882
mp 33828 3784 33883
intro 33884
dne 33885
mp 13797 33880 33886
intro 33887
mp 33829 33888 3784
mp 33844 3784 33889
intro 33890
gen 33891
mp 33831 33833 33892
intro 33893
dne 33894
subst 33821 193 5 18401 33895
mp 33818 3784 33896
intro 33897
gen 33898
mp 196 31276 33899
intro 33900
dne 33901
intro 33902
gen 33903
gen 33904
mp 267 33815 33905
intro 33906
= 237 168
imp 33908 89
all 33909
imp 33910 89
imp 33911 89
imp 235 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
imp 247 33917
all 33918
= 33822 0
imp 33920 89
all 33921
imp 33922 89
imp 33923 89
imp 13797 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
ind 247
+ 58 0
= 33931 0
imp 33932 89
all 33933
imp 33934 89
imp 33935 89
imp 229 33936
imp 33937 89
spec 33927 0 3784
* 193 0
+ 33940 0
= 33941 0
spec 33933 0 3784
* 6 0
+ 33944 0
= 33945 1
mul0 193
law 33947
add0 33940
law 33949
subst 33946 33940 0 33948 33950
mp 33942 33943 33951
intro 33952
mp 33935 32189 33953
intro 33954
mp 33938 33939 33955
intro 33956
mp 33929 33930 33957
+ 368 5
= 33959 231
imp 33960 89
all 33961
imp 33962 89
imp 33963 89
imp 29648 33964
imp 33965 89
imp 33966 89
all 33967
imp 33968 89
mp 241 3784 3784
intro 33970
intro 33971
mp 243 3784 33972
intro 33973
dne 33974
+ 27316 5
= 33976 357
imp 33977 89
all 33978
imp 33979 89
imp 33980 89
imp 29730 33981
imp 33982 89
imp 33983 89
all 33984
imp 33985 89
= 6 231
imp 33987 89
= 25189 357
imp 33989 89
all 33990
imp 33991 89
+ 368 168
= 33993 231
imp 33994 89
all 33995
imp 33996 89
imp 33997 89
imp 33992 33998
imp 33999 89
spec 33984 6 3784
imp 9457 89
= 2097 5
imp 34003 89
all 34004
imp 34005 89
imp 34002 34006
imp 10191 34007
spec 210 6 3784
spec 34008 231 34009
mp 26474 34010 3784
mp 33988 34011 3784
mp 33992 3784 34012
+ 236 6
= 34014 168
spec 33995 1 3784
+ 365 168
= 34017 1
s 237
s 27304
= 34020 193
refl 34019
law 34022
subst 34021 237 17 3784 34023
addS 236 5
law 34025
subst 34018 34019 168 34024 34026
mp 34015 34016 34027
intro 34028
mp 33997 34013 34029
intro 34030
mp 34000 34001 34031
intro 34032
mp 33986 3784 34033
intro 34034
+ 368 0
= 34036 231
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
imp 27681 34041
imp 34042 89
spec 33984 0 3784
spec 229 112 3784
mp 27681 3784 34045
* 231 193
+ 34047 0
= 34048 168
spec 34038 193 3784
+ 33540 0
= 34051 1
+ 236 231
= 33386 1
+ 64 1
+ 64 168
= 34055 34056
= 1 357
refl 6
law 34059
subst 32246 6 231 3784 34060
subst 34058 231 6 34061 17049
+ 58 6
refl 34063
law 34064
subst 34057 6 231 34062 34065
subst 34054 34014 168 34027 34066
mulS 231 1
law 34068
add0 34047
law 34070
subst 34052 34047 34053 34069 34071
subst 34052 34053 168 34067 34072
mp 34049 34050 34073
intro 34074
mp 34040 34046 34075
intro 34076
mp 34043 34044 34077
intro 34078
mp 33986 3784 34079
intro 34080
mp 33988 34035 34081
intro 34082
dne 34083
mp 33986 3784 34084
intro 34085
gen 34086
mp 240 33975 34087
intro 34088
dne 34089
intro 34090
mp 243 3784 27471
intro 34092
dne 34093
mp 235 34091 34094
mp 33969 3784 34095
intro 34096
gen 34097
mp 246 3784 34098
intro 34099
dne 34100
intro 34101
gen 34102
mp 33919 33958 34103
gen 34104
mp 249 33907 34105
intro 34106
gen 33724
mp 230 34107 34108
intro 34109
mp 192 18343 33702
intro 34111
gen 34112
mp 225 34110 34113
intro 34114
+ 9462 1
= 34116 9458
imp 34117 89
all 34118
imp 34119 89
= 23429 18
imp 34121 89
all 34122
imp 34123 89
imp 34124 16592
all 34125
spec 166 5 3784
spec 34126 1 34127
spec 164 51 34128
= 169 9458
imp 34130 89
all 34131
imp 34132 89
= 34116 168
imp 34134 89
all 34135
imp 34136 89
+ 14057 1
= 34138 231
imp 34139 89
all 34140
imp 34141 89
= 34138 5
imp 34143 89
all 34144
imp 34145 89
imp 10191 34146
imp 34142 34147
+ 14062 1
= 34149 17
imp 34150 89
all 34151
imp 34152 89
= 34149 5
imp 34154 89
all 34155
imp 34156 89
imp 108 34157
imp 34153 34158
all 34159
spec 125 9458 3784
spec 34160 6 34161
spec 34148 18318 34162
= 9458 6
imp 9464 34146
spec 110 9458 3784
spec 34165 6 34166
subst 32246 6 9403 9481 34060
subst 9464 9403 6 34168 9461
mp 34164 34167 34169
mp 34137 34163 34170
= 7 9458
imp 34172 89
all 34173
imp 34174 89
imp 186 10191
imp 33134 34176
spec 10200 193 10201
spec 34177 18318 34178
mp 173 34179 3784
= 193 18318
spec 19339 18318 19340
subst 19346 18318 219 19345 19359
subst 19338 219 18318 34183 19368
mp 34181 34182 34184
mp 34175 34180 34185
mp 34133 34171 34186
mp 34120 34129 34187
intro 34188
gen 34189
gen 34190
mp 218 34115 34191
intro 34192
spec 10200 1 10201
spec 13819 5 34194
spec 25466 1 25467
mp 108 34196 3784
mp 187 34197 3784
mp 186 34195 34198
mp 204 34199 3784
mp 26511 26512 34200
intro 34201
dne 34202
intro 34203
intro 34204
gen 34205
gen 34206
mp 215 34193 34207
intro 34208
spec 428 1 3784
+ 357 5
= 34211 1
= 1 133
refl 135
law 34214
subst 34213 135 17 3784 34215
subst 311 17 135 34216 4693
= 34211 128
+ 51 17134
+ 112 193
+ 127 6
= 1 34221
= 34221 1
+ 127 9403
= 34224 1
+ 51 17097
= 34226 219
spec 14059 1 14060
refl 23409
law 34229
subst 34227 113 17134 34228 34230
+ 127 219
+ 51 128
= 34232 34233
spec 28519 51 28520
spec 34234 1 34235
subst 34225 23409 34219 34231 34236
= 34221 128
refl 34220
law 34239
subst 34238 193 219 19368 34240
subst 34223 23408 34219 34237 34241
subst 34222 34220 34219 34242 34240
+ 14054 1
+ 23406 5
= 34245 1
+ 23406 1
= 34247 34233
spec 9407 112 9408
spec 34248 1 34249
subst 34246 23409 34219 34231 34250
= 34211 13
refl 380
law 34253
subst 34252 231 14054 14089 34254
subst 34212 34244 34219 34251 34255
subst 34212 34219 34220 34243 34256
subst 34218 193 5 18401 34257
subst 34212 135 17 34217 34258
mp 2318 34210 34259
intro 34260
mp 430 3784 34261
intro 34262
gen 34263
mp 196 18344 34264
intro 34265
dne 34266
mp 2321 3784 34267
intro 34268
= 112 113
subst 34270 0 1 7035 23151
subst 1766 25 5 3784 34271
mp 37 3784 34272
intro 34273
dne 34274
mp 2321 3784 34275
intro 34276
mp 192 34269 34277
intro 34278
dne 34279
mp 2321 3784 34280
intro 34281
gen 34282
mp 107 3784 34283
intro 34284
dne 34285
intro 34286
intro 34287
gen 34288
gen 34289
mp 211 34209 34290
intro 34291
= 8 168
imp 34293 89
all 34294
imp 34295 89
imp 1997 34296
all 34297
imp 206 34298
all 34299
imp 97 89
imp 34301 2138
all 34302
ind 206
mp 97 3784 7024
intro 34305
dne 34306
intro 34307
gen 34308
mp 34303 34304 34309
= 25 231
imp 34311 89
all 34312
imp 34313 89
spec 175 1 3784
spec 174 17 34315
imp 18428 614
spec 34317 1 3784
imp 848 7936
spec 175 17 3784
spec 34319 1 34320
mp 121 34321 3784
subst 2325 193 5 18401 34322
mp 2321 3784 34323
intro 34324
mp 560 34318 34325
mp 552 34316 34326
subst 18692 193 5 18401 34327
mp 34314 3784 34328
intro 34329
gen 34330
mp 196 18344 34331
intro 34332
dne 34333
mp 34296 3784 34334
intro 34335
spec 97 6 3784
subst 2095 0 1 7035 34337
mp 34296 3784 34338
intro 34339
mp 192 34336 34340
intro 34341
dne 34342
intro 34343
gen 34344
intro 34345
gen 34346
mp 34300 34310 34347
mp 207 34292 34348
intro 34349
= 193 0
imp 34351 89
= 6 193
imp 34353 89
all 34354
imp 34355 89
imp 34352 34356
imp 198 34357
all 34358
imp 1900 89
= 0 193
imp 34361 89
all 34362
imp 34363 89
imp 34360 34364
ind 198
mp 1900 3784 4092
intro 34367
dne 34368
intro 34369
mp 34365 34366 34370
= 193 193
spec 34354 1 3784
refl 193
law 34374
mp 34372 34373 34375
intro 34376
intro 34377
intro 34378
gen 34379
mp 34359 34371 34380
mp 199 34350 34381
intro 34382
mp 186 34195 3784
spec 110 1 3784
spec 109 5 34385
subst 331 5 1 3784 11045
mp 1748 34386 34387
mp 204 34384 34388
mp 26511 26512 34389
intro 34390
intro 34391
gen 34392
gen 34393
mp 190 34383 34394
intro 34395
nz 1
law 34397
+ 5 193
= 34399 9465
+ 1 6
= 34401 9833
imp 34402 2086
= 22454 13
= 168 5
imp 34404 34405
all 34406
spec 46 193 3784
spec 34407 0 34408
spec 34403 5 34409
+ 17 6
= 34411 1
= 1 9467
refl 9465
law 34414
subst 34413 9465 5 9471 34415
subst 30543 5 9465 34416 3784
+ 17 9403
= 34418 1
+ 17 219
= 34420 30552
spec 28363 51 28364
spec 34421 1 34422
subst 34419 9405 30540 30550 34423
= 34411 25
refl 34399
law 34426
subst 34425 193 219 19368 34427
subst 34412 29506 30540 34424 34428
subst 34412 30540 7 30562 34429
subst 34412 7 9465 34417 34430
mp 34400 34410 34431
mp 34351 34398 34432
mp 89 3784 34433
intro 34434
gen 34435
mp 179 3784 34436
intro 34437
dne 34438
intro 34439
gen 34440
mp 182 34396 34441
intro 34442
spec 33132 1 3784
= 17237 193
= 1 135
refl 25
law 34447
subst 34446 25 5 3784 34448
subst 331 5 25 34449 11045
= 17237 1
+ 51 42
s 25
= 1 17238
= 17238 1
+ 42 51
+ 5 112
+ 34457 51
= 34458 1
+ 1 9442
spec 29507 17 29509
+ 1 9462
+ 5 14057
= 34463 8
refl 34462
law 34465
subst 34464 9462 9442 23383 34466
+ 34457 1
= 34468 28361
spec 22 17 28089
spec 34469 51 34470
subst 34459 34462 34460 34467 34471
subst 34459 34460 34452 34461 34472
s 42
= 1 34458
+ 42 0
s 34476
+ 34457 0
s 34478
= 34479 193
add0 42
law 34481
refl 34477
law 34483
subst 34480 34476 42 34482 34484
addS 42 0
law 34486
subst 34459 34477 34474 34485 34487
refl 34456
law 34489
subst 34475 34456 34474 34488 34490
= 17238 193
spec 17135 1 17136
refl 34453
law 34494
subst 34492 25 42 34493 34495
subst 34455 34474 34456 34491 34496
subst 34455 34456 34452 34473 34497
subst 34454 34453 34452 34498 34495
+ 14054 5
= 34500 1
+ 51 135
= 34502 219
refl 30552
law 34504
subst 34503 25 42 34493 34505
= 34244 23409
spec 9407 17 9408
spec 34507 1 34508
subst 34501 30552 34452 34506 34509
= 17237 13
refl 169
law 34512
subst 34511 168 9442 23396 34513
subst 34451 30551 34452 34510 34514
subst 34451 34452 34453 34499 34515
subst 34445 25 5 34450 34516
mp 170 34444 34517
intro 34518
mp 33134 3784 34519
intro 34520
gen 34521
mp 107 3784 34522
intro 34523
dne 34524
intro 34525
gen 34526
gen 34527
mp 176 34443 34528
intro 34529
spec 130 1 3784
+ 113 5
= 34532 18
= 23429 113
= 17097 112
imp 34534 34535
= 26004 8
= 26003 5
imp 34537 34538
all 34539
spec 40 113 3784
spec 34540 17 34541
spec 34536 5 34542
+ 17097 17
= 34544 1
+ 1 34457
+ 133 5
= 1 34547
= 34547 1
+ 23353 5
= 34550 1
+ 5 17134
spec 32 112 28379
+ 17 17097
= 34554 25
refl 28361
law 34556
subst 34555 113 17134 34228 34557
+ 23353 1
+ 17 128
= 34559 34560
spec 28053 112 28054
spec 34561 1 34562
subst 34551 28361 34552 34558 34563
subst 34551 34552 34546 34553 34564
= 34547 13
spec 14059 5 14060
refl 159
law 34568
subst 34566 135 34457 34567 34569
subst 34549 34468 34546 34565 34570
subst 34548 159 34546 34571 34569
+ 17134 5
+ 5 127
+ 34574 17
= 34575 1
+ 1 135
+ 5 133
= 34578 8
refl 34577
law 34580
subst 34579 135 34457 34567 34581
+ 34574 1
= 34583 23412
spec 22 112 28089
spec 34584 5 34585
subst 34576 34577 34546 34582 34586
= 34544 42
refl 34532
law 34589
subst 34588 113 17134 34228 34590
subst 34545 34573 34546 34587 34591
subst 34545 34546 159 34572 34592
subst 34545 159 18 3784 34593
mp 34533 34543 34594
mp 114 34531 34595
intro 34596
mp 132 3784 34597
intro 34598
gen 34599
mp 162 3784 34600
intro 34601
dne 34602
intro 34603
gen 34604
gen 34605
gen 34606
mp 167 34530 34607
intro 34608
= 16822 146
imp 34610 89
all 34611
imp 34612 89
= 32890 1289
imp 34614 89
all 34615
imp 34616 89
+ 1921 9741
+ 1289 34618
= 34619 146
spec 34615 34618 3784
+ 22764 64
+ 21928 34622
= 34623 1209
= 1 27947
refl 717
law 34626
subst 34625 717 127 3784 34627
subst 3024 127 717 34628 16142
* 27947 5
+ 22764 34630
+ 21928 34631
* 27947 1
= 34632 34633
= 1 17097
refl 113
law 34636
subst 34635 113 17 3784 34637
subst 311 17 113 34638 4693
= 34632 1
+ 1921 1009
+ 3669 34641
+ 64 34642
* 717 113
* 27947 17097
= 1 34645
= 34645 1
+ 5 359
* 34648 17134
+ 17 750
* 34650 34574
= 34651 1
+ 64 1921
+ 3669 1009
+ 34653 34654
+ 2139 22764
+ 1088 24924
+ 34656 34657
= 34658 1
+ 1921 34654
+ 64 34660
+ 22764 34657
+ 2139 34662
= 34663 17032
+ 22764 17428
+ 1088 22833
= 34665 34666
spec 30968 3669 30969
spec 34667 1009 34668
refl 34661
law 34670
subst 34664 34660 34642 34669 34671
+ 34656 1
+ 2139 22833
= 34673 34674
spec 28856 1921 28857
spec 34675 34654 34676
subst 34659 34661 34643 34672 34677
* 5 17134
* 359 17134
+ 34679 34680
* 17 34574
* 750 34574
+ 34682 34683
= 34684 1
+ 34653 34680
+ 34656 34683
= 34687 34673
= 34683 1
+ 9749 1289
+ 9127 21928
= 34691 1
+ 3669 1289
+ 1088 21928
= 34694 17428
spec 22457 112 22458
refl 34693
law 34697
subst 34695 1289 1009 34696 34698
+ 1 21928
= 34691 34700
refl 34690
law 34702
subst 34701 9749 3669 22459 34703
subst 34692 34693 34654 34699 34704
spec 9768 112 22828
subst 34689 34690 34654 34705 34706
refl 34686
law 34708
subst 34688 34680 34654 34707 34709
+ 1 34683
= 34684 34711
= 34682 1
+ 59 1921
+ 69 22764
= 34715 22765
refl 34714
law 34717
subst 34716 59 64 30049 34718
spec 28155 1 28156
spec 72 112 34720
subst 34713 34714 34653 34719 34721
refl 34681
law 34723
subst 34712 34679 34653 34722 34724
subst 34685 34686 34655 34710 34725
* 34650 1
+ 70 9766
= 34727 34728
* 135 1
+ 313 59
= 34730 34731
all 34732
spec 80 5 3784
spec 34733 359 34734
spec 34729 17134 34735
subst 34652 34681 34655 34726 34736
subst 34652 34655 34643 34678 34737
* 34648 113
* 34650 17097
= 34740 34727
refl 34739
law 34742
subst 34741 113 17134 34228 34743
* 1 17097
= 34645 34745
spec 22624 5 22625
refl 34644
law 34748
subst 34746 717 34648 34747 34749
subst 34647 34739 34649 34744 34750
subst 34647 34649 34643 34738 34751
subst 34646 34644 34643 34752 34749
+ 3669 1921
+ 64 34754
+ 1009 34755
+ 1088 22764
+ 2139 34757
+ 24924 34758
= 34759 1
+ 1009 34754
+ 64 34761
+ 24924 34757
+ 2139 34763
= 34764 17032
= 34763 1
+ 1009 1921
+ 3669 34767
+ 24924 22764
+ 1088 34769
= 34770 17428
+ 24924 1
+ 1 24924
= 34772 34773
spec 15 1009 3784
spec 34774 1921 34775
refl 34768
law 34777
subst 34771 34767 34641 34776 34778
+ 24924 17428
+ 1088 34772
= 34780 34781
+ 24951 8
+ 24951 1
+ 5 34784
= 34783 34785
all 34786
spec 34 1009 3784
spec 34787 3669 34788
spec 34782 1921 34789
subst 34766 34768 34642 34779 34790
refl 34762
law 34792
subst 34765 34761 34642 34791 34793
+ 24924 17032
+ 2139 34772
= 34795 34796
spec 34787 64 34788
spec 34797 34754 34798
subst 34760 34762 34643 34794 34799
* 717 1
+ 1921 34801
+ 1009 34802
+ 24924 34631
= 34804 34772
= 34631 1
+ 64 3669
+ 1921 34807
+ 2139 1088
+ 22764 34809
= 34810 1
+ 1921 3669
+ 64 34812
+ 22764 1088
+ 2139 34814
= 34815 17032
spec 30810 3669 30811
refl 34813
law 34818
subst 34816 34812 34754 34817 34819
+ 22764 17032
= 34821 34674
spec 30968 64 30969
spec 34822 3669 34823
subst 34811 34813 34755 34820 34824
= 34631 22833
= 34630 1
* 34648 1
* 34650 5
= 34829 1
+ 59 9749
+ 69 9127
= 34832 1
+ 64 9749
+ 2139 9127
= 34835 17032
refl 34834
law 34837
subst 34836 9749 3669 22459 34838
= 34832 22637
refl 34831
law 34841
subst 34840 59 64 30049 34842
subst 34833 34834 34807 34839 34843
spec 34729 1 34735
subst 34830 34831 34807 34844 34845
= 34630 64
refl 34801
law 34848
subst 34847 717 34648 34747 34849
subst 34827 34828 34807 34846 34850
refl 34802
law 34852
subst 34826 34801 34807 34851 34853
subst 34806 34808 34755 34825 34854
refl 34803
law 34856
subst 34805 34802 34755 34855 34857
+ 1 34631
= 34632 34859
+ 1289 34802
refl 34861
law 34862
subst 34860 1289 1009 34696 34863
subst 34640 34803 34756 34858 34864
subst 34640 34756 34643 34800 34865
subst 34640 34643 34644 34753 34866
subst 34634 113 17 34639 34867
subst 34624 717 127 34629 34868
mp 34620 34621 34869
intro 34870
mp 34617 3784 34871
intro 34872
gen 34873
mp 116 3784 34874
intro 34875
dne 34876
mp 34613 3784 34877
intro 34878
gen 34879
mp 131 3784 34880
intro 34881
dne 34882
intro 34883
intro 34884
gen 34885
gen 34886
gen 34887
gen 34888
mp 158 34609 34889
intro 34890
+ 17206 1
= 34892 133
imp 34893 89
all 34894
imp 34895 89
+ 1292 1
= 34897 17206
imp 34898 89
all 34899
imp 34900 89
+ 17206 8
= 34902 133
spec 34899 8 3784
+ 1292 18
= 34905 17134
+ 27947 1
= 34905 34907
= 34905 1
+ 5 23403
+ 1 34910
+ 717 113
+ 27947 17097
= 1 34913
= 34913 1
+ 34648 17134
+ 34650 34574
= 34917 1
+ 1 23403
+ 5 34919
spec 32 23403 28379
+ 359 17134
+ 5 34922
+ 750 34574
+ 17 34924
= 34925 25
= 34924 1
+ 1 17206
+ 5 1292
= 34929 8
spec 22624 112 22625
refl 34928
law 34932
subst 34930 17206 23403 34931 34933
+ 757 8
+ 5 8903
= 34935 34936
all 34937
spec 34 359 3784
spec 34938 1 34939
spec 23375 112 34940
subst 34927 34928 34919 34934 34941
refl 34923
law 34943
subst 34926 34922 34919 34942 34944
+ 34650 1
+ 17 8898
= 34946 34947
spec 28053 359 28054
spec 34948 17134 34949
subst 34918 34923 34920 34945 34950
subst 34918 34920 34911 34921 34951
+ 34648 113
+ 34650 17097
= 34954 34946
refl 34953
law 34956
subst 34955 113 17134 34228 34957
+ 1 17097
= 34913 34959
refl 34912
law 34961
subst 34960 717 34648 34747 34962
subst 34915 34953 34916 34958 34963
subst 34915 34916 34911 34952 34964
subst 34914 34912 34911 34965 34962
+ 23403 13
+ 127 750
+ 34968 28098
= 34969 1
+ 1 34648
+ 112 34971
+ 5 34650
+ 127 34973
= 34974 1
+ 112 34648
+ 1 34976
+ 127 34650
+ 5 34978
= 34979 8
+ 127 25
= 34981 34560
spec 28519 5 28520
spec 34982 359 34983
refl 34977
law 34985
subst 34980 34976 34910 34984 34986
spec 23413 34648 28527
subst 34975 34977 34911 34987 34988
+ 359 13
+ 112 34990
+ 750 28098
+ 127 34992
= 34993 128
= 34992 1
+ 1 717
+ 5 27947
= 34997 8
refl 34996
law 34999
subst 34998 717 34648 34747 35000
spec 23375 5 34940
subst 34995 34996 34971 35001 35002
refl 34991
law 35004
subst 34994 34990 34971 35003 35005
+ 34968 1
+ 127 8898
= 35007 35008
+ 717 1
= 35010 28516
all 35011
spec 23 112 3784
spec 35012 359 35013
spec 35009 13 35014
subst 34970 34991 34972 35006 35015
subst 34970 34972 34911 34989 35016
+ 23403 8
+ 34968 18
= 35019 35007
refl 35018
law 35021
subst 35020 8 13 28322 35022
+ 1 18
= 34905 35024
refl 34902
law 35026
subst 35025 17206 23403 34931 35027
subst 34909 35018 34967 35023 35028
subst 34909 34967 34911 35017 35029
subst 34909 34911 34912 34966 35030
subst 34908 113 17 34639 35031
subst 34906 717 127 34629 35032
mp 34903 34904 35033
intro 35034
mp 34901 3784 35035
intro 35036
gen 35037
mp 116 3784 35038
intro 35039
dne 35040
mp 34896 3784 35041
intro 35042
gen 35043
mp 131 3784 35044
intro 35045
dne 35046
intro 35047
intro 35048
gen 35049
gen 35050
gen 35051
gen 35052
mp 145 34891 35053
intro 35054
= 23411 17
spec 32392 8 3784
+ 359 18
= 35058 1
= 35058 13
= 1 26003
subst 35061 17097 112 3784 26125
subst 4391 112 17097 35062 9846
+ 1 34574
+ 26003 5
= 1 35065
= 35065 1
+ 26289 5
= 35068 1
+ 5 14058
spec 32 127 28379
+ 17 717
= 35072 25
spec 23364 1 23365
refl 23412
law 35075
subst 35073 128 14058 35074 35076
+ 26289 1
+ 17 2244
= 35078 35079
spec 28053 127 28054
spec 35080 1 35081
subst 35069 23412 35070 35077 35082
subst 35069 35070 35064 35071 35083
= 35065 13
spec 23364 5 23365
refl 23429
law 35087
subst 35085 17097 34574 35086 35088
subst 35067 34583 35064 35084 35089
subst 35066 23429 35064 35090 35088
+ 127 13
+ 359 28098
= 35093 1
+ 5 26003
= 35095 8
refl 34959
law 35097
subst 35096 17097 34574 35086 35098
spec 23376 1 23377
spec 28518 5 35100
subst 35094 34959 35064 35099 35101
= 35058 2244
refl 23411
law 35104
subst 35103 8 13 28322 35105
subst 35059 35092 35064 35102 35106
subst 35059 35064 23429 35091 35107
subst 35060 17097 112 35063 35108
subst 35059 113 17 34639 35109
mp 35056 35057 35110
intro 35111
mp 32394 3784 35112
intro 35113
gen 35114
mp 116 3784 35115
intro 35116
dne 35117
mp 16592 3784 35118
intro 35119
gen 35120
mp 116 3784 35121
intro 35122
dne 35123
intro 35124
intro 35125
gen 35126
gen 35127
gen 35128
mp 126 35055 35129
intro 35130
= 9465 1
spec 106 0 3784
= 9467 1
subst 35134 5 1 3784 9471
mp 35132 35133 35135
intro 35136
intro 35137
gen 35138
gen 35139
mp 111 35131 35140
intro 35141
= 18318 193
spec 100 51 3784
= 1 6
subst 35145 193 219 19368 34375
subst 19347 219 193 35146 19345
mp 35143 35144 35147
intro 35148
gen 35149
mp 103 35142 35150
intro 35151
spec 95 1 3784
mp 3 35153 33011
intro 35154
gen 35155
mp 98 35152 35156
intro 35157
= 9833 1
spec 90 0 3784
mp 35159 35160 19351
intro 35161
gen 35162
mp 93 35158 35163
intro 35164
* 69 193
* 5 193
* 17 35167
= 35166 35168
imp 84 35169
all 35170
* 59 0
* 5 18324
= 35172 35173
ind 84
* 69 0
= 35176 1
= 10864 70
= 1 15339
mul0 1
law 35180
refl 18324
law 35182
subst 35179 18324 0 35181 35183
refl 15339
law 35185
subst 35178 0 18324 35184 35186
= 1 10864
subst 35188 15339 0 15354 35186
subst 2531 15339 35173 35187 35189
mul0 59
law 35191
subst 35177 0 35173 35190 35192
mp 35174 35175 35193
* 279 6
= 35195 1
+ 82 69
* 279 5
+ 35198 279
= 35199 1
+ 83 69
+ 31216 279
= 35202 1
+ 59 5
* 17 35204
+ 69 17
* 112 35206
= 35207 313
= 1 2363
mulS 5 1
law 35210
refl 35167
law 35212
subst 35209 35167 35204 35211 35213
refl 35205
law 35215
subst 35208 35204 35167 35214 35216
= 1 35207
* 112 254
+ 31216 313
= 35219 35220
spec 15680 59 15681
spec 35221 5 35222
subst 35218 35205 35201 35223 35216
subst 35203 35205 35168 35217 35224
= 35199 17145
refl 35197
law 35227
subst 35226 82 83 3784 35228
subst 35200 35201 35168 35225 35229
mulS 69 1
law 35231
subst 35196 35197 35168 35230 35232
intro 35233
gen 35234
mp 35171 35194 35235
gen 35236
gen 35237
mp 87 35165 35238
intro 35239
* 17104 5
= 35241 1
* 1 18
* 5 17104
= 35244 1
+ 3361 64
+ 1921 2139
= 35247 1
+ 70 64
+ 148 2139
= 35250 1070
spec 66 1 3784
spec 65 5 35252
refl 35249
law 35254
subst 35251 64 59 35253 35255
= 35247 17022
spec 65 17 35252
refl 35246
law 35259
subst 35257 3361 70 35258 35260
subst 35248 35249 77 35256 35261
* 5 113
+ 1921 59
= 35263 35264
spec 73 17 9800
spec 35265 5 35266
subst 35245 35246 77 35262 35267
* 17104 1
* 1 17104
= 35269 35270
spec 66 18 3784
spec 35271 1 35272
subst 35242 35243 77 35268 35273
gen 35274
gen 35275
gen 35276
mp 81 35240 35277
intro 35278
* 17 34399
* 17 193
+ 69 35281
= 35280 35282
imp 72 35283
all 35284
* 5 9833
+ 59 15339
= 35286 35287
ind 72
* 17 9465
= 35290 1
= 69 1
+ 59 0
+ 69 0
= 35294 254
refl 35293
law 35296
subst 35295 0 15339 35189 35297
= 1 35294
add0 59
law 35300
subst 35299 35293 59 35301 35297
subst 35292 35293 35287 35298 35302
= 35290 70
refl 35286
law 35305
subst 35304 9833 1 19351 35306
subst 35291 59 35287 35303 35307
mp 35288 35289 35308
* 112 34411
= 35310 1
* 17 9
s 18
* 112 35313
= 35314 1
+ 68 17
* 112 18
+ 35317 112
= 35318 1
+ 71 17
+ 279 148
+ 35321 112
= 35322 1
+ 70 17
+ 69 35324
+ 148 112
+ 279 35326
= 35327 280
* 112 6
= 1 35329
mulS 17 1
law 35331
refl 35281
law 35333
subst 35330 35281 35324 35332 35334
refl 35325
law 35336
subst 35328 35324 35281 35335 35337
+ 35321 1
+ 279 1070
= 35339 35340
+ 24507 1
+ 385 8
= 35342 35343
all 35344
spec 23 69 3784
spec 35345 70 35346
spec 35341 17 35347
subst 35323 35325 35282 35338 35348
= 35318 17134
refl 35316
law 35351
subst 35350 68 71 3784 35352
subst 35319 35320 35282 35349 35353
mulS 17 8
law 35355
subst 35315 35316 35282 35354 35356
= 35310 313
addS 5 1
law 35359
refl 35280
law 35361
subst 35358 34399 9 35360 35362
subst 35311 35312 35282 35357 35363
intro 35364
gen 35365
mp 35285 35309 35366
gen 35367
gen 35368
mp 75 35279 35369
intro 35370
= 35167 32065
imp 65 35372
all 35373
= 18324 48
ind 65
= 15339 1
spec 49 1 3784
refl 48
law 35379
subst 3259 48 0 35378 35380
subst 35377 0 48 35381 35181
mp 35375 35376 35382
= 2363 1
= 35206 1
+ 64 5
* 6 17
= 1 35387
spec 62 1 3784
spec 61 5 35389
refl 32065
law 35391
subst 35388 32065 35386 35390 35392
= 35206 42
refl 35204
law 35395
subst 35394 59 64 3784 35396
subst 35385 35386 32065 35393 35397
subst 35384 35204 32065 35398 35211
intro 35399
gen 35400
mp 35374 35383 35401
gen 35402
mp 67 35371 35403
intro 35404
* 6 193
+ 35167 193
= 35406 35407
imp 61 35408
all 35409
+ 18324 0
= 33940 35411
ind 61
= 33944 1
= 1 15340
add0 18324
law 35416
refl 35411
law 35418
subst 35415 35411 18324 35417 35419
subst 2531 18324 35411 35420 35184
subst 35414 0 35411 35421 33948
mp 35412 35413 35422
* 168 6
= 35424 1
+ 30775 168
= 35426 1
+ 60 6
+ 69 5
+ 35429 168
= 35430 1
+ 60 5
s 35432
+ 35429 17
s 35434
= 35435 1
+ 35204 1
s 35437
+ 35206 5
s 35439
= 35440 1
+ 35204 193
+ 35206 6
= 35443 34401
refl 35442
law 35445
subst 35444 35204 35167 35214 35446
= 1 35443
addS 35204 1
law 35449
subst 35448 35442 35438 35450 35446
subst 35441 35442 35407 35447 35451
= 35435 193
+ 35429 1
+ 254 5
= 35454 35455
+ 687 1
+ 280 5
= 35457 35458
all 35459
spec 29 59 3784
spec 35460 1 35461
spec 35456 5 35462
refl 35433
law 35464
subst 35453 35432 35437 35463 35465
subst 35436 35438 35407 35452 35466
addS 60 5
law 35468
subst 35431 35433 35407 35467 35469
= 35426 22454
subst 35471 58 60 3784 34065
subst 35427 35428 35407 35470 35472
mulS 6 1
law 35474
subst 35425 34063 35407 35473 35475
intro 35476
gen 35477
mp 35410 35423 35478
gen 35479
mp 63 35405 35480
intro 35481
* 51 193
= 35483 193
imp 56 35484
all 35485
* 51 0
= 35487 0
ind 56
mul0 51
law 35490
mp 35488 35489 35491
* 51 6
= 35493 1
+ 55 51
+ 452 51
= 35496 1
+ 55 0
s 35498
+ 452 0
s 35500
= 35501 1
subst 19361 55 1 3784 19363
= 35501 193
add0 55
law 35505
refl 35499
law 35507
subst 35504 35498 55 35506 35508
subst 35502 19334 193 35503 35509
addS 55 0
law 35511
subst 35497 35499 193 35510 35512
mulS 51 1
law 35514
subst 35494 35495 193 35513 35515
intro 35516
gen 35517
mp 35486 35492 35518
mp 57 35482 35519
intro 35520
= 9781 1
+ 18324 1
+ 15339 5
= 35524 1
= 35524 13
refl 35523
law 35527
subst 35526 18324 0 35181 35528
subst 35525 2 1 33011 35529
mulS 1 0
law 35531
subst 35522 35523 1 35530 35532
gen 35533
mp 54 35521 35534
intro 35535
* 0 193
= 35537 0
imp 49 35538
all 35539
* 0 0
= 35541 0
ind 49
mul0 0
law 35544
mp 35542 35543 35545
* 0 6
= 35547 1
+ 48 0
+ 3258 0
= 35550 1
add0 48
law 35552
subst 35551 48 0 3784 35553
mulS 0 1
law 35555
subst 35548 35549 0 35554 35556
intro 35557
gen 35558
mp 35540 35546 35559
mp 50 35536 35560
intro 35561
= 113 25
imp 35563 13861
= 128 8
imp 35565 4200
all 35566
spec 40 17 3784
spec 35567 5 35568
spec 35564 1 35569
= 135 1
= 34457 1
spec 14 5 19344
subst 35572 13 8 35573 3784
subst 35571 42 8 35574 34493
mp 36 35570 35575
intro 35576
gen 35577
gen 35578
gen 35579
mp 47 35562 35580
intro 35581
+ 17 193
= 35583 34399
imp 35584 37
imp 38 35585
all 35586
= 9465 9833
imp 35588 104
ind 38
subst 35134 9833 1 19351 3784
subst 402 9465 1 35591 34416
intro 35592
mp 35589 35590 35593
= 34453 9
inj 25 8
law 35596
+ 112 6
= 35598 1
subst 35599 34399 9 35360 3784
= 1 35598
addS 17 1
law 35602
refl 35583
law 35604
subst 35601 35583 34453 35603 35605
subst 34455 35583 9 35600 35606
mp 35595 35597 35607
mp 36 3784 35608
intro 35609
intro 35610
gen 35611
mp 35587 35594 35612
gen 35613
gen 35614
mp 41 35582 35615
intro 35616
+ 112 18
= 35618 1
+ 17104 5
= 35620 1
+ 28098 1
+ 17 112
+ 35623 1
= 35624 28776
spec 28053 17 28054
spec 35625 1 35626
= 35620 13
spec 17135 5 17136
refl 19
law 35630
subst 35628 18 28098 35629 35631
subst 35621 35622 31 35627 35632
= 1 35620
+ 17104 1
= 35635 28775
spec 23431 5 23432
spec 35636 1 35637
subst 35634 19 20 35638 35631
subst 35619 19 31 35633 35639
gen 35640
gen 35641
gen 35642
mp 35 35617 35643
intro 35644
+ 17 13
+ 135 17
= 1 35647
spec 23431 1 23432
spec 28052 5 35649
refl 26
law 35651
subst 35648 26 35646 35650 35652
= 35618 113
refl 20
law 35655
subst 35654 8 13 28322 35656
subst 35619 35646 26 35653 35657
subst 35621 20 26 35658 35638
gen 35659
gen 35660
gen 35661
mp 30 35645 35662
intro 35663
+ 18 193
+ 17 34399
= 35665 35666
imp 21 35667
all 35668
+ 8 0
+ 5 9833
= 35670 35671
ind 21
+ 18 0
= 35674 1
= 18 25
= 1 9465
refl 9833
law 35678
subst 35677 9833 1 19351 35679
refl 8
law 35681
subst 35676 1 9833 35680 35682
add0 8
law 35684
subst 35675 8 35671 35683 35685
mp 35672 35673 35686
+ 17104 6
= 35688 1
s 19
s 35620
= 35691 1
s 20
s 35618
= 35694 1
+ 17 9
+ 112 35313
= 35697 113
= 1 34411
subst 35699 34399 9 35360 34427
refl 35696
law 35701
subst 35698 9 34399 35700 35702
= 1 35697
addS 17 8
law 35705
subst 35704 35696 35693 35706 35702
subst 35695 35696 35666 35703 35707
= 35691 193
refl 35690
law 35710
subst 35709 19 20 3784 35711
subst 35692 35693 35666 35708 35712
addS 18 1
law 35714
subst 35689 35690 35666 35713 35715
intro 35716
gen 35717
mp 35669 35687 35718
gen 35719
gen 35720
mp 24 35664 35721
intro 35722
= 34399 30535
imp 14 35724
all 35725
= 9833 2
ind 14
+ 0 5
= 1 35729
refl 2
law 35731
subst 35730 2 1 33011 35732
subst 35132 1 2 35733 19351
mp 35727 35728 35734
= 35313 1
s 13
= 1 30538
spec 11 1 3784
spec 10 5 35739
subst 35738 30535 35737 35740 30568
= 35313 193
refl 9
law 35743
subst 35742 8 13 3784 35744
subst 35736 35737 30535 35741 35745
subst 34412 9 30535 35746 35360
intro 35747
gen 35748
mp 35726 35735 35749
gen 35750
mp 16 35723 35751
intro 35752
+ 6 193
s 34399
= 35754 35755
imp 10 35756
all 35757
+ 193 0
= 35759 19348
ind 10
+ 6 0
= 35762 1
subst 34353 1 9833 35680 34375
add0 193
law 35765
subst 35763 193 19348 35764 35766
mp 35760 35761 35767
+ 168 6
= 35769 1
s 7
s 30541
= 35772 1
s 9
s 35313
= 35775 193
refl 35774
law 35777
subst 35776 9 34399 35700 35778
= 35772 193
refl 35771
law 35781
subst 35780 7 9 3784 35782
subst 35773 35774 35755 35779 35783
addS 6 1
law 35785
subst 35770 35771 35755 35784 35786
intro 35787
gen 35788
mp 35758 35768 35789
gen 35790
mp 12 35753 35791
intro 35792
+ 0 193
= 35794 193
imp 3 35795
all 35796
= 15349 0
ind 3
mp 35798 35799 15351
+ 0 6
= 35801 1
s 2
s 35729
= 35804 193
refl 35803
law 35806
subst 35805 2 1 3784 35807
addS 0 1
law 35809
subst 35802 35803 193 35808 35810
intro 35811
gen 35812
mp 35797 35800 35813
mp 4 35793 35814"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 2
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part14.rest 2 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 2 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n6) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n6) → False)) → False) → ((((n6 * n7) + n9) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n7)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + n8) = n7) → False)) → False) → False)) → False)) → False)) → False) → (n8 = n5))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n8) + n14) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n9 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n9) + n14) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n10 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n10) + n14) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((n8 = 0) → (n13 = (0 * n12))) → (((((n9 = 0) → (n13 = (0 * n11))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = 0))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = 0))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = 0))))) → ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n8) + n14) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n9 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n9) + n14) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n10 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n7) → False)) → False) → ((((n7 * n10) + n14) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((n8 = 0) → (n13 = (0 * n12))) → (((((n9 = 0) → (n13 = (0 * n11))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = 0))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = 0))))) → ((((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = 0))))) → ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (((∀ n6 : Nat, (((n5 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = (n5 * n2))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * (Nat.succ (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n6)) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n6)) ∧ (((n6 * n7) + n9) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n7)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((Nat.succ (Nat.succ 0)) * n9) + n8) = n7))))) → (n8 = n5))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n8) + n14) = n0))))) → ((((n7 = 0) → (n9 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n9) + n14) = n2))))) → ((((n7 = 0) → (n10 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n10) + n14) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10))))) → (((n8 = 0) → (n13 = (0 * n12))) ∧ (((n9 = 0) → (n13 = (0 * n11))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = 0))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = 0))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = 0))))) ∧ (((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = (Nat.succ 0)))))))))))))))))))))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * (Nat.succ (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n7) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n8) + n14) = n2))))) → ((((n7 = 0) → (n9 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n9) + n14) = n0))))) → ((((n7 = 0) → (n10 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n7)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n7)) ∧ (((n7 * n10) + n14) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n11) = n8))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ (Nat.succ 0)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n14 : Nat, ((((Nat.succ (Nat.succ 0)) * n14) + n13) = n10))))) → (((n8 = 0) → (n13 = (0 * n12))) ∧ (((n9 = 0) → (n13 = (0 * n11))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = 0) → (n13 = 0))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = 0) → ((n12 = (Nat.succ 0)) → (n13 = 0))))) ∧ ((((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = 0) → (n13 = 0))))) ∧ (((n8 = 0) → False) → (((n9 = 0) → False) → ((n11 = (Nat.succ 0)) → ((n12 = (Nat.succ 0)) → (n13 = (Nat.succ 0)))))))))))))))))))))))))) → ((∃ n6 : Nat, ((n5 + n6) = (Nat.succ 0))) → (n3 = (n5 * n2))))))))))))) :=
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
