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
= 121 25
imp 122 9
imp 119 123
imp 124 9
imp 125 9
all 126
imp 127 9
imp 114 128
imp 129 9
imp 108 130
imp 131 9
= 39 0
imp 105 133
* 110 106
+ 135 3
v n11
= 136 137
imp 138 9
imp 119 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 114 144
imp 145 9
imp 134 146
imp 147 9
= 32 0
imp 105 149
* 110 39
+ 151 3
= 152 75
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
v n14
* 226 5
= 3 227
imp 107 228
v n13
* 230 13
= 3 231
imp 133 232
imp 107 9
imp 133 9
= 13 0
= 5 0
v n15
= 3 238
imp 237 239
imp 236 240
imp 235 241
imp 234 242
= 5 1
= 3 226
imp 244 245
imp 236 246
imp 235 247
imp 234 248
= 13 1
= 3 230
imp 237 251
imp 250 252
imp 235 253
imp 234 254
= 3 25
imp 244 256
imp 250 257
imp 235 258
imp 234 259
imp 260 9
imp 255 261
imp 262 9
imp 263 9
imp 249 264
imp 265 9
imp 266 9
imp 243 267
imp 268 9
imp 269 9
imp 233 270
imp 271 9
imp 272 9
imp 229 273
imp 274 9
imp 225 275
imp 207 276
imp 189 277
imp 163 278
imp 148 279
imp 132 280
imp 103 281
all 282
all 283
all 284
all 285
all 286
all 287
all 288
all 289
= 121 137
imp 291 9
imp 119 292
imp 293 9
imp 294 9
all 295
imp 296 9
imp 114 297
imp 298 9
imp 108 299
imp 300 9
= 136 25
imp 302 9
imp 119 303
imp 304 9
imp 305 9
all 306
imp 307 9
imp 114 308
imp 309 9
imp 134 310
imp 311 9
= 152 72
imp 313 9
imp 119 314
imp 315 9
imp 316 9
all 317
imp 318 9
imp 114 319
imp 320 9
imp 150 321
imp 322 9
* 230 5
= 3 324
imp 107 325
* 226 13
= 3 327
imp 133 328
imp 244 251
imp 236 330
imp 235 331
imp 234 332
imp 237 245
imp 250 334
imp 235 335
imp 234 336
imp 337 261
imp 338 9
imp 339 9
imp 333 340
imp 341 9
imp 342 9
imp 243 343
imp 344 9
imp 345 9
imp 329 346
imp 347 9
imp 348 9
imp 326 349
imp 350 9
imp 225 351
imp 207 352
imp 189 353
imp 323 354
imp 312 355
imp 301 356
imp 103 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
= 5 3
imp 366 367
imp 290 368
all 369
all 370
all 371
all 372
all 373
all 374
all 375
all 376"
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
* 902 17
= 5 2537
imp 1445 2538
* 757 112
= 5 2540
imp 1446 2541
imp 1445 89
imp 1446 89
= 5 935
imp 268 2545
imp 1328 2546
imp 2544 2547
imp 2543 2548
= 17 51
= 5 902
imp 2550 2551
imp 1328 2552
imp 2544 2553
imp 2543 2554
= 112 51
= 5 757
imp 268 2557
imp 2556 2558
imp 2544 2559
imp 2543 2560
= 5 750
imp 2550 2562
imp 2556 2563
imp 2544 2564
imp 2543 2565
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2555 2570
imp 2571 89
imp 2572 89
imp 2549 2573
imp 2574 89
imp 2575 89
imp 2542 2576
imp 2577 89
imp 2578 89
imp 2539 2579
imp 2580 89
= 1 2540
imp 1446 2582
= 1 2537
imp 1445 2584
= 1 935
imp 1328 2586
imp 268 2587
imp 2543 2588
imp 2544 2589
= 1 757
imp 2556 2591
imp 268 2592
imp 2543 2593
imp 2544 2594
= 1 902
imp 1328 2596
imp 2550 2597
imp 2543 2598
imp 2544 2599
= 1 750
imp 2556 2601
imp 2550 2602
imp 2543 2603
imp 2544 2604
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 2595 2609
imp 2610 89
imp 2611 89
imp 2590 2612
imp 2613 89
imp 2614 89
imp 2585 2615
imp 2616 89
imp 2617 89
imp 2583 2618
imp 2619 89
imp 2620 104
imp 2581 2621
imp 1953 2622
imp 2008 2623
all 2624
all 2625
all 2626
all 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
= 1457 1416
imp 2635 89
imp 1455 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 1451 2641
imp 2642 89
imp 1447 2643
imp 2644 89
imp 2645 1841
imp 1803 2646
all 2647
all 2648
all 2649
all 2650
all 2651
all 2652
all 2653
imp 2654 402
hyp
spec 2535 5 2656
spec 2655 1 2657
= 750 0
imp 2659 191
= 219 757
imp 2661 89
all 2662
imp 2663 89
= 7 902
imp 2665 89
all 2666
imp 2667 89
* 757 5
+ 2669 1
= 2670 1390
imp 2671 89
imp 2668 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2664 2677
imp 2678 89
imp 2660 2679
imp 2680 89
imp 2681 89
all 2682
= 254 1648
imp 2684 89
imp 253 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 301 2690
imp 2691 89
imp 297 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
spec 309 1416 2656
spec 2697 359 2698
= 127 5
= 757 0
imp 2701 191
= 219 902
imp 2703 89
all 2704
imp 2705 89
= 7 935
imp 2707 89
all 2708
imp 2709 89
* 902 5
+ 2711 1
= 2712 1390
imp 2713 89
imp 2710 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2706 2719
imp 2720 89
imp 2702 2721
imp 2722 89
imp 2723 89
all 2724
spec 2697 750 2698
= 359 17
imp 1689 331
= 1754 112
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 1753 2733
imp 2734 89
imp 1695 2735
imp 2736 89
imp 2728 2737
imp 2738 89
imp 2739 89
all 2740
imp 269 311
= 337 127
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 336 2747
imp 2748 89
imp 301 2749
imp 2750 89
imp 2742 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
spec 352 5 2656
spec 2756 450 2757
= 750 112
= 757 127
v n16
* 2761 5
= 127 2762
imp 268 2763
v n17
* 2765 1
= 127 2766
imp 1328 2767
imp 268 89
imp 1328 89
v n18
= 127 2771
imp 269 2772
imp 191 2773
imp 2770 2774
imp 2769 2775
= 5 51
= 127 2761
imp 2777 2778
imp 191 2779
imp 2770 2780
imp 2769 2781
= 127 2765
imp 269 2783
imp 1131 2784
imp 2770 2785
imp 2769 2786
= 127 1639
imp 2777 2788
imp 1131 2789
imp 2770 2790
imp 2769 2791
imp 2792 89
imp 2787 2793
imp 2794 89
imp 2795 89
imp 2782 2796
imp 2797 89
imp 2798 89
imp 2776 2799
imp 2800 89
imp 2801 89
imp 2768 2802
imp 2803 89
imp 2804 89
imp 2764 2805
imp 2806 89
= 757 2766
imp 1328 2808
= 757 2762
imp 268 2810
= 757 2771
imp 191 2812
imp 269 2813
imp 2769 2814
imp 2770 2815
= 757 2765
imp 1131 2817
imp 269 2818
imp 2769 2819
imp 2770 2820
= 757 2761
imp 191 2822
imp 2777 2823
imp 2769 2824
imp 2770 2825
= 757 1639
imp 1131 2827
imp 2777 2828
imp 2769 2829
imp 2770 2830
imp 2831 89
imp 2826 2832
imp 2833 89
imp 2834 89
imp 2821 2835
imp 2836 89
imp 2837 89
imp 2816 2838
imp 2839 89
imp 2840 89
imp 2811 2841
imp 2842 89
imp 2843 89
imp 2809 2844
imp 2845 89
* 2771 5
= 902 2847
imp 1446 2848
* 2765 17
= 902 2850
imp 1328 2851
v n19
= 902 2853
imp 269 2854
imp 268 2855
imp 2770 2856
imp 2544 2857
= 902 2771
imp 2777 2859
imp 268 2860
imp 2770 2861
imp 2544 2862
= 902 2765
imp 269 2864
imp 2550 2865
imp 2770 2866
imp 2544 2867
= 902 2761
imp 2777 2869
imp 2550 2870
imp 2770 2871
imp 2544 2872
imp 2873 89
imp 2868 2874
imp 2875 89
imp 2876 89
imp 2863 2877
imp 2878 89
imp 2879 89
imp 2858 2880
imp 2881 89
imp 2882 89
imp 2852 2883
imp 2884 89
imp 2885 89
imp 2849 2886
imp 2887 89
= 1 2850
imp 1328 2889
= 1 2847
imp 1446 2891
= 1 2853
imp 268 2893
imp 269 2894
imp 2544 2895
imp 2770 2896
= 1 2765
imp 2550 2898
imp 269 2899
imp 2544 2900
imp 2770 2901
= 1 2771
imp 268 2903
imp 2777 2904
imp 2544 2905
imp 2770 2906
= 1 2761
imp 2550 2908
imp 2777 2909
imp 2544 2910
imp 2770 2911
imp 2912 89
imp 2907 2913
imp 2914 89
imp 2915 89
imp 2902 2916
imp 2917 89
imp 2918 89
imp 2897 2919
imp 2920 89
imp 2921 89
imp 2892 2922
imp 2923 89
imp 2924 89
imp 2890 2925
imp 2926 89
= 902 1
imp 2927 2928
imp 2888 2929
imp 1899 2930
imp 1953 2931
* 2853 17
= 5 2933
imp 1445 2934
* 2771 112
= 5 2936
imp 1446 2937
v n20
= 5 2939
imp 268 2940
imp 1328 2941
imp 2544 2942
imp 2543 2943
= 5 2853
imp 2550 2945
imp 1328 2946
imp 2544 2947
imp 2543 2948
= 5 2771
imp 268 2950
imp 2556 2951
imp 2544 2952
imp 2543 2953
= 5 2765
imp 2550 2955
imp 2556 2956
imp 2544 2957
imp 2543 2958
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2962 89
imp 2949 2963
imp 2964 89
imp 2965 89
imp 2944 2966
imp 2967 89
imp 2968 89
imp 2938 2969
imp 2970 89
imp 2971 89
imp 2935 2972
imp 2973 89
= 1 2936
imp 1446 2975
= 1 2933
imp 1445 2977
= 1 2939
imp 1328 2979
imp 268 2980
imp 2543 2981
imp 2544 2982
imp 2556 2903
imp 268 2984
imp 2543 2985
imp 2544 2986
imp 1328 2893
imp 2550 2988
imp 2543 2989
imp 2544 2990
imp 2556 2898
imp 2550 2992
imp 2543 2993
imp 2544 2994
imp 2995 89
imp 2991 2996
imp 2997 89
imp 2998 89
imp 2987 2999
imp 3000 89
imp 3001 89
imp 2983 3002
imp 3003 89
imp 3004 89
imp 2978 3005
imp 3006 89
imp 3007 89
imp 2976 3008
imp 3009 89
imp 3010 104
imp 2974 3011
imp 1953 3012
imp 2008 3013
all 3014
* 2939 17
= 5 3016
imp 2659 3017
* 2853 127
= 5 3019
imp 1445 3020
imp 2659 89
v n21
= 5 3023
imp 268 3024
imp 1446 3025
imp 2543 3026
imp 3022 3027
imp 2550 2940
imp 1446 3029
imp 2543 3030
imp 3022 3031
= 127 51
imp 268 2945
imp 3033 3034
imp 2543 3035
imp 3022 3036
imp 2550 2950
imp 3033 3038
imp 2543 3039
imp 3022 3040
imp 3041 89
imp 3037 3042
imp 3043 89
imp 3044 89
imp 3032 3045
imp 3046 89
imp 3047 89
imp 3028 3048
imp 3049 89
imp 3050 89
imp 3021 3051
imp 3052 89
imp 3053 89
imp 3018 3054
imp 3055 89
= 1 3019
imp 1445 3057
= 1 3016
imp 2659 3059
= 1 3023
imp 1446 3061
imp 268 3062
imp 3022 3063
imp 2543 3064
imp 3033 2893
imp 268 3066
imp 3022 3067
imp 2543 3068
imp 1446 2979
imp 2550 3070
imp 3022 3071
imp 2543 3072
imp 3033 2903
imp 2550 3074
imp 3022 3075
imp 2543 3076
imp 3077 89
imp 3073 3078
imp 3079 89
imp 3080 89
imp 3069 3081
imp 3082 89
imp 3083 89
imp 3065 3084
imp 3085 89
imp 3086 89
imp 3060 3087
imp 3088 89
imp 3089 89
imp 3058 3090
imp 3091 89
imp 3092 104
imp 3056 3093
imp 1953 3094
imp 2248 3095
all 3096
all 3097
* 3023 17
= 5 3099
imp 2701 3100
* 2939 112
= 5 3102
imp 2659 3103
imp 2701 89
v n22
= 5 3106
imp 268 3107
imp 1328 3108
imp 3022 3109
imp 3105 3110
imp 2550 3024
imp 1328 3112
imp 3022 3113
imp 3105 3114
imp 2556 2941
imp 3022 3116
imp 3105 3117
imp 2556 2946
imp 3022 3119
imp 3105 3120
imp 3121 89
imp 3118 3122
imp 3123 89
imp 3124 89
imp 3115 3125
imp 3126 89
imp 3127 89
imp 3111 3128
imp 3129 89
imp 3130 89
imp 3104 3131
imp 3132 89
imp 3133 89
imp 3101 3134
imp 3135 89
= 1 3102
imp 2659 3137
= 1 3099
imp 2701 3139
= 1 3106
imp 1328 3141
imp 268 3142
imp 3105 3143
imp 3022 3144
imp 2556 2979
imp 268 3146
imp 3105 3147
imp 3022 3148
imp 1328 3061
imp 2550 3150
imp 3105 3151
imp 3022 3152
imp 2556 2893
imp 2550 3154
imp 3105 3155
imp 3022 3156
imp 3157 89
imp 3153 3158
imp 3159 89
imp 3160 89
imp 3149 3161
imp 3162 89
imp 3163 89
imp 3145 3164
imp 3165 89
imp 3166 89
imp 3140 3167
imp 3168 89
imp 3169 89
imp 3138 3170
imp 3171 89
imp 3172 104
imp 3136 3173
imp 1953 3174
imp 2008 3175
all 3176
all 3177
all 3178
= 902 0
* 3106 17
= 5 3181
imp 3180 3182
* 3023 112
= 5 3184
imp 1446 3185
imp 3180 89
v n23
= 5 3188
imp 268 3189
imp 1328 3190
imp 2544 3191
imp 3187 3192
imp 2550 3107
imp 1328 3194
imp 2544 3195
imp 3187 3196
imp 2556 3025
imp 2544 3198
imp 3187 3199
imp 2556 3029
imp 2544 3201
imp 3187 3202
imp 3203 89
imp 3200 3204
imp 3205 89
imp 3206 89
imp 3197 3207
imp 3208 89
imp 3209 89
imp 3193 3210
imp 3211 89
imp 3212 89
imp 3186 3213
imp 3214 89
imp 3215 89
imp 3183 3216
imp 3217 89
= 1 3184
imp 1446 3219
= 1 3181
imp 3180 3221
= 1 3188
imp 1328 3223
imp 268 3224
imp 3187 3225
imp 2544 3226
imp 2556 3061
imp 268 3228
imp 3187 3229
imp 2544 3230
imp 2550 3142
imp 3187 3232
imp 2544 3233
imp 2550 3146
imp 3187 3235
imp 2544 3236
imp 3237 89
imp 3234 3238
imp 3239 89
imp 3240 89
imp 3231 3241
imp 3242 89
imp 3243 89
imp 3227 3244
imp 3245 89
imp 3246 89
imp 3222 3247
imp 3248 89
imp 3249 89
imp 3220 3250
imp 3251 89
imp 3252 104
imp 3218 3253
imp 1953 3254
imp 2008 3255
all 3256
all 3257
all 3258
all 3259
* 3188 17
= 5 3261
imp 1445 3262
* 3106 112
= 5 3264
imp 1446 3265
v n24
= 5 3267
imp 268 3268
imp 1328 3269
imp 2544 3270
imp 2543 3271
imp 2550 3189
imp 1328 3273
imp 2544 3274
imp 2543 3275
imp 2556 3108
imp 2544 3277
imp 2543 3278
imp 2556 3112
imp 2544 3280
imp 2543 3281
imp 3282 89
imp 3279 3283
imp 3284 89
imp 3285 89
imp 3276 3286
imp 3287 89
imp 3288 89
imp 3272 3289
imp 3290 89
imp 3291 89
imp 3266 3292
imp 3293 89
imp 3294 89
imp 3263 3295
imp 3296 89
= 1 3264
imp 1446 3298
= 1 3261
imp 1445 3300
= 1 3267
imp 1328 3302
imp 268 3303
imp 2543 3304
imp 2544 3305
imp 2556 3141
imp 268 3307
imp 2543 3308
imp 2544 3309
imp 2550 3224
imp 2543 3311
imp 2544 3312
imp 2550 3228
imp 2543 3314
imp 2544 3315
imp 3316 89
imp 3313 3317
imp 3318 89
imp 3319 89
imp 3310 3320
imp 3321 89
imp 3322 89
imp 3306 3323
imp 3324 89
imp 3325 89
imp 3301 3326
imp 3327 89
imp 3328 89
imp 3299 3329
imp 3330 89
imp 3331 104
imp 3297 3332
imp 1953 3333
imp 2008 3334
all 3335
all 3336
all 3337
all 3338
all 3339
* 3267 17
= 5 3341
imp 1445 3342
* 3188 112
= 5 3344
imp 1446 3345
v n25
= 5 3347
imp 268 3348
imp 1328 3349
imp 2544 3350
imp 2543 3351
imp 2550 3268
imp 1328 3353
imp 2544 3354
imp 2543 3355
imp 2556 3190
imp 2544 3357
imp 2543 3358
imp 3359 2567
imp 3360 89
imp 3361 89
imp 3356 3362
imp 3363 89
imp 3364 89
imp 3352 3365
imp 3366 89
imp 3367 89
imp 3346 3368
imp 3369 89
imp 3370 89
imp 3343 3371
imp 3372 89
= 1 3344
imp 1446 3374
= 1 3341
imp 1445 3376
= 1 3347
imp 1328 3378
imp 268 3379
imp 2543 3380
imp 2544 3381
imp 2556 3223
imp 268 3383
imp 2543 3384
imp 2544 3385
imp 2550 3303
imp 2543 3387
imp 2544 3388
imp 3389 2606
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 89
imp 3382 3395
imp 3396 89
imp 3397 89
imp 3377 3398
imp 3399 89
imp 3400 89
imp 3375 3401
imp 3402 89
imp 3403 104
imp 3373 3404
imp 1953 3405
imp 2008 3406
all 3407
all 3408
all 3409
all 3410
all 3411
all 3412
* 3347 17
= 5 3414
imp 1445 3415
v n26
= 5 3417
imp 268 3418
imp 1328 3419
imp 2544 3420
imp 2543 3421
imp 2550 3348
imp 1328 3423
imp 2544 3424
imp 2543 3425
imp 3426 2570
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 2542 3432
imp 3433 89
imp 3434 89
imp 3416 3435
imp 3436 89
= 1 3414
imp 1445 3438
= 1 3417
imp 1328 3440
imp 268 3441
imp 2543 3442
imp 2544 3443
imp 2550 3379
imp 2543 3445
imp 2544 3446
imp 3447 2606
imp 3448 89
imp 3449 89
imp 2595 3450
imp 3451 89
imp 3452 89
imp 3444 3453
imp 3454 89
imp 3455 89
imp 3439 3456
imp 3457 89
imp 3458 89
imp 2583 3459
imp 3460 89
imp 3461 104
imp 3437 3462
imp 1953 3463
imp 2008 3464
all 3465
all 3466
all 3467
all 3468
all 3469
all 3470
all 3471
v n27
= 5 3473
imp 268 3474
imp 1328 3475
imp 2544 3476
imp 2543 3477
imp 3478 2573
imp 3479 89
imp 3480 89
imp 2542 3481
imp 3482 89
imp 3483 89
imp 2539 3484
imp 3485 89
= 1 3473
imp 1328 3487
imp 268 3488
imp 2543 3489
imp 2544 3490
imp 3491 2612
imp 3492 89
imp 3493 89
imp 2585 3494
imp 3495 89
imp 3496 89
imp 2583 3497
imp 3498 89
imp 3499 104
imp 3486 3500
imp 1953 3501
imp 2008 3502
all 3503
all 3504
all 3505
all 3506
all 3507
all 3508
all 3509
all 3510
spec 2633 2771 2656
spec 3511 2765 3512
spec 3472 2761 3513
spec 3413 1639 3514
spec 3340 112 3515
spec 3260 17 3516
spec 3179 5 3517
spec 3098 1 3518
spec 3015 757 3519
spec 2932 127 3520
= 169 450
imp 3522 89
all 3523
imp 3524 89
= 380 6
imp 3526 89
all 3527
imp 3528 89
imp 3529 121
spec 217 5 2656
spec 3530 51 3531
+ 1700 17
= 3533 127
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3525 3538
imp 1689 1049
imp 3539 89
imp 1695 3541
imp 3542 89
imp 3540 3543
mp 3542 2656 2656
intro 3545
intro 3546
mp 3544 2656 3547
intro 3548
dne 3549
spec 229 51 2656
mp 1695 3550 3551
mp 3525 2656 2656
intro 3553
intro 3554
mp 3539 3552 3555
intro 3556
dne 3557
mp 3525 3532 3558
mp 1899 3521 3559
spec 217 1 2656
spec 216 51 3561
mp 2736 2656 2656
intro 3563
intro 3564
mp 2738 2656 3565
intro 3566
dne 3567
mp 1695 3568 3551
mp 1753 2656 2656
intro 3570
intro 3571
mp 2734 3569 3572
intro 3573
dne 3574
mp 1753 3562 3575
mp 2128 3560 3576
= 757 902
imp 1689 3578
= 1415 450
imp 3580 89
all 3581
imp 3582 89
+ 1700 902
= 3584 935
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
imp 1695 3591
imp 3592 89
imp 3579 3593
imp 3594 89
imp 3544 89
= 935 0
imp 3597 3180
= 219 1416
imp 3599 89
all 3600
imp 3601 89
= 7 1469
imp 3603 89
all 3604
imp 3605 89
* 1416 935
+ 3607 1
= 3608 1648
imp 3609 89
imp 3606 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3602 3615
imp 3616 89
imp 3598 3617
imp 3618 89
imp 3597 268
* 1416 112
+ 3621 1
v n14
= 3622 3623
imp 3624 89
imp 3606 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3602 3630
imp 3631 89
imp 3620 3632
imp 3633 89
imp 3597 1328
* 1416 127
+ 3636 1
= 3637 1639
imp 3638 89
imp 3606 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3602 3644
imp 3645 89
imp 3635 3646
imp 3647 89
= 169 1639
imp 3649 89
all 3650
imp 3651 89
imp 3652 1410
all 3653
all 3654
s 1390
+ 3656 1
s 1648
* 3658 5
s 3659
= 3657 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 1390
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3673 89
imp 3655 3674
imp 3675 89
imp 3676 89
imp 466 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
= 169 2761
imp 3686 89
all 3687
imp 3688 89
imp 3689 1410
all 3690
all 3691
+ 3658 1
s 3623
* 3694 5
s 3695
= 3693 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 1648
= 17 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3709 89
imp 3692 3710
imp 3711 89
imp 3712 89
imp 466 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
= 1416 0
imp 3722 1446
= 219 1469
imp 3724 89
all 3725
imp 3726 89
= 7 1390
imp 3728 89
all 3729
imp 3730 89
* 1469 359
+ 3732 1
= 3733 2761
imp 3734 89
imp 3731 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3727 3740
imp 3741 89
imp 3723 3742
imp 3743 89
imp 3722 1328
* 1469 127
+ 3746 1
= 3747 1639
imp 3748 89
imp 3731 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3727 3754
imp 3755 89
imp 3745 3756
imp 3757 89
imp 3722 3597
* 1469 1416
+ 3760 1
= 3761 3623
imp 3762 89
imp 3731 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3727 3768
imp 3769 89
imp 3759 3770
imp 3771 89
= 17 127
imp 1689 3773
= 380 450
imp 3775 89
all 3776
imp 3777 89
+ 1700 112
= 3779 359
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 1695 3786
imp 3787 89
imp 3774 3788
imp 3789 89
imp 1689 2586
= 1754 1416
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 1753 3796
imp 3797 89
imp 1695 3798
imp 3799 89
imp 3791 3800
imp 3801 89
imp 269 2893
imp 268 3803
imp 2770 3804
imp 2544 3805
imp 2777 2903
imp 268 3807
imp 2770 3808
imp 2544 3809
imp 269 2898
imp 2550 3811
imp 2770 3812
imp 2544 3813
imp 2777 2908
imp 2550 3815
imp 2770 3816
imp 2544 3817
imp 3818 89
imp 3814 3819
imp 3820 89
imp 3821 89
imp 3810 3822
imp 3823 89
imp 3824 89
imp 3806 3825
imp 3826 89
imp 3827 89
imp 2890 3828
imp 3829 89
imp 3830 89
imp 2892 3831
imp 3832 89
imp 3802 3833
imp 3596 3834
imp 3790 3835
imp 3772 3836
imp 3758 3837
imp 3744 3838
imp 3721 3839
= 169 2765
imp 3841 89
all 3842
imp 3843 89
imp 3844 1410
all 3845
all 3846
+ 3694 1
s 1639
* 3849 5
s 3850
= 3848 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 3623
= 17 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
imp 3864 89
imp 3847 3865
imp 3866 89
imp 3867 89
imp 466 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
= 1469 0
imp 3877 1445
= 219 1390
imp 3879 89
all 3880
imp 3881 89
= 7 1648
imp 3883 89
all 3884
imp 3885 89
* 1390 750
+ 3887 1
= 3888 2765
imp 3889 89
imp 3886 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3882 3895
imp 3896 89
imp 3878 3897
imp 3898 89
imp 3877 1446
* 1390 359
+ 3901 1
= 3902 2761
imp 3903 89
imp 3886 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3882 3909
imp 3910 89
imp 3900 3911
imp 3912 89
imp 3877 3722
* 1390 1469
+ 3915 1
= 3916 1639
imp 3917 89
imp 3886 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3882 3923
imp 3924 89
imp 3914 3925
imp 3926 89
= 112 359
imp 1689 3928
= 1701 750
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 1699 3934
imp 3935 89
imp 1695 3936
imp 3937 89
imp 3929 3938
imp 3939 89
= 5 127
imp 1689 3941
= 3533 359
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3525 3947
imp 3948 89
imp 1695 3949
imp 3950 89
imp 3942 3951
imp 3952 89
= 1 1416
imp 1689 3954
= 1754 1469
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 1753 3960
imp 3961 89
imp 1695 3962
imp 3963 89
imp 3955 3964
imp 3965 89
* 2853 5
= 1 3967
imp 1445 3968
imp 269 2979
imp 1328 3970
imp 2544 3971
imp 2543 3972
imp 2777 2893
imp 1328 3974
imp 2544 3975
imp 2543 3976
imp 269 2903
imp 2556 3978
imp 2544 3979
imp 2543 3980
imp 2777 2898
imp 2556 3982
imp 2544 3983
imp 2543 3984
imp 3985 89
imp 3981 3986
imp 3987 89
imp 3988 89
imp 3977 3989
imp 3990 89
imp 3991 89
imp 3973 3992
imp 3993 89
imp 3994 89
imp 2976 3995
imp 3996 89
imp 3997 89
imp 3969 3998
imp 3999 89
imp 3966 4000
imp 3953 4001
imp 3940 4002
imp 3927 4003
imp 3913 4004
imp 3899 4005
imp 3876 4006
all 4007
= 169 2771
imp 4009 89
all 4010
imp 4011 89
imp 4012 1410
all 4013
all 4014
+ 3849 1
s 2761
* 4017 5
s 4018
= 4016 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 1639
= 17 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
imp 4032 89
imp 4015 4033
imp 4034 89
imp 4035 89
imp 466 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
= 1390 0
imp 4045 2659
= 219 1648
imp 4047 89
all 4048
imp 4049 89
= 7 3623
imp 4051 89
all 4052
imp 4053 89
* 1648 757
+ 4055 1
= 4056 2771
imp 4057 89
imp 4054 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4050 4063
imp 4064 89
imp 4046 4065
imp 4066 89
imp 4045 1445
* 1648 750
+ 4069 1
= 4070 2765
imp 4071 89
imp 4054 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4050 4077
imp 4078 89
imp 4068 4079
imp 4080 89
imp 4045 3877
* 1648 1390
+ 4083 1
= 4084 2761
imp 4085 89
imp 4054 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4050 4091
imp 4092 89
imp 4082 4093
imp 4094 89
= 17 750
imp 1689 4096
= 3779 757
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 3778 4102
imp 4103 89
imp 1695 4104
imp 4105 89
imp 4097 4106
imp 4107 89
= 5 359
imp 1689 4109
= 3533 750
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 3525 4115
imp 4116 89
imp 1695 4117
imp 4118 89
imp 4110 4119
imp 4120 89
= 1 1469
imp 1689 4122
= 1754 1390
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 1753 4128
imp 4129 89
imp 1695 4130
imp 4131 89
imp 4123 4132
imp 4133 89
* 2939 5
= 1 4135
imp 2659 4136
imp 269 3061
imp 268 4138
imp 2543 4139
imp 3022 4140
imp 2777 2979
imp 268 4142
imp 2543 4143
imp 3022 4144
imp 2550 3803
imp 2543 4146
imp 3022 4147
imp 2550 3807
imp 2543 4149
imp 3022 4150
imp 4151 89
imp 4148 4152
imp 4153 89
imp 4154 89
imp 4145 4155
imp 4156 89
imp 4157 89
imp 4141 4158
imp 4159 89
imp 4160 89
imp 2978 4161
imp 4162 89
imp 4163 89
imp 4137 4164
imp 4165 89
imp 4134 4166
imp 4121 4167
imp 4108 4168
imp 4095 4169
imp 4081 4170
imp 4067 4171
imp 4044 4172
all 4173
all 4174
= 169 2853
imp 4176 89
all 4177
imp 4178 89
imp 4179 1410
all 4180
all 4181
+ 4017 1
s 2765
* 4184 5
s 4185
= 4183 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 2761
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
imp 4199 89
imp 4182 4200
imp 4201 89
imp 4202 89
imp 466 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
= 1648 0
imp 4212 2701
= 219 3623
imp 4214 89
all 4215
imp 4216 89
= 7 1639
imp 4218 89
all 4219
imp 4220 89
* 3623 902
+ 4222 1
= 4223 2853
imp 4224 89
imp 4221 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4217 4230
imp 4231 89
imp 4213 4232
imp 4233 89
imp 4212 2659
* 3623 757
+ 4236 1
= 4237 2771
imp 4238 89
imp 4221 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4217 4244
imp 4245 89
imp 4235 4246
imp 4247 89
imp 4212 1328
* 3623 127
+ 4250 1
= 4251 2765
imp 4252 89
imp 4221 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4217 4258
imp 4259 89
imp 4249 4260
imp 4261 89
= 17 757
imp 1689 4263
= 3779 902
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 3778 4269
imp 4270 89
imp 1695 4271
imp 4272 89
imp 4264 4273
imp 4274 89
imp 1689 2562
= 3533 757
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 3525 4281
imp 4282 89
imp 1695 4283
imp 4284 89
imp 4276 4285
imp 4286 89
imp 1689 311
= 1754 127
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 1753 4293
imp 4294 89
imp 1695 4295
imp 4296 89
imp 4288 4297
imp 4298 89
* 3023 5
= 1 4300
imp 2701 4301
imp 269 3141
imp 268 4303
imp 3022 4304
imp 3105 4305
imp 2777 3061
imp 268 4307
imp 3022 4308
imp 3105 4309
imp 2550 3970
imp 3022 4311
imp 3105 4312
imp 2550 3974
imp 3022 4314
imp 3105 4315
imp 4316 89
imp 4313 4317
imp 4318 89
imp 4319 89
imp 4310 4320
imp 4321 89
imp 4322 89
imp 4306 4323
imp 4324 89
imp 4325 89
imp 3060 4326
imp 4327 89
imp 4328 89
imp 4302 4329
imp 4330 89
imp 4299 4331
imp 4287 4332
imp 4275 4333
imp 4262 4334
imp 4248 4335
imp 4234 4336
imp 4211 4337
all 4338
all 4339
all 4340
= 169 2939
imp 4342 89
all 4343
imp 4344 89
imp 4345 1410
all 4346
all 4347
+ 4184 1
s 2771
* 4350 5
s 4351
= 4349 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 2765
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 89
imp 4348 4366
imp 4367 89
imp 4368 89
imp 466 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
= 3623 0
imp 4378 3180
= 219 1639
imp 4380 89
all 4381
imp 4382 89
= 7 2761
imp 4384 89
all 4385
imp 4386 89
* 1639 935
+ 4388 1
= 4389 2939
imp 4390 89
imp 4387 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4383 4396
imp 4397 89
imp 4379 4398
imp 4399 89
imp 4378 1446
* 1639 359
+ 4402 1
= 4403 2853
imp 4404 89
imp 4387 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4383 4410
imp 4411 89
imp 4401 4412
imp 4413 89
imp 4378 1328
* 1639 127
+ 4416 1
= 4417 2771
imp 4418 89
imp 4387 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4383 4424
imp 4425 89
imp 4415 4426
imp 4427 89
= 17 902
imp 1689 4429
= 3779 935
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 3778 4435
imp 4436 89
imp 1695 4437
imp 4438 89
imp 4430 4439
imp 4440 89
* 3106 5
= 1 4442
imp 3180 4443
imp 1446 3139
imp 269 3223
imp 268 4446
imp 2544 4447
imp 3187 4448
imp 2777 3141
imp 268 4450
imp 2544 4451
imp 3187 4452
imp 2550 4138
imp 2544 4454
imp 3187 4455
imp 2550 4142
imp 2544 4457
imp 3187 4458
imp 4459 89
imp 4456 4460
imp 4461 89
imp 4462 89
imp 4453 4463
imp 4464 89
imp 4465 89
imp 4449 4466
imp 4467 89
imp 4468 89
imp 4445 4469
imp 4470 89
imp 4471 89
imp 4444 4472
imp 4473 89
imp 4299 4474
imp 3953 4475
imp 4441 4476
imp 4428 4477
imp 4414 4478
imp 4400 4479
imp 4377 4480
all 4481
all 4482
all 4483
all 4484
= 169 3023
imp 4486 89
all 4487
imp 4488 89
imp 4489 1410
all 4490
all 4491
+ 4350 1
s 2853
* 4494 5
s 4495
= 4493 4496
imp 4497 89
all 4498
imp 4499 89
* 1 4496
+ 4501 2771
= 17 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4500 4507
imp 4508 89
imp 4509 89
imp 4492 4510
imp 4511 89
imp 4512 89
imp 466 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
= 1639 0
imp 4522 1445
= 219 2761
imp 4524 89
all 4525
imp 4526 89
= 7 2765
imp 4528 89
all 4529
imp 4530 89
* 2761 750
+ 4532 1
= 4533 3023
imp 4534 89
imp 4531 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4527 4540
imp 4541 89
imp 4523 4542
imp 4543 89
imp 4522 1446
* 2761 359
+ 4546 1
= 4547 2939
imp 4548 89
imp 4531 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4527 4554
imp 4555 89
imp 4545 4556
imp 4557 89
imp 4522 1328
* 2761 127
+ 4560 1
= 4561 2853
imp 4562 89
imp 4531 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4527 4568
imp 4569 89
imp 4559 4570
imp 4571 89
= 17 359
imp 1689 4573
= 3779 750
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 3778 4579
imp 4580 89
imp 1695 4581
imp 4582 89
imp 4574 4583
imp 4584 89
* 3188 5
= 1 4586
imp 1445 4587
imp 1446 3221
imp 269 3302
imp 268 4590
imp 2544 4591
imp 2543 4592
imp 2777 3223
imp 268 4594
imp 2544 4595
imp 2543 4596
imp 2550 4303
imp 2544 4598
imp 2543 4599
imp 2550 4307
imp 2544 4601
imp 2543 4602
imp 4603 89
imp 4600 4604
imp 4605 89
imp 4606 89
imp 4597 4607
imp 4608 89
imp 4609 89
imp 4593 4610
imp 4611 89
imp 4612 89
imp 4589 4613
imp 4614 89
imp 4615 89
imp 4588 4616
imp 4617 89
imp 4299 4618
imp 3953 4619
imp 4585 4620
imp 4572 4621
imp 4558 4622
imp 4544 4623
imp 4521 4624
all 4625
all 4626
all 4627
all 4628
all 4629
= 169 3106
imp 4631 89
all 4632
imp 4633 89
imp 4634 1410
all 4635
all 4636
+ 1478 1
s 2939
* 4639 5
s 4640
= 4638 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 935
= 17 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
imp 4654 89
imp 4637 4655
imp 4656 89
imp 4657 89
imp 466 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 2659 1445
* 757 750
+ 4668 1
= 4669 3106
imp 4670 89
imp 2668 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 2664 4676
imp 4677 89
imp 4667 4678
imp 4679 89
imp 2659 1446
* 757 359
+ 4682 1
= 4683 3023
imp 4684 89
imp 2668 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 2664 4690
imp 4691 89
imp 4681 4692
imp 4693 89
imp 2659 1328
* 757 127
+ 4696 1
= 4697 2939
imp 4698 89
imp 2668 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 2664 4704
imp 4705 89
imp 4695 4706
imp 4707 89
* 3267 5
= 1 4709
imp 1445 4710
imp 1446 3300
imp 269 3378
imp 268 4713
imp 2544 4714
imp 2543 4715
imp 2777 3302
imp 268 4717
imp 2544 4718
imp 2543 4719
imp 2550 4446
imp 2544 4721
imp 2543 4722
imp 2550 4450
imp 2544 4724
imp 2543 4725
imp 4726 89
imp 4723 4727
imp 4728 89
imp 4729 89
imp 4720 4730
imp 4731 89
imp 4732 89
imp 4716 4733
imp 4734 89
imp 4735 89
imp 4712 4736
imp 4737 89
imp 4738 89
imp 4711 4739
imp 4740 89
imp 4299 4741
imp 3953 4742
imp 4585 4743
imp 4708 4744
imp 4694 4745
imp 4680 4746
imp 4666 4747
all 4748
all 4749
all 4750
all 4751
all 4752
all 4753
= 4638 1419
imp 4755 89
all 4756
imp 4757 89
+ 1424 935
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
imp 4766 89
imp 1413 4767
imp 4768 89
imp 4769 89
imp 466 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
= 4669 3188
imp 4779 89
imp 2668 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 2664 4785
imp 4786 89
imp 4667 4787
imp 4788 89
= 4683 3106
imp 4790 89
imp 2668 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 2664 4796
imp 4797 89
imp 4681 4798
imp 4799 89
= 4697 3023
imp 4801 89
imp 2668 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 2664 4807
imp 4808 89
imp 4695 4809
imp 4810 89
* 3347 5
= 1 4812
imp 1445 4813
imp 1446 3376
imp 269 3440
imp 268 4816
imp 2544 4817
imp 2543 4818
imp 2777 3378
imp 268 4820
imp 2544 4821
imp 2543 4822
imp 2550 4590
imp 2544 4824
imp 2543 4825
imp 2550 4594
imp 2544 4827
imp 2543 4828
imp 4829 89
imp 4826 4830
imp 4831 89
imp 4832 89
imp 4823 4833
imp 4834 89
imp 4835 89
imp 4819 4836
imp 4837 89
imp 4838 89
imp 4815 4839
imp 4840 89
imp 4841 89
imp 4814 4842
imp 4843 89
imp 4299 4844
imp 3953 4845
imp 4585 4846
imp 4811 4847
imp 4800 4848
imp 4789 4849
imp 4778 4850
all 4851
all 4852
all 4853
all 4854
all 4855
all 4856
all 4857
spec 4858 1416 2656
spec 4754 935 4859
spec 4630 112 4860
spec 4485 17 4861
spec 4341 902 4862
spec 4175 5 4863
spec 4008 1 4864
spec 3840 757 4865
mp 3685 4866 2656
mp 3648 4867 2656
mp 3634 4868 2656
mp 3619 4869 2656
mp 3596 4870 2656
mp 2739 4871 2656
mp 3595 4872 2656
mp 2846 3577 4873
= 127 359
imp 1689 4875
= 1589 450
imp 4877 89
all 4878
imp 4879 89
+ 1700 359
= 4881 750
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4880 4886
imp 4887 89
imp 1695 4888
imp 4889 89
imp 4876 4890
imp 4891 89
imp 3597 1445
* 1416 750
+ 4894 1
= 4895 1390
imp 4896 89
imp 3606 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 3602 4902
imp 4903 89
imp 4893 4904
imp 4905 89
imp 3722 2659
* 1469 757
+ 4908 1
= 4909 1648
imp 4910 89
imp 3731 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 3727 4916
imp 4917 89
imp 4907 4918
imp 4919 89
imp 1689 2601
= 1754 757
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 1753 4926
imp 4927 89
imp 1695 4928
imp 4929 89
imp 4921 4930
imp 4931 89
imp 4932 2927
imp 3790 4933
imp 3596 4934
imp 4920 4935
imp 3744 4936
imp 3758 4937
imp 3721 4938
imp 3877 2701
* 1390 902
+ 4941 1
= 4942 3623
imp 4943 89
imp 3886 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 3882 4949
imp 4950 89
imp 4940 4951
imp 4952 89
imp 1689 2591
= 1754 902
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 1753 4959
imp 4960 89
imp 1695 4961
imp 4962 89
imp 4954 4963
imp 4964 89
imp 268 3970
imp 2543 4966
imp 2544 4967
imp 2543 3808
imp 2544 4969
imp 2544 4147
imp 2550 3982
imp 2543 4972
imp 2544 4973
imp 4974 89
imp 4971 4975
imp 4976 89
imp 4977 89
imp 4970 4978
imp 4979 89
imp 4980 89
imp 4968 4981
imp 4982 89
imp 4983 89
imp 2978 4984
imp 4985 89
imp 4986 89
imp 2892 4987
imp 4988 89
imp 4965 4989
imp 4121 4990
imp 3790 4991
imp 4953 4992
imp 3899 4993
imp 3913 4994
imp 3876 4995
all 4996
imp 4045 3180
* 1648 935
+ 4999 1
= 5000 1639
imp 5001 89
imp 4054 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 4050 5007
imp 5008 89
imp 4998 5009
imp 5010 89
imp 1689 2596
= 1754 935
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 1753 5017
imp 5018 89
imp 1695 5019
imp 5020 89
imp 5012 5021
imp 5022 89
imp 3022 4139
imp 2543 5024
imp 268 3974
imp 3022 5026
imp 2543 5027
imp 2543 4312
imp 3022 4149
imp 2543 5030
imp 5031 89
imp 5029 5032
imp 5033 89
imp 5034 89
imp 5028 5035
imp 5036 89
imp 5037 89
imp 5025 5038
imp 5039 89
imp 5040 89
imp 3060 5041
imp 5042 89
imp 5043 89
imp 3969 5044
imp 5045 89
imp 5023 5046
imp 4287 5047
imp 4585 5048
imp 5011 5049
imp 4067 5050
imp 4081 5051
imp 4044 5052
all 5053
all 5054
= 4251 2761
imp 5056 89
imp 4221 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 4217 5062
imp 5063 89
imp 4249 5064
imp 5065 89
imp 1689 2557
= 3533 902
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 3525 5072
imp 5073 89
imp 1695 5074
imp 5075 89
imp 5067 5076
imp 5077 89
imp 3105 4304
imp 3022 5079
imp 3105 4143
imp 3022 5081
imp 3105 4454
imp 3022 5083
imp 3105 4314
imp 3022 5085
imp 5086 89
imp 5084 5087
imp 5088 89
imp 5089 89
imp 5082 5090
imp 5091 89
imp 5092 89
imp 5080 5093
imp 5094 89
imp 5095 89
imp 3140 5096
imp 5097 89
imp 5098 89
imp 4137 5099
imp 5100 89
imp 4299 5101
imp 5078 5102
imp 4108 5103
imp 5066 5104
imp 4234 5105
imp 4248 5106
imp 4211 5107
all 5108
all 5109
all 5110
imp 4378 2701
* 1639 902
+ 5113 1
= 5114 2853
imp 5115 89
imp 4387 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 4383 5121
imp 5122 89
imp 5112 5123
imp 5124 89
= 4403 2939
imp 5126 89
imp 4387 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 4383 5132
imp 5133 89
imp 4401 5134
imp 5135 89
= 4417 2765
imp 5137 89
imp 4387 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 4383 5143
imp 5144 89
imp 4415 5145
imp 5146 89
imp 3105 4448
imp 2544 4308
imp 3105 5149
imp 3105 4599
imp 3105 4458
imp 5152 89
imp 5151 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
imp 5158 89
imp 5148 5159
imp 5160 89
imp 5161 89
imp 4589 5162
imp 5163 89
imp 5164 89
imp 4302 5165
imp 5166 89
imp 4299 5167
imp 3953 5168
imp 4275 5169
imp 5147 5170
imp 5136 5171
imp 5125 5172
imp 4377 5173
all 5174
all 5175
all 5176
all 5177
= 4533 2939
imp 5179 89
imp 4531 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 4527 5185
imp 5186 89
imp 4523 5187
imp 5188 89
= 4547 3023
imp 5190 89
imp 4531 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 4527 5196
imp 5197 89
imp 4545 5198
imp 5199 89
= 4561 2771
imp 5201 89
imp 4531 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 4527 5207
imp 5208 89
imp 4559 5209
imp 5210 89
imp 1445 4443
imp 2543 4452
imp 4723 4604
imp 5214 89
imp 5215 89
imp 5213 5216
imp 5217 89
imp 5218 89
imp 4593 5219
imp 5220 89
imp 5221 89
imp 4712 5222
imp 5223 89
imp 5224 89
imp 5212 5225
imp 5226 89
imp 4299 5227
imp 3953 5228
imp 4585 5229
imp 5211 5230
imp 5200 5231
imp 5189 5232
imp 4521 5233
all 5234
all 5235
all 5236
all 5237
all 5238
= 4669 3023
imp 5240 89
imp 2668 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 2664 5246
imp 5247 89
imp 4667 5248
imp 5249 89
= 4697 2853
imp 5251 89
imp 2668 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 2664 5257
imp 5258 89
imp 4695 5259
imp 5260 89
imp 4826 4727
imp 5262 89
imp 5263 89
imp 4597 5264
imp 5265 89
imp 5266 89
imp 4716 5267
imp 5268 89
imp 5269 89
imp 4815 5270
imp 5271 89
imp 5272 89
imp 4588 5273
imp 5274 89
imp 4299 5275
imp 3953 5276
imp 4585 5277
imp 5261 5278
imp 4800 5279
imp 5250 5280
imp 4666 5281
all 5282
all 5283
all 5284
all 5285
all 5286
all 5287
= 4683 3188
imp 5289 89
imp 2668 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 2664 5295
imp 5296 89
imp 4681 5297
imp 5298 89
imp 1446 3438
imp 2550 4713
imp 2544 5301
imp 2543 5302
imp 5303 4830
imp 5304 89
imp 5305 89
imp 4720 5306
imp 5307 89
imp 5308 89
imp 4819 5309
imp 5310 89
imp 5311 89
imp 5300 5312
imp 5313 89
imp 5314 89
imp 4711 5315
imp 5316 89
imp 4299 5317
imp 3953 5318
imp 4585 5319
imp 4708 5320
imp 5299 5321
imp 4680 5322
imp 4778 5323
all 5324
all 5325
all 5326
all 5327
all 5328
all 5329
all 5330
spec 5331 1416 2656
spec 5288 935 5332
spec 5239 17 5333
spec 5178 112 5334
spec 5111 359 5335
spec 5055 1 5336
spec 4997 5 5337
spec 4939 127 5338
mp 3685 5339 2656
mp 3634 5340 2656
mp 3648 5341 2656
imp 191 2659
+ 970 1
= 5344 1648
imp 5345 89
imp 336 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 223 5351
imp 5352 89
imp 5343 5353
imp 5354 89
= 4638 3660
imp 5356 89
all 5357
imp 5358 89
+ 3665 935
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 5367 89
imp 3655 5368
imp 5369 89
imp 5370 89
imp 466 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
+ 1417 1
= 5380 3696
imp 5381 89
all 5382
imp 5383 89
+ 3701 1416
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
imp 5392 89
imp 3692 5393
imp 5394 89
imp 5395 89
imp 466 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 380 3696
imp 5405 89
all 5406
imp 5407 89
+ 3701 112
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5408 5414
imp 5415 89
imp 5416 89
imp 3692 5417
imp 5418 89
imp 5419 89
imp 466 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
= 757 1
imp 5428 5429
imp 5404 5430
= 358 3851
imp 5432 89
all 5433
imp 5434 89
+ 3856 127
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5443 89
imp 3847 5444
imp 5445 89
imp 5446 89
imp 466 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
= 380 3851
imp 5456 89
all 5457
imp 5458 89
+ 3856 112
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 3847 5468
imp 5469 89
imp 5470 89
imp 466 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 104
imp 5455 5480
all 5481
imp 1162 1410
all 5483
all 5484
imp 5485 1233
imp 5486 89
imp 5487 89
imp 466 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5485 1197
imp 5497 89
imp 5498 89
imp 466 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 104
imp 5496 5508
all 5509
all 5510
spec 1249 450 2656
spec 5511 1416 5512
spec 5482 750 5513
spec 5431 935 5514
mp 5379 5515 2656
mp 3685 5516 2656
subst 5355 750 935 5517 2656
mp 4906 5342 5518
mp 2739 5519 2656
mp 3596 5520 2656
mp 4892 5521 2656
mp 2807 4874 5522
mp 2760 2656 5523
intro 5524
gen 5525
mp 2741 2758 5526
intro 5527
dne 5528
mp 2759 2656 5529
intro 5530
gen 5531
mp 2741 2758 5532
intro 5533
dne 5534
mp 2727 2656 5535
intro 5536
gen 5537
mp 2725 2726 5538
intro 5539
dne 5540
mp 2700 2656 5541
intro 5542
gen 5543
mp 2683 2699 5544
intro 5545
dne 5546
intro 5547
intro 5548
intro 5549
intro 5550
intro 5551
intro 5552
gen 5553
gen 5554
gen 5555
gen 5556
gen 5557
gen 5558
gen 5559
mp 1850 2658 5560
intro 5561
intro 5562
gen 5563
gen 5564
gen 5565
gen 5566
gen 5567
gen 5568
gen 5569
gen 5570
intro 5571
mp 2617 2656 2656
intro 5573
intro 5574
mp 2619 2656 5575
intro 5576
dne 5577
mp 2614 2656 2656
intro 5579
intro 5580
mp 2616 5578 5581
intro 5582
dne 5583
mp 2611 2656 2656
intro 5585
intro 5586
mp 2613 5584 5587
intro 5588
dne 5589
mp 2608 2656 2656
intro 5591
intro 5592
mp 2610 5590 5593
intro 5594
dne 5595
mp 2605 2656 2656
intro 5597
intro 5598
mp 2607 5596 5599
intro 5600
dne 5601
mp 2544 5602 2656
mp 2543 5603 2656
mp 2550 5604 2656
mp 2556 5605 2656
refl 1
law 5607
subst 1748 1 750 5606 5608
mp 2578 2656 2656
intro 5610
intro 5611
mp 2580 2656 5612
intro 5613
dne 5614
mp 2575 2656 2656
intro 5616
intro 5617
mp 2577 5615 5618
intro 5619
dne 5620
mp 2572 2656 2656
intro 5622
intro 5623
mp 2574 5621 5624
intro 5625
dne 5626
mp 2569 2656 2656
intro 5628
intro 5629
mp 2571 5627 5630
intro 5631
dne 5632
mp 2566 2656 2656
intro 5634
intro 5635
mp 2568 5633 5636
intro 5637
dne 5638
mp 2543 5639 2656
mp 2544 5640 2656
mp 2556 5641 2656
mp 2550 5642 2656
subst 402 750 1 5609 5643
intro 5644
imp 614 1766
imp 848 5646
spec 214 17 2656
spec 5647 51 5648
mp 1953 5649 2656
= 0 17
imp 5651 89
= 2 112
imp 5653 89
all 5654
imp 5655 89
imp 2531 89
imp 5657 223
imp 97 5658
spec 210 0 2656
spec 5659 17 5660
spec 97 17 2656
mp 5656 5661 5662
refl 0
law 5664
subst 191 0 17 2656 5665
mp 268 2656 5666
intro 5667
mp 5652 5663 5668
mp 274 5650 5669
mp 2550 5645 5670
mp 104 2656 5671
intro 5672
mp 2595 2656 2656
intro 5674
intro 5675
mp 2610 5590 5676
intro 5677
dne 5678
mp 2544 5679 2656
mp 2543 5680 2656
mp 268 5681 2656
mp 2556 5682 2656
subst 1748 1 757 5683 5608
mp 2561 2656 2656
intro 5685
intro 5686
mp 2568 5633 5687
intro 5688
dne 5689
mp 2543 5690 2656
mp 2544 5691 2656
mp 2556 5692 2656
mp 268 5693 2656
subst 402 757 1 5684 5694
mp 104 2656 5695
intro 5696
mp 2769 5673 5697
intro 5698
dne 5699
intro 5700
= 2244 5
imp 5702 89
all 5703
imp 5704 89
= 127 1
imp 2296 5706
imp 5705 5707
spec 214 112 2656
spec 5708 51 5709
mp 2008 5710 2656
= 0 112
imp 5712 89
= 2 127
imp 5714 89
all 5715
imp 5716 89
spec 5659 112 5660
spec 97 112 2656
mp 5717 5718 5719
subst 191 0 112 2656 5665
mp 1328 2656 5721
intro 5722
mp 5713 5720 5723
mp 610 5711 5724
mp 2556 5701 5725
mp 104 2656 5726
intro 5727
mp 2600 2656 2656
intro 5729
intro 5730
mp 2607 5596 5731
intro 5732
dne 5733
mp 2544 5734 2656
mp 2543 5735 2656
mp 2550 5736 2656
mp 1328 5737 2656
subst 1748 1 902 5738 5608
mp 2555 2656 2656
intro 5740
intro 5741
mp 2571 5627 5742
intro 5743
dne 5744
mp 2543 5745 2656
mp 2544 5746 2656
mp 1328 5747 2656
mp 2550 5748 2656
subst 402 902 1 5739 5749
intro 5750
mp 2550 5751 5670
mp 104 2656 5752
intro 5753
mp 2590 2656 2656
intro 5755
intro 5756
mp 2613 5584 5757
intro 5758
dne 5759
mp 2544 5760 2656
mp 2543 5761 2656
mp 268 5762 2656
mp 1328 5763 2656
subst 1748 1 935 5764 5608
mp 2549 2656 2656
intro 5766
intro 5767
mp 2574 5621 5768
intro 5769
dne 5770
mp 2543 5771 2656
mp 2544 5772 2656
mp 1328 5773 2656
mp 268 5774 2656
subst 402 935 1 5765 5775
mp 104 2656 5776
intro 5777
mp 2769 5754 5778
intro 5779
dne 5780
mp 104 2656 5781
intro 5782
mp 2770 5728 5783
intro 5784
dne 5785
mp 104 2656 5786
intro 5787
mp 2583 2656 2656
intro 5789
intro 5790
mp 2619 2656 5791
intro 5792
dne 5793
mp 1446 5794 2656
subst 1748 1 2540 5795 5608
mp 2542 2656 2656
intro 5797
intro 5798
mp 2577 5615 5799
intro 5800
dne 5801
mp 1446 5802 2656
subst 402 2540 1 5796 5803
mp 104 2656 5804
intro 5805
mp 2544 5788 5806
intro 5807
dne 5808
mp 104 2656 5809
intro 5810
mp 2585 2656 2656
intro 5812
intro 5813
mp 2616 5578 5814
intro 5815
dne 5816
mp 1445 5817 2656
subst 1748 1 2537 5818 5608
mp 2539 2656 2656
intro 5820
intro 5821
mp 2580 2656 5822
intro 5823
dne 5824
mp 1445 5825 2656
subst 402 2537 1 5819 5826
mp 104 2656 5827
intro 5828
mp 2543 5811 5829
intro 5830
dne 5831
intro 5832
intro 5833
intro 5834
intro 5835
gen 5836
gen 5837
gen 5838
gen 5839
gen 5840
gen 5841
gen 5842
gen 5843
gen 5844
gen 5845
mp 2634 5572 5846
intro 5847
imp 336 2535
all 5849
all 5850
= 7 6
imp 5852 89
all 5853
imp 5854 89
= 7 168
imp 5856 89
all 5857
imp 5858 89
imp 5859 2535
spec 5850 193 2656
spec 5860 1 5861
spec 92 193 2656
mp 5855 5862 5863
gen 5864
intro 5865
all 5860
imp 5850 5867
all 5868
= 7 0
imp 5870 89
all 5871
imp 5872 89
imp 5873 2535
all 5874
ind 5850
spec 181 1 2656
imp 97 186
imp 470 5878
= 380 5
imp 5880 89
all 5881
imp 5882 89
imp 108 5883
imp 2321 5884
all 5885
spec 125 193 2656
spec 5886 0 5887
spec 5879 1 5888
mp 5873 5889 2656
spec 97 1 2656
mp 97 5890 5891
mp 180 5877 5892
intro 5893
dne 5894
intro 5895
gen 5896
mp 5875 5876 5897
imp 1689 191
+ 1868 1
= 5900 112
imp 5901 89
imp 1753 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 1695 5907
imp 5908 89
imp 5899 5909
imp 5910 89
imp 5911 89
all 5912
= 254 127
imp 5914 89
imp 253 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 301 5920
imp 5921 89
imp 297 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
spec 309 5 2656
spec 5927 450 5928
= 112 17
= 1 127
imp 1689 5931
= 1754 359
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 1753 5937
imp 5938 89
imp 1695 5939
imp 5940 89
imp 5932 5941
imp 5942 89
imp 5943 89
all 5944
= 1 359
imp 269 5946
= 337 750
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 336 5952
imp 5953 89
imp 301 5954
imp 5955 89
imp 5947 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
spec 352 112 2656
spec 5961 450 5962
= 127 112
= 359 127
= 750 1
* 450 112
+ 5967 5
* 450 127
+ 5969 17
= 5970 1
* 450 17
+ 5972 1
imp 1689 268
+ 5967 1
= 5975 359
imp 5976 89
imp 1753 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 1695 5982
imp 5983 89
imp 5974 5984
imp 5985 89
imp 1689 1328
+ 5969 1
= 5988 750
imp 5989 89
imp 1753 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 1695 5995
imp 5996 89
imp 5987 5997
imp 5998 89
imp 1689 5946
= 1754 750
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 1753 6005
imp 6006 89
imp 1695 6007
imp 6008 89
imp 6000 6009
imp 6010 89
imp 6011 5976
imp 5999 6012
imp 1689 269
= 5973 757
imp 6015 89
imp 1753 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 1695 6021
imp 6022 89
imp 6014 6023
imp 6024 89
= 5900 750
imp 4932 6026
imp 6025 6027
all 6028
imp 268 2591
= 314 902
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 253 6035
imp 6036 89
imp 274 6037
imp 6038 89
imp 6030 6039
imp 6040 89
= 254 757
imp 6041 6042
imp 1838 6043
all 6044
all 6045
spec 425 127 2656
spec 6046 450 6047
spec 6029 17 6048
spec 6013 1 6049
mp 5986 6050 2656
mp 5943 6051 2656
= 3533 5968
= 1457 1469
imp 6054 89
imp 1455 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 1451 6060
imp 6061 89
imp 1447 6062
imp 6063 89
= 280 1416
imp 6065 89
imp 278 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 274 6071
imp 6072 89
imp 270 6073
imp 6074 89
imp 6075 1767
imp 1827 6076
imp 1712 6077
imp 6064 6078
imp 1803 6079
all 6080
all 6081
all 6082
all 6083
all 6084
all 6085
all 6086
= 1457 1390
imp 6088 89
imp 1455 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 1451 6094
imp 6095 89
imp 1447 6096
imp 6097 89
imp 6098 1841
imp 1803 6099
all 6100
all 6101
all 6102
all 6103
all 6104
all 6105
all 6106
imp 6107 5706
= 358 750
imp 6109 89
all 6110
imp 6111 89
imp 1455 2535
spec 6113 112 2656
all 5990
imp 6115 89
= 358 5969
imp 6117 89
all 6118
imp 6119 89
* 450 359
= 1589 6121
imp 6122 89
all 6123
imp 6124 89
+ 6121 1
= 6126 5
imp 6127 89
all 6128
imp 6129 89
= 1589 5
imp 6131 89
all 6132
imp 6133 89
imp 6130 6134
imp 6125 6135
= 1477 17
imp 6137 89
all 6138
imp 6139 89
= 1477 5
imp 6141 89
all 6142
imp 6143 89
imp 108 6144
imp 6140 6145
all 6146
spec 125 231 2656
spec 6147 5967 6148
spec 6136 359 6149
* 51 127
s 6151
+ 6152 1
= 6153 5969
imp 6154 89
all 6155
imp 6156 89
= 358 6152
imp 6158 89
all 6159
imp 6160 89
* 51 359
s 6162
= 1589 6163
imp 6164 89
all 6165
imp 6166 89
+ 6163 1
= 6168 5
imp 6169 89
all 6170
imp 6171 89
imp 6172 6134
imp 6167 6173
* 51 112
s 6175
spec 6147 6176 6148
spec 6174 5967 6177
= 231 6176
= 357 1
imp 6180 6134
spec 110 231 2656
spec 6181 6176 6182
+ 51 112
= 1 6152
= 6152 1
+ 112 51
+ 1 127
= 128 6188
spec 15 112 2656
spec 6189 51 6190
+ 127 51
= 1 6192
= 6192 1
+ 112 0
s 6195
+ 127 0
s 6197
= 6198 193
add0 112
law 6200
refl 6196
law 6202
subst 6199 6195 112 6201 6203
addS 112 0
law 6205
subst 6194 6196 231 6204 6206
refl 6187
law 6208
subst 6193 6187 231 6207 6209
= 6152 193
spec 56 112 2656
refl 6176
law 6213
subst 6211 6175 112 6212 6214
subst 6186 231 6187 6210 6215
subst 6186 6187 6184 6191 6216
subst 6185 6176 6184 6217 6214
subst 6180 6187 6184 6191 6210
subst 6180 6184 6176 6218 6219
mp 6179 6183 6220
mp 6161 6178 6221
= 5988 5969
imp 6223 89
all 6224
imp 6225 89
= 6168 6121
imp 6227 89
all 6228
imp 6229 89
imp 6130 6172
imp 6230 6231
* 51 750
s 6233
+ 6234 1
= 6235 17
imp 6236 89
all 6237
imp 6238 89
= 6235 5
imp 6240 89
all 6241
imp 6242 89
imp 108 6243
imp 6239 6244
all 6245
spec 125 6176 2656
spec 6246 5967 6247
spec 6232 5967 6248
= 128 127
imp 6250 89
all 6251
imp 6252 89
= 6168 1868
imp 6254 89
all 6255
imp 6256 89
imp 5705 6257
imp 2230 6258
imp 2417 6259
* 51 17
s 6261
+ 6262 1
= 6263 1868
imp 6264 89
all 6265
imp 6266 89
imp 108 6267
imp 301 6268
imp 2417 6269
all 6270
= 6263 148
imp 6272 89
all 6273
imp 6274 89
imp 108 6275
imp 301 6276
imp 1949 6277
all 6278
all 6279
spec 442 51 2656
spec 6280 450 6281
spec 6271 112 6282
spec 6260 112 6283
spec 92 450 2656
mp 2417 6284 6285
mp 610 6286 5724
spec 92 112 2656
mp 6253 6287 6288
mp 6157 6249 6289
= 5967 5967
= 5969 1
imp 6292 6130
spec 110 5967 2656
spec 6293 5967 6294
refl 5967
law 6296
mp 6291 6295 6297
mp 6226 6290 6298
mp 6157 6222 6299
mp 6120 6150 6300
= 5900 757
imp 6302 89
imp 1753 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 1695 6308
imp 6309 89
imp 5899 6310
imp 6311 89
all 6303
imp 6313 89
imp 6312 6314
= 254 902
imp 6316 89
imp 253 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 301 6322
imp 6323 89
imp 297 6324
imp 6325 89
all 6317
imp 6327 89
imp 6326 6328
all 6329
spec 448 359 2656
spec 6330 450 6331
spec 6315 112 6332
mp 5999 6333 2656
mp 6116 6301 6334
mp 6112 2656 6335
intro 6336
refl 112
law 6338
subst 5931 112 0 2656 6339
= 0 359
imp 6341 89
= 2 750
imp 6343 89
all 6344
imp 6345 89
spec 5659 359 5660
spec 97 359 2656
mp 6346 6347 6348
subst 191 0 359 2656 5665
mp 1445 2656 6350
intro 6351
mp 6342 6349 6352
subst 1455 0 112 6340 6353
mp 6112 2656 6354
intro 6355
mp 2770 6337 6356
intro 6357
dne 6358
mp 6112 6114 6359
spec 6108 17 6360
+ 51 1469
= 169 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 1410
all 6367
all 6368
+ 51 935
s 6370
* 6371 5
s 6372
= 1415 6373
imp 6374 89
all 6375
imp 6376 89
* 1 6373
+ 6378 902
= 17 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6377 6384
imp 6385 89
imp 6386 89
imp 6369 6387
imp 6388 89
imp 6389 89
imp 466 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
= 1589 6373
imp 6399 89
all 6400
imp 6401 89
+ 6378 359
= 17 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6402 6408
imp 6409 89
imp 6410 89
imp 6369 6411
imp 6412 89
imp 6413 89
imp 466 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 1768
imp 1712 6423
imp 1688 6424
imp 6398 6425
all 6426
all 6427
all 6428
all 6429
all 6430
all 6431
all 6432
imp 1864 1410
all 6434
all 6435
s 450
+ 6437 1
= 6438 1869
imp 6439 89
all 6440
imp 6441 89
+ 1874 450
= 17 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
imp 6450 89
imp 6436 6451
imp 6452 89
imp 6453 89
imp 466 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 1689 1446
= 6126 757
imp 6464 89
imp 1753 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 1695 6470
imp 6471 89
imp 6463 6472
imp 6473 89
imp 6026 89
imp 1753 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 1695 6480
imp 6481 89
imp 5899 6482
imp 6483 89
= 1457 3623
imp 6485 89
imp 1455 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 1451 6491
imp 6492 89
imp 1447 6493
imp 6494 89
= 280 1648
imp 6496 89
imp 278 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 274 6502
imp 6503 89
imp 270 6504
imp 6505 89
imp 6506 1767
imp 6422 6507
imp 1712 6508
imp 6495 6509
imp 6398 6510
all 6511
all 6512
all 6513
all 6514
all 6515
all 6516
all 6517
imp 6518 6107
imp 6484 6519
imp 6474 6520
imp 6462 6521
= 5973 902
imp 6523 89
imp 1753 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 1695 6529
imp 6530 89
imp 6014 6531
imp 6532 89
= 1457 1639
imp 6534 89
imp 1455 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 1451 6540
imp 6541 89
imp 1447 6542
imp 6543 89
= 280 3623
imp 6545 89
imp 278 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 274 6551
imp 6552 89
imp 270 6553
imp 6554 89
imp 6555 1767
imp 6422 6556
imp 1712 6557
imp 6544 6558
imp 6398 6559
all 6560
all 6561
all 6562
all 6563
all 6564
all 6565
all 6566
imp 6567 1850
imp 6312 6568
imp 6533 6569
imp 6462 6570
all 6571
= 1589 1869
imp 6573 89
all 6574
imp 6575 89
+ 1874 359
= 17 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6576 6582
imp 6583 89
imp 6584 89
imp 6436 6585
imp 6586 89
imp 6587 89
imp 466 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
= 280 935
imp 6597 89
imp 278 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 274 6603
imp 6604 89
imp 270 6605
imp 6606 89
= 1070 902
imp 6608 89
imp 278 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 274 6614
imp 6615 89
imp 1069 6616
imp 6617 89
= 1457 2761
imp 6619 89
imp 1455 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 1451 6625
imp 6626 89
imp 1447 6627
imp 6628 89
= 280 1639
imp 6630 89
imp 278 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 274 6636
imp 6637 89
imp 270 6638
imp 6639 89
imp 6640 1767
imp 6422 6641
imp 1712 6642
imp 6629 6643
imp 6398 6644
all 6645
all 6646
all 6647
all 6648
all 6649
all 6650
all 6651
imp 6652 1850
imp 6618 6653
imp 6607 6654
imp 6596 6655
all 6656
all 6657
= 1070 935
imp 6659 89
imp 278 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 274 6665
imp 6666 89
imp 1069 6667
imp 6668 89
= 1457 2765
imp 6670 89
imp 1455 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 1451 6676
imp 6677 89
imp 1447 6678
imp 6679 89
= 280 2761
imp 6681 89
imp 278 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 274 6687
imp 6688 89
imp 270 6689
imp 6690 89
imp 6691 1767
imp 1736 6692
imp 1712 6693
imp 6680 6694
imp 1677 6695
all 6696
all 6697
all 6698
all 6699
all 6700
all 6701
all 6702
imp 6703 1850
imp 6669 6704
imp 6075 6705
imp 1616 6706
all 6707
all 6708
all 6709
= 280 1469
imp 6711 89
imp 278 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 274 6717
imp 6718 89
imp 270 6719
imp 6720 89
= 1457 2771
imp 6722 89
imp 1455 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 1451 6728
imp 6729 89
imp 1447 6730
imp 6731 89
imp 6732 1770
imp 1677 6733
all 6734
all 6735
all 6736
all 6737
all 6738
all 6739
all 6740
imp 6741 1850
imp 1638 6742
imp 6721 6743
imp 1616 6744
all 6745
all 6746
all 6747
all 6748
spec 1859 359 2656
spec 6749 127 6750
spec 6710 51 6751
spec 6658 450 6752
spec 6572 112 6753
spec 6522 17 6754
spec 1894 450 2656
mp 6462 6755 6756
mp 5999 6757 2656
mp 5986 6758 2656
imp 1827 6507
imp 1712 6760
imp 6495 6761
imp 1803 6762
all 6763
all 6764
all 6765
all 6766
all 6767
all 6768
spec 6769 219 2656
gen 6770
mp 6433 6759 6771
mp 6087 6361 6772
subst 5931 112 17 6773 6339
= 5975 5968
= 51 0
imp 6776 1446
= 219 51
imp 6778 89
all 6779
imp 6780 89
= 7 51
imp 6782 89
all 6783
imp 6784 89
+ 6162 1
= 6786 359
imp 6787 89
imp 6785 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6781 6793
imp 6794 89
imp 6777 6795
imp 6796 89
imp 470 1410
all 6798
all 6799
imp 6800 509
imp 6801 89
imp 6802 89
imp 466 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6776 1445
+ 6233 1
= 6813 750
imp 6814 89
imp 6785 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6781 6820
imp 6821 89
imp 6812 6822
imp 6823 89
imp 6776 2659
* 51 757
+ 6826 1
= 6827 757
imp 6828 89
imp 6785 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6781 6834
imp 6835 89
imp 6825 6836
imp 6837 89
imp 6011 402
imp 6824 6839
imp 6811 6840
imp 4108 6841
imp 6838 6842
imp 6811 6843
imp 6776 2701
* 51 902
+ 6846 1
= 6847 902
imp 6848 89
imp 6785 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6781 6854
imp 6855 89
imp 6845 6856
imp 6857 89
= 112 757
imp 1689 6859
= 1701 902
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 1699 6865
imp 6866 89
imp 1695 6867
imp 6868 89
imp 6860 6869
imp 6870 89
imp 6776 269
+ 6261 1
= 6873 757
imp 6874 89
imp 6785 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6781 6880
imp 6881 89
imp 6872 6882
imp 6883 89
imp 6884 1767
imp 6811 6885
imp 6871 6886
imp 6858 6887
imp 6811 6888
all 6889
imp 6776 3180
* 51 935
+ 6892 1
= 6893 935
imp 6894 89
imp 6785 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6781 6900
imp 6901 89
imp 6891 6902
imp 6903 89
= 127 902
imp 1689 6905
= 4881 935
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 4880 6911
imp 6912 89
imp 1695 6913
imp 6914 89
imp 6906 6915
imp 6916 89
= 1589 453
imp 6918 89
all 6919
imp 6920 89
+ 458 359
= 17 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6921 6927
imp 6928 89
imp 6929 89
imp 6800 6930
imp 6931 89
imp 6932 89
imp 466 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 1765 5706
imp 1838 6942
imp 6941 6943
imp 6917 6944
imp 6904 6945
imp 6811 6946
all 6947
all 6948
imp 6776 3597
* 51 1416
+ 6951 1
= 6952 1416
imp 6953 89
imp 6785 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6781 6959
imp 6960 89
imp 6950 6961
imp 6962 89
= 112 935
imp 1689 6964
= 1701 1416
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 1699 6970
imp 6971 89
imp 1695 6972
imp 6973 89
imp 6965 6974
imp 6975 89
imp 6607 1767
imp 6941 6977
imp 6976 6978
imp 6963 6979
imp 6811 6980
all 6981
all 6982
all 6983
= 6786 1469
imp 6985 89
imp 6785 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6781 6991
imp 6992 89
imp 6777 6993
imp 6994 89
imp 6941 6076
imp 1712 6996
imp 6995 6997
imp 6811 6998
all 6999
all 7000
all 7001
all 7002
= 1415 453
imp 7004 89
all 7005
imp 7006 89
+ 458 902
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 7015 89
imp 6800 7016
imp 7017 89
imp 7018 89
imp 466 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 6721 1767
imp 6941 7028
imp 1712 7029
imp 6098 7030
imp 7027 7031
all 7032
all 7033
all 7034
all 7035
all 7036
imp 1827 1768
imp 1712 7038
imp 1688 7039
imp 1803 7040
all 7041
all 7042
all 7043
all 7044
all 7045
all 7046
spec 7047 0 2656
spec 7037 51 7048
spec 7003 359 7049
spec 6984 5 7050
spec 6949 51 7051
spec 6890 127 7052
spec 6844 1 7053
spec 520 450 2656
mp 6811 7054 7055
+ 6162 0
= 7057 359
imp 7058 89
imp 6781 7059
imp 7060 89
imp 6817 6838
+ 452 1
= 7063 757
imp 7064 89
imp 6785 7065
imp 7066 89
= 6873 902
imp 7068 89
imp 6785 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 6781 7074
imp 7075 89
imp 6872 7076
imp 7077 89
imp 7067 7078
all 7079
imp 6319 6607
all 7081
all 7082
spec 295 359 2656
spec 7083 51 7084
spec 7080 359 7085
spec 7062 0 7086
spec 229 0 2656
mp 6781 2656 7088
+ 6233 0
= 7090 1
+ 359 0
add0 359
law 7093
+ 1 0
= 7090 7095
spec 56 359 2656
refl 7057
law 7098
subst 7096 6162 359 7097 7099
subst 7091 7092 359 7094 7100
mp 7058 7089 7101
intro 7102
mp 7061 7087 7103
mp 6824 7056 7104
mp 4121 7105 2656
mp 6811 7106 7055
+ 6151 0
= 7108 127
imp 7109 89
imp 6781 7110
imp 7111 89
imp 6790 6824
= 7063 750
imp 7114 89
imp 6785 7115
imp 7116 89
imp 7117 6884
all 7118
imp 6042 89
imp 253 7120
imp 7121 89
imp 7122 1838
all 7123
all 7124
spec 295 127 2656
spec 7125 51 7126
spec 7119 127 7127
spec 7113 0 7128
= 7057 1
add0 127
law 7131
= 7057 7095
spec 56 127 2656
refl 7108
law 7135
subst 7133 6151 127 7134 7136
subst 7130 6197 127 7132 7137
mp 7109 7089 7138
intro 7139
mp 7112 7129 7140
mp 6797 7107 7141
mp 5943 7142 2656
refl 5
law 7144
subst 331 5 1 7143 7145
refl 5973
law 7147
subst 6775 1 5 7146 7148
subst 6053 17 112 6774 7149
subst 5971 5973 127 6052 7150
= 1 5970
imp 4932 5989
imp 6474 7153
imp 4965 6302
imp 6533 7155
all 7156
imp 268 2596
= 314 935
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 253 7163
imp 7164 89
imp 274 7165
imp 7166 89
imp 7158 7167
imp 7168 89
imp 7169 6316
imp 6607 7170
all 7171
all 7172
spec 425 359 2656
spec 7173 450 7174
spec 7157 112 7175
spec 7154 5 7176
mp 5999 7177 2656
mp 4121 7178 2656
refl 5968
law 7180
subst 7152 5968 359 7179 7181
subst 5966 5968 127 7151 7182
mp 5965 2656 7183
intro 7184
gen 7185
mp 5945 5963 7186
intro 7187
dne 7188
mp 5964 2656 7189
intro 7190
gen 7191
mp 5945 5963 7192
intro 7193
dne 7194
mp 5930 2656 7195
intro 7196
gen 7197
mp 5913 5929 7198
intro 7199
dne 7200
mp 37 2656 7201
intro 7202
gen 7203
mp 5913 5929 7204
intro 7205
dne 7206
mp 104 2656 7207
intro 7208
spec 2532 1 2656
= 1457 902
imp 7211 89
imp 1455 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 1451 7217
imp 7218 89
imp 1447 7219
imp 7220 89
imp 1827 6977
imp 1712 7222
imp 7221 7223
imp 1803 7224
all 7225
all 7226
all 7227
all 7228
all 7229
all 7230
all 7231
subst 7232 5 0 2656 2656
mp 2530 7210 7233
subst 402 0 1 7234 2656
mp 104 2656 7235
intro 7236
mp 2408 7209 7237
intro 7238
dne 7239
intro 7240
gen 7241
intro 7242
imp 278 2535
spec 7244 1 2656
imp 121 186
imp 952 7246
spec 5886 5 5887
spec 7247 17 7248
mp 336 7249 2656
spec 3530 17 3531
mp 799 7251 2656
mp 625 7250 7252
mp 253 7245 7253
intro 7254
gen 7255
mp 5850 7243 7256
intro 7257
gen 7258
intro 7259
gen 7260
mp 5869 5898 7261
mp 5851 5866 7262
mp 2536 5848 7263
intro 7264
spec 2481 1 2656
= 169 935
imp 7267 89
all 7268
imp 7269 89
imp 7270 1410
all 7271
all 7272
s 757
* 7274 5
s 7275
= 380 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 112
= 17 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
imp 7273 7290
imp 7291 89
imp 7292 89
imp 466 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 2431 89
all 7304
imp 7305 89
spec 1047 450 2656
spec 7306 112 7307
imp 2507 89
all 7309
imp 7310 89
spec 309 0 2656
spec 7311 1 7312
imp 1765 89
all 7314
spec 352 1 2656
spec 351 450 7316
= 1754 0
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 1753 7322
imp 7323 89
imp 1695 7324
imp 7325 89
imp 5899 7326
imp 7327 89
imp 7328 191
spec 2495 450 2656
spec 7329 1 7330
imp 1689 104
= 3533 5
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 3525 7337
imp 7338 89
imp 1695 7339
imp 7340 89
imp 7332 7341
imp 7342 89
= 280 0
imp 7344 89
imp 278 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 274 7350
imp 7351 89
imp 270 7352
imp 7353 89
imp 1328 191
= 396 0
imp 7356 89
imp 394 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 610 7362
imp 7363 89
imp 7355 7364
imp 7365 89
imp 7366 191
spec 2509 17 2656
spec 7367 5 7368
mp 7354 7369 2656
subst 7343 5 0 7370 2656
mp 7328 7331 7371
= 1477 1419
imp 7373 89
all 7374
imp 7375 89
+ 1424 750
= 17 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 7384 89
imp 1413 7385
imp 7386 89
imp 7387 89
imp 466 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
= 1507 0
imp 7397 89
imp 394 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 610 7403
imp 7404 89
imp 1506 7405
imp 7406 89
= 5 17
imp 1689 7408
= 3533 112
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 3525 7414
imp 7415 89
imp 1695 7416
imp 7417 89
imp 7409 7418
imp 7419 89
= 4669 935
imp 7421 89
imp 2668 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 2664 7427
imp 7428 89
imp 4667 7429
imp 7430 89
imp 6011 104
imp 7431 7432
imp 4778 7433
imp 7420 7434
imp 7407 7435
imp 7396 7436
= 169 1648
imp 7438 89
all 7439
imp 7440 89
imp 7441 1410
all 7442
all 7443
+ 7274 1
s 1469
* 7446 5
s 7447
= 7445 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 757
= 17 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
imp 7461 89
imp 7444 7462
imp 7463 89
imp 7464 89
imp 466 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 1446 1328
= 7 750
imp 7475 89
all 7476
imp 7477 89
+ 1358 1
= 7479 0
imp 7480 89
imp 7478 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 2230 7486
imp 7487 89
imp 7474 7488
imp 7489 89
= 17 112
imp 1689 7491
= 3779 127
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 3778 7497
imp 7498 89
imp 1695 7499
imp 7500 89
imp 7492 7501
imp 7502 89
= 5380 7448
imp 7504 89
all 7505
imp 7506 89
+ 7453 1416
= 17 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7507 7513
imp 7514 89
imp 7515 89
imp 7444 7516
imp 7517 89
imp 7518 89
imp 466 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 2701 269
+ 2537 1
= 7529 1416
imp 7530 89
imp 2710 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 2706 7536
imp 7537 89
imp 7528 7538
imp 7539 89
imp 1765 402
imp 7540 7541
imp 7527 7542
imp 7503 7543
imp 7490 7544
imp 7473 7545
all 7546
= 169 3623
imp 7548 89
all 7549
imp 7550 89
imp 7551 1410
all 7552
all 7553
* 3656 5
s 7555
= 1415 7556
imp 7557 89
all 7558
imp 7559 89
* 1 7556
+ 7561 902
= 17 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7560 7567
imp 7568 89
imp 7569 89
imp 7554 7570
imp 7571 89
imp 7572 89
imp 466 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
= 1589 7556
imp 7582 89
all 7583
imp 7584 89
+ 7561 359
= 17 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7585 7591
imp 7592 89
imp 7593 89
imp 7554 7594
imp 7595 89
imp 7596 89
imp 466 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 7028
imp 1712 7606
imp 2521 7607
imp 7581 7608
all 7609
all 7610
= 4669 0
imp 7612 89
imp 2668 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 2664 7618
imp 7619 89
imp 4667 7620
imp 7621 89
= 1589 3660
imp 7623 89
all 7624
imp 7625 89
+ 3665 359
= 17 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 7634 89
imp 3655 7635
imp 7636 89
imp 7637 89
imp 466 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 1768
imp 3940 7647
imp 7622 7648
imp 5379 7649
all 7650
all 7651
all 7652
imp 2701 1446
* 902 359
+ 7655 1
= 7656 0
imp 7657 89
imp 2710 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 2706 7663
imp 7664 89
imp 7654 7665
imp 7666 89
= 1589 3696
imp 7668 89
all 7669
imp 7670 89
+ 3701 359
= 17 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
imp 7679 89
imp 3692 7680
imp 7681 89
imp 7682 89
imp 466 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 6507
imp 1712 7692
imp 7667 7693
imp 5404 7694
all 7695
all 7696
all 7697
all 7698
= 1415 3851
imp 7700 89
all 7701
imp 7702 89
+ 3856 902
= 17 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7703 7709
imp 7710 89
imp 7711 89
imp 3847 7712
imp 7713 89
imp 7714 89
imp 466 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
= 1589 3851
imp 7724 89
all 7725
imp 7726 89
+ 3856 359
= 17 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7727 7733
imp 7734 89
imp 7735 89
imp 3847 7736
imp 7737 89
imp 7738 89
imp 466 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 6556
imp 1712 7748
imp 2521 7749
imp 7723 7750
all 7751
all 7752
all 7753
all 7754
all 7755
imp 1827 6641
imp 1712 7757
imp 2521 7758
imp 1803 7759
all 7760
all 7761
all 7762
all 7763
all 7764
all 7765
spec 7766 750 2656
spec 7756 17 7767
spec 7699 5 7768
spec 7653 1 7769
spec 7611 359 7770
spec 7547 127 7771
spec 7437 112 7772
mp 1827 7773 2656
mp 7354 7774 2656
mp 1765 7775 2656
mp 1803 7776 2656
mp 7221 7777 2656
mp 1712 7778 2656
subst 1748 1 112 7779 5608
subst 5706 1 0 7372 7780
mp 1328 2656 7781
intro 7782
gen 7783
mp 7315 7317 7784
intro 7785
dne 7786
mp 268 2656 7787
intro 7788
gen 7789
mp 7310 7313 7790
intro 7791
dne 7792
mp 269 2656 7793
intro 7794
gen 7795
mp 7303 7308 7796
intro 7797
dne 7798
intro 7799
intro 7800
intro 7801
gen 7802
gen 7803
gen 7804
gen 7805
mp 2480 7266 7806
subst 1748 1 0 7807 5608
intro 7808
gen 7809
mp 2533 7265 7810
intro 7811
imp 269 1900
* 17 0
+ 7814 1
= 7815 0
imp 7816 89
imp 253 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 301 7822
imp 7823 89
imp 7813 7824
imp 7825 89
= 1070 0
imp 7827 89
imp 278 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 274 7833
imp 7834 89
imp 1069 7835
imp 7836 89
imp 7837 104
imp 7354 7838
= 147 0
imp 7840 89
imp 394 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 610 7846
imp 7847 89
imp 1329 7848
imp 7849 89
imp 7366 104
imp 7850 7851
all 7852
all 7839
all 7854
spec 1086 0 2656
spec 7855 5 7856
spec 7853 1 7857
spec 7839 0 7858
mp 2507 7859 2656
intro 5665
mp 7813 2656 7861
* 5 0
+ 7863 0
= 7864 0
imp 7865 89
imp 301 7866
imp 7867 89
spec 7820 0 2656
mp 301 2656 2656
+ 7814 0
= 7871 1
+ 0 0
add0 0
law 7874
= 7871 7095
mul0 5
law 7877
refl 7864
law 7879
subst 7876 7863 0 7878 7880
subst 7872 7873 0 7875 7881
mp 7865 7870 7882
intro 7883
mp 7868 7869 7884
intro 7885
intro 7886
mp 7823 7862 7887
intro 7888
mp 7826 7860 7889
intro 7890
gen 7891
gen 7892
mp 2510 7812 7893
intro 7894
+ 70 0
= 7896 0
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 301 7901
imp 7902 89
imp 301 7903
imp 7904 89
imp 7813 7905
imp 7906 89
= 1051 0
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 952 7912
imp 7913 89
imp 274 7914
imp 7915 89
imp 270 7916
imp 7917 89
= 314 0
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 253 7923
imp 7924 89
imp 274 7925
imp 7926 89
imp 1069 7927
imp 7928 89
imp 7929 104
imp 7918 7930
= 169 127
imp 7932 89
all 7933
imp 7934 89
* 127 1
+ 7936 17
= 7937 0
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
imp 610 7944
imp 7945 89
imp 1329 7946
imp 7947 89
+ 7936 5
= 7949 0
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 278 7954
imp 7955 89
imp 610 7956
imp 7957 89
imp 7355 7958
imp 7959 89
imp 7960 104
imp 7948 7961
all 7962
all 7931
all 7964
spec 1067 0 2656
spec 7965 5 7966
spec 7963 1 7967
spec 7931 0 7968
mp 2493 7969 2656
spec 7898 0 2656
mp 7865 7971 7882
intro 7972
mp 7900 7870 7973
intro 7974
intro 7975
mp 7904 7862 7976
intro 7977
mp 7907 7970 7978
intro 7979
gen 7980
gen 7981
mp 2496 7895 7982
intro 7983
imp 2452 89
all 7985
imp 7986 89
spec 2168 450 2656
spec 7987 1 7988
spec 7306 1 7307
= 254 359
imp 7991 89
imp 253 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 301 7997
imp 7998 89
imp 297 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
spec 309 17 2656
spec 8004 1 8005
= 0 51
imp 223 5657
spec 189 0 2656
spec 8008 51 8009
mp 6781 8010 7088
= 1477 7276
imp 8012 89
all 8013
imp 8014 89
+ 7281 750
= 17 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8015 8021
imp 8022 89
imp 8023 89
imp 7273 8024
imp 8025 89
imp 8026 89
imp 466 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
= 1507 750
imp 8036 89
imp 394 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 610 8042
imp 8043 89
imp 1506 8044
imp 8045 89
imp 2739 1131
imp 8046 8047
imp 8035 8048
= 169 1416
imp 8050 89
all 8051
imp 8052 89
imp 8053 1410
all 8054
all 8055
* 1414 5
s 8057
= 7445 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 757
= 17 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
imp 8071 89
imp 8056 8072
imp 8073 89
imp 8074 89
imp 466 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 1446 269
* 359 17
+ 8085 1
= 8086 757
imp 8087 89
imp 7478 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 2230 8093
imp 8094 89
imp 8084 8095
imp 8096 89
imp 8097 2464
imp 8083 8098
all 8099
imp 1838 2464
imp 1827 8101
all 8102
all 8103
imp 2412 1328
= 8 750
imp 8106 89
all 8107
imp 8108 89
= 1477 1395
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8109 8114
imp 8115 89
imp 8116 89
imp 7301 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 2230 8122
imp 2417 8123
imp 8124 89
imp 7474 8125
imp 8126 89
imp 8127 89
imp 8105 8128
imp 8129 89
imp 1445 191
= 8 757
imp 8132 89
all 8133
imp 8134 89
= 7445 1395
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8135 8140
imp 8141 89
imp 8142 89
imp 2431 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 1451 8148
imp 2417 8149
imp 8150 89
imp 8131 8151
imp 8152 89
imp 8153 89
imp 2413 8154
imp 8155 89
imp 6607 2464
imp 1616 8157
all 8158
all 8159
all 8160
imp 8156 8161
imp 2543 8162
spec 2472 127 2656
spec 8163 112 8164
mp 2544 8165 2656
mp 8130 8166 2656
spec 8104 17 8167
spec 8100 5 8168
spec 8049 1 8169
mp 1616 8170 2656
mp 2463 8171 2656
mp 1765 8172 2656
imp 2739 191
imp 8046 8174
imp 8035 8175
imp 8097 2474
imp 8083 8177
all 8178
imp 1838 2474
imp 1827 8180
all 8181
all 8182
imp 6607 2474
imp 1616 8184
all 8185
all 8186
all 8187
spec 8188 112 2656
spec 8183 17 8189
spec 8179 5 8190
spec 8176 1 8191
mp 1616 8192 2656
mp 2463 8193 2656
mp 1765 8194 2656
subst 1748 1 0 8195 5608
subst 2531 1 51 8173 8196
mp 8007 8011 8197
mp 89 2656 8198
intro 8199
gen 8200
mp 7315 7317 8201
intro 8202
dne 8203
mp 89 2656 8204
intro 8205
gen 8206
mp 5926 8006 8207
intro 8208
dne 8209
mp 89 2656 8210
intro 8211
gen 8212
mp 7305 7990 8213
intro 8214
dne 8215
mp 89 2656 8216
intro 8217
gen 8218
mp 7986 7989 8219
intro 8220
dne 8221
intro 8222
dne 8223
intro 8224
gen 8225
mp 2482 7984 8226
intro 8227
spec 2182 1 2656
imp 552 402
imp 121 8230
spec 214 5 2656
spec 8231 51 8232
imp 1906 89
imp 2085 89
imp 8235 2128
spec 1999 51 2656
spec 8236 5 8237
= 1589 359
imp 8239 89
all 8240
imp 8241 89
spec 181 127 2656
* 112 450
+ 8244 1
= 8245 359
imp 8246 89
all 8247
imp 8248 89
= 1589 8244
imp 8250 89
all 8251
imp 8252 89
* 127 450
= 1477 8254
imp 8255 89
all 8256
imp 8257 89
+ 8254 1
= 8259 5
imp 8260 89
all 8261
imp 8262 89
imp 8263 6144
imp 8258 8264
= 7445 17
imp 8266 89
all 8267
imp 8268 89
= 7445 5
imp 8270 89
all 8271
imp 8272 89
imp 108 8273
imp 8269 8274
all 8275
* 17 450
spec 125 357 2656
spec 8276 8277 8278
spec 8265 127 8279
= 5967 1
+ 17 17
= 1 8244
= 8244 1
+ 51 51
* 17 8285
* 112 8285
= 8287 1
* 17 51
+ 8289 8289
* 112 51
+ 8291 8291
= 8292 1
+ 17 8289
+ 112 8291
= 8295 113
spec 53 17 2656
refl 8294
law 8298
subst 8296 8289 17 8297 8299
+ 1 8291
= 8292 8301
refl 8290
law 8303
subst 8302 8289 17 8297 8304
subst 8293 8294 8282 8300 8305
* 112 219
+ 8291 313
= 8307 8308
* 127 8
+ 395 7936
= 8310 8311
all 8312
spec 74 17 2656
spec 8313 51 8314
spec 8309 51 8315
subst 8288 8290 8282 8306 8316
= 8244 313
= 1 8285
= 8285 1
+ 51 0
s 8321
= 8322 193
add0 51
law 8324
refl 8322
law 8326
subst 8323 8321 51 8325 8327
addS 51 0
law 8329
subst 8320 8322 450 8328 8330
refl 8285
law 8332
subst 8319 8285 450 8331 8333
refl 8277
law 8335
subst 8318 450 8285 8334 8336
subst 8284 8286 8282 8317 8337
subst 8283 8277 8282 8338 8336
* 8285 17
* 8285 112
= 8341 1
+ 6261 6261
+ 6175 6175
= 8344 1
+ 17 6261
+ 112 6175
= 8347 113
spec 56 17 2656
refl 8346
law 8350
subst 8348 6261 17 8349 8351
+ 1 6175
= 8344 8353
refl 8343
law 8355
subst 8354 6261 17 8349 8356
subst 8345 8346 8282 8352 8357
* 8285 1
+ 55 55
= 8359 8360
+ 51 5
* 8362 1
+ 55 59
= 8363 8364
all 8365
spec 80 51 2656
spec 8366 51 8367
spec 8361 17 8368
subst 8342 8343 8282 8358 8369
= 5967 1209
refl 5972
law 8372
subst 8371 450 8285 8334 8373
subst 8281 8340 8282 8370 8374
subst 8281 8282 8277 8339 8375
= 1 5967
subst 8377 5972 8282 8375 8373
subst 8284 8282 5972 8378 8338
= 169 1414
imp 8380 89
all 8381
imp 8382 89
imp 8383 1410
all 8384
all 8385
* 359 450
s 8387
+ 8388 1
s 1001
* 8390 5
s 8391
= 8389 8392
imp 8393 89
all 8394
imp 8395 89
* 1 8392
+ 8397 8387
= 17 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8396 8403
imp 8404 89
imp 8405 89
imp 8386 8406
imp 8407 89
imp 8408 89
imp 466 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
= 358 357
imp 8418 89
all 8419
imp 8420 89
imp 2412 1446
= 380 8058
imp 8423 89
all 8424
imp 8425 89
+ 8063 112
= 17 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8426 8432
imp 8433 89
imp 8434 89
imp 8056 8435
imp 8436 89
imp 8437 89
imp 466 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 8143
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 1451 8451
imp 2417 8452
imp 8453 89
imp 1447 8454
imp 8455 89
imp 8456 89
imp 8422 8457
imp 8458 89
= 1589 360
imp 8460 89
all 8461
imp 8462 89
= 169 1478
imp 8464 89
all 8465
imp 8466 89
imp 8467 1410
all 8468
all 8469
s 7274
* 8471 5
s 8472
= 380 8473
imp 8474 89
all 8475
imp 8476 89
* 1 8473
+ 8478 112
= 17 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8477 8484
imp 8485 89
imp 8486 89
imp 8470 8487
imp 8488 89
imp 8489 89
imp 466 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 6144
imp 8463 8499
imp 8459 8500
imp 2417 8501
imp 2412 1445
= 380 1480
imp 8504 89
all 8505
imp 8506 89
+ 1485 112
= 17 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 8515 89
imp 1476 8516
imp 8517 89
imp 8518 89
imp 466 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
= 8 902
imp 8528 89
all 8529
imp 8530 89
= 1415 1395
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8531 8536
imp 8537 89
imp 8538 89
imp 8527 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 2664 8544
imp 2417 8545
imp 8546 89
imp 4667 8547
imp 8548 89
imp 8549 89
imp 8503 8550
imp 8551 89
imp 2431 8273
imp 6140 8553
imp 8552 8554
imp 2417 8555
all 8556
imp 2412 268
imp 2701 268
imp 1588 2281
imp 8560 89
imp 8561 89
imp 466 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
= 8 935
imp 8571 89
all 8572
imp 8573 89
= 4638 1395
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8574 8579
imp 8580 89
imp 8581 89
imp 8570 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 2706 8587
imp 2417 8588
imp 8589 89
imp 8559 8590
imp 8591 89
imp 8592 89
imp 8558 8593
imp 8594 89
= 1415 5
imp 8596 89
all 8597
imp 8598 89
imp 2431 8599
imp 2321 8600
imp 8595 8601
imp 2417 8602
all 8603
all 8604
= 1589 1395
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 2296 8610
imp 8611 89
imp 8612 89
imp 8570 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 610 8618
imp 2417 8619
imp 8620 89
imp 1506 8621
imp 8622 89
imp 8623 89
imp 8558 8624
imp 8625 89
imp 2431 2325
imp 2321 8627
imp 8626 8628
imp 2417 8629
all 8630
all 8631
all 8632
spec 2349 450 2656
spec 8633 127 8634
spec 8605 112 8635
spec 8557 231 8636
spec 8502 8277 8637
mp 2417 8638 6285
mp 8130 8639 2656
spec 92 231 2656
mp 8421 8640 8641
s 8244
+ 8643 1
= 8644 8473
imp 8645 89
all 8646
imp 8647 89
+ 8478 8244
= 17 8649
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 8648 8654
imp 8655 89
imp 8656 89
imp 8470 8657
imp 8658 89
imp 8659 89
imp 466 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 7301 8668
imp 1005 1410
all 8670
all 8671
= 8644 1014
imp 8673 89
all 8674
imp 8675 89
+ 1019 8244
= 17 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8676 8682
imp 8683 89
imp 8684 89
imp 8672 8685
imp 8686 89
imp 8687 89
imp 466 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 2431 8696
all 8697
spec 1042 450 2656
spec 8698 112 8699
spec 8669 17 8700
mp 1616 8701 2656
mp 8417 8642 8702
subst 6144 8277 5972 8379 8703
subst 6144 5972 8277 8376 8704
mp 8253 8280 8705
imp 1906 8249
imp 8249 1906
imp 8708 89
imp 8707 8709
= 396 750
imp 8711 89
all 8712
imp 8713 89
imp 552 8714
imp 8714 552
imp 8716 89
imp 8715 8717
imp 8718 89
imp 8046 8719
imp 610 8720
* 359 5
+ 8722 1
= 8723 757
imp 8724 89
all 8725
imp 8726 89
imp 204 8727
imp 8727 204
imp 8729 89
imp 8728 8730
imp 8731 89
imp 8097 8732
imp 2230 8733
all 8734
all 6609
imp 8736 89
imp 204 8737
imp 8737 204
imp 8739 89
imp 8738 8740
imp 8741 89
imp 1838 8742
imp 274 8743
all 8744
all 8745
spec 2384 127 2656
spec 8746 17 8747
spec 8735 5 8748
spec 8721 450 8749
imp 7301 223
imp 2431 223
all 8752
spec 1388 450 2656
mp 1695 8754 3551
spec 8753 112 8755
spec 8751 17 8756
mp 1616 8757 2656
mp 274 8750 8758
mp 2463 8759 2656
mp 8707 2656 2656
intro 8761
intro 8762
mp 8710 8760 8763
intro 8764
dne 8765
mp 1906 8766 2656
mp 8249 8706 8767
mp 8242 8243 8768
intro 8769
mp 8234 8238 8770
mp 1899 8233 8771
+ 8291 1
= 8773 359
imp 8774 89
all 8775
imp 8776 89
imp 301 8777
imp 8777 301
imp 8779 89
imp 8778 8780
spec 8721 51 8749
mp 274 8782 8758
mp 2463 8783 2656
mp 8779 2656 2656
intro 8785
intro 8786
mp 8781 8784 8787
intro 8788
dne 8789
= 113 359
imp 8791 89
all 8792
imp 8793 89
= 8773 112
imp 8795 89
all 8796
imp 8797 89
* 127 51
+ 8799 1
= 8800 127
imp 8801 89
all 8802
imp 8803 89
= 8800 5
imp 8805 89
all 8806
imp 8807 89
imp 848 8808
imp 8804 8809
* 359 51
+ 8811 1
= 8812 17
imp 8813 89
all 8814
imp 8815 89
= 8812 5
imp 8817 89
all 8818
imp 8819 89
imp 108 8820
imp 8816 8821
all 8822
spec 125 8289 2656
spec 8823 17 8824
spec 8810 127 8825
= 8289 17
= 8291 1
imp 8828 8808
spec 110 8289 2656
spec 8829 17 8830
mp 8827 8831 8297
mp 8798 8826 8832
= 2244 359
imp 8834 89
all 8835
imp 8836 89
= 128 750
imp 8838 89
all 8839
imp 8840 89
+ 750 1
= 8842 5
imp 8843 89
all 8844
imp 8845 89
imp 8846 848
imp 8841 8847
= 2244 17
imp 8849 89
all 8850
imp 8851 89
imp 108 5705
imp 8852 8853
all 8854
spec 125 17 2656
spec 8855 127 8856
spec 8848 127 8857
imp 7301 8109
imp 8837 8859
imp 8459 8860
imp 1451 8861
= 25 750
imp 8863 89
all 8864
imp 8865 89
imp 2431 8135
imp 8866 8867
imp 8552 8868
imp 2664 8869
all 8870
imp 2431 8531
imp 625 8872
imp 8595 8873
imp 2706 8874
all 8875
all 8876
imp 2431 614
imp 625 8878
imp 8626 8879
imp 610 8880
all 8881
all 8882
all 8883
spec 2406 450 2656
spec 8884 127 8885
spec 8877 112 8886
spec 8871 112 8887
spec 8862 17 8888
= 0 127
imp 8890 89
= 2 359
imp 8892 89
all 8893
imp 8894 89
spec 5659 127 5660
spec 97 127 2656
mp 8895 8896 8897
subst 191 0 127 2656 5665
mp 1446 2656 8899
intro 8900
mp 8891 8898 8901
mp 2230 8889 8902
mp 8130 8903 2656
mp 6253 8904 6288
mp 1616 8905 2656
mp 8794 8858 8906
= 127 127
= 359 1
imp 8909 8846
spec 110 127 2656
spec 8910 127 8911
refl 127
law 8913
mp 8908 8912 8914
mp 8837 8907 8915
mp 8794 8833 8916
mp 8777 8790 8917
mp 301 8772 8918
subst 7343 5 51 8919 2656
mp 2181 8229 8920
intro 8921
intro 8922
intro 8923
gen 8924
gen 8925
gen 8926
intro 8927
intro 8928
gen 8929
gen 8930
mp 2473 8228 8931
intro 8932
imp 2248 89
= 451 750
imp 8935 89
all 8936
imp 8937 89
= 8842 51
imp 8939 89
all 8940
imp 8941 89
imp 8942 1328
* 5 1469
s 8944
+ 8945 1
= 8946 491
imp 8947 89
all 8948
imp 8949 89
+ 496 8944
= 127 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8950 8956
imp 8957 89
imp 485 8958
imp 7270 8959
all 8960
all 8961
imp 8962 7290
imp 8963 89
imp 8964 89
imp 466 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
= 1477 970
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8109 8978
imp 8979 89
imp 8980 89
imp 8973 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 2230 8986
imp 8938 8987
imp 8988 89
imp 7474 8989
imp 8990 89
imp 8991 89
imp 8943 8992
imp 8993 89
= 113 127
imp 8995 89
all 8996
imp 8997 89
imp 1162 2265
all 8999
all 9000
imp 9001 1197
imp 9002 89
imp 9003 89
imp 466 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 2296
imp 8998 9013
imp 8994 9014
imp 2230 9015
imp 8938 9016
= 451 757
imp 9018 89
all 9019
imp 9020 89
+ 757 1
= 9022 51
imp 9023 89
all 9024
imp 9025 89
imp 9026 1446
* 5 1390
s 9028
+ 9029 1
= 9030 491
imp 9031 89
all 9032
imp 9033 89
+ 496 9028
= 127 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
imp 485 9042
imp 8053 9043
all 9044
all 9045
imp 9046 8435
imp 9047 89
imp 9048 89
imp 466 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
= 7445 1163
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 8135 9062
imp 9063 89
imp 9064 89
imp 9057 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 1451 9070
imp 9021 9071
imp 9072 89
imp 1447 9073
imp 9074 89
imp 9075 89
imp 9027 9076
imp 9077 89
= 25 359
imp 9079 89
all 9080
imp 9081 89
imp 895 8959
all 9083
all 9084
imp 9085 989
imp 9086 89
imp 9087 89
imp 466 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 8109
imp 9082 9097
imp 9078 9098
imp 1451 9099
imp 9021 9100
all 9101
= 451 902
imp 9103 89
all 9104
imp 9105 89
+ 902 1
= 9107 51
imp 9108 89
all 9109
imp 9110 89
imp 9111 268
imp 2659 268
* 5 1648
s 9114
+ 9115 1
= 9116 491
imp 9117 89
all 9118
imp 9119 89
+ 496 9114
= 127 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 485 9128
imp 1585 9129
all 9130
all 9131
imp 9132 2281
imp 9133 89
imp 9134 89
imp 466 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
= 1415 1251
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 8531 9148
imp 9149 89
imp 9150 89
imp 9143 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 2664 9156
imp 9106 9157
imp 9158 89
imp 9113 9159
imp 9160 89
imp 9161 89
imp 9112 9162
imp 9163 89
imp 895 9043
all 9165
all 9166
imp 9167 989
imp 9168 89
imp 9169 89
imp 466 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 8135
imp 625 9179
imp 9164 9180
imp 2664 9181
imp 9106 9182
all 9183
all 9184
= 451 935
imp 9186 89
all 9187
imp 9188 89
+ 935 1
= 9190 51
imp 9191 89
all 9192
imp 9193 89
imp 9194 268
* 5 3623
s 9196
+ 9197 1
= 9198 491
imp 9199 89
all 9200
imp 9201 89
+ 496 9196
= 127 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9202 9208
imp 9209 89
imp 485 9210
imp 1585 9211
all 9212
all 9213
imp 9214 2281
imp 9215 89
imp 9216 89
imp 466 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
= 1589 2250
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 2296 9230
imp 9231 89
imp 9232 89
imp 9225 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 610 9238
imp 9189 9239
imp 9240 89
imp 1506 9241
imp 9242 89
imp 9243 89
imp 9195 9244
imp 9245 89
imp 895 9129
all 9247
all 9248
imp 9249 989
imp 9250 89
imp 9251 89
imp 466 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 614
imp 625 9261
imp 9246 9262
imp 610 9263
imp 9189 9264
all 9265
all 9266
all 9267
spec 2394 127 2656
spec 9268 112 9269
spec 9185 17 9270
spec 9102 5 9271
spec 9017 1 9272
imp 8846 89
imp 9274 7478
spec 355 127 2656
spec 9275 51 9276
mp 8934 9277 2656
mp 2243 9273 9278
mp 610 9279 2656
mp 2317 9280 2656
mp 625 9281 2656
mp 1280 9282 2656
mp 614 2656 9283
intro 9284
imp 470 1266
all 9286
all 9287
imp 9288 1119
imp 9289 89
imp 9290 89
imp 466 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 470 2265
all 9300
all 9301
imp 9302 1119
imp 9303 89
imp 9304 89
imp 466 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 1131
spec 1133 127 2656
spec 9314 1 9315
imp 749 2265
all 9317
all 9318
* 231 5
s 9320
= 358 9321
imp 9322 89
all 9323
imp 9324 89
* 1 9321
+ 9326 127
= 17 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
imp 9334 89
imp 9319 9335
imp 9336 89
imp 9337 89
imp 466 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
= 25 0
imp 9347 89
all 9348
imp 9349 89
spec 2396 5 2656
imp 8942 191
imp 1446 191
imp 9096 8981
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 2230 9358
imp 8938 9359
imp 9360 89
imp 9353 9361
imp 9362 89
imp 9363 89
imp 9352 9364
imp 9365 89
imp 9366 191
imp 8942 9367
imp 9026 191
= 380 1163
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 552 9374
imp 9375 89
imp 9376 89
imp 9178 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 301 9382
imp 9021 9383
imp 9384 89
imp 297 9385
imp 9386 89
imp 9387 89
imp 9369 9388
imp 9389 89
imp 9390 191
imp 9026 9391
all 9392
spec 2401 127 2656
spec 9393 112 9394
spec 9368 17 9395
mp 2248 9396 2656
mp 2317 9397 2656
subst 121 17 0 9398 2656
mp 9350 9351 9399
subst 9346 5 0 9400 2656
mp 9299 9316 9401
subst 1748 1 51 9402 5608
subst 2296 51 1 9403 2656
mp 614 2656 9404
intro 9405
mp 8934 9285 9406
intro 9407
dne 9408
intro 9409
intro 9410
intro 9411
intro 9412
gen 9413
gen 9414
gen 9415
gen 9416
gen 9417
mp 2407 8933 9418
intro 9419
mp 1954 2656 2656
intro 9421
intro 9422
mp 1989 2656 9423
intro 9424
dne 9425
mp 1953 9426 2656
intro 9427
intro 9428
gen 9429
gen 9430
gen 9431
mp 2402 9420 9432
intro 9433
spec 214 1 2656
spec 213 0 9435
mp 2138 9436 2656
mp 97 9437 5891
intro 9438
gen 9439
mp 2397 9434 9440
intro 9441
imp 9366 9358
imp 2230 9443
imp 8938 9444
imp 9390 9382
imp 301 9446
imp 9021 9447
all 9448
spec 1995 127 2656
spec 9449 112 9450
spec 9445 17 9451
mp 2243 9452 2656
mp 610 9453 2656
mp 2317 9454 2656
= 128 17
imp 9456 89
all 9457
imp 9458 89
imp 108 848
imp 9459 9460
all 9461
spec 125 5 2656
spec 9462 1 9463
spec 123 127 9464
imp 9001 1233
imp 9466 89
imp 9467 89
imp 466 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
= 128 359
imp 9477 89
all 9478
imp 9479 89
imp 1585 8959
all 9481
all 9482
imp 9483 1605
imp 9484 89
imp 9485 89
imp 466 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 8973 121
imp 9494 9495
imp 9480 9496
imp 2664 9497
= 2244 750
imp 9499 89
all 9500
imp 9501 89
imp 7270 9043
all 9503
all 9504
= 358 7276
imp 9506 89
all 9507
imp 9508 89
+ 7281 127
= 17 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9509 9515
imp 9516 89
imp 9517 89
imp 9505 9518
imp 9519 89
imp 9520 89
imp 466 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9057 108
imp 9529 9530
imp 9502 9531
imp 2706 9532
all 9533
= 219 935
imp 9535 89
all 9536
imp 9537 89
= 8842 112
imp 9539 89
all 9540
imp 9541 89
imp 8053 9129
all 9543
all 9544
= 358 8058
imp 9546 89
all 9547
imp 9548 89
+ 8063 127
= 17 9550
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 9549 9555
imp 9556 89
imp 9557 89
imp 9545 9558
imp 9559 89
imp 9560 89
imp 466 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 1162 9129
all 9570
all 9571
imp 9572 1197
imp 9573 89
imp 9574 89
imp 466 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 108
imp 9569 9584
imp 9542 9585
imp 9538 9586
all 9587
all 9588
imp 9214 2207
imp 9590 89
imp 9591 89
imp 466 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 1162 9211
all 9601
all 9602
imp 9603 1197
imp 9604 89
imp 9605 89
imp 466 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 108
imp 9600 9615
imp 132 9616
imp 3602 9617
all 9618
all 9619
all 9620
spec 2238 359 2656
spec 9621 17 9622
spec 9589 112 9623
spec 9534 5 9624
spec 9498 1 9625
imp 2085 223
imp 1695 9627
imp 108 223
imp 301 9629
all 9630
spec 125 51 2656
spec 9631 450 9632
spec 9628 359 9633
spec 102 51 2656
mp 1695 9634 9635
mp 8938 9636 2656
mp 1451 9626 9637
mp 8998 9638 2656
mp 9476 9639 2656
mp 2292 9640 2656
mp 108 9465 9641
mp 2296 9642 2656
intro 9643
mp 2300 2656 2656
intro 9645
intro 9646
mp 2302 2656 9647
intro 9648
dne 9649
mp 2300 9644 9650
intro 9651
mp 2296 2656 2656
intro 9653
intro 9654
mp 2302 2656 9655
intro 9656
dne 9657
mp 2296 9652 9658
intro 9659
mp 2303 2656 2656
intro 9661
intro 9662
mp 2305 2656 9663
intro 9664
dne 9665
mp 2303 9660 9666
intro 9667
mp 2292 2656 2656
intro 9669
intro 9670
mp 2305 2656 9671
intro 9672
dne 9673
mp 2292 9668 9674
intro 9675
mp 2306 9676 2656
mp 9082 2656 9677
intro 9678
gen 9679
mp 2308 9455 9680
intro 9681
dne 9682
intro 9683
intro 9684
intro 9685
intro 9686
intro 9687
gen 9688
gen 9689
gen 9690
gen 9691
gen 9692
mp 2395 9442 9693
intro 9694
all 282
imp 9696 89
= 1070 279
imp 9698 89
all 9699
imp 9700 89
= 147 385
imp 9702 89
all 9703
imp 9704 89
= 1507 5
imp 9706 89
all 9707
imp 9708 89
= 147 5
imp 9710 89
all 9711
imp 9712 89
imp 9709 9713
imp 9705 9714
+ 1289 1
= 9716 17
imp 9717 89
all 9718
imp 9719 89
= 9716 5
imp 9721 89
all 9722
imp 9723 89
imp 108 9724
imp 9720 9725
all 9726
spec 125 70 2656
spec 9727 69 9728
spec 9715 112 9729
= 113 112
imp 9731 89
all 9732
imp 9733 89
= 147 395
imp 9735 89
all 9736
imp 9737 89
imp 108 9738
imp 6253 9739
= 8086 8722
imp 9741 89
all 9742
imp 9743 89
imp 108 9744
imp 8837 9745
all 9746
* 750 17
+ 9748 1
= 9749 148
imp 9750 89
all 9751
imp 9752 89
imp 108 9753
imp 9542 9754
all 9755
all 9756
spec 157 17 2656
spec 9757 17 9758
spec 9747 1 9759
spec 9740 5 9760
spec 92 17 2656
mp 9734 9761 9762
mp 204 9763 2656
mp 9701 9730 9764
imp 400 89
all 9766
imp 9767 89
imp 610 9768
imp 9769 89
imp 7355 9770
imp 9771 89
all 398
imp 9773 89
imp 9772 9774
= 254 750
imp 9776 89
imp 253 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 301 9782
imp 9783 89
imp 297 9784
imp 9785 89
all 9777
imp 9787 89
imp 9786 9788
all 9789
spec 448 112 2656
spec 9790 17 9791
spec 9775 5 9792
mp 291 9793 2656
mp 9697 9765 9794
intro 9795
mp 2375 2656 9796
= 358 127
imp 9798 89
all 9799
imp 9800 89
spec 181 112 2656
= 358 148
imp 9803 89
all 9804
imp 9805 89
= 1589 146
imp 9807 89
all 9808
imp 9809 89
imp 9713 6134
imp 9810 9811
spec 6147 70 6148
spec 9812 112 9813
* 112 168
+ 9815 1
= 9816 148
imp 9817 89
all 9818
imp 9819 89
= 358 9815
imp 9821 89
all 9822
imp 9823 89
* 127 231
= 1589 9825
imp 9826 89
all 9827
imp 9828 89
+ 9825 1
= 9830 5
imp 9831 89
all 9832
imp 9833 89
imp 9834 6134
imp 9829 9835
spec 6147 2363 6148
spec 9836 70 9837
* 127 6
= 1589 9839
imp 9840 89
all 9841
imp 9842 89
imp 9772 9843
imp 610 9844
= 1477 2363
imp 9846 89
all 9847
imp 9848 89
imp 9786 9849
imp 301 9850
all 9851
spec 2371 112 2656
spec 9852 17 9853
spec 9845 5 9854
mp 274 9855 2656
mp 291 9856 2656
mp 9824 9838 9857
= 9830 395
imp 9859 89
all 9860
imp 9861 89
imp 5883 9862
imp 6253 9863
spec 9747 6 9759
spec 9864 1 9865
mp 9734 9866 9762
imp 204 89
spec 355 1 2656
spec 354 5 9869
mp 9868 9870 2656
mp 186 9867 9871
mp 9820 9858 9872
mp 9806 9814 9873
mp 2374 9874 2656
mp 9801 9802 9875
intro 9876
dne 9877
intro 9878
mp 2376 9797 9879
intro 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
gen 9886
mp 2385 9695 9887
intro 9888
mp 302 2656 2656
intro 9890
intro 9891
mp 304 2656 9892
intro 9893
dne 9894
mp 301 9895 2656
+ 5 279
s 9897
+ 9898 1
= 9899 9815
imp 9900 89
all 9901
imp 9902 89
= 358 9898
imp 9904 89
all 9905
imp 9906 89
+ 17 385
s 9908
= 1589 9909
imp 9910 89
all 9911
imp 9912 89
+ 9909 1
= 9914 5
imp 9915 89
all 9916
imp 9917 89
imp 9918 6134
imp 9913 9919
+ 1 69
s 9921
spec 6147 9922 6148
spec 9920 2363 9923
= 231 9922
spec 6181 9922 6182
= 357 193
= 687 1
+ 1 2139
= 1 9897
= 9897 8
= 313 1209
spec 66 17 2656
spec 9932 5 9933
refl 9921
law 9935
subst 9931 69 2139 9934 9936
subst 9930 9921 9929 9937 9936
+ 2139 1
* 17 112
+ 9940 1
+ 1 9940
= 9941 9942
spec 15 2139 2656
spec 9943 1 9944
= 687 13
refl 254
law 9947
subst 9946 69 2139 9934 9948
subst 9928 9939 9929 9945 9949
subst 9928 9929 9921 9938 9950
= 1 687
subst 9952 254 112 2656 9948
subst 5706 254 9921 9951 9953
refl 231
law 9955
subst 9927 112 9921 9954 9956
mp 9925 9926 9957
mp 9907 9924 9958
+ 112 279
+ 9960 1
= 9961 9815
imp 9962 89
all 9963
imp 9964 89
= 9899 9960
imp 9966 89
all 9967
imp 9968 89
+ 127 385
= 9914 9970
imp 9971 89
all 9972
imp 9973 89
+ 9970 1
= 9975 5
imp 9976 89
all 9977
imp 9978 89
imp 9979 9918
imp 9974 9980
+ 112 1358
s 9982
+ 9983 1
= 9984 17
imp 9985 89
all 9986
imp 9987 89
= 9984 5
imp 9989 89
all 9990
imp 9991 89
imp 108 9992
imp 9988 9993
all 9994
+ 17 69
spec 125 9922 2656
spec 9995 9996 9997
spec 9981 2363 9998
= 280 279
imp 10000 89
all 10001
imp 10002 89
+ 127 5
= 9914 10004
imp 10005 89
all 10006
imp 10007 89
imp 9709 10008
imp 7935 10009
+ 112 17
s 10011
+ 10012 1
= 10013 717
imp 10014 89
all 10015
imp 10016 89
imp 108 10017
imp 384 10018
all 10019
spec 2361 1 2656
spec 2360 17 10021
spec 10020 69 10022
spec 10010 69 10023
mp 253 10024 2656
spec 92 69 2656
mp 10003 10025 10026
mp 9969 9999 10027
= 9996 2363
= 9960 1
imp 10030 9979
spec 110 9996 2656
spec 10031 2363 10032
+ 2139 17
= 1 9815
= 9815 1
* 17 8362
+ 51 17
* 112 10038
= 10039 1
+ 17 2139
+ 1 112
= 113 10042
spec 15 17 2656
spec 10043 2139 10044
+ 8289 69
+ 8291 279
= 10047 1
= 9960 113
refl 9996
law 10050
subst 10049 69 2139 9934 10051
+ 1 279
= 10047 10053
refl 10046
law 10055
subst 10054 8289 17 8297 10056
subst 10048 9996 10041 10052 10057
spec 8309 5 8315
subst 10040 10046 10041 10058 10059
subst 10040 10041 10034 10045 10060
= 9815 313
= 168 1
+ 5 51
= 25 42
spec 15 5 2656
spec 10065 51 10066
+ 17 51
= 1 10068
= 10068 1
+ 5 0
s 10071
+ 17 0
s 10073
= 10074 193
add0 5
law 10076
refl 10072
law 10078
subst 10075 10071 5 10077 10079
addS 5 0
law 10081
subst 10070 10072 6 10080 10082
refl 10064
law 10084
subst 10069 10064 6 10083 10085
subst 10063 10064 8362 10067 10086
refl 2363
law 10088
subst 10062 6 8362 10087 10089
subst 10036 10037 10034 10061 10090
subst 10035 2363 10034 10091 10089
subst 10030 10041 10034 10045 10052
subst 10030 10034 2363 10092 10093
mp 10029 10033 10094
mp 9965 10028 10095
mp 9903 9959 10096
intro 10097
mp 255 2656 2656
intro 10099
intro 10100
mp 257 2656 10101
intro 10102
dne 10103
mp 255 10098 10104
intro 10105
mp 253 2656 2656
intro 10107
intro 10108
mp 257 2656 10109
intro 10110
dne 10111
mp 253 10106 10112
intro 10113
mp 258 10114 2656
mp 9824 2656 10115
intro 10116
gen 10117
mp 260 9896 10118
intro 10119
dne 10120
intro 10121
intro 10122
gen 10123
gen 10124
gen 10125
mp 2372 9889 10126
intro 10127
+ 357 17
+ 10129 1
= 10130 135
imp 10131 89
all 10132
imp 10133 89
= 2352 10129
imp 10135 89
all 10136
imp 10137 89
+ 359 112
s 10139
+ 10140 1
+ 360 112
= 10141 10142
imp 10143 89
all 10144
imp 10145 89
+ 10142 1
= 10147 5
imp 10148 89
all 10149
imp 10150 89
= 10141 5
imp 10152 89
all 10153
imp 10154 89
imp 10151 10155
imp 10146 10156
+ 1293 1
= 10158 17
imp 10159 89
all 10160
imp 10161 89
= 10158 5
imp 10163 89
all 10164
imp 10165 89
imp 108 10166
imp 10162 10167
all 10168
+ 231 5
s 135
spec 125 10171 2656
spec 10169 10170 10172
spec 10157 25 10173
= 10171 10170
= 2351 1
imp 10176 10155
spec 110 10171 2656
spec 10177 10170 10178
= 1 10129
s 128
= 358 10181
spec 11 112 2656
spec 10182 5 10183
refl 10170
law 10185
subst 10180 10170 10171 10184 10186
mp 10175 10179 10187
mp 10138 10174 10188
= 1589 127
imp 10190 89
all 10191
imp 10192 89
= 10147 10004
imp 10194 89
all 10195
imp 10196 89
imp 121 10197
imp 10193 10198
= 1477 359
imp 10200 89
all 10201
imp 10202 89
+ 1001 17
+ 10204 1
= 10205 717
imp 10206 89
all 10207
imp 10208 89
imp 108 10209
imp 10203 10210
all 10211
= 7445 112
imp 10213 89
all 10214
imp 10215 89
+ 7274 17
+ 10217 1
= 10218 135
imp 10219 89
all 10220
imp 10221 89
imp 108 10222
imp 10216 10223
all 10224
all 10225
spec 144 231 2656
spec 10226 17 10227
spec 10212 5 10228
spec 10199 1 10229
mp 430 10230 2656
mp 108 10231 2656
mp 10134 10189 10232
intro 10233
intro 10234
gen 10235
gen 10236
gen 10237
gen 10238
mp 2362 10128 10239
intro 10240
imp 614 89
spec 354 112 9869
= 380 112
imp 10244 89
all 10245
imp 10246 89
spec 181 17 2656
imp 121 2325
imp 430 10249
= 1589 17
imp 10251 89
all 10252
imp 10253 89
imp 108 6134
imp 10254 10255
all 10256
spec 125 168 2656
spec 10257 5 10258
spec 10250 17 10259
mp 2321 10260 2656
imp 2296 8998
imp 9012 10262
imp 8994 10263
imp 8938 10264
imp 8109 9082
imp 9096 10266
imp 9078 10267
imp 9021 10268
all 10269
imp 8135 625
imp 9178 10271
imp 9164 10272
imp 9106 10273
all 10274
all 10275
imp 9260 2336
imp 9246 10277
imp 9189 10278
all 10279
all 10280
all 10281
spec 2343 127 2656
spec 10282 112 10283
spec 10276 17 10284
spec 10270 5 10285
spec 10265 1 10286
mp 2243 10287 2656
mp 2317 10288 2656
mp 1280 10289 2656
mp 614 10290 2656
mp 625 10261 10291
mp 10247 10248 10292
intro 10293
mp 10242 10243 10294
intro 10295
intro 10296
intro 10297
intro 10298
gen 10299
gen 10300
gen 10301
gen 10302
gen 10303
mp 2350 10241 10304
intro 10305
imp 2321 89
imp 2325 89
imp 10308 614
spec 1999 17 2656
spec 10309 5 10310
spec 6147 1 6148
spec 10256 112 10312
imp 9012 6134
imp 430 10314
imp 8994 10315
imp 2230 10316
imp 8938 10317
imp 9096 6144
imp 10254 10319
imp 9078 10320
imp 1451 10321
imp 9021 10322
all 10323
imp 9178 8273
imp 2321 10325
imp 9164 10326
imp 2664 10327
imp 9106 10328
all 10329
all 10330
imp 9260 2325
imp 2321 10332
imp 9246 10333
imp 610 10334
imp 9189 10335
all 10336
all 10337
all 10338
spec 2334 127 2656
spec 10339 112 10340
spec 10331 17 10341
spec 10324 5 10342
spec 10318 1 10343
mp 2243 10344 2656
spec 9631 1 9632
spec 9630 112 10346
imp 9012 223
imp 9096 223
all 10349
spec 1388 127 2656
spec 9628 127 9633
mp 1695 10352 9635
mp 2243 10353 2656
mp 2230 10351 10354
spec 10350 5 10355
spec 10348 1 10356
mp 1280 10357 2656
mp 223 10347 10358
mp 614 10359 2656
mp 610 10345 10360
mp 2317 10361 2656
mp 2321 10362 2656
mp 1280 10363 2656
mp 2325 10313 10364
mp 614 10365 2656
mp 9801 9802 10366
intro 10367
mp 10307 10311 10368
intro 10369
intro 10370
intro 10371
intro 10372
gen 10373
gen 10374
gen 10375
gen 10376
gen 10377
mp 2344 10306 10378
intro 10379
+ 1088 1
= 10381 17
imp 10382 89
all 10383
imp 10384 89
* 17 757
= 1477 10386
imp 10387 89
all 10388
imp 10389 89
+ 10386 1
= 10391 5
imp 10392 89
all 10393
imp 10394 89
imp 10395 6144
imp 10390 10396
* 1 359
spec 8276 10398 8278
spec 10397 5 10399
mp 2300 10400 2656
imp 8383 2265
all 10402
all 10403
* 112 902
s 10405
+ 10406 1
= 10407 8392
imp 10408 89
all 10409
imp 10410 89
+ 8397 10405
= 17 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
imp 10419 89
imp 10404 10420
imp 10421 89
imp 10422 89
imp 466 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 8467 8959
all 10432
all 10433
* 127 935
s 10435
+ 10436 1
= 10437 8473
imp 10438 89
all 10439
imp 10440 89
+ 8478 10435
= 17 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10441 10447
imp 10448 89
imp 10449 89
imp 10434 10450
imp 10451 89
imp 10452 89
imp 466 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 9483 2281
imp 10462 89
imp 10463 89
imp 466 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 10395
imp 10461 10473
imp 10193 10474
imp 2664 10475
= 169 1417
imp 10477 89
all 10478
imp 10479 89
imp 10480 9043
all 10481
all 10482
s 1414
* 10484 5
s 10485
= 358 10486
imp 10487 89
all 10488
imp 10489 89
* 1 10486
+ 10491 127
= 17 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10490 10497
imp 10498 89
imp 10499 89
imp 10483 10500
imp 10501 89
imp 10502 89
imp 466 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 9505 7290
imp 10512 89
imp 10513 89
imp 466 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 108
imp 10511 10523
imp 10203 10524
imp 2706 10525
all 10526
= 169 7446
imp 10528 89
all 10529
imp 10530 89
imp 10531 9129
all 10532
all 10533
s 1478
* 10535 5
s 10536
= 358 10537
imp 10538 89
all 10539
imp 10540 89
* 1 10537
+ 10542 127
= 17 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10541 10548
imp 10549 89
imp 10550 89
imp 10534 10551
imp 10552 89
imp 10553 89
imp 466 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 9584
imp 10216 10563
imp 9538 10564
all 10565
all 10566
spec 9621 231 9622
spec 10567 17 10568
spec 10527 10398 10569
spec 10476 5 10570
mp 1451 10571 9637
mp 430 10572 2656
* 112 935
s 10574
+ 10575 1
= 10576 8473
imp 10577 89
all 10578
imp 10579 89
+ 8478 10574
= 17 10581
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 10580 10586
imp 10587 89
imp 10588 89
imp 10434 10589
imp 10590 89
imp 10591 89
imp 466 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 8973 10600
imp 1005 9043
all 10602
all 10603
* 112 1416
s 10605
+ 10606 1
= 10607 1014
imp 10608 89
all 10609
imp 10610 89
+ 1019 10605
= 17 10612
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 10611 10617
imp 10618 89
imp 10619 89
imp 10604 10620
imp 10621 89
imp 10622 89
imp 466 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 9178 10631
all 10632
spec 1042 359 2656
spec 10633 112 10634
spec 10601 1 10635
mp 2292 10636 2656
mp 10431 10573 10637
mp 9476 10638 2656
mp 10385 10401 10639
intro 10640
mp 2300 10641 9650
intro 10642
mp 2296 10643 9658
intro 10644
mp 2303 10645 9666
intro 10646
mp 2292 10647 9674
intro 10648
mp 2306 10649 2656
mp 10254 2656 10650
intro 10651
gen 10652
mp 2308 9455 10653
intro 10654
dne 10655
intro 10656
intro 10657
intro 10658
intro 10659
intro 10660
gen 10661
gen 10662
gen 10663
gen 10664
gen 10665
mp 2335 10380 10666
intro 10667
= 313 5
imp 10669 89
all 10670
imp 10671 89
imp 192 121
imp 10672 10673
spec 2190 5 2656
spec 10674 1 10675
= 2244 127
imp 10677 89
all 10678
imp 10679 89
imp 7270 2265
all 10681
all 10682
= 1589 7276
imp 10684 89
all 10685
imp 10686 89
+ 7281 359
= 17 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10695 89
imp 10683 10696
imp 10697 89
imp 10698 89
imp 466 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 2292 10672
imp 10707 10708
imp 10680 10709
= 8842 359
imp 10711 89
all 10712
imp 10713 89
imp 8053 8959
all 10715
all 10716
imp 10717 9558
imp 10718 89
imp 10719 89
imp 466 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 8973 2187
imp 10728 10729
imp 10714 10730
all 10731
= 9022 112
imp 10733 89
all 10734
imp 10735 89
imp 1473 9043
all 10737
all 10738
= 358 1480
imp 10740 89
all 10741
imp 10742 89
+ 1485 127
= 17 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10743 10749
imp 10750 89
imp 10751 89
imp 10739 10752
imp 10753 89
imp 10754 89
imp 466 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 1162 9043
all 10764
all 10765
imp 10766 1197
imp 10767 89
imp 10768 89
imp 466 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 2187
imp 10763 10778
imp 10736 10779
all 10780
all 10781
imp 9132 2207
imp 10783 89
imp 10784 89
imp 466 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 9583 2187
imp 10793 10794
imp 132 10795
all 10796
all 10797
all 10798
spec 2225 127 2656
spec 10799 112 10800
spec 10782 17 10801
spec 10732 5 10802
spec 10710 1 10803
mp 132 10804 2656
mp 2218 10805 2656
mp 2023 10806 2656
mp 2187 10676 10807
spec 8008 1 8009
imp 2292 223
mp 2230 10351 2656
spec 10350 17 10811
spec 10810 1 10812
mp 2023 10813 2656
mp 223 10809 10814
subst 1748 1 0 2656 5608
mp 2531 10815 10816
intro 10817
mp 192 10808 10818
intro 10819
intro 10820
intro 10821
intro 10822
gen 10823
gen 10824
gen 10825
gen 10826
gen 10827
mp 2239 10668 10828
intro 10829
imp 9096 89
all 10831
imp 9178 89
all 10833
imp 10834 89
spec 1047 359 2656
spec 10835 1 10836
= 7936 112
imp 10838 89
all 10839
imp 10840 89
* 359 1
= 10842 5
imp 10843 89
all 10844
imp 10845 89
imp 8962 10696
imp 10847 89
imp 10848 89
imp 466 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
* 750 112
s 10858
+ 10859 1
= 10860 7276
imp 10861 89
all 10862
imp 10863 89
+ 7281 10858
= 17 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10864 10870
imp 10871 89
imp 10872 89
imp 8962 10873
imp 10874 89
imp 10875 89
imp 466 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
s 4696
+ 10885 1
= 10886 8058
imp 10887 89
all 10888
imp 10889 89
+ 8063 4696
= 17 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10890 10896
imp 10897 89
imp 10898 89
imp 9046 10899
imp 10900 89
imp 10901 89
imp 466 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
= 395 1
imp 9057 10911
imp 10910 10912
imp 1473 9129
all 10914
all 10915
imp 10916 10752
imp 10917 89
imp 10918 89
imp 466 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10916 8516
imp 10928 89
imp 10929 89
imp 466 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 104
imp 10927 10939
all 10940
imp 9603 1233
imp 10942 89
imp 10943 89
imp 466 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 9614 104
imp 10952 10953
all 10954
all 10955
spec 1249 750 2656
spec 10956 127 10957
spec 10941 313 10958
spec 10913 17 10959
imp 749 9043
all 10961
all 10962
= 10886 9321
imp 10964 89
all 10965
imp 10966 89
+ 9326 4696
= 17 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
imp 10975 89
imp 10963 10976
imp 10977 89
imp 10978 89
imp 466 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
+ 1469 757
= 169 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 9043
all 10993
all 10994
s 2540
+ 10996 1
+ 935 359
s 10998
* 10999 5
s 11000
= 10997 11001
imp 11002 89
all 11003
imp 11004 89
* 1 11001
+ 11006 2540
= 17 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 11005 11012
imp 11013 89
imp 11014 89
imp 10995 11015
imp 11016 89
imp 11017 89
imp 466 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 10777 11026
+ 1390 750
= 169 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 9129
all 11033
all 11034
* 902 112
s 11036
+ 11037 1
+ 1416 127
s 11039
* 11040 5
s 11041
= 11038 11042
imp 11043 89
all 11044
imp 11045 89
* 1 11042
+ 11047 11036
= 17 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11046 11053
imp 11054 89
imp 11055 89
imp 11035 11056
imp 11057 89
imp 11058 89
imp 466 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 9260 11067
all 11068
= 1477 8058
imp 11070 89
all 11071
imp 11072 89
+ 8063 750
= 17 11074
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 11073 11079
imp 11080 89
imp 11081 89
imp 10717 11082
imp 11083 89
imp 11084 89
imp 466 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 10739 8516
imp 11094 89
imp 11095 89
imp 466 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 895 9211
all 11105
all 11106
imp 11107 989
imp 11108 89
imp 11109 89
imp 466 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
+ 1648 750
= 169 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 9211
all 11124
all 11125
+ 1469 127
s 11127
* 11128 5
s 11129
= 1291 11130
imp 11131 89
all 11132
imp 11133 89
* 1 11130
+ 11135 1289
= 17 11136
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 11134 11141
imp 11142 89
imp 11143 89
imp 11126 11144
imp 11145 89
imp 11146 89
imp 466 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11118 11155
all 11156
all 11157
imp 11104 11158
* 5 1639
s 11160
+ 11161 1
= 11162 491
imp 11163 89
all 11164
imp 11165 89
+ 496 11160
= 127 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11166 11172
imp 11173 89
imp 485 11174
imp 895 11175
all 11176
all 11177
imp 11178 989
imp 11179 89
imp 11180 89
imp 466 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 1285 11175
all 11190
all 11191
imp 11192 1309
imp 11193 89
imp 11194 89
imp 466 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11189 11203
all 11204
all 11205
imp 9260 11206
all 11207
spec 1326 750 2656
spec 11208 359 11209
spec 11159 112 11210
mp 11093 11211 2656
spec 11069 5 11212
spec 11027 1 11213
mp 9096 11214 2656
subst 10987 717 127 2656 11215
mp 10884 10960 11216
mp 10857 11217 2656
= 313 313
= 7936 395
imp 11220 89
spec 11221 1 2656
refl 313
law 11223
mp 11219 11222 11224
intro 11225
subst 10846 313 17 11218 11226
mp 10841 2656 11227
intro 11228
gen 11229
mp 10832 10837 11230
intro 11231
dne 11232
mp 533 2656 11233
intro 11234
gen 11235
mp 131 2656 11236
intro 11237
dne 11238
intro 11239
intro 11240
intro 11241
gen 11242
gen 11243
gen 11244
gen 11245
gen 11246
mp 2226 10830 11247
intro 11248
all 1342
imp 11250 89
= 113 148
imp 11252 89
all 11253
imp 11254 89
= 128 146
imp 11256 89
all 11257
imp 11258 89
imp 9713 848
imp 11259 11260
spec 8855 70 8856
spec 11261 5 11262
= 128 395
imp 11264 89
all 11265
imp 11266 89
imp 223 11267
spec 547 17 2656
spec 11268 1 11269
spec 5659 1 5660
mp 97 11271 5891
subst 191 0 1 2656 5665
mp 191 2656 11273
intro 11274
mp 5657 11272 11275
mp 223 11270 11276
mp 11255 11263 11277
= 148 1
imp 11279 9713
spec 110 70 2656
spec 11280 5 11281
mp 2184 11282 2656
mp 11251 11278 11283
intro 11284
mul0 17
law 11286
= 148 313
refl 70
law 11289
subst 11288 1 0 2656 11290
subst 11279 7814 0 11287 11291
= 1 148
subst 11293 70 5 2656 11290
subst 402 70 0 11292 11294
mp 269 2656 11295
intro 11296
mp 192 11285 11297
mp 117 2656 11298
intro 11299
gen 11300
mp 2186 2656 11301
intro 11302
dne 11303
intro 11304
intro 11305
gen 11306
gen 11307
mp 2191 11249 11308
intro 11309
= 51 51
imp 1689 11311
+ 1700 51
= 11313 51
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 2417 11318
imp 11319 89
imp 1695 11320
imp 11321 89
imp 11312 11322
imp 11323 89
imp 1689 2777
= 3533 51
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 3525 11330
imp 11331 89
imp 1695 11332
imp 11333 89
imp 11325 11334
imp 11335 89
imp 2181 104
imp 11336 11337
all 11338
imp 268 2777
= 1051 51
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 952 11345
imp 11346 89
imp 274 11347
imp 11348 89
imp 11340 11349
imp 11350 89
imp 268 1131
= 314 51
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 253 11357
imp 11358 89
imp 274 11359
imp 11360 89
imp 11352 11361
imp 11362 89
imp 11363 104
imp 11351 11364
all 11365
all 11366
spec 1067 51 2656
spec 11367 450 11368
spec 11339 1 11369
spec 11338 51 11370
mp 2181 11371 2656
* 450 0
+ 11373 51
= 11374 51
imp 11375 89
imp 2417 11376
imp 11377 89
+ 11373 1
= 11379 51
imp 11380 89
imp 1753 11381
imp 11382 89
imp 11383 2181
= 5900 51
imp 11385 89
imp 1753 11386
imp 11387 89
imp 11388 2181
all 11389
= 254 51
imp 11391 89
imp 253 11392
imp 11393 89
imp 11394 11363
all 11395
all 11396
spec 329 51 2656
spec 11397 450 11398
spec 11390 0 11399
spec 11384 51 11400
= 451 6
imp 11402 89
all 11403
imp 11404 89
imp 223 11405
spec 175 51 2656
spec 11406 51 11407
spec 92 51 2656
mp 6781 11408 11409
mp 2417 2656 11410
= 11374 1
+ 0 51
spec 3 51 2656
+ 1 51
= 11374 11415
= 11373 1
* 8285 0
mul0 8285
law 11419
* 1 0
= 11373 11421
refl 11373
law 11423
subst 11422 450 8285 8334 11424
subst 11417 11418 0 11420 11425
refl 11374
law 11427
subst 11416 11373 0 11426 11428
subst 11412 11413 51 11414 11429
mp 11375 11411 11430
intro 11431
mp 11378 11401 11432
mp 11324 11372 11433
intro 11434
gen 11435
mp 2183 11310 11436
intro 11437
imp 1899 89
spec 198 1 2656
mp 192 11440 2656
imp 2008 191
imp 1280 2031
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 274 11447
imp 2004 11448
imp 11449 89
imp 1069 11450
imp 11451 89
imp 11452 89
imp 11442 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 2248 191
imp 895 2265
all 11460
all 11461
imp 11462 989
imp 11463 89
imp 11464 89
imp 466 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
= 380 1088
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 552 11478
imp 11479 89
imp 11480 89
imp 11473 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 301 11486
imp 2243 11487
imp 11488 89
imp 297 11489
imp 11490 89
imp 11491 89
imp 11459 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
subst 331 5 193 2656 7145
= 2097 1088
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 2095 11503
imp 11504 89
imp 11505 89
imp 11473 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 2091 11511
imp 2243 11512
imp 11513 89
imp 2087 11514
imp 11515 89
imp 11516 89
imp 11459 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
spec 2123 17 2656
imp 1953 89
imp 848 89
imp 11525 278
spec 355 17 2656
spec 11526 51 11527
mp 11524 11528 2656
mp 1949 11523 11529
spec 11522 1 11530
subst 11497 193 5 11498 11531
mp 11458 2656 11532
intro 11533
gen 11534
mp 196 11441 11535
intro 11536
dne 11537
mp 2167 2656 11538
intro 11539
spec 2165 0 2656
imp 1953 1900
imp 470 1178
all 11543
all 11544
imp 11545 1119
imp 11546 89
imp 11547 89
imp 466 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 2063
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 223 11561
imp 1949 11562
imp 11563 89
imp 1902 11564
imp 11565 89
imp 11566 89
imp 11542 11567
imp 11568 89
spec 2160 5 2656
subst 11569 0 1 10816 11570
mp 1942 11541 11571
intro 11572
mp 2167 2656 11573
intro 11574
mp 192 11540 11575
intro 11576
dne 11577
mp 2167 2656 11578
intro 11579
imp 1953 11569
spec 2163 5 2656
spec 11581 1 11582
mp 1899 11583 2656
mp 1942 11541 11584
intro 11585
mp 2167 2656 11586
intro 11587
mp 11439 11580 11588
intro 11589
dne 11590
gen 11591
gen 11592
mp 2169 11438 11593
intro 11594
mp 1901 2656 7861
mp 1902 2656 7861
spec 181 51 2656
imp 121 2085
imp 1949 11599
imp 108 2085
imp 1906 11601
all 11602
spec 125 450 2656
spec 11603 5 11604
spec 11600 51 11605
mp 1906 11606 2656
mp 1899 11607 2656
mp 2412 11598 11608
intro 11609
dne 11610
intro 11611
intro 11612
mp 1936 11597 11613
intro 11614
mp 1939 11596 11615
intro 11616
intro 11617
gen 11618
gen 11619
mp 2164 11595 11620
intro 11621
mp 2129 2656 7861
mp 2130 2656 7861
spec 181 0 2656
= 2 0
imp 11626 89
all 11627
imp 11628 89
imp 97 223
imp 2134 11630
spec 9631 0 9632
spec 11631 0 11632
mp 2134 11633 2656
spec 92 0 2656
mp 11629 11634 11635
mp 2134 11625 11636
intro 11637
dne 11638
intro 11639
intro 11640
mp 2154 11624 11641
intro 11642
mp 2157 11623 11643
intro 11644
gen 11645
mp 2161 11622 11646
intro 11647
s 6
= 11649 0
imp 11650 191
= 219 489
imp 11652 89
all 11653
imp 11654 89
= 8 2096
imp 11656 89
all 11657
imp 11658 89
s 2096
+ 11660 1
= 11661 1969
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11659 11666
imp 11667 89
imp 11668 89
imp 1968 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11655 11674
imp 1949 11675
imp 11676 89
imp 11651 11677
imp 11678 89
imp 11679 89
imp 1954 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 2121 11685
all 11686
imp 1899 191
imp 6776 191
= 451 1921
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
imp 2128 11694
imp 11695 89
imp 11696 89
imp 1000 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 6781 11702
imp 1906 11703
imp 11704 89
imp 11689 11705
imp 11706 89
imp 11707 89
imp 11688 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
ind 2121
imp 6776 1900
= 451 2139
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 2128 11720
imp 11721 89
imp 11722 89
imp 1130 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 6781 11728
imp 2085 11729
imp 11730 89
imp 11715 11731
imp 11732 89
imp 11733 89
imp 2129 11734
imp 11735 89
spec 11711 0 2656
spec 1944 1 2656
spec 1943 51 11738
mp 2085 11739 2656
mp 11736 11737 11740
intro 11741
mp 11713 11714 11742
= 489 0
imp 11744 191
= 219 2096
imp 11746 89
all 11747
imp 11748 89
= 8 1012
imp 11750 89
all 11751
imp 11752 89
s 1012
+ 11754 1
= 11755 486
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 11753 11760
imp 11761 89
imp 11762 89
imp 1280 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11749 11768
imp 2004 11769
imp 11770 89
imp 11745 11771
imp 11772 89
imp 11773 89
imp 11442 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
= 219 231
imp 11780 89
all 11781
imp 11782 89
= 168 0
imp 11784 191
= 8 357
imp 11786 89
all 11787
imp 11788 89
+ 1012 1
= 11790 486
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 11789 11795
imp 11796 89
imp 11797 89
imp 1280 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11783 11803
imp 2004 11804
imp 11805 89
imp 11785 11806
imp 11807 89
imp 11808 89
imp 11442 11809
imp 11810 89
imp 11811 11803
imp 11783 11812
imp 2004 11813
imp 11494 11486
imp 301 11815
imp 2243 11816
all 11817
spec 1995 17 2656
spec 11818 6 11819
spec 11814 1 11820
mp 1949 11821 2656
spec 229 5 2656
mp 2091 11822 11823
mp 2118 11824 2656
= 2096 0
imp 11826 191
= 219 1012
imp 11828 89
all 11829
imp 11830 89
s 360
= 8 11832
imp 11833 89
all 11834
imp 11835 89
s 11832
+ 11837 1
= 11838 1088
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11836 11843
imp 11844 89
imp 11845 89
imp 11473 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11831 11851
imp 2243 11852
imp 11853 89
imp 11827 11854
imp 11855 89
imp 11856 89
imp 11459 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 2008 2086
imp 11744 2086
= 169 7274
imp 11865 89
all 11866
imp 11867 89
imp 11868 1266
all 11869
all 11870
* 11832 5
s 11872
= 380 11873
imp 11874 89
all 11875
imp 11876 89
* 1 11873
+ 11878 112
= 17 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 11877 11884
imp 11885 89
imp 11886 89
imp 11871 11887
imp 11888 89
imp 11889 89
imp 466 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 11763
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11749 11903
imp 2004 11904
imp 11905 89
imp 11864 11906
imp 11907 89
imp 11908 89
imp 11863 11909
imp 11910 89
spec 11860 6 2656
imp 2248 11784
imp 191 11784
= 380 8392
imp 11915 89
all 11916
imp 11917 89
+ 8397 112
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11918 11924
imp 11925 89
imp 11926 89
imp 10404 11927
imp 11928 89
imp 11929 89
imp 466 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
= 169 1088
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 204 11943
imp 11944 89
imp 11945 89
imp 11938 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 223 11951
imp 2243 11952
imp 11953 89
imp 11914 11954
imp 11955 89
imp 11956 89
imp 11913 11957
imp 11958 89
+ 1969 1
= 11960 2096
imp 11961 89
all 11962
imp 11963 89
* 17 359
+ 11965 1
= 11966 5
imp 11967 89
all 11968
imp 11969 89
= 8 11965
imp 11971 89
all 11972
imp 11973 89
= 1969 1
imp 11974 11975
imp 11970 11976
spec 214 1209 2656
spec 11977 489 11978
= 11755 5
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11984 11753
spec 1999 489 2656
spec 11985 1209 11986
mp 11666 11987 2656
mp 11964 11979 11988
mp 2101 11989 2656
imp 1005 1178
all 11991
all 11992
* 112 750
s 11994
+ 11995 1
= 11996 1014
imp 11997 89
all 11998
imp 11999 89
+ 1019 11994
= 17 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 12000 12006
imp 12007 89
imp 12008 89
imp 11993 12009
imp 12010 89
imp 12011 89
imp 466 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 11898 11959
imp 2243 12021
imp 8942 269
imp 1162 8959
all 12024
all 12025
imp 12026 1197
imp 12027 89
imp 12028 89
imp 466 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
= 169 970
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 204 12042
imp 12043 89
imp 12044 89
imp 12037 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 223 12050
imp 8938 12051
imp 12052 89
imp 2055 12053
imp 12054 89
imp 12055 89
imp 12023 12056
imp 12057 89
imp 11473 12058
imp 8938 12059
all 12060
spec 2080 112 2656
spec 12061 6 12062
spec 12022 1209 12063
mp 2004 12064 2656
* 112 757
s 12066
+ 12067 1
= 12068 11873
imp 12069 89
all 12070
imp 12071 89
+ 11878 12066
= 17 12073
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 12072 12078
imp 12079 89
imp 12080 89
imp 11871 12081
imp 12082 89
imp 12083 89
imp 466 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 2023 12092
imp 1005 2265
all 12094
all 12095
= 10407 1014
imp 12097 89
all 12098
imp 12099 89
+ 1019 10405
= 17 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12100 12106
imp 12107 89
imp 12108 89
imp 12096 12109
imp 12110 89
imp 12111 89
imp 466 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 11473 12120
all 12121
spec 1042 112 2656
spec 12122 5 12123
spec 12093 1 12124
mp 1968 12125 2656
mp 12020 12065 12126
subst 11959 1209 489 11990 12127
mp 11911 11912 12128
intro 12129
mp 11862 2656 12130
intro 12131
imp 11744 269
imp 2023 11763
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 11749 12138
imp 2004 12139
imp 12140 89
imp 12133 12141
imp 12142 89
imp 12143 89
imp 2009 12144
imp 12145 89
spec 11860 5 2656
imp 11826 268
imp 2292 11846
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 11831 12153
imp 2243 12154
imp 12155 89
imp 12148 12156
imp 12157 89
imp 12158 89
imp 2249 12159
imp 12160 89
imp 11759 12161
imp 11753 12162
imp 2023 12163
imp 11831 12164
imp 2243 12165
= 219 11832
imp 12167 89
all 12168
imp 12169 89
= 1012 0
imp 12171 269
= 8 8390
imp 12173 89
all 12174
imp 12175 89
s 8390
+ 12177 1
= 12178 970
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 12176 12183
imp 12184 89
imp 12185 89
imp 12037 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12170 12191
imp 8938 12192
imp 12193 89
imp 12172 12194
imp 12195 89
imp 12196 89
imp 12023 12197
imp 12198 89
imp 11842 12199
imp 11836 12200
imp 11473 12201
imp 12170 12202
imp 8938 12203
all 12204
= 380 970
imp 12206 89
all 12207
imp 12208 89
imp 9026 269
= 358 1163
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 614 12215
imp 12216 89
imp 12217 89
imp 10777 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 274 12223
imp 9021 12224
imp 12225 89
imp 270 12226
imp 12227 89
imp 12228 89
imp 12210 12229
imp 12230 89
imp 12209 12231
imp 552 12232
imp 9096 12233
imp 274 12234
imp 9021 12235
all 12236
all 12237
spec 2052 112 2656
spec 12238 489 12239
spec 12205 5 12240
spec 12166 1 12241
mp 2004 12242 2656
spec 229 168 2656
mp 11749 12243 12244
mp 1968 12245 2656
= 380 2096
imp 12247 89
all 12248
imp 12249 89
= 25 357
imp 12251 89
all 12252
imp 12253 89
imp 2325 108
imp 12254 12255
spec 125 1 2656
spec 124 168 12257
spec 12256 489 12258
mp 2095 12259 2656
spec 102 168 2656
mp 12250 12260 12261
mp 11659 12246 12262
mp 11665 12263 2656
mp 12146 12147 12264
intro 12265
mp 11862 2656 12266
intro 12267
mp 11666 12132 12268
intro 12269
dne 12270
intro 12271
mp 2101 2656 2656
intro 12273
intro 12274
mp 2103 2656 12275
intro 12276
dne 12277
mp 2101 12272 12278
intro 12279
mp 2095 2656 2656
intro 12281
intro 12282
mp 2103 2656 12283
intro 12284
dne 12285
mp 2095 12280 12286
intro 12287
mp 2104 2656 2656
intro 12289
intro 12290
mp 2106 2656 12291
intro 12292
dne 12293
mp 2104 12288 12294
intro 12295
mp 1968 2656 2656
intro 12297
intro 12298
mp 2106 2656 12299
intro 12300
dne 12301
mp 1968 12296 12302
intro 12303
mp 2107 12304 2656
mp 11862 2656 12305
intro 12306
gen 12307
mp 2109 11825 12308
intro 12309
dne 12310
mp 11779 2656 12311
intro 12312
gen 12313
mp 2120 2656 12314
intro 12315
dne 12316
intro 12317
gen 12318
mp 11687 11743 12319
intro 12320
gen 12321
mp 2124 11648 12322
intro 12323
= 7 1921
imp 12325 89
all 12326
imp 12327 89
imp 2008 268
imp 269 268
imp 2194 2281
imp 12331 89
imp 12332 89
imp 466 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
= 380 486
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 552 12346
imp 12347 89
imp 12348 89
imp 12341 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 301 12354
imp 2004 12355
imp 12356 89
imp 12330 12357
imp 12358 89
imp 12359 89
imp 12329 12360
imp 12361 89
imp 2059 12362
imp 204 12363
imp 1208 12364
imp 301 12365
imp 2004 12366
imp 2248 269
= 358 1088
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 614 12373
imp 12374 89
imp 12375 89
imp 9012 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 274 12381
imp 2243 12382
imp 12383 89
imp 270 12384
imp 12385 89
imp 12386 89
imp 12368 12387
imp 12388 89
imp 12345 12389
imp 552 12390
imp 1280 12391
imp 274 12392
imp 2243 12393
all 12394
= 358 970
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 614 12400
imp 12401 89
imp 12402 89
imp 12037 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 274 12408
imp 8938 12409
imp 12410 89
imp 270 12411
imp 12412 89
imp 12413 89
imp 12023 12414
imp 12415 89
imp 11477 12416
imp 552 12417
imp 11473 12418
imp 274 12419
imp 8938 12420
all 12421
all 12422
spec 2052 17 2656
spec 12423 1 12424
spec 12395 5 12425
spec 12367 1 12426
mp 1949 12427 2656
imp 1208 223
imp 1280 223
all 12430
spec 1388 17 2656
spec 9628 17 9633
mp 1695 12433 9635
mp 1949 12434 2656
mp 274 12432 12435
spec 12431 5 12436
spec 12429 1 12437
mp 1000 12438 2656
mp 223 12428 12439
mp 1000 12440 2656
spec 92 1 2656
mp 92 12441 12442
+ 453 1
= 12444 1921
imp 12445 89
all 12446
imp 12447 89
= 7 453
imp 12449 89
all 12450
imp 12451 89
= 169 6262
imp 12453 89
all 12454
imp 12455 89
= 6263 5
imp 12457 89
all 12458
imp 12459 89
imp 12460 186
imp 12456 12461
* 1 17
s 55
spec 5886 12464 5887
spec 12462 12463 12465
= 193 12464
= 6 1
imp 12468 186
spec 110 193 2656
spec 12469 12464 12470
= 1 453
= 453 1
spec 15 1 2656
spec 14 51 12474
= 1 10064
= 10064 1
s 7095
= 10072 193
add0 1
law 12480
refl 12478
law 12482
subst 12479 7095 1 12481 12483
addS 1 0
law 12485
subst 12477 12478 193 12484 12486
refl 11415
law 12488
subst 12476 11415 193 12487 12489
= 453 193
spec 56 1 2656
refl 12464
law 12493
subst 12491 55 1 12492 12494
subst 12473 193 11415 12490 12495
subst 12473 11415 219 12475 12496
subst 12472 12464 219 12497 12494
subst 12468 11415 219 12475 12490
subst 12468 219 12464 12498 12499
mp 12467 12471 12500
mp 12452 12466 12501
= 1070 1921
imp 12503 89
all 12504
imp 12505 89
= 12444 148
imp 12507 89
all 12508
imp 12509 89
= 6263 146
imp 12511 89
all 12512
imp 12513 89
imp 9713 12460
imp 12514 12515
+ 6176 1
= 12517 17
imp 12518 89
all 12519
imp 12520 89
= 12517 5
imp 12522 89
all 12523
imp 12524 89
imp 108 12525
imp 12521 12526
all 12527
spec 125 12464 2656
spec 12528 70 12529
spec 12516 12463 12530
= 6263 395
imp 12532 89
all 12533
imp 12534 89
imp 108 12535
imp 301 12536
imp 2004 12537
= 6263 8722
imp 12539 89
all 12540
imp 12541 89
imp 108 12542
imp 301 12543
imp 2243 12544
all 12545
spec 6280 17 6281
spec 12546 1 12547
spec 12538 1 12548
mp 1949 12549 2656
mp 223 12550 12439
mp 92 12551 12442
mp 12510 12531 12552
= 70 12463
spec 11280 12463 11281
spec 9932 1 9933
mp 12554 12555 12556
mp 12506 12553 12557
mp 12448 12502 12558
mp 12328 12443 12559
intro 12560
intro 12561
gen 12562
gen 12563
gen 12564
mp 2081 12324 12565
intro 12566
imp 5705 2085
imp 2243 12568
spec 11603 112 11604
spec 12569 51 12570
mp 2004 12571 2656
mp 2008 12572 2656
mp 2412 11598 12573
intro 12574
dne 12575
intro 12576
mp 2009 2656 12577
= 113 0
imp 12579 89
all 12580
imp 12581 89
imp 848 223
imp 610 12583
spec 9631 17 9632
spec 12584 0 12585
mp 274 12586 2656
imp 1766 848
spec 110 17 2656
spec 12588 0 12589
mp 268 12590 2656
mp 12582 12587 12591
mp 2134 11625 12592
intro 12593
dne 12594
intro 12595
mp 270 2656 12596
spec 2034 1 2656
mp 552 2656 2656
mp 1973 12599 2656
intro 12600
mp 1976 12297 12601
intro 12602
mp 1979 12598 12603
intro 12604
intro 12605
intro 12606
mp 2038 12597 12607
intro 12608
mp 2041 12578 12609
intro 12610
intro 12611
intro 12612
intro 12613
intro 12614
intro 12615
gen 12616
gen 12617
gen 12618
gen 12619
mp 2053 12567 12620
intro 12621
mp 186 2656 9871
intro 12623
dne 12624
intro 12625
gen 12626
gen 12627
mp 2000 12622 12628
intro 12629
mp 1987 2656 2656
intro 12631
intro 12632
mp 1989 2656 12633
intro 12634
dne 12635
mp 1984 2656 2656
intro 12637
intro 12638
mp 1986 12636 12639
intro 12640
dne 12641
mp 1949 12642 2656
mp 301 12643 2656
intro 12644
intro 12645
intro 12646
gen 12647
gen 12648
gen 12649
mp 1996 12630 12650
intro 12651
imp 1106 509
imp 12653 89
imp 12654 89
imp 466 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
= 7 6261
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 223 12668
imp 12669 89
imp 12670 89
imp 12663 12671
imp 12672 89
spec 1932 51 2656
spec 520 5 2656
mp 12663 2656 12675
mp 223 2656 2656
= 1 6261
spec 56 5 2656
refl 452
law 12680
subst 12678 452 5 12679 12681
subst 186 5 452 12682 2656
mp 12667 12677 12683
intro 12684
mp 12670 12676 12685
intro 12686
mp 12673 12674 12687
intro 12688
intro 12689
intro 12690
mp 1936 11597 12691
intro 12692
mp 1939 11596 12693
intro 12694
intro 12695
gen 12696
gen 12697
mp 1945 12652 12698
intro 12699
imp 1864 1103
all 12701
all 12702
imp 12703 1883
imp 12704 89
imp 12705 89
imp 466 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
* 112 127
s 12715
+ 12716 1
= 12717 1869
imp 12718 89
all 12719
imp 12720 89
+ 1874 12715
= 17 12722
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
imp 12721 12727
imp 12728 89
imp 12729 89
imp 12703 12730
imp 12731 89
imp 12732 89
imp 466 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 1130 12741
spec 1042 1 2656
spec 1041 0 12743
spec 12742 51 12744
spec 520 1 2656
mp 520 12745 12746
subst 12714 55 1 12492 12747
gen 12748
mp 1895 12700 12749
intro 12750
+ 2761 1390
= 169 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 1410
all 12757
all 12758
+ 3623 1416
s 12760
* 12761 5
s 12762
= 380 12763
imp 12764 89
all 12765
imp 12766 89
* 1 12763
+ 12768 112
= 17 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12767 12774
imp 12775 89
imp 12776 89
imp 12759 12777
imp 12778 89
imp 12779 89
imp 466 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
+ 1416 750
spec 7306 12791 7307
= 254 1639
imp 12793 89
imp 253 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 301 12799
imp 12800 89
imp 297 12801
imp 12802 89
imp 12803 89
all 12804
= 254 2761
imp 12806 89
imp 253 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 301 12812
imp 12813 89
imp 297 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
spec 309 1648 2656
spec 12819 1 12820
+ 2853 1639
= 169 12822
imp 12823 89
all 12824
imp 12825 89
imp 12826 1410
all 12827
all 12828
+ 2765 1648
s 12830
* 12831 5
s 12832
= 380 12833
imp 12834 89
all 12835
imp 12836 89
* 1 12833
+ 12838 112
= 17 12839
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
imp 12837 12844
imp 12845 89
imp 12846 89
imp 12829 12847
imp 12848 89
imp 12849 89
imp 466 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
spec 7306 1649 7307
= 254 2765
imp 12862 89
imp 253 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 301 12868
imp 12869 89
imp 297 12870
imp 12871 89
imp 12872 89
all 12873
= 254 2771
imp 12875 89
imp 253 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 301 12881
imp 12882 89
imp 297 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
spec 309 1639 2656
spec 12888 1 12889
= 902 359
= 935 750
= 1416 1
= 750 5
imp 1689 12894
= 7445 450
imp 12896 89
all 12897
imp 12898 89
+ 1700 757
= 12900 17
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12899 12905
imp 12906 89
imp 1695 12907
imp 12908 89
imp 12895 12909
imp 12910 89
= 757 17
imp 1689 12912
= 3584 112
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 3583 12918
imp 12919 89
imp 1695 12920
imp 12921 89
imp 12913 12922
imp 12923 89
imp 2739 5429
imp 12924 12925
imp 4299 104
imp 3596 12927
all 12928
imp 268 3941
= 1051 359
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 952 12935
imp 12936 89
imp 274 12937
imp 12938 89
imp 12930 12939
imp 12940 89
imp 268 5931
= 314 359
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 253 12947
imp 12948 89
imp 274 12949
imp 12950 89
imp 12942 12951
imp 12952 89
imp 12953 104
imp 12941 12954
all 12955
all 12956
spec 1067 5 2656
spec 12957 450 12958
spec 12929 750 12959
spec 12926 1 12960
imp 1689 5429
= 3584 5
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 3583 12967
imp 12968 89
imp 1695 12969
imp 12970 89
imp 12962 12971
imp 12972 89
= 280 2771
imp 12974 89
imp 278 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 274 12980
imp 12981 89
imp 270 12982
imp 12983 89
+ 3023 2765
= 169 12985
imp 12986 89
all 12987
imp 12988 89
imp 12989 1410
all 12990
all 12991
s 12822
* 12993 5
s 12994
= 1589 12995
imp 12996 89
all 12997
imp 12998 89
* 1 12995
+ 13000 359
= 17 13001
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 12999 13006
imp 13007 89
imp 13008 89
imp 12992 13009
imp 13010 89
imp 13011 89
imp 466 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 3180 2701
= 7 1416
imp 13022 89
all 13023
imp 13024 89
* 935 902
+ 13026 1
= 13027 3623
imp 13028 89
imp 13025 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 9538 13034
imp 13035 89
imp 13021 13036
imp 13037 89
+ 7446 1
= 13039 3851
imp 13040 89
all 13041
imp 13042 89
+ 3856 1469
= 17 13044
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 13043 13049
imp 13050 89
imp 13051 89
imp 3847 13052
imp 13053 89
imp 13054 89
imp 466 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 4522 4212
* 2761 3623
+ 13065 1
= 13066 2771
imp 13067 89
imp 4531 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 4527 13073
imp 13074 89
imp 13064 13075
imp 13076 89
+ 4494 1
= 13078 4641
imp 13079 89
all 13080
imp 13081 89
+ 4646 2853
= 17 13083
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 13082 13088
imp 13089 89
imp 13090 89
imp 4637 13091
imp 13092 89
imp 13093 89
imp 466 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
= 2761 0
imp 13103 4378
= 219 2765
imp 13105 89
all 13106
imp 13107 89
= 7 2771
imp 13109 89
all 13110
imp 13111 89
* 2765 1639
+ 13113 1
= 13114 2853
imp 13115 89
imp 13112 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13108 13121
imp 13122 89
imp 13104 13123
imp 13124 89
= 3657 4019
imp 13126 89
all 13127
imp 13128 89
+ 4024 1390
= 17 13130
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 13129 13135
imp 13136 89
imp 13137 89
imp 4015 13138
imp 13139 89
imp 13140 89
imp 466 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
= 3608 1639
imp 13150 89
imp 3606 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 3602 13156
imp 13157 89
imp 3598 13158
imp 13159 89
+ 3106 2771
= 169 13161
imp 13162 89
all 13163
imp 13164 89
imp 13165 1410
all 13166
all 13167
+ 2939 2761
s 13169
* 13170 5
s 13171
= 1477 13172
imp 13173 89
all 13174
imp 13175 89
* 1 13172
+ 13177 750
= 17 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
imp 13185 89
imp 13168 13186
imp 13187 89
imp 13188 89
imp 466 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
= 396 2853
imp 13198 89
imp 394 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 610 13204
imp 13205 89
imp 7355 13206
imp 13207 89
imp 13208 2928
imp 13197 13209
imp 13160 13210
imp 13149 13211
imp 13125 13212
imp 13102 13213
= 169 3188
imp 13215 89
all 13216
imp 13217 89
imp 13218 1410
all 13219
all 13220
+ 4639 1
s 3023
* 13223 5
s 13224
= 13222 13225
imp 13226 89
all 13227
imp 13228 89
* 1 13225
+ 13230 2939
= 17 13231
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 13229 13236
imp 13237 89
imp 13238 89
imp 13221 13239
imp 13240 89
imp 13241 89
imp 466 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
= 2765 0
imp 13251 4522
= 219 2771
imp 13253 89
all 13254
imp 13255 89
= 7 2853
imp 13257 89
all 13258
imp 13259 89
* 2771 2761
+ 13261 1
= 13262 2939
imp 13263 89
imp 13260 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13256 13269
imp 13270 89
imp 13252 13271
imp 13272 89
= 3693 4186
imp 13274 89
all 13275
imp 13276 89
+ 4191 1648
= 17 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 13277 13283
imp 13284 89
imp 13285 89
imp 4182 13286
imp 13287 89
imp 13288 89
imp 466 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
= 3761 2761
imp 13298 89
imp 3731 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 3727 13304
imp 13305 89
imp 3759 13306
imp 13307 89
+ 3188 2853
= 169 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 1410
all 13314
all 13315
s 12985
* 13317 5
s 13318
= 358 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 127
= 17 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
imp 13332 89
imp 13316 13333
imp 13334 89
imp 13335 89
imp 466 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
= 254 2939
imp 13345 89
imp 253 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 301 13351
imp 13352 89
imp 297 13353
imp 13354 89
= 935 1
imp 13355 13356
imp 13344 13357
imp 13308 13358
imp 13297 13359
imp 13273 13360
imp 13250 13361
all 13362
= 169 3267
imp 13364 89
all 13365
imp 13366 89
imp 13367 1410
all 13368
all 13369
+ 13223 1
s 3106
* 13372 5
s 13373
= 13371 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 3023
= 17 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
imp 13387 89
imp 13370 13388
imp 13389 89
imp 13390 89
imp 466 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
= 2771 0
imp 13400 13103
= 219 2853
imp 13402 89
all 13403
imp 13404 89
= 7 2939
imp 13406 89
all 13407
imp 13408 89
* 2853 2765
+ 13410 1
= 13411 3023
imp 13412 89
imp 13409 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13405 13418
imp 13419 89
imp 13401 13420
imp 13421 89
= 3848 4352
imp 13423 89
all 13424
imp 13425 89
+ 4357 3623
= 17 13427
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13426 13432
imp 13433 89
imp 13434 89
imp 4348 13435
imp 13436 89
imp 13437 89
imp 466 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 3877 268
* 1390 112
+ 13448 1
= 13449 2765
imp 13450 89
imp 3886 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 3882 13456
imp 13457 89
imp 13447 13458
imp 13459 89
+ 3267 2939
= 169 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 1410
all 13466
all 13467
s 13161
* 13469 5
s 13470
= 358 13471
imp 13472 89
all 13473
imp 13474 89
* 1 13471
+ 13476 127
= 17 13477
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 13475 13482
imp 13483 89
imp 13484 89
imp 13468 13485
imp 13486 89
imp 13487 89
imp 466 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
= 254 3023
imp 13497 89
imp 253 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 301 13503
imp 13504 89
imp 297 13505
imp 13506 89
imp 13507 402
imp 13496 13508
imp 13460 13509
imp 13446 13510
imp 13422 13511
imp 13399 13512
all 13513
all 13514
= 169 3347
imp 13516 89
all 13517
imp 13518 89
imp 13519 1410
all 13520
all 13521
+ 13372 1
s 3188
* 13524 5
s 13525
= 13523 13526
imp 13527 89
all 13528
imp 13529 89
* 1 13526
+ 13531 3106
= 17 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13530 13537
imp 13538 89
imp 13539 89
imp 13522 13540
imp 13541 89
imp 13542 89
imp 466 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
= 2853 0
imp 13552 13251
= 219 2939
imp 13554 89
all 13555
imp 13556 89
= 7 3023
imp 13558 89
all 13559
imp 13560 89
* 2939 2771
+ 13562 1
= 13563 3106
imp 13564 89
imp 13561 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 13557 13570
imp 13571 89
imp 13553 13572
imp 13573 89
= 1477 4496
imp 13575 89
all 13576
imp 13577 89
+ 4501 750
= 17 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13578 13584
imp 13585 89
imp 13586 89
imp 4492 13587
imp 13588 89
imp 13589 89
imp 466 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
= 1507 2771
imp 13599 89
imp 394 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 610 13605
imp 13606 89
imp 1506 13607
imp 13608 89
+ 3347 3023
= 169 13610
imp 13611 89
all 13612
imp 13613 89
imp 13614 1410
all 13615
all 13616
s 13309
* 13618 5
s 13619
= 358 13620
imp 13621 89
all 13622
imp 13623 89
* 1 13620
+ 13625 127
= 17 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 13624 13631
imp 13632 89
imp 13633 89
imp 13617 13634
imp 13635 89
imp 13636 89
imp 466 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
= 254 3106
imp 13646 89
imp 253 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 301 13652
imp 13653 89
imp 297 13654
imp 13655 89
imp 13656 402
imp 13645 13657
imp 13609 13658
imp 13598 13659
imp 13574 13660
imp 13551 13661
all 13662
all 13663
all 13664
= 169 3417
imp 13666 89
all 13667
imp 13668 89
imp 13669 1410
all 13670
all 13671
+ 13524 1
s 3267
* 13674 5
s 13675
= 13673 13676
imp 13677 89
all 13678
imp 13679 89
* 1 13676
+ 13681 3188
= 17 13682
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13680 13687
imp 13688 89
imp 13689 89
imp 13672 13690
imp 13691 89
imp 13692 89
imp 466 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
= 2939 0
imp 13702 1446
= 219 3023
imp 13704 89
all 13705
imp 13706 89
= 7 3106
imp 13708 89
all 13709
imp 13710 89
* 3023 359
+ 13712 1
= 13713 3188
imp 13714 89
imp 13711 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13707 13720
imp 13721 89
imp 13703 13722
imp 13723 89
= 1477 4641
imp 13725 89
all 13726
imp 13727 89
+ 4646 750
= 17 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
imp 13736 89
imp 4637 13737
imp 13738 89
imp 13739 89
imp 466 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
+ 3417 3106
= 169 13749
imp 13750 89
all 13751
imp 13752 89
imp 13753 1410
all 13754
all 13755
s 13461
* 13757 5
s 13758
= 358 13759
imp 13760 89
all 13761
imp 13762 89
* 1 13759
+ 13764 127
= 17 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13763 13770
imp 13771 89
imp 13772 89
imp 13756 13773
imp 13774 89
imp 13775 89
imp 466 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
= 254 3188
imp 13785 89
imp 253 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
imp 301 13791
imp 13792 89
imp 297 13793
imp 13794 89
imp 13795 402
imp 13784 13796
imp 1518 13797
imp 13748 13798
imp 13724 13799
imp 13701 13800
all 13801
all 13802
all 13803
all 13804
= 169 3473
imp 13806 89
all 13807
imp 13808 89
imp 13809 1410
all 13810
all 13811
s 3347
* 13813 5
s 13814
= 1415 13815
imp 13816 89
all 13817
imp 13818 89
* 1 13815
+ 13820 902
= 17 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13819 13826
imp 13827 89
imp 13828 89
imp 13812 13829
imp 13830 89
imp 13831 89
imp 466 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
= 1457 3267
imp 13841 89
imp 1455 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 1451 13847
imp 13848 89
imp 1447 13849
imp 13850 89
= 1477 13225
imp 13852 89
all 13853
imp 13854 89
+ 13230 750
= 17 13856
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 13855 13861
imp 13862 89
imp 13863 89
imp 13221 13864
imp 13865 89
imp 13866 89
imp 466 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
+ 3473 3188
= 169 13876
imp 13877 89
all 13878
imp 13879 89
imp 13880 1410
all 13881
all 13882
s 13610
* 13884 5
s 13885
= 358 13886
imp 13887 89
all 13888
imp 13889 89
* 1 13886
+ 13891 127
= 17 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13890 13897
imp 13898 89
imp 13899 89
imp 13883 13900
imp 13901 89
imp 13902 89
imp 466 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
= 254 3267
imp 13912 89
imp 253 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 301 13918
imp 13919 89
imp 297 13920
imp 13921 89
imp 13922 402
imp 13911 13923
imp 1518 13924
imp 13875 13925
imp 13851 13926
imp 13840 13927
all 13928
all 13929
all 13930
all 13931
all 13932
v n28
= 169 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 1410
all 13939
all 13940
s 3417
* 13942 5
s 13943
= 1415 13944
imp 13945 89
all 13946
imp 13947 89
* 1 13944
+ 13949 902
= 17 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13948 13955
imp 13956 89
imp 13957 89
imp 13941 13958
imp 13959 89
imp 13960 89
imp 466 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
= 1457 3347
imp 13970 89
imp 1455 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 1451 13976
imp 13977 89
imp 1447 13978
imp 13979 89
+ 13934 1469
= 169 13981
imp 13982 89
all 13983
imp 13984 89
imp 13985 1410
all 13986
all 13987
+ 3417 935
s 13989
* 13990 5
s 13991
= 358 13992
imp 13993 89
all 13994
imp 13995 89
* 1 13992
+ 13997 127
= 17 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13996 14003
imp 14004 89
imp 14005 89
imp 13988 14006
imp 14007 89
imp 14008 89
imp 466 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
= 254 3347
imp 14018 89
imp 253 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 301 14024
imp 14025 89
imp 297 14026
imp 14027 89
imp 14028 402
imp 14017 14029
imp 1518 14030
imp 1505 14031
imp 13980 14032
imp 13969 14033
all 14034
all 14035
all 14036
all 14037
all 14038
all 14039
= 1457 3417
imp 14041 89
imp 1455 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 1451 14047
imp 14048 89
imp 1447 14049
imp 14050 89
= 254 3417
imp 14052 89
imp 253 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 301 14058
imp 14059 89
imp 297 14060
imp 14061 89
imp 14062 402
imp 1555 14063
imp 1518 14064
imp 1505 14065
imp 14051 14066
imp 1444 14067
all 14068
all 14069
all 14070
all 14071
all 14072
all 14073
all 14074
spec 1580 2765 2656
spec 14075 2761 14076
spec 14040 1390 14077
spec 13933 1639 14078
spec 13805 1648 14079
spec 13665 902 14080
spec 13515 757 14081
spec 13363 17 14082
spec 13214 5 14083
mp 4521 14084 2656
mp 13077 14085 2656
mp 13063 14086 2656
mp 13038 14087 2656
mp 13020 14088 2656
mp 12984 14089 2656
subst 12973 757 5 14090 2656
mp 12911 12961 14091
mp 1765 14092 2656
refl 750
law 14094
subst 2591 750 1 14093 14095
= 1457 2853
imp 14097 89
imp 1455 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 1451 14103
imp 14104 89
imp 1447 14105
imp 14106 89
= 1415 12995
imp 14108 89
all 14109
imp 14110 89
+ 13000 902
= 17 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14111 14117
imp 14118 89
imp 14119 89
imp 12992 14120
imp 14121 89
imp 14122 89
imp 466 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
= 4638 13172
imp 14132 89
all 14133
imp 14134 89
+ 13177 935
= 17 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
imp 14143 89
imp 13168 14144
imp 14145 89
imp 14146 89
imp 466 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
= 4669 2939
imp 14156 89
imp 2668 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 2664 14162
imp 14163 89
imp 4667 14164
imp 14165 89
= 1507 2853
imp 14167 89
imp 394 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 610 14173
imp 14174 89
imp 1506 14175
imp 14176 89
imp 2739 5706
imp 14177 14178
imp 13197 14179
imp 4892 14180
imp 14166 14181
imp 14155 14182
= 5380 13319
imp 14184 89
all 14185
imp 14186 89
+ 13324 1416
= 17 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14187 14193
imp 14194 89
imp 14195 89
imp 13316 14196
imp 14197 89
imp 14198 89
imp 466 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 2701 2659
* 902 757
+ 14209 1
= 14210 3023
imp 14211 89
imp 2710 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 2706 14217
imp 14218 89
imp 14208 14219
imp 14220 89
= 359 750
imp 1689 14222
= 1477 450
imp 14224 89
all 14225
imp 14226 89
+ 1700 750
= 14228 757
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
imp 14227 14233
imp 14234 89
imp 1695 14235
imp 14236 89
imp 14223 14237
imp 14238 89
= 7445 13319
imp 14240 89
all 14241
imp 14242 89
+ 13324 757
= 17 14244
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 14243 14249
imp 14250 89
imp 14251 89
imp 13316 14252
imp 14253 89
imp 14254 89
imp 466 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
= 8086 2939
imp 14264 89
imp 7478 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 2230 14270
imp 14271 89
imp 8084 14272
imp 14273 89
imp 1765 8909
imp 14274 14275
imp 14263 14276
imp 14239 14277
imp 14221 14278
imp 14207 14279
all 14280
= 13039 13471
imp 14282 89
all 14283
imp 14284 89
+ 13476 1469
= 17 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14285 14291
imp 14292 89
imp 14293 89
imp 13468 14294
imp 14295 89
imp 14296 89
imp 466 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
= 13027 3106
imp 14306 89
imp 13025 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 9538 14312
imp 14313 89
imp 13021 14314
imp 14315 89
= 750 757
imp 1689 14317
= 12900 902
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 12899 14323
imp 14324 89
imp 1695 14325
imp 14326 89
imp 14318 14327
imp 14328 89
= 1589 13471
imp 14330 89
all 14331
imp 14332 89
+ 13476 359
= 17 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14333 14339
imp 14340 89
imp 14341 89
imp 13468 14342
imp 14343 89
imp 14344 89
imp 466 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
= 280 3023
imp 14354 89
imp 278 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 274 14360
imp 14361 89
imp 270 14362
imp 14363 89
imp 1765 5966
imp 14364 14365
imp 14353 14366
imp 14329 14367
imp 14316 14368
imp 14305 14369
all 14370
all 14371
= 3657 13620
imp 14373 89
all 14374
imp 14375 89
+ 13625 1390
= 17 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14376 14382
imp 14383 89
imp 14384 89
imp 13617 14385
imp 14386 89
imp 14387 89
imp 466 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
= 3608 3188
imp 14397 89
imp 3606 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 3602 14403
imp 14404 89
imp 3598 14405
imp 14406 89
= 112 902
imp 1689 14408
= 1701 935
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 1699 14414
imp 14415 89
imp 1695 14416
imp 14417 89
imp 14409 14418
imp 14419 89
= 1589 13620
imp 14421 89
all 14422
imp 14423 89
+ 13625 359
= 17 14425
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 14424 14430
imp 14431 89
imp 14432 89
imp 13617 14433
imp 14434 89
imp 14435 89
imp 466 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
= 280 3106
imp 14445 89
imp 278 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 274 14451
imp 14452 89
imp 270 14453
imp 14454 89
imp 14455 1767
imp 14444 14456
imp 14420 14457
imp 14407 14458
imp 14396 14459
all 14460
all 14461
all 14462
= 3693 13759
imp 14464 89
all 14465
imp 14466 89
+ 13764 1648
= 17 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14467 14473
imp 14474 89
imp 14475 89
imp 13756 14476
imp 14477 89
imp 14478 89
imp 466 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
= 3733 3267
imp 14488 89
imp 3731 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 3727 14494
imp 14495 89
imp 3723 14496
imp 14497 89
= 1589 13759
imp 14499 89
all 14500
imp 14501 89
+ 13764 359
= 17 14503
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 14502 14508
imp 14509 89
imp 14510 89
imp 13756 14511
imp 14512 89
imp 14513 89
imp 466 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
= 280 3188
imp 14523 89
imp 278 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 274 14529
imp 14530 89
imp 270 14531
imp 14532 89
imp 14533 1767
imp 14522 14534
imp 1712 14535
imp 14498 14536
imp 14487 14537
all 14538
all 14539
all 14540
all 14541
= 1415 13886
imp 14543 89
all 14544
imp 14545 89
+ 13891 902
= 17 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14546 14552
imp 14553 89
imp 14554 89
imp 13883 14555
imp 14556 89
imp 14557 89
imp 466 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
= 1589 13886
imp 14567 89
all 14568
imp 14569 89
+ 13891 359
= 17 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
imp 14578 89
imp 13883 14579
imp 14580 89
imp 14581 89
imp 466 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
= 280 3267
imp 14591 89
imp 278 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 274 14597
imp 14598 89
imp 270 14599
imp 14600 89
imp 14601 1767
imp 14590 14602
imp 1712 14603
imp 13980 14604
imp 14566 14605
all 14606
all 14607
all 14608
all 14609
all 14610
= 1415 13992
imp 14612 89
all 14613
imp 14614 89
+ 13997 902
= 17 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14615 14621
imp 14622 89
imp 14623 89
imp 13988 14624
imp 14625 89
imp 14626 89
imp 466 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
= 1589 13992
imp 14636 89
all 14637
imp 14638 89
+ 13997 359
= 17 14640
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
imp 14639 14645
imp 14646 89
imp 14647 89
imp 13988 14648
imp 14649 89
imp 14650 89
imp 466 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
= 280 3347
imp 14660 89
imp 278 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 274 14666
imp 14667 89
imp 270 14668
imp 14669 89
imp 14670 1767
imp 14659 14671
imp 1712 14672
imp 14051 14673
imp 14635 14674
all 14675
all 14676
all 14677
all 14678
all 14679
all 14680
spec 14681 1390 2656
spec 14611 359 14682
spec 14542 127 14683
spec 14463 112 14684
spec 14372 17 14685
spec 14281 5 14686
spec 14183 1 14687
mp 14131 14688 2656
mp 14107 14689 2656
mp 1712 14690 2656
mp 13020 14691 2656
mp 12984 14692 2656
mp 1765 14693 2656
subst 5706 1 750 14096 14694
= 935 127
imp 1689 14696
= 5380 450
imp 14698 89
all 14699
imp 14700 89
+ 1700 1416
= 14702 359
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 14701 14707
imp 14708 89
imp 1695 14709
imp 14710 89
imp 14697 14711
imp 14712 89
= 1416 359
imp 1689 14714
= 13039 450
imp 14716 89
all 14717
imp 14718 89
+ 1700 1469
= 14720 750
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 14719 14725
imp 14726 89
imp 1695 14727
imp 14728 89
imp 14715 14729
imp 14730 89
imp 6011 12893
imp 14731 14732
imp 4932 104
imp 4287 14734
all 14735
= 1051 902
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 952 14741
imp 14742 89
imp 274 14743
imp 14744 89
imp 2558 14745
imp 14746 89
imp 6041 104
imp 14747 14748
all 14749
all 14750
spec 1067 127 2656
spec 14751 450 14752
spec 14736 935 14753
spec 14733 112 14754
imp 1689 12893
= 14720 5
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14719 14761
imp 14762 89
imp 1695 14763
imp 14764 89
imp 14756 14765
imp 14766 89
imp 4522 4378
* 2761 1639
+ 14769 1
= 14770 2853
imp 14771 89
imp 4531 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 4527 14777
imp 14778 89
imp 14768 14779
imp 14780 89
imp 13103 4522
* 2765 2761
+ 14783 1
= 14784 2939
imp 14785 89
imp 13112 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 13108 14791
imp 14792 89
imp 14782 14793
imp 14794 89
= 2670 2939
imp 14796 89
imp 2668 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 2664 14802
imp 14803 89
imp 2660 14804
imp 14805 89
= 1469 1
imp 14806 14807
imp 14155 14808
imp 4095 14809
imp 4044 14810
imp 14795 14811
imp 13102 14812
imp 13251 13103
* 2771 2765
+ 14815 1
= 14816 3023
imp 14817 89
imp 13260 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 13256 14823
imp 14824 89
imp 14814 14825
imp 14826 89
imp 4212 4045
* 3623 1648
+ 14829 1
= 14830 2765
imp 14831 89
imp 4221 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 4217 14837
imp 14838 89
imp 14828 14839
imp 14840 89
= 1390 1
imp 13507 14842
imp 13344 14843
imp 14841 14844
imp 4211 14845
imp 14827 14846
imp 13250 14847
all 14848
imp 13400 13251
* 2853 2771
+ 14851 1
= 14852 3106
imp 14853 89
imp 13409 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 13405 14859
imp 14860 89
imp 14850 14861
imp 14862 89
imp 4378 268
* 1639 112
+ 14865 1
= 14866 2771
imp 14867 89
imp 4387 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 4383 14873
imp 14874 89
imp 14864 14875
imp 14876 89
imp 13496 13657
imp 14877 14878
imp 4377 14879
imp 14863 14880
imp 13399 14881
all 14882
all 14883
imp 13552 13400
* 2939 2853
+ 14886 1
= 14887 3188
imp 14888 89
imp 13561 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 13557 14894
imp 14895 89
imp 14885 14896
imp 14897 89
imp 13645 13796
imp 14177 14899
imp 13598 14900
imp 14898 14901
imp 13551 14902
all 14903
all 14904
all 14905
= 13713 3267
imp 14907 89
imp 13711 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 13707 14913
imp 14914 89
imp 13703 14915
imp 14916 89
imp 13784 13923
imp 1518 14918
imp 13748 14919
imp 14917 14920
imp 13701 14921
all 14922
all 14923
all 14924
all 14925
imp 13911 14029
imp 1518 14927
imp 13875 14928
imp 13980 14929
imp 13840 14930
all 14931
all 14932
all 14933
all 14934
all 14935
imp 14017 14063
imp 1518 14937
imp 1505 14938
imp 14051 14939
imp 13969 14940
all 14941
all 14942
all 14943
all 14944
all 14945
all 14946
= 1457 3473
imp 14948 89
imp 1455 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 1451 14954
imp 14955 89
imp 1447 14956
imp 14957 89
= 254 3473
imp 14959 89
imp 253 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 301 14965
imp 14966 89
imp 297 14967
imp 14968 89
imp 14969 402
imp 1555 14970
imp 1518 14971
imp 1505 14972
imp 14958 14973
imp 1444 14974
all 14975
all 14976
all 14977
all 14978
all 14979
all 14980
all 14981
spec 1580 2771 2656
spec 14982 2761 14983
spec 14947 1390 14984
spec 14936 1639 14985
spec 14926 3623 14986
spec 14906 1469 14987
spec 14884 1416 14988
spec 14849 359 14989
spec 14813 127 14990
mp 4521 14991 2656
mp 14781 14992 2656
mp 3876 14993 2656
mp 3927 14994 2656
mp 14131 14995 2656
mp 14107 14996 2656
subst 14767 1416 127 14997 2656
mp 14713 14755 14998
mp 1712 14999 2656
subst 12893 112 750 14695 15000
mp 12892 2656 15001
intro 15002
gen 15003
mp 7315 7317 15004
intro 15005
dne 15006
mp 12891 2656 15007
intro 15008
gen 15009
mp 12874 12890 15010
intro 15011
dne 15012
mp 2760 2656 15013
intro 15014
gen 15015
mp 12860 12861 15016
intro 15017
dne 15018
mp 2759 2656 15019
intro 15020
gen 15021
mp 7315 7317 15022
intro 15023
dne 15024
mp 2727 2656 15025
intro 15026
gen 15027
mp 12805 12821 15028
intro 15029
dne 15030
mp 2700 2656 15031
intro 15032
gen 15033
mp 12790 12792 15034
intro 15035
dne 15036
intro 15037
intro 15038
intro 15039
intro 15040
intro 15041
intro 15042
gen 15043
gen 15044
gen 15045
gen 15046
gen 15047
gen 15048
gen 15049
intro 15050
intro 15051
intro 15052
intro 15053
gen 15054
gen 15055
gen 15056
gen 15057
gen 15058
gen 15059
mp 1860 12751 15060
intro 15061
= 9941 935
imp 15063 89
imp 253 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 301 15069
imp 15070 89
imp 12330 15071
imp 15072 89
imp 268 1328
+ 12715 1
= 15075 1416
imp 15076 89
imp 278 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 274 15082
imp 15083 89
imp 15074 15084
imp 15085 89
= 1070 1416
imp 15087 89
imp 278 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 274 15093
imp 15094 89
imp 1069 15095
imp 15096 89
imp 15097 1766
imp 15086 15098
= 147 1469
imp 15100 89
imp 394 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 610 15106
imp 15107 89
imp 1329 15108
imp 15109 89
= 396 1469
imp 15111 89
imp 394 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 610 15117
imp 15118 89
imp 7355 15119
imp 15120 89
imp 15121 104
imp 15110 15122
all 15123
= 1070 1390
imp 15125 89
imp 278 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 274 15131
imp 15132 89
imp 1069 15133
imp 15134 89
imp 15135 104
imp 1747 15136
all 15137
all 15138
spec 1086 902 2656
spec 15139 5 15140
spec 15124 17 15141
spec 15099 1 15142
imp 191 1328
= 11960 1416
imp 15145 89
imp 336 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 223 15151
imp 15152 89
imp 15144 15153
imp 15154 89
* 902 750
s 15156
+ 15157 1
= 15158 1530
imp 15159 89
all 15160
imp 15161 89
+ 1535 15156
= 17 15163
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 15162 15168
imp 15169 89
imp 15170 89
imp 1526 15171
imp 15172 89
imp 15173 89
imp 466 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
+ 1648 1390
= 169 15183
imp 15184 89
all 15185
imp 15186 89
imp 15187 1410
all 15188
all 15189
+ 1469 1416
s 15191
* 15192 5
s 15193
= 1589 15194
imp 15195 89
all 15196
imp 15197 89
* 1 15194
+ 15199 359
= 17 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 15198 15205
imp 15206 89
imp 15207 89
imp 15190 15208
imp 15209 89
imp 15210 89
imp 466 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
= 380 15194
imp 15220 89
all 15221
imp 15222 89
+ 15199 112
= 17 15224
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 15223 15229
imp 15230 89
imp 15231 89
imp 15190 15232
imp 15233 89
imp 15234 89
imp 466 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 15243 402
imp 15219 15244
+ 3623 1648
= 169 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 1410
all 15251
all 15252
s 1519
* 15254 5
s 15255
= 358 15256
imp 15257 89
all 15258
imp 15259 89
* 1 15256
+ 15261 127
= 17 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 15260 15267
imp 15268 89
imp 15269 89
imp 15253 15270
imp 15271 89
imp 15272 89
imp 466 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
= 380 15256
imp 15282 89
all 15283
imp 15284 89
+ 15261 112
= 17 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15285 15291
imp 15292 89
imp 15293 89
imp 15253 15294
imp 15295 89
imp 15296 89
imp 466 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 104
imp 15281 15306
all 15307
+ 757 750
spec 5511 15309 5512
spec 15308 5 15310
spec 15245 1289 15311
mp 1555 15312 2656
= 380 1419
imp 15314 89
all 15315
imp 15316 89
+ 1424 112
= 17 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15317 15323
imp 15324 89
imp 15325 89
imp 1413 15326
imp 15327 89
imp 15328 89
imp 466 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
* 935 112
s 15338
+ 15339 1
= 15340 15194
imp 15341 89
all 15342
imp 15343 89
+ 15199 15338
= 17 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 15344 15350
imp 15351 89
imp 15352 89
imp 15190 15353
imp 15354 89
imp 15355 89
imp 466 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15337 15364
+ 3623 750
= 169 15366
imp 15367 89
all 15368
imp 15369 89
imp 15370 1410
all 15371
all 15372
s 3621
+ 15374 1
+ 1390 127
s 15376
* 15377 5
s 15378
= 15375 15379
imp 15380 89
all 15381
imp 15382 89
* 1 15379
+ 15384 3621
= 17 15385
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
imp 15383 15390
imp 15391 89
imp 15392 89
imp 15373 15393
imp 15394 89
imp 15395 89
imp 466 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 2431 15404
all 15405
= 380 7448
imp 15407 89
all 15408
imp 15409 89
+ 7453 112
= 17 15411
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
imp 15410 15416
imp 15417 89
imp 15418 89
imp 7444 15419
imp 15420 89
imp 15421 89
imp 466 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
+ 1639 750
= 169 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 1410
all 15436
all 15437
+ 1648 127
s 15439
* 15440 5
s 15441
= 1291 15442
imp 15443 89
all 15444
imp 15445 89
* 1 15442
+ 15447 1289
= 17 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 15446 15453
imp 15454 89
imp 15455 89
imp 15438 15456
imp 15457 89
imp 15458 89
imp 466 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 2431 15467
all 15468
all 15469
imp 15430 15470
imp 1285 1410
all 15472
all 15473
imp 15474 1309
imp 15475 89
imp 15476 89
imp 466 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 2431 15485
all 15486
all 15487
imp 2431 15488
all 15489
spec 1326 450 2656
spec 15490 757 15491
spec 15471 359 15492
mp 1444 15493 2656
spec 15406 750 15494
spec 15365 112 15495
mp 1505 15496 2656
mp 15182 15313 15497
subst 331 5 1289 15498 7145
= 4669 1416
imp 15500 89
imp 2668 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 2664 15506
imp 15507 89
imp 4667 15508
imp 15509 89
= 8723 750
imp 15511 89
imp 7478 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 2230 15517
imp 15518 89
imp 9353 15519
imp 15520 89
* 750 127
= 15522 0
imp 15523 191
= 219 4682
imp 15525 89
all 15526
imp 15527 89
= 7 15156
imp 15529 89
all 15530
imp 15531 89
* 4682 5
+ 15533 1
= 15534 1416
imp 15535 89
imp 15532 15536
imp 15537 89
imp 15538 89
all 15539
imp 15540 89
imp 15528 15541
imp 15542 89
imp 15524 15543
imp 15544 89
imp 15521 15545
imp 15510 15546
imp 2230 15547
imp 2664 15548
= 7529 1469
imp 15550 89
imp 2710 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 2706 15556
imp 15557 89
imp 7528 15558
imp 15559 89
* 750 5
+ 15561 1
= 15562 17
imp 15563 89
imp 1455 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 1451 15569
imp 15570 89
imp 8131 15571
imp 15572 89
= 4682 0
imp 15574 191
= 219 15156
imp 15576 89
all 15577
imp 15578 89
* 935 757
= 7 15580
imp 15581 89
all 15582
imp 15583 89
* 15156 5
+ 15585 1
= 15586 1469
imp 15587 89
imp 15584 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 15579 15593
imp 15594 89
imp 15575 15595
imp 15596 89
imp 15573 15597
imp 15560 15598
imp 1451 15599
imp 2706 15600
all 15601
imp 3180 269
* 935 17
+ 15604 1
= 15605 1390
imp 15606 89
imp 13025 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 9538 15612
imp 15613 89
imp 15603 15614
imp 15615 89
= 2537 0
imp 15617 191
= 219 15338
imp 15619 89
all 15620
imp 15621 89
= 7 3636
imp 15623 89
all 15624
imp 15625 89
* 15338 5
+ 15627 1
= 15628 1390
imp 15629 89
imp 15626 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15622 15635
imp 15636 89
imp 15618 15637
imp 15638 89
imp 1351 15639
imp 15616 15640
imp 274 15641
imp 9538 15642
all 15643
all 15644
= 147 1648
imp 15646 89
imp 394 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 610 15652
imp 15653 89
imp 1329 15654
imp 15655 89
= 1364 1648
imp 15657 89
imp 1362 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 1357 15663
imp 15664 89
imp 1353 15665
imp 15666 89
imp 1351 15667
imp 15656 15668
imp 274 15669
imp 610 15670
all 15671
all 15672
all 15673
spec 1383 902 2656
spec 15674 359 15675
spec 15645 112 15676
spec 15602 127 15677
spec 15549 17 15678
imp 15430 223
spec 8753 757 8755
spec 15680 359 15681
mp 1444 15682 2656
mp 1451 15679 15683
imp 15337 223
spec 8753 750 8755
spec 15685 112 15686
mp 1505 15687 2656
mp 610 15684 15688
mp 1468 15689 2656
mp 1518 15690 2656
subst 15155 1289 5 15499 15691
mp 15073 15143 15692
mp 1566 15693 2656
intro 15694
intro 15695
intro 15696
intro 15697
intro 15698
intro 15699
gen 15700
gen 15701
gen 15702
gen 15703
gen 15704
gen 15705
gen 15706
gen 15707
gen 15708
mp 1581 15062 15709
intro 15710
imp 1158 223
all 15712
imp 1386 15713
all 15714
imp 1130 223
all 15716
ind 1386
imp 1920 1131
spec 1133 5 2656
spec 15719 1 15720
mp 1130 15721 2656
subst 1748 1 51 15722 5608
subst 223 51 1 15723 11409
intro 15724
gen 15725
mp 15717 15718 15726
imp 11868 1178
all 15728
all 15729
imp 15730 11887
imp 15731 89
imp 15732 89
imp 466 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
* 1 127
= 5 15742
imp 15743 89
imp 12341 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 15741 15749
imp 1005 1266
all 15751
all 15752
imp 15753 1147
imp 15754 89
imp 15755 89
imp 466 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
= 5 10398
imp 15765 89
imp 9012 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15764 15771
all 15772
spec 1219 17 2656
spec 15773 5 15774
spec 15750 1 15775
mp 1158 15776 2656
mp 1210 2656 2656
intro 15778
intro 15779
mp 1212 2656 15780
intro 15781
dne 15782
subst 331 5 1209 15783 7145
spec 528 1 2656
spec 527 112 15785
imp 12341 223
spec 15787 1 2656
mp 1208 2656 2656
intro 15789
intro 15790
mp 1212 2656 15791
intro 15792
dne 15793
mp 1208 15788 15794
mp 223 15786 15795
mp 610 15796 2656
subst 223 1209 5 15784 15797
mp 301 2656 15798
intro 15799
gen 15800
mp 1215 15777 15801
intro 15802
dne 15803
intro 15804
gen 15805
intro 15806
gen 15807
mp 15715 15727 15808
intro 15809
gen 15810
mp 1389 15711 15811
intro 15812
mp 1337 2656 2656
intro 15814
intro 15815
mp 1339 2656 15816
intro 15817
dne 15818
mp 610 15819 2656
= 385 0
imp 15821 269
= 219 1358
imp 15823 89
all 15824
imp 15825 89
= 7 1456
imp 15827 89
all 15828
imp 15829 89
* 1358 17
+ 15831 1
= 15832 750
imp 15833 89
imp 15830 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15826 15839
imp 15840 89
imp 15822 15841
imp 15842 89
= 147 112
imp 15844 89
imp 394 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 610 15850
imp 15851 89
imp 1329 15852
mp 15851 2656 2656
intro 15854
intro 15855
mp 15853 2656 15856
intro 15857
dne 15858
mp 610 15859 2656
= 1358 0
imp 15861 268
= 219 1456
imp 15863 89
all 15864
imp 15865 89
= 7 4668
imp 15867 89
all 15868
imp 15869 89
* 1456 112
+ 15871 1
= 15872 757
imp 15873 89
imp 15870 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 15866 15879
imp 15880 89
imp 15862 15881
imp 15882 89
+ 15561 17
s 15884
+ 15885 1
= 15886 1456
imp 15887 89
all 15888
imp 15889 89
+ 10842 5
+ 15831 15891
= 15892 750
imp 15893 89
imp 15890 15894
imp 15895 89
= 1456 0
imp 15897 1328
= 219 4668
imp 15899 89
all 15900
imp 15901 89
= 7 14209
imp 15903 89
all 15904
imp 15905 89
* 4668 127
+ 15907 1
= 15908 902
imp 15909 89
imp 15906 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15902 15915
imp 15916 89
imp 15898 15917
imp 15918 89
imp 15876 15919
* 4668 5
+ 15921 1
= 15922 902
imp 15923 89
imp 15906 15924
imp 15925 89
= 4668 0
imp 15927 269
= 219 14209
imp 15929 89
all 15930
imp 15931 89
= 7 13026
imp 15933 89
all 15934
imp 15935 89
* 14209 17
+ 15937 1
= 15938 935
imp 15939 89
imp 15936 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15932 15945
imp 15946 89
imp 15928 15947
imp 15948 89
imp 15926 15949
all 15950
imp 1559 6075
all 15952
all 15953
spec 295 750 2656
spec 15954 1358 15955
spec 15951 17 15956
spec 15920 15891 15957
* 750 6
+ 15959 1
= 15960 1456
imp 15961 89
all 15962
imp 15963 89
= 15886 15959
imp 15965 89
all 15966
imp 15967 89
* 757 17
+ 15969 112
s 15970
+ 15971 1
* 757 168
= 15972 15973
imp 15974 89
all 15975
imp 15976 89
+ 15973 1
= 15978 5
imp 15979 89
all 15980
imp 15981 89
= 15972 5
imp 15983 89
all 15984
imp 15985 89
imp 15982 15986
imp 15977 15987
+ 11036 127
s 15989
+ 15990 1
= 15991 17
imp 15992 89
all 15993
imp 15994 89
= 15991 5
imp 15996 89
all 15997
imp 15998 89
imp 108 15999
imp 15995 16000
all 16001
* 359 193
s 15891
spec 125 16004 2656
spec 16002 16003 16005
spec 15988 1358 16006
+ 15561 168
+ 16008 1
= 16009 15959
imp 16010 89
all 16011
imp 16012 89
= 15886 16008
imp 16014 89
all 16015
imp 16016 89
+ 15969 231
= 15972 16018
imp 16019 89
all 16020
imp 16021 89
+ 16018 1
= 16023 5
imp 16024 89
all 16025
imp 16026 89
imp 16027 15986
imp 16022 16028
+ 10842 6
spec 16002 16030 16005
spec 16029 16003 16031
= 16004 16030
= 15885 1
imp 16034 15986
spec 110 16004 2656
spec 16035 16030 16036
+ 10398 5
+ 51 16038
= 1 16008
= 16008 1
+ 10398 8362
+ 1088 219
+ 51 10381
= 16043 16044
+ 10386 8
+ 5 10391
= 16046 16047
all 16048
spec 34 10398 2656
spec 16049 51 16050
spec 16045 5 16051
+ 10398 6
+ 1088 168
= 16054 10381
refl 16053
law 16056
subst 16055 6 8362 10087 16057
+ 1 168
= 16008 16059
* 750 1
* 1 750
= 16061 16062
spec 66 359 2656
spec 16063 1 16064
refl 16030
law 16066
subst 16060 10842 10398 16065 16067
subst 16041 16053 16042 16058 16068
subst 16041 16042 16039 16052 16069
subst 16040 16030 16039 16070 16067
+ 16038 51
+ 1088 17
+ 16073 51
= 16074 1
+ 10398 10064
+ 1088 10068
= 16077 10381
refl 16076
law 16079
subst 16078 10064 8362 10067 16080
+ 16073 1
+ 1088 25
= 16082 16083
+ 10386 5
+ 16085 1
= 16086 16046
all 16087
spec 23 10398 2656
spec 16088 5 16089
spec 16084 51 16090
subst 16075 16076 16042 16081 16091
subst 16075 16042 16039 16052 16092
s 16038
= 1 16074
+ 16038 0
s 16096
+ 16073 0
s 16098
= 16099 193
add0 16038
law 16101
refl 16097
law 16103
subst 16100 16096 16038 16102 16104
addS 16038 0
law 16106
subst 16075 16097 16094 16105 16107
refl 16072
law 16109
subst 16095 16072 16094 16108 16110
= 15885 193
= 15884 42
refl 15891
law 16114
subst 16113 10842 10398 16065 16115
refl 16004
law 16117
subst 16112 15891 16038 16116 16118
subst 16034 16094 16072 16111 16119
subst 16034 16072 16039 16093 16120
subst 16034 16039 16030 16071 16121
mp 16033 16037 16122
mp 16017 16032 16123
+ 15561 750
+ 16125 1
= 16126 15959
imp 16127 89
all 16128
imp 16129 89
= 16009 16125
imp 16131 89
all 16132
imp 16133 89
+ 15969 757
= 16023 16135
imp 16136 89
all 16137
imp 16138 89
+ 16135 1
= 16140 5
imp 16141 89
all 16142
imp 16143 89
imp 16144 16027
imp 16139 16145
+ 11036 357
+ 16147 1
= 16148 17
imp 16149 89
all 16150
imp 16151 89
= 16148 5
imp 16153 89
all 16154
imp 16155 89
imp 108 16156
imp 16152 16157
all 16158
+ 10842 359
spec 125 16030 2656
spec 16159 16160 16161
spec 16146 16003 16162
= 15562 15561
imp 16164 89
all 16165
imp 16166 89
+ 15969 1
= 16168 15969
imp 16169 89
all 16170
imp 16171 89
+ 15969 5
= 16023 16173
imp 16174 89
all 16175
imp 16176 89
imp 5883 16177
imp 16172 16178
+ 11036 1
= 16180 11036
imp 16181 89
all 16182
imp 16183 89
+ 11036 17
+ 16185 1
+ 11036 5
= 16186 16187
imp 16188 89
all 16189
imp 16190 89
imp 108 16191
imp 16184 16192
all 16193
* 935 127
+ 16195 1
= 16196 112
imp 16197 89
all 16198
imp 16199 89
+ 16195 17
+ 16201 1
= 16202 135
imp 16203 89
all 16204
imp 16205 89
imp 108 16206
imp 16200 16207
all 16208
all 16209
spec 144 10842 2656
spec 16210 10842 16211
spec 16194 6 16212
spec 16179 359 16213
spec 92 10842 2656
mp 16167 16214 16215
mp 895 16216 2656
mp 16134 16163 16217
= 16160 16003
= 16125 1
imp 16220 16144
spec 110 16160 2656
spec 16221 16003 16222
+ 10398 359
= 1 15959
= 15959 1
* 359 219
* 750 8362
= 16228 1
+ 359 10398
+ 1 750
= 8842 16231
spec 15 359 2656
spec 16232 10398 16233
+ 8811 10842
* 750 51
+ 16236 15561
= 16237 1
+ 359 10842
+ 750 15561
= 16240 8842
refl 16239
law 16242
subst 16241 10842 10398 16065 16243
+ 1 15561
= 16237 16245
spec 53 359 2656
refl 16235
law 16248
subst 16246 8811 359 16247 16249
subst 16238 16239 16230 16244 16250
* 750 219
+ 16236 16061
= 16252 16253
* 757 8
* 757 1
+ 2669 16256
= 16255 16257
all 16258
spec 74 359 2656
spec 16259 51 16260
spec 16254 1 16261
subst 16229 16235 16230 16251 16262
subst 16229 16230 16224 16234 16263
= 15959 16061
refl 16003
law 16266
subst 16265 193 219 12499 16267
subst 16226 16227 16224 16264 16268
subst 16225 16003 16224 16269 16267
= 16125 16231
refl 16160
law 16272
subst 16271 10842 10398 16065 16273
subst 16220 16224 16003 16270 16274
mp 16219 16223 16275
mp 16130 16218 16276
mp 16013 16124 16277
mp 15968 16007 16278
= 8842 750
imp 16280 89
all 16281
imp 16282 89
= 9022 757
imp 16284 89
all 16285
imp 16286 89
= 15978 2669
imp 16288 89
all 16289
imp 16290 89
imp 186 16291
imp 16287 16292
= 9107 902
imp 16294 89
all 16295
imp 16296 89
= 7529 2711
imp 16298 89
all 16299
imp 16300 89
imp 108 16301
imp 16297 16302
all 16303
= 9190 112
imp 16305 89
all 16306
imp 16307 89
= 15605 148
imp 16309 89
all 16310
imp 16311 89
imp 108 16312
imp 16308 16313
all 16314
all 16315
spec 157 359 2656
spec 16316 359 16317
spec 16304 193 16318
spec 16293 127 16319
spec 92 359 2656
mp 16283 16320 16321
mp 394 16322 2656
mp 15964 16279 16323
mp 15890 2656 16324
+ 15871 15884
= 16326 1
* 359 147
+ 16328 5
+ 1289 5
* 750 16330
+ 16331 17
= 16332 1
+ 16061 17
= 16332 16334
refl 16329
law 16336
subst 16335 147 112 2656 16337
subst 16333 16330 750 2656 16338
* 127 359
* 17 16340
+ 5 16341
+ 10398 16342
= 1 16332
+ 10398 16341
+ 16345 5
* 359 750
* 112 16347
+ 1088 16348
+ 16349 17
= 16350 1
+ 16341 5
+ 10398 16352
+ 16348 17
+ 1088 16354
= 16355 10381
+ 16348 1
+ 1 16348
= 16357 16358
spec 15 16341 2656
spec 16359 5 16360
refl 16353
law 16362
subst 16356 16352 16342 16361 16363
+ 16349 1
+ 1088 16357
= 16365 16366
spec 16088 16341 16089
spec 16367 5 16368
subst 16351 16353 16343 16364 16369
= 16332 42
= 16331 1
* 17 127
+ 1 16373
* 359 16374
+ 5 1009
* 750 16376
= 16377 1
* 359 16373
+ 10842 16379
* 750 1009
+ 15561 16381
= 16382 1
+ 10398 16379
+ 1088 16381
= 16385 10381
= 16381 1
* 17 1358
* 112 1456
= 16389 313
spec 16063 127 16064
refl 16388
law 16392
subst 16390 1358 16340 16391 16393
* 11965 127
* 11994 1
* 112 16061
= 16396 16397
* 395 1
* 127 59
= 16399 16400
all 16401
spec 86 17 2656
spec 16402 359 16403
spec 16398 127 16404
* 8085 127
* 10858 359
= 16407 10398
spec 16063 17 16064
refl 16406
law 16410
subst 16408 8085 11965 16409 16411
= 1 16407
* 10858 1
* 750 313
= 16414 16415
* 2669 1
* 757 59
= 16417 16418
all 16419
spec 86 359 2656
spec 16420 17 16421
spec 16416 127 16422
subst 16413 16406 16379 16423 16411
subst 16387 16406 16395 16412 16424
subst 16387 16395 16388 16405 16425
subst 16387 16388 16341 16394 16426
refl 16384
law 16428
subst 16386 16379 16341 16427 16429
+ 1 16381
= 16382 16431
refl 16380
law 16433
subst 16432 10842 10398 16065 16434
subst 16383 16384 16345 16430 16435
* 750 8
+ 15561 16061
= 16437 16438
spec 16259 1 16260
spec 16439 16373 16440
subst 16378 16380 16345 16436 16441
= 16331 16061
= 16330 1
+ 16373 1
+ 1009 1
+ 1 1009
= 16446 16447
spec 15 16373 2656
spec 16448 1 16449
= 16330 13
= 10842 10398
spec 66 127 2656
spec 16452 17 16453
refl 147
law 16455
subst 16451 146 16373 16454 16456
subst 16444 16445 16374 16450 16457
refl 16328
law 16459
subst 16443 147 16374 16458 16460
subst 16372 16375 16345 16442 16461
subst 16371 16328 16345 16462 16337
subst 16333 16346 16343 16370 16463
subst 16344 16329 16343 16464 16337
+ 16341 16038
+ 16348 16073
= 16467 1
+ 16348 10381
= 16469 16366
* 750 757
* 127 16471
+ 16472 8
+ 16472 1
+ 5 16474
= 16473 16475
all 16476
spec 34 16341 2656
spec 16477 10398 16478
spec 16470 5 16479
subst 16468 16353 16343 16364 16480
+ 16341 15891
+ 16348 15884
= 16483 16357
refl 16482
law 16485
subst 16484 15891 16038 16116 16486
+ 1 15884
= 16326 16488
= 15871 1
* 16340 17
* 16347 112
= 16492 1
* 127 11965
* 359 11994
= 16495 1
* 16373 359
* 1009 1
* 112 10842
= 16498 16499
spec 16402 127 16403
spec 16500 359 16501
* 146 359
* 1289 750
= 16504 16062
refl 16503
law 16506
subst 16505 146 16373 16454 16507
= 1 16504
* 1289 1
* 359 313
= 16510 16511
* 15561 1
* 750 59
= 16513 16514
all 16515
spec 86 127 2656
spec 16516 17 16517
spec 16512 359 16518
subst 16509 16503 16494 16519 16507
subst 16496 16503 16497 16508 16520
subst 16496 16497 16341 16502 16521
* 127 8085
* 359 10858
= 16524 10842
refl 16523
law 16526
subst 16525 8085 11965 16409 16527
* 16347 1
* 359 16061
= 16529 16530
spec 16516 359 16517
spec 16531 17 16532
subst 16493 16523 16494 16528 16533
subst 16493 16494 16341 16522 16534
= 15871 1209
refl 15831
law 16537
subst 16536 1358 16340 16391 16538
subst 16490 16491 16341 16535 16539
refl 15892
law 16541
subst 16489 15831 16341 16540 16542
subst 16327 16482 16466 16487 16543
subst 16327 16466 16343 16481 16544
subst 16327 16343 16329 16465 16545
subst 16327 16329 750 16339 16546
mp 15893 16325 16547
intro 16548
mp 15896 15958 16549
intro 16550
mp 15844 2656 2656
intro 16552
intro 16553
mp 15846 2656 16554
intro 16555
dne 16556
mp 15844 16551 16557
intro 16558
mp 394 2656 2656
intro 16560
intro 16561
mp 15846 2656 16562
intro 16563
dne 16564
mp 394 16559 16565
intro 16566
mp 15847 16567 2656
mp 15883 2656 16568
intro 16569
gen 16570
mp 15849 15860 16571
intro 16572
dne 16573
intro 16574
mp 1330 2656 2656
intro 16576
intro 16577
mp 1332 2656 16578
intro 16579
dne 16580
mp 1330 16575 16581
intro 16582
mp 1332 2656 16562
intro 16584
dne 16585
mp 394 16583 16586
intro 16587
mp 1333 16588 2656
mp 15843 2656 16589
intro 16590
gen 16591
mp 1335 15820 16592
intro 16593
dne 16594
intro 16595
intro 16596
intro 16597
intro 16598
gen 16599
gen 16600
gen 16601
gen 16602
gen 16603
mp 1384 15813 16604
intro 16605
+ 902 1001
= 169 16607
imp 16608 89
all 16609
imp 16610 89
imp 16611 1266
all 16612
all 16613
+ 750 357
s 16615
* 16616 5
s 16617
= 1291 16618
imp 16619 89
all 16620
imp 16621 89
* 1 16618
+ 16623 1289
= 17 16624
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 16622 16629
imp 16630 89
imp 16631 89
imp 16614 16632
imp 16633 89
imp 16634 89
imp 466 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 15764 16643
all 16644
imp 1322 16645
all 16646
+ 757 0
= 169 16648
imp 16649 89
all 16650
imp 16651 89
imp 16652 1178
all 16653
all 16654
s 385
+ 16656 1
s 7092
* 16658 5
s 16659
= 16657 16660
imp 16661 89
all 16662
imp 16663 89
* 1 16660
+ 16665 385
= 17 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16664 16671
imp 16672 89
imp 16673 89
imp 16655 16674
imp 16675 89
imp 16676 89
imp 466 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 11556 16685
all 16686
ind 1322
+ 902 0
= 169 16689
imp 16690 89
all 16691
imp 16692 89
imp 16693 1266
all 16694
all 16695
+ 750 0
s 16697
* 16698 5
s 16699
= 380 16700
imp 16701 89
all 16702
imp 16703 89
* 1 16700
+ 16705 112
= 17 16706
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
imp 16704 16711
imp 16712 89
imp 16713 89
imp 16696 16714
imp 16715 89
imp 16716 89
imp 466 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
= 1 69
= 70 17
imp 9299 1131
spec 1133 112 2656
spec 16728 1 16729
mp 11556 16730 2656
subst 1748 1 51 16731 5608
spec 53 5 2656
subst 16727 51 1 16732 16733
refl 59
law 16735
subst 16726 59 5 16734 16736
imp 749 1266
all 16738
all 16739
= 1589 9321
imp 16741 89
all 16742
imp 16743 89
+ 9326 359
= 17 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
imp 16744 16750
imp 16751 89
imp 16752 89
imp 16740 16753
imp 16754 89
imp 16755 89
imp 466 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
= 1 6195
add0 17
law 16766
refl 10073
law 16768
subst 16765 10073 17 16767 16769
subst 16764 17 10073 16770 2656
subst 16725 5 59 16737 16771
intro 16772
gen 16773
mp 16687 16688 16774
imp 11868 2265
all 16776
all 16777
imp 16778 11887
imp 16779 89
imp 16780 89
imp 466 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
= 5 16062
imp 16790 89
imp 10472 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16789 16796
imp 1005 8959
all 16798
all 16799
imp 16800 1147
imp 16801 89
imp 16802 89
imp 466 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
* 1 757
= 5 16812
imp 16813 89
imp 10777 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16811 16819
all 16820
spec 1219 127 2656
spec 16821 5 16822
spec 16797 1 16823
mp 15764 16824 2656
+ 935 7274
= 169 16826
imp 16827 89
all 16828
imp 16829 89
imp 16830 2265
all 16831
all 16832
s 15522
+ 16834 1
+ 757 360
s 16836
* 16837 5
s 16838
= 16835 16839
imp 16840 89
all 16841
imp 16842 89
* 1 16839
+ 16844 15522
= 17 16845
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 16843 16850
imp 16851 89
imp 16852 89
imp 16833 16853
imp 16854 89
imp 16855 89
imp 466 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
+ 1416 1414
= 169 16865
imp 16866 89
all 16867
imp 16868 89
imp 16869 8959
all 16870
all 16871
s 16607
* 16873 5
s 16874
= 380 16875
imp 16876 89
all 16877
imp 16878 89
* 1 16875
+ 16880 112
= 17 16881
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
imp 16879 16886
imp 16887 89
imp 16888 89
imp 16872 16889
imp 16890 89
imp 16891 89
imp 466 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
* 313 359
* 395 750
= 16902 1
* 112 10398
* 127 1088
= 16905 7936
subst 331 5 10398 2656 7145
refl 16904
law 16908
subst 16906 10398 5 16907 16909
* 1 1009
= 1 16905
= 16905 1
* 1209 359
* 1969 1
* 5 7936
= 16915 16916
spec 86 1 2656
spec 85 112 16918
spec 16917 359 16919
= 16902 16062
= 7936 15742
spec 66 112 2656
spec 16922 1 16923
refl 16901
law 16925
subst 16921 313 1209 16924 16926
= 1 16902
* 8722 1
* 359 59
= 16929 16930
all 16931
spec 86 112 2656
spec 16932 1 16933
spec 16401 359 16934
subst 16928 16901 16904 16935 16926
subst 16913 16901 16914 16927 16936
subst 16913 16914 16911 16920 16937
subst 16912 16904 16911 16938 16909
subst 16903 16914 16911 16920 16927
subst 16903 16911 16904 16939 16940
subst 16903 16904 148 16910 16941
imp 749 8959
all 16943
all 16944
* 4696 935
s 16946
+ 16947 1
= 16948 9321
imp 16949 89
all 16950
imp 16951 89
+ 9326 16946
= 17 16953
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 16952 16958
imp 16959 89
imp 16960 89
imp 16945 16961
imp 16962 89
imp 16963 89
imp 466 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
+ 127 168
= 10140 1
+ 17 127
+ 51 16975
+ 359 231
= 1 16977
= 16977 1
+ 127 10038
+ 359 6184
= 16981 1
+ 51 133
+ 51 10139
= 16984 219
+ 1 359
= 2244 16986
spec 15 127 2656
spec 16987 17 16988
refl 16983
law 16990
subst 16985 133 16975 16989 16991
+ 359 219
+ 51 2244
= 16993 16994
+ 750 8
+ 5 8842
= 16996 16997
all 16998
spec 34 127 2656
spec 16999 51 17000
spec 16995 17 17001
subst 16982 16983 16976 16992 17002
= 16977 2244
= 231 1
spec 10043 51 10044
= 1 6187
= 6187 1
= 6196 193
refl 10074
law 17010
subst 17009 10073 17 16767 17011
addS 17 0
law 17013
subst 17008 10074 168 17012 17014
refl 10068
law 17016
subst 17007 10068 168 17015 17017
subst 17005 10068 10038 17006 17018
refl 16973
law 17020
subst 17004 168 10038 17019 17021
subst 16979 16980 16976 17003 17022
subst 16978 16973 16976 17023 17021
+ 16975 51
+ 112 359
+ 17026 51
= 17027 1
+ 51 127
+ 17 17029
+ 112 219
+ 51 113
= 17031 17032
+ 127 8
+ 5 128
= 17034 17035
all 17036
spec 34 17 2656
spec 17037 51 17038
spec 17033 127 17039
+ 17 6192
+ 359 51
+ 112 17042
= 17043 113
spec 16987 51 16988
refl 17041
law 17046
subst 17044 6192 17029 17045 17047
+ 17026 1
+ 112 2244
= 17049 17050
+ 10004 1
= 17052 17034
all 17053
spec 23 17 2656
spec 17054 127 17055
spec 17051 51 17056
subst 17028 17041 17030 17048 17057
subst 17028 17030 16976 17040 17058
s 16975
= 1 17027
+ 16975 0
s 17062
+ 17026 0
s 17064
= 17065 193
add0 16975
law 17067
refl 17063
law 17069
subst 17066 17062 16975 17068 17070
addS 16975 0
law 17072
subst 17028 17063 17060 17071 17073
refl 17025
law 17075
subst 17061 17025 17060 17074 17076
= 10140 193
refl 2351
law 17079
subst 17078 133 16975 16989 17080
subst 16974 17060 17025 17077 17081
subst 16974 17025 16976 17059 17082
subst 16974 16976 16973 17024 17083
+ 935 757
= 169 17085
imp 17086 89
all 17087
imp 17088 89
imp 17089 2265
all 17090
all 17091
+ 757 359
s 17093
* 17094 5
s 17095
= 10860 17096
imp 17097 89
all 17098
imp 17099 89
* 1 17096
+ 17101 10858
= 17 17102
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
imp 17100 17107
imp 17108 89
imp 17109 89
imp 17092 17110
imp 17111 89
imp 17112 89
imp 466 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
+ 1416 902
= 169 17122
imp 17123 89
all 17124
imp 17125 89
imp 17126 8959
all 17127
all 17128
s 1281
* 17130 5
s 17131
= 380 17132
imp 17133 89
all 17134
imp 17135 89
* 1 17132
+ 17137 112
= 17 17138
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 17136 17143
imp 17144 89
imp 17145 89
imp 17129 17146
imp 17147 89
imp 17148 89
imp 466 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
s 17122
= 169 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 8959
all 17163
all 17164
s 17130
* 17166 5
s 17167
= 10576 17168
imp 17169 89
all 17170
imp 17171 89
* 1 17168
+ 17173 10574
= 17 17174
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 17172 17179
imp 17180 89
imp 17181 89
imp 17165 17182
imp 17183 89
imp 17184 89
imp 466 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 17157 17193
spec 10633 133 10634
spec 17194 313 17195
= 10997 17132
imp 17197 89
all 17198
imp 17199 89
+ 17137 2540
= 17 17201
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17200 17206
imp 17207 89
imp 17208 89
imp 17129 17209
imp 17210 89
imp 17211 89
imp 466 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 10472 17220
spec 17221 1 2656
mp 9012 17222 2656
mp 17121 17196 17223
subst 16972 2351 16973 17084 17224
subst 16900 16901 148 16942 17225
intro 17226
mp 15765 2656 2656
intro 17228
intro 17229
mp 15767 2656 17230
intro 17231
dne 17232
mp 15765 17227 17233
intro 17234
mp 9012 2656 2656
intro 17236
intro 17237
mp 15767 2656 17238
intro 17239
dne 17240
mp 9012 17235 17241
intro 17242
mp 15768 17243 2656
mp 16864 2656 17244
intro 17245
gen 17246
mp 15770 16825 17247
intro 17248
dne 17249
intro 17250
gen 17251
intro 17252
gen 17253
mp 16647 16775 17254
intro 17255
gen 17256
gen 17257
gen 17258
mp 1327 16606 17259
intro 17260
= 358 11873
imp 17262 89
all 17263
imp 17264 89
+ 11878 127
= 17 17266
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 17265 17271
imp 17272 89
imp 17273 89
imp 15730 17274
imp 17275 89
imp 17276 89
imp 466 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 15741 104
imp 17285 17286
all 17287
all 17288
imp 1248 17289
all 17290
= 358 453
imp 17292 89
all 17293
imp 17294 89
+ 458 127
= 17 17296
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 17295 17301
imp 17302 89
imp 17303 89
imp 1909 17304
imp 17305 89
imp 17306 89
imp 466 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 1920 104
imp 17315 17316
all 17317
all 17318
ind 1248
imp 11556 1131
spec 1133 17 2656
spec 17321 1 17322
mp 1920 17323 2656
subst 1748 1 51 17324 5608
spec 17321 5 17322
mp 17315 17326 2656
subst 402 51 1 17325 17327
intro 17328
intro 17329
gen 17330
gen 17331
mp 17319 17320 17332
= 17 15742
imp 17334 89
imp 12341 17335
imp 17336 89
imp 17337 89
all 17338
imp 8383 1266
all 17340
all 17341
imp 17342 11927
imp 17343 89
imp 17344 89
imp 466 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 10683 7290
imp 17354 89
imp 17355 89
imp 466 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17364 15766
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17353 17369
imp 12096 1147
imp 17371 89
imp 17372 89
imp 466 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 12037 16791
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17381 17386
all 17387
spec 1219 112 2656
spec 17388 17 17389
spec 17370 5 17390
mp 17285 17391 2656
= 17 10398
imp 17393 89
imp 17364 17394
imp 17395 89
imp 17396 89
all 17397
= 358 8392
imp 17399 89
all 17400
imp 17401 89
+ 8397 127
= 17 17403
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 17402 17408
imp 17409 89
imp 17410 89
imp 17342 17411
imp 17412 89
imp 17413 89
imp 466 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 8467 2265
all 17423
all 17424
imp 17425 8487
imp 17426 89
imp 17427 89
imp 466 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 10717 8435
imp 17437 89
imp 17438 89
imp 466 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 16791
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 17436 17452
spec 16821 112 16822
spec 17453 5 17454
mp 17422 17455 2656
* 17 750
= 17457 1
mp 17393 2656 2656
intro 17459
intro 17460
mp 17395 2656 17461
intro 17462
dne 17463
refl 17
law 17465
subst 311 17 10398 17464 17466
= 17457 16062
imp 10683 9518
imp 17469 89
imp 17470 89
imp 466 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
= 1589 8058
imp 17480 89
all 17481
imp 17482 89
+ 8063 359
= 17 17484
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
imp 17483 17489
imp 17490 89
imp 17491 89
imp 10717 17492
imp 17493 89
imp 17494 89
imp 466 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17447 402
imp 17503 17504
imp 11104 104
imp 10763 17506
all 17507
spec 17508 5 2656
spec 17505 1 17509
= 112 486
imp 17511 89
imp 17479 17512
mp 17479 2656 2656
intro 17514
intro 17515
mp 17513 2656 17516
intro 17517
dne 17518
mp 17479 17510 17519
mp 17364 2656 2656
intro 17521
intro 17522
mp 17395 2656 17523
intro 17524
dne 17525
mp 17364 17520 17526
refl 486
law 17528
subst 17468 5 1 17527 17529
subst 17458 10398 17 17467 17530
mp 17511 2656 2656
intro 17532
intro 17533
mp 17513 2656 17534
intro 17535
dne 17536
subst 5706 486 17 17531 17537
mp 5930 2656 17538
intro 17539
gen 17540
mp 17398 17456 17541
intro 17542
dne 17543
mp 37 2656 17544
intro 17545
gen 17546
mp 17339 17392 17547
intro 17548
dne 17549
intro 17550
intro 17551
gen 17552
gen 17553
intro 17554
gen 17555
mp 17291 17333 17556
gen 17557
mp 1250 17261 17558
intro 17559
imp 17339 89
= 112 10398
imp 17562 89
imp 17364 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
* 360 17
s 17569
= 7 17570
imp 17571 89
all 17572
imp 17573 89
* 1 17570
+ 17575 5
= 112 17576
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
imp 17574 17581
imp 17582 89
imp 17583 89
all 17584
= 359 478
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 476 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
all 17595
spec 589 5 2656
spec 17596 1 17597
spec 587 112 17598
= 127 16062
imp 17600 89
imp 17447 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
spec 17604 1 2656
= 127 459
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 457 17612
imp 17613 89
= 750 478
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
imp 476 17619
imp 17620 89
= 750 1258
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
imp 1257 17626
imp 17627 89
imp 17621 17628
imp 1585 17629
all 17630
all 17631
= 169 1591
imp 17633 89
all 17634
imp 17635 89
+ 1596 17
= 127 17637
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 17636 17642
imp 17643 89
imp 17644 89
imp 17632 17645
imp 17646 89
imp 17647 89
imp 17614 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
spec 17362 17 2656
= 451 6262
imp 17655 89
all 17656
imp 17657 89
* 1 6262
+ 17659 51
= 112 17660
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
imp 17658 17665
imp 17666 89
* 489 127
s 17668
= 1165 17669
imp 17670 89
all 17671
imp 17672 89
* 1 17669
+ 17674 1163
= 359 17675
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
imp 17673 17680
imp 17681 89
imp 959 17682
imp 1162 17683
all 17684
all 17685
imp 17686 17584
imp 17687 89
imp 17688 89
imp 17667 17689
imp 17690 89
spec 17651 5 2656
mp 17667 2656 2656
= 380 1414
imp 17694 89
all 17695
imp 17696 89
= 7 630
imp 17698 89
all 17699
imp 17700 89
* 1 630
+ 17702 5
= 750 17703
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 17701 17708
imp 17709 89
* 2096 359
s 17711
= 1253 17712
imp 17713 89
all 17714
imp 17715 89
* 1 17712
+ 17717 1251
= 750 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17716 17723
imp 17724 89
imp 17710 17725
imp 17697 17726
* 489 750
s 17728
= 2252 17729
imp 17730 89
all 17731
imp 17732 89
* 1 17729
+ 17734 2250
= 757 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 17733 17740
imp 17741 89
imp 766 17742
imp 8467 17743
all 17744
spec 17745 5 2656
spec 17727 1 17746
= 9022 7274
imp 17748 89
all 17749
imp 17750 89
= 380 902
imp 17752 89
all 17753
imp 17754 89
= 9107 5
imp 17756 89
all 17757
imp 17758 89
imp 17759 5883
imp 17755 17760
= 358 17
imp 17762 89
all 17763
imp 17764 89
imp 108 2325
imp 17765 17766
all 17767
spec 125 6 2656
spec 17768 750 17769
spec 17761 1001 17770
mp 1162 17771 2656
spec 102 750 2656
mp 17751 17772 17773
mp 11868 17747 17774
mp 959 17775 2656
intro 17776
intro 17777
gen 17778
gen 17779
mp 17686 2656 17780
mp 17583 17781 2656
intro 17782
mp 17688 17693 17783
intro 17784
mp 17691 17692 17785
intro 17786
mp 17653 17654 17787
intro 17788
mp 17364 2656 17789
* 11832 17
s 17791
= 1090 17792
imp 17793 89
all 17794
imp 17795 89
* 1 17792
+ 17797 1088
= 112 17798
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
imp 17796 17803
imp 17804 89
= 358 17792
imp 17806 89
all 17807
imp 17808 89
+ 17797 127
= 112 17810
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
imp 17809 17815
imp 17816 89
* 8390 112
s 17818
= 1589 17819
imp 17820 89
all 17821
imp 17822 89
* 1 17819
+ 17824 359
= 127 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 17823 17830
imp 17831 89
= 7 17819
imp 17833 89
all 17834
imp 17835 89
+ 17824 5
= 127 17837
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
imp 17836 17842
imp 17843 89
imp 17844 5706
imp 17832 17845
* 8471 127
s 17847
= 169 17848
imp 17849 89
all 17850
imp 17851 89
* 1 17848
+ 17853 17
= 359 17854
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
imp 17852 17859
imp 17860 89
= 7 17848
imp 17862 89
all 17863
imp 17864 89
+ 17853 5
= 359 17866
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
imp 17865 17871
imp 17872 89
imp 17873 104
imp 17861 17874
all 17875
= 169 630
imp 17877 89
all 17878
imp 17879 89
+ 17702 17
= 750 17881
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 17880 17886
imp 17887 89
imp 17710 104
imp 17888 17889
all 17890
all 17891
= 757 704
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
imp 702 17897
imp 17898 89
= 757 830
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 829 17904
imp 17905 89
imp 17906 104
imp 17899 17907
all 17908
all 17909
all 17910
spec 843 17 2656
spec 17911 5 17912
spec 17892 357 17913
spec 17876 112 17914
spec 17846 10398 17915
mp 17817 17916 2656
= 1477 1001
imp 17918 89
all 17919
imp 17920 89
* 1001 112
s 17922
= 7 17923
imp 17924 89
all 17925
imp 17926 89
* 1 17923
+ 17928 5
= 127 17929
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
imp 17927 17934
imp 17935 89
= 972 17819
imp 17937 89
all 17938
imp 17939 89
+ 17824 970
= 127 17941
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 17940 17946
imp 17947 89
imp 17936 17948
imp 17921 17949
imp 11868 17683
all 17951
spec 17952 127 2656
spec 17950 1 17953
spec 92 357 2656
mp 8463 17954 17955
mp 17583 17956 2656
mp 17805 17917 17957
mp 17562 17790 17958
intro 17959
mp 17565 17607 17960
intro 17961
mp 17606 2656 17962
intro 17963
gen 17964
mp 17585 17599 17965
intro 17966
dne 17967
intro 17968
mp 1146 2656 2656
intro 17970
intro 17971
mp 1148 2656 17972
intro 17973
dne 17974
mp 1146 17969 17975
intro 17976
mp 1008 2656 2656
intro 17978
intro 17979
mp 1148 2656 17980
intro 17981
dne 17982
mp 1008 17977 17983
intro 17984
mp 1149 2656 2656
intro 17986
intro 17987
mp 1151 2656 17988
intro 17989
dne 17990
mp 1149 17985 17991
intro 17992
mp 466 2656 2656
intro 17994
intro 17995
mp 1151 2656 17996
intro 17997
dne 17998
mp 466 17993 17999
intro 18000
mp 1152 18001 2656
mp 17568 2656 18002
intro 18003
gen 18004
mp 1154 2656 18005
intro 18006
dne 18007
mp 17561 2656 18008
intro 18009
gen 18010
mp 1157 2656 18011
intro 18012
dne 18013
intro 18014
gen 18015
gen 18016
gen 18017
mp 1220 17560 18018
intro 18019
= 358 6262
imp 18021 89
all 18022
imp 18023 89
+ 17659 127
= 112 18025
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 18024 18030
imp 18031 89
= 7 6262
imp 18033 89
all 18034
imp 18035 89
+ 17659 5
= 112 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18036 18042
imp 18043 89
imp 18044 1766
imp 18032 18045
= 169 6176
imp 18047 89
all 18048
imp 18049 89
* 1 6176
+ 18051 17
= 127 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 18050 18057
imp 18058 89
= 7 6176
imp 18060 89
all 18061
imp 18062 89
+ 18051 5
= 127 18064
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 18063 18069
imp 18070 89
imp 18071 104
imp 18059 18072
all 18073
= 750 704
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 702 18079
imp 18080 89
= 750 830
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
imp 829 18086
imp 18087 89
imp 18088 104
imp 18081 18089
all 18090
all 18091
all 18092
spec 843 5 2656
spec 18093 1 18094
spec 841 0 18095
spec 18074 17 18096
spec 18046 51 18097
mp 1118 18098 2656
mp 466 18099 2656
intro 18100
mp 1118 2656 2656
intro 18102
intro 18103
mp 1120 2656 18104
intro 18105
dne 18106
mp 1118 18101 18107
intro 18108
mp 1106 2656 2656
intro 18110
intro 18111
mp 1120 2656 18112
intro 18113
dne 18114
mp 1106 18109 18115
intro 18116
mp 1121 2656 2656
intro 18118
intro 18119
mp 1123 2656 18120
intro 18121
dne 18122
mp 1121 18117 18123
intro 18124
mp 1123 2656 17996
intro 18126
dne 18127
mp 466 18125 18128
intro 18129
mp 1124 18130 2656
mp 2550 2656 18131
intro 18132
gen 18133
mp 1126 2656 18134
intro 18135
dne 18136
mp 2777 2656 18137
intro 18138
gen 18139
mp 1129 2656 18140
intro 18141
dne 18142
intro 18143
gen 18144
gen 18145
mp 1134 18020 18146
intro 18147
mp 288 2656 2656
intro 18149
intro 18150
mp 290 2656 18151
intro 18152
dne 18153
mp 274 18154 5669
mp 610 15819 5724
imp 5930 187
+ 385 5
= 18158 359
imp 18159 89
imp 749 18160
imp 18161 89
= 380 750
imp 18163 89
all 18164
imp 18165 89
+ 1358 17
= 18167 750
imp 18168 89
imp 18166 18169
imp 18170 89
= 9716 750
imp 18172 89
imp 7478 18173
imp 18174 89
imp 5964 403
imp 18176 89
imp 18175 18177
imp 18171 18178
= 358 757
imp 18180 89
all 18181
imp 18182 89
+ 1456 112
= 18184 757
imp 18185 89
imp 18183 18186
imp 18187 89
= 15562 757
imp 18189 89
imp 1455 18190
imp 18191 89
= 359 5
imp 1766 89
imp 18193 18194
imp 18195 89
imp 18192 18196
imp 18188 18197
all 18198
+ 4668 17
= 18200 902
imp 18201 89
imp 17755 18202
imp 18203 89
= 2670 902
imp 18205 89
imp 2668 18206
imp 18207 89
imp 12894 403
imp 18209 89
imp 18208 18210
imp 18204 18211
all 18212
all 18213
= 380 935
imp 18215 89
all 18216
imp 18217 89
= 16185 935
imp 18219 89
imp 18218 18220
imp 18221 89
= 2712 935
imp 18223 89
imp 2710 18224
imp 18225 89
imp 18226 405
imp 18222 18227
all 18228
all 18229
all 18230
= 386 1416
imp 18232 89
imp 384 18233
imp 18234 89
= 396 1416
imp 18236 89
imp 394 18237
imp 18238 89
imp 18239 405
imp 18235 18240
all 18241
all 18242
all 18243
all 18244
spec 412 359 2656
spec 18245 127 18246
spec 18231 112 18247
spec 18214 5 18248
spec 18199 17 18249
spec 18179 1 18250
mp 18162 18251 2656
mp 1333 18252 2656
mp 5930 2656 2656
intro 18254
intro 18255
mp 18157 18253 18256
intro 18257
dne 18258
intro 18259
mp 1330 18260 16581
intro 18261
mp 394 18262 16586
intro 18263
mp 1333 18264 2656
mp 5930 2656 18265
intro 18266
gen 18267
mp 1335 18156 18268
intro 18269
dne 18270
intro 18271
mp 281 2656 2656
intro 18273
intro 18274
mp 283 2656 18275
intro 18276
dne 18277
mp 281 18272 18278
intro 18279
mp 278 2656 2656
intro 18281
intro 18282
mp 283 2656 18283
intro 18284
dne 18285
mp 278 18280 18286
intro 18287
mp 284 18288 2656
mp 37 2656 18289
intro 18290
gen 18291
mp 286 18155 18292
intro 18293
dne 18294
mp 104 2656 18295
intro 18296
mp 1069 2656 2656
intro 18298
intro 18299
mp 1080 2656 18300
intro 18301
dne 18302
mp 268 18303 2656
subst 1748 1 0 18304 5608
mp 270 2656 2656
intro 18306
intro 18307
mp 290 2656 18308
intro 18309
dne 18310
mp 268 18311 2656
subst 402 0 1 18305 18312
mp 104 2656 18313
intro 18314
mp 2769 18297 18315
intro 18316
dne 18317
intro 18318
intro 18319
gen 18320
gen 18321
gen 18322
gen 18323
mp 1087 18148 18324
intro 18325
= 380 127
imp 18327 89
all 18328
imp 18329 89
imp 18330 1053
imp 18331 89
= 7937 359
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 7935 18337
imp 18338 89
imp 384 18334
imp 18340 89
imp 5930 89
imp 104 18342
= 358 359
imp 18344 89
all 18345
imp 18346 89
+ 395 112
= 18348 359
imp 18349 89
imp 18347 18350
imp 18351 89
= 1589 750
imp 18353 89
all 18354
imp 18355 89
+ 8085 127
= 18357 750
imp 18358 89
imp 18356 18359
imp 18360 89
imp 5706 89
imp 37 18362
imp 18363 89
imp 15514 18364
imp 18361 18365
= 1477 757
imp 18367 89
all 18368
imp 18369 89
+ 10858 359
= 18371 757
imp 18372 89
imp 18370 18373
imp 18374 89
imp 8909 89
imp 401 18376
imp 18377 89
imp 18192 18378
imp 18375 18379
all 18380
+ 4696 17
= 18382 902
imp 18383 89
imp 17755 18384
imp 18385 89
imp 2700 403
imp 18387 89
imp 18208 18388
imp 18386 18389
all 18390
all 18391
spec 18231 5 18247
spec 18392 112 18393
spec 18381 1 18394
spec 18366 17 18395
mp 18352 18396 2656
mp 18341 18397 2656
mp 18343 18398 18256
intro 18399
dne 18400
intro 18401
mp 384 2656 2656
mp 18333 18403 2656
intro 18404
mp 18341 18402 18405
mp 5930 2656 18406
intro 18407
gen 18408
mp 18335 2656 18409
intro 18410
dne 18411
intro 18412
mp 18336 2656 2656
intro 18414
intro 18415
mp 18338 2656 18416
intro 18417
dne 18418
mp 18336 18413 18419
intro 18420
mp 7935 2656 2656
intro 18422
intro 18423
mp 18338 2656 18424
intro 18425
dne 18426
mp 7935 18421 18427
intro 18428
imp 1328 3941
imp 610 18339
imp 18431 89
imp 18430 18432
mp 18431 2656 2656
intro 18434
intro 18435
mp 18433 2656 18436
intro 18437
dne 18438
mp 610 18439 5724
mp 18339 18429 18440
intro 18441
mp 18330 2656 2656
mp 1052 18443 2656
intro 18444
mp 18332 18442 18445
mp 37 2656 18446
intro 18447
gen 18448
mp 1054 2656 18449
intro 18450
dne 18451
intro 18452
mp 1055 2656 2656
intro 18454
intro 18455
mp 1057 2656 18456
intro 18457
dne 18458
mp 1055 18453 18459
intro 18460
mp 952 2656 2656
intro 18462
intro 18463
mp 1057 2656 18464
intro 18465
dne 18466
mp 952 18461 18467
intro 18468
mp 1059 2656 2656
intro 18470
intro 18471
mp 1061 2656 18472
intro 18473
dne 18474
mp 274 18475 5669
mp 1058 18469 18476
mp 104 2656 18477
intro 18478
mp 312 2656 2656
intro 18480
intro 18481
mp 324 2656 18482
intro 18483
dne 18484
mp 268 18485 2656
subst 1748 1 112 18486 5608
mp 1050 2656 2656
intro 18488
intro 18489
mp 1061 2656 18490
intro 18491
dne 18492
mp 268 18493 2656
subst 402 112 1 18487 18494
mp 104 2656 18495
intro 18496
mp 2769 18479 18497
intro 18498
dne 18499
intro 18500
intro 18501
gen 18502
gen 18503
gen 18504
gen 18505
mp 1068 18326 18506
intro 18507
imp 1158 89
all 18509
imp 18510 89
imp 1046 18511
all 18512
imp 1130 89
all 18514
imp 18515 89
ind 1046
spec 18514 51 2656
mp 520 18518 12746
intro 18519
mp 18516 18517 18520
imp 15741 89
all 18522
imp 18523 89
spec 18522 12463 2656
= 11996 11873
imp 18526 89
all 18527
imp 18528 89
+ 11878 11994
= 17 18530
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
imp 18529 18535
imp 18536 89
imp 18537 89
imp 15730 18538
imp 18539 89
imp 18540 89
imp 466 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 1208 18549
= 12068 1014
imp 18551 89
all 18552
imp 18553 89
+ 1019 12066
= 17 18555
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 18554 18560
imp 18561 89
imp 18562 89
imp 15753 18563
imp 18564 89
imp 18565 89
imp 466 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 1280 18574
all 18575
spec 1042 17 2656
spec 18576 5 18577
spec 18550 1 18578
mp 1000 18579 2656
mp 1039 18525 18580
intro 18581
mp 18524 2656 18582
intro 18583
gen 18584
mp 1045 2656 18585
intro 18586
dne 18587
intro 18588
gen 18589
mp 18513 18521 18590
gen 18591
mp 1048 18508 18592
intro 18593
* 127 750
s 18595
+ 18596 1
= 18597 11873
imp 18598 89
all 18599
imp 18600 89
+ 11878 18595
= 17 18602
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
imp 18601 18607
imp 18608 89
imp 18609 89
imp 15730 18610
imp 18611 89
imp 18612 89
imp 466 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
* 359 757
s 18622
+ 18623 1
= 18624 8392
imp 18625 89
all 18626
imp 18627 89
+ 8397 18622
= 17 18629
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
imp 18628 18634
imp 18635 89
imp 18636 89
imp 17342 18637
imp 18638 89
imp 18639 89
imp 466 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
= 7 627
imp 18649 89
all 18650
imp 18651 89
* 1 627
+ 18653 5
= 750 18654
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
imp 18652 18659
imp 18660 89
imp 18661 485
imp 8383 18662
all 18663
all 18664
imp 18665 89
imp 18636 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 766 485
imp 8467 18674
all 18675
all 18676
imp 18677 89
imp 8486 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
= 935 904
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
imp 901 18691
imp 18692 89
imp 18693 485
imp 895 18694
all 18695
all 18696
imp 18697 89
imp 891 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
all 18706
all 18707
spec 927 5 2656
spec 18708 1 18709
spec 925 231 18710
spec 18686 16373 18711
* 750 902
s 18713
+ 18714 1
= 18715 8473
imp 18716 89
all 18717
imp 18718 89
+ 8478 18713
= 17 18720
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 18719 18725
imp 18726 89
imp 18727 89
imp 17425 18728
imp 18729 89
imp 18730 89
imp 466 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 10480 8959
all 18740
all 18741
* 757 935
s 18743
+ 18744 1
= 18745 10486
imp 18746 89
all 18747
imp 18748 89
+ 10491 18743
= 17 18750
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 18749 18755
imp 18756 89
imp 18757 89
imp 18742 18758
imp 18759 89
imp 18760 89
imp 466 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 18766 89
all 18767
imp 18768 89
= 112 459
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
imp 457 18774
imp 18775 89
= 359 2257
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
imp 2256 18781
imp 18782 89
imp 17592 18783
imp 8467 18784
all 18785
all 18786
= 112 18720
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
imp 18719 18792
imp 18793 89
imp 18794 89
imp 18787 18795
imp 18796 89
imp 18797 89
imp 18776 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
spec 18767 5 2656
spec 18801 1 2656
= 451 6176
imp 18806 89
all 18807
imp 18808 89
+ 18051 51
= 127 18810
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 18809 18815
imp 18816 89
= 219 1001
imp 18818 89
all 18819
imp 18820 89
= 219 7274
imp 18822 89
all 18823
imp 18824 89
= 7 6152
imp 18826 89
all 18827
imp 18828 89
* 1 6152
+ 18830 5
= 359 18831
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 18829 18836
imp 18837 89
imp 18838 18044
imp 18825 18839
spec 18664 0 2656
spec 18840 51 18841
spec 229 359 2656
mp 18821 18842 18843
mp 18817 18844 2656
mp 466 2656 18845
imp 2557 89
* 489 359
s 18848
= 1253 18849
imp 18850 89
all 18851
imp 18852 89
* 1 18849
+ 18854 1251
= 750 18855
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 18853 18860
imp 18861 89
+ 489 1
= 18863 1414
imp 18864 89
all 18865
imp 18866 89
= 2097 1478
imp 18868 89
all 18869
imp 18870 89
* 2096 750
s 18872
= 7 18873
imp 18874 89
all 18875
imp 18876 89
* 1 18873
+ 18878 5
= 757 18879
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
imp 18877 18884
imp 18885 89
* 2096 127
s 18887
= 7 18888
imp 18889 89
all 18890
imp 18891 89
* 1 18888
+ 18893 5
= 359 18894
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
imp 18892 18899
imp 18900 89
imp 18886 18901
imp 18871 18902
* 1 902
imp 911 18661
imp 10480 18905
all 18906
spec 18907 6 2656
spec 18903 18904 18908
= 2097 6
imp 18910 89
all 18911
imp 18912 89
imp 5883 18913
spec 175 6 2656
spec 18914 757 18915
mp 1585 18916 2656
mp 18867 18909 18917
* 231 750
s 18919
= 7 18920
imp 18921 89
all 18922
imp 18923 89
* 1 18920
+ 18925 5
= 757 18926
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 18924 18931
imp 18932 89
= 2252 18873
imp 18934 89
all 18935
imp 18936 89
+ 18878 2250
= 757 18938
imp 18939 89
all 18940
imp 18941 89
imp 18942 89
imp 18937 18943
imp 18944 89
imp 18933 18945
imp 18218 18946
* 489 757
s 18948
= 8946 18949
imp 18950 89
all 18951
imp 18952 89
* 1 18949
+ 18954 8944
= 902 18955
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
imp 18953 18960
imp 18961 89
imp 911 18962
imp 8053 18963
all 18964
spec 18965 5 2656
spec 18947 1 18966
mp 1585 18967 2656
all 18907
imp 10531 945
all 18970
all 18971
= 380 1478
imp 18973 89
all 18974
imp 18975 89
imp 837 18933
imp 18976 18977
imp 18972 18978
= 169 3656
imp 18980 89
all 18981
imp 18982 89
* 168 935
s 18984
= 7 18985
imp 18986 89
all 18987
imp 18988 89
* 1 18985
+ 18990 5
= 1416 18991
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
imp 18989 18996
imp 18997 89
imp 18998 911
imp 18983 18999
all 19000
all 19001
imp 18661 911
imp 10480 19003
imp 19002 19004
all 19005
* 168 1416
s 19007
= 7 19008
imp 19009 89
all 19010
imp 19011 89
* 1 19008
+ 19013 5
= 1469 19014
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 19012 19019
imp 19020 89
imp 19021 944
imp 749 19022
all 19023
all 19024
imp 766 944
imp 952 19026
imp 19025 19027
all 19028
all 19029
* 168 1469
s 19031
= 7 19032
imp 19033 89
all 19034
imp 19035 89
* 1 19032
+ 19037 5
= 1390 19038
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 19036 19043
imp 19044 89
= 1416 759
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
imp 756 19050
imp 19051 89
imp 19045 19052
imp 749 19053
all 19054
all 19055
= 902 856
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 854 19061
imp 19062 89
imp 19063 18998
imp 952 19064
imp 19056 19065
all 19066
all 19067
all 19068
* 168 1390
s 19070
= 7 19071
imp 19072 89
all 19073
imp 19074 89
* 1 19071
+ 19076 5
= 1648 19077
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 19075 19082
imp 19083 89
imp 19084 766
imp 749 19085
all 19086
all 19087
imp 959 19021
imp 952 19089
imp 19088 19090
all 19091
all 19092
all 19093
all 19094
= 3623 937
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
imp 934 19100
imp 19101 89
imp 19102 766
imp 749 19103
all 19104
all 19105
= 1390 759
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
imp 756 19111
imp 19112 89
imp 959 19113
imp 952 19114
imp 19106 19115
all 19116
all 19117
all 19118
all 19119
all 19120
spec 968 359 2656
spec 19121 127 19122
spec 19095 112 19123
spec 19069 17 19124
spec 19030 7274 19125
spec 19006 5 19126
spec 18979 1 19127
mp 18969 19128 2656
mp 8383 19129 2656
mp 485 19130 2656
mp 18661 18968 19131
mp 18862 18918 19132
intro 19133
= 25 902
imp 19135 89
all 19136
imp 19137 89
imp 403 5883
imp 121 19139
spec 210 5 2656
spec 19140 757 19141
spec 3530 757 3531
mp 8383 19143 2656
mp 19138 19142 19144
mp 18847 19145 2656
mp 1585 19134 19146
mp 1265 2656 19147
intro 19148
* 17 1416
s 19150
+ 19151 1
* 11649 127
s 19153
= 19152 19154
imp 19155 89
all 19156
imp 19157 89
* 1 19154
+ 19159 19150
= 359 19160
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
imp 19158 19165
imp 19166 89
subst 331 5 757 2656 7145
* 10535 127
s 19169
= 2252 19170
imp 19171 89
all 19172
imp 19173 89
* 1 19170
+ 19175 2250
= 359 19176
imp 19177 89
all 19178
imp 19179 89
imp 19180 89
imp 19174 19181
imp 19182 89
* 1414 112
s 19184
= 7 19185
imp 19186 89
all 19187
imp 19188 89
* 1 19185
+ 19190 5
= 127 19191
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
imp 19189 19196
imp 19197 89
= 7445 19185
imp 19199 89
all 19200
imp 19201 89
+ 19190 757
= 127 19203
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
imp 19202 19208
imp 19209 89
* 1478 127
s 19211
= 1415 19212
imp 19213 89
all 19214
imp 19215 89
* 1 19212
+ 19217 902
= 359 19218
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
imp 19216 19223
imp 19224 89
= 7 19212
imp 19226 89
all 19227
imp 19228 89
+ 19217 5
= 359 19230
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 19229 19235
imp 19236 89
imp 19237 5429
imp 19225 19238
* 1417 359
s 19240
= 169 19241
imp 19242 89
all 19243
imp 19244 89
* 1 19241
+ 19246 17
= 750 19247
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
imp 19245 19252
imp 19253 89
= 7 19241
imp 19255 89
all 19256
imp 19257 89
+ 19246 5
= 750 19259
imp 19260 89
all 19261
imp 19262 89
imp 19263 89
imp 19258 19264
imp 19265 89
imp 19266 104
imp 19254 19267
all 19268
= 169 18920
imp 19270 89
all 19271
imp 19272 89
+ 18925 17
= 757 19274
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
imp 19273 19279
imp 19280 89
imp 18933 104
imp 19281 19282
all 19283
all 19284
= 902 704
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
imp 702 19290
imp 19291 89
= 902 830
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
imp 829 19297
imp 19298 89
imp 19299 104
imp 19292 19300
all 19301
all 19302
all 19303
spec 843 112 2656
spec 19304 17 19305
spec 19285 757 19306
spec 19269 750 19307
spec 19239 1 19308
* 1414 359
s 19310
= 7445 19311
imp 19312 89
all 19313
imp 19314 89
* 1 19311
+ 19316 757
= 750 19317
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 19315 19322
imp 19323 89
= 1415 1414
imp 19325 89
all 19326
imp 19327 89
= 4638 1478
imp 19329 89
all 19330
imp 19331 89
* 1478 750
s 19333
= 7 19334
imp 19335 89
all 19336
imp 19337 89
* 1 19334
+ 19339 5
= 757 19340
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
imp 19338 19345
imp 19346 89
imp 19347 19237
imp 19332 19348
spec 18907 757 2656
spec 19349 750 19350
spec 92 7274 2656
mp 19328 19351 19352
mp 19324 19353 2656
mp 19210 19309 19354
= 169 667
imp 19356 89
all 19357
imp 19358 89
* 1 667
+ 19360 17
= 359 19361
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
imp 19359 19366
imp 19367 89
subst 19368 5 757 2656 2656
mp 19198 19355 19369
subst 19183 750 1 19370 2656
subst 19167 757 5 19168 19371
mp 1265 2656 19372
intro 19373
mp 18847 19149 19374
intro 19375
dne 19376
intro 19377
intro 19378
gen 19379
gen 19380
mp 17342 2656 19381
mp 18636 19382 2656
intro 19383
mp 18639 18846 19384
intro 19385
mp 18642 18805 19386
intro 19387
mp 18803 18804 19388
intro 19389
intro 19390
mp 18665 2656 2656
intro 19392
intro 19393
mp 18667 2656 19394
intro 19395
dne 19396
mp 18665 19391 19397
intro 19398
mp 18636 2656 2656
intro 19400
intro 19401
mp 18667 2656 19402
intro 19403
dne 19404
mp 18636 19399 19405
intro 19406
mp 18668 19407 2656
mp 18769 2656 19408
intro 19409
gen 19410
mp 18670 2656 19411
intro 19412
dne 19413
mp 18739 2656 19414
intro 19415
gen 19416
mp 18673 18712 19417
intro 19418
dne 19419
intro 19420
mp 891 2656 2656
intro 19422
intro 19423
mp 990 2656 19424
intro 19425
dne 19426
mp 891 19421 19427
intro 19428
mp 988 2656 2656
intro 19430
intro 19431
mp 990 2656 19432
intro 19433
dne 19434
mp 988 19429 19435
intro 19436
mp 991 2656 2656
intro 19438
intro 19439
mp 993 2656 19440
intro 19441
dne 19442
mp 991 19437 19443
intro 19444
mp 993 2656 17996
intro 19446
dne 19447
mp 466 19445 19448
intro 19449
mp 994 19450 2656
mp 18648 2656 19451
intro 19452
gen 19453
mp 996 2656 19454
intro 19455
dne 19456
mp 18621 2656 19457
intro 19458
gen 19459
mp 999 2656 19460
intro 19461
dne 19462
intro 19463
gen 19464
gen 19465
gen 19466
mp 1043 18594 19467
intro 19468
* 231 757
s 19470
= 7 19471
imp 19472 89
all 19473
imp 19474 89
* 1 19471
+ 19476 5
= 902 19477
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
imp 19475 19482
imp 19483 89
imp 19484 89
all 19485
imp 944 89
all 19487
imp 19488 89
= 1416 478
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
imp 476 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
all 19499
spec 589 750 2656
spec 19500 359 19501
spec 19489 5 19502
= 169 19471
imp 19504 89
all 19505
imp 19506 89
+ 19476 17
= 902 19508
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 19507 19513
imp 19514 89
* 357 902
s 19516
= 7 19517
imp 19518 89
all 19519
imp 19520 89
* 1 19517
+ 19522 5
= 935 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 19521 19528
imp 19529 89
* 357 750
s 19531
= 169 19532
imp 19533 89
all 19534
imp 19535 89
* 1 19532
+ 19537 17
= 757 19538
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 19536 19543
imp 19544 89
= 7 19532
imp 19546 89
all 19547
imp 19548 89
+ 19537 5
= 757 19550
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
imp 19549 19555
imp 19556 89
imp 19557 104
imp 19545 19558
* 360 757
s 19560
= 169 19561
imp 19562 89
all 19563
imp 19564 89
* 1 19561
+ 19566 17
= 902 19567
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
imp 19565 19572
imp 19573 89
= 7 19561
imp 19575 89
all 19576
imp 19577 89
+ 19566 5
= 902 19579
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
imp 19578 19584
imp 19585 89
imp 19586 104
imp 19574 19587
all 19588
* 231 902
s 19590
= 169 19591
imp 19592 89
all 19593
imp 19594 89
* 1 19591
+ 19596 17
= 935 19597
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 19595 19602
imp 19603 89
= 7 19591
imp 19605 89
all 19606
imp 19607 89
+ 19596 5
= 935 19609
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 19608 19614
imp 19615 89
imp 19616 104
imp 19604 19617
all 19618
all 19619
= 1416 704
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 702 19625
imp 19626 89
= 1416 830
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 829 19632
imp 19633 89
imp 19634 104
imp 19627 19635
all 19636
all 19637
all 19638
spec 843 359 2656
spec 19639 127 19640
spec 19620 17 19641
spec 19589 1 19642
spec 19559 5 19643
imp 19530 19557
imp 18347 19645
imp 895 18999
all 19647
spec 19648 17 2656
spec 19646 1 19649
mp 18330 19650 2656
mp 19484 19651 2656
mp 17710 19644 19652
mp 17888 19653 2656
subst 19530 1 5 19654 2656
mp 19515 2656 19655
intro 19656
gen 19657
mp 19486 19503 19658
intro 19659
dne 19660
intro 19661
intro 19662
intro 19663
gen 19664
gen 19665
gen 19666
gen 19667
gen 19668
gen 19669
gen 19670
mp 969 19469 19671
intro 19672
imp 614 556
imp 223 19674
all 19675
+ 359 17
+ 19677 1
= 19678 5
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 19676 19683
imp 19684 89
imp 19685 89
imp 223 19686
imp 19687 89
imp 19688 89
all 19689
+ 750 112
+ 19691 1
= 19692 5
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 559 19697
imp 19698 89
imp 19699 89
imp 223 19700
imp 19701 89
imp 19702 89
all 19703
imp 19704 89
spec 569 113 2656
spec 19705 5 19706
imp 944 485
imp 1162 19708
all 19709
all 19710
imp 19711 89
imp 1232 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 911 863
imp 895 19721
all 19722
all 19723
imp 19724 89
all 19725
imp 2296 556
imp 223 19727
all 19728
imp 944 863
imp 1162 19730
all 19731
all 19732
imp 19733 89
all 19734
imp 19735 89
imp 8846 19736
imp 19729 19737
imp 223 19738
= 9022 5
imp 19740 89
all 19741
imp 19742 89
imp 18998 863
imp 749 19744
all 19745
all 19746
imp 19747 89
all 19748
imp 19749 89
imp 19743 19750
imp 559 19751
imp 223 19752
all 19753
= 1469 759
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 756 19759
imp 19760 89
imp 19761 863
imp 749 19762
all 19763
all 19764
imp 19765 89
all 19766
imp 19767 89
imp 17759 19768
imp 559 19769
imp 223 19770
all 19771
all 19772
spec 876 127 2656
spec 19773 112 19774
spec 19754 17 19775
spec 19739 1 19776
mp 223 19777 2656
mp 19676 19778 2656
= 2244 19677
imp 19780 89
all 19781
imp 19782 89
= 8842 19691
imp 19784 89
all 19785
imp 19786 89
imp 19696 8846
imp 19787 19788
= 9022 17
imp 19790 89
all 19791
imp 19792 89
imp 108 19743
imp 19793 19794
all 19795
spec 125 127 2656
spec 19796 10004 19797
spec 19789 1 19798
= 10004 10004
spec 19781 5 2656
refl 10004
law 19802
mp 19800 19801 19803
intro 19804
mp 19783 19799 19805
mp 19682 19806 2656
mp 5705 19779 19807
imp 18998 485
imp 1585 19809
all 19810
all 19811
imp 19812 89
imp 1604 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
* 360 112
s 19822
= 358 19823
imp 19824 89
all 19825
imp 19826 89
* 1 19823
+ 19828 127
= 5 19829
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
imp 19827 19834
imp 19835 89
= 127 18654
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 18652 19841
imp 19842 89
= 112 18654
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
imp 18652 19848
imp 19849 89
imp 19843 19850
imp 1162 19851
all 19852
all 19853
imp 19854 89
imp 19836 19855
imp 19856 89
imp 19857 89
all 19858
imp 2296 662
imp 223 19860
all 19861
imp 8109 735
imp 223 19863
all 19864
* 1001 127
s 19866
= 169 19867
imp 19868 89
all 19869
imp 19870 89
* 1 19867
+ 19872 17
= 5 19873
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 19871 19878
imp 19879 89
= 359 759
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
imp 756 19885
imp 19886 89
imp 19887 773
imp 1585 19888
all 19889
all 19890
imp 19891 89
imp 19880 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 552 19897
imp 19865 19898
imp 274 19899
imp 552 618
imp 223 19901
all 19902
= 5 17881
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 17880 19908
imp 19909 89
= 750 904
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 901 19915
imp 19916 89
= 112 904
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
imp 901 19922
imp 19923 89
imp 19917 19924
imp 749 19925
all 19926
all 19927
imp 19928 89
imp 19910 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 614 19934
imp 19903 19935
imp 610 19936
all 19937
spec 789 1 2656
spec 788 5 19939
spec 19938 112 19940
spec 19900 17 19941
mp 301 19942 2656
mp 19862 19943 2656
= 19692 17
imp 19945 89
all 19946
imp 19947 89
= 113 19691
imp 19949 89
all 19950
imp 19951 89
+ 757 127
= 128 19953
imp 19954 89
all 19955
imp 19956 89
+ 19953 1
= 19958 5
imp 19959 89
all 19960
imp 19961 89
imp 19962 848
imp 19957 19963
spec 8855 19677 8856
spec 19964 5 19965
+ 17 359
= 19967 19677
spec 19950 359 2656
spec 10043 359 10044
mp 19968 19969 19970
intro 19971
mp 19952 19966 19972
mp 19948 19973 2656
mp 117 19944 19974
imp 19021 485
imp 7270 19976
all 19977
all 19978
imp 19979 89
imp 8023 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
spec 19986 1 2656
imp 944 19850
imp 1162 19990
all 19991
all 19992
imp 19993 89
imp 19836 19994
imp 19995 89
spec 19816 17 2656
mp 19836 2656 2656
= 359 18926
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
imp 18924 20003
imp 20004 89
= 127 18926
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 18924 20010
imp 20011 89
imp 20005 20012
imp 17755 20013
= 359 904
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
imp 901 20019
imp 20020 89
imp 19917 20021
imp 7270 20022
all 20023
spec 20024 5 2656
spec 20014 1 20025
mp 1162 20026 2656
* 231 935
s 20028
= 7 20029
imp 20030 89
all 20031
imp 20032 89
* 1 20029
+ 20034 5
= 1416 20035
imp 20036 89
all 20037
imp 20038 89
imp 20039 89
imp 20033 20040
imp 20041 89
imp 20042 20005
imp 17755 20043
imp 19021 19917
imp 7270 20045
all 20046
spec 20047 5 2656
spec 20044 1 20048
mp 1162 20049 2656
mp 944 20050 2656
mp 19843 20027 20051
intro 20052
intro 20053
gen 20054
gen 20055
mp 19993 19998 20056
intro 20057
mp 19996 19997 20058
intro 20059
mp 19818 19989 20060
intro 20061
intro 20062
mp 19854 2656 2656
intro 20064
intro 20065
mp 19856 2656 20066
intro 20067
dne 20068
mp 19854 20063 20069
intro 20070
intro 19998
intro 20072
mp 19856 2656 20073
intro 20074
dne 20075
mp 19836 20071 20076
intro 20077
mp 19857 20078 2656
mp 19988 2656 20079
intro 20080
gen 20081
mp 19859 19975 20082
intro 20083
dne 20084
mp 19821 2656 20085
intro 20086
gen 20087
mp 19726 19808 20088
intro 20089
dne 20090
intro 20091
mp 19682 2656 2656
intro 20093
intro 20094
mp 19684 2656 20095
intro 20096
dne 20097
mp 19682 20092 20098
intro 20099
mp 19676 2656 2656
intro 20101
intro 20102
mp 19684 2656 20103
intro 20104
dne 20105
mp 19676 20100 20106
intro 20107
mp 19685 2656 2656
intro 20109
intro 20110
mp 19687 2656 20111
intro 20112
dne 20113
mp 19685 20108 20114
intro 20115
intro 12677
intro 20117
mp 19687 2656 20118
intro 20119
dne 20120
mp 223 20116 20121
intro 20122
mp 19688 20123 2656
mp 19720 2656 20124
intro 20125
gen 20126
mp 19690 19707 20127
intro 20128
dne 20129
gen 20130
gen 20131
gen 20132
gen 20133
mp 928 19673 20134
intro 20135
imp 911 19850
imp 7935 20137
all 20138
all 20139
imp 20140 89
all 20141
imp 20142 89
imp 552 20143
all 20144
= 25 17
imp 20146 89
all 20147
imp 20148 89
spec 20144 5 2656
spec 92 5 2656
mp 20149 20150 20151
intro 20152
= 169 357
imp 20154 89
all 20155
imp 20156 89
imp 20157 20137
all 20158
all 20159
imp 20160 89
all 20161
imp 20162 89
imp 253 20163
imp 20144 20164
all 20165
= 2 17
imp 20167 89
all 20168
imp 20169 89
imp 470 864
all 20171
all 20172
imp 20173 89
all 20174
imp 20175 89
imp 20170 20176
ind 20144
= 0 478
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
imp 476 20183
imp 20184 89
imp 18661 20185
imp 470 20186
all 20187
all 20188
spec 20174 0 2656
= 169 17
imp 20191 89
all 20192
imp 20193 89
spec 181 5 2656
= 380 0
imp 20196 89
all 20197
imp 20198 89
imp 97 5883
imp 20199 20200
spec 17768 0 17769
spec 20201 5 20202
mp 470 20203 2656
spec 97 5 2656
mp 20170 20204 20205
mp 20194 20195 20206
intro 20207
dne 20208
intro 20209
intro 20210
gen 20211
gen 20212
mp 20189 20190 20213
intro 20214
intro 20215
mp 20177 20178 20216
= 169 360
imp 20218 89
all 20219
imp 20220 89
imp 944 773
imp 20221 20222
all 20223
all 20224
imp 20225 89
all 20226
imp 20227 89
imp 18933 89
all 20229
imp 911 89
all 20231
imp 20232 89
= 935 478
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
imp 476 20238
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
all 20243
spec 589 359 2656
spec 20244 127 20245
spec 20233 5 20246
imp 18998 19924
imp 1005 20248
all 20249
all 20250
imp 20251 89
all 20252
imp 20253 89
* 357 359
s 20255
= 169 20256
imp 20257 89
all 20258
imp 20259 89
* 1 20256
+ 20261 17
= 5 20262
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 20260 20267
imp 20268 89
imp 20021 19924
imp 895 20270
all 20271
all 20272
imp 20273 89
imp 20269 20274
imp 20275 89
imp 20276 89
all 20277
= 59 750
imp 20279 89
all 20280
imp 20281 89
imp 2296 20282
imp 223 20283
all 20284
* 360 750
s 20286
= 169 20287
imp 20288 89
all 20289
imp 20290 89
* 1 20287
+ 20292 17
= 5 20293
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 20291 20298
imp 20299 89
= 750 937
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
imp 934 20305
imp 20306 89
= 112 937
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
imp 934 20312
imp 20313 89
imp 20307 20314
imp 1162 20315
all 20316
all 20317
imp 20318 89
imp 20300 20319
imp 20320 89
imp 20321 89
all 20322
imp 20323 89
imp 2296 20324
imp 20285 20325
imp 2230 20326
= 59 757
imp 20328 89
all 20329
imp 20330 89
imp 552 20331
imp 223 20332
all 20333
= 5 19508
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
imp 19507 20339
imp 20340 89
= 757 18991
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
imp 18989 20346
imp 20347 89
= 112 18991
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
imp 18989 20353
imp 20354 89
imp 20348 20355
imp 749 20356
all 20357
all 20358
imp 20359 89
imp 20341 20360
imp 20361 89
imp 20362 89
all 20363
imp 20364 89
imp 8109 20365
imp 20334 20366
imp 1451 20367
all 20368
= 902 759
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 756 20374
imp 20375 89
imp 20376 773
imp 749 20377
all 20378
all 20379
imp 20380 89
imp 745 20381
imp 20382 89
imp 20383 89
all 20384
imp 20385 89
imp 552 20386
imp 738 20387
imp 274 20388
all 20389
all 20390
spec 789 5 2656
spec 20391 112 20392
spec 20369 17 20393
spec 20327 1 20394
mp 610 20395 2656
imp 8135 20282
imp 223 20397
spec 20398 1 2656
mp 223 20399 2656
imp 5705 108
imp 9082 20401
spec 124 112 12257
spec 20402 359 20403
mp 614 20404 2656
mp 8841 20405 2656
mp 8109 20400 20406
intro 20407
intro 20408
gen 20409
mp 621 20396 20410
= 9022 127
imp 20412 89
all 20413
imp 20414 89
imp 17759 108
imp 19138 20416
spec 124 750 12257
spec 20417 112 20418
* 357 757
s 20420
= 7 20421
imp 20422 89
all 20423
imp 20424 89
* 1 20421
+ 20426 5
= 902 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20425 20432
imp 20433 89
imp 20434 8531
imp 944 8574
all 20436
= 8 1416
imp 20438 89
all 20439
imp 20440 89
imp 19496 20441
all 20442
all 20443
spec 794 750 2656
spec 20444 359 20445
spec 20437 17 20446
spec 20435 1 20447
mp 18933 20448 2656
mp 8135 20419 20449
mp 20415 20450 2656
mp 614 20411 20451
imp 19021 20314
imp 11868 20453
all 20454
all 20455
imp 20456 89
all 20457
imp 20458 89
spec 20457 1 2656
imp 4109 89
= 380 757
imp 20462 89
all 20463
imp 20464 89
= 750 19609
imp 20466 89
all 20467
imp 20468 89
imp 20469 89
imp 19608 20470
imp 20471 89
= 127 19609
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
imp 19608 20477
imp 20478 89
imp 20472 20479
imp 20465 20480
= 359 18991
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
imp 18989 20486
imp 20487 89
imp 20348 20488
imp 1585 20489
all 20490
spec 20491 5 2656
spec 20481 1 20492
mp 895 20493 2656
* 231 1416
s 20495
= 7 20496
imp 20497 89
all 20498
imp 20499 89
* 1 20496
+ 20501 5
= 1469 20502
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 20500 20507
imp 20508 89
imp 20509 20472
imp 20465 20510
imp 19045 20348
imp 1585 20512
all 20513
spec 20514 5 2656
spec 20511 1 20515
mp 895 20516 2656
mp 18998 20517 2656
mp 20021 20494 20518
intro 20519
spec 19140 359 19141
spec 3530 359 3531
mp 1005 20522 2656
mp 8866 20521 20523
mp 20461 20524 2656
mp 895 20520 20525
mp 19924 2656 20526
intro 20527
* 6 902
s 20529
= 169 20530
imp 20531 89
all 20532
imp 20533 89
* 1 20530
+ 20535 17
= 127 20536
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
imp 20534 20541
imp 20542 89
subst 331 5 359 2656 7145
* 1001 935
s 20545
= 7 20546
imp 20547 89
all 20548
imp 20549 89
* 1 20546
+ 20551 5
= 1416 20552
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
imp 20550 20557
imp 20558 89
* 7274 902
s 20560
= 7 20561
imp 20562 89
all 20563
imp 20564 89
* 1 20561
+ 20566 5
= 127 20567
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
imp 20565 20572
imp 20573 89
= 358 20546
imp 20575 89
all 20576
imp 20577 89
+ 20551 127
= 1416 20579
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
imp 20578 20584
imp 20585 89
* 7274 1416
s 20587
= 1589 20588
imp 20589 89
all 20590
imp 20591 89
* 1 20588
+ 20593 359
= 1469 20594
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
imp 20592 20599
imp 20600 89
= 7 20588
imp 20602 89
all 20603
imp 20604 89
+ 20593 5
= 1469 20606
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
imp 20605 20611
imp 20612 89
imp 20613 5706
imp 20601 20614
* 1414 1469
s 20616
= 169 20617
imp 20618 89
all 20619
imp 20620 89
* 1 20617
+ 20622 17
= 1390 20623
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
imp 20621 20628
imp 20629 89
= 7 20617
imp 20631 89
all 20632
imp 20633 89
+ 20622 5
= 1390 20635
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
imp 20634 20640
imp 20641 89
imp 20642 104
imp 20630 20643
all 20644
* 231 1390
s 20646
= 169 20647
imp 20648 89
all 20649
imp 20650 89
* 1 20647
+ 20652 17
= 1648 20653
imp 20654 89
all 20655
imp 20656 89
imp 20657 89
imp 20651 20658
imp 20659 89
= 7 20647
imp 20661 89
all 20662
imp 20663 89
+ 20652 5
= 1648 20665
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
imp 20664 20670
imp 20671 89
imp 20672 104
imp 20660 20673
all 20674
all 20675
= 3623 704
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
imp 702 20681
imp 20682 89
= 3623 830
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
imp 829 20688
imp 20689 89
imp 20690 104
imp 20683 20691
all 20692
all 20693
all 20694
spec 843 935 2656
spec 20695 902 20696
spec 20676 359 20697
spec 20645 112 20698
spec 20615 1 20699
mp 20586 20700 2656
mp 20559 20701 2656
subst 20574 112 1 20702 2656
intro 20703
* 6 1416
s 20705
= 169 20706
imp 20707 89
all 20708
imp 20709 89
* 1 20706
+ 20711 17
= 1469 20712
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 20710 20717
imp 20718 89
refl 359
law 20720
subst 2601 359 5 20544 20721
subst 20719 5 359 20722 2656
mp 20559 20704 20723
subst 20543 359 5 20544 20724
mp 19924 2656 20725
intro 20726
mp 20461 20528 20727
intro 20728
dne 20729
intro 20730
intro 20731
gen 20732
gen 20733
mp 20251 20460 20734
intro 20735
intro 20736
mp 20273 2656 2656
intro 20738
intro 20739
mp 20275 2656 20740
intro 20741
dne 20742
mp 20273 20737 20743
intro 20744
mp 20269 2656 2656
intro 20746
intro 20747
mp 20275 2656 20748
intro 20749
dne 20750
mp 20269 20745 20751
intro 20752
mp 20276 20753 2656
mp 20459 2656 20754
intro 20755
gen 20756
mp 20278 20452 20757
intro 20758
dne 20759
mp 20254 2656 20760
intro 20761
gen 20762
mp 20230 20247 20763
intro 20764
dne 20765
mp 20228 2656 20766
intro 20767
gen 20768
mp 20142 12599 20769
intro 20770
dne 20771
intro 20772
= 25 168
imp 20774 89
all 20775
imp 20776 89
imp 186 108
imp 20777 20778
spec 124 193 12257
spec 20779 17 20780
spec 102 1 2656
mp 102 20781 20782
mp 253 20783 2656
mp 552 20773 20784
intro 20785
intro 20786
gen 20787
mp 20166 20217 20788
mp 20145 20153 20789
intro 20790
intro 20791
intro 20792
gen 20793
gen 20794
gen 20795
gen 20796
mp 877 20136 20797
intro 20798
+ 712 5
= 20800 359
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 829 20805
imp 20806 89
+ 712 17
= 20808 359
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
imp 702 20813
imp 20814 89
= 380 20256
imp 20816 89
all 20817
imp 20818 89
* 20256 1
+ 20820 112
= 20821 750
imp 20822 89
all 20823
imp 20824 89
imp 20825 89
imp 20819 20826
imp 20827 89
= 7 20256
imp 20829 89
all 20830
imp 20831 89
+ 20820 5
= 20833 750
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
imp 20832 20838
imp 20839 89
imp 20840 402
imp 20828 20841
* 20287 1
+ 20843 17
= 20844 757
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20291 20849
imp 20850 89
= 7 20287
imp 20852 89
all 20853
imp 20854 89
+ 20843 5
= 20856 757
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 20855 20861
imp 20862 89
imp 20863 104
imp 20851 20864
all 20865
= 800 902
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
imp 799 20871
imp 20872 89
= 237 902
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
imp 235 20878
imp 20879 89
imp 20880 104
imp 20873 20881
all 20882
all 20883
spec 819 127 2656
spec 20884 471 20885
spec 20866 5 20886
spec 20842 1 20887
+ 20261 5
= 750 20889
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
imp 20832 20894
imp 20895 89
imp 20896 20840
* 752 1
+ 20898 5
= 20899 757
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
imp 756 20904
imp 20905 89
imp 766 20906
all 20907
= 902 478
imp 20909 89
all 20910
imp 20911 89
imp 20912 89
imp 476 20913
imp 20914 89
= 572 902
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
imp 476 20920
imp 20921 89
imp 20915 20922
all 20923
all 20924
spec 824 127 2656
spec 20925 112 20926
spec 20908 17 20927
spec 20897 5 20928
mp 711 20929 2656
mp 20815 20888 20930
spec 20897 1 20928
mp 837 20932 2656
mp 20807 20931 20933
intro 20934
intro 20935
gen 20936
gen 20937
gen 20938
gen 20939
gen 20940
mp 844 20799 20941
intro 20942
mp 476 2656 2656
intro 20944
intro 20945
mp 484 2656 20946
intro 20947
dne 20948
mp 476 2656 20949
mp 482 2656 2656
intro 20951
intro 20952
mp 484 2656 20953
intro 20954
dne 20955
spec 20810 1 2656
* 670 5
+ 20958 17
= 20959 1
subst 5946 127 478 2656 8914
= 20959 42
= 712 703
spec 66 472 2656
spec 20963 1 20964
refl 572
law 20966
subst 20962 571 477 20965 20967
subst 20960 478 127 20961 20968
mp 573 20957 20969
intro 20970
mp 20812 2656 20971
intro 20972
gen 20973
mp 481 20956 20974
intro 20975
dne 20976
mp 576 20950 20977
intro 20978
intro 20979
gen 20980
gen 20981
gen 20982
gen 20983
mp 825 20943 20984
intro 20985
imp 370 89
all 20987
+ 365 17
= 366 20989
= 6188 10042
imp 20991 5964
= 16986 13
imp 20993 18193
all 20994
spec 46 112 2656
spec 20995 17 20996
spec 20992 365 20997
+ 17569 127
= 20999 1
* 360 1
+ 21001 112
+ 17569 112
= 21002 21003
spec 8231 1 8232
= 380 360
imp 21006 89
all 21007
imp 21008 89
= 358 1001
imp 21010 89
all 21011
imp 21012 89
+ 1182 112
= 21014 750
+ 21001 127
= 21016 750
imp 21017 204
imp 21015 21018
imp 21013 21019
= 1589 7274
imp 21021 89
all 21022
imp 21023 89
+ 1590 127
= 21025 757
* 1001 1
+ 21027 359
= 21028 757
imp 21029 204
imp 21026 21030
imp 21024 21031
all 21032
= 1477 1414
imp 21034 89
all 21035
imp 21036 89
+ 7275 359
= 21038 902
* 7274 1
+ 21040 17
= 21041 902
imp 21042 204
imp 21039 21043
imp 21037 21044
all 21045
all 21046
= 358 1478
imp 21048 89
all 21049
imp 21050 89
+ 8057 112
= 21052 935
* 1414 1
+ 21054 17
= 21055 935
imp 21056 204
imp 21053 21057
imp 21051 21058
all 21059
all 21060
all 21061
= 366 1416
= 369 1416
imp 21064 204
imp 21063 21065
imp 364 21066
all 21067
all 21068
all 21069
all 21070
spec 378 359 2656
spec 21071 127 21072
spec 21062 17 21073
spec 21047 112 21074
spec 21033 1 21075
spec 21020 5 21076
mp 21009 21077 2656
mp 370 21078 2656
mp 367 21079 2656
mp 108 21005 21080
= 1589 1001
imp 21082 89
all 21083
imp 21084 89
= 20999 750
= 21002 750
imp 21087 552
imp 21086 21088
imp 21085 21089
= 1477 7274
imp 21091 89
all 21092
imp 21093 89
+ 1590 359
= 21095 757
+ 21027 127
= 21097 757
imp 21098 204
imp 21096 21099
imp 21094 21100
all 21101
= 7445 1414
imp 21103 89
all 21104
imp 21105 89
+ 7275 750
= 21107 902
imp 21108 21043
imp 21106 21109
all 21110
all 21111
spec 21062 112 21073
spec 21112 17 21113
spec 21102 5 21114
spec 21090 1 21115
mp 364 21116 2656
mp 367 21117 2656
mp 370 21118 2656
mp 204 21081 21119
subst 331 5 1 21120 7145
subst 1748 1 5 21121 5608
refl 20989
law 21123
subst 21004 5 1 21122 21124
= 1 21014
refl 369
law 21127
subst 21126 369 359 2656 21128
subst 5966 369 20989 21125 21129
subst 21000 359 20989 21130 2656
mp 20990 20998 21131
mp 5930 2656 21132
intro 21133
gen 21134
mp 20988 2656 21135
intro 21136
dne 21137
mp 37 2656 21138
intro 21139
gen 21140
mp 803 2656 21141
intro 21142
dne 21143
intro 21144
mp 811 2656 2656
intro 21146
intro 21147
mp 813 2656 21148
intro 21149
dne 21150
mp 811 21145 21151
intro 21152
mp 235 2656 2656
intro 21154
intro 21155
mp 813 2656 21156
intro 21157
dne 21158
mp 235 21153 21159
intro 21160
mp 814 21161 2656
intro 21162
mp 804 2656 2656
intro 21164
intro 21165
mp 806 2656 21166
intro 21167
dne 21168
mp 804 21163 21169
intro 21170
mp 799 2656 2656
intro 21172
intro 21173
mp 806 2656 21174
intro 21175
dne 21176
mp 799 21171 21177
intro 21178
mp 807 21179 2656
intro 21180
intro 21181
gen 21182
gen 21183
gen 21184
gen 21185
mp 820 20986 21186
intro 21187
+ 5 477
= 21189 127
spec 9080 477 2656
* 5 670
+ 17 21192
= 21193 1
spec 10065 477 10066
subst 21194 478 127 20961 21195
mp 21190 21191 21196
intro 21197
mp 9082 2656 21198
intro 21199
gen 21200
mp 481 20956 21201
intro 21202
dne 21203
intro 21204
gen 21205
gen 21206
gen 21207
gen 21208
mp 795 21188 21209
intro 21210
* 6 359
s 21212
* 21213 1
* 20256 17
s 21215
= 21214 21216
imp 21217 89
all 21218
imp 21219 89
imp 278 21220
all 21221
imp 21222 89
all 21223
imp 204 618
imp 223 21225
all 21226
* 6 750
s 21228
* 21229 1
* 18920 17
s 21231
= 21230 21232
imp 21233 89
all 21234
imp 21235 89
imp 253 21236
all 21237
imp 21238 89
all 21239
imp 21240 89
imp 21227 21241
imp 610 21242
spec 684 17 2656
spec 21243 5 21244
mp 274 21245 2656
mp 738 21246 2656
+ 20261 112
= 5 21248
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
imp 20819 21253
imp 21254 89
imp 911 19924
imp 895 21256
all 21257
all 21258
imp 21259 89
imp 21255 21260
imp 21261 89
imp 21262 89
all 21263
imp 21264 89
s 20958
* 669 359
+ 21267 17
* 21266 21268
+ 359 21269
= 21270 704
imp 21271 89
all 21272
imp 21273 89
imp 21274 89
imp 702 21275
imp 21276 89
* 20287 112
s 21278
* 20286 757
+ 21280 127
* 21279 21281
+ 757 21282
= 21283 759
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 756 21288
imp 21289 89
imp 766 21290
imp 749 21291
all 21292
all 21293
imp 21294 89
imp 21277 21295
imp 21296 89
s 571
* 471 127
+ 21299 5
* 21298 21300
+ 127 21301
spec 21263 21302 2656
= 25 669
imp 21304 89
all 21305
imp 21306 89
imp 121 3529
spec 175 5 2656
spec 21308 471 21309
= 128 669
imp 21311 89
all 21312
imp 21313 89
= 25 127
imp 21315 89
all 21316
imp 21317 89
imp 5705 121
imp 8794 21319
spec 9462 112 9463
spec 21320 471 21321
mp 21318 21322 2656
+ 6151 1
= 21324 669
imp 21325 89
all 21326
imp 21327 89
= 128 6151
imp 21329 89
all 21330
imp 21331 89
= 2244 6162
imp 21333 89
all 21334
imp 21335 89
= 6786 5
imp 21337 89
all 21338
imp 21339 89
imp 21340 5705
imp 21336 21341
= 8842 17
imp 21343 89
all 21344
imp 21345 89
imp 108 8846
imp 21346 21347
all 21348
spec 125 112 2656
spec 21349 6175 21350
spec 21342 471 21351
= 112 6175
imp 5706 5705
spec 110 112 2656
spec 21354 6175 21355
= 1 6151
refl 6175
law 21358
subst 21357 6175 112 6212 21359
mp 21353 21356 21360
mp 21332 21352 21361
= 219 357
imp 21363 89
all 21364
imp 21365 89
= 6786 365
imp 21367 89
all 21368
imp 21369 89
imp 5705 21370
imp 21366 21371
= 219 360
imp 21373 89
all 21374
imp 21375 89
= 6873 1182
imp 21377 89
all 21378
imp 21379 89
imp 108 21380
imp 21376 21381
all 21382
= 6873 148
imp 21384 89
all 21385
imp 21386 89
imp 108 21387
imp 274 21388
all 21389
all 21390
spec 157 51 2656
spec 21391 168 21392
spec 21383 112 21393
spec 21372 112 21394
spec 229 17 2656
mp 11783 21395 21396
mp 6253 21397 6288
mp 21328 21362 21398
mp 21314 21323 21399
mp 21307 21310 21400
mp 702 2656 21401
* 1 21300
+ 21403 127
* 21404 472
+ 21405 5
= 21302 21406
spec 21272 21404 2656
s 712
* 21409 21268
+ 359 21410
* 1 21268
+ 21412 359
* 21413 670
+ 21414 17
= 21411 21415
s 20820
* 20255 750
+ 21418 5
* 21417 21419
+ 750 21420
* 1 21419
+ 21422 750
* 21423 20256
+ 21424 5
= 21421 21425
all 21426
s 20843
* 20286 17
+ 21429 5
* 21428 21430
+ 17 21431
* 1 21430
+ 21433 17
* 21434 20287
+ 21435 5
= 21432 21436
all 21437
all 21438
spec 697 471 2656
spec 21439 127 21440
spec 21427 5 21441
spec 21416 1 21442
mp 21407 21408 21443
intro 21444
mp 21274 21402 21445
intro 21446
mp 21277 2656 21447
= 20898 21282
imp 21449 89
all 21450
imp 21451 89
* 19471 1
= 21453 5
imp 21454 89
all 21455
imp 21456 89
+ 902 5
= 21458 19508
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 19507 21463
imp 21464 89
imp 21457 21465
imp 19515 21466
+ 21418 112
* 21216 21468
= 169 19517
imp 21470 89
all 21471
imp 21472 89
+ 19522 17
= 935 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21473 21479
imp 21480 89
* 19517 1
= 21482 5
imp 21483 89
all 21484
imp 21485 89
+ 935 5
= 21487 21474
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
imp 21473 21492
imp 21493 89
imp 21486 21494
imp 21481 21495
all 21496
= 169 20029
imp 21498 89
all 21499
imp 21500 89
+ 20034 17
= 1416 21502
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
imp 21501 21507
imp 21508 89
* 20029 1
= 21510 5
imp 21511 89
all 21512
imp 21513 89
+ 1416 5
= 21515 21502
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
imp 21501 21520
imp 21521 89
imp 21514 21522
imp 21509 21523
all 21524
all 21525
= 1469 704
imp 21527 89
all 21528
imp 21529 89
imp 21530 89
imp 702 21531
imp 21532 89
+ 1469 5
= 21534 704
imp 21535 89
all 21536
imp 21537 89
imp 21538 89
imp 702 21539
imp 21540 89
imp 716 21541
imp 21533 21542
all 21543
all 21544
all 21545
spec 730 750 2656
spec 21546 359 21547
spec 21526 5 21548
spec 21497 1 21549
spec 21467 21469 21550
mp 766 21551 2656
= 20898 21279
imp 21553 89
all 21554
imp 21555 89
* 1001 757
s 21557
* 21558 127
s 21559
= 21453 21560
imp 21561 89
all 21562
imp 21563 89
* 21560 5
= 21453 21565
imp 21566 89
all 21567
imp 21568 89
imp 21564 21569
= 21482 17
imp 21571 89
all 21572
imp 21573 89
= 21482 69
imp 21575 89
all 21576
imp 21577 89
imp 21574 21578
all 21579
spec 540 21213 2656
spec 21580 21216 21581
spec 21570 21468 21582
* 6 757
s 21584
* 21585 1
= 21586 21560
imp 21587 89
all 21588
imp 21589 89
imp 7478 21590
spec 21591 5 2656
mp 749 21592 2656
mp 21556 21583 21593
mp 21452 21552 21594
intro 21595
intro 21596
gen 21597
gen 21598
mp 21294 21448 21599
intro 21600
mp 21297 21303 21601
intro 21602
mp 21265 2656 21603
intro 21604
gen 21605
mp 21224 21247 21606
intro 21607
dne 21608
intro 21609
intro 21610
intro 21611
gen 21612
gen 21613
gen 21614
gen 21615
mp 790 21211 21616
intro 21617
mp 702 2656 2656
intro 21619
intro 21620
mp 710 2656 21621
intro 21622
dne 21623
mp 702 2656 21624
mp 708 2656 2656
intro 21626
intro 21627
mp 710 2656 21628
intro 21629
dne 21630
+ 750 17
= 21632 21248
imp 21633 89
all 21634
imp 21635 89
= 20820 17
imp 21637 89
all 21638
+ 757 112
+ 20292 127
= 21640 21641
imp 21642 89
all 21643
imp 21644 89
* 8 20256
+ 21646 112
= 21632 21647
spec 21643 8 2656
* 18 20287
+ 21650 127
= 10042 21651
* 5 20256
+ 21653 112
subst 2591 750 21654 2656 14095
* 17 20287
+ 21656 127
+ 21657 1
= 21658 21651
* 20287 5
= 1 21660
refl 20820
law 21662
subst 21661 20820 17 2656 21663
subst 311 17 20820 21664 17466
+ 21657 21660
= 21666 1
* 1 16340
* 5 16340
+ 486 112
+ 21669 21670
+ 5 21671
+ 10398 21672
+ 21668 21673
+ 1 21674
= 1 21651
= 21651 1
+ 21669 486
+ 5 21678
+ 10398 21679
+ 21668 21680
+ 1 21681
+ 21682 112
* 5 16347
* 17 16347
+ 21685 17457
+ 17 21686
+ 1088 21687
+ 21684 21688
+ 5 21689
+ 21690 127
= 21691 1
+ 21681 112
+ 1 21693
+ 21689 127
+ 5 21695
= 21696 8
= 21695 1
+ 21680 112
+ 21668 21699
+ 21688 127
+ 21684 21701
+ 21684 1
= 21702 21703
= 21701 1
+ 21679 112
+ 10398 21706
+ 21687 127
+ 1088 21708
= 21709 10381
= 21708 1
+ 21678 112
+ 5 21712
+ 21686 127
+ 17 21714
= 21715 25
+ 21686 1
+ 17457 1
+ 21685 21718
= 21717 21719
* 112 16471
+ 21721 5
+ 21722 1
+ 21721 8
= 21723 21724
all 21725
spec 23 21669 2656
spec 21726 486 21727
spec 21720 112 21728
refl 21713
law 21730
subst 21716 21712 21671 21729 21731
+ 21687 1
+ 17 21717
= 21733 21734
+ 112 8
= 159 21736
all 21737
spec 23 5 2656
spec 21738 21678 21739
spec 21735 112 21740
subst 21711 21713 21672 21732 21741
refl 21707
law 21743
subst 21710 21706 21672 21742 21744
+ 21688 1
+ 1088 21733
= 21746 21747
spec 16088 21679 16089
spec 21748 112 21749
subst 21705 21707 21673 21745 21750
refl 21700
law 21752
subst 21704 21699 21673 21751 21753
+ 21689 1
+ 21684 21746
= 21755 21756
* 17 16471
+ 21758 5
+ 21759 1
+ 21758 8
= 21760 21761
all 21762
spec 23 21668 2656
spec 21763 21680 21764
spec 21757 112 21765
subst 21698 21700 21674 21754 21766
refl 21694
law 21768
subst 21697 21693 21674 21767 21769
+ 21690 1
+ 5 21755
= 21771 21772
spec 23 1 2656
spec 22 21681 21774
spec 21773 112 21775
subst 21692 21694 21675 21770 21776
= 21651 6188
= 21650 1
+ 16340 359
+ 51 21780
* 13 21781
+ 5 17
+ 16347 750
+ 51 21784
* 21783 21785
= 21786 1
+ 21668 10398
+ 1 21788
+ 21789 21679
+ 21684 1088
+ 5 21791
+ 21792 21687
= 21793 1
+ 21788 21679
+ 1 21795
+ 21791 21687
+ 5 21797
= 21798 8
+ 21791 1
+ 21684 10381
= 21800 21801
spec 21763 10398 21764
spec 21802 21679 21803
refl 21796
law 21805
subst 21799 21795 21681 21804 21806
+ 21792 1
+ 5 21800
= 21808 21809
spec 22 21788 21774
spec 21810 21679 21811
subst 21794 21796 21682 21807 21812
* 1 21781
* 5 21781
+ 21814 21815
* 5 21785
* 17 21785
+ 21817 21818
= 21819 1
+ 21789 21815
+ 21792 21818
= 21822 21808
= 21818 1
* 5 51
* 5 21780
+ 21825 21826
* 17 21784
+ 8289 21828
= 21829 1
+ 5 21826
+ 17 21828
= 21832 25
+ 16347 1
* 17 21834
+ 21685 70
= 21835 21836
* 112 8
+ 148 313
= 21838 21839
all 21840
spec 74 5 2656
spec 21841 16340 21842
spec 21837 359 21843
refl 21831
law 21845
subst 21833 21826 21678 21844 21846
+ 1 21828
= 21829 21848
refl 21827
law 21850
subst 21849 21825 5 16733 21851
subst 21830 21831 21679 21847 21852
* 17 219
+ 8289 70
= 21854 21855
spec 21841 51 21842
spec 21856 21780 21857
subst 21824 21827 21679 21853 21858
refl 21821
law 21860
subst 21823 21815 21679 21859 21861
+ 1 21818
= 21819 21863
= 21817 1
* 1 21780
+ 52 21866
* 5 21784
+ 21825 21868
= 21869 1
+ 1 21866
+ 5 21868
= 21872 8
* 5 21834
+ 21684 59
= 21874 21875
spec 74 1 2656
spec 73 16340 21877
spec 21876 359 21878
refl 21871
law 21880
subst 21873 21866 21788 21879 21881
+ 1 21868
= 21869 21883
spec 53 1 2656
refl 21867
law 21886
subst 21884 52 1 21885 21887
subst 21870 21871 21789 21882 21888
* 5 219
+ 21825 59
= 21890 21891
spec 73 51 21877
spec 21892 21780 21893
subst 21865 21867 21789 21889 21894
refl 21816
law 21896
subst 21864 21814 21789 21895 21897
subst 21820 21821 21790 21862 21898
* 21783 1
+ 59 70
= 21900 21901
spec 80 1 2656
spec 79 5 21903
spec 21902 21781 21904
subst 21787 21816 21790 21899 21905
subst 21787 21790 21682 21813 21906
* 13 20256
* 21783 20287
= 21909 21900
= 20287 1
+ 21780 51
+ 21784 51
= 21913 1
+ 51 359
+ 16340 21915
+ 16347 219
+ 51 21834
= 21917 21918
+ 16471 8
+ 16471 1
+ 5 21921
= 21920 21922
all 21923
spec 34 16340 2656
spec 21924 51 21925
spec 21919 359 21926
+ 16340 17042
+ 750 51
+ 16347 21929
= 21930 21834
spec 16232 51 16233
refl 21928
law 21933
subst 21931 17042 21915 21932 21934
+ 21784 1
+ 16347 8842
= 21936 21937
+ 16471 5
+ 21939 1
= 21940 21920
all 21941
spec 23 16340 2656
spec 21942 359 21943
spec 21938 51 21944
subst 21914 21928 21916 21935 21945
subst 21914 21916 21781 21927 21946
s 21780
= 1 21913
+ 21780 0
s 21950
+ 21784 0
s 21952
= 21953 193
add0 21780
law 21955
refl 21951
law 21957
subst 21954 21950 21780 21956 21958
addS 21780 0
law 21960
subst 21914 21951 21948 21959 21961
refl 21912
law 21963
subst 21949 21912 21948 21962 21964
= 20287 193
= 20286 1
* 17029 359
* 21915 750
= 21969 1
+ 359 16340
spec 16232 16340 16233
+ 6162 16340
+ 6233 16347
+ 1 16347
= 21974 21975
refl 21973
law 21977
subst 21976 6162 359 7097 21978
* 21915 1
+ 55 10842
= 21980 21981
spec 8366 127 8367
spec 21982 359 21983
subst 21970 21973 21971 21979 21984
subst 21970 21971 21780 21972 21985
= 20286 16062
= 360 1
= 1 17042
= 17042 1
= 16658 193
refl 6198
law 21992
subst 21991 6197 127 7132 21993
addS 127 0
law 21995
subst 21990 6198 357 21994 21996
refl 6192
law 21998
subst 21989 6192 357 21997 21999
subst 21988 6192 17029 17045 22000
refl 20255
law 22002
subst 21987 357 17029 22001 22003
subst 21967 21968 21780 21986 22004
refl 20256
law 22006
subst 21966 20255 21780 22005 22007
subst 21911 21948 21912 21965 22008
subst 21911 21912 21781 21947 22009
refl 21908
law 22011
subst 21910 20256 21781 22010 22012
= 21650 20292
spec 10065 1 10066
refl 21646
law 22016
subst 22014 8 13 22015 22017
subst 21779 21908 21782 22013 22018
subst 21779 21782 21682 21907 22019
refl 21647
law 22021
subst 21778 21646 21682 22020 22022
subst 21677 21683 21675 21777 22023
subst 21676 21647 21675 22024 22022
+ 21672 21789
+ 17457 127
+ 21685 22027
+ 17 22028
+ 22029 21792
= 22030 1
+ 10398 21671
+ 21668 22032
+ 1 22033
+ 5 22034
+ 1088 22028
+ 21684 22036
+ 5 22037
+ 17 22038
= 22039 1
+ 5 22033
+ 1 22041
+ 17 22037
+ 5 22043
= 22044 8
= 22043 1
+ 5 22032
+ 21668 22047
+ 17 22036
+ 21684 22049
= 22050 21703
+ 17 10381
= 22052 16083
+ 5 113
= 21736 22054
all 22055
spec 34 5 2656
spec 22056 10398 22057
spec 22053 21671 22058
refl 22048
law 22060
subst 22051 22047 21673 22059 22061
+ 17 21703
+ 21684 25
= 22063 22064
spec 22056 21668 22057
spec 22065 22032 22066
subst 22046 22048 21674 22062 22067
refl 22042
law 22069
subst 22045 22041 21674 22068 22070
spec 22056 1 22057
spec 32 22033 22072
subst 22040 22042 21675 22071 22073
+ 21671 21789
+ 5 22075
+ 22028 21792
+ 17 22077
= 22078 25
= 22077 1
+ 10398 21670
+ 21668 22081
+ 1 22082
+ 21669 22083
+ 1088 22027
+ 21684 22085
+ 5 22086
+ 21685 22087
= 22088 1
+ 21669 22082
+ 1 22090
+ 21685 22086
+ 5 22092
= 22093 8
= 22092 1
+ 21669 22081
+ 21668 22096
+ 21685 22085
+ 21684 22098
= 22099 21703
+ 21685 10381
+ 21685 1
+ 1088 22102
= 22101 22103
+ 21721 1
+ 5 22105
= 21724 22106
all 22107
spec 34 21669 2656
spec 22108 10398 22109
spec 22104 21670 22110
refl 22097
law 22112
subst 22100 22096 22032 22111 22113
+ 21685 21703
+ 21684 22102
= 22115 22116
spec 22108 21668 22109
spec 22117 22081 22118
subst 22095 22097 22033 22114 22119
refl 22091
law 22121
subst 22094 22090 22033 22120 22122
+ 21685 8
+ 5 22102
= 22124 22125
spec 22108 1 22109
spec 22126 22082 22127
subst 22089 22091 22034 22123 22128
+ 21670 21789
+ 21669 22130
+ 22027 21792
+ 21685 22132
= 22133 22102
= 22132 1
+ 10398 112
+ 21668 22136
+ 1 22137
+ 486 22138
+ 1088 127
+ 21684 22140
+ 5 22141
+ 17457 22142
= 22143 1
+ 486 22137
+ 1 22145
+ 17457 22141
+ 5 22147
= 22148 8
= 22147 1
+ 486 22136
+ 21668 22151
+ 17457 22140
+ 21684 22153
= 22154 21703
+ 17457 10381
+ 1088 21718
= 22156 22157
+ 12066 8
+ 12066 1
+ 5 22160
= 22159 22161
all 22162
spec 34 486 2656
spec 22163 10398 22164
spec 22158 112 22165
refl 22152
law 22167
subst 22155 22151 22081 22166 22168
+ 17457 21703
+ 21684 21718
= 22170 22171
spec 22163 21668 22164
spec 22172 22136 22173
subst 22150 22152 22082 22169 22174
refl 22146
law 22176
subst 22149 22145 22082 22175 22177
+ 17457 8
+ 5 21718
= 22179 22180
spec 22163 1 22164
spec 22181 22137 22182
subst 22144 22146 22083 22178 22183
+ 112 21789
+ 486 22185
+ 127 21792
+ 17457 22187
= 22188 21718
= 22187 1
+ 112 21788
+ 1 22191
+ 127 21791
+ 5 22193
= 22194 8
= 22193 1
+ 112 10398
+ 21668 22197
+ 127 1088
+ 21684 22199
= 22200 21703
spec 6189 10398 6190
refl 22198
law 22203
subst 22201 22197 22136 22202 22204
+ 127 21703
+ 21684 128
= 22206 22207
+ 359 8
+ 5 2244
= 22209 22210
all 22211
spec 34 112 2656
spec 22212 21668 22213
spec 22208 10398 22214
subst 22196 22198 22137 22205 22215
refl 22192
law 22217
subst 22195 22191 22137 22216 22218
spec 22212 1 22213
spec 17036 21788 22220
subst 22190 22192 22138 22219 22221
refl 22186
law 22223
subst 22189 22185 22138 22222 22224
+ 22027 1
+ 17457 128
= 22226 22227
+ 12066 5
+ 22229 1
= 22230 22159
all 22231
spec 23 486 2656
spec 22232 112 22233
spec 22228 21789 22234
subst 22135 22186 22139 22225 22235
subst 22135 22139 22083 22184 22236
refl 22131
law 22238
subst 22134 22130 22083 22237 22239
+ 22028 1
+ 21685 22226
= 22241 22242
spec 21726 21670 21727
spec 22243 21789 22244
subst 22080 22131 22084 22240 22245
subst 22080 22084 22034 22129 22246
refl 22076
law 22248
subst 22079 22075 22034 22247 22249
+ 22029 1
+ 17 22241
= 22251 22252
spec 21738 21671 21739
spec 22253 21789 22254
subst 22031 22076 22035 22250 22255
subst 22031 22035 21675 22074 22256
+ 21672 20820
+ 22029 21660
= 22259 22251
= 21660 1
* 21781 1
* 21785 5
= 22263 1
* 21780 1
+ 55 22265
* 21784 5
+ 452 22267
= 22268 1
+ 1 22265
+ 5 22267
= 22271 8
= 22267 1
* 16340 1
+ 22274 10842
* 16347 5
+ 22276 15561
= 22277 1
+ 21668 10842
+ 21684 15561
= 22280 21703
refl 22279
law 22282
subst 22281 10842 10398 16065 22283
= 22277 16245
= 22276 1
* 127 10398
* 359 1088
= 22288 1
* 15742 359
* 486 1
* 5 10842
= 22291 22292
spec 85 127 16918
spec 22293 359 22294
* 7936 359
* 8722 750
= 22297 16062
spec 16452 1 16453
refl 22296
law 22300
subst 22298 7936 15742 22299 22301
= 1 22297
spec 16516 1 16517
spec 16931 359 22304
subst 22303 22296 22287 22305 22301
subst 22289 22296 22290 22302 22306
subst 22289 22290 21668 22295 22307
* 127 10842
* 359 15561
= 22310 10842
refl 22309
law 22312
subst 22311 10842 10398 16065 22313
spec 16531 1 16532
subst 22286 22309 22287 22314 22315
subst 22286 22287 21668 22308 22316
refl 22275
law 22318
subst 22285 22274 21668 22317 22319
subst 22278 22279 21788 22284 22320
* 21784 1
+ 16529 16061
= 22322 22323
* 21939 1
* 16471 1
+ 22326 59
= 22325 22327
all 22328
spec 80 16340 2656
spec 22329 359 22330
spec 22324 1 22331
subst 22273 22275 21788 22321 22332
refl 22270
law 22334
subst 22272 22265 21788 22333 22335
+ 1 22267
= 22268 22337
refl 22266
law 22339
subst 22338 55 1 12492 22340
subst 22269 22270 21789 22336 22341
* 21785 1
+ 55 22322
= 22343 22344
spec 8366 21780 8367
spec 22345 1 22346
subst 22264 22266 21789 22342 22347
= 21660 64
subst 22349 20256 21781 22010 21663
subst 22261 22262 21789 22348 22350
refl 22258
law 22352
subst 22260 20820 21789 22351 22353
+ 1 21660
= 21666 22355
= 21657 1
= 21657 6188
= 21656 1
= 21656 70
refl 21653
law 22361
subst 22360 20256 21781 22010 22362
subst 22359 21815 21679 21859 22363
refl 21654
law 22365
subst 22358 21653 21679 22364 22366
subst 22357 21706 21672 21742 22367
+ 21654 20820
refl 22369
law 22370
subst 22356 21654 21672 22368 22371
subst 21667 22258 22026 22354 22372
subst 21667 22026 21675 22257 22373
subst 21667 21675 21647 22025 22374
subst 21659 20820 17 21665 22375
subst 21652 21654 750 21655 22376
mp 21648 21649 22377
intro 22378
mp 21645 2656 22379
intro 22380
gen 22381
mp 21639 2656 22382
intro 22383
dne 22384
mp 21636 2656 22385
intro 22386
gen 22387
mp 707 21631 22388
intro 22389
dne 22390
mp 721 21625 22391
intro 22392
intro 22393
intro 22394
gen 22395
gen 22396
gen 22397
gen 22398
gen 22399
mp 731 21618 22400
intro 22401
* 878 386
+ 112 22403
= 22404 1
* 1 1921
* 1 9940
* 112 112
* 17 22408
* 1 22409
+ 17 9940
+ 5 22411
+ 22410 22412
+ 22407 22413
+ 22406 22414
+ 64 22415
* 5 386
+ 22417 112
* 22418 357
+ 22419 17
= 1 22420
= 22420 1
+ 22410 22411
+ 22407 22423
+ 22406 22424
+ 64 22425
+ 22426 5
* 5 16373
* 5 12715
* 127 127
* 112 22430
* 5 22431
+ 112 12715
+ 22432 22433
+ 22429 22434
+ 22428 22435
+ 2139 22436
+ 22437 17
= 22438 1
+ 22425 5
+ 64 22440
+ 22436 17
+ 2139 22442
= 22443 9939
= 22442 1
+ 22424 5
+ 22406 22446
+ 22435 17
+ 22428 22448
+ 22428 1
= 22449 22450
= 22448 1
+ 22423 5
+ 22407 22453
+ 22434 17
+ 22429 22455
+ 22429 1
= 22456 22457
= 22455 1
+ 22411 5
+ 22410 22460
+ 22433 17
+ 22432 22462
+ 22432 1
= 22463 22464
= 22462 1
+ 5 9940
+ 17 22467
+ 112 25
+ 17 113
= 22469 22470
spec 17037 5 17038
spec 22471 9940 22472
+ 9940 5
+ 17 22474
+ 12715 17
+ 112 22476
= 22477 113
+ 1 12715
= 15075 22479
spec 15 9940 2656
spec 22480 5 22481
refl 22475
law 22483
subst 22478 22474 22467 22482 22484
+ 22433 1
+ 112 15075
= 22486 22487
spec 17054 9940 17055
spec 22488 5 22489
subst 22466 22475 22468 22485 22490
subst 22466 22468 22412 22473 22491
refl 22461
law 22493
subst 22465 22460 22412 22492 22494
+ 22434 1
+ 22432 22486
= 22496 22497
* 359 359
* 127 22499
* 17 22500
+ 22501 5
+ 22502 1
+ 22501 8
= 22503 22504
all 22505
spec 23 22410 2656
spec 22506 22411 22507
spec 22498 5 22508
subst 22459 22461 22413 22495 22509
refl 22454
law 22511
subst 22458 22453 22413 22510 22512
+ 22435 1
+ 22429 22496
= 22514 22515
+ 16352 1
+ 16341 8
= 22517 22518
all 22519
spec 23 22407 2656
spec 22520 22423 22521
spec 22516 5 22522
subst 22452 22454 22414 22513 22523
refl 22447
law 22525
subst 22451 22446 22414 22524 22526
+ 22436 1
+ 22428 22514
= 22528 22529
* 17 1009
+ 22531 5
+ 22532 1
+ 22531 8
= 22533 22534
all 22535
spec 23 22406 2656
spec 22536 22424 22537
spec 22530 5 22538
subst 22445 22447 22415 22527 22539
refl 22441
law 22541
subst 22444 22440 22415 22540 22542
+ 22437 1
+ 2139 22528
= 22544 22545
+ 22474 1
+ 9940 8
= 22547 22548
all 22549
spec 23 64 2656
spec 22550 22425 22551
spec 22546 5 22552
subst 22439 22441 22416 22543 22553
= 22420 42
= 22419 1
+ 22407 17
+ 64 22557
* 22558 6184
+ 22429 112
+ 2139 22560
* 22561 17029
= 22562 1
+ 64 22406
+ 22564 22424
+ 2139 22428
+ 22566 1
+ 2139 22450
= 22567 22568
spec 22550 22406 22551
spec 22569 22424 22570
* 64 6184
* 22557 6184
+ 22572 22573
* 2139 17029
* 22560 17029
+ 22575 22576
= 22577 1
+ 22564 22573
+ 22566 22576
= 22580 22567
= 22576 1
+ 22407 22410
+ 22583 22411
+ 22429 22432
+ 22585 1
+ 22429 22464
= 22586 22587
spec 22520 22410 22521
spec 22588 22411 22589
* 22407 6184
* 17 6184
+ 22591 22592
* 22429 17029
* 112 17029
+ 22594 22595
= 22596 1
+ 22583 22592
+ 22585 22595
= 22599 22586
= 22595 1
+ 8289 9940
+ 8291 12715
= 22603 22479
refl 22602
law 22605
subst 22604 8289 17 8297 22606
spec 8309 112 8315
subst 22601 22602 22411 22607 22608
refl 22598
law 22610
subst 22600 22592 22411 22609 22611
+ 1 22595
= 22596 22613
= 22594 1
* 22407 51
* 22407 112
+ 22616 22617
* 22429 51
* 22429 127
+ 22619 22620
= 22621 1
+ 22407 22617
+ 22429 22620
= 22624 22457
= 22620 1
* 9940 112
* 1 22627
* 12715 127
* 5 22629
= 22630 59
* 12715 1
* 112 7936
= 22632 22633
spec 16402 112 16403
spec 22634 112 22635
refl 22628
law 22637
subst 22631 22627 22409 22636 22638
* 22429 1
* 5 22632
= 22640 22641
spec 85 9940 16918
spec 22642 112 22643
subst 22626 22628 22410 22639 22644
refl 22623
law 22646
subst 22625 22617 22410 22645 22647
+ 1 22620
= 22621 22649
spec 53 22407 2656
refl 22618
law 22652
subst 22650 22616 22407 22651 22653
subst 22622 22623 22583 22648 22654
* 22429 219
+ 22619 22640
= 22656 22657
* 16341 8
* 16341 5
* 16341 1
+ 22660 22661
= 22659 22662
all 22663
spec 74 22407 2656
spec 22664 51 22665
spec 22658 112 22666
subst 22615 22618 22583 22655 22667
refl 22593
law 22669
subst 22614 22591 22583 22668 22670
subst 22597 22598 22584 22612 22671
* 22560 1
+ 22640 313
= 22673 22674
* 16352 1
+ 22661 59
= 22676 22677
all 22678
spec 80 22407 2656
spec 22679 17 22680
spec 22675 6184 22681
subst 22582 22593 22584 22672 22682
subst 22582 22584 22424 22590 22683
refl 22579
law 22685
subst 22581 22573 22424 22684 22686
+ 1 22576
= 22577 22688
= 22575 1
* 64 51
* 64 112
+ 22691 22692
* 2139 51
* 2139 127
+ 22694 22695
= 22696 1
+ 64 22692
+ 2139 22695
= 22699 9939
* 2139 1
* 5 70
= 22701 22702
spec 85 5 16918
spec 22703 112 22704
refl 22698
law 22706
subst 22700 22692 22406 22705 22707
+ 1 22695
= 22696 22709
spec 53 64 2656
refl 22693
law 22712
subst 22710 22691 64 22711 22713
subst 22697 22698 22564 22708 22714
* 2139 219
+ 22694 22701
= 22716 22717
* 9940 8
* 9940 5
* 9940 1
+ 22720 22721
= 22719 22722
all 22723
spec 74 64 2656
spec 22724 51 22725
spec 22718 112 22726
subst 22690 22693 22564 22715 22727
refl 22574
law 22729
subst 22689 22572 22564 22728 22730
subst 22578 22579 22565 22687 22731
* 22561 1
+ 22701 22673
= 22733 22734
* 22474 1
+ 22721 59
= 22736 22737
all 22738
spec 80 64 2656
spec 22739 22557 22740
spec 22735 6184 22741
subst 22563 22574 22565 22732 22742
subst 22563 22565 22426 22571 22743
* 22558 231
* 22561 357
= 22746 22733
refl 22745
law 22748
subst 22747 231 6184 6219 22749
* 1 357
= 22419 22751
= 22418 1
+ 64 22407
+ 22754 17
+ 2139 22429
+ 22756 1
+ 2139 22457
= 22757 22758
spec 22550 22407 22551
spec 22759 17 22760
= 22418 10042
= 22417 1
* 1 22467
* 5 25
+ 2139 59
= 22765 22766
spec 73 5 21877
spec 22767 9940 22768
= 22417 59
= 386 1
= 386 42
spec 16922 17 16923
refl 687
law 22774
subst 22772 279 9940 22773 22775
subst 22771 22474 22467 22482 22776
refl 690
law 22778
subst 22770 687 22467 22777 22779
subst 22763 22764 22754 22769 22780
refl 691
law 22782
subst 22762 690 22754 22781 22783
subst 22753 22755 22558 22761 22784
refl 692
law 22786
subst 22752 691 22558 22785 22787
subst 22556 22745 22559 22750 22788
subst 22556 22559 22426 22744 22789
refl 693
law 22791
subst 22555 692 22426 22790 22792
subst 22422 22427 22416 22554 22793
subst 22421 693 22416 22794 22792
+ 22410 22467
+ 22407 22796
+ 22406 22797
+ 64 22798
+ 17 22799
+ 17 12715
+ 22432 22801
+ 22429 22802
+ 22428 22803
+ 2139 22804
+ 112 22805
= 22806 1
+ 17 22798
+ 64 22808
+ 112 22804
+ 2139 22810
= 22811 9939
= 22810 1
+ 17 22797
+ 22406 22814
+ 112 22803
+ 22428 22816
= 22817 22450
= 22816 1
+ 17 22796
+ 22407 22820
+ 112 22802
+ 22429 22822
= 22823 22457
= 22822 1
+ 22410 22468
+ 112 22801
+ 22432 22827
= 22828 22464
refl 22826
law 22830
subst 22829 22468 22412 22473 22831
+ 112 22464
+ 22432 113
= 22833 22834
spec 17037 22410 17038
spec 22835 22467 22836
subst 22825 22826 22413 22832 22837
refl 22821
law 22839
subst 22824 22820 22413 22838 22840
+ 112 22457
+ 22429 113
= 22842 22843
spec 17037 22407 17038
spec 22844 22796 22845
subst 22819 22821 22414 22841 22846
refl 22815
law 22848
subst 22818 22814 22414 22847 22849
+ 112 22450
+ 22428 113
= 22851 22852
spec 17037 22406 17038
spec 22853 22797 22854
subst 22813 22815 22415 22850 22855
refl 22809
law 22857
subst 22812 22808 22415 22856 22858
+ 112 9939
+ 2139 113
= 22860 22861
spec 17037 64 17038
spec 22862 22798 22863
subst 22807 22809 22416 22859 22864
= 22404 113
= 22403 1
+ 1 1209
+ 51 22868
* 22869 22467
+ 5 1969
+ 51 22871
* 22872 22801
= 22873 1
+ 22406 22583
+ 64 22875
+ 22467 22876
+ 22428 22585
+ 2139 22878
+ 22801 22879
= 22880 1
+ 22410 9940
+ 22407 22882
+ 22406 22883
+ 64 22884
+ 5 22885
+ 22432 12715
+ 22429 22887
+ 22428 22888
+ 2139 22889
+ 17 22890
= 22891 1
+ 5 22884
+ 64 22893
+ 17 22889
+ 2139 22895
= 22896 9939
= 22895 1
+ 5 22883
+ 22406 22899
+ 17 22888
+ 22428 22901
= 22902 22450
= 22901 1
+ 5 22882
+ 22407 22905
+ 17 22887
+ 22429 22907
= 22908 22457
+ 17 22464
+ 22432 25
= 22910 22911
spec 22056 22410 22057
spec 22912 9940 22913
refl 22906
law 22915
subst 22909 22905 22796 22914 22916
+ 17 22457
+ 22429 25
= 22918 22919
spec 22056 22407 22057
spec 22920 22882 22921
subst 22904 22906 22797 22917 22922
refl 22900
law 22924
subst 22903 22899 22797 22923 22925
+ 17 22450
+ 22428 25
= 22927 22928
spec 22056 22406 22057
spec 22929 22883 22930
subst 22898 22900 22798 22926 22931
refl 22894
law 22933
subst 22897 22893 22798 22932 22934
+ 17 9939
+ 2139 25
= 22936 22937
spec 22056 64 22057
spec 22938 22884 22939
subst 22892 22894 22799 22935 22940
+ 9940 22876
+ 5 22942
+ 12715 22879
+ 17 22944
= 22945 25
= 22944 1
+ 9940 22875
+ 64 22948
+ 12715 22878
+ 2139 22950
= 22951 9939
= 22950 1
+ 9940 22583
+ 22406 22954
+ 12715 22585
+ 22428 22956
= 22957 22450
= 22956 1
+ 9940 22410
+ 22407 22960
+ 12715 22432
+ 22429 22962
= 22963 22457
spec 22480 22410 22481
refl 22961
law 22966
subst 22964 22960 22882 22965 22967
+ 12715 22457
+ 22429 15075
= 22969 22970
+ 16340 8
+ 16340 1
+ 5 22973
= 22972 22974
all 22975
spec 34 9940 2656
spec 22976 22407 22977
spec 22971 22410 22978
subst 22959 22961 22883 22968 22979
refl 22955
law 22981
subst 22958 22954 22883 22980 22982
+ 12715 22450
+ 22428 15075
= 22984 22985
spec 22976 22406 22977
spec 22986 22583 22987
subst 22953 22955 22884 22983 22988
refl 22949
law 22990
subst 22952 22948 22884 22989 22991
+ 12715 9939
+ 2139 15075
= 22993 22994
spec 22976 64 22977
spec 22995 22875 22996
subst 22947 22949 22885 22992 22997
refl 22943
law 22999
subst 22946 22942 22885 22998 23000
+ 22801 1
+ 17 15075
= 23002 23003
spec 21738 9940 21739
spec 23004 22876 23005
subst 22881 22943 22886 23001 23006
subst 22881 22886 22799 22941 23007
* 51 22467
* 22868 22467
+ 23009 23010
* 51 22801
* 22871 22801
+ 23012 23013
= 23014 1
+ 22467 23010
+ 22801 23013
= 23017 23002
= 23013 1
+ 22406 22410
+ 22754 23020
+ 22428 22432
+ 22756 23022
= 23023 1
+ 22407 23020
+ 64 23025
+ 22429 23022
+ 2139 23027
= 23028 9939
+ 22429 22450
+ 22428 22457
= 23030 23031
+ 16341 1
+ 5 23033
= 22518 23034
all 23035
spec 34 22407 2656
spec 23036 22406 23037
spec 23032 22410 23038
refl 23026
law 23040
subst 23029 23025 22875 23039 23041
spec 22759 23020 22760
subst 23024 23026 22876 23042 23043
* 1209 22467
+ 22764 23045
* 5 22801
* 1969 22801
+ 23047 23048
= 23049 1
+ 22754 23045
+ 22756 23048
= 23052 22757
= 23048 1
* 1209 5
* 1209 9940
+ 23055 23056
* 1969 17
* 1969 12715
+ 23058 23059
= 23060 1
+ 22406 23056
+ 22428 23059
= 23063 22450
= 23059 1
* 112 9940
* 1 23066
* 127 12715
* 5 23068
= 23069 59
= 23068 1
* 279 112
* 385 127
= 23073 15742
refl 23072
law 23075
subst 23074 279 9940 22773 23076
= 1 23073
* 385 1
* 127 313
= 23079 23080
spec 16932 17 16933
spec 23081 112 23082
subst 23078 23072 23066 23083 23076
subst 23071 23072 22627 23077 23084
subst 23071 22627 22409 22636 23085
refl 23067
law 23087
subst 23070 23066 22409 23086 23088
spec 16917 9940 16919
subst 23065 23067 22410 23089 23090
refl 23062
law 23092
subst 23064 23056 22410 23091 23093
+ 1 23059
= 23060 23095
= 23058 1
* 1 148
* 5 146
= 23099 59
spec 16922 5 16923
refl 23098
law 23102
subst 23100 148 1921 23101 23103
spec 16917 5 16919
subst 23097 23098 22406 23104 23105
refl 23057
law 23107
subst 23096 23055 22406 23106 23108
subst 23061 23062 23020 23094 23109
* 1969 25
+ 23058 16915
= 23111 23112
* 11965 8
* 11965 5
* 11965 1
+ 23115 23116
= 23114 23117
all 23118
spec 74 1209 2656
spec 23119 5 23120
spec 23113 9940 23121
subst 23054 23057 23020 23110 23122
refl 23051
law 23124
subst 23053 23045 23020 23123 23125
+ 1 23048
= 23049 23127
refl 23046
law 23129
subst 23128 22764 22754 22769 23130
subst 23050 23051 23021 23126 23131
* 22871 1
+ 59 16915
= 23133 23134
spec 79 1209 21903
spec 23135 22467 23136
subst 23019 23046 23021 23132 23137
subst 23019 23021 22876 23044 23138
refl 23016
law 23140
subst 23018 23010 22876 23139 23141
+ 1 23013
= 23014 23143
= 23012 1
* 51 9940
+ 452 23146
* 51 12715
+ 6261 23148
= 23149 1
+ 5 23146
+ 17 23148
= 23152 25
spec 56 9940 2656
refl 23151
law 23155
subst 23153 23146 9940 23154 23156
+ 1 23148
= 23149 23158
refl 23147
law 23160
subst 23159 452 5 12679 23161
subst 23150 23151 22467 23157 23162
* 51 25
+ 6261 55
= 23164 23165
* 51 8
+ 452 55
= 23167 23168
all 23169
spec 74 51 2656
spec 23170 5 23171
spec 23166 9940 23172
subst 23145 23147 22467 23163 23173
refl 23011
law 23175
subst 23144 23009 22467 23174 23176
subst 23015 23016 22877 23142 23177
* 22872 1
+ 55 23133
= 23179 23180
spec 8366 22868 8367
spec 23181 22467 23182
subst 22874 23011 22877 23178 23183
subst 22874 22877 22799 23008 23184
* 22869 687
* 22872 386
= 23187 23179
refl 23186
law 23189
subst 23188 687 22467 22777 23190
* 1 386
= 22403 23192
= 878 1
+ 22868 51
+ 22871 51
= 23196 1
+ 51 1209
+ 1 23198
+ 5 219
+ 51 8
= 23200 23201
spec 34 1 2656
spec 33 51 23203
spec 23202 1209 23204
+ 1209 51
+ 1 23206
+ 1969 51
+ 5 23208
= 23209 8
+ 1 1969
= 11960 23211
spec 15 1209 2656
spec 23212 51 23213
refl 23207
law 23215
subst 23210 23206 23198 23214 23216
+ 22871 1
+ 5 11960
= 23218 23219
spec 22 1209 21774
spec 23220 51 23221
subst 23197 23207 23199 23217 23222
subst 23197 23199 22869 23205 23223
s 22868
= 1 23196
+ 22868 0
s 23227
+ 22871 0
s 23229
= 23230 193
add0 22868
law 23232
refl 23228
law 23234
subst 23231 23227 22868 23233 23235
addS 22868 0
law 23237
subst 23197 23228 23225 23236 23238
refl 23195
law 23240
subst 23226 23195 23225 23239 23241
= 878 193
= 365 1
* 6184 1
* 17029 5
= 23246 1
+ 55 313
+ 452 395
= 23249 1
+ 1 313
+ 5 395
= 23252 8
refl 23251
law 23254
subst 23253 313 1209 16924 23255
+ 1 395
= 23249 23257
refl 23248
law 23259
subst 23258 55 1 12492 23260
subst 23250 23251 22868 23256 23261
* 17029 1
+ 55 7936
= 23263 23264
spec 8366 112 8367
spec 23265 1 23266
subst 23247 23248 22868 23262 23267
= 365 64
refl 236
law 23270
subst 23269 231 6184 6219 23271
subst 23244 23245 22868 23268 23272
refl 686
law 23274
subst 23243 236 22868 23273 23275
subst 23194 23225 23195 23242 23276
subst 23194 23195 22869 23224 23277
refl 688
law 23279
subst 23193 686 22869 23278 23280
subst 22867 23186 22870 23191 23281
subst 22867 22870 22799 23185 23282
refl 689
law 23284
subst 22866 688 22799 23283 23285
subst 22405 22800 22416 22865 23286
subst 22405 22416 693 22795 23287
gen 23288
gen 23289
gen 23290
gen 23291
mp 698 22402 23292
intro 23293
imp 253 21220
all 23295
imp 23296 89
all 23297
imp 23298 89
imp 204 23299
all 23300
spec 23300 1 2656
mp 92 23302 12442
intro 23303
imp 235 21220
all 23305
imp 23306 89
all 23307
imp 23308 89
imp 336 23309
imp 23300 23310
all 23311
imp 5873 676
all 23313
imp 23314 89
all 23315
imp 23316 89
imp 97 23317
ind 23300
* 6 112
s 23320
* 23321 1
* 472 0
s 23323
= 23322 23324
imp 23325 89
all 23326
imp 23327 89
imp 5873 23328
all 23329
spec 23315 0 2656
mp 23330 23331 5897
intro 23332
intro 23333
mp 23318 23319 23334
spec 20779 5 20780
mp 102 23336 20782
mp 336 23337 2656
mp 204 2656 23338
= 7 357
imp 23340 89
all 23341
imp 23342 89
* 20287 17
s 23344
= 21230 23345
imp 23346 89
all 23347
imp 23348 89
imp 23343 23349
all 23350
imp 23351 89
all 23352
imp 23353 89
* 630 5
= 23355 21417
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
all 23360
* 752 5
= 23362 21428
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 278 23369
imp 6253 23370
imp 20285 23371
imp 2230 23372
imp 8109 20331
imp 223 23374
all 23375
* 897 5
s 21453
= 23377 23378
imp 23379 89
all 23380
imp 23381 89
imp 23382 89
all 23383
imp 23384 89
imp 336 23385
imp 9082 23386
imp 23376 23387
imp 1451 23388
all 23389
= 59 902
imp 23391 89
all 23392
imp 23393 89
imp 614 23394
imp 223 23395
all 23396
* 930 5
* 19591 1
s 23399
= 23398 23400
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 336 23407
imp 625 23408
imp 23397 23409
imp 2664 23410
all 23411
all 23412
spec 646 112 2656
spec 23413 17 23414
spec 23390 17 23415
spec 23373 5 23416
mp 610 23417 2656
mp 621 23418 2656
mp 9734 23419 9762
mp 952 23420 2656
= 7 360
imp 23422 89
all 23423
imp 23424 89
* 21558 17
s 23426
= 21586 23427
imp 23428 89
all 23429
imp 23430 89
imp 23425 23431
all 23432
imp 23433 89
all 23434
imp 23435 89
= 7 1001
imp 23437 89
all 23438
imp 23439 89
* 20530 1
* 20561 17
s 23442
= 23441 23443
imp 23444 89
all 23445
imp 23446 89
imp 23440 23447
all 23448
imp 23449 89
all 23450
imp 23451 89
* 127 23427
+ 23453 17
* 21558 23454
s 23455
= 21586 23456
imp 23457 89
all 23458
imp 23459 89
imp 23425 23460
all 23461
* 17 21417
+ 23463 1
spec 23450 23464 2656
* 930 1
= 23466 5
imp 23467 89
all 23468
imp 23469 89
s 21660
* 21279 23471
* 112 23471
+ 23473 5
* 20287 23474
s 23475
= 1 23456
* 21558 1
s 23478
* 127 23479
+ 23480 1
* 21558 23481
s 23482
* 21560 23479
= 23483 23484
* 20561 1
s 23486
* 5 23487
+ 23488 1
* 20561 23489
s 23490
* 20561 5
s 23492
* 23493 23487
= 23491 23494
all 23495
spec 657 20287 2656
spec 23496 112 23497
spec 23485 5 23498
refl 23476
law 23500
subst 23477 23476 23472 23499 23501
imp 5931 89
* 21560 23427
= 21586 23504
imp 23505 89
all 23506
imp 23507 89
* 20561 359
s 23509
= 23466 23510
imp 23511 89
all 23512
imp 23513 89
* 23510 5
= 23466 23515
imp 23516 89
all 23517
imp 23518 89
imp 23514 23519
= 21510 17
imp 23521 89
all 23522
imp 23523 89
= 21510 69
imp 23525 89
all 23526
imp 23527 89
imp 23524 23528
all 23529
* 193 750
s 23531
spec 540 23532 2656
spec 23530 21279 23533
spec 23520 23471 23534
= 23441 23510
imp 23536 89
all 23537
imp 23538 89
imp 7478 23539
spec 23540 1 2656
spec 210 1 2656
spec 209 127 23542
spec 216 127 3561
mp 23425 23544 2656
mp 2296 23543 23545
mp 23503 23546 2656
mp 394 23541 23547
mp 21590 23535 23548
mp 23508 2656 23549
intro 23550
* 20561 112
s 23552
* 23510 23553
= 23441 23554
imp 23555 89
all 23556
imp 23557 89
subst 1748 1 127 2656 5608
* 1001 902
s 23560
* 23561 1
= 23562 5
imp 23563 89
all 23564
imp 23565 89
* 23471 21279
= 1 23504
* 21560 1
* 1 21560
= 23569 23570
spec 66 21279 2656
spec 23571 23471 23572
refl 23472
law 23574
subst 23568 23472 23567 23573 23575
* 19561 1
= 23577 23427
imp 23578 89
all 23579
imp 23580 89
= 23562 23553
imp 23582 89
all 23583
imp 23584 89
* 23553 5
= 23562 23586
imp 23587 89
all 23588
imp 23589 89
imp 23585 23590
* 7274 935
s 23592
* 23593 1
= 23594 17
imp 23595 89
all 23596
imp 23597 89
= 23594 69
imp 23599 89
all 23600
imp 23601 89
imp 23598 23602
all 23603
spec 540 19532 2656
spec 23604 23471 23605
spec 23591 21279 23606
* 19532 17
= 23608 23471
spec 23579 17 2656
mp 23609 23610 2656
intro 23611
mp 23581 23607 23612
subst 23566 23567 23472 23576 23613
subst 23558 127 1 23559 23614
mp 23508 2656 23615
intro 23616
mp 23503 23551 23617
intro 23618
dne 23619
subst 23470 23472 23476 23502 23620
intro 23621
gen 23622
mp 23462 23465 23623
intro 23624
mp 23452 2656 23625
intro 23626
gen 23627
mp 23358 2656 23628
intro 23629
dne 23630
mp 23436 2656 23631
intro 23632
gen 23633
mp 23361 23421 23634
intro 23635
dne 23636
mp 23354 2656 23637
intro 23638
gen 23639
mp 23298 23339 23640
intro 23641
dne 23642
intro 23643
intro 23644
gen 23645
mp 23312 23335 23646
mp 23301 23304 23647
intro 23648
intro 23649
gen 23650
gen 23651
mp 685 23294 23652
intro 23653
s 148
* 17 23655
+ 23656 5
* 112 23657
s 23658
= 23659 1
* 17 17
* 5 23661
* 1 23662
+ 12463 2139
+ 23663 23664
+ 51 23665
s 279
* 23667 23655
= 1 23668
= 23668 1
+ 51 2139
+ 51 12463
* 23671 23672
+ 51 9940
+ 51 1921
* 23674 23675
= 23676 1
+ 23663 2139
+ 23672 23678
* 5 22409
+ 23680 9940
+ 23675 23681
= 23682 1
+ 12463 23678
+ 51 23684
+ 1921 23681
+ 51 23686
= 23687 219
+ 23680 1
+ 1921 23689
+ 1921 1
+ 23680 23691
= 23690 23692
+ 16373 8
+ 5 16445
= 23694 23695
all 23696
spec 34 12463 2656
spec 23697 23663 23698
spec 23693 2139 23699
refl 23685
law 23701
subst 23688 23684 23665 23700 23702
+ 23675 1
+ 51 23691
= 23704 23705
+ 8362 1
= 23707 23201
all 23708
spec 23 51 2656
spec 23709 12463 23710
spec 23706 23678 23711
subst 23683 23685 23666 23703 23712
* 51 23672
* 2139 23672
+ 23714 23715
* 51 23675
* 9940 23675
+ 23717 23718
= 23719 1
+ 23672 23715
+ 23675 23718
= 23722 23704
= 23718 1
+ 2139 23663
spec 9943 23663 9944
* 2139 12463
+ 22694 23727
* 9940 51
* 9940 1921
+ 23729 23730
= 23731 1
+ 2139 23727
+ 9940 23730
= 23734 9941
= 23730 1
* 1 23661
* 5 23737
* 5 22408
* 17 23739
= 23740 1
* 64 23661
spec 22703 23661 22704
* 59 23661
* 69 22408
* 1 22408
= 23745 23746
spec 66 5 2656
spec 12554 1 23748
refl 23744
law 23750
subst 23747 59 64 23749 23751
= 1 23745
* 148 1
* 112 59
= 23754 23755
all 23756
spec 86 5 2656
spec 23757 1 23758
spec 84 23661 23759
subst 23753 23744 23738 23760 23751
subst 23741 23744 23742 23752 23761
subst 23741 23742 23663 23743 23762
* 17 12463
* 5 23764
* 112 1921
* 17 23766
= 23767 70
= 23766 1
* 12463 17
* 1921 1
* 5 313
= 23771 23772
spec 85 17 16918
spec 23773 17 23774
* 70 17
* 148 112
= 23777 1209
refl 23776
law 23779
subst 23778 70 12463 12556 23780
= 1 23777
spec 16402 1 16403
spec 23756 17 23783
subst 23782 23776 23764 23784 23780
subst 23769 23776 23770 23781 23785
subst 23769 23770 23737 23775 23786
refl 23765
law 23788
subst 23768 23764 23737 23787 23789
* 17 313
= 22721 23791
spec 23757 17 23758
spec 23792 12463 23793
subst 23736 23765 23738 23790 23794
subst 23736 23738 23663 23763 23795
refl 23733
law 23797
subst 23735 23727 23663 23796 23798
+ 1 23730
= 23731 23800
spec 53 2139 2656
refl 23728
law 23803
subst 23801 22694 2139 23802 23804
subst 23732 23733 23725 23799 23805
* 9940 219
+ 23729 22721
= 23807 23808
* 12715 8
* 12715 5
+ 23811 22632
= 23810 23812
all 23813
spec 74 2139 2656
spec 23814 51 23815
spec 23809 12463 23816
subst 23724 23728 23725 23806 23817
subst 23724 23725 23678 23726 23818
refl 23721
law 23820
subst 23723 23715 23678 23819 23821
+ 1 23718
= 23719 23823
= 23717 1
* 51 51
* 51 12463
+ 23826 23827
* 51 1921
+ 23826 23829
= 23830 1
+ 51 23827
+ 51 23829
= 23833 219
spec 56 12463 2656
refl 23832
law 23836
subst 23834 23827 12463 23835 23837
+ 1 23829
= 23830 23839
spec 56 51 2656
refl 23828
law 23842
subst 23840 23826 51 23841 23843
subst 23831 23832 23672 23838 23844
* 51 219
+ 23826 55
= 23846 23847
spec 23170 51 23171
spec 23848 12463 23849
subst 23825 23828 23672 23845 23850
refl 23716
law 23852
subst 23824 23714 23672 23851 23853
subst 23720 23721 23679 23822 23854
* 23674 1
+ 55 22721
= 23856 23857
spec 8366 2139 8367
spec 23858 23672 23859
subst 23677 23716 23679 23855 23860
subst 23677 23679 23666 23713 23861
* 23671 648
* 23674 23655
= 23864 23856
= 23655 1
+ 12463 51
+ 1 1921
= 23691 23868
spec 15 12463 2656
spec 23869 51 23870
s 12463
+ 1921 51
= 1 23873
= 23873 1
+ 12463 0
s 23876
+ 1921 0
s 23878
= 23879 193
add0 12463
law 23881
refl 23877
law 23883
subst 23880 23876 12463 23882 23884
addS 12463 0
law 23886
subst 23875 23877 23872 23885 23887
refl 23867
law 23889
subst 23874 23867 23872 23888 23890
= 23655 193
refl 648
law 23893
subst 23892 70 12463 12556 23894
subst 23866 23872 23867 23891 23895
subst 23866 23867 23672 23871 23896
refl 23863
law 23898
subst 23865 648 23672 23897 23899
* 1 23655
= 23668 23901
= 23667 1
+ 2139 51
spec 9943 51 9944
s 2139
+ 9940 51
= 1 23907
= 23907 1
+ 2139 0
s 23910
+ 9940 0
s 23912
= 23913 193
add0 2139
law 23915
refl 23911
law 23917
subst 23914 23910 2139 23916 23918
addS 2139 0
law 23920
subst 23909 23911 23906 23919 23921
refl 23904
law 23923
subst 23908 23904 23906 23922 23924
= 23667 193
refl 653
law 23927
subst 23926 69 2139 9934 23928
subst 23903 23906 23904 23925 23929
subst 23903 23904 23671 23905 23930
refl 654
law 23932
subst 23902 653 23671 23931 23933
subst 23670 23863 23673 23900 23934
subst 23670 23673 23666 23862 23935
subst 23669 654 23666 23936 23933
+ 23665 51
+ 1921 9940
+ 23680 23939
+ 23940 51
= 23941 1
+ 51 23664
+ 23663 23943
+ 23680 219
+ 51 23689
= 23945 23946
* 17 22431
+ 23948 8
+ 23948 1
+ 5 23950
= 23949 23951
all 23952
spec 34 23663 2656
spec 23953 51 23954
spec 23947 23664 23955
+ 23664 51
+ 23663 23957
+ 23939 51
+ 23680 23959
= 23960 23689
= 23959 1
+ 12463 23671
+ 1921 219
= 23964 23705
spec 23697 51 23698
spec 23965 2139 23966
+ 12463 23904
+ 1921 23907
= 23969 23691
refl 23968
law 23971
subst 23970 23904 23671 23905 23972
+ 23939 1
+ 1921 9941
= 23974 23975
+ 16373 5
+ 23977 1
= 23978 23694
all 23979
spec 23 12463 2656
spec 23980 2139 23981
spec 23976 51 23982
subst 23962 23968 23963 23973 23983
subst 23962 23963 23943 23967 23984
refl 23958
law 23986
subst 23961 23957 23943 23985 23987
+ 23940 1
+ 23680 23974
= 23989 23990
+ 23948 5
+ 23992 1
= 23993 23949
all 23994
spec 23 23663 2656
spec 23995 23664 23996
spec 23991 51 23997
subst 23942 23958 23944 23988 23998
subst 23942 23944 23666 23956 23999
s 23665
= 1 23941
+ 23665 0
s 24003
+ 23940 0
s 24005
= 24006 193
add0 23665
law 24008
refl 24004
law 24010
subst 24007 24003 23665 24009 24011
addS 23665 0
law 24013
subst 23942 24004 24001 24012 24014
refl 23938
law 24016
subst 24002 23938 24001 24015 24017
= 23659 193
= 23658 1
* 1 2139
+ 24021 5
+ 1 24022
* 17 24023
* 5 9940
+ 24025 17
+ 5 24026
* 112 24027
= 24028 1
* 17 24022
+ 70 24030
* 112 24026
+ 148 24032
= 24033 1
+ 12463 24030
+ 1921 24032
= 24036 23691
= 24032 1
* 17 24021
+ 24039 69
* 112 24025
+ 24041 279
= 24042 1
+ 23663 69
+ 23680 279
= 24045 23689
refl 24044
law 24047
subst 24046 69 2139 9934 24048
= 24042 10053
= 24041 1
* 17 2139
* 1 24052
* 5 23066
= 24054 59
= 23066 1
* 2139 17
spec 23792 17 23793
* 69 17
= 23072 1209
refl 24059
law 24061
subst 24060 69 2139 9934 24062
= 1 23072
* 279 1
* 112 70
= 24065 24066
spec 16402 5 16403
spec 24067 17 24068
subst 24064 24059 24052 24069 24062
subst 24056 24059 24057 24063 24070
subst 24056 24057 23662 24058 24071
refl 24053
law 24073
subst 24055 24052 23662 24072 24074
* 12463 2139
spec 23773 2139 23774
* 70 2139
* 148 9940
= 24079 22407
refl 24078
law 24081
subst 24080 70 12463 12556 24082
= 1 24079
spec 23756 2139 23783
subst 24084 24078 24039 24085 24082
subst 24051 24078 24076 24083 24086
subst 24051 24076 24053 24077 24087
subst 24051 24053 23663 24075 24088
refl 24040
law 24090
subst 24050 24039 23663 24089 24091
subst 24043 24044 23678 24049 24092
+ 24025 1
* 112 24094
+ 24041 313
= 24095 24096
spec 8313 24021 8314
spec 24097 5 24098
subst 24038 24040 23678 24093 24099
refl 24035
law 24101
subst 24037 24030 23678 24100 24102
+ 1 24032
= 24033 24104
refl 24031
law 24106
subst 24105 70 12463 12556 24107
subst 24034 24035 23684 24103 24108
spec 8313 1 8314
spec 21840 24022 24110
subst 24029 24031 23684 24109 24111
subst 24029 23684 23665 23700 24112
= 23658 313
= 23657 1
+ 24022 1
+ 24026 5
= 24117 1
+ 24021 13
+ 24025 8
+ 5 24094
= 24120 24121
* 17 12715
+ 24123 8
+ 24123 1
+ 5 24125
= 24124 24126
all 24127
spec 34 24021 2656
spec 24128 1 24129
spec 24122 5 24130
+ 24021 8
+ 24025 18
= 24133 24094
refl 24132
law 24135
subst 24134 8 13 22015 24136
+ 24026 1
+ 24025 25
= 24138 24139
+ 24123 5
+ 24141 1
= 24142 24124
all 24143
spec 23 24021 2656
spec 24144 5 24145
spec 24140 1 24146
subst 24118 24132 24119 24137 24147
subst 24118 24119 24023 24131 24148
= 23657 13
= 23656 1
* 5 23672
* 17 23675
= 24153 1
+ 5 24021
spec 10065 24021 10066
* 5 12463
+ 21825 24157
* 17 1921
+ 8289 24159
= 24160 1
+ 5 24157
+ 17 24159
= 24163 25
= 24159 1
* 64 17
spec 22703 17 22704
* 59 17
* 69 112
= 24169 1209
refl 24168
law 24171
subst 24170 59 64 23749 24172
= 1 24169
spec 84 17 23759
subst 24174 24168 24157 24175 24172
subst 24165 24168 24166 24173 24176
subst 24165 24166 24021 24167 24177
refl 24162
law 24179
subst 24164 24157 24021 24178 24180
+ 1 24159
= 24160 24182
refl 24158
law 24184
subst 24183 21825 5 16733 24185
subst 24161 24162 24155 24181 24186
spec 21856 12463 21857
subst 24154 24158 24155 24187 24188
subst 24154 24155 24022 24156 24189
= 23656 70
refl 649
law 24192
subst 24191 648 23672 23897 24193
subst 24151 24152 24022 24190 24194
refl 650
law 24196
subst 24150 649 24022 24195 24197
subst 24115 24116 24023 24149 24198
refl 651
law 24200
subst 24114 650 24023 24199 24201
subst 24020 24024 23665 24113 24202
refl 652
law 24204
subst 24019 651 23665 24203 24205
subst 23660 24001 23938 24018 24206
subst 23660 23938 23666 24000 24207
subst 23660 23666 654 23937 24208
gen 24209
gen 24210
gen 24211
mp 658 23654 24212
intro 24213
* 18920 5
* 19532 1
s 24216
= 24215 24217
imp 24218 89
all 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
= 58 359
imp 24225 89
all 24226
spec 20284 193 2656
spec 229 1 2656
mp 229 24228 24229
imp 848 186
imp 7935 24231
spec 5886 17 5887
spec 24232 112 24233
+ 193 5
= 24235 17
spec 251 5 2656
+ 6 17
= 24238 1
+ 51 13
+ 168 5
= 1 24241
= 24241 1
+ 10038 5
= 24244 1
+ 51 18
= 24246 219
refl 23201
law 24248
subst 24247 8 13 22015 24249
+ 10038 1
+ 51 25
= 24251 24252
spec 23709 5 23710
spec 24253 1 24254
subst 24245 23201 24240 24250 24255
= 24241 13
refl 7
law 24258
subst 24257 6 8362 10087 24259
subst 24243 23707 24240 24256 24260
subst 24242 7 24240 24261 24259
+ 219 5
spec 23709 1 23710
spec 23708 5 24264
= 24238 42
refl 24235
law 24267
subst 24266 193 219 12499 24268
subst 24239 24263 24240 24265 24269
subst 24239 24240 7 24262 24270
subst 24239 7 17 2656 24271
mp 24236 24237 24272
intro 24273
mp 253 24234 24274
mp 8998 24275 2656
mp 278 24230 24276
* 20421 5
s 23577
= 24278 24279
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
* 18920 1
* 18919 18919
* 18919 24288
s 24289
= 24287 24290
imp 24291 89
all 24292
= 219 18919
imp 24294 89
all 24295
imp 24296 89
spec 598 626 2656
= 219 365
imp 24299 89
all 24300
imp 24301 89
imp 223 24302
imp 21366 24303
spec 528 168 2656
spec 24304 359 24305
mp 11783 24306 21396
mp 1451 24307 2656
mp 24297 24298 24308
* 360 902
s 24310
* 24311 5
s 23562
= 24312 24313
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
* 357 17
* 357 20420
* 24321 24322
+ 24323 5
* 20421 24324
= 24325 24279
imp 24326 89
all 24327
imp 24328 89
* 231 18919
* 9320 24330
+ 24331 1
spec 24318 24332 2656
* 18920 24332
* 19532 24331
s 24335
= 24334 24336
spec 24327 24331 2656
= 24325 1
* 18920 24331
+ 24340 24287
* 20421 24323
+ 24342 24278
= 24343 1
+ 24340 24290
* 20420 20420
* 20420 24346
s 24347
+ 24342 24348
= 24349 1
* 751 24331
s 24351
+ 24340 24352
* 19470 24323
s 24354
+ 24342 24355
= 24356 1
+ 18920 751
* 24358 24331
s 24359
+ 20421 19470
* 24361 24323
s 24362
* 1 24323
s 24364
= 24363 24365
= 1 19561
= 19561 1
+ 231 168
* 24369 750
s 24370
+ 357 231
* 24372 757
s 24373
= 24374 1
+ 18919 751
s 24376
= 1 24361
+ 20421 1
+ 20420 1
s 24380
= 24379 24381
spec 11 18919 2656
spec 24382 751 24383
refl 24358
law 24385
subst 24378 24358 24377 24384 24386
= 24374 193
* 24372 1
+ 368 236
= 24389 24390
+ 360 5
* 24392 1
+ 21001 59
= 24393 24394
all 24395
spec 80 231 2656
spec 24396 168 24397
spec 24391 750 24398
refl 24371
law 24400
subst 24388 24370 24376 24399 24401
subst 24375 24377 24358 24387 24402
s 16812
= 19561 24404
+ 231 17
s 24406
= 1 24372
addS 231 17
law 24409
refl 24369
law 24411
subst 24408 24369 24407 24410 24412
= 360 193
+ 357 112
= 1 24415
refl 24406
law 24417
subst 24416 24406 127 2656 24418
refl 357
law 24420
subst 24414 127 24406 24419 24421
subst 21988 24407 24369 24413 24422
refl 19532
law 24424
subst 24405 357 24369 24423 24425
subst 24368 24371 24358 24403 24426
subst 24367 19532 24358 24427 24425
refl 24360
law 24429
subst 24366 24358 19532 24428 24430
+ 24340 24351
s 24432
+ 24342 24354
s 24434
= 24435 193
= 1 24362
* 24361 1
* 20421 1
* 19470 1
+ 24439 24440
= 24438 24441
+ 24311 5
* 24443 1
* 24311 1
+ 24445 59
= 24444 24446
all 24447
spec 80 18920 2656
spec 24448 751 24449
spec 24442 24331 24450
refl 24359
law 24452
subst 24437 24359 24432 24451 24453
refl 24433
law 24455
subst 24436 24432 24359 24454 24456
addS 24340 24351
law 24458
subst 24357 24433 24360 24457 24459
subst 24357 24360 24336 24431 24460
+ 24342 193
= 24349 24462
= 1 24354
= 24354 1
* 168 9320
* 750 24330
* 24466 24467
* 757 24322
* 1 24469
= 24470 24347
* 231 24321
= 1 24472
= 24472 1
* 168 5
* 231 24475
* 231 17
* 357 24477
= 24478 368
refl 24476
law 24480
subst 24479 24475 750 2656 24481
+ 24025 1921
+ 2139 24483
+ 5 24484
= 1 24478
= 24478 1
+ 5 2139
* 6184 24488
* 17029 22411
= 24490 1
+ 24488 24483
+ 22411 1
+ 17 9941
= 24493 24494
spec 21738 2139 21739
spec 24495 24483 24496
* 51 24488
* 112 24488
+ 24498 24499
* 51 22411
* 127 22411
+ 24501 24502
= 24503 1
+ 24488 24499
+ 22411 24502
= 24506 24493
= 24502 1
+ 1921 24025
= 16445 16374
spec 15 1921 2656
spec 24510 24025 24511
* 112 2139
+ 148 24513
* 127 9940
+ 146 24515
= 24516 1
+ 1921 24513
+ 16373 24515
= 24519 16445
= 24515 1
* 5 279
* 17 385
= 24523 70
refl 24522
law 24525
subst 24524 279 9940 22773 24526
* 1921 17
* 16373 1
* 17 7936
= 24529 24530
spec 23757 112 23758
spec 24531 17 24532
* 148 17
* 146 112
= 24535 1209
refl 24534
law 24537
subst 24536 148 1921 23101 24538
= 1 24535
* 146 1
* 127 70
= 24541 24542
spec 16932 5 16933
spec 24543 17 24544
subst 24540 24534 24513 24545 24538
subst 24521 24534 24528 24539 24546
subst 24521 24528 24522 24533 24547
subst 24521 24522 24025 24527 24548
refl 24518
law 24550
subst 24520 24513 24025 24549 24551
+ 1 24515
= 24516 24553
refl 24514
law 24555
subst 24554 148 1921 23101 24556
subst 24517 24518 24509 24552 24557
* 127 25
+ 146 7936
= 24559 24560
* 359 8
+ 8722 10842
= 24562 24563
all 24564
spec 74 112 2656
spec 24565 5 24566
spec 24561 2139 24567
subst 24508 24514 24509 24558 24568
subst 24508 24509 24483 24512 24569
refl 24505
law 24571
subst 24507 24499 24483 24570 24572
+ 1 24502
= 24503 24574
= 24501 1
* 51 2139
+ 452 24577
+ 6261 23146
= 24579 1
+ 5 24577
+ 17 23146
= 24582 25
spec 56 2139 2656
refl 24581
law 24585
subst 24583 24577 2139 24584 24586
+ 1 23146
= 24579 24588
refl 24578
law 24590
subst 24589 452 5 12679 24591
subst 24580 24581 24488 24587 24592
spec 23166 2139 23172
subst 24576 24578 24488 24593 24594
refl 24500
law 24596
subst 24575 24498 24488 24595 24597
subst 24504 24505 24492 24573 24598
spec 23265 24488 23266
subst 24491 24500 24492 24599 24600
subst 24491 24492 24485 24497 24601
* 6184 24475
* 17029 24477
= 24604 23263
= 24477 1
* 10038 5
* 6184 17
= 24608 1
+ 452 69
+ 6261 279
= 24611 1
+ 5 69
+ 17 279
= 24614 25
refl 24613
law 24616
subst 24615 69 2139 9934 24617
= 24611 10053
refl 24610
law 24620
subst 24619 452 5 12679 24621
subst 24612 24613 24488 24618 24622
= 23245 23248
spec 8366 17 8367
spec 24624 5 24625
subst 24609 24610 24488 24623 24626
= 24477 12463
refl 24475
law 24629
subst 24628 168 10038 17019 24630
subst 24606 24607 24488 24627 24631
refl 24603
law 24633
subst 24605 24475 24488 24632 24634
* 1 24477
= 24478 24636
subst 24637 231 6184 6219 24481
subst 24487 24603 24489 24635 24638
subst 24487 24489 24485 24602 24639
subst 24486 24476 24485 24640 24481
+ 5 1921
* 10038 24642
+ 17 16373
* 6184 24644
= 24645 1
+ 2139 24025
+ 24642 24647
+ 9940 24123
+ 24644 24649
= 24650 1
+ 1921 24647
+ 5 24652
+ 16373 24649
+ 17 24654
= 24655 25
= 24654 1
+ 2139 24509
+ 16373 24123
+ 9940 24659
= 24660 9941
refl 24658
law 24662
subst 24661 24509 24483 24512 24663
+ 16373 9941
+ 9940 16445
= 24665 24666
+ 1009 8
+ 5 16446
= 24668 24669
all 24670
spec 34 1921 2656
spec 24671 2139 24672
spec 24667 24025 24673
subst 24657 24658 24484 24664 24674
refl 24653
law 24676
subst 24656 24652 24484 24675 24677
+ 24644 1
+ 17 16445
= 24679 24680
spec 21738 1921 21739
spec 24681 24647 24682
subst 24651 24653 24485 24678 24683
* 51 24642
* 17 24642
+ 24685 24686
* 51 24644
* 112 24644
+ 24688 24689
= 24690 1
+ 24642 24686
+ 24644 24689
= 24693 24679
= 24689 1
+ 69 24159
* 112 16373
+ 279 24697
= 24698 1
+ 2139 24159
+ 9940 24697
= 24701 9941
= 24697 1
* 2139 112
spec 23792 112 23793
* 279 127
= 24706 15742
refl 24169
law 24708
subst 24707 69 2139 9934 24709
= 1 24706
spec 24067 112 24068
subst 24711 24169 24159 24712 24709
subst 24703 24169 24704 24710 24713
subst 24703 24704 24025 24705 24714
refl 24700
law 24716
subst 24702 24159 24025 24715 24717
+ 1 24697
= 24698 24719
refl 24696
law 24721
subst 24720 69 2139 9934 24722
subst 24699 24700 24647 24718 24723
* 112 25
+ 279 313
= 24725 24726
spec 8313 5 8314
spec 24727 1921 24728
subst 24695 24696 24647 24724 24729
refl 24692
law 24731
subst 24694 24686 24647 24730 24732
+ 1 24689
= 24690 24734
= 24688 1
+ 452 23829
* 51 16373
+ 6261 24738
= 24739 1
+ 5 23829
+ 17 24738
= 24742 25
spec 56 1921 2656
refl 24741
law 24745
subst 24743 23829 1921 24744 24746
+ 1 24738
= 24739 24748
refl 24737
law 24750
subst 24749 452 5 12679 24751
subst 24740 24741 24642 24747 24752
spec 23166 1921 23172
subst 24736 24737 24642 24753 24754
refl 24687
law 24756
subst 24735 24685 24642 24755 24757
subst 24691 24692 24648 24733 24758
spec 24624 24642 24625
subst 24646 24687 24648 24759 24760
subst 24646 24648 24485 24684 24761
* 10038 9320
* 6184 24321
= 24764 23245
= 24321 1
* 6184 5
* 17029 17
= 24768 1
+ 452 148
+ 6261 146
= 24771 1
+ 5 148
+ 17 146
= 24774 25
refl 24773
law 24776
subst 24775 148 1921 23101 24777
+ 1 146
= 24771 24779
refl 24770
law 24781
subst 24780 452 5 12679 24782
subst 24772 24773 24642 24778 24783
spec 23265 5 23266
subst 24769 24770 24642 24784 24785
= 24321 12463
refl 9320
law 24788
subst 24787 231 6184 6219 24789
subst 24766 24767 24642 24786 24790
refl 24763
law 24792
subst 24765 9320 24642 24791 24793
* 1 24321
= 24472 24795
refl 24466
law 24797
subst 24796 168 10038 17019 24798
subst 24474 24763 24643 24794 24799
subst 24474 24643 24485 24762 24800
subst 24474 24485 24476 24641 24801
subst 24474 24476 18919 24482 24802
subst 24473 24466 18919 24803 24798
* 20420 1
= 24805 24347
= 1 24469
= 24469 1
* 750 231
* 24809 18919
* 757 357
* 24811 20420
* 1 20420
= 24812 24813
= 16256 16812
spec 66 750 2656
spec 24815 231 24816
refl 24810
law 24818
subst 24814 24809 18919 24817 24819
= 1 24812
* 24811 1
* 757 368
= 24822 24823
* 2711 1
* 902 59
= 24825 24826
all 24827
spec 86 750 2656
spec 24828 231 24829
spec 24824 18919 24830
subst 24821 24810 24467 24831 24819
subst 24808 24810 24288 24820 24832
refl 24467
law 24834
subst 24807 24467 24288 24833 24835
refl 24289
law 24837
subst 24806 24288 24467 24836 24838
subst 24471 18919 24466 24804 24839
* 24321 1
* 19470 24841
* 24472 16256
= 24842 24843
* 19516 59
* 902 1
* 365 24846
= 24845 24847
all 24848
* 17569 59
* 1182 70
= 24850 24851
all 24852
all 24853
spec 605 168 2656
spec 24854 750 24855
spec 24849 9320 24856
spec 24844 24330 24857
subst 24465 24468 24289 24840 24858
refl 24351
law 24860
subst 24464 24351 24289 24859 24861
refl 24345
law 24863
subst 24463 24289 24351 24862 24864
subst 24350 24353 24336 24461 24865
+ 24342 1
= 24343 24867
refl 24341
law 24869
subst 24868 24287 24290 2656 24870
subst 24344 24345 24336 24866 24871
+ 24323 1
* 20421 24873
+ 24342 24439
= 24874 24875
* 24311 8
+ 24312 24445
= 24877 24878
all 24879
spec 74 18920 2656
spec 24880 24331 24881
spec 24876 1 24882
subst 24339 24341 24336 24872 24883
mp 24337 24338 24884
intro 24885
mp 24329 24333 24886
intro 24887
mp 24320 2656 24888
intro 24889
gen 24890
mp 24293 24309 24891
intro 24892
dne 24893
mp 24286 2656 24894
intro 24895
gen 24896
mp 24227 24277 24897
intro 24898
dne 24899
mp 24224 2656 24900
intro 24901
gen 24902
mp 335 2656 24903
intro 24904
dne 24905
intro 24906
intro 24907
intro 24908
intro 24909
gen 24910
gen 24911
gen 24912
gen 24913
mp 647 24214 24914
intro 24915
* 385 69
= 24917 1
* 112 83
* 112 69
* 127 24920
= 24921 1
* 112 22702
* 146 148
= 1 24924
spec 24543 70 24544
refl 601
law 24927
subst 24925 601 24923 24926 24928
= 24921 7936
= 24920 1
* 17 148
= 1 24932
= 24932 1
= 24932 70
refl 22702
law 24936
subst 24935 70 12463 12556 24937
subst 24934 24157 24021 24178 24938
subst 24933 22702 24021 24939 24937
* 17 64
= 24513 1
* 1 69
= 24522 59
refl 24943
law 24945
subst 24944 69 2139 9934 24946
* 12463 5
spec 23773 5 23774
* 70 5
= 24534 12463
refl 24950
law 24952
subst 24951 70 12463 12556 24953
= 1 24534
spec 23756 5 23783
subst 24955 24950 24941 24956 24953
subst 24942 24950 24948 24954 24957
subst 24942 24948 24943 24949 24958
subst 24942 24943 24021 24947 24959
= 24920 313
refl 83
law 24962
subst 24961 59 64 23749 24963
subst 24931 24941 24021 24960 24964
subst 24931 24021 22702 24940 24965
refl 24919
law 24967
subst 24930 83 22702 24966 24968
subst 24922 24923 601 24929 24969
spec 23081 59 23082
subst 24918 24919 601 24970 24971
gen 24972
gen 24973
gen 24974
gen 24975
mp 606 24916 24976
intro 24977
spec 224 1 2656
mp 223 24979 2656
* 168 1
* 17 23661
s 24982
= 24981 24983
imp 24984 89
all 24985
imp 24986 89
s 59
* 6 24988
= 24989 593
spec 24985 24988 2656
s 64
* 193 24992
* 1 1
* 1 24994
s 24995
= 24993 24996
* 6 5
s 24998
* 11649 24999
= 25000 1
+ 24994 24995
+ 24994 25002
+ 24994 25003
+ 1 25004
+ 1 25005
+ 1 25006
+ 51 25007
+ 51 25008
* 193 193
* 193 25010
s 25011
* 6 6
* 6 25013
s 25014
= 1 25015
= 25015 1
+ 25008 51
+ 591 592
+ 591 25019
+ 591 25020
+ 5 25021
+ 5 25022
+ 5 25023
+ 51 25024
+ 25025 51
= 25026 1
+ 25007 51
+ 51 25028
+ 25024 51
+ 51 25030
= 25031 219
= 25030 1
+ 51 25006
+ 1 25034
spec 23202 25006 23204
+ 25006 51
+ 1 25037
+ 25023 51
+ 5 25039
= 25040 8
= 25039 1
+ 51 25005
+ 1 25043
spec 23202 25005 23204
+ 25005 51
+ 1 25046
+ 25022 51
+ 5 25048
= 25049 8
= 25048 1
+ 51 25004
+ 1 25052
spec 23202 25004 23204
+ 25004 51
+ 1 25055
+ 25021 51
+ 5 25057
= 25058 8
= 25057 1
+ 51 25003
+ 24994 25061
+ 591 219
+ 591 1
+ 51 25064
= 25063 25065
+ 23661 8
+ 23661 1
+ 5 25068
= 25067 25069
all 25070
spec 34 24994 2656
spec 25071 51 25072
spec 25066 25003 25073
+ 25003 51
+ 24994 25075
+ 25020 51
+ 591 25077
= 25078 25064
= 25077 1
+ 51 25002
+ 24994 25081
spec 25066 25002 25073
+ 25002 51
+ 24994 25084
+ 25019 51
+ 591 25086
= 25087 25064
= 25086 1
+ 51 24995
+ 24994 25090
spec 25066 24995 25073
+ 24995 51
+ 24994 25093
+ 592 51
+ 591 25095
= 25096 25064
+ 592 1
+ 1 592
= 25098 25099
spec 15 24995 2656
spec 25100 51 25101
refl 25094
law 25103
subst 25097 25093 25090 25102 25104
+ 25019 1
+ 591 25098
= 25106 25107
+ 23661 5
+ 25109 1
= 25110 25067
all 25111
spec 23 24994 2656
spec 25112 24995 25113
spec 25108 51 25114
subst 25089 25094 25091 25105 25115
subst 25089 25091 25081 25092 25116
refl 25085
law 25118
subst 25088 25084 25081 25117 25119
+ 25020 1
+ 591 25106
= 25121 25122
spec 25112 25002 25113
spec 25123 51 25124
subst 25080 25085 25082 25120 25125
subst 25080 25082 25061 25083 25126
refl 25076
law 25128
subst 25079 25075 25061 25127 25129
+ 25021 1
+ 591 25121
= 25131 25132
spec 25112 25003 25113
spec 25133 51 25134
subst 25060 25076 25062 25130 25135
subst 25060 25062 25052 25074 25136
refl 25056
law 25138
subst 25059 25055 25052 25137 25139
+ 25022 1
+ 5 25131
= 25141 25142
spec 22 25004 21774
spec 25143 51 25144
subst 25051 25056 25053 25140 25145
subst 25051 25053 25043 25054 25146
refl 25047
law 25148
subst 25050 25046 25043 25147 25149
+ 25023 1
+ 5 25141
= 25151 25152
spec 22 25005 21774
spec 25153 51 25154
subst 25042 25047 25044 25150 25155
subst 25042 25044 25034 25045 25156
refl 25038
law 25158
subst 25041 25037 25034 25157 25159
+ 25024 1
+ 5 25151
= 25161 25162
spec 22 25006 21774
spec 25163 51 25164
subst 25033 25038 25035 25160 25165
subst 25033 25035 25008 25036 25166
refl 25029
law 25168
subst 25032 25028 25008 25167 25169
+ 25025 1
+ 51 25161
= 25171 25172
spec 23709 25007 23710
spec 25173 51 25174
subst 25027 25029 25009 25170 25175
s 25008
= 1 25026
+ 25008 0
s 25179
+ 25025 0
s 25181
= 25182 193
add0 25008
law 25184
refl 25180
law 25186
subst 25183 25179 25008 25185 25187
addS 25008 0
law 25189
subst 25027 25180 25177 25188 25190
refl 25018
law 25192
subst 25178 25018 25177 25191 25193
= 25015 193
= 25014 1
+ 1 24994
+ 1 25197
+ 51 25198
* 219 25199
+ 5 591
+ 5 25201
+ 51 25202
* 8362 25203
= 25204 1
+ 1 25003
+ 25199 25206
+ 5 25020
+ 25203 25208
= 25209 1
+ 25198 25206
+ 51 25211
+ 25202 25208
+ 51 25213
= 25214 219
= 25213 1
+ 25197 25206
+ 1 25217
+ 25201 25208
+ 5 25219
= 25220 8
= 25219 1
+ 24994 25206
+ 1 25223
+ 591 25208
+ 5 25225
= 25226 8
+ 591 8
+ 5 25064
= 25228 25229
spec 25071 1 25072
spec 25230 25003 25231
refl 25224
law 25233
subst 25227 25223 25005 25232 25234
+ 25201 1
= 25236 25229
spec 22 24994 21774
spec 25237 25206 25238
subst 25222 25224 25006 25235 25239
refl 25218
law 25241
subst 25221 25217 25006 25240 25242
+ 25202 1
+ 5 25236
= 25244 25245
spec 22 25197 21774
spec 25246 25206 25247
subst 25216 25218 25007 25243 25248
refl 25212
law 25250
subst 25215 25211 25007 25249 25251
+ 25203 1
+ 51 25244
= 25253 25254
spec 23709 25198 23710
spec 25255 25206 25256
subst 25210 25212 25008 25252 25257
* 51 25199
* 1 25199
+ 25259 25260
* 51 25203
* 5 25203
+ 25262 25263
= 25264 1
+ 25199 25260
+ 25203 25263
= 25267 25253
= 25263 1
* 1 25198
+ 52 25270
* 5 25202
+ 21825 25272
= 25273 1
+ 1 25270
+ 5 25272
= 25276 8
= 25272 1
* 1 25197
+ 24994 25279
* 5 25201
+ 591 25281
= 25282 25064
* 5 8
+ 591 59
= 25284 25285
spec 73 1 21877
spec 25286 24994 25287
refl 25280
law 25289
subst 25283 25279 25002 25288 25290
spec 25286 25197 25287
subst 25278 25280 25003 25291 25292
refl 25275
law 25294
subst 25277 25270 25003 25293 25295
+ 1 25272
= 25273 25297
refl 25271
law 25299
subst 25298 52 1 21885 25300
subst 25274 25275 25206 25296 25301
spec 21892 25198 21893
subst 25269 25271 25206 25302 25303
refl 25266
law 25305
subst 25268 25260 25206 25304 25306
+ 1 25263
= 25264 25308
= 25262 1
* 51 25198
+ 23826 25311
* 51 25202
+ 23826 25313
= 25314 1
+ 51 25311
+ 51 25313
= 25317 219
= 25313 1
* 51 25197
+ 55 25320
* 51 25201
+ 452 25322
= 25323 1
+ 1 25320
+ 5 25322
= 25326 8
= 25322 1
* 51 24994
+ 55 25329
* 51 591
+ 452 25331
= 25332 1
+ 1 25329
+ 5 25331
= 25335 8
spec 56 24994 2656
refl 25334
law 25338
subst 25336 25329 24994 25337 25339
+ 1 25331
= 25332 25341
refl 25330
law 25343
subst 25342 55 1 12492 25344
subst 25333 25334 25197 25340 25345
spec 23170 1 23171
spec 23169 24994 25347
subst 25328 25330 25197 25346 25348
refl 25325
law 25350
subst 25327 25320 25197 25349 25351
+ 1 25322
= 25323 25353
refl 25321
law 25355
subst 25354 55 1 12492 25356
subst 25324 25325 25198 25352 25357
spec 23169 25197 25347
subst 25319 25321 25198 25358 25359
refl 25316
law 25361
subst 25318 25311 25198 25360 25362
+ 1 25313
= 25314 25364
refl 25312
law 25366
subst 25365 23826 51 23841 25367
subst 25315 25316 25199 25363 25368
spec 23848 25198 23849
subst 25310 25312 25199 25369 25370
refl 25261
law 25372
subst 25309 25259 25199 25371 25373
subst 25265 25266 25207 25307 25374
spec 8366 1 8367
spec 8365 25199 25376
subst 25205 25261 25207 25375 25377
subst 25205 25207 25008 25258 25378
* 219 25010
* 8362 25013
= 25381 8363
= 25013 1
* 219 219
* 8362 8362
= 25385 1
+ 219 25197
spec 23708 25197 24264
* 1 219
+ 23846 25389
* 51 8362
* 5 8362
+ 25391 25392
= 25393 1
+ 219 25389
+ 8362 25392
= 25396 23707
= 25392 1
+ 52 24994
+ 21825 591
+ 1 591
= 25400 25401
refl 25399
law 25403
subst 25402 52 1 21885 25404
spec 21892 1 21893
subst 25398 25399 25197 25405 25406
refl 25395
law 25408
subst 25397 25389 25197 25407 25409
+ 1 25392
= 25393 25411
= 25391 1
+ 23826 452
= 25414 1
+ 51 55
+ 51 452
= 25417 219
refl 25416
law 25419
subst 25418 55 1 12492 25420
+ 1 452
= 25414 25422
refl 23847
law 25424
subst 25423 23826 51 23841 25425
subst 25415 25416 219 25421 25426
spec 23848 1 23849
subst 25413 23847 219 25427 25428
refl 25390
law 25430
subst 25412 23846 219 25429 25431
subst 25394 25395 25387 25410 25432
spec 8365 219 25376
subst 25386 25390 25387 25433 25434
subst 25386 25387 25199 25388 25435
* 219 193
* 8362 6
= 25438 8363
refl 25437
law 25440
subst 25439 193 219 12499 25441
* 1 6
= 25013 25443
refl 25010
law 25445
subst 25444 193 219 12499 25446
subst 25383 25437 25384 25442 25447
subst 25383 25384 25199 25436 25448
refl 25380
law 25450
subst 25382 25010 25199 25449 25451
* 1 25013
= 25014 25453
refl 25011
law 25455
subst 25454 193 219 12499 25456
subst 25196 25380 25200 25452 25457
subst 25196 25200 25008 25379 25458
refl 25012
law 25460
subst 25195 25011 25008 25459 25461
subst 25017 25177 25018 25194 25462
subst 25017 25018 25009 25176 25463
subst 25016 25012 25009 25464 25461
+ 51 219
+ 51 25197
* 25466 25467
+ 51 8362
+ 51 25201
* 25469 25470
= 25471 1
+ 1 25206
+ 51 25473
+ 25467 25474
+ 5 25208
+ 51 25476
+ 25470 25477
= 25478 1
+ 25197 25474
+ 51 25480
+ 25201 25477
+ 51 25482
= 25483 219
= 25482 1
+ 24994 25474
+ 1 25486
+ 591 25477
+ 5 25488
= 25489 8
= 25488 1
+ 24994 25473
+ 51 25492
+ 591 25476
+ 51 25494
= 25495 219
= 25494 1
spec 25230 25206 25231
subst 25497 25224 25006 25235 25498
refl 25493
law 25500
subst 25496 25492 25006 25499 25501
spec 25066 25473 25073
subst 25491 25493 25034 25502 25503
refl 25487
law 25505
subst 25490 25486 25034 25504 25506
spec 25237 25474 25238
subst 25485 25487 25035 25507 25508
subst 25485 25035 25008 25036 25509
refl 25481
law 25511
subst 25484 25480 25008 25510 25512
+ 25470 1
+ 51 25236
= 25514 25515
spec 23709 25197 23710
spec 25516 25474 25517
subst 25479 25481 25009 25513 25518
* 51 25467
* 219 25467
+ 25520 25521
* 51 25470
* 8362 25470
+ 25523 25524
= 25525 1
+ 25467 25521
+ 25470 25524
= 25528 25514
= 25524 1
+ 1 25002
+ 25467 25531
+ 5 25019
+ 25470 25533
= 25534 1
+ 25197 25531
+ 51 25536
+ 25201 25533
+ 51 25538
= 25539 219
= 25538 1
+ 24994 25531
+ 1 25542
+ 591 25533
+ 5 25544
= 25545 8
spec 25230 25002 25231
refl 25543
law 25548
subst 25546 25542 25206 25547 25549
spec 25237 25531 25238
subst 25541 25543 25473 25550 25551
refl 25537
law 25553
subst 25540 25536 25473 25552 25554
spec 25516 25531 25517
subst 25535 25537 25474 25555 25556
* 1 25467
+ 25520 25558
* 5 25470
+ 25523 25560
= 25561 1
+ 25467 25558
+ 25470 25560
= 25564 25514
= 25560 1
+ 52 25279
+ 21825 25281
= 25568 1
+ 1 25279
+ 5 25281
= 25571 8
refl 25570
law 25573
subst 25572 25279 25002 25288 25574
+ 1 25281
= 25568 25576
refl 25567
law 25578
subst 25577 52 1 21885 25579
subst 25569 25570 25531 25575 25580
spec 21892 25197 21893
subst 25566 25567 25531 25581 25582
refl 25563
law 25584
subst 25565 25558 25531 25583 25585
+ 1 25560
= 25561 25587
= 25523 1
+ 23826 25320
+ 23826 25322
= 25591 1
+ 51 25320
+ 51 25322
= 25594 219
refl 25593
law 25596
subst 25595 25320 25197 25349 25597
= 25591 25353
refl 25590
law 25600
subst 25599 23826 51 23841 25601
subst 25592 25593 25467 25598 25602
spec 23848 25197 23849
subst 25589 25590 25467 25603 25604
refl 25559
law 25606
subst 25588 25520 25467 25605 25607
subst 25562 25563 25532 25586 25608
spec 8365 25467 25376
subst 25530 25559 25532 25609 25610
subst 25530 25532 25474 25557 25611
refl 25527
law 25613
subst 25529 25521 25474 25612 25614
+ 1 25524
= 25525 25616
refl 25522
law 25618
subst 25617 25520 25467 25605 25619
subst 25526 25527 25475 25615 25620
* 25469 1
+ 55 8363
= 25622 25623
spec 8366 219 8367
spec 25624 25467 25625
subst 25472 25522 25475 25621 25626
subst 25472 25475 25009 25519 25627
* 193 1
s 25629
* 25466 25630
* 25469 24999
= 25632 25622
= 24999 1
+ 25197 51
+ 25201 51
= 25636 1
+ 51 24994
+ 1 25638
spec 23202 24994 23204
+ 24994 51
+ 1 25641
+ 591 51
+ 5 25643
= 25644 8
= 25064 25401
spec 15 24994 2656
spec 25646 51 25647
refl 25642
law 25649
subst 25645 25641 25638 25648 25650
spec 25237 51 25238
subst 25637 25642 25639 25651 25652
subst 25637 25639 25467 25640 25653
s 25197
= 1 25636
+ 25197 0
s 25657
+ 25201 0
s 25659
= 25660 193
add0 25197
law 25662
refl 25658
law 25664
subst 25661 25657 25197 25663 25665
addS 25197 0
law 25667
subst 25637 25658 25655 25666 25668
refl 25635
law 25670
subst 25656 25635 25655 25669 25671
= 24999 193
= 24998 1
* 219 1
* 8362 5
= 25676 1
+ 55 24994
+ 452 591
= 25679 25401
refl 25678
law 25681
subst 25680 55 1 12492 25682
spec 8365 1 25376
subst 25677 25678 25197 25683 25684
= 24998 64
refl 25629
law 25687
subst 25686 193 219 12499 25688
subst 25674 25675 25197 25685 25689
refl 25630
law 25691
subst 25673 25629 25197 25690 25692
subst 25634 25655 25635 25672 25693
subst 25634 25635 25467 25654 25694
refl 25631
law 25696
subst 25633 25630 25467 25695 25697
* 1 24999
= 25000 25699
s 193
= 11649 1
+ 219 51
+ 8362 51
= 25704 1
+ 51 11415
+ 51 10064
= 25707 219
refl 25706
law 25709
subst 25708 11415 219 12475 25710
spec 23708 51 24264
subst 25705 25706 25466 25711 25712
s 219
= 1 25704
+ 219 0
s 25716
+ 8362 0
s 25718
= 25719 193
add0 219
law 25721
refl 25717
law 25723
subst 25720 25716 219 25722 25724
addS 219 0
law 25726
subst 25705 25717 25714 25725 25727
refl 25703
law 25729
subst 25715 25703 25714 25728 25730
= 11649 193
refl 25701
law 25733
subst 25732 193 219 12499 25734
subst 25702 25714 25703 25731 25735
subst 25702 25703 25466 25713 25736
* 25701 25630
refl 25738
law 25739
subst 25700 25701 25466 25737 25740
subst 25001 25631 25468 25698 25741
subst 25001 25468 25009 25628 25742
subst 25001 25009 25012 25465 25743
subst 24997 193 5 11498 25744
mp 24990 24991 25745
intro 25746
mp 24987 2656 25747
intro 25748
gen 25749
mp 196 24980 25750
intro 25751
dne 25752
intro 25753
gen 25754
mp 599 24978 25755
intro 25756
imp 579 89
all 25758
= 20800 17
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
imp 829 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
* 193 5
spec 248 25770 2656
spec 25769 17 25771
imp 837 89
all 25773
imp 25774 89
spec 25773 1 2656
imp 20807 837
* 627 1
+ 25778 5
= 25779 750
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
imp 18652 25784
imp 25785 89
imp 25786 18661
all 25787
= 572 757
imp 25789 89
all 25790
imp 25791 89
imp 25792 89
imp 476 25793
imp 25794 89
= 757 478
imp 25796 89
all 25797
imp 25798 89
imp 25799 89
imp 476 25800
imp 25801 89
imp 25795 25802
all 25803
all 25804
spec 583 112 2656
spec 25805 17 25806
spec 25788 5 25807
spec 25777 1 25808
mp 579 25809 2656
mp 485 25776 25810
intro 25811
mp 25775 2656 25812
intro 25813
gen 25814
mp 25759 25772 25815
intro 25816
dne 25817
gen 25818
gen 25819
gen 25820
mp 590 25757 25821
intro 25822
mp 578 2656 20946
intro 25824
dne 25825
mp 476 2656 25826
mp 576 2656 2656
intro 25828
intro 25829
mp 578 2656 25830
intro 25831
dne 25832
spec 706 1 2656
= 1 20959
subst 25835 572 127 2656 20967
subst 8909 572 478 20968 25836
mp 479 25834 25837
intro 25838
mp 708 2656 25839
intro 25840
gen 25841
mp 575 25833 25842
intro 25843
dne 25844
mp 482 25827 25845
intro 25846
intro 25847
gen 25848
gen 25849
gen 25850
gen 25851
mp 584 25823 25852
intro 25853
imp 2095 556
imp 223 25855
all 25856
imp 25857 560
imp 25858 89
imp 25859 89
imp 223 25860
imp 25861 89
imp 25862 89
all 25863
imp 25864 89
imp 568 25865
all 25866
imp 2138 556
imp 223 25868
all 25869
imp 25870 200
imp 25871 89
imp 25872 89
imp 223 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
ind 568
= 59 168
imp 25880 89
all 25881
imp 25882 89
imp 2138 25883
imp 223 25884
all 25885
imp 102 89
imp 25886 25887
imp 25888 89
imp 25889 89
imp 229 25890
imp 25891 89
spec 25876 193 2656
mp 229 2656 24229
spec 9630 0 10346
mp 223 25895 2656
mp 2138 25896 2656
mp 2134 11625 25897
intro 25898
dne 25899
intro 25900
intro 25901
gen 25902
mp 25886 2656 25903
mp 102 25904 20782
intro 25905
mp 25889 25894 25906
intro 25907
mp 25892 25893 25908
intro 25909
mp 25878 25879 25910
imp 11789 556
imp 223 25912
all 25913
imp 25914 11525
imp 25915 89
imp 25916 89
imp 223 25917
imp 25918 89
imp 25919 89
all 25920
imp 25921 89
* 5 168
= 219 25923
imp 25924 89
all 25925
imp 25926 89
* 17 231
= 59 25928
imp 25929 89
all 25930
imp 25931 89
imp 2095 25932
imp 223 25933
all 25934
= 113 25923
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
imp 25935 25940
imp 25941 89
imp 25942 89
imp 25927 25943
imp 25944 89
spec 25920 25443 2656
spec 527 6 15785
mp 223 25947 2656
mp 2091 25948 11823
mp 25927 2656 25949
= 1 168
imp 25951 89
= 70 112
imp 25953 89
all 25954
imp 25955 89
= 70 148
imp 25957 89
all 25958
imp 25959 89
imp 25956 25960
spec 540 1 2656
spec 539 5 25962
spec 25961 168 25963
imp 614 662
imp 223 25965
spec 25966 1 2656
mp 223 25967 2656
spec 216 17 3561
spec 209 168 23542
mp 2095 25970 2656
mp 25952 25971 2656
mp 235 25969 25972
mp 552 25968 25973
mp 556 25964 25974
mp 25932 2656 25975
intro 25976
= 64 25923
spec 25930 5 2656
= 12463 25928
subst 1748 1 168 2656 5608
* 1 231
= 236 25982
spec 66 168 2656
spec 25983 5 25984
subst 25980 168 1 25981 25985
mp 25978 25979 25986
intro 25987
mp 25932 2656 25988
intro 25989
mp 25952 25977 25990
intro 25991
dne 25992
intro 25993
intro 25994
gen 25995
mp 25935 2656 25996
= 8 25923
imp 25998 89
all 25999
imp 26000 89
spec 8855 1 8856
spec 9461 25443 26002
mp 121 26003 2656
spec 547 1 2656
spec 546 6 26005
mp 2091 26006 11823
mp 26001 26004 26007
mp 25939 25997 26008
intro 26009
mp 25942 25950 26010
intro 26011
mp 25945 25946 26012
intro 26013
intro 26014
mp 121 2656 2656
intro 26016
intro 26017
mp 561 2656 26018
intro 26019
dne 26020
mp 121 26015 26021
intro 26022
mp 559 2656 2656
intro 26024
intro 26025
mp 561 2656 26026
intro 26027
dne 26028
mp 559 26023 26029
intro 26030
mp 562 2656 2656
intro 26032
intro 26033
mp 564 2656 26034
intro 26035
dne 26036
mp 562 26031 26037
intro 26038
mp 564 2656 20118
intro 26040
dne 26041
mp 223 26039 26042
intro 26043
mp 565 26044 2656
mp 25922 2656 26045
intro 26046
gen 26047
mp 567 2656 26048
intro 26049
dne 26050
intro 26051
gen 26052
mp 25867 25911 26053
gen 26054
mp 570 25854 26055
intro 26056
+ 8289 1
= 26058 69
imp 26059 89
all 26060
imp 26061 89
= 25 8289
imp 26063 89
all 26064
imp 26065 89
= 113 8291
imp 26067 89
all 26068
imp 26069 89
= 8773 5
imp 26071 89
all 26072
imp 26073 89
imp 26074 121
imp 26070 26075
spec 9462 21825 9463
spec 26076 59 26077
= 5 21825
imp 402 121
spec 110 5 2656
spec 26080 21825 26081
= 1 8289
refl 21825
law 26084
subst 26083 21825 5 16733 26085
mp 26079 26082 26086
mp 26066 26078 26087
= 8773 148
imp 26089 89
all 26090
imp 26091 89
imp 223 26092
imp 9734 26093
all 9740
= 2244 112
imp 26096 89
all 26097
imp 26098 89
= 8086 148
imp 26100 89
all 26101
imp 26102 89
imp 108 26103
imp 26099 26104
all 26105
all 26106
spec 157 5 2656
spec 26107 5 26108
spec 26095 51 26109
spec 26094 1 26110
mp 20149 26111 20151
mp 223 26112 2656
mp 26062 26088 26113
intro 26114
gen 26115
gen 26116
mp 548 26057 26117
intro 26118
= 7936 279
imp 26120 89
all 26121
imp 26122 89
* 112 64
= 26124 69
spec 26121 64 2656
* 127 2139
= 26127 1
* 313 5
* 395 17
= 26130 12463
refl 26129
law 26132
subst 26131 313 17 2656 26133
= 1 26130
spec 16401 5 16934
subst 26135 26129 26124 26136 26133
subst 26128 26129 69 26134 26137
mp 26125 26126 26138
intro 26139
mp 26123 2656 26140
intro 26141
gen 26142
mp 532 2656 26143
intro 26144
dne 26145
intro 26146
gen 26147
gen 26148
gen 26149
mp 541 26119 26150
intro 26151
+ 23826 1
= 26153 69
imp 26154 89
all 26155
imp 26156 89
= 219 23826
imp 26158 89
all 26159
imp 26160 89
= 26153 5
imp 26162 89
all 26163
imp 26164 89
imp 26165 223
imp 26161 26166
spec 9631 23826 9632
spec 26167 59 26168
= 51 23826
= 51 1
imp 26171 223
spec 110 51 2656
spec 26172 23826 26173
= 1 23826
refl 23826
law 26176
subst 26175 23826 51 23841 26177
mp 26170 26174 26178
mp 26161 26169 26179
= 26153 148
imp 26181 89
all 26182
imp 26183 89
imp 223 26184
imp 274 26185
= 6873 395
imp 26187 89
all 26188
imp 26189 89
imp 108 26190
imp 610 26191
all 26192
spec 21391 5 21392
spec 26193 51 26194
spec 26186 1 26195
mp 301 26196 2656
mp 223 26197 2656
mp 26157 26180 26198
intro 26199
intro 26200
gen 26201
gen 26202
mp 529 26152 26203
intro 26204
= 51 459
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
imp 457 26210
imp 26211 89
= 51 478
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
imp 476 26217
imp 26218 89
s 1969
+ 26220 1
= 26221 491
imp 26222 89
all 26223
imp 26224 89
+ 496 1969
= 51 26226
imp 26227 89
all 26228
imp 26229 89
imp 26230 89
imp 26225 26231
imp 26232 89
imp 26219 26233
imp 470 26234
all 26235
all 26236
imp 26212 89
imp 26237 26238
imp 26239 89
imp 26240 89
imp 26212 26241
imp 26242 89
imp 26243 89
all 26244
imp 26245 89
spec 518 51 2656
s 23826
= 451 26248
imp 26249 89
all 26250
imp 26251 89
* 1 26248
+ 26253 51
= 51 26254
imp 26255 89
all 26256
imp 26257 89
imp 26258 89
imp 26252 26259
imp 26260 89
* 168 51
s 26262
= 7 26263
imp 26264 89
all 26265
imp 26266 89
* 1 26263
+ 26268 5
= 51 26269
imp 26270 89
all 26271
imp 26272 89
imp 26273 89
imp 26267 26274
imp 26275 89
s 1921
+ 26277 1
* 489 51
s 26279
= 26278 26280
imp 26281 89
all 26282
imp 26283 89
* 1 26280
+ 26285 1921
= 51 26286
imp 26287 89
all 26288
imp 26289 89
imp 26290 89
imp 26284 26291
imp 26292 89
imp 26276 26293
imp 470 26294
all 26295
all 26296
imp 26261 89
imp 26297 26298
imp 26299 89
imp 26300 89
imp 26261 26301
imp 26302 89
spec 26244 51 2656
+ 450 0
= 26305 26248
spec 26250 0 2656
= 26305 1
= 1 26248
= 26248 1
= 26248 193
refl 26248
law 26312
subst 26311 23826 51 23841 26313
subst 26310 450 8285 8334 26314
subst 26309 26248 8285 26315 26313
+ 8285 0
add0 8285
law 26318
= 26305 7095
refl 26305
law 26321
subst 26320 450 8285 8334 26322
subst 26308 26317 8285 26319 26323
subst 26308 8285 26248 26316 26324
mp 26306 26307 26325
intro 26326
mp 26252 2656 26327
* 0 26248
+ 26329 51
= 51 26330
spec 26256 0 2656
= 1 26330
= 26330 1
= 26330 11415
= 26329 1
* 0 8285
spec 49 8285 2656
= 26329 48
refl 26329
law 26340
subst 26339 26248 8285 26315 26341
subst 26336 26337 0 26338 26342
refl 26330
law 26344
subst 26335 26329 0 26343 26345
subst 26334 11413 51 11414 26346
subst 26333 26330 51 26347 26345
mp 26331 26332 26348
intro 26349
mp 26258 26328 26350
intro 26351
mp 26261 2656 26352
mp 26297 2656 20213
mp 26261 26354 26352
intro 26355
mp 26300 26353 26356
intro 26357
mp 26303 26304 26358
intro 26359
mp 26246 26247 26360
intro 26361
gen 26362
mp 521 26205 26363
intro 26364
imp 325 89
all 26366
imp 269 5931
= 337 359
imp 26369 89
all 26370
imp 26371 89
imp 26372 89
imp 336 26373
imp 26374 89
imp 301 26375
imp 26376 89
imp 26368 26377
imp 26378 89
imp 26379 89
all 26380
imp 26381 89
spec 352 17 2656
spec 26382 5 26383
spec 282 1 2656
imp 1328 5931
= 7949 359
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 278 26391
imp 26392 89
imp 610 26393
imp 26394 89
imp 26386 26395
imp 26396 89
imp 26397 281
imp 1518 26398
= 8086 750
imp 26400 89
imp 7478 26401
imp 26402 89
imp 26403 89
all 26404
imp 26405 89
imp 2230 26406
imp 26407 89
imp 8084 26408
imp 26409 89
imp 1446 5946
= 15891 750
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
imp 394 26416
imp 26417 89
imp 2230 26418
imp 26419 89
imp 26411 26420
imp 26421 89
imp 26422 397
imp 26410 26423
all 26424
= 280 757
imp 26426 89
imp 278 26427
imp 26428 89
imp 26429 89
all 26430
imp 26431 89
imp 274 26432
imp 26433 89
imp 270 26434
imp 26435 89
imp 268 2601
= 314 757
imp 26438 89
all 26439
imp 26440 89
imp 26441 89
imp 253 26442
imp 26443 89
imp 274 26444
imp 26445 89
imp 26437 26446
imp 26447 89
imp 26448 9776
imp 26436 26449
all 26450
all 26451
spec 425 112 2656
spec 26452 17 26453
spec 26425 5 26454
spec 26399 1 26455
mp 291 26456 2656
mp 325 26457 2656
mp 255 26385 26458
intro 26459
mp 9697 2656 26460
intro 26461
gen 26462
mp 26367 26384 26463
intro 26464
dne 26465
intro 26466
gen 26467
gen 26468
gen 26469
mp 449 26365 26470
intro 26471
+ 24321 1
= 26473 148
imp 26474 89
all 26475
imp 26476 89
= 432 24321
imp 26478 89
all 26479
imp 26480 89
= 1291 19822
imp 26482 89
all 26483
imp 26484 89
+ 19822 1
= 26486 5
imp 26487 89
all 26488
imp 26489 89
= 1291 5
imp 26491 89
all 26492
imp 26493 89
imp 26490 26494
imp 26485 26495
= 16835 17
imp 26497 89
all 26498
imp 26499 89
= 16835 5
imp 26501 89
all 26502
imp 26503 89
imp 108 26504
imp 26500 26505
all 26506
spec 125 23655 2656
spec 26507 9320 26508
spec 26496 70 26509
+ 146 51
+ 26511 1
= 26512 24321
imp 26513 89
all 26514
imp 26515 89
= 432 26511
imp 26517 89
all 26518
imp 26519 89
+ 1289 51
= 1291 26521
imp 26522 89
all 26523
imp 26524 89
+ 26521 1
= 26526 5
imp 26527 89
all 26528
imp 26529 89
imp 26530 26494
imp 26525 26531
+ 148 51
spec 26507 26533 26508
spec 26532 9320 26534
= 23655 26533
= 431 1
imp 26537 26494
spec 110 23655 2656
spec 26538 26533 26539
= 1 26511
= 26511 1
spec 24510 51 24511
= 26511 11415
refl 26533
law 26545
subst 26544 148 1921 23101 26546
subst 26542 23873 23675 26543 26547
subst 26541 26533 23675 26548 26546
+ 16373 51
= 1 26550
= 26550 1
+ 16373 0
s 26553
= 26554 193
add0 1921
law 26556
refl 23879
law 26558
subst 26555 23878 1921 26557 26559
addS 1921 0
law 26561
subst 26552 23879 26277 26560 26562
refl 23873
law 26564
subst 26551 23873 26277 26563 26565
= 431 193
refl 23655
law 26568
subst 26567 148 1921 23101 26569
subst 26537 26277 23873 26566 26570
subst 26537 23873 23675 26543 26571
subst 26537 23675 26533 26549 26572
mp 26536 26540 26573
mp 26520 26535 26574
+ 146 17
+ 26576 1
= 26577 24321
imp 26578 89
all 26579
imp 26580 89
= 26512 26576
imp 26582 89
all 26583
imp 26584 89
+ 1289 112
= 26526 26586
imp 26587 89
all 26588
imp 26589 89
+ 26586 1
= 26591 5
imp 26592 89
all 26593
imp 26594 89
imp 26595 26530
imp 26590 26596
+ 15522 51
+ 26598 1
= 26599 17
imp 26600 89
all 26601
imp 26602 89
= 26599 5
imp 26604 89
all 26605
imp 26606 89
imp 108 26607
imp 26603 26608
all 26609
+ 148 5
spec 125 26533 2656
spec 26610 26611 26612
spec 26597 9320 26613
= 147 146
imp 26615 89
all 26616
imp 26617 89
= 9716 1289
imp 26619 89
all 26620
imp 26621 89
= 26526 16330
imp 26623 89
all 26624
imp 26625 89
imp 223 26626
imp 26622 26627
+ 15522 1
= 26629 15522
imp 26630 89
all 26631
imp 26632 89
+ 15522 17
+ 26634 1
+ 15522 5
= 26635 26636
imp 26637 89
all 26638
imp 26639 89
imp 108 26640
imp 26633 26641
all 26642
= 4683 112
imp 26644 89
all 26645
imp 26646 89
+ 4682 17
+ 26648 1
= 26649 135
imp 26650 89
all 26651
imp 26652 89
imp 108 26653
imp 26647 26654
all 26655
all 26656
spec 144 148 2656
spec 26657 148 26658
spec 26643 51 26659
spec 26628 5 26660
spec 92 148 2656
mp 26618 26661 26662
mp 301 26663 2656
mp 26585 26614 26664
= 26611 9320
= 26576 1
imp 26667 26595
spec 110 26611 2656
spec 26668 9320 26669
= 1 24321
subst 26671 9320 24642 24791 24789
+ 1921 5
spec 24510 5 24511
= 26576 42
refl 26611
law 26676
subst 26675 148 1921 23101 26677
subst 26667 26673 24642 26674 26678
subst 26667 24642 9320 26672 26679
mp 26666 26670 26680
mp 26581 26665 26681
mp 26516 26575 26682
mp 26481 26510 26683
= 26486 395
imp 26685 89
all 26686
imp 26687 89
imp 121 26688
imp 10193 26689
* 1001 17
+ 26691 1
= 26692 8722
imp 26693 89
all 26694
imp 26695 89
imp 108 26696
imp 10203 26697
all 26698
* 7274 17
+ 26700 1
= 26701 148
imp 26702 89
all 26703
imp 26704 89
imp 108 26705
imp 10216 26706
all 26707
all 26708
spec 157 231 2656
spec 26709 17 26710
spec 26699 5 26711
spec 26690 1 26712
mp 430 26713 2656
mp 108 26714 2656
mp 26477 26684 26715
intro 26716
intro 26717
intro 26718
gen 26719
gen 26720
gen 26721
gen 26722
mp 443 26472 26723
intro 26724
imp 26397 284
imp 1518 26726
imp 610 26727
imp 26422 400
imp 26410 26729
imp 2230 26730
all 26731
imp 26448 9779
imp 26436 26733
imp 274 26734
all 26735
all 26736
spec 419 112 2656
spec 26737 17 26738
spec 26732 5 26739
spec 26728 1 26740
mp 274 26741 5669
mp 291 26742 2656
mp 325 26743 2656
mp 257 26744 10101
intro 26745
dne 26746
mp 255 2656 26747
intro 26748
spec 3 1 2656
= 279 1
* 0 5
spec 49 5 2656
= 279 12463
refl 69
law 26755
subst 26754 17 0 2656 26756
subst 26751 26752 0 26753 26757
subst 9946 69 0 26758 9948
subst 9928 2 1 26750 26759
subst 9928 1 112 18486 26760
mp 255 2656 26761
intro 26762
mp 2769 26749 26763
intro 26764
dne 26765
intro 26766
intro 26767
gen 26768
gen 26769
gen 26770
gen 26771
mp 426 26725 26772
intro 26773
mp 274 18154 2656
= 687 127
imp 26776 89
imp 7935 26777
imp 26778 89
= 7479 750
imp 26780 89
imp 7478 26781
imp 26782 89
imp 7408 89
imp 1766 26784
imp 15514 18388
imp 18171 26786
spec 18199 1 18249
spec 26787 17 26788
mp 18162 26789 2656
mp 18341 26790 2656
mp 7408 2656 2656
intro 26792
intro 26793
mp 26785 26791 26794
intro 26795
dne 26796
subst 26783 5 17 26797 2656
intro 26798
mp 18341 26799 18405
mp 390 2656 26800
intro 26801
gen 26802
mp 18335 2656 26803
intro 26804
dne 26805
intro 26806
mp 18336 26807 18419
intro 26808
mp 7935 26809 18427
intro 26810
mp 610 18439 2656
mp 18339 26811 26812
intro 26813
mp 281 26814 18278
intro 26815
mp 278 26816 18286
intro 26817
mp 284 26818 2656
mp 26779 2656 26819
intro 26820
gen 26821
mp 286 26775 26822
intro 26823
dne 26824
intro 26825
intro 26826
intro 26827
gen 26828
gen 26829
gen 26830
gen 26831
mp 420 26774 26832
intro 26833
= 359 193
imp 26835 89
all 26836
spec 224 127 2656
imp 2325 223
imp 21366 26839
spec 9631 168 9632
spec 26840 127 26841
imp 97 229
spec 175 0 2656
spec 26843 17 26844
mp 5656 26845 5662
mp 11783 26842 26846
intro 18403
intro 26848
mp 389 2656 26849
intro 26850
dne 26851
mp 384 26847 26852
mp 2230 26838 26853
= 127 17
imp 401 89
imp 26855 26856
imp 26857 89
= 358 6
imp 26859 89
all 26860
imp 26861 89
* 193 127
+ 26863 112
= 26864 750
imp 26865 89
imp 26862 26866
imp 26867 89
* 193 17
+ 26869 5
= 26870 750
imp 26871 89
imp 173 26872
imp 26873 89
imp 8109 8909
imp 8846 26875
spec 214 127 2656
spec 26876 17 26877
= 380 168
imp 26879 89
all 26880
imp 26881 89
+ 23320 17
= 26883 757
+ 58 127
= 26885 757
imp 26886 614
imp 26884 26887
imp 26882 26888
= 358 231
imp 26890 89
all 26891
imp 26892 89
+ 24475 112
= 26894 902
+ 24981 359
= 26896 902
imp 26897 204
imp 26895 26898
imp 26893 26899
all 26900
= 1589 357
imp 26902 89
all 26903
imp 26904 89
+ 9320 127
= 26906 935
= 800 935
imp 26908 204
imp 26907 26909
imp 26905 26910
all 26911
all 26912
= 366 1469
= 369 1469
imp 26915 204
imp 26914 26916
imp 364 26917
all 26918
all 26919
all 26920
all 26921
spec 378 750 2656
spec 26922 1 26923
spec 21070 5 26924
spec 26913 112 26925
spec 26901 17 26926
spec 26889 127 26927
mp 173 26928 2656
mp 26871 26929 2656
mp 26865 26930 2656
mp 26099 26878 26931
= 1589 168
imp 26933 89
all 26934
imp 26935 89
+ 21212 127
= 26937 757
+ 58 17
= 26939 757
imp 26940 8109
imp 26938 26941
imp 26936 26942
= 1477 231
imp 26944 89
all 26945
imp 26946 89
+ 24475 359
= 26948 902
+ 24981 112
= 26950 902
imp 26951 204
imp 26949 26952
imp 26947 26953
all 26954
= 7445 357
imp 26956 89
all 26957
imp 26958 89
+ 9320 750
= 26960 935
imp 26961 26909
imp 26959 26962
all 26963
all 26964
spec 21070 112 26924
spec 26965 5 26966
spec 26955 127 26967
spec 26943 17 26968
mp 26862 26969 2656
mp 26865 26970 2656
mp 26871 26971 2656
mp 8794 26932 26972
mp 26855 2656 26973
+ 26863 5
= 26864 26975
= 6188 42
imp 26977 26855
spec 20995 5 20996
spec 26978 26863 26979
= 26937 1
= 26883 26939
subst 5946 127 17 26973 8914
refl 26870
law 26984
subst 26982 17 127 26983 26985
= 1 26883
subst 26987 26870 750 2656 26985
subst 5429 26870 26975 26986 26988
subst 26981 750 26975 26989 2656
mp 26976 26980 26990
mp 401 26974 26991
intro 26992
intro 26993
mp 26871 2656 2656
intro 26995
intro 26996
mp 26873 2656 26997
intro 26998
dne 26999
mp 26871 26994 27000
intro 27001
mp 173 2656 2656
intro 27003
intro 27004
mp 26873 2656 27005
intro 27006
dne 27007
mp 173 27002 27008
intro 27009
+ 1209 17
= 27011 757
imp 27012 89
imp 5883 27013
imp 27014 89
subst 27015 359 193 2656 2656
mp 26874 27010 27016
intro 27017
mp 26865 2656 2656
intro 27019
intro 27020
mp 26867 2656 27021
intro 27022
dne 27023
mp 26865 27018 27024
intro 27025
mp 26862 2656 2656
intro 27027
intro 27028
mp 26867 2656 27029
intro 27030
dne 27031
mp 26862 27026 27032
intro 27033
+ 10398 127
= 27035 757
imp 27036 89
imp 6134 27037
imp 27038 89
subst 27039 359 193 2656 2656
mp 26868 27034 27040
mp 26858 2656 27041
intro 27042
gen 27043
mp 26837 26854 27044
intro 27045
dne 27046
intro 27047
intro 27048
gen 27049
gen 27050
gen 27051
gen 27052
gen 27053
gen 27054
mp 413 26834 27055
intro 27056
s 20999
+ 27058 1
= 27059 20999
imp 27060 89
all 27061
imp 27062 89
spec 181 366 2656
+ 21014 1
= 27065 20999
imp 27066 89
all 27067
imp 27068 89
= 27059 21014
imp 27070 89
all 27071
imp 27072 89
+ 17922 359
s 27074
+ 27075 1
+ 26691 127
= 27076 27077
imp 27078 89
all 27079
imp 27080 89
+ 27077 1
= 27082 5
imp 27083 89
all 27084
imp 27085 89
= 27076 5
imp 27087 89
all 27088
imp 27089 89
imp 27086 27090
imp 27081 27091
* 7274 127
+ 27093 750
s 27094
+ 27095 1
= 27096 17
imp 27097 89
all 27098
imp 27099 89
= 27096 5
imp 27101 89
all 27102
imp 27103 89
imp 108 27104
imp 27100 27105
all 27106
s 366
spec 125 27108 2656
spec 27107 369 27109
spec 27092 366 27110
+ 17569 360
+ 27112 1
= 27113 21014
imp 27114 89
all 27115
imp 27116 89
= 27059 27112
imp 27118 89
all 27119
imp 27120 89
+ 17922 1001
= 27076 27122
imp 27123 89
all 27124
imp 27125 89
+ 27122 1
= 27127 5
imp 27128 89
all 27129
imp 27130 89
imp 27131 27090
imp 27126 27132
+ 365 357
spec 27107 27134 27109
spec 27133 369 27135
+ 17569 357
+ 27137 1
= 27138 27112
imp 27139 89
all 27140
imp 27141 89
= 27059 27137
imp 27143 89
all 27144
imp 27145 89
+ 17922 360
= 27076 27147
imp 27148 89
all 27149
imp 27150 89
+ 27147 1
= 27152 5
imp 27153 89
all 27154
imp 27155 89
imp 27156 27090
imp 27151 27157
+ 365 231
spec 27107 27159 27109
spec 27158 27134 27160
= 27108 27159
= 27058 1
imp 27163 27090
spec 110 27108 2656
spec 27164 27159 27165
= 1 27137
addS 365 112
law 27168
refl 27159
law 27170
subst 27167 27159 27108 27169 27171
mp 27162 27166 27172
mp 27146 27161 27173
+ 17569 1
= 27175 17569
imp 27176 89
all 27177
imp 27178 89
+ 17922 1
= 27180 17922
imp 27181 89
all 27182
imp 27183 89
+ 17922 5
= 27152 27185
imp 27186 89
all 27187
imp 27188 89
imp 6134 27189
imp 27184 27190
+ 27093 1
= 27192 27093
imp 27193 89
all 27194
imp 27195 89
+ 27093 17
+ 27197 1
+ 27093 5
= 27198 27199
imp 27200 89
all 27201
imp 27202 89
imp 108 27203
imp 27196 27204
all 27205
+ 19310 1
= 27207 112
imp 27208 89
all 27209
imp 27210 89
+ 19310 17
+ 27212 1
= 27213 135
imp 27214 89
all 27215
imp 27216 89
imp 108 27217
imp 27211 27218
all 27219
all 27220
spec 144 365 2656
spec 27221 365 27222
spec 27206 231 27223
spec 27191 357 27224
spec 92 365 2656
mp 27179 27225 27226
mp 364 27227 2656
mp 27142 27174 27228
mp 27121 27136 27229
+ 1182 1
= 27231 21014
imp 27232 89
all 27233
imp 27234 89
= 27113 1182
imp 27236 89
all 27237
imp 27238 89
= 27127 26691
imp 27240 89
all 27241
imp 27242 89
= 26692 5
imp 27244 89
all 27245
imp 27246 89
imp 27247 27131
imp 27243 27248
+ 27093 7274
+ 27250 1
= 27251 17
imp 27252 89
all 27253
imp 27254 89
= 27251 5
imp 27256 89
all 27257
imp 27258 89
imp 108 27259
imp 27255 27260
all 27261
spec 125 27134 2656
spec 27262 368 27263
spec 27249 369 27264
* 360 168
+ 27266 1
= 27267 1182
imp 27268 89
all 27269
imp 27270 89
= 27113 27266
imp 27272 89
all 27273
imp 27274 89
* 1001 231
= 27127 27276
imp 27277 89
all 27278
imp 27279 89
+ 27276 1
= 27281 5
imp 27282 89
all 27283
imp 27284 89
imp 27285 27131
imp 27280 27286
* 357 6
spec 27262 27288 27263
spec 27287 368 27289
= 27134 27288
= 27112 1
imp 27292 27131
spec 110 27134 2656
spec 27293 27288 27294
= 1 27266
mulS 357 5
law 27297
refl 27288
law 27299
subst 27296 27288 27134 27298 27300
mp 27291 27295 27301
mp 27275 27290 27302
= 27281 1590
imp 27304 89
all 27305
imp 27306 89
imp 5883 27307
imp 17921 27308
= 7445 7274
imp 27310 89
all 27311
imp 27312 89
= 26701 7275
imp 27314 89
all 27315
imp 27316 89
imp 108 27317
imp 27313 27318
all 27319
= 1415 112
imp 27321 89
all 27322
imp 27323 89
* 1414 17
+ 27325 1
= 27326 148
imp 27327 89
all 27328
imp 27329 89
imp 108 27330
imp 27324 27331
all 27332
all 27333
spec 157 357 2656
spec 27334 357 27335
spec 27320 6 27336
spec 27309 1 27337
mp 8463 27338 17955
mp 186 27339 2656
mp 27271 27303 27340
mp 27239 27265 27341
= 369 369
spec 27233 17 2656
mp 27343 27344 21128
intro 27345
mp 27235 27342 27346
mp 27117 27230 27347
mp 27073 27111 27348
= 369 366
= 21014 1
imp 27351 27086
spec 110 369 2656
spec 27352 366 27353
= 1 20999
refl 366
law 27356
subst 27355 366 359 2656 27357
subst 27351 359 366 27358 2656
mp 27350 27354 27359
mp 27069 27349 27360
mp 27063 27064 27361
intro 27362
mp 186 27363 9871
intro 27364
dne 27365
intro 27366
intro 27367
intro 27368
gen 27369
gen 27370
gen 27371
gen 27372
gen 27373
gen 27374
mp 379 27057 27375
intro 27376
imp 1748 89
spec 209 5 23542
imp 560 552
spec 206 5 2656
spec 27380 1 27381
mp 200 27382 2656
mp 204 27379 27383
spec 26080 1 26081
subst 1748 1 5 2656 5608
mp 104 27385 27386
mp 108 2656 27387
intro 27388
mp 27378 27384 27389
intro 27390
gen 27391
gen 27392
mp 356 27377 27393
intro 27394
imp 5920 89
all 27396
imp 27397 89
imp 223 27398
spec 266 5 2656
spec 27399 1 27400
mp 223 27401 11276
imp 26367 89
imp 26397 89
all 27404
imp 27405 89
spec 27404 1 2656
imp 284 26397
imp 400 26422
all 27409
imp 9779 26448
all 27411
all 27412
spec 329 112 2656
spec 27413 17 27414
spec 27410 5 27415
spec 27408 1 27416
mp 258 27417 2656
mp 325 27407 27418
intro 27419
mp 27406 2656 27420
intro 27421
gen 27422
mp 260 2656 27423
intro 27424
dne 27425
mp 27403 2656 27426
intro 27427
gen 27428
mp 263 27402 27429
intro 27430
dne 27431
mp 351 2656 27432
intro 27433
= 5 5
imp 191 27435
+ 59 17
= 27437 17
imp 27438 89
all 27439
imp 27440 89
imp 27441 89
imp 186 27442
imp 27443 89
imp 223 27444
imp 27445 89
imp 27436 27446
imp 27447 89
spec 349 5 2656
intro 7145
mp 27436 2656 27450
mp 223 10809 2656
mp 2531 27452 10816
intro 27453
dne 27454
intro 27455
mp 27445 27451 27456
intro 27457
mp 27448 27449 27458
intro 27459
mp 351 2656 27460
intro 27461
mp 192 27434 27462
intro 27463
dne 27464
gen 27465
gen 27466
mp 353 27395 27467
intro 27468
spec 8008 17 8009
imp 186 223
imp 2091 27471
spec 9631 193 9632
spec 27472 17 27473
spec 26843 1 26844
mp 97 27475 5891
mp 229 27474 27476
mp 253 27477 10112
mp 274 27470 27478
subst 311 17 0 2656 17466
mp 5651 27479 27480
intro 27481
dne 27482
intro 27483
mp 312 2656 27484
mp 253 2656 10112
spec 316 5 2656
mp 255 27487 10104
intro 27488
mp 318 27486 27489
intro 27490
intro 27491
mp 322 27485 27492
intro 27493
intro 27494
gen 27495
gen 27496
gen 27497
gen 27498
mp 330 27469 27499
intro 27500
imp 1081 89
all 27502
imp 27503 89
imp 9772 89
all 27505
imp 27506 89
spec 27505 5 2656
imp 284 1518
imp 400 26410
all 27510
imp 9779 26436
all 27512
all 27513
spec 295 112 2656
spec 27514 17 27515
spec 27511 5 27516
spec 27509 1 27517
mp 258 27518 2656
mp 291 27508 27519
intro 27520
mp 27507 2656 27521
intro 27522
gen 27523
mp 260 2656 27524
intro 27525
dne 27526
mp 27504 2656 27527
intro 27528
gen 27529
mp 263 27402 27530
intro 27531
dne 27532
mp 308 2656 27533
intro 27534
+ 7863 1
= 27536 17
imp 27537 89
imp 336 27538
imp 27539 89
imp 27540 89
all 27541
imp 27542 89
imp 223 27543
imp 27544 89
imp 1902 27545
imp 27546 89
spec 306 0 2656
mp 27544 11597 27456
intro 27549
mp 27547 27548 27550
intro 27551
mp 308 2656 27552
intro 27553
mp 192 27535 27554
intro 27555
dne 27556
gen 27557
gen 27558
mp 310 27501 27559
intro 27560
mp 270 2656 27484
spec 285 1 2656
mp 258 27563 2656
intro 27564
intro 27565
mp 288 27562 27566
intro 27567
intro 27568
gen 27569
gen 27570
gen 27571
gen 27572
mp 296 27561 27573
intro 27574
imp 1077 89
all 27576
imp 27577 89
imp 7997 89
all 27579
imp 27580 89
+ 24981 5
= 27582 127
imp 27583 89
all 27584
imp 27585 89
imp 27586 89
imp 5859 27587
imp 27588 89
imp 27589 89
all 27590
spec 248 1 2656
spec 247 17 27592
+ 9320 1
= 27594 359
imp 27595 89
imp 23343 27596
imp 27597 89
imp 27598 89
all 27599
imp 27600 89
imp 27601 89
all 27602
imp 27603 89
+ 365 1
= 27605 750
imp 27606 89
imp 23425 27607
imp 27608 89
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
all 27613
imp 27614 89
spec 27613 1 2656
imp 799 27584
imp 27617 89
spec 27599 5 2656
mp 27583 21172 2656
intro 27620
mp 27618 27619 27621
intro 27622
mp 27601 27616 27623
intro 27624
mp 27615 2656 27625
intro 27626
gen 27627
mp 27585 2656 27628
intro 27629
dne 27630
intro 27631
mp 27586 2656 2656
intro 27633
intro 27634
mp 27588 2656 27635
intro 27636
dne 27637
mp 27586 27632 27638
intro 27639
mp 5859 2656 2656
intro 27641
intro 27642
mp 27588 2656 27643
intro 27644
dne 27645
mp 5859 27640 27646
intro 27647
mp 27589 27648 2656
mp 27604 2656 27649
intro 27650
gen 27651
mp 27591 27593 27652
intro 27653
dne 27654
subst 27581 193 5 11498 27655
mp 27578 2656 27656
intro 27657
gen 27658
mp 196 24980 27659
intro 27660
dne 27661
intro 27662
gen 27663
gen 27664
mp 267 27575 27665
intro 27666
= 237 168
imp 27668 89
all 27669
imp 27670 89
imp 27671 89
imp 235 27672
imp 27673 89
imp 27674 89
all 27675
imp 27676 89
imp 247 27677
all 27678
= 27582 0
imp 27680 89
all 27681
imp 27682 89
imp 27683 89
imp 5859 27684
imp 27685 89
imp 27686 89
all 27687
imp 27688 89
ind 247
+ 58 0
= 27691 0
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
imp 229 27696
imp 27697 89
spec 27687 0 2656
* 193 0
+ 27700 0
= 27701 0
spec 27693 0 2656
* 6 0
+ 27704 0
= 27705 1
mul0 193
law 27707
add0 27700
law 27709
subst 27706 27700 0 27708 27710
mp 27702 27703 27711
intro 27712
mp 27695 25894 27713
intro 27714
mp 27698 27699 27715
intro 27716
mp 27689 27690 27717
+ 368 5
= 27719 231
imp 27720 89
all 27721
imp 27722 89
imp 27723 89
imp 23343 27724
imp 27725 89
imp 27726 89
all 27727
imp 27728 89
mp 241 2656 2656
intro 27730
intro 27731
mp 243 2656 27732
intro 27733
dne 27734
+ 21001 5
= 27736 357
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
imp 23425 27741
imp 27742 89
imp 27743 89
all 27744
imp 27745 89
= 6 231
imp 27747 89
= 18863 357
imp 27749 89
all 27750
imp 27751 89
+ 368 168
= 27753 231
imp 27754 89
all 27755
imp 27756 89
imp 27757 89
imp 27752 27758
imp 27759 89
spec 27744 6 2656
imp 10063 89
= 2097 5
imp 27763 89
all 27764
imp 27765 89
imp 27762 27766
imp 5883 27767
spec 210 6 2656
spec 27768 231 27769
mp 20157 27770 2656
mp 27748 27771 2656
mp 27752 2656 27772
+ 236 6
= 27774 168
spec 27755 1 2656
+ 365 168
= 27777 1
s 237
s 20989
= 27780 193
refl 27779
law 27782
subst 27781 237 17 2656 27783
addS 236 5
law 27785
subst 27778 27779 168 27784 27786
mp 27775 27776 27787
intro 27788
mp 27757 27773 27789
intro 27790
mp 27760 27761 27791
intro 27792
mp 27746 2656 27793
intro 27794
+ 368 0
= 27796 231
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
imp 21366 27801
imp 27802 89
spec 27744 0 2656
spec 229 112 2656
mp 21366 2656 27805
* 231 193
+ 27807 0
= 27808 168
spec 27798 193 2656
+ 27288 0
= 27811 1
+ 236 231
= 27134 1
+ 64 1
+ 64 168
= 27815 27816
= 1 357
refl 6
law 27819
subst 25951 6 231 2656 27820
subst 27818 231 6 27821 9956
+ 58 6
refl 27823
law 27824
subst 27817 6 231 27822 27825
subst 27814 27774 168 27787 27826
mulS 231 1
law 27828
add0 27807
law 27830
subst 27812 27807 27813 27829 27831
subst 27812 27813 168 27827 27832
mp 27809 27810 27833
intro 27834
mp 27800 27806 27835
intro 27836
mp 27803 27804 27837
intro 27838
mp 27746 2656 27839
intro 27840
mp 27748 27795 27841
intro 27842
dne 27843
mp 27746 2656 27844
intro 27845
gen 27846
mp 240 27735 27847
intro 27848
dne 27849
intro 27850
mp 243 2656 21156
intro 27852
dne 27853
mp 235 27851 27854
mp 27729 2656 27855
intro 27856
gen 27857
mp 246 2656 27858
intro 27859
dne 27860
intro 27861
gen 27862
mp 27679 27718 27863
gen 27864
mp 249 27667 27865
intro 27866
gen 27476
mp 230 27867 27868
intro 27869
mp 192 11440 27454
intro 27871
gen 27872
mp 225 27870 27873
intro 27874
+ 10068 1
= 27876 10064
imp 27877 89
all 27878
imp 27879 89
= 17052 18
imp 27881 89
all 27882
imp 27883 89
imp 27884 9459
all 27885
spec 166 5 2656
spec 27886 1 27887
spec 164 51 27888
= 169 10064
imp 27890 89
all 27891
imp 27892 89
= 27876 168
imp 27894 89
all 27895
imp 27896 89
+ 6187 1
= 27898 231
imp 27899 89
all 27900
imp 27901 89
= 27898 5
imp 27903 89
all 27904
imp 27905 89
imp 5883 27906
imp 27902 27907
+ 6192 1
= 27909 17
imp 27910 89
all 27911
imp 27912 89
= 27909 5
imp 27914 89
all 27915
imp 27916 89
imp 108 27917
imp 27913 27918
all 27919
spec 125 10064 2656
spec 27920 6 27921
spec 27908 11415 27922
= 10064 6
imp 10070 27906
spec 110 10064 2656
spec 27925 6 27926
subst 25951 6 8362 10087 27820
subst 10070 8362 6 27928 10067
mp 27924 27927 27929
mp 27897 27923 27930
= 7 10064
imp 27932 89
all 27933
imp 27934 89
imp 186 5883
imp 26882 27936
spec 17768 193 17769
spec 27937 11415 27938
mp 173 27939 2656
= 193 11415
spec 12469 11415 12470
subst 12476 11415 219 12475 12489
subst 12468 219 11415 27943 12499
mp 27941 27942 27944
mp 27935 27940 27945
mp 27893 27931 27946
mp 27880 27889 27947
intro 27948
gen 27949
gen 27950
mp 218 27875 27951
intro 27952
spec 17768 1 17769
spec 5885 5 27954
spec 19140 1 19141
mp 108 27956 2656
mp 187 27957 2656
mp 186 27955 27958
mp 204 27959 2656
mp 20194 20195 27960
intro 27961
dne 27962
intro 27963
intro 27964
gen 27965
gen 27966
mp 215 27953 27967
intro 27968
spec 428 1 2656
+ 357 5
= 27971 1
= 1 133
refl 135
law 27974
subst 27973 135 17 2656 27975
subst 311 17 135 27976 17466
= 27971 128
+ 51 10042
+ 112 193
+ 127 6
= 1 27981
= 27981 1
+ 127 8362
= 27984 1
+ 51 10004
= 27986 219
spec 6189 1 6190
refl 17032
law 27989
subst 27987 113 10042 27988 27990
+ 127 219
+ 51 128
= 27992 27993
spec 22212 51 22213
spec 27994 1 27995
subst 27985 17032 27979 27991 27996
= 27981 128
refl 27980
law 27999
subst 27998 193 219 12499 28000
subst 27983 17031 27979 27997 28001
subst 27982 27980 27979 28002 28000
+ 6184 1
+ 17029 5
= 28005 1
+ 17029 1
= 28007 27993
spec 23709 112 23710
spec 28008 1 28009
subst 28006 17032 27979 27991 28010
= 27971 13
refl 380
law 28013
subst 28012 231 6184 6219 28014
subst 27972 28004 27979 28011 28015
subst 27972 27979 27980 28003 28016
subst 27978 193 5 11498 28017
subst 27972 135 17 27977 28018
mp 2318 27970 28019
intro 28020
mp 430 2656 28021
intro 28022
gen 28023
mp 196 11441 28024
intro 28025
dne 28026
mp 2321 2656 28027
intro 28028
= 112 113
subst 28030 0 1 10816 16770
subst 1766 25 5 2656 28031
mp 37 2656 28032
intro 28033
dne 28034
mp 2321 2656 28035
intro 28036
mp 192 28029 28037
intro 28038
dne 28039
mp 2321 2656 28040
intro 28041
gen 28042
mp 107 2656 28043
intro 28044
dne 28045
intro 28046
intro 28047
gen 28048
gen 28049
mp 211 27969 28050
intro 28051
= 8 168
imp 28053 89
all 28054
imp 28055 89
imp 1997 28056
all 28057
imp 206 28058
all 28059
imp 97 89
imp 28061 2138
all 28062
ind 206
mp 97 2656 5891
intro 28065
dne 28066
intro 28067
gen 28068
mp 28063 28064 28069
= 25 231
imp 28071 89
all 28072
imp 28073 89
spec 175 1 2656
spec 174 17 28075
imp 11525 614
spec 28077 1 2656
imp 848 26862
spec 175 17 2656
spec 28079 1 28080
mp 121 28081 2656
subst 2325 193 5 11498 28082
mp 2321 2656 28083
intro 28084
mp 560 28078 28085
mp 552 28076 28086
subst 11789 193 5 11498 28087
mp 28074 2656 28088
intro 28089
gen 28090
mp 196 11441 28091
intro 28092
dne 28093
mp 28056 2656 28094
intro 28095
spec 97 6 2656
subst 2095 0 1 10816 28097
mp 28056 2656 28098
intro 28099
mp 192 28096 28100
intro 28101
dne 28102
intro 28103
gen 28104
intro 28105
gen 28106
mp 28060 28070 28107
mp 207 28052 28108
intro 28109
= 193 0
imp 28111 89
= 6 193
imp 28113 89
all 28114
imp 28115 89
imp 28112 28116
imp 198 28117
all 28118
imp 1900 89
= 0 193
imp 28121 89
all 28122
imp 28123 89
imp 28120 28124
ind 198
mp 1900 2656 5665
intro 28127
dne 28128
intro 28129
mp 28125 28126 28130
= 193 193
spec 28114 1 2656
refl 193
law 28134
mp 28132 28133 28135
intro 28136
intro 28137
intro 28138
gen 28139
mp 28119 28131 28140
mp 199 28110 28141
intro 28142
mp 186 27955 2656
spec 110 1 2656
spec 109 5 28145
subst 331 5 1 2656 7145
mp 1748 28146 28147
mp 204 28144 28148
mp 20194 20195 28149
intro 28150
intro 28151
gen 28152
gen 28153
mp 190 28143 28154
intro 28155
nz 1
law 28157
+ 5 193
= 28159 10071
+ 1 6
= 28161 7095
imp 28162 2086
= 16059 13
= 168 5
imp 28164 28165
all 28166
spec 46 193 2656
spec 28167 0 28168
spec 28163 5 28169
+ 17 6
= 28171 1
= 1 10073
refl 10071
law 28174
subst 28173 10071 5 10077 28175
subst 24243 5 10071 28176 2656
+ 17 8362
= 28178 1
+ 17 219
= 28180 24252
spec 22056 51 22057
spec 28181 1 28182
subst 28179 23201 24240 24250 28183
= 28171 25
refl 28159
law 28186
subst 28185 193 219 12499 28187
subst 28172 23200 24240 28184 28188
subst 28172 24240 7 24262 28189
subst 28172 7 10071 28177 28190
mp 28160 28170 28191
mp 28111 28158 28192
mp 89 2656 28193
intro 28194
gen 28195
mp 179 2656 28196
intro 28197
dne 28198
intro 28199
gen 28200
mp 182 28156 28201
intro 28202
spec 26880 1 2656
= 10170 193
= 1 135
refl 25
law 28207
subst 28206 25 5 2656 28208
subst 331 5 25 28209 7145
= 10170 1
+ 51 42
s 25
= 1 10171
= 10171 1
+ 42 51
+ 5 112
+ 28217 51
= 28218 1
+ 1 10038
spec 23202 17 23204
+ 1 10068
+ 5 6187
= 28223 8
refl 28222
law 28225
subst 28224 10068 10038 17006 28226
+ 28217 1
= 28228 22054
spec 22 17 21774
spec 28229 51 28230
subst 28219 28222 28220 28227 28231
subst 28219 28220 28212 28221 28232
s 42
= 1 28218
+ 42 0
s 28236
+ 28217 0
s 28238
= 28239 193
add0 42
law 28241
refl 28237
law 28243
subst 28240 28236 42 28242 28244
addS 42 0
law 28246
subst 28219 28237 28234 28245 28247
refl 28216
law 28249
subst 28235 28216 28234 28248 28250
= 10171 193
spec 10043 1 10044
refl 28213
law 28254
subst 28252 25 42 28253 28255
subst 28215 28234 28216 28251 28256
subst 28215 28216 28212 28233 28257
subst 28214 28213 28212 28258 28255
+ 6184 5
= 28260 1
+ 51 135
= 28262 219
refl 24252
law 28264
subst 28263 25 42 28253 28265
= 28004 17032
spec 23709 17 23710
spec 28267 1 28268
subst 28261 24252 28212 28266 28269
= 10170 13
refl 169
law 28272
subst 28271 168 10038 17019 28273
subst 28211 24251 28212 28270 28274
subst 28211 28212 28213 28259 28275
subst 28205 25 5 28210 28276
mp 170 28204 28277
intro 28278
mp 26882 2656 28279
intro 28280
gen 28281
mp 107 2656 28282
intro 28283
dne 28284
intro 28285
gen 28286
gen 28287
mp 176 28203 28288
intro 28289
spec 130 1 2656
+ 113 5
= 28292 18
= 17052 113
= 10004 112
imp 28294 28295
= 19678 8
= 19677 5
imp 28297 28298
all 28299
spec 40 113 2656
spec 28300 17 28301
spec 28296 5 28302
+ 10004 17
= 28304 1
+ 1 28217
+ 133 5
= 1 28307
= 28307 1
+ 16975 5
= 28310 1
+ 5 10042
spec 32 112 22072
+ 17 10004
= 28314 25
refl 22054
law 28316
subst 28315 113 10042 27988 28317
+ 16975 1
+ 17 128
= 28319 28320
spec 21738 112 21739
spec 28321 1 28322
subst 28311 22054 28312 28318 28323
subst 28311 28312 28306 28313 28324
= 28307 13
spec 6189 5 6190
refl 159
law 28328
subst 28326 135 28217 28327 28329
subst 28309 28228 28306 28325 28330
subst 28308 159 28306 28331 28329
+ 10042 5
+ 5 127
+ 28334 17
= 28335 1
+ 1 135
+ 5 133
= 28338 8
refl 28337
law 28340
subst 28339 135 28217 28327 28341
+ 28334 1
= 28343 17035
spec 22 112 21774
spec 28344 5 28345
subst 28336 28337 28306 28342 28346
= 28304 42
refl 28292
law 28349
subst 28348 113 10042 27988 28350
subst 28305 28333 28306 28347 28351
subst 28305 28306 159 28332 28352
subst 28305 159 18 2656 28353
mp 28293 28303 28354
mp 114 28291 28355
intro 28356
mp 132 2656 28357
intro 28358
gen 28359
mp 162 2656 28360
intro 28361
dne 28362
intro 28363
gen 28364
gen 28365
gen 28366
mp 167 28290 28367
intro 28368
= 9716 146
imp 28370 89
all 28371
imp 28372 89
= 26629 1289
imp 28374 89
all 28375
imp 28376 89
+ 1921 7936
+ 1289 28378
= 28379 146
spec 28375 28378 2656
+ 16373 64
+ 15522 28382
= 28383 1209
= 1 21632
refl 717
law 28386
subst 28385 717 127 2656 28387
subst 5946 127 717 28388 8914
* 21632 5
+ 16373 28390
+ 15522 28391
* 21632 1
= 28392 28393
= 1 10004
refl 113
law 28396
subst 28395 113 17 2656 28397
subst 311 17 113 28398 17466
= 28392 1
+ 1921 1009
+ 10398 28401
+ 64 28402
* 717 113
* 21632 10004
= 1 28405
= 28405 1
+ 5 359
* 28408 10042
+ 17 750
* 28410 28334
= 28411 1
+ 64 1921
+ 10398 1009
+ 28413 28414
+ 2139 16373
+ 1088 18595
+ 28416 28417
= 28418 1
+ 1921 28414
+ 64 28420
+ 16373 28417
+ 2139 28422
= 28423 9939
+ 16373 10381
+ 1088 16445
= 28425 28426
spec 24671 10398 24672
spec 28427 1009 28428
refl 28421
law 28430
subst 28424 28420 28402 28429 28431
+ 28416 1
+ 2139 16445
= 28433 28434
spec 22550 1921 22551
spec 28435 28414 28436
subst 28419 28421 28403 28432 28437
* 5 10042
* 359 10042
+ 28439 28440
* 17 28334
* 750 28334
+ 28442 28443
= 28444 1
+ 28413 28440
+ 28416 28443
= 28447 28433
= 28443 1
+ 10842 1289
+ 15561 15522
= 28451 1
+ 10398 1289
+ 1088 15522
= 28454 10381
spec 16063 112 16064
refl 28453
law 28457
subst 28455 1289 1009 28456 28458
+ 1 15522
= 28451 28460
refl 28450
law 28462
subst 28461 10842 10398 16065 28463
subst 28452 28453 28414 28459 28464
spec 16439 112 16440
subst 28449 28450 28414 28465 28466
refl 28446
law 28468
subst 28448 28440 28414 28467 28469
+ 1 28443
= 28444 28471
= 28442 1
+ 59 1921
+ 69 16373
= 28475 16374
refl 28474
law 28477
subst 28476 59 64 23749 28478
spec 21841 1 21842
spec 72 112 28480
subst 28473 28474 28413 28479 28481
refl 28441
law 28483
subst 28472 28439 28413 28482 28484
subst 28445 28446 28415 28470 28485
* 28410 1
+ 70 16061
= 28487 28488
* 135 1
+ 313 59
= 28490 28491
all 28492
spec 80 5 2656
spec 28493 359 28494
spec 28489 10042 28495
subst 28412 28441 28415 28486 28496
subst 28412 28415 28403 28438 28497
* 28408 113
* 28410 10004
= 28500 28487
refl 28499
law 28502
subst 28501 113 10042 27988 28503
* 1 10004
= 28405 28505
spec 16232 5 16233
refl 28404
law 28508
subst 28506 717 28408 28507 28509
subst 28407 28499 28409 28504 28510
subst 28407 28409 28403 28498 28511
subst 28406 28404 28403 28512 28509
+ 10398 1921
+ 64 28514
+ 1009 28515
+ 1088 16373
+ 2139 28517
+ 18595 28518
= 28519 1
+ 1009 28514
+ 64 28521
+ 18595 28517
+ 2139 28523
= 28524 9939
= 28523 1
+ 1009 1921
+ 10398 28527
+ 18595 16373
+ 1088 28529
= 28530 10381
+ 18595 1
+ 1 18595
= 28532 28533
spec 15 1009 2656
spec 28534 1921 28535
refl 28528
law 28537
subst 28531 28527 28401 28536 28538
+ 18595 10381
+ 1088 28532
= 28540 28541
+ 18622 8
+ 18622 1
+ 5 28544
= 28543 28545
all 28546
spec 34 1009 2656
spec 28547 10398 28548
spec 28542 1921 28549
subst 28526 28528 28402 28539 28550
refl 28522
law 28552
subst 28525 28521 28402 28551 28553
+ 18595 9939
+ 2139 28532
= 28555 28556
spec 28547 64 28548
spec 28557 28514 28558
subst 28520 28522 28403 28554 28559
* 717 1
+ 1921 28561
+ 1009 28562
+ 18595 28391
= 28564 28532
= 28391 1
+ 64 10398
+ 1921 28567
+ 2139 1088
+ 16373 28569
= 28570 1
+ 1921 10398
+ 64 28572
+ 16373 1088
+ 2139 28574
= 28575 9939
spec 24510 10398 24511
refl 28573
law 28578
subst 28576 28572 28514 28577 28579
+ 16373 9939
= 28581 28434
spec 24671 64 24672
spec 28582 10398 28583
subst 28571 28573 28515 28580 28584
= 28391 16445
= 28390 1
* 28408 1
* 28410 5
= 28589 1
+ 59 10842
+ 69 15561
= 28592 1
+ 64 10842
+ 2139 15561
= 28595 9939
refl 28594
law 28597
subst 28596 10842 10398 16065 28598
= 28592 16245
refl 28591
law 28601
subst 28600 59 64 23749 28602
subst 28593 28594 28567 28599 28603
spec 28489 1 28495
subst 28590 28591 28567 28604 28605
= 28390 64
refl 28561
law 28608
subst 28607 717 28408 28507 28609
subst 28587 28588 28567 28606 28610
refl 28562
law 28612
subst 28586 28561 28567 28611 28613
subst 28566 28568 28515 28585 28614
refl 28563
law 28616
subst 28565 28562 28515 28615 28617
+ 1 28391
= 28392 28619
+ 1289 28562
refl 28621
law 28622
subst 28620 1289 1009 28456 28623
subst 28400 28563 28516 28618 28624
subst 28400 28516 28403 28560 28625
subst 28400 28403 28404 28513 28626
subst 28394 113 17 28399 28627
subst 28384 717 127 28389 28628
mp 28380 28381 28629
intro 28630
mp 28377 2656 28631
intro 28632
gen 28633
mp 116 2656 28634
intro 28635
dne 28636
mp 28373 2656 28637
intro 28638
gen 28639
mp 131 2656 28640
intro 28641
dne 28642
intro 28643
intro 28644
gen 28645
gen 28646
gen 28647
gen 28648
mp 158 28369 28649
intro 28650
+ 10139 1
= 28652 133
imp 28653 89
all 28654
imp 28655 89
+ 1292 1
= 28657 10139
imp 28658 89
all 28659
imp 28660 89
+ 10139 8
= 28662 133
spec 28659 8 2656
+ 1292 18
= 28665 10042
+ 21632 1
= 28665 28667
= 28665 1
+ 5 17026
+ 1 28670
+ 717 113
+ 21632 10004
= 1 28673
= 28673 1
+ 28408 10042
+ 28410 28334
= 28677 1
+ 1 17026
+ 5 28679
spec 32 17026 22072
+ 359 10042
+ 5 28682
+ 750 28334
+ 17 28684
= 28685 25
= 28684 1
+ 1 10139
+ 5 1292
= 28689 8
spec 16232 112 16233
refl 28688
law 28692
subst 28690 10139 17026 28691 28693
+ 757 8
+ 5 9022
= 28695 28696
all 28697
spec 34 359 2656
spec 28698 1 28699
spec 16998 112 28700
subst 28687 28688 28679 28694 28701
refl 28683
law 28703
subst 28686 28682 28679 28702 28704
+ 28410 1
+ 17 8842
= 28706 28707
spec 21738 359 21739
spec 28708 10042 28709
subst 28678 28683 28680 28705 28710
subst 28678 28680 28671 28681 28711
+ 28408 113
+ 28410 10004
= 28714 28706
refl 28713
law 28716
subst 28715 113 10042 27988 28717
+ 1 10004
= 28673 28719
refl 28672
law 28721
subst 28720 717 28408 28507 28722
subst 28675 28713 28676 28718 28723
subst 28675 28676 28671 28712 28724
subst 28674 28672 28671 28725 28722
+ 17026 13
+ 127 750
+ 28728 21783
= 28729 1
+ 1 28408
+ 112 28731
+ 5 28410
+ 127 28733
= 28734 1
+ 112 28408
+ 1 28736
+ 127 28410
+ 5 28738
= 28739 8
+ 127 25
= 28741 28320
spec 22212 5 22213
spec 28742 359 28743
refl 28737
law 28745
subst 28740 28736 28670 28744 28746
spec 17036 28408 22220
subst 28735 28737 28671 28747 28748
+ 359 13
+ 112 28750
+ 750 21783
+ 127 28752
= 28753 128
= 28752 1
+ 1 717
+ 5 21632
= 28757 8
refl 28756
law 28759
subst 28758 717 28408 28507 28760
spec 16998 5 28700
subst 28755 28756 28731 28761 28762
refl 28751
law 28764
subst 28754 28750 28731 28763 28765
+ 28728 1
+ 127 8842
= 28767 28768
+ 717 1
= 28770 22209
all 28771
spec 23 112 2656
spec 28772 359 28773
spec 28769 13 28774
subst 28730 28751 28732 28766 28775
subst 28730 28732 28671 28749 28776
+ 17026 8
+ 28728 18
= 28779 28767
refl 28778
law 28781
subst 28780 8 13 22015 28782
+ 1 18
= 28665 28784
refl 28662
law 28786
subst 28785 10139 17026 28691 28787
subst 28669 28778 28727 28783 28788
subst 28669 28727 28671 28777 28789
subst 28669 28671 28672 28726 28790
subst 28668 113 17 28399 28791
subst 28666 717 127 28389 28792
mp 28663 28664 28793
intro 28794
mp 28661 2656 28795
intro 28796
gen 28797
mp 116 2656 28798
intro 28799
dne 28800
mp 28656 2656 28801
intro 28802
gen 28803
mp 131 2656 28804
intro 28805
dne 28806
intro 28807
intro 28808
gen 28809
gen 28810
gen 28811
gen 28812
mp 145 28651 28813
intro 28814
= 17034 17
spec 26097 8 2656
+ 359 18
= 28818 1
= 28818 13
= 1 19677
subst 28821 10004 112 2656 19803
subst 5931 112 10004 28822 6339
+ 1 28334
+ 19677 5
= 1 28825
= 28825 1
+ 19967 5
= 28828 1
+ 5 6188
spec 32 127 22072
+ 17 717
= 28832 25
spec 16987 1 16988
refl 17035
law 28835
subst 28833 128 6188 28834 28836
+ 19967 1
+ 17 2244
= 28838 28839
spec 21738 127 21739
spec 28840 1 28841
subst 28829 17035 28830 28837 28842
subst 28829 28830 28824 28831 28843
= 28825 13
spec 16987 5 16988
refl 17052
law 28847
subst 28845 10004 28334 28846 28848
subst 28827 28343 28824 28844 28849
subst 28826 17052 28824 28850 28848
+ 127 13
+ 359 21783
= 28853 1
+ 5 19677
= 28855 8
refl 28719
law 28857
subst 28856 10004 28334 28846 28858
spec 16999 1 17000
spec 22211 5 28860
subst 28854 28719 28824 28859 28861
= 28818 2244
refl 17034
law 28864
subst 28863 8 13 22015 28865
subst 28819 28852 28824 28862 28866
subst 28819 28824 17052 28851 28867
subst 28820 10004 112 28823 28868
subst 28819 113 17 28399 28869
mp 28816 28817 28870
intro 28871
mp 26099 2656 28872
intro 28873
gen 28874
mp 116 2656 28875
intro 28876
dne 28877
mp 9459 2656 28878
intro 28879
gen 28880
mp 116 2656 28881
intro 28882
dne 28883
intro 28884
intro 28885
gen 28886
gen 28887
gen 28888
mp 126 28815 28889
intro 28890
= 10071 1
spec 106 0 2656
= 10073 1
subst 28894 5 1 2656 10077
mp 28892 28893 28895
intro 28896
intro 28897
gen 28898
gen 28899
mp 111 28891 28900
intro 28901
= 11415 193
spec 100 51 2656
= 1 6
subst 28905 193 219 12499 28135
subst 12477 219 193 28906 12475
mp 28903 28904 28907
intro 28908
gen 28909
mp 103 28902 28910
intro 28911
spec 95 1 2656
mp 3 28913 26750
intro 28914
gen 28915
mp 98 28912 28916
intro 28917
= 7095 1
spec 90 0 2656
mp 28919 28920 12481
intro 28921
gen 28922
mp 93 28918 28923
intro 28924
* 69 193
* 5 193
* 17 28927
= 28926 28928
imp 84 28929
all 28930
* 59 0
* 5 11421
= 28932 28933
ind 84
* 69 0
= 28936 1
= 7814 70
= 1 7863
mul0 1
law 28940
refl 11421
law 28942
subst 28939 11421 0 28941 28943
refl 7863
law 28945
subst 28938 0 11421 28944 28946
= 1 7814
subst 28948 7863 0 7878 28946
subst 2531 7863 28933 28947 28949
mul0 59
law 28951
subst 28937 0 28933 28950 28952
mp 28934 28935 28953
* 279 6
= 28955 1
+ 82 69
* 279 5
+ 28958 279
= 28959 1
+ 83 69
+ 24920 279
= 28962 1
+ 59 5
* 17 28964
+ 69 17
* 112 28966
= 28967 313
= 1 2363
mulS 5 1
law 28970
refl 28927
law 28972
subst 28969 28927 28964 28971 28973
refl 28965
law 28975
subst 28968 28964 28927 28974 28976
= 1 28967
* 112 254
+ 24920 313
= 28979 28980
spec 8313 59 8314
spec 28981 5 28982
subst 28978 28965 28961 28983 28976
subst 28963 28965 28928 28977 28984
= 28959 10053
refl 28957
law 28987
subst 28986 82 83 2656 28988
subst 28960 28961 28928 28985 28989
mulS 69 1
law 28991
subst 28956 28957 28928 28990 28992
intro 28993
gen 28994
mp 28931 28954 28995
gen 28996
gen 28997
mp 87 28925 28998
intro 28999
* 10011 5
= 29001 1
* 1 18
* 5 10011
= 29004 1
+ 12463 64
+ 1921 2139
= 29007 1
+ 70 64
+ 148 2139
= 29010 1070
spec 66 1 2656
spec 65 5 29012
refl 29009
law 29014
subst 29011 64 59 29013 29015
= 29007 9929
spec 65 17 29012
refl 29006
law 29019
subst 29017 12463 70 29018 29020
subst 29008 29009 77 29016 29021
* 5 113
+ 1921 59
= 29023 29024
spec 73 17 21877
spec 29025 5 29026
subst 29005 29006 77 29022 29027
* 10011 1
* 1 10011
= 29029 29030
spec 66 18 2656
spec 29031 1 29032
subst 29002 29003 77 29028 29033
gen 29034
gen 29035
gen 29036
mp 81 29000 29037
intro 29038
* 17 28159
* 17 193
+ 69 29041
= 29040 29042
imp 72 29043
all 29044
* 5 7095
+ 59 7863
= 29046 29047
ind 72
* 17 10071
= 29050 1
= 69 1
+ 59 0
+ 69 0
= 29054 254
refl 29053
law 29056
subst 29055 0 7863 28949 29057
= 1 29054
add0 59
law 29060
subst 29059 29053 59 29061 29057
subst 29052 29053 29047 29058 29062
= 29050 70
refl 29046
law 29065
subst 29064 7095 1 12481 29066
subst 29051 59 29047 29063 29067
mp 29048 29049 29068
* 112 28171
= 29070 1
* 17 9
s 18
* 112 29073
= 29074 1
+ 68 17
* 112 18
+ 29077 112
= 29078 1
+ 71 17
+ 279 148
+ 29081 112
= 29082 1
+ 70 17
+ 69 29084
+ 148 112
+ 279 29086
= 29087 280
* 112 6
= 1 29089
mulS 17 1
law 29091
refl 29041
law 29093
subst 29090 29041 29084 29092 29094
refl 29085
law 29096
subst 29088 29084 29041 29095 29097
+ 29081 1
+ 279 1070
= 29099 29100
+ 18158 1
+ 385 8
= 29102 29103
all 29104
spec 23 69 2656
spec 29105 70 29106
spec 29101 17 29107
subst 29083 29085 29042 29098 29108
= 29078 10042
refl 29076
law 29111
subst 29110 68 71 2656 29112
subst 29079 29080 29042 29109 29113
mulS 17 8
law 29115
subst 29075 29076 29042 29114 29116
= 29070 313
addS 5 1
law 29119
refl 29040
law 29121
subst 29118 28159 9 29120 29122
subst 29071 29072 29042 29117 29123
intro 29124
gen 29125
mp 29045 29069 29126
gen 29127
gen 29128
mp 75 29039 29129
intro 29130
= 28927 25770
imp 65 29132
all 29133
= 11421 48
ind 65
= 7863 1
= 1 26752
spec 49 1 2656
refl 48
law 29140
subst 29138 48 0 29139 29141
subst 29137 0 48 29142 28941
mp 29135 29136 29143
= 2363 1
= 28966 1
+ 64 5
* 6 17
= 1 29148
spec 62 1 2656
spec 61 5 29150
refl 25770
law 29152
subst 29149 25770 29147 29151 29153
= 28966 42
refl 28964
law 29156
subst 29155 59 64 2656 29157
subst 29146 29147 25770 29154 29158
subst 29145 28964 25770 29159 28971
intro 29160
gen 29161
mp 29134 29144 29162
gen 29163
mp 67 29131 29164
intro 29165
* 6 193
+ 28927 193
= 29167 29168
imp 61 29169
all 29170
+ 11421 0
= 27700 29172
ind 61
= 27704 1
= 1 7864
add0 11421
law 29177
refl 29172
law 29179
subst 29176 29172 11421 29178 29180
subst 2531 11421 29172 29181 28944
subst 29175 0 29172 29182 27708
mp 29173 29174 29183
* 168 6
= 29185 1
+ 24475 168
= 29187 1
+ 60 6
+ 69 5
+ 29190 168
= 29191 1
+ 60 5
s 29193
+ 29190 17
s 29195
= 29196 1
+ 28964 1
s 29198
+ 28966 5
s 29200
= 29201 1
+ 28964 193
+ 28966 6
= 29204 28161
refl 29203
law 29206
subst 29205 28964 28927 28974 29207
= 1 29204
addS 28964 1
law 29210
subst 29209 29203 29199 29211 29207
subst 29202 29203 29168 29208 29212
= 29196 193
+ 29190 1
+ 254 5
= 29215 29216
+ 687 1
+ 280 5
= 29218 29219
all 29220
spec 29 59 2656
spec 29221 1 29222
spec 29217 5 29223
refl 29194
law 29225
subst 29214 29193 29198 29224 29226
subst 29197 29199 29168 29213 29227
addS 60 5
law 29229
subst 29192 29194 29168 29228 29230
= 29187 16059
subst 29232 58 60 2656 27825
subst 29188 29189 29168 29231 29233
mulS 6 1
law 29235
subst 29186 27823 29168 29234 29236
intro 29237
gen 29238
mp 29171 29184 29239
gen 29240
mp 63 29166 29241
intro 29242
* 51 193
= 29244 193
imp 56 29245
all 29246
* 51 0
= 29248 0
ind 56
mul0 51
law 29251
mp 29249 29250 29252
* 51 6
= 29254 1
+ 55 51
+ 452 51
= 29257 1
+ 55 0
s 29259
+ 452 0
s 29261
= 29262 1
subst 12491 55 1 2656 12494
= 29262 193
add0 55
law 29266
refl 29260
law 29268
subst 29265 29259 55 29267 29269
subst 29263 12464 193 29264 29270
addS 55 0
law 29272
subst 29258 29260 193 29271 29273
mulS 51 1
law 29275
subst 29255 29256 193 29274 29276
intro 29277
gen 29278
mp 29247 29253 29279
mp 57 29243 29280
intro 29281
= 21825 1
+ 11421 1
+ 7863 5
= 29285 1
= 29285 13
refl 29284
law 29288
subst 29287 11421 0 28941 29289
subst 29286 2 1 26750 29290
mulS 1 0
law 29292
subst 29283 29284 1 29291 29293
gen 29294
mp 54 29282 29295
intro 29296
* 0 193
= 29298 0
imp 49 29299
all 29300
* 0 0
= 29302 0
ind 49
mul0 0
law 29305
mp 29303 29304 29306
* 0 6
= 29308 1
+ 48 0
+ 26752 0
= 29311 1
add0 48
law 29313
subst 29312 48 0 2656 29314
mulS 0 1
law 29316
subst 29309 29310 0 29315 29317
intro 29318
gen 29319
mp 29301 29307 29320
mp 50 29297 29321
intro 29322
= 113 25
imp 29324 5930
= 128 8
imp 29326 2700
all 29327
spec 40 17 2656
spec 29328 5 29329
spec 29325 1 29330
= 135 1
= 28217 1
spec 14 5 12474
subst 29333 13 8 29334 2656
subst 29332 42 8 29335 28253
mp 36 29331 29336
intro 29337
gen 29338
gen 29339
gen 29340
mp 47 29323 29341
intro 29342
+ 17 193
= 29344 28159
imp 29345 37
imp 38 29346
all 29347
= 10071 7095
imp 29349 104
ind 38
subst 28894 7095 1 12481 2656
subst 402 10071 1 29352 28176
intro 29353
mp 29350 29351 29354
= 28213 9
inj 25 8
law 29357
+ 112 6
= 29359 1
subst 29360 28159 9 29120 2656
= 1 29359
addS 17 1
law 29363
refl 29344
law 29365
subst 29362 29344 28213 29364 29366
subst 28215 29344 9 29361 29367
mp 29356 29358 29368
mp 36 2656 29369
intro 29370
intro 29371
gen 29372
mp 29348 29355 29373
gen 29374
gen 29375
mp 41 29343 29376
intro 29377
+ 112 18
= 29379 1
+ 10011 5
= 29381 1
+ 21783 1
+ 17 112
+ 29384 1
= 29385 22470
spec 21738 17 21739
spec 29386 1 29387
= 29381 13
spec 10043 5 10044
refl 19
law 29391
subst 29389 18 21783 29390 29392
subst 29382 29383 31 29388 29393
= 1 29381
+ 10011 1
= 29396 22469
spec 17054 5 17055
spec 29397 1 29398
subst 29395 19 20 29399 29392
subst 29380 19 31 29394 29400
gen 29401
gen 29402
gen 29403
mp 35 29378 29404
intro 29405
+ 17 13
+ 135 17
= 1 29408
spec 17054 1 17055
spec 21737 5 29410
refl 26
law 29412
subst 29409 26 29407 29411 29413
= 29379 113
refl 20
law 29416
subst 29415 8 13 22015 29417
subst 29380 29407 26 29414 29418
subst 29382 20 26 29419 29399
gen 29420
gen 29421
gen 29422
mp 30 29406 29423
intro 29424
+ 18 193
+ 17 28159
= 29426 29427
imp 21 29428
all 29429
+ 8 0
+ 5 7095
= 29431 29432
ind 21
+ 18 0
= 29435 1
= 18 25
= 1 10071
refl 7095
law 29439
subst 29438 7095 1 12481 29440
refl 8
law 29442
subst 29437 1 7095 29441 29443
add0 8
law 29445
subst 29436 8 29432 29444 29446
mp 29433 29434 29447
+ 10011 6
= 29449 1
s 19
s 29381
= 29452 1
s 20
s 29379
= 29455 1
+ 17 9
+ 112 29073
= 29458 113
= 1 28171
subst 29460 28159 9 29120 28187
refl 29457
law 29462
subst 29459 9 28159 29461 29463
= 1 29458
addS 17 8
law 29466
subst 29465 29457 29454 29467 29463
subst 29456 29457 29427 29464 29468
= 29452 193
refl 29451
law 29471
subst 29470 19 20 2656 29472
subst 29453 29454 29427 29469 29473
addS 18 1
law 29475
subst 29450 29451 29427 29474 29476
intro 29477
gen 29478
mp 29430 29448 29479
gen 29480
gen 29481
mp 24 29425 29482
intro 29483
= 28159 24235
imp 14 29485
all 29486
= 7095 2
ind 14
+ 0 5
= 1 29490
refl 2
law 29492
subst 29491 2 1 26750 29493
subst 28892 1 2 29494 12481
mp 29488 29489 29495
= 29073 1
s 13
= 1 24238
spec 11 1 2656
spec 10 5 29500
subst 29499 24235 29498 29501 24268
= 29073 193
refl 9
law 29504
subst 29503 8 13 2656 29505
subst 29497 29498 24235 29502 29506
subst 28172 9 24235 29507 29120
intro 29508
gen 29509
mp 29487 29496 29510
gen 29511
mp 16 29484 29512
intro 29513
+ 6 193
s 28159
= 29515 29516
imp 10 29517
all 29518
+ 193 0
= 29520 12478
ind 10
+ 6 0
= 29523 1
subst 28113 1 7095 29441 28135
add0 193
law 29526
subst 29524 193 12478 29525 29527
mp 29521 29522 29528
+ 168 6
= 29530 1
s 7
s 24241
= 29533 1
s 9
s 29073
= 29536 193
refl 29535
law 29538
subst 29537 9 28159 29461 29539
= 29533 193
refl 29532
law 29542
subst 29541 7 9 2656 29543
subst 29534 29535 29516 29540 29544
addS 6 1
law 29546
subst 29531 29532 29516 29545 29547
intro 29548
gen 29549
mp 29519 29529 29550
gen 29551
mp 12 29514 29552
intro 29553
+ 0 193
= 29555 193
imp 3 29556
all 29557
= 7873 0
ind 3
mp 29559 29560 7875
+ 0 6
= 29562 1
s 2
s 29490
= 29565 193
refl 29564
law 29567
subst 29566 2 1 2656 29568
addS 0 1
law 29570
subst 29563 29564 193 29569 29571
intro 29572
gen 29573
mp 29558 29561 29574
mp 4 29554 29575"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = (n1 * n14))) → (((((n11 = 0) → (n15 = (n2 * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = (n2 * n14))) → (((((n11 = 0) → (n15 = (n1 * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n2))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n1))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n6 = n7))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n4))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n5))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = (n1 * n14))) ∧ (((n11 = 0) → (n15 = (n2 * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))))))))))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n5))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n4))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = (n2 * n14))) ∧ (((n11 = 0) → (n15 = (n1 * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n2))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n1))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))))))))))))))))))))))) → (n6 = n7))))))))))) :=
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
