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
= 121 0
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
= 136 0
imp 137 9
imp 119 138
imp 139 9
imp 140 9
all 141
imp 142 9
imp 114 143
imp 144 9
imp 134 145
imp 146 9
= 32 0
imp 105 148
* 110 39
+ 150 3
= 151 72
imp 152 9
imp 119 153
imp 154 9
imp 155 9
all 156
imp 157 9
imp 114 158
imp 159 9
imp 149 160
imp 161 9
= 2 0
= 13 106
imp 163 164
= 109 2
imp 166 9
all 167
imp 168 9
s 32
+ 170 3
= 171 2
imp 172 9
all 173
imp 174 9
* 2 3
+ 176 32
= 177 104
imp 178 9
all 179
imp 180 9
imp 181 9
imp 175 182
imp 183 9
imp 169 184
imp 185 9
imp 165 186
imp 187 9
= 5 39
imp 163 189
= 24 2
imp 191 9
all 192
imp 193 9
+ 176 13
= 195 106
imp 196 9
all 197
imp 198 9
imp 199 9
imp 194 200
imp 201 9
imp 169 202
imp 203 9
imp 190 204
imp 205 9
= 3 32
imp 163 207
= 31 2
imp 209 9
all 210
imp 211 9
+ 176 5
= 213 39
imp 214 9
all 215
imp 216 9
imp 217 9
imp 212 218
imp 219 9
imp 169 220
imp 221 9
imp 208 222
imp 223 9
v n11
* 225 5
= 3 226
imp 107 227
* 75 13
= 3 229
imp 133 230
imp 107 9
imp 133 9
= 13 0
= 5 0
= 3 25
imp 235 236
imp 234 237
imp 233 238
imp 232 239
= 5 1
= 3 225
imp 241 242
imp 234 243
imp 233 244
imp 232 245
= 13 1
= 3 75
imp 235 248
imp 247 249
imp 233 250
imp 232 251
= 3 72
imp 241 253
imp 247 254
imp 233 255
imp 232 256
imp 257 9
imp 252 258
imp 259 9
imp 260 9
imp 246 261
imp 262 9
imp 263 9
imp 240 264
imp 265 9
imp 266 9
imp 231 267
imp 268 9
imp 269 9
imp 228 270
imp 271 9
imp 224 272
imp 206 273
imp 188 274
imp 162 275
imp 147 276
imp 132 277
imp 103 278
all 279
all 280
all 281
all 282
all 283
all 284
all 285
all 286
= 3 0
imp 287 288
all 289
all 290
all 291
all 292
all 293"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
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
imp 232 550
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
+ 420 1
= 563 253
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
imp 456 584
imp 451 585
imp 447 586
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
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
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
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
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
= 252 676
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
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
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
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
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
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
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
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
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
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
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
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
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
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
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
imp 292 970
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
imp 308 994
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
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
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
+ 252 5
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
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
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
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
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
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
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
* 168 400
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
= 252 1125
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
* 112 252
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
imp 232 1237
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
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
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
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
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
imp 296 376
all 1330
all 1331
imp 473 89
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
imp 308 1353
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
imp 387 1350
imp 1378 89
imp 394 1379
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
imp 393 1406
+ 70 5
= 1408 112
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 292 1413
imp 1414 89
imp 387 1415
imp 1416 89
imp 1407 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
all 1422
all 1423
= 330 252
imp 1425 89
all 1426
imp 1427 89
* 127 112
+ 1429 17
= 1430 252
imp 1431 89
imp 1428 1432
imp 1433 89
= 7 252
imp 1435 89
all 1436
imp 1437 89
* 127 5
+ 1439 1
= 1440 252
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
= 216 0
imp 1478 721
= 304 216
imp 1480 89
all 1481
imp 1482 89
= 7 216
imp 1484 89
all 1485
imp 1486 89
* 216 1
+ 1488 5
= 1489 51
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1483 1496
imp 1497 89
imp 1479 1498
imp 1499 89
imp 1500 721
all 1501
= 70 5
imp 1503 89
all 1504
imp 1505 89
imp 192 108
imp 1506 1507
all 1508
all 1509
= 563 533
imp 1511 89
all 1512
imp 1513 89
+ 538 127
= 17 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 1522 89
imp 786 1523
imp 1524 89
imp 1525 89
imp 232 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 797 104
imp 1534 1535
all 1536
all 1537
all 1538
all 1539
imp 399 527
all 1541
all 1542
imp 1543 436
imp 1544 89
imp 1545 89
imp 232 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
+ 400 395
= 169 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 527
all 1560
all 1561
* 252 112
s 1563
+ 1564 1
+ 395 127
s 1566
* 1567 5
s 1568
= 1565 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 1563
= 17 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1582 89
imp 1562 1583
imp 1584 89
imp 1585 89
imp 232 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1554 1594
all 1595
all 1596
imp 831 1597
all 1598
all 1599
all 1600
= 169 400
imp 1602 89
all 1603
imp 1604 89
imp 1605 527
all 1606
all 1607
* 748 5
s 1609
= 563 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 127
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
imp 1623 89
imp 1608 1624
imp 1625 89
imp 1626 89
imp 232 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 558 1506
imp 1635 1636
imp 132 1637
all 1638
all 1639
all 1640
all 1641
all 1642
= 304 252
imp 1644 89
all 1645
imp 1646 89
imp 558 108
imp 1635 1648
imp 132 1649
imp 1647 1650
all 1651
all 1652
all 1653
all 1654
all 1655
= 217 252
imp 1657 89
all 1658
imp 1659 89
+ 252 1
= 1661 51
imp 1662 89
all 1663
imp 1664 89
imp 1665 505
= 112 0
imp 1667 505
v n10
* 5 1669
s 1670
+ 1671 1
= 1672 258
imp 1673 89
all 1674
imp 1675 89
+ 263 1670
= 127 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 251 1684
imp 1605 1685
all 1686
all 1687
= 330 1610
imp 1689 89
all 1690
imp 1691 89
+ 1615 112
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
imp 1688 1701
imp 1702 89
imp 1703 89
imp 232 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
= 8 252
imp 1713 89
all 1714
imp 1715 89
+ 531 1
= 1717 691
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1712 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 945 1730
imp 1660 1731
imp 1732 89
imp 1668 1733
imp 1734 89
imp 1735 89
imp 1666 1736
imp 1737 89
= 330 17
imp 1739 89
all 1740
imp 1741 89
= 563 5
imp 1743 89
all 1744
imp 1745 89
imp 1554 1746
imp 1742 1747
imp 1738 1748
imp 945 1749
imp 1660 1750
all 1751
all 1752
all 1753
all 1754
all 1755
imp 562 956
imp 1554 1757
imp 1738 1758
imp 1660 1759
all 1760
all 1761
all 1762
all 1763
all 1764
imp 1660 1749
all 1766
all 1767
all 1768
all 1769
all 1770
imp 1400 1347
imp 1372 1772
imp 499 1773
all 1774
all 1775
all 1776
all 1777
imp 1400 1344
imp 1372 1779
all 1780
all 1781
all 1782
all 1783
all 1345
imp 1785 89
imp 1381 1786
all 1787
all 1788
all 1789
s 133
+ 1791 1
= 1792 135
imp 1793 89
all 1794
imp 1795 89
imp 108 1796
imp 840 1797
all 1798
all 1799
all 1800
all 1801
* 17 6
= 330 1803
imp 1804 89
all 1805
imp 1806 89
imp 1381 1807
imp 387 1808
all 1809
all 1810
all 1811
+ 148 1
= 1813 127
imp 1814 89
all 1815
imp 1816 89
imp 204 1817
imp 1817 204
imp 1819 89
imp 1818 1820
imp 1821 89
imp 1372 1822
imp 499 1823
all 1824
all 1825
all 1826
all 1827
imp 1554 562
imp 956 1829
imp 1738 1830
imp 945 1831
imp 1660 1832
all 1833
all 1834
all 1835
all 1836
all 1837
imp 1306 191
all 1839
imp 473 191
imp 391 1841
all 1842
all 1843
all 1844
all 1832
all 1846
all 1847
all 1848
all 1849
imp 393 89
= 217 51
imp 1852 89
all 1853
imp 1854 89
imp 1855 191
= 217 216
imp 1857 89
all 1858
imp 1859 89
* 5 216
s 1861
+ 1862 1
= 1863 258
imp 1864 89
all 1865
imp 1866 89
+ 263 1861
= 127 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
imp 251 1875
imp 399 1876
all 1877
all 1878
imp 1879 436
imp 1880 89
imp 1881 89
imp 232 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 330 1861
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 451 1895
imp 1896 89
imp 1897 89
imp 1890 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 387 1903
imp 1860 1904
imp 1905 89
imp 394 1906
imp 1907 89
imp 1908 89
imp 1856 1909
imp 1910 89
imp 1605 1876
all 1912
all 1913
= 1717 1610
imp 1915 89
all 1916
imp 1917 89
+ 1615 252
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 89
imp 1914 1927
imp 1928 89
imp 1929 89
imp 232 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 1361 252
imp 1939 89
imp 1360 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 499 1945
imp 1946 89
imp 506 1947
imp 1948 89
= 1 5
imp 1478 1950
= 1489 17
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1487 1956
imp 1957 89
imp 1483 1958
imp 1959 89
imp 1951 1960
imp 1961 89
imp 1962 721
imp 1949 1963
imp 1938 1964
all 1965
all 1966
all 1967
imp 1911 1968
imp 1851 1969
all 1970
all 1971
imp 1962 191
imp 1949 1973
imp 1938 1974
all 1975
all 1976
all 1977
all 1978
imp 1979 191
all 1980
imp 505 191
imp 1360 1815
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 499 1987
imp 1988 89
imp 1982 1989
imp 1990 89
imp 1991 104
imp 1372 1992
all 1993
all 1994
all 1995
all 1996
= 1343 0
imp 1998 89
imp 1000 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 387 2004
imp 2005 89
imp 394 2006
imp 2007 89
imp 2008 191
all 2009
all 2010
= 1408 0
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 292 2016
imp 2017 89
imp 387 2018
imp 2019 89
imp 394 2020
imp 2021 89
imp 2022 191
all 2023
all 2024
hyp
spec 1980 1 2026
imp 1667 191
= 1440 0
imp 2029 89
imp 1438 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 945 2035
imp 2036 89
imp 2028 2037
imp 2038 89
imp 2039 89
all 2040
imp 2008 89
all 2042
imp 2043 89
spec 1385 0 2026
spec 2044 17 2045
= 127 0
imp 2047 191
= 7 395
imp 2049 89
all 2050
imp 2051 89
* 252 5
+ 2053 1
= 2054 0
imp 2055 89
imp 2052 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 1647 2061
imp 2062 89
imp 2048 2063
imp 2064 89
imp 2065 89
all 2066
spec 2044 112 2045
imp 1478 1406
= 1489 112
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 1487 2074
imp 2075 89
imp 1483 2076
imp 2077 89
imp 2069 2078
imp 2079 89
imp 2080 89
all 2081
imp 393 1387
= 1408 127
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 292 2088
imp 2089 89
imp 387 2090
imp 2091 89
imp 2083 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
spec 1423 5 2026
spec 2097 216 2098
= 252 1
v n11
* 2101 1
v n12
* 2103 1
= 2104 0
imp 1478 191
= 1489 0
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 1487 2111
imp 2112 89
imp 1483 2113
imp 2114 89
imp 2106 2115
imp 2116 89
imp 2117 191
spec 2024 216 2026
spec 2118 1 2119
imp 1478 104
= 169 216
imp 2122 89
all 2123
imp 2124 89
+ 1488 17
= 2126 5
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2125 2131
imp 2132 89
imp 1483 2133
imp 2134 89
imp 2121 2135
imp 2136 89
= 395 0
imp 2138 505
= 304 309
imp 2140 89
all 2141
imp 2142 89
= 7 400
imp 2144 89
all 2145
imp 2146 89
* 309 112
+ 2148 1
= 2149 0
imp 2150 89
imp 2147 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2143 2156
imp 2157 89
imp 2139 2158
imp 2159 89
= 309 0
imp 2161 191
= 304 400
imp 2163 89
all 2164
imp 2165 89
= 7 511
imp 2167 89
all 2168
imp 2169 89
* 400 5
+ 2171 1
= 2172 0
imp 2173 89
imp 2170 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2166 2179
imp 2180 89
imp 2162 2181
imp 2182 89
imp 2183 191
spec 2010 395 2026
spec 2184 17 2185
mp 2160 2186 2026
subst 2137 17 0 2187 2026
mp 2117 2120 2188
refl 1
law 2190
subst 1950 1 0 2189 2191
mul0 2101
law 2193
subst 2105 0 1 2192 2194
= 127 2102
imp 1667 2196
* 1669 5
= 127 2198
imp 505 2199
imp 1667 89
imp 505 89
= 127 2103
imp 191 2203
imp 393 2204
imp 2202 2205
imp 2201 2206
= 127 2101
imp 721 2208
imp 393 2209
imp 2202 2210
imp 2201 2211
= 5 51
= 127 1669
imp 191 2214
imp 2213 2215
imp 2202 2216
imp 2201 2217
= 127 511
imp 721 2219
imp 2213 2220
imp 2202 2221
imp 2201 2222
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2226 89
imp 2212 2227
imp 2228 89
imp 2229 89
imp 2207 2230
imp 2231 89
imp 2232 89
imp 2200 2233
imp 2234 89
imp 2235 89
imp 2197 2236
= 127 252
imp 1478 2238
= 1717 216
imp 2240 89
all 2241
imp 2242 89
+ 1488 252
= 2244 395
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 1483 2251
imp 2252 89
imp 2239 2253
imp 2254 89
imp 1478 1458
= 2126 127
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2125 2261
imp 2262 89
imp 1483 2263
imp 2264 89
imp 2256 2265
imp 2266 89
= 252 0
imp 2138 2268
* 309 395
+ 2270 1
= 2271 511
imp 2272 89
imp 2147 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2143 2278
imp 2279 89
imp 2269 2280
imp 2281 89
imp 2138 1667
* 309 127
+ 2284 1
= 2285 0
imp 2286 89
imp 2147 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2143 2292
imp 2293 89
imp 2283 2294
imp 2295 89
= 169 2103
imp 2297 89
all 2298
imp 2299 89
imp 2300 1876
all 2301
all 2302
s 511
+ 2304 1
s 1669
* 2306 5
s 2307
= 2305 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 511
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
imp 2321 89
imp 2303 2322
imp 2323 89
imp 2324 89
imp 232 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
v n13
= 169 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 1876
all 2339
all 2340
+ 2306 1
s 2101
* 2343 5
s 2344
= 2342 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 1669
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
imp 2358 89
imp 2341 2359
imp 2360 89
imp 2361 89
imp 232 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2161 2047
* 400 252
+ 2372 1
= 2373 0
imp 2374 89
imp 2170 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2166 2380
imp 2381 89
imp 2371 2382
imp 2383 89
imp 2161 1667
* 400 127
+ 2386 1
= 2387 0
imp 2388 89
imp 2170 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2166 2394
imp 2395 89
imp 2385 2396
imp 2397 89
imp 2161 2138
* 400 309
+ 2400 1
= 2401 1669
imp 2402 89
imp 2170 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2166 2408
imp 2409 89
imp 2399 2410
imp 2411 89
= 17 127
imp 1478 2413
= 330 216
imp 2415 89
all 2416
imp 2417 89
+ 1488 112
= 2419 252
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
imp 1483 2426
imp 2427 89
imp 2414 2428
imp 2429 89
= 1 395
imp 1478 2431
= 1489 309
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 1487 2437
imp 2438 89
imp 1483 2439
imp 2440 89
imp 2432 2441
imp 2442 89
* 2103 5
= 1 2444
imp 2047 2445
* 2101 17
= 1 2447
imp 1667 2448
imp 2047 89
= 1 2334
imp 393 2451
imp 505 2452
imp 2201 2453
imp 2450 2454
= 1 2103
imp 2213 2456
imp 505 2457
imp 2201 2458
imp 2450 2459
= 17 51
= 1 2101
imp 393 2462
imp 2461 2463
imp 2201 2464
imp 2450 2465
= 1 1669
imp 2213 2467
imp 2461 2468
imp 2201 2469
imp 2450 2470
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 2460 2475
imp 2476 89
imp 2477 89
imp 2455 2478
imp 2479 89
imp 2480 89
imp 2449 2481
imp 2482 89
imp 2483 89
imp 2446 2484
imp 2485 89
imp 2443 2486
imp 2267 2487
imp 2430 2488
imp 2412 2489
imp 2398 2490
imp 2384 2491
imp 2370 2492
v n14
= 169 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 1876
all 2499
all 2500
+ 2343 1
s 2103
* 2503 5
s 2504
= 2502 2505
imp 2506 89
all 2507
imp 2508 89
* 1 2505
+ 2510 2101
= 17 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2509 2516
imp 2517 89
imp 2518 89
imp 2501 2519
imp 2520 89
imp 2521 89
imp 232 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
= 400 0
imp 2531 2268
= 304 511
imp 2533 89
all 2534
imp 2535 89
= 7 1669
imp 2537 89
all 2538
imp 2539 89
* 511 395
+ 2541 1
= 2542 0
imp 2543 89
imp 2540 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2536 2549
imp 2550 89
imp 2532 2551
imp 2552 89
imp 2531 2047
* 511 252
+ 2555 1
= 2556 0
imp 2557 89
imp 2540 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2536 2563
imp 2564 89
imp 2554 2565
imp 2566 89
imp 2531 2161
* 511 400
+ 2569 1
= 2570 2101
imp 2571 89
imp 2540 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2536 2577
imp 2578 89
imp 2568 2579
imp 2580 89
= 112 252
imp 1478 2582
= 563 216
imp 2584 89
all 2585
imp 2586 89
+ 1488 127
= 2588 395
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 1483 2595
imp 2596 89
imp 2583 2597
imp 2598 89
= 5 127
imp 1478 2600
= 2126 252
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2125 2606
imp 2607 89
imp 1483 2608
imp 2609 89
imp 2601 2610
imp 2611 89
= 1 309
imp 1478 2613
= 1489 400
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 1487 2619
imp 2620 89
imp 1483 2621
imp 2622 89
imp 2614 2623
imp 2624 89
* 2334 5
= 1 2626
imp 2268 2627
* 2103 112
= 1 2629
imp 2047 2630
imp 2268 89
= 1 2494
imp 393 2633
imp 1667 2634
imp 2450 2635
imp 2632 2636
imp 2213 2451
imp 1667 2638
imp 2450 2639
imp 2632 2640
= 112 51
imp 393 2456
imp 2642 2643
imp 2450 2644
imp 2632 2645
imp 2213 2462
imp 2642 2647
imp 2450 2648
imp 2632 2649
imp 2650 89
imp 2646 2651
imp 2652 89
imp 2653 89
imp 2641 2654
imp 2655 89
imp 2656 89
imp 2637 2657
imp 2658 89
imp 2659 89
imp 2631 2660
imp 2661 89
imp 2662 89
imp 2628 2663
imp 2664 89
imp 2625 2665
imp 2612 2666
imp 2599 2667
imp 2581 2668
imp 2567 2669
imp 2553 2670
imp 2530 2671
all 2672
v n15
= 169 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 1876
all 2679
all 2680
+ 2503 1
s 2334
* 2683 5
s 2684
= 2682 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 2103
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2698 89
imp 2681 2699
imp 2700 89
imp 2701 89
imp 232 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
= 511 0
imp 2711 2138
= 304 1669
imp 2713 89
all 2714
imp 2715 89
= 7 2101
imp 2717 89
all 2718
imp 2719 89
* 1669 309
+ 2721 1
= 2722 0
imp 2723 89
imp 2720 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2716 2729
imp 2730 89
imp 2712 2731
imp 2732 89
imp 2711 2268
* 1669 395
+ 2735 1
= 2736 0
imp 2737 89
imp 2720 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2716 2743
imp 2744 89
imp 2734 2745
imp 2746 89
imp 2711 2531
* 1669 511
+ 2749 1
= 2750 2103
imp 2751 89
imp 2720 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2716 2757
imp 2758 89
imp 2748 2759
imp 2760 89
= 17 395
imp 1478 2762
= 2419 309
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2418 2768
imp 2769 89
imp 1483 2770
imp 2771 89
imp 2763 2772
imp 2773 89
= 5 252
imp 1478 2775
= 2126 395
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2125 2781
imp 2782 89
imp 1483 2783
imp 2784 89
imp 2776 2785
imp 2786 89
= 1 400
imp 1478 2788
= 1489 511
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 1487 2794
imp 2795 89
imp 1483 2796
imp 2797 89
imp 2789 2798
imp 2799 89
* 2494 5
= 1 2801
imp 2138 2802
* 2334 17
= 1 2804
imp 2268 2805
imp 2138 89
= 1 2674
imp 393 2808
imp 505 2809
imp 2632 2810
imp 2807 2811
imp 2213 2633
imp 505 2813
imp 2632 2814
imp 2807 2815
imp 2461 2452
imp 2632 2817
imp 2807 2818
imp 2461 2457
imp 2632 2820
imp 2807 2821
imp 2822 89
imp 2819 2823
imp 2824 89
imp 2825 89
imp 2816 2826
imp 2827 89
imp 2828 89
imp 2812 2829
imp 2830 89
imp 2831 89
imp 2806 2832
imp 2833 89
imp 2834 89
imp 2803 2835
imp 2836 89
imp 2800 2837
imp 2787 2838
imp 2774 2839
imp 2761 2840
imp 2747 2841
imp 2733 2842
imp 2710 2843
all 2844
all 2845
v n16
= 169 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 1876
all 2852
all 2853
+ 2683 1
s 2494
* 2856 5
s 2857
= 2855 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 2334
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 2871 89
imp 2854 2872
imp 2873 89
imp 2874 89
imp 232 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
= 1669 0
imp 2884 2161
= 304 2101
imp 2886 89
all 2887
imp 2888 89
= 7 2103
imp 2890 89
all 2891
imp 2892 89
* 2101 400
+ 2894 1
= 2895 0
imp 2896 89
imp 2893 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2889 2902
imp 2903 89
imp 2885 2904
imp 2905 89
imp 2884 2138
* 2101 309
+ 2908 1
= 2909 0
imp 2910 89
imp 2893 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2889 2916
imp 2917 89
imp 2907 2918
imp 2919 89
imp 2884 1667
* 2101 127
+ 2922 1
= 2923 2334
imp 2924 89
imp 2893 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2889 2930
imp 2931 89
imp 2921 2932
imp 2933 89
= 17 309
imp 1478 2935
= 2419 400
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2418 2941
imp 2942 89
imp 1483 2943
imp 2944 89
imp 2936 2945
imp 2946 89
= 5 395
imp 1478 2948
= 2126 309
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2125 2954
imp 2955 89
imp 1483 2956
imp 2957 89
imp 2949 2958
imp 2959 89
imp 1478 1387
= 1489 127
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 1487 2966
imp 2967 89
imp 1483 2968
imp 2969 89
imp 2961 2970
imp 2971 89
* 2674 5
= 1 2973
imp 2161 2974
* 2494 17
= 1 2976
imp 2138 2977
imp 2161 89
= 1 2847
imp 393 2980
imp 505 2981
imp 2807 2982
imp 2979 2983
imp 2213 2808
imp 505 2985
imp 2807 2986
imp 2979 2987
imp 2461 2634
imp 2807 2989
imp 2979 2990
imp 2461 2638
imp 2807 2992
imp 2979 2993
imp 2994 89
imp 2991 2995
imp 2996 89
imp 2997 89
imp 2988 2998
imp 2999 89
imp 3000 89
imp 2984 3001
imp 3002 89
imp 3003 89
imp 2978 3004
imp 3005 89
imp 3006 89
imp 2975 3007
imp 3008 89
imp 2972 3009
imp 2960 3010
imp 2947 3011
imp 2934 3012
imp 2920 3013
imp 2906 3014
imp 2883 3015
all 3016
all 3017
all 3018
v n17
= 169 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 1876
all 3025
all 3026
+ 2856 1
s 2674
* 3029 5
s 3030
= 3028 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 2494
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3027 3045
imp 3046 89
imp 3047 89
imp 232 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 2101 0
imp 3057 2531
= 304 2103
imp 3059 89
all 3060
imp 3061 89
= 7 2334
imp 3063 89
all 3064
imp 3065 89
* 2103 511
+ 3067 1
= 3068 0
imp 3069 89
imp 3066 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3062 3075
imp 3076 89
imp 3058 3077
imp 3078 89
imp 3057 2047
* 2103 252
+ 3081 1
= 3082 0
imp 3083 89
imp 3066 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3062 3089
imp 3090 89
imp 3080 3091
imp 3092 89
imp 3057 1667
* 2103 127
+ 3095 1
= 3096 2494
imp 3097 89
imp 3066 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3062 3103
imp 3104 89
imp 3094 3105
imp 3106 89
= 17 400
imp 1478 3108
= 2419 511
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 2418 3114
imp 3115 89
imp 1483 3116
imp 3117 89
imp 3109 3118
imp 3119 89
* 2847 5
= 1 3121
imp 2531 3122
* 2674 17
= 1 3124
imp 2047 3125
imp 2531 89
= 1 3020
imp 393 3128
imp 505 3129
imp 2450 3130
imp 3127 3131
imp 2213 2980
imp 505 3133
imp 2450 3134
imp 3127 3135
imp 2461 2809
imp 2450 3137
imp 3127 3138
imp 2461 2813
imp 2450 3140
imp 3127 3141
imp 3142 89
imp 3139 3143
imp 3144 89
imp 3145 89
imp 3136 3146
imp 3147 89
imp 3148 89
imp 3132 3149
imp 3150 89
imp 3151 89
imp 3126 3152
imp 3153 89
imp 3154 89
imp 3123 3155
imp 3156 89
imp 2972 3157
imp 2612 3158
imp 3120 3159
imp 3107 3160
imp 3093 3161
imp 3079 3162
imp 3056 3163
all 3164
all 3165
all 3166
all 3167
v n18
= 169 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 1876
all 3174
all 3175
+ 3029 1
s 2847
* 3178 5
s 3179
= 3177 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 2674
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
imp 3193 89
imp 3176 3194
imp 3195 89
imp 3196 89
imp 232 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
= 2103 0
imp 3206 2268
= 304 2334
imp 3208 89
all 3209
imp 3210 89
= 7 2494
imp 3212 89
all 3213
imp 3214 89
* 2334 395
+ 3216 1
= 3217 0
imp 3218 89
imp 3215 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3211 3224
imp 3225 89
imp 3207 3226
imp 3227 89
imp 3206 2047
* 2334 252
+ 3230 1
= 3231 0
imp 3232 89
imp 3215 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3211 3238
imp 3239 89
imp 3229 3240
imp 3241 89
imp 3206 1667
* 2334 127
+ 3244 1
= 3245 2674
imp 3246 89
imp 3215 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3211 3252
imp 3253 89
imp 3243 3254
imp 3255 89
= 17 252
imp 1478 3257
= 2419 395
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 2418 3263
imp 3264 89
imp 1483 3265
imp 3266 89
imp 3258 3267
imp 3268 89
* 3020 5
= 1 3270
imp 2268 3271
* 2847 17
= 1 3273
imp 2047 3274
= 1 3169
imp 393 3276
imp 505 3277
imp 2450 3278
imp 2632 3279
imp 2213 3128
imp 505 3281
imp 2450 3282
imp 2632 3283
imp 2461 2981
imp 2450 3285
imp 2632 3286
imp 2461 2985
imp 2450 3288
imp 2632 3289
imp 3290 89
imp 3287 3291
imp 3292 89
imp 3293 89
imp 3284 3294
imp 3295 89
imp 3296 89
imp 3280 3297
imp 3298 89
imp 3299 89
imp 3275 3300
imp 3301 89
imp 3302 89
imp 3272 3303
imp 3304 89
imp 2972 3305
imp 2612 3306
imp 3269 3307
imp 3256 3308
imp 3242 3309
imp 3228 3310
imp 3205 3311
all 3312
all 3313
all 3314
all 3315
all 3316
v n19
= 169 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 1876
all 3323
all 3324
s 3020
* 3326 5
s 3327
= 2305 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 511
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 3341 89
imp 3325 3342
imp 3343 89
imp 3344 89
imp 232 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
= 2271 0
imp 3354 89
imp 2147 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 2143 3360
imp 3361 89
imp 2269 3362
imp 3363 89
imp 2138 2047
* 309 252
+ 3366 1
= 3367 0
imp 3368 89
imp 2147 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 2143 3374
imp 3375 89
imp 3365 3376
imp 3377 89
= 2285 2847
imp 3379 89
imp 2147 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2143 3385
imp 3386 89
imp 2283 3387
imp 3388 89
* 3169 5
= 1 3390
imp 2268 3391
* 3020 17
= 1 3393
imp 2047 3394
= 1 3318
imp 393 3396
imp 505 3397
imp 2450 3398
imp 2632 3399
imp 2213 3276
imp 505 3401
imp 2450 3402
imp 2632 3403
imp 2461 3129
imp 2450 3405
imp 2632 3406
imp 2461 3133
imp 2450 3408
imp 2632 3409
imp 3410 89
imp 3407 3411
imp 3412 89
imp 3413 89
imp 3404 3414
imp 3415 89
imp 3416 89
imp 3400 3417
imp 3418 89
imp 3419 89
imp 3395 3420
imp 3421 89
imp 3422 89
imp 3392 3423
imp 3424 89
imp 2972 3425
imp 2612 3426
imp 3269 3427
imp 3389 3428
imp 3378 3429
imp 3364 3430
imp 3353 3431
all 3432
all 3433
all 3434
all 3435
all 3436
all 3437
= 2285 3020
imp 3439 89
imp 2147 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 2143 3445
imp 3446 89
imp 2283 3447
imp 3448 89
* 3318 5
= 1 3450
imp 2268 3451
* 3169 17
= 1 3453
imp 2047 3454
v n20
= 1 3456
imp 393 3457
imp 505 3458
imp 2450 3459
imp 2632 3460
imp 2213 3396
imp 505 3462
imp 2450 3463
imp 2632 3464
imp 2461 3277
imp 2450 3466
imp 2632 3467
imp 2461 3281
imp 2450 3469
imp 2632 3470
imp 3471 89
imp 3468 3472
imp 3473 89
imp 3474 89
imp 3465 3475
imp 3476 89
imp 3477 89
imp 3461 3478
imp 3479 89
imp 3480 89
imp 3455 3481
imp 3482 89
imp 3483 89
imp 3452 3484
imp 3485 89
imp 2972 3486
imp 2612 3487
imp 3269 3488
imp 3449 3489
imp 3378 3490
imp 3364 3491
imp 2333 3492
all 3493
all 3494
all 3495
all 3496
all 3497
all 3498
all 3499
spec 3500 309 2026
spec 3438 395 3501
spec 3317 112 3502
spec 3168 17 3503
spec 3019 252 3504
spec 2846 5 3505
spec 2673 1 3506
spec 2493 127 3507
mp 2333 3508 2026
mp 2296 3509 2026
mp 2160 3510 2026
mp 2282 3511 2026
mp 2267 3512 2026
mp 2080 3513 2026
mp 2255 3514 2026
mp 2197 2026 2026
intro 3516
intro 3517
mp 2237 3515 3518
intro 3519
dne 3520
spec 2184 112 2185
mp 2296 3522 2026
mp 1667 3521 3523
subst 2100 2102 0 2195 3524
mp 2047 2026 3525
intro 3526
gen 3527
mp 2082 2099 3528
intro 3529
dne 3530
mp 1667 2026 3531
intro 3532
gen 3533
mp 2082 2099 3534
intro 3535
dne 3536
mp 505 2026 3537
intro 3538
gen 3539
mp 2067 2068 3540
intro 3541
dne 3542
mp 393 2026 3543
intro 3544
gen 3545
mp 2041 2046 3546
intro 3547
dne 3548
intro 3549
intro 3550
intro 3551
gen 3552
gen 3553
gen 3554
gen 3555
mp 1979 2027 3556
intro 3557
gen 3558
gen 3559
gen 3560
gen 3561
gen 3562
intro 3563
imp 393 297
+ 70 0
= 3566 0
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 387 3571
imp 3572 89
imp 387 3573
imp 3574 89
imp 3565 3575
imp 3576 89
= 1460 0
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 1201 3582
imp 3583 89
imp 499 3584
imp 3585 89
imp 506 3586
imp 3587 89
= 1389 0
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 1000 3593
imp 3594 89
imp 499 3595
imp 3596 89
imp 1982 3597
imp 3598 89
imp 3599 104
imp 3588 3600
imp 1667 393
= 169 127
imp 3603 89
all 3604
imp 3605 89
* 127 1
+ 3607 17
= 3608 0
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
imp 945 3615
imp 3616 89
imp 3602 3617
imp 3618 89
+ 3607 5
= 3620 0
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 1360 3625
imp 3626 89
imp 945 3627
imp 3628 89
imp 2028 3629
imp 3630 89
imp 3631 104
imp 3619 3632
all 3633
all 3601
all 3635
spec 1476 0 2026
spec 3636 5 3637
spec 3634 1 3638
spec 3601 0 3639
mp 2022 3640 2026
refl 0
law 3642
intro 3643
mp 3565 2026 3644
mp 387 2026 2026
* 5 0
+ 3647 0
= 3648 0
spec 3568 0 2026
* 17 0
+ 3651 0
= 3652 1
+ 0 0
add0 0
law 3655
+ 1 0
= 3652 3657
mul0 5
law 3659
refl 3648
law 3661
subst 3658 3647 0 3660 3662
subst 3653 3654 0 3656 3663
mp 3649 3650 3664
intro 3665
mp 3570 3646 3666
intro 3667
intro 3668
mp 3574 3645 3669
intro 3670
mp 3577 3641 3671
intro 3672
gen 3673
gen 3674
mp 2025 3564 3675
intro 3676
+ 3651 1
= 3678 0
imp 3679 89
imp 1000 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 387 3685
imp 3686 89
imp 3565 3687
imp 3688 89
= 1361 0
imp 3690 89
imp 1360 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 499 3696
imp 3697 89
imp 506 3698
imp 3699 89
= 1813 0
imp 3701 89
imp 1360 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 499 3707
imp 3708 89
imp 1982 3709
imp 3710 89
imp 3711 104
imp 3700 3712
= 147 0
imp 3714 89
imp 1438 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 945 3720
imp 3721 89
imp 3602 3722
imp 3723 89
imp 2039 104
imp 3724 3725
all 3726
all 3713
all 3728
spec 1996 0 2026
spec 3729 5 3730
spec 3727 1 3731
spec 3713 0 3732
mp 2008 3733 2026
imp 3649 89
imp 387 3735
imp 3736 89
spec 3683 0 2026
mp 3649 3646 3664
intro 3739
mp 3737 3738 3740
intro 3741
intro 3742
mp 3686 3645 3743
intro 3744
mp 3689 3734 3745
intro 3746
gen 3747
gen 3748
mp 2011 3677 3749
intro 3750
mp 1369 2026 2026
intro 3752
intro 3753
mp 1371 2026 3754
intro 3755
dne 3756
= 0 17
imp 3758 89
= 2 112
imp 3760 89
all 3761
imp 3762 89
= 0 1
imp 3764 89
imp 3765 308
imp 97 3766
spec 210 0 2026
spec 3767 17 3768
spec 97 17 2026
mp 3763 3769 3770
subst 191 0 17 2026 3643
mp 505 2026 3772
intro 3773
mp 3759 3771 3774
mp 499 3757 3775
= 147 252
imp 3777 89
imp 1438 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 945 3783
imp 3784 89
imp 3602 3785
mp 3784 2026 2026
intro 3787
intro 3788
mp 3786 2026 3789
intro 3790
dne 3791
= 0 112
imp 3793 89
= 2 127
imp 3795 89
all 3796
imp 3797 89
spec 3767 112 3768
spec 97 112 2026
mp 3798 3799 3800
subst 191 0 112 2026 3643
mp 1667 2026 3802
intro 3803
mp 3794 3801 3804
mp 945 3792 3805
= 112 17
imp 3807 187
+ 1429 5
= 3809 252
imp 3810 89
imp 1069 3811
imp 3812 89
= 330 395
imp 3814 89
all 3815
imp 3816 89
* 252 127
+ 3818 17
= 3819 395
imp 3820 89
imp 3817 3821
imp 3822 89
+ 1563 1
= 3824 395
imp 3825 89
imp 2052 3826
imp 3827 89
= 127 112
imp 3829 1447
imp 3830 89
imp 3828 3831
imp 3823 3832
= 563 309
imp 3834 89
all 3835
imp 3836 89
* 395 252
+ 3838 112
= 3839 309
imp 3840 89
imp 3837 3841
imp 3842 89
= 7 309
imp 3844 89
all 3845
imp 3846 89
* 395 5
+ 3848 1
= 3849 309
imp 3850 89
imp 3847 3851
imp 3852 89
= 252 5
= 112 1
imp 3855 89
imp 3854 3856
imp 3857 89
imp 3853 3858
imp 3843 3859
all 3860
= 330 400
imp 3862 89
all 3863
imp 3864 89
+ 2270 17
= 3866 400
imp 3867 89
imp 3865 3868
imp 3869 89
* 309 5
+ 3871 1
= 3872 400
imp 3873 89
imp 2147 3874
imp 3875 89
= 395 5
imp 3877 1447
imp 3878 89
imp 3876 3879
imp 3870 3880
all 3881
all 3882
= 330 511
imp 3884 89
all 3885
imp 3886 89
* 400 112
+ 3888 17
= 3889 511
imp 3890 89
imp 3887 3891
imp 3892 89
= 2172 511
imp 3894 89
imp 2170 3895
imp 3896 89
imp 3897 1449
imp 3893 3898
all 3899
all 3900
all 3901
= 1430 1669
imp 3903 89
imp 1428 3904
imp 3905 89
= 1440 1669
imp 3907 89
imp 1438 3908
imp 3909 89
imp 3910 1449
imp 3906 3911
all 3912
all 3913
all 3914
all 3915
spec 1456 252 2026
spec 3916 127 3917
spec 3902 112 3918
spec 3883 5 3919
spec 3861 17 3920
spec 3833 1 3921
mp 3813 3922 2026
mp 3780 3923 2026
mp 3807 2026 2026
intro 3925
intro 3926
mp 3808 3924 3927
intro 3928
dne 3929
intro 3930
mp 3777 2026 2026
intro 3932
intro 3933
mp 3779 2026 3934
intro 3935
dne 3936
mp 3777 3931 3937
intro 3938
mp 1438 2026 2026
intro 3940
intro 3941
mp 3779 2026 3942
intro 3943
dne 3944
mp 1438 3939 3945
intro 3946
mp 3780 3947 2026
mp 3807 2026 3948
intro 3949
gen 3950
mp 3782 3806 3951
intro 3952
dne 3953
intro 3954
mp 1362 2026 2026
intro 3956
intro 3957
mp 1364 2026 3958
intro 3959
dne 3960
mp 1362 3955 3961
intro 3962
mp 1360 2026 2026
intro 3964
intro 3965
mp 1364 2026 3966
intro 3967
dne 3968
mp 1360 3963 3969
intro 3970
mp 1365 3971 2026
mp 37 2026 3972
intro 3973
gen 3974
mp 1367 3776 3975
intro 3976
dne 3977
mp 104 2026 3978
intro 3979
mp 1982 2026 2026
intro 3981
intro 3982
mp 1990 2026 3983
intro 3984
dne 3985
mp 505 3986 2026
subst 1950 1 0 3987 2191
mp 506 2026 2026
intro 3989
intro 3990
mp 1371 2026 3991
intro 3992
dne 3993
mp 505 3994 2026
subst 1446 0 1 3988 3995
mp 104 2026 3996
intro 3997
mp 2202 3980 3998
intro 3999
dne 4000
intro 4001
intro 4002
gen 4003
gen 4004
gen 4005
gen 4006
mp 1997 3751 4007
intro 4008
imp 1911 89
all 4010
imp 4011 89
spec 1336 216 2026
spec 4012 1 4013
imp 1890 89
all 4015
imp 4016 89
spec 1341 216 2026
spec 4017 1 4018
= 1343 127
imp 4020 89
imp 1000 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 387 4026
imp 4027 89
imp 394 4028
imp 4029 89
imp 4030 89
all 4031
= 1343 252
imp 4033 89
imp 1000 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 387 4039
imp 4040 89
imp 394 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
spec 1385 17 2026
spec 4046 1 4047
imp 1962 89
all 4049
spec 1423 1 2026
spec 1422 216 4051
= 0 51
= 304 51
imp 4054 89
all 4055
imp 4056 89
imp 308 3765
spec 189 0 2026
spec 4058 51 4059
spec 483 0 2026
mp 4057 4060 4061
= 169 511
imp 4063 89
all 4064
imp 4065 89
imp 4066 1876
all 4067
all 4068
+ 748 1
s 309
* 4071 5
s 4072
= 4070 4073
imp 4074 89
all 4075
imp 4076 89
* 1 4073
+ 4078 395
= 17 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4077 4084
imp 4085 89
imp 4086 89
imp 4069 4087
imp 4088 89
imp 4089 89
imp 232 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
+ 1429 1
= 4099 395
imp 4100 89
imp 1438 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 945 4106
imp 4107 89
imp 1668 4108
imp 4109 89
imp 2080 721
imp 4110 4111
imp 4098 4112
= 169 1669
imp 4114 89
all 4115
imp 4116 89
imp 4117 1876
all 4118
all 4119
+ 4071 1
s 400
* 4122 5
s 4123
= 4121 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 309
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4137 89
imp 4120 4138
imp 4139 89
imp 4140 89
imp 232 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 2047 393
* 252 17
+ 4151 1
= 4152 309
imp 4153 89
imp 2052 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 1647 4159
imp 4160 89
imp 4150 4161
imp 4162 89
imp 4163 1963
imp 4149 4164
all 4165
= 169 2101
imp 4167 89
all 4168
imp 4169 89
imp 4170 1876
all 4171
all 4172
* 2304 5
s 4174
= 1717 4175
imp 4176 89
all 4177
imp 4178 89
* 1 4175
+ 4180 252
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4179 4186
imp 4187 89
imp 4188 89
imp 4173 4189
imp 4190 89
imp 4191 89
imp 232 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
= 1361 400
imp 4201 89
imp 1360 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 499 4207
imp 4208 89
imp 506 4209
imp 4210 89
imp 4211 1963
imp 4200 4212
all 4213
all 4214
imp 1855 1667
imp 2047 1667
= 330 4073
imp 4218 89
all 4219
imp 4220 89
+ 4078 112
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
imp 4229 89
imp 4069 4230
imp 4231 89
imp 4232 89
imp 232 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
= 8 395
imp 4242 89
all 4243
imp 4244 89
= 4070 1861
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4245 4250
imp 4251 89
imp 4252 89
imp 4241 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 1647 4258
imp 1860 4259
imp 4260 89
imp 4217 4261
imp 4262 89
imp 4263 89
imp 4216 4264
imp 4265 89
imp 2268 191
= 304 395
imp 4268 89
all 4269
imp 4270 89
= 8 309
imp 4272 89
all 4273
imp 4274 89
= 4121 1861
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4275 4280
imp 4281 89
imp 4282 89
imp 1890 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4271 4288
imp 1860 4289
imp 4290 89
imp 4267 4291
imp 4292 89
imp 4293 89
imp 1856 4294
imp 4295 89
= 1361 511
imp 4297 89
imp 1360 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 499 4303
imp 4304 89
imp 506 4305
imp 4306 89
imp 4307 1963
imp 1938 4308
all 4309
all 4310
all 4311
imp 4296 4312
imp 2632 4313
spec 1971 127 2026
spec 4314 112 4315
mp 2450 4316 2026
mp 4266 4317 2026
spec 4215 17 4318
spec 4166 5 4319
spec 4113 1 4320
mp 1938 4321 2026
mp 1949 4322 2026
mp 1962 4323 2026
imp 2080 191
imp 4110 4325
imp 4098 4326
imp 4163 1973
imp 4149 4328
all 4329
imp 4211 1973
imp 4200 4331
all 4332
all 4333
imp 4307 1973
imp 1938 4335
all 4336
all 4337
all 4338
spec 4339 112 2026
spec 4334 17 4340
spec 4330 5 4341
spec 4327 1 4342
mp 1938 4343 2026
mp 1949 4344 2026
mp 1962 4345 2026
subst 1950 1 0 4346 2191
subst 3764 1 51 4324 4347
mp 4053 4062 4348
mp 89 2026 4349
intro 4350
gen 4351
mp 4050 4052 4352
intro 4353
dne 4354
mp 89 2026 4355
intro 4356
gen 4357
mp 4032 4048 4358
intro 4359
dne 4360
mp 89 2026 4361
intro 4362
gen 4363
mp 4016 4019 4364
intro 4365
dne 4366
mp 89 2026 4367
intro 4368
gen 4369
mp 4011 4014 4370
intro 4371
dne 4372
intro 4373
dne 4374
intro 4375
gen 4376
mp 1981 4009 4377
intro 4378
spec 1501 1 2026
imp 451 1446
imp 121 4381
spec 214 5 2026
spec 4382 51 4383
imp 303 89
imp 1253 89
imp 4386 1296
spec 490 51 2026
spec 4387 5 4388
= 1717 252
imp 4390 89
all 4391
imp 4392 89
spec 181 127 2026
* 112 216
+ 4395 1
= 4396 252
imp 4397 89
all 4398
imp 4399 89
= 1717 4395
imp 4401 89
all 4402
imp 4403 89
* 127 216
= 4070 4405
imp 4406 89
all 4407
imp 4408 89
+ 4405 1
= 4410 5
imp 4411 89
all 4412
imp 4413 89
= 4070 5
imp 4415 89
all 4416
imp 4417 89
imp 4414 4418
imp 4409 4419
= 4121 17
imp 4421 89
all 4422
imp 4423 89
= 4121 5
imp 4425 89
all 4426
imp 4427 89
imp 108 4428
imp 4424 4429
all 4430
* 17 216
spec 125 420 2026
spec 4431 4432 4433
spec 4420 127 4434
* 216 17
* 216 112
= 4437 1
+ 17 17
= 1 4395
= 4395 1
+ 51 51
* 17 4442
* 112 4442
= 4444 1
* 17 51
+ 4446 4446
* 112 51
+ 4448 4448
= 4449 1
+ 17 4446
+ 112 4448
= 4452 113
spec 53 17 2026
refl 4451
law 4455
subst 4453 4446 17 4454 4456
+ 1 4448
= 4449 4458
refl 4447
law 4460
subst 4459 4446 17 4454 4461
subst 4450 4451 4439 4457 4462
* 112 304
+ 4448 882
= 4464 4465
* 127 8
+ 1439 3607
= 4467 4468
all 4469
spec 74 17 2026
spec 4470 51 4471
spec 4466 51 4472
subst 4445 4447 4439 4463 4473
= 4395 882
= 1 4442
= 4442 1
+ 51 0
s 4478
= 4479 193
add0 51
law 4481
refl 4479
law 4483
subst 4480 4478 51 4482 4484
addS 51 0
law 4486
subst 4477 4479 216 4485 4487
refl 4442
law 4489
subst 4476 4442 216 4488 4490
refl 4432
law 4492
subst 4475 216 4442 4491 4493
subst 4441 4443 4439 4474 4494
subst 4440 4432 4439 4495 4493
* 4442 17
* 4442 112
= 4498 1
* 51 17
+ 4500 4500
* 51 112
+ 4502 4502
= 4503 1
+ 17 4500
+ 112 4502
= 4506 113
spec 56 17 2026
refl 4505
law 4509
subst 4507 4500 17 4508 4510
+ 1 4502
= 4503 4512
refl 4501
law 4514
subst 4513 4500 17 4508 4515
subst 4504 4505 4439 4511 4516
* 4442 1
+ 55 55
= 4518 4519
+ 51 5
* 4521 1
+ 55 59
= 4522 4523
all 4524
spec 80 51 2026
spec 4525 51 4526
spec 4520 17 4527
subst 4499 4501 4439 4517 4528
= 4437 798
refl 4436
law 4531
subst 4530 216 4442 4491 4532
subst 4438 4497 4439 4529 4533
subst 4438 4439 4432 4496 4534
= 1 4437
subst 4536 4436 4439 4534 4532
subst 4441 4439 4436 4537 4495
= 169 4122
imp 4539 89
all 4540
imp 4541 89
imp 4542 1876
all 4543
all 4544
* 252 216
s 4546
+ 4547 1
s 748
* 4549 5
s 4550
= 4548 4551
imp 4552 89
all 4553
imp 4554 89
* 1 4551
+ 4556 4546
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4555 4562
imp 4563 89
imp 4564 89
imp 4545 4565
imp 4566 89
imp 4567 89
imp 232 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 563 420
imp 4577 89
all 4578
imp 4579 89
imp 1855 2047
imp 2268 2047
= 330 4124
imp 4583 89
all 4584
imp 4585 89
+ 4129 112
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
imp 4594 89
imp 4120 4595
imp 4596 89
imp 4597 89
imp 232 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 4283
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4271 4611
imp 1860 4612
imp 4613 89
imp 4582 4614
imp 4615 89
imp 4616 89
imp 4581 4617
imp 4618 89
= 1717 531
imp 4620 89
all 4621
imp 4622 89
= 169 2304
imp 4624 89
all 4625
imp 4626 89
imp 4627 1876
all 4628
all 4629
s 4071
* 4631 5
s 4632
= 330 4633
imp 4634 89
all 4635
imp 4636 89
* 1 4633
+ 4638 112
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4637 4644
imp 4645 89
imp 4646 89
imp 4630 4647
imp 4648 89
imp 4649 89
imp 232 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 4418
imp 4623 4659
imp 4619 4660
imp 1860 4661
imp 1855 2268
= 330 4175
imp 4664 89
all 4665
imp 4666 89
+ 4180 112
= 17 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4667 4673
imp 4674 89
imp 4675 89
imp 4173 4676
imp 4677 89
imp 4678 89
imp 232 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
= 8 400
imp 4688 89
all 4689
imp 4690 89
+ 4122 1
= 4692 1861
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4691 4697
imp 4698 89
imp 4699 89
imp 4687 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 2143 4705
imp 1860 4706
imp 4707 89
imp 2269 4708
imp 4709 89
imp 4710 89
imp 4663 4711
imp 4712 89
= 4070 17
imp 4714 89
all 4715
imp 4716 89
imp 1890 4428
imp 4717 4718
imp 4713 4719
imp 1860 4720
all 4721
imp 1855 505
imp 2161 505
imp 1914 1701
imp 4725 89
imp 4726 89
imp 232 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
= 8 511
imp 4736 89
all 4737
imp 4738 89
= 2305 1861
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4739 4744
imp 4745 89
imp 4746 89
imp 4735 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 2166 4752
imp 1860 4753
imp 4754 89
imp 4724 4755
imp 4756 89
imp 4757 89
imp 4723 4758
imp 4759 89
= 4692 5
imp 4761 89
all 4762
imp 4763 89
imp 1890 4764
imp 1742 4765
imp 4760 4766
imp 1860 4767
all 4768
all 4769
= 1717 1861
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 1716 4775
imp 4776 89
imp 4777 89
imp 4735 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 945 4783
imp 1860 4784
imp 4785 89
imp 1668 4786
imp 4787 89
imp 4788 89
imp 4723 4789
imp 4790 89
imp 1890 1746
imp 1742 4792
imp 4791 4793
imp 1860 4794
all 4795
all 4796
all 4797
spec 1770 216 2026
spec 4798 127 4799
spec 4770 112 4800
spec 4722 329 4801
spec 4662 4432 4802
spec 92 216 2026
mp 1860 4803 4804
mp 4266 4805 2026
spec 92 329 2026
mp 4580 4806 4807
s 4395
+ 4809 1
= 4810 4633
imp 4811 89
all 4812
imp 4813 89
+ 4638 4395
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 89
imp 4630 4823
imp 4824 89
imp 4825 89
imp 232 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4241 4834
imp 752 1876
all 4836
all 4837
= 4810 758
imp 4839 89
all 4840
imp 4841 89
+ 763 4395
= 17 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 89
imp 4838 4851
imp 4852 89
imp 4853 89
imp 232 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 1890 4862
all 4863
spec 1248 216 2026
spec 4864 112 4865
spec 4835 17 4866
mp 1938 4867 2026
mp 4576 4808 4868
subst 4418 4432 4436 4538 4869
subst 4418 4436 4432 4535 4870
mp 4404 4435 4871
imp 303 4400
imp 4400 303
imp 4874 89
imp 4873 4875
= 1440 395
imp 4877 89
all 4878
imp 4879 89
imp 451 4880
imp 4880 451
imp 4882 89
imp 4881 4883
imp 4884 89
imp 4110 4885
imp 945 4886
= 2054 309
imp 4888 89
all 4889
imp 4890 89
imp 204 4891
imp 4891 204
imp 4893 89
imp 4892 4894
imp 4895 89
imp 4163 4896
imp 1647 4897
all 4898
= 1813 400
imp 4900 89
all 4901
imp 4902 89
imp 204 4903
imp 4903 204
imp 4905 89
imp 4904 4906
imp 4907 89
imp 4211 4908
imp 499 4909
all 4910
all 4911
spec 1827 127 2026
spec 4912 17 4913
spec 4899 5 4914
spec 4887 216 4915
imp 4241 308
imp 1890 308
all 4918
spec 835 216 2026
spec 483 51 2026
mp 1483 4920 4921
spec 4919 112 4922
spec 4917 17 4923
mp 1938 4924 2026
mp 499 4916 4925
mp 1949 4926 2026
mp 4873 2026 2026
intro 4928
intro 4929
mp 4876 4927 4930
intro 4931
dne 4932
mp 303 4933 2026
mp 4400 4872 4934
mp 4393 4394 4935
intro 4936
mp 4385 4389 4937
mp 296 4384 4938
+ 4448 1
= 4940 252
imp 4941 89
all 4942
imp 4943 89
imp 387 4944
imp 4944 387
imp 4946 89
imp 4945 4947
spec 4887 51 4915
mp 499 4949 4925
mp 1949 4950 2026
mp 4946 2026 2026
intro 4952
intro 4953
mp 4948 4951 4954
intro 4955
dne 4956
= 113 252
imp 4958 89
all 4959
imp 4960 89
= 4940 112
imp 4962 89
all 4963
imp 4964 89
* 127 51
+ 4966 1
= 4967 127
imp 4968 89
all 4969
imp 4970 89
= 4967 5
imp 4972 89
all 4973
imp 4974 89
imp 1117 4975
imp 4971 4976
* 252 51
+ 4978 1
= 4979 17
imp 4980 89
all 4981
imp 4982 89
= 4979 5
imp 4984 89
all 4985
imp 4986 89
imp 108 4987
imp 4983 4988
all 4989
spec 125 4446 2026
spec 4990 17 4991
spec 4977 127 4992
= 4446 17
= 4448 1
imp 4995 4975
spec 110 4446 2026
spec 4996 17 4997
mp 4994 4998 4454
mp 4965 4993 4999
= 1661 252
imp 5001 89
all 5002
imp 5003 89
= 128 395
imp 5005 89
all 5006
imp 5007 89
+ 395 1
= 5009 5
imp 5010 89
all 5011
imp 5012 89
imp 5013 1117
imp 5008 5014
= 1661 17
imp 5016 89
all 5017
imp 5018 89
= 1661 5
imp 5020 89
all 5021
imp 5022 89
imp 108 5023
imp 5019 5024
all 5025
spec 125 17 2026
spec 5026 127 5027
spec 5015 127 5028
= 128 127
imp 5030 89
all 5031
imp 5032 89
imp 4241 4245
imp 5004 5034
imp 4619 5035
imp 4271 5036
= 25 395
imp 5038 89
all 5039
imp 5040 89
imp 1890 4275
imp 5041 5042
imp 4713 5043
imp 2143 5044
all 5045
imp 1890 4691
imp 956 5047
imp 4760 5048
imp 2166 5049
all 5050
all 5051
imp 1890 562
imp 956 5053
imp 4791 5054
imp 945 5055
all 5056
all 5057
all 5058
spec 1849 216 2026
spec 5059 127 5060
spec 5052 112 5061
spec 5046 112 5062
spec 5037 17 5063
= 0 127
imp 5065 89
= 2 252
imp 5067 89
all 5068
imp 5069 89
spec 3767 127 3768
spec 97 127 2026
mp 5070 5071 5072
subst 191 0 127 2026 3643
mp 2047 2026 5074
intro 5075
mp 5066 5073 5076
mp 1647 5064 5077
mp 4266 5078 2026
spec 92 112 2026
mp 5033 5079 5080
mp 1938 5081 2026
mp 4961 5029 5082
= 127 127
imp 2100 5013
spec 110 127 2026
spec 5085 127 5086
refl 127
law 5088
mp 5084 5087 5089
mp 5004 5083 5090
mp 4961 5000 5091
mp 4944 4957 5092
mp 387 4939 5093
subst 2137 5 51 5094 2026
mp 1500 4380 5095
intro 5096
intro 5097
intro 5098
gen 5099
gen 5100
gen 5101
intro 5102
intro 5103
gen 5104
gen 5105
mp 1972 4379 5106
intro 5107
imp 1665 89
= 217 395
imp 5110 89
all 5111
imp 5112 89
= 5009 51
imp 5114 89
all 5115
imp 5116 89
imp 5117 1667
* 5 2101
s 5119
+ 5120 1
= 5121 258
imp 5122 89
all 5123
imp 5124 89
+ 263 5119
= 127 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 251 5133
imp 4066 5134
all 5135
all 5136
imp 5137 4230
imp 5138 89
imp 5139 89
imp 232 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
= 4070 310
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 4245 5153
imp 5154 89
imp 5155 89
imp 5148 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 1647 5161
imp 5113 5162
imp 5163 89
imp 4217 5164
imp 5165 89
imp 5166 89
imp 5118 5167
imp 5168 89
= 113 127
imp 5170 89
all 5171
imp 5172 89
imp 510 1685
all 5174
all 5175
imp 5176 547
imp 5177 89
imp 5178 89
imp 232 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 1716
imp 5173 5188
imp 5169 5189
imp 1647 5190
imp 5113 5191
= 217 309
imp 5193 89
all 5194
imp 5195 89
+ 309 1
= 5197 51
imp 5198 89
all 5199
imp 5200 89
imp 5201 2047
* 5 2103
s 5203
+ 5204 1
= 5205 258
imp 5206 89
all 5207
imp 5208 89
+ 263 5203
= 127 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 251 5217
imp 4117 5218
all 5219
all 5220
imp 5221 4595
imp 5222 89
imp 5223 89
imp 232 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
= 4121 401
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 4275 5237
imp 5238 89
imp 5239 89
imp 5232 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 4271 5245
imp 5196 5246
imp 5247 89
imp 4582 5248
imp 5249 89
imp 5250 89
imp 5202 5251
imp 5252 89
= 25 252
imp 5254 89
all 5255
imp 5256 89
imp 399 5134
all 5258
all 5259
imp 5260 436
imp 5261 89
imp 5262 89
imp 232 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 4245
imp 5257 5272
imp 5253 5273
imp 4271 5274
imp 5196 5275
all 5276
= 217 400
imp 5278 89
all 5279
imp 5280 89
+ 400 1
= 5282 51
imp 5283 89
all 5284
imp 5285 89
imp 5286 505
* 5 2334
s 5288
+ 5289 1
= 5290 258
imp 5291 89
all 5292
imp 5293 89
+ 263 5288
= 127 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5294 5300
imp 5301 89
imp 251 5302
imp 1605 5303
all 5304
all 5305
imp 5306 1701
imp 5307 89
imp 5308 89
imp 232 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
= 4692 512
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 4691 5322
imp 5323 89
imp 5324 89
imp 5317 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 2143 5330
imp 5281 5331
imp 5332 89
imp 2139 5333
imp 5334 89
imp 5335 89
imp 5287 5336
imp 5337 89
imp 399 5218
all 5339
all 5340
imp 5341 436
imp 5342 89
imp 5343 89
imp 232 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 4275
imp 956 5353
imp 5338 5354
imp 2143 5355
imp 5281 5356
all 5357
all 5358
= 217 511
imp 5360 89
all 5361
imp 5362 89
+ 511 1
= 5364 51
imp 5365 89
all 5366
imp 5367 89
imp 5368 505
* 5 2494
s 5370
+ 5371 1
= 5372 258
imp 5373 89
all 5374
imp 5375 89
+ 263 5370
= 127 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5376 5382
imp 5383 89
imp 251 5384
imp 1605 5385
all 5386
all 5387
imp 5388 1701
imp 5389 89
imp 5390 89
imp 232 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
= 1717 1670
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 1716 5404
imp 5405 89
imp 5406 89
imp 5399 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 945 5412
imp 5363 5413
imp 5414 89
imp 1668 5415
imp 5416 89
imp 5417 89
imp 5369 5418
imp 5419 89
imp 399 5303
all 5421
all 5422
imp 5423 436
imp 5424 89
imp 5425 89
imp 232 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 562
imp 956 5435
imp 5420 5436
imp 945 5437
imp 5363 5438
all 5439
all 5440
all 5441
spec 1837 127 2026
spec 5442 112 5443
spec 5359 17 5444
spec 5277 5 5445
spec 5192 1 5446
imp 5013 89
imp 5448 2052
spec 486 127 2026
spec 5449 51 5450
mp 5109 5451 2026
mp 1660 5447 5452
mp 945 5453 2026
mp 1738 5454 2026
mp 956 5455 2026
mp 1554 5456 2026
mp 562 2026 5457
intro 5458
imp 236 527
all 5460
all 5461
imp 5462 343
imp 5463 89
imp 5464 89
imp 232 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 236 1685
all 5474
all 5475
imp 5476 343
imp 5477 89
imp 5478 89
imp 232 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 721
spec 723 127 2026
spec 5488 1 5489
imp 1069 1685
all 5491
all 5492
* 329 5
s 5494
= 563 5495
imp 5496 89
all 5497
imp 5498 89
* 1 5495
+ 5500 127
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
imp 5508 89
imp 5493 5509
imp 5510 89
imp 5511 89
imp 232 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
= 25 0
imp 5521 89
all 5522
imp 5523 89
spec 1839 5 2026
imp 5117 191
imp 5271 5156
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 1647 5531
imp 5113 5532
imp 5533 89
imp 2048 5534
imp 5535 89
imp 5536 89
imp 5526 5537
imp 5538 89
imp 5539 191
imp 5117 5540
imp 5201 191
= 330 401
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 451 5547
imp 5548 89
imp 5549 89
imp 5352 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 387 5555
imp 5196 5556
imp 5557 89
imp 394 5558
imp 5559 89
imp 5560 89
imp 5542 5561
imp 5562 89
imp 5563 191
imp 5201 5564
all 5565
spec 1844 127 2026
spec 5566 112 5567
spec 5541 17 5568
mp 1665 5569 2026
mp 1738 5570 2026
subst 121 17 0 5571 2026
mp 5524 5525 5572
subst 5520 5 0 5573 2026
mp 5473 5490 5574
subst 1950 1 51 5575 2191
subst 1716 51 1 5576 2026
mp 562 2026 5577
intro 5578
mp 5109 5459 5579
intro 5580
dne 5581
intro 5582
intro 5583
intro 5584
intro 5585
gen 5586
gen 5587
gen 5588
gen 5589
gen 5590
mp 1850 5108 5591
intro 5592
mp 392 2026 2026
intro 5594
intro 5595
mp 472 2026 5596
intro 5597
dne 5598
mp 391 5599 2026
intro 5600
intro 5601
gen 5602
gen 5603
gen 5604
mp 1845 5593 5605
intro 5606
spec 214 1 2026
spec 213 0 5608
mp 1306 5609 2026
spec 97 1 2026
mp 97 5610 5611
intro 5612
gen 5613
mp 1840 5607 5614
intro 5615
imp 5539 5531
imp 1647 5617
imp 5113 5618
imp 5563 5555
imp 387 5620
imp 5196 5621
all 5622
spec 478 127 2026
spec 5623 112 5624
spec 5619 17 5625
mp 1660 5626 2026
mp 945 5627 2026
mp 1738 5628 2026
= 128 17
imp 5630 89
all 5631
imp 5632 89
imp 108 1117
imp 5633 5634
all 5635
spec 125 5 2026
spec 5636 1 5637
spec 123 127 5638
imp 5176 1523
imp 5640 89
imp 5641 89
imp 232 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
= 128 252
imp 5651 89
all 5652
imp 5653 89
imp 1605 5134
all 5655
all 5656
imp 5657 1927
imp 5658 89
imp 5659 89
imp 232 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5148 121
imp 5668 5669
imp 5654 5670
imp 2143 5671
= 1661 395
imp 5673 89
all 5674
imp 5675 89
imp 4066 5218
all 5677
all 5678
= 563 4073
imp 5680 89
all 5681
imp 5682 89
+ 4078 127
= 17 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5683 5689
imp 5690 89
imp 5691 89
imp 5679 5692
imp 5693 89
imp 5694 89
imp 232 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5232 108
imp 5703 5704
imp 5676 5705
imp 2166 5706
all 5707
= 5009 112
imp 5709 89
all 5710
imp 5711 89
imp 4117 5303
all 5713
all 5714
= 563 4124
imp 5716 89
all 5717
imp 5718 89
+ 4129 127
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5719 5725
imp 5726 89
imp 5727 89
imp 5715 5728
imp 5729 89
imp 5730 89
imp 232 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 510 5303
all 5740
all 5741
imp 5742 547
imp 5743 89
imp 5744 89
imp 232 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 108
imp 5739 5754
imp 5712 5755
imp 2536 5756
all 5757
all 5758
imp 5388 1624
imp 5760 89
imp 5761 89
imp 232 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 510 5385
all 5771
all 5772
imp 5773 547
imp 5774 89
imp 5775 89
imp 232 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 108
imp 5770 5785
imp 132 5786
imp 2716 5787
all 5788
all 5789
all 5790
spec 1655 252 2026
spec 5791 17 5792
spec 5759 112 5793
spec 5708 5 5794
spec 5672 1 5795
imp 1253 308
imp 1483 5797
imp 108 308
imp 387 5799
all 5800
spec 125 51 2026
spec 5801 216 5802
spec 5798 252 5803
spec 102 51 2026
mp 1483 5804 5805
mp 5113 5806 2026
mp 4271 5796 5807
mp 5173 5808 2026
mp 5650 5809 2026
mp 1712 5810 2026
mp 108 5639 5811
mp 1716 5812 2026
intro 5813
mp 1721 2026 2026
intro 5815
intro 5816
mp 1723 2026 5817
intro 5818
dne 5819
mp 1721 5814 5820
intro 5821
mp 1716 2026 2026
intro 5823
intro 5824
mp 1723 2026 5825
intro 5826
dne 5827
mp 1716 5822 5828
intro 5829
mp 1724 2026 2026
intro 5831
intro 5832
mp 1726 2026 5833
intro 5834
dne 5835
mp 1724 5830 5836
intro 5837
mp 1712 2026 2026
intro 5839
intro 5840
mp 1726 2026 5841
intro 5842
dne 5843
mp 1712 5838 5844
intro 5845
mp 1727 5846 2026
mp 5257 2026 5847
intro 5848
gen 5849
mp 1729 5629 5850
intro 5851
dne 5852
intro 5853
intro 5854
intro 5855
intro 5856
intro 5857
gen 5858
gen 5859
gen 5860
gen 5861
gen 5862
mp 1838 5616 5863
intro 5864
all 1363
imp 5866 89
= 1813 934
imp 5868 89
all 5869
imp 5870 89
= 147 1429
imp 5872 89
all 5873
imp 5874 89
= 4099 5
imp 5876 89
all 5877
imp 5878 89
= 147 5
imp 5880 89
all 5881
imp 5882 89
imp 5879 5883
imp 5875 5884
= 3824 17
imp 5886 89
all 5887
imp 5888 89
= 3824 5
imp 5890 89
all 5891
imp 5892 89
imp 108 5893
imp 5889 5894
all 5895
spec 125 70 2026
spec 5896 69 5897
spec 5885 112 5898
= 113 112
imp 5900 89
all 5901
imp 5902 89
= 147 1439
imp 5904 89
all 5905
imp 5906 89
imp 108 5907
imp 5033 5908
= 4152 2053
imp 5910 89
all 5911
imp 5912 89
imp 108 5913
imp 5004 5914
all 5915
* 395 17
+ 5917 1
= 5918 148
imp 5919 89
all 5920
imp 5921 89
imp 108 5922
imp 5712 5923
all 5924
all 5925
spec 157 17 2026
spec 5926 17 5927
spec 5916 1 5928
spec 5909 5 5929
spec 92 17 2026
mp 5903 5930 5931
mp 204 5932 2026
mp 5871 5899 5933
imp 1444 89
all 5935
imp 5936 89
imp 945 5937
imp 5938 89
imp 2028 5939
imp 5940 89
all 1442
imp 5942 89
imp 5941 5943
= 1343 395
imp 5945 89
imp 1000 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 387 5951
imp 5952 89
imp 394 5953
imp 5954 89
all 5946
imp 5956 89
imp 5955 5957
all 5958
spec 1789 112 2026
spec 5959 17 5960
spec 5944 5 5961
mp 1372 5962 2026
mp 5867 5934 5963
intro 5964
mp 1818 2026 5965
= 563 127
imp 5967 89
all 5968
imp 5969 89
spec 181 112 2026
= 563 148
imp 5972 89
all 5973
imp 5974 89
= 1717 146
imp 5976 89
all 5977
imp 5978 89
= 1717 5
imp 5980 89
all 5981
imp 5982 89
imp 5883 5983
imp 5979 5984
imp 108 4418
imp 4717 5986
all 5987
spec 125 329 2026
spec 5988 70 5989
spec 5985 112 5990
* 112 168
+ 5992 1
= 5993 148
imp 5994 89
all 5995
imp 5996 89
= 563 5992
imp 5998 89
all 5999
imp 6000 89
* 127 329
= 1717 6002
imp 6003 89
all 6004
imp 6005 89
+ 6002 1
= 6007 5
imp 6008 89
all 6009
imp 6010 89
imp 6011 5983
imp 6006 6012
spec 5988 1803 5989
spec 6013 70 6014
* 127 6
= 1717 6016
imp 6017 89
all 6018
imp 6019 89
imp 5941 6020
imp 945 6021
= 4070 1803
imp 6023 89
all 6024
imp 6025 89
imp 5955 6026
imp 387 6027
all 6028
spec 1811 112 2026
spec 6029 17 6030
spec 6022 5 6031
mp 499 6032 2026
mp 1372 6033 2026
mp 6001 6015 6034
= 330 5
imp 6036 89
all 6037
imp 6038 89
= 6007 1439
imp 6040 89
all 6041
imp 6042 89
imp 6039 6043
imp 5033 6044
spec 5916 6 5928
spec 6045 1 6046
mp 5903 6047 5931
imp 204 89
spec 486 1 2026
spec 485 5 6050
mp 6049 6051 2026
mp 186 6048 6052
mp 5997 6035 6053
mp 5975 5991 6054
mp 1817 6055 2026
mp 5970 5971 6056
intro 6057
dne 6058
intro 6059
mp 1819 5966 6060
intro 6061
intro 6062
intro 6063
gen 6064
gen 6065
gen 6066
gen 6067
mp 1828 5865 6068
intro 6069
mp 1378 2026 2026
intro 6071
intro 6072
mp 1380 2026 6073
intro 6074
dne 6075
mp 387 6076 2026
+ 5 934
s 6078
+ 6079 1
= 6080 5992
imp 6081 89
all 6082
imp 6083 89
= 563 6079
imp 6085 89
all 6086
imp 6087 89
+ 17 1429
s 6089
= 1717 6090
imp 6091 89
all 6092
imp 6093 89
+ 6090 1
= 6095 5
imp 6096 89
all 6097
imp 6098 89
imp 6099 5983
imp 6094 6100
+ 1 69
s 6102
spec 5988 6103 5989
spec 6101 1803 6104
= 329 6103
= 420 1
imp 6107 5983
spec 110 329 2026
spec 6108 6103 6109
= 420 193
= 127 1
= 1020 1
+ 1 1307
= 1 6078
= 6078 8
= 882 798
spec 66 17 2026
spec 6117 5 6118
refl 6102
law 6120
subst 6116 69 1307 6119 6121
subst 6115 6102 6114 6122 6121
+ 1307 1
* 17 112
+ 6125 1
+ 1 6125
= 6126 6127
spec 15 1307 2026
spec 6128 1 6129
= 1020 13
refl 1343
law 6132
subst 6131 69 1307 6119 6133
subst 6113 6124 6114 6130 6134
subst 6113 6114 6102 6123 6135
= 1 1020
subst 6137 1343 112 2026 6133
subst 6112 1343 6102 6136 6138
refl 329
law 6140
subst 6111 112 6102 6139 6141
mp 6106 6110 6142
mp 6088 6105 6143
+ 112 934
+ 6145 1
= 6146 5992
imp 6147 89
all 6148
imp 6149 89
= 6080 6145
imp 6151 89
all 6152
imp 6153 89
+ 127 1429
= 6095 6155
imp 6156 89
all 6157
imp 6158 89
+ 6155 1
= 6160 5
imp 6161 89
all 6162
imp 6163 89
imp 6164 6099
imp 6159 6165
+ 112 3818
s 6167
+ 6168 1
= 6169 17
imp 6170 89
all 6171
imp 6172 89
= 6169 5
imp 6174 89
all 6175
imp 6176 89
imp 108 6177
imp 6173 6178
all 6179
+ 17 69
spec 125 6103 2026
spec 6180 6181 6182
spec 6166 1803 6183
= 1361 934
imp 6185 89
all 6186
imp 6187 89
+ 127 5
= 6095 6189
imp 6190 89
all 6191
imp 6192 89
imp 5879 6193
imp 3606 6194
+ 112 17
s 6196
+ 6197 1
= 6198 1037
imp 6199 89
all 6200
imp 6201 89
imp 108 6202
imp 1428 6203
all 6204
spec 1801 1 2026
spec 1800 17 6206
spec 6205 69 6207
spec 6195 69 6208
mp 1000 6209 2026
spec 92 69 2026
mp 6188 6210 6211
mp 6154 6184 6212
= 6181 1803
= 6145 1
imp 6215 6164
spec 110 6181 2026
spec 6216 1803 6217
+ 1307 17
= 1 5992
= 5992 1
* 17 4521
+ 51 17
* 112 6223
= 6224 1
+ 17 1307
+ 1 112
= 113 6227
spec 15 17 2026
spec 6228 1307 6229
+ 4446 69
+ 4448 934
= 6232 1
= 6145 113
refl 6181
law 6235
subst 6234 69 1307 6119 6236
+ 1 934
= 6232 6238
refl 6231
law 6240
subst 6239 4446 17 4454 6241
subst 6233 6181 6226 6237 6242
spec 4466 5 4472
subst 6225 6231 6226 6243 6244
subst 6225 6226 6219 6230 6245
= 5992 882
= 168 1
+ 5 51
= 25 42
spec 15 5 2026
spec 6250 51 6251
+ 17 51
= 1 6253
= 6253 1
+ 5 0
s 6256
+ 17 0
s 6258
= 6259 193
add0 5
law 6261
refl 6257
law 6263
subst 6260 6256 5 6262 6264
addS 5 0
law 6266
subst 6255 6257 6 6265 6267
refl 6249
law 6269
subst 6254 6249 6 6268 6270
subst 6248 6249 4521 6252 6271
refl 1803
law 6273
subst 6247 6 4521 6272 6274
subst 6221 6222 6219 6246 6275
subst 6220 1803 6219 6276 6274
subst 6215 6226 6219 6230 6237
subst 6215 6219 1803 6277 6278
mp 6214 6218 6279
mp 6150 6213 6280
mp 6084 6144 6281
intro 6282
mp 1344 2026 2026
intro 6284
intro 6285
mp 1346 2026 6286
intro 6287
dne 6288
mp 1344 6283 6289
intro 6290
mp 1000 2026 2026
intro 6292
intro 6293
mp 1346 2026 6294
intro 6295
dne 6296
mp 1000 6291 6297
intro 6298
mp 1347 6299 2026
mp 6001 2026 6300
intro 6301
gen 6302
mp 1349 6077 6303
intro 6304
dne 6305
intro 6306
intro 6307
gen 6308
gen 6309
gen 6310
mp 1812 6070 6311
intro 6312
+ 420 17
+ 6314 1
= 6315 135
imp 6316 89
all 6317
imp 6318 89
= 1792 6314
imp 6320 89
all 6321
imp 6322 89
+ 252 112
s 6324
+ 6325 1
+ 531 112
= 6326 6327
imp 6328 89
all 6329
imp 6330 89
+ 6327 1
= 6332 5
imp 6333 89
all 6334
imp 6335 89
= 6326 5
imp 6337 89
all 6338
imp 6339 89
imp 6336 6340
imp 6331 6341
+ 1567 1
= 6343 17
imp 6344 89
all 6345
imp 6346 89
= 6343 5
imp 6348 89
all 6349
imp 6350 89
imp 108 6351
imp 6347 6352
all 6353
+ 329 5
s 135
spec 125 6356 2026
spec 6354 6355 6357
spec 6342 25 6358
= 6356 6355
= 1791 1
imp 6361 6340
spec 110 6356 2026
spec 6362 6355 6363
= 1 6314
s 128
= 563 6366
spec 11 112 2026
spec 6367 5 6368
refl 6355
law 6370
subst 6365 6355 6356 6369 6371
mp 6360 6364 6372
mp 6323 6359 6373
= 1717 127
imp 6375 89
all 6376
imp 6377 89
= 6332 6189
imp 6379 89
all 6380
imp 6381 89
imp 121 6382
imp 6378 6383
= 4070 252
imp 6385 89
all 6386
imp 6387 89
+ 748 17
+ 6389 1
= 6390 1037
imp 6391 89
all 6392
imp 6393 89
imp 108 6394
imp 6388 6395
all 6396
= 4121 112
imp 6398 89
all 6399
imp 6400 89
+ 4071 17
+ 6402 1
= 6403 135
imp 6404 89
all 6405
imp 6406 89
imp 108 6407
imp 6401 6408
all 6409
all 6410
spec 144 329 2026
spec 6411 17 6412
spec 6397 5 6413
spec 6384 1 6414
mp 840 6415 2026
mp 108 6416 2026
mp 6319 6374 6417
intro 6418
intro 6419
gen 6420
gen 6421
gen 6422
gen 6423
mp 1802 6313 6424
intro 6425
imp 1400 89
all 6427
= 1 127
imp 393 6429
= 1408 252
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 292 6435
imp 6436 89
imp 387 6437
imp 6438 89
imp 6430 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
spec 1423 17 2026
spec 6444 5 6445
spec 1363 1 2026
= 4099 252
imp 6448 89
imp 1438 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 945 6454
imp 6455 89
imp 1668 6456
imp 6457 89
imp 1667 6429
= 3620 252
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 1360 6464
imp 6465 89
imp 945 6466
imp 6467 89
imp 6459 6468
imp 6469 89
imp 6470 1362
imp 6458 6471
= 4152 395
imp 6473 89
imp 2052 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 1647 6479
imp 6480 89
imp 4150 6481
imp 6482 89
= 1 252
imp 2047 6484
* 252 1
+ 6486 5
= 6487 395
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 1438 6492
imp 6493 89
imp 1647 6494
imp 6495 89
imp 6485 6496
imp 6497 89
imp 6498 1441
imp 6483 6499
all 6500
= 1361 309
imp 6502 89
imp 1360 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 499 6508
imp 6509 89
imp 506 6510
imp 6511 89
imp 505 2431
= 1389 309
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 1000 6518
imp 6519 89
imp 499 6520
imp 6521 89
imp 6513 6522
imp 6523 89
imp 6524 5945
imp 6512 6525
all 6526
all 6527
spec 1783 112 2026
spec 6528 17 6529
spec 6501 5 6530
spec 6472 1 6531
mp 1372 6532 2026
mp 1400 6533 2026
mp 1344 6447 6534
intro 6535
mp 5867 2026 6536
intro 6537
gen 6538
mp 6428 6446 6539
intro 6540
dne 6541
intro 6542
gen 6543
gen 6544
gen 6545
mp 1790 6426 6546
intro 6547
imp 6470 1365
imp 6458 6549
imp 945 6550
imp 6498 1444
imp 6483 6552
imp 1647 6553
all 6554
imp 6524 5948
imp 6512 6556
imp 499 6557
all 6558
all 6559
spec 1777 112 2026
spec 6560 17 6561
spec 6555 5 6562
spec 6551 1 6563
mp 499 6564 3775
mp 1372 6565 2026
mp 1400 6566 2026
mp 1346 6567 6286
intro 6568
dne 6569
mp 1344 2026 6570
intro 6571
mp 1388 2026 2026
intro 6573
intro 6574
mp 1399 2026 6575
intro 6576
dne 6577
mp 505 6578 2026
spec 3 1 2026
= 934 1
* 0 5
spec 49 5 2026
* 1 17
= 934 6584
refl 69
law 6586
subst 6585 17 0 2026 6587
subst 6581 6582 0 6583 6588
subst 6131 69 0 6589 6133
subst 6113 2 1 6580 6590
subst 6113 1 112 6579 6591
mp 1344 2026 6592
intro 6593
mp 2202 6572 6594
intro 6595
dne 6596
intro 6597
intro 6598
gen 6599
gen 6600
gen 6601
gen 6602
mp 1784 6548 6603
intro 6604
mp 499 3757 2026
= 1020 127
imp 6607 89
imp 3606 6608
imp 6609 89
= 3608 252
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 3606 6615
imp 6616 89
imp 1428 6612
imp 6618 89
+ 3818 1
= 6620 395
imp 6621 89
imp 2052 6622
imp 6623 89
= 5 17
imp 6625 89
imp 3855 6626
= 2054 395
imp 6628 89
imp 2052 6629
imp 6630 89
= 127 5
imp 6632 1447
imp 6633 89
imp 6631 6634
imp 3823 6635
spec 3861 1 3920
spec 6636 17 6637
mp 3813 6638 2026
mp 6619 6639 2026
mp 6625 2026 2026
intro 6641
intro 6642
mp 6627 6640 6643
intro 6644
dne 6645
subst 6624 5 17 6646 2026
intro 6647
mp 1428 2026 2026
mp 6611 6649 2026
intro 6650
mp 6619 6648 6651
mp 1434 2026 6652
intro 6653
gen 6654
mp 6613 2026 6655
intro 6656
dne 6657
intro 6658
mp 6614 2026 2026
intro 6660
intro 6661
mp 6616 2026 6662
intro 6663
dne 6664
mp 6614 6659 6665
intro 6666
mp 3606 2026 2026
intro 6668
intro 6669
mp 6616 2026 6670
intro 6671
dne 6672
mp 3606 6667 6673
intro 6674
imp 1667 2600
imp 945 6617
imp 6677 89
imp 6676 6678
mp 6677 2026 2026
intro 6680
intro 6681
mp 6679 2026 6682
intro 6683
dne 6684
mp 945 6685 2026
mp 6617 6675 6686
intro 6687
mp 1362 6688 3961
intro 6689
mp 1360 6690 3969
intro 6691
mp 1365 6692 2026
mp 6610 2026 6693
intro 6694
gen 6695
mp 1367 6606 6696
intro 6697
dne 6698
intro 6699
intro 6700
intro 6701
gen 6702
gen 6703
gen 6704
gen 6705
mp 1778 6605 6706
intro 6707
imp 562 89
spec 485 112 6050
= 330 112
imp 6711 89
all 6712
imp 6713 89
spec 181 17 2026
imp 121 1746
imp 840 6716
= 1717 17
imp 6718 89
all 6719
imp 6720 89
imp 108 5983
imp 6721 6722
all 6723
spec 125 168 2026
spec 6724 5 6725
spec 6717 17 6726
mp 1742 6727 2026
imp 1716 5173
imp 5187 6729
imp 5169 6730
imp 5113 6731
imp 4245 5257
imp 5271 6733
imp 5253 6734
imp 5196 6735
all 6736
imp 4275 956
imp 5352 6738
imp 5338 6739
imp 5281 6740
all 6741
all 6742
imp 5434 1757
imp 5420 6744
imp 5363 6745
all 6746
all 6747
all 6748
spec 1764 127 2026
spec 6749 112 6750
spec 6743 17 6751
spec 6737 5 6752
spec 6732 1 6753
mp 1660 6754 2026
mp 1738 6755 2026
mp 1554 6756 2026
mp 562 6757 2026
mp 956 6728 6758
mp 6714 6715 6759
intro 6760
mp 6709 6710 6761
intro 6762
intro 6763
intro 6764
intro 6765
gen 6766
gen 6767
gen 6768
gen 6769
gen 6770
mp 1771 6708 6771
intro 6772
imp 1742 89
imp 1746 89
imp 6775 562
spec 490 17 2026
spec 6776 5 6777
spec 5988 1 5989
spec 6723 112 6779
imp 5187 5983
imp 840 6781
imp 5169 6782
imp 1647 6783
imp 5113 6784
imp 5271 4418
imp 6721 6786
imp 5253 6787
imp 4271 6788
imp 5196 6789
all 6790
imp 5352 4428
imp 1742 6792
imp 5338 6793
imp 2143 6794
imp 5281 6795
all 6796
all 6797
imp 5434 1746
imp 1742 6799
imp 5420 6800
imp 945 6801
imp 5363 6802
all 6803
all 6804
all 6805
spec 1755 127 2026
spec 6806 112 6807
spec 6798 17 6808
spec 6791 5 6809
spec 6785 1 6810
mp 1660 6811 2026
spec 5801 1 5802
spec 5800 112 6813
imp 5187 308
imp 5271 308
all 6816
spec 835 127 2026
spec 5798 127 5803
mp 1483 6819 5805
mp 1660 6820 2026
mp 1647 6818 6821
spec 6817 5 6822
spec 6815 1 6823
mp 1554 6824 2026
mp 308 6814 6825
mp 562 6826 2026
mp 945 6812 6827
mp 1738 6828 2026
mp 1742 6829 2026
mp 1554 6830 2026
mp 1746 6780 6831
mp 562 6832 2026
mp 5970 5971 6833
intro 6834
mp 6774 6778 6835
intro 6836
intro 6837
intro 6838
intro 6839
gen 6840
gen 6841
gen 6842
gen 6843
gen 6844
mp 1765 6773 6845
intro 6846
+ 691 1
= 6848 17
imp 6849 89
all 6850
imp 6851 89
* 17 309
= 4070 6853
imp 6854 89
all 6855
imp 6856 89
+ 6853 1
= 6858 5
imp 6859 89
all 6860
imp 6861 89
imp 6862 4418
imp 6857 6863
* 1 252
spec 4431 6865 4433
spec 6864 5 6866
mp 1721 6867 2026
imp 4542 1685
all 6869
all 6870
* 112 400
s 6872
+ 6873 1
= 6874 4551
imp 6875 89
all 6876
imp 6877 89
+ 4556 6872
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 89
imp 6871 6887
imp 6888 89
imp 6889 89
imp 232 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 4627 5134
all 6899
all 6900
* 127 511
s 6902
+ 6903 1
= 6904 4633
imp 6905 89
all 6906
imp 6907 89
+ 4638 6902
= 17 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
imp 6916 89
imp 6901 6917
imp 6918 89
imp 6919 89
imp 232 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 5657 1701
imp 6929 89
imp 6930 89
imp 232 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 6862
imp 6928 6940
imp 6378 6941
imp 2143 6942
= 169 2306
imp 6944 89
all 6945
imp 6946 89
imp 6947 5218
all 6948
all 6949
s 4122
* 6951 5
s 6952
= 563 6953
imp 6954 89
all 6955
imp 6956 89
* 1 6953
+ 6958 127
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6957 6964
imp 6965 89
imp 6966 89
imp 6950 6967
imp 6968 89
imp 6969 89
imp 232 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 5679 4230
imp 6979 89
imp 6980 89
imp 232 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 108
imp 6978 6990
imp 6388 6991
imp 2166 6992
all 6993
= 169 2343
imp 6995 89
all 6996
imp 6997 89
imp 6998 5303
all 6999
all 7000
s 2304
* 7002 5
s 7003
= 563 7004
imp 7005 89
all 7006
imp 7007 89
* 1 7004
+ 7009 127
= 17 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 7008 7015
imp 7016 89
imp 7017 89
imp 7001 7018
imp 7019 89
imp 7020 89
imp 232 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 5754
imp 6401 7030
imp 2536 7031
all 7032
all 7033
spec 5791 329 5792
spec 7034 17 7035
spec 6994 6865 7036
spec 6943 5 7037
mp 4271 7038 5807
mp 840 7039 2026
* 112 511
s 7041
+ 7042 1
= 7043 4633
imp 7044 89
all 7045
imp 7046 89
+ 4638 7041
= 17 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7047 7053
imp 7054 89
imp 7055 89
imp 6901 7056
imp 7057 89
imp 7058 89
imp 232 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 5148 7067
imp 752 5218
all 7069
all 7070
* 112 1669
s 7072
+ 7073 1
= 7074 758
imp 7075 89
all 7076
imp 7077 89
+ 763 7072
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
imp 7071 7087
imp 7088 89
imp 7089 89
imp 232 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 5352 7098
all 7099
spec 1248 252 2026
spec 7100 112 7101
spec 7068 1 7102
mp 1712 7103 2026
mp 6898 7040 7104
mp 5650 7105 2026
mp 6852 6868 7106
intro 7107
mp 1721 7108 5820
intro 7109
mp 1716 7110 5828
intro 7111
mp 1724 7112 5836
intro 7113
mp 1712 7114 5844
intro 7115
mp 1727 7116 2026
mp 6721 2026 7117
intro 7118
gen 7119
mp 1729 5629 7120
intro 7121
dne 7122
intro 7123
intro 7124
intro 7125
intro 7126
intro 7127
gen 7128
gen 7129
gen 7130
gen 7131
gen 7132
mp 1756 6847 7133
intro 7134
= 882 5
imp 7136 89
all 7137
imp 7138 89
imp 192 121
imp 7139 7140
spec 1509 5 2026
spec 7141 1 7142
= 1661 127
imp 7144 89
all 7145
imp 7146 89
imp 4066 1685
all 7148
all 7149
= 1717 4073
imp 7151 89
all 7152
imp 7153 89
+ 4078 252
= 17 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7154 7160
imp 7161 89
imp 7162 89
imp 7150 7163
imp 7164 89
imp 7165 89
imp 232 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 1712 7139
imp 7174 7175
imp 7147 7176
= 5009 252
imp 7178 89
all 7179
imp 7180 89
imp 4117 5134
all 7182
all 7183
imp 7184 5728
imp 7185 89
imp 7186 89
imp 232 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 5148 1506
imp 7195 7196
imp 7181 7197
all 7198
= 5197 112
imp 7200 89
all 7201
imp 7202 89
imp 4170 5218
all 7204
all 7205
= 563 4175
imp 7207 89
all 7208
imp 7209 89
+ 4180 127
= 17 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7210 7216
imp 7217 89
imp 7218 89
imp 7206 7219
imp 7220 89
imp 7221 89
imp 232 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 510 5218
all 7231
all 7232
imp 7233 547
imp 7234 89
imp 7235 89
imp 232 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 1506
imp 7230 7245
imp 7203 7246
all 7247
all 7248
imp 5306 1624
imp 7250 89
imp 7251 89
imp 232 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 5753 1506
imp 7260 7261
imp 132 7262
all 7263
all 7264
all 7265
spec 1642 127 2026
spec 7266 112 7267
spec 7249 17 7268
spec 7199 5 7269
spec 7177 1 7270
mp 132 7271 2026
mp 1635 7272 2026
mp 558 7273 2026
mp 1506 7143 7274
spec 4058 1 4059
imp 1712 308
mp 1647 6818 2026
spec 6817 17 7278
spec 7277 1 7279
mp 558 7280 2026
mp 308 7276 7281
subst 1950 1 0 2026 2191
mp 3764 7282 7283
intro 7284
mp 192 7275 7285
intro 7286
intro 7287
intro 7288
intro 7289
gen 7290
gen 7291
gen 7292
gen 7293
gen 7294
mp 1656 7135 7295
intro 7296
imp 5271 89
all 7298
imp 5352 89
all 7300
imp 7301 89
spec 1341 252 2026
spec 7302 1 7303
= 3607 112
imp 7305 89
all 7306
imp 7307 89
= 6486 5
imp 7309 89
all 7310
imp 7311 89
imp 5137 7163
imp 7313 89
imp 7314 89
imp 232 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
* 395 112
s 7324
+ 7325 1
= 7326 4073
imp 7327 89
all 7328
imp 7329 89
+ 4078 7324
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7330 7336
imp 7337 89
imp 7338 89
imp 5137 7339
imp 7340 89
imp 7341 89
imp 232 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
s 2284
+ 7351 1
= 7352 4124
imp 7353 89
all 7354
imp 7355 89
+ 4129 2284
= 17 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 7356 7362
imp 7363 89
imp 7364 89
imp 5221 7365
imp 7366 89
imp 7367 89
imp 232 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
= 1439 1
imp 5232 7377
imp 7376 7378
imp 4170 5303
all 7380
all 7381
imp 7382 7219
imp 7383 89
imp 7384 89
imp 232 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7382 4676
imp 7394 89
imp 7395 89
imp 232 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 104
imp 7393 7405
all 7406
imp 5773 1523
imp 7408 89
imp 7409 89
imp 232 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 5784 104
imp 7418 7419
all 7420
all 7421
spec 1539 395 2026
spec 7422 127 7423
spec 7407 882 7424
spec 7379 17 7425
imp 1069 5218
all 7427
all 7428
= 7352 5495
imp 7430 89
all 7431
imp 7432 89
+ 5500 2284
= 17 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 7441 89
imp 7429 7442
imp 7443 89
imp 7444 89
imp 232 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
+ 2101 309
= 169 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 5218
all 7459
all 7460
s 2148
+ 7462 1
+ 511 252
s 7464
* 7465 5
s 7466
= 7463 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 2148
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
imp 7480 89
imp 7461 7481
imp 7482 89
imp 7483 89
imp 232 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7244 7492
+ 2103 395
= 169 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 5303
all 7499
all 7500
s 3888
+ 7502 1
+ 1669 127
s 7504
* 7505 5
s 7506
= 7503 7507
imp 7508 89
all 7509
imp 7510 89
* 1 7507
+ 7512 3888
= 17 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7511 7518
imp 7519 89
imp 7520 89
imp 7501 7521
imp 7522 89
imp 7523 89
imp 232 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 5434 7532
all 7533
= 4070 4124
imp 7535 89
all 7536
imp 7537 89
+ 4129 395
= 17 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7538 7544
imp 7545 89
imp 7546 89
imp 7184 7547
imp 7548 89
imp 7549 89
imp 232 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7206 4676
imp 7559 89
imp 7560 89
imp 232 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 399 5385
all 7570
all 7571
imp 7572 436
imp 7573 89
imp 7574 89
imp 232 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
+ 2334 395
= 169 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 5385
all 7589
all 7590
+ 2101 127
s 7592
* 7593 5
s 7594
= 1565 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 1563
= 17 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
imp 7608 89
imp 7591 7609
imp 7610 89
imp 7611 89
imp 232 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7583 7620
all 7621
all 7622
imp 7569 7623
* 5 2674
s 7625
+ 7626 1
= 7627 258
imp 7628 89
all 7629
imp 7630 89
+ 263 7625
= 127 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
imp 251 7639
imp 399 7640
all 7641
all 7642
imp 7643 436
imp 7644 89
imp 7645 89
imp 232 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 1559 7640
all 7655
all 7656
imp 7657 1583
imp 7658 89
imp 7659 89
imp 232 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7654 7668
all 7669
all 7670
imp 5434 7671
all 7672
spec 1600 395 2026
spec 7673 252 7674
spec 7624 112 7675
mp 7558 7676 2026
spec 7534 5 7677
spec 7493 1 7678
mp 5271 7679 2026
subst 7453 1037 127 2026 7680
mp 7350 7426 7681
mp 7323 7682 2026
= 882 882
= 3607 1439
imp 7685 89
spec 7686 1 2026
refl 882
law 7688
mp 7684 7687 7689
intro 7690
subst 7312 882 17 7683 7691
mp 7308 2026 7692
intro 7693
gen 7694
mp 7299 7304 7695
intro 7696
dne 7697
mp 886 2026 7698
intro 7699
gen 7700
mp 131 2026 7701
intro 7702
dne 7703
intro 7704
intro 7705
intro 7706
gen 7707
gen 7708
gen 7709
gen 7710
gen 7711
mp 1643 7297 7712
intro 7713
imp 752 527
all 7715
all 7716
imp 7717 772
imp 7718 89
imp 7719 89
imp 232 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
+ 400 748
= 169 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 527
all 7734
all 7735
+ 395 420
s 7737
* 7738 5
s 7739
= 1565 7740
imp 7741 89
all 7742
imp 7743 89
* 1 7740
+ 7745 1563
= 17 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7744 7751
imp 7752 89
imp 7753 89
imp 7736 7754
imp 7755 89
imp 7756 89
imp 232 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7728 7765
all 7766
imp 1596 7767
all 7768
imp 236 416
all 7770
all 7771
imp 7772 343
imp 7773 89
imp 7774 89
imp 232 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
+ 309 0
= 169 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 416
all 7789
all 7790
s 1429
+ 7792 1
+ 252 0
s 7794
* 7795 5
s 7796
= 7793 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 1429
= 17 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
imp 7810 89
imp 7791 7811
imp 7812 89
imp 7813 89
imp 232 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7783 7822
all 7823
ind 1596
+ 400 0
= 169 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 527
all 7831
all 7832
+ 395 0
s 7834
* 7835 5
s 7836
= 330 7837
imp 7838 89
all 7839
imp 7840 89
* 1 7837
+ 7842 112
= 17 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7841 7848
imp 7849 89
imp 7850 89
imp 7833 7851
imp 7852 89
imp 7853 89
imp 232 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
= 1 69
= 70 17
imp 5473 721
spec 723 112 2026
spec 7865 1 7866
mp 7783 7867 2026
subst 1950 1 51 7868 2191
spec 53 5 2026
subst 7864 51 1 7869 7870
refl 59
law 7872
subst 7863 59 5 7871 7873
imp 1069 527
all 7875
all 7876
= 1717 5495
imp 7878 89
all 7879
imp 7880 89
+ 5500 252
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 7889 89
imp 7877 7890
imp 7891 89
imp 7892 89
imp 232 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
+ 112 0
= 1 7902
add0 17
law 7904
refl 6258
law 7906
subst 7903 6258 17 7905 7907
subst 7901 17 6258 7908 2026
subst 7862 5 59 7874 7909
intro 7910
gen 7911
mp 7824 7825 7912
= 5 6865
imp 7914 89
imp 5187 7915
imp 7916 89
imp 7917 89
all 7918
= 169 4071
imp 7920 89
all 7921
imp 7922 89
imp 7923 1685
all 7924
all 7925
s 531
* 7927 5
s 7928
= 330 7929
imp 7930 89
all 7931
imp 7932 89
* 1 7929
+ 7934 112
= 17 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7933 7940
imp 7941 89
imp 7942 89
imp 7926 7943
imp 7944 89
imp 7945 89
imp 232 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
* 1 395
= 5 7955
imp 7956 89
imp 6939 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7954 7962
imp 752 5134
all 7964
all 7965
imp 7966 772
imp 7967 89
imp 7968 89
imp 232 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
* 1 309
= 5 7978
imp 7979 89
imp 7244 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7977 7985
all 7986
spec 808 127 2026
spec 7987 5 7988
spec 7963 1 7989
mp 7728 7990 2026
+ 511 4071
= 169 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 1685
all 7997
all 7998
* 395 127
s 8000
+ 8001 1
+ 309 531
s 8003
* 8004 5
s 8005
= 8002 8006
imp 8007 89
all 8008
imp 8009 89
* 1 8006
+ 8011 8000
= 17 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8010 8017
imp 8018 89
imp 8019 89
imp 7999 8020
imp 8021 89
imp 8022 89
imp 232 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
+ 1669 4122
= 169 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 5134
all 8037
all 8038
s 7729
* 8040 5
s 8041
= 330 8042
imp 8043 89
all 8044
imp 8045 89
* 1 8042
+ 8047 112
= 17 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8046 8053
imp 8054 89
imp 8055 89
imp 8039 8056
imp 8057 89
imp 8058 89
imp 232 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
* 882 252
* 1439 395
= 8069 1
* 112 6865
* 127 691
= 8072 3607
refl 5
law 8074
subst 1406 5 6865 2026 8075
refl 8071
law 8077
subst 8073 6865 5 8076 8078
* 1 1219
= 1 8072
= 8072 1
* 798 252
* 452 1
* 5 3607
= 8084 8085
spec 86 1 2026
spec 85 112 8087
spec 8086 252 8088
= 8069 7955
* 1 127
= 3607 8091
spec 66 112 2026
spec 8092 1 8093
refl 8068
law 8095
subst 8090 882 798 8094 8096
= 1 8069
* 1439 1
* 127 59
= 8099 8100
* 2053 1
* 252 59
= 8102 8103
all 8104
spec 86 112 2026
spec 8105 1 8106
spec 8101 252 8107
subst 8098 8068 8071 8108 8096
subst 8082 8068 8083 8097 8109
subst 8082 8083 8080 8089 8110
subst 8081 8071 8080 8111 8078
subst 8070 8083 8080 8089 8097
subst 8070 8080 8071 8112 8113
subst 8070 8071 148 8079 8114
imp 1069 5134
all 8116
all 8117
* 2284 511
s 8119
+ 8120 1
= 8121 5495
imp 8122 89
all 8123
imp 8124 89
+ 5500 8119
= 17 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8125 8131
imp 8132 89
imp 8133 89
imp 8118 8134
imp 8135 89
imp 8136 89
imp 232 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
+ 127 168
= 6325 1
+ 17 127
+ 51 8148
+ 252 329
= 1 8150
= 8150 1
+ 127 6223
+ 51 112
+ 252 8154
= 8155 1
+ 51 133
+ 51 6324
= 8158 304
+ 1 252
= 1661 8160
spec 15 127 2026
spec 8161 17 8162
refl 8157
law 8164
subst 8159 133 8148 8163 8165
+ 252 304
+ 51 1661
= 8167 8168
+ 395 8
+ 5 5009
= 8170 8171
all 8172
spec 34 127 2026
spec 8173 51 8174
spec 8169 17 8175
subst 8156 8157 8149 8166 8176
= 8150 1661
= 329 1
spec 6228 51 6229
+ 112 51
= 1 8181
= 8181 1
s 7902
= 8184 193
refl 6259
law 8186
subst 8185 6258 17 7905 8187
addS 17 0
law 8189
subst 8183 6259 168 8188 8190
refl 6253
law 8192
subst 8182 6253 168 8191 8193
subst 8179 6253 6223 8180 8194
refl 8146
law 8196
subst 8178 168 6223 8195 8197
subst 8152 8153 8149 8177 8198
subst 8151 8146 8149 8199 8197
+ 8148 51
+ 112 252
+ 8202 51
= 8203 1
+ 51 127
+ 17 8205
+ 112 304
+ 51 113
= 8207 8208
+ 127 8
+ 5 128
= 8210 8211
all 8212
spec 34 17 2026
spec 8213 51 8214
spec 8209 127 8215
+ 127 51
+ 17 8217
+ 252 51
+ 112 8219
= 8220 113
spec 8161 51 8162
refl 8218
law 8223
subst 8221 8217 8205 8222 8224
+ 8202 1
+ 112 1661
= 8226 8227
+ 6189 1
= 8229 8210
all 8230
spec 23 17 2026
spec 8231 127 8232
spec 8228 51 8233
subst 8204 8218 8206 8225 8234
subst 8204 8206 8149 8216 8235
s 8148
= 1 8203
+ 8148 0
s 8239
+ 8202 0
s 8241
= 8242 193
add0 8148
law 8244
refl 8240
law 8246
subst 8243 8239 8148 8245 8247
addS 8148 0
law 8249
subst 8204 8240 8237 8248 8250
refl 8201
law 8252
subst 8238 8201 8237 8251 8253
= 6325 193
refl 1791
law 8256
subst 8255 133 8148 8163 8257
subst 8147 8237 8201 8254 8258
subst 8147 8201 8149 8236 8259
subst 8147 8149 8146 8200 8260
+ 511 309
= 169 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 1685
all 8267
all 8268
+ 309 252
s 8270
* 8271 5
s 8272
= 7326 8273
imp 8274 89
all 8275
imp 8276 89
* 1 8273
+ 8278 7324
= 17 8279
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
imp 8277 8284
imp 8285 89
imp 8286 89
imp 8269 8287
imp 8288 89
imp 8289 89
imp 232 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
+ 1669 400
= 169 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 5134
all 8304
all 8305
s 1555
* 8307 5
s 8308
= 330 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 112
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
imp 8322 89
imp 8306 8323
imp 8324 89
imp 8325 89
imp 232 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
s 8299
= 169 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 5134
all 8340
all 8341
s 8307
* 8343 5
s 8344
= 7043 8345
imp 8346 89
all 8347
imp 8348 89
* 1 8345
+ 8350 7041
= 17 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8349 8356
imp 8357 89
imp 8358 89
imp 8342 8359
imp 8360 89
imp 8361 89
imp 232 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8334 8370
spec 7100 133 7101
spec 8371 882 8372
= 7463 8309
imp 8374 89
all 8375
imp 8376 89
+ 8314 2148
= 17 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8377 8383
imp 8384 89
imp 8385 89
imp 8306 8386
imp 8387 89
imp 8388 89
imp 232 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 6939 8397
spec 8398 1 2026
mp 5187 8399 2026
mp 8298 8373 8400
subst 8145 1791 8146 8261 8401
subst 8067 8068 148 8115 8402
intro 8403
mp 7914 2026 2026
intro 8405
intro 8406
mp 7916 2026 8407
intro 8408
dne 8409
mp 7914 8404 8410
intro 8411
mp 5187 2026 2026
intro 8413
intro 8414
mp 7916 2026 8415
intro 8416
dne 8417
mp 5187 8412 8418
intro 8419
mp 7917 8420 2026
mp 8031 2026 8421
intro 8422
gen 8423
mp 7919 7991 8424
intro 8425
dne 8426
intro 8427
gen 8428
intro 8429
gen 8430
mp 7769 7913 8431
intro 8432
gen 8433
gen 8434
gen 8435
mp 1601 7714 8436
intro 8437
imp 7923 416
all 8439
all 8440
= 563 7929
imp 8442 89
all 8443
imp 8444 89
+ 7934 127
= 17 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8445 8451
imp 8452 89
imp 8453 89
imp 8441 8454
imp 8455 89
imp 8456 89
imp 232 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8441 7943
imp 8466 89
imp 8467 89
imp 232 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 104
imp 8465 8477
all 8478
all 8479
imp 1538 8480
all 8481
= 563 219
imp 8483 89
all 8484
imp 8485 89
+ 224 127
= 17 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
imp 8494 89
imp 328 8495
imp 8496 89
imp 8497 89
imp 232 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 354 104
imp 8506 8507
all 8508
all 8509
ind 1538
imp 7783 721
spec 723 17 2026
spec 8512 1 8513
mp 354 8514 2026
subst 1950 1 51 8515 2191
spec 8512 5 8513
mp 8506 8517 2026
subst 1446 51 1 8516 8518
intro 8519
intro 8520
gen 8521
gen 8522
mp 8510 8511 8523
imp 1608 1701
imp 8525 89
imp 8526 89
imp 232 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
= 17 8091
imp 8536 89
imp 8535 8537
imp 8538 89
imp 8539 89
all 8540
imp 4542 527
all 8542
all 8543
= 330 4551
imp 8545 89
all 8546
imp 8547 89
+ 4556 112
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 89
imp 8544 8557
imp 8558 89
imp 8559 89
imp 232 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 7150 4230
imp 8569 89
imp 8570 89
imp 232 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 7915
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8568 8584
imp 752 1685
all 8586
all 8587
imp 8588 772
imp 8589 89
imp 8590 89
imp 232 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 510 5134
all 8600
all 8601
imp 8602 547
imp 8603 89
imp 8604 89
imp 232 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 7957
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8599 8618
all 8619
spec 808 112 2026
spec 8620 17 8621
spec 8585 5 8622
mp 8465 8623 2026
= 17 6865
imp 8625 89
imp 8579 8626
imp 8627 89
imp 8628 89
all 8629
= 563 4551
imp 8631 89
all 8632
imp 8633 89
+ 4556 127
= 17 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8634 8640
imp 8641 89
imp 8642 89
imp 8544 8643
imp 8644 89
imp 8645 89
imp 232 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 4627 1685
all 8655
all 8656
imp 8657 4647
imp 8658 89
imp 8659 89
imp 232 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 7184 4595
imp 8669 89
imp 8670 89
imp 232 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 7957
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8668 8684
spec 7987 112 7988
spec 8685 5 8686
mp 8654 8687 2026
* 17 395
= 8689 1
mp 8625 2026 2026
intro 8691
intro 8692
mp 8627 2026 8693
intro 8694
dne 8695
refl 17
law 8697
subst 1387 17 6865 8696 8698
= 8689 7955
imp 7150 5692
imp 8701 89
imp 8702 89
imp 232 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
= 1717 4124
imp 8712 89
all 8713
imp 8714 89
+ 4129 252
= 17 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 8723 89
imp 7184 8724
imp 8725 89
imp 8726 89
imp 232 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8679 1446
imp 8735 8736
imp 7569 104
imp 7230 8738
all 8739
spec 8740 5 2026
spec 8737 1 8741
= 112 253
imp 8743 89
imp 8711 8744
mp 8711 2026 2026
intro 8746
intro 8747
mp 8745 2026 8748
intro 8749
dne 8750
mp 8711 8742 8751
mp 8579 2026 2026
intro 8753
intro 8754
mp 8627 2026 8755
intro 8756
dne 8757
mp 8579 8752 8758
refl 253
law 8760
subst 8700 5 1 8759 8761
subst 8690 6865 17 8699 8762
mp 8743 2026 2026
intro 8764
intro 8765
mp 8745 2026 8766
intro 8767
dne 8768
subst 6112 253 17 8763 8769
mp 3807 2026 8770
intro 8771
gen 8772
mp 8630 8688 8773
intro 8774
dne 8775
mp 37 2026 8776
intro 8777
gen 8778
mp 8541 8624 8779
intro 8780
dne 8781
intro 8782
intro 8783
gen 8784
gen 8785
intro 8786
gen 8787
mp 8482 8524 8788
gen 8789
mp 1540 8438 8790
intro 8791
= 1813 17
imp 8793 89
all 8794
imp 8795 89
= 113 148
imp 8797 89
all 8798
imp 8799 89
= 128 146
imp 8801 89
all 8802
imp 8803 89
imp 5883 1117
imp 8804 8805
spec 5026 70 5027
spec 8806 5 8807
= 128 1439
imp 8809 89
all 8810
imp 8811 89
imp 308 8812
spec 903 17 2026
spec 8813 1 8814
spec 3767 1 3768
mp 97 8816 5611
subst 191 0 1 2026 3643
mp 191 2026 8818
intro 8819
mp 3765 8817 8820
mp 308 8815 8821
mp 8800 8808 8822
= 148 1
imp 8824 5883
spec 110 70 2026
spec 8825 5 8826
mp 1503 8827 2026
mp 8796 8823 8828
intro 8829
mul0 17
law 8831
= 148 882
refl 70
law 8834
subst 8833 1 0 2026 8835
subst 8824 3651 0 8832 8836
= 1 148
subst 8838 70 5 2026 8835
subst 1446 70 0 8837 8839
mp 393 2026 8840
intro 8841
mp 192 8830 8842
mp 117 2026 8843
intro 8844
gen 8845
mp 1505 2026 8846
intro 8847
dne 8848
intro 8849
intro 8850
gen 8851
gen 8852
mp 1510 8792 8853
intro 8854
= 51 51
imp 1478 8856
+ 1488 51
= 8858 51
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 1860 8863
imp 8864 89
imp 1483 8865
imp 8866 89
imp 8857 8867
imp 8868 89
imp 1478 2213
= 2126 51
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 2125 8875
imp 8876 89
imp 1483 8877
imp 8878 89
imp 8870 8879
imp 8880 89
imp 1500 104
imp 8881 8882
all 8883
imp 505 2213
= 1460 51
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 1201 8890
imp 8891 89
imp 499 8892
imp 8893 89
imp 8885 8894
imp 8895 89
imp 505 721
= 1389 51
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 1000 8902
imp 8903 89
imp 499 8904
imp 8905 89
imp 8897 8906
imp 8907 89
imp 8908 104
imp 8896 8909
all 8910
all 8911
spec 1476 51 2026
spec 8912 216 8913
spec 8884 1 8914
spec 8883 51 8915
mp 1500 8916 2026
* 216 0
+ 8918 51
= 8919 51
imp 8920 89
imp 1860 8921
imp 8922 89
+ 8918 1
= 8924 51
imp 8925 89
imp 1487 8926
imp 8927 89
imp 8928 1500
* 216 5
+ 8930 1
= 8931 51
imp 8932 89
imp 1487 8933
imp 8934 89
imp 8935 1500
all 8936
= 1343 51
imp 8938 89
imp 1000 8939
imp 8940 89
imp 8941 8908
all 8942
all 8943
spec 1404 51 2026
spec 8944 216 8945
spec 8937 0 8946
spec 8929 51 8947
= 217 6
imp 8949 89
all 8950
imp 8951 89
imp 308 8952
spec 175 51 2026
spec 8953 51 8954
spec 92 51 2026
mp 4057 8955 8956
mp 1860 2026 8957
= 8919 1
+ 0 51
spec 3 51 2026
+ 1 51
= 8919 8962
= 8918 1
* 4442 0
mul0 4442
law 8966
* 1 0
= 8918 8968
refl 8918
law 8970
subst 8969 216 4442 4491 8971
subst 8964 8965 0 8967 8972
refl 8919
law 8974
subst 8963 8918 0 8973 8975
subst 8959 8960 51 8961 8976
mp 8920 8958 8977
intro 8978
mp 8923 8948 8979
mp 8869 8917 8980
intro 8981
gen 8982
mp 1502 8855 8983
intro 8984
= 330 127
imp 8986 89
all 8987
imp 8988 89
imp 8989 1462
imp 8990 89
imp 3807 89
imp 104 8992
= 563 252
imp 8994 89
all 8995
imp 8996 89
+ 1439 112
= 8998 252
imp 8999 89
imp 8997 9000
imp 9001 89
= 1717 395
imp 9003 89
all 9004
imp 9005 89
+ 4151 127
= 9007 395
imp 9008 89
imp 9006 9009
imp 9010 89
imp 6112 89
imp 37 9012
imp 9013 89
imp 6631 9014
imp 9011 9015
= 4070 309
imp 9017 89
all 9018
imp 9019 89
+ 7324 252
= 9021 309
imp 9022 89
imp 9020 9023
imp 9024 89
imp 2100 89
imp 1445 9026
imp 9027 89
imp 3853 9028
imp 9025 9029
all 9030
+ 2284 17
= 9032 400
imp 9033 89
imp 3865 9034
imp 9035 89
imp 3876 6634
imp 9036 9037
all 9038
all 9039
spec 3902 5 3918
spec 9040 112 9041
spec 9031 1 9042
spec 9016 17 9043
mp 9002 9044 2026
mp 6619 9045 2026
mp 8993 9046 3927
intro 9047
dne 9048
intro 9049
mp 6619 9050 6651
mp 3807 2026 9051
intro 9052
gen 9053
mp 6613 2026 9054
intro 9055
dne 9056
intro 9057
mp 6614 9058 6665
intro 9059
mp 3606 9060 6673
intro 9061
mp 945 6685 3805
mp 6617 9062 9063
intro 9064
mp 8989 2026 2026
mp 1461 9066 2026
intro 9067
mp 8991 9065 9068
mp 37 2026 9069
intro 9070
gen 9071
mp 1463 2026 9072
intro 9073
dne 9074
intro 9075
mp 1464 2026 2026
intro 9077
intro 9078
mp 1466 2026 9079
intro 9080
dne 9081
mp 1464 9076 9082
intro 9083
mp 1201 2026 2026
intro 9085
intro 9086
mp 1466 2026 9087
intro 9088
dne 9089
mp 1201 9084 9090
intro 9091
mp 1468 2026 2026
intro 9093
intro 9094
mp 1470 2026 9095
intro 9096
dne 9097
mp 499 9098 3775
mp 1467 9092 9099
mp 104 2026 9100
intro 9101
subst 1950 1 112 6579 2191
mp 1459 2026 2026
intro 9104
intro 9105
mp 1470 2026 9106
intro 9107
dne 9108
mp 505 9109 2026
subst 1446 112 1 9103 9110
mp 104 2026 9111
intro 9112
mp 2202 9102 9113
intro 9114
dne 9115
intro 9116
intro 9117
gen 9118
gen 9119
gen 9120
gen 9121
mp 1477 8985 9122
intro 9123
= 252 193
imp 9125 89
all 9126
spec 923 127 2026
= 304 329
imp 9129 89
all 9130
imp 9131 89
= 304 420
imp 9133 89
all 9134
imp 9135 89
imp 1746 308
imp 9136 9137
spec 5801 168 5802
spec 9138 127 9139
imp 97 483
spec 175 0 2026
spec 9141 17 9142
mp 3763 9143 3770
mp 9132 9140 9144
intro 6649
intro 9146
mp 1433 2026 9147
intro 9148
dne 9149
mp 1428 9145 9150
mp 1647 9128 9151
= 127 17
imp 1445 89
imp 9153 9154
imp 9155 89
= 563 6
imp 9157 89
all 9158
imp 9159 89
* 193 127
+ 9161 112
= 9162 395
imp 9163 89
imp 9160 9164
imp 9165 89
* 193 17
+ 9167 5
= 9168 395
imp 9169 89
imp 173 9170
imp 9171 89
= 1661 112
imp 9173 89
all 9174
imp 9175 89
imp 4245 2100
imp 5013 9177
spec 214 127 2026
spec 9178 17 9179
= 330 168
imp 9181 89
all 9182
imp 9183 89
* 6 112
+ 9185 17
= 9186 309
+ 58 127
= 9188 309
imp 9189 562
imp 9187 9190
imp 9184 9191
= 563 329
imp 9193 89
all 9194
imp 9195 89
* 168 5
+ 9197 112
= 9198 400
* 168 1
+ 9200 252
= 9201 400
imp 9202 204
imp 9199 9203
imp 9196 9204
all 9205
= 1717 420
imp 9207 89
all 9208
imp 9209 89
+ 5494 127
= 9211 511
= 617 511
imp 9213 204
imp 9212 9214
imp 9210 9215
all 9216
all 9217
= 598 1669
= 601 1669
imp 9220 204
imp 9219 9221
imp 597 9222
all 9223
all 9224
all 9225
= 598 2101
= 601 2101
imp 9228 204
imp 9227 9229
imp 597 9230
all 9231
all 9232
all 9233
all 9234
spec 610 395 2026
spec 9235 1 9236
spec 9226 5 9237
spec 9218 112 9238
spec 9206 17 9239
spec 9192 127 9240
mp 173 9241 2026
mp 9169 9242 2026
mp 9163 9243 2026
mp 9176 9180 9244
= 1717 168
imp 9246 89
all 9247
imp 9248 89
* 6 252
+ 9250 127
= 9251 309
+ 58 17
= 9253 309
imp 9254 4245
imp 9252 9255
imp 9249 9256
= 4070 329
imp 9258 89
all 9259
imp 9260 89
+ 9197 252
= 9262 400
+ 9200 112
= 9264 400
imp 9265 204
imp 9263 9266
imp 9261 9267
all 9268
= 4121 420
imp 9270 89
all 9271
imp 9272 89
+ 5494 395
= 9274 511
imp 9275 9214
imp 9273 9276
all 9277
all 9278
spec 9226 112 9237
spec 9279 5 9280
spec 9269 127 9281
spec 9257 17 9282
mp 9160 9283 2026
mp 9163 9284 2026
mp 9169 9285 2026
mp 4961 9245 9286
mp 9153 2026 9287
+ 9161 5
= 9162 9289
+ 1 127
= 9291 42
imp 9292 9153
= 8160 13
imp 9294 3854
all 9295
spec 46 112 2026
spec 9296 5 9297
spec 9293 9161 9298
= 9251 1
= 309 1
= 9186 9253
subst 6484 127 17 9287 5089
refl 9168
law 9304
subst 9302 17 127 9303 9305
= 1 9186
subst 9307 9168 395 2026 9305
subst 9301 9168 9289 9306 9308
subst 9300 395 9289 9309 2026
mp 9290 9299 9310
mp 1445 9288 9311
intro 9312
intro 9313
mp 9169 2026 2026
intro 9315
intro 9316
mp 9171 2026 9317
intro 9318
dne 9319
mp 9169 9314 9320
intro 9321
mp 173 2026 2026
intro 9323
intro 9324
mp 9171 2026 9325
intro 9326
dne 9327
mp 173 9322 9328
intro 9329
+ 798 17
= 9331 309
imp 9332 89
imp 6039 9333
imp 9334 89
subst 9335 252 193 2026 2026
mp 9172 9330 9336
intro 9337
mp 9163 2026 2026
intro 9339
intro 9340
mp 9165 2026 9341
intro 9342
dne 9343
mp 9163 9338 9344
intro 9345
mp 9160 2026 2026
intro 9347
intro 9348
mp 9165 2026 9349
intro 9350
dne 9351
mp 9160 9346 9352
intro 9353
+ 6865 127
= 9355 309
imp 9356 89
imp 5983 9357
imp 9358 89
subst 9359 252 193 2026 2026
mp 9166 9354 9360
mp 9156 2026 9361
intro 9362
gen 9363
mp 9127 9152 9364
intro 9365
dne 9366
intro 9367
intro 9368
gen 9369
gen 9370
gen 9371
gen 9372
gen 9373
gen 9374
mp 1457 9124 9375
intro 9376
imp 4026 89
all 9378
imp 9379 89
imp 308 9380
spec 1355 5 2026
spec 9381 1 9382
mp 308 9383 8821
imp 6428 89
imp 6470 89
all 9386
imp 9387 89
spec 9386 1 2026
imp 1365 6470
imp 1444 6498
all 9391
imp 5948 6524
all 9393
all 9394
spec 1404 112 2026
spec 9395 17 9396
spec 9392 5 9397
spec 9390 1 9398
mp 1347 9399 2026
mp 1400 9389 9400
intro 9401
mp 9388 2026 9402
intro 9403
gen 9404
mp 1349 2026 9405
intro 9406
dne 9407
mp 9385 2026 9408
intro 9409
gen 9410
mp 1352 9384 9411
intro 9412
dne 9413
mp 1422 2026 9414
intro 9415
= 5 5
imp 191 9417
+ 59 17
= 9419 17
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 186 9424
imp 9425 89
imp 308 9426
imp 9427 89
imp 9418 9428
imp 9429 89
spec 1420 5 2026
intro 8075
mp 9418 2026 9432
mp 308 7276 2026
mp 3764 9434 7283
intro 9435
dne 9436
intro 9437
mp 9427 9433 9438
intro 9439
mp 9430 9431 9440
intro 9441
mp 1422 2026 9442
intro 9443
mp 192 9416 9444
intro 9445
dne 9446
gen 9447
gen 9448
mp 1424 9377 9449
intro 9450
spec 4058 17 4059
imp 186 308
imp 1259 9453
spec 5801 193 5802
spec 9454 17 9455
spec 9141 1 9142
mp 97 9457 5611
mp 483 9456 9458
mp 1000 9459 6297
mp 499 9452 9460
subst 1387 17 0 2026 8698
mp 3758 9461 9462
intro 9463
dne 9464
intro 9465
mp 1388 2026 9466
mp 1000 2026 6297
spec 1391 5 2026
mp 1344 9469 6289
intro 9470
mp 1393 9468 9471
intro 9472
intro 9473
mp 1397 9467 9474
intro 9475
intro 9476
gen 9477
gen 9478
gen 9479
gen 9480
mp 1405 9451 9481
intro 9482
imp 1991 89
all 9484
imp 9485 89
imp 5941 89
all 9487
imp 9488 89
spec 9487 5 2026
imp 1365 6458
imp 1444 6483
all 9492
imp 5948 6512
all 9494
all 9495
spec 1376 112 2026
spec 9496 17 9497
spec 9493 5 9498
spec 9491 1 9499
mp 1347 9500 2026
mp 1372 9490 9501
intro 9502
mp 9489 2026 9503
intro 9504
gen 9505
mp 1349 2026 9506
intro 9507
dne 9508
mp 9486 2026 9509
intro 9510
gen 9511
mp 1352 9384 9512
intro 9513
dne 9514
mp 1384 2026 9515
intro 9516
+ 3647 1
= 9518 17
imp 9519 89
imp 292 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 308 9525
imp 9526 89
imp 299 9527
imp 9528 89
spec 1382 0 2026
mp 299 2026 3644
mp 9526 9531 9438
intro 9532
mp 9529 9530 9533
intro 9534
mp 1384 2026 9535
intro 9536
mp 192 9517 9537
intro 9538
dne 9539
gen 9540
gen 9541
mp 1386 9483 9542
intro 9543
mp 506 2026 9466
spec 1366 1 2026
mp 1347 9546 2026
intro 9547
intro 9548
mp 1369 9545 9549
intro 9550
intro 9551
gen 9552
gen 9553
gen 9554
gen 9555
mp 1377 9544 9556
intro 9557
spec 923 1 2026
mp 308 9559 2026
imp 1987 89
all 9561
imp 9562 89
imp 4039 89
all 9564
imp 9565 89
subst 1406 5 193 2026 8075
= 7 168
imp 9568 89
all 9569
imp 9570 89
+ 9200 5
= 9572 127
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 89
all 9580
spec 735 1 2026
spec 734 17 9582
= 7 420
imp 9584 89
all 9585
imp 9586 89
+ 5494 1
= 9588 252
imp 9589 89
imp 9587 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
= 7 531
imp 9599 89
all 9600
imp 9601 89
+ 421 1
= 9603 395
imp 9604 89
imp 9602 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
spec 9611 1 2026
imp 615 9574
imp 9615 89
spec 9593 5 2026
mp 615 2026 2026
mp 9573 9618 2026
intro 9619
mp 9616 9617 9620
intro 9621
mp 9595 9614 9622
intro 9623
mp 9613 2026 9624
intro 9625
gen 9626
mp 9575 2026 9627
intro 9628
dne 9629
intro 9630
mp 9576 2026 2026
intro 9632
intro 9633
mp 9578 2026 9634
intro 9635
dne 9636
mp 9576 9631 9637
intro 9638
mp 9571 2026 2026
intro 9640
intro 9641
mp 9578 2026 9642
intro 9643
dne 9644
mp 9571 9639 9645
intro 9646
mp 9579 9647 2026
mp 9598 2026 9648
intro 9649
gen 9650
mp 9581 9583 9651
intro 9652
dne 9653
subst 9566 193 5 9567 9654
mp 9563 2026 9655
intro 9656
gen 9657
mp 196 9560 9658
intro 9659
dne 9660
intro 9661
gen 9662
gen 9663
mp 1356 9558 9664
intro 9665
imp 783 89
all 9667
imp 9668 89
imp 1340 9669
all 9670
imp 720 89
all 9672
imp 9673 89
ind 1340
spec 9672 51 2026
spec 287 1 2026
mp 287 9676 9677
intro 9678
mp 9674 9675 9679
imp 8476 89
all 9681
imp 9682 89
spec 9681 6584 2026
* 112 395
s 9685
+ 9686 1
= 9687 7929
imp 9688 89
all 9689
imp 9690 89
+ 7934 9685
= 17 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9691 9697
imp 9698 89
imp 9699 89
imp 8441 9700
imp 9701 89
imp 9702 89
imp 232 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 797 9711
* 112 309
s 9713
+ 9714 1
= 9715 758
imp 9716 89
all 9717
imp 9718 89
+ 763 9713
= 17 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
imp 9727 89
imp 7717 9728
imp 9729 89
imp 9730 89
imp 232 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 1554 9739
all 9740
spec 1248 17 2026
spec 9741 5 9742
spec 9712 1 9743
mp 831 9744 2026
mp 1245 9684 9745
intro 9746
mp 9683 2026 9747
intro 9748
gen 9749
mp 1339 2026 9750
intro 9751
dne 9752
intro 9753
gen 9754
mp 9671 9680 9755
gen 9756
mp 1342 9666 9757
intro 9758
imp 296 89
spec 198 1 2026
mp 192 9761 2026
imp 503 191
imp 1554 571
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 499 9768
imp 495 9769
imp 9770 89
imp 1982 9771
imp 9772 89
imp 9773 89
imp 9763 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 1665 191
imp 399 1685
all 9781
all 9782
imp 9783 436
imp 9784 89
imp 9785 89
imp 232 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
= 330 691
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 451 9799
imp 9800 89
imp 9801 89
imp 9794 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 387 9807
imp 1660 9808
imp 9809 89
imp 394 9810
imp 9811 89
imp 9812 89
imp 9780 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
= 1265 691
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 1263 9823
imp 9824 89
imp 9825 89
imp 9794 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 1259 9831
imp 1660 9832
imp 9833 89
imp 1255 9834
imp 9835 89
imp 9836 89
imp 9780 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
spec 1291 17 2026
imp 391 89
imp 1117 89
imp 9845 1360
spec 486 17 2026
spec 9846 51 9847
mp 9844 9848 2026
mp 383 9843 9849
spec 9842 1 9850
subst 9818 193 5 9567 9851
mp 9779 2026 9852
intro 9853
gen 9854
mp 196 9762 9855
intro 9856
dne 9857
mp 1335 2026 9858
intro 9859
spec 1333 0 2026
imp 391 297
imp 7783 863
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 308 9867
imp 383 9868
imp 9869 89
imp 299 9870
imp 9871 89
imp 9872 89
imp 9862 9873
imp 9874 89
spec 1328 5 2026
subst 9875 0 1 7283 9876
mp 376 9861 9877
intro 9878
mp 1335 2026 9879
intro 9880
mp 192 9860 9881
intro 9882
dne 9883
mp 1335 2026 9884
intro 9885
imp 391 9875
spec 1331 5 2026
spec 9887 1 9888
mp 296 9889 2026
mp 376 9861 9890
intro 9891
mp 1335 2026 9892
intro 9893
mp 9760 9886 9894
intro 9895
dne 9896
gen 9897
gen 9898
mp 1337 9759 9899
intro 9900
mp 298 2026 3644
spec 181 51 2026
imp 121 1253
imp 383 9904
imp 108 1253
imp 303 9906
all 9907
spec 125 216 2026
spec 9908 5 9909
spec 9905 51 9910
mp 303 9911 2026
mp 296 9912 2026
mp 1855 9903 9913
intro 9914
dne 9915
intro 9916
intro 9917
mp 370 9531 9918
intro 9919
mp 373 9902 9920
intro 9921
intro 9922
gen 9923
gen 9924
mp 1332 9901 9925
intro 9926
mp 1297 2026 3644
mp 1298 2026 3644
spec 181 0 2026
= 2 0
imp 9931 89
all 9932
imp 9933 89
imp 97 308
imp 1302 9935
spec 5801 0 5802
spec 9936 0 9937
mp 1302 9938 2026
spec 92 0 2026
mp 9934 9939 9940
mp 1302 9930 9941
intro 9942
dne 9943
intro 9944
intro 9945
mp 1322 9929 9946
intro 9947
mp 1325 9928 9948
intro 9949
gen 9950
mp 1329 9927 9951
intro 9952
s 6
= 9954 0
imp 9955 191
= 304 256
imp 9957 89
all 9958
imp 9959 89
= 8 1264
imp 9961 89
all 9962
imp 9963 89
s 1264
+ 9965 1
= 9966 452
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9964 9971
imp 9972 89
imp 9973 89
imp 447 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9960 9979
imp 383 9980
imp 9981 89
imp 9956 9982
imp 9983 89
imp 9984 89
imp 392 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 1289 9990
all 9991
imp 296 191
= 51 0
imp 9994 191
= 217 355
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 1296 10000
imp 10001 89
imp 10002 89
imp 831 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 4057 10008
imp 303 10009
imp 10010 89
imp 9995 10011
imp 10012 89
imp 10013 89
imp 9993 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
ind 1289
imp 9994 297
= 217 1307
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
imp 1296 10026
imp 10027 89
imp 10028 89
imp 720 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 4057 10034
imp 1253 10035
imp 10036 89
imp 10021 10037
imp 10038 89
imp 10039 89
imp 1297 10040
imp 10041 89
spec 10017 0 2026
spec 378 1 2026
spec 377 51 10044
mp 1253 10045 2026
mp 10042 10043 10046
intro 10047
mp 10019 10020 10048
= 256 0
imp 10050 191
= 304 1264
imp 10052 89
all 10053
imp 10054 89
= 8 756
imp 10056 89
all 10057
imp 10058 89
s 756
+ 10060 1
= 10061 253
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10059 10066
imp 10067 89
imp 10068 89
imp 1554 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10055 10074
imp 495 10075
imp 10076 89
imp 10051 10077
imp 10078 89
imp 10079 89
imp 9763 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
= 168 0
imp 10086 191
= 8 420
imp 10088 89
all 10089
imp 10090 89
+ 756 1
= 10092 253
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10091 10097
imp 10098 89
imp 10099 89
imp 1554 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 9132 10105
imp 495 10106
imp 10107 89
imp 10087 10108
imp 10109 89
imp 10110 89
imp 9763 10111
imp 10112 89
imp 10113 10105
imp 9132 10114
imp 495 10115
imp 9815 9807
imp 387 10117
imp 1660 10118
all 10119
spec 478 17 2026
spec 10120 6 10121
spec 10116 1 10122
mp 383 10123 2026
spec 483 5 2026
mp 1259 10124 10125
mp 1286 10126 2026
= 1264 0
imp 10128 191
= 304 756
imp 10130 89
all 10131
imp 10132 89
= 8 7927
imp 10134 89
all 10135
imp 10136 89
s 7927
+ 10138 1
= 10139 691
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
imp 10146 89
imp 9794 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10133 10152
imp 1660 10153
imp 10154 89
imp 10129 10155
imp 10156 89
imp 10157 89
imp 9780 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 503 1254
imp 10050 1254
imp 7923 527
all 10166
all 10167
imp 10168 7943
imp 10169 89
imp 10170 89
imp 232 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 10069
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10055 10184
imp 495 10185
imp 10186 89
imp 10165 10187
imp 10188 89
imp 10189 89
imp 10164 10190
imp 10191 89
spec 10161 6 2026
imp 1665 10086
imp 191 10086
imp 6871 8557
imp 10196 89
imp 10197 89
imp 232 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
= 169 691
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 204 10211
imp 10212 89
imp 10213 89
imp 10206 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 308 10219
imp 1660 10220
imp 10221 89
imp 10195 10222
imp 10223 89
imp 10224 89
imp 10194 10225
imp 10226 89
+ 452 1
= 10228 1264
imp 10229 89
all 10230
imp 10231 89
* 17 252
+ 10233 1
= 10234 5
imp 10235 89
all 10236
imp 10237 89
= 8 10233
imp 10239 89
all 10240
imp 10241 89
= 452 1
imp 10242 10243
imp 10238 10244
spec 214 798 2026
spec 10245 256 10246
= 10061 5
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10252 10059
spec 490 256 2026
spec 10253 798 10254
mp 9971 10255 2026
mp 10232 10247 10256
mp 1269 10257 2026
imp 752 416
all 10259
all 10260
= 9687 758
imp 10262 89
all 10263
imp 10264 89
+ 763 9685
= 17 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10265 10271
imp 10272 89
imp 10273 89
imp 10261 10274
imp 10275 89
imp 10276 89
imp 232 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10179 10227
imp 1660 10286
imp 5117 393
= 169 310
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 204 10293
imp 10294 89
imp 10295 89
imp 8613 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 308 10301
imp 5113 10302
imp 10303 89
imp 855 10304
imp 10305 89
imp 10306 89
imp 10288 10307
imp 10308 89
imp 9794 10309
imp 5113 10310
all 10311
spec 880 112 2026
spec 10312 6 10313
spec 10287 798 10314
mp 495 10315 2026
= 9715 7929
imp 10317 89
all 10318
imp 10319 89
+ 7934 9713
= 17 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
imp 10320 10326
imp 10327 89
imp 10328 89
imp 10168 10329
imp 10330 89
imp 10331 89
imp 232 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 558 10340
= 6874 758
imp 10342 89
all 10343
imp 10344 89
+ 763 6872
= 17 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10345 10351
imp 10352 89
imp 10353 89
imp 8588 10354
imp 10355 89
imp 10356 89
imp 232 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 9794 10365
all 10366
spec 1248 112 2026
spec 10367 5 10368
spec 10341 1 10369
mp 447 10370 2026
mp 10285 10316 10371
subst 10227 798 256 10258 10372
mp 10192 10193 10373
intro 10374
mp 10163 2026 10375
intro 10376
imp 10050 393
imp 558 10069
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10055 10383
imp 495 10384
imp 10385 89
imp 10378 10386
imp 10387 89
imp 10388 89
imp 504 10389
imp 10390 89
spec 10161 5 2026
imp 10128 505
imp 1712 10147
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10133 10398
imp 1660 10399
imp 10400 89
imp 10393 10401
imp 10402 89
imp 10403 89
imp 1666 10404
imp 10405 89
imp 10065 10406
imp 10059 10407
imp 558 10408
imp 10133 10409
imp 1660 10410
= 304 7927
imp 10412 89
all 10413
imp 10414 89
= 756 0
imp 10416 393
= 8 4549
imp 10418 89
all 10419
imp 10420 89
s 4549
+ 10422 1
= 10423 310
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10421 10428
imp 10429 89
imp 10430 89
imp 8613 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10415 10436
imp 5113 10437
imp 10438 89
imp 10417 10439
imp 10440 89
imp 10441 89
imp 10288 10442
imp 10443 89
imp 10143 10444
imp 10137 10445
imp 9794 10446
imp 10415 10447
imp 5113 10448
all 10449
= 330 310
imp 10451 89
all 10452
imp 10453 89
imp 5201 393
= 563 401
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 562 10460
imp 10461 89
imp 10462 89
imp 7244 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 499 10468
imp 5196 10469
imp 10470 89
imp 506 10471
imp 10472 89
imp 10473 89
imp 10455 10474
imp 10475 89
imp 10454 10476
imp 451 10477
imp 5271 10478
imp 499 10479
imp 5196 10480
all 10481
all 10482
spec 592 112 2026
spec 10483 256 10484
spec 10450 5 10485
spec 10411 1 10486
mp 495 10487 2026
spec 483 168 2026
mp 10055 10488 10489
mp 447 10490 2026
= 330 1264
imp 10492 89
all 10493
imp 10494 89
= 25 420
imp 10496 89
all 10497
imp 10498 89
imp 1746 108
imp 10499 10500
spec 125 1 2026
spec 124 168 10502
spec 10501 256 10503
mp 1263 10504 2026
spec 102 168 2026
mp 10495 10505 10506
mp 9964 10491 10507
mp 9970 10508 2026
mp 10391 10392 10509
intro 10510
mp 10163 2026 10511
intro 10512
mp 9971 10377 10513
intro 10514
dne 10515
intro 10516
mp 1269 2026 2026
intro 10518
intro 10519
mp 1271 2026 10520
intro 10521
dne 10522
mp 1269 10517 10523
intro 10524
mp 1263 2026 2026
intro 10526
intro 10527
mp 1271 2026 10528
intro 10529
dne 10530
mp 1263 10525 10531
intro 10532
mp 1272 2026 2026
intro 10534
intro 10535
mp 1274 2026 10536
intro 10537
dne 10538
mp 1272 10533 10539
intro 10540
mp 447 2026 2026
intro 10542
intro 10543
mp 1274 2026 10544
intro 10545
dne 10546
mp 447 10541 10547
intro 10548
mp 1275 10549 2026
mp 10163 2026 10550
intro 10551
gen 10552
mp 1277 10127 10553
intro 10554
dne 10555
mp 10085 2026 10556
intro 10557
gen 10558
mp 1288 2026 10559
intro 10560
dne 10561
intro 10562
gen 10563
mp 9992 10049 10564
intro 10565
gen 10566
mp 1292 9953 10567
intro 10568
* 127 395
s 10570
+ 10571 1
= 10572 7929
imp 10573 89
all 10574
imp 10575 89
+ 7934 10570
= 17 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10576 10582
imp 10583 89
imp 10584 89
imp 8441 10585
imp 10586 89
imp 10587 89
imp 232 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
* 252 309
s 10597
+ 10598 1
= 10599 4551
imp 10600 89
all 10601
imp 10602 89
+ 4556 10597
= 17 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 10603 10609
imp 10610 89
imp 10611 89
imp 8544 10612
imp 10613 89
imp 10614 89
imp 232 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
= 7 958
imp 10624 89
all 10625
imp 10626 89
* 1 958
+ 10628 5
= 395 10629
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 10627 10634
imp 10635 89
imp 10636 251
imp 4542 10637
all 10638
all 10639
imp 10640 89
imp 10611 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 1084 251
imp 4627 10649
all 10650
all 10651
imp 10652 89
imp 4646 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
* 17 127
= 511 1154
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 1152 10667
imp 10668 89
imp 10669 251
imp 399 10670
all 10671
all 10672
imp 10673 89
imp 435 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
all 10682
all 10683
spec 1177 5 2026
spec 10684 1 10685
spec 1175 329 10686
spec 10661 10662 10687
* 395 400
s 10689
+ 10690 1
= 10691 4633
imp 10692 89
all 10693
imp 10694 89
+ 4638 10689
= 17 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10703 89
imp 8657 10704
imp 10705 89
imp 10706 89
imp 232 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 6947 5134
all 10716
all 10717
* 309 511
s 10719
+ 10720 1
= 10721 6953
imp 10722 89
all 10723
imp 10724 89
+ 6958 10719
= 17 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10725 10731
imp 10732 89
imp 10733 89
imp 10718 10734
imp 10735 89
imp 10736 89
imp 232 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
= 112 225
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 223 10750
imp 10751 89
= 252 244
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 242 10757
imp 10758 89
= 252 1677
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
imp 1676 10764
imp 10765 89
imp 10759 10766
imp 4627 10767
all 10768
all 10769
= 112 10696
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10695 10775
imp 10776 89
imp 10777 89
imp 10770 10778
imp 10779 89
imp 10780 89
imp 10752 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
spec 10743 5 2026
spec 10784 1 2026
s 4502
= 217 10789
imp 10790 89
all 10791
imp 10792 89
* 1 10789
+ 10794 51
= 127 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 10793 10800
imp 10801 89
= 304 748
imp 10803 89
all 10804
imp 10805 89
= 304 4071
imp 10807 89
all 10808
imp 10809 89
* 51 127
s 10811
= 7 10812
imp 10813 89
all 10814
imp 10815 89
* 1 10812
+ 10817 5
= 252 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10816 10823
imp 10824 89
s 4500
= 7 10826
imp 10827 89
all 10828
imp 10829 89
* 1 10826
+ 10831 5
= 112 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10830 10837
imp 10838 89
imp 10825 10839
imp 10810 10840
spec 10639 0 2026
spec 10841 51 10842
spec 483 252 2026
mp 10806 10843 10844
mp 10802 10845 2026
mp 232 2026 10846
= 5 309
imp 10848 89
* 256 252
s 10850
= 514 10851
imp 10852 89
all 10853
imp 10854 89
* 1 10851
+ 10856 512
= 395 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10855 10862
imp 10863 89
+ 256 1
= 10865 4122
imp 10866 89
all 10867
imp 10868 89
= 1265 2304
imp 10870 89
all 10871
imp 10872 89
* 1264 395
s 10874
= 7 10875
imp 10876 89
all 10877
imp 10878 89
* 1 10875
+ 10880 5
= 309 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10879 10886
imp 10887 89
* 1264 127
s 10889
= 7 10890
imp 10891 89
all 10892
imp 10893 89
* 1 10890
+ 10895 5
= 252 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10894 10901
imp 10902 89
imp 10888 10903
imp 10873 10904
* 1 400
imp 1161 10636
imp 6947 10907
all 10908
spec 10909 6 2026
spec 10905 10906 10910
= 1265 6
imp 10912 89
all 10913
imp 10914 89
imp 6039 10915
spec 175 6 2026
spec 10916 309 10917
mp 1605 10918 2026
mp 10869 10911 10919
* 329 395
s 10921
= 7 10922
imp 10923 89
all 10924
imp 10925 89
* 1 10922
+ 10927 5
= 309 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10926 10933
imp 10934 89
= 1672 10875
imp 10936 89
all 10937
imp 10938 89
+ 10880 1670
= 309 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 10939 10945
imp 10946 89
imp 10935 10947
imp 3887 10948
* 256 309
s 10950
= 5121 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 5119
= 400 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
imp 1161 10964
imp 4117 10965
all 10966
spec 10967 5 2026
spec 10949 1 10968
mp 1605 10969 2026
all 10909
imp 6998 1194
all 10972
all 10973
= 330 2304
imp 10975 89
all 10976
imp 10977 89
imp 683 10935
imp 10978 10979
imp 10974 10980
= 169 2503
imp 10982 89
all 10983
imp 10984 89
* 168 511
s 10986
= 7 10987
imp 10988 89
all 10989
imp 10990 89
* 1 10987
+ 10992 5
= 1669 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10991 10998
imp 10999 89
imp 11000 1161
imp 10985 11001
all 11002
all 11003
imp 10636 1161
imp 6947 11005
imp 11004 11006
all 11007
* 168 1669
s 11009
= 7 11010
imp 11011 89
all 11012
imp 11013 89
* 1 11010
+ 11015 5
= 2101 11016
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 11014 11021
imp 11022 89
imp 11023 1193
imp 1069 11024
all 11025
all 11026
imp 1084 1193
imp 1201 11028
imp 11027 11029
all 11030
all 11031
* 168 2101
s 11033
= 7 11034
imp 11035 89
all 11036
imp 11037 89
* 1 11034
+ 11039 5
= 2103 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 11038 11045
imp 11046 89
= 1669 1077
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 1075 11052
imp 11053 89
imp 11047 11054
imp 1069 11055
all 11056
all 11057
= 400 1125
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 1123 11063
imp 11064 89
imp 11065 11000
imp 1201 11066
imp 11058 11067
all 11068
all 11069
all 11070
* 168 2103
s 11072
= 7 11073
imp 11074 89
all 11075
imp 11076 89
* 1 11073
+ 11078 5
= 2334 11079
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 11077 11084
imp 11085 89
imp 11086 1084
imp 1069 11087
all 11088
all 11089
imp 1208 11023
imp 1201 11091
imp 11090 11092
all 11093
all 11094
all 11095
all 11096
= 2494 1186
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 1184 11102
imp 11103 89
imp 11104 1084
imp 1069 11105
all 11106
all 11107
= 2103 1077
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
imp 1075 11113
imp 11114 89
imp 1208 11115
imp 1201 11116
imp 11108 11117
all 11118
all 11119
all 11120
all 11121
all 11122
spec 1217 252 2026
spec 11123 127 11124
spec 11097 112 11125
spec 11071 17 11126
spec 11032 4071 11127
spec 11008 5 11128
spec 10981 1 11129
mp 10971 11130 2026
mp 4542 11131 2026
mp 251 11132 2026
mp 10636 10970 11133
mp 10864 10920 11134
intro 11135
= 25 400
imp 11137 89
all 11138
imp 11139 89
imp 1447 6039
imp 121 11141
spec 210 5 2026
spec 11142 309 11143
= 330 6
imp 11145 89
all 11146
imp 11147 89
imp 11148 121
spec 896 5 2026
spec 11149 309 11150
mp 4542 11151 2026
mp 11140 11144 11152
mp 10849 11153 2026
mp 1605 11136 11154
mp 526 2026 11155
intro 11156
* 17 1669
s 11158
+ 11159 1
* 9954 127
s 11161
= 11160 11162
imp 11163 89
all 11164
imp 11165 89
* 1 11162
+ 11167 11158
= 252 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11166 11173
imp 11174 89
subst 1406 5 309 2026 8075
* 7002 127
s 11177
= 1672 11178
imp 11179 89
all 11180
imp 11181 89
* 1 11178
+ 11183 1670
= 252 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11182 11189
imp 11190 89
* 4122 112
s 11192
= 7 11193
imp 11194 89
all 11195
imp 11196 89
* 1 11193
+ 11198 5
= 127 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 11197 11204
imp 11205 89
= 4121 11193
imp 11207 89
all 11208
imp 11209 89
+ 11198 309
= 127 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
* 2304 127
s 11219
= 4692 11220
imp 11221 89
all 11222
imp 11223 89
* 1 11220
+ 11225 400
= 252 11226
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11224 11231
imp 11232 89
= 7 11220
imp 11234 89
all 11235
imp 11236 89
+ 11225 5
= 252 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11237 11243
imp 11244 89
imp 11245 9301
imp 11233 11246
* 2306 252
s 11248
= 169 11249
imp 11250 89
all 11251
imp 11252 89
* 1 11249
+ 11254 17
= 395 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11253 11260
imp 11261 89
= 7 11249
imp 11263 89
all 11264
imp 11265 89
+ 11254 5
= 395 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11266 11272
imp 11273 89
imp 11274 104
imp 11262 11275
all 11276
= 169 10922
imp 11278 89
all 11279
imp 11280 89
+ 10927 17
= 309 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 11281 11287
imp 11288 89
imp 10935 104
imp 11289 11290
all 11291
all 11292
= 400 664
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 662 11298
imp 11299 89
= 400 676
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 675 11305
imp 11306 89
imp 11307 104
imp 11300 11308
all 11309
all 11310
all 11311
spec 689 112 2026
spec 11312 17 11313
spec 11293 309 11314
spec 11277 395 11315
spec 11247 1 11316
* 4122 252
s 11318
= 4121 11319
imp 11320 89
all 11321
imp 11322 89
* 1 11319
+ 11324 309
= 395 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11323 11330
imp 11331 89
= 4692 4122
imp 11333 89
all 11334
imp 11335 89
= 2305 2304
imp 11337 89
all 11338
imp 11339 89
* 2304 395
s 11341
= 7 11342
imp 11343 89
all 11344
imp 11345 89
* 1 11342
+ 11347 5
= 309 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11346 11353
imp 11354 89
imp 11355 11245
imp 11340 11356
spec 10909 309 2026
spec 11357 395 11358
spec 92 4071 2026
mp 11336 11359 11360
mp 11332 11361 2026
mp 11218 11317 11362
= 169 1002
imp 11364 89
all 11365
imp 11366 89
* 1 1002
+ 11368 17
= 252 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11367 11374
imp 11375 89
subst 11376 5 309 2026 2026
mp 11206 11363 11377
subst 11191 395 1 11378 2026
subst 11175 309 5 11176 11379
mp 526 2026 11380
intro 11381
mp 10849 11157 11382
intro 11383
dne 11384
intro 11385
intro 11386
gen 11387
gen 11388
mp 8544 2026 11389
mp 10611 11390 2026
intro 11391
mp 10614 10847 11392
intro 11393
mp 10617 10788 11394
intro 11395
mp 10786 10787 11396
intro 11397
intro 11398
mp 10640 2026 2026
intro 11400
intro 11401
mp 10642 2026 11402
intro 11403
dne 11404
mp 10640 11399 11405
intro 11406
mp 10611 2026 2026
intro 11408
intro 11409
mp 10642 2026 11410
intro 11411
dne 11412
mp 10611 11407 11413
intro 11414
mp 10643 11415 2026
mp 10745 2026 11416
intro 11417
gen 11418
mp 10645 2026 11419
intro 11420
dne 11421
mp 10715 2026 11422
intro 11423
gen 11424
mp 10648 10688 11425
intro 11426
dne 11427
intro 11428
mp 435 2026 2026
intro 11430
intro 11431
mp 821 2026 11432
intro 11433
dne 11434
mp 435 11429 11435
intro 11436
mp 820 2026 2026
intro 11438
intro 11439
mp 821 2026 11440
intro 11441
dne 11442
mp 820 11437 11443
intro 11444
mp 822 2026 2026
intro 11446
intro 11447
mp 824 2026 11448
intro 11449
dne 11450
mp 822 11445 11451
intro 11452
mp 232 2026 2026
intro 11454
intro 11455
mp 824 2026 11456
intro 11457
dne 11458
mp 232 11453 11459
intro 11460
mp 825 11461 2026
mp 10623 2026 11462
intro 11463
gen 11464
mp 827 2026 11465
intro 11466
dne 11467
mp 10596 2026 11468
intro 11469
gen 11470
mp 830 2026 11471
intro 11472
dne 11473
intro 11474
gen 11475
gen 11476
gen 11477
mp 1249 10569 11478
intro 11479
* 329 309
s 11481
= 7 11482
imp 11483 89
all 11484
imp 11485 89
* 1 11482
+ 11487 5
= 400 11488
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 11486 11493
imp 11494 89
imp 11495 89
all 11496
imp 1193 89
all 11498
imp 11499 89
= 1669 244
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 242 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
all 11510
spec 746 395 2026
spec 11511 252 11512
spec 11500 5 11513
= 169 11482
imp 11515 89
all 11516
imp 11517 89
+ 11487 17
= 400 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
* 420 400
s 11527
= 7 11528
imp 11529 89
all 11530
imp 11531 89
* 1 11528
+ 11533 5
= 511 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11532 11539
imp 11540 89
= 169 961
imp 11542 89
all 11543
imp 11544 89
* 1 961
+ 11546 17
= 395 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11545 11552
imp 11553 89
= 7 961
imp 11555 89
all 11556
imp 11557 89
+ 11546 5
= 395 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11558 11564
imp 11565 89
* 420 395
s 11567
= 169 11568
imp 11569 89
all 11570
imp 11571 89
* 1 11568
+ 11573 17
= 309 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11572 11579
imp 11580 89
= 7 11568
imp 11582 89
all 11583
imp 11584 89
+ 11573 5
= 309 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
imp 11593 104
imp 11581 11594
* 531 309
s 11596
= 169 11597
imp 11598 89
all 11599
imp 11600 89
* 1 11597
+ 11602 17
= 400 11603
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
imp 11601 11608
imp 11609 89
= 7 11597
imp 11611 89
all 11612
imp 11613 89
+ 11602 5
= 400 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11614 11620
imp 11621 89
imp 11622 104
imp 11610 11623
all 11624
* 329 400
s 11626
= 169 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 17
= 511 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
= 7 11627
imp 11641 89
all 11642
imp 11643 89
+ 11632 5
= 511 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11644 11650
imp 11651 89
imp 11652 104
imp 11640 11653
all 11654
all 11655
= 1669 664
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
imp 662 11661
imp 11662 89
= 1669 676
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 675 11668
imp 11669 89
imp 11670 104
imp 11663 11671
all 11672
all 11673
all 11674
spec 689 252 2026
spec 11675 127 11676
spec 11656 17 11677
spec 11625 1 11678
spec 11595 5 11679
imp 11541 11593
imp 8997 11681
imp 399 11001
all 11683
spec 11684 17 2026
spec 11682 1 11685
mp 8989 11686 2026
mp 11495 11687 2026
mp 11566 11680 11688
mp 11554 11689 2026
subst 11541 1 5 11690 2026
mp 11526 2026 11691
intro 11692
gen 11693
mp 11497 11514 11694
intro 11695
dne 11696
intro 11697
intro 11698
intro 11699
gen 11700
gen 11701
gen 11702
gen 11703
gen 11704
gen 11705
gen 11706
mp 1218 11480 11707
intro 11708
imp 562 908
imp 308 11710
all 11711
+ 252 17
+ 11713 1
= 11714 5
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 11712 11719
imp 11720 89
imp 11721 89
imp 308 11722
imp 11723 89
imp 11724 89
all 11725
+ 395 112
+ 11727 1
= 11728 5
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 911 11733
imp 11734 89
imp 11735 89
imp 308 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
spec 921 113 2026
spec 11741 5 11742
imp 1193 251
imp 510 11744
all 11745
all 11746
imp 11747 89
imp 1522 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 1161 1132
imp 399 11757
all 11758
all 11759
imp 11760 89
all 11761
imp 1716 908
imp 308 11763
all 11764
imp 1193 1132
imp 510 11766
all 11767
all 11768
imp 11769 89
all 11770
imp 11771 89
imp 5013 11772
imp 11765 11773
imp 308 11774
= 5197 5
imp 11776 89
all 11777
imp 11778 89
imp 11000 1132
imp 1069 11780
all 11781
all 11782
imp 11783 89
all 11784
imp 11785 89
imp 11779 11786
imp 911 11787
imp 308 11788
all 11789
= 5282 5
imp 11791 89
all 11792
imp 11793 89
= 2101 1077
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 1075 11799
imp 11800 89
imp 11801 1132
imp 1069 11802
all 11803
all 11804
imp 11805 89
all 11806
imp 11807 89
imp 11794 11808
imp 911 11809
imp 308 11810
all 11811
all 11812
spec 1145 127 2026
spec 11813 112 11814
spec 11790 17 11815
spec 11775 1 11816
mp 308 11817 2026
mp 11712 11818 2026
= 1661 11713
imp 11820 89
all 11821
imp 11822 89
= 5009 11727
imp 11824 89
all 11825
imp 11826 89
imp 11732 5013
imp 11827 11828
= 5197 17
imp 11830 89
all 11831
imp 11832 89
imp 108 11779
imp 11833 11834
all 11835
spec 125 127 2026
spec 11836 6189 11837
spec 11829 1 11838
= 6189 6189
spec 11821 5 2026
refl 6189
law 11842
mp 11840 11841 11843
intro 11844
mp 11823 11839 11845
mp 11718 11846 2026
mp 5023 11819 11847
imp 11000 251
imp 1605 11849
all 11850
all 11851
imp 11852 89
imp 1926 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
* 531 112
s 11862
= 563 11863
imp 11864 89
all 11865
imp 11866 89
* 1 11863
+ 11868 127
= 5 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
= 127 10629
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
imp 10627 11881
imp 11882 89
= 112 10629
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 10627 11888
imp 11889 89
imp 11883 11890
imp 510 11891
all 11892
all 11893
imp 11894 89
imp 11876 11895
imp 11896 89
imp 11897 89
all 11898
imp 1716 993
imp 308 11900
all 11901
imp 4245 1055
imp 308 11903
all 11904
* 748 127
s 11906
= 169 11907
imp 11908 89
all 11909
imp 11910 89
* 1 11907
+ 11912 17
= 5 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11911 11918
imp 11919 89
= 252 1077
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 1075 11925
imp 11926 89
imp 11927 1091
imp 1605 11928
all 11929
all 11930
imp 11931 89
imp 11920 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 451 11937
imp 11905 11938
imp 499 11939
imp 451 949
imp 308 11941
all 11942
= 5 11547
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11545 11948
imp 11949 89
= 395 1154
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 1152 11955
imp 11956 89
= 112 1154
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 1152 11962
imp 11963 89
imp 11957 11964
imp 1069 11965
all 11966
all 11967
imp 11968 89
imp 11950 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 562 11974
imp 11943 11975
imp 945 11976
all 11977
spec 1107 1 2026
spec 1106 5 11979
spec 11978 112 11980
spec 11940 17 11981
mp 387 11982 2026
mp 11902 11983 2026
= 11728 17
imp 11985 89
all 11986
imp 11987 89
= 113 11727
imp 11989 89
all 11990
imp 11991 89
+ 309 127
= 128 11993
imp 11994 89
all 11995
imp 11996 89
+ 11993 1
= 11998 5
imp 11999 89
all 12000
imp 12001 89
imp 12002 1117
imp 11997 12003
spec 5026 11713 5027
spec 12004 5 12005
+ 17 252
= 12007 11713
spec 11990 252 2026
spec 6228 252 6229
mp 12008 12009 12010
intro 12011
mp 11992 12006 12012
mp 11988 12013 2026
mp 117 11984 12014
imp 11023 251
imp 4066 12016
all 12017
all 12018
imp 12019 89
imp 4086 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
spec 12026 1 2026
imp 1193 11890
imp 510 12030
all 12031
all 12032
imp 12033 89
imp 11876 12034
imp 12035 89
spec 11856 17 2026
mp 11876 2026 2026
= 252 10928
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 10926 12043
imp 12044 89
= 127 10928
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 10926 12050
imp 12051 89
imp 12045 12052
imp 3865 12053
= 252 1154
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 1152 12059
imp 12060 89
imp 11957 12061
imp 4066 12062
all 12063
spec 12064 5 2026
spec 12054 1 12065
mp 510 12066 2026
* 329 511
s 12068
= 7 12069
imp 12070 89
all 12071
imp 12072 89
* 1 12069
+ 12074 5
= 1669 12075
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
imp 12073 12080
imp 12081 89
imp 12082 12045
imp 3865 12083
imp 11023 11957
imp 4066 12085
all 12086
spec 12087 5 2026
spec 12084 1 12088
mp 510 12089 2026
mp 1193 12090 2026
mp 11883 12067 12091
intro 12092
intro 12093
gen 12094
gen 12095
mp 12033 12038 12096
intro 12097
mp 12036 12037 12098
intro 12099
mp 11858 12029 12100
intro 12101
intro 12102
mp 11894 2026 2026
intro 12104
intro 12105
mp 11896 2026 12106
intro 12107
dne 12108
mp 11894 12103 12109
intro 12110
intro 12038
intro 12112
mp 11896 2026 12113
intro 12114
dne 12115
mp 11876 12111 12116
intro 12117
mp 11897 12118 2026
mp 12028 2026 12119
intro 12120
gen 12121
mp 11899 12015 12122
intro 12123
dne 12124
mp 11861 2026 12125
intro 12126
gen 12127
mp 11762 11848 12128
intro 12129
dne 12130
intro 12131
mp 11718 2026 2026
intro 12133
intro 12134
mp 11720 2026 12135
intro 12136
dne 12137
mp 11718 12132 12138
intro 12139
mp 11712 2026 2026
intro 12141
intro 12142
mp 11720 2026 12143
intro 12144
dne 12145
mp 11712 12140 12146
intro 12147
mp 11721 2026 2026
intro 12149
intro 12150
mp 11723 2026 12151
intro 12152
dne 12153
mp 11721 12148 12154
intro 12155
mp 308 2026 2026
intro 12157
intro 12158
mp 11723 2026 12159
intro 12160
dne 12161
mp 308 12156 12162
intro 12163
mp 11724 12164 2026
mp 11756 2026 12165
intro 12166
gen 12167
mp 11726 11743 12168
intro 12169
dne 12170
gen 12171
gen 12172
gen 12173
gen 12174
mp 1178 11709 12175
intro 12176
imp 1161 11890
imp 3606 12178
all 12179
all 12180
imp 12181 89
all 12182
imp 12183 89
imp 451 12184
all 12185
= 25 17
imp 12187 89
all 12188
imp 12189 89
spec 12185 5 2026
spec 92 5 2026
mp 12190 12191 12192
intro 12193
= 169 420
imp 12195 89
all 12196
imp 12197 89
imp 12198 12178
all 12199
all 12200
imp 12201 89
all 12202
imp 12203 89
imp 1000 12204
imp 12185 12205
all 12206
= 2 17
imp 12208 89
all 12209
imp 12210 89
imp 236 1133
all 12212
all 12213
imp 12214 89
all 12215
imp 12216 89
imp 12211 12217
ind 12185
= 0 244
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 242 12224
imp 12225 89
imp 10636 12226
imp 236 12227
all 12228
all 12229
spec 12215 0 2026
= 169 17
imp 12232 89
all 12233
imp 12234 89
spec 181 5 2026
= 330 0
imp 12237 89
all 12238
imp 12239 89
imp 97 6039
imp 12240 12241
= 563 17
imp 12243 89
all 12244
imp 12245 89
imp 108 1746
imp 12246 12247
all 12248
spec 125 6 2026
spec 12249 0 12250
spec 12242 5 12251
mp 236 12252 2026
spec 97 5 2026
mp 12211 12253 12254
mp 12235 12236 12255
intro 12256
dne 12257
intro 12258
intro 12259
gen 12260
gen 12261
mp 12230 12231 12262
intro 12263
intro 12264
mp 12218 12219 12265
mp 451 2026 2026
= 169 531
imp 12268 89
all 12269
imp 12270 89
imp 1193 1091
imp 12271 12272
all 12273
all 12274
imp 12275 89
all 12276
imp 12277 89
imp 10935 89
all 12279
imp 1161 89
all 12281
imp 12282 89
= 511 244
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 242 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
all 12293
spec 746 252 2026
spec 12294 127 12295
spec 12283 5 12296
imp 11000 11964
imp 752 12298
all 12299
all 12300
imp 12301 89
all 12302
imp 12303 89
* 420 252
s 12305
= 169 12306
imp 12307 89
all 12308
imp 12309 89
* 1 12306
+ 12311 17
= 5 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12310 12317
imp 12318 89
imp 12061 11964
imp 399 12320
all 12321
all 12322
imp 12323 89
imp 12319 12324
imp 12325 89
imp 12326 89
all 12327
= 59 395
imp 12329 89
all 12330
imp 12331 89
imp 1716 12332
imp 308 12333
all 12334
* 531 395
s 12336
= 169 12337
imp 12338 89
all 12339
imp 12340 89
* 1 12337
+ 12342 17
= 5 12343
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 12341 12348
imp 12349 89
= 395 1186
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 1184 12355
imp 12356 89
= 112 1186
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 1184 12362
imp 12363 89
imp 12357 12364
imp 510 12365
all 12366
all 12367
imp 12368 89
imp 12350 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 1716 12374
imp 12335 12375
imp 1647 12376
= 59 309
imp 12378 89
all 12379
imp 12380 89
imp 451 12381
imp 308 12382
all 12383
= 5 11519
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 11518 12389
imp 12390 89
= 309 10993
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 10991 12396
imp 12397 89
= 112 10993
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 10991 12403
imp 12404 89
imp 12398 12405
imp 1069 12406
all 12407
all 12408
imp 12409 89
imp 12391 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 4245 12415
imp 12384 12416
imp 4271 12417
all 12418
= 400 1077
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 1075 12424
imp 12425 89
imp 12426 1091
imp 1069 12427
all 12428
all 12429
imp 12430 89
imp 1065 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 451 12436
imp 1058 12437
imp 499 12438
all 12439
all 12440
spec 1107 5 2026
spec 12441 112 12442
spec 12419 17 12443
spec 12377 1 12444
mp 945 12445 2026
imp 4275 12332
imp 308 12447
spec 12448 1 2026
mp 308 12449 2026
imp 5023 108
imp 5257 12451
spec 124 112 10502
spec 12452 252 12453
mp 562 12454 2026
mp 5008 12455 2026
mp 4245 12450 12456
intro 12457
intro 12458
gen 12459
mp 952 12446 12460
= 5197 127
imp 12462 89
all 12463
imp 12464 89
imp 11794 108
imp 11140 12466
spec 124 395 10502
spec 12467 112 12468
* 420 309
s 12470
= 7 12471
imp 12472 89
all 12473
imp 12474 89
* 1 12471
+ 12476 5
= 400 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12475 12482
imp 12483 89
imp 12484 4691
imp 1193 4739
all 12486
= 8 1669
imp 12488 89
all 12489
imp 12490 89
imp 11507 12491
all 12492
all 12493
spec 1112 395 2026
spec 12494 252 12495
spec 12487 17 12496
spec 12485 1 12497
mp 10935 12498 2026
mp 4275 12469 12499
mp 12465 12500 2026
mp 562 12461 12501
imp 11023 12364
imp 7923 12503
all 12504
all 12505
imp 12506 89
all 12507
imp 12508 89
spec 12507 1 2026
imp 2775 89
= 330 309
imp 12512 89
all 12513
imp 12514 89
= 395 11645
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 11644 12520
imp 12521 89
= 127 11645
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
imp 11644 12527
imp 12528 89
imp 12522 12529
imp 12515 12530
= 252 10993
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 10991 12536
imp 12537 89
imp 12398 12538
imp 1605 12539
all 12540
spec 12541 5 2026
spec 12531 1 12542
mp 399 12543 2026
* 329 1669
s 12545
= 7 12546
imp 12547 89
all 12548
imp 12549 89
* 1 12546
+ 12551 5
= 2101 12552
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 12550 12557
imp 12558 89
imp 12559 12522
imp 12515 12560
imp 11047 12398
imp 1605 12562
all 12563
spec 12564 5 2026
spec 12561 1 12565
mp 399 12566 2026
mp 11000 12567 2026
mp 12061 12544 12568
intro 12569
spec 11142 252 11143
spec 11149 252 11150
mp 752 12572 2026
mp 5041 12571 12573
mp 12511 12574 2026
mp 399 12570 12575
mp 11964 2026 12576
intro 12577
* 6 400
s 12579
= 169 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 17
= 127 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
subst 1406 5 252 2026 8075
* 748 511
s 12595
= 7 12596
imp 12597 89
all 12598
imp 12599 89
* 1 12596
+ 12601 5
= 1669 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12600 12607
imp 12608 89
* 4071 400
s 12610
= 7 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 5
= 127 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
= 563 12596
imp 12625 89
all 12626
imp 12627 89
+ 12601 127
= 1669 12629
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 12628 12634
imp 12635 89
* 4071 1669
s 12637
= 1717 12638
imp 12639 89
all 12640
imp 12641 89
* 1 12638
+ 12643 252
= 2101 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 12642 12649
imp 12650 89
= 7 12638
imp 12652 89
all 12653
imp 12654 89
+ 12643 5
= 2101 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12655 12661
imp 12662 89
imp 12663 6112
imp 12651 12664
* 4122 2101
s 12666
= 169 12667
imp 12668 89
all 12669
imp 12670 89
* 1 12667
+ 12672 17
= 2103 12673
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 12671 12678
imp 12679 89
= 7 12667
imp 12681 89
all 12682
imp 12683 89
+ 12672 5
= 2103 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12684 12690
imp 12691 89
imp 12692 104
imp 12680 12693
all 12694
* 329 2103
s 12696
= 169 12697
imp 12698 89
all 12699
imp 12700 89
* 1 12697
+ 12702 17
= 2334 12703
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 12701 12708
imp 12709 89
= 7 12697
imp 12711 89
all 12712
imp 12713 89
+ 12702 5
= 2334 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12714 12720
imp 12721 89
imp 12722 104
imp 12710 12723
all 12724
all 12725
= 2494 664
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 662 12731
imp 12732 89
= 2494 676
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 675 12738
imp 12739 89
imp 12740 104
imp 12733 12741
all 12742
all 12743
all 12744
spec 689 511 2026
spec 12745 400 12746
spec 12726 252 12747
spec 12695 112 12748
spec 12665 1 12749
mp 12636 12750 2026
mp 12609 12751 2026
subst 12624 112 1 12752 2026
intro 12753
* 6 1669
s 12755
= 169 12756
imp 12757 89
all 12758
imp 12759 89
* 1 12756
+ 12761 17
= 2101 12762
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 12760 12767
imp 12768 89
refl 252
law 12770
subst 2431 252 5 12594 12771
subst 12769 5 252 12772 2026
mp 12609 12754 12773
subst 12593 252 5 12594 12774
mp 11964 2026 12775
intro 12776
mp 12511 12578 12777
intro 12778
dne 12779
intro 12780
intro 12781
gen 12782
gen 12783
mp 12301 12510 12784
intro 12785
intro 12786
mp 12323 2026 2026
intro 12788
intro 12789
mp 12325 2026 12790
intro 12791
dne 12792
mp 12323 12787 12793
intro 12794
mp 12319 2026 2026
intro 12796
intro 12797
mp 12325 2026 12798
intro 12799
dne 12800
mp 12319 12795 12801
intro 12802
mp 12326 12803 2026
mp 12509 2026 12804
intro 12805
gen 12806
mp 12328 12502 12807
intro 12808
dne 12809
mp 12304 2026 12810
intro 12811
gen 12812
mp 12280 12297 12813
intro 12814
dne 12815
mp 12278 2026 12816
intro 12817
gen 12818
mp 12183 12267 12819
intro 12820
dne 12821
intro 12822
= 25 168
imp 12824 89
all 12825
imp 12826 89
imp 186 108
imp 12827 12828
spec 124 193 10502
spec 12829 17 12830
spec 102 1 2026
mp 102 12831 12832
mp 1000 12833 2026
mp 451 12823 12834
intro 12835
intro 12836
gen 12837
mp 12207 12266 12838
mp 12186 12194 12839
intro 12840
intro 12841
intro 12842
gen 12843
gen 12844
gen 12845
gen 12846
mp 1146 12177 12847
intro 12848
mp 248 2026 2026
intro 12850
intro 12851
mp 250 2026 12852
intro 12853
dne 12854
+ 5 243
= 12856 127
spec 5255 243 2026
* 5 658
+ 17 12859
= 12860 1
subst 6484 127 244 2026 5089
spec 6250 243 6251
subst 12861 244 127 12862 12863
mp 12857 12858 12864
intro 12865
mp 5257 2026 12866
intro 12867
gen 12868
mp 247 12855 12869
intro 12870
dne 12871
intro 12872
gen 12873
gen 12874
gen 12875
gen 12876
mp 1113 12849 12877
intro 12878
s 9250
* 12880 1
* 12306 17
s 12882
= 12881 12883
imp 12884 89
all 12885
imp 12886 89
imp 1360 12887
all 12888
imp 12889 89
all 12890
imp 204 949
imp 308 12892
all 12893
* 6 395
s 12895
* 12896 1
* 10922 17
s 12898
= 12897 12899
imp 12900 89
all 12901
imp 12902 89
imp 1000 12903
all 12904
imp 12905 89
all 12906
imp 12907 89
imp 12894 12908
imp 945 12909
spec 1017 17 2026
spec 12910 5 12911
mp 499 12912 2026
mp 1058 12913 2026
= 330 12306
imp 12915 89
all 12916
imp 12917 89
+ 12311 112
= 5 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12918 12924
imp 12925 89
imp 1161 11964
imp 399 12927
all 12928
all 12929
imp 12930 89
imp 12926 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
* 658 5
s 12937
* 657 252
+ 12939 17
* 12938 12940
+ 252 12941
= 12942 664
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 662 12947
imp 12948 89
* 12337 112
s 12950
* 12336 309
+ 12952 127
* 12951 12953
+ 309 12954
= 12955 1077
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 1075 12960
imp 12961 89
imp 1084 12962
imp 1069 12963
all 12964
all 12965
imp 12966 89
imp 12949 12967
imp 12968 89
s 643
* 237 127
+ 12971 5
* 12970 12972
+ 127 12973
spec 12934 12974 2026
= 25 657
imp 12976 89
all 12977
imp 12978 89
imp 121 11148
spec 175 5 2026
spec 12980 237 12981
= 128 657
imp 12983 89
all 12984
imp 12985 89
= 25 127
imp 12987 89
all 12988
imp 12989 89
imp 5023 121
imp 4961 12991
spec 5636 112 5637
spec 12992 237 12993
mp 12990 12994 2026
+ 10811 1
= 12996 657
imp 12997 89
all 12998
imp 12999 89
= 128 10811
imp 13001 89
all 13002
imp 13003 89
* 51 252
= 1661 13005
imp 13006 89
all 13007
imp 13008 89
+ 13005 1
= 13010 5
imp 13011 89
all 13012
imp 13013 89
imp 13014 5023
imp 13009 13015
= 5009 17
imp 13017 89
all 13018
imp 13019 89
imp 108 5013
imp 13020 13021
all 13022
spec 125 112 2026
spec 13023 4502 13024
spec 13016 237 13025
= 112 4502
imp 6112 5023
spec 110 112 2026
spec 13028 4502 13029
= 1 10811
spec 56 112 2026
refl 4502
law 13033
subst 13031 4502 112 13032 13034
mp 13027 13030 13035
mp 13004 13026 13036
= 13010 421
imp 13038 89
all 13039
imp 13040 89
imp 5023 13041
imp 9136 13042
= 304 531
imp 13044 89
all 13045
imp 13046 89
+ 4500 1
= 13048 532
imp 13049 89
all 13050
imp 13051 89
imp 108 13052
imp 13047 13053
all 13054
= 13048 148
imp 13056 89
all 13057
imp 13058 89
imp 108 13059
imp 499 13060
all 13061
all 13062
spec 157 51 2026
spec 13063 168 13064
spec 13055 112 13065
spec 13043 112 13066
spec 483 17 2026
mp 9132 13067 13068
mp 5033 13069 5080
mp 13000 13037 13070
mp 12986 12995 13071
mp 12979 12982 13072
mp 662 2026 13073
* 1 12972
+ 13075 127
* 13076 238
+ 13077 5
= 12974 13078
spec 12944 13076 2026
s 1032
* 13081 12940
+ 252 13082
* 1 12940
+ 13084 252
* 13085 658
+ 13086 17
= 13083 13087
* 12306 1
s 13089
* 12305 395
+ 13091 5
* 13090 13092
+ 395 13093
* 1 13092
+ 13095 395
* 13096 12306
+ 13097 5
= 13094 13098
all 13099
* 12337 1
s 13101
* 12336 17
+ 13103 5
* 13102 13104
+ 17 13105
* 1 13104
+ 13107 17
* 13108 12337
+ 13109 5
= 13106 13110
all 13111
all 13112
spec 1030 237 2026
spec 13113 127 13114
spec 13100 5 13115
spec 13088 1 13116
mp 13079 13080 13117
intro 13118
mp 12946 13074 13119
intro 13120
mp 12949 2026 13121
* 1071 1
= 13123 12954
imp 13124 89
all 13125
imp 13126 89
* 11482 1
= 13128 5
imp 13129 89
all 13130
imp 13131 89
+ 400 5
= 13133 11519
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 11518 13138
imp 13139 89
imp 13132 13140
imp 11526 13141
+ 13091 112
* 12883 13143
= 169 11528
imp 13145 89
all 13146
imp 13147 89
+ 11533 17
= 511 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
* 11528 1
= 13157 5
imp 13158 89
all 13159
imp 13160 89
+ 511 5
= 13162 13149
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 13148 13167
imp 13168 89
imp 13161 13169
imp 13156 13170
all 13171
= 169 12069
imp 13173 89
all 13174
imp 13175 89
+ 12074 17
= 1669 13177
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
imp 13176 13182
imp 13183 89
* 12069 1
= 13185 5
imp 13186 89
all 13187
imp 13188 89
+ 1669 5
= 13190 13177
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13176 13195
imp 13196 89
imp 13189 13197
imp 13184 13198
all 13199
all 13200
= 2101 664
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
imp 662 13206
imp 13207 89
+ 2101 5
= 13209 664
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 662 13214
imp 13215 89
imp 1036 13216
imp 13208 13217
all 13218
all 13219
all 13220
spec 1050 395 2026
spec 13221 252 13222
spec 13201 5 13223
spec 13172 1 13224
spec 13142 13144 13225
mp 1084 13226 2026
= 13123 12951
imp 13228 89
all 13229
imp 13230 89
* 748 309
s 13232
* 13233 127
s 13234
= 13128 13235
imp 13236 89
all 13237
imp 13238 89
* 13235 5
= 13128 13240
imp 13241 89
all 13242
imp 13243 89
imp 13239 13244
= 13157 17
imp 13246 89
all 13247
imp 13248 89
= 13157 69
imp 13250 89
all 13251
imp 13252 89
imp 13249 13253
all 13254
spec 893 12880 2026
spec 13255 12883 13256
spec 13245 13143 13257
* 6 309
s 13259
* 13260 1
= 13261 13235
imp 13262 89
all 13263
imp 13264 89
imp 2052 13265
spec 13266 5 2026
mp 1069 13267 2026
mp 13231 13258 13268
mp 13127 13227 13269
intro 13270
intro 13271
gen 13272
gen 13273
mp 12966 13122 13274
intro 13275
mp 12969 12975 13276
intro 13277
mp 12936 2026 13278
intro 13279
gen 13280
mp 12891 12914 13281
intro 13282
dne 13283
intro 13284
intro 13285
intro 13286
gen 13287
gen 13288
gen 13289
gen 13290
mp 1108 12879 13291
intro 13292
mp 662 2026 2026
intro 13294
intro 13295
mp 670 2026 13296
intro 13297
dne 13298
mp 662 2026 13299
mp 668 2026 2026
intro 13301
intro 13302
mp 670 2026 13303
intro 13304
dne 13305
+ 395 17
= 13307 12919
imp 13308 89
all 13309
imp 13310 89
= 13089 17
imp 13312 89
all 13313
+ 309 112
+ 12342 127
= 13315 13316
imp 13317 89
all 13318
imp 13319 89
* 8 12306
+ 13321 112
= 13307 13322
spec 13318 8 2026
* 18 12337
+ 13325 127
= 6227 13326
* 5 12306
+ 13328 112
refl 395
law 13330
subst 2613 395 13329 2026 13331
* 17 12337
+ 13333 127
+ 13334 1
= 13335 13326
* 12337 5
= 1 13337
refl 13089
law 13339
subst 13338 13089 17 2026 13340
subst 1387 17 13089 13341 8698
+ 13334 13337
= 13343 1
* 127 252
* 1 13345
* 5 13345
+ 253 112
+ 13347 13348
+ 5 13349
+ 6865 13350
+ 13346 13351
+ 1 13352
= 1 13326
= 13326 1
+ 13347 253
+ 5 13356
+ 6865 13357
+ 13346 13358
+ 1 13359
+ 13360 112
* 252 395
* 5 13362
* 17 13362
+ 13364 8689
+ 17 13365
+ 691 13366
+ 13363 13367
+ 5 13368
+ 13369 127
= 13370 1
+ 13359 112
+ 1 13372
+ 13368 127
+ 5 13374
= 13375 8
= 13374 1
+ 13358 112
+ 13346 13378
+ 13367 127
+ 13363 13380
+ 13363 1
= 13381 13382
= 13380 1
+ 13357 112
+ 6865 13385
+ 13366 127
+ 691 13387
= 13388 6848
= 13387 1
+ 13356 112
+ 5 13391
+ 13365 127
+ 17 13393
= 13394 25
+ 13365 1
+ 8689 1
+ 13364 13397
= 13396 13398
* 395 309
* 112 13400
+ 13401 5
+ 13402 1
+ 13401 8
= 13403 13404
all 13405
spec 23 13347 2026
spec 13406 253 13407
spec 13399 112 13408
refl 13392
law 13410
subst 13395 13391 13349 13409 13411
+ 13366 1
+ 17 13396
= 13413 13414
+ 112 8
= 159 13416
all 13417
spec 23 5 2026
spec 13418 13356 13419
spec 13415 112 13420
subst 13390 13392 13350 13412 13421
refl 13386
law 13423
subst 13389 13385 13350 13422 13424
+ 13367 1
+ 691 13413
= 13426 13427
+ 6853 5
+ 13429 1
+ 6853 8
= 13430 13431
all 13432
spec 23 6865 2026
spec 13433 13357 13434
spec 13428 112 13435
subst 13384 13386 13351 13425 13436
refl 13379
law 13438
subst 13383 13378 13351 13437 13439
+ 13368 1
+ 13363 13426
= 13441 13442
* 17 13400
+ 13444 5
+ 13445 1
+ 13444 8
= 13446 13447
all 13448
spec 23 13346 2026
spec 13449 13358 13450
spec 13443 112 13451
subst 13377 13379 13352 13440 13452
refl 13373
law 13454
subst 13376 13372 13352 13453 13455
+ 13369 1
+ 5 13441
= 13457 13458
spec 23 1 2026
spec 22 13359 13460
spec 13459 112 13461
subst 13371 13373 13353 13456 13462
= 13326 9291
= 13325 1
+ 13345 252
+ 51 13466
* 13 13467
+ 5 17
+ 13362 395
+ 51 13470
* 13469 13471
= 13472 1
+ 13346 6865
+ 1 13474
+ 13475 13357
+ 13363 691
+ 5 13477
+ 13478 13366
= 13479 1
+ 13474 13357
+ 1 13481
+ 13477 13366
+ 5 13483
= 13484 8
+ 13477 1
+ 13363 6848
= 13486 13487
spec 13449 6865 13450
spec 13488 13357 13489
refl 13482
law 13491
subst 13485 13481 13359 13490 13492
+ 13478 1
+ 5 13486
= 13494 13495
spec 22 13474 13460
spec 13496 13357 13497
subst 13480 13482 13360 13493 13498
* 1 13467
* 5 13467
+ 13500 13501
* 5 13471
* 17 13471
+ 13503 13504
= 13505 1
+ 13475 13501
+ 13478 13504
= 13508 13494
= 13504 1
* 5 51
* 5 13466
+ 13511 13512
* 17 13470
+ 4446 13514
= 13515 1
+ 5 13512
+ 17 13514
= 13518 25
+ 13362 1
* 17 13520
+ 13364 70
= 13521 13522
* 112 8
+ 148 882
= 13524 13525
all 13526
spec 74 5 2026
spec 13527 13345 13528
spec 13523 252 13529
refl 13517
law 13531
subst 13519 13512 13356 13530 13532
+ 1 13514
= 13515 13534
refl 13513
law 13536
subst 13535 13511 5 7870 13537
subst 13516 13517 13357 13533 13538
* 17 304
+ 4446 70
= 13540 13541
spec 13527 51 13528
spec 13542 13466 13543
subst 13510 13513 13357 13539 13544
refl 13507
law 13546
subst 13509 13501 13357 13545 13547
+ 1 13504
= 13505 13549
= 13503 1
* 1 13466
+ 52 13552
* 5 13470
+ 13511 13554
= 13555 1
+ 1 13552
+ 5 13554
= 13558 8
* 5 13520
+ 13363 59
= 13560 13561
spec 74 1 2026
spec 73 13345 13563
spec 13562 252 13564
refl 13557
law 13566
subst 13559 13552 13474 13565 13567
+ 1 13554
= 13555 13569
spec 53 1 2026
refl 13553
law 13572
subst 13570 52 1 13571 13573
subst 13556 13557 13475 13568 13574
* 5 304
+ 13511 59
= 13576 13577
spec 73 51 13563
spec 13578 13466 13579
subst 13551 13553 13475 13575 13580
refl 13502
law 13582
subst 13550 13500 13475 13581 13583
subst 13506 13507 13476 13548 13584
* 13469 1
+ 59 70
= 13586 13587
spec 80 1 2026
spec 79 5 13589
spec 13588 13467 13590
subst 13473 13502 13476 13585 13591
subst 13473 13476 13360 13499 13592
* 13 12306
* 13469 12337
= 13595 13586
= 12337 1
+ 13466 51
+ 13470 51
= 13599 1
+ 51 252
+ 13345 13601
+ 13362 304
+ 51 13520
= 13603 13604
+ 13400 8
+ 13400 1
+ 5 13607
= 13606 13608
all 13609
spec 34 13345 2026
spec 13610 51 13611
spec 13605 252 13612
+ 13345 8219
+ 395 51
+ 13362 13615
= 13616 13520
+ 1 395
= 5009 13618
spec 15 252 2026
spec 13619 51 13620
refl 13614
law 13622
subst 13617 8219 13601 13621 13623
+ 13470 1
+ 13362 5009
= 13625 13626
+ 13400 5
+ 13628 1
= 13629 13606
all 13630
spec 23 13345 2026
spec 13631 252 13632
spec 13627 51 13633
subst 13600 13614 13602 13624 13634
subst 13600 13602 13467 13613 13635
s 13466
= 1 13599
+ 13466 0
s 13639
+ 13470 0
s 13641
= 13642 193
add0 13466
law 13644
refl 13640
law 13646
subst 13643 13639 13466 13645 13647
addS 13466 0
law 13649
subst 13600 13640 13637 13648 13650
refl 13598
law 13652
subst 13638 13598 13637 13651 13653
= 12337 193
= 12336 1
* 8205 252
* 13601 395
= 13658 1
+ 252 13345
spec 13619 13345 13620
+ 13005 13345
* 51 395
+ 13663 13362
+ 1 13362
= 13664 13665
spec 56 252 2026
refl 13662
law 13668
subst 13666 13005 252 13667 13669
* 13601 1
+ 55 6486
= 13671 13672
spec 4525 127 4526
spec 13673 252 13674
subst 13659 13662 13660 13670 13675
subst 13659 13660 13466 13661 13676
= 12336 7955
= 531 1
= 1 8219
= 8219 1
+ 127 0
s 13682
= 7795 193
add0 127
law 13685
refl 13683
law 13687
subst 13684 13682 127 13686 13688
addS 127 0
law 13690
subst 13681 13683 420 13689 13691
refl 8217
law 13693
subst 13680 8217 420 13692 13694
subst 13679 8217 8205 8222 13695
refl 12305
law 13697
subst 13678 420 8205 13696 13698
subst 13656 13657 13466 13677 13699
refl 12306
law 13701
subst 13655 12305 13466 13700 13702
subst 13597 13637 13598 13654 13703
subst 13597 13598 13467 13636 13704
refl 13594
law 13706
subst 13596 12306 13467 13705 13707
= 13325 12342
spec 6250 1 6251
refl 13321
law 13711
subst 13709 8 13 13710 13712
subst 13465 13594 13468 13708 13713
subst 13465 13468 13360 13593 13714
refl 13322
law 13716
subst 13464 13321 13360 13715 13717
subst 13355 13361 13353 13463 13718
subst 13354 13322 13353 13719 13717
+ 13350 13475
+ 8689 127
+ 13364 13722
+ 17 13723
+ 13724 13478
= 13725 1
+ 6865 13349
+ 13346 13727
+ 1 13728
+ 5 13729
+ 691 13723
+ 13363 13731
+ 5 13732
+ 17 13733
= 13734 1
+ 5 13728
+ 1 13736
+ 17 13732
+ 5 13738
= 13739 8
= 13738 1
+ 5 13727
+ 13346 13742
+ 17 13731
+ 13363 13744
= 13745 13382
+ 17 6848
+ 691 25
= 13747 13748
+ 5 113
= 13416 13750
all 13751
spec 34 5 2026
spec 13752 6865 13753
spec 13749 13349 13754
refl 13743
law 13756
subst 13746 13742 13351 13755 13757
+ 17 13382
+ 13363 25
= 13759 13760
spec 13752 13346 13753
spec 13761 13727 13762
subst 13741 13743 13352 13758 13763
refl 13737
law 13765
subst 13740 13736 13352 13764 13766
spec 13752 1 13753
spec 32 13728 13768
subst 13735 13737 13353 13767 13769
+ 13349 13475
+ 5 13771
+ 13723 13478
+ 17 13773
= 13774 25
= 13773 1
+ 6865 13348
+ 13346 13777
+ 1 13778
+ 13347 13779
+ 691 13722
+ 13363 13781
+ 5 13782
+ 13364 13783
= 13784 1
+ 13347 13778
+ 1 13786
+ 13364 13782
+ 5 13788
= 13789 8
= 13788 1
+ 13347 13777
+ 13346 13792
+ 13364 13781
+ 13363 13794
= 13795 13382
+ 13364 6848
+ 13364 1
+ 691 13798
= 13797 13799
+ 13401 1
+ 5 13801
= 13404 13802
all 13803
spec 34 13347 2026
spec 13804 6865 13805
spec 13800 13348 13806
refl 13793
law 13808
subst 13796 13792 13727 13807 13809
+ 13364 13382
+ 13363 13798
= 13811 13812
spec 13804 13346 13805
spec 13813 13777 13814
subst 13791 13793 13728 13810 13815
refl 13787
law 13817
subst 13790 13786 13728 13816 13818
+ 13364 8
+ 5 13798
= 13820 13821
spec 13804 1 13805
spec 13822 13778 13823
subst 13785 13787 13729 13819 13824
+ 13348 13475
+ 13347 13826
+ 13722 13478
+ 13364 13828
= 13829 13798
= 13828 1
+ 6865 112
+ 13346 13832
+ 1 13833
+ 253 13834
+ 691 127
+ 13363 13836
+ 5 13837
+ 8689 13838
= 13839 1
+ 253 13833
+ 1 13841
+ 8689 13837
+ 5 13843
= 13844 8
= 13843 1
+ 253 13832
+ 13346 13847
+ 8689 13836
+ 13363 13849
= 13850 13382
+ 8689 6848
+ 691 13397
= 13852 13853
+ 9713 8
+ 9713 1
+ 5 13856
= 13855 13857
all 13858
spec 34 253 2026
spec 13859 6865 13860
spec 13854 112 13861
refl 13848
law 13863
subst 13851 13847 13777 13862 13864
+ 8689 13382
+ 13363 13397
= 13866 13867
spec 13859 13346 13860
spec 13868 13832 13869
subst 13846 13848 13778 13865 13870
refl 13842
law 13872
subst 13845 13841 13778 13871 13873
+ 8689 8
+ 5 13397
= 13875 13876
spec 13859 1 13860
spec 13877 13833 13878
subst 13840 13842 13779 13874 13879
+ 112 13475
+ 253 13881
+ 127 13478
+ 8689 13883
= 13884 13397
= 13883 1
+ 112 13474
+ 1 13887
+ 127 13477
+ 5 13889
= 13890 8
= 13889 1
+ 112 6865
+ 13346 13893
+ 127 691
+ 13363 13895
= 13896 13382
= 128 9291
spec 15 112 2026
spec 13898 6865 13899
refl 13894
law 13901
subst 13897 13893 13832 13900 13902
+ 127 13382
+ 13363 128
= 13904 13905
+ 252 8
+ 5 1661
= 13907 13908
all 13909
spec 34 112 2026
spec 13910 13346 13911
spec 13906 6865 13912
subst 13892 13894 13833 13903 13913
refl 13888
law 13915
subst 13891 13887 13833 13914 13916
spec 13910 1 13911
spec 8212 13474 13918
subst 13886 13888 13834 13917 13919
refl 13882
law 13921
subst 13885 13881 13834 13920 13922
+ 13722 1
+ 8689 128
= 13924 13925
+ 9713 5
+ 13927 1
= 13928 13855
all 13929
spec 23 253 2026
spec 13930 112 13931
spec 13926 13475 13932
subst 13831 13882 13835 13923 13933
subst 13831 13835 13779 13880 13934
refl 13827
law 13936
subst 13830 13826 13779 13935 13937
+ 13723 1
+ 13364 13924
= 13939 13940
spec 13406 13348 13407
spec 13941 13475 13942
subst 13776 13827 13780 13938 13943
subst 13776 13780 13729 13825 13944
refl 13772
law 13946
subst 13775 13771 13729 13945 13947
+ 13724 1
+ 17 13939
= 13949 13950
spec 13418 13349 13419
spec 13951 13475 13952
subst 13726 13772 13730 13948 13953
subst 13726 13730 13353 13770 13954
+ 13350 13089
+ 13724 13337
= 13957 13949
= 13337 1
* 13467 1
* 13471 5
= 13961 1
* 13466 1
+ 55 13963
* 13470 5
+ 218 13965
= 13966 1
+ 1 13963
+ 5 13965
= 13969 8
= 13965 1
* 13345 1
+ 13972 6486
* 13362 5
+ 13974 3848
= 13975 1
+ 13346 6486
+ 13363 3848
= 13978 13382
* 395 1
= 13980 7955
spec 66 252 2026
spec 13981 1 13982
refl 13977
law 13984
subst 13979 6486 6865 13983 13985
+ 1 3848
= 13975 13987
= 13974 1
* 127 6865
* 252 691
= 13991 1
* 8091 252
* 253 1
* 5 6486
= 13994 13995
spec 85 127 8087
spec 13996 252 13997
* 3607 252
* 2053 395
= 14000 7955
= 6486 6865
spec 66 127 2026
spec 14002 1 14003
refl 13999
law 14005
subst 14001 3607 8091 14004 14006
= 1 14000
* 3848 1
* 395 59
= 14009 14010
all 14011
spec 86 127 2026
spec 14012 1 14013
spec 8104 252 14014
subst 14008 13999 13990 14015 14006
subst 13992 13999 13993 14007 14016
subst 13992 13993 13346 13998 14017
* 127 6486
* 252 3848
= 14020 6486
refl 14019
law 14022
subst 14021 6486 6865 13983 14023
* 13362 1
* 252 13980
= 14025 14026
spec 14012 252 14013
spec 14027 1 14028
subst 13989 14019 13990 14024 14029
subst 13989 13990 13346 14018 14030
refl 13973
law 14032
subst 13988 13972 13346 14031 14033
subst 13976 13977 13474 13986 14034
* 13470 1
+ 14025 13980
= 14036 14037
* 13628 1
* 13400 1
+ 14040 59
= 14039 14041
all 14042
spec 80 13345 2026
spec 14043 252 14044
spec 14038 1 14045
subst 13971 13973 13474 14035 14046
refl 13968
law 14048
subst 13970 13963 13474 14047 14049
+ 1 13965
= 13966 14051
spec 56 1 2026
refl 13964
law 14054
subst 14052 55 1 14053 14055
subst 13967 13968 13475 14050 14056
* 13471 1
+ 55 14036
= 14058 14059
spec 4525 13466 4526
spec 14060 1 14061
subst 13962 13964 13475 14057 14062
= 13337 64
subst 14064 12306 13467 13705 13340
subst 13959 13960 13475 14063 14065
refl 13956
law 14067
subst 13958 13089 13475 14066 14068
+ 1 13337
= 13343 14070
= 13334 1
= 13334 9291
= 13333 1
= 13333 70
refl 13328
law 14076
subst 14075 12306 13467 13705 14077
subst 14074 13501 13357 13545 14078
refl 13329
law 14080
subst 14073 13328 13357 14079 14081
subst 14072 13385 13350 13422 14082
+ 13329 13089
refl 14084
law 14085
subst 14071 13329 13350 14083 14086
subst 13344 13956 13721 14069 14087
subst 13344 13721 13353 13955 14088
subst 13344 13353 13322 13720 14089
subst 13336 13089 17 13342 14090
subst 13327 13329 395 13332 14091
mp 13323 13324 14092
intro 14093
mp 13320 2026 14094
intro 14095
gen 14096
mp 13314 2026 14097
intro 14098
dne 14099
mp 13311 2026 14100
intro 14101
gen 14102
mp 667 13306 14103
intro 14104
dne 14105
mp 1041 13300 14106
intro 14107
intro 14108
intro 14109
gen 14110
gen 14111
gen 14112
gen 14113
gen 14114
mp 1051 13293 14115
intro 14116
* 422 1430
+ 112 14118
= 14119 1
* 1 355
* 1 6125
* 112 112
* 17 14123
* 1 14124
+ 17 6125
+ 5 14126
+ 14125 14127
+ 14122 14128
+ 14121 14129
+ 64 14130
* 5 1430
+ 14132 112
* 14133 420
+ 14134 17
= 1 14135
= 14135 1
+ 14125 14126
+ 14122 14138
+ 14121 14139
+ 64 14140
+ 14141 5
* 5 10662
* 112 127
* 5 14144
* 127 127
* 112 14146
* 5 14147
+ 112 14144
+ 14148 14149
+ 14145 14150
+ 14143 14151
+ 1307 14152
+ 14153 17
= 14154 1
+ 14140 5
+ 64 14156
+ 14152 17
+ 1307 14158
= 14159 6124
= 14158 1
+ 14139 5
+ 14121 14162
+ 14151 17
+ 14143 14164
+ 14143 1
= 14165 14166
= 14164 1
+ 14138 5
+ 14122 14169
+ 14150 17
+ 14145 14171
+ 14145 1
= 14172 14173
= 14171 1
+ 14126 5
+ 14125 14176
+ 14149 17
+ 14148 14178
+ 14148 1
= 14179 14180
= 14178 1
+ 5 6125
+ 17 14183
+ 112 25
+ 17 113
= 14185 14186
spec 8213 5 8214
spec 14187 6125 14188
+ 6125 5
+ 17 14190
+ 14144 17
+ 112 14192
= 14193 113
+ 14144 1
+ 1 14144
= 14195 14196
spec 15 6125 2026
spec 14197 5 14198
refl 14191
law 14200
subst 14194 14190 14183 14199 14201
+ 14149 1
+ 112 14195
= 14203 14204
spec 8231 6125 8232
spec 14205 5 14206
subst 14182 14191 14184 14202 14207
subst 14182 14184 14127 14189 14208
refl 14177
law 14210
subst 14181 14176 14127 14209 14211
+ 14150 1
+ 14148 14203
= 14213 14214
* 252 252
* 127 14216
* 17 14217
+ 14218 5
+ 14219 1
+ 14218 8
= 14220 14221
all 14222
spec 23 14125 2026
spec 14223 14126 14224
spec 14215 5 14225
subst 14175 14177 14128 14212 14226
refl 14170
law 14228
subst 14174 14169 14128 14227 14229
+ 14151 1
+ 14145 14213
= 14231 14232
* 17 13345
+ 14234 5
+ 14235 1
+ 14234 8
= 14236 14237
all 14238
spec 23 14122 2026
spec 14239 14138 14240
spec 14233 5 14241
subst 14168 14170 14129 14230 14242
refl 14163
law 14244
subst 14167 14162 14129 14243 14245
+ 14152 1
+ 14143 14231
= 14247 14248
* 17 1219
+ 14250 5
+ 14251 1
+ 14250 8
= 14252 14253
all 14254
spec 23 14121 2026
spec 14255 14139 14256
spec 14249 5 14257
subst 14161 14163 14130 14246 14258
refl 14157
law 14260
subst 14160 14156 14130 14259 14261
+ 14153 1
+ 1307 14247
= 14263 14264
+ 14190 1
+ 6125 8
= 14266 14267
all 14268
spec 23 64 2026
spec 14269 14140 14270
spec 14265 5 14271
subst 14155 14157 14131 14262 14272
= 14135 42
= 14134 1
+ 14122 17
+ 64 14276
* 14277 8154
+ 14145 112
+ 1307 14279
* 14280 8205
= 14281 1
+ 64 14121
+ 14283 14139
+ 1307 14143
+ 14285 1
+ 1307 14166
= 14286 14287
spec 14269 14121 14270
spec 14288 14139 14289
* 64 8154
* 14276 8154
+ 14291 14292
* 1307 8205
* 14279 8205
+ 14294 14295
= 14296 1
+ 14283 14292
+ 14285 14295
= 14299 14286
= 14295 1
+ 14122 14125
+ 14302 14126
+ 14145 14148
+ 14304 1
+ 14145 14180
= 14305 14306
spec 14239 14125 14240
spec 14307 14126 14308
* 14122 8154
* 17 8154
+ 14310 14311
* 14145 8205
* 112 8205
+ 14313 14314
= 14315 1
+ 14302 14311
+ 14304 14314
= 14318 14305
= 14314 1
+ 4446 6125
+ 4448 14144
= 14322 14196
refl 14321
law 14324
subst 14323 4446 17 4454 14325
spec 4466 112 4472
subst 14320 14321 14126 14326 14327
refl 14317
law 14329
subst 14319 14311 14126 14328 14330
+ 1 14314
= 14315 14332
= 14313 1
* 14122 51
* 14122 112
+ 14335 14336
* 14145 51
* 14145 127
+ 14338 14339
= 14340 1
+ 14122 14336
+ 14145 14339
= 14343 14173
= 14339 1
* 6125 112
* 1 14346
* 14144 127
* 5 14348
= 14349 59
* 14144 1
* 112 3607
= 14351 14352
all 8101
spec 86 17 2026
spec 14354 112 14355
spec 14353 112 14356
refl 14347
law 14358
subst 14350 14346 14124 14357 14359
* 14145 1
* 5 14351
= 14361 14362
spec 85 6125 8087
spec 14363 112 14364
subst 14345 14347 14125 14360 14365
refl 14342
law 14367
subst 14344 14336 14125 14366 14368
+ 1 14339
= 14340 14370
spec 53 14122 2026
refl 14337
law 14373
subst 14371 14335 14122 14372 14374
subst 14341 14342 14302 14369 14375
* 14145 304
+ 14338 14361
= 14377 14378
* 14234 8
* 14234 5
* 14234 1
+ 14381 14382
= 14380 14383
all 14384
spec 74 14122 2026
spec 14385 51 14386
spec 14379 112 14387
subst 14334 14337 14302 14376 14388
refl 14312
law 14390
subst 14333 14310 14302 14389 14391
subst 14316 14317 14303 14331 14392
* 14279 1
+ 14361 882
= 14394 14395
* 14235 1
+ 14382 59
= 14397 14398
all 14399
spec 80 14122 2026
spec 14400 17 14401
spec 14396 8154 14402
subst 14301 14312 14303 14393 14403
subst 14301 14303 14139 14309 14404
refl 14298
law 14406
subst 14300 14292 14139 14405 14407
+ 1 14295
= 14296 14409
= 14294 1
* 64 51
* 64 112
+ 14412 14413
* 1307 51
* 1307 127
+ 14415 14416
= 14417 1
+ 64 14413
+ 1307 14416
= 14420 6124
* 1307 1
* 5 70
= 14422 14423
spec 85 5 8087
spec 14424 112 14425
refl 14419
law 14427
subst 14421 14413 14121 14426 14428
+ 1 14416
= 14417 14430
spec 53 64 2026
refl 14414
law 14433
subst 14431 14412 64 14432 14434
subst 14418 14419 14283 14429 14435
* 1307 304
+ 14415 14422
= 14437 14438
* 6125 8
* 6125 5
* 6125 1
+ 14441 14442
= 14440 14443
all 14444
spec 74 64 2026
spec 14445 51 14446
spec 14439 112 14447
subst 14411 14414 14283 14436 14448
refl 14293
law 14450
subst 14410 14291 14283 14449 14451
subst 14297 14298 14284 14408 14452
* 14280 1
+ 14422 14394
= 14454 14455
* 14190 1
+ 14442 59
= 14457 14458
all 14459
spec 80 64 2026
spec 14460 14276 14461
spec 14456 8154 14462
subst 14282 14293 14284 14453 14463
subst 14282 14284 14141 14290 14464
* 14277 329
* 14280 420
= 14467 14454
spec 13898 51 13899
= 1 8217
= 8217 1
= 13683 193
add0 112
law 14473
refl 8184
law 14475
subst 14472 7902 112 14474 14476
addS 112 0
law 14478
subst 14471 8184 329 14477 14479
refl 8181
law 14481
subst 14470 8181 329 14480 14482
subst 6107 8181 8154 14469 14483
refl 14466
law 14485
subst 14468 329 8154 14484 14486
* 1 420
= 14134 14488
= 14133 1
+ 64 14122
+ 14491 17
+ 1307 14145
+ 14493 1
+ 1307 14173
= 14494 14495
spec 14269 14122 14270
spec 14496 17 14497
= 14133 6227
= 14132 1
* 1 14183
* 5 25
+ 1307 59
= 14502 14503
spec 73 5 13563
spec 14504 6125 14505
= 14132 59
= 1430 1
= 1430 42
spec 8092 17 8093
refl 1020
law 14511
subst 14509 934 6125 14510 14512
subst 14508 14190 14183 14199 14513
refl 1023
law 14515
subst 14507 1020 14183 14514 14516
subst 14500 14501 14491 14506 14517
refl 1024
law 14519
subst 14499 1023 14491 14518 14520
subst 14490 14492 14277 14498 14521
refl 1025
law 14523
subst 14489 1024 14277 14522 14524
subst 14275 14466 14278 14487 14525
subst 14275 14278 14141 14465 14526
refl 1026
law 14528
subst 14274 1025 14141 14527 14529
subst 14137 14142 14131 14273 14530
subst 14136 1026 14131 14531 14529
+ 14125 14183
+ 14122 14533
+ 14121 14534
+ 64 14535
+ 17 14536
+ 17 14144
+ 14148 14538
+ 14145 14539
+ 14143 14540
+ 1307 14541
+ 112 14542
= 14543 1
+ 17 14535
+ 64 14545
+ 112 14541
+ 1307 14547
= 14548 6124
= 14547 1
+ 17 14534
+ 14121 14551
+ 112 14540
+ 14143 14553
= 14554 14166
= 14553 1
+ 17 14533
+ 14122 14557
+ 112 14539
+ 14145 14559
= 14560 14173
= 14559 1
+ 14125 14184
+ 112 14538
+ 14148 14564
= 14565 14180
refl 14563
law 14567
subst 14566 14184 14127 14189 14568
+ 112 14180
+ 14148 113
= 14570 14571
spec 8213 14125 8214
spec 14572 14183 14573
subst 14562 14563 14128 14569 14574
refl 14558
law 14576
subst 14561 14557 14128 14575 14577
+ 112 14173
+ 14145 113
= 14579 14580
spec 8213 14122 8214
spec 14581 14533 14582
subst 14556 14558 14129 14578 14583
refl 14552
law 14585
subst 14555 14551 14129 14584 14586
+ 112 14166
+ 14143 113
= 14588 14589
spec 8213 14121 8214
spec 14590 14534 14591
subst 14550 14552 14130 14587 14592
refl 14546
law 14594
subst 14549 14545 14130 14593 14595
+ 112 6124
+ 1307 113
= 14597 14598
spec 8213 64 8214
spec 14599 14535 14600
subst 14544 14546 14131 14596 14601
= 14119 113
= 14118 1
+ 1 798
+ 51 14605
* 14606 14183
+ 5 452
+ 51 14608
* 14609 14538
= 14610 1
+ 14121 14302
+ 64 14612
+ 14183 14613
+ 14143 14304
+ 1307 14615
+ 14538 14616
= 14617 1
+ 14125 6125
+ 14122 14619
+ 14121 14620
+ 64 14621
+ 5 14622
+ 14148 14144
+ 14145 14624
+ 14143 14625
+ 1307 14626
+ 17 14627
= 14628 1
+ 5 14621
+ 64 14630
+ 17 14626
+ 1307 14632
= 14633 6124
= 14632 1
+ 5 14620
+ 14121 14636
+ 17 14625
+ 14143 14638
= 14639 14166
= 14638 1
+ 5 14619
+ 14122 14642
+ 17 14624
+ 14145 14644
= 14645 14173
+ 17 14180
+ 14148 25
= 14647 14648
spec 13752 14125 13753
spec 14649 6125 14650
refl 14643
law 14652
subst 14646 14642 14533 14651 14653
+ 17 14173
+ 14145 25
= 14655 14656
spec 13752 14122 13753
spec 14657 14619 14658
subst 14641 14643 14534 14654 14659
refl 14637
law 14661
subst 14640 14636 14534 14660 14662
+ 17 14166
+ 14143 25
= 14664 14665
spec 13752 14121 13753
spec 14666 14620 14667
subst 14635 14637 14535 14663 14668
refl 14631
law 14670
subst 14634 14630 14535 14669 14671
+ 17 6124
+ 1307 25
= 14673 14674
spec 13752 64 13753
spec 14675 14621 14676
subst 14629 14631 14536 14672 14677
+ 6125 14613
+ 5 14679
+ 14144 14616
+ 17 14681
= 14682 25
= 14681 1
+ 6125 14612
+ 64 14685
+ 14144 14615
+ 1307 14687
= 14688 6124
= 14687 1
+ 6125 14302
+ 14121 14691
+ 14144 14304
+ 14143 14693
= 14694 14166
= 14693 1
+ 6125 14125
+ 14122 14697
+ 14144 14148
+ 14145 14699
= 14700 14173
spec 14197 14125 14198
refl 14698
law 14703
subst 14701 14697 14619 14702 14704
+ 14144 14173
+ 14145 14195
= 14706 14707
+ 13345 8
+ 13345 1
+ 5 14710
= 14709 14711
all 14712
spec 34 6125 2026
spec 14713 14122 14714
spec 14708 14125 14715
subst 14696 14698 14620 14705 14716
refl 14692
law 14718
subst 14695 14691 14620 14717 14719
+ 14144 14166
+ 14143 14195
= 14721 14722
spec 14713 14121 14714
spec 14723 14302 14724
subst 14690 14692 14621 14720 14725
refl 14686
law 14727
subst 14689 14685 14621 14726 14728
+ 14144 6124
+ 1307 14195
= 14730 14731
spec 14713 64 14714
spec 14732 14612 14733
subst 14684 14686 14622 14729 14734
refl 14680
law 14736
subst 14683 14679 14622 14735 14737
+ 14538 1
+ 17 14195
= 14739 14740
spec 13418 6125 13419
spec 14741 14613 14742
subst 14618 14680 14623 14738 14743
subst 14618 14623 14536 14678 14744
* 51 14183
* 14605 14183
+ 14746 14747
* 51 14538
* 14608 14538
+ 14749 14750
= 14751 1
+ 14183 14747
+ 14538 14750
= 14754 14739
= 14750 1
+ 14121 14125
+ 14491 14757
+ 14143 14148
+ 14493 14759
= 14760 1
+ 14122 14757
+ 64 14762
+ 14145 14759
+ 1307 14764
= 14765 6124
+ 14145 14166
+ 14143 14173
= 14767 14768
+ 14234 1
+ 5 14770
= 14237 14771
all 14772
spec 34 14122 2026
spec 14773 14121 14774
spec 14769 14125 14775
refl 14763
law 14777
subst 14766 14762 14612 14776 14778
spec 14496 14757 14497
subst 14761 14763 14613 14779 14780
* 798 14183
+ 14501 14782
* 5 14538
* 452 14538
+ 14784 14785
= 14786 1
+ 14491 14782
+ 14493 14785
= 14789 14494
= 14785 1
* 798 5
* 798 6125
+ 14792 14793
* 452 17
* 452 14144
+ 14795 14796
= 14797 1
+ 14121 14793
+ 14143 14796
= 14800 14166
= 14796 1
* 112 6125
* 1 14803
* 127 14144
* 5 14805
= 14806 59
= 14805 1
* 934 112
* 1429 127
= 14810 8091
refl 14809
law 14812
subst 14811 934 6125 14510 14813
= 1 14810
* 1429 1
* 127 882
= 14816 14817
spec 8105 17 8106
spec 14818 112 14819
subst 14815 14809 14803 14820 14813
subst 14808 14809 14346 14814 14821
subst 14808 14346 14124 14357 14822
refl 14804
law 14824
subst 14807 14803 14124 14823 14825
spec 8086 6125 8088
subst 14802 14804 14125 14826 14827
refl 14799
law 14829
subst 14801 14793 14125 14828 14830
+ 1 14796
= 14797 14832
= 14795 1
* 1 148
* 5 146
= 14836 59
spec 8092 5 8093
refl 14835
law 14839
subst 14837 148 355 14838 14840
spec 8086 5 8088
subst 14834 14835 14121 14841 14842
refl 14794
law 14844
subst 14833 14792 14121 14843 14845
subst 14798 14799 14757 14831 14846
* 452 25
+ 14795 8084
= 14848 14849
* 10233 8
* 10233 5
* 10233 1
+ 14852 14853
= 14851 14854
all 14855
spec 74 798 2026
spec 14856 5 14857
spec 14850 6125 14858
subst 14791 14794 14757 14847 14859
refl 14788
law 14861
subst 14790 14782 14757 14860 14862
+ 1 14785
= 14786 14864
refl 14783
law 14866
subst 14865 14501 14491 14506 14867
subst 14787 14788 14758 14863 14868
* 14608 1
+ 59 8084
= 14870 14871
spec 79 798 13589
spec 14872 14183 14873
subst 14756 14783 14758 14869 14874
subst 14756 14758 14613 14781 14875
refl 14753
law 14877
subst 14755 14747 14613 14876 14878
+ 1 14750
= 14751 14880
= 14749 1
* 51 6125
+ 218 14883
* 51 14144
+ 4500 14885
= 14886 1
+ 5 14883
+ 17 14885
= 14889 25
spec 56 6125 2026
refl 14888
law 14892
subst 14890 14883 6125 14891 14893
+ 1 14885
= 14886 14895
spec 56 5 2026
refl 14884
law 14898
subst 14896 218 5 14897 14899
subst 14887 14888 14183 14894 14900
* 51 25
+ 4500 55
= 14902 14903
* 51 8
+ 218 55
= 14905 14906
all 14907
spec 74 51 2026
spec 14908 5 14909
spec 14904 6125 14910
subst 14882 14884 14183 14901 14911
refl 14748
law 14913
subst 14881 14746 14183 14912 14914
subst 14752 14753 14614 14879 14915
* 14609 1
+ 55 14870
= 14917 14918
spec 4525 14605 4526
spec 14919 14183 14920
subst 14611 14748 14614 14916 14921
subst 14611 14614 14536 14745 14922
* 14606 1020
* 14609 1430
= 14925 14917
refl 14924
law 14927
subst 14926 1020 14183 14514 14928
* 1 1430
= 14118 14930
= 422 1
+ 14605 51
+ 14608 51
= 14934 1
+ 51 798
+ 1 14936
+ 5 304
+ 51 8
= 14938 14939
spec 34 1 2026
spec 33 51 14941
spec 14940 798 14942
+ 798 51
+ 1 14944
+ 452 51
+ 5 14946
= 14947 8
+ 1 452
= 10228 14949
spec 15 798 2026
spec 14950 51 14951
refl 14945
law 14953
subst 14948 14944 14936 14952 14954
+ 14608 1
+ 5 10228
= 14956 14957
spec 22 798 13460
spec 14958 51 14959
subst 14935 14945 14937 14955 14960
subst 14935 14937 14606 14943 14961
s 14605
= 1 14934
+ 14605 0
s 14965
+ 14608 0
s 14967
= 14968 193
add0 14605
law 14970
refl 14966
law 14972
subst 14969 14965 14605 14971 14973
addS 14605 0
law 14975
subst 14935 14966 14963 14974 14976
refl 14933
law 14978
subst 14964 14933 14963 14977 14979
= 422 193
= 421 1
* 8154 1
* 8205 5
= 14984 1
+ 55 882
+ 218 1439
= 14987 1
+ 1 882
+ 5 1439
= 14990 8
refl 14989
law 14992
subst 14991 882 798 8094 14993
+ 1 1439
= 14987 14995
refl 14986
law 14997
subst 14996 55 1 14053 14998
subst 14988 14989 14605 14994 14999
* 8205 1
+ 55 3607
= 15001 15002
spec 4525 112 4526
spec 15003 1 15004
subst 14985 14986 14605 15000 15005
= 421 64
refl 616
law 15008
subst 15007 329 8154 14484 15009
subst 14982 14983 14605 15006 15010
refl 1019
law 15012
subst 14981 616 14605 15011 15013
subst 14932 14963 14933 14980 15014
subst 14932 14933 14606 14962 15015
refl 1021
law 15017
subst 14931 1019 14606 15016 15018
subst 14604 14924 14607 14929 15019
subst 14604 14607 14536 14923 15020
refl 1022
law 15022
subst 14603 1021 14536 15021 15023
subst 14120 14537 14131 14602 15024
subst 14120 14131 1026 14532 15025
gen 15026
gen 15027
gen 15028
gen 15029
mp 1031 14117 15030
intro 15031
imp 1000 12887
all 15033
imp 15034 89
all 15035
imp 15036 89
imp 204 15037
all 15038
spec 15038 1 2026
spec 92 1 2026
mp 92 15040 15041
intro 15042
imp 628 12887
all 15044
imp 15045 89
all 15046
imp 15047 89
imp 292 15048
imp 15038 15049
all 15050
= 7 0
imp 15052 89
all 15053
imp 15054 89
imp 15055 1009
all 15056
imp 15057 89
all 15058
imp 15059 89
imp 97 15060
ind 15038
s 9185
* 15063 1
* 238 0
s 15065
= 15064 15066
imp 15067 89
all 15068
imp 15069 89
imp 15055 15070
all 15071
spec 15058 0 2026
spec 181 1 2026
imp 97 186
imp 236 15075
imp 108 6039
imp 1742 15077
all 15078
spec 125 193 2026
spec 15079 0 15080
spec 15076 1 15081
mp 15055 15082 2026
mp 97 15083 5611
mp 180 15074 15084
intro 15085
dne 15086
intro 15087
gen 15088
mp 15072 15073 15089
intro 15090
intro 15091
mp 15061 15062 15092
spec 12829 5 12830
mp 102 15094 12832
mp 292 15095 2026
mp 204 2026 15096
* 12337 17
s 15098
= 12897 15099
imp 15100 89
all 15101
imp 15102 89
imp 9587 15103
all 15104
imp 15105 89
all 15106
imp 15107 89
* 961 5
= 15109 13090
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
* 1071 5
= 15116 13102
imp 15117 89
all 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
imp 1360 15123
imp 5033 15124
imp 12335 15125
imp 1647 15126
imp 4245 12381
imp 308 15128
all 15129
* 1148 5
s 13128
= 15131 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 292 15139
imp 5257 15140
imp 15130 15141
imp 4271 15142
all 15143
= 59 400
imp 15145 89
all 15146
imp 15147 89
imp 562 15148
imp 308 15149
all 15150
* 1180 5
* 11627 1
s 15153
= 15152 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
imp 292 15161
imp 956 15162
imp 15151 15163
imp 2143 15164
all 15165
all 15166
spec 977 112 2026
spec 15167 17 15168
spec 15144 17 15169
spec 15127 5 15170
mp 945 15171 2026
mp 952 15172 2026
mp 5903 15173 5931
mp 1201 15174 2026
* 13233 17
s 15176
= 13261 15177
imp 15178 89
all 15179
imp 15180 89
imp 9602 15181
all 15182
imp 15183 89
all 15184
imp 15185 89
= 7 748
imp 15187 89
all 15188
imp 15189 89
* 12580 1
* 12611 17
s 15192
= 15191 15193
imp 15194 89
all 15195
imp 15196 89
imp 15190 15197
all 15198
imp 15199 89
all 15200
imp 15201 89
* 127 15177
+ 15203 17
* 13233 15204
s 15205
= 13261 15206
imp 15207 89
all 15208
imp 15209 89
imp 9602 15210
all 15211
* 17 13090
+ 15213 1
spec 15200 15214 2026
* 1180 1
= 15216 5
imp 15217 89
all 15218
imp 15219 89
s 13337
* 12951 15221
* 112 15221
+ 15223 5
* 12337 15224
s 15225
= 1 15206
* 13233 1
s 15228
* 127 15229
+ 15230 1
* 13233 15231
s 15232
* 13235 15229
= 15233 15234
* 12611 1
s 15236
* 5 15237
+ 15238 1
* 12611 15239
s 15240
* 12611 5
s 15242
* 15243 15237
= 15241 15244
all 15245
spec 988 12337 2026
spec 15246 112 15247
spec 15235 5 15248
refl 15226
law 15250
subst 15227 15226 15222 15249 15251
imp 6429 89
* 13235 15177
= 13261 15254
imp 15255 89
all 15256
imp 15257 89
* 12611 252
s 15259
= 15216 15260
imp 15261 89
all 15262
imp 15263 89
* 15260 5
= 15216 15265
imp 15266 89
all 15267
imp 15268 89
imp 15264 15269
= 13185 17
imp 15271 89
all 15272
imp 15273 89
= 13185 69
imp 15275 89
all 15276
imp 15277 89
imp 15274 15278
all 15279
* 193 395
s 15281
spec 893 15282 2026
spec 15280 12951 15283
spec 15270 15221 15284
= 15191 15260
imp 15286 89
all 15287
imp 15288 89
imp 2052 15289
spec 15290 1 2026
spec 210 1 2026
spec 209 127 15292
spec 896 1 2026
spec 895 127 15294
mp 9602 15295 2026
mp 1716 15293 15296
mp 15253 15297 2026
mp 1438 15291 15298
mp 13265 15285 15299
mp 15258 2026 15300
intro 15301
* 12611 112
s 15303
* 15260 15304
= 15191 15305
imp 15306 89
all 15307
imp 15308 89
subst 1950 1 127 2026 2191
* 748 400
s 15311
* 15312 1
= 15313 5
imp 15314 89
all 15315
imp 15316 89
* 15221 12951
= 1 15254
* 13235 1
* 1 13235
= 15320 15321
spec 66 12951 2026
spec 15322 15221 15323
refl 15222
law 15325
subst 15319 15222 15318 15324 15326
* 11597 1
= 15328 15177
imp 15329 89
all 15330
imp 15331 89
= 15313 15304
imp 15333 89
all 15334
imp 15335 89
* 15304 5
= 15313 15337
imp 15338 89
all 15339
imp 15340 89
imp 15336 15341
* 4071 511
s 15343
* 15344 1
= 15345 17
imp 15346 89
all 15347
imp 15348 89
= 15345 69
imp 15350 89
all 15351
imp 15352 89
imp 15349 15353
all 15354
spec 893 11568 2026
spec 15355 15221 15356
spec 15342 12951 15357
* 11568 17
= 15359 15221
spec 15330 17 2026
mp 15360 15361 2026
intro 15362
mp 15332 15358 15363
subst 15317 15318 15222 15327 15364
subst 15309 127 1 15310 15365
mp 15258 2026 15366
intro 15367
mp 15253 15302 15368
intro 15369
dne 15370
subst 15220 15222 15226 15252 15371
intro 15372
gen 15373
mp 15212 15215 15374
intro 15375
mp 15202 2026 15376
intro 15377
gen 15378
mp 15112 2026 15379
intro 15380
dne 15381
mp 15186 2026 15382
intro 15383
gen 15384
mp 15115 15175 15385
intro 15386
dne 15387
mp 15108 2026 15388
intro 15389
gen 15390
mp 15036 15097 15391
intro 15392
dne 15393
intro 15394
intro 15395
gen 15396
mp 15051 15093 15397
mp 15039 15043 15398
intro 15399
intro 15400
gen 15401
gen 15402
mp 1018 15032 15403
intro 15404
s 148
* 17 15406
+ 15407 5
* 112 15408
s 15409
= 15410 1
* 17 17
* 5 15412
* 1 15413
+ 6584 1307
+ 15414 15415
+ 51 15416
s 934
* 15418 15406
= 1 15419
= 15419 1
+ 51 1307
+ 51 6584
* 15422 15423
+ 51 6125
+ 51 355
* 15425 15426
= 15427 1
+ 15414 1307
+ 15423 15429
* 5 14124
+ 15431 6125
+ 15426 15432
= 15433 1
+ 6584 15429
+ 51 15435
+ 355 15432
+ 51 15437
= 15438 304
+ 15431 1
+ 355 15440
+ 355 1
+ 15431 15442
= 15441 15443
+ 10662 8
+ 10662 1
+ 5 15446
= 15445 15447
all 15448
spec 34 6584 2026
spec 15449 15414 15450
spec 15444 1307 15451
refl 15436
law 15453
subst 15439 15435 15416 15452 15454
+ 15426 1
+ 51 15442
= 15456 15457
+ 4521 1
= 15459 14939
all 15460
spec 23 51 2026
spec 15461 6584 15462
spec 15458 15429 15463
subst 15434 15436 15417 15455 15464
* 51 15423
* 1307 15423
+ 15466 15467
* 51 15426
* 6125 15426
+ 15469 15470
= 15471 1
+ 15423 15467
+ 15426 15470
= 15474 15456
= 15470 1
+ 1307 15414
spec 6128 15414 6129
* 1307 6584
+ 14415 15479
* 6125 51
* 6125 355
+ 15481 15482
= 15483 1
+ 1307 15479
+ 6125 15482
= 15486 6126
= 15482 1
* 1 15412
* 5 15489
* 5 14123
* 17 15491
= 15492 1
* 64 15412
spec 14424 15412 14425
* 59 15412
* 69 14123
* 1 14123
= 15497 15498
= 70 6584
spec 66 5 2026
spec 15500 1 15501
refl 15496
law 15503
subst 15499 59 64 15502 15504
= 1 15497
* 148 1
* 112 59
= 15507 15508
all 15509
spec 86 5 2026
spec 15510 1 15511
spec 84 15412 15512
subst 15506 15496 15490 15513 15504
subst 15493 15496 15494 15505 15514
subst 15493 15494 15414 15495 15515
* 17 6584
* 5 15517
* 112 355
* 17 15519
= 15520 70
= 15519 1
* 6584 17
* 355 1
* 5 882
= 15524 15525
spec 85 17 8087
spec 15526 17 15527
* 70 17
* 148 112
= 15530 798
spec 6117 1 6118
refl 15529
law 15533
subst 15531 70 6584 15532 15534
= 1 15530
spec 14354 1 14355
spec 15509 17 15537
subst 15536 15529 15517 15538 15534
subst 15522 15529 15523 15535 15539
subst 15522 15523 15489 15528 15540
refl 15518
law 15542
subst 15521 15517 15489 15541 15543
* 17 882
= 14442 15545
spec 15510 17 15511
spec 15546 6584 15547
subst 15488 15518 15490 15544 15548
subst 15488 15490 15414 15516 15549
refl 15485
law 15551
subst 15487 15479 15414 15550 15552
+ 1 15482
= 15483 15554
spec 53 1307 2026
refl 15480
law 15557
subst 15555 14415 1307 15556 15558
subst 15484 15485 15477 15553 15559
* 6125 304
+ 15481 14442
= 15561 15562
* 14144 8
* 14144 5
+ 15565 14351
= 15564 15566
all 15567
spec 74 1307 2026
spec 15568 51 15569
spec 15563 6584 15570
subst 15476 15480 15477 15560 15571
subst 15476 15477 15429 15478 15572
refl 15473
law 15574
subst 15475 15467 15429 15573 15575
+ 1 15470
= 15471 15577
= 15469 1
* 51 51
* 51 6584
+ 15580 15581
* 51 355
+ 15580 15583
= 15584 1
+ 51 15581
+ 51 15583
= 15587 304
spec 56 6584 2026
refl 15586
law 15590
subst 15588 15581 6584 15589 15591
+ 1 15583
= 15584 15593
spec 56 51 2026
refl 15582
law 15596
subst 15594 15580 51 15595 15597
subst 15585 15586 15423 15592 15598
* 51 304
+ 15580 55
= 15600 15601
spec 14908 51 14909
spec 15602 6584 15603
subst 15579 15582 15423 15599 15604
refl 15468
law 15606
subst 15578 15466 15423 15605 15607
subst 15472 15473 15430 15576 15608
* 15425 1
+ 55 14442
= 15610 15611
spec 4525 1307 4526
spec 15612 15423 15613
subst 15428 15468 15430 15609 15614
subst 15428 15430 15417 15465 15615
* 15422 979
* 15425 15406
= 15618 15610
= 15406 1
+ 6584 51
+ 1 355
= 15442 15622
spec 15 6584 2026
spec 15623 51 15624
s 6584
+ 355 51
= 1 15627
= 15627 1
+ 6584 0
s 15630
+ 355 0
s 15632
= 15633 193
add0 6584
law 15635
refl 15631
law 15637
subst 15634 15630 6584 15636 15638
addS 6584 0
law 15640
subst 15629 15631 15626 15639 15641
refl 15621
law 15643
subst 15628 15621 15626 15642 15644
= 15406 193
refl 979
law 15647
subst 15646 70 6584 15532 15648
subst 15620 15626 15621 15645 15649
subst 15620 15621 15423 15625 15650
refl 15617
law 15652
subst 15619 979 15423 15651 15653
* 1 15406
= 15419 15655
= 15418 1
+ 1307 51
spec 6128 51 6129
s 1307
+ 6125 51
= 1 15661
= 15661 1
+ 1307 0
s 15664
+ 6125 0
s 15666
= 15667 193
add0 1307
law 15669
refl 15665
law 15671
subst 15668 15664 1307 15670 15672
addS 1307 0
law 15674
subst 15663 15665 15660 15673 15675
refl 15658
law 15677
subst 15662 15658 15660 15676 15678
= 15418 193
refl 984
law 15681
subst 15680 69 1307 6119 15682
subst 15657 15660 15658 15679 15683
subst 15657 15658 15422 15659 15684
refl 985
law 15686
subst 15656 984 15422 15685 15687
subst 15421 15617 15424 15654 15688
subst 15421 15424 15417 15616 15689
subst 15420 985 15417 15690 15687
+ 15416 51
+ 355 6125
+ 15431 15693
+ 15694 51
= 15695 1
+ 51 15415
+ 15414 15697
+ 15431 304
+ 51 15440
= 15699 15700
* 17 14147
+ 15702 8
+ 15702 1
+ 5 15704
= 15703 15705
all 15706
spec 34 15414 2026
spec 15707 51 15708
spec 15701 15415 15709
+ 15415 51
+ 15414 15711
+ 15693 51
+ 15431 15713
= 15714 15440
= 15713 1
+ 6584 15422
+ 355 304
= 15718 15457
spec 15449 51 15450
spec 15719 1307 15720
+ 6584 15658
+ 355 15661
= 15723 15442
refl 15722
law 15725
subst 15724 15658 15422 15659 15726
+ 15693 1
+ 355 6126
= 15728 15729
+ 10662 5
+ 15731 1
= 15732 15445
all 15733
spec 23 6584 2026
spec 15734 1307 15735
spec 15730 51 15736
subst 15716 15722 15717 15727 15737
subst 15716 15717 15697 15721 15738
refl 15712
law 15740
subst 15715 15711 15697 15739 15741
+ 15694 1
+ 15431 15728
= 15743 15744
+ 15702 5
+ 15746 1
= 15747 15703
all 15748
spec 23 15414 2026
spec 15749 15415 15750
spec 15745 51 15751
subst 15696 15712 15698 15742 15752
subst 15696 15698 15417 15710 15753
s 15416
= 1 15695
+ 15416 0
s 15757
+ 15694 0
s 15759
= 15760 193
add0 15416
law 15762
refl 15758
law 15764
subst 15761 15757 15416 15763 15765
addS 15416 0
law 15767
subst 15696 15758 15755 15766 15768
refl 15692
law 15770
subst 15756 15692 15755 15769 15771
= 15410 193
= 15409 1
* 1 1307
+ 15775 5
+ 1 15776
* 17 15777
* 5 6125
+ 15779 17
+ 5 15780
* 112 15781
= 15782 1
* 17 15776
+ 70 15784
* 112 15780
+ 148 15786
= 15787 1
+ 6584 15784
+ 355 15786
= 15790 15442
= 15786 1
* 17 15775
+ 15793 69
* 112 15779
+ 15795 934
= 15796 1
+ 15414 69
+ 15431 934
= 15799 15440
refl 15798
law 15801
subst 15800 69 1307 6119 15802
= 15796 6238
= 15795 1
* 17 1307
* 1 15806
* 5 14803
= 15808 59
= 14803 1
* 1307 17
spec 15546 17 15547
* 69 17
= 14809 798
refl 15813
law 15815
subst 15814 69 1307 6119 15816
= 1 14809
* 934 1
* 112 70
= 15819 15820
spec 14354 5 14355
spec 15821 17 15822
subst 15818 15813 15806 15823 15816
subst 15810 15813 15811 15817 15824
subst 15810 15811 15413 15812 15825
refl 15807
law 15827
subst 15809 15806 15413 15826 15828
* 6584 1307
spec 15526 1307 15527
* 70 1307
* 148 6125
= 15833 14122
refl 15832
law 15835
subst 15834 70 6584 15532 15836
= 1 15833
spec 15509 1307 15537
subst 15838 15832 15793 15839 15836
subst 15805 15832 15830 15837 15840
subst 15805 15830 15807 15831 15841
subst 15805 15807 15414 15829 15842
refl 15794
law 15844
subst 15804 15793 15414 15843 15845
subst 15797 15798 15429 15803 15846
+ 15779 1
* 112 15848
+ 15795 882
= 15849 15850
spec 4470 15775 4471
spec 15851 5 15852
subst 15792 15794 15429 15847 15853
refl 15789
law 15855
subst 15791 15784 15429 15854 15856
+ 1 15786
= 15787 15858
refl 15785
law 15860
subst 15859 70 6584 15532 15861
subst 15788 15789 15435 15857 15862
spec 4470 1 4471
spec 13526 15776 15864
subst 15783 15785 15435 15863 15865
subst 15783 15435 15416 15452 15866
= 15409 882
= 15408 1
+ 15776 1
+ 15780 5
= 15871 1
+ 15775 13
+ 15779 8
+ 5 15848
= 15874 15875
* 17 14144
+ 15877 8
+ 15877 1
+ 5 15879
= 15878 15880
all 15881
spec 34 15775 2026
spec 15882 1 15883
spec 15876 5 15884
+ 15775 8
+ 15779 18
= 15887 15848
refl 15886
law 15889
subst 15888 8 13 13710 15890
+ 15780 1
+ 15779 25
= 15892 15893
+ 15877 5
+ 15895 1
= 15896 15878
all 15897
spec 23 15775 2026
spec 15898 5 15899
spec 15894 1 15900
subst 15872 15886 15873 15891 15901
subst 15872 15873 15777 15885 15902
= 15408 13
= 15407 1
* 5 15423
* 17 15426
= 15907 1
+ 5 15775
spec 6250 15775 6251
* 5 6584
+ 13511 15911
* 17 355
+ 4446 15913
= 15914 1
+ 5 15911
+ 17 15913
= 15917 25
= 15913 1
* 64 17
spec 14424 17 14425
* 59 17
* 69 112
= 15923 798
refl 15922
law 15925
subst 15924 59 64 15502 15926
= 1 15923
spec 84 17 15512
subst 15928 15922 15911 15929 15926
subst 15919 15922 15920 15927 15930
subst 15919 15920 15775 15921 15931
refl 15916
law 15933
subst 15918 15911 15775 15932 15934
+ 1 15913
= 15914 15936
refl 15912
law 15938
subst 15937 13511 5 7870 15939
subst 15915 15916 15909 15935 15940
spec 13542 6584 13543
subst 15908 15912 15909 15941 15942
subst 15908 15909 15776 15910 15943
= 15407 70
refl 980
law 15946
subst 15945 979 15423 15651 15947
subst 15905 15906 15776 15944 15948
refl 981
law 15950
subst 15904 980 15776 15949 15951
subst 15869 15870 15777 15903 15952
refl 982
law 15954
subst 15868 981 15777 15953 15955
subst 15774 15778 15416 15867 15956
refl 983
law 15958
subst 15773 982 15416 15957 15959
subst 15411 15755 15692 15772 15960
subst 15411 15692 15417 15754 15961
subst 15411 15417 985 15691 15962
gen 15963
gen 15964
gen 15965
mp 989 15405 15966
intro 15967
* 10922 5
* 11568 1
s 15970
= 15969 15971
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
= 58 252
imp 15979 89
all 15980
spec 12334 193 2026
spec 483 1 2026
mp 483 15982 15983
imp 1117 186
imp 3606 15985
spec 15079 17 15080
spec 15986 112 15987
+ 193 5
= 15989 17
spec 998 5 2026
+ 6 17
= 15992 1
+ 51 13
+ 168 5
= 1 15995
= 15995 1
+ 6223 5
= 15998 1
+ 51 18
= 16000 304
refl 14939
law 16002
subst 16001 8 13 13710 16003
+ 6223 1
+ 51 25
= 16005 16006
spec 15461 5 15462
spec 16007 1 16008
subst 15999 14939 15994 16004 16009
= 15995 13
refl 7
law 16012
subst 16011 6 4521 6272 16013
subst 15997 15459 15994 16010 16014
subst 15996 7 15994 16015 16013
+ 304 5
spec 15461 1 15462
spec 15460 5 16018
= 15992 42
= 6 1
spec 15 1 2026
spec 14 51 16022
= 1 6249
= 6249 1
s 3657
= 6257 193
add0 1
law 16028
refl 16026
law 16030
subst 16027 3657 1 16029 16031
addS 1 0
law 16033
subst 16025 16026 193 16032 16034
refl 8962
law 16036
subst 16024 8962 193 16035 16037
subst 16021 8962 304 16023 16038
refl 15989
law 16040
subst 16020 193 304 16039 16041
subst 15993 16017 15994 16019 16042
subst 15993 15994 7 16016 16043
subst 15993 7 17 2026 16044
mp 15990 15991 16045
intro 16046
mp 1000 15988 16047
mp 5173 16048 2026
mp 1360 15984 16049
* 12471 5
s 15328
= 16051 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
* 10922 1
* 10921 10921
* 10921 16061
s 16062
= 16060 16063
imp 16064 89
all 16065
= 304 10921
imp 16067 89
all 16068
imp 16069 89
spec 932 957 2026
= 304 421
imp 16072 89
all 16073
imp 16074 89
imp 308 16075
imp 9136 16076
spec 816 168 2026
spec 16077 252 16078
mp 9132 16079 13068
mp 4271 16080 2026
mp 16070 16071 16081
* 531 400
s 16083
* 16084 5
s 15313
= 16085 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
* 420 17
* 420 12470
* 16094 16095
+ 16096 5
* 12471 16097
= 16098 16052
imp 16099 89
all 16100
imp 16101 89
* 329 10921
* 5494 16103
+ 16104 1
spec 16091 16105 2026
* 10922 16105
* 11568 16104
s 16108
= 16107 16109
spec 16100 16104 2026
= 16098 1
* 10922 16104
+ 16113 16060
* 12471 16096
+ 16115 16051
= 16116 1
+ 16113 16063
* 12470 12470
* 12470 16119
s 16120
+ 16115 16121
= 16122 1
* 1070 16104
s 16124
+ 16113 16125
* 11481 16096
s 16127
+ 16115 16128
= 16129 1
+ 10922 1070
* 16131 16104
s 16132
+ 12471 11481
* 16134 16096
s 16135
* 1 16096
s 16137
= 16136 16138
= 1 11597
= 11597 1
+ 329 168
* 16142 395
s 16143
+ 420 329
* 16145 309
s 16146
= 16147 1
+ 10921 1070
s 16149
= 1 16134
+ 12471 1
+ 12470 1
s 16153
= 16152 16154
spec 11 10921 2026
spec 16155 1070 16156
refl 16131
law 16158
subst 16151 16131 16150 16157 16159
= 16147 193
* 16145 1
+ 600 616
= 16162 16163
+ 531 5
* 16165 1
* 531 1
+ 16167 59
= 16166 16168
all 16169
spec 80 329 2026
spec 16170 168 16171
spec 16164 395 16172
refl 16144
law 16174
subst 16161 16143 16149 16173 16175
subst 16148 16150 16131 16160 16176
s 7978
= 11597 16178
+ 329 17
s 16180
= 1 16145
addS 329 17
law 16183
refl 16142
law 16185
subst 16182 16142 16181 16184 16186
= 531 193
+ 420 112
= 1 16189
refl 16180
law 16191
subst 16190 16180 127 2026 16192
refl 420
law 16194
subst 16188 127 16180 16193 16195
subst 13679 16181 16142 16187 16196
refl 11568
law 16198
subst 16179 420 16142 16197 16199
subst 16141 16144 16131 16177 16200
subst 16140 11568 16131 16201 16199
refl 16133
law 16203
subst 16139 16131 11568 16202 16204
+ 16113 16124
s 16206
+ 16115 16127
s 16208
= 16209 193
= 1 16135
* 16134 1
* 12471 1
* 11481 1
+ 16213 16214
= 16212 16215
+ 16084 5
* 16217 1
* 16084 1
+ 16219 59
= 16218 16220
all 16221
spec 80 10922 2026
spec 16222 1070 16223
spec 16216 16104 16224
refl 16132
law 16226
subst 16211 16132 16206 16225 16227
refl 16207
law 16229
subst 16210 16206 16132 16228 16230
addS 16113 16124
law 16232
subst 16130 16207 16133 16231 16233
subst 16130 16133 16109 16205 16234
+ 16115 193
= 16122 16236
= 1 16127
= 16127 1
* 168 5494
* 395 16103
* 16240 16241
* 309 16095
* 1 16243
= 16244 16120
* 329 16094
= 1 16246
= 16246 1
* 329 9197
* 329 17
* 420 16250
= 16251 600
refl 16249
law 16253
subst 16252 9197 395 2026 16254
+ 15779 355
+ 1307 16256
+ 5 16257
= 1 16251
= 16251 1
+ 5 1307
* 8154 16261
* 8205 14126
= 16263 1
+ 16261 16256
+ 14126 1
+ 17 6126
= 16266 16267
spec 13418 1307 13419
spec 16268 16256 16269
* 51 16261
* 112 16261
+ 16271 16272
* 51 14126
* 127 14126
+ 16274 16275
= 16276 1
+ 16261 16272
+ 14126 16275
= 16279 16266
= 16275 1
+ 355 15779
+ 1 10662
= 15446 16283
spec 15 355 2026
spec 16284 15779 16285
* 112 1307
+ 148 16287
* 127 6125
+ 146 16289
= 16290 1
+ 355 16287
+ 10662 16289
= 16293 15446
= 16289 1
* 5 934
* 17 1429
= 16297 70
refl 16296
law 16299
subst 16298 934 6125 14510 16300
* 355 17
* 10662 1
* 17 3607
= 16303 16304
spec 15510 112 15511
spec 16305 17 16306
* 148 17
* 146 112
= 16309 798
refl 16308
law 16311
subst 16310 148 355 14838 16312
= 1 16309
* 146 1
* 127 70
= 16315 16316
spec 8105 5 8106
spec 16317 17 16318
subst 16314 16308 16287 16319 16312
subst 16295 16308 16302 16313 16320
subst 16295 16302 16296 16307 16321
subst 16295 16296 15779 16301 16322
refl 16292
law 16324
subst 16294 16287 15779 16323 16325
+ 1 16289
= 16290 16327
refl 16288
law 16329
subst 16328 148 355 14838 16330
subst 16291 16292 16282 16326 16331
* 127 25
+ 146 3607
= 16333 16334
* 252 8
+ 2053 6486
= 16336 16337
all 16338
spec 74 112 2026
spec 16339 5 16340
spec 16335 1307 16341
subst 16281 16288 16282 16332 16342
subst 16281 16282 16256 16286 16343
refl 16278
law 16345
subst 16280 16272 16256 16344 16346
+ 1 16275
= 16276 16348
= 16274 1
* 51 1307
+ 218 16351
+ 4500 14883
= 16353 1
+ 5 16351
+ 17 14883
= 16356 25
spec 56 1307 2026
refl 16355
law 16359
subst 16357 16351 1307 16358 16360
+ 1 14883
= 16353 16362
refl 16352
law 16364
subst 16363 218 5 14897 16365
subst 16354 16355 16261 16361 16366
spec 14904 1307 14910
subst 16350 16352 16261 16367 16368
refl 16273
law 16370
subst 16349 16271 16261 16369 16371
subst 16277 16278 16265 16347 16372
spec 15003 16261 15004
subst 16264 16273 16265 16373 16374
subst 16264 16265 16258 16270 16375
* 8154 9197
* 8205 16250
= 16378 15001
= 16250 1
* 6223 5
* 8154 17
= 16382 1
+ 218 69
+ 4500 934
= 16385 1
+ 5 69
+ 17 934
= 16388 25
refl 16387
law 16390
subst 16389 69 1307 6119 16391
= 16385 6238
refl 16384
law 16394
subst 16393 218 5 14897 16395
subst 16386 16387 16261 16392 16396
= 14983 14986
spec 4525 17 4526
spec 16398 5 16399
subst 16383 16384 16261 16397 16400
= 16250 6584
refl 9197
law 16403
subst 16402 168 6223 8195 16404
subst 16380 16381 16261 16401 16405
refl 16377
law 16407
subst 16379 9197 16261 16406 16408
* 1 16250
= 16251 16410
subst 16411 329 8154 14484 16254
subst 16260 16377 16262 16409 16412
subst 16260 16262 16258 16376 16413
subst 16259 16249 16258 16414 16254
+ 5 355
* 6223 16416
+ 17 10662
* 8154 16418
= 16419 1
+ 1307 15779
+ 16416 16421
+ 6125 15877
+ 16418 16423
= 16424 1
+ 355 16421
+ 5 16426
+ 10662 16423
+ 17 16428
= 16429 25
= 16428 1
+ 1307 16282
+ 10662 15877
+ 6125 16433
= 16434 6126
refl 16432
law 16436
subst 16435 16282 16256 16286 16437
+ 10662 6126
+ 6125 15446
= 16439 16440
+ 1219 8
+ 1219 1
+ 5 16443
= 16442 16444
all 16445
spec 34 355 2026
spec 16446 1307 16447
spec 16441 15779 16448
subst 16431 16432 16257 16438 16449
refl 16427
law 16451
subst 16430 16426 16257 16450 16452
+ 16418 1
+ 17 15446
= 16454 16455
spec 13418 355 13419
spec 16456 16421 16457
subst 16425 16427 16258 16453 16458
* 51 16416
* 17 16416
+ 16460 16461
* 51 16418
* 112 16418
+ 16463 16464
= 16465 1
+ 16416 16461
+ 16418 16464
= 16468 16454
= 16464 1
+ 69 15913
* 112 10662
+ 934 16472
= 16473 1
+ 1307 15913
+ 6125 16472
= 16476 6126
= 16472 1
* 1307 112
spec 15546 112 15547
* 934 127
= 16481 8091
refl 15923
law 16483
subst 16482 69 1307 6119 16484
= 1 16481
spec 15821 112 15822
subst 16486 15923 15913 16487 16484
subst 16478 15923 16479 16485 16488
subst 16478 16479 15779 16480 16489
refl 16475
law 16491
subst 16477 15913 15779 16490 16492
+ 1 16472
= 16473 16494
refl 16471
law 16496
subst 16495 69 1307 6119 16497
subst 16474 16475 16421 16493 16498
* 112 25
+ 934 882
= 16500 16501
spec 4470 5 4471
spec 16502 355 16503
subst 16470 16471 16421 16499 16504
refl 16467
law 16506
subst 16469 16461 16421 16505 16507
+ 1 16464
= 16465 16509
= 16463 1
+ 218 15583
* 51 10662
+ 4500 16513
= 16514 1
+ 5 15583
+ 17 16513
= 16517 25
spec 56 355 2026
refl 16516
law 16520
subst 16518 15583 355 16519 16521
+ 1 16513
= 16514 16523
refl 16512
law 16525
subst 16524 218 5 14897 16526
subst 16515 16516 16416 16522 16527
spec 14904 355 14910
subst 16511 16512 16416 16528 16529
refl 16462
law 16531
subst 16510 16460 16416 16530 16532
subst 16466 16467 16422 16508 16533
spec 16398 16416 16399
subst 16420 16462 16422 16534 16535
subst 16420 16422 16258 16459 16536
* 6223 5494
* 8154 16094
= 16539 14983
= 16094 1
* 8154 5
* 8205 17
= 16543 1
+ 218 148
+ 4500 146
= 16546 1
+ 5 148
+ 17 146
= 16549 25
refl 16548
law 16551
subst 16550 148 355 14838 16552
+ 1 146
= 16546 16554
refl 16545
law 16556
subst 16555 218 5 14897 16557
subst 16547 16548 16416 16553 16558
spec 15003 5 15004
subst 16544 16545 16416 16559 16560
= 16094 6584
refl 5494
law 16563
subst 16562 329 8154 14484 16564
subst 16541 16542 16416 16561 16565
refl 16538
law 16567
subst 16540 5494 16416 16566 16568
* 1 16094
= 16246 16570
refl 16240
law 16572
subst 16571 168 6223 8195 16573
subst 16248 16538 16417 16569 16574
subst 16248 16417 16258 16537 16575
subst 16248 16258 16249 16415 16576
subst 16248 16249 10921 16255 16577
subst 16247 16240 10921 16578 16573
* 12470 1
= 16580 16120
= 1 16243
= 16243 1
* 395 329
* 16584 10921
* 309 420
* 16586 12470
* 1 12470
= 16587 16588
* 309 1
= 16590 7978
spec 66 395 2026
spec 16591 329 16592
refl 16585
law 16594
subst 16589 16584 10921 16593 16595
= 1 16587
* 16586 1
* 309 600
= 16598 16599
* 2171 1
* 400 59
= 16601 16602
all 16603
spec 86 395 2026
spec 16604 329 16605
spec 16600 10921 16606
subst 16597 16585 16241 16607 16595
subst 16583 16585 16061 16596 16608
refl 16241
law 16610
subst 16582 16241 16061 16609 16611
refl 16062
law 16613
subst 16581 16061 16241 16612 16614
subst 16245 10921 16240 16579 16615
* 16094 1
* 11481 16617
* 16246 16590
= 16618 16619
* 11527 59
* 400 1
* 421 16622
= 16621 16623
all 16624
* 531 17
* 16626 59
* 532 70
= 16627 16628
all 16629
all 16630
spec 940 168 2026
spec 16631 395 16632
spec 16625 5494 16633
spec 16620 16103 16634
subst 16239 16242 16062 16616 16635
refl 16124
law 16637
subst 16238 16124 16062 16636 16638
refl 16118
law 16640
subst 16237 16062 16124 16639 16641
subst 16123 16126 16109 16235 16642
+ 16115 1
= 16116 16644
refl 16114
law 16646
subst 16645 16060 16063 2026 16647
subst 16117 16118 16109 16643 16648
+ 16096 1
* 12471 16650
+ 16115 16213
= 16651 16652
* 16084 8
+ 16085 16219
= 16654 16655
all 16656
spec 74 10922 2026
spec 16657 16104 16658
spec 16653 1 16659
subst 16112 16114 16109 16649 16660
mp 16110 16111 16661
intro 16662
mp 16102 16106 16663
intro 16664
mp 16093 2026 16665
intro 16666
gen 16667
mp 16066 16082 16668
intro 16669
dne 16670
mp 16059 2026 16671
intro 16672
gen 16673
mp 15981 16050 16674
intro 16675
dne 16676
mp 15978 2026 16677
intro 16678
gen 16679
mp 291 2026 16680
intro 16681
dne 16682
intro 16683
intro 16684
intro 16685
intro 16686
gen 16687
gen 16688
gen 16689
gen 16690
mp 978 15968 16691
intro 16692
* 1429 69
= 16694 1
* 112 83
* 112 69
* 127 16697
= 16698 1
* 112 14423
* 146 148
= 1 16701
spec 16317 70 16318
refl 936
law 16704
subst 16702 936 16700 16703 16705
= 16698 3607
= 16697 1
* 17 148
= 1 16709
= 16709 1
= 16709 70
refl 14423
law 16713
subst 16712 70 6584 15532 16714
subst 16711 15911 15775 15932 16715
subst 16710 14423 15775 16716 16714
* 17 64
= 16287 1
* 1 69
= 16296 59
refl 16720
law 16722
subst 16721 69 1307 6119 16723
* 6584 5
spec 15526 5 15527
* 70 5
= 16308 6584
refl 16727
law 16729
subst 16728 70 6584 15532 16730
= 1 16308
spec 15509 5 15537
subst 16732 16727 16718 16733 16730
subst 16719 16727 16725 16731 16734
subst 16719 16725 16720 16726 16735
subst 16719 16720 15775 16724 16736
= 16697 882
refl 83
law 16739
subst 16738 59 64 15502 16740
subst 16708 16718 15775 16737 16741
subst 16708 15775 14423 16717 16742
refl 16696
law 16744
subst 16707 83 14423 16743 16745
subst 16699 16700 936 16706 16746
spec 14818 59 14819
subst 16695 16696 936 16747 16748
gen 16749
gen 16750
gen 16751
gen 16752
mp 941 16693 16753
intro 16754
* 17 15412
s 16756
= 9200 16757
imp 16758 89
all 16759
imp 16760 89
s 59
* 6 16762
= 16763 927
spec 16759 16762 2026
s 64
* 193 16766
* 1 1
* 1 16768
s 16769
= 16767 16770
* 6 5
s 16772
* 9954 16773
= 16774 1
+ 16768 16769
+ 16768 16776
+ 16768 16777
+ 1 16778
+ 1 16779
+ 1 16780
+ 51 16781
+ 51 16782
* 193 193
* 193 16784
s 16785
* 6 6
* 6 16787
s 16788
= 1 16789
= 16789 1
+ 16782 51
+ 925 926
+ 925 16793
+ 925 16794
+ 5 16795
+ 5 16796
+ 5 16797
+ 51 16798
+ 16799 51
= 16800 1
+ 16781 51
+ 51 16802
+ 16798 51
+ 51 16804
= 16805 304
= 16804 1
+ 51 16780
+ 1 16808
spec 14940 16780 14942
+ 16780 51
+ 1 16811
+ 16797 51
+ 5 16813
= 16814 8
= 16813 1
+ 51 16779
+ 1 16817
spec 14940 16779 14942
+ 16779 51
+ 1 16820
+ 16796 51
+ 5 16822
= 16823 8
= 16822 1
+ 51 16778
+ 1 16826
spec 14940 16778 14942
+ 16778 51
+ 1 16829
+ 16795 51
+ 5 16831
= 16832 8
= 16831 1
+ 51 16777
+ 16768 16835
+ 925 304
+ 925 1
+ 51 16838
= 16837 16839
+ 15412 8
+ 15412 1
+ 5 16842
= 16841 16843
all 16844
spec 34 16768 2026
spec 16845 51 16846
spec 16840 16777 16847
+ 16777 51
+ 16768 16849
+ 16794 51
+ 925 16851
= 16852 16838
= 16851 1
+ 51 16776
+ 16768 16855
spec 16840 16776 16847
+ 16776 51
+ 16768 16858
+ 16793 51
+ 925 16860
= 16861 16838
= 16860 1
+ 51 16769
+ 16768 16864
spec 16840 16769 16847
+ 16769 51
+ 16768 16867
+ 926 51
+ 925 16869
= 16870 16838
+ 926 1
+ 1 926
= 16872 16873
spec 15 16769 2026
spec 16874 51 16875
refl 16868
law 16877
subst 16871 16867 16864 16876 16878
+ 16793 1
+ 925 16872
= 16880 16881
+ 15412 5
+ 16883 1
= 16884 16841
all 16885
spec 23 16768 2026
spec 16886 16769 16887
spec 16882 51 16888
subst 16863 16868 16865 16879 16889
subst 16863 16865 16855 16866 16890
refl 16859
law 16892
subst 16862 16858 16855 16891 16893
+ 16794 1
+ 925 16880
= 16895 16896
spec 16886 16776 16887
spec 16897 51 16898
subst 16854 16859 16856 16894 16899
subst 16854 16856 16835 16857 16900
refl 16850
law 16902
subst 16853 16849 16835 16901 16903
+ 16795 1
+ 925 16895
= 16905 16906
spec 16886 16777 16887
spec 16907 51 16908
subst 16834 16850 16836 16904 16909
subst 16834 16836 16826 16848 16910
refl 16830
law 16912
subst 16833 16829 16826 16911 16913
+ 16796 1
+ 5 16905
= 16915 16916
spec 22 16778 13460
spec 16917 51 16918
subst 16825 16830 16827 16914 16919
subst 16825 16827 16817 16828 16920
refl 16821
law 16922
subst 16824 16820 16817 16921 16923
+ 16797 1
+ 5 16915
= 16925 16926
spec 22 16779 13460
spec 16927 51 16928
subst 16816 16821 16818 16924 16929
subst 16816 16818 16808 16819 16930
refl 16812
law 16932
subst 16815 16811 16808 16931 16933
+ 16798 1
+ 5 16925
= 16935 16936
spec 22 16780 13460
spec 16937 51 16938
subst 16807 16812 16809 16934 16939
subst 16807 16809 16782 16810 16940
refl 16803
law 16942
subst 16806 16802 16782 16941 16943
+ 16799 1
+ 51 16935
= 16945 16946
spec 15461 16781 15462
spec 16947 51 16948
subst 16801 16803 16783 16944 16949
s 16782
= 1 16800
+ 16782 0
s 16953
+ 16799 0
s 16955
= 16956 193
add0 16782
law 16958
refl 16954
law 16960
subst 16957 16953 16782 16959 16961
addS 16782 0
law 16963
subst 16801 16954 16951 16962 16964
refl 16792
law 16966
subst 16952 16792 16951 16965 16967
= 16789 193
= 16788 1
+ 1 16768
+ 1 16971
+ 51 16972
* 304 16973
+ 5 925
+ 5 16975
+ 51 16976
* 4521 16977
= 16978 1
+ 1 16777
+ 16973 16980
+ 5 16794
+ 16977 16982
= 16983 1
+ 16972 16980
+ 51 16985
+ 16976 16982
+ 51 16987
= 16988 304
= 16987 1
+ 16971 16980
+ 1 16991
+ 16975 16982
+ 5 16993
= 16994 8
= 16993 1
+ 16768 16980
+ 1 16997
+ 925 16982
+ 5 16999
= 17000 8
+ 925 8
+ 5 16838
= 17002 17003
spec 16845 1 16846
spec 17004 16777 17005
refl 16998
law 17007
subst 17001 16997 16779 17006 17008
+ 16975 1
= 17010 17003
spec 22 16768 13460
spec 17011 16980 17012
subst 16996 16998 16780 17009 17013
refl 16992
law 17015
subst 16995 16991 16780 17014 17016
+ 16976 1
+ 5 17010
= 17018 17019
spec 22 16971 13460
spec 17020 16980 17021
subst 16990 16992 16781 17017 17022
refl 16986
law 17024
subst 16989 16985 16781 17023 17025
+ 16977 1
+ 51 17018
= 17027 17028
spec 15461 16972 15462
spec 17029 16980 17030
subst 16984 16986 16782 17026 17031
* 51 16973
* 1 16973
+ 17033 17034
* 51 16977
* 5 16977
+ 17036 17037
= 17038 1
+ 16973 17034
+ 16977 17037
= 17041 17027
= 17037 1
* 1 16972
+ 52 17044
* 5 16976
+ 13511 17046
= 17047 1
+ 1 17044
+ 5 17046
= 17050 8
= 17046 1
* 1 16971
+ 16768 17053
* 5 16975
+ 925 17055
= 17056 16838
* 5 8
+ 925 59
= 17058 17059
spec 73 1 13563
spec 17060 16768 17061
refl 17054
law 17063
subst 17057 17053 16776 17062 17064
spec 17060 16971 17061
subst 17052 17054 16777 17065 17066
refl 17049
law 17068
subst 17051 17044 16777 17067 17069
+ 1 17046
= 17047 17071
refl 17045
law 17073
subst 17072 52 1 13571 17074
subst 17048 17049 16980 17070 17075
spec 13578 16972 13579
subst 17043 17045 16980 17076 17077
refl 17040
law 17079
subst 17042 17034 16980 17078 17080
+ 1 17037
= 17038 17082
= 17036 1
* 51 16972
+ 15580 17085
* 51 16976
+ 15580 17087
= 17088 1
+ 51 17085
+ 51 17087
= 17091 304
= 17087 1
* 51 16971
+ 55 17094
* 51 16975
+ 218 17096
= 17097 1
+ 1 17094
+ 5 17096
= 17100 8
= 17096 1
* 51 16768
+ 55 17103
* 51 925
+ 218 17105
= 17106 1
+ 1 17103
+ 5 17105
= 17109 8
spec 56 16768 2026
refl 17108
law 17112
subst 17110 17103 16768 17111 17113
+ 1 17105
= 17106 17115
refl 17104
law 17117
subst 17116 55 1 14053 17118
subst 17107 17108 16971 17114 17119
spec 14908 1 14909
spec 14907 16768 17121
subst 17102 17104 16971 17120 17122
refl 17099
law 17124
subst 17101 17094 16971 17123 17125
+ 1 17096
= 17097 17127
refl 17095
law 17129
subst 17128 55 1 14053 17130
subst 17098 17099 16972 17126 17131
spec 14907 16971 17121
subst 17093 17095 16972 17132 17133
refl 17090
law 17135
subst 17092 17085 16972 17134 17136
+ 1 17087
= 17088 17138
refl 17086
law 17140
subst 17139 15580 51 15595 17141
subst 17089 17090 16973 17137 17142
spec 15602 16972 15603
subst 17084 17086 16973 17143 17144
refl 17035
law 17146
subst 17083 17033 16973 17145 17147
subst 17039 17040 16981 17081 17148
spec 4525 1 4526
spec 4524 16973 17150
subst 16979 17035 16981 17149 17151
subst 16979 16981 16782 17032 17152
* 304 16784
* 4521 16787
= 17155 4522
= 16787 1
* 304 304
* 4521 4521
= 17159 1
+ 304 16971
spec 15460 16971 16018
* 1 304
+ 15600 17163
* 51 4521
* 5 4521
+ 17165 17166
= 17167 1
+ 304 17163
+ 4521 17166
= 17170 15459
= 17166 1
+ 52 16768
+ 13511 925
+ 1 925
= 17174 17175
refl 17173
law 17177
subst 17176 52 1 13571 17178
spec 13578 1 13579
subst 17172 17173 16971 17179 17180
refl 17169
law 17182
subst 17171 17163 16971 17181 17183
+ 1 17166
= 17167 17185
= 17165 1
+ 15580 218
= 17188 1
+ 51 55
+ 51 218
= 17191 304
refl 17190
law 17193
subst 17192 55 1 14053 17194
+ 1 218
= 17188 17196
refl 15601
law 17198
subst 17197 15580 51 15595 17199
subst 17189 17190 304 17195 17200
spec 15602 1 15603
subst 17187 15601 304 17201 17202
refl 17164
law 17204
subst 17186 15600 304 17203 17205
subst 17168 17169 17161 17184 17206
spec 4524 304 17150
subst 17160 17164 17161 17207 17208
subst 17160 17161 16973 17162 17209
* 304 193
* 4521 6
= 17212 4522
refl 17211
law 17214
subst 17213 193 304 16039 17215
* 1 6
= 16787 17217
refl 16784
law 17219
subst 17218 193 304 16039 17220
subst 17157 17211 17158 17216 17221
subst 17157 17158 16973 17210 17222
refl 17154
law 17224
subst 17156 16784 16973 17223 17225
* 1 16787
= 16788 17227
refl 16785
law 17229
subst 17228 193 304 16039 17230
subst 16970 17154 16974 17226 17231
subst 16970 16974 16782 17153 17232
refl 16786
law 17234
subst 16969 16785 16782 17233 17235
subst 16791 16951 16792 16968 17236
subst 16791 16792 16783 16950 17237
subst 16790 16786 16783 17238 17235
+ 51 304
+ 51 16971
* 17240 17241
+ 51 4521
+ 51 16975
* 17243 17244
= 17245 1
+ 1 16980
+ 51 17247
+ 17241 17248
+ 5 16982
+ 51 17250
+ 17244 17251
= 17252 1
+ 16971 17248
+ 51 17254
+ 16975 17251
+ 51 17256
= 17257 304
= 17256 1
+ 16768 17248
+ 1 17260
+ 925 17251
+ 5 17262
= 17263 8
= 17262 1
+ 16768 17247
+ 51 17266
+ 925 17250
+ 51 17268
= 17269 304
= 17268 1
spec 17004 16980 17005
subst 17271 16998 16780 17009 17272
refl 17267
law 17274
subst 17270 17266 16780 17273 17275
spec 16840 17247 16847
subst 17265 17267 16808 17276 17277
refl 17261
law 17279
subst 17264 17260 16808 17278 17280
spec 17011 17248 17012
subst 17259 17261 16809 17281 17282
subst 17259 16809 16782 16810 17283
refl 17255
law 17285
subst 17258 17254 16782 17284 17286
+ 17244 1
+ 51 17010
= 17288 17289
spec 15461 16971 15462
spec 17290 17248 17291
subst 17253 17255 16783 17287 17292
* 51 17241
* 304 17241
+ 17294 17295
* 51 17244
* 4521 17244
+ 17297 17298
= 17299 1
+ 17241 17295
+ 17244 17298
= 17302 17288
= 17298 1
+ 1 16776
+ 17241 17305
+ 5 16793
+ 17244 17307
= 17308 1
+ 16971 17305
+ 51 17310
+ 16975 17307
+ 51 17312
= 17313 304
= 17312 1
+ 16768 17305
+ 1 17316
+ 925 17307
+ 5 17318
= 17319 8
spec 17004 16776 17005
refl 17317
law 17322
subst 17320 17316 16980 17321 17323
spec 17011 17305 17012
subst 17315 17317 17247 17324 17325
refl 17311
law 17327
subst 17314 17310 17247 17326 17328
spec 17290 17305 17291
subst 17309 17311 17248 17329 17330
* 1 17241
+ 17294 17332
* 5 17244
+ 17297 17334
= 17335 1
+ 17241 17332
+ 17244 17334
= 17338 17288
= 17334 1
+ 52 17053
+ 13511 17055
= 17342 1
+ 1 17053
+ 5 17055
= 17345 8
refl 17344
law 17347
subst 17346 17053 16776 17062 17348
+ 1 17055
= 17342 17350
refl 17341
law 17352
subst 17351 52 1 13571 17353
subst 17343 17344 17305 17349 17354
spec 13578 16971 13579
subst 17340 17341 17305 17355 17356
refl 17337
law 17358
subst 17339 17332 17305 17357 17359
+ 1 17334
= 17335 17361
= 17297 1
+ 15580 17094
+ 15580 17096
= 17365 1
+ 51 17094
+ 51 17096
= 17368 304
refl 17367
law 17370
subst 17369 17094 16971 17123 17371
= 17365 17127
refl 17364
law 17374
subst 17373 15580 51 15595 17375
subst 17366 17367 17241 17372 17376
spec 15602 16971 15603
subst 17363 17364 17241 17377 17378
refl 17333
law 17380
subst 17362 17294 17241 17379 17381
subst 17336 17337 17306 17360 17382
spec 4524 17241 17150
subst 17304 17333 17306 17383 17384
subst 17304 17306 17248 17331 17385
refl 17301
law 17387
subst 17303 17295 17248 17386 17388
+ 1 17298
= 17299 17390
refl 17296
law 17392
subst 17391 17294 17241 17379 17393
subst 17300 17301 17249 17389 17394
* 17243 1
+ 55 4522
= 17396 17397
spec 4525 304 4526
spec 17398 17241 17399
subst 17246 17296 17249 17395 17400
subst 17246 17249 16783 17293 17401
* 193 1
s 17403
* 17240 17404
* 17243 16773
= 17406 17396
= 16773 1
+ 16971 51
+ 16975 51
= 17410 1
+ 51 16768
+ 1 17412
spec 14940 16768 14942
+ 16768 51
+ 1 17415
+ 925 51
+ 5 17417
= 17418 8
= 16838 17175
spec 15 16768 2026
spec 17420 51 17421
refl 17416
law 17423
subst 17419 17415 17412 17422 17424
spec 17011 51 17012
subst 17411 17416 17413 17425 17426
subst 17411 17413 17241 17414 17427
s 16971
= 1 17410
+ 16971 0
s 17431
+ 16975 0
s 17433
= 17434 193
add0 16971
law 17436
refl 17432
law 17438
subst 17435 17431 16971 17437 17439
addS 16971 0
law 17441
subst 17411 17432 17429 17440 17442
refl 17409
law 17444
subst 17430 17409 17429 17443 17445
= 16773 193
= 16772 1
* 304 1
* 4521 5
= 17450 1
+ 55 16768
+ 218 925
= 17453 17175
refl 17452
law 17455
subst 17454 55 1 14053 17456
spec 4524 1 17150
subst 17451 17452 16971 17457 17458
= 16772 64
refl 17403
law 17461
subst 17460 193 304 16039 17462
subst 17448 17449 16971 17459 17463
refl 17404
law 17465
subst 17447 17403 16971 17464 17466
subst 17408 17429 17409 17446 17467
subst 17408 17409 17241 17428 17468
refl 17405
law 17470
subst 17407 17404 17241 17469 17471
* 1 16773
= 16774 17473
s 193
= 9954 1
+ 304 51
+ 4521 51
= 17478 1
+ 51 8962
+ 51 6249
= 17481 304
refl 17480
law 17483
subst 17482 8962 304 16023 17484
spec 15460 51 16018
subst 17479 17480 17240 17485 17486
s 304
= 1 17478
+ 304 0
s 17490
+ 4521 0
s 17492
= 17493 193
add0 304
law 17495
refl 17491
law 17497
subst 17494 17490 304 17496 17498
addS 304 0
law 17500
subst 17479 17491 17488 17499 17501
refl 17477
law 17503
subst 17489 17477 17488 17502 17504
= 9954 193
refl 17475
law 17507
subst 17506 193 304 16039 17508
subst 17476 17488 17477 17505 17509
subst 17476 17477 17240 17487 17510
* 17475 17404
refl 17512
law 17513
subst 17474 17475 17240 17511 17514
subst 16775 17405 17242 17472 17515
subst 16775 17242 16783 17402 17516
subst 16775 16783 16786 17239 17517
subst 16771 193 5 9567 17518
mp 16764 16765 17519
intro 17520
mp 16761 2026 17521
intro 17522
gen 17523
mp 196 9560 17524
intro 17525
dne 17526
intro 17527
gen 17528
mp 933 16755 17529
intro 17530
mp 192 9761 9436
intro 17532
gen 17533
mp 924 17531 17534
intro 17535
imp 1263 908
imp 308 17537
all 17538
imp 17539 912
imp 17540 89
imp 17541 89
imp 308 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 920 17547
all 17548
imp 1306 908
imp 308 17550
all 17551
imp 17552 200
imp 17553 89
imp 17554 89
imp 308 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
ind 920
= 59 168
imp 17562 89
all 17563
imp 17564 89
imp 1306 17565
imp 308 17566
all 17567
imp 102 89
imp 17568 17569
imp 17570 89
imp 17571 89
imp 483 17572
imp 17573 89
spec 17558 193 2026
mp 483 2026 15983
spec 5800 0 6813
mp 308 17577 2026
mp 1306 17578 2026
mp 1302 9930 17579
intro 17580
dne 17581
intro 17582
intro 17583
gen 17584
mp 17568 2026 17585
mp 102 17586 12832
intro 17587
mp 17571 17576 17588
intro 17589
mp 17574 17575 17590
intro 17591
mp 17560 17561 17592
imp 10091 908
imp 308 17594
all 17595
imp 17596 9845
imp 17597 89
imp 17598 89
imp 308 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
* 5 168
= 304 17605
imp 17606 89
all 17607
imp 17608 89
* 17 329
= 59 17610
imp 17611 89
all 17612
imp 17613 89
imp 1263 17614
imp 308 17615
all 17616
= 113 17605
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17617 17622
imp 17623 89
imp 17624 89
imp 17609 17625
imp 17626 89
spec 17602 17217 2026
spec 816 1 2026
spec 815 6 17629
mp 308 17630 2026
mp 1259 17631 10125
mp 17609 2026 17632
= 1 168
imp 17634 89
= 70 112
imp 17636 89
all 17637
imp 17638 89
= 70 148
imp 17640 89
all 17641
imp 17642 89
imp 17639 17643
spec 893 1 2026
spec 892 5 17645
spec 17644 168 17646
imp 562 993
imp 308 17648
spec 17649 1 2026
mp 308 17650 2026
spec 895 17 15294
spec 209 168 15292
mp 1263 17653 2026
mp 17635 17654 2026
mp 628 17652 17655
mp 451 17651 17656
mp 908 17647 17657
mp 17614 2026 17658
intro 17659
= 64 17605
spec 17612 5 2026
= 6584 17610
subst 1950 1 168 2026 2191
* 1 329
= 616 17665
spec 66 168 2026
spec 17666 5 17667
subst 17663 168 1 17664 17668
mp 17661 17662 17669
intro 17670
mp 17614 2026 17671
intro 17672
mp 17635 17660 17673
intro 17674
dne 17675
intro 17676
intro 17677
gen 17678
mp 17617 2026 17679
= 8 17605
imp 17681 89
all 17682
imp 17683 89
spec 5026 1 5027
spec 5635 17217 17685
mp 121 17686 2026
spec 903 1 2026
spec 902 6 17688
mp 1259 17689 10125
mp 17684 17687 17690
mp 17621 17680 17691
intro 17692
mp 17624 17633 17693
intro 17694
mp 17627 17628 17695
intro 17696
intro 17697
mp 121 2026 2026
intro 17699
intro 17700
mp 913 2026 17701
intro 17702
dne 17703
mp 121 17698 17704
intro 17705
mp 911 2026 2026
intro 17707
intro 17708
mp 913 2026 17709
intro 17710
dne 17711
mp 911 17706 17712
intro 17713
mp 914 2026 2026
intro 17715
intro 17716
mp 916 2026 17717
intro 17718
dne 17719
mp 914 17714 17720
intro 17721
mp 916 2026 12159
intro 17723
dne 17724
mp 308 17722 17725
intro 17726
mp 917 17727 2026
mp 17604 2026 17728
intro 17729
gen 17730
mp 919 2026 17731
intro 17732
dne 17733
intro 17734
gen 17735
mp 17549 17593 17736
gen 17737
mp 922 17536 17738
intro 17739
+ 4446 1
= 17741 69
imp 17742 89
all 17743
imp 17744 89
= 25 4446
imp 17746 89
all 17747
imp 17748 89
= 113 4448
imp 17750 89
all 17751
imp 17752 89
= 4940 5
imp 17754 89
all 17755
imp 17756 89
imp 17757 121
imp 17753 17758
spec 5636 13511 5637
spec 17759 59 17760
= 5 13511
imp 1446 121
spec 110 5 2026
spec 17763 13511 17764
= 1 4446
refl 13511
law 17767
subst 17766 13511 5 7870 17768
mp 17762 17765 17769
mp 17749 17761 17770
= 4940 148
imp 17772 89
all 17773
imp 17774 89
imp 308 17775
imp 5903 17776
all 5909
= 4152 148
imp 17779 89
all 17780
imp 17781 89
imp 108 17782
imp 9176 17783
all 17784
all 17785
spec 157 5 2026
spec 17786 5 17787
spec 17778 51 17788
spec 17777 1 17789
mp 12190 17790 12192
mp 308 17791 2026
mp 17745 17771 17792
intro 17793
gen 17794
gen 17795
mp 904 17740 17796
intro 17797
+ 6253 1
= 17799 6249
imp 17800 89
all 17801
imp 17802 89
= 8229 18
imp 17804 89
all 17805
imp 17806 89
imp 17807 5633
all 17808
spec 166 5 2026
spec 17809 1 17810
spec 164 51 17811
= 169 6249
imp 17813 89
all 17814
imp 17815 89
= 17799 168
imp 17817 89
all 17818
imp 17819 89
+ 8181 1
= 17821 329
imp 17822 89
all 17823
imp 17824 89
= 17821 5
imp 17826 89
all 17827
imp 17828 89
imp 6039 17829
imp 17825 17830
+ 8217 1
= 17832 17
imp 17833 89
all 17834
imp 17835 89
= 17832 5
imp 17837 89
all 17838
imp 17839 89
imp 108 17840
imp 17836 17841
all 17842
spec 125 6249 2026
spec 17843 6 17844
spec 17831 8962 17845
= 6249 6
imp 6255 17829
spec 110 6249 2026
spec 17848 6 17849
refl 6
law 17851
subst 17634 6 4521 6272 17852
subst 6255 4521 6 17853 6252
mp 17847 17850 17854
mp 17820 17846 17855
= 7 6249
imp 17857 89
all 17858
imp 17859 89
imp 186 6039
imp 9184 17861
spec 12249 193 12250
spec 17862 8962 17863
mp 173 17864 2026
= 193 8962
imp 16021 186
spec 110 193 2026
spec 17867 8962 17868
subst 16024 8962 304 16023 16037
subst 16021 304 8962 17870 16039
mp 17866 17869 17871
mp 17860 17865 17872
mp 17816 17856 17873
mp 17803 17812 17874
intro 17875
gen 17876
gen 17877
mp 897 17798 17878
intro 17879
= 3607 934
imp 17881 89
all 17882
imp 17883 89
* 112 64
= 17885 69
spec 17882 64 2026
* 127 1307
= 17888 1
* 882 5
* 1439 17
= 17891 6584
refl 17890
law 17893
subst 17892 882 17 2026 17894
= 1 17891
spec 8101 5 8107
subst 17896 17890 17885 17897 17894
subst 17889 17890 69 17895 17898
mp 17886 17887 17899
intro 17900
mp 17884 2026 17901
intro 17902
gen 17903
mp 885 2026 17904
intro 17905
dne 17906
intro 17907
gen 17908
gen 17909
gen 17910
mp 894 17880 17911
intro 17912
= 7 355
imp 17914 89
all 17915
imp 17916 89
imp 503 505
imp 393 505
= 330 253
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 451 17924
imp 17925 89
imp 17926 89
imp 8535 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 387 17932
imp 495 17933
imp 17934 89
imp 17919 17935
imp 17936 89
imp 17937 89
imp 17918 17938
imp 17939 89
imp 859 17940
imp 204 17941
imp 797 17942
imp 387 17943
imp 495 17944
imp 1665 393
= 563 691
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 562 17951
imp 17952 89
imp 17953 89
imp 5187 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
imp 499 17959
imp 1660 17960
imp 17961 89
imp 506 17962
imp 17963 89
imp 17964 89
imp 17946 17965
imp 17966 89
imp 17923 17967
imp 451 17968
imp 1554 17969
imp 499 17970
imp 1660 17971
all 17972
= 563 310
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
imp 562 17978
imp 17979 89
imp 17980 89
imp 8613 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 499 17986
imp 5113 17987
imp 17988 89
imp 506 17989
imp 17990 89
imp 17991 89
imp 10288 17992
imp 17993 89
imp 9798 17994
imp 451 17995
imp 9794 17996
imp 499 17997
imp 5113 17998
all 17999
all 18000
spec 592 17 2026
spec 18001 1 18002
spec 17973 5 18003
spec 17945 1 18004
mp 383 18005 2026
imp 797 308
imp 1554 308
all 18008
spec 835 17 2026
spec 5798 17 5803
mp 1483 18011 5805
mp 383 18012 2026
mp 499 18010 18013
spec 18009 5 18014
spec 18007 1 18015
mp 831 18016 2026
mp 308 18006 18017
mp 831 18018 2026
mp 92 18019 15041
+ 219 1
= 18021 355
imp 18022 89
all 18023
imp 18024 89
= 7 219
imp 18026 89
all 18027
imp 18028 89
= 169 10826
imp 18030 89
all 18031
imp 18032 89
+ 10826 1
= 18034 5
imp 18035 89
all 18036
imp 18037 89
imp 18038 186
imp 18033 18039
s 55
spec 15079 18041 15080
spec 18040 6584 18042
= 193 18041
spec 17867 18041 17868
= 1 219
= 219 1
= 219 193
refl 18041
law 18049
subst 18048 55 1 14053 18050
subst 18047 193 8962 16038 18051
subst 18047 8962 304 16023 18052
subst 18046 18041 304 18053 18050
subst 16021 304 18041 18054 16039
mp 18044 18045 18055
mp 18029 18043 18056
= 1813 355
imp 18058 89
all 18059
imp 18060 89
= 18021 148
imp 18062 89
all 18063
imp 18064 89
= 18034 146
imp 18066 89
all 18067
imp 18068 89
imp 5883 18038
imp 18069 18070
+ 10789 1
= 18072 17
imp 18073 89
all 18074
imp 18075 89
= 18072 5
imp 18077 89
all 18078
imp 18079 89
imp 108 18080
imp 18076 18081
all 18082
spec 125 18041 2026
spec 18083 70 18084
spec 18071 6584 18085
= 18034 1439
imp 18087 89
all 18088
imp 18089 89
imp 108 18090
imp 387 18091
imp 495 18092
= 18034 2053
imp 18094 89
all 18095
imp 18096 89
imp 108 18097
imp 387 18098
imp 1660 18099
all 18100
= 18034 148
imp 18102 89
all 18103
imp 18104 89
imp 108 18105
imp 387 18106
imp 383 18107
all 18108
all 18109
spec 852 51 2026
spec 18110 17 18111
spec 18101 1 18112
spec 18093 1 18113
mp 383 18114 2026
mp 308 18115 18017
mp 92 18116 15041
mp 18065 18086 18117
spec 8825 6584 8826
mp 15500 18119 15532
mp 18061 18118 18120
mp 18025 18057 18121
mp 17917 18020 18122
intro 18123
intro 18124
gen 18125
gen 18126
gen 18127
mp 881 17913 18128
intro 18129
+ 16094 1
= 18131 148
imp 18132 89
all 18133
imp 18134 89
= 842 16094
imp 18136 89
all 18137
imp 18138 89
= 1565 11862
imp 18140 89
all 18141
imp 18142 89
+ 11862 1
= 18144 5
imp 18145 89
all 18146
imp 18147 89
= 1565 5
imp 18149 89
all 18150
imp 18151 89
imp 18148 18152
imp 18143 18153
= 8002 17
imp 18155 89
all 18156
imp 18157 89
= 8002 5
imp 18159 89
all 18160
imp 18161 89
imp 108 18162
imp 18158 18163
all 18164
spec 125 15406 2026
spec 18165 5494 18166
spec 18154 70 18167
+ 146 51
+ 18169 1
= 18170 16094
imp 18171 89
all 18172
imp 18173 89
= 842 18169
imp 18175 89
all 18176
imp 18177 89
+ 1563 51
= 1565 18179
imp 18180 89
all 18181
imp 18182 89
+ 18179 1
= 18184 5
imp 18185 89
all 18186
imp 18187 89
imp 18188 18152
imp 18183 18189
+ 148 51
spec 18165 18191 18166
spec 18190 5494 18192
= 15406 18191
= 841 1
imp 18195 18152
spec 110 15406 2026
spec 18196 18191 18197
= 1 18169
= 18169 1
spec 16284 51 16285
= 18169 8962
refl 18191
law 18203
subst 18202 148 355 14838 18204
subst 18200 15627 15426 18201 18205
subst 18199 18191 15426 18206 18204
s 355
+ 10662 51
= 1 18209
= 18209 1
+ 10662 0
s 18212
= 18213 193
add0 355
law 18215
refl 15633
law 18217
subst 18214 15632 355 18216 18218
addS 355 0
law 18220
subst 18211 15633 18208 18219 18221
refl 15627
law 18223
subst 18210 15627 18208 18222 18224
= 841 193
refl 15406
law 18227
subst 18226 148 355 14838 18228
subst 18195 18208 15627 18225 18229
subst 18195 15627 15426 18201 18230
subst 18195 15426 18191 18207 18231
mp 18194 18198 18232
mp 18178 18193 18233
+ 146 17
+ 18235 1
= 18236 16094
imp 18237 89
all 18238
imp 18239 89
= 18170 18235
imp 18241 89
all 18242
imp 18243 89
+ 1563 112
= 18184 18245
imp 18246 89
all 18247
imp 18248 89
+ 18245 1
= 18250 5
imp 18251 89
all 18252
imp 18253 89
imp 18254 18188
imp 18249 18255
+ 8000 51
+ 18257 1
= 18258 17
imp 18259 89
all 18260
imp 18261 89
= 18258 5
imp 18263 89
all 18264
imp 18265 89
imp 108 18266
imp 18262 18267
all 18268
+ 148 5
spec 125 18191 2026
spec 18269 18270 18271
spec 18256 5494 18272
= 147 146
imp 18274 89
all 18275
imp 18276 89
= 3824 1563
imp 18278 89
all 18279
imp 18280 89
+ 1563 5
= 18184 18282
imp 18283 89
all 18284
imp 18285 89
imp 308 18286
imp 18281 18287
+ 8000 1
= 18289 8000
imp 18290 89
all 18291
imp 18292 89
+ 8000 17
+ 18294 1
+ 8000 5
= 18295 18296
imp 18297 89
all 18298
imp 18299 89
imp 108 18300
imp 18293 18301
all 18302
= 3367 112
imp 18304 89
all 18305
imp 18306 89
+ 3366 17
+ 18308 1
= 18309 135
imp 18310 89
all 18311
imp 18312 89
imp 108 18313
imp 18307 18314
all 18315
all 18316
spec 144 148 2026
spec 18317 148 18318
spec 18303 51 18319
spec 18288 5 18320
spec 92 148 2026
mp 18277 18321 18322
mp 387 18323 2026
mp 18244 18273 18324
= 18270 5494
= 18235 1
imp 18327 18254
spec 110 18270 2026
spec 18328 5494 18329
= 1 16094
subst 18331 5494 16416 16566 16564
+ 355 5
spec 16284 5 16285
= 18235 42
refl 18270
law 18336
subst 18335 148 355 14838 18337
subst 18327 18333 16416 18334 18338
subst 18327 16416 5494 18332 18339
mp 18326 18330 18340
mp 18240 18325 18341
mp 18174 18234 18342
mp 18139 18168 18343
= 18144 1439
imp 18345 89
all 18346
imp 18347 89
imp 121 18348
imp 6378 18349
* 748 17
+ 18351 1
= 18352 2053
imp 18353 89
all 18354
imp 18355 89
imp 108 18356
imp 6388 18357
all 18358
* 4071 17
+ 18360 1
= 18361 148
imp 18362 89
all 18363
imp 18364 89
imp 108 18365
imp 6401 18366
all 18367
all 18368
spec 157 329 2026
spec 18369 17 18370
spec 18359 5 18371
spec 18350 1 18372
mp 840 18373 2026
mp 108 18374 2026
mp 18135 18344 18375
intro 18376
intro 18377
intro 18378
gen 18379
gen 18380
gen 18381
gen 18382
mp 853 18130 18383
intro 18384
imp 783 308
all 18386
imp 833 18387
all 18388
imp 720 308
all 18390
ind 833
imp 354 721
spec 723 5 2026
spec 18393 1 18394
mp 720 18395 2026
subst 1950 1 51 18396 2191
subst 308 51 1 18397 8956
intro 18398
gen 18399
mp 18391 18392 18400
= 5 8091
imp 18402 89
imp 8535 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 8476 18408
imp 7919 89
imp 7728 18410
all 18411
spec 808 17 2026
spec 18412 5 18413
spec 18409 1 18414
mp 783 18415 2026
mp 799 2026 2026
intro 18417
intro 18418
mp 801 2026 18419
intro 18420
dne 18421
subst 1406 5 798 18422 8075
spec 815 112 17629
imp 8535 308
spec 18425 1 2026
mp 797 2026 2026
intro 18427
intro 18428
mp 801 2026 18429
intro 18430
dne 18431
mp 797 18426 18432
mp 308 18424 18433
mp 945 18434 2026
subst 308 798 5 18423 18435
mp 387 2026 18436
intro 18437
gen 18438
mp 804 18416 18439
intro 18440
dne 18441
intro 18442
gen 18443
intro 18444
gen 18445
mp 18389 18401 18446
intro 18447
gen 18448
mp 836 18385 18449
intro 18450
+ 15580 1
= 18452 69
imp 18453 89
all 18454
imp 18455 89
= 304 15580
imp 18457 89
all 18458
imp 18459 89
= 18452 5
imp 18461 89
all 18462
imp 18463 89
imp 18464 308
imp 18460 18465
spec 5801 15580 5802
spec 18466 59 18467
= 51 15580
= 51 1
imp 18470 308
spec 110 51 2026
spec 18471 15580 18472
= 1 15580
refl 15580
law 18475
subst 18474 15580 51 15595 18476
mp 18469 18473 18477
mp 18460 18468 18478
= 18452 148
imp 18480 89
all 18481
imp 18482 89
imp 308 18483
imp 499 18484
= 13048 1439
imp 18486 89
all 18487
imp 18488 89
imp 108 18489
imp 945 18490
all 18491
spec 13063 5 13064
spec 18492 51 18493
spec 18485 1 18494
mp 387 18495 2026
mp 308 18496 2026
mp 18456 18479 18497
intro 18498
intro 18499
gen 18500
gen 18501
mp 817 18451 18502
intro 18503
imp 8541 89
= 112 6865
imp 18506 89
imp 8579 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
s 16626
= 7 18513
imp 18514 89
all 18515
imp 18516 89
* 1 18513
+ 18518 5
= 112 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18517 18524
imp 18525 89
imp 18526 89
all 18527
imp 10759 89
all 18529
imp 18530 89
all 18531
spec 746 5 2026
spec 18532 1 18533
spec 744 112 18534
= 127 7955
imp 18536 89
imp 8679 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
spec 18540 1 2026
= 127 225
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
imp 223 18548
imp 18549 89
= 395 244
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 242 18555
imp 18556 89
= 395 519
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
imp 518 18562
imp 18563 89
imp 18557 18564
imp 1605 18565
all 18566
all 18567
= 169 1610
imp 18569 89
all 18570
imp 18571 89
+ 1615 17
= 127 18573
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
imp 18572 18578
imp 18579 89
imp 18580 89
imp 18568 18581
imp 18582 89
imp 18583 89
imp 18550 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
spec 8577 17 2026
= 217 10826
imp 18591 89
all 18592
imp 18593 89
+ 10831 51
= 112 18595
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
imp 18594 18600
imp 18601 89
* 256 127
s 18603
= 403 18604
imp 18605 89
all 18606
imp 18607 89
* 1 18604
+ 18609 401
= 252 18610
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
imp 18608 18615
imp 18616 89
imp 1208 18617
imp 510 18618
all 18619
all 18620
imp 18621 18527
imp 18622 89
imp 18623 89
imp 18602 18624
imp 18625 89
spec 18587 5 2026
mp 18602 2026 2026
= 330 4122
imp 18629 89
all 18630
imp 18631 89
* 1264 252
s 18633
= 514 18634
imp 18635 89
all 18636
imp 18637 89
* 1 18634
+ 18639 512
= 395 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 18638 18645
imp 18646 89
imp 11566 18647
imp 18632 18648
* 256 395
s 18650
= 1672 18651
imp 18652 89
all 18653
imp 18654 89
* 1 18651
+ 18656 1670
= 309 18657
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
imp 18655 18662
imp 18663 89
imp 1084 18664
imp 4627 18665
all 18666
spec 18667 5 2026
spec 18649 1 18668
= 5197 4071
imp 18670 89
all 18671
imp 18672 89
imp 11794 6039
imp 3865 18674
spec 12249 395 12250
spec 18675 748 18676
mp 510 18677 2026
spec 102 395 2026
mp 18673 18678 18679
mp 7923 18669 18680
mp 1208 18681 2026
intro 18682
intro 18683
gen 18684
gen 18685
mp 18621 2026 18686
mp 18526 18687 2026
intro 18688
mp 18623 18628 18689
intro 18690
mp 18626 18627 18691
intro 18692
mp 18589 18590 18693
intro 18694
mp 8579 2026 18695
* 7927 17
s 18697
= 693 18698
imp 18699 89
all 18700
imp 18701 89
* 1 18698
+ 18703 691
= 112 18704
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
imp 18702 18709
imp 18710 89
= 563 18698
imp 18712 89
all 18713
imp 18714 89
+ 18703 127
= 112 18716
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
imp 18715 18721
imp 18722 89
* 4549 112
s 18724
= 1717 18725
imp 18726 89
all 18727
imp 18728 89
* 1 18725
+ 18730 252
= 127 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 18729 18736
imp 18737 89
= 7 18725
imp 18739 89
all 18740
imp 18741 89
+ 18730 5
= 127 18743
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
imp 18742 18748
imp 18749 89
imp 18750 6112
imp 18738 18751
* 4631 127
s 18753
= 169 18754
imp 18755 89
all 18756
imp 18757 89
* 1 18754
+ 18759 17
= 252 18760
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 18758 18765
imp 18766 89
= 7 18754
imp 18768 89
all 18769
imp 18770 89
+ 18759 5
= 252 18772
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
imp 18771 18777
imp 18778 89
imp 18779 104
imp 18767 18780
all 18781
imp 11566 104
imp 11554 18783
all 18784
all 18785
= 309 664
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 662 18791
imp 18792 89
= 309 676
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 675 18798
imp 18799 89
imp 18800 104
imp 18793 18801
all 18802
all 18803
all 18804
spec 689 17 2026
spec 18805 5 18806
spec 18786 420 18807
spec 18782 112 18808
spec 18752 6865 18809
mp 18723 18810 2026
= 4070 748
imp 18812 89
all 18813
imp 18814 89
* 748 112
s 18816
= 7 18817
imp 18818 89
all 18819
imp 18820 89
* 1 18817
+ 18822 5
= 127 18823
imp 18824 89
all 18825
imp 18826 89
imp 18827 89
imp 18821 18828
imp 18829 89
= 312 18725
imp 18831 89
all 18832
imp 18833 89
+ 18730 310
= 127 18835
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
imp 18834 18840
imp 18841 89
imp 18830 18842
imp 18815 18843
imp 7923 18618
all 18845
spec 18846 127 2026
spec 18844 1 18847
spec 92 420 2026
mp 4623 18848 18849
mp 18526 18850 2026
mp 18711 18811 18851
mp 18506 18696 18852
intro 18853
mp 18509 18543 18854
intro 18855
mp 18542 2026 18856
intro 18857
gen 18858
mp 18528 18535 18859
intro 18860
dne 18861
intro 18862
mp 771 2026 2026
intro 18864
intro 18865
mp 773 2026 18866
intro 18867
dne 18868
mp 771 18863 18869
intro 18870
mp 755 2026 2026
intro 18872
intro 18873
mp 773 2026 18874
intro 18875
dne 18876
mp 755 18871 18877
intro 18878
mp 774 2026 2026
intro 18880
intro 18881
mp 776 2026 18882
intro 18883
dne 18884
mp 774 18879 18885
intro 18886
mp 776 2026 11456
intro 18888
dne 18889
mp 232 18887 18890
intro 18891
mp 777 18892 2026
mp 18512 2026 18893
intro 18894
gen 18895
mp 779 2026 18896
intro 18897
dne 18898
mp 18505 2026 18899
intro 18900
gen 18901
mp 782 2026 18902
intro 18903
dne 18904
intro 18905
gen 18906
gen 18907
gen 18908
mp 809 18504 18909
intro 18910
imp 651 89
all 18912
+ 1032 5
= 18914 17
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 675 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
* 193 5
spec 735 18925 2026
spec 18924 17 18926
imp 683 89
all 18928
imp 18929 89
spec 18928 1 2026
= 18914 252
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
imp 675 18936
imp 18937 89
imp 18938 683
* 958 1
+ 18940 5
= 18941 395
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 10627 18946
imp 18947 89
imp 18948 10636
all 18949
= 644 309
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
imp 242 18955
imp 18956 89
= 309 244
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
imp 242 18962
imp 18963 89
imp 18957 18964
all 18965
all 18966
spec 740 112 2026
spec 18967 17 18968
spec 18950 5 18969
spec 18939 1 18970
mp 651 18971 2026
mp 251 18931 18972
intro 18973
mp 18930 2026 18974
intro 18975
gen 18976
mp 18913 18927 18977
intro 18978
dne 18979
gen 18980
gen 18981
gen 18982
mp 747 18911 18983
intro 18984
mp 242 2026 2026
intro 18986
intro 18987
mp 650 2026 18988
intro 18989
dne 18990
mp 242 2026 18991
mp 648 2026 2026
intro 18993
intro 18994
mp 650 2026 18995
intro 18996
dne 18997
spec 666 1 2026
+ 12937 17
= 19000 42
= 1032 663
spec 66 238 2026
spec 19002 1 19003
refl 644
law 19005
subst 19001 643 243 19004 19006
= 1 19000
subst 19008 644 127 2026 19006
subst 2100 644 244 19007 19009
mp 245 18999 19010
intro 19011
mp 668 2026 19012
intro 19013
gen 19014
mp 647 18998 19015
intro 19016
dne 19017
mp 248 18992 19018
intro 19019
intro 19020
gen 19021
gen 19022
gen 19023
gen 19024
mp 741 18985 19025
intro 19026
= 629 168
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 628 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 734 19037
all 19038
= 9572 0
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
imp 9571 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
ind 734
+ 58 0
= 19051 0
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 483 19056
imp 19057 89
spec 19047 0 2026
* 193 0
+ 19060 0
= 19061 0
spec 19053 0 2026
* 6 0
+ 19064 0
= 19065 1
mul0 193
law 19067
add0 19060
law 19069
subst 19066 19060 0 19068 19070
mp 19062 19063 19071
intro 19072
mp 19055 17576 19073
intro 19074
mp 19058 19059 19075
intro 19076
mp 19049 19050 19077
+ 600 5
= 19079 329
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
imp 9587 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
mp 728 2026 2026
intro 19090
intro 19091
mp 730 2026 19092
intro 19093
dne 19094
+ 16167 5
= 19096 420
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 9602 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
= 6 329
imp 19107 89
= 10865 420
imp 19109 89
all 19110
imp 19111 89
+ 600 168
= 19113 329
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 19112 19118
imp 19119 89
spec 19104 6 2026
imp 6248 89
= 1265 5
imp 19123 89
all 19124
imp 19125 89
imp 19122 19126
imp 6039 19127
spec 210 6 2026
spec 19128 329 19129
mp 12198 19130 2026
mp 19108 19131 2026
mp 19112 2026 19132
+ 616 6
= 19134 168
spec 19115 1 2026
+ 421 168
= 19137 1
s 629
+ 421 17
s 19140
= 19141 193
refl 19139
law 19143
subst 19142 629 17 2026 19144
addS 616 5
law 19146
subst 19138 19139 168 19145 19147
mp 19135 19136 19148
intro 19149
mp 19117 19133 19150
intro 19151
mp 19120 19121 19152
intro 19153
mp 19106 2026 19154
intro 19155
+ 600 0
= 19157 329
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
imp 9136 19162
imp 19163 89
spec 19104 0 2026
spec 483 112 2026
mp 9136 2026 19166
* 329 193
+ 19168 0
= 19169 168
spec 19159 193 2026
* 420 6
+ 19172 0
= 19173 1
+ 616 329
+ 421 420
= 19176 1
+ 64 1
+ 64 168
= 19178 19179
= 1 420
subst 17634 6 329 2026 17852
subst 19181 329 6 19182 6141
+ 58 6
refl 19184
law 19185
subst 19180 6 329 19183 19186
subst 19177 19134 168 19148 19187
mulS 329 1
law 19189
add0 19168
law 19191
subst 19174 19168 19175 19190 19192
subst 19174 19175 168 19188 19193
mp 19170 19171 19194
intro 19195
mp 19161 19167 19196
intro 19197
mp 19164 19165 19198
intro 19199
mp 19106 2026 19200
intro 19201
mp 19108 19156 19202
intro 19203
dne 19204
mp 19106 2026 19205
intro 19206
gen 19207
mp 727 19095 19208
intro 19209
dne 19210
intro 19211
mp 628 2026 2026
intro 19213
intro 19214
mp 730 2026 19215
intro 19216
dne 19217
mp 628 19212 19218
mp 19089 2026 19219
intro 19220
gen 19221
mp 733 2026 19222
intro 19223
dne 19224
intro 19225
gen 19226
mp 19039 19078 19227
gen 19228
mp 736 19027 19229
intro 19230
= 563 10826
imp 19232 89
all 19233
imp 19234 89
+ 10831 127
= 112 19236
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
imp 19235 19241
imp 19242 89
imp 10839 3855
imp 19243 19244
= 169 10789
imp 19246 89
all 19247
imp 19248 89
+ 10794 17
= 127 19250
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
imp 19249 19255
imp 19256 89
= 7 10789
imp 19258 89
all 19259
imp 19260 89
+ 10794 5
= 127 19262
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 19261 19267
imp 19268 89
imp 19269 104
imp 19257 19270
all 19271
= 395 664
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 662 19277
imp 19278 89
= 395 676
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 675 19284
imp 19285 89
imp 19286 104
imp 19279 19287
all 19288
all 19289
all 19290
spec 689 5 2026
spec 19291 1 19292
spec 687 0 19293
spec 19272 17 19294
spec 19245 51 19295
mp 342 19296 2026
mp 232 19297 2026
intro 19298
mp 342 2026 2026
intro 19300
intro 19301
mp 710 2026 19302
intro 19303
dne 19304
mp 342 19299 19305
intro 19306
mp 709 2026 2026
intro 19308
intro 19309
mp 710 2026 19310
intro 19311
dne 19312
mp 709 19307 19313
intro 19314
mp 711 2026 2026
intro 19316
intro 19317
mp 713 2026 19318
intro 19319
dne 19320
mp 711 19315 19321
intro 19322
mp 713 2026 11456
intro 19324
dne 19325
mp 232 19323 19326
intro 19327
mp 714 19328 2026
mp 2461 2026 19329
intro 19330
gen 19331
mp 716 2026 19332
intro 19333
dne 19334
mp 2213 2026 19335
intro 19336
gen 19337
mp 719 2026 19338
intro 19339
dne 19340
intro 19341
gen 19342
gen 19343
mp 724 19231 19344
intro 19345
+ 1032 17
= 19347 252
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 662 19352
imp 19353 89
+ 13089 112
= 19355 395
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 12918 19360
imp 19361 89
= 7 12306
imp 19363 89
all 19364
imp 19365 89
+ 13089 5
= 19367 395
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 19366 19372
imp 19373 89
imp 19374 1446
imp 19362 19375
+ 13101 17
= 19377 309
imp 19378 89
all 19379
imp 19380 89
imp 19381 89
imp 12341 19382
imp 19383 89
= 7 12337
imp 19385 89
all 19386
imp 19387 89
+ 13101 5
= 19389 309
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
imp 19388 19394
imp 19395 89
imp 19396 104
imp 19384 19397
all 19398
= 617 400
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
imp 615 19404
imp 19405 89
= 629 400
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
imp 628 19411
imp 19412 89
imp 19413 104
imp 19406 19414
all 19415
all 19416
spec 641 127 2026
spec 19417 237 19418
spec 19399 5 19419
spec 19376 1 19420
+ 12311 5
= 395 19422
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
imp 19366 19427
imp 19428 89
imp 19429 19374
+ 13123 5
= 19431 309
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
imp 1075 19436
imp 19437 89
imp 1084 19438
all 19439
= 400 244
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 242 19445
imp 19446 89
= 644 400
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 242 19452
imp 19453 89
imp 19447 19454
all 19455
all 19456
spec 655 127 2026
spec 19457 112 19458
spec 19440 17 19459
spec 19430 5 19460
mp 671 19461 2026
mp 19354 19421 19462
spec 19430 1 19460
mp 683 19464 2026
mp 18938 19463 19465
intro 19466
intro 19467
gen 19468
gen 19469
gen 19470
gen 19471
gen 19472
mp 690 19346 19473
intro 19474
mp 250 2026 18988
intro 19476
dne 19477
mp 242 2026 19478
spec 19349 1 2026
= 19000 1
subst 19481 244 127 12862 19007
mp 645 19480 19482
intro 19483
mp 19351 2026 19484
intro 19485
gen 19486
mp 247 12855 19487
intro 19488
dne 19489
mp 648 19479 19490
intro 19491
intro 19492
gen 19493
gen 19494
gen 19495
gen 19496
mp 656 19475 19497
intro 19498
imp 602 89
all 19500
= 598 19140
= 9291 6227
imp 19503 3829
spec 9296 17 9297
spec 19504 421 19505
+ 16626 127
= 19507 1
= 395 1
+ 16167 112
+ 16626 112
= 19510 19511
spec 4382 1 4383
= 330 531
imp 19514 89
all 19515
imp 19516 89
= 563 748
imp 19518 89
all 19519
imp 19520 89
+ 532 112
= 19522 395
+ 16167 127
= 19524 395
imp 19525 204
imp 19523 19526
imp 19521 19527
= 1717 4071
imp 19529 89
all 19530
imp 19531 89
+ 1609 127
= 19533 309
* 748 1
+ 19535 252
= 19536 309
imp 19537 204
imp 19534 19538
imp 19532 19539
all 19540
= 4070 4122
imp 19542 89
all 19543
imp 19544 89
+ 4072 252
= 19546 400
* 4071 1
+ 19548 17
= 19549 400
imp 19550 204
imp 19547 19551
imp 19545 19552
all 19553
all 19554
= 563 2304
imp 19556 89
all 19557
imp 19558 89
+ 4123 112
= 19560 511
* 4122 1
+ 19562 17
= 19563 511
imp 19564 204
imp 19561 19565
imp 19559 19566
all 19567
all 19568
all 19569
all 9226
spec 610 252 2026
spec 19571 127 19572
spec 19570 17 19573
spec 19555 112 19574
spec 19541 1 19575
spec 19528 5 19576
mp 19517 19577 2026
mp 602 19578 2026
mp 599 19579 2026
mp 108 19513 19580
= 1717 748
imp 19582 89
all 19583
imp 19584 89
= 19507 395
= 19510 395
imp 19587 451
imp 19586 19588
imp 19585 19589
= 4070 4071
imp 19591 89
all 19592
imp 19593 89
+ 1609 252
= 19595 309
+ 19535 127
= 19597 309
imp 19598 204
imp 19596 19599
imp 19594 19600
all 19601
= 4121 4122
imp 19603 89
all 19604
imp 19605 89
+ 4072 395
= 19607 400
imp 19608 19551
imp 19606 19609
all 19610
all 19611
spec 19570 112 19573
spec 19612 17 19613
spec 19602 5 19614
spec 19590 1 19615
mp 597 19616 2026
mp 599 19617 2026
mp 602 19618 2026
mp 204 19581 19619
subst 1406 5 1 19620 8075
subst 1950 1 5 19621 2191
refl 19140
law 19623
subst 19512 5 1 19622 19624
= 1 19522
refl 601
law 19627
subst 19626 601 252 2026 19628
subst 19509 601 19140 19625 19629
subst 19508 252 19140 19630 2026
mp 19502 19506 19631
mp 3807 2026 19632
intro 19633
gen 19634
mp 19501 2026 19635
intro 19636
dne 19637
mp 37 2026 19638
intro 19639
gen 19640
mp 620 2026 19641
intro 19642
dne 19643
intro 19644
mp 633 2026 2026
intro 19646
intro 19647
mp 635 2026 19648
intro 19649
dne 19650
mp 633 19645 19651
intro 19652
mp 635 2026 19215
intro 19654
dne 19655
mp 628 19653 19656
intro 19657
mp 636 19658 2026
intro 19659
mp 621 2026 2026
intro 19661
intro 19662
mp 623 2026 19663
intro 19664
dne 19665
mp 621 19660 19666
intro 19667
intro 9618
intro 19669
mp 623 2026 19670
intro 19671
dne 19672
mp 615 19668 19673
intro 19674
mp 624 19675 2026
intro 19676
intro 19677
gen 19678
gen 19679
gen 19680
gen 19681
mp 642 19499 19682
intro 19683
s 19507
+ 19685 1
= 19686 19507
imp 19687 89
all 19688
imp 19689 89
spec 181 598 2026
+ 19522 1
= 19692 19507
imp 19693 89
all 19694
imp 19695 89
= 19686 19522
imp 19697 89
all 19698
imp 19699 89
+ 18816 252
s 19701
+ 19702 1
+ 18351 127
= 19703 19704
imp 19705 89
all 19706
imp 19707 89
+ 19704 1
= 19709 5
imp 19710 89
all 19711
imp 19712 89
= 19703 5
imp 19714 89
all 19715
imp 19716 89
imp 19713 19717
imp 19708 19718
* 4071 127
+ 19720 395
s 19721
+ 19722 1
= 19723 17
imp 19724 89
all 19725
imp 19726 89
= 19723 5
imp 19728 89
all 19729
imp 19730 89
imp 108 19731
imp 19727 19732
all 19733
s 598
spec 125 19735 2026
spec 19734 601 19736
spec 19719 598 19737
+ 16626 531
+ 19739 1
= 19740 19522
imp 19741 89
all 19742
imp 19743 89
= 19686 19739
imp 19745 89
all 19746
imp 19747 89
+ 18816 748
= 19703 19749
imp 19750 89
all 19751
imp 19752 89
+ 19749 1
= 19754 5
imp 19755 89
all 19756
imp 19757 89
imp 19758 19717
imp 19753 19759
spec 19734 19176 19736
spec 19760 601 19761
+ 16626 420
+ 19763 1
= 19764 19739
imp 19765 89
all 19766
imp 19767 89
= 19686 19763
imp 19769 89
all 19770
imp 19771 89
+ 18816 531
= 19703 19773
imp 19774 89
all 19775
imp 19776 89
+ 19773 1
= 19778 5
imp 19779 89
all 19780
imp 19781 89
imp 19782 19717
imp 19777 19783
+ 421 329
spec 19734 19785 19736
spec 19784 19176 19786
= 19735 19785
= 19685 1
imp 19789 19717
spec 110 19735 2026
spec 19790 19785 19791
= 1 19763
addS 421 112
law 19794
refl 19785
law 19796
subst 19793 19785 19735 19795 19797
mp 19788 19792 19798
mp 19772 19787 19799
+ 16626 1
= 19801 16626
imp 19802 89
all 19803
imp 19804 89
+ 18816 1
= 19806 18816
imp 19807 89
all 19808
imp 19809 89
+ 18816 5
= 19778 19811
imp 19812 89
all 19813
imp 19814 89
imp 5983 19815
imp 19810 19816
+ 19720 1
= 19818 19720
imp 19819 89
all 19820
imp 19821 89
+ 19720 17
+ 19823 1
+ 19720 5
= 19824 19825
imp 19826 89
all 19827
imp 19828 89
imp 108 19829
imp 19822 19830
all 19831
+ 11318 1
= 19833 112
imp 19834 89
all 19835
imp 19836 89
+ 11318 17
+ 19838 1
= 19839 135
imp 19840 89
all 19841
imp 19842 89
imp 108 19843
imp 19837 19844
all 19845
all 19846
spec 144 421 2026
spec 19847 421 19848
spec 19832 329 19849
spec 19817 420 19850
spec 92 421 2026
mp 19805 19851 19852
mp 597 19853 2026
mp 19768 19800 19854
mp 19748 19762 19855
+ 532 1
= 19857 19522
imp 19858 89
all 19859
imp 19860 89
= 19740 532
imp 19862 89
all 19863
imp 19864 89
= 19754 18351
imp 19866 89
all 19867
imp 19868 89
= 18352 5
imp 19870 89
all 19871
imp 19872 89
imp 19873 19758
imp 19869 19874
+ 19720 4071
+ 19876 1
= 19877 17
imp 19878 89
all 19879
imp 19880 89
= 19877 5
imp 19882 89
all 19883
imp 19884 89
imp 108 19885
imp 19881 19886
all 19887
spec 125 19176 2026
spec 19888 600 19889
spec 19875 601 19890
* 531 168
+ 19892 1
= 19893 532
imp 19894 89
all 19895
imp 19896 89
= 19740 19892
imp 19898 89
all 19899
imp 19900 89
* 748 329
= 19754 19902
imp 19903 89
all 19904
imp 19905 89
+ 19902 1
= 19907 5
imp 19908 89
all 19909
imp 19910 89
imp 19911 19758
imp 19906 19912
spec 19888 19172 19889
spec 19913 600 19914
= 19176 19172
= 19739 1
imp 19917 19758
spec 110 19176 2026
spec 19918 19172 19919
= 1 19892
mulS 420 5
law 19922
refl 19172
law 19924
subst 19921 19172 19176 19923 19925
mp 19916 19920 19926
mp 19901 19915 19927
= 19907 1609
imp 19929 89
all 19930
imp 19931 89
imp 6039 19932
imp 18815 19933
= 4121 4071
imp 19935 89
all 19936
imp 19937 89
= 18361 4072
imp 19939 89
all 19940
imp 19941 89
imp 108 19942
imp 19938 19943
all 19944
= 4692 112
imp 19946 89
all 19947
imp 19948 89
* 4122 17
+ 19950 1
= 19951 148
imp 19952 89
all 19953
imp 19954 89
imp 108 19955
imp 19949 19956
all 19957
all 19958
spec 157 420 2026
spec 19959 420 19960
spec 19945 6 19961
spec 19934 1 19962
mp 4623 19963 18849
mp 186 19964 2026
mp 19897 19928 19965
mp 19865 19891 19966
= 601 601
spec 19859 17 2026
mp 19968 19969 19628
intro 19970
mp 19861 19967 19971
mp 19744 19856 19972
mp 19700 19738 19973
= 601 598
= 19522 1
imp 19976 19713
spec 110 601 2026
spec 19977 598 19978
= 1 19507
refl 598
law 19981
subst 19980 598 252 2026 19982
subst 19976 252 598 19983 2026
mp 19975 19979 19984
mp 19696 19974 19985
mp 19690 19691 19986
intro 19987
mp 186 19988 6052
intro 19989
dne 19990
intro 19991
intro 19992
intro 19993
gen 19994
gen 19995
gen 19996
gen 19997
gen 19998
gen 19999
mp 611 19684 20000
intro 20001
imp 5023 1253
imp 1660 20003
spec 9908 112 9909
spec 20004 51 20005
mp 495 20006 2026
mp 503 20007 2026
mp 1855 9903 20008
intro 20009
dne 20010
intro 20011
mp 504 2026 20012
= 113 0
imp 20014 89
all 20015
imp 20016 89
imp 1117 308
imp 945 20018
spec 5801 17 5802
spec 20019 0 20020
mp 499 20021 2026
imp 3855 1117
spec 110 17 2026
spec 20023 0 20024
mp 505 20025 2026
mp 20017 20022 20026
mp 1302 9930 20027
intro 20028
dne 20029
intro 20030
mp 506 2026 20031
spec 574 1 2026
mp 456 12267 2026
intro 20034
mp 459 10542 20035
intro 20036
mp 462 20033 20037
intro 20038
intro 20039
intro 20040
mp 578 20032 20041
intro 20042
mp 581 20013 20043
intro 20044
intro 20045
intro 20046
intro 20047
intro 20048
intro 20049
gen 20050
gen 20051
gen 20052
gen 20053
mp 593 20002 20054
intro 20055
mp 186 2026 6052
intro 20057
dne 20058
intro 20059
gen 20060
gen 20061
mp 491 20056 20062
intro 20063
imp 1950 89
spec 209 5 15292
imp 912 451
spec 206 5 2026
spec 20067 1 20068
mp 200 20069 2026
mp 204 20066 20070
spec 17763 1 17764
subst 1950 1 5 2026 2191
mp 104 20072 20073
mp 108 2026 20074
intro 20075
mp 20065 20071 20076
intro 20077
gen 20078
gen 20079
mp 487 20064 20080
intro 20081
gen 9458
mp 484 20082 20083
intro 20084
mp 470 2026 2026
intro 20086
intro 20087
mp 472 2026 20088
intro 20089
dne 20090
mp 467 2026 2026
intro 20092
intro 20093
mp 469 20091 20094
intro 20095
dne 20096
mp 383 20097 2026
mp 387 20098 2026
intro 20099
intro 20100
intro 20101
gen 20102
gen 20103
gen 20104
mp 479 20085 20105
intro 20106
imp 709 276
imp 20108 89
imp 20109 89
imp 232 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
= 7 4500
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
imp 308 20123
imp 20124 89
imp 20125 89
imp 20118 20126
imp 20127 89
spec 366 51 2026
spec 287 5 2026
mp 20118 2026 20130
= 1 4500
refl 218
law 20133
subst 20132 218 5 14897 20134
subst 186 5 218 20135 2026
mp 20122 12157 20136
intro 20137
mp 20125 20131 20138
intro 20139
mp 20128 20129 20140
intro 20141
intro 20142
intro 20143
mp 370 9531 20144
intro 20145
mp 373 9902 20146
intro 20147
intro 20148
gen 20149
gen 20150
mp 379 20107 20151
intro 20152
= 51 225
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
imp 223 20158
imp 20159 89
= 51 244
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 242 20165
imp 20166 89
s 452
+ 20168 1
= 20169 258
imp 20170 89
all 20171
imp 20172 89
+ 263 452
= 51 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 20173 20179
imp 20180 89
imp 20167 20181
imp 236 20182
all 20183
all 20184
imp 20160 89
imp 20185 20186
imp 20187 89
imp 20188 89
imp 20160 20189
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
spec 285 51 2026
s 15580
= 217 20196
imp 20197 89
all 20198
imp 20199 89
* 1 20196
+ 20201 51
= 51 20202
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
imp 20200 20207
imp 20208 89
* 168 51
s 20210
= 7 20211
imp 20212 89
all 20213
imp 20214 89
* 1 20211
+ 20216 5
= 51 20217
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
imp 20215 20222
imp 20223 89
+ 18208 1
* 256 51
s 20226
= 20225 20227
imp 20228 89
all 20229
imp 20230 89
* 1 20227
+ 20232 355
= 51 20233
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
imp 20231 20238
imp 20239 89
imp 20224 20240
imp 236 20241
all 20242
all 20243
imp 20209 89
imp 20244 20245
imp 20246 89
imp 20247 89
imp 20209 20248
imp 20249 89
spec 20192 51 2026
+ 216 0
= 20252 20196
spec 20198 0 2026
= 20252 1
= 1 20196
= 20196 1
= 20196 193
refl 20196
law 20259
subst 20258 15580 51 15595 20260
subst 20257 216 4442 4491 20261
subst 20256 20196 4442 20262 20260
+ 4442 0
add0 4442
law 20265
= 20252 3657
refl 20252
law 20268
subst 20267 216 4442 4491 20269
subst 20255 20264 4442 20266 20270
subst 20255 4442 20196 20263 20271
mp 20253 20254 20272
intro 20273
mp 20200 2026 20274
* 0 20196
+ 20276 51
= 51 20277
spec 20204 0 2026
= 1 20277
= 20277 1
= 20277 8962
= 20276 1
* 0 4442
spec 49 4442 2026
= 20276 48
refl 20276
law 20287
subst 20286 20196 4442 20262 20288
subst 20283 20284 0 20285 20289
refl 20277
law 20291
subst 20282 20276 0 20290 20292
subst 20281 8960 51 8961 20293
subst 20280 20277 51 20294 20292
mp 20278 20279 20295
intro 20296
mp 20206 20275 20297
intro 20298
mp 20209 2026 20299
mp 20244 2026 12262
mp 20209 20301 20299
intro 20302
mp 20247 20300 20303
intro 20304
mp 20250 20251 20305
intro 20306
mp 20194 20195 20307
intro 20308
gen 20309
mp 288 20153 20310
intro 20311
spec 12249 1 12250
spec 15078 5 20313
spec 11142 1 11143
mp 108 20315 2026
mp 187 20316 2026
mp 186 20314 20317
mp 204 20318 2026
mp 12235 12236 20319
intro 20320
dne 20321
intro 20322
intro 20323
gen 20324
gen 20325
mp 215 20312 20326
intro 20327
spec 838 1 2026
+ 420 5
= 20330 1
= 1 133
refl 135
law 20333
subst 20332 135 17 2026 20334
subst 1387 17 135 20335 8698
= 20330 128
+ 51 6227
+ 112 193
+ 127 6
= 1 20340
= 20340 1
+ 127 4521
= 20343 1
+ 51 6189
= 20345 304
spec 13898 1 13899
refl 8208
law 20348
subst 20346 113 6227 20347 20349
+ 127 304
+ 51 128
= 20351 20352
spec 13910 51 13911
spec 20353 1 20354
subst 20344 8208 20338 20350 20355
= 20340 128
refl 20339
law 20358
subst 20357 193 304 16039 20359
subst 20342 8207 20338 20356 20360
subst 20341 20339 20338 20361 20359
+ 8154 1
+ 8205 5
= 20364 1
+ 8205 1
= 20366 20352
spec 15461 112 15462
spec 20367 1 20368
subst 20365 8208 20338 20350 20369
= 20330 13
refl 330
law 20372
subst 20371 329 8154 14484 20373
subst 20331 20363 20338 20370 20374
subst 20331 20338 20339 20362 20375
subst 20337 193 5 9567 20376
subst 20331 135 17 20336 20377
mp 1739 20329 20378
intro 20379
mp 840 2026 20380
intro 20381
gen 20382
mp 196 9762 20383
intro 20384
dne 20385
mp 1742 2026 20386
intro 20387
= 112 113
subst 20389 0 1 7283 7908
subst 3855 25 5 2026 20390
mp 37 2026 20391
intro 20392
dne 20393
mp 1742 2026 20394
intro 20395
mp 192 20388 20396
intro 20397
dne 20398
mp 1742 2026 20399
intro 20400
gen 20401
mp 107 2026 20402
intro 20403
dne 20404
intro 20405
intro 20406
gen 20407
gen 20408
mp 211 20328 20409
intro 20410
= 8 168
imp 20412 89
all 20413
imp 20414 89
imp 488 20415
all 20416
imp 206 20417
all 20418
imp 97 89
imp 20420 1306
all 20421
ind 206
mp 97 2026 5611
intro 20424
dne 20425
intro 20426
gen 20427
mp 20422 20423 20428
= 25 329
imp 20430 89
all 20431
imp 20432 89
spec 175 1 2026
spec 174 17 20434
imp 9845 562
spec 20436 1 2026
imp 1117 9160
spec 175 17 2026
spec 20438 1 20439
mp 121 20440 2026
subst 1746 193 5 9567 20441
mp 1742 2026 20442
intro 20443
mp 912 20437 20444
mp 451 20435 20445
subst 10091 193 5 9567 20446
mp 20433 2026 20447
intro 20448
gen 20449
mp 196 9762 20450
intro 20451
dne 20452
mp 20415 2026 20453
intro 20454
spec 97 6 2026
subst 1263 0 1 7283 20456
mp 20415 2026 20457
intro 20458
mp 192 20455 20459
intro 20460
dne 20461
intro 20462
gen 20463
intro 20464
gen 20465
mp 20419 20429 20466
mp 207 20411 20467
intro 20468
= 193 0
imp 20470 89
= 6 193
imp 20472 89
all 20473
imp 20474 89
imp 20471 20475
imp 198 20476
all 20477
imp 297 89
= 0 193
imp 20480 89
all 20481
imp 20482 89
imp 20479 20483
ind 198
mp 297 2026 3643
intro 20486
dne 20487
intro 20488
mp 20484 20485 20489
= 193 193
spec 20473 1 2026
refl 193
law 20493
mp 20491 20492 20494
intro 20495
intro 20496
intro 20497
gen 20498
mp 20478 20490 20499
mp 199 20469 20500
intro 20501
mp 186 20314 2026
spec 110 1 2026
spec 109 5 20504
subst 1406 5 1 2026 8075
mp 1950 20505 20506
mp 204 20503 20507
mp 12235 12236 20508
intro 20509
intro 20510
gen 20511
gen 20512
mp 190 20502 20513
intro 20514
nz 1
law 20516
+ 5 193
= 20518 6256
+ 1 6
= 20520 3657
imp 20521 1254
+ 1 168
= 20523 13
= 168 5
imp 20524 20525
all 20526
spec 46 193 2026
spec 20527 0 20528
spec 20522 5 20529
+ 17 6
= 20531 1
= 1 6258
refl 6256
law 20534
subst 20533 6256 5 6262 20535
subst 15997 5 6256 20536 2026
+ 17 4521
= 20538 1
+ 17 304
= 20540 16006
spec 13752 51 13753
spec 20541 1 20542
subst 20539 14939 15994 16004 20543
= 20531 25
refl 20518
law 20546
subst 20545 193 304 16039 20547
subst 20532 14938 15994 20544 20548
subst 20532 15994 7 16016 20549
subst 20532 7 6256 20537 20550
mp 20519 20530 20551
mp 20470 20517 20552
mp 89 2026 20553
intro 20554
gen 20555
mp 179 2026 20556
intro 20557
dne 20558
intro 20559
gen 20560
mp 182 20515 20561
intro 20562
spec 9182 1 2026
= 6355 193
= 1 135
refl 25
law 20567
subst 20566 25 5 2026 20568
subst 1406 5 25 20569 8075
= 6355 1
+ 51 42
s 25
= 1 6356
= 6356 1
+ 42 51
+ 5 112
+ 20577 51
= 20578 1
+ 1 6223
spec 14940 17 14942
+ 1 6253
+ 5 8181
= 20583 8
refl 20582
law 20585
subst 20584 6253 6223 8180 20586
+ 20577 1
= 20588 13750
spec 22 17 13460
spec 20589 51 20590
subst 20579 20582 20580 20587 20591
subst 20579 20580 20572 20581 20592
s 42
= 1 20578
+ 42 0
s 20596
+ 20577 0
s 20598
= 20599 193
add0 42
law 20601
refl 20597
law 20603
subst 20600 20596 42 20602 20604
addS 42 0
law 20606
subst 20579 20597 20594 20605 20607
refl 20576
law 20609
subst 20595 20576 20594 20608 20610
= 6356 193
spec 6228 1 6229
refl 20573
law 20614
subst 20612 25 42 20613 20615
subst 20575 20594 20576 20611 20616
subst 20575 20576 20572 20593 20617
subst 20574 20573 20572 20618 20615
+ 8154 5
= 20620 1
+ 51 135
= 20622 304
refl 16006
law 20624
subst 20623 25 42 20613 20625
= 20363 8208
spec 15461 17 15462
spec 20627 1 20628
subst 20621 16006 20572 20626 20629
= 6355 13
refl 169
law 20632
subst 20631 168 6223 8195 20633
subst 20571 16005 20572 20630 20634
subst 20571 20572 20573 20619 20635
subst 20565 25 5 20570 20636
mp 170 20564 20637
intro 20638
mp 9184 2026 20639
intro 20640
gen 20641
mp 107 2026 20642
intro 20643
dne 20644
intro 20645
gen 20646
gen 20647
mp 176 20563 20648
intro 20649
spec 130 1 2026
+ 113 5
= 20652 18
= 8229 113
= 6189 112
imp 20654 20655
= 11714 8
= 11713 5
imp 20657 20658
all 20659
spec 40 113 2026
spec 20660 17 20661
spec 20656 5 20662
+ 6189 17
= 20664 1
+ 1 20577
+ 133 5
= 1 20667
= 20667 1
+ 8148 5
= 20670 1
+ 5 6227
spec 32 112 13768
+ 17 6189
= 20674 25
refl 13750
law 20676
subst 20675 113 6227 20347 20677
+ 8148 1
+ 17 128
= 20679 20680
spec 13418 112 13419
spec 20681 1 20682
subst 20671 13750 20672 20678 20683
subst 20671 20672 20666 20673 20684
= 20667 13
spec 13898 5 13899
refl 159
law 20688
subst 20686 135 20577 20687 20689
subst 20669 20588 20666 20685 20690
subst 20668 159 20666 20691 20689
+ 6227 5
+ 5 127
+ 20694 17
= 20695 1
+ 1 135
+ 5 133
= 20698 8
refl 20697
law 20700
subst 20699 135 20577 20687 20701
+ 20694 1
= 20703 8211
spec 22 112 13460
spec 20704 5 20705
subst 20696 20697 20666 20702 20706
= 20664 42
refl 20652
law 20709
subst 20708 113 6227 20347 20710
subst 20665 20693 20666 20707 20711
subst 20665 20666 159 20692 20712
subst 20665 159 18 2026 20713
mp 20653 20663 20714
mp 114 20651 20715
intro 20716
mp 132 2026 20717
intro 20718
gen 20719
mp 162 2026 20720
intro 20721
dne 20722
intro 20723
gen 20724
gen 20725
gen 20726
mp 167 20650 20727
intro 20728
= 3824 146
imp 20730 89
all 20731
imp 20732 89
= 18289 1563
imp 20734 89
all 20735
imp 20736 89
+ 355 3607
+ 1563 20738
= 20739 146
spec 20735 20738 2026
+ 10662 64
+ 8000 20742
= 20743 798
= 1 13307
refl 1037
law 20746
subst 20745 1037 127 2026 20747
subst 6484 127 1037 20748 5089
* 13307 5
+ 10662 20750
+ 8000 20751
* 13307 1
= 20752 20753
= 1 6189
refl 113
law 20756
subst 20755 113 17 2026 20757
subst 1387 17 113 20758 8698
= 20752 1
+ 355 1219
+ 6865 20761
+ 64 20762
* 1037 113
* 13307 6189
= 1 20765
= 20765 1
+ 5 252
* 20768 6227
+ 17 395
* 20770 20694
= 20771 1
+ 64 355
+ 6865 1219
+ 20773 20774
+ 1307 10662
+ 691 10570
+ 20776 20777
= 20778 1
+ 355 20774
+ 64 20780
+ 10662 20777
+ 1307 20782
= 20783 6124
+ 10662 6848
+ 691 15446
= 20785 20786
spec 16446 6865 16447
spec 20787 1219 20788
refl 20781
law 20790
subst 20784 20780 20762 20789 20791
+ 20776 1
+ 1307 15446
= 20793 20794
spec 14269 355 14270
spec 20795 20774 20796
subst 20779 20781 20763 20792 20797
* 5 6227
* 252 6227
+ 20799 20800
* 17 20694
* 395 20694
+ 20802 20803
= 20804 1
+ 20773 20800
+ 20776 20803
= 20807 20793
= 20803 1
+ 6486 1563
+ 3848 8000
= 20811 1
+ 6865 1563
+ 691 8000
= 20814 6848
spec 13981 112 13982
refl 20813
law 20817
subst 20815 1563 1219 20816 20818
+ 1 8000
= 20811 20820
refl 20810
law 20822
subst 20821 6486 6865 13983 20823
subst 20812 20813 20774 20819 20824
* 395 8
+ 3848 13980
= 20826 20827
* 309 8
+ 3871 16590
= 20829 20830
all 20831
spec 74 252 2026
spec 20832 1 20833
spec 20828 112 20834
subst 20809 20810 20774 20825 20835
refl 20806
law 20837
subst 20808 20800 20774 20836 20838
+ 1 20803
= 20804 20840
= 20802 1
+ 59 355
+ 69 10662
= 20844 16283
refl 20843
law 20846
subst 20845 59 64 15502 20847
spec 13527 1 13528
spec 72 112 20849
subst 20842 20843 20773 20848 20850
refl 20801
law 20852
subst 20841 20799 20773 20851 20853
subst 20805 20806 20775 20839 20854
* 20770 1
+ 70 13980
= 20856 20857
* 135 1
+ 882 59
= 20859 20860
all 20861
spec 80 5 2026
spec 20862 252 20863
spec 20858 6227 20864
subst 20772 20801 20775 20855 20865
subst 20772 20775 20763 20798 20866
* 20768 113
* 20770 6189
= 20869 20856
refl 20868
law 20871
subst 20870 113 6227 20347 20872
* 1 6189
= 20765 20874
spec 13619 5 13620
refl 20764
law 20877
subst 20875 1037 20768 20876 20878
subst 20767 20868 20769 20873 20879
subst 20767 20769 20763 20867 20880
subst 20766 20764 20763 20881 20878
+ 6865 355
+ 64 20883
+ 1219 20884
+ 691 10662
+ 1307 20886
+ 10570 20887
= 20888 1
+ 1219 20883
+ 64 20890
+ 10570 20886
+ 1307 20892
= 20893 6124
= 20892 1
+ 1219 355
+ 6865 20896
+ 10570 10662
+ 691 20898
= 20899 6848
+ 10570 1
+ 1 10570
= 20901 20902
spec 15 1219 2026
spec 20903 355 20904
refl 20897
law 20906
subst 20900 20896 20761 20905 20907
+ 10570 6848
+ 691 20901
= 20909 20910
+ 10597 8
+ 10597 1
+ 5 20913
= 20912 20914
all 20915
spec 34 1219 2026
spec 20916 6865 20917
spec 20911 355 20918
subst 20895 20897 20762 20908 20919
refl 20891
law 20921
subst 20894 20890 20762 20920 20922
+ 10570 6124
+ 1307 20901
= 20924 20925
spec 20916 64 20917
spec 20926 20883 20927
subst 20889 20891 20763 20923 20928
* 1037 1
+ 355 20930
+ 1219 20931
+ 10570 20751
= 20933 20901
= 20751 1
+ 64 6865
+ 355 20936
+ 1307 691
+ 10662 20938
= 20939 1
+ 355 6865
+ 64 20941
+ 10662 691
+ 1307 20943
= 20944 6124
spec 16284 6865 16285
refl 20942
law 20947
subst 20945 20941 20883 20946 20948
+ 10662 6124
= 20950 20794
spec 16446 64 16447
spec 20951 6865 20952
subst 20940 20942 20884 20949 20953
= 20751 15446
= 20750 1
* 20768 1
* 20770 5
= 20958 1
+ 59 6486
+ 69 3848
= 20961 1
+ 64 6486
+ 1307 3848
= 20964 6124
refl 20963
law 20966
subst 20965 6486 6865 13983 20967
= 20961 13987
refl 20960
law 20970
subst 20969 59 64 15502 20971
subst 20962 20963 20936 20968 20972
spec 20858 1 20864
subst 20959 20960 20936 20973 20974
= 20750 64
refl 20930
law 20977
subst 20976 1037 20768 20876 20978
subst 20956 20957 20936 20975 20979
refl 20931
law 20981
subst 20955 20930 20936 20980 20982
subst 20935 20937 20884 20954 20983
refl 20932
law 20985
subst 20934 20931 20884 20984 20986
+ 1 20751
= 20752 20988
+ 1563 20931
refl 20990
law 20991
subst 20989 1563 1219 20816 20992
subst 20760 20932 20885 20987 20993
subst 20760 20885 20763 20929 20994
subst 20760 20763 20764 20882 20995
subst 20754 113 17 20759 20996
subst 20744 1037 127 20749 20997
mp 20740 20741 20998
intro 20999
mp 20737 2026 21000
intro 21001
gen 21002
mp 116 2026 21003
intro 21004
dne 21005
mp 20733 2026 21006
intro 21007
gen 21008
mp 131 2026 21009
intro 21010
dne 21011
intro 21012
intro 21013
gen 21014
gen 21015
gen 21016
gen 21017
mp 158 20729 21018
intro 21019
+ 6324 1
= 21021 133
imp 21022 89
all 21023
imp 21024 89
+ 1566 1
= 21026 6324
imp 21027 89
all 21028
imp 21029 89
+ 6324 8
= 21031 133
spec 21028 8 2026
+ 1566 18
= 21034 6227
+ 13307 1
= 21034 21036
= 21034 1
+ 5 8202
+ 1 21039
+ 1037 113
+ 13307 6189
= 1 21042
= 21042 1
+ 20768 6227
+ 20770 20694
= 21046 1
+ 1 8202
+ 5 21048
spec 32 8202 13768
+ 252 6227
+ 5 21051
+ 395 20694
+ 17 21053
= 21054 25
= 21053 1
+ 1 6324
+ 5 1566
= 21058 8
spec 13619 112 13620
refl 21057
law 21061
subst 21059 6324 8202 21060 21062
+ 309 8
+ 5 5197
= 21064 21065
all 21066
spec 34 252 2026
spec 21067 1 21068
spec 8172 112 21069
subst 21056 21057 21048 21063 21070
refl 21052
law 21072
subst 21055 21051 21048 21071 21073
+ 20770 1
+ 17 5009
= 21075 21076
spec 13418 252 13419
spec 21077 6227 21078
subst 21047 21052 21049 21074 21079
subst 21047 21049 21040 21050 21080
+ 20768 113
+ 20770 6189
= 21083 21075
refl 21082
law 21085
subst 21084 113 6227 20347 21086
+ 1 6189
= 21042 21088
refl 21041
law 21090
subst 21089 1037 20768 20876 21091
subst 21044 21082 21045 21087 21092
subst 21044 21045 21040 21081 21093
subst 21043 21041 21040 21094 21091
+ 8202 13
+ 127 395
+ 21097 13469
= 21098 1
+ 1 20768
+ 112 21100
+ 5 20770
+ 127 21102
= 21103 1
+ 112 20768
+ 1 21105
+ 127 20770
+ 5 21107
= 21108 8
+ 127 25
= 21110 20680
spec 13910 5 13911
spec 21111 252 21112
refl 21106
law 21114
subst 21109 21105 21039 21113 21115
spec 8212 20768 13918
subst 21104 21106 21040 21116 21117
+ 252 13
+ 112 21119
+ 395 13469
+ 127 21121
= 21122 128
= 21121 1
+ 1 1037
+ 5 13307
= 21126 8
refl 21125
law 21128
subst 21127 1037 20768 20876 21129
spec 8172 5 21069
subst 21124 21125 21100 21130 21131
refl 21120
law 21133
subst 21123 21119 21100 21132 21134
+ 21097 1
+ 127 5009
= 21136 21137
+ 1037 1
= 21139 13907
all 21140
spec 23 112 2026
spec 21141 252 21142
spec 21138 13 21143
subst 21099 21120 21101 21135 21144
subst 21099 21101 21040 21118 21145
+ 8202 8
+ 21097 18
= 21148 21136
refl 21147
law 21150
subst 21149 8 13 13710 21151
+ 1 18
= 21034 21153
refl 21031
law 21155
subst 21154 6324 8202 21060 21156
subst 21038 21147 21096 21152 21157
subst 21038 21096 21040 21146 21158
subst 21038 21040 21041 21095 21159
subst 21037 113 17 20759 21160
subst 21035 1037 127 20749 21161
mp 21032 21033 21162
intro 21163
mp 21030 2026 21164
intro 21165
gen 21166
mp 116 2026 21167
intro 21168
dne 21169
mp 21025 2026 21170
intro 21171
gen 21172
mp 131 2026 21173
intro 21174
dne 21175
intro 21176
intro 21177
gen 21178
gen 21179
gen 21180
gen 21181
mp 145 21020 21182
intro 21183
= 8210 17
spec 9174 8 2026
+ 252 18
= 21187 1
= 21187 13
= 1 11713
subst 21190 6189 112 2026 11843
refl 112
law 21192
subst 6429 112 6189 21191 21193
+ 1 20694
+ 11713 5
= 1 21196
= 21196 1
+ 12007 5
= 21199 1
+ 5 9291
spec 32 127 13768
+ 17 1037
= 21203 25
spec 8161 1 8162
refl 8211
law 21206
subst 21204 128 9291 21205 21207
+ 12007 1
+ 17 1661
= 21209 21210
spec 13418 127 13419
spec 21211 1 21212
subst 21200 8211 21201 21208 21213
subst 21200 21201 21195 21202 21214
= 21196 13
spec 8161 5 8162
refl 8229
law 21218
subst 21216 6189 20694 21217 21219
subst 21198 20703 21195 21215 21220
subst 21197 8229 21195 21221 21219
+ 127 13
+ 252 13469
= 21224 1
+ 5 11713
= 21226 8
refl 21088
law 21228
subst 21227 6189 20694 21217 21229
spec 8173 1 8174
spec 13909 5 21231
subst 21225 21088 21195 21230 21232
= 21187 1661
refl 8210
law 21235
subst 21234 8 13 13710 21236
subst 21188 21223 21195 21233 21237
subst 21188 21195 8229 21222 21238
subst 21189 6189 112 21194 21239
subst 21188 113 17 20759 21240
mp 21185 21186 21241
intro 21242
mp 9176 2026 21243
intro 21244
gen 21245
mp 116 2026 21246
intro 21247
dne 21248
mp 5633 2026 21249
intro 21250
gen 21251
mp 116 2026 21252
intro 21253
dne 21254
intro 21255
intro 21256
gen 21257
gen 21258
gen 21259
mp 126 21184 21260
intro 21261
= 6256 1
spec 106 0 2026
= 6258 1
subst 21265 5 1 2026 6262
mp 21263 21264 21266
intro 21267
intro 21268
gen 21269
gen 21270
mp 111 21262 21271
intro 21272
= 8962 193
spec 100 51 2026
= 1 6
subst 21276 193 304 16039 20494
subst 16025 304 193 21277 16023
mp 21274 21275 21278
intro 21279
gen 21280
mp 103 21273 21281
intro 21282
spec 95 1 2026
mp 3 21284 6580
intro 21285
gen 21286
mp 98 21283 21287
intro 21288
= 3657 1
spec 90 0 2026
mp 21290 21291 16029
intro 21292
gen 21293
mp 93 21289 21294
intro 21295
* 69 193
* 5 193
* 17 21298
= 21297 21299
imp 84 21300
all 21301
* 59 0
* 5 8968
= 21303 21304
ind 84
* 69 0
= 21307 1
= 3651 70
= 1 3647
mul0 1
law 21311
refl 8968
law 21313
subst 21310 8968 0 21312 21314
refl 3647
law 21316
subst 21309 0 8968 21315 21317
= 1 3651
subst 21319 3647 0 3660 21317
subst 3764 3647 21304 21318 21320
mul0 59
law 21322
subst 21308 0 21304 21321 21323
mp 21305 21306 21324
* 934 6
= 21326 1
+ 82 69
* 934 5
+ 21329 934
= 21330 1
+ 83 69
+ 16697 934
= 21333 1
+ 59 5
* 17 21335
+ 69 17
* 112 21337
= 21338 882
= 1 1803
mulS 5 1
law 21341
refl 21298
law 21343
subst 21340 21298 21335 21342 21344
refl 21336
law 21346
subst 21339 21335 21298 21345 21347
= 1 21338
* 112 1343
+ 16697 882
= 21350 21351
spec 4470 59 4471
spec 21352 5 21353
subst 21349 21336 21332 21354 21347
subst 21334 21336 21299 21348 21355
= 21330 6238
refl 21328
law 21358
subst 21357 82 83 2026 21359
subst 21331 21332 21299 21356 21360
mulS 69 1
law 21362
subst 21327 21328 21299 21361 21363
intro 21364
gen 21365
mp 21302 21325 21366
gen 21367
gen 21368
mp 87 21296 21369
intro 21370
* 6196 5
= 21372 1
* 1 18
* 5 6196
= 21375 1
+ 6584 64
+ 355 1307
= 21378 1
+ 70 64
+ 148 1307
= 21381 1813
spec 66 1 2026
spec 65 5 21383
refl 21380
law 21385
subst 21382 64 59 21384 21386
= 21378 6114
spec 65 17 21383
refl 21377
law 21390
subst 21388 6584 70 21389 21391
subst 21379 21380 77 21387 21392
* 5 113
+ 355 59
= 21394 21395
spec 73 17 13563
spec 21396 5 21397
subst 21376 21377 77 21393 21398
* 6196 1
* 1 6196
= 21400 21401
spec 66 18 2026
spec 21402 1 21403
subst 21373 21374 77 21399 21404
gen 21405
gen 21406
gen 21407
mp 81 21371 21408
intro 21409
* 17 20518
* 17 193
+ 69 21412
= 21411 21413
imp 72 21414
all 21415
* 5 3657
+ 59 3647
= 21417 21418
ind 72
* 17 6256
= 21421 1
= 69 1
+ 59 0
+ 69 0
= 21425 1343
refl 21424
law 21427
subst 21426 0 3647 21320 21428
= 1 21425
add0 59
law 21431
subst 21430 21424 59 21432 21428
subst 21423 21424 21418 21429 21433
= 21421 70
refl 21417
law 21436
subst 21435 3657 1 16029 21437
subst 21422 59 21418 21434 21438
mp 21419 21420 21439
* 112 20531
= 21441 1
* 17 9
s 18
* 112 21444
= 21445 1
+ 68 17
* 112 18
+ 21448 112
= 21449 1
+ 71 17
+ 934 148
+ 21452 112
= 21453 1
+ 70 17
+ 69 21455
+ 148 112
+ 934 21457
= 21458 1361
* 112 6
= 1 21460
mulS 17 1
law 21462
refl 21412
law 21464
subst 21461 21412 21455 21463 21465
refl 21456
law 21467
subst 21459 21455 21412 21466 21468
+ 21452 1
+ 934 1813
= 21470 21471
+ 3809 1
+ 1429 8
= 21473 21474
all 21475
spec 23 69 2026
spec 21476 70 21477
spec 21472 17 21478
subst 21454 21456 21413 21469 21479
= 21449 6227
refl 21447
law 21482
subst 21481 68 71 2026 21483
subst 21450 21451 21413 21480 21484
mulS 17 8
law 21486
subst 21446 21447 21413 21485 21487
= 21441 882
addS 5 1
law 21490
refl 21411
law 21492
subst 21489 20518 9 21491 21493
subst 21442 21443 21413 21488 21494
intro 21495
gen 21496
mp 21416 21440 21497
gen 21498
gen 21499
mp 75 21410 21500
intro 21501
= 21298 18925
imp 65 21503
all 21504
= 8968 48
ind 65
= 3647 1
= 1 6582
spec 49 1 2026
refl 48
law 21511
subst 21509 48 0 21510 21512
subst 21508 0 48 21513 21312
mp 21506 21507 21514
= 1803 1
= 21337 1
+ 64 5
* 6 17
= 1 21519
spec 62 1 2026
spec 61 5 21521
refl 18925
law 21523
subst 21520 18925 21518 21522 21524
= 21337 42
refl 21335
law 21527
subst 21526 59 64 2026 21528
subst 21517 21518 18925 21525 21529
subst 21516 21335 18925 21530 21342
intro 21531
gen 21532
mp 21505 21515 21533
gen 21534
mp 67 21502 21535
intro 21536
* 6 193
+ 21298 193
= 21538 21539
imp 61 21540
all 21541
+ 8968 0
= 19060 21543
ind 61
= 19064 1
= 1 3648
add0 8968
law 21548
refl 21543
law 21550
subst 21547 21543 8968 21549 21551
subst 3764 8968 21543 21552 21315
subst 21546 0 21543 21553 19068
mp 21544 21545 21554
* 168 6
= 21556 1
+ 9197 168
= 21558 1
+ 60 6
+ 69 5
+ 21561 168
= 21562 1
+ 60 5
s 21564
+ 21561 17
s 21566
= 21567 1
+ 21335 1
s 21569
+ 21337 5
s 21571
= 21572 1
+ 21335 193
+ 21337 6
= 21575 20520
refl 21574
law 21577
subst 21576 21335 21298 21345 21578
= 1 21575
addS 21335 1
law 21581
subst 21580 21574 21570 21582 21578
subst 21573 21574 21539 21579 21583
= 21567 193
+ 21561 1
+ 1343 5
= 21586 21587
+ 1020 1
+ 1361 5
= 21589 21590
all 21591
spec 29 59 2026
spec 21592 1 21593
spec 21588 5 21594
refl 21565
law 21596
subst 21585 21564 21569 21595 21597
subst 21568 21570 21539 21584 21598
addS 60 5
law 21600
subst 21563 21565 21539 21599 21601
= 21558 20523
subst 21603 58 60 2026 19186
subst 21559 21560 21539 21602 21604
mulS 6 1
law 21606
subst 21557 19184 21539 21605 21607
intro 21608
gen 21609
mp 21542 21555 21610
gen 21611
mp 63 21537 21612
intro 21613
* 51 193
= 21615 193
imp 56 21616
all 21617
* 51 0
= 21619 0
ind 56
mul0 51
law 21622
mp 21620 21621 21623
* 51 6
= 21625 1
+ 55 51
+ 218 51
= 21628 1
+ 55 0
s 21630
+ 218 0
s 21632
= 21633 1
subst 18048 55 1 2026 18050
= 21633 193
add0 55
law 21637
refl 21631
law 21639
subst 21636 21630 55 21638 21640
subst 21634 18041 193 21635 21641
addS 55 0
law 21643
subst 21629 21631 193 21642 21644
mulS 51 1
law 21646
subst 21626 21627 193 21645 21647
intro 21648
gen 21649
mp 21618 21624 21650
mp 57 21614 21651
intro 21652
= 13511 1
+ 8968 1
+ 3647 5
= 21656 1
= 21656 13
refl 21655
law 21659
subst 21658 8968 0 21312 21660
subst 21657 2 1 6580 21661
mulS 1 0
law 21663
subst 21654 21655 1 21662 21664
gen 21665
mp 54 21653 21666
intro 21667
* 0 193
= 21669 0
imp 49 21670
all 21671
* 0 0
= 21673 0
ind 49
mul0 0
law 21676
mp 21674 21675 21677
* 0 6
= 21679 1
+ 48 0
+ 6582 0
= 21682 1
add0 48
law 21684
subst 21683 48 0 2026 21685
mulS 0 1
law 21687
subst 21680 21681 0 21686 21688
intro 21689
gen 21690
mp 21672 21678 21691
mp 50 21668 21692
intro 21693
= 113 25
imp 21695 3807
= 128 8
imp 21697 6632
all 21698
spec 40 17 2026
spec 21699 5 21700
spec 21696 1 21701
= 135 1
= 20577 1
spec 14 5 16022
subst 21704 13 8 21705 2026
subst 21703 42 8 21706 20613
mp 36 21702 21707
intro 21708
gen 21709
gen 21710
gen 21711
mp 47 21694 21712
intro 21713
+ 17 193
= 21715 20518
imp 21716 37
imp 38 21717
all 21718
= 6256 3657
imp 21720 104
ind 38
subst 21265 3657 1 16029 2026
subst 1446 6256 1 21723 20536
intro 21724
mp 21721 21722 21725
= 20573 9
inj 25 8
law 21728
+ 112 6
= 21730 1
subst 21731 20518 9 21491 2026
= 1 21730
addS 17 1
law 21734
refl 21715
law 21736
subst 21733 21715 20573 21735 21737
subst 20575 21715 9 21732 21738
mp 21727 21729 21739
mp 36 2026 21740
intro 21741
intro 21742
gen 21743
mp 21719 21726 21744
gen 21745
gen 21746
mp 41 21714 21747
intro 21748
+ 112 18
= 21750 1
+ 6196 5
= 21752 1
+ 13469 1
+ 17 112
+ 21755 1
= 21756 14186
spec 13418 17 13419
spec 21757 1 21758
= 21752 13
spec 6228 5 6229
refl 19
law 21762
subst 21760 18 13469 21761 21763
subst 21753 21754 31 21759 21764
= 1 21752
+ 6196 1
= 21767 14185
spec 8231 5 8232
spec 21768 1 21769
subst 21766 19 20 21770 21763
subst 21751 19 31 21765 21771
gen 21772
gen 21773
gen 21774
mp 35 21749 21775
intro 21776
+ 17 13
+ 135 17
= 1 21779
spec 8231 1 8232
spec 13417 5 21781
refl 26
law 21783
subst 21780 26 21778 21782 21784
= 21750 113
refl 20
law 21787
subst 21786 8 13 13710 21788
subst 21751 21778 26 21785 21789
subst 21753 20 26 21790 21770
gen 21791
gen 21792
gen 21793
mp 30 21777 21794
intro 21795
+ 18 193
+ 17 20518
= 21797 21798
imp 21 21799
all 21800
+ 8 0
+ 5 3657
= 21802 21803
ind 21
+ 18 0
= 21806 1
= 18 25
= 1 6256
refl 3657
law 21810
subst 21809 3657 1 16029 21811
refl 8
law 21813
subst 21808 1 3657 21812 21814
add0 8
law 21816
subst 21807 8 21803 21815 21817
mp 21804 21805 21818
+ 6196 6
= 21820 1
s 19
s 21752
= 21823 1
s 20
s 21750
= 21826 1
+ 17 9
+ 112 21444
= 21829 113
= 1 20531
subst 21831 20518 9 21491 20547
refl 21828
law 21833
subst 21830 9 20518 21832 21834
= 1 21829
addS 17 8
law 21837
subst 21836 21828 21825 21838 21834
subst 21827 21828 21798 21835 21839
= 21823 193
refl 21822
law 21842
subst 21841 19 20 2026 21843
subst 21824 21825 21798 21840 21844
addS 18 1
law 21846
subst 21821 21822 21798 21845 21847
intro 21848
gen 21849
mp 21801 21819 21850
gen 21851
gen 21852
mp 24 21796 21853
intro 21854
= 20518 15989
imp 14 21856
all 21857
= 3657 2
ind 14
+ 0 5
= 1 21861
refl 2
law 21863
subst 21862 2 1 6580 21864
subst 21263 1 2 21865 16029
mp 21859 21860 21866
= 21444 1
s 13
= 1 15992
spec 11 1 2026
spec 10 5 21871
subst 21870 15989 21869 21872 16041
= 21444 193
refl 9
law 21875
subst 21874 8 13 2026 21876
subst 21868 21869 15989 21873 21877
subst 20532 9 15989 21878 21491
intro 21879
gen 21880
mp 21858 21867 21881
gen 21882
mp 16 21855 21883
intro 21884
+ 6 193
s 20518
= 21886 21887
imp 10 21888
all 21889
+ 193 0
= 21891 16026
ind 10
+ 6 0
= 21894 1
subst 20472 1 3657 21812 20494
add0 193
law 21897
subst 21895 193 16026 21896 21898
mp 21892 21893 21899
+ 168 6
= 21901 1
s 7
s 15995
= 21904 1
s 9
s 21444
= 21907 193
refl 21906
law 21909
subst 21908 9 20518 21832 21910
= 21904 193
refl 21903
law 21913
subst 21912 7 9 2026 21914
subst 21905 21906 21887 21911 21915
addS 6 1
law 21917
subst 21902 21903 21887 21916 21918
intro 21919
gen 21920
mp 21890 21900 21921
gen 21922
mp 12 21885 21923
intro 21924
+ 0 193
= 21926 193
imp 3 21927
all 21928
= 3654 0
ind 3
mp 21930 21931 3656
+ 0 6
= 21933 1
s 2
s 21861
= 21936 193
refl 21935
law 21938
subst 21937 2 1 2026 21939
addS 0 1
law 21941
subst 21934 21935 193 21940 21942
intro 21943
gen 21944
mp 21929 21932 21945
mp 4 21925 21946"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 9 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n7) + n13) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n6 = 0) → (n8 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n8) + n13) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n6 = 0) → (n9 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n9) + n13) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((n7 = 0) → (n12 = (n1 * n11))) → (((((n8 = 0) → (n12 = (n2 * n10))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = 0) → (n12 = n0))))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = (Nat.succ 0)) → (n12 = n1))))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = 0) → (n12 = n2))))) → ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = (Nat.succ 0)) → (n12 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n4 = 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n7) + n13) = 0))))) → ((((n6 = 0) → (n8 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n8) + n13) = 0))))) → ((((n6 = 0) → (n9 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n9) + n13) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n11) = n8))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n12) = n9))))) → (((n7 = 0) → (n12 = (n1 * n11))) ∧ (((n8 = 0) → (n12 = (n2 * n10))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = 0) → (n12 = n0))))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = (Nat.succ 0)) → (n12 = n1))))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = 0) → (n12 = n2))))) ∧ (((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = (Nat.succ 0)) → (n12 = n3))))))))))))))))))))))))) → (n4 = 0))))))) :=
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
