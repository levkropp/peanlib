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
z
= 0 1
s 1
s 3
v n0
+ 4 5
v n1
* 3 7
s 8
= 6 9
bot
imp 10 11
all 12
imp 13 11
v n2
* 5 9
+ 16 3
= 15 17
imp 18 11
all 19
imp 20 11
imp 21 11
imp 14 22
imp 23 11
s 15
+ 25 5
v n12
= 26 27
imp 28 11
all 29
imp 30 11
s 7
+ 32 5
v n3
* 25 34
s 35
= 33 36
imp 37 11
all 38
imp 39 11
v n4
* 5 36
+ 42 7
= 41 43
imp 44 11
all 45
imp 46 11
imp 47 11
imp 40 48
imp 49 11
* 7 4
s 51
+ 52 5
s 25
* 54 34
s 55
= 53 56
imp 57 11
all 58
imp 59 11
* 5 56
+ 61 51
= 41 62
imp 63 11
all 64
imp 65 11
imp 66 11
imp 60 67
imp 68 11
imp 50 69
imp 31 70
all 71
all 72
v n9
s 74
+ 75 5
v n10
s 77
* 78 7
s 79
= 76 80
imp 81 11
all 82
imp 83 11
* 5 80
+ 85 74
= 15 86
imp 87 11
all 88
imp 89 11
imp 90 11
imp 84 91
imp 92 11
imp 93 11
imp 73 94
imp 95 11
imp 96 11
imp 24 97
imp 98 11
imp 99 11
all 100
imp 101 11
imp 102 11
all 103
imp 104 11
v n5
= 106 1
imp 2 107
+ 3 5
v n7
= 109 110
imp 111 11
all 112
imp 113 11
v n8
= 33 115
imp 116 11
all 117
imp 118 11
* 110 0
+ 120 5
v n11
= 121 122
imp 123 11
imp 119 124
imp 125 11
imp 126 11
all 127
imp 128 11
imp 114 129
imp 130 11
imp 108 131
imp 132 11
= 41 1
imp 2 134
* 110 106
+ 136 5
= 137 77
imp 138 11
imp 119 139
imp 140 11
imp 141 11
all 142
imp 143 11
imp 114 144
imp 145 11
imp 135 146
imp 147 11
= 34 1
imp 2 149
* 110 41
+ 151 5
= 152 74
imp 153 11
imp 119 154
imp 155 11
imp 156 11
all 157
imp 158 11
imp 114 159
imp 160 11
imp 150 161
imp 162 11
= 4 1
= 15 106
imp 164 165
= 109 4
imp 167 11
all 168
imp 169 11
s 34
+ 171 5
= 172 4
imp 173 11
all 174
imp 175 11
* 4 5
+ 177 34
= 178 0
imp 179 11
all 180
imp 181 11
imp 182 11
imp 176 183
imp 184 11
imp 170 185
imp 186 11
imp 166 187
imp 188 11
= 7 41
imp 164 190
= 26 4
imp 192 11
all 193
imp 194 11
+ 177 15
= 196 106
imp 197 11
all 198
imp 199 11
imp 200 11
imp 195 201
imp 202 11
imp 170 203
imp 204 11
imp 191 205
imp 206 11
= 5 34
imp 164 208
= 33 4
imp 210 11
all 211
imp 212 11
+ 177 7
= 214 41
imp 215 11
all 216
imp 217 11
imp 218 11
imp 213 219
imp 220 11
imp 170 221
imp 222 11
imp 209 223
imp 224 11
v n13
* 226 7
= 5 227
imp 107 228
* 27 15
= 5 230
imp 134 231
imp 107 11
imp 134 11
= 15 1
= 7 1
v n14
= 5 237
imp 236 238
imp 235 239
imp 234 240
imp 233 241
= 7 3
= 5 226
imp 243 244
imp 235 245
imp 234 246
imp 233 247
= 15 3
= 5 27
imp 236 250
imp 249 251
imp 234 252
imp 233 253
= 5 122
imp 243 255
imp 249 256
imp 234 257
imp 233 258
imp 259 11
imp 254 260
imp 261 11
imp 262 11
imp 248 263
imp 264 11
imp 265 11
imp 242 266
imp 267 11
imp 268 11
imp 232 269
imp 270 11
imp 271 11
imp 229 272
imp 273 11
imp 225 274
imp 207 275
imp 189 276
imp 163 277
imp 148 278
imp 133 279
imp 105 280
all 281
all 282
all 283
all 284
all 285
all 286
all 287
all 288
imp 257 11
imp 252 290
imp 291 11
imp 292 11
imp 246 293
imp 294 11
imp 295 11
imp 240 296
imp 297 11
imp 225 298
imp 207 299
imp 189 300
imp 163 301
imp 148 302
imp 133 303
imp 105 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
imp 289 313
imp 2 314
all 315
all 316
all 317
all 318
all 319
all 320
all 321"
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
= 193 6
imp 194 80
all 195
imp 196 80
all 197
= 193 5
imp 199 80
all 200
imp 201 80
imp 202 174
all 203
= 7 17
imp 205 80
all 206
imp 207 80
imp 177 208
all 209
all 210
s 113
+ 212 1
v n5
s 214
= 213 215
imp 216 80
all 217
imp 218 80
* 212 5
+ 220 98
= 221 214
* 212 1
+ 223 17
= 224 214
imp 225 181
imp 222 226
imp 219 227
all 228
all 229
all 230
all 231
all 232
all 233
s 98
+ 235 1
= 236 214
imp 237 80
all 238
imp 239 80
* 113 98
+ 241 17
= 242 214
imp 243 80
imp 240 244
imp 245 80
= 7 214
imp 247 80
all 248
imp 249 80
* 113 5
+ 251 1
= 252 214
imp 253 80
imp 250 254
imp 255 80
= 98 5
= 17 1
imp 258 80
imp 257 259
imp 260 80
imp 256 261
imp 246 262
all 263
all 264
all 265
all 266
all 267
all 268
= 17 0
= 5 98
imp 270 271
= 193 98
imp 273 80
all 274
imp 275 80
= 146 98
imp 277 80
all 278
imp 279 80
* 98 1
+ 281 17
= 282 113
imp 283 80
all 284
imp 285 80
imp 286 80
imp 280 287
imp 288 80
imp 276 289
imp 290 80
imp 272 291
imp 292 80
= 1 98
imp 270 294
= 7 98
imp 296 80
all 297
imp 298 80
+ 281 5
= 300 113
imp 301 80
all 302
imp 303 80
imp 304 80
imp 299 305
imp 306 80
imp 276 307
imp 308 80
imp 295 309
imp 310 80
imp 311 90
imp 293 312
all 313
all 314
all 315
all 316
= 5 0
imp 318 168
= 193 17
imp 320 80
all 321
imp 322 80
+ 67 5
= 324 0
imp 325 80
all 326
imp 327 80
imp 328 80
imp 208 329
imp 330 80
imp 323 331
imp 332 80
imp 319 333
imp 334 80
imp 335 168
all 336
all 337
v n8
= 339 0
s 51
= 341 0
= 17 113
imp 342 343
= 193 341
imp 345 80
all 346
imp 347 80
= 236 341
imp 349 80
all 350
imp 351 80
* 341 1
+ 353 98
= 354 214
imp 355 80
all 356
imp 357 80
imp 358 80
imp 352 359
imp 360 80
imp 348 361
imp 362 80
imp 344 363
imp 364 80
imp 342 271
= 146 341
imp 367 80
all 368
imp 369 80
+ 353 17
= 371 113
imp 372 80
all 373
imp 374 80
imp 375 80
imp 370 376
imp 377 80
imp 348 378
imp 379 80
imp 366 380
imp 381 80
= 113 0
v n7
* 384 5
= 1 385
imp 383 386
= 98 0
v n6
* 389 17
= 1 390
imp 388 391
imp 383 80
imp 388 80
= 1 339
imp 318 395
imp 270 396
imp 394 397
imp 393 398
= 5 51
= 1 384
imp 400 401
imp 270 402
imp 394 403
imp 393 404
= 17 51
= 1 389
imp 318 407
imp 406 408
imp 394 409
imp 393 410
= 1 214
imp 400 412
imp 406 413
imp 394 414
imp 393 415
imp 416 80
imp 411 417
imp 418 80
imp 419 80
imp 405 420
imp 421 80
imp 422 80
imp 399 423
imp 424 80
imp 425 80
imp 392 426
imp 427 80
imp 428 80
imp 387 429
imp 430 80
imp 414 80
imp 409 432
imp 433 80
imp 434 80
imp 403 435
imp 436 80
imp 437 80
imp 397 438
imp 439 80
imp 431 440
imp 382 441
imp 365 442
imp 340 443
all 444
all 445
all 446
all 447
all 448
all 449
all 450
all 451
all 452
= 214 0
v n13
* 455 5
= 1 456
imp 454 457
v n12
* 459 17
= 1 460
imp 383 461
imp 454 80
v n14
= 1 464
imp 318 465
imp 270 466
imp 393 467
imp 463 468
= 1 455
imp 400 470
imp 270 471
imp 393 472
imp 463 473
= 1 459
imp 318 475
imp 406 476
imp 393 477
imp 463 478
v n11
= 1 480
imp 400 481
imp 406 482
imp 393 483
imp 463 484
imp 485 80
imp 479 486
imp 487 80
imp 488 80
imp 474 489
imp 490 80
imp 491 80
imp 469 492
imp 493 80
imp 494 80
imp 462 495
imp 496 80
imp 497 80
imp 458 498
imp 499 80
= 5 113
imp 342 501
= 371 214
imp 503 80
all 504
imp 505 80
imp 506 80
imp 370 507
imp 508 80
imp 348 509
imp 510 80
imp 502 511
imp 512 80
= 17 214
imp 342 514
= 354 389
imp 516 80
all 517
imp 518 80
imp 519 80
imp 352 520
imp 521 80
imp 348 522
imp 523 80
imp 515 524
imp 525 80
= 464 0
v n15
= 528 0
= 98 389
imp 342 530
= 213 341
imp 532 80
all 533
imp 534 80
+ 353 113
= 536 384
imp 537 80
all 538
imp 539 80
imp 540 80
imp 535 541
imp 542 80
imp 348 543
imp 544 80
imp 531 545
imp 546 80
= 389 0
* 464 17
= 1 549
imp 548 550
* 455 98
= 1 552
imp 454 553
imp 548 80
= 1 528
imp 270 556
imp 388 557
imp 463 558
imp 555 559
imp 406 465
imp 388 561
imp 463 562
imp 555 563
= 98 51
imp 270 470
imp 565 566
imp 463 567
imp 555 568
imp 406 475
imp 565 570
imp 463 571
imp 555 572
imp 573 80
imp 569 574
imp 575 80
imp 576 80
imp 564 577
imp 578 80
imp 579 80
imp 560 580
imp 581 80
imp 582 80
imp 554 583
imp 584 80
imp 585 80
imp 551 586
imp 587 80
imp 571 80
imp 567 589
imp 590 80
imp 591 80
imp 562 592
imp 593 80
imp 594 80
imp 558 595
imp 596 80
imp 588 597
imp 526 598
imp 547 599
imp 529 600
v n16
= 602 0
= 113 384
imp 342 604
+ 215 1
= 606 341
imp 607 80
all 608
imp 609 80
+ 353 214
= 611 339
imp 612 80
all 613
imp 614 80
imp 615 80
imp 610 616
imp 617 80
imp 348 618
imp 619 80
imp 605 620
imp 621 80
= 5 389
imp 342 623
= 371 384
imp 625 80
all 626
imp 627 80
imp 628 80
imp 370 629
imp 630 80
imp 348 631
imp 632 80
imp 624 633
imp 634 80
= 384 0
* 528 5
= 1 637
imp 636 638
* 464 113
= 1 640
imp 548 641
imp 636 80
= 1 602
imp 318 644
imp 383 645
imp 555 646
imp 643 647
imp 400 556
imp 383 649
imp 555 650
imp 643 651
= 113 51
imp 653 466
imp 555 654
imp 643 655
imp 653 471
imp 555 657
imp 643 658
imp 659 80
imp 656 660
imp 661 80
imp 662 80
imp 652 663
imp 664 80
imp 665 80
imp 648 666
imp 667 80
imp 668 80
imp 642 669
imp 670 80
imp 671 80
imp 639 672
imp 673 80
imp 657 80
imp 654 675
imp 676 80
imp 677 80
imp 650 678
imp 679 80
imp 680 80
imp 646 681
imp 682 80
imp 674 683
imp 635 684
imp 622 685
imp 603 686
all 687
v n17
= 689 0
= 17 339
imp 342 691
v n9
= 354 693
imp 694 80
all 695
imp 696 80
imp 697 80
imp 352 698
imp 699 80
imp 348 700
imp 701 80
imp 692 702
imp 703 80
= 5 384
imp 342 705
= 371 339
imp 707 80
all 708
imp 709 80
imp 710 80
imp 370 711
imp 712 80
imp 348 713
imp 714 80
imp 706 715
imp 716 80
* 602 5
= 1 718
imp 340 719
* 528 17
= 1 721
imp 636 722
imp 340 80
= 1 689
imp 318 725
imp 270 726
imp 643 727
imp 724 728
imp 400 644
imp 270 730
imp 643 731
imp 724 732
imp 318 556
imp 406 734
imp 643 735
imp 724 736
imp 400 465
imp 406 738
imp 643 739
imp 724 740
imp 741 80
imp 737 742
imp 743 80
imp 744 80
imp 733 745
imp 746 80
imp 747 80
imp 729 748
imp 749 80
imp 750 80
imp 723 751
imp 752 80
imp 753 80
imp 720 754
imp 755 80
imp 739 80
imp 735 757
imp 758 80
imp 759 80
imp 731 760
imp 761 80
imp 762 80
imp 727 763
imp 764 80
imp 756 765
imp 717 766
imp 704 767
imp 690 768
all 769
all 770
v n18
= 772 0
= 17 693
imp 342 774
v n10
= 354 776
imp 777 80
all 778
imp 779 80
imp 780 80
imp 352 781
imp 782 80
imp 348 783
imp 784 80
imp 775 785
imp 786 80
= 693 0
* 689 5
= 1 789
imp 788 790
* 602 17
= 1 792
imp 388 793
imp 788 80
= 1 772
imp 318 796
imp 270 797
imp 394 798
imp 795 799
imp 400 725
imp 270 801
imp 394 802
imp 795 803
imp 406 645
imp 394 805
imp 795 806
imp 406 649
imp 394 808
imp 795 809
imp 810 80
imp 807 811
imp 812 80
imp 813 80
imp 804 814
imp 815 80
imp 816 80
imp 800 817
imp 818 80
imp 819 80
imp 794 820
imp 821 80
imp 822 80
imp 791 823
imp 824 80
imp 808 80
imp 805 826
imp 827 80
imp 828 80
imp 802 829
imp 830 80
imp 831 80
imp 798 832
imp 833 80
imp 825 834
imp 382 835
imp 787 836
imp 773 837
all 838
all 839
all 840
v n19
= 842 0
* 772 5
= 1 844
imp 383 845
* 689 17
= 1 847
imp 388 848
= 1 842
imp 318 850
imp 270 851
imp 394 852
imp 393 853
imp 400 796
imp 270 855
imp 394 856
imp 393 857
imp 406 726
imp 394 859
imp 393 860
imp 406 730
imp 394 862
imp 393 863
imp 864 80
imp 861 865
imp 866 80
imp 867 80
imp 858 868
imp 869 80
imp 870 80
imp 854 871
imp 872 80
imp 873 80
imp 849 874
imp 875 80
imp 876 80
imp 846 877
imp 878 80
imp 862 80
imp 859 880
imp 881 80
imp 882 80
imp 856 883
imp 884 80
imp 885 80
imp 852 886
imp 887 80
imp 879 888
imp 382 889
imp 365 890
imp 843 891
all 892
all 893
all 894
all 895
v n20
= 897 0
* 842 5
= 1 899
imp 383 900
* 772 17
= 1 902
imp 388 903
= 1 897
imp 318 905
imp 270 906
imp 394 907
imp 393 908
imp 400 850
imp 270 910
imp 394 911
imp 393 912
imp 406 797
imp 394 914
imp 393 915
imp 916 417
imp 917 80
imp 918 80
imp 913 919
imp 920 80
imp 921 80
imp 909 922
imp 923 80
imp 924 80
imp 904 925
imp 926 80
imp 927 80
imp 901 928
imp 929 80
imp 914 432
imp 931 80
imp 932 80
imp 911 933
imp 934 80
imp 935 80
imp 907 936
imp 937 80
imp 930 938
imp 382 939
imp 365 940
imp 898 941
all 942
all 943
all 944
all 945
all 946
v n21
= 948 0
* 897 5
= 1 950
imp 383 951
= 1 948
imp 318 953
imp 270 954
imp 394 955
imp 393 956
imp 400 905
imp 270 958
imp 394 959
imp 393 960
imp 961 420
imp 962 80
imp 963 80
imp 957 964
imp 965 80
imp 966 80
imp 392 967
imp 968 80
imp 969 80
imp 952 970
imp 971 80
imp 959 435
imp 973 80
imp 974 80
imp 955 975
imp 976 80
imp 972 977
imp 382 978
imp 365 979
imp 949 980
all 981
all 982
all 983
all 984
all 985
all 986
v n22
= 988 0
= 1 988
imp 318 990
imp 270 991
imp 394 992
imp 393 993
imp 994 423
imp 995 80
imp 996 80
imp 392 997
imp 998 80
imp 999 80
imp 387 1000
imp 1001 80
imp 992 438
imp 1003 80
imp 1002 1004
imp 382 1005
imp 365 1006
imp 989 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
hyp
spec 452 464 1016
spec 1015 455 1017
spec 987 459 1018
spec 947 480 1019
spec 896 214 1020
spec 841 113 1021
spec 771 17 1022
spec 688 5 1023
spec 601 1 1024
mp 527 1025 1016
mp 526 1026 1016
mp 513 1027 1016
imp 342 294
= 7 341
imp 1030 80
all 1031
imp 1032 80
+ 353 5
= 1034 113
imp 1035 80
all 1036
imp 1037 80
imp 1038 80
imp 1033 1039
imp 1040 80
imp 348 1041
imp 1042 80
imp 1029 1043
imp 1044 80
imp 548 388
= 193 384
imp 1047 80
all 1048
imp 1049 80
= 7 339
imp 1051 80
all 1052
imp 1053 80
* 384 113
+ 1055 1
= 1056 693
imp 1057 80
imp 1054 1058
imp 1059 80
imp 1060 80
all 1061
imp 1062 80
imp 1050 1063
imp 1064 80
imp 1046 1065
imp 1066 80
imp 548 383
* 384 214
+ 1069 1
= 1070 776
imp 1071 80
imp 1054 1072
imp 1073 80
imp 1074 80
all 1075
imp 1076 80
imp 1050 1077
imp 1078 80
imp 1068 1079
imp 1080 80
imp 548 454
* 384 389
+ 1083 1
= 1084 480
imp 1085 80
imp 1054 1086
imp 1087 80
imp 1088 80
all 1089
imp 1090 80
imp 1050 1091
imp 1092 80
imp 1082 1093
imp 1094 80
+ 341 1
* 51 5
s 1097
= 1096 1098
imp 1099 80
all 1100
imp 1101 80
* 1 1098
+ 1103 51
= 17 1104
imp 1105 80
all 1106
imp 1107 80
imp 1108 80
imp 1102 1109
imp 1110 80
= 146 459
imp 1112 80
all 1113
imp 1114 80
* 145 98
s 1116
= 7 1117
imp 1118 80
all 1119
imp 1120 80
* 1 1117
+ 1122 5
= 113 1123
imp 1124 80
all 1125
imp 1126 80
imp 1127 80
imp 1121 1128
imp 1129 80
* 5 341
s 1131
+ 1132 1
s 145
* 1134 98
s 1135
= 1133 1136
imp 1137 80
all 1138
imp 1139 80
* 1 1136
+ 1141 1131
= 113 1142
imp 1143 80
all 1144
imp 1145 80
imp 1146 80
imp 1140 1147
imp 1148 80
imp 1130 1149
imp 1115 1150
all 1151
all 1152
s 693
+ 1154 1
s 776
* 1156 5
s 1157
= 1155 1158
imp 1159 80
all 1160
imp 1161 80
* 1 1158
+ 1163 693
= 17 1164
imp 1165 80
all 1166
imp 1167 80
imp 1168 80
imp 1162 1169
imp 1170 80
imp 1171 80
imp 1153 1172
imp 1173 80
imp 1174 80
imp 1111 1175
imp 1176 80
imp 1177 80
all 1178
imp 1179 80
imp 1180 80
all 1181
imp 1182 80
= 146 455
imp 1184 80
all 1185
imp 1186 80
imp 1187 1150
all 1188
all 1189
+ 1156 1
s 480
* 1192 5
s 1193
= 1191 1194
imp 1195 80
all 1196
imp 1197 80
* 1 1194
+ 1199 776
= 17 1200
imp 1201 80
all 1202
imp 1203 80
imp 1204 80
imp 1198 1205
imp 1206 80
imp 1207 80
imp 1190 1208
imp 1209 80
imp 1210 80
imp 1111 1211
imp 1212 80
imp 1213 80
all 1214
imp 1215 80
imp 1216 80
all 1217
imp 1218 80
imp 636 548
= 193 339
imp 1221 80
all 1222
imp 1223 80
= 7 693
imp 1225 80
all 1226
imp 1227 80
* 339 384
+ 1229 1
= 1230 459
imp 1231 80
imp 1228 1232
imp 1233 80
imp 1234 80
all 1235
imp 1236 80
imp 1224 1237
imp 1238 80
imp 1220 1239
imp 1240 80
imp 636 454
* 339 389
+ 1243 1
= 1244 480
imp 1245 80
imp 1228 1246
imp 1247 80
imp 1248 80
all 1249
imp 1250 80
imp 1224 1251
imp 1252 80
imp 1242 1253
imp 1254 80
imp 636 383
* 339 214
+ 1257 1
= 1258 776
imp 1259 80
imp 1228 1260
imp 1261 80
imp 1262 80
all 1263
imp 1264 80
imp 1224 1265
imp 1266 80
imp 1256 1267
imp 1268 80
= 1 113
imp 342 1270
= 1034 214
imp 1272 80
all 1273
imp 1274 80
imp 1275 80
imp 1033 1276
imp 1277 80
imp 348 1278
imp 1279 80
imp 1271 1280
imp 1281 80
imp 1282 588
imp 526 1283
imp 547 1284
imp 1269 1285
imp 1255 1286
imp 1241 1287
imp 1219 1288
= 146 464
imp 1290 80
all 1291
imp 1292 80
imp 1293 1150
all 1294
all 1295
+ 1192 1
s 459
* 1298 5
s 1299
= 1297 1300
imp 1301 80
all 1302
imp 1303 80
* 1 1300
+ 1305 480
= 17 1306
imp 1307 80
all 1308
imp 1309 80
imp 1310 80
imp 1304 1311
imp 1312 80
imp 1313 80
imp 1296 1314
imp 1315 80
imp 1316 80
imp 1111 1317
imp 1318 80
imp 1319 80
all 1320
imp 1321 80
imp 1322 80
all 1323
imp 1324 80
imp 340 636
= 193 693
imp 1327 80
all 1328
imp 1329 80
= 7 776
imp 1331 80
all 1332
imp 1333 80
* 693 339
+ 1335 1
= 1336 455
imp 1337 80
imp 1334 1338
imp 1339 80
imp 1340 80
all 1341
imp 1342 80
imp 1330 1343
imp 1344 80
imp 1326 1345
imp 1346 80
imp 340 548
* 693 384
+ 1349 1
= 1350 459
imp 1351 80
imp 1334 1352
imp 1353 80
imp 1354 80
all 1355
imp 1356 80
imp 1330 1357
imp 1358 80
imp 1348 1359
imp 1360 80
imp 340 454
* 693 389
+ 1363 1
= 1364 480
imp 1365 80
imp 1334 1366
imp 1367 80
imp 1368 80
all 1369
imp 1370 80
imp 1330 1371
imp 1372 80
imp 1362 1373
imp 1374 80
imp 342 412
= 1034 389
imp 1377 80
all 1378
imp 1379 80
imp 1380 80
imp 1033 1381
imp 1382 80
imp 348 1383
imp 1384 80
imp 1376 1385
imp 1386 80
imp 1387 674
imp 635 1388
imp 622 1389
imp 1375 1390
imp 1361 1391
imp 1347 1392
imp 1325 1393
all 1394
= 146 528
imp 1396 80
all 1397
imp 1398 80
imp 1399 1150
all 1400
all 1401
+ 1298 1
s 455
* 1404 5
s 1405
= 1403 1406
imp 1407 80
all 1408
imp 1409 80
* 1 1406
+ 1411 459
= 17 1412
imp 1413 80
all 1414
imp 1415 80
imp 1416 80
imp 1410 1417
imp 1418 80
imp 1419 80
imp 1402 1420
imp 1421 80
imp 1422 80
imp 1111 1423
imp 1424 80
imp 1425 80
all 1426
imp 1427 80
imp 1428 80
all 1429
imp 1430 80
imp 788 340
= 193 776
imp 1433 80
all 1434
imp 1435 80
= 7 480
imp 1437 80
all 1438
imp 1439 80
* 776 693
+ 1441 1
= 1442 464
imp 1443 80
imp 1440 1444
imp 1445 80
imp 1446 80
all 1447
imp 1448 80
imp 1436 1449
imp 1450 80
imp 1432 1451
imp 1452 80
imp 788 636
* 776 339
+ 1455 1
= 1456 455
imp 1457 80
imp 1440 1458
imp 1459 80
imp 1460 80
all 1461
imp 1462 80
imp 1436 1463
imp 1464 80
imp 1454 1465
imp 1466 80
imp 788 548
* 776 384
+ 1469 1
= 1470 459
imp 1471 80
imp 1440 1472
imp 1473 80
imp 1474 80
all 1475
imp 1476 80
imp 1436 1477
imp 1478 80
imp 1468 1479
imp 1480 80
imp 342 407
= 1034 384
imp 1483 80
all 1484
imp 1485 80
imp 1486 80
imp 1033 1487
imp 1488 80
imp 348 1489
imp 1490 80
imp 1482 1491
imp 1492 80
imp 1493 756
imp 717 1494
imp 704 1495
imp 1481 1496
imp 1467 1497
imp 1453 1498
imp 1431 1499
all 1500
all 1501
= 146 602
imp 1503 80
all 1504
imp 1505 80
imp 1506 1150
all 1507
all 1508
+ 1404 1
s 464
* 1511 5
s 1512
= 1510 1513
imp 1514 80
all 1515
imp 1516 80
* 1 1513
+ 1518 455
= 17 1519
imp 1520 80
all 1521
imp 1522 80
imp 1523 80
imp 1517 1524
imp 1525 80
imp 1526 80
imp 1509 1527
imp 1528 80
imp 1529 80
imp 1111 1530
imp 1531 80
imp 1532 80
all 1533
imp 1534 80
imp 1535 80
all 1536
imp 1537 80
= 776 0
imp 1539 788
= 193 480
imp 1541 80
all 1542
imp 1543 80
= 7 459
imp 1545 80
all 1546
imp 1547 80
* 480 776
+ 1549 1
= 1550 528
imp 1551 80
imp 1548 1552
imp 1553 80
imp 1554 80
all 1555
imp 1556 80
imp 1544 1557
imp 1558 80
imp 1540 1559
imp 1560 80
imp 1539 340
* 480 693
+ 1563 1
= 1564 464
imp 1565 80
imp 1548 1566
imp 1567 80
imp 1568 80
all 1569
imp 1570 80
imp 1544 1571
imp 1572 80
imp 1562 1573
imp 1574 80
imp 1539 388
* 480 113
+ 1577 1
= 1578 455
imp 1579 80
imp 1548 1580
imp 1581 80
imp 1582 80
all 1583
imp 1584 80
imp 1544 1585
imp 1586 80
imp 1576 1587
imp 1588 80
= 5 339
imp 342 1590
= 371 693
imp 1592 80
all 1593
imp 1594 80
imp 1595 80
imp 370 1596
imp 1597 80
imp 348 1598
imp 1599 80
imp 1591 1600
imp 1601 80
imp 340 793
imp 724 798
imp 795 1604
imp 724 802
imp 795 1606
imp 724 805
imp 795 1608
imp 724 808
imp 795 1610
imp 1611 80
imp 1609 1612
imp 1613 80
imp 1614 80
imp 1607 1615
imp 1616 80
imp 1617 80
imp 1605 1618
imp 1619 80
imp 1620 80
imp 1603 1621
imp 1622 80
imp 1623 80
imp 791 1624
imp 1625 80
imp 1045 1626
imp 1602 1627
imp 787 1628
imp 1589 1629
imp 1575 1630
imp 1561 1631
imp 1538 1632
all 1633
all 1634
all 1635
= 146 689
imp 1637 80
all 1638
imp 1639 80
imp 1640 1150
all 1641
all 1642
+ 1511 1
s 528
* 1645 5
s 1646
= 1644 1647
imp 1648 80
all 1649
imp 1650 80
* 1 1647
+ 1652 464
= 17 1653
imp 1654 80
all 1655
imp 1656 80
imp 1657 80
imp 1651 1658
imp 1659 80
imp 1660 80
imp 1643 1661
imp 1662 80
imp 1663 80
imp 1111 1664
imp 1665 80
imp 1666 80
all 1667
imp 1668 80
imp 1669 80
all 1670
imp 1671 80
= 480 0
imp 1673 1539
= 193 459
imp 1675 80
all 1676
imp 1677 80
= 7 455
imp 1679 80
all 1680
imp 1681 80
* 459 480
+ 1683 1
= 1684 602
imp 1685 80
imp 1682 1686
imp 1687 80
imp 1688 80
all 1689
imp 1690 80
imp 1678 1691
imp 1692 80
imp 1674 1693
imp 1694 80
imp 1673 383
* 459 214
+ 1697 1
= 1698 528
imp 1699 80
imp 1682 1700
imp 1701 80
imp 1702 80
all 1703
imp 1704 80
imp 1678 1705
imp 1706 80
imp 1696 1707
imp 1708 80
imp 1673 388
* 459 113
+ 1711 1
= 1712 464
imp 1713 80
imp 1682 1714
imp 1715 80
imp 1716 80
all 1717
imp 1718 80
imp 1678 1719
imp 1720 80
imp 1710 1721
imp 1722 80
= 17 776
imp 342 1724
= 354 480
imp 1726 80
all 1727
imp 1728 80
imp 1729 80
imp 352 1730
imp 1731 80
imp 348 1732
imp 1733 80
imp 1725 1734
imp 1735 80
imp 1539 845
imp 383 848
imp 1539 80
imp 393 852
imp 1739 1740
imp 393 856
imp 1739 1742
imp 393 859
imp 1739 1744
imp 393 862
imp 1739 1746
imp 1747 80
imp 1745 1748
imp 1749 80
imp 1750 80
imp 1743 1751
imp 1752 80
imp 1753 80
imp 1741 1754
imp 1755 80
imp 1756 80
imp 1738 1757
imp 1758 80
imp 1759 80
imp 1737 1760
imp 1761 80
imp 1045 1762
imp 513 1763
imp 1736 1764
imp 1723 1765
imp 1709 1766
imp 1695 1767
imp 1672 1768
all 1769
all 1770
all 1771
all 1772
= 146 772
imp 1774 80
all 1775
imp 1776 80
imp 1777 1150
all 1778
all 1779
+ 1645 1
s 602
* 1782 5
s 1783
= 1781 1784
imp 1785 80
all 1786
imp 1787 80
* 1 1784
+ 1789 528
= 17 1790
imp 1791 80
all 1792
imp 1793 80
imp 1794 80
imp 1788 1795
imp 1796 80
imp 1797 80
imp 1780 1798
imp 1799 80
imp 1800 80
imp 1111 1801
imp 1802 80
imp 1803 80
all 1804
imp 1805 80
imp 1806 80
all 1807
imp 1808 80
= 459 0
imp 1810 454
= 193 455
imp 1812 80
all 1813
imp 1814 80
= 7 464
imp 1816 80
all 1817
imp 1818 80
* 455 389
+ 1820 1
= 1821 689
imp 1822 80
imp 1819 1823
imp 1824 80
imp 1825 80
all 1826
imp 1827 80
imp 1815 1828
imp 1829 80
imp 1811 1830
imp 1831 80
imp 1810 383
* 455 214
+ 1834 1
= 1835 602
imp 1836 80
imp 1819 1837
imp 1838 80
imp 1839 80
all 1840
imp 1841 80
imp 1815 1842
imp 1843 80
imp 1833 1844
imp 1845 80
imp 1810 388
* 455 113
+ 1848 1
= 1849 528
imp 1850 80
imp 1819 1851
imp 1852 80
imp 1853 80
all 1854
imp 1855 80
imp 1815 1856
imp 1857 80
imp 1847 1858
imp 1859 80
imp 454 900
imp 383 903
imp 393 907
imp 463 1863
imp 393 911
imp 463 1865
imp 393 914
imp 463 1867
imp 406 801
imp 393 1869
imp 463 1870
imp 1871 80
imp 1868 1872
imp 1873 80
imp 1874 80
imp 1866 1875
imp 1876 80
imp 1877 80
imp 1864 1878
imp 1879 80
imp 1880 80
imp 1862 1881
imp 1882 80
imp 1883 80
imp 1861 1884
imp 1885 80
imp 1045 1886
imp 513 1887
imp 526 1888
imp 1860 1889
imp 1846 1890
imp 1832 1891
imp 1809 1892
all 1893
all 1894
all 1895
all 1896
all 1897
= 146 842
imp 1899 80
all 1900
imp 1901 80
imp 1902 1150
all 1903
all 1904
s 689
* 1906 5
s 1907
= 1155 1908
imp 1909 80
all 1910
imp 1911 80
* 1 1908
+ 1913 693
= 17 1914
imp 1915 80
all 1916
imp 1917 80
imp 1918 80
imp 1912 1919
imp 1920 80
imp 1921 80
imp 1905 1922
imp 1923 80
imp 1924 80
imp 1111 1925
imp 1926 80
imp 1927 80
all 1928
imp 1929 80
imp 1930 80
all 1931
imp 1932 80
= 1084 772
imp 1934 80
imp 1054 1935
imp 1936 80
imp 1937 80
all 1938
imp 1939 80
imp 1050 1940
imp 1941 80
imp 1082 1942
imp 1943 80
= 1070 689
imp 1945 80
imp 1054 1946
imp 1947 80
imp 1948 80
all 1949
imp 1950 80
imp 1050 1951
imp 1952 80
imp 1068 1953
imp 1954 80
= 1056 602
imp 1956 80
imp 1054 1957
imp 1958 80
imp 1959 80
all 1960
imp 1961 80
imp 1050 1962
imp 1963 80
imp 1046 1964
imp 1965 80
imp 454 951
* 842 17
= 1 1968
imp 383 1969
imp 393 955
imp 463 1971
imp 393 959
imp 463 1973
imp 406 851
imp 393 1975
imp 463 1976
imp 406 855
imp 393 1978
imp 463 1979
imp 1980 80
imp 1977 1981
imp 1982 80
imp 1983 80
imp 1974 1984
imp 1985 80
imp 1986 80
imp 1972 1987
imp 1988 80
imp 1989 80
imp 1970 1990
imp 1991 80
imp 1992 80
imp 1967 1993
imp 1994 80
imp 1045 1995
imp 513 1996
imp 526 1997
imp 1966 1998
imp 1955 1999
imp 1944 2000
imp 1933 2001
all 2002
all 2003
all 2004
all 2005
all 2006
all 2007
= 1084 842
imp 2009 80
imp 1054 2010
imp 2011 80
imp 2012 80
all 2013
imp 2014 80
imp 1050 2015
imp 2016 80
imp 1082 2017
imp 2018 80
= 1070 772
imp 2020 80
imp 1054 2021
imp 2022 80
imp 2023 80
all 2024
imp 2025 80
imp 1050 2026
imp 2027 80
imp 1068 2028
imp 2029 80
= 1056 689
imp 2031 80
imp 1054 2032
imp 2033 80
imp 2034 80
all 2035
imp 2036 80
imp 1050 2037
imp 2038 80
imp 1046 2039
imp 2040 80
* 948 5
= 1 2042
imp 454 2043
* 897 17
= 1 2045
imp 383 2046
imp 393 992
imp 463 2048
imp 400 953
imp 270 2050
imp 393 2051
imp 463 2052
imp 406 906
imp 393 2054
imp 463 2055
imp 406 910
imp 393 2057
imp 463 2058
imp 2059 80
imp 2056 2060
imp 2061 80
imp 2062 80
imp 2053 2063
imp 2064 80
imp 2065 80
imp 2049 2066
imp 2067 80
imp 2068 80
imp 2047 2069
imp 2070 80
imp 2071 80
imp 2044 2072
imp 2073 80
imp 1045 2074
imp 513 2075
imp 526 2076
imp 2041 2077
imp 2030 2078
imp 2019 2079
imp 1183 2080
all 2081
all 2082
all 2083
all 2084
all 2085
all 2086
all 2087
spec 2088 384 1016
spec 2008 389 2089
spec 1898 214 2090
spec 1773 113 2091
spec 1636 98 2092
spec 1502 17 2093
spec 1395 5 2094
spec 1289 1 2095
mp 1183 2096 1016
mp 1095 2097 1016
mp 1081 2098 1016
mp 1067 2099 1016
mp 526 2100 1016
mp 513 2101 1016
mp 1045 2102 1016
mp 500 1028 2103
intro 2104
intro 2105
intro 2106
intro 2107
intro 2108
intro 2109
intro 2110
gen 2111
gen 2112
gen 2113
gen 2114
gen 2115
gen 2116
gen 2117
gen 2118
intro 2119
intro 2120
gen 2121
gen 2122
gen 2123
gen 2124
gen 2125
gen 2126
gen 2127
intro 2128
mp 428 1016 1016
intro 2130
intro 2131
mp 430 1016 2132
intro 2133
dne 2134
mp 425 1016 1016
intro 2136
intro 2137
mp 427 2135 2138
intro 2139
dne 2140
mp 399 1016 1016
intro 2142
intro 2143
mp 424 2141 2144
intro 2145
dne 2146
mp 393 2147 1016
mp 394 2148 1016
mp 270 2149 1016
mp 318 2150 1016
mp 395 1016 2151
intro 2152
* 384 1
= 2154 693
refl 17
law 2156
subst 294 17 0 1016 2157
* 384 0
= 2159 1
= 1 693
refl 339
law 2162
subst 2161 339 0 1016 2163
mul0 389
law 2165
subst 2160 0 339 2164 2166
subst 2155 0 17 2158 2167
mp 392 1016 1016
intro 2169
intro 2170
mp 427 2135 2171
intro 2172
dne 2173
mp 388 2174 1016
subst 90 390 339 2168 2175
mp 395 1016 2176
intro 2177
mp 394 2153 2178
intro 2179
dne 2180
mp 395 1016 2181
intro 2182
* 339 1
= 2184 693
= 1 17
refl 5
law 2187
subst 2186 5 0 1016 2188
* 339 0
= 2190 1
mul0 384
law 2192
subst 2191 0 339 2164 2193
subst 2185 0 5 2189 2194
mp 387 1016 1016
intro 2196
intro 2197
mp 430 1016 2198
intro 2199
dne 2200
mp 383 2201 1016
subst 90 385 339 2195 2202
mp 395 1016 2203
intro 2204
mp 393 2183 2205
intro 2206
dne 2207
intro 2208
intro 2209
mp 397 1016 2210
mp 422 1016 1016
intro 2212
intro 2213
mp 424 2141 2214
intro 2215
dne 2216
mp 405 1016 1016
intro 2218
intro 2219
mp 421 2217 2220
intro 2221
dne 2222
mp 393 2223 1016
mp 394 2224 1016
mp 270 2225 1016
mp 400 2226 1016
mp 401 1016 2227
intro 2228
= 0 51
= 193 51
imp 2231 80
all 2232
imp 2233 80
= 0 1
imp 2235 80
imp 202 2236
spec 166 0 1016
spec 2237 51 2238
spec 197 0 1016
mp 2234 2239 2240
imp 342 318
= 371 0
imp 2243 80
all 2244
imp 2245 80
imp 2246 80
imp 370 2247
imp 2248 80
imp 348 2249
imp 2250 80
imp 2242 2251
imp 2252 80
imp 342 168
= 1034 0
imp 2255 80
all 2256
imp 2257 80
imp 2258 80
imp 1033 2259
imp 2260 80
imp 348 2261
imp 2262 80
imp 2254 2263
imp 2264 80
imp 2265 168
spec 337 341 1016
spec 2266 5 2267
imp 342 258
= 354 5
imp 2270 80
all 2271
imp 2272 80
imp 2273 80
imp 352 2274
imp 2275 80
imp 348 2276
imp 2277 80
imp 2269 2278
imp 2279 80
subst 2280 98 0 1016 1016
mp 2253 2268 2281
subst 2186 5 0 2282 2188
subst 2235 5 51 1016 2283
mp 2230 2241 2284
intro 2285
dne 2286
mp 401 1016 2287
intro 2288
mp 394 2229 2289
intro 2290
dne 2291
mp 401 1016 2292
intro 2293
= 2184 339
subst 2186 5 51 1016 2188
spec 53 384 1016
subst 2295 51 5 2296 2297
subst 90 385 384 2298 2202
mp 401 1016 2299
intro 2300
mp 393 2294 2301
intro 2302
dne 2303
intro 2304
intro 2305
mp 403 1016 2306
mp 419 1016 1016
intro 2308
intro 2309
mp 421 2217 2310
intro 2311
dne 2312
mp 411 1016 1016
intro 2314
intro 2315
mp 418 2313 2316
intro 2317
dne 2318
mp 393 2319 1016
mp 394 2320 1016
mp 406 2321 1016
mp 318 2322 1016
mp 407 1016 2323
intro 2324
= 2154 384
subst 294 17 51 1016 2157
spec 53 389 1016
subst 2326 51 17 2327 2328
subst 90 390 389 2329 2175
mp 407 1016 2330
intro 2331
mp 394 2325 2332
intro 2333
dne 2334
mp 407 1016 2335
intro 2336
imp 342 270
= 354 0
imp 2339 80
all 2340
imp 2341 80
imp 2342 80
imp 352 2343
imp 2344 80
imp 348 2345
imp 2346 80
imp 2338 2347
imp 2348 80
spec 2266 17 2267
= 98 1
imp 342 2351
= 536 5
imp 2353 80
all 2354
imp 2355 80
imp 2356 80
imp 535 2357
imp 2358 80
imp 348 2359
imp 2360 80
imp 2352 2361
imp 2362 80
subst 2363 113 0 1016 1016
mp 2349 2350 2364
subst 294 17 0 2365 2157
subst 2235 17 51 1016 2366
mp 2230 2241 2367
intro 2368
dne 2369
mp 407 1016 2370
intro 2371
mp 393 2337 2372
intro 2373
dne 2374
intro 2375
intro 2376
mp 409 1016 2377
mp 416 1016 1016
intro 2379
intro 2380
mp 418 2313 2381
intro 2382
dne 2383
mp 393 2384 1016
mp 394 2385 1016
mp 406 2386 1016
mp 400 2387 1016
mp 412 1016 2388
intro 2389
mp 412 1016 2287
intro 2391
mp 394 2390 2392
intro 2393
dne 2394
mp 412 1016 2395
intro 2396
mp 412 1016 2370
intro 2398
mp 393 2397 2399
intro 2400
dne 2401
intro 2402
intro 2403
mp 414 2378 2404
intro 2405
mp 434 2307 2406
intro 2407
mp 437 2211 2408
intro 2409
intro 2410
intro 2411
intro 2412
intro 2413
gen 2414
gen 2415
gen 2416
gen 2417
gen 2418
gen 2419
gen 2420
gen 2421
gen 2422
mp 453 2129 2423
intro 2424
= 0 0
imp 318 2426
+ 67 0
= 2428 0
imp 2429 80
all 2430
imp 2431 80
imp 2432 80
imp 323 2433
imp 2434 80
imp 323 2435
imp 2436 80
imp 2427 2437
imp 2438 80
imp 270 318
= 282 0
imp 2441 80
all 2442
imp 2443 80
imp 2444 80
imp 280 2445
imp 2446 80
imp 276 2447
imp 2448 80
imp 2440 2449
imp 2450 80
imp 270 168
= 300 0
imp 2453 80
all 2454
imp 2455 80
imp 2456 80
imp 299 2457
imp 2458 80
imp 276 2459
imp 2460 80
imp 2452 2461
imp 2462 80
imp 2463 90
imp 2451 2464
imp 388 318
= 193 113
imp 2467 80
all 2468
imp 2469 80
= 146 113
imp 2471 80
all 2472
imp 2473 80
* 113 1
+ 2475 17
= 2476 0
imp 2477 80
all 2478
imp 2479 80
imp 2480 80
imp 2474 2481
imp 2482 80
imp 2470 2483
imp 2484 80
imp 2466 2485
imp 2486 80
imp 388 168
= 7 113
imp 2489 80
all 2490
imp 2491 80
+ 2475 5
= 2493 0
imp 2494 80
all 2495
imp 2496 80
imp 2497 80
imp 2492 2498
imp 2499 80
imp 2470 2500
imp 2501 80
imp 2488 2502
imp 2503 80
imp 2504 90
imp 2487 2505
all 2506
all 2465
all 2508
spec 316 0 1016
spec 2509 5 2510
spec 2507 1 2511
spec 2465 0 2512
mp 335 2513 1016
refl 0
law 2515
intro 2516
mp 2427 1016 2517
mp 323 1016 1016
* 5 0
+ 2520 0
= 2521 0
spec 2430 0 1016
* 17 0
+ 2524 0
= 2525 1
+ 0 0
add0 0
law 2528
+ 1 0
= 2525 2530
mul0 5
law 2532
refl 2521
law 2534
subst 2531 2520 0 2533 2535
subst 2526 2527 0 2529 2536
mp 2522 2523 2537
intro 2538
mp 2432 2519 2539
intro 2540
intro 2541
mp 2436 2518 2542
intro 2543
mp 2439 2514 2544
intro 2545
gen 2546
gen 2547
mp 338 2425 2548
intro 2549
imp 270 80
= 236 113
imp 2552 80
all 2553
imp 2554 80
imp 2555 284
imp 2556 80
= 2476 214
imp 2558 80
all 2559
imp 2560 80
imp 2561 80
imp 2474 2562
imp 2563 80
= 98 17
imp 240 2559
imp 2566 80
imp 2565 80
imp 90 2568
= 213 214
imp 2570 80
all 2571
imp 2572 80
+ 251 98
= 2574 214
imp 2575 80
imp 2573 2576
imp 2577 80
= 606 389
imp 2579 80
all 2580
imp 2581 80
* 214 17
+ 2583 113
= 2584 389
imp 2585 80
imp 2582 2586
imp 2587 80
= 7 389
imp 2589 80
all 2590
imp 2591 80
* 214 5
+ 2593 1
= 2594 389
imp 2595 80
imp 2592 2596
imp 2597 80
= 113 1
imp 2599 80
imp 37 2600
imp 2601 80
imp 2598 2602
imp 2588 2603
s 389
+ 2605 1
= 2606 384
imp 2607 80
all 2608
imp 2609 80
* 389 98
+ 2611 214
= 2612 384
imp 2613 80
imp 2610 2614
imp 2615 80
= 7 384
imp 2617 80
all 2618
imp 2619 80
* 389 5
+ 2621 1
= 2622 384
imp 2623 80
imp 2620 2624
imp 2625 80
= 214 1
imp 2627 80
imp 257 2628
imp 2629 80
imp 2626 2630
imp 2616 2631
all 2632
= 236 339
imp 2634 80
all 2635
imp 2636 80
+ 1055 17
= 2638 339
imp 2639 80
imp 2637 2640
imp 2641 80
+ 385 1
= 2643 339
imp 2644 80
imp 1054 2645
imp 2646 80
= 113 5
imp 2648 259
imp 2649 80
imp 2647 2650
imp 2642 2651
all 2652
all 2653
= 236 693
imp 2655 80
all 2656
imp 2657 80
* 339 98
+ 2659 17
= 2660 693
imp 2661 80
imp 2658 2662
imp 2663 80
* 339 5
+ 2665 1
= 2666 693
imp 2667 80
imp 1228 2668
imp 2669 80
imp 2670 261
imp 2664 2671
all 2672
all 2673
all 2674
= 242 776
imp 2676 80
imp 240 2677
imp 2678 80
= 252 776
imp 2680 80
imp 250 2681
imp 2682 80
imp 2683 261
imp 2679 2684
all 2685
all 2686
all 2687
all 2688
spec 268 214 1016
spec 2689 113 2690
spec 2675 5 2691
spec 2654 98 2692
spec 2633 1 2693
spec 2604 17 2694
mp 2578 2695 1016
mp 2567 2696 1016
mp 2565 1016 1016
intro 2698
intro 2699
mp 2569 2697 2700
intro 2701
dne 2702
intro 2703
mp 240 1016 1016
mp 2558 2705 1016
intro 2706
mp 2567 2704 2707
mp 2565 1016 2708
intro 2709
gen 2710
mp 2560 1016 2711
intro 2712
dne 2713
intro 2714
mp 2561 1016 1016
intro 2716
intro 2717
mp 2563 1016 2718
intro 2719
dne 2720
mp 2561 2715 2721
intro 2722
mp 2474 1016 1016
intro 2724
intro 2725
mp 2563 1016 2726
intro 2727
dne 2728
mp 2474 2723 2729
intro 2730
imp 388 501
imp 2470 2564
imp 2733 80
imp 2732 2734
mp 2733 1016 1016
intro 2736
intro 2737
mp 2735 1016 2738
intro 2739
dne 2740
= 0 98
imp 2742 80
= 2 113
imp 2744 80
all 2745
imp 2746 80
imp 2236 202
imp 88 2748
spec 187 0 1016
spec 2749 98 2750
spec 88 98 1016
mp 2747 2751 2752
subst 168 0 98 1016 2516
mp 388 1016 2754
intro 2755
mp 2743 2753 2756
mp 2470 2741 2757
mp 2564 2731 2758
intro 2759
mp 2555 1016 1016
mp 283 2761 1016
intro 2762
mp 2557 2760 2763
mp 37 1016 2764
intro 2765
gen 2766
mp 285 1016 2767
intro 2768
dne 2769
intro 2770
mp 286 1016 1016
intro 2772
intro 2773
mp 288 1016 2774
intro 2775
dne 2776
mp 286 2771 2777
intro 2778
mp 280 1016 1016
intro 2780
intro 2781
mp 288 1016 2782
intro 2783
dne 2784
mp 280 2779 2785
intro 2786
mp 290 1016 1016
intro 2788
intro 2789
mp 292 1016 2790
intro 2791
dne 2792
= 0 17
imp 2794 80
= 2 98
imp 2796 80
all 2797
imp 2798 80
spec 2749 17 2750
spec 88 17 1016
mp 2799 2800 2801
subst 168 0 17 1016 2516
mp 270 1016 2803
intro 2804
mp 2795 2802 2805
mp 276 2793 2806
mp 289 2787 2807
mp 90 1016 2808
intro 2809
= 1 5
mp 295 1016 1016
intro 2812
intro 2813
mp 310 1016 2814
intro 2815
dne 2816
mp 270 2817 1016
refl 1
law 2819
subst 2811 1 98 2818 2820
mp 272 1016 1016
intro 2822
intro 2823
mp 292 1016 2824
intro 2825
dne 2826
mp 270 2827 1016
subst 258 98 1 2821 2828
mp 90 1016 2829
intro 2830
mp 2551 2810 2831
intro 2832
dne 2833
intro 2834
intro 2835
gen 2836
gen 2837
gen 2838
gen 2839
mp 317 2550 2840
intro 2841
= 214 170
imp 2843 80
all 2844
= 193 214
imp 2846 80
all 2847
imp 2848 80
spec 203 113 1016
= 193 235
imp 2851 80
all 2852
imp 2853 80
= 193 212
imp 2855 80
all 2856
imp 2857 80
= 213 5
imp 2859 80
all 2860
imp 2861 80
imp 2862 202
imp 2858 2863
imp 94 202
imp 323 2865
all 2866
spec 111 51 1016
spec 2867 145 2868
spec 2864 113 2869
imp 88 197
spec 152 0 1016
spec 2871 17 2872
mp 2799 2873 2801
mp 2854 2870 2874
intro 2705
intro 2876
mp 245 1016 2877
intro 2878
dne 2879
mp 240 2875 2880
mp 2849 2850 2881
= 113 17
imp 257 80
imp 2883 2884
imp 2885 80
= 213 6
imp 2887 80
all 2888
imp 2889 80
* 170 113
+ 2891 98
= 2892 389
imp 2893 80
imp 2890 2894
imp 2895 80
* 170 17
+ 2897 5
= 2898 389
imp 2899 80
imp 150 2900
imp 2901 80
= 99 214
imp 2903 80
all 2904
imp 2905 80
+ 214 1
= 2907 98
imp 2908 80
all 2909
imp 2910 80
+ 389 1
= 2912 5
imp 2913 80
all 2914
imp 2915 80
= 8 389
imp 2917 80
all 2918
imp 2919 80
imp 2920 2627
imp 2916 2921
spec 191 113 1016
spec 2922 17 2923
= 236 145
imp 2925 80
all 2926
imp 2927 80
* 6 98
+ 2929 17
= 2930 384
+ 55 113
= 2932 384
= 8 113
imp 2934 80
all 2935
imp 2936 80
imp 2933 2937
imp 2931 2938
imp 2928 2939
= 213 235
imp 2941 80
all 2942
imp 2943 80
* 145 5
+ 2945 98
= 2946 339
* 145 1
+ 2948 214
= 2949 339
imp 2950 181
imp 2947 2951
imp 2944 2952
all 2953
= 606 212
imp 2955 80
all 2956
imp 2957 80
* 235 5
+ 2959 113
= 2960 693
* 235 1
+ 2962 17
= 2963 693
imp 2964 181
imp 2961 2965
imp 2958 2966
all 2967
all 2968
= 221 776
= 224 776
imp 2971 181
imp 2970 2972
imp 219 2973
all 2974
all 2975
all 2976
= 221 480
= 224 480
imp 2979 181
imp 2978 2980
imp 219 2981
all 2982
all 2983
all 2984
all 2985
spec 233 389 1016
spec 2986 1 2987
spec 2977 5 2988
spec 2969 98 2989
spec 2954 17 2990
spec 2940 113 2991
mp 150 2992 1016
mp 2899 2993 1016
mp 2893 2994 1016
mp 2911 2924 2995
= 606 145
imp 2997 80
all 2998
imp 2999 80
* 6 214
+ 3001 113
= 3002 384
+ 55 17
= 3004 384
imp 3005 2920
imp 3003 3006
imp 3000 3007
= 2606 235
imp 3009 80
all 3010
imp 3011 80
+ 2945 214
= 3013 339
+ 2948 98
= 3015 339
imp 3016 181
imp 3014 3017
imp 3012 3018
all 3019
s 384
+ 3021 1
= 3022 212
imp 3023 80
all 3024
imp 3025 80
+ 2959 389
= 3027 693
imp 3028 2965
imp 3026 3029
all 3030
all 3031
spec 2977 98 2988
spec 3032 5 3033
spec 3020 113 3034
spec 3008 17 3035
mp 2890 3036 1016
mp 2893 3037 1016
mp 2899 3038 1016
mp 2906 2996 3039
mp 2883 1016 3040
+ 2891 5
= 2892 3042
+ 1 113
= 3044 42
imp 3045 2883
+ 1 214
= 3047 13
= 214 5
imp 3048 3049
all 3050
spec 46 98 1016
spec 3051 5 3052
spec 3046 2891 3053
= 3002 1
= 384 1
= 2930 3004
refl 113
law 3058
subst 412 113 17 3040 3059
refl 2898
law 3061
subst 3057 17 113 3060 3062
= 1 2930
subst 3064 2898 389 1016 3062
subst 3056 2898 3042 3063 3065
subst 3055 389 3042 3066 1016
mp 3043 3054 3067
mp 257 3041 3068
intro 3069
intro 3070
mp 2899 1016 1016
intro 3072
intro 3073
mp 2901 1016 3074
intro 3075
dne 3076
mp 2899 3071 3077
intro 3078
mp 150 1016 1016
intro 3080
intro 3081
mp 2901 1016 3082
intro 3083
dne 3084
mp 150 3079 3085
intro 3086
= 236 5
imp 3088 80
all 3089
imp 3090 80
* 1 98
+ 3092 17
= 3093 384
imp 3094 80
imp 3091 3095
imp 3096 80
subst 3097 214 170 1016 1016
mp 2902 3087 3098
intro 3099
mp 2893 1016 1016
intro 3101
intro 3102
mp 2895 1016 3103
intro 3104
dne 3105
mp 2893 3100 3106
intro 3107
mp 2890 1016 1016
intro 3109
intro 3110
mp 2895 1016 3111
intro 3112
dne 3113
mp 2890 3108 3114
intro 3115
= 606 5
imp 3117 80
all 3118
imp 3119 80
* 1 214
+ 3121 113
= 3122 384
imp 3123 80
imp 3120 3124
imp 3125 80
subst 3126 214 170 1016 1016
mp 2896 3116 3127
mp 2886 1016 3128
intro 3129
gen 3130
mp 2845 2882 3131
intro 3132
dne 3133
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
gen 3139
gen 3140
gen 3141
mp 269 2842 3142
intro 3143
* 215 17
+ 3145 113
s 3146
+ 3147 1
= 3148 3146
imp 3149 80
all 3150
imp 3151 80
spec 158 221 1016
* 215 5
+ 3154 98
+ 3155 1
= 3156 3146
imp 3157 80
all 3158
imp 3159 80
= 3148 3155
imp 3161 80
all 3162
imp 3163 80
* 2605 98
+ 3165 214
s 3166
+ 3167 1
* 2605 17
+ 3169 113
= 3168 3170
imp 3171 80
all 3172
imp 3173 80
+ 3170 1
= 3175 5
imp 3176 80
all 3177
imp 3178 80
= 3168 5
imp 3180 80
all 3181
imp 3182 80
imp 3179 3183
imp 3174 3184
* 3021 113
+ 3186 389
s 3187
+ 3188 1
= 3189 17
imp 3190 80
all 3191
imp 3192 80
= 3189 5
imp 3194 80
all 3195
imp 3196 80
imp 94 3197
imp 3193 3198
all 3199
s 221
spec 111 3201 1016
spec 3200 224 3202
spec 3185 221 3203
+ 3145 215
+ 3205 1
= 3206 3155
imp 3207 80
all 3208
imp 3209 80
= 3148 3205
imp 3211 80
all 3212
imp 3213 80
+ 3165 2605
= 3168 3215
imp 3216 80
all 3217
imp 3218 80
+ 3215 1
= 3220 5
imp 3221 80
all 3222
imp 3223 80
imp 3224 3183
imp 3219 3225
+ 220 212
spec 3200 3227 3202
spec 3226 224 3228
+ 3145 212
+ 3230 1
= 3231 3205
imp 3232 80
all 3233
imp 3234 80
= 3148 3230
imp 3236 80
all 3237
imp 3238 80
+ 3165 215
= 3168 3240
imp 3241 80
all 3242
imp 3243 80
+ 3240 1
= 3245 5
imp 3246 80
all 3247
imp 3248 80
imp 3249 3183
imp 3244 3250
+ 220 235
spec 3200 3252 3202
spec 3251 3227 3253
= 3201 3252
= 3147 1
imp 3256 3183
spec 96 3201 1016
spec 3257 3252 3258
= 1 3230
addS 220 98
law 3261
refl 3252
law 3263
subst 3260 3252 3201 3262 3264
mp 3255 3259 3265
mp 3239 3254 3266
+ 3145 1
= 3268 3145
imp 3269 80
all 3270
imp 3271 80
+ 3165 1
= 3273 3165
imp 3274 80
all 3275
imp 3276 80
+ 3165 5
= 3245 3278
imp 3279 80
all 3280
imp 3281 80
imp 3120 3282
imp 3277 3283
+ 3186 1
= 3285 3186
imp 3286 80
all 3287
imp 3288 80
+ 3186 17
+ 3290 1
+ 3186 5
= 3291 3292
imp 3293 80
all 3294
imp 3295 80
imp 94 3296
imp 3289 3297
all 3298
s 339
* 3300 214
+ 3301 1
= 3302 98
imp 3303 80
all 3304
imp 3305 80
+ 3301 17
+ 3307 1
= 3308 121
imp 3309 80
all 3310
imp 3311 80
imp 94 3312
imp 3306 3313
all 3314
all 3315
spec 130 220 1016
spec 3316 220 3317
spec 3299 235 3318
spec 3284 212 3319
spec 83 220 1016
mp 3272 3320 3321
mp 219 3322 1016
mp 3235 3267 3323
mp 3214 3229 3324
+ 3154 1
= 3326 3155
imp 3327 80
all 3328
imp 3329 80
= 3206 3154
imp 3331 80
all 3332
imp 3333 80
= 3220 3169
imp 3335 80
all 3336
imp 3337 80
+ 3169 1
= 3339 5
imp 3340 80
all 3341
imp 3342 80
imp 3343 3224
imp 3338 3344
+ 3186 3021
+ 3346 1
= 3347 17
imp 3348 80
all 3349
imp 3350 80
= 3347 5
imp 3352 80
all 3353
imp 3354 80
imp 94 3355
imp 3351 3356
all 3357
spec 111 3227 1016
spec 3358 223 3359
spec 3345 224 3360
* 215 145
+ 3362 1
= 3363 3154
imp 3364 80
all 3365
imp 3366 80
= 3206 3362
imp 3368 80
all 3369
imp 3370 80
* 2605 235
= 3220 3372
imp 3373 80
all 3374
imp 3375 80
+ 3372 1
= 3377 5
imp 3378 80
all 3379
imp 3380 80
imp 3381 3224
imp 3376 3382
* 212 6
spec 3358 3384 3359
spec 3383 223 3385
= 3227 3384
= 3205 1
imp 3388 3224
spec 96 3227 1016
spec 3389 3384 3390
= 1 3362
mulS 212 5
law 3393
refl 3384
law 3395
subst 3392 3384 3227 3394 3396
mp 3387 3391 3397
mp 3371 3386 3398
= 606 215
imp 3400 80
all 3401
imp 3402 80
= 2606 2605
imp 3404 80
all 3405
imp 3406 80
* 2605 5
= 3377 3408
imp 3409 80
all 3410
imp 3411 80
imp 3091 3412
imp 3407 3413
= 3022 3021
imp 3415 80
all 3416
imp 3417 80
* 3021 17
+ 3419 1
* 3021 5
= 3420 3421
imp 3422 80
all 3423
imp 3424 80
imp 94 3425
imp 3418 3426
all 3427
+ 3300 1
= 3429 98
imp 3430 80
all 3431
imp 3432 80
* 3300 17
+ 3434 1
= 3435 134
imp 3436 80
all 3437
imp 3438 80
imp 94 3439
imp 3433 3440
all 3441
all 3442
spec 143 212 1016
spec 3443 212 3444
spec 3428 6 3445
spec 3414 1 3446
spec 83 212 1016
mp 3403 3447 3448
mp 163 3449 1016
mp 3367 3399 3450
mp 3334 3361 3451
= 224 224
spec 3328 17 1016
refl 224
law 3455
mp 3453 3454 3456
intro 3457
mp 3330 3452 3458
mp 3210 3325 3459
mp 3164 3204 3460
= 224 221
= 3155 1
imp 3463 3179
spec 96 224 1016
spec 3464 221 3465
= 1 3146
refl 221
law 3468
subst 3467 221 214 1016 3469
subst 3463 214 221 3470 1016
mp 3462 3466 3471
mp 3160 3461 3472
mp 3152 3153 3473
intro 3474
imp 181 80
spec 210 1 1016
spec 209 5 3477
mp 3476 3478 1016
mp 163 3475 3479
intro 3480
dne 3481
intro 3482
intro 3483
intro 3484
gen 3485
gen 3486
gen 3487
gen 3488
gen 3489
gen 3490
mp 234 3144 3491
intro 3492
imp 2811 80
spec 187 1 1016
spec 186 5 3495
imp 107 80
= 8 98
imp 3498 80
all 3499
imp 3500 80
imp 3497 3501
spec 183 5 1016
spec 3502 1 3503
mp 177 3504 1016
mp 181 3496 3505
imp 258 107
spec 96 5 1016
spec 3507 1 3508
subst 2811 1 5 1016 2820
mp 90 3509 3510
mp 94 1016 3511
intro 3512
mp 3494 3506 3513
intro 3514
gen 3515
gen 3516
mp 211 3493 3517
intro 3518
spec 175 1 1016
spec 2237 1 2238
mp 202 3521 1016
subst 2811 1 0 1016 2820
mp 2235 3522 3523
intro 3524
mp 169 3520 3525
intro 3526
gen 3527
mp 204 3519 3528
intro 3529
spec 2871 1 2872
spec 88 1 1016
mp 88 3531 3532
gen 3533
mp 198 3530 3534
intro 3535
= 146 17
imp 3537 80
all 3538
imp 3539 80
spec 158 5 1016
= 236 17
imp 3542 80
all 3543
imp 3544 80
imp 94 3091
imp 3545 3546
= 213 17
imp 3548 80
all 3549
imp 3550 80
imp 94 2862
imp 3551 3552
all 3553
spec 111 6 1016
spec 3554 1 3555
spec 3547 5 3556
imp 259 3091
imp 107 3558
spec 187 5 1016
spec 3559 1 3560
mp 94 3561 1016
mp 164 3562 1016
mp 163 3557 3563
mp 181 3564 1016
mp 3540 3541 3565
intro 3566
dne 3567
intro 3568
intro 3569
gen 3570
gen 3571
mp 192 3536 3572
intro 3573
mp 169 3520 1016
= 213 98
imp 3576 80
all 3577
imp 3578 80
spec 3577 1 1016
+ 212 5
= 3581 1
= 1 119
refl 121
law 3584
subst 3583 121 17 1016 3585
subst 294 17 121 3586 2157
= 3581 114
subst 2186 5 170 1016 2188
+ 1 98
+ 51 3590
+ 98 170
+ 113 6
= 1 3593
= 3593 1
+ 98 193
+ 51 5
+ 113 3597
= 3598 1
+ 51 99
+ 113 5
+ 51 3601
= 3602 193
= 114 3044
spec 15 98 1016
spec 3604 1 3605
refl 3600
law 3607
subst 3603 99 3590 3606 3608
+ 113 193
+ 51 114
= 3610 3611
+ 214 8
+ 5 2907
= 3613 3614
all 3615
spec 34 98 1016
spec 3616 51 3617
spec 3612 1 3618
subst 3599 3600 3591 3609 3619
= 3593 114
= 6 1
+ 1 51
spec 15 1 1016
spec 14 51 3624
+ 5 51
= 1 3626
= 3626 1
s 2530
+ 5 0
s 3630
= 3631 170
add0 1
law 3633
refl 3629
law 3635
subst 3632 2530 1 3634 3636
addS 1 0
law 3638
subst 3628 3629 170 3637 3639
refl 3623
law 3641
subst 3627 3623 170 3640 3642
subst 3622 3623 193 3625 3643
refl 3592
law 3645
subst 3621 170 193 3644 3646
subst 3595 3596 3591 3620 3647
subst 3594 3592 3591 3648 3646
+ 51 98
+ 3650 1
+ 51 113
+ 3652 5
= 3653 1
+ 3652 1
= 3655 3611
+ 3597 1
+ 51 8
= 3657 3658
all 3659
spec 23 51 1016
spec 3660 98 3661
spec 3656 1 3662
subst 3654 3600 3591 3609 3663
= 3581 13
= 212 1
+ 98 51
spec 3604 51 3605
+ 113 51
= 1 3669
= 3669 1
+ 98 0
s 3672
+ 113 0
s 3674
= 3675 170
add0 98
law 3677
refl 3673
law 3679
subst 3676 3672 98 3678 3680
addS 98 0
law 3682
subst 3671 3673 235 3681 3683
refl 3667
law 3685
subst 3670 3667 235 3684 3686
subst 3666 3667 3650 3668 3687
refl 236
law 3689
subst 3665 235 3650 3688 3690
subst 3582 3651 3591 3664 3691
subst 3582 3591 3592 3649 3692
subst 3588 170 5 3589 3693
subst 3582 121 17 3587 3694
mp 3542 3580 3695
intro 3696
mp 3579 1016 3697
intro 3698
gen 3699
mp 173 3575 3700
intro 3701
dne 3702
mp 3545 1016 3703
intro 3704
= 98 99
= 1 3672
+ 17 0
add0 17
law 3709
refl 3708
law 3711
subst 3707 3708 17 3710 3712
subst 3706 0 1 3523 3713
subst 2351 25 5 1016 3714
mp 37 1016 3715
intro 3716
dne 3717
mp 3545 1016 3718
intro 3719
mp 169 3705 3720
intro 3721
dne 3722
mp 3545 1016 3723
intro 3724
gen 3725
mp 93 1016 3726
intro 3727
dne 3728
intro 3729
intro 3730
gen 3731
gen 3732
mp 188 3574 3733
intro 3734
imp 163 80
= 8 145
imp 3737 80
all 3738
imp 3739 80
imp 3736 3740
all 3741
imp 183 3742
all 3743
imp 88 80
= 8 0
imp 3746 80
all 3747
imp 3748 80
imp 3745 3749
all 3750
ind 183
mp 88 1016 3532
intro 3753
dne 3754
intro 3755
gen 3756
mp 3751 3752 3757
= 25 235
imp 3759 80
all 3760
imp 3761 80
= 8 212
imp 3763 80
all 3764
imp 3765 80
spec 152 1 1016
spec 151 17 3767
= 114 5
imp 3769 80
all 3770
imp 3771 80
imp 3772 80
imp 3773 2937
spec 3774 1 1016
imp 3772 2890
spec 152 17 1016
spec 3776 1 3777
mp 107 3778 1016
subst 2862 170 5 3589 3779
mp 3545 1016 3780
intro 3781
mp 3497 3775 3782
mp 3501 3768 3783
subst 3766 170 5 3589 3784
mp 3762 1016 3785
intro 3786
gen 3787
mp 173 3575 3788
intro 3789
dne 3790
mp 3740 1016 3791
intro 3792
= 8 235
imp 3794 80
all 3795
imp 3796 80
spec 88 6 1016
subst 3797 0 1 3523 3798
mp 3740 1016 3799
intro 3800
mp 169 3793 3801
intro 3802
dne 3803
intro 3804
gen 3805
intro 3806
gen 3807
mp 3744 3758 3808
mp 184 3735 3809
intro 3810
= 170 0
imp 3812 80
= 6 170
imp 3814 80
all 3815
imp 3816 80
imp 3813 3817
imp 175 3818
all 3819
imp 2426 80
= 0 170
imp 3822 80
all 3823
imp 3824 80
imp 3821 3825
ind 175
mp 2426 1016 2516
intro 3828
dne 3829
intro 3830
mp 3826 3827 3831
= 170 170
spec 3815 1 1016
refl 170
law 3835
mp 3833 3834 3836
intro 3837
intro 3838
intro 3839
gen 3840
mp 3820 3832 3841
mp 176 3811 3842
intro 3843
mp 163 3557 1016
spec 96 1 1016
spec 95 5 3846
subst 2186 5 1 1016 2188
mp 2811 3847 3848
mp 181 3845 3849
mp 3540 3541 3850
intro 3851
intro 3852
gen 3853
gen 3854
mp 167 3844 3855
intro 3856
nz 1
law 3858
+ 5 170
= 3860 3630
+ 1 6
= 3862 2530
= 6 0
imp 3863 3864
+ 1 145
= 3866 13
= 145 5
imp 3867 3868
all 3869
spec 46 170 1016
spec 3870 0 3871
spec 3865 5 3872
+ 17 6
= 3874 1
+ 145 5
= 3876 1
= 1 3708
add0 5
law 3879
refl 3630
law 3881
subst 3878 3630 5 3880 3882
subst 3877 5 3630 3883 1016
+ 51 13
= 1 3876
+ 51 17
+ 3887 5
= 3888 1
+ 51 18
= 3890 193
= 25 42
spec 15 5 1016
spec 3892 1 3893
refl 3658
law 3895
subst 3891 8 13 3894 3896
+ 3887 1
+ 51 25
= 3898 3899
spec 3660 5 3661
spec 3900 1 3901
subst 3889 3658 3885 3897 3902
= 3876 13
= 145 1
spec 3892 51 3893
+ 17 51
= 1 3907
= 3907 1
s 3708
= 3910 170
refl 3631
law 3912
subst 3911 3630 5 3880 3913
addS 5 0
law 3915
subst 3909 3631 6 3914 3916
refl 3626
law 3918
subst 3908 3626 6 3917 3919
subst 3905 3626 3597 3906 3920
refl 7
law 3922
subst 3904 6 3597 3921 3923
subst 3877 3657 3885 3903 3924
subst 3886 7 3885 3925 3923
+ 5 193
+ 17 3597
= 3928 1
+ 17 193
= 3930 3899
+ 98 8
+ 5 99
= 3932 3933
all 3934
spec 34 5 1016
spec 3935 51 3936
spec 3931 1 3937
subst 3929 3658 3885 3897 3938
= 3874 25
refl 3860
law 3941
subst 3940 170 193 3644 3942
subst 3875 3927 3885 3939 3943
subst 3875 3885 7 3926 3944
subst 3875 7 3630 3884 3945
mp 3861 3873 3946
mp 3812 3859 3947
mp 80 1016 3948
intro 3949
gen 3950
mp 156 1016 3951
intro 3952
dne 3953
intro 3954
gen 3955
mp 159 3857 3956
intro 3957
spec 2926 1 1016
+ 235 5
= 3960 170
= 1 121
refl 25
law 3963
subst 3962 25 5 1016 3964
subst 2186 5 25 3965 2188
= 3960 1
+ 51 42
s 25
s 121
= 1 3970
= 3970 1
+ 42 51
+ 5 98
+ 3974 51
= 3975 1
+ 1 3887
= 3927 3658
spec 34 1 1016
spec 33 51 3979
spec 3978 17 3980
+ 1 3907
+ 5 3667
= 3983 8
= 99 3590
spec 15 17 1016
spec 3985 51 3986
refl 3982
law 3988
subst 3984 3907 3887 3987 3989
+ 3974 1
= 3991 3933
spec 23 1 1016
spec 22 17 3993
spec 3992 51 3994
subst 3976 3982 3977 3990 3995
subst 3976 3977 3968 3981 3996
s 42
= 1 3975
+ 42 0
s 4000
+ 3974 0
s 4002
= 4003 170
add0 42
law 4005
refl 4001
law 4007
subst 4004 4000 42 4006 4008
addS 42 0
law 4010
subst 3976 4001 3998 4009 4011
refl 3973
law 4013
subst 3999 3973 3998 4012 4014
= 3970 170
spec 3985 1 3986
refl 3969
law 4018
subst 4016 25 42 4017 4019
subst 3972 3998 3973 4015 4020
subst 3972 3973 3968 3997 4021
subst 3971 3969 3968 4022 4019
+ 3650 5
= 4024 1
+ 51 121
= 4026 193
refl 3899
law 4028
subst 4027 25 42 4017 4029
= 3651 3600
spec 3660 17 3661
spec 4031 1 4032
subst 4025 3899 3968 4030 4033
= 3960 13
= 235 1
= 1 3667
= 3667 1
= 3673 170
refl 3910
law 4040
subst 4039 3708 17 3710 4041
addS 17 0
law 4043
subst 4038 3910 145 4042 4044
refl 3907
law 4046
subst 4037 3907 145 4045 4047
subst 4036 3907 3887 3987 4048
refl 146
law 4050
subst 4035 145 3887 4049 4051
subst 3967 3898 3968 4034 4052
subst 3967 3968 3969 4023 4053
subst 3961 25 5 3966 4054
mp 147 3959 4055
intro 4056
mp 2928 1016 4057
intro 4058
gen 4059
mp 93 1016 4060
intro 4061
dne 4062
intro 4063
gen 4064
gen 4065
mp 153 3958 4066
intro 4067
* 214 98
+ 4069 1
= 4070 132
imp 4071 80
all 4072
imp 4073 80
* 389 113
+ 4075 1
= 4076 4069
imp 4077 80
all 4078
imp 4079 80
* 5 98
+ 4081 2475
+ 4069 4082
= 4083 132
spec 4078 4082 1016
* 17 113
+ 4086 61
+ 4075 4087
= 4088 3092
+ 214 5
+ 389 17
= 1 4091
refl 4090
law 4093
subst 4092 4090 113 1016 4094
subst 412 113 4090 4095 3059
* 4091 5
+ 4086 4097
+ 4075 4098
* 4091 1
= 4099 4100
= 1 3601
refl 99
law 4103
subst 4102 99 17 1016 4104
subst 294 17 99 4105 2157
= 4099 1
* 98 214
+ 4081 4108
+ 3121 4109
+ 61 4110
* 4090 99
* 4091 3601
= 1 4113
= 4113 1
+ 5 214
* 4116 3590
+ 17 389
+ 5 113
* 4118 4119
= 4120 1
+ 61 4081
+ 3121 4108
+ 4122 4123
* 5 17
+ 4125 4086
* 5 389
* 113 389
+ 4127 4128
+ 4126 4129
= 4130 1
+ 4081 4123
+ 61 4132
+ 4086 4129
+ 4125 4134
+ 4125 1
= 4135 4136
+ 4127 1
+ 4086 4138
+ 4086 1
+ 4127 4140
= 4139 4141
+ 4108 8
+ 4108 1
+ 5 4144
= 4143 4145
all 4146
spec 34 4081 1016
spec 4147 3121 4148
spec 4142 4108 4149
refl 4133
law 4151
subst 4137 4132 4110 4150 4152
+ 4126 1
+ 4125 4140
= 4154 4155
* 17 98
+ 4157 5
+ 4158 1
+ 4157 8
= 4159 4160
all 4161
spec 23 61 1016
spec 4162 4081 4163
spec 4156 4123 4164
subst 4131 4133 4111 4153 4165
* 5 3590
* 214 3590
+ 4167 4168
* 17 4119
* 389 4119
+ 4170 4171
= 4172 1
+ 4122 4168
+ 4126 4171
= 4175 4154
= 4171 1
* 214 1
+ 4178 4069
+ 2621 4075
= 4180 1
+ 3121 4069
+ 4127 4075
= 4183 4138
* 389 1
* 1 389
= 4185 4186
spec 63 214 1016
spec 4187 98 4188
refl 4182
law 4190
subst 4184 4069 4108 4189 4191
+ 1 4075
= 4180 4193
spec 4187 1 4188
refl 4179
law 4196
subst 4194 4178 3121 4195 4197
subst 4181 4182 4123 4192 4198
* 389 8
+ 2621 4185
= 4200 4201
* 384 8
+ 385 2154
= 4203 4204
all 4205
spec 71 214 1016
spec 4206 1 4207
spec 4202 98 4208
subst 4177 4179 4123 4199 4209
refl 4174
law 4211
subst 4176 4168 4123 4210 4212
+ 1 4171
= 4172 4214
= 4170 1
+ 56 4081
+ 66 4086
+ 1 4086
= 4218 4219
* 1 17
= 67 4221
spec 63 5 1016
spec 4222 1 4223
refl 4217
law 4225
subst 4220 56 61 4224 4226
* 98 8
+ 134 281
= 4228 4229
all 4230
spec 71 5 1016
spec 4231 1 4232
spec 69 98 4233
subst 4216 4217 4122 4227 4234
refl 4169
law 4236
subst 4215 4167 4122 4235 4237
subst 4173 4174 4124 4213 4238
* 4118 1
+ 67 4185
= 4240 4241
* 121 1
+ 281 56
= 4243 4244
all 4245
spec 77 5 1016
spec 4246 214 4247
spec 4242 3590 4248
subst 4121 4169 4124 4239 4249
subst 4121 4124 4111 4166 4250
* 4116 99
* 4118 3601
= 4253 4240
refl 4252
law 4255
subst 4254 99 3590 3606 4256
* 1 3601
= 4113 4258
+ 1 389
= 2912 4260
spec 15 214 1016
spec 4261 5 4262
refl 4112
law 4264
subst 4259 4090 4116 4263 4265
subst 4115 4252 4117 4257 4266
subst 4115 4117 4111 4251 4267
subst 4114 4112 4111 4268 4265
+ 3121 4081
+ 61 4270
+ 4108 4271
+ 4127 4086
+ 4125 4273
+ 4128 4274
= 4275 1
+ 4108 4270
+ 61 4277
+ 4128 4273
+ 4125 4279
= 4280 4136
= 4279 1
+ 4108 4081
+ 3121 4283
+ 4128 4086
+ 4127 4285
= 4286 4138
+ 4128 1
+ 1 4128
= 4288 4289
spec 15 4108 1016
spec 4290 4081 4291
refl 4284
law 4293
subst 4287 4283 4109 4292 4294
+ 4128 4138
+ 4127 4288
= 4296 4297
* 214 384
+ 4299 8
+ 4299 1
+ 5 4301
= 4300 4302
all 4303
spec 34 4108 1016
spec 4304 3121 4305
spec 4298 4081 4306
subst 4282 4284 4110 4295 4307
refl 4278
law 4309
subst 4281 4277 4110 4308 4310
+ 4128 4136
+ 4125 4288
= 4312 4313
spec 4304 61 4305
spec 4314 4270 4315
subst 4276 4278 4111 4311 4316
* 4090 1
+ 4081 4318
+ 4108 4319
+ 4128 4098
= 4321 4288
= 4098 1
+ 61 3121
+ 4081 4324
+ 4125 4127
+ 4086 4326
= 4327 1
+ 4081 3121
+ 61 4329
+ 4086 4127
+ 4125 4331
= 4332 4136
= 4140 4219
spec 15 4081 1016
spec 4334 3121 4335
refl 4330
law 4337
subst 4333 4329 4270 4336 4338
+ 4086 4136
= 4340 4155
spec 4147 61 4148
spec 4341 3121 4342
subst 4328 4330 4271 4339 4343
= 4098 4140
= 4097 1
* 4116 1
* 4118 5
= 4348 1
+ 56 4178
+ 66 2621
= 4351 1
+ 61 4178
+ 4125 2621
= 4354 4136
refl 4353
law 4356
subst 4355 4178 3121 4195 4357
+ 1 2621
= 4351 4359
refl 4350
law 4361
subst 4360 56 61 4224 4362
subst 4352 4353 4324 4358 4363
spec 4242 1 4248
subst 4349 4350 4324 4364 4365
= 4097 61
refl 4318
law 4368
subst 4367 4090 4116 4263 4369
subst 4346 4347 4324 4366 4370
refl 4319
law 4372
subst 4345 4318 4324 4371 4373
subst 4323 4325 4271 4344 4374
refl 4320
law 4376
subst 4322 4319 4271 4375 4377
+ 1 4098
= 4099 4379
+ 4069 4319
refl 4381
law 4382
subst 4380 4069 4108 4189 4383
subst 4107 4320 4272 4378 4384
subst 4107 4272 4111 4317 4385
subst 4107 4111 4112 4269 4386
subst 4101 99 17 4106 4387
subst 4089 4090 113 4096 4388
mp 4084 4085 4389
intro 4390
mp 4080 1016 4391
intro 4392
gen 4393
mp 102 1016 4394
intro 4395
dne 4396
mp 4074 1016 4397
intro 4398
gen 4399
mp 117 1016 4400
intro 4401
dne 4402
intro 4403
intro 4404
gen 4405
gen 4406
gen 4407
gen 4408
mp 144 4068 4409
intro 4410
+ 214 98
+ 4412 1
= 4413 119
imp 4414 80
all 4415
imp 4416 80
+ 389 113
+ 4418 1
= 4419 4412
imp 4420 80
all 4421
imp 4422 80
+ 4412 8
= 4424 119
spec 4421 8 1016
+ 4418 18
= 4427 3590
+ 4091 1
= 4427 4429
= 4427 1
+ 98 214
+ 5 4432
+ 1 4433
+ 4090 99
+ 4091 3601
= 1 4436
= 4436 1
+ 4116 3590
+ 4118 4119
= 4440 1
+ 1 4432
+ 5 4442
spec 3935 1 3936
spec 32 4432 4444
+ 214 3590
+ 5 4446
+ 389 4119
+ 17 4448
= 4449 25
= 4448 1
+ 1 4412
+ 5 4418
= 4453 8
spec 4261 98 4262
refl 4452
law 4456
subst 4454 4412 4432 4455 4457
+ 389 8
+ 5 2912
= 4459 4460
+ 384 8
+ 384 1
+ 5 4463
= 4462 4464
all 4465
spec 34 214 1016
spec 4466 1 4467
spec 4461 98 4468
subst 4451 4452 4442 4458 4469
refl 4447
law 4471
subst 4450 4446 4442 4470 4472
+ 4118 1
+ 17 2912
= 4474 4475
+ 121 1
= 4477 3932
all 4478
spec 23 5 1016
spec 4479 214 4480
spec 4476 3590 4481
subst 4441 4447 4443 4473 4482
subst 4441 4443 4434 4445 4483
+ 4116 99
+ 4118 3601
= 4486 4474
refl 4485
law 4488
subst 4487 99 3590 3606 4489
+ 1 3601
= 4436 4491
refl 4435
law 4493
subst 4492 4090 4116 4263 4494
subst 4438 4485 4439 4490 4495
subst 4438 4439 4434 4484 4496
subst 4437 4435 4434 4497 4494
+ 4432 13
+ 113 389
+ 5 17
+ 4500 4501
= 4502 1
+ 1 4116
+ 98 4504
+ 5 4118
+ 113 4506
= 4507 1
+ 98 4116
+ 1 4509
+ 113 4118
+ 5 4511
= 4512 8
+ 113 25
+ 17 114
= 4514 4515
spec 3616 5 3617
spec 4516 214 4517
refl 4510
law 4519
subst 4513 4509 4433 4518 4520
+ 113 8
+ 5 114
= 4522 4523
spec 3616 1 3617
spec 4524 4116 4525
subst 4508 4510 4434 4521 4526
+ 214 13
+ 98 4528
+ 389 4501
+ 113 4530
= 4531 114
= 4530 1
+ 1 4090
+ 5 4091
= 4535 8
refl 4534
law 4537
subst 4536 4090 4116 4263 4538
spec 4461 5 4468
subst 4533 4534 4504 4539 4540
refl 4529
law 4542
subst 4532 4528 4504 4541 4543
+ 4500 1
+ 113 2912
= 4545 4546
+ 4090 1
= 4548 3613
all 4549
spec 23 98 1016
spec 4550 214 4551
spec 4547 13 4552
subst 4503 4529 4505 4544 4553
subst 4503 4505 4434 4527 4554
+ 4432 8
+ 4500 18
= 4557 4545
refl 4556
law 4559
subst 4558 8 13 3894 4560
+ 1 18
= 4427 4562
refl 4424
law 4564
subst 4563 4412 4432 4455 4565
subst 4431 4556 4499 4561 4566
subst 4431 4499 4434 4555 4567
subst 4431 4434 4435 4498 4568
subst 4430 99 17 4106 4569
subst 4428 4090 113 4096 4570
mp 4425 4426 4571
intro 4572
mp 4423 1016 4573
intro 4574
gen 4575
mp 102 1016 4576
intro 4577
dne 4578
mp 4417 1016 4579
intro 4580
gen 4581
mp 117 1016 4582
intro 4583
dne 4584
intro 4585
intro 4586
gen 4587
gen 4588
gen 4589
gen 4590
mp 131 4411 4591
intro 4592
= 114 17
imp 4594 80
all 4595
imp 4596 80
= 4522 17
spec 2909 8 1016
+ 214 18
= 4600 1
= 4600 13
+ 214 17
= 1 4603
refl 3601
law 4605
subst 4604 3601 98 1016 4606
refl 98
law 4608
subst 1270 98 3601 4607 4609
+ 1 4119
+ 3601 1
+ 4603 5
= 1 4613
= 4613 1
+ 4119 1
+ 17 214
+ 4617 5
= 4618 1
+ 5 3044
spec 32 113 4444
+ 17 4090
= 4622 25
= 2907 3047
spec 15 113 1016
spec 4624 1 4625
refl 4523
law 4627
subst 4623 114 3044 4626 4628
+ 4617 1
+ 17 2907
= 4630 4631
spec 4479 113 4480
spec 4632 1 4633
subst 4619 4523 4620 4629 4634
subst 4619 4620 4611 4621 4635
= 4613 13
spec 4624 5 4625
refl 4612
law 4639
subst 4637 3601 4119 4638 4640
subst 4615 4616 4611 4636 4641
subst 4614 4612 4611 4642 4640
+ 113 13
+ 214 4501
= 4645 1
+ 5 4603
= 4647 8
refl 4491
law 4649
subst 4648 3601 4119 4638 4650
all 4461
spec 34 113 1016
spec 4652 1 4653
spec 3615 5 4654
subst 4646 4491 4611 4651 4655
= 4600 2907
refl 4522
law 4658
subst 4657 8 13 3894 4659
subst 4601 4644 4611 4656 4660
subst 4601 4611 4612 4643 4661
subst 4602 3601 98 4610 4662
subst 4601 99 17 4106 4663
mp 4598 4599 4664
intro 4665
mp 2911 1016 4666
intro 4667
gen 4668
mp 102 1016 4669
intro 4670
dne 4671
mp 4597 1016 4672
intro 4673
gen 4674
mp 102 1016 4675
intro 4676
dne 4677
intro 4678
intro 4679
gen 4680
gen 4681
gen 4682
mp 112 4593 4683
intro 4684
= 3630 1
spec 92 0 1016
= 3708 1
subst 4688 5 1 1016 3880
mp 4686 4687 4689
intro 4690
intro 4691
gen 4692
gen 4693
mp 97 4685 4694
intro 4695
spec 86 1 1016
spec 3 1 1016
mp 3 4697 4698
intro 4699
gen 4700
mp 89 4696 4701
intro 4702
= 2530 1
spec 81 0 1016
mp 4704 4705 3634
intro 4706
gen 4707
mp 84 4703 4708
intro 4709
+ 98 17
* 4711 5
= 4712 1
* 1 18
* 5 4711
= 4715 1
+ 4221 61
+ 4081 4125
= 4718 1
+ 67 61
+ 134 4125
+ 134 1
= 4721 4722
spec 63 1 1016
spec 62 5 4724
refl 4720
law 4726
subst 4723 61 56 4725 4727
+ 1 4125
= 4718 4729
spec 62 17 4724
refl 4717
law 4732
subst 4730 4221 67 4731 4733
subst 4719 4720 74 4728 4734
* 5 99
+ 4081 56
= 4736 4737
spec 71 1 1016
spec 70 17 4739
spec 4738 5 4740
subst 4716 4717 74 4735 4741
* 4711 1
* 1 4711
= 4743 4744
spec 63 18 1016
spec 4745 1 4746
subst 4713 4714 74 4742 4747
gen 4748
gen 4749
gen 4750
mp 78 4710 4751
intro 4752
* 17 3860
* 17 170
+ 66 4755
= 4754 4756
imp 69 4757
all 4758
* 5 2530
+ 56 2520
= 4760 4761
ind 69
* 17 3630
= 4764 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 4768 4769
= 1 2524
refl 2520
law 4772
subst 4771 2520 0 2533 4773
refl 4767
law 4775
subst 4770 0 2520 4774 4776
= 1 4768
add0 56
law 4779
subst 4778 4767 56 4780 4776
subst 4766 4767 4761 4777 4781
= 4764 67
refl 4760
law 4784
subst 4783 2530 1 3634 4785
subst 4765 56 4761 4782 4786
mp 4762 4763 4787
* 98 3874
= 4789 1
* 17 9
s 18
* 98 4792
= 4793 1
+ 65 17
* 98 18
+ 4796 98
= 4797 1
+ 68 17
* 98 17
+ 4800 134
+ 4801 98
= 4802 1
+ 67 17
+ 66 4804
+ 134 98
+ 4800 4806
+ 4800 1
= 4807 4808
* 98 6
= 1 4810
mulS 17 1
law 4812
refl 4755
law 4814
subst 4811 4755 4804 4813 4815
refl 4805
law 4817
subst 4809 4804 4755 4816 4818
+ 4801 1
+ 4800 4722
= 4820 4821
+ 241 5
+ 4823 1
+ 241 8
= 4824 4825
all 4826
spec 23 66 1016
spec 4827 67 4828
spec 4822 17 4829
subst 4803 4805 4756 4819 4830
= 4797 3590
refl 4795
law 4833
subst 4832 65 68 1016 4834
subst 4798 4799 4756 4831 4835
mulS 17 8
law 4837
subst 4794 4795 4756 4836 4838
= 4789 281
addS 5 1
law 4841
refl 4754
law 4843
subst 4840 3860 9 4842 4844
subst 4790 4791 4756 4839 4845
intro 4846
gen 4847
mp 4759 4788 4848
gen 4849
gen 4850
mp 72 4753 4851
intro 4852
* 5 170
* 170 5
= 4854 4855
imp 62 4856
all 4857
* 1 0
= 4859 48
ind 62
= 2520 1
* 0 5
= 1 4863
spec 49 1 1016
refl 48
law 4866
subst 4864 48 0 4865 4867
mul0 1
law 4869
subst 4862 0 48 4868 4870
mp 4860 4861 4871
* 17 6
= 4873 1
+ 56 5
+ 66 17
= 4876 1
+ 61 5
* 6 17
= 1 4879
spec 59 1 1016
spec 58 5 4881
refl 4855
law 4883
subst 4880 4855 4878 4882 4884
= 4876 42
refl 4875
law 4887
subst 4886 56 61 1016 4888
subst 4877 4878 4855 4885 4889
mulS 5 1
law 4891
subst 4874 4875 4855 4890 4892
intro 4893
gen 4894
mp 4858 4872 4895
gen 4896
mp 64 4853 4897
intro 4898
* 6 170
+ 4854 170
= 4900 4901
imp 58 4902
all 4903
* 170 0
+ 4859 0
= 4905 4906
ind 58
* 6 0
= 4909 1
= 1 2521
add0 4859
law 4912
refl 4906
law 4914
subst 4911 4906 4859 4913 4915
= 1 2520
refl 4859
law 4918
subst 4917 4859 0 4870 4919
subst 2235 4859 4906 4916 4920
mul0 170
law 4922
subst 4910 0 4906 4921 4923
mp 4907 4908 4924
* 145 6
= 4926 1
+ 55 6
+ 2945 145
= 4929 1
+ 57 6
+ 66 5
+ 4932 145
= 4933 1
+ 57 5
s 4935
+ 4932 17
s 4937
= 4938 1
+ 4875 1
s 4940
+ 4876 5
s 4942
= 4943 1
+ 4875 170
+ 4876 6
= 4946 3862
= 1 4873
refl 4854
law 4949
subst 4948 4854 4875 4892 4950
refl 4945
law 4952
subst 4947 4875 4854 4951 4953
= 1 4946
addS 4875 1
law 4956
subst 4955 4945 4941 4957 4953
subst 4944 4945 4901 4954 4958
= 4938 170
+ 4932 1
+ 4769 5
= 4961 4962
+ 4800 5
+ 4964 1
+ 4808 5
= 4965 4966
all 4967
spec 29 56 1016
spec 4968 1 4969
spec 4963 5 4970
refl 4936
law 4972
subst 4960 4935 4940 4971 4973
subst 4939 4941 4901 4959 4974
addS 57 5
law 4976
subst 4934 4936 4901 4975 4977
= 4929 3866
refl 4928
law 4980
subst 4979 55 57 1016 4981
subst 4930 4931 4901 4978 4982
mulS 6 1
law 4984
subst 4927 4928 4901 4983 4985
intro 4986
gen 4987
mp 4904 4925 4988
gen 4989
mp 60 4899 4990
intro 4991
* 5 51
= 4993 1
+ 4859 1
+ 2520 5
= 4996 1
= 4996 13
refl 4995
law 4999
subst 4998 4859 0 4870 5000
subst 4997 2 1 4698 5001
mulS 1 0
law 5003
subst 4994 4995 1 5002 5004
gen 5005
mp 54 4992 5006
intro 5007
* 0 170
= 5009 0
imp 49 5010
all 5011
* 0 0
= 5013 0
ind 49
mul0 0
law 5016
mp 5014 5015 5017
* 0 6
= 5019 1
+ 48 0
+ 4863 0
= 5022 1
add0 48
law 5024
subst 5023 48 0 1016 5025
mulS 0 1
law 5027
subst 5020 5021 0 5026 5028
intro 5029
gen 5030
mp 5012 5018 5031
mp 50 5008 5032
intro 5033
= 99 25
imp 5035 2565
= 114 8
imp 5037 2648
all 5038
spec 40 17 1016
spec 5039 5 5040
spec 5036 1 5041
= 121 1
= 3974 1
spec 14 5 3624
subst 5044 13 8 5045 1016
subst 5043 42 8 5046 4017
mp 36 5042 5047
intro 5048
gen 5049
gen 5050
gen 5051
mp 47 5034 5052
intro 5053
+ 17 170
= 5055 3860
imp 5056 37
imp 38 5057
all 5058
= 3630 2530
imp 5060 90
ind 38
subst 4688 2530 1 3634 1016
subst 258 3630 1 5063 3883
intro 5064
mp 5061 5062 5065
= 3969 9
inj 25 8
law 5068
+ 98 6
= 5070 1
subst 5071 3860 9 4842 1016
= 1 5070
addS 17 1
law 5074
refl 5055
law 5076
subst 5073 5055 3969 5075 5077
subst 3972 5055 9 5072 5078
mp 5067 5069 5079
mp 36 1016 5080
intro 5081
intro 5082
gen 5083
mp 5059 5066 5084
gen 5085
gen 5086
mp 41 5054 5087
intro 5088
+ 98 18
= 5090 1
+ 4711 5
= 5092 1
+ 4501 1
+ 17 98
+ 5095 1
+ 17 99
= 5096 5097
spec 4479 17 4480
spec 5098 1 5099
= 5092 13
spec 3985 5 3986
refl 19
law 5103
subst 5101 18 4501 5102 5104
subst 5093 5094 31 5100 5105
= 1 5092
+ 4711 1
+ 98 25
= 5108 5109
= 4612 4522
all 5111
spec 23 17 1016
spec 5112 5 5113
spec 5110 1 5114
subst 5107 19 20 5115 5104
subst 5091 19 31 5106 5116
gen 5117
gen 5118
gen 5119
mp 35 5089 5120
intro 5121
+ 17 13
+ 121 17
= 1 5124
spec 5112 1 5113
spec 4478 5 5126
refl 26
law 5128
subst 5125 26 5123 5127 5129
= 5090 99
refl 20
law 5132
subst 5131 8 13 3894 5133
subst 5091 5123 26 5130 5134
subst 5093 20 26 5135 5115
gen 5136
gen 5137
gen 5138
mp 30 5122 5139
intro 5140
+ 18 170
+ 17 3860
= 5142 5143
imp 21 5144
all 5145
+ 8 0
+ 5 2530
= 5147 5148
ind 21
+ 18 0
= 5151 1
= 18 25
= 1 3630
refl 2530
law 5155
subst 5154 2530 1 3634 5156
refl 8
law 5158
subst 5153 1 2530 5157 5159
add0 8
law 5161
subst 5152 8 5148 5160 5162
mp 5149 5150 5163
+ 4711 6
= 5165 1
s 19
s 5092
= 5168 1
s 20
s 5090
= 5171 1
+ 17 9
+ 98 4792
= 5174 99
= 1 3874
subst 5176 3860 9 4842 3942
refl 5173
law 5178
subst 5175 9 3860 5177 5179
= 1 5174
addS 17 8
law 5182
subst 5181 5173 5170 5183 5179
subst 5172 5173 5143 5180 5184
= 5168 170
refl 5167
law 5187
subst 5186 19 20 1016 5188
subst 5169 5170 5143 5185 5189
addS 18 1
law 5191
subst 5166 5167 5143 5190 5192
intro 5193
gen 5194
mp 5146 5164 5195
gen 5196
gen 5197
mp 24 5141 5198
intro 5199
+ 170 5
= 3860 5201
imp 14 5202
all 5203
= 2530 2
ind 14
+ 0 5
= 1 5207
refl 2
law 5209
subst 5208 2 1 4698 5210
subst 4686 1 2 5211 3634
mp 5205 5206 5212
= 4792 1
s 13
+ 6 17
= 1 5216
spec 11 1 1016
spec 10 5 5218
refl 5201
law 5220
subst 5217 5201 5215 5219 5221
= 4792 170
refl 9
law 5224
subst 5223 8 13 1016 5225
subst 5214 5215 5201 5222 5226
subst 3875 9 5201 5227 4842
intro 5228
gen 5229
mp 5204 5213 5230
gen 5231
mp 16 5200 5232
intro 5233
+ 6 170
s 3860
= 5235 5236
imp 10 5237
all 5238
+ 170 0
= 5240 3629
ind 10
+ 6 0
= 5243 1
subst 3814 1 2530 5157 3836
add0 170
law 5246
subst 5244 170 3629 5245 5247
mp 5241 5242 5248
+ 145 6
= 5250 1
s 7
s 3876
= 5253 1
s 9
s 4792
= 5256 170
refl 5255
law 5258
subst 5257 9 3860 5177 5259
= 5253 170
refl 5252
law 5262
subst 5261 7 9 1016 5263
subst 5254 5255 5236 5260 5264
addS 6 1
law 5266
subst 5251 5252 5236 5265 5267
intro 5268
gen 5269
mp 5239 5249 5270
gen 5271
mp 12 5234 5272
intro 5273
+ 0 170
= 5275 170
imp 3 5276
all 5277
= 2527 0
ind 3
mp 5279 5280 2529
+ 0 6
= 5282 1
s 2
s 5207
= 5285 170
refl 5284
law 5287
subst 5286 2 1 1016 5288
addS 0 1
law 5290
subst 5283 5284 170 5289 5291
intro 5292
gen 5293
mp 5278 5281 5294
mp 4 5274 5295"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = 0) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = (n1 * n13))) → (((((n10 = 0) → (n14 = (n2 * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = n0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = n1))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = n2))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n12 = 0) → ((n13 = 0) → (n14 = n0))) → (((((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = n1))) → (((((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = n2))) → (((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = n3))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((n0 = 0) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n4))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n5))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = (n1 * n13))) ∧ (((n10 = 0) → (n14 = (n2 * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = n0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = n1))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = n2))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = n3))))))))))))))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n4))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n5))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n12 = 0) → ((n13 = 0) → (n14 = n0))) ∧ (((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = n1))) ∧ (((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = n2))) ∧ ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = n3)))))))))))))))))))))))))))))) :=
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
