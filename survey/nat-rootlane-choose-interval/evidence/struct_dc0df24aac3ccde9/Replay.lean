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
s 2
v n0
+ 3 4
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n2
+ 12 4
= 13 6
imp 14 8
all 15
imp 16 8
* 2 6
s 18
+ 19 4
* 3 12
= 20 21
imp 22 8
all 23
imp 24 8
v n3
* 2 26
s 27
+ 28 4
= 29 26
imp 30 8
all 31
imp 32 8
= 6 0
imp 33 34
+ 26 4
= 36 27
imp 37 8
all 38
imp 39 8
v n6
+ 41 26
* 2 41
= 42 43
+ 2 4
* 1 6
s 46
= 45 47
imp 48 8
all 49
imp 50 8
* 4 47
+ 52 1
= 12 53
imp 54 8
all 55
imp 56 8
imp 57 8
imp 51 58
imp 59 8
s 12
+ 61 4
v n11
* 2 63
= 62 64
imp 65 8
all 66
imp 67 8
s 6
+ 69 4
* 61 26
s 71
= 70 72
imp 73 8
all 74
imp 75 8
v n4
* 4 72
+ 78 6
= 77 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 76 84
imp 85 8
* 61 6
s 87
+ 88 4
s 61
* 90 26
s 91
= 89 92
imp 93 8
all 94
imp 95 8
* 4 92
+ 97 87
= 77 98
imp 99 8
all 100
imp 101 8
imp 102 8
imp 96 103
imp 104 8
imp 86 105
imp 68 106
all 107
all 108
v n5
s 110
+ 111 4
v n9
* 2 113
s 114
* 115 6
s 116
= 112 117
imp 118 8
all 119
imp 120 8
* 4 117
+ 122 110
= 12 123
imp 124 8
all 125
imp 126 8
imp 127 8
imp 121 128
imp 129 8
imp 130 8
imp 109 131
imp 132 8
imp 133 8
imp 60 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8
= 62 63
imp 143 8
all 144
imp 145 8
imp 146 106
all 147
all 148
s 77
+ 150 4
s 113
* 152 6
s 153
= 151 154
imp 155 8
all 156
imp 157 8
* 4 154
+ 159 77
= 12 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 158 165
imp 166 8
imp 167 8
imp 149 168
imp 169 8
imp 170 8
imp 60 171
imp 172 8
imp 173 8
all 174
imp 175 8
imp 176 8
all 177
imp 178 8
v n8
= 62 180
imp 181 8
all 182
imp 183 8
imp 184 106
all 185
all 186
s 26
+ 188 4
s 41
* 190 6
s 191
= 189 192
imp 193 8
all 194
imp 195 8
* 4 192
+ 197 26
= 12 198
imp 199 8
all 200
imp 201 8
imp 202 8
imp 196 203
imp 204 8
imp 205 8
imp 187 206
imp 207 8
imp 208 8
imp 60 209
imp 210 8
imp 211 8
all 212
imp 213 8
imp 214 8
all 215
imp 216 8
* 6 4
* 218 110
= 219 12
imp 220 8
imp 217 221
imp 222 8
imp 223 8
imp 179 224
imp 225 8
imp 226 8
imp 142 227
imp 228 8
imp 229 8
imp 44 230
imp 231 8
imp 232 8
all 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 241 8
all 242
imp 243 8
imp 40 244
imp 245 8
imp 35 246
imp 247 8
= 45 77
imp 249 8
all 250
imp 251 8
= 218 110
imp 253 8
all 254
imp 255 8
= 4 1
imp 257 8
= 4 77
imp 258 259
imp 256 260
all 261
imp 262 8
imp 252 263
imp 264 8
+ 110 4
= 266 1
imp 267 8
all 268
imp 269 8
imp 270 34
= 12 0
imp 272 34
v n7
= 62 274
imp 275 8
all 276
imp 277 8
v n10
* 6 279
s 280
+ 281 4
= 282 92
imp 283 8
all 284
imp 285 8
+ 97 280
= 77 287
imp 288 8
all 289
imp 290 8
imp 291 8
imp 286 292
imp 293 8
imp 86 294
imp 278 295
all 296
all 297
* 111 6
s 299
= 189 300
imp 301 8
all 302
imp 303 8
* 4 300
+ 305 26
= 12 306
imp 307 8
all 308
imp 309 8
imp 310 8
imp 304 311
imp 312 8
imp 313 8
imp 298 314
imp 315 8
imp 316 8
imp 60 317
imp 318 8
imp 319 8
all 320
imp 321 8
imp 322 8
all 323
imp 324 8
* 4 6
= 326 26
imp 327 8
imp 325 328
imp 329 8
imp 330 8
all 331
imp 332 8
= 45 110
imp 334 8
all 335
imp 336 8
imp 272 8
* 110 4
= 339 6
imp 340 8
all 341
imp 342 8
imp 343 8
imp 338 344
imp 337 345
imp 346 8
imp 333 347
imp 348 8
imp 349 8
imp 273 350
imp 351 8
imp 352 8
imp 271 353
imp 354 8
imp 355 8
all 356
imp 357 8
imp 265 358
imp 265 8
= 4 0
imp 360 361
imp 362 8
imp 359 363
imp 364 8
imp 365 361
imp 248 366
all 367
all 368
imp 25 369
imp 17 370
imp 11 371
all 372
all 373"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
= 247 5
imp 248 89
all 249
imp 250 89
= 59 17
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 5
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
imp 264 89
= 247 17
imp 266 89
all 267
imp 268 89
= 59 127
imp 270 89
all 271
imp 272 89
= 1 17
imp 257 274
imp 273 275
all 276
imp 277 89
imp 269 278
imp 279 89
= 128 51
imp 281 89
all 282
imp 283 89
= 5 0
imp 284 285
= 127 0
imp 287 285
* 51 5
s 289
= 247 290
imp 291 89
all 292
imp 293 89
* 1 290
+ 295 51
= 17 296
imp 297 89
all 298
imp 299 89
imp 300 89
imp 294 301
imp 302 89
v n7
= 184 304
imp 305 89
all 306
imp 307 89
* 183 127
s 309
= 7 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 5
= 142 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
v n8
* 5 324
s 325
+ 326 1
s 183
* 328 127
s 329
= 327 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 325
= 142 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
imp 323 343
imp 308 344
all 345
all 346
s 127
+ 348 1
v n5
s 350
* 351 5
s 352
= 349 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 127
= 17 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
imp 347 367
imp 368 89
imp 369 89
imp 303 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 375 89
all 376
imp 377 89
= 64 142
imp 379 89
imp 378 380
imp 381 89
imp 382 89
all 383
imp 384 89
= 247 127
imp 386 89
all 387
imp 388 89
imp 287 89
* 127 1
= 391 5
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 389 397
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 288 402
imp 403 89
imp 404 89
imp 286 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 280 410
imp 280 89
imp 412 206
imp 413 89
imp 411 414
imp 415 89
imp 416 206
all 417
imp 265 418
all 419
all 420
= 7 17
imp 422 89
all 423
imp 424 89
imp 215 425
all 426
all 427
= 0 0
imp 429 285
= 64 0
imp 431 89
imp 378 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 429 89
imp 438 396
imp 389 439
imp 440 89
imp 437 441
imp 442 89
imp 443 89
imp 430 444
imp 445 89
imp 446 89
imp 286 447
imp 448 89
imp 449 285
all 450
all 451
all 452
imp 449 89
all 454
imp 455 89
imp 456 206
all 457
all 458
imp 280 456
imp 460 414
imp 461 89
imp 462 206
all 463
all 464
= 349 17
imp 466 89
all 467
imp 468 89
imp 469 206
= 25 127
imp 471 89
all 472
imp 473 89
+ 350 127
v n6
= 475 476
v n11
= 184 478
imp 479 89
all 480
imp 481 89
* 183 5
s 483
+ 484 1
= 485 330
imp 486 89
all 487
imp 488 89
+ 335 483
= 142 490
imp 491 89
all 492
imp 493 89
imp 494 89
imp 489 495
imp 496 89
imp 323 497
imp 482 498
all 499
all 500
+ 351 1
v n9
s 503
* 504 5
s 505
= 502 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 350
= 17 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 519 89
imp 501 520
imp 521 89
imp 522 89
imp 303 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
v n10
= 184 532
imp 533 89
all 534
imp 535 89
imp 536 498
all 537
all 538
s 142
+ 540 1
s 324
* 542 5
s 543
= 541 544
imp 545 89
all 546
imp 547 89
* 1 544
+ 549 142
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 548 555
imp 556 89
imp 557 89
imp 539 558
imp 559 89
imp 560 89
imp 303 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
= 184 324
imp 570 89
all 571
imp 572 89
imp 573 498
all 574
all 575
s 476
* 577 5
s 578
= 349 579
imp 580 89
all 581
imp 582 89
* 1 579
+ 584 127
= 17 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
imp 592 89
imp 576 593
imp 594 89
imp 595 89
imp 303 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
* 59 142
= 605 17
imp 606 89
imp 604 607
imp 608 89
imp 609 89
imp 569 610
imp 611 89
imp 612 89
imp 531 613
imp 614 89
imp 615 89
imp 477 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 474 630
imp 631 89
imp 470 632
imp 633 89
imp 634 206
imp 469 635
all 636
all 637
all 638
all 635
imp 201 640
all 641
all 642
imp 474 216
imp 132 206
imp 645 89
imp 644 646
imp 647 89
imp 648 89
all 649
imp 650 89
all 651
all 652
= 184 0
imp 654 89
all 655
imp 656 89
imp 657 498
all 658
all 659
imp 303 89
imp 660 661
imp 662 89
imp 663 89
imp 303 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
+ 51 1
= 673 6
imp 674 89
all 675
imp 676 89
all 677
= 673 17
imp 679 89
all 680
imp 681 89
= 673 5
imp 683 89
all 684
imp 685 89
= 673 69
imp 687 89
all 688
imp 689 89
imp 686 690
imp 682 691
all 692
all 693
= 391 17
imp 695 89
all 696
imp 697 89
= 391 69
imp 699 89
all 700
imp 701 89
imp 698 702
all 703
all 704
all 705
imp 188 123
all 707
all 708
= 25 69
imp 710 89
all 711
imp 712 89
imp 686 713
all 714
all 715
= 8 127
imp 717 89
all 718
imp 719 89
imp 720 255
imp 686 721
all 722
imp 136 89
imp 723 724
imp 725 89
imp 726 89
imp 686 727
imp 728 89
imp 729 89
all 730
imp 731 89
all 732
all 733
= 7 348
imp 735 89
all 736
imp 737 89
* 348 1
+ 739 5
= 740 17
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
imp 747 89
all 748
imp 749 89
all 750
all 751
* 310 1
+ 753 5
= 754 142
imp 755 89
all 756
imp 757 89
imp 758 89
imp 314 759
imp 760 89
imp 761 323
all 762
all 763
all 764
all 765
imp 323 89
all 767
imp 768 89
all 769
all 770
all 771
imp 686 212
all 773
* 5 5
* 5 775
s 776
= 58 777
imp 778 89
all 779
imp 780 89
imp 686 781
all 782
* 127 17
* 784 59
* 163 70
= 785 786
all 787
all 788
all 789
all 790
= 673 142
imp 792 89
all 793
imp 794 89
= 8 142
imp 796 89
all 797
imp 798 89
= 59 350
imp 800 89
all 801
imp 802 89
imp 799 803
imp 686 804
all 805
* 183 350
s 807
* 808 5
* 348 350
s 810
* 811 1
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 425 820
imp 474 821
imp 806 822
imp 795 823
all 824
all 825
all 826
all 827
s 70
* 5 829
+ 830 1
* 17 831
s 832
s 69
* 834 829
= 833 835
all 836
all 837
all 838
imp 219 273
imp 686 840
all 841
= 7 127
imp 843 89
all 844
imp 845 89
* 6 142
s 847
* 848 1
* 348 142
s 850
* 851 17
s 852
= 849 853
imp 854 89
all 855
imp 856 89
imp 846 857
all 858
imp 859 89
all 860
imp 861 89
imp 842 862
imp 682 863
all 864
all 865
s 739
+ 784 5
* 867 868
+ 17 869
* 1 868
+ 871 17
* 872 348
+ 873 5
= 870 874
all 875
all 876
all 877
all 878
= 184 851
imp 880 89
all 881
imp 882 89
* 1 851
+ 884 17
= 350 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
* 851 1
= 893 5
imp 894 89
all 895
imp 896 89
+ 350 5
= 898 885
imp 899 89
all 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 897 905
imp 892 906
all 907
all 908
all 909
all 910
all 911
= 673 127
imp 913 89
all 914
imp 915 89
= 59 142
imp 917 89
all 918
imp 919 89
imp 720 920
imp 686 921
all 922
= 5 885
imp 924 89
all 925
imp 926 89
imp 927 89
imp 883 928
imp 929 89
= 184 350
imp 931 89
all 932
imp 933 89
* 183 476
s 935
= 7 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 5
= 304 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 127 942
imp 950 89
all 951
imp 952 89
imp 953 89
imp 940 954
imp 955 89
imp 949 956
imp 934 957
all 958
all 959
imp 960 89
imp 930 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 720 966
imp 923 967
imp 916 968
all 969
all 970
all 971
all 972
imp 323 799
all 974
all 975
all 976
all 977
= 541 351
imp 979 89
all 980
imp 981 89
* 540 5
+ 983 127
= 984 350
* 540 1
+ 986 17
= 987 350
imp 988 219
imp 985 989
imp 982 990
all 991
all 992
all 993
all 994
all 995
all 996
= 184 348
imp 998 89
all 999
imp 1000 89
+ 739 17
= 1002 142
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
= 740 142
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 738 1014
imp 1015 89
imp 1016 119
imp 1009 1017
all 1018
all 1019
all 1020
all 1021
imp 323 761
all 1023
all 1024
all 1025
all 1026
= 7 851
imp 1028 89
all 1029
imp 1030 89
+ 884 5
= 350 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 119
imp 892 1040
all 1041
all 1042
all 1043
all 1044
all 1045
= 143 5
imp 1047 89
all 1048
imp 1049 89
* 183 142
s 1051
= 7 1052
imp 1053 89
all 1054
imp 1055 89
* 1 1052
+ 1057 5
= 127 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1056 1063
imp 1064 89
imp 949 1065
imp 934 1066
all 1067
all 1068
imp 1069 89
all 1070
imp 1071 89
imp 1050 1072
imp 723 1073
imp 686 1074
all 1075
all 1076
all 1077
all 1078
s 983
= 349 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 127
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
= 184 476
imp 1094 89
all 1095
imp 1096 89
* 183 304
s 1098
= 7 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 5
= 324 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 323
imp 1097 1113
all 1114
all 1115
imp 1116 89
imp 1093 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
all 1125
all 1126
all 1127
all 1128
* 183 324
s 1130
= 7 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 5
= 503 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 949
imp 934 1145
all 1146
all 1147
= 184 127
imp 1149 89
all 1150
imp 1151 89
= 350 1058
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1056 1157
imp 1158 89
imp 1159 949
imp 1152 1160
imp 1148 1161
all 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
imp 1097 498
all 1170
all 1171
imp 1093 89
imp 1172 1173
imp 1174 89
imp 1175 89
imp 303 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
= 184 577
imp 1185 89
all 1186
imp 1187 89
imp 1188 498
all 1189
all 1190
* 540 127
s 1192
+ 1193 1
s 540
* 1195 5
s 1196
= 1194 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 1192
= 17 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1210 89
imp 1191 1211
imp 1212 89
imp 1213 89
imp 303 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1184 1222
all 1223
all 1224
imp 1184 89
all 1226
imp 1227 89
all 1228
* 5 350
s 1230
+ 1231 1
= 1232 330
imp 1233 89
all 1234
imp 1235 89
+ 335 1230
= 142 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 323 1244
imp 657 1245
all 1246
all 1247
imp 1248 661
imp 1249 89
imp 1250 89
imp 303 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
all 1259
= 541 127
imp 1261 89
all 1262
imp 1263 89
s 161
+ 1265 1
= 1266 163
imp 1267 89
all 1268
imp 1269 89
imp 123 1270
imp 682 1271
imp 1264 1272
all 1273
all 1274
all 1275
all 1276
* 5 304
s 1278
+ 1279 1
= 1280 330
imp 1281 89
all 1282
imp 1283 89
+ 335 1278
= 142 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 323 1292
imp 1097 1293
all 1294
all 1295
imp 1296 1173
imp 1297 89
imp 1298 89
imp 303 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1188 1293
all 1308
all 1309
* 127 350
s 1311
+ 1312 1
= 1313 1197
imp 1314 89
all 1315
imp 1316 89
+ 1202 1311
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1317 1323
imp 1324 89
imp 1325 89
imp 1310 1326
imp 1327 89
imp 1328 89
imp 303 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1307 1337
all 1338
all 1339
all 1340
= 143 51
imp 1342 89
all 1343
imp 1344 89
imp 1345 285
= 17 0
imp 1347 285
* 5 503
s 1349
+ 1350 1
= 1351 330
imp 1352 89
all 1353
imp 1354 89
+ 335 1349
= 142 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 323 1363
imp 308 1364
all 1365
all 1366
imp 1367 367
imp 1368 89
imp 1369 89
imp 303 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 64 127
imp 1379 89
imp 1378 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
= 247 142
imp 1386 89
all 1387
imp 1388 89
imp 1347 89
* 142 1
= 1391 5
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1389 1397
imp 1398 89
imp 1385 1399
imp 1400 89
imp 1401 89
imp 1348 1402
imp 1403 89
imp 1404 89
imp 1346 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
all 1414
imp 416 89
all 1416
imp 1417 89
all 1418
all 1419
imp 231 89
all 1421
imp 1422 89
imp 1423 206
all 1424
+ 69 1
= 1426 127
imp 1427 89
imp 846 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 686 1436
all 1437
all 1438
= 7 142
imp 1440 89
all 1441
imp 1442 89
+ 784 1
= 1444 142
imp 1445 89
imp 1443 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 916 1451
imp 1452 89
imp 1348 1453
imp 1454 89
imp 1430 1455
all 1456
all 1457
all 1458
all 1459
imp 285 206
imp 682 1433
imp 1462 89
imp 1461 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 1 127
imp 257 1471
imp 920 1472
all 1473
imp 1474 89
imp 389 1475
imp 1476 89
imp 1345 1347
imp 285 1347
imp 573 1364
all 1480
all 1481
imp 1482 593
imp 1483 89
imp 1484 89
imp 303 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
= 64 17
imp 1494 89
imp 1493 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 285 89
imp 1501 1396
imp 1389 1502
imp 1503 89
imp 1500 1504
imp 1505 89
imp 1506 89
imp 1479 1507
imp 1508 89
imp 1509 89
imp 1478 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1477 1515
imp 1477 89
imp 1517 285
imp 1518 89
imp 1516 1519
imp 1520 89
imp 1521 89
imp 604 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
all 1530
all 1531
imp 1347 1471
+ 391 5
= 1534 142
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 846 1539
imp 1540 89
imp 916 1541
imp 1542 89
imp 1533 1543
imp 1544 89
imp 1430 1545
all 1546
all 1547
all 1548
all 1549
imp 285 274
+ 70 5
= 1552 127
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 425 1557
imp 1558 89
imp 682 1559
imp 1560 89
imp 1551 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
all 1566
all 1567
imp 1307 89
all 1569
imp 1570 89
all 1571
all 1572
= 70 5
imp 1574 89
all 1575
imp 1576 89
imp 1577 395
imp 698 1578
all 1579
all 1580
all 1581
* 5 476
s 1583
+ 1584 1
= 1585 330
imp 1586 89
all 1587
imp 1588 89
+ 335 1583
= 142 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
imp 323 1597
imp 657 1598
all 1599
all 1600
= 349 290
imp 1602 89
all 1603
imp 1604 89
+ 295 127
= 17 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1605 1611
imp 1612 89
imp 1613 89
imp 1601 1614
imp 1615 89
imp 1616 89
imp 303 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 256
all 1626
all 1627
= 349 1197
imp 1629 89
all 1630
imp 1631 89
+ 1202 127
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1310 1641
imp 1642 89
imp 1643 89
imp 303 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
* 1 127
= 5 1653
imp 1654 89
imp 378 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1652 1660
all 1661
all 1662
all 1663
= 541 353
imp 1665 89
all 1666
imp 1667 89
+ 358 142
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1675 89
imp 1676 89
imp 347 1677
imp 1678 89
imp 1679 89
imp 303 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 378 119
imp 1688 1689
all 1690
all 1691
all 1692
all 1693
imp 1097 1364
all 1695
all 1696
imp 1697 1173
imp 1698 89
imp 1699 89
imp 303 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
+ 324 476
= 184 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 1364
all 1714
all 1715
* 350 127
s 1717
+ 1718 1
+ 476 142
s 1720
* 1721 5
s 1722
= 1719 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 1717
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1716 1737
imp 1738 89
imp 1739 89
imp 303 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1708 1748
all 1749
all 1750
imp 1307 1751
all 1752
all 1753
all 1754
= 541 579
imp 1756 89
all 1757
imp 1758 89
+ 584 142
= 17 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
imp 1767 89
imp 1482 1768
imp 1769 89
imp 1770 89
imp 303 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1378 1577
imp 1779 1780
imp 147 1781
all 1782
all 1783
all 1784
all 1785
all 1786
* 784 1
= 1788 163
imp 1789 89
all 1790
imp 1791 89
imp 1792 1577
imp 1390 1793
all 1794
all 1795
all 1796
= 247 350
imp 1798 89
all 1799
imp 1800 89
* 5 532
s 1802
+ 1803 1
= 1804 330
imp 1805 89
all 1806
imp 1807 89
+ 335 1802
= 142 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 323 1816
imp 308 1817
all 1818
all 1819
imp 1820 367
imp 1821 89
imp 1822 89
imp 303 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 1379
all 1832
* 350 1
= 1834 5
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
= 184 503
imp 1840 89
all 1841
imp 1842 89
imp 1843 1817
all 1844
all 1845
s 304
* 1847 5
s 1848
= 349 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 127
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1846 1863
imp 1864 89
imp 1865 89
imp 303 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 920
all 1875
= 143 17
imp 1877 89
all 1878
imp 1879 89
imp 1876 1880
imp 1880 1876
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1839 1885
imp 1833 1886
imp 1390 1887
imp 1801 1888
all 1889
all 1890
all 1891
all 1892
all 1893
+ 350 1
= 1895 51
imp 1896 89
all 1897
imp 1898 89
imp 1899 1347
imp 287 1347
imp 573 1817
all 1902
all 1903
imp 1904 593
imp 1905 89
imp 1906 89
imp 303 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
* 1 17
= 1916 142
imp 1917 89
imp 1915 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
= 1834 17
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 390 1928
imp 1801 1929
imp 1930 89
imp 1923 1931
imp 1932 89
imp 1933 89
imp 1901 1934
imp 1935 89
imp 1936 89
imp 1900 1937
imp 1938 89
imp 1378 1379
imp 1939 1940
all 1941
all 1942
all 1943
all 1944
all 1945
all 1940
imp 1407 1947
all 1948
all 1949
all 1950
all 1951
imp 1407 1398
all 1953
all 1954
all 1955
all 1956
imp 1378 920
all 1958
imp 1407 1959
all 1960
all 1961
all 1962
all 1963
imp 1407 1346
all 1965
all 1966
all 1967
all 1968
+ 476 1
= 1970 51
imp 1971 89
all 1972
imp 1973 89
imp 1974 287
= 142 0
imp 1976 287
* 5 478
s 1978
+ 1979 1
= 1980 330
imp 1981 89
all 1982
imp 1983 89
+ 335 1978
= 142 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
imp 323 1992
imp 1843 1993
all 1994
all 1995
imp 1996 1863
imp 1997 89
imp 1998 89
imp 303 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 1653 350
imp 2008 89
imp 2007 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 247 476
imp 2015 89
all 2016
imp 2017 89
imp 1976 89
* 476 1
= 2020 127
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2018 2026
imp 2027 89
imp 2014 2028
imp 2029 89
imp 2030 89
imp 1977 2031
imp 2032 89
imp 2033 89
imp 1975 2034
imp 2035 89
imp 1974 285
imp 1976 285
imp 308 1993
all 2039
all 2040
imp 2041 367
imp 2042 89
imp 2043 89
imp 303 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
= 64 350
imp 2053 89
imp 2052 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
= 2020 5
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2019 2064
imp 2018 2065
imp 2066 89
imp 2059 2067
imp 2068 89
imp 2069 89
imp 2038 2070
imp 2071 89
imp 2072 89
imp 2037 2073
imp 2074 89
= 127 5
imp 2075 2076
imp 2036 2077
all 2078
all 2079
all 2080
all 2081
all 2082
all 2083
imp 1915 380
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 390 1839
imp 1801 2090
imp 2091 89
imp 2089 2092
imp 2093 89
imp 2094 89
imp 1901 2095
imp 2096 89
imp 2097 89
imp 1900 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 1899 285
imp 1831 380
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 2092
imp 2110 89
imp 2111 89
imp 288 2112
imp 2113 89
imp 2114 89
imp 2104 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 119
imp 2103 2121
all 2122
all 2123
all 2124
all 2125
imp 1976 1347
imp 1493 2054
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2019 1396
imp 1389 2133
imp 2134 89
imp 2132 2135
imp 2136 89
imp 2137 89
imp 2127 2138
imp 2139 89
imp 2140 89
imp 1478 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 1477 2146
imp 2147 1519
imp 2148 89
imp 1378 2054
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 2135
imp 2155 89
imp 2156 89
imp 2038 2157
imp 2158 89
imp 2159 89
imp 1346 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 1477 2165
imp 1517 206
imp 2167 89
imp 2166 2168
imp 2169 89
imp 2170 119
imp 2149 2171
all 2172
all 2173
all 2174
all 2175
imp 660 1614
imp 2177 89
imp 2178 89
imp 303 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 256
all 2188
imp 1191 1641
imp 2190 89
imp 2191 89
imp 303 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 308 498
all 2201
all 2202
imp 2203 367
imp 2204 89
imp 2205 89
imp 303 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
* 183 1
= 5 2215
imp 2216 89
imp 2214 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2200 2222
all 2223
all 2224
imp 2203 1677
imp 2226 89
imp 2227 89
imp 303 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2214 119
imp 2236 2237
all 2238
all 2239
all 2240
imp 1843 498
all 2242
all 2243
imp 2244 1863
imp 2245 89
imp 2246 89
imp 303 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
= 1 142
imp 257 2256
imp 803 2257
all 2258
imp 2259 89
imp 1389 2260
imp 2261 89
imp 1899 287
imp 285 287
imp 1874 1495
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 1501 1839
imp 1801 2270
imp 2271 89
imp 2269 2272
imp 2273 89
imp 2274 89
imp 2264 2275
imp 2276 89
imp 2277 89
imp 2263 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2262 2283
imp 2262 89
imp 2285 1347
imp 2286 89
imp 2284 2287
imp 2288 89
imp 2289 89
imp 2255 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 1915 1495
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 2272
imp 2301 89
imp 2302 89
imp 1479 2303
imp 2304 89
imp 2305 89
imp 1900 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2262 2311
imp 2285 285
imp 2313 89
imp 2312 2314
imp 2315 89
imp 2316 89
imp 2255 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 119
imp 2295 2323
all 2324
all 2325
all 2326
all 2327
imp 2075 89
all 2329
imp 2330 89
imp 2331 274
all 2332
imp 1407 2333
all 2334
all 2335
all 2336
all 2337
imp 255 255
imp 102 2339
all 2340
imp 2341 89
imp 92 2342
imp 2343 89
imp 2344 89
imp 102 2345
imp 2346 89
all 2347
imp 273 255
imp 920 2349
all 2350
imp 2351 89
imp 255 2352
imp 2353 89
imp 2354 89
imp 273 2355
imp 2356 89
imp 920 255
imp 273 2358
all 2359
imp 2360 89
imp 273 2361
imp 2362 89
imp 2363 89
imp 255 2364
imp 2365 89
imp 2357 2366
all 2367
all 2368
all 2369
= 391 18
imp 2371 89
all 2372
imp 2373 89
imp 2374 395
imp 698 2375
all 2376
all 2377
all 2378
imp 2374 698
imp 395 2380
all 2381
all 2382
all 2383
+ 17 163
+ 0 391
= 2385 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 1577
all 2394
all 2395
* 350 5
+ 142 2397
+ 127 1834
= 2398 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
+ 127 2397
+ 17 1834
= 2407 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
= 2398 2408
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2415 2422
imp 2406 2423
all 2424
all 2425
all 2426
all 2427
* 142 5
+ 127 2429
+ 17 1391
= 2430 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
+ 17 2429
+ 127 1391
= 2439 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2438 2447
all 2448
all 2449
all 2450
= 1391 127
imp 2452 89
all 2453
imp 2454 89
imp 2438 2415
imp 2455 2456
all 2457
all 2458
all 2459
all 2460
imp 1577 2393
all 2462
all 2463
imp 803 255
imp 920 2465
all 2466
imp 2467 89
imp 920 2468
imp 2469 89
imp 2470 89
imp 273 2471
imp 2472 89
imp 273 2465
all 2474
imp 2475 89
imp 920 2476
imp 2477 89
imp 2478 89
imp 255 2479
imp 2480 89
imp 2473 2481
imp 2406 2482
all 2483
all 2484
all 2485
all 2486
= 349 350
imp 2488 89
all 2489
imp 2490 89
* 142 127
+ 2492 17
= 2493 350
imp 2494 89
imp 2491 2495
imp 2496 89
= 7 350
imp 2498 89
all 2499
imp 2500 89
+ 2429 1
= 2502 350
imp 2503 89
imp 2501 2504
imp 2505 89
= 17 1
imp 2507 89
imp 2076 2508
imp 2509 89
imp 2506 2510
imp 2497 2511
all 2512
all 2513
all 2514
all 2515
all 2516
all 2517
imp 1545 1430
imp 1455 2519
imp 916 2520
all 2521
all 2522
all 2523
all 2524
imp 1545 1427
imp 1455 2526
all 2527
all 2528
all 2529
all 2530
+ 142 391
= 2385 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 1563 2539
all 2540
all 2541
all 2542
= 5 17
imp 287 2544
= 184 142
imp 2546 89
all 2547
imp 2548 89
+ 1391 17
= 2550 127
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 795 2557
imp 2558 89
imp 2545 2559
imp 2560 89
imp 803 2358
all 2562
imp 2563 89
imp 273 2564
imp 2565 89
imp 2566 89
imp 920 2567
imp 2568 89
imp 2481 2569
imp 2561 2570
all 2571
all 2572
all 2573
all 2574
imp 2357 89
all 2576
imp 2577 89
imp 474 2578
all 2579
all 2580
all 2581
all 2578
all 2583
imp 1577 1792
all 2585
all 2586
all 2587
= 391 350
imp 2589 89
all 2590
imp 2591 89
= 391 142
imp 2593 89
all 2594
imp 2595 89
= 59 476
imp 2597 89
all 2598
imp 2599 89
imp 803 920
imp 2600 2601
all 2602
imp 2603 89
imp 2596 2604
imp 2605 89
imp 2606 89
imp 2592 2607
imp 2608 89
* 17 350
= 59 2610
imp 2611 89
all 2612
imp 2613 89
* 17 142
= 59 2615
imp 2616 89
all 2617
imp 2618 89
* 17 127
= 59 2620
imp 2621 89
all 2622
imp 2623 89
imp 2619 2624
imp 2614 2625
imp 2609 2626
all 2627
all 2628
all 2629
all 2630
all 2631
imp 119 1577
all 2633
all 2634
imp 255 256
imp 273 2636
all 2637
= 55 17
imp 2639 89
all 2640
imp 2641 89
= 59 51
imp 2643 89
all 2644
imp 2645 89
imp 255 2646
imp 273 2647
all 2648
imp 2649 89
imp 97 2650
imp 2651 89
imp 2652 89
imp 2642 2653
imp 2654 89
imp 2638 2655
all 2656
all 2657
imp 273 256
imp 255 2659
all 2660
= 59 784
imp 2662 89
all 2663
imp 2664 89
imp 2665 273
imp 273 2665
imp 2667 89
imp 2666 2668
imp 2669 89
imp 2661 2670
all 2671
all 2672
all 2673
imp 920 256
imp 255 2675
all 2676
imp 2665 255
imp 255 2665
imp 2679 89
imp 2678 2680
imp 2681 89
imp 2677 2682
all 2683
all 2684
all 2685
imp 698 89
imp 702 89
imp 396 2688
imp 2687 2689
imp 1477 2690
all 2691
all 2692
all 2693
= 247 304
imp 2695 89
all 2696
imp 2697 89
= 59 324
imp 2699 89
all 2700
imp 2701 89
= 1 304
imp 257 2703
imp 2702 2704
all 2705
imp 2706 89
imp 2698 2707
imp 2708 89
= 350 0
imp 2710 89
+ 304 1
= 2712 51
imp 2713 89
all 2714
imp 2715 89
imp 2716 287
imp 2710 287
v n12
* 5 2719
s 2720
+ 2721 1
= 2722 330
imp 2723 89
all 2724
imp 2725 89
+ 335 2720
= 142 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 323 2734
imp 1843 2735
all 2736
all 2737
imp 2738 1863
imp 2739 89
imp 2740 89
imp 303 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
= 1916 476
imp 2750 89
imp 2749 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
* 304 1
= 2757 17
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2711 2762
imp 2698 2763
imp 2764 89
imp 2756 2765
imp 2766 89
imp 2767 89
imp 2718 2768
imp 2769 89
imp 2770 89
imp 2717 2771
imp 2772 89
imp 2716 1347
imp 573 2735
all 2775
all 2776
imp 2777 593
imp 2778 89
imp 2779 89
imp 303 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 2054
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
= 2757 5
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2019 2798
imp 2698 2799
imp 2800 89
imp 2793 2801
imp 2802 89
imp 2803 89
imp 2127 2804
imp 2805 89
imp 2806 89
imp 2774 2807
imp 2808 89
+ 127 17
= 2810 0
imp 2716 2811
* 350 142
= 2813 0
imp 2814 2811
+ 503 324
= 184 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 2735
all 2821
all 2822
+ 304 476
s 2824
* 2825 5
s 2826
= 349 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 127
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 89
imp 2823 2841
imp 2842 89
imp 2843 89
imp 303 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
* 1 69
* 476 350
= 2853 2854
imp 2855 89
imp 2852 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2814 89
= 2757 69
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2862 2867
imp 2698 2868
imp 2869 89
imp 2861 2870
imp 2871 89
imp 2872 89
imp 2815 2873
imp 2874 89
imp 2875 89
imp 2812 2876
imp 2877 89
imp 2809 2878
imp 2773 2879
imp 2019 2880
imp 2711 2881
imp 2709 2882
all 2883
all 2884
all 2885
all 2886
all 2887
all 2888
all 2889
imp 2814 287
= 64 2854
imp 2892 89
imp 2749 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2862 2798
imp 2698 2899
imp 2900 89
imp 2898 2901
imp 2902 89
imp 2903 89
imp 2891 2904
imp 2905 89
imp 2906 89
imp 2717 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2710 1347
= 64 476
imp 2914 89
imp 2788 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2711 2798
imp 2698 2921
imp 2922 89
imp 2920 2923
imp 2924 89
imp 2925 89
imp 2913 2926
imp 2927 89
imp 2928 89
imp 2774 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2716 285
imp 308 2735
all 2936
all 2937
imp 2938 367
imp 2939 89
imp 2940 89
imp 303 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 2054
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 2801
imp 2955 89
imp 2956 89
imp 2038 2957
imp 2958 89
imp 2959 89
imp 2935 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
= 17 8
imp 2965 2966
imp 2934 2967
imp 2912 2968
all 2969
all 2970
all 2971
imp 207 2972
imp 1501 2973
imp 1477 2974
all 2975
all 2976
all 2977
= 59 304
imp 2979 89
all 2980
imp 2981 89
= 1 476
imp 257 2983
imp 2982 2984
all 2985
imp 2986 89
imp 2018 2987
imp 2988 89
imp 2989 2912
imp 2989 89
imp 2991 1347
imp 2992 89
imp 2990 2993
imp 2994 89
imp 2989 2934
imp 2991 285
imp 2997 89
imp 2996 2998
imp 2999 89
imp 2989 2965
imp 2991 206
imp 3002 89
imp 3001 3003
imp 3004 89
imp 3005 2966
imp 3000 3006
imp 2995 3007
all 3008
all 3009
all 3010
imp 207 3011
imp 1501 3012
all 3013
all 3014
all 3015
imp 1184 686
all 3017
all 3018
= 349 544
imp 3020 89
all 3021
imp 3022 89
+ 549 127
= 17 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 89
imp 539 3032
imp 3033 89
imp 3034 89
imp 303 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
= 1 350
imp 257 3044
imp 2600 3045
all 3046
imp 3047 89
imp 1801 3048
imp 3049 89
imp 1974 1976
imp 285 1976
imp 536 1993
all 3053
all 3054
imp 3055 3032
imp 3056 89
imp 3057 89
imp 303 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 1495
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 1501 2064
imp 2018 3072
imp 3073 89
imp 3071 3074
imp 3075 89
imp 3076 89
imp 3052 3077
imp 3078 89
imp 3079 89
imp 3051 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3050 3085
imp 3050 89
imp 3087 287
imp 3088 89
imp 3086 3089
imp 3090 89
imp 3091 89
imp 3043 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
s 532
= 184 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 498
all 3103
all 3104
s 542
* 3106 5
s 3107
= 349 3108
imp 3109 89
all 3110
imp 3111 89
* 1 3108
+ 3113 127
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3112 3119
imp 3120 89
imp 3121 89
imp 3105 3122
imp 3123 89
imp 3124 89
imp 303 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 2007 1495
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 3074
imp 3139 89
imp 3140 89
imp 2264 3141
imp 3142 89
imp 3143 89
imp 1975 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3050 3149
imp 3087 1347
imp 3151 89
imp 3150 3152
imp 3153 89
imp 3154 89
imp 3133 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 351 0
imp 3161 285
= 64 577
imp 3163 89
imp 1831 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3161 89
imp 3170 1839
imp 1801 3171
imp 3172 89
imp 3169 3173
imp 3174 89
imp 3175 89
imp 3162 3176
imp 3177 89
imp 3178 89
imp 2104 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 2262 3184
imp 2285 206
imp 3186 89
imp 3185 3187
imp 3188 89
= 5 25
imp 3189 3190
imp 3160 3191
imp 3097 3192
all 3193
all 3194
all 3195
all 3196
all 3197
imp 1577 89
imp 1410 206
all 3200
imp 3199 3201
all 3202
all 3203
imp 255 89
imp 3205 418
all 3206
all 3207
imp 207 123
imp 1577 3209
all 3210
all 3211
= 2493 0
imp 3213 285
+ 2813 127
= 64 3215
imp 3216 89
imp 1831 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3213 89
imp 3223 1839
imp 1801 3224
imp 3225 89
imp 3222 3226
imp 3227 89
imp 3228 89
imp 3214 3229
imp 3230 89
imp 3231 89
imp 2104 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 2262 3237
imp 3238 3187
imp 3239 89
imp 3240 206
all 3241
imp 846 3242
imp 686 3243
all 3244
all 3245
all 3246
* 532 503
+ 3248 324
= 184 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 498
all 3254
all 3255
* 324 304
+ 3257 476
s 3258
* 3259 5
s 3260
= 349 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 127
= 17 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3256 3275
imp 3276 89
imp 3277 89
imp 303 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 2749 1495
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 1501 2798
imp 2698 3292
imp 3293 89
imp 3291 3294
imp 3295 89
imp 3296 89
imp 2264 3297
imp 3298 89
imp 3299 89
imp 2717 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 2989 3305
imp 3306 2993
imp 3307 89
imp 3308 89
imp 3286 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
= 184 3248
imp 3315 89
all 3316
imp 3317 89
imp 3318 498
all 3319
all 3320
s 3257
* 3322 5
s 3323
= 349 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 127
= 17 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
imp 3337 89
imp 3321 3338
imp 3339 89
imp 3340 89
imp 303 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 2788 1495
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 3294
imp 3355 89
imp 3356 89
imp 1479 3357
imp 3358 89
imp 3359 89
imp 2774 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 2989 3365
imp 3366 2998
imp 3367 89
imp 3368 89
imp 3349 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 119
imp 3314 3375
all 3376
all 3377
imp 846 3378
all 3379
all 3380
all 3381
imp 1307 686
all 3383
all 3384
imp 686 3385
all 3386
imp 1097 1817
all 3388
all 3389
imp 3390 1173
imp 3391 89
imp 3392 89
imp 303 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 150 0
imp 1974 3402
* 1 142
= 3404 0
imp 3405 3402
+ 503 304
= 184 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 1993
all 3412
all 3413
+ 304 350
s 3415
* 3416 5
s 3417
= 349 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3414 3432
imp 3433 89
imp 3434 89
imp 303 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
= 1653 1230
imp 3444 89
imp 3443 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3405 89
imp 3451 2025
imp 2018 3452
imp 3453 89
imp 3450 3454
imp 3455 89
imp 3456 89
imp 3406 3457
imp 3458 89
imp 3459 89
imp 3403 3460
imp 3461 89
imp 3401 3462
imp 2036 3463
imp 2019 3464
imp 2018 3465
all 3466
all 3467
all 3468
all 3469
all 3470
all 3471
= 502 579
imp 3473 89
all 3474
imp 3475 89
+ 584 350
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3484 89
imp 1904 3485
imp 3486 89
imp 3487 89
imp 303 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
= 1311 0
imp 3497 1347
* 142 476
= 64 3499
imp 3500 89
imp 2788 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3497 89
imp 3507 2798
imp 2698 3508
imp 3509 89
imp 3506 3510
imp 3511 89
imp 3512 89
imp 3498 3513
imp 3514 89
imp 3515 89
imp 2774 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 2710 285
imp 2949 2915
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 2923
imp 3528 89
imp 3529 89
imp 3522 3530
imp 3531 89
imp 3532 89
imp 2935 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
+ 1 127
= 5 3539
imp 3538 3540
imp 3521 3541
imp 3496 3542
all 3543
all 3544
all 3545
imp 1501 3546
imp 389 3547
all 3548
all 3549
all 3550
= 184 51
imp 3552 89
all 3553
imp 3554 89
imp 3555 1245
all 3556
all 3557
* 246 5
s 3559
= 349 3560
imp 3561 89
all 3562
imp 3563 89
* 1 3560
+ 3565 127
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3564 3571
imp 3572 89
imp 3573 89
imp 3558 3574
imp 3575 89
imp 3576 89
imp 303 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
all 3585
= 2492 0
imp 3587 1347
= 64 2813
imp 3589 89
imp 1915 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3587 89
imp 3596 1839
imp 1801 3597
imp 3598 89
imp 3595 3599
imp 3600 89
imp 3601 89
imp 3588 3602
imp 3603 89
imp 3604 89
imp 1900 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
+ 1 51
= 5 3611
imp 2120 3612
imp 3610 3613
all 3614
all 3615
imp 207 3616
imp 269 3617
all 3618
all 3619
* 532 504
= 184 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 498
all 3626
all 3627
* 324 1847
s 3629
* 3630 5
s 3631
= 349 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 127
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
imp 3645 89
imp 3628 3646
imp 3647 89
imp 3648 89
imp 303 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 2716 1976
imp 536 2735
all 3659
all 3660
imp 3661 3032
imp 3662 89
imp 3663 89
imp 303 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 1495
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 3294
imp 3678 89
imp 3679 89
imp 3052 3680
imp 3681 89
imp 3682 89
imp 3658 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 2989 3688
imp 2991 287
imp 3690 89
imp 3689 3691
imp 3692 89
imp 3693 89
imp 3657 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3349 3309
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 540 0
imp 3705 285
= 64 351
imp 3707 89
imp 2052 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3705 89
imp 3714 2064
imp 2018 3715
imp 3716 89
imp 3713 3717
imp 3718 89
imp 3719 89
imp 3706 3720
imp 3721 89
imp 3722 89
imp 2037 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3050 3728
imp 3087 206
imp 3730 89
imp 3729 3731
imp 3732 89
+ 8 51
= 17 3734
imp 3733 3735
imp 3704 3736
imp 3699 3737
all 3738
all 3739
all 3740
imp 280 3741
all 3742
all 3743
* 503 324
= 184 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 498
all 3750
all 3751
* 304 476
s 3753
* 3754 5
s 3755
= 349 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 127
= 17 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
imp 3769 89
imp 3752 3770
imp 3771 89
imp 3772 89
imp 303 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 3155
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 1974 1347
imp 573 1993
all 3788
all 3789
imp 3790 593
imp 3791 89
imp 3792 89
imp 303 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 1495
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 3074
imp 3807 89
imp 3808 89
imp 1479 3809
imp 3810 89
imp 3811 89
imp 3787 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3050 3817
imp 3087 285
imp 3819 89
imp 3818 3820
imp 3821 89
imp 3822 89
imp 604 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
= 5 42
imp 3828 3829
imp 3786 3830
all 3831
all 3832
all 3833
imp 264 3834
all 3835
imp 1347 206
+ 163 1
= 3838 17
imp 3839 89
imp 1443 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 916 3845
imp 3846 89
imp 3837 3847
imp 3848 89
imp 2255 3309
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 604 3369
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 3829
imp 3854 3860
all 3861
all 3862
imp 3849 3863
imp 1477 3864
all 3865
all 3866
all 3867
= 48 5
imp 3869 89
all 3870
imp 3871 89
imp 3872 206
all 3873
imp 255 119
imp 1577 3875
all 3876
all 3877
imp 2646 256
all 3879
imp 2646 89
imp 264 3881
all 3882
imp 395 132
imp 1184 3884
all 3885
all 3886
imp 264 3887
all 3888
imp 1184 1577
imp 682 3890
all 3891
all 3892
imp 1713 498
all 3894
all 3895
= 349 1723
imp 3897 89
all 3898
imp 3899 89
+ 1728 127
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 3908 89
imp 3896 3909
imp 3910 89
imp 3911 89
imp 303 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 395
all 3921
all 3922
imp 1184 3923
all 3924
all 3925
imp 576 1768
imp 3927 89
imp 3928 89
imp 303 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 2214 1577
imp 3937 3938
all 3939
all 3940
imp 123 3941
all 3942
all 3943
imp 1184 395
all 3945
imp 123 3946
imp 682 3947
all 3948
all 3949
all 3938
imp 3951 219
imp 219 3951
imp 3953 89
imp 3952 3954
imp 3955 89
imp 264 3956
all 3957
all 3958
imp 1831 1380
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 1390 1839
imp 1801 3965
imp 3966 89
imp 3964 3967
imp 3968 89
imp 3969 89
imp 1348 3970
imp 3971 89
imp 3972 89
imp 2104 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 2262 3978
imp 3979 3187
imp 3980 89
imp 3981 206
imp 2236 3982
all 3983
all 3984
imp 425 3985
all 3986
all 3987
imp 2214 2317
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 206
imp 1152 3994
all 3995
all 3996
all 3997
imp 201 89
imp 3999 219
all 4000
all 4001
all 1428
imp 4003 89
imp 1465 4004
all 4005
all 4006
all 4007
s 148
+ 4009 1
= 4010 150
imp 4011 89
all 4012
imp 4013 89
imp 123 4014
imp 1264 4015
all 4016
all 4017
all 4018
all 4019
* 17 6
= 349 4021
imp 4022 89
all 4023
imp 4024 89
imp 1465 4025
imp 682 4026
all 4027
all 4028
all 4029
= 3838 142
imp 4031 89
all 4032
imp 4033 89
imp 219 4034
imp 4034 219
imp 4036 89
imp 4035 4037
imp 4038 89
imp 1455 4039
imp 916 4040
all 4041
all 4042
all 4043
all 4044
= 162 127
imp 4046 89
all 4047
imp 4048 89
* 142 183
= 349 4050
imp 4051 89
all 4052
imp 4053 89
imp 287 206
= 2502 127
imp 4056 89
imp 2501 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 795 4062
imp 4063 89
imp 4055 4064
imp 4065 89
imp 4066 258
imp 4054 4067
imp 4049 4068
imp 795 4069
all 4070
all 4071
all 4072
all 4073
imp 3828 258
imp 4054 4075
imp 4049 4076
imp 2549 4077
imp 2262 4078
all 4079
all 4080
all 4081
all 4082
+ 1847 1
= 4084 476
imp 4085 89
all 4086
imp 4087 89
imp 4088 1976
= 1970 304
imp 4090 89
all 4091
imp 4092 89
+ 503 127
= 4094 532
v n15
= 184 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 498
all 4101
all 4102
v n13
s 4104
* 4105 5
s 4106
= 502 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 350
= 17 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
imp 4120 89
imp 4103 4121
imp 4122 89
imp 4123 89
imp 303 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
v n14
= 184 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 498
all 4138
all 4139
s 2719
* 4141 5
s 4142
= 541 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 142
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
imp 4156 89
imp 4140 4157
imp 4158 89
imp 4159 89
imp 303 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
* 59 324
= 4169 17
imp 4170 89
imp 604 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 4132 4177
imp 4178 89
imp 4179 89
imp 4095 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4093 4194
imp 4195 89
imp 4089 4196
imp 4197 89
imp 604 606
imp 569 4199
imp 531 4200
imp 477 4201
imp 4198 4202
all 4203
all 4204
all 4205
all 4206
all 4207
all 4208
all 4209
imp 634 686
imp 474 4211
all 4212
all 4213
all 4214
+ 476 350
s 4216
+ 4217 1
= 4218 350
imp 4219 89
all 4220
imp 4221 89
imp 4222 287
= 1895 4216
imp 4224 89
all 4225
imp 4226 89
+ 324 127
= 4228 2816
+ 4133 4104
= 184 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 498
all 4235
all 4236
+ 2719 478
s 4238
* 4239 5
s 4240
= 502 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 350
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 89
imp 4237 4255
imp 4256 89
imp 4257 89
imp 303 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
= 184 4104
imp 4267 89
all 4268
imp 4269 89
imp 4270 498
all 4271
all 4272
s 478
* 4274 5
s 4275
= 541 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 142
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
imp 4289 89
imp 4273 4290
imp 4291 89
imp 4292 89
imp 303 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
* 59 304
= 4302 17
imp 4303 89
imp 604 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 4309 89
imp 4266 4310
imp 4311 89
imp 4312 89
imp 4229 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4227 4327
imp 4328 89
imp 4223 4329
imp 4330 89
= 502 544
imp 4332 89
all 4333
imp 4334 89
+ 549 350
= 17 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4335 4341
imp 4342 89
imp 4343 89
imp 539 4344
imp 4345 89
imp 4346 89
imp 303 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
= 541 1849
imp 4356 89
all 4357
imp 4358 89
+ 1854 142
= 17 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
imp 4367 89
imp 2244 4368
imp 4369 89
imp 4370 89
imp 303 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
+ 532 503
= 184 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 498
all 4385
all 4386
+ 324 304
s 4388
* 4389 5
s 4390
= 349 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 127
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
imp 4404 89
imp 4387 4405
imp 4406 89
imp 4407 89
imp 303 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
* 784 5
= 4417 1
imp 4416 4418
imp 4379 4419
imp 4355 4420
imp 4331 4421
all 4422
all 4423
all 4424
all 4425
all 4426
all 4427
= 127 246
imp 4429 89
s 246
* 4431 142
= 349 4432
imp 4433 89
all 4434
imp 4435 89
= 502 142
imp 4437 89
all 4438
imp 4439 89
imp 4440 285
= 143 350
imp 4442 89
all 4443
imp 4444 89
+ 304 127
= 4446 324
= 502 4276
imp 4448 89
all 4449
imp 4450 89
+ 4281 350
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 4273 4460
imp 4461 89
imp 4462 89
imp 303 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 184 2719
imp 4472 89
all 4473
imp 4474 89
imp 4475 498
all 4476
all 4477
* 3098 5
s 4479
= 541 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 142
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
imp 4493 89
imp 4478 4494
imp 4495 89
imp 4496 89
imp 303 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
* 59 350
= 4506 17
imp 4507 89
imp 604 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 89
imp 4471 4514
imp 4515 89
imp 4516 89
imp 4447 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4445 4531
imp 4532 89
imp 4441 4533
imp 4534 89
imp 2949 1380
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 1390 2798
imp 2698 4541
imp 4542 89
imp 4540 4543
imp 4544 89
imp 4545 89
imp 1348 4546
imp 4547 89
imp 4548 89
imp 2935 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 2989 4554
imp 4555 3003
imp 4556 89
imp 4557 206
imp 4535 4558
all 4559
all 4560
imp 4436 4561
imp 216 4562
imp 1050 4563
imp 1880 4564
imp 4430 4565
imp 2262 4566
all 4567
all 4568
all 4569
all 4570
imp 648 644
all 4572
all 4573
all 4574
= 17 246
imp 4576 89
imp 648 1050
all 4578
* 4431 127
= 184 4580
imp 4581 89
all 4582
imp 4583 89
imp 1264 285
= 128 142
imp 4586 89
all 4587
imp 4588 89
+ 476 127
= 4590 304
= 502 4480
imp 4592 89
all 4593
imp 4594 89
+ 4485 350
= 17 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4595 4601
imp 4602 89
imp 4603 89
imp 4478 4604
imp 4605 89
imp 4606 89
imp 303 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
= 541 506
imp 4616 89
all 4617
imp 4618 89
+ 511 142
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 89
imp 501 4628
imp 4629 89
imp 4630 89
imp 303 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 4511
imp 4640 89
imp 4641 89
imp 4615 4642
imp 4643 89
imp 4644 89
imp 4591 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4589 4659
imp 4660 89
imp 4585 4661
imp 4662 89
imp 2052 1380
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 1390 2064
imp 2018 4669
imp 4670 89
imp 4668 4671
imp 4672 89
imp 4673 89
imp 1348 4674
imp 4675 89
imp 4676 89
imp 2037 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 3050 4682
imp 4683 3731
imp 4684 89
imp 4685 206
imp 4663 4686
all 4687
all 4688
imp 4584 4689
imp 4579 4690
imp 136 4691
imp 4577 4692
all 4693
all 4694
all 4695
= 128 2810
imp 4697 89
all 4698
imp 4699 89
= 25 18
imp 4700 4701
+ 2810 1
= 4703 127
imp 4704 89
all 4705
imp 4706 89
imp 4707 206
imp 4708 89
imp 4702 4709
imp 4710 89
imp 4711 258
all 4712
all 4713
all 4714
* 246 127
s 4716
+ 4717 1
= 4718 127
imp 4719 89
all 4720
imp 4721 89
imp 4722 285
= 128 4716
imp 4724 89
all 4725
imp 4726 89
* 246 476
= 4590 4728
* 246 478
= 184 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 498
all 4735
all 4736
* 246 503
s 4738
* 4739 5
s 4740
= 502 4741
imp 4742 89
all 4743
imp 4744 89
* 1 4741
+ 4746 350
= 17 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4745 4752
imp 4753 89
imp 4754 89
imp 4737 4755
imp 4756 89
imp 4757 89
imp 303 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 4642
imp 4767 89
imp 4768 89
imp 4729 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4727 4783
imp 4784 89
imp 4723 4785
imp 4786 89
* 246 142
s 4788
+ 4789 1
= 4790 142
imp 4791 89
all 4792
imp 4793 89
imp 4794 1347
= 143 4788
imp 4796 89
all 4797
imp 4798 89
* 246 304
= 4446 4800
* 246 2719
= 184 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 498
all 4807
all 4808
* 246 532
s 4810
* 4811 5
s 4812
= 502 4813
imp 4814 89
all 4815
imp 4816 89
* 1 4813
+ 4818 350
= 17 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
imp 4826 89
imp 4809 4827
imp 4828 89
imp 4829 89
imp 303 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
* 59 476
= 4839 17
imp 4840 89
imp 604 4841
imp 4842 89
imp 4843 89
imp 4505 4844
imp 4845 89
imp 4846 89
imp 4838 4847
imp 4848 89
imp 4849 89
imp 4801 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4799 4864
imp 4865 89
imp 4795 4866
imp 4867 89
imp 2052 380
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 390 2064
imp 2018 4874
imp 4875 89
imp 4873 4876
imp 4877 89
imp 4878 89
imp 288 4879
imp 4880 89
imp 4881 89
imp 2037 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 3050 4887
imp 4888 3731
imp 4889 89
imp 4890 206
imp 4868 4891
* 246 350
s 4893
+ 4894 1
= 4895 350
imp 4896 89
all 4897
imp 4898 89
imp 4899 285
= 1895 4893
imp 4901 89
all 4902
imp 4903 89
* 246 324
= 4228 4905
* 246 4104
= 184 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 498
all 4912
all 4913
s 4730
* 4915 5
s 4916
= 502 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 350
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 4930 89
imp 4914 4931
imp 4932 89
imp 4933 89
imp 303 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4301 4511
imp 4943 89
imp 4944 89
imp 4942 4945
imp 4946 89
imp 4947 89
imp 4906 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4904 4962
imp 4963 89
imp 4900 4964
imp 4965 89
imp 4966 4558
all 4967
= 4718 4432
imp 4969 89
all 4970
imp 4971 89
imp 4799 4724
+ 4788 1
= 4974 142
imp 4975 89
all 4976
imp 4977 89
imp 4978 206
imp 4979 89
imp 4973 4980
imp 4981 89
= 1895 5
imp 4983 89
all 4984
imp 4985 89
imp 4982 4986
all 4987
= 142 246
imp 4989 89
= 25 4893
imp 4991 89
all 4992
imp 4993 89
= 8 4788
imp 4994 4995
+ 4893 1
= 4997 17
imp 4998 89
all 4999
imp 5000 89
imp 5001 206
imp 5002 89
imp 4996 5003
imp 5004 89
= 1970 5
imp 5006 89
all 5007
imp 5008 89
imp 5005 5009
all 5010
* 4431 350
= 4790 5012
imp 5013 89
all 5014
imp 5015 89
s 4728
+ 5017 1
= 5018 127
imp 5019 89
all 5020
imp 5021 89
imp 5022 285
= 128 4728
imp 5024 89
all 5025
imp 5026 89
= 4590 4738
* 246 4133
= 184 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 498
all 5034
all 5035
s 4802
* 5037 5
s 5038
= 502 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 350
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
imp 5052 89
imp 5036 5053
imp 5054 89
imp 5055 89
imp 303 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 4642
imp 5065 89
imp 5066 89
imp 5028 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5027 5081
imp 5082 89
imp 5023 5083
imp 5084 89
+ 324 1
= 5086 51
imp 5087 89
all 5088
imp 5089 89
imp 5090 285
* 5 4104
s 5092
+ 5093 1
= 5094 330
imp 5095 89
all 5096
imp 5097 89
+ 335 5092
= 142 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 323 5106
imp 308 5107
all 5108
all 5109
imp 5110 367
imp 5111 89
imp 5112 89
imp 303 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 1380
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
= 247 324
imp 5127 89
all 5128
imp 5129 89
* 324 1
= 5131 5
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 1390 5136
imp 5130 5137
imp 5138 89
imp 5126 5139
imp 5140 89
imp 5141 89
imp 1348 5142
imp 5143 89
imp 5144 89
imp 5091 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 2709 5150
imp 2709 89
imp 5152 206
imp 5153 89
imp 5151 5154
imp 5155 89
imp 5156 206
imp 5085 5157
all 5158
all 5159
imp 5016 5160
imp 5011 5161
imp 4986 5162
imp 4990 5163
= 350 246
imp 5165 89
= 2712 5
imp 5167 89
all 5168
imp 5169 89
imp 648 5170
all 5171
* 4431 476
= 184 5173
imp 5174 89
all 5175
imp 5176 89
= 59 503
imp 5178 89
all 5179
imp 5180 89
= 1 324
imp 257 5182
imp 5181 5183
all 5184
imp 5185 89
imp 5130 5186
imp 5187 89
+ 503 1
= 5189 51
imp 5190 89
all 5191
imp 5192 89
imp 5193 285
* 5 4133
s 5195
+ 5196 1
= 5197 330
imp 5198 89
all 5199
imp 5200 89
+ 335 5195
= 142 5202
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 323 5209
imp 308 5210
all 5211
all 5212
imp 5213 367
imp 5214 89
imp 5215 89
imp 303 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 1380
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
= 247 503
imp 5230 89
all 5231
imp 5232 89
* 503 1
= 5234 5
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 1390 5239
imp 5233 5240
imp 5241 89
imp 5229 5242
imp 5243 89
imp 5244 89
imp 1348 5245
imp 5246 89
imp 5247 89
imp 5194 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5188 5253
imp 5188 89
imp 5255 206
imp 5256 89
imp 5254 5257
imp 5258 89
imp 5259 206
imp 4663 5260
all 5261
all 5262
imp 5177 5263
imp 5172 5264
imp 5009 5265
imp 5166 5266
all 5267
* 246 17
hyp
spec 4695 127 5270
spec 5268 5269 5271
spec 5164 17 5272
= 4718 4716
imp 5274 89
all 5275
imp 5276 89
spec 196 5269 5270
+ 4432 1
= 5279 4716
imp 5280 89
all 5281
imp 5282 89
+ 5012 1
= 5284 5
imp 5285 89
all 5286
imp 5287 89
= 4790 5
imp 5289 89
all 5290
imp 5291 89
imp 5288 5292
imp 5016 5293
= 4895 17
imp 5295 89
all 5296
imp 5297 89
= 4895 5
imp 5299 89
all 5300
imp 5301 89
imp 123 5302
imp 5298 5303
all 5304
s 5269
spec 140 5306 5270
spec 5305 4580 5307
spec 5294 5269 5308
mp 4972 5309 5270
* 246 4431
+ 5311 1
= 5312 4716
imp 5313 89
all 5314
imp 5315 89
= 5279 5311
imp 5317 89
all 5318
imp 5319 89
= 5284 5311
imp 5321 89
all 5322
imp 5323 89
= 5312 5
imp 5325 89
all 5326
imp 5327 89
imp 5328 5288
imp 5324 5329
+ 5173 1
= 5331 17
imp 5332 89
all 5333
imp 5334 89
= 5331 5
imp 5336 89
all 5337
imp 5338 89
imp 123 5339
imp 5335 5340
all 5341
spec 140 4580 5270
spec 5342 5311 5343
spec 5330 5269 5344
= 4580 5311
= 4432 1
imp 5347 5288
spec 125 4580 5270
spec 5348 5311 5349
* 4431 1
= 5351 5311
refl 127
law 5353
subst 2256 127 246 5270 5354
* 4431 246
= 5356 1
+ 51 51
+ 51 5358
+ 51 5359
+ 51 5360
+ 51 5361
= 1 5311
= 5311 1
* 5358 5359
= 5365 1
+ 5359 5359
= 5367 1
+ 5358 5359
+ 51 5369
= 5370 673
+ 5358 1
+ 51 673
= 5372 5373
+ 51 5
+ 5375 1
+ 51 8
= 5376 5377
all 5378
spec 23 51 5270
spec 5379 51 5380
spec 5374 5359 5381
refl 5370
law 5383
subst 5371 5369 5361 5382 5384
+ 5359 1
+ 51 5372
= 5386 5387
spec 5379 5358 5380
spec 5388 5359 5389
subst 5368 5370 5362 5385 5390
* 51 5359
+ 5392 5392
= 5393 1
+ 5359 5392
= 5395 5386
= 5392 1
* 51 51
* 51 5358
+ 5398 5399
= 5400 1
+ 51 5399
= 5402 673
= 5399 1
+ 5398 5398
= 5405 1
+ 51 5398
= 5407 673
spec 56 51 5270
refl 5407
law 5410
subst 5408 5398 51 5409 5411
+ 1 5398
= 5405 5413
refl 5405
law 5415
subst 5414 5398 51 5409 5416
subst 5406 5407 5358 5412 5417
* 51 673
+ 5398 55
= 5419 5420
* 51 8
+ 289 55
= 5422 5423
all 5424
spec 74 51 5270
spec 5425 51 5426
spec 5421 51 5427
subst 5404 5405 5358 5418 5428
refl 5402
law 5430
subst 5403 5399 5358 5429 5431
+ 1 5399
= 5400 5433
refl 5400
law 5435
subst 5434 5398 51 5409 5436
subst 5401 5402 5359 5432 5437
spec 5421 5358 5427
subst 5397 5400 5359 5438 5439
refl 5395
law 5441
subst 5396 5392 5359 5440 5442
+ 1 5392
= 5393 5444
refl 5393
law 5446
subst 5445 5392 5359 5440 5447
subst 5394 5395 5367 5443 5448
* 5358 1
+ 55 55
= 5450 5451
* 5375 1
+ 55 59
= 5453 5454
all 5455
spec 80 51 5270
spec 5456 51 5457
spec 5452 5359 5458
subst 5366 5393 5367 5449 5459
subst 5366 5367 5362 5391 5460
* 5358 4431
= 5462 5450
= 4431 1
+ 5358 51
spec 5374 51 5381
s 5358
= 1 5465
= 5465 1
+ 5358 0
s 5470
= 5471 208
add0 5358
law 5473
refl 5471
law 5475
subst 5472 5470 5358 5474 5476
addS 5358 0
law 5478
subst 5469 5471 5467 5477 5479
refl 5465
law 5481
subst 5468 5465 5467 5480 5482
= 4431 208
= 1 5358
= 5358 1
+ 51 0
s 5487
= 5488 208
add0 51
law 5490
refl 5488
law 5492
subst 5489 5487 51 5491 5493
addS 51 0
law 5495
subst 5486 5488 246 5494 5496
refl 5358
law 5498
subst 5485 5358 246 5497 5499
refl 4431
law 5501
subst 5484 246 5358 5500 5502
subst 5464 5467 5465 5483 5503
subst 5464 5465 5359 5466 5504
refl 5462
law 5506
subst 5463 4431 5359 5505 5507
* 1 4431
= 5311 5509
refl 5311
law 5511
subst 5510 246 5358 5500 5512
subst 5364 5462 5365 5508 5513
subst 5364 5365 5362 5461 5514
subst 5363 5311 5362 5515 5512
* 5359 5358
= 5517 1
+ 5358 5360
spec 5374 5360 5381
* 5358 5358
+ 5399 5521
= 5522 1
+ 5358 5521
= 5524 5372
= 5521 1
+ 5358 5358
spec 5374 5358 5381
+ 5399 5399
= 5529 1
+ 5358 5399
= 5531 5372
refl 5531
law 5533
subst 5532 5399 5358 5429 5534
= 5529 5433
refl 5529
law 5537
subst 5536 5399 5358 5429 5538
subst 5530 5531 5527 5535 5539
spec 5452 5358 5458
subst 5526 5529 5527 5540 5541
subst 5526 5527 5360 5528 5542
refl 5524
law 5544
subst 5525 5521 5360 5543 5545
+ 1 5521
= 5522 5547
refl 5522
law 5549
subst 5548 5399 5358 5429 5550
subst 5523 5524 5519 5546 5551
* 5359 1
+ 55 5450
= 5553 5554
spec 5456 5358 5457
spec 5555 5358 5556
subst 5518 5522 5519 5552 5557
subst 5518 5519 5362 5520 5558
* 5359 246
= 5560 5553
refl 5560
law 5562
subst 5561 246 5358 5500 5563
* 1 246
= 5356 5565
refl 5356
law 5567
subst 5566 4431 5359 5505 5568
subst 5357 5560 5517 5564 5569
subst 5357 5517 5362 5559 5570
subst 5357 5362 5311 5516 5571
subst 5352 246 127 5355 5572
mp 5346 5350 5573
mp 5320 5345 5574
+ 4716 1
= 5576 4716
imp 5577 89
all 5578
imp 5579 89
= 5312 4788
imp 5581 89
all 5582
imp 5583 89
= 4974 5
imp 5585 89
all 5586
imp 5587 89
imp 5588 5328
imp 5584 5589
= 5312 17
imp 5591 89
all 5592
imp 5593 89
imp 123 5328
imp 5594 5595
all 5596
spec 140 5311 5270
spec 5597 5269 5598
spec 5590 5269 5599
+ 4431 1
= 5601 127
imp 5602 89
all 5603
imp 5604 89
= 247 246
imp 5606 89
all 5607
imp 5608 89
= 5601 5
imp 5610 89
all 5611
imp 5612 89
= 5312 3559
imp 5614 89
all 5615
imp 5616 89
imp 5613 5617
imp 5609 5618
+ 5269 1
= 5620 3559
imp 5621 89
all 5622
imp 5623 89
imp 123 5624
imp 5609 5625
all 5626
= 5620 163
imp 5628 89
all 5629
imp 5630 89
imp 123 5631
imp 389 5632
all 5633
all 5634
spec 172 246 5270
spec 5635 246 5636
spec 5627 4431 5637
spec 5619 17 5638
spec 107 246 5270
mp 5609 5639 5640
mp 5605 5641 5270
mp 5316 5600 5642
= 5269 5269
= 4716 1
imp 5645 5588
spec 125 5269 5270
spec 5646 5269 5647
refl 5269
law 5649
mp 5644 5648 5650
mp 5580 5643 5651
mp 5316 5575 5652
mp 5283 5310 5653
mp 5277 5278 5654
intro 5655
mp 4430 5273 5656
mp 147 5657 5270
+ 142 142
= 143 5659
imp 5660 89
all 5661
imp 5662 89
+ 127 127
= 128 5664
imp 5663 5665
+ 5659 1
= 5667 142
imp 5668 89
all 5669
imp 5670 89
imp 5671 206
imp 5672 89
imp 5666 5673
imp 5674 89
+ 350 350
= 1895 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 5660
+ 5676 1
= 5682 350
imp 5683 89
all 5684
imp 5685 89
imp 5686 206
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 2256
+ 476 17
= 1970 5692
imp 5693 89
all 5694
imp 5695 89
= 1895 898
imp 5696 5697
+ 5692 1
= 5699 476
imp 5700 89
all 5701
imp 5702 89
imp 5703 206
imp 5704 89
imp 5698 5705
imp 5706 89
imp 5707 258
all 5708
spec 4714 127 5270
spec 5709 127 5710
spec 5691 1 5711
+ 142 5
= 5713 1
imp 4986 5714
= 8 350
imp 5716 89
all 5717
imp 5718 89
imp 5719 285
imp 5720 89
imp 5715 5721
imp 5722 89
= 4788 1
* 5358 127
* 5358 142
= 5726 1
* 51 127
+ 5728 5728
* 51 142
+ 5730 5730
= 5731 1
+ 127 5728
+ 142 5730
= 5734 143
spec 56 127 5270
refl 5733
law 5737
subst 5735 5728 127 5736 5738
+ 1 5730
= 5731 5740
refl 5729
law 5742
subst 5741 5728 127 5736 5743
subst 5732 5733 5664 5739 5744
spec 5452 127 5458
subst 5727 5729 5664 5745 5746
= 4788 3404
refl 4716
law 5749
subst 5748 246 5358 5500 5750
subst 5724 5725 5664 5747 5751
subst 5723 4716 5664 5752 5270
mp 5675 5712 5753
refl 1
law 5755
subst 258 1 127 5754 5756
subst 5009 127 1 5757 5270
intro 5758
gen 5759
mp 4988 5658 5760
mp 4972 5761 5270
spec 4968 5 5762
spec 4892 1 5763
mp 4787 5764 5270
mp 3981 5765 5270
intro 5766
intro 5767
gen 5768
gen 5769
intro 5770
intro 5771
intro 5772
gen 5773
gen 5774
intro 5775
= 13 42
imp 5777 2544
spec 46 1 5270
spec 45 5 5779
spec 5778 17 5780
mp 4702 5270 5270
intro 5782
intro 5783
mp 4710 5270 5784
intro 5785
dne 5786
= 18 18
spec 4698 5 5270
refl 18
law 5790
mp 5788 5789 5791
intro 5792
mp 4700 5787 5793
mp 4701 5781 5794
intro 5795
gen 5796
gen 5797
gen 5798
mp 4715 5776 5799
intro 5800
imp 2949 380
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 390 2798
imp 2698 5807
imp 5808 89
imp 5806 5809
imp 5810 89
imp 5811 89
imp 288 5812
imp 5813 89
imp 5814 89
imp 2935 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 2989 5820
imp 5821 3003
imp 5822 89
imp 5823 206
imp 378 2054
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 2019 396
imp 389 5830
imp 5831 89
imp 5829 5832
imp 5833 89
imp 5834 89
imp 2038 5835
imp 5836 89
imp 5837 89
imp 286 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 280 5843
imp 5844 414
imp 5845 89
imp 5846 206
all 5847
imp 265 5848
spec 420 5 5270
spec 5849 142 5850
mp 3087 5851 5270
spec 5824 1 5852
mp 4685 5853 5270
mp 206 5270 5854
intro 5855
imp 4589 89
imp 2052 432
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 438 2064
imp 2018 5863
imp 5864 89
imp 5862 5865
imp 5866 89
imp 5867 89
imp 430 5868
imp 5869 89
imp 5870 89
imp 2037 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 3050 5876
imp 5877 3731
imp 5878 89
imp 2949 432
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 438 2798
imp 2698 5885
imp 5886 89
imp 5884 5887
imp 5888 89
imp 5889 89
imp 430 5890
imp 5891 89
imp 5892 89
imp 2935 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 2989 5898
imp 5899 3003
imp 5900 89
imp 5901 206
spec 464 142 5270
spec 5902 1 5903
imp 4440 206
imp 4505 610
imp 5906 89
imp 5907 89
imp 4471 5908
imp 5909 89
imp 5910 89
imp 4447 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 4445 5925
imp 5926 89
imp 5905 5927
imp 5928 89
imp 5929 206
= 502 5
imp 5931 89
all 5932
imp 5933 89
+ 577 1
= 5935 17
imp 5936 89
all 5937
imp 5938 89
imp 5939 206
= 25 476
imp 5941 89
all 5942
imp 5943 89
= 475 503
= 502 4143
imp 5946 89
all 5947
imp 5948 89
+ 4148 350
= 17 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5949 5955
imp 5956 89
imp 5957 89
imp 4140 5958
imp 5959 89
imp 5960 89
imp 303 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 613
imp 5970 89
imp 5971 89
imp 5945 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5944 5986
imp 5987 89
imp 5940 5988
imp 5989 89
imp 5990 206
all 5991
imp 5934 5992
spec 642 127 5270
spec 5993 17 5994
mp 1264 5995 5270
spec 5930 5 5996
mp 4663 5997 5270
subst 3368 5 0 5998 5270
mp 5879 5904 5999
intro 6000
imp 1050 89
imp 6002 1443
spec 427 17 5270
spec 6003 127 6004
mp 5857 6005 5270
mp 1264 6001 6006
mp 206 5270 6007
intro 6008
imp 4445 4586
= 1895 142
imp 6011 89
all 6012
imp 6013 89
imp 6014 206
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 89
all 6019
imp 5944 5716
= 1970 17
imp 6022 89
all 6023
imp 6024 89
imp 6025 206
imp 6026 89
imp 6021 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
spec 652 127 5270
spec 6032 17 6033
imp 2788 380
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 5809
imp 6040 89
imp 6041 89
imp 1901 6042
imp 6043 89
imp 6044 89
imp 2774 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 2989 6050
imp 6051 2998
imp 6052 89
imp 4440 1347
imp 4471 4847
imp 6055 89
imp 6056 89
imp 4447 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 4445 6071
imp 6072 89
imp 6054 6073
imp 6074 89
= 5935 350
imp 6076 89
all 6077
imp 6078 89
imp 6079 287
= 1895 476
imp 6081 89
all 6082
imp 6083 89
= 4228 503
imp 5969 4310
imp 6086 89
imp 6087 89
imp 6085 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6084 6102
imp 6103 89
imp 6080 6104
imp 6105 89
imp 5121 2054
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 2019 5136
imp 5130 6112
imp 6113 89
imp 6111 6114
imp 6115 89
imp 6116 89
imp 2038 6117
imp 6118 89
imp 6119 89
imp 5091 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 2709 6125
imp 6126 5154
imp 6127 89
imp 6128 206
imp 6106 6129
imp 4088 285
imp 4168 4511
imp 6132 89
imp 6133 89
imp 4132 6134
imp 6135 89
imp 6136 89
imp 4095 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 4093 6151
imp 6152 89
imp 6131 6153
imp 6154 89
imp 6155 5260
all 6156
= 502 5173
imp 6158 89
all 6159
imp 6160 89
= 1970 142
imp 6162 89
all 6163
imp 6164 89
= 476 246
imp 6166 89
= 2712 350
imp 6168 89
all 6169
imp 6170 89
* 4431 304
= 5935 6172
imp 6173 89
all 6174
imp 6175 89
+ 542 1
= 6177 304
imp 6178 89
all 6179
imp 6180 89
imp 6181 285
= 2712 324
imp 6183 89
all 6184
imp 6185 89
+ 532 127
= 6187 478
v n16
= 184 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 498
all 6194
all 6195
s 4133
* 6197 5
s 6198
= 502 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 350
= 17 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
imp 6212 89
imp 6196 6213
imp 6214 89
imp 6215 89
imp 303 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
= 541 4107
imp 6225 89
all 6226
imp 6227 89
+ 4112 142
= 17 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6228 6234
imp 6235 89
imp 6236 89
imp 4103 6237
imp 6238 89
imp 6239 89
imp 303 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 4511
imp 6249 89
imp 6250 89
imp 6224 6251
imp 6252 89
imp 6253 89
imp 6188 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6186 6268
imp 6269 89
imp 6182 6270
imp 6271 89
= 59 532
imp 6273 89
all 6274
imp 6275 89
= 1 503
imp 257 6277
imp 6276 6278
all 6279
imp 6280 89
imp 5233 6281
imp 6282 89
+ 532 1
= 6284 51
imp 6285 89
all 6286
imp 6287 89
imp 6288 285
* 5 4096
s 6290
+ 6291 1
= 6292 330
imp 6293 89
all 6294
imp 6295 89
+ 335 6290
= 142 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 323 6304
imp 308 6305
all 6306
all 6307
imp 6308 367
imp 6309 89
imp 6310 89
imp 303 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 1380
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
= 247 532
imp 6325 89
all 6326
imp 6327 89
* 532 1
= 6329 5
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 1390 6334
imp 6328 6335
imp 6336 89
imp 6324 6337
imp 6338 89
imp 6339 89
imp 1348 6340
imp 6341 89
imp 6342 89
imp 6289 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6283 6348
imp 6283 89
imp 6350 206
imp 6351 89
imp 6349 6352
imp 6353 89
imp 6354 206
imp 6272 6355
all 6356
all 6357
imp 6176 6358
imp 4442 6359
imp 5170 6360
imp 6171 6361
imp 6167 6362
imp 2709 6363
= 304 246
imp 6365 89
= 5086 17
imp 6367 89
all 6368
imp 6369 89
= 5086 5
imp 6371 89
all 6372
imp 6373 89
= 8 476
* 4431 324
= 4084 6376
imp 6377 89
all 6378
imp 6379 89
+ 504 1
= 6381 142
imp 6382 89
all 6383
imp 6384 89
imp 6385 285
= 143 503
imp 6387 89
all 6388
imp 6389 89
= 4446 2719
v n17
= 184 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 498
all 6397
all 6398
s 4096
* 6400 5
s 6401
= 502 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 350
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
imp 6415 89
imp 6399 6416
imp 6417 89
imp 6418 89
imp 303 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 4514
imp 6428 89
imp 6429 89
imp 6391 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6390 6444
imp 6445 89
imp 6386 6446
imp 6447 89
= 59 478
imp 6449 89
all 6450
imp 6451 89
= 1 532
imp 257 6453
imp 6452 6454
all 6455
imp 6456 89
imp 6328 6457
imp 6458 89
+ 478 1
= 6460 51
imp 6461 89
all 6462
imp 6463 89
imp 6464 285
* 5 6189
s 6466
+ 6467 1
= 6468 330
imp 6469 89
all 6470
imp 6471 89
+ 335 6466
= 142 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6472 6478
imp 6479 89
imp 323 6480
imp 308 6481
all 6482
all 6483
imp 6484 367
imp 6485 89
imp 6486 89
imp 303 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 1380
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
= 247 478
imp 6501 89
all 6502
imp 6503 89
* 478 1
= 6505 5
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 1390 6510
imp 6504 6511
imp 6512 89
imp 6500 6513
imp 6514 89
imp 6515 89
imp 1348 6516
imp 6517 89
imp 6518 89
imp 6465 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6459 6524
imp 6459 89
imp 6526 206
imp 6527 89
imp 6525 6528
imp 6529 89
imp 6530 206
imp 6448 6531
all 6532
all 6533
imp 6380 6534
imp 6375 6535
imp 6374 6536
imp 6370 6537
imp 6366 6538
imp 5188 6539
all 6540
= 324 246
imp 6542 89
= 5189 17
imp 6544 89
all 6545
imp 6546 89
= 5189 5
imp 6548 89
all 6549
imp 6550 89
* 4431 503
= 349 6552
imp 6553 89
all 6554
imp 6555 89
= 59 2719
imp 6557 89
all 6558
imp 6559 89
= 1 478
imp 257 6561
imp 6560 6562
all 6563
imp 6564 89
imp 6504 6565
imp 6566 89
+ 2719 1
= 6568 51
imp 6569 89
all 6570
imp 6571 89
imp 6572 285
* 5 6392
s 6574
+ 6575 1
= 6576 330
imp 6577 89
all 6578
imp 6579 89
+ 335 6574
= 142 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 323 6588
imp 308 6589
all 6590
all 6591
imp 6592 367
imp 6593 89
imp 6594 89
imp 303 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 1380
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
= 247 2719
imp 6609 89
all 6610
imp 6611 89
* 2719 1
= 6613 5
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 1390 6618
imp 6612 6619
imp 6620 89
imp 6608 6621
imp 6622 89
imp 6623 89
imp 1348 6624
imp 6625 89
imp 6626 89
imp 6573 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6567 6632
imp 6567 89
imp 6634 206
imp 6635 89
imp 6633 6636
imp 6637 89
imp 6638 206
imp 4535 6639
all 6640
all 6641
imp 6556 6642
imp 216 6643
imp 6551 6644
imp 6547 6645
imp 6543 6646
imp 6283 6647
all 6648
all 6649
spec 4570 350 5270
spec 6650 142 6651
spec 6541 127 6652
spec 6364 1 6653
mp 2989 6654 5270
mp 5166 6655 5270
mp 6165 6656 5270
imp 6084 4442
= 1970 350
imp 6659 89
all 6660
imp 6661 89
imp 6662 206
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 5170
spec 6667 1 5270
mp 6018 6668 5270
mp 5009 6657 6669
imp 6666 6658
= 25 304
imp 6672 89
all 6673
imp 6674 89
imp 6675 6375
= 2712 17
imp 6677 89
all 6678
imp 6679 89
imp 6680 206
imp 6681 89
imp 6676 6682
imp 6683 89
imp 6684 6676
all 6685
spec 4574 142 5270
spec 6686 127 6687
spec 6671 1 6688
mp 6018 6689 5270
mp 4445 6690 5270
mp 4586 6670 6691
mp 6161 6692 5270
spec 6157 17 6693
spec 6130 5 6694
mp 6075 6695 5270
mp 6053 6696 5270
mp 285 5270 6697
intro 6698
gen 6699
mp 6020 6034 6700
intro 6701
dne 6702
mp 206 5270 6703
intro 6704
mp 5857 6009 6705
intro 6706
dne 6707
mp 206 5270 6708
intro 6709
mp 3087 5856 6710
intro 6711
dne 6712
intro 6713
intro 6714
gen 6715
gen 6716
intro 6717
intro 6718
intro 6719
intro 6720
gen 6721
gen 6722
gen 6723
mp 4696 5801 6724
intro 6725
mp 644 5270 5270
intro 6727
intro 6728
mp 647 5270 6729
intro 6730
dne 6731
mp 474 6732 5270
intro 6733
intro 6734
gen 6735
gen 6736
gen 6737
mp 4575 6726 6738
intro 6739
imp 3043 89
all 6741
spec 1228 142 5270
imp 6495 2054
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 2019 6510
imp 6504 6749
imp 6750 89
imp 6748 6751
imp 6752 89
imp 6753 89
imp 2038 6754
imp 6755 89
imp 6756 89
imp 6465 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6459 6762
imp 6763 6528
imp 6764 89
imp 6765 89
all 6766
imp 378 2915
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 2711 396
imp 389 6773
imp 6774 89
imp 6772 6775
imp 6776 89
imp 6777 89
imp 3522 6778
imp 6779 89
imp 6780 89
imp 286 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 280 6786
imp 6787 414
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
spec 1419 17 5270
spec 6792 324 6793
imp 6603 2054
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 2019 6618
imp 6612 6800
imp 6801 89
imp 6799 6802
imp 6803 89
imp 6804 89
imp 2038 6805
imp 6806 89
imp 6807 89
imp 6573 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6567 6813
imp 6814 6636
imp 6815 89
imp 6816 89
all 6817
spec 6792 503 6793
= 59 4104
imp 6820 89
all 6821
imp 6822 89
= 1 2719
imp 257 6824
imp 6823 6825
all 6826
imp 6827 89
imp 6612 6828
imp 6829 89
+ 4104 1
= 6831 51
imp 6832 89
all 6833
imp 6834 89
imp 6835 285
v n18
* 5 6837
s 6838
+ 6839 1
= 6840 330
imp 6841 89
all 6842
imp 6843 89
+ 335 6838
= 142 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6844 6850
imp 6851 89
imp 323 6852
imp 308 6853
all 6854
all 6855
imp 6856 367
imp 6857 89
imp 6858 89
imp 303 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 2054
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
= 247 4104
imp 6873 89
all 6874
imp 6875 89
* 4104 1
= 6877 5
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 2019 6882
imp 6876 6883
imp 6884 89
imp 6872 6885
imp 6886 89
imp 6887 89
imp 2038 6888
imp 6889 89
imp 6890 89
imp 6836 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6830 6896
imp 6830 89
imp 6898 206
imp 6899 89
imp 6897 6900
imp 6901 89
imp 6902 89
all 6903
spec 6792 532 6793
= 476 0
= 59 4133
imp 6907 89
all 6908
imp 6909 89
= 1 4104
imp 257 6911
imp 6910 6912
all 6913
imp 6914 89
imp 6876 6915
imp 6916 89
+ 4133 1
= 6918 51
imp 6919 89
all 6920
imp 6921 89
imp 6922 285
* 503 350
= 6924 0
imp 6925 285
v n19
* 5 6927
s 6928
+ 6929 1
= 6930 330
imp 6931 89
all 6932
imp 6933 89
+ 335 6928
= 142 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
imp 323 6942
imp 308 6943
all 6944
all 6945
imp 6946 367
imp 6947 89
imp 6948 89
imp 303 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
* 532 476
= 64 6958
imp 6959 89
imp 6957 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
= 247 4133
imp 6966 89
all 6967
imp 6968 89
imp 6925 89
* 4133 1
= 6971 5
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6970 6976
imp 6969 6977
imp 6978 89
imp 6965 6979
imp 6980 89
imp 6981 89
imp 6926 6982
imp 6983 89
imp 6984 89
imp 6923 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6917 6990
imp 6917 89
imp 6992 206
imp 6993 89
imp 6991 6994
imp 6995 89
imp 6996 89
all 6997
= 6958 0
imp 6999 285
* 478 304
= 64 7001
imp 7002 89
imp 378 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 6999 89
imp 7009 396
imp 389 7010
imp 7011 89
imp 7008 7012
imp 7013 89
imp 7014 89
imp 7000 7015
imp 7016 89
imp 7017 89
imp 286 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 280 7023
imp 7024 414
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
* 304 127
spec 1419 7030 5270
spec 7029 478 7031
= 304 0
= 6460 2719
imp 7034 89
all 7035
imp 7036 89
= 5086 0
imp 7038 89
all 7039
imp 7040 89
spec 1424 304 5270
+ 324 246
+ 7043 1
+ 0 246
= 7044 7045
imp 7046 89
all 7047
imp 7048 89
+ 503 5
+ 7050 1
+ 0 5
= 7051 7052
imp 7053 89
all 7054
imp 7055 89
= 5189 0
imp 7057 89
all 7058
imp 7059 89
imp 7056 7060
+ 532 5
+ 7062 1
= 7063 18
imp 7064 89
all 7065
imp 7066 89
= 6284 17
imp 7068 89
all 7069
imp 7070 89
imp 7067 7071
all 7072
spec 181 304 5270
spec 7073 0 7074
spec 7061 246 7075
= 7044 7043
imp 7077 89
all 7078
imp 7079 89
+ 503 246
+ 7081 1
= 7082 7081
imp 7083 89
all 7084
imp 7085 89
= 7082 5
imp 7087 89
all 7088
imp 7089 89
imp 7090 7090
imp 7086 7091
+ 532 246
+ 7093 1
= 7094 17
imp 7095 89
all 7096
imp 7097 89
= 7094 5
imp 7099 89
all 7100
imp 7101 89
imp 123 7102
imp 7098 7103
all 7104
+ 304 246
spec 140 7106 5270
spec 7105 7106 7107
spec 7092 7045 7108
= 7106 7106
= 7043 1
imp 7111 7090
spec 125 7106 5270
spec 7112 7106 7113
refl 7106
law 7115
mp 7110 7114 7116
mp 7080 7109 7117
= 247 7045
imp 7119 89
all 7120
imp 7121 89
= 7044 246
imp 7123 89
all 7124
imp 7125 89
= 7082 246
imp 7127 89
all 7128
imp 7129 89
imp 251 7090
imp 7130 7131
spec 7105 246 7107
spec 7132 7045 7133
= 7106 246
spec 7112 246 7113
+ 304 18
+ 324 2810
= 7138 1
= 349 6402
imp 7140 89
all 7141
imp 7142 89
+ 6407 127
= 17 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7143 7149
imp 7150 89
imp 7151 89
imp 6399 7152
imp 7153 89
imp 7154 89
imp 303 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
= 59 4096
imp 7164 89
all 7165
imp 7166 89
= 1 4133
imp 257 7168
imp 7167 7169
all 7170
imp 7171 89
imp 6969 7172
imp 7173 89
+ 4096 1
= 7175 51
imp 7176 89
all 7177
imp 7178 89
imp 7179 2710
imp 285 2710
v n20
* 5 7182
s 7183
+ 7184 1
= 7185 330
imp 7186 89
all 7187
imp 7188 89
+ 335 7183
= 142 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
imp 323 7197
imp 482 7198
all 7199
all 7200
= 349 506
imp 7202 89
all 7203
imp 7204 89
+ 511 127
= 17 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
imp 7213 89
imp 7201 7214
imp 7215 89
imp 7216 89
imp 303 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 1495
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
= 247 4096
imp 7231 89
all 7232
imp 7233 89
* 4096 1
= 7235 5
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 1501 7240
imp 7234 7241
imp 7242 89
imp 7230 7243
imp 7244 89
imp 7245 89
imp 7181 7246
imp 7247 89
imp 7248 89
imp 7180 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7174 7254
imp 7174 89
imp 7256 1976
imp 7257 89
imp 7255 7258
imp 7259 89
imp 7260 89
imp 7163 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
+ 4141 1
* 4104 4431
= 7267 7268
imp 7269 89
all 7270
imp 7271 89
* 4104 246
+ 7273 1
= 7274 2719
imp 7275 89
all 7276
imp 7277 89
= 5601 4104
imp 7279 89
all 7280
imp 7281 89
= 5601 4133
imp 7283 89
all 7284
imp 7285 89
* 4133 246
+ 7287 1
= 7288 4104
imp 7289 89
all 7290
imp 7291 89
+ 4105 1
* 4133 4431
= 7293 7294
imp 7295 89
all 7296
imp 7297 89
= 184 6837
imp 7299 89
all 7300
imp 7301 89
imp 7302 498
all 7303
all 7304
s 6189
* 7306 5
s 7307
= 349 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 127
= 17 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
imp 7321 89
imp 7305 7322
imp 7323 89
imp 7324 89
imp 303 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
= 59 6189
imp 7334 89
all 7335
imp 7336 89
= 1 4096
imp 257 7338
imp 7337 7339
all 7340
imp 7341 89
imp 7234 7342
imp 7343 89
+ 6189 1
= 7345 51
imp 7346 89
all 7347
imp 7348 89
imp 7349 1347
v n21
* 5 7351
s 7352
+ 7353 1
= 7354 330
imp 7355 89
all 7356
imp 7357 89
+ 335 7352
= 142 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 323 7366
imp 573 7367
all 7368
all 7369
imp 7370 593
imp 7371 89
imp 7372 89
imp 303 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 1495
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
= 247 6189
imp 7387 89
all 7388
imp 7389 89
* 6189 1
= 7391 5
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 1501 7396
imp 7390 7397
imp 7398 89
imp 7386 7399
imp 7400 89
imp 7401 89
imp 1479 7402
imp 7403 89
imp 7404 89
imp 7350 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7344 7410
imp 7344 89
imp 7412 285
imp 7413 89
imp 7411 7414
imp 7415 89
imp 7416 89
imp 7333 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
= 1 246
imp 7422 7423
imp 7298 7424
imp 7292 7425
imp 7286 7426
imp 7174 7427
* 4096 17
+ 7429 1
= 7430 4133
imp 7431 89
all 7432
imp 7433 89
+ 6197 1
* 4096 183
= 7435 7436
imp 7437 89
all 7438
imp 7439 89
= 184 6927
imp 7441 89
all 7442
imp 7443 89
imp 7444 498
all 7445
all 7446
s 6392
* 7448 5
s 7449
= 349 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 127
= 17 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
imp 7463 89
imp 7447 7464
imp 7465 89
imp 7466 89
imp 303 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
= 59 6392
imp 7476 89
all 7477
imp 7478 89
= 1 6189
imp 257 7480
imp 7479 7481
all 7482
imp 7483 89
imp 7390 7484
imp 7485 89
+ 6392 1
= 7487 51
imp 7488 89
all 7489
imp 7490 89
imp 7491 1347
v n22
* 5 7493
s 7494
+ 7495 1
= 7496 330
imp 7497 89
all 7498
imp 7499 89
+ 335 7494
= 142 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 7500 7506
imp 7507 89
imp 323 7508
imp 573 7509
all 7510
all 7511
imp 7512 593
imp 7513 89
imp 7514 89
imp 303 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 1495
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
= 247 6392
imp 7529 89
all 7530
imp 7531 89
* 6392 1
= 7533 5
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 1501 7538
imp 7532 7539
imp 7540 89
imp 7528 7541
imp 7542 89
imp 7543 89
imp 1479 7544
imp 7545 89
imp 7546 89
imp 7492 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7486 7552
imp 7486 89
imp 7554 285
imp 7555 89
imp 7553 7556
imp 7557 89
imp 7558 89
imp 7475 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7564 258
imp 7440 7565
imp 7434 7566
imp 4100 7567
imp 7344 7568
all 7569
* 6189 17
+ 7571 1
= 7572 127
imp 7573 89
all 7574
imp 7575 89
* 6189 183
= 349 7577
imp 7578 89
all 7579
imp 7580 89
= 59 6837
imp 7582 89
all 7583
imp 7584 89
= 1 6392
imp 257 7586
imp 7585 7587
all 7588
imp 7589 89
imp 7532 7590
imp 7591 89
+ 6837 1
= 7593 51
imp 7594 89
all 7595
imp 7596 89
imp 7597 1347
v n23
* 5 7599
s 7600
+ 7601 1
= 7602 330
imp 7603 89
all 7604
imp 7605 89
+ 335 7600
= 142 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7606 7612
imp 7613 89
imp 323 7614
imp 573 7615
all 7616
all 7617
imp 7618 593
imp 7619 89
imp 7620 89
imp 303 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 1495
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
= 247 6837
imp 7635 89
all 7636
imp 7637 89
* 6837 1
= 7639 5
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 1501 7644
imp 7638 7645
imp 7646 89
imp 7634 7647
imp 7648 89
imp 7649 89
imp 1479 7650
imp 7651 89
imp 7652 89
imp 7598 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7592 7658
imp 7592 89
imp 7660 285
imp 7661 89
imp 7659 7662
imp 7663 89
imp 7664 89
imp 604 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 258
imp 7581 7671
imp 7576 7672
imp 6193 7673
imp 7486 7674
all 7675
all 7676
spec 4082 2719 5270
spec 7677 478 7678
spec 7570 246 7679
spec 7428 127 7680
mp 6917 7681 5270
= 6831 246
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
= 6918 5
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
= 7 4133
imp 7693 89
all 7694
imp 7695 89
imp 7692 7696
spec 427 2719 5270
spec 7697 246 7698
= 2719 246
= 8 4133
imp 7701 89
all 7702
imp 7703 89
= 4104 1
imp 7704 7705
imp 7691 7706
spec 229 2719 5270
spec 7707 246 7708
mp 7686 7709 5270
mp 6876 5270 5270
intro 7711
intro 7712
mp 6916 5270 7713
intro 7714
dne 7715
mp 6876 7710 7716
mp 7700 5270 7717
intro 7718
mp 7687 7699 7719
mp 7282 7682 7720
+ 4104 4104
+ 7722 1
= 7723 2719
imp 7724 89
all 7725
imp 7726 89
= 7274 7722
imp 7728 89
all 7729
imp 7730 89
+ 4133 4133
= 7288 7732
imp 7733 89
all 7734
imp 7735 89
+ 7732 1
= 7737 5
imp 7738 89
all 7739
imp 7740 89
= 7288 5
imp 7742 89
all 7743
imp 7744 89
imp 7741 7745
imp 7736 7746
* 4096 246
+ 7748 1
= 7749 17
imp 7750 89
all 7751
imp 7752 89
= 7749 5
imp 7754 89
all 7755
imp 7756 89
imp 123 7757
imp 7753 7758
all 7759
+ 2719 2719
* 2719 246
spec 140 7762 5270
spec 7760 7761 7763
spec 7747 478 7764
= 7762 7761
= 7273 1
imp 7767 7745
spec 125 7762 5270
spec 7768 7761 7769
* 2719 5358
* 4104 5358
= 7772 1
* 2719 51
+ 7774 7774
* 4104 51
+ 7776 7776
= 7777 1
+ 2719 7774
+ 4104 7776
= 7780 6831
spec 53 2719 5270
refl 7779
law 7783
subst 7781 7774 2719 7782 7784
+ 1 7776
= 7777 7786
refl 7775
law 7788
subst 7787 7774 2719 7782 7789
subst 7778 7779 7761 7785 7790
* 4104 673
+ 7776 6877
= 7792 7793
* 4133 8
* 4133 5
+ 7796 6971
= 7795 7797
all 7798
spec 74 2719 5270
spec 7799 51 7800
spec 7794 51 7801
subst 7773 7775 7761 7791 7802
= 7273 6877
refl 7762
law 7805
subst 7804 246 5358 5500 7806
subst 7767 7771 7761 7803 7807
mp 7766 7770 7808
mp 7731 7765 7809
+ 478 532
+ 7811 1
= 7812 2719
imp 7813 89
all 7814
imp 7815 89
= 7723 7811
imp 7817 89
all 7818
imp 7819 89
= 7737 4238
imp 7821 89
all 7822
imp 7823 89
+ 4238 1
= 7825 5
imp 7826 89
all 7827
imp 7828 89
imp 7829 7741
imp 7824 7830
+ 4096 4096
+ 7832 1
= 7833 17
imp 7834 89
all 7835
imp 7836 89
= 7833 5
imp 7838 89
all 7839
imp 7840 89
imp 123 7841
imp 7837 7842
all 7843
spec 140 7761 5270
spec 7844 4380 7845
spec 7831 478 7846
= 6831 532
imp 7848 89
all 7849
imp 7850 89
= 6831 478
imp 7852 89
all 7853
imp 7854 89
= 6918 2719
imp 7856 89
all 7857
imp 7858 89
+ 2719 5
= 7737 7860
imp 7861 89
all 7862
imp 7863 89
imp 7691 7864
imp 7859 7865
= 7175 4104
imp 7867 89
all 7868
imp 7869 89
+ 4096 17
+ 7871 1
+ 4104 5
= 7872 7873
imp 7874 89
all 7875
imp 7876 89
imp 123 7877
imp 7870 7878
all 7879
= 7345 127
imp 7881 89
all 7882
imp 7883 89
+ 6189 17
+ 7885 1
= 7886 150
imp 7887 89
all 7888
imp 7889 89
imp 123 7890
imp 7884 7891
all 7892
all 7893
spec 159 2719 5270
spec 7894 532 7895
spec 7880 2719 7896
spec 7866 503 7897
mp 7855 7898 5270
mp 7851 7899 5270
mp 7820 7847 7900
= 4380 478
= 7811 1
imp 7903 7829
spec 125 4380 5270
spec 7904 478 7905
mp 7902 7906 5270
mp 7816 7901 7907
mp 7727 7810 7908
mp 7278 7721 7909
= 7293 5
imp 7911 89
all 7912
imp 7913 89
* 4431 2719
* 2719 4431
* 4431 4104
= 7917 1
+ 2719 7761
= 1 7268
= 7268 1
* 2719 5359
* 4104 5359
= 7923 1
+ 7774 7771
+ 7776 7772
= 7926 1
+ 2719 7771
+ 4104 7772
= 7929 6831
refl 7928
law 7931
subst 7930 7771 7761 7803 7932
+ 1 7772
= 7926 7934
refl 7925
law 7936
subst 7935 7774 2719 7782 7937
subst 7927 7928 7919 7933 7938
spec 7794 5358 7801
subst 7924 7925 7919 7939 7940
= 7268 6877
refl 7916
law 7943
subst 7942 4431 5359 5505 7944
subst 7921 7922 7919 7941 7945
subst 7920 7916 7919 7946 7944
* 5359 2719
* 5359 4104
= 7949 1
* 51 2719
* 5358 2719
+ 7951 7952
* 51 4104
* 5358 4104
+ 7954 7955
= 7956 1
+ 2719 7952
+ 4104 7955
= 7959 6831
= 7955 1
+ 7951 7951
+ 7954 7954
= 7963 1
+ 2719 7951
+ 4104 7954
= 7966 6831
spec 56 2719 5270
refl 7965
law 7969
subst 7967 7951 2719 7968 7970
+ 1 7954
= 7963 7972
refl 7962
law 7974
subst 7973 7951 2719 7968 7975
subst 7964 7965 7761 7971 7976
spec 5452 2719 5458
subst 7961 7962 7761 7977 7978
refl 7958
law 7980
subst 7960 7952 7761 7979 7981
+ 1 7955
= 7956 7983
refl 7953
law 7985
subst 7984 7951 2719 7968 7986
subst 7957 7958 7919 7982 7987
spec 5555 2719 5556
subst 7950 7953 7919 7988 7989
* 1 4104
= 7917 7991
refl 7915
law 7993
subst 7992 4431 5359 5505 7994
subst 7918 7948 7919 7990 7995
subst 7918 7919 7916 7947 7996
subst 7914 7915 7916 7997 5270
mp 7272 7910 7998
= 6381 6199
imp 8000 89
all 8001
imp 8002 89
+ 6204 503
= 17 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8003 8009
imp 8010 89
imp 8011 89
imp 6196 8012
imp 8013 89
imp 8014 89
imp 303 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 6922 1976
imp 7033 1976
imp 536 6943
all 8026
all 8027
imp 8028 3032
imp 8029 89
imp 8030 89
imp 303 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
= 64 324
imp 8040 89
imp 8039 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 7033 89
imp 8047 6976
imp 6969 8048
imp 8049 89
imp 8046 8050
imp 8051 89
imp 8052 89
imp 8025 8053
imp 8054 89
imp 8055 89
imp 8024 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 6917 8061
imp 6992 287
imp 8063 89
imp 8062 8064
imp 8065 89
imp 8066 89
imp 8023 8067
imp 8068 89
spec 7264 476 5270
mp 8023 5270 5270
mp 8066 8071 5270
intro 8072
mp 8069 8070 8073
intro 8074
mp 7266 7999 8075
= 142 1
+ 5 127
= 8078 1
+ 304 5
+ 8080 17
+ 324 17
+ 8082 127
= 8083 1
+ 17 304
+ 5 8085
= 1 7138
+ 5 17
+ 304 8088
+ 17 127
+ 324 8090
= 8091 1
+ 304 17
+ 5 8093
+ 17 4228
= 8095 25
+ 1 324
= 5086 8097
spec 15 304 5270
spec 8098 17 8099
refl 8094
law 8101
subst 8096 8093 8085 8100 8102
+ 324 25
+ 17 5086
= 8104 8105
+ 503 8
+ 5 5189
= 8107 8108
all 8109
spec 34 304 5270
spec 8110 5 8111
spec 8106 17 8112
subst 8092 8094 8086 8103 8113
= 7138 5086
= 128 3539
spec 15 17 5270
spec 8116 5 8117
refl 7137
law 8119
subst 8115 18 8088 8118 8120
subst 7139 8089 8086 8114 8121
subst 8087 7137 8086 8122 8120
+ 5 304
+ 8124 17
+ 17 324
+ 8126 127
= 8127 1
+ 8126 1
= 8129 8105
+ 127 8
= 174 8131
all 8132
spec 23 5 5270
spec 8133 304 8134
spec 8130 17 8135
subst 8128 8094 8086 8103 8136
= 8083 3539
spec 8098 5 8099
refl 8081
law 8140
subst 8138 8080 8124 8139 8141
subst 8084 8125 8086 8137 8142
subst 8084 8086 7137 8123 8143
= 8078 3539
imp 6922 1347
imp 573 6943
all 8147
all 8148
imp 8149 593
imp 8150 89
imp 8151 89
imp 303 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 2915
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 2711 6976
imp 6969 8166
imp 8167 89
imp 8165 8168
imp 8169 89
imp 8170 89
imp 2913 8171
imp 8172 89
imp 8173 89
imp 8146 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 6917 8179
imp 6992 285
imp 8181 89
imp 8180 8182
imp 8183 89
= 324 0
imp 6922 8185
= 503 0
imp 8187 8185
imp 4137 6943
all 8189
all 8190
= 349 4143
imp 8192 89
all 8193
imp 8194 89
+ 4148 127
= 17 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8195 8201
imp 8202 89
imp 8203 89
imp 8191 8204
imp 8205 89
imp 8206 89
imp 303 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
= 64 532
imp 8216 89
imp 8215 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8187 89
imp 8223 6976
imp 6969 8224
imp 8225 89
imp 8222 8226
imp 8227 89
imp 8228 89
imp 8188 8229
imp 8230 89
imp 8231 89
imp 8186 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 6917 8237
imp 6992 7033
imp 8239 89
imp 8238 8240
imp 8241 89
imp 7179 1347
imp 6999 1347
imp 573 7198
all 8245
all 8246
imp 8247 593
imp 8248 89
imp 8249 89
imp 303 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 7003
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 7009 7240
imp 7234 8264
imp 8265 89
imp 8263 8266
imp 8267 89
imp 8268 89
imp 8244 8269
imp 8270 89
imp 8271 89
imp 8243 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 7174 8277
imp 7256 285
imp 8279 89
imp 8278 8280
imp 8281 89
imp 7179 8187
= 532 0
imp 8284 8187
imp 4100 7198
all 8286
all 8287
= 349 4107
imp 8289 89
all 8290
imp 8291 89
+ 4112 127
= 17 8293
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 8292 8298
imp 8299 89
imp 8300 89
imp 8288 8301
imp 8302 89
imp 8303 89
imp 303 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
= 64 478
imp 8313 89
imp 8312 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8284 89
imp 8320 7240
imp 7234 8321
imp 8322 89
imp 8319 8323
imp 8324 89
imp 8325 89
imp 8285 8326
imp 8327 89
imp 8328 89
imp 8283 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 7174 8334
imp 7256 8185
imp 8336 89
imp 8335 8337
imp 8338 89
imp 7179 285
imp 6906 285
imp 308 7198
all 8342
all 8343
imp 8344 367
imp 8345 89
imp 8346 89
imp 303 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
= 64 304
imp 8356 89
imp 8355 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 6906 89
imp 8363 7240
imp 7234 8364
imp 8365 89
imp 8362 8366
imp 8367 89
imp 8368 89
imp 8341 8369
imp 8370 89
imp 8371 89
imp 8340 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 7174 8377
imp 7256 206
imp 8379 89
imp 8378 8380
imp 8381 89
= 5 5086
imp 8382 8383
imp 8339 8384
imp 8282 8385
imp 7349 287
= 7001 0
imp 8388 287
imp 1843 7367
all 8390
all 8391
imp 8392 1863
imp 8393 89
imp 8394 89
imp 303 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
* 2719 324
= 64 8404
imp 8405 89
imp 8403 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8388 89
imp 8412 7396
imp 7390 8413
imp 8414 89
imp 8411 8415
imp 8416 89
imp 8417 89
imp 8389 8418
imp 8419 89
imp 8420 89
imp 8387 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 7344 8426
imp 7412 1347
imp 8428 89
imp 8427 8429
imp 8430 89
= 478 0
imp 8432 1347
= 64 2719
imp 8434 89
imp 7381 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8432 89
imp 8441 7396
imp 7390 8442
imp 8443 89
imp 8440 8444
imp 8445 89
imp 8446 89
imp 8433 8447
imp 8448 89
imp 8449 89
imp 7350 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 7344 8455
imp 8456 7414
imp 8457 89
imp 7349 285
imp 7033 285
imp 308 7367
all 8461
all 8462
imp 8463 367
imp 8464 89
imp 8465 89
imp 303 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 8041
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8047 7396
imp 7390 8480
imp 8481 89
imp 8479 8482
imp 8483 89
imp 8484 89
imp 8460 8485
imp 8486 89
imp 8487 89
imp 8459 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 7344 8493
imp 7412 206
imp 8495 89
imp 8494 8496
imp 8497 89
imp 8498 2966
imp 8458 8499
imp 8431 8500
all 8501
imp 7491 287
= 8404 0
imp 8504 287
imp 1843 7509
all 8506
all 8507
imp 8508 1863
imp 8509 89
imp 8510 89
imp 303 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
* 4104 503
= 64 8520
imp 8521 89
imp 8519 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8504 89
imp 8528 7538
imp 7532 8529
imp 8530 89
imp 8527 8531
imp 8532 89
imp 8533 89
imp 8505 8534
imp 8535 89
imp 8536 89
imp 8503 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 7486 8542
imp 7554 1347
imp 8544 89
imp 8543 8545
imp 8546 89
= 2719 0
imp 8548 1347
= 64 4104
imp 8550 89
imp 7523 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8548 89
imp 8557 7538
imp 7532 8558
imp 8559 89
imp 8556 8560
imp 8561 89
imp 8562 89
imp 8549 8563
imp 8564 89
imp 8565 89
imp 7492 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 7486 8571
imp 8572 7556
imp 8573 89
imp 7491 285
imp 8185 285
imp 308 7509
all 8577
all 8578
imp 8579 367
imp 8580 89
imp 8581 89
imp 303 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
= 64 503
imp 8591 89
imp 8590 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8185 89
imp 8598 7538
imp 7532 8599
imp 8600 89
imp 8597 8601
imp 8602 89
imp 8603 89
imp 8576 8604
imp 8605 89
imp 8606 89
imp 8575 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 7486 8612
imp 7554 206
imp 8614 89
imp 8613 8615
imp 8616 89
imp 8617 2966
imp 8574 8618
imp 8547 8619
all 8620
all 8621
imp 7597 287
* 4104 142
= 8624 0
imp 8625 287
imp 1843 7615
all 8627
all 8628
imp 8629 1863
imp 8630 89
imp 8631 89
imp 303 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
* 4133 350
= 64 8641
imp 8642 89
imp 8640 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8625 89
imp 8649 7644
imp 7638 8650
imp 8651 89
imp 8648 8652
imp 8653 89
imp 8654 89
imp 8626 8655
imp 8656 89
imp 8657 89
imp 8623 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 7592 8663
imp 7660 1347
imp 8665 89
imp 8664 8666
imp 8667 89
= 4104 0
imp 8669 1347
= 64 4133
imp 8671 89
imp 7629 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8669 89
imp 8678 7644
imp 7638 8679
imp 8680 89
imp 8677 8681
imp 8682 89
imp 8683 89
imp 8670 8684
imp 8685 89
imp 8686 89
imp 7598 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 7592 8692
imp 8693 7662
imp 8694 89
imp 7597 285
imp 308 7615
all 8697
all 8698
imp 8699 367
imp 8700 89
imp 8701 89
imp 303 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 2054
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 2019 7644
imp 7638 8716
imp 8717 89
imp 8715 8718
imp 8719 89
imp 8720 89
imp 2038 8721
imp 8722 89
imp 8723 89
imp 8696 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 7592 8729
imp 7660 206
imp 8731 89
imp 8730 8732
imp 8733 89
imp 8734 2966
imp 8695 8735
imp 8668 8736
all 8737
all 8738
all 8739
imp 207 8740
imp 8223 8741
= 59 6927
imp 8743 89
all 8744
imp 8745 89
= 1 6837
imp 257 8747
imp 8746 8748
all 8749
imp 8750 89
imp 7638 8751
imp 8752 89
+ 6927 1
= 8754 51
imp 8755 89
all 8756
imp 8757 89
imp 8758 287
v n24
* 5 8760
s 8761
+ 8762 1
= 8763 330
imp 8764 89
all 8765
imp 8766 89
+ 335 8761
= 142 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8767 8773
imp 8774 89
imp 323 8775
imp 1843 8776
all 8777
all 8778
imp 8779 1863
imp 8780 89
imp 8781 89
imp 303 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 2893
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
= 247 6927
imp 8796 89
all 8797
imp 8798 89
* 6927 1
= 8800 5
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 2862 8805
imp 8799 8806
imp 8807 89
imp 8795 8808
imp 8809 89
imp 8810 89
imp 2891 8811
imp 8812 89
imp 8813 89
imp 8759 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8753 8819
imp 8753 89
imp 8821 1347
imp 8822 89
imp 8820 8823
imp 8824 89
imp 8758 1347
imp 573 8776
all 8827
all 8828
imp 8829 593
imp 8830 89
imp 8831 89
imp 303 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 2915
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 2711 8805
imp 8799 8846
imp 8847 89
imp 8845 8848
imp 8849 89
imp 8850 89
imp 2913 8851
imp 8852 89
imp 8853 89
imp 8826 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8753 8859
imp 8821 285
imp 8861 89
imp 8860 8862
imp 8863 89
imp 8758 285
imp 308 8776
all 8866
all 8867
imp 8868 367
imp 8869 89
imp 8870 89
imp 303 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 2054
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 2019 8805
imp 8799 8885
imp 8886 89
imp 8884 8887
imp 8888 89
imp 8889 89
imp 2038 8890
imp 8891 89
imp 8892 89
imp 8865 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8753 8898
imp 8821 206
imp 8900 89
imp 8899 8901
imp 8902 89
imp 8903 2966
imp 8864 8904
imp 8825 8905
all 8906
all 8907
all 8908
imp 207 8909
imp 1501 8910
all 8911
spec 3015 2719 5270
spec 8912 324 8913
spec 8742 142 8914
= 0 324
= 673 503
imp 8917 89
all 8918
imp 8919 89
= 0 1
imp 8921 89
imp 686 8922
spec 204 0 5270
spec 8923 324 8924
= 7267 478
imp 8926 89
all 8927
imp 8928 89
imp 8929 8185
+ 4133 127
= 8931 4096
= 184 7182
imp 8933 89
all 8934
imp 8935 89
imp 8936 498
all 8937
all 8938
s 6837
* 8940 5
s 8941
= 502 8942
imp 8943 89
all 8944
imp 8945 89
* 1 8942
+ 8947 350
= 17 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8946 8953
imp 8954 89
imp 8955 89
imp 8939 8956
imp 8957 89
imp 8958 89
imp 303 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
= 541 7450
imp 8968 89
all 8969
imp 8970 89
+ 7455 142
= 17 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8971 8977
imp 8978 89
imp 8979 89
imp 7447 8980
imp 8981 89
imp 8982 89
imp 303 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
* 59 2719
= 8992 17
imp 8993 89
imp 604 8994
imp 8995 89
imp 8996 89
imp 8991 8997
imp 8998 89
imp 8999 89
imp 8967 9000
imp 9001 89
imp 9002 89
imp 8932 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 7037 9017
imp 9018 89
imp 8930 9019
imp 9020 89
= 6568 4104
imp 9022 89
all 9023
imp 9024 89
= 7293 2719
imp 9026 89
all 9027
imp 9028 89
imp 9029 206
+ 4096 127
= 9031 6189
= 184 7351
imp 9033 89
all 9034
imp 9035 89
imp 9036 498
all 9037
all 9038
s 6927
* 9040 5
s 9041
= 502 9042
imp 9043 89
all 9044
imp 9045 89
* 1 9042
+ 9047 350
= 17 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9046 9053
imp 9054 89
imp 9055 89
imp 9039 9056
imp 9057 89
imp 9058 89
imp 303 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
= 541 8942
imp 9068 89
all 9069
imp 9070 89
+ 8947 142
= 17 9072
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 9071 9077
imp 9078 89
imp 9079 89
imp 8939 9080
imp 9081 89
imp 9082 89
imp 303 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 610
imp 9092 89
imp 9093 89
imp 9067 9094
imp 9095 89
imp 9096 89
imp 9032 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9025 9111
imp 9112 89
imp 9030 9113
imp 9114 89
imp 9115 686
imp 9025 9116
= 25 4133
imp 9118 89
all 9119
imp 9120 89
= 7435 17
imp 9122 89
all 9123
imp 9124 89
imp 9125 206
= 475 6392
= 184 7493
imp 9128 89
all 9129
imp 9130 89
imp 9131 498
all 9132
all 9133
s 7182
* 9135 5
s 9136
= 502 9137
imp 9138 89
all 9139
imp 9140 89
* 1 9137
+ 9142 350
= 17 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9141 9148
imp 9149 89
imp 9150 89
imp 9134 9151
imp 9152 89
imp 9153 89
imp 303 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 613
imp 9163 89
imp 9164 89
imp 9127 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9121 9179
imp 9180 89
imp 9126 9181
imp 9182 89
imp 9183 686
imp 9121 9184
all 9185
spec 4214 478 5270
spec 9186 532 9187
spec 9117 324 9188
mp 7037 9189 5270
mp 9021 9190 5270
mp 8920 8925 9191
refl 324
law 9193
subst 6277 324 0 5270 9194
mp 8916 9192 9195
intro 9196
mp 8598 8915 9197
= 0 142
= 673 350
imp 9200 89
all 9201
imp 9202 89
spec 8923 142 8924
= 4084 4143
imp 9205 89
all 9206
imp 9207 89
+ 4148 304
= 17 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9208 9214
imp 9215 89
imp 9216 89
imp 4140 9217
imp 9218 89
imp 9219 89
imp 303 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 4103 8301
imp 9229 89
imp 9230 89
imp 303 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 686
spec 3018 503 5270
spec 9240 142 9241
mp 9228 9242 5270
mp 9203 9204 9243
refl 142
law 9245
subst 3044 142 0 5270 9246
mp 9199 9244 9247
intro 9248
mp 2019 9198 9249
spec 8622 1 9250
spec 8502 304 9251
spec 8386 5 9252
mp 6996 9253 5270
mp 8242 9254 5270
mp 8184 9255 5270
refl 42
law 9257
subst 8145 1 8080 9256 9258
subst 8079 8081 7137 8144 9259
imp 6922 287
imp 6906 287
imp 1843 6943
all 9263
all 9264
imp 9265 1863
imp 9266 89
imp 9267 89
imp 303 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 8357
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 8363 6976
imp 6969 9282
imp 9283 89
imp 9281 9284
imp 9285 89
imp 9286 89
imp 9262 9287
imp 9288 89
imp 9289 89
imp 9261 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 6917 9295
imp 6992 1347
imp 9297 89
imp 9296 9298
imp 9299 89
* 6924 476
= 9301 0
imp 9302 1976
* 6958 304
= 64 9304
imp 9305 89
imp 8039 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9302 89
imp 9312 6976
imp 6969 9313
imp 9314 89
imp 9311 9315
imp 9316 89
imp 9317 89
imp 9303 9318
imp 9319 89
imp 9320 89
imp 8024 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 6917 9326
imp 9327 8064
imp 9328 89
= 9304 0
imp 9330 2710
* 7001 324
= 64 9332
imp 9333 89
imp 7225 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9330 89
imp 9340 7240
imp 7234 9341
imp 9342 89
imp 9339 9343
imp 9344 89
imp 9345 89
imp 9331 9346
imp 9347 89
imp 9348 89
imp 7180 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 7174 9354
imp 9355 7258
imp 9356 89
imp 8355 8041
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 8047 7240
imp 7234 9363
imp 9364 89
imp 9362 9365
imp 9366 89
imp 9367 89
imp 8460 9368
imp 9369 89
imp 9370 89
imp 8340 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 7174 9376
imp 9377 8380
imp 9378 89
= 142 8
imp 9379 9380
imp 8282 9381
imp 9357 9382
imp 7349 6906
= 9332 0
imp 9385 6906
imp 4475 7367
all 9387
all 9388
= 349 4480
imp 9390 89
all 9391
imp 9392 89
+ 4485 127
= 17 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9393 9399
imp 9400 89
imp 9401 89
imp 9389 9402
imp 9403 89
imp 9404 89
imp 303 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
* 8404 503
= 64 9414
imp 9415 89
imp 9413 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9385 89
imp 9422 7396
imp 7390 9423
imp 9424 89
imp 9421 9425
imp 9426 89
imp 9427 89
imp 9386 9428
imp 9429 89
imp 9430 89
imp 9384 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 7344 9436
imp 7412 2710
imp 9438 89
imp 9437 9439
imp 9440 89
imp 8388 1347
imp 7381 8406
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 8415
imp 9448 89
imp 9449 89
imp 9442 9450
imp 9451 89
imp 9452 89
imp 7350 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 7344 9458
imp 9459 7414
imp 9460 89
imp 8474 8592
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 8598 7396
imp 7390 9467
imp 9468 89
imp 9466 9469
imp 9470 89
imp 9471 89
imp 8576 9472
imp 9473 89
imp 9474 89
imp 8459 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 7344 9480
imp 9481 8496
imp 9482 89
= 350 8
imp 9483 9484
imp 9461 9485
imp 9441 9486
all 9487
= 9414 0
imp 9489 287
* 8520 532
= 64 9491
imp 9492 89
imp 8519 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9489 89
imp 9499 7538
imp 7532 9500
imp 9501 89
imp 9498 9502
imp 9503 89
imp 9504 89
imp 9490 9505
imp 9506 89
imp 9507 89
imp 8503 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 7486 9513
imp 9514 8545
imp 9515 89
imp 8504 1347
imp 7523 8522
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 8531
imp 9523 89
imp 9524 89
imp 9517 9525
imp 9526 89
imp 9527 89
imp 7492 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 7486 9533
imp 9534 7556
imp 9535 89
imp 8187 285
imp 8590 8217
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 8223 7538
imp 7532 9543
imp 9544 89
imp 9542 9545
imp 9546 89
imp 9547 89
imp 9537 9548
imp 9549 89
imp 9550 89
imp 8575 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 7486 9556
imp 9557 8615
imp 9558 89
imp 9559 2966
imp 9536 9560
imp 9516 9561
all 9562
all 9563
* 324 142
= 9565 0
imp 9566 89
* 8520 142
= 9568 0
imp 9569 287
* 4133 532
* 9571 350
= 64 9572
imp 9573 89
imp 8640 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9569 89
imp 9580 7644
imp 7638 9581
imp 9582 89
imp 9579 9583
imp 9584 89
imp 9585 89
imp 9570 9586
imp 9587 89
imp 9588 89
imp 8623 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 7592 9594
imp 9595 8666
imp 9596 89
= 8520 0
imp 9598 1347
= 64 9571
imp 9600 89
imp 7629 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9598 89
imp 9607 7644
imp 7638 9608
imp 9609 89
imp 9606 9610
imp 9611 89
imp 9612 89
imp 9599 9613
imp 9614 89
imp 9615 89
imp 7598 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 7592 9621
imp 9622 7662
imp 9623 89
imp 9624 8735
imp 9597 9625
all 9626
all 9627
all 9628
imp 207 9629
imp 6970 9630
spec 8912 9565 8913
spec 9631 350 9632
= 0 9565
= 673 6924
imp 9635 89
all 9636
imp 9637 89
spec 8923 9565 8924
= 673 532
imp 9640 89
all 9641
imp 9642 89
* 532 5
= 673 9644
imp 9645 89
all 9646
imp 9647 89
imp 686 9648
imp 9643 9649
spec 693 324 5270
spec 9650 142 9651
mp 8920 9652 9191
mp 9203 9653 9243
mp 9638 9639 9654
= 1 6924
refl 9565
law 9657
subst 9656 9565 0 5270 9658
mp 9634 9655 9659
intro 9660
mp 9567 9633 9661
= 0 350
= 673 476
imp 9664 89
all 9665
imp 9666 89
spec 8923 350 8924
= 6177 4107
imp 9669 89
all 9670
imp 9671 89
+ 4112 324
= 17 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
imp 9680 89
imp 4103 9681
imp 9682 89
imp 9683 89
imp 303 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
= 349 6199
imp 9693 89
all 9694
imp 9695 89
+ 6204 127
= 17 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9696 9702
imp 9703 89
imp 9704 89
imp 6196 9705
imp 9706 89
imp 9707 89
imp 303 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 686
spec 3018 532 5270
spec 9717 350 9718
mp 9692 9719 5270
mp 9667 9668 9720
refl 350
law 9722
subst 2983 350 0 5270 9723
mp 9663 9721 9724
intro 9725
mp 2711 9662 9726
spec 9564 127 9727
spec 9488 1 9728
spec 9383 17 9729
* 9565 350
= 1 9301
+ 4133 4096
= 184 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 498
all 9738
all 9739
+ 2719 4104
s 9741
* 9742 5
s 9743
= 6381 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 503
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
imp 9757 89
imp 9740 9758
imp 9759 89
imp 9760 89
imp 303 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
+ 532 478
s 9770
+ 9771 1
= 9772 478
imp 9773 89
all 9774
imp 9775 89
imp 9776 8185
= 6460 9770
imp 9778 89
all 9779
imp 9780 89
+ 4104 4133
= 8931 9782
+ 6837 6927
= 184 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 498
all 9789
all 9790
+ 6189 6392
s 9792
* 9793 5
s 9794
= 502 9795
imp 9796 89
all 9797
imp 9798 89
* 1 9795
+ 9800 350
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9799 9806
imp 9807 89
imp 9808 89
imp 9791 9809
imp 9810 89
imp 9811 89
imp 303 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 9000
imp 9821 89
imp 9822 89
imp 9783 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9781 9837
imp 9838 89
imp 9777 9839
imp 9840 89
+ 478 2719
s 9842
+ 9843 1
= 9844 2719
imp 9845 89
all 9846
imp 9847 89
imp 9848 8187
= 6568 9842
imp 9850 89
all 9851
imp 9852 89
= 9031 9733
+ 6927 7182
= 184 9855
imp 9856 89
all 9857
imp 9858 89
imp 9859 498
all 9860
all 9861
+ 6392 6837
s 9863
* 9864 5
s 9865
= 502 9866
imp 9867 89
all 9868
imp 9869 89
* 1 9866
+ 9871 350
= 17 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9870 9877
imp 9878 89
imp 9879 89
imp 9862 9880
imp 9881 89
imp 9882 89
imp 303 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
* 59 4104
= 9892 17
imp 9893 89
imp 604 9894
imp 9895 89
imp 9896 89
imp 9091 9897
imp 9898 89
imp 9899 89
imp 9891 9900
imp 9901 89
imp 9902 89
imp 9854 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9853 9917
imp 9918 89
imp 9849 9919
imp 9920 89
+ 4096 6189
= 184 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 498
all 9927
all 9928
s 9782
* 9930 5
s 9931
= 349 9932
imp 9933 89
all 9934
imp 9935 89
* 1 9932
+ 9937 127
= 17 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9936 9943
imp 9944 89
imp 9945 89
imp 9929 9946
imp 9947 89
imp 9948 89
imp 303 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
= 9301 1
imp 9957 9958
imp 8023 9959
imp 9692 9960
imp 9921 9961
+ 9742 1
= 9963 4104
imp 9964 89
all 9965
imp 9966 89
imp 9967 8284
= 6831 9741
imp 9969 89
all 9970
imp 9971 89
+ 6189 127
= 9973 9922
+ 7182 7351
= 184 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 498
all 9980
all 9981
s 9784
* 9983 5
s 9984
= 502 9985
imp 9986 89
all 9987
imp 9988 89
* 1 9985
+ 9990 350
= 17 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9989 9996
imp 9997 89
imp 9998 89
imp 9982 9999
imp 10000 89
imp 10001 89
imp 303 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
= 541 9042
imp 10011 89
all 10012
imp 10013 89
+ 9047 142
= 17 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10014 10020
imp 10021 89
imp 10022 89
imp 9039 10023
imp 10024 89
imp 10025 89
imp 303 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
* 59 4133
= 10035 17
imp 10036 89
imp 604 10037
imp 10038 89
imp 10039 89
imp 10034 10040
imp 10041 89
imp 10042 89
imp 10010 10043
imp 10044 89
imp 10045 89
imp 9974 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 9972 10060
imp 10061 89
imp 9968 10062
imp 10063 89
= 541 6402
imp 10065 89
all 10066
imp 10067 89
+ 6407 142
= 17 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 10068 10074
imp 10075 89
imp 10076 89
imp 6399 10077
imp 10078 89
imp 10079 89
imp 303 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
= 184 9792
imp 10089 89
all 10090
imp 10091 89
imp 10092 498
all 10093
all 10094
s 9733
* 10096 5
s 10097
= 349 10098
imp 10099 89
all 10100
imp 10101 89
* 1 10098
+ 10103 127
= 17 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10102 10109
imp 10110 89
imp 10111 89
imp 10095 10112
imp 10113 89
imp 10114 89
imp 303 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
* 6958 5
= 10124 1
imp 10123 10125
imp 10088 10126
imp 8023 10127
imp 10064 10128
all 10129
+ 9930 1
= 10131 4133
imp 10132 89
all 10133
imp 10134 89
imp 10135 8432
= 6918 9782
imp 10137 89
all 10138
imp 10139 89
+ 6392 127
= 10141 9792
+ 7351 7493
= 184 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 498
all 10148
all 10149
s 9855
* 10151 5
s 10152
= 502 10153
imp 10154 89
all 10155
imp 10156 89
* 1 10153
+ 10158 350
= 17 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10157 10164
imp 10165 89
imp 10166 89
imp 10150 10167
imp 10168 89
imp 10169 89
imp 303 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
= 541 9137
imp 10179 89
all 10180
imp 10181 89
+ 9142 142
= 17 10183
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 10182 10188
imp 10189 89
imp 10190 89
imp 9134 10191
imp 10192 89
imp 10193 89
imp 303 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
* 59 4096
= 10203 17
imp 10204 89
imp 604 10205
imp 10206 89
imp 10207 89
imp 10202 10208
imp 10209 89
imp 10210 89
imp 10178 10211
imp 10212 89
imp 10213 89
imp 10142 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10140 10228
imp 10229 89
imp 10136 10230
imp 10231 89
= 541 7308
imp 10233 89
all 10234
imp 10235 89
+ 7313 142
= 17 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10236 10242
imp 10243 89
imp 10244 89
imp 7305 10245
imp 10246 89
imp 10247 89
imp 303 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
= 184 9863
imp 10257 89
all 10258
imp 10259 89
imp 10260 498
all 10261
all 10262
s 9922
* 10264 5
s 10265
= 349 10266
imp 10267 89
all 10268
imp 10269 89
* 1 10266
+ 10271 127
= 17 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 10270 10277
imp 10278 89
imp 10279 89
imp 10263 10280
imp 10281 89
imp 10282 89
imp 303 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
* 478 17
* 10292 5
= 10293 1
imp 10291 10294
imp 10256 10295
imp 6427 10296
imp 10232 10297
all 10298
all 10299
+ 10096 1
= 10301 4096
imp 10302 89
all 10303
imp 10304 89
imp 10305 287
= 7175 9733
imp 10307 89
all 10308
imp 10309 89
+ 6837 127
= 10311 9863
+ 7493 7599
= 184 10313
imp 10314 89
all 10315
imp 10316 89
imp 10317 498
all 10318
all 10319
s 9975
* 10321 5
s 10322
= 502 10323
imp 10324 89
all 10325
imp 10326 89
* 1 10323
+ 10328 350
= 17 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10327 10334
imp 10335 89
imp 10336 89
imp 10320 10337
imp 10338 89
imp 10339 89
imp 303 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
= 184 7599
imp 10349 89
all 10350
imp 10351 89
imp 10352 498
all 10353
all 10354
s 7351
* 10356 5
s 10357
= 541 10358
imp 10359 89
all 10360
imp 10361 89
* 1 10358
+ 10363 142
= 17 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10362 10369
imp 10370 89
imp 10371 89
imp 10355 10372
imp 10373 89
imp 10374 89
imp 303 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 4307
imp 10384 89
imp 10385 89
imp 10348 10386
imp 10387 89
imp 10388 89
imp 10312 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10310 10403
imp 10404 89
imp 10306 10405
imp 10406 89
= 502 7308
imp 10408 89
all 10409
imp 10410 89
+ 7313 350
= 17 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
imp 10419 89
imp 7305 10420
imp 10421 89
imp 10422 89
imp 303 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
= 349 9795
imp 10432 89
all 10433
imp 10434 89
+ 9800 127
= 17 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10435 10441
imp 10442 89
imp 10443 89
imp 9791 10444
imp 10445 89
imp 10446 89
imp 303 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 4418
imp 8991 10456
imp 10431 10457
imp 10407 10458
all 10459
all 10460
all 10461
+ 4096 350
s 10463
+ 10464 1
= 10465 350
imp 10466 89
all 10467
imp 10468 89
imp 10469 287
= 1895 10463
imp 10471 89
all 10472
imp 10473 89
+ 6837 324
= 4228 10475
+ 7599 4104
= 184 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 498
all 10482
all 10483
+ 7351 478
s 10485
* 10486 5
s 10487
= 502 10488
imp 10489 89
all 10490
imp 10491 89
* 1 10488
+ 10493 350
= 17 10494
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
imp 10492 10499
imp 10500 89
imp 10501 89
imp 10484 10502
imp 10503 89
imp 10504 89
imp 303 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 4310
imp 10514 89
imp 10515 89
imp 10476 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10474 10530
imp 10531 89
imp 10470 10532
imp 10533 89
= 502 7450
imp 10535 89
all 10536
imp 10537 89
+ 7455 350
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10538 10544
imp 10545 89
imp 10546 89
imp 7447 10547
imp 10548 89
imp 10549 89
imp 303 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
+ 6927 503
= 184 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 498
all 10564
all 10565
+ 6392 304
s 10567
* 10568 5
s 10569
= 349 10570
imp 10571 89
all 10572
imp 10573 89
* 1 10570
+ 10575 127
= 17 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10574 10581
imp 10582 89
imp 10583 89
imp 10566 10584
imp 10585 89
imp 10586 89
imp 303 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 4418
imp 4379 10596
imp 10558 10597
imp 10534 10598
all 10599
all 10600
all 10601
all 10602
spec 4427 503 5270
spec 10603 532 10604
spec 10462 324 10605
spec 10300 142 10606
spec 10130 350 10607
spec 9962 476 10608
= 7 2719
imp 10610 89
all 10611
imp 10612 89
imp 10613 8187
= 6568 5
imp 10615 89
all 10616
imp 10617 89
= 9031 142
= 502 1849
imp 10620 89
all 10621
imp 10622 89
+ 1854 350
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 10631 89
imp 2244 10632
imp 10633 89
imp 10634 89
imp 303 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 9900
imp 10644 89
imp 10645 89
imp 10619 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10618 10660
imp 10661 89
imp 10614 10662
imp 10663 89
+ 503 532
= 2719 1
+ 1 478
= 6460 10667
spec 15 532 5270
spec 10668 503 10669
= 1 7811
refl 4380
law 10672
subst 10671 4380 478 5270 10673
subst 10666 4380 10665 10670 10674
subst 10664 478 10665 10675 5270
mp 9841 10609 10676
mp 9228 10677 5270
mp 9692 10678 5270
imp 934 498
all 10680
all 10681
+ 3098 1
* 348 5
s 10684
= 10683 10685
imp 10686 89
all 10687
imp 10688 89
* 1 10685
+ 10690 532
= 17 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10689 10696
imp 10697 89
imp 10698 89
imp 10682 10699
imp 10700 89
imp 10701 89
imp 303 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
subst 10710 478 10665 10675 5270
mp 9769 10679 10711
refl 9731
law 10713
subst 9732 9731 476 10712 10714
subst 7260 476 9731 10715 5270
mp 9329 9730 10716
mp 6996 10717 5270
mp 9300 10718 5270
subst 8077 42 7137 9260 10719
subst 2256 127 7137 10720 5354
subst 7139 127 246 8076 10721
+ 324 42
= 7043 10723
imp 7179 1976
imp 536 7198
all 10726
all 10727
imp 10728 3032
imp 10729 89
imp 10730 89
imp 303 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 1495
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 7243
imp 10745 89
imp 10746 89
imp 3052 10747
imp 10748 89
imp 10749 89
imp 10725 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 7174 10755
imp 7256 287
imp 10757 89
imp 10756 10758
imp 10759 89
imp 10760 89
imp 9716 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
+ 4274 1
= 10767 7273
imp 10768 89
all 10769
imp 10770 89
+ 7776 1
= 10772 478
imp 10773 89
all 10774
imp 10775 89
* 4133 51
+ 10777 1
= 10778 2719
imp 10779 89
all 10780
imp 10781 89
= 7267 7287
imp 10783 89
all 10784
imp 10785 89
imp 7163 7417
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 256
imp 10786 10792
imp 10782 10793
imp 6969 10794
imp 7174 10795
= 7430 4104
imp 10797 89
all 10798
imp 10799 89
= 7293 7436
imp 10801 89
all 10802
imp 10803 89
imp 7333 7559
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 258
imp 10804 10810
imp 10800 10811
imp 4100 10812
imp 7344 10813
all 10814
spec 7677 532 7678
spec 10815 51 10816
spec 10796 17 10817
mp 6917 10818 5270
mp 6876 10819 7716
= 10772 4104
imp 10821 89
all 10822
imp 10823 89
= 10778 4133
imp 10825 89
all 10826
imp 10827 89
= 10778 5
imp 10829 89
all 10830
imp 10831 89
imp 7691 10832
imp 10828 10833
* 4096 51
+ 10835 1
= 10836 17
imp 10837 89
all 10838
imp 10839 89
= 10836 5
imp 10841 89
all 10842
imp 10843 89
imp 123 10844
imp 10840 10845
all 10846
spec 140 7774 5270
spec 10847 2719 10848
spec 10834 532 10849
= 7774 2719
= 7776 1
imp 10852 10832
spec 125 7774 5270
spec 10853 2719 10854
mp 10851 10855 7782
mp 10824 10850 10856
= 6460 478
imp 10858 89
all 10859
imp 10860 89
imp 10618 7691
imp 7859 10862
= 7175 17
imp 10864 89
all 10865
imp 10866 89
= 7175 5
imp 10868 89
all 10869
imp 10870 89
imp 123 10871
imp 10867 10872
all 10873
spec 140 2719 5270
spec 10874 532 10875
spec 10863 532 10876
mp 7855 10877 5270
= 532 532
= 478 1
imp 10880 10618
spec 125 532 5270
spec 10881 532 10882
refl 532
law 10884
mp 10879 10883 10885
mp 10861 10878 10886
mp 7855 10857 10887
mp 10776 10820 10888
= 7267 5
imp 10890 89
all 10891
imp 10892 89
= 4907 1
= 1 7273
subst 10895 7762 7761 7808 7806
= 4907 7991
refl 4802
law 10898
subst 10897 246 5358 5500 10899
subst 10894 7952 7761 7979 10900
subst 10894 7761 7762 10896 10901
+ 4907 1
= 10903 478
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
+ 5029 1
= 10909 5
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
= 7 5029
imp 10915 89
all 10916
imp 10917 89
imp 10914 10918
spec 427 4802 5270
spec 10919 532 10920
= 7267 2719
imp 10922 89
all 10923
imp 10924 89
spec 196 478 5270
+ 7917 1
= 10927 2719
imp 10928 89
all 10929
imp 10930 89
= 7267 7917
imp 10932 89
all 10933
imp 10934 89
* 4431 4133
= 7293 10936
imp 10937 89
all 10938
imp 10939 89
+ 10936 1
= 10941 5
imp 10942 89
all 10943
imp 10944 89
imp 10945 7914
imp 10940 10946
= 7435 5
imp 10948 89
all 10949
imp 10950 89
imp 123 10951
imp 9125 10952
all 10953
spec 140 4274 5270
spec 10954 7915 10955
spec 10947 478 10956
mp 10935 10957 5270
+ 4907 4104
+ 10959 1
= 10960 2719
imp 10961 89
all 10962
imp 10963 89
= 10927 10959
imp 10965 89
all 10966
imp 10967 89
+ 5029 4133
= 10941 10969
imp 10970 89
all 10971
imp 10972 89
+ 10969 1
= 10974 5
imp 10975 89
all 10976
imp 10977 89
imp 10978 10945
imp 10973 10979
* 4431 4096
+ 10981 1
= 10982 17
imp 10983 89
all 10984
imp 10985 89
= 10982 5
imp 10987 89
all 10988
imp 10989 89
imp 123 10990
imp 10986 10991
all 10992
+ 4802 2719
spec 140 7915 5270
spec 10993 10994 10995
spec 10980 478 10996
= 7915 10994
imp 7918 10945
spec 125 7915 5270
spec 10999 10994 11000
= 1 10959
= 10959 1
+ 7761 2719
+ 4104 6831
= 7723 11005
+ 4133 5
+ 11007 1
+ 4133 8
= 11008 11009
all 11010
spec 23 2719 5270
spec 11011 2719 11012
spec 11006 2719 11013
+ 1 4104
= 10959 11015
refl 10994
law 11017
subst 11016 4802 7761 10901 11018
subst 11003 11004 7919 11014 11019
subst 11002 10994 7919 11020 11018
subst 7918 7919 10994 11021 7996
mp 10998 11001 11022
mp 10968 10997 11023
= 10960 7811
imp 11025 89
all 11026
imp 11027 89
= 10974 4238
imp 11029 89
all 11030
imp 11031 89
imp 7829 10978
imp 11032 11033
* 246 4096
+ 11035 4096
+ 11036 1
= 11037 17
imp 11038 89
all 11039
imp 11040 89
= 11037 5
imp 11042 89
all 11043
imp 11044 89
imp 123 11045
imp 11041 11046
all 11047
spec 140 10994 5270
spec 11048 4380 11049
spec 11034 478 11050
= 10909 2719
imp 11052 89
all 11053
imp 11054 89
= 10974 7860
imp 11056 89
all 11057
imp 11058 89
imp 7691 11059
imp 11055 11060
+ 11035 1
= 11062 4104
imp 11063 89
all 11064
imp 11065 89
+ 11035 17
+ 11067 1
= 11068 7873
imp 11069 89
all 11070
imp 11071 89
imp 123 11072
imp 11066 11073
all 11074
* 246 6189
+ 11076 1
= 11077 127
imp 11078 89
all 11079
imp 11080 89
+ 11076 17
+ 11082 1
= 11083 150
imp 11084 89
all 11085
imp 11086 89
imp 123 11087
imp 11081 11088
all 11089
all 11090
spec 159 4802 5270
spec 11091 532 11092
spec 11075 2719 11093
spec 11061 503 11094
mp 10907 11095 5270
mp 7851 11096 5270
mp 11028 11051 11097
mp 7816 11098 7907
mp 10964 11024 11099
mp 10931 10958 11100
mp 10925 10926 11101
intro 11102
mp 10908 10921 11103
subst 10893 4802 7762 10902 11104
mp 10771 10889 11105
imp 9300 89
imp 9692 11107
imp 11108 89
spec 10764 350 5270
mp 9692 5270 5270
mp 9300 11111 5270
intro 11112
mp 11109 11110 11113
intro 11114
mp 10766 11106 11115
refl 17
law 11117
subst 1471 17 51 11116 11118
+ 324 673
= 7043 11120
imp 7179 287
imp 1843 7198
all 11123
all 11124
imp 11125 1863
imp 11126 89
imp 11127 89
imp 303 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 1495
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 7243
imp 11142 89
imp 11143 89
imp 2264 11144
imp 11145 89
imp 11146 89
imp 11122 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 7174 11152
imp 7256 1347
imp 11154 89
imp 11153 11155
imp 11156 89
imp 11157 89
imp 9239 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
= 10683 7273
imp 11164 89
all 11165
imp 11166 89
= 10772 532
imp 11168 89
all 11169
imp 11170 89
= 10778 478
imp 11172 89
all 11173
imp 11174 89
= 10767 7287
imp 11176 89
all 11177
imp 11178 89
imp 9716 7417
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 256
imp 11179 11185
imp 11175 11186
imp 6969 11187
imp 7174 11188
= 7430 2719
imp 11190 89
all 11191
imp 11192 89
= 7267 7436
imp 11194 89
all 11195
imp 11196 89
imp 7163 7559
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 258
imp 11197 11203
imp 11193 11204
imp 4100 11205
imp 7344 11206
all 11207
spec 7677 503 7678
spec 11208 51 11209
spec 11189 5 11210
mp 6917 11211 5270
mp 6876 11212 7716
spec 10834 503 10849
mp 10824 11214 10856
= 6284 532
imp 11216 89
all 11217
imp 11218 89
= 6918 478
imp 11220 89
all 11221
imp 11222 89
= 6460 5
imp 11224 89
all 11225
imp 11226 89
imp 11227 7691
imp 11223 11228
spec 10874 503 10875
spec 11229 503 11230
mp 7851 11231 5270
= 503 503
= 532 1
imp 11234 11227
spec 125 503 5270
spec 11235 503 11236
refl 503
law 11238
mp 11233 11237 11239
mp 11219 11232 11240
mp 7851 11215 11241
mp 11171 11213 11242
= 10767 5
imp 11244 89
all 11245
imp 11246 89
= 10903 532
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
spec 10919 503 10920
+ 4104 4907
+ 11254 1
= 11255 2719
imp 11256 89
all 11257
imp 11258 89
= 10927 11254
imp 11260 89
all 11261
imp 11262 89
+ 4133 5029
= 10941 11264
imp 11265 89
all 11266
imp 11267 89
+ 11264 1
= 11269 5
imp 11270 89
all 11271
imp 11272 89
imp 11273 10945
imp 11268 11274
+ 2719 4802
spec 10993 11276 10995
spec 11275 478 11277
= 7915 11276
spec 10999 11276 11000
= 1 11254
= 11254 6831
refl 11276
law 11283
subst 11282 4802 7761 10901 11284
subst 11281 11276 7919 11285 11284
subst 7918 7919 11276 11286 7996
mp 11279 11280 11287
mp 11263 11278 11288
= 11255 7811
imp 11290 89
all 11291
imp 11292 89
= 11269 4238
imp 11294 89
all 11295
imp 11296 89
imp 7829 11273
imp 11297 11298
+ 4096 11035
+ 11300 1
= 11301 17
imp 11302 89
all 11303
imp 11304 89
= 11301 5
imp 11306 89
all 11307
imp 11308 89
imp 123 11309
imp 11305 11310
all 11311
spec 140 11276 5270
spec 11312 4380 11313
spec 11299 478 11314
= 11269 7860
imp 11316 89
all 11317
imp 11318 89
imp 10913 11319
imp 7859 11320
spec 7880 4802 7896
spec 11321 503 11322
mp 7855 11323 5270
mp 11251 11324 5270
mp 11293 11315 11325
mp 7816 11326 7907
mp 11259 11289 11327
mp 10931 10958 11328
mp 10925 10926 11329
intro 11330
mp 11252 11253 11331
subst 11247 4802 7762 10902 11332
mp 11167 11243 11333
imp 8184 89
imp 9228 11335
imp 11336 89
spec 11161 142 5270
mp 9228 5270 5270
mp 8184 11339 5270
intro 11340
mp 11337 11338 11341
intro 11342
mp 11163 11334 11343
refl 5
law 11345
subst 274 5 51 11344 11346
+ 51 304
+ 51 11348
+ 304 5358
+ 324 5358
= 1 11351
= 11351 1
+ 304 51
+ 51 11354
+ 324 51
+ 51 11356
= 11357 673
spec 8098 51 8099
refl 11355
law 11360
subst 11358 11354 11348 11359 11361
+ 51 5086
= 11120 11363
spec 8110 51 8111
spec 11364 51 11365
subst 11353 11355 11349 11362 11366
refl 11350
law 11368
subst 11352 11350 11349 11367 11369
= 7043 5086
subst 11371 246 5358 5500 7116
subst 7111 11350 11349 11367 11372
subst 7111 11349 11350 11370 11373
subst 11121 51 5 11347 11374
subst 10724 51 17 11119 11375
subst 7111 7137 246 10722 11376
mp 7135 7136 11377
mp 7126 7134 11378
= 246 7045
= 246 1
imp 11381 251
spec 125 246 5270
spec 11382 7045 11383
= 1 7045
= 7045 1
+ 0 5358
spec 3 5358 5270
= 7045 2
refl 7045
law 11390
subst 11389 246 5358 5500 11391
subst 11386 11387 5358 11388 11392
subst 11385 7045 5358 11393 11391
subst 11381 5358 7045 11394 5500
mp 11380 11384 11395
mp 7122 11379 11396
mp 7049 7118 11397
mp 7049 7076 11398
mp 7041 7042 11399
intro 11400
+ 478 0
+ 11402 1
= 11403 7811
imp 11404 89
all 11405
imp 11406 89
= 6460 11402
imp 11408 89
all 11409
imp 11410 89
+ 2719 0
= 6568 11412
imp 11413 89
all 11414
imp 11415 89
+ 11412 1
= 11417 5
imp 11418 89
all 11419
imp 11420 89
imp 11421 10618
imp 11416 11422
= 6831 17
imp 11424 89
all 11425
imp 11426 89
= 6831 5
imp 11428 89
all 11429
imp 11430 89
imp 123 11431
imp 11427 11432
all 11433
+ 532 0
spec 140 532 5270
spec 11434 11435 11436
spec 11423 4380 11437
= 532 11435
spec 10881 11435 10882
= 1 11402
add0 532
law 11442
refl 11435
law 11444
subst 11441 11435 532 11443 11445
mp 11439 11440 11446
mp 11411 11438 11447
= 7812 7811
imp 11449 89
all 11450
imp 11451 89
= 11417 4238
imp 11453 89
all 11454
imp 11455 89
imp 7829 11421
imp 11456 11457
+ 4104 0
+ 11459 1
= 11460 17
imp 11461 89
all 11462
imp 11463 89
= 11460 5
imp 11465 89
all 11466
imp 11467 89
imp 123 11468
imp 11464 11469
all 11470
spec 140 11435 5270
spec 11471 4380 11472
spec 11458 4380 11473
= 2 532
imp 11475 89
all 11476
imp 11477 89
= 6568 2719
imp 11479 89
all 11480
imp 11481 89
= 11417 7860
imp 11483 89
all 11484
imp 11485 89
imp 112 11486
imp 11482 11487
= 6831 4104
imp 11489 89
all 11490
imp 11491 89
+ 4104 17
+ 11493 1
= 11494 7873
imp 11495 89
all 11496
imp 11497 89
imp 123 11498
imp 11492 11499
all 11500
= 6918 127
imp 11502 89
all 11503
imp 11504 89
+ 4133 17
+ 11506 1
= 11507 150
imp 11508 89
all 11509
imp 11510 89
imp 123 11511
imp 11505 11512
all 11513
all 11514
spec 159 532 5270
spec 11515 532 11516
spec 11501 0 11517
spec 11488 503 11518
spec 107 532 5270
mp 10861 11519 11520
spec 112 503 5270
mp 11478 11521 11522
mp 11407 11474 11523
= 4380 4380
spec 7904 4380 7905
mp 11525 11526 10673
mp 11452 11524 11527
mp 11407 11448 11528
subst 10618 4380 478 5270 11529
mp 7037 11401 11530
mp 7033 5270 11531
intro 11532
gen 11533
mp 6998 7032 11534
intro 11535
dne 11536
mp 6906 5270 11537
intro 11538
gen 11539
mp 6904 6905 11540
intro 11541
dne 11542
mp 2710 5270 11543
intro 11544
gen 11545
mp 6818 6819 11546
intro 11547
dne 11548
mp 1976 5270 11549
intro 11550
gen 11551
mp 6767 6794 11552
intro 11553
dne 11554
mp 287 5270 11555
intro 11556
gen 11557
mp 6742 6743 11558
intro 11559
dne 11560
mp 1347 5270 11561
intro 11562
gen 11563
mp 6742 6743 11564
intro 11565
dne 11566
mp 285 5270 11567
intro 11568
gen 11569
mp 6742 6743 11570
intro 11571
dne 11572
intro 11573
intro 11574
gen 11575
gen 11576
intro 11577
intro 11578
intro 11579
intro 11580
intro 11581
intro 11582
gen 11583
gen 11584
gen 11585
gen 11586
mp 4571 6740 11587
intro 11588
* 2492 17
= 11590 1
* 69 127
* 784 142
= 11593 1
* 5 17
* 11595 127
+ 142 350
+ 350 142
= 11597 11598
+ 2825 1
= 11600 476
imp 11601 89
all 11602
imp 11603 89
imp 11604 1976
= 1970 2824
imp 11606 89
all 11607
imp 11608 89
= 4094 4380
+ 4096 4133
= 184 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 498
all 11616
all 11617
+ 4104 2719
s 11619
* 11620 5
s 11621
= 502 11622
imp 11623 89
all 11624
imp 11625 89
* 1 11622
+ 11627 350
= 17 11628
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 11626 11633
imp 11634 89
imp 11635 89
imp 11618 11636
imp 11637 89
imp 11638 89
imp 303 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 4177
imp 11648 89
imp 11649 89
imp 11610 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11609 11664
imp 11665 89
imp 11605 11666
imp 11667 89
+ 350 476
= 11669 4216
= 184 7811
imp 11671 89
all 11672
imp 11673 89
imp 11674 498
all 11675
all 11676
s 2816
* 11678 5
s 11679
= 541 11680
imp 11681 89
all 11682
imp 11683 89
* 1 11680
+ 11685 142
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11684 11691
imp 11692 89
imp 11693 89
imp 11677 11694
imp 11695 89
imp 11696 89
imp 303 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 501 7214
imp 11706 89
imp 11707 89
imp 303 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
* 70 142
= 11717 5
imp 11716 11718
imp 4355 11719
imp 11705 11720
imp 11670 11721
imp 11668 11722
+ 4389 1
= 11724 304
imp 11725 89
all 11726
imp 11727 89
imp 11728 2710
= 2712 4388
imp 11730 89
all 11731
imp 11732 89
= 6187 7811
+ 6189 4096
= 184 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 498
all 11740
all 11741
s 4230
* 11743 5
s 11744
= 502 11745
imp 11746 89
all 11747
imp 11748 89
* 1 11745
+ 11750 350
= 17 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11749 11756
imp 11757 89
imp 11758 89
imp 11742 11759
imp 11760 89
imp 11761 89
imp 303 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
* 59 503
= 11771 17
imp 11772 89
imp 604 11773
imp 11774 89
imp 11775 89
imp 6248 11776
imp 11777 89
imp 11778 89
imp 11770 11779
imp 11780 89
imp 11781 89
imp 11734 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11733 11796
imp 11797 89
imp 11729 11798
imp 11799 89
+ 476 304
= 11801 2824
= 184 4238
imp 11803 89
all 11804
imp 11805 89
imp 11806 498
all 11807
all 11808
s 4380
* 11810 5
s 11811
= 502 11812
imp 11813 89
all 11814
imp 11815 89
* 1 11812
+ 11817 350
= 17 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11816 11823
imp 11824 89
imp 11825 89
imp 11809 11826
imp 11827 89
imp 11828 89
imp 303 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 4478 9402
imp 11838 89
imp 11839 89
imp 303 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 4507
imp 4639 11849
imp 11837 11850
imp 11802 11851
imp 11800 11852
all 11853
+ 11678 1
= 11855 324
imp 11856 89
all 11857
imp 11858 89
imp 11859 6906
= 5086 2816
imp 11861 89
all 11862
imp 11863 89
+ 478 127
= 11865 4238
+ 6392 6189
= 184 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 498
all 11872
all 11873
s 11611
* 11875 5
s 11876
= 502 11877
imp 11878 89
all 11879
imp 11880 89
* 1 11877
+ 11882 350
= 17 11883
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11881 11888
imp 11889 89
imp 11890 89
imp 11874 11891
imp 11892 89
imp 11893 89
imp 303 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
= 541 6199
imp 11903 89
all 11904
imp 11905 89
+ 6204 142
= 17 11907
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 11906 11912
imp 11913 89
imp 11914 89
imp 6196 11915
imp 11916 89
imp 11917 89
imp 303 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
* 59 532
= 11927 17
imp 11928 89
imp 604 11929
imp 11930 89
imp 11931 89
imp 11926 11932
imp 11933 89
imp 11934 89
imp 11902 11935
imp 11936 89
imp 11937 89
imp 11866 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11864 11952
imp 11953 89
imp 11860 11954
imp 11955 89
+ 304 324
= 11957 4388
= 184 11619
imp 11959 89
all 11960
imp 11961 89
imp 11962 498
all 11963
all 11964
s 7811
* 11966 5
s 11967
= 502 11968
imp 11969 89
all 11970
imp 11971 89
* 1 11968
+ 11973 350
= 17 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 11972 11979
imp 11980 89
imp 11981 89
imp 11965 11982
imp 11983 89
imp 11984 89
imp 303 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
= 349 4276
imp 11994 89
all 11995
imp 11996 89
+ 4281 127
= 17 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11997 12003
imp 12004 89
imp 12005 89
imp 4273 12006
imp 12007 89
imp 12008 89
imp 303 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 4840
imp 4505 12018
imp 11993 12019
imp 11958 12020
imp 11956 12021
all 12022
all 12023
+ 11810 1
= 12025 503
imp 12026 89
all 12027
imp 12028 89
imp 12029 7033
= 5189 4380
imp 12031 89
all 12032
imp 12033 89
+ 2719 127
= 12035 11619
+ 6837 6392
= 184 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 498
all 12042
all 12043
s 11735
* 12045 5
s 12046
= 502 12047
imp 12048 89
all 12049
imp 12050 89
* 1 12047
+ 12052 350
= 17 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12051 12058
imp 12059 89
imp 12060 89
imp 12044 12061
imp 12062 89
imp 12063 89
imp 303 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
* 59 478
= 12073 17
imp 12074 89
imp 604 12075
imp 12076 89
imp 12077 89
imp 10088 12078
imp 12079 89
imp 12080 89
imp 12072 12081
imp 12082 89
imp 12083 89
imp 12036 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12034 12098
imp 12099 89
imp 12030 12100
imp 12101 89
imp 604 4303
imp 4301 12103
imp 4266 12104
imp 4229 12105
imp 12102 12106
all 12107
all 12108
all 12109
+ 11966 1
= 12111 532
imp 12112 89
all 12113
imp 12114 89
imp 12115 1976
= 6284 7811
imp 12117 89
all 12118
imp 12119 89
+ 4104 127
= 12121 4230
+ 6927 6837
= 184 12123
imp 12124 89
all 12125
imp 12126 89
imp 12127 498
all 12128
all 12129
s 11867
* 12131 5
s 12132
= 502 12133
imp 12134 89
all 12135
imp 12136 89
* 1 12133
+ 12138 350
= 17 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12137 12144
imp 12145 89
imp 12146 89
imp 12130 12147
imp 12148 89
imp 12149 89
imp 303 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 10256 4174
imp 12159 89
imp 12160 89
imp 12158 12161
imp 12162 89
imp 12163 89
imp 12122 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12120 12178
imp 12179 89
imp 12116 12180
imp 12181 89
imp 4168 4199
imp 11647 12183
imp 11610 12184
imp 12182 12185
all 12186
all 12187
all 12188
all 12189
+ 4239 1
= 12191 476
imp 12192 89
all 12193
imp 12194 89
imp 12195 1976
= 1970 4238
imp 12197 89
all 12198
imp 12199 89
= 4094 11611
+ 7182 6927
= 184 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 498
all 12207
all 12208
s 12037
* 12210 5
s 12211
= 502 12212
imp 12213 89
all 12214
imp 12215 89
* 1 12212
+ 12217 350
= 17 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12216 12223
imp 12224 89
imp 12225 89
imp 12209 12226
imp 12227 89
imp 12228 89
imp 303 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 4177
imp 12238 89
imp 12239 89
imp 12201 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12200 12254
imp 12255 89
imp 12196 12256
imp 12257 89
= 475 7811
imp 11770 4200
imp 12259 12260
imp 12258 12261
all 12262
all 12263
all 12264
all 12265
all 12266
spec 4209 11598 5270
spec 12267 142 12268
spec 12190 127 12269
spec 12110 350 12270
spec 12024 1 12271
spec 11854 5 12272
spec 11723 17 12273
mp 4331 12274 5270
= 1 4216
+ 1 476
= 1970 12277
spec 15 350 5270
spec 12278 142 12279
refl 11598
law 12281
subst 12276 11598 11597 12280 12282
mp 11599 12275 12283
mp 4416 12284 5270
mp 4379 12285 5270
mp 4355 12286 5270
* 5 2620
* 2620 142
= 1 12289
* 2620 1
* 17 391
= 12291 12292
* 163 1
* 127 59
= 12294 12295
all 12296
spec 86 5 5270
spec 12297 17 12298
spec 12293 127 12299
refl 11596
law 12301
subst 12290 11596 12288 12300 12302
= 11593 3404
= 391 1653
spec 66 17 5270
spec 12305 5 12306
refl 11592
law 12308
subst 12304 69 11595 12307 12309
subst 11594 11596 12288 12300 12310
subst 11594 12288 11596 12303 12311
subst 11594 11596 1 12287 12312
= 1 11593
subst 12314 11592 12288 12311 12309
* 2620 5
* 127 142
* 12317 17
= 12318 1
* 5 127
* 17 12320
* 127 2615
= 12322 1
* 127 70
= 1788 12324
* 2429 1
* 142 59
= 12326 12327
all 12328
spec 86 17 5270
spec 12329 5 12330
spec 12325 127 12331
subst 12314 11592 12321 12332 12309
subst 12323 11592 11596 12310 12333
subst 12323 11596 12288 12300 12334
* 17 163
* 127 161
= 12337 391
= 1391 3404
spec 66 127 5270
spec 12339 5 12340
refl 12336
law 12342
subst 12338 163 12320 12341 12343
* 12317 1
* 127 1391
= 12345 12346
spec 12329 127 12330
spec 12347 5 12348
subst 12319 12336 12321 12344 12349
subst 12319 12321 12288 12335 12350
= 11590 1916
spec 12339 17 12340
refl 4417
law 12354
subst 12352 784 2620 12353 12355
subst 11591 12316 12288 12351 12356
subst 11591 12288 11592 12315 12357
subst 11591 11592 1 12313 12358
intro 12359
intro 12360
intro 12361
intro 12362
gen 12363
gen 12364
gen 12365
gen 12366
gen 12367
gen 12368
mp 4428 11589 12369
intro 12370
imp 2255 89
all 12372
spec 1228 127 5270
imp 604 89
all 12375
spec 1228 17 5270
imp 9199 89
= 2 350
imp 12379 89
all 12380
imp 12381 89
imp 8922 686
imp 112 12383
spec 225 0 5270
spec 12384 142 12385
spec 112 142 5270
mp 12382 12386 12387
= 0 17
spec 8923 17 8924
imp 11848 686
spec 3018 476 5270
spec 12391 17 12392
mp 531 12393 5270
mp 916 12390 12394
subst 1471 17 0 5270 11118
mp 12389 12395 12396
intro 12397
= 127 1
= 82 0
* 69 0
= 12401 1
* 64 0
mul0 64
law 12404
* 1 0
= 12401 12406
= 70 1916
spec 66 5 5270
spec 12408 1 12409
* 59 0
refl 12411
law 12412
subst 12407 59 64 12410 12413
subst 12402 12403 0 12405 12414
subst 12400 0 142 9247 12415
* 69 350
= 1 12417
imp 6181 2710
imp 6224 11779
imp 12420 89
imp 12421 89
imp 6188 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 6186 12436
imp 12437 89
imp 12419 12438
imp 12439 89
= 1720 304
= 5935 4480
imp 12442 89
all 12443
imp 12444 89
+ 4485 476
= 17 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12445 12451
imp 12452 89
imp 12453 89
imp 4478 12454
imp 12455 89
imp 12456 89
imp 303 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
* 70 350
= 12466 127
imp 2255 12467
imp 531 12468
imp 12465 12469
imp 12441 12470
imp 12440 12471
= 6381 324
imp 12473 89
all 12474
imp 12475 89
imp 12476 6906
= 5086 503
imp 12478 89
all 12479
imp 12480 89
= 11865 2719
imp 6427 11935
imp 12483 89
imp 12484 89
imp 12482 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12481 12499
imp 12500 89
imp 12477 12501
imp 12502 89
= 3415 324
= 4084 4276
imp 12505 89
all 12506
imp 12507 89
+ 4281 304
= 17 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12508 12514
imp 12515 89
imp 12516 89
imp 4273 12517
imp 12518 89
imp 12519 89
imp 303 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
= 4839 142
imp 3043 12529
imp 4505 12530
imp 12528 12531
imp 12504 12532
imp 12503 12533
all 12534
= 10683 503
imp 12536 89
all 12537
imp 12538 89
imp 12539 7033
= 5189 532
imp 12541 89
all 12542
imp 12543 89
= 12035 4104
imp 10431 12081
imp 12546 89
imp 12547 89
imp 12545 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12544 12562
imp 12563 89
imp 12540 12564
imp 12565 89
= 1709 503
imp 11716 4303
imp 4301 12568
imp 5969 12569
imp 12567 12570
imp 12566 12571
all 12572
all 12573
= 10767 532
imp 12575 89
all 12576
imp 12577 89
imp 12578 8185
= 6284 478
imp 12580 89
all 12581
imp 12582 89
= 12121 4133
imp 10256 8997
imp 12585 89
imp 12586 89
imp 10558 12587
imp 12588 89
imp 12589 89
imp 12584 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12583 12604
imp 12605 89
imp 12579 12606
imp 12607 89
imp 604 4170
imp 4168 12609
imp 4132 12610
imp 4095 12611
imp 12608 12612
all 12613
all 12614
all 12615
imp 8929 1976
imp 8991 4174
imp 12618 89
imp 12619 89
imp 8967 12620
imp 12621 89
imp 12622 89
imp 8932 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 7037 12637
imp 12638 89
imp 12617 12639
imp 12640 89
imp 6248 4199
imp 6224 12642
imp 6188 12643
imp 12641 12644
all 12645
all 12646
all 12647
all 12648
= 7293 476
imp 12650 89
all 12651
imp 12652 89
imp 12653 1976
= 1970 4104
imp 12655 89
all 12656
imp 12657 89
= 4094 6189
imp 9067 4177
imp 12660 89
imp 12661 89
imp 12659 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12658 12676
imp 12677 89
imp 12654 12678
imp 12679 89
= 475 2719
imp 6427 4200
imp 12681 12682
imp 12680 12683
all 12684
all 12685
all 12686
all 12687
all 12688
spec 4209 476 5270
spec 12689 350 12690
spec 12649 142 12691
spec 12616 127 12692
spec 12574 17 12693
spec 12535 5 12694
spec 12472 1 12695
mp 4198 12696 5270
mp 477 12697 5270
mp 531 12698 5270
mp 569 12699 5270
mp 604 12700 5270
refl 605
law 12702
subst 12418 605 17 12701 12703
subst 12399 605 0 12416 12704
mp 1347 12398 12705
intro 12706
refl 0
law 12708
subst 206 0 142 5270 12709
mp 1976 12707 12710
intro 12711
mp 12378 12388 12712
mp 9203 5270 12713
intro 12714
gen 12715
mp 12376 12377 12716
intro 12717
dne 12718
mp 795 5270 12719
intro 12720
gen 12721
mp 12373 12374 12722
intro 12723
dne 12724
mp 916 5270 12725
intro 12726
gen 12727
mp 12373 12374 12728
intro 12729
dne 12730
mp 682 5270 12731
intro 12732
gen 12733
mp 473 5270 12734
intro 12735
dne 12736
intro 12737
intro 12738
gen 12739
gen 12740
gen 12741
mp 4215 12371 12742
intro 12743
mp 4195 5270 5270
intro 12745
intro 12746
mp 4197 5270 12747
intro 12748
dne 12749
spec 4091 127 5270
mp 477 12751 5270
intro 12752
mp 4093 12750 12753
= 12417 127
* 784 476
= 12756 142
* 2492 304
= 12758 350
* 2813 324
= 12760 476
* 2854 503
= 12762 1
= 6381 4107
imp 12764 89
all 12765
imp 12766 89
+ 4112 503
= 17 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 12767 12773
imp 12774 89
imp 12775 89
imp 4103 12776
imp 12777 89
imp 12778 89
imp 303 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
= 10683 6199
imp 12788 89
all 12789
imp 12790 89
+ 6204 532
= 17 12792
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 12791 12797
imp 12798 89
imp 12799 89
imp 6196 12800
imp 12801 89
imp 12802 89
imp 303 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
= 304 1
imp 9716 12812
imp 12811 12813
imp 7163 119
imp 10088 12815
all 12816
spec 2240 532 5270
spec 12817 476 12818
spec 12814 17 12819
mp 12787 12820 5270
mp 4132 12821 5270
refl 476
law 12823
subst 2703 476 17 12822 12824
* 1 350
* 12826 503
= 12827 127
= 6177 4143
imp 12829 89
all 12830
imp 12831 89
+ 4148 324
= 17 12833
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 12832 12838
imp 12839 89
imp 12840 89
imp 4140 12841
imp 12842 89
imp 12843 89
imp 303 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
= 476 1
imp 9239 12853
imp 12787 12854
imp 9716 119
imp 11926 12856
all 12857
spec 2240 503 5270
spec 12858 350 12859
spec 12855 5 12860
mp 12852 12861 5270
mp 4168 12862 5270
subst 2983 350 5 12863 9723
* 70 503
= 12865 127
= 4084 4480
imp 12867 89
all 12868
imp 12869 89
+ 4485 304
= 17 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 12870 12876
imp 12877 89
imp 12878 89
imp 4478 12879
imp 12880 89
imp 12881 89
imp 303 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
= 6177 4276
imp 12891 89
all 12892
imp 12893 89
+ 4281 324
= 17 12895
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 12894 12900
imp 12901 89
imp 12902 89
imp 4273 12903
imp 12904 89
imp 12905 89
imp 303 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
= 350 1
imp 12017 12915
imp 12914 12916
imp 4140 8204
imp 12918 89
imp 12919 89
imp 303 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 119
imp 4168 12929
all 12930
spec 2240 304 5270
spec 12931 142 12932
spec 12917 1 12933
mp 12890 12934 5270
= 541 10685
imp 12936 89
all 12937
imp 12938 89
+ 10690 142
= 17 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12939 12945
imp 12946 89
imp 12947 89
imp 10682 12948
imp 12949 89
imp 12950 89
imp 303 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
= 4094 3407
+ 1 142
= 12961 8097
= 142 324
imp 12962 12963
+ 1 350
= 12965 13
= 350 5
imp 12966 12967
all 12968
spec 46 127 5270
spec 12969 304 12970
spec 12964 503 12971
+ 532 142
= 12973 1
+ 532 324
= 1 12975
refl 3407
law 12977
subst 12976 3407 532 5270 12978
subst 12974 532 3407 12979 5270
mp 12960 12972 12980
subst 12959 127 304 12981 5270
mp 11848 12935 12982
subst 3044 142 1 12983 9246
subst 12866 1 142 12984 5270
subst 12828 5 350 12864 12985
subst 12763 17 476 12825 12986
intro 12987
mp 4170 5270 5270
intro 12989
intro 12990
mp 4172 5270 12991
intro 12992
dne 12993
mp 4170 12988 12994
intro 12995
mp 604 5270 5270
intro 12997
intro 12998
mp 4172 5270 12999
intro 13000
dne 13001
mp 604 12996 13002
intro 13003
mp 4173 5270 5270
intro 13005
intro 13006
mp 4175 5270 13007
intro 13008
dne 13009
mp 4173 13004 13010
intro 13011
mp 4168 5270 5270
intro 13013
intro 13014
mp 4175 5270 13015
intro 13016
dne 13017
mp 4168 13012 13018
intro 13019
mp 4176 5270 5270
intro 13021
intro 13022
mp 4178 5270 13023
intro 13024
dne 13025
mp 4176 13020 13026
intro 13027
mp 4132 5270 5270
intro 13029
intro 13030
mp 4178 5270 13031
intro 13032
dne 13033
mp 4132 13028 13034
intro 13035
mp 4179 5270 5270
intro 13037
intro 13038
mp 4181 5270 13039
intro 13040
dne 13041
mp 4179 13036 13042
intro 13043
mp 4095 5270 5270
intro 13045
intro 13046
mp 4181 5270 13047
intro 13048
dne 13049
mp 4095 13044 13050
intro 13051
mp 4182 13052 5270
mp 12761 5270 13053
intro 13054
gen 13055
mp 4184 5270 13056
intro 13057
dne 13058
mp 12759 5270 13059
intro 13060
gen 13061
mp 4187 5270 13062
intro 13063
dne 13064
mp 12757 5270 13065
intro 13066
gen 13067
mp 4190 5270 13068
intro 13069
dne 13070
mp 12755 5270 13071
intro 13072
gen 13073
mp 4193 12754 13074
intro 13075
dne 13076
intro 13077
intro 13078
intro 13079
intro 13080
intro 13081
gen 13082
gen 13083
gen 13084
gen 13085
gen 13086
gen 13087
gen 13088
mp 4210 12744 13089
intro 13090
imp 1976 206
= 7 476
imp 13093 89
all 13094
imp 13095 89
+ 2397 1
= 13097 142
imp 13098 89
imp 13096 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 9203 13104
imp 13105 89
imp 13092 13106
imp 13107 89
imp 13108 89
all 13109
= 1426 350
imp 13111 89
imp 846 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 682 13117
imp 13118 89
imp 1461 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
spec 1469 17 5270
spec 13124 127 13125
imp 5090 1347
imp 573 5107
all 13128
all 13129
imp 13130 593
imp 13131 89
imp 13132 89
imp 303 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 1495
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 1501 5136
imp 5130 13147
imp 13148 89
imp 13146 13149
imp 13150 89
imp 13151 89
imp 1479 13152
imp 13153 89
imp 13154 89
imp 13127 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 2709 13160
imp 5152 285
imp 13162 89
imp 13161 13163
imp 13164 89
imp 13165 89
imp 2214 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
spec 1531 1 5270
spec 1530 142 13174
= 17 127
= 42 142
imp 2255 13166
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
= 541 476
imp 13183 89
all 13184
imp 13185 89
= 502 304
imp 13187 89
all 13188
imp 13189 89
imp 5193 1347
imp 573 5210
all 13192
all 13193
imp 13194 593
imp 13195 89
imp 13196 89
imp 303 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 1495
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 1501 5239
imp 5233 13211
imp 13212 89
imp 13210 13213
imp 13214 89
imp 13215 89
imp 1479 13216
imp 13217 89
imp 13218 89
imp 13191 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 5188 13224
imp 5255 285
imp 13226 89
imp 13225 13227
imp 13228 89
imp 13229 89
imp 3043 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 206
imp 13190 13236
imp 6288 1347
imp 573 6305
all 13239
all 13240
imp 13241 593
imp 13242 89
imp 13243 89
imp 303 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 1495
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 1501 6334
imp 6328 13258
imp 13259 89
imp 13257 13260
imp 13261 89
imp 13262 89
imp 1479 13263
imp 13264 89
imp 13265 89
imp 13238 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 6283 13271
imp 6350 285
imp 13273 89
imp 13272 13274
imp 13275 89
imp 13276 89
imp 2214 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 13282 206
imp 573 13283
all 13284
spec 3997 350 5270
spec 13285 127 13286
spec 13237 1 13287
mp 13186 13288 5270
imp 5193 287
imp 1843 5210
all 13291
all 13292
imp 13293 1863
imp 13294 89
imp 13295 89
imp 303 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 1495
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
imp 13309 13213
imp 13310 89
imp 13311 89
imp 2264 13312
imp 13313 89
imp 13314 89
imp 13290 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 5188 13320
imp 5255 1347
imp 13322 89
imp 13321 13323
imp 13324 89
imp 13325 89
imp 1184 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
= 7 304
imp 13332 89
all 13333
imp 13334 89
* 476 17
+ 13336 1
= 13337 350
imp 13338 89
imp 13335 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 9667 13344
imp 13345 89
imp 3522 13346
imp 13347 89
* 476 540
= 502 13349
imp 13350 89
all 13351
imp 13352 89
* 476 142
+ 13354 1
= 13355 350
imp 13356 89
all 13357
imp 13358 89
= 673 304
imp 13360 89
all 13361
imp 13362 89
* 304 350
+ 13364 1
= 13365 476
imp 13366 89
all 13367
imp 13368 89
* 304 351
= 5935 13370
imp 13371 89
all 13372
imp 13373 89
imp 6906 206
= 7 324
imp 13376 89
all 13377
imp 13378 89
* 304 5
+ 13380 1
= 13381 476
imp 13382 89
imp 13379 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13363 13388
imp 13389 89
imp 13375 13390
imp 13391 89
imp 13392 2256
imp 13374 13393
imp 13369 13394
imp 13363 13395
= 673 324
imp 13397 89
all 13398
imp 13399 89
* 324 17
+ 13401 1
= 13402 304
imp 13403 89
all 13404
imp 13405 89
* 324 183
= 4084 13407
imp 13408 89
all 13409
imp 13410 89
imp 7033 206
= 7 503
imp 13413 89
all 13414
imp 13415 89
* 324 5
+ 13417 1
= 13418 304
imp 13419 89
imp 13416 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13400 13425
imp 13426 89
imp 13412 13427
imp 13428 89
imp 13429 258
imp 13411 13430
imp 13406 13431
imp 13400 13432
all 13433
* 503 17
+ 13435 1
= 13436 127
imp 13437 89
all 13438
imp 13439 89
* 503 183
= 349 13441
imp 13442 89
all 13443
imp 13444 89
imp 8185 206
= 7 532
imp 13447 89
all 13448
imp 13449 89
* 503 5
+ 13451 1
= 13452 127
imp 13453 89
imp 13450 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 8920 13459
imp 13460 89
imp 13446 13461
imp 13462 89
imp 13463 258
imp 13445 13464
imp 13440 13465
imp 8920 13466
all 13467
all 13468
spec 4073 350 5270
spec 13469 142 13470
spec 13434 127 13471
spec 13396 5 13472
= 673 246
imp 13474 89
all 13475
imp 13476 89
imp 251 686
imp 13477 13478
imp 123 686
imp 682 13480
all 13481
spec 140 51 5270
spec 13482 246 13483
spec 13479 350 13484
= 2 51
imp 13486 89
all 13487
imp 13488 89
imp 112 677
spec 190 0 5270
spec 13490 51 13491
spec 112 51 5270
mp 13489 13492 13493
mp 13477 13485 13494
mp 2018 5270 5270
intro 13496
intro 13497
mp 2988 5270 13498
intro 13499
dne 13500
mp 2018 13495 13501
mp 9667 13473 13502
mp 13359 13503 5270
mp 13353 13504 5270
mp 13348 13505 5270
subst 13331 5 127 13506 5270
mp 13182 13289 13507
subst 258 1 0 13508 5756
= 2 142
subst 274 5 127 13506 11346
spec 3 127 5270
subst 13510 127 5 13511 13512
subst 13177 0 1 13509 13513
imp 5090 1976
imp 536 5107
all 13516
all 13517
imp 13518 3032
imp 13519 89
imp 13520 89
imp 303 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 1495
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 13149
imp 13535 89
imp 13536 89
imp 3052 13537
imp 13538 89
imp 13539 89
imp 13515 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 2709 13545
imp 5152 287
imp 13547 89
imp 13546 13548
imp 13549 89
imp 13550 89
imp 3043 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 5193 2710
imp 482 5210
all 13558
all 13559
imp 13560 7214
imp 13561 89
imp 13562 89
imp 303 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 1495
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 13213
imp 13577 89
imp 13578 89
imp 7181 13579
imp 13580 89
imp 13581 89
imp 13557 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 5188 13587
imp 5255 1976
imp 13589 89
imp 13588 13590
imp 13591 89
imp 13592 89
imp 11716 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 604 13230
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
= 127 42
imp 13603 13604
imp 13598 13605
imp 6288 287
imp 1843 6305
all 13608
all 13609
imp 13610 1863
imp 13611 89
imp 13612 89
imp 303 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 1495
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13626 13260
imp 13627 89
imp 13628 89
imp 2264 13629
imp 13630 89
imp 13631 89
imp 13607 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 6283 13637
imp 6350 1347
imp 13639 89
imp 13638 13640
imp 13641 89
imp 13642 89
imp 11848 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 2255 13277
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 3540
imp 13648 13654
all 13655
imp 6464 287
imp 1843 6481
all 13658
all 13659
imp 13660 1863
imp 13661 89
imp 13662 89
imp 303 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13671 1495
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 1501 6510
imp 6504 13677
imp 13678 89
imp 13676 13679
imp 13680 89
imp 13681 89
imp 2264 13682
imp 13683 89
imp 13684 89
imp 13657 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 6459 13690
imp 6526 1347
imp 13692 89
imp 13691 13693
imp 13694 89
imp 13695 89
imp 12017 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 6464 1347
imp 573 6481
all 13703
all 13704
imp 13705 593
imp 13706 89
imp 13707 89
imp 303 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 1495
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13721 13679
imp 13722 89
imp 13723 89
imp 1479 13724
imp 13725 89
imp 13726 89
imp 13702 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 6459 13732
imp 6526 285
imp 13734 89
imp 13733 13735
imp 13736 89
imp 13737 89
imp 604 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 3829
imp 13701 13744
all 13745
all 13746
imp 13392 13747
imp 2709 13748
= 13418 17
imp 13750 89
imp 13416 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13400 13756
imp 13757 89
imp 13412 13758
imp 13759 89
imp 6572 287
imp 1843 6589
all 13762
all 13763
imp 13764 1863
imp 13765 89
imp 13766 89
imp 303 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 1495
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 1501 6618
imp 6612 13781
imp 13782 89
imp 13780 13783
imp 13784 89
imp 13785 89
imp 2264 13786
imp 13787 89
imp 13788 89
imp 13761 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 6567 13794
imp 6634 1347
imp 13796 89
imp 13795 13797
imp 13798 89
imp 13799 89
imp 2255 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
imp 6572 1347
imp 573 6589
all 13807
all 13808
imp 13809 593
imp 13810 89
imp 13811 89
imp 303 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 1495
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 13783
imp 13826 89
imp 13827 89
imp 1479 13828
imp 13829 89
imp 13830 89
imp 13806 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 6567 13836
imp 6634 285
imp 13838 89
imp 13837 13839
imp 13840 89
imp 13841 89
imp 604 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 13847 3829
imp 13805 13848
all 13849
all 13850
imp 13760 13851
imp 5188 13852
all 13853
spec 3867 350 5270
spec 13854 142 13855
spec 13749 5 13856
mp 2989 13857 5270
mp 13348 13858 5270
spec 13656 17 13859
spec 13606 1 13860
mp 13556 13861 5270
mp 13171 13862 5270
subst 12399 13 127 13514 13863
mp 13176 5270 13864
intro 13865
gen 13866
mp 13173 13175 13867
intro 13868
dne 13869
mp 2544 5270 13870
intro 13871
gen 13872
mp 13110 13126 13873
intro 13874
dne 13875
intro 13876
intro 13877
intro 13878
intro 13879
intro 13880
gen 13881
gen 13882
gen 13883
gen 13884
mp 4083 13091 13885
intro 13886
spec 229 1 5270
spec 228 5 13888
= 349 5
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13894 720
spec 4001 5 5270
spec 13895 1 13896
= 349 127
imp 13898 89
all 13899
imp 13900 89
spec 196 17 5270
+ 4050 1
= 13903 127
imp 13904 89
all 13905
imp 13906 89
* 350 348
= 541 13908
imp 13909 89
all 13910
imp 13911 89
+ 13908 1
= 13913 5
imp 13914 89
all 13915
imp 13916 89
= 541 5
imp 13918 89
all 13919
imp 13920 89
imp 13917 13921
imp 13912 13922
= 502 17
imp 13924 89
all 13925
imp 13926 89
imp 123 5934
imp 13927 13928
all 13929
* 127 6
spec 140 183 5270
spec 13930 13931 13932
spec 13923 17 13933
mp 4054 13934 5270
imp 201 13907
imp 13907 201
imp 13937 89
imp 13936 13938
* 350 17
+ 13940 1
= 13941 142
imp 13942 89
imp 13096 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 9203 13948
imp 13949 89
imp 2038 13950
imp 13951 89
all 13099
imp 13953 89
imp 219 13954
imp 13954 219
imp 13956 89
imp 13955 13957
imp 13958 89
imp 13952 13959
imp 9203 13960
* 476 5
+ 13962 1
= 13963 350
imp 13964 89
all 13965
imp 13966 89
imp 219 13967
imp 13967 219
imp 13969 89
imp 13968 13970
imp 13971 89
imp 13348 13972
imp 9667 13973
all 13974
= 1444 476
imp 13976 89
imp 1443 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 916 13982
imp 13983 89
imp 1348 13984
imp 13985 89
= 3838 476
imp 13987 89
all 13988
imp 13989 89
imp 219 13990
imp 13990 219
imp 13992 89
imp 13991 13993
imp 13994 89
imp 13986 13995
imp 916 13996
all 13997
all 13998
spec 4044 17 5270
spec 13999 127 14000
spec 13975 1 14001
spec 13961 6 14002
mp 795 14003 5270
mp 4066 14004 5270
mp 13936 5270 5270
intro 14006
intro 14007
mp 13939 14005 14008
intro 14009
dne 14010
mp 201 14011 5270
mp 13907 13935 14012
mp 13901 13902 14013
intro 14014
mp 3999 13897 14015
mp 219 13889 14016
imp 123 4049
imp 4049 123
imp 14019 89
imp 14018 14020
spec 13961 5 14002
mp 795 14022 5270
mp 4066 14023 5270
mp 14019 5270 5270
intro 14025
intro 14026
mp 14021 14024 14027
intro 14028
dne 14029
mp 4049 14030 5270
mp 123 14017 14031
intro 14032
intro 14033
intro 14034
intro 14035
gen 14036
gen 14037
gen 14038
gen 14039
mp 4074 13887 14040
intro 14041
all 1446
imp 14043 89
= 3838 784
imp 14045 89
all 14046
imp 14047 89
= 162 2492
imp 14049 89
all 14050
imp 14051 89
+ 2492 1
= 14053 5
imp 14054 89
all 14055
imp 14056 89
= 162 5
imp 14058 89
all 14059
imp 14060 89
imp 14057 14061
imp 14052 14062
+ 1717 1
= 14064 17
imp 14065 89
all 14066
imp 14067 89
= 14064 5
imp 14069 89
all 14070
imp 14071 89
imp 123 14072
imp 14068 14073
all 14074
spec 140 70 5270
spec 14075 69 14076
spec 14063 127 14077
= 128 127
imp 14079 89
all 14080
imp 14081 89
= 143 142
imp 14083 89
all 14084
imp 14085 89
= 162 2429
imp 14087 89
all 14088
imp 14089 89
imp 123 14090
imp 14086 14091
= 1895 350
imp 14093 89
all 14094
imp 14095 89
= 13941 2397
imp 14097 89
all 14098
imp 14099 89
imp 123 14100
imp 14096 14101
all 14102
= 1970 127
imp 14104 89
all 14105
imp 14106 89
= 13337 163
imp 14108 89
all 14109
imp 14110 89
imp 123 14111
imp 14107 14112
all 14113
all 14114
spec 172 17 5270
spec 14115 17 14116
spec 14103 1 14117
spec 14092 5 14118
spec 107 17 5270
mp 14082 14119 14120
mp 219 14121 5270
mp 14048 14078 14122
imp 2506 89
all 14124
imp 14125 89
imp 795 14126
imp 14127 89
imp 4055 14128
imp 14129 89
all 2504
imp 14131 89
imp 14130 14132
= 1426 476
imp 14134 89
imp 846 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 682 14140
imp 14141 89
imp 1461 14142
imp 14143 89
all 14135
imp 14145 89
imp 14144 14146
all 14147
spec 4007 127 5270
spec 14148 17 14149
spec 14133 5 14150
mp 1455 14151 5270
mp 14044 14123 14152
intro 14153
mp 4035 5270 14154
= 541 142
imp 14156 89
all 14157
imp 14158 89
spec 196 127 5270
= 541 163
imp 14161 89
all 14162
imp 14163 89
= 502 161
imp 14165 89
all 14166
imp 14167 89
imp 14061 5934
imp 14168 14169
= 5935 5
imp 14171 89
all 14172
imp 14173 89
imp 123 14174
imp 5939 14175
all 14176
spec 140 348 5270
spec 14177 70 14178
spec 14170 127 14179
* 127 183
+ 14181 1
= 14182 163
imp 14183 89
all 14184
imp 14185 89
= 541 14181
imp 14187 89
all 14188
imp 14189 89
* 142 348
= 502 14191
imp 14192 89
all 14193
imp 14194 89
+ 14191 1
= 14196 5
imp 14197 89
all 14198
imp 14199 89
imp 14200 5934
imp 14195 14201
spec 14177 4021 14178
spec 14202 70 14203
* 142 6
= 502 14205
imp 14206 89
all 14207
imp 14208 89
imp 14130 14209
imp 795 14210
= 5935 4021
imp 14212 89
all 14213
imp 14214 89
imp 14144 14215
imp 682 14216
all 14217
spec 4029 127 5270
spec 14218 17 14219
spec 14211 5 14220
mp 916 14221 5270
mp 1455 14222 5270
mp 14190 14204 14223
= 14196 2429
imp 14225 89
all 14226
imp 14227 89
imp 13893 14228
imp 14086 14229
spec 14103 6 14117
spec 14230 1 14231
mp 14082 14232 14120
imp 219 89
spec 427 1 5270
spec 426 5 14235
mp 14234 14236 5270
mp 201 14233 14237
mp 14186 14224 14238
mp 14164 14180 14239
mp 4034 14240 5270
mp 14159 14160 14241
intro 14242
dne 14243
intro 14244
mp 4036 14155 14245
intro 14246
intro 14247
intro 14248
gen 14249
gen 14250
gen 14251
gen 14252
mp 4045 14042 14253
intro 14254
mp 1462 5270 5270
intro 14256
intro 14257
mp 1464 5270 14258
intro 14259
dne 14260
mp 682 14261 5270
+ 5 784
s 14263
+ 14264 1
= 14265 14181
imp 14266 89
all 14267
imp 14268 89
= 541 14264
imp 14270 89
all 14271
imp 14272 89
+ 17 2492
s 14274
= 502 14275
imp 14276 89
all 14277
imp 14278 89
+ 14275 1
= 14280 5
imp 14281 89
all 14282
imp 14283 89
imp 14284 5934
imp 14279 14285
+ 1 69
s 14287
spec 14177 14288 14178
spec 14286 4021 14289
= 348 14288
= 540 1
imp 14292 5934
spec 125 348 5270
spec 14293 14288 14294
= 540 208
= 868 1
+ 1 11595
= 1 14263
= 14263 8
refl 14287
law 14301
subst 14300 69 11595 12307 14302
subst 14299 14287 14298 14303 14302
+ 11595 1
+ 2620 1
+ 1 2620
= 14306 14307
spec 15 11595 5270
spec 14308 1 14309
= 868 13
refl 1426
law 14312
subst 14311 69 11595 12307 14313
subst 14297 14305 14298 14310 14314
subst 14297 14298 14287 14304 14315
= 1 868
subst 14317 1426 127 5270 14313
subst 8077 1426 14287 14316 14318
refl 348
law 14320
subst 14296 127 14287 14319 14321
mp 14291 14295 14322
mp 14273 14290 14323
+ 127 784
+ 14325 1
= 14326 14181
imp 14327 89
all 14328
imp 14329 89
= 14265 14325
imp 14331 89
all 14332
imp 14333 89
+ 142 2492
= 14280 14335
imp 14336 89
all 14337
imp 14338 89
+ 14335 1
= 14340 5
imp 14341 89
all 14342
imp 14343 89
imp 14344 14284
imp 14339 14345
+ 127 2813
s 14347
+ 14348 1
= 14349 17
imp 14350 89
all 14351
imp 14352 89
= 14349 5
imp 14354 89
all 14355
imp 14356 89
imp 123 14357
imp 14353 14358
all 14359
+ 17 69
spec 140 14288 5270
spec 14360 14361 14362
spec 14346 4021 14363
= 1444 784
imp 14365 89
all 14366
imp 14367 89
= 14280 5713
imp 14369 89
all 14370
imp 14371 89
imp 14057 14372
imp 2549 14373
s 2810
+ 14375 1
= 14376 898
imp 14377 89
all 14378
imp 14379 89
imp 123 14380
imp 2491 14381
all 14382
spec 4019 1 5270
spec 4018 17 14384
spec 14383 69 14385
spec 14374 69 14386
mp 846 14387 5270
spec 107 69 5270
mp 14368 14388 14389
mp 14334 14364 14390
= 14361 4021
= 14325 1
imp 14393 14344
spec 125 14361 5270
spec 14394 4021 14395
+ 11595 17
= 1 14181
= 14181 1
* 17 5375
+ 51 17
* 127 14401
= 14402 1
+ 17 11595
spec 8116 11595 8117
* 17 51
+ 14406 69
* 127 51
+ 14408 784
= 14409 1
= 14325 128
refl 14361
law 14412
subst 14411 69 11595 12307 14413
+ 1 784
= 14409 14415
spec 53 17 5270
refl 14407
law 14418
subst 14416 14406 17 14417 14419
subst 14410 14361 14404 14414 14420
* 127 673
+ 14408 391
= 14422 14423
* 142 8
+ 2429 1391
= 14425 14426
all 14427
spec 74 17 5270
spec 14428 51 14429
spec 14424 5 14430
subst 14403 14407 14404 14421 14431
subst 14403 14404 14397 14405 14432
= 14181 391
= 183 1
+ 5 51
= 25 42
spec 15 5 5270
spec 14437 51 14438
+ 17 51
= 1 14440
= 14440 1
+ 5 0
s 14443
+ 17 0
s 14445
= 14446 208
add0 5
law 14448
refl 14444
law 14450
subst 14447 14443 5 14449 14451
addS 5 0
law 14453
subst 14442 14444 6 14452 14454
refl 14436
law 14456
subst 14441 14436 6 14455 14457
subst 14435 14436 5375 14439 14458
refl 4021
law 14460
subst 14434 6 5375 14459 14461
subst 14399 14400 14397 14433 14462
subst 14398 4021 14397 14463 14461
subst 14393 14404 14397 14405 14414
subst 14393 14397 4021 14464 14465
mp 14392 14396 14466
mp 14330 14391 14467
mp 14269 14324 14468
intro 14469
mp 1427 5270 5270
intro 14471
intro 14472
mp 1429 5270 14473
intro 14474
dne 14475
mp 1427 14470 14476
intro 14477
mp 846 5270 5270
intro 14479
intro 14480
mp 1429 5270 14481
intro 14482
dne 14483
mp 846 14478 14484
intro 14485
mp 1430 14486 5270
mp 14190 5270 14487
intro 14488
gen 14489
mp 1432 14262 14490
intro 14491
dne 14492
intro 14493
intro 14494
gen 14495
gen 14496
gen 14497
mp 4030 14255 14498
intro 14499
+ 540 17
+ 14501 1
= 14502 150
imp 14503 89
all 14504
imp 14505 89
= 4010 14501
imp 14507 89
all 14508
imp 14509 89
s 475
+ 14511 1
+ 351 127
= 14512 14513
imp 14514 89
all 14515
imp 14516 89
+ 14513 1
= 14518 5
imp 14519 89
all 14520
imp 14521 89
= 14512 5
imp 14523 89
all 14524
imp 14525 89
imp 14522 14526
imp 14517 14527
+ 1721 1
= 14529 17
imp 14530 89
all 14531
imp 14532 89
= 14529 5
imp 14534 89
all 14535
imp 14536 89
imp 123 14537
imp 14533 14538
all 14539
+ 348 5
s 150
spec 140 14542 5270
spec 14540 14541 14543
spec 14528 25 14544
= 14542 14541
= 4009 1
imp 14547 14526
spec 125 14542 5270
spec 14548 14541 14549
= 1 14501
s 143
= 541 14552
spec 11 127 5270
spec 14553 5 14554
refl 14541
law 14556
subst 14551 14541 14542 14555 14557
mp 14546 14550 14558
mp 14510 14545 14559
= 14518 5713
imp 14561 89
all 14562
imp 14563 89
imp 136 14564
imp 4440 14565
+ 577 17
+ 14567 1
= 14568 898
imp 14569 89
all 14570
imp 14571 89
imp 123 14572
imp 6079 14573
all 14574
= 4084 127
imp 14576 89
all 14577
imp 14578 89
+ 1847 17
+ 14580 1
= 14581 150
imp 14582 89
all 14583
imp 14584 89
imp 123 14585
imp 14579 14586
all 14587
all 14588
spec 159 348 5270
spec 14589 17 14590
spec 14575 5 14591
spec 14566 1 14592
mp 1264 14593 5270
mp 123 14594 5270
mp 14506 14560 14595
intro 14596
intro 14597
gen 14598
gen 14599
gen 14600
gen 14601
mp 4020 14500 14602
intro 14603
imp 1545 89
all 14605
imp 285 2256
= 1552 350
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 425 14612
imp 14613 89
imp 682 14614
imp 14615 89
imp 14607 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
spec 1567 17 5270
spec 14621 5 14622
spec 1446 1 5270
= 14053 350
imp 14625 89
imp 2501 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 795 14631
imp 14632 89
imp 1901 14633
imp 14634 89
imp 287 2256
+ 1391 5
= 14637 350
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 1443 14642
imp 14643 89
imp 795 14644
imp 14645 89
imp 14636 14646
imp 14647 89
imp 14648 1445
imp 14635 14649
= 13941 476
imp 14651 89
imp 13096 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 9203 14657
imp 14658 89
imp 2038 14659
imp 14660 89
imp 1976 3044
+ 1834 5
= 14663 476
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
imp 2501 14668
imp 14669 89
imp 9203 14670
imp 14671 89
imp 14662 14672
imp 14673 89
imp 14674 2503
imp 14661 14675
all 14676
= 1444 304
imp 14678 89
imp 1443 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 916 14684
imp 14685 89
imp 1348 14686
imp 14687 89
imp 1347 2983
= 1534 304
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 846 14694
imp 14695 89
imp 916 14696
imp 14697 89
imp 14689 14698
imp 14699 89
imp 14700 14134
imp 14688 14701
all 14702
all 14703
spec 2530 127 5270
spec 14704 17 14705
spec 14677 5 14706
spec 14650 1 14707
mp 1455 14708 5270
mp 1545 14709 5270
mp 1427 14624 14710
intro 14711
mp 14044 5270 14712
intro 14713
gen 14714
mp 14606 14623 14715
intro 14716
dne 14717
intro 14718
gen 14719
gen 14720
gen 14721
mp 4008 14604 14722
intro 14723
mp 201 5270 14237
intro 14725
dne 14726
intro 14727
gen 14728
gen 14729
mp 4002 14724 14730
intro 14731
imp 3937 4686
imp 4379 4558
all 14734
= 349 142
imp 14736 89
all 14737
imp 14738 89
imp 2236 5157
all 14740
all 14741
imp 2501 14742
spec 3987 127 5270
spec 14743 17 14744
mp 14739 14745 5270
spec 14735 1 14746
spec 14733 5 14747
mp 2214 14748 5270
mp 2316 14749 5270
intro 14750
mp 2316 5270 5270
intro 14752
intro 14753
mp 3989 5270 14754
intro 14755
dne 14756
mp 2316 14751 14757
intro 14758
mp 2214 5270 5270
intro 14760
intro 14761
mp 3989 5270 14762
intro 14763
dne 14764
mp 2214 14759 14765
intro 14766
mp 3990 14767 5270
mp 285 5270 14768
intro 14769
gen 14770
mp 3992 5270 14771
intro 14772
dne 14773
intro 14774
intro 14775
gen 14776
gen 14777
gen 14778
mp 3998 14732 14779
intro 14780
mp 3186 5270 5270
intro 14782
intro 14783
mp 3980 5270 14784
intro 14785
dne 14786
mp 2285 14787 5270
mp 206 5270 14788
intro 14789
= 1391 17
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 273 89
imp 14796 5848
spec 3207 5 5270
spec 14797 127 14798
= 541 350
imp 14800 89
all 14801
imp 14802 89
imp 4986 13921
imp 14803 14804
spec 13930 127 13932
spec 14805 17 14806
mp 14739 14807 5270
imp 604 1838
all 14809
imp 14810 147
imp 147 14810
imp 14812 89
imp 14811 14813
imp 2255 1577
all 14815
imp 14816 799
imp 799 14816
imp 14818 89
imp 14817 14819
imp 14820 89
imp 264 14821
spec 3958 17 5270
spec 14822 127 14823
mp 2262 14824 5270
mp 14811 5270 5270
intro 14826
intro 14827
mp 14814 14825 14828
intro 14829
dne 14830
imp 576 3485
imp 14832 89
imp 14833 89
imp 303 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
= 5935 1849
imp 14843 89
all 14844
imp 14845 89
+ 1854 476
= 17 14847
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 14846 14852
imp 14853 89
imp 14854 89
imp 2244 14855
imp 14856 89
imp 14857 89
imp 303 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 2255 12399
imp 14866 14867
imp 3043 119
imp 569 14869
all 14870
spec 2240 127 5270
spec 14871 17 14872
spec 14868 1 14873
mp 14842 14874 5270
mp 604 14875 5270
subst 2063 17 1 14876 5270
intro 14877
gen 14878
mp 14810 14831 14879
mp 147 14808 14880
mp 13901 13902 14881
intro 14882
mp 14795 14799 14883
spec 4891 1 14884
mp 3981 14885 5270
mp 206 5270 14886
intro 14887
mp 2285 14790 14888
intro 14889
dne 14890
intro 14891
intro 14892
gen 14893
gen 14894
intro 14895
gen 14896
gen 14897
mp 3988 14781 14898
intro 14899
imp 2214 89
all 14901
spec 1228 5 5270
imp 395 4589
imp 604 14904
imp 1395 1880
imp 1184 14906
all 14907
spec 3888 5 5270
mp 280 14909 5270
spec 14908 17 14910
spec 14905 1 14911
mp 2214 14912 5270
imp 604 395
spec 14914 1 5270
mp 2214 14915 5270
mp 1577 14913 14916
mp 474 5270 14917
intro 14918
gen 14919
mp 14902 14903 14920
intro 14921
dne 14922
intro 14923
mp 3952 5270 14924
imp 1184 1395
all 14926
imp 136 14927
imp 916 14928
spec 3949 5 5270
spec 14929 17 14930
spec 13479 5 13484
spec 117 51 5270
mp 13477 14932 14933
mp 269 5270 5270
intro 14935
intro 14936
mp 279 5270 14937
intro 14938
dne 14939
mp 269 14934 14940
mp 682 14931 14941
mp 474 14942 5270
spec 14914 1 14943
mp 2214 14944 5270
intro 14945
gen 14946
intro 14947
mp 3953 14925 14948
intro 14949
intro 14950
gen 14951
gen 14952
mp 3959 14900 14953
intro 14954
imp 1577 1838
imp 1927 14956
= 2020 17
imp 14958 89
all 14959
imp 14960 89
imp 1577 2063
imp 14961 14962
all 14963
spec 1581 127 5270
spec 14964 1 14965
spec 14957 5 14966
imp 2255 1838
imp 9203 14968
spec 3892 127 5270
spec 14969 1 14970
mp 795 14971 5270
mp 604 14972 5270
mp 1395 14967 14973
imp 604 1577
imp 4379 14975
imp 569 14815
all 14977
imp 4639 3938
all 14979
all 14980
imp 4986 14981
spec 3943 127 5270
spec 14982 17 14983
mp 147 14984 5270
spec 14978 1 14985
spec 14976 5 14986
mp 604 14987 5270
mp 2236 14988 5270
mp 255 14974 14989
mp 14794 5270 14990
intro 14991
gen 14992
mp 12376 12377 14993
intro 14994
dne 14995
intro 14996
gen 14997
intro 14998
intro 14999
gen 15000
gen 15001
mp 3950 14955 15002
intro 15003
+ 503 350
= 184 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 498
all 15010
all 15011
s 4446
* 15013 5
s 15014
= 541 15015
imp 15016 89
all 15017
imp 15018 89
* 1 15015
+ 15020 142
= 17 15021
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 15019 15026
imp 15027 89
imp 15028 89
imp 15012 15029
imp 15030 89
imp 15031 89
imp 303 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
+ 532 476
= 184 15041
imp 15042 89
all 15043
imp 15044 89
imp 15045 498
all 15046
all 15047
+ 324 142
s 15049
* 15050 5
s 15051
= 349 15052
imp 15053 89
all 15054
imp 15055 89
* 1 15052
+ 15057 127
= 17 15058
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 15056 15063
imp 15064 89
imp 15065 89
imp 15048 15066
imp 15067 89
imp 15068 89
imp 303 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 1395
+ 478 476
= 184 15079
imp 15080 89
all 15081
imp 15082 89
imp 15083 498
all 15084
all 15085
+ 503 142
s 15087
* 15088 5
s 15089
= 349 15090
imp 15091 89
all 15092
imp 15093 89
* 1 15090
+ 15095 127
= 17 15096
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 15094 15101
imp 15102 89
imp 15103 89
imp 15086 15104
imp 15105 89
imp 15106 89
imp 303 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 1838
all 15116
+ 2719 476
= 184 15118
imp 15119 89
all 15120
imp 15121 89
imp 15122 498
all 15123
all 15124
s 12973
* 15126 5
s 15127
= 349 15128
imp 15129 89
all 15130
imp 15131 89
* 1 15128
+ 15133 127
= 17 15134
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 15132 15139
imp 15140 89
imp 15141 89
imp 15125 15142
imp 15143 89
imp 15144 89
imp 303 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 395
all 15154
all 15155
imp 3043 15156
spec 3925 142 5270
spec 15157 17 15158
mp 10643 15159 5270
spec 15117 1 15160
spec 15078 5 15161
= 502 10685
imp 15163 89
all 15164
imp 15165 89
+ 10690 350
= 17 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15166 15172
imp 15173 89
imp 15174 89
imp 10682 15175
imp 15176 89
imp 15177 89
imp 303 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
= 1 898
refl 143
law 15188
subst 15187 143 127 5270 15189
subst 15186 127 143 15190 5270
mp 15040 15162 15191
mp 698 5270 15192
intro 15193
gen 15194
mp 146 5270 15195
intro 15196
dne 15197
intro 15198
intro 15199
gen 15200
gen 15201
intro 15202
gen 15203
gen 15204
mp 3944 15004 15205
intro 15206
+ 324 577
= 184 15208
imp 15209 89
all 15210
imp 15211 89
imp 15212 498
all 15213
all 15214
+ 476 540
s 15216
* 15217 5
s 15218
= 349 15219
imp 15220 89
all 15221
imp 15222 89
* 1 15219
+ 15224 127
= 17 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15223 15230
imp 15231 89
imp 15232 89
imp 15215 15233
imp 15234 89
imp 15235 89
imp 303 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 395
all 15245
imp 3922 15246
all 15247
+ 304 0
= 184 15249
imp 15250 89
all 15251
imp 15252 89
imp 15253 498
all 15254
all 15255
+ 350 0
s 15257
* 15258 5
s 15259
= 349 15260
imp 15261 89
all 15262
imp 15263 89
* 1 15260
+ 15265 127
= 17 15266
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 15264 15271
imp 15272 89
imp 15273 89
imp 15256 15274
imp 15275 89
imp 15276 89
imp 303 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15285 1577
all 15286
ind 3922
imp 2507 395
spec 2634 5 5270
spec 15289 1 15290
imp 604 2507
imp 14842 15292
imp 2255 119
imp 4379 15294
all 15295
spec 2240 17 5270
spec 15296 5 15297
spec 15293 1 15298
mp 2236 15299 5270
add0 17
law 15301
subst 12959 14445 17 15302 5270
mp 2214 15300 15303
mp 119 15291 15304
intro 15305
gen 15306
mp 15287 15288 15307
imp 3411 498
all 15309
all 15310
imp 15311 3432
imp 15312 89
imp 15313 89
imp 303 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
* 4009 1
= 5 15323
imp 15324 89
imp 15322 15325
imp 15326 89
imp 15327 89
all 15328
s 1709
= 184 15330
imp 15331 89
all 15332
imp 15333 89
imp 15334 498
all 15335
all 15336
s 1721
* 15338 5
s 15339
= 349 15340
imp 15341 89
all 15342
imp 15343 89
* 1 15340
+ 15345 127
= 17 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15344 15351
imp 15352 89
imp 15353 89
imp 15337 15354
imp 15355 89
imp 15356 89
imp 303 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
s 3407
= 184 15366
imp 15367 89
all 15368
imp 15369 89
imp 15370 498
all 15371
all 15372
s 3416
* 15374 5
s 15375
= 349 15376
imp 15377 89
all 15378
imp 15379 89
* 1 15376
+ 15381 127
= 17 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 15380 15387
imp 15388 89
imp 15389 89
imp 15373 15390
imp 15391 89
imp 15392 89
imp 303 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
= 184 12975
imp 15402 89
all 15403
imp 15404 89
imp 15405 498
all 15406
all 15407
* 15330 5
s 15409
= 349 15410
imp 15411 89
all 15412
imp 15413 89
* 1 15410
+ 15415 127
= 17 15416
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
imp 15414 15421
imp 15422 89
imp 15423 89
imp 15408 15424
imp 15425 89
imp 15426 89
imp 303 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
* 14511 1
= 5 15436
imp 15437 89
imp 15435 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15401 15443
spec 2224 150 5270
spec 15444 1 15445
+ 127 6
+ 142 183
= 15448 1
+ 51 8078
= 1 4009
+ 8078 51
+ 17 142
+ 15453 51
= 15454 1
+ 51 127
+ 5 15456
+ 17 673
+ 51 25
= 15458 15459
+ 5 128
= 8131 15461
all 15462
spec 34 5 5270
spec 15463 51 15464
spec 15460 127 15465
+ 127 51
+ 5 15467
+ 142 51
+ 17 15469
= 15470 25
= 143 12961
spec 15 127 5270
spec 15472 51 15473
refl 15468
law 15475
subst 15471 15467 15456 15474 15476
+ 15453 1
+ 17 143
= 15478 15479
spec 8133 127 8134
spec 15480 51 15481
subst 15455 15468 15457 15477 15482
subst 15455 15457 15450 15466 15483
s 8078
= 1 15454
+ 8078 0
s 15487
+ 15453 0
s 15489
= 15490 208
add0 8078
law 15492
refl 15488
law 15494
subst 15491 15487 8078 15493 15495
addS 8078 0
law 15497
subst 15455 15488 15485 15496 15498
refl 15452
law 15500
subst 15486 15452 15485 15499 15501
= 4009 208
spec 15472 5 15473
refl 14542
law 15505
subst 15503 150 8078 15504 15506
subst 14547 15485 15452 15502 15507
subst 14547 15452 15450 15484 15508
subst 15451 14542 15450 15509 15506
+ 127 5375
+ 142 14401
= 15512 1
+ 51 150
+ 51 148
= 15515 673
refl 15514
law 15517
subst 15516 150 8078 15504 15518
+ 142 673
+ 51 143
= 15520 15521
+ 350 8
+ 5 1895
= 15523 15524
all 15525
spec 34 127 5270
spec 15526 51 15527
spec 15522 5 15528
subst 15513 15514 15450 15519 15529
= 15448 143
refl 15447
law 15532
subst 15531 6 5375 14459 15533
subst 15449 15511 15450 15530 15534
subst 15449 15450 14542 15510 15535
subst 12959 15447 14542 15536 5270
mp 15365 15446 15537
subst 274 5 15323 5270 11346
* 1 4009
* 5 14511
= 15541 1
+ 1916 3404
+ 1 15543
* 14511 5
= 1 15545
= 15545 1
+ 51 15453
* 15548 1
+ 127 350
+ 51 15550
* 15551 5
= 15552 1
* 15453 1
+ 55 15554
* 15550 5
+ 289 15556
= 15557 1
+ 1 15554
+ 5 15556
= 15560 8
= 15556 1
+ 70 1391
+ 163 2397
= 15564 1
+ 1916 1391
+ 12320 2397
+ 12320 1
= 15567 15568
= 1834 12826
spec 66 142 5270
spec 15570 1 15571
refl 15566
law 15573
subst 15569 1391 3404 15572 15574
+ 1 2397
= 15564 15576
spec 12305 1 12306
refl 15563
law 15579
subst 15577 70 1916 15578 15580
subst 15565 15566 15543 15575 15581
* 15550 1
+ 391 1834
= 15583 15584
* 5713 1
+ 1391 59
= 15586 15587
all 15588
spec 80 17 5270
spec 15589 142 15590
spec 15585 1 15591
subst 15562 15563 15543 15582 15592
refl 15559
law 15594
subst 15561 15554 15543 15593 15595
+ 1 15556
= 15557 15597
spec 56 1 5270
refl 15555
law 15600
subst 15598 55 1 15599 15601
subst 15558 15559 15544 15596 15602
* 15551 1
+ 55 15583
= 15604 15605
spec 5456 15453 5457
spec 15606 1 15607
subst 15553 15555 15544 15603 15608
= 15545 64
= 14511 1
+ 15550 51
= 15612 1
+ 51 142
+ 17 15614
+ 127 673
+ 51 128
= 15616 15617
+ 142 8
+ 5 143
= 15619 15620
all 15621
spec 34 17 5270
spec 15622 51 15623
spec 15618 142 15624
+ 350 51
+ 127 15626
= 15627 128
= 1895 12965
spec 15 142 5270
spec 15629 51 15630
refl 15470
law 15632
subst 15628 15469 15614 15631 15633
+ 15550 1
+ 127 1895
= 15635 15636
+ 5713 1
= 15638 15619
all 15639
spec 23 17 5270
spec 15640 142 15641
spec 15637 51 15642
subst 15613 15470 15615 15634 15643
subst 15613 15615 15548 15625 15644
s 15453
= 1 15612
+ 15550 0
s 15648
= 15649 208
add0 15453
law 15651
refl 15490
law 15653
subst 15650 15489 15453 15652 15654
addS 15453 0
law 15656
subst 15613 15490 15646 15655 15657
refl 15454
law 15659
subst 15647 15454 15646 15658 15660
= 14511 208
spec 15629 17 15630
refl 4009
law 15664
subst 15662 148 15453 15663 15665
subst 15611 15646 15454 15661 15666
subst 15611 15454 15548 15645 15667
refl 15323
law 15669
subst 15610 4009 15548 15668 15670
subst 15547 15549 15544 15609 15671
subst 15546 15323 15544 15672 15670
* 1 15548
* 5 15551
= 15675 1
* 1 15453
+ 52 15677
* 5 51
* 5 15550
+ 15679 15680
= 15681 1
+ 1 15677
+ 5 15680
= 15684 8
* 5 128
+ 12320 59
= 15686 15687
spec 74 1 5270
spec 73 17 15689
spec 15688 142 15690
refl 15683
law 15692
subst 15685 15677 15543 15691 15693
+ 1 15680
= 15681 15695
spec 53 1 5270
refl 15678
law 15698
subst 15696 52 1 15697 15699
subst 15682 15683 15544 15694 15700
* 5 673
+ 15679 59
= 15702 15703
spec 73 51 15689
spec 15704 15453 15705
subst 15676 15678 15544 15701 15706
= 15541 59
refl 15540
law 15709
subst 15708 4009 15548 15668 15710
subst 15542 15674 15544 15707 15711
subst 15542 15544 15323 15673 15712
= 1834 69
imp 15714 89
all 15715
imp 15716 89
imp 1927 15717
= 2020 69
imp 15719 89
all 15720
imp 15721 89
imp 14961 15722
all 15723
spec 705 127 5270
spec 15724 1 15725
spec 15718 4009 15726
imp 15435 1838
spec 15728 1 5270
mp 15322 15729 5270
mp 1395 15727 15730
subst 1838 15540 15323 15713 15731
subst 1838 15323 5 15539 15732
intro 15733
mp 15324 5270 5270
intro 15735
intro 15736
mp 15326 5270 15737
intro 15738
dne 15739
mp 15324 15734 15740
intro 15741
mp 15322 5270 5270
intro 15743
intro 15744
mp 15326 5270 15745
intro 15746
dne 15747
mp 15322 15742 15748
intro 15749
mp 15327 15750 5270
mp 14794 5270 15751
intro 15752
gen 15753
mp 15329 15538 15754
intro 15755
dne 15756
intro 15757
gen 15758
intro 15759
gen 15760
mp 15248 15308 15761
intro 15762
gen 15763
gen 15764
mp 3926 15207 15765
intro 15766
= 17 208
imp 15768 89
all 15769
spec 773 5 5270
mp 682 15771 5270
= 17 58
imp 15773 89
imp 1184 15774
imp 15775 89
imp 15776 89
all 15777
= 184 351
imp 15779 89
all 15780
imp 15781 89
imp 15782 498
all 15783
all 15784
s 348
* 15786 5
s 15787
= 541 15788
imp 15789 89
all 15790
imp 15791 89
* 1 15788
+ 15793 142
= 17 15794
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
imp 15792 15799
imp 15800 89
imp 15801 89
imp 15785 15802
imp 15803 89
imp 15804 89
imp 303 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
spec 2224 1 5270
spec 2223 5 15814
subst 15186 17 208 5270 5270
mp 15813 15815 15816
spec 2453 1 5270
= 2429 1
subst 1471 17 58 5270 11118
= 2429 64
refl 391
law 15822
subst 15821 127 6 5270 15823
subst 15819 58 17 15820 15824
mp 695 15818 15825
intro 15826
intro 15827
mp 15773 5270 5270
intro 15829
intro 15830
mp 15775 5270 15831
intro 15832
dne 15833
mp 15773 15828 15834
intro 15835
mp 1184 5270 5270
intro 15837
intro 15838
mp 15775 5270 15839
intro 15840
dne 15841
mp 1184 15836 15842
intro 15843
mp 15776 15844 5270
mp 2455 5270 15845
intro 15846
gen 15847
mp 15778 15817 15848
intro 15849
dne 15850
mp 698 5270 15851
intro 15852
gen 15853
mp 15770 15772 15854
intro 15855
dne 15856
intro 15857
intro 15858
gen 15859
gen 15860
mp 3893 15767 15861
intro 15862
= 128 183
imp 15864 89
all 15865
imp 15866 89
imp 395 15867
imp 2200 15868
all 15869
imp 3886 15870
all 15871
= 25 0
imp 15873 89
all 15874
imp 15875 89
imp 1577 15876
imp 2187 15877
all 15878
ind 3886
= 70 51
imp 15881 89
all 15882
imp 15883 89
spec 3882 5 5270
mp 280 15885 5270
spec 2188 1 5270
mp 2187 15887 5270
subst 395 1 51 15888 5270
mp 15884 15886 15889
intro 15890
dne 15891
intro 15892
intro 15893
gen 15894
mp 15879 15880 15895
= 184 1847
imp 15897 89
all 15898
imp 15899 89
imp 15900 498
all 15901
all 15902
s 351
* 15904 5
s 15905
= 349 15906
imp 15907 89
all 15908
imp 15909 89
* 1 15906
+ 15911 127
= 17 15912
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 15910 15917
imp 15918 89
imp 15919 89
imp 15903 15920
imp 15921 89
imp 15922 89
imp 303 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
all 15929
imp 15930 89
= 5 739
imp 15932 89
imp 604 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
imp 15931 15938
spec 2224 5 5270
spec 15939 1 15940
mp 2200 15941 5270
= 143 348
imp 15943 89
all 15944
imp 15945 89
= 1391 348
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
= 128 348
imp 15952 89
all 15953
imp 15954 89
imp 1050 4986
imp 6014 15956
imp 123 5009
imp 6025 15958
all 15959
spec 140 127 5270
spec 15960 17 15961
spec 15957 183 15962
imp 1838 6014
imp 604 15964
spec 15965 1 5270
mp 2214 15966 5270
= 1391 10684
imp 15968 89
all 15969
imp 15970 89
imp 15971 1395
imp 1395 15971
imp 15973 89
imp 15972 15974
= 59 540
imp 15976 89
all 15977
imp 15978 89
imp 15979 256
imp 803 15980
all 15981
= 59 351
imp 15983 89
all 15984
imp 15985 89
imp 15986 256
imp 255 15987
all 15988
* 540 17
= 59 15990
imp 15991 89
all 15992
imp 15993 89
imp 15994 255
imp 255 15994
imp 15996 89
imp 15995 15997
imp 15998 89
imp 15989 15999
= 59 577
imp 16001 89
all 16002
imp 16003 89
imp 16004 256
imp 255 16005
all 16006
* 351 17
= 59 16008
imp 16009 89
all 16010
imp 16011 89
imp 16012 255
imp 255 16012
imp 16014 89
imp 16013 16015
imp 16016 89
imp 16007 16017
all 16018
spec 2685 183 5270
spec 16019 1 16020
spec 16000 127 16021
= 1834 540
imp 16023 89
all 16024
imp 16025 89
mp 3047 5270 5270
intro 16027
intro 16028
mp 3049 5270 16029
intro 16030
dne 16031
spec 3046 1 16032
mp 803 16033 5270
mp 257 16034 5270
subst 15986 1 142 16035 5270
mp 16026 5270 16036
intro 16037
dne 16038
intro 16039
intro 16040
gen 16041
mp 15982 16022 16042
mp 15972 5270 5270
intro 16044
intro 16045
mp 15975 16043 16046
intro 16047
dne 16048
subst 1838 5 2215 5270 5270
mp 15971 16049 16050
mp 1395 15967 16051
mp 147 15963 16052
spec 117 17 5270
mp 15955 16053 16054
mp 15946 5270 16055
intro 16056
= 183 0
imp 16058 89
imp 207 4986
imp 1838 16060
spec 3211 127 5270
spec 16061 183 16062
mp 15950 16063 5270
nz 17
law 16065
mp 16059 16064 16066
mp 15946 5270 16067
intro 16068
mp 15951 16057 16069
intro 16070
dne 16071
intro 16072
mp 2216 5270 5270
intro 16074
intro 16075
mp 2218 5270 16076
intro 16077
dne 16078
mp 2216 16073 16079
intro 16080
mp 2218 5270 14762
intro 16082
dne 16083
mp 2214 16081 16084
intro 16085
mp 2219 16086 5270
mp 15946 5270 16087
intro 16088
gen 16089
mp 2221 15942 16090
intro 16091
dne 16092
intro 16093
intro 16094
gen 16095
intro 16096
gen 16097
mp 15872 15896 16098
intro 16099
gen 16100
mp 3889 15863 16101
intro 16102
= 51 1
imp 16104 89
imp 251 16105
spec 204 51 5270
spec 16106 1 16107
mp 251 5270 5270
intro 16109
intro 16110
mp 263 5270 16111
intro 16112
dne 16113
mp 251 16108 16114
subst 258 1 51 5270 5756
mp 16104 16115 16116
intro 16117
spec 3879 1 5270
mp 2646 16119 5270
mp 256 16118 16120
intro 16121
intro 16122
gen 16123
mp 3883 16103 16124
intro 16125
spec 3877 1 5270
spec 3876 51 16127
mp 2646 16128 5270
spec 97 1 5270
mp 97 16129 16130
intro 16131
gen 16132
mp 3880 16126 16133
intro 16134
imp 720 2507
imp 136 16136
spec 229 5 5270
spec 16137 1 16138
imp 207 136
imp 395 16140
spec 3211 5 5270
spec 16141 1 16142
mp 1577 16143 5270
mp 207 16144 5270
mp 123 16139 16145
spec 3211 1 5270
spec 3210 5 16147
mp 255 16148 5270
mp 1501 16149 5270
mp 219 16146 16150
mp 119 5270 16151
intro 16152
subst 274 5 0 5270 11346
subst 119 0 5 16154 5270
intro 16155
= 48 17
imp 16157 89
all 16158
imp 16159 89
spec 3873 5 5270
subst 273 1 0 5270 5270
mp 16160 16161 16162
mp 285 16156 16163
subst 258 1 5 16164 5756
mp 119 5270 16165
intro 16166
mp 207 16153 16167
intro 16168
dne 16169
mp 119 5270 16170
intro 16171
subst 258 1 0 5270 5756
subst 2507 0 1 16173 5270
intro 16174
spec 3873 1 5270
subst 255 5 0 5270 5270
mp 3872 16176 16177
mp 206 16175 16178
mp 119 5270 16179
intro 16180
mp 1501 16172 16181
intro 16182
dne 16183
intro 16184
intro 16185
gen 16186
gen 16187
mp 3878 16135 16188
intro 16189
spec 49 1 5270
* 0 5
= 1 16192
refl 48
law 16194
subst 16193 48 5 5270 16195
subst 2507 48 0 16191 16196
mp 285 5270 16197
intro 16198
gen 16199
mp 3871 5270 16200
intro 16201
dne 16202
intro 16203
gen 16204
mp 3874 16190 16205
intro 16206
imp 2710 2256
+ 2020 5
= 16209 350
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 13096 16214
imp 16215 89
imp 9667 16216
imp 16217 89
imp 16208 16218
imp 16219 89
imp 16220 89
all 16221
imp 285 3044
= 1552 476
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 425 16228
imp 16229 89
imp 682 16230
imp 16231 89
imp 16223 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
spec 1567 127 5270
spec 16237 142 16238
= 17 8078
* 2719 532
= 184 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 498
all 16246
all 16247
* 532 324
s 16249
* 16250 5
s 16251
= 349 16252
imp 16253 89
all 16254
imp 16255 89
* 1 16252
+ 16257 127
= 17 16258
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
imp 16256 16263
imp 16264 89
imp 16265 89
imp 16248 16266
imp 16267 89
imp 16268 89
imp 303 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 13230
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
* 4104 478
= 184 16285
imp 16286 89
all 16287
imp 16288 89
imp 16289 498
all 16290
all 16291
* 478 503
s 16293
* 16294 5
s 16295
= 349 16296
imp 16297 89
all 16298
imp 16299 89
* 1 16296
+ 16301 127
= 17 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
imp 16309 89
imp 16292 16310
imp 16311 89
imp 16312 89
imp 303 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 1522
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
spec 1531 1717 5270
spec 16329 350 16330
= 127 15453
imp 5193 1976
imp 536 5210
all 16334
all 16335
imp 16336 3032
imp 16337 89
imp 16338 89
imp 303 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 1495
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 13213
imp 16353 89
imp 16354 89
imp 3052 16355
imp 16356 89
imp 16357 89
imp 16333 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 5188 16363
imp 5255 287
imp 16365 89
imp 16364 16366
imp 16367 89
imp 16368 89
imp 3043 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
imp 16321 13643
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 11716 13277
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
= 5 12965
imp 16384 16385
imp 16379 16386
* 4133 2719
= 184 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 498
all 16393
all 16394
s 16241
* 16396 5
s 16397
= 349 16398
imp 16399 89
all 16400
imp 16401 89
* 1 16398
+ 16403 127
= 17 16404
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16402 16409
imp 16410 89
imp 16411 89
imp 16395 16412
imp 16413 89
imp 16414 89
imp 303 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16423 13696
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
imp 11848 13738
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
= 5 12277
imp 16433 16434
imp 16428 16435
all 16436
* 4096 324
= 184 16438
imp 16439 89
all 16440
imp 16441 89
imp 16442 498
all 16443
all 16444
* 4104 476
s 16446
* 16447 5
s 16448
= 349 16449
imp 16450 89
all 16451
imp 16452 89
* 1 16449
+ 16454 127
= 17 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16453 16460
imp 16461 89
imp 16462 89
imp 16445 16463
imp 16464 89
imp 16465 89
imp 303 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 13800
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 13848
all 16480
all 16481
spec 3835 476 5270
mp 2709 16483 5270
spec 16482 142 16484
spec 16437 1 16485
spec 16387 17 16486
mp 16282 16487 5270
mp 16374 16488 5270
+ 16241 304
= 184 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 498
all 16495
all 16496
+ 16249 350
s 16498
* 16499 5
s 16500
= 349 16501
imp 16502 89
all 16503
imp 16504 89
* 1 16501
+ 16506 127
= 17 16507
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
imp 16505 16512
imp 16513 89
imp 16514 89
imp 16497 16515
imp 16516 89
imp 16517 89
imp 303 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 13593
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
+ 16285 324
= 184 16532
imp 16533 89
all 16534
imp 16535 89
imp 16536 498
all 16537
all 16538
+ 16293 476
s 16540
* 16541 5
s 16542
= 349 16543
imp 16544 89
all 16545
imp 16546 89
* 1 16543
+ 16548 127
= 17 16549
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 16547 16554
imp 16555 89
imp 16556 89
imp 16539 16557
imp 16558 89
imp 16559 89
imp 303 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 6288 6906
imp 285 6906
imp 4475 6305
all 16571
all 16572
imp 16573 9402
imp 16574 89
imp 16575 89
imp 303 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 1495
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
imp 16589 13260
imp 16590 89
imp 16591 89
imp 16570 16592
imp 16593 89
imp 16594 89
imp 16569 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 6283 16600
imp 6350 2710
imp 16602 89
imp 16601 16603
imp 16604 89
imp 16605 89
imp 16568 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16321 13277
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 8077
imp 16611 16617
+ 16388 503
= 184 16619
imp 16620 89
all 16621
imp 16622 89
imp 16623 498
all 16624
all 16625
s 16490
* 16627 5
s 16628
= 349 16629
imp 16630 89
all 16631
imp 16632 89
* 1 16629
+ 16634 127
= 17 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 16633 16640
imp 16641 89
imp 16642 89
imp 16626 16643
imp 16644 89
imp 16645 89
imp 303 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16654 13696
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16423 13738
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 16664 119
imp 16659 16665
all 16666
* 4096 4104
+ 16668 324
= 184 16669
imp 16670 89
all 16671
imp 16672 89
imp 16673 498
all 16674
all 16675
+ 16285 476
s 16677
* 16678 5
s 16679
= 349 16680
imp 16681 89
all 16682
imp 16683 89
* 1 16680
+ 16685 127
= 17 16686
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16684 16691
imp 16692 89
imp 16693 89
imp 16676 16694
imp 16695 89
imp 16696 89
imp 303 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 13800
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
= 184 16668
imp 16711 89
all 16712
imp 16713 89
imp 16714 498
all 16715
all 16716
s 16285
* 16718 5
s 16719
= 349 16720
imp 16721 89
all 16722
imp 16723 89
* 1 16720
+ 16725 127
= 17 16726
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
imp 16724 16731
imp 16732 89
imp 16733 89
imp 16717 16734
imp 16735 89
imp 16736 89
imp 303 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 16745 13842
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 119
imp 16710 16751
all 16752
all 16753
imp 13379 16754
* 6189 503
+ 16756 324
= 184 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 498
all 16762
all 16763
* 4133 304
+ 16765 476
s 16766
* 16767 5
s 16768
= 349 16769
imp 16770 89
all 16771
imp 16772 89
* 1 16769
+ 16774 127
= 17 16775
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 16773 16780
imp 16781 89
imp 16782 89
imp 16764 16783
imp 16784 89
imp 16785 89
imp 303 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 6835 287
imp 1843 6853
all 16796
all 16797
imp 16798 1863
imp 16799 89
imp 16800 89
imp 303 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 16809 1495
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 1501 6882
imp 6876 16815
imp 16816 89
imp 16814 16817
imp 16818 89
imp 16819 89
imp 2264 16820
imp 16821 89
imp 16822 89
imp 16795 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 6830 16828
imp 6898 1347
imp 16830 89
imp 16829 16831
imp 16832 89
imp 16833 89
imp 16794 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
= 184 16756
imp 16840 89
all 16841
imp 16842 89
imp 16843 498
all 16844
all 16845
s 16765
* 16847 5
s 16848
= 349 16849
imp 16850 89
all 16851
imp 16852 89
* 1 16849
+ 16854 127
= 17 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16853 16860
imp 16861 89
imp 16862 89
imp 16846 16863
imp 16864 89
imp 16865 89
imp 303 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 6835 1347
imp 573 6853
all 16876
all 16877
imp 16878 593
imp 16879 89
imp 16880 89
imp 303 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 16889 1495
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
imp 16894 16817
imp 16895 89
imp 16896 89
imp 1479 16897
imp 16898 89
imp 16899 89
imp 16875 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
imp 6830 16905
imp 6898 285
imp 16907 89
imp 16906 16908
imp 16909 89
imp 16910 89
imp 16874 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 16916 119
imp 16839 16917
all 16918
all 16919
imp 13416 16920
all 16921
spec 3381 476 5270
spec 16922 142 16923
spec 16755 5 16924
+ 2757 17
= 16926 476
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
imp 308 16931
= 5 350
imp 6906 16933
imp 16932 89
imp 13363 16935
imp 16936 89
imp 16934 16937
mp 16936 5270 5270
intro 16939
intro 16940
mp 16938 5270 16941
intro 16942
dne 16943
spec 13479 476 13484
mp 13477 16945 14933
mp 2698 5270 5270
intro 16947
intro 16948
mp 2708 5270 16949
intro 16950
dne 16951
mp 2698 16946 16952
mp 13363 16944 16953
mp 308 5270 5270
intro 16955
intro 16956
mp 16932 16954 16957
intro 16958
dne 16959
mp 308 16925 16960
spec 16667 127 16961
spec 16618 1 16962
imp 1184 16606
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
+ 13354 5
+ 13364 17
= 1 16970
imp 16938 89
imp 6906 1976
imp 13379 13367
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 13363 16978
imp 16979 89
imp 16973 16980
imp 16981 89
imp 7033 2710
* 324 476
+ 16984 1
= 16985 304
imp 16986 89
imp 13416 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 13400 16992
imp 16993 89
imp 16983 16994
imp 16995 89
imp 7033 2983
+ 5131 5
= 16998 304
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 13379 17003
imp 17004 89
imp 13400 17005
imp 17006 89
imp 16997 17007
imp 17008 89
imp 17009 13366
imp 16996 17010
= 13436 324
imp 17012 89
imp 13450 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 8920 17018
imp 17019 89
imp 8576 17020
imp 17021 89
imp 8185 2703
+ 5234 5
= 17024 324
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 13416 17029
imp 17030 89
imp 8920 17031
imp 17032 89
imp 17023 17033
imp 17034 89
imp 17035 13419
imp 17022 17036
all 17037
= 1444 503
imp 17039 89
imp 1443 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 916 17045
imp 17046 89
imp 1348 17047
imp 17048 89
imp 1347 5182
= 1534 503
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
imp 846 17055
imp 17056 89
imp 916 17057
imp 17058 89
imp 17050 17059
imp 17060 89
= 1426 324
imp 17061 17062
imp 17049 17063
all 17064
all 17065
spec 2530 350 5270
spec 17066 476 17067
spec 17038 142 17068
spec 17011 5 17069
mp 16982 17070 5270
mp 16972 17071 5270
refl 16969
law 17073
subst 16971 16969 350 17072 17074
subst 16968 350 16969 17075 5270
mp 16531 16963 17076
mp 16282 17077 5270
subst 8077 1 15453 16489 17078
mp 16332 5270 17079
intro 17080
gen 17081
mp 16284 16331 17082
intro 17083
dne 17084
mp 16240 5270 17085
intro 17086
gen 17087
mp 16222 16239 17088
intro 17089
dne 17090
intro 17091
intro 17092
gen 17093
gen 17094
intro 17095
intro 17096
gen 17097
gen 17098
gen 17099
mp 3868 16207 17100
intro 17101
* 503 542
= 184 17103
imp 17104 89
all 17105
imp 17106 89
imp 17107 498
all 17108
all 17109
* 304 577
s 17111
* 17112 5
s 17113
= 349 17114
imp 17115 89
all 17116
imp 17117 89
* 1 17114
+ 17119 127
= 17 17120
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 17118 17125
imp 17126 89
imp 17127 89
imp 17110 17128
imp 17129 89
imp 17130 89
imp 303 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 3155
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
= 184 542
imp 17145 89
all 17146
imp 17147 89
imp 17148 498
all 17149
all 17150
s 577
* 17152 5
s 17153
= 349 17154
imp 17155 89
all 17156
imp 17157 89
* 1 17154
+ 17159 127
= 17 17160
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
imp 17158 17165
imp 17166 89
imp 17167 89
imp 17151 17168
imp 17169 89
imp 17170 89
imp 303 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 3823
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
+ 1 183
= 5 17185
imp 17184 17186
imp 17144 17187
all 17188
all 17189
imp 3833 17190
all 17191
* 324 0
= 184 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 498
all 17198
all 17199
* 476 0
s 17201
* 17202 5
s 17203
= 349 17204
imp 17205 89
all 17206
imp 17207 89
* 1 17204
+ 17209 127
= 17 17210
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 17208 17215
imp 17216 89
imp 17217 89
imp 17200 17218
imp 17219 89
imp 17220 89
imp 303 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
imp 17229 2290
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 2187 2317
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
+ 1 0
= 5 17240
imp 17239 17241
imp 17234 17242
all 17243
all 17244
ind 3833
= 1 14443
add0 1
law 17248
refl 17240
law 17250
subst 17247 17240 1 17249 17251
imp 2187 2290
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 2187 3092
imp 17258 89
imp 17259 89
all 17260
imp 17261 89
imp 2187 3823
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 17267 2507
imp 17262 17268
imp 2187 3309
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 2187 3369
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 119
imp 17274 17280
all 17281
imp 17239 119
imp 17257 17283
all 17284
all 17285
spec 2327 0 5270
spec 17286 17 17287
spec 17282 5 17288
spec 17269 1 17289
imp 1184 3092
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
* 17 0
mul0 17
law 17297
subst 17295 17296 0 17298 5270
mp 17257 17290 17299
mp 17239 17300 5270
subst 2507 1 17240 17252 17301
intro 17302
intro 17303
gen 17304
gen 17305
mp 17245 17246 17306
imp 3374 89
all 17308
* 478 532
= 184 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 498
all 17315
all 17316
s 3745
* 17318 5
s 17319
= 349 17320
imp 17321 89
all 17322
imp 17323 89
* 1 17320
+ 17325 127
= 17 17326
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 17324 17331
imp 17332 89
imp 17333 89
imp 17317 17334
imp 17335 89
imp 17336 89
imp 303 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 1522
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
spec 1531 784 5270
spec 17353 127 17354
+ 5 348
= 17 17356
imp 3043 13166
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
all 17363
imp 11716 1522
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
spec 1531 127 5270
spec 17372 142 17373
+ 17 540
= 127 17375
= 577 0
imp 17377 285
= 64 1847
imp 17379 89
imp 5121 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17377 89
imp 17386 5136
imp 5130 17387
imp 17388 89
imp 17385 17389
imp 17390 89
imp 17391 89
imp 17378 17392
imp 17393 89
imp 17394 89
imp 5091 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 2709 17400
imp 17401 5154
imp 17402 89
imp 17403 89
all 17404
= 1847 0
imp 17406 285
= 64 542
imp 17408 89
imp 378 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 17406 89
imp 17415 396
imp 389 17416
imp 17417 89
imp 17414 17418
imp 17419 89
imp 17420 89
imp 17407 17421
imp 17422 89
imp 17423 89
imp 286 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 280 17429
imp 17430 414
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
spec 1419 540 5270
spec 17435 350 17436
+ 127 351
= 142 17438
+ 25 51
+ 13 51
+ 142 577
= 17441 17442
+ 5 350
imp 11716 13326
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
* 2719 478
= 184 17450
imp 17451 89
all 17452
imp 17453 89
imp 17454 498
all 17455
all 17456
s 3248
* 17458 5
s 17459
= 349 17460
imp 17461 89
all 17462
imp 17463 89
* 1 17460
+ 17465 127
= 17 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 17464 17471
imp 17472 89
imp 17473 89
imp 17457 17474
imp 17475 89
imp 17476 89
imp 303 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 16369
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
* 4104 2719
= 184 17491
imp 17492 89
all 17493
imp 17494 89
imp 17495 498
all 17496
all 17497
s 17310
* 17499 5
s 17500
= 349 17501
imp 17502 89
all 17503
imp 17504 89
* 1 17501
+ 17506 127
= 17 17507
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
imp 17505 17512
imp 17513 89
imp 17514 89
imp 17498 17515
imp 17516 89
imp 17517 89
imp 303 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 6288 2710
imp 482 6305
all 17528
all 17529
imp 17530 7214
imp 17531 89
imp 17532 89
imp 303 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 1495
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 13260
imp 17547 89
imp 17548 89
imp 7181 17549
imp 17550 89
imp 17551 89
imp 17527 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 6283 17557
imp 6350 1976
imp 17559 89
imp 17558 17560
imp 17561 89
imp 17562 89
imp 17526 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 11848 13277
imp 17569 89
imp 17570 89
all 17571
imp 17572 89
= 127 12277
imp 17573 17574
imp 17568 17575
* 4133 4104
= 184 17577
imp 17578 89
all 17579
imp 17580 89
imp 17581 498
all 17582
all 17583
s 17450
* 17585 5
s 17586
= 349 17587
imp 17588 89
all 17589
imp 17590 89
* 1 17587
+ 17592 127
= 17 17593
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
imp 17591 17598
imp 17599 89
imp 17600 89
imp 17584 17601
imp 17602 89
imp 17603 89
imp 303 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 17612 13696
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 12017 13738
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
+ 1 304
= 5 17623
imp 17622 17624
imp 17617 17625
all 17626
spec 17627 17 5270
spec 17576 5 17628
mp 17490 17629 5270
mp 17449 17630 5270
subst 1471 17 17444 17631 11118
+ 17 476
+ 17633 5
+ 17634 51
+ 1 577
= 17635 17636
= 184 4274
imp 17638 89
all 17639
imp 17640 89
imp 17641 498
all 17642
all 17643
s 504
* 17645 5
s 17646
= 349 17647
imp 17648 89
all 17649
imp 17650 89
* 1 17647
+ 17652 127
= 17 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17651 17658
imp 17659 89
imp 17660 89
imp 17644 17661
imp 17662 89
imp 17663 89
imp 303 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 17672 13593
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 6288 1976
imp 536 6305
all 17679
all 17680
imp 17681 3032
imp 17682 89
imp 17683 89
imp 303 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 1495
imp 17693 89
imp 17694 89
all 17695
imp 17696 89
imp 17697 13260
imp 17698 89
imp 17699 89
imp 3052 17700
imp 17701 89
imp 17702 89
imp 17678 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 6283 17708
imp 6350 287
imp 17710 89
imp 17709 17711
imp 17712 89
imp 17713 89
imp 11848 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
= 184 4141
imp 17720 89
all 17721
imp 17722 89
imp 17723 498
all 17724
all 17725
s 3098
* 17727 5
s 17728
= 349 17729
imp 17730 89
all 17731
imp 17732 89
* 1 17729
+ 17734 127
= 17 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 17733 17740
imp 17741 89
imp 17742 89
imp 17726 17743
imp 17744 89
imp 17745 89
imp 303 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 17754 16606
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 5224 17409
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17415 5239
imp 5233 17765
imp 17766 89
imp 17764 17767
imp 17768 89
imp 17769 89
imp 17407 17770
imp 17771 89
imp 17772 89
imp 5194 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 5188 17778
imp 17779 5257
imp 17780 89
= 142 25
imp 17781 17782
imp 17759 17783
imp 17719 17784
imp 6464 2710
imp 482 6481
all 17787
all 17788
imp 17789 7214
imp 17790 89
imp 17791 89
imp 303 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 17800 1495
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 13679
imp 17806 89
imp 17807 89
imp 7181 17808
imp 17809 89
imp 17810 89
imp 17786 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 6459 17816
imp 6526 1976
imp 17818 89
imp 17817 17819
imp 17820 89
imp 17821 89
imp 12017 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
= 184 4105
imp 17828 89
all 17829
imp 17830 89
imp 17831 498
all 17832
all 17833
s 4274
* 17835 5
s 17836
= 349 17837
imp 17838 89
all 17839
imp 17840 89
* 1 17837
+ 17842 127
= 17 17843
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
imp 17841 17848
imp 17849 89
imp 17850 89
imp 17834 17851
imp 17852 89
imp 17853 89
imp 303 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
all 17860
imp 17861 89
imp 17862 13696
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
= 542 0
imp 17868 285
= 64 504
imp 17870 89
imp 6319 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17868 89
imp 17877 6334
imp 6328 17878
imp 17879 89
imp 17876 17880
imp 17881 89
imp 17882 89
imp 17869 17883
imp 17884 89
imp 17885 89
imp 6289 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 6283 17891
imp 17892 6352
imp 17893 89
= 5 128
imp 17894 17895
imp 17867 17896
imp 17827 17897
all 17898
imp 6572 1976
imp 536 6589
all 17901
all 17902
imp 17903 3032
imp 17904 89
imp 17905 89
imp 303 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 17914 1495
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17919 13783
imp 17920 89
imp 17921 89
imp 3052 17922
imp 17923 89
imp 17924 89
imp 17900 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 6567 17930
imp 6634 287
imp 17932 89
imp 17931 17933
imp 17934 89
imp 17935 89
imp 12928 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
= 184 6197
imp 17942 89
all 17943
imp 17944 89
imp 17945 498
all 17946
all 17947
s 4141
* 17949 5
s 17950
= 349 17951
imp 17952 89
all 17953
imp 17954 89
* 1 17951
+ 17956 127
= 17 17957
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 17955 17962
imp 17963 89
imp 17964 89
imp 17948 17965
imp 17966 89
imp 17967 89
imp 303 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 17976 13800
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
= 504 0
imp 17982 285
= 64 3098
imp 17984 89
imp 6495 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17982 89
imp 17991 6510
imp 6504 17992
imp 17993 89
imp 17990 17994
imp 17995 89
imp 17996 89
imp 17983 17997
imp 17998 89
imp 17999 89
imp 6465 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 6459 18005
imp 18006 6528
imp 18007 89
imp 18008 3190
imp 17981 18009
imp 17941 18010
all 18011
all 18012
imp 9239 3092
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
= 184 6400
imp 18019 89
all 18020
imp 18021 89
imp 18022 498
all 18023
all 18024
s 4105
* 18026 5
s 18027
= 349 18028
imp 18029 89
all 18030
imp 18031 89
* 1 18028
+ 18033 127
= 17 18034
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 18032 18039
imp 18040 89
imp 18041 89
imp 18025 18042
imp 18043 89
imp 18044 89
imp 303 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 3155
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
= 3098 0
imp 18059 285
= 64 4274
imp 18061 89
imp 1831 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 18059 89
imp 18068 1839
imp 1801 18069
imp 18070 89
imp 18067 18071
imp 18072 89
imp 18073 89
imp 18060 18074
imp 18075 89
imp 18076 89
imp 2104 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 2262 18082
imp 18083 3187
imp 18084 89
imp 18085 3190
imp 18058 18086
imp 18018 18087
all 18088
all 18089
all 18090
spec 3197 350 5270
spec 18091 476 18092
spec 18013 5 18093
spec 17899 127 18094
spec 17785 1 18095
mp 17449 18096 5270
mp 17677 18097 5270
mp 17403 18098 5270
subst 2256 127 8 18099 5354
= 17635 1
+ 1 17444
+ 51 18102
+ 8 351
+ 18 577
= 1 18105
= 18105 1
+ 51 350
+ 13 18108
+ 51 476
+ 8088 18110
= 18111 1
+ 51 17444
+ 1 18113
+ 5 673
= 18115 5377
spec 34 1 5270
spec 33 51 18117
spec 18116 17444 18118
+ 5 18108
+ 1 18120
+ 17 18110
+ 5 18122
= 18123 8
spec 15460 350 15465
refl 18121
law 18126
subst 18124 18120 18113 18125 18127
+ 8088 1
= 18129 31
spec 23 1 5270
spec 22 5 18131
spec 18130 18108 18132
subst 18112 18121 18114 18128 18133
subst 18112 18114 18103 18119 18134
+ 13 351
+ 8088 577
= 18137 18129
= 577 1
spec 12278 51 12279
+ 476 51
= 1 18141
= 18141 1
+ 476 0
s 18144
= 18145 208
add0 350
law 18147
refl 15258
law 18149
subst 18146 15257 350 18148 18150
addS 350 0
law 18152
subst 18143 15258 351 18151 18153
refl 15626
law 18155
subst 18142 15626 351 18154 18156
subst 18139 15626 18108 18140 18157
refl 18136
law 18159
subst 18138 351 18108 18158 18160
= 18105 17636
spec 14437 1 14438
refl 18104
law 18164
subst 18162 8 13 18163 18165
subst 18107 18136 18109 18161 18166
subst 18107 18109 18103 18135 18167
subst 18106 18104 18103 18168 18165
+ 18102 51
+ 5 17633
+ 18171 51
= 18172 1
+ 17444 51
+ 1 18174
+ 17633 51
+ 5 18176
= 18177 8
= 18176 1
+ 5 15626
+ 17 18141
= 18181 25
refl 18180
law 18183
subst 18182 15626 18108 18140 18184
+ 17633 1
+ 17 1970
= 18186 18187
spec 8133 350 8134
spec 18188 51 18189
subst 18179 18180 18120 18185 18190
subst 18179 18120 18113 18125 18191
refl 18175
law 18193
subst 18178 18174 18113 18192 18194
+ 18171 1
+ 5 18186
= 18196 18197
spec 22 17444 18131
spec 18198 51 18199
subst 18173 18175 18114 18195 18200
subst 18173 18114 18103 18119 18201
= 17635 3611
+ 17444 1
= 17634 1
+ 5 12965
spec 15463 1 15464
spec 32 350 18207
+ 476 5
+ 17 18209
= 18210 25
spec 12278 1 12279
refl 15524
law 18213
subst 18211 1895 12965 18212 18214
spec 18188 1 18189
subst 18205 15524 18206 18215 18216
subst 18205 18206 18102 18208 18217
+ 18204 51
refl 18219
law 18220
subst 18203 18204 18102 18218 18221
subst 18101 18170 18103 18202 18222
subst 18101 18103 18104 18169 18223
subst 17637 8 127 18100 18224
subst 17443 17444 17 17632 18225
* 2719 4274
= 184 18227
imp 18228 89
all 18229
imp 18230 89
imp 18231 498
all 18232
all 18233
s 3621
* 18235 5
s 18236
= 349 18237
imp 18238 89
all 18239
imp 18240 89
* 1 18237
+ 18242 127
= 17 18243
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 18241 18248
imp 18249 89
imp 18250 89
imp 18234 18251
imp 18252 89
imp 18253 89
imp 303 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 5193 6906
imp 4475 5210
all 18264
all 18265
imp 18266 9402
imp 18267 89
imp 18268 89
imp 303 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 1495
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18282 13213
imp 18283 89
imp 18284 89
imp 16570 18285
imp 18286 89
imp 18287 89
imp 18263 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 5188 18293
imp 5255 2710
imp 18295 89
imp 18294 18296
imp 18297 89
imp 18298 89
imp 18262 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
* 4104 4141
= 184 18305
imp 18306 89
all 18307
imp 18308 89
imp 18309 498
all 18310
all 18311
* 478 3098
s 18313
* 18314 5
s 18315
= 349 18316
imp 18317 89
all 18318
imp 18319 89
* 1 18316
+ 18321 127
= 17 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18320 18327
imp 18328 89
imp 18329 89
imp 18312 18330
imp 18331 89
imp 18332 89
imp 303 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 6288 7033
imp 285 7033
imp 4270 6305
all 18344
all 18345
imp 18346 12006
imp 18347 89
imp 18348 89
imp 303 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18357 1495
imp 18358 89
imp 18359 89
all 18360
imp 18361 89
imp 18362 13260
imp 18363 89
imp 18364 89
imp 18343 18365
imp 18366 89
imp 18367 89
imp 18342 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 6283 18373
imp 6350 6906
imp 18375 89
imp 18374 18376
imp 18377 89
imp 18378 89
imp 18341 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
+ 128 51
= 350 18385
imp 17781 18386
imp 17568 18387
imp 18384 18388
* 4133 4105
= 184 18390
imp 18391 89
all 18392
imp 18393 89
imp 18394 498
all 18395
all 18396
s 18227
* 18398 5
s 18399
= 349 18400
imp 18401 89
all 18402
imp 18403 89
* 1 18400
+ 18405 127
= 17 18406
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
imp 18404 18411
imp 18412 89
imp 18413 89
imp 18397 18414
imp 18415 89
imp 18416 89
imp 303 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 6464 8185
imp 285 8185
imp 4137 6481
all 18428
all 18429
imp 18430 8204
imp 18431 89
imp 18432 89
imp 303 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 1495
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
imp 18446 13679
imp 18447 89
imp 18448 89
imp 18427 18449
imp 18450 89
imp 18451 89
imp 18426 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 6459 18457
imp 6526 7033
imp 18459 89
imp 18458 18460
imp 18461 89
imp 18462 89
imp 18425 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
= 476 3734
imp 17894 18469
imp 17617 18470
imp 18468 18471
all 18472
* 4096 6197
= 184 18474
imp 18475 89
all 18476
imp 18477 89
imp 18478 498
all 18479
all 18480
s 18305
* 18482 5
s 18483
= 349 18484
imp 18485 89
all 18486
imp 18487 89
* 1 18484
+ 18489 127
= 17 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
imp 18488 18495
imp 18496 89
imp 18497 89
imp 18481 18498
imp 18499 89
imp 18500 89
imp 303 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 18509 17936
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
* 4096 4133
= 184 18515
imp 18516 89
all 18517
imp 18518 89
imp 18519 498
all 18520
all 18521
s 17491
* 18523 5
s 18524
= 349 18525
imp 18526 89
all 18527
imp 18528 89
* 1 18525
+ 18530 127
= 17 18531
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
imp 18529 18536
imp 18537 89
imp 18538 89
imp 18522 18539
imp 18540 89
imp 18541 89
imp 303 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
imp 18550 13800
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18008 3735
imp 18555 18556
imp 18514 18557
all 18558
all 18559
* 6189 504
= 184 18561
imp 18562 89
all 18563
imp 18564 89
imp 18565 498
all 18566
all 18567
* 4133 1847
s 18569
* 18570 5
s 18571
= 349 18572
imp 18573 89
all 18574
imp 18575 89
* 1 18572
+ 18577 127
= 17 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18576 18583
imp 18584 89
imp 18585 89
imp 18568 18586
imp 18587 89
imp 18588 89
imp 303 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 6835 1976
imp 536 6853
all 18599
all 18600
imp 18601 3032
imp 18602 89
imp 18603 89
imp 303 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
all 18610
imp 18611 89
imp 18612 1495
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
imp 18617 16817
imp 18618 89
imp 18619 89
imp 3052 18620
imp 18621 89
imp 18622 89
imp 18598 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 6830 18628
imp 6898 287
imp 18630 89
imp 18629 18631
imp 18632 89
imp 18633 89
imp 18597 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 16874 16834
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 6603 3708
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 3714 6618
imp 6612 18650
imp 18651 89
imp 18649 18652
imp 18653 89
imp 18654 89
imp 3706 18655
imp 18656 89
imp 18657 89
imp 6573 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 6567 18663
imp 18664 6636
imp 18665 89
imp 18666 3735
imp 18644 18667
imp 18639 18668
all 18669
all 18670
all 18671
imp 5188 18672
spec 3743 476 5270
spec 18673 350 18674
mp 2709 18675 5270
spec 18560 142 18676
spec 18473 17 18677
spec 18389 1 18678
mp 18304 18679 5270
mp 17490 18680 5270
mp 17403 18681 5270
subst 12915 17440 17438 18226 18682
mp 17439 5270 18683
intro 18684
gen 18685
mp 17405 17437 18686
intro 18687
dne 18688
mp 17376 5270 18689
intro 18690
gen 18691
mp 17364 17374 18692
intro 18693
dne 18694
mp 17357 5270 18695
intro 18696
gen 18697
mp 17309 17355 18698
intro 18699
dne 18700
intro 18701
intro 18702
gen 18703
gen 18704
intro 18705
gen 18706
mp 17192 17307 18707
intro 18708
gen 18709
mp 3836 17102 18710
intro 18711
= 350 208
imp 18713 89
all 18714
spec 773 142 5270
spec 13479 142 13484
mp 13477 18717 14933
mp 1801 5270 5270
intro 18719
intro 18720
mp 3049 5270 18721
intro 18722
dne 18723
mp 1801 18718 18724
mp 9203 18716 18725
+ 18 51
= 127 18727
+ 17450 304
= 184 18729
imp 18730 89
all 18731
imp 18732 89
imp 18733 498
all 18734
all 18735
+ 3248 350
s 18737
* 18738 5
s 18739
= 349 18740
imp 18741 89
all 18742
imp 18743 89
* 1 18740
+ 18745 127
= 17 18746
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 18744 18751
imp 18752 89
imp 18753 89
imp 18736 18754
imp 18755 89
imp 18756 89
imp 303 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 13230
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
all 18771
+ 17491 324
= 184 18773
imp 18774 89
all 18775
imp 18776 89
imp 18777 498
all 18778
all 18779
+ 17310 476
s 18781
* 18782 5
s 18783
= 349 18784
imp 18785 89
all 18786
imp 18787 89
* 1 18784
+ 18789 127
= 17 18790
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
imp 18788 18795
imp 18796 89
imp 18797 89
imp 18780 18798
imp 18799 89
imp 18800 89
imp 303 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 1522
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
+ 2813 1
spec 1531 18818 5270
spec 18817 350 18819
+ 2810 51
= 142 18821
= 3629 0
imp 18823 285
= 64 17103
imp 18825 89
imp 5224 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18823 89
imp 18832 5239
imp 5233 18833
imp 18834 89
imp 18831 18835
imp 18836 89
imp 18837 89
imp 18824 18838
imp 18839 89
imp 18840 89
imp 5194 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 5188 18846
imp 18847 5257
imp 18848 89
imp 18849 89
all 18850
= 17103 0
imp 18852 285
= 64 3621
imp 18854 89
imp 378 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 18852 89
imp 18861 396
imp 389 18862
imp 18863 89
imp 18860 18864
imp 18865 89
imp 18866 89
imp 18853 18867
imp 18868 89
imp 18869 89
imp 286 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 280 18875
imp 18876 414
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
* 476 351
spec 1419 18882 5270
spec 18881 476 18883
+ 142 127
+ 18885 51
= 350 18886
+ 11598 51
= 13 18888
imp 17526 16606
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 18809 13643
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
+ 17577 503
= 184 18900
imp 18901 89
all 18902
imp 18903 89
imp 18904 498
all 18905
all 18906
s 18729
* 18908 5
s 18909
= 349 18910
imp 18911 89
all 18912
imp 18913 89
* 1 18910
+ 18915 127
= 17 18916
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
imp 18914 18921
imp 18922 89
imp 18923 89
imp 18907 18924
imp 18925 89
imp 18926 89
imp 303 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 6464 1976
imp 536 6481
all 18937
all 18938
imp 18939 3032
imp 18940 89
imp 18941 89
imp 303 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18950 1495
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 13679
imp 18956 89
imp 18957 89
imp 3052 18958
imp 18959 89
imp 18960 89
imp 18936 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 6459 18966
imp 6526 287
imp 18968 89
imp 18967 18969
imp 18970 89
imp 18971 89
imp 18935 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 17612 13738
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 18982 2507
imp 18977 18983
+ 18515 532
= 184 18985
imp 18986 89
all 18987
imp 18988 89
imp 18989 498
all 18990
all 18991
s 18773
* 18993 5
s 18994
= 349 18995
imp 18996 89
all 18997
imp 18998 89
* 1 18995
+ 19000 127
= 17 19001
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
imp 18999 19006
imp 19007 89
imp 19008 89
imp 18992 19009
imp 19010 89
imp 19011 89
imp 303 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 13800
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 18550 13842
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
imp 19030 119
imp 19025 19031
all 19032
= 349 324
imp 19034 89
all 19035
imp 19036 89
* 6189 4096
+ 19038 324
= 184 19039
imp 19040 89
all 19041
imp 19042 89
imp 19043 498
all 19044
all 19045
+ 17577 476
s 19047
* 19048 5
s 19049
= 349 19050
imp 19051 89
all 19052
imp 19053 89
* 1 19050
+ 19055 127
= 17 19056
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 19054 19061
imp 19062 89
imp 19063 89
imp 19046 19064
imp 19065 89
imp 19066 89
imp 303 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 16834
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
= 184 19038
imp 19081 89
all 19082
imp 19083 89
imp 19084 498
all 19085
all 19086
s 17577
* 19088 5
s 19089
= 349 19090
imp 19091 89
all 19092
imp 19093 89
* 1 19090
+ 19095 127
= 17 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 19094 19101
imp 19102 89
imp 19103 89
imp 19087 19104
imp 19105 89
imp 19106 89
imp 303 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19115 16911
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
imp 19120 119
imp 19080 19121
all 19122
all 19123
imp 13416 19124
* 6392 503
+ 19126 324
= 184 19127
imp 19128 89
all 19129
imp 19130 89
imp 19131 498
all 19132
all 19133
* 4096 304
+ 19135 476
s 19136
* 19137 5
s 19138
= 349 19139
imp 19140 89
all 19141
imp 19142 89
* 1 19139
+ 19144 127
= 17 19145
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
imp 19143 19150
imp 19151 89
imp 19152 89
imp 19134 19153
imp 19154 89
imp 19155 89
imp 303 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 9276 1495
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 1501 6976
imp 6969 19170
imp 19171 89
imp 19169 19172
imp 19173 89
imp 19174 89
imp 2264 19175
imp 19176 89
imp 19177 89
imp 9261 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 6917 19183
imp 19184 9298
imp 19185 89
imp 19186 89
imp 19164 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
= 184 19126
imp 19193 89
all 19194
imp 19195 89
imp 19196 498
all 19197
all 19198
s 19135
* 19200 5
s 19201
= 349 19202
imp 19203 89
all 19204
imp 19205 89
* 1 19202
+ 19207 127
= 17 19208
imp 19209 89
all 19210
imp 19211 89
imp 19212 89
imp 19206 19213
imp 19214 89
imp 19215 89
imp 19199 19216
imp 19217 89
imp 19218 89
imp 303 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 8160 1495
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 19172
imp 19233 89
imp 19234 89
imp 1479 19235
imp 19236 89
imp 19237 89
imp 8146 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 6917 19243
imp 19244 8182
imp 19245 89
imp 19246 89
imp 19227 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 119
imp 19192 19253
all 19254
all 19255
imp 13450 19256
all 19257
spec 3381 304 5270
spec 19258 476 19259
spec 19125 17 19260
refl 304
law 19262
subst 5182 304 183 5270 19263
spec 107 183 5270
subst 13921 183 304 19264 19265
mp 19037 19261 19266
spec 19033 5 19267
spec 18984 142 19268
mp 18899 19269 5270
mp 18894 19270 5270
subst 274 5 142 19271 11346
= 1895 18888
imp 17406 1976
imp 16347 17409
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
imp 19279 17767
imp 19280 89
imp 19281 89
imp 19274 19282
imp 19283 89
imp 19284 89
imp 16333 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 18852 1347
imp 13252 18855
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 18861 6334
imp 6328 19297
imp 19298 89
imp 19296 19299
imp 19300 89
imp 19301 89
imp 19291 19302
imp 19303 89
imp 19304 89
imp 13238 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 17891 3612
imp 19310 19311
= 3621 0
imp 19313 1347
= 64 18313
imp 19315 89
imp 13716 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 19313 89
imp 19322 6510
imp 6504 19323
imp 19324 89
imp 19321 19325
imp 19326 89
imp 19327 89
imp 19314 19328
imp 19329 89
imp 19330 89
imp 13702 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 18005 3612
imp 19336 19337
all 19338
* 478 127
= 19340 0
imp 19341 1347
* 2719 142
= 64 19343
imp 19344 89
imp 13820 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19341 89
imp 19351 6618
imp 6612 19352
imp 19353 89
imp 19350 19354
imp 19355 89
imp 19356 89
imp 19342 19357
imp 19358 89
imp 19359 89
imp 13806 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 6603 380
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
imp 390 6618
imp 6612 19371
imp 19372 89
imp 19370 19373
imp 19374 89
imp 19375 89
imp 288 19376
imp 19377 89
imp 19378 89
imp 6573 19379
imp 19380 89
imp 19381 89
all 19382
imp 19383 89
imp 19384 3612
imp 19365 19385
all 19386
all 19387
imp 207 19388
imp 5233 19389
spec 3619 304 5270
spec 19390 577 19391
mp 5130 5270 5270
intro 19393
intro 19394
mp 5187 5270 19395
intro 19396
dne 19397
mp 5130 19392 19398
= 0 577
= 673 1847
imp 19401 89
all 19402
imp 19403 89
spec 8923 577 8924
spec 677 476 5270
mp 19404 19405 19406
= 1 1847
refl 577
law 19409
subst 19408 577 0 5270 19410
mp 19400 19407 19411
intro 19412
mp 17386 19399 19413
spec 19339 1 19414
spec 19312 127 19415
mp 18847 5270 5270
intro 19417
intro 19418
mp 18848 5270 19419
intro 19420
dne 19421
mp 5188 19422 5270
mp 18846 19416 19423
imp 5188 19290
imp 19425 16366
mp 19425 5270 5270
intro 19427
intro 19428
mp 19426 5270 19429
intro 19430
dne 19431
mp 5188 19432 5270
mp 19290 19424 19433
subst 258 1 15467 19434 5756
+ 350 15469
= 19436 1
+ 127 142
+ 51 19438
= 1 18888
= 18888 1
+ 19438 51
+ 11597 51
= 19443 1
+ 127 15614
spec 15522 142 15528
+ 127 15469
+ 142 15626
= 19448 143
refl 19447
law 19450
subst 19449 15469 15614 15631 19451
+ 11597 1
+ 142 1895
= 19453 19454
+ 898 1
= 19456 15523
all 19457
spec 23 127 5270
spec 19458 142 19459
spec 19455 51 19460
subst 19444 19447 19445 19452 19461
subst 19444 19445 19439 19446 19462
= 18888 3611
spec 15629 127 15630
refl 18886
law 19466
subst 19464 18885 19438 19465 19467
subst 19441 19442 19439 19463 19468
subst 19440 18886 19439 19469 19467
+ 142 15456
+ 350 15614
= 19472 1
+ 51 18885
+ 51 11598
= 19475 673
refl 19474
law 19477
subst 19476 18885 19438 19465 19478
+ 350 673
+ 51 1895
= 19480 19481
+ 476 8
+ 5 1970
= 19483 19484
all 19485
spec 34 142 5270
spec 19486 51 19487
spec 19482 127 19488
subst 19473 19474 19439 19479 19489
= 19436 1895
+ 142 15467
refl 19492
law 19493
subst 19491 15467 15456 15474 19494
subst 19437 19471 19439 19490 19495
subst 19437 19439 18886 19470 19496
subst 19273 15467 1 19435 19497
subst 18889 142 5 19272 19498
+ 3257 127
s 19500
= 19501 0
imp 19502 285
+ 3745 142
s 19504
= 64 19505
imp 19506 89
imp 5224 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19502 89
imp 19513 5239
imp 5233 19514
imp 19515 89
imp 19512 19516
imp 19517 89
imp 19518 89
imp 19503 19519
imp 19520 89
imp 19521 89
imp 5194 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 5188 19527
imp 19528 5257
imp 19529 89
= 184 18993
imp 19531 89
all 19532
imp 19533 89
imp 19534 498
all 19535
all 19536
s 18782
* 19538 5
s 19539
= 349 19540
imp 19541 89
all 19542
imp 19543 89
* 1 19540
+ 19545 127
= 17 19546
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
imp 19544 19551
imp 19552 89
imp 19553 89
imp 19537 19554
imp 19555 89
imp 19556 89
imp 303 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
imp 19562 89
all 19563
imp 19564 89
imp 19565 18379
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
s 18900
= 184 19571
imp 19572 89
all 19573
imp 19574 89
imp 19575 498
all 19576
all 19577
s 18908
* 19579 5
s 19580
= 349 19581
imp 19582 89
all 19583
imp 19584 89
* 1 19581
+ 19586 127
= 17 19587
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
imp 19585 19592
imp 19593 89
imp 19594 89
imp 19578 19595
imp 19596 89
imp 19597 89
imp 303 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 19606 18463
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
= 19505 0
imp 19612 285
= 64 18738
imp 19614 89
imp 6319 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19612 89
imp 19621 6334
imp 6328 19622
imp 19623 89
imp 19620 19624
imp 19625 89
imp 19626 89
imp 19613 19627
imp 19628 89
imp 19629 89
imp 6289 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 6283 19635
imp 19636 6352
imp 19637 89
= 476 25
imp 19638 19639
imp 19611 19640
imp 18977 19641
imp 6572 2710
imp 482 6589
all 19644
all 19645
imp 19646 7214
imp 19647 89
imp 19648 89
imp 303 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 1495
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 13783
imp 19663 89
imp 19664 89
imp 7181 19665
imp 19666 89
imp 19667 89
imp 19643 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 6567 19673
imp 6634 1976
imp 19675 89
imp 19674 19676
imp 19677 89
imp 19678 89
imp 19020 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
s 18985
= 184 19685
imp 19686 89
all 19687
imp 19688 89
imp 19689 498
all 19690
all 19691
s 18993
* 19693 5
s 19694
= 349 19695
imp 19696 89
all 19697
imp 19698 89
* 1 19695
+ 19700 127
= 17 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19699 19706
imp 19707 89
imp 19708 89
imp 19692 19709
imp 19710 89
imp 19711 89
imp 303 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 13800
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
= 18738 0
imp 19726 285
= 64 18782
imp 19728 89
imp 6495 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19726 89
imp 19735 6510
imp 6504 19736
imp 19737 89
imp 19734 19738
imp 19739 89
imp 19740 89
imp 19727 19741
imp 19742 89
imp 19743 89
imp 6465 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 6459 19749
imp 19750 6528
imp 19751 89
imp 19752 17895
imp 19725 19753
imp 19684 19754
all 19755
+ 19038 478
= 184 19757
imp 19758 89
all 19759
imp 19760 89
imp 19761 498
all 19762
all 19763
* 19571 5
s 19765
= 349 19766
imp 19767 89
all 19768
imp 19769 89
* 1 19766
+ 19771 127
= 17 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19770 19777
imp 19778 89
imp 19779 89
imp 19764 19780
imp 19781 89
imp 19782 89
imp 303 19783
imp 19784 89
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 18634
imp 19792 89
imp 19793 89
all 19794
imp 19795 89
s 19757
= 184 19797
imp 19798 89
all 19799
imp 19800 89
imp 19801 498
all 19802
all 19803
s 19571
* 19805 5
s 19806
= 349 19807
imp 19808 89
all 19809
imp 19810 89
* 1 19807
+ 19812 127
= 17 19813
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 19811 19818
imp 19819 89
imp 19820 89
imp 19804 19821
imp 19822 89
imp 19823 89
imp 303 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
all 19830
imp 19831 89
imp 19832 16834
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
= 18782 0
imp 19838 285
= 64 18908
imp 19840 89
imp 6603 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 19838 89
imp 19847 6618
imp 6612 19848
imp 19849 89
imp 19846 19850
imp 19851 89
imp 19852 89
imp 19839 19853
imp 19854 89
imp 19855 89
imp 6573 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 6567 19861
imp 19862 6636
imp 19863 89
imp 19864 3190
imp 19837 19865
imp 19796 19866
all 19867
all 19868
* 6392 6189
+ 19870 2719
= 184 19871
imp 19872 89
all 19873
imp 19874 89
imp 19875 498
all 19876
all 19877
* 19685 5
s 19879
= 349 19880
imp 19881 89
all 19882
imp 19883 89
* 1 19880
+ 19885 127
= 17 19886
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 19884 19891
imp 19892 89
imp 19893 89
imp 19878 19894
imp 19895 89
imp 19896 89
imp 303 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 3092
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
s 19871
= 184 19911
imp 19912 89
all 19913
imp 19914 89
imp 19915 498
all 19916
all 19917
s 19685
* 19919 5
s 19920
= 349 19921
imp 19922 89
all 19923
imp 19924 89
* 1 19921
+ 19926 127
= 17 19927
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 19925 19932
imp 19933 89
imp 19934 89
imp 19918 19935
imp 19936 89
imp 19937 89
imp 303 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 19946 3155
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
= 18908 0
imp 19952 285
= 64 18993
imp 19954 89
imp 1831 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 19952 89
imp 19961 1839
imp 1801 19962
imp 19963 89
imp 19960 19964
imp 19965 89
imp 19966 89
imp 19953 19967
imp 19968 89
imp 19969 89
imp 2104 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 2262 19975
imp 19976 3187
imp 19977 89
imp 19978 3190
imp 19951 19979
imp 19910 19980
all 19981
all 19982
all 19983
+ 3753 17
spec 3197 19985 5270
spec 19984 304 19986
spec 19869 5 19987
spec 19756 350 19988
spec 19642 1 19989
mp 18899 19990 5270
imp 1184 18463
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
s 19985
= 1 19501
* 1 304
+ 19999 127
s 20000
* 1 1847
= 20001 20002
* 348 304
+ 20004 127
s 20005
= 20006 1
* 17 476
+ 20008 476
+ 17 20009
+ 51 20010
* 183 577
* 348 1847
= 1 20013
= 20013 1
* 14401 18110
* 15456 11348
= 20017 1
+ 17 20008
+ 18110 20019
* 127 304
+ 127 20021
+ 11348 20022
= 20023 1
+ 476 20019
+ 51 20025
+ 304 20022
+ 51 20027
= 20028 673
= 20027 1
+ 476 20008
+ 17 20031
+ 304 20021
+ 127 20033
= 20034 128
= 2712 17623
spec 15 476 5270
spec 20036 20008 20037
refl 20032
law 20039
subst 20035 20031 20009 20038 20040
+ 304 128
+ 127 2712
= 20042 20043
+ 324 8
+ 5 5086
= 20045 20046
all 20047
spec 34 476 5270
spec 20048 17 20049
spec 20044 20008 20050
subst 20030 20032 20010 20041 20051
refl 20026
law 20053
subst 20029 20025 20010 20052 20054
+ 11348 1
+ 51 2712
= 20056 20057
spec 5379 476 5380
spec 20058 20019 20059
subst 20024 20026 20011 20055 20060
* 51 18110
* 17 18110
+ 20062 20063
* 51 11348
* 127 11348
+ 20065 20066
= 20067 1
+ 18110 20063
+ 11348 20066
= 20070 20056
= 20066 1
+ 14406 20008
+ 14408 20021
+ 1 20021
= 20074 20075
refl 20073
law 20077
subst 20076 14406 17 14417 20078
spec 14424 476 14430
subst 20072 20073 20019 20079 20080
refl 20069
law 20082
subst 20071 20063 20019 20081 20083
+ 1 20066
= 20067 20085
= 20065 1
* 51 476
+ 5398 20088
* 51 304
+ 5398 20090
= 20091 1
+ 51 20088
+ 51 20090
= 20094 673
spec 56 476 5270
refl 20093
law 20097
subst 20095 20088 476 20096 20098
+ 1 20090
= 20091 20100
refl 20089
law 20102
subst 20101 5398 51 5409 20103
subst 20092 20093 18110 20099 20104
spec 5421 476 5427
subst 20087 20089 18110 20105 20106
refl 20064
law 20108
subst 20086 20062 18110 20107 20109
subst 20068 20069 20020 20084 20110
* 15456 1
+ 55 391
= 20112 20113
spec 5456 17 5457
spec 20114 18110 20115
subst 20018 20064 20020 20111 20116
subst 20018 20020 20011 20061 20117
* 14401 577
* 15456 1847
= 20120 20112
= 1847 1
spec 20036 51 20037
= 1 11354
= 11354 1
s 15249
= 20126 208
add0 476
law 20128
refl 18145
law 20130
subst 20127 18144 476 20129 20131
addS 476 0
law 20133
subst 20125 18145 577 20132 20134
refl 18141
law 20136
subst 20124 18141 577 20135 20137
subst 20122 18141 18110 20123 20138
refl 20119
law 20140
subst 20121 577 18110 20139 20141
= 20013 20002
= 348 1
spec 8116 51 8117
= 1 15467
= 15467 1
+ 127 0
s 20148
= 20149 208
refl 14446
law 20151
subst 20150 14445 17 15302 20152
addS 17 0
law 20154
subst 20147 14446 183 20153 20155
refl 14440
law 20157
subst 20146 14440 183 20156 20158
subst 20144 14440 14401 20145 20159
refl 20012
law 20161
subst 20143 183 14401 20160 20162
subst 20015 20119 20016 20142 20163
subst 20015 20016 20011 20118 20164
subst 20014 20012 20011 20165 20162
+ 20010 51
+ 20021 304
+ 127 20168
+ 20169 51
= 20170 1
+ 51 20009
+ 17 20172
spec 15618 20009 15624
+ 20009 51
+ 17 20175
+ 20168 51
+ 127 20177
= 20178 128
= 20177 1
+ 20008 18110
+ 20021 673
+ 20021 1
+ 51 20183
= 20182 20184
* 142 324
+ 20186 8
+ 20186 1
+ 5 20188
= 20187 20189
all 20190
spec 34 20008 5270
spec 20191 51 20192
spec 20185 476 20193
+ 20008 18141
+ 20021 11354
= 20196 20183
refl 20195
law 20198
subst 20197 18141 18110 20123 20199
+ 20168 1
+ 20021 2712
= 20201 20202
+ 20186 5
+ 20204 1
= 20205 20187
all 20206
spec 23 20008 5270
spec 20207 476 20208
spec 20203 51 20209
subst 20180 20195 20181 20200 20210
subst 20180 20181 20172 20194 20211
refl 20176
law 20213
subst 20179 20175 20172 20212 20214
+ 20169 1
+ 127 20201
= 20216 20217
spec 15640 20009 15641
spec 20218 51 20219
subst 20171 20176 20173 20215 20220
subst 20171 20173 20011 20174 20221
s 20010
= 1 20170
+ 20010 0
s 20225
+ 20169 0
s 20227
= 20228 208
add0 20010
law 20230
refl 20226
law 20232
subst 20229 20225 20010 20231 20233
addS 20010 0
law 20235
subst 20171 20226 20223 20234 20236
refl 20167
law 20238
subst 20224 20167 20223 20237 20239
= 20006 208
+ 935 17
= 20005 1
+ 20009 17
+ 20168 127
= 20245 1
+ 20008 17633
+ 20021 128
+ 127 20183
= 20248 20249
spec 20191 17 20192
spec 20250 476 20251
+ 20008 5692
+ 20021 4446
= 20254 20183
spec 20036 17 20037
refl 20253
law 20257
subst 20255 5692 17633 20256 20258
spec 20203 17 20209
subst 20246 20253 20247 20259 20260
subst 20246 20247 20010 20252 20261
= 20005 3539
= 20004 1
* 14401 476
* 15456 304
= 20266 1
+ 20088 20008
+ 20090 20021
= 20269 20075
refl 20268
law 20271
subst 20270 20088 476 20096 20272
spec 20114 476 20115
subst 20267 20268 20031 20273 20274
subst 20267 20031 20009 20038 20275
= 20004 19999
refl 935
law 20278
subst 20277 183 14401 20160 20279
subst 20264 20265 20009 20276 20280
refl 20242
law 20282
subst 20263 935 20009 20281 20283
subst 20243 20244 20010 20262 20284
s 20242
refl 20286
law 20287
subst 20241 20242 20010 20285 20288
subst 20007 20223 20167 20240 20289
subst 20007 20167 20011 20222 20290
subst 20007 20011 20012 20166 20291
subst 20003 183 304 19264 20292
refl 19997
law 20294
subst 19998 19997 17111 20293 20295
subst 19996 17111 19997 20296 5270
mp 19570 19991 20297
subst 13276 17111 19997 20296 5270
mp 19530 20298 20299
subst 12853 8 18886 19499 20300
mp 18887 5270 20301
intro 20302
gen 20303
mp 18851 18884 20304
intro 20305
dne 20306
mp 18822 5270 20307
intro 20308
gen 20309
mp 18772 18820 20310
intro 20311
dne 20312
mp 18728 5270 20313
intro 20314
gen 20315
mp 18715 18726 20316
intro 20317
dne 20318
intro 20319
intro 20320
intro 20321
gen 20322
gen 20323
gen 20324
intro 20325
gen 20326
gen 20327
mp 3744 18712 20328
intro 20329
imp 3555 344
all 20331
all 20332
= 5935 3560
imp 20334 89
all 20335
imp 20336 89
+ 3565 476
= 17 20338
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 20337 20343
imp 20344 89
imp 20345 89
imp 20333 20346
imp 20347 89
imp 20348 89
imp 303 20349
imp 20350 89
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
imp 3555 1364
all 20358
all 20359
= 4084 3560
imp 20361 89
all 20362
imp 20363 89
+ 3565 304
= 17 20365
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 20364 20370
imp 20371 89
imp 20372 89
imp 20360 20373
imp 20374 89
imp 20375 89
imp 303 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 2007 2893
imp 20385 89
imp 20386 89
all 20387
imp 20388 89
imp 2862 2064
imp 2018 20390
imp 20391 89
imp 20389 20392
imp 20393 89
imp 20394 89
imp 2891 20395
imp 20396 89
imp 20397 89
imp 1975 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
= 17 3611
imp 2331 20404
imp 20403 20405
imp 20384 20406
imp 3555 1817
all 20408
all 20409
= 6177 3560
imp 20411 89
all 20412
imp 20413 89
+ 3565 324
= 17 20415
imp 20416 89
all 20417
imp 20418 89
imp 20419 89
imp 20414 20420
imp 20421 89
imp 20422 89
imp 20410 20423
imp 20424 89
imp 20425 89
imp 303 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
all 20432
imp 20433 89
= 2854 0
imp 20435 1347
= 64 3753
imp 20437 89
imp 2788 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 20435 89
imp 20444 2798
imp 2698 20445
imp 20446 89
imp 20443 20447
imp 20448 89
imp 20449 89
imp 20436 20450
imp 20451 89
imp 20452 89
imp 2774 20453
imp 20454 89
imp 20455 89
all 20456
imp 20457 89
imp 3538 3612
imp 20458 20459
imp 20434 20460
all 20461
imp 3555 1993
all 20463
all 20464
= 502 3560
imp 20466 89
all 20467
imp 20468 89
+ 3565 350
= 17 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20469 20475
imp 20476 89
imp 20477 89
imp 20465 20478
imp 20479 89
imp 20480 89
imp 303 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
* 127 476
= 20490 0
imp 20491 1347
* 142 304
= 64 20493
imp 20494 89
imp 13141 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20491 89
imp 20501 5136
imp 5130 20502
imp 20503 89
imp 20500 20504
imp 20505 89
imp 20506 89
imp 20492 20507
imp 20508 89
imp 20509 89
imp 13127 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 5121 8357
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
imp 8363 5136
imp 5130 20521
imp 20522 89
imp 20520 20523
imp 20524 89
imp 20525 89
imp 8341 20526
imp 20527 89
imp 20528 89
imp 5091 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 3612
imp 20515 20535
imp 20489 20536
all 20537
all 20538
imp 2777 3485
imp 20540 89
imp 20541 89
imp 303 20542
imp 20543 89
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
all 20548
imp 20549 89
= 20021 0
imp 20551 1347
= 64 20186
imp 20553 89
imp 13205 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 20551 89
imp 20560 5239
imp 5233 20561
imp 20562 89
imp 20559 20563
imp 20564 89
imp 20565 89
imp 20552 20566
imp 20567 89
imp 20568 89
imp 13191 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
imp 5224 8041
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 8047 5239
imp 5233 20580
imp 20581 89
imp 20579 20582
imp 20583 89
imp 20584 89
imp 8460 20585
imp 20586 89
imp 20587 89
imp 5194 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
imp 20593 3540
imp 20574 20594
imp 20550 20595
all 20596
all 20597
all 20598
imp 390 20599
imp 1801 20600
imp 13130 3485
imp 20602 89
imp 20603 89
imp 303 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 13252 3501
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 3507 6334
imp 6328 20618
imp 20619 89
imp 20617 20620
imp 20621 89
imp 20622 89
imp 3498 20623
imp 20624 89
imp 20625 89
imp 13238 20626
imp 20627 89
imp 20628 89
all 20629
imp 20630 89
imp 6319 2915
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 2711 6334
imp 6328 20637
imp 20638 89
imp 20636 20639
imp 20640 89
imp 20641 89
imp 3522 20642
imp 20643 89
imp 20644 89
imp 6289 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 20650 3540
imp 20631 20651
imp 20612 20652
all 20653
all 20654
all 20655
imp 1501 20656
imp 2018 20657
all 20658
spec 3550 127 5270
spec 20659 17 20660
spec 20601 51 20661
mp 1389 20662 5270
mp 1390 20663 5270
spec 20539 127 20664
spec 20462 5 20665
spec 20407 1 20666
spec 3585 127 5270
mp 20357 20667 20668
mp 3610 20669 5270
mp 2120 20670 5270
intro 20671
intro 20672
gen 20673
gen 20674
intro 20675
intro 20676
gen 20677
gen 20678
mp 3620 20330 20679
intro 20680
imp 3555 1598
all 20682
all 20683
imp 20684 3574
imp 20685 89
imp 20686 89
imp 303 20687
imp 20688 89
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
all 20693
imp 20694 89
s 12317
+ 20696 1
= 20697 3560
imp 20698 89
all 20699
imp 20700 89
+ 3565 12317
= 17 20702
imp 20703 89
all 20704
imp 20705 89
imp 20706 89
imp 20701 20707
imp 20708 89
imp 20709 89
imp 20684 20710
imp 20711 89
imp 20712 89
imp 303 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 1625 20721
spec 1340 1 5270
spec 1339 0 20723
spec 20722 51 20724
spec 1259 1 5270
mp 1259 20725 20726
subst 20695 55 1 15599 20727
gen 20728
mp 3586 20681 20729
intro 20730
+ 5 142
= 17 20732
imp 5090 287
= 3499 0
imp 20735 287
imp 1843 5107
all 20737
all 20738
imp 20739 1863
imp 20740 89
imp 20741 89
imp 303 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
* 350 304
= 64 20751
imp 20752 89
imp 20750 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 20735 89
imp 20759 5136
imp 5130 20760
imp 20761 89
imp 20758 20762
imp 20763 89
imp 20764 89
imp 20736 20765
imp 20766 89
imp 20767 89
imp 20734 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
= 20751 0
imp 20774 285
* 476 324
= 64 20776
imp 20777 89
imp 5224 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20774 89
imp 20784 5239
imp 5233 20785
imp 20786 89
imp 20783 20787
imp 20788 89
imp 20789 89
imp 20775 20790
imp 20791 89
imp 20792 89
imp 5194 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
+ 17 350
= 1 20799
imp 20798 20800
= 20732 0
imp 2716 20802
imp 3497 20802
+ 304 532
= 184 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 2735
all 20810
all 20811
+ 350 324
s 20813
* 20814 5
s 20815
= 349 20816
imp 20817 89
all 20818
imp 20819 89
* 1 20816
+ 20821 127
= 17 20822
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 20820 20827
imp 20828 89
imp 20829 89
imp 20812 20830
imp 20831 89
imp 20832 89
imp 303 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 3501
imp 20842 89
imp 20843 89
all 20844
imp 20845 89
imp 20846 3510
imp 20847 89
imp 20848 89
imp 20804 20849
imp 20850 89
imp 20851 89
imp 20803 20852
imp 20853 89
= 20799 0
imp 5090 20855
imp 20735 20855
+ 324 478
= 184 20858
imp 20859 89
all 20860
imp 20861 89
imp 20862 5107
all 20863
all 20864
+ 476 503
s 20866
* 20867 5
s 20868
= 349 20869
imp 20870 89
all 20871
imp 20872 89
* 1 20869
+ 20874 127
= 17 20875
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
imp 20873 20880
imp 20881 89
imp 20882 89
imp 20865 20883
imp 20884 89
imp 20885 89
imp 303 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 20894 20753
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 20762
imp 20900 89
imp 20901 89
imp 20857 20902
imp 20903 89
imp 20904 89
imp 20856 20905
imp 20906 89
= 20776 0
imp 20908 285
* 304 503
= 64 20910
imp 20911 89
imp 6319 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20908 89
imp 20918 6334
imp 6328 20919
imp 20920 89
imp 20917 20921
imp 20922 89
imp 20923 89
imp 20909 20924
imp 20925 89
imp 20926 89
imp 6289 20927
imp 20928 89
imp 20929 89
all 20930
imp 20931 89
+ 127 476
= 1 20933
imp 20932 20934
all 20935
imp 20907 20936
= 20910 0
imp 20938 285
* 324 532
= 64 20940
imp 20941 89
imp 6495 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 20938 89
imp 20948 6510
imp 6504 20949
imp 20950 89
imp 20947 20951
imp 20952 89
imp 20953 89
imp 20939 20954
imp 20955 89
imp 20956 89
imp 6465 20957
imp 20958 89
imp 20959 89
all 20960
imp 20961 89
imp 20962 274
all 20963
imp 20795 20964
all 20965
imp 6813 274
all 20967
imp 6345 20968
all 20969
all 20970
spec 2337 476 5270
spec 20971 1311 20972
spec 20966 20732 20973
spec 20937 1 20974
imp 1996 14855
imp 20976 89
imp 20977 89
imp 303 20978
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
imp 6906 1347
= 1916 304
imp 20988 89
imp 13141 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
= 5131 17
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
imp 8363 20999
imp 5130 21000
imp 21001 89
imp 20994 21002
imp 21003 89
imp 21004 89
imp 20987 21005
imp 21006 89
imp 21007 89
imp 13127 21008
imp 21009 89
* 1 476
= 21011 0
imp 21012 20855
= 1916 1278
imp 21014 89
imp 20894 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21012 89
imp 21021 20999
imp 5130 21022
imp 21023 89
imp 21020 21024
imp 21025 89
imp 21026 89
imp 21013 21027
imp 21028 89
imp 21029 89
imp 20856 21030
imp 21031 89
imp 3672 21032
imp 21010 21033
imp 8363 21034
imp 5130 21035
imp 7033 287
= 1653 324
imp 21038 89
imp 13304 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
= 5234 127
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 8047 21049
imp 5233 21050
imp 21051 89
imp 21044 21052
imp 21053 89
imp 21054 89
imp 21037 21055
imp 21056 89
imp 21057 89
imp 13290 21058
imp 21059 89
imp 1097 5107
all 21061
all 21062
imp 21063 1173
imp 21064 89
imp 21065 89
imp 303 21066
imp 21067 89
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 5193 3402
= 19999 0
imp 21076 3402
imp 3411 5210
all 21078
all 21079
imp 21080 3432
imp 21081 89
imp 21082 89
imp 303 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
= 1653 325
imp 21092 89
imp 21091 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21076 89
imp 21099 21049
imp 5233 21100
imp 21101 89
imp 21098 21102
imp 21103 89
imp 21104 89
imp 21077 21105
imp 21106 89
imp 21107 89
imp 21075 21108
imp 21109 89
imp 21074 21110
imp 21060 21111
imp 8047 21112
imp 5233 21113
all 21114
imp 8185 1976
= 1653 503
imp 21117 89
imp 17692 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
= 6329 127
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 8598 21128
imp 6328 21129
imp 21130 89
imp 21123 21131
imp 21132 89
imp 21133 89
imp 21116 21134
imp 21135 89
imp 21136 89
imp 17678 21137
imp 21138 89
imp 1097 5210
all 21140
all 21141
imp 21142 1173
imp 21143 89
imp 21144 89
imp 303 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
= 5713 0
imp 6288 21154
* 1 324
= 21156 0
imp 21157 21154
+ 532 304
= 184 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 6305
all 21164
all 21165
+ 324 350
s 21167
* 21168 5
s 21169
= 349 21170
imp 21171 89
all 21172
imp 21173 89
* 1 21170
+ 21175 127
= 17 21176
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 21174 21181
imp 21182 89
imp 21183 89
imp 21166 21184
imp 21185 89
imp 21186 89
imp 303 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
= 1653 1349
imp 21196 89
imp 21195 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
imp 21157 89
imp 21203 21128
imp 6328 21204
imp 21205 89
imp 21202 21206
imp 21207 89
imp 21208 89
imp 21158 21209
imp 21210 89
imp 21211 89
imp 21155 21212
imp 21213 89
imp 21153 21214
imp 21139 21215
imp 8598 21216
imp 6328 21217
all 21218
all 21219
imp 8187 287
= 1653 532
imp 21222 89
imp 13671 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
= 6505 127
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
imp 8223 21233
imp 6504 21234
imp 21235 89
imp 21228 21236
imp 21237 89
imp 21238 89
imp 21221 21239
imp 21240 89
imp 21241 89
imp 13657 21242
imp 21243 89
imp 1097 6305
all 21245
all 21246
imp 21247 1173
imp 21248 89
imp 21249 89
imp 303 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 6464 3402
* 1 503
= 21260 0
imp 21261 3402
imp 3411 6481
all 21263
all 21264
imp 21265 3432
imp 21266 89
imp 21267 89
imp 303 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
= 1653 1802
imp 21277 89
imp 21276 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 21261 89
imp 21284 21233
imp 6504 21285
imp 21286 89
imp 21283 21287
imp 21288 89
imp 21289 89
imp 21262 21290
imp 21291 89
imp 21292 89
imp 21259 21293
imp 21294 89
imp 21258 21295
imp 21244 21296
imp 8223 21297
imp 6504 21298
all 21299
all 21300
all 21301
imp 13775 2009
imp 21303 89
imp 21304 89
all 21305
imp 21306 89
= 6613 127
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
imp 2019 21312
imp 6612 21313
imp 21314 89
imp 21307 21315
imp 21316 89
imp 21317 89
imp 1977 21318
imp 21319 89
imp 21320 89
imp 13761 21321
imp 21322 89
imp 1097 6481
all 21324
all 21325
imp 21326 1173
imp 21327 89
imp 21328 89
imp 303 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 6572 3402
imp 3411 6589
all 21339
all 21340
imp 21341 3432
imp 21342 89
imp 21343 89
imp 303 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
all 21350
imp 21351 89
imp 21352 3445
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
imp 3451 21312
imp 6612 21358
imp 21359 89
imp 21357 21360
imp 21361 89
imp 21362 89
imp 3406 21363
imp 21364 89
imp 21365 89
imp 21338 21366
imp 21367 89
imp 21337 21368
imp 21323 21369
imp 2019 21370
imp 6612 21371
all 21372
all 21373
all 21374
all 21375
spec 3471 476 5270
spec 21376 350 21377
spec 21302 5 21378
spec 21220 1 21379
spec 21115 142 21380
spec 21036 127 21381
mp 2698 21382 5270
mp 2711 21383 5270
mp 3535 21384 5270
mp 20986 21385 5270
mp 20854 20975 21386
spec 20801 17 21387
mp 20773 21388 5270
mp 20733 5270 21389
intro 21390
gen 21391
mp 3537 5270 21392
intro 21393
dne 21394
intro 21395
intro 21396
intro 21397
gen 21398
gen 21399
gen 21400
intro 21401
intro 21402
gen 21403
gen 21404
gen 21405
mp 3551 20731 21406
intro 21407
= 148 0
imp 2716 21409
= 1230 0
imp 21411 21409
imp 15405 2735
all 21413
all 21414
imp 21415 15424
imp 21416 89
imp 21417 89
imp 303 21418
imp 21419 89
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
= 3404 20008
imp 21427 89
imp 21426 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
imp 21411 89
= 2757 142
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
imp 21434 21439
imp 2698 21440
imp 21441 89
imp 21433 21442
imp 21443 89
imp 21444 89
imp 21412 21445
imp 21446 89
imp 21447 89
imp 21410 21448
imp 21449 89
= 247 51
imp 21451 89
all 21452
imp 21453 89
spec 196 51 5270
imp 6374 251
imp 5130 21456
imp 123 251
imp 269 21458
all 21459
spec 140 246 5270
spec 21460 476 21461
spec 21457 51 21462
mp 2698 21463 5270
mp 2716 21464 5270
mp 21454 21455 21465
intro 21466
dne 21467
intro 21468
mp 21410 5270 21469
= 0 1230
= 673 20008
imp 21472 89
all 21473
imp 21474 89
spec 8923 1230 8924
= 673 163
imp 21477 89
all 21478
imp 21479 89
imp 686 21480
imp 916 21481
spec 693 5 5270
spec 21482 350 21483
imp 2041 1677
imp 21485 89
imp 21486 89
imp 303 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 2788 686
imp 21074 686
all 21497
spec 3386 476 5270
mp 2698 16946 5270
mp 13363 21499 21500
spec 21498 17 21501
spec 21496 5 21502
mp 21495 21503 5270
mp 682 21484 21504
imp 9663 89
= 2 476
imp 21507 89
all 21508
imp 21509 89
spec 12384 350 12385
spec 112 350 5270
mp 21510 21511 21512
subst 206 0 350 5270 12709
mp 2710 5270 21514
intro 21515
mp 21506 21513 21516
mp 9667 21505 21517
mp 21475 21476 21518
= 1 20008
refl 1230
law 21521
subst 21520 1230 0 5270 21522
mp 21471 21519 21523
intro 21524
mp 21411 21525 5270
intro 21526
dne 21527
intro 21528
mp 21412 5270 21529
= 20697 3418
imp 21531 89
all 21532
imp 21533 89
+ 3423 12317
= 17 21535
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 21534 21540
imp 21541 89
imp 21542 89
imp 3414 21543
imp 21544 89
imp 21545 89
imp 303 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
* 64 127
= 21555 1230
imp 21556 89
imp 21554 21557
imp 21558 89
spec 21431 64 5270
s 2492
+ 21561 1
= 21562 15410
imp 21563 89
all 21564
imp 21565 89
+ 15415 2492
= 17 21567
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 21566 21572
imp 21573 89
imp 21574 89
imp 21415 21575
imp 21576 89
imp 21577 89
imp 303 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
all 21584
imp 21585 89
imp 2788 21586
imp 15083 5107
all 21588
all 21589
= 1719 15090
imp 21591 89
all 21592
imp 21593 89
+ 15095 1717
= 17 21595
imp 21596 89
all 21597
imp 21598 89
imp 21599 89
imp 21594 21600
imp 21601 89
imp 21602 89
imp 21590 21603
imp 21604 89
imp 21605 89
imp 303 21606
imp 21607 89
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 21074 21614
all 21615
imp 15122 5210
all 21617
all 21618
= 1719 15128
imp 21620 89
all 21621
imp 21622 89
+ 15133 1717
= 17 21624
imp 21625 89
all 21626
imp 21627 89
imp 21628 89
imp 21623 21629
imp 21630 89
imp 21631 89
imp 21619 21632
imp 21633 89
imp 21634 89
imp 303 21635
imp 21636 89
imp 21637 89
all 21638
imp 21639 89
imp 21640 89
all 21641
imp 21642 89
imp 21153 21643
all 21644
all 21645
imp 3672 21646
imp 1713 6305
all 21648
all 21649
imp 21650 1737
imp 21651 89
imp 21652 89
imp 303 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21258 21661
all 21662
all 21663
imp 21074 21664
all 21665
spec 1754 476 5270
spec 21666 142 21667
spec 21647 1 21668
mp 2007 21669 5270
spec 21616 17 21670
spec 21587 5 21671
mp 21495 21672 5270
mp 21554 5270 21673
* 11595 142
= 21675 1
* 5 1653
* 5 142
* 17 21678
= 21679 70
refl 21677
law 21681
subst 21680 1653 350 5270 21682
* 1 12320
= 1 21679
= 21679 1
* 11595 1
* 5 70
= 21687 21688
spec 86 1 5270
spec 85 5 21690
spec 21689 127 21691
* 59 127
* 69 142
= 21694 3404
refl 21693
law 21696
subst 21695 59 64 12410 21697
= 1 21694
spec 12297 1 12298
spec 84 127 21700
subst 21699 21693 21677 21701 21697
subst 21686 21693 21555 21698 21702
subst 21686 21555 21684 21692 21703
subst 21685 21677 21684 21704 21682
subst 21676 21684 21677 21705 21692
subst 21676 21677 1230 21683 21706
mp 21556 21674 21707
intro 21708
mp 21559 21560 21709
intro 21710
mp 21433 5270 21711
imp 2710 1976
= 3404 476
imp 21714 89
imp 3672 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 2711 21439
imp 2698 21721
imp 21722 89
imp 21720 21723
imp 21724 89
imp 21725 89
imp 21713 21726
imp 21727 89
imp 21728 89
imp 3658 21729
imp 21730 89
imp 5090 2710
imp 6906 2710
imp 482 5107
all 21734
all 21735
imp 21736 7214
imp 21737 89
imp 21738 89
imp 303 21739
imp 21740 89
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
all 21745
imp 21746 89
imp 21747 8357
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 21752 20523
imp 21753 89
imp 21754 89
imp 21733 21755
imp 21756 89
imp 21757 89
imp 21732 21758
imp 21759 89
imp 21760 20522
imp 20590 20581
all 21762
imp 6345 6336
all 21764
all 21765
spec 1956 476 5270
spec 21766 350 21767
spec 21763 142 21768
spec 21761 127 21769
mp 21731 21770 5270
mp 2698 21771 5270
mp 2711 21772 5270
intro 21773
intro 21774
mp 21441 21712 21775
intro 21776
mp 21444 21530 21777
intro 21778
mp 21447 21470 21779
intro 21780
intro 21781
mp 2008 5270 5270
intro 21783
intro 21784
mp 2010 5270 21785
intro 21786
dne 21787
mp 2008 21782 21788
intro 21789
mp 2007 5270 5270
intro 21791
intro 21792
mp 2010 5270 21793
intro 21794
dne 21795
mp 2007 21790 21796
intro 21797
mp 2011 21798 5270
mp 21450 5270 21799
intro 21800
gen 21801
mp 2013 5270 21802
intro 21803
dne 21804
intro 21805
mp 2027 5270 5270
intro 21807
intro 21808
mp 2029 5270 21809
intro 21810
dne 21811
mp 2027 21806 21812
intro 21813
mp 2014 5270 5270
intro 21815
intro 21816
mp 2029 5270 21817
intro 21818
dne 21819
mp 2014 21814 21820
intro 21821
mp 2030 5270 5270
intro 21823
intro 21824
mp 2032 5270 21825
intro 21826
dne 21827
mp 2030 21822 21828
intro 21829
mp 1977 5270 5270
intro 21831
intro 21832
mp 2032 5270 21833
intro 21834
dne 21835
mp 1977 21830 21836
intro 21837
mp 2033 5270 5270
intro 21839
intro 21840
mp 2035 5270 21841
intro 21842
dne 21843
mp 2033 21838 21844
intro 21845
mp 1975 5270 5270
intro 21847
intro 21848
mp 2035 5270 21849
intro 21850
dne 21851
mp 1975 21846 21852
intro 21853
mp 2036 21854 5270
intro 21855
intro 21856
intro 21857
intro 21858
gen 21859
gen 21860
gen 21861
gen 21862
gen 21863
gen 21864
mp 3472 21408 21865
intro 21866
imp 1652 686
all 21868
imp 3384 21869
all 21870
imp 1625 686
all 21872
ind 3384
imp 657 1293
all 21875
all 21876
imp 21877 1614
imp 21878 89
imp 21879 89
imp 303 21880
imp 21881 89
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 256
spec 1627 5 5270
spec 21889 1 21890
mp 1625 21891 5270
subst 258 1 51 21892 5756
spec 107 51 5270
subst 686 51 1 21893 21894
intro 21895
gen 21896
mp 21873 21874 21897
imp 15900 344
all 21899
all 21900
imp 21901 15920
imp 21902 89
imp 21903 89
imp 303 21904
imp 21905 89
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
= 5 3404
imp 21913 89
imp 1493 21914
imp 21915 89
imp 21916 89
all 21917
imp 21918 89
imp 21912 21919
imp 1188 1364
all 21921
all 21922
imp 21923 1641
imp 21924 89
imp 21925 89
imp 303 21926
imp 21927 89
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
all 21932
imp 21933 89
= 5 12826
imp 21935 89
imp 1831 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21934 21941
all 21942
spec 1663 17 5270
spec 21943 5 21944
spec 21920 1 21945
mp 1652 21946 5270
mp 1654 5270 5270
intro 21948
intro 21949
mp 1656 5270 21950
intro 21951
dne 21952
subst 274 5 1653 21953 11346
spec 693 1 5270
spec 692 127 21955
imp 1493 686
spec 21957 1 5270
mp 378 5270 5270
intro 21959
intro 21960
mp 1656 5270 21961
intro 21962
dne 21963
mp 378 21958 21964
mp 686 21956 21965
mp 795 21966 5270
subst 686 1653 5 21954 21967
mp 682 5270 21968
intro 21969
gen 21970
mp 1659 21947 21971
intro 21972
dne 21973
intro 21974
gen 21975
intro 21976
gen 21977
mp 21871 21898 21978
intro 21979
gen 21980
mp 3387 21867 21981
intro 21982
s 6
+ 21984 1
= 21985 127
imp 21986 89
all 21987
imp 21988 89
+ 3248 542
= 184 21990
imp 21991 89
all 21992
imp 21993 89
imp 21994 498
all 21995
all 21996
+ 3257 577
s 21998
* 21999 5
s 22000
= 349 22001
imp 22002 89
all 22003
imp 22004 89
* 1 22001
+ 22006 127
= 17 22007
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 22005 22012
imp 22013 89
imp 22014 89
imp 21997 22015
imp 22016 89
imp 22017 89
imp 303 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 3309
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
imp 22031 3375
all 22032
all 22033
imp 21989 22034
imp 3379 22035
all 22036
+ 3745 0
= 184 22038
imp 22039 89
all 22040
imp 22041 89
imp 22042 498
all 22043
all 22044
+ 3753 0
s 22046
* 22047 5
s 22048
= 349 22049
imp 22050 89
all 22051
imp 22052 89
* 1 22049
+ 22054 127
= 17 22055
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
imp 22053 22060
imp 22061 89
imp 22062 89
imp 22045 22063
imp 22064 89
imp 22065 89
imp 303 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22074 3155
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
imp 3781 3823
imp 22080 89
imp 22081 89
all 22082
imp 22083 89
imp 22084 119
imp 22079 22085
all 22086
all 22087
imp 682 22088
ind 3379
imp 3349 3694
imp 22091 89
imp 22092 89
all 22093
imp 22094 89
imp 3374 2507
imp 22095 22096
imp 20750 1495
imp 22098 89
imp 22099 89
all 22100
imp 22101 89
imp 22102 13149
imp 22103 89
imp 22104 89
imp 2264 22105
imp 22106 89
imp 22107 89
imp 20734 22108
imp 22109 89
imp 22110 89
all 22111
imp 22112 89
imp 2709 22113
imp 5152 1347
imp 22115 89
imp 22114 22116
imp 22117 89
imp 22118 89
imp 17345 22119
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
imp 17345 13166
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
imp 22129 119
imp 22124 22130
all 22131
imp 17485 2290
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 17485 2317
imp 22138 89
imp 22139 89
all 22140
imp 22141 89
imp 22142 119
imp 22137 22143
all 22144
all 22145
spec 2327 784 5270
spec 22146 127 22147
spec 22132 5 22148
spec 22097 1 22149
imp 1184 3694
imp 22151 89
imp 22152 89
all 22153
imp 22154 89
+ 784 0
+ 2492 0
= 22157 1
= 1 2492
refl 784
law 22160
subst 22159 784 2620 12353 22161
+ 2620 0
add0 2620
law 22164
= 22157 17240
refl 22156
law 22167
subst 22166 784 2620 12353 22168
subst 22158 22163 2620 22165 22169
subst 22158 2620 784 22162 22170
subst 22155 22156 784 22171 5270
mp 3786 22150 22172
mp 22084 22173 5270
intro 22174
intro 22175
gen 22176
gen 22177
intro 22178
mp 22089 22090 22179
+ 17310 503
= 184 22181
imp 22182 89
all 22183
imp 22184 89
imp 22185 498
all 22186
all 22187
+ 3745 304
s 22189
* 22190 5
s 22191
= 349 22192
imp 22193 89
all 22194
imp 22195 89
* 1 22192
+ 22197 127
= 17 22198
imp 22199 89
all 22200
imp 22201 89
imp 22202 89
imp 22196 22203
imp 22204 89
imp 22205 89
imp 22188 22206
imp 22207 89
imp 22208 89
imp 303 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
all 22215
imp 22216 89
imp 22217 13166
imp 22218 89
imp 22219 89
all 22220
imp 22221 89
imp 22222 89
all 22223
+ 17450 532
= 184 22225
imp 22226 89
all 22227
imp 22228 89
imp 22229 498
all 22230
all 22231
s 3249
* 22233 5
s 22234
= 349 22235
imp 22236 89
all 22237
imp 22238 89
* 1 22235
+ 22240 127
= 17 22241
imp 22242 89
all 22243
imp 22244 89
imp 22245 89
imp 22239 22246
imp 22247 89
imp 22248 89
imp 22232 22249
imp 22250 89
imp 22251 89
imp 303 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22260 1522
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
spec 1531 2493 5270
spec 22268 142 22269
+ 3753 351
= 22271 0
imp 22272 285
= 64 21998
imp 22274 89
imp 5121 22275
imp 22276 89
imp 22277 89
all 22278
imp 22279 89
imp 22272 89
imp 22281 5136
imp 5130 22282
imp 22283 89
imp 22280 22284
imp 22285 89
imp 22286 89
imp 22273 22287
imp 22288 89
imp 22289 89
imp 5091 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 2709 22295
imp 22296 5154
imp 22297 89
imp 22298 89
all 22299
= 21998 0
imp 22301 285
+ 3745 1847
= 64 22303
imp 22304 89
imp 378 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 22301 89
imp 22311 396
imp 389 22312
imp 22313 89
imp 22310 22314
imp 22315 89
imp 22316 89
imp 22302 22317
imp 22318 89
imp 22319 89
imp 286 22320
imp 22321 89
imp 22322 89
all 22323
imp 22324 89
imp 280 22325
imp 22326 414
imp 22327 89
imp 22328 89
all 22329
imp 22330 89
+ 2813 348
spec 1419 22332 5270
spec 22331 350 22333
= 127 17
= 13 127
imp 22260 13326
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
+ 17491 478
= 184 22342
imp 22343 89
all 22344
imp 22345 89
imp 22346 498
all 22347
all 22348
s 22181
* 22350 5
s 22351
= 349 22352
imp 22353 89
all 22354
imp 22355 89
* 1 22352
+ 22357 127
= 17 22358
imp 22359 89
all 22360
imp 22361 89
imp 22362 89
imp 22356 22363
imp 22364 89
imp 22365 89
imp 22349 22366
imp 22367 89
imp 22368 89
imp 303 22369
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 17714
imp 22378 89
imp 22379 89
all 22380
imp 22381 89
imp 17526 13277
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 22387 2507
imp 22382 22388
+ 17577 2719
= 184 22390
imp 22391 89
all 22392
imp 22393 89
imp 22394 498
all 22395
all 22396
s 22225
* 22398 5
s 22399
= 349 22400
imp 22401 89
all 22402
imp 22403 89
* 1 22400
+ 22405 127
= 17 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
imp 22404 22411
imp 22412 89
imp 22413 89
imp 22397 22414
imp 22415 89
imp 22416 89
imp 303 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 13696
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
imp 18982 119
imp 22430 22431
all 22432
= 502 351
imp 22434 89
all 22435
imp 22436 89
= 5935 577
imp 22438 89
all 22439
imp 22440 89
imp 14174 14174
imp 22441 22442
= 4084 17
imp 22444 89
all 22445
imp 22446 89
= 4084 5
imp 22448 89
all 22449
imp 22450 89
imp 123 22451
imp 22447 22452
all 22453
spec 140 540 5270
spec 22454 540 22455
spec 22443 476 22456
spec 107 540 5270
mp 22437 22457 22458
+ 15904 1
= 22460 304
imp 22461 89
all 22462
imp 22463 89
= 502 15904
imp 22465 89
all 22466
imp 22467 89
= 5935 17152
imp 22469 89
all 22470
imp 22471 89
+ 17152 1
= 22473 5
imp 22474 89
all 22475
imp 22476 89
imp 22477 14174
imp 22472 22478
spec 22454 1195 22455
spec 22479 476 22480
spec 117 540 5270
mp 22468 22481 22482
mp 22464 22483 5270
mp 13190 22459 22484
mp 13190 5270 22485
spec 22433 5 22486
spec 22389 17 22487
mp 22341 22488 5270
mp 17490 22489 5270
subst 274 5 17 22490 11346
imp 5224 22305
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 22311 5239
imp 5233 22497
imp 22498 89
imp 22496 22499
imp 22500 89
imp 22501 89
imp 22302 22502
imp 22503 89
imp 22504 89
imp 5194 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
imp 5188 22510
imp 22511 5257
imp 22512 89
imp 22513 206
= 673 351
imp 22515 89
all 22516
imp 22517 89
+ 3745 17
= 22519 0
imp 22520 285
+ 3248 127
= 64 22522
imp 22523 89
imp 6319 22524
imp 22525 89
imp 22526 89
all 22527
imp 22528 89
imp 22520 89
imp 22530 6334
imp 6328 22531
imp 22532 89
imp 22529 22533
imp 22534 89
imp 22535 89
imp 22521 22536
imp 22537 89
imp 22538 89
imp 6289 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 6283 22544
imp 22545 6352
imp 22546 89
imp 22547 206
all 22548
imp 13379 22549
imp 686 22550
* 532 127
+ 22552 17
= 22553 0
imp 22554 285
* 478 142
+ 22556 127
= 64 22557
imp 22558 89
imp 6495 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 22554 89
imp 22565 6510
imp 6504 22566
imp 22567 89
imp 22564 22568
imp 22569 89
imp 22570 89
imp 22555 22571
imp 22572 89
imp 22573 89
imp 6465 22574
imp 22575 89
imp 22576 89
all 22577
imp 22578 89
imp 6459 22579
imp 22580 6528
imp 22581 89
imp 22582 206
all 22583
imp 13416 22584
imp 686 22585
all 22586
spec 3246 476 5270
spec 22587 350 22588
spec 22551 540 22589
spec 677 142 5270
mp 22518 22590 22591
mp 22464 22592 5270
spec 22514 1 22593
mp 22298 22594 5270
subst 258 1 0 22595 5756
subst 14079 0 1 22596 15302
subst 22336 17 5 22491 22597
+ 3753 350
s 22599
= 22600 0
imp 22601 285
= 64 3259
imp 22603 89
imp 5121 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 22601 89
imp 22610 5136
imp 5130 22611
imp 22612 89
imp 22609 22613
imp 22614 89
imp 22615 89
imp 22602 22616
imp 22617 89
imp 22618 89
imp 5091 22619
imp 22620 89
imp 22621 89
all 22622
imp 22623 89
imp 2709 22624
imp 22625 5154
imp 22626 89
= 184 22398
imp 22628 89
all 22629
imp 22630 89
imp 22631 498
all 22632
all 22633
s 22233
* 22635 5
s 22636
= 349 22637
imp 22638 89
all 22639
imp 22640 89
* 1 22637
+ 22642 127
= 17 22643
imp 22644 89
all 22645
imp 22646 89
imp 22647 89
imp 22641 22648
imp 22649 89
imp 22650 89
imp 22634 22651
imp 22652 89
imp 22653 89
imp 303 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
all 22660
imp 22661 89
imp 22662 13593
imp 22663 89
imp 22664 89
all 22665
imp 22666 89
s 22342
= 184 22668
imp 22669 89
all 22670
imp 22671 89
imp 22672 498
all 22673
all 22674
s 22350
* 22676 5
s 22677
= 349 22678
imp 22679 89
all 22680
imp 22681 89
* 1 22678
+ 22683 127
= 17 22684
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 22682 22689
imp 22690 89
imp 22691 89
imp 22675 22692
imp 22693 89
imp 22694 89
imp 303 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 16606
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
= 3259 0
imp 22709 285
= 64 22190
imp 22711 89
imp 5224 22712
imp 22713 89
imp 22714 89
all 22715
imp 22716 89
imp 22709 89
imp 22718 5239
imp 5233 22719
imp 22720 89
imp 22717 22721
imp 22722 89
imp 22723 89
imp 22710 22724
imp 22725 89
imp 22726 89
imp 5194 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
imp 5188 22732
imp 22733 5257
imp 22734 89
imp 22735 17782
imp 22708 22736
imp 22382 22737
imp 22425 17822
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
s 22390
= 184 22744
imp 22745 89
all 22746
imp 22747 89
imp 22748 498
all 22749
all 22750
s 22398
* 22752 5
s 22753
= 349 22754
imp 22755 89
all 22756
imp 22757 89
* 1 22754
+ 22759 127
= 17 22760
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
imp 22758 22765
imp 22766 89
imp 22767 89
imp 22751 22768
imp 22769 89
imp 22770 89
imp 303 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 22779 13696
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
= 22190 0
imp 22785 285
= 64 22233
imp 22787 89
imp 6319 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
imp 22785 89
imp 22794 6334
imp 6328 22795
imp 22796 89
imp 22793 22797
imp 22798 89
imp 22799 89
imp 22786 22800
imp 22801 89
imp 22802 89
imp 6289 22803
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
imp 6283 22808
imp 22809 6352
imp 22810 89
imp 22811 17895
imp 22784 22812
imp 22743 22813
all 22814
+ 18515 4104
= 184 22816
imp 22817 89
all 22818
imp 22819 89
imp 22820 498
all 22821
all 22822
* 22668 5
s 22824
= 349 22825
imp 22826 89
all 22827
imp 22828 89
* 1 22825
+ 22830 127
= 17 22831
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
imp 22829 22836
imp 22837 89
imp 22838 89
imp 22823 22839
imp 22840 89
imp 22841 89
imp 303 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
imp 22850 17936
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
s 22816
= 184 22856
imp 22857 89
all 22858
imp 22859 89
imp 22860 498
all 22861
all 22862
s 22668
* 22864 5
s 22865
= 349 22866
imp 22867 89
all 22868
imp 22869 89
* 1 22866
+ 22871 127
= 17 22872
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 22870 22877
imp 22878 89
imp 22879 89
imp 22863 22880
imp 22881 89
imp 22882 89
imp 303 22883
imp 22884 89
imp 22885 89
all 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 22891 13800
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
= 22233 0
imp 22897 285
= 64 22350
imp 22899 89
imp 6495 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 22897 89
imp 22906 6510
imp 6504 22907
imp 22908 89
imp 22905 22909
imp 22910 89
imp 22911 89
imp 22898 22912
imp 22913 89
imp 22914 89
imp 6465 22915
imp 22916 89
imp 22917 89
all 22918
imp 22919 89
imp 6459 22920
imp 22921 6528
imp 22922 89
imp 22923 3190
imp 22896 22924
imp 22855 22925
all 22926
all 22927
+ 19038 4133
= 184 22929
imp 22930 89
all 22931
imp 22932 89
imp 22933 498
all 22934
all 22935
* 22744 5
s 22937
= 349 22938
imp 22939 89
all 22940
imp 22941 89
* 1 22938
+ 22943 127
= 17 22944
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
imp 22942 22949
imp 22950 89
imp 22951 89
imp 22936 22952
imp 22953 89
imp 22954 89
imp 303 22955
imp 22956 89
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 22963 3092
imp 22964 89
imp 22965 89
all 22966
imp 22967 89
s 22929
= 184 22969
imp 22970 89
all 22971
imp 22972 89
imp 22973 498
all 22974
all 22975
s 22744
* 22977 5
s 22978
= 349 22979
imp 22980 89
all 22981
imp 22982 89
* 1 22979
+ 22984 127
= 17 22985
imp 22986 89
all 22987
imp 22988 89
imp 22989 89
imp 22983 22990
imp 22991 89
imp 22992 89
imp 22976 22993
imp 22994 89
imp 22995 89
imp 303 22996
imp 22997 89
imp 22998 89
all 22999
imp 23000 89
imp 23001 89
all 23002
imp 23003 89
imp 23004 3155
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
= 22350 0
imp 23010 285
= 64 22398
imp 23012 89
imp 1831 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 23010 89
imp 23019 1839
imp 1801 23020
imp 23021 89
imp 23018 23022
imp 23023 89
imp 23024 89
imp 23011 23025
imp 23026 89
imp 23027 89
imp 2104 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 2262 23033
imp 23034 3187
imp 23035 89
imp 23036 3190
imp 23009 23037
imp 22968 23038
all 23039
all 23040
all 23041
+ 2854 142
spec 3197 23043 5270
spec 23042 476 23044
spec 22928 5 23045
spec 22815 127 23046
spec 22738 1 23047
mp 22341 23048 5270
+ 2854 540
s 23043
= 22271 1
* 350 476
+ 142 23053
+ 51 23054
= 1 22600
= 22600 1
+ 23054 51
* 476 304
+ 350 23059
+ 23060 51
= 23061 1
+ 51 23053
+ 142 23063
spec 19482 23053 19488
+ 23053 51
+ 142 23066
+ 23059 51
+ 350 23068
= 23069 1895
+ 23059 1
+ 1 23059
= 23071 23072
spec 15 23053 5270
spec 23073 51 23074
refl 23067
law 23076
subst 23070 23066 23063 23075 23077
+ 23060 1
+ 350 23071
= 23079 23080
+ 18209 1
= 23082 19483
all 23083
spec 23 142 5270
spec 23084 23053 23085
spec 23081 51 23086
subst 23062 23067 23064 23078 23087
subst 23062 23064 23055 23065 23088
s 23054
= 1 23061
+ 23054 0
s 23092
+ 23060 0
s 23094
= 23095 208
add0 23054
law 23097
refl 23093
law 23099
subst 23096 23092 23054 23098 23100
addS 23054 0
law 23102
subst 23062 23093 23090 23101 23103
refl 23058
law 23105
subst 23091 23058 23090 23104 23106
= 22600 208
= 22599 1
+ 23053 142
spec 23073 142 23074
= 22599 12965
= 2757 19999
spec 66 476 5270
spec 23113 350 23114
refl 23043
law 23116
subst 23112 2854 23053 23115 23117
subst 23109 23110 23054 23111 23118
refl 23051
law 23120
subst 23108 23043 23054 23119 23121
subst 23057 23090 23058 23107 23122
subst 23057 23058 23055 23089 23123
subst 23056 23051 23055 23124 23121
+ 23053 15614
+ 23059 18108
= 23127 1
+ 51 23110
+ 23059 350
+ 51 23130
= 23131 673
refl 23129
law 23133
subst 23132 23110 23054 23111 23134
+ 23059 673
+ 51 23071
= 23136 23137
* 304 324
+ 23139 8
+ 23139 1
+ 5 23141
= 23140 23142
all 23143
spec 34 23053 5270
spec 23144 51 23145
spec 23138 142 23146
subst 23128 23129 23055 23135 23147
+ 23053 540
+ 23059 351
= 23150 23071
= 351 1
= 1 15626
= 15626 1
+ 142 0
s 23155
= 15258 208
add0 142
law 23158
refl 23156
law 23160
subst 23157 23155 142 23159 23161
addS 142 0
law 23163
subst 23154 23156 540 23162 23164
refl 15469
law 23166
subst 23153 15469 540 23165 23167
subst 23152 15469 15614 15631 23168
refl 23149
law 23170
subst 23151 540 15614 23169 23171
+ 1 351
= 22271 23173
refl 23050
law 23175
subst 23174 2854 23053 23115 23176
subst 23052 23149 23126 23172 23177
subst 23052 23126 23055 23148 23178
subst 23052 23055 23051 23125 23179
subst 16968 23050 23051 23180 5270
mp 22667 23049 23181
subst 13229 23050 23051 23180 5270
mp 22627 23182 23183
subst 8077 8 17 22598 23184
mp 22335 5270 23185
intro 23186
gen 23187
mp 22300 22334 23188
intro 23189
dne 23190
mp 37 5270 23191
intro 23192
gen 23193
mp 22224 22270 23194
intro 23195
dne 23196
intro 23197
intro 23198
gen 23199
gen 23200
intro 23201
intro 23202
gen 23203
mp 22037 22180 23204
gen 23205
gen 23206
mp 3382 21983 23207
intro 23208
= 391 868
imp 23210 89
all 23211
imp 23212 89
imp 23213 89
= 59 2493
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
= 3215 0
imp 23220 285
= 64 23043
imp 23222 89
imp 378 23223
imp 23224 89
imp 23225 89
all 23226
imp 23227 89
imp 23220 89
imp 23229 396
imp 389 23230
imp 23231 89
imp 23228 23232
imp 23233 89
imp 23234 89
imp 23221 23235
imp 23236 89
imp 23237 89
imp 286 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
imp 280 23243
imp 23244 414
imp 23245 89
imp 23246 206
all 23247
imp 23219 23248
spec 3207 1426 5270
spec 23249 17 23250
spec 196 1 5270
imp 1050 201
imp 2549 23253
imp 123 13893
imp 469 23255
all 23256
spec 140 208 5270
spec 23257 17 23258
spec 23254 1 23259
mp 846 23260 5270
imp 207 1050
imp 1395 23262
spec 3211 17 5270
spec 23263 1 23264
= 391 784
imp 23266 89
all 23267
imp 23268 89
= 1391 2492
imp 23270 89
all 23271
imp 23272 89
+ 2492 5
= 1391 23274
imp 23275 89
all 23276
imp 23277 89
imp 23278 1395
imp 23273 23279
= 1834 18
imp 23281 89
all 23282
imp 23283 89
imp 23284 1838
imp 1927 23285
all 23286
spec 2378 17 5270
spec 23287 69 23288
spec 23280 1 23289
= 69 69
spec 23267 5 5270
refl 69
law 23293
mp 23291 23292 23294
intro 23295
mp 23269 23290 23296
mp 23213 23297 5270
mp 395 23265 23298
spec 8923 1 8924
mp 686 23300 5270
mp 8921 23301 16173
intro 23302
mp 207 23299 23303
mp 136 23261 23304
mp 195 23252 23305
intro 23306
mp 23214 23251 23307
intro 23308
intro 23309
gen 23310
gen 23311
gen 23312
mp 3247 23209 23313
intro 23314
all 3840
imp 23316 89
= 128 163
imp 23318 89
all 23319
imp 23320 89
= 143 161
imp 23322 89
all 23323
imp 23324 89
imp 14061 1050
imp 23325 23326
= 1895 17
imp 23328 89
all 23329
imp 23330 89
imp 123 4986
imp 23331 23332
all 23333
spec 140 17 5270
spec 23334 70 23335
spec 23327 5 23336
= 143 2429
imp 23338 89
all 23339
imp 23340 89
imp 686 23341
spec 715 17 5270
spec 23342 1 23343
spec 12384 1 12385
spec 112 1 5270
mp 112 23345 23346
subst 206 0 1 5270 12709
mp 206 5270 23348
intro 23349
mp 8922 23347 23350
mp 686 23344 23351
mp 23321 23337 23352
= 163 1
imp 23354 14061
spec 125 70 5270
spec 23355 5 23356
mp 1574 23357 5270
mp 23317 23353 23358
intro 23359
= 163 391
refl 70
law 23362
subst 23361 1 0 5270 23363
subst 23354 17296 0 17298 23364
= 1 163
subst 23366 70 5 5270 23363
subst 2507 70 0 23365 23367
mp 285 5270 23368
intro 23369
mp 207 23360 23370
mp 132 5270 23371
intro 23372
gen 23373
mp 1576 5270 23374
intro 23375
dne 23376
intro 23377
intro 23378
gen 23379
gen 23380
mp 3212 23315 23381
intro 23382
mp 413 5270 5270
intro 23384
intro 23385
mp 415 5270 23386
intro 23387
dne 23388
mp 412 23389 5270
mp 206 5270 23390
intro 23391
imp 2165 206
= 70 127
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
imp 3978 206
all 23399
imp 396 23400
spec 3203 5 5270
spec 23401 17 23402
mp 23398 23403 5270
spec 23393 1 23404
mp 411 5270 5270
intro 23406
intro 23407
mp 415 5270 23408
intro 23409
dne 23410
mp 280 23411 5270
mp 410 23405 23412
mp 206 5270 23413
intro 23414
mp 412 23392 23415
intro 23416
dne 23417
intro 23418
gen 23419
intro 23420
gen 23421
gen 23422
mp 3208 23383 23423
intro 23424
imp 1345 429
imp 1347 429
imp 657 1364
all 23428
all 23429
imp 23430 1614
imp 23431 89
imp 23432 89
imp 303 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
= 1653 127
imp 23442 89
imp 23441 23443
imp 23444 89
imp 23445 89
all 23446
imp 23447 89
imp 2455 89
imp 1390 23449
imp 1389 23450
imp 23451 89
imp 23448 23452
imp 23453 89
imp 23454 89
imp 23427 23455
imp 23456 89
imp 23457 89
imp 23426 23458
imp 23459 89
imp 1899 429
imp 287 429
imp 657 1817
all 23463
all 23464
imp 23465 1614
imp 23466 89
imp 23467 89
imp 303 23468
imp 23469 89
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
imp 23476 380
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 2092
imp 23482 89
imp 23483 89
imp 23462 23484
imp 23485 89
imp 23486 89
imp 23461 23487
imp 23488 89
imp 23489 1347
imp 1939 23490
= 1653 476
imp 23492 89
imp 3672 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
= 2757 127
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
imp 2711 23503
imp 2698 23504
imp 23505 89
imp 23498 23506
imp 23507 89
imp 23508 89
imp 21713 23509
imp 23510 89
imp 23511 89
imp 3658 23512
imp 23513 89
= 142 5
imp 3535 23515
imp 23514 23516
all 23517
all 23518
= 1653 304
imp 23520 89
imp 20750 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
= 5131 127
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
imp 8363 23531
imp 5130 23532
imp 23533 89
imp 23526 23534
imp 23535 89
imp 23536 89
imp 9262 23537
imp 23538 89
imp 23539 89
imp 20734 23540
imp 23541 89
imp 20531 2076
imp 23542 23543
all 23544
all 23545
all 23546
imp 13304 2009
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
imp 2019 21049
imp 5233 23553
imp 23554 89
imp 23552 23555
imp 23556 89
imp 23557 89
imp 1977 23558
imp 23559 89
imp 23560 89
imp 13290 23561
imp 23562 89
imp 5224 2054
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 2019 5239
imp 5233 23569
imp 23570 89
imp 23568 23571
imp 23572 89
imp 23573 89
imp 2038 23574
imp 23575 89
imp 23576 89
imp 5194 23577
imp 23578 89
imp 23579 2076
imp 23563 23580
all 23581
all 23582
all 23583
all 23584
spec 2083 127 5270
spec 23585 17 23586
spec 23547 5 23587
spec 23519 1 23588
spec 2079 0 23589
spec 23491 17 23590
mp 1407 23591 5270
intro 12709
mp 23426 5270 23593
mp 23427 5270 23593
imp 657 344
all 23596
all 23597
imp 23598 661
imp 23599 89
imp 23600 89
imp 303 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
* 51 17
= 23610 17
imp 23611 89
imp 23609 23612
imp 23613 89
spec 23446 51 5270
spec 1259 127 5270
mp 23609 5270 23616
spec 56 17 5270
mp 23611 23617 23618
intro 23619
mp 23614 23615 23620
intro 23621
mp 23448 5270 23622
intro 5270
intro 23624
mp 23451 23623 23625
intro 23626
mp 23454 23595 23627
intro 23628
mp 23457 23594 23629
intro 23630
mp 23460 23592 23631
mp 285 5270 23632
intro 23633
gen 23634
mp 1409 5270 23635
intro 23636
dne 23637
intro 23638
gen 23639
intro 23640
gen 23641
gen 23642
mp 3204 23425 23643
intro 23644
= 17 150
imp 17672 3694
imp 23647 89
imp 23648 89
all 23649
= 127 148
= 1 475
refl 148
law 23653
subst 23652 148 15453 15663 23654
imp 2716 2710
imp 1347 2710
imp 482 2735
all 23658
all 23659
imp 23660 7214
imp 23661 89
imp 23662 89
imp 303 23663
imp 23664 89
imp 23665 89
all 23666
imp 23667 89
imp 23668 89
all 23669
imp 23670 89
imp 23671 1380
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
imp 23676 4543
imp 23677 89
imp 23678 89
imp 23657 23679
imp 23680 89
imp 23681 89
imp 23656 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 2989 23687
imp 2991 1976
imp 23689 89
imp 23688 23690
imp 23691 89
imp 17406 287
imp 2749 17409
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
imp 17415 2798
imp 2698 23699
imp 23700 89
imp 23698 23701
imp 23702 89
imp 23703 89
imp 23693 23704
imp 23705 89
imp 23706 89
imp 2717 23707
imp 23708 89
imp 23709 89
all 23710
imp 23711 89
imp 2989 23712
imp 23713 2993
imp 23714 89
* 1847 17
= 23716 0
imp 23717 1976
* 542 127
= 64 23719
imp 23720 89
imp 3672 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23717 89
imp 23727 2798
imp 2698 23728
imp 23729 89
imp 23726 23730
imp 23731 89
imp 23732 89
imp 23718 23733
imp 23734 89
imp 23735 89
imp 3658 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 2989 23741
imp 23742 3691
imp 23743 89
= 23719 0
imp 23745 2710
* 504 142
= 64 23747
imp 23748 89
imp 21747 23749
imp 23750 89
imp 23751 89
all 23752
imp 23753 89
imp 23745 89
imp 23755 5136
imp 5130 23756
imp 23757 89
imp 23754 23758
imp 23759 89
imp 23760 89
imp 23746 23761
imp 23762 89
imp 23763 89
imp 21732 23764
imp 23765 89
imp 23766 89
all 23767
imp 23768 89
imp 2709 23769
imp 5152 1976
imp 23771 89
imp 23770 23772
imp 23773 89
imp 17868 1976
imp 13529 17871
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 17877 5136
imp 5130 23781
imp 23782 89
imp 23780 23783
imp 23784 89
imp 23785 89
imp 23775 23786
imp 23787 89
imp 23788 89
imp 13515 23789
imp 23790 89
imp 23791 89
all 23792
imp 23793 89
imp 2709 23794
imp 23795 13548
imp 23796 89
imp 5121 380
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 390 5136
imp 5130 23803
imp 23804 89
imp 23802 23805
imp 23806 89
imp 23807 89
imp 288 23808
imp 23809 89
imp 23810 89
imp 5091 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
imp 2709 23816
imp 23817 5154
imp 23818 89
= 142 128
imp 23819 23820
imp 23797 23821
imp 23774 23822
= 23747 0
imp 23824 6906
* 3098 350
= 64 23826
imp 23827 89
imp 18277 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 23824 89
imp 23834 5239
imp 5233 23835
imp 23836 89
imp 23833 23837
imp 23838 89
imp 23839 89
imp 23825 23840
imp 23841 89
imp 23842 89
imp 18263 23843
imp 23844 89
imp 23845 89
all 23846
imp 23847 89
imp 5188 23848
imp 23849 18296
imp 23850 89
imp 17982 1347
imp 13205 17985
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 17991 5239
imp 5233 23858
imp 23859 89
imp 23857 23860
imp 23861 89
imp 23862 89
imp 23852 23863
imp 23864 89
imp 23865 89
imp 13191 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 5188 23871
imp 23872 13227
imp 23873 89
imp 23579 89
all 23875
imp 23876 89
imp 5188 23877
imp 23878 5257
imp 23879 89
imp 23880 9484
imp 23874 23881
imp 23851 23882
all 23883
= 23826 0
imp 23885 287
* 4274 476
= 64 23887
imp 23888 89
imp 13621 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 23885 89
imp 23895 6334
imp 6328 23896
imp 23897 89
imp 23894 23898
imp 23899 89
imp 23900 89
imp 23886 23901
imp 23902 89
imp 23903 89
imp 13607 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 6283 23909
imp 23910 13640
imp 23911 89
imp 18059 1347
imp 13252 18062
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 18068 6334
imp 6328 23919
imp 23920 89
imp 23918 23921
imp 23922 89
imp 23923 89
imp 23913 23924
imp 23925 89
imp 23926 89
imp 13238 23927
imp 23928 89
imp 23929 89
all 23930
imp 23931 89
imp 6283 23932
imp 23933 13274
imp 23934 89
imp 6283 20650
imp 23936 6352
imp 23937 89
imp 23938 2966
imp 23935 23939
imp 23912 23940
all 23941
all 23942
* 4274 142
= 23944 0
imp 23945 287
* 4141 350
= 64 23947
imp 23948 89
imp 13671 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 23945 89
imp 23955 6510
imp 6504 23956
imp 23957 89
imp 23954 23958
imp 23959 89
imp 23960 89
imp 23946 23961
imp 23962 89
imp 23963 89
imp 13657 23964
imp 23965 89
imp 23966 89
all 23967
imp 23968 89
imp 6459 23969
imp 23970 13693
imp 23971 89
= 4274 0
imp 23973 1347
= 64 4141
imp 23975 89
imp 13716 23976
imp 23977 89
imp 23978 89
all 23979
imp 23980 89
imp 23973 89
imp 23982 6510
imp 6504 23983
imp 23984 89
imp 23981 23985
imp 23986 89
imp 23987 89
imp 23974 23988
imp 23989 89
imp 23990 89
imp 13702 23991
imp 23992 89
imp 23993 89
all 23994
imp 23995 89
imp 6459 23996
imp 23997 13735
imp 23998 89
imp 6765 2966
imp 23999 24000
imp 23972 24001
all 24002
all 24003
all 24004
imp 207 24005
imp 17415 24006
imp 13775 2893
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
imp 2862 6618
imp 6612 24013
imp 24014 89
imp 24012 24015
imp 24016 89
imp 24017 89
imp 2891 24018
imp 24019 89
imp 24020 89
imp 13761 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 6567 24026
imp 24027 13797
imp 24028 89
imp 13820 2915
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
imp 2711 6618
imp 6612 24035
imp 24036 89
imp 24034 24037
imp 24038 89
imp 24039 89
imp 2913 24040
imp 24041 89
imp 24042 89
imp 13806 24043
imp 24044 89
imp 24045 89
all 24046
imp 24047 89
imp 6567 24048
imp 24049 13839
imp 24050 89
imp 6816 2966
imp 24051 24052
imp 24029 24053
all 24054
all 24055
all 24056
imp 207 24057
imp 1501 24058
all 24059
spec 3015 350 5270
spec 24060 577 24061
spec 24007 5 24062
mp 17386 24063 19413
= 0 5
spec 8923 5 8924
spec 12391 5 12392
mp 4639 24067 5270
mp 682 24066 24068
mp 24065 24069 16154
intro 24070
mp 1501 24064 24071
spec 23943 127 24072
spec 23884 17 24073
spec 23823 142 24074
imp 21747 1495
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
imp 24080 13149
imp 24081 89
imp 24082 89
imp 7181 24083
imp 24084 89
imp 24085 89
imp 21732 24086
imp 24087 89
imp 24088 89
all 24089
imp 24090 89
imp 2709 24091
imp 24092 23772
imp 24093 89
s 23747
+ 24095 1
= 24096 17647
imp 24097 89
all 24098
imp 24099 89
+ 17652 23747
= 17 24101
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
imp 24100 24106
imp 24107 89
imp 24108 89
imp 17644 24109
imp 24110 89
imp 24111 89
imp 303 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
= 541 17729
imp 24121 89
all 24122
imp 24123 89
+ 17734 142
= 17 24125
imp 24126 89
all 24127
imp 24128 89
imp 24129 89
imp 24124 24130
imp 24131 89
imp 24132 89
imp 17726 24133
imp 24134 89
imp 24135 89
imp 303 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
all 24142
imp 24143 89
imp 17754 119
imp 24144 24145
= 541 17837
imp 24147 89
all 24148
imp 24149 89
+ 17842 142
= 17 24151
imp 24152 89
all 24153
imp 24154 89
imp 24155 89
imp 24150 24156
imp 24157 89
imp 24158 89
imp 17834 24159
imp 24160 89
imp 24161 89
imp 303 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
all 24168
imp 24169 89
imp 17862 119
imp 24170 24171
all 24172
spec 2240 577 5270
spec 24173 1 24174
spec 24146 578 24175
mp 17672 24176 5270
* 3098 127
s 24178
+ 24179 1
= 24180 17729
imp 24181 89
all 24182
imp 24183 89
+ 17734 24178
= 17 24185
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
imp 24184 24190
imp 24191 89
imp 24192 89
imp 17726 24193
imp 24194 89
imp 24195 89
imp 303 24196
imp 24197 89
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
imp 11848 24204
spec 1224 476 5270
spec 24205 5 24206
mp 4639 24207 5270
mp 24120 24177 24208
subst 24094 1 578 24209 5270
mp 23744 24075 24210
mp 23715 24211 5270
mp 23692 24212 5270
subst 8077 15453 148 23655 24213
intro 24214
mp 3693 5270 5270
intro 24216
intro 24217
mp 23647 5270 24218
intro 24219
dne 24220
mp 3693 24215 24221
intro 24222
mp 17672 5270 5270
intro 24224
intro 24225
mp 23647 5270 24226
intro 24227
dne 24228
mp 17672 24223 24229
intro 24230
mp 23648 24231 5270
mp 23651 5270 24232
intro 24233
gen 24234
mp 23650 5270 24235
intro 24236
dne 24237
intro 24238
mp 3091 5270 5270
intro 24240
intro 24241
mp 3093 5270 24242
intro 24243
dne 24244
mp 3091 24239 24245
intro 24246
mp 3043 5270 5270
intro 24248
intro 24249
mp 3093 5270 24250
intro 24251
dne 24252
mp 3043 24247 24253
intro 24254
mp 3094 24255 5270
mp 23646 5270 24256
intro 24257
gen 24258
mp 3096 5270 24259
intro 24260
dne 24261
intro 24262
intro 24263
intro 24264
gen 24265
gen 24266
gen 24267
gen 24268
gen 24269
mp 3198 23645 24270
intro 24271
imp 2200 686
all 24273
imp 3018 24274
all 24275
imp 2187 686
all 24277
ind 3018
subst 258 1 51 15888 5756
spec 677 0 5270
subst 686 51 1 24280 24281
intro 24282
gen 24283
mp 24278 24279 24284
subst 274 5 2215 5270 11346
= 673 348
imp 24287 89
all 24288
imp 24289 89
= 673 540
imp 24291 89
all 24292
imp 24293 89
= 673 983
imp 24295 89
all 24296
imp 24297 89
imp 686 24298
imp 24294 24299
spec 693 183 5270
spec 24300 1 24301
spec 677 17 5270
mp 24290 24302 24303
imp 604 686
spec 24305 1 5270
mp 2214 24306 5270
mp 686 24304 24307
subst 686 2215 5 24286 24308
intro 24309
mp 2216 24310 16079
intro 24311
mp 2214 24312 16084
intro 24313
mp 2219 24314 5270
mp 682 5270 24315
intro 24316
gen 24317
mp 2221 15942 24318
intro 24319
dne 24320
intro 24321
gen 24322
intro 24323
gen 24324
mp 24276 24285 24325
mp 3019 24272 24326
intro 24327
= 1 18
= 13 0
mp 2997 5270 5270
intro 24331
intro 24332
mp 2999 5270 24333
intro 24334
dne 24335
mp 2991 24336 5270
subst 274 5 0 24337 11346
= 2 0
mp 3002 5270 5270
intro 24340
intro 24341
mp 3004 5270 24342
intro 24343
dne 24344
mp 2991 24345 5270
subst 258 1 0 24346 5756
add0 0
law 24348
subst 24339 0 1 24347 24349
subst 24330 0 5 24338 24350
refl 8
law 24352
subst 24329 8 0 24351 24353
mp 2992 5270 5270
intro 24355
intro 24356
mp 2994 5270 24357
intro 24358
dne 24359
mp 2991 24360 5270
subst 12399 0 8 24354 24361
mp 2966 5270 24362
intro 24363
imp 20435 1976
imp 13529 20438
imp 24366 89
imp 24367 89
all 24368
imp 24369 89
imp 20444 5136
imp 5130 24371
imp 24372 89
imp 24370 24373
imp 24374 89
imp 24375 89
imp 24365 24376
imp 24377 89
imp 24378 89
imp 13515 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
imp 20750 8357
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
imp 24389 20523
imp 24390 89
imp 24391 89
imp 9262 24392
imp 24393 89
imp 24394 89
imp 20734 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 5121 2915
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
imp 2711 5136
imp 5130 24406
imp 24407 89
imp 24405 24408
imp 24409 89
imp 24410 89
imp 3522 24411
imp 24412 89
imp 24413 89
imp 5091 24414
imp 24415 89
imp 24416 89
all 24417
imp 24418 89
= 127 25
imp 24419 24420
imp 24400 24421
imp 24384 24422
= 3753 0
imp 24424 2710
= 64 3257
imp 24426 89
imp 13571 24427
imp 24428 89
imp 24429 89
all 24430
imp 24431 89
imp 24424 89
imp 24433 5239
imp 5233 24434
imp 24435 89
imp 24432 24436
imp 24437 89
imp 24438 89
imp 24425 24439
imp 24440 89
imp 24441 89
imp 13557 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 7033 1347
imp 13205 8041
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
imp 24453 20582
imp 24454 89
imp 24455 89
imp 24448 24456
imp 24457 89
imp 24458 89
imp 13191 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
imp 5224 8357
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 8363 5239
imp 5233 24470
imp 24471 89
imp 24469 24472
imp 24473 89
imp 24474 89
imp 8341 24475
imp 24476 89
imp 24477 89
imp 5194 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
imp 24483 9380
imp 24464 24484
imp 24447 24485
all 24486
= 3257 0
imp 24488 287
= 64 3745
imp 24490 89
imp 13621 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
imp 24488 89
imp 24497 6334
imp 6328 24498
imp 24499 89
imp 24496 24500
imp 24501 89
imp 24502 89
imp 24489 24503
imp 24504 89
imp 24505 89
imp 13607 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 8185 1347
imp 13252 8592
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
imp 8598 6334
imp 6328 24518
imp 24519 89
imp 24517 24520
imp 24521 89
imp 24522 89
imp 24512 24523
imp 24524 89
imp 24525 89
imp 13238 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
imp 6319 8041
imp 24532 89
imp 24533 89
all 24534
imp 24535 89
imp 8047 6334
imp 6328 24537
imp 24538 89
imp 24536 24539
imp 24540 89
imp 24541 89
imp 8460 24542
imp 24543 89
imp 24544 89
imp 6289 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
imp 24550 2966
imp 24531 24551
imp 24511 24552
all 24553
all 24554
* 503 142
= 24556 0
imp 24557 287
* 532 350
= 64 24559
imp 24560 89
imp 13671 24561
imp 24562 89
imp 24563 89
all 24564
imp 24565 89
imp 24557 89
imp 24567 6510
imp 6504 24568
imp 24569 89
imp 24566 24570
imp 24571 89
imp 24572 89
imp 24558 24573
imp 24574 89
imp 24575 89
imp 13657 24576
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 8187 1347
imp 13716 8217
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
imp 8223 6510
imp 6504 24588
imp 24589 89
imp 24587 24590
imp 24591 89
imp 24592 89
imp 24582 24593
imp 24594 89
imp 24595 89
imp 13702 24596
imp 24597 89
imp 24598 89
all 24599
imp 24600 89
imp 6762 2966
imp 24601 24602
imp 24581 24603
all 24604
all 24605
all 24606
imp 207 24607
imp 2711 24608
imp 2709 24609
imp 6813 2966
imp 24048 24611
imp 24026 24612
all 24613
all 24614
all 24615
imp 207 24616
imp 1501 24617
imp 5188 24618
all 24619
spec 2977 350 5270
spec 24620 142 24621
spec 24610 127 24622
mp 2989 24623 5270
mp 2019 24624 5270
mp 390 24625 5270
spec 24555 17 24626
spec 24487 5 24627
spec 24423 1 24628
mp 2990 5270 5270
intro 24630
intro 24631
mp 2994 5270 24632
intro 24633
dne 24634
mp 2989 24635 5270
mp 2912 24629 24636
mp 2996 5270 5270
intro 24638
intro 24639
mp 2999 5270 24640
intro 24641
dne 24642
mp 2989 24643 5270
mp 2934 24637 24644
mp 3001 5270 5270
intro 24646
intro 24647
mp 3004 5270 24648
intro 24649
dne 24650
mp 2989 24651 5270
mp 2965 24645 24652
mp 2966 5270 24653
intro 24654
mp 2991 24364 24655
intro 24656
dne 24657
intro 24658
intro 24659
intro 24660
gen 24661
gen 24662
gen 24663
intro 24664
intro 24665
gen 24666
gen 24667
gen 24668
mp 3016 24328 24669
intro 24670
= 127 18
imp 13141 2915
imp 24673 89
imp 24674 89
all 24675
imp 24676 89
imp 24677 24408
imp 24678 89
imp 24679 89
imp 2913 24680
imp 24681 89
imp 24682 89
imp 13127 24683
imp 24684 89
imp 24685 89
all 24686
= 142 2810
imp 24488 285
imp 6319 24491
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 24694 24500
imp 24695 89
imp 24696 89
imp 24689 24697
imp 24698 89
imp 24699 89
imp 6289 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
= 1 18885
imp 24705 24706
imp 5090 2811
imp 20435 2811
imp 2820 5107
all 24710
all 24711
imp 24712 2841
imp 24713 89
imp 24714 89
imp 303 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
= 2853 3753
imp 24724 89
imp 24723 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
= 5131 69
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 20444 24735
imp 5130 24736
imp 24737 89
imp 24730 24738
imp 24739 89
imp 24740 89
imp 24709 24741
imp 24742 89
imp 24743 89
imp 24708 24744
imp 24745 89
= 18885 0
imp 5193 24747
imp 24424 24747
imp 4384 5210
all 24750
all 24751
imp 24752 4405
imp 24753 89
imp 24754 89
imp 303 24755
imp 24756 89
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
imp 24763 24427
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
imp 24768 24436
imp 24769 89
imp 24770 89
imp 24749 24771
imp 24772 89
imp 24773 89
imp 24748 24774
imp 24775 89
= 3745 0
imp 24777 285
= 64 3248
imp 24779 89
imp 6495 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 24777 89
imp 24786 6510
imp 6504 24787
imp 24788 89
imp 24785 24789
imp 24790 89
imp 24791 89
imp 24778 24792
imp 24793 89
imp 24794 89
imp 6465 24795
imp 24796 89
imp 24797 89
all 24798
imp 24799 89
= 1 11598
imp 24800 24801
all 24802
imp 24776 24803
= 3248 0
imp 24805 285
= 64 17310
imp 24807 89
imp 6603 24808
imp 24809 89
imp 24810 89
all 24811
imp 24812 89
imp 24805 89
imp 24814 6618
imp 6612 24815
imp 24816 89
imp 24813 24817
imp 24818 89
imp 24819 89
imp 24806 24820
imp 24821 89
imp 24822 89
imp 6573 24823
imp 24824 89
imp 24825 89
all 24826
imp 24827 89
imp 24828 274
all 24829
imp 24702 24830
all 24831
imp 6896 274
all 24833
imp 6521 24834
all 24835
all 24836
spec 2337 304 5270
spec 24837 2854 24838
spec 24832 2810 24839
spec 24804 59 24840
imp 20750 20989
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
imp 24846 21002
imp 24847 89
imp 24848 89
imp 9262 24849
imp 24850 89
imp 24851 89
imp 20734 24852
imp 24853 89
imp 16347 21039
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 24859 21052
imp 24860 89
imp 24861 89
imp 8025 24862
imp 24863 89
imp 24864 89
imp 16333 24865
imp 24866 89
imp 13304 8357
imp 24868 89
imp 24869 89
all 24870
imp 24871 89
imp 24872 24472
imp 24873 89
imp 24874 89
imp 9262 24875
imp 24876 89
imp 24877 89
imp 13290 24878
imp 24879 89
* 1 163
= 24881 3257
imp 24882 89
imp 24763 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
= 5234 163
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
imp 24433 24893
imp 5233 24894
imp 24895 89
imp 24888 24896
imp 24897 89
imp 24898 89
imp 24749 24899
imp 24900 89
imp 24901 89
imp 24748 24902
imp 24903 89
imp 24880 24904
imp 24867 24905
imp 8363 24906
imp 8047 24907
imp 6283 24908
imp 8185 2710
= 1916 503
imp 24911 89
imp 17541 24912
imp 24913 89
imp 24914 89
all 24915
imp 24916 89
= 6329 17
imp 24918 89
all 24919
imp 24920 89
imp 24921 89
imp 8598 24922
imp 6328 24923
imp 24924 89
imp 24917 24925
imp 24926 89
imp 24927 89
imp 24910 24928
imp 24929 89
imp 24930 89
imp 17527 24931
imp 24932 89
imp 17692 8041
imp 24934 89
imp 24935 89
all 24936
imp 24937 89
imp 24938 24539
imp 24939 89
imp 24940 89
imp 8025 24941
imp 24942 89
imp 24943 89
imp 17678 24944
imp 24945 89
= 11598 0
imp 6288 24947
imp 24488 24947
imp 11674 6305
all 24950
all 24951
= 349 11680
imp 24953 89
all 24954
imp 24955 89
+ 11685 127
= 17 24957
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
imp 24956 24962
imp 24963 89
imp 24964 89
imp 24952 24965
imp 24966 89
imp 24967 89
imp 303 24968
imp 24969 89
imp 24970 89
all 24971
imp 24972 89
imp 24973 89
all 24974
imp 24975 89
= 2853 3745
imp 24977 89
imp 24976 24978
imp 24979 89
imp 24980 89
all 24981
imp 24982 89
= 6329 69
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
imp 24497 24988
imp 6328 24989
imp 24990 89
imp 24983 24991
imp 24992 89
imp 24993 89
imp 24949 24994
imp 24995 89
imp 24996 89
imp 24948 24997
imp 24998 89
imp 24946 24999
imp 24933 25000
imp 8047 25001
imp 8598 25002
imp 6459 25003
all 25004
imp 6464 6906
imp 8187 6906
imp 4475 6481
all 25008
all 25009
imp 25010 9402
imp 25011 89
imp 25012 89
imp 303 25013
imp 25014 89
imp 25015 89
all 25016
imp 25017 89
imp 25018 89
all 25019
imp 25020 89
= 1916 532
imp 25022 89
imp 25021 25023
imp 25024 89
imp 25025 89
all 25026
imp 25027 89
= 6505 17
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
imp 8223 25033
imp 6504 25034
imp 25035 89
imp 25028 25036
imp 25037 89
imp 25038 89
imp 25007 25039
imp 25040 89
imp 25041 89
imp 25006 25042
imp 25043 89
imp 13716 8592
imp 25045 89
imp 25046 89
all 25047
imp 25048 89
imp 8598 6510
imp 6504 25050
imp 25051 89
imp 25049 25052
imp 25053 89
imp 25054 89
imp 24512 25055
imp 25056 89
imp 25057 89
imp 13702 25058
imp 25059 89
= 5692 0
imp 6464 25061
imp 24777 25061
+ 2719 324
= 184 25064
imp 25065 89
all 25066
imp 25067 89
imp 25068 6481
all 25069
all 25070
s 15041
* 25072 5
s 25073
= 349 25074
imp 25075 89
all 25076
imp 25077 89
* 1 25074
+ 25079 127
= 17 25080
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
imp 25078 25085
imp 25086 89
imp 25087 89
imp 25071 25088
imp 25089 89
imp 25090 89
imp 303 25091
imp 25092 89
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
all 25097
imp 25098 89
= 2853 3248
imp 25100 89
imp 25099 25101
imp 25102 89
imp 25103 89
all 25104
imp 25105 89
= 6505 69
imp 25107 89
all 25108
imp 25109 89
imp 25110 89
imp 24786 25111
imp 6504 25112
imp 25113 89
imp 25106 25114
imp 25115 89
imp 25116 89
imp 25063 25117
imp 25118 89
imp 25119 89
imp 25062 25120
imp 25121 89
imp 25060 25122
imp 25044 25123
imp 8598 25124
imp 8223 25125
imp 6567 25126
all 25127
all 25128
imp 8284 287
= 1916 478
imp 25131 89
imp 13775 25132
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
= 6613 17
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
imp 8320 25142
imp 6612 25143
imp 25144 89
imp 25137 25145
imp 25146 89
imp 25147 89
imp 25130 25148
imp 25149 89
imp 25150 89
imp 13761 25151
imp 25152 89
imp 13820 8217
imp 25154 89
imp 25155 89
all 25156
imp 25157 89
imp 8223 6618
imp 6612 25159
imp 25160 89
imp 25158 25161
imp 25162 89
imp 25163 89
imp 24582 25164
imp 25165 89
imp 25166 89
imp 13806 25167
imp 25168 89
imp 6572 2811
imp 24805 2811
imp 2820 6589
all 25172
all 25173
imp 25174 2841
imp 25175 89
imp 25176 89
imp 303 25177
imp 25178 89
imp 25179 89
all 25180
imp 25181 89
imp 25182 89
all 25183
imp 25184 89
= 2853 17310
imp 25186 89
imp 25185 25187
imp 25188 89
imp 25189 89
all 25190
imp 25191 89
= 6613 69
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
imp 24814 25197
imp 6612 25198
imp 25199 89
imp 25192 25200
imp 25201 89
imp 25202 89
imp 25171 25203
imp 25204 89
imp 25205 89
imp 25170 25206
imp 25207 89
imp 25169 25208
imp 25153 25209
imp 8223 25210
imp 8320 25211
imp 6830 25212
all 25213
all 25214
all 25215
imp 8432 287
= 1916 2719
imp 25218 89
imp 16809 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
= 6877 17
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
imp 8441 25229
imp 6876 25230
imp 25231 89
imp 25224 25232
imp 25233 89
imp 25234 89
imp 25217 25235
imp 25236 89
imp 25237 89
imp 16795 25238
imp 25239 89
imp 16889 2054
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25245 6885
imp 25246 89
imp 25247 89
imp 2127 25248
imp 25249 89
imp 25250 89
imp 16875 25251
imp 25252 89
imp 6835 2811
= 22556 0
imp 25255 2811
imp 2820 6853
all 25257
all 25258
imp 25259 2841
imp 25260 89
imp 25261 89
imp 303 25262
imp 25263 89
imp 25264 89
all 25265
imp 25266 89
imp 25267 89
all 25268
imp 25269 89
* 2719 350
= 2853 25271
imp 25272 89
imp 25270 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
imp 25255 89
= 6877 69
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
imp 25279 25284
imp 6876 25285
imp 25286 89
imp 25278 25287
imp 25288 89
imp 25289 89
imp 25256 25290
imp 25291 89
imp 25292 89
imp 25254 25293
imp 25294 89
imp 25253 25295
imp 25240 25296
imp 2019 25297
imp 8441 25298
imp 6917 25299
all 25300
all 25301
all 25302
all 25303
imp 9276 2751
imp 25305 89
imp 25306 89
all 25307
imp 25308 89
= 6971 17
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 2711 25314
imp 6969 25315
imp 25316 89
imp 25309 25317
imp 25318 89
imp 25319 89
imp 2718 25320
imp 25321 89
imp 25322 89
imp 9261 25323
imp 25324 89
imp 8160 2054
imp 25326 89
imp 25327 89
all 25328
imp 25329 89
imp 2019 6976
imp 6969 25331
imp 25332 89
imp 25330 25333
imp 25334 89
imp 25335 89
imp 2127 25336
imp 25337 89
imp 25338 89
imp 8146 25339
imp 25340 89
imp 6922 2811
imp 2820 6943
all 25343
all 25344
imp 25345 2841
imp 25346 89
imp 25347 89
imp 303 25348
imp 25349 89
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 25356 2856
imp 25357 89
imp 25358 89
all 25359
imp 25360 89
= 6971 69
imp 25362 89
all 25363
imp 25364 89
imp 25365 89
imp 2862 25366
imp 6969 25367
imp 25368 89
imp 25361 25369
imp 25370 89
imp 25371 89
imp 2815 25372
imp 25373 89
imp 25374 89
imp 25342 25375
imp 25376 89
imp 25341 25377
imp 25325 25378
imp 2019 25379
imp 2711 25380
imp 7174 25381
all 25382
all 25383
all 25384
all 25385
all 25386
spec 2889 304 5270
spec 25387 476 25388
spec 25304 350 25389
spec 25216 127 25390
spec 25129 17 25391
spec 25005 5 25392
spec 24909 1 25393
mp 5188 25394 5270
mp 8363 25395 5270
mp 2711 25396 5270
mp 24854 25397 5270
mp 24685 25398 5270
mp 24746 24841 25399
spec 24707 142 25400
mp 24447 25401 5270
mp 24688 5270 25402
intro 25403
gen 25404
mp 24687 5270 25405
intro 25406
dne 25407
mp 24672 5270 25408
intro 25409
gen 25410
mp 2933 5270 25411
intro 25412
dne 25413
intro 25414
intro 25415
intro 25416
gen 25417
gen 25418
gen 25419
intro 25420
intro 25421
intro 25422
gen 25423
gen 25424
gen 25425
mp 2978 24671 25426
intro 25427
imp 5090 24747
imp 20435 24747
imp 4384 5107
all 25431
all 25432
imp 25433 4405
imp 25434 89
imp 25435 89
imp 303 25436
imp 25437 89
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
* 1 784
= 25445 3753
imp 25446 89
imp 25444 25447
imp 25448 89
imp 25449 89
all 25450
imp 25451 89
= 5131 784
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
imp 20444 25457
imp 5130 25458
imp 25459 89
imp 25452 25460
imp 25461 89
imp 25462 89
imp 25430 25463
imp 25464 89
imp 25465 89
imp 25429 25466
imp 25467 89
imp 20750 2751
imp 25469 89
imp 25470 89
all 25471
imp 25472 89
imp 2711 20999
imp 5130 25474
imp 25475 89
imp 25473 25476
imp 25477 89
imp 25478 89
imp 2718 25479
imp 25480 89
imp 25481 89
imp 20734 25482
imp 25483 89
imp 5193 24947
imp 24424 24947
imp 11674 5210
all 25487
all 25488
imp 25489 24965
imp 25490 89
imp 25491 89
imp 303 25492
imp 25493 89
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
* 1 2492
= 25501 3257
imp 25502 89
imp 25500 25503
imp 25504 89
imp 25505 89
all 25506
imp 25507 89
= 5234 2492
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
imp 24433 25513
imp 5233 25514
imp 25515 89
imp 25508 25516
imp 25517 89
imp 25518 89
imp 25486 25519
imp 25520 89
imp 25521 89
imp 25485 25522
imp 25523 89
= 6284 5
imp 25525 89
all 25526
imp 25527 89
imp 25528 251
imp 6328 25529
spec 21460 324 21461
spec 25530 51 25531
mp 5233 5270 5270
intro 25533
intro 25534
mp 6282 5270 25535
intro 25536
dne 25537
mp 5233 25532 25538
mp 5193 25539 5270
mp 21454 21455 25540
intro 25541
dne 25542
intro 25543
mp 25485 5270 25544
= 0 3753
= 673 3257
imp 25547 89
all 25548
imp 25549 89
spec 8923 3753 8924
= 673 13451
imp 25552 89
all 25553
imp 25554 89
imp 686 25555
imp 8920 25556
spec 693 304 5270
spec 25557 476 25558
= 0 304
imp 25560 89
= 2 324
imp 25562 89
all 25563
imp 25564 89
spec 12384 304 12385
spec 112 304 5270
mp 25565 25566 25567
subst 206 0 304 5270 12709
mp 7033 5270 25569
intro 25570
mp 25561 25568 25571
mp 13400 25559 25572
= 0 476
imp 25574 89
= 2 304
imp 25576 89
all 25577
imp 25578 89
spec 12384 476 12385
spec 112 476 5270
mp 25579 25580 25581
subst 206 0 476 5270 12709
mp 6906 5270 25583
intro 25584
mp 25575 25582 25585
mp 13363 25573 25586
mp 25550 25551 25587
= 1 3257
refl 3753
law 25590
subst 25589 3753 0 5270 25591
mp 25546 25588 25592
intro 25593
mp 24424 25594 5270
intro 25595
dne 25596
intro 25597
mp 25486 5270 25598
= 21562 4391
imp 25600 89
all 25601
imp 25602 89
+ 4396 2492
= 17 25604
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
imp 25603 25609
imp 25610 89
imp 25611 89
imp 25433 25612
imp 25613 89
imp 25614 89
imp 303 25615
imp 25616 89
imp 25617 89
all 25618
imp 25619 89
imp 25620 89
all 25621
imp 25622 89
* 59 784
= 25624 3753
imp 25625 89
imp 25623 25626
imp 25627 89
spec 25506 59 5270
= 1719 11680
imp 25630 89
all 25631
imp 25632 89
+ 11685 1717
= 17 25634
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
imp 25633 25639
imp 25640 89
imp 25641 89
imp 25489 25642
imp 25643 89
imp 25644 89
imp 303 25645
imp 25646 89
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
all 25651
imp 25652 89
imp 16347 25653
imp 15122 6305
all 25655
all 25656
* 476 127
s 25658
+ 25659 1
= 25660 15128
imp 25661 89
all 25662
imp 25663 89
+ 15133 25658
= 17 25665
imp 25666 89
all 25667
imp 25668 89
imp 25669 89
imp 25664 25670
imp 25671 89
imp 25672 89
imp 25657 25673
imp 25674 89
imp 25675 89
imp 303 25676
imp 25677 89
imp 25678 89
all 25679
imp 25680 89
imp 25681 89
all 25682
imp 25683 89
imp 21258 25684
all 25685
imp 13518 558
imp 25687 89
imp 25688 89
imp 303 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
+ 4104 476
= 184 25698
imp 25699 89
all 25700
imp 25701 89
imp 25702 6481
all 25703
all 25704
+ 478 142
s 25706
* 25707 5
s 25708
= 1719 25709
imp 25710 89
all 25711
imp 25712 89
* 1 25709
+ 25714 1717
= 17 25715
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
imp 25713 25720
imp 25721 89
imp 25722 89
imp 25705 25723
imp 25724 89
imp 25725 89
imp 303 25726
imp 25727 89
imp 25728 89
all 25729
imp 25730 89
imp 25731 89
all 25732
imp 25733 89
imp 21337 25734
all 25735
all 25736
imp 13571 25737
imp 1097 6589
all 25739
all 25740
imp 25741 1173
imp 25742 89
imp 25743 89
imp 303 25744
imp 25745 89
imp 25746 89
all 25747
imp 25748 89
imp 25749 89
all 25750
imp 25751 89
imp 1713 6589
all 25753
all 25754
imp 25755 1737
imp 25756 89
imp 25757 89
imp 303 25758
imp 25759 89
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
all 25764
imp 25765 89
imp 25752 25766
all 25767
all 25768
imp 21258 25769
all 25770
spec 1754 324 5270
spec 25771 350 25772
spec 25738 5 25773
mp 25697 25774 5270
spec 25686 142 25775
spec 25654 1 25776
mp 20750 25777 5270
mp 25623 5270 25778
* 69 2492
= 25780 1
* 12320 1916
* 2615 12320
= 25783 1
* 304 1916
* 324 12320
= 25786 5131
refl 25785
law 25788
subst 25787 1916 476 5270 25789
= 25783 21684
refl 25782
law 25792
subst 25791 12320 304 5270 25793
subst 25784 25785 3753 25790 25794
* 1 12288
= 1 25783
* 1 2620
* 5 25798
* 5 12317
* 17 25800
= 25801 1
* 64 2620
spec 21689 2620 21691
* 59 2620
* 69 12317
* 1 12317
= 25806 25807
refl 25805
law 25809
subst 25808 59 64 12410 25810
= 1 25806
spec 84 2620 21700
subst 25812 25805 25799 25813 25810
subst 25802 25805 25803 25811 25814
subst 25802 25803 25796 25804 25815
* 127 1916
* 5 25817
* 142 12320
* 17 25819
= 25820 70
= 25819 1
* 5 2492
= 25823 59
refl 25445
law 25825
subst 25824 784 2620 12353 25826
* 1653 17
* 21678 1
* 5 1391
= 25829 25830
spec 85 127 21690
spec 25831 17 25832
* 391 17
* 2429 127
= 25835 1653
spec 12339 1 12340
refl 25834
law 25838
subst 25836 391 1653 25837 25839
= 1 25835
* 2397 1
* 350 59
= 25842 25843
all 25844
spec 86 127 5270
spec 25845 1 25846
spec 12328 17 25847
subst 25841 25834 25817 25848 25839
subst 25822 25834 25828 25840 25849
subst 25822 25828 25445 25833 25850
subst 25822 25445 25798 25827 25851
refl 25818
law 25853
subst 25821 25817 25798 25852 25854
* 2615 1
* 17 1391
= 25856 25857
spec 12297 127 12298
spec 25858 1916 25859
subst 25784 25818 25799 25855 25860
subst 25784 25799 25796 25816 25861
subst 25797 25782 25796 25862 25793
* 64 784
* 11595 2492
= 25865 21687
refl 25864
law 25867
subst 25866 784 2620 12353 25868
= 25780 25501
refl 25624
law 25871
subst 25870 59 64 12410 25872
subst 25781 25864 25803 25869 25873
subst 25781 25803 25796 25804 25874
subst 25781 25796 25782 25863 25875
subst 25781 25782 3753 25795 25876
mp 25625 25779 25877
intro 25878
mp 25628 25629 25879
intro 25880
mp 25508 5270 25881
= 5234 142
imp 25883 89
all 25884
imp 25885 89
imp 25886 89
= 6329 350
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
= 6329 2397
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
imp 6334 25897
imp 25892 25898
imp 6459 25899
imp 6510 25111
imp 25033 25901
imp 6567 25902
all 25903
spec 2693 324 5270
spec 25904 127 25905
spec 25900 17 25906
mp 6283 25907 5270
= 3404 324
imp 25909 89
imp 13571 25910
imp 25911 89
imp 25912 89
all 25913
imp 25914 89
imp 8047 25887
imp 5233 25916
imp 25917 89
imp 25915 25918
imp 25919 89
imp 25920 89
imp 16983 25921
imp 25922 89
imp 25923 89
imp 13557 25924
imp 25925 89
imp 8185 6906
imp 16584 8592
imp 25928 89
imp 25929 89
all 25930
imp 25931 89
imp 25932 24520
imp 25933 89
imp 25934 89
imp 25927 25935
imp 25936 89
imp 25937 89
imp 16569 25938
imp 25939 89
imp 25940 24519
imp 6495 8217
imp 25942 89
imp 25943 89
all 25944
imp 25945 89
imp 25946 24590
imp 25947 89
imp 25948 89
imp 9537 25949
imp 25950 89
imp 25951 89
imp 6465 25952
imp 25953 89
imp 25954 24589
all 25955
imp 6629 6620
all 25957
all 25958
spec 1956 324 5270
spec 25959 304 25960
spec 25956 350 25961
spec 25941 127 25962
mp 25926 25963 5270
mp 5233 25964 25538
mp 8047 25965 5270
mp 25887 25908 25966
imp 16347 23521
imp 25968 89
imp 25969 89
all 25970
imp 25971 89
imp 8363 21049
imp 5233 25973
imp 25974 89
imp 25972 25975
imp 25976 89
imp 25977 89
imp 16973 25978
imp 25979 89
imp 25980 89
imp 16333 25981
imp 25982 89
imp 17541 8041
imp 25984 89
imp 25985 89
all 25986
imp 25987 89
imp 25988 24539
imp 25989 89
imp 25990 89
imp 16983 25991
imp 25992 89
imp 25993 89
imp 17527 25994
imp 25995 89
imp 25996 24538
imp 6495 8592
imp 25998 89
imp 25999 89
all 26000
imp 26001 89
imp 26002 25052
imp 26003 89
imp 26004 89
imp 8576 26005
imp 26006 89
imp 26007 89
imp 6465 26008
imp 26009 89
imp 26010 25051
all 26011
spec 25959 476 25960
spec 26012 142 26013
spec 25997 17 26014
mp 25983 26015 5270
mp 5233 26016 25538
mp 8363 26017 5270
mp 21049 25967 26018
intro 26019
intro 26020
mp 25515 25882 26021
intro 26022
mp 25518 25599 26023
intro 26024
mp 25521 25545 26025
intro 26026
intro 26027
mp 2750 5270 5270
intro 26029
intro 26030
mp 25469 5270 26031
intro 26032
dne 26033
mp 2750 26028 26034
intro 26035
mp 20750 5270 5270
intro 26037
intro 26038
mp 25469 5270 26039
intro 26040
dne 26041
mp 20750 26036 26042
intro 26043
mp 25470 26044 5270
mp 25524 5270 26045
intro 26046
gen 26047
mp 25472 5270 26048
intro 26049
dne 26050
intro 26051
mp 25475 5270 5270
intro 26053
intro 26054
mp 25477 5270 26055
intro 26056
dne 26057
mp 25475 26052 26058
intro 26059
mp 25473 5270 5270
intro 26061
intro 26062
mp 25477 5270 26063
intro 26064
dne 26065
mp 25473 26060 26066
intro 26067
mp 25478 5270 5270
intro 26069
intro 26070
mp 25480 5270 26071
intro 26072
dne 26073
mp 25478 26068 26074
intro 26075
mp 2718 5270 5270
intro 26077
intro 26078
mp 25480 5270 26079
intro 26080
dne 26081
mp 2718 26076 26082
intro 26083
mp 25481 5270 5270
intro 26085
intro 26086
mp 25483 5270 26087
intro 26088
dne 26089
mp 25481 26084 26090
intro 26091
mp 20734 5270 5270
intro 26093
intro 26094
mp 25483 5270 26095
intro 26096
dne 26097
mp 20734 26092 26098
intro 26099
mp 25484 26100 5270
intro 26101
mp 2752 5270 26031
intro 26103
dne 26104
mp 2750 26102 26105
intro 26106
mp 2749 5270 5270
intro 26108
intro 26109
mp 2752 5270 26110
intro 26111
dne 26112
mp 2749 26107 26113
intro 26114
mp 2753 26115 5270
mp 25468 5270 26116
intro 26117
gen 26118
mp 2755 5270 26119
intro 26120
dne 26121
intro 26122
mp 2764 5270 5270
intro 26124
intro 26125
mp 2766 5270 26126
intro 26127
dne 26128
mp 2764 26123 26129
intro 26130
mp 2756 5270 5270
intro 26132
intro 26133
mp 2766 5270 26134
intro 26135
dne 26136
mp 2756 26131 26137
intro 26138
mp 2767 5270 5270
intro 26140
intro 26141
mp 2769 5270 26142
intro 26143
dne 26144
mp 2767 26139 26145
intro 26146
mp 2769 5270 26079
intro 26148
dne 26149
mp 2718 26147 26150
intro 26151
mp 2770 5270 5270
intro 26153
intro 26154
mp 2772 5270 26155
intro 26156
dne 26157
mp 2770 26152 26158
intro 26159
mp 2717 5270 5270
intro 26161
intro 26162
mp 2772 5270 26163
intro 26164
dne 26165
mp 2717 26160 26166
intro 26167
mp 2773 26168 5270
intro 26169
intro 26170
intro 26171
intro 26172
intro 26173
gen 26174
gen 26175
gen 26176
gen 26177
gen 26178
gen 26179
gen 26180
mp 2890 25428 26181
intro 26182
imp 702 395
imp 395 702
imp 26185 89
imp 26184 26186
imp 920 2659
all 26188
imp 803 256
imp 255 26190
all 26191
= 59 161
imp 26193 89
all 26194
imp 26195 89
imp 26196 255
imp 255 26196
imp 26198 89
imp 26197 26199
imp 26200 89
imp 26192 26201
all 26202
spec 2685 5 5270
spec 26203 1 26204
spec 2683 17 26205
mp 2259 5270 5270
intro 26207
intro 26208
mp 2261 5270 26209
intro 26210
dne 26211
spec 2258 1 26212
mp 920 26213 5270
mp 257 26214 5270
subst 920 1 127 26215 5270
mp 2455 5270 26216
intro 26217
dne 26218
intro 26219
intro 26220
gen 26221
mp 26189 26206 26222
mp 26184 5270 5270
intro 26224
intro 26225
mp 26187 26223 26226
intro 26227
dne 26228
mp 702 26229 5270
mp 395 5270 26230
intro 26231
intro 26232
intro 26233
intro 26234
gen 26235
gen 26236
gen 26237
mp 2694 26183 26238
intro 26239
imp 2624 255
imp 255 2624
imp 26242 89
imp 26241 26243
= 59 12317
imp 26245 89
all 26246
imp 26247 89
imp 26248 273
imp 273 26248
imp 26250 89
imp 26249 26251
imp 26252 89
imp 26192 26253
imp 26196 920
imp 920 26196
imp 26256 89
imp 26255 26257
imp 26258 89
imp 2661 26259
all 26260
spec 2673 5 5270
spec 26261 17 26262
spec 26254 1 26263
mp 2677 26264 5270
mp 26241 5270 5270
intro 26266
intro 26267
mp 26244 26265 26268
intro 26269
dne 26270
subst 1577 69 11595 12307 5270
mp 2624 26271 26272
intro 26273
mp 2678 5270 26274
= 1 784
subst 26276 69 11595 12307 23294
= 70 163
imp 26278 89
all 26279
imp 26280 89
imp 23397 26281
spec 705 1 5270
spec 704 5 26283
spec 26282 17 26284
mp 255 26285 5270
subst 1577 11595 69 26277 26286
intro 26287
mp 2679 26275 26288
intro 26289
intro 26290
gen 26291
gen 26292
gen 26293
mp 2686 26240 26294
intro 26295
= 59 163
imp 26297 89
all 26298
imp 26299 89
imp 273 2646
imp 255 26301
all 26302
imp 26303 89
imp 2642 26304
imp 26305 89
imp 26306 89
imp 97 26307
imp 26308 89
= 55 127
imp 26310 89
all 26311
imp 26312 89
imp 920 2646
imp 273 26314
all 26315
imp 26316 89
imp 26313 26317
imp 26318 89
imp 26319 89
imp 2642 26320
imp 26321 89
= 59 2492
imp 26323 89
all 26324
imp 26325 89
* 142 51
= 59 26327
imp 26328 89
all 26329
imp 26330 89
imp 26326 26331
imp 26196 26332
imp 26322 26333
= 55 142
imp 26335 89
all 26336
imp 26337 89
imp 803 2646
imp 920 26339
all 26340
imp 26341 89
imp 26338 26342
imp 26343 89
imp 26344 89
imp 26313 26345
imp 26346 89
= 59 14406
imp 26348 89
all 26349
imp 26350 89
imp 2619 26351
imp 2624 26352
imp 26347 26353
all 26354
imp 2600 920
imp 803 26356
all 26357
imp 26358 89
imp 2592 26359
imp 26360 89
imp 26361 89
imp 2596 26362
imp 26363 89
imp 2614 2624
imp 2619 26365
imp 26364 26366
all 26367
all 26368
spec 2631 1 5270
spec 2630 5 26370
spec 26369 51 26371
spec 26355 17 26372
spec 26334 1 26373
spec 2657 1 5270
spec 2656 5 26375
mp 2661 26376 5270
mp 26309 26374 26377
= 1916 70
spec 26298 17 5270
subst 23366 70 1916 15578 23363
mp 26379 26380 26381
intro 26382
mp 26300 26378 26383
mp 2665 26384 5270
subst 1577 14406 17 14417 26385
intro 26386
mp 2666 5270 26387
= 70 142
imp 26389 89
all 26390
imp 26391 89
= 70 2429
imp 26393 89
all 26394
imp 26395 89
imp 26392 26396
spec 704 17 26283
spec 26397 5 26398
mp 273 26399 5270
intro 26400
mp 2667 26388 26401
intro 26402
intro 26403
gen 26404
gen 26405
gen 26406
mp 2674 26296 26407
intro 26408
spec 97 5 5270
mp 2642 5270 26410
mp 97 5270 16130
spec 2634 1 5270
spec 2633 51 26413
spec 26188 1 5270
mp 273 26415 5270
mp 255 26416 5270
mp 256 26414 26417
intro 26418
intro 26419
gen 26420
mp 2649 26412 26421
intro 26422
mp 2652 26411 26423
intro 26424
intro 26425
gen 26426
gen 26427
mp 2658 26409 26428
intro 26429
spec 92 5 5270
subst 395 5 1 5270 26431
intro 26432
gen 26433
gen 26434
mp 2635 26430 26435
intro 26436
= 59 20490
imp 26438 89
all 26439
imp 26440 89
= 59 1311
imp 26442 89
all 26443
imp 26444 89
= 59 20493
imp 26446 89
all 26447
imp 26448 89
= 59 3499
imp 26450 89
all 26451
imp 26452 89
imp 26453 255
imp 26449 26454
all 26455
imp 26456 89
imp 26445 26457
imp 26458 89
imp 26459 89
imp 26441 26460
imp 26461 89
imp 26462 89
all 26463
* 350 324
= 59 26465
imp 26466 89
all 26467
imp 26468 89
imp 26469 2349
all 26470
imp 26471 89
imp 255 26472
imp 26473 89
imp 26474 89
imp 26449 26475
imp 26476 89
imp 26477 89
all 26478
imp 26479 89
spec 2583 21678 5270
spec 26480 12320 26481
= 70 12317
imp 26483 89
all 26484
imp 26485 89
= 391 1311
imp 26487 89
all 26488
imp 26489 89
= 391 20490
imp 26491 89
all 26492
imp 26493 89
mp 26459 5270 5270
intro 26495
intro 26496
mp 26461 5270 26497
intro 26498
dne 26499
mp 26456 5270 5270
intro 26501
intro 26502
mp 26458 26500 26503
intro 26504
dne 26505
spec 26455 17 26506
= 2610 2610
spec 26492 350 5270
refl 2610
law 26510
mp 26508 26509 26511
intro 26512
mp 26494 26507 26513
= 2615 2615
spec 26488 142 5270
refl 2615
law 26517
mp 26515 26516 26518
intro 26519
mp 26490 26514 26520
* 142 350
= 391 26522
imp 26523 89
all 26524
imp 26525 89
= 70 26522
imp 26527 89
all 26528
imp 26529 89
imp 395 1395
imp 2455 26531
all 14957
spec 1581 17 5270
spec 26533 5 26534
spec 26532 12317 26535
= 391 3499
imp 26537 89
all 26538
imp 26539 89
= 391 20493
imp 26541 89
all 26542
imp 26543 89
= 59 20751
imp 26545 89
all 26546
imp 26547 89
imp 26548 273
imp 26469 26549
= 70 3499
imp 26551 89
all 26552
imp 26553 89
all 26550
imp 26555 89
imp 26554 26556
= 70 20493
imp 26558 89
all 26559
imp 26560 89
imp 26557 89
imp 26562 89
imp 26561 26563
mp 26562 5270 5270
intro 26565
intro 26566
mp 26564 5270 26567
intro 26568
dne 26569
mp 26555 5270 5270
intro 26571
intro 26572
mp 26557 26570 26573
intro 26574
dne 26575
spec 26550 17 26576
mp 26544 26577 5270
mp 26540 26578 5270
mp 698 26536 26579
= 59 23053
imp 26581 89
all 26582
imp 26583 89
* 13940 1
= 26585 2397
imp 26586 89
all 26587
imp 26588 89
imp 1577 26589
* 13336 1
= 26591 13962
imp 26592 89
all 26593
imp 26594 89
imp 1577 26595
all 26596
spec 2587 127 5270
spec 26597 1 26598
spec 26590 142 26599
imp 2982 2600
imp 2702 26601
= 1834 476
imp 26603 89
all 26604
imp 26605 89
all 26602
imp 26607 89
imp 26606 26608
= 1834 304
imp 26610 89
all 26611
imp 26612 89
imp 26609 89
imp 26614 89
imp 26613 26615
mp 26614 5270 5270
intro 26617
intro 26618
mp 26616 5270 26619
intro 26620
dne 26621
mp 26607 5270 5270
intro 26623
intro 26624
mp 26609 26622 26625
intro 26626
dne 26627
spec 26602 1 26628
= 12326 20493
imp 26630 89
all 26631
imp 26632 89
imp 26589 1577
imp 2019 26634
imp 26595 1577
imp 2711 26636
all 26637
spec 1796 127 5270
spec 26638 1 26639
spec 26635 476 26640
mp 390 26641 5270
= 1 2429
subst 26643 391 5 5270 15823
mp 26561 5270 5270
intro 26645
intro 26646
mp 26564 5270 26647
intro 26648
dne 26649
subst 26469 5 391 26644 26650
mp 26633 26642 26651
mp 2982 26629 26652
= 12326 3499
imp 26654 89
all 26655
imp 26656 89
spec 26635 350 26640
mp 390 26658 5270
mp 26554 5270 5270
intro 26660
intro 26661
mp 26557 26570 26662
intro 26663
dne 26664
subst 26548 5 391 26644 26665
mp 26657 26659 26666
mp 2600 26653 26667
mp 803 26600 26668
subst 26584 391 5 5270 26669
mp 26530 26580 26670
mp 26526 5270 26671
intro 26672
gen 26673
mp 394 26521 26674
intro 26675
dne 26676
mp 26486 5270 26677
intro 26678
gen 26679
mp 26464 26482 26680
intro 26681
dne 26682
mp 2624 5270 26683
intro 26684
= 1 2620
= 1653 0
spec 49 17 5270
subst 26687 0 5 16154 26688
refl 11595
law 26690
subst 26686 11595 0 26689 26691
spec 102 1 5270
subst 1577 0 11595 26692 26693
mp 2624 5270 26694
intro 26695
mp 1501 26685 26696
intro 26697
dne 26698
intro 26699
intro 26700
intro 26701
gen 26702
gen 26703
gen 26704
gen 26705
gen 26706
mp 2632 26437 26707
intro 26708
* 2492 1
= 26710 161
imp 26711 89
all 26712
imp 26713 89
spec 26712 1 5270
* 2492 5
= 26716 1
* 142 163
= 26718 1391
refl 12324
law 26720
subst 26719 70 5 5270 26721
= 1 26718
= 26718 1
subst 26719 70 1916 15578 26721
subst 26724 25817 25798 25852 26725
subst 26723 12324 25798 26726 26721
* 12317 5
= 26728 1
* 17 1653
* 127 21678
= 26731 1
* 1916 127
* 12320 1
* 5 391
= 26734 26735
spec 85 17 21690
spec 26736 127 26737
* 70 127
* 163 142
= 26740 3404
refl 26739
law 26742
subst 26741 70 1916 15578 26743
= 1 26740
spec 12329 1 12330
spec 12296 127 26746
subst 26745 26739 26730 26747 26743
subst 26732 26739 26733 26744 26748
subst 26732 26733 25798 26738 26749
* 127 2429
= 26751 391
refl 12292
law 26753
subst 26752 391 1653 25837 26754
spec 12347 1 12348
subst 26729 12292 26730 26755 26756
subst 26729 26730 25798 26750 26757
= 26716 64
refl 1788
law 26760
subst 26759 784 2620 12353 26761
subst 26717 12291 25798 26758 26762
subst 26717 25798 12324 26727 26763
subst 26717 12324 163 26722 26764
mp 1789 26715 26765
intro 26766
mp 26714 5270 26767
intro 26768
gen 26769
mp 1576 5270 26770
intro 26771
dne 26772
intro 26773
gen 26774
gen 26775
gen 26776
mp 2588 26709 26777
intro 26778
= 25 17
imp 26780 89
all 26781
imp 26782 89
imp 803 2349
all 26784
imp 26785 89
imp 255 26786
imp 26787 89
imp 26788 89
imp 920 26789
imp 26790 89
imp 26791 89
all 26792
imp 26793 89
imp 14082 26794
= 25 142
imp 26796 89
all 26797
imp 26798 89
imp 26799 2578
all 26800
spec 2581 5 5270
spec 26801 5 26802
spec 26795 1 26803
spec 107 5 5270
mp 26783 26804 26805
gen 26806
gen 26807
mp 2584 26779 26808
intro 26809
= 25 348
imp 26811 89
all 26812
imp 26813 89
imp 26814 2578
all 26815
all 26816
imp 2581 26817
all 26818
imp 15876 2578
all 26820
all 26821
ind 2581
imp 273 2339
all 26824
imp 26825 89
imp 92 26826
imp 26827 89
imp 26828 89
imp 255 26829
imp 26830 89
spec 2576 1 5270
= 70 17
imp 26833 89
all 26834
imp 26835 89
imp 273 273
imp 255 26837
all 26838
imp 26839 89
imp 26836 26840
imp 26841 89
imp 26842 89
imp 1577 26843
imp 26844 89
spec 1424 5 5270
mp 15876 26846 5270
subst 274 5 0 26847 11346
spec 2347 1 5270
subst 26845 0 5 26848 26849
mp 26831 26832 26850
intro 26851
intro 26852
gen 26853
gen 26854
mp 26822 26823 26855
imp 1347 258
= 1534 17
imp 26858 89
all 26859
imp 26860 89
imp 26861 89
imp 846 26862
imp 26863 89
imp 916 26864
imp 26865 89
imp 26857 26866
imp 26867 89
imp 26868 89
all 26869
spec 1567 1 5270
spec 1566 5 26871
imp 2569 89
all 26873
imp 26874 89
imp 2481 89
all 26876
= 25 350
imp 26878 89
all 26879
imp 26880 89
imp 26881 2578
imp 5944 2578
all 26883
spec 26884 1 5270
spec 26882 17 26885
= 7 540
imp 26887 89
all 26888
imp 26889 89
spec 708 1 5270
spec 707 127 26891
= 128 540
imp 26893 89
all 26894
imp 26895 89
spec 23254 348 23259
mp 26865 5270 5270
intro 26898
intro 26899
mp 26867 5270 26900
intro 26901
dne 26902
imp 12389 89
= 2 127
imp 26905 89
all 26906
imp 26907 89
spec 12384 17 12385
spec 112 17 5270
mp 26908 26909 26910
subst 206 0 17 5270 12709
mp 1347 5270 26912
intro 26913
mp 26904 26911 26914
mp 916 26903 26915
mp 26863 26916 14481
intro 26917
dne 26918
mp 846 26897 26919
mp 26896 26920 5270
mp 26890 26892 26921
mp 799 26886 26922
imp 2600 2465
all 26924
imp 26925 89
imp 920 26926
imp 26927 89
imp 26928 89
imp 803 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
spec 26932 1 5270
imp 1976 13176
+ 1834 127
= 26937 142
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
imp 2491 26942
imp 26943 89
imp 9203 26944
imp 26945 89
imp 26936 26946
imp 26947 89
imp 2600 255
imp 920 26949
all 26950
imp 26951 89
imp 803 26952
imp 26953 89
imp 26954 89
imp 273 26955
imp 26956 89
imp 26957 26931
imp 26948 26958
= 5 142
imp 2710 26960
+ 2020 17
= 26962 350
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 1097 26967
imp 26968 89
imp 9667 26969
imp 26970 89
imp 26961 26971
imp 26972 89
imp 2982 255
imp 273 26974
all 26975
imp 26976 89
imp 2600 26977
imp 26978 89
imp 26979 89
imp 255 26980
imp 26981 89
imp 2982 26949
all 26983
imp 26984 89
imp 803 26985
imp 26986 89
imp 26987 89
imp 2600 26988
imp 26989 89
imp 26982 26990
imp 26973 26991
all 26992
imp 6906 2544
= 16926 127
imp 26995 89
all 26996
imp 26997 89
imp 26998 89
imp 308 26999
imp 27000 89
imp 13363 27001
imp 27002 89
imp 26994 27003
imp 27004 89
imp 2702 255
imp 273 27006
all 27007
imp 27008 89
imp 2982 27009
imp 27010 89
imp 27011 89
imp 255 27012
imp 27013 89
imp 2702 2358
all 27015
imp 27016 89
imp 273 27017
imp 27018 89
imp 27019 89
imp 2982 27020
imp 27021 89
imp 27014 27022
imp 27005 27023
all 27024
all 27025
spec 2574 127 5270
spec 27026 17 27027
spec 26993 5 27028
spec 26959 1 27029
mp 2561 27030 5270
mp 2481 27031 5270
mp 2569 26935 27032
intro 27033
mp 26934 5270 27034
intro 27035
gen 27036
mp 26877 26923 27037
intro 27038
dne 27039
mp 26875 5270 27040
intro 27041
gen 27042
mp 26870 26872 27043
intro 27044
dne 27045
mp 2578 5270 27046
intro 27047
subst 26845 0 5 16154 26849
mp 26831 26832 27049
intro 27050
mp 2578 5270 27051
intro 27052
mp 1501 27048 27053
intro 27054
dne 27055
intro 27056
gen 27057
gen 27058
intro 27059
gen 27060
mp 26819 26856 27061
mp 2582 26810 27062
intro 27063
imp 803 26949
all 27065
imp 27066 89
imp 803 27067
imp 27068 89
imp 27069 89
imp 920 27070
imp 27071 89
imp 27072 26931
imp 2600 2349
all 27074
imp 27075 89
imp 255 27076
imp 27077 89
imp 27078 89
imp 803 27079
imp 27080 89
imp 273 26949
all 27082
imp 27083 89
imp 803 27084
imp 27085 89
imp 27086 89
imp 255 27087
imp 27088 89
imp 27081 27089
all 27090
spec 2369 17 5270
spec 27091 127 27092
spec 27073 1 27093
+ 142 1834
= 2407 27095
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
all 27100
imp 27101 89
+ 142 13962
+ 350 2020
= 27103 27104
imp 27105 89
all 27106
imp 27107 89
imp 27108 89
all 27109
imp 27110 89
imp 26957 27072
imp 27111 27112
+ 350 13380
+ 127 2757
= 27114 27115
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
all 27120
imp 27121 89
imp 803 26974
all 27123
imp 27124 89
imp 2600 27125
imp 27126 89
imp 27127 89
imp 920 27128
imp 27129 89
imp 27130 26982
imp 27122 27131
all 27132
+ 142 13417
+ 127 5131
= 27134 27135
imp 27136 89
all 27137
imp 27138 89
imp 27139 89
all 27140
imp 27141 89
imp 920 27006
all 27143
imp 27144 89
imp 2982 27145
imp 27146 89
imp 27147 89
imp 273 27148
imp 27149 89
imp 27150 27014
imp 27142 27151
all 27152
all 27153
spec 2486 127 5270
spec 27154 5 27155
spec 27133 17 27156
spec 27113 1 27157
imp 1976 1471
= 14663 142
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 2501 27164
imp 27165 89
imp 9203 27166
imp 27167 89
imp 27159 27168
imp 27169 89
+ 17 13962
= 27171 27104
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
all 27176
imp 27177 89
imp 27170 27178
+ 476 391
= 2385 27180
imp 27181 89
all 27182
imp 27183 89
imp 27184 89
all 27185
imp 27186 89
imp 14618 27187
all 27188
spec 2542 17 5270
spec 27189 127 27190
spec 27179 5 27191
mp 2561 27192 5270
mp 27102 27158 27193
mp 2481 27194 5270
mp 2473 27094 27195
intro 27196
intro 27197
gen 27198
gen 27199
gen 27200
gen 27201
mp 2575 27064 27202
intro 27203
imp 1443 4032
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
imp 916 27209
imp 27210 89
imp 3837 27211
imp 27212 89
imp 27213 89
all 27214
spec 13124 5 13125
+ 350 1391
= 2430 27217
imp 27218 89
all 27219
imp 27220 89
imp 27221 89
all 27222
imp 27223 89
spec 27222 1 5270
+ 5 70
+ 127 17296
= 27226 27227
spec 2534 0 5270
= 2385 1
+ 163 17
= 27231 1
* 127 0
+ 142 27233
= 1 27234
= 27234 1
add0 127
law 27237
= 27234 143
refl 27227
law 27240
subst 27239 17296 0 17298 27241
subst 27236 20148 127 27238 27242
subst 27235 27227 127 27243 27241
= 5 127
imp 1347 27245
+ 391 17
= 27247 142
imp 27248 89
all 27249
imp 27250 89
imp 27251 89
imp 1152 27252
imp 27253 89
imp 916 27254
imp 27255 89
imp 27246 27256
imp 27257 89
= 162 350
imp 27259 89
imp 2501 27260
imp 27261 89
imp 27262 89
all 27263
imp 27264 89
imp 795 27265
imp 27266 89
imp 288 27267
imp 27268 89
imp 14648 4031
imp 27269 27270
spec 14677 1 14706
spec 27271 5 27272
mp 27213 27273 5270
mp 27258 27274 5270
subst 27232 127 27227 27244 27275
+ 1916 5
= 1 27231
= 27231 42
refl 1552
law 27280
subst 27279 70 1916 15578 27281
subst 27278 1552 27277 27282 27281
+ 5 1916
spec 14437 1916 14438
= 2385 25
refl 27226
law 27287
subst 27286 70 1916 15578 27288
subst 27230 27284 27277 27285 27289
subst 27230 27277 1552 27283 27290
subst 27230 1552 27227 27276 27291
mp 27228 27229 27292
intro 27293
mp 2536 27225 27294
intro 27295
mp 27224 5270 27296
intro 27297
gen 27298
mp 27215 27216 27299
intro 27300
dne 27301
intro 27302
gen 27303
gen 27304
gen 27305
mp 2543 27204 27306
intro 27307
imp 14648 1448
imp 14635 27309
imp 795 27310
imp 14674 2506
imp 14661 27312
imp 9203 27313
all 27314
imp 14700 14137
imp 14688 27316
imp 916 27317
all 27318
all 27319
spec 2524 127 5270
spec 27320 17 27321
spec 27315 5 27322
spec 27311 1 27323
mp 916 27324 26915
mp 1455 27325 5270
mp 1545 27326 5270
mp 1429 27327 14473
intro 27328
dne 27329
mp 1427 5270 27330
intro 27331
mp 1533 5270 5270
intro 27333
intro 27334
mp 1544 5270 27335
intro 27336
dne 27337
mp 1347 27338 5270
spec 3 1 5270
= 784 1
spec 49 5 5270
= 784 1916
subst 27343 17 0 5270 23294
subst 27341 16192 0 27342 27344
subst 14311 69 0 27345 14313
subst 14297 2 1 27340 27346
subst 14297 1 127 27339 27347
mp 1427 5270 27348
intro 27349
mp 1390 27332 27350
intro 27351
dne 27352
intro 27353
intro 27354
gen 27355
gen 27356
gen 27357
gen 27358
mp 2531 27308 27359
intro 27360
mp 1452 5270 5270
intro 27362
intro 27363
mp 1454 5270 27364
intro 27365
dne 27366
mp 916 27367 5270
= 868 142
imp 27369 89
imp 2549 27370
imp 27371 89
= 2550 350
imp 27373 89
all 27374
imp 27375 89
imp 27376 89
imp 2549 27377
imp 27378 89
imp 2491 27374
imp 27380 89
= 18818 476
imp 27382 89
imp 13096 27383
imp 27384 89
imp 2544 89
imp 12399 27386
= 23274 350
imp 27388 89
imp 934 27389
imp 27390 89
= 349 476
imp 27392 89
all 27393
imp 27394 89
+ 2813 17
= 27396 476
imp 27397 89
imp 27395 27398
imp 27399 89
= 13097 476
imp 27401 89
imp 13096 27402
imp 27403 89
imp 23515 2508
imp 27405 89
imp 27404 27406
imp 27400 27407
= 541 304
imp 27409 89
all 27410
imp 27411 89
+ 2854 127
= 27413 304
imp 27414 89
imp 27412 27415
imp 27416 89
= 13963 304
imp 27418 89
imp 13335 27419
imp 27420 89
imp 12399 89
imp 12967 27422
imp 27423 89
imp 27421 27424
imp 27417 27425
all 27426
= 19985 324
imp 27428 89
imp 19037 27429
imp 27430 89
= 13381 324
imp 27432 89
imp 13379 27433
imp 27434 89
= 476 5
imp 27436 2508
imp 27437 89
imp 27435 27438
imp 27431 27439
all 27440
all 27441
= 349 503
imp 27443 89
all 27444
imp 27445 89
* 324 127
+ 27447 17
= 27448 503
imp 27449 89
imp 27446 27450
imp 27451 89
= 13418 503
imp 27453 89
imp 13416 27454
imp 27455 89
imp 27456 2510
imp 27452 27457
all 27458
all 27459
all 27460
= 2493 532
imp 27462 89
imp 2491 27463
imp 27464 89
= 2502 532
imp 27466 89
imp 2501 27467
imp 27468 89
imp 27469 2510
imp 27465 27470
all 27471
all 27472
all 27473
all 27474
spec 2517 350 5270
spec 27475 142 27476
spec 27461 127 27477
spec 27442 5 27478
spec 27427 1 27479
spec 27408 17 27480
mp 27391 27481 5270
mp 27381 27482 5270
mp 2544 5270 5270
intro 27484
intro 27485
mp 27387 27483 27486
intro 27487
dne 27488
subst 27385 5 17 27489 5270
intro 27490
mp 2491 5270 5270
mp 27373 27492 5270
intro 27493
mp 27381 27491 27494
mp 2497 5270 27495
intro 27496
gen 27497
mp 27375 5270 27498
intro 27499
dne 27500
intro 27501
mp 27376 5270 5270
intro 27503
intro 27504
mp 27378 5270 27505
intro 27506
dne 27507
mp 27376 27502 27508
intro 27509
mp 2549 5270 5270
intro 27511
intro 27512
mp 27378 5270 27513
intro 27514
dne 27515
mp 2549 27510 27516
intro 27517
imp 287 26960
imp 795 27379
imp 27520 89
imp 27519 27521
mp 27520 5270 5270
intro 27523
intro 27524
mp 27522 5270 27525
intro 27526
dne 27527
mp 795 27528 5270
mp 27379 27518 27529
intro 27530
mp 1445 5270 5270
intro 27532
intro 27533
mp 1447 5270 27534
intro 27535
dne 27536
mp 1445 27531 27537
intro 27538
mp 1443 5270 5270
intro 27540
intro 27541
mp 1447 5270 27542
intro 27543
dne 27544
mp 1443 27539 27545
intro 27546
mp 1448 27547 5270
mp 27372 5270 27548
intro 27549
gen 27550
mp 1450 27368 27551
intro 27552
dne 27553
intro 27554
intro 27555
intro 27556
gen 27557
gen 27558
gen 27559
gen 27560
mp 2525 27361 27561
intro 27562
imp 13921 686
imp 24294 27564
spec 13482 183 13483
spec 27565 142 27566
spec 13490 17 13491
mp 26908 27568 26910
mp 24290 27567 27569
intro 27492
intro 27571
mp 2496 5270 27572
intro 27573
dne 27574
mp 2491 27570 27575
mp 9203 18716 27576
= 142 17
imp 2076 89
imp 27578 27579
imp 27580 89
= 541 6
imp 27582 89
all 27583
imp 27584 89
* 208 142
+ 27586 127
= 27587 476
imp 27588 89
imp 27585 27589
imp 27590 89
* 208 17
+ 27592 5
= 27593 476
imp 27594 89
imp 188 27595
imp 27596 89
= 128 350
imp 27598 89
all 27599
imp 27600 89
= 1895 127
imp 27602 89
all 27603
imp 27604 89
imp 6375 89
all 27606
imp 27607 89
imp 27608 12915
imp 5009 27609
spec 229 142 5270
spec 27610 17 27611
= 349 183
imp 27613 89
all 27614
imp 27615 89
* 6 127
+ 27617 17
= 27618 304
+ 58 142
= 27620 304
imp 27621 799
imp 27619 27622
imp 27616 27623
= 541 348
imp 27625 89
all 27626
imp 27627 89
+ 483 127
= 27629 324
+ 2215 350
= 27631 324
imp 27632 219
imp 27630 27633
imp 27628 27634
all 27635
= 502 540
imp 27637 89
all 27638
imp 27639 89
+ 10684 142
= 27641 503
= 1002 503
imp 27643 219
imp 27642 27644
imp 27640 27645
all 27646
all 27647
= 984 532
= 987 532
imp 27650 219
imp 27649 27651
imp 982 27652
all 27653
all 27654
all 27655
= 984 478
= 987 478
imp 27658 219
imp 27657 27659
imp 982 27660
all 27661
all 27662
all 27663
all 27664
spec 996 476 5270
spec 27665 1 27666
spec 27656 5 27667
spec 27648 127 27668
spec 27636 17 27669
spec 27624 142 27670
mp 188 27671 5270
mp 27594 27672 5270
mp 27588 27673 5270
mp 27605 27612 27674
= 502 183
imp 27676 89
all 27677
imp 27678 89
* 6 350
+ 27680 142
= 27681 304
+ 58 17
= 27683 304
imp 27684 27608
imp 27682 27685
imp 27679 27686
= 5935 348
imp 27688 89
all 27689
imp 27690 89
+ 483 350
= 27692 324
+ 2215 127
= 27694 324
imp 27695 219
imp 27693 27696
imp 27691 27697
all 27698
= 4084 540
imp 27700 89
all 27701
imp 27702 89
+ 10684 476
= 27704 503
imp 27705 27644
imp 27703 27706
all 27707
all 27708
spec 27656 127 27667
spec 27709 5 27710
spec 27699 142 27711
spec 27687 17 27712
mp 27585 27713 5270
mp 27588 27714 5270
mp 27594 27715 5270
mp 27601 27675 27716
mp 27578 5270 27717
+ 27586 5
= 27587 27719
= 12961 42
imp 27721 27578
spec 12969 5 12970
spec 27722 27586 27723
= 27681 1
= 27618 27683
subst 3044 142 17 27717 9246
refl 27593
law 27728
subst 27726 17 142 27727 27729
= 1 27618
subst 27731 27593 476 5270 27729
subst 12812 27593 27719 27730 27732
subst 27725 476 27719 27733 5270
mp 27720 27724 27734
mp 2076 27718 27735
intro 27736
intro 27737
mp 27594 5270 5270
intro 27739
intro 27740
mp 27596 5270 27741
intro 27742
dne 27743
mp 27594 27738 27744
intro 27745
mp 188 5270 5270
intro 27747
intro 27748
mp 27596 5270 27749
intro 27750
dne 27751
mp 188 27746 27752
intro 27753
+ 1653 17
= 27755 304
imp 27756 89
imp 13893 27757
imp 27758 89
subst 27759 350 208 5270 5270
mp 27597 27754 27760
intro 27761
mp 27588 5270 5270
intro 27763
intro 27764
mp 27590 5270 27765
intro 27766
dne 27767
mp 27588 27762 27768
intro 27769
mp 27585 5270 5270
intro 27771
intro 27772
mp 27590 5270 27773
intro 27774
dne 27775
mp 27585 27770 27776
intro 27777
+ 12826 142
= 27779 304
imp 27780 89
imp 5934 27781
imp 27782 89
subst 27783 350 208 5270 5270
mp 27591 27778 27784
mp 27581 5270 27785
intro 27786
gen 27787
mp 18715 27577 27788
intro 27789
dne 27790
intro 27791
intro 27792
gen 27793
gen 27794
gen 27795
gen 27796
gen 27797
gen 27798
mp 2518 27563 27799
intro 27800
+ 127 69
+ 0 70
= 27802 27803
imp 27804 89
all 27805
imp 27806 89
imp 27807 89
all 27808
imp 27809 89
spec 2395 1 5270
spec 2394 5 27811
+ 142 69
= 27813 27803
imp 27814 89
all 27815
imp 27816 89
imp 27817 89
all 27818
imp 27819 89
+ 142 70
= 27802 27821
imp 27822 89
all 27823
imp 27824 89
imp 27825 89
all 27826
imp 27827 89
+ 142 163
+ 350 391
= 27829 27830
imp 27831 89
all 27832
imp 27833 89
imp 27834 89
all 27835
imp 27836 89
+ 350 163
+ 17 391
= 27838 27839
imp 27840 89
all 27841
imp 27842 89
imp 27843 89
all 27844
imp 27845 89
= 27829 27839
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
all 27851
imp 27852 89
imp 27846 27853
imp 27837 27854
+ 350 2429
= 27856 2440
imp 27857 89
all 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
= 27856 2431
imp 27864 89
all 27865
imp 27866 89
imp 27867 89
all 27868
imp 27869 89
imp 2438 27870
imp 27863 27871
all 27872
spec 2427 1 5270
spec 2426 5 27874
spec 27873 17 27875
spec 27855 0 27876
+ 127 70
= 27813 27878
imp 27879 89
all 27880
imp 27881 89
imp 27882 89
all 27883
imp 27884 89
= 2385 27830
imp 27886 89
all 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 27846 27892
spec 2450 1 5270
spec 2449 17 27894
spec 27893 5 27895
= 70 350
imp 27897 89
all 27898
imp 27899 89
+ 350 13962
+ 17 2020
= 27901 27902
imp 27903 89
all 27904
imp 27905 89
imp 27906 89
all 27907
imp 27908 89
imp 27909 27846
imp 27900 27910
= 391 476
imp 27912 89
all 27913
imp 27914 89
+ 127 13380
+ 17 2757
= 27916 27917
imp 27918 89
all 27919
imp 27920 89
imp 27921 89
all 27922
imp 27923 89
imp 27924 2438
imp 27915 27925
all 27926
spec 2460 1 5270
spec 2459 127 27928
spec 27927 17 27929
spec 27911 5 27930
mp 2470 5270 5270
intro 27932
intro 27933
mp 2472 5270 27934
intro 27935
dne 27936
mp 920 5270 5270
intro 27938
intro 27939
mp 2469 27937 27940
intro 27941
dne 27942
mp 920 27931 27943
mp 2406 27944 5270
mp 27885 27896 27945
mp 27828 27877 27946
spec 2463 1 5270
spec 2462 17 27948
mp 273 5270 5270
intro 27950
intro 27951
mp 2472 5270 27952
intro 27953
dne 27954
mp 273 27949 27955
mp 27820 27947 27956
mp 27810 27812 27957
mp 255 5270 27958
mp 920 5270 27943
imp 2600 273
imp 803 27961
all 27962
imp 27963 89
imp 27900 27964
imp 27965 89
imp 27966 89
imp 26392 27967
mp 27966 5270 5270
intro 27969
intro 27970
mp 27968 5270 27971
intro 27972
dne 27973
mp 27963 5270 5270
intro 27975
intro 27976
mp 27965 27974 27977
intro 27978
dne 27979
spec 27962 1 27980
+ 350 69
= 27982 27803
imp 27983 89
all 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
spec 2394 127 27811
= 27982 27821
imp 27991 89
all 27992
imp 27993 89
imp 27994 89
all 27995
imp 27996 89
+ 476 163
= 27998 27830
imp 27999 89
all 28000
imp 28001 89
imp 28002 89
all 28003
imp 28004 89
= 27998 27839
imp 28006 89
all 28007
imp 28008 89
imp 28009 89
all 28010
imp 28011 89
imp 27846 28012
imp 28005 28013
+ 304 2429
= 28015 2440
imp 28016 89
all 28017
imp 28018 89
imp 28019 89
all 28020
imp 28021 89
= 28015 2431
imp 28023 89
all 28024
imp 28025 89
imp 28026 89
all 28027
imp 28028 89
imp 2438 28029
imp 28022 28030
all 28031
spec 2426 127 27874
spec 28032 17 28033
spec 28014 0 28034
+ 350 70
= 27813 28036
imp 28037 89
all 28038
imp 28039 89
imp 28040 89
all 28041
imp 28042 89
spec 27893 127 27895
= 70 476
imp 28045 89
all 28046
imp 28047 89
= 27114 27917
imp 28049 89
all 28050
imp 28051 89
imp 28052 89
all 28053
imp 28054 89
imp 28055 27846
imp 28048 28056
= 391 304
imp 28058 89
all 28059
imp 28060 89
+ 127 13417
+ 17 5131
= 28062 28063
imp 28064 89
all 28065
imp 28066 89
imp 28067 89
all 28068
imp 28069 89
imp 28070 2438
imp 28061 28071
all 28072
spec 2459 142 27928
spec 28073 17 28074
spec 28057 127 28075
mp 803 28076 5270
+ 142 2020
= 27901 28078
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
all 28083
imp 28084 89
+ 476 13380
= 28086 27917
imp 28087 89
all 28088
imp 28089 89
imp 28090 89
all 28091
imp 28092 89
+ 17 13380
+ 476 2757
= 28094 28095
imp 28096 89
all 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
imp 28093 28102
+ 17 13417
= 28104 27135
imp 28105 89
all 28106
imp 28107 89
imp 28108 89
all 28109
imp 28110 89
imp 28070 28111
all 28112
spec 2450 142 5270
spec 28113 127 28114
spec 28103 17 28115
mp 28085 28116 5270
mp 27111 28077 28117
mp 28043 28044 28118
mp 27997 28035 28119
mp 273 27949 5270
mp 27820 28120 28121
mp 27989 27990 28122
mp 920 27981 28123
mp 803 28124 5270
intro 28125
intro 28126
gen 28127
mp 2475 27960 28128
intro 28129
mp 2478 27959 28130
intro 28131
intro 28132
intro 28133
gen 28134
gen 28135
gen 28136
gen 28137
mp 2487 27801 28138
intro 28139
+ 0 1391
= 2430 28141
imp 28142 89
all 28143
imp 28144 89
imp 28145 89
all 28146
imp 28147 89
+ 17 27233
= 28149 2386
imp 28150 89
all 28151
imp 28152 89
spec 28146 0 5270
+ 5 17296
= 28155 27803
spec 28151 1 5270
= 28149 1
+ 0 163
= 1 28159
= 28159 1
+ 0 1916
spec 3 1916 5270
= 28159 2
refl 27803
law 28165
subst 28164 70 1916 15578 28166
subst 28161 28162 1916 28163 28167
subst 28160 27803 1916 28168 28166
subst 23354 1916 27803 28169 15578
subst 2507 70 27803 28170 23367
= 28149 25
refl 28155
law 28173
subst 28172 17296 0 17298 28174
subst 28158 14443 5 14449 28175
subst 28158 5 27803 28171 28176
mp 28156 28157 28177
intro 28178
mp 28153 28154 28179
intro 28180
mp 28148 5270 28181
intro 28182
gen 28183
mp 1576 5270 28184
intro 28185
dne 28186
intro 28187
gen 28188
gen 28189
mp 2464 28140 28190
intro 28191
+ 127 2020
= 27103 28193
imp 28194 89
all 28195
imp 28196 89
imp 28197 89
all 28198
imp 28199 89
+ 142 2757
= 27114 28201
imp 28202 89
all 28203
imp 28204 89
imp 28205 89
all 28206
imp 28207 89
+ 476 13417
+ 350 5131
= 28209 28210
imp 28211 89
all 28212
imp 28213 89
imp 28214 89
all 28215
imp 28216 89
* 304 784
+ 350 28218
= 28219 28201
imp 28220 89
all 28221
imp 28222 89
spec 28215 69 5270
* 476 69
+ 142 28225
* 476 70
+ 127 28227
= 28226 28228
spec 28221 70 5270
= 28219 1
* 13336 5
+ 142 28232
* 7030 17
+ 350 28234
= 28235 1
+ 350 13336
= 28237 1
= 27103 1
+ 127 26591
* 7030 5
+ 142 28241
= 28242 1
* 1 20008
+ 28244 127
* 304 163
+ 142 28246
= 1 28247
= 28247 1
+ 127 28244
spec 15472 28244 15473
= 28247 143
= 28246 1
* 476 1916
* 304 12320
= 28255 1
* 1 13336
* 5 7030
= 28258 59
spec 23113 17 23114
refl 28257
law 28261
subst 28259 13336 20008 28260 28262
* 21011 17
* 1278 1
* 5 2757
= 28265 28266
spec 85 476 21690
spec 28267 17 28268
* 2020 17
* 13380 127
= 28271 1653
spec 23113 1 23114
refl 28270
law 28274
subst 28272 2020 21011 28273 28275
= 1 28271
* 13380 1
* 304 59
= 28278 28279
* 13417 1
* 324 59
= 28281 28282
all 28283
spec 86 476 5270
spec 28284 1 28285
spec 28280 17 28286
subst 28277 28270 28254 28287 28275
subst 28256 28270 28264 28276 28288
subst 28256 28264 28257 28269 28289
subst 28256 28257 28244 28263 28290
= 28246 2757
refl 28227
law 28293
subst 28292 70 1916 15578 28294
subst 28253 28254 28244 28291 28295
refl 28228
law 28297
subst 28252 28227 28244 28296 28298
subst 28249 28250 28245 28251 28299
subst 28248 28228 28245 28300 28298
= 28242 143
= 28241 1
* 20008 1
* 20021 5
= 28305 1
* 17 21011
* 127 1278
= 28308 1
* 1916 476
spec 26736 476 26737
* 70 476
* 163 304
= 28313 19999
refl 28312
law 28315
subst 28314 70 1916 15578 28316
= 1 28313
spec 12296 476 26746
subst 28318 28312 28307 28319 28316
subst 28309 28312 28310 28317 28320
subst 28309 28310 28244 28311 28321
* 17 2020
* 127 13380
= 28324 391
refl 28323
law 28326
subst 28325 2020 21011 28273 28327
* 20021 1
* 127 2757
= 28329 28330
spec 12329 476 12330
spec 28331 1 28332
subst 28306 28323 28307 28328 28333
subst 28306 28307 28244 28322 28334
= 28241 64
refl 26591
law 28337
subst 28336 13336 20008 28260 28338
subst 28303 28304 28244 28335 28339
refl 28240
law 28341
subst 28302 26591 28244 28340 28342
subst 28243 28250 28245 28251 28343
subst 28243 28245 28228 28301 28344
+ 142 64
= 27103 28346
= 1 7030
refl 13336
law 28349
subst 28348 13336 350 5270 28350
refl 2399
law 28352
subst 28347 350 13336 28351 28353
subst 28239 28240 28228 28345 28354
subst 28238 2399 28228 28355 5270
+ 350 1916
= 28235 28357
refl 28233
law 28359
subst 28358 13336 350 5270 28360
subst 28236 2398 28228 28356 28361
* 5 20008
+ 28363 142
= 1 28235
+ 142 28363
spec 15629 28363 15630
= 28235 1895
= 28234 1
* 20008 5
* 20021 17
= 28371 1
* 17 1583
* 17 304
* 127 28374
= 28375 1
* 11595 476
spec 12293 476 12299
* 69 476
* 784 304
= 28380 19999
refl 28379
law 28382
subst 28381 69 11595 12307 28383
= 1 28380
spec 12325 476 12331
subst 28385 28379 28373 28386 28383
subst 28376 28379 28377 28384 28387
subst 28376 28377 28363 28378 28388
* 17 13962
* 304 17
* 127 28391
= 28392 391
spec 23113 5 23114
refl 28390
law 28395
subst 28393 13962 1583 28394 28396
spec 28331 5 28332
subst 28372 28390 28373 28397 28398
subst 28372 28373 28363 28389 28399
= 28234 1916
refl 28232
law 28402
subst 28401 13336 20008 28260 28403
subst 28369 28370 28363 28400 28404
subst 28368 28232 28363 28405 28360
subst 28236 28366 28364 28367 28406
subst 28365 28233 28364 28407 28360
= 28219 1895
= 28218 1
* 476 11595
* 304 2620
= 28412 1
* 5 13336
* 17 7030
= 28415 70
refl 28414
law 28417
subst 28416 13336 20008 28260 28418
* 1583 17
* 28374 1
* 17 2757
= 28421 28422
spec 12297 476 12298
spec 28423 17 28424
* 13962 17
* 28391 127
= 28427 1653
refl 28426
law 28429
subst 28428 13962 1583 28394 28430
= 1 28427
* 28391 1
* 304 70
= 28433 28434
spec 28284 5 28285
spec 28435 17 28436
subst 28432 28426 28411 28437 28430
subst 28413 28426 28420 28431 28438
subst 28413 28420 28414 28425 28439
subst 28413 28414 28363 28419 28440
= 28218 2757
refl 28225
law 28443
subst 28442 69 11595 12307 28444
subst 28410 28411 28363 28441 28445
refl 28226
law 28447
subst 28409 28225 28363 28446 28448
subst 28231 28366 28364 28367 28449
subst 28231 28364 28233 28408 28450
subst 28231 28233 28228 28362 28451
mp 28229 28230 28452
intro 28453
mp 28223 28224 28454
intro 28455
mp 28217 5270 28456
intro 28457
gen 28458
mp 2402 5270 28459
intro 28460
dne 28461
mp 28208 5270 28462
intro 28463
gen 28464
mp 2405 5270 28465
intro 28466
dne 28467
mp 28200 5270 28468
intro 28469
gen 28470
mp 2454 5270 28471
intro 28472
dne 28473
intro 28474
intro 28475
gen 28476
gen 28477
gen 28478
gen 28479
mp 2461 28192 28480
intro 28481
spec 27109 1 5270
= 2431 2430
spec 27097 5 5270
+ 142 13940
= 1 28486
refl 2430
law 28488
subst 28487 2430 2431 5270 28489
mp 28484 28485 28490
intro 28491
mp 27099 28483 28492
intro 28493
mp 27111 5270 28494
intro 28495
gen 28496
mp 2434 5270 28497
intro 28498
dne 28499
mp 27102 5270 28500
intro 28501
gen 28502
mp 2437 5270 28503
intro 28504
dne 28505
intro 28506
gen 28507
gen 28508
gen 28509
mp 2451 28482 28510
intro 28511
= 27901 28193
imp 28513 89
all 28514
imp 28515 89
imp 28516 89
all 28517
imp 28518 89
= 28086 28201
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
all 28524
imp 28525 89
+ 304 13417
= 28527 28210
imp 28528 89
all 28529
imp 28530 89
imp 28531 89
all 28532
imp 28533 89
+ 324 13451
+ 476 5234
= 28535 28536
imp 28537 89
all 28538
imp 28539 89
imp 28540 89
all 28541
imp 28542 89
* 324 148
+ 304 28544
= 28545 28210
imp 28546 89
all 28547
imp 28548 89
spec 28541 150 5270
* 304 150
+ 476 28551
* 304 25
+ 142 28553
= 28552 28554
spec 28547 25 5270
= 28545 1
+ 476 7030
+ 28558 13380
+ 304 9565
+ 28560 13401
= 28561 1
+ 350 28391
+ 28563 13380
+ 476 27447
+ 28565 13401
= 28566 1
+ 27114 28391
+ 476 13401
+ 28569 27447
= 28570 1
+ 28201 28391
+ 350 13417
+ 28573 27447
= 28574 1
+ 28374 142
+ 19999 28576
* 324 150
+ 350 28578
= 1 28579
= 28579 1
+ 19999 28374
+ 142 28582
* 127 324
+ 325 28584
+ 350 28585
= 28586 1
+ 142 28374
+ 19999 28588
+ 350 28584
+ 325 28590
+ 325 1
= 28591 28592
spec 15629 28374 15630
refl 28589
law 28595
subst 28593 28588 28576 28594 28596
+ 350 28592
+ 325 1895
= 28598 28599
spec 19486 19999 19487
spec 28600 28374 28601
subst 28587 28589 28577 28597 28602
= 28579 1895
= 28578 1
* 304 42
* 324 8078
= 28607 1
+ 2757 28391
+ 13417 27447
= 28610 1
+ 19999 28391
+ 325 27447
= 28613 28592
= 5131 21156
spec 66 304 5270
spec 28615 17 28616
refl 28612
law 28618
subst 28614 28391 28374 28617 28619
+ 1 27447
= 28610 28621
spec 28615 1 28616
refl 28609
law 28624
subst 28622 2757 19999 28623 28625
subst 28611 28612 28582 28620 28626
* 324 8
+ 13417 5131
= 28628 28629
* 503 8
+ 13451 5234
= 28631 28632
all 28633
spec 74 304 5270
spec 28634 1 28635
spec 28630 17 28636
subst 28608 28609 28582 28627 28637
= 28578 5131
spec 8116 1 8117
refl 28553
law 28641
subst 28639 25 42 28640 28642
subst 28605 28606 28582 28638 28643
refl 28554
law 28645
subst 28604 28553 28582 28644 28646
subst 28581 28583 28577 28603 28647
subst 28580 28554 28577 28648 28646
+ 19999 142
+ 28650 28374
+ 325 350
+ 28652 28584
= 28653 1
+ 28652 1
= 28655 28599
* 17 503
+ 28657 5
+ 28658 1
+ 28657 8
= 28659 28660
all 28661
spec 23 19999 5270
spec 28662 142 28663
spec 28656 28374 28664
subst 28654 28589 28577 28597 28665
+ 28650 28391
+ 28652 27447
= 28668 28655
refl 28667
law 28670
subst 28669 28391 28374 28617 28671
= 28574 28621
= 28573 1
+ 142 19999
spec 15629 19999 15630
= 28573 1895
refl 28201
law 28678
subst 28677 2757 19999 28623 28679
subst 28674 28675 28650 28676 28680
refl 28572
law 28682
subst 28673 28201 28650 28681 28683
subst 28575 28667 28651 28672 28684
subst 28575 28651 28577 28666 28685
subst 28575 28577 28554 28649 28686
= 28570 28621
refl 28568
law 28689
subst 28688 27114 28201 5270 28690
subst 28571 28572 28554 28687 28691
+ 28374 350
+ 1278 28693
= 1 28570
+ 1278 350
+ 28696 28374
* 17 324
+ 28698 476
+ 28699 28584
= 28700 1
+ 350 28374
+ 1278 28702
+ 476 28584
+ 28698 28704
+ 28698 1
= 28705 28706
spec 12278 28374 12279
refl 28703
law 28709
subst 28707 28702 28693 28708 28710
+ 28699 1
+ 28698 1970
= 28712 28713
* 127 503
+ 28715 5
+ 28716 1
+ 28715 8
= 28717 28718
all 28719
spec 23 1278 5270
spec 28720 350 28721
spec 28714 28374 28722
subst 28701 28703 28694 28711 28723
+ 28696 28391
+ 28699 27447
= 28726 28712
refl 28725
law 28728
subst 28727 28391 28374 28617 28729
= 28569 1
+ 350 1278
spec 12278 1278 12279
= 28569 1970
spec 28615 5 28616
refl 27114
law 28736
subst 28734 13380 1278 28735 28737
subst 28731 28732 28696 28733 28738
subst 28688 27114 28696 28739 28690
subst 28571 28725 28697 28730 28740
subst 28571 28697 28694 28724 28741
subst 28695 28568 28694 28742 28690
+ 28693 1278
+ 28584 476
+ 28745 28698
= 28746 1
+ 28374 28696
+ 28584 28706
+ 28584 1
+ 28698 28750
= 28749 28751
* 142 503
+ 28753 8
+ 28753 1
+ 5 28755
= 28754 28756
all 28757
spec 34 28374 5270
spec 28758 1278 28759
spec 28752 350 28760
+ 28374 28732
+ 476 28698
+ 28584 28763
= 28764 28750
refl 28762
law 28766
subst 28765 28732 28696 28733 28767
+ 28745 1
+ 28584 1970
= 28769 28770
+ 28753 5
+ 28772 1
= 28773 28754
all 28774
spec 23 28374 5270
spec 28775 350 28776
spec 28771 1278 28777
subst 28747 28762 28748 28768 28778
subst 28747 28748 28694 28761 28779
+ 28693 13380
+ 28745 13401
= 28782 28769
refl 28781
law 28784
subst 28783 13380 1278 28735 28785
+ 1 13401
= 28566 28787
= 28565 1
= 28565 1970
refl 28563
law 28791
subst 28790 28391 28374 28617 28792
subst 28789 28702 28693 28708 28793
refl 28564
law 28795
subst 28788 28563 28693 28794 28796
subst 28567 28781 28744 28786 28797
subst 28567 28744 28694 28780 28798
subst 28567 28694 28568 28743 28799
subst 28567 28568 28554 28692 28800
= 28561 28787
refl 28559
law 28803
subst 28802 28558 28563 5270 28804
subst 28562 28564 28554 28801 28805
+ 20021 476
+ 1278 28807
= 1 28561
+ 28807 1278
+ 20186 304
+ 28811 28698
= 28812 1
+ 1278 476
+ 20021 28814
+ 20186 28706
+ 28698 20188
= 28816 28817
* 350 503
+ 28819 8
+ 28819 1
+ 5 28821
= 28820 28822
all 28823
spec 34 20021 5270
spec 28824 1278 28825
spec 28818 476 28826
+ 476 1278
+ 20021 28828
+ 304 28698
+ 20186 28830
= 28831 20188
spec 20036 1278 20037
refl 28829
law 28834
subst 28832 28828 28814 28833 28835
+ 28811 1
+ 20186 2712
= 28837 28838
+ 28819 5
+ 28840 1
= 28841 28820
all 28842
spec 23 20021 5270
spec 28843 476 28844
spec 28839 1278 28845
subst 28813 28829 28815 28836 28846
subst 28813 28815 28808 28827 28847
+ 28807 13380
+ 28811 13401
= 28850 28837
refl 28849
law 28852
subst 28851 13380 1278 28735 28853
= 28560 1
+ 476 20021
spec 20036 20021 20037
= 28560 2712
spec 28615 127 28616
refl 28558
law 28860
subst 28858 7030 20021 28859 28861
subst 28855 28856 28807 28857 28862
subst 28802 28558 28807 28863 28804
subst 28562 28849 28810 28854 28864
subst 28562 28810 28808 28848 28865
subst 28809 28559 28808 28866 28804
+ 1278 20021
+ 476 28868
+ 28698 20186
+ 304 28870
= 28871 1
+ 1278 28856
+ 304 20186
+ 28698 28874
= 28875 28706
refl 28873
law 28877
subst 28876 28856 28807 28857 28878
+ 304 28706
+ 28698 2712
= 28880 28881
spec 20048 1278 20049
spec 28882 20021 28883
subst 28872 28873 28808 28879 28884
= 28545 2712
= 28544 1
* 304 8078
* 324 15453
= 28889 1
+ 13380 7030
+ 13401 9565
= 28892 1
+ 1278 7030
+ 28698 9565
= 28895 28706
refl 28894
law 28897
subst 28896 7030 20021 28859 28898
+ 1 9565
= 28892 28900
refl 28891
law 28902
subst 28901 13380 1278 28735 28903
subst 28893 28894 28868 28899 28904
* 324 25
+ 13401 5131
= 28906 28907
spec 28634 5 28635
spec 28908 127 28909
subst 28890 28891 28868 28905 28910
= 28544 5131
refl 28551
law 28913
subst 28912 150 8078 15504 28914
subst 28887 28888 28868 28911 28915
refl 28552
law 28917
subst 28886 28551 28868 28916 28918
subst 28557 28869 28808 28885 28919
subst 28557 28808 28559 28867 28920
subst 28557 28559 28554 28806 28921
mp 28555 28556 28922
intro 28923
mp 28549 28550 28924
intro 28925
mp 28543 5270 28926
intro 28927
gen 28928
mp 28204 5270 28929
intro 28930
dne 28931
mp 28534 5270 28932
intro 28933
gen 28934
mp 28207 5270 28935
intro 28936
dne 28937
mp 28526 5270 28938
intro 28939
gen 28940
mp 2402 5270 28941
intro 28942
dne 28943
mp 28519 5270 28944
intro 28945
gen 28946
mp 2405 5270 28947
intro 28948
dne 28949
intro 28950
intro 28951
gen 28952
gen 28953
gen 28954
gen 28955
mp 2428 28512 28956
intro 28957
+ 127 161
= 1391 28959
imp 28960 89
all 28961
imp 28962 89
= 1391 161
imp 28964 89
all 28965
imp 28966 89
= 1834 5713
imp 28968 89
all 28969
imp 28970 89
= 1834 142
imp 28972 89
all 28973
imp 28974 89
imp 28971 28975
imp 1838 28976
= 2020 18
imp 28978 89
all 28979
imp 28980 89
imp 28981 14961
imp 2063 28982
all 28983
spec 2383 127 5270
spec 28984 17 28985
spec 28977 163 28986
= 163 163
spec 28965 5 5270
refl 163
law 28990
mp 28988 28989 28991
intro 28992
mp 28967 28987 28993
= 391 2385
spec 28961 1 5270
= 1 28959
refl 2385
law 28998
subst 28997 2385 2386 5270 28999
+ 0 2429
= 1 29001
= 29001 1
+ 0 1653
spec 3 1653 5270
= 29001 2
refl 2386
law 29007
subst 29006 391 1653 25837 29008
subst 29003 29004 1653 29005 29009
subst 29002 2386 1653 29010 29008
subst 15819 1653 2386 29011 25837
subst 15819 2386 2385 29000 29012
mp 28995 28996 29013
intro 29014
mp 28963 28994 29015
mp 2455 5270 29016
intro 29017
gen 29018
mp 2389 5270 29019
intro 29020
dne 29021
mp 698 5270 29022
intro 29023
gen 29024
mp 2392 5270 29025
intro 29026
dne 29027
intro 29028
gen 29029
gen 29030
mp 2396 28958 29031
intro 29032
= 391 8088
imp 29034 89
all 29035
imp 29036 89
= 1391 18
imp 29038 89
all 29039
imp 29040 89
imp 29041 1395
imp 14794 29042
spec 23287 1 23288
spec 29043 5 29044
mp 395 29045 5270
subst 1395 8 13 18163 5270
mp 29037 29046 29047
intro 29048
intro 29049
gen 29050
gen 29051
gen 29052
mp 2384 29033 29053
intro 29054
= 1391 2810
imp 29056 89
all 29057
= 1834 127
imp 29059 89
all 29060
imp 29061 89
+ 18885 1
= 29063 142
imp 29064 89
all 29065
imp 29066 89
spec 102 142 5270
subst 2063 0 17 12396 29068
intro 29069
= 128 0
imp 29071 89
all 29072
imp 29073 89
spec 1424 17 5270
+ 19438 1
+ 0 142
= 29076 29077
imp 29078 89
all 29079
imp 29080 89
= 15638 7052
imp 29082 89
all 29083
imp 29084 89
= 143 0
imp 29086 89
all 29087
imp 29088 89
imp 29085 29089
= 19456 18
imp 29091 89
all 29092
imp 29093 89
imp 29094 23331
all 29095
spec 181 17 5270
spec 29096 0 29097
spec 29090 127 29098
= 29063 29077
imp 29100 89
all 29101
imp 29102 89
= 29076 18885
imp 29104 89
all 29105
imp 29106 89
= 19453 11598
imp 29108 89
all 29109
imp 29110 89
+ 11598 1
= 29112 5
imp 29113 89
all 29114
imp 29115 89
= 19453 5
imp 29117 89
all 29118
imp 29119 89
imp 29116 29120
imp 29111 29121
+ 0 127
+ 11669 1
= 29124 17
imp 29125 89
all 29126
imp 29127 89
= 29124 5
imp 29129 89
all 29130
imp 29131 89
imp 123 29132
imp 29128 29133
all 29134
spec 140 8090 5270
spec 29135 2810 29136
spec 29122 29123 29137
= 8090 2810
= 19438 1
imp 29140 29120
spec 125 8090 5270
spec 29141 2810 29142
spec 15472 17 15473
refl 2810
law 29145
subst 24706 2810 8090 29144 29146
mp 29139 29143 29147
mp 29107 29138 29148
= 143 29077
imp 29150 89
all 29151
imp 29152 89
= 29112 350
imp 29154 89
all 29155
imp 29156 89
imp 4986 29116
imp 29157 29158
+ 4216 1
= 29160 17
imp 29161 89
all 29162
imp 29163 89
= 29160 5
imp 29165 89
all 29166
imp 29167 89
imp 123 29168
imp 29164 29169
all 29170
spec 140 2810 5270
spec 29171 127 29172
spec 29159 29123 29173
mp 29067 29174 5270
= 127 29123
imp 8077 4986
spec 125 127 5270
spec 29177 29123 29178
= 1 29077
refl 29123
law 29181
subst 29180 29123 127 13512 29182
mp 29176 29179 29183
mp 29153 29175 29184
mp 29103 29149 29185
mp 29081 29099 29186
mp 29074 29075 29187
mp 1347 29070 29188
intro 29189
= 29063 2397
imp 29191 89
all 29192
imp 29193 89
= 29112 13336
imp 29195 89
all 29196
imp 29197 89
= 13337 5
imp 29199 89
all 29200
imp 29201 89
imp 29202 29116
imp 29198 29203
spec 29171 1391 29172
spec 29204 127 29205
= 2810 1391
= 18885 1
imp 29208 29116
spec 125 2810 5270
spec 29209 1391 29210
= 1 2397
refl 1391
law 29213
subst 29212 1391 2810 5270 29214
mp 29207 29211 29215
mp 29194 29206 29216
all 13943
imp 29218 89
= 13097 13940
imp 29220 89
all 29221
imp 29222 89
= 13337 25658
imp 29224 89
all 29225
imp 29226 89
+ 25658 1
= 29228 5
imp 29229 89
all 29230
imp 29231 89
imp 29232 29202
imp 29227 29233
+ 7030 1
= 29235 17
imp 29236 89
all 29237
imp 29238 89
= 29235 5
imp 29240 89
all 29241
imp 29242 89
imp 123 29243
imp 29239 29244
all 29245
spec 140 1391 5270
spec 29246 2429 29247
spec 29234 127 29248
= 1970 476
imp 29250 89
all 29251
imp 29252 89
= 13337 13962
imp 29254 89
all 29255
imp 29256 89
imp 123 29257
imp 29253 29258
= 2712 304
imp 29260 89
all 29261
imp 29262 89
+ 28391 1
= 29264 13380
imp 29265 89
all 29266
imp 29267 89
imp 123 29268
imp 29263 29269
all 29270
= 5086 127
imp 29272 89
all 29273
imp 29274 89
= 13402 163
imp 29276 89
all 29277
imp 29278 89
imp 123 29279
imp 29275 29280
all 29281
all 29282
spec 172 142 5270
spec 29283 142 29284
spec 29271 1 29285
spec 29259 5 29286
spec 107 142 5270
mp 14096 29287 29288
imp 724 720
spec 221 5 5270
spec 29290 1 29291
mp 215 29292 5270
mp 219 29289 29293
mp 29223 29249 29294
= 2429 127
= 13940 1
imp 29297 29232
spec 125 2429 5270
spec 29298 127 29299
mp 29296 29300 5270
mp 29219 29295 29301
mp 13954 29217 29302
mp 29067 29190 29303
mp 29062 5270 29304
intro 29305
= 2020 142
imp 29307 89
all 29308
imp 29309 89
spec 29308 1 5270
= 27095 18885
+ 1 13962
= 29313 12961
= 13962 142
imp 29314 29315
+ 1 28391
= 29317 13
= 28391 5
imp 29318 29319
all 29320
spec 46 1834 5270
spec 29321 127 29322
spec 29316 142 29323
= 27901 1
+ 13940 1834
+ 25658 13962
= 29327 1
* 350 25
* 476 150
= 29330 1
= 29330 2020
refl 29329
law 29333
subst 29332 25 5 5270 29334
subst 29331 2397 18885 5270 29335
= 1 29330
* 476 128
+ 25658 2020
= 29338 29339
* 304 8
+ 13380 2757
= 29341 29342
all 29343
spec 74 350 5270
spec 29344 17 29345
spec 29340 1 29346
subst 29337 29329 29326 29347 29334
subst 29328 29329 18885 29336 29348
= 27901 29313
= 1 25658
refl 13940
law 29352
subst 29351 13940 142 5270 29353
refl 27095
law 29355
subst 29350 142 13940 29354 29356
subst 29325 29326 18885 29349 29357
mp 29312 29324 29358
mp 29059 29311 29359
intro 29360
mp 29310 5270 29361
intro 29362
gen 29363
mp 122 5270 29364
intro 29365
dne 29366
mp 29062 5270 29367
intro 29368
mp 215 29306 29369
intro 29370
dne 29371
mp 29062 5270 29372
intro 29373
gen 29374
mp 29058 5270 29375
intro 29376
dne 29377
mp 14794 5270 29378
intro 29379
gen 29380
mp 697 5270 29381
intro 29382
dne 29383
intro 29384
intro 29385
gen 29386
gen 29387
gen 29388
mp 2379 29055 29389
intro 29390
mp 2354 5270 5270
intro 29392
intro 29393
mp 2356 5270 29394
intro 29395
dne 29396
mp 255 5270 5270
intro 29398
intro 29399
mp 2353 29397 29400
intro 29401
dne 29402
mp 255 5270 29403
mp 2356 5270 27952
intro 29405
dne 29406
mp 273 5270 29407
imp 920 273
imp 803 29409
all 29410
imp 29411 89
imp 23397 29412
imp 29413 89
imp 29414 89
imp 26392 29415
mp 29414 5270 5270
intro 29417
intro 29418
mp 29416 5270 29419
intro 29420
dne 29421
mp 29411 5270 5270
intro 29423
intro 29424
mp 29413 29422 29425
intro 29426
dne 29427
spec 29410 1 29428
mp 920 29429 5270
mp 273 29430 5270
intro 29431
intro 29432
gen 29433
mp 2360 29408 29434
intro 29435
mp 2363 29404 29436
intro 29437
intro 29438
gen 29439
gen 29440
gen 29441
mp 2370 29391 29442
intro 29443
mp 102 5270 26693
spec 92 1 5270
mp 92 5270 29446
gen 23625
mp 2341 29447 29448
intro 29449
mp 2344 29445 29450
intro 29451
gen 29452
mp 2348 29444 29453
intro 29454
imp 2788 2751
imp 29456 89
imp 29457 89
all 29458
imp 29459 89
imp 29460 2765
imp 29461 89
imp 29462 89
imp 2913 29463
imp 29464 89
imp 29465 89
imp 2774 29466
imp 29467 89
imp 3672 2915
imp 29469 89
imp 29470 89
all 29471
imp 29472 89
imp 29473 2923
imp 29474 89
imp 29475 89
imp 21713 29476
imp 29477 89
imp 29478 89
imp 3658 29479
imp 29480 89
= 17 142
imp 29481 29482
imp 29468 29483
imp 20590 23515
imp 24867 29485
all 29486
all 29487
imp 8185 287
imp 13621 21118
imp 29490 89
imp 29491 89
all 29492
imp 29493 89
imp 29494 21131
imp 29495 89
imp 29496 89
imp 29489 29497
imp 29498 89
imp 29499 89
imp 13607 29500
imp 29501 89
imp 6319 8592
imp 29503 89
imp 29504 89
all 29505
imp 29506 89
imp 29507 24520
imp 29508 89
imp 29509 89
imp 8576 29510
imp 29511 89
imp 29512 89
imp 6289 29513
imp 29514 89
imp 29515 2076
imp 29502 29516
all 29517
all 29518
all 29519
imp 13671 2009
imp 29521 89
imp 29522 89
all 29523
imp 29524 89
imp 2019 21233
imp 6504 29526
imp 29527 89
imp 29525 29528
imp 29529 89
imp 29530 89
imp 1977 29531
imp 29532 89
imp 29533 89
imp 13657 29534
imp 29535 89
imp 6759 2076
imp 29536 29537
all 29538
all 29539
all 29540
all 29541
spec 2083 350 5270
spec 29542 142 29543
spec 29520 5 29544
spec 29488 1 29545
spec 23545 127 29546
spec 29484 17 29547
mp 2075 29548 5270
mp 2036 29549 5270
mp 27245 5270 29550
intro 29551
gen 29552
mp 2330 5270 29553
intro 29554
dne 29555
intro 29556
gen 29557
intro 29558
gen 29559
gen 29560
gen 29561
gen 29562
mp 2338 29455 29563
intro 29564
imp 3043 3155
imp 29566 89
imp 29567 89
all 29568
imp 4557 8077
imp 23692 29570
imp 13141 380
imp 29572 89
imp 29573 89
all 29574
imp 29575 89
imp 29576 23805
imp 29577 89
imp 29578 89
imp 1901 29579
imp 29580 89
imp 29581 89
imp 13127 29582
imp 29583 89
imp 29584 89
all 29585
imp 29586 89
imp 2709 29587
imp 29588 13163
imp 29589 89
imp 23819 119
imp 29590 29591
all 29592
spec 2175 1 5270
spec 2174 142 29594
spec 29593 127 29595
spec 29571 17 29596
imp 23671 1495
imp 29598 89
imp 29599 89
all 29600
imp 29601 89
imp 29602 3294
imp 29603 89
imp 29604 89
imp 7181 29605
imp 29606 89
imp 29607 89
imp 23656 29608
imp 29609 89
imp 29610 89
all 29611
imp 29612 89
imp 2989 29613
imp 29614 23690
imp 29615 89
imp 11716 2507
imp 531 29617
imp 11848 119
imp 4505 29619
all 29620
spec 2240 350 5270
spec 29621 5 29622
spec 29618 1 29623
mp 569 29624 5270
mp 3043 29625 5270
subst 29616 5 1 29626 5270
mp 3091 29597 29627
mp 3154 29628 5270
intro 29629
mp 3154 5270 5270
intro 29631
intro 29632
mp 29566 5270 29633
intro 29634
dne 29635
mp 3154 29630 29636
intro 29637
mp 29566 5270 24250
intro 29639
dne 29640
mp 3043 29638 29641
intro 29642
mp 29567 29643 5270
mp 22335 5270 29644
intro 29645
gen 29646
mp 29569 5270 29647
intro 29648
dne 29649
intro 29650
mp 2289 5270 5270
intro 29652
intro 29653
mp 2291 5270 29654
intro 29655
dne 29656
mp 2289 29651 29657
intro 29658
mp 2255 5270 5270
intro 29660
intro 29661
mp 2291 5270 29662
intro 29663
dne 29664
mp 2255 29659 29665
intro 29666
mp 2292 29667 5270
mp 37 5270 29668
intro 29669
gen 29670
mp 2294 5270 29671
intro 29672
dne 29673
intro 29674
intro 29675
gen 29676
gen 29677
gen 29678
gen 29679
mp 2328 29565 29680
intro 29681
= 541 15906
imp 29683 89
all 29684
imp 29685 89
+ 15911 142
= 17 29687
imp 29688 89
all 29689
imp 29690 89
imp 29691 89
imp 29686 29692
imp 29693 89
imp 29694 89
imp 15903 29695
imp 29696 89
imp 29697 89
imp 303 29698
imp 29699 89
imp 29700 89
all 29701
imp 29702 89
imp 29703 89
all 29704
imp 29705 89
imp 15931 119
imp 29706 29707
all 29708
all 29709
imp 2240 29710
all 29711
= 541 290
imp 29713 89
all 29714
imp 29715 89
+ 295 142
= 17 29717
imp 29718 89
all 29719
imp 29720 89
imp 29721 89
imp 29716 29722
imp 29723 89
imp 29724 89
imp 660 29725
imp 29726 89
imp 29727 89
imp 303 29728
imp 29729 89
imp 29730 89
all 29731
imp 29732 89
imp 29733 89
all 29734
imp 29735 89
imp 2187 119
imp 29736 29737
all 29738
all 29739
ind 2240
spec 2188 5 5270
mp 29736 29742 5270
subst 2507 51 1 24280 29743
intro 29744
intro 29745
gen 29746
gen 29747
mp 29740 29741 29748
= 17 739
imp 29750 89
imp 604 29751
imp 29752 89
imp 29753 89
all 29754
= 5 986
imp 29756 89
imp 2255 29757
imp 29758 89
imp 29759 89
all 29760
imp 29761 89
imp 17179 29762
spec 2224 17 5270
spec 29763 5 29764
mp 29706 29765 5270
= 17 986
imp 29767 89
imp 2255 29768
imp 29769 89
imp 29770 89
all 29771
= 541 17154
imp 29773 89
all 29774
imp 29775 89
+ 17159 142
= 17 29777
imp 29778 89
all 29779
imp 29780 89
imp 29781 89
imp 29776 29782
imp 29783 89
imp 29784 89
imp 17151 29785
imp 29786 89
imp 29787 89
imp 303 29788
imp 29789 89
imp 29790 89
all 29791
imp 29792 89
imp 29793 89
all 29794
imp 29795 89
= 184 504
imp 29797 89
all 29798
imp 29799 89
imp 29800 498
all 29801
all 29802
s 1847
* 29804 5
s 29805
= 349 29806
imp 29807 89
all 29808
imp 29809 89
* 1 29806
+ 29811 127
= 17 29812
imp 29813 89
all 29814
imp 29815 89
imp 29816 89
imp 29810 29817
imp 29818 89
imp 29819 89
imp 29803 29820
imp 29821 89
imp 29822 89
imp 303 29823
imp 29824 89
imp 29825 89
all 29826
imp 29827 89
imp 29828 89
all 29829
imp 29830 89
* 351 1
= 5 29832
imp 29833 89
imp 3043 29834
imp 29835 89
imp 29836 89
all 29837
imp 29838 89
imp 29831 29839
spec 2224 127 5270
spec 29840 5 29841
mp 29796 29842 5270
= 16008 1
mp 29767 5270 5270
intro 29845
intro 29846
mp 29769 5270 29847
intro 29848
dne 29849
subst 1471 17 986 29850 11118
= 16008 29832
imp 3043 2507
imp 4355 29853
imp 11716 119
imp 4639 29855
all 29856
spec 29857 5 5270
spec 29854 1 29858
= 127 983
imp 29860 89
imp 4379 29861
mp 4379 5270 5270
intro 29863
intro 29864
mp 29862 5270 29865
intro 29866
dne 29867
mp 4379 29859 29868
mp 29769 5270 29662
intro 29870
dne 29871
mp 2255 29869 29872
refl 983
law 29874
subst 29852 5 1 29873 29875
subst 29844 986 17 29851 29876
mp 29860 5270 5270
intro 29878
intro 29879
mp 29862 5270 29880
intro 29881
dne 29882
subst 8077 983 17 29877 29883
mp 22335 5270 29884
intro 29885
gen 29886
mp 29772 29843 29887
intro 29888
dne 29889
mp 37 5270 29890
intro 29891
gen 29892
mp 29755 29766 29893
intro 29894
dne 29895
intro 29896
intro 29897
gen 29898
gen 29899
intro 29900
gen 29901
mp 29712 29749 29902
mp 2241 29682 29903
intro 29904
imp 29755 89
= 127 986
imp 29907 89
imp 2255 29908
imp 29909 89
imp 29910 89
all 29911
imp 29912 89
s 16008
= 7 29914
imp 29915 89
all 29916
imp 29917 89
* 1 29914
+ 29919 5
= 127 29920
imp 29921 89
all 29922
imp 29923 89
imp 29924 89
imp 29918 29925
imp 29926 89
imp 29927 89
all 29928
= 350 316
imp 29930 89
all 29931
imp 29932 89
imp 29933 89
imp 314 29934
imp 29935 89
imp 29936 89
all 29937
imp 29938 89
all 29939
spec 771 5 5270
spec 29940 1 29941
spec 769 127 29942
= 142 29832
imp 29944 89
imp 3043 29945
imp 29946 89
imp 29947 89
all 29948
imp 29949 89
spec 29948 1 5270
= 142 296
imp 29952 89
all 29953
imp 29954 89
imp 29955 89
imp 294 29956
imp 29957 89
= 476 316
imp 29959 89
all 29960
imp 29961 89
imp 29962 89
imp 314 29963
imp 29964 89
= 476 490
imp 29966 89
all 29967
imp 29968 89
imp 29969 89
imp 489 29970
imp 29971 89
imp 29965 29972
imp 573 29973
all 29974
all 29975
= 184 579
imp 29977 89
all 29978
imp 29979 89
+ 584 17
= 142 29981
imp 29982 89
all 29983
imp 29984 89
imp 29985 89
imp 29980 29986
imp 29987 89
imp 29988 89
imp 29976 29989
imp 29990 89
imp 29991 89
imp 29958 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
spec 2253 17 5270
s 23610
= 247 29999
imp 30000 89
all 30001
imp 30002 89
* 1 29999
+ 30004 51
= 127 30005
imp 30006 89
all 30007
imp 30008 89
imp 30009 89
imp 30003 30010
imp 30011 89
* 328 142
s 30013
= 485 30014
imp 30015 89
all 30016
imp 30017 89
* 1 30014
+ 30019 483
= 350 30020
imp 30021 89
all 30022
imp 30023 89
imp 30024 89
imp 30018 30025
imp 30026 89
imp 1159 30027
imp 308 30028
all 30029
all 30030
imp 30031 29928
imp 30032 89
imp 30033 89
imp 30012 30034
imp 30035 89
spec 29995 5 5270
mp 30012 5270 5270
= 349 542
imp 30039 89
all 30040
imp 30041 89
= 7 811
imp 30043 89
all 30044
imp 30045 89
* 1 811
+ 30047 5
= 476 30048
imp 30049 89
all 30050
imp 30051 89
imp 30052 89
imp 30046 30053
imp 30054 89
+ 10685 1
* 15786 350
s 30057
= 30056 30058
imp 30059 89
all 30060
imp 30061 89
* 1 30058
+ 30063 10684
= 476 30064
imp 30065 89
all 30066
imp 30067 89
imp 30068 89
imp 30062 30069
imp 30070 89
imp 30055 30071
imp 30042 30072
* 328 476
s 30074
= 485 30075
imp 30076 89
all 30077
imp 30078 89
* 1 30075
+ 30080 483
= 304 30081
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
imp 30079 30086
imp 30087 89
imp 949 30088
imp 29800 30089
all 30090
spec 30091 5 5270
spec 30073 1 30092
= 2712 1847
imp 30094 89
all 30095
imp 30096 89
imp 6374 13893
imp 19037 30098
= 541 17
imp 30100 89
all 30101
imp 30102 89
imp 123 13921
imp 30103 30104
all 30105
spec 140 6 5270
spec 30106 476 30107
spec 30099 577 30108
mp 308 30109 5270
spec 117 476 5270
mp 30097 30110 30111
mp 15900 30093 30112
mp 1159 30113 5270
intro 30114
intro 30115
gen 30116
gen 30117
mp 30031 5270 30118
mp 29927 30119 5270
intro 30120
mp 30033 30038 30121
intro 30122
mp 30036 30037 30123
intro 30124
mp 29997 29998 30125
intro 30126
mp 2255 5270 30127
+ 353 1
* 15904 17
s 30130
= 30129 30131
imp 30132 89
all 30133
imp 30134 89
* 1 30131
+ 30136 352
= 127 30137
imp 30138 89
all 30139
imp 30140 89
imp 30141 89
imp 30135 30142
imp 30143 89
= 541 30131
imp 30145 89
all 30146
imp 30147 89
+ 30136 142
= 127 30149
imp 30150 89
all 30151
imp 30152 89
imp 30153 89
imp 30148 30154
imp 30155 89
* 17152 127
s 30157
= 502 30158
imp 30159 89
all 30160
imp 30161 89
* 1 30158
+ 30163 350
= 142 30164
imp 30165 89
all 30166
imp 30167 89
imp 30168 89
imp 30162 30169
imp 30170 89
= 7 30158
imp 30172 89
all 30173
imp 30174 89
+ 30163 5
= 142 30176
imp 30177 89
all 30178
imp 30179 89
imp 30180 89
imp 30175 30181
imp 30182 89
imp 30183 8077
imp 30171 30184
* 29804 142
s 30186
= 184 30187
imp 30188 89
all 30189
imp 30190 89
* 1 30187
+ 30192 17
= 350 30193
imp 30194 89
all 30195
imp 30196 89
imp 30197 89
imp 30191 30198
imp 30199 89
= 7 30187
imp 30201 89
all 30202
imp 30203 89
+ 30192 5
= 350 30205
imp 30206 89
all 30207
imp 30208 89
imp 30209 89
imp 30204 30210
imp 30211 89
imp 30212 119
imp 30200 30213
all 30214
= 184 811
imp 30216 89
all 30217
imp 30218 89
+ 30047 17
= 476 30220
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
imp 30219 30225
imp 30226 89
imp 30055 119
imp 30227 30228
all 30229
all 30230
= 304 885
imp 30232 89
all 30233
imp 30234 89
imp 30235 89
imp 883 30236
imp 30237 89
= 304 1032
imp 30239 89
all 30240
imp 30241 89
imp 30242 89
imp 1031 30243
imp 30244 89
imp 30245 119
imp 30238 30246
all 30247
all 30248
all 30249
spec 1045 17 5270
spec 30250 5 30251
spec 30231 540 30252
spec 30215 127 30253
spec 30185 986 30254
mp 30156 30255 5270
* 577 127
s 30257
= 7 30258
imp 30259 89
all 30260
imp 30261 89
* 1 30258
+ 30263 5
= 142 30264
imp 30265 89
all 30266
imp 30267 89
imp 30268 89
imp 30262 30269
imp 30270 89
+ 579 1
= 30272 30158
imp 30273 89
all 30274
imp 30275 89
+ 30163 578
= 142 30277
imp 30278 89
all 30279
imp 30280 89
imp 30281 89
imp 30276 30282
imp 30283 89
imp 30271 30284
imp 22441 30285
imp 15900 30028
all 30287
spec 30288 142 5270
spec 30286 1 30289
mp 22437 30290 22458
mp 29927 30291 5270
mp 30144 30256 30292
mp 29907 30128 30293
intro 30294
mp 29910 29951 30295
intro 30296
mp 29950 5270 30297
intro 30298
gen 30299
mp 29929 29943 30300
intro 30301
dne 30302
intro 30303
mp 1640 5270 5270
intro 30305
intro 30306
mp 2190 5270 30307
intro 30308
dne 30309
mp 1640 30304 30310
intro 30311
mp 1191 5270 5270
intro 30313
intro 30314
mp 2190 5270 30315
intro 30316
dne 30317
mp 1191 30312 30318
intro 30319
mp 2191 5270 5270
intro 30321
intro 30322
mp 2193 5270 30323
intro 30324
dne 30325
mp 2191 30320 30326
intro 30327
mp 303 5270 5270
intro 30329
intro 30330
mp 2193 5270 30331
intro 30332
dne 30333
mp 303 30328 30334
intro 30335
mp 2194 30336 5270
mp 29913 5270 30337
intro 30338
gen 30339
mp 2196 5270 30340
intro 30341
dne 30342
mp 29906 5270 30343
intro 30344
gen 30345
mp 2199 5270 30346
intro 30347
dne 30348
intro 30349
gen 30350
gen 30351
mp 2225 29905 30352
intro 30353
= 5 51
= 17 51
= 541 29999
imp 30357 89
all 30358
imp 30359 89
+ 30004 142
= 127 30361
imp 30362 89
all 30363
imp 30364 89
imp 30365 89
imp 30360 30366
imp 30367 89
= 7 29999
imp 30369 89
all 30370
imp 30371 89
+ 30004 5
= 127 30373
imp 30374 89
all 30375
imp 30376 89
imp 30377 89
imp 30372 30378
imp 30379 89
imp 30380 12399
imp 30368 30381
s 5728
= 184 30383
imp 30384 89
all 30385
imp 30386 89
* 1 30383
+ 30388 17
= 142 30389
imp 30390 89
all 30391
imp 30392 89
imp 30393 89
imp 30387 30394
imp 30395 89
= 7 30383
imp 30397 89
all 30398
imp 30399 89
+ 30388 5
= 142 30401
imp 30402 89
all 30403
imp 30404 89
imp 30405 89
imp 30400 30406
imp 30407 89
imp 30408 119
imp 30396 30409
all 30410
= 476 885
imp 30412 89
all 30413
imp 30414 89
imp 30415 89
imp 883 30416
imp 30417 89
= 476 1032
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
imp 1031 30423
imp 30424 89
imp 30425 119
imp 30418 30426
all 30427
all 30428
all 30429
spec 1045 5 5270
spec 30430 1 30431
spec 1043 0 30432
spec 30411 17 30433
spec 30382 51 30434
mp 1613 30435 5270
mp 303 30436 5270
intro 30437
mp 1613 5270 5270
intro 30439
intro 30440
mp 2177 5270 30441
intro 30442
dne 30443
mp 1613 30438 30444
intro 30445
mp 660 5270 5270
intro 30447
intro 30448
mp 2177 5270 30449
intro 30450
dne 30451
mp 660 30446 30452
intro 30453
mp 2178 5270 5270
intro 30455
intro 30456
mp 2180 5270 30457
intro 30458
dne 30459
mp 2178 30454 30460
intro 30461
mp 2180 5270 30331
intro 30463
dne 30464
mp 303 30462 30465
intro 30466
mp 2181 30467 5270
mp 30356 5270 30468
intro 30469
gen 30470
mp 2183 5270 30471
intro 30472
dne 30473
mp 30355 5270 30474
intro 30475
gen 30476
mp 2186 5270 30477
intro 30478
dne 30479
intro 30480
gen 30481
mp 2189 30354 30482
intro 30483
mp 2167 5270 5270
intro 30485
intro 30486
mp 2169 5270 30487
intro 30488
dne 30489
mp 1517 30490 5270
subst 258 1 0 30491 5756
mp 1518 5270 5270
intro 30493
intro 30494
mp 2148 5270 30495
intro 30496
dne 30497
mp 1517 30498 5270
subst 2507 0 1 30492 30499
mp 119 5270 30500
intro 30501
imp 1874 2915
imp 30503 89
imp 30504 89
all 30505
imp 30506 89
imp 2711 1839
imp 1801 30508
imp 30509 89
imp 30507 30510
imp 30511 89
imp 30512 89
imp 2718 30513
imp 30514 89
imp 30515 89
imp 2263 30516
imp 30517 89
imp 30518 89
all 30519
imp 30520 89
imp 1831 2915
imp 30522 89
imp 30523 89
all 30524
imp 30525 89
imp 30526 30510
imp 30527 89
imp 30528 89
imp 3522 30529
imp 30530 89
imp 30531 89
imp 2104 30532
imp 30533 89
imp 30534 89
all 30535
imp 30536 89
imp 30537 2507
imp 30521 30538
imp 3801 8357
imp 30540 89
imp 30541 89
all 30542
imp 30543 89
imp 8363 2064
imp 2018 30545
imp 30546 89
imp 30544 30547
imp 30548 89
imp 30549 89
imp 20987 30550
imp 30551 89
imp 30552 89
imp 3787 30553
imp 30554 89
imp 30555 89
all 30556
imp 30557 89
imp 2052 8357
imp 30559 89
imp 30560 89
all 30561
imp 30562 89
imp 30563 30547
imp 30564 89
imp 30565 89
imp 8341 30566
imp 30567 89
imp 30568 89
imp 2037 30569
imp 30570 89
imp 30571 89
all 30572
imp 30573 89
imp 30574 119
imp 30558 30575
all 30576
imp 5820 119
imp 6050 30578
all 30579
all 30580
spec 2125 17 5270
spec 30581 127 30582
spec 30577 5 30583
spec 30539 1 30584
mp 2147 5270 5270
intro 30586
intro 30587
mp 2148 5270 30588
intro 30589
dne 30590
mp 1477 30591 5270
mp 2146 30585 30592
mp 2166 5270 5270
intro 30594
intro 30595
mp 2169 5270 30596
intro 30597
dne 30598
mp 1477 30599 5270
mp 2165 30593 30600
mp 119 5270 30601
intro 30602
mp 1517 30502 30603
intro 30604
dne 30605
intro 30606
intro 30607
gen 30608
gen 30609
gen 30610
gen 30611
mp 2176 30484 30612
intro 30613
imp 3801 2054
imp 30615 89
imp 30616 89
all 30617
imp 30618 89
imp 30619 2067
imp 30620 89
imp 30621 89
imp 2127 30622
imp 30623 89
imp 30624 89
imp 3787 30625
imp 30626 89
imp 30627 89
all 30628
= 1916 350
imp 30630 89
imp 2007 30631
imp 30632 89
imp 30633 89
all 30634
imp 30635 89
imp 14961 89
imp 2019 30637
imp 2018 30638
imp 30639 89
imp 30636 30640
imp 30641 89
imp 30642 89
imp 1977 30643
imp 30644 89
imp 30645 89
imp 1975 30646
imp 30647 89
imp 2749 2915
imp 30649 89
imp 30650 89
all 30651
imp 30652 89
imp 30653 2923
imp 30654 89
imp 30655 89
imp 2718 30656
imp 30657 89
imp 30658 89
imp 2717 30659
imp 30660 89
= 142 127
imp 30661 30662
imp 23514 30663
= 3404 304
imp 30665 89
imp 21747 30666
imp 30667 89
imp 30668 89
all 30669
imp 30670 89
= 5131 142
imp 30672 89
all 30673
imp 30674 89
imp 30675 89
imp 8363 30676
imp 5130 30677
imp 30678 89
imp 30671 30679
imp 30680 89
imp 30681 89
imp 21733 30682
imp 30683 89
imp 30684 89
imp 21732 30685
imp 30686 89
imp 20531 12967
imp 30687 30688
all 30689
imp 7033 6906
imp 18277 21039
imp 30692 89
imp 30693 89
all 30694
imp 30695 89
imp 30696 21052
imp 30697 89
imp 30698 89
imp 30691 30699
imp 30700 89
imp 30701 89
imp 18263 30702
imp 30703 89
imp 20590 27436
imp 30704 30705
all 30706
all 30707
spec 29520 127 29544
spec 30708 5 30709
spec 30690 17 30710
spec 30664 1 30711
mp 30648 30712 5270
mp 30627 30713 5270
mp 22335 5270 30714
intro 30715
gen 30716
mp 30629 5270 30717
intro 30718
dne 30719
mp 37 5270 30720
intro 30721
gen 30722
mp 2102 5270 30723
intro 30724
dne 30725
intro 30726
intro 30727
gen 30728
gen 30729
gen 30730
gen 30731
mp 2126 30614 30732
intro 30733
imp 1974 89
imp 5719 8077
imp 4986 30736
spec 229 127 5270
spec 30737 5 30738
imp 2007 2600
all 30740
imp 30741 1880
imp 1880 30741
imp 30743 89
imp 30742 30744
imp 2052 2053
all 30746
imp 2788 2914
all 30748
imp 3672 2982
all 30750
imp 30751 27605
imp 27605 30751
imp 30753 89
imp 30752 30754
imp 30755 89
imp 2798 30756
imp 30749 30757
imp 2711 30758
imp 2698 30759
imp 5121 8356
all 30761
imp 21747 2702
all 30763
imp 30764 6025
imp 6025 30764
imp 30766 89
imp 30765 30767
imp 30768 89
imp 5136 30769
imp 30762 30770
imp 8363 30771
imp 5130 30772
all 30773
imp 5224 1379
all 30775
imp 18277 920
all 30777
imp 30778 6680
imp 6680 30778
imp 30780 89
imp 30779 30781
imp 30782 89
imp 5239 30783
imp 30776 30784
imp 1390 30785
imp 5233 30786
all 30787
all 30788
imp 6319 1379
all 30790
imp 13621 920
all 30792
imp 30793 1880
imp 1880 30793
imp 30795 89
imp 30794 30796
imp 30797 89
imp 6334 30798
imp 30791 30799
imp 1390 30800
imp 6328 30801
all 30802
all 30803
all 30804
spec 1893 350 5270
spec 30805 127 30806
spec 30789 142 30807
spec 30774 5 30808
spec 30760 1 30809
imp 5170 89
imp 30811 13335
spec 427 350 5270
spec 30812 51 30813
mp 30735 30814 5270
mp 2018 30810 30815
mp 2019 30816 5270
imp 2931 30749
imp 20531 30762
all 30819
imp 5250 30776
all 30821
all 30822
spec 1951 350 5270
spec 30823 142 30824
spec 30820 5 30825
spec 30818 1 30826
mp 2075 30827 5270
mp 30747 30817 30828
imp 2931 2922
imp 20531 20522
all 30831
imp 5250 5241
all 30833
all 30834
spec 1956 350 5270
spec 30835 142 30836
spec 30832 5 30837
spec 30830 1 30838
mp 2075 30839 5270
mp 2018 30840 30815
mp 2019 30841 5270
mp 2064 30829 30842
mp 30742 5270 5270
intro 30844
intro 30845
mp 30745 30843 30846
intro 30847
dne 30848
imp 29481 30751
imp 5121 2702
all 30851
imp 20531 30852
all 30853
imp 5224 920
all 30855
imp 5250 30856
all 30857
all 30858
spec 1963 350 5270
spec 30859 142 30860
spec 30854 127 30861
spec 30850 17 30862
mp 2036 30863 5270
mp 30741 30849 30864
mp 1880 30739 30865
imp 2052 2600
all 30867
imp 30868 26799
imp 26799 30868
imp 30870 89
imp 30869 30871
imp 2007 2008
all 30873
imp 3672 2914
all 30875
imp 2788 2982
all 30877
imp 30878 27601
imp 27601 30878
imp 30880 89
imp 30879 30881
imp 30882 89
imp 2798 30883
imp 30876 30884
imp 2711 30885
imp 2698 30886
imp 20750 2702
all 30888
imp 30889 1880
imp 1880 30889
imp 30891 89
imp 30890 30892
imp 30893 89
imp 5136 30894
imp 30762 30895
imp 8363 30896
imp 5130 30897
all 30898
imp 16347 920
all 30900
imp 30901 23331
imp 23331 30901
imp 30903 89
imp 30902 30904
imp 30905 89
imp 5239 30906
imp 30776 30907
imp 1390 30908
imp 5233 30909
all 30910
all 30911
spec 30805 5 30806
spec 30912 142 30913
spec 30899 127 30914
spec 30887 17 30915
mp 2018 30916 30815
mp 2019 30917 5270
imp 29481 30876
spec 30820 127 30825
spec 30919 17 30920
mp 2036 30921 5270
mp 30874 30918 30922
imp 29481 2922
spec 30832 127 30837
spec 30924 17 30925
mp 2036 30926 5270
mp 2018 30927 30815
mp 2019 30928 5270
mp 2025 30923 30929
mp 30869 5270 5270
intro 30931
intro 30932
mp 30872 30930 30933
intro 30934
dne 30935
imp 2931 30878
spec 30854 5 30861
spec 30937 1 30938
mp 2075 30939 5270
mp 30868 30936 30940
mp 26799 30866 30941
mp 2076 5270 30942
intro 30943
imp 429 1347
imp 2788 432
imp 30946 89
imp 30947 89
all 30948
imp 30949 89
imp 30950 5887
imp 30951 89
imp 30952 89
imp 30945 30953
imp 30954 89
imp 30955 89
imp 2774 30956
imp 30957 89
imp 30958 1347
imp 5121 432
imp 30960 89
imp 30961 89
all 30962
imp 30963 89
imp 438 5136
imp 5130 30965
imp 30966 89
imp 30964 30967
imp 30968 89
imp 30969 89
imp 430 30970
imp 30971 89
imp 30972 89
imp 5091 30973
imp 30974 89
imp 30975 285
all 30976
spec 452 350 5270
spec 30977 5 30978
spec 30959 1 30979
imp 206 1347
= 1916 5
imp 30982 89
imp 2788 30983
imp 30984 89
imp 30985 89
all 30986
imp 30987 89
imp 207 2762
imp 2698 30989
imp 30990 89
imp 30988 30991
imp 30992 89
imp 30993 89
imp 30981 30994
imp 30995 89
imp 30996 89
imp 2774 30997
imp 30998 89
subst 30999 142 0 5270 5270
mp 5873 30980 31000
subst 274 5 0 31001 11346
imp 429 287
imp 26687 89
imp 2007 31004
imp 31005 89
imp 31006 89
all 31007
imp 31008 89
imp 438 2025
imp 2018 31010
imp 31011 89
imp 31009 31012
imp 31013 89
imp 31014 89
imp 31003 31015
imp 31016 89
imp 31017 89
imp 1975 31018
imp 31019 89
imp 429 1976
imp 3672 432
imp 31022 89
imp 31023 89
all 31024
imp 31025 89
imp 31026 5887
imp 31027 89
imp 31028 89
imp 31021 31029
imp 31030 89
imp 31031 89
imp 3658 31032
imp 31033 89
imp 31034 1976
spec 30977 127 30978
spec 31035 17 31036
imp 206 1976
= 3404 5
imp 31039 89
imp 3672 31040
imp 31041 89
imp 31042 89
all 31043
imp 31044 89
imp 207 21439
imp 2698 31046
imp 31047 89
imp 31045 31048
imp 31049 89
imp 31050 89
imp 31038 31051
imp 31052 89
imp 31053 89
imp 3658 31054
imp 31055 89
subst 31056 142 0 5270 5270
mp 31020 31037 31057
subst 8077 0 5 31002 31058
mp 2076 5270 31059
intro 31060
mp 2019 30944 31061
intro 31062
dne 31063
mp 2076 5270 31064
intro 31065
imp 2931 2774
imp 20531 5091
all 31068
imp 5250 5194
all 31070
all 31071
spec 1968 350 5270
spec 31072 142 31073
spec 31069 5 31074
spec 31067 1 31075
mp 2075 31076 5270
mp 1974 31077 5270
subst 274 5 0 31078 11346
imp 29481 3658
spec 31069 127 31074
spec 31080 17 31081
mp 2036 31082 5270
mp 1974 31083 5270
subst 8077 0 5 31079 31084
mp 2076 5270 31085
intro 31086
mp 30735 31066 31087
intro 31088
dne 31089
intro 31090
intro 31091
gen 31092
gen 31093
gen 31094
gen 31095
gen 31096
gen 31097
mp 2084 30734 31098
intro 31099
mp 1345 5270 5270
intro 31101
mp 1398 5270 5270
intro 31103
intro 31104
mp 1400 5270 31105
intro 31106
dne 31107
mp 1398 31102 31108
intro 31109
mp 1385 5270 5270
intro 31111
intro 31112
mp 1400 5270 31113
intro 31114
dne 31115
mp 1385 31110 31116
intro 31117
mp 1401 5270 5270
intro 31119
intro 31120
mp 1403 5270 31121
intro 31122
dne 31123
mp 1401 31118 31124
intro 31125
mp 1348 5270 5270
intro 31127
intro 31128
mp 1403 5270 31129
intro 31130
dne 31131
mp 1348 31126 31132
intro 31133
mp 1404 5270 5270
intro 31135
intro 31136
mp 1406 5270 31137
intro 31138
dne 31139
mp 1404 31134 31140
intro 31141
mp 1346 5270 5270
intro 31143
intro 31144
mp 1406 5270 31145
intro 31146
dne 31147
mp 1346 31142 31148
intro 31149
mp 1407 31150 5270
intro 31151
intro 31152
gen 31153
gen 31154
gen 31155
gen 31156
mp 1969 31100 31157
intro 31158
spec 918 5 5270
imp 1915 1917
imp 2036 31161
imp 3672 2751
imp 31163 89
imp 31164 89
all 31165
imp 31166 89
imp 31167 2765
imp 31168 89
imp 31169 89
imp 21713 31170
imp 31171 89
imp 31172 89
imp 3658 31173
imp 31174 89
imp 2007 2053
imp 31175 31176
all 31177
imp 2949 2914
imp 21010 31179
all 31180
all 31181
imp 13205 1918
imp 31183 89
imp 31184 89
all 31185
imp 31186 89
= 5234 17
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
imp 390 31192
imp 5233 31193
imp 31194 89
imp 31187 31195
imp 31196 89
imp 31197 89
imp 1901 31198
imp 31199 89
imp 31200 89
imp 13191 31201
imp 31202 89
imp 5121 1379
imp 31203 31204
all 31205
all 31206
all 31207
spec 1945 142 5270
spec 31208 127 31209
spec 31182 17 31210
spec 31178 5 31211
spec 31162 1 31212
mp 1939 31213 5270
mp 1378 31214 5270
mp 1379 31160 31215
intro 31216
intro 31217
gen 31218
intro 31219
gen 31220
gen 31221
gen 31222
gen 31223
mp 1964 31159 31224
intro 31225
mp 1389 5270 5270
mp 1390 31227 5270
intro 31228
mp 1398 31229 31108
intro 31230
mp 1385 31231 31116
intro 31232
mp 1401 31233 31124
intro 31234
mp 1348 31235 31132
intro 31236
mp 1404 31237 31140
intro 31238
mp 1346 31239 31148
intro 31240
mp 1407 31241 5270
intro 31242
intro 31243
intro 31244
gen 31245
gen 31246
gen 31247
gen 31248
mp 1957 31226 31249
intro 31250
intro 31215
gen 31252
intro 31253
gen 31254
gen 31255
gen 31256
gen 31257
mp 1952 31251 31258
intro 31259
= 11595 142
imp 1904 1768
imp 31262 89
imp 31263 89
imp 303 31264
imp 31265 89
imp 31266 89
all 31267
imp 31268 89
imp 31269 89
all 31270
imp 31271 89
imp 1996 4368
imp 31273 89
imp 31274 89
imp 303 31275
imp 31276 89
imp 31277 89
all 31278
imp 31279 89
imp 31280 89
all 31281
imp 31282 89
imp 2007 119
imp 31283 31284
imp 3661 558
imp 31286 89
imp 31287 89
imp 303 31288
imp 31289 89
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
all 31294
imp 31295 89
imp 3672 119
imp 31296 31297
all 31298
imp 5110 1677
imp 31300 89
imp 31301 89
imp 303 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
all 31308
imp 31309 89
imp 5121 119
imp 31310 31311
all 31312
all 31313
spec 1693 350 5270
spec 31314 127 31315
spec 31299 1 31316
spec 31285 5 31317
mp 1915 31318 5270
mp 31272 31319 5270
subst 2008 1 5 31320 5270
intro 31321
mp 1917 5270 5270
intro 31323
intro 31324
mp 1919 5270 31325
intro 31326
dne 31327
mp 1917 31322 31328
intro 31329
mp 1915 5270 5270
intro 31331
intro 31332
mp 1919 5270 31333
intro 31334
dne 31335
mp 1915 31330 31336
intro 31337
mp 1920 31338 5270
mp 31261 5270 31339
intro 31340
gen 31341
mp 1922 5270 31342
intro 31343
dne 31344
intro 31345
mp 1930 5270 5270
intro 31347
intro 31348
mp 1932 5270 31349
intro 31350
dne 31351
mp 1930 31346 31352
intro 31353
mp 1923 5270 5270
intro 31355
intro 31356
mp 1932 5270 31357
intro 31358
dne 31359
mp 1923 31354 31360
intro 31361
mp 1933 5270 5270
intro 31363
intro 31364
mp 1935 5270 31365
intro 31366
dne 31367
mp 1933 31362 31368
intro 31369
mp 1901 5270 5270
intro 31371
intro 31372
mp 1935 5270 31373
intro 31374
dne 31375
mp 1901 31370 31376
intro 31377
mp 1936 5270 5270
intro 31379
intro 31380
mp 1938 5270 31381
intro 31382
dne 31383
mp 1936 31378 31384
intro 31385
mp 1900 5270 5270
intro 31387
intro 31388
mp 1938 5270 31389
intro 31390
dne 31391
mp 1900 31386 31392
intro 31393
mp 1939 31394 5270
intro 31395
intro 31396
gen 31397
gen 31398
gen 31399
gen 31400
gen 31401
mp 1946 31260 31402
intro 31403
imp 1831 89
all 31405
imp 1097 1993
all 31407
all 31408
imp 31409 1173
imp 31410 89
imp 31411 89
imp 303 31412
imp 31413 89
imp 31414 89
all 31415
imp 31416 89
imp 31417 89
all 31418
imp 31419 89
imp 31420 89
all 31421
imp 31422 89
spec 1572 142 5270
spec 31423 5 31424
imp 3066 89
all 31426
imp 1097 2735
all 31428
all 31429
imp 31430 1173
imp 31431 89
imp 31432 89
imp 303 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
imp 31438 89
all 31439
imp 31440 89
imp 31441 89
all 31442
imp 31443 89
spec 1572 350 5270
spec 31444 142 31445
= 28421 350
imp 31447 89
all 31448
imp 31449 89
= 28421 2620
imp 31451 89
all 31452
imp 31453 89
* 28584 1
= 31455 163
imp 31456 89
all 31457
imp 31458 89
imp 31459 5135
imp 1390 31460
* 161 1
= 31462 2429
imp 31463 89
all 31464
imp 31465 89
imp 31466 1577
imp 390 31467
all 31468
spec 1796 5 5270
spec 31469 476 31470
spec 31461 17 31471
subst 26686 11595 142 5270 26691
subst 12915 11595 0 26689 31473
mp 1976 5270 31474
intro 31475
mp 1501 31472 31476
= 31455 5
imp 31478 89
all 31479
imp 31480 89
subst 31481 142 11595 31473 5270
mp 31454 31477 31482
mp 23502 5270 31483
intro 31484
= 28421 5
imp 31486 89
all 31487
imp 31488 89
= 31455 17
imp 31490 89
all 31491
imp 31492 89
imp 1577 31481
imp 31493 31494
* 28753 1
= 31496 17
imp 31497 89
all 31498
imp 31499 89
= 31496 5
imp 31501 89
all 31502
imp 31503 89
imp 1577 31504
imp 31500 31505
all 31506
spec 1581 1583 5270
spec 31507 1 31508
spec 31495 142 31509
imp 17148 1993
all 31511
all 31512
s 28753
+ 31514 1
= 31515 17154
imp 31516 89
all 31517
imp 31518 89
+ 17159 28753
= 17 31520
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
imp 31519 31525
imp 31526 89
imp 31527 89
imp 31513 31528
imp 31529 89
imp 31530 89
imp 303 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31536 89
all 31537
imp 31538 89
imp 29800 2735
all 31540
all 31541
* 350 532
s 31543
+ 31544 1
= 31545 29806
imp 31546 89
all 31547
imp 31548 89
+ 29811 31543
= 17 31550
imp 31551 89
all 31552
imp 31553 89
imp 31554 89
imp 31549 31555
imp 31556 89
imp 31557 89
imp 31542 31558
imp 31559 89
imp 31560 89
imp 303 31561
imp 31562 89
imp 31563 89
all 31564
imp 31565 89
imp 31566 89
all 31567
imp 31568 89
imp 23671 31481
imp 31569 31570
imp 13190 31571
= 5935 324
imp 31573 89
all 31574
imp 31575 89
imp 3102 5107
all 31577
all 31578
= 541 3108
imp 31580 89
all 31581
imp 31582 89
+ 3113 142
= 17 31584
imp 31585 89
all 31586
imp 31587 89
imp 31588 89
imp 31583 31589
imp 31590 89
imp 31591 89
imp 31579 31592
imp 31593 89
imp 31594 89
imp 303 31595
imp 31596 89
imp 31597 89
all 31598
imp 31599 89
imp 31600 89
all 31601
imp 31602 89
imp 4475 5107
all 31604
all 31605
imp 31606 9402
imp 31607 89
imp 31608 89
imp 303 31609
imp 31610 89
imp 31611 89
all 31612
imp 31613 89
imp 31614 89
all 31615
imp 31616 89
imp 31617 1577
imp 31603 31618
imp 31576 31619
all 31620
imp 17641 5210
all 31622
all 31623
= 541 17647
imp 31625 89
all 31626
imp 31627 89
+ 17652 142
= 17 31629
imp 31630 89
all 31631
imp 31632 89
imp 31633 89
imp 31628 31634
imp 31635 89
imp 31636 89
imp 31624 31637
imp 31638 89
imp 31639 89
imp 303 31640
imp 31641 89
imp 31642 89
all 31643
imp 31644 89
imp 31645 89
all 31646
imp 31647 89
imp 5224 1577
imp 31648 31649
imp 14579 31650
all 31651
all 31652
imp 13241 1768
imp 31654 89
imp 31655 89
imp 303 31656
imp 31657 89
imp 31658 89
all 31659
imp 31660 89
imp 31661 89
all 31662
imp 31663 89
imp 6319 1577
imp 31664 31665
imp 147 31666
all 31667
all 31668
all 31669
spec 1786 476 5270
spec 31670 348 31671
spec 31653 350 31672
spec 31621 1583 31673
spec 31572 1 31674
imp 6165 89
spec 30812 127 30813
mp 31676 31677 5270
mp 13186 31675 31678
imp 3790 1768
imp 31680 89
imp 31681 89
imp 303 31682
imp 31683 89
imp 31684 89
all 31685
imp 31686 89
imp 31687 89
all 31688
imp 31689 89
* 127 532
s 31691
+ 31692 1
= 31693 29806
imp 31694 89
all 31695
imp 31696 89
+ 29811 31691
= 17 31698
imp 31699 89
all 31700
imp 31701 89
imp 31702 89
imp 31697 31703
imp 31704 89
imp 31705 89
imp 31542 31706
imp 31707 89
imp 31708 89
imp 303 31709
imp 31710 89
imp 31711 89
all 31712
imp 31713 89
imp 31714 89
all 31715
imp 31716 89
imp 2749 31717
imp 1188 5107
all 31719
all 31720
* 127 478
s 31722
+ 31723 1
= 31724 1197
imp 31725 89
all 31726
imp 31727 89
+ 1202 31722
= 17 31729
imp 31730 89
all 31731
imp 31732 89
imp 31733 89
imp 31728 31734
imp 31735 89
imp 31736 89
imp 31721 31737
imp 31738 89
imp 31739 89
imp 303 31740
imp 31741 89
imp 31742 89
all 31743
imp 31744 89
imp 31745 89
all 31746
imp 31747 89
imp 21074 31748
all 31749
spec 1340 476 5270
spec 31750 127 31751
spec 31718 5 31752
mp 31690 31753 5270
mp 31539 31679 31754
mp 3066 31755 5270
mp 31489 31510 31756
imp 23671 2600
spec 31758 1 5270
mp 3066 31759 5270
mp 803 31757 31760
mp 31450 31485 31761
intro 31762
imp 2749 2008
spec 31764 5 5270
mp 31690 31765 5270
mp 31261 31763 31766
mp 89 5270 31767
intro 31768
gen 31769
mp 31427 31446 31770
intro 31771
dne 31772
mp 89 5270 31773
intro 31774
gen 31775
mp 31406 31425 31776
intro 31777
dne 31778
intro 31779
dne 31780
intro 31781
mp 1881 5270 31782
imp 3801 89
all 31784
spec 31444 17 31445
imp 1577 1395
imp 14794 31787
all 31788
spec 1581 5 5270
spec 31789 1 31790
spec 1579 142 31791
imp 3055 558
imp 31793 89
imp 31794 89
imp 303 31795
imp 31796 89
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 23660 520
imp 31804 89
imp 31805 89
imp 303 31806
imp 31807 89
imp 31808 89
all 31809
imp 31810 89
imp 31811 89
all 31812
imp 31813 89
imp 2749 395
imp 31814 31815
imp 6171 31816
= 5086 476
imp 31818 89
all 31819
imp 31820 89
imp 31606 4494
imp 31822 89
imp 31823 89
imp 303 31824
imp 31825 89
imp 31826 89
all 31827
imp 31828 89
imp 31829 89
all 31830
imp 31831 89
imp 13529 1577
imp 31832 31833
imp 31821 31834
all 31835
= 5189 127
imp 31837 89
all 31838
imp 31839 89
imp 4270 5210
all 31841
all 31842
imp 31843 4290
imp 31844 89
imp 31845 89
imp 303 31846
imp 31847 89
imp 31848 89
all 31849
imp 31850 89
imp 31851 89
all 31852
imp 31853 89
imp 31854 31649
imp 31840 31855
all 31856
all 31857
spec 31670 350 31671
spec 31858 127 31859
spec 31836 5 31860
spec 31817 1 31861
mp 6165 31862 5270
mp 31803 31863 5270
mp 3801 31864 5270
mp 1577 31792 31865
spec 801 17 5270
spec 31764 1 5270
mp 3801 31868 5270
mp 1917 31867 31869
intro 31870
mp 803 31866 31871
mp 27900 5270 31872
intro 31873
gen 31874
mp 31785 31786 31875
intro 31876
dne 31877
intro 31878
gen 31879
intro 31880
mp 1882 31783 31881
intro 31882
intro 31883
intro 31884
intro 31885
intro 31886
gen 31887
gen 31888
gen 31889
gen 31890
gen 31891
mp 1894 31404 31892
intro 31893
spec 696 1 5270
= 142 208
imp 31896 89
all 31897
spec 213 127 5270
mp 390 31899 5270
= 163 17
* 163 208
= 31902 235
* 161 208
* 127 208
= 31904 31905
= 161 127
imp 31906 31907
* 1717 208
= 31909 236
= 1717 5
imp 31910 31911
all 31912
spec 244 163 5270
spec 31913 17 31914
spec 31908 1 31915
= 31462 391
* 161 350
= 31918 1
* 2813 17
= 31920 1
spec 15570 17 15571
subst 31921 161 2615 31922 5270
= 1 31920
* 26522 17
= 31925 1
* 142 2610
= 31927 1
* 12320 142
spec 25858 142 25859
= 31918 12826
refl 26740
law 31932
subst 31931 163 12320 12341 31933
= 1 31918
* 142 70
= 31462 31936
spec 25845 5 25846
spec 31937 142 31938
subst 31935 26740 26731 31939 31933
subst 31928 26740 31929 31934 31940
subst 31928 31929 25800 31930 31941
* 142 13940
= 31943 1391
spec 15570 5 15571
refl 26751
law 31946
subst 31944 2429 21678 31945 31947
* 26522 1
* 142 1834
= 31949 31950
spec 25845 142 25846
spec 31951 5 31952
subst 31926 26751 26731 31948 31953
subst 31926 26731 25800 31942 31954
= 31920 1916
spec 15570 127 15571
refl 26716
law 31958
subst 31956 2492 12317 31957 31959
subst 31921 26728 25800 31955 31960
subst 31924 26716 25800 31961 31959
subst 31919 31929 25800 31930 31934
subst 31919 25800 26716 31962 31963
subst 31919 26716 2615 31923 31964
subst 31917 142 208 5270 31965
mp 31903 31916 31966
mp 31901 5270 31967
intro 31968
gen 31969
mp 31898 31900 31970
intro 31971
dne 31972
mp 1574 31895 31973
intro 31974
mp 698 5270 31975
intro 31976
gen 31977
mp 1791 5270 31978
intro 31979
dne 31980
intro 31981
intro 31982
gen 31983
gen 31984
gen 31985
mp 1797 31894 31986
intro 31987
spec 31444 1 31445
imp 1996 10632
imp 31990 89
imp 31991 89
imp 303 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
imp 31997 89
all 31998
imp 31999 89
= 25660 1849
imp 32001 89
all 32002
imp 32003 89
+ 1854 25658
= 17 32005
imp 32006 89
all 32007
imp 32008 89
imp 32009 89
imp 32004 32010
imp 32011 89
imp 32012 89
imp 1996 32013
imp 32014 89
imp 32015 89
imp 303 32016
imp 32017 89
imp 32018 89
all 32019
imp 32020 89
imp 32021 89
all 32022
imp 32023 89
* 304 142
s 32025
+ 32026 1
= 32027 544
imp 32028 89
all 32029
imp 32030 89
+ 549 32025
= 17 32032
imp 32033 89
all 32034
imp 32035 89
imp 32036 89
imp 32031 32037
imp 32038 89
imp 32039 89
imp 3661 32040
imp 32041 89
imp 32042 89
imp 303 32043
imp 32044 89
imp 32045 89
all 32046
imp 32047 89
imp 32048 89
all 32049
imp 32050 89
imp 3672 15819
imp 32051 32052
imp 21736 4628
imp 32054 89
imp 32055 89
imp 303 32056
imp 32057 89
imp 32058 89
all 32059
imp 32060 89
imp 32061 89
all 32062
imp 32063 89
imp 21747 119
imp 32064 32065
all 32066
imp 5213 1677
imp 32068 89
imp 32069 89
imp 303 32070
imp 32071 89
imp 32072 89
all 32073
imp 32074 89
imp 32075 89
all 32076
imp 32077 89
imp 5224 119
imp 32078 32079
all 32080
all 32081
spec 1693 476 5270
spec 32082 142 32083
spec 32067 391 32084
spec 32053 17 32085
imp 934 2735
all 32087
all 32088
= 32027 10685
imp 32090 89
all 32091
imp 32092 89
+ 10690 32025
= 17 32094
imp 32095 89
all 32096
imp 32097 89
imp 32098 89
imp 32093 32099
imp 32100 89
imp 32101 89
imp 32089 32102
imp 32103 89
imp 32104 89
imp 303 32105
imp 32106 89
imp 32107 89
all 32108
imp 32109 89
imp 32110 89
all 32111
imp 32112 89
+ 478 304
= 184 32114
imp 32115 89
all 32116
imp 32117 89
imp 32118 2735
all 32119
all 32120
s 7030
+ 32122 1
s 15005
* 32124 5
s 32125
= 32123 32126
imp 32127 89
all 32128
imp 32129 89
* 1 32126
+ 32131 7030
= 17 32132
imp 32133 89
all 32134
imp 32135 89
imp 32136 89
imp 32130 32137
imp 32138 89
imp 32139 89
imp 32121 32140
imp 32141 89
imp 32142 89
imp 303 32143
imp 32144 89
imp 32145 89
all 32146
imp 32147 89
imp 32148 89
all 32149
imp 32150 89
imp 2949 32151
imp 15122 5107
all 32153
all 32154
s 27447
+ 32156 1
= 32157 15128
imp 32158 89
all 32159
imp 32160 89
+ 15133 27447
= 17 32162
imp 32163 89
all 32164
imp 32165 89
imp 32166 89
imp 32161 32167
imp 32168 89
imp 32169 89
imp 32155 32170
imp 32171 89
imp 32172 89
imp 303 32173
imp 32174 89
imp 32175 89
all 32176
imp 32177 89
imp 32178 89
all 32179
imp 32180 89
imp 21074 32181
all 32182
= 5935 544
imp 32184 89
all 32185
imp 32186 89
+ 549 476
= 17 32188
imp 32189 89
all 32190
imp 32191 89
imp 32192 89
imp 32187 32193
imp 32194 89
imp 32195 89
imp 3055 32196
imp 32197 89
imp 32198 89
imp 303 32199
imp 32200 89
imp 32201 89
all 32202
imp 32203 89
imp 32204 89
all 32205
imp 32206 89
imp 25702 5210
all 32208
all 32209
imp 32210 25723
imp 32211 89
imp 32212 89
imp 303 32213
imp 32214 89
imp 32215 89
all 32216
imp 32217 89
imp 32218 89
all 32219
imp 32220 89
imp 21153 32221
all 32222
all 32223
imp 23671 32224
spec 21666 350 21667
spec 32225 127 32226
mp 32207 32227 5270
spec 32183 5 32228
spec 32152 1 32229
mp 31420 32230 5270
subst 32113 898 142 5270 32231
mp 32024 32086 32232
mp 32000 32233 5270
= 391 391
= 1391 2429
imp 32236 89
spec 32237 1 5270
mp 32235 32238 15823
intro 32239
subst 1838 391 17 32234 32240
mp 2455 5270 32241
intro 32242
gen 32243
mp 31422 31989 32244
intro 32245
dne 32246
mp 698 5270 32247
intro 32248
gen 32249
mp 146 5270 32250
intro 32251
dne 32252
intro 32253
intro 32254
intro 32255
gen 32256
gen 32257
gen 32258
gen 32259
gen 32260
mp 1787 31988 32261
intro 32262
imp 15212 1364
all 32264
all 32265
= 1719 15219
imp 32267 89
all 32268
imp 32269 89
+ 15224 1717
= 17 32271
imp 32272 89
all 32273
imp 32274 89
imp 32275 89
imp 32270 32276
imp 32277 89
imp 32278 89
imp 32266 32279
imp 32280 89
imp 32281 89
imp 303 32282
imp 32283 89
imp 32284 89
all 32285
imp 32286 89
imp 32287 89
all 32288
imp 32289 89
imp 21934 32290
all 32291
imp 1750 32292
all 32293
imp 23598 1614
imp 32295 89
imp 32296 89
imp 303 32297
imp 32298 89
imp 32299 89
all 32300
imp 32301 89
imp 32302 89
all 32303
imp 32304 89
imp 15253 344
all 32306
all 32307
= 21562 15260
imp 32309 89
all 32310
imp 32311 89
+ 15265 2492
= 17 32313
imp 32314 89
all 32315
imp 32316 89
imp 32317 89
imp 32312 32318
imp 32319 89
imp 32320 89
imp 32308 32321
imp 32322 89
imp 32323 89
imp 303 32324
imp 32325 89
imp 32326 89
all 32327
imp 32328 89
imp 32329 89
all 32330
imp 32331 89
imp 32305 32332
all 32333
ind 1750
+ 324 0
= 184 32336
imp 32337 89
all 32338
imp 32339 89
imp 32340 1364
all 32341
all 32342
* 18145 5
s 32344
= 349 32345
imp 32346 89
all 32347
imp 32348 89
* 1 32345
+ 32350 127
= 17 32351
imp 32352 89
all 32353
imp 32354 89
imp 32355 89
imp 32349 32356
imp 32357 89
imp 32358 89
imp 32343 32359
imp 32360 89
imp 32361 89
imp 303 32362
imp 32363 89
imp 32364 89
all 32365
imp 32366 89
imp 32367 89
all 32368
imp 32369 89
= 1 69
imp 23441 256
spec 1627 127 5270
spec 32372 1 32373
mp 32305 32374 5270
subst 258 1 51 32375 5756
spec 53 5 5270
subst 26833 51 1 32376 32377
refl 59
law 32379
subst 32371 59 5 32378 32380
imp 934 1364
all 32382
all 32383
imp 32384 15175
imp 32385 89
imp 32386 89
imp 303 32387
imp 32388 89
imp 32389 89
all 32390
imp 32391 89
imp 32392 89
all 32393
imp 32394 89
= 1 20148
refl 14445
law 32397
subst 32396 14445 17 15302 32398
subst 32395 17 14445 32399 5270
subst 32370 5 59 32381 32400
intro 32401
gen 32402
mp 32334 32335 32403
imp 15900 1817
all 32405
all 32406
imp 32407 15920
imp 32408 89
imp 32409 89
imp 303 32410
imp 32411 89
imp 32412 89
all 32413
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
= 5 21011
imp 32419 89
imp 3801 32420
imp 32421 89
imp 32422 89
all 32423
imp 32424 89
imp 32418 32425
imp 1188 1993
all 32427
all 32428
imp 32429 1641
imp 32430 89
imp 32431 89
imp 303 32432
imp 32433 89
imp 32434 89
all 32435
imp 32436 89
imp 32437 89
all 32438
imp 32439 89
= 5 19999
imp 32441 89
imp 2949 32442
imp 32443 89
imp 32444 89
all 32445
imp 32446 89
imp 32440 32447
all 32448
spec 1663 142 5270
spec 32449 5 32450
spec 32426 1 32451
mp 21934 32452 5270
+ 503 1847
= 184 32454
imp 32455 89
all 32456
imp 32457 89
imp 32458 1817
all 32459
all 32460
s 13354
+ 32462 1
+ 304 351
s 32464
* 32465 5
s 32466
= 32463 32467
imp 32468 89
all 32469
imp 32470 89
* 1 32467
+ 32472 13354
= 17 32473
imp 32474 89
all 32475
imp 32476 89
imp 32477 89
imp 32471 32478
imp 32479 89
imp 32480 89
imp 32461 32481
imp 32482 89
imp 32483 89
imp 303 32484
imp 32485 89
imp 32486 89
all 32487
imp 32488 89
imp 32489 89
all 32490
imp 32491 89
+ 532 542
= 184 32493
imp 32494 89
all 32495
imp 32496 89
imp 32497 1993
all 32498
all 32499
s 15208
* 32501 5
s 32502
= 349 32503
imp 32504 89
all 32505
imp 32506 89
* 1 32503
+ 32508 127
= 17 32509
imp 32510 89
all 32511
imp 32512 89
imp 32513 89
imp 32507 32514
imp 32515 89
imp 32516 89
imp 32500 32517
imp 32518 89
imp 32519 89
imp 303 32520
imp 32521 89
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
all 32526
imp 32527 89
* 391 350
* 2429 476
= 32530 1
* 127 12826
* 142 1583
= 32533 1391
subst 274 5 12826 5270 11346
refl 32532
law 32536
subst 32534 12826 5 32535 32537
* 1 1311
= 1 32533
= 32533 1
* 1653 350
spec 25831 350 25832
= 32530 21011
refl 32529
law 32545
subst 32544 391 1653 25837 32546
= 1 32530
spec 12328 350 25847
subst 32548 32529 32532 32549 32546
subst 32541 32529 32542 32547 32550
subst 32541 32542 32539 32543 32551
subst 32540 32532 32539 32552 32537
subst 32531 32542 32539 32543 32547
subst 32531 32539 32532 32553 32554
subst 32531 32532 163 32538 32555
imp 934 1993
all 32557
all 32558
* 32025 503
s 32560
+ 32561 1
= 32562 10685
imp 32563 89
all 32564
imp 32565 89
+ 10690 32560
= 17 32567
imp 32568 89
all 32569
imp 32570 89
imp 32571 89
imp 32566 32572
imp 32573 89
imp 32574 89
imp 32559 32575
imp 32576 89
imp 32577 89
imp 303 32578
imp 32579 89
imp 32580 89
all 32581
imp 32582 89
imp 32583 89
all 32584
imp 32585 89
+ 350 348
= 1 32587
= 32587 1
+ 350 15456
= 32590 1
+ 51 475
= 32592 673
refl 15515
law 32594
subst 32593 148 15453 15663 32595
spec 19482 17 19488
subst 32591 15515 15548 32596 32597
= 32587 1895
refl 15448
law 32600
subst 32599 183 14401 20160 32601
subst 32589 15512 15548 32598 32602
subst 32588 15448 15548 32603 32601
subst 15611 15548 15448 32604 15668
imp 3411 1817
all 32606
all 32607
= 25660 3418
imp 32609 89
all 32610
imp 32611 89
+ 3423 25658
= 17 32613
imp 32614 89
all 32615
imp 32616 89
imp 32617 89
imp 32612 32618
imp 32619 89
imp 32620 89
imp 32608 32621
imp 32622 89
imp 32623 89
imp 303 32624
imp 32625 89
imp 32626 89
all 32627
imp 32628 89
imp 32629 89
all 32630
imp 32631 89
imp 15405 1993
all 32633
all 32634
imp 32635 15424
imp 32636 89
imp 32637 89
imp 303 32638
imp 32639 89
imp 32640 89
all 32641
imp 32642 89
imp 32643 89
all 32644
imp 32645 89
s 12975
= 184 32647
imp 32648 89
all 32649
imp 32650 89
imp 32651 1993
all 32652
all 32653
s 28715
+ 32655 1
s 15330
* 32657 5
s 32658
= 32656 32659
imp 32660 89
all 32661
imp 32662 89
* 1 32659
+ 32664 28715
= 17 32665
imp 32666 89
all 32667
imp 32668 89
imp 32669 89
imp 32663 32670
imp 32671 89
imp 32672 89
imp 32654 32673
imp 32674 89
imp 32675 89
imp 303 32676
imp 32677 89
imp 32678 89
all 32679
imp 32680 89
imp 32681 89
all 32682
imp 32683 89
imp 32646 32684
imp 1188 2735
all 32686
all 32687
= 31693 1197
imp 32689 89
all 32690
imp 32691 89
+ 1202 31691
= 17 32693
imp 32694 89
all 32695
imp 32696 89
imp 32697 89
imp 32692 32698
imp 32699 89
imp 32700 89
imp 32688 32701
imp 32702 89
imp 32703 89
imp 303 32704
imp 32705 89
imp 32706 89
all 32707
imp 32708 89
imp 32709 89
all 32710
imp 32711 89
imp 31441 32712
all 32713
spec 1340 350 5270
spec 32714 148 32715
spec 32685 391 32716
= 32123 15410
imp 32718 89
all 32719
imp 32720 89
+ 15415 7030
= 17 32722
imp 32723 89
all 32724
imp 32725 89
imp 32726 89
imp 32721 32727
imp 32728 89
imp 32729 89
imp 32635 32730
imp 32731 89
imp 32732 89
imp 303 32733
imp 32734 89
imp 32735 89
all 32736
imp 32737 89
imp 32738 89
all 32739
imp 32740 89
imp 3801 32741
spec 32742 1 5270
mp 1831 32743 5270
mp 32632 32717 32744
subst 32586 4009 15448 32605 32745
subst 32528 32529 163 32556 32746
intro 32747
mp 21935 5270 5270
intro 32749
intro 32750
mp 21937 5270 32751
intro 32752
dne 32753
mp 21935 32748 32754
intro 32755
mp 1831 5270 5270
intro 32757
intro 32758
mp 21937 5270 32759
intro 32760
dne 32761
mp 1831 32756 32762
intro 32763
mp 21938 32764 5270
mp 32492 5270 32765
intro 32766
gen 32767
mp 21940 32453 32768
intro 32769
dne 32770
intro 32771
gen 32772
intro 32773
gen 32774
mp 32294 32404 32775
intro 32776
gen 32777
gen 32778
gen 32779
mp 1755 32263 32780
intro 32781
imp 21901 29695
imp 32783 89
imp 32784 89
imp 303 32785
imp 32786 89
imp 32787 89
all 32788
imp 32789 89
imp 32790 89
all 32791
imp 32792 89
imp 21912 119
imp 32793 32794
all 32795
all 32796
imp 1692 32797
all 32798
imp 21877 29725
imp 32800 89
imp 32801 89
imp 303 32802
imp 32803 89
imp 32804 89
all 32805
imp 32806 89
imp 32807 89
all 32808
imp 32809 89
imp 21888 119
imp 32810 32811
all 32812
all 32813
ind 1692
imp 32305 256
spec 1627 17 5270
spec 32816 1 32817
mp 21888 32818 5270
subst 258 1 51 32819 5756
spec 32816 5 32817
mp 32810 32821 5270
subst 2507 51 1 32820 32822
intro 32823
intro 32824
gen 32825
gen 32826
mp 32814 32815 32827
= 17 3404
imp 32829 89
imp 1493 32830
imp 32831 89
imp 32832 89
all 32833
imp 17148 1364
all 32835
all 32836
imp 32837 17168
imp 32838 89
imp 32839 89
imp 303 32840
imp 32841 89
imp 32842 89
all 32843
imp 32844 89
imp 32845 89
all 32846
imp 32847 89
imp 1874 21936
imp 32849 89
imp 32850 89
all 32851
imp 32852 89
imp 32848 32853
imp 1188 1817
all 32855
all 32856
imp 32857 1641
imp 32858 89
imp 32859 89
imp 303 32860
imp 32861 89
imp 32862 89
all 32863
imp 32864 89
imp 32865 89
all 32866
imp 32867 89
imp 2052 32420
imp 32869 89
imp 32870 89
all 32871
imp 32872 89
imp 32868 32873
all 32874
spec 1663 127 5270
spec 32875 17 32876
spec 32854 5 32877
mp 32793 32878 5270
= 17 12826
imp 32880 89
imp 1874 32881
imp 32882 89
imp 32883 89
all 32884
imp 32837 29785
imp 32886 89
imp 32887 89
imp 303 32888
imp 32889 89
imp 32890 89
all 32891
imp 32892 89
imp 32893 89
all 32894
imp 32895 89
imp 29800 1817
all 32897
all 32898
imp 32899 29820
imp 32900 89
imp 32901 89
imp 303 32902
imp 32903 89
imp 32904 89
all 32905
imp 32906 89
imp 32907 89
all 32908
imp 32909 89
imp 3066 32420
imp 32911 89
imp 32912 89
all 32913
imp 32914 89
imp 32910 32915
spec 32449 127 32450
spec 32916 5 32917
mp 32896 32918 5270
= 20008 1
mp 32880 5270 5270
intro 32921
intro 32922
mp 32882 5270 32923
intro 32924
dne 32925
subst 1471 17 12826 32926 11118
= 20008 21011
imp 1846 4368
imp 32929 89
imp 32930 89
imp 303 32931
imp 32932 89
imp 32933 89
all 32934
imp 32935 89
imp 32936 89
all 32937
imp 32938 89
imp 3055 4344
imp 32940 89
imp 32941 89
imp 303 32942
imp 32943 89
imp 32944 89
all 32945
imp 32946 89
imp 32947 89
all 32948
imp 32949 89
imp 3066 2507
imp 32950 32951
imp 23660 4628
imp 32953 89
imp 32954 89
imp 303 32955
imp 32956 89
imp 32957 89
all 32958
imp 32959 89
imp 32960 89
all 32961
imp 32962 89
imp 23671 119
imp 32963 32964
all 32965
spec 32966 5 5270
spec 32952 1 32967
= 127 1230
imp 32969 89
imp 32939 32970
mp 32939 5270 5270
intro 32972
intro 32973
mp 32971 5270 32974
intro 32975
dne 32976
mp 32939 32968 32977
mp 1874 5270 5270
intro 32979
intro 32980
mp 32882 5270 32981
intro 32982
dne 32983
mp 1874 32978 32984
subst 32928 5 1 32985 21522
subst 32920 12826 17 32927 32986
mp 32969 5270 5270
intro 32988
intro 32989
mp 32971 5270 32990
intro 32991
dne 32992
subst 8077 1230 17 32987 32993
mp 22335 5270 32994
intro 32995
gen 32996
mp 32885 32919 32997
intro 32998
dne 32999
mp 37 5270 33000
intro 33001
gen 33002
mp 32834 32879 33003
intro 33004
dne 33005
intro 33006
intro 33007
gen 33008
gen 33009
intro 33010
gen 33011
mp 32799 32828 33012
gen 33013
mp 1694 32782 33014
intro 33015
imp 32834 89
= 127 12826
imp 33018 89
imp 1874 33019
imp 33020 89
imp 33021 89
all 33022
imp 33023 89
= 142 21011
imp 33025 89
imp 3066 33026
imp 33027 89
imp 33028 89
all 33029
imp 33030 89
spec 33029 1 5270
= 476 1356
imp 33033 89
all 33034
imp 33035 89
imp 33036 89
imp 1355 33037
imp 33038 89
imp 29965 33039
imp 573 33040
all 33041
all 33042
imp 33043 29989
imp 33044 89
imp 33045 89
imp 29958 33046
imp 33047 89
imp 33048 89
all 33049
imp 33050 89
spec 1872 17 5270
= 327 30014
imp 33053 89
all 33054
imp 33055 89
+ 30019 325
= 350 33057
imp 33058 89
all 33059
imp 33060 89
imp 33061 89
imp 33056 33062
imp 33063 89
imp 1159 33064
imp 308 33065
all 33066
all 33067
imp 33068 29928
imp 33069 89
imp 33070 89
imp 30012 33071
imp 33072 89
spec 33049 5 5270
= 1351 30058
imp 33075 89
all 33076
imp 33077 89
+ 30063 1349
= 476 33079
imp 33080 89
all 33081
imp 33082 89
imp 33083 89
imp 33078 33084
imp 33085 89
imp 30055 33086
imp 30042 33087
= 1804 30075
imp 33089 89
all 33090
imp 33091 89
+ 30080 1802
= 304 33093
imp 33094 89
all 33095
imp 33096 89
imp 33097 89
imp 33092 33098
imp 33099 89
imp 949 33100
imp 29800 33101
all 33102
spec 33103 5 5270
spec 33088 1 33104
mp 15900 33105 30112
mp 1159 33106 5270
intro 33107
intro 33108
gen 33109
gen 33110
mp 33068 5270 33111
mp 29927 33112 5270
intro 33113
mp 33070 30038 33114
intro 33115
mp 33073 33074 33116
intro 33117
mp 33051 33052 33118
intro 33119
mp 1874 5270 33120
= 1585 30131
imp 33122 89
all 33123
imp 33124 89
+ 30136 1583
= 127 33126
imp 33127 89
all 33128
imp 33129 89
imp 33130 89
imp 33125 33131
imp 33132 89
spec 30185 12826 30254
mp 30156 33134 5270
= 1280 30158
imp 33136 89
all 33137
imp 33138 89
+ 30163 1278
= 142 33140
imp 33141 89
all 33142
imp 33143 89
imp 33144 89
imp 33139 33145
imp 33146 89
imp 30271 33147
imp 22441 33148
imp 15900 33065
all 33150
spec 33151 142 5270
spec 33149 1 33152
mp 22437 33153 22458
mp 29927 33154 5270
mp 33133 33135 33155
mp 33018 33121 33156
intro 33157
mp 33021 33032 33158
intro 33159
mp 33031 5270 33160
intro 33161
gen 33162
mp 29929 29943 33163
intro 33164
dne 33165
intro 33166
mp 1642 5270 30307
intro 33168
dne 33169
mp 1640 33167 33170
intro 33171
mp 1310 5270 5270
intro 33173
intro 33174
mp 1642 5270 33175
intro 33176
dne 33177
mp 1310 33172 33178
intro 33179
mp 1643 5270 5270
intro 33181
intro 33182
mp 1645 5270 33183
intro 33184
dne 33185
mp 1643 33180 33186
intro 33187
mp 1645 5270 30331
intro 33189
dne 33190
mp 303 33188 33191
intro 33192
mp 1646 33193 5270
mp 33024 5270 33194
intro 33195
gen 33196
mp 1648 5270 33197
intro 33198
dne 33199
mp 33017 5270 33200
intro 33201
gen 33202
mp 1651 5270 33203
intro 33204
dne 33205
intro 33206
gen 33207
gen 33208
gen 33209
mp 1664 33016 33210
intro 33211
mp 1615 5270 30441
intro 33213
dne 33214
mp 1613 30438 33215
intro 33216
mp 1601 5270 5270
intro 33218
intro 33219
mp 1615 5270 33220
intro 33221
dne 33222
mp 1601 33217 33223
intro 33224
mp 1616 5270 5270
intro 33226
intro 33227
mp 1618 5270 33228
intro 33229
dne 33230
mp 1616 33225 33231
intro 33232
mp 1618 5270 30331
intro 33234
dne 33235
mp 303 33233 33236
intro 33237
mp 1619 33238 5270
mp 30356 5270 33239
intro 33240
gen 33241
mp 1621 5270 33242
intro 33243
dne 33244
mp 30355 5270 33245
intro 33246
gen 33247
mp 1624 5270 33248
intro 33249
dne 33250
intro 33251
gen 33252
gen 33253
mp 1628 33212 33254
intro 33255
= 12327 17
spec 29060 59 5270
* 350 69
= 33259 1
* 13940 5
= 33261 1
= 33261 64
refl 12326
law 33264
subst 33263 2429 127 5270 33265
subst 33262 391 17 5270 33266
= 1 33261
* 350 70
= 26585 33269
* 13962 1
* 476 59
= 33271 33272
all 33273
spec 86 142 5270
spec 33274 5 33275
spec 33270 1 33276
subst 33268 12326 12327 33277 33265
subst 33260 12326 17 33267 33278
mp 33257 33258 33279
intro 33280
mp 29062 5270 33281
intro 33282
gen 33283
mp 697 5270 33284
intro 33285
dne 33286
mp 14794 5270 33287
intro 33288
gen 33289
mp 697 5270 33290
intro 33291
dne 33292
intro 33293
intro 33294
gen 33295
gen 33296
gen 33297
mp 1582 33256 33298
intro 33299
imp 1652 89
all 33301
imp 33302 89
imp 1571 33303
all 33304
imp 1625 89
all 33306
imp 33307 89
ind 1571
spec 33306 51 5270
mp 1259 33310 20726
intro 33311
mp 33308 33309 33312
imp 21912 89
all 33314
imp 33315 89
spec 33314 1916 5270
s 20490
+ 33318 1
= 33319 15906
imp 33320 89
all 33321
imp 33322 89
+ 15911 20490
= 17 33324
imp 33325 89
all 33326
imp 33327 89
imp 33328 89
imp 33323 33329
imp 33330 89
imp 33331 89
imp 21901 33332
imp 33333 89
imp 33334 89
imp 303 33335
imp 33336 89
imp 33337 89
all 33338
imp 33339 89
imp 33340 89
all 33341
imp 33342 89
imp 378 33343
s 20021
+ 33345 1
= 33346 1197
imp 33347 89
all 33348
imp 33349 89
+ 1202 20021
= 17 33351
imp 33352 89
all 33353
imp 33354 89
imp 33355 89
imp 33350 33356
imp 33357 89
imp 33358 89
imp 21923 33359
imp 33360 89
imp 33361 89
imp 303 33362
imp 33363 89
imp 33364 89
all 33365
imp 33366 89
imp 33367 89
all 33368
imp 33369 89
imp 1708 33370
all 33371
spec 1340 17 5270
spec 33372 5 33373
spec 33344 1 33374
mp 1307 33375 5270
mp 1337 33317 33376
intro 33377
mp 33316 5270 33378
intro 33379
gen 33380
mp 1570 5270 33381
intro 33382
dne 33383
intro 33384
gen 33385
mp 33305 33313 33386
gen 33387
mp 1573 33300 33388
intro 33389
= 1426 142
imp 33391 89
imp 846 33392
imp 33393 89
imp 33394 89
all 33395
imp 33396 89
imp 33397 89
all 33398
imp 33399 89
imp 686 33400
spec 1438 5 5270
spec 33401 1 33402
mp 686 33403 23351
imp 14606 89
imp 14648 89
all 33406
imp 33407 89
spec 33406 1 5270
imp 1448 14648
imp 2506 14674
all 33411
imp 14137 14700
all 33413
all 33414
spec 1549 127 5270
spec 33415 17 33416
spec 33412 5 33417
spec 33410 1 33418
mp 1430 33419 5270
mp 1545 33409 33420
intro 33421
mp 33408 5270 33422
intro 33423
gen 33424
mp 1432 5270 33425
intro 33426
dne 33427
mp 33405 5270 33428
intro 33429
gen 33430
mp 1435 33404 33431
intro 33432
dne 33433
mp 1566 5270 33434
intro 33435
= 5 5
imp 206 33437
+ 59 17
= 33439 17
imp 33440 89
all 33441
imp 33442 89
imp 33443 89
imp 201 33444
imp 33445 89
imp 686 33446
imp 33447 89
imp 33438 33448
imp 33449 89
spec 1564 5 5270
intro 11346
mp 33438 5270 33452
dne 23303
intro 33454
mp 33447 33453 33455
intro 33456
mp 33450 33451 33457
intro 33458
mp 1566 5270 33459
intro 33460
mp 207 33436 33461
intro 33462
dne 33463
gen 33464
gen 33465
mp 1568 33390 33466
intro 33467
= 673 183
imp 33469 89
all 33470
imp 33471 89
imp 201 686
imp 33472 33473
spec 13482 208 13483
spec 33474 17 33475
spec 13490 1 13491
mp 112 33477 23346
mp 677 33476 33478
mp 846 33479 14484
mp 916 12390 33480
mp 12389 33481 12396
intro 33482
dne 33483
intro 33484
mp 1533 5270 33485
mp 846 5270 14484
spec 1536 5 5270
mp 1427 33488 14476
intro 33489
mp 1538 33487 33490
intro 33491
intro 33492
mp 1542 33486 33493
intro 33494
intro 33495
gen 33496
gen 33497
gen 33498
gen 33499
mp 1550 33468 33500
intro 33501
imp 2322 89
all 33503
imp 33504 89
imp 1477 1410
imp 33506 2168
imp 33507 89
imp 33508 89
all 33509
spec 1419 1 5270
spec 1418 5 33511
imp 3043 3823
imp 33513 89
imp 33514 89
all 33515
imp 33516 89
imp 33517 89
all 33518
imp 33519 89
spec 33518 1 5270
imp 3937 33509
imp 33522 89
spec 2320 5 5270
mp 3937 5270 5270
mp 33508 33525 5270
intro 33526
mp 33523 33524 33527
intro 33528
mp 2322 33521 33529
intro 33530
mp 33520 5270 33531
intro 33532
gen 33533
mp 33510 33512 33534
intro 33535
dne 33536
mp 33505 5270 33537
intro 33538
gen 33539
mp 14902 14903 33540
intro 33541
dne 33542
gen 33543
gen 33544
mp 1532 33502 33545
intro 33546
imp 27215 89
imp 14130 89
all 33549
imp 33550 89
spec 33549 5 5270
imp 1448 14635
imp 2506 14661
all 33554
imp 14137 14688
all 33556
all 33557
spec 1459 127 5270
spec 33558 17 33559
spec 33555 5 33560
spec 33553 1 33561
mp 1430 33562 5270
mp 1455 33552 33563
intro 33564
mp 33551 5270 33565
intro 33566
gen 33567
mp 1432 5270 33568
intro 33569
dne 33570
mp 33548 5270 33571
intro 33572
gen 33573
mp 1435 33404 33574
intro 33575
dne 33576
mp 1468 5270 33577
intro 33578
imp 206 429
* 5 0
+ 33581 1
= 33582 17
imp 33583 89
imp 425 33584
imp 33585 89
imp 33586 89
all 33587
imp 33588 89
imp 686 33589
imp 33590 89
imp 33580 33591
imp 33592 89
spec 1466 0 5270
mp 33580 5270 23593
mp 33590 33595 33455
intro 33596
mp 33593 33594 33597
intro 33598
mp 1468 5270 33599
intro 33600
mp 207 33579 33601
intro 33602
dne 33603
gen 33604
gen 33605
mp 1470 33547 33606
intro 33607
mp 1348 5270 33485
spec 1449 1 5270
mp 1430 33610 5270
intro 33611
intro 33612
mp 1452 33609 33613
intro 33614
intro 33615
gen 33616
gen 33617
gen 33618
gen 33619
mp 1460 33608 33620
intro 33621
spec 773 1 5270
mp 686 33623 5270
imp 27209 89
all 33625
imp 33626 89
imp 13117 89
all 33628
imp 33629 89
subst 274 5 208 5270 11346
= 7 183
imp 33632 89
all 33633
imp 33634 89
+ 2215 5
= 33636 142
imp 33637 89
all 33638
imp 33639 89
imp 33640 89
imp 33635 33641
imp 33642 89
imp 33643 89
all 33644
spec 751 1 5270
spec 750 17 33646
+ 10684 1
= 33648 350
imp 33649 89
imp 26890 33650
imp 33651 89
imp 33652 89
all 33653
imp 33654 89
imp 33655 89
all 33656
imp 33657 89
= 7 351
imp 33659 89
all 33660
imp 33661 89
+ 983 1
= 33663 476
imp 33664 89
imp 33662 33665
imp 33666 89
imp 33667 89
all 33668
imp 33669 89
imp 33670 89
all 33671
imp 33672 89
spec 33671 1 5270
imp 1001 33638
imp 33675 89
spec 33653 5 5270
mp 1001 5270 5270
mp 33637 33678 5270
intro 33679
mp 33676 33677 33680
intro 33681
mp 33655 33674 33682
intro 33683
mp 33673 5270 33684
intro 33685
gen 33686
mp 33639 5270 33687
intro 33688
dne 33689
intro 33690
mp 33640 5270 5270
intro 33692
intro 33693
mp 33642 5270 33694
intro 33695
dne 33696
mp 33640 33691 33697
intro 33698
mp 33635 5270 5270
intro 33700
intro 33701
mp 33642 5270 33702
intro 33703
dne 33704
mp 33635 33699 33705
intro 33706
mp 33643 33707 5270
mp 33658 5270 33708
intro 33709
gen 33710
mp 33645 33647 33711
intro 33712
dne 33713
subst 33630 208 5 33631 33714
mp 33627 5270 33715
intro 33716
gen 33717
mp 211 33624 33718
intro 33719
dne 33720
intro 33721
gen 33722
gen 33723
mp 1439 33622 33724
intro 33725
spec 228 0 13888
mp 1423 33727 5270
mp 112 33728 23346
intro 33729
gen 33730
mp 1425 33726 33731
intro 33732
= 25 51
imp 33734 89
all 33735
imp 33736 89
imp 33737 429
imp 21888 1380
imp 33739 89
imp 33740 89
all 33741
imp 33742 89
imp 1390 3199
imp 269 33744
imp 33745 89
imp 33743 33746
imp 33747 89
imp 33748 89
imp 23427 33749
imp 33750 89
imp 33751 89
imp 33738 33752
imp 33753 89
imp 33754 89
all 33755
imp 33756 89
imp 264 33757
imp 265 429
imp 33759 89
imp 33758 33760
imp 33761 89
spec 1416 0 5270
mp 264 5270 5270
intro 33764
dne 33765
intro 33766
mp 33758 5270 33767
mp 33759 33768 23593
intro 33769
mp 33762 33763 33770
intro 33771
mp 1418 5270 33772
intro 33773
imp 410 89
all 33775
spec 1414 1 5270
spec 1413 5 33777
imp 2170 89
all 33779
imp 33780 89
spec 33779 1 5270
mp 411 5270 23624
mp 280 5270 5270
intro 33784
dne 33785
intro 33786
mp 413 33783 33787
intro 33788
mp 416 33782 33789
intro 33790
mp 33781 5270 33791
intro 33792
gen 33793
mp 33776 33778 33794
intro 33795
dne 33796
mp 1418 5270 33797
intro 33798
mp 265 33774 33799
intro 33800
dne 33801
gen 33802
gen 33803
mp 1420 33733 33804
intro 33805
imp 3978 89
all 33807
imp 33808 89
spec 1414 5 5270
spec 33809 1 33810
imp 2120 89
all 33812
imp 33813 89
imp 2331 89
all 33815
imp 33816 89
spec 33815 5 5270
spec 2101 1 5270
mp 1407 33819 5270
intro 33820
mp 2103 33818 33821
intro 33822
mp 33817 5270 33823
intro 33824
gen 33825
mp 1409 5270 33826
intro 33827
dne 33828
mp 33814 5270 33829
intro 33830
gen 33831
mp 1412 33811 33832
intro 33833
dne 33834
gen 33835
gen 33836
mp 1415 33806 33837
intro 33838
imp 425 33809
all 33840
all 33841
= 7 6
imp 33843 89
all 33844
imp 33845 89
imp 33635 33809
imp 4682 89
all 33848
imp 33849 89
imp 425 33850
all 33851
spec 33852 208 5270
spec 33847 1 33853
spec 107 208 5270
mp 33846 33854 33855
gen 33856
intro 33857
all 33847
imp 33841 33859
all 33860
= 7 0
imp 33862 89
all 33863
imp 33864 89
imp 33865 1413
all 33866
ind 33841
imp 112 201
imp 657 33869
spec 23257 0 23258
spec 33870 1 33871
mp 33865 33872 5270
mp 112 33873 23346
mp 195 23252 33874
intro 33875
dne 33876
intro 33877
gen 33878
mp 33867 33868 33879
imp 284 89
imp 285 429
imp 23441 1495
imp 33883 89
imp 33884 89
all 33885
imp 33886 89
imp 33887 1504
imp 33888 89
imp 33889 89
imp 33882 33890
imp 33891 89
imp 33892 89
imp 23426 33893
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
spec 33807 0 5270
imp 284 429
= 64 5
imp 33901 89
imp 32305 33902
imp 33903 89
imp 33904 89
all 33905
imp 33906 89
imp 207 396
imp 389 33908
imp 33909 89
imp 33907 33910
imp 33911 89
imp 33912 89
imp 33580 33913
imp 33914 89
imp 33915 89
imp 33900 33916
imp 33917 89
spec 33896 1 5270
mp 33900 5270 23593
imp 21877 661
imp 33921 89
imp 33922 89
imp 303 33923
imp 33924 89
imp 33925 89
all 33926
imp 33927 89
imp 33928 89
all 33929
imp 33930 89
imp 56 89
imp 33931 33932
imp 33933 89
spec 33905 51 5270
spec 1259 17 5270
mp 33931 5270 33936
mp 56 33937 15599
intro 33938
mp 33934 33935 33939
intro 33940
mp 33907 5270 33941
mp 33909 33942 23625
intro 33943
mp 33912 33595 33944
intro 33945
mp 33915 33920 33946
intro 33947
mp 33918 33919 33948
intro 33949
mp 33898 33899 33950
intro 33951
mp 33809 5270 33952
intro 33953
imp 4887 89
all 33955
imp 33956 89
imp 4554 89
all 33958
imp 33959 89
imp 846 33960
spec 33961 1 5270
+ 290 1
= 33963 17
imp 33964 89
all 33965
imp 33966 89
= 7 290
imp 33968 89
all 33969
imp 33970 89
= 184 29999
imp 33972 89
all 33973
imp 33974 89
+ 29999 1
= 33976 5
imp 33977 89
all 33978
imp 33979 89
imp 33980 201
imp 33975 33981
s 55
spec 23257 33983 23258
spec 33982 5 33984
= 208 33983
= 6 1
imp 33987 201
spec 125 208 5270
spec 33988 33983 33989
= 1 290
= 290 1
spec 15 1 5270
spec 14 51 33993
= 1 14436
= 14436 1
s 17240
= 14444 208
refl 33997
law 33999
subst 33998 17240 1 17249 34000
addS 1 0
law 34002
subst 33996 33997 208 34001 34003
refl 3611
law 34005
subst 33995 3611 208 34004 34006
= 290 208
refl 33983
law 34009
subst 34008 55 1 15599 34010
subst 33992 208 3611 34007 34011
subst 33992 3611 673 33994 34012
subst 33991 33983 673 34013 34010
subst 33987 3611 673 33994 34007
subst 33987 673 33983 34014 34015
mp 33986 33990 34016
mp 33971 33985 34017
= 2502 17
imp 34019 89
all 34020
imp 34021 89
= 33963 2429
imp 34023 89
all 34024
imp 34025 89
= 33976 13940
imp 34027 89
all 34028
imp 34029 89
= 13941 5
imp 34031 89
all 34032
imp 34033 89
imp 34034 33980
imp 34030 34035
+ 30383 1
= 34037 17
imp 34038 89
all 34039
imp 34040 89
= 34037 5
imp 34042 89
all 34043
imp 34044 89
imp 123 34045
imp 34041 34046
all 34047
spec 140 33983 5270
spec 34048 391 34049
spec 34036 5 34050
= 33976 2397
imp 34052 89
all 34053
imp 34054 89
imp 123 34055
imp 682 34056
imp 1801 34057
= 33976 13962
imp 34059 89
all 34060
imp 34061 89
imp 123 34062
imp 682 34063
imp 2018 34064
all 34065
= 33976 163
imp 34067 89
all 34068
imp 34069 89
imp 123 34070
imp 682 34071
imp 389 34072
all 34073
all 34074
spec 1276 51 5270
spec 34075 127 34076
spec 34066 1 34077
spec 34058 1 34078
imp 1345 89
imp 4986 89
imp 34081 2501
spec 427 127 5270
spec 34082 51 34083
mp 34080 34084 5270
mp 1389 34079 34085
= 1391 0
mul0 127
law 34088
subst 34087 0 1 16173 34089
subst 2507 391 0 34090 26644
mp 285 5270 34091
intro 34092
mp 206 34093 23348
intro 34094
mp 8922 23347 34095
mp 686 34086 34096
spec 107 1 5270
mp 107 34097 34098
mp 34026 34051 34099
imp 15819 34034
spec 125 391 5270
spec 34101 5 34102
mp 392 34103 5270
mp 34022 34100 34104
mp 33967 34018 34105
mp 425 33962 34106
imp 2965 89
all 34108
imp 34109 89
imp 24419 89
all 34111
imp 34112 89
imp 24483 89
all 34114
imp 34115 89
= 348 0
imp 5090 34117
imp 2710 34117
imp 29800 5107
all 34120
all 34121
imp 34122 29820
imp 34123 89
imp 34124 89
imp 303 34125
imp 34126 89
imp 34127 89
all 34128
imp 34129 89
imp 34130 89
all 34131
imp 34132 89
imp 34133 2915
imp 34134 89
imp 34135 89
all 34136
imp 34137 89
imp 34138 24408
imp 34139 89
imp 34140 89
imp 34119 34141
imp 34142 89
imp 34143 89
imp 34118 34144
imp 34145 89
imp 34146 89
all 34147
imp 34148 89
spec 34114 183 5270
imp 2716 16058
imp 1976 16058
imp 17148 2735
all 34153
all 34154
imp 34155 17168
imp 34156 89
imp 34157 89
imp 303 34158
imp 34159 89
imp 34160 89
all 34161
imp 34162 89
imp 34163 89
all 34164
imp 34165 89
imp 34166 30631
imp 34167 89
imp 34168 89
all 34169
imp 34170 89
imp 2019 2762
imp 2698 34172
imp 34173 89
imp 34171 34174
imp 34175 89
imp 34176 89
imp 34152 34177
imp 34178 89
imp 34179 89
imp 34151 34180
imp 34181 89
spec 34147 5 5270
mp 2716 5270 5270
intro 34184
dne 34185
intro 34186
mp 34151 5270 34187
mp 1976 5270 5270
intro 34189
dne 34190
intro 34191
mp 34152 5270 34192
imp 15900 1993
all 34194
all 34195
= 32656 15906
imp 34197 89
all 34198
imp 34199 89
+ 15911 28715
= 17 34201
imp 34202 89
all 34203
imp 34204 89
imp 34205 89
imp 34200 34206
imp 34207 89
imp 34208 89
imp 34196 34209
imp 34210 89
imp 34211 89
imp 303 34212
imp 34213 89
imp 34214 89
all 34215
imp 34216 89
imp 34217 89
all 34218
imp 34219 89
* 21011 5
= 34221 142
imp 34222 89
imp 34220 34223
imp 34224 89
spec 34169 21011 5270
= 31693 17154
imp 34227 89
all 34228
imp 34229 89
+ 17159 31691
= 17 34231
imp 34232 89
all 34233
imp 34234 89
imp 34235 89
imp 34230 34236
imp 34237 89
imp 34238 89
imp 34155 34239
imp 34240 89
imp 34241 89
imp 303 34242
imp 34243 89
imp 34244 89
all 34245
imp 34246 89
imp 34247 89
all 34248
imp 34249 89
imp 2788 34250
spec 31750 17 31751
spec 34251 1 34252
mp 2052 34253 5270
mp 34220 5270 34254
* 1278 17
= 34256 1
* 476 64
* 304 11595
= 34259 1
= 34259 2757
refl 34258
law 34262
subst 34261 64 127 5270 34263
subst 34260 25658 142 5270 34264
* 1 1583
= 1 34259
* 1 13962
* 5 28391
= 34269 59
refl 34268
law 34271
subst 34270 13962 1583 28394 34272
spec 28267 5 28268
* 2020 5
* 13380 17
= 34276 1916
refl 34275
law 34278
subst 34277 2020 21011 28273 34279
= 1 34276
spec 28280 5 28286
subst 34281 34275 34258 34282 34279
subst 34260 34275 34221 34280 34283
subst 34260 34221 34268 34274 34284
subst 34260 34268 34266 34273 34285
subst 34267 34258 34266 34286 34263
subst 34257 34268 34266 34273 34274
subst 34257 34266 34258 34287 34288
subst 34257 34258 142 34265 34289
mp 34222 34255 34290
intro 34291
mp 34225 34226 34292
intro 34293
mp 34171 5270 34294
= 2757 0
subst 2256 127 0 5270 5354
mul0 476
law 34298
subst 34296 0 127 34297 34299
= 1 32025
refl 25658
law 34302
subst 34301 25658 142 5270 34303
subst 12915 25658 0 34300 34304
mp 1976 5270 34305
intro 34306
mp 390 16947 34307
intro 34308
intro 34309
mp 34173 34295 34310
intro 34311
mp 34176 34193 34312
intro 34313
mp 34179 34188 34314
intro 34315
mp 34182 34183 34316
intro 34317
mp 34149 34150 34318
intro 34319
intro 34320
mp 1379 5270 5270
intro 34322
intro 34323
mp 4664 5270 34324
intro 34325
dne 34326
mp 1379 34321 34327
intro 34328
mp 2052 5270 5270
intro 34330
intro 34331
mp 4664 5270 34332
intro 34333
dne 34334
mp 2052 34329 34335
intro 34336
mp 4665 34337 5270
mp 34116 5270 34338
intro 34339
gen 34340
mp 4667 5270 34341
intro 34342
dne 34343
intro 34344
mp 4670 5270 5270
intro 34346
intro 34347
mp 4672 5270 34348
intro 34349
dne 34350
mp 4670 34345 34351
intro 34352
mp 4668 5270 5270
intro 34354
intro 34355
mp 4672 5270 34356
intro 34357
dne 34358
mp 4668 34353 34359
intro 34360
mp 4673 5270 5270
intro 34362
intro 34363
mp 4675 5270 34364
intro 34365
dne 34366
mp 4673 34361 34367
intro 34368
mp 4675 5270 31129
intro 34370
dne 34371
mp 1348 34369 34372
intro 34373
mp 4676 5270 5270
intro 34375
intro 34376
mp 4678 5270 34377
intro 34378
dne 34379
mp 4676 34374 34380
intro 34381
mp 2037 5270 5270
intro 34383
intro 34384
mp 4678 5270 34385
intro 34386
dne 34387
mp 2037 34382 34388
intro 34389
mp 4679 34390 5270
mp 34113 5270 34391
intro 34392
gen 34393
mp 4681 5270 34394
intro 34395
dne 34396
mp 34110 5270 34397
intro 34398
gen 34399
mp 33849 34107 34400
intro 34401
dne 34402
mp 33957 5270 34403
intro 34404
gen 34405
mp 394 5270 34406
intro 34407
dne 34408
mp 33809 5270 34409
intro 34410
mp 396 33954 34411
intro 34412
dne 34413
mp 33809 5270 34414
intro 34415
mp 206 5270 5270
intro 34417
dne 34418
intro 34419
intro 34420
mp 33909 33942 34421
intro 34422
mp 33912 33595 34423
intro 34424
mp 33915 33920 34425
intro 34426
mp 33918 33919 34427
intro 34428
mp 33898 33899 34429
intro 34430
mp 33809 5270 34431
intro 34432
mp 207 34416 34433
intro 34434
dne 34435
mp 33809 5270 34436
intro 34437
imp 1050 251
imp 1389 34439
spec 21460 17 21461
spec 34440 51 34441
mp 389 34442 5270
mp 284 34443 5270
mp 21454 21455 34444
intro 34445
dne 34446
intro 34447
intro 34448
mp 33909 33942 34449
intro 34450
mp 33912 33595 34451
intro 34452
mp 33915 33920 34453
intro 34454
mp 33918 33919 34455
intro 34456
mp 33898 33899 34457
intro 34458
mp 33809 5270 34459
intro 34460
mp 33881 34438 34461
intro 34462
dne 34463
intro 34464
imp 1443 33960
spec 34466 1 5270
imp 136 201
imp 1152 34468
spec 23257 5 23258
spec 34469 17 34470
mp 425 34471 5270
= 349 6
imp 34473 89
all 34474
imp 34475 89
imp 34476 136
spec 708 5 5270
spec 34477 17 34478
mp 1001 34479 5270
mp 474 34472 34480
mp 846 34467 34481
intro 34482
gen 34483
mp 33852 34465 34484
intro 34485
gen 34486
intro 34487
gen 34488
mp 33861 33880 34489
mp 33842 33858 34490
gen 34491
mp 1415 33839 34492
intro 34493
s 3499
+ 34495 1
= 34496 15906
imp 34497 89
all 34498
imp 34499 89
+ 15911 3499
= 17 34501
imp 34502 89
all 34503
imp 34504 89
imp 34505 89
imp 34500 34506
imp 34507 89
imp 34508 89
imp 21901 34509
imp 34510 89
imp 34511 89
imp 303 34512
imp 34513 89
imp 34514 89
all 34515
imp 34516 89
imp 34517 89
all 34518
imp 34519 89
s 20751
+ 34521 1
= 34522 17154
imp 34523 89
all 34524
imp 34525 89
+ 17159 20751
= 17 34527
imp 34528 89
all 34529
imp 34530 89
imp 34531 89
imp 34526 34532
imp 34533 89
imp 34534 89
imp 32837 34535
imp 34536 89
imp 34537 89
imp 303 34538
imp 34539 89
imp 34540 89
all 34541
imp 34542 89
imp 34543 89
all 34544
imp 34545 89
= 7 808
imp 34547 89
all 34548
imp 34549 89
* 1 808
+ 34551 5
= 476 34552
imp 34553 89
all 34554
imp 34555 89
imp 34556 89
imp 34550 34557
imp 34558 89
imp 34559 323
imp 17148 34560
all 34561
all 34562
imp 34563 89
imp 34534 34564
imp 34565 89
imp 34566 89
all 34567
imp 34568 89
imp 34569 89
all 34570
imp 949 323
imp 29800 34572
all 34573
all 34574
imp 34575 89
imp 29819 34576
imp 34577 89
imp 34578 89
all 34579
imp 34580 89
imp 34581 89
all 34582
imp 34583 89
= 503 1105
imp 34585 89
all 34586
imp 34587 89
imp 34588 89
imp 1103 34589
imp 34590 89
imp 34591 323
imp 1097 34592
all 34593
all 34594
imp 34595 89
imp 1093 34596
imp 34597 89
imp 34598 89
all 34599
imp 34600 89
imp 34601 89
all 34602
imp 34603 89
all 34604
all 34605
spec 1128 5 5270
spec 34606 1 34607
spec 1126 348 34608
spec 34584 2615 34609
s 20776
+ 34611 1
= 34612 29806
imp 34613 89
all 34614
imp 34615 89
+ 29811 20776
= 17 34617
imp 34618 89
all 34619
imp 34620 89
imp 34621 89
imp 34616 34622
imp 34623 89
imp 34624 89
imp 32899 34625
imp 34626 89
imp 34627 89
imp 303 34628
imp 34629 89
imp 34630 89
all 34631
imp 34632 89
imp 34633 89
all 34634
imp 34635 89
imp 3102 1993
all 34637
all 34638
s 20910
+ 34640 1
= 34641 3108
imp 34642 89
all 34643
imp 34644 89
+ 3113 20910
= 17 34646
imp 34647 89
all 34648
imp 34649 89
imp 34650 89
imp 34645 34651
imp 34652 89
imp 34653 89
imp 34639 34654
imp 34655 89
imp 34656 89
imp 303 34657
imp 34658 89
imp 34659 89
all 34660
imp 34661 89
imp 34662 89
all 34663
imp 34664 89
= 127 296
imp 34666 89
all 34667
imp 34668 89
imp 34669 89
imp 294 34670
imp 34671 89
= 350 1809
imp 34673 89
all 34674
imp 34675 89
imp 34676 89
imp 1808 34677
imp 34678 89
imp 29936 34679
imp 29800 34680
all 34681
all 34682
= 127 34617
imp 34684 89
all 34685
imp 34686 89
imp 34687 89
imp 34616 34688
imp 34689 89
imp 34690 89
imp 34683 34691
imp 34692 89
imp 34693 89
imp 34672 34694
imp 34695 89
imp 34696 89
all 34697
imp 34698 89
spec 34663 5 5270
spec 34697 1 5270
= 247 30383
imp 34702 89
all 34703
imp 34704 89
+ 30388 51
= 142 34706
imp 34707 89
all 34708
imp 34709 89
imp 34710 89
imp 34705 34711
imp 34712 89
= 673 577
imp 34714 89
all 34715
imp 34716 89
s 5730
= 7 34718
imp 34719 89
all 34720
imp 34721 89
* 1 34718
+ 34723 5
= 350 34724
imp 34725 89
all 34726
imp 34727 89
imp 34728 89
imp 34722 34729
imp 34730 89
imp 34731 30380
imp 19404 34732
spec 34562 0 5270
spec 34733 51 34734
spec 677 350 5270
mp 34717 34735 34736
mp 34713 34737 5270
mp 303 5270 34738
= 5 304
imp 34740 89
* 328 350
s 34742
= 1351 34743
imp 34744 89
all 34745
imp 34746 89
* 1 34743
+ 34748 1349
= 476 34749
imp 34750 89
all 34751
imp 34752 89
imp 34753 89
imp 34747 34754
imp 34755 89
+ 328 1
= 34757 542
imp 34758 89
all 34759
imp 34760 89
+ 15786 1
= 34762 504
imp 34763 89
all 34764
imp 34765 89
* 15786 476
s 34767
= 7 34768
imp 34769 89
all 34770
imp 34771 89
* 1 34768
+ 34773 5
= 304 34774
imp 34775 89
all 34776
imp 34777 89
imp 34778 89
imp 34772 34779
imp 34780 89
* 15786 142
s 34782
= 7 34783
imp 34784 89
all 34785
imp 34786 89
* 1 34783
+ 34788 5
= 350 34789
imp 34790 89
all 34791
imp 34792 89
imp 34793 89
imp 34787 34794
imp 34795 89
imp 34781 34796
imp 34766 34797
imp 1112 34559
imp 3102 34799
all 34800
spec 34801 6 5270
spec 34798 21156 34802
= 34762 6
imp 34804 89
all 34805
imp 34806 89
imp 13893 34807
spec 190 6 5270
spec 34808 304 34809
mp 573 34810 5270
mp 34761 34803 34811
* 348 476
s 34813
= 7 34814
imp 34815 89
all 34816
imp 34817 89
* 1 34814
+ 34819 5
= 304 34820
imp 34821 89
all 34822
imp 34823 89
imp 34824 89
imp 34818 34825
imp 34826 89
= 1804 34768
imp 34828 89
all 34829
imp 34830 89
+ 34773 1802
= 304 34832
imp 34833 89
all 34834
imp 34835 89
imp 34836 89
imp 34831 34837
imp 34838 89
imp 34827 34839
imp 27446 34840
* 328 304
s 34842
= 1980 34843
imp 34844 89
all 34845
imp 34846 89
* 1 34843
+ 34848 1978
= 324 34849
imp 34850 89
all 34851
imp 34852 89
imp 34853 89
imp 34847 34854
imp 34855 89
imp 1112 34856
imp 536 34857
all 34858
spec 34859 5 5270
spec 34841 1 34860
mp 573 34861 5270
all 34801
imp 17641 1145
all 34864
all 34865
= 349 504
imp 34867 89
all 34868
imp 34869 89
imp 1039 34827
imp 34870 34871
imp 34866 34872
* 183 503
s 34874
= 7 34875
imp 34876 89
all 34877
imp 34878 89
* 1 34875
+ 34880 5
= 532 34881
imp 34882 89
all 34883
imp 34884 89
imp 34885 89
imp 34879 34886
imp 34887 89
imp 34888 1112
imp 17723 34889
all 34890
all 34891
imp 34559 1112
imp 3102 34893
imp 34892 34894
all 34895
* 183 532
s 34897
= 7 34898
imp 34899 89
all 34900
imp 34901 89
* 1 34898
+ 34903 5
= 478 34904
imp 34905 89
all 34906
imp 34907 89
imp 34908 89
imp 34902 34909
imp 34910 89
imp 34911 1144
imp 934 34912
all 34913
all 34914
imp 949 1144
imp 1152 34916
imp 34915 34917
all 34918
all 34919
* 183 478
s 34921
= 7 34922
imp 34923 89
all 34924
imp 34925 89
* 1 34922
+ 34927 5
= 2719 34928
imp 34929 89
all 34930
imp 34931 89
imp 34932 89
imp 34926 34933
imp 34934 89
= 532 942
imp 34936 89
all 34937
imp 34938 89
imp 34939 89
imp 940 34940
imp 34941 89
imp 34935 34942
imp 934 34943
all 34944
all 34945
= 324 1058
imp 34947 89
all 34948
imp 34949 89
imp 34950 89
imp 1056 34951
imp 34952 89
imp 34953 34888
imp 1152 34954
imp 34946 34955
all 34956
all 34957
all 34958
* 183 2719
s 34960
= 7 34961
imp 34962 89
all 34963
imp 34964 89
* 1 34961
+ 34966 5
= 4104 34967
imp 34968 89
all 34969
imp 34970 89
imp 34971 89
imp 34965 34972
imp 34973 89
imp 34974 949
imp 934 34975
all 34976
all 34977
imp 1159 34911
imp 1152 34979
imp 34978 34980
all 34981
all 34982
all 34983
all 34984
= 4133 1137
imp 34986 89
all 34987
imp 34988 89
imp 34989 89
imp 1135 34990
imp 34991 89
imp 34992 949
imp 934 34993
all 34994
all 34995
= 2719 942
imp 34997 89
all 34998
imp 34999 89
imp 35000 89
imp 940 35001
imp 35002 89
imp 1159 35003
imp 1152 35004
imp 34996 35005
all 35006
all 35007
all 35008
all 35009
all 35010
spec 1168 350 5270
spec 35011 142 35012
spec 34985 127 35013
spec 34959 17 35014
spec 34920 1847 35015
spec 34896 5 35016
spec 34873 1 35017
mp 34863 35018 5270
mp 17148 35019 5270
mp 323 35020 5270
mp 34559 34862 35021
mp 34756 34812 35022
intro 35023
= 25 324
imp 35025 89
all 35026
imp 35027 89
imp 2508 13893
imp 136 35029
spec 225 5 5270
spec 35030 304 35031
spec 34477 304 34478
mp 17148 35033 5270
mp 35028 35032 35034
mp 34741 35035 5270
mp 573 35024 35036
mp 1363 5270 35037
intro 35038
* 17 532
s 35040
+ 35041 1
* 21984 142
s 35043
= 35042 35044
imp 35045 89
all 35046
imp 35047 89
* 1 35044
+ 35049 35040
= 350 35050
imp 35051 89
all 35052
imp 35053 89
imp 35054 89
imp 35048 35055
imp 35056 89
subst 274 5 304 5270 11346
* 17645 142
s 35059
= 1804 35060
imp 35061 89
all 35062
imp 35063 89
* 1 35060
+ 35065 1802
= 350 35066
imp 35067 89
all 35068
imp 35069 89
imp 35070 89
imp 35064 35071
imp 35072 89
s 23719
= 7 35074
imp 35075 89
all 35076
imp 35077 89
* 1 35074
+ 35079 5
= 142 35080
imp 35081 89
all 35082
imp 35083 89
imp 35084 89
imp 35078 35085
imp 35086 89
= 4084 35074
imp 35088 89
all 35089
imp 35090 89
+ 35079 304
= 142 35092
imp 35093 89
all 35094
imp 35095 89
imp 35096 89
imp 35091 35097
imp 35098 89
= 6177 24095
imp 35100 89
all 35101
imp 35102 89
* 1 24095
+ 35104 324
= 350 35105
imp 35106 89
all 35107
imp 35108 89
imp 35109 89
imp 35103 35110
imp 35111 89
= 7 24095
imp 35113 89
all 35114
imp 35115 89
+ 35104 5
= 350 35117
imp 35118 89
all 35119
imp 35120 89
imp 35121 89
imp 35116 35122
imp 35123 89
imp 35124 12812
imp 35112 35125
s 23826
= 184 35127
imp 35128 89
all 35129
imp 35130 89
* 1 35127
+ 35132 17
= 476 35133
imp 35134 89
all 35135
imp 35136 89
imp 35137 89
imp 35131 35138
imp 35139 89
= 7 35127
imp 35141 89
all 35142
imp 35143 89
+ 35132 5
= 476 35145
imp 35146 89
all 35147
imp 35148 89
imp 35149 89
imp 35144 35150
imp 35151 89
imp 35152 119
imp 35140 35153
all 35154
= 184 34814
imp 35156 89
all 35157
imp 35158 89
+ 34819 17
= 304 35160
imp 35161 89
all 35162
imp 35163 89
imp 35164 89
imp 35159 35165
imp 35166 89
imp 34827 119
imp 35167 35168
all 35169
all 35170
= 324 885
imp 35172 89
all 35173
imp 35174 89
imp 35175 89
imp 883 35176
imp 35177 89
= 324 1032
imp 35179 89
all 35180
imp 35181 89
imp 35182 89
imp 1031 35183
imp 35184 89
imp 35185 119
imp 35178 35186
all 35187
all 35188
all 35189
spec 1045 127 5270
spec 35190 17 35191
spec 35171 304 35192
spec 35155 476 35193
spec 35126 1 35194
* 542 350
s 35196
= 4084 35197
imp 35198 89
all 35199
imp 35200 89
* 1 35197
+ 35202 304
= 476 35203
imp 35204 89
all 35205
imp 35206 89
imp 35207 89
imp 35201 35208
imp 35209 89
= 6177 542
imp 35211 89
all 35212
imp 35213 89
= 6381 504
imp 35215 89
all 35216
imp 35217 89
* 504 476
s 35219
= 7 35220
imp 35221 89
all 35222
imp 35223 89
* 1 35220
+ 35225 5
= 304 35226
imp 35227 89
all 35228
imp 35229 89
imp 35230 89
imp 35224 35231
imp 35232 89
imp 35233 35124
imp 35218 35234
spec 34801 304 5270
spec 35235 476 35236
spec 107 1847 5270
mp 35214 35237 35238
mp 35210 35239 5270
mp 35099 35195 35240
= 184 848
imp 35242 89
all 35243
imp 35244 89
* 1 848
+ 35246 17
= 350 35247
imp 35248 89
all 35249
imp 35250 89
imp 35251 89
imp 35245 35252
imp 35253 89
subst 35254 5 304 5270 5270
mp 35087 35241 35255
subst 35073 476 1 35256 5270
subst 35057 304 5 35058 35257
mp 1363 5270 35258
intro 35259
mp 34741 35039 35260
intro 35261
dne 35262
intro 35263
intro 35264
gen 35265
gen 35266
mp 32837 5270 35267
mp 34534 35268 5270
intro 35269
mp 34537 34739 35270
intro 35271
mp 34540 34701 35272
intro 35273
mp 34699 34700 35274
intro 35275
intro 35276
mp 34563 5270 5270
intro 35278
intro 35279
mp 34565 5270 35280
intro 35281
dne 35282
mp 34563 35277 35283
intro 35284
mp 34534 5270 5270
intro 35286
intro 35287
mp 34565 5270 35288
intro 35289
dne 35290
mp 34534 35285 35291
intro 35292
mp 34566 35293 5270
mp 34665 5270 35294
intro 35295
gen 35296
mp 34568 5270 35297
intro 35298
dne 35299
mp 34636 5270 35300
intro 35301
gen 35302
mp 34571 34610 35303
intro 35304
dne 35305
intro 35306
mp 1093 5270 5270
intro 35308
intro 35309
mp 1297 5270 35310
intro 35311
dne 35312
mp 1093 35307 35313
intro 35314
mp 1296 5270 5270
intro 35316
intro 35317
mp 1297 5270 35318
intro 35319
dne 35320
mp 1296 35315 35321
intro 35322
mp 1298 5270 5270
intro 35324
intro 35325
mp 1300 5270 35326
intro 35327
dne 35328
mp 1298 35323 35329
intro 35330
mp 1300 5270 30331
intro 35332
dne 35333
mp 303 35331 35334
intro 35335
mp 1301 35336 5270
mp 34546 5270 35337
intro 35338
gen 35339
mp 1303 5270 35340
intro 35341
dne 35342
mp 34520 5270 35343
intro 35344
gen 35345
mp 1306 5270 35346
intro 35347
dne 35348
intro 35349
gen 35350
gen 35351
gen 35352
mp 1341 34494 35353
intro 35354
+ 15990 1
= 35356 163
imp 35357 89
all 35358
imp 35359 89
= 1266 15990
imp 35361 89
all 35362
imp 35363 89
* 351 127
= 1719 35365
imp 35366 89
all 35367
imp 35368 89
+ 35365 1
= 35370 5
imp 35371 89
all 35372
imp 35373 89
= 1719 5
imp 35375 89
all 35376
imp 35377 89
imp 35374 35378
imp 35369 35379
= 32463 17
imp 35381 89
all 35382
imp 35383 89
= 32463 5
imp 35385 89
all 35386
imp 35387 89
imp 123 35388
imp 35384 35389
all 35390
s 163
spec 140 35392 5270
spec 35391 10684 35393
spec 35380 70 35394
+ 161 51
+ 35396 1
= 35397 15990
imp 35398 89
all 35399
imp 35400 89
= 1266 35396
imp 35402 89
all 35403
imp 35404 89
+ 1717 51
= 1719 35406
imp 35407 89
all 35408
imp 35409 89
+ 35406 1
= 35411 5
imp 35412 89
all 35413
imp 35414 89
imp 35415 35378
imp 35410 35416
+ 163 51
spec 35391 35418 35393
spec 35417 10684 35419
= 35392 35418
= 1265 1
imp 35422 35378
spec 125 35392 5270
spec 35423 35418 35424
+ 51 12320
= 1 35396
= 35396 1
+ 12320 51
+ 2615 1
+ 1 2615
= 35430 35431
spec 15 12320 5270
spec 35432 51 35433
= 35396 3611
refl 35418
law 35436
subst 35435 163 12320 12341 35437
subst 35428 35429 35426 35434 35438
subst 35427 35418 35426 35439 35437
s 12320
+ 2615 51
= 1 35442
= 35442 1
+ 12320 0
s 35445
+ 2615 0
s 35447
= 35448 208
add0 12320
law 35450
refl 35446
law 35452
subst 35449 35445 12320 35451 35453
addS 12320 0
law 35455
subst 35444 35446 35441 35454 35456
refl 35429
law 35458
subst 35443 35429 35441 35457 35459
= 1265 208
refl 35392
law 35462
subst 35461 163 12320 12341 35463
subst 35422 35441 35429 35460 35464
subst 35422 35429 35426 35434 35465
subst 35422 35426 35418 35440 35466
mp 35421 35425 35467
mp 35405 35420 35468
+ 161 17
+ 35470 1
= 35471 15990
imp 35472 89
all 35473
imp 35474 89
= 35397 35470
imp 35476 89
all 35477
imp 35478 89
+ 1717 127
= 35411 35480
imp 35481 89
all 35482
imp 35483 89
+ 35480 1
= 35485 5
imp 35486 89
all 35487
imp 35488 89
imp 35489 35415
imp 35484 35490
+ 13354 51
+ 35492 1
= 35493 17
imp 35494 89
all 35495
imp 35496 89
= 35493 5
imp 35498 89
all 35499
imp 35500 89
imp 123 35501
imp 35497 35502
all 35503
+ 163 5
spec 140 35418 5270
spec 35504 35505 35506
spec 35491 10684 35507
= 162 161
imp 35509 89
all 35510
imp 35511 89
= 14064 1717
imp 35513 89
all 35514
imp 35515 89
+ 1717 5
= 35411 35517
imp 35518 89
all 35519
imp 35520 89
imp 686 35521
imp 35516 35522
= 13355 13354
imp 35524 89
all 35525
imp 35526 89
+ 13354 17
+ 35528 1
= 35529 16969
imp 35530 89
all 35531
imp 35532 89
imp 123 35533
imp 35527 35534
all 35535
= 13365 127
imp 35537 89
all 35538
imp 35539 89
+ 16970 1
= 35541 150
imp 35542 89
all 35543
imp 35544 89
imp 123 35545
imp 35540 35546
all 35547
all 35548
spec 159 163 5270
spec 35549 163 35550
spec 35536 51 35551
spec 35523 5 35552
spec 107 163 5270
mp 35512 35553 35554
mp 682 35555 5270
mp 35479 35508 35556
= 35505 10684
= 35470 1
imp 35559 35489
spec 125 35505 5270
spec 35560 10684 35561
+ 5 12320
= 1 15990
= 15990 1
* 15456 5
* 15614 17
= 35567 1
+ 289 163
+ 23610 161
= 35570 1
+ 5 163
+ 17 161
= 35573 25
refl 35572
law 35575
subst 35574 163 12320 12341 35576
+ 1 161
= 35570 35578
spec 56 5 5270
refl 35569
law 35581
subst 35579 289 5 35580 35582
subst 35571 35572 35563 35577 35583
* 15614 1
+ 55 1391
= 35585 35586
spec 5456 127 5457
spec 35587 5 35588
subst 35568 35569 35563 35584 35589
= 15990 1916
= 1 15469
= 15469 1
= 23156 208
refl 20149
law 35595
subst 35594 20148 127 27238 35596
addS 127 0
law 35598
subst 35593 20149 348 35597 35599
refl 15467
law 35601
subst 35592 15467 348 35600 35602
subst 14292 15467 15456 15474 35603
refl 10684
law 35605
subst 35591 348 15456 35604 35606
subst 35565 35566 35563 35590 35607
subst 35564 10684 35563 35608 35606
+ 12320 5
spec 35432 5 35433
= 35470 42
refl 35505
law 35613
subst 35612 163 12320 12341 35614
subst 35559 35610 35563 35611 35615
subst 35559 35563 10684 35609 35616
mp 35558 35562 35617
mp 35475 35557 35618
mp 35401 35469 35619
mp 35364 35395 35620
= 35370 2429
imp 35622 89
all 35623
imp 35624 89
imp 136 35625
imp 4440 35626
* 577 17
+ 35628 1
= 35629 2397
imp 35630 89
all 35631
imp 35632 89
imp 123 35633
imp 6079 35634
all 35635
+ 23716 1
= 35637 163
imp 35638 89
all 35639
imp 35640 89
imp 123 35641
imp 14579 35642
all 35643
all 35644
spec 172 348 5270
spec 35645 17 35646
spec 35636 5 35647
spec 35627 1 35648
mp 1264 35649 5270
mp 123 35650 5270
mp 35360 35621 35651
intro 35652
intro 35653
intro 35654
gen 35655
gen 35656
gen 35657
gen 35658
mp 1277 35355 35659
intro 35660
= 51 296
imp 35662 89
all 35663
imp 35664 89
imp 35665 89
imp 294 35666
imp 35667 89
= 51 316
imp 35669 89
all 35670
imp 35671 89
imp 35672 89
imp 314 35673
imp 35674 89
s 21678
+ 35676 1
= 35677 330
imp 35678 89
all 35679
imp 35680 89
+ 335 21678
= 51 35682
imp 35683 89
all 35684
imp 35685 89
imp 35686 89
imp 35681 35687
imp 35688 89
imp 35675 35689
imp 657 35690
all 35691
all 35692
imp 35668 89
imp 35693 35694
imp 35695 89
imp 35696 89
imp 35668 35697
imp 35698 89
imp 35699 89
all 35700
imp 35701 89
spec 1257 51 5270
s 5398
= 247 35704
imp 35705 89
all 35706
imp 35707 89
* 1 35704
+ 35709 51
= 51 35710
imp 35711 89
all 35712
imp 35713 89
imp 35714 89
imp 35708 35715
imp 35716 89
* 183 51
s 35718
= 7 35719
imp 35720 89
all 35721
imp 35722 89
* 1 35719
+ 35724 5
= 51 35725
imp 35726 89
all 35727
imp 35728 89
imp 35729 89
imp 35723 35730
imp 35731 89
+ 35441 1
* 328 51
s 35734
= 35733 35735
imp 35736 89
all 35737
imp 35738 89
* 1 35735
+ 35740 12320
= 51 35741
imp 35742 89
all 35743
imp 35744 89
imp 35745 89
imp 35739 35746
imp 35747 89
imp 35732 35748
imp 657 35749
all 35750
all 35751
imp 35717 89
imp 35752 35753
imp 35754 89
imp 35755 89
imp 35717 35756
imp 35757 89
spec 35700 51 5270
+ 246 0
= 35760 35704
spec 35706 0 5270
= 35760 1
= 1 35704
= 35704 1
= 35704 208
refl 35704
law 35767
subst 35766 5398 51 5409 35768
subst 35765 246 5358 5500 35769
subst 35764 35704 5358 35770 35768
= 35760 17240
refl 35760
law 35773
subst 35772 246 5358 5500 35774
subst 35763 5470 5358 5474 35775
subst 35763 5358 35704 35771 35776
mp 35761 35762 35777
intro 35778
mp 35708 5270 35779
* 0 35704
+ 35781 51
= 51 35782
spec 35712 0 5270
= 1 35782
= 35782 1
+ 0 51
spec 3 51 5270
= 35782 3611
= 35781 1
* 0 5358
spec 49 5358 5270
= 35781 48
refl 35781
law 35794
subst 35793 35704 5358 35770 35795
subst 35790 35791 0 35792 35796
refl 35782
law 35798
subst 35789 35781 0 35797 35799
subst 35786 35787 51 35788 35800
subst 35785 35782 51 35801 35799
mp 35783 35784 35802
intro 35803
mp 35714 35780 35804
intro 35805
mp 35717 5270 35806
= 184 17
imp 35808 89
all 35809
imp 35810 89
spec 196 5 5270
= 2 17
imp 35813 89
all 35814
imp 35815 89
= 349 0
imp 35817 89
all 35818
imp 35819 89
imp 112 13893
imp 35820 35821
spec 30106 0 30107
spec 35822 5 35823
mp 657 35824 5270
spec 112 5 5270
mp 35816 35825 35826
mp 35811 35812 35827
intro 35828
dne 35829
intro 35830
intro 35831
gen 35832
gen 35833
mp 35752 5270 35834
mp 35717 35835 35806
intro 35836
mp 35755 35807 35837
intro 35838
mp 35758 35759 35839
intro 35840
mp 35702 35703 35841
intro 35842
gen 35843
mp 1260 35661 35844
intro 35845
imp 2200 89
all 35847
imp 35848 89
imp 1228 35849
all 35850
imp 2187 89
all 35852
imp 35853 89
ind 1228
spec 35852 51 5270
mp 672 35856 5270
intro 35857
mp 35854 35855 35858
imp 15931 89
all 35860
imp 35861 89
spec 35860 58 5270
s 35365
+ 35864 1
= 35865 15906
imp 35866 89
all 35867
imp 35868 89
+ 15911 35365
= 17 35870
imp 35871 89
all 35872
imp 35873 89
imp 35874 89
imp 35869 35875
imp 35876 89
imp 35877 89
imp 15903 35878
imp 35879 89
imp 35880 89
imp 303 35881
imp 35882 89
imp 35883 89
all 35884
imp 35885 89
imp 35886 89
all 35887
imp 35888 89
imp 2214 35889
spec 1224 5 5270
spec 35890 1 35891
mp 1184 35892 5270
mp 1222 35863 35893
intro 35894
mp 35862 5270 35895
intro 35896
gen 35897
mp 1227 5270 35898
intro 35899
dne 35900
intro 35901
gen 35902
mp 35851 35859 35903
mp 1229 35846 35904
intro 35905
* 351 142
s 35907
+ 35908 1
= 35909 15906
imp 35910 89
all 35911
imp 35912 89
+ 15911 35907
= 17 35914
imp 35915 89
all 35916
imp 35917 89
imp 35918 89
imp 35913 35919
imp 35920 89
imp 35921 89
imp 15903 35922
imp 35923 89
imp 35924 89
imp 303 35925
imp 35926 89
imp 35927 89
all 35928
imp 35929 89
imp 35930 89
all 35931
imp 35932 89
* 577 350
s 35934
+ 35935 1
= 35936 17154
imp 35937 89
all 35938
imp 35939 89
+ 17159 35934
= 17 35941
imp 35942 89
all 35943
imp 35944 89
imp 35945 89
imp 35940 35946
imp 35947 89
imp 35948 89
imp 17151 35949
imp 35950 89
imp 35951 89
imp 303 35952
imp 35953 89
imp 35954 89
all 35955
imp 35956 89
imp 35957 89
all 35958
imp 35959 89
imp 35948 34564
imp 35961 89
imp 35962 89
all 35963
imp 35964 89
imp 35965 89
all 35966
* 348 17
spec 34584 35968 34609
* 1847 476
s 35970
+ 35971 1
= 35972 29806
imp 35973 89
all 35974
imp 35975 89
+ 29811 35970
= 17 35977
imp 35978 89
all 35979
imp 35980 89
imp 35981 89
imp 35976 35982
imp 35983 89
imp 35984 89
imp 29803 35985
imp 35986 89
imp 35987 89
imp 303 35988
imp 35989 89
imp 35990 89
all 35991
imp 35992 89
imp 35993 89
all 35994
imp 35995 89
* 542 304
s 35997
+ 35998 1
= 35999 3108
imp 36000 89
all 36001
imp 36002 89
+ 3113 35997
= 17 36004
imp 36005 89
all 36006
imp 36007 89
imp 36008 89
imp 36003 36009
imp 36010 89
imp 36011 89
imp 3105 36012
imp 36013 89
imp 36014 89
imp 303 36015
imp 36016 89
imp 36017 89
all 36018
imp 36019 89
imp 36020 89
all 36021
imp 36022 89
= 350 490
imp 36024 89
all 36025
imp 36026 89
imp 36027 89
imp 489 36028
imp 36029 89
imp 29936 36030
imp 29800 36031
all 36032
all 36033
= 127 35977
imp 36035 89
all 36036
imp 36037 89
imp 36038 89
imp 35976 36039
imp 36040 89
imp 36041 89
imp 36034 36042
imp 36043 89
imp 36044 89
imp 34672 36045
imp 36046 89
imp 36047 89
all 36048
imp 36049 89
spec 36021 5 5270
spec 36048 1 5270
= 485 34743
imp 36053 89
all 36054
imp 36055 89
+ 34748 483
= 476 36057
imp 36058 89
all 36059
imp 36060 89
imp 36061 89
imp 36056 36062
imp 36063 89
spec 34798 58 34802
mp 34761 36065 34811
= 30056 34768
imp 36067 89
all 36068
imp 36069 89
+ 34773 10684
= 304 36071
imp 36072 89
all 36073
imp 36074 89
imp 36075 89
imp 36070 36076
imp 36077 89
imp 34827 36078
imp 27446 36079
= 485 34843
imp 36081 89
all 36082
imp 36083 89
+ 34848 483
= 324 36085
imp 36086 89
all 36087
imp 36088 89
imp 36089 89
imp 36084 36090
imp 36091 89
imp 1112 36092
imp 536 36093
all 36094
spec 36095 5 5270
spec 36080 1 36096
mp 573 36097 5270
mp 34559 36098 35021
mp 36064 36066 36099
intro 36100
mp 573 36101 35036
mp 497 5270 36102
intro 36103
* 6 17
s 36105
+ 36106 1
= 36107 35044
imp 36108 89
all 36109
imp 36110 89
+ 35049 36105
= 350 36112
imp 36113 89
all 36114
imp 36115 89
imp 36116 89
imp 36111 36117
imp 36118 89
+ 506 1
= 36120 35060
imp 36121 89
all 36122
imp 36123 89
+ 35065 505
= 350 36125
imp 36126 89
all 36127
imp 36128 89
imp 36129 89
imp 36124 36130
imp 36131 89
subst 36132 476 1 35256 5270
subst 36119 304 5 35058 36133
mp 497 5270 36134
intro 36135
mp 34741 36104 36136
intro 36137
dne 36138
intro 36139
intro 36140
gen 36141
gen 36142
mp 17151 5270 36143
mp 35948 36144 5270
intro 36145
mp 35951 34739 36146
intro 36147
mp 35954 36052 36148
intro 36149
mp 36050 36051 36150
intro 36151
intro 36152
mp 35961 5270 35280
intro 36154
dne 36155
mp 34563 36153 36156
intro 36157
mp 35948 5270 5270
intro 36159
intro 36160
mp 35961 5270 36161
intro 36162
dne 36163
mp 35948 36158 36164
intro 36165
mp 35962 36166 5270
mp 36023 5270 36167
intro 36168
gen 36169
mp 35964 5270 36170
intro 36171
dne 36172
mp 35996 5270 36173
intro 36174
gen 36175
mp 35967 35969 36176
intro 36177
dne 36178
intro 36179
mp 1174 5270 35310
intro 36181
dne 36182
mp 1093 36180 36183
intro 36184
mp 1172 5270 5270
intro 36186
intro 36187
mp 1174 5270 36188
intro 36189
dne 36190
mp 1172 36185 36191
intro 36192
mp 1175 5270 5270
intro 36194
intro 36195
mp 1177 5270 36196
intro 36197
dne 36198
mp 1175 36193 36199
intro 36200
mp 1177 5270 30331
intro 36202
dne 36203
mp 303 36201 36204
intro 36205
mp 1178 36206 5270
mp 35960 5270 36207
intro 36208
gen 36209
mp 1180 5270 36210
intro 36211
dne 36212
mp 35933 5270 36213
intro 36214
gen 36215
mp 1183 5270 36216
intro 36217
dne 36218
intro 36219
gen 36220
gen 36221
mp 1225 35906 36222
intro 36223
s 20004
= 7 36225
imp 36226 89
all 36227
imp 36228 89
* 1 36225
+ 36230 5
= 324 36231
imp 36232 89
all 36233
imp 36234 89
imp 36235 89
imp 36229 36236
imp 36237 89
imp 36238 89
all 36239
imp 1144 89
all 36241
imp 36242 89
= 532 316
imp 36244 89
all 36245
imp 36246 89
imp 36247 89
imp 314 36248
imp 36249 89
imp 36250 89
all 36251
imp 36252 89
all 36253
spec 771 476 5270
spec 36254 350 36255
spec 36243 5 36256
= 184 36225
imp 36258 89
all 36259
imp 36260 89
+ 36230 17
= 324 36262
imp 36263 89
all 36264
imp 36265 89
imp 36266 89
imp 36261 36267
imp 36268 89
* 540 324
s 36270
= 7 36271
imp 36272 89
all 36273
imp 36274 89
* 1 36271
+ 36276 5
= 503 36277
imp 36278 89
all 36279
imp 36280 89
imp 36281 89
imp 36275 36282
imp 36283 89
* 540 476
s 36285
= 184 36286
imp 36287 89
all 36288
imp 36289 89
* 1 36286
+ 36291 17
= 304 36292
imp 36293 89
all 36294
imp 36295 89
imp 36296 89
imp 36290 36297
imp 36298 89
= 7 36286
imp 36300 89
all 36301
imp 36302 89
+ 36291 5
= 304 36304
imp 36305 89
all 36306
imp 36307 89
imp 36308 89
imp 36303 36309
imp 36310 89
imp 36311 119
imp 36299 36312
* 351 304
s 36314
= 184 36315
imp 36316 89
all 36317
imp 36318 89
* 1 36315
+ 36320 17
= 324 36321
imp 36322 89
all 36323
imp 36324 89
imp 36325 89
imp 36319 36326
imp 36327 89
= 7 36315
imp 36329 89
all 36330
imp 36331 89
+ 36320 5
= 324 36333
imp 36334 89
all 36335
imp 36336 89
imp 36337 89
imp 36332 36338
imp 36339 89
imp 36340 119
imp 36328 36341
all 36342
* 348 324
s 36344
= 184 36345
imp 36346 89
all 36347
imp 36348 89
* 1 36345
+ 36350 17
= 503 36351
imp 36352 89
all 36353
imp 36354 89
imp 36355 89
imp 36349 36356
imp 36357 89
= 7 36345
imp 36359 89
all 36360
imp 36361 89
+ 36350 5
= 503 36363
imp 36364 89
all 36365
imp 36366 89
imp 36367 89
imp 36362 36368
imp 36369 89
imp 36370 119
imp 36358 36371
all 36372
all 36373
= 532 885
imp 36375 89
all 36376
imp 36377 89
imp 36378 89
imp 883 36379
imp 36380 89
= 532 1032
imp 36382 89
all 36383
imp 36384 89
imp 36385 89
imp 1031 36386
imp 36387 89
imp 36388 119
imp 36381 36389
all 36390
all 36391
all 36392
spec 1045 350 5270
spec 36393 142 36394
spec 36374 17 36395
spec 36343 1 36396
spec 36313 5 36397
imp 36284 36311
imp 14803 36399
imp 1097 34889
all 36401
spec 36402 17 5270
spec 36400 1 36403
mp 14739 36404 5270
mp 36238 36405 5270
mp 30055 36398 36406
mp 30227 36407 5270
subst 36284 1 5 36408 5270
mp 36269 5270 36409
intro 36410
gen 36411
mp 36240 36257 36412
intro 36413
dne 36414
intro 36415
intro 36416
intro 36417
gen 36418
gen 36419
gen 36420
gen 36421
gen 36422
gen 36423
gen 36424
mp 1169 36224 36425
intro 36426
imp 799 255
imp 686 36428
all 36429
+ 350 17
+ 36431 1
= 36432 5
imp 36433 89
all 36434
imp 36435 89
imp 36436 89
imp 36430 36437
imp 36438 89
imp 36439 89
imp 686 36440
imp 36441 89
imp 36442 89
all 36443
+ 4590 1
= 36445 5
imp 36446 89
all 36447
imp 36448 89
imp 36449 89
imp 723 36450
imp 36451 89
imp 36452 89
imp 686 36453
imp 36454 89
imp 36455 89
all 36456
imp 36457 89
spec 733 128 5270
spec 36458 5 36459
imp 1144 323
imp 308 36461
all 36462
all 36463
imp 36464 89
imp 1676 36465
imp 36466 89
imp 36467 89
all 36468
imp 36469 89
imp 36470 89
all 36471
imp 36472 89
imp 1112 1065
imp 1097 36474
all 36475
all 36476
imp 36477 89
all 36478
imp 5719 255
imp 686 36480
all 36481
imp 1144 1065
imp 308 36483
all 36484
all 36485
imp 36486 89
all 36487
imp 36488 89
imp 5009 36489
imp 36482 36490
imp 686 36491
imp 34888 1065
imp 934 36493
all 36494
all 36495
imp 36496 89
all 36497
imp 36498 89
imp 5170 36499
imp 723 36500
imp 686 36501
all 36502
= 478 942
imp 36504 89
all 36505
imp 36506 89
imp 36507 89
imp 940 36508
imp 36509 89
imp 36510 1065
imp 934 36511
all 36512
all 36513
imp 36514 89
all 36515
imp 36516 89
imp 6374 36517
imp 723 36518
imp 686 36519
all 36520
all 36521
spec 1078 142 5270
spec 36522 127 36523
spec 36503 17 36524
spec 36492 1 36525
mp 686 36526 5270
mp 36430 36527 5270
= 1895 36431
imp 36529 89
all 36530
imp 36531 89
= 1970 4590
imp 36533 89
all 36534
imp 36535 89
imp 36449 5009
imp 36536 36537
imp 123 5170
imp 6680 36539
all 36540
spec 140 142 5270
spec 36541 5713 36542
spec 36538 1 36543
= 5713 5713
spec 36530 5 5270
refl 5713
law 36547
mp 36545 36546 36548
intro 36549
mp 36532 36544 36550
mp 36436 36551 5270
mp 4986 36528 36552
imp 34888 323
imp 573 36554
all 36555
all 36556
imp 36557 89
imp 3484 36558
imp 36559 89
imp 36560 89
all 36561
imp 36562 89
imp 36563 89
all 36564
imp 36565 89
= 541 35864
imp 36567 89
all 36568
imp 36569 89
* 1 35864
+ 36571 142
= 5 36572
imp 36573 89
all 36574
imp 36575 89
imp 36576 89
imp 36570 36577
imp 36578 89
= 142 34552
imp 36580 89
all 36581
imp 36582 89
imp 36583 89
imp 34550 36584
imp 36585 89
= 127 34552
imp 36587 89
all 36588
imp 36589 89
imp 36590 89
imp 34550 36591
imp 36592 89
imp 36586 36593
imp 308 36594
all 36595
all 36596
imp 36597 89
imp 36579 36598
imp 36599 89
imp 36600 89
all 36601
imp 5719 273
imp 686 36603
all 36604
imp 27608 920
imp 686 36606
all 36607
* 577 142
s 36609
= 184 36610
imp 36611 89
all 36612
imp 36613 89
* 1 36610
+ 36615 17
= 5 36616
imp 36617 89
all 36618
imp 36619 89
imp 36620 89
imp 36614 36621
imp 36622 89
= 350 942
imp 36624 89
all 36625
imp 36626 89
imp 36627 89
imp 940 36628
imp 36629 89
imp 36630 956
imp 573 36631
all 36632
all 36633
imp 36634 89
imp 36623 36635
imp 36636 89
imp 36637 89
all 36638
imp 36639 89
imp 720 36640
imp 36608 36641
imp 916 36642
imp 720 803
imp 686 36644
all 36645
= 5 30220
imp 36647 89
all 36648
imp 36649 89
imp 36650 89
imp 30219 36651
imp 36652 89
= 476 1105
imp 36654 89
all 36655
imp 36656 89
imp 36657 89
imp 1103 36658
imp 36659 89
= 127 1105
imp 36661 89
all 36662
imp 36663 89
imp 36664 89
imp 1103 36665
imp 36666 89
imp 36660 36667
imp 934 36668
all 36669
all 36670
imp 36671 89
imp 36653 36672
imp 36673 89
imp 36674 89
all 36675
imp 36676 89
imp 799 36677
imp 36646 36678
imp 795 36679
all 36680
spec 972 1 5270
spec 971 5 36682
spec 36681 127 36683
spec 36643 17 36684
mp 682 36685 5270
mp 36605 36686 5270
= 36445 17
imp 36688 89
all 36689
imp 36690 89
= 128 4590
imp 36692 89
all 36693
imp 36694 89
+ 304 142
= 143 36696
imp 36697 89
all 36698
imp 36699 89
+ 36696 1
= 36701 5
imp 36702 89
all 36703
imp 36704 89
imp 36705 1050
imp 36700 36706
spec 23334 36431 23335
spec 36707 5 36708
= 20799 36431
spec 36693 350 5270
spec 8116 350 8117
mp 36710 36711 36712
intro 36713
mp 36695 36709 36714
mp 36691 36715 5270
mp 132 36687 36716
imp 34911 323
imp 1843 36718
all 36719
all 36720
imp 36721 89
imp 14854 36722
imp 36723 89
imp 36724 89
all 36725
imp 36726 89
imp 36727 89
all 36728
imp 36729 89
spec 36728 1 5270
imp 1144 36593
imp 308 36732
all 36733
all 36734
imp 36735 89
imp 36579 36736
imp 36737 89
spec 36561 17 5270
mp 36579 5270 5270
= 350 34820
imp 36741 89
all 36742
imp 36743 89
imp 36744 89
imp 34818 36745
imp 36746 89
= 142 34820
imp 36748 89
all 36749
imp 36750 89
imp 36751 89
imp 34818 36752
imp 36753 89
imp 36747 36754
imp 19037 36755
= 350 1105
imp 36757 89
all 36758
imp 36759 89
imp 36760 89
imp 1103 36761
imp 36762 89
imp 36660 36763
imp 1843 36764
all 36765
spec 36766 5 5270
spec 36756 1 36767
mp 308 36768 5270
* 348 503
s 36770
= 7 36771
imp 36772 89
all 36773
imp 36774 89
* 1 36771
+ 36776 5
= 532 36777
imp 36778 89
all 36779
imp 36780 89
imp 36781 89
imp 36775 36782
imp 36783 89
imp 36784 36747
imp 19037 36785
imp 34911 36660
imp 1843 36787
all 36788
spec 36789 5 5270
spec 36786 1 36790
mp 308 36791 5270
mp 1144 36792 5270
mp 36586 36769 36793
intro 36794
intro 36795
gen 36796
gen 36797
mp 36735 36740 36798
intro 36799
mp 36738 36739 36800
intro 36801
mp 36563 36731 36802
intro 36803
intro 36804
mp 36597 5270 5270
intro 36806
intro 36807
mp 36599 5270 36808
intro 36809
dne 36810
mp 36597 36805 36811
intro 36812
intro 36740
intro 36814
mp 36599 5270 36815
intro 36816
dne 36817
mp 36579 36813 36818
intro 36819
mp 36600 36820 5270
mp 36730 5270 36821
intro 36822
gen 36823
mp 36602 36717 36824
intro 36825
dne 36826
mp 36566 5270 36827
intro 36828
gen 36829
mp 36479 36553 36830
intro 36831
dne 36832
intro 36833
mp 36436 5270 5270
intro 36835
intro 36836
mp 36438 5270 36837
intro 36838
dne 36839
mp 36436 36834 36840
intro 36841
mp 36430 5270 5270
intro 36843
intro 36844
mp 36438 5270 36845
intro 36846
dne 36847
mp 36430 36842 36848
intro 36849
mp 36439 5270 5270
intro 36851
intro 36852
mp 36441 5270 36853
intro 36854
dne 36855
mp 36439 36850 36856
intro 36857
mp 686 5270 5270
intro 36859
intro 36860
mp 36441 5270 36861
intro 36862
dne 36863
mp 686 36858 36864
intro 36865
mp 36442 36866 5270
mp 36473 5270 36867
intro 36868
gen 36869
mp 36444 36460 36870
intro 36871
dne 36872
gen 36873
gen 36874
gen 36875
gen 36876
mp 1129 36427 36877
intro 36878
imp 1112 36593
imp 2549 36880
all 36881
all 36882
imp 36883 89
all 36884
imp 36885 89
imp 720 36886
all 36887
spec 36887 5 5270
mp 26783 36889 26805
intro 36890
= 184 540
imp 36892 89
all 36893
imp 36894 89
imp 36895 36880
all 36896
all 36897
imp 36898 89
all 36899
imp 36900 89
imp 846 36901
imp 36887 36902
all 36903
imp 657 1066
all 36905
all 36906
imp 36907 89
all 36908
imp 36909 89
imp 35816 36910
ind 36887
= 0 316
imp 36913 89
all 36914
imp 36915 89
imp 36916 89
imp 314 36917
imp 36918 89
imp 34559 36919
imp 657 36920
all 36921
all 36922
spec 36908 0 5270
mp 36923 36924 35834
intro 36925
intro 36926
mp 36911 36912 36927
mp 720 5270 5270
imp 1144 956
imp 15782 36930
all 36931
all 36932
imp 36933 89
all 36934
imp 36935 89
imp 34827 89
all 36937
imp 1112 89
all 36939
imp 36940 89
= 503 316
imp 36942 89
all 36943
imp 36944 89
imp 36945 89
imp 314 36946
imp 36947 89
imp 36948 89
all 36949
imp 36950 89
all 36951
spec 771 350 5270
spec 36952 142 36953
spec 36941 5 36954
imp 34888 36667
imp 1188 36956
all 36957
all 36958
imp 36959 89
all 36960
imp 36961 89
* 540 350
s 36963
= 184 36964
imp 36965 89
all 36966
imp 36967 89
* 1 36964
+ 36969 17
= 5 36970
imp 36971 89
all 36972
imp 36973 89
imp 36974 89
imp 36968 36975
imp 36976 89
imp 36763 36667
imp 1097 36978
all 36979
all 36980
imp 36981 89
imp 36977 36982
imp 36983 89
imp 36984 89
all 36985
imp 5719 2600
imp 686 36987
all 36988
* 351 476
s 36990
= 184 36991
imp 36992 89
all 36993
imp 36994 89
* 1 36991
+ 36996 17
= 5 36997
imp 36998 89
all 36999
imp 37000 89
imp 37001 89
imp 36995 37002
imp 37003 89
= 476 1137
imp 37005 89
all 37006
imp 37007 89
imp 37008 89
imp 1135 37009
imp 37010 89
= 127 1137
imp 37012 89
all 37013
imp 37014 89
imp 37015 89
imp 1135 37016
imp 37017 89
imp 37011 37018
imp 308 37019
all 37020
all 37021
imp 37022 89
imp 37004 37023
imp 37024 89
imp 37025 89
all 37026
imp 37027 89
imp 5719 37028
imp 36989 37029
imp 9203 37030
imp 720 2982
imp 686 37032
all 37033
= 5 36262
imp 37035 89
all 37036
imp 37037 89
imp 37038 89
imp 36261 37039
imp 37040 89
= 304 34881
imp 37042 89
all 37043
imp 37044 89
imp 37045 89
imp 34879 37046
imp 37047 89
= 127 34881
imp 37049 89
all 37050
imp 37051 89
imp 37052 89
imp 34879 37053
imp 37054 89
imp 37048 37055
imp 934 37056
all 37057
all 37058
imp 37059 89
imp 37041 37060
imp 37061 89
imp 37062 89
all 37063
imp 37064 89
imp 27608 37065
imp 37034 37066
imp 9667 37067
all 37068
= 324 942
imp 37070 89
all 37071
imp 37072 89
imp 37073 89
imp 940 37074
imp 37075 89
imp 37076 956
imp 934 37077
all 37078
all 37079
imp 37080 89
imp 930 37081
imp 37082 89
imp 37083 89
all 37084
imp 37085 89
imp 720 37086
imp 923 37087
imp 916 37088
all 37089
all 37090
spec 972 5 5270
spec 37091 127 37092
spec 37069 17 37093
spec 37031 1 37094
mp 795 37095 5270
= 8 304
imp 37097 89
all 37098
imp 37099 89
imp 37100 2600
imp 686 37101
spec 37102 1 5270
mp 686 37103 5270
= 143 476
imp 37105 89
all 37106
imp 37107 89
imp 4986 123
imp 26881 37109
spec 140 1 5270
spec 139 127 37111
spec 37110 350 37112
mp 799 37113 5270
mp 37108 37114 5270
mp 27608 37104 37115
intro 37116
intro 37117
gen 37118
mp 806 37096 37119
= 2712 142
imp 37121 89
all 37122
imp 37123 89
imp 6374 123
imp 35028 37125
spec 139 476 37111
spec 37126 127 37127
* 540 304
s 37129
= 7 37130
imp 37131 89
all 37132
imp 37133 89
* 1 37130
+ 37135 5
= 324 37136
imp 37137 89
all 37138
imp 37139 89
imp 37140 89
imp 37134 37141
imp 37142 89
= 8 324
imp 37144 89
all 37145
imp 37146 89
imp 37143 37147
= 8 503
imp 37149 89
all 37150
imp 37151 89
imp 1144 37152
all 37153
= 8 532
imp 37155 89
all 37156
imp 37157 89
imp 36250 37158
all 37159
all 37160
spec 977 476 5270
spec 37161 350 37162
spec 37154 17 37163
spec 37148 1 37164
mp 34827 37165 5270
mp 37100 37128 37166
mp 37124 37167 5270
mp 799 37120 37168
imp 34911 37018
imp 15900 37170
all 37171
all 37172
imp 37173 89
all 37174
imp 37175 89
spec 37174 1 5270
imp 16933 89
= 349 304
imp 37179 89
all 37180
imp 37181 89
= 476 36363
imp 37183 89
all 37184
imp 37185 89
imp 37186 89
imp 36362 37187
imp 37188 89
= 142 36363
imp 37190 89
all 37191
imp 37192 89
imp 37193 89
imp 36362 37194
imp 37195 89
imp 37189 37196
imp 37182 37197
= 350 34881
imp 37199 89
all 37200
imp 37201 89
imp 37202 89
imp 34879 37203
imp 37204 89
imp 37048 37205
imp 573 37206
all 37207
spec 37208 5 5270
spec 37198 1 37209
mp 1097 37210 5270
* 348 532
s 37212
= 7 37213
imp 37214 89
all 37215
imp 37216 89
* 1 37213
+ 37218 5
= 478 37219
imp 37220 89
all 37221
imp 37222 89
imp 37223 89
imp 37217 37224
imp 37225 89
imp 37226 37189
imp 37182 37227
imp 34935 37048
imp 573 37229
all 37230
spec 37231 5 5270
spec 37228 1 37232
mp 1097 37233 5270
mp 34888 37234 5270
mp 36763 37211 37235
intro 37236
spec 35030 350 35031
spec 34477 350 34478
mp 1188 37239 5270
mp 5944 37238 37240
mp 37178 37241 5270
mp 1097 37237 37242
mp 36667 5270 37243
intro 37244
* 6 324
s 37246
= 184 37247
imp 37248 89
all 37249
imp 37250 89
* 1 37247
+ 37252 17
= 142 37253
imp 37254 89
all 37255
imp 37256 89
imp 37257 89
imp 37251 37258
imp 37259 89
subst 274 5 350 5270 11346
* 577 503
s 37262
= 7 37263
imp 37264 89
all 37265
imp 37266 89
* 1 37263
+ 37268 5
= 532 37269
imp 37270 89
all 37271
imp 37272 89
imp 37273 89
imp 37267 37274
imp 37275 89
* 1847 324
s 37277
= 7 37278
imp 37279 89
all 37280
imp 37281 89
* 1 37278
+ 37283 5
= 142 37284
imp 37285 89
all 37286
imp 37287 89
imp 37288 89
imp 37282 37289
imp 37290 89
= 541 37263
imp 37292 89
all 37293
imp 37294 89
+ 37268 142
= 532 37296
imp 37297 89
all 37298
imp 37299 89
imp 37300 89
imp 37295 37301
imp 37302 89
* 1847 532
s 37304
= 502 37305
imp 37306 89
all 37307
imp 37308 89
* 1 37305
+ 37310 350
= 478 37311
imp 37312 89
all 37313
imp 37314 89
imp 37315 89
imp 37309 37316
imp 37317 89
= 7 37305
imp 37319 89
all 37320
imp 37321 89
+ 37310 5
= 478 37323
imp 37324 89
all 37325
imp 37326 89
imp 37327 89
imp 37322 37328
imp 37329 89
imp 37330 8077
imp 37318 37331
* 542 478
s 37333
= 184 37334
imp 37335 89
all 37336
imp 37337 89
* 1 37334
+ 37339 17
= 2719 37340
imp 37341 89
all 37342
imp 37343 89
imp 37344 89
imp 37338 37345
imp 37346 89
= 7 37334
imp 37348 89
all 37349
imp 37350 89
+ 37339 5
= 2719 37352
imp 37353 89
all 37354
imp 37355 89
imp 37356 89
imp 37351 37357
imp 37358 89
imp 37359 119
imp 37347 37360
all 37361
* 348 2719
s 37363
= 184 37364
imp 37365 89
all 37366
imp 37367 89
* 1 37364
+ 37369 17
= 4104 37370
imp 37371 89
all 37372
imp 37373 89
imp 37374 89
imp 37368 37375
imp 37376 89
= 7 37364
imp 37378 89
all 37379
imp 37380 89
+ 37369 5
= 4104 37382
imp 37383 89
all 37384
imp 37385 89
imp 37386 89
imp 37381 37387
imp 37388 89
imp 37389 119
imp 37377 37390
all 37391
all 37392
= 4133 885
imp 37394 89
all 37395
imp 37396 89
imp 37397 89
imp 883 37398
imp 37399 89
= 4133 1032
imp 37401 89
all 37402
imp 37403 89
imp 37404 89
imp 1031 37405
imp 37406 89
imp 37407 119
imp 37400 37408
all 37409
all 37410
all 37411
spec 1045 503 5270
spec 37412 324 37413
spec 37393 350 37414
spec 37362 127 37415
spec 37332 1 37416
mp 37303 37417 5270
mp 37276 37418 5270
subst 37291 127 1 37419 5270
intro 37420
* 6 532
s 37422
= 184 37423
imp 37424 89
all 37425
imp 37426 89
* 1 37423
+ 37428 17
= 478 37429
imp 37430 89
all 37431
imp 37432 89
imp 37433 89
imp 37427 37434
imp 37435 89
subst 2983 350 5 37261 9723
subst 37436 5 350 37437 5270
mp 37276 37421 37438
subst 37260 350 5 37261 37439
mp 36667 5270 37440
intro 37441
mp 37178 37245 37442
intro 37443
dne 37444
intro 37445
intro 37446
gen 37447
gen 37448
mp 36959 37177 37449
intro 37450
intro 37451
mp 36981 5270 5270
intro 37453
intro 37454
mp 36983 5270 37455
intro 37456
dne 37457
mp 36981 37452 37458
intro 37459
mp 36977 5270 5270
intro 37461
intro 37462
mp 36983 5270 37463
intro 37464
dne 37465
mp 36977 37460 37466
intro 37467
mp 36984 37468 5270
mp 37176 5270 37469
intro 37470
gen 37471
mp 36986 37169 37472
intro 37473
dne 37474
mp 36962 5270 37475
intro 37476
gen 37477
mp 36938 36955 37478
intro 37479
dne 37480
mp 36936 5270 37481
intro 37482
gen 37483
mp 36885 36929 37484
intro 37485
dne 37486
intro 37487
= 25 183
imp 37489 89
all 37490
imp 37491 89
imp 201 123
imp 37492 37493
spec 139 208 37111
spec 37494 17 37495
spec 117 1 5270
mp 117 37496 37497
mp 846 37498 5270
mp 720 37488 37499
intro 37500
intro 37501
gen 37502
mp 36904 36928 37503
mp 36888 36891 37504
intro 37505
intro 37506
intro 37507
gen 37508
gen 37509
gen 37510
gen 37511
mp 1079 36879 37512
intro 37513
+ 893 5
= 37515 350
imp 37516 89
all 37517
imp 37518 89
imp 37519 89
imp 1031 37520
imp 37521 89
+ 893 17
= 37523 350
imp 37524 89
all 37525
imp 37526 89
imp 37527 89
imp 883 37528
imp 37529 89
= 349 36964
imp 37531 89
all 37532
imp 37533 89
* 36964 1
+ 37535 127
= 37536 476
imp 37537 89
all 37538
imp 37539 89
imp 37540 89
imp 37534 37541
imp 37542 89
= 7 36964
imp 37544 89
all 37545
imp 37546 89
+ 37535 5
= 37548 476
imp 37549 89
all 37550
imp 37551 89
imp 37552 89
imp 37547 37553
imp 37554 89
imp 37555 2507
imp 37543 37556
* 36991 1
+ 37558 17
= 37559 304
imp 37560 89
all 37561
imp 37562 89
imp 37563 89
imp 36995 37564
imp 37565 89
= 7 36991
imp 37567 89
all 37568
imp 37569 89
+ 37558 5
= 37571 304
imp 37572 89
all 37573
imp 37574 89
imp 37575 89
imp 37570 37576
imp 37577 89
imp 37578 119
imp 37566 37579
all 37580
= 1002 324
imp 37582 89
all 37583
imp 37584 89
imp 37585 89
imp 1001 37586
imp 37587 89
= 740 324
imp 37589 89
all 37590
imp 37591 89
imp 37592 89
imp 738 37593
imp 37594 89
imp 37595 119
imp 37588 37596
all 37597
all 37598
spec 1021 142 5270
spec 37599 309 37600
spec 37581 5 37601
spec 37557 1 37602
+ 36969 5
= 476 37604
imp 37605 89
all 37606
imp 37607 89
imp 37608 89
imp 37547 37609
imp 37610 89
imp 37611 37555
* 936 1
+ 37613 5
= 37614 304
imp 37615 89
all 37616
imp 37617 89
imp 37618 89
imp 940 37619
imp 37620 89
imp 949 37621
all 37622
= 324 316
imp 37624 89
all 37625
imp 37626 89
imp 37627 89
imp 314 37628
imp 37629 89
= 754 324
imp 37631 89
all 37632
imp 37633 89
imp 37634 89
imp 314 37635
imp 37636 89
imp 37630 37637
all 37638
all 37639
spec 1026 142 5270
spec 37640 127 37641
spec 37623 17 37642
spec 37612 5 37643
mp 892 37644 5270
mp 37530 37603 37645
spec 37612 1 37643
mp 1039 37647 5270
mp 37522 37646 37648
intro 37649
intro 37650
gen 37651
gen 37652
gen 37653
gen 37654
gen 37655
mp 1046 37514 37656
intro 37657
mp 314 5270 5270
intro 37659
intro 37660
mp 322 5270 37661
intro 37662
dne 37663
mp 314 5270 37664
mp 320 5270 5270
intro 37666
intro 37667
mp 322 5270 37668
intro 37669
dne 37670
spec 37525 1 5270
* 851 5
+ 37673 17
= 37674 1
subst 3044 142 316 5270 9246
= 37674 42
= 893 884
spec 66 310 5270
spec 37678 1 37679
refl 754
law 37681
subst 37677 753 315 37680 37682
subst 37675 316 142 37676 37683
mp 755 37672 37684
intro 37685
mp 37527 5270 37686
intro 37687
gen 37688
mp 319 37671 37689
intro 37690
dne 37691
mp 758 37665 37692
intro 37693
intro 37694
gen 37695
gen 37696
gen 37697
gen 37698
mp 1027 37658 37699
intro 37700
imp 988 89
all 37702
+ 983 17
= 984 37704
= 12961 3539
imp 37706 30662
spec 12969 17 12970
spec 37707 983 37708
+ 16008 142
= 37710 1
+ 29832 127
+ 16008 127
= 37712 37713
= 349 351
imp 37715 89
all 37716
imp 37717 89
= 541 577
imp 37719 89
all 37720
imp 37721 89
+ 352 127
= 37723 476
+ 29832 142
= 37725 476
imp 37726 219
imp 37724 37727
imp 37722 37728
= 502 1847
imp 37730 89
all 37731
imp 37732 89
+ 578 142
= 37734 304
* 577 1
+ 37736 350
= 37737 304
imp 37738 219
imp 37735 37739
imp 37733 37740
all 37741
= 5935 542
imp 37743 89
all 37744
imp 37745 89
+ 1848 350
= 37747 324
* 1847 1
+ 37749 17
= 37750 324
imp 37751 219
imp 37748 37752
imp 37746 37753
all 37754
all 37755
= 541 504
imp 37757 89
all 37758
imp 37759 89
+ 543 127
= 37761 503
* 542 1
+ 37763 17
= 37764 503
imp 37765 219
imp 37762 37766
imp 37760 37767
all 37768
all 37769
all 37770
all 27656
spec 996 350 5270
spec 37772 142 37773
spec 37771 17 37774
spec 37756 127 37775
spec 37742 1 37776
spec 37729 5 37777
mp 37718 37778 5270
mp 988 37779 5270
mp 985 37780 5270
mp 123 16139 37781
= 502 577
imp 37783 89
all 37784
imp 37785 89
= 37710 476
= 37712 476
imp 37788 720
imp 37787 37789
imp 37786 37790
= 5935 1847
imp 37792 89
all 37793
imp 37794 89
+ 578 350
= 37796 304
+ 37736 142
= 37798 304
imp 37799 219
imp 37797 37800
imp 37795 37801
all 37802
= 4084 542
imp 37804 89
all 37805
imp 37806 89
+ 1848 476
= 37808 324
imp 37809 37752
imp 37807 37810
all 37811
all 37812
spec 37771 127 37774
spec 37813 17 37814
spec 37803 5 37815
spec 37791 1 37816
mp 982 37817 5270
mp 985 37818 5270
mp 988 37819 5270
mp 219 37782 37820
subst 274 5 1 37821 11346
subst 258 1 5 37822 5756
refl 37704
law 37824
subst 37714 5 1 37823 37825
= 1 37723
refl 987
law 37828
subst 37827 987 350 5270 37829
subst 12853 987 37704 37826 37830
subst 37711 350 37704 37831 5270
mp 37705 37709 37832
mp 22335 5270 37833
intro 37834
gen 37835
mp 37703 5270 37836
intro 37837
dne 37838
mp 37 5270 37839
intro 37840
gen 37841
mp 1005 5270 37842
intro 37843
dne 37844
intro 37845
mp 1013 5270 5270
intro 37847
intro 37848
mp 1015 5270 37849
intro 37850
dne 37851
mp 1013 37846 37852
intro 37853
mp 738 5270 5270
intro 37855
intro 37856
mp 1015 5270 37857
intro 37858
dne 37859
mp 738 37854 37860
intro 37861
mp 1016 37862 5270
intro 37863
mp 1006 5270 5270
intro 37865
intro 37866
mp 1008 5270 37867
intro 37868
dne 37869
mp 1006 37864 37870
intro 37871
intro 33678
intro 37873
mp 1008 5270 37874
intro 37875
dne 37876
mp 1001 37872 37877
intro 37878
mp 1009 37879 5270
intro 37880
intro 37881
gen 37882
gen 37883
gen 37884
gen 37885
mp 1022 37701 37886
intro 37887
s 37710
+ 37889 1
= 37890 37710
imp 37891 89
all 37892
imp 37893 89
spec 196 984 5270
+ 37723 1
= 37896 37710
imp 37897 89
all 37898
imp 37899 89
= 37890 37723
imp 37901 89
all 37902
imp 37903 89
+ 30257 350
s 37905
+ 37906 1
+ 35628 142
= 37907 37908
imp 37909 89
all 37910
imp 37911 89
+ 37908 1
= 37913 5
imp 37914 89
all 37915
imp 37916 89
= 37907 5
imp 37918 89
all 37919
imp 37920 89
imp 37917 37921
imp 37912 37922
* 1847 142
+ 37924 476
s 37925
+ 37926 1
= 37927 17
imp 37928 89
all 37929
imp 37930 89
= 37927 5
imp 37932 89
all 37933
imp 37934 89
imp 123 37935
imp 37931 37936
all 37937
s 984
spec 140 37939 5270
spec 37938 987 37940
spec 37923 984 37941
+ 16008 351
+ 37943 1
= 37944 37723
imp 37945 89
all 37946
imp 37947 89
= 37890 37943
imp 37949 89
all 37950
imp 37951 89
+ 30257 577
= 37907 37953
imp 37954 89
all 37955
imp 37956 89
+ 37953 1
= 37958 5
imp 37959 89
all 37960
imp 37961 89
imp 37962 37921
imp 37957 37963
+ 983 540
spec 37938 37965 37940
spec 37964 987 37966
+ 16008 540
+ 37968 1
= 37969 37943
imp 37970 89
all 37971
imp 37972 89
= 37890 37968
imp 37974 89
all 37975
imp 37976 89
+ 30257 351
= 37907 37978
imp 37979 89
all 37980
imp 37981 89
+ 37978 1
= 37983 5
imp 37984 89
all 37985
imp 37986 89
imp 37987 37921
imp 37982 37988
+ 983 348
spec 37938 37990 37940
spec 37989 37965 37991
= 37939 37990
= 37889 1
imp 37994 37921
spec 125 37939 5270
spec 37995 37990 37996
= 1 37968
addS 983 127
law 37999
refl 37990
law 38001
subst 37998 37990 37939 38000 38002
mp 37993 37997 38003
mp 37977 37992 38004
+ 16008 1
= 38006 16008
imp 38007 89
all 38008
imp 38009 89
+ 30257 1
= 38011 30257
imp 38012 89
all 38013
imp 38014 89
+ 30257 5
= 37983 38016
imp 38017 89
all 38018
imp 38019 89
imp 5934 38020
imp 38015 38021
+ 37924 1
= 38023 37924
imp 38024 89
all 38025
imp 38026 89
+ 37924 17
+ 38028 1
+ 37924 5
= 38029 38030
imp 38031 89
all 38032
imp 38033 89
imp 123 38034
imp 38027 38035
all 38036
+ 35196 1
= 38038 127
imp 38039 89
all 38040
imp 38041 89
+ 35196 17
+ 38043 1
= 38044 150
imp 38045 89
all 38046
imp 38047 89
imp 123 38048
imp 38042 38049
all 38050
all 38051
spec 159 983 5270
spec 38052 983 38053
spec 38037 348 38054
spec 38022 540 38055
spec 107 983 5270
mp 38010 38056 38057
mp 982 38058 5270
mp 37973 38005 38059
mp 37952 37967 38060
+ 352 1
= 38062 37723
imp 38063 89
all 38064
imp 38065 89
= 37944 352
imp 38067 89
all 38068
imp 38069 89
= 37958 35628
imp 38071 89
all 38072
imp 38073 89
= 35629 5
imp 38075 89
all 38076
imp 38077 89
imp 38078 37962
imp 38074 38079
+ 37924 1847
+ 38081 1
= 38082 17
imp 38083 89
all 38084
imp 38085 89
= 38082 5
imp 38087 89
all 38088
imp 38089 89
imp 123 38090
imp 38086 38091
all 38092
spec 140 37965 5270
spec 38093 986 38094
spec 38080 987 38095
* 351 183
+ 38097 1
= 38098 352
imp 38099 89
all 38100
imp 38101 89
= 37944 38097
imp 38103 89
all 38104
imp 38105 89
* 577 348
= 37958 38107
imp 38108 89
all 38109
imp 38110 89
+ 38107 1
= 38112 5
imp 38113 89
all 38114
imp 38115 89
imp 38116 37962
imp 38111 38117
* 540 6
spec 38093 38119 38094
spec 38118 986 38120
= 37965 38119
= 37943 1
imp 38123 37962
spec 125 37965 5270
spec 38124 38119 38125
= 1 38097
mulS 540 5
law 38128
refl 38119
law 38130
subst 38127 38119 37965 38129 38131
mp 38122 38126 38132
mp 38106 38121 38133
= 38112 578
imp 38135 89
all 38136
imp 38137 89
imp 13893 38138
imp 22441 38139
= 4084 1847
imp 38141 89
all 38142
imp 38143 89
= 35637 1848
imp 38145 89
all 38146
imp 38147 89
imp 123 38148
imp 38144 38149
all 38150
= 6177 127
imp 38152 89
all 38153
imp 38154 89
* 542 17
+ 38156 1
= 38157 163
imp 38158 89
all 38159
imp 38160 89
imp 123 38161
imp 38155 38162
all 38163
all 38164
spec 172 540 5270
spec 38165 540 38166
spec 38151 6 38167
spec 38140 1 38168
mp 22437 38169 22458
mp 201 38170 5270
mp 38102 38134 38171
mp 38070 38096 38172
= 987 987
spec 38064 17 5270
mp 38174 38175 37829
intro 38176
mp 38066 38173 38177
mp 37948 38061 38178
mp 37904 37942 38179
= 987 984
= 37723 1
imp 38182 37917
spec 125 987 5270
spec 38183 984 38184
= 1 37710
refl 984
law 38187
subst 38186 984 350 5270 38188
subst 38182 350 984 38189 5270
mp 38181 38185 38190
mp 37900 38180 38191
mp 37894 37895 38192
intro 38193
mp 201 38194 14237
intro 38195
dne 38196
intro 38197
intro 38198
intro 38199
gen 38200
gen 38201
gen 38202
gen 38203
gen 38204
gen 38205
mp 997 37888 38206
intro 38207
+ 5 315
= 38209 142
spec 26879 315 5270
* 5 851
+ 17 38212
= 38213 1
spec 14437 315 14438
subst 38214 316 142 37676 38215
mp 38210 38211 38216
intro 38217
mp 26881 5270 38218
intro 38219
gen 38220
mp 319 37671 38221
intro 38222
dne 38223
intro 38224
gen 38225
gen 38226
gen 38227
gen 38228
mp 978 38208 38229
intro 38230
s 27680
* 38232 1
* 36964 17
s 38234
= 38233 38235
imp 38236 89
all 38237
imp 38238 89
imp 1443 38239
all 38240
imp 38241 89
all 38242
imp 219 803
imp 686 38244
all 38245
* 6 476
s 38247
* 38248 1
* 34814 17
s 38250
= 38249 38251
imp 38252 89
all 38253
imp 38254 89
imp 846 38255
all 38256
imp 38257 89
all 38258
imp 38259 89
imp 38246 38260
imp 795 38261
spec 865 17 5270
spec 38262 5 38263
mp 916 38264 5270
mp 923 38265 5270
+ 36969 127
= 5 38267
imp 38268 89
all 38269
imp 38270 89
imp 38271 89
imp 37534 38272
imp 38273 89
imp 1112 36667
imp 1097 38275
all 38276
all 38277
imp 38278 89
imp 38274 38279
imp 38280 89
imp 38281 89
all 38282
imp 38283 89
s 37673
* 850 350
+ 38286 17
* 38285 38287
+ 350 38288
= 38289 885
imp 38290 89
all 38291
imp 38292 89
imp 38293 89
imp 883 38294
imp 38295 89
* 36991 127
s 38297
* 36990 304
+ 38299 142
* 38298 38300
+ 304 38301
= 38302 942
imp 38303 89
all 38304
imp 38305 89
imp 38306 89
imp 940 38307
imp 38308 89
imp 949 38309
imp 934 38310
all 38311
all 38312
imp 38313 89
imp 38296 38314
imp 38315 89
s 753
* 309 142
+ 38318 5
* 38317 38319
+ 142 38320
spec 38282 38321 5270
= 25 850
imp 38323 89
all 38324
imp 38325 89
imp 136 34476
spec 190 5 5270
spec 38327 309 38328
= 143 850
imp 38330 89
all 38331
imp 38332 89
imp 4986 136
imp 27601 38334
imp 123 1050
imp 1880 38336
all 38337
spec 140 5 5270
spec 38338 127 38339
spec 38335 309 38340
mp 26799 38341 5270
+ 5730 1
= 38343 850
imp 38344 89
all 38345
imp 38346 89
= 143 5730
imp 38348 89
all 38349
imp 38350 89
* 51 350
= 1895 38352
imp 38353 89
all 38354
imp 38355 89
+ 38352 1
= 38357 5
imp 38358 89
all 38359
imp 38360 89
imp 38361 4986
imp 38356 38362
spec 15960 5728 15961
spec 38363 309 38364
= 127 5728
spec 29177 5728 29178
= 1 5730
refl 5728
law 38369
subst 38368 5728 127 5736 38370
mp 38366 38367 38371
mp 38351 38365 38372
= 38357 983
imp 38374 89
all 38375
imp 38376 89
imp 4986 38377
imp 24294 38378
+ 23610 1
= 38380 352
imp 38381 89
all 38382
imp 38383 89
imp 123 38384
imp 22518 38385
all 38386
= 38380 163
imp 38388 89
all 38389
imp 38390 89
imp 123 38391
imp 916 38392
all 38393
all 38394
spec 172 51 5270
spec 38395 183 38396
spec 38387 127 38397
spec 38379 127 38398
mp 24290 38399 24303
spec 107 127 5270
mp 14086 38400 38401
mp 38347 38373 38402
mp 38333 38342 38403
mp 38326 38329 38404
mp 883 5270 38405
* 1 38319
+ 38407 142
* 38408 310
+ 38409 5
= 38321 38410
spec 38291 38408 5270
s 893
* 38413 38287
+ 350 38414
* 1 38287
+ 38416 350
* 38417 851
+ 38418 17
= 38415 38419
s 37535
* 36963 476
+ 38422 5
* 38421 38423
+ 476 38424
* 1 38423
+ 38426 476
* 38427 36964
+ 38428 5
= 38425 38429
all 38430
s 37558
* 36990 17
+ 38433 5
* 38432 38434
+ 17 38435
* 1 38434
+ 38437 17
* 38438 36991
+ 38439 5
= 38436 38440
all 38441
all 38442
spec 878 309 5270
spec 38443 142 38444
spec 38431 5 38445
spec 38420 1 38446
mp 38411 38412 38447
intro 38448
mp 38293 38406 38449
intro 38450
mp 38296 5270 38451
= 37613 38301
imp 38453 89
all 38454
imp 38455 89
* 36225 1
= 38457 5
imp 38458 89
all 38459
imp 38460 89
+ 324 5
= 38462 36262
imp 38463 89
all 38464
imp 38465 89
imp 38466 89
imp 36261 38467
imp 38468 89
imp 38461 38469
imp 36269 38470
+ 38422 127
* 38235 38472
= 184 36271
imp 38474 89
all 38475
imp 38476 89
+ 36276 17
= 503 38478
imp 38479 89
all 38480
imp 38481 89
imp 38482 89
imp 38477 38483
imp 38484 89
* 36271 1
= 38486 5
imp 38487 89
all 38488
imp 38489 89
= 7050 38478
imp 38491 89
all 38492
imp 38493 89
imp 38494 89
imp 38477 38495
imp 38496 89
imp 38490 38497
imp 38485 38498
all 38499
= 184 36771
imp 38501 89
all 38502
imp 38503 89
+ 36776 17
= 532 38505
imp 38506 89
all 38507
imp 38508 89
imp 38509 89
imp 38504 38510
imp 38511 89
* 36771 1
= 38513 5
imp 38514 89
all 38515
imp 38516 89
= 7062 38505
imp 38518 89
all 38519
imp 38520 89
imp 38521 89
imp 38504 38522
imp 38523 89
imp 38517 38524
imp 38512 38525
all 38526
all 38527
= 478 885
imp 38529 89
all 38530
imp 38531 89
imp 38532 89
imp 883 38533
imp 38534 89
+ 478 5
= 38536 885
imp 38537 89
all 38538
imp 38539 89
imp 38540 89
imp 883 38541
imp 38542 89
imp 897 38543
imp 38535 38544
all 38545
all 38546
all 38547
spec 911 476 5270
spec 38548 350 38549
spec 38528 5 38550
spec 38500 1 38551
spec 38471 38473 38552
mp 949 38553 5270
= 37613 38298
imp 38555 89
all 38556
imp 38557 89
* 577 304
s 38559
* 38560 142
s 38561
= 38457 38562
imp 38563 89
all 38564
imp 38565 89
* 38562 5
= 38457 38567
imp 38568 89
all 38569
imp 38570 89
imp 38566 38571
= 38486 17
imp 38573 89
all 38574
imp 38575 89
= 38486 69
imp 38577 89
all 38578
imp 38579 89
imp 38576 38580
all 38581
spec 705 38232 5270
spec 38582 38235 38583
spec 38572 38472 38584
* 6 304
s 38586
* 38587 1
= 38588 38562
imp 38589 89
all 38590
imp 38591 89
imp 13096 38592
spec 38593 5 5270
mp 934 38594 5270
mp 38558 38585 38595
mp 38456 38554 38596
intro 38597
intro 38598
gen 38599
gen 38600
mp 38313 38452 38601
intro 38602
mp 38316 38322 38603
intro 38604
mp 38284 5270 38605
intro 38606
gen 38607
mp 38243 38266 38608
intro 38609
dne 38610
intro 38611
intro 38612
intro 38613
gen 38614
gen 38615
gen 38616
gen 38617
mp 973 38231 38618
intro 38619
mp 883 5270 5270
intro 38621
intro 38622
mp 891 5270 38623
intro 38624
dne 38625
mp 883 5270 38626
mp 889 5270 5270
intro 38628
intro 38629
mp 891 5270 38630
intro 38631
dne 38632
= 5692 38267
imp 38634 89
all 38635
imp 38636 89
= 37535 17
imp 38638 89
all 38639
+ 36996 142
= 4446 38641
imp 38642 89
all 38643
imp 38644 89
* 8 36964
+ 38646 127
= 5692 38647
spec 38643 8 5270
* 18 36991
+ 38650 142
= 3539 38651
* 5 36964
+ 38653 127
subst 2703 476 38654 5270 12824
* 17 36991
+ 38656 142
+ 38657 1
= 38658 38651
* 36991 5
= 1 38660
refl 37535
law 38662
subst 38661 37535 17 5270 38663
subst 1471 17 37535 38664 11118
+ 38657 38660
= 38666 1
* 1 26522
* 5 26522
+ 1230 127
+ 38669 38670
+ 5 38671
+ 12826 38672
+ 38668 38673
+ 1 38674
= 1 38651
= 38651 1
+ 38669 1230
+ 5 38678
+ 12826 38679
+ 38668 38680
+ 1 38681
+ 38682 127
* 5 23053
* 17 23053
+ 38685 20008
+ 17 38686
+ 1583 38687
+ 38684 38688
+ 5 38689
+ 38690 142
= 38691 1
+ 38681 127
+ 1 38693
+ 38689 142
+ 5 38695
= 38696 8
= 38695 1
+ 38680 127
+ 38668 38699
+ 38688 142
+ 38684 38701
+ 38684 1
= 38702 38703
= 38701 1
+ 38679 127
+ 12826 38706
+ 38687 142
+ 1583 38708
+ 1583 1
= 38709 38710
= 38708 1
+ 38678 127
+ 5 38713
+ 38686 142
+ 17 38715
= 38716 25
+ 38686 1
+ 20008 1
+ 38685 38719
= 38718 38720
* 127 23059
+ 38722 5
+ 38723 1
+ 38722 8
= 38724 38725
all 38726
spec 23 38669 5270
spec 38727 1230 38728
spec 38721 127 38729
refl 38714
law 38731
subst 38717 38713 38671 38730 38732
+ 38687 1
+ 17 38718
= 38734 38735
spec 8133 38678 8134
spec 38736 127 38737
subst 38712 38714 38672 38733 38738
refl 38707
law 38740
subst 38711 38706 38672 38739 38741
+ 38688 1
+ 1583 38734
= 38743 38744
+ 28374 5
+ 38746 1
+ 28374 8
= 38747 38748
all 38749
spec 23 12826 5270
spec 38750 38679 38751
spec 38745 127 38752
subst 38705 38707 38673 38742 38753
refl 38700
law 38755
subst 38704 38699 38673 38754 38756
+ 38689 1
+ 38684 38743
= 38758 38759
* 17 23059
+ 38761 5
+ 38762 1
+ 38761 8
= 38763 38764
all 38765
spec 23 38668 5270
spec 38766 38680 38767
spec 38760 127 38768
subst 38698 38700 38674 38757 38769
refl 38694
law 38771
subst 38697 38693 38674 38770 38772
+ 38690 1
+ 5 38758
= 38774 38775
spec 22 38681 18131
spec 38776 127 38777
subst 38692 38694 38675 38773 38778
= 38651 12961
= 38650 1
+ 26522 350
+ 51 38782
* 13 38783
+ 23053 476
+ 51 38785
* 8088 38786
= 38787 1
+ 38668 12826
+ 1 38789
+ 38790 38679
+ 38684 1583
+ 5 38792
+ 38793 38687
= 38794 1
+ 38789 38679
+ 1 38796
+ 38792 38687
+ 5 38798
= 38799 8
+ 38792 1
+ 38684 38710
= 38801 38802
spec 38766 12826 38767
spec 38803 38679 38804
refl 38797
law 38806
subst 38800 38796 38681 38805 38807
+ 38793 1
+ 5 38801
= 38809 38810
spec 22 38789 18131
spec 38811 38679 38812
subst 38795 38797 38682 38808 38813
* 1 38783
* 5 38783
+ 38815 38816
* 5 38786
* 17 38786
+ 38818 38819
= 38820 1
+ 38790 38816
+ 38793 38819
= 38823 38809
= 38819 1
* 5 38782
+ 15679 38826
* 17 38785
+ 14406 38828
= 38829 1
+ 5 38826
+ 17 38828
= 38832 25
+ 23053 1
* 17 38834
+ 38685 70
= 38835 38836
* 127 8
+ 163 391
= 38838 38839
all 38840
spec 74 5 5270
spec 38841 26522 38842
spec 38837 350 38843
refl 38831
law 38845
subst 38833 38826 38678 38844 38846
+ 1 38828
= 38829 38848
refl 38827
law 38850
subst 38849 15679 5 32377 38851
subst 38830 38831 38679 38847 38852
* 17 673
+ 14406 70
= 38854 38855
spec 38841 51 38842
spec 38856 38782 38857
subst 38825 38827 38679 38853 38858
refl 38822
law 38860
subst 38824 38816 38679 38859 38861
+ 1 38819
= 38820 38863
= 38818 1
* 1 38782
+ 52 38866
* 5 38785
+ 15679 38868
= 38869 1
+ 1 38866
+ 5 38868
= 38872 8
* 5 38834
+ 38684 59
= 38874 38875
spec 73 26522 15689
spec 38876 350 38877
refl 38871
law 38879
subst 38873 38866 38789 38878 38880
+ 1 38868
= 38869 38882
refl 38867
law 38884
subst 38883 52 1 15697 38885
subst 38870 38871 38790 38881 38886
spec 15704 38782 15705
subst 38865 38867 38790 38887 38888
refl 38817
law 38890
subst 38864 38815 38790 38889 38891
subst 38821 38822 38791 38862 38892
* 8088 1
+ 59 70
= 38894 38895
spec 80 1 5270
spec 79 5 38897
spec 38896 38783 38898
subst 38788 38817 38791 38893 38899
subst 38788 38791 38682 38814 38900
* 13 36964
* 8088 36991
= 38903 38894
= 36991 1
+ 38782 51
+ 38785 51
= 38907 1
+ 26522 18108
+ 23053 673
+ 51 38834
= 38910 38911
+ 23059 8
+ 5 23071
= 38913 38914
all 38915
spec 34 26522 5270
spec 38916 51 38917
spec 38912 350 38918
+ 26522 15626
+ 23053 18141
= 38921 38834
refl 38920
law 38923
subst 38922 15626 18108 18140 38924
+ 38785 1
+ 23053 1970
= 38926 38927
+ 23059 5
+ 38929 1
= 38930 38913
all 38931
spec 23 26522 5270
spec 38932 350 38933
spec 38928 51 38934
subst 38908 38920 38909 38925 38935
subst 38908 38909 38783 38919 38936
s 38782
= 1 38907
+ 38782 0
s 38940
+ 38785 0
s 38942
= 38943 208
add0 38782
law 38945
refl 38941
law 38947
subst 38944 38940 38782 38946 38948
addS 38782 0
law 38950
subst 38908 38941 38938 38949 38951
refl 38906
law 38953
subst 38939 38906 38938 38952 38954
= 36991 208
= 36990 1
* 15614 350
* 18108 476
= 38959 1
+ 350 26522
spec 12278 26522 12279
+ 38352 26522
+ 20088 23053
+ 1 23053
= 38964 38965
spec 56 350 5270
refl 38963
law 38968
subst 38966 38352 350 38967 38969
* 18108 1
+ 55 1834
= 38971 38972
spec 5456 142 5457
spec 38973 350 38974
subst 38960 38963 38961 38970 38975
subst 38960 38961 38782 38962 38976
= 36990 21011
refl 36963
law 38979
subst 38978 540 15614 23169 38980
subst 38957 38958 38782 38977 38981
refl 36964
law 38983
subst 38956 36963 38782 38982 38984
subst 38905 38938 38906 38955 38985
subst 38905 38906 38783 38937 38986
refl 38902
law 38988
subst 38904 36964 38783 38987 38989
= 38650 36996
refl 38646
law 38992
subst 38991 8 13 18163 38993
subst 38781 38902 38784 38990 38994
subst 38781 38784 38682 38901 38995
refl 38647
law 38997
subst 38780 38646 38682 38996 38998
subst 38677 38683 38675 38779 38999
subst 38676 38647 38675 39000 38998
+ 38672 38790
+ 20008 142
+ 38685 39003
+ 17 39004
+ 39005 38793
= 39006 1
+ 12826 38671
+ 38668 39008
+ 1 39009
+ 5 39010
+ 1583 39004
+ 38684 39012
+ 5 39013
+ 17 39014
= 39015 1
+ 5 39009
+ 1 39017
+ 17 39013
+ 5 39019
= 39020 8
= 39019 1
+ 5 39008
+ 38668 39023
+ 17 39012
+ 38684 39025
= 39026 38703
+ 17 38710
+ 1583 25
= 39028 39029
spec 15463 12826 15464
spec 39030 38671 39031
refl 39024
law 39033
subst 39027 39023 38673 39032 39034
+ 17 38703
+ 38684 25
= 39036 39037
spec 15463 38668 15464
spec 39038 39008 39039
subst 39022 39024 38674 39035 39040
refl 39018
law 39042
subst 39021 39017 38674 39041 39043
spec 32 39009 18207
subst 39016 39018 38675 39044 39045
+ 38671 38790
+ 5 39047
+ 39004 38793
+ 17 39049
= 39050 25
= 39049 1
+ 12826 38670
+ 38668 39053
+ 1 39054
+ 38669 39055
+ 1583 39003
+ 38684 39057
+ 5 39058
+ 38685 39059
= 39060 1
+ 38669 39054
+ 1 39062
+ 38685 39058
+ 5 39064
= 39065 8
= 39064 1
+ 38669 39053
+ 38668 39068
+ 38685 39057
+ 38684 39070
= 39071 38703
+ 38685 38710
+ 38685 1
+ 1583 39074
= 39073 39075
+ 38722 1
+ 5 39077
= 38725 39078
all 39079
spec 34 38669 5270
spec 39080 12826 39081
spec 39076 38670 39082
refl 39069
law 39084
subst 39072 39068 39008 39083 39085
+ 38685 38703
+ 38684 39074
= 39087 39088
spec 39080 38668 39081
spec 39089 39053 39090
subst 39067 39069 39009 39086 39091
refl 39063
law 39093
subst 39066 39062 39009 39092 39094
+ 38685 8
+ 5 39074
= 39096 39097
spec 39080 1 39081
spec 39098 39054 39099
subst 39061 39063 39010 39095 39100
+ 38670 38790
+ 38669 39102
+ 39003 38793
+ 38685 39104
= 39105 39074
= 39104 1
+ 12826 127
+ 38668 39108
+ 1 39109
+ 1230 39110
+ 1583 142
+ 38684 39112
+ 5 39113
+ 20008 39114
= 39115 1
+ 1230 39109
+ 1 39117
+ 20008 39113
+ 5 39119
= 39120 8
= 39119 1
+ 1230 39108
+ 38668 39123
+ 20008 39112
+ 38684 39125
= 39126 38703
+ 20008 38710
+ 1583 38719
= 39128 39129
+ 20021 8
+ 5 20183
= 39131 39132
all 39133
spec 34 1230 5270
spec 39134 12826 39135
spec 39130 127 39136
refl 39124
law 39138
subst 39127 39123 39053 39137 39139
+ 20008 38703
+ 38684 38719
= 39141 39142
spec 39134 38668 39135
spec 39143 39108 39144
subst 39122 39124 39054 39140 39145
refl 39118
law 39147
subst 39121 39117 39054 39146 39148
+ 20008 8
+ 5 38719
= 39150 39151
spec 39134 1 39135
spec 39152 39109 39153
subst 39116 39118 39055 39149 39154
+ 127 38790
+ 1230 39156
+ 142 38793
+ 20008 39158
= 39159 38719
= 39158 1
+ 127 38789
+ 1 39162
+ 142 38792
+ 5 39164
= 39165 8
= 39164 1
+ 127 12826
+ 38668 39168
+ 142 1583
+ 38684 39170
= 39171 38703
spec 15472 12826 15473
refl 39169
law 39174
subst 39172 39168 39108 39173 39175
+ 142 38703
+ 38684 143
= 39177 39178
spec 15526 38668 15527
spec 39179 12826 39180
subst 39167 39169 39109 39176 39181
refl 39163
law 39183
subst 39166 39162 39109 39182 39184
spec 15526 1 15527
spec 15621 38789 39186
subst 39161 39163 39110 39185 39187
refl 39157
law 39189
subst 39160 39156 39110 39188 39190
+ 39003 1
+ 20008 143
= 39192 39193
+ 20021 5
+ 39195 1
= 39196 39131
all 39197
spec 23 1230 5270
spec 39198 127 39199
spec 39194 38790 39200
subst 39107 39157 39111 39191 39201
subst 39107 39111 39055 39155 39202
refl 39103
law 39204
subst 39106 39102 39055 39203 39205
+ 39004 1
+ 38685 39192
= 39207 39208
spec 38727 38670 38728
spec 39209 38790 39210
subst 39052 39103 39056 39206 39211
subst 39052 39056 39010 39101 39212
refl 39048
law 39214
subst 39051 39047 39010 39213 39215
+ 39005 1
+ 17 39207
= 39217 39218
spec 8133 38671 8134
spec 39219 38790 39220
subst 39007 39048 39011 39216 39221
subst 39007 39011 38675 39046 39222
+ 38672 37535
+ 39005 38660
= 39225 39217
= 38660 1
* 38783 1
* 38786 5
= 39229 1
* 38782 1
+ 55 39231
* 38785 5
+ 289 39233
= 39234 1
+ 1 39231
+ 5 39233
= 39237 8
= 39233 1
+ 31949 1834
* 23053 5
+ 39241 13962
= 39242 1
+ 38668 1834
+ 38684 13962
= 39245 38703
= 2020 21011
spec 66 350 5270
spec 39247 1 39248
refl 39244
law 39250
subst 39246 1834 12826 39249 39251
= 39242 29313
= 39241 1
* 142 12826
* 350 1583
= 39256 1
* 3404 350
* 1230 1
* 5 1834
= 39259 39260
spec 85 142 21690
spec 39261 350 39262
* 1391 350
* 2397 476
= 39265 21011
refl 39264
law 39267
subst 39266 1391 3404 15572 39268
= 1 39265
spec 33274 1 33275
spec 25844 350 39271
subst 39270 39264 39255 39272 39268
subst 39257 39264 39258 39269 39273
subst 39257 39258 38668 39263 39274
* 350 13962
= 39276 1834
refl 31950
law 39278
subst 39277 1834 12826 39249 39279
* 23053 1
* 350 2020
= 39281 39282
spec 33274 350 33275
spec 39283 1 39284
subst 39254 31950 39255 39280 39285
subst 39254 39255 38668 39275 39286
refl 39240
law 39288
subst 39253 31949 38668 39287 39289
subst 39243 39244 38789 39252 39290
* 38785 1
+ 39281 2020
= 39292 39293
* 38929 1
* 23059 1
+ 39296 59
= 39295 39297
all 39298
spec 80 26522 5270
spec 39299 350 39300
spec 39294 1 39301
subst 39239 39240 38789 39291 39302
refl 39236
law 39304
subst 39238 39231 38789 39303 39305
+ 1 39233
= 39234 39307
refl 39232
law 39309
subst 39308 55 1 15599 39310
subst 39235 39236 38790 39306 39311
* 38786 1
+ 55 39292
= 39313 39314
spec 5456 38782 5457
spec 39315 1 39316
subst 39230 39232 38790 39312 39317
= 38660 64
subst 39319 36964 38783 38987 38663
subst 39227 39228 38790 39318 39320
refl 39224
law 39322
subst 39226 37535 38790 39321 39323
+ 1 38660
= 38666 39325
= 38657 1
= 38657 12961
= 38656 1
= 38656 70
refl 38653
law 39331
subst 39330 36964 38783 38987 39332
subst 39329 38816 38679 38859 39333
refl 38654
law 39335
subst 39328 38653 38679 39334 39336
subst 39327 38706 38672 38739 39337
+ 38654 37535
refl 39339
law 39340
subst 39326 38654 38672 39338 39341
subst 38667 39224 39002 39324 39342
subst 38667 39002 38675 39223 39343
subst 38667 38675 38647 39001 39344
subst 38659 37535 17 38665 39345
subst 38652 38654 476 38655 39346
mp 38648 38649 39347
intro 39348
mp 38645 5270 39349
intro 39350
gen 39351
mp 38640 5270 39352
intro 39353
dne 39354
mp 38637 5270 39355
intro 39356
gen 39357
mp 888 38633 39358
intro 39359
dne 39360
mp 902 38627 39361
intro 39362
intro 39363
intro 39364
gen 39365
gen 39366
gen 39367
gen 39368
gen 39369
mp 912 38620 39370
intro 39371
* 1080 2493
+ 127 39373
= 39374 1
* 127 127
* 17 39376
* 1 39377
+ 17 2620
+ 5 39379
+ 39378 39380
+ 25798 39381
+ 21684 39382
+ 64 39383
* 5 2493
+ 39385 127
* 39386 540
+ 39387 17
= 1 39388
= 39388 1
+ 39378 39379
+ 25798 39391
+ 21684 39392
+ 64 39393
+ 39394 5
* 5 2615
* 142 142
* 127 39397
* 5 39398
+ 127 12317
+ 39399 39400
+ 25800 39401
+ 39396 39402
+ 11595 39403
+ 39404 17
= 39405 1
+ 39393 5
+ 64 39407
+ 39403 17
+ 11595 39409
= 39410 14305
= 39409 1
+ 39392 5
+ 21684 39413
+ 39402 17
+ 39396 39415
+ 39396 1
= 39416 39417
= 39415 1
+ 39391 5
+ 25798 39420
+ 39401 17
+ 25800 39422
+ 25800 1
= 39423 39424
= 39422 1
+ 39379 5
+ 39378 39427
+ 39400 17
+ 39399 39429
+ 39399 1
= 39430 39431
= 39429 1
+ 5 2620
+ 17 39434
+ 127 25
+ 17 128
= 39436 39437
spec 15622 5 15623
spec 39438 2620 39439
+ 2620 5
+ 17 39441
+ 12317 17
+ 127 39443
= 39444 128
+ 12317 1
+ 1 12317
= 39446 39447
spec 15 2620 5270
spec 39448 5 39449
refl 39442
law 39451
subst 39445 39441 39434 39450 39452
+ 39400 1
+ 127 39446
= 39454 39455
spec 15640 2620 15641
spec 39456 5 39457
subst 39433 39442 39435 39453 39458
subst 39433 39435 39380 39440 39459
refl 39428
law 39461
subst 39432 39427 39380 39460 39462
+ 39401 1
+ 39399 39454
= 39464 39465
* 350 350
* 142 39467
* 17 39468
+ 39469 5
+ 39470 1
+ 39469 8
= 39471 39472
all 39473
spec 23 39378 5270
spec 39474 39379 39475
spec 39466 5 39476
subst 39426 39428 39381 39463 39477
refl 39421
law 39479
subst 39425 39420 39381 39478 39480
+ 39402 1
+ 25800 39464
= 39482 39483
* 17 26522
+ 39485 5
+ 39486 1
+ 39485 8
= 39487 39488
all 39489
spec 23 25798 5270
spec 39490 39391 39491
spec 39484 5 39492
subst 39419 39421 39382 39481 39493
refl 39414
law 39495
subst 39418 39413 39382 39494 39496
+ 39403 1
+ 39396 39482
= 39498 39499
* 17 1311
+ 39501 5
+ 39502 1
+ 39501 8
= 39503 39504
all 39505
spec 23 21684 5270
spec 39506 39392 39507
spec 39500 5 39508
subst 39412 39414 39383 39497 39509
refl 39408
law 39511
subst 39411 39407 39383 39510 39512
+ 39404 1
+ 11595 39498
= 39514 39515
+ 39441 1
+ 2620 8
= 39517 39518
all 39519
spec 23 64 5270
spec 39520 39393 39521
spec 39516 5 39522
subst 39406 39408 39384 39513 39523
= 39388 42
= 39387 1
+ 25798 17
+ 64 39527
* 39528 15456
+ 25800 127
+ 11595 39530
* 39531 15614
= 39532 1
+ 64 21684
+ 39534 39392
+ 11595 39396
+ 39536 1
+ 11595 39417
= 39537 39538
spec 39520 21684 39521
spec 39539 39392 39540
* 64 15456
* 39527 15456
+ 39542 39543
* 11595 15614
* 39530 15614
+ 39545 39546
= 39547 1
+ 39534 39543
+ 39536 39546
= 39550 39537
= 39546 1
+ 25798 39378
+ 39553 39379
+ 25800 39399
+ 39555 1
+ 25800 39431
= 39556 39557
spec 39490 39378 39491
spec 39558 39379 39559
* 25798 15456
* 17 15456
+ 39561 39562
* 25800 15614
* 127 15614
+ 39564 39565
= 39566 1
+ 39553 39562
+ 39555 39565
= 39569 39556
= 39565 1
+ 14406 2620
+ 14408 12317
= 39573 39447
refl 39572
law 39575
subst 39574 14406 17 14417 39576
spec 14424 127 14430
subst 39571 39572 39379 39577 39578
refl 39568
law 39580
subst 39570 39562 39379 39579 39581
+ 1 39565
= 39566 39583
= 39564 1
* 25798 51
* 25798 127
+ 39586 39587
* 25800 51
* 25800 142
+ 39589 39590
= 39591 1
+ 25798 39587
+ 25800 39590
= 39594 39424
= 39590 1
* 2620 127
* 1 39597
* 12317 142
* 5 39599
= 39600 59
spec 12347 127 12348
refl 39598
law 39603
subst 39601 39597 39377 39602 39604
* 25800 1
* 5 12345
= 39606 39607
spec 85 2620 21690
spec 39608 127 39609
subst 39596 39598 39378 39605 39610
refl 39593
law 39612
subst 39595 39587 39378 39611 39613
+ 1 39590
= 39591 39615
spec 53 25798 5270
refl 39588
law 39618
subst 39616 39586 25798 39617 39619
subst 39592 39593 39553 39614 39620
* 25800 673
+ 39589 39606
= 39622 39623
* 39485 8
* 39485 5
* 39485 1
+ 39626 39627
= 39625 39628
all 39629
spec 74 25798 5270
spec 39630 51 39631
spec 39624 127 39632
subst 39585 39588 39553 39621 39633
refl 39563
law 39635
subst 39584 39561 39553 39634 39636
subst 39567 39568 39554 39582 39637
* 39530 1
+ 39606 391
= 39639 39640
* 39486 1
+ 39627 59
= 39642 39643
all 39644
spec 80 25798 5270
spec 39645 17 39646
spec 39641 15456 39647
subst 39552 39563 39554 39638 39648
subst 39552 39554 39392 39560 39649
refl 39549
law 39651
subst 39551 39543 39392 39650 39652
+ 1 39546
= 39547 39654
= 39545 1
* 64 51
+ 39657 21555
* 11595 51
+ 39659 21675
= 39660 1
+ 64 21555
+ 11595 21675
= 39663 14305
refl 39662
law 39665
subst 39664 21555 21684 21692 39666
+ 1 21675
= 39660 39668
spec 53 64 5270
refl 39658
law 39671
subst 39669 39657 64 39670 39672
subst 39661 39662 39534 39667 39673
* 11595 673
+ 39659 21687
= 39675 39676
* 2620 8
+ 12316 12291
= 39678 39679
all 39680
spec 74 64 5270
spec 39681 51 39682
spec 39677 127 39683
subst 39656 39658 39534 39674 39684
refl 39544
law 39686
subst 39655 39542 39534 39685 39687
subst 39548 39549 39535 39653 39688
* 39531 1
+ 21687 39639
= 39690 39691
* 39441 1
+ 12291 59
= 39693 39694
all 39695
spec 80 64 5270
spec 39696 39527 39697
spec 39692 15456 39698
subst 39533 39544 39535 39689 39699
subst 39533 39535 39394 39541 39700
* 39528 348
* 39531 540
= 39703 39690
refl 39702
law 39705
subst 39704 348 15456 35604 39706
* 1 540
= 39387 39708
= 39386 1
+ 64 25798
+ 39711 17
+ 11595 25800
+ 39713 1
+ 11595 39424
= 39714 39715
spec 39520 25798 39521
spec 39716 17 39717
= 39386 3539
= 39385 1
* 1 39434
* 5 25
+ 11595 59
= 39722 39723
spec 73 5 15689
spec 39724 2620 39725
= 39385 59
= 2493 1
= 2493 42
refl 868
law 39730
subst 39729 784 2620 12353 39731
subst 39728 39441 39434 39450 39732
refl 871
law 39734
subst 39727 868 39434 39733 39735
subst 39720 39721 39711 39726 39736
refl 872
law 39738
subst 39719 871 39711 39737 39739
subst 39710 39712 39528 39718 39740
refl 873
law 39742
subst 39709 872 39528 39741 39743
subst 39526 39702 39529 39707 39744
subst 39526 39529 39394 39701 39745
refl 874
law 39747
subst 39525 873 39394 39746 39748
subst 39390 39395 39384 39524 39749
subst 39389 874 39384 39750 39748
+ 39378 39434
+ 25798 39752
+ 21684 39753
+ 64 39754
+ 17 39755
+ 17 12317
+ 39399 39757
+ 25800 39758
+ 39396 39759
+ 11595 39760
+ 127 39761
= 39762 1
+ 17 39754
+ 64 39764
+ 127 39760
+ 11595 39766
= 39767 14305
= 39766 1
+ 17 39753
+ 21684 39770
+ 127 39759
+ 39396 39772
= 39773 39417
= 39772 1
+ 17 39752
+ 25798 39776
+ 127 39758
+ 25800 39778
= 39779 39424
= 39778 1
+ 39378 39435
+ 127 39757
+ 39399 39783
= 39784 39431
refl 39782
law 39786
subst 39785 39435 39380 39440 39787
+ 127 39431
+ 39399 128
= 39789 39790
spec 15622 39378 15623
spec 39791 39434 39792
subst 39781 39782 39381 39788 39793
refl 39777
law 39795
subst 39780 39776 39381 39794 39796
+ 127 39424
+ 25800 128
= 39798 39799
spec 15622 25798 15623
spec 39800 39752 39801
subst 39775 39777 39382 39797 39802
refl 39771
law 39804
subst 39774 39770 39382 39803 39805
+ 127 39417
+ 39396 128
= 39807 39808
spec 15622 21684 15623
spec 39809 39753 39810
subst 39769 39771 39383 39806 39811
refl 39765
law 39813
subst 39768 39764 39383 39812 39814
+ 127 14305
+ 11595 128
= 39816 39817
spec 15622 64 15623
spec 39818 39754 39819
subst 39763 39765 39384 39815 39820
= 39374 128
= 39373 1
+ 1 1653
+ 51 39824
* 39825 39434
+ 5 21678
+ 51 39827
* 39828 39757
= 39829 1
+ 21684 39553
+ 64 39831
+ 39434 39832
+ 39396 39555
+ 11595 39834
+ 39757 39835
= 39836 1
+ 39378 2620
+ 25798 39838
+ 21684 39839
+ 64 39840
+ 5 39841
+ 39399 12317
+ 25800 39843
+ 39396 39844
+ 11595 39845
+ 17 39846
= 39847 1
+ 5 39840
+ 64 39849
+ 17 39845
+ 11595 39851
= 39852 14305
= 39851 1
+ 5 39839
+ 21684 39855
+ 17 39844
+ 39396 39857
= 39858 39417
= 39857 1
+ 5 39838
+ 25798 39861
+ 17 39843
+ 25800 39863
= 39864 39424
+ 17 39431
+ 39399 25
= 39866 39867
spec 15463 39378 15464
spec 39868 2620 39869
refl 39862
law 39871
subst 39865 39861 39752 39870 39872
+ 17 39424
+ 25800 25
= 39874 39875
spec 15463 25798 15464
spec 39876 39838 39877
subst 39860 39862 39753 39873 39878
refl 39856
law 39880
subst 39859 39855 39753 39879 39881
+ 17 39417
+ 39396 25
= 39883 39884
spec 15463 21684 15464
spec 39885 39839 39886
subst 39854 39856 39754 39882 39887
refl 39850
law 39889
subst 39853 39849 39754 39888 39890
+ 17 14305
+ 11595 25
= 39892 39893
spec 15463 64 15464
spec 39894 39840 39895
subst 39848 39850 39755 39891 39896
+ 2620 39832
+ 5 39898
+ 12317 39835
+ 17 39900
= 39901 25
= 39900 1
+ 2620 39831
+ 64 39904
+ 12317 39834
+ 11595 39906
= 39907 14305
= 39906 1
+ 2620 39553
+ 21684 39910
+ 12317 39555
+ 39396 39912
= 39913 39417
= 39912 1
+ 2620 39378
+ 25798 39916
+ 12317 39399
+ 25800 39918
= 39919 39424
spec 39448 39378 39449
refl 39917
law 39922
subst 39920 39916 39838 39921 39923
+ 12317 39424
+ 25800 39446
= 39925 39926
+ 26522 8
+ 26522 1
+ 5 39929
= 39928 39930
all 39931
spec 34 2620 5270
spec 39932 25798 39933
spec 39927 39378 39934
subst 39915 39917 39839 39924 39935
refl 39911
law 39937
subst 39914 39910 39839 39936 39938
+ 12317 39417
+ 39396 39446
= 39940 39941
spec 39932 21684 39933
spec 39942 39553 39943
subst 39909 39911 39840 39939 39944
refl 39905
law 39946
subst 39908 39904 39840 39945 39947
+ 12317 14305
+ 11595 39446
= 39949 39950
spec 39932 64 39933
spec 39951 39831 39952
subst 39903 39905 39841 39948 39953
refl 39899
law 39955
subst 39902 39898 39841 39954 39956
+ 39757 1
+ 17 39446
= 39958 39959
spec 8133 2620 8134
spec 39960 39832 39961
subst 39837 39899 39842 39957 39962
subst 39837 39842 39755 39897 39963
* 51 39434
* 39824 39434
+ 39965 39966
* 51 39757
* 39827 39757
+ 39968 39969
= 39970 1
+ 39434 39966
+ 39757 39969
= 39973 39958
= 39969 1
+ 21684 39378
+ 39711 39976
+ 39396 39399
+ 39713 39978
= 39979 1
+ 25798 39976
+ 64 39981
+ 25800 39978
+ 11595 39983
= 39984 14305
+ 25800 39417
+ 39396 39424
= 39986 39987
+ 39485 1
+ 5 39989
= 39488 39990
all 39991
spec 34 25798 5270
spec 39992 21684 39993
spec 39988 39378 39994
refl 39982
law 39996
subst 39985 39981 39831 39995 39997
spec 39716 39976 39717
subst 39980 39982 39832 39998 39999
* 1653 39434
+ 39721 40001
* 5 39757
* 21678 39757
+ 40003 40004
= 40005 1
+ 39711 40001
+ 39713 40004
= 40008 39714
= 40004 1
* 1653 5
* 1653 2620
+ 40011 40012
* 21678 17
* 21678 12317
+ 40014 40015
= 40016 1
+ 21684 40012
+ 39396 40015
= 40019 39417
= 40015 1
* 127 2620
* 1 40022
* 142 12317
* 5 40024
= 40025 59
= 40024 1
* 784 127
* 2492 142
= 40029 3404
refl 40028
law 40031
subst 40030 784 2620 12353 40032
= 1 40029
* 142 391
= 26710 40035
spec 25845 17 25846
spec 40036 127 40037
subst 40034 40028 40022 40038 40032
subst 40027 40028 39597 40033 40039
subst 40027 39597 39377 39602 40040
refl 40023
law 40042
subst 40026 40022 39377 40041 40043
spec 25831 2620 25832
subst 40021 40023 39378 40044 40045
refl 40018
law 40047
subst 40020 40012 39378 40046 40048
+ 1 40015
= 40016 40050
= 40014 1
* 5 161
= 40053 59
refl 24881
law 40055
subst 40054 163 12320 12341 40056
spec 25831 5 25832
subst 40052 24881 21684 40057 40058
refl 40013
law 40060
subst 40051 40011 21684 40059 40061
subst 40017 40018 39976 40049 40062
* 21678 25
+ 40014 25829
= 40064 40065
* 2610 8
* 2610 5
* 2610 1
+ 40068 40069
= 40067 40070
all 40071
spec 74 1653 5270
spec 40072 5 40073
spec 40066 2620 40074
subst 40010 40013 39976 40063 40075
refl 40007
law 40077
subst 40009 40001 39976 40076 40078
+ 1 40004
= 40005 40080
refl 40002
law 40082
subst 40081 39721 39711 39726 40083
subst 40006 40007 39977 40079 40084
* 39827 1
+ 59 25829
= 40086 40087
spec 79 1653 38897
spec 40088 39434 40089
subst 39975 40002 39977 40085 40090
subst 39975 39977 39832 40000 40091
refl 39972
law 40093
subst 39974 39966 39832 40092 40094
+ 1 39969
= 39970 40096
= 39968 1
* 51 2620
+ 289 40099
* 51 12317
+ 23610 40101
= 40102 1
+ 5 40099
+ 17 40101
= 40105 25
spec 56 2620 5270
refl 40104
law 40108
subst 40106 40099 2620 40107 40109
+ 1 40101
= 40102 40111
refl 40100
law 40113
subst 40112 289 5 35580 40114
subst 40103 40104 39434 40110 40115
* 51 25
+ 23610 55
= 40117 40118
spec 5425 5 5426
spec 40119 2620 40120
subst 40098 40100 39434 40116 40121
refl 39967
law 40123
subst 40097 39965 39434 40122 40124
subst 39971 39972 39833 40095 40125
* 39828 1
+ 55 40086
= 40127 40128
spec 5456 39824 5457
spec 40129 39434 40130
subst 39830 39967 39833 40126 40131
subst 39830 39833 39755 39964 40132
* 39825 868
* 39828 2493
= 40135 40127
refl 40134
law 40137
subst 40136 868 39434 39733 40138
* 1 2493
= 39373 40140
= 1080 1
+ 39824 51
+ 39827 51
= 40144 1
+ 51 1653
+ 1 40146
spec 18116 1653 18118
+ 1653 51
+ 1 40149
+ 21678 51
+ 5 40151
= 40152 8
+ 21678 1
+ 1 21678
= 40154 40155
spec 15 1653 5270
spec 40156 51 40157
refl 40150
law 40159
subst 40153 40149 40146 40158 40160
+ 39827 1
+ 5 40154
= 40162 40163
spec 22 1653 18131
spec 40164 51 40165
subst 40145 40150 40147 40161 40166
subst 40145 40147 39825 40148 40167
s 39824
= 1 40144
+ 39824 0
s 40171
+ 39827 0
s 40173
= 40174 208
add0 39824
law 40176
refl 40172
law 40178
subst 40175 40171 39824 40177 40179
addS 39824 0
law 40181
subst 40145 40172 40169 40180 40182
refl 40143
law 40184
subst 40170 40143 40169 40183 40185
= 1080 208
= 983 1
* 15614 5
= 40189 1
+ 289 2429
= 40191 1
+ 1 391
+ 5 2429
= 40194 8
refl 40193
law 40196
subst 40195 391 1653 25837 40197
+ 1 2429
= 40191 40199
refl 20113
law 40201
subst 40200 55 1 15599 40202
subst 40192 40193 39824 40198 40203
spec 35587 1 35588
subst 40190 20113 39824 40204 40205
= 983 64
refl 739
law 40208
subst 40207 348 15456 35604 40209
subst 40188 20112 39824 40206 40210
refl 867
law 40212
subst 40187 739 39824 40211 40213
subst 40142 40169 40143 40186 40214
subst 40142 40143 39825 40168 40215
refl 869
law 40217
subst 40141 867 39825 40216 40218
subst 39823 40134 39826 40139 40219
subst 39823 39826 39755 40133 40220
refl 870
law 40222
subst 39822 869 39755 40221 40223
subst 39375 39756 39384 39821 40224
subst 39375 39384 874 39751 40225
gen 40226
gen 40227
gen 40228
gen 40229
mp 879 39372 40230
intro 40231
imp 846 38239
all 40233
imp 40234 89
all 40235
imp 40236 89
imp 219 40237
all 40238
spec 40238 1 5270
mp 107 40240 34098
intro 40241
imp 738 38239
all 40243
imp 40244 89
all 40245
imp 40246 89
imp 425 40247
imp 40238 40248
all 40249
imp 33865 857
all 40251
imp 40252 89
all 40253
imp 40254 89
imp 112 40255
ind 40238
s 27617
* 40258 1
* 310 0
s 40260
= 40259 40261
imp 40262 89
all 40263
imp 40264 89
imp 33865 40265
all 40266
spec 40253 0 5270
mp 40267 40268 33879
intro 40269
intro 40270
mp 40256 40257 40271
spec 37494 5 37495
mp 117 40273 37497
mp 425 40274 5270
mp 219 5270 40275
* 36991 17
s 40277
= 38249 40278
imp 40279 89
all 40280
imp 40281 89
imp 26890 40282
all 40283
imp 40284 89
all 40285
imp 40286 89
* 811 5
= 40288 38421
imp 40289 89
all 40290
imp 40291 89
imp 40292 89
all 40293
* 936 5
= 40295 38432
imp 40296 89
all 40297
imp 40298 89
imp 40299 89
all 40300
imp 40301 89
imp 1443 40302
imp 14086 40303
imp 36989 40304
imp 9203 40305
imp 27608 2982
imp 686 40307
all 40308
* 1099 5
s 38457
= 40310 40311
imp 40312 89
all 40313
imp 40314 89
imp 40315 89
all 40316
imp 40317 89
imp 425 40318
imp 26881 40319
imp 40309 40320
imp 9667 40321
all 40322
imp 799 2702
imp 686 40324
all 40325
* 1131 5
* 36345 1
s 40328
= 40327 40329
imp 40330 89
all 40331
imp 40332 89
imp 40333 89
all 40334
imp 40335 89
imp 425 40336
imp 474 40337
imp 40326 40338
imp 13363 40339
all 40340
all 40341
spec 827 127 5270
spec 40342 17 40343
spec 40323 17 40344
spec 40306 5 40345
mp 795 40346 5270
mp 806 40347 5270
mp 14082 40348 14120
mp 1152 40349 5270
* 38560 17
s 40351
= 38588 40352
imp 40353 89
all 40354
imp 40355 89
imp 33662 40356
all 40357
imp 40358 89
all 40359
imp 40360 89
= 7 577
imp 40362 89
all 40363
imp 40364 89
* 37247 1
* 37278 17
s 40367
= 40366 40368
imp 40369 89
all 40370
imp 40371 89
imp 40365 40372
all 40373
imp 40374 89
all 40375
imp 40376 89
* 142 40352
+ 40378 17
* 38560 40379
s 40380
= 38588 40381
imp 40382 89
all 40383
imp 40384 89
imp 33662 40385
all 40386
* 17 38421
+ 40388 1
spec 40375 40389 5270
* 1131 1
= 40391 5
imp 40392 89
all 40393
imp 40394 89
s 38660
* 38298 40396
* 127 40396
+ 40398 5
* 36991 40399
s 40400
= 1 40381
* 38560 1
s 40403
* 142 40404
+ 40405 1
* 38560 40406
s 40407
* 38562 40404
= 40408 40409
* 37278 1
s 40411
* 5 40412
+ 40413 1
* 37278 40414
s 40415
* 37278 5
s 40417
* 40418 40412
= 40416 40419
all 40420
spec 838 36991 5270
spec 40421 127 40422
spec 40410 5 40423
refl 40401
law 40425
subst 40402 40401 40397 40424 40426
imp 2256 89
* 38562 40352
= 38588 40429
imp 40430 89
all 40431
imp 40432 89
* 37278 350
s 40434
= 40391 40435
imp 40436 89
all 40437
imp 40438 89
* 40435 5
= 40391 40440
imp 40441 89
all 40442
imp 40443 89
imp 40439 40444
= 38513 17
imp 40446 89
all 40447
imp 40448 89
= 38513 69
imp 40450 89
all 40451
imp 40452 89
imp 40449 40453
all 40454
* 208 476
s 40456
spec 705 40457 5270
spec 40455 38298 40458
spec 40445 40396 40459
= 40366 40435
imp 40461 89
all 40462
imp 40463 89
imp 13096 40464
spec 40465 1 5270
spec 225 1 5270
spec 224 142 40467
spec 707 142 26891
mp 33662 40469 5270
mp 5719 40468 40470
mp 40428 40471 5270
mp 2501 40466 40472
mp 38592 40460 40473
mp 40433 5270 40474
intro 40475
* 37278 127
s 40477
* 40435 40478
= 40366 40479
imp 40480 89
all 40481
imp 40482 89
subst 258 1 142 5270 5756
* 577 324
s 40485
* 40486 1
= 40487 5
imp 40488 89
all 40489
imp 40490 89
* 40396 38298
= 1 40429
* 38562 1
* 1 38562
= 40494 40495
spec 66 38298 5270
spec 40496 40396 40497
refl 40397
law 40499
subst 40493 40397 40492 40498 40500
* 36315 1
= 40502 40352
imp 40503 89
all 40504
imp 40505 89
= 40487 40478
imp 40507 89
all 40508
imp 40509 89
* 40478 5
= 40487 40511
imp 40512 89
all 40513
imp 40514 89
imp 40510 40515
* 1847 503
s 40517
* 40518 1
= 40519 17
imp 40520 89
all 40521
imp 40522 89
= 40519 69
imp 40524 89
all 40525
imp 40526 89
imp 40523 40527
all 40528
spec 705 36286 5270
spec 40529 40396 40530
spec 40516 38298 40531
* 36286 17
= 40533 40396
spec 40504 17 5270
mp 40534 40535 5270
intro 40536
mp 40506 40532 40537
subst 40491 40492 40397 40501 40538
subst 40483 142 1 40484 40539
mp 40433 5270 40540
intro 40541
mp 40428 40476 40542
intro 40543
dne 40544
subst 40395 40397 40401 40427 40545
intro 40546
gen 40547
mp 40387 40390 40548
intro 40549
mp 40377 5270 40550
intro 40551
gen 40552
mp 40291 5270 40553
intro 40554
dne 40555
mp 40361 5270 40556
intro 40557
gen 40558
mp 40294 40350 40559
intro 40560
dne 40561
mp 40287 5270 40562
intro 40563
gen 40564
mp 40236 40276 40565
intro 40566
dne 40567
intro 40568
intro 40569
gen 40570
mp 40250 40272 40571
mp 40239 40242 40572
intro 40573
intro 40574
gen 40575
gen 40576
mp 866 40232 40577
intro 40578
* 17 35392
+ 40580 5
* 127 40581
s 40582
= 40583 1
* 17 17
* 5 40585
* 1 40586
+ 1916 11595
+ 40587 40588
+ 51 40589
s 784
* 40591 35392
= 1 40592
= 40592 1
+ 51 11595
+ 51 1916
* 40595 40596
+ 51 2620
* 40598 35426
= 40599 1
+ 40587 11595
+ 40596 40601
* 5 39377
+ 40603 2620
+ 35426 40604
= 40605 1
+ 1916 40601
+ 51 40607
+ 12320 40604
+ 51 40609
= 40610 673
+ 40603 1
+ 12320 40612
+ 40603 15568
= 40613 40614
+ 2615 8
+ 5 35430
= 40616 40617
all 40618
spec 34 1916 5270
spec 40619 40587 40620
spec 40615 11595 40621
refl 40608
law 40623
subst 40611 40607 40589 40622 40624
+ 35426 1
+ 51 15568
= 40626 40627
spec 5379 1916 5380
spec 40628 40601 40629
subst 40606 40608 40590 40625 40630
* 51 40596
* 11595 40596
+ 40632 40633
* 51 35426
* 2620 35426
+ 40635 40636
= 40637 1
+ 40596 40633
+ 35426 40636
= 40640 40626
= 40636 1
+ 11595 40587
spec 14308 40587 14309
* 11595 1916
+ 39659 40645
* 2620 51
* 2620 12320
+ 40647 40648
= 40649 1
+ 11595 40645
+ 2620 40648
= 40652 14306
= 40648 1
* 1 40585
* 5 40655
* 5 39376
* 17 40657
= 40658 1
* 64 40585
spec 21689 40585 21691
* 59 40585
* 69 39376
* 1 39376
= 40663 40664
refl 40662
law 40666
subst 40665 59 64 12410 40667
= 1 40663
spec 84 40585 21700
subst 40669 40662 40656 40670 40667
subst 40659 40662 40660 40668 40671
subst 40659 40660 40587 40661 40672
* 17 1916
* 5 40674
* 127 12320
* 17 40676
= 40677 70
= 40676 1
* 1916 17
spec 26736 17 26737
* 70 17
* 163 127
= 40683 1653
refl 40682
law 40685
subst 40684 70 1916 15578 40686
= 1 40683
spec 12296 17 26746
subst 40688 40682 40674 40689 40686
subst 40679 40682 40680 40687 40690
subst 40679 40680 40655 40681 40691
refl 40675
law 40693
subst 40678 40674 40655 40692 40694
spec 12293 1916 12299
subst 40654 40675 40656 40695 40696
subst 40654 40656 40587 40673 40697
refl 40651
law 40699
subst 40653 40645 40587 40698 40700
+ 1 40648
= 40649 40702
spec 53 11595 5270
refl 40646
law 40705
subst 40703 39659 11595 40704 40706
subst 40650 40651 40643 40701 40707
* 2620 673
+ 40647 12291
= 40709 40710
* 12317 8
+ 26728 12345
= 40712 40713
all 40714
spec 74 11595 5270
spec 40715 51 40716
spec 40711 1916 40717
subst 40642 40646 40643 40708 40718
subst 40642 40643 40601 40644 40719
refl 40639
law 40721
subst 40641 40633 40601 40720 40722
+ 1 40636
= 40637 40724
= 40635 1
* 51 1916
+ 5398 40727
* 51 12320
+ 5398 40729
= 40730 1
+ 51 40727
+ 51 40729
= 40733 673
spec 56 1916 5270
refl 40732
law 40736
subst 40734 40727 1916 40735 40737
+ 1 40729
= 40730 40739
refl 40728
law 40741
subst 40740 5398 51 5409 40742
subst 40731 40732 40596 40738 40743
spec 5421 1916 5427
subst 40726 40728 40596 40744 40745
refl 40634
law 40747
subst 40725 40632 40596 40746 40748
subst 40638 40639 40602 40723 40749
* 40598 1
+ 55 12291
= 40751 40752
spec 5456 11595 5457
spec 40753 40596 40754
subst 40600 40634 40602 40750 40755
subst 40600 40602 40590 40631 40756
* 40595 829
* 40598 35392
= 40759 40751
= 35392 1
+ 1916 51
+ 1 12320
= 15568 40763
spec 15 1916 5270
spec 40764 51 40765
s 1916
= 1 35429
= 35429 1
+ 1916 0
s 40770
= 35446 208
add0 1916
law 40773
refl 40771
law 40775
subst 40772 40770 1916 40774 40776
addS 1916 0
law 40778
subst 40769 40771 40767 40777 40779
refl 40762
law 40781
subst 40768 40762 40767 40780 40782
= 35392 208
refl 829
law 40785
subst 40784 70 1916 15578 40786
subst 40761 40767 40762 40783 40787
subst 40761 40762 40596 40766 40788
refl 40758
law 40790
subst 40760 829 40596 40789 40791
* 1 35392
= 40592 40793
= 40591 1
+ 11595 51
spec 14308 51 14309
s 11595
+ 2620 51
= 1 40799
= 40799 1
+ 11595 0
s 40802
s 22163
= 40804 208
add0 11595
law 40806
refl 40803
law 40808
subst 40805 40802 11595 40807 40809
addS 11595 0
law 40811
subst 40801 40803 40798 40810 40812
refl 40796
law 40814
subst 40800 40796 40798 40813 40815
= 40591 208
refl 834
law 40818
subst 40817 69 11595 12307 40819
subst 40795 40798 40796 40816 40820
subst 40795 40796 40595 40797 40821
refl 835
law 40823
subst 40794 834 40595 40822 40824
subst 40594 40758 40597 40792 40825
subst 40594 40597 40590 40757 40826
subst 40593 835 40590 40827 40824
+ 40589 51
+ 12320 2620
+ 40603 40830
+ 40831 51
= 40832 1
+ 51 40588
+ 40587 40834
+ 40603 673
+ 51 40612
= 40836 40837
* 17 39398
+ 40839 8
+ 40839 1
+ 5 40841
= 40840 40842
all 40843
spec 34 40587 5270
spec 40844 51 40845
spec 40838 40588 40846
+ 40588 51
+ 40587 40848
+ 40830 51
+ 40603 40850
= 40851 40612
= 40850 1
+ 1916 40595
+ 12320 673
= 40855 40627
spec 40619 51 40620
spec 40856 11595 40857
+ 1916 40796
+ 12320 40799
= 40860 15568
refl 40859
law 40862
subst 40861 40796 40595 40797 40863
+ 40830 1
+ 12320 14306
= 40865 40866
+ 2615 5
+ 40868 1
= 40869 40616
all 40870
spec 23 1916 5270
spec 40871 11595 40872
spec 40867 51 40873
subst 40853 40859 40854 40864 40874
subst 40853 40854 40834 40858 40875
refl 40849
law 40877
subst 40852 40848 40834 40876 40878
+ 40831 1
+ 40603 40865
= 40880 40881
+ 40839 5
+ 40883 1
= 40884 40840
all 40885
spec 23 40587 5270
spec 40886 40588 40887
spec 40882 51 40888
subst 40833 40849 40835 40879 40889
subst 40833 40835 40590 40847 40890
s 40589
= 1 40832
+ 40589 0
s 40894
+ 40831 0
s 40896
= 40897 208
add0 40589
law 40899
refl 40895
law 40901
subst 40898 40894 40589 40900 40902
addS 40589 0
law 40904
subst 40833 40895 40892 40903 40905
refl 40829
law 40907
subst 40893 40829 40892 40906 40908
= 40583 208
= 40582 1
* 1 11595
+ 40912 5
+ 1 40913
* 17 40914
+ 12288 17
+ 5 40916
* 127 40917
= 40918 1
* 17 40913
+ 70 40920
* 127 40916
+ 163 40922
= 40923 1
+ 1916 40920
+ 12320 40922
= 40926 15568
= 40922 1
* 17 40912
+ 40929 69
* 127 12288
+ 40931 784
= 40932 1
+ 40587 69
+ 40603 784
= 40935 40612
refl 40934
law 40937
subst 40936 69 11595 12307 40938
= 40932 14415
= 40931 1
* 17 11595
* 1 40942
* 5 40022
= 40944 59
= 40022 1
* 11595 17
spec 12293 17 12299
* 69 17
= 40028 1653
refl 40949
law 40951
subst 40950 69 11595 12307 40952
= 1 40028
spec 12325 17 12331
subst 40954 40949 40942 40955 40952
subst 40946 40949 40947 40953 40956
subst 40946 40947 40586 40948 40957
refl 40943
law 40959
subst 40945 40942 40586 40958 40960
* 1916 11595
spec 26736 11595 26737
* 70 11595
* 163 2620
= 40965 25798
refl 40964
law 40967
subst 40966 70 1916 15578 40968
= 1 40965
spec 12296 11595 26746
subst 40970 40964 40929 40971 40968
subst 40941 40964 40962 40969 40972
subst 40941 40962 40943 40963 40973
subst 40941 40943 40587 40961 40974
refl 40930
law 40976
subst 40940 40929 40587 40975 40977
subst 40933 40934 40601 40939 40978
+ 12288 1
* 127 40980
+ 40931 391
= 40981 40982
spec 14428 40912 14429
spec 40983 5 40984
subst 40928 40930 40601 40979 40985
refl 40925
law 40987
subst 40927 40920 40601 40986 40988
+ 1 40922
= 40923 40990
refl 40921
law 40992
subst 40991 70 1916 15578 40993
subst 40924 40925 40607 40989 40994
spec 14428 1 14429
spec 38840 40913 40996
subst 40919 40921 40607 40995 40997
subst 40919 40607 40589 40622 40998
= 40582 391
= 40581 1
+ 40913 1
+ 40916 5
= 41003 1
+ 40912 13
+ 12288 8
+ 5 40980
= 41006 41007
* 17 12317
+ 41009 8
+ 41009 1
+ 5 41011
= 41010 41012
all 41013
spec 34 40912 5270
spec 41014 1 41015
spec 41008 5 41016
+ 40912 8
+ 12288 18
= 41019 40980
refl 41018
law 41021
subst 41020 8 13 18163 41022
+ 40916 1
+ 12288 25
= 41024 41025
+ 41009 5
+ 41027 1
= 41028 41010
all 41029
spec 23 40912 5270
spec 41030 5 41031
spec 41026 1 41032
subst 41004 41018 41005 41023 41033
subst 41004 41005 40914 41017 41034
= 40581 13
= 40580 1
* 5 40596
* 17 35426
= 41039 1
+ 5 40912
spec 14437 40912 14438
* 5 1916
+ 15679 41043
+ 14406 12321
= 41045 1
+ 5 41043
+ 17 12321
= 41048 25
= 12321 1
* 64 17
spec 21689 17 21691
* 59 17
= 11592 1653
refl 41053
law 41055
subst 41054 59 64 12410 41056
= 1 11592
spec 84 17 21700
subst 41058 41053 41043 41059 41056
subst 41050 41053 41051 41057 41060
subst 41050 41051 40912 41052 41061
refl 41047
law 41063
subst 41049 41043 40912 41062 41064
+ 1 12321
= 41045 41066
refl 41044
law 41068
subst 41067 15679 5 32377 41069
subst 41046 41047 41041 41065 41070
spec 38856 1916 38857
subst 41040 41044 41041 41071 41072
subst 41040 41041 40913 41042 41073
= 40580 70
refl 830
law 41076
subst 41075 829 40596 40789 41077
subst 41037 41038 40913 41074 41078
refl 831
law 41080
subst 41036 830 40913 41079 41081
subst 41001 41002 40914 41035 41082
refl 832
law 41084
subst 41000 831 40914 41083 41085
subst 40911 40915 40589 40999 41086
refl 833
law 41088
subst 40910 832 40589 41087 41089
subst 40584 40892 40829 40909 41090
subst 40584 40829 40590 40891 41091
subst 40584 40590 835 40828 41092
gen 41093
gen 41094
gen 41095
mp 839 40579 41096
intro 41097
* 34814 5
* 36286 1
s 41100
= 41099 41101
imp 41102 89
all 41103
imp 41104 89
imp 41105 89
all 41106
imp 41107 89
= 58 350
imp 41109 89
all 41110
spec 36988 208 5270
spec 677 1 5270
mp 677 41112 41113
spec 23254 127 23259
+ 208 5
= 41116 17
spec 844 5 5270
+ 6 17
= 41119 1
+ 51 13
+ 183 5
= 1 41122
= 41122 1
+ 14401 5
= 41125 1
+ 51 18
= 41127 673
refl 5377
law 41129
subst 41128 8 13 18163 41130
+ 14401 1
= 41132 15459
spec 5379 5 5380
spec 41133 1 41134
subst 41126 5377 41121 41131 41135
= 41122 13
refl 7
law 41138
subst 41137 6 5375 14459 41139
subst 41124 5376 41121 41136 41140
subst 41123 7 41121 41141 41139
+ 673 5
spec 5379 1 5380
spec 5378 5 41144
= 41119 42
refl 41116
law 41147
subst 41146 208 673 34015 41148
subst 41120 41143 41121 41145 41149
subst 41120 41121 7 41142 41150
subst 41120 7 17 5270 41151
mp 41117 41118 41152
intro 41153
mp 846 41115 41154
mp 4589 41155 5270
mp 1443 41114 41156
* 37130 5
s 40502
= 41158 41159
imp 41160 89
all 41161
imp 41162 89
imp 41163 89
all 41164
imp 41165 89
* 34814 1
* 34813 34813
* 34813 41168
s 41169
= 41167 41170
imp 41171 89
all 41172
= 673 34813
imp 41174 89
all 41175
imp 41176 89
spec 782 807 5270
spec 24300 350 24301
mp 24290 41179 24303
mp 9667 41180 5270
mp 41177 41178 41181
* 351 324
s 41183
* 41184 5
s 40487
= 41185 41186
imp 41187 89
all 41188
imp 41189 89
imp 41190 89
all 41191
imp 41192 89
* 540 37129
* 15990 41194
+ 41195 5
* 37130 41196
= 41197 41159
imp 41198 89
all 41199
imp 41200 89
* 348 34813
* 10684 41202
+ 41203 1
spec 41191 41204 5270
* 34814 41204
* 36286 41203
s 41207
= 41206 41208
spec 41199 41203 5270
= 41197 1
* 34814 41203
+ 41212 41167
* 37130 41195
+ 41214 41158
= 41215 1
+ 41212 41170
* 37129 37129
* 37129 41218
s 41219
+ 41214 41220
= 41221 1
* 935 41203
s 41223
+ 41212 41224
* 20004 41195
s 41226
+ 41214 41227
= 41228 1
+ 34814 935
* 41230 41203
s 41231
+ 37130 20004
* 41233 41195
s 41234
* 1 41195
s 41236
= 41235 41237
= 1 36315
= 36315 1
+ 348 183
* 41241 476
s 41242
+ 540 348
* 41244 304
s 41245
= 41246 1
+ 34813 935
s 41248
= 1 41233
+ 37130 1
+ 37129 1
s 41252
= 41251 41253
spec 11 34813 5270
spec 41254 935 41255
refl 41230
law 41257
subst 41250 41230 41249 41256 41258
= 41246 208
* 41244 1
+ 986 739
= 41261 41262
+ 351 5
* 41264 1
+ 29832 59
= 41265 41266
all 41267
spec 80 348 5270
spec 41268 183 41269
spec 41263 476 41270
refl 41243
law 41272
subst 41260 41242 41248 41271 41273
subst 41247 41249 41230 41259 41274
s 19999
= 36315 41276
+ 348 17
s 41278
= 1 41244
addS 348 17
law 41281
refl 41241
law 41283
subst 41280 41241 41279 41282 41284
= 351 208
+ 540 127
= 1 41287
refl 41278
law 41289
subst 41288 41278 142 5270 41290
refl 540
law 41292
subst 41286 142 41278 41291 41293
subst 23152 41279 41241 41285 41294
refl 36286
law 41296
subst 41277 540 41241 41295 41297
subst 41240 41243 41230 41275 41298
subst 41239 36286 41230 41299 41297
refl 41232
law 41301
subst 41238 41230 36286 41300 41302
+ 41212 41223
s 41304
+ 41214 41226
s 41306
= 41307 208
= 1 41234
* 41233 1
* 37130 1
* 20004 1
+ 41311 41312
= 41310 41313
+ 41184 5
* 41315 1
* 41184 1
+ 41317 59
= 41316 41318
all 41319
spec 80 34814 5270
spec 41320 935 41321
spec 41314 41203 41322
refl 41231
law 41324
subst 41309 41231 41304 41323 41325
refl 41305
law 41327
subst 41308 41304 41231 41326 41328
addS 41212 41223
law 41330
subst 41229 41305 41232 41329 41331
subst 41229 41232 41208 41303 41332
+ 41214 208
= 41221 41334
= 1 41226
= 41226 1
* 183 10684
* 476 41202
* 41338 41339
* 304 41194
* 1 41341
= 41342 41219
* 348 15990
= 1 41344
= 41344 1
* 348 483
* 540 35968
= 41348 986
refl 41347
law 41350
subst 41349 483 476 5270 41351
+ 12288 12320
+ 11595 41353
+ 5 41354
= 1 41348
= 41348 1
+ 5 11595
* 15456 41358
* 15614 39379
= 41360 1
+ 41358 41353
+ 39379 1
+ 17 14306
= 41363 41364
spec 8133 11595 8134
spec 41365 41353 41366
* 51 41358
* 127 41358
+ 41368 41369
* 51 39379
* 142 39379
+ 41371 41372
= 41373 1
+ 41358 41369
+ 39379 41372
= 41376 41363
= 41372 1
+ 12320 12288
spec 35432 12288 35433
* 127 11595
+ 163 41381
* 142 2620
+ 161 41383
= 41384 1
+ 12320 41381
+ 2615 41383
= 41387 35430
= 41383 1
* 5 784
* 17 2492
= 41391 70
refl 41390
law 41393
subst 41392 784 2620 12353 41394
* 12320 17
spec 25858 17 25859
* 163 17
* 161 127
= 41399 1653
refl 41398
law 41401
subst 41400 163 12320 12341 41402
= 1 41399
spec 31937 17 31938
subst 41404 41398 41381 41405 41402
subst 41389 41398 41396 41403 41406
subst 41389 41396 41390 41397 41407
subst 41389 41390 12288 41395 41408
refl 41386
law 41410
subst 41388 41381 12288 41409 41411
+ 1 41383
= 41384 41413
refl 41382
law 41415
subst 41414 163 12320 12341 41416
subst 41385 41386 41379 41412 41417
* 142 25
+ 161 1391
= 41419 41420
* 350 8
+ 2397 1834
= 41422 41423
all 41424
spec 74 127 5270
spec 41425 5 41426
spec 41421 11595 41427
subst 41378 41382 41379 41418 41428
subst 41378 41379 41353 41380 41429
refl 41375
law 41431
subst 41377 41369 41353 41430 41432
+ 1 41372
= 41373 41434
= 41371 1
* 51 11595
+ 289 41437
+ 23610 40099
= 41439 1
+ 5 41437
+ 17 40099
= 41442 25
spec 56 11595 5270
refl 41441
law 41445
subst 41443 41437 11595 41444 41446
+ 1 40099
= 41439 41448
refl 41438
law 41450
subst 41449 289 5 35580 41451
subst 41440 41441 41358 41447 41452
spec 40119 11595 40120
subst 41436 41438 41358 41453 41454
refl 41370
law 41456
subst 41435 41368 41358 41455 41457
subst 41374 41375 41362 41433 41458
spec 35587 41358 35588
subst 41361 41370 41362 41459 41460
subst 41361 41362 41355 41367 41461
* 15456 483
* 15614 35968
= 41464 35585
= 35968 1
* 14401 5
* 15456 17
= 41468 1
+ 289 69
+ 23610 784
= 41471 1
+ 5 69
+ 17 784
= 41474 25
refl 41473
law 41476
subst 41475 69 11595 12307 41477
= 41471 14415
refl 41470
law 41480
subst 41479 289 5 35580 41481
subst 41472 41473 41358 41478 41482
spec 20114 5 20115
subst 41469 41470 41358 41483 41484
= 35968 1916
refl 483
law 41487
subst 41486 183 14401 20160 41488
subst 41466 41467 41358 41485 41489
refl 41463
law 41491
subst 41465 483 41358 41490 41492
* 1 35968
= 41348 41494
subst 41495 348 15456 35604 41351
subst 41357 41463 41359 41493 41496
subst 41357 41359 41355 41462 41497
subst 41356 41347 41355 41498 41351
* 14401 35563
+ 17 2615
* 15456 41501
= 41502 1
+ 11595 12288
+ 35563 41504
+ 2620 41009
+ 41501 41506
= 41507 1
+ 12320 41504
+ 5 41509
+ 2615 41506
+ 17 41511
= 41512 25
= 41511 1
+ 11595 41379
+ 2615 41009
+ 2620 41516
= 41517 14306
refl 41515
law 41519
subst 41518 41379 41353 41380 41520
+ 2615 14306
+ 2620 35430
= 41522 41523
+ 1311 8
+ 1311 1
+ 5 41526
= 41525 41527
all 41528
spec 34 12320 5270
spec 41529 11595 41530
spec 41524 12288 41531
subst 41514 41515 41354 41521 41532
refl 41510
law 41534
subst 41513 41509 41354 41533 41535
+ 41501 1
+ 17 35430
= 41537 41538
spec 8133 12320 8134
spec 41539 41504 41540
subst 41508 41510 41355 41536 41541
* 51 35563
* 17 35563
+ 41543 41544
* 51 41501
* 127 41501
+ 41546 41547
= 41548 1
+ 35563 41544
+ 41501 41547
= 41551 41537
= 41547 1
+ 69 12321
+ 784 12322
= 41555 1
+ 11595 12321
+ 2620 12322
= 41558 14306
refl 41557
law 41560
subst 41559 12321 12288 12335 41561
+ 1 12322
= 41555 41563
refl 41554
law 41565
subst 41564 69 11595 12307 41566
subst 41556 41557 41504 41562 41567
* 127 25
+ 784 391
= 41569 41570
spec 14428 5 14429
spec 41571 12320 41572
subst 41553 41554 41504 41568 41573
refl 41550
law 41575
subst 41552 41544 41504 41574 41576
+ 1 41547
= 41548 41578
= 41546 1
+ 289 40729
* 51 2615
+ 23610 41582
= 41583 1
+ 5 40729
+ 17 41582
= 41586 25
spec 56 12320 5270
refl 41585
law 41589
subst 41587 40729 12320 41588 41590
+ 1 41582
= 41583 41592
refl 41581
law 41594
subst 41593 289 5 35580 41595
subst 41584 41585 35563 41591 41596
spec 40119 12320 40120
subst 41580 41581 35563 41597 41598
refl 41545
law 41600
subst 41579 41543 35563 41599 41601
subst 41549 41550 41505 41577 41602
spec 20114 35563 20115
subst 41503 41545 41505 41603 41604
subst 41503 41505 41355 41542 41605
* 14401 10684
* 15456 15990
= 41608 20112
refl 41607
law 41610
subst 41609 10684 35563 35608 41611
* 1 15990
= 41344 41613
refl 41338
law 41615
subst 41614 183 14401 20160 41616
subst 41346 41607 41500 41612 41617
subst 41346 41500 41355 41606 41618
subst 41346 41355 41347 41499 41619
subst 41346 41347 34813 41352 41620
subst 41345 41338 34813 41621 41616
* 37129 1
= 41623 41219
= 1 41341
= 41341 1
* 476 348
* 41627 34813
* 304 540
* 41629 37129
* 1 37129
= 41630 41631
spec 23113 348 23114
refl 41628
law 41634
subst 41632 41627 34813 41633 41635
= 1 41630
* 41629 1
* 304 986
= 41638 41639
spec 28284 348 28285
spec 41640 34813 41641
subst 41637 41628 41339 41642 41635
subst 41626 41628 41168 41636 41643
refl 41339
law 41645
subst 41625 41339 41168 41644 41646
refl 41169
law 41648
subst 41624 41168 41339 41647 41649
subst 41343 34813 41338 41622 41650
* 15990 1
* 20004 41652
* 41344 2757
= 41653 41654
* 36270 59
* 983 5131
= 41656 41657
all 41658
* 16008 59
* 352 70
= 41660 41661
all 41662
all 41663
spec 790 183 5270
spec 41664 476 41665
spec 41659 10684 41666
spec 41655 41202 41667
subst 41337 41340 41169 41651 41668
refl 41223
law 41670
subst 41336 41223 41169 41669 41671
refl 41217
law 41673
subst 41335 41169 41223 41672 41674
subst 41222 41225 41208 41333 41675
+ 41214 1
= 41215 41677
refl 41213
law 41679
subst 41678 41167 41170 5270 41680
subst 41216 41217 41208 41676 41681
+ 41195 1
* 37130 41683
+ 41214 41311
= 41684 41685
* 41184 8
+ 41185 41317
= 41687 41688
all 41689
spec 74 34814 5270
spec 41690 41203 41691
spec 41686 1 41692
subst 41211 41213 41208 41682 41693
mp 41209 41210 41694
intro 41695
mp 41201 41205 41696
intro 41697
mp 41193 5270 41698
intro 41699
gen 41700
mp 41173 41182 41701
intro 41702
dne 41703
mp 41166 5270 41704
intro 41705
gen 41706
mp 41111 41157 41707
intro 41708
dne 41709
mp 41108 5270 41710
intro 41711
gen 41712
mp 424 5270 41713
intro 41714
dne 41715
intro 41716
intro 41717
intro 41718
intro 41719
gen 41720
gen 41721
gen 41722
gen 41723
mp 828 41098 41724
intro 41725
* 2492 69
= 41727 1
* 127 83
* 127 69
* 142 41730
= 41731 1
* 127 21688
* 161 163
= 1 41734
spec 31937 70 31938
refl 786
law 41737
subst 41735 786 41733 41736 41738
= 41731 1391
= 41730 1
= 1 12336
= 12336 1
= 12336 70
refl 21688
law 41745
subst 41744 70 1916 15578 41746
subst 41743 41043 40912 41062 41747
subst 41742 21688 40912 41748 41746
* 17 64
= 41381 1
= 41390 59
refl 2853
law 41753
subst 41752 69 11595 12307 41754
* 1916 5
spec 26736 5 26737
* 70 5
= 41398 1916
refl 41758
law 41760
subst 41759 70 1916 15578 41761
= 1 41398
spec 12296 5 26746
subst 41763 41758 41750 41764 41761
subst 41751 41758 41756 41762 41765
subst 41751 41756 2853 41757 41766
subst 41751 2853 40912 41755 41767
= 41730 391
refl 83
law 41770
subst 41769 59 64 12410 41771
subst 41741 41750 40912 41768 41772
subst 41741 40912 21688 41749 41773
refl 41729
law 41775
subst 41740 83 21688 41774 41776
subst 41732 41733 786 41739 41777
spec 40036 59 40037
subst 41728 41729 786 41778 41779
gen 41780
gen 41781
gen 41782
gen 41783
mp 791 41726 41784
intro 41785
* 17 40585
s 41787
= 2215 41788
imp 41789 89
all 41790
imp 41791 89
s 59
* 6 41793
= 41794 777
spec 41790 41793 5270
s 64
* 208 41797
* 1 1
* 1 41799
s 41800
= 41798 41801
* 6 5
s 41803
* 21984 41804
= 41805 1
+ 41799 41800
+ 41799 41807
+ 41799 41808
+ 1 41809
+ 1 41810
+ 1 41811
+ 51 41812
+ 51 41813
* 208 208
* 208 41815
s 41816
* 6 6
* 6 41818
s 41819
= 1 41820
= 41820 1
+ 41813 51
+ 775 776
+ 775 41824
+ 775 41825
+ 5 41826
+ 5 41827
+ 5 41828
+ 51 41829
+ 41830 51
= 41831 1
+ 41812 51
+ 51 41833
+ 41829 51
+ 51 41835
= 41836 673
= 41835 1
+ 51 41811
+ 1 41839
spec 18116 41811 18118
+ 41811 51
+ 1 41842
+ 41828 51
+ 5 41844
= 41845 8
= 41844 1
+ 51 41810
+ 1 41848
spec 18116 41810 18118
+ 41810 51
+ 1 41851
+ 41827 51
+ 5 41853
= 41854 8
= 41853 1
+ 51 41809
+ 1 41857
spec 18116 41809 18118
+ 41809 51
+ 1 41860
+ 41826 51
+ 5 41862
= 41863 8
= 41862 1
+ 51 41808
+ 41799 41866
+ 775 673
+ 775 1
+ 51 41869
= 41868 41870
+ 40585 8
+ 40585 1
+ 5 41873
= 41872 41874
all 41875
spec 34 41799 5270
spec 41876 51 41877
spec 41871 41808 41878
+ 41808 51
+ 41799 41880
+ 41825 51
+ 775 41882
= 41883 41869
= 41882 1
+ 51 41807
+ 41799 41886
spec 41871 41807 41878
+ 41807 51
+ 41799 41889
+ 41824 51
+ 775 41891
= 41892 41869
= 41891 1
+ 51 41800
+ 41799 41895
spec 41871 41800 41878
+ 41800 51
+ 41799 41898
+ 776 51
+ 775 41900
= 41901 41869
+ 776 1
+ 1 776
= 41903 41904
spec 15 41800 5270
spec 41905 51 41906
refl 41899
law 41908
subst 41902 41898 41895 41907 41909
+ 41824 1
+ 775 41903
= 41911 41912
+ 40585 5
+ 41914 1
= 41915 41872
all 41916
spec 23 41799 5270
spec 41917 41800 41918
spec 41913 51 41919
subst 41894 41899 41896 41910 41920
subst 41894 41896 41886 41897 41921
refl 41890
law 41923
subst 41893 41889 41886 41922 41924
+ 41825 1
+ 775 41911
= 41926 41927
spec 41917 41807 41918
spec 41928 51 41929
subst 41885 41890 41887 41925 41930
subst 41885 41887 41866 41888 41931
refl 41881
law 41933
subst 41884 41880 41866 41932 41934
+ 41826 1
+ 775 41926
= 41936 41937
spec 41917 41808 41918
spec 41938 51 41939
subst 41865 41881 41867 41935 41940
subst 41865 41867 41857 41879 41941
refl 41861
law 41943
subst 41864 41860 41857 41942 41944
+ 41827 1
+ 5 41936
= 41946 41947
spec 22 41809 18131
spec 41948 51 41949
subst 41856 41861 41858 41945 41950
subst 41856 41858 41848 41859 41951
refl 41852
law 41953
subst 41855 41851 41848 41952 41954
+ 41828 1
+ 5 41946
= 41956 41957
spec 22 41810 18131
spec 41958 51 41959
subst 41847 41852 41849 41955 41960
subst 41847 41849 41839 41850 41961
refl 41843
law 41963
subst 41846 41842 41839 41962 41964
+ 41829 1
+ 5 41956
= 41966 41967
spec 22 41811 18131
spec 41968 51 41969
subst 41838 41843 41840 41965 41970
subst 41838 41840 41813 41841 41971
refl 41834
law 41973
subst 41837 41833 41813 41972 41974
+ 41830 1
+ 51 41966
= 41976 41977
spec 5379 41812 5380
spec 41978 51 41979
subst 41832 41834 41814 41975 41980
s 41813
= 1 41831
+ 41813 0
s 41984
+ 41830 0
s 41986
= 41987 208
add0 41813
law 41989
refl 41985
law 41991
subst 41988 41984 41813 41990 41992
addS 41813 0
law 41994
subst 41832 41985 41982 41993 41995
refl 41823
law 41997
subst 41983 41823 41982 41996 41998
= 41820 208
= 41819 1
+ 1 41799
+ 1 42002
+ 51 42003
* 673 42004
+ 5 775
+ 5 42006
+ 51 42007
* 5375 42008
= 42009 1
+ 1 41808
+ 42004 42011
+ 5 41825
+ 42008 42013
= 42014 1
+ 42003 42011
+ 51 42016
+ 42007 42013
+ 51 42018
= 42019 673
= 42018 1
+ 42002 42011
+ 1 42022
+ 42006 42013
+ 5 42024
= 42025 8
= 42024 1
+ 41799 42011
+ 1 42028
+ 775 42013
+ 5 42030
= 42031 8
+ 775 8
+ 5 41869
= 42033 42034
spec 41876 1 41877
spec 42035 41808 42036
refl 42029
law 42038
subst 42032 42028 41810 42037 42039
+ 42006 1
= 42041 42034
spec 22 41799 18131
spec 42042 42011 42043
subst 42027 42029 41811 42040 42044
refl 42023
law 42046
subst 42026 42022 41811 42045 42047
+ 42007 1
+ 5 42041
= 42049 42050
spec 22 42002 18131
spec 42051 42011 42052
subst 42021 42023 41812 42048 42053
refl 42017
law 42055
subst 42020 42016 41812 42054 42056
+ 42008 1
+ 51 42049
= 42058 42059
spec 5379 42003 5380
spec 42060 42011 42061
subst 42015 42017 41813 42057 42062
* 51 42004
* 1 42004
+ 42064 42065
* 51 42008
* 5 42008
+ 42067 42068
= 42069 1
+ 42004 42065
+ 42008 42068
= 42072 42058
= 42068 1
* 1 42003
+ 52 42075
* 5 42007
+ 15679 42077
= 42078 1
+ 1 42075
+ 5 42077
= 42081 8
= 42077 1
* 1 42002
+ 41799 42084
* 5 42006
+ 775 42086
= 42087 41869
* 5 8
+ 775 59
= 42089 42090
spec 73 1 15689
spec 42091 41799 42092
refl 42085
law 42094
subst 42088 42084 41807 42093 42095
spec 42091 42002 42092
subst 42083 42085 41808 42096 42097
refl 42080
law 42099
subst 42082 42075 41808 42098 42100
+ 1 42077
= 42078 42102
refl 42076
law 42104
subst 42103 52 1 15697 42105
subst 42079 42080 42011 42101 42106
spec 15704 42003 15705
subst 42074 42076 42011 42107 42108
refl 42071
law 42110
subst 42073 42065 42011 42109 42111
+ 1 42068
= 42069 42113
= 42067 1
* 51 42003
+ 5398 42116
* 51 42007
+ 5398 42118
= 42119 1
+ 51 42116
+ 51 42118
= 42122 673
= 42118 1
* 51 42002
+ 55 42125
* 51 42006
+ 289 42127
= 42128 1
+ 1 42125
+ 5 42127
= 42131 8
= 42127 1
* 51 41799
+ 55 42134
* 51 775
+ 289 42136
= 42137 1
+ 1 42134
+ 5 42136
= 42140 8
spec 56 41799 5270
refl 42139
law 42143
subst 42141 42134 41799 42142 42144
+ 1 42136
= 42137 42146
refl 42135
law 42148
subst 42147 55 1 15599 42149
subst 42138 42139 42002 42145 42150
spec 5425 1 5426
spec 5424 41799 42152
subst 42133 42135 42002 42151 42153
refl 42130
law 42155
subst 42132 42125 42002 42154 42156
+ 1 42127
= 42128 42158
refl 42126
law 42160
subst 42159 55 1 15599 42161
subst 42129 42130 42003 42157 42162
spec 5424 42002 42152
subst 42124 42126 42003 42163 42164
refl 42121
law 42166
subst 42123 42116 42003 42165 42167
+ 1 42118
= 42119 42169
refl 42117
law 42171
subst 42170 5398 51 5409 42172
subst 42120 42121 42004 42168 42173
spec 5421 42003 5427
subst 42115 42117 42004 42174 42175
refl 42066
law 42177
subst 42114 42064 42004 42176 42178
subst 42070 42071 42012 42112 42179
spec 5456 1 5457
spec 5455 42004 42181
subst 42010 42066 42012 42180 42182
subst 42010 42012 41813 42063 42183
* 673 41815
* 5375 41818
= 42186 5453
= 41818 1
* 673 673
* 5375 5375
= 42190 1
+ 673 42002
spec 5378 42002 41144
* 1 673
+ 5419 42194
* 51 5375
* 5 5375
+ 42196 42197
= 42198 1
+ 673 42194
+ 5375 42197
= 42201 5376
= 42197 1
+ 52 41799
+ 15679 775
+ 1 775
= 42205 42206
refl 42204
law 42208
subst 42207 52 1 15697 42209
spec 15704 1 15705
subst 42203 42204 42002 42210 42211
refl 42200
law 42213
subst 42202 42194 42002 42212 42214
+ 1 42197
= 42198 42216
= 42196 1
+ 5398 289
= 42219 1
+ 51 55
+ 51 289
= 42222 673
refl 42221
law 42224
subst 42223 55 1 15599 42225
+ 1 289
= 42219 42227
refl 5420
law 42229
subst 42228 5398 51 5409 42230
subst 42220 42221 673 42226 42231
spec 5421 1 5427
subst 42218 5420 673 42232 42233
refl 42195
law 42235
subst 42217 5419 673 42234 42236
subst 42199 42200 42192 42215 42237
spec 5455 673 42181
subst 42191 42195 42192 42238 42239
subst 42191 42192 42004 42193 42240
* 673 208
* 5375 6
= 42243 5453
refl 42242
law 42245
subst 42244 208 673 34015 42246
* 1 6
= 41818 42248
refl 41815
law 42250
subst 42249 208 673 34015 42251
subst 42188 42242 42189 42247 42252
subst 42188 42189 42004 42241 42253
refl 42185
law 42255
subst 42187 41815 42004 42254 42256
* 1 41818
= 41819 42258
refl 41816
law 42260
subst 42259 208 673 34015 42261
subst 42001 42185 42005 42257 42262
subst 42001 42005 41813 42184 42263
refl 41817
law 42265
subst 42000 41816 41813 42264 42266
subst 41822 41982 41823 41999 42267
subst 41822 41823 41814 41981 42268
subst 41821 41817 41814 42269 42266
+ 51 42002
* 5373 42271
+ 51 5375
+ 51 42006
* 42273 42274
= 42275 1
+ 1 42011
+ 51 42277
+ 42271 42278
+ 5 42013
+ 51 42280
+ 42274 42281
= 42282 1
+ 42002 42278
+ 51 42284
+ 42006 42281
+ 51 42286
= 42287 673
= 42286 1
+ 41799 42278
+ 1 42290
+ 775 42281
+ 5 42292
= 42293 8
= 42292 1
+ 41799 42277
+ 51 42296
+ 775 42280
+ 51 42298
= 42299 673
= 42298 1
spec 42035 42011 42036
subst 42301 42029 41811 42040 42302
refl 42297
law 42304
subst 42300 42296 41811 42303 42305
spec 41871 42277 41878
subst 42295 42297 41839 42306 42307
refl 42291
law 42309
subst 42294 42290 41839 42308 42310
spec 42042 42278 42043
subst 42289 42291 41840 42311 42312
subst 42289 41840 41813 41841 42313
refl 42285
law 42315
subst 42288 42284 41813 42314 42316
+ 42274 1
+ 51 42041
= 42318 42319
spec 5379 42002 5380
spec 42320 42278 42321
subst 42283 42285 41814 42317 42322
* 51 42271
* 673 42271
+ 42324 42325
* 51 42274
* 5375 42274
+ 42327 42328
= 42329 1
+ 42271 42325
+ 42274 42328
= 42332 42318
= 42328 1
+ 1 41807
+ 42271 42335
+ 5 41824
+ 42274 42337
= 42338 1
+ 42002 42335
+ 51 42340
+ 42006 42337
+ 51 42342
= 42343 673
= 42342 1
+ 41799 42335
+ 1 42346
+ 775 42337
+ 5 42348
= 42349 8
spec 42035 41807 42036
refl 42347
law 42352
subst 42350 42346 42011 42351 42353
spec 42042 42335 42043
subst 42345 42347 42277 42354 42355
refl 42341
law 42357
subst 42344 42340 42277 42356 42358
spec 42320 42335 42321
subst 42339 42341 42278 42359 42360
* 1 42271
+ 42324 42362
* 5 42274
+ 42327 42364
= 42365 1
+ 42271 42362
+ 42274 42364
= 42368 42318
= 42364 1
+ 52 42084
+ 15679 42086
= 42372 1
+ 1 42084
+ 5 42086
= 42375 8
refl 42374
law 42377
subst 42376 42084 41807 42093 42378
+ 1 42086
= 42372 42380
refl 42371
law 42382
subst 42381 52 1 15697 42383
subst 42373 42374 42335 42379 42384
spec 15704 42002 15705
subst 42370 42371 42335 42385 42386
refl 42367
law 42388
subst 42369 42362 42335 42387 42389
+ 1 42364
= 42365 42391
= 42327 1
+ 5398 42125
+ 5398 42127
= 42395 1
+ 51 42125
+ 51 42127
= 42398 673
refl 42397
law 42400
subst 42399 42125 42002 42154 42401
= 42395 42158
refl 42394
law 42404
subst 42403 5398 51 5409 42405
subst 42396 42397 42271 42402 42406
spec 5421 42002 5427
subst 42393 42394 42271 42407 42408
refl 42363
law 42410
subst 42392 42324 42271 42409 42411
subst 42366 42367 42336 42390 42412
spec 5455 42271 42181
subst 42334 42363 42336 42413 42414
subst 42334 42336 42278 42361 42415
refl 42331
law 42417
subst 42333 42325 42278 42416 42418
+ 1 42328
= 42329 42420
refl 42326
law 42422
subst 42421 42324 42271 42409 42423
subst 42330 42331 42279 42419 42424
* 42273 1
+ 55 5453
= 42426 42427
spec 5456 673 5457
spec 42428 42271 42429
subst 42276 42326 42279 42425 42430
subst 42276 42279 41814 42323 42431
* 208 1
s 42433
* 5373 42434
* 42273 41804
= 42436 42426
= 41804 1
+ 42002 51
+ 42006 51
= 42440 1
+ 51 41799
+ 1 42442
spec 18116 41799 18118
+ 41799 51
+ 1 42445
+ 775 51
+ 5 42447
= 42448 8
= 41869 42206
spec 15 41799 5270
spec 42450 51 42451
refl 42446
law 42453
subst 42449 42445 42442 42452 42454
spec 42042 51 42043
subst 42441 42446 42443 42455 42456
subst 42441 42443 42271 42444 42457
s 42002
= 1 42440
+ 42002 0
s 42461
+ 42006 0
s 42463
= 42464 208
add0 42002
law 42466
refl 42462
law 42468
subst 42465 42461 42002 42467 42469
addS 42002 0
law 42471
subst 42441 42462 42459 42470 42472
refl 42439
law 42474
subst 42460 42439 42459 42473 42475
= 41804 208
= 41803 1
* 673 1
* 5375 5
= 42480 1
+ 55 41799
+ 289 775
= 42483 42206
refl 42482
law 42485
subst 42484 55 1 15599 42486
spec 5455 1 42181
subst 42481 42482 42002 42487 42488
= 41803 64
refl 42433
law 42491
subst 42490 208 673 34015 42492
subst 42478 42479 42002 42489 42493
refl 42434
law 42495
subst 42477 42433 42002 42494 42496
subst 42438 42459 42439 42476 42497
subst 42438 42439 42271 42458 42498
refl 42435
law 42500
subst 42437 42434 42271 42499 42501
* 1 41804
= 41805 42503
s 208
= 21984 1
+ 673 51
+ 5375 51
= 42508 1
+ 51 3611
+ 51 14436
= 42511 673
refl 42510
law 42513
subst 42512 3611 673 33994 42514
spec 5378 51 41144
subst 42509 42510 5373 42515 42516
s 673
= 1 42508
+ 673 0
s 42520
+ 5375 0
s 42522
= 42523 208
add0 673
law 42525
refl 42521
law 42527
subst 42524 42520 673 42526 42528
addS 673 0
law 42530
subst 42509 42521 42518 42529 42531
refl 42507
law 42533
subst 42519 42507 42518 42532 42534
= 21984 208
refl 42505
law 42537
subst 42536 208 673 34015 42538
subst 42506 42518 42507 42535 42539
subst 42506 42507 5373 42517 42540
* 42505 42434
refl 42542
law 42543
subst 42504 42505 5373 42541 42544
subst 41806 42435 42272 42502 42545
subst 41806 42272 41814 42432 42546
subst 41806 41814 41817 42270 42547
subst 41802 208 5 33631 42548
mp 41795 41796 42549
intro 42550
mp 41792 5270 42551
intro 42552
gen 42553
mp 211 33624 42554
intro 42555
dne 42556
intro 42557
gen 42558
mp 783 41786 42559
intro 42560
spec 213 1 5270
mp 207 42562 23303
intro 42563
gen 42564
mp 774 42561 42565
intro 42566
imp 761 89
all 42568
= 37515 17
imp 42570 89
all 42571
imp 42572 89
imp 42573 89
imp 1031 42574
imp 42575 89
imp 42576 89
all 42577
imp 42578 89
* 208 5
spec 751 42580 5270
spec 42579 17 42581
imp 1039 89
all 42583
imp 42584 89
spec 42583 1 5270
imp 37522 1039
* 808 1
+ 42588 5
= 42589 476
imp 42590 89
all 42591
imp 42592 89
imp 42593 89
imp 34550 42594
imp 42595 89
imp 42596 34559
all 42597
= 754 304
imp 42599 89
all 42600
imp 42601 89
imp 42602 89
imp 314 42603
imp 42604 89
= 304 316
imp 42606 89
all 42607
imp 42608 89
imp 42609 89
imp 314 42610
imp 42611 89
imp 42605 42612
all 42613
all 42614
spec 765 127 5270
spec 42615 17 42616
spec 42598 5 42617
spec 42587 1 42618
mp 761 42619 5270
mp 323 42586 42620
intro 42621
mp 42585 5270 42622
intro 42623
gen 42624
mp 42569 42582 42625
intro 42626
dne 42627
gen 42628
gen 42629
gen 42630
mp 772 42567 42631
intro 42632
mp 760 5270 37661
intro 42634
dne 42635
mp 314 5270 42636
mp 758 5270 5270
intro 42638
intro 42639
mp 760 5270 42640
intro 42641
dne 42642
spec 887 1 5270
= 1 37674
subst 42645 754 142 5270 37682
subst 12915 754 316 37683 42646
mp 317 42644 42647
intro 42648
mp 889 5270 42649
intro 42650
gen 42651
mp 757 42643 42652
intro 42653
dne 42654
mp 320 42637 42655
intro 42656
intro 42657
gen 42658
gen 42659
gen 42660
gen 42661
mp 766 42633 42662
intro 42663
= 740 183
imp 42665 89
all 42666
imp 42667 89
imp 42668 89
imp 738 42669
imp 42670 89
imp 42671 89
all 42672
imp 42673 89
imp 750 42674
all 42675
= 33636 0
imp 42677 89
all 42678
imp 42679 89
imp 42680 89
imp 33635 42681
imp 42682 89
imp 42683 89
all 42684
imp 42685 89
ind 750
+ 58 0
= 42688 0
imp 42689 89
all 42690
imp 42691 89
imp 42692 89
imp 677 42693
imp 42694 89
spec 42684 0 5270
mp 677 5270 41113
* 208 0
+ 42698 0
= 42699 0
spec 42690 0 5270
* 6 0
+ 42702 0
= 42703 1
mul0 208
law 42705
add0 42698
law 42707
subst 42704 42698 0 42706 42708
mp 42700 42701 42709
intro 42710
mp 42692 42697 42711
intro 42712
mp 42695 42696 42713
intro 42714
mp 42686 42687 42715
+ 986 5
= 42717 348
imp 42718 89
all 42719
imp 42720 89
imp 42721 89
imp 26890 42722
imp 42723 89
imp 42724 89
all 42725
imp 42726 89
mp 744 5270 5270
intro 42728
intro 42729
mp 746 5270 42730
intro 42731
dne 42732
+ 29832 5
= 42734 540
imp 42735 89
all 42736
imp 42737 89
imp 42738 89
imp 33662 42739
imp 42740 89
imp 42741 89
all 42742
imp 42743 89
= 6 348
imp 42745 89
= 34757 540
imp 42747 89
all 42748
imp 42749 89
+ 986 183
= 42751 348
imp 42752 89
all 42753
imp 42754 89
imp 42755 89
imp 42750 42756
imp 42757 89
spec 42742 6 5270
imp 14435 89
= 34762 5
imp 42761 89
all 42762
imp 42763 89
imp 42760 42764
imp 13893 42765
spec 225 6 5270
spec 42766 348 42767
mp 36895 42768 5270
mp 42746 42769 5270
mp 42750 5270 42770
+ 739 6
= 42772 183
spec 42753 1 5270
+ 983 183
= 42775 1
s 740
s 37704
= 42778 208
refl 42777
law 42780
subst 42779 740 17 5270 42781
addS 739 5
law 42783
subst 42776 42777 183 42782 42784
mp 42773 42774 42785
intro 42786
mp 42755 42771 42787
intro 42788
mp 42758 42759 42789
intro 42790
mp 42744 5270 42791
intro 42792
+ 986 0
= 42794 348
imp 42795 89
all 42796
imp 42797 89
imp 42798 89
imp 24294 42799
imp 42800 89
spec 42742 0 5270
spec 677 127 5270
mp 24294 5270 42803
* 348 208
+ 42805 0
= 42806 183
spec 42796 208 5270
+ 38119 0
= 42809 1
+ 739 348
= 37965 1
+ 64 1
+ 64 183
= 42813 42814
= 1 540
= 1 183
refl 6
law 42818
subst 42817 6 348 5270 42819
subst 42816 348 6 42820 14321
+ 58 6
refl 42822
law 42823
subst 42815 6 348 42821 42824
subst 42812 42772 183 42785 42825
mulS 348 1
law 42827
add0 42805
law 42829
subst 42810 42805 42811 42828 42830
subst 42810 42811 183 42826 42831
mp 42807 42808 42832
intro 42833
mp 42798 42804 42834
intro 42835
mp 42801 42802 42836
intro 42837
mp 42744 5270 42838
intro 42839
mp 42746 42793 42840
intro 42841
dne 42842
mp 42744 5270 42843
intro 42844
gen 42845
mp 743 42733 42846
intro 42847
dne 42848
intro 42849
mp 746 5270 37857
intro 42851
dne 42852
mp 738 42850 42853
mp 42727 5270 42854
intro 42855
gen 42856
mp 749 5270 42857
intro 42858
dne 42859
intro 42860
gen 42861
mp 42676 42716 42862
gen 42863
mp 752 42664 42864
intro 42865
= 8 348
imp 42867 89
all 42868
imp 42869 89
imp 42870 255
imp 686 42871
all 42872
imp 42873 724
imp 42874 89
imp 42875 89
imp 686 42876
imp 42877 89
imp 42878 89
all 42879
imp 42880 89
imp 732 42881
all 42882
imp 1423 255
imp 686 42884
all 42885
imp 42886 215
imp 42887 89
imp 42888 89
imp 686 42889
imp 42890 89
imp 42891 89
all 42892
imp 42893 89
ind 732
= 59 183
imp 42896 89
all 42897
imp 42898 89
imp 1423 42899
imp 686 42900
all 42901
imp 117 89
imp 42902 42903
imp 42904 89
imp 42905 89
imp 677 42906
imp 42907 89
spec 42892 208 5270
= 673 0
imp 42910 89
all 42911
imp 42912 89
spec 196 0 5270
spec 13482 1 13483
spec 13481 0 42915
mp 686 42916 5270
mp 1423 42917 5270
mp 42913 42914 42918
intro 42919
dne 42920
intro 42921
intro 42922
gen 42923
mp 42902 5270 42924
mp 117 42925 37497
intro 42926
mp 42905 42697 42927
intro 42928
mp 42908 42909 42929
intro 42930
mp 42894 42895 42931
= 8 540
imp 42933 89
all 42934
imp 42935 89
imp 42936 255
imp 686 42937
all 42938
imp 42939 6002
imp 42940 89
imp 42941 89
imp 686 42942
imp 42943 89
imp 42944 89
all 42945
imp 42946 89
* 5 183
= 673 42948
imp 42949 89
all 42950
imp 42951 89
* 17 348
= 59 42953
imp 42954 89
all 42955
imp 42956 89
imp 42870 42957
imp 686 42958
all 42959
= 128 42948
imp 42961 89
all 42962
imp 42963 89
imp 42964 89
imp 42960 42965
imp 42966 89
imp 42967 89
imp 42952 42968
imp 42969 89
spec 42945 42248 5270
spec 692 6 21955
mp 686 42972 5270
spec 677 5 5270
mp 33472 42973 42974
mp 42952 5270 42975
imp 42817 89
spec 26282 183 26284
imp 799 273
imp 686 42979
spec 42980 1 5270
mp 686 42981 5270
spec 707 17 26891
spec 224 183 40467
mp 42870 42984 5270
mp 42977 42985 5270
mp 738 42983 42986
mp 720 42982 42987
mp 255 42978 42988
mp 42957 5270 42989
intro 42990
= 64 42948
spec 42955 5 5270
= 1916 42953
subst 258 1 183 5270 5756
* 1 348
= 739 42996
spec 66 183 5270
spec 42997 5 42998
subst 42994 183 1 42995 42999
mp 42992 42993 43000
intro 43001
mp 42957 5270 43002
intro 43003
mp 42977 42991 43004
intro 43005
dne 43006
intro 43007
intro 43008
gen 43009
mp 42960 5270 43010
= 8 42948
imp 43012 89
all 43013
imp 43014 89
spec 23334 1 23335
spec 38337 42248 43016
mp 136 43017 5270
spec 715 1 5270
spec 714 6 43019
mp 33472 43020 42974
mp 43015 43018 43021
mp 42964 43011 43022
intro 43023
mp 42967 42976 43024
intro 43025
mp 42970 42971 43026
intro 43027
intro 43028
mp 136 5270 5270
intro 43030
intro 43031
mp 725 5270 43032
intro 43033
dne 43034
mp 136 43029 43035
intro 43036
mp 723 5270 5270
intro 43038
intro 43039
mp 725 5270 43040
intro 43041
dne 43042
mp 723 43037 43043
intro 43044
mp 726 5270 5270
intro 43046
intro 43047
mp 728 5270 43048
intro 43049
dne 43050
mp 726 43045 43051
intro 43052
mp 728 5270 36861
intro 43054
dne 43055
mp 686 43053 43056
intro 43057
mp 729 43058 5270
mp 42947 5270 43059
intro 43060
gen 43061
mp 731 5270 43062
intro 43063
dne 43064
intro 43065
gen 43066
mp 42883 42932 43067
gen 43068
mp 734 42866 43069
intro 43070
+ 14406 1
= 43072 69
imp 43073 89
all 43074
imp 43075 89
= 25 14406
imp 43077 89
all 43078
imp 43079 89
= 128 14408
imp 43081 89
all 43082
imp 43083 89
+ 14408 1
= 43085 5
imp 43086 89
all 43087
imp 43088 89
imp 43089 136
imp 43084 43090
spec 38338 15679 38339
spec 43091 59 43092
= 5 15679
imp 2507 136
spec 125 5 5270
spec 43095 15679 43096
= 1 14406
refl 15679
law 43099
subst 43098 15679 5 32377 43100
mp 43094 43097 43101
mp 43080 43093 43102
= 43085 163
imp 43104 89
all 43105
imp 43106 89
imp 686 43107
imp 14082 43108
all 14092
= 13941 163
imp 43111 89
all 43112
imp 43113 89
imp 123 43114
imp 27605 43115
all 43116
all 43117
spec 172 5 5270
spec 43118 5 43119
spec 43110 51 43120
spec 43109 1 43121
mp 26783 43122 26805
mp 686 43123 5270
mp 43076 43103 43124
intro 43125
gen 43126
gen 43127
mp 716 43071 43128
intro 43129
+ 14440 1
= 43131 14436
imp 43132 89
all 43133
imp 43134 89
= 15638 18
imp 43136 89
all 43137
imp 43138 89
imp 43139 1880
all 43140
spec 181 5 5270
spec 43141 1 43142
spec 179 51 43143
= 184 14436
imp 43145 89
all 43146
imp 43147 89
= 43131 183
imp 43149 89
all 43150
imp 43151 89
+ 15467 1
= 43153 348
imp 43154 89
all 43155
imp 43156 89
= 43153 5
imp 43158 89
all 43159
imp 43160 89
imp 13893 43161
imp 43157 43162
+ 15469 1
= 43164 17
imp 43165 89
all 43166
imp 43167 89
= 43164 5
imp 43169 89
all 43170
imp 43171 89
imp 123 43172
imp 43168 43173
all 43174
spec 140 14436 5270
spec 43175 6 43176
spec 43163 3611 43177
= 14436 6
imp 14442 43161
spec 125 14436 5270
spec 43180 6 43181
subst 42817 6 5375 14459 42819
subst 14442 5375 6 43183 14439
mp 43179 43182 43184
mp 43152 43178 43185
= 7 14436
imp 43187 89
all 43188
imp 43189 89
imp 201 13893
imp 27616 43191
spec 30106 208 30107
spec 43192 3611 43193
mp 188 43194 5270
= 208 3611
spec 33988 3611 33989
subst 33995 3611 673 33994 34006
subst 33987 673 3611 43198 34015
mp 43196 43197 43199
mp 43190 43195 43200
mp 43148 43186 43201
mp 43135 43144 43202
intro 43203
gen 43204
gen 43205
mp 709 43130 43206
intro 43207
= 1391 784
imp 43209 89
all 43210
imp 43211 89
* 127 64
= 43213 69
spec 43210 64 5270
* 142 11595
= 43216 1
* 391 5
* 2429 17
= 43219 1916
refl 43218
law 43221
subst 43220 391 17 5270 43222
= 1 43219
spec 12328 5 25847
subst 43224 43218 43213 43225 43222
subst 43217 43218 69 43223 43226
mp 43214 43215 43227
intro 43228
mp 43212 5270 43229
intro 43230
gen 43231
mp 697 5270 43232
intro 43233
dne 43234
intro 43235
gen 43236
gen 43237
gen 43238
mp 706 43208 43239
intro 43240
+ 5398 1
= 43242 69
imp 43243 89
all 43244
imp 43245 89
= 673 5398
imp 43247 89
all 43248
imp 43249 89
= 43242 5
imp 43251 89
all 43252
imp 43253 89
imp 43254 686
imp 43250 43255
spec 13482 5398 13483
spec 43256 59 43257
= 51 5398
imp 16104 686
spec 125 51 5270
spec 43260 5398 43261
= 1 5398
refl 5398
law 43264
subst 43263 5398 51 5409 43265
mp 43259 43262 43266
mp 43250 43258 43267
= 43242 163
imp 43269 89
all 43270
imp 43271 89
imp 686 43272
imp 916 43273
= 38380 2429
imp 43275 89
all 43276
imp 43277 89
imp 123 43278
imp 795 43279
all 43280
spec 38395 5 38396
spec 43281 51 43282
spec 43274 1 43283
mp 682 43284 5270
mp 686 43285 5270
mp 43246 43268 43286
intro 43287
intro 43288
gen 43289
gen 43290
mp 694 43241 43291
intro 43292
gen 33478
mp 678 43293 43294
intro 43295
= 51 490
imp 43297 89
all 43298
imp 43299 89
imp 43300 89
imp 489 43301
imp 43302 89
imp 35675 43303
imp 657 43304
all 43305
all 43306
imp 43307 35694
imp 43308 89
imp 43309 89
imp 35668 43310
imp 43311 89
imp 43312 89
all 43313
imp 43314 89
spec 670 51 5270
= 485 35735
imp 43317 89
all 43318
imp 43319 89
+ 35740 483
= 51 43321
imp 43322 89
all 43323
imp 43324 89
imp 43325 89
imp 43320 43326
imp 43327 89
imp 35732 43328
imp 657 43329
all 43330
all 43331
imp 43332 35753
imp 43333 89
imp 43334 89
imp 35717 43335
imp 43336 89
spec 43313 51 5270
mp 43332 5270 35834
mp 35717 43339 35806
intro 43340
mp 43334 35807 43341
intro 43342
mp 43337 43338 43343
intro 43344
mp 43315 43316 43345
intro 43346
mp 672 43296 43347
intro 43348
imp 4589 471
imp 147 206
imp 43351 89
imp 43350 43352
imp 43353 89
imp 43354 89
all 43355
imp 43356 89
spec 43355 1 5270
mp 644 5270 23624
mp 132 5270 5270
intro 43360
dne 43361
intro 43362
mp 645 43359 43363
intro 43364
mp 648 43358 43365
intro 43366
mp 43357 5270 43367
intro 43368
gen 43369
mp 218 29293 43370
intro 43371
dne 43372
mp 651 5270 43373
intro 43374
= 17240 5
imp 219 43376
imp 123 429
imp 43378 89
imp 43377 43379
imp 43380 89
spec 649 0 5270
= 14443 1
mp 219 13889 5270
mp 123 43384 5270
subst 43383 1 5 43385 17249
intro 43386
mp 43377 5270 43387
mp 43378 43388 23593
intro 43389
mp 43381 43382 43390
intro 43391
mp 651 5270 43392
intro 43393
mp 215 43375 43394
intro 43395
dne 43396
gen 43397
gen 43398
mp 653 43349 43399
intro 43400
imp 1264 206
imp 4639 610
imp 43403 89
imp 43404 89
imp 4615 43405
imp 43406 89
imp 43407 89
imp 4591 43408
imp 43409 89
imp 43410 89
all 43411
imp 43412 89
imp 43413 89
all 43414
imp 43415 89
imp 43416 89
all 43417
imp 43418 89
imp 43419 89
all 43420
imp 43421 89
imp 4589 43422
imp 43423 89
imp 43402 43424
imp 43425 89
imp 43426 206
imp 1264 43427
imp 13927 206
= 475 324
imp 4471 613
imp 43431 89
imp 43432 89
imp 43430 43433
imp 43434 89
imp 43435 89
all 43436
imp 43437 89
imp 43438 89
all 43439
imp 43440 89
imp 43441 89
all 43442
imp 43443 89
imp 43444 89
all 43445
imp 43446 89
imp 26881 43447
imp 43448 89
imp 43429 43449
imp 43450 89
imp 43451 206
imp 13927 43452
all 43453
spec 638 17 5270
spec 43454 5 43455
spec 43428 1 43456
mp 469 43457 5270
mp 634 43458 5270
intro 43459
gen 43460
intro 43461
gen 43462
gen 43463
mp 643 43401 43464
intro 43465
mp 470 5270 5270
intro 43467
intro 43468
mp 633 5270 43469
intro 43470
dne 43471
mp 469 43472 5270
intro 43473
intro 43474
gen 43475
gen 43476
gen 43477
mp 639 43466 43478
intro 43479
mp 461 5270 23386
intro 43481
dne 43482
mp 412 43483 5270
mp 206 5270 43484
intro 43485
imp 1378 432
imp 43487 89
imp 43488 89
all 43489
imp 43490 89
imp 438 1396
imp 1389 43492
imp 43493 89
imp 43491 43494
imp 43495 89
imp 43496 89
imp 430 43497
imp 43498 89
imp 43499 89
imp 1346 43500
imp 43501 89
imp 43502 89
all 43503
imp 43504 89
imp 43505 206
spec 458 5 5270
spec 43506 1 43507
mp 460 5270 5270
intro 43509
intro 43510
mp 461 5270 43511
intro 43512
dne 43513
mp 280 43514 5270
mp 456 43508 43515
mp 206 5270 43516
intro 43517
mp 412 43486 43518
intro 43519
dne 43520
intro 43521
gen 43522
gen 43523
mp 465 43480 43524
intro 43525
imp 1493 432
imp 43527 89
imp 43528 89
all 43529
imp 43530 89
imp 43531 43494
imp 43532 89
imp 43533 89
imp 30945 43534
imp 43535 89
imp 43536 89
imp 1478 43537
imp 43538 89
imp 43539 1347
imp 1831 432
imp 43541 89
imp 43542 89
all 43543
imp 43544 89
imp 438 1839
imp 1801 43546
imp 43547 89
imp 43545 43548
imp 43549 89
imp 43550 89
imp 430 43551
imp 43552 89
imp 43553 89
imp 2104 43554
imp 43555 89
imp 43556 285
all 43557
spec 452 17 5270
spec 43558 5 43559
spec 43540 1 43560
mp 449 43561 5270
mp 285 5270 43562
intro 43563
gen 43564
mp 455 5270 43565
intro 43566
dne 43567
intro 43568
gen 43569
gen 43570
mp 459 43526 43571
intro 43572
mp 429 5270 12709
intro 43574
mp 440 5270 5270
intro 43576
intro 43577
mp 442 5270 43578
intro 43579
dne 43580
mp 440 43575 43581
intro 43582
mp 437 5270 5270
intro 43584
intro 43585
mp 442 5270 43586
intro 43587
dne 43588
mp 437 43583 43589
intro 43590
mp 443 5270 5270
intro 43592
intro 43593
mp 445 5270 43594
intro 43595
dne 43596
mp 443 43591 43597
intro 43598
mp 430 5270 5270
intro 43600
intro 43601
mp 445 5270 43602
intro 43603
dne 43604
mp 430 43599 43605
intro 43606
mp 446 5270 5270
intro 43608
intro 43609
mp 448 5270 43610
intro 43611
dne 43612
mp 446 43607 43613
intro 43614
mp 286 5270 5270
intro 43616
intro 43617
mp 448 5270 43618
intro 43619
dne 43620
mp 286 43615 43621
intro 43622
mp 449 43623 5270
intro 43624
gen 43625
gen 43626
gen 43627
mp 453 43573 43628
intro 43629
imp 258 89
spec 224 5 40467
mp 219 43632 29293
spec 43095 1 43096
subst 258 1 5 5270 5756
mp 119 43634 43635
mp 123 5270 43636
intro 43637
mp 43631 43633 43638
intro 43639
gen 43640
gen 43641
mp 428 43630 43642
intro 43643
intro 23390
gen 43645
intro 43646
gen 43647
gen 43648
mp 421 43644 43649
intro 43650
imp 132 89
= 236 235
= 235 31905
imp 43654 13176
imp 4589 43655
= 31905 236
imp 43657 2076
imp 1880 43658
all 43659
spec 241 5 5270
spec 43660 17 43661
spec 43656 1 43662
imp 6002 799
spec 221 17 5270
spec 43664 5 43665
mp 43652 43666 5270
mp 474 43663 43667
= 1 13931
refl 235
law 43670
subst 43669 235 236 5270 43671
mp 43653 43668 43672
subst 274 5 17 43673 11346
mp 37 5270 43674
intro 43675
= 31905 235
imp 43677 22335
imp 147 43678
* 142 208
= 43680 236
imp 43681 23515
imp 23331 43682
all 43683
spec 241 17 5270
spec 43684 5 43685
spec 43679 1 43686
mp 132 43687 5270
mp 237 43688 5270
mp 37 5270 43689
intro 43690
mp 43652 43676 43691
intro 43692
dne 43693
intro 43694
gen 43695
gen 43696
gen 43697
mp 245 43651 43698
intro 43699
= 42248 0
= 142 143
= 1 23155
refl 20148
law 43704
subst 43703 20148 127 27238 43705
subst 43702 0 1 16173 43706
subst 8077 128 17 5270 43707
intro 43708
= 42813 0
= 14305 0
imp 43711 206
spec 233 64 5270
spec 43712 1 43713
+ 11595 5
= 43715 1
= 1 42948
mulS 1 5
law 43718
refl 42248
law 43720
subst 43717 42248 42813 43719 43721
subst 43716 42248 0 5270 43722
mp 43710 43714 43723
mp 206 43709 43724
intro 43725
+ 13931 42248
+ 13931 0
= 43727 43728
+ 1 42948
= 43730 17240
= 42948 0
imp 43731 43732
+ 1 42953
= 43734 13
= 42953 5
imp 43735 43736
all 43737
spec 46 42248 5270
spec 43738 0 43739
spec 43733 13931 43740
+ 4050 42948
= 43742 1
* 128 6
* 5713 183
= 43745 1
+ 4050 0
= 1 43747
add0 13931
law 43749
refl 43728
law 43751
subst 43748 43728 13931 43750 43752
= 1 4050
refl 13931
law 43755
subst 43754 13931 4021 5270 43756
subst 14399 13931 43728 43753 43757
* 1 183
= 43745 43759
refl 43744
law 43761
subst 43760 128 17 5270 43762
subst 43746 4021 43728 43758 43763
+ 12320 127
+ 64 43765
+ 1 43766
= 1 43745
* 3539 5375
* 20732 14401
= 43770 1
+ 1 64
+ 43772 43765
+ 41358 1
+ 5 14305
= 43774 43775
spec 22 64 18131
spec 43776 43765 43777
* 1 5375
* 127 5375
+ 43779 43780
* 5 14401
* 142 14401
+ 43782 43783
= 43784 1
+ 43772 43780
+ 41358 43783
= 43787 43774
= 43783 1
+ 127 12320
spec 15472 12320 15473
+ 14408 163
+ 26327 161
= 43793 1
+ 127 163
+ 142 161
= 43796 143
refl 43795
law 43798
subst 43797 163 12320 12341 43799
= 43793 35578
spec 53 127 5270
refl 43792
law 43803
subst 43801 14408 127 43802 43804
subst 43794 43795 43790 43800 43805
* 142 673
+ 26327 1391
= 43807 43808
spec 41425 51 41426
spec 43809 5 43810
subst 43789 43792 43790 43806 43811
subst 43789 43790 43765 43791 43812
refl 43786
law 43814
subst 43788 43780 43765 43813 43815
+ 1 43783
= 43784 43817
= 43782 1
+ 52 64
+ 15679 11595
= 43821 14298
refl 43820
law 43823
subst 43822 52 1 15697 43824
spec 15704 5 15705
subst 43819 43820 43772 43825 43826
refl 43781
law 43828
subst 43818 43779 43772 43827 43829
subst 43785 43786 43773 43816 43830
* 20732 1
+ 59 1391
= 43832 43833
spec 79 127 38897
spec 43834 5375 43835
subst 43771 43781 43773 43831 43836
subst 43771 43773 43767 43778 43837
* 3539 6
* 20732 183
= 43840 43832
refl 43839
law 43842
subst 43841 6 5375 14459 43843
spec 15472 1 15473
subst 43760 128 3539 43845 43762
subst 43746 43839 43769 43844 43846
subst 43746 43769 43767 43838 43847
subst 43768 43744 43767 43848 43762
+ 43765 43772
+ 2615 142
+ 43851 41358
= 43852 1
+ 64 127
+ 1 43854
+ 12320 43855
+ 11595 142
+ 5 43857
+ 2615 43858
= 43859 1
+ 12320 43854
+ 1 43861
+ 2615 43857
+ 5 43863
= 43864 8
+ 2615 14305
+ 11595 35430
= 43866 43867
spec 41529 64 41530
spec 43868 127 43869
refl 43862
law 43871
subst 43865 43861 43766 43870 43872
spec 41529 1 41530
spec 40618 43854 43874
subst 43860 43862 43767 43873 43875
+ 127 43772
+ 12320 43877
+ 142 41358
+ 2615 43879
= 43880 35430
= 43879 1
+ 127 64
+ 1 43883
+ 142 11595
+ 5 43885
= 43886 8
spec 15472 64 15473
refl 43884
law 43889
subst 43887 43883 43854 43888 43890
spec 15621 64 39186
subst 43882 43884 43855 43891 43892
refl 43878
law 43894
subst 43881 43877 43855 43893 43895
+ 43851 1
+ 2615 143
= 43897 43898
+ 1311 5
+ 43900 1
= 43901 41525
all 43902
spec 23 12320 5270
spec 43903 127 43904
spec 43899 43772 43905
subst 43853 43878 43856 43896 43906
subst 43853 43856 43767 43876 43907
+ 43765 42248
+ 43851 42948
= 43910 43897
= 42948 1
= 42948 59
subst 43913 6 5375 14459 43721
subst 43912 43779 43772 43827 43914
refl 43909
law 43916
subst 43911 42248 43772 43915 43917
= 43742 43730
= 4050 1
= 4050 1391
subst 43921 6 5375 14459 43756
subst 43920 43780 43765 43813 43922
refl 43727
law 43924
subst 43919 13931 43765 43923 43925
subst 43743 43909 43850 43918 43926
subst 43743 43850 43767 43908 43927
subst 43743 43767 43744 43849 43928
subst 43743 43744 43728 43764 43929
mp 43729 43741 43930
mp 43701 43726 43931
mp 22335 5270 43932
intro 43933
gen 43934
mp 131 5270 43935
intro 43936
dne 43937
intro 43938
intro 43939
gen 43940
gen 43941
gen 43942
mp 242 43700 43943
intro 43944
+ 5 208
= 43946 0
= 208 0
imp 43947 43948
imp 232 43949
all 43950
= 17240 0
imp 43952 429
ind 232
mp 43953 43954 23593
= 9 0
nz 8
law 43957
s 18
= 43959 1
+ 17 6
= 1 43961
addS 5 1
law 43963
refl 43946
law 43965
subst 43962 43946 9 43964 43966
subst 43960 43946 0 5270 43967
mp 43956 43958 43968
intro 43969
dne 43970
intro 43971
intro 43972
gen 43973
mp 43951 43955 43974
gen 43975
mp 234 43945 43976
intro 43977
spec 30106 1 30107
spec 23256 5 43979
spec 35030 1 35031
mp 123 43981 5270
mp 202 43982 5270
mp 201 43980 43983
mp 219 43984 5270
mp 35811 35812 43985
intro 43986
dne 43987
intro 43988
intro 43989
gen 43990
gen 43991
mp 230 43978 43992
intro 43993
mp 207 42562 5270
spec 1262 1 5270
+ 540 5
= 43997 1
= 1 148
refl 150
law 44000
subst 43999 150 17 5270 44001
subst 1471 17 150 44002 11118
= 43997 143
+ 51 3539
+ 127 208
+ 142 6
= 1 44007
= 44007 1
+ 142 5375
= 44010 1
+ 51 5713
= 44012 673
refl 15617
law 44014
subst 44013 128 3539 43845 44015
spec 15522 1 15528
subst 44011 15617 44005 44016 44017
= 44007 143
refl 44006
law 44020
subst 44019 208 673 34015 44021
subst 44009 15616 44005 44018 44022
subst 44008 44006 44005 44023 44021
+ 15456 1
+ 15614 5
= 44026 1
+ 15614 1
= 44028 15521
spec 5379 127 5380
spec 44029 1 44030
subst 44027 15617 44005 44016 44031
= 43997 13
refl 349
law 44034
subst 44033 348 15456 35604 44035
subst 43998 44025 44005 44032 44036
subst 43998 44005 44006 44024 44037
subst 44004 208 5 33631 44038
subst 43998 150 17 44003 44039
mp 466 43996 44040
intro 44041
mp 1264 5270 44042
intro 44043
gen 44044
mp 211 43995 44045
intro 44046
dne 44047
mp 469 5270 44048
intro 44049
= 127 128
subst 44051 0 1 16173 32399
subst 12399 25 5 5270 44052
mp 37 5270 44053
intro 44054
dne 44055
mp 469 5270 44056
intro 44057
mp 207 44050 44058
intro 44059
dne 44060
mp 469 5270 44061
intro 44062
gen 44063
mp 122 5270 44064
intro 44065
dne 44066
intro 44067
intro 44068
gen 44069
gen 44070
mp 226 43994 44071
intro 44072
= 8 183
imp 44074 89
all 44075
imp 44076 89
imp 3999 44077
all 44078
imp 221 44079
all 44080
imp 112 89
imp 44082 1423
all 44083
ind 221
mp 112 5270 23346
intro 44086
dne 44087
intro 44088
gen 44089
mp 44084 44085 44090
spec 190 1 5270
spec 189 17 44092
spec 43664 1 5270
imp 1050 27585
spec 190 17 5270
spec 44095 1 44096
mp 136 44097 5270
subst 13921 208 5 33631 44098
mp 469 5270 44099
intro 44100
mp 724 44094 44101
mp 720 44093 44102
subst 42936 208 5 33631 44103
mp 26814 5270 44104
intro 44105
gen 44106
mp 211 43995 44107
intro 44108
dne 44109
mp 44077 5270 44110
intro 44111
spec 112 6 5270
subst 42870 0 1 16173 44113
mp 44077 5270 44114
intro 44115
mp 207 44112 44116
intro 44117
dne 44118
intro 44119
gen 44120
intro 44121
gen 44122
mp 44081 44091 44123
mp 222 44073 44124
intro 44125
imp 43948 89
= 6 208
imp 44128 89
all 44129
imp 44130 89
imp 44127 44131
imp 213 44132
all 44133
= 0 208
imp 44135 89
all 44136
imp 44137 89
imp 438 44138
ind 213
dne 43575
intro 44141
mp 44139 44140 44142
= 208 208
spec 44129 1 5270
refl 208
law 44146
mp 44144 44145 44147
intro 44148
intro 44149
intro 44150
gen 44151
mp 44134 44143 44152
mp 214 44126 44153
intro 44154
mp 201 43980 5270
spec 125 1 5270
spec 124 5 44157
subst 274 5 1 5270 11346
mp 258 44158 44159
mp 219 44156 44160
mp 35811 35812 44161
intro 44162
intro 44163
gen 44164
gen 44165
mp 205 44155 44166
intro 44167
nz 1
law 44169
= 43946 14443
+ 1 6
= 44172 17240
= 6 0
imp 44173 44174
= 17185 13
= 183 5
imp 44176 44177
all 44178
spec 46 208 5270
spec 44179 0 44180
spec 44175 5 44181
= 43961 1
= 1 14445
refl 14443
law 44185
subst 44184 14443 5 14449 44186
subst 41124 5 14443 44187 5270
+ 17 5375
= 44189 1
spec 15460 1 15465
subst 44190 5377 41121 41131 44191
= 43961 25
subst 44193 208 673 34015 43966
subst 44183 18115 41121 44192 44194
subst 44183 41121 7 41142 44195
subst 44183 7 14443 44188 44196
mp 44171 44182 44197
mp 43948 44170 44198
mp 89 5270 44199
intro 44200
gen 44201
mp 194 5270 44202
intro 44203
dne 44204
intro 44205
gen 44206
mp 197 44168 44207
intro 44208
spec 27614 1 5270
= 14541 208
= 1 150
refl 25
law 44213
subst 44212 25 5 5270 44214
subst 274 5 25 44215 11346
= 14541 1
+ 51 42
s 25
= 1 14542
= 14542 1
+ 42 51
= 15452 1
+ 1 14401
spec 18116 17 18118
+ 1 14440
= 15468 8
refl 44226
law 44228
subst 44227 14440 14401 20145 44229
+ 8078 1
= 44231 15461
spec 22 17 18131
spec 44232 51 44233
subst 44223 44226 44224 44230 44234
subst 44223 44224 44218 44225 44235
s 42
= 1 15452
+ 42 0
s 44239
= 15488 208
add0 42
law 44242
refl 44240
law 44244
subst 44241 44239 42 44243 44245
addS 42 0
law 44247
subst 44223 44240 44237 44246 44248
refl 44222
law 44250
subst 44238 44222 44237 44249 44251
= 14542 208
refl 44219
law 44254
subst 44253 25 42 28640 44255
subst 44221 44237 44222 44252 44256
subst 44221 44222 44218 44236 44257
subst 44220 44219 44218 44258 44255
+ 15456 5
= 44260 1
= 15514 673
refl 15459
law 44263
subst 44262 25 42 28640 44264
= 44025 15617
spec 5379 17 5380
spec 44266 1 44267
subst 44261 15459 44218 44265 44268
= 14541 13
refl 184
law 44271
subst 44270 183 14401 20160 44272
subst 44217 41132 44218 44269 44273
subst 44217 44218 44219 44259 44274
subst 44211 25 5 44216 44275
mp 185 44210 44276
intro 44277
mp 27616 5270 44278
intro 44279
gen 44280
mp 122 5270 44281
intro 44282
dne 44283
intro 44284
gen 44285
gen 44286
mp 191 44209 44287
intro 44288
spec 145 1 5270
+ 128 5
= 44291 18
= 15638 128
= 5713 127
imp 44293 44294
= 36432 8
= 36431 5
imp 44296 44297
all 44298
spec 40 128 5270
spec 44299 17 44300
spec 44295 5 44301
+ 5713 17
= 44303 1
+ 1 8078
+ 148 5
= 1 44306
= 44306 1
+ 15453 5
= 44309 1
+ 5 3539
spec 32 127 18207
+ 17 5713
= 44313 25
refl 15461
law 44315
subst 44314 128 3539 43845 44316
spec 15480 1 15481
subst 44310 15461 44311 44317 44318
subst 44310 44311 44305 44312 44319
= 44306 13
refl 174
law 44322
subst 44321 150 8078 15504 44323
subst 44308 44231 44305 44320 44324
subst 44307 174 44305 44325 44323
+ 3539 5
+ 20732 17
= 44328 1
+ 1 150
+ 5 148
= 44331 8
refl 44330
law 44333
subst 44332 150 8078 15504 44334
+ 20732 1
= 44336 15620
spec 22 127 18131
spec 44337 5 44338
subst 44329 44330 44305 44335 44339
= 44303 42
refl 44291
law 44342
subst 44341 128 3539 43845 44343
subst 44304 44327 44305 44340 44344
subst 44304 44305 174 44326 44345
subst 44304 174 18 5270 44346
mp 44292 44302 44347
mp 129 44290 44348
intro 44349
mp 147 5270 44350
intro 44351
gen 44352
mp 177 5270 44353
intro 44354
dne 44355
intro 44356
gen 44357
gen 44358
gen 44359
mp 182 44289 44360
intro 44361
= 14064 161
imp 44363 89
all 44364
imp 44365 89
= 13355 1717
imp 44367 89
all 44368
imp 44369 89
+ 12320 1391
+ 1717 44371
= 44372 161
spec 44368 44371 5270
+ 2615 64
+ 13354 44375
= 44376 1653
= 1 5692
refl 898
law 44379
subst 44378 898 142 5270 44380
subst 3044 142 898 44381 9246
* 5692 5
+ 2615 44383
+ 13354 44384
* 5692 1
= 44385 44386
= 1 5713
refl 128
law 44389
subst 44388 128 17 5270 44390
subst 1471 17 128 44391 11118
= 44385 1
+ 12320 1311
+ 12826 44394
+ 64 44395
* 898 128
* 5692 5713
= 1 44398
= 44398 1
* 17444 3539
* 17633 20732
= 44402 1
+ 64 12320
+ 12826 1311
+ 44404 44405
+ 11595 2615
+ 1583 3499
+ 44407 44408
= 44409 1
+ 12320 44405
+ 64 44411
+ 2615 44408
+ 11595 44413
= 44414 14305
+ 2615 38710
+ 1583 35430
= 44416 44417
spec 41529 12826 41530
spec 44418 1311 44419
refl 44412
law 44421
subst 44415 44411 44395 44420 44422
+ 44407 1
= 44424 43867
spec 39520 12320 39521
spec 44425 44405 44426
subst 44410 44412 44396 44423 44427
* 5 3539
* 350 3539
+ 44429 44430
* 17 20732
* 476 20732
+ 44432 44433
= 44434 1
+ 44404 44430
+ 44407 44433
= 44437 44424
= 44433 1
+ 1834 1717
+ 13962 13354
= 44441 1
+ 12826 1717
+ 1583 13354
= 44444 38710
spec 39247 127 39248
refl 44443
law 44447
subst 44445 1717 1311 44446 44448
+ 1 13354
= 44441 44450
refl 44440
law 44452
subst 44451 1834 12826 39249 44453
subst 44442 44443 44405 44449 44454
* 476 8
+ 13962 2020
= 44456 44457
spec 29344 1 29345
spec 44458 127 44459
subst 44439 44440 44405 44455 44460
refl 44436
law 44462
subst 44438 44430 44405 44461 44463
+ 1 44433
= 44434 44465
= 44432 1
+ 59 12320
+ 69 2615
= 44469 35431
refl 44468
law 44471
subst 44470 59 64 12410 44472
spec 38841 1 38842
spec 72 127 44474
subst 44467 44468 44404 44473 44475
refl 44431
law 44477
subst 44466 44429 44404 44476 44478
subst 44435 44436 44406 44464 44479
* 17633 1
+ 70 2020
= 44481 44482
* 150 1
+ 391 59
= 44484 44485
all 44486
spec 80 5 5270
spec 44487 350 44488
spec 44483 3539 44489
subst 44403 44431 44406 44480 44490
subst 44403 44406 44396 44428 44491
* 17444 128
* 17633 5713
= 44494 44481
refl 44493
law 44496
subst 44495 128 3539 43845 44497
* 1 5713
= 44398 44499
spec 12278 5 12279
refl 44397
law 44502
subst 44500 898 17444 44501 44503
subst 44400 44493 44401 44498 44504
subst 44400 44401 44396 44492 44505
subst 44399 44397 44396 44506 44503
+ 12826 12320
+ 64 44508
+ 1311 44509
+ 1583 2615
+ 11595 44511
+ 3499 44512
= 44513 1
+ 1311 44508
+ 64 44515
+ 3499 44511
+ 11595 44517
= 44518 14305
= 44517 1
+ 1311 12320
+ 12826 44521
+ 3499 2615
+ 1583 44523
= 44524 38710
+ 3499 1
+ 1 3499
= 44526 44527
spec 15 1311 5270
spec 44528 12320 44529
refl 44522
law 44531
subst 44525 44521 44394 44530 44532
+ 3499 38710
+ 1583 44526
= 44534 44535
+ 20751 8
+ 20751 1
+ 5 44538
= 44537 44539
all 44540
spec 34 1311 5270
spec 44541 12826 44542
spec 44536 12320 44543
subst 44520 44522 44395 44533 44544
refl 44516
law 44546
subst 44519 44515 44395 44545 44547
+ 3499 14305
+ 11595 44526
= 44549 44550
spec 44541 64 44542
spec 44551 44508 44552
subst 44514 44516 44396 44548 44553
* 898 1
+ 12320 44555
+ 1311 44556
+ 3499 44384
= 44558 44526
= 44384 1
+ 64 12826
+ 12320 44561
+ 11595 1583
+ 2615 44563
= 44564 1
+ 12320 12826
+ 64 44566
+ 2615 1583
+ 11595 44568
= 44569 14305
spec 35432 12826 35433
refl 44567
law 44572
subst 44570 44566 44508 44571 44573
spec 43868 12826 43869
subst 44565 44567 44509 44574 44575
= 44384 35430
= 44383 1
* 17444 1
* 17633 5
= 44580 1
+ 59 1834
+ 69 13962
= 44583 1
+ 64 1834
+ 11595 13962
= 44586 14305
refl 44585
law 44588
subst 44587 1834 12826 39249 44589
= 44583 29313
refl 44582
law 44592
subst 44591 59 64 12410 44593
subst 44584 44585 44561 44590 44594
spec 44483 1 44489
subst 44581 44582 44561 44595 44596
= 44383 64
refl 44555
law 44599
subst 44598 898 17444 44501 44600
subst 44578 44579 44561 44597 44601
refl 44556
law 44603
subst 44577 44555 44561 44602 44604
subst 44560 44562 44509 44576 44605
refl 44557
law 44607
subst 44559 44556 44509 44606 44608
+ 1 44384
= 44385 44610
+ 1717 44556
refl 44612
law 44613
subst 44611 1717 1311 44446 44614
subst 44393 44557 44510 44609 44615
subst 44393 44510 44396 44554 44616
subst 44393 44396 44397 44507 44617
subst 44387 128 17 44392 44618
subst 44377 898 142 44382 44619
mp 44373 44374 44620
intro 44621
mp 44370 5270 44622
intro 44623
gen 44624
mp 131 5270 44625
intro 44626
dne 44627
mp 44366 5270 44628
intro 44629
gen 44630
mp 146 5270 44631
intro 44632
dne 44633
intro 44634
intro 44635
gen 44636
gen 44637
gen 44638
gen 44639
mp 173 44362 44640
intro 44641
+ 475 1
= 44643 148
imp 44644 89
all 44645
imp 44646 89
+ 1720 1
= 44648 475
imp 44649 89
all 44650
imp 44651 89
+ 475 8
= 44653 148
spec 44650 8 5270
+ 1720 18
= 44656 3539
= 44656 5699
= 44656 1
+ 5 15550
+ 1 44660
+ 898 128
+ 5692 5713
= 1 44663
= 44663 1
+ 17444 3539
+ 17633 20732
= 44667 1
+ 1 15550
+ 5 44669
spec 32 15550 18207
+ 350 3539
+ 5 44672
+ 476 20732
+ 17 44674
= 44675 25
= 44674 1
+ 1 475
+ 5 1720
= 44679 8
spec 12278 127 12279
refl 44678
law 44682
subst 44680 475 15550 44681 44683
+ 304 8
+ 5 2712
= 44685 44686
all 44687
spec 34 350 5270
spec 44688 1 44689
spec 19485 127 44690
subst 44677 44678 44669 44684 44691
refl 44673
law 44693
subst 44676 44672 44669 44692 44694
spec 18188 3539 18189
subst 44668 44673 44670 44695 44696
subst 44668 44670 44661 44671 44697
+ 17444 128
+ 17633 5713
= 44700 18186
refl 44699
law 44702
subst 44701 128 3539 43845 44703
+ 1 5713
= 44663 44705
refl 44662
law 44707
subst 44706 898 17444 44501 44708
subst 44665 44699 44666 44704 44709
subst 44665 44666 44661 44698 44710
subst 44664 44662 44661 44711 44708
+ 15550 13
+ 142 476
+ 44714 8088
= 44715 1
+ 127 18102
+ 142 18171
= 44718 1
+ 127 17444
+ 1 44720
+ 142 17633
+ 5 44722
= 44723 8
+ 142 25
= 44725 15479
spec 15526 5 15527
spec 44726 350 44727
refl 44721
law 44729
subst 44724 44720 44660 44728 44730
spec 15621 17444 39186
subst 44719 44721 44661 44731 44732
+ 350 13
+ 127 44734
+ 476 8088
+ 142 44736
= 44737 143
= 44736 1
+ 1 898
+ 5 5692
= 44741 8
refl 44740
law 44743
subst 44742 898 17444 44501 44744
spec 19485 5 44690
subst 44739 44740 18102 44745 44746
refl 44735
law 44748
subst 44738 44734 18102 44747 44749
+ 44714 1
+ 142 1970
= 44751 44752
spec 19458 350 19459
spec 44753 13 44754
subst 44716 44735 44717 44750 44755
subst 44716 44717 44661 44733 44756
+ 15550 8
+ 44714 18
= 44759 44751
refl 44758
law 44761
subst 44760 8 13 18163 44762
+ 1 18
= 44656 44764
refl 44653
law 44766
subst 44765 475 15550 44681 44767
subst 44659 44758 44713 44763 44768
subst 44659 44713 44661 44757 44769
subst 44659 44661 44662 44712 44770
subst 44658 128 17 44392 44771
subst 44657 898 142 44382 44772
mp 44654 44655 44773
intro 44774
mp 44652 5270 44775
intro 44776
gen 44777
mp 131 5270 44778
intro 44779
dne 44780
mp 44647 5270 44781
intro 44782
gen 44783
mp 146 5270 44784
intro 44785
dne 44786
intro 44787
intro 44788
gen 44789
gen 44790
gen 44791
gen 44792
mp 160 44642 44793
intro 44794
= 15619 17
spec 27603 8 5270
+ 350 18
= 44798 1
= 44798 13
= 1 36431
subst 44801 5713 127 5270 36548
subst 2256 127 5713 44802 5354
+ 1 20732
+ 36431 5
= 1 44805
= 44805 1
+ 20799 5
= 44808 1
+ 5 12961
spec 32 142 18207
+ 17 898
= 44812 25
spec 15629 1 15630
refl 15620
law 44815
subst 44813 143 12961 44814 44816
+ 20799 1
+ 17 1895
= 44818 44819
spec 8133 142 8134
spec 44820 1 44821
subst 44809 15620 44810 44817 44822
subst 44809 44810 44804 44811 44823
= 44805 13
spec 15629 5 15630
refl 15638
law 44827
subst 44825 5713 20732 44826 44828
subst 44807 44336 44804 44824 44829
subst 44806 15638 44804 44830 44828
+ 142 13
+ 350 8088
= 44833 1
+ 5 36431
= 44835 8
refl 44705
law 44837
subst 44836 5713 20732 44826 44838
spec 19486 1 19487
spec 15525 5 44840
subst 44834 44705 44804 44839 44841
= 44798 1895
refl 15619
law 44844
subst 44843 8 13 18163 44845
subst 44799 44832 44804 44842 44846
subst 44799 44804 15638 44831 44847
subst 44800 5713 127 44803 44848
subst 44799 128 17 44392 44849
mp 44796 44797 44850
intro 44851
mp 27605 5270 44852
intro 44853
gen 44854
mp 131 5270 44855
intro 44856
dne 44857
mp 1880 5270 44858
intro 44859
gen 44860
mp 131 5270 44861
intro 44862
dne 44863
intro 44864
intro 44865
gen 44866
gen 44867
gen 44868
mp 141 44795 44869
intro 44870
spec 121 0 5270
= 14445 1
subst 44873 5 1 5270 14449
mp 43383 44872 44874
intro 44875
intro 44876
gen 44877
gen 44878
mp 126 44871 44879
intro 44880
= 3611 208
spec 115 51 5270
= 1 6
subst 44884 208 673 34015 44147
subst 33996 673 208 44885 33994
mp 44882 44883 44886
intro 44887
gen 44888
mp 118 44881 44889
intro 44890
spec 110 1 5270
mp 3 44892 27340
intro 44893
gen 44894
mp 113 44891 44895
intro 44896
= 17240 1
spec 105 0 5270
mp 44898 44899 17249
intro 44900
gen 44901
mp 108 44897 44902
intro 44903
= 12406 0
spec 100 0 5270
mul0 1
law 44907
mp 44905 44906 44908
intro 44909
gen 44910
mp 103 44904 44911
intro 44912
spec 95 1 5270
mp 56 44914 15599
intro 44915
gen 44916
mp 98 44913 44917
intro 44918
spec 90 51 5270
mp 53 44920 15697
intro 44921
gen 44922
mp 93 44919 44923
intro 44924
* 69 208
* 17 236
= 44926 44927
imp 84 44928
all 44929
* 5 12406
= 12411 44931
ind 84
= 17296 70
= 1 33581
refl 12406
law 44936
subst 44935 12406 0 44908 44937
refl 33581
law 44939
subst 44934 0 12406 44938 44940
= 1 17296
mul0 5
law 44943
subst 44942 33581 0 44944 44940
subst 8921 33581 44931 44941 44945
mul0 59
law 44947
subst 12402 0 44931 44946 44948
mp 44932 44933 44949
* 784 6
= 44951 1
+ 82 69
+ 4417 784
= 44954 1
+ 83 69
+ 41730 784
= 44957 1
+ 59 5
* 17 44959
+ 69 17
* 127 44961
= 44962 391
= 1 4021
mulS 5 1
law 44965
refl 236
law 44967
subst 44964 236 44959 44966 44968
refl 44960
law 44970
subst 44963 44959 236 44969 44971
= 1 44962
* 127 1426
+ 41730 391
= 44974 44975
spec 14428 59 14429
spec 44976 5 44977
subst 44973 44960 44956 44978 44971
subst 44958 44960 44927 44972 44979
= 44954 14415
refl 44953
law 44982
subst 44981 82 83 5270 44983
subst 44955 44956 44927 44980 44984
mulS 69 1
law 44986
subst 44952 44953 44927 44985 44987
intro 44988
gen 44989
mp 44930 44950 44990
gen 44991
gen 44992
mp 87 44925 44993
intro 44994
* 2810 5
= 44996 1
* 1 18
* 5 2810
= 44999 1
+ 1916 64
+ 12320 11595
= 45002 1
+ 70 64
+ 163 11595
= 45005 3838
spec 66 1 5270
spec 65 5 45007
refl 45004
law 45009
subst 45006 64 59 45008 45010
= 45002 14298
spec 65 17 45007
refl 45001
law 45014
subst 45012 1916 70 45013 45015
subst 45003 45004 77 45011 45016
spec 15688 5 15690
subst 45000 45001 77 45017 45018
* 2810 1
* 1 2810
= 45020 45021
spec 66 18 5270
spec 45022 1 45023
subst 44997 44998 77 45019 45024
gen 45025
gen 45026
gen 45027
mp 81 44995 45028
intro 45029
* 17 43946
+ 69 235
= 45031 45032
imp 72 45033
all 45034
* 5 17240
+ 59 33581
= 45036 45037
ind 72
* 17 14443
= 45040 1
= 69 1
+ 59 0
+ 69 0
= 45044 1426
refl 45043
law 45046
subst 45045 0 33581 44945 45047
= 1 45044
add0 59
law 45050
subst 45049 45043 59 45051 45047
subst 45042 45043 45037 45048 45052
= 45040 70
refl 45036
law 45055
subst 45054 17240 1 17249 45056
subst 45041 59 45037 45053 45057
mp 45038 45039 45058
* 127 43961
= 45060 1
* 17 9
* 127 43959
= 45063 1
+ 68 17
* 127 18
+ 45066 127
= 45067 1
+ 71 17
+ 784 163
+ 45070 127
= 45071 1
+ 70 17
+ 69 45073
+ 163 127
+ 784 45075
= 45076 1444
mulS 17 1
law 45078
subst 43669 235 45073 45079 43671
refl 45074
law 45081
subst 45077 45073 235 45080 45082
+ 45070 1
+ 784 3838
= 45084 45085
+ 23274 1
+ 2492 8
= 45087 45088
all 45089
spec 23 69 5270
spec 45090 70 45091
spec 45086 17 45092
subst 45072 45074 45032 45083 45093
= 45067 3539
refl 45065
law 45096
subst 45095 68 71 5270 45097
subst 45068 45069 45032 45094 45098
mulS 17 8
law 45100
subst 45064 45065 45032 45099 45101
= 45060 391
refl 45031
law 45104
subst 45103 43946 9 43964 45105
subst 45061 45062 45032 45102 45106
intro 45107
gen 45108
mp 45035 45059 45109
gen 45110
gen 45111
mp 75 45030 45112
intro 45113
= 236 42580
imp 65 45115
all 45116
= 12406 48
ind 65
= 33581 1
subst 16193 48 0 16191 16195
subst 45120 0 48 45121 44908
mp 45118 45119 45122
= 4021 1
= 44961 1
+ 64 5
= 1 36105
spec 62 1 5270
spec 61 5 45128
refl 42580
law 45130
subst 45127 42580 45126 45129 45131
= 44961 42
refl 44959
law 45134
subst 45133 59 64 5270 45135
subst 45125 45126 42580 45132 45136
subst 45124 44959 42580 45137 44966
intro 45138
gen 45139
mp 45117 45123 45140
gen 45141
mp 67 45114 45142
intro 45143
* 6 208
+ 236 208
= 45145 45146
imp 61 45147
all 45148
+ 12406 0
= 42698 45150
ind 61
= 42702 1
+ 33581 0
= 1 45154
add0 12406
law 45156
refl 45150
law 45158
subst 45155 45150 12406 45157 45159
subst 8921 12406 45150 45160 44938
subst 45153 0 45150 45161 42706
mp 45151 45152 45162
* 183 6
= 45164 1
+ 483 183
= 45166 1
+ 60 6
+ 69 5
+ 45169 183
= 45170 1
+ 60 5
s 45172
+ 45169 17
s 45174
= 45175 1
+ 44959 1
s 45177
+ 44961 5
s 45179
= 45180 1
+ 44959 208
+ 44961 6
= 45183 44172
refl 45182
law 45185
subst 45184 44959 236 44969 45186
= 1 45183
addS 44959 1
law 45189
subst 45188 45182 45178 45190 45186
subst 45181 45182 45146 45187 45191
= 45175 208
+ 45169 1
+ 1426 5
= 45194 45195
+ 868 1
+ 1444 5
= 45197 45198
all 45199
spec 29 59 5270
spec 45200 1 45201
spec 45196 5 45202
refl 45173
law 45204
subst 45193 45172 45177 45203 45205
subst 45176 45178 45146 45192 45206
addS 60 5
law 45208
subst 45171 45173 45146 45207 45209
= 45166 17185
subst 45211 58 60 5270 42824
subst 45167 45168 45146 45210 45212
mulS 6 1
law 45214
subst 45165 42822 45146 45213 45215
intro 45216
gen 45217
mp 45149 45163 45218
gen 45219
mp 63 45144 45220
intro 45221
* 51 208
= 45223 208
imp 56 45224
all 45225
* 51 0
= 45227 0
ind 56
mul0 51
law 45230
mp 45228 45229 45231
* 51 6
= 45233 1
+ 55 51
+ 289 51
= 45236 1
+ 55 0
s 45238
+ 289 0
s 45240
= 45241 1
subst 34008 55 1 5270 34010
= 45241 208
add0 55
law 45245
refl 45239
law 45247
subst 45244 45238 55 45246 45248
subst 45242 33983 208 45243 45249
addS 55 0
law 45251
subst 45237 45239 208 45250 45252
mulS 51 1
law 45254
subst 45234 45235 208 45253 45255
intro 45256
gen 45257
mp 45226 45232 45258
mp 57 45222 45259
intro 45260
= 15679 1
+ 12406 1
+ 33581 5
= 45264 1
= 45264 13
refl 45263
law 45267
subst 45266 12406 0 44908 45268
subst 45265 2 1 27340 45269
mulS 1 0
law 45271
subst 45262 45263 1 45270 45272
gen 45273
mp 54 45261 45274
intro 45275
* 0 208
= 45277 0
imp 49 45278
all 45279
* 0 0
= 45281 0
ind 49
mul0 0
law 45284
mp 45282 45283 45285
* 0 6
= 45287 1
+ 48 0
+ 16192 0
= 45290 1
add0 48
law 45292
subst 45291 48 0 5270 45293
mulS 0 1
law 45295
subst 45288 45289 0 45294 45296
intro 45297
gen 45298
mp 45280 45286 45299
mp 50 45276 45300
intro 45301
= 128 25
imp 45303 22335
= 143 8
imp 45305 23515
all 45306
spec 40 17 5270
spec 45307 5 45308
spec 45304 1 45309
= 150 1
spec 14 5 33993
subst 8079 13 8 45312 5270
subst 45311 42 8 45313 28640
mp 36 45310 45314
intro 45315
gen 45316
gen 45317
gen 45318
mp 47 45302 45319
intro 45320
+ 17 208
= 45322 43946
imp 45323 37
imp 38 45324
all 45325
= 14443 17240
imp 45327 119
ind 38
subst 44873 17240 1 17249 5270
subst 2507 14443 1 45330 44187
intro 45331
mp 45328 45329 45332
= 44219 9
inj 25 8
law 45335
= 15447 1
subst 45337 43946 9 43964 5270
= 1 15447
addS 17 1
law 45340
refl 45322
law 45342
subst 45339 45322 44219 45341 45343
subst 44221 45322 9 45338 45344
mp 45334 45336 45345
mp 36 5270 45346
intro 45347
intro 45348
gen 45349
mp 45326 45333 45350
gen 45351
gen 45352
mp 41 45321 45353
intro 45354
+ 127 18
= 45356 1
+ 2810 5
= 45358 1
+ 8090 1
= 45360 39437
spec 8133 17 8134
spec 45361 1 45362
= 45358 13
refl 19
law 45365
subst 45364 18 8088 8118 45366
subst 45359 18129 31 45363 45367
= 1 45358
= 4703 39436
spec 15640 5 15641
spec 45370 1 45371
subst 45369 19 20 45372 45366
subst 45357 19 31 45368 45373
gen 45374
gen 45375
gen 45376
mp 35 45355 45377
intro 45378
+ 17 13
+ 150 17
= 1 45381
spec 15640 1 15641
spec 8132 5 45383
refl 26
law 45385
subst 45382 26 45380 45384 45386
= 45356 128
refl 20
law 45389
subst 45388 8 13 18163 45390
subst 45357 45380 26 45387 45391
subst 45359 20 26 45392 45372
gen 45393
gen 45394
gen 45395
mp 30 45379 45396
intro 45397
+ 18 208
+ 17 43946
= 45399 45400
imp 21 45401
all 45402
+ 8 0
+ 5 17240
= 45404 45405
ind 21
+ 18 0
= 45408 1
= 18 25
subst 45410 1 17240 17252 24353
add0 8
law 45412
subst 45409 8 45405 45411 45413
mp 45406 45407 45414
+ 2810 6
= 45416 1
s 19
s 45358
= 45419 1
s 20
s 45356
= 45422 1
+ 17 9
+ 127 43959
= 45425 128
refl 45424
law 45427
subst 45426 9 43946 43967 45428
= 1 45425
addS 17 8
law 45431
subst 45430 45424 45421 45432 45428
subst 45423 45424 45400 45429 45433
= 45419 208
refl 45418
law 45436
subst 45435 19 20 5270 45437
subst 45420 45421 45400 45434 45438
addS 18 1
law 45440
subst 45417 45418 45400 45439 45441
intro 45442
gen 45443
mp 45403 45415 45444
gen 45445
gen 45446
mp 24 45398 45447
intro 45448
= 43946 41116
imp 14 45450
all 45451
= 17240 2
ind 14
= 1 7052
refl 2
law 45456
subst 45455 2 1 27340 45457
subst 43383 1 2 45458 17249
mp 45453 45454 45459
s 13
= 1 41119
spec 11 1 5270
spec 10 5 45463
subst 45462 41116 45461 45464 41148
= 43959 208
refl 9
law 45467
subst 45466 8 13 5270 45468
subst 43960 45461 41116 45465 45469
subst 44183 9 41116 45470 43964
intro 45471
gen 45472
mp 45452 45460 45473
gen 45474
mp 16 45449 45475
intro 45476
+ 6 208
s 43946
= 45478 45479
imp 10 45480
all 45481
+ 208 0
= 45483 33997
ind 10
+ 6 0
= 45486 1
subst 44128 1 17240 17252 44147
add0 208
law 45489
subst 45487 208 33997 45488 45490
mp 45484 45485 45491
+ 183 6
= 45493 1
s 7
s 41122
= 45496 1
s 9
s 43959
= 45499 208
refl 45498
law 45501
subst 45500 9 43946 43967 45502
= 45496 208
refl 45495
law 45505
subst 45504 7 9 5270 45506
subst 45497 45498 45479 45503 45507
addS 6 1
law 45509
subst 45494 45495 45479 45508 45510
intro 45511
gen 45512
mp 45482 45492 45513
gen 45514
mp 12 45477 45515
intro 45516
+ 0 208
= 45518 208
imp 3 45519
all 45520
+ 0 0
= 45522 0
ind 3
mp 45523 45524 24349
+ 0 6
= 45526 1
s 2
s 7052
= 45529 208
refl 45528
law 45531
subst 45530 2 1 5270 45532
addS 0 1
law 45534
subst 45527 45528 208 45533 45535
intro 45536
gen 45537
mp 45521 45525 45538
mp 4 45517 45539"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 11
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 10
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 2
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 1
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 3
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 11 result21
    (link Peanis.Theory.pa target part21.rest 10 result22
    (link Peanis.Theory.pa target part22.rest 2 result23
    (link Peanis.Theory.pa target part23.rest 1 result24
    (link Peanis.Theory.pa target part24.rest 3 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n2) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n3 = 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n2) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n0))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (n3 = 0)))))))))) :=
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
