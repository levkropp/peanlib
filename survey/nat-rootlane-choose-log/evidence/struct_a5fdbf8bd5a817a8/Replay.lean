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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n5
s 10
+ 11 2
v n4
= 12 13
imp 14 6
all 15
imp 16 6
= 4 0
imp 17 18
+ 13 2
= 20 10
imp 21 6
all 22
imp 23 6
v n7
v n3
+ 25 26
v n8
= 27 28
s 1
+ 30 2
v n1
* 1 32
s 33
= 31 34
imp 35 6
all 36
imp 37 6
* 2 34
+ 39 1
= 4 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 4
+ 48 2
v n13
= 49 50
imp 51 6
all 52
imp 53 6
s 32
+ 55 2
* 48 26
s 57
= 56 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 32
= 13 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
* 48 32
s 72
+ 73 2
s 48
* 75 26
s 76
= 74 77
imp 78 6
all 79
imp 80 6
* 2 77
+ 82 72
= 13 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 71 90
imp 54 91
all 92
all 93
v n11
s 95
* 96 32
s 97
= 12 98
imp 99 6
all 100
imp 101 6
* 2 98
+ 103 10
= 4 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 102 109
imp 110 6
imp 111 6
imp 94 112
imp 113 6
imp 114 6
imp 47 115
imp 116 6
imp 117 6
all 118
imp 119 6
imp 120 6
all 121
imp 122 6
v n12
= 49 124
imp 125 6
all 126
imp 127 6
imp 128 91
all 129
all 130
s 13
+ 132 2
v n10
s 134
* 135 32
s 136
= 133 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 13
= 4 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
imp 150 6
imp 131 151
imp 152 6
imp 153 6
imp 47 154
imp 155 6
imp 156 6
all 157
imp 158 6
imp 159 6
all 160
imp 161 6
= 49 28
imp 163 6
all 164
imp 165 6
imp 166 91
all 167
all 168
s 26
+ 170 2
v n6
s 172
* 173 32
s 174
= 171 175
imp 176 6
all 177
imp 178 6
* 2 175
+ 180 26
= 4 181
imp 182 6
all 183
imp 184 6
imp 185 6
imp 179 186
imp 187 6
imp 188 6
imp 169 189
imp 190 6
imp 191 6
imp 47 192
imp 193 6
imp 194 6
all 195
imp 196 6
imp 197 6
all 198
imp 199 6
* 32 2
* 201 172
= 202 4
imp 203 6
imp 200 204
imp 205 6
imp 206 6
imp 162 207
imp 208 6
imp 209 6
imp 123 210
imp 211 6
imp 212 6
imp 29 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 224 6
all 225
imp 226 6
imp 24 227
imp 228 6
imp 19 229
imp 230 6
= 31 172
imp 232 6
all 233
imp 234 6
= 201 25
imp 236 6
all 237
imp 238 6
= 2 1
imp 240 6
= 2 172
imp 241 242
imp 239 243
all 244
imp 245 6
imp 235 246
imp 247 6
+ 25 2
= 249 1
imp 250 6
all 251
imp 252 6
imp 253 18
= 26 0
imp 255 18
* 32 124
s 257
+ 258 2
= 259 77
imp 260 6
all 261
imp 262 6
+ 82 257
= 13 264
imp 265 6
all 266
imp 267 6
imp 268 6
imp 263 269
imp 270 6
imp 71 271
imp 166 272
all 273
all 274
imp 275 189
imp 276 6
imp 277 6
imp 47 278
imp 279 6
imp 280 6
all 281
imp 282 6
imp 283 6
all 284
imp 285 6
* 2 32
= 287 13
imp 288 6
imp 286 289
imp 290 6
imp 291 6
all 292
imp 293 6
= 31 25
imp 295 6
all 296
imp 297 6
imp 255 6
* 25 2
= 300 32
imp 301 6
all 302
imp 303 6
imp 304 6
imp 299 305
imp 298 306
imp 307 6
imp 294 308
imp 309 6
imp 310 6
imp 256 311
imp 312 6
imp 313 6
imp 254 314
imp 315 6
imp 316 6
all 317
imp 318 6
imp 248 319
imp 248 6
= 32 0
imp 321 322
imp 323 6
imp 320 324
imp 325 6
= 49 172
imp 327 6
all 328
imp 329 6
* 32 134
s 331
+ 332 2
= 333 77
imp 334 6
all 335
imp 336 6
+ 82 331
= 13 338
imp 339 6
all 340
imp 341 6
imp 342 6
imp 337 343
imp 344 6
imp 71 345
imp 330 346
all 347
all 348
* 132 32
s 350
= 171 351
imp 352 6
all 353
imp 354 6
* 2 351
+ 356 26
= 4 357
imp 358 6
all 359
imp 360 6
imp 361 6
imp 355 362
imp 363 6
imp 364 6
imp 349 365
imp 366 6
imp 367 6
imp 47 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
+ 32 2
= 377 10
imp 378 6
all 379
imp 380 6
imp 376 381
imp 326 382
imp 231 383
all 384
all 385
all 386
imp 9 387
all 388
all 389
all 390"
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
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
= 7 17
imp 319 89
all 320
imp 321 89
= 25 51
imp 323 89
all 324
imp 325 89
= 0 0
imp 326 327
imp 206 327
= 247 17
imp 330 89
all 331
imp 332 89
+ 51 1
= 334 5
imp 335 89
all 336
imp 337 89
v n7
* 5 339
s 340
+ 341 1
= 342 288
imp 343 89
all 344
imp 345 89
+ 293 340
= 142 347
imp 348 89
all 349
imp 350 89
imp 351 89
imp 346 352
imp 353 89
imp 281 354
imp 266 355
all 356
all 357
s 127
+ 359 1
= 360 249
imp 361 89
all 362
imp 363 89
+ 254 127
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 364 370
imp 371 89
imp 372 89
imp 358 373
imp 374 89
imp 375 89
imp 262 376
imp 377 89
imp 378 89
all 379
imp 380 89
imp 381 89
all 382
imp 383 89
* 5 127
= 184 385
imp 386 89
all 387
imp 388 89
imp 389 89
imp 219 390
imp 391 89
imp 392 89
imp 384 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 338 398
imp 333 399
imp 400 89
imp 329 401
imp 402 89
imp 403 89
imp 328 404
imp 405 89
imp 322 406
all 407
all 408
= 247 127
imp 410 89
all 411
imp 412 89
= 334 17
imp 414 89
all 415
imp 416 89
= 128 51
imp 418 89
all 419
imp 420 89
imp 421 206
= 5 0
imp 423 206
v n6
= 184 425
imp 426 89
all 427
imp 428 89
v n8
* 5 430
s 431
+ 432 1
= 433 288
imp 434 89
all 435
imp 436 89
+ 293 431
= 142 438
imp 439 89
all 440
imp 441 89
imp 442 89
imp 437 443
imp 444 89
imp 281 445
imp 429 446
all 447
all 448
s 142
* 450 5
s 451
= 360 452
imp 453 89
all 454
imp 455 89
* 1 452
+ 457 127
= 17 458
imp 459 89
all 460
imp 461 89
imp 462 89
imp 456 463
imp 464 89
imp 465 89
imp 449 466
imp 467 89
imp 468 89
imp 262 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
= 8 127
imp 478 89
all 479
imp 480 89
* 5 142
= 360 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 481 487
imp 488 89
imp 489 89
imp 477 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 417 495
imp 413 496
imp 497 89
imp 424 498
imp 499 89
imp 500 89
imp 422 501
imp 502 89
imp 503 495
imp 417 504
imp 413 505
all 506
all 507
all 508
= 334 6
imp 510 89
all 511
imp 512 89
all 513
imp 215 322
all 515
all 516
imp 201 89
imp 518 219
all 519
all 520
= 247 142
imp 522 89
all 523
imp 524 89
= 334 127
imp 526 89
all 527
imp 528 89
= 143 51
imp 530 89
all 531
imp 532 89
imp 533 423
= 17 0
imp 535 423
= 184 339
imp 537 89
all 538
imp 539 89
v n9
* 5 541
s 542
+ 543 1
= 544 288
imp 545 89
all 546
imp 547 89
+ 293 542
= 142 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 548 554
imp 555 89
imp 281 556
imp 540 557
all 558
all 559
s 282
* 561 5
s 562
= 360 563
imp 564 89
all 565
imp 566 89
* 1 563
+ 568 127
= 17 569
imp 570 89
all 571
imp 572 89
imp 573 89
imp 567 574
imp 575 89
imp 576 89
imp 560 577
imp 578 89
imp 579 89
imp 262 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
= 8 142
imp 589 89
all 590
imp 591 89
+ 450 1
= 593 283
imp 594 89
all 595
imp 596 89
imp 597 89
imp 592 598
imp 599 89
imp 600 89
imp 588 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 529 606
imp 525 607
imp 608 89
imp 536 609
imp 610 89
imp 611 89
imp 534 612
imp 613 89
imp 486 614
imp 481 615
imp 477 616
imp 529 617
imp 525 618
all 619
all 620
all 621
all 622
= 593 561
imp 624 89
all 625
imp 626 89
+ 451 127
= 628 282
* 450 1
+ 630 17
= 631 282
imp 632 219
imp 629 633
imp 627 634
all 635
all 636
all 637
all 638
all 639
all 640
= 184 359
imp 642 89
all 643
imp 644 89
* 359 1
+ 646 17
= 647 142
imp 648 89
all 649
imp 650 89
imp 651 89
imp 645 652
imp 653 89
= 7 359
imp 655 89
all 656
imp 657 89
+ 646 5
= 659 142
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
imp 666 119
imp 654 667
all 668
all 669
all 670
all 671
* 268 1
+ 673 5
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 272 679
imp 680 89
imp 281 681
all 682
all 683
all 684
all 685
* 359 142
s 687
= 184 688
imp 689 89
all 690
imp 691 89
* 1 688
+ 693 17
= 282 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 692 699
imp 700 89
= 7 688
imp 702 89
all 703
imp 704 89
+ 693 5
= 282 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
imp 713 119
imp 701 714
all 715
all 716
all 717
all 718
all 719
* 5 425
s 721
+ 722 1
= 723 288
imp 724 89
all 725
imp 726 89
+ 293 721
= 142 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
imp 281 735
imp 266 736
all 737
all 738
imp 739 373
imp 740 89
imp 741 89
imp 262 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
= 1 51
imp 750 751
all 752
all 753
= 659 17
imp 755 89
all 756
imp 757 89
imp 758 89
imp 658 759
imp 760 89
imp 761 89
all 762
imp 763 89
all 764
all 765
imp 681 281
all 767
all 768
all 769
all 770
imp 281 89
all 772
imp 773 89
all 774
all 775
all 776
s 425
= 184 778
imp 779 89
all 780
imp 781 89
imp 782 355
all 783
all 784
s 450
* 786 5
s 787
= 360 788
imp 789 89
all 790
imp 791 89
* 1 788
+ 793 127
= 17 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 792 799
imp 800 89
imp 801 89
imp 785 802
imp 803 89
imp 804 89
imp 262 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 540 446
all 814
all 815
imp 816 577
imp 817 89
imp 818 89
imp 262 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
* 1 127
= 5 828
imp 829 89
imp 827 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 813 835
all 836
all 837
all 838
= 334 69
imp 840 89
all 841
imp 842 89
imp 338 843
imp 417 844
all 845
all 846
imp 429 355
all 848
all 849
imp 850 466
imp 851 89
imp 852 89
imp 262 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 861 338
all 862
all 863
imp 338 864
all 865
= 593 127
imp 867 89
all 868
imp 869 89
s 161
+ 871 1
= 872 163
imp 873 89
all 874
imp 875 89
imp 123 876
imp 417 877
imp 870 878
all 879
all 880
all 881
all 882
imp 421 423
imp 206 423
= 184 482
imp 886 89
all 887
imp 888 89
imp 889 89
imp 219 890
imp 891 89
imp 892 89
imp 827 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 338 898
imp 413 899
imp 900 89
imp 885 901
imp 902 89
imp 903 89
imp 884 904
imp 905 89
imp 861 906
imp 413 907
all 908
all 909
all 910
* 127 1
= 912 17
imp 913 89
all 914
imp 915 89
= 912 69
imp 917 89
all 918
imp 919 89
imp 916 920
all 921
all 922
all 923
imp 188 123
all 925
all 926
= 25 69
imp 928 89
all 929
imp 930 89
imp 338 931
all 932
all 933
= 59 17
imp 935 89
all 936
imp 937 89
imp 481 938
imp 338 939
all 940
imp 136 89
imp 941 942
imp 943 89
imp 944 89
imp 338 945
imp 946 89
imp 947 89
all 948
imp 949 89
all 950
all 951
imp 338 212
all 953
* 5 5
* 5 955
s 956
= 58 957
imp 958 89
all 959
imp 960 89
imp 338 961
all 962
* 127 17
* 964 59
* 163 70
= 965 966
all 967
all 968
all 969
all 970
= 334 142
imp 972 89
all 973
imp 974 89
= 59 282
imp 976 89
all 977
imp 978 89
imp 592 979
imp 338 980
all 981
= 25 127
imp 983 89
all 984
imp 985 89
* 183 282
s 987
* 988 5
* 359 282
s 990
* 991 1
s 992
= 989 993
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 322 1000
imp 986 1001
imp 982 1002
imp 975 1003
all 1004
all 1005
all 1006
all 1007
s 70
* 5 1009
+ 1010 1
* 17 1011
s 1012
s 69
* 1014 1009
= 1013 1015
all 1016
all 1017
all 1018
= 59 127
imp 1020 89
all 1021
imp 1022 89
imp 219 1023
imp 338 1024
all 1025
= 7 127
imp 1027 89
all 1028
imp 1029 89
* 6 142
s 1031
* 1032 1
* 688 17
s 1034
= 1033 1035
imp 1036 89
all 1037
imp 1038 89
imp 1030 1039
all 1040
imp 1041 89
all 1042
imp 1043 89
imp 1026 1044
imp 417 1045
all 1046
all 1047
s 646
+ 964 5
* 1049 1050
+ 17 1051
* 1 1050
+ 1053 17
* 1054 359
+ 1055 5
= 1052 1056
all 1057
all 1058
all 1059
all 1060
* 688 1
= 1062 5
imp 1063 89
all 1064
imp 1065 89
+ 282 5
= 1067 694
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 692 1072
imp 1073 89
imp 1066 1074
imp 701 1075
all 1076
all 1077
all 1078
all 1079
all 1080
= 59 142
imp 1082 89
all 1083
imp 1084 89
imp 481 1085
imp 338 1086
all 1087
= 5 694
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 692 1093
imp 1094 89
= 184 282
imp 1096 89
all 1097
imp 1098 89
* 183 425
s 1100
= 7 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 5
= 339 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
= 127 1107
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1105 1119
imp 1120 89
imp 1114 1121
imp 1099 1122
all 1123
all 1124
imp 1125 89
imp 1095 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 481 1131
imp 1088 1132
imp 529 1133
all 1134
all 1135
all 1136
all 1137
imp 281 592
all 1139
all 1140
all 1141
all 1142
= 143 5
imp 1144 89
all 1145
imp 1146 89
* 183 142
s 1148
= 7 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 5
= 127 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1114 1162
imp 1099 1163
all 1164
all 1165
imp 1166 89
all 1167
imp 1168 89
imp 1147 1169
imp 941 1170
imp 338 1171
all 1172
all 1173
all 1174
all 1175
* 183 339
s 1177
= 7 1178
imp 1179 89
all 1180
imp 1181 89
* 1 1178
+ 1183 5
= 430 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1182 1189
imp 1190 89
imp 1191 281
imp 429 1192
all 1193
all 1194
imp 1195 89
imp 465 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
all 1204
all 1205
all 1206
all 1207
* 183 430
s 1209
= 7 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 5
= 541 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 1114
imp 1099 1224
all 1225
all 1226
= 184 127
imp 1228 89
all 1229
imp 1230 89
= 282 1155
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1153 1236
imp 1237 89
imp 1238 1114
imp 1231 1239
imp 1227 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
* 127 282
s 1249
+ 1250 1
= 1251 788
imp 1252 89
all 1253
imp 1254 89
+ 793 1249
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 785 1264
imp 1265 89
imp 1266 89
imp 262 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 861 1275
all 1276
all 1277
all 1278
= 247 5
imp 1280 89
all 1281
imp 1282 89
= 6 0
imp 1284 206
= 334 183
imp 1286 89
all 1287
imp 1288 89
= 8 359
imp 1290 89
all 1291
imp 1292 89
s 359
+ 1294 1
= 1295 482
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
imp 1302 89
imp 477 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1289 1308
imp 413 1309
imp 1310 89
imp 1285 1311
imp 1312 89
imp 1313 89
imp 422 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
all 1319
imp 1283 1320
all 1321
= 8 51
imp 1323 89
all 1324
imp 1325 89
imp 1326 327
imp 327 327
= 334 0
imp 1329 89
all 1330
imp 1331 89
imp 231 89
all 1333
imp 1334 89
* 5 17
= 334 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1335 1341
imp 1342 89
imp 1343 89
imp 750 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1332 1349
imp 1283 1350
imp 1351 89
imp 1328 1352
imp 1353 89
imp 1354 89
imp 1327 1355
imp 1356 89
all 1357
imp 326 406
all 1359
all 1360
imp 503 89
all 1362
imp 1363 89
all 1364
all 1365
= 70 5
imp 1367 89
all 1368
imp 1369 89
imp 207 123
imp 1370 1371
all 1372
all 1373
imp 861 89
all 1375
imp 1376 89
all 1377
all 1378
= 593 563
imp 1380 89
all 1381
imp 1382 89
+ 568 142
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 816 1392
imp 1393 89
imp 1394 89
imp 262 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 827 119
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
imp 429 557
all 1410
all 1411
imp 1412 466
imp 1413 89
imp 1414 89
imp 262 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
+ 430 425
= 184 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 557
all 1429
all 1430
* 282 127
s 1432
+ 1433 1
+ 425 142
s 1435
* 1436 5
s 1437
= 1434 1438
imp 1439 89
all 1440
imp 1441 89
* 1 1438
+ 1443 1432
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1442 1449
imp 1450 89
imp 1451 89
imp 1431 1452
imp 1453 89
imp 1454 89
imp 262 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1423 1463
all 1464
all 1465
imp 861 1466
all 1467
all 1468
all 1469
= 184 430
imp 1471 89
all 1472
imp 1473 89
imp 1474 557
all 1475
all 1476
* 778 5
s 1478
= 593 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 142
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 89
imp 1477 1493
imp 1494 89
imp 1495 89
imp 262 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 588 1370
imp 1504 1505
imp 147 1506
all 1507
all 1508
all 1509
all 1510
all 1511
= 334 282
imp 1513 89
all 1514
imp 1515 89
imp 588 123
imp 1504 1517
imp 147 1518
imp 1516 1519
all 1520
all 1521
all 1522
all 1523
all 1524
= 247 282
imp 1526 89
all 1527
imp 1528 89
+ 282 1
= 1530 51
imp 1531 89
all 1532
imp 1533 89
imp 1534 535
= 127 0
imp 1536 535
v n10
* 5 1538
s 1539
+ 1540 1
= 1541 288
imp 1542 89
all 1543
imp 1544 89
+ 293 1539
= 142 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 281 1553
imp 1474 1554
all 1555
all 1556
= 360 1479
imp 1558 89
all 1559
imp 1560 89
+ 1484 127
= 17 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 1569 89
imp 1557 1570
imp 1571 89
imp 1572 89
imp 262 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
= 8 282
imp 1582 89
all 1583
imp 1584 89
+ 561 1
= 1586 721
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 1593 89
imp 1581 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 975 1599
imp 1529 1600
imp 1601 89
imp 1537 1602
imp 1603 89
imp 1604 89
imp 1535 1605
imp 1606 89
imp 1423 592
imp 986 1608
imp 1607 1609
imp 975 1610
imp 1529 1611
all 1612
all 1613
all 1614
all 1615
all 1616
imp 1335 206
all 1618
imp 503 206
imp 421 1620
all 1621
all 1622
all 1623
all 1611
all 1625
all 1626
all 1627
all 1628
imp 751 89
= 1 5
imp 1630 1631
imp 938 1632
all 1633
imp 1634 89
imp 1283 1635
imp 1636 89
imp 1637 89
= 1 17
imp 1630 1639
imp 1023 1640
all 1641
imp 1642 89
imp 333 1643
imp 1644 89
imp 1536 423
= 64 142
imp 1647 89
imp 827 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1536 89
= 912 5
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1654 1659
imp 413 1660
imp 1661 89
imp 1653 1662
imp 1663 89
imp 1664 89
imp 1646 1665
imp 1666 89
imp 1667 89
imp 884 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1645 1673
imp 1645 89
imp 1675 206
imp 1676 89
imp 1674 1677
imp 1678 89
imp 1679 206
all 1680
imp 1638 1681
all 1682
all 1683
imp 327 423
= 64 0
imp 1686 89
imp 827 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 327 89
imp 1693 1659
imp 413 1694
imp 1695 89
imp 1692 1696
imp 1697 89
imp 1698 89
imp 1685 1699
imp 1700 89
imp 1701 89
imp 884 1702
imp 1703 89
imp 1704 423
all 1705
all 1706
all 1707
imp 1704 89
all 1709
imp 1710 89
imp 1711 206
all 1712
all 1713
imp 1645 1711
imp 1715 1677
imp 1716 89
imp 1717 206
all 1718
all 1719
= 360 17
imp 1721 89
all 1722
imp 1723 89
imp 1724 206
+ 282 127
= 1726 425
v n11
= 184 1728
imp 1729 89
all 1730
imp 1731 89
* 183 5
s 1733
+ 1734 1
= 1735 288
imp 1736 89
all 1737
imp 1738 89
+ 293 1733
= 142 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1739 1745
imp 1746 89
imp 281 1747
imp 1732 1748
all 1749
all 1750
s 541
* 1752 5
s 1753
= 1586 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 282
= 17 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
imp 1767 89
imp 1751 1768
imp 1769 89
imp 1770 89
imp 262 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
= 184 1538
imp 1780 89
all 1781
imp 1782 89
imp 1783 1748
all 1784
all 1785
s 430
* 1787 5
s 1788
= 593 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 142
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 89
imp 1786 1803
imp 1804 89
imp 1805 89
imp 262 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1474 1748
all 1815
all 1816
imp 1817 1570
imp 1818 89
imp 1819 89
imp 262 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
* 59 142
= 1829 17
imp 1830 89
imp 1828 1831
imp 1832 89
imp 1833 89
imp 1814 1834
imp 1835 89
imp 1836 89
imp 1779 1837
imp 1838 89
imp 1839 89
imp 1727 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 986 1854
imp 1855 89
imp 1725 1856
imp 1857 89
imp 1858 206
imp 1724 1859
all 1860
all 1861
all 1862
all 1859
imp 201 1864
all 1865
all 1866
imp 266 1748
all 1868
all 1869
imp 1870 306
imp 1871 89
imp 1872 89
imp 262 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 429 1748
all 1882
all 1883
imp 1884 466
imp 1885 89
imp 1886 89
imp 262 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 782 1748
all 1896
all 1897
* 450 127
s 1899
+ 1900 1
= 1901 788
imp 1902 89
all 1903
imp 1904 89
+ 793 1899
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 89
imp 1898 1914
imp 1915 89
imp 1916 89
imp 262 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1895 1925
all 1926
all 1927
imp 1895 89
all 1929
imp 1930 89
all 1931
= 64 127
imp 1933 89
imp 588 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 535 89
* 142 1
= 1941 5
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 525 1947
imp 1948 89
imp 1939 1949
imp 1950 89
imp 1951 89
imp 536 1952
imp 1953 89
imp 1954 89
imp 534 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
all 1963
all 1964
imp 1679 89
all 1966
imp 1967 89
all 1968
all 1969
imp 1370 1658
imp 916 1971
all 1972
all 1973
all 1974
* 964 1
= 1976 163
imp 1977 89
all 1978
imp 1979 89
imp 1980 1370
imp 1940 1981
all 1982
all 1983
all 1984
imp 540 1554
all 1986
all 1987
imp 1988 577
imp 1989 89
imp 1990 89
imp 262 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 1933
all 2000
* 282 1
= 2002 5
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
= 184 541
imp 2008 89
all 2009
imp 2010 89
imp 2011 1554
all 2012
all 2013
s 339
* 2015 5
s 2016
= 360 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 127
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
imp 2030 89
imp 2014 2031
imp 2032 89
imp 2033 89
imp 262 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 1085
all 2043
= 143 17
imp 2045 89
all 2046
imp 2047 89
imp 2044 2048
imp 2048 2044
imp 2050 89
imp 2049 2051
imp 2052 89
imp 2007 2053
imp 2001 2054
imp 1940 2055
imp 1529 2056
all 2057
all 2058
all 2059
all 2060
all 2061
* 1 17
= 2063 142
imp 2064 89
imp 1581 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
= 2002 17
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 1654 2075
imp 1529 2076
imp 2077 89
imp 2070 2078
imp 2079 89
imp 2080 89
imp 1537 2081
imp 2082 89
imp 2083 89
imp 1535 2084
imp 2085 89
imp 588 1933
imp 2086 2087
all 2088
all 2089
all 2090
all 2091
all 2092
all 2087
imp 1957 2094
all 2095
all 2096
all 2097
all 2098
imp 1957 1948
all 2100
all 2101
all 2102
all 2103
imp 588 1085
all 2105
imp 1957 2106
all 2107
all 2108
all 2109
all 2110
imp 1957 534
all 2112
all 2113
all 2114
all 2115
+ 425 1
= 2117 51
imp 2118 89
all 2119
imp 2120 89
imp 2121 1536
= 142 0
imp 2123 1536
* 5 1728
s 2125
+ 2126 1
= 2127 288
imp 2128 89
all 2129
imp 2130 89
+ 293 2125
= 142 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 281 2139
imp 2011 2140
all 2141
all 2142
imp 2143 2031
imp 2144 89
imp 2145 89
imp 262 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
= 828 282
imp 2155 89
imp 2154 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 247 425
imp 2162 89
all 2163
imp 2164 89
imp 2123 89
* 425 1
= 2167 127
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2165 2173
imp 2174 89
imp 2161 2175
imp 2176 89
imp 2177 89
imp 2124 2178
imp 2179 89
imp 2180 89
imp 2122 2181
imp 2182 89
imp 2121 423
imp 2123 423
imp 540 2140
all 2186
all 2187
imp 2188 577
imp 2189 89
imp 2190 89
imp 262 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
= 64 282
imp 2200 89
imp 2199 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
= 2167 5
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2166 2211
imp 2165 2212
imp 2213 89
imp 2206 2214
imp 2215 89
imp 2216 89
imp 2185 2217
imp 2218 89
imp 2219 89
imp 2184 2220
imp 2221 89
= 127 5
imp 2222 2223
imp 2183 2224
all 2225
all 2226
all 2227
all 2228
all 2229
all 2230
imp 2222 89
all 2232
imp 2233 89
imp 2234 1639
all 2235
imp 1957 2236
all 2237
all 2238
all 2239
all 2240
imp 938 938
imp 102 2242
all 2243
imp 2244 89
imp 92 2245
imp 2246 89
imp 2247 89
imp 102 2248
imp 2249 89
all 2250
+ 69 1
= 2252 127
imp 2253 89
imp 1030 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 338 2262
all 2263
all 2264
= 1 127
imp 535 2266
+ 912 5
= 2268 142
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 1030 2273
imp 2274 89
imp 529 2275
imp 2276 89
imp 2267 2277
imp 2278 89
imp 2256 2279
all 2280
all 2281
all 2282
all 2283
imp 423 1639
+ 70 5
= 2286 127
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 322 2291
imp 2292 89
imp 417 2293
imp 2294 89
imp 2285 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
all 2300
all 2301
imp 1023 938
imp 1085 2303
all 2304
imp 2305 89
imp 938 2306
imp 2307 89
imp 2308 89
imp 1023 2309
imp 2310 89
imp 1085 938
imp 1023 2312
all 2313
imp 2314 89
imp 1023 2315
imp 2316 89
imp 2317 89
imp 938 2318
imp 2319 89
imp 2311 2320
all 2321
all 2322
all 2323
= 912 18
imp 2325 89
all 2326
imp 2327 89
imp 2328 1658
imp 916 2329
all 2330
all 2331
all 2332
imp 2328 916
imp 1658 2334
all 2335
all 2336
all 2337
+ 17 163
+ 0 912
= 2339 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 1370
all 2348
all 2349
* 282 5
+ 142 2351
+ 127 2002
= 2352 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
+ 127 2351
+ 17 2002
= 2361 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
= 2352 2362
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2369 2376
imp 2360 2377
all 2378
all 2379
all 2380
all 2381
* 142 5
+ 127 2383
+ 17 1941
= 2384 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
+ 17 2383
+ 127 1941
= 2393 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2392 2401
all 2402
all 2403
all 2404
= 1941 127
imp 2406 89
all 2407
imp 2408 89
imp 2392 2369
imp 2409 2410
all 2411
all 2412
all 2413
all 2414
imp 1370 2347
all 2416
all 2417
imp 979 938
imp 1085 2419
all 2420
imp 2421 89
imp 1085 2422
imp 2423 89
imp 2424 89
imp 1023 2425
imp 2426 89
imp 1023 2419
all 2428
imp 2429 89
imp 1085 2430
imp 2431 89
imp 2432 89
imp 938 2433
imp 2434 89
imp 2427 2435
imp 2360 2436
all 2437
all 2438
all 2439
all 2440
= 7 142
imp 2442 89
all 2443
imp 2444 89
+ 964 1
= 2446 142
imp 2447 89
imp 2445 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 529 2453
imp 2454 89
imp 536 2455
imp 2456 89
imp 2256 2457
all 2458
all 2459
all 2460
all 2461
imp 417 2259
imp 2463 89
imp 424 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
all 2469
all 2470
= 360 282
imp 2472 89
all 2473
imp 2474 89
* 142 127
+ 2476 17
= 2477 282
imp 2478 89
imp 2475 2479
imp 2480 89
= 7 282
imp 2482 89
all 2483
imp 2484 89
+ 2383 1
= 2486 282
imp 2487 89
imp 2485 2488
imp 2489 89
= 17 1
imp 2491 89
imp 2223 2492
imp 2493 89
imp 2490 2494
imp 2481 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
imp 2279 2256
imp 2457 2503
imp 529 2504
all 2505
all 2506
all 2507
all 2508
imp 2279 2253
imp 2457 2510
all 2511
all 2512
all 2513
all 2514
+ 142 912
= 2339 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2297 2523
all 2524
all 2525
all 2526
= 5 17
imp 1536 2528
= 184 142
imp 2530 89
all 2531
imp 2532 89
+ 1941 17
= 2534 127
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 975 2541
imp 2542 89
imp 2529 2543
imp 2544 89
imp 979 2312
all 2546
imp 2547 89
imp 1023 2548
imp 2549 89
imp 2550 89
imp 1085 2551
imp 2552 89
imp 2435 2553
imp 2545 2554
all 2555
all 2556
all 2557
all 2558
imp 2311 89
all 2560
imp 2561 89
imp 986 2562
all 2563
all 2564
all 2565
all 2562
all 2567
imp 1370 1980
all 2569
all 2570
all 2571
= 912 282
imp 2573 89
all 2574
imp 2575 89
= 912 142
imp 2577 89
all 2578
imp 2579 89
= 59 425
imp 2581 89
all 2582
imp 2583 89
imp 979 1085
imp 2584 2585
all 2586
imp 2587 89
imp 2580 2588
imp 2589 89
imp 2590 89
imp 2576 2591
imp 2592 89
* 17 282
= 59 2594
imp 2595 89
all 2596
imp 2597 89
* 17 142
= 59 2599
imp 2600 89
all 2601
imp 2602 89
* 17 127
= 59 2604
imp 2605 89
all 2606
imp 2607 89
imp 2603 2608
imp 2598 2609
imp 2593 2610
all 2611
all 2612
all 2613
all 2614
all 2615
imp 119 1370
all 2617
all 2618
imp 938 751
imp 1023 2620
all 2621
= 55 17
imp 2623 89
all 2624
imp 2625 89
= 59 51
imp 2627 89
all 2628
imp 2629 89
imp 938 2630
imp 1023 2631
all 2632
imp 2633 89
imp 97 2634
imp 2635 89
imp 2636 89
imp 2626 2637
imp 2638 89
imp 2622 2639
all 2640
all 2641
imp 1023 751
imp 938 2643
all 2644
= 59 964
imp 2646 89
all 2647
imp 2648 89
imp 2649 1023
imp 1023 2649
imp 2651 89
imp 2650 2652
imp 2653 89
imp 2645 2654
all 2655
all 2656
all 2657
imp 1085 751
imp 938 2659
all 2660
imp 2649 938
imp 938 2649
imp 2663 89
imp 2662 2664
imp 2665 89
imp 2661 2666
all 2667
all 2668
all 2669
imp 1630 2266
imp 1085 2671
all 2672
imp 2673 89
imp 413 2674
imp 2675 89
imp 916 89
imp 920 89
imp 1659 2678
imp 2677 2679
imp 2676 2680
all 2681
all 2682
all 2683
= 247 339
imp 2685 89
all 2686
imp 2687 89
= 59 430
imp 2689 89
all 2690
imp 2691 89
= 1 339
imp 1630 2693
imp 2692 2694
all 2695
imp 2696 89
imp 2688 2697
imp 2698 89
= 282 0
imp 2700 89
+ 339 1
= 2702 51
imp 2703 89
all 2704
imp 2705 89
imp 2706 1536
imp 2700 1536
v n12
* 5 2709
s 2710
+ 2711 1
= 2712 288
imp 2713 89
all 2714
imp 2715 89
+ 293 2710
= 142 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 281 2724
imp 2011 2725
all 2726
all 2727
imp 2728 2031
imp 2729 89
imp 2730 89
imp 262 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
= 2063 425
imp 2740 89
imp 2739 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
* 339 1
= 2747 17
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2701 2752
imp 2688 2753
imp 2754 89
imp 2746 2755
imp 2756 89
imp 2757 89
imp 2708 2758
imp 2759 89
imp 2760 89
imp 2707 2761
imp 2762 89
imp 2706 535
imp 2123 535
imp 1474 2725
all 2766
all 2767
imp 2768 1570
imp 2769 89
imp 2770 89
imp 262 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 2201
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 2747 5
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2166 2789
imp 2688 2790
imp 2791 89
imp 2784 2792
imp 2793 89
imp 2794 89
imp 2765 2795
imp 2796 89
imp 2797 89
imp 2764 2798
imp 2799 89
+ 127 17
= 2801 0
imp 2706 2802
* 282 142
= 2804 0
imp 2805 2802
+ 541 430
= 184 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 2725
all 2812
all 2813
+ 339 425
s 2815
* 2816 5
s 2817
= 360 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 127
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
imp 2831 89
imp 2814 2832
imp 2833 89
imp 2834 89
imp 262 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
* 1 69
* 425 282
= 2844 2845
imp 2846 89
imp 2843 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2805 89
= 2747 69
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2853 2858
imp 2688 2859
imp 2860 89
imp 2852 2861
imp 2862 89
imp 2863 89
imp 2806 2864
imp 2865 89
imp 2866 89
imp 2803 2867
imp 2868 89
imp 2800 2869
imp 2763 2870
imp 2166 2871
imp 2701 2872
imp 2699 2873
all 2874
all 2875
all 2876
all 2877
all 2878
all 2879
all 2880
imp 423 89
imp 2805 1536
= 64 2845
imp 2884 89
imp 2739 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2853 2789
imp 2688 2891
imp 2892 89
imp 2890 2893
imp 2894 89
imp 2895 89
imp 2883 2896
imp 2897 89
imp 2898 89
imp 2707 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2700 535
= 64 425
imp 2906 89
imp 2779 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2701 2789
imp 2688 2913
imp 2914 89
imp 2912 2915
imp 2916 89
imp 2917 89
imp 2905 2918
imp 2919 89
imp 2920 89
imp 2764 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2706 423
imp 540 2725
all 2928
all 2929
imp 2930 577
imp 2931 89
imp 2932 89
imp 262 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 2201
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 2792
imp 2947 89
imp 2948 89
imp 2185 2949
imp 2950 89
imp 2951 89
imp 2927 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
= 17 8
imp 2957 2958
imp 2926 2959
imp 2904 2960
all 2961
all 2962
all 2963
imp 207 2964
imp 2882 2965
imp 2676 2966
all 2967
all 2968
all 2969
= 59 339
imp 2971 89
all 2972
imp 2973 89
= 1 425
imp 1630 2975
imp 2974 2976
all 2977
imp 2978 89
imp 2165 2979
imp 2980 89
imp 2981 2904
imp 2981 89
imp 2983 535
imp 2984 89
imp 2982 2985
imp 2986 89
imp 2981 2926
imp 2983 423
imp 2989 89
imp 2988 2990
imp 2991 89
imp 2981 2957
imp 2983 206
imp 2994 89
imp 2993 2995
imp 2996 89
imp 2997 2958
imp 2992 2998
imp 2987 2999
all 3000
all 3001
all 3002
imp 207 3003
imp 2882 3004
all 3005
all 3006
all 3007
imp 1870 373
imp 3009 89
imp 3010 89
imp 262 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 751
all 3020
imp 1898 802
imp 3022 89
imp 3023 89
imp 262 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 540 1748
all 3033
all 3034
imp 3035 577
imp 3036 89
imp 3037 89
imp 262 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
* 183 1
= 5 3047
imp 3048 89
imp 3046 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3032 3054
all 3055
all 3056
imp 1895 338
all 3058
all 3059
imp 3035 1392
imp 3061 89
imp 3062 89
imp 262 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3046 119
imp 3071 3072
all 3073
all 3074
all 3075
+ 2015 1
= 3077 425
imp 3078 89
all 3079
imp 3080 89
imp 3081 2123
= 2117 339
imp 3083 89
all 3084
imp 3085 89
+ 541 127
= 3087 1538
v n15
= 184 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 1748
all 3094
all 3095
v n13
s 3097
* 3098 5
s 3099
= 1586 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 282
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3096 3114
imp 3115 89
imp 3116 89
imp 262 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
v n14
= 184 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 1748
all 3131
all 3132
s 2709
* 3134 5
s 3135
= 593 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 142
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
imp 3149 89
imp 3133 3150
imp 3151 89
imp 3152 89
imp 262 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
* 59 430
= 3162 17
imp 3163 89
imp 1828 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
imp 3169 89
imp 3125 3170
imp 3171 89
imp 3172 89
imp 3088 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3086 3187
imp 3188 89
imp 3082 3189
imp 3190 89
imp 1828 1830
imp 1814 3192
imp 1779 3193
imp 1727 3194
imp 3191 3195
all 3196
all 3197
all 3198
all 3199
all 3200
all 3201
all 3202
imp 1858 338
imp 986 3204
all 3205
all 3206
all 3207
+ 425 282
s 3209
+ 3210 1
= 3211 282
imp 3212 89
all 3213
imp 3214 89
imp 3215 1536
= 1530 3209
imp 3217 89
all 3218
imp 3219 89
+ 430 127
= 3221 2807
+ 3126 3097
= 184 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 1748
all 3228
all 3229
+ 2709 1728
s 3231
* 3232 5
s 3233
= 1586 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 282
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3230 3248
imp 3249 89
imp 3250 89
imp 262 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
= 184 3097
imp 3260 89
all 3261
imp 3262 89
imp 3263 1748
all 3264
all 3265
s 1728
* 3267 5
s 3268
= 593 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 142
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 262 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
* 59 339
= 3295 17
imp 3296 89
imp 1828 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
imp 3302 89
imp 3259 3303
imp 3304 89
imp 3305 89
imp 3222 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3220 3320
imp 3321 89
imp 3216 3322
imp 3323 89
= 1586 1789
imp 3325 89
all 3326
imp 3327 89
+ 1794 282
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 3336 89
imp 1786 3337
imp 3338 89
imp 3339 89
imp 262 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 2011 1748
all 3349
all 3350
= 593 2017
imp 3352 89
all 3353
imp 3354 89
+ 2022 142
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 3363 89
imp 3351 3364
imp 3365 89
imp 3366 89
imp 262 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
+ 1538 541
= 184 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 1748
all 3381
all 3382
+ 430 339
s 3384
* 3385 5
s 3386
= 360 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 127
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 89
imp 3383 3401
imp 3402 89
imp 3403 89
imp 262 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
* 964 5
= 3413 1
imp 3412 3414
imp 3375 3415
imp 3348 3416
imp 3324 3417
all 3418
all 3419
all 3420
all 3421
all 3422
all 3423
imp 533 535
imp 423 535
imp 1477 1570
imp 3427 89
imp 3428 89
imp 262 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 64 17
imp 3438 89
imp 3437 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 2882 1946
imp 525 3445
imp 3446 89
imp 3444 3447
imp 3448 89
imp 3449 89
imp 3426 3450
imp 3451 89
imp 3452 89
imp 3425 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 2676 3458
imp 2676 89
imp 3460 423
imp 3461 89
imp 3459 3462
imp 3463 89
imp 3464 89
imp 1828 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
all 3473
all 3474
imp 1581 1648
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 1654 2007
imp 1529 3481
imp 3482 89
imp 3480 3483
imp 3484 89
imp 3485 89
imp 1537 3486
imp 3487 89
imp 3488 89
imp 1535 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 1534 423
imp 1999 1648
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 3483
imp 3501 89
imp 3502 89
imp 1646 3503
imp 3504 89
imp 3505 89
imp 3495 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 119
imp 3494 3512
all 3513
all 3514
all 3515
all 3516
imp 3437 2201
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 2166 1946
imp 525 3523
imp 3524 89
imp 3522 3525
imp 3526 89
imp 3527 89
imp 2765 3528
imp 3529 89
imp 3530 89
imp 3425 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 2676 3536
imp 3537 3462
imp 3538 89
imp 588 2201
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 3525
imp 3545 89
imp 3546 89
imp 2185 3547
imp 3548 89
imp 3549 89
imp 534 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 2676 3555
imp 3460 206
imp 3557 89
imp 3556 3558
imp 3559 89
imp 3560 119
imp 3539 3561
all 3562
all 3563
all 3564
all 3565
imp 3351 2031
imp 3567 89
imp 3568 89
imp 262 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
= 1 142
imp 1630 3578
imp 979 3579
all 3580
imp 3581 89
imp 525 3582
imp 3583 89
imp 1534 1536
imp 423 1536
imp 2042 3439
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 2882 2007
imp 1529 3592
imp 3593 89
imp 3591 3594
imp 3595 89
imp 3596 89
imp 3586 3597
imp 3598 89
imp 3599 89
imp 3585 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3584 3605
imp 3584 89
imp 3607 535
imp 3608 89
imp 3606 3609
imp 3610 89
imp 3611 89
imp 3577 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 1581 3439
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 3594
imp 3623 89
imp 3624 89
imp 3426 3625
imp 3626 89
imp 3627 89
imp 1535 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3584 3633
imp 3607 423
imp 3635 89
imp 3634 3636
imp 3637 89
imp 3638 89
imp 3577 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 119
imp 3617 3645
all 3646
all 3647
all 3648
all 3649
= 360 1789
imp 3651 89
all 3652
imp 3653 89
+ 1794 127
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
imp 3662 89
imp 1786 3663
imp 3664 89
imp 3665 89
imp 262 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
= 1 282
imp 1630 3675
imp 2584 3676
all 3677
imp 3678 89
imp 1529 3679
imp 3680 89
imp 2121 2123
imp 423 2123
imp 1783 2140
all 3684
all 3685
imp 3686 3663
imp 3687 89
imp 3688 89
imp 262 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 3439
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 2882 2211
imp 2165 3703
imp 3704 89
imp 3702 3705
imp 3706 89
imp 3707 89
imp 3683 3708
imp 3709 89
imp 3710 89
imp 3682 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3681 3716
imp 3681 89
imp 3718 1536
imp 3719 89
imp 3717 3720
imp 3721 89
imp 3722 89
imp 3674 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
s 1538
= 184 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 1748
all 3734
all 3735
s 1787
* 3737 5
s 3738
= 360 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 127
= 17 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 89
imp 3736 3753
imp 3754 89
imp 3755 89
imp 262 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 2154 3439
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 3705
imp 3770 89
imp 3771 89
imp 3586 3772
imp 3773 89
imp 3774 89
imp 2122 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3681 3780
imp 3718 535
imp 3782 89
imp 3781 3783
imp 3784 89
imp 3785 89
imp 3764 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
= 561 0
imp 3792 423
= 64 778
imp 3794 89
imp 1999 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3792 89
imp 3801 2007
imp 1529 3802
imp 3803 89
imp 3800 3804
imp 3805 89
imp 3806 89
imp 3793 3807
imp 3808 89
imp 3809 89
imp 3495 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3584 3815
imp 3607 206
imp 3817 89
imp 3816 3818
imp 3819 89
= 5 25
imp 3820 3821
imp 3791 3822
imp 3728 3823
all 3824
all 3825
all 3826
all 3827
all 3828
imp 1370 89
imp 1960 206
all 3831
imp 3830 3832
all 3833
all 3834
imp 938 89
imp 3836 1681
all 3837
all 3838
= 2477 0
imp 3840 423
+ 2804 127
= 64 3842
imp 3843 89
imp 1999 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3840 89
imp 3850 2007
imp 1529 3851
imp 3852 89
imp 3849 3853
imp 3854 89
imp 3855 89
imp 3841 3856
imp 3857 89
imp 3858 89
imp 3495 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3584 3864
imp 3865 3818
imp 3866 89
imp 3867 206
all 3868
imp 1030 3869
imp 338 3870
all 3871
all 3872
all 3873
* 1538 541
+ 3875 430
= 184 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 1748
all 3881
all 3882
* 430 339
+ 3884 425
s 3885
* 3886 5
s 3887
= 360 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 127
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
imp 3901 89
imp 3883 3902
imp 3903 89
imp 3904 89
imp 262 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 2739 3439
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 2882 2789
imp 2688 3919
imp 3920 89
imp 3918 3921
imp 3922 89
imp 3923 89
imp 3586 3924
imp 3925 89
imp 3926 89
imp 2707 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 2981 3932
imp 3933 2985
imp 3934 89
imp 3935 89
imp 3913 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
= 184 3875
imp 3942 89
all 3943
imp 3944 89
imp 3945 1748
all 3946
all 3947
s 3884
* 3949 5
s 3950
= 360 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 127
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
imp 3964 89
imp 3948 3965
imp 3966 89
imp 3967 89
imp 262 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 2779 3439
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 3921
imp 3982 89
imp 3983 89
imp 3426 3984
imp 3985 89
imp 3986 89
imp 2764 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 2981 3992
imp 3993 2990
imp 3994 89
imp 3995 89
imp 3976 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 119
imp 3941 4002
all 4003
all 4004
imp 1030 4005
all 4006
all 4007
all 4008
imp 429 1554
all 4010
all 4011
imp 4012 466
imp 4013 89
imp 4014 89
imp 262 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 150 0
imp 2121 4024
* 1 142
= 4026 0
imp 4027 4024
+ 541 339
= 184 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 2140
all 4034
all 4035
+ 339 282
s 4037
* 4038 5
s 4039
= 360 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 127
= 17 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 89
imp 4036 4054
imp 4055 89
imp 4056 89
imp 262 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
= 828 283
imp 4066 89
imp 4065 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4027 89
imp 4073 2172
imp 2165 4074
imp 4075 89
imp 4072 4076
imp 4077 89
imp 4078 89
imp 4028 4079
imp 4080 89
imp 4081 89
imp 4025 4082
imp 4083 89
imp 4023 4084
imp 2183 4085
imp 2166 4086
imp 2165 4087
all 4088
all 4089
all 4090
all 4091
all 4092
all 4093
= 1586 1479
imp 4095 89
all 4096
imp 4097 89
+ 1484 282
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4106 89
imp 1557 4107
imp 4108 89
imp 4109 89
imp 262 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
= 1249 0
imp 4119 535
* 142 425
= 64 4121
imp 4122 89
imp 2779 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4119 89
imp 4129 2789
imp 2688 4130
imp 4131 89
imp 4128 4132
imp 4133 89
imp 4134 89
imp 4120 4135
imp 4136 89
imp 4137 89
imp 2764 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 2700 423
imp 2941 2907
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 2915
imp 4150 89
imp 4151 89
imp 4144 4152
imp 4153 89
imp 4154 89
imp 2927 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
+ 1 127
= 5 4161
imp 4160 4162
imp 4143 4163
imp 4118 4164
all 4165
all 4166
all 4167
imp 2882 4168
imp 413 4169
all 4170
all 4171
all 4172
= 184 51
imp 4174 89
all 4175
imp 4176 89
imp 4177 302
all 4178
all 4179
* 246 5
s 4181
= 360 4182
imp 4183 89
all 4184
imp 4185 89
* 1 4182
+ 4187 127
= 17 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 4186 4193
imp 4194 89
imp 4195 89
imp 4180 4196
imp 4197 89
imp 4198 89
imp 262 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
all 4207
= 2476 0
imp 4209 535
= 64 2804
imp 4211 89
imp 1581 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4209 89
imp 4218 2007
imp 1529 4219
imp 4220 89
imp 4217 4221
imp 4222 89
imp 4223 89
imp 4210 4224
imp 4225 89
imp 4226 89
imp 1535 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
+ 1 51
= 5 4233
imp 3511 4234
imp 4232 4235
all 4236
all 4237
imp 207 4238
imp 333 4239
all 4240
all 4241
* 1538 1752
= 184 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 1748
all 4248
all 4249
* 430 2015
s 4251
* 4252 5
s 4253
= 360 4254
imp 4255 89
all 4256
imp 4257 89
* 1 4254
+ 4259 127
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4258 4265
imp 4266 89
imp 4267 89
imp 4250 4268
imp 4269 89
imp 4270 89
imp 262 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 2706 2123
imp 1783 2725
all 4281
all 4282
imp 4283 3663
imp 4284 89
imp 4285 89
imp 262 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 3439
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 3921
imp 4300 89
imp 4301 89
imp 3683 4302
imp 4303 89
imp 4304 89
imp 4280 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 2981 4310
imp 2983 1536
imp 4312 89
imp 4311 4313
imp 4314 89
imp 4315 89
imp 4279 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 3976 3936
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
= 450 0
imp 4327 423
= 64 561
imp 4329 89
imp 2199 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4327 89
imp 4336 2211
imp 2165 4337
imp 4338 89
imp 4335 4339
imp 4340 89
imp 4341 89
imp 4328 4342
imp 4343 89
imp 4344 89
imp 2184 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 3681 4350
imp 3718 206
imp 4352 89
imp 4351 4353
imp 4354 89
+ 8 51
= 17 4356
imp 4355 4357
imp 4326 4358
imp 4321 4359
all 4360
all 4361
all 4362
imp 1645 4363
all 4364
all 4365
* 541 430
= 184 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 1748
all 4372
all 4373
* 339 425
s 4375
* 4376 5
s 4377
= 360 4378
imp 4379 89
all 4380
imp 4381 89
* 1 4378
+ 4383 127
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4382 4389
imp 4390 89
imp 4391 89
imp 4374 4392
imp 4393 89
imp 4394 89
imp 262 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 3786
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 2121 535
imp 1474 2140
all 4410
all 4411
imp 4412 1570
imp 4413 89
imp 4414 89
imp 262 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 3439
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 3705
imp 4429 89
imp 4430 89
imp 3426 4431
imp 4432 89
imp 4433 89
imp 4409 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 3681 4439
imp 3718 423
imp 4441 89
imp 4440 4442
imp 4443 89
imp 4444 89
imp 1828 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
= 5 42
imp 4450 4451
imp 4408 4452
all 4453
all 4454
all 4455
imp 1637 4456
all 4457
imp 535 206
+ 163 1
= 4460 17
imp 4461 89
imp 2445 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 529 4467
imp 4468 89
imp 4459 4469
imp 4470 89
imp 3577 3936
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 1828 3996
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 4451
imp 4476 4482
all 4483
all 4484
imp 4471 4485
imp 2676 4486
all 4487
all 4488
all 4489
all 2254
imp 4491 89
imp 2466 4492
all 4493
all 4494
all 4495
s 148
+ 4497 1
= 4498 150
imp 4499 89
all 4500
imp 4501 89
imp 123 4502
imp 870 4503
all 4504
all 4505
all 4506
all 4507
* 17 6
= 360 4509
imp 4510 89
all 4511
imp 4512 89
imp 2466 4513
imp 417 4514
all 4515
all 4516
all 4517
= 4460 142
imp 4519 89
all 4520
imp 4521 89
imp 219 4522
imp 4522 219
imp 4524 89
imp 4523 4525
imp 4526 89
imp 2457 4527
imp 529 4528
all 4529
all 4530
all 4531
all 4532
= 334 339
imp 4534 89
all 4535
imp 4536 89
+ 282 142
s 4538
= 2117 4539
imp 4540 89
all 4541
imp 4542 89
= 425 0
imp 4544 535
= 7 430
imp 4546 89
all 4547
imp 4548 89
* 339 127
+ 4550 1
= 4551 282
imp 4552 89
imp 4549 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4537 4558
imp 4559 89
imp 4545 4560
imp 4561 89
imp 4544 423
* 339 17
+ 4564 1
= 4565 142
imp 4566 89
imp 4549 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4537 4572
imp 4573 89
imp 4563 4574
imp 4575 89
imp 4544 206
* 339 5
+ 4578 1
= 4579 425
imp 4580 89
imp 4549 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4537 4586
imp 4587 89
imp 4577 4588
imp 4589 89
s 2801
= 8 4591
imp 4592 89
all 4593
imp 4594 89
imp 4590 4595
imp 4576 4596
imp 4562 4597
imp 4543 4598
imp 4537 4599
all 4600
all 4601
all 4602
all 4603
all 4604
all 4605
all 4606
imp 986 216
imp 132 206
imp 4609 89
imp 4608 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
all 4615
all 4616
= 593 5
imp 4618 89
all 4619
imp 4620 89
imp 1423 4621
imp 1724 4622
imp 1607 4623
imp 975 4624
imp 1529 4625
all 4626
all 4627
all 4628
all 4629
all 4630
imp 503 338
imp 132 4632
imp 413 4633
all 4634
all 4635
all 4636
= 128 142
imp 4638 89
all 4639
imp 4640 89
= 18 127
imp 4641 4642
imp 147 423
imp 4644 89
imp 4643 4645
imp 4646 89
= 174 142
imp 4648 89
all 4649
imp 4650 89
imp 4651 219
imp 4647 4652
all 4653
all 4654
all 4655
all 4656
imp 592 986
imp 1423 4658
imp 1607 4659
imp 1529 4660
all 4661
all 4662
all 4663
all 4664
all 4665
imp 326 206
imp 327 206
= 334 385
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 1335 4673
imp 4674 89
imp 4675 89
imp 861 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 1332 4681
imp 333 4682
imp 4683 89
imp 4668 4684
imp 4685 89
imp 4686 89
imp 4667 4687
imp 4688 89
imp 4689 206
all 4690
all 4691
imp 2445 4520
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 529 4697
imp 4698 89
imp 4459 4699
imp 4700 89
imp 4701 119
imp 2457 4702
all 4703
all 4704
all 4705
all 4706
= 2252 0
imp 4708 89
imp 1030 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 417 4714
imp 4715 89
imp 424 4716
imp 4717 89
imp 4718 206
all 4719
all 4720
= 3077 1789
imp 4722 89
all 4723
imp 4724 89
+ 1794 339
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 89
imp 4283 4734
imp 4735 89
imp 4736 89
imp 262 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
= 7 425
imp 4746 89
all 4747
imp 4748 89
+ 2804 1
= 4750 339
imp 4751 89
imp 4749 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 1516 4757
imp 4758 89
imp 2124 4759
imp 4760 89
+ 430 1
= 4762 51
imp 4763 89
all 4764
imp 4765 89
imp 4766 535
= 247 430
imp 4768 89
all 4769
imp 4770 89
* 5 3097
s 4772
+ 4773 1
= 4774 288
imp 4775 89
all 4776
imp 4777 89
+ 293 4772
= 142 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 281 4786
imp 1474 4787
all 4788
all 4789
imp 4790 1570
imp 4791 89
imp 4792 89
imp 262 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 1586 542
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 1585 4806
imp 4807 89
imp 4808 89
imp 4801 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 975 4814
imp 4771 4815
imp 4816 89
imp 1537 4817
imp 4818 89
imp 4819 89
imp 4767 4820
imp 4821 89
imp 4766 423
imp 540 4787
all 4824
all 4825
imp 4826 577
imp 4827 89
imp 4828 89
imp 262 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
= 8 430
imp 4838 89
all 4839
imp 4840 89
+ 1787 1
= 4842 542
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 4841 4847
imp 4848 89
imp 4849 89
imp 4837 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4537 4855
imp 4771 4856
imp 4857 89
imp 4563 4858
imp 4859 89
imp 4860 89
imp 4823 4861
imp 4862 89
= 2117 17
imp 4864 89
all 4865
imp 4866 89
= 1530 5
imp 4867 4868
= 25 425
imp 4870 89
all 4871
imp 4872 89
imp 4873 206
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 2491
imp 4863 4878
imp 4822 4879
imp 4761 4880
imp 4745 4881
all 4882
all 4883
all 4884
all 4885
all 4886
all 4887
all 4888
all 4889
= 334 425
imp 4891 89
all 4892
imp 4893 89
= 7 339
imp 4895 89
all 4896
imp 4897 89
* 425 142
+ 4899 1
= 4900 282
imp 4901 89
imp 4898 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4894 4907
imp 4908 89
imp 2708 4909
imp 4910 89
= 1586 340
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 1585 4916
imp 4917 89
imp 4918 89
imp 4423 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 975 4924
imp 2165 4925
imp 4926 89
imp 1537 4927
imp 4928 89
imp 4929 89
imp 4409 4930
imp 4931 89
= 8 425
imp 4933 89
all 4934
imp 4935 89
+ 778 1
= 4937 340
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
imp 4944 89
imp 2199 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 1516 4950
imp 2165 4951
imp 4952 89
imp 2185 4953
imp 4954 89
imp 4955 89
imp 2184 4956
imp 4957 89
imp 417 335
imp 4667 89
imp 4959 4960
imp 4961 89
imp 4962 2491
imp 4958 4963
imp 4932 4964
imp 4911 4965
all 4966
all 4967
all 4968
all 4969
all 4970
all 4971
= 1530 142
imp 4973 89
all 4974
imp 4975 89
+ 1432 1
= 4977 142
imp 4978 89
imp 4749 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 1516 4984
imp 4985 89
imp 2765 4986
imp 4987 89
imp 1999 1594
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 975 4993
imp 1529 4994
imp 4995 89
imp 1646 4996
imp 4997 89
imp 4998 89
imp 3495 4999
imp 5000 89
imp 1534 206
= 593 721
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 592 5007
imp 5008 89
imp 5009 89
imp 4023 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 529 5015
imp 1529 5016
imp 5017 89
imp 4459 5018
imp 5019 89
imp 5020 89
imp 5002 5021
imp 5022 89
imp 5023 4234
imp 5001 5024
imp 4988 5025
imp 4976 5026
imp 1529 5027
all 5028
all 5029
all 5030
all 5031
all 5032
= 48 5
imp 5034 89
all 5035
imp 5036 89
imp 5037 206
all 5038
imp 938 119
imp 1370 5040
all 5041
all 5042
imp 2630 751
all 5044
imp 326 3832
all 5046
all 5047
= 51 0
imp 5049 423
= 64 51
imp 5051 89
imp 827 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5049 89
imp 5058 1659
imp 413 5059
imp 5060 89
imp 5057 5061
imp 5062 89
imp 5063 89
imp 5050 5064
imp 5065 89
imp 5066 89
imp 884 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 206
all 5073
all 5074
imp 1645 5072
imp 5076 1677
imp 5077 89
imp 5078 206
all 5079
all 5080
imp 3019 3465
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 206
all 5087
all 5088
= 2702 3210
imp 5090 89
all 5091
imp 5092 89
= 184 2709
imp 5094 89
all 5095
imp 5096 89
imp 5097 1748
all 5098
all 5099
* 3729 5
s 5101
= 360 5102
imp 5103 89
all 5104
imp 5105 89
* 1 5102
+ 5107 127
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5106 5113
imp 5114 89
imp 5115 89
imp 5100 5116
imp 5117 89
imp 5118 89
imp 262 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 247 541
imp 5128 89
all 5129
imp 5130 89
= 59 1538
imp 5132 89
all 5133
imp 5134 89
= 1 541
imp 1630 5136
imp 5135 5137
all 5138
imp 5139 89
imp 5131 5140
imp 5141 89
+ 1538 1
= 5143 51
imp 5144 89
all 5145
imp 5146 89
imp 5147 2700
imp 423 2700
* 5 3089
s 5150
+ 5151 1
= 5152 288
imp 5153 89
all 5154
imp 5155 89
+ 293 5150
= 142 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5156 5162
imp 5163 89
imp 281 5164
imp 1732 5165
all 5166
all 5167
= 360 1754
imp 5169 89
all 5170
imp 5171 89
+ 1759 127
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 5168 5181
imp 5182 89
imp 5183 89
imp 262 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 3439
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
= 247 1538
imp 5198 89
all 5199
imp 5200 89
* 1538 1
= 5202 5
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 2882 5207
imp 5201 5208
imp 5209 89
imp 5197 5210
imp 5211 89
imp 5212 89
imp 5149 5213
imp 5214 89
imp 5215 89
imp 5148 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5142 5221
imp 5142 89
imp 5223 2123
imp 5224 89
imp 5222 5225
imp 5226 89
imp 5227 89
imp 5127 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 1751 5181
imp 5234 89
imp 5235 89
imp 262 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5147 2123
imp 1783 5165
all 5246
all 5247
imp 5248 3663
imp 5249 89
imp 5250 89
imp 262 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 3439
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 5210
imp 5265 89
imp 5266 89
imp 3683 5267
imp 5268 89
imp 5269 89
imp 5245 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5142 5275
imp 5223 1536
imp 5277 89
imp 5276 5278
imp 5279 89
imp 5280 89
imp 5244 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5147 1536
imp 2011 5165
all 5288
all 5289
imp 5290 2031
imp 5291 89
imp 5292 89
imp 262 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 3439
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 5210
imp 5307 89
imp 5308 89
imp 3586 5309
imp 5310 89
imp 5311 89
imp 5287 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5142 5317
imp 5223 535
imp 5319 89
imp 5318 5320
imp 5321 89
imp 5322 89
imp 3674 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 4766 206
imp 429 4787
all 5330
all 5331
imp 5332 466
imp 5333 89
imp 5334 89
imp 262 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 4850
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 4537 5348
imp 4771 5349
imp 5350 89
imp 4577 5351
imp 5352 89
imp 5353 89
imp 5329 5354
imp 5355 89
+ 2801 5
= 143 5357
imp 5358 89
all 5359
imp 5360 89
imp 5356 5361
imp 5328 5362
imp 5286 5363
imp 5233 5364
imp 5093 5365
all 5366
all 5367
all 5368
all 5369
all 5370
all 5371
all 5372
imp 1637 5373
all 5374
= 1586 142
imp 5376 89
all 5377
imp 5378 89
imp 5379 535
= 143 282
imp 5381 89
all 5382
imp 5383 89
+ 339 127
= 5385 430
= 1586 3269
imp 5387 89
all 5388
imp 5389 89
+ 3274 282
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5390 5396
imp 5397 89
imp 5398 89
imp 3266 5399
imp 5400 89
imp 5401 89
imp 262 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
= 593 5102
imp 5411 89
all 5412
imp 5413 89
+ 5107 142
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5422 89
imp 5100 5423
imp 5424 89
imp 5425 89
imp 262 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
* 59 425
= 5435 17
imp 5436 89
imp 1828 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 89
imp 5410 5443
imp 5444 89
imp 5445 89
imp 5386 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5384 5460
imp 5461 89
imp 5380 5462
imp 5463 89
imp 2779 1648
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 1654 2789
imp 2688 5470
imp 5471 89
imp 5469 5472
imp 5473 89
imp 5474 89
imp 1537 5475
imp 5476 89
imp 5477 89
imp 2764 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 2981 5483
imp 5484 2990
imp 5485 89
imp 2121 206
imp 2123 206
imp 429 2140
all 5489
all 5490
imp 5491 466
imp 5492 89
imp 5493 89
imp 262 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 4945
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 1516 5507
imp 2165 5508
imp 5509 89
imp 5488 5510
imp 5511 89
imp 5512 89
imp 5487 5513
imp 5514 89
imp 5515 123
imp 5486 5516
imp 5464 5517
all 5518
all 5519
all 5520
all 5521
all 5522
all 5523
imp 2706 206
imp 2700 206
imp 429 2725
all 5527
all 5528
imp 5529 466
imp 5530 89
imp 5531 89
imp 262 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
= 8 339
imp 5541 89
all 5542
imp 5543 89
= 3077 431
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5544 5549
imp 5550 89
imp 5551 89
imp 5540 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 4894 5557
imp 2688 5558
imp 5559 89
imp 5526 5560
imp 5561 89
imp 5562 89
imp 5525 5563
imp 5564 89
imp 5565 89
all 5566
= 360 542
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 481 5572
imp 5573 89
imp 5574 89
imp 5343 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 417 5580
imp 4771 5581
imp 5582 89
imp 424 5583
imp 5584 89
imp 5585 89
imp 5329 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
hyp
spec 1365 282 5592
spec 5591 142 5593
imp 2188 1392
imp 5595 89
imp 5596 89
imp 262 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 2779 5544
imp 2048 5606
imp 4863 5607
imp 4537 5608
= 334 430
imp 5610 89
all 5611
imp 5612 89
+ 541 1
= 5614 51
imp 5615 89
all 5616
imp 5617 89
imp 5618 535
= 339 0
imp 5620 535
* 5 3126
s 5622
+ 5623 1
= 5624 288
imp 5625 89
all 5626
imp 5627 89
+ 293 5622
= 142 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5628 5634
imp 5635 89
imp 281 5636
imp 1474 5637
all 5638
all 5639
imp 5640 1570
imp 5641 89
imp 5642 89
imp 262 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
= 8 541
imp 5652 89
all 5653
imp 5654 89
+ 1752 1
= 5656 1539
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
imp 5663 89
imp 5651 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5613 5669
imp 5131 5670
imp 5671 89
imp 5621 5672
imp 5673 89
imp 5674 89
imp 5619 5675
imp 5676 89
imp 5343 4841
imp 986 5678
imp 5677 5679
imp 5613 5680
all 5681
= 334 541
imp 5683 89
all 5684
imp 5685 89
imp 5147 535
= 430 0
imp 5688 535
imp 1474 5165
all 5690
all 5691
imp 5692 1570
imp 5693 89
imp 5694 89
imp 262 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
= 8 1538
imp 5704 89
all 5705
imp 5706 89
+ 3729 1
= 5708 2125
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 5715 89
imp 5703 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5686 5721
imp 5201 5722
imp 5723 89
imp 5689 5724
imp 5725 89
imp 5726 89
imp 5687 5727
imp 5728 89
imp 429 5637
all 5730
all 5731
imp 5732 466
imp 5733 89
imp 5734 89
imp 262 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 5655
imp 986 5744
imp 5729 5745
imp 5686 5746
all 5747
all 5748
+ 1728 1
= 5750 51
imp 5751 89
all 5752
imp 5753 89
imp 5754 535
= 247 1728
imp 5756 89
all 5757
imp 5758 89
v n16
* 5 5760
s 5761
+ 5762 1
= 5763 288
imp 5764 89
all 5765
imp 5766 89
+ 293 5761
= 142 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5767 5773
imp 5774 89
imp 281 5775
imp 1474 5776
all 5777
all 5778
imp 5779 1570
imp 5780 89
imp 5781 89
imp 262 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
= 1586 2710
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 1585 5795
imp 5796 89
imp 5797 89
imp 5790 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 975 5803
imp 5759 5804
imp 5805 89
imp 1537 5806
imp 5807 89
imp 5808 89
imp 5755 5809
imp 5810 89
imp 429 5165
all 5812
all 5813
imp 5814 466
imp 5815 89
imp 5816 89
imp 262 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 592
imp 986 5826
imp 5811 5827
imp 975 5828
all 5829
all 5830
all 5831
spec 1628 425 5592
spec 5832 282 5833
spec 5749 1 5834
spec 5682 17 5835
spec 5609 5 5836
mp 4894 5837 5592
mp 5565 5838 5592
imp 4766 1536
imp 2011 4787
all 5841
all 5842
imp 5843 2031
imp 5844 89
imp 5845 89
imp 262 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 2201
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
* 430 1
= 5860 5
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 2166 5865
imp 4771 5866
imp 5867 89
imp 5859 5868
imp 5869 89
imp 5870 89
imp 2124 5871
imp 5872 89
imp 5873 89
imp 5840 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 2699 5879
imp 2699 89
imp 5881 535
imp 5882 89
imp 5880 5883
imp 5884 89
= 4937 282
imp 5886 89
all 5887
imp 5888 89
imp 5889 1536
= 1530 425
imp 5891 89
all 5892
imp 5893 89
= 3221 541
= 1586 3136
imp 5896 89
all 5897
imp 5898 89
+ 3141 282
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 3133 5908
imp 5909 89
imp 5910 89
imp 262 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 3303
imp 5920 89
imp 5921 89
imp 5895 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5894 5936
imp 5937 89
imp 5890 5938
imp 5939 89
= 59 541
imp 5941 89
all 5942
imp 5943 89
= 1 430
imp 1630 5945
imp 5944 5946
all 5947
imp 5948 89
imp 4771 5949
imp 5950 89
imp 5618 2123
imp 2700 2123
imp 1783 5637
all 5954
all 5955
imp 5956 3663
imp 5957 89
imp 5958 89
imp 262 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 2907
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
* 541 1
= 5973 5
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 2701 5978
imp 5131 5979
imp 5980 89
imp 5972 5981
imp 5982 89
imp 5983 89
imp 5953 5984
imp 5985 89
imp 5986 89
imp 5952 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5951 5992
imp 5951 89
imp 5994 1536
imp 5995 89
imp 5993 5996
imp 5997 89
imp 5356 1147
imp 5998 5999
imp 3191 6000
= 4842 339
imp 6002 89
all 6003
imp 6004 89
imp 6005 2700
= 2702 430
imp 6007 89
all 6008
imp 6009 89
+ 1538 127
= 6011 1728
= 184 5760
imp 6013 89
all 6014
imp 6015 89
imp 6016 1748
all 6017
all 6018
s 3126
* 6020 5
s 6021
= 1586 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 282
= 17 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
imp 6035 89
imp 6019 6036
imp 6037 89
imp 6038 89
imp 262 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
= 593 3100
imp 6048 89
all 6049
imp 6050 89
+ 3105 142
= 17 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6051 6057
imp 6058 89
imp 6059 89
imp 3096 6060
imp 6061 89
imp 6062 89
imp 262 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
* 59 541
= 6072 17
imp 6073 89
imp 1828 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 6079 89
imp 6047 6080
imp 6081 89
imp 6082 89
imp 6012 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6010 6097
imp 6098 89
imp 6006 6099
imp 6100 89
= 64 339
imp 6102 89
imp 5703 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 4544 89
imp 6109 5207
imp 5201 6110
imp 6111 89
imp 6108 6112
imp 6113 89
imp 6114 89
imp 4545 6115
imp 6116 89
imp 6117 89
imp 5687 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 5142 6123
imp 5223 423
imp 6125 89
imp 6124 6126
imp 6127 89
imp 5618 206
imp 5620 206
imp 5743 5664
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 5613 6135
imp 5131 6136
imp 6137 89
imp 6130 6138
imp 6139 89
imp 6140 89
imp 6129 6141
imp 6142 89
imp 6143 123
imp 6128 6144
imp 6101 6145
all 6146
= 5656 430
imp 6148 89
all 6149
imp 6150 89
imp 6151 535
= 4762 541
imp 6153 89
all 6154
imp 6155 89
+ 1728 127
= 6157 2709
v n17
= 184 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 1748
all 6164
all 6165
s 3089
* 6167 5
s 6168
= 1586 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 282
= 17 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
imp 6182 89
imp 6166 6183
imp 6184 89
imp 6185 89
imp 262 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
= 593 6022
imp 6195 89
all 6196
imp 6197 89
+ 6027 142
= 17 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6198 6204
imp 6205 89
imp 6206 89
imp 6019 6207
imp 6208 89
imp 6209 89
imp 262 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 5440
imp 6219 89
imp 6220 89
imp 6194 6221
imp 6222 89
imp 6223 89
imp 6158 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6156 6238
imp 6239 89
imp 6152 6240
imp 6241 89
= 59 1728
imp 6243 89
all 6244
imp 6245 89
= 1 1538
imp 1630 6247
imp 6246 6248
all 6249
imp 6250 89
imp 5201 6251
imp 6252 89
imp 5790 1648
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
* 1728 1
= 6259 5
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 1654 6264
imp 5759 6265
imp 6266 89
imp 6258 6267
imp 6268 89
imp 6269 89
imp 1537 6270
imp 6271 89
imp 6272 89
imp 5755 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6253 6278
imp 6253 89
imp 6280 423
imp 6281 89
imp 6279 6282
imp 6283 89
imp 5147 206
imp 5688 206
imp 5825 5716
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 5686 6291
imp 5201 6292
imp 6293 89
imp 6286 6294
imp 6295 89
imp 6296 89
imp 6285 6297
imp 6298 89
imp 6299 123
imp 6284 6300
imp 6242 6301
all 6302
all 6303
= 5708 142
imp 6305 89
all 6306
imp 6307 89
imp 6308 535
= 143 1538
imp 6310 89
all 6311
imp 6312 89
= 5385 3097
v n18
= 184 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 1748
all 6320
all 6321
s 5760
* 6323 5
s 6324
= 1586 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 282
= 17 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
imp 6338 89
imp 6322 6339
imp 6340 89
imp 6341 89
imp 262 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 5443
imp 6351 89
imp 6352 89
imp 6314 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6313 6367
imp 6368 89
imp 6309 6369
imp 6370 89
= 59 2709
imp 6372 89
all 6373
imp 6374 89
= 1 1728
imp 1630 6376
imp 6375 6377
all 6378
imp 6379 89
imp 5759 6380
imp 6381 89
+ 2709 1
= 6383 51
imp 6384 89
all 6385
imp 6386 89
imp 6387 535
* 5 6159
s 6389
+ 6390 1
= 6391 288
imp 6392 89
all 6393
imp 6394 89
+ 293 6389
= 142 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 281 6403
imp 1474 6404
all 6405
all 6406
imp 6407 1570
imp 6408 89
imp 6409 89
imp 262 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 1648
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
= 247 2709
imp 6424 89
all 6425
imp 6426 89
* 2709 1
= 6428 5
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 1654 6433
imp 6427 6434
imp 6435 89
imp 6423 6436
imp 6437 89
imp 6438 89
imp 1537 6439
imp 6440 89
imp 6441 89
imp 6388 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6382 6447
imp 6382 89
imp 6449 423
imp 6450 89
imp 6448 6451
imp 6452 89
imp 5754 206
= 541 0
imp 6455 206
= 334 1538
imp 6457 89
all 6458
imp 6459 89
imp 429 5776
all 6461
all 6462
imp 6463 466
imp 6464 89
imp 6465 89
imp 262 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
= 8 1728
imp 6475 89
all 6476
imp 6477 89
+ 3267 1
= 6479 2710
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6478 6484
imp 6485 89
imp 6486 89
imp 6474 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6460 6492
imp 5759 6493
imp 6494 89
imp 6456 6495
imp 6496 89
imp 6497 89
imp 6454 6498
imp 6499 89
imp 6500 123
imp 6453 6501
imp 6371 6502
all 6503
all 6504
all 6505
= 59 3097
imp 6507 89
all 6508
imp 6509 89
= 1 2709
imp 1630 6511
imp 6510 6512
all 6513
imp 6514 89
imp 6427 6515
imp 6516 89
+ 3097 1
= 6518 51
imp 6519 89
all 6520
imp 6521 89
imp 6522 535
* 5 6315
s 6524
+ 6525 1
= 6526 288
imp 6527 89
all 6528
imp 6529 89
+ 293 6524
= 142 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 281 6538
imp 1474 6539
all 6540
all 6541
imp 6542 1570
imp 6543 89
imp 6544 89
imp 262 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 1648
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
= 247 3097
imp 6559 89
all 6560
imp 6561 89
* 3097 1
= 6563 5
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 1654 6568
imp 6562 6569
imp 6570 89
imp 6558 6571
imp 6572 89
imp 6573 89
imp 1537 6574
imp 6575 89
imp 6576 89
imp 6523 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6517 6582
imp 6517 89
imp 6584 423
imp 6585 89
imp 6583 6586
imp 6587 89
imp 6387 206
imp 429 6404
all 6590
all 6591
imp 6592 466
imp 6593 89
imp 6594 89
imp 262 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
= 4937 4772
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 4936 6608
imp 6609 89
imp 6610 89
imp 6603 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 1516 6616
imp 6427 6617
imp 6618 89
imp 5488 6619
imp 6620 89
imp 6621 89
imp 6589 6622
imp 6623 89
imp 6624 123
imp 6588 6625
imp 5464 6626
all 6627
all 6628
all 6629
all 6630
spec 5523 425 5592
spec 6631 282 6632
spec 6506 142 6633
spec 6304 127 6634
spec 6147 17 6635
spec 6001 1 6636
mp 5940 6637 5592
mp 5885 6638 5592
mp 5565 6639 5592
mp 136 5839 6640
mp 5605 6641 5592
mp 4873 5592 6642
intro 6643
gen 6644
mp 5567 5594 6645
intro 6646
dne 6647
intro 6648
intro 6649
intro 6650
gen 6651
gen 6652
gen 6653
intro 6654
gen 6655
gen 6656
gen 6657
intro 6658
imp 4837 2201
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 5868
imp 6665 89
imp 6666 89
imp 2185 6667
imp 6668 89
imp 6669 89
imp 4823 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 2699 6675
imp 5881 206
imp 6677 89
imp 6676 6678
imp 6679 89
imp 6680 206
imp 827 2907
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 2701 1659
imp 413 6687
imp 6688 89
imp 6686 6689
imp 6690 89
imp 6691 89
imp 4144 6692
imp 6693 89
imp 6694 89
imp 884 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 1645 6700
imp 6701 1677
imp 6702 89
imp 6703 206
all 6704
imp 1638 6705
spec 1683 17 5592
spec 6706 282 6707
mp 2983 6708 5592
spec 6681 5 6709
mp 5486 6710 5592
refl 5
law 6712
subst 1639 5 0 6711 6713
spec 112 1 5592
subst 219 0 5 6714 6715
mp 123 5592 6716
intro 6717
imp 5384 89
imp 327 535
imp 2779 1687
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 1693 2789
imp 2688 6726
imp 6727 89
imp 6725 6728
imp 6729 89
imp 6730 89
imp 6720 6731
imp 6732 89
imp 6733 89
imp 2764 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 2981 6739
imp 6740 2990
imp 6741 89
imp 4837 1687
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 1693 5865
imp 4771 6748
imp 6749 89
imp 6747 6750
imp 6751 89
imp 6752 89
imp 1685 6753
imp 6754 89
imp 6755 89
imp 4823 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 2699 6761
imp 6762 6678
imp 6763 89
imp 6764 206
spec 1719 282 5592
spec 6765 5 6766
imp 5854 3439
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 2882 5865
imp 4771 6773
imp 6774 89
imp 6772 6775
imp 6776 89
imp 6777 89
imp 3586 6778
imp 6779 89
imp 6780 89
imp 5840 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 2699 6786
imp 6787 5883
imp 6788 89
imp 5889 206
imp 3294 1834
imp 6791 89
imp 6792 89
imp 5919 6793
imp 6794 89
imp 6795 89
imp 5895 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 5894 6810
imp 6811 89
imp 6790 6812
imp 6813 89
imp 6814 206
= 4937 5
imp 6816 89
all 6817
imp 6818 89
= 3077 17
imp 6820 89
all 6821
imp 6822 89
imp 6823 206
= 25 339
imp 6825 89
all 6826
imp 6827 89
= 1726 1538
imp 3125 1837
imp 6830 89
imp 6831 89
imp 6829 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6828 6846
imp 6847 89
imp 6824 6848
imp 6849 89
imp 6850 206
all 6851
imp 6819 6852
spec 1866 142 5592
spec 6853 127 6854
mp 5379 6855 5592
spec 6815 17 6856
mp 5464 6857 5592
subst 6789 17 0 6858 5592
mp 6742 6767 6859
subst 1639 5 0 6860 6713
subst 219 0 5 6861 6715
intro 6862
imp 4868 89
all 6864
imp 6865 89
imp 6866 89
imp 6867 2485
spec 516 127 5592
spec 6868 142 6869
mp 6719 6870 5592
mp 5379 6863 6871
mp 123 5592 6872
intro 6873
imp 5244 89
all 6875
spec 1931 282 5592
imp 1828 89
all 6878
spec 1931 17 5592
= 2117 282
imp 6881 89
all 6882
imp 6883 89
imp 6387 423
imp 540 6404
all 6886
all 6887
imp 6888 577
imp 6889 89
imp 6890 89
imp 262 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 2201
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 2166 6433
imp 6427 6905
imp 6906 89
imp 6904 6907
imp 6908 89
imp 6909 89
imp 2185 6910
imp 6911 89
imp 6912 89
imp 6885 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6382 6918
imp 6449 206
imp 6920 89
imp 6919 6921
imp 6922 89
imp 6923 89
all 6924
imp 6703 89
all 6926
imp 6927 89
spec 1969 17 5592
spec 6928 541 6929
= 2702 425
imp 6931 89
all 6932
imp 6933 89
imp 6522 423
imp 540 6539
all 6936
all 6937
imp 6938 577
imp 6939 89
imp 6940 89
imp 262 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 2201
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 2166 6568
imp 6562 6955
imp 6956 89
imp 6954 6957
imp 6958 89
imp 6959 89
imp 2185 6960
imp 6961 89
imp 6962 89
imp 6935 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6517 6968
imp 6584 206
imp 6970 89
imp 6969 6971
imp 6972 89
imp 6973 89
all 6974
spec 6928 1538 6929
= 4762 339
imp 6977 89
all 6978
imp 6979 89
= 59 3126
imp 6981 89
all 6982
imp 6983 89
= 1 3097
imp 1630 6985
imp 6984 6986
all 6987
imp 6988 89
imp 6562 6989
imp 6990 89
+ 3126 1
= 6992 51
imp 6993 89
all 6994
imp 6995 89
imp 6996 423
v n19
* 5 6998
s 6999
+ 7000 1
= 7001 288
imp 7002 89
all 7003
imp 7004 89
+ 293 6999
= 142 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7005 7011
imp 7012 89
imp 281 7013
imp 540 7014
all 7015
all 7016
imp 7017 577
imp 7018 89
imp 7019 89
imp 262 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 2201
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
= 247 3126
imp 7034 89
all 7035
imp 7036 89
* 3126 1
= 7038 5
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 2166 7043
imp 7037 7044
imp 7045 89
imp 7033 7046
imp 7047 89
imp 7048 89
imp 2185 7049
imp 7050 89
imp 7051 89
imp 6997 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 6991 7057
imp 6991 89
imp 7059 206
imp 7060 89
imp 7058 7061
imp 7062 89
imp 7063 89
all 7064
spec 6928 1728 6929
= 5614 430
imp 7067 89
all 7068
imp 7069 89
= 59 3089
imp 7071 89
all 7072
imp 7073 89
= 1 3126
imp 1630 7075
imp 7074 7076
all 7077
imp 7078 89
imp 7037 7079
imp 7080 89
+ 3089 1
= 7082 51
imp 7083 89
all 7084
imp 7085 89
imp 7086 423
* 1728 282
= 7088 0
imp 7089 423
v n20
* 5 7091
s 7092
+ 7093 1
= 7094 288
imp 7095 89
all 7096
imp 7097 89
+ 293 7092
= 142 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 281 7106
imp 540 7107
all 7108
all 7109
imp 7110 577
imp 7111 89
imp 7112 89
imp 262 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
* 2709 425
= 64 7122
imp 7123 89
imp 7121 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
= 247 3089
imp 7130 89
all 7131
imp 7132 89
imp 7089 89
* 3089 1
= 7135 5
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7133 7141
imp 7142 89
imp 7129 7143
imp 7144 89
imp 7145 89
imp 7090 7146
imp 7147 89
imp 7148 89
imp 7087 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7081 7154
imp 7081 89
imp 7156 206
imp 7157 89
imp 7155 7158
imp 7159 89
imp 7160 89
all 7161
= 7122 0
imp 7163 423
* 3097 339
= 64 7165
imp 7166 89
imp 827 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7163 89
imp 7173 1659
imp 413 7174
imp 7175 89
imp 7172 7176
imp 7177 89
imp 7178 89
imp 7164 7179
imp 7180 89
imp 7181 89
imp 884 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 1645 7187
imp 7188 1677
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
* 541 127
spec 1969 7194 5592
spec 7193 2709 7195
= 5143 541
imp 7197 89
all 7198
imp 7199 89
+ 1538 2801
+ 7201 1
+ 541 2801
= 7202 7203
imp 7204 89
all 7205
imp 7206 89
+ 1728 5
+ 7208 1
+ 1538 5
= 7209 7210
imp 7211 89
all 7212
imp 7213 89
= 5750 1538
imp 7215 89
all 7216
imp 7217 89
imp 7214 7218
+ 2709 5
+ 7220 1
= 7221 18
imp 7222 89
all 7223
imp 7224 89
= 6383 17
imp 7226 89
all 7227
imp 7228 89
imp 7225 7229
all 7230
spec 181 541 5592
spec 7231 430 7232
spec 7219 18 7233
= 143 7203
imp 7235 89
all 7236
imp 7237 89
= 7202 142
imp 7239 89
all 7240
imp 7241 89
+ 142 127
+ 1728 7243
+ 7244 1
= 7245 282
imp 7246 89
all 7247
imp 7248 89
= 7245 5
imp 7250 89
all 7251
imp 7252 89
imp 6866 7253
imp 7249 7254
+ 430 18
+ 2709 4538
+ 7257 1
= 7258 17
imp 7259 89
all 7260
imp 7261 89
= 7258 5
imp 7263 89
all 7264
imp 7265 89
imp 123 7266
imp 7262 7267
all 7268
+ 541 18
spec 140 7270 5592
spec 7269 127 7271
spec 7255 7256 7272
= 7270 127
= 7201 1
imp 7275 7253
spec 125 7270 5592
spec 7276 127 7277
= 142 1
+ 5 127
= 7280 1
+ 541 5
+ 7282 17
+ 1538 17
+ 7284 127
= 7285 1
+ 17 541
+ 5 7287
= 1 7201
+ 5 17
+ 541 7290
+ 17 127
+ 1538 7292
= 7293 1
+ 541 17
+ 5 7295
+ 17 6011
= 7297 25
+ 1 1538
= 5143 7299
spec 15 541 5592
spec 7300 17 7301
refl 7296
law 7303
subst 7298 7295 7287 7302 7304
+ 1538 25
+ 17 5143
= 7306 7307
+ 1728 8
+ 5 5750
= 7309 7310
all 7311
spec 34 541 5592
spec 7312 5 7313
spec 7308 17 7314
subst 7294 7296 7288 7305 7315
= 7201 5143
= 128 4161
spec 15 17 5592
spec 7318 5 7319
refl 7270
law 7321
subst 7317 18 7290 7320 7322
subst 7275 7291 7288 7316 7323
subst 7289 7270 7288 7324 7322
+ 5 541
+ 7326 17
+ 17 1538
+ 7328 127
= 7329 1
+ 7328 1
= 7331 7307
+ 127 8
= 174 7333
all 7334
spec 23 5 5592
spec 7335 541 7336
spec 7332 17 7337
subst 7330 7296 7288 7305 7338
= 7285 4161
spec 7300 5 7301
refl 7283
law 7342
subst 7340 7282 7326 7341 7343
subst 7286 7327 7288 7339 7344
subst 7286 7288 7270 7325 7345
= 7280 4161
imp 7086 535
imp 1474 7107
all 7349
all 7350
imp 7351 1570
imp 7352 89
imp 7353 89
imp 262 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 2907
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 2701 7140
imp 7133 7368
imp 7369 89
imp 7367 7370
imp 7371 89
imp 7372 89
imp 2905 7373
imp 7374 89
imp 7375 89
imp 7348 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7081 7381
imp 7156 423
imp 7383 89
imp 7382 7384
imp 7385 89
= 1538 0
imp 7086 7387
= 1728 0
imp 7389 7387
imp 6016 7107
all 7391
all 7392
= 360 6022
imp 7394 89
all 7395
imp 7396 89
+ 6027 127
= 17 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7397 7403
imp 7404 89
imp 7405 89
imp 7393 7406
imp 7407 89
imp 7408 89
imp 262 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
= 64 2709
imp 7418 89
imp 7417 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7389 89
imp 7425 7140
imp 7133 7426
imp 7427 89
imp 7424 7428
imp 7429 89
imp 7430 89
imp 7390 7431
imp 7432 89
imp 7433 89
imp 7388 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7081 7439
imp 7156 6455
imp 7441 89
imp 7440 7442
imp 7443 89
= 59 5760
imp 7445 89
all 7446
imp 7447 89
= 1 3089
imp 1630 7449
imp 7448 7450
all 7451
imp 7452 89
imp 7133 7453
imp 7454 89
+ 5760 1
= 7456 51
imp 7457 89
all 7458
imp 7459 89
imp 7460 535
imp 7163 535
v n21
* 5 7463
s 7464
+ 7465 1
= 7466 288
imp 7467 89
all 7468
imp 7469 89
+ 293 7464
= 142 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 281 7478
imp 1474 7479
all 7480
all 7481
imp 7482 1570
imp 7483 89
imp 7484 89
imp 262 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 7167
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
= 247 5760
imp 7499 89
all 7500
imp 7501 89
* 5760 1
= 7503 5
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7173 7508
imp 7502 7509
imp 7510 89
imp 7498 7511
imp 7512 89
imp 7513 89
imp 7462 7514
imp 7515 89
imp 7516 89
imp 7461 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7455 7522
imp 7455 89
imp 7524 423
imp 7525 89
imp 7523 7526
imp 7527 89
imp 7460 7389
= 2709 0
imp 7530 7389
imp 6163 7479
all 7532
all 7533
= 360 6169
imp 7535 89
all 7536
imp 7537 89
+ 6174 127
= 17 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7538 7544
imp 7545 89
imp 7546 89
imp 7534 7547
imp 7548 89
imp 7549 89
imp 262 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
= 64 3097
imp 7559 89
imp 7558 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7530 89
imp 7566 7508
imp 7502 7567
imp 7568 89
imp 7565 7569
imp 7570 89
imp 7571 89
imp 7531 7572
imp 7573 89
imp 7574 89
imp 7529 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7455 7580
imp 7524 7387
imp 7582 89
imp 7581 7583
imp 7584 89
imp 7460 423
imp 540 7479
all 7587
all 7588
imp 7589 577
imp 7590 89
imp 7591 89
imp 262 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 6103
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 6109 7508
imp 7502 7606
imp 7607 89
imp 7605 7608
imp 7609 89
imp 7610 89
imp 4563 7611
imp 7612 89
imp 7613 89
imp 7586 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7455 7619
imp 7524 206
imp 7621 89
imp 7620 7622
imp 7623 89
= 5 5143
imp 7624 7625
imp 7585 7626
imp 7528 7627
= 59 6159
imp 7629 89
all 7630
imp 7631 89
= 1 5760
imp 1630 7633
imp 7632 7634
all 7635
imp 7636 89
imp 7502 7637
imp 7638 89
+ 6159 1
= 7640 51
imp 7641 89
all 7642
imp 7643 89
imp 7644 1536
= 7165 0
imp 7646 1536
v n22
* 5 7648
s 7649
+ 7650 1
= 7651 288
imp 7652 89
all 7653
imp 7654 89
+ 293 7649
= 142 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7655 7661
imp 7662 89
imp 281 7663
imp 2011 7664
all 7665
all 7666
imp 7667 2031
imp 7668 89
imp 7669 89
imp 262 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
* 3126 430
= 64 7679
imp 7680 89
imp 7678 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
= 247 6159
imp 7687 89
all 7688
imp 7689 89
imp 7646 89
* 6159 1
= 7692 5
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7691 7697
imp 7690 7698
imp 7699 89
imp 7686 7700
imp 7701 89
imp 7702 89
imp 7647 7703
imp 7704 89
imp 7705 89
imp 7645 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7639 7711
imp 7639 89
imp 7713 535
imp 7714 89
imp 7712 7715
imp 7716 89
imp 7644 535
= 3097 0
imp 7719 535
imp 1474 7664
all 7721
all 7722
imp 7723 1570
imp 7724 89
imp 7725 89
imp 262 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
= 64 3126
imp 7735 89
imp 7734 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7719 89
imp 7742 7697
imp 7690 7743
imp 7744 89
imp 7741 7745
imp 7746 89
imp 7747 89
imp 7720 7748
imp 7749 89
imp 7750 89
imp 7718 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7639 7756
imp 7713 423
imp 7758 89
imp 7757 7759
imp 7760 89
imp 7644 423
imp 5620 423
imp 540 7664
all 7764
all 7765
imp 7766 577
imp 7767 89
imp 7768 89
imp 262 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
= 64 430
imp 7778 89
imp 7777 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 5620 89
imp 7785 7697
imp 7690 7786
imp 7787 89
imp 7784 7788
imp 7789 89
imp 7790 89
imp 7763 7791
imp 7792 89
imp 7793 89
imp 7762 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7639 7799
imp 7713 206
imp 7801 89
imp 7800 7802
imp 7803 89
imp 7804 2958
imp 7761 7805
imp 7717 7806
all 7807
= 59 6315
imp 7809 89
all 7810
imp 7811 89
= 1 6159
imp 1630 7813
imp 7812 7814
all 7815
imp 7816 89
imp 7690 7817
imp 7818 89
+ 6315 1
= 7820 51
imp 7821 89
all 7822
imp 7823 89
imp 7824 1536
= 7679 0
imp 7826 1536
v n23
* 5 7828
s 7829
+ 7830 1
= 7831 288
imp 7832 89
all 7833
imp 7834 89
+ 293 7829
= 142 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7835 7841
imp 7842 89
imp 281 7843
imp 2011 7844
all 7845
all 7846
imp 7847 2031
imp 7848 89
imp 7849 89
imp 262 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
* 3089 541
= 64 7859
imp 7860 89
imp 7858 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
= 247 6315
imp 7867 89
all 7868
imp 7869 89
imp 7826 89
* 6315 1
= 7872 5
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7870 7878
imp 7879 89
imp 7866 7880
imp 7881 89
imp 7882 89
imp 7827 7883
imp 7884 89
imp 7885 89
imp 7825 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7819 7891
imp 7819 89
imp 7893 535
imp 7894 89
imp 7892 7895
imp 7896 89
imp 7824 535
= 3126 0
imp 7899 535
imp 1474 7844
all 7901
all 7902
imp 7903 1570
imp 7904 89
imp 7905 89
imp 262 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
= 64 3089
imp 7915 89
imp 7914 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7899 89
imp 7922 7877
imp 7870 7923
imp 7924 89
imp 7921 7925
imp 7926 89
imp 7927 89
imp 7900 7928
imp 7929 89
imp 7930 89
imp 7898 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7819 7936
imp 7893 423
imp 7938 89
imp 7937 7939
imp 7940 89
imp 7824 423
imp 5688 423
imp 540 7844
all 7944
all 7945
imp 7946 577
imp 7947 89
imp 7948 89
imp 262 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
= 64 541
imp 7958 89
imp 7957 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 5688 89
imp 7965 7877
imp 7870 7966
imp 7967 89
imp 7964 7968
imp 7969 89
imp 7970 89
imp 7943 7971
imp 7972 89
imp 7973 89
imp 7942 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7819 7979
imp 7893 206
imp 7981 89
imp 7980 7982
imp 7983 89
imp 7984 2958
imp 7941 7985
imp 7897 7986
all 7987
all 7988
imp 7387 89
= 59 6998
imp 7991 89
all 7992
imp 7993 89
= 1 6315
imp 1630 7995
imp 7994 7996
all 7997
imp 7998 89
imp 7870 7999
imp 8000 89
+ 6998 1
= 8002 51
imp 8003 89
all 8004
imp 8005 89
imp 8006 1536
* 3089 142
= 8008 0
imp 8009 1536
v n24
* 5 8011
s 8012
+ 8013 1
= 8014 288
imp 8015 89
all 8016
imp 8017 89
+ 293 8012
= 142 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8018 8024
imp 8025 89
imp 281 8026
imp 2011 8027
all 8028
all 8029
imp 8030 2031
imp 8031 89
imp 8032 89
imp 262 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
* 5760 282
= 64 8042
imp 8043 89
imp 8041 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
= 247 6998
imp 8050 89
all 8051
imp 8052 89
imp 8009 89
* 6998 1
= 8055 5
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8053 8061
imp 8062 89
imp 8049 8063
imp 8064 89
imp 8065 89
imp 8010 8066
imp 8067 89
imp 8068 89
imp 8007 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8001 8074
imp 8001 89
imp 8076 535
imp 8077 89
imp 8075 8078
imp 8079 89
imp 8006 535
= 3089 0
imp 8082 535
imp 1474 8027
all 8084
all 8085
imp 8086 1570
imp 8087 89
imp 8088 89
imp 262 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
= 64 5760
imp 8098 89
imp 8097 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8082 89
imp 8105 8060
imp 8053 8106
imp 8107 89
imp 8104 8108
imp 8109 89
imp 8110 89
imp 8083 8111
imp 8112 89
imp 8113 89
imp 8081 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8001 8119
imp 8076 423
imp 8121 89
imp 8120 8122
imp 8123 89
imp 8006 423
imp 540 8027
all 8126
all 8127
imp 8128 577
imp 8129 89
imp 8130 89
imp 262 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 2201
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 2166 8060
imp 8053 8145
imp 8146 89
imp 8144 8147
imp 8148 89
imp 8149 89
imp 2185 8150
imp 8151 89
imp 8152 89
imp 8125 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8001 8158
imp 8076 206
imp 8160 89
imp 8159 8161
imp 8162 89
imp 8163 2958
imp 8124 8164
imp 8080 8165
all 8166
all 8167
all 8168
imp 207 8169
imp 7425 8170
= 59 7091
imp 8172 89
all 8173
imp 8174 89
= 1 6998
imp 1630 8176
imp 8175 8177
all 8178
imp 8179 89
imp 8053 8180
imp 8181 89
+ 7091 1
= 8183 51
imp 8184 89
all 8185
imp 8186 89
imp 8187 1536
v n25
* 5 8189
s 8190
+ 8191 1
= 8192 288
imp 8193 89
all 8194
imp 8195 89
+ 293 8190
= 142 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8196 8202
imp 8203 89
imp 281 8204
imp 2011 8205
all 8206
all 8207
imp 8208 2031
imp 8209 89
imp 8210 89
imp 262 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 2885
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 247 7091
imp 8225 89
all 8226
imp 8227 89
* 7091 1
= 8229 5
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 2853 8234
imp 8228 8235
imp 8236 89
imp 8224 8237
imp 8238 89
imp 8239 89
imp 2883 8240
imp 8241 89
imp 8242 89
imp 8188 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8182 8248
imp 8182 89
imp 8250 535
imp 8251 89
imp 8249 8252
imp 8253 89
imp 8187 535
imp 1474 8205
all 8256
all 8257
imp 8258 1570
imp 8259 89
imp 8260 89
imp 262 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 2907
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 2701 8234
imp 8228 8275
imp 8276 89
imp 8274 8277
imp 8278 89
imp 8279 89
imp 2905 8280
imp 8281 89
imp 8282 89
imp 8255 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8182 8288
imp 8250 423
imp 8290 89
imp 8289 8291
imp 8292 89
imp 8187 423
imp 540 8205
all 8295
all 8296
imp 8297 577
imp 8298 89
imp 8299 89
imp 262 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 2201
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 2166 8234
imp 8228 8314
imp 8315 89
imp 8313 8316
imp 8317 89
imp 8318 89
imp 2185 8319
imp 8320 89
imp 8321 89
imp 8294 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8182 8327
imp 8250 206
imp 8329 89
imp 8328 8330
imp 8331 89
imp 8332 2958
imp 8293 8333
imp 8254 8334
all 8335
all 8336
all 8337
imp 207 8338
imp 2882 8339
all 8340
spec 3007 3097 5592
spec 8341 1538 8342
spec 8171 142 8343
= 0 1538
= 334 1728
imp 8346 89
all 8347
imp 8348 89
= 0 1
imp 8350 89
imp 338 8351
spec 204 0 5592
spec 8352 1538 8353
+ 3098 1
= 8355 2709
imp 8356 89
all 8357
imp 8358 89
imp 8359 7387
= 6383 3097
imp 8361 89
all 8362
imp 8363 89
+ 3089 127
= 8365 5760
= 184 7463
imp 8367 89
all 8368
imp 8369 89
imp 8370 1748
all 8371
all 8372
s 6998
* 8374 5
s 8375
= 1586 8376
imp 8377 89
all 8378
imp 8379 89
* 1 8376
+ 8381 282
= 17 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8380 8387
imp 8388 89
imp 8389 89
imp 8373 8390
imp 8391 89
imp 8392 89
imp 262 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
= 184 7091
imp 8402 89
all 8403
imp 8404 89
imp 8405 1748
all 8406
all 8407
s 6315
* 8409 5
s 8410
= 593 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 142
= 17 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
imp 8424 89
imp 8408 8425
imp 8426 89
imp 8427 89
imp 262 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
* 59 3126
= 8437 17
imp 8438 89
imp 1828 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
imp 8444 89
imp 8401 8445
imp 8446 89
imp 8447 89
imp 8366 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8364 8462
imp 8463 89
imp 8360 8464
imp 8465 89
= 6518 3126
imp 8467 89
all 8468
imp 8469 89
+ 6020 1
= 8471 3097
imp 8472 89
all 8473
imp 8474 89
imp 8475 206
+ 5760 127
= 8477 6159
= 184 7648
imp 8479 89
all 8480
imp 8481 89
imp 8482 1748
all 8483
all 8484
s 7091
* 8486 5
s 8487
= 1586 8488
imp 8489 89
all 8490
imp 8491 89
* 1 8488
+ 8493 282
= 17 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8492 8499
imp 8500 89
imp 8501 89
imp 8485 8502
imp 8503 89
imp 8504 89
imp 262 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
= 593 8376
imp 8514 89
all 8515
imp 8516 89
+ 8381 142
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 8373 8526
imp 8527 89
imp 8528 89
imp 262 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 1834
imp 8538 89
imp 8539 89
imp 8513 8540
imp 8541 89
imp 8542 89
imp 8478 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8470 8557
imp 8558 89
imp 8476 8559
imp 8560 89
imp 8561 338
imp 8470 8562
= 25 3089
imp 8564 89
all 8565
imp 8566 89
+ 6167 1
= 8568 17
imp 8569 89
all 8570
imp 8571 89
imp 8572 206
= 1726 6315
= 184 7828
imp 8575 89
all 8576
imp 8577 89
imp 8578 1748
all 8579
all 8580
s 7463
* 8582 5
s 8583
= 1586 8584
imp 8585 89
all 8586
imp 8587 89
* 1 8584
+ 8589 282
= 17 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8588 8595
imp 8596 89
imp 8597 89
imp 8581 8598
imp 8599 89
imp 8600 89
imp 262 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 1837
imp 8610 89
imp 8611 89
imp 8574 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8567 8626
imp 8627 89
imp 8573 8628
imp 8629 89
imp 8630 338
imp 8567 8631
all 8632
spec 3207 2709 5592
spec 8633 1728 8634
spec 8563 1538 8635
mp 8364 8636 5592
mp 8466 8637 5592
mp 8349 8354 8638
refl 1538
law 8640
subst 6376 1538 0 5592 8641
mp 8345 8639 8642
intro 8643
mp 7990 8344 8644
= 0 142
spec 8352 142 8353
= 3077 5102
imp 8648 89
all 8649
imp 8650 89
+ 5107 339
= 17 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8651 8657
imp 8658 89
imp 8659 89
imp 5100 8660
imp 8661 89
imp 8662 89
imp 262 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
= 360 3269
imp 8672 89
all 8673
imp 8674 89
+ 3274 127
= 17 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8683 89
imp 3266 8684
imp 8685 89
imp 8686 89
imp 262 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 338
spec 3059 339 5592
spec 8696 142 8697
mp 8671 8698 5592
mp 1516 8647 8699
refl 142
law 8701
subst 3675 142 0 5592 8702
mp 8646 8700 8703
intro 8704
mp 2166 8645 8705
spec 7989 1 8706
spec 7808 541 8707
spec 7628 5 8708
mp 7160 8709 5592
mp 7444 8710 5592
mp 7386 8711 5592
refl 42
law 8713
subst 7347 1 7282 8712 8714
subst 7281 7283 7270 7346 8715
imp 7086 1536
imp 4544 1536
imp 2011 7107
all 8719
all 8720
imp 8721 2031
imp 8722 89
imp 8723 89
imp 262 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 6103
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 6109 7140
imp 7133 8738
imp 8739 89
imp 8737 8740
imp 8741 89
imp 8742 89
imp 8718 8743
imp 8744 89
imp 8745 89
imp 8717 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 7081 8751
imp 7156 535
imp 8753 89
imp 8752 8754
imp 8755 89
imp 7086 2123
* 7088 425
= 8758 0
imp 8759 2123
imp 1783 7107
all 8761
all 8762
imp 8763 3663
imp 8764 89
imp 8765 89
imp 262 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
* 7122 339
= 64 8775
imp 8776 89
imp 8774 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8759 89
imp 8783 7140
imp 7133 8784
imp 8785 89
imp 8782 8786
imp 8787 89
imp 8788 89
imp 8760 8789
imp 8790 89
imp 8791 89
imp 8757 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 7081 8797
imp 7156 1536
imp 8799 89
imp 8798 8800
imp 8801 89
imp 7460 2700
= 8775 0
imp 8804 2700
imp 1732 7479
all 8806
all 8807
imp 8808 5181
imp 8809 89
imp 8810 89
imp 262 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
* 7165 430
= 64 8820
imp 8821 89
imp 8819 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8804 89
imp 8828 7508
imp 7502 8829
imp 8830 89
imp 8827 8831
imp 8832 89
imp 8833 89
imp 8805 8834
imp 8835 89
imp 8836 89
imp 8803 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 7455 8842
imp 7524 2123
imp 8844 89
imp 8843 8845
imp 8846 89
imp 7600 7779
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 7785 7508
imp 7502 8853
imp 8854 89
imp 8852 8855
imp 8856 89
imp 8857 89
imp 7763 8858
imp 8859 89
imp 8860 89
imp 7586 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 7455 8866
imp 8867 7622
imp 8868 89
= 142 8
imp 8869 8870
imp 7528 8871
imp 8847 8872
imp 7644 4544
= 8820 0
imp 8875 4544
imp 5097 7664
all 8877
all 8878
imp 8879 5116
imp 8880 89
imp 8881 89
imp 262 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
* 7679 541
= 64 8891
imp 8892 89
imp 8890 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8875 89
imp 8899 7697
imp 7690 8900
imp 8901 89
imp 8898 8902
imp 8903 89
imp 8904 89
imp 8876 8905
imp 8906 89
imp 8907 89
imp 8874 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 7639 8913
imp 7713 2700
imp 8915 89
imp 8914 8916
imp 8917 89
imp 7646 535
imp 7734 7681
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 7700
imp 8925 89
imp 8926 89
imp 8919 8927
imp 8928 89
imp 8929 89
imp 7718 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 7639 8935
imp 8936 7759
imp 8937 89
imp 7777 7959
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 7965 7697
imp 7690 8944
imp 8945 89
imp 8943 8946
imp 8947 89
imp 8948 89
imp 7943 8949
imp 8950 89
imp 8951 89
imp 7762 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 7639 8957
imp 8958 7802
imp 8959 89
= 282 8
imp 8960 8961
imp 8938 8962
imp 8918 8963
all 8964
= 8891 0
imp 8966 1536
* 7859 1538
= 64 8968
imp 8969 89
imp 7858 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8966 89
imp 8976 7877
imp 7870 8977
imp 8978 89
imp 8975 8979
imp 8980 89
imp 8981 89
imp 8967 8982
imp 8983 89
imp 8984 89
imp 7825 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 7819 8990
imp 8991 7895
imp 8992 89
imp 7826 535
imp 7914 7861
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 7880
imp 9000 89
imp 9001 89
imp 8994 9002
imp 9003 89
imp 9004 89
imp 7898 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 7819 9010
imp 9011 7939
imp 9012 89
imp 6455 423
= 64 1538
imp 9015 89
imp 7957 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 6455 89
imp 9022 7877
imp 7870 9023
imp 9024 89
imp 9021 9025
imp 9026 89
imp 9027 89
imp 9014 9028
imp 9029 89
imp 9030 89
imp 7942 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 7819 9036
imp 9037 7982
imp 9038 89
imp 9039 2958
imp 9013 9040
imp 8993 9041
all 9042
all 9043
* 1538 142
= 9045 0
imp 9046 89
* 7859 142
= 9048 0
imp 9049 1536
* 5760 1538
* 9051 282
= 64 9052
imp 9053 89
imp 8041 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9049 89
imp 9060 8060
imp 8053 9061
imp 9062 89
imp 9059 9063
imp 9064 89
imp 9065 89
imp 9050 9066
imp 9067 89
imp 9068 89
imp 8007 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 8001 9074
imp 9075 8078
imp 9076 89
= 7859 0
imp 9078 535
= 64 9051
imp 9080 89
imp 8097 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9078 89
imp 9087 8060
imp 8053 9088
imp 9089 89
imp 9086 9090
imp 9091 89
imp 9092 89
imp 9079 9093
imp 9094 89
imp 9095 89
imp 8081 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 8001 9101
imp 9102 8122
imp 9103 89
imp 9104 8164
imp 9077 9105
all 9106
all 9107
all 9108
imp 207 9109
imp 7134 9110
spec 8341 9045 8342
spec 9111 282 9112
= 0 9045
= 334 7088
imp 9115 89
all 9116
imp 9117 89
spec 8352 9045 8353
= 334 2709
imp 9120 89
all 9121
imp 9122 89
* 2709 5
= 334 9124
imp 9125 89
all 9126
imp 9127 89
imp 338 9128
imp 9123 9129
spec 846 1538 5592
spec 9130 142 9131
mp 8349 9132 8638
mp 1516 9133 8699
mp 9118 9119 9134
= 1 7088
refl 9045
law 9137
subst 9136 9045 0 5592 9138
mp 9114 9135 9139
intro 9140
mp 9047 9113 9141
= 0 282
spec 8352 282 8353
= 4842 6022
imp 9145 89
all 9146
imp 9147 89
+ 6027 430
= 17 9149
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 9148 9154
imp 9155 89
imp 9156 89
imp 6019 9157
imp 9158 89
imp 9159 89
imp 262 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 6166 7547
imp 9169 89
imp 9170 89
imp 262 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 338
spec 3059 1728 5592
spec 9180 282 9181
mp 9168 9182 5592
mp 4894 9144 9183
refl 282
law 9185
subst 2975 282 0 5592 9186
mp 9143 9184 9187
intro 9188
mp 2701 9142 9189
spec 9044 127 9190
spec 8965 1 9191
spec 8873 17 9192
imp 8819 3439
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 2882 7508
imp 7502 9199
imp 9200 89
imp 9198 9201
imp 9202 89
imp 9203 89
imp 5149 9204
imp 9205 89
imp 9206 89
imp 8803 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 7455 9212
imp 9213 8845
imp 9214 89
* 9045 282
= 1 8758
+ 2709 5760
= 184 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 1748
all 9223
all 9224
+ 1538 3126
s 9226
* 9227 5
s 9228
= 5656 9229
imp 9230 89
all 9231
imp 9232 89
* 1 9229
+ 9234 541
= 17 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9233 9240
imp 9241 89
imp 9242 89
imp 9225 9243
imp 9244 89
imp 9245 89
imp 262 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
+ 430 2709
s 9255
+ 9256 1
= 9257 2709
imp 9258 89
all 9259
imp 9260 89
imp 9261 7387
= 6383 9255
imp 9263 89
all 9264
imp 9265 89
+ 1728 3089
= 8365 9267
+ 5760 7091
= 184 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 1748
all 9274
all 9275
+ 3126 6315
s 9277
* 9278 5
s 9279
= 1586 9280
imp 9281 89
all 9282
imp 9283 89
* 1 9280
+ 9285 282
= 17 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9284 9291
imp 9292 89
imp 9293 89
imp 9276 9294
imp 9295 89
imp 9296 89
imp 262 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 8445
imp 9306 89
imp 9307 89
imp 9268 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9266 9322
imp 9323 89
imp 9262 9324
imp 9325 89
+ 541 3097
s 9327
+ 9328 1
= 9329 3097
imp 9330 89
all 9331
imp 9332 89
imp 9333 7389
= 6518 9327
imp 9335 89
all 9336
imp 9337 89
= 8477 9218
+ 6159 7463
= 184 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 1748
all 9345
all 9346
+ 3089 6998
s 9348
* 9349 5
s 9350
= 1586 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 282
= 17 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
imp 9364 89
imp 9347 9365
imp 9366 89
imp 9367 89
imp 262 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
* 59 3089
= 9377 17
imp 9378 89
imp 1828 9379
imp 9380 89
imp 9381 89
imp 8537 9382
imp 9383 89
imp 9384 89
imp 9376 9385
imp 9386 89
imp 9387 89
imp 9339 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9338 9402
imp 9403 89
imp 9334 9404
imp 9405 89
= 4842 3269
imp 9407 89
all 9408
imp 9409 89
+ 3274 430
= 17 9411
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 9410 9416
imp 9417 89
imp 9418 89
imp 3266 9419
imp 9420 89
imp 9421 89
imp 262 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
= 5656 6169
imp 9431 89
all 9432
imp 9433 89
+ 6174 541
= 17 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
imp 9442 89
imp 6166 9443
imp 9444 89
imp 9445 89
imp 262 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
+ 3097 6159
= 184 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 1748
all 9460
all 9461
s 9267
* 9463 5
s 9464
= 360 9465
imp 9466 89
all 9467
imp 9468 89
* 1 9465
+ 9470 127
= 17 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9469 9476
imp 9477 89
imp 9478 89
imp 9462 9479
imp 9480 89
imp 9481 89
imp 262 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
= 8758 1
imp 9490 9491
imp 9454 9492
imp 9430 9493
imp 9406 9494
+ 9227 1
= 9496 3126
imp 9497 89
all 9498
imp 9499 89
imp 9500 7530
= 6992 9226
imp 9502 89
all 9503
imp 9504 89
+ 6159 127
= 9506 9455
+ 6315 7648
= 184 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 1748
all 9513
all 9514
s 9269
* 9516 5
s 9517
= 1586 9518
imp 9519 89
all 9520
imp 9521 89
* 1 9518
+ 9523 282
= 17 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9522 9529
imp 9530 89
imp 9531 89
imp 9515 9532
imp 9533 89
imp 9534 89
imp 262 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
= 593 8488
imp 9544 89
all 9545
imp 9546 89
+ 8493 142
= 17 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9547 9553
imp 9554 89
imp 9555 89
imp 8485 9556
imp 9557 89
imp 9558 89
imp 262 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
* 59 5760
= 9568 17
imp 9569 89
imp 1828 9570
imp 9571 89
imp 9572 89
imp 9567 9573
imp 9574 89
imp 9575 89
imp 9543 9576
imp 9577 89
imp 9578 89
imp 9507 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9505 9593
imp 9594 89
imp 9501 9595
imp 9596 89
= 5656 3136
imp 9598 89
all 9599
imp 9600 89
+ 3141 541
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9601 9607
imp 9608 89
imp 9609 89
imp 3133 9610
imp 9611 89
imp 9612 89
imp 262 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
= 593 6325
imp 9622 89
all 9623
imp 9624 89
+ 6330 142
= 17 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9625 9631
imp 9632 89
imp 9633 89
imp 6322 9634
imp 9635 89
imp 9636 89
imp 262 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
= 184 9277
imp 9646 89
all 9647
imp 9648 89
imp 9649 1748
all 9650
all 9651
s 9218
* 9653 5
s 9654
= 360 9655
imp 9656 89
all 9657
imp 9658 89
* 1 9655
+ 9660 127
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9659 9666
imp 9667 89
imp 9668 89
imp 9652 9669
imp 9670 89
imp 9671 89
imp 262 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
* 7122 5
= 9681 1
imp 9680 9682
imp 9645 9683
imp 9621 9684
imp 9597 9685
all 9686
+ 9463 1
= 9688 3089
imp 9689 89
all 9690
imp 9691 89
imp 9692 7719
= 7082 9267
imp 9694 89
all 9695
imp 9696 89
+ 6315 127
= 9698 9277
+ 6998 7828
= 184 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 1748
all 9705
all 9706
s 9340
* 9708 5
s 9709
= 1586 9710
imp 9711 89
all 9712
imp 9713 89
* 1 9710
+ 9715 282
= 17 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9714 9721
imp 9722 89
imp 9723 89
imp 9707 9724
imp 9725 89
imp 9726 89
imp 262 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
= 593 8584
imp 9736 89
all 9737
imp 9738 89
+ 8589 142
= 17 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
imp 9747 89
imp 8581 9748
imp 9749 89
imp 9750 89
imp 262 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
* 59 6159
= 9760 17
imp 9761 89
imp 1828 9762
imp 9763 89
imp 9764 89
imp 9759 9765
imp 9766 89
imp 9767 89
imp 9735 9768
imp 9769 89
imp 9770 89
imp 9699 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9697 9785
imp 9786 89
imp 9693 9787
imp 9788 89
= 184 6998
imp 9790 89
all 9791
imp 9792 89
imp 9793 1748
all 9794
all 9795
s 6159
* 9797 5
s 9798
= 593 9799
imp 9800 89
all 9801
imp 9802 89
* 1 9799
+ 9804 142
= 17 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9803 9810
imp 9811 89
imp 9812 89
imp 9796 9813
imp 9814 89
imp 9815 89
imp 262 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
= 184 9348
imp 9825 89
all 9826
imp 9827 89
imp 9828 1748
all 9829
all 9830
s 9455
* 9832 5
s 9833
= 360 9834
imp 9835 89
all 9836
imp 9837 89
* 1 9834
+ 9839 127
= 17 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9838 9845
imp 9846 89
imp 9847 89
imp 9831 9848
imp 9849 89
imp 9850 89
imp 262 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
* 3097 17
* 9860 5
= 9861 1
imp 9859 9862
imp 9824 9863
imp 3125 9864
imp 9789 9865
all 9866
all 9867
+ 9653 1
= 9869 5760
imp 9870 89
all 9871
imp 9872 89
imp 9873 1536
= 7456 9218
imp 9875 89
all 9876
imp 9877 89
+ 6998 127
= 9879 9348
+ 7091 8011
= 184 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 1748
all 9886
all 9887
s 9508
* 9889 5
s 9890
= 1586 9891
imp 9892 89
all 9893
imp 9894 89
* 1 9891
+ 9896 282
= 17 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9895 9902
imp 9903 89
imp 9904 89
imp 9888 9905
imp 9906 89
imp 9907 89
imp 262 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
= 184 8011
imp 9917 89
all 9918
imp 9919 89
imp 9920 1748
all 9921
all 9922
s 7648
* 9924 5
s 9925
= 593 9926
imp 9927 89
all 9928
imp 9929 89
* 1 9926
+ 9931 142
= 17 9932
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 9930 9937
imp 9938 89
imp 9939 89
imp 9923 9940
imp 9941 89
imp 9942 89
imp 262 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 3300
imp 9952 89
imp 9953 89
imp 9916 9954
imp 9955 89
imp 9956 89
imp 9880 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9878 9971
imp 9972 89
imp 9874 9973
imp 9974 89
= 360 9280
imp 9976 89
all 9977
imp 9978 89
+ 9285 127
= 17 9980
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 9979 9985
imp 9986 89
imp 9987 89
imp 9276 9988
imp 9989 89
imp 9990 89
imp 262 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 3414
imp 8436 10000
imp 6047 10001
imp 9975 10002
all 10003
all 10004
all 10005
+ 3097 282
s 10007
+ 10008 1
= 10009 282
imp 10010 89
all 10011
imp 10012 89
imp 10013 1536
= 1530 10007
imp 10015 89
all 10016
imp 10017 89
+ 5760 430
= 3221 10019
+ 7463 3097
= 184 10021
imp 10022 89
all 10023
imp 10024 89
imp 10025 1748
all 10026
all 10027
+ 6998 1728
s 10029
* 10030 5
s 10031
= 1586 10032
imp 10033 89
all 10034
imp 10035 89
* 1 10032
+ 10037 282
= 17 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10036 10043
imp 10044 89
imp 10045 89
imp 10028 10046
imp 10047 89
imp 10048 89
imp 262 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 3303
imp 10058 89
imp 10059 89
imp 10020 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10018 10074
imp 10075 89
imp 10014 10076
imp 10077 89
+ 6159 541
= 184 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 1748
all 10084
all 10085
+ 3089 339
s 10087
* 10088 5
s 10089
= 360 10090
imp 10091 89
all 10092
imp 10093 89
* 1 10090
+ 10095 127
= 17 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10094 10101
imp 10102 89
imp 10103 89
imp 10086 10104
imp 10105 89
imp 10106 89
imp 262 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 3414
imp 3375 10116
imp 6194 10117
imp 10078 10118
all 10119
all 10120
all 10121
all 10122
spec 3423 339 5592
spec 10123 1728 10124
spec 10006 1538 10125
spec 9868 142 10126
spec 9687 282 10127
spec 9495 425 10128
= 7 3097
imp 10130 89
all 10131
imp 10132 89
imp 10133 7389
= 6518 5
imp 10135 89
all 10136
imp 10137 89
= 8477 142
= 1586 2017
imp 10140 89
all 10141
imp 10142 89
+ 2022 282
= 17 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 3351 10152
imp 10153 89
imp 10154 89
imp 262 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 9385
imp 10164 89
imp 10165 89
imp 10139 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10138 10180
imp 10181 89
imp 10134 10182
imp 10183 89
+ 339 1728
= 3097 1
+ 1728 339
+ 1 2709
= 6383 10188
spec 15 1728 5592
spec 10189 339 10190
+ 2709 430
= 1 10192
refl 10187
law 10194
subst 10193 10187 2709 5592 10195
subst 10186 10187 10185 10191 10196
subst 10184 2709 10185 10197 5592
mp 9326 10129 10198
mp 8671 10199 5592
mp 9168 10200 5592
imp 1099 1748
all 10202
all 10203
* 359 5
s 10205
= 5708 10206
imp 10207 89
all 10208
imp 10209 89
* 1 10206
+ 10211 1538
= 17 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 10210 10217
imp 10218 89
imp 10219 89
imp 10204 10220
imp 10221 89
imp 10222 89
imp 262 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
subst 10231 2709 10185 10197 5592
mp 9254 10201 10232
refl 9216
law 10234
subst 9217 9216 425 10233 10235
subst 9215 425 9216 10236 5592
mp 8802 9193 10237
mp 7160 10238 5592
mp 8756 10239 5592
subst 7279 42 7270 8716 10240
refl 127
law 10242
subst 3578 127 7270 10241 10243
mp 7274 7278 10244
mp 7242 7273 10245
+ 2801 541
+ 10247 1
= 10248 7203
imp 10249 89
all 10250
imp 10251 89
= 143 10247
imp 10253 89
all 10254
imp 10255 89
+ 7243 1538
= 1530 10257
imp 10258 89
all 10259
imp 10260 89
+ 10257 1
= 10262 5
imp 10263 89
all 10264
imp 10265 89
imp 10266 6866
imp 10261 10267
= 2117 5
imp 10269 89
all 10270
imp 10271 89
imp 123 10272
imp 4867 10273
all 10274
+ 18 430
spec 140 127 5592
spec 10275 10276 10277
spec 10268 7256 10278
imp 6996 5688
imp 7530 5688
= 334 3097
imp 10282 89
all 10283
imp 10284 89
imp 3130 7014
all 10286
all 10287
= 360 3136
imp 10289 89
all 10290
imp 10291 89
+ 3141 127
= 17 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
imp 10300 89
imp 10288 10301
imp 10302 89
imp 10303 89
imp 262 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
= 8 3126
imp 10313 89
all 10314
imp 10315 89
= 8471 5150
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 10316 10321
imp 10322 89
imp 10323 89
imp 10312 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10285 10329
imp 7037 10330
imp 10331 89
imp 10281 10332
imp 10333 89
imp 10334 89
imp 10280 10335
imp 10336 89
imp 7460 1536
imp 2011 7479
all 10339
all 10340
imp 10341 2031
imp 10342 89
imp 10343 89
imp 262 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 3439
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 9201
imp 10358 89
imp 10359 89
imp 3586 10360
imp 10361 89
imp 10362 89
imp 10338 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 7455 10368
imp 7524 535
imp 10370 89
imp 10369 10371
imp 10372 89
imp 10373 89
imp 8695 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 7460 2123
imp 1783 7479
all 10381
all 10382
imp 10383 3663
imp 10384 89
imp 10385 89
imp 262 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 3439
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 9201
imp 10400 89
imp 10401 89
imp 3683 10402
imp 10403 89
imp 10404 89
imp 10380 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 7455 10410
imp 7524 1536
imp 10412 89
imp 10411 10413
imp 10414 89
imp 10415 89
imp 9179 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
= 360 6325
imp 10422 89
all 10423
imp 10424 89
+ 6330 127
= 17 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10425 10431
imp 10432 89
imp 10433 89
imp 6322 10434
imp 10435 89
imp 10436 89
imp 262 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 9215 89
imp 10445 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
s 10192
= 6518 10452
imp 10453 89
all 10454
imp 10455 89
+ 3097 541
s 10457
= 6992 10458
imp 10459 89
all 10460
imp 10461 89
= 360 9799
imp 10463 89
all 10464
imp 10465 89
+ 9804 127
= 17 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 10466 10472
imp 10473 89
imp 10474 89
imp 9796 10475
imp 10476 89
imp 10477 89
imp 262 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 423 4544
imp 8890 3439
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 2882 7697
imp 7690 10493
imp 10494 89
imp 10492 10495
imp 10496 89
imp 10497 89
imp 10487 10498
imp 10499 89
imp 10500 89
imp 8874 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 7639 10506
imp 10507 8916
imp 10508 89
imp 10509 89
imp 10486 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 7644 2700
imp 1732 7664
all 10517
all 10518
imp 10519 5181
imp 10520 89
imp 10521 89
imp 262 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 3439
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 10495
imp 10536 89
imp 10537 89
imp 5149 10538
imp 10539 89
imp 10540 89
imp 10516 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 7639 10546
imp 7713 2123
imp 10548 89
imp 10547 10549
imp 10550 89
imp 10551 89
imp 10445 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 3133 10301
imp 10558 89
imp 10559 89
imp 262 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 7644 2123
imp 1783 7664
all 10570
all 10571
imp 10572 3663
imp 10573 89
imp 10574 89
imp 262 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 3439
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 10495
imp 10589 89
imp 10590 89
imp 3683 10591
imp 10592 89
imp 10593 89
imp 10569 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 7639 10599
imp 7713 1536
imp 10601 89
imp 10600 10602
imp 10603 89
imp 10604 89
imp 10568 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 7086 206
imp 7719 206
= 334 3126
imp 10613 89
all 10614
imp 10615 89
imp 429 7107
all 10617
all 10618
imp 10619 466
imp 10620 89
imp 10621 89
imp 262 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
= 8 3089
imp 10631 89
all 10632
imp 10633 89
= 8568 5761
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10634 10639
imp 10640 89
imp 10641 89
imp 10630 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10616 10647
imp 7133 10648
imp 10649 89
imp 10612 10650
imp 10651 89
imp 10652 89
imp 10611 10653
imp 10654 89
+ 7243 5
= 1530 10656
imp 10657 89
all 10658
imp 10659 89
imp 10655 10660
imp 10610 10661
imp 10557 10662
imp 10515 10663
imp 10462 10664
+ 3126 1538
s 10666
= 7082 10667
imp 10668 89
all 10669
imp 10670 89
= 360 8411
imp 10672 89
all 10673
imp 10674 89
+ 8416 127
= 17 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10675 10681
imp 10682 89
imp 10683 89
imp 8408 10684
imp 10685 89
imp 10686 89
imp 262 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 7824 5620
imp 423 5620
imp 3263 7844
all 10698
all 10699
imp 10700 8684
imp 10701 89
imp 10702 89
imp 262 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 3439
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 2882 7877
imp 7870 10717
imp 10718 89
imp 10716 10719
imp 10720 89
imp 10721 89
imp 10697 10722
imp 10723 89
imp 10724 89
imp 10696 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 7819 10730
imp 7893 4544
imp 10732 89
imp 10731 10733
imp 10734 89
imp 10735 89
imp 10695 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 7824 4544
imp 5097 7844
all 10743
all 10744
imp 10745 5116
imp 10746 89
imp 10747 89
imp 262 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 3439
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 10719
imp 10762 89
imp 10763 89
imp 10487 10764
imp 10765 89
imp 10766 89
imp 10742 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 7819 10772
imp 7893 2700
imp 10774 89
imp 10773 10775
imp 10776 89
imp 10777 89
imp 10486 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
= 360 3100
imp 10784 89
all 10785
imp 10786 89
+ 3105 127
= 17 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10787 10793
imp 10794 89
imp 10795 89
imp 3096 10796
imp 10797 89
imp 10798 89
imp 262 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 7858 3439
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 10719
imp 10813 89
imp 10814 89
imp 3586 10815
imp 10816 89
imp 10817 89
imp 7825 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 7819 10823
imp 10824 7895
imp 10825 89
imp 10826 89
imp 10807 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 7460 206
imp 7899 206
= 334 3089
imp 10835 89
all 10836
imp 10837 89
imp 429 7479
all 10839
all 10840
imp 10841 466
imp 10842 89
imp 10843 89
imp 262 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
= 8 5760
imp 10853 89
all 10854
imp 10855 89
+ 6323 1
= 10857 6389
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10856 10862
imp 10863 89
imp 10864 89
imp 10852 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10838 10870
imp 7502 10871
imp 10872 89
imp 10834 10873
imp 10874 89
imp 10875 89
imp 10833 10876
imp 10877 89
+ 282 17
+ 10879 5
= 2117 10880
imp 10881 89
all 10882
imp 10883 89
imp 10878 10884
imp 10832 10885
imp 10783 10886
imp 10741 10887
imp 10671 10888
all 10889
+ 3089 1728
s 10891
= 7456 10892
imp 10893 89
all 10894
imp 10895 89
= 360 8376
imp 10897 89
all 10898
imp 10899 89
+ 8381 127
= 17 10901
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 10900 10906
imp 10907 89
imp 10908 89
imp 8373 10909
imp 10910 89
imp 10911 89
imp 262 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 8006 5688
imp 423 5688
imp 3130 8027
all 10923
all 10924
imp 10925 10301
imp 10926 89
imp 10927 89
imp 262 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 3439
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 2882 8060
imp 8053 10942
imp 10943 89
imp 10941 10944
imp 10945 89
imp 10946 89
imp 10922 10947
imp 10948 89
imp 10949 89
imp 10921 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 8001 10955
imp 8076 5620
imp 10957 89
imp 10956 10958
imp 10959 89
imp 10960 89
imp 10920 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 8006 2123
imp 1783 8027
all 10968
all 10969
imp 10970 3663
imp 10971 89
imp 10972 89
imp 262 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 3439
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 10944
imp 10987 89
imp 10988 89
imp 3683 10989
imp 10990 89
imp 10991 89
imp 10967 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 8001 10997
imp 8076 1536
imp 10999 89
imp 10998 11000
imp 11001 89
imp 11002 89
imp 10695 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 6019 7406
imp 11009 89
imp 11010 89
imp 262 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 8041 3439
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 10944
imp 11025 89
imp 11026 89
imp 3586 11027
imp 11028 89
imp 11029 89
imp 8007 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 8001 11035
imp 11036 8078
imp 11037 89
imp 11038 89
imp 11019 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 7644 206
imp 8082 206
= 334 5760
imp 11047 89
all 11048
imp 11049 89
imp 429 7664
all 11051
all 11052
imp 11053 466
imp 11054 89
imp 11055 89
imp 262 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
= 8 6159
imp 11065 89
all 11066
imp 11067 89
+ 9797 1
= 11069 6524
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11068 11074
imp 11075 89
imp 11076 89
imp 11064 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11050 11082
imp 7690 11083
imp 11084 89
imp 11046 11085
imp 11086 89
imp 11087 89
imp 11045 11088
imp 11089 89
= 2702 5357
imp 11091 89
all 11092
imp 11093 89
imp 11090 11094
imp 11044 11095
imp 11008 11096
imp 10966 11097
imp 10896 11098
all 11099
all 11100
+ 5760 2709
s 11102
= 7640 11103
imp 11104 89
all 11105
imp 11106 89
= 360 8488
imp 11108 89
all 11109
imp 11110 89
+ 8493 127
= 17 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 11111 11117
imp 11118 89
imp 11119 89
imp 8485 11120
imp 11121 89
imp 11122 89
imp 262 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 8187 2700
imp 1732 8205
all 11133
all 11134
imp 11135 5181
imp 11136 89
imp 11137 89
imp 262 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 3439
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 2882 8234
imp 8228 11152
imp 11153 89
imp 11151 11154
imp 11155 89
imp 11156 89
imp 5149 11157
imp 11158 89
imp 11159 89
imp 11132 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 8182 11165
imp 8250 2123
imp 11167 89
imp 11166 11168
imp 11169 89
imp 11170 89
imp 11131 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 8187 2123
imp 1783 8205
all 11178
all 11179
imp 11180 3663
imp 11181 89
imp 11182 89
imp 262 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11191 3439
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 11154
imp 11197 89
imp 11198 89
imp 3683 11199
imp 11200 89
imp 11201 89
imp 11177 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 8182 11207
imp 8250 1536
imp 11209 89
imp 11208 11210
imp 11211 89
imp 11212 89
imp 10920 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 8219 3439
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 11154
imp 11224 89
imp 11225 89
imp 3586 11226
imp 11227 89
imp 11228 89
imp 8188 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 8182 11234
imp 11235 8252
imp 11236 89
imp 11237 89
imp 9179 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 7824 206
= 5760 0
imp 11245 206
= 334 6159
imp 11247 89
all 11248
imp 11249 89
imp 429 7844
all 11251
all 11252
imp 11253 466
imp 11254 89
imp 11255 89
imp 262 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
= 8 6315
imp 11265 89
all 11266
imp 11267 89
+ 8409 1
= 11269 6999
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11268 11274
imp 11275 89
imp 11276 89
imp 11264 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11250 11282
imp 7870 11283
imp 11284 89
imp 11246 11285
imp 11286 89
imp 11287 89
imp 11244 11288
imp 11289 89
imp 11290 5361
imp 11243 11291
imp 11218 11292
imp 11176 11293
imp 11107 11294
all 11295
all 11296
all 11297
+ 6159 282
s 11299
= 7820 11300
imp 11301 89
all 11302
imp 11303 89
= 360 8584
imp 11305 89
all 11306
imp 11307 89
+ 8589 127
= 17 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 11308 11314
imp 11315 89
imp 11316 89
imp 8581 11317
imp 11318 89
imp 11319 89
imp 262 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
= 59 7463
imp 11329 89
all 11330
imp 11331 89
= 1 7091
imp 1630 11333
imp 11332 11334
all 11335
imp 11336 89
imp 8228 11337
imp 11338 89
+ 7463 1
= 11340 51
imp 11341 89
all 11342
imp 11343 89
imp 11344 2700
v n26
* 5 11346
s 11347
+ 11348 1
= 11349 288
imp 11350 89
all 11351
imp 11352 89
+ 293 11347
= 142 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11353 11359
imp 11360 89
imp 281 11361
imp 1732 11362
all 11363
all 11364
imp 11365 5181
imp 11366 89
imp 11367 89
imp 262 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 3439
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
= 247 7463
imp 11382 89
all 11383
imp 11384 89
* 7463 1
= 11386 5
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 2882 11391
imp 11385 11392
imp 11393 89
imp 11381 11394
imp 11395 89
imp 11396 89
imp 5149 11397
imp 11398 89
imp 11399 89
imp 11345 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11339 11405
imp 11339 89
imp 11407 2123
imp 11408 89
imp 11406 11409
imp 11410 89
imp 11411 89
imp 11328 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11344 2123
imp 1783 11362
all 11419
all 11420
imp 11421 3663
imp 11422 89
imp 11423 89
imp 262 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 3439
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 11394
imp 11438 89
imp 11439 89
imp 3683 11440
imp 11441 89
imp 11442 89
imp 11418 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11339 11448
imp 11407 1536
imp 11450 89
imp 11449 11451
imp 11452 89
imp 11453 89
imp 11131 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11344 1536
imp 2011 11362
all 11461
all 11462
imp 11463 2031
imp 11464 89
imp 11465 89
imp 262 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 3439
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 11394
imp 11480 89
imp 11481 89
imp 3586 11482
imp 11483 89
imp 11484 89
imp 11460 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11339 11490
imp 11407 535
imp 11492 89
imp 11491 11493
imp 11494 89
imp 11495 89
imp 3674 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 8006 206
= 6159 0
imp 11503 206
= 334 6315
imp 11505 89
all 11506
imp 11507 89
imp 429 8027
all 11509
all 11510
imp 11511 466
imp 11512 89
imp 11513 89
imp 262 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
= 8 6998
imp 11523 89
all 11524
imp 11525 89
+ 8374 1
= 11527 7092
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11526 11532
imp 11533 89
imp 11534 89
imp 11522 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11508 11540
imp 8053 11541
imp 11542 89
imp 11504 11543
imp 11544 89
imp 11545 89
imp 11502 11546
imp 11547 89
imp 11548 5361
imp 11501 11549
imp 11459 11550
imp 11417 11551
imp 11304 11552
all 11553
all 11554
all 11555
all 11556
= 8002 3210
imp 11558 89
all 11559
imp 11560 89
= 360 9926
imp 11562 89
all 11563
imp 11564 89
+ 9931 127
= 17 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 11565 11571
imp 11572 89
imp 11573 89
imp 9923 11574
imp 11575 89
imp 11576 89
imp 262 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
= 59 7648
imp 11586 89
all 11587
imp 11588 89
= 1 7463
imp 1630 11590
imp 11589 11591
all 11592
imp 11593 89
imp 11385 11594
imp 11595 89
+ 7648 1
= 11597 51
imp 11598 89
all 11599
imp 11600 89
imp 11601 2700
v n27
* 5 11603
s 11604
+ 11605 1
= 11606 288
imp 11607 89
all 11608
imp 11609 89
+ 293 11604
= 142 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11610 11616
imp 11617 89
imp 281 11618
imp 1732 11619
all 11620
all 11621
imp 11622 5181
imp 11623 89
imp 11624 89
imp 262 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 3439
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
= 247 7648
imp 11639 89
all 11640
imp 11641 89
* 7648 1
= 11643 5
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 2882 11648
imp 11642 11649
imp 11650 89
imp 11638 11651
imp 11652 89
imp 11653 89
imp 5149 11654
imp 11655 89
imp 11656 89
imp 11602 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11596 11662
imp 11596 89
imp 11664 2123
imp 11665 89
imp 11663 11666
imp 11667 89
imp 11668 89
imp 11585 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11601 2123
imp 1783 11619
all 11676
all 11677
imp 11678 3663
imp 11679 89
imp 11680 89
imp 262 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 3439
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 11651
imp 11695 89
imp 11696 89
imp 3683 11697
imp 11698 89
imp 11699 89
imp 11675 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11596 11705
imp 11664 1536
imp 11707 89
imp 11706 11708
imp 11709 89
imp 11710 89
imp 5244 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11601 1536
imp 2011 11619
all 11718
all 11719
imp 11720 2031
imp 11721 89
imp 11722 89
imp 262 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 3439
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 11651
imp 11737 89
imp 11738 89
imp 3586 11739
imp 11740 89
imp 11741 89
imp 11717 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11596 11747
imp 11664 535
imp 11749 89
imp 11748 11750
imp 11751 89
imp 11752 89
imp 3674 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 8187 206
= 6315 0
imp 11760 206
= 334 6998
imp 11762 89
all 11763
imp 11764 89
imp 429 8205
all 11766
all 11767
imp 11768 466
imp 11769 89
imp 11770 89
imp 262 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
= 8 7091
imp 11780 89
all 11781
imp 11782 89
+ 8486 1
= 11784 7464
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11783 11789
imp 11790 89
imp 11791 89
imp 11779 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 11765 11797
imp 8228 11798
imp 11799 89
imp 11761 11800
imp 11801 89
imp 11802 89
imp 11759 11803
imp 11804 89
imp 11805 5361
imp 11758 11806
imp 11716 11807
imp 11674 11808
imp 11561 11809
all 11810
all 11811
all 11812
all 11813
all 11814
= 59 7828
imp 11816 89
all 11817
imp 11818 89
= 1 7648
imp 1630 11820
imp 11819 11821
all 11822
imp 11823 89
imp 11642 11824
imp 11825 89
+ 7828 1
= 11827 51
imp 11828 89
all 11829
imp 11830 89
imp 11831 2700
v n28
* 5 11833
s 11834
+ 11835 1
= 11836 288
imp 11837 89
all 11838
imp 11839 89
+ 293 11834
= 142 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
imp 281 11848
imp 1732 11849
all 11850
all 11851
imp 11852 5181
imp 11853 89
imp 11854 89
imp 262 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 3439
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
= 247 7828
imp 11869 89
all 11870
imp 11871 89
* 7828 1
= 11873 5
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 2882 11878
imp 11872 11879
imp 11880 89
imp 11868 11881
imp 11882 89
imp 11883 89
imp 5149 11884
imp 11885 89
imp 11886 89
imp 11832 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11826 11892
imp 11826 89
imp 11894 2123
imp 11895 89
imp 11893 11896
imp 11897 89
imp 11898 89
imp 5127 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11831 2123
imp 1783 11849
all 11906
all 11907
imp 11908 3663
imp 11909 89
imp 11910 89
imp 262 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 3439
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 11881
imp 11925 89
imp 11926 89
imp 3683 11927
imp 11928 89
imp 11929 89
imp 11905 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11826 11935
imp 11894 1536
imp 11937 89
imp 11936 11938
imp 11939 89
imp 11940 89
imp 5244 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11831 1536
imp 2011 11849
all 11948
all 11949
imp 11950 2031
imp 11951 89
imp 11952 89
imp 262 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 3439
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 11881
imp 11967 89
imp 11968 89
imp 3586 11969
imp 11970 89
imp 11971 89
imp 11947 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11826 11977
imp 11894 535
imp 11979 89
imp 11978 11980
imp 11981 89
imp 11982 89
imp 3674 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11344 206
imp 429 11362
all 11990
all 11991
imp 11992 466
imp 11993 89
imp 11994 89
imp 262 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
= 4842 7649
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 4841 12008
imp 12009 89
imp 12010 89
imp 12003 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 4537 12016
imp 11385 12017
imp 12018 89
imp 4577 12019
imp 12020 89
imp 12021 89
imp 11989 12022
imp 12023 89
imp 12024 5361
imp 11988 12025
imp 11946 12026
imp 11904 12027
imp 5093 12028
all 12029
all 12030
all 12031
all 12032
all 12033
all 12034
spec 5374 3097 5592
mp 7081 12036 5592
spec 12035 2709 12037
spec 11815 1728 12038
spec 11557 339 12039
spec 11298 127 12040
spec 11101 17 12041
spec 10890 5 12042
spec 10665 430 12043
= 8 10458
imp 12045 89
all 12046
imp 12047 89
spec 117 10187 5592
subst 12048 10187 2709 5592 12049
mp 10456 12044 12050
imp 5620 2123
imp 8774 7779
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 7785 7140
imp 7133 12058
imp 12059 89
imp 12057 12060
imp 12061 89
imp 12062 89
imp 12052 12063
imp 12064 89
imp 12065 89
imp 8757 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 7081 12071
imp 12072 8800
imp 12073 89
imp 12074 89
imp 9454 12075
imp 12076 89
spec 10449 425 5592
mp 9454 5592 5592
mp 12074 12079 5592
intro 12080
mp 12077 12078 12081
intro 12082
mp 10451 12051 12083
imp 8756 89
imp 9168 12085
imp 12086 89
spec 10419 282 5592
mp 9168 5592 5592
mp 8756 12089 5592
intro 12090
mp 12087 12088 12091
intro 12092
mp 10421 12084 12093
imp 7386 89
imp 8671 12095
imp 12096 89
spec 10377 142 5592
mp 8671 5592 5592
mp 7386 12099 5592
intro 12100
mp 12097 12098 12101
intro 12102
mp 10379 12094 12103
mp 10337 12104 5592
mp 10256 10279 12105
= 10276 7256
= 10247 1
imp 12108 10266
spec 125 10276 5592
spec 12109 7256 12110
+ 17 430
+ 5 12112
= 1 7203
= 7203 1
+ 430 7290
+ 541 7292
= 12117 1
+ 430 17
+ 5 12119
+ 17 3087
= 12121 25
+ 1 541
= 5614 12123
spec 15 430 5592
spec 12124 17 12125
refl 12120
law 12127
subst 12122 12119 12112 12126 12128
+ 541 25
+ 17 5614
= 12130 12131
+ 1538 8
+ 5 5143
= 12133 12134
all 12135
spec 34 430 5592
spec 12136 5 12137
spec 12132 17 12138
subst 12118 12120 12113 12129 12139
= 7203 5614
refl 7256
law 12142
subst 12141 18 7290 7320 12143
subst 12115 12116 12113 12140 12144
subst 12114 7256 12113 12145 12143
+ 7290 430
+ 7292 1
+ 17 128
= 12148 12149
spec 7335 17 7336
spec 12150 430 12151
= 10247 12123
refl 10276
law 12154
subst 12153 18 7290 7320 12155
subst 12108 12147 12113 12152 12156
subst 12108 12113 7256 12146 12157
mp 12107 12111 12158
mp 10252 12106 12159
mp 7238 10246 12160
mp 7207 7234 12161
mp 7200 5592 12162
intro 12163
gen 12164
mp 7162 7196 12165
intro 12166
dne 12167
mp 7070 5592 12168
intro 12169
gen 12170
mp 7065 7066 12171
intro 12172
dne 12173
mp 6980 5592 12174
intro 12175
gen 12176
mp 6975 6976 12177
intro 12178
dne 12179
mp 6934 5592 12180
intro 12181
gen 12182
mp 6925 6930 12183
intro 12184
dne 12185
mp 6884 5592 12186
intro 12187
gen 12188
mp 6879 6880 12189
intro 12190
dne 12191
mp 4976 5592 12192
intro 12193
gen 12194
mp 6876 6877 12195
intro 12196
dne 12197
mp 147 5592 12198
intro 12199
gen 12200
mp 6876 6877 12201
intro 12202
dne 12203
mp 132 5592 12204
intro 12205
gen 12206
mp 5383 5592 12207
intro 12208
dne 12209
mp 123 5592 12210
intro 12211
mp 6719 6874 12212
intro 12213
dne 12214
mp 123 5592 12215
intro 12216
mp 2983 6718 12217
intro 12218
dne 12219
intro 12220
intro 12221
intro 12222
gen 12223
gen 12224
gen 12225
gen 12226
gen 12227
gen 12228
mp 5524 6659 12229
intro 12230
imp 5754 2700
imp 1732 5776
all 12233
all 12234
imp 12235 5181
imp 12236 89
imp 12237 89
imp 262 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 3439
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 2882 6264
imp 5759 12252
imp 12253 89
imp 12251 12254
imp 12255 89
imp 12256 89
imp 5149 12257
imp 12258 89
imp 12259 89
imp 12232 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 6253 12265
imp 6280 2123
imp 12267 89
imp 12266 12268
imp 12269 89
imp 12270 89
imp 5127 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 5754 2123
imp 1783 5776
all 12278
all 12279
imp 12280 3663
imp 12281 89
imp 12282 89
imp 262 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 3439
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 12254
imp 12297 89
imp 12298 89
imp 3683 12299
imp 12300 89
imp 12301 89
imp 12277 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 6253 12307
imp 6280 1536
imp 12309 89
imp 12308 12310
imp 12311 89
imp 12312 89
imp 5244 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 5754 1536
imp 2011 5776
all 12320
all 12321
imp 12322 2031
imp 12323 89
imp 12324 89
imp 262 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 3439
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12338 12254
imp 12339 89
imp 12340 89
imp 3586 12341
imp 12342 89
imp 12343 89
imp 12319 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 6253 12349
imp 6280 535
imp 12351 89
imp 12350 12352
imp 12353 89
imp 12354 89
imp 3674 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
= 4842 1539
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 4841 12365
imp 12366 89
imp 12367 89
imp 5743 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 4537 12373
imp 5131 12374
imp 12375 89
imp 4577 12376
imp 12377 89
imp 12378 89
imp 6129 12379
imp 12380 89
imp 12381 5361
imp 12360 12382
imp 12318 12383
imp 12276 12384
imp 5093 12385
all 12386
all 12387
all 12388
all 12389
all 12390
all 12391
imp 322 12392
all 12393
all 12394
= 7 6
imp 12396 89
all 12397
imp 12398 89
= 7 183
imp 12400 89
all 12401
imp 12402 89
imp 12403 12392
imp 6387 2700
imp 1732 6404
all 12406
all 12407
imp 12408 5181
imp 12409 89
imp 12410 89
imp 262 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 3439
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 2882 6433
imp 6427 12425
imp 12426 89
imp 12424 12427
imp 12428 89
imp 12429 89
imp 5149 12430
imp 12431 89
imp 12432 89
imp 12405 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 6382 12438
imp 6449 2123
imp 12440 89
imp 12439 12441
imp 12442 89
imp 12443 89
imp 5127 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 6387 2123
imp 1783 6404
all 12451
all 12452
imp 12453 3663
imp 12454 89
imp 12455 89
imp 262 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12464 3439
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12469 12427
imp 12470 89
imp 12471 89
imp 3683 12472
imp 12473 89
imp 12474 89
imp 12450 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 6382 12480
imp 6449 1536
imp 12482 89
imp 12481 12483
imp 12484 89
imp 12485 89
imp 5244 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 6387 1536
imp 2011 6404
all 12493
all 12494
imp 12495 2031
imp 12496 89
imp 12497 89
imp 262 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 3439
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 12427
imp 12512 89
imp 12513 89
imp 3586 12514
imp 12515 89
imp 12516 89
imp 12492 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 6382 12522
imp 6449 535
imp 12524 89
imp 12523 12525
imp 12526 89
imp 12527 89
imp 3674 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
= 4842 2125
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 4841 12538
imp 12539 89
imp 12540 89
imp 5825 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 4537 12546
imp 5201 12547
imp 12548 89
imp 4577 12549
imp 12550 89
imp 12551 89
imp 6285 12552
imp 12553 89
imp 12554 5361
imp 12533 12555
imp 12491 12556
imp 12449 12557
imp 5093 12558
all 12559
all 12560
all 12561
all 12562
all 12563
all 12564
imp 322 12565
all 12566
spec 12567 208 5592
spec 12404 1 12568
spec 107 208 5592
mp 12399 12569 12570
gen 12571
intro 12572
all 12404
imp 12394 12574
all 12575
= 7 0
imp 12577 89
all 12578
imp 12579 89
imp 12580 5372
all 12581
ind 12394
spec 196 1 5592
imp 112 201
imp 266 12585
= 360 5
imp 12587 89
all 12588
imp 12589 89
imp 123 12590
imp 1724 12591
all 12592
spec 140 208 5592
spec 12593 0 12594
spec 12586 1 12595
mp 12580 12596 5592
mp 112 12597 6715
mp 195 12584 12598
intro 12599
dne 12600
intro 12601
gen 12602
mp 12582 12583 12603
= 7 1728
imp 12605 89
all 12606
imp 12607 89
* 1538 5
+ 12609 1
= 12610 430
imp 12611 89
imp 12608 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 6460 12617
imp 12618 89
imp 6456 12619
imp 12620 89
imp 12621 89
all 12622
= 2252 541
imp 12624 89
imp 1030 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 417 12630
imp 12631 89
imp 424 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
spec 2470 425 5592
spec 12637 430 12638
+ 7243 17
= 1530 12640
imp 12641 89
all 12642
imp 12643 89
imp 6553 3439
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 2882 6568
imp 6562 12650
imp 12651 89
imp 12649 12652
imp 12653 89
imp 12654 89
imp 3426 12655
imp 12656 89
imp 12657 89
imp 6523 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 6517 12663
imp 12664 6586
imp 12665 89
imp 12666 89
imp 3046 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
spec 3474 1 5592
spec 3473 541 12675
+ 4538 127
= 2117 12677
imp 12678 89
all 12679
imp 12680 89
= 5656 1728
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
= 5750 541
imp 12687 89
all 12688
imp 12689 89
imp 7389 206
+ 9124 1
= 12692 541
imp 12693 89
imp 10133 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 9123 12699
imp 12700 89
imp 12691 12701
imp 12702 89
imp 12703 89
all 12704
= 2252 1538
imp 12706 89
imp 1030 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 417 12712
imp 12713 89
imp 424 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
spec 2470 339 5592
spec 12719 1538 12720
+ 3209 142
= 2702 12722
imp 12723 89
all 12724
imp 12725 89
imp 7530 206
= 7 3126
imp 12728 89
all 12729
imp 12730 89
* 3097 5
+ 12732 1
= 12733 541
imp 12734 89
imp 12731 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 10285 12740
imp 12741 89
imp 12727 12742
imp 12743 89
imp 12744 89
all 12745
spec 12719 1728 12720
+ 2815 282
= 4762 12748
imp 12749 89
all 12750
imp 12751 89
imp 7493 3439
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 9201
imp 12758 89
imp 12759 89
imp 3426 12760
imp 12761 89
imp 12762 89
imp 7461 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 7455 12768
imp 12769 7526
imp 12770 89
imp 12771 89
imp 1828 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 3577 3465
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
spec 3474 5 5592
spec 12787 2709 12788
+ 3384 425
= 5614 12790
imp 12791 89
all 12792
imp 12793 89
imp 7734 3439
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 10495
imp 12800 89
imp 12801 89
imp 3426 12802
imp 12803 89
imp 12804 89
imp 7718 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 7639 12810
imp 12811 7759
imp 12812 89
imp 12813 89
imp 1828 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
spec 12787 3097 12788
+ 2807 339
= 5143 12823
imp 12824 89
all 12825
imp 12826 89
= 4842 6389
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 4841 12832
imp 12833 89
imp 12834 89
imp 10852 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 4537 12840
imp 7502 12841
imp 12842 89
imp 4577 12843
imp 12844 89
imp 12845 89
imp 10833 12846
imp 12847 89
imp 12848 89
all 12849
= 360 6524
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 481 12855
imp 12856 89
imp 12857 89
imp 11064 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 417 12863
imp 7690 12864
imp 12865 89
imp 424 12866
imp 12867 89
imp 12868 89
imp 11045 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
spec 1365 3126 5592
spec 12874 282 12875
+ 3376 430
= 5750 12877
imp 12878 89
all 12879
imp 12880 89
+ 425 339
+ 12882 1
= 12883 12877
imp 12884 89
all 12885
imp 12886 89
= 5750 12882
imp 12888 89
all 12889
imp 12890 89
+ 339 430
= 6383 12892
imp 12893 89
all 12894
imp 12895 89
+ 12892 1
= 12897 5
imp 12898 89
all 12899
imp 12900 89
= 6383 5
imp 12902 89
all 12903
imp 12904 89
imp 12901 12905
imp 12896 12906
= 6518 17
imp 12908 89
all 12909
imp 12910 89
imp 123 10138
imp 12911 12912
all 12913
+ 282 425
spec 140 1538 5592
spec 12914 12915 12916
spec 12907 12823 12917
= 1538 12915
= 1728 1
imp 12920 12905
spec 125 1538 5592
spec 12921 12915 12922
imp 5127 10736
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 7824 7530
imp 423 7530
imp 6319 7844
all 12931
all 12932
imp 12933 10434
imp 12934 89
imp 12935 89
imp 262 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12944 3439
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 10719
imp 12950 89
imp 12951 89
imp 12930 12952
imp 12953 89
imp 12954 89
imp 12929 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 7819 12960
imp 7893 7389
imp 12962 89
imp 12961 12963
imp 12964 89
imp 12965 89
imp 10486 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 8006 7719
imp 423 7719
imp 9793 8027
all 12974
all 12975
imp 12976 10475
imp 12977 89
imp 12978 89
imp 262 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 3439
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 10944
imp 12993 89
imp 12994 89
imp 12973 12995
imp 12996 89
imp 12997 89
imp 12972 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 8001 13003
imp 8076 7530
imp 13005 89
imp 13004 13006
imp 13007 89
imp 13008 89
imp 10695 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 8097 3439
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 10944
imp 13020 89
imp 13021 89
imp 3426 13022
imp 13023 89
imp 13024 89
imp 8081 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 8001 13030
imp 13031 8122
imp 13032 89
imp 13033 89
imp 8695 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
+ 1 339
= 1728 13040
imp 13039 13041
imp 13014 13042
imp 10920 11238
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 8269 3439
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 11154
imp 13054 89
imp 13055 89
imp 3426 13056
imp 13057 89
imp 13058 89
imp 8255 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 8182 13064
imp 13065 8291
imp 13066 89
imp 13067 89
imp 10568 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
+ 1 430
= 5 13074
imp 13073 13075
imp 13048 13076
all 13077
imp 8082 4544
= 7 6159
imp 13080 89
all 13081
imp 13082 89
* 5760 339
+ 13084 1
= 13085 3126
imp 13086 89
imp 13083 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 11050 13092
imp 13093 89
imp 13079 13094
imp 13095 89
= 7 6315
imp 13097 89
all 13098
imp 13099 89
* 6159 5
+ 13101 1
= 13102 3089
imp 13103 89
imp 13100 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 11250 13109
imp 13110 89
imp 11246 13111
imp 13112 89
imp 11131 11496
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 11344 535
imp 1474 11362
all 13120
all 13121
imp 13122 1570
imp 13123 89
imp 13124 89
imp 262 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 3439
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 11394
imp 13139 89
imp 13140 89
imp 3426 13141
imp 13142 89
imp 13143 89
imp 13119 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 11339 13149
imp 11407 423
imp 13151 89
imp 13150 13152
imp 13153 89
imp 13154 89
imp 1828 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 4451
imp 13118 13161
all 13162
all 13163
imp 13113 13164
imp 7819 13165
= 7 6998
imp 13167 89
all 13168
imp 13169 89
* 6315 5
+ 13171 1
= 13172 17
imp 13173 89
imp 13170 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 11508 13179
imp 13180 89
imp 11504 13181
imp 13182 89
imp 3577 11753
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 11601 535
imp 1474 11619
all 13190
all 13191
imp 13192 1570
imp 13193 89
imp 13194 89
imp 262 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 3439
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 11651
imp 13209 89
imp 13210 89
imp 3426 13211
imp 13212 89
imp 13213 89
imp 13189 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 11596 13219
imp 11664 423
imp 13221 89
imp 13220 13222
imp 13223 89
imp 13224 89
imp 1828 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 4451
imp 13188 13231
all 13232
all 13233
imp 13183 13234
imp 8001 13235
all 13236
spec 4489 3089 5592
spec 13237 3097 13238
spec 13166 425 13239
mp 7639 13240 5592
mp 13096 13241 5592
spec 13078 1538 13242
spec 13043 282 13243
mp 12971 13244 5592
mp 12928 13245 5592
mp 12919 12923 13246
mp 12891 12918 13247
+ 5357 4539
+ 13249 1
= 13250 12877
imp 13251 89
all 13252
imp 13253 89
= 12883 13249
imp 13255 89
all 13256
imp 13257 89
+ 12640 3210
= 12897 13259
imp 13260 89
all 13261
imp 13262 89
+ 13259 1
= 13264 5
imp 13265 89
all 13266
imp 13267 89
imp 13268 12901
imp 13263 13269
+ 430 541
+ 13271 1
= 13272 17
imp 13273 89
all 13274
imp 13275 89
= 13272 5
imp 13277 89
all 13278
imp 13279 89
imp 123 13280
imp 13276 13281
all 13282
s 7243
+ 19 13284
spec 140 12915 5592
spec 13283 13285 13286
spec 13270 12823 13287
= 2702 4539
imp 13289 89
all 13290
imp 13291 89
= 2117 5357
imp 13293 89
all 13294
imp 13295 89
= 2702 12640
imp 13297 89
all 13298
imp 13299 89
= 4762 5
imp 13301 89
all 13302
imp 13303 89
+ 12640 5
= 12897 13305
imp 13306 89
all 13307
imp 13308 89
imp 13304 13309
imp 13300 13310
= 4762 12677
imp 13312 89
all 13313
imp 13314 89
+ 12119 1
+ 12677 5
= 13316 13317
imp 13318 89
all 13319
imp 13320 89
imp 123 13321
imp 13315 13322
all 13323
= 5614 127
imp 13325 89
all 13326
imp 13327 89
+ 7295 1
= 13329 150
imp 13330 89
all 13331
imp 13332 89
imp 123 13333
imp 13328 13334
all 13335
all 13336
spec 159 282 5592
spec 13337 19 13338
spec 13324 425 13339
spec 13311 13284 13340
imp 3577 10827
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 7824 2123
imp 1783 7844
all 13348
all 13349
imp 13350 3663
imp 13351 89
imp 13352 89
imp 262 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 3439
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 10719
imp 13367 89
imp 13368 89
imp 3683 13369
imp 13370 89
imp 13371 89
imp 13347 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 7819 13377
imp 7893 1536
imp 13379 89
imp 13378 13380
imp 13381 89
imp 13382 89
imp 3674 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
= 4762 3210
imp 13389 89
all 13390
imp 13391 89
imp 8695 10961
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 8006 2700
imp 1732 8027
all 13399
all 13400
imp 13401 5181
imp 13402 89
imp 13403 89
imp 262 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 3439
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 10944
imp 13418 89
imp 13419 89
imp 5149 13420
imp 13421 89
imp 13422 89
imp 13398 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 8001 13428
imp 8076 2123
imp 13430 89
imp 13429 13431
imp 13432 89
imp 13433 89
imp 5244 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 3674 11003
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
= 5656 6524
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 5655 13449
imp 13450 89
imp 13451 89
imp 11064 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 5613 13457
imp 7690 13458
imp 13459 89
imp 6130 13460
imp 13461 89
imp 13462 89
imp 11045 13463
imp 13464 89
= 2702 10656
imp 13466 89
all 13467
imp 13468 89
imp 13465 13469
imp 13444 13470
imp 13439 13471
imp 13397 13472
imp 13392 13473
= 5614 2816
imp 13475 89
all 13476
imp 13477 89
imp 8187 6455
imp 423 6455
imp 3093 8205
all 13481
all 13482
imp 13483 10796
imp 13484 89
imp 13485 89
imp 262 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 3439
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 11154
imp 13500 89
imp 13501 89
imp 13480 13502
imp 13503 89
imp 13504 89
imp 13479 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 8182 13510
imp 8250 5688
imp 13512 89
imp 13511 13513
imp 13514 89
imp 13515 89
imp 10568 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 8187 4544
imp 5097 8205
all 13523
all 13524
imp 13525 5116
imp 13526 89
imp 13527 89
imp 262 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 3439
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 11154
imp 13542 89
imp 13543 89
imp 10487 13544
imp 13545 89
imp 13546 89
imp 13522 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 8182 13552
imp 8250 2700
imp 13554 89
imp 13553 13555
imp 13556 89
imp 13557 89
imp 5127 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 5244 11238
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
= 5708 6999
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 5707 13573
imp 13574 89
imp 13575 89
imp 11264 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 5686 13581
imp 7870 13582
imp 13583 89
imp 6286 13584
imp 13585 89
imp 13586 89
imp 11244 13587
imp 13588 89
= 4762 10880
imp 13590 89
all 13591
imp 13592 89
imp 13589 13593
imp 13568 13594
imp 13563 13595
imp 13521 13596
imp 13478 13597
all 13598
= 5143 3385
imp 13600 89
all 13601
imp 13602 89
imp 11344 7387
imp 423 7387
imp 6016 11362
all 13606
all 13607
imp 13608 7406
imp 13609 89
imp 13610 89
imp 262 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 3439
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 11394
imp 13625 89
imp 13626 89
imp 13605 13627
imp 13628 89
imp 13629 89
imp 13604 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 11339 13635
imp 11407 6455
imp 13637 89
imp 13636 13638
imp 13639 89
imp 13640 89
imp 10807 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 8695 11454
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 5127 11496
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
= 6479 7092
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 6478 13661
imp 13662 89
imp 13663 89
imp 11522 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 6460 13669
imp 8053 13670
imp 13671 89
imp 6456 13672
imp 13673 89
imp 13674 89
imp 11502 13675
imp 13676 89
= 5614 5357
imp 13678 89
all 13679
imp 13680 89
imp 13677 13681
imp 13656 13682
imp 13651 13683
imp 13646 13684
imp 13603 13685
all 13686
all 13687
s 2807
= 5750 13689
imp 13690 89
all 13691
imp 13692 89
imp 11019 11669
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 10568 11711
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 8695 11753
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 7387 206
= 8 2709
imp 13710 89
all 13711
imp 13712 89
+ 3134 1
= 13714 7464
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 13713 13719
imp 13720 89
imp 13721 89
imp 11779 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 8349 13727
imp 8228 13728
imp 13729 89
imp 13709 13730
imp 13731 89
imp 13732 89
imp 11759 13733
imp 13734 89
imp 13735 5361
imp 13708 13736
imp 13703 13737
imp 13698 13738
imp 13693 13739
all 13740
all 13741
all 13742
+ 1538 282
s 13744
= 6383 13745
imp 13746 89
all 13747
imp 13748 89
imp 9179 11899
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 10807 11941
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
= 8 3097
imp 13760 89
all 13761
imp 13762 89
= 8355 7649
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13763 13768
imp 13769 89
imp 13770 89
imp 12003 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 9123 13776
imp 11385 13777
imp 13778 89
imp 12691 13779
imp 13780 89
imp 13781 89
imp 11989 13782
imp 13783 89
imp 13784 5361
imp 11988 13785
imp 13759 13786
imp 13754 13787
imp 13749 13788
all 13789
all 13790
all 13791
all 13792
= 6518 3210
imp 13794 89
all 13795
imp 13796 89
= 59 8011
imp 13798 89
all 13799
imp 13800 89
= 1 7828
imp 1630 13802
imp 13801 13803
all 13804
imp 13805 89
imp 11872 13806
imp 13807 89
+ 8011 1
= 13809 51
imp 13810 89
all 13811
imp 13812 89
imp 13813 2700
v n29
* 5 13815
s 13816
+ 13817 1
= 13818 288
imp 13819 89
all 13820
imp 13821 89
+ 293 13816
= 142 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13822 13828
imp 13829 89
imp 281 13830
imp 1732 13831
all 13832
all 13833
imp 13834 5181
imp 13835 89
imp 13836 89
imp 262 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 3439
imp 13846 89
imp 13847 89
all 13848
imp 13849 89
= 247 8011
imp 13851 89
all 13852
imp 13853 89
* 8011 1
= 13855 5
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 2882 13860
imp 13854 13861
imp 13862 89
imp 13850 13863
imp 13864 89
imp 13865 89
imp 5149 13866
imp 13867 89
imp 13868 89
imp 13814 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13808 13874
imp 13808 89
imp 13876 2123
imp 13877 89
imp 13875 13878
imp 13879 89
imp 13880 89
imp 10445 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13813 2123
imp 1783 13831
all 13888
all 13889
imp 13890 3663
imp 13891 89
imp 13892 89
imp 262 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 3439
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 13863
imp 13907 89
imp 13908 89
imp 3683 13909
imp 13910 89
imp 13911 89
imp 13887 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 13808 13917
imp 13876 1536
imp 13919 89
imp 13918 13920
imp 13921 89
imp 13922 89
imp 5244 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13813 1536
imp 2011 13831
all 13930
all 13931
imp 13932 2031
imp 13933 89
imp 13934 89
imp 262 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 3439
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 13863
imp 13949 89
imp 13950 89
imp 3586 13951
imp 13952 89
imp 13953 89
imp 13929 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13808 13959
imp 13876 535
imp 13961 89
imp 13960 13962
imp 13963 89
imp 13964 89
imp 3674 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 11601 206
imp 429 11619
all 13972
all 13973
imp 13974 466
imp 13975 89
imp 13976 89
imp 262 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
= 8471 7829
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 10316 13990
imp 13991 89
imp 13992 89
imp 13985 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 10285 13998
imp 11642 13999
imp 14000 89
imp 12727 14001
imp 14002 89
imp 14003 89
imp 13971 14004
imp 14005 89
imp 14006 5361
imp 13970 14007
imp 13928 14008
imp 13886 14009
imp 13797 14010
all 14011
all 14012
all 14013
all 14014
all 14015
= 3077 3126
imp 14017 89
all 14018
imp 14019 89
= 7 3089
imp 14021 89
all 14022
imp 14023 89
= 59 8189
imp 14025 89
all 14026
imp 14027 89
= 1 8011
imp 1630 14029
imp 14028 14030
all 14031
imp 14032 89
imp 13854 14033
imp 14034 89
+ 8189 1
= 14036 51
imp 14037 89
all 14038
imp 14039 89
imp 14040 2700
v n30
* 5 14042
s 14043
+ 14044 1
= 14045 288
imp 14046 89
all 14047
imp 14048 89
+ 293 14043
= 142 14050
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 14049 14055
imp 14056 89
imp 281 14057
imp 1732 14058
all 14059
all 14060
imp 14061 5181
imp 14062 89
imp 14063 89
imp 262 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 14072 3439
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
= 247 8189
imp 14078 89
all 14079
imp 14080 89
* 8189 1
= 14082 5
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 2882 14087
imp 14081 14088
imp 14089 89
imp 14077 14090
imp 14091 89
imp 14092 89
imp 5149 14093
imp 14094 89
imp 14095 89
imp 14041 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14035 14101
imp 14035 89
imp 14103 2123
imp 14104 89
imp 14102 14105
imp 14106 89
imp 14107 89
imp 5127 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14040 2123
imp 1783 14058
all 14115
all 14116
imp 14117 3663
imp 14118 89
imp 14119 89
imp 262 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 3439
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 14090
imp 14134 89
imp 14135 89
imp 3683 14136
imp 14137 89
imp 14138 89
imp 14114 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14035 14144
imp 14103 1536
imp 14146 89
imp 14145 14147
imp 14148 89
imp 14149 89
imp 5244 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14040 1536
imp 2011 14058
all 14157
all 14158
imp 14159 2031
imp 14160 89
imp 14161 89
imp 262 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 14170 3439
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 14175 14090
imp 14176 89
imp 14177 89
imp 3586 14178
imp 14179 89
imp 14180 89
imp 14156 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14035 14186
imp 14103 535
imp 14188 89
imp 14187 14189
imp 14190 89
imp 14191 89
imp 3674 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 11831 206
imp 429 11849
all 14199
all 14200
imp 14201 466
imp 14202 89
imp 14203 89
imp 262 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
= 4842 8012
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 4841 14217
imp 14218 89
imp 14219 89
imp 14212 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 4537 14225
imp 11872 14226
imp 14227 89
imp 4577 14228
imp 14229 89
imp 14230 89
imp 14198 14231
imp 14232 89
imp 14233 5361
imp 14197 14234
imp 14155 14235
imp 14113 14236
imp 5093 14237
all 14238
all 14239
all 14240
all 14241
all 14242
all 14243
imp 14024 14244
spec 14245 425 5592
all 13087
imp 14247 89
= 3077 13084
imp 14249 89
all 14250
imp 14251 89
* 6159 430
= 4842 14253
imp 14254 89
all 14255
imp 14256 89
+ 14253 1
= 14258 5
imp 14259 89
all 14260
imp 14261 89
= 4842 5
imp 14263 89
all 14264
imp 14265 89
imp 14262 14266
imp 14257 14267
= 5656 17
imp 14269 89
all 14270
imp 14271 89
= 5656 5
imp 14273 89
all 14274
imp 14275 89
imp 123 14276
imp 14272 14277
all 14278
* 3089 425
spec 140 778 5592
spec 14279 14280 14281
spec 14268 3097 14282
* 51 339
s 14284
+ 14285 1
= 14286 13084
imp 14287 89
all 14288
imp 14289 89
= 3077 14285
imp 14291 89
all 14292
imp 14293 89
* 51 430
s 14295
= 4842 14296
imp 14297 89
all 14298
imp 14299 89
+ 14296 1
= 14301 5
imp 14302 89
all 14303
imp 14304 89
imp 14305 14266
imp 14300 14306
* 51 425
s 14308
spec 14279 14309 14281
spec 14307 14280 14310
= 778 14309
= 2015 1
imp 14313 14266
spec 125 778 5592
spec 14314 14309 14315
+ 51 425
= 1 14285
= 14285 1
+ 425 51
= 2702 13040
spec 15 425 5592
spec 14321 51 14322
+ 339 51
= 1 14324
= 14324 1
+ 425 0
s 14327
+ 339 0
s 14329
= 14330 208
add0 425
law 14332
refl 14328
law 14334
subst 14331 14327 425 14333 14335
addS 425 0
law 14337
subst 14326 14328 778 14336 14338
refl 14320
law 14340
subst 14325 14320 778 14339 14341
= 14285 208
spec 56 425 5592
refl 14309
law 14345
subst 14343 14308 425 14344 14346
subst 14319 778 14320 14342 14347
subst 14319 14320 14317 14323 14348
subst 14318 14309 14317 14349 14346
subst 14313 14320 14317 14323 14342
subst 14313 14317 14309 14350 14351
mp 14312 14316 14352
mp 14294 14311 14353
= 13085 13084
imp 14355 89
all 14356
imp 14357 89
= 14301 14253
imp 14359 89
all 14360
imp 14361 89
imp 14262 14305
imp 14362 14363
* 51 541
s 14365
+ 14366 1
= 14367 17
imp 14368 89
all 14369
imp 14370 89
= 14367 5
imp 14372 89
all 14373
imp 14374 89
imp 123 14375
imp 14371 14376
all 14377
spec 140 14309 5592
spec 14378 14280 14379
spec 14364 14280 14380
= 2702 339
imp 14382 89
all 14383
imp 14384 89
= 14301 13101
imp 14386 89
all 14387
imp 14388 89
imp 13304 14389
imp 5613 14390
imp 7690 14391
* 51 17
s 14393
+ 14394 1
= 14395 13171
imp 14396 89
all 14397
imp 14398 89
imp 123 14399
imp 417 14400
imp 7870 14401
all 14402
= 14395 163
imp 14404 89
all 14405
imp 14406 89
imp 123 14407
imp 417 14408
imp 413 14409
all 14410
all 14411
spec 882 51 5592
spec 14412 3089 14413
spec 14403 425 14414
spec 14392 425 14415
mp 7502 5592 5592
intro 14417
intro 14418
mp 7638 5592 14419
intro 14420
dne 14421
mp 7502 14416 14422
= 0 425
imp 14424 89
= 2 339
imp 14426 89
all 14427
imp 14428 89
imp 8351 338
imp 112 14430
spec 225 0 5592
spec 14431 425 14432
spec 112 425 5592
mp 14429 14433 14434
refl 0
law 14436
subst 206 0 425 5592 14437
mp 4544 5592 14438
intro 14439
mp 14425 14435 14440
mp 4537 14423 14441
spec 107 425 5592
mp 14385 14442 14443
mp 14290 14381 14444
= 14280 14280
= 13084 1
imp 14447 14262
spec 125 14280 5592
spec 14448 14280 14449
refl 14280
law 14451
mp 14446 14450 14452
mp 14358 14445 14453
mp 14290 14354 14454
mp 14252 14283 14455
all 13104
imp 14457 89
imp 13113 14458
= 2252 5760
imp 14460 89
imp 1030 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 417 14466
imp 14467 89
imp 424 14468
imp 14469 89
all 14461
imp 14471 89
imp 14470 14472
all 14473
spec 4495 3097 5592
spec 14474 3089 14475
spec 14459 425 14476
mp 13096 14477 5592
mp 14248 14456 14478
mp 14020 5592 14479
intro 14480
refl 425
law 14482
subst 2693 425 0 5592 14483
= 7456 3126
imp 14485 89
all 14486
imp 14487 89
= 7640 5
imp 14489 89
all 14490
imp 14491 89
imp 14492 338
imp 11250 14493
imp 123 338
imp 417 14495
all 14496
spec 140 51 5592
spec 14497 3089 14498
spec 14494 3097 14499
= 334 246
imp 14501 89
all 14502
imp 14503 89
imp 1283 338
imp 14504 14505
spec 14497 246 14498
spec 14506 3089 14507
= 2 51
imp 14509 89
all 14510
imp 14511 89
imp 112 513
spec 190 0 5592
spec 14513 51 14514
spec 112 51 5592
mp 14512 14515 14516
mp 14504 14508 14517
mp 7502 14518 14422
mp 11050 14500 14519
mp 14488 14520 5592
subst 14024 0 425 14484 14521
mp 14020 5592 14522
intro 14523
mp 6109 14481 14524
intro 14525
dne 14526
mp 14020 14246 14527
spec 14016 142 14528
spec 13793 127 14529
spec 13743 282 14530
spec 13688 17 14531
spec 13599 5 14532
spec 13474 1 14533
imp 8082 1536
* 5760 142
+ 14536 1
= 14537 2709
imp 14538 89
imp 13083 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 11050 14544
imp 14545 89
imp 14535 14546
imp 14547 89
imp 8082 2123
+ 8042 1
= 14550 3097
imp 14551 89
imp 13083 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 11050 14557
imp 14558 89
imp 14549 14559
imp 14560 89
+ 3097 2709
s 14562
= 6992 14563
imp 14564 89
all 14565
imp 14566 89
s 3223
= 7082 14568
imp 14569 89
all 14570
imp 14571 89
imp 11245 2700
* 6159 425
+ 14574 1
= 14575 3126
imp 14576 89
imp 13100 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 11250 14582
imp 14583 89
imp 14573 14584
imp 14585 89
imp 11245 2123
* 6159 282
+ 14588 1
= 14589 3097
imp 14590 89
imp 13100 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 11250 14596
imp 14597 89
imp 14587 14598
imp 14599 89
= 8 3210
imp 14601 89
all 14602
imp 14603 89
imp 13113 14604
imp 14600 14605
imp 14586 14606
imp 14572 14607
imp 11250 14608
+ 3089 3126
s 14610
= 7456 14611
imp 14612 89
all 14613
imp 14614 89
imp 11503 4544
* 6315 339
+ 14617 1
= 14618 3089
imp 14619 89
imp 13170 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 11508 14625
imp 14626 89
imp 14616 14627
imp 14628 89
imp 11503 423
* 6315 17
+ 14631 1
= 14632 3126
imp 14633 89
imp 13170 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 11508 14639
imp 14640 89
imp 14630 14641
imp 14642 89
= 13172 5760
imp 14644 89
imp 13170 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 11508 14650
imp 14651 89
imp 11504 14652
imp 14653 89
+ 339 17
s 14655
= 8 14656
imp 14657 89
all 14658
imp 14659 89
imp 14654 14660
imp 14643 14661
imp 14629 14662
imp 14615 14663
imp 11508 14664
all 14665
+ 5760 3089
s 14667
= 7640 14668
imp 14669 89
all 14670
imp 14671 89
imp 11760 535
= 7 7091
imp 14674 89
all 14675
imp 14676 89
* 6998 127
+ 14678 1
= 14679 5760
imp 14680 89
imp 14677 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 11765 14686
imp 14687 89
imp 14673 14688
imp 14689 89
imp 11760 423
* 6998 17
+ 14692 1
= 14693 3089
imp 14694 89
imp 14677 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 11765 14700
imp 14701 89
imp 14691 14702
imp 14703 89
* 6998 5
+ 14705 1
= 14706 6159
imp 14707 89
imp 14677 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 11765 14713
imp 14714 89
imp 11761 14715
imp 14716 89
imp 14717 4595
imp 14704 14718
imp 14690 14719
imp 14672 14720
imp 11765 14721
all 14722
all 14723
= 334 7091
imp 14725 89
all 14726
imp 14727 89
+ 6159 142
s 14729
= 7820 14730
imp 14731 89
all 14732
imp 14733 89
= 6998 0
imp 14735 535
= 7 7463
imp 14737 89
all 14738
imp 14739 89
* 7091 127
+ 14741 1
= 14742 6159
imp 14743 89
imp 14740 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14728 14749
imp 14750 89
imp 14736 14751
imp 14752 89
imp 14735 423
* 7091 17
+ 14755 1
= 14756 142
imp 14757 89
imp 14740 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14728 14763
imp 14764 89
imp 14754 14765
imp 14766 89
imp 14735 206
* 7091 5
+ 14769 1
= 14770 6315
imp 14771 89
imp 14740 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14728 14777
imp 14778 89
imp 14768 14779
imp 14780 89
imp 14781 4595
imp 14767 14782
imp 14753 14783
imp 14734 14784
imp 14728 14785
all 14786
all 14787
all 14788
= 334 7463
imp 14790 89
all 14791
imp 14792 89
= 8002 4539
imp 14794 89
all 14795
imp 14796 89
= 7091 0
imp 14798 535
= 7 7648
imp 14800 89
all 14801
imp 14802 89
* 7463 127
+ 14804 1
= 14805 282
imp 14806 89
imp 14803 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14793 14812
imp 14813 89
imp 14799 14814
imp 14815 89
imp 14798 423
* 7463 17
+ 14818 1
= 14819 142
imp 14820 89
imp 14803 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14793 14826
imp 14827 89
imp 14817 14828
imp 14829 89
imp 14798 206
* 7463 5
+ 14832 1
= 14833 6998
imp 14834 89
imp 14803 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14793 14840
imp 14841 89
imp 14831 14842
imp 14843 89
imp 14844 4595
imp 14830 14845
imp 14816 14846
imp 14797 14847
imp 14793 14848
all 14849
all 14850
all 14851
all 14852
= 334 7648
imp 14854 89
all 14855
imp 14856 89
= 7463 0
imp 14858 535
= 7 7828
imp 14860 89
all 14861
imp 14862 89
* 7648 127
+ 14864 1
= 14865 282
imp 14866 89
imp 14863 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 14857 14872
imp 14873 89
imp 14859 14874
imp 14875 89
imp 14858 423
* 7648 17
+ 14878 1
= 14879 142
imp 14880 89
imp 14863 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14857 14886
imp 14887 89
imp 14877 14888
imp 14889 89
imp 14858 206
* 7648 5
+ 14892 1
= 14893 425
imp 14894 89
imp 14863 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14857 14900
imp 14901 89
imp 14891 14902
imp 14903 89
imp 14904 4595
imp 14890 14905
imp 14876 14906
imp 4543 14907
imp 14857 14908
all 14909
all 14910
all 14911
all 14912
all 14913
spec 4606 3089 5592
spec 14914 3097 14915
spec 14853 2709 14916
spec 14789 1728 14917
spec 14724 142 14918
spec 14666 127 14919
spec 14609 425 14920
mp 11050 14921 14519
mp 14567 14922 5592
mp 14561 14923 5592
mp 14548 14924 5592
mp 13096 14925 5592
mp 13292 14534 14926
mp 12928 14927 5592
mp 13388 14928 5592
mp 13346 14929 5592
mp 12848 14930 5592
mp 13296 13341 14931
mp 13292 14932 14926
mp 13258 13288 14933
= 13285 12823
= 13249 1
imp 14936 13268
spec 125 13285 5592
spec 14937 12823 14938
+ 12123 430
= 13249 14940
+ 17 142
imp 7824 7389
imp 423 7389
imp 6163 7844
all 14945
all 14946
imp 14947 7547
imp 14948 89
imp 14949 89
imp 262 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 14958 3439
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 10719
imp 14964 89
imp 14965 89
imp 14944 14966
imp 14967 89
imp 14968 89
imp 14943 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 7819 14974
imp 7893 7387
imp 14976 89
imp 14975 14977
imp 14978 89
imp 14979 89
imp 10445 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 8006 7530
imp 6319 8027
all 14987
all 14988
imp 14989 10434
imp 14990 89
imp 14991 89
imp 262 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 15000 3439
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 15005 10944
imp 15006 89
imp 15007 89
imp 12930 15008
imp 15009 89
imp 15010 89
imp 14986 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 8001 15016
imp 8076 7389
imp 15018 89
imp 15017 15019
imp 15020 89
imp 15021 89
imp 10486 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 5244 13034
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
+ 1 282
= 1538 15033
imp 15032 15034
imp 15027 15035
imp 10695 11238
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 5127 13068
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
+ 1 425
= 5 15047
imp 15046 15048
imp 15041 15049
all 15050
= 13102 3126
imp 15052 89
imp 13100 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 11250 15058
imp 15059 89
imp 11246 15060
imp 15061 89
imp 10920 11496
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15067 13161
all 15068
all 15069
imp 15062 15070
imp 7819 15071
spec 13237 2709 13238
spec 15072 142 15073
mp 7639 15074 5592
mp 14561 15075 5592
spec 15051 541 15076
spec 15036 17 15077
mp 14985 15078 5592
mp 13388 15079 5592
refl 541
law 15081
subst 6247 541 14942 15080 15082
+ 127 282
+ 15084 1
+ 15085 430
= 13249 15086
imp 7824 7387
imp 6016 7844
all 15089
all 15090
imp 15091 7406
imp 15092 89
imp 15093 89
imp 262 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 3439
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15107 10719
imp 15108 89
imp 15109 89
imp 13605 15110
imp 15111 89
imp 15112 89
imp 15088 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 7819 15118
imp 7893 6455
imp 15120 89
imp 15119 15121
imp 15122 89
imp 15123 89
imp 9179 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 8006 7389
imp 6163 8027
all 15131
all 15132
imp 15133 7547
imp 15134 89
imp 15135 89
imp 262 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 15144 3439
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 10944
imp 15150 89
imp 15151 89
imp 14944 15152
imp 15153 89
imp 15154 89
imp 15130 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 8001 15160
imp 8076 7387
imp 15162 89
imp 15161 15163
imp 15164 89
imp 15165 89
imp 10445 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 3674 13034
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
+ 1 142
= 541 15177
imp 15176 15178
imp 15171 15179
imp 10486 11238
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 5244 13068
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
= 5 15033
imp 15190 15191
imp 15185 15192
all 15193
= 13102 3097
imp 15195 89
imp 13100 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 11250 15201
imp 15202 89
imp 11246 15203
imp 15204 89
imp 10695 11496
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 13161
all 15211
all 15212
imp 15205 15213
imp 7819 15214
spec 13237 1728 13238
spec 15215 127 15216
mp 7639 15217 5592
mp 14548 15218 5592
spec 15194 430 15219
spec 15180 5 15220
mp 15129 15221 5592
mp 13346 15222 5592
refl 430
law 15224
subst 5136 430 7280 15223 15225
+ 15084 14942
+ 15227 1
= 13249 15228
imp 7460 5620
imp 7719 5620
imp 3263 7479
all 15232
all 15233
imp 15234 8684
imp 15235 89
imp 15236 89
imp 262 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
= 8568 6389
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 10634 15250
imp 15251 89
imp 15252 89
imp 15245 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 10616 15258
imp 7502 15259
imp 15260 89
imp 15231 15261
imp 15262 89
imp 15263 89
imp 15230 15264
imp 15265 89
= 7640 3089
imp 15267 89
all 15268
imp 15269 89
imp 11245 5620
= 14258 3089
imp 15272 89
imp 13100 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 11250 15278
imp 15279 89
imp 15271 15280
imp 15281 89
imp 7644 5688
imp 7899 5688
imp 3130 7664
all 15285
all 15286
imp 15287 10301
imp 15288 89
imp 15289 89
imp 262 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
= 10857 6524
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 10856 15303
imp 15304 89
imp 15305 89
imp 15298 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 10838 15311
imp 7690 15312
imp 15313 89
imp 15284 15314
imp 15315 89
imp 15316 89
imp 15283 15317
imp 15318 89
= 430 4233
imp 13465 15320
imp 15319 15321
imp 15282 15322
imp 15270 15323
imp 7690 15324
= 7820 5760
imp 15326 89
all 15327
imp 15328 89
imp 11503 5688
* 6315 541
+ 15331 1
= 15332 5760
imp 15333 89
imp 13170 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
imp 11508 15339
imp 15340 89
imp 15330 15341
imp 15342 89
imp 8082 423
= 11069 6999
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 11068 15349
imp 15350 89
imp 15351 89
imp 7957 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 11050 15357
imp 7870 15358
imp 15359 89
imp 15344 15360
imp 15361 89
imp 15362 89
imp 7942 15363
imp 15364 89
imp 13589 4234
imp 15365 15366
imp 15343 15367
imp 15329 15368
imp 7870 15369
all 15370
= 8002 6159
imp 15372 89
all 15373
imp 15374 89
= 14679 6159
imp 15376 89
imp 14677 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 11765 15382
imp 15383 89
imp 14673 15384
imp 15385 89
imp 11245 423
= 11269 7092
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 11268 15392
imp 15393 89
imp 15394 89
imp 8139 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 11250 15400
imp 8053 15401
imp 15402 89
imp 15387 15403
imp 15404 89
imp 15405 89
imp 8125 15406
imp 15407 89
= 593 7092
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 592 15413
imp 15414 89
imp 15415 89
imp 11522 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 529 15421
imp 8053 15422
imp 15423 89
imp 4459 15424
imp 15425 89
imp 15426 89
imp 11502 15427
imp 15428 89
imp 15429 4234
imp 15408 15430
imp 15386 15431
imp 15375 15432
imp 8053 15433
all 15434
all 15435
= 8183 142
imp 15437 89
all 15438
imp 15439 89
= 14742 142
imp 15441 89
imp 14740 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 14728 15447
imp 15448 89
imp 14736 15449
imp 15450 89
= 1586 7464
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
imp 1585 15456
imp 15457 89
imp 15458 89
imp 8308 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 975 15464
imp 8228 15465
imp 15466 89
imp 1646 15467
imp 15468 89
imp 15469 89
imp 8294 15470
imp 15471 89
= 593 7464
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 592 15477
imp 15478 89
imp 15479 89
imp 11779 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 529 15485
imp 8228 15486
imp 15487 89
imp 4459 15488
imp 15489 89
imp 15490 89
imp 11759 15491
imp 15492 89
imp 15493 4234
imp 15472 15494
imp 15451 15495
imp 15440 15496
imp 8228 15497
all 15498
all 15499
all 15500
spec 5032 3089 5592
spec 15501 3097 15502
spec 15436 425 15503
spec 15371 339 15504
spec 15325 1 15505
mp 7502 15506 14422
mp 14488 15507 5592
mp 13096 15508 5592
mp 15266 15509 5592
mp 12848 15510 5592
refl 339
law 15512
subst 5945 339 4233 15511 15513
+ 127 142
+ 17 15515
+ 5 15516
+ 1 15517
+ 51 15518
+ 14942 7280
+ 15520 4233
+ 5 51
+ 15227 15522
= 1 15523
= 15523 1
+ 15517 334
+ 142 282
+ 127 15527
+ 17 15528
+ 51 5
+ 15529 15530
= 15531 1
+ 1 15516
+ 51 15533
+ 5 15534
+ 5 15528
+ 51 15536
+ 17 15537
= 15538 1
+ 5 15533
+ 51 15540
+ 17 15536
+ 51 15542
= 15543 334
+ 5 128
= 7333 15545
all 15546
spec 34 5 5592
spec 15547 1 15548
spec 32 15516 15549
refl 15541
law 15551
subst 15544 15540 15518 15550 15552
+ 17 334
+ 51 25
= 15554 15555
spec 15547 51 15548
spec 15556 15533 15557
subst 15539 15541 15519 15553 15558
+ 15516 334
+ 5 15560
+ 15528 15530
+ 17 15562
= 15563 25
= 15562 1
+ 1 15515
+ 51 15566
+ 17 15567
+ 5 15527
+ 51 15569
+ 127 15570
= 15571 1
+ 17 15566
+ 51 15573
+ 127 15569
+ 51 15575
= 15576 334
+ 142 8
+ 5 143
= 15578 15579
all 15580
spec 34 17 5592
spec 15581 1 15582
spec 15546 15515 15583
refl 15574
law 15585
subst 15577 15573 15533 15584 15586
+ 127 334
+ 51 128
= 15588 15589
spec 15581 51 15582
spec 15590 15566 15591
subst 15572 15574 15534 15587 15592
+ 15515 334
+ 17 15594
+ 15527 15530
+ 127 15596
= 15597 128
= 15596 1
+ 51 15177
+ 127 15600
+ 5 282
+ 51 15602
+ 142 15603
= 15604 1
+ 127 15177
+ 51 15606
+ 142 15602
+ 51 15608
= 15609 334
+ 282 8
+ 5 1530
= 15611 15612
all 15613
spec 34 127 5592
spec 15614 1 15615
spec 15580 142 15616
refl 15607
law 15618
subst 15610 15606 15566 15617 15619
+ 142 334
+ 51 143
= 15621 15622
spec 15614 51 15615
spec 15623 15177 15624
subst 15605 15607 15567 15620 15625
+ 127 15621
+ 282 15530
+ 142 15628
= 15629 143
= 15628 1
+ 51 1067
= 15632 334
= 1530 15033
spec 15 142 5592
spec 15634 1 15635
refl 15622
law 15637
subst 15633 143 15177 15636 15638
+ 282 334
+ 51 1530
= 15640 15641
+ 425 8
+ 5 2117
= 15643 15644
all 15645
spec 34 142 5592
spec 15646 51 15647
spec 15642 1 15648
subst 15631 15622 15600 15639 15649
refl 15627
law 15651
subst 15630 15621 15600 15650 15652
+ 15527 1
+ 142 1530
= 15654 15655
+ 1067 1
= 15657 15611
all 15658
spec 23 127 5592
spec 15659 142 15660
spec 15656 334 15661
subst 15599 15627 15601 15653 15662
subst 15599 15601 15567 15626 15663
refl 15595
law 15665
subst 15598 15594 15567 15664 15666
+ 15528 1
+ 127 15654
= 15668 15669
+ 142 5
+ 15671 1
= 15672 15578
all 15673
spec 23 17 5592
spec 15674 15515 15675
spec 15670 334 15676
subst 15565 15595 15568 15667 15677
subst 15565 15568 15534 15593 15678
refl 15561
law 15680
subst 15564 15560 15534 15679 15681
+ 15529 1
+ 17 15668
= 15683 15684
spec 7335 15516 7336
spec 15685 334 15686
subst 15532 15561 15535 15682 15687
subst 15532 15535 15519 15559 15688
+ 15517 4233
+ 15529 15522
= 15691 15683
spec 15 1 5592
spec 14 51 15693
refl 15690
law 15695
subst 15692 4233 334 15694 15696
+ 1 15522
= 15523 15698
= 15227 1
+ 5 15515
+ 17 15701
+ 127 25
= 15703 12149
spec 15581 5 15582
spec 15704 15515 15705
+ 142 7280
+ 17 15707
+ 282 14942
+ 127 15709
= 15710 128
= 15709 1
+ 5 7243
+ 17 4538
= 15714 25
spec 15634 127 15635
refl 15713
law 15717
subst 15715 7243 15515 15716 15718
+ 282 25
+ 17 1530
= 15720 15721
spec 15646 5 15647
spec 15722 127 15723
subst 15712 15713 15701 15719 15724
refl 15708
law 15726
subst 15711 15707 15701 15725 15727
+ 127 1530
= 15085 15729
spec 15674 142 15675
spec 15730 7280 15731
subst 15700 15708 15702 15728 15732
subst 15700 15702 15517 15706 15733
refl 15521
law 15735
subst 15699 15520 15517 15734 15736
subst 15525 15690 15526 15697 15737
subst 15525 15526 15519 15689 15738
subst 15524 15521 15519 15739 15736
+ 1 7290
+ 51 15515
+ 15741 15742
+ 5 7292
+ 51 15527
+ 15744 15745
= 15746 1
+ 51 15517
+ 1 15748
+ 5 334
+ 51 8
= 15750 15751
spec 34 1 5592
spec 33 51 15753
spec 15752 15517 15754
+ 7290 15742
+ 1 15756
+ 7292 15745
+ 5 15758
= 15759 8
= 15758 1
+ 51 15516
+ 5 15762
spec 15556 15516 15557
+ 17 15742
+ 5 15765
+ 127 15745
+ 17 15767
= 15768 25
spec 15590 15515 15591
refl 15766
law 15771
subst 15769 15765 15762 15770 15772
spec 12150 15742 12151
subst 15761 15766 15763 15773 15774
subst 15761 15763 15748 15764 15775
refl 15757
law 15777
subst 15760 15756 15748 15776 15778
+ 15744 1
+ 5 12148
= 15780 15781
spec 23 1 5592
spec 22 7290 15783
spec 15782 15742 15784
subst 15747 15757 15749 15779 15785
subst 15747 15749 15519 15755 15786
+ 15741 13284
+ 15744 4539
= 15789 15780
= 4539 1
+ 15515 51
+ 15527 51
= 15793 1
+ 51 142
+ 127 15795
spec 15623 142 15624
+ 142 51
+ 127 15798
+ 282 51
+ 142 15800
= 15801 143
spec 15634 51 15635
refl 15799
law 15804
subst 15802 15798 15795 15803 15805
spec 15656 51 15661
subst 15794 15799 15796 15806 15807
subst 15794 15796 15742 15797 15808
s 15515
= 1 15793
+ 15515 0
s 15812
+ 15527 0
s 15814
= 15815 208
add0 15515
law 15817
refl 15813
law 15819
subst 15816 15812 15515 15818 15820
addS 15515 0
law 15822
subst 15794 15813 15810 15821 15823
refl 15792
law 15825
subst 15811 15792 15810 15824 15826
= 4539 208
refl 13284
law 15829
subst 15828 7243 15515 15716 15830
subst 15791 15810 15792 15827 15831
subst 15791 15792 15742 15809 15832
refl 15788
law 15834
subst 15790 13284 15742 15833 15835
+ 1 4539
= 13249 15837
= 5357 1
+ 7290 1
+ 7292 5
= 15841 1
+ 5 42
spec 32 17 15549
+ 17 150
= 15845 25
spec 7318 1 7319
refl 31
law 15848
subst 15846 25 42 15847 15849
spec 12150 1 12151
subst 15842 31 15843 15850 15851
subst 15842 15843 15741 15844 15852
= 5357 13
refl 19
law 15855
subst 15854 18 7290 7320 15856
subst 15839 15840 15741 15853 15857
refl 13285
law 15859
subst 15838 19 15741 15858 15860
subst 14936 15788 15743 15836 15861
subst 14936 15743 15519 15787 15862
subst 14936 15519 15521 15740 15863
subst 15229 4233 339 15514 15864
subst 15087 7280 430 15226 15865
subst 14941 14942 541 15083 15866
mp 14935 14939 15867
mp 13254 14934 15868
mp 12887 13248 15869
mp 12881 5592 15870
intro 15871
gen 15872
mp 12850 12876 15873
intro 15874
dne 15875
mp 12827 5592 15876
intro 15877
gen 15878
mp 12821 12822 15879
intro 15880
dne 15881
mp 12794 5592 15882
intro 15883
gen 15884
mp 12779 12789 15885
intro 15886
dne 15887
mp 12752 5592 15888
intro 15889
gen 15890
mp 12746 12747 15891
intro 15892
dne 15893
mp 12726 5592 15894
intro 15895
gen 15896
mp 12705 12721 15897
intro 15898
dne 15899
intro 15900
= 5708 5
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15906 5707
spec 520 430 5592
spec 15907 1538 15908
mp 12686 15909 5592
mp 12690 15901 15910
mp 12681 5592 15911
intro 15912
= 8 12722
imp 15914 89
all 15915
imp 15916 89
= 425 1
= 42 0
imp 3019 12667
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 6996 535
imp 1474 7014
all 15926
all 15927
imp 15928 1570
imp 15929 89
imp 15930 89
imp 262 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
all 15937
imp 15938 89
imp 15939 3439
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 2882 7043
imp 7037 15945
imp 15946 89
imp 15944 15947
imp 15948 89
imp 15949 89
imp 3426 15950
imp 15951 89
imp 15952 89
imp 15925 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 6991 15958
imp 7059 423
imp 15960 89
imp 15959 15961
imp 15962 89
imp 15963 89
imp 3019 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 15969 206
spec 5088 1538 5592
spec 15970 1 15971
imp 6996 1536
imp 2011 7014
all 15974
all 15975
imp 15976 2031
imp 15977 89
imp 15978 89
imp 262 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
all 15985
imp 15986 89
imp 15987 3439
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15992 15947
imp 15993 89
imp 15994 89
imp 3586 15995
imp 15996 89
imp 15997 89
imp 15973 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 6991 16003
imp 7059 535
imp 16005 89
imp 16004 16006
imp 16007 89
imp 16008 89
imp 1895 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 7387 327
= 7 2709
imp 16016 89
all 16017
imp 16018 89
* 1728 0
+ 16020 1
= 16021 541
imp 16022 89
imp 16019 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 8349 16028
imp 16029 89
imp 16015 16030
imp 16031 89
imp 7387 423
* 1728 17
+ 16034 1
= 16035 541
imp 16036 89
imp 16019 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 8349 16042
imp 16043 89
imp 16033 16044
imp 16045 89
imp 7389 535
* 2709 127
+ 16048 1
= 16049 1538
imp 16050 89
imp 10133 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 9123 16056
imp 16057 89
imp 16047 16058
imp 16059 89
= 12692 1538
imp 16061 89
imp 10133 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 9123 16067
imp 16068 89
imp 12691 16069
imp 16070 89
imp 16071 2491
imp 16060 16072
imp 7530 423
+ 9860 1
= 16075 1728
imp 16076 89
imp 12731 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 10285 16082
imp 16083 89
imp 16074 16084
imp 16085 89
= 12733 1728
imp 16087 89
imp 12731 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 10285 16093
imp 16094 89
imp 12727 16095
imp 16096 89
imp 16097 119
imp 16086 16098
all 16099
= 2446 2709
imp 16101 89
imp 2445 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
imp 529 16107
imp 16108 89
imp 536 16109
imp 16110 89
= 4460 2709
imp 16112 89
imp 2445 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 529 16118
imp 16119 89
imp 4459 16120
imp 16121 89
imp 16122 119
imp 16111 16123
all 16124
all 16125
spec 4706 430 5592
spec 16126 1538 16127
spec 16100 5 16128
spec 16073 0 16129
mp 16046 16130 5592
* 1538 0
+ 16132 430
= 16133 430
imp 16134 89
imp 12685 16135
imp 16136 89
imp 7389 327
* 2709 0
+ 16139 1
= 16140 1538
imp 16141 89
imp 10133 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 9123 16147
imp 16148 89
imp 16138 16149
imp 16150 89
imp 16025 16151
imp 16064 16086
all 16153
= 2252 1728
imp 16155 89
imp 1030 16156
imp 16157 89
imp 16158 16111
all 16159
all 16160
spec 2461 430 5592
spec 16161 1538 16162
spec 16154 0 16163
spec 16152 430 16164
mp 12685 5592 5592
+ 16020 541
= 16167 1
+ 0 430
spec 3 430 5592
= 16167 12123
mul0 1538
law 16172
refl 16133
law 16174
subst 16171 16132 0 16173 16175
subst 16168 16169 430 16170 16176
mp 16134 16166 16177
intro 16178
mp 16137 16165 16179
mp 16032 16131 16180
subst 16014 5 0 16181 5592
mp 15924 15972 16182
refl 1
law 16184
subst 1631 1 0 16183 16185
= 2 0
subst 1639 5 0 16181 6713
add0 0
law 16189
subst 16187 0 5 16188 16190
subst 15919 0 1 16186 16191
imp 6522 5620
imp 3263 6539
all 16194
all 16195
imp 16196 8684
imp 16197 89
imp 16198 89
imp 262 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 3439
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 16212 12652
imp 16213 89
imp 16214 89
imp 10697 16215
imp 16216 89
imp 16217 89
imp 16193 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 6517 16223
imp 6584 4544
imp 16225 89
imp 16224 16226
imp 16227 89
imp 16228 89
imp 10568 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 10312 3439
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16239 15947
imp 16240 89
imp 16241 89
imp 10922 16242
imp 16243 89
imp 16244 89
imp 10280 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 6991 16250
imp 7059 5620
imp 16252 89
imp 16251 16253
imp 16254 89
imp 16255 89
imp 10807 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 1828 15964
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
= 425 42
imp 16266 16267
imp 16261 16268
imp 8732 3439
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 2882 7140
imp 7133 16275
imp 16276 89
imp 16274 16277
imp 16278 89
imp 16279 89
imp 3586 16280
imp 16281 89
imp 16282 89
imp 8717 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 7081 16288
imp 16289 8754
imp 16290 89
imp 16291 89
imp 11019 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 7362 3439
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 16277
imp 16303 89
imp 16304 89
imp 3426 16305
imp 16306 89
imp 16307 89
imp 7348 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 7081 16313
imp 16314 7384
imp 16315 89
imp 16316 89
imp 3577 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16322 4162
imp 16297 16323
all 16324
imp 9179 10374
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 12777 4451
imp 16330 16331
all 16332
all 16333
imp 16071 16334
imp 6517 16335
= 12733 17
imp 16337 89
imp 12731 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 10285 16343
imp 16344 89
imp 12727 16345
imp 16346 89
imp 7678 3439
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 10495
imp 16353 89
imp 16354 89
imp 3586 16355
imp 16356 89
imp 16357 89
imp 7645 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 7639 16363
imp 16364 7715
imp 16365 89
imp 16366 89
imp 3577 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 12819 4451
imp 16372 16373
all 16374
all 16375
imp 16347 16376
imp 6991 16377
all 16378
spec 4489 1538 5592
spec 16379 430 16380
spec 16336 5 16381
mp 6382 16382 5592
mp 16046 16383 5592
spec 16325 282 16384
spec 16269 1 16385
mp 16234 16386 5592
mp 12672 16387 5592
subst 15918 13 0 16192 16388
subst 2975 282 0 16389 9186
spec 112 12640 5592
subst 15917 0 282 16390 16391
mp 12681 5592 16392
intro 16393
mp 12686 15913 16394
intro 16395
dne 16396
mp 12681 5592 16397
intro 16398
gen 16399
mp 12674 12676 16400
intro 16401
dne 16402
mp 12644 5592 16403
intro 16404
gen 16405
mp 12623 12639 16406
intro 16407
dne 16408
intro 16409
intro 16410
intro 16411
intro 16412
intro 16413
gen 16414
gen 16415
gen 16416
gen 16417
gen 16418
gen 16419
intro 16420
imp 6522 2700
imp 1732 6539
all 16423
all 16424
imp 16425 5181
imp 16426 89
imp 16427 89
imp 262 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 3439
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 12652
imp 16442 89
imp 16443 89
imp 5149 16444
imp 16445 89
imp 16446 89
imp 16422 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 6517 16452
imp 6584 2123
imp 16454 89
imp 16453 16455
imp 16456 89
imp 16457 89
imp 5127 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 6522 2123
imp 1783 6539
all 16465
all 16466
imp 16467 3663
imp 16468 89
imp 16469 89
imp 262 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 3439
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 12652
imp 16484 89
imp 16485 89
imp 3683 16486
imp 16487 89
imp 16488 89
imp 16464 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
imp 6517 16494
imp 6584 1536
imp 16496 89
imp 16495 16497
imp 16498 89
imp 16499 89
imp 5244 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 6522 1536
imp 2011 6539
all 16507
all 16508
imp 16509 2031
imp 16510 89
imp 16511 89
imp 262 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 3439
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 12652
imp 16526 89
imp 16527 89
imp 3586 16528
imp 16529 89
imp 16530 89
imp 16506 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 6517 16536
imp 6584 535
imp 16538 89
imp 16537 16539
imp 16540 89
imp 16541 89
imp 3674 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
= 4842 2710
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
imp 4841 16552
imp 16553 89
imp 16554 89
imp 6474 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 4537 16560
imp 5759 16561
imp 16562 89
imp 4577 16563
imp 16564 89
imp 16565 89
imp 6454 16566
imp 16567 89
imp 16568 5361
imp 16547 16569
imp 16505 16570
imp 16463 16571
imp 5093 16572
all 16573
all 16574
all 16575
all 16576
all 16577
all 16578
imp 2445 16579
spec 16580 1 5592
imp 136 201
imp 1231 16582
spec 12593 5 12594
spec 16583 17 16584
mp 322 16585 5592
= 360 6
imp 16587 89
all 16588
imp 16589 89
imp 16590 136
spec 926 5 5592
spec 16591 17 16592
mp 645 16593 5592
mp 986 16586 16594
mp 1030 16581 16595
intro 16596
gen 16597
mp 12567 16421 16598
intro 16599
gen 16600
intro 16601
gen 16602
mp 12576 12604 16603
mp 12395 12573 16604
intro 16605
gen 16606
mp 5375 12231 16607
intro 16608
imp 5049 535
imp 3437 5052
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 5058 1946
imp 525 16616
imp 16617 89
imp 16615 16618
imp 16619 89
imp 16620 89
imp 16610 16621
imp 16622 89
imp 16623 89
imp 3425 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 2676 16629
imp 16630 3462
imp 16631 89
imp 1999 5052
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
imp 5058 2007
imp 1529 16638
imp 16639 89
imp 16637 16640
imp 16641 89
imp 16642 89
imp 5050 16643
imp 16644 89
imp 16645 89
imp 3495 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 3584 16651
imp 16652 3818
imp 16653 89
imp 16654 206
spec 5080 17 5592
spec 16655 5 16656
= 593 249
imp 16658 89
all 16659
imp 16660 89
+ 254 142
= 17 16662
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16661 16667
imp 16668 89
imp 16669 89
imp 1870 16670
imp 16671 89
imp 16672 89
imp 262 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 3019 119
imp 16681 16682
all 16683
spec 3075 0 5592
spec 16684 1 16685
spec 16683 51 16686
mp 3019 16687 5592
mp 1881 16688 5592
subst 3611 1 51 16689 5592
mp 16632 16657 16690
intro 16691
mp 3464 5592 5592
intro 16693
intro 16694
mp 5082 5592 16695
intro 16696
dne 16697
mp 3464 16692 16698
intro 16699
mp 3019 5592 5592
intro 16701
intro 16702
mp 5082 5592 16703
intro 16704
dne 16705
mp 3019 16700 16706
intro 16707
mp 5083 16708 5592
mp 423 5592 16709
intro 16710
gen 16711
mp 5085 5592 16712
intro 16713
dne 16714
intro 16715
gen 16716
gen 16717
mp 5089 16609 16718
intro 16719
mp 1676 5592 5592
intro 16721
intro 16722
mp 5077 5592 16723
intro 16724
dne 16725
mp 1675 16726 5592
mp 206 5592 16727
intro 16728
imp 588 5052
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16734 16618
imp 16735 89
imp 16736 89
imp 5050 16737
imp 16738 89
imp 16739 89
imp 534 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 16745 206
spec 5074 5 5592
spec 16746 1 16747
mp 5076 5592 5592
intro 16749
intro 16750
mp 5077 5592 16751
intro 16752
dne 16753
mp 1645 16754 5592
mp 5072 16748 16755
mp 206 5592 16756
intro 16757
mp 1675 16729 16758
intro 16759
dne 16760
intro 16761
gen 16762
gen 16763
mp 5081 16720 16764
intro 16765
imp 1326 89
imp 2630 89
spec 3834 1 5592
spec 3833 51 16769
spec 125 1 5592
spec 124 51 16771
spec 5044 1 5592
mp 2630 16773 5592
mp 751 16772 16774
mp 1326 5592 16775
intro 16776
mp 16768 16770 16777
mp 5074 5592 16778
intro 16779
spec 5047 1 5592
spec 5046 51 16781
mp 1326 16782 5592
mp 5074 5592 16783
intro 16784
mp 16767 16780 16785
intro 16786
dne 16787
gen 16788
mp 5075 16766 16789
intro 16790
imp 3491 1535
imp 2222 2184
all 16793
imp 2941 1934
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 1940 2789
imp 2688 16800
imp 16801 89
imp 16799 16802
imp 16803 89
imp 16804 89
imp 536 16805
imp 16806 89
imp 16807 89
imp 2927 16808
imp 16809 89
imp 16810 2927
all 16811
all 16812
spec 2115 127 5592
spec 16813 17 16814
spec 16794 5 16815
spec 16792 1 16816
mp 1957 16817 5592
mp 533 16818 5592
mp 423 5592 16819
intro 16820
gen 16821
mp 1959 5592 16822
intro 16823
dne 16824
intro 16825
gen 16826
intro 16827
gen 16828
gen 16829
mp 5048 16791 16830
intro 16831
spec 5042 1 5592
spec 5041 51 16833
mp 2630 16834 5592
spec 97 1 5592
mp 97 16835 16836
intro 16837
gen 16838
mp 5045 16832 16839
intro 16840
imp 481 2491
imp 136 16842
spec 229 5 5592
spec 16843 1 16844
imp 207 136
imp 1658 16846
spec 1373 5 5592
spec 16847 1 16848
mp 1370 16849 5592
mp 207 16850 5592
mp 123 16845 16851
spec 1373 1 5592
spec 1372 5 16853
mp 938 16854 5592
mp 2882 16855 5592
mp 219 16852 16856
mp 119 5592 16857
intro 16858
subst 1639 5 0 5592 6713
subst 119 0 5 16860 5592
intro 16861
= 48 17
imp 16863 89
all 16864
imp 16865 89
spec 5038 5 5592
subst 1023 1 0 5592 5592
mp 16866 16867 16868
mp 423 16862 16869
subst 1631 1 5 16870 16185
mp 119 5592 16871
intro 16872
mp 207 16859 16873
intro 16874
dne 16875
mp 119 5592 16876
intro 16877
subst 1631 1 0 5592 16185
subst 2491 0 1 16879 5592
intro 16880
spec 5038 1 5592
subst 938 5 0 5592 5592
mp 5037 16882 16883
mp 206 16881 16884
mp 119 5592 16885
intro 16886
mp 2882 16878 16887
intro 16888
dne 16889
intro 16890
intro 16891
gen 16892
gen 16893
mp 5043 16841 16894
intro 16895
spec 49 1 5592
* 0 5
= 1 16898
refl 48
law 16900
subst 16899 48 5 5592 16901
subst 2491 48 0 16897 16902
mp 423 5592 16903
intro 16904
gen 16905
mp 5036 5592 16906
intro 16907
dne 16908
intro 16909
gen 16910
mp 5039 16896 16911
intro 16912
imp 529 414
imp 422 89
imp 16914 16915
imp 16916 89
imp 16917 89
all 16918
= 25 142
imp 16920 89
all 16921
imp 16922 89
imp 16923 478
imp 2048 206
imp 16925 89
imp 16924 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
spec 4616 5 5592
spec 16931 51 16932
= 17 15522
= 127 1
= 15530 1
+ 17 51
= 1 16937
= 25 42
spec 15 5 5592
spec 16939 51 16940
refl 15522
law 16942
subst 16938 15522 15530 16941 16943
= 15530 334
imp 4423 4945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
imp 1516 16950
imp 2165 16951
imp 16952 89
imp 2765 16953
imp 16954 89
imp 16955 89
imp 4409 16956
imp 16957 89
imp 2199 4919
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 975 16963
imp 2165 16964
imp 16965 89
imp 1646 16966
imp 16967 89
imp 16968 89
imp 2184 16969
imp 16970 89
imp 4544 2123
* 339 282
+ 16973 1
= 16974 425
imp 16975 89
imp 4549 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 4537 16981
imp 16982 89
imp 16972 16983
imp 16984 89
= 4937 431
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
imp 4936 16990
imp 16991 89
imp 16992 89
imp 2779 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 1516 16998
imp 2688 16999
imp 17000 89
imp 2765 17001
imp 17002 89
imp 17003 89
imp 2764 17004
imp 17005 89
imp 2739 5552
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 4894 17011
imp 2688 17012
imp 17013 89
imp 2708 17014
imp 17015 89
imp 17016 89
imp 2707 17017
imp 17018 89
imp 975 526
imp 533 206
imp 17021 89
imp 17020 17022
imp 17023 89
imp 17024 2491
imp 17019 17025
imp 17006 17026
imp 16985 17027
imp 5620 2700
= 7 541
imp 17030 89
all 17031
imp 17032 89
* 430 425
+ 17034 1
= 17035 339
imp 17036 89
imp 17033 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 5613 17042
imp 17043 89
imp 17029 17044
imp 17045 89
= 3077 542
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 5544 17051
imp 17052 89
imp 17053 89
imp 5854 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 4894 17059
imp 4771 17060
imp 17061 89
imp 2708 17062
imp 17063 89
imp 17064 89
imp 5840 17065
imp 17066 89
imp 4962 16935
imp 4863 17068
imp 17067 17069
imp 17046 17070
all 17071
imp 5688 4544
= 7 1538
imp 17074 89
all 17075
imp 17076 89
* 541 339
+ 17078 1
= 17079 430
imp 17080 89
imp 17077 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 5686 17086
imp 17087 89
imp 17073 17088
imp 17089 89
imp 5651 12368
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 4537 17095
imp 5131 17096
imp 17097 89
imp 4545 17098
imp 17099 89
imp 17100 89
imp 5619 17101
imp 17102 89
imp 5618 423
imp 540 5637
all 17105
all 17106
imp 17107 577
imp 17108 89
imp 17109 89
imp 262 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 5664
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 5613 17123
imp 5131 17124
imp 17125 89
imp 7763 17126
imp 17127 89
imp 17128 89
imp 17104 17129
imp 17130 89
imp 17131 4963
imp 17103 17132
imp 17090 17133
all 17134
all 17135
imp 6455 1536
+ 9045 1
= 17138 541
imp 17139 89
imp 12608 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 6460 17145
imp 17146 89
imp 17137 17147
imp 17148 89
= 1586 2125
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 1585 17154
imp 17155 89
imp 17156 89
imp 5703 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 975 17162
imp 5201 17163
imp 17164 89
imp 1537 17165
imp 17166 89
imp 17167 89
imp 5687 17168
imp 17169 89
imp 5147 423
imp 540 5165
all 17172
all 17173
imp 17174 577
imp 17175 89
imp 17176 89
imp 262 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 5716
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 5686 17190
imp 5201 17191
imp 17192 89
imp 7943 17193
imp 17194 89
imp 17195 89
imp 17171 17196
imp 17197 89
imp 17198 4963
imp 17170 17199
imp 17149 17200
all 17201
all 17202
all 17203
imp 7387 1536
* 1728 142
+ 17206 1
= 17207 282
imp 17208 89
imp 16019 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 8349 17214
imp 17215 89
imp 17205 17216
imp 17217 89
imp 5754 423
imp 540 5776
all 17220
all 17221
imp 17222 577
imp 17223 89
imp 17224 89
imp 262 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
= 4937 2710
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 4936 17238
imp 17239 89
imp 17240 89
imp 17233 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 1516 17246
imp 5759 17247
imp 17248 89
imp 2185 17249
imp 17250 89
imp 17251 89
imp 17219 17252
imp 17253 89
imp 17254 4963
imp 5811 17255
imp 17218 17256
all 17257
all 17258
all 17259
all 17260
spec 4971 282 5592
spec 17261 142 17262
spec 17204 127 17263
spec 17136 5 17264
spec 17072 17 17265
spec 17028 1 17266
mp 4911 17267 5592
mp 16971 17268 5592
mp 16958 17269 5592
mp 16917 17270 5592
subst 1639 5 1 17271 6713
refl 334
law 17273
subst 16945 1 5 17272 17274
subst 16936 15530 15522 16944 17275
= 1 15530
mp 16914 5592 5592
intro 17278
intro 17279
mp 16916 5592 17280
intro 17281
dne 17282
imp 5565 338
imp 6934 17284
imp 2688 17285
= 4762 17
imp 17287 89
all 17288
imp 17289 89
imp 5588 338
imp 17290 17291
imp 4771 17292
all 17293
spec 4636 282 5592
spec 17294 142 17295
spec 17286 17 17296
mp 2165 17297 5592
mp 6884 17298 5592
mp 16958 17299 5592
mp 529 17283 17300
subst 17277 334 17 17301 17274
subst 16935 334 15522 17276 17302
mp 16934 5592 17303
intro 17304
gen 17305
mp 16919 16933 17306
intro 17307
dne 17308
intro 17309
intro 17310
intro 17311
intro 17312
intro 17313
gen 17314
gen 17315
gen 17316
gen 17317
gen 17318
mp 5033 16913 17319
intro 17320
imp 4177 1554
all 17322
all 17323
= 4842 4182
imp 17325 89
all 17326
imp 17327 89
+ 4187 430
= 17 17329
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 17328 17334
imp 17335 89
imp 17336 89
imp 17324 17337
imp 17338 89
imp 17339 89
imp 262 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 4177 2140
all 17349
all 17350
= 5656 4182
imp 17352 89
all 17353
imp 17354 89
+ 4187 541
= 17 17356
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
imp 17355 17361
imp 17362 89
imp 17363 89
imp 17351 17364
imp 17365 89
imp 17366 89
imp 262 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 2739 16993
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 1516 17380
imp 2688 17381
imp 17382 89
imp 2124 17383
imp 17384 89
imp 17385 89
imp 2707 17386
imp 17387 89
imp 2779 5552
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 4894 17393
imp 2688 17394
imp 17395 89
imp 2905 17396
imp 17397 89
imp 17398 89
imp 2764 17399
imp 17400 89
imp 16917 16935
imp 17401 17402
imp 17388 17403
imp 16985 17404
imp 17375 17405
imp 4177 2725
all 17407
all 17408
= 5708 4182
imp 17410 89
all 17411
imp 17412 89
+ 4187 1538
= 17 17414
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
imp 17413 17419
imp 17420 89
imp 17421 89
imp 17409 17422
imp 17423 89
imp 17424 89
imp 262 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 4766 2123
imp 1783 4787
all 17435
all 17436
imp 17437 3663
imp 17438 89
imp 17439 89
imp 262 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17448 17054
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 4894 17453
imp 4771 17454
imp 17455 89
imp 5953 17456
imp 17457 89
imp 17458 89
imp 17434 17459
imp 17460 89
imp 4962 7279
imp 4863 17462
imp 17461 17463
imp 17046 17464
imp 17433 17465
all 17466
imp 4177 4787
all 17468
all 17469
= 6479 4182
imp 17471 89
all 17472
imp 17473 89
+ 4187 1728
= 17 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17474 17480
imp 17481 89
imp 17482 89
imp 17470 17483
imp 17484 89
imp 17485 89
imp 262 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 17494 17134
all 17495
all 17496
imp 4177 5637
all 17498
all 17499
= 13714 4182
imp 17501 89
all 17502
imp 17503 89
+ 4187 2709
= 17 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17504 17510
imp 17511 89
imp 17512 89
imp 17500 17513
imp 17514 89
imp 17515 89
imp 262 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 17524 17201
all 17525
all 17526
all 17527
imp 4177 5165
all 17529
all 17530
= 3077 4182
imp 17532 89
all 17533
imp 17534 89
+ 4187 339
= 17 17536
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
imp 17535 17541
imp 17542 89
imp 17543 89
imp 17531 17544
imp 17545 89
imp 17546 89
imp 262 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
= 4750 1538
imp 17556 89
imp 4749 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 1516 17562
imp 17563 89
imp 2124 17564
imp 17565 89
imp 17233 6487
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 6460 17571
imp 5759 17572
imp 17573 89
imp 9014 17574
imp 17575 89
imp 17576 89
imp 17219 17577
imp 17578 89
imp 17579 4963
imp 5811 17580
imp 17566 17581
imp 17555 17582
all 17583
all 17584
all 17585
all 17586
imp 12280 4734
imp 17588 89
imp 17589 89
imp 262 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
= 4750 1728
imp 17599 89
imp 4749 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 1516 17605
imp 17606 89
imp 2124 17607
imp 17608 89
= 1586 4772
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
imp 1585 17614
imp 17615 89
imp 17616 89
imp 6418 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 975 17622
imp 6427 17623
imp 17624 89
imp 1537 17625
imp 17626 89
imp 17627 89
imp 6388 17628
imp 17629 89
= 13714 4772
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 13713 17635
imp 17636 89
imp 17637 89
imp 6899 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 8349 17643
imp 6427 17644
imp 17645 89
imp 16033 17646
imp 17647 89
imp 17648 89
imp 6885 17649
imp 17650 89
imp 17651 4878
imp 17630 17652
imp 17609 17653
imp 17598 17654
all 17655
all 17656
all 17657
all 17658
all 17659
imp 12453 4734
imp 17661 89
imp 17662 89
imp 262 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
= 1586 5622
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 1585 17676
imp 17677 89
imp 17678 89
imp 6553 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 975 17684
imp 6562 17685
imp 17686 89
imp 1537 17687
imp 17688 89
imp 17689 89
imp 6523 17690
imp 17691 89
= 4842 5622
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 4841 17697
imp 17698 89
imp 17699 89
imp 6949 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 4537 17705
imp 6562 17706
imp 17707 89
imp 4563 17708
imp 17709 89
imp 17710 89
imp 6935 17711
imp 17712 89
imp 17713 4878
imp 17692 17714
imp 4761 17715
imp 17671 17716
all 17717
all 17718
all 17719
all 17720
all 17721
all 17722
spec 4889 282 5592
spec 17723 142 17724
spec 17660 51 17725
spec 17587 282 17726
spec 17528 127 17727
spec 17497 17 17728
spec 17467 5 17729
spec 17406 1 17730
spec 4207 282 5592
mp 17348 17731 17732
mp 4911 17733 5592
mp 4932 17734 5592
mp 4958 17735 5592
mp 4962 17736 5592
intro 17737
intro 17738
intro 17739
intro 17740
gen 17741
gen 17742
gen 17743
gen 17744
gen 17745
gen 17746
mp 4972 17321 17747
intro 17748
imp 4766 89
imp 592 16935
imp 1147 17751
spec 229 17 5592
spec 17752 1 17753
imp 4801 89
all 17755
imp 5743 89
all 17757
imp 17758 89
spec 1378 339 5592
spec 17759 17 17760
+ 339 142
+ 17762 1
= 17763 127
imp 17764 89
all 17765
imp 17766 89
= 2702 127
imp 17768 89
all 17769
imp 17770 89
+ 425 5
= 17772 17
imp 17771 17773
= 128 339
imp 17775 89
all 17776
imp 17777 89
imp 17778 423
imp 17779 89
imp 17774 17780
imp 17781 89
= 4762 142
imp 17783 89
all 17784
imp 17785 89
= 14655 127
imp 17786 17787
= 143 430
imp 17789 89
all 17790
imp 17791 89
imp 17792 535
imp 17793 89
imp 17788 17794
imp 17795 89
+ 430 5
+ 17797 1
= 17798 142
imp 17799 89
all 17800
imp 17801 89
imp 17802 481
imp 17796 17803
= 5614 282
imp 17805 89
all 17806
imp 17807 89
= 17797 142
imp 17808 17809
= 1530 541
imp 17811 89
all 17812
imp 17813 89
imp 17814 423
imp 17815 89
imp 17810 17816
imp 17817 89
+ 7282 1
= 17819 282
imp 17820 89
all 17821
imp 17822 89
imp 17823 219
imp 17818 17824
all 17825
= 128 425
imp 17827 89
all 17828
imp 17829 89
= 18 282
imp 17830 17831
= 2117 127
imp 17833 89
all 17834
imp 17835 89
imp 17836 423
imp 17837 89
imp 17832 17838
imp 17839 89
= 174 425
imp 17841 89
all 17842
imp 17843 89
imp 17844 219
imp 17840 17845
all 17846
all 17847
spec 4656 17 5592
spec 17848 425 17849
spec 17826 5 17850
spec 17804 127 17851
mp 17782 17852 5592
* 425 5
+ 17854 1
= 17855 430
imp 17856 89
all 17857
imp 17858 89
+ 1728 430
= 184 17860
imp 17861 89
all 17862
imp 17863 89
imp 17864 4787
all 17865
all 17866
* 430 127
s 17868
+ 17869 1
+ 541 425
s 17871
* 17872 5
s 17873
= 17870 17874
imp 17875 89
all 17876
imp 17877 89
* 1 17874
+ 17879 17868
= 17 17880
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 17878 17885
imp 17886 89
imp 17887 89
imp 17867 17888
imp 17889 89
imp 17890 89
imp 262 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 5688 1536
imp 5301 5716
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 5686 17905
imp 5201 17906
imp 17907 89
imp 17900 17908
imp 17909 89
imp 17910 89
imp 5287 17911
imp 17912 89
+ 2709 541
= 184 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 5637
all 17919
all 17920
+ 1538 339
s 17922
* 17923 5
s 17924
= 360 17925
imp 17926 89
all 17927
imp 17928 89
* 1 17925
+ 17930 127
= 17 17931
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 17929 17936
imp 17937 89
imp 17938 89
imp 17921 17939
imp 17940 89
imp 17941 89
imp 262 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
+ 430 282
+ 17951 1
= 17952 142
imp 17953 89
all 17954
imp 17955 89
imp 5655 17956
imp 17950 17957
imp 17913 17958
imp 5201 17959
imp 6455 2123
imp 12291 6487
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 6460 17966
imp 5759 17967
imp 17968 89
imp 17961 17969
imp 17970 89
imp 17971 89
imp 12277 17972
imp 17973 89
= 25 282
imp 17975 89
all 17976
imp 17977 89
imp 5707 17978
imp 5825 17979
imp 17974 17980
imp 5759 17981
all 17982
+ 425 127
imp 7387 535
imp 6418 17638
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 8349 17990
imp 6427 17991
imp 17992 89
imp 17985 17993
imp 17994 89
imp 17995 89
imp 6388 17996
imp 17997 89
imp 6478 986
imp 6474 17999
imp 17998 18000
imp 6427 18001
all 18002
all 18003
imp 6603 4658
imp 17692 18005
imp 6562 18006
all 18007
all 18008
all 18009
spec 4665 430 5592
spec 18010 339 18011
spec 18004 17 18012
spec 17983 17984 18013
spec 17960 2002 18014
mp 5131 18015 5592
mp 5677 18016 5592
imp 2011 5637
all 18018
all 18019
imp 18020 2031
imp 18021 89
imp 18022 89
imp 262 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
s 7194
+ 18032 1
= 18033 17925
imp 18034 89
all 18035
imp 18036 89
+ 17930 7194
= 17 18038
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
imp 18037 18043
imp 18044 89
imp 18045 89
imp 17921 18046
imp 18047 89
imp 18048 89
imp 262 18049
imp 18050 89
imp 18051 89
all 18052
imp 18053 89
imp 18054 89
all 18055
imp 18056 89
imp 18031 18057
+ 3097 425
= 184 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 5165
all 18064
all 18065
* 1538 127
s 18067
+ 18068 1
+ 1728 142
s 18070
* 18071 5
s 18072
= 18069 18073
imp 18074 89
all 18075
imp 18076 89
* 1 18073
+ 18078 18067
= 17 18079
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 18077 18084
imp 18085 89
imp 18086 89
imp 18066 18087
imp 18088 89
imp 18089 89
imp 262 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 5825 18098
all 18099
imp 1732 4787
all 18101
all 18102
= 4842 1754
imp 18104 89
all 18105
imp 18106 89
+ 1759 430
= 17 18108
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
imp 18107 18113
imp 18114 89
imp 18115 89
imp 18103 18116
imp 18117 89
imp 18118 89
imp 262 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 5097 5637
all 18128
all 18129
imp 18130 5116
imp 18131 89
imp 18132 89
imp 262 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
+ 3126 425
= 184 18142
imp 18143 89
all 18144
imp 18145 89
imp 18146 5776
all 18147
all 18148
+ 2709 142
s 18150
* 18151 5
s 18152
= 1434 18153
imp 18154 89
all 18155
imp 18156 89
* 1 18153
+ 18158 1432
= 17 18159
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
imp 18157 18164
imp 18165 89
imp 18166 89
imp 18149 18167
imp 18168 89
imp 18169 89
imp 262 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 6474 18178
all 18179
all 18180
imp 18141 18181
imp 1428 6404
all 18183
all 18184
imp 18185 1452
imp 18186 89
imp 18187 89
imp 262 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 6603 18196
all 18197
all 18198
imp 5825 18199
all 18200
spec 1469 430 5592
spec 18201 425 18202
spec 18182 282 18203
mp 18127 18204 5592
spec 18100 127 18205
spec 18058 1 18206
mp 4801 18207 5592
mp 17899 18017 18208
imp 1585 17859
imp 17859 1585
imp 18211 89
imp 18210 18212
+ 2845 1
= 18214 430
imp 18215 89
imp 4898 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 4894 18221
imp 18222 89
imp 5953 18223
imp 18224 89
imp 4544 2700
+ 4375 1
= 18227 541
imp 18228 89
imp 4549 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 4537 18234
imp 18235 89
imp 18226 18236
imp 18237 89
= 4579 541
imp 18239 89
all 18240
imp 18241 89
imp 4936 18242
imp 18242 4936
imp 18244 89
imp 18243 18245
imp 18246 89
imp 18238 18247
imp 4537 18248
* 430 17
+ 18250 1
= 18251 1538
imp 18252 89
imp 17033 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 5613 18258
imp 18259 89
imp 7763 18260
imp 18261 89
* 430 5
+ 18263 1
= 18264 1538
imp 18265 89
all 18266
imp 18267 89
imp 219 18268
imp 18268 219
imp 18270 89
imp 18269 18271
imp 18272 89
imp 18262 18273
imp 5613 18274
all 18275
= 2446 1728
imp 18277 89
imp 2445 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 529 18283
imp 18284 89
imp 536 18285
imp 18286 89
= 4460 1728
imp 18288 89
all 18289
imp 18290 89
imp 219 18291
imp 18291 219
imp 18293 89
imp 18292 18294
imp 18295 89
imp 18287 18296
imp 529 18297
all 18298
all 18299
spec 4532 339 5592
spec 18300 282 18301
spec 18276 142 18302
spec 18249 1 18303
imp 18141 338
imp 5825 338
all 18306
spec 865 430 5592
spec 14506 430 14507
spec 117 51 5592
mp 14504 18309 18310
mp 5131 18311 5592
mp 5686 18308 18312
spec 18307 425 18313
spec 18305 282 18314
mp 18127 18315 5592
mp 4894 18304 18316
mp 18225 18317 5592
mp 18210 5592 5592
intro 18319
intro 18320
mp 18213 18318 18321
intro 18322
dne 18323
= 143 142
imp 18325 89
all 18326
imp 18327 89
imp 5618 1536
= 4937 1539
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 4936 18334
imp 18335 89
imp 18336 89
imp 18031 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 1516 18342
imp 5131 18343
imp 18344 89
imp 2124 18345
imp 18346 89
imp 18347 89
imp 18329 18348
imp 18349 89
= 3077 2125
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 5544 18355
imp 18356 89
imp 18357 89
imp 5259 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 4894 18363
imp 5201 18364
imp 18365 89
imp 5953 18366
imp 18367 89
imp 18368 89
imp 5245 18369
imp 18370 89
= 1530 282
imp 18372 89
all 18373
imp 18374 89
imp 18031 4936
imp 18375 18376
imp 18371 18377
imp 4894 18378
imp 12246 16555
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 4537 18384
imp 5759 18385
imp 18386 89
imp 18226 18387
imp 18388 89
imp 18389 89
imp 12232 18390
imp 18391 89
imp 5825 5544
imp 4873 18393
imp 18392 18394
imp 4537 18395
all 18396
= 5656 4772
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
imp 5655 18402
imp 18403 89
imp 18404 89
imp 6418 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 5613 18410
imp 6427 18411
imp 18412 89
imp 5621 18413
imp 18414 89
imp 18415 89
imp 6388 18416
imp 18417 89
imp 6474 4841
imp 986 18419
imp 18418 18420
imp 5613 18421
all 18422
all 18423
imp 6603 592
imp 986 18425
imp 17692 18426
imp 975 18427
all 18428
all 18429
all 18430
spec 1628 430 5592
spec 18431 142 18432
spec 18424 127 18433
spec 18397 127 18434
spec 18379 1 18435
imp 8646 89
= 2 282
imp 18438 89
all 18439
imp 18440 89
spec 14431 142 14432
spec 112 142 5592
mp 18441 18442 18443
imp 327 1536
= 334 1539
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
imp 1335 18450
imp 18451 89
imp 18452 89
imp 18031 18453
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
imp 1332 18458
imp 5131 18459
imp 18460 89
imp 18445 18461
imp 18462 89
imp 18463 89
imp 18329 18464
imp 18465 89
= 334 2125
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
imp 1335 18471
imp 18472 89
imp 18473 89
imp 5825 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 1332 18479
imp 5201 18480
imp 18481 89
imp 4668 18482
imp 18483 89
imp 18484 89
imp 6285 18485
imp 18486 89
imp 18487 206
spec 4691 430 5592
spec 18488 127 18489
imp 206 2123
= 184 2125
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 219 18496
imp 18497 89
imp 18498 89
imp 5259 18499
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 338 18504
imp 5201 18505
imp 18506 89
imp 18491 18507
imp 18508 89
imp 18509 89
imp 5245 18510
imp 18511 89
subst 18512 142 0 5592 5592
mp 18466 18490 18513
mp 1536 5592 18514
intro 18515
subst 206 0 142 5592 14437
mp 2123 18516 18517
intro 18518
mp 18437 18444 18519
mp 1516 18436 18520
mp 18350 18521 5592
spec 107 127 5592
mp 18328 18522 18523
mp 4801 18524 5592
mp 1585 18324 18525
mp 17859 18209 18526
mp 17767 17853 18527
mp 2048 5592 18528
intro 18529
gen 18530
mp 17756 17761 18531
intro 18532
dne 18533
mp 136 5592 18534
intro 18535
refl 17
law 18537
subst 2266 17 0 5592 18538
subst 219 0 17 18539 6715
mp 136 5592 18540
intro 18541
mp 1940 18536 18542
intro 18543
dne 18544
mp 136 17754 18545
imp 5343 89
all 18547
spec 17759 1 17760
= 128 282
imp 18550 89
all 18551
imp 18552 89
imp 4936 18553
imp 17118 18554
imp 18371 18555
imp 5201 18556
imp 5544 4873
imp 5825 18558
imp 18392 18559
imp 5759 18560
all 18561
imp 4841 986
imp 6474 18563
imp 18418 18564
imp 6427 18565
all 18566
all 18567
spec 18010 142 18011
spec 18568 127 18569
spec 18562 5 18570
spec 18557 1 18571
mp 5131 18572 5592
mp 18350 18573 5592
mp 5343 18574 5592
mp 18211 5592 5592
intro 18576
intro 18577
mp 18213 18318 18578
intro 18579
dne 18580
= 17870 563
imp 18582 89
all 18583
imp 18584 89
+ 568 17868
= 17 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18585 18591
imp 18592 89
imp 18593 89
imp 4826 18594
imp 18595 89
imp 18596 89
imp 262 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
= 128 127
imp 18606 89
all 18607
imp 18608 89
imp 5651 5655
imp 18328 18610
imp 17913 18611
imp 5686 18612
imp 5825 5707
imp 17978 18614
imp 17974 18615
imp 6460 18616
all 18617
imp 6474 6478
imp 986 18619
imp 17998 18620
imp 8349 18621
all 18622
all 18623
spec 18431 339 18432
spec 18624 17 18625
spec 18618 17 18626
spec 18613 2002 18627
= 0 339
imp 18629 89
= 2 430
imp 18631 89
all 18632
imp 18633 89
spec 14431 339 14432
spec 112 339 5592
mp 18634 18635 18636
subst 206 0 339 5592 14437
mp 5620 5592 18638
intro 18639
mp 18630 18637 18640
mp 5613 18628 18641
mp 5677 18642 5592
spec 107 17 5592
mp 18609 18643 18644
imp 1099 5637
all 18646
all 18647
* 541 142
s 18649
+ 18650 1
= 18651 10206
imp 18652 89
all 18653
imp 18654 89
+ 10211 18649
= 17 18656
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
imp 18655 18661
imp 18662 89
imp 18663 89
imp 18648 18664
imp 18665 89
imp 18666 89
imp 262 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
mp 17774 5592 5592
intro 18676
intro 18677
mp 17781 5592 18678
intro 18679
dne 18680
imp 17778 89
imp 1147 89
imp 18683 592
spec 221 17 5592
spec 18684 425 18685
mp 17779 5592 5592
intro 18687
intro 18688
mp 17781 5592 18689
intro 18690
dne 18691
mp 17778 18692 5592
mp 423 5592 18693
intro 18694
mp 18682 18686 18695
mp 17771 18681 18696
+ 2709 339
= 184 18698
imp 18699 89
all 18700
imp 18701 89
imp 18702 5637
all 18703
all 18704
* 13745 5
s 18706
= 18033 18707
imp 18708 89
all 18709
imp 18710 89
* 1 18707
+ 18712 7194
= 17 18713
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
imp 18711 18718
imp 18719 89
imp 18720 89
imp 18705 18721
imp 18722 89
imp 18723 89
imp 262 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 17118 18732
spec 18100 5 18205
spec 18733 1 18734
mp 5343 18735 5592
subst 18675 17772 17 18697 18736
mp 18605 18645 18737
mp 17859 18581 18738
mp 1585 18575 18739
mp 16923 5592 18740
intro 18741
gen 18742
mp 18548 18549 18743
intro 18744
dne 18745
mp 481 5592 18746
intro 18747
spec 112 17 5592
subst 592 0 1 16879 18749
mp 481 5592 18750
intro 18751
mp 207 18748 18752
intro 18753
dne 18754
mp 481 18546 18755
intro 18756
= 5614 5
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
imp 18762 17033
spec 516 339 5592
spec 18763 51 18764
mp 17750 18765 5592
mp 4771 18757 18766
mp 2491 5592 18767
intro 18768
mp 4874 5592 5592
intro 18770
intro 18771
mp 4876 5592 18772
intro 18773
dne 18774
= 334 542
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 1335 18780
imp 18781 89
imp 18782 89
imp 4837 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 1332 18788
imp 4771 18789
imp 18790 89
imp 1685 18791
imp 18792 89
imp 18793 89
imp 4823 18794
imp 18795 89
imp 5743 18453
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 1332 18801
imp 5131 18802
imp 18803 89
imp 4668 18804
imp 18805 89
imp 18806 89
imp 6129 18807
imp 18808 89
imp 18809 206
spec 4691 339 5592
spec 18810 5 18811
imp 206 535
= 184 1539
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
imp 219 18818
imp 18819 89
imp 18820 89
imp 5651 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 338 18826
imp 5131 18827
imp 18828 89
imp 18813 18829
imp 18830 89
imp 18831 89
imp 5619 18832
imp 18833 89
subst 18834 425 0 5592 5592
mp 18796 18812 18835
subst 1639 5 0 18836 6713
spec 112 282 5592
subst 5544 0 5 18837 18838
mp 4873 18775 18839
subst 1631 1 0 18840 16185
imp 4801 18783
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 1332 18846
imp 4771 18847
imp 18848 89
imp 6720 18849
imp 18850 89
imp 18851 89
imp 4767 18852
imp 18853 89
spec 18810 17 18811
imp 206 1536
imp 18031 18821
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 338 18861
imp 5131 18862
imp 18863 89
imp 18856 18864
imp 18865 89
imp 18866 89
imp 18329 18867
imp 18868 89
= 4750 0
imp 18870 89
imp 4749 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 1516 18876
imp 18877 89
imp 2124 18878
imp 18879 89
= 17855 0
imp 18881 89
imp 4898 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 4894 18887
imp 18888 89
imp 5526 18889
imp 18890 89
imp 18891 206
spec 4720 142 5592
spec 18892 127 18893
= 18214 5
imp 18895 89
imp 4898 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 4894 18901
imp 18902 89
imp 5953 18903
imp 18904 89
subst 18905 425 0 5592 5592
mp 18880 18894 18906
subst 18869 127 0 18907 5592
mp 18854 18855 18908
subst 16935 0 1 18841 18909
mp 2491 5592 18910
intro 18911
mp 6109 18769 18912
intro 18913
dne 18914
mp 2491 5592 18915
intro 18916
imp 6143 206
imp 5618 18918
= 360 2125
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
imp 481 18924
imp 18925 89
imp 18926 89
imp 5825 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 417 18932
imp 5201 18933
imp 18934 89
imp 424 18935
imp 18936 89
imp 18937 89
imp 6285 18938
imp 18939 89
imp 18940 206
imp 5147 18941
all 18942
spec 1623 339 5592
spec 18943 425 18944
spec 18919 5 18945
mp 4766 18946 5592
mp 4863 18947 5592
subst 1639 5 0 18948 6713
subst 5544 0 5 18949 18838
mp 4873 18775 18950
subst 1631 1 0 18951 16185
imp 5743 18337
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
imp 1516 18957
imp 5131 18958
imp 18959 89
imp 5488 18960
imp 18961 89
imp 18962 89
imp 6129 18963
imp 18964 89
imp 18965 206
imp 5618 18966
spec 18943 127 18944
spec 18967 17 18968
mp 4766 18969 5592
mp 4822 18970 5592
subst 16935 0 1 18952 18971
mp 2491 5592 18972
intro 18973
mp 17750 18917 18974
intro 18975
dne 18976
intro 18977
intro 18978
intro 18979
intro 18980
intro 18981
gen 18982
gen 18983
gen 18984
gen 18985
gen 18986
gen 18987
gen 18988
gen 18989
mp 4890 17749 18990
intro 18991
imp 423 327
* 17 0
+ 18994 1
= 18995 0
imp 18996 89
imp 1030 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 417 19002
imp 19003 89
imp 18993 19004
imp 19005 89
= 2446 0
imp 19007 89
imp 2445 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 529 19013
imp 19014 89
imp 536 19015
imp 19016 89
= 4460 0
imp 19018 89
imp 2445 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
imp 529 19024
imp 19025 89
imp 4459 19026
imp 19027 89
imp 19028 119
imp 19017 19029
= 162 0
imp 19031 89
imp 2485 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 975 19037
imp 19038 89
imp 1646 19039
imp 19040 89
imp 1536 206
= 2486 0
imp 19043 89
imp 2485 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 975 19049
imp 19050 89
imp 19042 19051
imp 19052 89
imp 19053 119
imp 19041 19054
all 19055
all 19030
all 19057
spec 4706 0 5592
spec 19058 5 19059
spec 19056 1 19060
spec 19030 0 19061
mp 4718 19062 5592
intro 14437
mp 18993 5592 19064
* 5 0
+ 19066 0
= 19067 0
imp 19068 89
imp 417 19069
imp 19070 89
spec 19000 0 5592
mp 417 5592 5592
+ 18994 0
= 19074 1
+ 0 0
+ 1 0
= 19074 19077
mul0 5
law 19079
refl 19067
law 19081
subst 19078 19066 0 19080 19082
subst 19075 19076 0 16190 19083
mp 19068 19073 19084
intro 19085
mp 19071 19072 19086
intro 19087
intro 19088
mp 19003 19065 19089
intro 19090
mp 19006 19063 19091
intro 19092
gen 19093
gen 19094
mp 4721 18992 19095
intro 19096
mp 2454 5592 5592
intro 19098
intro 19099
mp 2456 5592 19100
intro 19101
dne 19102
= 0 17
imp 19104 89
= 2 127
imp 19106 89
all 19107
imp 19108 89
spec 14431 17 14432
mp 19109 19110 18749
subst 206 0 17 5592 14437
mp 535 5592 19112
intro 19113
mp 19105 19111 19114
mp 529 19103 19115
= 162 282
imp 19117 89
imp 2485 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 975 19123
imp 19124 89
imp 1646 19125
mp 19124 5592 5592
intro 19127
intro 19128
mp 19126 5592 19129
intro 19130
dne 19131
= 0 127
imp 19133 89
= 2 142
imp 19135 89
all 19136
imp 19137 89
spec 14431 127 14432
spec 112 127 5592
mp 19138 19139 19140
subst 206 0 127 5592 14437
mp 1536 5592 19142
intro 19143
mp 19134 19141 19144
mp 975 19132 19145
= 127 17
imp 19147 202
+ 2476 5
= 19149 282
imp 19150 89
imp 1099 19151
imp 19152 89
= 360 425
imp 19154 89
all 19155
imp 19156 89
+ 2804 17
= 19158 425
imp 19159 89
imp 19157 19160
imp 19161 89
= 4977 425
imp 19163 89
imp 4749 19164
imp 19165 89
= 142 127
imp 19167 2492
imp 19168 89
imp 19166 19169
imp 19162 19170
= 593 339
imp 19172 89
all 19173
imp 19174 89
+ 2845 127
= 19176 339
imp 19177 89
imp 19175 19178
imp 19179 89
= 17855 339
imp 19181 89
imp 4898 19182
imp 19183 89
= 282 5
imp 16935 89
imp 19185 19186
imp 19187 89
imp 19184 19188
imp 19180 19189
all 19190
= 360 430
imp 19192 89
all 19193
imp 19194 89
+ 4375 17
= 19196 430
imp 19197 89
imp 19195 19198
imp 19199 89
= 4579 430
imp 19201 89
imp 4549 19202
imp 19203 89
= 425 5
imp 19205 2492
imp 19206 89
imp 19204 19207
imp 19200 19208
all 19209
all 19210
= 360 541
imp 19212 89
all 19213
imp 19214 89
+ 17868 17
= 19216 541
imp 19217 89
imp 19215 19218
imp 19219 89
= 18264 541
imp 19221 89
imp 17033 19222
imp 19223 89
imp 19224 2494
imp 19220 19225
all 19226
all 19227
all 19228
= 2477 1538
imp 19230 89
imp 2475 19231
imp 19232 89
= 2486 1538
imp 19234 89
imp 2485 19235
imp 19236 89
imp 19237 2494
imp 19233 19238
all 19239
all 19240
all 19241
all 19242
spec 2501 282 5592
spec 19243 142 19244
spec 19229 127 19245
spec 19211 5 19246
spec 19191 17 19247
spec 19171 1 19248
mp 19153 19249 5592
mp 19120 19250 5592
mp 19147 5592 5592
intro 19252
intro 19253
mp 19148 19251 19254
intro 19255
dne 19256
intro 19257
mp 19117 5592 5592
intro 19259
intro 19260
mp 19119 5592 19261
intro 19262
dne 19263
mp 19117 19258 19264
intro 19265
mp 2485 5592 5592
intro 19267
intro 19268
mp 19119 5592 19269
intro 19270
dne 19271
mp 2485 19266 19272
intro 19273
mp 19120 19274 5592
mp 19147 5592 19275
intro 19276
gen 19277
mp 19122 19146 19278
intro 19279
dne 19280
intro 19281
mp 2447 5592 5592
intro 19283
intro 19284
mp 2449 5592 19285
intro 19286
dne 19287
mp 2447 19282 19288
intro 19289
mp 2445 5592 5592
intro 19291
intro 19292
mp 2449 5592 19293
intro 19294
dne 19295
mp 2445 19290 19296
intro 19297
mp 2450 19298 5592
mp 37 5592 19299
intro 19300
gen 19301
mp 2452 19116 19302
intro 19303
dne 19304
mp 119 5592 19305
intro 19306
mp 4459 5592 5592
intro 19308
intro 19309
mp 4700 5592 19310
intro 19311
dne 19312
mp 535 19313 5592
subst 1631 1 0 19314 16185
mp 536 5592 5592
intro 19316
intro 19317
mp 2456 5592 19318
intro 19319
dne 19320
mp 535 19321 5592
subst 2491 0 1 19315 19322
mp 119 5592 19323
intro 19324
mp 1940 19307 19325
intro 19326
dne 19327
intro 19328
intro 19329
gen 19330
gen 19331
gen 19332
gen 19333
mp 4707 19097 19334
intro 19335
mp 4686 5592 5592
intro 19337
intro 19338
mp 4688 5592 19339
intro 19340
dne 19341
mp 4668 5592 5592
intro 19343
intro 19344
mp 4685 19342 19345
intro 19346
dne 19347
mp 327 19348 14437
intro 19349
gen 19350
gen 19351
mp 4692 19336 19352
intro 19353
imp 1724 89
imp 4621 89
imp 19356 592
spec 520 17 5592
spec 19357 5 19358
= 593 142
imp 19360 89
all 19361
imp 19362 89
spec 196 127 5592
= 1586 17
imp 19365 89
all 19366
imp 19367 89
= 1586 5
imp 19369 89
all 19370
imp 19371 89
imp 123 19372
imp 19368 19373
= 4937 17
imp 19375 89
all 19376
imp 19377 89
imp 123 6819
imp 19378 19379
all 19380
spec 140 359 5592
spec 19381 1 19382
spec 19374 127 19383
imp 2154 4945
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 1516 19389
imp 2165 19390
imp 19391 89
imp 2124 19392
imp 19393 89
imp 19394 89
imp 2122 19395
imp 19396 89
imp 1999 19372
imp 870 19398
imp 19397 19399
imp 1516 19400
imp 2165 19401
imp 4294 5552
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 4894 19407
imp 2688 19408
imp 19409 89
imp 5953 19410
imp 19411 89
imp 19412 89
imp 4280 19413
imp 19414 89
imp 5502 6819
imp 19368 19416
imp 19415 19417
imp 4894 19418
imp 2688 19419
all 19420
imp 4801 4850
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 4537 19426
imp 4771 19427
imp 19428 89
imp 4545 19429
imp 19430 89
imp 19431 89
imp 4767 19432
imp 19433 89
= 3077 5
imp 19435 89
all 19436
imp 19437 89
imp 5540 19438
imp 1724 19439
imp 19434 19440
imp 4537 19441
imp 4771 19442
all 19443
all 19444
= 1586 1539
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
imp 1585 19450
imp 19451 89
imp 19452 89
imp 5651 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 975 19458
imp 5131 19459
imp 19460 89
imp 1537 19461
imp 19462 89
imp 19463 89
imp 5619 19464
imp 19465 89
imp 5343 4621
imp 1724 19467
imp 19466 19468
imp 975 19469
imp 5131 19470
all 19471
all 19472
all 19473
spec 4630 142 5592
spec 19474 127 19475
spec 19445 17 19476
spec 19421 5 19477
spec 19402 1 19478
mp 1529 19479 5592
spec 14497 1 14498
spec 14496 127 19481
imp 1999 338
imp 5502 338
all 19484
spec 865 142 5592
spec 14506 142 14507
mp 14504 19487 18310
mp 1529 19488 5592
mp 1516 19486 19489
spec 19485 5 19490
spec 19483 1 19491
mp 1423 19492 5592
mp 338 19482 19493
mp 592 19494 5592
mp 975 19480 19495
mp 1607 19496 5592
mp 1724 19497 5592
mp 1423 19498 5592
mp 4621 19384 19499
mp 592 19500 5592
mp 19363 19364 19501
intro 19502
mp 19355 19359 19503
intro 19504
intro 19505
intro 19506
intro 19507
gen 19508
gen 19509
gen 19510
gen 19511
gen 19512
mp 4666 19354 19513
intro 19514
+ 7280 1
= 19516 7292
imp 19517 89
all 19518
imp 19519 89
= 19 150
imp 19521 89
all 19522
imp 19523 89
imp 19524 986
spec 181 1 5592
spec 180 5 19526
spec 19525 17 19527
= 174 7292
imp 19529 89
all 19530
imp 19531 89
= 19516 150
imp 19533 89
all 19534
imp 19535 89
+ 14942 1
= 19537 148
imp 19538 89
all 19539
imp 19540 89
= 149 5
imp 19542 89
all 19543
imp 19544 89
= 19537 5
imp 19546 89
all 19547
imp 19548 89
imp 19545 19549
imp 19541 19550
= 15085 17
imp 19552 89
all 19553
imp 19554 89
= 15085 5
imp 19556 89
all 19557
imp 19558 89
imp 123 19559
imp 19555 19560
all 19561
spec 140 42 5592
spec 19562 25 19563
spec 19551 7290 19564
= 42 25
imp 7281 19549
spec 125 42 5592
spec 19567 25 19568
= 1 150
refl 25
law 19571
subst 19570 25 42 15847 19572
mp 19566 19569 19573
mp 19536 19565 19574
= 143 7292
imp 19576 89
all 19577
imp 19578 89
= 149 282
imp 19580 89
all 19581
imp 19582 89
imp 6866 19545
imp 19583 19584
+ 1726 1
= 19586 17
imp 19587 89
all 19588
imp 19589 89
= 19586 5
imp 19591 89
all 19592
imp 19593 89
imp 123 19594
imp 19590 19595
all 19596
spec 140 25 5592
spec 19597 127 19598
spec 19585 7290 19599
mp 4651 19600 5592
= 127 7290
imp 7279 6866
spec 125 127 5592
spec 19603 7290 19604
= 1 2801
mp 4643 5592 5592
intro 19607
intro 19608
mp 4646 5592 19609
intro 19610
dne 19611
= 128 150
imp 19613 89
all 19614
imp 19615 89
= 143 148
imp 19617 89
all 19618
imp 19619 89
imp 19545 1147
imp 19620 19621
= 1530 17
imp 19623 89
all 19624
imp 19625 89
imp 123 6866
imp 19626 19627
all 19628
spec 140 17 5592
spec 19629 25 19630
spec 19622 127 19631
= 25 25
spec 19614 1 5592
mp 19633 19634 19572
intro 19635
mp 19616 19632 19636
mp 4651 19637 5592
mp 4641 19612 19638
refl 18
law 19640
subst 19606 18 127 19639 19641
subst 7279 18 7290 7320 19642
mp 19602 19605 19643
mp 19579 19601 19644
mp 19532 19575 19645
mp 19520 19528 19646
intro 19647
intro 19648
gen 19649
gen 19650
gen 19651
gen 19652
mp 4657 19515 19653
intro 19654
imp 1335 89
spec 516 1 5592
spec 515 0 19657
= 184 17
imp 19659 89
all 19660
imp 19661 89
spec 196 5 5592
= 360 142
imp 19664 89
all 19665
imp 19666 89
imp 1147 12590
imp 19667 19668
= 593 17
imp 19670 89
all 19671
imp 19672 89
imp 123 4621
imp 19673 19674
all 19675
spec 140 6 5592
spec 19676 17 19677
spec 19669 5 19678
imp 4177 355
all 19680
all 19681
= 1586 4182
imp 19683 89
all 19684
imp 19685 89
+ 4187 282
= 17 19687
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
imp 19686 19692
imp 19693 89
imp 19694 89
imp 19682 19695
imp 19696 89
imp 19697 89
imp 262 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
= 7 51
imp 19707 89
all 19708
imp 19709 89
imp 4177 446
all 19711
all 19712
imp 19713 4196
imp 19714 89
imp 19715 89
imp 262 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 19724 12590
imp 4177 19725
imp 614 19726
imp 529 19727
imp 525 19728
imp 4023 19372
imp 1724 19730
imp 16958 19731
imp 1516 19732
imp 2165 19733
all 19734
all 19735
= 1586 431
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 1585 19741
imp 19742 89
imp 19743 89
imp 2779 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
imp 975 19749
imp 2688 19750
imp 19751 89
imp 1537 19752
imp 19753 89
imp 19754 89
imp 2764 19755
imp 19756 89
imp 5502 4621
imp 1724 19758
imp 19757 19759
imp 975 19760
imp 2688 19761
all 19762
all 19763
all 19764
spec 4630 17 5592
spec 19765 5 19766
spec 19736 1 19767
spec 4627 51 19768
spec 19729 17 19769
mp 413 19770 5592
imp 1147 338
imp 975 19772
spec 14497 17 14498
spec 19773 5 19774
spec 14506 17 14507
mp 14504 19776 18310
mp 413 19777 5592
mp 529 19775 19778
mp 132 19779 5592
mp 417 19771 19780
mp 503 19781 5592
spec 190 1 5592
spec 189 0 19783
mp 1335 19784 5592
mp 19710 19782 19785
spec 4207 17 5592
mp 19706 19786 19787
mp 1231 19679 19788
mp 132 19789 5592
mp 19662 19663 19790
intro 19791
mp 19656 19658 19792
intro 19793
intro 19794
intro 19795
gen 19796
gen 19797
gen 19798
mp 4637 19655 19799
intro 19800
imp 5515 5507
imp 1516 19802
imp 2165 19803
= 360 431
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 481 19809
imp 19810 89
imp 19811 89
imp 5540 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 417 19817
imp 2688 19818
imp 19819 89
imp 424 19820
imp 19821 89
imp 19822 89
imp 5525 19823
imp 19824 89
imp 19825 19817
imp 417 19826
imp 2688 19827
all 19828
spec 508 142 5592
spec 19829 127 19830
spec 19804 17 19831
mp 1529 19832 5592
mp 975 19833 5592
mp 1607 19834 5592
+ 721 1
= 19836 17
imp 19837 89
all 19838
imp 19839 89
* 17 339
= 4937 19841
imp 19842 89
all 19843
imp 19844 89
+ 19841 1
= 19846 5
imp 19847 89
all 19848
imp 19849 89
imp 19850 6819
imp 19845 19851
imp 123 19438
imp 6823 19853
all 19854
* 1 282
spec 140 450 5592
spec 19855 19856 19857
spec 19852 5 19858
mp 1590 19859 5592
imp 1988 1392
imp 19861 89
imp 19862 89
imp 262 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
= 184 1787
imp 19872 89
all 19873
imp 19874 89
imp 19875 1554
all 19876
all 19877
* 127 430
s 19879
+ 19880 1
s 778
* 19882 5
s 19883
= 19881 19884
imp 19885 89
all 19886
imp 19887 89
* 1 19884
+ 19889 19879
= 17 19890
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 19888 19895
imp 19896 89
imp 19897 89
imp 19878 19898
imp 19899 89
imp 19900 89
imp 262 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
= 184 1752
imp 19910 89
all 19911
imp 19912 89
imp 19913 2140
all 19914
all 19915
* 142 541
s 19917
+ 19918 1
s 2015
* 19920 5
s 19921
= 19919 19922
imp 19923 89
all 19924
imp 19925 89
* 1 19922
+ 19927 19917
= 17 19928
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
imp 19926 19933
imp 19934 89
imp 19935 89
imp 19916 19936
imp 19937 89
imp 19938 89
imp 262 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 4423 19850
imp 19947 19948
imp 5379 19949
imp 4537 19950
imp 3733 2725
all 19952
all 19953
= 593 3739
imp 19955 89
all 19956
imp 19957 89
+ 3744 142
= 17 19959
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
imp 19958 19964
imp 19965 89
imp 19966 89
imp 19954 19967
imp 19968 89
imp 19969 89
imp 262 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 2739 123
imp 19978 19979
imp 5889 19980
imp 5613 19981
all 19982
= 3077 127
imp 19984 89
all 19985
imp 19986 89
= 184 3267
imp 19988 89
all 19989
imp 19990 89
imp 19991 4787
all 19992
all 19993
s 1752
* 19995 5
s 19996
= 593 19997
imp 19998 89
all 19999
imp 20000 89
* 1 19997
+ 20002 142
= 17 20003
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
imp 20001 20008
imp 20009 89
imp 20010 89
imp 19994 20011
imp 20012 89
imp 20013 89
imp 262 20014
imp 20015 89
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
all 20020
imp 20021 89
imp 4837 123
imp 20022 20023
imp 19987 20024
imp 5686 20025
all 20026
all 20027
imp 5640 1493
imp 20029 89
imp 20030 89
imp 262 20031
imp 20032 89
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
all 20037
imp 20038 89
imp 17118 123
imp 20039 20040
imp 147 20041
imp 6460 20042
all 20043
all 20044
all 20045
spec 1524 282 5592
spec 20046 359 20047
spec 20028 17 20048
spec 19983 19856 20049
spec 19951 5 20050
spec 14506 282 14507
mp 14504 20052 18310
mp 2165 20053 5592
mp 4894 20051 20054
mp 870 20055 5592
* 127 541
s 20057
+ 20058 1
= 20059 19922
imp 20060 89
all 20061
imp 20062 89
+ 19927 20057
= 17 20064
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 20063 20069
imp 20070 89
imp 20071 89
imp 19916 20072
imp 20073 89
imp 20074 89
imp 262 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 2154 20083
imp 782 2725
all 20085
all 20086
* 127 1538
s 20088
+ 20089 1
= 20090 788
imp 20091 89
all 20092
imp 20093 89
+ 793 20088
= 17 20095
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 20094 20100
imp 20101 89
imp 20102 89
imp 20087 20103
imp 20104 89
imp 20105 89
imp 262 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 5540 20114
all 20115
spec 1278 282 5592
spec 20116 127 20117
spec 20084 1 20118
mp 1581 20119 5592
mp 19909 20056 20120
mp 19871 20121 5592
mp 19840 19860 20122
intro 20123
mp 1590 5592 5592
intro 20125
intro 20126
mp 1592 5592 20127
intro 20128
dne 20129
mp 1590 20124 20130
intro 20131
mp 1585 5592 5592
intro 20133
intro 20134
mp 1592 5592 20135
intro 20136
dne 20137
mp 1585 20132 20138
intro 20139
mp 1593 5592 5592
intro 20141
intro 20142
mp 1595 5592 20143
intro 20144
dne 20145
mp 1593 20140 20146
intro 20147
mp 1581 5592 5592
intro 20149
intro 20150
mp 1595 5592 20151
intro 20152
dne 20153
mp 1581 20148 20154
intro 20155
mp 1596 20156 5592
mp 19368 5592 20157
intro 20158
gen 20159
mp 1598 19835 20160
intro 20161
dne 20162
intro 20163
intro 20164
intro 20165
intro 20166
intro 20167
gen 20168
gen 20169
gen 20170
gen 20171
gen 20172
mp 4631 19801 20173
intro 20174
imp 942 481
spec 221 5 5592
spec 20176 1 20177
mp 215 20178 5592
imp 4641 983
imp 147 206
imp 20181 89
imp 20180 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
spec 20185 1 5592
intro 5592
mp 4608 5592 20189
mp 132 5592 5592
intro 20191
dne 20192
intro 20193
mp 4609 20190 20194
intro 20195
mp 4612 20188 20196
intro 20197
mp 20187 5592 20198
intro 20199
gen 20200
mp 218 20179 20201
intro 20202
dne 20203
mp 4615 5592 20204
intro 20205
= 19077 5
imp 219 20207
imp 123 327
imp 20209 89
imp 20208 20210
imp 20211 89
spec 4613 0 5592
+ 5 0
= 20214 1
spec 229 1 5592
spec 228 5 20216
mp 219 20217 5592
mp 123 20218 5592
add0 1
law 20220
subst 20215 1 5 20219 20221
intro 20222
mp 20208 5592 20223
mp 20209 20224 19064
intro 20225
mp 20212 20213 20226
intro 20227
mp 4615 5592 20228
intro 20229
mp 215 20206 20230
intro 20231
dne 20232
gen 20233
gen 20234
mp 4617 20175 20235
intro 20236
s 4591
+ 20238 1
= 20239 5
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
s 13284
+ 20245 1
= 20246 5
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
= 8 13284
imp 20252 89
all 20253
imp 20254 89
imp 20251 20255
s 18
spec 520 20257 5592
spec 20256 1 20258
= 4937 425
imp 20260 89
all 20261
imp 20262 89
spec 196 282 5592
* 339 20238
+ 20265 1
= 20266 425
imp 20267 89
all 20268
imp 20269 89
= 4937 20265
imp 20271 89
all 20272
imp 20273 89
* 430 20245
= 3077 20275
imp 20276 89
all 20277
imp 20278 89
+ 20275 1
= 20280 5
imp 20281 89
all 20282
imp 20283 89
imp 20284 19438
imp 20279 20285
= 4842 17
imp 20287 89
all 20288
imp 20289 89
imp 123 14266
imp 20290 20291
all 20292
s 20257
* 425 20294
spec 140 561 5592
spec 20293 20295 20296
spec 20286 282 20297
s 4539
+ 20299 1
= 20300 20265
imp 20301 89
all 20302
imp 20303 89
= 4937 20299
imp 20305 89
all 20306
imp 20307 89
s 3210
= 3077 20309
imp 20310 89
all 20311
imp 20312 89
+ 20309 1
= 20314 5
imp 20315 89
all 20316
imp 20317 89
imp 20318 19438
imp 20313 20319
spec 20293 20245 20296
spec 20320 20295 20321
= 2702 5
imp 20323 89
all 20324
imp 20325 89
= 3077 6
imp 20327 89
all 20328
imp 20329 89
imp 20326 20330
spec 190 282 5592
spec 20331 13284 20332
mp 4543 20333 5592
mp 20308 20322 20334
+ 561 450
+ 20336 1
= 20337 20265
imp 20338 89
all 20339
imp 20340 89
= 20300 20336
imp 20342 89
all 20343
imp 20344 89
+ 778 561
= 20314 20346
imp 20347 89
all 20348
imp 20349 89
+ 20346 1
= 20351 5
imp 20352 89
all 20353
imp 20354 89
imp 20355 20318
imp 20350 20356
s 2816
+ 20358 1
= 20359 17
imp 20360 89
all 20361
imp 20362 89
= 20359 5
imp 20364 89
all 20365
imp 20366 89
imp 123 20367
imp 20363 20368
all 20369
+ 450 359
spec 140 20245 5592
spec 20370 20371 20372
spec 20357 20295 20373
= 20245 20371
= 20299 1
imp 20376 20318
spec 125 20245 5592
spec 20377 20371 20378
+ 51 15742
= 1 20336
= 20336 1
+ 51 127
+ 15795 20383
+ 51 282
+ 20385 15795
= 20386 1
+ 142 20383
+ 51 20388
+ 282 15795
+ 51 20390
= 20391 334
= 20390 1
+ 51 7243
+ 51 4538
= 20395 334
refl 20394
law 20397
subst 20396 7243 15515 15716 20398
spec 15642 127 15648
subst 20393 20394 15742 20399 20400
refl 20389
law 20402
subst 20392 20388 15742 20401 20403
+ 20385 1
= 20405 15641
+ 15530 1
= 20407 15751
all 20408
spec 23 51 5592
spec 20409 142 20410
spec 20406 20383 20411
subst 20387 20389 20380 20404 20412
+ 15795 359
+ 20385 450
= 20415 20405
= 450 1
+ 127 51
= 143 15177
spec 15 127 5592
spec 20419 51 20420
= 1 15798
= 15798 1
+ 127 0
s 20424
+ 142 0
s 20426
= 20427 208
add0 127
law 20429
refl 20425
law 20431
subst 20428 20424 127 20430 20432
addS 127 0
law 20434
subst 20423 20425 359 20433 20435
refl 20418
law 20437
subst 20422 20418 359 20436 20438
subst 20417 20418 20383 20421 20439
refl 20414
law 20441
subst 20416 359 20383 20440 20442
+ 1 450
= 20336 20444
= 561 1
= 1 15800
= 15800 1
+ 282 0
s 20449
= 20450 208
add0 142
law 20452
refl 20427
law 20454
subst 20451 20426 142 20453 20455
addS 142 0
law 20457
subst 20448 20427 450 20456 20458
refl 15798
law 20460
subst 20447 15798 450 20459 20461
subst 20446 15798 15795 15803 20462
refl 20371
law 20464
subst 20445 450 15795 20463 20465
subst 20382 20414 20384 20443 20466
subst 20382 20384 20380 20413 20467
subst 20381 20371 20380 20468 20465
+ 15742 51
+ 15745 51
= 20471 1
+ 51 15792
+ 51 15793
= 20474 334
refl 20473
law 20476
subst 20475 15792 15742 15809 20477
+ 15745 1
+ 51 15654
= 20479 20480
spec 20409 15515 20410
spec 20481 51 20482
subst 20472 20473 20380 20478 20483
s 15742
= 1 20471
+ 15742 0
s 20487
+ 15745 0
s 20489
= 20490 208
add0 15742
law 20492
refl 20488
law 20494
subst 20491 20487 15742 20493 20495
addS 15742 0
law 20497
subst 20472 20488 20485 20496 20498
refl 20470
law 20500
subst 20486 20470 20485 20499 20501
= 20299 208
refl 20245
law 20504
subst 20503 13284 15742 15833 20505
subst 20376 20485 20470 20502 20506
subst 20376 20470 20380 20484 20507
subst 20376 20380 20371 20469 20508
mp 20375 20379 20509
mp 20345 20374 20510
* 339 359
* 339 183
+ 20512 20513
+ 20514 1
= 20515 20265
imp 20516 89
all 20517
imp 20518 89
= 20337 20514
imp 20520 89
all 20521
imp 20522 89
* 430 450
* 430 359
+ 20524 20525
= 20351 20526
imp 20527 89
all 20528
imp 20529 89
+ 20526 1
= 20531 5
imp 20532 89
all 20533
imp 20534 89
imp 20535 20355
imp 20530 20536
+ 2015 778
+ 20538 1
= 20539 17
imp 20540 89
all 20541
imp 20542 89
= 20539 5
imp 20544 89
all 20545
imp 20546 89
imp 123 20547
imp 20543 20548
all 20549
* 425 183
* 425 6
+ 20551 20552
spec 140 20371 5592
spec 20550 20553 20554
spec 20537 20295 20555
= 593 20513
imp 20557 89
all 20558
imp 20559 89
= 1586 20512
imp 20561 89
all 20562
imp 20563 89
= 4937 20524
imp 20565 89
all 20566
imp 20567 89
+ 20524 5
= 20351 20569
imp 20570 89
all 20571
imp 20572 89
imp 19372 20573
imp 20568 20574
* 541 561
= 3077 20576
imp 20577 89
all 20578
imp 20579 89
+ 2015 17
+ 20581 1
+ 20576 5
= 20582 20583
imp 20584 89
all 20585
imp 20586 89
imp 123 20587
imp 20580 20588
all 20589
= 4842 127
imp 20591 89
all 20592
imp 20593 89
+ 1787 17
+ 20595 1
= 20596 150
imp 20597 89
all 20598
imp 20599 89
imp 123 20600
imp 20594 20601
all 20602
all 20603
spec 159 450 5592
spec 20604 20551 20605
spec 20590 359 20606
spec 20575 20552 20607
= 18264 425
imp 20609 89
imp 17033 20610
imp 20611 89
imp 20612 89
all 20613
imp 20614 89
imp 5613 20615
imp 20616 89
imp 6130 20617
imp 20618 89
* 430 6
= 4937 20620
imp 20621 89
all 20622
imp 20623 89
imp 20619 20624
imp 5613 20625
= 2252 339
imp 20627 89
imp 1030 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 417 20633
imp 20634 89
imp 424 20635
imp 20636 89
= 3077 4509
imp 20638 89
all 20639
imp 20640 89
imp 20637 20641
imp 417 20642
all 20643
spec 4517 142 5592
spec 20644 425 20645
spec 20626 17 20646
mp 4537 20647 5592
mp 4562 20648 5592
mp 20564 20608 20649
= 18264 282
imp 20651 89
imp 17033 20652
imp 20653 89
imp 20654 89
all 20655
imp 20656 89
imp 5613 20657
imp 20658 89
imp 6130 20659
imp 20660 89
= 1586 20620
imp 20662 89
all 20663
imp 20664 89
imp 20661 20665
imp 5613 20666
= 2252 425
imp 20668 89
imp 1030 20669
imp 20670 89
imp 20671 89
all 20672
imp 20673 89
imp 417 20674
imp 20675 89
imp 424 20676
imp 20677 89
= 4937 4509
imp 20679 89
all 20680
imp 20681 89
imp 20678 20682
imp 417 20683
all 20684
spec 4517 127 5592
spec 20685 425 20686
spec 20667 5 20687
mp 4537 20688 5592
mp 4576 20689 5592
mp 20560 20650 20690
mp 20523 20556 20691
= 20553 20295
= 20514 1
imp 20694 20535
spec 125 20553 5592
spec 20695 20295 20696
* 17 425
+ 425 425
+ 20698 20699
+ 721 20700
= 1 20265
= 20265 1
+ 51 7290
+ 51 20704
* 425 20705
+ 51 7292
+ 51 20707
* 339 20708
= 20709 1
+ 20698 425
+ 721 20711
+ 425 20712
* 127 339
+ 20714 339
+ 19841 20715
+ 339 20716
= 20717 1
+ 425 20711
+ 721 20719
+ 339 20715
+ 19841 20721
= 20722 19846
+ 20714 1
+ 339 20724
+ 20714 2702
= 20725 20726
+ 430 8
+ 5 4762
= 20728 20729
all 20730
spec 34 425 5592
spec 20731 20698 20732
spec 20727 425 20733
refl 20720
law 20735
subst 20723 20719 20700 20734 20736
+ 339 19846
+ 19841 2702
= 20738 20739
spec 20731 721 20732
spec 20740 20711 20741
subst 20718 20720 20701 20737 20742
* 425 51
* 425 20704
+ 20744 20745
* 339 51
* 339 20707
+ 20747 20748
= 20749 1
+ 425 20745
+ 339 20748
= 20752 2702
= 20748 1
+ 721 20698
+ 425 20755
+ 19841 20714
+ 339 20757
= 20758 1
+ 425 20698
+ 721 20760
+ 339 20714
+ 19841 20762
= 20763 19846
spec 14321 20698 14322
refl 20761
law 20766
subst 20764 20760 20711 20765 20767
spec 20740 20698 20741
subst 20759 20761 20712 20768 20769
* 425 7290
+ 20744 20771
* 339 7292
+ 20747 20773
= 20774 1
+ 425 20771
+ 339 20773
= 20777 2702
= 20773 1
* 425 17
+ 17854 20780
+ 4564 4550
= 20782 1
+ 721 20780
+ 19841 4550
= 20785 19846
* 1 339
= 2747 20787
spec 66 425 5592
spec 20788 17 20789
refl 20784
law 20791
subst 20786 20780 20698 20790 20792
+ 1 4550
= 20782 20794
spec 20788 5 20789
refl 20781
law 20797
subst 20795 17854 721 20796 20798
subst 20783 20784 20755 20793 20799
* 339 25
+ 4564 2747
= 20801 20802
* 430 8
+ 18263 5860
= 20804 20805
all 20806
spec 74 425 5592
spec 20807 5 20808
spec 20803 17 20809
subst 20779 20781 20755 20800 20810
refl 20776
law 20812
subst 20778 20771 20755 20811 20813
+ 1 20773
= 20774 20815
spec 53 425 5592
refl 20772
law 20818
subst 20816 20744 425 20817 20819
subst 20775 20776 20756 20814 20820
* 339 334
+ 20747 2747
= 20822 20823
spec 20807 51 20808
spec 20824 7290 20825
subst 20754 20772 20756 20821 20826
subst 20754 20756 20712 20770 20827
refl 20751
law 20829
subst 20753 20745 20712 20828 20830
+ 1 20748
= 20749 20832
refl 20746
law 20834
subst 20833 20744 425 20817 20835
subst 20750 20751 20713 20831 20836
spec 20824 20704 20825
subst 20710 20746 20713 20837 20838
subst 20710 20713 20701 20743 20839
= 20265 2747
= 20238 1
+ 20704 51
+ 20707 51
= 20844 1
+ 7290 51
+ 51 20846
+ 7292 51
+ 51 20848
= 20849 334
= 20848 1
+ 51 17
+ 5 20852
spec 15556 17 15557
+ 5 16937
+ 17 20418
= 20856 25
spec 7318 51 7319
refl 20855
law 20859
subst 20857 16937 20852 20858 20860
spec 12150 51 12151
subst 20851 20855 20853 20861 20862
subst 20851 20853 20704 20854 20863
refl 20847
law 20865
subst 20850 20846 20704 20864 20866
+ 20707 1
+ 51 12148
= 20868 20869
spec 20409 7290 20410
spec 20870 51 20871
subst 20845 20847 20705 20867 20872
s 20704
= 1 20844
+ 20704 0
s 20876
+ 20707 0
s 20878
= 20879 208
add0 20704
law 20881
refl 20877
law 20883
subst 20880 20876 20704 20882 20884
addS 20704 0
law 20886
subst 20845 20877 20874 20885 20887
refl 20843
law 20889
subst 20875 20843 20874 20888 20890
= 20238 208
= 4591 1
s 7290
= 1 20848
+ 7290 0
s 20896
+ 7292 0
s 20898
= 20899 208
add0 7290
law 20901
refl 20897
law 20903
subst 20900 20896 7290 20902 20904
addS 7290 0
law 20906
subst 20851 20897 20894 20905 20907
refl 20846
law 20909
subst 20895 20846 20894 20908 20910
= 4591 208
refl 20257
law 20913
subst 20912 18 7290 7320 20914
subst 20893 20894 20846 20911 20915
subst 20893 20846 20704 20864 20916
refl 20294
law 20918
subst 20892 20257 20704 20917 20919
subst 20842 20874 20843 20891 20920
subst 20842 20843 20705 20873 20921
refl 20295
law 20923
subst 20841 20294 20705 20922 20924
subst 20703 20706 20701 20840 20925
subst 20702 20295 20701 20926 20924
+ 721 425
+ 20711 20928
+ 19841 339
+ 20715 20930
= 20931 1
+ 721 20699
+ 20698 20933
+ 20714 19846
+ 19841 20724
= 20935 20936
* 142 430
+ 20938 8
+ 20938 1
+ 5 20940
= 20939 20941
all 20942
spec 34 20698 5592
spec 20943 721 20944
spec 20937 20699 20945
+ 425 20928
+ 20698 20947
+ 339 20930
+ 20714 20949
= 20950 20724
spec 20740 425 20741
refl 20948
law 20953
subst 20951 20947 20933 20952 20954
+ 20715 1
= 20956 20726
+ 20938 5
+ 20958 1
= 20959 20939
all 20960
spec 23 20698 5592
spec 20961 425 20962
spec 20957 20928 20963
subst 20932 20948 20934 20955 20964
subst 20932 20934 20701 20946 20965
+ 20711 20552
+ 20715 20513
= 20968 20956
= 20513 1
* 425 15530
* 339 20852
= 20972 1
+ 425 721
spec 14321 721 14322
+ 20744 17854
+ 20747 4564
= 20977 1
+ 425 17854
+ 339 4564
= 20980 2702
refl 20979
law 20982
subst 20981 17854 721 20796 20983
+ 1 4564
= 20977 20985
refl 20976
law 20987
subst 20986 20744 425 20817 20988
subst 20978 20979 20974 20984 20989
spec 20824 5 20825
subst 20973 20976 20974 20990 20991
subst 20973 20974 20928 20975 20992
= 20513 2747
= 183 1
= 16937 1
s 20214
+ 17 0
s 20998
= 20999 208
add0 5
law 21001
refl 20997
law 21003
subst 21000 20214 5 21002 21004
addS 5 0
law 21006
subst 20996 20997 6 21005 21007
subst 16938 15522 6 21008 16943
subst 20995 15522 15530 16941 21009
refl 20552
law 21011
subst 20994 6 15530 21010 21012
subst 20970 20971 20928 20993 21013
refl 20967
law 21015
subst 20969 20552 20928 21014 21016
+ 1 20513
= 20514 21018
= 20512 1
* 425 20852
* 339 20383
= 21022 1
+ 20744 20780
+ 20747 4550
= 21025 1
+ 425 20780
+ 339 4550
= 21028 2702
refl 21027
law 21030
subst 21029 20780 20698 20790 21031
= 21025 20794
refl 21024
law 21034
subst 21033 20744 425 20817 21035
subst 21026 21027 20760 21032 21036
spec 20824 17 20825
subst 21023 21024 20760 21037 21038
subst 21023 20760 20711 20765 21039
= 20512 2747
= 359 1
= 1 20418
= 20418 1
= 20425 208
add0 17
law 21046
refl 20999
law 21048
subst 21045 20998 17 21047 21049
addS 17 0
law 21051
subst 21044 20999 183 21050 21052
refl 16937
law 21054
subst 21043 16937 183 21053 21055
subst 21042 16937 20852 20858 21056
refl 20551
law 21058
subst 21041 183 20852 21057 21059
subst 21020 21021 20711 21040 21060
refl 20553
law 21062
subst 21019 20551 20711 21061 21063
subst 20694 20967 20929 21017 21064
subst 20694 20929 20701 20966 21065
subst 20694 20701 20295 20927 21066
mp 20693 20697 21067
mp 20519 20692 21068
mp 20341 20511 21069
mp 20304 20335 21070
mp 20274 20298 21071
imp 20243 20270
imp 20270 20243
imp 21074 89
imp 21073 21075
= 18251 339
imp 21077 89
imp 17033 21078
imp 21079 89
imp 21080 89
all 21081
imp 21082 89
imp 5613 21083
imp 21084 89
imp 7763 21085
imp 21086 89
= 18264 339
imp 21088 89
all 21089
imp 21090 89
imp 219 21091
imp 21091 219
imp 21093 89
imp 21092 21094
imp 21095 89
imp 21087 21096
imp 5613 21097
* 541 17
+ 21099 1
= 21100 430
imp 21101 89
imp 17077 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
imp 5686 21107
imp 21108 89
imp 7943 21109
imp 21110 89
* 541 5
+ 21112 1
= 21113 430
imp 21114 89
all 21115
imp 21116 89
imp 219 21117
imp 21117 219
imp 21119 89
imp 21118 21120
imp 21121 89
imp 21111 21122
imp 5686 21123
all 21124
= 2446 541
imp 21126 89
imp 2445 21127
imp 21128 89
imp 21129 89
all 21130
imp 21131 89
imp 529 21132
imp 21133 89
imp 536 21134
imp 21135 89
= 4460 541
imp 21137 89
all 21138
imp 21139 89
imp 219 21140
imp 21140 219
imp 21142 89
imp 21141 21143
imp 21144 89
imp 21136 21145
imp 529 21146
all 21147
all 21148
spec 4532 282 5592
spec 21149 425 21150
spec 21125 1 21151
spec 21098 20294 21152
mp 4537 21153 5592
mp 4590 21154 5592
mp 21073 5592 5592
intro 21156
intro 21157
mp 21076 21155 21158
intro 21159
dne 21160
mp 20243 21161 5592
mp 20270 21072 21162
mp 20263 20264 21163
intro 21164
mp 20244 20259 21165
intro 21166
intro 21167
intro 21168
intro 21169
intro 21170
gen 21171
gen 21172
gen 21173
gen 21174
gen 21175
gen 21176
gen 21177
mp 4607 20237 21178
intro 21179
all 2448
imp 21181 89
= 4460 964
imp 21183 89
all 21184
imp 21185 89
= 162 2476
imp 21187 89
all 21188
imp 21189 89
+ 2476 1
= 21191 5
imp 21192 89
all 21193
imp 21194 89
= 162 5
imp 21196 89
all 21197
imp 21198 89
imp 21195 21199
imp 21190 21200
= 4977 17
imp 21202 89
all 21203
imp 21204 89
= 4977 5
imp 21206 89
all 21207
imp 21208 89
imp 123 21209
imp 21205 21210
all 21211
spec 140 70 5592
spec 21212 69 21213
spec 21201 127 21214
= 162 2383
imp 21216 89
all 21217
imp 21218 89
imp 123 21219
imp 18328 21220
* 282 17
+ 21222 1
= 21223 2351
imp 21224 89
all 21225
imp 21226 89
imp 123 21227
imp 18375 21228
all 21229
+ 20780 1
= 21231 163
imp 21232 89
all 21233
imp 21234 89
imp 123 21235
imp 17836 21236
all 21237
all 21238
spec 172 17 5592
spec 21239 17 21240
spec 21230 1 21241
spec 21221 5 21242
mp 18609 21243 18644
mp 219 21244 5592
mp 21186 21215 21245
imp 2490 89
all 21247
imp 21248 89
imp 975 21249
imp 21250 89
imp 19042 21251
imp 21252 89
all 2488
imp 21254 89
imp 21253 21255
all 20669
imp 21257 89
imp 20678 21258
all 21259
spec 4495 127 5592
spec 21260 17 21261
spec 21256 5 21262
mp 2457 21263 5592
mp 21182 21246 21264
intro 21265
mp 4523 5592 21266
= 593 163
imp 21268 89
all 21269
imp 21270 89
= 1586 161
imp 21272 89
all 21273
imp 21274 89
imp 21199 19372
imp 21275 21276
spec 19381 70 19382
spec 21277 127 21278
* 127 183
+ 21280 1
= 21281 163
imp 21282 89
all 21283
imp 21284 89
= 593 21280
imp 21286 89
all 21287
imp 21288 89
* 142 359
= 1586 21290
imp 21291 89
all 21292
imp 21293 89
+ 21290 1
= 21295 5
imp 21296 89
all 21297
imp 21298 89
imp 21299 19372
imp 21294 21300
spec 19381 4509 19382
spec 21301 70 21302
* 142 6
= 1586 21304
imp 21305 89
all 21306
imp 21307 89
imp 21253 21308
imp 975 21309
spec 20685 17 20686
spec 21310 5 21311
mp 529 21312 5592
mp 2457 21313 5592
mp 21289 21303 21314
= 21295 2383
imp 21316 89
all 21317
imp 21318 89
imp 12590 21319
imp 18328 21320
spec 21230 6 21241
spec 21321 1 21322
mp 18609 21323 18644
imp 219 89
spec 515 5 19657
mp 21325 21326 5592
mp 201 21324 21327
mp 21285 21315 21328
mp 21271 21279 21329
mp 4522 21330 5592
mp 19363 19364 21331
intro 21332
dne 21333
intro 21334
mp 4524 21267 21335
intro 21336
intro 21337
intro 21338
gen 21339
gen 21340
gen 21341
gen 21342
mp 4533 21180 21343
intro 21344
mp 2463 5592 5592
intro 21346
intro 21347
mp 2465 5592 21348
intro 21349
dne 21350
mp 417 21351 5592
+ 5 964
s 21353
+ 21354 1
= 21355 21280
imp 21356 89
all 21357
imp 21358 89
= 593 21354
imp 21360 89
all 21361
imp 21362 89
+ 17 2476
s 21364
= 1586 21365
imp 21366 89
all 21367
imp 21368 89
+ 21365 1
= 21370 5
imp 21371 89
all 21372
imp 21373 89
imp 21374 19372
imp 21369 21375
+ 1 69
s 21377
spec 19381 21378 19382
spec 21376 4509 21379
= 359 21378
imp 20417 19372
spec 125 359 5592
spec 21382 21378 21383
= 450 208
= 1050 1
+ 1 1336
= 1 21353
= 21353 8
= 912 828
spec 66 17 5592
spec 21390 5 21391
refl 21377
law 21393
subst 21389 69 1336 21392 21394
subst 21388 21377 21387 21395 21394
+ 1336 1
+ 2604 1
+ 1 2604
= 21398 21399
spec 15 1336 5592
spec 21400 1 21401
= 1050 13
refl 2252
law 21404
subst 21403 69 1336 21392 21405
subst 21386 21397 21387 21402 21406
subst 21386 21387 21377 21396 21407
= 1 1050
subst 21409 2252 127 5592 21405
subst 7279 2252 21377 21408 21410
refl 359
law 21412
subst 21385 127 21377 21411 21413
mp 21381 21384 21414
mp 21363 21380 21415
+ 127 964
+ 21417 1
= 21418 21280
imp 21419 89
all 21420
imp 21421 89
= 21355 21417
imp 21423 89
all 21424
imp 21425 89
+ 142 2476
= 21370 21427
imp 21428 89
all 21429
imp 21430 89
+ 21427 1
= 21432 5
imp 21433 89
all 21434
imp 21435 89
imp 21436 21374
imp 21431 21437
+ 127 2804
s 21439
+ 21440 1
= 21441 17
imp 21442 89
all 21443
imp 21444 89
= 21441 5
imp 21446 89
all 21447
imp 21448 89
imp 123 21449
imp 21445 21450
all 21451
+ 17 69
spec 140 21378 5592
spec 21452 21453 21454
spec 21438 4509 21455
= 2446 964
imp 21457 89
all 21458
imp 21459 89
= 21370 15671
imp 21461 89
all 21462
imp 21463 89
imp 21195 21464
imp 2533 21465
+ 4591 1
= 21467 1067
imp 21468 89
all 21469
imp 21470 89
imp 123 21471
imp 2475 21472
all 21473
spec 4507 1 5592
spec 4506 17 21475
spec 21474 69 21476
spec 21466 69 21477
mp 1030 21478 5592
spec 107 69 5592
mp 21460 21479 21480
mp 21426 21456 21481
= 21453 4509
= 21417 1
imp 21484 21436
spec 125 21453 5592
spec 21485 4509 21486
+ 1336 17
= 1 21280
= 21280 1
* 17 15530
* 127 20852
= 21492 1
+ 17 1336
spec 7318 1336 7319
* 17 51
+ 21496 69
* 127 51
+ 21498 964
= 21499 1
= 21417 128
refl 21453
law 21502
subst 21501 69 1336 21392 21503
+ 1 964
= 21499 21505
spec 53 17 5592
refl 21497
law 21508
subst 21506 21496 17 21507 21509
subst 21500 21453 21494 21504 21510
* 127 334
+ 21498 912
= 21512 21513
* 142 8
+ 2383 1941
= 21515 21516
all 21517
spec 74 17 5592
spec 21518 51 21519
spec 21514 5 21520
subst 21493 21497 21494 21511 21521
subst 21493 21494 21488 21495 21522
= 21280 912
refl 4509
law 21525
subst 21524 6 15530 21010 21526
subst 21490 21491 21488 21523 21527
subst 21489 4509 21488 21528 21526
subst 21484 21494 21488 21495 21504
subst 21484 21488 4509 21529 21530
mp 21483 21487 21531
mp 21422 21482 21532
mp 21359 21416 21533
intro 21534
mp 2253 5592 5592
intro 21536
intro 21537
mp 2255 5592 21538
intro 21539
dne 21540
mp 2253 21535 21541
intro 21542
mp 1030 5592 5592
intro 21544
intro 21545
mp 2255 5592 21546
intro 21547
dne 21548
mp 1030 21543 21549
intro 21550
mp 2256 21551 5592
mp 21289 5592 21552
intro 21553
gen 21554
mp 2258 21352 21555
intro 21556
dne 21557
intro 21558
intro 21559
gen 21560
gen 21561
gen 21562
mp 4518 21345 21563
intro 21564
+ 450 17
+ 21566 1
= 21567 150
imp 21568 89
all 21569
imp 21570 89
= 4498 21566
imp 21572 89
all 21573
imp 21574 89
s 1726
+ 21576 1
+ 561 127
= 21577 21578
imp 21579 89
all 21580
imp 21581 89
+ 21578 1
= 21583 5
imp 21584 89
all 21585
imp 21586 89
= 21577 5
imp 21588 89
all 21589
imp 21590 89
imp 21587 21591
imp 21582 21592
+ 1436 1
= 21594 17
imp 21595 89
all 21596
imp 21597 89
= 21594 5
imp 21599 89
all 21600
imp 21601 89
imp 123 21602
imp 21598 21603
all 21604
+ 359 5
s 150
spec 140 21607 5592
spec 21605 21606 21608
spec 21593 25 21609
= 21607 21606
= 4497 1
imp 21612 21591
spec 125 21607 5592
spec 21613 21606 21614
= 1 21566
s 143
= 593 21617
spec 11 127 5592
spec 21618 5 21619
refl 21606
law 21621
subst 21616 21606 21607 21620 21622
mp 21611 21615 21623
mp 21575 21610 21624
= 21583 15671
imp 21626 89
all 21627
imp 21628 89
imp 136 21629
imp 5379 21630
+ 778 17
+ 21632 1
= 21633 1067
imp 21634 89
all 21635
imp 21636 89
imp 123 21637
imp 5889 21638
all 21639
= 20582 150
imp 21641 89
all 21642
imp 21643 89
imp 123 21644
imp 19987 21645
all 21646
all 21647
spec 159 359 5592
spec 21648 17 21649
spec 21640 5 21650
spec 21631 1 21651
mp 870 21652 5592
mp 123 21653 5592
mp 21571 21625 21654
intro 21655
intro 21656
gen 21657
gen 21658
gen 21659
gen 21660
mp 4508 21565 21661
intro 21662
imp 2279 89
all 21664
imp 423 3578
= 2286 282
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
imp 322 21671
imp 21672 89
imp 417 21673
imp 21674 89
imp 21666 21675
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
spec 2301 17 5592
spec 21680 5 21681
spec 2448 1 5592
= 21191 282
imp 21684 89
imp 2485 21685
imp 21686 89
imp 21687 89
all 21688
imp 21689 89
imp 975 21690
imp 21691 89
imp 1537 21692
imp 21693 89
imp 1536 3578
+ 1941 5
= 21696 282
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
imp 2445 21701
imp 21702 89
imp 975 21703
imp 21704 89
imp 21695 21705
imp 21706 89
imp 21707 2447
imp 21694 21708
= 21223 425
imp 21710 89
imp 4749 21711
imp 21712 89
imp 21713 89
all 21714
imp 21715 89
imp 1516 21716
imp 21717 89
imp 2185 21718
imp 21719 89
imp 2123 3675
+ 2002 5
= 21722 425
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
imp 2485 21727
imp 21728 89
imp 1516 21729
imp 21730 89
imp 21721 21731
imp 21732 89
imp 21733 2487
imp 21720 21734
all 21735
= 2446 339
imp 21737 89
imp 2445 21738
imp 21739 89
imp 21740 89
all 21741
imp 21742 89
imp 529 21743
imp 21744 89
imp 536 21745
imp 21746 89
imp 535 2975
= 2268 339
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
imp 1030 21753
imp 21754 89
imp 529 21755
imp 21756 89
imp 21748 21757
imp 21758 89
imp 21759 20668
imp 21747 21760
all 21761
all 21762
spec 2514 127 5592
spec 21763 17 21764
spec 21736 5 21765
spec 21709 1 21766
mp 2457 21767 5592
mp 2279 21768 5592
mp 2253 21683 21769
intro 21770
mp 21182 5592 21771
intro 21772
gen 21773
mp 21665 21682 21774
intro 21775
dne 21776
intro 21777
gen 21778
gen 21779
gen 21780
mp 4496 21663 21781
intro 21782
imp 2700 3578
+ 2167 5
= 21785 282
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
imp 4749 21790
imp 21791 89
imp 4894 21792
imp 21793 89
imp 21784 21794
imp 21795 89
imp 21796 89
all 21797
imp 423 3675
= 2286 425
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 322 21804
imp 21805 89
imp 417 21806
imp 21807 89
imp 21799 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
spec 2301 127 5592
spec 21813 142 21814
= 17 7280
* 2709 1538
= 184 21817
imp 21818 89
all 21819
imp 21820 89
imp 21821 1748
all 21822
all 21823
* 1538 430
s 21825
* 21826 5
s 21827
= 360 21828
imp 21829 89
all 21830
imp 21831 89
* 1 21828
+ 21833 127
= 17 21834
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
imp 21832 21839
imp 21840 89
imp 21841 89
imp 21824 21842
imp 21843 89
imp 21844 89
imp 262 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 5651 3439
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 2882 5978
imp 5131 21859
imp 21860 89
imp 21858 21861
imp 21862 89
imp 21863 89
imp 3426 21864
imp 21865 89
imp 21866 89
imp 5619 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 5951 21872
imp 5994 423
imp 21874 89
imp 21873 21875
imp 21876 89
imp 21877 89
imp 21853 21878
imp 21879 89
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
* 3097 1728
= 184 21886
imp 21887 89
all 21888
imp 21889 89
imp 21890 1748
all 21891
all 21892
* 1728 541
s 21894
* 21895 5
s 21896
= 360 21897
imp 21898 89
all 21899
imp 21900 89
* 1 21897
+ 21902 127
= 17 21903
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 21901 21908
imp 21909 89
imp 21910 89
imp 21893 21911
imp 21912 89
imp 21913 89
imp 262 21914
imp 21915 89
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
imp 21922 3465
imp 21923 89
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
spec 3474 1432 5592
spec 21930 282 21931
= 127 14942
imp 5967 3439
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 21938 21861
imp 21939 89
imp 21940 89
imp 3683 21941
imp 21942 89
imp 21943 89
imp 5952 21944
imp 21945 89
imp 21946 89
all 21947
imp 21948 89
imp 5951 21949
imp 21950 5996
imp 21951 89
imp 21952 89
imp 3674 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
imp 21922 5323
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
imp 5703 3439
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
imp 21968 5210
imp 21969 89
imp 21970 89
imp 3426 21971
imp 21972 89
imp 21973 89
imp 5687 21974
imp 21975 89
imp 21976 89
all 21977
imp 21978 89
imp 5142 21979
imp 21980 6126
imp 21981 89
imp 21982 89
imp 5244 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 15191
imp 21963 21989
* 3126 2709
= 184 21991
imp 21992 89
all 21993
imp 21994 89
imp 21995 1748
all 21996
all 21997
s 21817
* 21999 5
s 22000
= 360 22001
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
imp 21998 22015
imp 22016 89
imp 22017 89
imp 262 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 12355
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
imp 5790 3439
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
imp 22036 12254
imp 22037 89
imp 22038 89
imp 3426 22039
imp 22040 89
imp 22041 89
imp 5755 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
imp 6253 22047
imp 22048 6282
imp 22049 89
imp 22050 89
imp 5127 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
imp 22056 15048
imp 22031 22057
all 22058
* 3089 430
= 184 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 1748
all 22065
all 22066
* 3097 425
s 22068
* 22069 5
s 22070
= 360 22071
imp 22072 89
all 22073
imp 22074 89
* 1 22071
+ 22076 127
= 17 22077
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 22075 22082
imp 22083 89
imp 22084 89
imp 22067 22085
imp 22086 89
imp 22087 89
imp 262 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
imp 22096 12528
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 6418 3439
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
imp 22106 12427
imp 22107 89
imp 22108 89
imp 3426 22109
imp 22110 89
imp 22111 89
imp 6388 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
imp 6382 22117
imp 22118 6451
imp 22119 89
imp 22120 89
imp 1828 22121
imp 22122 89
imp 22123 89
all 22124
imp 22125 89
imp 22126 4451
imp 22101 22127
all 22128
all 22129
spec 4457 425 5592
mp 2699 22131 5592
spec 22130 142 22132
spec 22059 1 22133
spec 21990 17 22134
mp 21883 22135 5592
mp 21958 22136 5592
+ 21817 339
= 184 22138
imp 22139 89
all 22140
imp 22141 89
imp 22142 1748
all 22143
all 22144
+ 21825 282
s 22146
* 22147 5
s 22148
= 360 22149
imp 22150 89
all 22151
imp 22152 89
* 1 22149
+ 22154 127
= 17 22155
imp 22156 89
all 22157
imp 22158 89
imp 22159 89
imp 22153 22160
imp 22161 89
imp 22162 89
imp 22145 22163
imp 22164 89
imp 22165 89
imp 262 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
imp 5618 2700
imp 1732 5637
all 22176
all 22177
imp 22178 5181
imp 22179 89
imp 22180 89
imp 262 22181
imp 22182 89
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 3439
imp 22190 89
imp 22191 89
all 22192
imp 22193 89
imp 22194 21861
imp 22195 89
imp 22196 89
imp 5149 22197
imp 22198 89
imp 22199 89
imp 22175 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 5951 22205
imp 5994 2123
imp 22207 89
imp 22206 22208
imp 22209 89
imp 22210 89
imp 22174 22211
imp 22212 89
imp 22213 89
all 22214
imp 22215 89
+ 21886 430
= 184 22217
imp 22218 89
all 22219
imp 22220 89
imp 22221 1748
all 22222
all 22223
+ 21894 425
s 22225
* 22226 5
s 22227
= 360 22228
imp 22229 89
all 22230
imp 22231 89
* 1 22228
+ 22233 127
= 17 22234
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
imp 22232 22239
imp 22240 89
imp 22241 89
imp 22224 22242
imp 22243 89
imp 22244 89
imp 262 22245
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
imp 22250 89
all 22251
imp 22252 89
imp 5147 4544
imp 5097 5165
all 22255
all 22256
imp 22257 5116
imp 22258 89
imp 22259 89
imp 262 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
imp 22268 3439
imp 22269 89
imp 22270 89
all 22271
imp 22272 89
imp 22273 5210
imp 22274 89
imp 22275 89
imp 10487 22276
imp 22277 89
imp 22278 89
imp 22254 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
imp 5142 22284
imp 5223 2700
imp 22286 89
imp 22285 22287
imp 22288 89
imp 22289 89
imp 22253 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 21922 21983
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 7279
imp 22295 22301
+ 21991 541
= 184 22303
imp 22304 89
all 22305
imp 22306 89
imp 22307 1748
all 22308
all 22309
s 22138
* 22311 5
s 22312
= 360 22313
imp 22314 89
all 22315
imp 22316 89
* 1 22313
+ 22318 127
= 17 22319
imp 22320 89
all 22321
imp 22322 89
imp 22323 89
imp 22317 22324
imp 22325 89
imp 22326 89
imp 22310 22327
imp 22328 89
imp 22329 89
imp 262 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22338 12355
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22026 22051
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
imp 22348 119
imp 22343 22349
all 22350
* 3089 3097
+ 22352 430
= 184 22353
imp 22354 89
all 22355
imp 22356 89
imp 22357 1748
all 22358
all 22359
+ 21886 425
s 22361
* 22362 5
s 22363
= 360 22364
imp 22365 89
all 22366
imp 22367 89
* 1 22364
+ 22369 127
= 17 22370
imp 22371 89
all 22372
imp 22373 89
imp 22374 89
imp 22368 22375
imp 22376 89
imp 22377 89
imp 22360 22378
imp 22379 89
imp 22380 89
imp 262 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
imp 22389 12528
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
= 184 22352
imp 22395 89
all 22396
imp 22397 89
imp 22398 1748
all 22399
all 22400
s 21886
* 22402 5
s 22403
= 360 22404
imp 22405 89
all 22406
imp 22407 89
* 1 22404
+ 22409 127
= 17 22410
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
imp 22408 22415
imp 22416 89
imp 22417 89
imp 22401 22418
imp 22419 89
imp 22420 89
imp 262 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
imp 22429 22121
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 22434 119
imp 22394 22435
all 22436
all 22437
imp 4549 22438
* 5760 541
+ 22440 430
= 184 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 1748
all 22446
all 22447
* 3126 339
+ 22449 425
s 22450
* 22451 5
s 22452
= 360 22453
imp 22454 89
all 22455
imp 22456 89
* 1 22453
+ 22458 127
= 17 22459
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
imp 22457 22464
imp 22465 89
imp 22466 89
imp 22448 22467
imp 22468 89
imp 22469 89
imp 262 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22478 16542
imp 22479 89
imp 22480 89
all 22481
imp 22482 89
= 184 22440
imp 22484 89
all 22485
imp 22486 89
imp 22487 1748
all 22488
all 22489
s 22449
* 22491 5
s 22492
= 360 22493
imp 22494 89
all 22495
imp 22496 89
* 1 22493
+ 22498 127
= 17 22499
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
imp 22497 22504
imp 22505 89
imp 22506 89
imp 22490 22507
imp 22508 89
imp 22509 89
imp 262 22510
imp 22511 89
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
imp 22518 12667
imp 22519 89
imp 22520 89
all 22521
imp 22522 89
imp 22523 119
imp 22483 22524
all 22525
all 22526
imp 17033 22527
all 22528
spec 4008 425 5592
spec 22529 142 22530
spec 22439 5 22531
+ 2747 17
= 22533 425
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
imp 540 22538
= 5 282
imp 4544 22540
imp 22539 89
imp 4537 22542
imp 22543 89
imp 22541 22544
mp 22543 5592 5592
intro 22546
intro 22547
mp 22545 5592 22548
intro 22549
dne 22550
spec 14506 425 14507
mp 14504 22552 18310
mp 2688 5592 5592
intro 22554
intro 22555
mp 2698 5592 22556
intro 22557
dne 22558
mp 2688 22553 22559
mp 4537 22551 22560
mp 540 5592 5592
intro 22562
intro 22563
mp 22539 22561 22564
intro 22565
dne 22566
mp 540 22532 22567
spec 22351 127 22568
spec 22302 1 22569
imp 1895 22290
imp 22571 89
imp 22572 89
all 22573
imp 22574 89
+ 4899 5
+ 16973 17
= 1 22577
imp 22545 89
imp 5620 2975
+ 5860 5
= 22581 339
imp 22582 89
all 22583
imp 22584 89
imp 22585 89
imp 4549 22586
imp 22587 89
imp 5613 22588
imp 22589 89
imp 22580 22590
imp 22591 89
imp 22592 16975
imp 17046 22593
imp 5688 2693
+ 5973 5
= 22596 430
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
imp 17033 22601
imp 22602 89
imp 5686 22603
imp 22604 89
imp 22595 22605
imp 22606 89
imp 22607 21088
imp 21111 22608
all 22609
imp 535 5945
= 2268 541
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 1030 22616
imp 22617 89
imp 529 22618
imp 22619 89
imp 22611 22620
imp 22621 89
= 2252 430
imp 22622 22623
imp 21136 22624
all 22625
all 22626
spec 2514 282 5592
spec 22627 425 22628
spec 22610 142 22629
spec 22594 5 22630
mp 16985 22631 5592
mp 22579 22632 5592
refl 22576
law 22634
subst 22578 22576 282 22633 22635
subst 22575 282 22576 22636 5592
mp 22216 22570 22637
mp 21883 22638 5592
subst 7279 1 14942 22137 22639
mp 21933 5592 22640
intro 22641
gen 22642
mp 21885 21932 22643
intro 22644
dne 22645
mp 21816 5592 22646
intro 22647
gen 22648
mp 21798 21815 22649
intro 22650
dne 22651
intro 22652
intro 22653
gen 22654
gen 22655
intro 22656
intro 22657
gen 22658
gen 22659
gen 22660
mp 4490 21783 22661
intro 22662
* 541 1787
= 184 22664
imp 22665 89
all 22666
imp 22667 89
imp 22668 1748
all 22669
all 22670
* 339 778
s 22672
* 22673 5
s 22674
= 360 22675
imp 22676 89
all 22677
imp 22678 89
* 1 22675
+ 22680 127
= 17 22681
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 22679 22686
imp 22687 89
imp 22688 89
imp 22671 22689
imp 22690 89
imp 22691 89
imp 262 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
imp 22697 89
all 22698
imp 22699 89
imp 22700 3786
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 19875 1748
all 22706
all 22707
= 360 19884
imp 22709 89
all 22710
imp 22711 89
+ 19889 127
= 17 22713
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 22712 22718
imp 22719 89
imp 22720 89
imp 22708 22721
imp 22722 89
imp 22723 89
imp 262 22724
imp 22725 89
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
imp 22732 4445
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
+ 1 183
= 5 22738
imp 22737 22739
imp 22705 22740
all 22741
all 22742
imp 4455 22743
all 22744
* 430 0
= 184 22746
imp 22747 89
all 22748
imp 22749 89
imp 22750 1748
all 22751
all 22752
* 425 0
s 22754
* 22755 5
s 22756
= 360 22757
imp 22758 89
all 22759
imp 22760 89
* 1 22757
+ 22762 127
= 17 22763
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
imp 22761 22768
imp 22769 89
imp 22770 89
imp 22753 22771
imp 22772 89
imp 22773 89
imp 262 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
imp 22782 3612
imp 22783 89
imp 22784 89
all 22785
imp 22786 89
imp 3019 3639
imp 22788 89
imp 22789 89
all 22790
imp 22791 89
= 5 19077
imp 22792 22793
imp 22787 22794
all 22795
all 22796
ind 4455
= 1 20214
refl 19077
law 22800
subst 22799 19077 1 20221 22801
imp 3019 3612
imp 22803 89
imp 22804 89
all 22805
imp 22806 89
imp 3019 3723
imp 22808 89
imp 22809 89
all 22810
imp 22811 89
imp 3019 4445
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 2491
imp 22812 22818
imp 3019 3936
imp 22820 89
imp 22821 89
all 22822
imp 22823 89
imp 3019 3996
imp 22825 89
imp 22826 89
all 22827
imp 22828 89
imp 22829 119
imp 22824 22830
all 22831
imp 22792 119
imp 22807 22833
all 22834
all 22835
spec 3649 0 5592
spec 22836 17 22837
spec 22832 5 22838
spec 22819 1 22839
imp 1895 3723
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
mul0 17
law 22846
subst 22845 18994 0 22847 5592
mp 22807 22840 22848
mp 22792 22849 5592
subst 2491 1 19077 22802 22850
intro 22851
intro 22852
gen 22853
gen 22854
mp 22797 22798 22855
imp 4001 89
all 22857
* 1728 1538
= 184 22859
imp 22860 89
all 22861
imp 22862 89
imp 22863 1748
all 22864
all 22865
s 4367
* 22867 5
s 22868
= 360 22869
imp 22870 89
all 22871
imp 22872 89
* 1 22869
+ 22874 127
= 17 22875
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
imp 22873 22880
imp 22881 89
imp 22882 89
imp 22866 22883
imp 22884 89
imp 22885 89
imp 262 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 22894 3465
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
spec 3474 964 5592
spec 22902 127 22903
+ 5 359
= 17 22905
imp 4801 3439
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22911 6775
imp 22912 89
imp 22913 89
imp 3426 22914
imp 22915 89
imp 22916 89
imp 4767 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 2699 22922
imp 5881 423
imp 22924 89
imp 22923 22925
imp 22926 89
imp 22927 89
imp 3674 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 5244 3465
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
spec 3474 127 5592
spec 22943 142 22944
+ 17 450
= 127 22946
= 778 0
imp 22948 423
= 64 2015
imp 22950 89
imp 4837 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 22948 89
imp 22957 5865
imp 4771 22958
imp 22959 89
imp 22956 22960
imp 22961 89
imp 22962 89
imp 22949 22963
imp 22964 89
imp 22965 89
imp 4823 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
imp 2699 22971
imp 22972 6678
imp 22973 89
imp 22974 89
all 22975
= 2015 0
imp 22977 423
= 64 1787
imp 22979 89
imp 827 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
imp 22977 89
imp 22986 1659
imp 413 22987
imp 22988 89
imp 22985 22989
imp 22990 89
imp 22991 89
imp 22978 22992
imp 22993 89
imp 22994 89
imp 884 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 1645 23000
imp 23001 1677
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
spec 1969 450 5592
spec 23006 282 23007
+ 127 561
= 142 23009
= 282 1
+ 25 51
+ 13 51
+ 142 778
= 23013 23014
imp 18031 3439
imp 23016 89
imp 23017 89
all 23018
imp 23019 89
imp 23020 21861
imp 23021 89
imp 23022 89
imp 3586 23023
imp 23024 89
imp 23025 89
imp 18329 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
imp 5951 23031
imp 5994 535
imp 23033 89
imp 23032 23034
imp 23035 89
imp 23036 89
imp 5244 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
* 2709 1728
= 184 23043
imp 23044 89
all 23045
imp 23046 89
imp 23047 1748
all 23048
all 23049
s 3875
* 23051 5
s 23052
= 360 23053
imp 23054 89
all 23055
imp 23056 89
* 1 23053
+ 23058 127
= 17 23059
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
imp 23057 23064
imp 23065 89
imp 23066 89
imp 23050 23067
imp 23068 89
imp 23069 89
imp 262 23070
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
imp 23078 21953
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
* 3097 2709
= 184 23084
imp 23085 89
all 23086
imp 23087 89
imp 23088 1748
all 23089
all 23090
s 22859
* 23092 5
s 23093
= 360 23094
imp 23095 89
all 23096
imp 23097 89
* 1 23094
+ 23099 127
= 17 23100
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
imp 23098 23105
imp 23106 89
imp 23107 89
imp 23091 23108
imp 23109 89
imp 23110 89
imp 262 23111
imp 23112 89
imp 23113 89
all 23114
imp 23115 89
imp 23116 89
all 23117
imp 23118 89
imp 23119 5228
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 5127 21983
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
= 127 15047
imp 23129 23130
imp 23124 23131
* 3126 3097
= 184 23133
imp 23134 89
all 23135
imp 23136 89
imp 23137 1748
all 23138
all 23139
s 23043
* 23141 5
s 23142
= 360 23143
imp 23144 89
all 23145
imp 23146 89
* 1 23143
+ 23148 127
= 17 23149
imp 23150 89
all 23151
imp 23152 89
imp 23153 89
imp 23147 23154
imp 23155 89
imp 23156 89
imp 23140 23157
imp 23158 89
imp 23159 89
imp 262 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
imp 23168 12355
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
imp 8695 22051
imp 23174 89
imp 23175 89
all 23176
imp 23177 89
= 5 13040
imp 23178 23179
imp 23173 23180
all 23181
spec 23182 17 5592
spec 23132 5 23183
mp 23083 23184 5592
mp 23042 23185 5592
subst 2266 17 15602 23186 18538
+ 17 425
+ 23188 5
+ 23189 51
+ 1 778
= 23190 23191
imp 19991 1748
all 23193
all 23194
= 360 19997
imp 23196 89
all 23197
imp 23198 89
+ 20002 127
= 17 23200
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 23199 23205
imp 23206 89
imp 23207 89
imp 23195 23208
imp 23209 89
imp 23210 89
imp 262 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
imp 23219 22211
imp 23220 89
imp 23221 89
all 23222
imp 23223 89
imp 5127 5281
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
= 184 3134
imp 23230 89
all 23231
imp 23232 89
imp 23233 1748
all 23234
all 23235
s 3729
* 23237 5
s 23238
= 360 23239
imp 23240 89
all 23241
imp 23242 89
* 1 23239
+ 23244 127
= 17 23245
imp 23246 89
all 23247
imp 23248 89
imp 23249 89
imp 23243 23250
imp 23251 89
imp 23252 89
imp 23236 23253
imp 23254 89
imp 23255 89
imp 262 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 22290
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
imp 17118 22980
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
imp 22986 5978
imp 5131 23275
imp 23276 89
imp 23274 23277
imp 23278 89
imp 23279 89
imp 22978 23280
imp 23281 89
imp 23282 89
imp 17104 23283
imp 23284 89
imp 23285 89
all 23286
imp 23287 89
imp 5951 23288
imp 5994 206
imp 23290 89
imp 23289 23291
imp 23292 89
= 142 25
imp 23293 23294
imp 23269 23295
imp 23229 23296
imp 8695 12271
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
= 184 3098
imp 23303 89
all 23304
imp 23305 89
imp 23306 1748
all 23307
all 23308
s 3267
* 23310 5
s 23311
= 360 23312
imp 23313 89
all 23314
imp 23315 89
* 1 23312
+ 23317 127
= 17 23318
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
imp 23316 23323
imp 23324 89
imp 23325 89
imp 23309 23326
imp 23327 89
imp 23328 89
imp 262 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 23337 12355
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
= 1787 0
imp 23343 423
= 64 1752
imp 23345 89
imp 17185 23346
imp 23347 89
imp 23348 89
all 23349
imp 23350 89
imp 23343 89
imp 23352 5207
imp 5201 23353
imp 23354 89
imp 23351 23355
imp 23356 89
imp 23357 89
imp 23344 23358
imp 23359 89
imp 23360 89
imp 17171 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 5142 23366
imp 5223 206
imp 23368 89
imp 23367 23369
imp 23370 89
= 5 128
imp 23371 23372
imp 23342 23373
imp 23302 23374
all 23375
imp 10568 12486
imp 23377 89
imp 23378 89
all 23379
imp 23380 89
= 184 6020
imp 23382 89
all 23383
imp 23384 89
imp 23385 1748
all 23386
all 23387
s 3134
* 23389 5
s 23390
= 360 23391
imp 23392 89
all 23393
imp 23394 89
* 1 23391
+ 23396 127
= 17 23397
imp 23398 89
all 23399
imp 23400 89
imp 23401 89
imp 23395 23402
imp 23403 89
imp 23404 89
imp 23388 23405
imp 23406 89
imp 23407 89
imp 262 23408
imp 23409 89
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
all 23414
imp 23415 89
imp 23416 12528
imp 23417 89
imp 23418 89
all 23419
imp 23420 89
= 1752 0
imp 23422 423
= 64 3729
imp 23424 89
imp 17233 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 23422 89
imp 23431 6264
imp 5759 23432
imp 23433 89
imp 23430 23434
imp 23435 89
imp 23436 89
imp 23423 23437
imp 23438 89
imp 23439 89
imp 17219 23440
imp 23441 89
imp 23442 89
all 23443
imp 23444 89
imp 6253 23445
imp 6280 206
imp 23447 89
imp 23446 23448
imp 23449 89
imp 23450 3821
imp 23421 23451
imp 23381 23452
all 23453
all 23454
imp 10807 3723
imp 23456 89
imp 23457 89
all 23458
imp 23459 89
= 184 6167
imp 23461 89
all 23462
imp 23463 89
imp 23464 1748
all 23465
all 23466
s 3098
* 23468 5
s 23469
= 360 23470
imp 23471 89
all 23472
imp 23473 89
* 1 23470
+ 23475 127
= 17 23476
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
imp 23474 23481
imp 23482 89
imp 23483 89
imp 23467 23484
imp 23485 89
imp 23486 89
imp 262 23487
imp 23488 89
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
imp 23495 3786
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
= 3729 0
imp 23501 423
= 64 3267
imp 23503 89
imp 1999 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
imp 23501 89
imp 23510 2007
imp 1529 23511
imp 23512 89
imp 23509 23513
imp 23514 89
imp 23515 89
imp 23502 23516
imp 23517 89
imp 23518 89
imp 3495 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 3584 23524
imp 23525 3818
imp 23526 89
imp 23527 3821
imp 23500 23528
imp 23460 23529
all 23530
all 23531
all 23532
spec 3828 282 5592
spec 23533 425 23534
spec 23455 5 23535
spec 23376 127 23536
spec 23297 1 23537
mp 23042 23538 5592
mp 23224 23539 5592
mp 22974 23540 5592
subst 3578 127 8 23541 10243
= 23190 1
+ 1 15602
+ 51 23544
+ 8 561
+ 18 778
= 1 23547
= 23547 1
+ 13 20385
+ 7290 14317
= 23551 1
+ 1 15603
spec 15752 15602 15754
+ 5 20385
+ 1 23555
+ 17 14317
+ 5 23557
= 23558 8
spec 15556 282 15557
refl 23556
law 23561
subst 23559 23555 15603 23560 23562
= 15840 31
spec 22 5 15783
spec 23564 20385 23565
subst 23552 23556 23553 23563 23566
subst 23552 23553 23545 23554 23567
+ 13 561
+ 7290 778
= 23570 15840
= 778 1
= 2117 15047
spec 15 282 5592
spec 23573 51 23574
= 1 14320
= 14320 1
= 14328 208
add0 282
law 23579
refl 20450
law 23581
subst 23578 20449 282 23580 23582
addS 282 0
law 23584
subst 23577 20450 561 23583 23585
refl 15800
law 23587
subst 23576 15800 561 23586 23588
subst 23572 15800 20385 23575 23589
refl 23569
law 23591
subst 23571 561 20385 23590 23592
= 23547 23191
spec 16939 1 16940
refl 23546
law 23596
subst 23594 8 13 23595 23597
subst 23549 23569 23550 23593 23598
subst 23549 23550 23545 23568 23599
subst 23548 23546 23545 23600 23597
+ 23544 51
+ 5 23188
+ 23603 51
= 23604 1
+ 15602 51
+ 1 23606
+ 23188 51
+ 5 23608
= 23609 8
= 23608 1
+ 5 15800
+ 17 14320
= 23613 25
refl 23612
law 23615
subst 23614 15800 20385 23575 23616
+ 23188 1
+ 17 2117
= 23618 23619
spec 7335 282 7336
spec 23620 51 23621
subst 23611 23612 23555 23617 23622
subst 23611 23555 15603 23560 23623
refl 23607
law 23625
subst 23610 23606 15603 23624 23626
+ 23603 1
+ 5 23618
= 23628 23629
spec 22 15602 15783
spec 23630 51 23631
subst 23605 23607 23553 23627 23632
subst 23605 23553 23545 23554 23633
= 23190 4233
+ 15602 1
= 23189 1
+ 5 15033
spec 32 282 15549
+ 17 17772
= 23640 25
spec 23573 1 23574
refl 15612
law 23643
subst 23641 1530 15033 23642 23644
spec 23620 1 23621
subst 23637 15612 23638 23645 23646
subst 23637 23638 23544 23639 23647
+ 23636 51
refl 23649
law 23650
subst 23635 23636 23544 23648 23651
subst 23543 23602 23545 23634 23652
subst 23543 23545 23546 23601 23653
subst 23192 8 127 23542 23654
subst 23015 15602 17 23187 23655
* 2709 3267
= 184 23657
imp 23658 89
all 23659
imp 23660 89
imp 23661 1748
all 23662
all 23663
s 4243
* 23665 5
s 23666
= 360 23667
imp 23668 89
all 23669
imp 23670 89
* 1 23667
+ 23672 127
= 17 23673
imp 23674 89
all 23675
imp 23676 89
imp 23677 89
imp 23671 23678
imp 23679 89
imp 23680 89
imp 23664 23681
imp 23682 89
imp 23683 89
imp 262 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 5618 4544
imp 18141 3439
imp 23694 89
imp 23695 89
all 23696
imp 23697 89
imp 23698 21861
imp 23699 89
imp 23700 89
imp 10487 23701
imp 23702 89
imp 23703 89
imp 23693 23704
imp 23705 89
imp 23706 89
all 23707
imp 23708 89
imp 5951 23709
imp 5994 2700
imp 23711 89
imp 23710 23712
imp 23713 89
imp 23714 89
imp 23692 23715
imp 23716 89
imp 23717 89
all 23718
imp 23719 89
* 3097 3134
= 184 23721
imp 23722 89
all 23723
imp 23724 89
imp 23725 1748
all 23726
all 23727
* 1728 3729
s 23729
* 23730 5
s 23731
= 360 23732
imp 23733 89
all 23734
imp 23735 89
* 1 23732
+ 23737 127
= 17 23738
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
imp 23736 23743
imp 23744 89
imp 23745 89
imp 23728 23746
imp 23747 89
imp 23748 89
imp 262 23749
imp 23750 89
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
all 23755
imp 23756 89
imp 5147 5620
imp 3263 5165
all 23759
all 23760
imp 23761 8684
imp 23762 89
imp 23763 89
imp 262 23764
imp 23765 89
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
all 23770
imp 23771 89
imp 23772 3439
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 23777 5210
imp 23778 89
imp 23779 89
imp 10697 23780
imp 23781 89
imp 23782 89
imp 23758 23783
imp 23784 89
imp 23785 89
all 23786
imp 23787 89
imp 5142 23788
imp 5223 4544
imp 23790 89
imp 23789 23791
imp 23792 89
imp 23793 89
imp 23757 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
+ 128 51
= 282 23800
imp 23293 23801
imp 23124 23802
imp 23799 23803
* 3126 3098
= 184 23805
imp 23806 89
all 23807
imp 23808 89
imp 23809 1748
all 23810
all 23811
s 23657
* 23813 5
s 23814
= 360 23815
imp 23816 89
all 23817
imp 23818 89
* 1 23815
+ 23820 127
= 17 23821
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
imp 23819 23826
imp 23827 89
imp 23828 89
imp 23812 23829
imp 23830 89
imp 23831 89
imp 262 23832
imp 23833 89
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 5754 5688
imp 3130 5776
all 23842
all 23843
imp 23844 10301
imp 23845 89
imp 23846 89
imp 262 23847
imp 23848 89
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 23855 3439
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 12254
imp 23861 89
imp 23862 89
imp 10922 23863
imp 23864 89
imp 23865 89
imp 23841 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 6253 23871
imp 6280 5620
imp 23873 89
imp 23872 23874
imp 23875 89
imp 23876 89
imp 23840 23877
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
= 425 4356
imp 23371 23883
imp 23173 23884
imp 23882 23885
all 23886
* 3089 6020
= 184 23888
imp 23889 89
all 23890
imp 23891 89
imp 23892 1748
all 23893
all 23894
s 23721
* 23896 5
s 23897
= 360 23898
imp 23899 89
all 23900
imp 23901 89
* 1 23898
+ 23903 127
= 17 23904
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 23902 23909
imp 23910 89
imp 23911 89
imp 23895 23912
imp 23913 89
imp 23914 89
imp 262 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
imp 23923 12486
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
* 3089 3126
= 184 23929
imp 23930 89
all 23931
imp 23932 89
imp 23933 1748
all 23934
all 23935
s 23084
* 23937 5
s 23938
= 360 23939
imp 23940 89
all 23941
imp 23942 89
* 1 23939
+ 23944 127
= 17 23945
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
imp 23943 23950
imp 23951 89
imp 23952 89
imp 23936 23953
imp 23954 89
imp 23955 89
imp 262 23956
imp 23957 89
imp 23958 89
all 23959
imp 23960 89
imp 23961 89
all 23962
imp 23963 89
imp 23964 12528
imp 23965 89
imp 23966 89
all 23967
imp 23968 89
imp 23450 4357
imp 23969 23970
imp 23928 23971
all 23972
all 23973
* 5760 1752
= 184 23975
imp 23976 89
all 23977
imp 23978 89
imp 23979 1748
all 23980
all 23981
* 3126 2015
s 23983
* 23984 5
s 23985
= 360 23986
imp 23987 89
all 23988
imp 23989 89
* 1 23986
+ 23991 127
= 17 23992
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
imp 23990 23997
imp 23998 89
imp 23999 89
imp 23982 24000
imp 24001 89
imp 24002 89
imp 262 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 24011 16500
imp 24012 89
imp 24013 89
all 24014
imp 24015 89
imp 22518 16542
imp 24017 89
imp 24018 89
all 24019
imp 24020 89
imp 6899 4330
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 4336 6433
imp 6427 24027
imp 24028 89
imp 24026 24029
imp 24030 89
imp 24031 89
imp 4328 24032
imp 24033 89
imp 24034 89
imp 6885 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
imp 6382 24040
imp 24041 6921
imp 24042 89
imp 24043 4357
imp 24021 24044
imp 24016 24045
all 24046
all 24047
all 24048
imp 5951 24049
spec 4365 425 5592
spec 24050 282 24051
mp 2699 24052 5592
spec 23974 142 24053
spec 23887 17 24054
spec 23804 1 24055
mp 23720 24056 5592
mp 23083 24057 5592
mp 22974 24058 5592
subst 23011 23012 23009 23656 24059
mp 23010 5592 24060
intro 24061
gen 24062
mp 22976 23008 24063
intro 24064
dne 24065
mp 22947 5592 24066
intro 24067
gen 24068
mp 22935 22945 24069
intro 24070
dne 24071
mp 22906 5592 24072
intro 24073
gen 24074
mp 22858 22904 24075
intro 24076
dne 24077
intro 24078
intro 24079
gen 24080
gen 24081
intro 24082
gen 24083
mp 22745 22856 24084
intro 24085
gen 24086
mp 4458 22663 24087
intro 24088
= 282 208
imp 24090 89
all 24091
spec 953 142 5592
mp 1529 5592 5592
intro 24094
intro 24095
mp 3680 5592 24096
intro 24097
dne 24098
mp 1529 19488 24099
mp 1516 24093 24100
+ 18 51
= 127 24102
+ 23043 339
= 184 24104
imp 24105 89
all 24106
imp 24107 89
imp 24108 1748
all 24109
all 24110
+ 3875 282
s 24112
* 24113 5
s 24114
= 360 24115
imp 24116 89
all 24117
imp 24118 89
* 1 24115
+ 24120 127
= 17 24121
imp 24122 89
all 24123
imp 24124 89
imp 24125 89
imp 24119 24126
imp 24127 89
imp 24128 89
imp 24111 24129
imp 24130 89
imp 24131 89
imp 262 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 24140 21878
imp 24141 89
imp 24142 89
all 24143
imp 24144 89
imp 24145 89
all 24146
+ 23084 430
= 184 24148
imp 24149 89
all 24150
imp 24151 89
imp 24152 1748
all 24153
all 24154
+ 22859 425
s 24156
* 24157 5
s 24158
= 360 24159
imp 24160 89
all 24161
imp 24162 89
* 1 24159
+ 24164 127
= 17 24165
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
imp 24163 24170
imp 24171 89
imp 24172 89
imp 24155 24173
imp 24174 89
imp 24175 89
imp 262 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
imp 24181 89
all 24182
imp 24183 89
imp 24184 3465
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
spec 3474 4750 5592
spec 24192 282 24193
+ 2801 51
= 142 24195
= 4251 0
imp 24197 423
= 64 22664
imp 24199 89
imp 17118 24200
imp 24201 89
imp 24202 89
all 24203
imp 24204 89
imp 24197 89
imp 24206 5978
imp 5131 24207
imp 24208 89
imp 24205 24209
imp 24210 89
imp 24211 89
imp 24198 24212
imp 24213 89
imp 24214 89
imp 17104 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 5951 24220
imp 24221 23291
imp 24222 89
imp 24223 89
all 24224
= 22664 0
imp 24226 423
= 64 4243
imp 24228 89
imp 827 24229
imp 24230 89
imp 24231 89
all 24232
imp 24233 89
imp 24226 89
imp 24235 1659
imp 413 24236
imp 24237 89
imp 24234 24238
imp 24239 89
imp 24240 89
imp 24227 24241
imp 24242 89
imp 24243 89
imp 884 24244
imp 24245 89
imp 24246 89
all 24247
imp 24248 89
imp 1645 24249
imp 24250 1677
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
* 425 561
spec 1969 24256 5592
spec 24255 425 24257
+ 7243 51
= 282 24259
+ 4538 51
= 13 24261
imp 23119 22290
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
imp 24184 5323
imp 24268 89
imp 24269 89
all 24270
imp 24271 89
+ 23133 541
= 184 24273
imp 24274 89
all 24275
imp 24276 89
imp 24277 1748
all 24278
all 24279
s 24104
* 24281 5
s 24282
= 360 24283
imp 24284 89
all 24285
imp 24286 89
* 1 24283
+ 24288 127
= 17 24289
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
imp 24287 24294
imp 24295 89
imp 24296 89
imp 24280 24297
imp 24298 89
imp 24299 89
imp 262 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
imp 24308 12313
imp 24309 89
imp 24310 89
all 24311
imp 24312 89
imp 23168 22051
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 24318 2491
imp 24313 24319
+ 23929 1538
= 184 24321
imp 24322 89
all 24323
imp 24324 89
imp 24325 1748
all 24326
all 24327
s 24148
* 24329 5
s 24330
= 360 24331
imp 24332 89
all 24333
imp 24334 89
* 1 24331
+ 24336 127
= 17 24337
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
imp 24335 24342
imp 24343 89
imp 24344 89
imp 24328 24345
imp 24346 89
imp 24347 89
imp 262 24348
imp 24349 89
imp 24350 89
all 24351
imp 24352 89
imp 24353 89
all 24354
imp 24355 89
imp 24356 12528
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 23964 22121
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
imp 24366 119
imp 24361 24367
all 24368
* 5760 3089
+ 24370 430
= 184 24371
imp 24372 89
all 24373
imp 24374 89
imp 24375 1748
all 24376
all 24377
+ 23133 425
s 24379
* 24380 5
s 24381
= 360 24382
imp 24383 89
all 24384
imp 24385 89
* 1 24382
+ 24387 127
= 17 24388
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
imp 24386 24393
imp 24394 89
imp 24395 89
imp 24378 24396
imp 24397 89
imp 24398 89
imp 262 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
imp 24407 16542
imp 24408 89
imp 24409 89
all 24410
imp 24411 89
= 184 24370
imp 24413 89
all 24414
imp 24415 89
imp 24416 1748
all 24417
all 24418
s 23133
* 24420 5
s 24421
= 360 24422
imp 24423 89
all 24424
imp 24425 89
* 1 24422
+ 24427 127
= 17 24428
imp 24429 89
all 24430
imp 24431 89
imp 24432 89
imp 24426 24433
imp 24434 89
imp 24435 89
imp 24419 24436
imp 24437 89
imp 24438 89
imp 262 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24447 12667
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 24452 119
imp 24412 24453
all 24454
all 24455
imp 17033 24456
* 6159 541
+ 24458 430
= 184 24459
imp 24460 89
all 24461
imp 24462 89
imp 24463 1748
all 24464
all 24465
* 3089 339
+ 24467 425
s 24468
* 24469 5
s 24470
= 360 24471
imp 24472 89
all 24473
imp 24474 89
* 1 24471
+ 24476 127
= 17 24477
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 24475 24482
imp 24483 89
imp 24484 89
imp 24466 24485
imp 24486 89
imp 24487 89
imp 262 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
imp 24496 16009
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
= 184 24458
imp 24502 89
all 24503
imp 24504 89
imp 24505 1748
all 24506
all 24507
s 24467
* 24509 5
s 24510
= 360 24511
imp 24512 89
all 24513
imp 24514 89
* 1 24511
+ 24516 127
= 17 24517
imp 24518 89
all 24519
imp 24520 89
imp 24521 89
imp 24515 24522
imp 24523 89
imp 24524 89
imp 24508 24525
imp 24526 89
imp 24527 89
imp 262 24528
imp 24529 89
imp 24530 89
all 24531
imp 24532 89
imp 24533 89
all 24534
imp 24535 89
imp 24536 15964
imp 24537 89
imp 24538 89
all 24539
imp 24540 89
imp 24541 119
imp 24501 24542
all 24543
all 24544
imp 17077 24545
all 24546
spec 4008 339 5592
spec 24547 425 24548
spec 24457 17 24549
subst 5945 339 183 5592 15513
spec 107 183 5592
subst 4621 183 339 24551 24552
mp 19195 24550 24553
spec 24369 5 24554
spec 24320 142 24555
mp 24272 24556 5592
mp 24267 24557 5592
subst 1639 5 142 24558 6713
= 1530 24261
imp 22977 2123
imp 5967 22980
imp 24562 89
imp 24563 89
all 24564
imp 24565 89
imp 24566 23277
imp 24567 89
imp 24568 89
imp 24561 24569
imp 24570 89
imp 24571 89
imp 5952 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
imp 24226 535
imp 5703 24229
imp 24579 89
imp 24580 89
all 24581
imp 24582 89
imp 24235 5207
imp 5201 24584
imp 24585 89
imp 24583 24586
imp 24587 89
imp 24588 89
imp 24578 24589
imp 24590 89
imp 24591 89
imp 5687 24592
imp 24593 89
imp 24594 89
all 24595
imp 24596 89
imp 23366 4234
imp 24597 24598
= 4243 0
imp 24600 535
= 64 23729
imp 24602 89
imp 5790 24603
imp 24604 89
imp 24605 89
all 24606
imp 24607 89
imp 24600 89
imp 24609 6264
imp 5759 24610
imp 24611 89
imp 24608 24612
imp 24613 89
imp 24614 89
imp 24601 24615
imp 24616 89
imp 24617 89
imp 5755 24618
imp 24619 89
imp 24620 89
all 24621
imp 24622 89
imp 23445 4234
imp 24623 24624
all 24625
* 1728 127
= 24627 0
imp 24628 535
* 2709 142
= 64 24630
imp 24631 89
imp 6418 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24628 89
imp 24638 6433
imp 6427 24639
imp 24640 89
imp 24637 24641
imp 24642 89
imp 24643 89
imp 24629 24644
imp 24645 89
imp 24646 89
imp 6388 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 6899 1648
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 24657 6436
imp 24658 89
imp 24659 89
imp 1646 24660
imp 24661 89
imp 24662 89
imp 6885 24663
imp 24664 89
imp 24665 89
all 24666
imp 24667 89
imp 24668 4234
imp 24652 24669
all 24670
all 24671
imp 207 24672
imp 5131 24673
spec 4241 339 5592
spec 24674 778 24675
mp 4771 5592 5592
intro 24677
intro 24678
mp 5950 5592 24679
intro 24680
dne 24681
mp 4771 24676 24682
= 0 778
= 334 2015
imp 24685 89
all 24686
imp 24687 89
spec 8352 778 8353
spec 513 425 5592
mp 24688 24689 24690
= 1 2015
refl 778
law 24693
subst 24692 778 0 5592 24694
mp 24684 24691 24695
intro 24696
mp 22957 24683 24697
spec 24626 1 24698
spec 24599 127 24699
mp 24221 5592 5592
intro 24701
intro 24702
mp 24222 5592 24703
intro 24704
dne 24705
mp 5951 24706 5592
mp 24220 24700 24707
imp 5951 24577
imp 24709 5996
mp 24709 5592 5592
intro 24711
intro 24712
mp 24710 5592 24713
intro 24714
dne 24715
mp 5951 24716 5592
mp 24577 24708 24717
subst 1631 1 20418 24718 16185
+ 282 15798
= 24720 1
= 1 24261
= 24261 1
= 24261 4233
refl 24259
law 24725
subst 24724 7243 15515 15716 24726
subst 24723 15792 15742 15809 24727
subst 24722 24259 15742 24728 24726
= 24720 1530
+ 142 20418
refl 24731
law 24732
subst 24730 20418 20383 20421 24733
subst 24721 20388 15742 20401 24734
subst 24721 15742 24259 24729 24735
subst 24560 20418 1 24719 24736
subst 24262 142 5 24559 24737
+ 3884 127
s 24739
= 24740 0
imp 24741 423
+ 4367 142
s 24743
= 64 24744
imp 24745 89
imp 17118 24746
imp 24747 89
imp 24748 89
all 24749
imp 24750 89
imp 24741 89
imp 24752 5978
imp 5131 24753
imp 24754 89
imp 24751 24755
imp 24756 89
imp 24757 89
imp 24742 24758
imp 24759 89
imp 24760 89
imp 17104 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
imp 5951 24766
imp 24767 23291
imp 24768 89
= 184 24329
imp 24770 89
all 24771
imp 24772 89
imp 24773 1748
all 24774
all 24775
s 24157
* 24777 5
s 24778
= 360 24779
imp 24780 89
all 24781
imp 24782 89
* 1 24779
+ 24784 127
= 17 24785
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
imp 24783 24790
imp 24791 89
imp 24792 89
imp 24776 24793
imp 24794 89
imp 24795 89
imp 262 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
all 24802
imp 24803 89
imp 24804 23794
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
s 24273
= 184 24810
imp 24811 89
all 24812
imp 24813 89
imp 24814 1748
all 24815
all 24816
s 24281
* 24818 5
s 24819
= 360 24820
imp 24821 89
all 24822
imp 24823 89
* 1 24820
+ 24825 127
= 17 24826
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
imp 24824 24831
imp 24832 89
imp 24833 89
imp 24817 24834
imp 24835 89
imp 24836 89
imp 262 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24845 23877
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
= 24744 0
imp 24851 423
= 64 24113
imp 24853 89
imp 17185 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 24851 89
imp 24860 5207
imp 5201 24861
imp 24862 89
imp 24859 24863
imp 24864 89
imp 24865 89
imp 24852 24866
imp 24867 89
imp 24868 89
imp 17171 24869
imp 24870 89
imp 24871 89
all 24872
imp 24873 89
imp 5142 24874
imp 24875 23369
imp 24876 89
= 425 25
imp 24877 24878
imp 24850 24879
imp 24313 24880
imp 24356 12444
imp 24882 89
imp 24883 89
all 24884
imp 24885 89
s 24321
= 184 24887
imp 24888 89
all 24889
imp 24890 89
imp 24891 1748
all 24892
all 24893
s 24329
* 24895 5
s 24896
= 360 24897
imp 24898 89
all 24899
imp 24900 89
* 1 24897
+ 24902 127
= 17 24903
imp 24904 89
all 24905
imp 24906 89
imp 24907 89
imp 24901 24908
imp 24909 89
imp 24910 89
imp 24894 24911
imp 24912 89
imp 24913 89
imp 262 24914
imp 24915 89
imp 24916 89
all 24917
imp 24918 89
imp 24919 89
all 24920
imp 24921 89
imp 24922 12528
imp 24923 89
imp 24924 89
all 24925
imp 24926 89
= 24113 0
imp 24928 423
= 64 24157
imp 24930 89
imp 17233 24931
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
imp 24928 89
imp 24937 6264
imp 5759 24938
imp 24939 89
imp 24936 24940
imp 24941 89
imp 24942 89
imp 24929 24943
imp 24944 89
imp 24945 89
imp 17219 24946
imp 24947 89
imp 24948 89
all 24949
imp 24950 89
imp 6253 24951
imp 24952 23448
imp 24953 89
imp 24954 23372
imp 24927 24955
imp 24886 24956
all 24957
+ 24370 1728
= 184 24959
imp 24960 89
all 24961
imp 24962 89
imp 24963 1748
all 24964
all 24965
* 24810 5
s 24967
= 360 24968
imp 24969 89
all 24970
imp 24971 89
* 1 24968
+ 24973 127
= 17 24974
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 24972 24979
imp 24980 89
imp 24981 89
imp 24966 24982
imp 24983 89
imp 24984 89
imp 262 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 24993 16500
imp 24994 89
imp 24995 89
all 24996
imp 24997 89
s 24959
= 184 24999
imp 25000 89
all 25001
imp 25002 89
imp 25003 1748
all 25004
all 25005
s 24810
* 25007 5
s 25008
= 360 25009
imp 25010 89
all 25011
imp 25012 89
* 1 25009
+ 25014 127
= 17 25015
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
imp 25013 25020
imp 25021 89
imp 25022 89
imp 25006 25023
imp 25024 89
imp 25025 89
imp 262 25026
imp 25027 89
imp 25028 89
all 25029
imp 25030 89
imp 25031 89
all 25032
imp 25033 89
imp 25034 16542
imp 25035 89
imp 25036 89
all 25037
imp 25038 89
= 24157 0
imp 25040 423
= 64 24281
imp 25042 89
imp 6899 25043
imp 25044 89
imp 25045 89
all 25046
imp 25047 89
imp 25040 89
imp 25049 6433
imp 6427 25050
imp 25051 89
imp 25048 25052
imp 25053 89
imp 25054 89
imp 25041 25055
imp 25056 89
imp 25057 89
imp 6885 25058
imp 25059 89
imp 25060 89
all 25061
imp 25062 89
imp 6382 25063
imp 25064 6921
imp 25065 89
imp 25066 3821
imp 25039 25067
imp 24998 25068
all 25069
all 25070
* 6159 5760
+ 25072 2709
= 184 25073
imp 25074 89
all 25075
imp 25076 89
imp 25077 1748
all 25078
all 25079
* 24887 5
s 25081
= 360 25082
imp 25083 89
all 25084
imp 25085 89
* 1 25082
+ 25087 127
= 17 25088
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
imp 25086 25093
imp 25094 89
imp 25095 89
imp 25080 25096
imp 25097 89
imp 25098 89
imp 262 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
imp 25107 3723
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
s 25073
= 184 25113
imp 25114 89
all 25115
imp 25116 89
imp 25117 1748
all 25118
all 25119
s 24887
* 25121 5
s 25122
= 360 25123
imp 25124 89
all 25125
imp 25126 89
* 1 25123
+ 25128 127
= 17 25129
imp 25130 89
all 25131
imp 25132 89
imp 25133 89
imp 25127 25134
imp 25135 89
imp 25136 89
imp 25120 25137
imp 25138 89
imp 25139 89
imp 262 25140
imp 25141 89
imp 25142 89
all 25143
imp 25144 89
imp 25145 89
all 25146
imp 25147 89
imp 25148 3786
imp 25149 89
imp 25150 89
all 25151
imp 25152 89
= 24281 0
imp 25154 423
= 64 24329
imp 25156 89
imp 1999 25157
imp 25158 89
imp 25159 89
all 25160
imp 25161 89
imp 25154 89
imp 25163 2007
imp 1529 25164
imp 25165 89
imp 25162 25166
imp 25167 89
imp 25168 89
imp 25155 25169
imp 25170 89
imp 25171 89
imp 3495 25172
imp 25173 89
imp 25174 89
all 25175
imp 25176 89
imp 3584 25177
imp 25178 3818
imp 25179 89
imp 25180 3821
imp 25153 25181
imp 25112 25182
all 25183
all 25184
all 25185
spec 3828 19196 5592
spec 25186 339 25187
spec 25071 5 25188
spec 24958 282 25189
spec 24881 1 25190
mp 24272 25191 5592
imp 1895 23877
imp 25193 89
imp 25194 89
all 25195
imp 25196 89
s 19196
= 1 24740
+ 20787 127
s 25200
* 1 2015
= 25201 25202
* 359 339
+ 25204 127
s 25205
= 25206 1
+ 17 20711
+ 51 25208
* 183 778
* 359 2015
= 1 25211
= 25211 1
* 20852 14317
+ 51 339
* 20383 25215
= 25216 1
+ 17 20698
+ 14317 25218
+ 127 20714
+ 25215 25220
= 25221 1
+ 425 25218
+ 51 25223
+ 339 25220
+ 51 25225
= 25226 334
= 25225 1
+ 17 20760
+ 127 20762
= 25230 128
refl 25229
law 25232
subst 25231 20760 20711 20765 25233
+ 339 128
+ 127 2702
= 25235 25236
spec 20731 17 20732
spec 25237 20698 25238
subst 25228 25229 25208 25234 25239
refl 25224
law 25241
subst 25227 25223 25208 25240 25242
+ 25215 1
+ 51 2702
= 25244 25245
spec 20409 425 20410
spec 25246 25218 25247
subst 25222 25224 25209 25243 25248
* 51 14317
* 17 14317
+ 25250 25251
* 51 25215
* 127 25215
+ 25253 25254
= 25255 1
+ 14317 25251
+ 25215 25254
= 25258 25244
= 25254 1
+ 21496 20698
+ 21498 20714
+ 1 20714
= 25262 25263
refl 25261
law 25265
subst 25264 21496 17 21507 25266
spec 21514 425 21520
subst 25260 25261 25218 25267 25268
refl 25257
law 25270
subst 25259 25251 25218 25269 25271
+ 1 25254
= 25255 25273
= 25253 1
* 51 51
+ 25276 14308
+ 25276 14284
= 25278 1
+ 51 14308
+ 51 14284
= 25281 334
refl 25280
law 25283
subst 25282 14308 425 14344 25284
+ 1 14284
= 25278 25286
spec 56 51 5592
refl 25277
law 25289
subst 25287 25276 51 25288 25290
subst 25279 25280 14317 25285 25291
* 51 334
+ 25276 55
= 25293 25294
* 51 8
+ 248 55
= 25296 25297
all 25298
spec 74 51 5592
spec 25299 51 25300
spec 25295 425 25301
subst 25275 25277 14317 25292 25302
refl 25252
law 25304
subst 25274 25250 14317 25303 25305
subst 25256 25257 25219 25272 25306
* 20383 1
+ 55 912
= 25308 25309
* 15530 1
+ 55 59
= 25311 25312
all 25313
spec 80 51 5592
spec 25314 17 25315
spec 25310 14317 25316
subst 25217 25252 25219 25307 25317
subst 25217 25219 25209 25249 25318
* 20852 778
* 20383 2015
= 25321 25308
refl 25320
law 25323
subst 25322 778 14317 14351 25324
= 25211 25202
refl 25210
law 25327
subst 25326 183 20852 21057 25328
subst 25213 25320 25214 25325 25329
subst 25213 25214 25209 25319 25330
subst 25212 25210 25209 25331 25328
+ 25208 51
+ 127 20715
+ 25334 51
= 25335 1
+ 51 20711
+ 17 25337
spec 15590 20711 15591
+ 20711 51
+ 17 25340
+ 20715 51
+ 127 25342
= 25343 128
= 25342 1
+ 20698 14317
+ 20714 334
+ 51 20724
= 25347 25348
spec 20943 51 20944
spec 25349 425 25350
+ 20698 14320
+ 20714 14324
= 25353 20724
refl 25352
law 25355
subst 25354 14320 14317 14323 25356
spec 20957 51 20963
subst 25345 25352 25346 25357 25358
subst 25345 25346 25337 25351 25359
refl 25341
law 25361
subst 25344 25340 25337 25360 25362
+ 25334 1
+ 127 20956
= 25364 25365
spec 15674 20711 15675
spec 25366 51 25367
subst 25336 25341 25338 25363 25368
subst 25336 25338 25209 25339 25369
s 25208
= 1 25335
+ 25208 0
s 25373
+ 25334 0
s 25375
= 25376 208
add0 25208
law 25378
refl 25374
law 25380
subst 25377 25373 25208 25379 25381
addS 25208 0
law 25383
subst 25336 25374 25371 25382 25384
refl 25333
law 25386
subst 25372 25333 25371 25385 25387
= 25206 208
+ 1100 17
= 25205 1
+ 20711 17
+ 20715 127
= 25393 1
+ 20698 23188
+ 20714 128
+ 127 20724
= 25396 25397
spec 20943 17 20944
spec 25398 425 25399
+ 425 17
+ 20698 25401
+ 20714 5385
= 25403 20724
spec 14321 17 14322
refl 25402
law 25406
subst 25404 25401 23188 25405 25407
spec 20957 17 20963
subst 25394 25402 25395 25408 25409
subst 25394 25395 25208 25400 25410
= 25205 4161
= 25204 1
* 20852 425
* 20383 339
= 25415 1
+ 14308 20698
+ 14284 20714
= 25418 25263
refl 25417
law 25420
subst 25419 14308 425 14344 25421
spec 25310 425 25316
subst 25416 25417 20760 25422 25423
subst 25416 20760 20711 20765 25424
= 25204 20787
refl 1100
law 25427
subst 25426 183 20852 21057 25428
subst 25413 25414 20711 25425 25429
refl 25390
law 25431
subst 25412 1100 20711 25430 25432
subst 25391 25392 25208 25411 25433
s 25390
refl 25435
law 25436
subst 25389 25390 25208 25434 25437
subst 25207 25371 25333 25388 25438
subst 25207 25333 25209 25370 25439
subst 25207 25209 25210 25332 25440
subst 25203 183 339 24551 25441
refl 25198
law 25443
subst 25199 25198 22672 25442 25444
subst 25197 22672 25198 25445 5592
mp 24809 25192 25446
subst 21982 22672 25198 25445 5592
mp 24769 25447 25448
subst 15918 8 24259 24738 25449
mp 24260 5592 25450
intro 25451
gen 25452
mp 24225 24258 25453
intro 25454
dne 25455
mp 24196 5592 25456
intro 25457
gen 25458
mp 24147 24194 25459
intro 25460
dne 25461
mp 24103 5592 25462
intro 25463
gen 25464
mp 24092 24101 25465
intro 25466
dne 25467
intro 25468
intro 25469
intro 25470
gen 25471
gen 25472
gen 25473
intro 25474
gen 25475
gen 25476
mp 4366 24089 25477
intro 25478
= 4937 4182
imp 25480 89
all 25481
imp 25482 89
+ 4187 425
= 17 25484
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
imp 25483 25489
imp 25490 89
imp 25491 89
imp 19713 25492
imp 25493 89
imp 25494 89
imp 262 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
imp 25500 89
all 25501
imp 25502 89
imp 4177 557
all 25504
all 25505
imp 25506 17544
imp 25507 89
imp 25508 89
imp 262 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
imp 2154 2885
imp 25518 89
imp 25519 89
all 25520
imp 25521 89
imp 2853 2211
imp 2165 25523
imp 25524 89
imp 25522 25525
imp 25526 89
imp 25527 89
imp 2883 25528
imp 25529 89
imp 25530 89
imp 2122 25531
imp 25532 89
imp 25533 89
all 25534
imp 25535 89
= 17 4233
imp 2234 25537
imp 25536 25538
imp 25517 25539
= 2845 0
imp 25541 535
= 64 4375
imp 25543 89
imp 2779 25544
imp 25545 89
imp 25546 89
all 25547
imp 25548 89
imp 25541 89
imp 25550 2789
imp 2688 25551
imp 25552 89
imp 25549 25553
imp 25554 89
imp 25555 89
imp 25542 25556
imp 25557 89
imp 25558 89
imp 2764 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 4160 4234
imp 25564 25565
imp 17348 25566
all 25567
imp 17351 19695
imp 25569 89
imp 25570 89
imp 262 25571
imp 25572 89
imp 25573 89
all 25574
imp 25575 89
imp 25576 89
all 25577
imp 25578 89
* 127 425
= 25580 0
imp 25581 535
* 142 339
= 64 25583
imp 25584 89
imp 4801 25585
imp 25586 89
imp 25587 89
all 25588
imp 25589 89
imp 25581 89
imp 25591 5865
imp 4771 25592
imp 25593 89
imp 25590 25594
imp 25595 89
imp 25596 89
imp 25582 25597
imp 25598 89
imp 25599 89
imp 4767 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
imp 4837 6103
imp 25606 89
imp 25607 89
all 25608
imp 25609 89
imp 6109 5865
imp 4771 25611
imp 25612 89
imp 25610 25613
imp 25614 89
imp 25615 89
imp 4563 25616
imp 25617 89
imp 25618 89
imp 4823 25619
imp 25620 89
imp 25621 89
all 25622
imp 25623 89
imp 25624 4234
imp 25605 25625
imp 25579 25626
all 25627
all 25628
imp 2768 4107
imp 25630 89
imp 25631 89
imp 262 25632
imp 25633 89
imp 25634 89
all 25635
imp 25636 89
imp 25637 89
all 25638
imp 25639 89
= 20714 0
imp 25641 535
= 64 20938
imp 25643 89
imp 5651 25644
imp 25645 89
imp 25646 89
all 25647
imp 25648 89
imp 25641 89
imp 25650 5978
imp 5131 25651
imp 25652 89
imp 25649 25653
imp 25654 89
imp 25655 89
imp 25642 25656
imp 25657 89
imp 25658 89
imp 5619 25659
imp 25660 89
imp 25661 89
all 25662
imp 25663 89
imp 17118 7779
imp 25665 89
imp 25666 89
all 25667
imp 25668 89
imp 7785 5978
imp 5131 25670
imp 25671 89
imp 25669 25672
imp 25673 89
imp 25674 89
imp 7763 25675
imp 25676 89
imp 25677 89
imp 17104 25678
imp 25679 89
imp 25680 89
all 25681
imp 25682 89
imp 25683 4162
imp 25664 25684
imp 25640 25685
all 25686
all 25687
all 25688
imp 1654 25689
imp 1529 25690
imp 4790 4107
imp 25692 89
imp 25693 89
imp 262 25694
imp 25695 89
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
all 25700
imp 25701 89
imp 5703 4123
imp 25703 89
imp 25704 89
all 25705
imp 25706 89
imp 4129 5207
imp 5201 25708
imp 25709 89
imp 25707 25710
imp 25711 89
imp 25712 89
imp 4120 25713
imp 25714 89
imp 25715 89
imp 5687 25716
imp 25717 89
imp 25718 89
all 25719
imp 25720 89
imp 17185 2907
imp 25722 89
imp 25723 89
all 25724
imp 25725 89
imp 2701 5207
imp 5201 25727
imp 25728 89
imp 25726 25729
imp 25730 89
imp 25731 89
imp 4144 25732
imp 25733 89
imp 25734 89
imp 17171 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
imp 25740 4162
imp 25721 25741
imp 25702 25742
all 25743
all 25744
all 25745
imp 2882 25746
imp 2165 25747
all 25748
spec 4172 127 5592
spec 25749 17 25750
spec 25691 51 25751
mp 525 25752 5592
mp 1940 25753 5592
spec 25629 127 25754
spec 25568 5 25755
spec 25540 1 25756
spec 4207 127 5592
mp 25503 25757 25758
mp 4232 25759 5592
mp 3511 25760 5592
intro 25761
intro 25762
gen 25763
gen 25764
intro 25765
intro 25766
gen 25767
gen 25768
mp 4242 25479 25769
intro 25770
imp 4177 736
all 25772
all 25773
imp 25774 4196
imp 25775 89
imp 25776 89
imp 262 25777
imp 25778 89
imp 25779 89
all 25780
imp 25781 89
imp 25782 89
all 25783
imp 25784 89
spec 56 1 5592
* 127 142
s 25787
+ 25788 1
= 25789 4182
imp 25790 89
all 25791
imp 25792 89
+ 4187 25787
= 17 25794
imp 25795 89
all 25796
imp 25797 89
imp 25798 89
imp 25793 25799
imp 25800 89
imp 25801 89
imp 25774 25802
imp 25803 89
imp 25804 89
imp 262 25805
imp 25806 89
imp 25807 89
all 25808
imp 25809 89
imp 25810 89
all 25811
imp 25812 89
imp 750 25813
spec 1278 1 5592
spec 1277 0 25815
spec 25814 51 25816
spec 317 1 5592
mp 317 25817 25818
subst 25785 55 1 25786 25819
gen 25820
mp 4208 25771 25821
intro 25822
+ 5 142
= 17 25824
= 4121 0
imp 25826 1536
* 282 339
= 64 25828
imp 25829 89
imp 5854 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
imp 25826 89
imp 25836 5865
imp 4771 25837
imp 25838 89
imp 25835 25839
imp 25840 89
imp 25841 89
imp 25827 25842
imp 25843 89
imp 25844 89
imp 5840 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
= 25828 0
imp 25851 423
* 425 430
= 64 25853
imp 25854 89
imp 17118 25855
imp 25856 89
imp 25857 89
all 25858
imp 25859 89
imp 25851 89
imp 25861 5978
imp 5131 25862
imp 25863 89
imp 25860 25864
imp 25865 89
imp 25866 89
imp 25852 25867
imp 25868 89
imp 25869 89
imp 17104 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
+ 17 282
= 1 25876
imp 25875 25877
= 25824 0
imp 2706 25879
imp 4119 25879
+ 339 1538
= 184 25882
imp 25883 89
all 25884
imp 25885 89
imp 25886 2725
all 25887
all 25888
+ 282 430
s 25890
* 25891 5
s 25892
= 360 25893
imp 25894 89
all 25895
imp 25896 89
* 1 25893
+ 25898 127
= 17 25899
imp 25900 89
all 25901
imp 25902 89
imp 25903 89
imp 25897 25904
imp 25905 89
imp 25906 89
imp 25889 25907
imp 25908 89
imp 25909 89
imp 262 25910
imp 25911 89
imp 25912 89
all 25913
imp 25914 89
imp 25915 89
all 25916
imp 25917 89
imp 25918 4123
imp 25919 89
imp 25920 89
all 25921
imp 25922 89
imp 25923 4132
imp 25924 89
imp 25925 89
imp 25881 25926
imp 25927 89
imp 25928 89
imp 25880 25929
imp 25930 89
= 25876 0
imp 4766 25932
imp 25826 25932
+ 430 1728
= 184 25935
imp 25936 89
all 25937
imp 25938 89
imp 25939 4787
all 25940
all 25941
+ 425 541
s 25943
* 25944 5
s 25945
= 360 25946
imp 25947 89
all 25948
imp 25949 89
* 1 25946
+ 25951 127
= 17 25952
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
imp 25950 25957
imp 25958 89
imp 25959 89
imp 25942 25960
imp 25961 89
imp 25962 89
imp 262 25963
imp 25964 89
imp 25965 89
all 25966
imp 25967 89
imp 25968 89
all 25969
imp 25970 89
imp 25971 25830
imp 25972 89
imp 25973 89
all 25974
imp 25975 89
imp 25976 25839
imp 25977 89
imp 25978 89
imp 25934 25979
imp 25980 89
imp 25981 89
imp 25933 25982
imp 25983 89
= 25853 0
imp 25985 423
* 339 541
= 64 25987
imp 25988 89
imp 17185 25989
imp 25990 89
imp 25991 89
all 25992
imp 25993 89
imp 25985 89
imp 25995 5207
imp 5201 25996
imp 25997 89
imp 25994 25998
imp 25999 89
imp 26000 89
imp 25986 26001
imp 26002 89
imp 26003 89
imp 17171 26004
imp 26005 89
imp 26006 89
all 26007
imp 26008 89
+ 127 425
= 1 26010
imp 26009 26011
all 26012
imp 25984 26013
= 25987 0
imp 26015 423
* 430 1538
= 64 26017
imp 26018 89
imp 17233 26019
imp 26020 89
imp 26021 89
all 26022
imp 26023 89
imp 26015 89
imp 26025 6264
imp 5759 26026
imp 26027 89
imp 26024 26028
imp 26029 89
imp 26030 89
imp 26016 26031
imp 26032 89
imp 26033 89
imp 17219 26034
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
imp 26039 1639
all 26040
imp 25872 26041
all 26042
imp 17185 1934
imp 26044 89
imp 26045 89
all 26046
imp 26047 89
imp 1940 5207
imp 5201 26049
imp 26050 89
imp 26048 26051
imp 26052 89
imp 26053 89
imp 536 26054
imp 26055 89
imp 26056 89
imp 17171 26057
imp 26058 89
imp 6918 1639
all 26060
imp 26059 26061
all 26062
all 26063
spec 2240 425 5592
spec 26064 1249 26065
spec 26043 25824 26066
spec 26014 1 26067
= 4937 2017
imp 26069 89
all 26070
imp 26071 89
+ 2022 425
= 17 26073
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
imp 26072 26078
imp 26079 89
imp 26080 89
imp 2143 26081
imp 26082 89
imp 26083 89
imp 262 26084
imp 26085 89
imp 26086 89
all 26087
imp 26088 89
imp 26089 89
all 26090
imp 26091 89
= 2063 339
imp 26093 89
imp 4801 26094
imp 26095 89
imp 26096 89
all 26097
imp 26098 89
= 5860 17
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
imp 6109 26104
imp 4771 26105
imp 26106 89
imp 26099 26107
imp 26108 89
imp 26109 89
imp 4545 26110
imp 26111 89
imp 26112 89
imp 4767 26113
imp 26114 89
* 1 425
= 26116 0
imp 26117 25932
= 2063 340
imp 26119 89
imp 25971 26120
imp 26121 89
imp 26122 89
all 26123
imp 26124 89
imp 26117 89
imp 26126 26104
imp 4771 26127
imp 26128 89
imp 26125 26129
imp 26130 89
imp 26131 89
imp 26118 26132
imp 26133 89
imp 26134 89
imp 25933 26135
imp 26136 89
imp 4294 26137
imp 26115 26138
imp 6109 26139
imp 4771 26140
imp 5620 1536
= 828 430
imp 26143 89
imp 18031 26144
imp 26145 89
imp 26146 89
all 26147
imp 26148 89
= 5973 127
imp 26150 89
all 26151
imp 26152 89
imp 26153 89
imp 7785 26154
imp 5131 26155
imp 26156 89
imp 26149 26157
imp 26158 89
imp 26159 89
imp 26142 26160
imp 26161 89
imp 26162 89
imp 18329 26163
imp 26164 89
imp 5618 4024
= 20787 0
imp 26167 4024
imp 4033 5637
all 26169
all 26170
imp 26171 4054
imp 26172 89
imp 26173 89
imp 262 26174
imp 26175 89
imp 26176 89
all 26177
imp 26178 89
imp 26179 89
all 26180
imp 26181 89
= 828 431
imp 26183 89
imp 26182 26184
imp 26185 89
imp 26186 89
all 26187
imp 26188 89
imp 26167 89
imp 26190 26154
imp 5131 26191
imp 26192 89
imp 26189 26193
imp 26194 89
imp 26195 89
imp 26168 26196
imp 26197 89
imp 26198 89
imp 26166 26199
imp 26200 89
imp 5343 26201
imp 26165 26202
imp 7785 26203
imp 5131 26204
all 26205
imp 5688 2123
= 828 541
imp 26208 89
imp 5259 26209
imp 26210 89
imp 26211 89
all 26212
imp 26213 89
= 5202 127
imp 26215 89
all 26216
imp 26217 89
imp 26218 89
imp 7965 26219
imp 5201 26220
imp 26221 89
imp 26214 26222
imp 26223 89
imp 26224 89
imp 26207 26225
imp 26226 89
imp 26227 89
imp 5245 26228
imp 26229 89
= 15671 0
imp 5147 26231
* 1 430
= 26233 0
imp 26234 26231
= 184 17922
imp 26236 89
all 26237
imp 26238 89
imp 26239 5165
all 26240
all 26241
s 17951
* 26243 5
s 26244
= 360 26245
imp 26246 89
all 26247
imp 26248 89
* 1 26245
+ 26250 127
= 17 26251
imp 26252 89
all 26253
imp 26254 89
imp 26255 89
imp 26249 26256
imp 26257 89
imp 26258 89
imp 26242 26259
imp 26260 89
imp 26261 89
imp 262 26262
imp 26263 89
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
all 26268
imp 26269 89
= 828 542
imp 26271 89
imp 26270 26272
imp 26273 89
imp 26274 89
all 26275
imp 26276 89
imp 26234 89
imp 26278 26219
imp 5201 26279
imp 26280 89
imp 26277 26281
imp 26282 89
imp 26283 89
imp 26235 26284
imp 26285 89
imp 26286 89
imp 26232 26287
imp 26288 89
imp 5743 26289
imp 26230 26290
imp 7965 26291
imp 5201 26292
all 26293
all 26294
= 828 1538
imp 26296 89
imp 12333 26297
imp 26298 89
imp 26299 89
all 26300
imp 26301 89
= 6259 127
imp 26303 89
all 26304
imp 26305 89
imp 26306 89
imp 9022 26307
imp 5759 26308
imp 26309 89
imp 26302 26310
imp 26311 89
imp 26312 89
imp 17137 26313
imp 26314 89
imp 26315 89
imp 12319 26316
imp 26317 89
imp 5754 4024
* 1 541
= 26320 0
imp 26321 4024
imp 4033 5776
all 26323
all 26324
imp 26325 4054
imp 26326 89
imp 26327 89
imp 262 26328
imp 26329 89
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
all 26334
imp 26335 89
= 828 1539
imp 26337 89
imp 26336 26338
imp 26339 89
imp 26340 89
all 26341
imp 26342 89
imp 26321 89
imp 26344 26307
imp 5759 26345
imp 26346 89
imp 26343 26347
imp 26348 89
imp 26349 89
imp 26322 26350
imp 26351 89
imp 26352 89
imp 26319 26353
imp 26354 89
imp 5825 26355
imp 26318 26356
imp 9022 26357
imp 5759 26358
all 26359
all 26360
all 26361
imp 12506 2156
imp 26363 89
imp 26364 89
all 26365
imp 26366 89
= 6428 127
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
imp 2166 26372
imp 6427 26373
imp 26374 89
imp 26367 26375
imp 26376 89
imp 26377 89
imp 2124 26378
imp 26379 89
imp 26380 89
imp 12492 26381
imp 26382 89
imp 6387 4024
imp 4033 6404
all 26385
all 26386
imp 26387 4054
imp 26388 89
imp 26389 89
imp 262 26390
imp 26391 89
imp 26392 89
all 26393
imp 26394 89
imp 26395 89
all 26396
imp 26397 89
imp 26398 4067
imp 26399 89
imp 26400 89
all 26401
imp 26402 89
imp 4073 26372
imp 6427 26404
imp 26405 89
imp 26403 26406
imp 26407 89
imp 26408 89
imp 4028 26409
imp 26410 89
imp 26411 89
imp 26384 26412
imp 26413 89
imp 6474 26414
imp 26383 26415
imp 2166 26416
imp 6427 26417
all 26418
all 26419
all 26420
all 26421
spec 4093 425 5592
spec 26422 282 26423
spec 26362 5 26424
spec 26295 1 26425
spec 26206 142 26426
spec 26141 127 26427
mp 2688 26428 5592
mp 2701 26429 5592
mp 4157 26430 5592
mp 26092 26431 5592
mp 25931 26068 26432
spec 25878 17 26433
mp 25850 26434 5592
mp 25825 5592 26435
intro 26436
gen 26437
mp 4159 5592 26438
intro 26439
dne 26440
intro 26441
intro 26442
intro 26443
gen 26444
gen 26445
gen 26446
intro 26447
intro 26448
gen 26449
gen 26450
gen 26451
mp 4173 25823 26452
intro 26453
= 148 0
imp 2706 26455
= 283 0
imp 26457 26455
+ 1538 430
= 184 26459
imp 26460 89
all 26461
imp 26462 89
imp 26463 2725
all 26464
all 26465
s 1424
* 26467 5
s 26468
= 360 26469
imp 26470 89
all 26471
imp 26472 89
* 1 26469
+ 26474 127
= 17 26475
imp 26476 89
all 26477
imp 26478 89
imp 26479 89
imp 26473 26480
imp 26481 89
imp 26482 89
imp 26466 26483
imp 26484 89
imp 26485 89
imp 262 26486
imp 26487 89
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
= 4026 20698
imp 26495 89
imp 26494 26496
imp 26497 89
imp 26498 89
all 26499
imp 26500 89
imp 26457 89
= 2747 142
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
imp 26502 26507
imp 2688 26508
imp 26509 89
imp 26501 26510
imp 26511 89
imp 26512 89
imp 26458 26513
imp 26514 89
imp 26515 89
imp 26456 26516
imp 26517 89
= 247 51
imp 26519 89
all 26520
imp 26521 89
spec 196 51 5592
imp 13304 1283
imp 4771 26524
imp 123 1283
imp 333 26526
all 26527
spec 140 246 5592
spec 26528 425 26529
spec 26525 51 26530
mp 2688 26531 5592
mp 2706 26532 5592
mp 26522 26523 26533
intro 26534
dne 26535
intro 26536
mp 26456 5592 26537
= 0 283
= 334 20698
imp 26540 89
all 26541
imp 26542 89
spec 8352 283 8353
= 334 163
imp 26545 89
all 26546
imp 26547 89
imp 338 26548
imp 529 26549
spec 846 5 5592
spec 26550 282 26551
imp 2779 338
imp 5343 338
all 26554
spec 865 425 5592
mp 2688 22553 5592
mp 4537 26556 26557
spec 26555 17 26558
spec 26553 5 26559
mp 5605 26560 5592
mp 417 26552 26561
imp 9143 89
= 2 425
imp 26564 89
all 26565
imp 26566 89
spec 14431 282 14432
mp 26567 26568 18838
subst 206 0 282 5592 14437
mp 2700 5592 26570
intro 26571
mp 26563 26569 26572
mp 4894 26562 26573
mp 26543 26544 26574
= 1 20698
refl 283
law 26577
subst 26576 283 0 5592 26578
mp 26539 26575 26579
intro 26580
mp 26457 26581 5592
intro 26582
dne 26583
intro 26584
mp 26458 5592 26585
= 25789 4040
imp 26587 89
all 26588
imp 26589 89
+ 4045 25787
= 17 26591
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
imp 26590 26596
imp 26597 89
imp 26598 89
imp 4036 26599
imp 26600 89
imp 26601 89
imp 262 26602
imp 26603 89
imp 26604 89
all 26605
imp 26606 89
imp 26607 89
all 26608
imp 26609 89
* 64 127
= 26611 283
imp 26612 89
imp 26610 26613
imp 26614 89
spec 26499 64 5592
s 2476
+ 26617 1
= 26618 26469
imp 26619 89
all 26620
imp 26621 89
+ 26474 2476
= 17 26623
imp 26624 89
all 26625
imp 26626 89
imp 26627 89
imp 26622 26628
imp 26629 89
imp 26630 89
imp 26466 26631
imp 26632 89
imp 26633 89
imp 262 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
all 26640
imp 26641 89
imp 2779 26642
+ 1728 425
= 184 26644
imp 26645 89
all 26646
imp 26647 89
imp 26648 4787
all 26649
all 26650
+ 541 142
s 26652
* 26653 5
s 26654
= 1434 26655
imp 26656 89
all 26657
imp 26658 89
* 1 26655
+ 26660 1432
= 17 26661
imp 26662 89
all 26663
imp 26664 89
imp 26665 89
imp 26659 26666
imp 26667 89
imp 26668 89
imp 26651 26669
imp 26670 89
imp 26671 89
imp 262 26672
imp 26673 89
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
all 26678
imp 26679 89
imp 5343 26680
all 26681
+ 2709 425
= 184 26683
imp 26684 89
all 26685
imp 26686 89
imp 26687 5637
all 26688
all 26689
+ 1538 142
s 26691
* 26692 5
s 26693
= 1434 26694
imp 26695 89
all 26696
imp 26697 89
* 1 26694
+ 26699 1432
= 17 26700
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
imp 26698 26705
imp 26706 89
imp 26707 89
imp 26690 26708
imp 26709 89
imp 26710 89
imp 262 26711
imp 26712 89
imp 26713 89
all 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 5743 26719
all 26720
all 26721
imp 4294 26722
imp 1428 5165
all 26724
all 26725
imp 26726 1452
imp 26727 89
imp 26728 89
imp 262 26729
imp 26730 89
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
all 26735
imp 26736 89
imp 5825 26737
all 26738
all 26739
imp 5343 26740
all 26741
spec 1469 425 5592
spec 26742 142 26743
spec 26723 1 26744
mp 2154 26745 5592
spec 26682 17 26746
spec 26643 5 26747
mp 5605 26748 5592
mp 26610 5592 26749
* 1336 142
= 26751 1
* 5 828
* 17 482
= 26754 70
refl 26753
law 26756
subst 26755 828 282 5592 26757
* 1 385
= 1 26754
= 26754 1
* 1336 1
* 5 70
= 26762 26763
spec 86 1 5592
spec 85 5 26765
spec 26764 127 26766
* 59 127
* 69 142
= 26769 4026
= 70 2063
spec 66 5 5592
spec 26771 1 26772
refl 26768
law 26774
subst 26770 59 64 26773 26775
= 1 26769
* 163 1
* 127 59
= 26778 26779
all 26780
spec 86 5 5592
spec 26781 1 26782
spec 84 127 26783
subst 26777 26768 26753 26784 26775
subst 26761 26768 26611 26776 26785
subst 26761 26611 26759 26767 26786
subst 26760 26753 26759 26787 26757
subst 26752 26759 26753 26788 26767
subst 26752 26753 283 26758 26789
mp 26612 26750 26790
intro 26791
mp 26615 26616 26792
intro 26793
mp 26501 5592 26794
= 4026 425
imp 26796 89
imp 4294 26797
imp 26798 89
imp 26799 89
all 26800
imp 26801 89
imp 2701 26507
imp 2688 26803
imp 26804 89
imp 26802 26805
imp 26806 89
imp 26807 89
imp 5953 26808
imp 26809 89
imp 26810 89
imp 4280 26811
imp 26812 89
imp 4766 2700
imp 18103 5181
imp 26815 89
imp 26816 89
imp 262 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
imp 26825 6103
imp 26826 89
imp 26827 89
all 26828
imp 26829 89
imp 26830 25613
imp 26831 89
imp 26832 89
imp 18226 26833
imp 26834 89
imp 26835 89
imp 26814 26836
imp 26837 89
imp 26838 25612
imp 25680 25671
all 26840
imp 26059 26050
all 26842
all 26843
spec 2103 425 5592
spec 26844 282 26845
spec 26841 142 26846
spec 26839 127 26847
mp 26813 26848 5592
mp 2688 26849 5592
mp 2701 26850 5592
intro 26851
intro 26852
mp 26509 26795 26853
intro 26854
mp 26512 26586 26855
intro 26856
mp 26515 26538 26857
intro 26858
intro 26859
mp 2155 5592 5592
intro 26861
intro 26862
mp 2157 5592 26863
intro 26864
dne 26865
mp 2155 26860 26866
intro 26867
mp 2154 5592 5592
intro 26869
intro 26870
mp 2157 5592 26871
intro 26872
dne 26873
mp 2154 26868 26874
intro 26875
mp 2158 26876 5592
mp 26518 5592 26877
intro 26878
gen 26879
mp 2160 5592 26880
intro 26881
dne 26882
intro 26883
mp 2174 5592 5592
intro 26885
intro 26886
mp 2176 5592 26887
intro 26888
dne 26889
mp 2174 26884 26890
intro 26891
mp 2161 5592 5592
intro 26893
intro 26894
mp 2176 5592 26895
intro 26896
dne 26897
mp 2161 26892 26898
intro 26899
mp 2177 5592 5592
intro 26901
intro 26902
mp 2179 5592 26903
intro 26904
dne 26905
mp 2177 26900 26906
intro 26907
mp 2124 5592 5592
intro 26909
intro 26910
mp 2179 5592 26911
intro 26912
dne 26913
mp 2124 26908 26914
intro 26915
mp 2180 5592 5592
intro 26917
intro 26918
mp 2182 5592 26919
intro 26920
dne 26921
mp 2180 26916 26922
intro 26923
mp 2122 5592 5592
intro 26925
intro 26926
mp 2182 5592 26927
intro 26928
dne 26929
mp 2122 26924 26930
intro 26931
mp 2183 26932 5592
intro 26933
intro 26934
intro 26935
intro 26936
gen 26937
gen 26938
gen 26939
gen 26940
gen 26941
gen 26942
mp 4094 26454 26943
intro 26944
s 6
+ 26946 1
= 26947 127
imp 26948 89
all 26949
imp 26950 89
+ 3875 1787
= 184 26952
imp 26953 89
all 26954
imp 26955 89
imp 26956 1748
all 26957
all 26958
+ 3884 778
s 26960
* 26961 5
s 26962
= 360 26963
imp 26964 89
all 26965
imp 26966 89
* 1 26963
+ 26968 127
= 17 26969
imp 26970 89
all 26971
imp 26972 89
imp 26973 89
imp 26967 26974
imp 26975 89
imp 26976 89
imp 26959 26977
imp 26978 89
imp 26979 89
imp 262 26980
imp 26981 89
imp 26982 89
all 26983
imp 26984 89
imp 26985 89
all 26986
imp 26987 89
imp 26988 3936
imp 26989 89
imp 26990 89
all 26991
imp 26992 89
imp 26993 4002
all 26994
all 26995
imp 26951 26996
imp 4006 26997
all 26998
+ 4367 0
= 184 27000
imp 27001 89
all 27002
imp 27003 89
imp 27004 1748
all 27005
all 27006
+ 4375 0
s 27008
* 27009 5
s 27010
= 360 27011
imp 27012 89
all 27013
imp 27014 89
* 1 27011
+ 27016 127
= 17 27017
imp 27018 89
all 27019
imp 27020 89
imp 27021 89
imp 27015 27022
imp 27023 89
imp 27024 89
imp 27007 27025
imp 27026 89
imp 27027 89
imp 262 27028
imp 27029 89
imp 27030 89
all 27031
imp 27032 89
imp 27033 89
all 27034
imp 27035 89
imp 27036 3786
imp 27037 89
imp 27038 89
all 27039
imp 27040 89
imp 4403 4445
imp 27042 89
imp 27043 89
all 27044
imp 27045 89
imp 27046 119
imp 27041 27047
all 27048
all 27049
imp 417 27050
ind 4006
imp 3976 4316
imp 27053 89
imp 27054 89
all 27055
imp 27056 89
imp 4001 2491
imp 27057 27058
imp 6789 89
imp 22894 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
imp 22894 22928
imp 27066 89
imp 27067 89
all 27068
imp 27069 89
imp 27070 119
imp 27065 27071
all 27072
imp 23078 3612
imp 27074 89
imp 27075 89
all 27076
imp 27077 89
imp 23078 3639
imp 27079 89
imp 27080 89
all 27081
imp 27082 89
imp 27083 119
imp 27078 27084
all 27085
all 27086
spec 3649 964 5592
spec 27087 127 27088
spec 27073 5 27089
spec 27059 1 27090
imp 1895 4316
imp 27092 89
imp 27093 89
all 27094
imp 27095 89
+ 964 0
+ 2476 0
= 27098 1
= 1 2476
= 1941 4026
spec 66 127 5592
spec 27101 17 27102
refl 964
law 27104
subst 27100 964 2604 27103 27105
+ 2604 0
add0 2604
law 27108
= 27098 19077
refl 27097
law 27111
subst 27110 964 2604 27103 27112
subst 27099 27107 2604 27109 27113
subst 27099 2604 964 27106 27114
subst 27096 27097 964 27115 5592
mp 4408 27091 27116
mp 27046 27117 5592
intro 27118
intro 27119
gen 27120
gen 27121
intro 27122
mp 27051 27052 27123
+ 22859 541
= 184 27125
imp 27126 89
all 27127
imp 27128 89
imp 27129 1748
all 27130
all 27131
+ 4367 339
s 27133
* 27134 5
s 27135
= 360 27136
imp 27137 89
all 27138
imp 27139 89
* 1 27136
+ 27141 127
= 17 27142
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 27140 27147
imp 27148 89
imp 27149 89
imp 27132 27150
imp 27151 89
imp 27152 89
imp 262 27153
imp 27154 89
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
all 27159
imp 27160 89
imp 27161 22928
imp 27162 89
imp 27163 89
all 27164
imp 27165 89
imp 27166 89
all 27167
+ 23043 1538
= 184 27169
imp 27170 89
all 27171
imp 27172 89
imp 27173 1748
all 27174
all 27175
s 3876
* 27177 5
s 27178
= 360 27179
imp 27180 89
all 27181
imp 27182 89
* 1 27179
+ 27184 127
= 17 27185
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
imp 27183 27190
imp 27191 89
imp 27192 89
imp 27176 27193
imp 27194 89
imp 27195 89
imp 262 27196
imp 27197 89
imp 27198 89
all 27199
imp 27200 89
imp 27201 89
all 27202
imp 27203 89
imp 27204 3465
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
imp 27209 89
all 27210
imp 27211 89
spec 3474 2477 5592
spec 27212 142 27213
+ 4375 561
= 27215 0
imp 27216 423
= 64 26960
imp 27218 89
imp 4837 27219
imp 27220 89
imp 27221 89
all 27222
imp 27223 89
imp 27216 89
imp 27225 5865
imp 4771 27226
imp 27227 89
imp 27224 27228
imp 27229 89
imp 27230 89
imp 27217 27231
imp 27232 89
imp 27233 89
imp 4823 27234
imp 27235 89
imp 27236 89
all 27237
imp 27238 89
imp 2699 27239
imp 27240 6678
imp 27241 89
imp 27242 89
all 27243
= 26960 0
imp 27245 423
+ 4367 2015
= 64 27247
imp 27248 89
imp 827 27249
imp 27250 89
imp 27251 89
all 27252
imp 27253 89
imp 27245 89
imp 27255 1659
imp 413 27256
imp 27257 89
imp 27254 27258
imp 27259 89
imp 27260 89
imp 27246 27261
imp 27262 89
imp 27263 89
imp 884 27264
imp 27265 89
imp 27266 89
all 27267
imp 27268 89
imp 1645 27269
imp 27270 1677
imp 27271 89
imp 27272 89
all 27273
imp 27274 89
+ 2804 359
spec 1969 27276 5592
spec 27275 282 27277
= 13 127
imp 27204 23037
imp 27280 89
imp 27281 89
all 27282
imp 27283 89
+ 23084 1728
= 184 27285
imp 27286 89
all 27287
imp 27288 89
imp 27289 1748
all 27290
all 27291
s 27125
* 27293 5
s 27294
= 360 27295
imp 27296 89
all 27297
imp 27298 89
* 1 27295
+ 27300 127
= 17 27301
imp 27302 89
all 27303
imp 27304 89
imp 27305 89
imp 27299 27306
imp 27307 89
imp 27308 89
imp 27292 27309
imp 27310 89
imp 27311 89
imp 262 27312
imp 27313 89
imp 27314 89
all 27315
imp 27316 89
imp 27317 89
all 27318
imp 27319 89
imp 27320 5281
imp 27321 89
imp 27322 89
all 27323
imp 27324 89
imp 23119 21983
imp 27326 89
imp 27327 89
all 27328
imp 27329 89
imp 27330 2491
imp 27325 27331
+ 23133 2709
= 184 27333
imp 27334 89
all 27335
imp 27336 89
imp 27337 1748
all 27338
all 27339
s 27169
* 27341 5
s 27342
= 360 27343
imp 27344 89
all 27345
imp 27346 89
* 1 27343
+ 27348 127
= 17 27349
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 27347 27354
imp 27355 89
imp 27356 89
imp 27340 27357
imp 27358 89
imp 27359 89
imp 262 27360
imp 27361 89
imp 27362 89
all 27363
imp 27364 89
imp 27365 89
all 27366
imp 27367 89
imp 27368 12355
imp 27369 89
imp 27370 89
all 27371
imp 27372 89
imp 24318 119
imp 27373 27374
all 27375
= 1586 339
imp 27377 89
all 27378
imp 27379 89
= 1586 561
imp 27381 89
all 27382
imp 27383 89
= 4937 778
imp 27385 89
all 27386
imp 27387 89
imp 6819 6819
imp 27388 27389
spec 19855 450 19857
spec 27390 425 27391
spec 107 450 5592
mp 27384 27392 27393
s 561
+ 27395 1
= 27396 339
imp 27397 89
all 27398
imp 27399 89
= 1586 27395
imp 27401 89
all 27402
imp 27403 89
= 4937 19882
imp 27405 89
all 27406
imp 27407 89
+ 19882 1
= 27409 5
imp 27410 89
all 27411
imp 27412 89
imp 27413 6819
imp 27408 27414
spec 19855 786 19857
spec 27415 425 27416
spec 117 450 5592
mp 27404 27417 27418
mp 27400 27419 5592
mp 27380 27394 27420
mp 27380 5592 27421
spec 27376 5 27422
spec 27332 17 27423
mp 27284 27424 5592
mp 23083 27425 5592
subst 1639 5 17 27426 6713
imp 17118 27249
imp 27428 89
imp 27429 89
all 27430
imp 27431 89
imp 27255 5978
imp 5131 27433
imp 27434 89
imp 27432 27435
imp 27436 89
imp 27437 89
imp 27246 27438
imp 27439 89
imp 27440 89
imp 17104 27441
imp 27442 89
imp 27443 89
all 27444
imp 27445 89
imp 5951 27446
imp 27447 23291
imp 27448 89
imp 27449 206
= 334 561
imp 27451 89
all 27452
imp 27453 89
+ 4367 17
= 27455 0
imp 27456 423
+ 3875 127
= 64 27458
imp 27459 89
imp 17185 27460
imp 27461 89
imp 27462 89
all 27463
imp 27464 89
imp 27456 89
imp 27466 5207
imp 5201 27467
imp 27468 89
imp 27465 27469
imp 27470 89
imp 27471 89
imp 27457 27472
imp 27473 89
imp 27474 89
imp 17171 27475
imp 27476 89
imp 27477 89
all 27478
imp 27479 89
imp 5142 27480
imp 27481 23369
imp 27482 89
imp 27483 206
all 27484
imp 4549 27485
imp 338 27486
+ 18067 17
= 27488 0
imp 27489 423
+ 17206 127
= 64 27491
imp 27492 89
imp 17233 27493
imp 27494 89
imp 27495 89
all 27496
imp 27497 89
imp 27489 89
imp 27499 6264
imp 5759 27500
imp 27501 89
imp 27498 27502
imp 27503 89
imp 27504 89
imp 27490 27505
imp 27506 89
imp 27507 89
imp 17219 27508
imp 27509 89
imp 27510 89
all 27511
imp 27512 89
imp 6253 27513
imp 27514 23448
imp 27515 89
imp 27516 206
all 27517
imp 17033 27518
imp 338 27519
all 27520
spec 3873 425 5592
spec 27521 282 27522
spec 27487 450 27523
spec 513 142 5592
mp 27454 27524 27525
mp 27400 27526 5592
spec 27450 1 27527
mp 27242 27528 5592
subst 1631 1 0 27529 16185
subst 18606 0 1 27530 21047
subst 27279 17 5 27427 27531
+ 4375 282
s 27533
= 27534 0
imp 27535 423
= 64 3886
imp 27537 89
imp 4837 27538
imp 27539 89
imp 27540 89
all 27541
imp 27542 89
imp 27535 89
imp 27544 5865
imp 4771 27545
imp 27546 89
imp 27543 27547
imp 27548 89
imp 27549 89
imp 27536 27550
imp 27551 89
imp 27552 89
imp 4823 27553
imp 27554 89
imp 27555 89
all 27556
imp 27557 89
imp 2699 27558
imp 27559 6678
imp 27560 89
= 184 27341
imp 27562 89
all 27563
imp 27564 89
imp 27565 1748
all 27566
all 27567
s 27177
* 27569 5
s 27570
= 360 27571
imp 27572 89
all 27573
imp 27574 89
* 1 27571
+ 27576 127
= 17 27577
imp 27578 89
all 27579
imp 27580 89
imp 27581 89
imp 27575 27582
imp 27583 89
imp 27584 89
imp 27568 27585
imp 27586 89
imp 27587 89
imp 262 27588
imp 27589 89
imp 27590 89
all 27591
imp 27592 89
imp 27593 89
all 27594
imp 27595 89
imp 27596 22211
imp 27597 89
imp 27598 89
all 27599
imp 27600 89
s 27285
= 184 27602
imp 27603 89
all 27604
imp 27605 89
imp 27606 1748
all 27607
all 27608
s 27293
* 27610 5
s 27611
= 360 27612
imp 27613 89
all 27614
imp 27615 89
* 1 27612
+ 27617 127
= 17 27618
imp 27619 89
all 27620
imp 27621 89
imp 27622 89
imp 27616 27623
imp 27624 89
imp 27625 89
imp 27609 27626
imp 27627 89
imp 27628 89
imp 262 27629
imp 27630 89
imp 27631 89
all 27632
imp 27633 89
imp 27634 89
all 27635
imp 27636 89
imp 27637 22290
imp 27638 89
imp 27639 89
all 27640
imp 27641 89
= 3886 0
imp 27643 423
= 64 27134
imp 27645 89
imp 17118 27646
imp 27647 89
imp 27648 89
all 27649
imp 27650 89
imp 27643 89
imp 27652 5978
imp 5131 27653
imp 27654 89
imp 27651 27655
imp 27656 89
imp 27657 89
imp 27644 27658
imp 27659 89
imp 27660 89
imp 17104 27661
imp 27662 89
imp 27663 89
all 27664
imp 27665 89
imp 5951 27666
imp 27667 23291
imp 27668 89
imp 27669 23294
imp 27642 27670
imp 27325 27671
imp 27368 12271
imp 27673 89
imp 27674 89
all 27675
imp 27676 89
s 27333
= 184 27678
imp 27679 89
all 27680
imp 27681 89
imp 27682 1748
all 27683
all 27684
s 27341
* 27686 5
s 27687
= 360 27688
imp 27689 89
all 27690
imp 27691 89
* 1 27688
+ 27693 127
= 17 27694
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
imp 27692 27699
imp 27700 89
imp 27701 89
imp 27685 27702
imp 27703 89
imp 27704 89
imp 262 27705
imp 27706 89
imp 27707 89
all 27708
imp 27709 89
imp 27710 89
all 27711
imp 27712 89
imp 27713 12355
imp 27714 89
imp 27715 89
all 27716
imp 27717 89
= 27134 0
imp 27719 423
= 64 27177
imp 27721 89
imp 17185 27722
imp 27723 89
imp 27724 89
all 27725
imp 27726 89
imp 27719 89
imp 27728 5207
imp 5201 27729
imp 27730 89
imp 27727 27731
imp 27732 89
imp 27733 89
imp 27720 27734
imp 27735 89
imp 27736 89
imp 17171 27737
imp 27738 89
imp 27739 89
all 27740
imp 27741 89
imp 5142 27742
imp 27743 23369
imp 27744 89
imp 27745 23372
imp 27718 27746
imp 27677 27747
all 27748
+ 23929 3097
= 184 27750
imp 27751 89
all 27752
imp 27753 89
imp 27754 1748
all 27755
all 27756
* 27602 5
s 27758
= 360 27759
imp 27760 89
all 27761
imp 27762 89
* 1 27759
+ 27764 127
= 17 27765
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
imp 27763 27770
imp 27771 89
imp 27772 89
imp 27757 27773
imp 27774 89
imp 27775 89
imp 262 27776
imp 27777 89
imp 27778 89
all 27779
imp 27780 89
imp 27781 89
all 27782
imp 27783 89
imp 27784 12486
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
s 27750
= 184 27790
imp 27791 89
all 27792
imp 27793 89
imp 27794 1748
all 27795
all 27796
s 27602
* 27798 5
s 27799
= 360 27800
imp 27801 89
all 27802
imp 27803 89
* 1 27800
+ 27805 127
= 17 27806
imp 27807 89
all 27808
imp 27809 89
imp 27810 89
imp 27804 27811
imp 27812 89
imp 27813 89
imp 27797 27814
imp 27815 89
imp 27816 89
imp 262 27817
imp 27818 89
imp 27819 89
all 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
imp 27825 12528
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
= 27177 0
imp 27831 423
= 64 27293
imp 27833 89
imp 17233 27834
imp 27835 89
imp 27836 89
all 27837
imp 27838 89
imp 27831 89
imp 27840 6264
imp 5759 27841
imp 27842 89
imp 27839 27843
imp 27844 89
imp 27845 89
imp 27832 27846
imp 27847 89
imp 27848 89
imp 17219 27849
imp 27850 89
imp 27851 89
all 27852
imp 27853 89
imp 6253 27854
imp 27855 23448
imp 27856 89
imp 27857 3821
imp 27830 27858
imp 27789 27859
all 27860
all 27861
+ 24370 3126
= 184 27863
imp 27864 89
all 27865
imp 27866 89
imp 27867 1748
all 27868
all 27869
* 27678 5
s 27871
= 360 27872
imp 27873 89
all 27874
imp 27875 89
* 1 27872
+ 27877 127
= 17 27878
imp 27879 89
all 27880
imp 27881 89
imp 27882 89
imp 27876 27883
imp 27884 89
imp 27885 89
imp 27870 27886
imp 27887 89
imp 27888 89
imp 262 27889
imp 27890 89
imp 27891 89
all 27892
imp 27893 89
imp 27894 89
all 27895
imp 27896 89
imp 27897 3723
imp 27898 89
imp 27899 89
all 27900
imp 27901 89
s 27863
= 184 27903
imp 27904 89
all 27905
imp 27906 89
imp 27907 1748
all 27908
all 27909
s 27678
* 27911 5
s 27912
= 360 27913
imp 27914 89
all 27915
imp 27916 89
* 1 27913
+ 27918 127
= 17 27919
imp 27920 89
all 27921
imp 27922 89
imp 27923 89
imp 27917 27924
imp 27925 89
imp 27926 89
imp 27910 27927
imp 27928 89
imp 27929 89
imp 262 27930
imp 27931 89
imp 27932 89
all 27933
imp 27934 89
imp 27935 89
all 27936
imp 27937 89
imp 27938 3786
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
= 27293 0
imp 27944 423
= 64 27341
imp 27946 89
imp 1999 27947
imp 27948 89
imp 27949 89
all 27950
imp 27951 89
imp 27944 89
imp 27953 2007
imp 1529 27954
imp 27955 89
imp 27952 27956
imp 27957 89
imp 27958 89
imp 27945 27959
imp 27960 89
imp 27961 89
imp 3495 27962
imp 27963 89
imp 27964 89
all 27965
imp 27966 89
imp 3584 27967
imp 27968 3818
imp 27969 89
imp 27970 3821
imp 27943 27971
imp 27902 27972
all 27973
all 27974
all 27975
+ 2845 142
spec 3828 27977 5592
spec 27976 425 27978
spec 27862 5 27979
spec 27749 127 27980
spec 27672 1 27981
mp 27284 27982 5592
+ 2845 450
s 27977
= 27215 1
* 282 425
+ 142 27987
+ 51 27988
= 1 27534
= 27534 1
+ 27988 51
* 425 339
+ 282 27993
+ 27994 51
= 27995 1
+ 51 27987
+ 142 27997
spec 15642 27987 15648
+ 27987 51
+ 142 28000
+ 27993 51
+ 282 28002
= 28003 1530
+ 27993 1
+ 1 27993
= 28005 28006
spec 15 27987 5592
spec 28007 51 28008
refl 28001
law 28010
subst 28004 28000 27997 28009 28011
+ 27994 1
+ 282 28005
= 28013 28014
+ 17772 1
= 28016 15643
all 28017
spec 23 142 5592
spec 28018 27987 28019
spec 28015 51 28020
subst 27996 28001 27998 28012 28021
subst 27996 27998 27989 27999 28022
s 27988
= 1 27995
+ 27988 0
s 28026
+ 27994 0
s 28028
= 28029 208
add0 27988
law 28031
refl 28027
law 28033
subst 28030 28026 27988 28032 28034
addS 27988 0
law 28036
subst 27996 28027 28024 28035 28037
refl 27992
law 28039
subst 28025 27992 28024 28038 28040
= 27534 208
= 27533 1
+ 27987 142
spec 28007 142 28008
= 27533 15033
spec 20788 282 20789
refl 27977
law 28048
subst 28046 2845 27987 28047 28049
subst 28043 28044 27988 28045 28050
refl 27985
law 28052
subst 28042 27977 27988 28051 28053
subst 27991 28024 27992 28041 28054
subst 27991 27992 27989 28023 28055
subst 27990 27985 27989 28056 28053
+ 27987 15795
+ 27993 20385
= 28059 1
+ 51 28044
+ 27993 282
+ 51 28062
= 28063 334
refl 28061
law 28065
subst 28064 28044 27988 28045 28066
+ 27993 334
+ 51 28005
= 28068 28069
* 339 430
+ 28071 8
+ 28071 1
+ 5 28073
= 28072 28074
all 28075
spec 34 27987 5592
spec 28076 51 28077
spec 28070 142 28078
subst 28060 28061 27989 28067 28079
+ 27987 450
+ 27993 561
= 28082 28005
refl 28081
law 28084
subst 28083 450 15795 20463 28085
+ 1 561
= 27215 28087
refl 27984
law 28089
subst 28088 2845 27987 28047 28090
subst 27986 28081 28058 28086 28091
subst 27986 28058 27989 28080 28092
subst 27986 27989 27985 28057 28093
subst 22575 27984 27985 28094 5592
mp 27601 27983 28095
subst 21877 27984 27985 28094 5592
mp 27561 28096 28097
subst 7279 8 17 27532 28098
mp 19147 5592 28099
intro 28100
gen 28101
mp 27244 27278 28102
intro 28103
dne 28104
mp 37 5592 28105
intro 28106
gen 28107
mp 27168 27214 28108
intro 28109
dne 28110
intro 28111
intro 28112
gen 28113
gen 28114
intro 28115
intro 28116
gen 28117
mp 26999 27124 28118
gen 28119
gen 28120
mp 4009 26945 28121
intro 28122
= 912 1050
imp 28124 89
all 28125
imp 28126 89
imp 28127 89
= 59 2477
imp 28129 89
all 28130
imp 28131 89
imp 28132 89
= 3842 0
imp 28134 423
= 64 27977
imp 28136 89
imp 827 28137
imp 28138 89
imp 28139 89
all 28140
imp 28141 89
imp 28134 89
imp 28143 1659
imp 413 28144
imp 28145 89
imp 28142 28146
imp 28147 89
imp 28148 89
imp 28135 28149
imp 28150 89
imp 28151 89
imp 884 28152
imp 28153 89
imp 28154 89
all 28155
imp 28156 89
imp 1645 28157
imp 28158 1677
imp 28159 89
imp 28160 206
all 28161
imp 28133 28162
spec 3838 2252 5592
spec 28163 17 28164
imp 1147 201
imp 2533 28166
spec 12593 17 12594
spec 28167 1 28168
mp 1030 28169 5592
imp 207 1147
imp 1945 28171
spec 1373 17 5592
spec 28172 1 28173
= 912 964
imp 28175 89
all 28176
imp 28177 89
= 1941 2476
imp 28179 89
all 28180
imp 28181 89
= 1941 19149
imp 28183 89
all 28184
imp 28185 89
imp 28186 1945
imp 28182 28187
= 2002 18
imp 28189 89
all 28190
imp 28191 89
imp 28192 2006
imp 2074 28193
all 28194
spec 2332 17 5592
spec 28195 69 28196
spec 28188 1 28197
= 69 69
spec 28176 5 5592
refl 69
law 28201
mp 28199 28200 28202
intro 28203
mp 28178 28198 28204
mp 28127 28205 5592
mp 1658 28174 28206
spec 8352 1 8353
mp 338 28208 5592
mp 8350 28209 16879
intro 28210
mp 207 28207 28211
mp 136 28170 28212
mp 195 12584 28213
intro 28214
mp 28128 28165 28215
intro 28216
intro 28217
gen 28218
gen 28219
gen 28220
mp 3874 28123 28221
intro 28222
mp 1678 5592 16723
intro 28224
dne 28225
mp 1675 28226 5592
mp 206 5592 28227
intro 28228
imp 3555 206
= 70 127
imp 28231 89
all 28232
imp 28233 89
imp 28234 89
imp 1999 1934
imp 28236 89
imp 28237 89
all 28238
imp 28239 89
imp 1940 2007
imp 1529 28241
imp 28242 89
imp 28240 28243
imp 28244 89
imp 28245 89
imp 536 28246
imp 28247 89
imp 28248 89
imp 3495 28249
imp 28250 89
imp 28251 89
all 28252
imp 28253 89
imp 28254 206
all 28255
imp 1659 28256
spec 3834 5 5592
spec 28257 17 28258
mp 28235 28259 5592
spec 28230 1 28260
mp 1674 5592 5592
intro 28262
intro 28263
mp 1678 5592 28264
intro 28265
dne 28266
mp 1645 28267 5592
mp 1673 28261 28268
mp 206 5592 28269
intro 28270
mp 1675 28229 28271
intro 28272
dne 28273
intro 28274
gen 28275
intro 28276
gen 28277
gen 28278
mp 3839 28223 28279
intro 28280
imp 533 327
imp 535 327
imp 266 557
all 28284
all 28285
imp 28286 373
imp 28287 89
imp 28288 89
imp 262 28289
imp 28290 89
imp 28291 89
all 28292
imp 28293 89
imp 28294 89
all 28295
imp 28296 89
= 828 127
imp 28298 89
imp 28297 28299
imp 28300 89
imp 28301 89
all 28302
imp 28303 89
imp 2409 89
imp 1940 28305
imp 525 28306
imp 28307 89
imp 28304 28308
imp 28309 89
imp 28310 89
imp 28283 28311
imp 28312 89
imp 28313 89
imp 28282 28314
imp 28315 89
imp 1534 327
imp 1536 327
imp 266 1554
all 28319
all 28320
imp 28321 373
imp 28322 89
imp 28323 89
imp 262 28324
imp 28325 89
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
imp 28332 1648
imp 28333 89
imp 28334 89
all 28335
imp 28336 89
imp 28337 3483
imp 28338 89
imp 28339 89
imp 28318 28340
imp 28341 89
imp 28342 89
imp 28317 28343
imp 28344 89
imp 28345 535
imp 2086 28346
= 828 425
imp 28348 89
imp 4294 28349
imp 28350 89
imp 28351 89
all 28352
imp 28353 89
= 2747 127
imp 28355 89
all 28356
imp 28357 89
imp 28358 89
imp 2701 28359
imp 2688 28360
imp 28361 89
imp 28354 28362
imp 28363 89
imp 28364 89
imp 5953 28365
imp 28366 89
imp 28367 89
imp 4280 28368
imp 28369 89
= 142 5
imp 4157 28371
imp 28370 28372
all 28373
all 28374
= 828 339
imp 28376 89
imp 5854 28377
imp 28378 89
imp 28379 89
all 28380
imp 28381 89
= 5860 127
imp 28383 89
all 28384
imp 28385 89
imp 28386 89
imp 6109 28387
imp 4771 28388
imp 28389 89
imp 28382 28390
imp 28391 89
imp 28392 89
imp 8718 28393
imp 28394 89
imp 28395 89
imp 5840 28396
imp 28397 89
imp 25621 2223
imp 28398 28399
all 28400
all 28401
all 28402
imp 18031 2156
imp 28404 89
imp 28405 89
all 28406
imp 28407 89
imp 2166 26154
imp 5131 28409
imp 28410 89
imp 28408 28411
imp 28412 89
imp 28413 89
imp 2124 28414
imp 28415 89
imp 28416 89
imp 18329 28417
imp 28418 89
imp 17118 2201
imp 28420 89
imp 28421 89
all 28422
imp 28423 89
imp 2166 5978
imp 5131 28425
imp 28426 89
imp 28424 28427
imp 28428 89
imp 28429 89
imp 2185 28430
imp 28431 89
imp 28432 89
imp 17104 28433
imp 28434 89
imp 28435 2223
imp 28419 28436
all 28437
all 28438
all 28439
all 28440
spec 2230 127 5592
spec 28441 17 28442
spec 28403 5 28443
spec 28375 1 28444
spec 2226 0 28445
spec 28347 17 28446
mp 1957 28447 5592
mp 28282 5592 19064
mp 28283 5592 19064
imp 266 446
all 28451
all 28452
imp 28453 306
imp 28454 89
imp 28455 89
imp 262 28456
imp 28457 89
imp 28458 89
all 28459
imp 28460 89
imp 28461 89
all 28462
imp 28463 89
= 14393 17
imp 28465 89
imp 28464 28466
imp 28467 89
spec 28302 51 5592
spec 317 127 5592
mp 28464 5592 28470
spec 56 17 5592
mp 28465 28471 28472
intro 28473
mp 28468 28469 28474
intro 28475
mp 28304 5592 28476
intro 20189
mp 28307 28477 28478
intro 28479
mp 28310 28450 28480
intro 28481
mp 28313 28449 28482
intro 28483
mp 28316 28448 28484
mp 423 5592 28485
intro 28486
gen 28487
mp 1959 5592 28488
intro 28489
dne 28490
intro 28491
gen 28492
intro 28493
gen 28494
gen 28495
mp 3835 28281 28496
intro 28497
= 17 150
imp 23219 4316
imp 28500 89
imp 28501 89
all 28502
= 127 148
= 1 1726
spec 15634 17 15635
refl 148
law 28507
subst 28505 148 14942 28506 28508
imp 2706 2700
imp 535 2700
imp 1732 2725
all 28512
all 28513
imp 28514 5181
imp 28515 89
imp 28516 89
imp 262 28517
imp 28518 89
imp 28519 89
all 28520
imp 28521 89
imp 28522 89
all 28523
imp 28524 89
imp 28525 1934
imp 28526 89
imp 28527 89
all 28528
imp 28529 89
imp 28530 16802
imp 28531 89
imp 28532 89
imp 28511 28533
imp 28534 89
imp 28535 89
imp 28510 28536
imp 28537 89
imp 28538 89
all 28539
imp 28540 89
imp 2981 28541
imp 2983 2123
imp 28543 89
imp 28542 28544
imp 28545 89
imp 22977 1536
imp 2739 22980
imp 28548 89
imp 28549 89
all 28550
imp 28551 89
imp 22986 2789
imp 2688 28553
imp 28554 89
imp 28552 28555
imp 28556 89
imp 28557 89
imp 28547 28558
imp 28559 89
imp 28560 89
imp 2707 28561
imp 28562 89
imp 28563 89
all 28564
imp 28565 89
imp 2981 28566
imp 28567 2985
imp 28568 89
* 2015 17
= 28570 0
imp 28571 2123
* 1787 127
= 64 28573
imp 28574 89
imp 4294 28575
imp 28576 89
imp 28577 89
all 28578
imp 28579 89
imp 28571 89
imp 28581 2789
imp 2688 28582
imp 28583 89
imp 28580 28584
imp 28585 89
imp 28586 89
imp 28572 28587
imp 28588 89
imp 28589 89
imp 4280 28590
imp 28591 89
imp 28592 89
all 28593
imp 28594 89
imp 2981 28595
imp 28596 4313
imp 28597 89
= 28573 0
imp 28599 2700
* 1752 142
= 64 28601
imp 28602 89
imp 26825 28603
imp 28604 89
imp 28605 89
all 28606
imp 28607 89
imp 28599 89
imp 28609 5865
imp 4771 28610
imp 28611 89
imp 28608 28612
imp 28613 89
imp 28614 89
imp 28600 28615
imp 28616 89
imp 28617 89
imp 26814 28618
imp 28619 89
imp 28620 89
all 28621
imp 28622 89
imp 2699 28623
imp 5881 2123
imp 28625 89
imp 28624 28626
imp 28627 89
imp 23343 2123
imp 17448 23346
imp 28630 89
imp 28631 89
all 28632
imp 28633 89
imp 23352 5865
imp 4771 28635
imp 28636 89
imp 28634 28637
imp 28638 89
imp 28639 89
imp 28629 28640
imp 28641 89
imp 28642 89
imp 17434 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 2699 28648
imp 5881 1536
imp 28650 89
imp 28649 28651
imp 28652 89
imp 4837 1648
imp 28654 89
imp 28655 89
all 28656
imp 28657 89
imp 1654 5865
imp 4771 28659
imp 28660 89
imp 28658 28661
imp 28662 89
imp 28663 89
imp 1646 28664
imp 28665 89
imp 28666 89
imp 4823 28667
imp 28668 89
imp 28669 89
all 28670
imp 28671 89
imp 2699 28672
imp 28673 6678
imp 28674 89
= 142 128
imp 28675 28676
imp 28653 28677
imp 28628 28678
= 28601 0
imp 28680 4544
* 3729 282
= 64 28682
imp 28683 89
imp 18141 28684
imp 28685 89
imp 28686 89
all 28687
imp 28688 89
imp 28680 89
imp 28690 5978
imp 5131 28691
imp 28692 89
imp 28689 28693
imp 28694 89
imp 28695 89
imp 28681 28696
imp 28697 89
imp 28698 89
imp 23693 28699
imp 28700 89
imp 28701 89
all 28702
imp 28703 89
imp 5951 28704
imp 28705 23712
imp 28706 89
imp 23422 535
imp 5651 23425
imp 28709 89
imp 28710 89
all 28711
imp 28712 89
imp 23431 5978
imp 5131 28714
imp 28715 89
imp 28713 28716
imp 28717 89
imp 28718 89
imp 28708 28719
imp 28720 89
imp 28721 89
imp 5619 28722
imp 28723 89
imp 28724 89
all 28725
imp 28726 89
imp 5951 28727
imp 28728 21875
imp 28729 89
imp 28435 89
all 28731
imp 28732 89
imp 5951 28733
imp 28734 23291
imp 28735 89
imp 28736 8961
imp 28730 28737
imp 28707 28738
all 28739
= 28682 0
imp 28741 1536
* 3267 425
= 64 28743
imp 28744 89
imp 5301 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
imp 28741 89
imp 28751 5207
imp 5201 28752
imp 28753 89
imp 28750 28754
imp 28755 89
imp 28756 89
imp 28742 28757
imp 28758 89
imp 28759 89
imp 5287 28760
imp 28761 89
imp 28762 89
all 28763
imp 28764 89
imp 5142 28765
imp 28766 5320
imp 28767 89
imp 23501 535
imp 5703 23504
imp 28770 89
imp 28771 89
all 28772
imp 28773 89
imp 23510 5207
imp 5201 28775
imp 28776 89
imp 28774 28777
imp 28778 89
imp 28779 89
imp 28769 28780
imp 28781 89
imp 28782 89
imp 5687 28783
imp 28784 89
imp 28785 89
all 28786
imp 28787 89
imp 5142 28788
imp 28789 6126
imp 28790 89
imp 5142 25740
imp 28792 23369
imp 28793 89
imp 28794 2958
imp 28791 28795
imp 28768 28796
all 28797
all 28798
* 3267 142
= 28800 0
imp 28801 1536
* 3134 282
= 64 28803
imp 28804 89
imp 12333 28805
imp 28806 89
imp 28807 89
all 28808
imp 28809 89
imp 28801 89
imp 28811 6264
imp 5759 28812
imp 28813 89
imp 28810 28814
imp 28815 89
imp 28816 89
imp 28802 28817
imp 28818 89
imp 28819 89
imp 12319 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 6253 28825
imp 28826 12352
imp 28827 89
= 3267 0
imp 28829 535
= 64 3134
imp 28831 89
imp 5790 28832
imp 28833 89
imp 28834 89
all 28835
imp 28836 89
imp 28829 89
imp 28838 6264
imp 5759 28839
imp 28840 89
imp 28837 28841
imp 28842 89
imp 28843 89
imp 28830 28844
imp 28845 89
imp 28846 89
imp 5755 28847
imp 28848 89
imp 28849 89
all 28850
imp 28851 89
imp 6253 28852
imp 28853 6282
imp 28854 89
imp 17233 2201
imp 28856 89
imp 28857 89
all 28858
imp 28859 89
imp 2166 6264
imp 5759 28861
imp 28862 89
imp 28860 28863
imp 28864 89
imp 28865 89
imp 2185 28866
imp 28867 89
imp 28868 89
imp 17219 28869
imp 28870 89
imp 28871 89
all 28872
imp 28873 89
imp 6253 28874
imp 28875 23448
imp 28876 89
imp 28877 2958
imp 28855 28878
imp 28828 28879
all 28880
all 28881
all 28882
imp 207 28883
imp 22986 28884
imp 12506 2885
imp 28886 89
imp 28887 89
all 28888
imp 28889 89
imp 2853 6433
imp 6427 28891
imp 28892 89
imp 28890 28893
imp 28894 89
imp 28895 89
imp 2883 28896
imp 28897 89
imp 28898 89
imp 12492 28899
imp 28900 89
imp 28901 89
all 28902
imp 28903 89
imp 6382 28904
imp 28905 12525
imp 28906 89
imp 6418 2907
imp 28908 89
imp 28909 89
all 28910
imp 28911 89
imp 2701 6433
imp 6427 28913
imp 28914 89
imp 28912 28915
imp 28916 89
imp 28917 89
imp 2905 28918
imp 28919 89
imp 28920 89
imp 6388 28921
imp 28922 89
imp 28923 89
all 28924
imp 28925 89
imp 6382 28926
imp 28927 6451
imp 28928 89
imp 6923 2958
imp 28929 28930
imp 28907 28931
all 28932
all 28933
all 28934
imp 207 28935
imp 2882 28936
all 28937
spec 3007 282 5592
spec 28938 778 28939
spec 28885 5 28940
mp 22957 28941 24697
= 0 5
spec 8352 5 8353
= 593 1754
imp 28945 89
all 28946
imp 28947 89
+ 1759 142
= 17 28949
imp 28950 89
all 28951
imp 28952 89
imp 28953 89
imp 28948 28954
imp 28955 89
imp 28956 89
imp 1751 28957
imp 28958 89
imp 28959 89
imp 262 28960
imp 28961 89
imp 28962 89
all 28963
imp 28964 89
imp 28965 89
all 28966
imp 28967 89
imp 5127 338
spec 3059 425 5592
spec 28969 5 28970
mp 28968 28971 5592
mp 417 28944 28972
mp 28943 28973 16860
intro 28974
mp 2882 28942 28975
spec 28799 127 28976
spec 28740 17 28977
spec 28679 142 28978
imp 26825 3439
imp 28980 89
imp 28981 89
all 28982
imp 28983 89
imp 28984 6775
imp 28985 89
imp 28986 89
imp 5149 28987
imp 28988 89
imp 28989 89
imp 26814 28990
imp 28991 89
imp 28992 89
all 28993
imp 28994 89
imp 2699 28995
imp 28996 28626
imp 28997 89
s 28601
+ 28999 1
= 29000 19997
imp 29001 89
all 29002
imp 29003 89
+ 20002 28601
= 17 29005
imp 29006 89
all 29007
imp 29008 89
imp 29009 89
imp 29004 29010
imp 29011 89
imp 29012 89
imp 23195 29013
imp 29014 89
imp 29015 89
imp 262 29016
imp 29017 89
imp 29018 89
all 29019
imp 29020 89
imp 29021 89
all 29022
imp 29023 89
= 593 23239
imp 29025 89
all 29026
imp 29027 89
+ 23244 142
= 17 29029
imp 29030 89
all 29031
imp 29032 89
imp 29033 89
imp 29028 29034
imp 29035 89
imp 29036 89
imp 23236 29037
imp 29038 89
imp 29039 89
imp 262 29040
imp 29041 89
imp 29042 89
all 29043
imp 29044 89
imp 29045 89
all 29046
imp 29047 89
imp 23264 119
imp 29048 29049
= 593 23312
imp 29051 89
all 29052
imp 29053 89
+ 23317 142
= 17 29055
imp 29056 89
all 29057
imp 29058 89
imp 29059 89
imp 29054 29060
imp 29061 89
imp 29062 89
imp 23309 29063
imp 29064 89
imp 29065 89
imp 262 29066
imp 29067 89
imp 29068 89
all 29069
imp 29070 89
imp 29071 89
all 29072
imp 29073 89
imp 23337 119
imp 29074 29075
all 29076
spec 3075 778 5592
spec 29077 1 29078
spec 29050 1478 29079
mp 23219 29080 5592
* 3729 127
s 29082
+ 29083 1
= 29084 23239
imp 29085 89
all 29086
imp 29087 89
+ 23244 29082
= 17 29089
imp 29090 89
all 29091
imp 29092 89
imp 29093 89
imp 29088 29094
imp 29095 89
imp 29096 89
imp 23236 29097
imp 29098 89
imp 29099 89
imp 262 29100
imp 29101 89
imp 29102 89
all 29103
imp 29104 89
imp 29105 89
all 29106
imp 29107 89
imp 5127 29108
spec 1927 425 5592
spec 29109 5 29110
mp 28968 29111 5592
mp 29024 29081 29112
subst 28998 1 1478 29113 5592
mp 28598 28979 29114
mp 28569 29115 5592
mp 28546 29116 5592
subst 7279 14942 148 28509 29117
intro 29118
mp 4315 5592 5592
intro 29120
intro 29121
mp 28500 5592 29122
intro 29123
dne 29124
mp 4315 29119 29125
intro 29126
mp 23219 5592 5592
intro 29128
intro 29129
mp 28500 5592 29130
intro 29131
dne 29132
mp 23219 29127 29133
intro 29134
mp 28501 29135 5592
mp 28504 5592 29136
intro 29137
gen 29138
mp 28503 5592 29139
intro 29140
dne 29141
intro 29142
mp 3722 5592 5592
intro 29144
intro 29145
mp 3724 5592 29146
intro 29147
dne 29148
mp 3722 29143 29149
intro 29150
mp 3674 5592 5592
intro 29152
intro 29153
mp 3724 5592 29154
intro 29155
dne 29156
mp 3674 29151 29157
intro 29158
mp 3725 29159 5592
mp 28499 5592 29160
intro 29161
gen 29162
mp 3727 5592 29163
intro 29164
dne 29165
intro 29166
intro 29167
intro 29168
gen 29169
gen 29170
gen 29171
gen 29172
gen 29173
mp 3829 28498 29174
intro 29175
imp 3674 3786
imp 29177 89
imp 29178 89
all 29179
imp 16810 89
all 29181
imp 29182 89
imp 2981 29183
imp 29184 2995
imp 29185 89
imp 29186 7279
imp 28546 29187
imp 4801 1648
imp 29189 89
imp 29190 89
all 29191
imp 29192 89
imp 29193 28661
imp 29194 89
imp 29195 89
imp 1537 29196
imp 29197 89
imp 29198 89
imp 4767 29199
imp 29200 89
imp 29201 89
all 29202
imp 29203 89
imp 2699 29204
imp 29205 22925
imp 29206 89
imp 28675 119
imp 29207 29208
all 29209
spec 3565 1 5592
spec 3564 142 29211
spec 29210 127 29212
spec 29188 17 29213
imp 28525 3439
imp 29215 89
imp 29216 89
all 29217
imp 29218 89
imp 29219 3921
imp 29220 89
imp 29221 89
imp 5149 29222
imp 29223 89
imp 29224 89
imp 28510 29225
imp 29226 89
imp 29227 89
all 29228
imp 29229 89
imp 2981 29230
imp 29231 28544
imp 29232 89
imp 5244 2491
imp 1779 29234
imp 5127 119
imp 5434 29236
all 29237
spec 3075 282 5592
spec 29238 5 29239
spec 29235 1 29240
mp 1814 29241 5592
mp 3674 29242 5592
subst 29233 5 1 29243 5592
mp 3722 29214 29244
mp 3785 29245 5592
intro 29246
mp 3785 5592 5592
intro 29248
intro 29249
mp 29177 5592 29250
intro 29251
dne 29252
mp 3785 29247 29253
intro 29254
mp 29177 5592 29154
intro 29256
dne 29257
mp 3674 29255 29258
intro 29259
mp 29178 29260 5592
mp 19147 5592 29261
intro 29262
gen 29263
mp 29180 5592 29264
intro 29265
dne 29266
intro 29267
mp 3611 5592 5592
intro 29269
intro 29270
mp 3613 5592 29271
intro 29272
dne 29273
mp 3611 29268 29274
intro 29275
mp 3577 5592 5592
intro 29277
intro 29278
mp 3613 5592 29279
intro 29280
dne 29281
mp 3577 29276 29282
intro 29283
mp 3614 29284 5592
mp 37 5592 29285
intro 29286
gen 29287
mp 3616 5592 29288
intro 29289
dne 29290
intro 29291
intro 29292
gen 29293
gen 29294
gen 29295
gen 29296
mp 3650 29176 29297
intro 29298
mp 3557 5592 5592
intro 29300
intro 29301
mp 3559 5592 29302
intro 29303
dne 29304
mp 3460 29305 5592
subst 1631 1 0 29306 16185
mp 3461 5592 5592
intro 29308
intro 29309
mp 3538 5592 29310
intro 29311
dne 29312
mp 3460 29313 5592
subst 2491 0 1 29307 29314
mp 119 5592 29315
intro 29316
imp 2042 2907
imp 29318 89
imp 29319 89
all 29320
imp 29321 89
imp 2701 2007
imp 1529 29323
imp 29324 89
imp 29322 29325
imp 29326 89
imp 29327 89
imp 2708 29328
imp 29329 89
imp 29330 89
imp 3585 29331
imp 29332 89
imp 29333 89
all 29334
imp 29335 89
imp 1999 2907
imp 29337 89
imp 29338 89
all 29339
imp 29340 89
imp 29341 29325
imp 29342 89
imp 29343 89
imp 4144 29344
imp 29345 89
imp 29346 89
imp 3495 29347
imp 29348 89
imp 29349 89
all 29350
imp 29351 89
imp 29352 2491
imp 29336 29353
imp 4423 6103
imp 29355 89
imp 29356 89
all 29357
imp 29358 89
imp 6109 2211
imp 2165 29360
imp 29361 89
imp 29359 29362
imp 29363 89
imp 29364 89
imp 4545 29365
imp 29366 89
imp 29367 89
imp 4409 29368
imp 29369 89
imp 29370 89
all 29371
imp 29372 89
imp 2199 6103
imp 29374 89
imp 29375 89
all 29376
imp 29377 89
imp 29378 29362
imp 29379 89
imp 29380 89
imp 4563 29381
imp 29382 89
imp 29383 89
imp 2184 29384
imp 29385 89
imp 29386 89
all 29387
imp 29388 89
imp 29389 119
imp 29373 29390
all 29391
imp 2941 1648
imp 29393 89
imp 29394 89
all 29395
imp 29396 89
imp 29397 5472
imp 29398 89
imp 29399 89
imp 1646 29400
imp 29401 89
imp 29402 89
imp 2927 29403
imp 29404 89
imp 29405 89
all 29406
imp 29407 89
imp 29408 119
imp 5483 29409
all 29410
all 29411
spec 3516 17 5592
spec 29412 127 29413
spec 29392 5 29414
spec 29354 1 29415
mp 3537 5592 5592
intro 29417
intro 29418
mp 3538 5592 29419
intro 29420
dne 29421
mp 2676 29422 5592
mp 3536 29416 29423
mp 3556 5592 5592
intro 29425
intro 29426
mp 3559 5592 29427
intro 29428
dne 29429
mp 2676 29430 5592
mp 3555 29424 29431
mp 119 5592 29432
intro 29433
mp 3460 29317 29434
intro 29435
dne 29436
intro 29437
intro 29438
gen 29439
gen 29440
gen 29441
gen 29442
mp 3566 29299 29443
intro 29444
imp 4423 2201
imp 29446 89
imp 29447 89
all 29448
imp 29449 89
imp 29450 2214
imp 29451 89
imp 29452 89
imp 2765 29453
imp 29454 89
imp 29455 89
imp 4409 29456
imp 29457 89
imp 29458 89
all 29459
= 2063 282
imp 29461 89
imp 2154 29462
imp 29463 89
imp 29464 89
all 29465
imp 29466 89
= 2167 17
imp 29468 89
all 29469
imp 29470 89
imp 29471 89
imp 2166 29472
imp 2165 29473
imp 29474 89
imp 29467 29475
imp 29476 89
imp 29477 89
imp 2124 29478
imp 29479 89
imp 29480 89
imp 2122 29481
imp 29482 89
imp 2739 2907
imp 29484 89
imp 29485 89
all 29486
imp 29487 89
imp 29488 2915
imp 29489 89
imp 29490 89
imp 2708 29491
imp 29492 89
imp 29493 89
imp 2707 29494
imp 29495 89
imp 29496 19167
imp 28370 29497
= 4026 339
imp 29499 89
imp 26825 29500
imp 29501 89
imp 29502 89
all 29503
imp 29504 89
= 5860 142
imp 29506 89
all 29507
imp 29508 89
imp 29509 89
imp 6109 29510
imp 4771 29511
imp 29512 89
imp 29505 29513
imp 29514 89
imp 29515 89
imp 18226 29516
imp 29517 89
imp 29518 89
imp 26814 29519
imp 29520 89
imp 25621 19185
imp 29521 29522
all 29523
imp 5620 4544
imp 18141 26144
imp 29526 89
imp 29527 89
all 29528
imp 29529 89
imp 29530 26157
imp 29531 89
imp 29532 89
imp 29525 29533
imp 29534 89
imp 29535 89
imp 23693 29536
imp 29537 89
imp 25680 19205
imp 29538 29539
all 29540
all 29541
imp 5301 26209
imp 29543 89
imp 29544 89
all 29545
imp 29546 89
imp 29547 26222
imp 29548 89
imp 29549 89
imp 17900 29550
imp 29551 89
imp 29552 89
imp 5287 29553
imp 29554 89
imp 17185 7959
imp 29556 89
imp 29557 89
all 29558
imp 29559 89
imp 7965 5207
imp 5201 29561
imp 29562 89
imp 29560 29563
imp 29564 89
imp 29565 89
imp 7943 29566
imp 29567 89
imp 29568 89
imp 17171 29569
imp 29570 89
imp 29571 2223
imp 29555 29572
all 29573
all 29574
all 29575
imp 12333 2156
imp 29577 89
imp 29578 89
all 29579
imp 29580 89
imp 2166 26307
imp 5759 29582
imp 29583 89
imp 29581 29584
imp 29585 89
imp 29586 89
imp 2124 29587
imp 29588 89
imp 29589 89
imp 12319 29590
imp 29591 89
imp 28871 2223
imp 29592 29593
all 29594
all 29595
all 29596
all 29597
spec 2230 282 5592
spec 29598 142 29599
spec 29576 127 29600
spec 29542 5 29601
spec 29524 17 29602
spec 29498 1 29603
mp 29483 29604 5592
mp 29458 29605 5592
mp 19147 5592 29606
intro 29607
gen 29608
mp 29460 5592 29609
intro 29610
dne 29611
mp 37 5592 29612
intro 29613
gen 29614
mp 3493 5592 29615
intro 29616
dne 29617
intro 29618
intro 29619
gen 29620
gen 29621
gen 29622
gen 29623
mp 3517 29445 29624
intro 29625
imp 3046 89
all 29627
spec 1931 5 5592
imp 3644 89
all 29630
imp 29631 89
imp 2676 1960
imp 29633 3558
imp 29634 89
imp 29635 89
all 29636
spec 1969 1 5592
spec 1968 5 29638
imp 3674 4445
imp 29640 89
imp 29641 89
all 29642
imp 29643 89
imp 29644 89
all 29645
imp 29646 89
spec 29645 1 5592
imp 1817 1493
imp 29649 89
imp 29650 89
imp 262 29651
imp 29652 89
imp 29653 89
all 29654
imp 29655 89
imp 29656 89
all 29657
imp 29658 89
imp 29659 29636
imp 29660 89
spec 3642 5 5592
mp 29659 5592 5592
mp 29635 29663 5592
intro 29664
mp 29661 29662 29665
intro 29666
mp 3644 29648 29667
intro 29668
mp 29647 5592 29669
intro 29670
gen 29671
mp 29637 29639 29672
intro 29673
dne 29674
mp 29632 5592 29675
intro 29676
gen 29677
mp 29628 29629 29678
intro 29679
dne 29680
gen 29681
gen 29682
mp 3475 29626 29683
intro 29684
* 2476 17
= 29686 1
* 69 127
* 964 142
= 29689 1
* 1336 127
= 15527 4538
+ 2816 1
= 29693 425
imp 29694 89
all 29695
imp 29696 89
imp 29697 2123
= 2117 2815
imp 29699 89
all 29700
imp 29701 89
= 3087 3376
= 184 14610
imp 29704 89
all 29705
imp 29706 89
imp 29707 1748
all 29708
all 29709
* 14563 5
s 29711
= 1586 29712
imp 29713 89
all 29714
imp 29715 89
* 1 29712
+ 29717 282
= 17 29718
imp 29719 89
all 29720
imp 29721 89
imp 29722 89
imp 29716 29723
imp 29724 89
imp 29725 89
imp 29710 29726
imp 29727 89
imp 29728 89
imp 262 29729
imp 29730 89
imp 29731 89
all 29732
imp 29733 89
imp 29734 89
all 29735
imp 29736 89
imp 29737 3170
imp 29738 89
imp 29739 89
imp 29703 29740
imp 29741 89
imp 29742 89
all 29743
imp 29744 89
imp 29745 89
all 29746
imp 29747 89
imp 29748 89
all 29749
imp 29750 89
imp 29751 89
all 29752
imp 29753 89
imp 29702 29754
imp 29755 89
imp 29698 29756
imp 29757 89
= 12915 3209
+ 1728 1538
= 184 29760
imp 29761 89
all 29762
imp 29763 89
imp 29764 1748
all 29765
all 29766
* 13689 5
s 29768
= 593 29769
imp 29770 89
all 29771
imp 29772 89
* 1 29769
+ 29774 142
= 17 29775
imp 29776 89
all 29777
imp 29778 89
imp 29779 89
imp 29773 29780
imp 29781 89
imp 29782 89
imp 29767 29783
imp 29784 89
imp 29785 89
imp 262 29786
imp 29787 89
imp 29788 89
all 29789
imp 29790 89
imp 29791 89
all 29792
imp 29793 89
* 70 142
= 29795 5
imp 5244 29796
imp 3348 29797
imp 29794 29798
imp 29759 29799
imp 29758 29800
+ 3385 1
= 29802 339
imp 29803 89
all 29804
imp 29805 89
imp 29806 2700
= 2702 3384
imp 29808 89
all 29809
imp 29810 89
= 6011 29760
= 184 14667
imp 29813 89
all 29814
imp 29815 89
imp 29816 1748
all 29817
all 29818
* 14568 5
s 29820
= 1586 29821
imp 29822 89
all 29823
imp 29824 89
* 1 29821
+ 29826 282
= 17 29827
imp 29828 89
all 29829
imp 29830 89
imp 29831 89
imp 29825 29832
imp 29833 89
imp 29834 89
imp 29819 29835
imp 29836 89
imp 29837 89
imp 262 29838
imp 29839 89
imp 29840 89
all 29841
imp 29842 89
imp 29843 89
all 29844
imp 29845 89
imp 29846 6080
imp 29847 89
imp 29848 89
imp 29812 29849
imp 29850 89
imp 29851 89
all 29852
imp 29853 89
imp 29854 89
all 29855
imp 29856 89
imp 29857 89
all 29858
imp 29859 89
imp 29860 89
all 29861
imp 29862 89
imp 29811 29863
imp 29864 89
imp 29807 29865
imp 29866 89
= 12882 2815
= 184 3231
imp 29869 89
all 29870
imp 29871 89
imp 29872 1748
all 29873
all 29874
s 3376
* 29876 5
s 29877
= 1586 29878
imp 29879 89
all 29880
imp 29881 89
* 1 29878
+ 29883 282
= 17 29884
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
imp 29882 29889
imp 29890 89
imp 29891 89
imp 29875 29892
imp 29893 89
imp 29894 89
imp 262 29895
imp 29896 89
imp 29897 89
all 29898
imp 29899 89
imp 29900 89
all 29901
imp 29902 89
* 59 282
= 29904 17
imp 5127 29905
imp 28968 29906
imp 29903 29907
imp 29868 29908
imp 29867 29909
all 29910
+ 13689 1
= 29912 430
imp 29913 89
all 29914
imp 29915 89
imp 29916 4544
= 4762 2807
imp 29918 89
all 29919
imp 29920 89
= 6157 3231
+ 6159 5760
= 184 29923
imp 29924 89
all 29925
imp 29926 89
imp 29927 1748
all 29928
all 29929
* 14611 5
s 29931
= 1586 29932
imp 29933 89
all 29934
imp 29935 89
* 1 29932
+ 29937 282
= 17 29938
imp 29939 89
all 29940
imp 29941 89
imp 29942 89
imp 29936 29943
imp 29944 89
imp 29945 89
imp 29930 29946
imp 29947 89
imp 29948 89
imp 262 29949
imp 29950 89
imp 29951 89
all 29952
imp 29953 89
imp 29954 89
all 29955
imp 29956 89
* 59 1538
= 29958 17
imp 29959 89
imp 1828 29960
imp 29961 89
imp 29962 89
imp 6218 29963
imp 29964 89
imp 29965 89
imp 29957 29966
imp 29967 89
imp 29968 89
imp 29922 29969
imp 29970 89
imp 29971 89
all 29972
imp 29973 89
imp 29974 89
all 29975
imp 29976 89
imp 29977 89
all 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
imp 29921 29983
imp 29984 89
imp 29917 29985
imp 29986 89
= 12892 3384
= 184 14562
imp 29989 89
all 29990
imp 29991 89
imp 29992 1748
all 29993
all 29994
s 29760
* 29996 5
s 29997
= 1586 29998
imp 29999 89
all 30000
imp 30001 89
* 1 29998
+ 30003 282
= 17 30004
imp 30005 89
all 30006
imp 30007 89
imp 30008 89
imp 30002 30009
imp 30010 89
imp 30011 89
imp 29995 30012
imp 30013 89
imp 30014 89
imp 262 30015
imp 30016 89
imp 30017 89
all 30018
imp 30019 89
imp 30020 89
all 30021
imp 30022 89
imp 8695 5436
imp 5434 30024
imp 30023 30025
imp 29988 30026
imp 29987 30027
all 30028
all 30029
+ 29876 1
= 30031 541
imp 30032 89
all 30033
imp 30034 89
imp 30035 5620
= 5614 3376
imp 30037 89
all 30038
imp 30039 89
+ 2709 127
= 30041 14562
+ 6315 6159
= 184 30043
imp 30044 89
all 30045
imp 30046 89
imp 30047 1748
all 30048
all 30049
* 14668 5
s 30051
= 1586 30052
imp 30053 89
all 30054
imp 30055 89
* 1 30052
+ 30057 282
= 17 30058
imp 30059 89
all 30060
imp 30061 89
imp 30062 89
imp 30056 30063
imp 30064 89
imp 30065 89
imp 30050 30066
imp 30067 89
imp 30068 89
imp 262 30069
imp 30070 89
imp 30071 89
all 30072
imp 30073 89
imp 30074 89
all 30075
imp 30076 89
= 593 6169
imp 30078 89
all 30079
imp 30080 89
+ 6174 142
= 17 30082
imp 30083 89
all 30084
imp 30085 89
imp 30086 89
imp 30081 30087
imp 30088 89
imp 30089 89
imp 6166 30090
imp 30091 89
imp 30092 89
imp 262 30093
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
all 30099
imp 30100 89
* 59 1728
= 30102 17
imp 30103 89
imp 1828 30104
imp 30105 89
imp 30106 89
imp 30101 30107
imp 30108 89
imp 30109 89
imp 30077 30110
imp 30111 89
imp 30112 89
imp 30042 30113
imp 30114 89
imp 30115 89
all 30116
imp 30117 89
imp 30118 89
all 30119
imp 30120 89
imp 30121 89
all 30122
imp 30123 89
imp 30124 89
all 30125
imp 30126 89
imp 30040 30127
imp 30128 89
imp 30036 30129
imp 30130 89
imp 1828 3296
imp 3294 30132
imp 3259 30133
imp 3222 30134
imp 30131 30135
all 30136
all 30137
all 30138
+ 29996 1
= 30140 1538
imp 30141 89
all 30142
imp 30143 89
imp 30144 2123
= 5143 29760
imp 30146 89
all 30147
imp 30148 89
+ 3097 127
= 30150 3223
+ 6998 6315
= 184 30152
imp 30153 89
all 30154
imp 30155 89
imp 30156 1748
all 30157
all 30158
s 29923
* 30160 5
s 30161
= 1586 30162
imp 30163 89
all 30164
imp 30165 89
* 1 30162
+ 30167 282
= 17 30168
imp 30169 89
all 30170
imp 30171 89
imp 30172 89
imp 30166 30173
imp 30174 89
imp 30175 89
imp 30159 30176
imp 30177 89
imp 30178 89
imp 262 30179
imp 30180 89
imp 30181 89
all 30182
imp 30183 89
imp 30184 89
all 30185
imp 30186 89
imp 9645 3167
imp 30188 89
imp 30189 89
imp 30187 30190
imp 30191 89
imp 30192 89
imp 30151 30193
imp 30194 89
imp 30195 89
all 30196
imp 30197 89
imp 30198 89
all 30199
imp 30200 89
imp 30201 89
all 30202
imp 30203 89
imp 30204 89
all 30205
imp 30206 89
imp 30149 30207
imp 30208 89
imp 30145 30209
imp 30210 89
imp 3161 3192
imp 29737 30212
imp 29703 30213
imp 30211 30214
all 30215
all 30216
all 30217
all 30218
+ 3232 1
= 30220 425
imp 30221 89
all 30222
imp 30223 89
imp 30224 2123
= 2117 3231
imp 30226 89
all 30227
imp 30228 89
= 3087 14610
+ 7091 6998
= 184 30231
imp 30232 89
all 30233
imp 30234 89
imp 30235 1748
all 30236
all 30237
s 30043
* 30239 5
s 30240
= 1586 30241
imp 30242 89
all 30243
imp 30244 89
* 1 30241
+ 30246 282
= 17 30247
imp 30248 89
all 30249
imp 30250 89
imp 30251 89
imp 30245 30252
imp 30253 89
imp 30254 89
imp 30238 30255
imp 30256 89
imp 30257 89
imp 262 30258
imp 30259 89
imp 30260 89
all 30261
imp 30262 89
imp 30263 89
all 30264
imp 30265 89
imp 30266 3170
imp 30267 89
imp 30268 89
imp 30230 30269
imp 30270 89
imp 30271 89
all 30272
imp 30273 89
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
all 30278
imp 30279 89
imp 30280 89
all 30281
imp 30282 89
imp 30229 30283
imp 30284 89
imp 30225 30285
imp 30286 89
= 1726 29760
imp 29846 3193
imp 30288 30289
imp 30287 30290
all 30291
all 30292
all 30293
all 30294
all 30295
spec 3202 4538 5592
spec 30296 142 30297
spec 30219 127 30298
spec 30139 282 30299
spec 30030 1 30300
spec 29911 5 30301
spec 29801 17 30302
mp 3324 30303 5592
= 1 3209
spec 23573 142 23574
refl 4538
law 30307
subst 30305 4538 15527 30306 30308
mp 29692 30304 30309
mp 3412 30310 5592
mp 3375 30311 5592
mp 3348 30312 5592
* 5 2604
* 2604 142
= 1 30315
* 2604 1
* 17 912
= 30317 30318
spec 26781 17 26782
spec 30319 127 30320
refl 29691
law 30322
subst 30316 29691 30314 30321 30323
= 29689 4026
refl 29688
law 30326
subst 30325 69 1336 21392 30327
subst 29690 29691 30314 30321 30328
subst 29690 30314 29691 30324 30329
subst 29690 29691 1 30313 30330
= 1 29689
subst 30332 29688 30314 30329 30327
* 2604 5
* 25787 17
= 30335 1
* 17 385
* 127 2599
= 30338 1
* 127 70
= 1976 30340
* 2383 1
* 142 59
= 30342 30343
all 30344
spec 86 17 5592
spec 30345 5 30346
spec 30341 127 30347
subst 30332 29688 30337 30348 30327
subst 30339 29688 29691 30328 30349
subst 30339 29691 30314 30321 30350
* 17 163
* 127 161
= 30353 912
spec 27101 5 27102
refl 30352
law 30356
subst 30354 163 385 30355 30357
* 25787 1
* 127 1941
= 30359 30360
spec 30345 127 30346
spec 30361 5 30362
subst 30336 30352 30337 30358 30363
subst 30336 30337 30314 30351 30364
= 29686 2063
refl 3413
law 30367
subst 30366 964 2604 27103 30368
subst 29687 30334 30314 30365 30369
subst 29687 30314 29688 30333 30370
subst 29687 29688 1 30331 30371
intro 30372
intro 30373
intro 30374
intro 30375
gen 30376
gen 30377
gen 30378
gen 30379
gen 30380
gen 30381
mp 3424 29685 30382
intro 30383
imp 3577 89
all 30385
spec 1931 127 5592
spec 8352 17 8353
spec 28969 17 28970
mp 1779 30389 5592
mp 529 30388 30390
mp 19104 30391 18539
intro 30392
= 82 0
* 69 0
= 30395 1
* 64 0
mul0 64
law 30398
* 1 0
= 30395 30400
* 59 0
refl 30402
law 30403
subst 30401 59 64 26773 30404
subst 30396 30397 0 30399 30405
subst 30394 0 142 8703 30406
* 69 282
= 1 30408
= 1435 339
= 4937 5102
imp 30411 89
all 30412
imp 30413 89
+ 5107 425
= 17 30415
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
imp 30414 30420
imp 30421 89
imp 30422 89
imp 5100 30423
imp 30424 89
imp 30425 89
imp 262 30426
imp 30427 89
imp 30428 89
all 30429
imp 30430 89
imp 30431 89
all 30432
imp 30433 89
* 70 282
= 30435 127
imp 3577 30436
imp 1779 30437
imp 30434 30438
imp 30410 30439
imp 6101 30440
imp 6151 4544
imp 6194 29966
imp 30443 89
imp 30444 89
imp 6158 30445
imp 30446 89
imp 30447 89
all 30448
imp 30449 89
imp 30450 89
all 30451
imp 30452 89
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
all 30457
imp 30458 89
imp 6156 30459
imp 30460 89
imp 30442 30461
imp 30462 89
= 4037 430
= 3077 3269
imp 30465 89
all 30466
imp 30467 89
+ 3274 339
= 17 30469
imp 30470 89
all 30471
imp 30472 89
imp 30473 89
imp 30468 30474
imp 30475 89
imp 30476 89
imp 3266 30477
imp 30478 89
imp 30479 89
imp 262 30480
imp 30481 89
imp 30482 89
all 30483
imp 30484 89
imp 30485 89
all 30486
imp 30487 89
= 5435 142
imp 3674 30489
imp 5434 30490
imp 30488 30491
imp 30464 30492
imp 30463 30493
all 30494
= 5708 541
imp 30496 89
all 30497
imp 30498 89
imp 30499 5620
= 5614 1538
imp 30501 89
all 30502
imp 30503 89
= 30041 3097
imp 6350 30110
imp 30506 89
imp 30507 89
imp 30505 30508
imp 30509 89
imp 30510 89
all 30511
imp 30512 89
imp 30513 89
all 30514
imp 30515 89
imp 30516 89
all 30517
imp 30518 89
imp 30519 89
all 30520
imp 30521 89
imp 30504 30522
imp 30523 89
imp 30500 30524
imp 30525 89
= 1424 541
imp 5244 3296
imp 3294 30528
imp 5919 30529
imp 30527 30530
imp 30526 30531
all 30532
all 30533
= 6479 1538
imp 30535 89
all 30536
imp 30537 89
imp 30538 5688
= 5143 1728
imp 30540 89
all 30541
imp 30542 89
= 30150 3126
= 1586 9799
imp 30545 89
all 30546
imp 30547 89
+ 9804 282
= 17 30549
imp 30550 89
all 30551
imp 30552 89
imp 30553 89
imp 30548 30554
imp 30555 89
imp 30556 89
imp 9796 30557
imp 30558 89
imp 30559 89
imp 262 30560
imp 30561 89
imp 30562 89
all 30563
imp 30564 89
imp 30565 89
all 30566
imp 30567 89
* 59 2709
= 30569 17
imp 30570 89
imp 1828 30571
imp 30572 89
imp 30573 89
imp 9645 30574
imp 30575 89
imp 30576 89
imp 30568 30577
imp 30578 89
imp 30579 89
imp 30544 30580
imp 30581 89
imp 30582 89
all 30583
imp 30584 89
imp 30585 89
all 30586
imp 30587 89
imp 30588 89
all 30589
imp 30590 89
imp 30591 89
all 30592
imp 30593 89
imp 30543 30594
imp 30595 89
imp 30539 30596
imp 30597 89
imp 1828 3163
imp 3161 30599
imp 3125 30600
imp 3088 30601
imp 30598 30602
all 30603
all 30604
all 30605
= 13714 1728
imp 30607 89
all 30608
imp 30609 89
imp 30610 2123
= 5750 2709
imp 30612 89
all 30613
imp 30614 89
+ 3126 127
= 30616 3089
= 1586 8411
imp 30618 89
all 30619
imp 30620 89
+ 8416 282
= 17 30622
imp 30623 89
all 30624
imp 30625 89
imp 30626 89
imp 30621 30627
imp 30628 89
imp 30629 89
imp 8408 30630
imp 30631 89
imp 30632 89
imp 262 30633
imp 30634 89
imp 30635 89
all 30636
imp 30637 89
imp 30638 89
all 30639
imp 30640 89
imp 9824 3167
imp 30642 89
imp 30643 89
imp 30641 30644
imp 30645 89
imp 30646 89
imp 30617 30647
imp 30648 89
imp 30649 89
all 30650
imp 30651 89
imp 30652 89
all 30653
imp 30654 89
imp 30655 89
all 30656
imp 30657 89
imp 30658 89
all 30659
imp 30660 89
imp 30615 30661
imp 30662 89
imp 30611 30663
imp 30664 89
imp 6071 3192
imp 6047 30666
imp 6012 30667
imp 30665 30668
all 30669
all 30670
all 30671
all 30672
= 8355 425
imp 30674 89
all 30675
imp 30676 89
imp 30677 2123
= 2117 3097
imp 30679 89
all 30680
imp 30681 89
= 3087 5760
imp 8401 3170
imp 30684 89
imp 30685 89
imp 30683 30686
imp 30687 89
imp 30688 89
all 30689
imp 30690 89
imp 30691 89
all 30692
imp 30693 89
imp 30694 89
all 30695
imp 30696 89
imp 30697 89
all 30698
imp 30699 89
imp 30682 30700
imp 30701 89
imp 30678 30702
imp 30703 89
= 1726 2709
imp 6194 3193
imp 30705 30706
imp 30704 30707
all 30708
all 30709
all 30710
all 30711
all 30712
spec 3202 425 5592
spec 30713 282 30714
spec 30673 142 30715
spec 30606 127 30716
spec 30534 17 30717
spec 30495 5 30718
spec 30441 1 30719
mp 3191 30720 5592
mp 1727 30721 5592
mp 1779 30722 5592
mp 1814 30723 5592
mp 1828 30724 5592
refl 1829
law 30726
subst 30409 1829 17 30725 30727
subst 16935 1829 0 30407 30728
mp 535 30393 30729
intro 30730
mp 2123 30731 18517
intro 30732
mp 18437 18444 30733
mp 1516 5592 30734
intro 30735
gen 30736
mp 6879 6880 30737
intro 30738
dne 30739
mp 975 5592 30740
intro 30741
gen 30742
mp 30386 30387 30743
intro 30744
dne 30745
mp 529 5592 30746
intro 30747
gen 30748
mp 30386 30387 30749
intro 30750
dne 30751
mp 417 5592 30752
intro 30753
gen 30754
mp 985 5592 30755
intro 30756
dne 30757
intro 30758
intro 30759
gen 30760
gen 30761
gen 30762
mp 3208 30384 30763
intro 30764
mp 3188 5592 5592
intro 30766
intro 30767
mp 3190 5592 30768
intro 30769
dne 30770
spec 3084 127 5592
mp 1727 30772 5592
intro 30773
mp 3086 30771 30774
= 30408 127
* 964 425
= 30777 142
* 2476 339
= 30779 282
* 2804 430
= 30781 425
* 2845 541
= 30783 1
= 5656 3100
imp 30785 89
all 30786
imp 30787 89
+ 3105 541
= 17 30789
imp 30790 89
all 30791
imp 30792 89
imp 30793 89
imp 30788 30794
imp 30795 89
imp 30796 89
imp 3096 30797
imp 30798 89
imp 30799 89
imp 262 30800
imp 30801 89
imp 30802 89
all 30803
imp 30804 89
imp 30805 89
all 30806
imp 30807 89
= 5708 6022
imp 30809 89
all 30810
imp 30811 89
+ 6027 1538
= 17 30813
imp 30814 89
all 30815
imp 30816 89
imp 30817 89
imp 30812 30818
imp 30819 89
imp 30820 89
imp 6019 30821
imp 30822 89
imp 30823 89
imp 262 30824
imp 30825 89
imp 30826 89
all 30827
imp 30828 89
imp 30829 89
all 30830
imp 30831 89
= 339 1
imp 11019 30833
imp 30832 30834
imp 9179 119
imp 30101 30836
all 30837
spec 3075 1538 5592
spec 30838 425 30839
spec 30835 17 30840
mp 30808 30841 5592
mp 3125 30842 5592
subst 2693 425 17 30843 14483
* 19856 541
= 30845 127
= 4842 3136
imp 30847 89
all 30848
imp 30849 89
+ 3141 430
= 17 30851
imp 30852 89
all 30853
imp 30854 89
imp 30855 89
imp 30850 30856
imp 30857 89
imp 30858 89
imp 3133 30859
imp 30860 89
imp 30861 89
imp 262 30862
imp 30863 89
imp 30864 89
all 30865
imp 30866 89
imp 30867 89
all 30868
imp 30869 89
imp 10807 15918
imp 30808 30871
imp 11019 119
imp 6218 30873
all 30874
spec 3075 541 5592
spec 30875 282 30876
spec 30872 5 30877
mp 30870 30878 5592
mp 3161 30879 5592
subst 2975 282 5 30880 9186
* 70 541
= 30882 127
imp 8695 23011
imp 9430 30884
imp 10568 119
imp 3161 30886
all 30887
spec 3075 339 5592
spec 30888 142 30889
spec 30885 1 30890
mp 8671 30891 5592
= 593 10206
imp 30893 89
all 30894
imp 30895 89
+ 10211 142
= 17 30897
imp 30898 89
all 30899
imp 30900 89
imp 30901 89
imp 30896 30902
imp 30903 89
imp 30904 89
imp 10204 30905
imp 30906 89
imp 30907 89
imp 262 30908
imp 30909 89
imp 30910 89
all 30911
imp 30912 89
imp 30913 89
all 30914
imp 30915 89
= 3087 4029
= 15177 13074
= 142 430
imp 30918 30919
= 15033 13
imp 30921 19185
all 30922
spec 46 127 5592
spec 30923 339 30924
spec 30920 541 30925
= 26691 1
= 1 26459
refl 4029
law 30929
subst 30928 4029 1538 5592 30930
subst 30927 1538 4029 30931 5592
mp 30917 30926 30932
subst 30916 127 339 30933 5592
mp 5127 30892 30934
subst 3675 142 1 30935 8702
subst 30883 1 142 30936 5592
subst 30846 5 282 30881 30937
subst 30784 17 425 30844 30938
intro 30939
mp 3163 5592 5592
intro 30941
intro 30942
mp 3165 5592 30943
intro 30944
dne 30945
mp 3163 30940 30946
intro 30947
mp 1828 5592 5592
intro 30949
intro 30950
mp 3165 5592 30951
intro 30952
dne 30953
mp 1828 30948 30954
intro 30955
mp 3166 5592 5592
intro 30957
intro 30958
mp 3168 5592 30959
intro 30960
dne 30961
mp 3166 30956 30962
intro 30963
mp 3161 5592 5592
intro 30965
intro 30966
mp 3168 5592 30967
intro 30968
dne 30969
mp 3161 30964 30970
intro 30971
mp 3169 5592 5592
intro 30973
intro 30974
mp 3171 5592 30975
intro 30976
dne 30977
mp 3169 30972 30978
intro 30979
mp 3125 5592 5592
intro 30981
intro 30982
mp 3171 5592 30983
intro 30984
dne 30985
mp 3125 30980 30986
intro 30987
mp 3172 5592 5592
intro 30989
intro 30990
mp 3174 5592 30991
intro 30992
dne 30993
mp 3172 30988 30994
intro 30995
mp 3088 5592 5592
intro 30997
intro 30998
mp 3174 5592 30999
intro 31000
dne 31001
mp 3088 30996 31002
intro 31003
mp 3175 31004 5592
mp 30782 5592 31005
intro 31006
gen 31007
mp 3177 5592 31008
intro 31009
dne 31010
mp 30780 5592 31011
intro 31012
gen 31013
mp 3180 5592 31014
intro 31015
dne 31016
mp 30778 5592 31017
intro 31018
gen 31019
mp 3183 5592 31020
intro 31021
dne 31022
mp 30776 5592 31023
intro 31024
gen 31025
mp 3186 30775 31026
intro 31027
dne 31028
intro 31029
intro 31030
intro 31031
intro 31032
intro 31033
gen 31034
gen 31035
gen 31036
gen 31037
gen 31038
gen 31039
gen 31040
mp 3203 30765 31041
intro 31042
= 184 2015
imp 31044 89
all 31045
imp 31046 89
imp 31047 1748
all 31048
all 31049
* 27395 5
s 31051
= 593 31052
imp 31053 89
all 31054
imp 31055 89
* 1 31052
+ 31057 142
= 17 31058
imp 31059 89
all 31060
imp 31061 89
imp 31062 89
imp 31056 31063
imp 31064 89
imp 31065 89
imp 31050 31066
imp 31067 89
imp 31068 89
imp 262 31069
imp 31070 89
imp 31071 89
all 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
= 360 31052
imp 31078 89
all 31079
imp 31080 89
+ 31057 127
= 17 31082
imp 31083 89
all 31084
imp 31085 89
imp 31086 89
imp 31081 31087
imp 31088 89
imp 31089 89
imp 31050 31090
imp 31091 89
imp 31092 89
imp 262 31093
imp 31094 89
imp 31095 89
all 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
imp 31101 119
imp 31077 31102
all 31103
all 31104
imp 3075 31105
all 31106
all 16684
ind 3075
spec 3020 1 5592
mp 3019 31110 5592
subst 1631 1 51 31111 16185
spec 3020 5 5592
mp 16681 31113 5592
subst 2491 51 1 31112 31114
intro 31115
intro 31116
gen 31117
gen 31118
mp 31108 31109 31119
= 17 646
imp 31121 89
imp 1828 31122
imp 31123 89
imp 31124 89
all 31125
= 5 630
imp 31127 89
imp 3577 31128
imp 31129 89
imp 31130 89
all 31131
imp 31132 89
imp 22732 31133
spec 3056 17 5592
spec 31134 5 31135
mp 31077 31136 5592
= 17 630
imp 31138 89
imp 3577 31139
imp 31140 89
imp 31141 89
all 31142
= 593 19884
imp 31144 89
all 31145
imp 31146 89
+ 19889 142
= 17 31148
imp 31149 89
all 31150
imp 31151 89
imp 31152 89
imp 31147 31153
imp 31154 89
imp 31155 89
imp 22708 31156
imp 31157 89
imp 31158 89
imp 262 31159
imp 31160 89
imp 31161 89
all 31162
imp 31163 89
imp 31164 89
all 31165
imp 31166 89
imp 19913 1748
all 31168
all 31169
= 360 19922
imp 31171 89
all 31172
imp 31173 89
+ 19927 127
= 17 31175
imp 31176 89
all 31177
imp 31178 89
imp 31179 89
imp 31174 31180
imp 31181 89
imp 31182 89
imp 31170 31183
imp 31184 89
imp 31185 89
imp 262 31186
imp 31187 89
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
all 31192
imp 31193 89
* 561 1
= 5 31195
imp 31196 89
imp 3674 31197
imp 31198 89
imp 31199 89
all 31200
imp 31201 89
imp 31194 31202
spec 3056 127 5592
spec 31203 5 31204
mp 31167 31205 5592
* 561 17
= 31207 1
mp 31138 5592 5592
intro 31209
intro 31210
mp 31140 5592 31211
intro 31212
dne 31213
subst 2266 17 630 31214 18538
= 31207 31195
imp 3674 2491
imp 3348 31217
imp 5244 119
imp 28968 31219
all 31220
spec 31221 5 5592
spec 31218 1 31222
= 127 451
imp 31224 89
imp 3375 31225
mp 3375 5592 5592
intro 31227
intro 31228
mp 31226 5592 31229
intro 31230
dne 31231
mp 3375 31223 31232
mp 31140 5592 29279
intro 31234
dne 31235
mp 3577 31233 31236
refl 451
law 31238
subst 31216 5 1 31237 31239
subst 31208 630 17 31215 31240
mp 31224 5592 5592
intro 31242
intro 31243
mp 31226 5592 31244
intro 31245
dne 31246
subst 7279 451 17 31241 31247
mp 19147 5592 31248
intro 31249
gen 31250
mp 31143 31206 31251
intro 31252
dne 31253
mp 37 5592 31254
intro 31255
gen 31256
mp 31126 31137 31257
intro 31258
dne 31259
intro 31260
intro 31261
gen 31262
gen 31263
intro 31264
gen 31265
mp 31107 31120 31266
mp 3076 31043 31267
intro 31268
imp 3032 338
all 31270
imp 3059 31271
all 31272
imp 3019 338
all 31274
ind 3059
spec 513 0 5592
subst 338 51 1 31112 31277
intro 31278
gen 31279
mp 31275 31276 31280
= 5 646
imp 31282 89
imp 1828 31283
imp 31284 89
imp 31285 89
all 31286
imp 31287 89
imp 31101 31288
spec 3056 5 5592
spec 31289 1 31290
mp 3032 31291 5592
subst 1639 5 3047 5592 6713
= 334 359
imp 31294 89
all 31295
imp 31296 89
= 334 450
imp 31298 89
all 31299
imp 31300 89
= 334 451
imp 31302 89
all 31303
imp 31304 89
imp 338 31305
imp 31301 31306
spec 846 183 5592
spec 31307 1 31308
spec 513 17 5592
mp 31297 31309 31310
imp 1828 338
spec 31312 1 5592
mp 3046 31313 5592
mp 338 31311 31314
subst 338 3047 5 31293 31315
intro 31316
mp 3048 5592 5592
intro 31318
intro 31319
mp 3050 5592 31320
intro 31321
dne 31322
mp 3048 31317 31323
intro 31324
mp 3046 5592 5592
intro 31326
intro 31327
mp 3050 5592 31328
intro 31329
dne 31330
mp 3046 31325 31331
intro 31332
mp 3051 31333 5592
mp 417 5592 31334
intro 31335
gen 31336
mp 3053 31292 31337
intro 31338
dne 31339
intro 31340
gen 31341
intro 31342
gen 31343
mp 31273 31281 31344
mp 3060 31269 31345
intro 31346
imp 31126 89
= 127 630
imp 31349 89
imp 3577 31350
imp 31351 89
imp 31352 89
all 31353
imp 31354 89
s 31207
= 7 31356
imp 31357 89
all 31358
imp 31359 89
* 1 31356
+ 31361 5
= 127 31362
imp 31363 89
all 31364
imp 31365 89
imp 31366 89
imp 31360 31367
imp 31368 89
imp 31369 89
all 31370
= 282 274
imp 31372 89
all 31373
imp 31374 89
imp 31375 89
imp 272 31376
imp 31377 89
imp 31378 89
all 31379
imp 31380 89
all 31381
spec 776 5 5592
spec 31382 1 31383
spec 774 127 31384
= 142 31195
imp 31386 89
imp 3674 31387
imp 31388 89
imp 31389 89
all 31390
imp 31391 89
spec 31390 1 5592
= 142 255
imp 31394 89
all 31395
imp 31396 89
imp 31397 89
imp 253 31398
imp 31399 89
= 425 274
imp 31401 89
all 31402
imp 31403 89
imp 31404 89
imp 272 31405
imp 31406 89
= 425 1740
imp 31408 89
all 31409
imp 31410 89
imp 31411 89
imp 1739 31412
imp 31413 89
imp 31407 31414
imp 1474 31415
all 31416
all 31417
= 184 1479
imp 31419 89
all 31420
imp 31421 89
+ 1484 17
= 142 31423
imp 31424 89
all 31425
imp 31426 89
imp 31427 89
imp 31422 31428
imp 31429 89
imp 31430 89
imp 31418 31431
imp 31432 89
imp 31433 89
imp 31400 31434
imp 31435 89
imp 31436 89
all 31437
imp 31438 89
spec 3575 17 5592
= 247 14394
imp 31441 89
all 31442
imp 31443 89
* 1 14394
+ 31445 51
= 127 31446
imp 31447 89
all 31448
imp 31449 89
imp 31450 89
imp 31444 31451
imp 31452 89
* 286 142
s 31454
= 1735 31455
imp 31456 89
all 31457
imp 31458 89
* 1 31455
+ 31460 1733
= 282 31461
imp 31462 89
all 31463
imp 31464 89
imp 31465 89
imp 31459 31466
imp 31467 89
imp 1238 31468
imp 540 31469
all 31470
all 31471
imp 31472 31370
imp 31473 89
imp 31474 89
imp 31453 31475
imp 31476 89
spec 31437 5 5592
mp 31453 5592 5592
= 360 1787
imp 31480 89
all 31481
imp 31482 89
= 7 991
imp 31484 89
all 31485
imp 31486 89
* 1 991
+ 31488 5
= 425 31489
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
imp 31487 31494
imp 31495 89
+ 10206 1
* 1294 282
s 31498
= 31497 31499
imp 31500 89
all 31501
imp 31502 89
* 1 31499
+ 31504 10205
= 425 31505
imp 31506 89
all 31507
imp 31508 89
imp 31509 89
imp 31503 31510
imp 31511 89
imp 31496 31512
imp 31483 31513
* 286 425
s 31515
= 1735 31516
imp 31517 89
all 31518
imp 31519 89
* 1 31516
+ 31521 1733
= 339 31522
imp 31523 89
all 31524
imp 31525 89
imp 31526 89
imp 31520 31527
imp 31528 89
imp 1114 31529
imp 19913 31530
all 31531
spec 31532 5 5592
spec 31514 1 31533
= 2702 2015
imp 31535 89
all 31536
imp 31537 89
imp 13304 12590
imp 19195 31539
spec 19676 425 19677
spec 31540 778 31541
mp 540 31542 5592
spec 117 425 5592
mp 31538 31543 31544
mp 31047 31534 31545
mp 1238 31546 5592
intro 31547
intro 31548
gen 31549
gen 31550
mp 31472 5592 31551
mp 31369 31552 5592
intro 31553
mp 31474 31479 31554
intro 31555
mp 31477 31478 31556
intro 31557
mp 31439 31440 31558
intro 31559
mp 3577 5592 31560
+ 563 1
* 27395 17
s 31563
= 31562 31564
imp 31565 89
all 31566
imp 31567 89
* 1 31564
+ 31569 562
= 127 31570
imp 31571 89
all 31572
imp 31573 89
imp 31574 89
imp 31568 31575
imp 31576 89
= 593 31564
imp 31578 89
all 31579
imp 31580 89
+ 31569 142
= 127 31582
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
imp 31581 31587
imp 31588 89
* 19882 127
s 31590
= 1586 31591
imp 31592 89
all 31593
imp 31594 89
* 1 31591
+ 31596 282
= 142 31597
imp 31598 89
all 31599
imp 31600 89
imp 31601 89
imp 31595 31602
imp 31603 89
= 7 31591
imp 31605 89
all 31606
imp 31607 89
+ 31596 5
= 142 31609
imp 31610 89
all 31611
imp 31612 89
imp 31613 89
imp 31608 31614
imp 31615 89
imp 31616 7279
imp 31604 31617
* 19920 142
s 31619
= 184 31620
imp 31621 89
all 31622
imp 31623 89
* 1 31620
+ 31625 17
= 282 31626
imp 31627 89
all 31628
imp 31629 89
imp 31630 89
imp 31624 31631
imp 31632 89
= 7 31620
imp 31634 89
all 31635
imp 31636 89
+ 31625 5
= 282 31638
imp 31639 89
all 31640
imp 31641 89
imp 31642 89
imp 31637 31643
imp 31644 89
imp 31645 119
imp 31633 31646
all 31647
= 184 991
imp 31649 89
all 31650
imp 31651 89
+ 31488 17
= 425 31653
imp 31654 89
all 31655
imp 31656 89
imp 31657 89
imp 31652 31658
imp 31659 89
imp 31496 119
imp 31660 31661
all 31662
all 31663
= 339 694
imp 31665 89
all 31666
imp 31667 89
imp 31668 89
imp 692 31669
imp 31670 89
= 339 706
imp 31672 89
all 31673
imp 31674 89
imp 31675 89
imp 705 31676
imp 31677 89
imp 31678 119
imp 31671 31679
all 31680
all 31681
all 31682
spec 719 17 5592
spec 31683 5 31684
spec 31664 450 31685
spec 31648 127 31686
spec 31618 630 31687
mp 31589 31688 5592
* 778 127
s 31690
= 7 31691
imp 31692 89
all 31693
imp 31694 89
* 1 31691
+ 31696 5
= 142 31697
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
imp 31695 31702
imp 31703 89
+ 1479 1
= 31705 31591
imp 31706 89
all 31707
imp 31708 89
+ 31596 1478
= 142 31710
imp 31711 89
all 31712
imp 31713 89
imp 31714 89
imp 31709 31715
imp 31716 89
imp 31704 31717
imp 27388 31718
imp 31047 31469
all 31720
spec 31721 142 5592
spec 31719 1 31722
mp 27384 31723 27393
mp 31369 31724 5592
mp 31577 31689 31725
mp 31349 31561 31726
intro 31727
mp 31352 31393 31728
intro 31729
mp 31392 5592 31730
intro 31731
gen 31732
mp 31371 31385 31733
intro 31734
dne 31735
intro 31736
mp 801 5592 5592
intro 31738
intro 31739
mp 3022 5592 31740
intro 31741
dne 31742
mp 801 31737 31743
intro 31744
mp 1898 5592 5592
intro 31746
intro 31747
mp 3022 5592 31748
intro 31749
dne 31750
mp 1898 31745 31751
intro 31752
mp 3023 5592 5592
intro 31754
intro 31755
mp 3025 5592 31756
intro 31757
dne 31758
mp 3023 31753 31759
intro 31760
mp 262 5592 5592
intro 31762
intro 31763
mp 3025 5592 31764
intro 31765
dne 31766
mp 262 31761 31767
intro 31768
mp 3026 31769 5592
mp 31355 5592 31770
intro 31771
gen 31772
mp 3028 5592 31773
intro 31774
dne 31775
mp 31348 5592 31776
intro 31777
gen 31778
mp 3031 5592 31779
intro 31780
dne 31781
intro 31782
gen 31783
gen 31784
mp 3057 31347 31785
intro 31786
= 5 51
= 17 51
= 593 14394
imp 31790 89
all 31791
imp 31792 89
+ 31445 142
= 127 31794
imp 31795 89
all 31796
imp 31797 89
imp 31798 89
imp 31793 31799
imp 31800 89
= 7 14394
imp 31802 89
all 31803
imp 31804 89
+ 31445 5
= 127 31806
imp 31807 89
all 31808
imp 31809 89
imp 31810 89
imp 31805 31811
imp 31812 89
imp 31813 16935
imp 31801 31814
* 51 127
s 31816
= 184 31817
imp 31818 89
all 31819
imp 31820 89
* 1 31817
+ 31822 17
= 142 31823
imp 31824 89
all 31825
imp 31826 89
imp 31827 89
imp 31821 31828
imp 31829 89
= 7 31817
imp 31831 89
all 31832
imp 31833 89
+ 31822 5
= 142 31835
imp 31836 89
all 31837
imp 31838 89
imp 31839 89
imp 31834 31840
imp 31841 89
imp 31842 119
imp 31830 31843
all 31844
= 425 694
imp 31846 89
all 31847
imp 31848 89
imp 31849 89
imp 692 31850
imp 31851 89
= 425 706
imp 31853 89
all 31854
imp 31855 89
imp 31856 89
imp 705 31857
imp 31858 89
imp 31859 119
imp 31852 31860
all 31861
all 31862
all 31863
spec 719 5 5592
spec 31864 1 31865
spec 717 0 31866
spec 31845 17 31867
spec 31815 51 31868
mp 372 31869 5592
mp 262 31870 5592
intro 31871
mp 372 5592 5592
intro 31873
intro 31874
mp 3009 5592 31875
intro 31876
dne 31877
mp 372 31872 31878
intro 31879
mp 1870 5592 5592
intro 31881
intro 31882
mp 3009 5592 31883
intro 31884
dne 31885
mp 1870 31880 31886
intro 31887
mp 3010 5592 5592
intro 31889
intro 31890
mp 3012 5592 31891
intro 31892
dne 31893
mp 3010 31888 31894
intro 31895
mp 3012 5592 31764
intro 31897
dne 31898
mp 262 31896 31899
intro 31900
mp 3013 31901 5592
mp 31789 5592 31902
intro 31903
gen 31904
mp 3015 5592 31905
intro 31906
dne 31907
mp 31788 5592 31908
intro 31909
gen 31910
mp 3018 5592 31911
intro 31912
dne 31913
intro 31914
gen 31915
mp 3021 31787 31916
intro 31917
= 1 18
= 13 0
mp 2989 5592 5592
intro 31921
intro 31922
mp 2991 5592 31923
intro 31924
dne 31925
mp 2983 31926 5592
subst 1639 5 0 31927 6713
mp 2994 5592 5592
intro 31929
intro 31930
mp 2996 5592 31931
intro 31932
dne 31933
mp 2983 31934 5592
subst 1631 1 0 31935 16185
subst 16187 0 1 31936 16190
subst 31920 0 5 31928 31937
refl 8
law 31939
subst 31919 8 0 31938 31940
mp 2984 5592 5592
intro 31942
intro 31943
mp 2986 5592 31944
intro 31945
dne 31946
mp 2983 31947 5592
subst 16935 0 8 31941 31948
mp 2958 5592 31949
intro 31950
imp 25541 2123
imp 17448 25544
imp 31953 89
imp 31954 89
all 31955
imp 31956 89
imp 25550 5865
imp 4771 31958
imp 31959 89
imp 31957 31960
imp 31961 89
imp 31962 89
imp 31952 31963
imp 31964 89
imp 31965 89
imp 17434 31966
imp 31967 89
imp 31968 89
all 31969
imp 31970 89
imp 5854 6103
imp 31972 89
imp 31973 89
all 31974
imp 31975 89
imp 31976 25613
imp 31977 89
imp 31978 89
imp 8718 31979
imp 31980 89
imp 31981 89
imp 5840 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 4837 2907
imp 31988 89
imp 31989 89
all 31990
imp 31991 89
imp 2701 5865
imp 4771 31993
imp 31994 89
imp 31992 31995
imp 31996 89
imp 31997 89
imp 4144 31998
imp 31999 89
imp 32000 89
imp 4823 32001
imp 32002 89
imp 32003 89
all 32004
imp 32005 89
= 127 25
imp 32006 32007
imp 31987 32008
imp 31971 32009
= 4375 0
imp 32011 2700
= 64 3884
imp 32013 89
imp 22189 32014
imp 32015 89
imp 32016 89
all 32017
imp 32018 89
imp 32011 89
imp 32020 5978
imp 5131 32021
imp 32022 89
imp 32019 32023
imp 32024 89
imp 32025 89
imp 32012 32026
imp 32027 89
imp 32028 89
imp 22175 32029
imp 32030 89
imp 32031 89
all 32032
imp 32033 89
imp 5651 7779
imp 32035 89
imp 32036 89
all 32037
imp 32038 89
imp 32039 25672
imp 32040 89
imp 32041 89
imp 5621 32042
imp 32043 89
imp 32044 89
imp 5619 32045
imp 32046 89
imp 32047 89
all 32048
imp 32049 89
imp 17118 6103
imp 32051 89
imp 32052 89
all 32053
imp 32054 89
imp 6109 5978
imp 5131 32056
imp 32057 89
imp 32055 32058
imp 32059 89
imp 32060 89
imp 4563 32061
imp 32062 89
imp 32063 89
imp 17104 32064
imp 32065 89
imp 32066 89
all 32067
imp 32068 89
imp 32069 8870
imp 32050 32070
imp 32034 32071
all 32072
= 3884 0
imp 32074 1536
= 64 4367
imp 32076 89
imp 5301 32077
imp 32078 89
imp 32079 89
all 32080
imp 32081 89
imp 32074 89
imp 32083 5207
imp 5201 32084
imp 32085 89
imp 32082 32086
imp 32087 89
imp 32088 89
imp 32075 32089
imp 32090 89
imp 32091 89
imp 5287 32092
imp 32093 89
imp 32094 89
all 32095
imp 32096 89
imp 5703 7959
imp 32098 89
imp 32099 89
all 32100
imp 32101 89
imp 32102 29563
imp 32103 89
imp 32104 89
imp 5689 32105
imp 32106 89
imp 32107 89
imp 5687 32108
imp 32109 89
imp 32110 89
all 32111
imp 32112 89
imp 17185 7779
imp 32114 89
imp 32115 89
all 32116
imp 32117 89
imp 7785 5207
imp 5201 32119
imp 32120 89
imp 32118 32121
imp 32122 89
imp 32123 89
imp 7763 32124
imp 32125 89
imp 32126 89
imp 17171 32127
imp 32128 89
imp 32129 89
all 32130
imp 32131 89
imp 32132 2958
imp 32113 32133
imp 32097 32134
all 32135
all 32136
= 18649 0
imp 32138 1536
* 1538 282
= 64 32140
imp 32141 89
imp 12333 32142
imp 32143 89
imp 32144 89
all 32145
imp 32146 89
imp 32138 89
imp 32148 6264
imp 5759 32149
imp 32150 89
imp 32147 32151
imp 32152 89
imp 32153 89
imp 32139 32154
imp 32155 89
imp 32156 89
imp 12319 32157
imp 32158 89
imp 32159 89
all 32160
imp 32161 89
imp 6455 535
imp 5790 9016
imp 32164 89
imp 32165 89
all 32166
imp 32167 89
imp 9022 6264
imp 5759 32169
imp 32170 89
imp 32168 32171
imp 32172 89
imp 32173 89
imp 32163 32174
imp 32175 89
imp 32176 89
imp 5755 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
imp 28874 2958
imp 32182 32183
imp 32162 32184
all 32185
all 32186
all 32187
imp 207 32188
imp 2701 32189
imp 2699 32190
imp 6918 2958
imp 28926 32192
imp 28904 32193
all 32194
all 32195
all 32196
imp 207 32197
imp 2882 32198
imp 5951 32199
all 32200
spec 2969 282 5592
spec 32201 142 32202
spec 32191 127 32203
mp 2981 32204 5592
mp 2166 32205 5592
mp 1654 32206 5592
spec 32137 17 32207
spec 32073 5 32208
spec 32010 1 32209
mp 2982 5592 5592
intro 32211
intro 32212
mp 2986 5592 32213
intro 32214
dne 32215
mp 2981 32216 5592
mp 2904 32210 32217
mp 2988 5592 5592
intro 32219
intro 32220
mp 2991 5592 32221
intro 32222
dne 32223
mp 2981 32224 5592
mp 2926 32218 32225
mp 2993 5592 5592
intro 32227
intro 32228
mp 2996 5592 32229
intro 32230
dne 32231
mp 2981 32232 5592
mp 2957 32226 32233
mp 2958 5592 32234
intro 32235
mp 2983 31951 32236
intro 32237
dne 32238
intro 32239
intro 32240
intro 32241
gen 32242
gen 32243
gen 32244
intro 32245
intro 32246
gen 32247
gen 32248
gen 32249
mp 3008 31918 32250
intro 32251
= 127 18
imp 4801 2907
imp 32254 89
imp 32255 89
all 32256
imp 32257 89
imp 32258 31995
imp 32259 89
imp 32260 89
imp 2905 32261
imp 32262 89
imp 32263 89
imp 4767 32264
imp 32265 89
imp 32266 89
all 32267
= 142 2801
imp 32074 423
imp 17185 32077
imp 32271 89
imp 32272 89
all 32273
imp 32274 89
imp 32275 32086
imp 32276 89
imp 32277 89
imp 32270 32278
imp 32279 89
imp 32280 89
imp 17171 32281
imp 32282 89
imp 32283 89
all 32284
imp 32285 89
= 1 7243
imp 32286 32287
imp 4766 2802
imp 25541 2802
imp 2811 4787
all 32291
all 32292
imp 32293 2832
imp 32294 89
imp 32295 89
imp 262 32296
imp 32297 89
imp 32298 89
all 32299
imp 32300 89
imp 32301 89
all 32302
imp 32303 89
= 2844 4375
imp 32305 89
imp 32304 32306
imp 32307 89
imp 32308 89
all 32309
imp 32310 89
= 5860 69
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
imp 25550 32316
imp 4771 32317
imp 32318 89
imp 32311 32319
imp 32320 89
imp 32321 89
imp 32290 32322
imp 32323 89
imp 32324 89
imp 32289 32325
imp 32326 89
= 7243 0
imp 5618 32328
imp 32011 32328
imp 3380 5637
all 32331
all 32332
imp 32333 3401
imp 32334 89
imp 32335 89
imp 262 32336
imp 32337 89
imp 32338 89
all 32339
imp 32340 89
imp 32341 89
all 32342
imp 32343 89
imp 32344 32014
imp 32345 89
imp 32346 89
all 32347
imp 32348 89
imp 32349 32023
imp 32350 89
imp 32351 89
imp 32330 32352
imp 32353 89
imp 32354 89
imp 32329 32355
imp 32356 89
= 4367 0
imp 32358 423
= 64 3875
imp 32360 89
imp 17233 32361
imp 32362 89
imp 32363 89
all 32364
imp 32365 89
imp 32358 89
imp 32367 6264
imp 5759 32368
imp 32369 89
imp 32366 32370
imp 32371 89
imp 32372 89
imp 32359 32373
imp 32374 89
imp 32375 89
imp 17219 32376
imp 32377 89
imp 32378 89
all 32379
imp 32380 89
= 1 4538
imp 32381 32382
all 32383
imp 32357 32384
= 3875 0
imp 32386 423
= 64 22859
imp 32388 89
imp 6899 32389
imp 32390 89
imp 32391 89
all 32392
imp 32393 89
imp 32386 89
imp 32395 6433
imp 6427 32396
imp 32397 89
imp 32394 32398
imp 32399 89
imp 32400 89
imp 32387 32401
imp 32402 89
imp 32403 89
imp 6885 32404
imp 32405 89
imp 32406 89
all 32407
imp 32408 89
imp 32409 1639
all 32410
imp 32283 32411
all 32412
imp 17233 1934
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
imp 1940 6264
imp 5759 32419
imp 32420 89
imp 32418 32421
imp 32422 89
imp 32423 89
imp 536 32424
imp 32425 89
imp 32426 89
imp 17219 32427
imp 32428 89
imp 6968 1639
all 32430
imp 32429 32431
all 32432
all 32433
spec 2240 339 5592
spec 32434 2845 32435
spec 32413 2801 32436
spec 32385 59 32437
imp 5854 26094
imp 32439 89
imp 32440 89
all 32441
imp 32442 89
imp 32443 26107
imp 32444 89
imp 32445 89
imp 8718 32446
imp 32447 89
imp 32448 89
imp 5840 32449
imp 32450 89
imp 5967 26144
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 32456 26157
imp 32457 89
imp 32458 89
imp 12052 32459
imp 32460 89
imp 32461 89
imp 5952 32462
imp 32463 89
imp 18031 6103
imp 32465 89
imp 32466 89
all 32467
imp 32468 89
imp 32469 32058
imp 32470 89
imp 32471 89
imp 8718 32472
imp 32473 89
imp 32474 89
imp 18329 32475
imp 32476 89
* 1 163
= 32478 3884
imp 32479 89
imp 32344 32480
imp 32481 89
imp 32482 89
all 32483
imp 32484 89
= 5973 163
imp 32486 89
all 32487
imp 32488 89
imp 32489 89
imp 32020 32490
imp 5131 32491
imp 32492 89
imp 32485 32493
imp 32494 89
imp 32495 89
imp 32330 32496
imp 32497 89
imp 32498 89
imp 32329 32499
imp 32500 89
imp 32477 32501
imp 32464 32502
imp 6109 32503
imp 7785 32504
imp 5142 32505
imp 5688 2700
= 2063 541
imp 32508 89
imp 5192 32509
imp 32510 89
imp 32511 89
all 32512
imp 32513 89
= 5202 17
imp 32515 89
all 32516
imp 32517 89
imp 32518 89
imp 7965 32519
imp 5201 32520
imp 32521 89
imp 32514 32522
imp 32523 89
imp 32524 89
imp 32507 32525
imp 32526 89
imp 32527 89
imp 5148 32528
imp 32529 89
imp 5259 7779
imp 32531 89
imp 32532 89
all 32533
imp 32534 89
imp 32535 32121
imp 32536 89
imp 32537 89
imp 12052 32538
imp 32539 89
imp 32540 89
imp 5245 32541
imp 32542 89
= 4538 0
imp 5147 32544
imp 32074 32544
imp 29764 5165
all 32547
all 32548
= 360 29769
imp 32550 89
all 32551
imp 32552 89
+ 29774 127
= 17 32554
imp 32555 89
all 32556
imp 32557 89
imp 32558 89
imp 32553 32559
imp 32560 89
imp 32561 89
imp 32549 32562
imp 32563 89
imp 32564 89
imp 262 32565
imp 32566 89
imp 32567 89
all 32568
imp 32569 89
imp 32570 89
all 32571
imp 32572 89
= 2844 4367
imp 32574 89
imp 32573 32575
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
= 5202 69
imp 32581 89
all 32582
imp 32583 89
imp 32584 89
imp 32083 32585
imp 5201 32586
imp 32587 89
imp 32580 32588
imp 32589 89
imp 32590 89
imp 32546 32591
imp 32592 89
imp 32593 89
imp 32545 32594
imp 32595 89
imp 32543 32596
imp 32530 32597
imp 7785 32598
imp 7965 32599
imp 6253 32600
all 32601
imp 5754 4544
imp 6455 4544
imp 5097 5776
all 32605
all 32606
imp 32607 5116
imp 32608 89
imp 32609 89
imp 262 32610
imp 32611 89
imp 32612 89
all 32613
imp 32614 89
imp 32615 89
all 32616
imp 32617 89
= 2063 1538
imp 32619 89
imp 32618 32620
imp 32621 89
imp 32622 89
all 32623
imp 32624 89
= 6259 17
imp 32626 89
all 32627
imp 32628 89
imp 32629 89
imp 9022 32630
imp 5759 32631
imp 32632 89
imp 32625 32633
imp 32634 89
imp 32635 89
imp 32604 32636
imp 32637 89
imp 32638 89
imp 32603 32639
imp 32640 89
imp 5790 7959
imp 32642 89
imp 32643 89
all 32644
imp 32645 89
imp 7965 6264
imp 5759 32647
imp 32648 89
imp 32646 32649
imp 32650 89
imp 32651 89
imp 5689 32652
imp 32653 89
imp 32654 89
imp 5755 32655
imp 32656 89
= 25401 0
imp 5754 32658
imp 32358 32658
= 184 10192
imp 32661 89
all 32662
imp 32663 89
imp 32664 5776
all 32665
all 32666
+ 1538 425
s 32668
* 32669 5
s 32670
= 360 32671
imp 32672 89
all 32673
imp 32674 89
* 1 32671
+ 32676 127
= 17 32677
imp 32678 89
all 32679
imp 32680 89
imp 32681 89
imp 32675 32682
imp 32683 89
imp 32684 89
imp 32667 32685
imp 32686 89
imp 32687 89
imp 262 32688
imp 32689 89
imp 32690 89
all 32691
imp 32692 89
imp 32693 89
all 32694
imp 32695 89
= 2844 3875
imp 32697 89
imp 32696 32698
imp 32699 89
imp 32700 89
all 32701
imp 32702 89
= 6259 69
imp 32704 89
all 32705
imp 32706 89
imp 32707 89
imp 32367 32708
imp 5759 32709
imp 32710 89
imp 32703 32711
imp 32712 89
imp 32713 89
imp 32660 32714
imp 32715 89
imp 32716 89
imp 32659 32717
imp 32718 89
imp 32657 32719
imp 32641 32720
imp 7965 32721
imp 9022 32722
imp 6382 32723
all 32724
all 32725
= 2063 1728
imp 32727 89
imp 12506 32728
imp 32729 89
imp 32730 89
all 32731
imp 32732 89
= 6428 17
imp 32734 89
all 32735
imp 32736 89
imp 32737 89
imp 7990 32738
imp 6427 32739
imp 32740 89
imp 32733 32741
imp 32742 89
imp 32743 89
imp 17205 32744
imp 32745 89
imp 32746 89
imp 12492 32747
imp 32748 89
imp 6418 9016
imp 32750 89
imp 32751 89
all 32752
imp 32753 89
imp 9022 6433
imp 6427 32755
imp 32756 89
imp 32754 32757
imp 32758 89
imp 32759 89
imp 32163 32760
imp 32761 89
imp 32762 89
imp 6388 32763
imp 32764 89
imp 6387 2802
imp 32386 2802
imp 2811 6404
all 32768
all 32769
imp 32770 2832
imp 32771 89
imp 32772 89
imp 262 32773
imp 32774 89
imp 32775 89
all 32776
imp 32777 89
imp 32778 89
all 32779
imp 32780 89
= 2844 22859
imp 32782 89
imp 32781 32783
imp 32784 89
imp 32785 89
all 32786
imp 32787 89
= 6428 69
imp 32789 89
all 32790
imp 32791 89
imp 32792 89
imp 32395 32793
imp 6427 32794
imp 32795 89
imp 32788 32796
imp 32797 89
imp 32798 89
imp 32767 32799
imp 32800 89
imp 32801 89
imp 32766 32802
imp 32803 89
imp 32765 32804
imp 32749 32805
imp 9022 32806
imp 7990 32807
imp 6517 32808
all 32809
all 32810
all 32811
imp 7389 1536
= 2063 2709
imp 32814 89
imp 16520 32815
imp 32816 89
imp 32817 89
all 32818
imp 32819 89
= 6563 17
imp 32821 89
all 32822
imp 32823 89
imp 32824 89
imp 7425 32825
imp 6562 32826
imp 32827 89
imp 32820 32828
imp 32829 89
imp 32830 89
imp 32813 32831
imp 32832 89
imp 32833 89
imp 16506 32834
imp 32835 89
imp 6553 2201
imp 32837 89
imp 32838 89
all 32839
imp 32840 89
imp 32841 6957
imp 32842 89
imp 32843 89
imp 2765 32844
imp 32845 89
imp 32846 89
imp 6523 32847
imp 32848 89
imp 6522 2802
= 17206 0
imp 32851 2802
imp 2811 6539
all 32853
all 32854
imp 32855 2832
imp 32856 89
imp 32857 89
imp 262 32858
imp 32859 89
imp 32860 89
all 32861
imp 32862 89
imp 32863 89
all 32864
imp 32865 89
* 2709 282
= 2844 32867
imp 32868 89
imp 32866 32869
imp 32870 89
imp 32871 89
all 32872
imp 32873 89
imp 32851 89
= 6563 69
imp 32876 89
all 32877
imp 32878 89
imp 32879 89
imp 32875 32880
imp 6562 32881
imp 32882 89
imp 32874 32883
imp 32884 89
imp 32885 89
imp 32852 32886
imp 32887 89
imp 32888 89
imp 32850 32889
imp 32890 89
imp 32849 32891
imp 32836 32892
imp 2166 32893
imp 7425 32894
imp 6991 32895
all 32896
all 32897
all 32898
all 32899
imp 15987 2741
imp 32901 89
imp 32902 89
all 32903
imp 32904 89
= 7038 17
imp 32906 89
all 32907
imp 32908 89
imp 32909 89
imp 2701 32910
imp 7037 32911
imp 32912 89
imp 32905 32913
imp 32914 89
imp 32915 89
imp 2708 32916
imp 32917 89
imp 32918 89
imp 15973 32919
imp 32920 89
imp 15939 2201
imp 32922 89
imp 32923 89
all 32924
imp 32925 89
imp 32926 7046
imp 32927 89
imp 32928 89
imp 2765 32929
imp 32930 89
imp 32931 89
imp 15925 32932
imp 32933 89
imp 6996 2802
imp 2811 7014
all 32936
all 32937
imp 32938 2832
imp 32939 89
imp 32940 89
imp 262 32941
imp 32942 89
imp 32943 89
all 32944
imp 32945 89
imp 32946 89
all 32947
imp 32948 89
imp 32949 2847
imp 32950 89
imp 32951 89
all 32952
imp 32953 89
= 7038 69
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
imp 2853 32959
imp 7037 32960
imp 32961 89
imp 32954 32962
imp 32963 89
imp 32964 89
imp 2806 32965
imp 32966 89
imp 32967 89
imp 32935 32968
imp 32969 89
imp 32934 32970
imp 32921 32971
imp 2166 32972
imp 2701 32973
imp 7081 32974
all 32975
all 32976
all 32977
all 32978
all 32979
spec 2880 339 5592
spec 32980 425 32981
spec 32900 282 32982
spec 32812 127 32983
spec 32726 17 32984
spec 32602 5 32985
spec 32506 1 32986
mp 5951 32987 5592
mp 6109 32988 5592
mp 2701 32989 5592
mp 32451 32990 5592
mp 32266 32991 5592
mp 32327 32438 32992
spec 32288 142 32993
mp 32034 32994 5592
mp 32269 5592 32995
intro 32996
gen 32997
mp 32268 5592 32998
intro 32999
dne 33000
mp 32253 5592 33001
intro 33002
gen 33003
mp 2925 5592 33004
intro 33005
dne 33006
intro 33007
intro 33008
intro 33009
gen 33010
gen 33011
gen 33012
intro 33013
intro 33014
intro 33015
gen 33016
gen 33017
gen 33018
mp 2970 32252 33019
intro 33020
imp 4766 32328
imp 25541 32328
imp 3380 4787
all 33024
all 33025
imp 33026 3401
imp 33027 89
imp 33028 89
imp 262 33029
imp 33030 89
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
all 33035
imp 33036 89
* 1 964
= 33038 4375
imp 33039 89
imp 33037 33040
imp 33041 89
imp 33042 89
all 33043
imp 33044 89
= 5860 964
imp 33046 89
all 33047
imp 33048 89
imp 33049 89
imp 25550 33050
imp 4771 33051
imp 33052 89
imp 33045 33053
imp 33054 89
imp 33055 89
imp 33023 33056
imp 33057 89
imp 33058 89
imp 33022 33059
imp 33060 89
imp 5854 2741
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
imp 2701 26104
imp 4771 33067
imp 33068 89
imp 33066 33069
imp 33070 89
imp 33071 89
imp 2708 33072
imp 33073 89
imp 33074 89
imp 5840 33075
imp 33076 89
imp 5618 32544
imp 32011 32544
imp 29764 5637
all 33080
all 33081
imp 33082 32562
imp 33083 89
imp 33084 89
imp 262 33085
imp 33086 89
imp 33087 89
all 33088
imp 33089 89
imp 33090 89
all 33091
imp 33092 89
* 1 2476
= 33094 3884
imp 33095 89
imp 33093 33096
imp 33097 89
imp 33098 89
all 33099
imp 33100 89
= 5973 2476
imp 33102 89
all 33103
imp 33104 89
imp 33105 89
imp 32020 33106
imp 5131 33107
imp 33108 89
imp 33101 33109
imp 33110 89
imp 33111 89
imp 33079 33112
imp 33113 89
imp 33114 89
imp 33078 33115
imp 33116 89
= 5143 5
imp 33118 89
all 33119
imp 33120 89
imp 33121 1283
imp 5201 33122
spec 26528 430 26529
spec 33123 51 33124
mp 5131 5592 5592
intro 33126
intro 33127
mp 5141 5592 33128
intro 33129
dne 33130
mp 5131 33125 33131
mp 5618 33132 5592
mp 26522 26523 33133
intro 33134
dne 33135
intro 33136
mp 33078 5592 33137
= 0 4375
= 334 3884
imp 33140 89
all 33141
imp 33142 89
spec 8352 4375 8353
= 334 21112
imp 33145 89
all 33146
imp 33147 89
imp 338 33148
imp 5686 33149
spec 846 339 5592
spec 33150 425 33151
mp 5613 33152 18641
mp 4537 33153 14441
mp 33143 33144 33154
= 1 3884
refl 4375
law 33157
subst 33156 4375 0 5592 33158
mp 33139 33155 33159
intro 33160
mp 32011 33161 5592
intro 33162
dne 33163
intro 33164
mp 33079 5592 33165
= 26618 3387
imp 33167 89
all 33168
imp 33169 89
+ 3392 2476
= 17 33171
imp 33172 89
all 33173
imp 33174 89
imp 33175 89
imp 33170 33176
imp 33177 89
imp 33178 89
imp 33026 33179
imp 33180 89
imp 33181 89
imp 262 33182
imp 33183 89
imp 33184 89
all 33185
imp 33186 89
imp 33187 89
all 33188
imp 33189 89
* 59 964
= 33191 4375
imp 33192 89
imp 33190 33193
imp 33194 89
spec 33099 59 5592
= 1434 29769
imp 33197 89
all 33198
imp 33199 89
+ 29774 1432
= 17 33201
imp 33202 89
all 33203
imp 33204 89
imp 33205 89
imp 33200 33206
imp 33207 89
imp 33208 89
imp 33082 33209
imp 33210 89
imp 33211 89
imp 262 33212
imp 33213 89
imp 33214 89
all 33215
imp 33216 89
imp 33217 89
all 33218
imp 33219 89
imp 5967 33220
imp 26687 5165
all 33222
all 33223
* 425 127
s 33225
+ 33226 1
= 33227 26694
imp 33228 89
all 33229
imp 33230 89
+ 26699 33225
= 17 33232
imp 33233 89
all 33234
imp 33235 89
imp 33236 89
imp 33231 33237
imp 33238 89
imp 33239 89
imp 33224 33240
imp 33241 89
imp 33242 89
imp 262 33243
imp 33244 89
imp 33245 89
all 33246
imp 33247 89
imp 33248 89
all 33249
imp 33250 89
imp 5825 33251
all 33252
imp 17437 1803
imp 33254 89
imp 33255 89
imp 262 33256
imp 33257 89
imp 33258 89
all 33259
imp 33260 89
imp 33261 89
all 33262
imp 33263 89
imp 18063 5776
all 33265
all 33266
= 1434 18073
imp 33268 89
all 33269
imp 33270 89
+ 18078 1432
= 17 33272
imp 33273 89
all 33274
imp 33275 89
imp 33276 89
imp 33271 33277
imp 33278 89
imp 33279 89
imp 33267 33280
imp 33281 89
imp 33282 89
imp 262 33283
imp 33284 89
imp 33285 89
all 33286
imp 33287 89
imp 33288 89
all 33289
imp 33290 89
imp 6474 33291
all 33292
all 33293
imp 22189 33294
spec 18201 282 18202
spec 33295 5 33296
mp 33264 33297 5592
spec 33253 142 33298
spec 33221 1 33299
mp 5854 33300 5592
mp 33190 5592 33301
* 69 2476
= 33303 1
* 385 2063
* 2599 385
= 33306 1
* 339 2063
* 430 385
= 33309 5860
refl 33308
law 33311
subst 33310 2063 425 5592 33312
= 33306 26759
refl 33305
law 33315
subst 33314 385 339 5592 33316
subst 33307 33308 4375 33313 33317
* 1 30314
= 1 33306
* 1 2604
* 5 33321
* 5 25787
* 17 33323
= 33324 1
* 64 2604
spec 26764 2604 26766
* 59 2604
* 69 25787
* 1 25787
= 33329 33330
refl 33328
law 33332
subst 33331 59 64 26773 33333
= 1 33329
spec 84 2604 26783
subst 33335 33328 33322 33336 33333
subst 33325 33328 33326 33334 33337
subst 33325 33326 33319 33327 33338
* 127 2063
* 5 33340
* 142 385
* 17 33342
= 33343 70
= 33342 1
* 5 2476
= 33346 59
refl 33038
law 33348
subst 33347 964 2604 27103 33349
* 828 17
* 482 1
* 5 1941
= 33352 33353
spec 85 127 26765
spec 33354 17 33355
* 912 17
* 2383 127
= 33358 828
spec 27101 1 27102
refl 33357
law 33361
subst 33359 912 828 33360 33362
= 1 33358
* 2351 1
* 282 59
= 33365 33366
all 33367
spec 86 127 5592
spec 33368 1 33369
spec 30344 17 33370
subst 33364 33357 33340 33371 33362
subst 33345 33357 33351 33363 33372
subst 33345 33351 33038 33356 33373
subst 33345 33038 33321 33350 33374
refl 33341
law 33376
subst 33344 33340 33321 33375 33377
* 2599 1
* 17 1941
= 33379 33380
spec 26781 127 26782
spec 33381 2063 33382
subst 33307 33341 33322 33378 33383
subst 33307 33322 33319 33339 33384
subst 33320 33305 33319 33385 33316
* 64 964
* 1336 2476
= 33388 26762
refl 33387
law 33390
subst 33389 964 2604 27103 33391
= 33303 33094
refl 33191
law 33394
subst 33393 59 64 26773 33395
subst 33304 33387 33326 33392 33396
subst 33304 33326 33319 33327 33397
subst 33304 33319 33305 33386 33398
subst 33304 33305 4375 33318 33399
mp 33192 33302 33400
intro 33401
mp 33195 33196 33402
intro 33403
mp 33101 5592 33404
= 5973 142
imp 33406 89
all 33407
imp 33408 89
imp 33409 89
= 5202 282
imp 33411 89
all 33412
imp 33413 89
imp 33414 89
= 5202 2351
imp 33416 89
all 33417
imp 33418 89
imp 33419 89
imp 5207 33420
imp 33415 33421
imp 6253 33422
imp 6264 32708
imp 32630 33424
imp 6382 33425
all 33426
spec 2683 430 5592
spec 33427 127 33428
spec 33423 17 33429
mp 5142 33430 5592
= 4026 430
imp 33432 89
imp 22189 33433
imp 33434 89
imp 33435 89
all 33436
imp 33437 89
imp 7785 33410
imp 5131 33439
imp 33440 89
imp 33438 33441
imp 33442 89
imp 33443 89
imp 17029 33444
imp 33445 89
imp 33446 89
imp 22175 33447
imp 33448 89
imp 22268 7959
imp 33450 89
imp 33451 89
all 33452
imp 33453 89
imp 33454 29563
imp 33455 89
imp 33456 89
imp 17073 33457
imp 33458 89
imp 33459 89
imp 22254 33460
imp 33461 89
imp 33462 29562
imp 17233 9016
imp 33464 89
imp 33465 89
all 33466
imp 33467 89
imp 33468 32171
imp 33469 89
imp 33470 89
imp 9014 33471
imp 33472 89
imp 33473 89
imp 17219 33474
imp 33475 89
imp 33476 32170
all 33477
imp 6899 1934
imp 33479 89
imp 33480 89
all 33481
imp 33482 89
imp 1940 6433
imp 6427 33484
imp 33485 89
imp 33483 33486
imp 33487 89
imp 33488 89
imp 536 33489
imp 33490 89
imp 33491 89
imp 6885 33492
imp 33493 89
imp 33494 33485
all 33495
all 33496
spec 2103 430 5592
spec 33497 339 33498
spec 33478 282 33499
spec 33463 127 33500
mp 33449 33501 5592
mp 5131 33502 33131
mp 7785 33503 5592
mp 33410 33431 33504
imp 5967 28377
imp 33506 89
imp 33507 89
all 33508
imp 33509 89
imp 6109 26154
imp 5131 33511
imp 33512 89
imp 33510 33513
imp 33514 89
imp 33515 89
imp 16972 33516
imp 33517 89
imp 33518 89
imp 5952 33519
imp 33520 89
imp 5192 7779
imp 33522 89
imp 33523 89
all 33524
imp 33525 89
imp 33526 32121
imp 33527 89
imp 33528 89
imp 17029 33529
imp 33530 89
imp 33531 89
imp 5148 33532
imp 33533 89
imp 33534 32120
imp 17233 7959
imp 33536 89
imp 33537 89
all 33538
imp 33539 89
imp 33540 32649
imp 33541 89
imp 33542 89
imp 7943 33543
imp 33544 89
imp 33545 89
imp 17219 33546
imp 33547 89
imp 33548 32648
all 33549
spec 33497 425 33498
spec 33550 142 33551
spec 33535 17 33552
mp 33521 33553 5592
mp 5131 33554 33131
mp 6109 33555 5592
mp 26154 33505 33556
intro 33557
intro 33558
mp 33108 33405 33559
intro 33560
mp 33111 33166 33561
intro 33562
mp 33114 33138 33563
intro 33564
intro 33565
mp 2740 5592 5592
intro 33567
intro 33568
mp 33062 5592 33569
intro 33570
dne 33571
mp 2740 33566 33572
intro 33573
mp 5854 5592 5592
intro 33575
intro 33576
mp 33062 5592 33577
intro 33578
dne 33579
mp 5854 33574 33580
intro 33581
mp 33063 33582 5592
mp 33117 5592 33583
intro 33584
gen 33585
mp 33065 5592 33586
intro 33587
dne 33588
intro 33589
mp 33068 5592 5592
intro 33591
intro 33592
mp 33070 5592 33593
intro 33594
dne 33595
mp 33068 33590 33596
intro 33597
mp 33066 5592 5592
intro 33599
intro 33600
mp 33070 5592 33601
intro 33602
dne 33603
mp 33066 33598 33604
intro 33605
mp 33071 5592 5592
intro 33607
intro 33608
mp 33073 5592 33609
intro 33610
dne 33611
mp 33071 33606 33612
intro 33613
mp 2708 5592 5592
intro 33615
intro 33616
mp 33073 5592 33617
intro 33618
dne 33619
mp 2708 33614 33620
intro 33621
mp 33074 5592 5592
intro 33623
intro 33624
mp 33076 5592 33625
intro 33626
dne 33627
mp 33074 33622 33628
intro 33629
mp 5840 5592 5592
intro 33631
intro 33632
mp 33076 5592 33633
intro 33634
dne 33635
mp 5840 33630 33636
intro 33637
mp 33077 33638 5592
intro 33639
mp 2742 5592 33569
intro 33641
dne 33642
mp 2740 33640 33643
intro 33644
mp 2739 5592 5592
intro 33646
intro 33647
mp 2742 5592 33648
intro 33649
dne 33650
mp 2739 33645 33651
intro 33652
mp 2743 33653 5592
mp 33061 5592 33654
intro 33655
gen 33656
mp 2745 5592 33657
intro 33658
dne 33659
intro 33660
mp 2754 5592 5592
intro 33662
intro 33663
mp 2756 5592 33664
intro 33665
dne 33666
mp 2754 33661 33667
intro 33668
mp 2746 5592 5592
intro 33670
intro 33671
mp 2756 5592 33672
intro 33673
dne 33674
mp 2746 33669 33675
intro 33676
mp 2757 5592 5592
intro 33678
intro 33679
mp 2759 5592 33680
intro 33681
dne 33682
mp 2757 33677 33683
intro 33684
mp 2759 5592 33617
intro 33686
dne 33687
mp 2708 33685 33688
intro 33689
mp 2760 5592 5592
intro 33691
intro 33692
mp 2762 5592 33693
intro 33694
dne 33695
mp 2760 33690 33696
intro 33697
mp 2707 5592 5592
intro 33699
intro 33700
mp 2762 5592 33701
intro 33702
dne 33703
mp 2707 33698 33704
intro 33705
mp 2763 33706 5592
intro 33707
intro 33708
intro 33709
intro 33710
intro 33711
gen 33712
gen 33713
gen 33714
gen 33715
gen 33716
gen 33717
gen 33718
mp 2881 33021 33719
intro 33720
imp 920 1658
imp 1658 920
imp 33723 89
imp 33722 33724
imp 1085 2643
all 33726
imp 979 751
imp 938 33728
all 33729
= 59 161
imp 33731 89
all 33732
imp 33733 89
imp 33734 938
imp 938 33734
imp 33736 89
imp 33735 33737
imp 33738 89
imp 33730 33739
all 33740
spec 2669 5 5592
spec 33741 1 33742
spec 2667 17 33743
mp 3581 5592 5592
intro 33745
intro 33746
mp 3583 5592 33747
intro 33748
dne 33749
spec 3580 1 33750
mp 1085 33751 5592
mp 1630 33752 5592
subst 1085 1 127 33753 5592
mp 2409 5592 33754
intro 33755
dne 33756
intro 33757
intro 33758
gen 33759
mp 33727 33744 33760
mp 33722 5592 5592
intro 33762
intro 33763
mp 33725 33761 33764
intro 33765
dne 33766
mp 920 33767 5592
mp 1658 5592 33768
intro 33769
intro 33770
intro 33771
intro 33772
gen 33773
gen 33774
gen 33775
mp 2684 33721 33776
intro 33777
imp 2608 938
imp 938 2608
imp 33780 89
imp 33779 33781
= 59 25787
imp 33783 89
all 33784
imp 33785 89
imp 33786 1023
imp 1023 33786
imp 33788 89
imp 33787 33789
imp 33790 89
imp 33730 33791
imp 33734 1085
imp 1085 33734
imp 33794 89
imp 33793 33795
imp 33796 89
imp 2645 33797
all 33798
spec 2657 5 5592
spec 33799 17 33800
spec 33792 1 33801
mp 2661 33802 5592
mp 33779 5592 5592
intro 33804
intro 33805
mp 33782 33803 33806
intro 33807
dne 33808
subst 1370 69 1336 21392 5592
mp 2608 33809 33810
intro 33811
mp 2662 5592 33812
= 1 964
subst 33814 69 1336 21392 28202
= 70 163
imp 33816 89
all 33817
imp 33818 89
imp 28234 33819
spec 923 1 5592
spec 922 5 33821
spec 33820 17 33822
mp 938 33823 5592
subst 1370 1336 69 33815 33824
intro 33825
mp 2663 33813 33826
intro 33827
intro 33828
gen 33829
gen 33830
gen 33831
mp 2670 33778 33832
intro 33833
= 59 163
imp 33835 89
all 33836
imp 33837 89
imp 1023 2630
imp 938 33839
all 33840
imp 33841 89
imp 2626 33842
imp 33843 89
imp 33844 89
imp 97 33845
imp 33846 89
= 55 127
imp 33848 89
all 33849
imp 33850 89
imp 1085 2630
imp 1023 33852
all 33853
imp 33854 89
imp 33851 33855
imp 33856 89
imp 33857 89
imp 2626 33858
imp 33859 89
= 59 2476
imp 33861 89
all 33862
imp 33863 89
* 142 51
= 59 33865
imp 33866 89
all 33867
imp 33868 89
imp 33864 33869
imp 33734 33870
imp 33860 33871
= 55 142
imp 33873 89
all 33874
imp 33875 89
imp 979 2630
imp 1085 33877
all 33878
imp 33879 89
imp 33876 33880
imp 33881 89
imp 33882 89
imp 33851 33883
imp 33884 89
= 59 21496
imp 33886 89
all 33887
imp 33888 89
imp 2603 33889
imp 2608 33890
imp 33885 33891
all 33892
imp 2584 1085
imp 979 33894
all 33895
imp 33896 89
imp 2576 33897
imp 33898 89
imp 33899 89
imp 2580 33900
imp 33901 89
imp 2598 2608
imp 2603 33903
imp 33902 33904
all 33905
all 33906
spec 2615 1 5592
spec 2614 5 33908
spec 33907 51 33909
spec 33893 17 33910
spec 33872 1 33911
spec 2641 1 5592
spec 2640 5 33913
mp 2645 33914 5592
mp 33847 33912 33915
= 2063 70
spec 33836 17 5592
= 1 163
spec 21390 1 21391
refl 70
law 33921
subst 33919 70 2063 33920 33922
mp 33917 33918 33923
intro 33924
mp 33838 33916 33925
mp 2649 33926 5592
subst 1370 21496 17 21507 33927
intro 33928
mp 2650 5592 33929
= 70 142
imp 33931 89
all 33932
imp 33933 89
= 70 2383
imp 33935 89
all 33936
imp 33937 89
imp 33934 33938
spec 922 17 33821
spec 33939 5 33940
mp 1023 33941 5592
intro 33942
mp 2651 33930 33943
intro 33944
intro 33945
gen 33946
gen 33947
gen 33948
mp 2658 33834 33949
intro 33950
spec 97 5 5592
mp 2626 5592 33952
mp 97 5592 16836
spec 2618 1 5592
spec 2617 51 33955
spec 33726 1 5592
mp 1023 33957 5592
mp 938 33958 5592
mp 751 33956 33959
intro 33960
intro 33961
gen 33962
mp 2633 33954 33963
intro 33964
mp 2636 33953 33965
intro 33966
intro 33967
gen 33968
gen 33969
mp 2642 33951 33970
intro 33971
spec 92 5 5592
subst 1658 5 1 5592 33973
intro 33974
gen 33975
gen 33976
mp 2619 33972 33977
intro 33978
= 59 25580
imp 33980 89
all 33981
imp 33982 89
= 59 1249
imp 33984 89
all 33985
imp 33986 89
= 59 25583
imp 33988 89
all 33989
imp 33990 89
= 59 4121
imp 33992 89
all 33993
imp 33994 89
imp 33995 938
imp 33991 33996
all 33997
imp 33998 89
imp 33987 33999
imp 34000 89
imp 34001 89
imp 33983 34002
imp 34003 89
imp 34004 89
all 34005
* 282 430
= 59 34007
imp 34008 89
all 34009
imp 34010 89
imp 34011 2303
all 34012
imp 34013 89
imp 938 34014
imp 34015 89
imp 34016 89
imp 33991 34017
imp 34018 89
imp 34019 89
all 34020
imp 34021 89
spec 2567 482 5592
spec 34022 385 34023
= 70 25787
imp 34025 89
all 34026
imp 34027 89
= 912 1249
imp 34029 89
all 34030
imp 34031 89
= 912 25580
imp 34033 89
all 34034
imp 34035 89
mp 34001 5592 5592
intro 34037
intro 34038
mp 34003 5592 34039
intro 34040
dne 34041
mp 33998 5592 5592
intro 34043
intro 34044
mp 34000 34042 34045
intro 34046
dne 34047
spec 33997 17 34048
= 2594 2594
spec 34034 282 5592
refl 2594
law 34052
mp 34050 34051 34053
intro 34054
mp 34036 34049 34055
= 2599 2599
spec 34030 142 5592
refl 2599
law 34059
mp 34057 34058 34060
intro 34061
mp 34032 34056 34062
* 142 282
= 912 34064
imp 34065 89
all 34066
imp 34067 89
= 70 34064
imp 34069 89
all 34070
imp 34071 89
imp 1658 1945
imp 2409 34073
imp 1370 2006
imp 2074 34075
all 34076
spec 1974 17 5592
spec 34077 5 34078
spec 34074 25787 34079
= 912 4121
imp 34081 89
all 34082
imp 34083 89
= 912 25583
imp 34085 89
all 34086
imp 34087 89
= 59 25828
imp 34089 89
all 34090
imp 34091 89
imp 34092 1023
imp 34011 34093
= 70 4121
imp 34095 89
all 34096
imp 34097 89
all 34094
imp 34099 89
imp 34098 34100
= 70 25583
imp 34102 89
all 34103
imp 34104 89
imp 34101 89
imp 34106 89
imp 34105 34107
mp 34106 5592 5592
intro 34109
intro 34110
mp 34108 5592 34111
intro 34112
dne 34113
mp 34099 5592 5592
intro 34115
intro 34116
mp 34101 34114 34117
intro 34118
dne 34119
spec 34094 17 34120
mp 34088 34121 5592
mp 34084 34122 5592
mp 916 34080 34123
= 59 27987
imp 34125 89
all 34126
imp 34127 89
* 21222 1
= 34129 2351
imp 34130 89
all 34131
imp 34132 89
imp 1370 34133
* 20780 1
= 34135 17854
imp 34136 89
all 34137
imp 34138 89
imp 1370 34139
all 34140
spec 2571 127 5592
spec 34141 1 34142
spec 34134 142 34143
imp 2974 2584
imp 2692 34145
= 2002 425
imp 34147 89
all 34148
imp 34149 89
all 34146
imp 34151 89
imp 34150 34152
= 2002 339
imp 34154 89
all 34155
imp 34156 89
imp 34153 89
imp 34158 89
imp 34157 34159
mp 34158 5592 5592
intro 34161
intro 34162
mp 34160 5592 34163
intro 34164
dne 34165
mp 34151 5592 5592
intro 34167
intro 34168
mp 34153 34166 34169
intro 34170
dne 34171
spec 34146 1 34172
= 30342 25583
imp 34174 89
all 34175
imp 34176 89
imp 34133 1370
imp 2166 34178
imp 34139 1370
imp 2701 34180
all 34181
spec 1984 127 5592
spec 34182 1 34183
spec 34179 425 34184
mp 1654 34185 5592
= 1 2383
refl 912
law 34188
subst 34187 912 5 5592 34189
mp 34105 5592 5592
intro 34191
intro 34192
mp 34108 5592 34193
intro 34194
dne 34195
subst 34011 5 912 34190 34196
mp 34177 34186 34197
mp 2974 34173 34198
= 30342 4121
imp 34200 89
all 34201
imp 34202 89
spec 34179 282 34184
mp 1654 34204 5592
mp 34098 5592 5592
intro 34206
intro 34207
mp 34101 34114 34208
intro 34209
dne 34210
subst 34092 5 912 34190 34211
mp 34203 34205 34212
mp 2584 34199 34213
mp 979 34144 34214
subst 34128 912 5 5592 34215
mp 34072 34124 34216
mp 34068 5592 34217
intro 34218
gen 34219
mp 1657 34063 34220
intro 34221
dne 34222
mp 34028 5592 34223
intro 34224
gen 34225
mp 34006 34024 34226
intro 34227
dne 34228
mp 2608 5592 34229
intro 34230
= 1 2604
= 828 0
spec 49 17 5592
subst 34233 0 5 16860 34234
refl 1336
law 34236
subst 34232 1336 0 34235 34237
spec 102 1 5592
subst 1370 0 1336 34238 34239
mp 2608 5592 34240
intro 34241
mp 2882 34231 34242
intro 34243
dne 34244
intro 34245
intro 34246
intro 34247
gen 34248
gen 34249
gen 34250
gen 34251
gen 34252
mp 2616 33979 34253
intro 34254
* 2476 1
= 34256 161
imp 34257 89
all 34258
imp 34259 89
spec 34258 1 5592
* 2476 5
= 34262 1
* 142 163
= 34264 1941
refl 30340
law 34266
subst 34265 70 5 5592 34267
= 1 34264
= 34264 1
subst 34265 70 2063 33920 34267
subst 34270 33340 33321 33375 34271
subst 34269 30340 33321 34272 34267
* 25787 5
= 34274 1
* 17 828
* 127 482
= 34277 1
* 2063 127
* 385 1
* 5 912
= 34280 34281
spec 85 17 26765
spec 34282 127 34283
* 70 127
* 163 142
= 34286 4026
refl 34285
law 34288
subst 34287 70 2063 33920 34289
= 1 34286
spec 30345 1 30346
spec 26780 127 34292
subst 34291 34285 34276 34293 34289
subst 34278 34285 34279 34290 34294
subst 34278 34279 33321 34284 34295
* 127 2383
= 34297 912
refl 30318
law 34299
subst 34298 912 828 33360 34300
spec 30361 1 30362
subst 34275 30318 34276 34301 34302
subst 34275 34276 33321 34296 34303
= 34262 64
refl 1976
law 34306
subst 34305 964 2604 27103 34307
subst 34263 30317 33321 34304 34308
subst 34263 33321 30340 34273 34309
subst 34263 30340 163 34268 34310
mp 1977 34261 34311
intro 34312
mp 34260 5592 34313
intro 34314
gen 34315
mp 1369 5592 34316
intro 34317
dne 34318
intro 34319
gen 34320
gen 34321
gen 34322
mp 2572 34255 34323
intro 34324
= 25 17
imp 34326 89
all 34327
imp 34328 89
imp 979 2303
all 34330
imp 34331 89
imp 938 34332
imp 34333 89
imp 34334 89
imp 1085 34335
imp 34336 89
imp 34337 89
all 34338
imp 34339 89
imp 18609 34340
imp 16923 2562
all 34342
spec 2565 5 5592
spec 34343 5 34344
spec 34341 1 34345
spec 107 5 5592
mp 34329 34346 34347
gen 34348
gen 34349
mp 2568 34325 34350
intro 34351
= 25 359
imp 34353 89
all 34354
imp 34355 89
imp 34356 2562
all 34357
all 34358
imp 2565 34359
all 34360
= 25 0
imp 34362 89
all 34363
imp 34364 89
imp 34365 2562
all 34366
all 34367
ind 2565
imp 1023 2242
all 34370
imp 34371 89
imp 92 34372
imp 34373 89
imp 34374 89
imp 938 34375
imp 34376 89
spec 2560 1 5592
= 70 17
imp 34379 89
all 34380
imp 34381 89
imp 1023 1023
imp 938 34383
all 34384
imp 34385 89
imp 34382 34386
imp 34387 89
imp 34388 89
imp 1370 34389
imp 34390 89
spec 1618 5 5592
mp 34365 34392 5592
subst 1639 5 0 34393 6713
spec 2250 1 5592
subst 34391 0 5 34394 34395
mp 34377 34378 34396
intro 34397
intro 34398
gen 34399
gen 34400
mp 34368 34369 34401
imp 535 1631
= 2268 17
imp 34404 89
all 34405
imp 34406 89
imp 34407 89
imp 1030 34408
imp 34409 89
imp 529 34410
imp 34411 89
imp 34403 34412
imp 34413 89
imp 34414 89
all 34415
spec 2301 1 5592
spec 2300 5 34417
imp 2553 89
all 34419
imp 34420 89
imp 2435 89
all 34422
imp 17978 2562
imp 4873 2562
all 34425
spec 34426 1 5592
spec 34424 17 34427
= 7 450
imp 34429 89
all 34430
imp 34431 89
spec 926 1 5592
spec 925 127 34433
= 128 450
imp 34435 89
all 34436
imp 34437 89
spec 28167 359 28168
mp 34411 5592 5592
intro 34440
intro 34441
mp 34413 5592 34442
intro 34443
dne 34444
mp 529 34445 19115
mp 34409 34446 21546
intro 34447
dne 34448
mp 1030 34439 34449
mp 34438 34450 5592
mp 34432 34434 34451
mp 592 34428 34452
imp 2584 2419
all 34454
imp 34455 89
imp 1085 34456
imp 34457 89
imp 34458 89
imp 979 34459
imp 34460 89
imp 34461 89
all 34462
imp 34463 89
spec 34462 1 5592
= 17 127
imp 2123 34466
+ 2002 127
= 34468 142
imp 34469 89
all 34470
imp 34471 89
imp 34472 89
imp 2475 34473
imp 34474 89
imp 1516 34475
imp 34476 89
imp 34467 34477
imp 34478 89
imp 2584 938
imp 1085 34480
all 34481
imp 34482 89
imp 979 34483
imp 34484 89
imp 34485 89
imp 1023 34486
imp 34487 89
imp 34488 34461
imp 34479 34489
= 5 142
imp 2700 34491
+ 2167 17
= 34493 282
imp 34494 89
all 34495
imp 34496 89
imp 34497 89
imp 429 34498
imp 34499 89
imp 4894 34500
imp 34501 89
imp 34492 34502
imp 34503 89
imp 2974 938
imp 1023 34505
all 34506
imp 34507 89
imp 2584 34508
imp 34509 89
imp 34510 89
imp 938 34511
imp 34512 89
imp 2974 34480
all 34514
imp 34515 89
imp 979 34516
imp 34517 89
imp 34518 89
imp 2584 34519
imp 34520 89
imp 34513 34521
imp 34504 34522
all 34523
imp 4544 2528
= 22533 127
imp 34526 89
all 34527
imp 34528 89
imp 34529 89
imp 540 34530
imp 34531 89
imp 4537 34532
imp 34533 89
imp 34525 34534
imp 34535 89
imp 2692 938
imp 1023 34537
all 34538
imp 34539 89
imp 2974 34540
imp 34541 89
imp 34542 89
imp 938 34543
imp 34544 89
imp 2692 2312
all 34546
imp 34547 89
imp 1023 34548
imp 34549 89
imp 34550 89
imp 2974 34551
imp 34552 89
imp 34545 34553
imp 34536 34554
all 34555
all 34556
spec 2558 127 5592
spec 34557 17 34558
spec 34524 5 34559
spec 34490 1 34560
mp 2545 34561 5592
mp 2435 34562 5592
mp 2553 34465 34563
intro 34564
mp 34464 5592 34565
intro 34566
gen 34567
mp 34423 34453 34568
intro 34569
dne 34570
mp 34421 5592 34571
intro 34572
gen 34573
mp 34416 34418 34574
intro 34575
dne 34576
mp 2562 5592 34577
intro 34578
subst 34391 0 5 16860 34395
mp 34377 34378 34580
intro 34581
mp 2562 5592 34582
intro 34583
mp 2882 34579 34584
intro 34585
dne 34586
intro 34587
gen 34588
gen 34589
intro 34590
gen 34591
mp 34361 34402 34592
mp 2566 34352 34593
intro 34594
imp 979 34480
all 34596
imp 34597 89
imp 979 34598
imp 34599 89
imp 34600 89
imp 1085 34601
imp 34602 89
imp 34603 34461
imp 2584 2303
all 34605
imp 34606 89
imp 938 34607
imp 34608 89
imp 34609 89
imp 979 34610
imp 34611 89
imp 1023 34480
all 34613
imp 34614 89
imp 979 34615
imp 34616 89
imp 34617 89
imp 938 34618
imp 34619 89
imp 34612 34620
all 34621
spec 2323 17 5592
spec 34622 127 34623
spec 34604 1 34624
+ 142 2002
= 2361 34626
imp 34627 89
all 34628
imp 34629 89
imp 34630 89
all 34631
imp 34632 89
+ 142 17854
+ 282 2167
= 34634 34635
imp 34636 89
all 34637
imp 34638 89
imp 34639 89
all 34640
imp 34641 89
imp 34488 34603
imp 34642 34643
+ 282 4578
+ 127 2747
= 34645 34646
imp 34647 89
all 34648
imp 34649 89
imp 34650 89
all 34651
imp 34652 89
imp 979 34505
all 34654
imp 34655 89
imp 2584 34656
imp 34657 89
imp 34658 89
imp 1085 34659
imp 34660 89
imp 34661 34513
imp 34653 34662
all 34663
+ 142 18263
+ 127 5860
= 34665 34666
imp 34667 89
all 34668
imp 34669 89
imp 34670 89
all 34671
imp 34672 89
imp 1085 34537
all 34674
imp 34675 89
imp 2974 34676
imp 34677 89
imp 34678 89
imp 1023 34679
imp 34680 89
imp 34681 34545
imp 34673 34682
all 34683
all 34684
spec 2440 127 5592
spec 34685 5 34686
spec 34664 17 34687
spec 34644 1 34688
imp 2123 2266
= 21722 142
imp 34691 89
all 34692
imp 34693 89
imp 34694 89
imp 2485 34695
imp 34696 89
imp 1516 34697
imp 34698 89
imp 34690 34699
imp 34700 89
+ 17 17854
= 34702 34635
imp 34703 89
all 34704
imp 34705 89
imp 34706 89
all 34707
imp 34708 89
imp 34701 34709
+ 425 912
= 2339 34711
imp 34712 89
all 34713
imp 34714 89
imp 34715 89
all 34716
imp 34717 89
imp 21677 34718
all 34719
spec 2526 17 5592
spec 34720 127 34721
spec 34710 5 34722
mp 2545 34723 5592
mp 34633 34689 34724
mp 2435 34725 5592
mp 2427 34625 34726
intro 34727
intro 34728
gen 34729
gen 34730
gen 34731
gen 34732
mp 2559 34595 34733
intro 34734
imp 4701 89
all 34736
= 2252 282
imp 34738 89
imp 1030 34739
imp 34740 89
imp 34741 89
all 34742
imp 34743 89
imp 417 34744
imp 34745 89
imp 424 34746
imp 34747 89
imp 34748 89
all 34749
imp 34750 89
spec 2470 17 5592
spec 34751 5 34752
+ 282 1941
= 2384 34754
imp 34755 89
all 34756
imp 34757 89
imp 34758 89
all 34759
imp 34760 89
spec 34759 1 5592
+ 5 70
+ 127 18994
= 34763 34764
spec 2518 0 5592
= 2339 1
+ 163 17
= 34768 1
* 127 0
+ 142 34770
= 1 34771
= 34771 1
= 34771 143
refl 34764
law 34775
subst 34774 18994 0 22847 34776
subst 34773 20424 127 20430 34777
subst 34772 34764 127 34778 34776
= 5 127
imp 535 34780
+ 912 17
= 34782 142
imp 34783 89
all 34784
imp 34785 89
imp 34786 89
imp 1231 34787
imp 34788 89
imp 529 34789
imp 34790 89
imp 34781 34791
imp 34792 89
imp 19126 89
imp 21707 4519
imp 34794 34795
spec 21736 1 21765
spec 34796 5 34797
mp 4701 34798 5592
mp 34793 34799 5592
subst 34769 127 34764 34779 34800
+ 2063 5
= 1 34768
= 34768 42
refl 2286
law 34805
subst 34804 70 2063 33920 34806
subst 34803 2286 34802 34807 34806
+ 5 2063
spec 16939 2063 16940
= 2339 25
refl 34763
law 34812
subst 34811 70 2063 33920 34813
subst 34767 34809 34802 34810 34814
subst 34767 34802 2286 34808 34815
subst 34767 2286 34764 34801 34816
mp 34765 34766 34817
intro 34818
mp 2520 34762 34819
intro 34820
mp 34761 5592 34821
intro 34822
gen 34823
mp 34737 34753 34824
intro 34825
dne 34826
intro 34827
gen 34828
gen 34829
gen 34830
mp 2527 34735 34831
intro 34832
imp 21707 2450
imp 21694 34834
imp 975 34835
imp 21733 2490
imp 21720 34837
imp 1516 34838
all 34839
imp 21759 20671
imp 21747 34841
imp 529 34842
all 34843
all 34844
spec 2508 127 5592
spec 34845 17 34846
spec 34840 5 34847
spec 34836 1 34848
mp 529 34849 19115
mp 2457 34850 5592
mp 2279 34851 5592
mp 2255 34852 21538
intro 34853
dne 34854
mp 2253 5592 34855
intro 34856
mp 2267 5592 5592
intro 34858
intro 34859
mp 2278 5592 34860
intro 34861
dne 34862
mp 535 34863 5592
spec 3 1 5592
= 964 1
spec 49 5 5592
= 964 2063
subst 34868 17 0 5592 28202
subst 34866 16898 0 34867 34869
subst 21403 69 0 34870 21405
subst 21386 2 1 34865 34871
subst 21386 1 127 34864 34872
mp 2253 5592 34873
intro 34874
mp 1940 34857 34875
intro 34876
dne 34877
intro 34878
intro 34879
gen 34880
gen 34881
gen 34882
gen 34883
mp 2515 34833 34884
intro 34885
mp 529 19103 5592
= 1050 142
imp 34888 89
imp 2533 34889
imp 34890 89
= 2534 282
imp 34892 89
all 34893
imp 34894 89
imp 34895 89
imp 2533 34896
imp 34897 89
imp 2475 34893
imp 34899 89
= 4750 425
imp 34901 89
imp 4749 34902
imp 34903 89
imp 2528 89
imp 16935 34905
+ 2351 1
= 34907 425
imp 34908 89
imp 4749 34909
imp 34910 89
imp 28371 2492
imp 34912 89
imp 34911 34913
imp 19162 34914
spec 19191 1 19247
spec 34915 17 34916
mp 19153 34917 5592
mp 34900 34918 5592
mp 2528 5592 5592
intro 34920
intro 34921
mp 34906 34919 34922
intro 34923
dne 34924
subst 34904 5 17 34925 5592
intro 34926
mp 2475 5592 5592
mp 34892 34928 5592
intro 34929
mp 34900 34927 34930
mp 2481 5592 34931
intro 34932
gen 34933
mp 34894 5592 34934
intro 34935
dne 34936
intro 34937
mp 34895 5592 5592
intro 34939
intro 34940
mp 34897 5592 34941
intro 34942
dne 34943
mp 34895 34938 34944
intro 34945
mp 2533 5592 5592
intro 34947
intro 34948
mp 34897 5592 34949
intro 34950
dne 34951
mp 2533 34946 34952
intro 34953
imp 1536 34491
imp 975 34898
imp 34956 89
imp 34955 34957
mp 34956 5592 5592
intro 34959
intro 34960
mp 34958 5592 34961
intro 34962
dne 34963
mp 975 34964 5592
mp 34898 34954 34965
intro 34966
mp 2447 34967 19288
intro 34968
mp 2445 34969 19296
intro 34970
mp 2450 34971 5592
mp 34891 5592 34972
intro 34973
gen 34974
mp 2452 34887 34975
intro 34976
dne 34977
intro 34978
intro 34979
intro 34980
gen 34981
gen 34982
gen 34983
gen 34984
mp 2509 34886 34985
intro 34986
imp 4621 338
imp 31301 34988
spec 14497 183 14498
spec 34989 142 34990
spec 14513 17 14514
mp 19109 34992 18749
mp 31297 34991 34993
intro 34928
intro 34995
mp 2480 5592 34996
intro 34997
dne 34998
mp 2475 34994 34999
mp 1516 24093 35000
= 142 17
imp 2223 89
imp 35002 35003
imp 35004 89
= 593 6
imp 35006 89
all 35007
imp 35008 89
* 208 142
+ 35010 127
= 35011 425
imp 35012 89
imp 35009 35013
imp 35014 89
* 208 17
+ 35016 5
= 35017 425
imp 35018 89
imp 188 35019
imp 35020 89
= 1530 127
imp 35022 89
all 35023
imp 35024 89
imp 4936 23011
imp 10272 35026
spec 229 142 5592
spec 35027 17 35028
= 360 183
imp 35030 89
all 35031
imp 35032 89
* 6 127
+ 35034 17
= 35035 339
+ 58 142
= 35037 339
imp 35038 592
imp 35036 35039
imp 35033 35040
= 593 359
imp 35042 89
all 35043
imp 35044 89
+ 1733 127
= 35046 430
+ 3047 282
= 35048 430
imp 35049 219
imp 35047 35050
imp 35045 35051
all 35052
= 1586 450
imp 35054 89
all 35055
imp 35056 89
+ 10205 142
= 35058 541
= 647 541
imp 35060 219
imp 35059 35061
imp 35057 35062
all 35063
all 35064
= 628 1538
= 631 1538
imp 35067 219
imp 35066 35068
imp 627 35069
all 35070
all 35071
all 35072
= 628 1728
= 631 1728
imp 35075 219
imp 35074 35076
imp 627 35077
all 35078
all 35079
all 35080
all 35081
spec 640 425 5592
spec 35082 1 35083
spec 35073 5 35084
spec 35065 127 35085
spec 35053 17 35086
spec 35041 142 35087
mp 188 35088 5592
mp 35018 35089 5592
mp 35012 35090 5592
mp 35025 35029 35091
= 1586 183
imp 35093 89
all 35094
imp 35095 89
* 6 282
+ 35097 142
= 35098 339
+ 58 17
= 35100 339
imp 35101 4936
imp 35099 35102
imp 35096 35103
= 4937 359
imp 35105 89
all 35106
imp 35107 89
+ 1733 282
= 35109 430
+ 3047 127
= 35111 430
imp 35112 219
imp 35110 35113
imp 35108 35114
all 35115
= 3077 450
imp 35117 89
all 35118
imp 35119 89
+ 10205 425
= 35121 541
imp 35122 35061
imp 35120 35123
all 35124
all 35125
spec 35073 127 35084
spec 35126 5 35127
spec 35116 142 35128
spec 35104 17 35129
mp 35009 35130 5592
mp 35012 35131 5592
mp 35018 35132 5592
mp 18553 35092 35133
mp 35002 5592 35134
+ 35010 5
= 35011 35136
= 15177 42
imp 35138 35002
spec 30923 5 30924
spec 35139 35010 35140
= 35098 1
= 35035 35100
subst 3675 142 17 35134 8702
refl 35017
law 35145
subst 35143 17 142 35144 35146
= 1 35035
subst 35148 35017 425 5592 35146
subst 30833 35017 35136 35147 35149
subst 35142 425 35136 35150 5592
mp 35137 35141 35151
mp 2223 35135 35152
intro 35153
intro 35154
mp 35018 5592 5592
intro 35156
intro 35157
mp 35020 5592 35158
intro 35159
dne 35160
mp 35018 35155 35161
intro 35162
mp 188 5592 5592
intro 35164
intro 35165
mp 35020 5592 35166
intro 35167
dne 35168
mp 188 35163 35169
intro 35170
+ 828 17
= 35172 339
imp 35173 89
imp 12590 35174
imp 35175 89
subst 35176 282 208 5592 5592
mp 35021 35171 35177
intro 35178
mp 35012 5592 5592
intro 35180
intro 35181
mp 35014 5592 35182
intro 35183
dne 35184
mp 35012 35179 35185
intro 35186
mp 35009 5592 5592
intro 35188
intro 35189
mp 35014 5592 35190
intro 35191
dne 35192
mp 35009 35187 35193
intro 35194
+ 19856 142
= 35196 339
imp 35197 89
imp 19372 35198
imp 35199 89
subst 35200 282 208 5592 5592
mp 35015 35195 35201
mp 35005 5592 35202
intro 35203
gen 35204
mp 24092 35001 35205
intro 35206
dne 35207
intro 35208
intro 35209
gen 35210
gen 35211
gen 35212
gen 35213
gen 35214
gen 35215
mp 2502 34987 35216
intro 35217
= 2252 142
imp 35219 89
imp 1030 35220
imp 35221 89
imp 35222 89
all 35223
imp 35224 89
imp 35225 89
all 35226
imp 35227 89
imp 338 35228
spec 2264 5 5592
spec 35229 1 35230
spec 14431 1 14432
mp 112 35232 6715
subst 206 0 1 5592 14437
mp 206 5592 35234
intro 35235
mp 8351 35233 35236
mp 338 35231 35237
imp 34737 89
imp 21253 89
all 35240
imp 35241 89
spec 35240 5 5592
imp 2450 21694
imp 2490 21720
all 35245
imp 20671 21747
all 35247
all 35248
spec 2461 127 5592
spec 35249 17 35250
spec 35246 5 35251
spec 35244 1 35252
mp 2256 35253 5592
mp 2457 35243 35254
intro 35255
mp 35242 5592 35256
intro 35257
gen 35258
mp 2258 5592 35259
intro 35260
dne 35261
mp 35239 5592 35262
intro 35263
gen 35264
mp 2261 35238 35265
intro 35266
dne 35267
mp 2469 5592 35268
intro 35269
+ 19066 1
= 35271 17
imp 35272 89
imp 322 35273
imp 35274 89
imp 35275 89
all 35276
imp 35277 89
imp 338 35278
imp 35279 89
imp 329 35280
imp 35281 89
spec 2467 0 5592
mp 329 5592 19064
dne 28211
intro 35285
mp 35279 35284 35286
intro 35287
mp 35282 35283 35288
intro 35289
mp 2469 5592 35290
intro 35291
mp 207 35270 35292
intro 35293
dne 35294
gen 35295
gen 35296
mp 2471 35218 35297
intro 35298
imp 201 338
imp 1289 35300
spec 14497 208 14498
spec 35301 17 35302
spec 14513 1 14514
mp 112 35304 6715
mp 513 35303 35305
mp 1030 35306 21549
mp 529 30388 35307
mp 19104 35308 18539
intro 35309
dne 35310
intro 35311
mp 536 5592 35312
spec 2451 1 5592
mp 2256 35314 5592
intro 35315
intro 35316
mp 2454 35313 35317
intro 35318
intro 35319
gen 35320
gen 35321
gen 35322
gen 35323
mp 2462 35299 35324
intro 35325
+ 127 69
+ 0 70
= 35327 35328
imp 35329 89
all 35330
imp 35331 89
imp 35332 89
all 35333
imp 35334 89
spec 2349 1 5592
spec 2348 5 35336
+ 142 69
= 35338 35328
imp 35339 89
all 35340
imp 35341 89
imp 35342 89
all 35343
imp 35344 89
+ 142 70
= 35327 35346
imp 35347 89
all 35348
imp 35349 89
imp 35350 89
all 35351
imp 35352 89
+ 142 163
+ 282 912
= 35354 35355
imp 35356 89
all 35357
imp 35358 89
imp 35359 89
all 35360
imp 35361 89
+ 282 163
+ 17 912
= 35363 35364
imp 35365 89
all 35366
imp 35367 89
imp 35368 89
all 35369
imp 35370 89
= 35354 35364
imp 35372 89
all 35373
imp 35374 89
imp 35375 89
all 35376
imp 35377 89
imp 35371 35378
imp 35362 35379
+ 282 2383
= 35381 2394
imp 35382 89
all 35383
imp 35384 89
imp 35385 89
all 35386
imp 35387 89
= 35381 2385
imp 35389 89
all 35390
imp 35391 89
imp 35392 89
all 35393
imp 35394 89
imp 2392 35395
imp 35388 35396
all 35397
spec 2381 1 5592
spec 2380 5 35399
spec 35398 17 35400
spec 35380 0 35401
+ 127 70
= 35338 35403
imp 35404 89
all 35405
imp 35406 89
imp 35407 89
all 35408
imp 35409 89
= 2339 35355
imp 35411 89
all 35412
imp 35413 89
imp 35414 89
all 35415
imp 35416 89
imp 35371 35417
spec 2404 1 5592
spec 2403 17 35419
spec 35418 5 35420
= 70 282
imp 35422 89
all 35423
imp 35424 89
+ 282 17854
+ 17 2167
= 35426 35427
imp 35428 89
all 35429
imp 35430 89
imp 35431 89
all 35432
imp 35433 89
imp 35434 35371
imp 35425 35435
= 912 425
imp 35437 89
all 35438
imp 35439 89
+ 127 4578
+ 17 2747
= 35441 35442
imp 35443 89
all 35444
imp 35445 89
imp 35446 89
all 35447
imp 35448 89
imp 35449 2392
imp 35440 35450
all 35451
spec 2414 1 5592
spec 2413 127 35453
spec 35452 17 35454
spec 35436 5 35455
mp 2424 5592 5592
intro 35457
intro 35458
mp 2426 5592 35459
intro 35460
dne 35461
mp 1085 5592 5592
intro 35463
intro 35464
mp 2423 35462 35465
intro 35466
dne 35467
mp 1085 35456 35468
mp 2360 35469 5592
mp 35410 35421 35470
mp 35353 35402 35471
spec 2417 1 5592
spec 2416 17 35473
mp 1023 5592 5592
intro 35475
intro 35476
mp 2426 5592 35477
intro 35478
dne 35479
mp 1023 35474 35480
mp 35345 35472 35481
mp 35335 35337 35482
mp 938 5592 35483
mp 1085 5592 35468
imp 2584 1023
imp 979 35486
all 35487
imp 35488 89
imp 35425 35489
imp 35490 89
imp 35491 89
imp 33934 35492
mp 35491 5592 5592
intro 35494
intro 35495
mp 35493 5592 35496
intro 35497
dne 35498
mp 35488 5592 5592
intro 35500
intro 35501
mp 35490 35499 35502
intro 35503
dne 35504
spec 35487 1 35505
+ 282 69
= 35507 35328
imp 35508 89
all 35509
imp 35510 89
imp 35511 89
all 35512
imp 35513 89
spec 2348 127 35336
= 35507 35346
imp 35516 89
all 35517
imp 35518 89
imp 35519 89
all 35520
imp 35521 89
+ 425 163
= 35523 35355
imp 35524 89
all 35525
imp 35526 89
imp 35527 89
all 35528
imp 35529 89
= 35523 35364
imp 35531 89
all 35532
imp 35533 89
imp 35534 89
all 35535
imp 35536 89
imp 35371 35537
imp 35530 35538
+ 339 2383
= 35540 2394
imp 35541 89
all 35542
imp 35543 89
imp 35544 89
all 35545
imp 35546 89
= 35540 2385
imp 35548 89
all 35549
imp 35550 89
imp 35551 89
all 35552
imp 35553 89
imp 2392 35554
imp 35547 35555
all 35556
spec 2380 127 35399
spec 35557 17 35558
spec 35539 0 35559
+ 282 70
= 35338 35561
imp 35562 89
all 35563
imp 35564 89
imp 35565 89
all 35566
imp 35567 89
spec 35418 127 35420
= 70 425
imp 35570 89
all 35571
imp 35572 89
= 34645 35442
imp 35574 89
all 35575
imp 35576 89
imp 35577 89
all 35578
imp 35579 89
imp 35580 35371
imp 35573 35581
= 912 339
imp 35583 89
all 35584
imp 35585 89
+ 127 18263
+ 17 5860
= 35587 35588
imp 35589 89
all 35590
imp 35591 89
imp 35592 89
all 35593
imp 35594 89
imp 35595 2392
imp 35586 35596
all 35597
spec 2413 142 35453
spec 35598 17 35599
spec 35582 127 35600
mp 979 35601 5592
+ 142 2167
= 35426 35603
imp 35604 89
all 35605
imp 35606 89
imp 35607 89
all 35608
imp 35609 89
+ 425 4578
= 35611 35442
imp 35612 89
all 35613
imp 35614 89
imp 35615 89
all 35616
imp 35617 89
+ 17 4578
+ 425 2747
= 35619 35620
imp 35621 89
all 35622
imp 35623 89
imp 35624 89
all 35625
imp 35626 89
imp 35618 35627
+ 17 18263
= 35629 34666
imp 35630 89
all 35631
imp 35632 89
imp 35633 89
all 35634
imp 35635 89
imp 35595 35636
all 35637
spec 2404 142 5592
spec 35638 127 35639
spec 35628 17 35640
mp 35610 35641 5592
mp 34642 35602 35642
mp 35568 35569 35643
mp 35522 35560 35644
mp 1023 35474 5592
mp 35345 35645 35646
mp 35514 35515 35647
mp 1085 35506 35648
mp 979 35649 5592
intro 35650
intro 35651
gen 35652
mp 2429 35485 35653
intro 35654
mp 2432 35484 35655
intro 35656
intro 35657
intro 35658
gen 35659
gen 35660
gen 35661
gen 35662
mp 2441 35326 35663
intro 35664
+ 0 1941
= 2384 35666
imp 35667 89
all 35668
imp 35669 89
imp 35670 89
all 35671
imp 35672 89
+ 17 34770
= 35674 2340
imp 35675 89
all 35676
imp 35677 89
spec 35671 0 5592
+ 5 18994
= 35680 35328
spec 35676 1 5592
= 35674 1
= 163 1
+ 0 163
= 1 35685
= 35685 1
+ 0 2063
spec 3 2063 5592
= 35685 2
refl 35328
law 35691
subst 35690 70 2063 33920 35692
subst 35687 35688 2063 35689 35693
subst 35686 35328 2063 35694 35692
subst 35684 2063 35328 35695 33920
subst 33919 70 5 5592 33922
subst 2491 70 35328 35696 35697
= 35674 25
refl 35680
law 35700
subst 35699 18994 0 22847 35701
subst 35683 20214 5 21002 35702
subst 35683 5 35328 35698 35703
mp 35681 35682 35704
intro 35705
mp 35678 35679 35706
intro 35707
mp 35673 5592 35708
intro 35709
gen 35710
mp 1369 5592 35711
intro 35712
dne 35713
intro 35714
gen 35715
gen 35716
mp 2418 35665 35717
intro 35718
+ 127 2167
= 34634 35720
imp 35721 89
all 35722
imp 35723 89
imp 35724 89
all 35725
imp 35726 89
+ 142 2747
= 34645 35728
imp 35729 89
all 35730
imp 35731 89
imp 35732 89
all 35733
imp 35734 89
+ 425 18263
+ 282 5860
= 35736 35737
imp 35738 89
all 35739
imp 35740 89
imp 35741 89
all 35742
imp 35743 89
* 339 964
+ 282 35745
= 35746 35728
imp 35747 89
all 35748
imp 35749 89
spec 35742 69 5592
* 425 69
+ 142 35752
* 425 70
+ 127 35754
= 35753 35755
spec 35748 70 5592
= 35746 1
* 20780 5
+ 142 35759
* 4550 17
+ 282 35761
= 35762 1
+ 282 20780
= 35764 1
= 34634 1
+ 127 34135
* 4550 5
+ 142 35768
= 35769 1
* 1 20698
+ 35771 127
* 339 163
+ 142 35773
= 1 35774
= 35774 1
+ 127 35771
spec 20419 35771 20420
= 35774 143
= 35773 1
* 425 2063
* 339 385
= 35782 1
* 1 20780
* 5 4550
= 35785 59
refl 35784
law 35787
subst 35786 20780 20698 20790 35788
* 26116 17
* 340 1
* 5 2747
= 35791 35792
spec 85 425 26765
spec 35793 17 35794
* 2167 17
* 4578 127
= 35797 828
spec 20788 1 20789
refl 35796
law 35800
subst 35798 2167 26116 35799 35801
= 1 35797
* 4578 1
* 339 59
= 35804 35805
* 18263 1
* 430 59
= 35807 35808
all 35809
spec 86 425 5592
spec 35810 1 35811
spec 35806 17 35812
subst 35803 35796 35781 35813 35801
subst 35783 35796 35790 35802 35814
subst 35783 35790 35784 35795 35815
subst 35783 35784 35771 35789 35816
= 35773 2747
refl 35754
law 35819
subst 35818 70 2063 33920 35820
subst 35780 35781 35771 35817 35821
refl 35755
law 35823
subst 35779 35754 35771 35822 35824
subst 35776 35777 35772 35778 35825
subst 35775 35755 35772 35826 35824
= 35769 143
= 35768 1
* 20698 1
* 20714 5
= 35831 1
* 17 26116
* 127 340
= 35834 1
* 2063 425
spec 34282 425 34283
* 70 425
* 163 339
= 35839 20787
refl 35838
law 35841
subst 35840 70 2063 33920 35842
= 1 35839
spec 26780 425 34292
subst 35844 35838 35833 35845 35842
subst 35835 35838 35836 35843 35846
subst 35835 35836 35771 35837 35847
* 17 2167
* 127 4578
= 35850 912
refl 35849
law 35852
subst 35851 2167 26116 35799 35853
* 20714 1
* 127 2747
= 35855 35856
spec 30345 425 30346
spec 35857 1 35858
subst 35832 35849 35833 35854 35859
subst 35832 35833 35771 35848 35860
= 35768 64
refl 34135
law 35863
subst 35862 20780 20698 20790 35864
subst 35829 35830 35771 35861 35865
refl 35767
law 35867
subst 35828 34135 35771 35866 35868
subst 35770 35777 35772 35778 35869
subst 35770 35772 35755 35827 35870
+ 142 64
= 34634 35872
= 1 4550
refl 20780
law 35875
subst 35874 20780 282 5592 35876
refl 2353
law 35878
subst 35873 282 20780 35877 35879
subst 35766 35767 35755 35871 35880
subst 35765 2353 35755 35881 5592
+ 282 2063
= 35762 35883
refl 35760
law 35885
subst 35884 20780 282 5592 35886
subst 35763 2352 35755 35882 35887
* 5 20698
+ 35889 142
= 1 35762
+ 142 35889
spec 15634 35889 15635
= 35762 1530
= 35761 1
* 20698 5
* 20714 17
= 35897 1
* 17 721
* 127 19841
= 35900 1
* 1336 425
spec 30319 425 30320
* 69 425
* 964 339
= 35905 20787
refl 35904
law 35907
subst 35906 69 1336 21392 35908
= 1 35905
spec 30341 425 30347
subst 35910 35904 35899 35911 35908
subst 35901 35904 35902 35909 35912
subst 35901 35902 35889 35903 35913
* 17 17854
* 127 4564
= 35916 912
refl 35915
law 35918
subst 35917 17854 721 20796 35919
spec 35857 5 35858
subst 35898 35915 35899 35920 35921
subst 35898 35899 35889 35914 35922
= 35761 2063
refl 35759
law 35925
subst 35924 20780 20698 20790 35926
subst 35895 35896 35889 35923 35927
subst 35894 35759 35889 35928 35886
subst 35763 35892 35890 35893 35929
subst 35891 35760 35890 35930 35886
= 35746 1530
= 35745 1
* 425 1336
* 339 2604
= 35935 1
* 5 20780
* 17 4550
= 35938 70
refl 35937
law 35940
subst 35939 20780 20698 20790 35941
* 721 17
* 19841 1
* 17 2747
= 35944 35945
spec 26781 425 26782
spec 35946 17 35947
* 17854 17
* 4564 127
= 35950 828
refl 35949
law 35952
subst 35951 17854 721 20796 35953
= 1 35950
* 4564 1
* 339 70
= 35956 35957
spec 35810 5 35811
spec 35958 17 35959
subst 35955 35949 35934 35960 35953
subst 35936 35949 35943 35954 35961
subst 35936 35943 35937 35948 35962
subst 35936 35937 35889 35942 35963
= 35745 2747
refl 35752
law 35966
subst 35965 69 1336 21392 35967
subst 35933 35934 35889 35964 35968
refl 35753
law 35970
subst 35932 35752 35889 35969 35971
subst 35758 35892 35890 35893 35972
subst 35758 35890 35760 35931 35973
subst 35758 35760 35755 35888 35974
mp 35756 35757 35975
intro 35976
mp 35750 35751 35977
intro 35978
mp 35744 5592 35979
intro 35980
gen 35981
mp 2356 5592 35982
intro 35983
dne 35984
mp 35735 5592 35985
intro 35986
gen 35987
mp 2359 5592 35988
intro 35989
dne 35990
mp 35727 5592 35991
intro 35992
gen 35993
mp 2408 5592 35994
intro 35995
dne 35996
intro 35997
intro 35998
gen 35999
gen 36000
gen 36001
gen 36002
mp 2415 35719 36003
intro 36004
spec 34640 1 5592
= 2385 2384
spec 34628 5 5592
+ 142 21222
= 1 36009
refl 2384
law 36011
subst 36010 2384 2385 5592 36012
mp 36007 36008 36013
intro 36014
mp 34630 36006 36015
intro 36016
mp 34642 5592 36017
intro 36018
gen 36019
mp 2388 5592 36020
intro 36021
dne 36022
mp 34633 5592 36023
intro 36024
gen 36025
mp 2391 5592 36026
intro 36027
dne 36028
intro 36029
gen 36030
gen 36031
gen 36032
mp 2405 36005 36033
intro 36034
= 35426 35720
imp 36036 89
all 36037
imp 36038 89
imp 36039 89
all 36040
imp 36041 89
= 35611 35728
imp 36043 89
all 36044
imp 36045 89
imp 36046 89
all 36047
imp 36048 89
+ 339 18263
= 36050 35737
imp 36051 89
all 36052
imp 36053 89
imp 36054 89
all 36055
imp 36056 89
+ 430 21112
+ 425 5973
= 36058 36059
imp 36060 89
all 36061
imp 36062 89
imp 36063 89
all 36064
imp 36065 89
* 430 148
+ 339 36067
= 36068 35737
imp 36069 89
all 36070
imp 36071 89
spec 36064 150 5592
* 339 150
+ 425 36074
+ 142 20801
= 36075 36076
spec 36070 25 5592
= 36068 1
+ 425 4550
+ 36080 4578
* 430 142
+ 339 36082
+ 36083 18250
= 36084 1
+ 282 4564
+ 36086 4578
+ 425 17868
+ 36088 18250
= 36089 1
+ 34645 4564
+ 425 18250
+ 36092 17868
= 36093 1
+ 35728 4564
+ 282 18263
+ 36096 17868
= 36097 1
+ 19841 142
+ 20787 36099
* 430 150
+ 282 36101
= 1 36102
= 36102 1
+ 20787 19841
+ 142 36105
+ 431 19879
+ 282 36107
= 36108 1
+ 142 19841
+ 20787 36110
+ 282 19879
+ 431 36112
+ 431 1
= 36113 36114
spec 15634 19841 15635
refl 36111
law 36117
subst 36115 36110 36099 36116 36118
+ 282 36114
+ 431 1530
= 36120 36121
spec 15646 20787 15647
spec 36122 19841 36123
subst 36109 36111 36100 36119 36124
= 36102 1530
= 36101 1
* 339 42
* 430 7280
= 36129 1
+ 2747 4564
+ 18263 17868
= 36132 1
+ 20787 4564
+ 431 17868
= 36135 36114
= 5860 26233
spec 66 339 5592
spec 36137 17 36138
refl 36134
law 36140
subst 36136 4564 19841 36139 36141
+ 1 17868
= 36132 36143
spec 36137 1 36138
refl 36131
law 36146
subst 36144 2747 20787 36145 36147
subst 36133 36134 36105 36142 36148
* 541 8
+ 21112 5973
= 36150 36151
all 36152
spec 74 339 5592
spec 36153 1 36154
spec 20806 17 36155
subst 36130 36131 36105 36149 36156
= 36101 5860
refl 20801
law 36159
subst 36158 25 42 15847 36160
subst 36127 36128 36105 36157 36161
refl 36076
law 36163
subst 36126 20801 36105 36162 36164
subst 36104 36106 36100 36125 36165
subst 36103 36076 36100 36166 36164
+ 20787 142
+ 36168 19841
+ 431 282
+ 36170 19879
= 36171 1
+ 36170 1
= 36173 36121
* 17 541
+ 36175 5
+ 36176 1
+ 36175 8
= 36177 36178
all 36179
spec 23 20787 5592
spec 36180 142 36181
spec 36174 19841 36182
subst 36172 36111 36100 36119 36183
+ 36168 4564
+ 36170 17868
= 36186 36173
refl 36185
law 36188
subst 36187 4564 19841 36139 36189
= 36097 36143
= 36096 1
+ 142 20787
spec 15634 20787 15635
= 36096 1530
refl 35728
law 36196
subst 36195 2747 20787 36145 36197
subst 36192 36193 36168 36194 36198
refl 36095
law 36200
subst 36191 35728 36168 36199 36201
subst 36098 36185 36169 36190 36202
subst 36098 36169 36100 36184 36203
subst 36098 36100 36076 36167 36204
= 36093 36143
refl 36091
law 36207
subst 36206 34645 35728 5592 36208
subst 36094 36095 36076 36205 36209
+ 19841 282
+ 340 36211
= 1 36093
+ 340 282
+ 36214 19841
* 17 430
+ 36216 425
+ 36217 19879
= 36218 1
+ 282 19841
+ 340 36220
+ 425 19879
+ 36216 36222
+ 36216 1
= 36223 36224
spec 23573 19841 23574
refl 36221
law 36227
subst 36225 36220 36211 36226 36228
+ 36217 1
+ 36216 2117
= 36230 36231
+ 20057 5
+ 36233 1
+ 20057 8
= 36234 36235
all 36236
spec 23 340 5592
spec 36237 282 36238
spec 36232 19841 36239
subst 36219 36221 36212 36229 36240
+ 36214 4564
+ 36217 17868
= 36243 36230
refl 36242
law 36245
subst 36244 4564 19841 36139 36246
= 36092 1
+ 282 340
spec 23573 340 23574
= 36092 2117
spec 36137 5 36138
refl 34645
law 36253
subst 36251 4578 340 36252 36254
subst 36248 36249 36214 36250 36255
subst 36206 34645 36214 36256 36208
subst 36094 36242 36215 36247 36257
subst 36094 36215 36212 36241 36258
subst 36213 36091 36212 36259 36208
+ 36211 340
+ 19879 425
+ 36262 36216
= 36263 1
+ 19841 36214
+ 19879 36224
+ 19879 1
+ 36216 36267
= 36266 36268
+ 19917 8
+ 19917 1
+ 5 36271
= 36270 36272
all 36273
spec 34 19841 5592
spec 36274 340 36275
spec 36269 282 36276
+ 19841 36249
+ 425 36216
+ 19879 36279
= 36280 36267
refl 36278
law 36282
subst 36281 36249 36214 36250 36283
+ 36262 1
+ 19879 2117
= 36285 36286
+ 19917 5
+ 36288 1
= 36289 36270
all 36290
spec 23 19841 5592
spec 36291 282 36292
spec 36287 340 36293
subst 36264 36278 36265 36284 36294
subst 36264 36265 36212 36277 36295
+ 36211 4578
+ 36262 18250
= 36298 36285
refl 36297
law 36300
subst 36299 4578 340 36252 36301
+ 1 18250
= 36089 36303
= 36088 1
= 36088 2117
refl 36086
law 36307
subst 36306 4564 19841 36139 36308
subst 36305 36220 36211 36226 36309
refl 36087
law 36311
subst 36304 36086 36211 36310 36312
subst 36090 36297 36261 36302 36313
subst 36090 36261 36212 36296 36314
subst 36090 36212 36091 36260 36315
subst 36090 36091 36076 36210 36316
= 36084 36303
refl 36081
law 36319
subst 36318 36080 36086 5592 36320
subst 36085 36087 36076 36317 36321
+ 20714 425
+ 340 36323
= 1 36084
+ 36323 340
+ 20938 339
+ 36327 36216
= 36328 1
+ 340 425
+ 20714 36330
+ 20938 36224
+ 36216 20940
= 36332 36333
* 282 541
+ 36335 8
+ 36335 1
+ 5 36337
= 36336 36338
all 36339
spec 34 20714 5592
spec 36340 340 36341
spec 36334 425 36342
+ 425 340
+ 20714 36344
+ 339 36216
+ 20938 36346
= 36347 20940
spec 14321 340 14322
refl 36345
law 36350
subst 36348 36344 36330 36349 36351
+ 36327 1
+ 20938 2702
= 36353 36354
+ 36335 5
+ 36356 1
= 36357 36336
all 36358
spec 23 20714 5592
spec 36359 425 36360
spec 36355 340 36361
subst 36329 36345 36331 36352 36362
subst 36329 36331 36324 36343 36363
+ 36323 4578
+ 36327 18250
= 36366 36353
refl 36365
law 36368
subst 36367 4578 340 36252 36369
= 36083 1
+ 425 20714
spec 14321 20714 14322
= 36083 2702
spec 36137 127 36138
refl 36080
law 36376
subst 36374 4550 20714 36375 36377
subst 36371 36372 36323 36373 36378
subst 36318 36080 36323 36379 36320
subst 36085 36365 36326 36370 36380
subst 36085 36326 36324 36364 36381
subst 36325 36081 36324 36382 36320
+ 340 20714
+ 425 36384
+ 36216 20938
+ 339 36386
= 36387 1
+ 340 36372
+ 339 20938
+ 36216 36390
= 36391 36224
refl 36389
law 36393
subst 36392 36372 36323 36373 36394
+ 339 36224
+ 36216 2702
= 36396 36397
spec 20731 340 20732
spec 36398 20714 36399
subst 36388 36389 36324 36395 36400
= 36068 2702
= 36067 1
* 339 7280
* 430 14942
= 36405 1
+ 4578 4550
+ 18250 36082
= 36408 1
+ 340 4550
+ 36216 36082
= 36411 36224
refl 36410
law 36413
subst 36412 4550 20714 36375 36414
+ 1 36082
= 36408 36416
refl 36407
law 36418
subst 36417 4578 340 36252 36419
subst 36409 36410 36384 36415 36420
* 430 25
+ 18250 5860
= 36422 36423
spec 36153 5 36154
spec 36424 127 36425
subst 36406 36407 36384 36421 36426
= 36067 5860
spec 20419 5 20420
refl 36074
law 36430
subst 36428 150 7280 36429 36431
subst 36403 36404 36384 36427 36432
refl 36075
law 36434
subst 36402 36074 36384 36433 36435
subst 36079 36385 36324 36401 36436
subst 36079 36324 36081 36383 36437
subst 36079 36081 36076 36322 36438
mp 36077 36078 36439
intro 36440
mp 36072 36073 36441
intro 36442
mp 36066 5592 36443
intro 36444
gen 36445
mp 35731 5592 36446
intro 36447
dne 36448
mp 36057 5592 36449
intro 36450
gen 36451
mp 35734 5592 36452
intro 36453
dne 36454
mp 36049 5592 36455
intro 36456
gen 36457
mp 2356 5592 36458
intro 36459
dne 36460
mp 36042 5592 36461
intro 36462
gen 36463
mp 2359 5592 36464
intro 36465
dne 36466
intro 36467
intro 36468
gen 36469
gen 36470
gen 36471
gen 36472
mp 2382 36035 36473
intro 36474
+ 127 161
= 1941 36476
imp 36477 89
all 36478
imp 36479 89
= 1941 161
imp 36481 89
all 36482
imp 36483 89
= 2002 15671
imp 36485 89
all 36486
imp 36487 89
= 2002 142
imp 36489 89
all 36490
imp 36491 89
imp 36488 36492
imp 2006 36493
= 2167 18
imp 36495 89
all 36496
imp 36497 89
imp 36498 29471
imp 2210 36499
all 36500
spec 2337 127 5592
spec 36501 17 36502
spec 36494 163 36503
= 163 163
spec 36482 5 5592
refl 163
law 36507
mp 36505 36506 36508
intro 36509
mp 36484 36504 36510
= 912 2339
spec 36478 1 5592
= 2383 1
= 1 36476
refl 2339
law 36516
subst 36515 2339 2340 5592 36517
+ 0 2383
= 1 36519
= 36519 1
+ 0 828
spec 3 828 5592
= 36519 2
refl 2340
law 36525
subst 36524 912 828 33360 36526
subst 36521 36522 828 36523 36527
subst 36520 2340 828 36528 36526
subst 36514 828 2340 36529 33360
subst 36514 2340 2339 36518 36530
mp 36512 36513 36531
intro 36532
mp 36480 36511 36533
mp 2409 5592 36534
intro 36535
gen 36536
mp 2343 5592 36537
intro 36538
dne 36539
mp 916 5592 36540
intro 36541
gen 36542
mp 2346 5592 36543
intro 36544
dne 36545
intro 36546
gen 36547
gen 36548
mp 2350 36475 36549
intro 36550
= 912 7290
imp 36552 89
all 36553
imp 36554 89
= 1941 17
imp 36556 89
all 36557
imp 36558 89
= 1941 18
imp 36560 89
all 36561
imp 36562 89
imp 36563 1945
imp 36559 36564
spec 28195 1 28196
spec 36565 5 36566
mp 1658 36567 5592
subst 1945 8 13 23595 5592
mp 36555 36568 36569
intro 36570
intro 36571
gen 36572
gen 36573
gen 36574
mp 2338 36551 36575
intro 36576
= 1941 2801
imp 36578 89
all 36579
= 2002 127
imp 36581 89
all 36582
imp 36583 89
+ 7243 1
= 36585 142
imp 36586 89
all 36587
imp 36588 89
spec 102 142 5592
subst 2210 0 17 18539 36590
intro 36591
= 128 0
imp 36593 89
all 36594
imp 36595 89
spec 1618 17 5592
+ 15515 1
+ 0 142
= 36598 36599
imp 36600 89
all 36601
imp 36602 89
+ 0 5
= 15672 36604
imp 36605 89
all 36606
imp 36607 89
= 143 0
imp 36609 89
all 36610
imp 36611 89
imp 36608 36612
= 15657 18
imp 36614 89
all 36615
imp 36616 89
imp 36617 19626
all 36618
spec 181 17 5592
spec 36619 0 36620
spec 36613 127 36621
= 36585 36599
imp 36623 89
all 36624
imp 36625 89
= 36598 7243
imp 36627 89
all 36628
imp 36629 89
= 15654 4538
imp 36631 89
all 36632
imp 36633 89
+ 4538 1
= 36635 5
imp 36636 89
all 36637
imp 36638 89
= 15654 5
imp 36640 89
all 36641
imp 36642 89
imp 36639 36643
imp 36634 36644
+ 0 127
+ 12915 1
= 36647 17
imp 36648 89
all 36649
imp 36650 89
= 36647 5
imp 36652 89
all 36653
imp 36654 89
imp 123 36655
imp 36651 36656
all 36657
spec 140 7292 5592
spec 36658 2801 36659
spec 36645 36646 36660
= 7292 2801
= 15515 1
imp 36663 36643
spec 125 7292 5592
spec 36664 2801 36665
spec 20419 17 20420
refl 2801
law 36668
subst 32287 2801 7292 36667 36669
mp 36662 36666 36670
mp 36630 36661 36671
= 143 36599
imp 36673 89
all 36674
imp 36675 89
= 36635 282
imp 36677 89
all 36678
imp 36679 89
imp 6866 36639
imp 36680 36681
+ 3209 1
= 36683 17
imp 36684 89
all 36685
imp 36686 89
= 36683 5
imp 36688 89
all 36689
imp 36690 89
imp 123 36691
imp 36687 36692
all 36693
spec 140 2801 5592
spec 36694 127 36695
spec 36682 36646 36696
mp 36589 36697 5592
= 127 36646
spec 19603 36646 19604
= 1 36599
spec 3 127 5592
refl 36646
law 36703
subst 36701 36646 127 36702 36704
mp 36699 36700 36705
mp 36676 36698 36706
mp 36626 36672 36707
mp 36603 36622 36708
mp 36596 36597 36709
mp 535 36592 36710
intro 36711
= 34907 142
imp 36713 89
all 36714
imp 36715 89
= 36585 2351
imp 36717 89
all 36718
imp 36719 89
= 36635 20780
imp 36721 89
all 36722
imp 36723 89
= 21231 5
imp 36725 89
all 36726
imp 36727 89
imp 36728 36639
imp 36724 36729
spec 36694 1941 36695
spec 36730 127 36731
= 2801 1941
= 7243 1
imp 36734 36639
spec 125 2801 5592
spec 36735 1941 36736
= 1 2351
refl 1941
law 36739
subst 36738 1941 2801 5592 36740
mp 36733 36737 36741
mp 36720 36732 36742
= 21223 142
imp 36744 89
all 36745
imp 36746 89
= 34907 21222
imp 36748 89
all 36749
imp 36750 89
= 21231 33225
imp 36752 89
all 36753
imp 36754 89
+ 33225 1
= 36756 5
imp 36757 89
all 36758
imp 36759 89
imp 36760 36728
imp 36755 36761
= 4551 17
imp 36763 89
all 36764
imp 36765 89
= 4551 5
imp 36767 89
all 36768
imp 36769 89
imp 123 36770
imp 36766 36771
all 36772
spec 140 1941 5592
spec 36773 2383 36774
spec 36762 127 36775
= 2117 425
imp 36777 89
all 36778
imp 36779 89
= 21231 17854
imp 36781 89
all 36782
imp 36783 89
imp 123 36784
imp 36780 36785
= 4565 4578
imp 36787 89
all 36788
imp 36789 89
imp 123 36790
imp 14385 36791
all 36792
= 4762 127
imp 36794 89
all 36795
imp 36796 89
= 18251 163
imp 36798 89
all 36799
imp 36800 89
imp 123 36801
imp 36797 36802
all 36803
all 36804
spec 172 142 5592
spec 36805 142 36806
spec 36793 1 36807
spec 36786 5 36808
spec 107 142 5592
mp 18375 36809 36810
mp 219 36811 20179
mp 36751 36776 36812
= 2383 127
= 21222 1
imp 36815 36760
spec 125 2383 5592
spec 36816 127 36817
mp 36814 36818 5592
mp 36747 36813 36819
mp 36716 36743 36820
mp 36589 36712 36821
mp 36584 5592 36822
intro 36823
= 2167 142
imp 36825 89
all 36826
imp 36827 89
spec 36826 1 5592
= 34626 7243
+ 1 17854
= 36831 15177
= 17854 142
imp 36832 36833
= 20985 13
= 4564 5
imp 36835 36836
all 36837
spec 46 2002 5592
spec 36838 127 36839
spec 36834 142 36840
= 35426 1
+ 21222 2002
+ 33225 17854
= 36844 1
* 282 25
* 425 150
= 36847 1
= 36847 2167
refl 36846
law 36850
subst 36849 25 5 5592 36851
subst 36848 2351 7243 5592 36852
= 1 36847
* 425 128
+ 33225 2167
= 36855 36856
* 339 8
+ 4578 2747
= 36858 36859
all 36860
spec 74 282 5592
spec 36861 17 36862
spec 36857 1 36863
subst 36854 36846 36843 36864 36851
subst 36845 36846 7243 36853 36865
= 35426 36831
= 1 33225
refl 21222
law 36869
subst 36868 21222 142 5592 36870
refl 34626
law 36872
subst 36867 142 21222 36871 36873
subst 36842 36843 7243 36866 36874
mp 36830 36841 36875
mp 36581 36829 36876
intro 36877
mp 36828 5592 36878
intro 36879
gen 36880
mp 122 5592 36881
intro 36882
dne 36883
mp 36584 5592 36884
intro 36885
mp 215 36824 36886
intro 36887
dne 36888
mp 36584 5592 36889
intro 36890
gen 36891
mp 36580 5592 36892
intro 36893
dne 36894
mp 36559 5592 36895
intro 36896
gen 36897
mp 915 5592 36898
intro 36899
dne 36900
intro 36901
intro 36902
gen 36903
gen 36904
gen 36905
mp 2333 36577 36906
intro 36907
mp 2308 5592 5592
intro 36909
intro 36910
mp 2310 5592 36911
intro 36912
dne 36913
mp 938 5592 5592
intro 36915
intro 36916
mp 2307 36914 36917
intro 36918
dne 36919
mp 938 5592 36920
mp 2310 5592 35477
intro 36922
dne 36923
mp 1023 5592 36924
imp 1085 1023
imp 979 36926
all 36927
imp 36928 89
imp 28234 36929
imp 36930 89
imp 36931 89
imp 33934 36932
mp 36931 5592 5592
intro 36934
intro 36935
mp 36933 5592 36936
intro 36937
dne 36938
mp 36928 5592 5592
intro 36940
intro 36941
mp 36930 36939 36942
intro 36943
dne 36944
spec 36927 1 36945
mp 1085 36946 5592
mp 1023 36947 5592
intro 36948
intro 36949
gen 36950
mp 2314 36925 36951
intro 36952
mp 2317 36921 36953
intro 36954
intro 36955
gen 36956
gen 36957
gen 36958
mp 2324 36908 36959
intro 36960
imp 21665 89
imp 21707 89
all 36963
imp 36964 89
spec 36963 1 5592
imp 2450 21707
imp 2490 21733
all 36968
imp 20671 21759
all 36970
all 36971
spec 2283 127 5592
spec 36972 17 36973
spec 36969 5 36974
spec 36967 1 36975
mp 2256 36976 5592
mp 2279 36966 36977
intro 36978
mp 36965 5592 36979
intro 36980
gen 36981
mp 2258 5592 36982
intro 36983
dne 36984
mp 36962 5592 36985
intro 36986
gen 36987
mp 2261 35238 36988
intro 36989
dne 36990
mp 2300 5592 36991
intro 36992
= 5 5
imp 206 36994
+ 59 17
= 36996 17
imp 36997 89
all 36998
imp 36999 89
imp 37000 89
imp 201 37001
imp 37002 89
imp 338 37003
imp 37004 89
imp 36995 37005
imp 37006 89
spec 2298 5 5592
intro 6713
mp 36995 5592 37009
mp 37004 37010 35286
intro 37011
mp 37007 37008 37012
intro 37013
mp 2300 5592 37014
intro 37015
mp 207 36993 37016
intro 37017
dne 37018
gen 37019
gen 37020
mp 2302 36961 37021
intro 37022
mp 2267 5592 35312
mp 1030 5592 21549
spec 2270 5 5592
mp 2253 37026 21541
intro 37027
mp 2272 37025 37028
intro 37029
intro 37030
mp 2276 37024 37031
intro 37032
intro 37033
gen 37034
gen 37035
gen 37036
gen 37037
mp 2284 37023 37038
intro 37039
spec 953 1 5592
mp 338 37041 5592
imp 4697 89
all 37043
imp 37044 89
imp 34744 89
all 37046
imp 37047 89
subst 1639 5 208 5592 6713
+ 3047 5
= 37050 142
imp 37051 89
all 37052
imp 37053 89
imp 37054 89
imp 12403 37055
imp 37056 89
imp 37057 89
all 37058
spec 765 1 5592
spec 764 17 37060
+ 10205 1
= 37062 282
imp 37063 89
imp 34432 37064
imp 37065 89
imp 37066 89
all 37067
imp 37068 89
imp 37069 89
all 37070
imp 37071 89
= 7 561
imp 37073 89
all 37074
imp 37075 89
+ 451 1
= 37077 425
imp 37078 89
imp 37076 37079
imp 37080 89
imp 37081 89
all 37082
imp 37083 89
imp 37084 89
all 37085
imp 37086 89
spec 37085 1 5592
imp 645 37052
imp 37089 89
spec 37067 5 5592
mp 645 5592 5592
mp 37051 37092 5592
intro 37093
mp 37090 37091 37094
intro 37095
mp 37069 37088 37096
intro 37097
mp 37087 5592 37098
intro 37099
gen 37100
mp 37053 5592 37101
intro 37102
dne 37103
intro 37104
mp 37054 5592 5592
intro 37106
intro 37107
mp 37056 5592 37108
intro 37109
dne 37110
mp 37054 37105 37111
intro 37112
mp 12403 5592 5592
intro 37114
intro 37115
mp 37056 5592 37116
intro 37117
dne 37118
mp 12403 37113 37119
intro 37120
mp 37057 37121 5592
mp 37072 5592 37122
intro 37123
gen 37124
mp 37059 37061 37125
intro 37126
dne 37127
subst 37048 208 5 37049 37128
mp 37045 5592 37129
intro 37130
gen 37131
mp 211 37042 37132
intro 37133
dne 37134
intro 37135
gen 37136
gen 37137
mp 2265 37040 37138
intro 37139
mp 102 5592 34239
spec 92 1 5592
mp 92 5592 37142
gen 28478
mp 2244 37143 37144
intro 37145
mp 2247 37141 37146
intro 37147
gen 37148
mp 2251 37140 37149
intro 37150
imp 2779 2741
imp 37152 89
imp 37153 89
all 37154
imp 37155 89
imp 37156 2755
imp 37157 89
imp 37158 89
imp 2905 37159
imp 37160 89
imp 37161 89
imp 2764 37162
imp 37163 89
imp 4294 2907
imp 37165 89
imp 37166 89
all 37167
imp 37168 89
imp 37169 2915
imp 37170 89
imp 37171 89
imp 5953 37172
imp 37173 89
imp 37174 89
imp 4280 37175
imp 37176 89
= 17 142
imp 37177 37178
imp 37164 37179
imp 25680 28371
imp 32464 37181
all 37182
all 37183
spec 29576 5 29600
spec 37184 1 37185
spec 28401 127 37186
spec 37180 17 37187
mp 2222 37188 5592
mp 2183 37189 5592
mp 34780 5592 37190
intro 37191
gen 37192
mp 2233 5592 37193
intro 37194
dne 37195
intro 37196
gen 37197
intro 37198
gen 37199
gen 37200
gen 37201
gen 37202
mp 2241 37151 37203
intro 37204
imp 2121 89
imp 1585 7279
imp 6866 37207
spec 229 127 5592
spec 37208 5 37209
imp 2154 2584
all 37211
imp 37212 2048
imp 2048 37212
imp 37214 89
imp 37213 37215
imp 2199 2200
all 37217
imp 2779 2906
all 37219
imp 4294 2974
all 37221
imp 37222 35025
imp 35025 37222
imp 37224 89
imp 37223 37225
imp 37226 89
imp 2789 37227
imp 37220 37228
imp 2701 37229
imp 2688 37230
imp 4837 6102
all 37232
imp 26825 2692
all 37234
imp 37235 4867
imp 4867 37235
imp 37237 89
imp 37236 37238
imp 37239 89
imp 5865 37240
imp 37233 37241
imp 6109 37242
imp 4771 37243
all 37244
imp 17118 1933
all 37246
imp 18141 1085
all 37248
= 2702 17
imp 37250 89
all 37251
imp 37252 89
imp 37249 37253
imp 37253 37249
imp 37255 89
imp 37254 37256
imp 37257 89
imp 5978 37258
imp 37247 37259
imp 1940 37260
imp 5131 37261
all 37262
all 37263
imp 17185 1933
all 37265
imp 5301 1085
all 37267
imp 37268 2048
imp 2048 37268
imp 37270 89
imp 37269 37271
imp 37272 89
imp 5207 37273
imp 37266 37274
imp 1940 37275
imp 5201 37276
all 37277
all 37278
all 37279
spec 2061 282 5592
spec 37280 127 37281
spec 37264 142 37282
spec 37245 5 37283
spec 37231 1 37284
imp 20326 89
imp 37286 4898
spec 516 282 5592
spec 37287 51 37288
mp 37206 37289 5592
mp 2165 37285 37290
mp 2166 37291 5592
imp 2923 37220
imp 25621 37233
all 37294
imp 17118 1934
imp 37296 89
imp 37297 89
all 37298
imp 37299 89
imp 1940 5978
imp 5131 37301
imp 37302 89
imp 37300 37303
imp 37304 89
imp 37305 89
imp 536 37306
imp 37307 89
imp 37308 89
imp 17104 37309
imp 37310 89
imp 37311 37247
all 37312
all 37313
spec 2098 282 5592
spec 37314 142 37315
spec 37295 5 37316
spec 37293 1 37317
mp 2222 37318 5592
mp 37218 37292 37319
imp 2923 2914
imp 25621 25612
all 37322
imp 37311 37302
all 37324
all 37325
spec 2103 282 5592
spec 37326 142 37327
spec 37323 5 37328
spec 37321 1 37329
mp 2222 37330 5592
mp 2165 37331 37290
mp 2166 37332 5592
mp 2211 37320 37333
mp 37213 5592 5592
intro 37335
intro 37336
mp 37216 37334 37337
intro 37338
dne 37339
imp 37177 37222
imp 4837 2692
all 37342
imp 25621 37343
all 37344
imp 17118 1085
all 37346
imp 37311 37347
all 37348
all 37349
spec 2110 282 5592
spec 37350 142 37351
spec 37345 127 37352
spec 37341 17 37353
mp 2183 37354 5592
mp 37212 37340 37355
mp 2048 37210 37356
imp 2199 2584
all 37358
imp 37359 16923
imp 16923 37359
imp 37361 89
imp 37360 37362
imp 2154 2155
all 37364
imp 4294 2906
all 37366
imp 2779 2974
all 37368
imp 37369 18553
imp 18553 37369
imp 37371 89
imp 37370 37372
imp 37373 89
imp 2789 37374
imp 37367 37375
imp 2701 37376
imp 2688 37377
imp 5854 2692
all 37379
imp 37380 2048
imp 2048 37380
imp 37382 89
imp 37381 37383
imp 37384 89
imp 5865 37385
imp 37233 37386
imp 6109 37387
imp 4771 37388
all 37389
imp 5967 1085
all 37391
imp 37392 19626
imp 19626 37392
imp 37394 89
imp 37393 37395
imp 37396 89
imp 5978 37397
imp 37247 37398
imp 1940 37399
imp 5131 37400
all 37401
all 37402
spec 37280 5 37281
spec 37403 142 37404
spec 37390 127 37405
spec 37378 17 37406
mp 2165 37407 37290
mp 2166 37408 5592
imp 37177 37367
spec 37295 127 37316
spec 37410 17 37411
mp 2183 37412 5592
mp 37365 37409 37413
imp 37177 2914
spec 37323 127 37328
spec 37415 17 37416
mp 2183 37417 5592
mp 2165 37418 37290
mp 2166 37419 5592
mp 2172 37414 37420
mp 37360 5592 5592
intro 37422
intro 37423
mp 37363 37421 37424
intro 37425
dne 37426
imp 2923 37369
spec 37345 5 37352
spec 37428 1 37429
mp 2222 37430 5592
mp 37359 37427 37431
mp 16923 37357 37432
mp 2223 5592 37433
intro 37434
imp 2199 1687
imp 37436 89
imp 37437 89
all 37438
imp 37439 89
imp 1693 2211
imp 2165 37441
imp 37442 89
imp 37440 37443
imp 37444 89
imp 37445 89
imp 1685 37446
imp 37447 89
imp 37448 89
imp 2184 37449
imp 37450 89
imp 6736 535
imp 6758 423
all 37453
spec 1707 282 5592
spec 37454 5 37455
spec 37452 1 37456
= 2063 5
imp 37458 89
imp 2779 37459
imp 37460 89
imp 37461 89
all 37462
imp 37463 89
imp 207 2752
imp 2688 37465
imp 37466 89
imp 37464 37467
imp 37468 89
imp 37469 89
imp 18813 37470
imp 37471 89
imp 37472 89
imp 2764 37473
imp 37474 89
subst 37475 142 0 5592 5592
mp 37451 37457 37476
subst 1639 5 0 37477 6713
imp 34233 89
imp 2154 37479
imp 37480 89
imp 37481 89
all 37482
imp 37483 89
imp 1693 2172
imp 2165 37485
imp 37486 89
imp 37484 37487
imp 37488 89
imp 37489 89
imp 18445 37490
imp 37491 89
imp 37492 89
imp 2122 37493
imp 37494 89
imp 327 2123
imp 4294 1687
imp 37497 89
imp 37498 89
all 37499
imp 37500 89
imp 37501 6728
imp 37502 89
imp 37503 89
imp 37496 37504
imp 37505 89
imp 37506 89
imp 4280 37507
imp 37508 89
imp 37509 2123
spec 37454 127 37455
spec 37510 17 37511
= 4026 5
imp 37513 89
imp 4294 37514
imp 37515 89
imp 37516 89
all 37517
imp 37518 89
imp 207 26507
imp 2688 37520
imp 37521 89
imp 37519 37522
imp 37523 89
imp 37524 89
imp 18491 37525
imp 37526 89
imp 37527 89
imp 4280 37528
imp 37529 89
subst 37530 142 0 5592 5592
mp 37495 37512 37531
subst 7279 0 5 37478 37532
mp 2223 5592 37533
intro 37534
mp 2166 37435 37535
intro 37536
dne 37537
mp 2223 5592 37538
intro 37539
imp 2923 2764
imp 25621 4823
all 37542
imp 37311 17104
all 37544
all 37545
spec 2115 282 5592
spec 37546 142 37547
spec 37543 5 37548
spec 37541 1 37549
mp 2222 37550 5592
mp 2121 37551 5592
subst 1639 5 0 37552 6713
imp 37177 4280
spec 37543 127 37548
spec 37554 17 37555
mp 2183 37556 5592
mp 2121 37557 5592
subst 7279 0 5 37553 37558
mp 2223 5592 37559
intro 37560
mp 37206 37540 37561
intro 37562
dne 37563
intro 37564
intro 37565
gen 37566
gen 37567
gen 37568
gen 37569
gen 37570
gen 37571
mp 2231 37205 37572
intro 37573
mp 533 5592 5592
intro 37575
mp 1948 5592 5592
intro 37577
intro 37578
mp 1950 5592 37579
intro 37580
dne 37581
mp 1948 37576 37582
intro 37583
mp 1939 5592 5592
intro 37585
intro 37586
mp 1950 5592 37587
intro 37588
dne 37589
mp 1939 37584 37590
intro 37591
mp 1951 5592 5592
intro 37593
intro 37594
mp 1953 5592 37595
intro 37596
dne 37597
mp 1951 37592 37598
intro 37599
mp 1953 5592 19318
intro 37601
dne 37602
mp 536 37600 37603
intro 37604
mp 1954 5592 5592
intro 37606
intro 37607
mp 1956 5592 37608
intro 37609
dne 37610
mp 1954 37605 37611
intro 37612
mp 534 5592 5592
intro 37614
intro 37615
mp 1956 5592 37616
intro 37617
dne 37618
mp 534 37613 37619
intro 37620
mp 1957 37621 5592
intro 37622
intro 37623
gen 37624
gen 37625
gen 37626
gen 37627
mp 2116 37574 37628
intro 37629
spec 1083 5 5592
imp 1581 2064
imp 2183 37632
imp 4294 2741
imp 37634 89
imp 37635 89
all 37636
imp 37637 89
imp 37638 2755
imp 37639 89
imp 37640 89
imp 5953 37641
imp 37642 89
imp 37643 89
imp 4280 37644
imp 37645 89
imp 2154 2200
imp 37646 37647
all 37648
imp 2941 2906
imp 26115 37650
all 37651
all 37652
imp 5651 2065
imp 37654 89
imp 37655 89
all 37656
imp 37657 89
= 5973 17
imp 37659 89
all 37660
imp 37661 89
imp 37662 89
imp 1654 37663
imp 5131 37664
imp 37665 89
imp 37658 37666
imp 37667 89
imp 37668 89
imp 1537 37669
imp 37670 89
imp 37671 89
imp 5619 37672
imp 37673 89
imp 4837 1933
imp 37674 37675
all 37676
all 37677
all 37678
spec 2092 142 5592
spec 37679 127 37680
spec 37653 17 37681
spec 37649 5 37682
spec 37633 1 37683
mp 2086 37684 5592
mp 588 37685 5592
mp 1933 37631 37686
intro 37687
intro 37688
gen 37689
intro 37690
gen 37691
gen 37692
gen 37693
gen 37694
mp 2111 37630 37695
intro 37696
mp 525 5592 5592
mp 1940 37698 5592
intro 37699
mp 1948 37700 37582
intro 37701
mp 1939 37702 37590
intro 37703
mp 1951 37704 37598
intro 37705
mp 536 37706 37603
intro 37707
mp 1954 37708 37611
intro 37709
mp 534 37710 37619
intro 37711
mp 1957 37712 5592
intro 37713
intro 37714
intro 37715
gen 37716
gen 37717
gen 37718
gen 37719
mp 2104 37697 37720
intro 37721
intro 37686
gen 37723
intro 37724
gen 37725
gen 37726
gen 37727
gen 37728
mp 2099 37722 37729
intro 37730
= 1336 142
imp 1557 1493
imp 37733 89
imp 37734 89
imp 262 37735
imp 37736 89
imp 37737 89
all 37738
imp 37739 89
imp 37740 89
all 37741
imp 37742 89
imp 2143 3364
imp 37744 89
imp 37745 89
imp 262 37746
imp 37747 89
imp 37748 89
all 37749
imp 37750 89
imp 37751 89
all 37752
imp 37753 89
imp 2154 119
imp 37754 37755
imp 4283 1803
imp 37757 89
imp 37758 89
imp 262 37759
imp 37760 89
imp 37761 89
all 37762
imp 37763 89
imp 37764 89
all 37765
imp 37766 89
imp 4294 119
imp 37767 37768
all 37769
imp 4826 1392
imp 37771 89
imp 37772 89
imp 262 37773
imp 37774 89
imp 37775 89
all 37776
imp 37777 89
imp 37778 89
all 37779
imp 37780 89
imp 4837 119
imp 37781 37782
all 37783
all 37784
spec 1408 282 5592
spec 37785 127 37786
spec 37770 1 37787
spec 37756 5 37788
mp 1581 37789 5592
mp 37743 37790 5592
subst 2155 1 5 37791 5592
intro 37792
mp 2064 5592 5592
intro 37794
intro 37795
mp 2066 5592 37796
intro 37797
dne 37798
mp 2064 37793 37799
intro 37800
mp 2066 5592 20151
intro 37802
dne 37803
mp 1581 37801 37804
intro 37805
mp 2067 37806 5592
mp 37732 5592 37807
intro 37808
gen 37809
mp 2069 5592 37810
intro 37811
dne 37812
intro 37813
mp 2077 5592 5592
intro 37815
intro 37816
mp 2079 5592 37817
intro 37818
dne 37819
mp 2077 37814 37820
intro 37821
mp 2070 5592 5592
intro 37823
intro 37824
mp 2079 5592 37825
intro 37826
dne 37827
mp 2070 37822 37828
intro 37829
mp 2080 5592 5592
intro 37831
intro 37832
mp 2082 5592 37833
intro 37834
dne 37835
mp 2080 37830 37836
intro 37837
mp 1537 5592 5592
intro 37839
intro 37840
mp 2082 5592 37841
intro 37842
dne 37843
mp 1537 37838 37844
intro 37845
mp 2083 5592 5592
intro 37847
intro 37848
mp 2085 5592 37849
intro 37850
dne 37851
mp 2083 37846 37852
intro 37853
mp 1535 5592 5592
intro 37855
intro 37856
mp 2085 5592 37857
intro 37858
dne 37859
mp 1535 37854 37860
intro 37861
mp 2086 37862 5592
intro 37863
intro 37864
gen 37865
gen 37866
gen 37867
gen 37868
gen 37869
mp 2093 37731 37870
intro 37871
imp 1999 89
all 37873
imp 5502 89
all 37875
imp 37876 89
spec 1378 142 5592
spec 37877 5 37878
imp 3697 89
all 37880
imp 5540 89
all 37882
imp 37883 89
spec 1378 282 5592
spec 37884 142 37885
= 35944 282
imp 37887 89
all 37888
imp 37889 89
= 35944 2604
imp 37891 89
all 37892
imp 37893 89
* 19879 1
= 37895 163
imp 37896 89
all 37897
imp 37898 89
imp 37899 5864
imp 1940 37900
* 161 1
= 37902 2383
imp 37903 89
all 37904
imp 37905 89
imp 37906 1370
imp 1654 37907
all 37908
spec 1984 5 5592
spec 37909 425 37910
spec 37901 17 37911
subst 34232 1336 142 5592 34237
subst 23011 1336 0 34235 37913
mp 2123 5592 37914
intro 37915
mp 2882 37912 37916
= 37895 5
imp 37918 89
all 37919
imp 37920 89
subst 37921 142 1336 37913 5592
mp 37894 37917 37922
mp 28358 5592 37923
intro 37924
= 35944 5
imp 37926 89
all 37927
imp 37928 89
= 37895 17
imp 37930 89
all 37931
imp 37932 89
imp 1370 37921
imp 37933 37934
* 19917 1
= 37936 17
imp 37937 89
all 37938
imp 37939 89
= 37936 5
imp 37941 89
all 37942
imp 37943 89
imp 1370 37944
imp 37940 37945
all 37946
spec 1974 721 5592
spec 37947 1 37948
spec 37935 142 37949
imp 19875 2140
all 37951
all 37952
= 19919 19884
imp 37954 89
all 37955
imp 37956 89
+ 19889 19917
= 17 37958
imp 37959 89
all 37960
imp 37961 89
imp 37962 89
imp 37957 37963
imp 37964 89
imp 37965 89
imp 37953 37966
imp 37967 89
imp 37968 89
imp 262 37969
imp 37970 89
imp 37971 89
all 37972
imp 37973 89
imp 37974 89
all 37975
imp 37976 89
= 593 425
imp 37978 89
all 37979
imp 37980 89
imp 19913 2725
all 37982
all 37983
* 282 1538
s 37985
+ 37986 1
= 37987 19922
imp 37988 89
all 37989
imp 37990 89
+ 19927 37985
= 17 37992
imp 37993 89
all 37994
imp 37995 89
imp 37996 89
imp 37991 37997
imp 37998 89
imp 37999 89
imp 37984 38000
imp 38001 89
imp 38002 89
imp 262 38003
imp 38004 89
imp 38005 89
all 38006
imp 38007 89
imp 38008 89
all 38009
imp 38010 89
imp 28525 37921
imp 38011 38012
imp 27380 38013
= 4937 430
imp 38015 89
all 38016
imp 38017 89
imp 3733 4787
all 38019
all 38020
imp 38021 19967
imp 38022 89
imp 38023 89
imp 262 38024
imp 38025 89
imp 38026 89
all 38027
imp 38028 89
imp 38029 89
all 38030
imp 38031 89
imp 5097 4787
all 38033
all 38034
imp 38035 5116
imp 38036 89
imp 38037 89
imp 262 38038
imp 38039 89
imp 38040 89
all 38041
imp 38042 89
imp 38043 89
all 38044
imp 38045 89
imp 38046 1370
imp 38032 38047
imp 38018 38048
all 38049
imp 19991 5637
all 38051
all 38052
imp 38053 20011
imp 38054 89
imp 38055 89
imp 262 38056
imp 38057 89
imp 38058 89
all 38059
imp 38060 89
imp 38061 89
all 38062
imp 38063 89
imp 17118 1370
imp 38064 38065
imp 19987 38066
all 38067
all 38068
imp 5692 1493
imp 38070 89
imp 38071 89
imp 262 38072
imp 38073 89
imp 38074 89
all 38075
imp 38076 89
imp 38077 89
all 38078
imp 38079 89
imp 17185 1370
imp 38080 38081
imp 147 38082
all 38083
all 38084
all 38085
spec 1511 425 5592
spec 38086 359 38087
spec 38069 282 38088
spec 38050 721 38089
spec 38014 1 38090
= 2117 142
imp 38092 89
all 38093
imp 38094 89
imp 38095 89
spec 37287 127 37288
mp 38096 38097 5592
mp 37981 38091 38098
imp 4412 1493
imp 38100 89
imp 38101 89
imp 262 38102
imp 38103 89
imp 38104 89
all 38105
imp 38106 89
imp 38107 89
all 38108
imp 38109 89
= 20090 19922
imp 38111 89
all 38112
imp 38113 89
+ 19927 20088
= 17 38115
imp 38116 89
all 38117
imp 38118 89
imp 38119 89
imp 38114 38120
imp 38121 89
imp 38122 89
imp 37984 38123
imp 38124 89
imp 38125 89
imp 262 38126
imp 38127 89
imp 38128 89
all 38129
imp 38130 89
imp 38131 89
all 38132
imp 38133 89
imp 2739 38134
imp 782 4787
all 38136
all 38137
* 127 1728
s 38139
+ 38140 1
= 38141 788
imp 38142 89
all 38143
imp 38144 89
+ 793 38139
= 17 38146
imp 38147 89
all 38148
imp 38149 89
imp 38150 89
imp 38145 38151
imp 38152 89
imp 38153 89
imp 38138 38154
imp 38155 89
imp 38156 89
imp 262 38157
imp 38158 89
imp 38159 89
all 38160
imp 38161 89
imp 38162 89
all 38163
imp 38164 89
imp 5343 38165
all 38166
spec 1278 425 5592
spec 38167 127 38168
spec 38135 5 38169
mp 38110 38170 5592
mp 37977 38099 38171
mp 3697 38172 5592
mp 37929 37950 38173
imp 28525 2584
spec 38175 1 5592
mp 3697 38176 5592
mp 979 38174 38177
mp 37890 37925 38178
intro 38179
imp 2739 2155
spec 38181 5 5592
mp 38110 38182 5592
mp 37732 38180 38183
mp 89 5592 38184
intro 38185
gen 38186
mp 37881 37886 38187
intro 38188
dne 38189
mp 89 5592 38190
intro 38191
gen 38192
mp 37874 37879 38193
intro 38194
dne 38195
intro 38196
dne 38197
intro 38198
mp 2049 5592 38199
imp 4423 89
all 38201
spec 37884 17 37885
imp 1370 1945
imp 36559 38204
all 38205
spec 1974 5 5592
spec 38206 1 38207
spec 1972 142 38208
imp 3686 1803
imp 38210 89
imp 38211 89
imp 262 38212
imp 38213 89
imp 38214 89
all 38215
imp 38216 89
imp 38217 89
all 38218
imp 38219 89
= 2702 282
imp 38221 89
all 38222
imp 38223 89
imp 28514 1768
imp 38225 89
imp 38226 89
imp 262 38227
imp 38228 89
imp 38229 89
all 38230
imp 38231 89
imp 38232 89
all 38233
imp 38234 89
imp 2739 1658
imp 38235 38236
imp 38224 38237
= 4762 425
imp 38239 89
all 38240
imp 38241 89
imp 38035 5423
imp 38243 89
imp 38244 89
imp 262 38245
imp 38246 89
imp 38247 89
all 38248
imp 38249 89
imp 38250 89
all 38251
imp 38252 89
imp 17448 1370
imp 38253 38254
imp 38242 38255
all 38256
imp 3263 5637
all 38258
all 38259
imp 38260 3283
imp 38261 89
imp 38262 89
imp 262 38263
imp 38264 89
imp 38265 89
all 38266
imp 38267 89
imp 38268 89
all 38269
imp 38270 89
imp 38271 38065
imp 13328 38272
all 38273
all 38274
spec 38086 282 38087
spec 38275 127 38276
spec 38257 5 38277
spec 38238 1 38278
mp 38095 38279 5592
mp 38220 38280 5592
mp 4423 38281 5592
mp 1370 38209 38282
spec 977 17 5592
spec 38181 1 5592
mp 4423 38285 5592
mp 2064 38284 38286
intro 38287
mp 979 38283 38288
mp 35425 5592 38289
intro 38290
gen 38291
mp 38202 38203 38292
intro 38293
dne 38294
intro 38295
gen 38296
intro 38297
mp 2050 38200 38298
intro 38299
intro 38300
intro 38301
intro 38302
intro 38303
gen 38304
gen 38305
gen 38306
gen 38307
gen 38308
mp 2062 37872 38309
intro 38310
spec 914 1 5592
= 142 208
imp 38313 89
all 38314
spec 213 127 5592
mp 1654 38316 5592
= 163 17
* 163 208
= 38319 235
* 161 208
* 127 208
= 38321 38322
= 161 127
imp 38323 38324
* 1432 208
= 38326 236
= 1432 5
imp 38327 38328
all 38329
spec 244 163 5592
spec 38330 17 38331
spec 38325 1 38332
= 37902 912
* 161 282
= 38335 1
* 2804 17
= 38337 1
= 2002 19856
spec 66 142 5592
spec 38339 17 38340
subst 38338 161 2599 38341 5592
= 1 38337
* 34064 17
= 38344 1
* 142 2594
= 38346 1
* 385 142
spec 33381 142 33382
= 38335 19856
refl 34286
law 38351
subst 38350 163 385 30355 38352
= 1 38335
* 142 70
= 37902 38355
spec 33368 5 33369
spec 38356 142 38357
subst 38354 34286 34277 38358 38352
subst 38347 34286 38348 38353 38359
subst 38347 38348 33323 38349 38360
* 142 21222
= 38362 1941
spec 38339 5 38340
refl 34297
law 38365
subst 38363 2383 482 38364 38366
* 34064 1
* 142 2002
= 38368 38369
spec 33368 142 33369
spec 38370 5 38371
subst 38345 34297 34277 38367 38372
subst 38345 34277 33323 38361 38373
= 38337 2063
spec 38339 127 38340
refl 34262
law 38377
subst 38375 2476 25787 38376 38378
subst 38338 34274 33323 38374 38379
subst 38343 34262 33323 38380 38378
subst 38336 38348 33323 38349 38353
subst 38336 33323 34262 38381 38382
subst 38336 34262 2599 38342 38383
subst 38334 142 208 5592 38384
mp 38320 38333 38385
mp 38318 5592 38386
intro 38387
gen 38388
mp 38315 38317 38389
intro 38390
dne 38391
mp 1367 38312 38392
intro 38393
mp 916 5592 38394
intro 38395
gen 38396
mp 1979 5592 38397
intro 38398
dne 38399
intro 38400
intro 38401
gen 38402
gen 38403
gen 38404
mp 1985 38311 38405
intro 38406
= 30343 17
spec 36582 59 5592
* 282 69
= 38410 1
* 21222 5
= 38412 1
= 38412 64
refl 30342
law 38415
subst 38414 2383 127 5592 38416
subst 38413 912 17 5592 38417
= 1 38412
* 282 70
= 34129 38420
* 17854 1
* 425 59
= 38422 38423
all 38424
spec 86 142 5592
spec 38425 5 38426
spec 38421 1 38427
subst 38419 30342 30343 38428 38416
subst 38411 30342 17 38418 38429
mp 38408 38409 38430
intro 38431
mp 36584 5592 38432
intro 38433
gen 38434
mp 915 5592 38435
intro 38436
dne 38437
mp 36559 5592 38438
intro 38439
gen 38440
mp 915 5592 38441
intro 38442
dne 38443
intro 38444
intro 38445
gen 38446
gen 38447
gen 38448
mp 1975 38407 38449
intro 38450
imp 384 1934
imp 38452 89
imp 38453 89
all 38454
imp 38455 89
imp 1940 3830
imp 333 38457
imp 38458 89
imp 38456 38459
imp 38460 89
imp 38461 89
imp 28283 38462
imp 38463 89
imp 38464 89
imp 328 38465
imp 38466 89
imp 38467 89
all 38468
imp 38469 89
imp 1637 38470
imp 1638 327
imp 38472 89
imp 38471 38473
imp 38474 89
spec 1966 0 5592
mp 1637 5592 5592
intro 38477
dne 38478
intro 38479
mp 38471 5592 38480
mp 38472 38481 19064
intro 38482
mp 38475 38476 38483
intro 38484
mp 1968 5592 38485
intro 38486
imp 1673 89
all 38488
spec 1964 1 5592
spec 1963 5 38490
imp 3560 89
all 38492
imp 38493 89
spec 38492 1 5592
mp 1674 5592 20189
mp 1645 5592 5592
intro 38497
dne 38498
intro 38499
mp 1676 38496 38500
intro 38501
mp 1679 38495 38502
intro 38503
mp 38494 5592 38504
intro 38505
gen 38506
mp 38489 38491 38507
intro 38508
dne 38509
mp 1968 5592 38510
intro 38511
mp 1638 38487 38512
intro 38513
dne 38514
gen 38515
gen 38516
mp 1970 38451 38517
intro 38518
imp 28254 89
all 38520
imp 38521 89
spec 1964 5 5592
spec 38522 1 38523
imp 3511 89
all 38525
imp 38526 89
imp 2234 89
all 38528
imp 38529 89
spec 38528 5 5592
spec 3492 1 5592
mp 1957 38532 5592
intro 38533
mp 3494 38531 38534
intro 38535
mp 38530 5592 38536
intro 38537
gen 38538
mp 1959 5592 38539
intro 38540
dne 38541
mp 38527 5592 38542
intro 38543
gen 38544
mp 1962 38524 38545
intro 38546
dne 38547
gen 38548
gen 38549
mp 1965 38519 38550
intro 38551
imp 322 38522
all 38553
all 38554
imp 12403 38522
imp 2199 1934
imp 38557 89
imp 38558 89
all 38559
imp 38560 89
imp 1940 2211
imp 2165 38562
imp 38563 89
imp 38561 38564
imp 38565 89
imp 38566 89
imp 536 38567
imp 38568 89
imp 38569 89
imp 2184 38570
imp 38571 89
imp 38572 89
all 38573
imp 38574 89
imp 38575 89
all 38576
imp 38577 89
imp 322 38578
all 38579
spec 38580 208 5592
spec 38556 1 38581
mp 12399 38582 12570
gen 38583
intro 38584
all 38556
imp 38554 38586
all 38587
imp 12580 1963
all 38589
ind 38554
mp 38590 38591 12603
imp 421 89
imp 28297 3439
imp 38594 89
imp 38595 89
all 38596
imp 38597 89
imp 38598 3447
imp 38599 89
imp 38600 89
imp 18993 38601
imp 38602 89
imp 38603 89
imp 28282 38604
imp 38605 89
imp 38606 89
all 38607
imp 38608 89
spec 38520 0 5592
imp 421 327
imp 28453 373
imp 38612 89
imp 38613 89
imp 262 38614
imp 38615 89
imp 38616 89
all 38617
imp 38618 89
imp 38619 89
all 38620
imp 38621 89
= 64 5
imp 38623 89
imp 38622 38624
imp 38625 89
imp 38626 89
all 38627
imp 38628 89
imp 207 1659
imp 413 38630
imp 38631 89
imp 38629 38632
imp 38633 89
imp 38634 89
imp 329 38635
imp 38636 89
imp 38637 89
imp 38611 38638
imp 38639 89
spec 38607 1 5592
mp 38611 5592 19064
imp 358 306
imp 38643 89
imp 38644 89
imp 262 38645
imp 38646 89
imp 38647 89
all 38648
imp 38649 89
imp 38650 89
all 38651
imp 38652 89
imp 56 89
imp 38653 38654
imp 38655 89
spec 38627 51 5592
spec 317 17 5592
mp 38653 5592 38658
mp 56 38659 25786
intro 38660
mp 38656 38657 38661
intro 38662
mp 38629 5592 38663
mp 38631 38664 28478
intro 38665
mp 38634 35284 38666
intro 38667
mp 38637 38642 38668
intro 38669
mp 38640 38641 38670
intro 38671
mp 38609 38610 38672
intro 38673
mp 38522 5592 38674
intro 38675
imp 2199 1648
imp 38677 89
imp 38678 89
all 38679
imp 38680 89
imp 1654 2211
imp 2165 38682
imp 38683 89
imp 38681 38684
imp 38685 89
imp 38686 89
imp 1646 38687
imp 38688 89
imp 38689 89
imp 2184 38690
imp 38691 89
imp 38692 89
all 38693
imp 38694 89
imp 38695 89
all 38696
imp 38697 89
imp 29183 89
all 38699
imp 38700 89
imp 1030 38701
spec 38702 1 5592
+ 249 1
= 38704 17
imp 38705 89
all 38706
imp 38707 89
= 7 249
imp 38709 89
all 38710
imp 38711 89
= 184 14394
imp 38713 89
all 38714
imp 38715 89
= 14395 5
imp 38717 89
all 38718
imp 38719 89
imp 38720 201
imp 38716 38721
s 55
spec 12593 38723 12594
spec 38722 5 38724
= 208 38723
= 6 1
imp 38727 201
spec 125 208 5592
spec 38728 38723 38729
= 1 249
= 249 1
= 1 15522
= 15522 1
s 19077
= 20997 208
refl 38735
law 38737
subst 38736 19077 1 20221 38738
addS 1 0
law 38740
subst 38734 38735 208 38739 38741
refl 4233
law 38743
subst 38733 4233 208 38742 38744
= 249 208
refl 38723
law 38747
subst 38746 55 1 25786 38748
subst 38732 208 4233 38745 38749
subst 38732 4233 334 15694 38750
subst 38731 38723 334 38751 38748
subst 38727 4233 334 15694 38745
subst 38727 334 38723 38752 38753
mp 38726 38730 38754
mp 38712 38725 38755
= 2486 17
imp 38757 89
all 38758
imp 38759 89
= 38704 2383
imp 38761 89
all 38762
imp 38763 89
= 14395 21222
imp 38765 89
all 38766
imp 38767 89
= 21223 5
imp 38769 89
all 38770
imp 38771 89
imp 38772 38720
imp 38768 38773
+ 31817 1
= 38775 17
imp 38776 89
all 38777
imp 38778 89
= 38775 5
imp 38780 89
all 38781
imp 38782 89
imp 123 38783
imp 38779 38784
all 38785
spec 140 38723 5592
spec 38786 912 38787
spec 38774 5 38788
= 14395 2351
imp 38790 89
all 38791
imp 38792 89
imp 123 38793
imp 417 38794
imp 1529 38795
= 14395 17854
imp 38797 89
all 38798
imp 38799 89
imp 123 38800
imp 417 38801
imp 2165 38802
all 38803
spec 14412 127 14413
spec 38804 1 38805
spec 38796 1 38806
imp 533 89
spec 6868 51 6869
mp 38808 38809 5592
mp 525 38807 38810
= 1941 0
mul0 127
law 38813
subst 38812 0 1 16879 38814
subst 2491 912 0 38815 34190
mp 423 5592 38816
intro 38817
mp 206 38818 35234
intro 38819
mp 8351 35233 38820
mp 338 38811 38821
spec 107 1 5592
mp 107 38822 38823
mp 38764 38789 38824
imp 36514 38772
spec 125 912 5592
spec 38826 5 38827
mp 1655 38828 5592
mp 38760 38825 38829
mp 38708 38756 38830
mp 322 38703 38831
imp 2957 89
all 38833
imp 38834 89
imp 32006 89
all 38836
imp 38837 89
imp 32069 89
all 38839
imp 38840 89
= 359 0
imp 4766 38842
imp 2700 38842
imp 19913 4787
all 38845
all 38846
imp 38847 31183
imp 38848 89
imp 38849 89
imp 262 38850
imp 38851 89
imp 38852 89
all 38853
imp 38854 89
imp 38855 89
all 38856
imp 38857 89
imp 38858 2907
imp 38859 89
imp 38860 89
all 38861
imp 38862 89
imp 38863 31995
imp 38864 89
imp 38865 89
imp 38844 38866
imp 38867 89
imp 38868 89
imp 38843 38869
imp 38870 89
imp 38871 89
all 38872
imp 38873 89
spec 38839 183 5592
= 183 0
imp 2706 38876
imp 2123 38876
imp 19875 2725
all 38879
all 38880
imp 38881 22721
imp 38882 89
imp 38883 89
imp 262 38884
imp 38885 89
imp 38886 89
all 38887
imp 38888 89
imp 38889 89
all 38890
imp 38891 89
imp 38892 29462
imp 38893 89
imp 38894 89
all 38895
imp 38896 89
imp 2166 2752
imp 2688 38898
imp 38899 89
imp 38897 38900
imp 38901 89
imp 38902 89
imp 38878 38903
imp 38904 89
imp 38905 89
imp 38877 38906
imp 38907 89
spec 38872 5 5592
mp 2706 5592 5592
intro 38910
dne 38911
intro 38912
mp 38877 5592 38913
mp 2123 5592 5592
intro 38915
dne 38916
intro 38917
mp 38878 5592 38918
imp 31047 2140
all 38920
all 38921
= 20059 31052
imp 38923 89
all 38924
imp 38925 89
+ 31057 20057
= 17 38927
imp 38928 89
all 38929
imp 38930 89
imp 38931 89
imp 38926 38932
imp 38933 89
imp 38934 89
imp 38922 38935
imp 38936 89
imp 38937 89
imp 262 38938
imp 38939 89
imp 38940 89
all 38941
imp 38942 89
imp 38943 89
all 38944
imp 38945 89
* 26116 5
= 38947 142
imp 38948 89
imp 38946 38949
imp 38950 89
spec 38895 26116 5592
= 20090 19884
imp 38953 89
all 38954
imp 38955 89
+ 19889 20088
= 17 38957
imp 38958 89
all 38959
imp 38960 89
imp 38961 89
imp 38956 38962
imp 38963 89
imp 38964 89
imp 38881 38965
imp 38966 89
imp 38967 89
imp 262 38968
imp 38969 89
imp 38970 89
all 38971
imp 38972 89
imp 38973 89
all 38974
imp 38975 89
imp 2779 38976
spec 38167 17 38168
spec 38977 1 38978
mp 2199 38979 5592
mp 38946 5592 38980
* 340 17
= 38982 1
* 425 64
* 339 1336
= 38985 1
= 38985 2747
refl 38984
law 38988
subst 38987 64 127 5592 38989
subst 38986 33225 142 5592 38990
* 1 721
= 1 38985
* 1 17854
* 5 4564
= 38995 59
refl 38994
law 38997
subst 38996 17854 721 20796 38998
spec 35793 5 35794
* 2167 5
* 4578 17
= 39002 2063
refl 39001
law 39004
subst 39003 2167 26116 35799 39005
= 1 39002
spec 35806 5 35812
subst 39007 39001 38984 39008 39005
subst 38986 39001 38947 39006 39009
subst 38986 38947 38994 39000 39010
subst 38986 38994 38992 38999 39011
subst 38993 38984 38992 39012 38989
subst 38983 38994 38992 38999 39000
subst 38983 38992 38984 39013 39014
subst 38983 38984 142 38991 39015
mp 38948 38981 39016
intro 39017
mp 38951 38952 39018
intro 39019
mp 38897 5592 39020
= 2747 0
subst 3578 127 0 5592 10243
mul0 425
law 39024
subst 39022 0 127 39023 39025
* 339 142
= 1 39027
refl 33225
law 39029
subst 39028 33225 142 5592 39030
subst 23011 33225 0 39026 39031
mp 2123 5592 39032
intro 39033
mp 1654 22554 39034
intro 39035
intro 39036
mp 38899 39021 39037
intro 39038
mp 38902 38919 39039
intro 39040
mp 38905 38914 39041
intro 39042
mp 38908 38909 39043
intro 39044
mp 38874 38875 39045
intro 39046
intro 39047
mp 1933 5592 5592
intro 39049
intro 39050
mp 38557 5592 39051
intro 39052
dne 39053
mp 1933 39048 39054
intro 39055
mp 2199 5592 5592
intro 39057
intro 39058
mp 38557 5592 39059
intro 39060
dne 39061
mp 2199 39056 39062
intro 39063
mp 38558 39064 5592
mp 38841 5592 39065
intro 39066
gen 39067
mp 38560 5592 39068
intro 39069
dne 39070
intro 39071
mp 38563 5592 5592
intro 39073
intro 39074
mp 38565 5592 39075
intro 39076
dne 39077
mp 38563 39072 39078
intro 39079
mp 38561 5592 5592
intro 39081
intro 39082
mp 38565 5592 39083
intro 39084
dne 39085
mp 38561 39080 39086
intro 39087
mp 38566 5592 5592
intro 39089
intro 39090
mp 38568 5592 39091
intro 39092
dne 39093
mp 38566 39088 39094
intro 39095
mp 38568 5592 19318
intro 39097
dne 39098
mp 536 39096 39099
intro 39100
mp 38569 5592 5592
intro 39102
intro 39103
mp 38571 5592 39104
intro 39105
dne 39106
mp 38569 39101 39107
intro 39108
mp 2184 5592 5592
intro 39110
intro 39111
mp 38571 5592 39112
intro 39113
dne 39114
mp 2184 39109 39115
intro 39116
mp 38572 39117 5592
mp 38838 5592 39118
intro 39119
gen 39120
mp 38574 5592 39121
intro 39122
dne 39123
mp 38835 5592 39124
intro 39125
gen 39126
mp 38577 38832 39127
intro 39128
dne 39129
mp 38698 5592 39130
intro 39131
gen 39132
mp 1657 5592 39133
intro 39134
dne 39135
mp 38522 5592 39136
intro 39137
mp 1659 38676 39138
intro 39139
dne 39140
mp 38522 5592 39141
intro 39142
mp 206 5592 5592
intro 39144
dne 39145
intro 39146
intro 39147
mp 38631 38664 39148
intro 39149
mp 38634 35284 39150
intro 39151
mp 38637 38642 39152
intro 39153
mp 38640 38641 39154
intro 39155
mp 38609 38610 39156
intro 39157
mp 38522 5592 39158
intro 39159
mp 207 39143 39160
intro 39161
dne 39162
mp 38522 5592 39163
intro 39164
imp 1147 1283
imp 525 39166
spec 26528 17 26529
spec 39167 51 39168
mp 413 39169 5592
mp 421 39170 5592
mp 26522 26523 39171
intro 39172
dne 39173
intro 39174
intro 39175
mp 38631 38664 39176
intro 39177
mp 38634 35284 39178
intro 39179
mp 38637 38642 39180
intro 39181
mp 38640 38641 39182
intro 39183
mp 38609 38610 39184
intro 39185
mp 38522 5592 39186
intro 39187
mp 38593 39165 39188
intro 39189
dne 39190
intro 39191
imp 2445 38701
spec 39193 1 5592
mp 1030 39194 16595
intro 39195
gen 39196
mp 38580 39192 39197
intro 39198
gen 39199
intro 39200
gen 39201
mp 38588 38592 39202
mp 38555 38585 39203
gen 39204
mp 1965 38552 39205
intro 39206
imp 3032 89
all 39208
imp 39209 89
imp 1931 39210
all 39211
imp 3019 89
all 39213
imp 39214 89
ind 1931
spec 39213 51 5592
mp 1881 39217 5592
intro 39218
mp 39215 39216 39219
imp 31101 89
all 39221
imp 39222 89
spec 39221 58 5592
* 561 127
s 39225
+ 39226 1
= 39227 31052
imp 39228 89
all 39229
imp 39230 89
+ 31057 39225
= 17 39232
imp 39233 89
all 39234
imp 39235 89
imp 39236 89
imp 39231 39237
imp 39238 89
imp 39239 89
imp 31050 39240
imp 39241 89
imp 39242 89
imp 262 39243
imp 39244 89
imp 39245 89
all 39246
imp 39247 89
imp 39248 89
all 39249
imp 39250 89
imp 3046 39251
spec 1927 5 5592
spec 39252 1 39253
mp 1895 39254 5592
mp 1925 39224 39255
intro 39256
mp 39223 5592 39257
intro 39258
gen 39259
mp 1930 5592 39260
intro 39261
dne 39262
intro 39263
gen 39264
mp 39212 39220 39265
mp 1932 39207 39266
intro 39267
* 561 142
s 39269
+ 39270 1
= 39271 31052
imp 39272 89
all 39273
imp 39274 89
+ 31057 39269
= 17 39276
imp 39277 89
all 39278
imp 39279 89
imp 39280 89
imp 39275 39281
imp 39282 89
imp 39283 89
imp 31050 39284
imp 39285 89
imp 39286 89
imp 262 39287
imp 39288 89
imp 39289 89
all 39290
imp 39291 89
imp 39292 89
all 39293
imp 39294 89
* 778 282
s 39296
+ 39297 1
= 39298 19884
imp 39299 89
all 39300
imp 39301 89
+ 19889 39296
= 17 39303
imp 39304 89
all 39305
imp 39306 89
imp 39307 89
imp 39302 39308
imp 39309 89
imp 39310 89
imp 22708 39311
imp 39312 89
imp 39313 89
imp 262 39314
imp 39315 89
imp 39316 89
all 39317
imp 39318 89
imp 39319 89
all 39320
imp 39321 89
= 7 988
imp 39323 89
all 39324
imp 39325 89
* 1 988
+ 39327 5
= 425 39328
imp 39329 89
all 39330
imp 39331 89
imp 39332 89
imp 39326 39333
imp 39334 89
imp 39335 281
imp 19875 39336
all 39337
all 39338
imp 39339 89
imp 39310 39340
imp 39341 89
imp 39342 89
all 39343
imp 39344 89
imp 39345 89
all 39346
imp 1114 281
imp 19913 39348
all 39349
all 39350
imp 39351 89
imp 31182 39352
imp 39353 89
imp 39354 89
all 39355
imp 39356 89
imp 39357 89
all 39358
imp 39359 89
* 359 17
= 541 1184
imp 39362 89
all 39363
imp 39364 89
imp 39365 89
imp 1182 39366
imp 39367 89
imp 39368 281
imp 429 39369
all 39370
all 39371
imp 39372 89
imp 465 39373
imp 39374 89
imp 39375 89
all 39376
imp 39377 89
imp 39378 89
all 39379
imp 39380 89
all 39381
all 39382
spec 1207 5 5592
spec 39383 1 39384
spec 1205 359 39385
spec 39360 39361 39386
* 2015 425
s 39388
+ 39389 1
= 39390 19922
imp 39391 89
all 39392
imp 39393 89
+ 19927 39388
= 17 39395
imp 39396 89
all 39397
imp 39398 89
imp 39399 89
imp 39394 39400
imp 39401 89
imp 39402 89
imp 31170 39403
imp 39404 89
imp 39405 89
imp 262 39406
imp 39407 89
imp 39408 89
all 39409
imp 39410 89
imp 39411 89
all 39412
imp 39413 89
* 1787 339
s 39415
+ 39416 1
= 39417 3739
imp 39418 89
all 39419
imp 39420 89
+ 3744 39415
= 17 39422
imp 39423 89
all 39424
imp 39425 89
imp 39426 89
imp 39421 39427
imp 39428 89
imp 39429 89
imp 3736 39430
imp 39431 89
imp 39432 89
imp 262 39433
imp 39434 89
imp 39435 89
all 39436
imp 39437 89
imp 39438 89
all 39439
imp 39440 89
= 127 255
imp 39442 89
all 39443
imp 39444 89
imp 39445 89
imp 253 39446
imp 39447 89
= 282 1740
imp 39449 89
all 39450
imp 39451 89
imp 39452 89
imp 1739 39453
imp 39454 89
imp 31378 39455
imp 19913 39456
all 39457
all 39458
= 127 39395
imp 39460 89
all 39461
imp 39462 89
imp 39463 89
imp 39394 39464
imp 39465 89
imp 39466 89
imp 39459 39467
imp 39468 89
imp 39469 89
imp 39448 39470
imp 39471 89
imp 39472 89
all 39473
imp 39474 89
spec 39439 5 5592
spec 39473 1 5592
= 247 31817
imp 39478 89
all 39479
imp 39480 89
+ 31822 51
= 142 39482
imp 39483 89
all 39484
imp 39485 89
imp 39486 89
imp 39481 39487
imp 39488 89
= 334 778
imp 39490 89
all 39491
imp 39492 89
* 51 142
s 39494
= 7 39495
imp 39496 89
all 39497
imp 39498 89
* 1 39495
+ 39500 5
= 282 39501
imp 39502 89
all 39503
imp 39504 89
imp 39505 89
imp 39499 39506
imp 39507 89
imp 39508 31813
imp 24688 39509
spec 39338 0 5592
spec 39510 51 39511
spec 513 282 5592
mp 39493 39512 39513
mp 39489 39514 5592
mp 262 5592 39515
= 5 339
imp 39517 89
* 286 282
s 39519
= 1735 39520
imp 39521 89
all 39522
imp 39523 89
* 1 39520
+ 39525 1733
= 425 39526
imp 39527 89
all 39528
imp 39529 89
imp 39530 89
imp 39524 39531
imp 39532 89
+ 286 1
= 39534 1787
imp 39535 89
all 39536
imp 39537 89
= 1295 1752
imp 39539 89
all 39540
imp 39541 89
* 1294 425
s 39543
= 7 39544
imp 39545 89
all 39546
imp 39547 89
* 1 39544
+ 39549 5
= 339 39550
imp 39551 89
all 39552
imp 39553 89
imp 39554 89
imp 39548 39555
imp 39556 89
* 1294 142
s 39558
= 7 39559
imp 39560 89
all 39561
imp 39562 89
* 1 39559
+ 39564 5
= 282 39565
imp 39566 89
all 39567
imp 39568 89
imp 39569 89
imp 39563 39570
imp 39571 89
imp 39557 39572
imp 39542 39573
imp 1191 39335
imp 3733 39575
all 39576
spec 39577 6 5592
spec 39574 58 39578
= 1295 6
imp 39580 89
all 39581
imp 39582 89
imp 12590 39583
spec 190 6 5592
spec 39584 339 39585
mp 1474 39586 5592
mp 39538 39579 39587
* 359 425
s 39589
= 7 39590
imp 39591 89
all 39592
imp 39593 89
* 1 39590
+ 39595 5
= 339 39596
imp 39597 89
all 39598
imp 39599 89
imp 39600 89
imp 39594 39601
imp 39602 89
= 31497 39544
imp 39604 89
all 39605
imp 39606 89
+ 39549 10205
= 339 39608
imp 39609 89
all 39610
imp 39611 89
imp 39612 89
imp 39607 39613
imp 39614 89
imp 39603 39615
imp 19215 39616
* 286 339
s 39618
= 1735 39619
imp 39620 89
all 39621
imp 39622 89
* 1 39619
+ 39624 1733
= 430 39625
imp 39626 89
all 39627
imp 39628 89
imp 39629 89
imp 39623 39630
imp 39631 89
imp 1191 39632
imp 1783 39633
all 39634
spec 39635 5 5592
spec 39617 1 39636
mp 1474 39637 5592
all 39577
imp 19991 1224
all 39640
all 39641
= 360 1752
imp 39643 89
all 39644
imp 39645 89
imp 713 39603
imp 39646 39647
imp 39642 39648
* 183 541
s 39650
= 7 39651
imp 39652 89
all 39653
imp 39654 89
* 1 39651
+ 39656 5
= 1538 39657
imp 39658 89
all 39659
imp 39660 89
imp 39661 89
imp 39655 39662
imp 39663 89
imp 39664 1191
imp 23233 39665
all 39666
all 39667
imp 39335 1191
imp 3733 39669
imp 39668 39670
all 39671
* 183 1538
s 39673
= 7 39674
imp 39675 89
all 39676
imp 39677 89
* 1 39674
+ 39679 5
= 1728 39680
imp 39681 89
all 39682
imp 39683 89
imp 39684 89
imp 39678 39685
imp 39686 89
imp 39687 1223
imp 1099 39688
all 39689
all 39690
imp 1114 1223
imp 1231 39692
imp 39691 39693
all 39694
all 39695
* 183 1728
s 39697
= 7 39698
imp 39699 89
all 39700
imp 39701 89
* 1 39698
+ 39703 5
= 2709 39704
imp 39705 89
all 39706
imp 39707 89
imp 39708 89
imp 39702 39709
imp 39710 89
= 1538 1107
imp 39712 89
all 39713
imp 39714 89
imp 39715 89
imp 1105 39716
imp 39717 89
imp 39711 39718
imp 1099 39719
all 39720
all 39721
= 430 1155
imp 39723 89
all 39724
imp 39725 89
imp 39726 89
imp 1153 39727
imp 39728 89
imp 39729 39664
imp 1231 39730
imp 39722 39731
all 39732
all 39733
all 39734
* 183 2709
s 39736
= 7 39737
imp 39738 89
all 39739
imp 39740 89
* 1 39737
+ 39742 5
= 3097 39743
imp 39744 89
all 39745
imp 39746 89
imp 39747 89
imp 39741 39748
imp 39749 89
imp 39750 1114
imp 1099 39751
all 39752
all 39753
imp 1238 39687
imp 1231 39755
imp 39754 39756
all 39757
all 39758
all 39759
all 39760
= 3126 1216
imp 39762 89
all 39763
imp 39764 89
imp 39765 89
imp 1214 39766
imp 39767 89
imp 39768 1114
imp 1099 39769
all 39770
all 39771
= 2709 1107
imp 39773 89
all 39774
imp 39775 89
imp 39776 89
imp 1105 39777
imp 39778 89
imp 1238 39779
imp 1231 39780
imp 39772 39781
all 39782
all 39783
all 39784
all 39785
all 39786
spec 1247 282 5592
spec 39787 142 39788
spec 39761 127 39789
spec 39735 17 39790
spec 39696 2015 39791
spec 39672 5 39792
spec 39649 1 39793
mp 39639 39794 5592
mp 19875 39795 5592
mp 281 39796 5592
mp 39335 39638 39797
mp 39533 39588 39798
intro 39799
= 25 430
imp 39801 89
all 39802
imp 39803 89
imp 2492 12590
imp 136 39805
spec 225 5 5592
spec 39806 339 39807
spec 16591 339 16592
mp 19875 39809 5592
mp 39804 39808 39810
mp 39518 39811 5592
mp 1474 39800 39812
mp 1747 5592 39813
intro 39814
* 6 17
s 39816
+ 39817 1
* 26946 142
s 39819
= 39818 39820
imp 39821 89
all 39822
imp 39823 89
* 1 39820
+ 39825 39816
= 282 39826
imp 39827 89
all 39828
imp 39829 89
imp 39830 89
imp 39824 39831
imp 39832 89
subst 1639 5 339 5592 6713
+ 1754 1
* 19995 142
s 39836
= 39835 39837
imp 39838 89
all 39839
imp 39840 89
* 1 39837
+ 39842 1753
= 282 39843
imp 39844 89
all 39845
imp 39846 89
imp 39847 89
imp 39841 39848
imp 39849 89
s 28573
= 7 39851
imp 39852 89
all 39853
imp 39854 89
* 1 39851
+ 39856 5
= 142 39857
imp 39858 89
all 39859
imp 39860 89
imp 39861 89
imp 39855 39862
imp 39863 89
= 3077 39851
imp 39865 89
all 39866
imp 39867 89
+ 39856 339
= 142 39869
imp 39870 89
all 39871
imp 39872 89
imp 39873 89
imp 39868 39874
imp 39875 89
= 4842 28999
imp 39877 89
all 39878
imp 39879 89
* 1 28999
+ 39881 430
= 282 39882
imp 39883 89
all 39884
imp 39885 89
imp 39886 89
imp 39880 39887
imp 39888 89
= 7 28999
imp 39890 89
all 39891
imp 39892 89
+ 39881 5
= 282 39894
imp 39895 89
all 39896
imp 39897 89
imp 39898 89
imp 39893 39899
imp 39900 89
imp 39901 30833
imp 39889 39902
s 28682
= 184 39904
imp 39905 89
all 39906
imp 39907 89
* 1 39904
+ 39909 17
= 425 39910
imp 39911 89
all 39912
imp 39913 89
imp 39914 89
imp 39908 39915
imp 39916 89
= 7 39904
imp 39918 89
all 39919
imp 39920 89
+ 39909 5
= 425 39922
imp 39923 89
all 39924
imp 39925 89
imp 39926 89
imp 39921 39927
imp 39928 89
imp 39929 119
imp 39917 39930
all 39931
= 184 39590
imp 39933 89
all 39934
imp 39935 89
+ 39595 17
= 339 39937
imp 39938 89
all 39939
imp 39940 89
imp 39941 89
imp 39936 39942
imp 39943 89
imp 39603 119
imp 39944 39945
all 39946
all 39947
= 430 694
imp 39949 89
all 39950
imp 39951 89
imp 39952 89
imp 692 39953
imp 39954 89
= 430 706
imp 39956 89
all 39957
imp 39958 89
imp 39959 89
imp 705 39960
imp 39961 89
imp 39962 119
imp 39955 39963
all 39964
all 39965
all 39966
spec 719 127 5592
spec 39967 17 39968
spec 39948 339 39969
spec 39932 425 39970
spec 39903 1 39971
* 1787 282
s 39973
= 3077 39974
imp 39975 89
all 39976
imp 39977 89
* 1 39974
+ 39979 339
= 425 39980
imp 39981 89
all 39982
imp 39983 89
imp 39984 89
imp 39978 39985
imp 39986 89
= 4842 1787
imp 39988 89
all 39989
imp 39990 89
= 5656 1752
imp 39992 89
all 39993
imp 39994 89
* 1752 425
s 39996
= 7 39997
imp 39998 89
all 39999
imp 40000 89
* 1 39997
+ 40002 5
= 339 40003
imp 40004 89
all 40005
imp 40006 89
imp 40007 89
imp 40001 40008
imp 40009 89
imp 40010 39901
imp 39995 40011
spec 39577 339 5592
spec 40012 425 40013
spec 107 2015 5592
mp 39991 40014 40015
mp 39987 40016 5592
mp 39876 39972 40017
= 184 1032
imp 40019 89
all 40020
imp 40021 89
* 1 1032
+ 40023 17
= 282 40024
imp 40025 89
all 40026
imp 40027 89
imp 40028 89
imp 40022 40029
imp 40030 89
subst 40031 5 339 5592 5592
mp 39864 40018 40032
subst 39850 425 1 40033 5592
subst 39833 339 5 39834 40034
mp 1747 5592 40035
intro 40036
mp 39518 39815 40037
intro 40038
dne 40039
intro 40040
intro 40041
gen 40042
gen 40043
mp 22708 5592 40044
mp 39310 40045 5592
intro 40046
mp 39313 39516 40047
intro 40048
mp 39316 39477 40049
intro 40050
mp 39475 39476 40051
intro 40052
intro 40053
mp 39339 5592 5592
intro 40055
intro 40056
mp 39341 5592 40057
intro 40058
dne 40059
mp 39339 40054 40060
intro 40061
mp 39310 5592 5592
intro 40063
intro 40064
mp 39341 5592 40065
intro 40066
dne 40067
mp 39310 40062 40068
intro 40069
mp 39342 40070 5592
mp 39441 5592 40071
intro 40072
gen 40073
mp 39344 5592 40074
intro 40075
dne 40076
mp 39414 5592 40077
intro 40078
gen 40079
mp 39347 39387 40080
intro 40081
dne 40082
intro 40083
mp 465 5592 5592
intro 40085
intro 40086
mp 1885 5592 40087
intro 40088
dne 40089
mp 465 40084 40090
intro 40091
mp 1884 5592 5592
intro 40093
intro 40094
mp 1885 5592 40095
intro 40096
dne 40097
mp 1884 40092 40098
intro 40099
mp 1886 5592 5592
intro 40101
intro 40102
mp 1888 5592 40103
intro 40104
dne 40105
mp 1886 40100 40106
intro 40107
mp 1888 5592 31764
intro 40109
dne 40110
mp 262 40108 40111
intro 40112
mp 1889 40113 5592
mp 39322 5592 40114
intro 40115
gen 40116
mp 1891 5592 40117
intro 40118
dne 40119
mp 39295 5592 40120
intro 40121
gen 40122
mp 1894 5592 40123
intro 40124
dne 40125
intro 40126
gen 40127
gen 40128
mp 1928 39268 40129
intro 40130
= 51 255
imp 40132 89
all 40133
imp 40134 89
imp 40135 89
imp 253 40136
imp 40137 89
= 51 274
imp 40139 89
all 40140
imp 40141 89
imp 40142 89
imp 272 40143
imp 40144 89
= 51 1740
imp 40146 89
all 40147
imp 40148 89
imp 40149 89
imp 1739 40150
imp 40151 89
imp 40145 40152
imp 266 40153
all 40154
all 40155
imp 40138 89
imp 40156 40157
imp 40158 89
imp 40159 89
imp 40138 40160
imp 40161 89
imp 40162 89
all 40163
imp 40164 89
spec 1879 51 5592
s 25276
= 247 40167
imp 40168 89
all 40169
imp 40170 89
* 1 40167
+ 40172 51
= 51 40173
imp 40174 89
all 40175
imp 40176 89
imp 40177 89
imp 40171 40178
imp 40179 89
* 183 51
s 40181
= 7 40182
imp 40183 89
all 40184
imp 40185 89
* 1 40182
+ 40187 5
= 51 40188
imp 40189 89
all 40190
imp 40191 89
imp 40192 89
imp 40186 40193
imp 40194 89
* 286 51
s 40196
= 1735 40197
imp 40198 89
all 40199
imp 40200 89
* 1 40197
+ 40202 1733
= 51 40203
imp 40204 89
all 40205
imp 40206 89
imp 40207 89
imp 40201 40208
imp 40209 89
imp 40195 40210
imp 266 40211
all 40212
all 40213
imp 40180 89
imp 40214 40215
imp 40216 89
imp 40217 89
imp 40180 40218
imp 40219 89
spec 40163 51 5592
+ 246 0
= 40222 40167
spec 40169 0 5592
= 40222 1
+ 51 51
= 1 40167
= 40167 1
= 1 40226
= 40226 1
+ 51 0
s 40231
= 40232 208
add0 51
law 40234
refl 40232
law 40236
subst 40233 40231 51 40235 40237
addS 51 0
law 40239
subst 40230 40232 246 40238 40240
refl 40226
law 40242
subst 40229 40226 246 40241 40243
= 40167 208
refl 40167
law 40246
subst 40245 25276 51 25288 40247
subst 40228 246 40226 40244 40248
subst 40227 40167 40226 40249 40247
+ 40226 0
add0 40226
law 40252
= 40222 19077
refl 40222
law 40255
subst 40254 246 40226 40244 40256
subst 40225 40251 40226 40253 40257
subst 40225 40226 40167 40250 40258
mp 40223 40224 40259
intro 40260
mp 40171 5592 40261
* 0 40167
+ 40263 51
= 51 40264
spec 40175 0 5592
= 1 40264
= 40264 1
+ 0 51
spec 3 51 5592
= 40264 4233
= 40263 1
* 0 40226
spec 49 40226 5592
= 40263 48
refl 40263
law 40276
subst 40275 40167 40226 40249 40277
subst 40272 40273 0 40274 40278
refl 40264
law 40280
subst 40271 40263 0 40279 40281
subst 40268 40269 51 40270 40282
subst 40267 40264 51 40283 40281
mp 40265 40266 40284
intro 40285
mp 40177 40262 40286
intro 40287
mp 40180 5592 40288
= 2 17
imp 40290 89
all 40291
imp 40292 89
= 360 0
imp 40294 89
all 40295
imp 40296 89
imp 112 12590
imp 40297 40298
spec 19676 0 19677
spec 40299 5 40300
mp 266 40301 5592
spec 112 5 5592
mp 40293 40302 40303
mp 19662 19663 40304
intro 40305
dne 40306
intro 40307
intro 40308
gen 40309
gen 40310
mp 40214 5592 40311
mp 40180 40312 40288
intro 40313
mp 40217 40289 40314
intro 40315
mp 40220 40221 40316
intro 40317
mp 40165 40166 40318
intro 40319
mp 1881 40131 40320
intro 40321
imp 870 206
= 17984 339
= 1586 5102
imp 40325 89
all 40326
imp 40327 89
+ 5107 282
= 17 40329
imp 40330 89
all 40331
imp 40332 89
imp 40333 89
imp 40328 40334
imp 40335 89
imp 40336 89
imp 5100 40337
imp 40338 89
imp 40339 89
imp 262 40340
imp 40341 89
imp 40342 89
all 40343
imp 40344 89
imp 40345 89
all 40346
imp 40347 89
imp 28968 1834
imp 40349 89
imp 40350 89
imp 40348 40351
imp 40352 89
imp 40353 89
imp 40324 40354
imp 40355 89
imp 40356 89
all 40357
imp 40358 89
imp 40359 89
all 40360
imp 40361 89
imp 40362 89
all 40363
imp 40364 89
imp 40365 89
all 40366
imp 40367 89
imp 4641 40368
imp 40369 89
imp 40323 40370
imp 40371 89
imp 40372 206
imp 870 40373
imp 19368 206
= 1726 430
imp 5410 1837
imp 40377 89
imp 40378 89
imp 40376 40379
imp 40380 89
imp 40381 89
all 40382
imp 40383 89
imp 40384 89
all 40385
imp 40386 89
imp 40387 89
all 40388
imp 40389 89
imp 40390 89
all 40391
imp 40392 89
imp 17978 40393
imp 40394 89
imp 40375 40395
imp 40396 89
imp 40397 206
imp 19368 40398
all 40399
spec 1862 17 5592
spec 40400 5 40401
spec 40374 1 40402
mp 1724 40403 5592
mp 1858 40404 5592
intro 40405
gen 40406
intro 40407
gen 40408
gen 40409
mp 1867 40322 40410
intro 40411
mp 1725 5592 5592
intro 40413
intro 40414
mp 1857 5592 40415
intro 40416
dne 40417
mp 1724 40418 5592
intro 40419
intro 40420
gen 40421
gen 40422
gen 40423
mp 1863 40412 40424
intro 40425
mp 1716 5592 16723
intro 40427
dne 40428
mp 1675 40429 5592
mp 206 5592 40430
intro 40431
imp 588 1687
imp 40433 89
imp 40434 89
all 40435
imp 40436 89
imp 1693 1946
imp 525 40438
imp 40439 89
imp 40437 40440
imp 40441 89
imp 40442 89
imp 1685 40443
imp 40444 89
imp 40445 89
imp 534 40446
imp 40447 89
imp 40448 89
all 40449
imp 40450 89
imp 40451 206
spec 1713 5 5592
spec 40452 1 40453
mp 1715 5592 5592
intro 40455
intro 40456
mp 1716 5592 40457
intro 40458
dne 40459
mp 1645 40460 5592
mp 1711 40454 40461
mp 206 5592 40462
intro 40463
mp 1675 40432 40464
intro 40465
dne 40466
intro 40467
gen 40468
gen 40469
mp 1720 40426 40470
intro 40471
imp 3437 1687
imp 40473 89
imp 40474 89
all 40475
imp 40476 89
imp 40477 40440
imp 40478 89
imp 40479 89
imp 6720 40480
imp 40481 89
imp 40482 89
imp 3425 40483
imp 40484 89
imp 40485 535
imp 1999 1687
imp 40487 89
imp 40488 89
all 40489
imp 40490 89
imp 1693 2007
imp 1529 40492
imp 40493 89
imp 40491 40494
imp 40495 89
imp 40496 89
imp 1685 40497
imp 40498 89
imp 40499 89
imp 3495 40500
imp 40501 89
imp 40502 423
all 40503
spec 1707 17 5592
spec 40504 5 40505
spec 40486 1 40506
mp 1704 40507 5592
mp 423 5592 40508
intro 40509
gen 40510
mp 1710 5592 40511
intro 40512
dne 40513
intro 40514
gen 40515
gen 40516
mp 1714 40472 40517
intro 40518
mp 327 5592 14437
intro 40520
mp 1695 5592 5592
intro 40522
intro 40523
mp 1697 5592 40524
intro 40525
dne 40526
mp 1695 40521 40527
intro 40528
mp 1692 5592 5592
intro 40530
intro 40531
mp 1697 5592 40532
intro 40533
dne 40534
mp 1692 40529 40535
intro 40536
mp 1698 5592 5592
intro 40538
intro 40539
mp 1700 5592 40540
intro 40541
dne 40542
mp 1698 40537 40543
intro 40544
mp 1685 5592 5592
intro 40546
intro 40547
mp 1700 5592 40548
intro 40549
dne 40550
mp 1685 40545 40551
intro 40552
mp 1701 5592 5592
intro 40554
intro 40555
mp 1703 5592 40556
intro 40557
dne 40558
mp 1701 40553 40559
intro 40560
mp 884 5592 5592
intro 40562
intro 40563
mp 1703 5592 40564
intro 40565
dne 40566
mp 884 40561 40567
intro 40568
mp 1704 40569 5592
intro 40570
gen 40571
gen 40572
gen 40573
mp 1708 40519 40574
intro 40575
intro 28227
gen 40577
intro 40578
gen 40579
gen 40580
mp 1684 40576 40581
intro 40582
imp 1534 89
imp 1999 1585
imp 4641 40585
imp 19397 40586
imp 1516 40587
imp 2165 40588
imp 5502 4936
imp 17978 40590
imp 19415 40591
imp 4894 40592
imp 2688 40593
all 40594
imp 5540 5544
imp 986 40596
imp 19434 40597
imp 4537 40598
imp 4771 40599
all 40600
all 40601
imp 5343 592
imp 986 40603
imp 19466 40604
imp 975 40605
imp 5131 40606
all 40607
all 40608
all 40609
spec 1616 142 5592
spec 40610 127 40611
spec 40602 17 40612
spec 40595 5 40613
spec 40589 1 40614
imp 10272 89
imp 40616 4749
spec 516 142 5592
spec 40617 51 40618
mp 40584 40619 5592
mp 1529 40615 40620
mp 975 40621 5592
mp 1607 40622 5592
mp 986 40623 5592
mp 1423 40624 5592
mp 592 5592 40625
intro 40626
imp 28332 751
spec 753 142 5592
spec 40628 1 40629
imp 1099 1554
all 40631
all 40632
imp 40633 30905
imp 40634 89
imp 40635 89
imp 262 40636
imp 40637 89
imp 40638 89
all 40639
imp 40640 89
imp 40641 89
all 40642
imp 40643 89
imp 5515 206
imp 2121 40645
imp 19825 206
imp 2706 40647
all 40648
spec 1623 142 5592
spec 40649 127 40650
spec 40646 17 40651
mp 1534 40652 5592
mp 1607 40653 5592
subst 136 17 0 40654 5592
mp 34365 34392 40655
subst 40644 5 0 40656 5592
mp 28297 40630 40657
subst 1631 1 51 40658 16185
subst 1585 51 1 40659 5592
mp 592 5592 40660
intro 40661
mp 40584 40627 40662
intro 40663
dne 40664
intro 40665
intro 40666
intro 40667
intro 40668
gen 40669
gen 40670
gen 40671
gen 40672
gen 40673
mp 1629 40583 40674
intro 40675
mp 422 5592 5592
intro 40677
intro 40678
mp 502 5592 40679
intro 40680
dne 40681
mp 421 40682 5592
intro 40683
intro 40684
gen 40685
gen 40686
gen 40687
mp 1624 40676 40688
intro 40689
spec 228 0 20216
mp 1335 40691 5592
mp 112 40692 6715
intro 40693
gen 40694
mp 1619 40690 40695
intro 40696
imp 123 1147
imp 2048 40698
all 40699
spec 140 5 5592
spec 40700 1 40701
spec 138 142 40702
imp 4412 4107
imp 40704 89
imp 40705 89
imp 262 40706
imp 40707 89
imp 40708 89
all 40709
imp 40710 89
imp 40711 89
all 40712
imp 40713 89
imp 2154 136
imp 40714 40715
imp 5384 40716
imp 4537 40717
imp 2728 3364
imp 40719 89
imp 40720 89
imp 262 40721
imp 40722 89
imp 40723 89
all 40724
imp 40725 89
imp 40726 89
all 40727
imp 40728 89
imp 4294 123
imp 40729 40730
imp 5894 40731
imp 5613 40732
all 40733
imp 33264 20023
imp 17836 40735
imp 5686 40736
all 40737
all 40738
spec 20046 17 20047
spec 40739 127 40740
spec 40734 5 40741
spec 40718 1 40742
mp 4894 40743 20054
mp 4641 40744 5592
mp 19871 40745 5592
mp 1581 40746 5592
mp 123 40703 40747
mp 1585 40748 5592
intro 40749
mp 1590 40750 20130
intro 40751
mp 1585 40752 20138
intro 40753
mp 1593 40754 20146
intro 40755
mp 1581 40756 20154
intro 40757
mp 1596 40758 5592
mp 17978 5592 40759
intro 40760
gen 40761
mp 1598 19835 40762
intro 40763
dne 40764
intro 40765
intro 40766
intro 40767
intro 40768
intro 40769
gen 40770
gen 40771
gen 40772
gen 40773
gen 40774
mp 1617 40697 40775
intro 40776
imp 2014 10152
imp 40778 89
imp 40779 89
imp 262 40780
imp 40781 89
imp 40782 89
all 40783
imp 40784 89
imp 40785 89
all 40786
imp 40787 89
imp 1581 1658
imp 40788 40789
imp 4976 40790
imp 2154 1370
imp 38220 40792
imp 6884 40793
all 40794
imp 28514 28957
imp 40796 89
imp 40797 89
imp 262 40798
imp 40799 89
imp 40800 89
all 40801
imp 40802 89
imp 40803 89
all 40804
imp 40805 89
imp 2941 1370
imp 40806 40807
imp 17771 40808
all 40809
all 40810
imp 4790 1493
imp 40812 89
imp 40813 89
imp 262 40814
imp 40815 89
imp 40816 89
all 40817
imp 40818 89
imp 40819 89
all 40820
imp 40821 89
imp 4837 1370
imp 40822 40823
imp 147 40824
all 40825
all 40826
all 40827
spec 1511 142 5592
spec 40828 127 40829
spec 40811 17 40830
spec 40795 5 40831
spec 40791 1 40832
mp 147 40833 5592
mp 1504 40834 5592
mp 588 40835 5592
mp 1370 16849 40836
imp 1581 338
mp 1516 19486 5592
spec 19485 17 40839
spec 40838 1 40840
mp 588 40841 5592
mp 338 28208 40842
mp 8350 40843 16879
intro 40844
mp 207 40837 40845
intro 40846
intro 40847
intro 40848
intro 40849
gen 40850
gen 40851
gen 40852
gen 40853
gen 40854
mp 1525 40777 40855
intro 40856
spec 37884 1 37885
imp 2143 10152
imp 40859 89
imp 40860 89
imp 262 40861
imp 40862 89
imp 40863 89
all 40864
imp 40865 89
imp 40866 89
all 40867
imp 40868 89
= 33227 2017
imp 40870 89
all 40871
imp 40872 89
+ 2022 33225
= 17 40874
imp 40875 89
all 40876
imp 40877 89
imp 40878 89
imp 40873 40879
imp 40880 89
imp 40881 89
imp 2143 40882
imp 40883 89
imp 40884 89
imp 262 40885
imp 40886 89
imp 40887 89
all 40888
imp 40889 89
imp 40890 89
all 40891
imp 40892 89
s 39027
+ 40894 1
= 40895 1789
imp 40896 89
all 40897
imp 40898 89
+ 1794 39027
= 17 40900
imp 40901 89
all 40902
imp 40903 89
imp 40904 89
imp 40899 40905
imp 40906 89
imp 40907 89
imp 4283 40908
imp 40909 89
imp 40910 89
imp 262 40911
imp 40912 89
imp 40913 89
all 40914
imp 40915 89
imp 40916 89
all 40917
imp 40918 89
imp 4294 36514
imp 40919 40920
imp 18103 28957
imp 40922 89
imp 40923 89
imp 262 40924
imp 40925 89
imp 40926 89
all 40927
imp 40928 89
imp 40929 89
all 40930
imp 40931 89
imp 26825 119
imp 40932 40933
all 40934
imp 17107 1392
imp 40936 89
imp 40937 89
imp 262 40938
imp 40939 89
imp 40940 89
all 40941
imp 40942 89
imp 40943 89
all 40944
imp 40945 89
imp 17118 119
imp 40946 40947
all 40948
all 40949
spec 1408 425 5592
spec 40950 142 40951
spec 40935 912 40952
spec 40921 17 40953
imp 1099 2725
all 40955
all 40956
= 40895 10206
imp 40958 89
all 40959
imp 40960 89
+ 10211 39027
= 17 40962
imp 40963 89
all 40964
imp 40965 89
imp 40966 89
imp 40961 40967
imp 40968 89
imp 40969 89
imp 40957 40970
imp 40971 89
imp 40972 89
imp 262 40973
imp 40974 89
imp 40975 89
all 40976
imp 40977 89
imp 40978 89
all 40979
imp 40980 89
= 184 10187
imp 40982 89
all 40983
imp 40984 89
imp 40985 2725
all 40986
all 40987
s 4550
+ 40989 1
+ 541 282
s 40991
* 40992 5
s 40993
= 40990 40994
imp 40995 89
all 40996
imp 40997 89
* 1 40994
+ 40999 4550
= 17 41000
imp 41001 89
all 41002
imp 41003 89
imp 41004 89
imp 40998 41005
imp 41006 89
imp 41007 89
imp 40988 41008
imp 41009 89
imp 41010 89
imp 262 41011
imp 41012 89
imp 41013 89
all 41014
imp 41015 89
imp 41016 89
all 41017
imp 41018 89
imp 2941 41019
imp 26687 4787
all 41021
all 41022
= 17870 26694
imp 41024 89
all 41025
imp 41026 89
+ 26699 17868
= 17 41028
imp 41029 89
all 41030
imp 41031 89
imp 41032 89
imp 41027 41033
imp 41034 89
imp 41035 89
imp 41023 41036
imp 41037 89
imp 41038 89
imp 262 41039
imp 41040 89
imp 41041 89
all 41042
imp 41043 89
imp 41044 89
all 41045
imp 41046 89
imp 5343 41047
all 41048
= 4937 1789
imp 41050 89
all 41051
imp 41052 89
+ 1794 425
= 17 41054
imp 41055 89
all 41056
imp 41057 89
imp 41058 89
imp 41053 41059
imp 41060 89
imp 41061 89
imp 3686 41062
imp 41063 89
imp 41064 89
imp 262 41065
imp 41066 89
imp 41067 89
all 41068
imp 41069 89
imp 41070 89
all 41071
imp 41072 89
imp 18063 5637
all 41074
all 41075
imp 41076 33280
imp 41077 89
imp 41078 89
imp 262 41079
imp 41080 89
imp 41081 89
all 41082
imp 41083 89
imp 41084 89
all 41085
imp 41086 89
imp 5743 41087
all 41088
all 41089
imp 28525 41090
spec 26742 282 26743
spec 41091 127 41092
mp 41073 41093 5592
spec 41049 5 41094
spec 41020 1 41095
mp 5502 41096 5592
subst 40981 1067 142 5592 41097
mp 40893 40954 41098
mp 40869 41099 5592
= 912 912
= 1941 2383
imp 41102 89
spec 41103 1 5592
mp 41101 41104 34189
intro 41105
subst 2006 912 17 41100 41106
mp 2409 5592 41107
intro 41108
gen 41109
mp 37876 40858 41110
intro 41111
dne 41112
mp 916 5592 41113
intro 41114
gen 41115
mp 146 5592 41116
intro 41117
dne 41118
intro 41119
intro 41120
intro 41121
gen 41122
gen 41123
gen 41124
gen 41125
gen 41126
mp 1512 40857 41127
intro 41128
imp 782 557
all 41130
all 41131
imp 41132 802
imp 41133 89
imp 41134 89
imp 262 41135
imp 41136 89
imp 41137 89
all 41138
imp 41139 89
imp 41140 89
all 41141
imp 41142 89
+ 430 778
= 184 41144
imp 41145 89
all 41146
imp 41147 89
imp 41148 557
all 41149
all 41150
+ 425 450
s 41152
* 41153 5
s 41154
= 1434 41155
imp 41156 89
all 41157
imp 41158 89
* 1 41155
+ 41160 1432
= 17 41161
imp 41162 89
all 41163
imp 41164 89
imp 41165 89
imp 41159 41166
imp 41167 89
imp 41168 89
imp 41151 41169
imp 41170 89
imp 41171 89
imp 262 41172
imp 41173 89
imp 41174 89
all 41175
imp 41176 89
imp 41177 89
all 41178
imp 41179 89
imp 41143 41180
all 41181
imp 1465 41182
all 41183
= 184 14329
imp 41185 89
all 41186
imp 41187 89
imp 41188 446
all 41189
all 41190
* 20450 5
s 41192
= 26618 41193
imp 41194 89
all 41195
imp 41196 89
* 1 41193
+ 41198 2476
= 17 41199
imp 41200 89
all 41201
imp 41202 89
imp 41203 89
imp 41197 41204
imp 41205 89
imp 41206 89
imp 41191 41207
imp 41208 89
imp 41209 89
imp 262 41210
imp 41211 89
imp 41212 89
all 41213
imp 41214 89
imp 41215 89
all 41216
imp 41217 89
imp 38622 41218
all 41219
ind 1465
+ 430 0
= 184 41222
imp 41223 89
all 41224
imp 41225 89
imp 41226 557
all 41227
all 41228
* 14328 5
s 41230
= 360 41231
imp 41232 89
all 41233
imp 41234 89
* 1 41231
+ 41236 127
= 17 41237
imp 41238 89
all 41239
imp 41240 89
imp 41241 89
imp 41235 41242
imp 41243 89
imp 41244 89
imp 41229 41245
imp 41246 89
imp 41247 89
imp 262 41248
imp 41249 89
imp 41250 89
all 41251
imp 41252 89
imp 41253 89
all 41254
imp 41255 89
= 1 69
imp 28297 751
spec 753 127 5592
spec 41258 1 41259
mp 38622 41260 5592
subst 1631 1 51 41261 16185
spec 53 5 5592
subst 34379 51 1 41262 41263
refl 59
law 41265
subst 41257 59 5 41264 41266
imp 1099 557
all 41268
all 41269
= 1586 10206
imp 41271 89
all 41272
imp 41273 89
+ 10211 282
= 17 41275
imp 41276 89
all 41277
imp 41278 89
imp 41279 89
imp 41274 41280
imp 41281 89
imp 41282 89
imp 41270 41283
imp 41284 89
imp 41285 89
imp 262 41286
imp 41287 89
imp 41288 89
all 41289
imp 41290 89
imp 41291 89
all 41292
imp 41293 89
= 1 20424
refl 20998
law 41296
subst 41295 20998 17 21047 41297
subst 41294 17 20998 41298 5592
subst 41256 5 59 41267 41299
intro 41300
gen 41301
mp 41220 41221 41302
= 5 19856
imp 41304 89
imp 1999 41305
imp 41306 89
imp 41307 89
all 41308
imp 31047 1554
all 41310
all 41311
imp 41312 31090
imp 41313 89
imp 41314 89
imp 262 41315
imp 41316 89
imp 41317 89
all 41318
imp 41319 89
imp 41320 89
all 41321
imp 41322 89
= 5 26116
imp 41324 89
imp 4423 41325
imp 41326 89
imp 41327 89
all 41328
imp 41329 89
imp 41323 41330
imp 782 2140
all 41332
all 41333
imp 41334 802
imp 41335 89
imp 41336 89
imp 262 41337
imp 41338 89
imp 41339 89
all 41340
imp 41341 89
imp 41342 89
all 41343
imp 41344 89
= 5 20787
imp 41346 89
imp 2941 41347
imp 41348 89
imp 41349 89
all 41350
imp 41351 89
imp 41345 41352
all 41353
spec 838 142 5592
spec 41354 5 41355
spec 41331 1 41356
mp 41143 41357 5592
+ 541 2015
= 184 41359
imp 41360 89
all 41361
imp 41362 89
imp 41363 1554
all 41364
all 41365
s 4899
+ 41367 1
+ 339 561
s 41369
* 41370 5
s 41371
= 41368 41372
imp 41373 89
all 41374
imp 41375 89
* 1 41372
+ 41377 4899
= 17 41378
imp 41379 89
all 41380
imp 41381 89
imp 41382 89
imp 41376 41383
imp 41384 89
imp 41385 89
imp 41366 41386
imp 41387 89
imp 41388 89
imp 262 41389
imp 41390 89
imp 41391 89
all 41392
imp 41393 89
imp 41394 89
all 41395
imp 41396 89
+ 1538 1787
= 184 41398
imp 41399 89
all 41400
imp 41401 89
imp 41402 2140
all 41403
all 41404
s 41144
* 41406 5
s 41407
= 360 41408
imp 41409 89
all 41410
imp 41411 89
* 1 41408
+ 41413 127
= 17 41414
imp 41415 89
all 41416
imp 41417 89
imp 41418 89
imp 41412 41419
imp 41420 89
imp 41421 89
imp 41405 41422
imp 41423 89
imp 41424 89
imp 262 41425
imp 41426 89
imp 41427 89
all 41428
imp 41429 89
imp 41430 89
all 41431
imp 41432 89
* 912 282
* 2383 425
= 41435 1
* 127 19856
* 142 721
= 41438 1941
subst 1639 5 19856 5592 6713
refl 41437
law 41441
subst 41439 19856 5 41440 41442
* 1 1249
= 1 41438
= 41438 1
* 828 282
spec 33354 282 33355
= 41435 26116
refl 41434
law 41450
subst 41449 912 828 33360 41451
= 1 41435
spec 30344 282 33370
subst 41453 41434 41437 41454 41451
subst 41446 41434 41447 41452 41455
subst 41446 41447 41444 41448 41456
subst 41445 41437 41444 41457 41442
subst 41436 41447 41444 41448 41452
subst 41436 41444 41437 41458 41459
subst 41436 41437 163 41443 41460
imp 1099 2140
all 41462
all 41463
* 39027 541
s 41465
+ 41466 1
= 41467 10206
imp 41468 89
all 41469
imp 41470 89
+ 10211 41465
= 17 41472
imp 41473 89
all 41474
imp 41475 89
imp 41476 89
imp 41471 41477
imp 41478 89
imp 41479 89
imp 41464 41480
imp 41481 89
imp 41482 89
imp 262 41483
imp 41484 89
imp 41485 89
all 41486
imp 41487 89
imp 41488 89
all 41489
imp 41490 89
+ 142 183
= 21576 1
+ 51 14942
+ 282 359
= 1 41495
= 41495 1
+ 142 20852
+ 282 20383
= 41499 1
+ 51 148
+ 51 1726
= 41502 334
refl 41501
law 41504
subst 41503 148 14942 28506 41505
spec 15642 17 15648
subst 41500 41501 41494 41506 41507
= 41495 1530
refl 41492
law 41510
subst 41509 183 20852 21057 41511
subst 41497 41498 41494 41508 41512
subst 41496 41492 41494 41513 41511
+ 14942 51
+ 15084 51
= 41516 1
+ 17 15795
spec 15590 142 15591
+ 17 15798
+ 127 15800
= 41521 128
refl 41520
law 41523
subst 41522 15798 15795 15803 41524
spec 15730 51 15731
subst 41517 41520 41518 41525 41526
subst 41517 41518 41494 41519 41527
s 14942
= 1 41516
+ 14942 0
s 41531
+ 15084 0
s 41533
= 41534 208
add0 14942
law 41536
refl 41532
law 41538
subst 41535 41531 14942 41537 41539
addS 14942 0
law 41541
subst 41517 41532 41529 41540 41542
refl 41515
law 41544
subst 41530 41515 41529 41543 41545
= 21576 208
refl 4497
law 41548
subst 41547 148 14942 28506 41549
subst 41493 41529 41515 41546 41550
subst 41493 41515 41494 41528 41551
subst 41493 41494 41492 41514 41552
imp 4033 1554
all 41554
all 41555
= 33227 4040
imp 41557 89
all 41558
imp 41559 89
+ 4045 33225
= 17 41561
imp 41562 89
all 41563
imp 41564 89
imp 41565 89
imp 41560 41566
imp 41567 89
imp 41568 89
imp 41556 41569
imp 41570 89
imp 41571 89
imp 262 41572
imp 41573 89
imp 41574 89
all 41575
imp 41576 89
imp 41577 89
all 41578
imp 41579 89
imp 26463 2140
all 41581
all 41582
imp 41583 26483
imp 41584 89
imp 41585 89
imp 262 41586
imp 41587 89
imp 41588 89
all 41589
imp 41590 89
imp 41591 89
all 41592
imp 41593 89
s 26459
= 184 41595
imp 41596 89
all 41597
imp 41598 89
imp 41599 2140
all 41600
all 41601
s 26467
* 41603 5
s 41604
= 20059 41605
imp 41606 89
all 41607
imp 41608 89
* 1 41605
+ 41610 20057
= 17 41611
imp 41612 89
all 41613
imp 41614 89
imp 41615 89
imp 41609 41616
imp 41617 89
imp 41618 89
imp 41602 41619
imp 41620 89
imp 41621 89
imp 262 41622
imp 41623 89
imp 41624 89
all 41625
imp 41626 89
imp 41627 89
all 41628
imp 41629 89
imp 41594 41630
spec 20116 148 20117
spec 41631 912 41632
= 40990 26469
imp 41634 89
all 41635
imp 41636 89
+ 26474 4550
= 17 41638
imp 41639 89
all 41640
imp 41641 89
imp 41642 89
imp 41637 41643
imp 41644 89
imp 41645 89
imp 41583 41646
imp 41647 89
imp 41648 89
imp 262 41649
imp 41650 89
imp 41651 89
all 41652
imp 41653 89
imp 41654 89
all 41655
imp 41656 89
imp 4423 41657
spec 41658 1 5592
mp 1999 41659 5592
mp 41580 41633 41660
subst 41491 4497 41492 41553 41661
subst 41433 41434 163 41461 41662
intro 41663
mp 41304 5592 5592
intro 41665
intro 41666
mp 41306 5592 41667
intro 41668
dne 41669
mp 41304 41664 41670
intro 41671
mp 1999 5592 5592
intro 41673
intro 41674
mp 41306 5592 41675
intro 41676
dne 41677
mp 1999 41672 41678
intro 41679
mp 41307 41680 5592
mp 41397 5592 41681
intro 41682
gen 41683
mp 41309 41358 41684
intro 41685
dne 41686
intro 41687
gen 41688
intro 41689
gen 41690
mp 41184 41303 41691
intro 41692
gen 41693
gen 41694
gen 41695
mp 1470 41129 41696
intro 41697
imp 31047 446
all 41699
all 41700
imp 41701 31066
imp 41702 89
imp 41703 89
imp 262 41704
imp 41705 89
imp 41706 89
all 41707
imp 41708 89
imp 41709 89
all 41710
imp 41711 89
imp 41701 31090
imp 41713 89
imp 41714 89
imp 262 41715
imp 41716 89
imp 41717 89
all 41718
imp 41719 89
imp 41720 89
all 41721
imp 41722 89
imp 41723 119
imp 41712 41724
all 41725
all 41726
imp 1407 41727
all 41728
imp 358 16670
imp 41730 89
imp 41731 89
imp 262 41732
imp 41733 89
imp 41734 89
all 41735
imp 41736 89
imp 41737 89
all 41738
imp 41739 89
imp 384 119
imp 41740 41741
all 41742
all 41743
ind 1407
imp 38622 751
spec 753 17 5592
spec 41746 1 41747
mp 384 41748 5592
subst 1631 1 51 41749 16185
spec 41746 5 41747
mp 41740 41751 5592
subst 2491 51 1 41750 41752
intro 41753
intro 41754
gen 41755
gen 41756
mp 41744 41745 41757
= 17 4026
imp 41759 89
imp 3437 41760
imp 41761 89
imp 41762 89
all 41763
imp 19875 557
all 41765
all 41766
imp 41767 22721
imp 41768 89
imp 41769 89
imp 262 41770
imp 41771 89
imp 41772 89
all 41773
imp 41774 89
imp 41775 89
all 41776
imp 41777 89
imp 2042 41305
imp 41779 89
imp 41780 89
all 41781
imp 41782 89
imp 41778 41783
imp 782 1554
all 41785
all 41786
imp 41787 802
imp 41788 89
imp 41789 89
imp 262 41790
imp 41791 89
imp 41792 89
all 41793
imp 41794 89
imp 41795 89
all 41796
imp 41797 89
imp 2199 41325
imp 41799 89
imp 41800 89
all 41801
imp 41802 89
imp 41798 41803
all 41804
spec 838 127 5592
spec 41805 17 41806
spec 41784 5 41807
mp 41712 41808 5592
= 17 19856
imp 41810 89
imp 2042 41811
imp 41812 89
imp 41813 89
all 41814
imp 41767 31156
imp 41816 89
imp 41817 89
imp 262 41818
imp 41819 89
imp 41820 89
all 41821
imp 41822 89
imp 41823 89
all 41824
imp 41825 89
imp 19913 1554
all 41827
all 41828
imp 41829 31183
imp 41830 89
imp 41831 89
imp 262 41832
imp 41833 89
imp 41834 89
all 41835
imp 41836 89
imp 41837 89
all 41838
imp 41839 89
imp 3697 41325
imp 41841 89
imp 41842 89
all 41843
imp 41844 89
imp 41840 41845
spec 41354 127 41355
spec 41846 5 41847
mp 41826 41848 5592
= 20698 1
mp 41810 5592 5592
intro 41851
intro 41852
mp 41812 5592 41853
intro 41854
dne 41855
subst 2266 17 19856 41856 18538
= 20698 26116
imp 2014 3364
imp 41859 89
imp 41860 89
imp 262 41861
imp 41862 89
imp 41863 89
all 41864
imp 41865 89
imp 41866 89
all 41867
imp 41868 89
imp 3686 3337
imp 41870 89
imp 41871 89
imp 262 41872
imp 41873 89
imp 41874 89
all 41875
imp 41876 89
imp 41877 89
all 41878
imp 41879 89
imp 3697 2491
imp 41880 41881
imp 28525 119
imp 40806 41883
all 41884
spec 41885 5 5592
spec 41882 1 41886
= 127 283
imp 41888 89
imp 41869 41889
mp 41869 5592 5592
intro 41891
intro 41892
mp 41890 5592 41893
intro 41894
dne 41895
mp 41869 41887 41896
mp 2042 5592 5592
intro 41898
intro 41899
mp 41812 5592 41900
intro 41901
dne 41902
mp 2042 41897 41903
subst 41858 5 1 41904 26578
subst 41850 19856 17 41857 41905
mp 41888 5592 5592
intro 41907
intro 41908
mp 41890 5592 41909
intro 41910
dne 41911
subst 7279 283 17 41906 41912
mp 19147 5592 41913
intro 41914
gen 41915
mp 41815 41849 41916
intro 41917
dne 41918
mp 37 5592 41919
intro 41920
gen 41921
mp 41764 41809 41922
intro 41923
dne 41924
intro 41925
intro 41926
gen 41927
gen 41928
intro 41929
gen 41930
mp 41729 41758 41931
gen 41932
mp 1409 41698 41933
intro 41934
imp 813 89
all 41936
imp 41937 89
imp 1377 41938
all 41939
imp 750 89
all 41941
imp 41942 89
ind 1377
spec 41941 51 5592
mp 317 41945 25818
intro 41946
mp 41943 41944 41947
imp 41723 89
all 41949
imp 41950 89
spec 41949 2063 5592
s 25580
+ 41953 1
= 41954 31052
imp 41955 89
all 41956
imp 41957 89
+ 31057 25580
= 17 41959
imp 41960 89
all 41961
imp 41962 89
imp 41963 89
imp 41958 41964
imp 41965 89
imp 41966 89
imp 41701 41967
imp 41968 89
imp 41969 89
imp 262 41970
imp 41971 89
imp 41972 89
all 41973
imp 41974 89
imp 41975 89
all 41976
imp 41977 89
imp 827 41978
s 20714
+ 41980 1
= 41981 788
imp 41982 89
all 41983
imp 41984 89
+ 793 20714
= 17 41986
imp 41987 89
all 41988
imp 41989 89
imp 41990 89
imp 41985 41991
imp 41992 89
imp 41993 89
imp 41132 41994
imp 41995 89
imp 41996 89
imp 262 41997
imp 41998 89
imp 41999 89
all 42000
imp 42001 89
imp 42002 89
all 42003
imp 42004 89
imp 1423 42005
all 42006
spec 1278 17 5592
spec 42007 5 42008
spec 41979 1 42009
mp 861 42010 5592
mp 1275 41952 42011
intro 42012
mp 41951 5592 42013
intro 42014
gen 42015
mp 1376 5592 42016
intro 42017
dne 42018
intro 42019
gen 42020
mp 41940 41948 42021
gen 42022
mp 1379 41935 42023
intro 42024
all 4462
imp 42026 89
= 128 163
imp 42028 89
all 42029
imp 42030 89
= 143 161
imp 42032 89
all 42033
imp 42034 89
imp 21199 1147
imp 42035 42036
spec 19629 70 19630
spec 42037 5 42038
= 143 2383
imp 42040 89
all 42041
imp 42042 89
imp 338 42043
spec 933 17 5592
spec 42044 1 42045
mp 338 42046 35237
mp 42031 42039 42047
imp 35684 21199
spec 125 70 5592
spec 42049 5 42050
mp 1367 42051 5592
mp 42027 42048 42052
intro 42053
= 163 912
subst 42055 1 0 5592 33922
subst 35684 18994 0 22847 42056
subst 2491 70 0 42057 35697
mp 423 5592 42058
intro 42059
mp 207 42054 42060
mp 132 5592 42061
intro 42062
gen 42063
mp 1369 5592 42064
intro 42065
dne 42066
intro 42067
intro 42068
gen 42069
gen 42070
mp 1374 42025 42071
intro 42072
imp 326 89
spec 213 1 5592
mp 207 42075 5592
imp 1423 601
imp 42077 89
imp 42078 89
all 42079
imp 42080 89
imp 529 42081
imp 525 42082
imp 42083 89
imp 4459 42084
imp 42085 89
imp 42086 89
imp 17021 42087
imp 42088 89
imp 42089 89
all 42090
imp 42091 89
= 360 721
imp 42093 89
all 42094
imp 42095 89
imp 42096 89
imp 481 42097
imp 42098 89
imp 42099 89
imp 4023 42100
imp 42101 89
imp 42102 89
all 42103
imp 42104 89
imp 417 42105
imp 1529 42106
imp 42107 89
imp 424 42108
imp 42109 89
imp 42110 89
imp 5002 42111
imp 42112 89
imp 42113 89
all 42114
imp 42115 89
= 1295 721
imp 42117 89
all 42118
imp 42119 89
imp 42120 89
imp 1293 42121
imp 42122 89
imp 42123 89
imp 4023 42124
imp 42125 89
imp 42126 89
all 42127
imp 42128 89
imp 1289 42129
imp 1529 42130
imp 42131 89
imp 1285 42132
imp 42133 89
imp 42134 89
imp 5002 42135
imp 42136 89
imp 42137 89
all 42138
imp 42139 89
spec 1321 17 5592
imp 18683 2445
spec 516 17 5592
spec 42142 51 42143
mp 38593 42144 5592
mp 413 42141 42145
spec 42140 1 42146
subst 42116 208 5 37049 42147
mp 42092 5592 42148
intro 42149
gen 42150
mp 211 42076 42151
intro 42152
dne 42153
mp 1364 5592 42154
intro 42155
spec 1362 0 5592
imp 38622 893
imp 42158 89
imp 42159 89
all 42160
imp 42161 89
imp 338 42162
imp 413 42163
imp 42164 89
imp 329 42165
imp 42166 89
imp 42167 89
imp 38611 42168
imp 42169 89
spec 1357 5 5592
subst 42170 0 1 16879 42171
mp 406 42157 42172
intro 42173
mp 1364 5592 42174
intro 42175
mp 207 42156 42176
intro 42177
dne 42178
mp 1364 5592 42179
intro 42180
imp 421 42170
spec 1360 5 5592
spec 42182 1 42183
mp 326 42184 5592
mp 406 42157 42185
intro 42186
mp 1364 5592 42187
intro 42188
mp 42074 42181 42189
intro 42190
dne 42191
gen 42192
gen 42193
mp 1366 42073 42194
intro 42195
mp 328 5592 19064
imp 136 1283
imp 413 42198
spec 26528 5 26529
spec 42199 51 42200
mp 333 42201 5592
mp 326 42202 5592
mp 26522 26523 42203
intro 42204
dne 42205
intro 42206
intro 42207
mp 400 35284 42208
intro 42209
mp 403 42197 42210
intro 42211
intro 42212
gen 42213
gen 42214
mp 1361 42196 42215
intro 42216
mp 1327 5592 19064
mp 1328 5592 19064
spec 196 0 5592
imp 16187 89
all 42221
imp 42222 89
imp 112 338
imp 1332 42224
spec 14497 0 14498
spec 42225 0 42226
mp 1332 42227 5592
spec 107 0 5592
mp 42223 42228 42229
mp 1332 42220 42230
intro 42231
dne 42232
intro 42233
intro 42234
mp 1351 42219 42235
intro 42236
mp 1354 42218 42237
intro 42238
gen 42239
mp 1358 42217 42240
intro 42241
= 26946 0
imp 42243 206
= 334 286
imp 42245 89
all 42246
imp 42247 89
= 8 1294
imp 42249 89
all 42250
imp 42251 89
s 1294
+ 42253 1
= 42254 482
imp 42255 89
all 42256
imp 42257 89
imp 42258 89
imp 42252 42259
imp 42260 89
imp 42261 89
imp 477 42262
imp 42263 89
imp 42264 89
all 42265
imp 42266 89
imp 42248 42267
imp 413 42268
imp 42269 89
imp 42244 42270
imp 42271 89
imp 42272 89
imp 422 42273
imp 42274 89
imp 42275 89
all 42276
imp 42277 89
imp 1319 42278
all 42279
imp 5049 206
= 334 51
imp 42282 89
all 42283
imp 42284 89
= 247 385
imp 42286 89
all 42287
imp 42288 89
imp 42289 89
imp 1326 42290
imp 42291 89
imp 42292 89
imp 861 42293
imp 42294 89
imp 42295 89
all 42296
imp 42297 89
imp 42285 42298
imp 333 42299
imp 42300 89
imp 42281 42301
imp 42302 89
imp 42303 89
imp 4667 42304
imp 42305 89
imp 42306 89
all 42307
imp 42308 89
ind 1319
imp 5049 327
= 247 1336
imp 42312 89
all 42313
imp 42314 89
imp 42315 89
imp 1326 42316
imp 42317 89
imp 42318 89
imp 750 42319
imp 42320 89
imp 42321 89
all 42322
imp 42323 89
imp 42285 42324
imp 1283 42325
imp 42326 89
imp 42311 42327
imp 42328 89
imp 42329 89
imp 1327 42330
imp 42331 89
spec 42307 0 5592
spec 408 1 5592
spec 407 51 42334
mp 1283 42335 5592
mp 42332 42333 42336
intro 42337
mp 42309 42310 42338
= 286 0
imp 42340 206
= 334 1294
imp 42342 89
all 42343
imp 42344 89
= 8 786
imp 42346 89
all 42347
imp 42348 89
s 786
+ 42350 1
= 42351 283
imp 42352 89
all 42353
imp 42354 89
imp 42355 89
imp 42349 42356
imp 42357 89
imp 42358 89
imp 1423 42359
imp 42360 89
imp 42361 89
all 42362
imp 42363 89
imp 42345 42364
imp 525 42365
imp 42366 89
imp 42341 42367
imp 42368 89
imp 42369 89
imp 17021 42370
imp 42371 89
imp 42372 89
all 42373
imp 42374 89
imp 38876 206
= 8 450
imp 42377 89
all 42378
imp 42379 89
+ 786 1
= 42381 283
imp 42382 89
all 42383
imp 42384 89
imp 42385 89
imp 42380 42386
imp 42387 89
imp 42388 89
imp 1423 42389
imp 42390 89
imp 42391 89
all 42392
imp 42393 89
imp 31297 42394
imp 525 42395
imp 42396 89
imp 42376 42397
imp 42398 89
imp 42399 89
imp 17021 42400
imp 42401 89
imp 42402 42394
imp 31297 42403
imp 525 42404
imp 42113 42105
imp 417 42406
imp 1529 42407
all 42408
spec 508 17 5592
spec 42409 6 42410
spec 42405 1 42411
mp 413 42412 5592
spec 513 5 5592
mp 1289 42413 42414
mp 1316 42415 5592
= 1294 0
imp 42417 206
= 334 786
imp 42419 89
all 42420
imp 42421 89
= 8 27395
imp 42423 89
all 42424
imp 42425 89
s 27395
+ 42427 1
= 42428 721
imp 42429 89
all 42430
imp 42431 89
imp 42432 89
imp 42426 42433
imp 42434 89
imp 42435 89
imp 4023 42436
imp 42437 89
imp 42438 89
all 42439
imp 42440 89
imp 42422 42441
imp 1529 42442
imp 42443 89
imp 42418 42444
imp 42445 89
imp 42446 89
imp 5002 42447
imp 42448 89
imp 42449 89
all 42450
imp 42451 89
imp 533 1284
imp 42340 1284
imp 31047 557
all 42455
all 42456
imp 42457 31090
imp 42458 89
imp 42459 89
imp 262 42460
imp 42461 89
imp 42462 89
all 42463
imp 42464 89
imp 42465 89
all 42466
imp 42467 89
imp 42468 42359
imp 42469 89
imp 42470 89
all 42471
imp 42472 89
imp 42345 42473
imp 525 42474
imp 42475 89
imp 42454 42476
imp 42477 89
imp 42478 89
imp 42453 42479
imp 42480 89
spec 42450 6 5592
imp 1534 38876
imp 206 38876
imp 19878 22721
imp 42485 89
imp 42486 89
imp 262 42487
imp 42488 89
imp 42489 89
all 42490
imp 42491 89
imp 42492 89
all 42493
imp 42494 89
= 184 721
imp 42496 89
all 42497
imp 42498 89
imp 42499 89
imp 219 42500
imp 42501 89
imp 42502 89
imp 42495 42503
imp 42504 89
imp 42505 89
all 42506
imp 42507 89
imp 338 42508
imp 1529 42509
imp 42510 89
imp 42484 42511
imp 42512 89
imp 42513 89
imp 42483 42514
imp 42515 89
+ 482 1
= 42517 1294
imp 42518 89
all 42519
imp 42520 89
+ 2594 1
= 42522 5
imp 42523 89
all 42524
imp 42525 89
= 8 2594
imp 42527 89
all 42528
imp 42529 89
= 482 1
imp 42530 42531
imp 42526 42532
spec 229 828 5592
spec 42533 286 42534
= 42351 5
imp 42536 89
all 42537
imp 42538 89
imp 42539 89
imp 42540 42349
spec 520 286 5592
spec 42541 828 42542
mp 42259 42543 5592
mp 42521 42535 42544
mp 1299 42545 5592
imp 782 446
all 42547
all 42548
= 41954 788
imp 42550 89
all 42551
imp 42552 89
+ 793 25580
= 17 42554
imp 42555 89
all 42556
imp 42557 89
imp 42558 89
imp 42553 42559
imp 42560 89
imp 42561 89
imp 42549 42562
imp 42563 89
imp 42564 89
imp 262 42565
imp 42566 89
imp 42567 89
all 42568
imp 42569 89
imp 42570 89
all 42571
imp 42572 89
imp 42468 42516
imp 1529 42574
= 184 340
imp 42576 89
all 42577
imp 42578 89
imp 42579 89
imp 219 42580
imp 42581 89
imp 42582 89
imp 2199 42583
imp 42584 89
imp 42585 89
all 42586
imp 42587 89
imp 338 42588
imp 2165 42589
imp 42590 89
imp 885 42591
imp 42592 89
imp 42593 89
imp 2184 42594
imp 42595 89
imp 4023 42596
imp 2165 42597
all 42598
spec 910 127 5592
spec 42599 6 42600
spec 42575 828 42601
mp 525 42602 5592
= 41981 31052
imp 42604 89
all 42605
imp 42606 89
+ 31057 20714
= 17 42608
imp 42609 89
all 42610
imp 42611 89
imp 42612 89
imp 42607 42613
imp 42614 89
imp 42615 89
imp 42457 42616
imp 42617 89
imp 42618 89
imp 262 42619
imp 42620 89
imp 42621 89
all 42622
imp 42623 89
imp 42624 89
all 42625
imp 42626 89
imp 588 42627
= 19881 788
imp 42629 89
all 42630
imp 42631 89
+ 793 19879
= 17 42633
imp 42634 89
all 42635
imp 42636 89
imp 42637 89
imp 42632 42638
imp 42639 89
imp 42640 89
imp 41787 42641
imp 42642 89
imp 42643 89
imp 262 42644
imp 42645 89
imp 42646 89
all 42647
imp 42648 89
imp 42649 89
all 42650
imp 42651 89
imp 4023 42652
all 42653
spec 1278 127 5592
spec 42654 5 42655
spec 42628 1 42656
mp 477 42657 5592
mp 42573 42603 42658
subst 42516 828 286 42546 42659
mp 42481 42482 42660
intro 42661
mp 42452 5592 42662
intro 42663
imp 42340 423
imp 588 42359
imp 42666 89
imp 42667 89
all 42668
imp 42669 89
imp 42345 42670
imp 525 42671
imp 42672 89
imp 42665 42673
imp 42674 89
imp 42675 89
imp 534 42676
imp 42677 89
spec 42450 5 5592
imp 42417 535
imp 1581 42436
imp 42681 89
imp 42682 89
all 42683
imp 42684 89
imp 42422 42685
imp 1529 42686
imp 42687 89
imp 42680 42688
imp 42689 89
imp 42690 89
imp 1535 42691
imp 42692 89
imp 42355 42693
imp 42349 42694
imp 588 42695
imp 42422 42696
imp 1529 42697
= 334 27395
imp 42699 89
all 42700
imp 42701 89
= 786 0
imp 42703 423
= 8 19882
imp 42705 89
all 42706
imp 42707 89
s 19882
+ 42709 1
= 42710 340
imp 42711 89
all 42712
imp 42713 89
imp 42714 89
imp 42708 42715
imp 42716 89
imp 42717 89
imp 2199 42718
imp 42719 89
imp 42720 89
all 42721
imp 42722 89
imp 42702 42723
imp 2165 42724
imp 42725 89
imp 42704 42726
imp 42727 89
imp 42728 89
imp 2184 42729
imp 42730 89
imp 42432 42731
imp 42426 42732
imp 4023 42733
imp 42702 42734
imp 2165 42735
all 42736
= 360 340
imp 42738 89
all 42739
imp 42740 89
= 593 431
imp 42742 89
all 42743
imp 42744 89
imp 42745 89
imp 592 42746
imp 42747 89
imp 42748 89
imp 2941 42749
imp 42750 89
imp 42751 89
all 42752
imp 42753 89
imp 529 42754
imp 2688 42755
imp 42756 89
imp 536 42757
imp 42758 89
imp 42759 89
imp 2927 42760
imp 42761 89
imp 42741 42762
imp 481 42763
imp 5502 42764
imp 529 42765
imp 2688 42766
all 42767
all 42768
spec 622 127 5592
spec 42769 286 42770
spec 42737 5 42771
spec 42698 1 42772
mp 525 42773 5592
spec 513 183 5592
mp 42345 42774 42775
mp 477 42776 5592
= 360 1294
imp 42778 89
all 42779
imp 42780 89
= 25 450
imp 42782 89
all 42783
imp 42784 89
imp 4621 123
imp 42785 42786
spec 140 1 5592
spec 139 183 42788
spec 42787 286 42789
mp 1293 42790 5592
spec 117 183 5592
mp 42781 42791 42792
mp 42252 42777 42793
mp 42258 42794 5592
mp 42678 42679 42795
intro 42796
mp 42452 5592 42797
intro 42798
mp 42259 42664 42799
intro 42800
dne 42801
intro 42802
mp 1299 5592 5592
intro 42804
intro 42805
mp 1301 5592 42806
intro 42807
dne 42808
mp 1299 42803 42809
intro 42810
mp 1293 5592 5592
intro 42812
intro 42813
mp 1301 5592 42814
intro 42815
dne 42816
mp 1293 42811 42817
intro 42818
mp 1302 5592 5592
intro 42820
intro 42821
mp 1304 5592 42822
intro 42823
dne 42824
mp 1302 42819 42825
intro 42826
mp 477 5592 5592
intro 42828
intro 42829
mp 1304 5592 42830
intro 42831
dne 42832
mp 477 42827 42833
intro 42834
mp 1305 42835 5592
mp 42452 5592 42836
intro 42837
gen 42838
mp 1307 42416 42839
intro 42840
dne 42841
mp 42375 5592 42842
intro 42843
gen 42844
mp 1318 5592 42845
intro 42846
dne 42847
intro 42848
gen 42849
mp 42280 42339 42850
intro 42851
gen 42852
mp 1322 42242 42853
intro 42854
s 4121
+ 42856 1
= 42857 31052
imp 42858 89
all 42859
imp 42860 89
+ 31057 4121
= 17 42862
imp 42863 89
all 42864
imp 42865 89
imp 42866 89
imp 42861 42867
imp 42868 89
imp 42869 89
imp 41701 42870
imp 42871 89
imp 42872 89
imp 262 42873
imp 42874 89
imp 42875 89
all 42876
imp 42877 89
imp 42878 89
all 42879
imp 42880 89
s 25828
+ 42882 1
= 42883 19884
imp 42884 89
all 42885
imp 42886 89
+ 19889 25828
= 17 42888
imp 42889 89
all 42890
imp 42891 89
imp 42892 89
imp 42887 42893
imp 42894 89
imp 42895 89
imp 41767 42896
imp 42897 89
imp 42898 89
imp 262 42899
imp 42900 89
imp 42901 89
all 42902
imp 42903 89
imp 42904 89
all 42905
imp 42906 89
imp 42895 39340
imp 42908 89
imp 42909 89
all 42910
imp 42911 89
imp 42912 89
all 42913
spec 39360 2599 39386
s 25853
+ 42916 1
= 42917 19922
imp 42918 89
all 42919
imp 42920 89
+ 19927 25853
= 17 42922
imp 42923 89
all 42924
imp 42925 89
imp 42926 89
imp 42921 42927
imp 42928 89
imp 42929 89
imp 41829 42930
imp 42931 89
imp 42932 89
imp 262 42933
imp 42934 89
imp 42935 89
all 42936
imp 42937 89
imp 42938 89
all 42939
imp 42940 89
imp 3733 2140
all 42942
all 42943
s 25987
+ 42945 1
= 42946 3739
imp 42947 89
all 42948
imp 42949 89
+ 3744 25987
= 17 42951
imp 42952 89
all 42953
imp 42954 89
imp 42955 89
imp 42950 42956
imp 42957 89
imp 42958 89
imp 42944 42959
imp 42960 89
imp 42961 89
imp 262 42962
imp 42963 89
imp 42964 89
all 42965
imp 42966 89
imp 42967 89
all 42968
imp 42969 89
= 282 1546
imp 42971 89
all 42972
imp 42973 89
imp 42974 89
imp 1545 42975
imp 42976 89
imp 31378 42977
imp 19913 42978
all 42979
all 42980
= 127 42922
imp 42982 89
all 42983
imp 42984 89
imp 42985 89
imp 42921 42986
imp 42987 89
imp 42988 89
imp 42981 42989
imp 42990 89
imp 42991 89
imp 39448 42992
imp 42993 89
imp 42994 89
all 42995
imp 42996 89
spec 42968 5 5592
spec 42995 1 5592
= 544 39520
imp 43000 89
all 43001
imp 43002 89
+ 39525 542
= 425 43004
imp 43005 89
all 43006
imp 43007 89
imp 43008 89
imp 43003 43009
imp 43010 89
spec 39574 26233 39578
mp 39538 43012 39587
= 1541 39544
imp 43014 89
all 43015
imp 43016 89
+ 39549 1539
= 339 43018
imp 43019 89
all 43020
imp 43021 89
imp 43022 89
imp 43017 43023
imp 43024 89
imp 39603 43025
imp 19215 43026
= 2127 39619
imp 43028 89
all 43029
imp 43030 89
+ 39624 2125
= 430 43032
imp 43033 89
all 43034
imp 43035 89
imp 43036 89
imp 43031 43037
imp 43038 89
imp 1191 43039
imp 1783 43040
all 43041
spec 43042 5 5592
spec 43027 1 43043
mp 1474 43044 5592
mp 39335 43045 39797
mp 43011 43013 43046
intro 43047
mp 1474 43048 39812
mp 556 5592 43049
intro 43050
* 17 1538
s 43052
+ 43053 1
= 43054 39820
imp 43055 89
all 43056
imp 43057 89
+ 39825 43052
= 282 43059
imp 43060 89
all 43061
imp 43062 89
imp 43063 89
imp 43058 43064
imp 43065 89
= 1541 39837
imp 43067 89
all 43068
imp 43069 89
+ 39842 1539
= 282 43071
imp 43072 89
all 43073
imp 43074 89
imp 43075 89
imp 43070 43076
imp 43077 89
subst 43078 425 1 40033 5592
subst 43066 339 5 39834 43079
mp 556 5592 43080
intro 43081
mp 39518 43051 43082
intro 43083
dne 43084
intro 43085
intro 43086
gen 43087
gen 43088
mp 41767 5592 43089
mp 42895 43090 5592
intro 43091
mp 42898 39516 43092
intro 43093
mp 42901 42999 43094
intro 43095
mp 42997 42998 43096
intro 43097
intro 43098
mp 42908 5592 40057
intro 43100
dne 43101
mp 39339 43099 43102
intro 43103
mp 42895 5592 5592
intro 43105
intro 43106
mp 42908 5592 43107
intro 43108
dne 43109
mp 42895 43104 43110
intro 43111
mp 42909 43112 5592
mp 42970 5592 43113
intro 43114
gen 43115
mp 42911 5592 43116
intro 43117
dne 43118
mp 42941 5592 43119
intro 43120
gen 43121
mp 42914 42915 43122
intro 43123
dne 43124
intro 43125
mp 851 5592 40087
intro 43127
dne 43128
mp 465 43126 43129
intro 43130
mp 850 5592 5592
intro 43132
intro 43133
mp 851 5592 43134
intro 43135
dne 43136
mp 850 43131 43137
intro 43138
mp 852 5592 5592
intro 43140
intro 43141
mp 854 5592 43142
intro 43143
dne 43144
mp 852 43139 43145
intro 43146
mp 854 5592 31764
intro 43148
dne 43149
mp 262 43147 43150
intro 43151
mp 855 43152 5592
mp 42907 5592 43153
intro 43154
gen 43155
mp 857 5592 43156
intro 43157
dne 43158
mp 42881 5592 43159
intro 43160
gen 43161
mp 860 5592 43162
intro 43163
dne 43164
intro 43165
gen 43166
gen 43167
gen 43168
mp 1279 42855 43169
intro 43170
s 25204
= 7 43172
imp 43173 89
all 43174
imp 43175 89
* 1 43172
+ 43177 5
= 430 43178
imp 43179 89
all 43180
imp 43181 89
imp 43182 89
imp 43176 43183
imp 43184 89
imp 43185 89
all 43186
imp 1223 89
all 43188
imp 43189 89
= 1538 274
imp 43191 89
all 43192
imp 43193 89
imp 43194 89
imp 272 43195
imp 43196 89
imp 43197 89
all 43198
imp 43199 89
all 43200
spec 776 425 5592
spec 43201 282 43202
spec 43190 5 43203
= 184 43172
imp 43205 89
all 43206
imp 43207 89
+ 43177 17
= 430 43209
imp 43210 89
all 43211
imp 43212 89
imp 43213 89
imp 43208 43214
imp 43215 89
* 450 430
s 43217
= 7 43218
imp 43219 89
all 43220
imp 43221 89
* 1 43218
+ 43223 5
= 541 43224
imp 43225 89
all 43226
imp 43227 89
imp 43228 89
imp 43222 43229
imp 43230 89
* 450 425
s 43232
= 184 43233
imp 43234 89
all 43235
imp 43236 89
* 1 43233
+ 43238 17
= 339 43239
imp 43240 89
all 43241
imp 43242 89
imp 43243 89
imp 43237 43244
imp 43245 89
= 7 43233
imp 43247 89
all 43248
imp 43249 89
+ 43238 5
= 339 43251
imp 43252 89
all 43253
imp 43254 89
imp 43255 89
imp 43250 43256
imp 43257 89
imp 43258 119
imp 43246 43259
* 561 339
s 43261
= 184 43262
imp 43263 89
all 43264
imp 43265 89
* 1 43262
+ 43267 17
= 430 43268
imp 43269 89
all 43270
imp 43271 89
imp 43272 89
imp 43266 43273
imp 43274 89
= 7 43262
imp 43276 89
all 43277
imp 43278 89
+ 43267 5
= 430 43280
imp 43281 89
all 43282
imp 43283 89
imp 43284 89
imp 43279 43285
imp 43286 89
imp 43287 119
imp 43275 43288
all 43289
* 359 430
s 43291
= 184 43292
imp 43293 89
all 43294
imp 43295 89
* 1 43292
+ 43297 17
= 541 43298
imp 43299 89
all 43300
imp 43301 89
imp 43302 89
imp 43296 43303
imp 43304 89
= 7 43292
imp 43306 89
all 43307
imp 43308 89
+ 43297 5
= 541 43310
imp 43311 89
all 43312
imp 43313 89
imp 43314 89
imp 43309 43315
imp 43316 89
imp 43317 119
imp 43305 43318
all 43319
all 43320
= 1538 694
imp 43322 89
all 43323
imp 43324 89
imp 43325 89
imp 692 43326
imp 43327 89
= 1538 706
imp 43329 89
all 43330
imp 43331 89
imp 43332 89
imp 705 43333
imp 43334 89
imp 43335 119
imp 43328 43336
all 43337
all 43338
all 43339
spec 719 282 5592
spec 43340 142 43341
spec 43321 17 43342
spec 43290 1 43343
spec 43260 5 43344
= 593 282
imp 43346 89
all 43347
imp 43348 89
imp 43231 43258
imp 43349 43350
imp 429 39665
all 43352
spec 43353 17 5592
spec 43351 1 43354
mp 19667 43355 5592
mp 43185 43356 5592
mp 31496 43345 43357
mp 31660 43358 5592
subst 43231 1 5 43359 5592
mp 43216 5592 43360
intro 43361
gen 43362
mp 43187 43204 43363
intro 43364
dne 43365
intro 43366
intro 43367
intro 43368
gen 43369
gen 43370
gen 43371
gen 43372
gen 43373
gen 43374
gen 43375
mp 1248 43171 43376
intro 43377
imp 592 938
imp 338 43379
all 43380
+ 10879 1
= 43382 5
imp 43383 89
all 43384
imp 43385 89
imp 43386 89
imp 43381 43387
imp 43388 89
imp 43389 89
imp 338 43390
imp 43391 89
imp 43392 89
all 43393
+ 17984 1
= 43395 5
imp 43396 89
all 43397
imp 43398 89
imp 43399 89
imp 941 43400
imp 43401 89
imp 43402 89
imp 338 43403
imp 43404 89
imp 43405 89
all 43406
imp 43407 89
spec 951 128 5592
spec 43408 5 43409
imp 1223 281
imp 540 43411
all 43412
all 43413
imp 43414 89
imp 1391 43415
imp 43416 89
imp 43417 89
all 43418
imp 43419 89
imp 43420 89
all 43421
imp 43422 89
imp 1191 1162
imp 429 43424
all 43425
all 43426
imp 43427 89
all 43428
imp 1585 938
imp 338 43430
all 43431
imp 1223 1162
imp 540 43433
all 43434
all 43435
imp 43436 89
all 43437
imp 43438 89
imp 10272 43439
imp 43432 43440
imp 338 43441
imp 39664 1162
imp 1099 43443
all 43444
all 43445
imp 43446 89
all 43447
imp 43448 89
imp 20326 43449
imp 941 43450
imp 338 43451
all 43452
= 1728 1107
imp 43454 89
all 43455
imp 43456 89
imp 43457 89
imp 1105 43458
imp 43459 89
imp 43460 1162
imp 1099 43461
all 43462
all 43463
imp 43464 89
all 43465
imp 43466 89
imp 13304 43467
imp 941 43468
imp 338 43469
all 43470
all 43471
spec 1175 142 5592
spec 43472 127 43473
spec 43453 17 43474
spec 43442 1 43475
mp 338 43476 5592
mp 43381 43477 5592
= 1530 10879
imp 43479 89
all 43480
imp 43481 89
= 2117 17984
imp 43483 89
all 43484
imp 43485 89
imp 43399 10272
imp 43486 43487
imp 123 20326
imp 37253 43489
all 43490
spec 140 142 5592
spec 43491 15671 43492
spec 43488 1 43493
= 15671 15671
spec 43480 5 5592
refl 15671
law 43497
mp 43495 43496 43498
intro 43499
mp 43482 43494 43500
mp 43386 43501 5592
mp 6866 43478 43502
imp 39664 281
imp 1474 43504
all 43505
all 43506
imp 43507 89
imp 4106 43508
imp 43509 89
imp 43510 89
all 43511
imp 43512 89
imp 43513 89
all 43514
imp 43515 89
= 593 39226
imp 43517 89
all 43518
imp 43519 89
* 1 39226
+ 43521 142
= 5 43522
imp 43523 89
all 43524
imp 43525 89
imp 43526 89
imp 43520 43527
imp 43528 89
= 142 39328
imp 43530 89
all 43531
imp 43532 89
imp 43533 89
imp 39326 43534
imp 43535 89
= 127 39328
imp 43537 89
all 43538
imp 43539 89
imp 43540 89
imp 39326 43541
imp 43542 89
imp 43536 43543
imp 540 43544
all 43545
all 43546
imp 43547 89
imp 43529 43548
imp 43549 89
imp 43550 89
all 43551
imp 1585 1023
imp 338 43553
all 43554
imp 4936 1085
imp 338 43556
all 43557
* 778 142
s 43559
= 184 43560
imp 43561 89
all 43562
imp 43563 89
* 1 43560
+ 43565 17
= 5 43566
imp 43567 89
all 43568
imp 43569 89
imp 43570 89
imp 43564 43571
imp 43572 89
= 282 1107
imp 43574 89
all 43575
imp 43576 89
imp 43577 89
imp 1105 43578
imp 43579 89
imp 43580 1121
imp 1474 43581
all 43582
all 43583
imp 43584 89
imp 43573 43585
imp 43586 89
imp 43587 89
all 43588
imp 43589 89
imp 481 43590
imp 43558 43591
imp 529 43592
imp 481 979
imp 338 43594
all 43595
= 5 31653
imp 43597 89
all 43598
imp 43599 89
imp 43600 89
imp 31652 43601
imp 43602 89
= 425 1184
imp 43604 89
all 43605
imp 43606 89
imp 43607 89
imp 1182 43608
imp 43609 89
= 127 1184
imp 43611 89
all 43612
imp 43613 89
imp 43614 89
imp 1182 43615
imp 43616 89
imp 43610 43617
imp 1099 43618
all 43619
all 43620
imp 43621 89
imp 43603 43622
imp 43623 89
imp 43624 89
all 43625
imp 43626 89
imp 592 43627
imp 43596 43628
imp 975 43629
all 43630
spec 1137 1 5592
spec 1136 5 43632
spec 43631 127 43633
spec 43593 17 43634
mp 417 43635 5592
mp 43555 43636 5592
= 43395 17
imp 43638 89
all 43639
imp 43640 89
= 128 17984
imp 43642 89
all 43643
imp 43644 89
= 143 17762
imp 43646 89
all 43647
imp 43648 89
= 17763 5
imp 43650 89
all 43651
imp 43652 89
imp 43653 1147
imp 43649 43654
spec 19629 10879 19630
spec 43655 5 43656
= 25876 10879
spec 43643 282 5592
spec 7318 282 7319
mp 43658 43659 43660
intro 43661
mp 43645 43657 43662
mp 43641 43663 5592
mp 132 43637 43664
imp 39687 281
imp 2011 43666
all 43667
all 43668
imp 43669 89
imp 26080 43670
imp 43671 89
imp 43672 89
all 43673
imp 43674 89
imp 43675 89
all 43676
imp 43677 89
spec 43676 1 5592
imp 1223 43543
imp 540 43680
all 43681
all 43682
imp 43683 89
imp 43529 43684
imp 43685 89
spec 43511 17 5592
mp 43529 5592 5592
= 282 39596
imp 43689 89
all 43690
imp 43691 89
imp 43692 89
imp 39594 43693
imp 43694 89
= 142 39596
imp 43696 89
all 43697
imp 43698 89
imp 43699 89
imp 39594 43700
imp 43701 89
imp 43695 43702
imp 19195 43703
= 282 1184
imp 43705 89
all 43706
imp 43707 89
imp 43708 89
imp 1182 43709
imp 43710 89
imp 43610 43711
imp 2011 43712
all 43713
spec 43714 5 5592
spec 43704 1 43715
mp 540 43716 5592
* 359 541
s 43718
= 7 43719
imp 43720 89
all 43721
imp 43722 89
* 1 43719
+ 43724 5
= 1538 43725
imp 43726 89
all 43727
imp 43728 89
imp 43729 89
imp 43723 43730
imp 43731 89
imp 43732 43695
imp 19195 43733
imp 39687 43610
imp 2011 43735
all 43736
spec 43737 5 5592
spec 43734 1 43738
mp 540 43739 5592
mp 1223 43740 5592
mp 43536 43717 43741
intro 43742
intro 43743
gen 43744
gen 43745
mp 43683 43688 43746
intro 43747
mp 43686 43687 43748
intro 43749
mp 43513 43679 43750
intro 43751
intro 43752
mp 43547 5592 5592
intro 43754
intro 43755
mp 43549 5592 43756
intro 43757
dne 43758
mp 43547 43753 43759
intro 43760
intro 43688
intro 43762
mp 43549 5592 43763
intro 43764
dne 43765
mp 43529 43761 43766
intro 43767
mp 43550 43768 5592
mp 43678 5592 43769
intro 43770
gen 43771
mp 43552 43665 43772
intro 43773
dne 43774
mp 43516 5592 43775
intro 43776
gen 43777
mp 43429 43503 43778
intro 43779
dne 43780
intro 43781
mp 43386 5592 5592
intro 43783
intro 43784
mp 43388 5592 43785
intro 43786
dne 43787
mp 43386 43782 43788
intro 43789
mp 43381 5592 5592
intro 43791
intro 43792
mp 43388 5592 43793
intro 43794
dne 43795
mp 43381 43790 43796
intro 43797
mp 43389 5592 5592
intro 43799
intro 43800
mp 43391 5592 43801
intro 43802
dne 43803
mp 43389 43798 43804
intro 43805
mp 338 5592 5592
intro 43807
intro 43808
mp 43391 5592 43809
intro 43810
dne 43811
mp 338 43806 43812
intro 43813
mp 43392 43814 5592
mp 43423 5592 43815
intro 43816
gen 43817
mp 43394 43410 43818
intro 43819
dne 43820
gen 43821
gen 43822
gen 43823
gen 43824
mp 1208 43378 43825
intro 43826
imp 1191 43543
imp 2533 43828
all 43829
all 43830
imp 43831 89
all 43832
imp 43833 89
imp 481 43834
all 43835
spec 43835 5 5592
mp 34329 43837 34347
intro 43838
= 184 450
imp 43840 89
all 43841
imp 43842 89
imp 43843 43828
all 43844
all 43845
imp 43846 89
all 43847
imp 43848 89
imp 1030 43849
imp 43835 43850
all 43851
imp 266 1163
all 43853
all 43854
imp 43855 89
all 43856
imp 43857 89
imp 40293 43858
ind 43835
= 0 274
imp 43861 89
all 43862
imp 43863 89
imp 43864 89
imp 272 43865
imp 43866 89
imp 39335 43867
imp 266 43868
all 43869
all 43870
spec 43856 0 5592
mp 43871 43872 40311
intro 43873
intro 43874
mp 43859 43860 43875
mp 481 5592 5592
= 184 561
imp 43878 89
all 43879
imp 43880 89
imp 1223 1121
imp 43881 43882
all 43883
all 43884
imp 43885 89
all 43886
imp 43887 89
imp 39603 89
all 43889
imp 1191 89
all 43891
imp 43892 89
= 541 274
imp 43894 89
all 43895
imp 43896 89
imp 43897 89
imp 272 43898
imp 43899 89
imp 43900 89
all 43901
imp 43902 89
all 43903
spec 776 282 5592
spec 43904 142 43905
spec 43893 5 43906
imp 39664 43617
imp 782 43908
all 43909
all 43910
imp 43911 89
all 43912
imp 43913 89
* 450 282
s 43915
= 184 43916
imp 43917 89
all 43918
imp 43919 89
* 1 43916
+ 43921 17
= 5 43922
imp 43923 89
all 43924
imp 43925 89
imp 43926 89
imp 43920 43927
imp 43928 89
imp 43711 43617
imp 429 43930
all 43931
all 43932
imp 43933 89
imp 43929 43934
imp 43935 89
imp 43936 89
all 43937
imp 1585 2584
imp 338 43939
all 43940
* 561 425
s 43942
= 184 43943
imp 43944 89
all 43945
imp 43946 89
* 1 43943
+ 43948 17
= 5 43949
imp 43950 89
all 43951
imp 43952 89
imp 43953 89
imp 43947 43954
imp 43955 89
= 425 1216
imp 43957 89
all 43958
imp 43959 89
imp 43960 89
imp 1214 43961
imp 43962 89
= 127 1216
imp 43964 89
all 43965
imp 43966 89
imp 43967 89
imp 1214 43968
imp 43969 89
imp 43963 43970
imp 540 43971
all 43972
all 43973
imp 43974 89
imp 43956 43975
imp 43976 89
imp 43977 89
all 43978
imp 43979 89
imp 1585 43980
imp 43941 43981
imp 1516 43982
imp 481 2974
imp 338 43984
all 43985
= 5 43209
imp 43987 89
all 43988
imp 43989 89
imp 43990 89
imp 43208 43991
imp 43992 89
= 339 39657
imp 43994 89
all 43995
imp 43996 89
imp 43997 89
imp 39655 43998
imp 43999 89
= 127 39657
imp 44001 89
all 44002
imp 44003 89
imp 44004 89
imp 39655 44005
imp 44006 89
imp 44000 44007
imp 1099 44008
all 44009
all 44010
imp 44011 89
imp 43993 44012
imp 44013 89
imp 44014 89
all 44015
imp 44016 89
imp 4936 44017
imp 43986 44018
imp 4894 44019
all 44020
= 430 1107
imp 44022 89
all 44023
imp 44024 89
imp 44025 89
imp 1105 44026
imp 44027 89
imp 44028 1121
imp 1099 44029
all 44030
all 44031
imp 44032 89
imp 1095 44033
imp 44034 89
imp 44035 89
all 44036
imp 44037 89
imp 481 44038
imp 1088 44039
imp 529 44040
all 44041
all 44042
spec 1137 5 5592
spec 44043 127 44044
spec 44021 17 44045
spec 43983 1 44046
mp 975 44047 5592
imp 5544 2584
imp 338 44049
spec 44050 1 5592
mp 338 44051 5592
= 143 425
imp 44053 89
all 44054
imp 44055 89
imp 6866 123
imp 17978 44057
spec 139 127 42788
spec 44058 282 44059
mp 592 44060 5592
mp 44056 44061 5592
mp 4936 44052 44062
intro 44063
intro 44064
gen 44065
mp 982 44048 44066
= 2702 142
imp 44068 89
all 44069
imp 44070 89
imp 13304 123
imp 39804 44072
spec 139 425 42788
spec 44073 127 44074
* 450 339
s 44076
= 7 44077
imp 44078 89
all 44079
imp 44080 89
* 1 44077
+ 44082 5
= 430 44083
imp 44084 89
all 44085
imp 44086 89
imp 44087 89
imp 44081 44088
imp 44089 89
imp 44090 4841
imp 1223 5655
all 44092
imp 43197 5707
all 44094
all 44095
spec 1142 425 5592
spec 44096 282 44097
spec 44093 17 44098
spec 44091 1 44099
mp 39603 44100 5592
mp 5544 44075 44101
mp 44071 44102 5592
mp 592 44067 44103
imp 39687 43970
imp 31047 44105
all 44106
all 44107
imp 44108 89
all 44109
imp 44110 89
spec 44109 1 5592
imp 22540 89
= 360 339
imp 44114 89
all 44115
imp 44116 89
= 425 43310
imp 44118 89
all 44119
imp 44120 89
imp 44121 89
imp 43309 44122
imp 44123 89
= 142 43310
imp 44125 89
all 44126
imp 44127 89
imp 44128 89
imp 43309 44129
imp 44130 89
imp 44124 44131
imp 44117 44132
= 282 39657
imp 44134 89
all 44135
imp 44136 89
imp 44137 89
imp 39655 44138
imp 44139 89
imp 44000 44140
imp 1474 44141
all 44142
spec 44143 5 5592
spec 44133 1 44144
mp 429 44145 5592
* 359 1538
s 44147
= 7 44148
imp 44149 89
all 44150
imp 44151 89
* 1 44148
+ 44153 5
= 1728 44154
imp 44155 89
all 44156
imp 44157 89
imp 44158 89
imp 44152 44159
imp 44160 89
imp 44161 44124
imp 44117 44162
imp 39711 44000
imp 1474 44164
all 44165
spec 44166 5 5592
spec 44163 1 44167
mp 429 44168 5592
mp 39664 44169 5592
mp 43711 44146 44170
intro 44171
spec 39806 282 39807
spec 16591 282 16592
mp 782 44174 5592
mp 4873 44173 44175
mp 44113 44176 5592
mp 429 44172 44177
mp 43617 5592 44178
intro 44179
* 6 430
s 44181
= 184 44182
imp 44183 89
all 44184
imp 44185 89
* 1 44182
+ 44187 17
= 142 44188
imp 44189 89
all 44190
imp 44191 89
imp 44192 89
imp 44186 44193
imp 44194 89
subst 1639 5 282 5592 6713
* 778 541
s 44197
= 7 44198
imp 44199 89
all 44200
imp 44201 89
* 1 44198
+ 44203 5
= 1538 44204
imp 44205 89
all 44206
imp 44207 89
imp 44208 89
imp 44202 44209
imp 44210 89
* 2015 430
s 44212
= 7 44213
imp 44214 89
all 44215
imp 44216 89
* 1 44213
+ 44218 5
= 142 44219
imp 44220 89
all 44221
imp 44222 89
imp 44223 89
imp 44217 44224
imp 44225 89
= 593 44198
imp 44227 89
all 44228
imp 44229 89
+ 44203 142
= 1538 44231
imp 44232 89
all 44233
imp 44234 89
imp 44235 89
imp 44230 44236
imp 44237 89
* 2015 1538
s 44239
= 1586 44240
imp 44241 89
all 44242
imp 44243 89
* 1 44240
+ 44245 282
= 1728 44246
imp 44247 89
all 44248
imp 44249 89
imp 44250 89
imp 44244 44251
imp 44252 89
= 7 44240
imp 44254 89
all 44255
imp 44256 89
+ 44245 5
= 1728 44258
imp 44259 89
all 44260
imp 44261 89
imp 44262 89
imp 44257 44263
imp 44264 89
imp 44265 7279
imp 44253 44266
* 1787 1728
s 44268
= 184 44269
imp 44270 89
all 44271
imp 44272 89
* 1 44269
+ 44274 17
= 2709 44275
imp 44276 89
all 44277
imp 44278 89
imp 44279 89
imp 44273 44280
imp 44281 89
= 7 44269
imp 44283 89
all 44284
imp 44285 89
+ 44274 5
= 2709 44287
imp 44288 89
all 44289
imp 44290 89
imp 44291 89
imp 44286 44292
imp 44293 89
imp 44294 119
imp 44282 44295
all 44296
* 359 2709
s 44298
= 184 44299
imp 44300 89
all 44301
imp 44302 89
* 1 44299
+ 44304 17
= 3097 44305
imp 44306 89
all 44307
imp 44308 89
imp 44309 89
imp 44303 44310
imp 44311 89
= 7 44299
imp 44313 89
all 44314
imp 44315 89
+ 44304 5
= 3097 44317
imp 44318 89
all 44319
imp 44320 89
imp 44321 89
imp 44316 44322
imp 44323 89
imp 44324 119
imp 44312 44325
all 44326
all 44327
= 3126 694
imp 44329 89
all 44330
imp 44331 89
imp 44332 89
imp 692 44333
imp 44334 89
= 3126 706
imp 44336 89
all 44337
imp 44338 89
imp 44339 89
imp 705 44340
imp 44341 89
imp 44342 119
imp 44335 44343
all 44344
all 44345
all 44346
spec 719 541 5592
spec 44347 430 44348
spec 44328 282 44349
spec 44297 127 44350
spec 44267 1 44351
mp 44238 44352 5592
mp 44211 44353 5592
subst 44226 127 1 44354 5592
intro 44355
* 6 1538
s 44357
= 184 44358
imp 44359 89
all 44360
imp 44361 89
* 1 44358
+ 44363 17
= 1728 44364
imp 44365 89
all 44366
imp 44367 89
imp 44368 89
imp 44362 44369
imp 44370 89
subst 2975 282 5 44196 9186
subst 44371 5 282 44372 5592
mp 44211 44356 44373
subst 44195 282 5 44196 44374
mp 43617 5592 44375
intro 44376
mp 44113 44180 44377
intro 44378
dne 44379
intro 44380
intro 44381
gen 44382
gen 44383
mp 43911 44112 44384
intro 44385
intro 44386
mp 43933 5592 5592
intro 44388
intro 44389
mp 43935 5592 44390
intro 44391
dne 44392
mp 43933 44387 44393
intro 44394
mp 43929 5592 5592
intro 44396
intro 44397
mp 43935 5592 44398
intro 44399
dne 44400
mp 43929 44395 44401
intro 44402
mp 43936 44403 5592
mp 44111 5592 44404
intro 44405
gen 44406
mp 43938 44104 44407
intro 44408
dne 44409
mp 43914 5592 44410
intro 44411
gen 44412
mp 43890 43907 44413
intro 44414
dne 44415
mp 43888 5592 44416
intro 44417
gen 44418
mp 43833 43877 44419
intro 44420
dne 44421
intro 44422
= 25 183
imp 44424 89
all 44425
imp 44426 89
imp 201 123
imp 44427 44428
spec 139 208 42788
spec 44429 17 44430
spec 117 1 5592
mp 117 44431 44432
mp 1030 44433 5592
mp 481 44423 44434
intro 44435
intro 44436
gen 44437
mp 43852 43876 44438
mp 43836 43839 44439
intro 44440
intro 44441
intro 44442
gen 44443
gen 44444
gen 44445
gen 44446
mp 1176 43827 44447
intro 44448
mp 278 5592 5592
intro 44450
intro 44451
mp 280 5592 44452
intro 44453
dne 44454
+ 5 273
= 44456 142
spec 17976 273 5592
* 5 688
+ 17 44459
= 44460 1
subst 3675 142 274 5592 8702
spec 16939 273 16940
subst 44461 274 142 44462 44463
mp 44457 44458 44464
intro 44465
mp 17978 5592 44466
intro 44467
gen 44468
mp 277 44455 44469
intro 44470
dne 44471
intro 44472
gen 44473
gen 44474
gen 44475
gen 44476
mp 1143 44449 44477
intro 44478
s 35097
* 44480 1
* 43916 17
s 44482
= 44481 44483
imp 44484 89
all 44485
imp 44486 89
imp 2445 44487
all 44488
imp 44489 89
all 44490
imp 219 979
imp 338 44492
all 44493
* 6 425
s 44495
* 44496 1
* 39590 17
s 44498
= 44497 44499
imp 44500 89
all 44501
imp 44502 89
imp 1030 44503
all 44504
imp 44505 89
all 44506
imp 44507 89
imp 44494 44508
imp 975 44509
spec 1047 17 5592
spec 44510 5 44511
mp 529 44512 5592
mp 1088 44513 5592
= 360 43916
imp 44515 89
all 44516
imp 44517 89
+ 43921 127
= 5 44519
imp 44520 89
all 44521
imp 44522 89
imp 44523 89
imp 44518 44524
imp 44525 89
imp 1191 43617
imp 429 44527
all 44528
all 44529
imp 44530 89
imp 44526 44531
imp 44532 89
imp 44533 89
all 44534
imp 44535 89
* 688 5
s 44537
* 687 282
+ 44539 17
* 44538 44540
+ 282 44541
= 44542 694
imp 44543 89
all 44544
imp 44545 89
imp 44546 89
imp 692 44547
imp 44548 89
* 43943 127
s 44550
* 43942 339
+ 44552 142
* 44551 44553
+ 339 44554
= 44555 1107
imp 44556 89
all 44557
imp 44558 89
imp 44559 89
imp 1105 44560
imp 44561 89
imp 1114 44562
imp 1099 44563
all 44564
all 44565
imp 44566 89
imp 44549 44567
imp 44568 89
s 673
* 267 142
+ 44571 5
* 44570 44572
+ 142 44573
spec 44534 44574 5592
= 25 687
imp 44576 89
all 44577
imp 44578 89
imp 136 16590
spec 190 5 5592
spec 44580 267 44581
= 143 687
imp 44583 89
all 44584
imp 44585 89
imp 6866 136
imp 18553 44587
spec 40700 127 40701
spec 44588 267 44589
mp 16923 44590 5592
+ 39494 1
= 44592 687
imp 44593 89
all 44594
imp 44595 89
= 143 39494
imp 44597 89
all 44598
imp 44599 89
* 51 282
= 1530 44601
imp 44602 89
all 44603
imp 44604 89
+ 44601 1
= 44606 5
imp 44607 89
all 44608
imp 44609 89
imp 44610 6866
imp 44605 44611
spec 10275 31816 10277
spec 44612 267 44613
= 127 31816
spec 19603 31816 19604
= 1 39494
spec 56 127 5592
refl 31816
law 44619
subst 44617 31816 127 44618 44620
mp 44615 44616 44621
mp 44600 44614 44622
= 44606 451
imp 44624 89
all 44625
imp 44626 89
imp 6866 44627
imp 31301 44628
+ 14393 1
= 44630 562
imp 44631 89
all 44632
imp 44633 89
imp 123 44634
imp 27454 44635
all 44636
= 44630 163
imp 44638 89
all 44639
imp 44640 89
imp 123 44641
imp 529 44642
all 44643
all 44644
spec 172 51 5592
spec 44645 183 44646
spec 44637 127 44647
spec 44629 127 44648
mp 31297 44649 31310
mp 18328 44650 18523
mp 44596 44623 44651
mp 44586 44591 44652
mp 44579 44582 44653
mp 692 5592 44654
* 1 44572
+ 44656 142
* 44657 268
+ 44658 5
= 44574 44659
spec 44544 44657 5592
s 1062
* 44662 44540
+ 282 44663
* 1 44540
+ 44665 282
* 44666 688
+ 44667 17
= 44664 44668
* 43916 1
s 44670
* 43915 425
+ 44672 5
* 44671 44673
+ 425 44674
* 1 44673
+ 44676 425
* 44677 43916
+ 44678 5
= 44675 44679
all 44680
* 43943 1
s 44682
* 43942 17
+ 44684 5
* 44683 44685
+ 17 44686
* 1 44685
+ 44688 17
* 44689 43943
+ 44690 5
= 44687 44691
all 44692
all 44693
spec 1060 267 5592
spec 44694 142 44695
spec 44681 5 44696
spec 44669 1 44697
mp 44660 44661 44698
intro 44699
mp 44546 44655 44700
intro 44701
mp 44549 5592 44702
* 1101 1
= 44704 44554
imp 44705 89
all 44706
imp 44707 89
* 43172 1
= 44709 5
imp 44710 89
all 44711
imp 44712 89
= 17797 43209
imp 44714 89
all 44715
imp 44716 89
imp 44717 89
imp 43208 44718
imp 44719 89
imp 44713 44720
imp 43216 44721
+ 44672 127
* 44483 44723
= 184 43218
imp 44725 89
all 44726
imp 44727 89
+ 43223 17
= 541 44729
imp 44730 89
all 44731
imp 44732 89
imp 44733 89
imp 44728 44734
imp 44735 89
* 43218 1
= 44737 5
imp 44738 89
all 44739
imp 44740 89
= 7282 44729
imp 44742 89
all 44743
imp 44744 89
imp 44745 89
imp 44728 44746
imp 44747 89
imp 44741 44748
imp 44736 44749
all 44750
= 184 43719
imp 44752 89
all 44753
imp 44754 89
+ 43724 17
= 1538 44756
imp 44757 89
all 44758
imp 44759 89
imp 44760 89
imp 44755 44761
imp 44762 89
* 43719 1
= 44764 5
imp 44765 89
all 44766
imp 44767 89
= 7210 44756
imp 44769 89
all 44770
imp 44771 89
imp 44772 89
imp 44755 44773
imp 44774 89
imp 44768 44775
imp 44763 44776
all 44777
all 44778
= 1728 694
imp 44780 89
all 44781
imp 44782 89
imp 44783 89
imp 692 44784
imp 44785 89
= 7208 694
imp 44787 89
all 44788
imp 44789 89
imp 44790 89
imp 692 44791
imp 44792 89
imp 1066 44793
imp 44786 44794
all 44795
all 44796
all 44797
spec 1080 425 5592
spec 44798 282 44799
spec 44779 5 44800
spec 44751 1 44801
spec 44722 44724 44802
mp 1114 44803 5592
= 44704 44551
imp 44805 89
all 44806
imp 44807 89
* 778 339
s 44809
* 44810 142
s 44811
= 44709 44812
imp 44813 89
all 44814
imp 44815 89
* 44812 5
= 44709 44817
imp 44818 89
all 44819
imp 44820 89
imp 44816 44821
= 44737 17
imp 44823 89
all 44824
imp 44825 89
= 44737 69
imp 44827 89
all 44828
imp 44829 89
imp 44826 44830
all 44831
spec 923 44480 5592
spec 44832 44483 44833
spec 44822 44723 44834
* 6 339
s 44836
* 44837 1
= 44838 44812
imp 44839 89
all 44840
imp 44841 89
imp 4749 44842
spec 44843 5 5592
mp 1099 44844 5592
mp 44808 44835 44845
mp 44708 44804 44846
intro 44847
intro 44848
gen 44849
gen 44850
mp 44566 44703 44851
intro 44852
mp 44569 44575 44853
intro 44854
mp 44536 5592 44855
intro 44856
gen 44857
mp 44491 44514 44858
intro 44859
dne 44860
intro 44861
intro 44862
intro 44863
gen 44864
gen 44865
gen 44866
gen 44867
mp 1138 44479 44868
intro 44869
mp 692 5592 5592
intro 44871
intro 44872
mp 700 5592 44873
intro 44874
dne 44875
mp 692 5592 44876
mp 698 5592 5592
intro 44878
intro 44879
mp 700 5592 44880
intro 44881
dne 44882
= 25401 44519
imp 44884 89
all 44885
imp 44886 89
= 44670 17
imp 44888 89
all 44889
+ 43948 142
= 5385 44891
imp 44892 89
all 44893
imp 44894 89
* 8 43916
+ 44896 127
= 25401 44897
spec 44893 8 5592
* 18 43943
+ 44900 142
= 4161 44901
* 5 43916
+ 44903 127
subst 2693 425 44904 5592 14483
* 17 43943
+ 44906 142
+ 44907 1
= 44908 44901
* 43943 5
= 1 44910
refl 44670
law 44912
subst 44911 44670 17 5592 44913
subst 2266 17 44670 44914 18538
+ 44907 44910
= 44916 1
* 1 34064
* 5 34064
+ 283 127
+ 44919 44920
+ 5 44921
+ 19856 44922
+ 44918 44923
+ 1 44924
= 1 44901
= 44901 1
+ 44919 283
+ 5 44928
+ 19856 44929
+ 44918 44930
+ 1 44931
+ 44932 127
* 5 27987
* 17 27987
+ 44935 20698
+ 17 44936
+ 721 44937
+ 44934 44938
+ 5 44939
+ 44940 142
= 44941 1
+ 44931 127
+ 1 44943
+ 44939 142
+ 5 44945
= 44946 8
= 44945 1
+ 44930 127
+ 44918 44949
+ 44938 142
+ 44934 44951
+ 44934 1
= 44952 44953
= 44951 1
+ 44929 127
+ 19856 44956
+ 44937 142
+ 721 44958
= 44959 19836
= 44958 1
+ 44928 127
+ 5 44962
+ 44936 142
+ 17 44964
= 44965 25
+ 44936 1
+ 20698 1
+ 44935 44968
= 44967 44969
* 127 27993
+ 44971 5
+ 44972 1
+ 44971 8
= 44973 44974
all 44975
spec 23 44919 5592
spec 44976 283 44977
spec 44970 127 44978
refl 44963
law 44980
subst 44966 44962 44921 44979 44981
+ 44937 1
+ 17 44967
= 44983 44984
spec 7335 44928 7336
spec 44985 127 44986
subst 44961 44963 44922 44982 44987
refl 44957
law 44989
subst 44960 44956 44922 44988 44990
+ 44938 1
+ 721 44983
= 44992 44993
+ 19841 5
+ 44995 1
+ 19841 8
= 44996 44997
all 44998
spec 23 19856 5592
spec 44999 44929 45000
spec 44994 127 45001
subst 44955 44957 44923 44991 45002
refl 44950
law 45004
subst 44954 44949 44923 45003 45005
+ 44939 1
+ 44934 44992
= 45007 45008
* 17 27993
+ 45010 5
+ 45011 1
+ 45010 8
= 45012 45013
all 45014
spec 23 44918 5592
spec 45015 44930 45016
spec 45009 127 45017
subst 44948 44950 44924 45006 45018
refl 44944
law 45020
subst 44947 44943 44924 45019 45021
+ 44940 1
+ 5 45007
= 45023 45024
spec 22 44931 15783
spec 45025 127 45026
subst 44942 44944 44925 45022 45027
= 44901 15177
= 44900 1
+ 34064 282
+ 51 45031
* 13 45032
+ 27987 425
+ 51 45034
* 7290 45035
= 45036 1
+ 44918 19856
+ 1 45038
+ 45039 44929
+ 44934 721
+ 5 45041
+ 45042 44937
= 45043 1
+ 45038 44929
+ 1 45045
+ 45041 44937
+ 5 45047
= 45048 8
+ 45041 1
+ 44934 19836
= 45050 45051
spec 45015 19856 45016
spec 45052 44929 45053
refl 45046
law 45055
subst 45049 45045 44931 45054 45056
+ 45042 1
+ 5 45050
= 45058 45059
spec 22 45038 15783
spec 45060 44929 45061
subst 45044 45046 44932 45057 45062
* 1 45032
* 5 45032
+ 45064 45065
* 5 45035
* 17 45035
+ 45067 45068
= 45069 1
+ 45039 45065
+ 45042 45068
= 45072 45058
= 45068 1
* 5 51
* 5 45031
+ 45075 45076
* 17 45034
+ 21496 45078
= 45079 1
+ 5 45076
+ 17 45078
= 45082 25
+ 27987 1
* 17 45084
+ 44935 70
= 45085 45086
* 127 8
+ 163 912
= 45088 45089
all 45090
spec 74 5 5592
spec 45091 34064 45092
spec 45087 282 45093
refl 45081
law 45095
subst 45083 45076 44928 45094 45096
+ 1 45078
= 45079 45098
refl 45077
law 45100
subst 45099 45075 5 41263 45101
subst 45080 45081 44929 45097 45102
* 17 334
+ 21496 70
= 45104 45105
spec 45091 51 45092
spec 45106 45031 45107
subst 45074 45077 44929 45103 45108
refl 45071
law 45110
subst 45073 45065 44929 45109 45111
+ 1 45068
= 45069 45113
= 45067 1
* 1 45031
+ 52 45116
* 5 45034
+ 45075 45118
= 45119 1
+ 1 45116
+ 5 45118
= 45122 8
* 5 45084
+ 44934 59
= 45124 45125
spec 74 1 5592
spec 73 34064 45127
spec 45126 282 45128
refl 45121
law 45130
subst 45123 45116 45038 45129 45131
+ 1 45118
= 45119 45133
spec 53 1 5592
refl 45117
law 45136
subst 45134 52 1 45135 45137
subst 45120 45121 45039 45132 45138
* 5 334
+ 45075 59
= 45140 45141
spec 73 51 45127
spec 45142 45031 45143
subst 45115 45117 45039 45139 45144
refl 45066
law 45146
subst 45114 45064 45039 45145 45147
subst 45070 45071 45040 45112 45148
* 7290 1
+ 59 70
= 45150 45151
spec 80 1 5592
spec 79 5 45153
spec 45152 45032 45154
subst 45037 45066 45040 45149 45155
subst 45037 45040 44932 45063 45156
* 13 43916
* 7290 43943
= 45159 45150
= 43943 1
+ 45031 51
+ 45034 51
= 45163 1
+ 34064 20385
+ 27987 334
+ 51 45084
= 45166 45167
+ 27993 8
+ 5 28005
= 45169 45170
all 45171
spec 34 34064 5592
spec 45172 51 45173
spec 45168 282 45174
+ 34064 15800
+ 27987 14320
= 45177 45084
refl 45176
law 45179
subst 45178 15800 20385 23575 45180
+ 45034 1
+ 27987 2117
= 45182 45183
+ 27993 5
+ 45185 1
= 45186 45169
all 45187
spec 23 34064 5592
spec 45188 282 45189
spec 45184 51 45190
subst 45164 45176 45165 45181 45191
subst 45164 45165 45032 45175 45192
s 45031
= 1 45163
+ 45031 0
s 45196
+ 45034 0
s 45198
= 45199 208
add0 45031
law 45201
refl 45197
law 45203
subst 45200 45196 45031 45202 45204
addS 45031 0
law 45206
subst 45164 45197 45194 45205 45207
refl 45162
law 45209
subst 45195 45162 45194 45208 45210
= 43943 208
= 43942 1
* 15795 282
* 20385 425
= 45215 1
+ 282 34064
spec 23573 34064 23574
+ 44601 34064
+ 14308 27987
+ 1 27987
= 45220 45221
spec 56 282 5592
refl 45219
law 45224
subst 45222 44601 282 45223 45225
* 20385 1
+ 55 2002
= 45227 45228
spec 25314 142 25315
spec 45229 282 45230
subst 45216 45219 45217 45226 45231
subst 45216 45217 45031 45218 45232
= 43942 26116
refl 43915
law 45235
subst 45234 450 15795 20463 45236
subst 45213 45214 45031 45233 45237
refl 43916
law 45239
subst 45212 43915 45031 45238 45240
subst 45161 45194 45162 45211 45241
subst 45161 45162 45032 45193 45242
refl 45158
law 45244
subst 45160 43916 45032 45243 45245
= 44900 43948
refl 44896
law 45248
subst 45247 8 13 23595 45249
subst 45030 45158 45033 45246 45250
subst 45030 45033 44932 45157 45251
refl 44897
law 45253
subst 45029 44896 44932 45252 45254
subst 44927 44933 44925 45028 45255
subst 44926 44897 44925 45256 45254
+ 44922 45039
+ 20698 142
+ 44935 45259
+ 17 45260
+ 45261 45042
= 45262 1
+ 19856 44921
+ 44918 45264
+ 1 45265
+ 5 45266
+ 721 45260
+ 44934 45268
+ 5 45269
+ 17 45270
= 45271 1
+ 5 45265
+ 1 45273
+ 17 45269
+ 5 45275
= 45276 8
= 45275 1
+ 5 45264
+ 44918 45279
+ 17 45268
+ 44934 45281
= 45282 44953
+ 17 19836
+ 721 25
= 45284 45285
spec 15547 19856 15548
spec 45286 44921 45287
refl 45280
law 45289
subst 45283 45279 44923 45288 45290
+ 17 44953
+ 44934 25
= 45292 45293
spec 15547 44918 15548
spec 45294 45264 45295
subst 45278 45280 44924 45291 45296
refl 45274
law 45298
subst 45277 45273 44924 45297 45299
spec 32 45265 15549
subst 45272 45274 44925 45300 45301
+ 44921 45039
+ 5 45303
+ 45260 45042
+ 17 45305
= 45306 25
= 45305 1
+ 19856 44920
+ 44918 45309
+ 1 45310
+ 44919 45311
+ 721 45259
+ 44934 45313
+ 5 45314
+ 44935 45315
= 45316 1
+ 44919 45310
+ 1 45318
+ 44935 45314
+ 5 45320
= 45321 8
= 45320 1
+ 44919 45309
+ 44918 45324
+ 44935 45313
+ 44934 45326
= 45327 44953
+ 44935 19836
+ 44935 1
+ 721 45330
= 45329 45331
+ 44971 1
+ 5 45333
= 44974 45334
all 45335
spec 34 44919 5592
spec 45336 19856 45337
spec 45332 44920 45338
refl 45325
law 45340
subst 45328 45324 45264 45339 45341
+ 44935 44953
+ 44934 45330
= 45343 45344
spec 45336 44918 45337
spec 45345 45309 45346
subst 45323 45325 45265 45342 45347
refl 45319
law 45349
subst 45322 45318 45265 45348 45350
+ 44935 8
+ 5 45330
= 45352 45353
spec 45336 1 45337
spec 45354 45310 45355
subst 45317 45319 45266 45351 45356
+ 44920 45039
+ 44919 45358
+ 45259 45042
+ 44935 45360
= 45361 45330
= 45360 1
+ 19856 127
+ 44918 45364
+ 1 45365
+ 283 45366
+ 721 142
+ 44934 45368
+ 5 45369
+ 20698 45370
= 45371 1
+ 283 45365
+ 1 45373
+ 20698 45369
+ 5 45375
= 45376 8
= 45375 1
+ 283 45364
+ 44918 45379
+ 20698 45368
+ 44934 45381
= 45382 44953
+ 20698 19836
+ 721 44968
= 45384 45385
+ 20714 8
+ 5 20724
= 45387 45388
all 45389
spec 34 283 5592
spec 45390 19856 45391
spec 45386 127 45392
refl 45380
law 45394
subst 45383 45379 45309 45393 45395
+ 20698 44953
+ 44934 44968
= 45397 45398
spec 45390 44918 45391
spec 45399 45364 45400
subst 45378 45380 45310 45396 45401
refl 45374
law 45403
subst 45377 45373 45310 45402 45404
+ 20698 8
+ 5 44968
= 45406 45407
spec 45390 1 45391
spec 45408 45365 45409
subst 45372 45374 45311 45405 45410
+ 127 45039
+ 283 45412
+ 142 45042
+ 20698 45414
= 45415 44968
= 45414 1
+ 127 45038
+ 1 45418
+ 142 45041
+ 5 45420
= 45421 8
= 45420 1
+ 127 19856
+ 44918 45424
+ 142 721
+ 44934 45426
= 45427 44953
spec 20419 19856 20420
refl 45425
law 45430
subst 45428 45424 45364 45429 45431
+ 142 44953
+ 44934 143
= 45433 45434
spec 15614 44918 15615
spec 45435 19856 45436
subst 45423 45425 45365 45432 45437
refl 45419
law 45439
subst 45422 45418 45365 45438 45440
spec 15580 45038 15616
subst 45417 45419 45366 45441 45442
refl 45413
law 45444
subst 45416 45412 45366 45443 45445
+ 45259 1
+ 20698 143
= 45447 45448
+ 20714 5
+ 45450 1
= 45451 45387
all 45452
spec 23 283 5592
spec 45453 127 45454
spec 45449 45039 45455
subst 45363 45413 45367 45446 45456
subst 45363 45367 45311 45411 45457
refl 45359
law 45459
subst 45362 45358 45311 45458 45460
+ 45260 1
+ 44935 45447
= 45462 45463
spec 44976 44920 44977
spec 45464 45039 45465
subst 45308 45359 45312 45461 45466
subst 45308 45312 45266 45357 45467
refl 45304
law 45469
subst 45307 45303 45266 45468 45470
+ 45261 1
+ 17 45462
= 45472 45473
spec 7335 44921 7336
spec 45474 45039 45475
subst 45263 45304 45267 45471 45476
subst 45263 45267 44925 45302 45477
+ 44922 44670
+ 45261 44910
= 45480 45472
= 44910 1
* 45032 1
* 45035 5
= 45484 1
* 45031 1
+ 55 45486
* 45034 5
+ 248 45488
= 45489 1
+ 1 45486
+ 5 45488
= 45492 8
= 45488 1
+ 38368 2002
* 27987 5
+ 45496 17854
= 45497 1
+ 44918 2002
+ 44934 17854
= 45500 44953
= 2167 26116
spec 66 282 5592
spec 45502 1 45503
refl 45499
law 45505
subst 45501 2002 19856 45504 45506
= 45497 36831
= 45496 1
* 142 19856
* 282 721
= 45511 1
* 4026 282
* 283 1
* 5 2002
= 45514 45515
spec 85 142 26765
spec 45516 282 45517
* 1941 282
* 2351 425
= 45520 26116
spec 38339 1 38340
refl 45519
law 45523
subst 45521 1941 4026 45522 45524
= 1 45520
spec 38425 1 38426
spec 33367 282 45527
subst 45526 45519 45510 45528 45524
subst 45512 45519 45513 45525 45529
subst 45512 45513 44918 45518 45530
* 282 17854
= 45532 2002
refl 38369
law 45534
subst 45533 2002 19856 45504 45535
* 27987 1
* 282 2167
= 45537 45538
spec 38425 282 38426
spec 45539 1 45540
subst 45509 38369 45510 45536 45541
subst 45509 45510 44918 45531 45542
refl 45495
law 45544
subst 45508 38368 44918 45543 45545
subst 45498 45499 45038 45507 45546
* 45034 1
+ 45537 2167
= 45548 45549
* 45185 1
* 27993 1
+ 45552 59
= 45551 45553
all 45554
spec 80 34064 5592
spec 45555 282 45556
spec 45550 1 45557
subst 45494 45495 45038 45547 45558
refl 45491
law 45560
subst 45493 45486 45038 45559 45561
+ 1 45488
= 45489 45563
refl 45487
law 45565
subst 45564 55 1 25786 45566
subst 45490 45491 45039 45562 45567
* 45035 1
+ 55 45548
= 45569 45570
spec 25314 45031 25315
spec 45571 1 45572
subst 45485 45487 45039 45568 45573
= 44910 64
subst 45575 43916 45032 45243 44913
subst 45482 45483 45039 45574 45576
refl 45479
law 45578
subst 45481 44670 45039 45577 45579
+ 1 44910
= 44916 45581
= 44907 1
= 44907 15177
= 44906 1
= 44906 70
refl 44903
law 45587
subst 45586 43916 45032 45243 45588
subst 45585 45065 44929 45109 45589
refl 44904
law 45591
subst 45584 44903 44929 45590 45592
subst 45583 44956 44922 44988 45593
+ 44904 44670
refl 45595
law 45596
subst 45582 44904 44922 45594 45597
subst 44917 45479 45258 45580 45598
subst 44917 45258 44925 45478 45599
subst 44917 44925 44897 45257 45600
subst 44909 44670 17 44915 45601
subst 44902 44904 425 44905 45602
mp 44898 44899 45603
intro 45604
mp 44895 5592 45605
intro 45606
gen 45607
mp 44890 5592 45608
intro 45609
dne 45610
mp 44887 5592 45611
intro 45612
gen 45613
mp 697 44883 45614
intro 45615
dne 45616
mp 1071 44877 45617
intro 45618
intro 45619
intro 45620
gen 45621
gen 45622
gen 45623
gen 45624
gen 45625
mp 1081 44870 45626
intro 45627
* 452 2477
+ 127 45629
= 45630 1
* 127 127
* 17 45632
* 1 45633
+ 17 2604
+ 5 45635
+ 45634 45636
+ 33321 45637
+ 26759 45638
+ 64 45639
* 5 2477
+ 45641 127
* 45642 450
+ 45643 17
= 1 45644
= 45644 1
+ 45634 45635
+ 33321 45647
+ 26759 45648
+ 64 45649
+ 45650 5
* 5 2599
* 142 142
* 127 45653
* 5 45654
+ 127 25787
+ 45655 45656
+ 33323 45657
+ 45652 45658
+ 1336 45659
+ 45660 17
= 45661 1
+ 45649 5
+ 64 45663
+ 45659 17
+ 1336 45665
= 45666 21397
= 45665 1
+ 45648 5
+ 26759 45669
+ 45658 17
+ 45652 45671
+ 45652 1
= 45672 45673
= 45671 1
+ 45647 5
+ 33321 45676
+ 45657 17
+ 33323 45678
+ 33323 1
= 45679 45680
= 45678 1
+ 45635 5
+ 45634 45683
+ 45656 17
+ 45655 45685
+ 45655 1
= 45686 45687
= 45685 1
+ 5 2604
+ 17 45690
spec 15704 2604 15705
+ 2604 5
+ 17 45693
+ 25787 17
+ 127 45695
= 45696 128
+ 25787 1
+ 1 25787
= 45698 45699
spec 15 2604 5592
spec 45700 5 45701
refl 45694
law 45703
subst 45697 45693 45690 45702 45704
+ 45656 1
+ 127 45698
= 45706 45707
spec 15674 2604 15675
spec 45708 5 45709
subst 45689 45694 45691 45705 45710
subst 45689 45691 45636 45692 45711
refl 45684
law 45713
subst 45688 45683 45636 45712 45714
+ 45657 1
+ 45655 45706
= 45716 45717
* 282 282
* 142 45719
* 17 45720
+ 45721 5
+ 45722 1
+ 45721 8
= 45723 45724
all 45725
spec 23 45634 5592
spec 45726 45635 45727
spec 45718 5 45728
subst 45682 45684 45637 45715 45729
refl 45677
law 45731
subst 45681 45676 45637 45730 45732
+ 45658 1
+ 33323 45716
= 45734 45735
* 17 34064
+ 45737 5
+ 45738 1
+ 45737 8
= 45739 45740
all 45741
spec 23 33321 5592
spec 45742 45647 45743
spec 45736 5 45744
subst 45675 45677 45638 45733 45745
refl 45670
law 45747
subst 45674 45669 45638 45746 45748
+ 45659 1
+ 45652 45734
= 45750 45751
* 17 1249
+ 45753 5
+ 45754 1
+ 45753 8
= 45755 45756
all 45757
spec 23 26759 5592
spec 45758 45648 45759
spec 45752 5 45760
subst 45668 45670 45639 45749 45761
refl 45664
law 45763
subst 45667 45663 45639 45762 45764
+ 45660 1
+ 1336 45750
= 45766 45767
+ 45693 1
+ 2604 8
= 45769 45770
all 45771
spec 23 64 5592
spec 45772 45649 45773
spec 45768 5 45774
subst 45662 45664 45640 45765 45775
= 45644 42
= 45643 1
+ 33321 17
+ 64 45779
* 45780 20383
+ 33323 127
+ 1336 45782
* 45783 15795
= 45784 1
+ 64 26759
+ 45786 45648
+ 1336 45652
+ 45788 1
+ 1336 45673
= 45789 45790
spec 45772 26759 45773
spec 45791 45648 45792
* 64 20383
* 45779 20383
+ 45794 45795
* 1336 15795
* 45782 15795
+ 45797 45798
= 45799 1
+ 45786 45795
+ 45788 45798
= 45802 45789
= 45798 1
+ 33321 45634
+ 45805 45635
+ 33323 45655
+ 45807 1
+ 33323 45687
= 45808 45809
spec 45742 45634 45743
spec 45810 45635 45811
* 33321 20383
* 17 20383
+ 45813 45814
* 33323 15795
* 127 15795
+ 45816 45817
= 45818 1
+ 45805 45814
+ 45807 45817
= 45821 45808
= 45817 1
+ 21496 2604
+ 21498 25787
= 45825 45699
refl 45824
law 45827
subst 45826 21496 17 21507 45828
spec 21514 127 21520
subst 45823 45824 45635 45829 45830
refl 45820
law 45832
subst 45822 45814 45635 45831 45833
+ 1 45817
= 45818 45835
= 45816 1
* 33321 51
* 33321 127
+ 45838 45839
* 33323 51
* 33323 142
+ 45841 45842
= 45843 1
+ 33321 45839
+ 33323 45842
= 45846 45680
= 45842 1
* 2604 127
* 1 45849
* 25787 142
* 5 45851
= 45852 59
spec 30361 127 30362
refl 45850
law 45855
subst 45853 45849 45633 45854 45856
* 33323 1
* 5 30359
= 45858 45859
spec 85 2604 26765
spec 45860 127 45861
subst 45848 45850 45634 45857 45862
refl 45845
law 45864
subst 45847 45839 45634 45863 45865
+ 1 45842
= 45843 45867
spec 53 33321 5592
refl 45840
law 45870
subst 45868 45838 33321 45869 45871
subst 45844 45845 45805 45866 45872
* 33323 334
+ 45841 45858
= 45874 45875
* 45737 8
* 45737 5
* 45737 1
+ 45878 45879
= 45877 45880
all 45881
spec 74 33321 5592
spec 45882 51 45883
spec 45876 127 45884
subst 45837 45840 45805 45873 45885
refl 45815
law 45887
subst 45836 45813 45805 45886 45888
subst 45819 45820 45806 45834 45889
* 45782 1
+ 45858 912
= 45891 45892
* 45738 1
+ 45879 59
= 45894 45895
all 45896
spec 80 33321 5592
spec 45897 17 45898
spec 45893 20383 45899
subst 45804 45815 45806 45890 45900
subst 45804 45806 45648 45812 45901
refl 45801
law 45903
subst 45803 45795 45648 45902 45904
+ 1 45798
= 45799 45906
= 45797 1
* 64 51
+ 45909 26611
* 1336 51
+ 45911 26751
= 45912 1
+ 64 26611
+ 1336 26751
= 45915 21397
refl 45914
law 45917
subst 45916 26611 26759 26767 45918
+ 1 26751
= 45912 45920
spec 53 64 5592
refl 45910
law 45923
subst 45921 45909 64 45922 45924
subst 45913 45914 45786 45919 45925
* 1336 334
+ 45911 26762
= 45927 45928
* 2604 8
+ 30334 30317
= 45930 45931
all 45932
spec 74 64 5592
spec 45933 51 45934
spec 45929 127 45935
subst 45908 45910 45786 45926 45936
refl 45796
law 45938
subst 45907 45794 45786 45937 45939
subst 45800 45801 45787 45905 45940
* 45783 1
+ 26762 45891
= 45942 45943
* 45693 1
+ 30317 59
= 45945 45946
all 45947
spec 80 64 5592
spec 45948 45779 45949
spec 45944 20383 45950
subst 45785 45796 45787 45941 45951
subst 45785 45787 45650 45793 45952
* 45780 359
* 45783 450
= 45955 45942
refl 45954
law 45957
subst 45956 359 20383 20440 45958
* 1 450
= 45643 45960
= 45642 1
+ 64 33321
+ 45963 17
+ 1336 33323
+ 45965 1
+ 1336 45680
= 45966 45967
spec 45772 33321 45773
spec 45968 17 45969
= 45642 4161
= 45641 1
* 1 45690
* 5 25
+ 1336 59
= 45974 45975
spec 73 5 45127
spec 45976 2604 45977
= 45641 59
= 2477 1
= 2477 42
refl 1050
law 45982
subst 45981 964 2604 27103 45983
subst 45980 45693 45690 45702 45984
refl 1053
law 45986
subst 45979 1050 45690 45985 45987
subst 45972 45973 45963 45978 45988
refl 1054
law 45990
subst 45971 1053 45963 45989 45991
subst 45962 45964 45780 45970 45992
refl 1055
law 45994
subst 45961 1054 45780 45993 45995
subst 45778 45954 45781 45959 45996
subst 45778 45781 45650 45953 45997
refl 1056
law 45999
subst 45777 1055 45650 45998 46000
subst 45646 45651 45640 45776 46001
subst 45645 1056 45640 46002 46000
+ 45634 45690
+ 33321 46004
+ 26759 46005
+ 64 46006
+ 17 46007
+ 17 25787
+ 45655 46009
+ 33323 46010
+ 45652 46011
+ 1336 46012
+ 127 46013
= 46014 1
+ 17 46006
+ 64 46016
+ 127 46012
+ 1336 46018
= 46019 21397
= 46018 1
+ 17 46005
+ 26759 46022
+ 127 46011
+ 45652 46024
= 46025 45673
= 46024 1
+ 17 46004
+ 33321 46028
+ 127 46010
+ 33323 46030
= 46031 45680
= 46030 1
+ 45634 45691
+ 127 46009
+ 45655 46035
= 46036 45687
refl 46034
law 46038
subst 46037 45691 45636 45692 46039
+ 127 45687
+ 45655 128
= 46041 46042
spec 15581 45634 15582
spec 46043 45690 46044
subst 46033 46034 45637 46040 46045
refl 46029
law 46047
subst 46032 46028 45637 46046 46048
+ 127 45680
+ 33323 128
= 46050 46051
spec 15581 33321 15582
spec 46052 46004 46053
subst 46027 46029 45638 46049 46054
refl 46023
law 46056
subst 46026 46022 45638 46055 46057
+ 127 45673
+ 45652 128
= 46059 46060
spec 15581 26759 15582
spec 46061 46005 46062
subst 46021 46023 45639 46058 46063
refl 46017
law 46065
subst 46020 46016 45639 46064 46066
+ 127 21397
+ 1336 128
= 46068 46069
spec 15581 64 15582
spec 46070 46006 46071
subst 46015 46017 45640 46067 46072
= 45630 128
= 45629 1
+ 1 828
+ 51 46076
* 46077 45690
+ 5 482
+ 51 46079
* 46080 46009
= 46081 1
+ 26759 45805
+ 64 46083
+ 45690 46084
+ 45652 45807
+ 1336 46086
+ 46009 46087
= 46088 1
+ 45634 2604
+ 33321 46090
+ 26759 46091
+ 64 46092
+ 5 46093
+ 45655 25787
+ 33323 46095
+ 45652 46096
+ 1336 46097
+ 17 46098
= 46099 1
+ 5 46092
+ 64 46101
+ 17 46097
+ 1336 46103
= 46104 21397
= 46103 1
+ 5 46091
+ 26759 46107
+ 17 46096
+ 45652 46109
= 46110 45673
= 46109 1
+ 5 46090
+ 33321 46113
+ 17 46095
+ 33323 46115
= 46116 45680
+ 17 45687
+ 45655 25
= 46118 46119
spec 15547 45634 15548
spec 46120 2604 46121
refl 46114
law 46123
subst 46117 46113 46004 46122 46124
+ 17 45680
+ 33323 25
= 46126 46127
spec 15547 33321 15548
spec 46128 46090 46129
subst 46112 46114 46005 46125 46130
refl 46108
law 46132
subst 46111 46107 46005 46131 46133
+ 17 45673
+ 45652 25
= 46135 46136
spec 15547 26759 15548
spec 46137 46091 46138
subst 46106 46108 46006 46134 46139
refl 46102
law 46141
subst 46105 46101 46006 46140 46142
+ 17 21397
+ 1336 25
= 46144 46145
spec 15547 64 15548
spec 46146 46092 46147
subst 46100 46102 46007 46143 46148
+ 2604 46084
+ 5 46150
+ 25787 46087
+ 17 46152
= 46153 25
= 46152 1
+ 2604 46083
+ 64 46156
+ 25787 46086
+ 1336 46158
= 46159 21397
= 46158 1
+ 2604 45805
+ 26759 46162
+ 25787 45807
+ 45652 46164
= 46165 45673
= 46164 1
+ 2604 45634
+ 33321 46168
+ 25787 45655
+ 33323 46170
= 46171 45680
spec 45700 45634 45701
refl 46169
law 46174
subst 46172 46168 46090 46173 46175
+ 25787 45680
+ 33323 45698
= 46177 46178
+ 34064 8
+ 34064 1
+ 5 46181
= 46180 46182
all 46183
spec 34 2604 5592
spec 46184 33321 46185
spec 46179 45634 46186
subst 46167 46169 46091 46176 46187
refl 46163
law 46189
subst 46166 46162 46091 46188 46190
+ 25787 45673
+ 45652 45698
= 46192 46193
spec 46184 26759 46185
spec 46194 45805 46195
subst 46161 46163 46092 46191 46196
refl 46157
law 46198
subst 46160 46156 46092 46197 46199
+ 25787 21397
+ 1336 45698
= 46201 46202
spec 46184 64 46185
spec 46203 46083 46204
subst 46155 46157 46093 46200 46205
refl 46151
law 46207
subst 46154 46150 46093 46206 46208
+ 46009 1
+ 17 45698
= 46210 46211
spec 7335 2604 7336
spec 46212 46084 46213
subst 46089 46151 46094 46209 46214
subst 46089 46094 46007 46149 46215
* 51 45690
* 46076 45690
+ 46217 46218
* 51 46009
* 46079 46009
+ 46220 46221
= 46222 1
+ 45690 46218
+ 46009 46221
= 46225 46210
= 46221 1
+ 26759 45634
+ 45963 46228
+ 45652 45655
+ 45965 46230
= 46231 1
+ 33321 46228
+ 64 46233
+ 33323 46230
+ 1336 46235
= 46236 21397
+ 33323 45673
+ 45652 45680
= 46238 46239
+ 45737 1
+ 5 46241
= 45740 46242
all 46243
spec 34 33321 5592
spec 46244 26759 46245
spec 46240 45634 46246
refl 46234
law 46248
subst 46237 46233 46083 46247 46249
spec 45968 46228 45969
subst 46232 46234 46084 46250 46251
* 828 45690
+ 45973 46253
* 5 46009
* 482 46009
+ 46255 46256
= 46257 1
+ 45963 46253
+ 45965 46256
= 46260 45966
= 46256 1
* 828 5
* 828 2604
+ 46263 46264
* 482 17
* 482 25787
+ 46266 46267
= 46268 1
+ 26759 46264
+ 45652 46267
= 46271 45673
= 46267 1
* 127 2604
* 1 46274
* 142 25787
* 5 46276
= 46277 59
= 46276 1
* 964 127
* 2476 142
= 46281 4026
refl 46280
law 46283
subst 46282 964 2604 27103 46284
= 1 46281
* 142 912
= 34256 46287
spec 33368 17 33369
spec 46288 127 46289
subst 46286 46280 46274 46290 46284
subst 46279 46280 45849 46285 46291
subst 46279 45849 45633 45854 46292
refl 46275
law 46294
subst 46278 46274 45633 46293 46295
spec 33354 2604 33355
subst 46273 46275 45634 46296 46297
refl 46270
law 46299
subst 46272 46264 45634 46298 46300
+ 1 46267
= 46268 46302
= 46266 1
* 5 161
= 46305 59
refl 32478
law 46307
subst 46306 163 385 30355 46308
spec 33354 5 33355
subst 46304 32478 26759 46309 46310
refl 46265
law 46312
subst 46303 46263 26759 46311 46313
subst 46269 46270 46228 46301 46314
* 482 25
+ 46266 33352
= 46316 46317
* 2594 8
* 2594 5
* 2594 1
+ 46320 46321
= 46319 46322
all 46323
spec 74 828 5592
spec 46324 5 46325
spec 46318 2604 46326
subst 46262 46265 46228 46315 46327
refl 46259
law 46329
subst 46261 46253 46228 46328 46330
+ 1 46256
= 46257 46332
refl 46254
law 46334
subst 46333 45973 45963 45978 46335
subst 46258 46259 46229 46331 46336
* 46079 1
+ 59 33352
= 46338 46339
spec 79 828 45153
spec 46340 45690 46341
subst 46227 46254 46229 46337 46342
subst 46227 46229 46084 46252 46343
refl 46224
law 46345
subst 46226 46218 46084 46344 46346
+ 1 46221
= 46222 46348
= 46220 1
* 51 2604
+ 248 46351
* 51 25787
+ 14393 46353
= 46354 1
+ 5 46351
+ 17 46353
= 46357 25
spec 56 2604 5592
refl 46356
law 46360
subst 46358 46351 2604 46359 46361
+ 1 46353
= 46354 46363
spec 56 5 5592
refl 46352
law 46366
subst 46364 248 5 46365 46367
subst 46355 46356 45690 46362 46368
* 51 25
+ 14393 55
= 46370 46371
spec 25299 5 25300
spec 46372 2604 46373
subst 46350 46352 45690 46369 46374
refl 46219
law 46376
subst 46349 46217 45690 46375 46377
subst 46223 46224 46085 46347 46378
* 46080 1
+ 55 46338
= 46380 46381
spec 25314 46076 25315
spec 46382 45690 46383
subst 46082 46219 46085 46379 46384
subst 46082 46085 46007 46216 46385
* 46077 1050
* 46080 2477
= 46388 46380
refl 46387
law 46390
subst 46389 1050 45690 45985 46391
* 1 2477
= 45629 46393
= 452 1
+ 46076 51
+ 46079 51
= 46397 1
+ 51 828
+ 1 46399
spec 15752 828 15754
+ 828 51
+ 1 46402
+ 482 51
+ 5 46404
= 46405 8
+ 1 482
= 42517 46407
spec 15 828 5592
spec 46408 51 46409
refl 46403
law 46411
subst 46406 46402 46399 46410 46412
+ 46079 1
+ 5 42517
= 46414 46415
spec 22 828 15783
spec 46416 51 46417
subst 46398 46403 46400 46413 46418
subst 46398 46400 46077 46401 46419
s 46076
= 1 46397
+ 46076 0
s 46423
+ 46079 0
s 46425
= 46426 208
add0 46076
law 46428
refl 46424
law 46430
subst 46427 46423 46076 46429 46431
addS 46076 0
law 46433
subst 46398 46424 46421 46432 46434
refl 46396
law 46436
subst 46422 46396 46421 46435 46437
= 452 208
= 451 1
* 15795 5
= 46441 1
+ 248 2383
= 46443 1
+ 1 912
+ 5 2383
= 46446 8
refl 46445
law 46448
subst 46447 912 828 33360 46449
+ 1 2383
= 46443 46451
refl 25309
law 46453
subst 46452 55 1 25786 46454
subst 46444 46445 46076 46450 46455
* 15795 1
+ 55 1941
= 46457 46458
spec 25314 127 25315
spec 46459 1 46460
subst 46442 25309 46076 46456 46461
= 451 64
refl 646
law 46464
subst 46463 359 20383 20440 46465
subst 46440 25308 46076 46462 46466
refl 1049
law 46468
subst 46439 646 46076 46467 46469
subst 46395 46421 46396 46438 46470
subst 46395 46396 46077 46420 46471
refl 1051
law 46473
subst 46394 1049 46077 46472 46474
subst 46075 46387 46078 46392 46475
subst 46075 46078 46007 46386 46476
refl 1052
law 46478
subst 46074 1051 46007 46477 46479
subst 45631 46008 45640 46073 46480
subst 45631 45640 1056 46003 46481
gen 46482
gen 46483
gen 46484
gen 46485
mp 1061 45628 46486
intro 46487
imp 1030 44487
all 46489
imp 46490 89
all 46491
imp 46492 89
imp 219 46493
all 46494
spec 46494 1 5592
mp 107 46496 38823
intro 46497
imp 658 44487
all 46499
imp 46500 89
all 46501
imp 46502 89
imp 322 46503
imp 46494 46504
all 46505
imp 12580 1039
all 46507
imp 46508 89
all 46509
imp 46510 89
imp 112 46511
ind 46494
s 35034
* 46514 1
* 268 0
s 46516
= 46515 46517
imp 46518 89
all 46519
imp 46520 89
imp 12580 46521
all 46522
spec 46509 0 5592
mp 46523 46524 12603
intro 46525
intro 46526
mp 46512 46513 46527
spec 44429 5 44430
mp 117 46529 44432
mp 322 46530 5592
mp 219 5592 46531
* 43943 17
s 46533
= 44497 46534
imp 46535 89
all 46536
imp 46537 89
imp 34432 46538
all 46539
imp 46540 89
all 46541
imp 46542 89
* 991 5
= 46544 44671
imp 46545 89
all 46546
imp 46547 89
imp 46548 89
all 46549
* 1101 5
= 46551 44683
imp 46552 89
all 46553
imp 46554 89
imp 46555 89
all 46556
imp 46557 89
imp 2445 46558
imp 18328 46559
imp 43941 46560
imp 1516 46561
imp 4936 2974
imp 338 46563
all 46564
* 1178 5
s 44709
= 46566 46567
imp 46568 89
all 46569
imp 46570 89
imp 46571 89
all 46572
imp 46573 89
imp 322 46574
imp 17978 46575
imp 46565 46576
imp 4894 46577
all 46578
imp 592 2692
imp 338 46580
all 46581
* 1210 5
* 43292 1
s 46584
= 46583 46585
imp 46586 89
all 46587
imp 46588 89
imp 46589 89
all 46590
imp 46591 89
imp 322 46592
imp 986 46593
imp 46582 46594
imp 4537 46595
all 46596
all 46597
spec 1007 127 5592
spec 46598 17 46599
spec 46579 17 46600
spec 46562 5 46601
mp 975 46602 5592
mp 982 46603 5592
mp 18609 46604 18644
mp 1231 46605 5592
* 44810 17
s 46607
= 44838 46608
imp 46609 89
all 46610
imp 46611 89
imp 37076 46612
all 46613
imp 46614 89
all 46615
imp 46616 89
= 7 778
imp 46618 89
all 46619
imp 46620 89
* 44182 1
* 44213 17
s 46623
= 46622 46624
imp 46625 89
all 46626
imp 46627 89
imp 46621 46628
all 46629
imp 46630 89
all 46631
imp 46632 89
* 142 46608
+ 46634 17
* 44810 46635
s 46636
= 44838 46637
imp 46638 89
all 46639
imp 46640 89
imp 37076 46641
all 46642
* 17 44671
+ 46644 1
spec 46631 46645 5592
* 1210 1
= 46647 5
imp 46648 89
all 46649
imp 46650 89
s 44910
* 44551 46652
* 127 46652
+ 46654 5
* 43943 46655
s 46656
= 1 46637
* 44810 1
s 46659
* 142 46660
+ 46661 1
* 44810 46662
s 46663
* 44812 46660
= 46664 46665
* 44213 1
s 46667
* 5 46668
+ 46669 1
* 44213 46670
s 46671
* 44213 5
s 46673
* 46674 46668
= 46672 46675
all 46676
spec 1018 43943 5592
spec 46677 127 46678
spec 46666 5 46679
refl 46657
law 46681
subst 46658 46657 46653 46680 46682
imp 3578 89
* 44812 46608
= 44838 46685
imp 46686 89
all 46687
imp 46688 89
* 44213 282
s 46690
= 46647 46691
imp 46692 89
all 46693
imp 46694 89
* 46691 5
= 46647 46696
imp 46697 89
all 46698
imp 46699 89
imp 46695 46700
= 44764 17
imp 46702 89
all 46703
imp 46704 89
= 44764 69
imp 46706 89
all 46707
imp 46708 89
imp 46705 46709
all 46710
* 208 425
s 46712
spec 923 46713 5592
spec 46711 44551 46714
spec 46701 46652 46715
= 46622 46691
imp 46717 89
all 46718
imp 46719 89
imp 4749 46720
spec 46721 1 5592
spec 225 1 5592
spec 224 142 46723
spec 925 142 34433
mp 37076 46725 5592
mp 1585 46724 46726
mp 46684 46727 5592
mp 2485 46722 46728
mp 44842 46716 46729
mp 46689 5592 46730
intro 46731
* 44213 127
s 46733
* 46691 46734
= 46622 46735
imp 46736 89
all 46737
imp 46738 89
subst 1631 1 142 5592 16185
* 778 430
s 46741
* 46742 1
= 46743 5
imp 46744 89
all 46745
imp 46746 89
* 46652 44551
= 1 46685
* 44812 1
* 1 44812
= 46750 46751
spec 66 44551 5592
spec 46752 46652 46753
refl 46653
law 46755
subst 46749 46653 46748 46754 46756
* 43262 1
= 46758 46608
imp 46759 89
all 46760
imp 46761 89
= 46743 46734
imp 46763 89
all 46764
imp 46765 89
* 46734 5
= 46743 46767
imp 46768 89
all 46769
imp 46770 89
imp 46766 46771
* 2015 541
s 46773
* 46774 1
= 46775 17
imp 46776 89
all 46777
imp 46778 89
= 46775 69
imp 46780 89
all 46781
imp 46782 89
imp 46779 46783
all 46784
spec 923 43233 5592
spec 46785 46652 46786
spec 46772 44551 46787
* 43233 17
= 46789 46652
spec 46760 17 5592
mp 46790 46791 5592
intro 46792
mp 46762 46788 46793
subst 46747 46748 46653 46757 46794
subst 46739 142 1 46740 46795
mp 46689 5592 46796
intro 46797
mp 46684 46732 46798
intro 46799
dne 46800
subst 46651 46653 46657 46683 46801
intro 46802
gen 46803
mp 46643 46646 46804
intro 46805
mp 46633 5592 46806
intro 46807
gen 46808
mp 46547 5592 46809
intro 46810
dne 46811
mp 46617 5592 46812
intro 46813
gen 46814
mp 46550 46606 46815
intro 46816
dne 46817
mp 46543 5592 46818
intro 46819
gen 46820
mp 46492 46532 46821
intro 46822
dne 46823
intro 46824
intro 46825
gen 46826
mp 46506 46528 46827
mp 46495 46498 46828
intro 46829
intro 46830
gen 46831
gen 46832
mp 1048 46488 46833
intro 46834
s 163
* 17 46836
+ 46837 5
* 127 46838
s 46839
= 46840 1
* 17 17
* 5 46842
* 1 46843
+ 2063 1336
+ 46844 46845
+ 51 46846
s 964
* 46848 46836
= 1 46849
= 46849 1
+ 51 1336
+ 51 2063
* 46852 46853
+ 51 2604
+ 51 385
* 46855 46856
= 46857 1
+ 46844 1336
+ 46853 46859
* 5 45633
+ 46861 2604
+ 46856 46862
= 46863 1
+ 2063 46859
+ 51 46865
+ 385 46862
+ 51 46867
= 46868 334
+ 46861 1
+ 385 46870
+ 385 1
+ 46861 46872
= 46871 46873
+ 2599 8
+ 2599 1
+ 5 46876
= 46875 46877
all 46878
spec 34 2063 5592
spec 46879 46844 46880
spec 46874 1336 46881
refl 46866
law 46883
subst 46869 46865 46846 46882 46884
+ 46856 1
+ 51 46872
= 46886 46887
spec 20409 2063 20410
spec 46888 46859 46889
subst 46864 46866 46847 46885 46890
* 51 46853
* 1336 46853
+ 46892 46893
* 51 46856
* 2604 46856
+ 46895 46896
= 46897 1
+ 46853 46893
+ 46856 46896
= 46900 46886
= 46896 1
+ 1336 46844
spec 21400 46844 21401
* 1336 2063
+ 45911 46905
* 2604 51
* 2604 385
+ 46907 46908
= 46909 1
+ 1336 46905
+ 2604 46908
= 46912 21398
= 46908 1
* 1 46842
* 5 46915
* 5 45632
* 17 46917
= 46918 1
* 64 46842
spec 26764 46842 26766
* 59 46842
* 69 45632
* 1 45632
= 46923 46924
refl 46922
law 46926
subst 46925 59 64 26773 46927
= 1 46923
spec 84 46842 26783
subst 46929 46922 46916 46930 46927
subst 46919 46922 46920 46928 46931
subst 46919 46920 46844 46921 46932
* 17 2063
* 5 46934
* 127 385
* 17 46936
= 46937 70
= 46936 1
* 2063 17
spec 34282 17 34283
* 70 17
* 163 127
= 46943 828
refl 46942
law 46945
subst 46944 70 2063 33920 46946
= 1 46943
spec 26780 17 34292
subst 46948 46942 46934 46949 46946
subst 46939 46942 46940 46947 46950
subst 46939 46940 46915 46941 46951
refl 46935
law 46953
subst 46938 46934 46915 46952 46954
spec 30319 2063 30320
subst 46914 46935 46916 46955 46956
subst 46914 46916 46844 46933 46957
refl 46911
law 46959
subst 46913 46905 46844 46958 46960
+ 1 46908
= 46909 46962
spec 53 1336 5592
refl 46906
law 46965
subst 46963 45911 1336 46964 46966
subst 46910 46911 46903 46961 46967
* 2604 334
+ 46907 30317
= 46969 46970
* 25787 8
+ 34274 30359
= 46972 46973
all 46974
spec 74 1336 5592
spec 46975 51 46976
spec 46971 2063 46977
subst 46902 46906 46903 46968 46978
subst 46902 46903 46859 46904 46979
refl 46899
law 46981
subst 46901 46893 46859 46980 46982
+ 1 46896
= 46897 46984
= 46895 1
* 51 2063
+ 25276 46987
* 51 385
+ 25276 46989
= 46990 1
+ 51 46987
+ 51 46989
= 46993 334
spec 56 2063 5592
refl 46992
law 46996
subst 46994 46987 2063 46995 46997
+ 1 46989
= 46990 46999
refl 46988
law 47001
subst 47000 25276 51 25288 47002
subst 46991 46992 46853 46998 47003
spec 25295 2063 25301
subst 46986 46988 46853 47004 47005
refl 46894
law 47007
subst 46985 46892 46853 47006 47008
subst 46898 46899 46860 46983 47009
* 46855 1
+ 55 30317
= 47011 47012
spec 25314 1336 25315
spec 47013 46853 47014
subst 46858 46894 46860 47010 47015
subst 46858 46860 46847 46891 47016
* 46852 1009
* 46855 46836
= 47019 47011
= 46836 1
+ 2063 51
+ 1 385
= 46872 47023
spec 15 2063 5592
spec 47024 51 47025
s 2063
+ 385 51
= 1 47028
= 47028 1
+ 2063 0
s 47031
+ 385 0
s 47033
= 47034 208
add0 2063
law 47036
refl 47032
law 47038
subst 47035 47031 2063 47037 47039
addS 2063 0
law 47041
subst 47030 47032 47027 47040 47042
refl 47022
law 47044
subst 47029 47022 47027 47043 47045
= 46836 208
refl 1009
law 47048
subst 47047 70 2063 33920 47049
subst 47021 47027 47022 47046 47050
subst 47021 47022 46853 47026 47051
refl 47018
law 47053
subst 47020 1009 46853 47052 47054
* 1 46836
= 46849 47056
= 46848 1
+ 1336 51
spec 21400 51 21401
s 1336
+ 2604 51
= 1 47062
= 47062 1
+ 1336 0
s 47065
s 27107
= 47067 208
add0 1336
law 47069
refl 47066
law 47071
subst 47068 47065 1336 47070 47072
addS 1336 0
law 47074
subst 47064 47066 47061 47073 47075
refl 47059
law 47077
subst 47063 47059 47061 47076 47078
= 46848 208
refl 1014
law 47081
subst 47080 69 1336 21392 47082
subst 47058 47061 47059 47079 47083
subst 47058 47059 46852 47060 47084
refl 1015
law 47086
subst 47057 1014 46852 47085 47087
subst 46851 47018 46854 47055 47088
subst 46851 46854 46847 47017 47089
subst 46850 1015 46847 47090 47087
+ 46846 51
+ 385 2604
+ 46861 47093
+ 47094 51
= 47095 1
+ 51 46845
+ 46844 47097
+ 46861 334
+ 51 46870
= 47099 47100
* 17 45654
+ 47102 8
+ 47102 1
+ 5 47104
= 47103 47105
all 47106
spec 34 46844 5592
spec 47107 51 47108
spec 47101 46845 47109
+ 46845 51
+ 46844 47111
+ 47093 51
+ 46861 47113
= 47114 46870
= 47113 1
+ 2063 46852
+ 385 334
= 47118 46887
spec 46879 51 46880
spec 47119 1336 47120
+ 2063 47059
+ 385 47062
= 47123 46872
refl 47122
law 47125
subst 47124 47059 46852 47060 47126
+ 47093 1
+ 385 21398
= 47128 47129
+ 2599 5
+ 47131 1
= 47132 46875
all 47133
spec 23 2063 5592
spec 47134 1336 47135
spec 47130 51 47136
subst 47116 47122 47117 47127 47137
subst 47116 47117 47097 47121 47138
refl 47112
law 47140
subst 47115 47111 47097 47139 47141
+ 47094 1
+ 46861 47128
= 47143 47144
+ 47102 5
+ 47146 1
= 47147 47103
all 47148
spec 23 46844 5592
spec 47149 46845 47150
spec 47145 51 47151
subst 47096 47112 47098 47142 47152
subst 47096 47098 46847 47110 47153
s 46846
= 1 47095
+ 46846 0
s 47157
+ 47094 0
s 47159
= 47160 208
add0 46846
law 47162
refl 47158
law 47164
subst 47161 47157 46846 47163 47165
addS 46846 0
law 47167
subst 47096 47158 47155 47166 47168
refl 47092
law 47170
subst 47156 47092 47155 47169 47171
= 46840 208
= 46839 1
* 1 1336
+ 47175 5
+ 1 47176
* 17 47177
+ 30314 17
+ 5 47179
* 127 47180
= 47181 1
* 17 47176
+ 70 47183
* 127 47179
+ 163 47185
= 47186 1
+ 2063 47183
+ 385 47185
= 47189 46872
= 47185 1
* 17 47175
+ 47192 69
* 127 30314
+ 47194 964
= 47195 1
+ 46844 69
+ 46861 964
= 47198 46870
refl 47197
law 47200
subst 47199 69 1336 21392 47201
= 47195 21505
= 47194 1
* 17 1336
* 1 47205
* 5 46274
= 47207 59
= 46274 1
* 1336 17
spec 30319 17 30320
* 69 17
= 46280 828
refl 47212
law 47214
subst 47213 69 1336 21392 47215
= 1 46280
spec 30341 17 30347
subst 47217 47212 47205 47218 47215
subst 47209 47212 47210 47216 47219
subst 47209 47210 46843 47211 47220
refl 47206
law 47222
subst 47208 47205 46843 47221 47223
* 2063 1336
spec 34282 1336 34283
* 70 1336
* 163 2604
= 47228 33321
refl 47227
law 47230
subst 47229 70 2063 33920 47231
= 1 47228
spec 26780 1336 34292
subst 47233 47227 47192 47234 47231
subst 47204 47227 47225 47232 47235
subst 47204 47225 47206 47226 47236
subst 47204 47206 46844 47224 47237
refl 47193
law 47239
subst 47203 47192 46844 47238 47240
subst 47196 47197 46859 47202 47241
+ 30314 1
* 127 47243
+ 47194 912
= 47244 47245
spec 21518 47175 21519
spec 47246 5 47247
subst 47191 47193 46859 47242 47248
refl 47188
law 47250
subst 47190 47183 46859 47249 47251
+ 1 47185
= 47186 47253
refl 47184
law 47255
subst 47254 70 2063 33920 47256
subst 47187 47188 46865 47252 47257
spec 21518 1 21519
spec 45090 47176 47259
subst 47182 47184 46865 47258 47260
subst 47182 46865 46846 46882 47261
= 46839 912
= 46838 1
+ 47176 1
+ 47179 5
= 47266 1
+ 47175 13
+ 30314 8
+ 5 47243
= 47269 47270
* 17 25787
+ 47272 8
+ 47272 1
+ 5 47274
= 47273 47275
all 47276
spec 34 47175 5592
spec 47277 1 47278
spec 47271 5 47279
+ 47175 8
+ 30314 18
= 47282 47243
refl 47281
law 47284
subst 47283 8 13 23595 47285
+ 47179 1
+ 30314 25
= 47287 47288
+ 47272 5
+ 47290 1
= 47291 47273
all 47292
spec 23 47175 5592
spec 47293 5 47294
spec 47289 1 47295
subst 47267 47281 47268 47286 47296
subst 47267 47268 47177 47280 47297
= 46838 13
= 46837 1
* 5 46853
* 17 46856
= 47302 1
+ 5 47175
spec 16939 47175 16940
* 5 2063
+ 45075 47306
+ 21496 30337
= 47308 1
+ 5 47306
+ 17 30337
= 47311 25
= 30337 1
* 64 17
spec 26764 17 26766
* 59 17
= 29688 828
refl 47316
law 47318
subst 47317 59 64 26773 47319
= 1 29688
spec 84 17 26783
subst 47321 47316 47306 47322 47319
subst 47313 47316 47314 47320 47323
subst 47313 47314 47175 47315 47324
refl 47310
law 47326
subst 47312 47306 47175 47325 47327
+ 1 30337
= 47308 47329
refl 47307
law 47331
subst 47330 45075 5 41263 47332
subst 47309 47310 47304 47328 47333
spec 45106 2063 45107
subst 47303 47307 47304 47334 47335
subst 47303 47304 47176 47305 47336
= 46837 70
refl 1010
law 47339
subst 47338 1009 46853 47052 47340
subst 47300 47301 47176 47337 47341
refl 1011
law 47343
subst 47299 1010 47176 47342 47344
subst 47264 47265 47177 47298 47345
refl 1012
law 47347
subst 47263 1011 47177 47346 47348
subst 47174 47178 46846 47262 47349
refl 1013
law 47351
subst 47173 1012 46846 47350 47352
subst 46841 47155 47092 47172 47353
subst 46841 47092 46847 47154 47354
subst 46841 46847 1015 47091 47355
gen 47356
gen 47357
gen 47358
mp 1019 46835 47359
intro 47360
* 39590 5
* 43233 1
s 47363
= 47362 47364
imp 47365 89
all 47366
imp 47367 89
imp 47368 89
all 47369
imp 47370 89
= 58 282
imp 47372 89
all 47373
spec 43940 208 5592
spec 513 1 5592
mp 513 47375 47376
spec 28167 127 28168
+ 208 5
= 47379 17
spec 1028 5 5592
+ 6 17
= 47382 1
+ 51 13
+ 183 5
= 1 47385
= 47385 1
+ 20852 5
= 47388 1
+ 51 18
= 47390 334
refl 15751
law 47392
subst 47391 8 13 23595 47393
+ 20852 1
= 47395 15555
spec 20409 5 20410
spec 47396 1 47397
subst 47389 15751 47384 47394 47398
= 47385 13
refl 7
law 47401
subst 47400 6 15530 21010 47402
subst 47387 20407 47384 47399 47403
subst 47386 7 47384 47404 47402
+ 334 5
spec 20409 1 20410
spec 20408 5 47407
= 47382 42
refl 47379
law 47410
subst 47409 208 334 38753 47411
subst 47383 47406 47384 47408 47412
subst 47383 47384 7 47405 47413
subst 47383 7 17 5592 47414
mp 47380 47381 47415
intro 47416
mp 1030 47378 47417
mp 4641 47418 5592
mp 2445 47377 47419
* 44077 5
s 46758
= 47421 47422
imp 47423 89
all 47424
imp 47425 89
imp 47426 89
all 47427
imp 47428 89
* 39590 1
* 39589 39589
* 39589 47431
s 47432
= 47430 47433
imp 47434 89
all 47435
= 334 39589
imp 47437 89
all 47438
imp 47439 89
spec 962 987 5592
spec 31307 282 31308
mp 31297 47442 31310
mp 4894 47443 5592
mp 47440 47441 47444
* 561 430
s 47446
* 47447 5
s 46743
= 47448 47449
imp 47450 89
all 47451
imp 47452 89
imp 47453 89
all 47454
imp 47455 89
* 450 17
* 450 44076
* 47457 47458
+ 47459 5
* 44077 47460
= 47461 47422
imp 47462 89
all 47463
imp 47464 89
* 359 39589
* 10205 47466
+ 47467 1
spec 47454 47468 5592
* 39590 47468
* 43233 47467
s 47471
= 47470 47472
spec 47463 47467 5592
= 47461 1
* 39590 47467
+ 47476 47430
* 44077 47459
+ 47478 47421
= 47479 1
+ 47476 47433
* 44076 44076
* 44076 47482
s 47483
+ 47478 47484
= 47485 1
* 1100 47467
s 47487
+ 47476 47488
* 25204 47459
s 47490
+ 47478 47491
= 47492 1
+ 39590 1100
* 47494 47467
s 47495
+ 44077 25204
* 47497 47459
s 47498
* 1 47459
s 47500
= 47499 47501
= 1 43262
= 43262 1
+ 359 183
* 47505 425
s 47506
* 20371 339
s 47508
= 47509 1
+ 39589 1100
s 47511
= 1 47497
+ 44077 1
+ 44076 1
s 47515
= 47514 47516
spec 11 39589 5592
spec 47517 1100 47518
refl 47494
law 47520
subst 47513 47494 47512 47519 47521
= 47509 208
* 20371 1
+ 630 646
= 47524 47525
+ 561 5
* 47527 1
+ 31195 59
= 47528 47529
all 47530
spec 80 359 5592
spec 47531 183 47532
spec 47526 425 47533
refl 47507
law 47535
subst 47523 47506 47511 47534 47536
subst 47510 47512 47494 47522 47537
s 20787
= 43262 47539
+ 359 17
s 47541
= 1 20371
addS 359 17
law 47544
refl 47505
law 47546
subst 47543 47505 47542 47545 47547
= 561 208
+ 450 127
= 1 47550
refl 47541
law 47552
subst 47551 47541 142 5592 47553
refl 450
law 47555
subst 47549 142 47541 47554 47556
subst 20446 47542 47505 47548 47557
refl 43233
law 47559
subst 47540 450 47505 47558 47560
subst 47504 47507 47494 47538 47561
subst 47503 43233 47494 47562 47560
refl 47496
law 47564
subst 47502 47494 43233 47563 47565
+ 47476 47487
s 47567
+ 47478 47490
s 47569
= 47570 208
= 1 47498
* 47497 1
* 44077 1
* 25204 1
+ 47574 47575
= 47573 47576
+ 47447 5
* 47578 1
* 47447 1
+ 47580 59
= 47579 47581
all 47582
spec 80 39590 5592
spec 47583 1100 47584
spec 47577 47467 47585
refl 47495
law 47587
subst 47572 47495 47567 47586 47588
refl 47568
law 47590
subst 47571 47567 47495 47589 47591
addS 47476 47487
law 47593
subst 47493 47568 47496 47592 47594
subst 47493 47496 47472 47566 47595
+ 47478 208
= 47485 47597
= 1 47490
= 47490 1
* 183 10205
* 425 47466
* 47601 47602
* 339 47458
* 1 47604
= 47605 47483
* 359 47457
= 1 47607
= 47607 1
* 359 1733
* 450 39361
= 47611 630
refl 47610
law 47613
subst 47612 1733 425 5592 47614
+ 30314 385
+ 1336 47616
+ 5 47617
= 1 47611
= 47611 1
+ 5 1336
* 20383 47621
* 15795 45635
= 47623 1
+ 47621 47616
+ 45635 1
+ 17 21398
= 47626 47627
spec 7335 1336 7336
spec 47628 47616 47629
* 51 47621
* 127 47621
+ 47631 47632
* 51 45635
* 142 45635
+ 47634 47635
= 47636 1
+ 47621 47632
+ 45635 47635
= 47639 47626
= 47635 1
+ 385 30314
+ 1 2599
= 46876 47643
spec 15 385 5592
spec 47644 30314 47645
* 127 1336
+ 163 47647
* 142 2604
+ 161 47649
= 47650 1
+ 385 47647
+ 2599 47649
= 47653 46876
= 47649 1
* 5 964
* 17 2476
= 47657 70
refl 47656
law 47659
subst 47658 964 2604 27103 47660
* 385 17
spec 33381 17 33382
* 163 17
* 161 127
= 47665 828
refl 47664
law 47667
subst 47666 163 385 30355 47668
= 1 47665
spec 38356 17 38357
subst 47670 47664 47647 47671 47668
subst 47655 47664 47662 47669 47672
subst 47655 47662 47656 47663 47673
subst 47655 47656 30314 47661 47674
refl 47652
law 47676
subst 47654 47647 30314 47675 47677
+ 1 47649
= 47650 47679
refl 47648
law 47681
subst 47680 163 385 30355 47682
subst 47651 47652 47642 47678 47683
* 142 25
+ 161 1941
= 47685 47686
* 282 8
+ 2351 2002
= 47688 47689
all 47690
spec 74 127 5592
spec 47691 5 47692
spec 47687 1336 47693
subst 47641 47648 47642 47684 47694
subst 47641 47642 47616 47646 47695
refl 47638
law 47697
subst 47640 47632 47616 47696 47698
+ 1 47635
= 47636 47700
= 47634 1
* 51 1336
+ 248 47703
+ 14393 46351
= 47705 1
+ 5 47703
+ 17 46351
= 47708 25
spec 56 1336 5592
refl 47707
law 47711
subst 47709 47703 1336 47710 47712
+ 1 46351
= 47705 47714
refl 47704
law 47716
subst 47715 248 5 46365 47717
subst 47706 47707 47621 47713 47718
spec 46372 1336 46373
subst 47702 47704 47621 47719 47720
refl 47633
law 47722
subst 47701 47631 47621 47721 47723
subst 47637 47638 47625 47699 47724
spec 46459 47621 46460
subst 47624 47633 47625 47725 47726
subst 47624 47625 47618 47630 47727
* 20383 1733
* 15795 39361
= 47730 46457
= 39361 1
* 20852 5
* 20383 17
= 47734 1
+ 248 69
+ 14393 964
= 47737 1
+ 5 69
+ 17 964
= 47740 25
refl 47739
law 47742
subst 47741 69 1336 21392 47743
= 47737 21505
refl 47736
law 47746
subst 47745 248 5 46365 47747
subst 47738 47739 47621 47744 47748
spec 25310 5 25316
subst 47735 47736 47621 47749 47750
= 39361 2063
refl 1733
law 47753
subst 47752 183 20852 21057 47754
subst 47732 47733 47621 47751 47755
refl 47729
law 47757
subst 47731 1733 47621 47756 47758
* 1 39361
= 47611 47760
subst 47761 359 20383 20440 47614
subst 47620 47729 47622 47759 47762
subst 47620 47622 47618 47728 47763
subst 47619 47610 47618 47764 47614
+ 5 385
* 20852 47766
+ 17 2599
* 20383 47768
= 47769 1
+ 1336 30314
+ 47766 47771
+ 2604 47272
+ 47768 47773
= 47774 1
+ 385 47771
+ 5 47776
+ 2599 47773
+ 17 47778
= 47779 25
= 47778 1
+ 1336 47642
+ 2599 47272
+ 2604 47783
= 47784 21398
refl 47782
law 47786
subst 47785 47642 47616 47646 47787
+ 2599 21398
+ 2604 46876
= 47789 47790
+ 1249 8
+ 1249 1
+ 5 47793
= 47792 47794
all 47795
spec 34 385 5592
spec 47796 1336 47797
spec 47791 30314 47798
subst 47781 47782 47617 47788 47799
refl 47777
law 47801
subst 47780 47776 47617 47800 47802
+ 47768 1
+ 17 46876
= 47804 47805
spec 7335 385 7336
spec 47806 47771 47807
subst 47775 47777 47618 47803 47808
* 51 47766
* 17 47766
+ 47810 47811
* 51 47768
* 127 47768
+ 47813 47814
= 47815 1
+ 47766 47811
+ 47768 47814
= 47818 47804
= 47814 1
+ 69 30337
+ 964 30338
= 47822 1
+ 1336 30337
+ 2604 30338
= 47825 21398
refl 47824
law 47827
subst 47826 30337 30314 30351 47828
+ 1 30338
= 47822 47830
refl 47821
law 47832
subst 47831 69 1336 21392 47833
subst 47823 47824 47771 47829 47834
* 127 25
+ 964 912
= 47836 47837
spec 21518 5 21519
spec 47838 385 47839
subst 47820 47821 47771 47835 47840
refl 47817
law 47842
subst 47819 47811 47771 47841 47843
+ 1 47814
= 47815 47845
= 47813 1
+ 248 46989
* 51 2599
+ 14393 47849
= 47850 1
+ 5 46989
+ 17 47849
= 47853 25
spec 56 385 5592
refl 47852
law 47856
subst 47854 46989 385 47855 47857
+ 1 47849
= 47850 47859
refl 47848
law 47861
subst 47860 248 5 46365 47862
subst 47851 47852 47766 47858 47863
spec 46372 385 46373
subst 47847 47848 47766 47864 47865
refl 47812
law 47867
subst 47846 47810 47766 47866 47868
subst 47816 47817 47772 47844 47869
spec 25310 47766 25316
subst 47770 47812 47772 47870 47871
subst 47770 47772 47618 47809 47872
* 20852 10205
* 20383 47457
= 47875 25308
= 47457 1
* 20383 5
* 15795 17
= 47879 1
+ 248 163
+ 14393 161
= 47882 1
+ 5 163
+ 17 161
= 47885 25
refl 47884
law 47887
subst 47886 163 385 30355 47888
+ 1 161
= 47882 47890
refl 47881
law 47892
subst 47891 248 5 46365 47893
subst 47883 47884 47766 47889 47894
spec 46459 5 46460
subst 47880 47881 47766 47895 47896
= 47457 2063
refl 10205
law 47899
subst 47898 359 20383 20440 47900
subst 47877 47878 47766 47897 47901
refl 47874
law 47903
subst 47876 10205 47766 47902 47904
* 1 47457
= 47607 47906
refl 47601
law 47908
subst 47907 183 20852 21057 47909
subst 47609 47874 47767 47905 47910
subst 47609 47767 47618 47873 47911
subst 47609 47618 47610 47765 47912
subst 47609 47610 39589 47615 47913
subst 47608 47601 39589 47914 47909
* 44076 1
= 47916 47483
= 1 47604
= 47604 1
* 425 359
* 47920 39589
* 339 450
* 47922 44076
* 1 44076
= 47923 47924
spec 20788 359 20789
refl 47921
law 47927
subst 47925 47920 39589 47926 47928
= 1 47923
* 47922 1
* 339 630
= 47931 47932
spec 35810 359 35811
spec 47933 39589 47934
subst 47930 47921 47602 47935 47928
subst 47919 47921 47431 47929 47936
refl 47602
law 47938
subst 47918 47602 47431 47937 47939
refl 47432
law 47941
subst 47917 47431 47602 47940 47942
subst 47606 39589 47601 47915 47943
* 47457 1
* 25204 47945
* 47607 2747
= 47946 47947
* 43217 59
* 451 5860
= 47949 47950
all 47951
* 31207 59
* 562 70
= 47953 47954
all 47955
all 47956
spec 970 183 5592
spec 47957 425 47958
spec 47952 10205 47959
spec 47948 47466 47960
subst 47600 47603 47432 47944 47961
refl 47487
law 47963
subst 47599 47487 47432 47962 47964
refl 47481
law 47966
subst 47598 47432 47487 47965 47967
subst 47486 47489 47472 47596 47968
+ 47478 1
= 47479 47970
refl 47477
law 47972
subst 47971 47430 47433 5592 47973
subst 47480 47481 47472 47969 47974
+ 47459 1
* 44077 47976
+ 47478 47574
= 47977 47978
* 47447 8
+ 47448 47580
= 47980 47981
all 47982
spec 74 39590 5592
spec 47983 47467 47984
spec 47979 1 47985
subst 47475 47477 47472 47975 47986
mp 47473 47474 47987
intro 47988
mp 47465 47469 47989
intro 47990
mp 47456 5592 47991
intro 47992
gen 47993
mp 47436 47445 47994
intro 47995
dne 47996
mp 47429 5592 47997
intro 47998
gen 47999
mp 47374 47420 48000
intro 48001
dne 48002
mp 47371 5592 48003
intro 48004
gen 48005
mp 321 5592 48006
intro 48007
dne 48008
intro 48009
intro 48010
intro 48011
intro 48012
gen 48013
gen 48014
gen 48015
gen 48016
mp 1008 47361 48017
intro 48018
* 2476 69
= 48020 1
* 127 83
* 127 69
* 142 48023
= 48024 1
* 127 26763
* 161 163
= 1 48027
spec 38356 70 38357
refl 966
law 48030
subst 48028 966 48026 48029 48031
= 48024 1941
= 48023 1
= 1 30352
= 30352 1
= 30352 70
refl 26763
law 48038
subst 48037 70 2063 33920 48039
subst 48036 47306 47175 47325 48040
subst 48035 26763 47175 48041 48039
* 17 64
= 47647 1
= 47656 59
refl 2844
law 48046
subst 48045 69 1336 21392 48047
* 2063 5
spec 34282 5 34283
* 70 5
= 47664 2063
refl 48051
law 48053
subst 48052 70 2063 33920 48054
= 1 47664
spec 26780 5 34292
subst 48056 48051 48043 48057 48054
subst 48044 48051 48049 48055 48058
subst 48044 48049 2844 48050 48059
subst 48044 2844 47175 48048 48060
= 48023 912
refl 83
law 48063
subst 48062 59 64 26773 48064
subst 48034 48043 47175 48061 48065
subst 48034 47175 26763 48042 48066
refl 48022
law 48068
subst 48033 83 26763 48067 48069
subst 48025 48026 966 48032 48070
spec 46288 59 46289
subst 48021 48022 966 48071 48072
gen 48073
gen 48074
gen 48075
gen 48076
mp 971 48019 48077
intro 48078
* 17 46842
s 48080
= 3047 48081
imp 48082 89
all 48083
imp 48084 89
s 59
* 6 48086
= 48087 957
spec 48083 48086 5592
s 64
* 208 48090
* 1 1
* 1 48092
s 48093
= 48091 48094
* 6 5
s 48096
* 26946 48097
= 48098 1
+ 48092 48093
+ 48092 48100
+ 48092 48101
+ 1 48102
+ 1 48103
+ 1 48104
+ 51 48105
+ 51 48106
* 208 208
* 208 48108
s 48109
* 6 6
* 6 48111
s 48112
= 1 48113
= 48113 1
+ 48106 51
+ 955 956
+ 955 48117
+ 955 48118
+ 5 48119
+ 5 48120
+ 5 48121
+ 51 48122
+ 48123 51
= 48124 1
+ 48105 51
+ 51 48126
+ 48122 51
+ 51 48128
= 48129 334
= 48128 1
+ 51 48104
+ 1 48132
spec 15752 48104 15754
+ 48104 51
+ 1 48135
+ 48121 51
+ 5 48137
= 48138 8
= 48137 1
+ 51 48103
+ 1 48141
spec 15752 48103 15754
+ 48103 51
+ 1 48144
+ 48120 51
+ 5 48146
= 48147 8
= 48146 1
+ 51 48102
+ 1 48150
spec 15752 48102 15754
+ 48102 51
+ 1 48153
+ 48119 51
+ 5 48155
= 48156 8
= 48155 1
+ 51 48101
+ 48092 48159
+ 955 334
+ 955 1
+ 51 48162
= 48161 48163
+ 46842 8
+ 46842 1
+ 5 48166
= 48165 48167
all 48168
spec 34 48092 5592
spec 48169 51 48170
spec 48164 48101 48171
+ 48101 51
+ 48092 48173
+ 48118 51
+ 955 48175
= 48176 48162
= 48175 1
+ 51 48100
+ 48092 48179
spec 48164 48100 48171
+ 48100 51
+ 48092 48182
+ 48117 51
+ 955 48184
= 48185 48162
= 48184 1
+ 51 48093
+ 48092 48188
spec 48164 48093 48171
+ 48093 51
+ 48092 48191
+ 956 51
+ 955 48193
= 48194 48162
+ 956 1
+ 1 956
= 48196 48197
spec 15 48093 5592
spec 48198 51 48199
refl 48192
law 48201
subst 48195 48191 48188 48200 48202
+ 48117 1
+ 955 48196
= 48204 48205
+ 46842 5
+ 48207 1
= 48208 48165
all 48209
spec 23 48092 5592
spec 48210 48093 48211
spec 48206 51 48212
subst 48187 48192 48189 48203 48213
subst 48187 48189 48179 48190 48214
refl 48183
law 48216
subst 48186 48182 48179 48215 48217
+ 48118 1
+ 955 48204
= 48219 48220
spec 48210 48100 48211
spec 48221 51 48222
subst 48178 48183 48180 48218 48223
subst 48178 48180 48159 48181 48224
refl 48174
law 48226
subst 48177 48173 48159 48225 48227
+ 48119 1
+ 955 48219
= 48229 48230
spec 48210 48101 48211
spec 48231 51 48232
subst 48158 48174 48160 48228 48233
subst 48158 48160 48150 48172 48234
refl 48154
law 48236
subst 48157 48153 48150 48235 48237
+ 48120 1
+ 5 48229
= 48239 48240
spec 22 48102 15783
spec 48241 51 48242
subst 48149 48154 48151 48238 48243
subst 48149 48151 48141 48152 48244
refl 48145
law 48246
subst 48148 48144 48141 48245 48247
+ 48121 1
+ 5 48239
= 48249 48250
spec 22 48103 15783
spec 48251 51 48252
subst 48140 48145 48142 48248 48253
subst 48140 48142 48132 48143 48254
refl 48136
law 48256
subst 48139 48135 48132 48255 48257
+ 48122 1
+ 5 48249
= 48259 48260
spec 22 48104 15783
spec 48261 51 48262
subst 48131 48136 48133 48258 48263
subst 48131 48133 48106 48134 48264
refl 48127
law 48266
subst 48130 48126 48106 48265 48267
+ 48123 1
+ 51 48259
= 48269 48270
spec 20409 48105 20410
spec 48271 51 48272
subst 48125 48127 48107 48268 48273
s 48106
= 1 48124
+ 48106 0
s 48277
+ 48123 0
s 48279
= 48280 208
add0 48106
law 48282
refl 48278
law 48284
subst 48281 48277 48106 48283 48285
addS 48106 0
law 48287
subst 48125 48278 48275 48286 48288
refl 48116
law 48290
subst 48276 48116 48275 48289 48291
= 48113 208
= 48112 1
+ 1 48092
+ 1 48295
+ 51 48296
* 334 48297
+ 5 955
+ 5 48299
+ 51 48300
* 15530 48301
= 48302 1
+ 1 48101
+ 48297 48304
+ 5 48118
+ 48301 48306
= 48307 1
+ 48296 48304
+ 51 48309
+ 48300 48306
+ 51 48311
= 48312 334
= 48311 1
+ 48295 48304
+ 1 48315
+ 48299 48306
+ 5 48317
= 48318 8
= 48317 1
+ 48092 48304
+ 1 48321
+ 955 48306
+ 5 48323
= 48324 8
+ 955 8
+ 5 48162
= 48326 48327
spec 48169 1 48170
spec 48328 48101 48329
refl 48322
law 48331
subst 48325 48321 48103 48330 48332
+ 48299 1
= 48334 48327
spec 22 48092 15783
spec 48335 48304 48336
subst 48320 48322 48104 48333 48337
refl 48316
law 48339
subst 48319 48315 48104 48338 48340
+ 48300 1
+ 5 48334
= 48342 48343
spec 22 48295 15783
spec 48344 48304 48345
subst 48314 48316 48105 48341 48346
refl 48310
law 48348
subst 48313 48309 48105 48347 48349
+ 48301 1
+ 51 48342
= 48351 48352
spec 20409 48296 20410
spec 48353 48304 48354
subst 48308 48310 48106 48350 48355
* 51 48297
* 1 48297
+ 48357 48358
* 51 48301
* 5 48301
+ 48360 48361
= 48362 1
+ 48297 48358
+ 48301 48361
= 48365 48351
= 48361 1
* 1 48296
+ 52 48368
* 5 48300
+ 45075 48370
= 48371 1
+ 1 48368
+ 5 48370
= 48374 8
= 48370 1
* 1 48295
+ 48092 48377
* 5 48299
+ 955 48379
= 48380 48162
* 5 8
+ 955 59
= 48382 48383
spec 73 1 45127
spec 48384 48092 48385
refl 48378
law 48387
subst 48381 48377 48100 48386 48388
spec 48384 48295 48385
subst 48376 48378 48101 48389 48390
refl 48373
law 48392
subst 48375 48368 48101 48391 48393
+ 1 48370
= 48371 48395
refl 48369
law 48397
subst 48396 52 1 45135 48398
subst 48372 48373 48304 48394 48399
spec 45142 48296 45143
subst 48367 48369 48304 48400 48401
refl 48364
law 48403
subst 48366 48358 48304 48402 48404
+ 1 48361
= 48362 48406
= 48360 1
* 51 48296
+ 25276 48409
* 51 48300
+ 25276 48411
= 48412 1
+ 51 48409
+ 51 48411
= 48415 334
= 48411 1
* 51 48295
+ 55 48418
* 51 48299
+ 248 48420
= 48421 1
+ 1 48418
+ 5 48420
= 48424 8
= 48420 1
* 51 48092
+ 55 48427
* 51 955
+ 248 48429
= 48430 1
+ 1 48427
+ 5 48429
= 48433 8
spec 56 48092 5592
refl 48432
law 48436
subst 48434 48427 48092 48435 48437
+ 1 48429
= 48430 48439
refl 48428
law 48441
subst 48440 55 1 25786 48442
subst 48431 48432 48295 48438 48443
spec 25299 1 25300
spec 25298 48092 48445
subst 48426 48428 48295 48444 48446
refl 48423
law 48448
subst 48425 48418 48295 48447 48449
+ 1 48420
= 48421 48451
refl 48419
law 48453
subst 48452 55 1 25786 48454
subst 48422 48423 48296 48450 48455
spec 25298 48295 48445
subst 48417 48419 48296 48456 48457
refl 48414
law 48459
subst 48416 48409 48296 48458 48460
+ 1 48411
= 48412 48462
refl 48410
law 48464
subst 48463 25276 51 25288 48465
subst 48413 48414 48297 48461 48466
spec 25295 48296 25301
subst 48408 48410 48297 48467 48468
refl 48359
law 48470
subst 48407 48357 48297 48469 48471
subst 48363 48364 48305 48405 48472
spec 25314 1 25315
spec 25313 48297 48474
subst 48303 48359 48305 48473 48475
subst 48303 48305 48106 48356 48476
* 334 48108
* 15530 48111
= 48479 25311
= 48111 1
* 334 334
* 15530 15530
= 48483 1
+ 334 48295
spec 20408 48295 47407
* 1 334
+ 25293 48487
* 51 15530
* 5 15530
+ 48489 48490
= 48491 1
+ 334 48487
+ 15530 48490
= 48494 20407
= 48490 1
+ 52 48092
+ 45075 955
+ 1 955
= 48498 48499
refl 48497
law 48501
subst 48500 52 1 45135 48502
spec 45142 1 45143
subst 48496 48497 48295 48503 48504
refl 48493
law 48506
subst 48495 48487 48295 48505 48507
+ 1 48490
= 48491 48509
= 48489 1
+ 25276 248
= 48512 1
+ 51 55
+ 51 248
= 48515 334
refl 48514
law 48517
subst 48516 55 1 25786 48518
+ 1 248
= 48512 48520
refl 25294
law 48522
subst 48521 25276 51 25288 48523
subst 48513 48514 334 48519 48524
spec 25295 1 25301
subst 48511 25294 334 48525 48526
refl 48488
law 48528
subst 48510 25293 334 48527 48529
subst 48492 48493 48485 48508 48530
spec 25313 334 48474
subst 48484 48488 48485 48531 48532
subst 48484 48485 48297 48486 48533
* 334 208
* 15530 6
= 48536 25311
refl 48535
law 48538
subst 48537 208 334 38753 48539
* 1 6
= 48111 48541
refl 48108
law 48543
subst 48542 208 334 38753 48544
subst 48481 48535 48482 48540 48545
subst 48481 48482 48297 48534 48546
refl 48478
law 48548
subst 48480 48108 48297 48547 48549
* 1 48111
= 48112 48551
refl 48109
law 48553
subst 48552 208 334 38753 48554
subst 48294 48478 48298 48550 48555
subst 48294 48298 48106 48477 48556
refl 48110
law 48558
subst 48293 48109 48106 48557 48559
subst 48115 48275 48116 48292 48560
subst 48115 48116 48107 48274 48561
subst 48114 48110 48107 48562 48559
+ 51 334
+ 51 48295
* 48564 48565
+ 51 15530
+ 51 48299
* 48567 48568
= 48569 1
+ 1 48304
+ 51 48571
+ 48565 48572
+ 5 48306
+ 51 48574
+ 48568 48575
= 48576 1
+ 48295 48572
+ 51 48578
+ 48299 48575
+ 51 48580
= 48581 334
= 48580 1
+ 48092 48572
+ 1 48584
+ 955 48575
+ 5 48586
= 48587 8
= 48586 1
+ 48092 48571
+ 51 48590
+ 955 48574
+ 51 48592
= 48593 334
= 48592 1
spec 48328 48304 48329
subst 48595 48322 48104 48333 48596
refl 48591
law 48598
subst 48594 48590 48104 48597 48599
spec 48164 48571 48171
subst 48589 48591 48132 48600 48601
refl 48585
law 48603
subst 48588 48584 48132 48602 48604
spec 48335 48572 48336
subst 48583 48585 48133 48605 48606
subst 48583 48133 48106 48134 48607
refl 48579
law 48609
subst 48582 48578 48106 48608 48610
+ 48568 1
+ 51 48334
= 48612 48613
spec 20409 48295 20410
spec 48614 48572 48615
subst 48577 48579 48107 48611 48616
* 51 48565
* 334 48565
+ 48618 48619
* 51 48568
* 15530 48568
+ 48621 48622
= 48623 1
+ 48565 48619
+ 48568 48622
= 48626 48612
= 48622 1
+ 1 48100
+ 48565 48629
+ 5 48117
+ 48568 48631
= 48632 1
+ 48295 48629
+ 51 48634
+ 48299 48631
+ 51 48636
= 48637 334
= 48636 1
+ 48092 48629
+ 1 48640
+ 955 48631
+ 5 48642
= 48643 8
spec 48328 48100 48329
refl 48641
law 48646
subst 48644 48640 48304 48645 48647
spec 48335 48629 48336
subst 48639 48641 48571 48648 48649
refl 48635
law 48651
subst 48638 48634 48571 48650 48652
spec 48614 48629 48615
subst 48633 48635 48572 48653 48654
* 1 48565
+ 48618 48656
* 5 48568
+ 48621 48658
= 48659 1
+ 48565 48656
+ 48568 48658
= 48662 48612
= 48658 1
+ 52 48377
+ 45075 48379
= 48666 1
+ 1 48377
+ 5 48379
= 48669 8
refl 48668
law 48671
subst 48670 48377 48100 48386 48672
+ 1 48379
= 48666 48674
refl 48665
law 48676
subst 48675 52 1 45135 48677
subst 48667 48668 48629 48673 48678
spec 45142 48295 45143
subst 48664 48665 48629 48679 48680
refl 48661
law 48682
subst 48663 48656 48629 48681 48683
+ 1 48658
= 48659 48685
= 48621 1
+ 25276 48418
+ 25276 48420
= 48689 1
+ 51 48418
+ 51 48420
= 48692 334
refl 48691
law 48694
subst 48693 48418 48295 48447 48695
= 48689 48451
refl 48688
law 48698
subst 48697 25276 51 25288 48699
subst 48690 48691 48565 48696 48700
spec 25295 48295 25301
subst 48687 48688 48565 48701 48702
refl 48657
law 48704
subst 48686 48618 48565 48703 48705
subst 48660 48661 48630 48684 48706
spec 25313 48565 48474
subst 48628 48657 48630 48707 48708
subst 48628 48630 48572 48655 48709
refl 48625
law 48711
subst 48627 48619 48572 48710 48712
+ 1 48622
= 48623 48714
refl 48620
law 48716
subst 48715 48618 48565 48703 48717
subst 48624 48625 48573 48713 48718
* 48567 1
+ 55 25311
= 48720 48721
spec 25314 334 25315
spec 48722 48565 48723
subst 48570 48620 48573 48719 48724
subst 48570 48573 48107 48617 48725
* 208 1
s 48727
* 48564 48728
* 48567 48097
= 48730 48720
= 48097 1
+ 48295 51
+ 48299 51
= 48734 1
+ 51 48092
+ 1 48736
spec 15752 48092 15754
+ 48092 51
+ 1 48739
+ 955 51
+ 5 48741
= 48742 8
= 48162 48499
spec 15 48092 5592
spec 48744 51 48745
refl 48740
law 48747
subst 48743 48739 48736 48746 48748
spec 48335 51 48336
subst 48735 48740 48737 48749 48750
subst 48735 48737 48565 48738 48751
s 48295
= 1 48734
+ 48295 0
s 48755
+ 48299 0
s 48757
= 48758 208
add0 48295
law 48760
refl 48756
law 48762
subst 48759 48755 48295 48761 48763
addS 48295 0
law 48765
subst 48735 48756 48753 48764 48766
refl 48733
law 48768
subst 48754 48733 48753 48767 48769
= 48097 208
= 48096 1
* 334 1
* 15530 5
= 48774 1
+ 55 48092
+ 248 955
= 48777 48499
refl 48776
law 48779
subst 48778 55 1 25786 48780
spec 25313 1 48474
subst 48775 48776 48295 48781 48782
= 48096 64
refl 48727
law 48785
subst 48784 208 334 38753 48786
subst 48772 48773 48295 48783 48787
refl 48728
law 48789
subst 48771 48727 48295 48788 48790
subst 48732 48753 48733 48770 48791
subst 48732 48733 48565 48752 48792
refl 48729
law 48794
subst 48731 48728 48565 48793 48795
* 1 48097
= 48098 48797
s 208
= 26946 1
+ 334 51
+ 15530 51
= 48802 1
+ 51 4233
+ 51 15522
= 48805 334
refl 48804
law 48807
subst 48806 4233 334 15694 48808
spec 20408 51 47407
subst 48803 48804 48564 48809 48810
s 334
= 1 48802
+ 334 0
s 48814
+ 15530 0
s 48816
= 48817 208
add0 334
law 48819
refl 48815
law 48821
subst 48818 48814 334 48820 48822
addS 334 0
law 48824
subst 48803 48815 48812 48823 48825
refl 48801
law 48827
subst 48813 48801 48812 48826 48828
= 26946 208
refl 48799
law 48831
subst 48830 208 334 38753 48832
subst 48800 48812 48801 48829 48833
subst 48800 48801 48564 48811 48834
* 48799 48728
refl 48836
law 48837
subst 48798 48799 48564 48835 48838
subst 48099 48729 48566 48796 48839
subst 48099 48566 48107 48726 48840
subst 48099 48107 48110 48563 48841
subst 48095 208 5 37049 48842
mp 48088 48089 48843
intro 48844
mp 48085 5592 48845
intro 48846
gen 48847
mp 211 37042 48848
intro 48849
dne 48850
intro 48851
gen 48852
mp 963 48079 48853
intro 48854
mp 207 42075 28211
intro 48856
gen 48857
mp 954 48855 48858
intro 48859
imp 1293 938
imp 338 48861
all 48862
imp 48863 942
imp 48864 89
imp 48865 89
imp 338 48866
imp 48867 89
imp 48868 89
all 48869
imp 48870 89
imp 950 48871
all 48872
imp 1335 938
imp 338 48874
all 48875
imp 48876 215
imp 48877 89
imp 48878 89
imp 338 48879
imp 48880 89
imp 48881 89
all 48882
imp 48883 89
ind 950
= 59 183
imp 48886 89
all 48887
imp 48888 89
imp 1335 48889
imp 338 48890
all 48891
imp 117 89
imp 48892 48893
imp 48894 89
imp 48895 89
imp 513 48896
imp 48897 89
spec 48882 208 5592
mp 513 5592 47376
spec 14496 0 19481
mp 338 48901 5592
mp 1335 48902 5592
mp 1332 42220 48903
intro 48904
dne 48905
intro 48906
intro 48907
gen 48908
mp 48892 5592 48909
mp 117 48910 44432
intro 48911
mp 48895 48900 48912
intro 48913
mp 48898 48899 48914
intro 48915
mp 48884 48885 48916
imp 42380 938
imp 338 48918
all 48919
imp 48920 18683
imp 48921 89
imp 48922 89
imp 338 48923
imp 48924 89
imp 48925 89
all 48926
imp 48927 89
* 5 183
= 334 48929
imp 48930 89
all 48931
imp 48932 89
* 17 359
= 59 48934
imp 48935 89
all 48936
imp 48937 89
imp 1293 48938
imp 338 48939
all 48940
= 128 48929
imp 48942 89
all 48943
imp 48944 89
imp 48945 89
imp 48941 48946
imp 48947 89
imp 48948 89
imp 48933 48949
imp 48950 89
spec 48926 48541 5592
spec 846 1 5592
spec 845 6 48953
mp 338 48954 5592
mp 1289 48955 42414
mp 48933 5592 48956
= 1 183
imp 48958 89
spec 33820 183 33822
imp 592 1023
imp 338 48961
spec 48962 1 5592
mp 338 48963 5592
spec 925 17 34433
spec 224 183 46723
mp 1293 48966 5592
mp 48959 48967 5592
mp 658 48965 48968
mp 481 48964 48969
mp 938 48960 48970
mp 48938 5592 48971
intro 48972
= 64 48929
spec 48936 5 5592
= 2063 48934
subst 1631 1 183 5592 16185
* 1 359
= 646 48978
spec 66 183 5592
spec 48979 5 48980
subst 48976 183 1 48977 48981
mp 48974 48975 48982
intro 48983
mp 48938 5592 48984
intro 48985
mp 48959 48973 48986
intro 48987
dne 48988
intro 48989
intro 48990
gen 48991
mp 48941 5592 48992
= 8 48929
imp 48994 89
all 48995
imp 48996 89
spec 19629 1 19630
spec 40699 48541 48998
mp 136 48999 5592
spec 933 1 5592
spec 932 6 49001
mp 1289 49002 42414
mp 48997 49000 49003
mp 48945 48993 49004
intro 49005
mp 48948 48957 49006
intro 49007
mp 48951 48952 49008
intro 49009
intro 49010
mp 136 5592 5592
intro 49012
intro 49013
mp 943 5592 49014
intro 49015
dne 49016
mp 136 49011 49017
intro 49018
mp 941 5592 5592
intro 49020
intro 49021
mp 943 5592 49022
intro 49023
dne 49024
mp 941 49019 49025
intro 49026
mp 944 5592 5592
intro 49028
intro 49029
mp 946 5592 49030
intro 49031
dne 49032
mp 944 49027 49033
intro 49034
mp 946 5592 43809
intro 49036
dne 49037
mp 338 49035 49038
intro 49039
mp 947 49040 5592
mp 48928 5592 49041
intro 49042
gen 49043
mp 949 5592 49044
intro 49045
dne 49046
intro 49047
gen 49048
mp 48873 48917 49049
gen 49050
mp 952 48860 49051
intro 49052
+ 21496 1
= 49054 69
imp 49055 89
all 49056
imp 49057 89
= 25 21496
imp 49059 89
all 49060
imp 49061 89
= 128 21498
imp 49063 89
all 49064
imp 49065 89
+ 21498 1
= 49067 5
imp 49068 89
all 49069
imp 49070 89
imp 49071 136
imp 49066 49072
spec 40700 45075 40701
spec 49073 59 49074
= 5 45075
imp 2491 136
spec 125 5 5592
spec 49077 45075 49078
= 1 21496
refl 45075
law 49081
subst 49080 45075 5 41263 49082
mp 49076 49079 49083
mp 49062 49075 49084
= 49067 163
imp 49086 89
all 49087
imp 49088 89
imp 338 49089
imp 18609 49090
all 21221
= 21223 163
imp 49093 89
all 49094
imp 49095 89
imp 123 49096
imp 35025 49097
all 49098
all 49099
spec 172 5 5592
spec 49100 5 49101
spec 49092 51 49102
spec 49091 1 49103
mp 34329 49104 34347
mp 338 49105 5592
mp 49058 49085 49106
intro 49107
gen 49108
gen 49109
mp 934 49053 49110
intro 49111
+ 16937 1
= 49113 15522
imp 49114 89
all 49115
imp 49116 89
= 15672 18
imp 49118 89
all 49119
imp 49120 89
imp 49121 2048
all 49122
spec 181 5 5592
spec 49123 1 49124
spec 179 51 49125
= 184 15522
imp 49127 89
all 49128
imp 49129 89
= 49113 183
imp 49131 89
all 49132
imp 49133 89
+ 20418 1
= 49135 359
imp 49136 89
all 49137
imp 49138 89
= 49135 5
imp 49140 89
all 49141
imp 49142 89
imp 12590 49143
imp 49139 49144
+ 15798 1
= 49146 17
imp 49147 89
all 49148
imp 49149 89
= 49146 5
imp 49151 89
all 49152
imp 49153 89
imp 123 49154
imp 49150 49155
all 49156
spec 140 15522 5592
spec 49157 6 49158
spec 49145 4233 49159
= 15522 6
imp 20996 49143
spec 125 15522 5592
spec 49162 6 49163
refl 6
law 49165
subst 48958 6 15530 21010 49166
subst 20996 15530 6 49167 16941
mp 49161 49164 49168
mp 49134 49160 49169
= 7 15522
imp 49171 89
all 49172
imp 49173 89
imp 201 12590
imp 35033 49175
spec 19676 208 19677
spec 49176 4233 49177
mp 188 49178 5592
= 208 4233
spec 38728 4233 38729
subst 38733 4233 334 15694 38744
subst 38727 334 4233 49182 38753
mp 49180 49181 49183
mp 49174 49179 49184
mp 49130 49170 49185
mp 49117 49126 49186
intro 49187
gen 49188
gen 49189
mp 927 49112 49190
intro 49191
= 1941 964
imp 49193 89
all 49194
imp 49195 89
* 127 64
= 49197 69
spec 49194 64 5592
* 142 1336
= 49200 1
* 912 5
* 2383 17
= 49203 2063
refl 49202
law 49205
subst 49204 912 17 5592 49206
= 1 49203
spec 30344 5 33370
subst 49208 49202 49197 49209 49206
subst 49201 49202 69 49207 49210
mp 49198 49199 49211
intro 49212
mp 49196 5592 49213
intro 49214
gen 49215
mp 915 5592 49216
intro 49217
dne 49218
intro 49219
gen 49220
gen 49221
gen 49222
mp 924 49192 49223
intro 49224
= 7 385
imp 49226 89
all 49227
imp 49228 89
= 360 283
imp 49230 89
all 49231
imp 49232 89
imp 49233 89
imp 481 49234
imp 49235 89
imp 49236 89
imp 3437 49237
imp 49238 89
imp 49239 89
all 49240
imp 49241 89
imp 417 49242
imp 525 49243
imp 49244 89
imp 3426 49245
imp 49246 89
imp 49247 89
imp 3425 49248
imp 49249 89
imp 889 49250
imp 219 49251
imp 827 49252
imp 417 49253
imp 525 49254
imp 1999 5010
imp 49256 89
imp 49257 89
all 49258
imp 49259 89
imp 529 49260
imp 1529 49261
imp 49262 89
imp 536 49263
imp 49264 89
imp 49265 89
imp 3495 49266
imp 49267 89
imp 49233 49268
imp 481 49269
imp 1423 49270
imp 529 49271
imp 1529 49272
all 49273
= 593 340
imp 49275 89
all 49276
imp 49277 89
imp 49278 89
imp 592 49279
imp 49280 89
imp 49281 89
imp 2199 49282
imp 49283 89
imp 49284 89
all 49285
imp 49286 89
imp 529 49287
imp 2165 49288
imp 49289 89
imp 536 49290
imp 49291 89
imp 49292 89
imp 2184 49293
imp 49294 89
imp 42096 49295
imp 481 49296
imp 4023 49297
imp 529 49298
imp 2165 49299
all 49300
all 49301
spec 622 17 5592
spec 49302 1 49303
spec 49274 5 49304
spec 49255 1 49305
mp 413 49306 5592
imp 827 338
imp 1423 338
all 49309
spec 865 17 5592
mp 529 49311 19778
spec 49310 5 49312
spec 49308 1 49313
mp 861 49314 5592
mp 338 49307 49315
mp 861 49316 5592
mp 107 49317 38823
= 38704 385
imp 49319 89
all 49320
imp 49321 89
spec 38722 2063 38724
mp 38712 49323 38755
= 4460 385
imp 49325 89
all 49326
imp 49327 89
= 38704 163
imp 49329 89
all 49330
imp 49331 89
= 14395 161
imp 49333 89
all 49334
imp 49335 89
imp 21199 38720
imp 49336 49337
spec 38786 70 38787
spec 49338 2063 49339
= 14395 2383
imp 49341 89
all 49342
imp 49343 89
imp 123 49344
imp 417 49345
imp 525 49346
all 38796
spec 14412 17 14413
spec 49348 1 49349
spec 49347 1 49350
mp 413 49351 5592
mp 338 49352 49315
mp 107 49353 38823
mp 49332 49340 49354
spec 42049 2063 42050
mp 26771 49356 33920
mp 49328 49355 49357
mp 49322 49324 49358
mp 49229 49318 49359
intro 49360
intro 49361
gen 49362
gen 49363
gen 49364
mp 911 49225 49365
intro 49366
+ 47457 1
= 49368 163
imp 49369 89
all 49370
imp 49371 89
= 872 47457
imp 49373 89
all 49374
imp 49375 89
= 1434 39225
imp 49377 89
all 49378
imp 49379 89
+ 39225 1
= 49381 5
imp 49382 89
all 49383
imp 49384 89
= 1434 5
imp 49386 89
all 49387
imp 49388 89
imp 49385 49389
imp 49380 49390
= 41368 17
imp 49392 89
all 49393
imp 49394 89
= 41368 5
imp 49396 89
all 49397
imp 49398 89
imp 123 49399
imp 49395 49400
all 49401
spec 140 46836 5592
spec 49402 10205 49403
spec 49391 70 49404
+ 161 51
+ 49406 1
= 49407 47457
imp 49408 89
all 49409
imp 49410 89
= 872 49406
imp 49412 89
all 49413
imp 49414 89
+ 1432 51
= 1434 49416
imp 49417 89
all 49418
imp 49419 89
+ 49416 1
= 49421 5
imp 49422 89
all 49423
imp 49424 89
imp 49425 49389
imp 49420 49426
+ 163 51
spec 49402 49428 49403
spec 49427 10205 49429
= 46836 49428
= 871 1
imp 49432 49389
spec 125 46836 5592
spec 49433 49428 49434
= 1 49406
= 49406 1
spec 47644 51 47645
= 49406 4233
refl 49428
law 49440
subst 49439 163 385 30355 49441
subst 49437 47028 46856 49438 49442
subst 49436 49428 46856 49443 49441
s 385
+ 2599 51
= 1 49446
= 49446 1
+ 2599 0
s 49449
= 49450 208
add0 385
law 49452
refl 47034
law 49454
subst 49451 47033 385 49453 49455
addS 385 0
law 49457
subst 49448 47034 49445 49456 49458
refl 47028
law 49460
subst 49447 47028 49445 49459 49461
= 871 208
refl 46836
law 49464
subst 49463 163 385 30355 49465
subst 49432 49445 47028 49462 49466
subst 49432 47028 46856 49438 49467
subst 49432 46856 49428 49444 49468
mp 49431 49435 49469
mp 49415 49430 49470
+ 161 17
+ 49472 1
= 49473 47457
imp 49474 89
all 49475
imp 49476 89
= 49407 49472
imp 49478 89
all 49479
imp 49480 89
+ 1432 127
= 49421 49482
imp 49483 89
all 49484
imp 49485 89
+ 49482 1
= 49487 5
imp 49488 89
all 49489
imp 49490 89
imp 49491 49425
imp 49486 49492
+ 4899 51
+ 49494 1
= 49495 17
imp 49496 89
all 49497
imp 49498 89
= 49495 5
imp 49500 89
all 49501
imp 49502 89
imp 123 49503
imp 49499 49504
all 49505
+ 163 5
spec 140 49428 5592
spec 49506 49507 49508
spec 49493 10205 49509
= 162 161
imp 49511 89
all 49512
imp 49513 89
= 4977 1432
imp 49515 89
all 49516
imp 49517 89
+ 1432 5
= 49421 49519
imp 49520 89
all 49521
imp 49522 89
imp 338 49523
imp 49518 49524
= 4900 4899
imp 49526 89
all 49527
imp 49528 89
+ 4899 17
+ 49530 1
= 49531 22576
imp 49532 89
all 49533
imp 49534 89
imp 123 49535
imp 49529 49536
all 49537
= 16974 127
imp 49539 89
all 49540
imp 49541 89
+ 22577 1
= 49543 150
imp 49544 89
all 49545
imp 49546 89
imp 123 49547
imp 49542 49548
all 49549
all 49550
spec 159 163 5592
spec 49551 163 49552
spec 49538 51 49553
spec 49525 5 49554
spec 107 163 5592
mp 49514 49555 49556
mp 417 49557 5592
mp 49481 49510 49558
= 49507 10205
= 49472 1
imp 49561 49491
spec 125 49507 5592
spec 49562 10205 49563
= 1 47457
subst 49565 10205 47766 47902 47900
+ 385 5
spec 47644 5 47645
= 49472 42
refl 49507
law 49570
subst 49569 163 385 30355 49571
subst 49561 49567 47766 49568 49572
subst 49561 47766 10205 49566 49573
mp 49560 49564 49574
mp 49477 49559 49575
mp 49411 49471 49576
mp 49376 49405 49577
= 49381 2383
imp 49579 89
all 49580
imp 49581 89
imp 136 49582
imp 5379 49583
* 778 17
+ 49585 1
= 49586 2351
imp 49587 89
all 49588
imp 49589 89
imp 123 49590
imp 5889 49591
all 49592
+ 28570 1
= 49594 163
imp 49595 89
all 49596
imp 49597 89
imp 123 49598
imp 19987 49599
all 49600
all 49601
spec 172 359 5592
spec 49602 17 49603
spec 49593 5 49604
spec 49584 1 49605
mp 870 49606 5592
mp 123 49607 5592
mp 49372 49578 49608
intro 49609
intro 49610
intro 49611
gen 49612
gen 49613
gen 49614
gen 49615
mp 883 49367 49616
intro 49617
imp 813 338
all 49619
imp 863 49620
all 49621
imp 750 338
all 49623
ind 863
imp 384 751
spec 753 5 5592
spec 49626 1 49627
mp 750 49628 5592
subst 1631 1 51 49629 16185
spec 107 51 5592
subst 338 51 1 49630 49631
intro 49632
gen 49633
mp 49624 49625 49634
= 5 4026
imp 49636 89
imp 3437 49637
imp 49638 89
imp 49639 89
all 49640
imp 49641 89
imp 41723 49642
imp 41309 89
imp 41143 49644
all 49645
spec 838 17 5592
spec 49646 5 49647
spec 49643 1 49648
mp 813 49649 5592
mp 829 5592 5592
intro 49651
intro 49652
mp 831 5592 49653
intro 49654
dne 49655
subst 1639 5 828 49656 6713
spec 845 127 48953
imp 3437 338
spec 49659 1 5592
mp 827 5592 5592
intro 49661
intro 49662
mp 831 5592 49663
intro 49664
dne 49665
mp 827 49660 49666
mp 338 49658 49667
mp 975 49668 5592
subst 338 828 5 49657 49669
mp 417 5592 49670
intro 49671
gen 49672
mp 834 49650 49673
intro 49674
dne 49675
intro 49676
gen 49677
intro 49678
gen 49679
mp 49622 49635 49680
intro 49681
gen 49682
mp 866 49618 49683
intro 49684
+ 25276 1
= 49686 69
imp 49687 89
all 49688
imp 49689 89
= 334 25276
imp 49691 89
all 49692
imp 49693 89
= 49686 5
imp 49695 89
all 49696
imp 49697 89
imp 49698 338
imp 49694 49699
spec 14497 25276 14498
spec 49700 59 49701
= 51 25276
= 51 1
imp 49704 338
spec 125 51 5592
spec 49705 25276 49706
= 1 25276
refl 25276
law 49709
subst 49708 25276 51 25288 49710
mp 49703 49707 49711
mp 49694 49702 49712
= 49686 163
imp 49714 89
all 49715
imp 49716 89
imp 338 49717
imp 529 49718
= 44630 2383
imp 49720 89
all 49721
imp 49722 89
imp 123 49723
imp 975 49724
all 49725
spec 44645 5 44646
spec 49726 51 49727
spec 49719 1 49728
mp 417 49729 5592
mp 338 49730 5592
mp 49690 49713 49731
intro 49732
intro 49733
gen 49734
gen 49735
mp 847 49685 49736
intro 49737
imp 41764 89
= 127 19856
imp 49740 89
imp 2042 49741
imp 49742 89
imp 49743 89
all 49744
imp 49745 89
= 142 26116
imp 49747 89
imp 3697 49748
imp 49749 89
imp 49750 89
all 49751
imp 49752 89
spec 49751 1 5592
= 425 549
imp 49755 89
all 49756
imp 49757 89
imp 49758 89
imp 548 49759
imp 49760 89
imp 31407 49761
imp 1474 49762
all 49763
all 49764
imp 49765 31431
imp 49766 89
imp 49767 89
imp 31400 49768
imp 49769 89
imp 49770 89
all 49771
imp 49772 89
spec 2040 17 5592
= 433 31455
imp 49775 89
all 49776
imp 49777 89
+ 31460 431
= 282 49779
imp 49780 89
all 49781
imp 49782 89
imp 49783 89
imp 49778 49784
imp 49785 89
imp 1238 49786
imp 540 49787
all 49788
all 49789
imp 49790 31370
imp 49791 89
imp 49792 89
imp 31453 49793
imp 49794 89
spec 49771 5 5592
= 544 31499
imp 49797 89
all 49798
imp 49799 89
+ 31504 542
= 425 49801
imp 49802 89
all 49803
imp 49804 89
imp 49805 89
imp 49800 49806
imp 49807 89
imp 31496 49808
imp 31483 49809
= 1541 31516
imp 49811 89
all 49812
imp 49813 89
+ 31521 1539
= 339 49815
imp 49816 89
all 49817
imp 49818 89
imp 49819 89
imp 49814 49820
imp 49821 89
imp 1114 49822
imp 19913 49823
all 49824
spec 49825 5 5592
spec 49810 1 49826
mp 31047 49827 31545
mp 1238 49828 5592
intro 49829
intro 49830
gen 49831
gen 49832
mp 49790 5592 49833
mp 31369 49834 5592
intro 49835
mp 49792 31479 49836
intro 49837
mp 49795 49796 49838
intro 49839
mp 49773 49774 49840
intro 49841
mp 2042 5592 49842
= 723 31564
imp 49844 89
all 49845
imp 49846 89
+ 31569 721
= 127 49848
imp 49849 89
all 49850
imp 49851 89
imp 49852 89
imp 49847 49853
imp 49854 89
spec 31618 19856 31687
mp 31589 49856 5592
= 342 31591
imp 49858 89
all 49859
imp 49860 89
+ 31596 340
= 142 49862
imp 49863 89
all 49864
imp 49865 89
imp 49866 89
imp 49861 49867
imp 49868 89
imp 31704 49869
imp 27388 49870
imp 31047 49787
all 49872
spec 49873 142 5592
spec 49871 1 49874
mp 27384 49875 27393
mp 31369 49876 5592
mp 49855 49857 49877
mp 49740 49843 49878
intro 49879
mp 49743 49754 49880
intro 49881
mp 49753 5592 49882
intro 49883
gen 49884
mp 31371 31385 49885
intro 49886
dne 49887
intro 49888
mp 803 5592 31740
intro 49890
dne 49891
mp 801 49889 49892
intro 49893
mp 785 5592 5592
intro 49895
intro 49896
mp 803 5592 49897
intro 49898
dne 49899
mp 785 49894 49900
intro 49901
mp 804 5592 5592
intro 49903
intro 49904
mp 806 5592 49905
intro 49906
dne 49907
mp 804 49902 49908
intro 49909
mp 806 5592 31764
intro 49911
dne 49912
mp 262 49910 49913
intro 49914
mp 807 49915 5592
mp 49746 5592 49916
intro 49917
gen 49918
mp 809 5592 49919
intro 49920
dne 49921
mp 49739 5592 49922
intro 49923
gen 49924
mp 812 5592 49925
intro 49926
dne 49927
intro 49928
gen 49929
gen 49930
gen 49931
mp 839 49738 49932
intro 49933
imp 681 89
all 49935
+ 1062 5
= 49937 17
imp 49938 89
all 49939
imp 49940 89
imp 49941 89
imp 705 49942
imp 49943 89
imp 49944 89
all 49945
imp 49946 89
* 208 5
spec 765 49948 5592
spec 49947 17 49949
imp 713 89
all 49951
imp 49952 89
spec 49951 1 5592
= 49937 282
imp 49955 89
all 49956
imp 49957 89
imp 49958 89
imp 705 49959
imp 49960 89
imp 49961 713
* 988 1
+ 49963 5
= 49964 425
imp 49965 89
all 49966
imp 49967 89
imp 49968 89
imp 39326 49969
imp 49970 89
imp 49971 39335
all 49972
= 674 339
imp 49974 89
all 49975
imp 49976 89
imp 49977 89
imp 272 49978
imp 49979 89
= 339 274
imp 49981 89
all 49982
imp 49983 89
imp 49984 89
imp 272 49985
imp 49986 89
imp 49980 49987
all 49988
all 49989
spec 770 127 5592
spec 49990 17 49991
spec 49973 5 49992
spec 49962 1 49993
mp 681 49994 5592
mp 281 49954 49995
intro 49996
mp 49953 5592 49997
intro 49998
gen 49999
mp 49936 49950 50000
intro 50001
dne 50002
gen 50003
gen 50004
gen 50005
mp 777 49934 50006
intro 50007
mp 272 5592 5592
intro 50009
intro 50010
mp 680 5592 50011
intro 50012
dne 50013
mp 272 5592 50014
mp 678 5592 5592
intro 50016
intro 50017
mp 680 5592 50018
intro 50019
dne 50020
spec 696 1 5592
+ 44537 17
= 50023 42
= 1062 693
spec 66 268 5592
spec 50025 1 50026
refl 674
law 50028
subst 50024 673 273 50027 50029
= 1 50023
subst 50031 674 142 5592 50029
subst 23011 674 274 50030 50032
mp 275 50022 50033
intro 50034
mp 698 5592 50035
intro 50036
gen 50037
mp 677 50021 50038
intro 50039
dne 50040
mp 278 50015 50041
intro 50042
intro 50043
gen 50044
gen 50045
gen 50046
gen 50047
mp 771 50008 50048
intro 50049
= 659 183
imp 50051 89
all 50052
imp 50053 89
imp 50054 89
imp 658 50055
imp 50056 89
imp 50057 89
all 50058
imp 50059 89
imp 764 50060
all 50061
= 37050 0
imp 50063 89
all 50064
imp 50065 89
imp 50066 89
imp 12403 50067
imp 50068 89
imp 50069 89
all 50070
imp 50071 89
ind 764
+ 58 0
= 50074 0
imp 50075 89
all 50076
imp 50077 89
imp 50078 89
imp 513 50079
imp 50080 89
spec 50070 0 5592
* 208 0
+ 50083 0
= 50084 0
spec 50076 0 5592
* 6 0
+ 50087 0
= 50088 1
mul0 208
law 50090
add0 50083
law 50092
subst 50089 50083 0 50091 50093
mp 50085 50086 50094
intro 50095
mp 50078 48900 50096
intro 50097
mp 50081 50082 50098
intro 50099
mp 50072 50073 50100
+ 630 5
= 50102 359
imp 50103 89
all 50104
imp 50105 89
imp 50106 89
imp 34432 50107
imp 50108 89
imp 50109 89
all 50110
imp 50111 89
mp 758 5592 5592
intro 50113
intro 50114
mp 760 5592 50115
intro 50116
dne 50117
+ 31195 5
= 50119 450
imp 50120 89
all 50121
imp 50122 89
imp 50123 89
imp 37076 50124
imp 50125 89
imp 50126 89
all 50127
imp 50128 89
= 6 359
imp 50130 89
= 39534 450
imp 50132 89
all 50133
imp 50134 89
+ 630 183
= 50136 359
imp 50137 89
all 50138
imp 50139 89
imp 50140 89
imp 50135 50141
imp 50142 89
spec 50127 6 5592
imp 20995 89
= 1295 5
imp 50146 89
all 50147
imp 50148 89
imp 50145 50149
imp 12590 50150
spec 225 6 5592
spec 50151 359 50152
mp 43843 50153 5592
mp 50131 50154 5592
mp 50135 5592 50155
+ 646 6
= 50157 183
spec 50138 1 5592
+ 451 183
= 50160 1
s 659
+ 451 17
s 50163
= 50164 208
refl 50162
law 50166
subst 50165 659 17 5592 50167
addS 646 5
law 50169
subst 50161 50162 183 50168 50170
mp 50158 50159 50171
intro 50172
mp 50140 50156 50173
intro 50174
mp 50143 50144 50175
intro 50176
mp 50129 5592 50177
intro 50178
+ 630 0
= 50180 359
imp 50181 89
all 50182
imp 50183 89
imp 50184 89
imp 31301 50185
imp 50186 89
spec 50127 0 5592
spec 513 127 5592
mp 31301 5592 50189
* 359 208
+ 50191 0
= 50192 183
spec 50182 208 5592
* 450 6
+ 50195 0
= 50196 1
+ 646 359
+ 451 450
= 50199 1
+ 64 1
+ 64 183
= 50201 50202
= 1 450
subst 48958 6 359 5592 49166
subst 50204 359 6 50205 21413
+ 58 6
refl 50207
law 50208
subst 50203 6 359 50206 50209
subst 50200 50157 183 50171 50210
mulS 359 1
law 50212
add0 50191
law 50214
subst 50197 50191 50198 50213 50215
subst 50197 50198 183 50211 50216
mp 50193 50194 50217
intro 50218
mp 50184 50190 50219
intro 50220
mp 50187 50188 50221
intro 50222
mp 50129 5592 50223
intro 50224
mp 50131 50179 50225
intro 50226
dne 50227
mp 50129 5592 50228
intro 50229
gen 50230
mp 757 50118 50231
intro 50232
dne 50233
intro 50234
mp 658 5592 5592
intro 50236
intro 50237
mp 760 5592 50238
intro 50239
dne 50240
mp 658 50235 50241
mp 50112 5592 50242
intro 50243
gen 50244
mp 763 5592 50245
intro 50246
dne 50247
intro 50248
gen 50249
mp 50062 50101 50250
gen 50251
mp 766 50050 50252
intro 50253
mp 740 5592 31875
intro 50255
dne 50256
mp 372 31872 50257
intro 50258
mp 739 5592 5592
intro 50260
intro 50261
mp 740 5592 50262
intro 50263
dne 50264
mp 739 50259 50265
intro 50266
mp 741 5592 5592
intro 50268
intro 50269
mp 743 5592 50270
intro 50271
dne 50272
mp 741 50267 50273
intro 50274
mp 743 5592 31764
intro 50276
dne 50277
mp 262 50275 50278
intro 50279
mp 744 50280 5592
mp 31789 5592 50281
intro 50282
gen 50283
mp 746 5592 50284
intro 50285
dne 50286
mp 31788 5592 50287
intro 50288
gen 50289
mp 749 5592 50290
intro 50291
dne 50292
intro 50293
gen 50294
gen 50295
mp 754 50254 50296
intro 50297
+ 1062 17
= 50299 282
imp 50300 89
all 50301
imp 50302 89
imp 50303 89
imp 692 50304
imp 50305 89
+ 44670 127
= 50307 425
imp 50308 89
all 50309
imp 50310 89
imp 50311 89
imp 44518 50312
imp 50313 89
= 7 43916
imp 50315 89
all 50316
imp 50317 89
+ 44670 5
= 50319 425
imp 50320 89
all 50321
imp 50322 89
imp 50323 89
imp 50318 50324
imp 50325 89
imp 50326 2491
imp 50314 50327
+ 44682 17
= 50329 339
imp 50330 89
all 50331
imp 50332 89
imp 50333 89
imp 43947 50334
imp 50335 89
= 7 43943
imp 50337 89
all 50338
imp 50339 89
+ 44682 5
= 50341 339
imp 50342 89
all 50343
imp 50344 89
imp 50345 89
imp 50340 50346
imp 50347 89
imp 50348 119
imp 50336 50349
all 50350
= 647 430
imp 50352 89
all 50353
imp 50354 89
imp 50355 89
imp 645 50356
imp 50357 89
= 659 430
imp 50359 89
all 50360
imp 50361 89
imp 50362 89
imp 658 50363
imp 50364 89
imp 50365 119
imp 50358 50366
all 50367
all 50368
spec 671 142 5592
spec 50369 267 50370
spec 50351 5 50371
spec 50328 1 50372
+ 43921 5
= 425 50374
imp 50375 89
all 50376
imp 50377 89
imp 50378 89
imp 50318 50379
imp 50380 89
imp 50381 50326
+ 44704 5
= 50383 339
imp 50384 89
all 50385
imp 50386 89
imp 50387 89
imp 1105 50388
imp 50389 89
imp 1114 50390
all 50391
= 430 274
imp 50393 89
all 50394
imp 50395 89
imp 50396 89
imp 272 50397
imp 50398 89
= 674 430
imp 50400 89
all 50401
imp 50402 89
imp 50403 89
imp 272 50404
imp 50405 89
imp 50399 50406
all 50407
all 50408
spec 685 142 5592
spec 50409 127 50410
spec 50392 17 50411
spec 50382 5 50412
mp 701 50413 5592
mp 50306 50373 50414
spec 50382 1 50412
mp 713 50416 5592
mp 49961 50415 50417
intro 50418
intro 50419
gen 50420
gen 50421
gen 50422
gen 50423
gen 50424
mp 720 50298 50425
intro 50426
mp 280 5592 50011
intro 50428
dne 50429
mp 272 5592 50430
spec 50301 1 5592
= 50023 1
subst 50433 274 142 44462 50030
mp 675 50432 50434
intro 50435
mp 50303 5592 50436
intro 50437
gen 50438
mp 277 44455 50439
intro 50440
dne 50441
mp 678 50431 50442
intro 50443
intro 50444
gen 50445
gen 50446
gen 50447
gen 50448
mp 686 50427 50449
intro 50450
imp 632 89
all 50452
= 628 50163
= 15177 4161
imp 50455 19167
spec 30923 17 30924
spec 50456 451 50457
+ 31207 142
= 50459 1
+ 31195 127
+ 31207 127
= 50461 50462
= 360 561
imp 50464 89
all 50465
imp 50466 89
= 593 778
imp 50468 89
all 50469
imp 50470 89
+ 562 127
= 50472 425
+ 31195 142
= 50474 425
imp 50475 219
imp 50473 50476
imp 50471 50477
= 1586 2015
imp 50479 89
all 50480
imp 50481 89
+ 1478 142
= 50483 339
* 778 1
+ 50485 282
= 50486 339
imp 50487 219
imp 50484 50488
imp 50482 50489
all 50490
= 4937 1787
imp 50492 89
all 50493
imp 50494 89
+ 2016 282
= 50496 430
* 2015 1
+ 50498 17
= 50499 430
imp 50500 219
imp 50497 50501
imp 50495 50502
all 50503
all 50504
= 593 1752
imp 50506 89
all 50507
imp 50508 89
+ 1788 127
= 50510 541
* 1787 1
+ 50512 17
= 50513 541
imp 50514 219
imp 50511 50515
imp 50509 50516
all 50517
all 50518
all 50519
all 35073
spec 640 282 5592
spec 50521 142 50522
spec 50520 17 50523
spec 50505 127 50524
spec 50491 1 50525
spec 50478 5 50526
mp 50467 50527 5592
mp 632 50528 5592
mp 629 50529 5592
mp 123 16845 50530
= 1586 778
imp 50532 89
all 50533
imp 50534 89
= 50459 425
= 50461 425
imp 50537 481
imp 50536 50538
imp 50535 50539
= 4937 2015
imp 50541 89
all 50542
imp 50543 89
+ 1478 282
= 50545 339
+ 50485 142
= 50547 339
imp 50548 219
imp 50546 50549
imp 50544 50550
all 50551
= 3077 1787
imp 50553 89
all 50554
imp 50555 89
+ 2016 425
= 50557 430
imp 50558 50501
imp 50556 50559
all 50560
all 50561
spec 50520 127 50523
spec 50562 17 50563
spec 50552 5 50564
spec 50540 1 50565
mp 627 50566 5592
mp 629 50567 5592
mp 632 50568 5592
mp 219 50531 50569
subst 1639 5 1 50570 6713
subst 1631 1 5 50571 16185
refl 50163
law 50573
subst 50463 5 1 50572 50574
= 1 50472
refl 631
law 50577
subst 50576 631 282 5592 50578
subst 15918 631 50163 50575 50579
subst 50460 282 50163 50580 5592
mp 50454 50458 50581
mp 19147 5592 50582
intro 50583
gen 50584
mp 50453 5592 50585
intro 50586
dne 50587
mp 37 5592 50588
intro 50589
gen 50590
mp 650 5592 50591
intro 50592
dne 50593
intro 50594
mp 663 5592 5592
intro 50596
intro 50597
mp 665 5592 50598
intro 50599
dne 50600
mp 663 50595 50601
intro 50602
mp 665 5592 50238
intro 50604
dne 50605
mp 658 50603 50606
intro 50607
mp 666 50608 5592
intro 50609
mp 651 5592 5592
intro 50611
intro 50612
mp 653 5592 50613
intro 50614
dne 50615
mp 651 50610 50616
intro 50617
intro 37092
intro 50619
mp 653 5592 50620
intro 50621
dne 50622
mp 645 50618 50623
intro 50624
mp 654 50625 5592
intro 50626
intro 50627
gen 50628
gen 50629
gen 50630
gen 50631
mp 672 50451 50632
intro 50633
s 50459
+ 50635 1
= 50636 50459
imp 50637 89
all 50638
imp 50639 89
spec 196 628 5592
+ 50472 1
= 50642 50459
imp 50643 89
all 50644
imp 50645 89
= 50636 50472
imp 50647 89
all 50648
imp 50649 89
+ 31690 282
s 50651
+ 50652 1
+ 49585 142
= 50653 50654
imp 50655 89
all 50656
imp 50657 89
+ 50654 1
= 50659 5
imp 50660 89
all 50661
imp 50662 89
= 50653 5
imp 50664 89
all 50665
imp 50666 89
imp 50663 50667
imp 50658 50668
* 2015 142
+ 50670 425
s 50671
+ 50672 1
= 50673 17
imp 50674 89
all 50675
imp 50676 89
= 50673 5
imp 50678 89
all 50679
imp 50680 89
imp 123 50681
imp 50677 50682
all 50683
s 628
spec 140 50685 5592
spec 50684 631 50686
spec 50669 628 50687
+ 31207 561
+ 50689 1
= 50690 50472
imp 50691 89
all 50692
imp 50693 89
= 50636 50689
imp 50695 89
all 50696
imp 50697 89
+ 31690 778
= 50653 50699
imp 50700 89
all 50701
imp 50702 89
+ 50699 1
= 50704 5
imp 50705 89
all 50706
imp 50707 89
imp 50708 50667
imp 50703 50709
spec 50684 50199 50686
spec 50710 631 50711
+ 31207 450
+ 50713 1
= 50714 50689
imp 50715 89
all 50716
imp 50717 89
= 50636 50713
imp 50719 89
all 50720
imp 50721 89
+ 31690 561
= 50653 50723
imp 50724 89
all 50725
imp 50726 89
+ 50723 1
= 50728 5
imp 50729 89
all 50730
imp 50731 89
imp 50732 50667
imp 50727 50733
+ 451 359
spec 50684 50735 50686
spec 50734 50199 50736
= 50685 50735
= 50635 1
imp 50739 50667
spec 125 50685 5592
spec 50740 50735 50741
= 1 50713
addS 451 127
law 50744
refl 50735
law 50746
subst 50743 50735 50685 50745 50747
mp 50738 50742 50748
mp 50722 50737 50749
+ 31207 1
= 50751 31207
imp 50752 89
all 50753
imp 50754 89
+ 31690 1
= 50756 31690
imp 50757 89
all 50758
imp 50759 89
+ 31690 5
= 50728 50761
imp 50762 89
all 50763
imp 50764 89
imp 19372 50765
imp 50760 50766
+ 50670 1
= 50768 50670
imp 50769 89
all 50770
imp 50771 89
+ 50670 17
+ 50773 1
+ 50670 5
= 50774 50775
imp 50776 89
all 50777
imp 50778 89
imp 123 50779
imp 50772 50780
all 50781
+ 39973 1
= 50783 127
imp 50784 89
all 50785
imp 50786 89
+ 39973 17
+ 50788 1
= 50789 150
imp 50790 89
all 50791
imp 50792 89
imp 123 50793
imp 50787 50794
all 50795
all 50796
spec 159 451 5592
spec 50797 451 50798
spec 50782 359 50799
spec 50767 450 50800
spec 107 451 5592
mp 50755 50801 50802
mp 627 50803 5592
mp 50718 50750 50804
mp 50698 50712 50805
+ 562 1
= 50807 50472
imp 50808 89
all 50809
imp 50810 89
= 50690 562
imp 50812 89
all 50813
imp 50814 89
= 50704 49585
imp 50816 89
all 50817
imp 50818 89
= 49586 5
imp 50820 89
all 50821
imp 50822 89
imp 50823 50708
imp 50819 50824
+ 50670 2015
+ 50826 1
= 50827 17
imp 50828 89
all 50829
imp 50830 89
= 50827 5
imp 50832 89
all 50833
imp 50834 89
imp 123 50835
imp 50831 50836
all 50837
spec 140 50199 5592
spec 50838 630 50839
spec 50825 631 50840
* 561 183
+ 50842 1
= 50843 562
imp 50844 89
all 50845
imp 50846 89
= 50690 50842
imp 50848 89
all 50849
imp 50850 89
* 778 359
= 50704 50852
imp 50853 89
all 50854
imp 50855 89
+ 50852 1
= 50857 5
imp 50858 89
all 50859
imp 50860 89
imp 50861 50708
imp 50856 50862
spec 50838 50195 50839
spec 50863 630 50864
= 50199 50195
= 50689 1
imp 50867 50708
spec 125 50199 5592
spec 50868 50195 50869
= 1 50842
mulS 450 5
law 50872
refl 50195
law 50874
subst 50871 50195 50199 50873 50875
mp 50866 50870 50876
mp 50851 50865 50877
= 50857 1478
imp 50879 89
all 50880
imp 50881 89
imp 12590 50882
imp 27388 50883
= 3077 2015
imp 50885 89
all 50886
imp 50887 89
= 49594 2016
imp 50889 89
all 50890
imp 50891 89
imp 123 50892
imp 50888 50893
all 50894
* 1787 17
+ 50896 1
= 50897 163
imp 50898 89
all 50899
imp 50900 89
imp 123 50901
imp 20594 50902
all 50903
all 50904
spec 172 450 5592
spec 50905 450 50906
spec 50895 6 50907
spec 50884 1 50908
mp 27384 50909 27393
mp 201 50910 5592
mp 50847 50878 50911
mp 50815 50841 50912
= 631 631
spec 50809 17 5592
mp 50914 50915 50578
intro 50916
mp 50811 50913 50917
mp 50694 50806 50918
mp 50650 50688 50919
= 631 628
= 50472 1
imp 50922 50663
spec 125 631 5592
spec 50923 628 50924
= 1 50459
refl 628
law 50927
subst 50926 628 282 5592 50928
subst 50922 282 628 50929 5592
mp 50921 50925 50930
mp 50646 50920 50931
mp 50640 50641 50932
intro 50933
mp 201 50934 21327
intro 50935
dne 50936
intro 50937
intro 50938
intro 50939
gen 50940
gen 50941
gen 50942
gen 50943
gen 50944
gen 50945
mp 641 50634 50946
intro 50947
imp 6866 1283
imp 1529 50949
spec 26528 127 26529
spec 50950 51 50951
mp 525 50952 5592
mp 533 50953 5592
mp 26522 26523 50954
intro 50955
dne 50956
intro 50957
mp 534 5592 50958
spec 19773 0 19774
mp 529 50960 5592
imp 16935 1147
spec 125 17 5592
spec 50962 0 50963
mp 535 50964 5592
mp 36596 50961 50965
mp 1332 42220 50966
intro 50967
dne 50968
intro 50969
mp 536 5592 50970
spec 604 1 5592
mp 486 43877 5592
intro 50973
mp 489 42828 50974
intro 50975
mp 492 50972 50976
intro 50977
intro 50978
intro 50979
mp 608 50971 50980
intro 50981
mp 611 50959 50982
intro 50983
intro 50984
intro 50985
intro 50986
intro 50987
intro 50988
gen 50989
gen 50990
gen 50991
gen 50992
mp 623 50948 50993
intro 50994
mp 201 5592 21327
intro 50996
dne 50997
intro 50998
gen 50999
gen 51000
mp 521 50995 51001
intro 51002
imp 1631 89
spec 224 5 46723
mp 219 51005 20179
spec 49077 1 49078
subst 1631 1 5 5592 16185
mp 119 51007 51008
mp 123 5592 51009
intro 51010
mp 51004 51006 51011
intro 51012
gen 51013
gen 51014
mp 517 51003 51015
intro 51016
gen 35305
mp 514 51017 51018
intro 51019
mp 500 5592 5592
intro 51021
intro 51022
mp 502 5592 51023
intro 51024
dne 51025
mp 497 5592 5592
intro 51027
intro 51028
mp 499 51026 51029
intro 51030
dne 51031
mp 413 51032 5592
mp 417 51033 5592
intro 51034
intro 51035
intro 51036
gen 51037
gen 51038
gen 51039
mp 509 51020 51040
intro 51041
imp 739 306
imp 51043 89
imp 51044 89
imp 262 51045
imp 51046 89
imp 51047 89
all 51048
imp 51049 89
imp 51050 89
all 51051
imp 51052 89
= 7 14393
imp 51054 89
all 51055
imp 51056 89
imp 51057 89
imp 338 51058
imp 51059 89
imp 51060 89
imp 51053 51061
imp 51062 89
spec 396 51 5592
spec 317 5 5592
mp 51053 5592 51065
= 1 14393
refl 248
law 51068
subst 51067 248 5 46365 51069
subst 201 5 248 51070 5592
mp 51057 43807 51071
intro 51072
mp 51060 51066 51073
intro 51074
mp 51063 51064 51075
intro 51076
intro 51077
intro 51078
mp 400 35284 51079
intro 51080
mp 403 42197 51081
intro 51082
intro 51083
gen 51084
gen 51085
mp 409 51042 51086
intro 51087
s 482
+ 51089 1
= 51090 288
imp 51091 89
all 51092
imp 51093 89
+ 293 482
= 51 51095
imp 51096 89
all 51097
imp 51098 89
imp 51099 89
imp 51094 51100
imp 51101 89
imp 40145 51102
imp 266 51103
all 51104
all 51105
imp 51106 40157
imp 51107 89
imp 51108 89
imp 40138 51109
imp 51110 89
imp 51111 89
all 51112
imp 51113 89
spec 315 51 5592
+ 49445 1
= 51116 40197
imp 51117 89
all 51118
imp 51119 89
+ 40202 385
= 51 51121
imp 51122 89
all 51123
imp 51124 89
imp 51125 89
imp 51120 51126
imp 51127 89
imp 40195 51128
imp 266 51129
all 51130
all 51131
imp 51132 40215
imp 51133 89
imp 51134 89
imp 40180 51135
imp 51136 89
spec 51112 51 5592
mp 51132 5592 40311
mp 40180 51139 40288
intro 51140
mp 51134 40289 51141
intro 51142
mp 51137 51138 51143
intro 51144
mp 51114 51115 51145
intro 51146
gen 51147
mp 318 51088 51148
intro 51149
imp 132 89
= 236 235
= 235 38322
imp 51153 34466
imp 4641 51154
= 38322 236
imp 51156 2223
imp 2048 51157
all 51158
spec 241 5 5592
spec 51159 17 51160
spec 51155 1 51161
spec 18684 5 18685
mp 51151 51163 5592
mp 986 51162 51164
* 127 6
= 1 51166
refl 235
law 51168
subst 51167 235 236 5592 51169
mp 51152 51165 51170
subst 1639 5 17 51171 6713
mp 37 5592 51172
intro 51173
= 38322 235
imp 51175 19147
imp 147 51176
* 142 208
= 51178 236
imp 51179 28371
imp 19626 51180
all 51181
spec 241 17 5592
spec 51182 5 51183
spec 51177 1 51184
mp 132 51185 5592
mp 237 51186 5592
mp 37 5592 51187
intro 51188
mp 51151 51174 51189
intro 51190
dne 51191
intro 51192
gen 51193
gen 51194
gen 51195
mp 245 51150 51196
intro 51197
= 48541 0
= 142 143
= 1 20426
refl 20424
law 51202
subst 51201 20424 127 20430 51203
subst 51200 0 1 16879 51204
subst 7279 128 17 5592 51205
intro 51206
= 50201 0
= 21397 0
imp 51209 206
spec 233 64 5592
spec 51210 1 51211
+ 1336 5
= 51213 1
= 1 48929
mulS 1 5
law 51216
refl 48541
law 51218
subst 51215 48541 50201 51217 51219
subst 51214 48541 0 5592 51220
mp 51208 51212 51221
mp 206 51207 51222
intro 51223
+ 51166 48541
+ 51166 0
= 51225 51226
+ 1 48929
= 51228 19077
= 48929 0
imp 51229 51230
+ 1 48934
= 51232 13
= 48934 5
imp 51233 51234
all 51235
spec 46 48541 5592
spec 51236 0 51237
spec 51231 51166 51238
* 142 183
+ 51240 48929
= 51241 1
* 128 6
* 15671 183
= 51244 1
+ 51240 0
= 1 51246
add0 51166
law 51248
refl 51226
law 51250
subst 51247 51226 51166 51249 51251
= 1 51240
refl 51166
law 51254
subst 51253 51166 4509 5592 51255
subst 21490 51166 51226 51252 51256
* 1 183
= 51244 51258
refl 51243
law 51260
subst 51259 128 17 5592 51261
subst 51245 4509 51226 51257 51262
+ 385 127
+ 64 51264
+ 1 51265
= 1 51244
* 4161 15530
* 25824 20852
= 51269 1
+ 1 64
+ 51271 51264
+ 47621 1
+ 5 21397
= 51273 51274
spec 22 64 15783
spec 51275 51264 51276
* 1 15530
* 127 15530
+ 51278 51279
* 5 20852
* 142 20852
+ 51281 51282
= 51283 1
+ 51271 51279
+ 47621 51282
= 51286 51273
= 51282 1
+ 127 385
spec 20419 385 20420
+ 21498 163
+ 33865 161
= 51292 1
+ 127 163
+ 142 161
= 51295 143
refl 51294
law 51297
subst 51296 163 385 30355 51298
= 51292 47890
spec 53 127 5592
refl 51291
law 51302
subst 51300 21498 127 51301 51303
subst 51293 51294 51289 51299 51304
* 142 334
+ 33865 1941
= 51306 51307
spec 47691 51 47692
spec 51308 5 51309
subst 51288 51291 51289 51305 51310
subst 51288 51289 51264 51290 51311
refl 51285
law 51313
subst 51287 51279 51264 51312 51314
+ 1 51282
= 51283 51316
= 51281 1
+ 52 64
+ 45075 1336
= 51320 21387
refl 51319
law 51322
subst 51321 52 1 45135 51323
spec 45142 5 45143
subst 51318 51319 51271 51324 51325
refl 51280
law 51327
subst 51317 51278 51271 51326 51328
subst 51284 51285 51272 51315 51329
* 25824 1
+ 59 1941
= 51331 51332
spec 79 127 45153
spec 51333 15530 51334
subst 51270 51280 51272 51330 51335
subst 51270 51272 51266 51277 51336
* 4161 6
* 25824 183
= 51339 51331
refl 51338
law 51341
subst 51340 6 15530 21010 51342
spec 20419 1 20420
subst 51259 128 4161 51344 51261
subst 51245 51338 51268 51343 51345
subst 51245 51268 51266 51337 51346
subst 51267 51243 51266 51347 51261
+ 51264 51271
+ 2599 142
+ 51350 47621
= 51351 1
+ 64 127
+ 1 51353
+ 385 51354
+ 1336 142
+ 5 51356
+ 2599 51357
= 51358 1
+ 385 51353
+ 1 51360
+ 2599 51356
+ 5 51362
= 51363 8
+ 2599 21397
+ 1336 46876
= 51365 51366
spec 47796 64 47797
spec 51367 127 51368
refl 51361
law 51370
subst 51364 51360 51265 51369 51371
spec 47796 1 47797
spec 46878 51353 51373
subst 51359 51361 51266 51372 51374
+ 127 51271
+ 385 51376
+ 142 47621
+ 2599 51378
= 51379 46876
= 51378 1
+ 127 64
+ 1 51382
+ 142 1336
+ 5 51384
= 51385 8
spec 20419 64 20420
refl 51383
law 51388
subst 51386 51382 51353 51387 51389
spec 15580 64 15616
subst 51381 51383 51354 51390 51391
refl 51377
law 51393
subst 51380 51376 51354 51392 51394
+ 51350 1
+ 2599 143
= 51396 51397
+ 1249 5
+ 51399 1
= 51400 47792
all 51401
spec 23 385 5592
spec 51402 127 51403
spec 51398 51271 51404
subst 51352 51377 51355 51395 51405
subst 51352 51355 51266 51375 51406
+ 51264 48541
+ 51350 48929
= 51409 51396
= 48929 1
= 48929 59
subst 51412 6 15530 21010 51219
subst 51411 51278 51271 51326 51413
refl 51408
law 51415
subst 51410 48541 51271 51414 51416
= 51241 51228
= 51240 1
= 51240 1941
subst 51420 6 15530 21010 51255
subst 51419 51279 51264 51312 51421
refl 51225
law 51423
subst 51418 51166 51264 51422 51424
subst 51242 51408 51349 51417 51425
subst 51242 51349 51266 51407 51426
subst 51242 51266 51243 51348 51427
subst 51242 51243 51226 51263 51428
mp 51227 51239 51429
mp 51199 51224 51430
mp 19147 5592 51431
intro 51432
gen 51433
mp 131 5592 51434
intro 51435
dne 51436
intro 51437
intro 51438
gen 51439
gen 51440
gen 51441
mp 242 51198 51442
intro 51443
+ 5 208
= 51445 0
= 208 0
imp 51446 51447
imp 232 51448
all 51449
= 19077 0
imp 51451 327
ind 232
mp 51452 51453 19064
= 9 0
nz 8
law 51456
= 20257 1
+ 17 6
= 1 51459
addS 5 1
law 51461
refl 51445
law 51463
subst 51460 51445 9 51462 51464
subst 51458 51445 0 5592 51465
mp 51455 51457 51466
intro 51467
dne 51468
intro 51469
intro 51470
gen 51471
mp 51450 51454 51472
gen 51473
mp 234 51444 51474
intro 51475
spec 19676 1 19677
spec 12592 5 51477
spec 39806 1 39807
mp 123 51479 5592
mp 202 51480 5592
mp 201 51478 51481
mp 219 51482 5592
mp 19662 19663 51483
intro 51484
dne 51485
intro 51486
intro 51487
gen 51488
gen 51489
mp 230 51476 51490
intro 51491
spec 868 1 5592
+ 450 5
= 51494 1
= 1 148
refl 150
law 51497
subst 51496 150 17 5592 51498
subst 2266 17 150 51499 18538
= 51494 143
+ 51 4161
+ 127 208
+ 142 6
= 1 51504
= 51504 1
+ 142 15530
= 51507 1
+ 51 15671
= 51509 334
refl 15589
law 51511
subst 51510 128 4161 51344 51512
spec 15623 1 15624
subst 51508 15589 51502 51513 51514
= 51504 143
refl 51503
law 51517
subst 51516 208 334 38753 51518
subst 51506 15588 51502 51515 51519
subst 51505 51503 51502 51520 51518
+ 20383 1
+ 15795 5
= 51523 1
+ 15795 1
= 51525 15622
spec 20409 127 20410
spec 51526 1 51527
subst 51524 15589 51502 51513 51528
= 51494 13
refl 360
law 51531
subst 51530 359 20383 20440 51532
subst 51495 51522 51502 51529 51533
subst 51495 51502 51503 51521 51534
subst 51501 208 5 37049 51535
subst 51495 150 17 51500 51536
mp 1721 51493 51537
intro 51538
mp 870 5592 51539
intro 51540
gen 51541
mp 211 42076 51542
intro 51543
dne 51544
mp 1724 5592 51545
intro 51546
= 127 128
subst 51548 0 1 16879 41298
subst 16935 25 5 5592 51549
mp 37 5592 51550
intro 51551
dne 51552
mp 1724 5592 51553
intro 51554
mp 207 51547 51555
intro 51556
dne 51557
mp 1724 5592 51558
intro 51559
gen 51560
mp 122 5592 51561
intro 51562
dne 51563
intro 51564
intro 51565
gen 51566
gen 51567
mp 226 51492 51568
intro 51569
= 8 183
imp 51571 89
all 51572
imp 51573 89
imp 518 51574
all 51575
imp 221 51576
all 51577
imp 112 89
imp 51579 1335
all 51580
ind 221
mp 112 5592 6715
intro 51583
dne 51584
intro 51585
gen 51586
mp 51581 51582 51587
spec 189 17 19783
spec 18684 1 5592
imp 1147 35009
spec 190 17 5592
spec 51591 1 51592
mp 136 51593 5592
subst 4621 208 5 37049 51594
mp 1724 5592 51595
intro 51596
mp 942 51590 51597
mp 481 51589 51598
subst 42380 208 5 37049 51599
mp 34356 5592 51600
intro 51601
gen 51602
mp 211 42076 51603
intro 51604
dne 51605
mp 51574 5592 51606
intro 51607
spec 112 6 5592
subst 1293 0 1 16879 51609
mp 51574 5592 51610
intro 51611
mp 207 51608 51612
intro 51613
dne 51614
intro 51615
gen 51616
intro 51617
gen 51618
mp 51578 51588 51619
mp 222 51570 51620
intro 51621
imp 51447 89
= 6 208
imp 51624 89
all 51625
imp 51626 89
imp 51623 51627
imp 213 51628
all 51629
= 0 208
imp 51631 89
all 51632
imp 51633 89
imp 1693 51634
ind 213
dne 40521
intro 51637
mp 51635 51636 51638
= 208 208
spec 51625 1 5592
refl 208
law 51642
mp 51640 51641 51643
intro 51644
intro 51645
intro 51646
gen 51647
mp 51630 51639 51648
mp 214 51622 51649
intro 51650
mp 201 51478 5592
spec 124 5 16771
subst 1639 5 1 5592 6713
mp 1631 51653 51654
mp 219 51652 51655
mp 19662 19663 51656
intro 51657
intro 51658
gen 51659
gen 51660
mp 205 51651 51661
intro 51662
nz 1
law 51664
= 51445 20214
+ 1 6
= 51667 19077
imp 51668 1284
= 22738 13
= 183 5
imp 51670 51671
all 51672
spec 46 208 5592
spec 51673 0 51674
spec 51669 5 51675
= 51459 1
= 1 20998
refl 20214
law 51679
subst 51678 20214 5 21002 51680
subst 47387 5 20214 51681 5592
+ 17 15530
= 51683 1
spec 15556 1 15557
subst 51684 15751 47384 47394 51685
= 51459 25
subst 51687 208 334 38753 51464
subst 51677 15750 47384 51686 51688
subst 51677 47384 7 47405 51689
subst 51677 7 20214 51682 51690
mp 51666 51676 51691
mp 51447 51665 51692
mp 89 5592 51693
intro 51694
gen 51695
mp 194 5592 51696
intro 51697
dne 51698
intro 51699
gen 51700
mp 197 51663 51701
intro 51702
spec 35031 1 5592
= 21606 208
subst 19570 25 5 5592 19572
subst 1639 5 25 51706 6713
= 21606 1
+ 51 42
s 25
= 1 21607
= 21607 1
+ 42 51
+ 7280 51
= 51714 1
+ 1 20852
spec 15752 17 15754
+ 1 16937
+ 5 20418
= 51719 8
refl 51718
law 51721
subst 51720 16937 20852 20858 51722
= 19516 15545
spec 22 17 15783
spec 51724 51 51725
subst 51715 51718 51716 51723 51726
subst 51715 51716 51709 51717 51727
s 42
= 1 51714
+ 42 0
s 51731
+ 7280 0
s 51733
= 51734 208
add0 42
law 51736
refl 51732
law 51738
subst 51735 51731 42 51737 51739
addS 42 0
law 51741
subst 51715 51732 51729 51740 51742
refl 51713
law 51744
subst 51730 51713 51729 51743 51745
= 21607 208
refl 51710
law 51748
subst 51747 25 42 15847 51749
subst 51712 51729 51713 51746 51750
subst 51712 51713 51709 51728 51751
subst 51711 51710 51709 51752 51749
+ 20383 5
= 51754 1
+ 51 150
= 51756 334
refl 15555
law 51758
subst 51757 25 42 15847 51759
= 51522 15589
spec 20409 17 20410
spec 51761 1 51762
subst 51755 15555 51709 51760 51763
= 21606 13
refl 184
law 51766
subst 51765 183 20852 21057 51767
subst 51708 47395 51709 51764 51768
subst 51708 51709 51710 51753 51769
subst 51705 25 5 51707 51770
mp 185 51704 51771
intro 51772
mp 35033 5592 51773
intro 51774
gen 51775
mp 122 5592 51776
intro 51777
dne 51778
intro 51779
gen 51780
gen 51781
mp 191 51703 51782
intro 51783
spec 145 1 5592
+ 128 5
= 51786 18
= 15672 128
= 15671 127
imp 51788 51789
= 43382 8
= 10879 5
imp 51791 51792
all 51793
spec 40 128 5592
spec 51794 17 51795
spec 51790 5 51796
+ 15671 17
= 51798 1
+ 1 7280
+ 148 5
= 1 51801
= 51801 1
+ 14942 5
= 51804 1
+ 5 4161
spec 32 127 15549
+ 17 15671
= 51808 25
refl 15545
law 51810
subst 51809 128 4161 51344 51811
+ 17 143
= 19537 51813
spec 7335 127 7336
spec 51814 1 51815
subst 51805 15545 51806 51812 51816
subst 51805 51806 51800 51807 51817
= 51801 13
refl 174
law 51820
subst 51819 150 7280 36429 51821
subst 51803 19516 51800 51818 51822
subst 51802 174 51800 51823 51821
+ 4161 5
+ 25824 17
= 51826 1
+ 1 150
+ 5 148
= 51829 8
refl 51828
law 51831
subst 51830 150 7280 36429 51832
+ 25824 1
= 51834 15579
spec 22 127 15783
spec 51835 5 51836
subst 51827 51828 51800 51833 51837
= 51798 42
refl 51786
law 51840
subst 51839 128 4161 51344 51841
subst 51799 51825 51800 51838 51842
subst 51799 51800 174 51824 51843
subst 51799 174 18 5592 51844
mp 51787 51797 51845
mp 129 51785 51846
intro 51847
mp 147 5592 51848
intro 51849
gen 51850
mp 177 5592 51851
intro 51852
dne 51853
intro 51854
gen 51855
gen 51856
gen 51857
mp 182 51784 51858
intro 51859
= 4977 161
imp 51861 89
all 51862
imp 51863 89
= 4900 1432
imp 51865 89
all 51866
imp 51867 89
+ 385 1941
+ 1432 51869
= 51870 161
spec 51866 51869 5592
+ 2599 64
+ 4899 51873
= 51874 828
= 1 25401
refl 1067
law 51877
subst 51876 1067 142 5592 51878
subst 3675 142 1067 51879 8702
* 25401 5
+ 2599 51881
+ 4899 51882
* 25401 1
= 51883 51884
= 1 15671
refl 128
law 51887
subst 51886 128 17 5592 51888
subst 2266 17 128 51889 18538
= 51883 1
+ 385 1249
+ 19856 51892
+ 64 51893
* 1067 128
* 25401 15671
= 1 51896
= 51896 1
* 15602 4161
* 23188 25824
= 51900 1
+ 64 385
+ 19856 1249
+ 51902 51903
+ 1336 2599
+ 721 4121
+ 51905 51906
= 51907 1
+ 385 51903
+ 64 51909
+ 2599 51906
+ 1336 51911
= 51912 21397
+ 2599 19836
+ 721 46876
= 51914 51915
spec 47796 19856 47797
spec 51916 1249 51917
refl 51910
law 51919
subst 51913 51909 51893 51918 51920
+ 51905 1
= 51922 51366
spec 45772 385 45773
spec 51923 51903 51924
subst 51908 51910 51894 51921 51925
* 5 4161
* 282 4161
+ 51927 51928
* 17 25824
* 425 25824
+ 51930 51931
= 51932 1
+ 51902 51928
+ 51905 51931
= 51935 51922
= 51931 1
+ 2002 1432
+ 17854 4899
= 51939 1
+ 19856 1432
+ 721 4899
= 51942 19836
spec 45502 127 45503
refl 51941
law 51945
subst 51943 1432 1249 51944 51946
+ 1 4899
= 51939 51948
refl 51938
law 51950
subst 51949 2002 19856 45504 51951
subst 51940 51941 51903 51947 51952
* 425 8
+ 17854 2167
= 51954 51955
spec 36861 1 36862
spec 51956 127 51957
subst 51937 51938 51903 51953 51958
refl 51934
law 51960
subst 51936 51928 51903 51959 51961
+ 1 51931
= 51932 51963
= 51930 1
+ 59 385
+ 69 2599
= 51967 47643
refl 51966
law 51969
subst 51968 59 64 26773 51970
spec 45091 1 45092
spec 72 127 51972
subst 51965 51966 51902 51971 51973
refl 51929
law 51975
subst 51964 51927 51902 51974 51976
subst 51933 51934 51904 51962 51977
* 23188 1
+ 70 2167
= 51979 51980
* 150 1
+ 912 59
= 51982 51983
all 51984
spec 80 5 5592
spec 51985 282 51986
spec 51981 4161 51987
subst 51901 51929 51904 51978 51988
subst 51901 51904 51894 51926 51989
* 15602 128
* 23188 15671
= 51992 51979
refl 51991
law 51994
subst 51993 128 4161 51344 51995
* 1 15671
= 51896 51997
spec 23573 5 23574
refl 51895
law 52000
subst 51998 1067 15602 51999 52001
subst 51898 51991 51899 51996 52002
subst 51898 51899 51894 51990 52003
subst 51897 51895 51894 52004 52001
+ 19856 385
+ 64 52006
+ 1249 52007
+ 721 2599
+ 1336 52009
+ 4121 52010
= 52011 1
+ 1249 52006
+ 64 52013
+ 4121 52009
+ 1336 52015
= 52016 21397
= 52015 1
+ 1249 385
+ 19856 52019
+ 4121 2599
+ 721 52021
= 52022 19836
+ 4121 1
+ 1 4121
= 52024 52025
spec 15 1249 5592
spec 52026 385 52027
refl 52020
law 52029
subst 52023 52019 51892 52028 52030
+ 4121 19836
+ 721 52024
= 52032 52033
+ 25828 8
+ 25828 1
+ 5 52036
= 52035 52037
all 52038
spec 34 1249 5592
spec 52039 19856 52040
spec 52034 385 52041
subst 52018 52020 51893 52031 52042
refl 52014
law 52044
subst 52017 52013 51893 52043 52045
+ 4121 21397
+ 1336 52024
= 52047 52048
spec 52039 64 52040
spec 52049 52006 52050
subst 52012 52014 51894 52046 52051
* 1067 1
+ 385 52053
+ 1249 52054
+ 4121 51882
= 52056 52024
= 51882 1
+ 64 19856
+ 385 52059
+ 1336 721
+ 2599 52061
= 52062 1
+ 385 19856
+ 64 52064
+ 2599 721
+ 1336 52066
= 52067 21397
spec 47644 19856 47645
refl 52065
law 52070
subst 52068 52064 52006 52069 52071
spec 51367 19856 51368
subst 52063 52065 52007 52072 52073
= 51882 46876
= 51881 1
* 15602 1
* 23188 5
= 52078 1
+ 59 2002
+ 69 17854
= 52081 1
+ 64 2002
+ 1336 17854
= 52084 21397
refl 52083
law 52086
subst 52085 2002 19856 45504 52087
= 52081 36831
refl 52080
law 52090
subst 52089 59 64 26773 52091
subst 52082 52083 52059 52088 52092
spec 51981 1 51987
subst 52079 52080 52059 52093 52094
= 51881 64
refl 52053
law 52097
subst 52096 1067 15602 51999 52098
subst 52076 52077 52059 52095 52099
refl 52054
law 52101
subst 52075 52053 52059 52100 52102
subst 52058 52060 52007 52074 52103
refl 52055
law 52105
subst 52057 52054 52007 52104 52106
+ 1 51882
= 51883 52108
+ 1432 52054
refl 52110
law 52111
subst 52109 1432 1249 51944 52112
subst 51891 52055 52008 52107 52113
subst 51891 52008 51894 52052 52114
subst 51891 51894 51895 52005 52115
subst 51885 128 17 51890 52116
subst 51875 1067 142 51880 52117
mp 51871 51872 52118
intro 52119
mp 51868 5592 52120
intro 52121
gen 52122
mp 131 5592 52123
intro 52124
dne 52125
mp 51864 5592 52126
intro 52127
gen 52128
mp 146 5592 52129
intro 52130
dne 52131
intro 52132
intro 52133
gen 52134
gen 52135
gen 52136
gen 52137
mp 173 51860 52138
intro 52139
= 19586 148
imp 52141 89
all 52142
imp 52143 89
+ 1435 1
= 52145 1726
imp 52146 89
all 52147
imp 52148 89
+ 1726 8
= 52150 148
spec 52147 8 5592
+ 1435 18
= 52153 4161
+ 25401 1
= 52153 52155
= 52153 1
+ 5 15084
+ 1 52158
+ 1067 128
+ 25401 15671
= 1 52161
= 52161 1
+ 15602 4161
+ 23188 25824
= 52165 1
+ 1 15084
+ 5 52167
spec 32 15084 15549
+ 282 4161
+ 5 52170
+ 425 25824
+ 17 52172
= 52173 25
= 52172 1
+ 1 1726
+ 5 1435
= 52177 8
spec 23573 127 23574
refl 52176
law 52180
subst 52178 1726 15084 52179 52181
+ 339 8
+ 5 2702
= 52183 52184
all 52185
spec 34 282 5592
spec 52186 1 52187
spec 15645 127 52188
subst 52175 52176 52167 52182 52189
refl 52171
law 52191
subst 52174 52170 52167 52190 52192
spec 23620 4161 23621
subst 52166 52171 52168 52193 52194
subst 52166 52168 52159 52169 52195
+ 15602 128
+ 23188 15671
= 52198 23618
refl 52197
law 52200
subst 52199 128 4161 51344 52201
+ 1 15671
= 52161 52203
refl 52160
law 52205
subst 52204 1067 15602 51999 52206
subst 52163 52197 52164 52202 52207
subst 52163 52164 52159 52196 52208
subst 52162 52160 52159 52209 52206
+ 15084 13
+ 142 425
+ 52212 7290
= 52213 1
+ 127 23544
+ 142 23603
= 52216 1
+ 127 15602
+ 1 52218
+ 142 23188
+ 5 52220
= 52221 8
+ 142 25
= 52223 51813
spec 15614 5 15615
spec 52224 282 52225
refl 52219
law 52227
subst 52222 52218 52158 52226 52228
spec 15580 15602 15616
subst 52217 52219 52159 52229 52230
+ 282 13
+ 127 52232
+ 425 7290
+ 142 52234
= 52235 143
= 52234 1
+ 1 1067
+ 5 25401
= 52239 8
refl 52238
law 52241
subst 52240 1067 15602 51999 52242
spec 15645 5 52188
subst 52237 52238 23544 52243 52244
refl 52233
law 52246
subst 52236 52232 23544 52245 52247
+ 52212 1
+ 142 2117
= 52249 52250
spec 15659 282 15660
spec 52251 13 52252
subst 52214 52233 52215 52248 52253
subst 52214 52215 52159 52231 52254
+ 15084 8
+ 52212 18
= 52257 52249
refl 52256
law 52259
subst 52258 8 13 23595 52260
+ 1 18
= 52153 52262
refl 52150
law 52264
subst 52263 1726 15084 52179 52265
subst 52157 52256 52211 52261 52266
subst 52157 52211 52159 52255 52267
subst 52157 52159 52160 52210 52268
subst 52156 128 17 51890 52269
subst 52154 1067 142 51880 52270
mp 52151 52152 52271
intro 52272
mp 52149 5592 52273
intro 52274
gen 52275
mp 131 5592 52276
intro 52277
dne 52278
mp 52144 5592 52279
intro 52280
gen 52281
mp 146 5592 52282
intro 52283
dne 52284
intro 52285
intro 52286
gen 52287
gen 52288
gen 52289
gen 52290
mp 160 52140 52291
intro 52292
= 15578 17
spec 35023 8 5592
+ 282 18
= 52296 1
= 52296 13
= 1 10879
subst 52299 15671 127 5592 43498
subst 3578 127 15671 52300 10243
+ 1 25824
= 1 10880
= 10880 1
+ 25876 5
= 52305 1
+ 5 15177
spec 32 142 15549
+ 17 1067
= 52309 25
refl 15579
law 52311
subst 52310 143 15177 15636 52312
+ 25876 1
= 52314 15721
spec 7335 142 7336
spec 52315 1 52316
subst 52306 15579 52307 52313 52317
subst 52306 52307 52302 52308 52318
= 10880 13
spec 15634 5 15635
refl 15672
law 52322
subst 52320 15671 25824 52321 52323
subst 52304 51834 52302 52319 52324
subst 52303 15672 52302 52325 52323
+ 142 13
+ 282 7290
= 52328 1
+ 5 10879
= 52330 8
refl 52203
law 52332
subst 52331 15671 25824 52321 52333
spec 15646 1 15647
spec 15613 5 52335
subst 52329 52203 52302 52334 52336
= 52296 1530
refl 15578
law 52339
subst 52338 8 13 23595 52340
subst 52297 52327 52302 52337 52341
subst 52297 52302 15672 52326 52342
subst 52298 15671 127 52301 52343
subst 52297 128 17 51890 52344
mp 52294 52295 52345
intro 52346
mp 35025 5592 52347
intro 52348
gen 52349
mp 131 5592 52350
intro 52351
dne 52352
mp 2048 5592 52353
intro 52354
gen 52355
mp 131 5592 52356
intro 52357
dne 52358
intro 52359
intro 52360
gen 52361
gen 52362
gen 52363
mp 141 52293 52364
intro 52365
spec 121 0 5592
= 20998 1
subst 52368 5 1 5592 21002
mp 20215 52367 52369
intro 52370
intro 52371
gen 52372
gen 52373
mp 126 52366 52374
intro 52375
= 4233 208
spec 115 51 5592
= 1 6
subst 52379 208 334 38753 51643
subst 38734 334 208 52380 15694
mp 52377 52378 52381
intro 52382
gen 52383
mp 118 52376 52384
intro 52385
spec 110 1 5592
mp 3 52387 34865
intro 52388
gen 52389
mp 113 52386 52390
intro 52391
= 19077 1
spec 105 0 5592
mp 52393 52394 20221
intro 52395
gen 52396
mp 108 52392 52397
intro 52398
= 30400 0
spec 100 0 5592
mul0 1
law 52402
mp 52400 52401 52403
intro 52404
gen 52405
mp 103 52399 52406
intro 52407
spec 95 1 5592
mp 56 52409 25786
intro 52410
gen 52411
mp 98 52408 52412
intro 52413
spec 90 51 5592
mp 53 52415 45135
intro 52416
gen 52417
mp 93 52414 52418
intro 52419
* 69 208
* 17 236
= 52421 52422
imp 84 52423
all 52424
* 5 30400
= 30402 52426
ind 84
= 18994 70
= 1 19066
refl 30400
law 52431
subst 52430 30400 0 52403 52432
refl 19066
law 52434
subst 52429 0 30400 52433 52435
= 1 18994
subst 52437 19066 0 19080 52435
subst 8350 19066 52426 52436 52438
mul0 59
law 52440
subst 30396 0 52426 52439 52441
mp 52427 52428 52442
* 964 6
= 52444 1
+ 82 69
+ 3413 964
= 52447 1
+ 83 69
+ 48023 964
= 52450 1
+ 59 5
* 17 52452
+ 69 17
* 127 52454
= 52455 912
= 1 4509
mulS 5 1
law 52458
refl 236
law 52460
subst 52457 236 52452 52459 52461
refl 52453
law 52463
subst 52456 52452 236 52462 52464
= 1 52455
* 127 2252
+ 48023 912
= 52467 52468
spec 21518 59 21519
spec 52469 5 52470
subst 52466 52453 52449 52471 52464
subst 52451 52453 52422 52465 52472
= 52447 21505
refl 52446
law 52475
subst 52474 82 83 5592 52476
subst 52448 52449 52422 52473 52477
mulS 69 1
law 52479
subst 52445 52446 52422 52478 52480
intro 52481
gen 52482
mp 52425 52443 52483
gen 52484
gen 52485
mp 87 52420 52486
intro 52487
* 2801 5
= 52489 1
* 1 18
* 5 2801
= 52492 1
+ 2063 64
+ 385 1336
= 52495 1
+ 70 64
+ 163 1336
= 52498 4460
spec 66 1 5592
spec 65 5 52500
refl 52497
law 52502
subst 52499 64 59 52501 52503
= 52495 21387
spec 65 17 52500
refl 52494
law 52507
subst 52505 2063 70 52506 52508
subst 52496 52497 77 52504 52509
* 5 128
+ 385 59
= 52511 52512
spec 73 17 45127
spec 52513 5 52514
subst 52493 52494 77 52510 52515
* 2801 1
* 1 2801
= 52517 52518
spec 66 18 5592
spec 52519 1 52520
subst 52490 52491 77 52516 52521
gen 52522
gen 52523
gen 52524
mp 81 52488 52525
intro 52526
* 17 51445
+ 69 235
= 52528 52529
imp 72 52530
all 52531
* 5 19077
+ 59 19066
= 52533 52534
ind 72
* 17 20214
= 52537 1
= 69 1
+ 59 0
+ 69 0
= 52541 2252
refl 52540
law 52543
subst 52542 0 19066 52438 52544
= 1 52541
add0 59
law 52547
subst 52546 52540 59 52548 52544
subst 52539 52540 52534 52545 52549
= 52537 70
refl 52533
law 52552
subst 52551 19077 1 20221 52553
subst 52538 59 52534 52550 52554
mp 52535 52536 52555
* 127 51459
= 52557 1
* 17 9
* 127 20257
= 52560 1
+ 68 17
* 127 18
+ 52563 127
= 52564 1
+ 71 17
+ 964 163
+ 52567 127
= 52568 1
+ 70 17
+ 69 52570
+ 163 127
+ 964 52572
= 52573 2446
mulS 17 1
law 52575
subst 51167 235 52570 52576 51169
refl 52571
law 52578
subst 52574 52570 235 52577 52579
+ 52567 1
+ 964 4460
= 52581 52582
+ 19149 1
+ 2476 8
= 52584 52585
all 52586
spec 23 69 5592
spec 52587 70 52588
spec 52583 17 52589
subst 52569 52571 52529 52580 52590
= 52564 4161
refl 52562
law 52593
subst 52592 68 71 5592 52594
subst 52565 52566 52529 52591 52595
mulS 17 8
law 52597
subst 52561 52562 52529 52596 52598
= 52557 912
refl 52528
law 52601
subst 52600 51445 9 51462 52602
subst 52558 52559 52529 52599 52603
intro 52604
gen 52605
mp 52532 52556 52606
gen 52607
gen 52608
mp 75 52527 52609
intro 52610
= 236 49948
imp 65 52612
all 52613
= 30400 48
ind 65
= 19066 1
subst 16899 48 0 16897 16901
subst 52617 0 48 52618 52403
mp 52615 52616 52619
= 4509 1
= 52454 1
+ 64 5
= 1 39816
spec 62 1 5592
spec 61 5 52625
refl 49948
law 52627
subst 52624 49948 52623 52626 52628
= 52454 42
refl 52452
law 52631
subst 52630 59 64 5592 52632
subst 52622 52623 49948 52629 52633
subst 52621 52452 49948 52634 52459
intro 52635
gen 52636
mp 52614 52620 52637
gen 52638
mp 67 52611 52639
intro 52640
* 6 208
+ 236 208
= 52642 52643
imp 61 52644
all 52645
+ 30400 0
= 50083 52647
ind 61
= 50087 1
= 1 19067
add0 30400
law 52652
refl 52647
law 52654
subst 52651 52647 30400 52653 52655
subst 8350 30400 52647 52656 52433
subst 52650 0 52647 52657 50091
mp 52648 52649 52658
* 183 6
= 52660 1
+ 1733 183
= 52662 1
+ 60 6
+ 69 5
+ 52665 183
= 52666 1
+ 60 5
s 52668
+ 52665 17
s 52670
= 52671 1
+ 52452 1
s 52673
+ 52454 5
s 52675
= 52676 1
+ 52452 208
+ 52454 6
= 52679 51667
refl 52678
law 52681
subst 52680 52452 236 52462 52682
= 1 52679
addS 52452 1
law 52685
subst 52684 52678 52674 52686 52682
subst 52677 52678 52643 52683 52687
= 52671 208
+ 52665 1
+ 2252 5
= 52690 52691
+ 1050 1
+ 2446 5
= 52693 52694
all 52695
spec 29 59 5592
spec 52696 1 52697
spec 52692 5 52698
refl 52669
law 52700
subst 52689 52668 52673 52699 52701
subst 52672 52674 52643 52688 52702
addS 60 5
law 52704
subst 52667 52669 52643 52703 52705
= 52662 22738
subst 52707 58 60 5592 50209
subst 52663 52664 52643 52706 52708
mulS 6 1
law 52710
subst 52661 50207 52643 52709 52711
intro 52712
gen 52713
mp 52646 52659 52714
gen 52715
mp 63 52641 52716
intro 52717
* 51 208
= 52719 208
imp 56 52720
all 52721
* 51 0
= 52723 0
ind 56
mul0 51
law 52726
mp 52724 52725 52727
* 51 6
= 52729 1
+ 55 51
+ 248 51
= 52732 1
+ 55 0
s 52734
+ 248 0
s 52736
= 52737 1
subst 38746 55 1 5592 38748
= 52737 208
add0 55
law 52741
refl 52735
law 52743
subst 52740 52734 55 52742 52744
subst 52738 38723 208 52739 52745
addS 55 0
law 52747
subst 52733 52735 208 52746 52748
mulS 51 1
law 52750
subst 52730 52731 208 52749 52751
intro 52752
gen 52753
mp 52722 52728 52754
mp 57 52718 52755
intro 52756
= 45075 1
+ 30400 1
+ 19066 5
= 52760 1
= 52760 13
refl 52759
law 52763
subst 52762 30400 0 52403 52764
subst 52761 2 1 34865 52765
mulS 1 0
law 52767
subst 52758 52759 1 52766 52768
gen 52769
mp 54 52757 52770
intro 52771
* 0 208
= 52773 0
imp 49 52774
all 52775
* 0 0
= 52777 0
ind 49
mul0 0
law 52780
mp 52778 52779 52781
* 0 6
= 52783 1
+ 48 0
+ 16898 0
= 52786 1
add0 48
law 52788
subst 52787 48 0 5592 52789
mulS 0 1
law 52791
subst 52784 52785 0 52790 52792
intro 52793
gen 52794
mp 52776 52782 52795
mp 50 52772 52796
intro 52797
= 128 25
imp 52799 19147
= 143 8
imp 52801 28371
all 52802
spec 40 17 5592
spec 52803 5 52804
spec 52800 1 52805
= 150 1
spec 14 5 15693
subst 7281 13 8 52808 5592
subst 52807 42 8 52809 15847
mp 36 52806 52810
intro 52811
gen 52812
gen 52813
gen 52814
mp 47 52798 52815
intro 52816
+ 17 208
= 52818 51445
imp 52819 37
imp 38 52820
all 52821
= 20214 19077
imp 52823 119
ind 38
subst 52368 19077 1 20221 5592
subst 2491 20214 1 52826 51681
intro 52827
mp 52824 52825 52828
= 51710 9
inj 25 8
law 52831
+ 127 6
= 52833 1
subst 52834 51445 9 51462 5592
= 1 52833
addS 17 1
law 52837
refl 52818
law 52839
subst 52836 52818 51710 52838 52840
subst 51712 52818 9 52835 52841
mp 52830 52832 52842
mp 36 5592 52843
intro 52844
intro 52845
gen 52846
mp 52822 52829 52847
gen 52848
gen 52849
mp 41 52817 52850
intro 52851
+ 127 18
= 52853 1
subst 15839 15840 31 15851 15857
= 1 5357
+ 2801 1
= 52857 15703
spec 15674 5 15675
spec 52858 1 52859
subst 52856 19 20 52860 15856
subst 52854 19 31 52855 52861
gen 52862
gen 52863
gen 52864
mp 35 52852 52865
intro 52866
+ 17 13
+ 150 17
= 1 52869
spec 15674 1 15675
spec 7334 5 52871
refl 26
law 52873
subst 52870 26 52868 52872 52874
= 52853 128
refl 20
law 52877
subst 52876 8 13 23595 52878
subst 52854 52868 26 52875 52879
subst 15839 20 26 52880 52860
gen 52881
gen 52882
gen 52883
mp 30 52867 52884
intro 52885
+ 18 208
+ 17 51445
= 52887 52888
imp 21 52889
all 52890
+ 8 0
+ 5 19077
= 52892 52893
ind 21
+ 18 0
= 52896 1
= 18 25
subst 52898 1 19077 22802 31940
add0 8
law 52900
subst 52897 8 52893 52899 52901
mp 52894 52895 52902
+ 2801 6
= 52904 1
s 19
s 5357
= 52907 1
s 20
s 52853
= 52910 1
+ 17 9
+ 127 20257
= 52913 128
refl 52912
law 52915
subst 52914 9 51445 51465 52916
= 1 52913
addS 17 8
law 52919
subst 52918 52912 52909 52920 52916
subst 52911 52912 52888 52917 52921
= 52907 208
refl 52906
law 52924
subst 52923 19 20 5592 52925
subst 52908 52909 52888 52922 52926
addS 18 1
law 52928
subst 52905 52906 52888 52927 52929
intro 52930
gen 52931
mp 52891 52903 52932
gen 52933
gen 52934
mp 24 52886 52935
intro 52936
= 51445 47379
imp 14 52938
all 52939
= 19077 2
ind 14
= 1 36604
refl 2
law 52944
subst 52943 2 1 34865 52945
subst 20215 1 2 52946 20221
mp 52941 52942 52947
s 13
= 1 47382
spec 11 1 5592
spec 10 5 52951
subst 52950 47379 52949 52952 47411
= 20257 208
refl 9
law 52955
subst 52954 8 13 5592 52956
subst 51458 52949 47379 52953 52957
subst 51677 9 47379 52958 51462
intro 52959
gen 52960
mp 52940 52948 52961
gen 52962
mp 16 52937 52963
intro 52964
+ 6 208
s 51445
= 52966 52967
imp 10 52968
all 52969
+ 208 0
= 52971 38735
ind 10
+ 6 0
= 52974 1
subst 51624 1 19077 22802 51643
add0 208
law 52977
subst 52975 208 38735 52976 52978
mp 52972 52973 52979
+ 183 6
= 52981 1
s 7
s 47385
= 52984 1
s 9
= 20294 208
refl 52986
law 52988
subst 52987 9 51445 51465 52989
= 52984 208
refl 52983
law 52992
subst 52991 7 9 5592 52993
subst 52985 52986 52967 52990 52994
addS 6 1
law 52996
subst 52982 52983 52967 52995 52997
intro 52998
gen 52999
mp 52970 52980 53000
gen 53001
mp 12 52965 53002
intro 53003
+ 0 208
= 53005 208
imp 3 53006
all 53007
= 19076 0
ind 3
mp 53009 53010 16190
+ 0 6
= 53012 1
s 2
s 36604
= 53015 208
refl 53014
law 53017
subst 53016 2 1 5592 53018
addS 0 1
law 53020
subst 53013 53014 208 53019 53021
intro 53022
gen 53023
mp 53008 53011 53024
mp 4 53004 53025"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 12
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 8
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 7
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 4
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 5
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 9
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 4
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 1
theorem result27 : part27.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part27.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 13 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 12 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 8 result18
    (link Peanis.Theory.pa target part18.rest 7 result19
    (link Peanis.Theory.pa target part19.rest 4 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 5 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 9 result24
    (link Peanis.Theory.pa target part24.rest 4 result25
    (link Peanis.Theory.pa target part25.rest 1 result26
    (link Peanis.Theory.pa target part26.rest 1 result27 bodyOk))))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 + n6) = n1) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n3) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = n1) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n6) = n1) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n3) = n7))))))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n4 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 + n6) = n1)))))))))))) :=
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
