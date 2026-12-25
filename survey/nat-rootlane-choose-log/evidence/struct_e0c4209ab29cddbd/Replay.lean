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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n7
v n3
+ 19 20
v n8
= 21 22
s 11
s 24
+ 25 2
v n1
* 24 27
s 28
= 26 29
imp 30 6
all 31
imp 32 6
* 2 29
+ 34 24
= 10 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
s 10
+ 43 2
v n13
= 44 45
imp 46 6
all 47
imp 48 6
s 27
+ 50 2
* 43 20
s 52
= 51 53
imp 54 6
all 55
imp 56 6
* 2 53
+ 58 27
= 4 59
imp 60 6
all 61
imp 62 6
imp 63 6
imp 57 64
imp 65 6
* 43 27
s 67
+ 68 2
s 43
* 70 20
s 71
= 69 72
imp 73 6
all 74
imp 75 6
* 2 72
+ 77 67
= 4 78
imp 79 6
all 80
imp 81 6
imp 82 6
imp 76 83
imp 84 6
imp 66 85
imp 49 86
all 87
all 88
v n11
s 90
* 91 27
s 92
= 3 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 0
= 10 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 89 107
imp 108 6
imp 109 6
imp 42 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
v n12
= 44 119
imp 120 6
all 121
imp 122 6
imp 123 86
all 124
all 125
s 4
+ 127 2
v n10
s 129
* 130 27
s 131
= 128 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 4
= 10 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 126 146
imp 147 6
imp 148 6
imp 42 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
= 44 22
imp 158 6
all 159
imp 160 6
imp 161 86
all 162
all 163
s 20
+ 165 2
v n6
s 167
* 168 27
s 169
= 166 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 20
= 10 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 164 184
imp 185 6
imp 186 6
imp 42 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 27 2
* 196 167
= 197 10
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 118 205
imp 206 6
imp 207 6
imp 23 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 26 167
imp 227 6
all 228
imp 229 6
= 196 19
imp 231 6
all 232
imp 233 6
= 2 24
imp 235 6
= 2 167
imp 236 237
imp 234 238
all 239
imp 240 6
imp 230 241
imp 242 6
+ 19 2
= 244 24
imp 245 6
all 246
imp 247 6
imp 248 12
= 20 11
imp 250 12
* 27 119
s 252
+ 253 2
= 254 72
imp 255 6
all 256
imp 257 6
+ 77 252
= 4 259
imp 260 6
all 261
imp 262 6
imp 263 6
imp 258 264
imp 265 6
imp 66 266
imp 161 267
all 268
all 269
imp 270 184
imp 271 6
imp 272 6
imp 42 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 278 6
all 279
imp 280 6
* 2 27
= 282 4
imp 283 6
imp 281 284
imp 285 6
imp 286 6
all 287
imp 288 6
= 26 19
imp 290 6
all 291
imp 292 6
imp 250 6
* 19 2
= 295 27
imp 296 6
all 297
imp 298 6
imp 299 6
imp 294 300
imp 293 301
imp 302 6
imp 289 303
imp 304 6
imp 305 6
imp 251 306
imp 307 6
imp 308 6
imp 249 309
imp 310 6
imp 311 6
all 312
imp 313 6
imp 243 314
imp 243 6
= 27 11
imp 316 317
imp 318 6
imp 315 319
imp 320 6
+ 167 2
= 322 24
imp 323 6
all 324
imp 325 6
= 2 11
imp 326 327
= 4 11
imp 329 327
+ 24 2
= 331 0
imp 332 6
all 333
imp 334 6
= 44 167
imp 336 6
all 337
imp 338 6
* 27 90
s 340
+ 341 2
= 342 72
imp 343 6
all 344
imp 345 6
+ 77 340
= 4 347
imp 348 6
all 349
imp 350 6
imp 351 6
imp 346 352
imp 353 6
imp 66 354
imp 339 355
all 356
all 357
* 127 27
s 359
= 166 360
imp 361 6
all 362
imp 363 6
* 2 360
+ 365 20
= 10 366
imp 367 6
all 368
imp 369 6
imp 370 6
imp 364 371
imp 372 6
imp 373 6
imp 358 374
imp 375 6
imp 376 6
imp 42 377
imp 378 6
imp 379 6
all 380
imp 381 6
imp 382 6
all 383
imp 384 6
+ 27 2
= 386 167
imp 387 6
all 388
imp 389 6
+ 168 2
* 27 19
= 391 392
imp 393 6
all 394
imp 395 6
imp 396 6
imp 390 397
imp 398 6
imp 399 6
imp 385 400
imp 401 6
imp 402 6
all 403
imp 404 6
imp 335 405
imp 230 406
imp 407 6
imp 330 408
imp 409 6
imp 410 6
imp 328 411
imp 412 6
+ 10 2
= 414 27
imp 415 6
all 416
imp 417 6
imp 413 418
imp 321 419
imp 226 420
all 421
all 422
all 423
all 424
all 425
all 426"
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
= 184 0
imp 644 89
all 645
imp 646 89
imp 647 498
all 648
all 649
imp 303 89
imp 650 651
imp 652 89
imp 653 89
imp 303 654
imp 655 89
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
+ 51 1
= 663 6
imp 664 89
all 665
imp 666 89
all 667
= 663 17
imp 669 89
all 670
imp 671 89
= 663 5
imp 673 89
all 674
imp 675 89
= 663 69
imp 677 89
all 678
imp 679 89
imp 676 680
imp 672 681
all 682
all 683
= 391 17
imp 685 89
all 686
imp 687 89
= 391 69
imp 689 89
all 690
imp 691 89
imp 688 692
all 693
all 694
all 695
imp 188 123
all 697
all 698
= 25 69
imp 700 89
all 701
imp 702 89
imp 676 703
all 704
all 705
= 8 127
imp 707 89
all 708
imp 709 89
imp 710 255
imp 676 711
all 712
imp 136 89
imp 713 714
imp 715 89
imp 716 89
imp 676 717
imp 718 89
imp 719 89
all 720
imp 721 89
all 722
all 723
= 7 348
imp 725 89
all 726
imp 727 89
* 348 1
+ 729 5
= 730 17
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 737 89
all 738
imp 739 89
all 740
all 741
* 310 1
+ 743 5
= 744 142
imp 745 89
all 746
imp 747 89
imp 748 89
imp 314 749
imp 750 89
imp 751 323
all 752
all 753
all 754
all 755
imp 323 89
all 757
imp 758 89
all 759
all 760
all 761
imp 676 212
all 763
* 5 5
* 5 765
s 766
= 58 767
imp 768 89
all 769
imp 770 89
imp 676 771
all 772
* 127 17
* 774 59
* 163 70
= 775 776
all 777
all 778
all 779
all 780
= 663 142
imp 782 89
all 783
imp 784 89
= 8 142
imp 786 89
all 787
imp 788 89
= 59 350
imp 790 89
all 791
imp 792 89
imp 789 793
imp 676 794
all 795
* 183 350
s 797
* 798 5
* 348 350
s 800
* 801 1
s 802
= 799 803
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 425 810
imp 474 811
imp 796 812
imp 785 813
all 814
all 815
all 816
all 817
s 70
* 5 819
+ 820 1
* 17 821
s 822
s 69
* 824 819
= 823 825
all 826
all 827
all 828
imp 219 273
imp 676 830
all 831
= 7 127
imp 833 89
all 834
imp 835 89
* 6 142
s 837
* 838 1
* 348 142
s 840
* 841 17
s 842
= 839 843
imp 844 89
all 845
imp 846 89
imp 836 847
all 848
imp 849 89
all 850
imp 851 89
imp 832 852
imp 672 853
all 854
all 855
s 729
+ 774 5
* 857 858
+ 17 859
* 1 858
+ 861 17
* 862 348
+ 863 5
= 860 864
all 865
all 866
all 867
all 868
= 184 841
imp 870 89
all 871
imp 872 89
* 1 841
+ 874 17
= 350 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
* 841 1
= 883 5
imp 884 89
all 885
imp 886 89
+ 350 5
= 888 875
imp 889 89
all 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 887 895
imp 882 896
all 897
all 898
all 899
all 900
all 901
= 663 127
imp 903 89
all 904
imp 905 89
= 59 142
imp 907 89
all 908
imp 909 89
imp 710 910
imp 676 911
all 912
= 5 875
imp 914 89
all 915
imp 916 89
imp 917 89
imp 873 918
imp 919 89
= 184 350
imp 921 89
all 922
imp 923 89
* 183 476
s 925
= 7 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 5
= 304 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
= 127 932
imp 940 89
all 941
imp 942 89
imp 943 89
imp 930 944
imp 945 89
imp 939 946
imp 924 947
all 948
all 949
imp 950 89
imp 920 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 710 956
imp 913 957
imp 906 958
all 959
all 960
all 961
all 962
imp 323 789
all 964
all 965
all 966
all 967
= 541 351
imp 969 89
all 970
imp 971 89
* 540 5
+ 973 127
= 974 350
* 540 1
+ 976 17
= 977 350
imp 978 219
imp 975 979
imp 972 980
all 981
all 982
all 983
all 984
all 985
all 986
= 184 348
imp 988 89
all 989
imp 990 89
+ 729 17
= 992 142
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
= 730 142
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 728 1004
imp 1005 89
imp 1006 119
imp 999 1007
all 1008
all 1009
all 1010
all 1011
imp 323 751
all 1013
all 1014
all 1015
all 1016
= 7 841
imp 1018 89
all 1019
imp 1020 89
+ 874 5
= 350 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 119
imp 882 1030
all 1031
all 1032
all 1033
all 1034
all 1035
= 143 5
imp 1037 89
all 1038
imp 1039 89
* 183 142
s 1041
= 7 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 5
= 127 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
imp 939 1055
imp 924 1056
all 1057
all 1058
imp 1059 89
all 1060
imp 1061 89
imp 1040 1062
imp 713 1063
imp 676 1064
all 1065
all 1066
all 1067
all 1068
s 973
= 349 1070
imp 1071 89
all 1072
imp 1073 89
* 1 1070
+ 1075 127
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1074 1081
imp 1082 89
= 184 476
imp 1084 89
all 1085
imp 1086 89
* 183 304
s 1088
= 7 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 5
= 324 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1102 323
imp 1087 1103
all 1104
all 1105
imp 1106 89
imp 1083 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
all 1115
all 1116
all 1117
all 1118
* 183 324
s 1120
= 7 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 5
= 503 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 939
imp 924 1135
all 1136
all 1137
= 184 127
imp 1139 89
all 1140
imp 1141 89
= 350 1048
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1046 1147
imp 1148 89
imp 1149 939
imp 1142 1150
imp 1138 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
all 1158
imp 1087 498
all 1160
all 1161
imp 1083 89
imp 1162 1163
imp 1164 89
imp 1165 89
imp 303 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
= 184 577
imp 1175 89
all 1176
imp 1177 89
imp 1178 498
all 1179
all 1180
* 540 127
s 1182
+ 1183 1
s 540
* 1185 5
s 1186
= 1184 1187
imp 1188 89
all 1189
imp 1190 89
* 1 1187
+ 1192 1182
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1191 1198
imp 1199 89
imp 1200 89
imp 1181 1201
imp 1202 89
imp 1203 89
imp 303 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1174 1212
all 1213
all 1214
imp 1174 89
all 1216
imp 1217 89
all 1218
* 5 350
s 1220
+ 1221 1
= 1222 330
imp 1223 89
all 1224
imp 1225 89
+ 335 1220
= 142 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1226 1232
imp 1233 89
imp 323 1234
imp 647 1235
all 1236
all 1237
imp 1238 651
imp 1239 89
imp 1240 89
imp 303 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
all 1249
= 541 127
imp 1251 89
all 1252
imp 1253 89
s 161
+ 1255 1
= 1256 163
imp 1257 89
all 1258
imp 1259 89
imp 123 1260
imp 672 1261
imp 1254 1262
all 1263
all 1264
all 1265
all 1266
* 5 304
s 1268
+ 1269 1
= 1270 330
imp 1271 89
all 1272
imp 1273 89
+ 335 1268
= 142 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1274 1280
imp 1281 89
imp 323 1282
imp 1087 1283
all 1284
all 1285
imp 1286 1163
imp 1287 89
imp 1288 89
imp 303 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1178 1283
all 1298
all 1299
* 127 350
s 1301
+ 1302 1
= 1303 1187
imp 1304 89
all 1305
imp 1306 89
+ 1192 1301
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 1315 89
imp 1300 1316
imp 1317 89
imp 1318 89
imp 303 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1297 1327
all 1328
all 1329
all 1330
= 143 51
imp 1332 89
all 1333
imp 1334 89
imp 1335 285
= 17 0
imp 1337 285
* 5 503
s 1339
+ 1340 1
= 1341 330
imp 1342 89
all 1343
imp 1344 89
+ 335 1339
= 142 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1345 1351
imp 1352 89
imp 323 1353
imp 308 1354
all 1355
all 1356
imp 1357 367
imp 1358 89
imp 1359 89
imp 303 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 64 127
imp 1369 89
imp 1368 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
= 247 142
imp 1376 89
all 1377
imp 1378 89
imp 1337 89
* 142 1
= 1381 5
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1380 1386
imp 1379 1387
imp 1388 89
imp 1375 1389
imp 1390 89
imp 1391 89
imp 1338 1392
imp 1393 89
imp 1394 89
imp 1336 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
all 1403
all 1404
imp 416 89
all 1406
imp 1407 89
all 1408
all 1409
imp 1297 89
all 1411
imp 1412 89
all 1413
all 1414
= 70 5
imp 1416 89
all 1417
imp 1418 89
imp 1419 395
imp 688 1420
all 1421
all 1422
all 1423
* 5 476
s 1425
+ 1426 1
= 1427 330
imp 1428 89
all 1429
imp 1430 89
+ 335 1425
= 142 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 323 1439
imp 647 1440
all 1441
all 1442
= 349 290
imp 1444 89
all 1445
imp 1446 89
+ 295 127
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 1455 89
imp 1443 1456
imp 1457 89
imp 1458 89
imp 303 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 256
all 1468
all 1469
= 349 1187
imp 1471 89
all 1472
imp 1473 89
+ 1192 127
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 1482 89
imp 1300 1483
imp 1484 89
imp 1485 89
imp 303 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
* 1 127
= 5 1495
imp 1496 89
imp 378 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1494 1502
all 1503
all 1504
all 1505
= 541 353
imp 1507 89
all 1508
imp 1509 89
+ 358 142
= 17 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1510 1516
imp 1517 89
imp 1518 89
imp 347 1519
imp 1520 89
imp 1521 89
imp 303 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 378 119
imp 1530 1531
all 1532
all 1533
all 1534
all 1535
imp 1087 1354
all 1537
all 1538
imp 1539 1163
imp 1540 89
imp 1541 89
imp 303 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
+ 324 476
= 184 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 1354
all 1556
all 1557
* 350 127
s 1559
+ 1560 1
+ 476 142
s 1562
* 1563 5
s 1564
= 1561 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 1559
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
imp 1578 89
imp 1558 1579
imp 1580 89
imp 1581 89
imp 303 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1550 1590
all 1591
all 1592
imp 1297 1593
all 1594
all 1595
all 1596
imp 573 1354
all 1598
all 1599
= 541 579
imp 1601 89
all 1602
imp 1603 89
+ 584 142
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1604 1610
imp 1611 89
imp 1612 89
imp 1600 1613
imp 1614 89
imp 1615 89
imp 303 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1368 1419
imp 1624 1625
imp 147 1626
all 1627
all 1628
all 1629
all 1630
all 1631
* 774 1
= 1633 163
imp 1634 89
all 1635
imp 1636 89
imp 1637 1419
imp 1380 1638
all 1639
all 1640
all 1641
= 247 350
imp 1643 89
all 1644
imp 1645 89
* 5 532
s 1647
+ 1648 1
= 1649 330
imp 1650 89
all 1651
imp 1652 89
+ 335 1647
= 142 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 323 1661
imp 308 1662
all 1663
all 1664
imp 1665 367
imp 1666 89
imp 1667 89
imp 303 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 1369
all 1677
* 350 1
= 1679 5
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
= 184 503
imp 1685 89
all 1686
imp 1687 89
imp 1688 1662
all 1689
all 1690
s 304
* 1692 5
s 1693
= 349 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 127
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
imp 1707 89
imp 1691 1708
imp 1709 89
imp 1710 89
imp 303 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 910
all 1720
= 143 17
imp 1722 89
all 1723
imp 1724 89
imp 1721 1725
imp 1725 1721
imp 1727 89
imp 1726 1728
imp 1729 89
imp 1684 1730
imp 1678 1731
imp 1380 1732
imp 1646 1733
all 1734
all 1735
all 1736
all 1737
all 1738
+ 350 1
= 1740 51
imp 1741 89
all 1742
imp 1743 89
imp 1744 1337
imp 287 1337
imp 573 1662
all 1747
all 1748
imp 1749 593
imp 1750 89
imp 1751 89
imp 303 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
* 1 17
= 1761 142
imp 1762 89
imp 1760 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
= 1679 17
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 390 1773
imp 1646 1774
imp 1775 89
imp 1768 1776
imp 1777 89
imp 1778 89
imp 1746 1779
imp 1780 89
imp 1781 89
imp 1745 1782
imp 1783 89
imp 1368 1369
imp 1784 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1785
imp 1397 1792
all 1793
all 1794
all 1795
all 1796
imp 1397 1388
all 1798
all 1799
all 1800
all 1801
imp 1368 910
all 1803
imp 1397 1804
all 1805
all 1806
all 1807
all 1808
imp 1397 1336
all 1810
all 1811
all 1812
all 1813
+ 476 1
= 1815 51
imp 1816 89
all 1817
imp 1818 89
imp 1819 287
= 142 0
imp 1821 287
* 5 478
s 1823
+ 1824 1
= 1825 330
imp 1826 89
all 1827
imp 1828 89
+ 335 1823
= 142 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
imp 323 1837
imp 1688 1838
all 1839
all 1840
imp 1841 1708
imp 1842 89
imp 1843 89
imp 303 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
= 1495 350
imp 1853 89
imp 1852 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
= 247 476
imp 1860 89
all 1861
imp 1862 89
imp 1821 89
* 476 1
= 1865 127
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1864 1870
imp 1863 1871
imp 1872 89
imp 1859 1873
imp 1874 89
imp 1875 89
imp 1822 1876
imp 1877 89
imp 1878 89
imp 1820 1879
imp 1880 89
imp 1819 285
imp 1821 285
imp 308 1838
all 1884
all 1885
imp 1886 367
imp 1887 89
imp 1888 89
imp 303 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 64 350
imp 1898 89
imp 1897 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
= 1865 5
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1864 1909
imp 1863 1910
imp 1911 89
imp 1904 1912
imp 1913 89
imp 1914 89
imp 1883 1915
imp 1916 89
imp 1917 89
imp 1882 1918
imp 1919 89
= 127 5
imp 1920 1921
imp 1881 1922
all 1923
all 1924
all 1925
all 1926
all 1927
all 1928
imp 1920 89
all 1930
imp 1931 89
imp 1932 274
all 1933
imp 1397 1934
all 1935
all 1936
all 1937
all 1938
imp 231 89
all 1940
imp 1941 89
imp 1942 206
all 1943
imp 255 255
imp 102 1945
all 1946
imp 1947 89
imp 92 1948
imp 1949 89
imp 1950 89
imp 102 1951
imp 1952 89
all 1953
+ 69 1
= 1955 127
imp 1956 89
imp 836 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 676 1965
all 1966
all 1967
= 1 127
imp 1337 1969
+ 391 5
= 1971 142
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 836 1976
imp 1977 89
imp 906 1978
imp 1979 89
imp 1970 1980
imp 1981 89
imp 1959 1982
all 1983
all 1984
all 1985
all 1986
imp 285 274
+ 70 5
= 1989 127
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 425 1994
imp 1995 89
imp 672 1996
imp 1997 89
imp 1988 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
all 2003
all 2004
imp 273 255
imp 910 2006
all 2007
imp 2008 89
imp 255 2009
imp 2010 89
imp 2011 89
imp 273 2012
imp 2013 89
imp 910 255
imp 273 2015
all 2016
imp 2017 89
imp 273 2018
imp 2019 89
imp 2020 89
imp 255 2021
imp 2022 89
imp 2014 2023
all 2024
all 2025
all 2026
= 391 18
imp 2028 89
all 2029
imp 2030 89
imp 2031 395
imp 688 2032
all 2033
all 2034
all 2035
imp 2031 688
imp 395 2037
all 2038
all 2039
all 2040
+ 17 163
+ 0 391
= 2042 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 1419
all 2051
all 2052
* 350 5
+ 142 2054
+ 127 1679
= 2055 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
+ 127 2054
+ 17 1679
= 2064 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 2055 2065
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2072 2079
imp 2063 2080
all 2081
all 2082
all 2083
all 2084
* 142 5
+ 127 2086
+ 17 1381
= 2087 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
+ 17 2086
+ 127 1381
= 2096 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2095 2104
all 2105
all 2106
all 2107
= 1381 127
imp 2109 89
all 2110
imp 2111 89
imp 2095 2072
imp 2112 2113
all 2114
all 2115
all 2116
all 2117
imp 1419 2050
all 2119
all 2120
imp 793 255
imp 910 2122
all 2123
imp 2124 89
imp 910 2125
imp 2126 89
imp 2127 89
imp 273 2128
imp 2129 89
imp 273 2122
all 2131
imp 2132 89
imp 910 2133
imp 2134 89
imp 2135 89
imp 255 2136
imp 2137 89
imp 2130 2138
imp 2063 2139
all 2140
all 2141
all 2142
all 2143
= 7 142
imp 2145 89
all 2146
imp 2147 89
+ 774 1
= 2149 142
imp 2150 89
imp 2148 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 906 2156
imp 2157 89
imp 1338 2158
imp 2159 89
imp 1959 2160
all 2161
all 2162
all 2163
all 2164
imp 285 206
imp 672 1962
imp 2167 89
imp 2166 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
all 2173
all 2174
= 349 350
imp 2176 89
all 2177
imp 2178 89
* 142 127
+ 2180 17
= 2181 350
imp 2182 89
imp 2179 2183
imp 2184 89
= 7 350
imp 2186 89
all 2187
imp 2188 89
+ 2086 1
= 2190 350
imp 2191 89
imp 2189 2192
imp 2193 89
= 17 1
imp 2195 89
imp 1921 2196
imp 2197 89
imp 2194 2198
imp 2185 2199
all 2200
all 2201
all 2202
all 2203
all 2204
all 2205
imp 1982 1959
imp 2160 2207
imp 906 2208
all 2209
all 2210
all 2211
all 2212
imp 1982 1956
imp 2160 2214
all 2215
all 2216
all 2217
all 2218
+ 142 391
= 2042 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2000 2227
all 2228
all 2229
all 2230
= 5 17
imp 287 2232
= 184 142
imp 2234 89
all 2235
imp 2236 89
+ 1381 17
= 2238 127
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 785 2245
imp 2246 89
imp 2233 2247
imp 2248 89
imp 793 2015
all 2250
imp 2251 89
imp 273 2252
imp 2253 89
imp 2254 89
imp 910 2255
imp 2256 89
imp 2138 2257
imp 2249 2258
all 2259
all 2260
all 2261
all 2262
imp 2014 89
all 2264
imp 2265 89
imp 474 2266
all 2267
all 2268
all 2269
all 2266
all 2271
imp 1419 1637
all 2273
all 2274
all 2275
= 391 350
imp 2277 89
all 2278
imp 2279 89
= 391 142
imp 2281 89
all 2282
imp 2283 89
= 59 476
imp 2285 89
all 2286
imp 2287 89
imp 793 910
imp 2288 2289
all 2290
imp 2291 89
imp 2284 2292
imp 2293 89
imp 2294 89
imp 2280 2295
imp 2296 89
* 17 350
= 59 2298
imp 2299 89
all 2300
imp 2301 89
* 17 142
= 59 2303
imp 2304 89
all 2305
imp 2306 89
* 17 127
= 59 2308
imp 2309 89
all 2310
imp 2311 89
imp 2307 2312
imp 2302 2313
imp 2297 2314
all 2315
all 2316
all 2317
all 2318
all 2319
imp 119 1419
all 2321
all 2322
imp 255 256
imp 273 2324
all 2325
= 55 17
imp 2327 89
all 2328
imp 2329 89
= 59 51
imp 2331 89
all 2332
imp 2333 89
imp 255 2334
imp 273 2335
all 2336
imp 2337 89
imp 97 2338
imp 2339 89
imp 2340 89
imp 2330 2341
imp 2342 89
imp 2326 2343
all 2344
all 2345
imp 273 256
imp 255 2347
all 2348
= 59 774
imp 2350 89
all 2351
imp 2352 89
imp 2353 273
imp 273 2353
imp 2355 89
imp 2354 2356
imp 2357 89
imp 2349 2358
all 2359
all 2360
all 2361
imp 910 256
imp 255 2363
all 2364
imp 2353 255
imp 255 2353
imp 2367 89
imp 2366 2368
imp 2369 89
imp 2365 2370
all 2371
all 2372
all 2373
imp 257 1969
imp 910 2375
all 2376
imp 2377 89
imp 389 2378
imp 2379 89
imp 688 89
imp 692 89
imp 396 2382
imp 2381 2383
imp 2380 2384
all 2385
all 2386
all 2387
= 247 304
imp 2389 89
all 2390
imp 2391 89
= 59 324
imp 2393 89
all 2394
imp 2395 89
= 1 304
imp 257 2397
imp 2396 2398
all 2399
imp 2400 89
imp 2392 2401
imp 2402 89
= 350 0
imp 2404 89
+ 304 1
= 2406 51
imp 2407 89
all 2408
imp 2409 89
imp 2410 287
imp 2404 287
v n12
* 5 2413
s 2414
+ 2415 1
= 2416 330
imp 2417 89
all 2418
imp 2419 89
+ 335 2414
= 142 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
imp 323 2428
imp 1688 2429
all 2430
all 2431
imp 2432 1708
imp 2433 89
imp 2434 89
imp 303 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
= 1761 476
imp 2444 89
imp 2443 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
* 304 1
= 2451 17
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2405 2456
imp 2392 2457
imp 2458 89
imp 2450 2459
imp 2460 89
imp 2461 89
imp 2412 2462
imp 2463 89
imp 2464 89
imp 2411 2465
imp 2466 89
imp 2410 1337
imp 1821 1337
imp 573 2429
all 2470
all 2471
imp 2472 593
imp 2473 89
imp 2474 89
imp 303 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 1899
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
= 2451 5
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 1864 2493
imp 2392 2494
imp 2495 89
imp 2488 2496
imp 2497 89
imp 2498 89
imp 2469 2499
imp 2500 89
imp 2501 89
imp 2468 2502
imp 2503 89
+ 127 17
= 2505 0
imp 2410 2506
* 350 142
= 2508 0
imp 2509 2506
+ 503 324
= 184 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 2429
all 2516
all 2517
+ 304 476
s 2519
* 2520 5
s 2521
= 349 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 127
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2535 89
imp 2518 2536
imp 2537 89
imp 2538 89
imp 303 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
* 1 69
* 476 350
= 2548 2549
imp 2550 89
imp 2547 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2509 89
= 2451 69
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2557 2562
imp 2392 2563
imp 2564 89
imp 2556 2565
imp 2566 89
imp 2567 89
imp 2510 2568
imp 2569 89
imp 2570 89
imp 2507 2571
imp 2572 89
imp 2504 2573
imp 2467 2574
imp 1864 2575
imp 2405 2576
imp 2403 2577
all 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
imp 285 89
imp 2509 287
= 64 2549
imp 2588 89
imp 2443 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2557 2493
imp 2392 2595
imp 2596 89
imp 2594 2597
imp 2598 89
imp 2599 89
imp 2587 2600
imp 2601 89
imp 2602 89
imp 2411 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2404 1337
= 64 476
imp 2610 89
imp 2483 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2405 2493
imp 2392 2617
imp 2618 89
imp 2616 2619
imp 2620 89
imp 2621 89
imp 2609 2622
imp 2623 89
imp 2624 89
imp 2468 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2410 285
imp 308 2429
all 2632
all 2633
imp 2634 367
imp 2635 89
imp 2636 89
imp 303 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 1899
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 2496
imp 2651 89
imp 2652 89
imp 1883 2653
imp 2654 89
imp 2655 89
imp 2631 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
= 17 8
imp 2661 2662
imp 2630 2663
imp 2608 2664
all 2665
all 2666
all 2667
imp 207 2668
imp 2586 2669
imp 2380 2670
all 2671
all 2672
all 2673
= 59 304
imp 2675 89
all 2676
imp 2677 89
= 1 476
imp 257 2679
imp 2678 2680
all 2681
imp 2682 89
imp 1863 2683
imp 2684 89
imp 2685 2608
imp 2685 89
imp 2687 1337
imp 2688 89
imp 2686 2689
imp 2690 89
imp 2685 2630
imp 2687 285
imp 2693 89
imp 2692 2694
imp 2695 89
imp 2685 2661
imp 2687 206
imp 2698 89
imp 2697 2699
imp 2700 89
imp 2701 2662
imp 2696 2702
imp 2691 2703
all 2704
all 2705
all 2706
imp 207 2707
imp 2586 2708
all 2709
all 2710
all 2711
imp 650 1456
imp 2713 89
imp 2714 89
imp 303 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 256
all 2724
imp 1181 1483
imp 2726 89
imp 2727 89
imp 303 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 308 498
all 2737
all 2738
imp 2739 367
imp 2740 89
imp 2741 89
imp 303 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
* 183 1
= 5 2751
imp 2752 89
imp 2750 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2736 2758
all 2759
all 2760
imp 1174 676
all 2762
all 2763
imp 2739 1519
imp 2765 89
imp 2766 89
imp 303 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2750 119
imp 2775 2776
all 2777
all 2778
all 2779
+ 1692 1
= 2781 476
imp 2782 89
all 2783
imp 2784 89
imp 2785 1821
= 1815 304
imp 2787 89
all 2788
imp 2789 89
+ 503 127
= 2791 532
v n15
= 184 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 498
all 2798
all 2799
v n13
s 2801
* 2802 5
s 2803
= 502 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 350
= 17 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
imp 2817 89
imp 2800 2818
imp 2819 89
imp 2820 89
imp 303 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
v n14
= 184 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 498
all 2835
all 2836
s 2413
* 2838 5
s 2839
= 541 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 142
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2853 89
imp 2837 2854
imp 2855 89
imp 2856 89
imp 303 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
* 59 324
= 2866 17
imp 2867 89
imp 604 2868
imp 2869 89
imp 2870 89
imp 2865 2871
imp 2872 89
imp 2873 89
imp 2829 2874
imp 2875 89
imp 2876 89
imp 2792 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2790 2891
imp 2892 89
imp 2786 2893
imp 2894 89
imp 604 606
imp 569 2896
imp 531 2897
imp 477 2898
imp 2895 2899
all 2900
all 2901
all 2902
all 2903
all 2904
all 2905
all 2906
imp 634 676
imp 474 2908
all 2909
all 2910
all 2911
+ 476 350
s 2913
+ 2914 1
= 2915 350
imp 2916 89
all 2917
imp 2918 89
imp 2919 287
= 1740 2913
imp 2921 89
all 2922
imp 2923 89
+ 324 127
= 2925 2511
+ 2830 2801
= 184 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 498
all 2932
all 2933
+ 2413 478
s 2935
* 2936 5
s 2937
= 502 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 350
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
imp 2951 89
imp 2934 2952
imp 2953 89
imp 2954 89
imp 303 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
= 184 2801
imp 2964 89
all 2965
imp 2966 89
imp 2967 498
all 2968
all 2969
s 478
* 2971 5
s 2972
= 541 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 142
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2986 89
imp 2970 2987
imp 2988 89
imp 2989 89
imp 303 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
* 59 304
= 2999 17
imp 3000 89
imp 604 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 3005 89
imp 3006 89
imp 2963 3007
imp 3008 89
imp 3009 89
imp 2926 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2924 3024
imp 3025 89
imp 2920 3026
imp 3027 89
= 502 544
imp 3029 89
all 3030
imp 3031 89
+ 549 350
= 17 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3032 3038
imp 3039 89
imp 3040 89
imp 539 3041
imp 3042 89
imp 3043 89
imp 303 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 1688 498
all 3053
all 3054
= 541 1694
imp 3056 89
all 3057
imp 3058 89
+ 1699 142
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3059 3065
imp 3066 89
imp 3067 89
imp 3055 3068
imp 3069 89
imp 3070 89
imp 303 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
+ 532 503
= 184 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 498
all 3085
all 3086
+ 324 304
s 3088
* 3089 5
s 3090
= 349 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 127
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3087 3105
imp 3106 89
imp 3107 89
imp 303 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
* 774 5
= 3117 1
imp 3116 3118
imp 3079 3119
imp 3052 3120
imp 3028 3121
all 3122
all 3123
all 3124
all 3125
all 3126
all 3127
imp 1335 1337
imp 285 1337
imp 1600 593
imp 3131 89
imp 3132 89
imp 303 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
= 64 17
imp 3142 89
imp 3141 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 2586 1386
imp 1379 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 3130 3154
imp 3155 89
imp 3156 89
imp 3129 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 2380 3162
imp 2380 89
imp 3164 285
imp 3165 89
imp 3163 3166
imp 3167 89
imp 3168 89
imp 604 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
all 3177
all 3178
imp 201 89
imp 3180 219
all 3181
all 3182
= 25 51
imp 3184 89
all 3185
imp 3186 89
imp 3187 429
imp 206 429
imp 647 1283
all 3190
all 3191
imp 3192 1456
imp 3193 89
imp 3194 89
imp 303 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
* 5 127
= 184 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 219 3209
imp 3210 89
imp 3211 89
imp 3203 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 676 3217
imp 269 3218
imp 3219 89
imp 3189 3220
imp 3221 89
imp 3222 89
imp 3188 3223
imp 3224 89
imp 425 3225
all 3226
all 3227
imp 284 206
imp 1087 344
all 3230
all 3231
imp 3232 1163
imp 3233 89
imp 3234 89
imp 303 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
* 5 142
= 349 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 710 3249
imp 3250 89
imp 3251 89
imp 3243 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 672 3257
imp 389 3258
imp 3259 89
imp 2166 3260
imp 3261 89
imp 3262 89
imp 3229 3263
imp 3264 89
imp 3265 3257
imp 672 3266
imp 389 3267
all 3268
all 3269
all 3270
= 541 1220
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 789 3276
imp 3277 89
imp 3278 89
imp 1368 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 906 3284
imp 1379 3285
imp 3286 89
imp 1338 3287
imp 3288 89
imp 3289 89
imp 1336 3290
imp 3291 89
imp 3248 3292
imp 710 3293
imp 3243 3294
imp 906 3295
imp 1379 3296
all 3297
all 3298
all 3299
all 3300
imp 1297 676
all 3302
all 3303
imp 676 3304
all 3305
imp 206 285
= 184 3244
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 219 3312
imp 3313 89
imp 3314 89
imp 378 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 676 3320
imp 389 3321
imp 3322 89
imp 3307 3323
imp 3324 89
imp 3325 89
imp 286 3326
imp 3327 89
imp 1297 3328
imp 389 3329
all 3330
all 3331
all 3332
= 6 0
imp 3334 206
= 663 183
imp 3336 89
all 3337
imp 3338 89
= 8 348
imp 3340 89
all 3341
imp 3342 89
s 348
+ 3344 1
= 3345 3244
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
imp 3352 89
imp 3243 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3339 3358
imp 389 3359
imp 3360 89
imp 3335 3361
imp 3362 89
imp 3363 89
imp 3229 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
all 3369
imp 251 3370
all 3371
= 8 51
imp 3373 89
all 3374
imp 3375 89
imp 3376 429
imp 429 429
= 663 0
imp 3379 89
all 3380
imp 3381 89
* 5 17
= 663 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 1942 3388
imp 3389 89
imp 3390 89
imp 1467 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3382 3396
imp 251 3397
imp 3398 89
imp 3378 3399
imp 3400 89
imp 3401 89
imp 3377 3402
imp 3403 89
all 3404
imp 3187 3225
all 3406
all 3407
imp 3265 89
all 3409
imp 3410 89
all 3411
all 3412
imp 1760 380
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 390 1684
imp 1646 3419
imp 3420 89
imp 3418 3421
imp 3422 89
imp 3423 89
imp 1746 3424
imp 3425 89
imp 3426 89
imp 1745 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 1744 285
imp 1676 380
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 3421
imp 3439 89
imp 3440 89
imp 288 3441
imp 3442 89
imp 3443 89
imp 3433 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 119
imp 3432 3450
all 3451
all 3452
all 3453
all 3454
imp 3141 1899
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 1864 1386
imp 1379 3461
imp 3462 89
imp 3460 3463
imp 3464 89
imp 3465 89
imp 2469 3466
imp 3467 89
imp 3468 89
imp 3129 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2380 3474
imp 3475 3166
imp 3476 89
imp 1368 1899
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 3463
imp 3483 89
imp 3484 89
imp 1883 3485
imp 3486 89
imp 3487 89
imp 1336 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 2380 3493
imp 3164 206
imp 3495 89
imp 3494 3496
imp 3497 89
imp 3498 119
imp 3477 3499
all 3500
all 3501
all 3502
all 3503
imp 3055 1708
imp 3505 89
imp 3506 89
imp 303 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
= 1 142
imp 257 3516
imp 793 3517
all 3518
imp 3519 89
imp 1379 3520
imp 3521 89
imp 1744 287
imp 285 287
imp 1719 3143
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 2586 1684
imp 1646 3530
imp 3531 89
imp 3529 3532
imp 3533 89
imp 3534 89
imp 3524 3535
imp 3536 89
imp 3537 89
imp 3523 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3522 3543
imp 3522 89
imp 3545 1337
imp 3546 89
imp 3544 3547
imp 3548 89
imp 3549 89
imp 3515 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 1760 3143
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 3532
imp 3561 89
imp 3562 89
imp 3130 3563
imp 3564 89
imp 3565 89
imp 1745 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3522 3571
imp 3545 285
imp 3573 89
imp 3572 3574
imp 3575 89
imp 3576 89
imp 3515 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 119
imp 3555 3583
all 3584
all 3585
all 3586
all 3587
= 349 544
imp 3589 89
all 3590
imp 3591 89
+ 549 127
= 17 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3592 3598
imp 3599 89
imp 3600 89
imp 539 3601
imp 3602 89
imp 3603 89
imp 303 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
= 1 350
imp 257 3613
imp 2288 3614
all 3615
imp 3616 89
imp 1646 3617
imp 3618 89
imp 1819 1821
imp 285 1821
imp 536 1838
all 3622
all 3623
imp 3624 3601
imp 3625 89
imp 3626 89
imp 303 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 3143
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 2586 1909
imp 1863 3641
imp 3642 89
imp 3640 3643
imp 3644 89
imp 3645 89
imp 3621 3646
imp 3647 89
imp 3648 89
imp 3620 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3619 3654
imp 3619 89
imp 3656 287
imp 3657 89
imp 3655 3658
imp 3659 89
imp 3660 89
imp 3612 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
s 532
= 184 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 498
all 3672
all 3673
s 542
* 3675 5
s 3676
= 349 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 127
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3690 89
imp 3674 3691
imp 3692 89
imp 3693 89
imp 303 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 1852 3143
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 3643
imp 3708 89
imp 3709 89
imp 3524 3710
imp 3711 89
imp 3712 89
imp 1820 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3619 3718
imp 3656 1337
imp 3720 89
imp 3719 3721
imp 3722 89
imp 3723 89
imp 3702 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
= 351 0
imp 3730 285
= 64 577
imp 3732 89
imp 1676 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3730 89
imp 3739 1684
imp 1646 3740
imp 3741 89
imp 3738 3742
imp 3743 89
imp 3744 89
imp 3731 3745
imp 3746 89
imp 3747 89
imp 3433 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3522 3753
imp 3545 206
imp 3755 89
imp 3754 3756
imp 3757 89
= 5 25
imp 3758 3759
imp 3729 3760
imp 3666 3761
all 3762
all 3763
all 3764
all 3765
all 3766
imp 1419 89
imp 1400 206
all 3769
imp 3768 3770
all 3771
all 3772
imp 255 89
imp 3774 418
all 3775
all 3776
imp 207 123
imp 1419 3778
all 3779
all 3780
= 2181 0
imp 3782 285
+ 2508 127
= 64 3784
imp 3785 89
imp 1676 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3782 89
imp 3792 1684
imp 1646 3793
imp 3794 89
imp 3791 3795
imp 3796 89
imp 3797 89
imp 3783 3798
imp 3799 89
imp 3800 89
imp 3433 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3522 3806
imp 3807 3756
imp 3808 89
imp 3809 206
all 3810
imp 836 3811
imp 676 3812
all 3813
all 3814
all 3815
* 532 503
+ 3817 324
= 184 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 498
all 3823
all 3824
* 324 304
+ 3826 476
s 3827
* 3828 5
s 3829
= 349 3830
imp 3831 89
all 3832
imp 3833 89
* 1 3830
+ 3835 127
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3834 3841
imp 3842 89
imp 3843 89
imp 3825 3844
imp 3845 89
imp 3846 89
imp 303 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 2443 3143
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 2586 2493
imp 2392 3861
imp 3862 89
imp 3860 3863
imp 3864 89
imp 3865 89
imp 3524 3866
imp 3867 89
imp 3868 89
imp 2411 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 2685 3874
imp 3875 2689
imp 3876 89
imp 3877 89
imp 3855 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
= 184 3817
imp 3884 89
all 3885
imp 3886 89
imp 3887 498
all 3888
all 3889
s 3826
* 3891 5
s 3892
= 349 3893
imp 3894 89
all 3895
imp 3896 89
* 1 3893
+ 3898 127
= 17 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3897 3904
imp 3905 89
imp 3906 89
imp 3890 3907
imp 3908 89
imp 3909 89
imp 303 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 2483 3143
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 3863
imp 3924 89
imp 3925 89
imp 3130 3926
imp 3927 89
imp 3928 89
imp 2468 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 2685 3934
imp 3935 2694
imp 3936 89
imp 3937 89
imp 3918 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 119
imp 3883 3944
all 3945
all 3946
imp 836 3947
all 3948
all 3949
all 3950
imp 1087 1662
all 3952
all 3953
imp 3954 1163
imp 3955 89
imp 3956 89
imp 303 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
= 150 0
imp 1819 3966
* 1 142
= 3968 0
imp 3969 3966
+ 503 304
= 184 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 1838
all 3976
all 3977
+ 304 350
s 3979
* 3980 5
s 3981
= 349 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 127
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
imp 3995 89
imp 3978 3996
imp 3997 89
imp 3998 89
imp 303 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
= 1495 1220
imp 4008 89
imp 4007 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3969 89
imp 4015 1870
imp 1863 4016
imp 4017 89
imp 4014 4018
imp 4019 89
imp 4020 89
imp 3970 4021
imp 4022 89
imp 4023 89
imp 3967 4024
imp 4025 89
imp 3965 4026
imp 1881 4027
imp 1864 4028
imp 1863 4029
all 4030
all 4031
all 4032
all 4033
all 4034
all 4035
= 502 579
imp 4037 89
all 4038
imp 4039 89
+ 584 350
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 4048 89
imp 1749 4049
imp 4050 89
imp 4051 89
imp 303 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
= 1301 0
imp 4061 1337
* 142 476
= 64 4063
imp 4064 89
imp 2483 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4061 89
imp 4071 2493
imp 2392 4072
imp 4073 89
imp 4070 4074
imp 4075 89
imp 4076 89
imp 4062 4077
imp 4078 89
imp 4079 89
imp 2468 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 2404 285
imp 2645 2611
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 2619
imp 4092 89
imp 4093 89
imp 4086 4094
imp 4095 89
imp 4096 89
imp 2631 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
+ 1 127
= 5 4103
imp 4102 4104
imp 4085 4105
imp 4060 4106
all 4107
all 4108
all 4109
imp 2586 4110
imp 389 4111
all 4112
all 4113
all 4114
= 184 51
imp 4116 89
all 4117
imp 4118 89
imp 4119 1235
all 4120
all 4121
* 246 5
s 4123
= 349 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 127
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4137 89
imp 4122 4138
imp 4139 89
imp 4140 89
imp 303 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
all 4149
= 2180 0
imp 4151 1337
= 64 2508
imp 4153 89
imp 1760 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4151 89
imp 4160 1684
imp 1646 4161
imp 4162 89
imp 4159 4163
imp 4164 89
imp 4165 89
imp 4152 4166
imp 4167 89
imp 4168 89
imp 1745 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
+ 1 51
= 5 4175
imp 3449 4176
imp 4174 4177
all 4178
all 4179
imp 207 4180
imp 269 4181
all 4182
all 4183
* 532 504
= 184 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 498
all 4190
all 4191
* 324 1692
s 4193
* 4194 5
s 4195
= 349 4196
imp 4197 89
all 4198
imp 4199 89
* 1 4196
+ 4201 127
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4200 4207
imp 4208 89
imp 4209 89
imp 4192 4210
imp 4211 89
imp 4212 89
imp 303 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 2410 1821
imp 536 2429
all 4223
all 4224
imp 4225 3601
imp 4226 89
imp 4227 89
imp 303 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 3143
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 3863
imp 4242 89
imp 4243 89
imp 3621 4244
imp 4245 89
imp 4246 89
imp 4222 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 2685 4252
imp 2687 287
imp 4254 89
imp 4253 4255
imp 4256 89
imp 4257 89
imp 4221 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 3918 3878
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
= 540 0
imp 4269 285
= 64 351
imp 4271 89
imp 1897 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4269 89
imp 4278 1909
imp 1863 4279
imp 4280 89
imp 4277 4281
imp 4282 89
imp 4283 89
imp 4270 4284
imp 4285 89
imp 4286 89
imp 1882 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 3619 4292
imp 3656 206
imp 4294 89
imp 4293 4295
imp 4296 89
+ 8 51
= 17 4298
imp 4297 4299
imp 4268 4300
imp 4263 4301
all 4302
all 4303
all 4304
imp 280 4305
all 4306
all 4307
* 503 324
= 184 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 498
all 4314
all 4315
* 304 476
s 4317
* 4318 5
s 4319
= 349 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 127
= 17 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
imp 4333 89
imp 4316 4334
imp 4335 89
imp 4336 89
imp 303 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 3724
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 1819 1337
imp 573 1838
all 4352
all 4353
imp 4354 593
imp 4355 89
imp 4356 89
imp 303 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 3143
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 3643
imp 4371 89
imp 4372 89
imp 3130 4373
imp 4374 89
imp 4375 89
imp 4351 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 3619 4381
imp 3656 285
imp 4383 89
imp 4382 4384
imp 4385 89
imp 4386 89
imp 604 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 5 42
imp 4392 4393
imp 4350 4394
all 4395
all 4396
all 4397
imp 264 4398
all 4399
imp 1337 206
+ 163 1
= 4402 17
imp 4403 89
imp 2148 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 906 4409
imp 4410 89
imp 4401 4411
imp 4412 89
imp 3515 3878
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 604 3938
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 4393
imp 4418 4424
all 4425
all 4426
imp 4413 4427
imp 2380 4428
all 4429
all 4430
all 4431
all 1957
imp 4433 89
imp 2170 4434
all 4435
all 4436
all 4437
s 148
+ 4439 1
= 4440 150
imp 4441 89
all 4442
imp 4443 89
imp 123 4444
imp 1254 4445
all 4446
all 4447
all 4448
all 4449
* 17 6
= 349 4451
imp 4452 89
all 4453
imp 4454 89
imp 2170 4455
imp 672 4456
all 4457
all 4458
all 4459
= 4402 142
imp 4461 89
all 4462
imp 4463 89
imp 219 4464
imp 4464 219
imp 4466 89
imp 4465 4467
imp 4468 89
imp 2160 4469
imp 906 4470
all 4471
all 4472
all 4473
all 4474
= 663 304
imp 4476 89
all 4477
imp 4478 89
+ 350 142
s 4480
= 1815 4481
imp 4482 89
all 4483
imp 4484 89
= 476 0
imp 4486 1337
= 7 324
imp 4488 89
all 4489
imp 4490 89
* 304 127
+ 4492 1
= 4493 350
imp 4494 89
imp 4491 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4479 4500
imp 4501 89
imp 4487 4502
imp 4503 89
imp 4486 285
* 304 17
+ 4506 1
= 4507 142
imp 4508 89
imp 4491 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4479 4514
imp 4515 89
imp 4505 4516
imp 4517 89
imp 4486 206
* 304 5
+ 4520 1
= 4521 476
imp 4522 89
imp 4491 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4479 4528
imp 4529 89
imp 4519 4530
imp 4531 89
s 2505
= 8 4533
imp 4534 89
all 4535
imp 4536 89
imp 4532 4537
imp 4518 4538
imp 4504 4539
imp 4485 4540
imp 4479 4541
all 4542
all 4543
all 4544
all 4545
all 4546
all 4547
all 4548
imp 474 216
imp 132 206
imp 4551 89
imp 4550 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
all 4557
all 4558
= 663 350
imp 4560 89
all 4561
imp 4562 89
imp 1368 123
imp 1624 4564
imp 147 4565
imp 4563 4566
all 4567
all 4568
all 4569
all 4570
all 4571
= 8 350
imp 4573 89
all 4574
imp 4575 89
= 502 1425
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4576 4581
imp 4582 89
imp 4583 89
imp 1760 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 785 4589
imp 1646 4590
imp 4591 89
imp 1746 4592
imp 4593 89
imp 4594 89
imp 1745 4595
imp 4596 89
= 541 5
imp 4598 89
all 4599
imp 4600 89
imp 1550 4601
imp 469 4602
imp 4597 4603
imp 785 4604
imp 1646 4605
all 4606
all 4607
all 4608
all 4609
all 4610
imp 3265 676
imp 132 4612
imp 389 4613
all 4614
all 4615
all 4616
= 128 142
imp 4618 89
all 4619
imp 4620 89
= 18 127
imp 4621 4622
imp 147 285
imp 4624 89
imp 4623 4625
imp 4626 89
= 174 142
imp 4628 89
all 4629
imp 4630 89
imp 4631 219
imp 4627 4632
all 4633
all 4634
all 4635
all 4636
imp 789 474
imp 1550 4638
imp 4597 4639
imp 1646 4640
all 4641
all 4642
all 4643
all 4644
all 4645
imp 1550 789
imp 474 4647
imp 4597 4648
imp 785 4649
imp 1646 4650
all 4651
all 4652
all 4653
all 4654
all 4655
imp 3265 206
imp 284 4657
all 4658
all 4659
all 4660
all 4650
all 4662
all 4663
all 4664
all 4665
imp 3187 206
imp 429 206
= 663 3204
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 1942 4673
imp 4674 89
imp 4675 89
imp 1297 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 3382 4681
imp 269 4682
imp 4683 89
imp 4668 4684
imp 4685 89
imp 4686 89
imp 4667 4687
imp 4688 89
imp 4689 206
all 4690
all 4691
imp 2148 4462
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 906 4697
imp 4698 89
imp 4401 4699
imp 4700 89
imp 4701 119
imp 2160 4702
all 4703
all 4704
all 4705
all 4706
= 1955 0
imp 4708 89
imp 836 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 672 4714
imp 4715 89
imp 2166 4716
imp 4717 89
imp 4718 206
all 4719
all 4720
= 2781 544
imp 4722 89
all 4723
imp 4724 89
+ 549 304
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 89
imp 4225 4734
imp 4735 89
imp 4736 89
imp 303 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
= 7 476
imp 4746 89
all 4747
imp 4748 89
+ 2508 1
= 4750 304
imp 4751 89
imp 4749 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4563 4757
imp 4758 89
imp 1822 4759
imp 4760 89
+ 324 1
= 4762 51
imp 4763 89
all 4764
imp 4765 89
imp 4766 1337
= 247 324
imp 4768 89
all 4769
imp 4770 89
* 5 2801
s 4772
+ 4773 1
= 4774 330
imp 4775 89
all 4776
imp 4777 89
+ 335 4772
= 142 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 323 4786
imp 573 4787
all 4788
all 4789
imp 4790 593
imp 4791 89
imp 4792 89
imp 303 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 502 1339
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4576 4806
imp 4807 89
imp 4808 89
imp 4801 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 785 4814
imp 4771 4815
imp 4816 89
imp 1746 4817
imp 4818 89
imp 4819 89
imp 4767 4820
imp 4821 89
imp 4766 285
imp 308 4787
all 4824
all 4825
imp 4826 367
imp 4827 89
imp 4828 89
imp 303 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
= 8 324
imp 4838 89
all 4839
imp 4840 89
+ 542 1
= 4842 1339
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
imp 4479 4855
imp 4771 4856
imp 4857 89
imp 4505 4858
imp 4859 89
imp 4860 89
imp 4823 4861
imp 4862 89
= 1815 17
imp 4864 89
all 4865
imp 4866 89
= 1740 5
imp 4867 4868
= 25 476
imp 4870 89
all 4871
imp 4872 89
imp 4873 206
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 2195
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
= 663 476
imp 4891 89
all 4892
imp 4893 89
= 7 304
imp 4895 89
all 4896
imp 4897 89
* 476 142
+ 4899 1
= 4900 350
imp 4901 89
imp 4898 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4894 4907
imp 4908 89
imp 2412 4909
imp 4910 89
= 502 1268
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4576 4916
imp 4917 89
imp 4918 89
imp 4365 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 785 4924
imp 1863 4925
imp 4926 89
imp 1746 4927
imp 4928 89
imp 4929 89
imp 4351 4930
imp 4931 89
= 8 476
imp 4933 89
all 4934
imp 4935 89
+ 577 1
= 4937 1268
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4936 4942
imp 4943 89
imp 4944 89
imp 1897 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4563 4950
imp 1863 4951
imp 4952 89
imp 1883 4953
imp 4954 89
imp 4955 89
imp 1882 4956
imp 4957 89
imp 672 673
imp 4667 89
imp 4959 4960
imp 4961 89
imp 4962 2195
imp 4958 4963
imp 4932 4964
imp 4911 4965
all 4966
all 4967
all 4968
all 4969
all 4970
all 4971
= 1740 142
imp 4973 89
all 4974
imp 4975 89
+ 1559 1
= 4977 142
imp 4978 89
imp 4749 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4563 4984
imp 4985 89
imp 2469 4986
imp 4987 89
imp 1676 4584
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 785 4993
imp 1646 4994
imp 4995 89
imp 288 4996
imp 4997 89
imp 4998 89
imp 3433 4999
imp 5000 89
imp 1744 206
= 541 1425
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 789 5007
imp 5008 89
imp 5009 89
imp 3965 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 906 5015
imp 1646 5016
imp 5017 89
imp 4401 5018
imp 5019 89
imp 5020 89
imp 5002 5021
imp 5022 89
imp 5023 4176
imp 5001 5024
imp 4988 5025
imp 4976 5026
imp 1646 5027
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
imp 255 119
imp 1419 5040
all 5041
all 5042
imp 2334 256
all 5044
imp 3187 3770
all 5046
all 5047
= 51 0
imp 5049 285
= 64 51
imp 5051 89
imp 378 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5049 89
imp 5058 396
imp 389 5059
imp 5060 89
imp 5057 5061
imp 5062 89
imp 5063 89
imp 5050 5064
imp 5065 89
imp 5066 89
imp 286 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 206
all 5073
all 5074
imp 280 5072
imp 5076 414
imp 5077 89
imp 5078 206
all 5079
all 5080
imp 2723 3169
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 206
all 5087
all 5088
= 2406 2914
imp 5090 89
all 5091
imp 5092 89
= 184 2413
imp 5094 89
all 5095
imp 5096 89
imp 5097 498
all 5098
all 5099
* 3667 5
s 5101
= 349 5102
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
imp 303 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 247 503
imp 5128 89
all 5129
imp 5130 89
= 59 532
imp 5132 89
all 5133
imp 5134 89
= 1 503
imp 257 5136
imp 5135 5137
all 5138
imp 5139 89
imp 5131 5140
imp 5141 89
+ 532 1
= 5143 51
imp 5144 89
all 5145
imp 5146 89
imp 5147 2404
imp 285 2404
* 5 2793
s 5150
+ 5151 1
= 5152 330
imp 5153 89
all 5154
imp 5155 89
+ 335 5150
= 142 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5156 5162
imp 5163 89
imp 323 5164
imp 482 5165
all 5166
all 5167
= 349 506
imp 5169 89
all 5170
imp 5171 89
+ 511 127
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
imp 303 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 3143
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
= 247 532
imp 5198 89
all 5199
imp 5200 89
* 532 1
= 5202 5
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 2586 5207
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
imp 5223 1821
imp 5224 89
imp 5222 5225
imp 5226 89
imp 5227 89
imp 5127 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 501 5181
imp 5234 89
imp 5235 89
imp 303 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5147 1821
imp 536 5165
all 5246
all 5247
imp 5248 3601
imp 5249 89
imp 5250 89
imp 303 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 3143
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 5210
imp 5265 89
imp 5266 89
imp 3621 5267
imp 5268 89
imp 5269 89
imp 5245 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5142 5275
imp 5223 287
imp 5277 89
imp 5276 5278
imp 5279 89
imp 5280 89
imp 5244 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5147 287
imp 1688 5165
all 5288
all 5289
imp 5290 1708
imp 5291 89
imp 5292 89
imp 303 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 3143
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 5210
imp 5307 89
imp 5308 89
imp 3524 5309
imp 5310 89
imp 5311 89
imp 5287 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5142 5317
imp 5223 1337
imp 5319 89
imp 5318 5320
imp 5321 89
imp 5322 89
imp 3612 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 4766 206
imp 1087 4787
all 5330
all 5331
imp 5332 1163
imp 5333 89
imp 5334 89
imp 303 5335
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
imp 4479 5348
imp 4771 5349
imp 5350 89
imp 4519 5351
imp 5352 89
imp 5353 89
imp 5329 5354
imp 5355 89
+ 2505 5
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
imp 264 5373
all 5374
hyp
imp 2483 380
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 390 2493
imp 2392 5382
imp 5383 89
imp 5381 5384
imp 5385 89
imp 5386 89
imp 1746 5387
imp 5388 89
imp 5389 89
imp 2468 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 2685 5395
imp 5396 2694
imp 5397 89
imp 4837 1899
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
* 324 1
= 5404 5
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 1864 5409
imp 4771 5410
imp 5411 89
imp 5403 5412
imp 5413 89
imp 5414 89
imp 1883 5415
imp 5416 89
imp 5417 89
imp 4823 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 2403 5423
imp 2403 89
imp 5425 206
imp 5426 89
imp 5424 5427
imp 5428 89
imp 5429 206
imp 378 2611
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 2405 396
imp 389 5436
imp 5437 89
imp 5435 5438
imp 5439 89
imp 5440 89
imp 4086 5441
imp 5442 89
imp 5443 89
imp 286 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 280 5449
imp 5450 414
imp 5451 89
imp 5452 206
all 5453
imp 265 5454
spec 420 17 5376
spec 5455 350 5456
mp 2687 5457 5376
spec 5430 5 5458
mp 5398 5459 5376
refl 5
law 5461
subst 274 5 0 5460 5462
spec 112 1 5376
subst 219 0 5 5463 5464
mp 123 5376 5465
intro 5466
= 143 350
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
= 502 142
imp 5473 89
all 5474
imp 5475 89
imp 429 1337
imp 2483 432
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 438 2493
imp 2392 5483
imp 5484 89
imp 5482 5485
imp 5486 89
imp 5487 89
imp 5477 5488
imp 5489 89
imp 5490 89
imp 2468 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 2685 5496
imp 5497 2694
imp 5498 89
imp 4837 432
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 438 5409
imp 4771 5505
imp 5506 89
imp 5504 5507
imp 5508 89
imp 5509 89
imp 430 5510
imp 5511 89
imp 5512 89
imp 4823 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 2403 5518
imp 5519 5427
imp 5520 89
imp 5521 206
spec 464 350 5376
spec 5522 5 5523
imp 4766 287
imp 1688 4787
all 5526
all 5527
imp 5528 1708
imp 5529 89
imp 5530 89
imp 303 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 3143
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 2586 5409
imp 4771 5545
imp 5546 89
imp 5544 5547
imp 5548 89
imp 5549 89
imp 3524 5550
imp 5551 89
imp 5552 89
imp 5525 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 2403 5558
imp 5425 1337
imp 5560 89
imp 5559 5561
imp 5562 89
imp 5476 1337
+ 304 127
= 5565 324
= 502 2973
imp 5567 89
all 5568
imp 5569 89
+ 2978 350
= 17 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 5578 89
imp 2970 5579
imp 5580 89
imp 5581 89
imp 303 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
= 541 5102
imp 5591 89
all 5592
imp 5593 89
+ 5107 142
= 17 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
imp 5602 89
imp 5100 5603
imp 5604 89
imp 5605 89
imp 303 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
* 59 476
= 5615 17
imp 5616 89
imp 604 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5622 89
imp 5590 5623
imp 5624 89
imp 5625 89
imp 5566 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5471 5640
imp 5641 89
imp 5564 5642
imp 5643 89
= 4937 350
imp 5645 89
all 5646
imp 5647 89
imp 5648 206
= 1740 476
imp 5650 89
all 5651
imp 5652 89
= 2925 503
= 502 2840
imp 5655 89
all 5656
imp 5657 89
+ 2845 350
= 17 5659
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5658 5664
imp 5665 89
imp 5666 89
imp 2837 5667
imp 5668 89
imp 5669 89
imp 303 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 2998 610
imp 5679 89
imp 5680 89
imp 5678 5681
imp 5682 89
imp 5683 89
imp 5654 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5653 5698
imp 5699 89
imp 5649 5700
imp 5701 89
imp 5702 206
= 4937 5
imp 5704 89
all 5705
imp 5706 89
= 2781 17
imp 5708 89
all 5709
imp 5710 89
imp 5711 206
= 25 304
imp 5713 89
all 5714
imp 5715 89
= 475 532
imp 2829 613
imp 5718 89
imp 5719 89
imp 5717 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5716 5734
imp 5735 89
imp 5712 5736
imp 5737 89
imp 5738 206
all 5739
imp 5707 5740
spec 642 142 5376
spec 5741 127 5742
mp 5476 5743 5376
spec 5703 17 5744
mp 5644 5745 5376
subst 5563 17 0 5746 5376
mp 5499 5524 5747
subst 274 5 0 5748 5462
subst 219 0 5 5749 5464
intro 5750
imp 4868 89
all 5752
imp 5753 89
imp 5754 89
imp 5755 2189
spec 427 127 5376
spec 5756 142 5757
mp 5472 5758 5376
mp 5476 5751 5759
mp 123 5376 5760
intro 5761
imp 5244 89
all 5763
spec 1218 350 5376
imp 604 89
all 5766
spec 1218 17 5376
= 1815 350
imp 5769 89
all 5770
imp 5771 89
= 247 478
imp 5773 89
all 5774
imp 5775 89
= 59 2413
imp 5777 89
all 5778
imp 5779 89
= 1 478
imp 257 5781
imp 5780 5782
all 5783
imp 5784 89
imp 5776 5785
imp 5786 89
+ 2413 1
= 5788 51
imp 5789 89
all 5790
imp 5791 89
imp 5792 285
v n17
* 5 5794
s 5795
+ 5796 1
= 5797 330
imp 5798 89
all 5799
imp 5800 89
+ 335 5795
= 142 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5801 5807
imp 5808 89
imp 323 5809
imp 308 5810
all 5811
all 5812
imp 5813 367
imp 5814 89
imp 5815 89
imp 303 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 1899
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
= 247 2413
imp 5830 89
all 5831
imp 5832 89
* 2413 1
= 5834 5
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 1864 5839
imp 5833 5840
imp 5841 89
imp 5829 5842
imp 5843 89
imp 5844 89
imp 1883 5845
imp 5846 89
imp 5847 89
imp 5793 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5787 5853
imp 5787 89
imp 5855 206
imp 5856 89
imp 5854 5857
imp 5858 89
imp 5859 89
all 5860
imp 5452 89
all 5862
imp 5863 89
spec 1409 17 5376
spec 5864 503 5865
= 2406 476
imp 5867 89
all 5868
imp 5869 89
= 59 2801
imp 5871 89
all 5872
imp 5873 89
= 1 2413
imp 257 5875
imp 5874 5876
all 5877
imp 5878 89
imp 5833 5879
imp 5880 89
+ 2801 1
= 5882 51
imp 5883 89
all 5884
imp 5885 89
imp 5886 285
v n18
* 5 5888
s 5889
+ 5890 1
= 5891 330
imp 5892 89
all 5893
imp 5894 89
+ 335 5889
= 142 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 323 5903
imp 308 5904
all 5905
all 5906
imp 5907 367
imp 5908 89
imp 5909 89
imp 303 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 1899
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
= 247 2801
imp 5924 89
all 5925
imp 5926 89
* 2801 1
= 5928 5
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 1864 5933
imp 5927 5934
imp 5935 89
imp 5923 5936
imp 5937 89
imp 5938 89
imp 1883 5939
imp 5940 89
imp 5941 89
imp 5887 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5881 5947
imp 5881 89
imp 5949 206
imp 5950 89
imp 5948 5951
imp 5952 89
imp 5953 89
all 5954
spec 5864 532 5865
= 4762 304
imp 5957 89
all 5958
imp 5959 89
= 59 2830
imp 5961 89
all 5962
imp 5963 89
= 1 2801
imp 257 5965
imp 5964 5966
all 5967
imp 5968 89
imp 5927 5969
imp 5970 89
+ 2830 1
= 5972 51
imp 5973 89
all 5974
imp 5975 89
imp 5976 285
v n19
* 5 5978
s 5979
+ 5980 1
= 5981 330
imp 5982 89
all 5983
imp 5984 89
+ 335 5979
= 142 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 323 5993
imp 308 5994
all 5995
all 5996
imp 5997 367
imp 5998 89
imp 5999 89
imp 303 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 1899
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
= 247 2830
imp 6014 89
all 6015
imp 6016 89
* 2830 1
= 6018 5
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 1864 6023
imp 6017 6024
imp 6025 89
imp 6013 6026
imp 6027 89
imp 6028 89
imp 1883 6029
imp 6030 89
imp 6031 89
imp 5977 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 5971 6037
imp 5971 89
imp 6039 206
imp 6040 89
imp 6038 6041
imp 6042 89
imp 6043 89
all 6044
spec 5864 478 5865
+ 503 1
= 6047 324
imp 6048 89
all 6049
imp 6050 89
= 59 2793
imp 6052 89
all 6053
imp 6054 89
= 1 2830
imp 257 6056
imp 6055 6057
all 6058
imp 6059 89
imp 6017 6060
imp 6061 89
+ 2793 1
= 6063 51
imp 6064 89
all 6065
imp 6066 89
imp 6067 285
* 478 350
= 6069 0
imp 6070 285
v n20
* 5 6072
s 6073
+ 6074 1
= 6075 330
imp 6076 89
all 6077
imp 6078 89
+ 335 6073
= 142 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 323 6087
imp 308 6088
all 6089
all 6090
imp 6091 367
imp 6092 89
imp 6093 89
imp 303 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
* 2413 476
= 64 6103
imp 6104 89
imp 6102 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
= 247 2793
imp 6111 89
all 6112
imp 6113 89
imp 6070 89
* 2793 1
= 6116 5
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6114 6122
imp 6123 89
imp 6110 6124
imp 6125 89
imp 6126 89
imp 6071 6127
imp 6128 89
imp 6129 89
imp 6068 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6062 6135
imp 6062 89
imp 6137 206
imp 6138 89
imp 6136 6139
imp 6140 89
imp 6141 89
all 6142
= 6103 0
imp 6144 285
* 2801 304
= 64 6146
imp 6147 89
imp 378 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6144 89
imp 6154 396
imp 389 6155
imp 6156 89
imp 6153 6157
imp 6158 89
imp 6159 89
imp 6145 6160
imp 6161 89
imp 6162 89
imp 286 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 280 6168
imp 6169 414
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
* 503 127
spec 1409 6175 5376
spec 6174 2413 6176
= 5143 503
imp 6178 89
all 6179
imp 6180 89
+ 532 2505
+ 6182 1
+ 503 2505
= 6183 6184
imp 6185 89
all 6186
imp 6187 89
+ 478 5
+ 6189 1
+ 532 5
= 6190 6191
imp 6192 89
all 6193
imp 6194 89
+ 478 1
= 6196 532
imp 6197 89
all 6198
imp 6199 89
imp 6195 6200
+ 2413 5
+ 6202 1
= 6203 18
imp 6204 89
all 6205
imp 6206 89
= 5788 17
imp 6208 89
all 6209
imp 6210 89
imp 6207 6211
all 6212
spec 181 503 5376
spec 6213 324 6214
spec 6201 18 6215
= 143 6184
imp 6217 89
all 6218
imp 6219 89
= 6183 142
imp 6221 89
all 6222
imp 6223 89
+ 142 127
+ 478 6225
+ 6226 1
= 6227 350
imp 6228 89
all 6229
imp 6230 89
= 6227 5
imp 6232 89
all 6233
imp 6234 89
imp 5754 6235
imp 6231 6236
+ 324 18
+ 2413 4480
+ 6239 1
= 6240 17
imp 6241 89
all 6242
imp 6243 89
= 6240 5
imp 6245 89
all 6246
imp 6247 89
imp 123 6248
imp 6244 6249
all 6250
+ 503 18
spec 140 6252 5376
spec 6251 127 6253
spec 6237 6238 6254
= 6252 127
= 6182 1
imp 6257 6235
spec 125 6252 5376
spec 6258 127 6259
= 142 1
+ 5 127
= 6262 1
+ 503 5
+ 6264 17
+ 532 17
+ 6266 127
= 6267 1
+ 17 503
+ 5 6269
= 1 6182
+ 5 17
+ 503 6272
+ 17 127
+ 532 6274
= 6275 1
+ 503 17
+ 5 6277
+ 532 127
+ 17 6279
= 6280 25
+ 1 532
= 5143 6282
spec 15 503 5376
spec 6283 17 6284
refl 6278
law 6286
subst 6281 6277 6269 6285 6287
+ 532 25
+ 17 5143
= 6289 6290
+ 478 8
+ 5 6196
= 6292 6293
all 6294
spec 34 503 5376
spec 6295 5 6296
spec 6291 17 6297
subst 6276 6278 6270 6288 6298
= 6182 5143
= 128 4103
spec 15 17 5376
spec 6301 5 6302
refl 6252
law 6304
subst 6300 18 6272 6303 6305
subst 6257 6273 6270 6299 6306
subst 6271 6252 6270 6307 6305
+ 5 503
+ 6309 17
+ 17 532
+ 6311 127
= 6312 1
+ 6311 1
= 6314 6290
+ 127 8
= 174 6316
all 6317
spec 23 5 5376
spec 6318 503 6319
spec 6315 17 6320
subst 6313 6278 6270 6288 6321
= 6267 4103
spec 6283 5 6284
refl 6265
law 6325
subst 6323 6264 6309 6324 6326
subst 6268 6310 6270 6322 6327
subst 6268 6270 6252 6308 6328
= 6262 4103
imp 6067 1337
imp 573 6088
all 6332
all 6333
imp 6334 593
imp 6335 89
imp 6336 89
imp 303 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 2611
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 2405 6121
imp 6114 6351
imp 6352 89
imp 6350 6353
imp 6354 89
imp 6355 89
imp 2609 6356
imp 6357 89
imp 6358 89
imp 6331 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6062 6364
imp 6137 285
imp 6366 89
imp 6365 6367
imp 6368 89
= 532 0
imp 6067 6370
= 478 0
imp 6372 6370
v n16
= 184 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 6088
all 6379
all 6380
s 2830
* 6382 5
s 6383
= 349 6384
imp 6385 89
all 6386
imp 6387 89
* 1 6384
+ 6389 127
= 17 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6388 6395
imp 6396 89
imp 6397 89
imp 6381 6398
imp 6399 89
imp 6400 89
imp 303 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
= 64 2413
imp 6410 89
imp 6409 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6372 89
imp 6417 6121
imp 6114 6418
imp 6419 89
imp 6416 6420
imp 6421 89
imp 6422 89
imp 6373 6423
imp 6424 89
imp 6425 89
imp 6371 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6062 6431
= 503 0
imp 6137 6433
imp 6434 89
imp 6432 6435
imp 6436 89
= 59 6374
imp 6438 89
all 6439
imp 6440 89
= 1 2793
imp 257 6442
imp 6441 6443
all 6444
imp 6445 89
imp 6114 6446
imp 6447 89
+ 6374 1
= 6449 51
imp 6450 89
all 6451
imp 6452 89
imp 6453 1337
imp 6144 1337
v n21
* 5 6456
s 6457
+ 6458 1
= 6459 330
imp 6460 89
all 6461
imp 6462 89
+ 335 6457
= 142 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
imp 323 6471
imp 573 6472
all 6473
all 6474
imp 6475 593
imp 6476 89
imp 6477 89
imp 303 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 6148
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
= 247 6374
imp 6492 89
all 6493
imp 6494 89
* 6374 1
= 6496 5
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6154 6501
imp 6495 6502
imp 6503 89
imp 6491 6504
imp 6505 89
imp 6506 89
imp 6455 6507
imp 6508 89
imp 6509 89
imp 6454 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6448 6515
imp 6448 89
imp 6517 285
imp 6518 89
imp 6516 6519
imp 6520 89
imp 6453 6372
= 2413 0
imp 6523 6372
= 184 5794
imp 6525 89
all 6526
imp 6527 89
imp 6528 6472
all 6529
all 6530
s 2793
* 6532 5
s 6533
= 349 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 127
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
imp 6547 89
imp 6531 6548
imp 6549 89
imp 6550 89
imp 303 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
= 64 2801
imp 6560 89
imp 6559 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6523 89
imp 6567 6501
imp 6495 6568
imp 6569 89
imp 6566 6570
imp 6571 89
imp 6572 89
imp 6524 6573
imp 6574 89
imp 6575 89
imp 6522 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6448 6581
imp 6517 6370
imp 6583 89
imp 6582 6584
imp 6585 89
imp 6453 285
imp 308 6472
all 6588
all 6589
imp 6590 367
imp 6591 89
imp 6592 89
imp 303 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
= 64 304
imp 6602 89
imp 6601 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 4486 89
imp 6609 6501
imp 6495 6610
imp 6611 89
imp 6608 6612
imp 6613 89
imp 6614 89
imp 4505 6615
imp 6616 89
imp 6617 89
imp 6587 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6448 6623
imp 6517 206
imp 6625 89
imp 6624 6626
imp 6627 89
= 5 5143
imp 6628 6629
imp 6586 6630
imp 6521 6631
= 59 5794
imp 6633 89
all 6634
imp 6635 89
= 1 6374
imp 257 6637
imp 6636 6638
all 6639
imp 6640 89
imp 6495 6641
imp 6642 89
+ 5794 1
= 6644 51
imp 6645 89
all 6646
imp 6647 89
imp 6648 287
= 6146 0
imp 6650 287
v n22
* 5 6652
s 6653
+ 6654 1
= 6655 330
imp 6656 89
all 6657
imp 6658 89
+ 335 6653
= 142 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6659 6665
imp 6666 89
imp 323 6667
imp 1688 6668
all 6669
all 6670
imp 6671 1708
imp 6672 89
imp 6673 89
imp 303 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
* 2830 324
= 64 6683
imp 6684 89
imp 6682 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
= 247 5794
imp 6691 89
all 6692
imp 6693 89
imp 6650 89
* 5794 1
= 6696 5
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6695 6701
imp 6694 6702
imp 6703 89
imp 6690 6704
imp 6705 89
imp 6706 89
imp 6651 6707
imp 6708 89
imp 6709 89
imp 6649 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6643 6715
imp 6643 89
imp 6717 1337
imp 6718 89
imp 6716 6719
imp 6720 89
imp 6648 1337
= 2801 0
imp 6723 1337
imp 573 6668
all 6725
all 6726
imp 6727 593
imp 6728 89
imp 6729 89
imp 303 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
= 64 2830
imp 6739 89
imp 6738 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6723 89
imp 6746 6701
imp 6694 6747
imp 6748 89
imp 6745 6749
imp 6750 89
imp 6751 89
imp 6724 6752
imp 6753 89
imp 6754 89
imp 6722 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6643 6760
imp 6717 285
imp 6762 89
imp 6761 6763
imp 6764 89
imp 6648 285
= 304 0
imp 6767 285
imp 308 6668
all 6769
all 6770
imp 6771 367
imp 6772 89
imp 6773 89
imp 303 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
= 64 324
imp 6783 89
imp 6782 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6767 89
imp 6790 6701
imp 6694 6791
imp 6792 89
imp 6789 6793
imp 6794 89
imp 6795 89
imp 6768 6796
imp 6797 89
imp 6798 89
imp 6766 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6643 6804
imp 6717 206
imp 6806 89
imp 6805 6807
imp 6808 89
imp 6809 2662
imp 6765 6810
imp 6721 6811
all 6812
= 59 5888
imp 6814 89
all 6815
imp 6816 89
= 1 5794
imp 257 6818
imp 6817 6819
all 6820
imp 6821 89
imp 6694 6822
imp 6823 89
+ 5888 1
= 6825 51
imp 6826 89
all 6827
imp 6828 89
imp 6829 287
= 6683 0
imp 6831 287
v n23
* 5 6833
s 6834
+ 6835 1
= 6836 330
imp 6837 89
all 6838
imp 6839 89
+ 335 6834
= 142 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6840 6846
imp 6847 89
imp 323 6848
imp 1688 6849
all 6850
all 6851
imp 6852 1708
imp 6853 89
imp 6854 89
imp 303 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
* 2793 503
= 64 6864
imp 6865 89
imp 6863 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
= 247 5888
imp 6872 89
all 6873
imp 6874 89
imp 6831 89
* 5888 1
= 6877 5
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6876 6882
imp 6875 6883
imp 6884 89
imp 6871 6885
imp 6886 89
imp 6887 89
imp 6832 6888
imp 6889 89
imp 6890 89
imp 6830 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6824 6896
imp 6824 89
imp 6898 1337
imp 6899 89
imp 6897 6900
imp 6901 89
imp 6829 1337
= 2830 0
imp 6904 1337
imp 573 6849
all 6906
all 6907
imp 6908 593
imp 6909 89
imp 6910 89
imp 303 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
= 64 2793
imp 6920 89
imp 6919 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6904 89
imp 6927 6882
imp 6875 6928
imp 6929 89
imp 6926 6930
imp 6931 89
imp 6932 89
imp 6905 6933
imp 6934 89
imp 6935 89
imp 6903 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6824 6941
imp 6898 285
imp 6943 89
imp 6942 6944
imp 6945 89
imp 6829 285
= 324 0
imp 6948 285
imp 308 6849
all 6950
all 6951
imp 6952 367
imp 6953 89
imp 6954 89
imp 303 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
= 64 503
imp 6964 89
imp 6963 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6948 89
imp 6971 6882
imp 6875 6972
imp 6973 89
imp 6970 6974
imp 6975 89
imp 6976 89
imp 6949 6977
imp 6978 89
imp 6979 89
imp 6947 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6824 6985
imp 6898 206
imp 6987 89
imp 6986 6988
imp 6989 89
imp 6990 2662
imp 6946 6991
imp 6902 6992
all 6993
all 6994
imp 6370 89
= 59 5978
imp 6997 89
all 6998
imp 6999 89
= 1 5888
imp 257 7001
imp 7000 7002
all 7003
imp 7004 89
imp 6875 7005
imp 7006 89
+ 5978 1
= 7008 51
imp 7009 89
all 7010
imp 7011 89
imp 7012 287
* 2793 142
= 7014 0
imp 7015 287
v n24
* 5 7017
s 7018
+ 7019 1
= 7020 330
imp 7021 89
all 7022
imp 7023 89
+ 335 7018
= 142 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 323 7032
imp 1688 7033
all 7034
all 7035
imp 7036 1708
imp 7037 89
imp 7038 89
imp 303 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
* 6374 350
= 64 7048
imp 7049 89
imp 7047 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
= 247 5978
imp 7056 89
all 7057
imp 7058 89
imp 7015 89
* 5978 1
= 7061 5
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7059 7067
imp 7068 89
imp 7055 7069
imp 7070 89
imp 7071 89
imp 7016 7072
imp 7073 89
imp 7074 89
imp 7013 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7007 7080
imp 7007 89
imp 7082 1337
imp 7083 89
imp 7081 7084
imp 7085 89
imp 7012 1337
= 2793 0
imp 7088 1337
imp 573 7033
all 7090
all 7091
imp 7092 593
imp 7093 89
imp 7094 89
imp 303 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
= 64 6374
imp 7104 89
imp 7103 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7088 89
imp 7111 7066
imp 7059 7112
imp 7113 89
imp 7110 7114
imp 7115 89
imp 7116 89
imp 7089 7117
imp 7118 89
imp 7119 89
imp 7087 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7007 7125
imp 7082 285
imp 7127 89
imp 7126 7128
imp 7129 89
imp 7012 285
imp 308 7033
all 7132
all 7133
imp 7134 367
imp 7135 89
imp 7136 89
imp 303 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 1899
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 1864 7066
imp 7059 7151
imp 7152 89
imp 7150 7153
imp 7154 89
imp 7155 89
imp 1883 7156
imp 7157 89
imp 7158 89
imp 7131 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7007 7164
imp 7082 206
imp 7166 89
imp 7165 7167
imp 7168 89
imp 7169 2662
imp 7130 7170
imp 7086 7171
all 7172
all 7173
all 7174
imp 207 7175
imp 6417 7176
= 59 6072
imp 7178 89
all 7179
imp 7180 89
= 1 5978
imp 257 7182
imp 7181 7183
all 7184
imp 7185 89
imp 7059 7186
imp 7187 89
+ 6072 1
= 7189 51
imp 7190 89
all 7191
imp 7192 89
imp 7193 287
v n25
* 5 7195
s 7196
+ 7197 1
= 7198 330
imp 7199 89
all 7200
imp 7201 89
+ 335 7196
= 142 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
imp 323 7210
imp 1688 7211
all 7212
all 7213
imp 7214 1708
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
imp 7225 2589
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
= 247 6072
imp 7231 89
all 7232
imp 7233 89
* 6072 1
= 7235 5
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 2557 7240
imp 7234 7241
imp 7242 89
imp 7230 7243
imp 7244 89
imp 7245 89
imp 2587 7246
imp 7247 89
imp 7248 89
imp 7194 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7188 7254
imp 7188 89
imp 7256 1337
imp 7257 89
imp 7255 7258
imp 7259 89
imp 7193 1337
imp 573 7211
all 7262
all 7263
imp 7264 593
imp 7265 89
imp 7266 89
imp 303 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 2611
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 2405 7240
imp 7234 7281
imp 7282 89
imp 7280 7283
imp 7284 89
imp 7285 89
imp 2609 7286
imp 7287 89
imp 7288 89
imp 7261 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7188 7294
imp 7256 285
imp 7296 89
imp 7295 7297
imp 7298 89
imp 7193 285
imp 308 7211
all 7301
all 7302
imp 7303 367
imp 7304 89
imp 7305 89
imp 303 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 1899
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 1864 7240
imp 7234 7320
imp 7321 89
imp 7319 7322
imp 7323 89
imp 7324 89
imp 1883 7325
imp 7326 89
imp 7327 89
imp 7300 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7188 7333
imp 7256 206
imp 7335 89
imp 7334 7336
imp 7337 89
imp 7338 2662
imp 7299 7339
imp 7260 7340
all 7341
all 7342
all 7343
imp 207 7344
imp 2586 7345
all 7346
spec 2711 2801 5376
spec 7347 532 7348
spec 7177 142 7349
= 0 532
= 663 478
imp 7352 89
all 7353
imp 7354 89
= 0 1
imp 7356 89
imp 676 7357
spec 204 0 5376
spec 7358 532 7359
+ 2802 1
= 7361 2413
imp 7362 89
all 7363
imp 7364 89
imp 7365 6370
= 5788 2801
imp 7367 89
all 7368
imp 7369 89
+ 2793 127
= 7371 6374
= 184 6456
imp 7373 89
all 7374
imp 7375 89
imp 7376 498
all 7377
all 7378
s 5978
* 7380 5
s 7381
= 502 7382
imp 7383 89
all 7384
imp 7385 89
* 1 7382
+ 7387 350
= 17 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7386 7393
imp 7394 89
imp 7395 89
imp 7379 7396
imp 7397 89
imp 7398 89
imp 303 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
= 184 6072
imp 7408 89
all 7409
imp 7410 89
imp 7411 498
all 7412
all 7413
s 5888
* 7415 5
s 7416
= 541 7417
imp 7418 89
all 7419
imp 7420 89
* 1 7417
+ 7422 142
= 17 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7421 7428
imp 7429 89
imp 7430 89
imp 7414 7431
imp 7432 89
imp 7433 89
imp 303 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
* 59 2830
= 7443 17
imp 7444 89
imp 604 7445
imp 7446 89
imp 7447 89
imp 7442 7448
imp 7449 89
imp 7450 89
imp 7407 7451
imp 7452 89
imp 7453 89
imp 7372 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7370 7468
imp 7469 89
imp 7366 7470
imp 7471 89
= 5882 2830
imp 7473 89
all 7474
imp 7475 89
+ 6382 1
= 7477 2801
imp 7478 89
all 7479
imp 7480 89
imp 7481 206
+ 6374 127
= 7483 5794
= 184 6652
imp 7485 89
all 7486
imp 7487 89
imp 7488 498
all 7489
all 7490
s 6072
* 7492 5
s 7493
= 502 7494
imp 7495 89
all 7496
imp 7497 89
* 1 7494
+ 7499 350
= 17 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
imp 7507 89
imp 7491 7508
imp 7509 89
imp 7510 89
imp 303 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
= 541 7382
imp 7520 89
all 7521
imp 7522 89
+ 7387 142
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 89
imp 7379 7532
imp 7533 89
imp 7534 89
imp 303 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 610
imp 7544 89
imp 7545 89
imp 7519 7546
imp 7547 89
imp 7548 89
imp 7484 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7476 7563
imp 7564 89
imp 7482 7565
imp 7566 89
imp 7567 676
imp 7476 7568
= 25 2793
imp 7570 89
all 7571
imp 7572 89
+ 6532 1
= 7574 17
imp 7575 89
all 7576
imp 7577 89
imp 7578 206
= 475 5888
= 184 6833
imp 7581 89
all 7582
imp 7583 89
imp 7584 498
all 7585
all 7586
s 6456
* 7588 5
s 7589
= 502 7590
imp 7591 89
all 7592
imp 7593 89
* 1 7590
+ 7595 350
= 17 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7594 7601
imp 7602 89
imp 7603 89
imp 7587 7604
imp 7605 89
imp 7606 89
imp 303 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 613
imp 7616 89
imp 7617 89
imp 7580 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7573 7632
imp 7633 89
imp 7579 7634
imp 7635 89
imp 7636 676
imp 7573 7637
all 7638
spec 2911 2413 5376
spec 7639 478 7640
spec 7569 532 7641
mp 7370 7642 5376
mp 7472 7643 5376
mp 7355 7360 7644
refl 532
law 7646
subst 5781 532 0 5376 7647
mp 7351 7645 7648
intro 7649
mp 6996 7350 7650
= 0 142
spec 7358 142 7359
= 2781 5102
imp 7654 89
all 7655
imp 7656 89
+ 5107 304
= 17 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7657 7663
imp 7664 89
imp 7665 89
imp 5100 7666
imp 7667 89
imp 7668 89
imp 303 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
= 349 2973
imp 7678 89
all 7679
imp 7680 89
+ 2978 127
= 17 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
imp 7689 89
imp 2970 7690
imp 7691 89
imp 7692 89
imp 303 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 676
spec 2763 304 5376
spec 7702 142 7703
mp 7677 7704 5376
mp 4563 7653 7705
refl 142
law 7707
subst 3613 142 0 5376 7708
mp 7652 7706 7709
intro 7710
mp 1864 7651 7711
spec 6995 1 7712
spec 6813 503 7713
spec 6632 5 7714
mp 6141 7715 5376
mp 6437 7716 5376
mp 6369 7717 5376
refl 42
law 7719
subst 6330 1 6264 7718 7720
subst 6263 6265 6252 6329 7721
imp 6067 287
imp 4486 287
imp 1688 6088
all 7725
all 7726
imp 7727 1708
imp 7728 89
imp 7729 89
imp 303 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 6603
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 6609 6121
imp 6114 7744
imp 7745 89
imp 7743 7746
imp 7747 89
imp 7748 89
imp 7724 7749
imp 7750 89
imp 7751 89
imp 7723 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 6062 7757
imp 6137 1337
imp 7759 89
imp 7758 7760
imp 7761 89
imp 6067 1821
* 6069 476
= 7764 0
imp 7765 1821
imp 536 6088
all 7767
all 7768
imp 7769 3601
imp 7770 89
imp 7771 89
imp 303 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
* 6103 304
= 64 7781
imp 7782 89
imp 7780 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7765 89
imp 7789 6121
imp 6114 7790
imp 7791 89
imp 7788 7792
imp 7793 89
imp 7794 89
imp 7766 7795
imp 7796 89
imp 7797 89
imp 7763 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 6062 7803
imp 6137 287
imp 7805 89
imp 7804 7806
imp 7807 89
imp 6453 2404
= 7781 0
imp 7810 2404
imp 482 6472
all 7812
all 7813
imp 7814 5181
imp 7815 89
imp 7816 89
imp 303 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
* 6146 324
= 64 7826
imp 7827 89
imp 7825 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7810 89
imp 7834 6501
imp 6495 7835
imp 7836 89
imp 7833 7837
imp 7838 89
imp 7839 89
imp 7811 7840
imp 7841 89
imp 7842 89
imp 7809 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 6448 7848
imp 6517 1821
imp 7850 89
imp 7849 7851
imp 7852 89
imp 6601 6784
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 6790 6501
imp 6495 7859
imp 7860 89
imp 7858 7861
imp 7862 89
imp 7863 89
imp 6768 7864
imp 7865 89
imp 7866 89
imp 6587 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 6448 7872
imp 7873 6626
imp 7874 89
= 142 8
imp 7875 7876
imp 6521 7877
imp 7853 7878
imp 6648 4486
= 7826 0
imp 7881 4486
imp 5097 6668
all 7883
all 7884
imp 7885 5116
imp 7886 89
imp 7887 89
imp 303 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
* 6683 503
= 64 7897
imp 7898 89
imp 7896 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7881 89
imp 7905 6701
imp 6694 7906
imp 7907 89
imp 7904 7908
imp 7909 89
imp 7910 89
imp 7882 7911
imp 7912 89
imp 7913 89
imp 7880 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 6643 7919
imp 6717 2404
imp 7921 89
imp 7920 7922
imp 7923 89
imp 6650 1337
imp 6738 6685
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 6704
imp 7931 89
imp 7932 89
imp 7925 7933
imp 7934 89
imp 7935 89
imp 6722 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 6643 7941
imp 7942 6763
imp 7943 89
imp 6782 6965
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 6971 6701
imp 6694 7950
imp 7951 89
imp 7949 7952
imp 7953 89
imp 7954 89
imp 6949 7955
imp 7956 89
imp 7957 89
imp 6766 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 6643 7963
imp 7964 6807
imp 7965 89
= 350 8
imp 7966 7967
imp 7944 7968
imp 7924 7969
all 7970
= 7897 0
imp 7972 287
* 6864 532
= 64 7974
imp 7975 89
imp 6863 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7972 89
imp 7982 6882
imp 6875 7983
imp 7984 89
imp 7981 7985
imp 7986 89
imp 7987 89
imp 7973 7988
imp 7989 89
imp 7990 89
imp 6830 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 6824 7996
imp 7997 6900
imp 7998 89
imp 6831 1337
imp 6919 6866
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 6885
imp 8006 89
imp 8007 89
imp 8000 8008
imp 8009 89
imp 8010 89
imp 6903 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 6824 8016
imp 8017 6944
imp 8018 89
imp 6433 285
= 64 532
imp 8021 89
imp 6963 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 6433 89
imp 8028 6882
imp 6875 8029
imp 8030 89
imp 8027 8031
imp 8032 89
imp 8033 89
imp 8020 8034
imp 8035 89
imp 8036 89
imp 6947 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 6824 8042
imp 8043 6988
imp 8044 89
imp 8045 2662
imp 8019 8046
imp 7999 8047
all 8048
all 8049
* 532 142
= 8051 0
imp 8052 89
* 6864 142
= 8054 0
imp 8055 287
* 6374 532
* 8057 350
= 64 8058
imp 8059 89
imp 7047 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8055 89
imp 8066 7066
imp 7059 8067
imp 8068 89
imp 8065 8069
imp 8070 89
imp 8071 89
imp 8056 8072
imp 8073 89
imp 8074 89
imp 7013 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 7007 8080
imp 8081 7084
imp 8082 89
= 6864 0
imp 8084 1337
= 64 8057
imp 8086 89
imp 7103 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8084 89
imp 8093 7066
imp 7059 8094
imp 8095 89
imp 8092 8096
imp 8097 89
imp 8098 89
imp 8085 8099
imp 8100 89
imp 8101 89
imp 7087 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 7007 8107
imp 8108 7128
imp 8109 89
imp 8110 7170
imp 8083 8111
all 8112
all 8113
all 8114
imp 207 8115
imp 6115 8116
spec 7347 8051 7348
spec 8117 350 8118
= 0 8051
= 663 6069
imp 8121 89
all 8122
imp 8123 89
spec 7358 8051 7359
= 663 2413
imp 8126 89
all 8127
imp 8128 89
* 2413 5
= 663 8130
imp 8131 89
all 8132
imp 8133 89
imp 676 8134
imp 8129 8135
spec 683 532 5376
spec 8136 142 8137
mp 7355 8138 7644
mp 4563 8139 7705
mp 8124 8125 8140
= 1 6069
refl 8051
law 8143
subst 8142 8051 0 5376 8144
mp 8120 8141 8145
intro 8146
mp 8053 8119 8147
= 0 350
spec 7358 350 7359
imp 6378 498
all 8151
all 8152
= 4842 6384
imp 8154 89
all 8155
imp 8156 89
+ 6389 324
= 17 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8157 8163
imp 8164 89
imp 8165 89
imp 8153 8166
imp 8167 89
imp 8168 89
imp 303 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 6528 498
all 8178
all 8179
imp 8180 6548
imp 8181 89
imp 8182 89
imp 303 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 676
spec 2763 478 5376
spec 8192 350 8193
mp 8177 8194 5376
mp 4894 8150 8195
refl 350
law 8197
subst 2679 350 0 5376 8198
mp 8149 8196 8199
intro 8200
mp 2405 8148 8201
spec 8050 127 8202
spec 7971 1 8203
spec 7879 17 8204
imp 7825 3143
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 2586 6501
imp 6495 8211
imp 8212 89
imp 8210 8213
imp 8214 89
imp 8215 89
imp 5149 8216
imp 8217 89
imp 8218 89
imp 7809 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 6448 8224
imp 8225 7851
imp 8226 89
* 8051 350
= 1 7764
+ 2413 6374
= 184 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 498
all 8235
all 8236
+ 504 1
+ 532 2830
s 8239
* 8240 5
s 8241
= 8238 8242
imp 8243 89
all 8244
imp 8245 89
* 1 8242
+ 8247 503
= 17 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8246 8253
imp 8254 89
imp 8255 89
imp 8237 8256
imp 8257 89
imp 8258 89
imp 303 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
+ 324 2413
s 8268
+ 8269 1
= 8270 2413
imp 8271 89
all 8272
imp 8273 89
imp 8274 6370
= 5788 8268
imp 8276 89
all 8277
imp 8278 89
+ 478 2793
= 7371 8280
+ 6374 6072
= 184 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 498
all 8287
all 8288
+ 2830 5888
s 8290
* 8291 5
s 8292
= 502 8293
imp 8294 89
all 8295
imp 8296 89
* 1 8293
+ 8298 350
= 17 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8297 8304
imp 8305 89
imp 8306 89
imp 8289 8307
imp 8308 89
imp 8309 89
imp 303 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 7451
imp 8319 89
imp 8320 89
imp 8281 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8279 8335
imp 8336 89
imp 8275 8337
imp 8338 89
+ 503 2801
s 8340
+ 8341 1
= 8342 2801
imp 8343 89
all 8344
imp 8345 89
imp 8346 6372
= 5882 8340
imp 8348 89
all 8349
imp 8350 89
= 7483 8230
+ 5794 6456
= 184 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 498
all 8358
all 8359
+ 2793 5978
s 8361
* 8362 5
s 8363
= 502 8364
imp 8365 89
all 8366
imp 8367 89
* 1 8364
+ 8369 350
= 17 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
imp 8377 89
imp 8360 8378
imp 8379 89
imp 8380 89
imp 303 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
* 59 2793
= 8390 17
imp 8391 89
imp 604 8392
imp 8393 89
imp 8394 89
imp 7543 8395
imp 8396 89
imp 8397 89
imp 8389 8398
imp 8399 89
imp 8400 89
imp 8352 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8351 8415
imp 8416 89
imp 8347 8417
imp 8418 89
= 4842 2973
imp 8420 89
all 8421
imp 8422 89
+ 2978 324
= 17 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8423 8429
imp 8430 89
imp 8431 89
imp 2970 8432
imp 8433 89
imp 8434 89
imp 303 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
= 8238 6534
imp 8444 89
all 8445
imp 8446 89
+ 6539 503
= 17 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
imp 8455 89
imp 8180 8456
imp 8457 89
imp 8458 89
imp 303 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
+ 2801 5794
= 184 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 498
all 8473
all 8474
s 8280
* 8476 5
s 8477
= 349 8478
imp 8479 89
all 8480
imp 8481 89
* 1 8478
+ 8483 127
= 17 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8482 8489
imp 8490 89
imp 8491 89
imp 8475 8492
imp 8493 89
imp 8494 89
imp 303 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
= 7764 1
imp 8503 8504
imp 8467 8505
imp 8443 8506
imp 8419 8507
+ 8240 1
= 8509 2830
imp 8510 89
all 8511
imp 8512 89
imp 8513 6523
= 5972 8239
imp 8515 89
all 8516
imp 8517 89
+ 5794 127
= 8519 8468
+ 5888 6652
= 184 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 498
all 8526
all 8527
s 8282
* 8529 5
s 8530
= 502 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 350
= 17 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
imp 8544 89
imp 8528 8545
imp 8546 89
imp 8547 89
imp 303 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
= 541 7494
imp 8557 89
all 8558
imp 8559 89
+ 7499 142
= 17 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
imp 8568 89
imp 7491 8569
imp 8570 89
imp 8571 89
imp 303 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
* 59 6374
= 8581 17
imp 8582 89
imp 604 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 89
imp 8556 8589
imp 8590 89
imp 8591 89
imp 8520 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8518 8606
imp 8607 89
imp 8514 8608
imp 8609 89
= 8238 2840
imp 8611 89
all 8612
imp 8613 89
+ 2845 503
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8614 8620
imp 8621 89
imp 8622 89
imp 2837 8623
imp 8624 89
imp 8625 89
imp 303 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
= 184 5888
imp 8635 89
all 8636
imp 8637 89
imp 8638 498
all 8639
all 8640
s 6374
* 8642 5
s 8643
= 541 8644
imp 8645 89
all 8646
imp 8647 89
* 1 8644
+ 8649 142
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
imp 8657 89
imp 8641 8658
imp 8659 89
imp 8660 89
imp 303 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
= 184 8290
imp 8670 89
all 8671
imp 8672 89
imp 8673 498
all 8674
all 8675
s 8230
* 8677 5
s 8678
= 349 8679
imp 8680 89
all 8681
imp 8682 89
* 1 8679
+ 8684 127
= 17 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8683 8690
imp 8691 89
imp 8692 89
imp 8676 8693
imp 8694 89
imp 8695 89
imp 303 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
* 6103 5
= 8705 1
imp 8704 8706
imp 8669 8707
imp 8634 8708
imp 8610 8709
all 8710
+ 8476 1
= 8712 2793
imp 8713 89
all 8714
imp 8715 89
imp 8716 6723
= 6063 8280
imp 8718 89
all 8719
imp 8720 89
+ 5888 127
= 8722 8290
+ 5978 6833
= 184 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 498
all 8729
all 8730
s 8353
* 8732 5
s 8733
= 502 8734
imp 8735 89
all 8736
imp 8737 89
* 1 8734
+ 8739 350
= 17 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8738 8745
imp 8746 89
imp 8747 89
imp 8731 8748
imp 8749 89
imp 8750 89
imp 303 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
= 541 7590
imp 8760 89
all 8761
imp 8762 89
+ 7595 142
= 17 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8763 8769
imp 8770 89
imp 8771 89
imp 7587 8772
imp 8773 89
imp 8774 89
imp 303 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
* 59 5794
= 8784 17
imp 8785 89
imp 604 8786
imp 8787 89
imp 8788 89
imp 8783 8789
imp 8790 89
imp 8791 89
imp 8759 8792
imp 8793 89
imp 8794 89
imp 8723 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8721 8809
imp 8810 89
imp 8717 8811
imp 8812 89
= 184 5978
imp 8814 89
all 8815
imp 8816 89
imp 8817 498
all 8818
all 8819
s 5794
* 8821 5
s 8822
= 541 8823
imp 8824 89
all 8825
imp 8826 89
* 1 8823
+ 8828 142
= 17 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8827 8834
imp 8835 89
imp 8836 89
imp 8820 8837
imp 8838 89
imp 8839 89
imp 303 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
= 184 8361
imp 8849 89
all 8850
imp 8851 89
imp 8852 498
all 8853
all 8854
s 8468
* 8856 5
s 8857
= 349 8858
imp 8859 89
all 8860
imp 8861 89
* 1 8858
+ 8863 127
= 17 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8862 8869
imp 8870 89
imp 8871 89
imp 8855 8872
imp 8873 89
imp 8874 89
imp 303 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
* 2801 17
* 8884 5
= 8885 1
imp 8883 8886
imp 8848 8887
imp 2829 8888
imp 8813 8889
all 8890
all 8891
+ 8677 1
= 8893 6374
imp 8894 89
all 8895
imp 8896 89
imp 8897 287
= 6449 8230
imp 8899 89
all 8900
imp 8901 89
+ 5978 127
= 8903 8361
+ 6072 7017
= 184 8905
imp 8906 89
all 8907
imp 8908 89
imp 8909 498
all 8910
all 8911
s 8521
* 8913 5
s 8914
= 502 8915
imp 8916 89
all 8917
imp 8918 89
* 1 8915
+ 8920 350
= 17 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8919 8926
imp 8927 89
imp 8928 89
imp 8912 8929
imp 8930 89
imp 8931 89
imp 303 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
= 184 7017
imp 8941 89
all 8942
imp 8943 89
imp 8944 498
all 8945
all 8946
s 6652
* 8948 5
s 8949
= 541 8950
imp 8951 89
all 8952
imp 8953 89
* 1 8950
+ 8955 142
= 17 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8954 8961
imp 8962 89
imp 8963 89
imp 8947 8964
imp 8965 89
imp 8966 89
imp 303 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 3004
imp 8976 89
imp 8977 89
imp 8940 8978
imp 8979 89
imp 8980 89
imp 8904 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8902 8995
imp 8996 89
imp 8898 8997
imp 8998 89
= 502 6384
imp 9000 89
all 9001
imp 9002 89
+ 6389 350
= 17 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 9011 89
imp 8153 9012
imp 9013 89
imp 9014 89
imp 303 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
= 349 8293
imp 9024 89
all 9025
imp 9026 89
+ 8298 127
= 17 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9027 9033
imp 9034 89
imp 9035 89
imp 8289 9036
imp 9037 89
imp 9038 89
imp 303 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 3118
imp 7442 9048
imp 9023 9049
imp 8999 9050
all 9051
all 9052
all 9053
+ 2801 350
s 9055
+ 9056 1
= 9057 350
imp 9058 89
all 9059
imp 9060 89
imp 9061 287
= 1740 9055
imp 9063 89
all 9064
imp 9065 89
+ 6374 324
= 2925 9067
+ 6456 2801
= 184 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 498
all 9074
all 9075
+ 5978 478
s 9077
* 9078 5
s 9079
= 502 9080
imp 9081 89
all 9082
imp 9083 89
* 1 9080
+ 9085 350
= 17 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9084 9091
imp 9092 89
imp 9093 89
imp 9076 9094
imp 9095 89
imp 9096 89
imp 303 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 3007
imp 9106 89
imp 9107 89
imp 9068 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9066 9122
imp 9123 89
imp 9062 9124
imp 9125 89
= 502 6534
imp 9127 89
all 9128
imp 9129 89
+ 6539 350
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
imp 8180 9139
imp 9140 89
imp 9141 89
imp 303 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
+ 5794 503
= 184 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 498
all 9156
all 9157
+ 2793 304
s 9159
* 9160 5
s 9161
= 349 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 127
= 17 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
imp 9175 89
imp 9158 9176
imp 9177 89
imp 9178 89
imp 303 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 3118
imp 3079 9188
imp 9150 9189
imp 9126 9190
all 9191
all 9192
all 9193
all 9194
spec 3127 304 5376
spec 9195 478 9196
spec 9054 532 9197
spec 8892 142 9198
spec 8711 350 9199
spec 8508 476 9200
= 7 2801
imp 9202 89
all 9203
imp 9204 89
imp 9205 6372
= 5882 5
imp 9207 89
all 9208
imp 9209 89
= 7483 142
= 502 1694
imp 9212 89
all 9213
imp 9214 89
+ 1699 350
= 17 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
imp 9223 89
imp 3055 9224
imp 9225 89
imp 9226 89
imp 303 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 8398
imp 9236 89
imp 9237 89
imp 9211 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9210 9252
imp 9253 89
imp 9206 9254
imp 9255 89
+ 304 478
= 2801 1
+ 478 304
+ 1 2413
= 5788 9260
spec 15 478 5376
spec 9261 304 9262
+ 2413 324
= 1 9264
refl 9259
law 9266
subst 9265 9259 2413 5376 9267
subst 9258 9259 9257 9263 9268
subst 9256 2413 9257 9269 5376
mp 8339 9201 9270
mp 7677 9271 5376
mp 8177 9272 5376
imp 924 498
all 9274
all 9275
+ 3667 1
* 348 5
s 9278
= 9277 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 532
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
imp 303 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
subst 9304 2413 9257 9269 5376
mp 8267 9273 9305
refl 8228
law 9307
subst 8229 8228 476 9306 9308
subst 8227 476 8228 9309 5376
mp 7808 8205 9310
mp 6141 9311 5376
mp 7762 9312 5376
subst 6261 42 6252 7722 9313
refl 127
law 9315
subst 3516 127 6252 9314 9316
mp 6256 6260 9317
mp 6224 6255 9318
+ 2505 503
+ 9320 1
= 9321 6184
imp 9322 89
all 9323
imp 9324 89
= 143 9320
imp 9326 89
all 9327
imp 9328 89
+ 6225 532
= 1740 9330
imp 9331 89
all 9332
imp 9333 89
+ 9330 1
= 9335 5
imp 9336 89
all 9337
imp 9338 89
imp 9339 5754
imp 9334 9340
= 1815 5
imp 9342 89
all 9343
imp 9344 89
imp 123 9345
imp 4867 9346
all 9347
+ 18 324
spec 140 127 5376
spec 9348 9349 9350
spec 9341 6238 9351
imp 5976 6948
imp 6523 6948
= 663 2801
imp 9355 89
all 9356
imp 9357 89
imp 2834 5994
all 9359
all 9360
= 349 2840
imp 9362 89
all 9363
imp 9364 89
+ 2845 127
= 17 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9365 9371
imp 9372 89
imp 9373 89
imp 9361 9374
imp 9375 89
imp 9376 89
imp 303 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
= 8 2830
imp 9386 89
all 9387
imp 9388 89
= 7477 5150
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9389 9394
imp 9395 89
imp 9396 89
imp 9385 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9358 9402
imp 6017 9403
imp 9404 89
imp 9354 9405
imp 9406 89
imp 9407 89
imp 9353 9408
imp 9409 89
imp 6453 287
imp 1688 6472
all 9412
all 9413
imp 9414 1708
imp 9415 89
imp 9416 89
imp 303 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 3143
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 8213
imp 9431 89
imp 9432 89
imp 3524 9433
imp 9434 89
imp 9435 89
imp 9411 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 6448 9441
imp 6517 1337
imp 9443 89
imp 9442 9444
imp 9445 89
imp 9446 89
imp 7701 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 6453 1821
imp 536 6472
all 9454
all 9455
imp 9456 3601
imp 9457 89
imp 9458 89
imp 303 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 3143
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 8213
imp 9473 89
imp 9474 89
imp 3621 9475
imp 9476 89
imp 9477 89
imp 9453 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 6448 9483
imp 6517 287
imp 9485 89
imp 9484 9486
imp 9487 89
imp 9488 89
imp 8191 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
= 349 8644
imp 9495 89
all 9496
imp 9497 89
+ 8649 127
= 17 9499
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 9498 9504
imp 9505 89
imp 9506 89
imp 8641 9507
imp 9508 89
imp 9509 89
imp 303 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 8227 89
imp 9518 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
s 9264
= 5882 9525
imp 9526 89
all 9527
imp 9528 89
+ 2801 503
s 9530
= 5972 9531
imp 9532 89
all 9533
imp 9534 89
= 349 8823
imp 9536 89
all 9537
imp 9538 89
+ 8828 127
= 17 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9539 9545
imp 9546 89
imp 9547 89
imp 8820 9548
imp 9549 89
imp 9550 89
imp 303 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 285 4486
imp 7896 3143
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 2586 6701
imp 6694 9566
imp 9567 89
imp 9565 9568
imp 9569 89
imp 9570 89
imp 9560 9571
imp 9572 89
imp 9573 89
imp 7880 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 6643 9579
imp 9580 7922
imp 9581 89
imp 9582 89
imp 9559 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 6648 2404
imp 482 6668
all 9590
all 9591
imp 9592 5181
imp 9593 89
imp 9594 89
imp 303 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 3143
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 9568
imp 9609 89
imp 9610 89
imp 5149 9611
imp 9612 89
imp 9613 89
imp 9589 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 6643 9619
imp 6717 1821
imp 9621 89
imp 9620 9622
imp 9623 89
imp 9624 89
imp 9518 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 2837 9374
imp 9631 89
imp 9632 89
imp 303 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 6648 1821
imp 536 6668
all 9643
all 9644
imp 9645 3601
imp 9646 89
imp 9647 89
imp 303 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 3143
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 9568
imp 9662 89
imp 9663 89
imp 3621 9664
imp 9665 89
imp 9666 89
imp 9642 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 6643 9672
imp 6717 287
imp 9674 89
imp 9673 9675
imp 9676 89
imp 9677 89
imp 9641 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 6067 206
imp 6723 206
= 663 2830
imp 9686 89
all 9687
imp 9688 89
imp 1087 6088
all 9690
all 9691
imp 9692 1163
imp 9693 89
imp 9694 89
imp 303 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
= 8 2793
imp 9704 89
all 9705
imp 9706 89
* 5 6374
= 7574 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9707 9713
imp 9714 89
imp 9715 89
imp 9703 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9689 9721
imp 6114 9722
imp 9723 89
imp 9685 9724
imp 9725 89
imp 9726 89
imp 9684 9727
imp 9728 89
+ 6225 5
= 1740 9730
imp 9731 89
all 9732
imp 9733 89
imp 9729 9734
imp 9683 9735
imp 9630 9736
imp 9588 9737
imp 9535 9738
+ 2830 532
s 9740
= 6063 9741
imp 9742 89
all 9743
imp 9744 89
= 349 7417
imp 9746 89
all 9747
imp 9748 89
+ 7422 127
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9749 9755
imp 9756 89
imp 9757 89
imp 7414 9758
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
imp 6829 6767
imp 285 6767
imp 2967 6849
all 9772
all 9773
imp 9774 7690
imp 9775 89
imp 9776 89
imp 303 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 3143
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 2586 6882
imp 6875 9791
imp 9792 89
imp 9790 9793
imp 9794 89
imp 9795 89
imp 9771 9796
imp 9797 89
imp 9798 89
imp 9770 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 6824 9804
imp 6898 4486
imp 9806 89
imp 9805 9807
imp 9808 89
imp 9809 89
imp 9769 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 6829 4486
imp 5097 6849
all 9817
all 9818
imp 9819 5116
imp 9820 89
imp 9821 89
imp 303 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 3143
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 9793
imp 9836 89
imp 9837 89
imp 9560 9838
imp 9839 89
imp 9840 89
imp 9816 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 6824 9846
imp 6898 2404
imp 9848 89
imp 9847 9849
imp 9850 89
imp 9851 89
imp 9559 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
= 349 2804
imp 9858 89
all 9859
imp 9860 89
+ 2809 127
= 17 9862
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 9861 9867
imp 9868 89
imp 9869 89
imp 2800 9870
imp 9871 89
imp 9872 89
imp 303 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 6863 3143
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 9793
imp 9887 89
imp 9888 89
imp 3524 9889
imp 9890 89
imp 9891 89
imp 6830 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 6824 9897
imp 9898 6900
imp 9899 89
imp 9900 89
imp 9881 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 6453 206
imp 6904 206
= 663 2793
imp 9909 89
all 9910
imp 9911 89
imp 1087 6472
all 9913
all 9914
imp 9915 1163
imp 9916 89
imp 9917 89
imp 303 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
= 8 6374
imp 9927 89
all 9928
imp 9929 89
+ 8642 1
= 9931 5795
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 9926 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9912 9944
imp 6495 9945
imp 9946 89
imp 9908 9947
imp 9948 89
imp 9949 89
imp 9907 9950
imp 9951 89
+ 350 17
+ 9953 5
= 1815 9954
imp 9955 89
all 9956
imp 9957 89
imp 9952 9958
imp 9906 9959
imp 9857 9960
imp 9815 9961
imp 9745 9962
all 9963
+ 2793 478
s 9965
= 6449 9966
imp 9967 89
all 9968
imp 9969 89
= 349 7382
imp 9971 89
all 9972
imp 9973 89
+ 7387 127
= 17 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9974 9980
imp 9981 89
imp 9982 89
imp 7379 9983
imp 9984 89
imp 9985 89
imp 303 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 7012 6948
imp 285 6948
imp 2834 7033
all 9997
all 9998
imp 9999 9374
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
imp 10010 3143
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 2586 7066
imp 7059 10016
imp 10017 89
imp 10015 10018
imp 10019 89
imp 10020 89
imp 9996 10021
imp 10022 89
imp 10023 89
imp 9995 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 7007 10029
imp 7082 6767
imp 10031 89
imp 10030 10032
imp 10033 89
imp 10034 89
imp 9994 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 7012 1821
imp 536 7033
all 10042
all 10043
imp 10044 3601
imp 10045 89
imp 10046 89
imp 303 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 3143
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 10018
imp 10061 89
imp 10062 89
imp 3621 10063
imp 10064 89
imp 10065 89
imp 10041 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 7007 10071
imp 7082 287
imp 10073 89
imp 10072 10074
imp 10075 89
imp 10076 89
imp 9769 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 8153 6398
imp 10083 89
imp 10084 89
imp 303 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 7047 3143
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 10018
imp 10099 89
imp 10100 89
imp 3524 10101
imp 10102 89
imp 10103 89
imp 7013 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 7007 10109
imp 10110 7084
imp 10111 89
imp 10112 89
imp 10093 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 6648 206
imp 7088 206
= 663 6374
imp 10121 89
all 10122
imp 10123 89
imp 1087 6668
all 10125
all 10126
imp 10127 1163
imp 10128 89
imp 10129 89
imp 303 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
= 8 5794
imp 10139 89
all 10140
imp 10141 89
+ 8821 1
= 10143 5889
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10142 10148
imp 10149 89
imp 10150 89
imp 10138 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10124 10156
imp 6694 10157
imp 10158 89
imp 10120 10159
imp 10160 89
imp 10161 89
imp 10119 10162
imp 10163 89
= 2406 5357
imp 10165 89
all 10166
imp 10167 89
imp 10164 10168
imp 10118 10169
imp 10082 10170
imp 10040 10171
imp 9970 10172
all 10173
all 10174
+ 6374 2413
s 10176
= 6644 10177
imp 10178 89
all 10179
imp 10180 89
= 349 7494
imp 10182 89
all 10183
imp 10184 89
+ 7499 127
= 17 10186
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 10185 10191
imp 10192 89
imp 10193 89
imp 7491 10194
imp 10195 89
imp 10196 89
imp 303 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 7193 2404
imp 482 7211
all 10207
all 10208
imp 10209 5181
imp 10210 89
imp 10211 89
imp 303 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 3143
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 2586 7240
imp 7234 10226
imp 10227 89
imp 10225 10228
imp 10229 89
imp 10230 89
imp 5149 10231
imp 10232 89
imp 10233 89
imp 10206 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 7188 10239
imp 7256 1821
imp 10241 89
imp 10240 10242
imp 10243 89
imp 10244 89
imp 10205 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 7193 1821
imp 536 7211
all 10252
all 10253
imp 10254 3601
imp 10255 89
imp 10256 89
imp 303 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 3143
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 10228
imp 10271 89
imp 10272 89
imp 3621 10273
imp 10274 89
imp 10275 89
imp 10251 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 7188 10281
imp 7256 287
imp 10283 89
imp 10282 10284
imp 10285 89
imp 10286 89
imp 9994 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 7225 3143
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 10228
imp 10298 89
imp 10299 89
imp 3524 10300
imp 10301 89
imp 10302 89
imp 7194 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 7188 10308
imp 10309 7258
imp 10310 89
imp 10311 89
imp 8191 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 6829 206
= 6374 0
imp 10319 206
= 663 5794
imp 10321 89
all 10322
imp 10323 89
imp 1087 6849
all 10325
all 10326
imp 10327 1163
imp 10328 89
imp 10329 89
imp 303 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
= 8 5888
imp 10339 89
all 10340
imp 10341 89
+ 7415 1
= 10343 5979
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10342 10348
imp 10349 89
imp 10350 89
imp 10338 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10324 10356
imp 6875 10357
imp 10358 89
imp 10320 10359
imp 10360 89
imp 10361 89
imp 10318 10362
imp 10363 89
imp 10364 5361
imp 10317 10365
imp 10292 10366
imp 10250 10367
imp 10181 10368
all 10369
all 10370
all 10371
+ 5794 350
s 10373
= 6825 10374
imp 10375 89
all 10376
imp 10377 89
= 349 7590
imp 10379 89
all 10380
imp 10381 89
+ 7595 127
= 17 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10382 10388
imp 10389 89
imp 10390 89
imp 7587 10391
imp 10392 89
imp 10393 89
imp 303 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
= 59 6456
imp 10403 89
all 10404
imp 10405 89
= 1 6072
imp 257 10407
imp 10406 10408
all 10409
imp 10410 89
imp 7234 10411
imp 10412 89
+ 6456 1
= 10414 51
imp 10415 89
all 10416
imp 10417 89
imp 10418 2404
v n26
* 5 10420
s 10421
+ 10422 1
= 10423 330
imp 10424 89
all 10425
imp 10426 89
+ 335 10421
= 142 10428
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 10427 10433
imp 10434 89
imp 323 10435
imp 482 10436
all 10437
all 10438
imp 10439 5181
imp 10440 89
imp 10441 89
imp 303 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 3143
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
= 247 6456
imp 10456 89
all 10457
imp 10458 89
* 6456 1
= 10460 5
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 2586 10465
imp 10459 10466
imp 10467 89
imp 10455 10468
imp 10469 89
imp 10470 89
imp 5149 10471
imp 10472 89
imp 10473 89
imp 10419 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10413 10479
imp 10413 89
imp 10481 1821
imp 10482 89
imp 10480 10483
imp 10484 89
imp 10485 89
imp 10402 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10418 1821
imp 536 10436
all 10493
all 10494
imp 10495 3601
imp 10496 89
imp 10497 89
imp 303 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 3143
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 10468
imp 10512 89
imp 10513 89
imp 3621 10514
imp 10515 89
imp 10516 89
imp 10492 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10413 10522
imp 10481 287
imp 10524 89
imp 10523 10525
imp 10526 89
imp 10527 89
imp 10205 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10418 287
imp 1688 10436
all 10535
all 10536
imp 10537 1708
imp 10538 89
imp 10539 89
imp 303 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 3143
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 10468
imp 10554 89
imp 10555 89
imp 3524 10556
imp 10557 89
imp 10558 89
imp 10534 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10413 10564
imp 10481 1337
imp 10566 89
imp 10565 10567
imp 10568 89
imp 10569 89
imp 3612 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 7012 206
= 5794 0
imp 10577 206
= 663 5888
imp 10579 89
all 10580
imp 10581 89
imp 1087 7033
all 10583
all 10584
imp 10585 1163
imp 10586 89
imp 10587 89
imp 303 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
= 8 5978
imp 10597 89
all 10598
imp 10599 89
+ 7380 1
= 10601 6073
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10600 10606
imp 10607 89
imp 10608 89
imp 10596 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10582 10614
imp 7059 10615
imp 10616 89
imp 10578 10617
imp 10618 89
imp 10619 89
imp 10576 10620
imp 10621 89
imp 10622 5361
imp 10575 10623
imp 10533 10624
imp 10491 10625
imp 10378 10626
all 10627
all 10628
all 10629
all 10630
= 7008 2914
imp 10632 89
all 10633
imp 10634 89
= 349 8950
imp 10636 89
all 10637
imp 10638 89
+ 8955 127
= 17 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
imp 10647 89
imp 8947 10648
imp 10649 89
imp 10650 89
imp 303 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
= 59 6652
imp 10660 89
all 10661
imp 10662 89
= 1 6456
imp 257 10664
imp 10663 10665
all 10666
imp 10667 89
imp 10459 10668
imp 10669 89
+ 6652 1
= 10671 51
imp 10672 89
all 10673
imp 10674 89
imp 10675 2404
v n27
* 5 10677
s 10678
+ 10679 1
= 10680 330
imp 10681 89
all 10682
imp 10683 89
+ 335 10678
= 142 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10684 10690
imp 10691 89
imp 323 10692
imp 482 10693
all 10694
all 10695
imp 10696 5181
imp 10697 89
imp 10698 89
imp 303 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 3143
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
= 247 6652
imp 10713 89
all 10714
imp 10715 89
* 6652 1
= 10717 5
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 2586 10722
imp 10716 10723
imp 10724 89
imp 10712 10725
imp 10726 89
imp 10727 89
imp 5149 10728
imp 10729 89
imp 10730 89
imp 10676 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10670 10736
imp 10670 89
imp 10738 1821
imp 10739 89
imp 10737 10740
imp 10741 89
imp 10742 89
imp 10659 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10675 1821
imp 536 10693
all 10750
all 10751
imp 10752 3601
imp 10753 89
imp 10754 89
imp 303 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 3143
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 10725
imp 10769 89
imp 10770 89
imp 3621 10771
imp 10772 89
imp 10773 89
imp 10749 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10670 10779
imp 10738 287
imp 10781 89
imp 10780 10782
imp 10783 89
imp 10784 89
imp 5244 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10675 287
imp 1688 10693
all 10792
all 10793
imp 10794 1708
imp 10795 89
imp 10796 89
imp 303 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 3143
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 10725
imp 10811 89
imp 10812 89
imp 3524 10813
imp 10814 89
imp 10815 89
imp 10791 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10670 10821
imp 10738 1337
imp 10823 89
imp 10822 10824
imp 10825 89
imp 10826 89
imp 3612 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 7193 206
= 5888 0
imp 10834 206
= 663 5978
imp 10836 89
all 10837
imp 10838 89
imp 1087 7211
all 10840
all 10841
imp 10842 1163
imp 10843 89
imp 10844 89
imp 303 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
= 8 6072
imp 10854 89
all 10855
imp 10856 89
+ 7492 1
= 10858 6457
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10857 10863
imp 10864 89
imp 10865 89
imp 10853 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10839 10871
imp 7234 10872
imp 10873 89
imp 10835 10874
imp 10875 89
imp 10876 89
imp 10833 10877
imp 10878 89
imp 10879 5361
imp 10832 10880
imp 10790 10881
imp 10748 10882
imp 10635 10883
all 10884
all 10885
all 10886
all 10887
all 10888
= 59 6833
imp 10890 89
all 10891
imp 10892 89
= 1 6652
imp 257 10894
imp 10893 10895
all 10896
imp 10897 89
imp 10716 10898
imp 10899 89
+ 6833 1
= 10901 51
imp 10902 89
all 10903
imp 10904 89
imp 10905 2404
v n28
* 5 10907
s 10908
+ 10909 1
= 10910 330
imp 10911 89
all 10912
imp 10913 89
+ 335 10908
= 142 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10914 10920
imp 10921 89
imp 323 10922
imp 482 10923
all 10924
all 10925
imp 10926 5181
imp 10927 89
imp 10928 89
imp 303 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 3143
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
= 247 6833
imp 10943 89
all 10944
imp 10945 89
* 6833 1
= 10947 5
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
imp 2586 10952
imp 10946 10953
imp 10954 89
imp 10942 10955
imp 10956 89
imp 10957 89
imp 5149 10958
imp 10959 89
imp 10960 89
imp 10906 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10900 10966
imp 10900 89
imp 10968 1821
imp 10969 89
imp 10967 10970
imp 10971 89
imp 10972 89
imp 5127 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10905 1821
imp 536 10923
all 10980
all 10981
imp 10982 3601
imp 10983 89
imp 10984 89
imp 303 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 3143
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 10955
imp 10999 89
imp 11000 89
imp 3621 11001
imp 11002 89
imp 11003 89
imp 10979 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 10900 11009
imp 10968 287
imp 11011 89
imp 11010 11012
imp 11013 89
imp 11014 89
imp 5244 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 10905 287
imp 1688 10923
all 11022
all 11023
imp 11024 1708
imp 11025 89
imp 11026 89
imp 303 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 3143
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 10955
imp 11041 89
imp 11042 89
imp 3524 11043
imp 11044 89
imp 11045 89
imp 11021 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 10900 11051
imp 10968 1337
imp 11053 89
imp 11052 11054
imp 11055 89
imp 11056 89
imp 3612 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 10418 206
imp 1087 10436
all 11064
all 11065
imp 11066 1163
imp 11067 89
imp 11068 89
imp 303 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
= 4842 6653
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
imp 4841 11082
imp 11083 89
imp 11084 89
imp 11077 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 4479 11090
imp 10459 11091
imp 11092 89
imp 4519 11093
imp 11094 89
imp 11095 89
imp 11063 11096
imp 11097 89
imp 11098 5361
imp 11062 11099
imp 11020 11100
imp 10978 11101
imp 5093 11102
all 11103
all 11104
all 11105
all 11106
all 11107
all 11108
spec 5374 2801 5376
mp 6062 11110 5376
spec 11109 2413 11111
spec 10889 478 11112
spec 10631 304 11113
spec 10372 127 11114
spec 10175 17 11115
spec 9964 5 11116
spec 9739 324 11117
= 8 9531
imp 11119 89
all 11120
imp 11121 89
spec 117 9259 5376
subst 11122 9259 2413 5376 11123
mp 9529 11118 11124
imp 6767 1821
imp 7780 6784
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 6790 6121
imp 6114 11132
imp 11133 89
imp 11131 11134
imp 11135 89
imp 11136 89
imp 11126 11137
imp 11138 89
imp 11139 89
imp 7763 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 6062 11145
imp 11146 7806
imp 11147 89
imp 11148 89
imp 8467 11149
imp 11150 89
spec 9522 476 5376
mp 8467 5376 5376
mp 11148 11153 5376
intro 11154
mp 11151 11152 11155
intro 11156
mp 9524 11125 11157
imp 7762 89
imp 8177 11159
imp 11160 89
spec 9492 350 5376
mp 8177 5376 5376
mp 7762 11163 5376
intro 11164
mp 11161 11162 11165
intro 11166
mp 9494 11158 11167
imp 6369 89
imp 7677 11169
imp 11170 89
spec 9450 142 5376
mp 7677 5376 5376
mp 6369 11173 5376
intro 11174
mp 11171 11172 11175
intro 11176
mp 9452 11168 11177
mp 9410 11178 5376
mp 9329 9352 11179
= 9349 6238
= 9320 1
imp 11182 9339
spec 125 9349 5376
spec 11183 6238 11184
+ 17 324
+ 5 11186
= 1 6184
= 6184 1
+ 324 6272
+ 503 6274
= 11191 1
+ 324 17
+ 5 11193
+ 17 2791
= 11195 25
+ 1 503
= 6047 11197
spec 15 324 5376
spec 11198 17 11199
refl 11194
law 11201
subst 11196 11193 11186 11200 11202
+ 503 25
+ 17 6047
= 11204 11205
+ 532 8
+ 5 5143
= 11207 11208
all 11209
spec 34 324 5376
spec 11210 5 11211
spec 11206 17 11212
subst 11192 11194 11187 11203 11213
= 6184 6047
refl 6238
law 11216
subst 11215 18 6272 6303 11217
subst 11189 11190 11187 11214 11218
subst 11188 6238 11187 11219 11217
+ 6272 324
+ 6274 1
+ 17 128
= 11222 11223
spec 6318 17 6319
spec 11224 324 11225
= 9320 11197
refl 9349
law 11228
subst 11227 18 6272 6303 11229
subst 11182 11221 11187 11226 11230
subst 11182 11187 6238 11220 11231
mp 11181 11185 11232
mp 9325 11180 11233
mp 6220 9319 11234
mp 6188 6216 11235
mp 6181 5376 11236
intro 11237
gen 11238
mp 6143 6177 11239
intro 11240
dne 11241
mp 6051 5376 11242
intro 11243
gen 11244
mp 6045 6046 11245
intro 11246
dne 11247
mp 5960 5376 11248
intro 11249
gen 11250
mp 5955 5956 11251
intro 11252
dne 11253
mp 5870 5376 11254
intro 11255
gen 11256
mp 5861 5866 11257
intro 11258
dne 11259
mp 5772 5376 11260
intro 11261
gen 11262
mp 5767 5768 11263
intro 11264
dne 11265
mp 4976 5376 11266
intro 11267
gen 11268
mp 5764 5765 11269
intro 11270
dne 11271
mp 147 5376 11272
intro 11273
gen 11274
mp 5764 5765 11275
intro 11276
dne 11277
mp 132 5376 11278
intro 11279
gen 11280
mp 5470 5376 11281
intro 11282
dne 11283
mp 123 5376 11284
intro 11285
mp 5472 5762 11286
intro 11287
dne 11288
mp 123 5376 11289
intro 11290
mp 2687 5467 11291
intro 11292
dne 11293
intro 11294
intro 11295
intro 11296
gen 11297
gen 11298
gen 11299
gen 11300
gen 11301
gen 11302
intro 11303
= 59 478
imp 11305 89
all 11306
imp 11307 89
= 1 532
imp 257 11309
imp 11308 11310
all 11311
imp 11312 89
imp 5201 11313
imp 11314 89
= 6196 51
imp 11316 89
all 11317
imp 11318 89
imp 11319 2404
s 9708
+ 11321 1
= 11322 330
imp 11323 89
all 11324
imp 11325 89
+ 335 9708
= 142 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11326 11332
imp 11333 89
imp 323 11334
imp 482 11335
all 11336
all 11337
imp 11338 5181
imp 11339 89
imp 11340 89
imp 303 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 3143
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
* 478 1
= 11355 5
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
imp 2586 11360
imp 5776 11361
imp 11362 89
imp 11354 11363
imp 11364 89
imp 11365 89
imp 5149 11366
imp 11367 89
imp 11368 89
imp 11320 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11315 11374
imp 11315 89
imp 11376 1821
imp 11377 89
imp 11375 11378
imp 11379 89
imp 11380 89
imp 5127 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11319 1821
imp 536 11335
all 11388
all 11389
imp 11390 3601
imp 11391 89
imp 11392 89
imp 303 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 3143
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11406 11363
imp 11407 89
imp 11408 89
imp 3621 11409
imp 11410 89
imp 11411 89
imp 11387 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11315 11417
imp 11376 287
imp 11419 89
imp 11418 11420
imp 11421 89
imp 11422 89
imp 5244 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11319 287
imp 1688 11335
all 11430
all 11431
imp 11432 1708
imp 11433 89
imp 11434 89
imp 303 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 3143
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 11363
imp 11449 89
imp 11450 89
imp 3524 11451
imp 11452 89
imp 11453 89
imp 11429 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11315 11459
imp 11376 1337
imp 11461 89
imp 11460 11462
imp 11463 89
imp 11464 89
imp 3612 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
= 6047 51
imp 11471 89
all 11472
imp 11473 89
imp 11474 206
* 5 2830
s 11476
+ 11477 1
= 11478 330
imp 11479 89
all 11480
imp 11481 89
+ 335 11476
= 142 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11482 11488
imp 11489 89
imp 323 11490
imp 1087 11491
all 11492
all 11493
imp 11494 1163
imp 11495 89
imp 11496 89
imp 303 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
= 4842 1647
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 4841 11510
imp 11511 89
imp 11512 89
imp 11505 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 4479 11518
imp 5131 11519
imp 11520 89
imp 4519 11521
imp 11522 89
imp 11523 89
imp 11475 11524
imp 11525 89
imp 11526 5361
imp 11470 11527
imp 11428 11528
imp 11386 11529
imp 5093 11530
all 11531
all 11532
all 11533
all 11534
all 11535
all 11536
imp 425 11537
all 11538
all 11539
= 7 6
imp 11541 89
all 11542
imp 11543 89
= 7 183
imp 11545 89
all 11546
imp 11547 89
imp 11548 11537
imp 5792 2404
imp 482 5810
all 11551
all 11552
imp 11553 5181
imp 11554 89
imp 11555 89
imp 303 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 3143
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 2586 5839
imp 5833 11570
imp 11571 89
imp 11569 11572
imp 11573 89
imp 11574 89
imp 5149 11575
imp 11576 89
imp 11577 89
imp 11550 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 5787 11583
imp 5855 1821
imp 11585 89
imp 11584 11586
imp 11587 89
imp 11588 89
imp 5127 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 5792 1821
imp 536 5810
all 11596
all 11597
imp 11598 3601
imp 11599 89
imp 11600 89
imp 303 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 3143
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 11572
imp 11615 89
imp 11616 89
imp 3621 11617
imp 11618 89
imp 11619 89
imp 11595 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 5787 11625
imp 5855 287
imp 11627 89
imp 11626 11628
imp 11629 89
imp 11630 89
imp 5244 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 5792 287
imp 1688 5810
all 11638
all 11639
imp 11640 1708
imp 11641 89
imp 11642 89
imp 303 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 3143
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 11572
imp 11657 89
imp 11658 89
imp 3524 11659
imp 11660 89
imp 11661 89
imp 11637 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 5787 11667
imp 5855 1337
imp 11669 89
imp 11668 11670
imp 11671 89
imp 11672 89
imp 3612 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 5147 206
imp 1087 5165
all 11680
all 11681
imp 11682 1163
imp 11683 89
imp 11684 89
imp 303 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
= 4842 1823
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 4841 11698
imp 11699 89
imp 11700 89
imp 11693 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 4479 11706
imp 5201 11707
imp 11708 89
imp 4519 11709
imp 11710 89
imp 11711 89
imp 11679 11712
imp 11713 89
imp 11714 5361
imp 11678 11715
imp 11636 11716
imp 11594 11717
imp 5093 11718
all 11719
all 11720
all 11721
all 11722
all 11723
all 11724
imp 425 11725
all 11726
spec 11727 208 5376
spec 11549 1 11728
spec 107 208 5376
mp 11544 11729 11730
gen 11731
intro 11732
all 11549
imp 11539 11734
all 11735
= 7 0
imp 11737 89
all 11738
imp 11739 89
imp 11740 5372
all 11741
ind 11539
spec 196 1 5376
imp 112 201
imp 647 11745
= 349 5
imp 11747 89
all 11748
imp 11749 89
imp 123 11750
imp 469 11751
all 11752
spec 140 208 5376
spec 11753 0 11754
spec 11746 1 11755
mp 11740 11756 5376
mp 112 11757 5464
mp 195 11744 11758
intro 11759
dne 11760
intro 11761
gen 11762
mp 11742 11743 11763
imp 6433 206
= 663 532
imp 11766 89
all 11767
imp 11768 89
= 7 478
imp 11770 89
all 11771
imp 11772 89
* 532 5
+ 11774 1
= 11775 324
imp 11776 89
imp 11773 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11769 11782
imp 11783 89
imp 11765 11784
imp 11785 89
imp 11786 89
all 11787
= 1955 503
imp 11789 89
imp 836 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 672 11795
imp 11796 89
imp 2166 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
spec 2174 476 5376
spec 11802 324 11803
+ 6225 17
= 1740 11805
imp 11806 89
all 11807
imp 11808 89
imp 5886 1337
imp 573 5904
all 11811
all 11812
imp 11813 593
imp 11814 89
imp 11815 89
imp 303 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 11824 3143
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 2586 5933
imp 5927 11830
imp 11831 89
imp 11829 11832
imp 11833 89
imp 11834 89
imp 3130 11835
imp 11836 89
imp 11837 89
imp 11810 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 5881 11843
imp 5949 285
imp 11845 89
imp 11844 11846
imp 11847 89
imp 11848 89
imp 2750 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
spec 3178 1 5376
spec 3177 503 11857
+ 4480 127
= 1815 11859
imp 11860 89
all 11861
imp 11862 89
= 8238 478
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
= 6196 503
imp 11869 89
all 11870
imp 11871 89
imp 6372 206
+ 8130 1
= 11874 503
imp 11875 89
imp 9205 11876
imp 11877 89
imp 11878 89
all 11879
imp 11880 89
imp 8129 11881
imp 11882 89
imp 11873 11883
imp 11884 89
imp 11885 89
all 11886
= 1955 532
imp 11888 89
imp 836 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 672 11894
imp 11895 89
imp 2166 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
spec 2174 304 5376
spec 11901 532 11902
+ 2913 142
= 2406 11904
imp 11905 89
all 11906
imp 11907 89
imp 6523 206
= 7 2830
imp 11910 89
all 11911
imp 11912 89
* 2801 5
+ 11914 1
= 11915 503
imp 11916 89
imp 11913 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 9358 11922
imp 11923 89
imp 11909 11924
imp 11925 89
imp 11926 89
all 11927
spec 11901 478 11902
+ 2519 350
= 4762 11930
imp 11931 89
all 11932
imp 11933 89
imp 6486 3143
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 8213
imp 11940 89
imp 11941 89
imp 3130 11942
imp 11943 89
imp 11944 89
imp 6454 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 6448 11950
imp 11951 6519
imp 11952 89
imp 11953 89
imp 604 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 3515 3169
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
spec 3178 5 5376
spec 11969 2413 11970
+ 3088 476
= 6047 11972
imp 11973 89
all 11974
imp 11975 89
imp 6738 3143
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 9568
imp 11982 89
imp 11983 89
imp 3130 11984
imp 11985 89
imp 11986 89
imp 6722 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 6643 11992
imp 11993 6763
imp 11994 89
imp 11995 89
imp 604 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
spec 11969 2801 11970
+ 2511 304
= 5143 12005
imp 12006 89
all 12007
imp 12008 89
= 4842 5795
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 4841 12014
imp 12015 89
imp 12016 89
imp 9926 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 4479 12022
imp 6495 12023
imp 12024 89
imp 4519 12025
imp 12026 89
imp 12027 89
imp 9907 12028
imp 12029 89
imp 12030 89
all 12031
= 349 5889
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 710 12037
imp 12038 89
imp 12039 89
imp 10138 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 672 12045
imp 6694 12046
imp 12047 89
imp 2166 12048
imp 12049 89
imp 12050 89
imp 10119 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
spec 3412 2830 5376
spec 12056 350 12057
+ 3080 324
= 6196 12059
imp 12060 89
all 12061
imp 12062 89
+ 476 304
+ 12064 1
= 12065 12059
imp 12066 89
all 12067
imp 12068 89
= 6196 12064
imp 12070 89
all 12071
imp 12072 89
+ 304 324
= 5788 12074
imp 12075 89
all 12076
imp 12077 89
+ 12074 1
= 12079 5
imp 12080 89
all 12081
imp 12082 89
= 5788 5
imp 12084 89
all 12085
imp 12086 89
imp 12083 12087
imp 12078 12088
= 5882 17
imp 12090 89
all 12091
imp 12092 89
imp 123 9210
imp 12093 12094
all 12095
+ 350 476
spec 140 532 5376
spec 12096 12097 12098
spec 12089 12005 12099
= 532 12097
= 478 1
imp 12102 12087
spec 125 532 5376
spec 12103 12097 12104
imp 5127 9810
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 6829 6523
imp 285 6523
imp 8638 6849
all 12113
all 12114
imp 12115 9507
imp 12116 89
imp 12117 89
imp 303 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 3143
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 9793
imp 12132 89
imp 12133 89
imp 12112 12134
imp 12135 89
imp 12136 89
imp 12111 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 6824 12142
imp 6898 6372
imp 12144 89
imp 12143 12145
imp 12146 89
imp 12147 89
imp 9559 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 7012 6723
imp 285 6723
imp 8817 7033
all 12156
all 12157
imp 12158 9548
imp 12159 89
imp 12160 89
imp 303 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 3143
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 10018
imp 12175 89
imp 12176 89
imp 12155 12177
imp 12178 89
imp 12179 89
imp 12154 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 7007 12185
imp 7082 6523
imp 12187 89
imp 12186 12188
imp 12189 89
imp 12190 89
imp 9769 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 7103 3143
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 10018
imp 12202 89
imp 12203 89
imp 3130 12204
imp 12205 89
imp 12206 89
imp 7087 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 7007 12212
imp 12213 7128
imp 12214 89
imp 12215 89
imp 7701 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
+ 1 304
= 478 12222
imp 12221 12223
imp 12196 12224
imp 9994 10312
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 7275 3143
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 10228
imp 12236 89
imp 12237 89
imp 3130 12238
imp 12239 89
imp 12240 89
imp 7261 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 7188 12246
imp 12247 7297
imp 12248 89
imp 12249 89
imp 9641 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
+ 1 324
= 5 12256
imp 12255 12257
imp 12230 12258
all 12259
imp 7088 4486
= 7 5794
imp 12262 89
all 12263
imp 12264 89
* 6374 304
+ 12266 1
= 12267 2830
imp 12268 89
imp 12265 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 10124 12274
imp 12275 89
imp 12261 12276
imp 12277 89
= 7 5888
imp 12279 89
all 12280
imp 12281 89
* 5794 5
+ 12283 1
= 12284 2793
imp 12285 89
imp 12282 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 10324 12291
imp 12292 89
imp 10320 12293
imp 12294 89
imp 10205 10570
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 10418 1337
imp 573 10436
all 12302
all 12303
imp 12304 593
imp 12305 89
imp 12306 89
imp 303 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 3143
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12320 10468
imp 12321 89
imp 12322 89
imp 3130 12323
imp 12324 89
imp 12325 89
imp 12301 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 10413 12331
imp 10481 285
imp 12333 89
imp 12332 12334
imp 12335 89
imp 12336 89
imp 604 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 4393
imp 12300 12343
all 12344
all 12345
imp 12295 12346
imp 6824 12347
= 7 5978
imp 12349 89
all 12350
imp 12351 89
* 5888 5
+ 12353 1
= 12354 17
imp 12355 89
imp 12352 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 10582 12361
imp 12362 89
imp 10578 12363
imp 12364 89
imp 3515 10827
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 10675 1337
imp 573 10693
all 12372
all 12373
imp 12374 593
imp 12375 89
imp 12376 89
imp 303 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 3143
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 10725
imp 12391 89
imp 12392 89
imp 3130 12393
imp 12394 89
imp 12395 89
imp 12371 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 10670 12401
imp 10738 285
imp 12403 89
imp 12402 12404
imp 12405 89
imp 12406 89
imp 604 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 4393
imp 12370 12413
all 12414
all 12415
imp 12365 12416
imp 7007 12417
all 12418
spec 4431 2793 5376
spec 12419 2801 12420
spec 12348 476 12421
mp 6643 12422 5376
mp 12278 12423 5376
spec 12260 532 12424
spec 12225 350 12425
mp 12153 12426 5376
mp 12110 12427 5376
mp 12101 12105 12428
mp 12073 12100 12429
+ 5357 4481
+ 12431 1
= 12432 12059
imp 12433 89
all 12434
imp 12435 89
= 12065 12431
imp 12437 89
all 12438
imp 12439 89
+ 11805 2914
= 12079 12441
imp 12442 89
all 12443
imp 12444 89
+ 12441 1
= 12446 5
imp 12447 89
all 12448
imp 12449 89
imp 12450 12083
imp 12445 12451
+ 324 503
+ 12453 1
= 12454 17
imp 12455 89
all 12456
imp 12457 89
= 12454 5
imp 12459 89
all 12460
imp 12461 89
imp 123 12462
imp 12458 12463
all 12464
s 6225
+ 19 12466
spec 140 12097 5376
spec 12465 12467 12468
spec 12452 12005 12469
= 2406 4481
imp 12471 89
all 12472
imp 12473 89
= 1815 5357
imp 12475 89
all 12476
imp 12477 89
= 2406 11805
imp 12479 89
all 12480
imp 12481 89
= 4762 5
imp 12483 89
all 12484
imp 12485 89
+ 11805 5
= 12079 12487
imp 12488 89
all 12489
imp 12490 89
imp 12486 12491
imp 12482 12492
= 4762 11859
imp 12494 89
all 12495
imp 12496 89
+ 11193 1
+ 11859 5
= 12498 12499
imp 12500 89
all 12501
imp 12502 89
imp 123 12503
imp 12497 12504
all 12505
= 6047 127
imp 12507 89
all 12508
imp 12509 89
+ 6277 1
= 12511 150
imp 12512 89
all 12513
imp 12514 89
imp 123 12515
imp 12510 12516
all 12517
all 12518
spec 159 350 5376
spec 12519 19 12520
spec 12506 476 12521
spec 12493 12466 12522
imp 3515 9901
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 6829 1821
imp 536 6849
all 12530
all 12531
imp 12532 3601
imp 12533 89
imp 12534 89
imp 303 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 3143
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 9793
imp 12549 89
imp 12550 89
imp 3621 12551
imp 12552 89
imp 12553 89
imp 12529 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 6824 12559
imp 6898 287
imp 12561 89
imp 12560 12562
imp 12563 89
imp 12564 89
imp 3612 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
= 4762 2914
imp 12571 89
all 12572
imp 12573 89
imp 7701 10035
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 7012 2404
imp 482 7033
all 12581
all 12582
imp 12583 5181
imp 12584 89
imp 12585 89
imp 303 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 3143
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 10018
imp 12600 89
imp 12601 89
imp 5149 12602
imp 12603 89
imp 12604 89
imp 12580 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 7007 12610
imp 7082 1821
imp 12612 89
imp 12611 12613
imp 12614 89
imp 12615 89
imp 5244 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 3612 10077
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 6767 206
= 663 324
imp 12628 89
all 12629
imp 12630 89
= 8 503
imp 12632 89
all 12633
imp 12634 89
= 8238 5889
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12635 12640
imp 12641 89
imp 12642 89
imp 10138 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12631 12648
imp 6694 12649
imp 12650 89
imp 12627 12651
imp 12652 89
imp 12653 89
imp 10119 12654
imp 12655 89
= 2406 9730
imp 12657 89
all 12658
imp 12659 89
imp 12656 12660
imp 12626 12661
imp 12621 12662
imp 12579 12663
imp 12574 12664
= 6047 2520
imp 12666 89
all 12667
imp 12668 89
imp 7193 6433
imp 285 6433
imp 2797 7211
all 12672
all 12673
imp 12674 9870
imp 12675 89
imp 12676 89
imp 303 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 3143
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 10228
imp 12691 89
imp 12692 89
imp 12671 12693
imp 12694 89
imp 12695 89
imp 12670 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 7188 12701
imp 7256 6948
imp 12703 89
imp 12702 12704
imp 12705 89
imp 12706 89
imp 9641 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 7193 4486
imp 5097 7211
all 12714
all 12715
imp 12716 5116
imp 12717 89
imp 12718 89
imp 303 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 3143
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 10228
imp 12733 89
imp 12734 89
imp 9560 12735
imp 12736 89
imp 12737 89
imp 12713 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 7188 12743
imp 7256 2404
imp 12745 89
imp 12744 12746
imp 12747 89
imp 12748 89
imp 5127 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 5244 10312
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 6948 206
= 663 503
imp 12761 89
all 12762
imp 12763 89
= 8 532
imp 12765 89
all 12766
imp 12767 89
= 9277 5979
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
imp 12768 12773
imp 12774 89
imp 12775 89
imp 10338 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12764 12781
imp 6875 12782
imp 12783 89
imp 12760 12784
imp 12785 89
imp 12786 89
imp 10318 12787
imp 12788 89
= 4762 9954
imp 12790 89
all 12791
imp 12792 89
imp 12789 12793
imp 12759 12794
imp 12754 12795
imp 12712 12796
imp 12669 12797
all 12798
= 5143 3089
imp 12800 89
all 12801
imp 12802 89
imp 10418 6370
imp 285 6370
imp 6378 10436
all 12806
all 12807
imp 12808 6398
imp 12809 89
imp 12810 89
imp 303 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 3143
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 10468
imp 12825 89
imp 12826 89
imp 12805 12827
imp 12828 89
imp 12829 89
imp 12804 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 10413 12835
imp 10481 6433
imp 12837 89
imp 12836 12838
imp 12839 89
imp 12840 89
imp 9881 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 7701 10528
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 5127 10570
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
= 8 478
imp 12857 89
all 12858
imp 12859 89
+ 2971 1
= 12861 6073
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 12860 12866
imp 12867 89
imp 12868 89
imp 10596 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 11769 12874
imp 7059 12875
imp 12876 89
imp 11765 12877
imp 12878 89
imp 12879 89
imp 10576 12880
imp 12881 89
= 6047 5357
imp 12883 89
all 12884
imp 12885 89
imp 12882 12886
imp 12856 12887
imp 12851 12888
imp 12846 12889
imp 12803 12890
all 12891
all 12892
s 2511
= 6196 12894
imp 12895 89
all 12896
imp 12897 89
imp 10093 10743
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 9641 10785
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 7701 10827
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 6370 206
= 8 2413
imp 12915 89
all 12916
imp 12917 89
+ 2838 1
= 12919 6457
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12918 12924
imp 12925 89
imp 12926 89
imp 10853 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 7355 12932
imp 7234 12933
imp 12934 89
imp 12914 12935
imp 12936 89
imp 12937 89
imp 10833 12938
imp 12939 89
imp 12940 5361
imp 12913 12941
imp 12908 12942
imp 12903 12943
imp 12898 12944
all 12945
all 12946
all 12947
+ 532 350
s 12949
= 5788 12950
imp 12951 89
all 12952
imp 12953 89
imp 8191 10973
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 9881 11015
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
= 8 2801
imp 12965 89
all 12966
imp 12967 89
= 7361 6653
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
imp 12968 12973
imp 12974 89
imp 12975 89
imp 11077 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 8129 12981
imp 10459 12982
imp 12983 89
imp 11873 12984
imp 12985 89
imp 12986 89
imp 11063 12987
imp 12988 89
imp 12989 5361
imp 11062 12990
imp 12964 12991
imp 12959 12992
imp 12954 12993
all 12994
all 12995
all 12996
all 12997
= 5882 2914
imp 12999 89
all 13000
imp 13001 89
= 59 7017
imp 13003 89
all 13004
imp 13005 89
= 1 6833
imp 257 13007
imp 13006 13008
all 13009
imp 13010 89
imp 10946 13011
imp 13012 89
+ 7017 1
= 13014 51
imp 13015 89
all 13016
imp 13017 89
imp 13018 2404
v n29
* 5 13020
s 13021
+ 13022 1
= 13023 330
imp 13024 89
all 13025
imp 13026 89
+ 335 13021
= 142 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 13027 13033
imp 13034 89
imp 323 13035
imp 482 13036
all 13037
all 13038
imp 13039 5181
imp 13040 89
imp 13041 89
imp 303 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 3143
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
= 247 7017
imp 13056 89
all 13057
imp 13058 89
* 7017 1
= 13060 5
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 2586 13065
imp 13059 13066
imp 13067 89
imp 13055 13068
imp 13069 89
imp 13070 89
imp 5149 13071
imp 13072 89
imp 13073 89
imp 13019 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13013 13079
imp 13013 89
imp 13081 1821
imp 13082 89
imp 13080 13083
imp 13084 89
imp 13085 89
imp 9518 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13018 1821
imp 536 13036
all 13093
all 13094
imp 13095 3601
imp 13096 89
imp 13097 89
imp 303 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 3143
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 13068
imp 13112 89
imp 13113 89
imp 3621 13114
imp 13115 89
imp 13116 89
imp 13092 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13013 13122
imp 13081 287
imp 13124 89
imp 13123 13125
imp 13126 89
imp 13127 89
imp 5244 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13018 287
imp 1688 13036
all 13135
all 13136
imp 13137 1708
imp 13138 89
imp 13139 89
imp 303 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 3143
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 13068
imp 13154 89
imp 13155 89
imp 3524 13156
imp 13157 89
imp 13158 89
imp 13134 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13013 13164
imp 13081 1337
imp 13166 89
imp 13165 13167
imp 13168 89
imp 13169 89
imp 3612 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 10675 206
imp 1087 10693
all 13177
all 13178
imp 13179 1163
imp 13180 89
imp 13181 89
imp 303 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
= 7477 6834
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 9389 13195
imp 13196 89
imp 13197 89
imp 13190 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 9358 13203
imp 10716 13204
imp 13205 89
imp 11909 13206
imp 13207 89
imp 13208 89
imp 13176 13209
imp 13210 89
imp 13211 5361
imp 13175 13212
imp 13133 13213
imp 13091 13214
imp 13002 13215
all 13216
all 13217
all 13218
all 13219
all 13220
= 2781 2830
imp 13222 89
all 13223
imp 13224 89
= 7 2793
imp 13226 89
all 13227
imp 13228 89
= 59 7195
imp 13230 89
all 13231
imp 13232 89
= 1 7017
imp 257 13234
imp 13233 13235
all 13236
imp 13237 89
imp 13059 13238
imp 13239 89
+ 7195 1
= 13241 51
imp 13242 89
all 13243
imp 13244 89
imp 13245 2404
v n30
* 5 13247
s 13248
+ 13249 1
= 13250 330
imp 13251 89
all 13252
imp 13253 89
+ 335 13248
= 142 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13254 13260
imp 13261 89
imp 323 13262
imp 482 13263
all 13264
all 13265
imp 13266 5181
imp 13267 89
imp 13268 89
imp 303 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 3143
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
= 247 7195
imp 13283 89
all 13284
imp 13285 89
* 7195 1
= 13287 5
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 2586 13292
imp 13286 13293
imp 13294 89
imp 13282 13295
imp 13296 89
imp 13297 89
imp 5149 13298
imp 13299 89
imp 13300 89
imp 13246 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13240 13306
imp 13240 89
imp 13308 1821
imp 13309 89
imp 13307 13310
imp 13311 89
imp 13312 89
imp 5127 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13245 1821
imp 536 13263
all 13320
all 13321
imp 13322 3601
imp 13323 89
imp 13324 89
imp 303 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 3143
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 13338 13295
imp 13339 89
imp 13340 89
imp 3621 13341
imp 13342 89
imp 13343 89
imp 13319 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13240 13349
imp 13308 287
imp 13351 89
imp 13350 13352
imp 13353 89
imp 13354 89
imp 5244 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13245 287
imp 1688 13263
all 13362
all 13363
imp 13364 1708
imp 13365 89
imp 13366 89
imp 303 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 3143
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 13380 13295
imp 13381 89
imp 13382 89
imp 3524 13383
imp 13384 89
imp 13385 89
imp 13361 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13240 13391
imp 13308 1337
imp 13393 89
imp 13392 13394
imp 13395 89
imp 13396 89
imp 3612 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 10905 206
imp 1087 10923
all 13404
all 13405
imp 13406 1163
imp 13407 89
imp 13408 89
imp 303 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
= 4842 7018
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 4841 13422
imp 13423 89
imp 13424 89
imp 13417 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 4479 13430
imp 10946 13431
imp 13432 89
imp 4519 13433
imp 13434 89
imp 13435 89
imp 13403 13436
imp 13437 89
imp 13438 5361
imp 13402 13439
imp 13360 13440
imp 13318 13441
imp 5093 13442
all 13443
all 13444
all 13445
all 13446
all 13447
all 13448
imp 13229 13449
spec 13450 476 5376
all 12269
imp 13452 89
= 2781 12266
imp 13454 89
all 13455
imp 13456 89
* 5794 324
= 4842 13458
imp 13459 89
all 13460
imp 13461 89
+ 13458 1
= 13463 5
imp 13464 89
all 13465
imp 13466 89
= 4842 5
imp 13468 89
all 13469
imp 13470 89
imp 13467 13471
imp 13462 13472
= 8238 17
imp 13474 89
all 13475
imp 13476 89
= 8238 5
imp 13478 89
all 13479
imp 13480 89
imp 123 13481
imp 13477 13482
all 13483
* 2793 476
spec 140 577 5376
spec 13484 13485 13486
spec 13473 2801 13487
* 51 304
s 13489
+ 13490 1
= 13491 12266
imp 13492 89
all 13493
imp 13494 89
= 2781 13490
imp 13496 89
all 13497
imp 13498 89
* 51 324
s 13500
= 4842 13501
imp 13502 89
all 13503
imp 13504 89
+ 13501 1
= 13506 5
imp 13507 89
all 13508
imp 13509 89
imp 13510 13471
imp 13505 13511
* 51 476
s 13513
spec 13484 13514 13486
spec 13512 13485 13515
= 577 13514
= 1692 1
imp 13518 13471
spec 125 577 5376
spec 13519 13514 13520
+ 51 476
= 1 13490
= 13490 1
+ 476 51
= 2406 12222
spec 15 476 5376
spec 13526 51 13527
+ 304 51
= 1 13529
= 13529 1
+ 476 0
s 13532
+ 304 0
s 13534
= 13535 208
add0 476
law 13537
refl 13533
law 13539
subst 13536 13532 476 13538 13540
addS 476 0
law 13542
subst 13531 13533 577 13541 13543
refl 13525
law 13545
subst 13530 13525 577 13544 13546
= 13490 208
spec 56 476 5376
refl 13514
law 13550
subst 13548 13513 476 13549 13551
subst 13524 577 13525 13547 13552
subst 13524 13525 13522 13528 13553
subst 13523 13514 13522 13554 13551
subst 13518 13525 13522 13528 13547
subst 13518 13522 13514 13555 13556
mp 13517 13521 13557
mp 13499 13516 13558
= 12267 12266
imp 13560 89
all 13561
imp 13562 89
= 13506 13458
imp 13564 89
all 13565
imp 13566 89
imp 13467 13510
imp 13567 13568
* 51 503
s 13570
+ 13571 1
= 13572 17
imp 13573 89
all 13574
imp 13575 89
= 13572 5
imp 13577 89
all 13578
imp 13579 89
imp 123 13580
imp 13576 13581
all 13582
spec 140 13514 5376
spec 13583 13485 13584
spec 13569 13485 13585
= 2406 304
imp 13587 89
all 13588
imp 13589 89
= 13506 12283
imp 13591 89
all 13592
imp 13593 89
imp 12486 13594
imp 12631 13595
imp 6694 13596
* 51 17
s 13598
+ 13599 1
= 13600 12353
imp 13601 89
all 13602
imp 13603 89
imp 123 13604
imp 672 13605
imp 6875 13606
all 13607
= 13600 163
imp 13609 89
all 13610
imp 13611 89
imp 123 13612
imp 672 13613
imp 389 13614
all 13615
all 13616
spec 1266 51 5376
spec 13617 2793 13618
spec 13608 476 13619
spec 13597 476 13620
mp 6495 5376 5376
intro 13622
intro 13623
mp 6642 5376 13624
intro 13625
dne 13626
mp 6495 13621 13627
= 0 476
imp 13629 89
= 2 304
imp 13631 89
all 13632
imp 13633 89
imp 7357 676
imp 112 13635
spec 225 0 5376
spec 13636 476 13637
spec 112 476 5376
mp 13634 13638 13639
refl 0
law 13641
subst 206 0 476 5376 13642
mp 4486 5376 13643
intro 13644
mp 13630 13640 13645
mp 4479 13628 13646
spec 107 476 5376
mp 13590 13647 13648
mp 13495 13586 13649
= 13485 13485
= 12266 1
imp 13652 13467
spec 125 13485 5376
spec 13653 13485 13654
refl 13485
law 13656
mp 13651 13655 13657
mp 13563 13650 13658
mp 13495 13559 13659
mp 13457 13488 13660
all 12286
imp 13662 89
imp 12295 13663
= 1955 6374
imp 13665 89
imp 836 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 672 13671
imp 13672 89
imp 2166 13673
imp 13674 89
all 13666
imp 13676 89
imp 13675 13677
all 13678
spec 4437 2801 5376
spec 13679 2793 13680
spec 13664 476 13681
mp 12278 13682 5376
mp 13453 13661 13683
mp 13225 5376 13684
intro 13685
refl 476
law 13687
subst 2397 476 0 5376 13688
= 6449 2830
imp 13690 89
all 13691
imp 13692 89
= 6644 5
imp 13694 89
all 13695
imp 13696 89
imp 13697 676
imp 10324 13698
imp 123 676
imp 672 13700
all 13701
spec 140 51 5376
spec 13702 2793 13703
spec 13699 2801 13704
= 663 246
imp 13706 89
all 13707
imp 13708 89
imp 251 676
imp 13709 13710
spec 13702 246 13703
spec 13711 2793 13712
= 2 51
imp 13714 89
all 13715
imp 13716 89
imp 112 667
spec 190 0 5376
spec 13718 51 13719
spec 112 51 5376
mp 13717 13720 13721
mp 13709 13713 13722
mp 6495 13723 13627
mp 10124 13705 13724
mp 13693 13725 5376
subst 13229 0 476 13689 13726
mp 13225 5376 13727
intro 13728
mp 6609 13686 13729
intro 13730
dne 13731
mp 13225 13451 13732
spec 13221 142 13733
spec 12998 127 13734
spec 12948 350 13735
spec 12893 17 13736
spec 12799 5 13737
spec 12665 1 13738
imp 7088 287
* 6374 142
+ 13741 1
= 13742 2413
imp 13743 89
imp 12265 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 10124 13749
imp 13750 89
imp 13740 13751
imp 13752 89
imp 7088 1821
+ 7048 1
= 13755 2801
imp 13756 89
imp 12265 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 10124 13762
imp 13763 89
imp 13754 13764
imp 13765 89
+ 2801 2413
s 13767
= 5972 13768
imp 13769 89
all 13770
imp 13771 89
s 2927
= 6063 13773
imp 13774 89
all 13775
imp 13776 89
imp 10319 2404
* 5794 476
+ 13779 1
= 13780 2830
imp 13781 89
imp 12282 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 10324 13787
imp 13788 89
imp 13778 13789
imp 13790 89
imp 10319 1821
* 5794 350
+ 13793 1
= 13794 2801
imp 13795 89
imp 12282 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 10324 13801
imp 13802 89
imp 13792 13803
imp 13804 89
= 8 2914
imp 13806 89
all 13807
imp 13808 89
imp 12295 13809
imp 13805 13810
imp 13791 13811
imp 13777 13812
imp 10324 13813
+ 2793 2830
s 13815
= 6449 13816
imp 13817 89
all 13818
imp 13819 89
imp 10577 4486
* 5888 304
+ 13822 1
= 13823 2793
imp 13824 89
imp 12352 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 10582 13830
imp 13831 89
imp 13821 13832
imp 13833 89
imp 10577 285
* 5888 17
+ 13836 1
= 13837 2830
imp 13838 89
imp 12352 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 10582 13844
imp 13845 89
imp 13835 13846
imp 13847 89
= 12354 6374
imp 13849 89
imp 12352 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 10582 13855
imp 13856 89
imp 10578 13857
imp 13858 89
+ 304 17
s 13860
= 8 13861
imp 13862 89
all 13863
imp 13864 89
imp 13859 13865
imp 13848 13866
imp 13834 13867
imp 13820 13868
imp 10582 13869
all 13870
+ 6374 2793
s 13872
= 6644 13873
imp 13874 89
all 13875
imp 13876 89
imp 10834 1337
= 7 6072
imp 13879 89
all 13880
imp 13881 89
* 5978 127
+ 13883 1
= 13884 6374
imp 13885 89
imp 13882 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 10839 13891
imp 13892 89
imp 13878 13893
imp 13894 89
imp 10834 285
* 5978 17
+ 13897 1
= 13898 2793
imp 13899 89
imp 13882 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 10839 13905
imp 13906 89
imp 13896 13907
imp 13908 89
* 5978 5
+ 13910 1
= 13911 5794
imp 13912 89
imp 13882 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 10839 13918
imp 13919 89
imp 10835 13920
imp 13921 89
imp 13922 4537
imp 13909 13923
imp 13895 13924
imp 13877 13925
imp 10839 13926
all 13927
all 13928
= 663 6072
imp 13930 89
all 13931
imp 13932 89
+ 5794 142
s 13934
= 6825 13935
imp 13936 89
all 13937
imp 13938 89
= 5978 0
imp 13940 1337
= 7 6456
imp 13942 89
all 13943
imp 13944 89
* 6072 127
+ 13946 1
= 13947 5794
imp 13948 89
imp 13945 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13933 13954
imp 13955 89
imp 13941 13956
imp 13957 89
imp 13940 285
* 6072 17
+ 13960 1
= 13961 142
imp 13962 89
imp 13945 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13933 13968
imp 13969 89
imp 13959 13970
imp 13971 89
imp 13940 206
* 6072 5
+ 13974 1
= 13975 5888
imp 13976 89
imp 13945 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13933 13982
imp 13983 89
imp 13973 13984
imp 13985 89
imp 13986 4537
imp 13972 13987
imp 13958 13988
imp 13939 13989
imp 13933 13990
all 13991
all 13992
all 13993
= 663 6456
imp 13995 89
all 13996
imp 13997 89
= 7008 4481
imp 13999 89
all 14000
imp 14001 89
= 6072 0
imp 14003 1337
= 7 6652
imp 14005 89
all 14006
imp 14007 89
* 6456 127
+ 14009 1
= 14010 350
imp 14011 89
imp 14008 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 13998 14017
imp 14018 89
imp 14004 14019
imp 14020 89
imp 14003 285
* 6456 17
+ 14023 1
= 14024 142
imp 14025 89
imp 14008 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 13998 14031
imp 14032 89
imp 14022 14033
imp 14034 89
imp 14003 206
* 6456 5
+ 14037 1
= 14038 5978
imp 14039 89
imp 14008 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 13998 14045
imp 14046 89
imp 14036 14047
imp 14048 89
imp 14049 4537
imp 14035 14050
imp 14021 14051
imp 14002 14052
imp 13998 14053
all 14054
all 14055
all 14056
all 14057
= 663 6652
imp 14059 89
all 14060
imp 14061 89
= 6456 0
imp 14063 1337
= 7 6833
imp 14065 89
all 14066
imp 14067 89
* 6652 127
+ 14069 1
= 14070 350
imp 14071 89
imp 14068 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14062 14077
imp 14078 89
imp 14064 14079
imp 14080 89
imp 14063 285
* 6652 17
+ 14083 1
= 14084 142
imp 14085 89
imp 14068 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14062 14091
imp 14092 89
imp 14082 14093
imp 14094 89
imp 14063 206
* 6652 5
+ 14097 1
= 14098 476
imp 14099 89
imp 14068 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14062 14105
imp 14106 89
imp 14096 14107
imp 14108 89
imp 14109 4537
imp 14095 14110
imp 14081 14111
imp 4485 14112
imp 14062 14113
all 14114
all 14115
all 14116
all 14117
all 14118
spec 4548 2793 5376
spec 14119 2801 14120
spec 14058 2413 14121
spec 13994 478 14122
spec 13929 142 14123
spec 13871 127 14124
spec 13814 476 14125
mp 10124 14126 13724
mp 13772 14127 5376
mp 13766 14128 5376
mp 13753 14129 5376
mp 12278 14130 5376
mp 12474 13739 14131
mp 12110 14132 5376
mp 12570 14133 5376
mp 12528 14134 5376
mp 12030 14135 5376
mp 12478 12523 14136
mp 12474 14137 14131
mp 12440 12470 14138
= 12467 12005
= 12431 1
imp 14141 12450
spec 125 12467 5376
spec 14142 12005 14143
+ 11197 324
= 12431 14145
+ 17 142
imp 6829 6372
imp 285 6372
imp 6528 6849
all 14150
all 14151
imp 14152 6548
imp 14153 89
imp 14154 89
imp 303 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14163 3143
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 14168 9793
imp 14169 89
imp 14170 89
imp 14149 14171
imp 14172 89
imp 14173 89
imp 14148 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 6824 14179
imp 6898 6370
imp 14181 89
imp 14180 14182
imp 14183 89
imp 14184 89
imp 9518 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 7012 6523
imp 8638 7033
all 14192
all 14193
imp 14194 9507
imp 14195 89
imp 14196 89
imp 303 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 3143
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 10018
imp 14211 89
imp 14212 89
imp 12112 14213
imp 14214 89
imp 14215 89
imp 14191 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 7007 14221
imp 7082 6372
imp 14223 89
imp 14222 14224
imp 14225 89
imp 14226 89
imp 9559 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 5244 12216
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
+ 1 350
= 532 14238
imp 14237 14239
imp 14232 14240
imp 9769 10312
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 5127 12250
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
+ 1 476
= 5 14252
imp 14251 14253
imp 14246 14254
all 14255
= 12284 2830
imp 14257 89
imp 12282 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 10324 14263
imp 14264 89
imp 10320 14265
imp 14266 89
imp 9994 10570
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 14272 12343
all 14273
all 14274
imp 14267 14275
imp 6824 14276
spec 12419 2413 12420
spec 14277 142 14278
mp 6643 14279 5376
mp 13766 14280 5376
spec 14256 503 14281
spec 14241 17 14282
mp 14190 14283 5376
mp 12570 14284 5376
refl 503
law 14286
subst 11309 503 14147 14285 14287
+ 127 350
+ 14289 1
+ 14290 324
= 12431 14291
imp 6829 6370
imp 6378 6849
all 14294
all 14295
imp 14296 6398
imp 14297 89
imp 14298 89
imp 303 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 3143
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 9793
imp 14313 89
imp 14314 89
imp 12805 14315
imp 14316 89
imp 14317 89
imp 14293 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 6824 14323
imp 6898 6433
imp 14325 89
imp 14324 14326
imp 14327 89
imp 14328 89
imp 8191 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 7012 6372
imp 6528 7033
all 14336
all 14337
imp 14338 6548
imp 14339 89
imp 14340 89
imp 303 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 14349 3143
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14354 10018
imp 14355 89
imp 14356 89
imp 14149 14357
imp 14358 89
imp 14359 89
imp 14335 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 7007 14365
imp 7082 6370
imp 14367 89
imp 14366 14368
imp 14369 89
imp 14370 89
imp 9518 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 3612 12216
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
+ 1 142
= 503 14382
imp 14381 14383
imp 14376 14384
imp 9559 10312
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 5244 12250
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
= 5 14238
imp 14395 14396
imp 14390 14397
all 14398
= 12284 2801
imp 14400 89
imp 12282 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 10324 14406
imp 14407 89
imp 10320 14408
imp 14409 89
imp 9769 10570
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 12343
all 14416
all 14417
imp 14410 14418
imp 6824 14419
spec 12419 478 12420
spec 14420 127 14421
mp 6643 14422 5376
mp 13753 14423 5376
spec 14399 324 14424
spec 14385 5 14425
mp 14334 14426 5376
mp 12528 14427 5376
refl 324
law 14429
subst 5136 324 6262 14428 14430
+ 14289 14147
+ 14432 1
= 12431 14433
= 1 324
imp 6453 6767
imp 6723 6767
imp 2967 6472
all 14438
all 14439
imp 14440 7690
imp 14441 89
imp 14442 89
imp 303 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
= 7574 5795
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
imp 9707 14456
imp 14457 89
imp 14458 89
imp 14451 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 9689 14464
imp 6495 14465
imp 14466 89
imp 14437 14467
imp 14468 89
imp 14469 89
imp 14436 14470
imp 14471 89
= 6644 2793
imp 14473 89
all 14474
imp 14475 89
imp 10319 6767
= 13463 2793
imp 14478 89
imp 12282 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 10324 14484
imp 14485 89
imp 14477 14486
imp 14487 89
imp 6648 6948
imp 6904 6948
imp 2834 6668
all 14491
all 14492
imp 14493 9374
imp 14494 89
imp 14495 89
imp 303 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
= 9931 5889
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 9930 14509
imp 14510 89
imp 14511 89
imp 14504 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 9912 14517
imp 6694 14518
imp 14519 89
imp 14490 14520
imp 14521 89
imp 14522 89
imp 14489 14523
imp 14524 89
= 324 4175
imp 12656 14526
imp 14525 14527
imp 14488 14528
imp 14476 14529
imp 6694 14530
= 6825 6374
imp 14532 89
all 14533
imp 14534 89
imp 10577 6948
* 5888 503
+ 14537 1
= 14538 6374
imp 14539 89
imp 12352 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 10582 14545
imp 14546 89
imp 14536 14547
imp 14548 89
imp 7088 285
= 10143 5979
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 10142 14555
imp 14556 89
imp 14557 89
imp 6963 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 10124 14563
imp 6875 14564
imp 14565 89
imp 14550 14566
imp 14567 89
imp 14568 89
imp 6947 14569
imp 14570 89
imp 12789 4176
imp 14571 14572
imp 14549 14573
imp 14535 14574
imp 6875 14575
all 14576
= 7008 5794
imp 14578 89
all 14579
imp 14580 89
= 13884 5794
imp 14582 89
imp 13882 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 10839 14588
imp 14589 89
imp 13878 14590
imp 14591 89
imp 10319 285
= 10343 6073
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 10342 14598
imp 14599 89
imp 14600 89
imp 7145 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 10324 14606
imp 7059 14607
imp 14608 89
imp 14593 14609
imp 14610 89
imp 14611 89
imp 7131 14612
imp 14613 89
= 541 6073
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 789 14619
imp 14620 89
imp 14621 89
imp 10596 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 906 14627
imp 7059 14628
imp 14629 89
imp 4401 14630
imp 14631 89
imp 14632 89
imp 10576 14633
imp 14634 89
imp 14635 4176
imp 14614 14636
imp 14592 14637
imp 14581 14638
imp 7059 14639
all 14640
all 14641
= 7189 142
imp 14643 89
all 14644
imp 14645 89
= 13947 142
imp 14647 89
imp 13945 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 13933 14653
imp 14654 89
imp 13941 14655
imp 14656 89
= 502 6457
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 4576 14662
imp 14663 89
imp 14664 89
imp 7314 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 785 14670
imp 7234 14671
imp 14672 89
imp 288 14673
imp 14674 89
imp 14675 89
imp 7300 14676
imp 14677 89
= 541 6457
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 789 14683
imp 14684 89
imp 14685 89
imp 10853 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 906 14691
imp 7234 14692
imp 14693 89
imp 4401 14694
imp 14695 89
imp 14696 89
imp 10833 14697
imp 14698 89
imp 14699 4176
imp 14678 14700
imp 14657 14701
imp 14646 14702
imp 7234 14703
all 14704
all 14705
all 14706
spec 5032 2793 5376
spec 14707 2801 14708
spec 14642 476 14709
spec 14577 304 14710
spec 14531 1 14711
mp 6495 14712 13627
mp 13693 14713 5376
mp 12278 14714 5376
mp 14472 14715 5376
mp 12030 14716 5376
refl 304
law 14718
subst 14435 304 4175 14717 14719
+ 127 142
+ 17 14721
+ 5 14722
+ 1 14723
+ 51 14724
+ 14147 6262
+ 14726 4175
+ 5 51
+ 14432 14728
= 1 14729
= 14729 1
+ 14723 663
+ 142 350
+ 127 14733
+ 17 14734
+ 51 5
+ 14735 14736
= 14737 1
+ 1 14722
+ 51 14739
+ 5 14740
+ 5 14734
+ 51 14742
+ 17 14743
= 14744 1
+ 5 14739
+ 51 14746
+ 17 14742
+ 51 14748
= 14749 663
+ 5 128
= 6316 14751
all 14752
spec 34 5 5376
spec 14753 1 14754
spec 32 14722 14755
refl 14747
law 14757
subst 14750 14746 14724 14756 14758
+ 17 663
+ 51 25
= 14760 14761
spec 14753 51 14754
spec 14762 14739 14763
subst 14745 14747 14725 14759 14764
+ 14722 663
+ 5 14766
+ 14734 14736
+ 17 14768
= 14769 25
= 14768 1
+ 1 14721
+ 51 14772
+ 17 14773
+ 5 14733
+ 51 14775
+ 127 14776
= 14777 1
+ 17 14772
+ 51 14779
+ 127 14775
+ 51 14781
= 14782 663
+ 142 8
+ 5 143
= 14784 14785
all 14786
spec 34 17 5376
spec 14787 1 14788
spec 14752 14721 14789
refl 14780
law 14791
subst 14783 14779 14739 14790 14792
+ 127 663
+ 51 128
= 14794 14795
spec 14787 51 14788
spec 14796 14772 14797
subst 14778 14780 14740 14793 14798
+ 14721 663
+ 17 14800
+ 14733 14736
+ 127 14802
= 14803 128
= 14802 1
+ 51 14382
+ 127 14806
+ 5 350
+ 51 14808
+ 142 14809
= 14810 1
+ 127 14382
+ 51 14812
+ 142 14808
+ 51 14814
= 14815 663
+ 350 8
+ 5 1740
= 14817 14818
all 14819
spec 34 127 5376
spec 14820 1 14821
spec 14786 142 14822
refl 14813
law 14824
subst 14816 14812 14772 14823 14825
+ 142 663
+ 51 143
= 14827 14828
spec 14820 51 14821
spec 14829 14382 14830
subst 14811 14813 14773 14826 14831
+ 127 14827
+ 350 14736
+ 142 14834
= 14835 143
= 14834 1
+ 51 888
= 14838 663
= 1740 14238
spec 15 142 5376
spec 14840 1 14841
refl 14828
law 14843
subst 14839 143 14382 14842 14844
+ 350 663
+ 51 1740
= 14846 14847
+ 476 8
+ 5 1815
= 14849 14850
all 14851
spec 34 142 5376
spec 14852 51 14853
spec 14848 1 14854
subst 14837 14828 14806 14845 14855
refl 14833
law 14857
subst 14836 14827 14806 14856 14858
+ 14733 1
+ 142 1740
= 14860 14861
+ 888 1
= 14863 14817
all 14864
spec 23 127 5376
spec 14865 142 14866
spec 14862 663 14867
subst 14805 14833 14807 14859 14868
subst 14805 14807 14773 14832 14869
refl 14801
law 14871
subst 14804 14800 14773 14870 14872
+ 14734 1
+ 127 14860
= 14874 14875
+ 142 5
+ 14877 1
= 14878 14784
all 14879
spec 23 17 5376
spec 14880 14721 14881
spec 14876 663 14882
subst 14771 14801 14774 14873 14883
subst 14771 14774 14740 14799 14884
refl 14767
law 14886
subst 14770 14766 14740 14885 14887
+ 14735 1
+ 17 14874
= 14889 14890
spec 6318 14722 6319
spec 14891 663 14892
subst 14738 14767 14741 14888 14893
subst 14738 14741 14725 14765 14894
+ 14723 4175
+ 14735 14728
= 14897 14889
spec 15 1 5376
spec 14 51 14899
refl 14896
law 14901
subst 14898 4175 663 14900 14902
+ 1 14728
= 14729 14904
= 14432 1
+ 5 14721
+ 17 14907
+ 127 25
= 14909 11223
spec 14787 5 14788
spec 14910 14721 14911
+ 142 6262
+ 17 14913
+ 350 14147
+ 127 14915
= 14916 128
= 14915 1
+ 5 6225
+ 17 4480
= 14920 25
spec 14840 127 14841
refl 14919
law 14923
subst 14921 6225 14721 14922 14924
+ 350 25
+ 17 1740
= 14926 14927
spec 14852 5 14853
spec 14928 127 14929
subst 14918 14919 14907 14925 14930
refl 14914
law 14932
subst 14917 14913 14907 14931 14933
+ 127 1740
= 14290 14935
spec 14880 142 14881
spec 14936 6262 14937
subst 14906 14914 14908 14934 14938
subst 14906 14908 14723 14912 14939
refl 14727
law 14941
subst 14905 14726 14723 14940 14942
subst 14731 14896 14732 14903 14943
subst 14731 14732 14725 14895 14944
subst 14730 14727 14725 14945 14942
+ 1 6272
+ 51 14721
+ 14947 14948
+ 5 6274
+ 51 14733
+ 14950 14951
= 14952 1
+ 51 14723
+ 1 14954
+ 5 663
+ 51 8
= 14956 14957
spec 34 1 5376
spec 33 51 14959
spec 14958 14723 14960
+ 6272 14948
+ 1 14962
+ 6274 14951
+ 5 14964
= 14965 8
= 14964 1
+ 51 14722
+ 5 14968
spec 14762 14722 14763
+ 17 14948
+ 5 14971
+ 127 14951
+ 17 14973
= 14974 25
spec 14796 14721 14797
refl 14972
law 14977
subst 14975 14971 14968 14976 14978
spec 11224 14948 11225
subst 14967 14972 14969 14979 14980
subst 14967 14969 14954 14970 14981
refl 14963
law 14983
subst 14966 14962 14954 14982 14984
+ 14950 1
+ 5 11222
= 14986 14987
spec 23 1 5376
spec 22 6272 14989
spec 14988 14948 14990
subst 14953 14963 14955 14985 14991
subst 14953 14955 14725 14961 14992
+ 14947 12466
+ 14950 4481
= 14995 14986
= 4481 1
+ 14721 51
+ 14733 51
= 14999 1
+ 51 142
+ 127 15001
spec 14829 142 14830
+ 142 51
+ 127 15004
+ 350 51
+ 142 15006
= 15007 143
spec 14840 51 14841
refl 15005
law 15010
subst 15008 15004 15001 15009 15011
spec 14862 51 14867
subst 15000 15005 15002 15012 15013
subst 15000 15002 14948 15003 15014
s 14721
= 1 14999
+ 14721 0
s 15018
+ 14733 0
s 15020
= 15021 208
add0 14721
law 15023
refl 15019
law 15025
subst 15022 15018 14721 15024 15026
addS 14721 0
law 15028
subst 15000 15019 15016 15027 15029
refl 14998
law 15031
subst 15017 14998 15016 15030 15032
= 4481 208
refl 12466
law 15035
subst 15034 6225 14721 14922 15036
subst 14997 15016 14998 15033 15037
subst 14997 14998 14948 15015 15038
refl 14994
law 15040
subst 14996 12466 14948 15039 15041
+ 1 4481
= 12431 15043
= 5357 1
+ 6272 1
+ 6274 5
= 15047 1
+ 5 42
spec 32 17 14755
+ 17 150
= 15051 25
spec 6301 1 6302
refl 31
law 15054
subst 15052 25 42 15053 15055
spec 11224 1 11225
subst 15048 31 15049 15056 15057
subst 15048 15049 14947 15050 15058
= 5357 13
refl 19
law 15061
subst 15060 18 6272 6303 15062
subst 15045 15046 14947 15059 15063
refl 12467
law 15065
subst 15044 19 14947 15064 15066
subst 14141 14994 14949 15042 15067
subst 14141 14949 14725 14993 15068
subst 14141 14725 14727 14946 15069
subst 14434 4175 304 14720 15070
subst 14292 6262 324 14431 15071
subst 14146 14147 503 14288 15072
mp 14140 14144 15073
mp 12436 14139 15074
mp 12069 12430 15075
mp 12063 5376 15076
intro 15077
gen 15078
mp 12032 12058 15079
intro 15080
dne 15081
mp 12009 5376 15082
intro 15083
gen 15084
mp 12003 12004 15085
intro 15086
dne 15087
mp 11976 5376 15088
intro 15089
gen 15090
mp 11961 11971 15091
intro 15092
dne 15093
mp 11934 5376 15094
intro 15095
gen 15096
mp 11928 11929 15097
intro 15098
dne 15099
mp 11908 5376 15100
intro 15101
gen 15102
mp 11887 11903 15103
intro 15104
dne 15105
intro 15106
= 9277 5
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15112 12768
spec 3182 324 5376
spec 15113 532 15114
mp 11868 15115 5376
mp 11872 15107 15116
mp 11863 5376 15117
intro 15118
= 8 11904
imp 15120 89
all 15121
imp 15122 89
= 476 1
= 42 0
imp 2723 11849
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 5976 1337
imp 573 5994
all 15132
all 15133
imp 15134 593
imp 15135 89
imp 15136 89
imp 303 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 3143
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 2586 6023
imp 6017 15151
imp 15152 89
imp 15150 15153
imp 15154 89
imp 15155 89
imp 3130 15156
imp 15157 89
imp 15158 89
imp 15131 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 5971 15164
imp 6039 285
imp 15166 89
imp 15165 15167
imp 15168 89
imp 15169 89
imp 2723 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 206
spec 5088 532 5376
spec 15176 1 15177
imp 5976 287
imp 1688 5994
all 15180
all 15181
imp 15182 1708
imp 15183 89
imp 15184 89
imp 303 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 3143
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 15198 15153
imp 15199 89
imp 15200 89
imp 3524 15201
imp 15202 89
imp 15203 89
imp 15179 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 5971 15209
imp 6039 1337
imp 15211 89
imp 15210 15212
imp 15213 89
imp 15214 89
imp 1174 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 6370 429
= 7 2413
imp 15222 89
all 15223
imp 15224 89
* 478 0
+ 15226 1
= 15227 503
imp 15228 89
imp 15225 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 7355 15234
imp 15235 89
imp 15221 15236
imp 15237 89
imp 6370 285
* 478 17
+ 15240 1
= 15241 503
imp 15242 89
imp 15225 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 7355 15248
imp 15249 89
imp 15239 15250
imp 15251 89
imp 6372 1337
* 2413 127
+ 15254 1
= 15255 532
imp 15256 89
imp 9205 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 8129 15262
imp 15263 89
imp 15253 15264
imp 15265 89
= 11874 532
imp 15267 89
imp 9205 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 8129 15273
imp 15274 89
imp 11873 15275
imp 15276 89
imp 15277 2195
imp 15266 15278
imp 6523 285
+ 8884 1
= 15281 478
imp 15282 89
imp 11913 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 9358 15288
imp 15289 89
imp 15280 15290
imp 15291 89
= 11915 478
imp 15293 89
imp 11913 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 9358 15299
imp 15300 89
imp 11909 15301
imp 15302 89
imp 15303 119
imp 15292 15304
all 15305
= 2149 2413
imp 15307 89
imp 2148 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 906 15313
imp 15314 89
imp 1338 15315
imp 15316 89
= 4402 2413
imp 15318 89
imp 2148 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 906 15324
imp 15325 89
imp 4401 15326
imp 15327 89
imp 15328 119
imp 15317 15329
all 15330
all 15331
spec 4706 324 5376
spec 15332 532 15333
spec 15306 5 15334
spec 15279 0 15335
mp 15252 15336 5376
* 532 0
+ 15338 324
= 15339 324
imp 15340 89
imp 11867 15341
imp 15342 89
imp 6372 429
* 2413 0
+ 15345 1
= 15346 532
imp 15347 89
imp 9205 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 8129 15353
imp 15354 89
imp 15344 15355
imp 15356 89
imp 15231 15357
imp 15270 15292
all 15359
= 1955 478
imp 15361 89
imp 836 15362
imp 15363 89
imp 15364 15317
all 15365
all 15366
spec 2164 324 5376
spec 15367 532 15368
spec 15360 0 15369
spec 15358 324 15370
mp 11867 5376 5376
+ 15226 503
= 15373 1
+ 0 324
spec 3 324 5376
= 15373 11197
mul0 532
law 15378
refl 15339
law 15380
subst 15377 15338 0 15379 15381
subst 15374 15375 324 15376 15382
mp 15340 15372 15383
intro 15384
mp 15343 15371 15385
mp 15238 15337 15386
subst 15220 5 0 15387 5376
mp 15130 15178 15388
refl 1
law 15390
subst 258 1 0 15389 15391
= 2 0
subst 274 5 0 15387 5462
add0 0
law 15395
subst 15393 0 5 15394 15396
subst 15125 0 1 15392 15397
imp 5886 6767
imp 2967 5904
all 15400
all 15401
imp 15402 7690
imp 15403 89
imp 15404 89
imp 303 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 3143
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 11832
imp 15419 89
imp 15420 89
imp 9771 15421
imp 15422 89
imp 15423 89
imp 15399 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 5881 15429
imp 5949 4486
imp 15431 89
imp 15430 15432
imp 15433 89
imp 15434 89
imp 9641 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 9385 3143
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15445 15153
imp 15446 89
imp 15447 89
imp 9996 15448
imp 15449 89
imp 15450 89
imp 9353 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 5971 15456
imp 6039 6767
imp 15458 89
imp 15457 15459
imp 15460 89
imp 15461 89
imp 9881 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 604 15170
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
= 476 42
imp 15472 15473
imp 15467 15474
imp 7738 3143
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 2586 6121
imp 6114 15481
imp 15482 89
imp 15480 15483
imp 15484 89
imp 15485 89
imp 3524 15486
imp 15487 89
imp 15488 89
imp 7723 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 6062 15494
imp 15495 7760
imp 15496 89
imp 15497 89
imp 10093 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 6345 3143
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 15508 15483
imp 15509 89
imp 15510 89
imp 3130 15511
imp 15512 89
imp 15513 89
imp 6331 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 6062 15519
imp 15520 6367
imp 15521 89
imp 15522 89
imp 3515 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 4104
imp 15503 15529
all 15530
imp 8191 9447
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 11959 4393
imp 15536 15537
all 15538
all 15539
imp 15277 15540
imp 5881 15541
= 11915 17
imp 15543 89
imp 11913 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 9358 15549
imp 15550 89
imp 11909 15551
imp 15552 89
imp 6682 3143
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 15558 9568
imp 15559 89
imp 15560 89
imp 3524 15561
imp 15562 89
imp 15563 89
imp 6649 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 6643 15569
imp 15570 6719
imp 15571 89
imp 15572 89
imp 3515 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 12001 4393
imp 15578 15579
all 15580
all 15581
imp 15553 15582
imp 5971 15583
all 15584
spec 4431 532 5376
spec 15585 324 15586
spec 15542 5 15587
mp 5787 15588 5376
mp 15252 15589 5376
spec 15531 350 15590
spec 15475 1 15591
mp 15440 15592 5376
mp 11854 15593 5376
subst 15124 13 0 15398 15594
subst 2679 350 0 15595 8198
spec 112 11805 5376
subst 15123 0 350 15596 15597
mp 11863 5376 15598
intro 15599
mp 11868 15119 15600
intro 15601
dne 15602
mp 11863 5376 15603
intro 15604
gen 15605
mp 11856 11858 15606
intro 15607
dne 15608
mp 11809 5376 15609
intro 15610
gen 15611
mp 11788 11804 15612
intro 15613
dne 15614
intro 15615
intro 15616
intro 15617
intro 15618
intro 15619
gen 15620
gen 15621
gen 15622
gen 15623
gen 15624
gen 15625
intro 15626
imp 5886 2404
imp 482 5904
all 15629
all 15630
imp 15631 5181
imp 15632 89
imp 15633 89
imp 303 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 3143
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 11832
imp 15648 89
imp 15649 89
imp 5149 15650
imp 15651 89
imp 15652 89
imp 15628 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 5881 15658
imp 5949 1821
imp 15660 89
imp 15659 15661
imp 15662 89
imp 15663 89
imp 5127 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 5886 1821
imp 536 5904
all 15671
all 15672
imp 15673 3601
imp 15674 89
imp 15675 89
imp 303 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 3143
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 15689 11832
imp 15690 89
imp 15691 89
imp 3621 15692
imp 15693 89
imp 15694 89
imp 15670 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
imp 5881 15700
imp 5949 287
imp 15702 89
imp 15701 15703
imp 15704 89
imp 15705 89
imp 5244 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 5886 287
imp 1688 5904
all 15713
all 15714
imp 15715 1708
imp 15716 89
imp 15717 89
imp 303 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 3143
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
imp 15731 11832
imp 15732 89
imp 15733 89
imp 3524 15734
imp 15735 89
imp 15736 89
imp 15712 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 5881 15742
imp 5949 1337
imp 15744 89
imp 15743 15745
imp 15746 89
imp 15747 89
imp 3612 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 11319 206
imp 1087 11335
all 15755
all 15756
imp 15757 1163
imp 15758 89
imp 15759 89
imp 303 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
= 4842 2414
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
imp 4841 15773
imp 15774 89
imp 15775 89
imp 15768 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 4479 15781
imp 5776 15782
imp 15783 89
imp 4519 15784
imp 15785 89
imp 15786 89
imp 15754 15787
imp 15788 89
imp 15789 5361
imp 15753 15790
imp 15711 15791
imp 15669 15792
imp 5093 15793
all 15794
all 15795
all 15796
all 15797
all 15798
all 15799
imp 2148 15800
spec 15801 1 5376
imp 136 201
imp 1142 15803
spec 11753 5 11754
spec 15804 17 15805
mp 425 15806 5376
= 349 6
imp 15808 89
all 15809
imp 15810 89
imp 15811 136
spec 698 5 5376
spec 15812 17 15813
mp 991 15814 5376
mp 474 15807 15815
mp 836 15802 15816
intro 15817
gen 15818
mp 11727 15627 15819
intro 15820
gen 15821
intro 15822
gen 15823
mp 11736 11764 15824
mp 11540 11733 15825
intro 15826
gen 15827
mp 5375 11304 15828
intro 15829
imp 5049 1337
imp 3141 5052
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 5058 1386
imp 1379 15837
imp 15838 89
imp 15836 15839
imp 15840 89
imp 15841 89
imp 15831 15842
imp 15843 89
imp 15844 89
imp 3129 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 2380 15850
imp 15851 3166
imp 15852 89
imp 1676 5052
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 5058 1684
imp 1646 15859
imp 15860 89
imp 15858 15861
imp 15862 89
imp 15863 89
imp 5050 15864
imp 15865 89
imp 15866 89
imp 3433 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 3522 15872
imp 15873 3756
imp 15874 89
imp 15875 206
spec 5080 17 5376
spec 15876 5 15877
= 541 290
imp 15879 89
all 15880
imp 15881 89
+ 295 142
= 17 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15882 15888
imp 15889 89
imp 15890 89
imp 650 15891
imp 15892 89
imp 15893 89
imp 303 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 2723 119
imp 15902 15903
all 15904
spec 2779 0 5376
spec 15905 1 15906
spec 15904 51 15907
mp 2723 15908 5376
mp 662 15909 5376
subst 3549 1 51 15910 5376
mp 15853 15878 15911
intro 15912
mp 3168 5376 5376
intro 15914
intro 15915
mp 5082 5376 15916
intro 15917
dne 15918
mp 3168 15913 15919
intro 15920
mp 2723 5376 5376
intro 15922
intro 15923
mp 5082 5376 15924
intro 15925
dne 15926
mp 2723 15921 15927
intro 15928
mp 5083 15929 5376
mp 285 5376 15930
intro 15931
gen 15932
mp 5085 5376 15933
intro 15934
dne 15935
intro 15936
gen 15937
gen 15938
mp 5089 15830 15939
intro 15940
mp 413 5376 5376
intro 15942
intro 15943
mp 5077 5376 15944
intro 15945
dne 15946
mp 412 15947 5376
mp 206 5376 15948
intro 15949
imp 1368 5052
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 15839
imp 15956 89
imp 15957 89
imp 5050 15958
imp 15959 89
imp 15960 89
imp 1336 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 15966 206
spec 5074 5 5376
spec 15967 1 15968
mp 5076 5376 5376
intro 15970
intro 15971
mp 5077 5376 15972
intro 15973
dne 15974
mp 280 15975 5376
mp 5072 15969 15976
mp 206 5376 15977
intro 15978
mp 412 15950 15979
intro 15980
dne 15981
intro 15982
gen 15983
gen 15984
mp 5081 15941 15985
intro 15986
imp 3376 89
imp 2334 89
spec 3772 1 5376
spec 3771 51 15990
spec 125 1 5376
spec 124 51 15992
spec 5044 1 5376
mp 2334 15994 5376
mp 256 15993 15995
mp 3376 5376 15996
intro 15997
mp 15989 15991 15998
mp 5074 5376 15999
intro 16000
spec 5047 1 5376
spec 5046 51 16002
mp 3376 16003 5376
mp 5074 5376 16004
intro 16005
mp 15988 16001 16006
intro 16007
dne 16008
gen 16009
mp 5075 15987 16010
intro 16011
imp 3429 1745
imp 1920 1882
all 16014
imp 2645 1370
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 1380 2493
imp 2392 16021
imp 16022 89
imp 16020 16023
imp 16024 89
imp 16025 89
imp 1338 16026
imp 16027 89
imp 16028 89
imp 2631 16029
imp 16030 89
imp 16031 2631
all 16032
all 16033
spec 1813 127 5376
spec 16034 17 16035
spec 16015 5 16036
spec 16013 1 16037
mp 1397 16038 5376
mp 1335 16039 5376
mp 285 5376 16040
intro 16041
gen 16042
mp 1399 5376 16043
intro 16044
dne 16045
intro 16046
gen 16047
intro 16048
gen 16049
gen 16050
mp 5048 16012 16051
intro 16052
spec 5042 1 5376
spec 5041 51 16054
mp 2334 16055 5376
spec 97 1 5376
mp 97 16056 16057
intro 16058
gen 16059
mp 5045 16053 16060
intro 16061
imp 710 2195
imp 136 16063
spec 229 5 5376
spec 16064 1 16065
imp 207 136
imp 395 16067
spec 3780 5 5376
spec 16068 1 16069
mp 1419 16070 5376
mp 207 16071 5376
mp 123 16066 16072
spec 3780 1 5376
spec 3779 5 16074
mp 255 16075 5376
mp 2586 16076 5376
mp 219 16073 16077
mp 119 5376 16078
intro 16079
subst 274 5 0 5376 5462
subst 119 0 5 16081 5376
intro 16082
= 48 17
imp 16084 89
all 16085
imp 16086 89
spec 5038 5 5376
subst 273 1 0 5376 5376
mp 16087 16088 16089
mp 285 16083 16090
subst 258 1 5 16091 15391
mp 119 5376 16092
intro 16093
mp 207 16080 16094
intro 16095
dne 16096
mp 119 5376 16097
intro 16098
subst 258 1 0 5376 15391
subst 2195 0 1 16100 5376
intro 16101
spec 5038 1 5376
subst 255 5 0 5376 5376
mp 5037 16103 16104
mp 206 16102 16105
mp 119 5376 16106
intro 16107
mp 2586 16099 16108
intro 16109
dne 16110
intro 16111
intro 16112
gen 16113
gen 16114
mp 5043 16062 16115
intro 16116
spec 49 1 5376
* 0 5
= 1 16119
refl 48
law 16121
subst 16120 48 5 5376 16122
subst 2195 48 0 16118 16123
mp 285 5376 16124
intro 16125
gen 16126
mp 5036 5376 16127
intro 16128
dne 16129
intro 16130
gen 16131
mp 5039 16117 16132
intro 16133
imp 906 669
imp 3229 89
imp 16135 16136
imp 16137 89
imp 16138 89
all 16139
= 25 142
imp 16141 89
all 16142
imp 16143 89
imp 16144 707
imp 1725 206
imp 16146 89
imp 16145 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
spec 4558 5 5376
spec 16152 51 16153
= 17 14728
= 127 1
= 14736 1
+ 17 51
= 1 16158
= 25 42
spec 15 5 5376
spec 16160 51 16161
refl 14728
law 16163
subst 16159 14728 14736 16162 16164
= 14736 663
imp 4365 4945
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 4563 16171
imp 1863 16172
imp 16173 89
imp 2469 16174
imp 16175 89
imp 16176 89
imp 4351 16177
imp 16178 89
imp 1897 4919
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 785 16184
imp 1863 16185
imp 16186 89
imp 288 16187
imp 16188 89
imp 16189 89
imp 1882 16190
imp 16191 89
imp 4486 1821
* 304 350
+ 16194 1
= 16195 476
imp 16196 89
imp 4491 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 4479 16202
imp 16203 89
imp 16193 16204
imp 16205 89
= 4937 325
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 4936 16211
imp 16212 89
imp 16213 89
imp 2483 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
imp 4563 16219
imp 2392 16220
imp 16221 89
imp 2469 16222
imp 16223 89
imp 16224 89
imp 2468 16225
imp 16226 89
= 8 304
imp 16228 89
all 16229
imp 16230 89
= 2781 325
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 16231 16236
imp 16237 89
imp 16238 89
imp 2443 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 4894 16244
imp 2392 16245
imp 16246 89
imp 2412 16247
imp 16248 89
imp 16249 89
imp 2411 16250
imp 16251 89
imp 785 903
imp 1335 206
imp 16254 89
imp 16253 16255
imp 16256 89
imp 16257 2195
imp 16252 16258
imp 16227 16259
imp 16206 16260
imp 6767 2404
= 7 503
imp 16263 89
all 16264
imp 16265 89
* 324 476
+ 16267 1
= 16268 304
imp 16269 89
imp 16266 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 12631 16275
imp 16276 89
imp 16262 16277
imp 16278 89
= 2781 1339
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
imp 16231 16284
imp 16285 89
imp 16286 89
imp 5539 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 4894 16292
imp 4771 16293
imp 16294 89
imp 2412 16295
imp 16296 89
imp 16297 89
imp 5525 16298
imp 16299 89
imp 4962 16156
imp 4863 16301
imp 16300 16302
imp 16279 16303
all 16304
imp 6948 4486
= 7 532
imp 16307 89
all 16308
imp 16309 89
* 503 304
+ 16311 1
= 16312 324
imp 16313 89
imp 16310 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 12764 16319
imp 16320 89
imp 16306 16321
imp 16322 89
imp 11474 1337
imp 573 11491
all 16325
all 16326
imp 16327 593
imp 16328 89
imp 16329 89
imp 303 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16338 11513
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 4479 16343
imp 5131 16344
imp 16345 89
imp 4487 16346
imp 16347 89
imp 16348 89
imp 16324 16349
imp 16350 89
imp 11474 285
imp 308 11491
all 16353
all 16354
imp 16355 367
imp 16356 89
imp 16357 89
imp 303 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
= 8238 1647
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 12635 16371
imp 16372 89
imp 16373 89
imp 16366 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 12631 16379
imp 5131 16380
imp 16381 89
imp 6768 16382
imp 16383 89
imp 16384 89
imp 16352 16385
imp 16386 89
imp 16387 4963
imp 16351 16388
imp 16323 16389
all 16390
all 16391
imp 6433 287
+ 8051 1
= 16394 503
imp 16395 89
imp 11773 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 11769 16401
imp 16402 89
imp 16393 16403
imp 16404 89
imp 5147 1337
imp 573 5165
all 16407
all 16408
imp 16409 593
imp 16410 89
imp 16411 89
imp 303 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
= 502 1823
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 4576 16425
imp 16426 89
imp 16427 89
imp 16420 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 785 16433
imp 5201 16434
imp 16435 89
imp 1746 16436
imp 16437 89
imp 16438 89
imp 16406 16439
imp 16440 89
imp 5147 285
imp 308 5165
all 16443
all 16444
imp 16445 367
imp 16446 89
imp 16447 89
imp 303 16448
imp 16449 89
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
= 9277 1823
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
imp 12768 16461
imp 16462 89
imp 16463 89
imp 16456 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
imp 12764 16469
imp 5201 16470
imp 16471 89
imp 6949 16472
imp 16473 89
imp 16474 89
imp 16442 16475
imp 16476 89
imp 16477 4963
imp 16441 16478
imp 16405 16479
all 16480
all 16481
all 16482
imp 6370 287
* 478 142
+ 16485 1
= 16486 350
imp 16487 89
imp 15225 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 7355 16493
imp 16494 89
imp 16484 16495
imp 16496 89
imp 11319 1337
imp 573 11335
all 16499
all 16500
imp 16501 593
imp 16502 89
imp 16503 89
imp 303 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
= 502 2414
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 4576 16517
imp 16518 89
imp 16519 89
imp 16512 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 785 16525
imp 5776 16526
imp 16527 89
imp 1746 16528
imp 16529 89
imp 16530 89
imp 16498 16531
imp 16532 89
imp 11319 285
imp 308 11335
all 16535
all 16536
imp 16537 367
imp 16538 89
imp 16539 89
imp 303 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
= 4937 2414
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 4936 16553
imp 16554 89
imp 16555 89
imp 16548 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 4563 16561
imp 5776 16562
imp 16563 89
imp 1883 16564
imp 16565 89
imp 16566 89
imp 16534 16567
imp 16568 89
imp 16569 4963
imp 16533 16570
imp 16497 16571
all 16572
all 16573
all 16574
all 16575
spec 4971 350 5376
spec 16576 142 16577
spec 16483 127 16578
spec 16392 5 16579
spec 16305 17 16580
spec 16261 1 16581
mp 4911 16582 5376
mp 16192 16583 5376
mp 16179 16584 5376
mp 16138 16585 5376
subst 274 5 1 16586 5462
refl 663
law 16588
subst 16166 1 5 16587 16589
subst 16157 14736 14728 16165 16590
= 1 14736
mp 16135 5376 5376
intro 16593
intro 16594
mp 16137 5376 16595
intro 16596
dne 16597
imp 2410 206
imp 2404 206
imp 1087 2429
all 16601
all 16602
imp 16603 1163
imp 16604 89
imp 16605 89
imp 303 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
all 16612
imp 16613 89
imp 16614 16239
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 4894 16619
imp 2392 16620
imp 16621 89
imp 16600 16622
imp 16623 89
imp 16624 89
imp 16599 16625
imp 16626 89
imp 16627 676
imp 5870 16628
imp 2392 16629
= 4762 17
imp 16631 89
all 16632
imp 16633 89
= 349 1339
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 710 16639
imp 16640 89
imp 16641 89
imp 5343 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 672 16647
imp 4771 16648
imp 16649 89
imp 2166 16650
imp 16651 89
imp 16652 89
imp 5329 16653
imp 16654 89
imp 16655 676
imp 16634 16656
imp 4771 16657
all 16658
spec 4616 350 5376
spec 16659 142 16660
spec 16630 17 16661
mp 1863 16662 5376
mp 5772 16663 5376
mp 16179 16664 5376
mp 906 16598 16665
subst 16592 663 17 16666 16589
subst 16156 663 14728 16591 16667
mp 16155 5376 16668
intro 16669
gen 16670
mp 16140 16154 16671
intro 16672
dne 16673
intro 16674
intro 16675
intro 16676
intro 16677
intro 16678
gen 16679
gen 16680
gen 16681
gen 16682
gen 16683
mp 5033 16134 16684
intro 16685
imp 4119 1662
all 16687
all 16688
= 4842 4124
imp 16690 89
all 16691
imp 16692 89
+ 4129 324
= 17 16694
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 16693 16699
imp 16700 89
imp 16701 89
imp 16689 16702
imp 16703 89
imp 16704 89
imp 303 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 4119 1838
all 16714
all 16715
= 8238 4124
imp 16717 89
all 16718
imp 16719 89
+ 4129 503
= 17 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 16720 16726
imp 16727 89
imp 16728 89
imp 16716 16729
imp 16730 89
imp 16731 89
imp 303 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 2443 16214
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 4563 16745
imp 2392 16746
imp 16747 89
imp 1822 16748
imp 16749 89
imp 16750 89
imp 2411 16751
imp 16752 89
imp 2483 16239
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 4894 16758
imp 2392 16759
imp 16760 89
imp 2609 16761
imp 16762 89
imp 16763 89
imp 2468 16764
imp 16765 89
imp 16138 16156
imp 16766 16767
imp 16753 16768
imp 16206 16769
imp 16740 16770
imp 4119 2429
all 16772
all 16773
= 9277 4124
imp 16775 89
all 16776
imp 16777 89
+ 4129 532
= 17 16779
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
imp 16778 16784
imp 16785 89
imp 16786 89
imp 16774 16787
imp 16788 89
imp 16789 89
imp 303 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 4766 1821
imp 2404 1821
imp 536 4787
all 16801
all 16802
imp 16803 3601
imp 16804 89
imp 16805 89
imp 303 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 16287
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 4894 16819
imp 4771 16820
imp 16821 89
imp 16800 16822
imp 16823 89
imp 16824 89
imp 16799 16825
imp 16826 89
imp 4962 6261
imp 4863 16828
imp 16827 16829
imp 16279 16830
imp 16798 16831
all 16832
imp 4119 4787
all 16834
all 16835
= 12861 4124
imp 16837 89
all 16838
imp 16839 89
+ 4129 478
= 17 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 16840 16846
imp 16847 89
imp 16848 89
imp 16836 16849
imp 16850 89
imp 16851 89
imp 303 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 16860 16390
all 16861
all 16862
imp 4119 11491
all 16864
all 16865
= 12919 4124
imp 16867 89
all 16868
imp 16869 89
+ 4129 2413
= 17 16871
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 16870 16876
imp 16877 89
imp 16878 89
imp 16866 16879
imp 16880 89
imp 16881 89
imp 303 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 16480
all 16891
all 16892
all 16893
imp 4119 5165
all 16895
all 16896
= 2781 4124
imp 16898 89
all 16899
imp 16900 89
+ 4129 304
= 17 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 16901 16907
imp 16908 89
imp 16909 89
imp 16897 16910
imp 16911 89
imp 16912 89
imp 303 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
= 4750 532
imp 16922 89
imp 4749 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 4563 16928
imp 16929 89
imp 1822 16930
imp 16931 89
= 12861 2414
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 12860 16937
imp 16938 89
imp 16939 89
imp 16548 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 11769 16945
imp 5776 16946
imp 16947 89
imp 8020 16948
imp 16949 89
imp 16950 89
imp 16534 16951
imp 16952 89
imp 16953 4963
imp 16533 16954
imp 16932 16955
imp 16921 16956
all 16957
all 16958
all 16959
all 16960
imp 11390 4734
imp 16962 89
imp 16963 89
imp 303 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
= 4750 478
imp 16973 89
imp 4749 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 4563 16979
imp 16980 89
imp 1822 16981
imp 16982 89
imp 5792 1337
imp 573 5810
all 16985
all 16986
imp 16987 593
imp 16988 89
imp 16989 89
imp 303 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
= 502 4772
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 4576 17003
imp 17004 89
imp 17005 89
imp 16998 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 785 17011
imp 5833 17012
imp 17013 89
imp 1746 17014
imp 17015 89
imp 17016 89
imp 16984 17017
imp 17018 89
= 12919 4772
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
imp 12918 17024
imp 17025 89
imp 17026 89
imp 5824 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 7355 17032
imp 5833 17033
imp 17034 89
imp 15239 17035
imp 17036 89
imp 17037 89
imp 5793 17038
imp 17039 89
imp 17040 4878
imp 17019 17041
imp 16983 17042
imp 16972 17043
all 17044
all 17045
all 17046
all 17047
all 17048
imp 11598 4734
imp 17050 89
imp 17051 89
imp 303 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
= 502 11476
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
imp 4576 17065
imp 17066 89
imp 17067 89
imp 11824 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 785 17073
imp 5927 17074
imp 17075 89
imp 1746 17076
imp 17077 89
imp 17078 89
imp 11810 17079
imp 17080 89
= 4842 11476
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
imp 4841 17086
imp 17087 89
imp 17088 89
imp 5918 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
imp 4479 17094
imp 5927 17095
imp 17096 89
imp 4505 17097
imp 17098 89
imp 17099 89
imp 5887 17100
imp 17101 89
imp 17102 4878
imp 17081 17103
imp 4761 17104
imp 17060 17105
all 17106
all 17107
all 17108
all 17109
all 17110
all 17111
spec 4889 350 5376
spec 17112 142 17113
spec 17049 51 17114
spec 16961 350 17115
spec 16894 127 17116
spec 16863 17 17117
spec 16833 5 17118
spec 16771 1 17119
spec 4149 350 5376
mp 16713 17120 17121
mp 4911 17122 5376
mp 4932 17123 5376
mp 4958 17124 5376
mp 4962 17125 5376
intro 17126
intro 17127
intro 17128
intro 17129
gen 17130
gen 17131
gen 17132
gen 17133
gen 17134
gen 17135
mp 4972 16686 17136
intro 17137
imp 4766 89
imp 789 16156
imp 1040 17140
spec 229 17 5376
spec 17141 1 17142
imp 4801 89
all 17144
imp 11505 89
all 17146
imp 17147 89
spec 1414 304 5376
spec 17148 17 17149
+ 304 142
+ 17151 1
= 17152 127
imp 17153 89
all 17154
imp 17155 89
= 2406 127
imp 17157 89
all 17158
imp 17159 89
+ 476 5
= 17161 17
imp 17160 17162
= 128 304
imp 17164 89
all 17165
imp 17166 89
imp 17167 285
imp 17168 89
imp 17163 17169
imp 17170 89
= 4762 142
imp 17172 89
all 17173
imp 17174 89
= 13860 127
imp 17175 17176
= 143 324
imp 17178 89
all 17179
imp 17180 89
imp 17181 1337
imp 17182 89
imp 17177 17183
imp 17184 89
+ 324 5
+ 17186 1
= 17187 142
imp 17188 89
all 17189
imp 17190 89
imp 17191 710
imp 17185 17192
= 6047 350
imp 17194 89
all 17195
imp 17196 89
= 17186 142
imp 17197 17198
= 1740 503
imp 17200 89
all 17201
imp 17202 89
imp 17203 285
imp 17204 89
imp 17199 17205
imp 17206 89
+ 6264 1
= 17208 350
imp 17209 89
all 17210
imp 17211 89
imp 17212 219
imp 17207 17213
all 17214
= 128 476
imp 17216 89
all 17217
imp 17218 89
= 18 350
imp 17219 17220
= 1815 127
imp 17222 89
all 17223
imp 17224 89
imp 17225 285
imp 17226 89
imp 17221 17227
imp 17228 89
= 174 476
imp 17230 89
all 17231
imp 17232 89
imp 17233 219
imp 17229 17234
all 17235
all 17236
spec 4636 17 5376
spec 17237 476 17238
spec 17215 5 17239
spec 17193 127 17240
mp 17171 17241 5376
* 476 5
+ 17243 1
= 17244 324
imp 17245 89
all 17246
imp 17247 89
+ 478 324
= 184 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 4787
all 17254
all 17255
* 324 127
s 17257
+ 17258 1
+ 503 476
s 17260
* 17261 5
s 17262
= 17259 17263
imp 17264 89
all 17265
imp 17266 89
* 1 17263
+ 17268 17257
= 17 17269
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17267 17274
imp 17275 89
imp 17276 89
imp 17256 17277
imp 17278 89
imp 17279 89
imp 303 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 6767 1337
imp 16338 16374
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 12631 17294
imp 5131 17295
imp 17296 89
imp 17289 17297
imp 17298 89
imp 17299 89
imp 16324 17300
imp 17301 89
imp 6948 287
imp 5301 16464
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 12764 17308
imp 5201 17309
imp 17310 89
imp 17303 17311
imp 17312 89
imp 17313 89
imp 5287 17314
imp 17315 89
+ 2413 503
= 184 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 11491
all 17322
all 17323
+ 532 304
s 17325
* 17326 5
s 17327
= 349 17328
imp 17329 89
all 17330
imp 17331 89
* 1 17328
+ 17333 127
= 17 17334
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17332 17339
imp 17340 89
imp 17341 89
imp 17324 17342
imp 17343 89
imp 17344 89
imp 303 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
+ 324 350
+ 17354 1
= 17355 142
imp 17356 89
all 17357
imp 17358 89
imp 12635 17359
imp 17353 17360
imp 17316 17361
imp 5201 17362
imp 6433 1821
imp 11401 16940
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 11769 17369
imp 5776 17370
imp 17371 89
imp 17364 17372
imp 17373 89
imp 17374 89
imp 11387 17375
imp 17376 89
= 25 350
imp 17378 89
all 17379
imp 17380 89
imp 12768 17381
imp 11693 17382
imp 17377 17383
imp 5776 17384
all 17385
+ 476 127
imp 6370 1337
imp 16998 17027
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 7355 17393
imp 5833 17394
imp 17395 89
imp 17388 17396
imp 17397 89
imp 17398 89
imp 16984 17399
imp 17400 89
imp 12860 474
imp 15768 17402
imp 17401 17403
imp 5833 17404
all 17405
all 17406
imp 1087 5810
all 17408
all 17409
imp 17410 1163
imp 17411 89
imp 17412 89
imp 303 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 4638
imp 17081 17422
imp 5927 17423
all 17424
all 17425
all 17426
spec 4645 324 5376
spec 17427 304 17428
spec 17407 17 17429
spec 17386 17387 17430
spec 17363 1679 17431
mp 5131 17432 5376
mp 17302 17433 5376
imp 1688 11491
all 17435
all 17436
imp 17437 1708
imp 17438 89
imp 17439 89
imp 303 17440
imp 17441 89
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
s 6175
+ 17449 1
= 17450 17328
imp 17451 89
all 17452
imp 17453 89
+ 17333 6175
= 17 17455
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 17454 17460
imp 17461 89
imp 17462 89
imp 17324 17463
imp 17464 89
imp 17465 89
imp 303 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 17448 17474
+ 2801 476
= 184 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 5165
all 17481
all 17482
* 532 127
s 17484
+ 17485 1
+ 478 142
s 17487
* 17488 5
s 17489
= 17486 17490
imp 17491 89
all 17492
imp 17493 89
* 1 17490
+ 17495 17484
= 17 17496
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 17494 17501
imp 17502 89
imp 17503 89
imp 17483 17504
imp 17505 89
imp 17506 89
imp 303 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
imp 11693 17515
all 17516
imp 482 4787
all 17518
all 17519
= 4842 506
imp 17521 89
all 17522
imp 17523 89
+ 511 324
= 17 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17524 17530
imp 17531 89
imp 17532 89
imp 17520 17533
imp 17534 89
imp 17535 89
imp 303 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 5097 11491
all 17545
all 17546
imp 17547 5116
imp 17548 89
imp 17549 89
imp 303 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
+ 2830 476
= 184 17559
imp 17560 89
all 17561
imp 17562 89
imp 17563 11335
all 17564
all 17565
+ 2413 142
s 17567
* 17568 5
s 17569
= 1561 17570
imp 17571 89
all 17572
imp 17573 89
* 1 17570
+ 17575 1559
= 17 17576
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
imp 17574 17581
imp 17582 89
imp 17583 89
imp 17566 17584
imp 17585 89
imp 17586 89
imp 303 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 15768 17595
all 17596
all 17597
imp 17558 17598
imp 1555 5810
all 17600
all 17601
imp 17602 1579
imp 17603 89
imp 17604 89
imp 303 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 17421 17613
all 17614
all 17615
imp 11693 17616
all 17617
spec 1596 324 5376
spec 17618 476 17619
spec 17599 350 17620
mp 17544 17621 5376
spec 17517 127 17622
spec 17475 1 17623
mp 4801 17624 5376
mp 17288 17434 17625
imp 4576 17248
imp 17248 4576
imp 17628 89
imp 17627 17629
+ 2549 1
= 17631 324
imp 17632 89
imp 4898 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 4894 17638
imp 17639 89
imp 16800 17640
imp 17641 89
imp 4486 2404
+ 4317 1
= 17644 503
imp 17645 89
imp 4491 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 4479 17651
imp 17652 89
imp 17643 17653
imp 17654 89
= 4521 503
imp 17656 89
all 17657
imp 17658 89
imp 4936 17659
imp 17659 4936
imp 17661 89
imp 17660 17662
imp 17663 89
imp 17655 17664
imp 4479 17665
* 324 17
+ 17667 1
= 17668 532
imp 17669 89
imp 16266 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
imp 12631 17675
imp 17676 89
imp 6768 17677
imp 17678 89
* 324 5
+ 17680 1
= 17681 532
imp 17682 89
all 17683
imp 17684 89
imp 219 17685
imp 17685 219
imp 17687 89
imp 17686 17688
imp 17689 89
imp 17679 17690
imp 12631 17691
all 17692
= 2149 478
imp 17694 89
imp 2148 17695
imp 17696 89
imp 17697 89
all 17698
imp 17699 89
imp 906 17700
imp 17701 89
imp 1338 17702
imp 17703 89
= 4402 478
imp 17705 89
all 17706
imp 17707 89
imp 219 17708
imp 17708 219
imp 17710 89
imp 17709 17711
imp 17712 89
imp 17704 17713
imp 906 17714
all 17715
all 17716
spec 4474 304 5376
spec 17717 350 17718
spec 17693 142 17719
spec 17666 1 17720
imp 17558 676
imp 11693 676
all 17723
spec 3305 324 5376
spec 13711 324 13712
spec 117 51 5376
mp 13709 17726 17727
mp 5131 17728 5376
mp 12764 17725 17729
spec 17724 476 17730
spec 17722 350 17731
mp 17544 17732 5376
mp 4894 17721 17733
mp 17642 17734 5376
mp 17627 5376 5376
intro 17736
intro 17737
mp 17630 17735 17738
intro 17739
dne 17740
= 143 142
imp 17742 89
all 17743
imp 17744 89
imp 11474 287
= 4937 1647
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 4936 17751
imp 17752 89
imp 17753 89
imp 17448 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 4563 17759
imp 5131 17760
imp 17761 89
imp 1822 17762
imp 17763 89
imp 17764 89
imp 17746 17765
imp 17766 89
= 2781 1823
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 16231 17772
imp 17773 89
imp 17774 89
imp 5259 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 4894 17780
imp 5201 17781
imp 17782 89
imp 16800 17783
imp 17784 89
imp 17785 89
imp 5245 17786
imp 17787 89
= 1740 350
imp 17789 89
all 17790
imp 17791 89
imp 17448 4936
imp 17792 17793
imp 17788 17794
imp 4894 17795
imp 11349 15776
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 4479 17801
imp 5776 17802
imp 17803 89
imp 17643 17804
imp 17805 89
imp 17806 89
imp 11320 17807
imp 17808 89
imp 11693 16231
imp 4873 17810
imp 17809 17811
imp 4479 17812
all 17813
= 8238 4772
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
imp 12635 17819
imp 17820 89
imp 17821 89
imp 16998 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 12631 17827
imp 5833 17828
imp 17829 89
imp 17289 17830
imp 17831 89
imp 17832 89
imp 16984 17833
imp 17834 89
imp 15768 4841
imp 474 17836
imp 17835 17837
imp 12631 17838
all 17839
all 17840
imp 17421 789
imp 474 17842
imp 17081 17843
imp 785 17844
all 17845
all 17846
all 17847
spec 4665 324 5376
spec 17848 142 17849
spec 17841 127 17850
spec 17814 127 17851
spec 17796 1 17852
imp 7652 89
= 2 350
imp 17855 89
all 17856
imp 17857 89
spec 13636 142 13637
spec 112 142 5376
mp 17858 17859 17860
imp 429 287
= 663 1647
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
imp 1942 17867
imp 17868 89
imp 17869 89
imp 17448 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 3382 17875
imp 5131 17876
imp 17877 89
imp 17862 17878
imp 17879 89
imp 17880 89
imp 17746 17881
imp 17882 89
= 663 1823
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
imp 1942 17888
imp 17889 89
imp 17890 89
imp 11693 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 3382 17896
imp 5201 17897
imp 17898 89
imp 4668 17899
imp 17900 89
imp 17901 89
imp 11679 17902
imp 17903 89
imp 17904 206
spec 4691 324 5376
spec 17905 127 17906
imp 206 1821
= 184 1823
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
imp 219 17913
imp 17914 89
imp 17915 89
imp 5259 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 676 17921
imp 5201 17922
imp 17923 89
imp 17908 17924
imp 17925 89
imp 17926 89
imp 5245 17927
imp 17928 89
subst 17929 142 0 5376 5376
mp 17883 17907 17930
mp 287 5376 17931
intro 17932
subst 206 0 142 5376 13642
mp 1821 17933 17934
intro 17935
mp 17854 17861 17936
mp 4563 17853 17937
mp 17767 17938 5376
spec 107 127 5376
mp 17745 17939 17940
mp 4801 17941 5376
mp 4576 17741 17942
mp 17248 17626 17943
mp 17156 17242 17944
mp 1725 5376 17945
intro 17946
gen 17947
mp 17145 17150 17948
intro 17949
dne 17950
mp 136 5376 17951
intro 17952
refl 17
law 17954
subst 1969 17 0 5376 17955
subst 219 0 17 17956 5464
mp 136 5376 17957
intro 17958
mp 1380 17953 17959
intro 17960
dne 17961
mp 136 17143 17962
imp 5343 89
all 17964
spec 17148 1 17149
= 128 350
imp 17967 89
all 17968
imp 17969 89
imp 4936 17970
imp 16366 17971
imp 17788 17972
imp 5201 17973
imp 16231 4873
imp 11693 17975
imp 17809 17976
imp 5776 17977
all 17978
imp 4841 474
imp 15768 17980
imp 17835 17981
imp 5833 17982
all 17983
all 17984
spec 17427 142 17428
spec 17985 127 17986
spec 17979 5 17987
spec 17974 1 17988
mp 5131 17989 5376
mp 17767 17990 5376
mp 5343 17991 5376
mp 17628 5376 5376
intro 17993
intro 17994
mp 17630 17735 17995
intro 17996
dne 17997
= 17259 353
imp 17999 89
all 18000
imp 18001 89
+ 358 17257
= 17 18003
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
imp 18002 18008
imp 18009 89
imp 18010 89
imp 4826 18011
imp 18012 89
imp 18013 89
imp 303 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
= 128 127
imp 18023 89
all 18024
imp 18025 89
imp 16338 12635
imp 17745 18027
imp 17316 18028
imp 12764 18029
imp 11693 12768
imp 17381 18031
imp 17377 18032
imp 11769 18033
all 18034
imp 15768 12860
imp 474 18036
imp 17401 18037
imp 7355 18038
all 18039
all 18040
spec 17848 304 17849
spec 18041 17 18042
spec 18035 17 18043
spec 18030 1679 18044
= 0 304
imp 18046 89
= 2 324
imp 18048 89
all 18049
imp 18050 89
spec 13636 304 13637
spec 112 304 5376
mp 18051 18052 18053
subst 206 0 304 5376 13642
mp 6767 5376 18055
intro 18056
mp 18047 18054 18057
mp 12631 18045 18058
mp 17302 18059 5376
spec 107 17 5376
mp 18026 18060 18061
imp 924 11491
all 18063
all 18064
* 503 142
s 18066
+ 18067 1
= 18068 9279
imp 18069 89
all 18070
imp 18071 89
+ 9284 18066
= 17 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18072 18078
imp 18079 89
imp 18080 89
imp 18065 18081
imp 18082 89
imp 18083 89
imp 303 18084
imp 18085 89
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
mp 17163 5376 5376
intro 18093
intro 18094
mp 17170 5376 18095
intro 18096
dne 18097
imp 17167 89
imp 1040 89
imp 18100 789
spec 221 17 5376
spec 18101 476 18102
mp 17168 5376 5376
intro 18104
intro 18105
mp 17170 5376 18106
intro 18107
dne 18108
mp 17167 18109 5376
mp 285 5376 18110
intro 18111
mp 18099 18103 18112
mp 17160 18098 18113
+ 2413 304
= 184 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 11491
all 18120
all 18121
* 12950 5
s 18123
= 17450 18124
imp 18125 89
all 18126
imp 18127 89
* 1 18124
+ 18129 6175
= 17 18130
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 18128 18135
imp 18136 89
imp 18137 89
imp 18122 18138
imp 18139 89
imp 18140 89
imp 303 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
imp 16366 18149
spec 17517 5 17622
spec 18150 1 18151
mp 5343 18152 5376
subst 18092 17161 17 18114 18153
mp 18022 18062 18154
mp 17248 17998 18155
mp 4576 17992 18156
mp 16144 5376 18157
intro 18158
gen 18159
mp 17965 17966 18160
intro 18161
dne 18162
mp 710 5376 18163
intro 18164
spec 112 17 5376
subst 789 0 1 16100 18166
mp 710 5376 18167
intro 18168
mp 207 18165 18169
intro 18170
dne 18171
mp 710 17963 18172
intro 18173
= 6047 5
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 18179 16266
spec 427 304 5376
spec 18180 51 18181
mp 17139 18182 5376
mp 4771 18174 18183
mp 2195 5376 18184
intro 18185
mp 4874 5376 5376
intro 18187
intro 18188
mp 4876 5376 18189
intro 18190
dne 18191
= 663 1339
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 1942 18197
imp 18198 89
imp 18199 89
imp 4837 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 3382 18205
imp 4771 18206
imp 18207 89
imp 430 18208
imp 18209 89
imp 18210 89
imp 4823 18211
imp 18212 89
imp 11505 17870
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 3382 18218
imp 5131 18219
imp 18220 89
imp 4668 18221
imp 18222 89
imp 18223 89
imp 11475 18224
imp 18225 89
imp 18226 206
spec 4691 304 5376
spec 18227 5 18228
imp 206 1337
= 184 1647
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 219 18235
imp 18236 89
imp 18237 89
imp 16338 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 676 18243
imp 5131 18244
imp 18245 89
imp 18230 18246
imp 18247 89
imp 18248 89
imp 16324 18249
imp 18250 89
subst 18251 476 0 5376 5376
mp 18213 18229 18252
subst 274 5 0 18253 5462
spec 112 350 5376
subst 16231 0 5 18254 18255
mp 4873 18192 18256
subst 258 1 0 18257 15391
imp 4801 18200
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 3382 18263
imp 4771 18264
imp 18265 89
imp 5477 18266
imp 18267 89
imp 18268 89
imp 4767 18269
imp 18270 89
spec 18227 17 18228
imp 206 287
imp 17448 18238
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 676 18278
imp 5131 18279
imp 18280 89
imp 18273 18281
imp 18282 89
imp 18283 89
imp 17746 18284
imp 18285 89
= 4750 0
imp 18287 89
imp 4749 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 4563 18293
imp 18294 89
imp 1822 18295
imp 18296 89
= 17244 0
imp 18298 89
imp 4898 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
imp 4894 18304
imp 18305 89
imp 16600 18306
imp 18307 89
imp 18308 206
spec 4720 142 5376
spec 18309 127 18310
= 17631 5
imp 18312 89
imp 4898 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 4894 18318
imp 18319 89
imp 16800 18320
imp 18321 89
subst 18322 476 0 5376 5376
mp 18297 18311 18323
subst 18286 127 0 18324 5376
mp 18271 18272 18325
subst 16156 0 1 18258 18326
mp 2195 5376 18327
intro 18328
mp 6609 18186 18329
intro 18330
dne 18331
mp 2195 5376 18332
intro 18333
imp 11505 16374
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 12631 18339
imp 5131 18340
imp 18341 89
imp 12627 18342
imp 18343 89
imp 18344 89
imp 11475 18345
imp 18346 89
imp 18347 206
imp 11474 18348
= 349 1823
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 710 18354
imp 18355 89
imp 18356 89
imp 11693 18357
imp 18358 89
imp 18359 89
all 18360
imp 18361 89
imp 672 18362
imp 5201 18363
imp 18364 89
imp 2166 18365
imp 18366 89
imp 18367 89
imp 11679 18368
imp 18369 89
imp 18370 206
imp 5147 18371
all 18372
spec 4660 304 5376
spec 18373 476 18374
spec 18349 5 18375
mp 4766 18376 5376
mp 4863 18377 5376
subst 274 5 0 18378 5462
subst 16231 0 5 18379 18255
mp 4873 18192 18380
subst 258 1 0 18381 15391
imp 1821 206
imp 11505 17754
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 4563 18388
imp 5131 18389
imp 18390 89
imp 18383 18391
imp 18392 89
imp 18393 89
imp 11475 18394
imp 18395 89
imp 18396 206
imp 11474 18397
spec 18373 127 18374
spec 18398 17 18399
mp 4766 18400 5376
mp 4822 18401 5376
subst 16156 0 1 18382 18402
mp 2195 5376 18403
intro 18404
mp 17139 18334 18405
intro 18406
dne 18407
intro 18408
intro 18409
intro 18410
intro 18411
intro 18412
gen 18413
gen 18414
gen 18415
gen 18416
gen 18417
gen 18418
gen 18419
gen 18420
mp 4890 17138 18421
intro 18422
imp 285 429
* 17 0
+ 18425 1
= 18426 0
imp 18427 89
imp 836 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 672 18433
imp 18434 89
imp 18424 18435
imp 18436 89
= 2149 0
imp 18438 89
imp 2148 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 906 18444
imp 18445 89
imp 1338 18446
imp 18447 89
= 4402 0
imp 18449 89
imp 2148 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 906 18455
imp 18456 89
imp 4401 18457
imp 18458 89
imp 18459 119
imp 18448 18460
= 162 0
imp 18462 89
imp 2189 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 785 18468
imp 18469 89
imp 288 18470
imp 18471 89
imp 287 206
= 2190 0
imp 18474 89
imp 2189 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
imp 785 18480
imp 18481 89
imp 18473 18482
imp 18483 89
imp 18484 119
imp 18472 18485
all 18486
all 18461
all 18488
spec 4706 0 5376
spec 18489 5 18490
spec 18487 1 18491
spec 18461 0 18492
mp 4718 18493 5376
intro 13642
mp 18424 5376 18495
* 5 0
+ 18497 0
= 18498 0
imp 18499 89
imp 672 18500
imp 18501 89
spec 18431 0 5376
mp 672 5376 5376
+ 18425 0
= 18505 1
+ 0 0
+ 1 0
= 18505 18508
mul0 5
law 18510
refl 18498
law 18512
subst 18509 18497 0 18511 18513
subst 18506 18507 0 15396 18514
mp 18499 18504 18515
intro 18516
mp 18502 18503 18517
intro 18518
intro 18519
mp 18434 18496 18520
intro 18521
mp 18437 18494 18522
intro 18523
gen 18524
gen 18525
mp 4721 18423 18526
intro 18527
mp 2157 5376 5376
intro 18529
intro 18530
mp 2159 5376 18531
intro 18532
dne 18533
= 0 17
imp 18535 89
= 2 127
imp 18537 89
all 18538
imp 18539 89
spec 13636 17 13637
mp 18540 18541 18166
subst 206 0 17 5376 13642
mp 1337 5376 18543
intro 18544
mp 18536 18542 18545
mp 906 18534 18546
= 162 350
imp 18548 89
imp 2189 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 785 18554
imp 18555 89
imp 288 18556
mp 18555 5376 5376
intro 18558
intro 18559
mp 18557 5376 18560
intro 18561
dne 18562
= 0 127
imp 18564 89
= 2 142
imp 18566 89
all 18567
imp 18568 89
spec 13636 127 13637
spec 112 127 5376
mp 18569 18570 18571
subst 206 0 127 5376 13642
mp 287 5376 18573
intro 18574
mp 18565 18572 18575
mp 785 18563 18576
= 127 17
imp 18578 202
+ 2180 5
= 18580 350
imp 18581 89
imp 924 18582
imp 18583 89
= 349 476
imp 18585 89
all 18586
imp 18587 89
+ 2508 17
= 18589 476
imp 18590 89
imp 18588 18591
imp 18592 89
= 4977 476
imp 18594 89
imp 4749 18595
imp 18596 89
= 142 127
imp 18598 2196
imp 18599 89
imp 18597 18600
imp 18593 18601
= 541 304
imp 18603 89
all 18604
imp 18605 89
+ 2549 127
= 18607 304
imp 18608 89
imp 18606 18609
imp 18610 89
= 17244 304
imp 18612 89
imp 4898 18613
imp 18614 89
= 350 5
imp 16156 89
imp 18616 18617
imp 18618 89
imp 18615 18619
imp 18611 18620
all 18621
= 349 324
imp 18623 89
all 18624
imp 18625 89
+ 4317 17
= 18627 324
imp 18628 89
imp 18626 18629
imp 18630 89
= 4521 324
imp 18632 89
imp 4491 18633
imp 18634 89
= 476 5
imp 18636 2196
imp 18637 89
imp 18635 18638
imp 18631 18639
all 18640
all 18641
= 349 503
imp 18643 89
all 18644
imp 18645 89
+ 17257 17
= 18647 503
imp 18648 89
imp 18646 18649
imp 18650 89
= 17681 503
imp 18652 89
imp 16266 18653
imp 18654 89
imp 18655 2198
imp 18651 18656
all 18657
all 18658
all 18659
= 2181 532
imp 18661 89
imp 2179 18662
imp 18663 89
= 2190 532
imp 18665 89
imp 2189 18666
imp 18667 89
imp 18668 2198
imp 18664 18669
all 18670
all 18671
all 18672
all 18673
spec 2205 350 5376
spec 18674 142 18675
spec 18660 127 18676
spec 18642 5 18677
spec 18622 17 18678
spec 18602 1 18679
mp 18584 18680 5376
mp 18551 18681 5376
mp 18578 5376 5376
intro 18683
intro 18684
mp 18579 18682 18685
intro 18686
dne 18687
intro 18688
mp 18548 5376 5376
intro 18690
intro 18691
mp 18550 5376 18692
intro 18693
dne 18694
mp 18548 18689 18695
intro 18696
mp 2189 5376 5376
intro 18698
intro 18699
mp 18550 5376 18700
intro 18701
dne 18702
mp 2189 18697 18703
intro 18704
mp 18551 18705 5376
mp 18578 5376 18706
intro 18707
gen 18708
mp 18553 18577 18709
intro 18710
dne 18711
intro 18712
mp 2150 5376 5376
intro 18714
intro 18715
mp 2152 5376 18716
intro 18717
dne 18718
mp 2150 18713 18719
intro 18720
mp 2148 5376 5376
intro 18722
intro 18723
mp 2152 5376 18724
intro 18725
dne 18726
mp 2148 18721 18727
intro 18728
mp 2153 18729 5376
mp 37 5376 18730
intro 18731
gen 18732
mp 2155 18547 18733
intro 18734
dne 18735
mp 119 5376 18736
intro 18737
mp 4401 5376 5376
intro 18739
intro 18740
mp 4700 5376 18741
intro 18742
dne 18743
mp 1337 18744 5376
subst 258 1 0 18745 15391
mp 1338 5376 5376
intro 18747
intro 18748
mp 2159 5376 18749
intro 18750
dne 18751
mp 1337 18752 5376
subst 2195 0 1 18746 18753
mp 119 5376 18754
intro 18755
mp 1380 18738 18756
intro 18757
dne 18758
intro 18759
intro 18760
gen 18761
gen 18762
gen 18763
gen 18764
mp 4707 18528 18765
intro 18766
mp 4686 5376 5376
intro 18768
intro 18769
mp 4688 5376 18770
intro 18771
dne 18772
mp 4668 5376 5376
intro 18774
intro 18775
mp 4685 18773 18776
intro 18777
dne 18778
mp 429 18779 13642
intro 18780
gen 18781
gen 18782
mp 4692 18767 18783
intro 18784
imp 1744 89
imp 1852 4945
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 4563 18791
imp 1863 18792
imp 18793 89
imp 1822 18794
imp 18795 89
imp 18796 89
imp 1820 18797
imp 18798 89
imp 1676 4576
imp 4621 18800
imp 18799 18801
imp 4563 18802
imp 1863 18803
imp 4236 16239
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 4894 18809
imp 2392 18810
imp 18811 89
imp 16800 18812
imp 18813 89
imp 18814 89
imp 4222 18815
imp 18816 89
imp 1087 1838
all 18818
all 18819
imp 18820 1163
imp 18821 89
imp 18822 89
imp 303 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 4936
imp 17381 18832
imp 18817 18833
imp 4894 18834
imp 2392 18835
all 18836
imp 4801 4850
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 4479 18842
imp 4771 18843
imp 18844 89
imp 4487 18845
imp 18846 89
imp 18847 89
imp 4767 18848
imp 18849 89
imp 16614 16231
imp 474 18851
imp 18850 18852
imp 4479 18853
imp 4771 18854
all 18855
all 18856
= 502 1647
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
imp 4576 18862
imp 18863 89
imp 18864 89
imp 16338 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 785 18870
imp 5131 18871
imp 18872 89
imp 1746 18873
imp 18874 89
imp 18875 89
imp 16324 18876
imp 18877 89
imp 5343 789
imp 474 18879
imp 18878 18880
imp 785 18881
imp 5131 18882
all 18883
all 18884
all 18885
spec 4655 142 5376
spec 18886 127 18887
spec 18857 17 18888
spec 18837 5 18889
spec 18804 1 18890
imp 9345 89
imp 18892 4749
spec 427 142 5376
spec 18893 51 18894
mp 18786 18895 5376
mp 1646 18891 18896
mp 785 18897 5376
mp 4597 18898 5376
mp 474 18899 5376
mp 1550 18900 5376
mp 789 5376 18901
intro 18902
imp 647 1354
all 18904
all 18905
imp 18906 1456
imp 18907 89
imp 18908 89
imp 303 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
imp 647 1662
all 18918
all 18919
imp 18920 1456
imp 18921 89
imp 18922 89
imp 303 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 256
spec 1469 142 5376
spec 18932 1 18933
imp 924 1662
all 18935
all 18936
= 541 9279
imp 18938 89
all 18939
imp 18940 89
+ 9284 142
= 17 18942
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
imp 18941 18947
imp 18948 89
imp 18949 89
imp 18937 18950
imp 18951 89
imp 18952 89
imp 303 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
= 25 0
imp 18962 89
all 18963
imp 18964 89
spec 1943 5 5376
imp 1819 206
imp 18831 4945
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 4563 18972
imp 1863 18973
imp 18974 89
imp 18383 18975
imp 18976 89
imp 18977 89
imp 18967 18978
imp 18979 89
imp 18980 206
imp 1819 18981
= 349 325
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 710 18987
imp 18988 89
imp 18989 89
imp 16614 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 672 18995
imp 2392 18996
imp 18997 89
imp 2166 18998
imp 18999 89
imp 19000 89
imp 16599 19001
imp 19002 89
imp 19003 206
imp 2410 19004
all 19005
spec 4660 142 5376
spec 19006 127 19007
spec 18982 17 19008
mp 1744 19009 5376
mp 4597 19010 5376
subst 136 17 0 19011 5376
mp 18965 18966 19012
subst 18961 5 0 19013 5376
mp 18917 18934 19014
subst 258 1 51 19015 15391
subst 4576 51 1 19016 5376
mp 789 5376 19017
intro 19018
mp 18786 18903 19019
intro 19020
dne 19021
intro 19022
intro 19023
intro 19024
intro 19025
gen 19026
gen 19027
gen 19028
gen 19029
gen 19030
mp 4666 18785 19031
intro 19032
mp 3229 5376 5376
intro 19034
intro 19035
mp 3264 5376 19036
intro 19037
dne 19038
mp 284 19039 5376
intro 19040
intro 19041
gen 19042
gen 19043
gen 19044
mp 4661 19033 19045
intro 19046
imp 18980 18972
imp 4563 19048
imp 1863 19049
imp 19003 18995
imp 672 19051
imp 2392 19052
all 19053
spec 3270 142 5376
spec 19054 127 19055
spec 19050 17 19056
mp 1646 19057 5376
mp 785 19058 5376
mp 4597 19059 5376
imp 123 1040
imp 1725 19061
all 19062
spec 140 5 5376
spec 19063 1 19064
spec 138 142 19065
imp 1665 1519
imp 19067 89
imp 19068 89
imp 303 19069
imp 19070 89
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 4354 4049
imp 19078 89
imp 19079 89
imp 303 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 1852 136
imp 19088 19089
imp 5471 19090
imp 4479 19091
imp 2432 3068
imp 19093 89
imp 19094 89
imp 303 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 4236 123
imp 19103 19104
imp 5653 19105
imp 12631 19106
all 19107
imp 16803 558
imp 19109 89
imp 19110 89
imp 303 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 4837 123
imp 19119 19120
imp 17225 19121
imp 12764 19122
all 19123
all 19124
imp 16327 1613
imp 19126 89
imp 19127 89
imp 303 19128
imp 19129 89
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 16366 123
imp 19136 19137
imp 147 19138
imp 11769 19139
all 19140
all 19141
all 19142
spec 4571 350 5376
spec 19143 17 19144
spec 19125 127 19145
spec 19108 5 19146
spec 19092 1 19147
spec 13711 350 13712
mp 13709 19149 17727
mp 1863 19150 5376
mp 4894 19148 19151
mp 4621 19152 5376
mp 19077 19153 5376
mp 1760 19154 5376
mp 123 19066 19155
mp 4576 19156 5376
intro 19157
mp 4580 5376 5376
intro 19159
intro 19160
mp 4582 5376 19161
intro 19162
dne 19163
mp 4580 19158 19164
intro 19165
mp 4576 5376 5376
intro 19167
intro 19168
mp 4582 5376 19169
intro 19170
dne 19171
mp 4576 19166 19172
intro 19173
mp 4583 5376 5376
intro 19175
intro 19176
mp 4585 5376 19177
intro 19178
dne 19179
mp 4583 19174 19180
intro 19181
mp 1760 5376 5376
intro 19183
intro 19184
mp 4585 5376 19185
intro 19186
dne 19187
mp 1760 19182 19188
intro 19189
mp 4586 19190 5376
mp 17381 5376 19191
intro 19192
gen 19193
mp 4588 19060 19194
intro 19195
dne 19196
intro 19197
intro 19198
intro 19199
intro 19200
intro 19201
gen 19202
gen 19203
gen 19204
gen 19205
gen 19206
mp 4656 19047 19207
intro 19208
imp 469 89
imp 4601 89
imp 19211 789
spec 3182 17 5376
spec 19212 5 19213
= 541 142
imp 19215 89
all 19216
imp 19217 89
spec 196 127 5376
= 502 17
imp 19220 89
all 19221
imp 19222 89
= 502 5
imp 19224 89
all 19225
imp 19226 89
imp 123 19227
imp 19223 19228
= 4937 17
imp 19230 89
all 19231
imp 19232 89
imp 123 5707
imp 19233 19234
all 19235
spec 140 348 5376
spec 19236 1 19237
spec 19229 127 19238
imp 1676 19227
imp 1254 19240
imp 18799 19241
imp 4563 19242
imp 1863 19243
imp 18831 5707
imp 19223 19245
imp 18817 19246
imp 4894 19247
imp 2392 19248
all 19249
= 2781 5
imp 19251 89
all 19252
imp 19253 89
imp 16614 19254
imp 469 19255
imp 18850 19256
imp 4479 19257
imp 4771 19258
all 19259
all 19260
imp 5343 4601
imp 469 19262
imp 18878 19263
imp 785 19264
imp 5131 19265
all 19266
all 19267
all 19268
spec 4610 142 5376
spec 19269 127 19270
spec 19261 17 19271
spec 19250 5 19272
spec 19244 1 19273
mp 1646 19274 5376
spec 13702 1 13703
spec 13701 127 19276
imp 1676 676
imp 18831 676
all 19279
spec 3305 142 5376
spec 13711 142 13712
mp 13709 19282 17727
mp 1646 19283 5376
mp 4563 19281 19284
spec 19280 5 19285
spec 19278 1 19286
mp 1550 19287 5376
mp 676 19277 19288
mp 789 19289 5376
mp 785 19275 19290
mp 4597 19291 5376
mp 469 19292 5376
mp 1550 19293 5376
mp 4601 19239 19294
mp 789 19295 5376
mp 19218 19219 19296
intro 19297
mp 19210 19214 19298
intro 19299
intro 19300
intro 19301
intro 19302
gen 19303
gen 19304
gen 19305
gen 19306
gen 19307
mp 4646 19209 19308
intro 19309
+ 6262 1
= 19311 6274
imp 19312 89
all 19313
imp 19314 89
= 19 150
imp 19316 89
all 19317
imp 19318 89
imp 19319 474
spec 181 1 5376
spec 180 5 19321
spec 19320 17 19322
= 174 6274
imp 19324 89
all 19325
imp 19326 89
= 19311 150
imp 19328 89
all 19329
imp 19330 89
+ 14147 1
= 19332 148
imp 19333 89
all 19334
imp 19335 89
= 149 5
imp 19337 89
all 19338
imp 19339 89
= 19332 5
imp 19341 89
all 19342
imp 19343 89
imp 19340 19344
imp 19336 19345
= 14290 17
imp 19347 89
all 19348
imp 19349 89
= 14290 5
imp 19351 89
all 19352
imp 19353 89
imp 123 19354
imp 19350 19355
all 19356
spec 140 42 5376
spec 19357 25 19358
spec 19346 6272 19359
= 42 25
imp 6263 19344
spec 125 42 5376
spec 19362 25 19363
= 1 150
refl 25
law 19366
subst 19365 25 42 15053 19367
mp 19361 19364 19368
mp 19331 19360 19369
= 143 6274
imp 19371 89
all 19372
imp 19373 89
= 149 350
imp 19375 89
all 19376
imp 19377 89
imp 5754 19340
imp 19378 19379
+ 475 1
= 19381 17
imp 19382 89
all 19383
imp 19384 89
= 19381 5
imp 19386 89
all 19387
imp 19388 89
imp 123 19389
imp 19385 19390
all 19391
spec 140 25 5376
spec 19392 127 19393
spec 19380 6272 19394
mp 4631 19395 5376
= 127 6272
imp 6261 5754
spec 125 127 5376
spec 19398 6272 19399
= 1 2505
mp 4623 5376 5376
intro 19402
intro 19403
mp 4626 5376 19404
intro 19405
dne 19406
= 128 150
imp 19408 89
all 19409
imp 19410 89
= 143 148
imp 19412 89
all 19413
imp 19414 89
imp 19340 1040
imp 19415 19416
= 1740 17
imp 19418 89
all 19419
imp 19420 89
imp 123 5754
imp 19421 19422
all 19423
spec 140 17 5376
spec 19424 25 19425
spec 19417 127 19426
= 25 25
spec 19409 1 5376
mp 19428 19429 19367
intro 19430
mp 19411 19427 19431
mp 4631 19432 5376
mp 4621 19407 19433
refl 18
law 19435
subst 19401 18 127 19434 19436
subst 6261 18 6272 6303 19437
mp 19397 19400 19438
mp 19374 19396 19439
mp 19327 19370 19440
mp 19315 19323 19441
intro 19442
intro 19443
gen 19444
gen 19445
gen 19446
gen 19447
mp 4637 19310 19448
intro 19449
imp 1942 89
spec 427 1 5376
spec 426 0 19452
= 184 17
imp 19454 89
all 19455
imp 19456 89
spec 196 5 5376
= 349 142
imp 19459 89
all 19460
imp 19461 89
imp 1040 11750
imp 19462 19463
= 541 17
imp 19465 89
all 19466
imp 19467 89
imp 123 4601
imp 19468 19469
all 19470
spec 140 6 5376
spec 19471 17 19472
spec 19464 5 19473
imp 4119 1283
all 19475
all 19476
= 502 4124
imp 19478 89
all 19479
imp 19480 89
+ 4129 350
= 17 19482
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19481 19487
imp 19488 89
imp 19489 89
imp 19477 19490
imp 19491 89
imp 19492 89
imp 303 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
= 7 51
imp 19502 89
all 19503
imp 19504 89
imp 4119 344
all 19506
all 19507
imp 19508 4138
imp 19509 89
imp 19510 89
imp 303 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 19516 89
all 19517
imp 19518 89
imp 19519 11750
imp 4119 19520
imp 3292 19521
imp 906 19522
imp 1379 19523
imp 3965 19227
imp 469 19525
imp 16179 19526
imp 4563 19527
imp 1863 19528
all 19529
all 19530
= 502 325
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
imp 4576 19536
imp 19537 89
imp 19538 89
imp 2483 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 785 19544
imp 2392 19545
imp 19546 89
imp 1746 19547
imp 19548 89
imp 19549 89
imp 2468 19550
imp 19551 89
imp 18831 4601
imp 469 19553
imp 19552 19554
imp 785 19555
imp 2392 19556
all 19557
all 19558
all 19559
spec 4610 17 5376
spec 19560 5 19561
spec 19531 1 19562
spec 4607 51 19563
spec 19524 17 19564
mp 389 19565 5376
imp 1040 676
imp 785 19567
spec 13702 17 13703
spec 19568 5 19569
spec 13711 17 13712
mp 13709 19571 17727
mp 389 19572 5376
mp 906 19570 19573
mp 132 19574 5376
mp 672 19566 19575
mp 3265 19576 5376
spec 190 1 5376
spec 189 0 19578
mp 1942 19579 5376
mp 19505 19577 19580
spec 4149 17 5376
mp 19501 19581 19582
mp 1142 19474 19583
mp 132 19584 5376
mp 19457 19458 19585
intro 19586
mp 19451 19453 19587
intro 19588
intro 19589
intro 19590
gen 19591
gen 19592
gen 19593
mp 4617 19450 19594
intro 19595
+ 1425 1
= 19597 17
imp 19598 89
all 19599
imp 19600 89
* 17 304
= 4937 19602
imp 19603 89
all 19604
imp 19605 89
+ 19602 1
= 19607 5
imp 19608 89
all 19609
imp 19610 89
imp 19611 5707
imp 19606 19612
imp 123 19254
imp 5711 19614
all 19615
* 1 350
spec 140 540 5376
spec 19616 19617 19618
spec 19613 5 19619
mp 4580 19620 5376
= 184 542
imp 19622 89
all 19623
imp 19624 89
imp 19625 1662
all 19626
all 19627
* 127 324
s 19629
+ 19630 1
s 577
* 19632 5
s 19633
= 19631 19634
imp 19635 89
all 19636
imp 19637 89
* 1 19634
+ 19639 19629
= 17 19640
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
imp 19638 19645
imp 19646 89
imp 19647 89
imp 19628 19648
imp 19649 89
imp 19650 89
imp 303 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
= 184 504
imp 19660 89
all 19661
imp 19662 89
imp 19663 1838
all 19664
all 19665
* 142 503
s 19667
+ 19668 1
s 1692
* 19670 5
s 19671
= 19669 19672
imp 19673 89
all 19674
imp 19675 89
* 1 19672
+ 19677 19667
= 17 19678
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 19676 19683
imp 19684 89
imp 19685 89
imp 19666 19686
imp 19687 89
imp 19688 89
imp 303 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 4365 19611
imp 19697 19698
imp 5476 19699
imp 4479 19700
imp 3671 2429
all 19702
all 19703
= 541 3677
imp 19705 89
all 19706
imp 19707 89
+ 3682 142
= 17 19709
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
imp 19708 19714
imp 19715 89
imp 19716 89
imp 19704 19717
imp 19718 89
imp 19719 89
imp 303 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
all 19726
imp 19727 89
imp 2443 123
imp 19728 19729
imp 5648 19730
imp 12631 19731
all 19732
= 2781 127
imp 19734 89
all 19735
imp 19736 89
= 184 2971
imp 19738 89
all 19739
imp 19740 89
imp 19741 4787
all 19742
all 19743
s 504
* 19745 5
s 19746
= 541 19747
imp 19748 89
all 19749
imp 19750 89
* 1 19747
+ 19752 142
= 17 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
imp 19751 19758
imp 19759 89
imp 19760 89
imp 19744 19761
imp 19762 89
imp 19763 89
imp 303 19764
imp 19765 89
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
all 19770
imp 19771 89
imp 19772 19120
imp 19737 19773
imp 12764 19774
all 19775
all 19776
spec 19143 348 19144
spec 19777 17 19778
spec 19733 19617 19779
spec 19701 5 19780
mp 4894 19781 19151
mp 1254 19782 5376
* 127 503
s 19784
+ 19785 1
= 19786 19672
imp 19787 89
all 19788
imp 19789 89
+ 19677 19784
= 17 19791
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 19790 19796
imp 19797 89
imp 19798 89
imp 19666 19799
imp 19800 89
imp 19801 89
imp 303 19802
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
all 19808
imp 19809 89
imp 1852 19810
imp 1178 2429
all 19812
all 19813
* 127 532
s 19815
+ 19816 1
= 19817 1187
imp 19818 89
all 19819
imp 19820 89
+ 1192 19815
= 17 19822
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 19821 19827
imp 19828 89
imp 19829 89
imp 19814 19830
imp 19831 89
imp 19832 89
imp 303 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 16614 19841
all 19842
spec 1330 350 5376
spec 19843 127 19844
spec 19811 1 19845
mp 1760 19846 5376
mp 19659 19783 19847
mp 19077 19848 5376
mp 19601 19621 19849
intro 19850
mp 4580 19851 19164
intro 19852
mp 4576 19853 19172
intro 19854
mp 4583 19855 19180
intro 19856
mp 1760 19857 19188
intro 19858
mp 4586 19859 5376
mp 19223 5376 19860
intro 19861
gen 19862
mp 4588 19060 19863
intro 19864
dne 19865
intro 19866
intro 19867
intro 19868
intro 19869
intro 19870
gen 19871
gen 19872
gen 19873
gen 19874
gen 19875
mp 4611 19596 19876
intro 19877
imp 1691 9224
imp 19879 89
imp 19880 89
imp 303 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
imp 1760 395
imp 19889 19890
imp 4976 19891
imp 3624 558
imp 19893 89
imp 19894 89
imp 303 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 1852 1419
imp 19903 19904
imp 5772 19905
all 19906
imp 482 2429
all 19908
all 19909
= 541 506
imp 19911 89
all 19912
imp 19913 89
+ 511 142
= 17 19915
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
imp 19914 19920
imp 19921 89
imp 19922 89
imp 19910 19923
imp 19924 89
imp 19925 89
imp 303 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 2645 1419
imp 19934 19935
imp 17160 19936
all 19937
all 19938
imp 4790 1613
imp 19940 89
imp 19941 89
imp 303 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 4837 1419
imp 19950 19951
imp 147 19952
all 19953
all 19954
all 19955
spec 1631 142 5376
spec 19956 127 19957
spec 19939 17 19958
spec 19907 5 19959
spec 19892 1 19960
mp 147 19961 5376
mp 1624 19962 5376
mp 1368 19963 5376
mp 1419 16070 19964
spec 7358 1 7359
imp 1760 676
mp 4563 19281 5376
spec 19280 17 19968
spec 19967 1 19969
mp 1368 19970 5376
mp 676 19966 19971
mp 7356 19972 16100
intro 19973
mp 207 19965 19974
intro 19975
intro 19976
intro 19977
intro 19978
gen 19979
gen 19980
gen 19981
gen 19982
gen 19983
mp 4572 19878 19984
intro 19985
imp 714 710
spec 221 5 5376
spec 19987 1 19988
mp 215 19989 5376
imp 4621 471
imp 147 206
imp 19992 89
imp 19991 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
spec 19996 1 5376
intro 5376
mp 4550 5376 20000
mp 132 5376 5376
intro 20002
dne 20003
intro 20004
mp 4551 20001 20005
intro 20006
mp 4554 19999 20007
intro 20008
mp 19998 5376 20009
intro 20010
gen 20011
mp 218 19990 20012
intro 20013
dne 20014
mp 4557 5376 20015
intro 20016
= 18508 5
imp 219 20018
imp 123 429
imp 20020 89
imp 20019 20021
imp 20022 89
spec 4555 0 5376
+ 5 0
= 20025 1
spec 229 1 5376
spec 228 5 20027
mp 219 20028 5376
mp 123 20029 5376
add0 1
law 20031
subst 20026 1 5 20030 20032
intro 20033
mp 20019 5376 20034
mp 20020 20035 18495
intro 20036
mp 20023 20024 20037
intro 20038
mp 4557 5376 20039
intro 20040
mp 215 20017 20041
intro 20042
dne 20043
gen 20044
gen 20045
mp 4559 19986 20046
intro 20047
s 4533
+ 20049 1
= 20050 5
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
s 12466
+ 20056 1
= 20057 5
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
= 8 12466
imp 20063 89
all 20064
imp 20065 89
imp 20062 20066
s 18
spec 3182 20068 5376
spec 20067 1 20069
= 4937 476
imp 20071 89
all 20072
imp 20073 89
spec 196 350 5376
* 304 20049
+ 20076 1
= 20077 476
imp 20078 89
all 20079
imp 20080 89
= 4937 20076
imp 20082 89
all 20083
imp 20084 89
* 324 20056
= 2781 20086
imp 20087 89
all 20088
imp 20089 89
+ 20086 1
= 20091 5
imp 20092 89
all 20093
imp 20094 89
imp 20095 19254
imp 20090 20096
= 4842 17
imp 20098 89
all 20099
imp 20100 89
imp 123 13471
imp 20101 20102
all 20103
s 20068
* 476 20105
spec 140 351 5376
spec 20104 20106 20107
spec 20097 350 20108
s 4481
+ 20110 1
= 20111 20076
imp 20112 89
all 20113
imp 20114 89
= 4937 20110
imp 20116 89
all 20117
imp 20118 89
s 2914
= 2781 20120
imp 20121 89
all 20122
imp 20123 89
+ 20120 1
= 20125 5
imp 20126 89
all 20127
imp 20128 89
imp 20129 19254
imp 20124 20130
spec 20104 20056 20107
spec 20131 20106 20132
= 2406 5
imp 20134 89
all 20135
imp 20136 89
= 2781 6
imp 20138 89
all 20139
imp 20140 89
imp 20137 20141
spec 190 350 5376
spec 20142 12466 20143
mp 4485 20144 5376
mp 20119 20133 20145
+ 351 540
+ 20147 1
= 20148 20076
imp 20149 89
all 20150
imp 20151 89
= 20111 20147
imp 20153 89
all 20154
imp 20155 89
+ 577 351
= 20125 20157
imp 20158 89
all 20159
imp 20160 89
+ 20157 1
= 20162 5
imp 20163 89
all 20164
imp 20165 89
imp 20166 20129
imp 20161 20167
s 2520
+ 20169 1
= 20170 17
imp 20171 89
all 20172
imp 20173 89
= 20170 5
imp 20175 89
all 20176
imp 20177 89
imp 123 20178
imp 20174 20179
all 20180
+ 540 348
spec 140 20056 5376
spec 20181 20182 20183
spec 20168 20106 20184
= 20056 20182
= 20110 1
imp 20187 20129
spec 125 20056 5376
spec 20188 20182 20189
+ 51 14948
= 1 20147
= 20147 1
+ 51 127
+ 15001 20194
+ 51 350
+ 20196 15001
= 20197 1
+ 142 20194
+ 51 20199
+ 350 15001
+ 51 20201
= 20202 663
= 20201 1
+ 51 6225
+ 51 4480
= 20206 663
refl 20205
law 20208
subst 20207 6225 14721 14922 20209
spec 14848 127 14854
subst 20204 20205 14948 20210 20211
refl 20200
law 20213
subst 20203 20199 14948 20212 20214
+ 20196 1
= 20216 14847
+ 14736 1
= 20218 14957
all 20219
spec 23 51 5376
spec 20220 142 20221
spec 20217 20194 20222
subst 20198 20200 20191 20215 20223
+ 15001 348
+ 20196 540
= 20226 20216
= 540 1
+ 127 51
= 143 14382
spec 15 127 5376
spec 20230 51 20231
= 1 15004
= 15004 1
+ 127 0
s 20235
+ 142 0
s 20237
= 20238 208
add0 127
law 20240
refl 20236
law 20242
subst 20239 20235 127 20241 20243
addS 127 0
law 20245
subst 20234 20236 348 20244 20246
refl 20229
law 20248
subst 20233 20229 348 20247 20249
subst 20228 20229 20194 20232 20250
refl 20225
law 20252
subst 20227 348 20194 20251 20253
+ 1 540
= 20147 20255
= 351 1
= 1 15006
= 15006 1
+ 350 0
s 20260
= 20261 208
add0 142
law 20263
refl 20238
law 20265
subst 20262 20237 142 20264 20266
addS 142 0
law 20268
subst 20259 20238 540 20267 20269
refl 15004
law 20271
subst 20258 15004 540 20270 20272
subst 20257 15004 15001 15009 20273
refl 20182
law 20275
subst 20256 540 15001 20274 20276
subst 20193 20225 20195 20254 20277
subst 20193 20195 20191 20224 20278
subst 20192 20182 20191 20279 20276
+ 14948 51
+ 14951 51
= 20282 1
+ 51 14998
+ 51 14999
= 20285 663
refl 20284
law 20287
subst 20286 14998 14948 15015 20288
+ 14951 1
+ 51 14860
= 20290 20291
spec 20220 14721 20221
spec 20292 51 20293
subst 20283 20284 20191 20289 20294
s 14948
= 1 20282
+ 14948 0
s 20298
+ 14951 0
s 20300
= 20301 208
add0 14948
law 20303
refl 20299
law 20305
subst 20302 20298 14948 20304 20306
addS 14948 0
law 20308
subst 20283 20299 20296 20307 20309
refl 20281
law 20311
subst 20297 20281 20296 20310 20312
= 20110 208
refl 20056
law 20315
subst 20314 12466 14948 15039 20316
subst 20187 20296 20281 20313 20317
subst 20187 20281 20191 20295 20318
subst 20187 20191 20182 20280 20319
mp 20186 20190 20320
mp 20156 20185 20321
* 304 348
* 304 183
+ 20323 20324
+ 20325 1
= 20326 20076
imp 20327 89
all 20328
imp 20329 89
= 20148 20325
imp 20331 89
all 20332
imp 20333 89
* 324 540
* 324 348
+ 20335 20336
= 20162 20337
imp 20338 89
all 20339
imp 20340 89
+ 20337 1
= 20342 5
imp 20343 89
all 20344
imp 20345 89
imp 20346 20166
imp 20341 20347
+ 1692 577
+ 20349 1
= 20350 17
imp 20351 89
all 20352
imp 20353 89
= 20350 5
imp 20355 89
all 20356
imp 20357 89
imp 123 20358
imp 20354 20359
all 20360
* 476 183
* 476 6
+ 20362 20363
spec 140 20182 5376
spec 20361 20364 20365
spec 20348 20106 20366
= 541 20324
imp 20368 89
all 20369
imp 20370 89
= 502 20323
imp 20372 89
all 20373
imp 20374 89
= 4937 20335
imp 20376 89
all 20377
imp 20378 89
+ 20335 5
= 20162 20380
imp 20381 89
all 20382
imp 20383 89
imp 19227 20384
imp 20379 20385
* 503 351
= 2781 20387
imp 20388 89
all 20389
imp 20390 89
+ 1692 17
+ 20392 1
+ 20387 5
= 20393 20394
imp 20395 89
all 20396
imp 20397 89
imp 123 20398
imp 20391 20399
all 20400
= 4842 127
imp 20402 89
all 20403
imp 20404 89
+ 542 17
+ 20406 1
= 20407 150
imp 20408 89
all 20409
imp 20410 89
imp 123 20411
imp 20405 20412
all 20413
all 20414
spec 159 540 5376
spec 20415 20362 20416
spec 20401 348 20417
spec 20386 20363 20418
= 17681 476
imp 20420 89
imp 16266 20421
imp 20422 89
imp 20423 89
all 20424
imp 20425 89
imp 12631 20426
imp 20427 89
imp 12627 20428
imp 20429 89
* 324 6
= 4937 20431
imp 20432 89
all 20433
imp 20434 89
imp 20430 20435
imp 12631 20436
= 1955 304
imp 20438 89
imp 836 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 672 20444
imp 20445 89
imp 2166 20446
imp 20447 89
= 2781 4451
imp 20449 89
all 20450
imp 20451 89
imp 20448 20452
imp 672 20453
all 20454
spec 4459 142 5376
spec 20455 476 20456
spec 20437 17 20457
mp 4479 20458 5376
mp 4504 20459 5376
mp 20375 20419 20460
= 17681 350
imp 20462 89
imp 16266 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 12631 20468
imp 20469 89
imp 12627 20470
imp 20471 89
= 502 20431
imp 20473 89
all 20474
imp 20475 89
imp 20472 20476
imp 12631 20477
= 1955 476
imp 20479 89
imp 836 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
imp 672 20485
imp 20486 89
imp 2166 20487
imp 20488 89
= 4937 4451
imp 20490 89
all 20491
imp 20492 89
imp 20489 20493
imp 672 20494
all 20495
spec 4459 127 5376
spec 20496 476 20497
spec 20478 5 20498
mp 4479 20499 5376
mp 4518 20500 5376
mp 20371 20461 20501
mp 20334 20367 20502
= 20364 20106
= 20325 1
imp 20505 20346
spec 125 20364 5376
spec 20506 20106 20507
* 17 476
+ 476 476
+ 20509 20510
+ 1425 20511
= 1 20076
= 20076 1
+ 51 6272
+ 51 20515
* 476 20516
+ 51 6274
+ 51 20518
* 304 20519
= 20520 1
+ 20509 476
+ 1425 20522
+ 476 20523
* 127 304
+ 20525 304
+ 19602 20526
+ 304 20527
= 20528 1
+ 476 20522
+ 1425 20530
+ 304 20526
+ 19602 20532
= 20533 19607
+ 20525 1
+ 304 20535
+ 20525 2406
= 20536 20537
+ 324 8
+ 5 4762
= 20539 20540
all 20541
spec 34 476 5376
spec 20542 20509 20543
spec 20538 476 20544
refl 20531
law 20546
subst 20534 20530 20511 20545 20547
+ 304 19607
+ 19602 2406
= 20549 20550
spec 20542 1425 20543
spec 20551 20522 20552
subst 20529 20531 20512 20548 20553
* 476 51
* 476 20515
+ 20555 20556
* 304 51
* 304 20518
+ 20558 20559
= 20560 1
+ 476 20556
+ 304 20559
= 20563 2406
= 20559 1
+ 1425 20509
+ 476 20566
+ 19602 20525
+ 304 20568
= 20569 1
+ 476 20509
+ 1425 20571
+ 304 20525
+ 19602 20573
= 20574 19607
spec 13526 20509 13527
refl 20572
law 20577
subst 20575 20571 20522 20576 20578
spec 20551 20509 20552
subst 20570 20572 20523 20579 20580
* 476 6272
+ 20555 20582
* 304 6274
+ 20558 20584
= 20585 1
+ 476 20582
+ 304 20584
= 20588 2406
= 20584 1
* 476 17
+ 17243 20591
+ 4506 4492
= 20593 1
+ 1425 20591
+ 19602 4492
= 20596 19607
* 1 304
= 2451 20598
spec 66 476 5376
spec 20599 17 20600
refl 20595
law 20602
subst 20597 20591 20509 20601 20603
+ 1 4492
= 20593 20605
spec 20599 5 20600
refl 20592
law 20608
subst 20606 17243 1425 20607 20609
subst 20594 20595 20566 20604 20610
* 304 25
+ 4506 2451
= 20612 20613
* 324 8
+ 17680 5404
= 20615 20616
all 20617
spec 74 476 5376
spec 20618 5 20619
spec 20614 17 20620
subst 20590 20592 20566 20611 20621
refl 20587
law 20623
subst 20589 20582 20566 20622 20624
+ 1 20584
= 20585 20626
spec 53 476 5376
refl 20583
law 20629
subst 20627 20555 476 20628 20630
subst 20586 20587 20567 20625 20631
* 304 663
+ 20558 2451
= 20633 20634
spec 20618 51 20619
spec 20635 6272 20636
subst 20565 20583 20567 20632 20637
subst 20565 20567 20523 20581 20638
refl 20562
law 20640
subst 20564 20556 20523 20639 20641
+ 1 20559
= 20560 20643
refl 20557
law 20645
subst 20644 20555 476 20628 20646
subst 20561 20562 20524 20642 20647
spec 20635 20515 20636
subst 20521 20557 20524 20648 20649
subst 20521 20524 20512 20554 20650
= 20076 2451
= 20049 1
+ 20515 51
+ 20518 51
= 20655 1
+ 6272 51
+ 51 20657
+ 6274 51
+ 51 20659
= 20660 663
= 20659 1
+ 51 17
+ 5 20663
spec 14762 17 14763
+ 5 16158
+ 17 20229
= 20667 25
spec 6301 51 6302
refl 20666
law 20670
subst 20668 16158 20663 20669 20671
spec 11224 51 11225
subst 20662 20666 20664 20672 20673
subst 20662 20664 20515 20665 20674
refl 20658
law 20676
subst 20661 20657 20515 20675 20677
+ 20518 1
+ 51 11222
= 20679 20680
spec 20220 6272 20221
spec 20681 51 20682
subst 20656 20658 20516 20678 20683
s 20515
= 1 20655
+ 20515 0
s 20687
+ 20518 0
s 20689
= 20690 208
add0 20515
law 20692
refl 20688
law 20694
subst 20691 20687 20515 20693 20695
addS 20515 0
law 20697
subst 20656 20688 20685 20696 20698
refl 20654
law 20700
subst 20686 20654 20685 20699 20701
= 20049 208
= 4533 1
s 6272
= 1 20659
+ 6272 0
s 20707
+ 6274 0
s 20709
= 20710 208
add0 6272
law 20712
refl 20708
law 20714
subst 20711 20707 6272 20713 20715
addS 6272 0
law 20717
subst 20662 20708 20705 20716 20718
refl 20657
law 20720
subst 20706 20657 20705 20719 20721
= 4533 208
refl 20068
law 20724
subst 20723 18 6272 6303 20725
subst 20704 20705 20657 20722 20726
subst 20704 20657 20515 20675 20727
refl 20105
law 20729
subst 20703 20068 20515 20728 20730
subst 20653 20685 20654 20702 20731
subst 20653 20654 20516 20684 20732
refl 20106
law 20734
subst 20652 20105 20516 20733 20735
subst 20514 20517 20512 20651 20736
subst 20513 20106 20512 20737 20735
+ 1425 476
+ 20522 20739
+ 19602 304
+ 20526 20741
= 20742 1
+ 1425 20510
+ 20509 20744
+ 20525 19607
+ 19602 20535
= 20746 20747
* 142 324
+ 20749 8
+ 20749 1
+ 5 20751
= 20750 20752
all 20753
spec 34 20509 5376
spec 20754 1425 20755
spec 20748 20510 20756
+ 476 20739
+ 20509 20758
+ 304 20741
+ 20525 20760
= 20761 20535
spec 20551 476 20552
refl 20759
law 20764
subst 20762 20758 20744 20763 20765
+ 20526 1
= 20767 20537
+ 20749 5
+ 20769 1
= 20770 20750
all 20771
spec 23 20509 5376
spec 20772 476 20773
spec 20768 20739 20774
subst 20743 20759 20745 20766 20775
subst 20743 20745 20512 20757 20776
+ 20522 20363
+ 20526 20324
= 20779 20767
= 20324 1
* 476 14736
* 304 20663
= 20783 1
+ 476 1425
spec 13526 1425 13527
+ 20555 17243
+ 20558 4506
= 20788 1
+ 476 17243
+ 304 4506
= 20791 2406
refl 20790
law 20793
subst 20792 17243 1425 20607 20794
+ 1 4506
= 20788 20796
refl 20787
law 20798
subst 20797 20555 476 20628 20799
subst 20789 20790 20785 20795 20800
spec 20635 5 20636
subst 20784 20787 20785 20801 20802
subst 20784 20785 20739 20786 20803
= 20324 2451
= 183 1
= 16158 1
s 20025
+ 17 0
s 20809
= 20810 208
add0 5
law 20812
refl 20808
law 20814
subst 20811 20025 5 20813 20815
addS 5 0
law 20817
subst 20807 20808 6 20816 20818
subst 16159 14728 6 20819 16164
subst 20806 14728 14736 16162 20820
refl 20363
law 20822
subst 20805 6 14736 20821 20823
subst 20781 20782 20739 20804 20824
refl 20778
law 20826
subst 20780 20363 20739 20825 20827
+ 1 20324
= 20325 20829
= 20323 1
* 476 20663
* 304 20194
= 20833 1
+ 20555 20591
+ 20558 4492
= 20836 1
+ 476 20591
+ 304 4492
= 20839 2406
refl 20838
law 20841
subst 20840 20591 20509 20601 20842
= 20836 20605
refl 20835
law 20845
subst 20844 20555 476 20628 20846
subst 20837 20838 20571 20843 20847
spec 20635 17 20636
subst 20834 20835 20571 20848 20849
subst 20834 20571 20522 20576 20850
= 20323 2451
= 348 1
= 1 20229
= 20229 1
= 20236 208
add0 17
law 20857
refl 20810
law 20859
subst 20856 20809 17 20858 20860
addS 17 0
law 20862
subst 20855 20810 183 20861 20863
refl 16158
law 20865
subst 20854 16158 183 20864 20866
subst 20853 16158 20663 20669 20867
refl 20362
law 20869
subst 20852 183 20663 20868 20870
subst 20831 20832 20522 20851 20871
refl 20364
law 20873
subst 20830 20362 20522 20872 20874
subst 20505 20778 20740 20828 20875
subst 20505 20740 20512 20777 20876
subst 20505 20512 20106 20738 20877
mp 20504 20508 20878
mp 20330 20503 20879
mp 20152 20322 20880
mp 20115 20146 20881
mp 20085 20109 20882
imp 20054 20081
imp 20081 20054
imp 20885 89
imp 20884 20886
= 17668 304
imp 20888 89
imp 16266 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 12631 20894
imp 20895 89
imp 6768 20896
imp 20897 89
= 17681 304
imp 20899 89
all 20900
imp 20901 89
imp 219 20902
imp 20902 219
imp 20904 89
imp 20903 20905
imp 20906 89
imp 20898 20907
imp 12631 20908
* 503 17
+ 20910 1
= 20911 324
imp 20912 89
imp 16310 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 12764 20918
imp 20919 89
imp 6949 20920
imp 20921 89
* 503 5
+ 20923 1
= 20924 324
imp 20925 89
all 20926
imp 20927 89
imp 219 20928
imp 20928 219
imp 20930 89
imp 20929 20931
imp 20932 89
imp 20922 20933
imp 12764 20934
all 20935
= 2149 503
imp 20937 89
imp 2148 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 906 20943
imp 20944 89
imp 1338 20945
imp 20946 89
= 4402 503
imp 20948 89
all 20949
imp 20950 89
imp 219 20951
imp 20951 219
imp 20953 89
imp 20952 20954
imp 20955 89
imp 20947 20956
imp 906 20957
all 20958
all 20959
spec 4474 350 5376
spec 20960 476 20961
spec 20936 1 20962
spec 20909 20105 20963
mp 4479 20964 5376
mp 4532 20965 5376
mp 20884 5376 5376
intro 20967
intro 20968
mp 20887 20966 20969
intro 20970
dne 20971
mp 20054 20972 5376
mp 20081 20883 20973
mp 20074 20075 20974
intro 20975
mp 20055 20070 20976
intro 20977
intro 20978
intro 20979
intro 20980
intro 20981
gen 20982
gen 20983
gen 20984
gen 20985
gen 20986
gen 20987
gen 20988
mp 4549 20048 20989
intro 20990
all 2151
imp 20992 89
= 4402 774
imp 20994 89
all 20995
imp 20996 89
= 162 2180
imp 20998 89
all 20999
imp 21000 89
+ 2180 1
= 21002 5
imp 21003 89
all 21004
imp 21005 89
= 162 5
imp 21007 89
all 21008
imp 21009 89
imp 21006 21010
imp 21001 21011
= 4977 17
imp 21013 89
all 21014
imp 21015 89
= 4977 5
imp 21017 89
all 21018
imp 21019 89
imp 123 21020
imp 21016 21021
all 21022
spec 140 70 5376
spec 21023 69 21024
spec 21012 127 21025
= 162 2086
imp 21027 89
all 21028
imp 21029 89
imp 123 21030
imp 17745 21031
* 350 17
+ 21033 1
= 21034 2054
imp 21035 89
all 21036
imp 21037 89
imp 123 21038
imp 17792 21039
all 21040
+ 20591 1
= 21042 163
imp 21043 89
all 21044
imp 21045 89
imp 123 21046
imp 17225 21047
all 21048
all 21049
spec 172 17 5376
spec 21050 17 21051
spec 21041 1 21052
spec 21032 5 21053
mp 18026 21054 18061
mp 219 21055 5376
mp 20997 21026 21056
imp 2194 89
all 21058
imp 21059 89
imp 785 21060
imp 21061 89
imp 18473 21062
imp 21063 89
all 2192
imp 21065 89
imp 21064 21066
all 20480
imp 21068 89
imp 20489 21069
all 21070
spec 4437 127 5376
spec 21071 17 21072
spec 21067 5 21073
mp 2160 21074 5376
mp 20993 21057 21075
intro 21076
mp 4465 5376 21077
= 541 163
imp 21079 89
all 21080
imp 21081 89
= 502 161
imp 21083 89
all 21084
imp 21085 89
imp 21010 19227
imp 21086 21087
spec 19236 70 19237
spec 21088 127 21089
* 127 183
+ 21091 1
= 21092 163
imp 21093 89
all 21094
imp 21095 89
= 541 21091
imp 21097 89
all 21098
imp 21099 89
* 142 348
= 502 21101
imp 21102 89
all 21103
imp 21104 89
+ 21101 1
= 21106 5
imp 21107 89
all 21108
imp 21109 89
imp 21110 19227
imp 21105 21111
spec 19236 4451 19237
spec 21112 70 21113
* 142 6
= 502 21115
imp 21116 89
all 21117
imp 21118 89
imp 21064 21119
imp 785 21120
spec 20496 17 20497
spec 21121 5 21122
mp 906 21123 5376
mp 2160 21124 5376
mp 21100 21114 21125
= 21106 2086
imp 21127 89
all 21128
imp 21129 89
imp 11750 21130
imp 17745 21131
spec 21041 6 21052
spec 21132 1 21133
mp 18026 21134 18061
imp 219 89
spec 426 5 19452
mp 21136 21137 5376
mp 201 21135 21138
mp 21096 21126 21139
mp 21082 21090 21140
mp 4464 21141 5376
mp 19218 19219 21142
intro 21143
dne 21144
intro 21145
mp 4466 21078 21146
intro 21147
intro 21148
intro 21149
gen 21150
gen 21151
gen 21152
gen 21153
mp 4475 20991 21154
intro 21155
mp 2167 5376 5376
intro 21157
intro 21158
mp 2169 5376 21159
intro 21160
dne 21161
mp 672 21162 5376
+ 5 774
s 21164
+ 21165 1
= 21166 21091
imp 21167 89
all 21168
imp 21169 89
= 541 21165
imp 21171 89
all 21172
imp 21173 89
+ 17 2180
s 21175
= 502 21176
imp 21177 89
all 21178
imp 21179 89
+ 21176 1
= 21181 5
imp 21182 89
all 21183
imp 21184 89
imp 21185 19227
imp 21180 21186
+ 1 69
s 21188
spec 19236 21189 19237
spec 21187 4451 21190
= 348 21189
imp 20228 19227
spec 125 348 5376
spec 21193 21189 21194
= 540 208
= 858 1
+ 1 3383
= 1 21164
= 21164 8
= 391 1495
spec 66 17 5376
spec 21201 5 21202
refl 21188
law 21204
subst 21200 69 3383 21203 21205
subst 21199 21188 21198 21206 21205
+ 3383 1
+ 2308 1
+ 1 2308
= 21209 21210
spec 15 3383 5376
spec 21211 1 21212
= 858 13
refl 1955
law 21215
subst 21214 69 3383 21203 21216
subst 21197 21208 21198 21213 21217
subst 21197 21198 21188 21207 21218
= 1 858
subst 21220 1955 127 5376 21216
subst 6261 1955 21188 21219 21221
refl 348
law 21223
subst 21196 127 21188 21222 21224
mp 21192 21195 21225
mp 21174 21191 21226
+ 127 774
+ 21228 1
= 21229 21091
imp 21230 89
all 21231
imp 21232 89
= 21166 21228
imp 21234 89
all 21235
imp 21236 89
+ 142 2180
= 21181 21238
imp 21239 89
all 21240
imp 21241 89
+ 21238 1
= 21243 5
imp 21244 89
all 21245
imp 21246 89
imp 21247 21185
imp 21242 21248
+ 127 2508
s 21250
+ 21251 1
= 21252 17
imp 21253 89
all 21254
imp 21255 89
= 21252 5
imp 21257 89
all 21258
imp 21259 89
imp 123 21260
imp 21256 21261
all 21262
+ 17 69
spec 140 21189 5376
spec 21263 21264 21265
spec 21249 4451 21266
= 2149 774
imp 21268 89
all 21269
imp 21270 89
= 21181 14877
imp 21272 89
all 21273
imp 21274 89
imp 21006 21275
imp 2237 21276
+ 4533 1
= 21278 888
imp 21279 89
all 21280
imp 21281 89
imp 123 21282
imp 2179 21283
all 21284
spec 4449 1 5376
spec 4448 17 21286
spec 21285 69 21287
spec 21277 69 21288
mp 836 21289 5376
spec 107 69 5376
mp 21271 21290 21291
mp 21237 21267 21292
= 21264 4451
= 21228 1
imp 21295 21247
spec 125 21264 5376
spec 21296 4451 21297
+ 3383 17
= 1 21091
= 21091 1
* 17 14736
* 127 20663
= 21303 1
+ 17 3383
spec 6301 3383 6302
* 17 51
+ 21307 69
* 127 51
+ 21309 774
= 21310 1
= 21228 128
refl 21264
law 21313
subst 21312 69 3383 21203 21314
+ 1 774
= 21310 21316
spec 53 17 5376
refl 21308
law 21319
subst 21317 21307 17 21318 21320
subst 21311 21264 21305 21315 21321
* 127 663
+ 21309 391
= 21323 21324
* 142 8
+ 2086 1381
= 21326 21327
all 21328
spec 74 17 5376
spec 21329 51 21330
spec 21325 5 21331
subst 21304 21308 21305 21322 21332
subst 21304 21305 21299 21306 21333
= 21091 391
refl 4451
law 21336
subst 21335 6 14736 20821 21337
subst 21301 21302 21299 21334 21338
subst 21300 4451 21299 21339 21337
subst 21295 21305 21299 21306 21315
subst 21295 21299 4451 21340 21341
mp 21294 21298 21342
mp 21233 21293 21343
mp 21170 21227 21344
intro 21345
mp 1956 5376 5376
intro 21347
intro 21348
mp 1958 5376 21349
intro 21350
dne 21351
mp 1956 21346 21352
intro 21353
mp 836 5376 5376
intro 21355
intro 21356
mp 1958 5376 21357
intro 21358
dne 21359
mp 836 21354 21360
intro 21361
mp 1959 21362 5376
mp 21100 5376 21363
intro 21364
gen 21365
mp 1961 21163 21366
intro 21367
dne 21368
intro 21369
intro 21370
gen 21371
gen 21372
gen 21373
mp 4460 21156 21374
intro 21375
+ 540 17
+ 21377 1
= 21378 150
imp 21379 89
all 21380
imp 21381 89
= 4440 21377
imp 21383 89
all 21384
imp 21385 89
s 475
+ 21387 1
+ 351 127
= 21388 21389
imp 21390 89
all 21391
imp 21392 89
+ 21389 1
= 21394 5
imp 21395 89
all 21396
imp 21397 89
= 21388 5
imp 21399 89
all 21400
imp 21401 89
imp 21398 21402
imp 21393 21403
+ 1563 1
= 21405 17
imp 21406 89
all 21407
imp 21408 89
= 21405 5
imp 21410 89
all 21411
imp 21412 89
imp 123 21413
imp 21409 21414
all 21415
+ 348 5
s 150
spec 140 21418 5376
spec 21416 21417 21419
spec 21404 25 21420
= 21418 21417
= 4439 1
imp 21423 21402
spec 125 21418 5376
spec 21424 21417 21425
= 1 21377
s 143
= 541 21428
spec 11 127 5376
spec 21429 5 21430
refl 21417
law 21432
subst 21427 21417 21418 21431 21433
mp 21422 21426 21434
mp 21386 21421 21435
= 21394 14877
imp 21437 89
all 21438
imp 21439 89
imp 136 21440
imp 5476 21441
+ 577 17
+ 21443 1
= 21444 888
imp 21445 89
all 21446
imp 21447 89
imp 123 21448
imp 5648 21449
all 21450
= 20393 150
imp 21452 89
all 21453
imp 21454 89
imp 123 21455
imp 19737 21456
all 21457
all 21458
spec 159 348 5376
spec 21459 17 21460
spec 21451 5 21461
spec 21442 1 21462
mp 1254 21463 5376
mp 123 21464 5376
mp 21382 21436 21465
intro 21466
intro 21467
gen 21468
gen 21469
gen 21470
gen 21471
mp 4450 21376 21472
intro 21473
imp 1982 89
all 21475
imp 285 3516
= 1989 350
imp 21478 89
all 21479
imp 21480 89
imp 21481 89
imp 425 21482
imp 21483 89
imp 672 21484
imp 21485 89
imp 21477 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
spec 2004 17 5376
spec 21491 5 21492
spec 2151 1 5376
= 21002 350
imp 21495 89
imp 2189 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 785 21501
imp 21502 89
imp 1746 21503
imp 21504 89
imp 287 3516
+ 1381 5
= 21507 350
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
imp 2148 21512
imp 21513 89
imp 785 21514
imp 21515 89
imp 21506 21516
imp 21517 89
imp 21518 2150
imp 21505 21519
= 21034 476
imp 21521 89
imp 4749 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 4563 21527
imp 21528 89
imp 1883 21529
imp 21530 89
imp 1821 3613
+ 1679 5
= 21533 476
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
imp 2189 21538
imp 21539 89
imp 4563 21540
imp 21541 89
imp 21532 21542
imp 21543 89
imp 21544 2191
imp 21531 21545
all 21546
= 2149 304
imp 21548 89
imp 2148 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 906 21554
imp 21555 89
imp 1338 21556
imp 21557 89
imp 1337 2679
= 1971 304
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 836 21564
imp 21565 89
imp 906 21566
imp 21567 89
imp 21559 21568
imp 21569 89
imp 21570 20479
imp 21558 21571
all 21572
all 21573
spec 2218 127 5376
spec 21574 17 21575
spec 21547 5 21576
spec 21520 1 21577
mp 2160 21578 5376
mp 1982 21579 5376
mp 1956 21494 21580
intro 21581
mp 20993 5376 21582
intro 21583
gen 21584
mp 21476 21493 21585
intro 21586
dne 21587
intro 21588
gen 21589
gen 21590
gen 21591
mp 4438 21474 21592
intro 21593
imp 2404 3516
+ 1865 5
= 21596 350
imp 21597 89
all 21598
imp 21599 89
imp 21600 89
imp 4749 21601
imp 21602 89
imp 4894 21603
imp 21604 89
imp 21595 21605
imp 21606 89
imp 21607 89
all 21608
imp 285 3613
= 1989 476
imp 21611 89
all 21612
imp 21613 89
imp 21614 89
imp 425 21615
imp 21616 89
imp 672 21617
imp 21618 89
imp 21610 21619
imp 21620 89
imp 21621 89
all 21622
imp 21623 89
spec 2004 127 5376
spec 21624 142 21625
= 17 6262
* 2413 532
= 184 21628
imp 21629 89
all 21630
imp 21631 89
imp 21632 498
all 21633
all 21634
* 532 324
s 21636
* 21637 5
s 21638
= 349 21639
imp 21640 89
all 21641
imp 21642 89
* 1 21639
+ 21644 127
= 17 21645
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
imp 21643 21650
imp 21651 89
imp 21652 89
imp 21635 21653
imp 21654 89
imp 21655 89
imp 303 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
= 59 503
imp 21665 89
all 21666
imp 21667 89
imp 257 14435
imp 21668 21669
all 21670
imp 21671 89
imp 4771 21672
imp 21673 89
imp 16338 3143
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
* 503 1
= 21680 5
imp 21681 89
all 21682
imp 21683 89
imp 21684 89
imp 2586 21685
imp 5131 21686
imp 21687 89
imp 21679 21688
imp 21689 89
imp 21690 89
imp 3130 21691
imp 21692 89
imp 21693 89
imp 16324 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21674 21699
imp 21674 89
imp 21701 285
imp 21702 89
imp 21700 21703
imp 21704 89
imp 21705 89
imp 21664 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
all 21712
* 2801 478
= 184 21714
imp 21715 89
all 21716
imp 21717 89
imp 21718 498
all 21719
all 21720
* 478 503
s 21722
* 21723 5
s 21724
= 349 21725
imp 21726 89
all 21727
imp 21728 89
* 1 21725
+ 21730 127
= 17 21731
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
imp 21729 21736
imp 21737 89
imp 21738 89
imp 21721 21739
imp 21740 89
imp 21741 89
imp 303 21742
imp 21743 89
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
imp 21750 3169
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
spec 3178 1559 5376
spec 21758 350 21759
= 127 14147
imp 11474 1821
imp 536 11491
all 21763
all 21764
imp 21765 3601
imp 21766 89
imp 21767 89
imp 303 21768
imp 21769 89
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 21776 3143
imp 21777 89
imp 21778 89
all 21779
imp 21780 89
imp 21781 21688
imp 21782 89
imp 21783 89
imp 3621 21784
imp 21785 89
imp 21786 89
imp 21762 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21674 21792
imp 21701 287
imp 21794 89
imp 21793 21795
imp 21796 89
imp 21797 89
imp 3612 21798
imp 21799 89
imp 21800 89
all 21801
imp 21802 89
imp 21750 5323
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 16420 3143
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
imp 21813 5210
imp 21814 89
imp 21815 89
imp 3130 21816
imp 21817 89
imp 21818 89
imp 16406 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
imp 5142 21824
imp 5223 285
imp 21826 89
imp 21825 21827
imp 21828 89
imp 21829 89
imp 5244 21830
imp 21831 89
imp 21832 89
all 21833
imp 21834 89
imp 21835 14396
imp 21808 21836
* 2830 2413
= 184 21838
imp 21839 89
all 21840
imp 21841 89
imp 21842 498
all 21843
all 21844
s 21628
* 21846 5
s 21847
= 349 21848
imp 21849 89
all 21850
imp 21851 89
* 1 21848
+ 21853 127
= 17 21854
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
imp 21852 21859
imp 21860 89
imp 21861 89
imp 21845 21862
imp 21863 89
imp 21864 89
imp 303 21865
imp 21866 89
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
imp 21873 11465
imp 21874 89
imp 21875 89
all 21876
imp 21877 89
imp 16512 3143
imp 21879 89
imp 21880 89
all 21881
imp 21882 89
imp 21883 11363
imp 21884 89
imp 21885 89
imp 3130 21886
imp 21887 89
imp 21888 89
imp 16498 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 11315 21894
imp 11376 285
imp 21896 89
imp 21895 21897
imp 21898 89
imp 21899 89
imp 5127 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 21905 14253
imp 21878 21906
all 21907
* 2793 324
= 184 21909
imp 21910 89
all 21911
imp 21912 89
imp 21913 498
all 21914
all 21915
* 2801 476
s 21917
* 21918 5
s 21919
= 349 21920
imp 21921 89
all 21922
imp 21923 89
* 1 21920
+ 21925 127
= 17 21926
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
imp 21924 21931
imp 21932 89
imp 21933 89
imp 21916 21934
imp 21935 89
imp 21936 89
imp 303 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 21945 11673
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
imp 16998 3143
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
imp 21955 11572
imp 21956 89
imp 21957 89
imp 3130 21958
imp 21959 89
imp 21960 89
imp 16984 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 5787 21966
imp 5855 285
imp 21968 89
imp 21967 21969
imp 21970 89
imp 21971 89
imp 604 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 21977 4393
imp 21950 21978
all 21979
all 21980
spec 4399 476 5376
mp 2403 21982 5376
spec 21981 142 21983
spec 21908 1 21984
spec 21837 17 21985
mp 21711 21986 5376
mp 21803 21987 5376
+ 21628 304
= 184 21989
imp 21990 89
all 21991
imp 21992 89
imp 21993 498
all 21994
all 21995
+ 21636 350
s 21997
* 21998 5
s 21999
= 349 22000
imp 22001 89
all 22002
imp 22003 89
* 1 22000
+ 22005 127
= 17 22006
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
imp 22004 22011
imp 22012 89
imp 22013 89
imp 21996 22014
imp 22015 89
imp 22016 89
imp 303 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
imp 11474 2404
imp 482 11491
all 22027
all 22028
imp 22029 5181
imp 22030 89
imp 22031 89
imp 303 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
imp 22040 3143
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 22045 21688
imp 22046 89
imp 22047 89
imp 5149 22048
imp 22049 89
imp 22050 89
imp 22026 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
imp 21674 22056
imp 21701 1821
imp 22058 89
imp 22057 22059
imp 22060 89
imp 22061 89
imp 22025 22062
imp 22063 89
imp 22064 89
all 22065
imp 22066 89
+ 21714 324
= 184 22068
imp 22069 89
all 22070
imp 22071 89
imp 22072 498
all 22073
all 22074
+ 21722 476
s 22076
* 22077 5
s 22078
= 349 22079
imp 22080 89
all 22081
imp 22082 89
* 1 22079
+ 22084 127
= 17 22085
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
imp 22083 22090
imp 22091 89
imp 22092 89
imp 22075 22093
imp 22094 89
imp 22095 89
imp 303 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
imp 5147 4486
imp 5097 5165
all 22106
all 22107
imp 22108 5116
imp 22109 89
imp 22110 89
imp 303 22111
imp 22112 89
imp 22113 89
all 22114
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
imp 22119 3143
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
imp 22124 5210
imp 22125 89
imp 22126 89
imp 9560 22127
imp 22128 89
imp 22129 89
imp 22105 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 5142 22135
imp 5223 2404
imp 22137 89
imp 22136 22138
imp 22139 89
imp 22140 89
imp 22104 22141
imp 22142 89
imp 22143 89
all 22144
imp 22145 89
imp 21750 21830
imp 22147 89
imp 22148 89
all 22149
imp 22150 89
imp 22151 6261
imp 22146 22152
+ 21838 503
= 184 22154
imp 22155 89
all 22156
imp 22157 89
imp 22158 498
all 22159
all 22160
s 21989
* 22162 5
s 22163
= 349 22164
imp 22165 89
all 22166
imp 22167 89
* 1 22164
+ 22169 127
= 17 22170
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
imp 22168 22175
imp 22176 89
imp 22177 89
imp 22161 22178
imp 22179 89
imp 22180 89
imp 303 22181
imp 22182 89
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
imp 22189 11465
imp 22190 89
imp 22191 89
all 22192
imp 22193 89
imp 21873 21900
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 22199 119
imp 22194 22200
all 22201
* 2793 2801
+ 22203 324
= 184 22204
imp 22205 89
all 22206
imp 22207 89
imp 22208 498
all 22209
all 22210
+ 21714 476
s 22212
* 22213 5
s 22214
= 349 22215
imp 22216 89
all 22217
imp 22218 89
* 1 22215
+ 22220 127
= 17 22221
imp 22222 89
all 22223
imp 22224 89
imp 22225 89
imp 22219 22226
imp 22227 89
imp 22228 89
imp 22211 22229
imp 22230 89
imp 22231 89
imp 303 22232
imp 22233 89
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
imp 22240 11673
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
= 184 22203
imp 22246 89
all 22247
imp 22248 89
imp 22249 498
all 22250
all 22251
s 21714
* 22253 5
s 22254
= 349 22255
imp 22256 89
all 22257
imp 22258 89
* 1 22255
+ 22260 127
= 17 22261
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
imp 22259 22266
imp 22267 89
imp 22268 89
imp 22252 22269
imp 22270 89
imp 22271 89
imp 303 22272
imp 22273 89
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
all 22278
imp 22279 89
imp 22280 21972
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 22285 119
imp 22245 22286
all 22287
all 22288
imp 4491 22289
* 6374 503
+ 22291 324
= 184 22292
imp 22293 89
all 22294
imp 22295 89
imp 22296 498
all 22297
all 22298
* 2830 304
+ 22300 476
s 22301
* 22302 5
s 22303
= 349 22304
imp 22305 89
all 22306
imp 22307 89
* 1 22304
+ 22309 127
= 17 22310
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
imp 22308 22315
imp 22316 89
imp 22317 89
imp 22299 22318
imp 22319 89
imp 22320 89
imp 303 22321
imp 22322 89
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
all 22327
imp 22328 89
imp 22329 15748
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
= 184 22291
imp 22335 89
all 22336
imp 22337 89
imp 22338 498
all 22339
all 22340
s 22300
* 22342 5
s 22343
= 349 22344
imp 22345 89
all 22346
imp 22347 89
* 1 22344
+ 22349 127
= 17 22350
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
imp 22348 22355
imp 22356 89
imp 22357 89
imp 22341 22358
imp 22359 89
imp 22360 89
imp 303 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22369 11849
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 22374 119
imp 22334 22375
all 22376
all 22377
imp 16266 22378
all 22379
spec 3950 476 5376
spec 22380 142 22381
spec 22290 5 22382
+ 2451 17
= 22384 476
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
imp 308 22389
= 5 350
imp 4486 22391
imp 22390 89
imp 4479 22393
imp 22394 89
imp 22392 22395
mp 22394 5376 5376
intro 22397
intro 22398
mp 22396 5376 22399
intro 22400
dne 22401
spec 13711 476 13712
mp 13709 22403 17727
mp 2392 5376 5376
intro 22405
intro 22406
mp 2402 5376 22407
intro 22408
dne 22409
mp 2392 22404 22410
mp 4479 22402 22411
mp 308 5376 5376
intro 22413
intro 22414
mp 22390 22412 22415
intro 22416
dne 22417
mp 308 22383 22418
spec 22202 127 22419
spec 22153 1 22420
imp 1174 22141
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
+ 4899 5
+ 16194 17
= 1 22428
imp 22396 89
imp 6767 2679
+ 5404 5
= 22432 304
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
imp 4491 22437
imp 22438 89
imp 12631 22439
imp 22440 89
imp 22431 22441
imp 22442 89
imp 22443 16196
imp 16279 22444
imp 6948 2397
+ 21680 5
= 22447 324
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 16266 22452
imp 22453 89
imp 12764 22454
imp 22455 89
imp 22446 22456
imp 22457 89
imp 22458 20899
imp 20922 22459
all 22460
imp 1337 14435
= 1971 503
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
imp 836 22467
imp 22468 89
imp 906 22469
imp 22470 89
imp 22462 22471
imp 22472 89
= 1955 324
imp 22473 22474
imp 20947 22475
all 22476
all 22477
spec 2218 350 5376
spec 22478 476 22479
spec 22461 142 22480
spec 22445 5 22481
mp 16206 22482 5376
mp 22430 22483 5376
refl 22427
law 22485
subst 22429 22427 350 22484 22486
subst 22426 350 22427 22487 5376
mp 22067 22421 22488
mp 21711 22489 5376
subst 6261 1 14147 21988 22490
mp 21761 5376 22491
intro 22492
gen 22493
mp 21713 21760 22494
intro 22495
dne 22496
mp 21627 5376 22497
intro 22498
gen 22499
mp 21609 21626 22500
intro 22501
dne 22502
intro 22503
intro 22504
gen 22505
gen 22506
intro 22507
intro 22508
gen 22509
gen 22510
gen 22511
mp 4432 21594 22512
intro 22513
* 503 542
= 184 22515
imp 22516 89
all 22517
imp 22518 89
imp 22519 498
all 22520
all 22521
* 304 577
s 22523
* 22524 5
s 22525
= 349 22526
imp 22527 89
all 22528
imp 22529 89
* 1 22526
+ 22531 127
= 17 22532
imp 22533 89
all 22534
imp 22535 89
imp 22536 89
imp 22530 22537
imp 22538 89
imp 22539 89
imp 22522 22540
imp 22541 89
imp 22542 89
imp 303 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22551 3724
imp 22552 89
imp 22553 89
all 22554
imp 22555 89
imp 19625 498
all 22557
all 22558
= 349 19634
imp 22560 89
all 22561
imp 22562 89
+ 19639 127
= 17 22564
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
imp 22563 22569
imp 22570 89
imp 22571 89
imp 22559 22572
imp 22573 89
imp 22574 89
imp 303 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 4387
imp 22584 89
imp 22585 89
all 22586
imp 22587 89
+ 1 183
= 5 22589
imp 22588 22590
imp 22556 22591
all 22592
all 22593
imp 4397 22594
all 22595
* 324 0
= 184 22597
imp 22598 89
all 22599
imp 22600 89
imp 22601 498
all 22602
all 22603
* 476 0
s 22605
* 22606 5
s 22607
= 349 22608
imp 22609 89
all 22610
imp 22611 89
* 1 22608
+ 22613 127
= 17 22614
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
imp 22612 22619
imp 22620 89
imp 22621 89
imp 22604 22622
imp 22623 89
imp 22624 89
imp 303 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 3550
imp 22634 89
imp 22635 89
all 22636
imp 22637 89
imp 2723 3577
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
= 5 18508
imp 22643 22644
imp 22638 22645
all 22646
all 22647
ind 4397
= 1 20025
refl 18508
law 22651
subst 22650 18508 1 20032 22652
imp 2723 3550
imp 22654 89
imp 22655 89
all 22656
imp 22657 89
imp 2723 3661
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 2723 4387
imp 22664 89
imp 22665 89
all 22666
imp 22667 89
imp 22668 2195
imp 22663 22669
imp 2723 3878
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 2723 3938
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
imp 22680 119
imp 22675 22681
all 22682
imp 22643 119
imp 22658 22684
all 22685
all 22686
spec 3587 0 5376
spec 22687 17 22688
spec 22683 5 22689
spec 22670 1 22690
imp 1174 3661
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
mul0 17
law 22697
subst 22696 18425 0 22698 5376
mp 22658 22691 22699
mp 22643 22700 5376
subst 2195 1 18508 22653 22701
intro 22702
intro 22703
gen 22704
gen 22705
mp 22648 22649 22706
imp 3943 89
all 22708
* 478 532
= 184 22710
imp 22711 89
all 22712
imp 22713 89
imp 22714 498
all 22715
all 22716
s 4309
* 22718 5
s 22719
= 349 22720
imp 22721 89
all 22722
imp 22723 89
* 1 22720
+ 22725 127
= 17 22726
imp 22727 89
all 22728
imp 22729 89
imp 22730 89
imp 22724 22731
imp 22732 89
imp 22733 89
imp 22717 22734
imp 22735 89
imp 22736 89
imp 303 22737
imp 22738 89
imp 22739 89
all 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22745 3169
imp 22746 89
imp 22747 89
all 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
spec 3178 774 5376
spec 22753 127 22754
+ 5 348
= 17 22756
imp 4801 3143
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 22762 5547
imp 22763 89
imp 22764 89
imp 3130 22765
imp 22766 89
imp 22767 89
imp 4767 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 2403 22773
imp 5425 285
imp 22775 89
imp 22774 22776
imp 22777 89
imp 22778 89
imp 3612 22779
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
all 22785
imp 5244 3169
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
spec 3178 127 5376
spec 22794 142 22795
+ 17 540
= 127 22797
= 577 0
imp 22799 285
= 64 1692
imp 22801 89
imp 4837 22802
imp 22803 89
imp 22804 89
all 22805
imp 22806 89
imp 22799 89
imp 22808 5409
imp 4771 22809
imp 22810 89
imp 22807 22811
imp 22812 89
imp 22813 89
imp 22800 22814
imp 22815 89
imp 22816 89
imp 4823 22817
imp 22818 89
imp 22819 89
all 22820
imp 22821 89
imp 2403 22822
imp 22823 5427
imp 22824 89
imp 22825 89
all 22826
= 1692 0
imp 22828 285
= 64 542
imp 22830 89
imp 378 22831
imp 22832 89
imp 22833 89
all 22834
imp 22835 89
imp 22828 89
imp 22837 396
imp 389 22838
imp 22839 89
imp 22836 22840
imp 22841 89
imp 22842 89
imp 22829 22843
imp 22844 89
imp 22845 89
imp 286 22846
imp 22847 89
imp 22848 89
all 22849
imp 22850 89
imp 280 22851
imp 22852 414
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
spec 1409 540 5376
spec 22857 350 22858
+ 127 351
= 142 22860
= 350 1
+ 25 51
+ 13 51
+ 142 577
= 22864 22865
imp 17448 3143
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
imp 22871 21688
imp 22872 89
imp 22873 89
imp 3524 22874
imp 22875 89
imp 22876 89
imp 17746 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
imp 21674 22882
imp 21701 1337
imp 22884 89
imp 22883 22885
imp 22886 89
imp 22887 89
imp 5244 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
* 2413 478
= 184 22894
imp 22895 89
all 22896
imp 22897 89
imp 22898 498
all 22899
all 22900
s 3817
* 22902 5
s 22903
= 349 22904
imp 22905 89
all 22906
imp 22907 89
* 1 22904
+ 22909 127
= 17 22910
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
imp 22908 22915
imp 22916 89
imp 22917 89
imp 22901 22918
imp 22919 89
imp 22920 89
imp 303 22921
imp 22922 89
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
all 22927
imp 22928 89
imp 22929 21798
imp 22930 89
imp 22931 89
all 22932
imp 22933 89
* 2801 2413
= 184 22935
imp 22936 89
all 22937
imp 22938 89
imp 22939 498
all 22940
all 22941
s 22710
* 22943 5
s 22944
= 349 22945
imp 22946 89
all 22947
imp 22948 89
* 1 22945
+ 22950 127
= 17 22951
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
imp 22949 22956
imp 22957 89
imp 22958 89
imp 22942 22959
imp 22960 89
imp 22961 89
imp 303 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 22970 5228
imp 22971 89
imp 22972 89
all 22973
imp 22974 89
imp 5127 21830
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
= 127 14252
imp 22980 22981
imp 22975 22982
* 2830 2801
= 184 22984
imp 22985 89
all 22986
imp 22987 89
imp 22988 498
all 22989
all 22990
s 22894
* 22992 5
s 22993
= 349 22994
imp 22995 89
all 22996
imp 22997 89
* 1 22994
+ 22999 127
= 17 23000
imp 23001 89
all 23002
imp 23003 89
imp 23004 89
imp 22998 23005
imp 23006 89
imp 23007 89
imp 22991 23008
imp 23009 89
imp 23010 89
imp 303 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 11465
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 7701 21900
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
= 5 12222
imp 23029 23030
imp 23024 23031
all 23032
spec 23033 17 5376
spec 22983 5 23034
mp 22934 23035 5376
mp 22893 23036 5376
subst 1969 17 14808 23037 17955
+ 17 476
+ 23039 5
+ 23040 51
+ 1 577
= 23041 23042
imp 19741 498
all 23044
all 23045
= 349 19747
imp 23047 89
all 23048
imp 23049 89
+ 19752 127
= 17 23051
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
imp 23050 23056
imp 23057 89
imp 23058 89
imp 23046 23059
imp 23060 89
imp 23061 89
imp 303 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
imp 23070 22062
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 5127 5281
imp 23076 89
imp 23077 89
all 23078
imp 23079 89
= 184 2838
imp 23081 89
all 23082
imp 23083 89
imp 23084 498
all 23085
all 23086
s 3667
* 23088 5
s 23089
= 349 23090
imp 23091 89
all 23092
imp 23093 89
* 1 23090
+ 23095 127
= 17 23096
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
imp 23094 23101
imp 23102 89
imp 23103 89
imp 23087 23104
imp 23105 89
imp 23106 89
imp 303 23107
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
imp 23115 22141
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 16366 22831
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 22837 21685
imp 5131 23126
imp 23127 89
imp 23125 23128
imp 23129 89
imp 23130 89
imp 22829 23131
imp 23132 89
imp 23133 89
imp 16352 23134
imp 23135 89
imp 23136 89
all 23137
imp 23138 89
imp 21674 23139
imp 21701 206
imp 23141 89
imp 23140 23142
imp 23143 89
= 142 25
imp 23144 23145
imp 23120 23146
imp 23080 23147
imp 7701 11381
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
= 184 2802
imp 23154 89
all 23155
imp 23156 89
imp 23157 498
all 23158
all 23159
s 2971
* 23161 5
s 23162
= 349 23163
imp 23164 89
all 23165
imp 23166 89
* 1 23163
+ 23168 127
= 17 23169
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 23167 23174
imp 23175 89
imp 23176 89
imp 23160 23177
imp 23178 89
imp 23179 89
imp 303 23180
imp 23181 89
imp 23182 89
all 23183
imp 23184 89
imp 23185 89
all 23186
imp 23187 89
imp 23188 11465
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
= 542 0
imp 23194 285
= 64 504
imp 23196 89
imp 16456 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 23194 89
imp 23203 5207
imp 5201 23204
imp 23205 89
imp 23202 23206
imp 23207 89
imp 23208 89
imp 23195 23209
imp 23210 89
imp 23211 89
imp 16442 23212
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
imp 5142 23217
imp 5223 206
imp 23219 89
imp 23218 23220
imp 23221 89
= 5 128
imp 23222 23223
imp 23193 23224
imp 23153 23225
all 23226
imp 9641 11631
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
= 184 6382
imp 23233 89
all 23234
imp 23235 89
imp 23236 498
all 23237
all 23238
s 2838
* 23240 5
s 23241
= 349 23242
imp 23243 89
all 23244
imp 23245 89
* 1 23242
+ 23247 127
= 17 23248
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 23246 23253
imp 23254 89
imp 23255 89
imp 23239 23256
imp 23257 89
imp 23258 89
imp 303 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23267 11673
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
= 504 0
imp 23273 285
= 64 3667
imp 23275 89
imp 16548 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 23273 89
imp 23282 11360
imp 5776 23283
imp 23284 89
imp 23281 23285
imp 23286 89
imp 23287 89
imp 23274 23288
imp 23289 89
imp 23290 89
imp 16534 23291
imp 23292 89
imp 23293 89
all 23294
imp 23295 89
imp 11315 23296
imp 11376 206
imp 23298 89
imp 23297 23299
imp 23300 89
imp 23301 3759
imp 23272 23302
imp 23232 23303
all 23304
all 23305
imp 9881 3661
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
= 184 6532
imp 23312 89
all 23313
imp 23314 89
imp 23315 498
all 23316
all 23317
s 2802
* 23319 5
s 23320
= 349 23321
imp 23322 89
all 23323
imp 23324 89
* 1 23321
+ 23326 127
= 17 23327
imp 23328 89
all 23329
imp 23330 89
imp 23331 89
imp 23325 23332
imp 23333 89
imp 23334 89
imp 23318 23335
imp 23336 89
imp 23337 89
imp 303 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
all 23344
imp 23345 89
imp 23346 3724
imp 23347 89
imp 23348 89
all 23349
imp 23350 89
= 3667 0
imp 23352 285
= 64 2971
imp 23354 89
imp 1676 23355
imp 23356 89
imp 23357 89
all 23358
imp 23359 89
imp 23352 89
imp 23361 1684
imp 1646 23362
imp 23363 89
imp 23360 23364
imp 23365 89
imp 23366 89
imp 23353 23367
imp 23368 89
imp 23369 89
imp 3433 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 3522 23375
imp 23376 3756
imp 23377 89
imp 23378 3759
imp 23351 23379
imp 23311 23380
all 23381
all 23382
all 23383
spec 3766 350 5376
spec 23384 476 23385
spec 23306 5 23386
spec 23227 127 23387
spec 23148 1 23388
mp 22893 23389 5376
mp 23075 23390 5376
mp 22825 23391 5376
subst 3516 127 8 23392 9316
= 23041 1
+ 1 14808
+ 51 23395
+ 8 351
+ 18 577
= 1 23398
= 23398 1
+ 13 20196
+ 6272 13522
= 23402 1
+ 1 14809
spec 14958 14808 14960
+ 5 20196
+ 1 23406
+ 17 13522
+ 5 23408
= 23409 8
spec 14762 350 14763
refl 23407
law 23412
subst 23410 23406 14809 23411 23413
= 15046 31
spec 22 5 14989
spec 23415 20196 23416
subst 23403 23407 23404 23414 23417
subst 23403 23404 23396 23405 23418
+ 13 351
+ 6272 577
= 23421 15046
= 577 1
= 1815 14252
spec 15 350 5376
spec 23424 51 23425
= 1 13525
= 13525 1
= 13533 208
add0 350
law 23430
refl 20261
law 23432
subst 23429 20260 350 23431 23433
addS 350 0
law 23435
subst 23428 20261 351 23434 23436
refl 15006
law 23438
subst 23427 15006 351 23437 23439
subst 23423 15006 20196 23426 23440
refl 23420
law 23442
subst 23422 351 20196 23441 23443
= 23398 23042
spec 16160 1 16161
refl 23397
law 23447
subst 23445 8 13 23446 23448
subst 23400 23420 23401 23444 23449
subst 23400 23401 23396 23419 23450
subst 23399 23397 23396 23451 23448
+ 23395 51
+ 5 23039
+ 23454 51
= 23455 1
+ 14808 51
+ 1 23457
+ 23039 51
+ 5 23459
= 23460 8
= 23459 1
+ 5 15006
+ 17 13525
= 23464 25
refl 23463
law 23466
subst 23465 15006 20196 23426 23467
+ 23039 1
+ 17 1815
= 23469 23470
spec 6318 350 6319
spec 23471 51 23472
subst 23462 23463 23406 23468 23473
subst 23462 23406 14809 23411 23474
refl 23458
law 23476
subst 23461 23457 14809 23475 23477
+ 23454 1
+ 5 23469
= 23479 23480
spec 22 14808 14989
spec 23481 51 23482
subst 23456 23458 23404 23478 23483
subst 23456 23404 23396 23405 23484
= 23041 4175
+ 14808 1
= 23040 1
+ 5 14238
spec 32 350 14755
+ 17 17161
= 23491 25
spec 23424 1 23425
refl 14818
law 23494
subst 23492 1740 14238 23493 23495
spec 23471 1 23472
subst 23488 14818 23489 23496 23497
subst 23488 23489 23395 23490 23498
+ 23487 51
refl 23500
law 23501
subst 23486 23487 23395 23499 23502
subst 23394 23453 23396 23485 23503
subst 23394 23396 23397 23452 23504
subst 23043 8 127 23393 23505
subst 22866 14808 17 23038 23506
* 2413 2971
= 184 23508
imp 23509 89
all 23510
imp 23511 89
imp 23512 498
all 23513
all 23514
s 4185
* 23516 5
s 23517
= 349 23518
imp 23519 89
all 23520
imp 23521 89
* 1 23518
+ 23523 127
= 17 23524
imp 23525 89
all 23526
imp 23527 89
imp 23528 89
imp 23522 23529
imp 23530 89
imp 23531 89
imp 23515 23532
imp 23533 89
imp 23534 89
imp 303 23535
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
all 23541
imp 23542 89
imp 11474 4486
imp 17558 3143
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 23549 21688
imp 23550 89
imp 23551 89
imp 9560 23552
imp 23553 89
imp 23554 89
imp 23544 23555
imp 23556 89
imp 23557 89
all 23558
imp 23559 89
imp 21674 23560
imp 21701 2404
imp 23562 89
imp 23561 23563
imp 23564 89
imp 23565 89
imp 23543 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
* 2801 2838
= 184 23572
imp 23573 89
all 23574
imp 23575 89
imp 23576 498
all 23577
all 23578
* 478 3667
s 23580
* 23581 5
s 23582
= 349 23583
imp 23584 89
all 23585
imp 23586 89
* 1 23583
+ 23588 127
= 17 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23587 23594
imp 23595 89
imp 23596 89
imp 23579 23597
imp 23598 89
imp 23599 89
imp 303 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 5147 6767
imp 2967 5165
all 23610
all 23611
imp 23612 7690
imp 23613 89
imp 23614 89
imp 303 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
imp 23623 3143
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
imp 23628 5210
imp 23629 89
imp 23630 89
imp 9771 23631
imp 23632 89
imp 23633 89
imp 23609 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 5142 23639
imp 5223 4486
imp 23641 89
imp 23640 23642
imp 23643 89
imp 23644 89
imp 23608 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
+ 128 51
= 350 23651
imp 23144 23652
imp 22975 23653
imp 23650 23654
* 2830 2802
= 184 23656
imp 23657 89
all 23658
imp 23659 89
imp 23660 498
all 23661
all 23662
s 23508
* 23664 5
s 23665
= 349 23666
imp 23667 89
all 23668
imp 23669 89
* 1 23666
+ 23671 127
= 17 23672
imp 23673 89
all 23674
imp 23675 89
imp 23676 89
imp 23670 23677
imp 23678 89
imp 23679 89
imp 23663 23680
imp 23681 89
imp 23682 89
imp 303 23683
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 11319 6948
imp 2834 11335
all 23693
all 23694
imp 23695 9374
imp 23696 89
imp 23697 89
imp 303 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
imp 23706 3143
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 11363
imp 23712 89
imp 23713 89
imp 9996 23714
imp 23715 89
imp 23716 89
imp 23692 23717
imp 23718 89
imp 23719 89
all 23720
imp 23721 89
imp 11315 23722
imp 11376 6767
imp 23724 89
imp 23723 23725
imp 23726 89
imp 23727 89
imp 23691 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
= 476 4298
imp 23222 23734
imp 23024 23735
imp 23733 23736
all 23737
* 2793 6382
= 184 23739
imp 23740 89
all 23741
imp 23742 89
imp 23743 498
all 23744
all 23745
s 23572
* 23747 5
s 23748
= 349 23749
imp 23750 89
all 23751
imp 23752 89
* 1 23749
+ 23754 127
= 17 23755
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
imp 23753 23760
imp 23761 89
imp 23762 89
imp 23746 23763
imp 23764 89
imp 23765 89
imp 303 23766
imp 23767 89
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 23774 11631
imp 23775 89
imp 23776 89
all 23777
imp 23778 89
* 2793 2830
= 184 23780
imp 23781 89
all 23782
imp 23783 89
imp 23784 498
all 23785
all 23786
s 22935
* 23788 5
s 23789
= 349 23790
imp 23791 89
all 23792
imp 23793 89
* 1 23790
+ 23795 127
= 17 23796
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
imp 23794 23801
imp 23802 89
imp 23803 89
imp 23787 23804
imp 23805 89
imp 23806 89
imp 303 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
all 23813
imp 23814 89
imp 23815 11673
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23301 4299
imp 23820 23821
imp 23779 23822
all 23823
all 23824
* 6374 504
= 184 23826
imp 23827 89
all 23828
imp 23829 89
imp 23830 498
all 23831
all 23832
* 2830 1692
s 23834
* 23835 5
s 23836
= 349 23837
imp 23838 89
all 23839
imp 23840 89
* 1 23837
+ 23842 127
= 17 23843
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
imp 23841 23848
imp 23849 89
imp 23850 89
imp 23833 23851
imp 23852 89
imp 23853 89
imp 303 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 23862 15706
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 22369 15748
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 5824 4272
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 4278 5839
imp 5833 23878
imp 23879 89
imp 23877 23880
imp 23881 89
imp 23882 89
imp 4270 23883
imp 23884 89
imp 23885 89
imp 5793 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 5787 23891
imp 23892 5857
imp 23893 89
imp 23894 4299
imp 23872 23895
imp 23867 23896
all 23897
all 23898
all 23899
imp 21674 23900
spec 4307 476 5376
spec 23901 350 23902
mp 2403 23903 5376
spec 23825 142 23904
spec 23738 17 23905
spec 23655 1 23906
mp 23571 23907 5376
mp 22934 23908 5376
mp 22825 23909 5376
subst 22862 22863 22860 23507 23910
mp 22861 5376 23911
intro 23912
gen 23913
mp 22827 22859 23914
intro 23915
dne 23916
mp 22798 5376 23917
intro 23918
gen 23919
mp 22786 22796 23920
intro 23921
dne 23922
mp 22757 5376 23923
intro 23924
gen 23925
mp 22709 22755 23926
intro 23927
dne 23928
intro 23929
intro 23930
gen 23931
gen 23932
intro 23933
gen 23934
mp 22596 22707 23935
intro 23936
gen 23937
mp 4400 22514 23938
intro 23939
= 350 208
imp 23941 89
all 23942
spec 763 142 5376
mp 1646 5376 5376
intro 23945
intro 23946
mp 3618 5376 23947
intro 23948
dne 23949
mp 1646 19283 23950
mp 4563 23944 23951
+ 18 51
= 127 23953
+ 22894 304
= 184 23955
imp 23956 89
all 23957
imp 23958 89
imp 23959 498
all 23960
all 23961
+ 3817 350
s 23963
* 23964 5
s 23965
= 349 23966
imp 23967 89
all 23968
imp 23969 89
* 1 23966
+ 23971 127
= 17 23972
imp 23973 89
all 23974
imp 23975 89
imp 23976 89
imp 23970 23977
imp 23978 89
imp 23979 89
imp 23962 23980
imp 23981 89
imp 23982 89
imp 303 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 21706
imp 23992 89
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
all 23997
+ 22935 324
= 184 23999
imp 24000 89
all 24001
imp 24002 89
imp 24003 498
all 24004
all 24005
+ 22710 476
s 24007
* 24008 5
s 24009
= 349 24010
imp 24011 89
all 24012
imp 24013 89
* 1 24010
+ 24015 127
= 17 24016
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 24014 24021
imp 24022 89
imp 24023 89
imp 24006 24024
imp 24025 89
imp 24026 89
imp 303 24027
imp 24028 89
imp 24029 89
all 24030
imp 24031 89
imp 24032 89
all 24033
imp 24034 89
imp 24035 3169
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
spec 3178 4750 5376
spec 24043 350 24044
+ 2505 51
= 142 24046
= 4193 0
imp 24048 285
= 64 22515
imp 24050 89
imp 16366 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24048 89
imp 24057 21685
imp 5131 24058
imp 24059 89
imp 24056 24060
imp 24061 89
imp 24062 89
imp 24049 24063
imp 24064 89
imp 24065 89
imp 16352 24066
imp 24067 89
imp 24068 89
all 24069
imp 24070 89
imp 21674 24071
imp 24072 23142
imp 24073 89
imp 24074 89
all 24075
= 22515 0
imp 24077 285
= 64 4185
imp 24079 89
imp 378 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
imp 24077 89
imp 24086 396
imp 389 24087
imp 24088 89
imp 24085 24089
imp 24090 89
imp 24091 89
imp 24078 24092
imp 24093 89
imp 24094 89
imp 286 24095
imp 24096 89
imp 24097 89
all 24098
imp 24099 89
imp 280 24100
imp 24101 414
imp 24102 89
imp 24103 89
all 24104
imp 24105 89
* 476 351
spec 1409 24107 5376
spec 24106 476 24108
+ 6225 51
= 350 24110
+ 4480 51
= 13 24112
imp 22970 22141
imp 24114 89
imp 24115 89
all 24116
imp 24117 89
imp 24035 5323
imp 24119 89
imp 24120 89
all 24121
imp 24122 89
+ 22984 503
= 184 24124
imp 24125 89
all 24126
imp 24127 89
imp 24128 498
all 24129
all 24130
s 23955
* 24132 5
s 24133
= 349 24134
imp 24135 89
all 24136
imp 24137 89
* 1 24134
+ 24139 127
= 17 24140
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 24138 24145
imp 24146 89
imp 24147 89
imp 24131 24148
imp 24149 89
imp 24150 89
imp 303 24151
imp 24152 89
imp 24153 89
all 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
imp 24159 11423
imp 24160 89
imp 24161 89
all 24162
imp 24163 89
imp 23019 21900
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
imp 24169 2195
imp 24164 24170
+ 23780 532
= 184 24172
imp 24173 89
all 24174
imp 24175 89
imp 24176 498
all 24177
all 24178
s 23999
* 24180 5
s 24181
= 349 24182
imp 24183 89
all 24184
imp 24185 89
* 1 24182
+ 24187 127
= 17 24188
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
imp 24186 24193
imp 24194 89
imp 24195 89
imp 24179 24196
imp 24197 89
imp 24198 89
imp 303 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
imp 24204 89
all 24205
imp 24206 89
imp 24207 11673
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 23815 21972
imp 24213 89
imp 24214 89
all 24215
imp 24216 89
imp 24217 119
imp 24212 24218
all 24219
* 6374 2793
+ 24221 324
= 184 24222
imp 24223 89
all 24224
imp 24225 89
imp 24226 498
all 24227
all 24228
+ 22984 476
s 24230
* 24231 5
s 24232
= 349 24233
imp 24234 89
all 24235
imp 24236 89
* 1 24233
+ 24238 127
= 17 24239
imp 24240 89
all 24241
imp 24242 89
imp 24243 89
imp 24237 24244
imp 24245 89
imp 24246 89
imp 24229 24247
imp 24248 89
imp 24249 89
imp 303 24250
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 24258 15748
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
= 184 24221
imp 24264 89
all 24265
imp 24266 89
imp 24267 498
all 24268
all 24269
s 22984
* 24271 5
s 24272
= 349 24273
imp 24274 89
all 24275
imp 24276 89
* 1 24273
+ 24278 127
= 17 24279
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
imp 24277 24284
imp 24285 89
imp 24286 89
imp 24270 24287
imp 24288 89
imp 24289 89
imp 303 24290
imp 24291 89
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
all 24296
imp 24297 89
imp 24298 11849
imp 24299 89
imp 24300 89
all 24301
imp 24302 89
imp 24303 119
imp 24263 24304
all 24305
all 24306
imp 16266 24307
* 5794 503
+ 24309 324
= 184 24310
imp 24311 89
all 24312
imp 24313 89
imp 24314 498
all 24315
all 24316
* 2793 304
+ 24318 476
s 24319
* 24320 5
s 24321
= 349 24322
imp 24323 89
all 24324
imp 24325 89
* 1 24322
+ 24327 127
= 17 24328
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
imp 24326 24333
imp 24334 89
imp 24335 89
imp 24317 24336
imp 24337 89
imp 24338 89
imp 303 24339
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24347 15215
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
= 184 24309
imp 24353 89
all 24354
imp 24355 89
imp 24356 498
all 24357
all 24358
s 24318
* 24360 5
s 24361
= 349 24362
imp 24363 89
all 24364
imp 24365 89
* 1 24362
+ 24367 127
= 17 24368
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
imp 24366 24373
imp 24374 89
imp 24375 89
imp 24359 24376
imp 24377 89
imp 24378 89
imp 303 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
all 24385
imp 24386 89
imp 24387 15170
imp 24388 89
imp 24389 89
all 24390
imp 24391 89
imp 24392 119
imp 24352 24393
all 24394
all 24395
imp 16310 24396
all 24397
spec 3950 304 5376
spec 24398 476 24399
spec 24308 17 24400
subst 14435 304 183 5376 14719
spec 107 183 5376
subst 4601 183 304 24402 24403
mp 18626 24401 24404
spec 24220 5 24405
spec 24171 142 24406
mp 24123 24407 5376
mp 24118 24408 5376
subst 274 5 142 24409 5462
= 1740 24112
imp 22828 1821
imp 21776 22831
imp 24413 89
imp 24414 89
all 24415
imp 24416 89
imp 24417 23128
imp 24418 89
imp 24419 89
imp 24412 24420
imp 24421 89
imp 24422 89
imp 21762 24423
imp 24424 89
imp 24425 89
all 24426
imp 24427 89
imp 24077 1337
imp 16420 24080
imp 24430 89
imp 24431 89
all 24432
imp 24433 89
imp 24086 5207
imp 5201 24435
imp 24436 89
imp 24434 24437
imp 24438 89
imp 24439 89
imp 24429 24440
imp 24441 89
imp 24442 89
imp 16406 24443
imp 24444 89
imp 24445 89
all 24446
imp 24447 89
imp 23217 4176
imp 24448 24449
= 4185 0
imp 24451 1337
= 64 23580
imp 24453 89
imp 16512 24454
imp 24455 89
imp 24456 89
all 24457
imp 24458 89
imp 24451 89
imp 24460 11360
imp 5776 24461
imp 24462 89
imp 24459 24463
imp 24464 89
imp 24465 89
imp 24452 24466
imp 24467 89
imp 24468 89
imp 16498 24469
imp 24470 89
imp 24471 89
all 24472
imp 24473 89
imp 23296 4176
imp 24474 24475
all 24476
* 478 127
= 24478 0
imp 24479 1337
* 2413 142
= 64 24481
imp 24482 89
imp 16998 24483
imp 24484 89
imp 24485 89
all 24486
imp 24487 89
imp 24479 89
imp 24489 5839
imp 5833 24490
imp 24491 89
imp 24488 24492
imp 24493 89
imp 24494 89
imp 24480 24495
imp 24496 89
imp 24497 89
imp 16984 24498
imp 24499 89
imp 24500 89
all 24501
imp 24502 89
imp 5824 380
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
imp 390 5839
imp 5833 24509
imp 24510 89
imp 24508 24511
imp 24512 89
imp 24513 89
imp 288 24514
imp 24515 89
imp 24516 89
imp 5793 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
imp 24522 4176
imp 24503 24523
all 24524
all 24525
imp 207 24526
imp 5131 24527
spec 4183 304 5376
spec 24528 577 24529
mp 4771 5376 5376
intro 24531
intro 24532
mp 21673 5376 24533
intro 24534
dne 24535
mp 4771 24530 24536
= 0 577
= 663 1692
imp 24539 89
all 24540
imp 24541 89
spec 7358 577 7359
spec 667 476 5376
mp 24542 24543 24544
= 1 1692
refl 577
law 24547
subst 24546 577 0 5376 24548
mp 24538 24545 24549
intro 24550
mp 22808 24537 24551
spec 24477 1 24552
spec 24450 127 24553
mp 24072 5376 5376
intro 24555
intro 24556
mp 24073 5376 24557
intro 24558
dne 24559
mp 21674 24560 5376
mp 24071 24554 24561
imp 21674 24428
imp 24563 21795
mp 24563 5376 5376
intro 24565
intro 24566
mp 24564 5376 24567
intro 24568
dne 24569
mp 21674 24570 5376
mp 24428 24562 24571
subst 258 1 20229 24572 15391
+ 350 15004
= 24574 1
= 1 24112
= 24112 1
= 24112 4175
refl 24110
law 24579
subst 24578 6225 14721 14922 24580
subst 24577 14998 14948 15015 24581
subst 24576 24110 14948 24582 24580
= 24574 1740
+ 142 20229
refl 24585
law 24586
subst 24584 20229 20194 20232 24587
subst 24575 20199 14948 20212 24588
subst 24575 14948 24110 24583 24589
subst 24411 20229 1 24573 24590
subst 24113 142 5 24410 24591
+ 3826 127
s 24593
= 24594 0
imp 24595 285
+ 4309 142
s 24597
= 64 24598
imp 24599 89
imp 16366 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
imp 24595 89
imp 24606 21685
imp 5131 24607
imp 24608 89
imp 24605 24609
imp 24610 89
imp 24611 89
imp 24596 24612
imp 24613 89
imp 24614 89
imp 16352 24615
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
imp 21674 24620
imp 24621 23142
imp 24622 89
= 184 24180
imp 24624 89
all 24625
imp 24626 89
imp 24627 498
all 24628
all 24629
s 24008
* 24631 5
s 24632
= 349 24633
imp 24634 89
all 24635
imp 24636 89
* 1 24633
+ 24638 127
= 17 24639
imp 24640 89
all 24641
imp 24642 89
imp 24643 89
imp 24637 24644
imp 24645 89
imp 24646 89
imp 24630 24647
imp 24648 89
imp 24649 89
imp 303 24650
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
imp 24658 23645
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
s 24124
= 184 24664
imp 24665 89
all 24666
imp 24667 89
imp 24668 498
all 24669
all 24670
s 24132
* 24672 5
s 24673
= 349 24674
imp 24675 89
all 24676
imp 24677 89
* 1 24674
+ 24679 127
= 17 24680
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
imp 24678 24685
imp 24686 89
imp 24687 89
imp 24671 24688
imp 24689 89
imp 24690 89
imp 303 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
all 24697
imp 24698 89
imp 24699 23728
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
= 24598 0
imp 24705 285
= 64 23964
imp 24707 89
imp 16456 24708
imp 24709 89
imp 24710 89
all 24711
imp 24712 89
imp 24705 89
imp 24714 5207
imp 5201 24715
imp 24716 89
imp 24713 24717
imp 24718 89
imp 24719 89
imp 24706 24720
imp 24721 89
imp 24722 89
imp 16442 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
imp 5142 24728
imp 24729 23220
imp 24730 89
= 476 25
imp 24731 24732
imp 24704 24733
imp 24164 24734
imp 24207 11589
imp 24736 89
imp 24737 89
all 24738
imp 24739 89
s 24172
= 184 24741
imp 24742 89
all 24743
imp 24744 89
imp 24745 498
all 24746
all 24747
s 24180
* 24749 5
s 24750
= 349 24751
imp 24752 89
all 24753
imp 24754 89
* 1 24751
+ 24756 127
= 17 24757
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
imp 24755 24762
imp 24763 89
imp 24764 89
imp 24748 24765
imp 24766 89
imp 24767 89
imp 303 24768
imp 24769 89
imp 24770 89
all 24771
imp 24772 89
imp 24773 89
all 24774
imp 24775 89
imp 24776 11673
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
= 23964 0
imp 24782 285
= 64 24008
imp 24784 89
imp 16548 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
imp 24782 89
imp 24791 11360
imp 5776 24792
imp 24793 89
imp 24790 24794
imp 24795 89
imp 24796 89
imp 24783 24797
imp 24798 89
imp 24799 89
imp 16534 24800
imp 24801 89
imp 24802 89
all 24803
imp 24804 89
imp 11315 24805
imp 24806 23299
imp 24807 89
imp 24808 23223
imp 24781 24809
imp 24740 24810
all 24811
+ 24221 478
= 184 24813
imp 24814 89
all 24815
imp 24816 89
imp 24817 498
all 24818
all 24819
* 24664 5
s 24821
= 349 24822
imp 24823 89
all 24824
imp 24825 89
* 1 24822
+ 24827 127
= 17 24828
imp 24829 89
all 24830
imp 24831 89
imp 24832 89
imp 24826 24833
imp 24834 89
imp 24835 89
imp 24820 24836
imp 24837 89
imp 24838 89
imp 303 24839
imp 24840 89
imp 24841 89
all 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
imp 24847 15706
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
s 24813
= 184 24853
imp 24854 89
all 24855
imp 24856 89
imp 24857 498
all 24858
all 24859
s 24664
* 24861 5
s 24862
= 349 24863
imp 24864 89
all 24865
imp 24866 89
* 1 24863
+ 24868 127
= 17 24869
imp 24870 89
all 24871
imp 24872 89
imp 24873 89
imp 24867 24874
imp 24875 89
imp 24876 89
imp 24860 24877
imp 24878 89
imp 24879 89
imp 303 24880
imp 24881 89
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 24888 15748
imp 24889 89
imp 24890 89
all 24891
imp 24892 89
= 24008 0
imp 24894 285
= 64 24132
imp 24896 89
imp 5824 24897
imp 24898 89
imp 24899 89
all 24900
imp 24901 89
imp 24894 89
imp 24903 5839
imp 5833 24904
imp 24905 89
imp 24902 24906
imp 24907 89
imp 24908 89
imp 24895 24909
imp 24910 89
imp 24911 89
imp 5793 24912
imp 24913 89
imp 24914 89
all 24915
imp 24916 89
imp 5787 24917
imp 24918 5857
imp 24919 89
imp 24920 3759
imp 24893 24921
imp 24852 24922
all 24923
all 24924
* 5794 6374
+ 24926 2413
= 184 24927
imp 24928 89
all 24929
imp 24930 89
imp 24931 498
all 24932
all 24933
* 24741 5
s 24935
= 349 24936
imp 24937 89
all 24938
imp 24939 89
* 1 24936
+ 24941 127
= 17 24942
imp 24943 89
all 24944
imp 24945 89
imp 24946 89
imp 24940 24947
imp 24948 89
imp 24949 89
imp 24934 24950
imp 24951 89
imp 24952 89
imp 303 24953
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
imp 24958 89
all 24959
imp 24960 89
imp 24961 3661
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
s 24927
= 184 24967
imp 24968 89
all 24969
imp 24970 89
imp 24971 498
all 24972
all 24973
s 24741
* 24975 5
s 24976
= 349 24977
imp 24978 89
all 24979
imp 24980 89
* 1 24977
+ 24982 127
= 17 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
imp 24981 24988
imp 24989 89
imp 24990 89
imp 24974 24991
imp 24992 89
imp 24993 89
imp 303 24994
imp 24995 89
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
all 25000
imp 25001 89
imp 25002 3724
imp 25003 89
imp 25004 89
all 25005
imp 25006 89
= 24132 0
imp 25008 285
= 64 24180
imp 25010 89
imp 1676 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 25008 89
imp 25017 1684
imp 1646 25018
imp 25019 89
imp 25016 25020
imp 25021 89
imp 25022 89
imp 25009 25023
imp 25024 89
imp 25025 89
imp 3433 25026
imp 25027 89
imp 25028 89
all 25029
imp 25030 89
imp 3522 25031
imp 25032 3756
imp 25033 89
imp 25034 3759
imp 25007 25035
imp 24966 25036
all 25037
all 25038
all 25039
spec 3766 18627 5376
spec 25040 304 25041
spec 24925 5 25042
spec 24812 350 25043
spec 24735 1 25044
mp 24123 25045 5376
imp 1174 23728
imp 25047 89
imp 25048 89
all 25049
imp 25050 89
s 18627
= 1 24594
+ 20598 127
s 25054
* 1 1692
= 25055 25056
* 348 304
+ 25058 127
s 25059
= 25060 1
+ 17 20522
+ 51 25062
* 183 577
* 348 1692
= 1 25065
= 25065 1
* 20663 13522
+ 51 304
* 20194 25069
= 25070 1
+ 17 20509
+ 13522 25072
+ 127 20525
+ 25069 25074
= 25075 1
+ 476 25072
+ 51 25077
+ 304 25074
+ 51 25079
= 25080 663
= 25079 1
+ 17 20571
+ 127 20573
= 25084 128
refl 25083
law 25086
subst 25085 20571 20522 20576 25087
+ 304 128
+ 127 2406
= 25089 25090
spec 20542 17 20543
spec 25091 20509 25092
subst 25082 25083 25062 25088 25093
refl 25078
law 25095
subst 25081 25077 25062 25094 25096
+ 25069 1
+ 51 2406
= 25098 25099
spec 20220 476 20221
spec 25100 25072 25101
subst 25076 25078 25063 25097 25102
* 51 13522
* 17 13522
+ 25104 25105
* 51 25069
* 127 25069
+ 25107 25108
= 25109 1
+ 13522 25105
+ 25069 25108
= 25112 25098
= 25108 1
+ 21307 20509
+ 21309 20525
+ 1 20525
= 25116 25117
refl 25115
law 25119
subst 25118 21307 17 21318 25120
spec 21325 476 21331
subst 25114 25115 25072 25121 25122
refl 25111
law 25124
subst 25113 25105 25072 25123 25125
+ 1 25108
= 25109 25127
= 25107 1
* 51 51
+ 25130 13513
+ 25130 13489
= 25132 1
+ 51 13513
+ 51 13489
= 25135 663
refl 25134
law 25137
subst 25136 13513 476 13549 25138
+ 1 13489
= 25132 25140
spec 56 51 5376
refl 25131
law 25143
subst 25141 25130 51 25142 25144
subst 25133 25134 13522 25139 25145
* 51 663
+ 25130 55
= 25147 25148
* 51 8
+ 289 55
= 25150 25151
all 25152
spec 74 51 5376
spec 25153 51 25154
spec 25149 476 25155
subst 25129 25131 13522 25146 25156
refl 25106
law 25158
subst 25128 25104 13522 25157 25159
subst 25110 25111 25073 25126 25160
* 20194 1
+ 55 391
= 25162 25163
* 14736 1
+ 55 59
= 25165 25166
all 25167
spec 80 51 5376
spec 25168 17 25169
spec 25164 13522 25170
subst 25071 25106 25073 25161 25171
subst 25071 25073 25063 25103 25172
* 20663 577
* 20194 1692
= 25175 25162
refl 25174
law 25177
subst 25176 577 13522 13556 25178
= 25065 25056
refl 25064
law 25181
subst 25180 183 20663 20868 25182
subst 25067 25174 25068 25179 25183
subst 25067 25068 25063 25173 25184
subst 25066 25064 25063 25185 25182
+ 25062 51
+ 127 20526
+ 25188 51
= 25189 1
+ 51 20522
+ 17 25191
spec 14796 20522 14797
+ 20522 51
+ 17 25194
+ 20526 51
+ 127 25196
= 25197 128
= 25196 1
+ 20509 13522
+ 20525 663
+ 51 20535
= 25201 25202
spec 20754 51 20755
spec 25203 476 25204
+ 20509 13525
+ 20525 13529
= 25207 20535
refl 25206
law 25209
subst 25208 13525 13522 13528 25210
spec 20768 51 20774
subst 25199 25206 25200 25211 25212
subst 25199 25200 25191 25205 25213
refl 25195
law 25215
subst 25198 25194 25191 25214 25216
+ 25188 1
+ 127 20767
= 25218 25219
spec 14880 20522 14881
spec 25220 51 25221
subst 25190 25195 25192 25217 25222
subst 25190 25192 25063 25193 25223
s 25062
= 1 25189
+ 25062 0
s 25227
+ 25188 0
s 25229
= 25230 208
add0 25062
law 25232
refl 25228
law 25234
subst 25231 25227 25062 25233 25235
addS 25062 0
law 25237
subst 25190 25228 25225 25236 25238
refl 25187
law 25240
subst 25226 25187 25225 25239 25241
= 25060 208
+ 925 17
= 25059 1
+ 20522 17
+ 20526 127
= 25247 1
+ 20509 23039
+ 20525 128
+ 127 20535
= 25250 25251
spec 20754 17 20755
spec 25252 476 25253
+ 476 17
+ 20509 25255
+ 20525 5565
= 25257 20535
spec 13526 17 13527
refl 25256
law 25260
subst 25258 25255 23039 25259 25261
spec 20768 17 20774
subst 25248 25256 25249 25262 25263
subst 25248 25249 25062 25254 25264
= 25059 4103
= 25058 1
* 20663 476
* 20194 304
= 25269 1
+ 13513 20509
+ 13489 20525
= 25272 25117
refl 25271
law 25274
subst 25273 13513 476 13549 25275
spec 25164 476 25170
subst 25270 25271 20571 25276 25277
subst 25270 20571 20522 20576 25278
= 25058 20598
refl 925
law 25281
subst 25280 183 20663 20868 25282
subst 25267 25268 20522 25279 25283
refl 25244
law 25285
subst 25266 925 20522 25284 25286
subst 25245 25246 25062 25265 25287
s 25244
refl 25289
law 25290
subst 25243 25244 25062 25288 25291
subst 25061 25225 25187 25242 25292
subst 25061 25187 25063 25224 25293
subst 25061 25063 25064 25186 25294
subst 25057 183 304 24402 25295
refl 25052
law 25297
subst 25053 25052 22523 25296 25298
subst 25051 22523 25052 25299 5376
mp 24663 25046 25300
subst 21829 22523 25052 25299 5376
mp 24623 25301 25302
subst 15124 8 24110 24592 25303
mp 24111 5376 25304
intro 25305
gen 25306
mp 24076 24109 25307
intro 25308
dne 25309
mp 24047 5376 25310
intro 25311
gen 25312
mp 23998 24045 25313
intro 25314
dne 25315
mp 23954 5376 25316
intro 25317
gen 25318
mp 23943 23952 25319
intro 25320
dne 25321
intro 25322
intro 25323
intro 25324
gen 25325
gen 25326
gen 25327
intro 25328
gen 25329
gen 25330
mp 4308 23940 25331
intro 25332
= 4937 4124
imp 25334 89
all 25335
imp 25336 89
+ 4129 476
= 17 25338
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
imp 25337 25343
imp 25344 89
imp 25345 89
imp 19508 25346
imp 25347 89
imp 25348 89
imp 303 25349
imp 25350 89
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
imp 4119 1354
all 25358
all 25359
imp 25360 16910
imp 25361 89
imp 25362 89
imp 303 25363
imp 25364 89
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
all 25369
imp 25370 89
imp 1852 2589
imp 25372 89
imp 25373 89
all 25374
imp 25375 89
imp 2557 1909
imp 1863 25377
imp 25378 89
imp 25376 25379
imp 25380 89
imp 25381 89
imp 2587 25382
imp 25383 89
imp 25384 89
imp 1820 25385
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
= 17 4175
imp 1932 25391
imp 25390 25392
imp 25371 25393
= 2549 0
imp 25395 1337
= 64 4317
imp 25397 89
imp 2483 25398
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
imp 25395 89
imp 25404 2493
imp 2392 25405
imp 25406 89
imp 25403 25407
imp 25408 89
imp 25409 89
imp 25396 25410
imp 25411 89
imp 25412 89
imp 2468 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
imp 4102 4176
imp 25418 25419
imp 16713 25420
all 25421
imp 16716 19490
imp 25423 89
imp 25424 89
imp 303 25425
imp 25426 89
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
all 25431
imp 25432 89
* 127 476
= 25434 0
imp 25435 1337
* 142 304
= 64 25437
imp 25438 89
imp 4801 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 25435 89
imp 25445 5409
imp 4771 25446
imp 25447 89
imp 25444 25448
imp 25449 89
imp 25450 89
imp 25436 25451
imp 25452 89
imp 25453 89
imp 4767 25454
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
imp 4837 6603
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
imp 6609 5409
imp 4771 25465
imp 25466 89
imp 25464 25467
imp 25468 89
imp 25469 89
imp 4505 25470
imp 25471 89
imp 25472 89
imp 4823 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
imp 25478 4176
imp 25459 25479
imp 25433 25480
all 25481
all 25482
imp 2472 4049
imp 25484 89
imp 25485 89
imp 303 25486
imp 25487 89
imp 25488 89
all 25489
imp 25490 89
imp 25491 89
all 25492
imp 25493 89
= 20525 0
imp 25495 1337
= 64 20749
imp 25497 89
imp 16338 25498
imp 25499 89
imp 25500 89
all 25501
imp 25502 89
imp 25495 89
imp 25504 21685
imp 5131 25505
imp 25506 89
imp 25503 25507
imp 25508 89
imp 25509 89
imp 25496 25510
imp 25511 89
imp 25512 89
imp 16324 25513
imp 25514 89
imp 25515 89
all 25516
imp 25517 89
imp 16366 6784
imp 25519 89
imp 25520 89
all 25521
imp 25522 89
imp 6790 21685
imp 5131 25524
imp 25525 89
imp 25523 25526
imp 25527 89
imp 25528 89
imp 6768 25529
imp 25530 89
imp 25531 89
imp 16352 25532
imp 25533 89
imp 25534 89
all 25535
imp 25536 89
imp 25537 4104
imp 25518 25538
imp 25494 25539
all 25540
all 25541
all 25542
imp 390 25543
imp 1646 25544
imp 4790 4049
imp 25546 89
imp 25547 89
imp 303 25548
imp 25549 89
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
imp 16420 4065
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
imp 4071 5207
imp 5201 25562
imp 25563 89
imp 25561 25564
imp 25565 89
imp 25566 89
imp 4062 25567
imp 25568 89
imp 25569 89
imp 16406 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 16456 2611
imp 25576 89
imp 25577 89
all 25578
imp 25579 89
imp 2405 5207
imp 5201 25581
imp 25582 89
imp 25580 25583
imp 25584 89
imp 25585 89
imp 4086 25586
imp 25587 89
imp 25588 89
imp 16442 25589
imp 25590 89
imp 25591 89
all 25592
imp 25593 89
imp 25594 4104
imp 25575 25595
imp 25556 25596
all 25597
all 25598
all 25599
imp 2586 25600
imp 1863 25601
all 25602
spec 4114 127 5376
spec 25603 17 25604
spec 25545 51 25605
mp 1379 25606 5376
mp 1380 25607 5376
spec 25483 127 25608
spec 25422 5 25609
spec 25394 1 25610
spec 4149 127 5376
mp 25357 25611 25612
mp 4174 25613 5376
mp 3449 25614 5376
intro 25615
intro 25616
gen 25617
gen 25618
intro 25619
intro 25620
gen 25621
gen 25622
mp 4184 25333 25623
intro 25624
imp 4119 1440
all 25626
all 25627
imp 25628 4138
imp 25629 89
imp 25630 89
imp 303 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
spec 56 1 5376
* 127 142
s 25641
+ 25642 1
= 25643 4124
imp 25644 89
all 25645
imp 25646 89
+ 4129 25641
= 17 25648
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
imp 25647 25653
imp 25654 89
imp 25655 89
imp 25628 25656
imp 25657 89
imp 25658 89
imp 303 25659
imp 25660 89
imp 25661 89
all 25662
imp 25663 89
imp 25664 89
all 25665
imp 25666 89
imp 1467 25667
spec 1330 1 5376
spec 1329 0 25669
spec 25668 51 25670
spec 1249 1 5376
mp 1249 25671 25672
subst 25639 55 1 25640 25673
gen 25674
mp 4150 25625 25675
intro 25676
+ 5 142
= 17 25678
= 4063 0
imp 25680 287
* 350 304
= 64 25682
imp 25683 89
imp 5539 25684
imp 25685 89
imp 25686 89
all 25687
imp 25688 89
imp 25680 89
imp 25690 5409
imp 4771 25691
imp 25692 89
imp 25689 25693
imp 25694 89
imp 25695 89
imp 25681 25696
imp 25697 89
imp 25698 89
imp 5525 25699
imp 25700 89
imp 25701 89
all 25702
imp 25703 89
= 25682 0
imp 25705 285
* 476 324
= 64 25707
imp 25708 89
imp 16366 25709
imp 25710 89
imp 25711 89
all 25712
imp 25713 89
imp 25705 89
imp 25715 21685
imp 5131 25716
imp 25717 89
imp 25714 25718
imp 25719 89
imp 25720 89
imp 25706 25721
imp 25722 89
imp 25723 89
imp 16352 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
+ 17 350
= 1 25730
imp 25729 25731
= 25678 0
imp 2410 25733
imp 4061 25733
+ 304 532
= 184 25736
imp 25737 89
all 25738
imp 25739 89
imp 25740 2429
all 25741
all 25742
+ 350 324
s 25744
* 25745 5
s 25746
= 349 25747
imp 25748 89
all 25749
imp 25750 89
* 1 25747
+ 25752 127
= 17 25753
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
imp 25751 25758
imp 25759 89
imp 25760 89
imp 25743 25761
imp 25762 89
imp 25763 89
imp 303 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
all 25770
imp 25771 89
imp 25772 4065
imp 25773 89
imp 25774 89
all 25775
imp 25776 89
imp 25777 4074
imp 25778 89
imp 25779 89
imp 25735 25780
imp 25781 89
imp 25782 89
imp 25734 25783
imp 25784 89
= 25730 0
imp 4766 25786
imp 25680 25786
+ 324 478
= 184 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 4787
all 25794
all 25795
+ 476 503
s 25797
* 25798 5
s 25799
= 349 25800
imp 25801 89
all 25802
imp 25803 89
* 1 25800
+ 25805 127
= 17 25806
imp 25807 89
all 25808
imp 25809 89
imp 25810 89
imp 25804 25811
imp 25812 89
imp 25813 89
imp 25796 25814
imp 25815 89
imp 25816 89
imp 303 25817
imp 25818 89
imp 25819 89
all 25820
imp 25821 89
imp 25822 89
all 25823
imp 25824 89
imp 25825 25684
imp 25826 89
imp 25827 89
all 25828
imp 25829 89
imp 25830 25693
imp 25831 89
imp 25832 89
imp 25788 25833
imp 25834 89
imp 25835 89
imp 25787 25836
imp 25837 89
= 25707 0
imp 25839 285
* 304 503
= 64 25841
imp 25842 89
imp 16456 25843
imp 25844 89
imp 25845 89
all 25846
imp 25847 89
imp 25839 89
imp 25849 5207
imp 5201 25850
imp 25851 89
imp 25848 25852
imp 25853 89
imp 25854 89
imp 25840 25855
imp 25856 89
imp 25857 89
imp 16442 25858
imp 25859 89
imp 25860 89
all 25861
imp 25862 89
+ 127 476
= 1 25864
imp 25863 25865
all 25866
imp 25838 25867
= 25841 0
imp 25869 285
* 324 532
= 64 25871
imp 25872 89
imp 16548 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
imp 25869 89
imp 25879 11360
imp 5776 25880
imp 25881 89
imp 25878 25882
imp 25883 89
imp 25884 89
imp 25870 25885
imp 25886 89
imp 25887 89
imp 16534 25888
imp 25889 89
imp 25890 89
all 25891
imp 25892 89
imp 25893 274
all 25894
imp 25726 25895
all 25896
imp 16456 1370
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
imp 1380 5207
imp 5201 25903
imp 25904 89
imp 25902 25905
imp 25906 89
imp 25907 89
imp 1338 25908
imp 25909 89
imp 25910 89
imp 16442 25911
imp 25912 89
imp 5853 274
all 25914
imp 25913 25915
all 25916
all 25917
spec 1938 476 5376
spec 25918 1301 25919
spec 25897 25678 25920
spec 25868 1 25921
= 4937 1694
imp 25923 89
all 25924
imp 25925 89
+ 1699 476
= 17 25927
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
imp 25926 25932
imp 25933 89
imp 25934 89
imp 1841 25935
imp 25936 89
imp 25937 89
imp 303 25938
imp 25939 89
imp 25940 89
all 25941
imp 25942 89
imp 25943 89
all 25944
imp 25945 89
= 1761 304
imp 25947 89
imp 4801 25948
imp 25949 89
imp 25950 89
all 25951
imp 25952 89
= 5404 17
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
imp 6609 25958
imp 4771 25959
imp 25960 89
imp 25953 25961
imp 25962 89
imp 25963 89
imp 4487 25964
imp 25965 89
imp 25966 89
imp 4767 25967
imp 25968 89
* 1 476
= 25970 0
imp 25971 25786
= 1761 1268
imp 25973 89
imp 25825 25974
imp 25975 89
imp 25976 89
all 25977
imp 25978 89
imp 25971 89
imp 25980 25958
imp 4771 25981
imp 25982 89
imp 25979 25983
imp 25984 89
imp 25985 89
imp 25972 25986
imp 25987 89
imp 25988 89
imp 25787 25989
imp 25990 89
imp 4236 25991
imp 25969 25992
imp 6609 25993
imp 4771 25994
imp 6767 287
= 1495 324
imp 25997 89
imp 17448 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
= 21680 127
imp 26004 89
all 26005
imp 26006 89
imp 26007 89
imp 6790 26008
imp 5131 26009
imp 26010 89
imp 26003 26011
imp 26012 89
imp 26013 89
imp 25996 26014
imp 26015 89
imp 26016 89
imp 17746 26017
imp 26018 89
imp 11474 3966
= 20598 0
imp 26021 3966
imp 3975 11491
all 26023
all 26024
imp 26025 3996
imp 26026 89
imp 26027 89
imp 303 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
= 1495 325
imp 26037 89
imp 26036 26038
imp 26039 89
imp 26040 89
all 26041
imp 26042 89
imp 26021 89
imp 26044 26008
imp 5131 26045
imp 26046 89
imp 26043 26047
imp 26048 89
imp 26049 89
imp 26022 26050
imp 26051 89
imp 26052 89
imp 26020 26053
imp 26054 89
imp 5343 26055
imp 26019 26056
imp 6790 26057
imp 5131 26058
all 26059
imp 6948 1821
= 1495 503
imp 26062 89
imp 5259 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
= 5202 127
imp 26069 89
all 26070
imp 26071 89
imp 26072 89
imp 6971 26073
imp 5201 26074
imp 26075 89
imp 26068 26076
imp 26077 89
imp 26078 89
imp 26061 26079
imp 26080 89
imp 26081 89
imp 5245 26082
imp 26083 89
= 14877 0
imp 5147 26085
* 1 324
= 26087 0
imp 26088 26085
= 184 17325
imp 26090 89
all 26091
imp 26092 89
imp 26093 5165
all 26094
all 26095
s 17354
* 26097 5
s 26098
= 349 26099
imp 26100 89
all 26101
imp 26102 89
* 1 26099
+ 26104 127
= 17 26105
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 26103 26110
imp 26111 89
imp 26112 89
imp 26096 26113
imp 26114 89
imp 26115 89
imp 303 26116
imp 26117 89
imp 26118 89
all 26119
imp 26120 89
imp 26121 89
all 26122
imp 26123 89
= 1495 1339
imp 26125 89
imp 26124 26126
imp 26127 89
imp 26128 89
all 26129
imp 26130 89
imp 26088 89
imp 26132 26073
imp 5201 26133
imp 26134 89
imp 26131 26135
imp 26136 89
imp 26137 89
imp 26089 26138
imp 26139 89
imp 26140 89
imp 26086 26141
imp 26142 89
imp 11505 26143
imp 26084 26144
imp 6971 26145
imp 5201 26146
all 26147
all 26148
= 1495 532
imp 26150 89
imp 11443 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
= 11355 127
imp 26157 89
all 26158
imp 26159 89
imp 26160 89
imp 8028 26161
imp 5776 26162
imp 26163 89
imp 26156 26164
imp 26165 89
imp 26166 89
imp 16393 26167
imp 26168 89
imp 26169 89
imp 11429 26170
imp 26171 89
imp 11319 3966
* 1 503
= 26174 0
imp 26175 3966
imp 3975 11335
all 26177
all 26178
imp 26179 3996
imp 26180 89
imp 26181 89
imp 303 26182
imp 26183 89
imp 26184 89
all 26185
imp 26186 89
imp 26187 89
all 26188
imp 26189 89
= 1495 1647
imp 26191 89
imp 26190 26192
imp 26193 89
imp 26194 89
all 26195
imp 26196 89
imp 26175 89
imp 26198 26161
imp 5776 26199
imp 26200 89
imp 26197 26201
imp 26202 89
imp 26203 89
imp 26176 26204
imp 26205 89
imp 26206 89
imp 26173 26207
imp 26208 89
imp 11693 26209
imp 26172 26210
imp 8028 26211
imp 5776 26212
all 26213
all 26214
all 26215
imp 11651 1854
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
= 5834 127
imp 26222 89
all 26223
imp 26224 89
imp 26225 89
imp 1864 26226
imp 5833 26227
imp 26228 89
imp 26221 26229
imp 26230 89
imp 26231 89
imp 1822 26232
imp 26233 89
imp 26234 89
imp 11637 26235
imp 26236 89
imp 5792 3966
imp 3975 5810
all 26239
all 26240
imp 26241 3996
imp 26242 89
imp 26243 89
imp 303 26244
imp 26245 89
imp 26246 89
all 26247
imp 26248 89
imp 26249 89
all 26250
imp 26251 89
imp 26252 4009
imp 26253 89
imp 26254 89
all 26255
imp 26256 89
imp 4015 26226
imp 5833 26258
imp 26259 89
imp 26257 26260
imp 26261 89
imp 26262 89
imp 3970 26263
imp 26264 89
imp 26265 89
imp 26238 26266
imp 26267 89
imp 15768 26268
imp 26237 26269
imp 1864 26270
imp 5833 26271
all 26272
all 26273
all 26274
all 26275
spec 4035 476 5376
spec 26276 350 26277
spec 26216 5 26278
spec 26149 1 26279
spec 26060 142 26280
spec 25995 127 26281
mp 2392 26282 5376
mp 2405 26283 5376
mp 4099 26284 5376
mp 25946 26285 5376
mp 25785 25922 26286
spec 25732 17 26287
mp 25704 26288 5376
mp 25679 5376 26289
intro 26290
gen 26291
mp 4101 5376 26292
intro 26293
dne 26294
intro 26295
intro 26296
intro 26297
gen 26298
gen 26299
gen 26300
intro 26301
intro 26302
gen 26303
gen 26304
gen 26305
mp 4115 25677 26306
intro 26307
= 148 0
imp 2410 26309
= 1220 0
imp 26311 26309
+ 532 324
= 184 26313
imp 26314 89
all 26315
imp 26316 89
imp 26317 2429
all 26318
all 26319
s 1551
* 26321 5
s 26322
= 349 26323
imp 26324 89
all 26325
imp 26326 89
* 1 26323
+ 26328 127
= 17 26329
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
imp 26327 26334
imp 26335 89
imp 26336 89
imp 26320 26337
imp 26338 89
imp 26339 89
imp 303 26340
imp 26341 89
imp 26342 89
all 26343
imp 26344 89
imp 26345 89
all 26346
imp 26347 89
= 3968 20509
imp 26349 89
imp 26348 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
imp 26311 89
= 2451 142
imp 26357 89
all 26358
imp 26359 89
imp 26360 89
imp 26356 26361
imp 2392 26362
imp 26363 89
imp 26355 26364
imp 26365 89
imp 26366 89
imp 26312 26367
imp 26368 89
imp 26369 89
imp 26310 26370
imp 26371 89
= 247 51
imp 26373 89
all 26374
imp 26375 89
spec 196 51 5376
imp 12486 251
imp 4771 26378
imp 123 251
imp 269 26380
all 26381
spec 140 246 5376
spec 26382 476 26383
spec 26379 51 26384
mp 2392 26385 5376
mp 2410 26386 5376
mp 26376 26377 26387
intro 26388
dne 26389
intro 26390
mp 26310 5376 26391
= 0 1220
= 663 20509
imp 26394 89
all 26395
imp 26396 89
spec 7358 1220 7359
= 663 163
imp 26399 89
all 26400
imp 26401 89
imp 676 26402
imp 906 26403
spec 683 5 5376
spec 26404 350 26405
imp 1886 1519
imp 26407 89
imp 26408 89
imp 303 26409
imp 26410 89
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 2483 676
imp 5343 676
all 26419
spec 3305 476 5376
mp 2392 22404 5376
mp 4479 26421 26422
spec 26420 17 26423
spec 26418 5 26424
mp 26417 26425 5376
mp 672 26406 26426
imp 8149 89
= 2 476
imp 26429 89
all 26430
imp 26431 89
spec 13636 350 13637
mp 26432 26433 18255
subst 206 0 350 5376 13642
mp 2404 5376 26435
intro 26436
mp 26428 26434 26437
mp 4894 26427 26438
mp 26397 26398 26439
= 1 20509
refl 1220
law 26442
subst 26441 1220 0 5376 26443
mp 26393 26440 26444
intro 26445
mp 26311 26446 5376
intro 26447
dne 26448
intro 26449
mp 26312 5376 26450
= 25643 3982
imp 26452 89
all 26453
imp 26454 89
+ 3987 25641
= 17 26456
imp 26457 89
all 26458
imp 26459 89
imp 26460 89
imp 26455 26461
imp 26462 89
imp 26463 89
imp 3978 26464
imp 26465 89
imp 26466 89
imp 303 26467
imp 26468 89
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
all 26473
imp 26474 89
* 64 127
= 26476 1220
imp 26477 89
imp 26475 26478
imp 26479 89
spec 26353 64 5376
s 2180
+ 26482 1
= 26483 26323
imp 26484 89
all 26485
imp 26486 89
+ 26328 2180
= 17 26488
imp 26489 89
all 26490
imp 26491 89
imp 26492 89
imp 26487 26493
imp 26494 89
imp 26495 89
imp 26320 26496
imp 26497 89
imp 26498 89
imp 303 26499
imp 26500 89
imp 26501 89
all 26502
imp 26503 89
imp 26504 89
all 26505
imp 26506 89
imp 2483 26507
+ 478 476
= 184 26509
imp 26510 89
all 26511
imp 26512 89
imp 26513 4787
all 26514
all 26515
+ 503 142
s 26517
* 26518 5
s 26519
= 1561 26520
imp 26521 89
all 26522
imp 26523 89
* 1 26520
+ 26525 1559
= 17 26526
imp 26527 89
all 26528
imp 26529 89
imp 26530 89
imp 26524 26531
imp 26532 89
imp 26533 89
imp 26516 26534
imp 26535 89
imp 26536 89
imp 303 26537
imp 26538 89
imp 26539 89
all 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
imp 5343 26545
all 26546
+ 2413 476
= 184 26548
imp 26549 89
all 26550
imp 26551 89
imp 26552 11491
all 26553
all 26554
+ 532 142
s 26556
* 26557 5
s 26558
= 1561 26559
imp 26560 89
all 26561
imp 26562 89
* 1 26559
+ 26564 1559
= 17 26565
imp 26566 89
all 26567
imp 26568 89
imp 26569 89
imp 26563 26570
imp 26571 89
imp 26572 89
imp 26555 26573
imp 26574 89
imp 26575 89
imp 303 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
all 26582
imp 26583 89
imp 11505 26584
all 26585
all 26586
imp 4236 26587
imp 1555 5165
all 26589
all 26590
imp 26591 1579
imp 26592 89
imp 26593 89
imp 303 26594
imp 26595 89
imp 26596 89
all 26597
imp 26598 89
imp 26599 89
all 26600
imp 26601 89
imp 11693 26602
all 26603
all 26604
imp 5343 26605
all 26606
spec 1596 476 5376
spec 26607 142 26608
spec 26588 1 26609
mp 1852 26610 5376
spec 26547 17 26611
spec 26508 5 26612
mp 26417 26613 5376
mp 26475 5376 26614
* 3383 142
= 26616 1
* 5 1495
* 17 3244
= 26619 70
refl 26618
law 26621
subst 26620 1495 350 5376 26622
* 1 3204
= 1 26619
= 26619 1
* 3383 1
* 5 70
= 26627 26628
spec 86 1 5376
spec 85 5 26630
spec 26629 127 26631
* 59 127
* 69 142
= 26634 3968
= 70 1761
spec 66 5 5376
spec 26636 1 26637
refl 26633
law 26639
subst 26635 59 64 26638 26640
= 1 26634
* 163 1
* 127 59
= 26643 26644
all 26645
spec 86 5 5376
spec 26646 1 26647
spec 84 127 26648
subst 26642 26633 26618 26649 26640
subst 26626 26633 26476 26641 26650
subst 26626 26476 26624 26632 26651
subst 26625 26618 26624 26652 26622
subst 26617 26624 26618 26653 26632
subst 26617 26618 1220 26623 26654
mp 26477 26615 26655
intro 26656
mp 26480 26481 26657
intro 26658
mp 26355 5376 26659
= 3968 476
imp 26661 89
imp 4236 26662
imp 26663 89
imp 26664 89
all 26665
imp 26666 89
imp 2405 26361
imp 2392 26668
imp 26669 89
imp 26667 26670
imp 26671 89
imp 26672 89
imp 16800 26673
imp 26674 89
imp 26675 89
imp 4222 26676
imp 26677 89
imp 4766 2404
imp 17520 5181
imp 26680 89
imp 26681 89
imp 303 26682
imp 26683 89
imp 26684 89
all 26685
imp 26686 89
imp 26687 89
all 26688
imp 26689 89
imp 26690 6603
imp 26691 89
imp 26692 89
all 26693
imp 26694 89
imp 26695 25467
imp 26696 89
imp 26697 89
imp 17643 26698
imp 26699 89
imp 26700 89
imp 26679 26701
imp 26702 89
imp 26703 25466
imp 25534 25525
all 26705
imp 25913 25904
all 26707
all 26708
spec 1801 476 5376
spec 26709 350 26710
spec 26706 142 26711
spec 26704 127 26712
mp 26678 26713 5376
mp 2392 26714 5376
mp 2405 26715 5376
intro 26716
intro 26717
mp 26363 26660 26718
intro 26719
mp 26366 26451 26720
intro 26721
mp 26369 26392 26722
intro 26723
intro 26724
mp 1853 5376 5376
intro 26726
intro 26727
mp 1855 5376 26728
intro 26729
dne 26730
mp 1853 26725 26731
intro 26732
mp 1852 5376 5376
intro 26734
intro 26735
mp 1855 5376 26736
intro 26737
dne 26738
mp 1852 26733 26739
intro 26740
mp 1856 26741 5376
mp 26372 5376 26742
intro 26743
gen 26744
mp 1858 5376 26745
intro 26746
dne 26747
intro 26748
mp 1872 5376 5376
intro 26750
intro 26751
mp 1874 5376 26752
intro 26753
dne 26754
mp 1872 26749 26755
intro 26756
mp 1859 5376 5376
intro 26758
intro 26759
mp 1874 5376 26760
intro 26761
dne 26762
mp 1859 26757 26763
intro 26764
mp 1875 5376 5376
intro 26766
intro 26767
mp 1877 5376 26768
intro 26769
dne 26770
mp 1875 26765 26771
intro 26772
mp 1822 5376 5376
intro 26774
intro 26775
mp 1877 5376 26776
intro 26777
dne 26778
mp 1822 26773 26779
intro 26780
mp 1878 5376 5376
intro 26782
intro 26783
mp 1880 5376 26784
intro 26785
dne 26786
mp 1878 26781 26787
intro 26788
mp 1820 5376 5376
intro 26790
intro 26791
mp 1880 5376 26792
intro 26793
dne 26794
mp 1820 26789 26795
intro 26796
mp 1881 26797 5376
intro 26798
intro 26799
intro 26800
intro 26801
gen 26802
gen 26803
gen 26804
gen 26805
gen 26806
gen 26807
mp 4036 26308 26808
intro 26809
s 6
+ 26811 1
= 26812 127
imp 26813 89
all 26814
imp 26815 89
+ 3817 542
= 184 26817
imp 26818 89
all 26819
imp 26820 89
imp 26821 498
all 26822
all 26823
+ 3826 577
s 26825
* 26826 5
s 26827
= 349 26828
imp 26829 89
all 26830
imp 26831 89
* 1 26828
+ 26833 127
= 17 26834
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
imp 26832 26839
imp 26840 89
imp 26841 89
imp 26824 26842
imp 26843 89
imp 26844 89
imp 303 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 26853 3878
imp 26854 89
imp 26855 89
all 26856
imp 26857 89
imp 26858 3944
all 26859
all 26860
imp 26816 26861
imp 3948 26862
all 26863
+ 4309 0
= 184 26865
imp 26866 89
all 26867
imp 26868 89
imp 26869 498
all 26870
all 26871
+ 4317 0
s 26873
* 26874 5
s 26875
= 349 26876
imp 26877 89
all 26878
imp 26879 89
* 1 26876
+ 26881 127
= 17 26882
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 26880 26887
imp 26888 89
imp 26889 89
imp 26872 26890
imp 26891 89
imp 26892 89
imp 303 26893
imp 26894 89
imp 26895 89
all 26896
imp 26897 89
imp 26898 89
all 26899
imp 26900 89
imp 26901 3724
imp 26902 89
imp 26903 89
all 26904
imp 26905 89
imp 4345 4387
imp 26907 89
imp 26908 89
all 26909
imp 26910 89
imp 26911 119
imp 26906 26912
all 26913
all 26914
imp 672 26915
ind 3948
imp 3918 4258
imp 26918 89
imp 26919 89
all 26920
imp 26921 89
imp 3943 2195
imp 26922 26923
imp 5563 89
imp 22745 26925
imp 26926 89
imp 26927 89
all 26928
imp 26929 89
imp 22745 22779
imp 26931 89
imp 26932 89
all 26933
imp 26934 89
imp 26935 119
imp 26930 26936
all 26937
imp 22929 3550
imp 26939 89
imp 26940 89
all 26941
imp 26942 89
imp 22929 3577
imp 26944 89
imp 26945 89
all 26946
imp 26947 89
imp 26948 119
imp 26943 26949
all 26950
all 26951
spec 3587 774 5376
spec 26952 127 26953
spec 26938 5 26954
spec 26924 1 26955
imp 1174 4258
imp 26957 89
imp 26958 89
all 26959
imp 26960 89
+ 774 0
+ 2180 0
= 26963 1
= 1 2180
= 1381 3968
spec 66 127 5376
spec 26966 17 26967
refl 774
law 26969
subst 26965 774 2308 26968 26970
+ 2308 0
add0 2308
law 26973
= 26963 18508
refl 26962
law 26976
subst 26975 774 2308 26968 26977
subst 26964 26972 2308 26974 26978
subst 26964 2308 774 26971 26979
subst 26961 26962 774 26980 5376
mp 4350 26956 26981
mp 26911 26982 5376
intro 26983
intro 26984
gen 26985
gen 26986
intro 26987
mp 26916 26917 26988
+ 22710 503
= 184 26990
imp 26991 89
all 26992
imp 26993 89
imp 26994 498
all 26995
all 26996
+ 4309 304
s 26998
* 26999 5
s 27000
= 349 27001
imp 27002 89
all 27003
imp 27004 89
* 1 27001
+ 27006 127
= 17 27007
imp 27008 89
all 27009
imp 27010 89
imp 27011 89
imp 27005 27012
imp 27013 89
imp 27014 89
imp 26997 27015
imp 27016 89
imp 27017 89
imp 303 27018
imp 27019 89
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
imp 27026 22779
imp 27027 89
imp 27028 89
all 27029
imp 27030 89
imp 27031 89
all 27032
+ 22894 532
= 184 27034
imp 27035 89
all 27036
imp 27037 89
imp 27038 498
all 27039
all 27040
s 3818
* 27042 5
s 27043
= 349 27044
imp 27045 89
all 27046
imp 27047 89
* 1 27044
+ 27049 127
= 17 27050
imp 27051 89
all 27052
imp 27053 89
imp 27054 89
imp 27048 27055
imp 27056 89
imp 27057 89
imp 27041 27058
imp 27059 89
imp 27060 89
imp 303 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
imp 27066 89
all 27067
imp 27068 89
imp 27069 3169
imp 27070 89
imp 27071 89
all 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
spec 3178 2181 5376
spec 27077 142 27078
+ 4317 351
= 27080 0
imp 27081 285
= 64 26825
imp 27083 89
imp 4837 27084
imp 27085 89
imp 27086 89
all 27087
imp 27088 89
imp 27081 89
imp 27090 5409
imp 4771 27091
imp 27092 89
imp 27089 27093
imp 27094 89
imp 27095 89
imp 27082 27096
imp 27097 89
imp 27098 89
imp 4823 27099
imp 27100 89
imp 27101 89
all 27102
imp 27103 89
imp 2403 27104
imp 27105 5427
imp 27106 89
imp 27107 89
all 27108
= 26825 0
imp 27110 285
+ 4309 1692
= 64 27112
imp 27113 89
imp 378 27114
imp 27115 89
imp 27116 89
all 27117
imp 27118 89
imp 27110 89
imp 27120 396
imp 389 27121
imp 27122 89
imp 27119 27123
imp 27124 89
imp 27125 89
imp 27111 27126
imp 27127 89
imp 27128 89
imp 286 27129
imp 27130 89
imp 27131 89
all 27132
imp 27133 89
imp 280 27134
imp 27135 414
imp 27136 89
imp 27137 89
all 27138
imp 27139 89
+ 2508 348
spec 1409 27141 5376
spec 27140 350 27142
= 13 127
imp 27069 22888
imp 27145 89
imp 27146 89
all 27147
imp 27148 89
+ 22935 478
= 184 27150
imp 27151 89
all 27152
imp 27153 89
imp 27154 498
all 27155
all 27156
s 26990
* 27158 5
s 27159
= 349 27160
imp 27161 89
all 27162
imp 27163 89
* 1 27160
+ 27165 127
= 17 27166
imp 27167 89
all 27168
imp 27169 89
imp 27170 89
imp 27164 27171
imp 27172 89
imp 27173 89
imp 27157 27174
imp 27175 89
imp 27176 89
imp 303 27177
imp 27178 89
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
all 27183
imp 27184 89
imp 27185 5281
imp 27186 89
imp 27187 89
all 27188
imp 27189 89
imp 22970 21830
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 27195 2195
imp 27190 27196
+ 22984 2413
= 184 27198
imp 27199 89
all 27200
imp 27201 89
imp 27202 498
all 27203
all 27204
s 27034
* 27206 5
s 27207
= 349 27208
imp 27209 89
all 27210
imp 27211 89
* 1 27208
+ 27213 127
= 17 27214
imp 27215 89
all 27216
imp 27217 89
imp 27218 89
imp 27212 27219
imp 27220 89
imp 27221 89
imp 27205 27222
imp 27223 89
imp 27224 89
imp 303 27225
imp 27226 89
imp 27227 89
all 27228
imp 27229 89
imp 27230 89
all 27231
imp 27232 89
imp 27233 11465
imp 27234 89
imp 27235 89
all 27236
imp 27237 89
imp 24169 119
imp 27238 27239
all 27240
= 502 304
imp 27242 89
all 27243
imp 27244 89
= 502 351
imp 27246 89
all 27247
imp 27248 89
= 4937 577
imp 27250 89
all 27251
imp 27252 89
imp 5707 5707
imp 27253 27254
spec 19616 540 19618
spec 27255 476 27256
spec 107 540 5376
mp 27249 27257 27258
s 351
+ 27260 1
= 27261 304
imp 27262 89
all 27263
imp 27264 89
= 502 27260
imp 27266 89
all 27267
imp 27268 89
= 4937 19632
imp 27270 89
all 27271
imp 27272 89
+ 19632 1
= 27274 5
imp 27275 89
all 27276
imp 27277 89
imp 27278 5707
imp 27273 27279
spec 19616 1185 19618
spec 27280 476 27281
spec 117 540 5376
mp 27269 27282 27283
mp 27265 27284 5376
mp 27245 27259 27285
mp 27245 5376 27286
spec 27241 5 27287
spec 27197 17 27288
mp 27149 27289 5376
mp 22934 27290 5376
subst 274 5 17 27291 5462
imp 16366 27114
imp 27293 89
imp 27294 89
all 27295
imp 27296 89
imp 27120 21685
imp 5131 27298
imp 27299 89
imp 27297 27300
imp 27301 89
imp 27302 89
imp 27111 27303
imp 27304 89
imp 27305 89
imp 16352 27306
imp 27307 89
imp 27308 89
all 27309
imp 27310 89
imp 21674 27311
imp 27312 23142
imp 27313 89
imp 27314 206
= 663 351
imp 27316 89
all 27317
imp 27318 89
+ 4309 17
= 27320 0
imp 27321 285
+ 3817 127
= 64 27323
imp 27324 89
imp 16456 27325
imp 27326 89
imp 27327 89
all 27328
imp 27329 89
imp 27321 89
imp 27331 5207
imp 5201 27332
imp 27333 89
imp 27330 27334
imp 27335 89
imp 27336 89
imp 27322 27337
imp 27338 89
imp 27339 89
imp 16442 27340
imp 27341 89
imp 27342 89
all 27343
imp 27344 89
imp 5142 27345
imp 27346 23220
imp 27347 89
imp 27348 206
all 27349
imp 4491 27350
imp 676 27351
+ 17484 17
= 27353 0
imp 27354 285
+ 16485 127
= 64 27356
imp 27357 89
imp 16548 27358
imp 27359 89
imp 27360 89
all 27361
imp 27362 89
imp 27354 89
imp 27364 11360
imp 5776 27365
imp 27366 89
imp 27363 27367
imp 27368 89
imp 27369 89
imp 27355 27370
imp 27371 89
imp 27372 89
imp 16534 27373
imp 27374 89
imp 27375 89
all 27376
imp 27377 89
imp 11315 27378
imp 27379 23299
imp 27380 89
imp 27381 206
all 27382
imp 16266 27383
imp 676 27384
all 27385
spec 3815 476 5376
spec 27386 350 27387
spec 27352 540 27388
spec 667 142 5376
mp 27319 27389 27390
mp 27265 27391 5376
spec 27315 1 27392
mp 27107 27393 5376
subst 258 1 0 27394 15391
subst 18023 0 1 27395 20858
subst 27144 17 5 27292 27396
+ 4317 350
s 27398
= 27399 0
imp 27400 285
= 64 3828
imp 27402 89
imp 4837 27403
imp 27404 89
imp 27405 89
all 27406
imp 27407 89
imp 27400 89
imp 27409 5409
imp 4771 27410
imp 27411 89
imp 27408 27412
imp 27413 89
imp 27414 89
imp 27401 27415
imp 27416 89
imp 27417 89
imp 4823 27418
imp 27419 89
imp 27420 89
all 27421
imp 27422 89
imp 2403 27423
imp 27424 5427
imp 27425 89
= 184 27206
imp 27427 89
all 27428
imp 27429 89
imp 27430 498
all 27431
all 27432
s 27042
* 27434 5
s 27435
= 349 27436
imp 27437 89
all 27438
imp 27439 89
* 1 27436
+ 27441 127
= 17 27442
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
imp 27440 27447
imp 27448 89
imp 27449 89
imp 27433 27450
imp 27451 89
imp 27452 89
imp 303 27453
imp 27454 89
imp 27455 89
all 27456
imp 27457 89
imp 27458 89
all 27459
imp 27460 89
imp 27461 22062
imp 27462 89
imp 27463 89
all 27464
imp 27465 89
s 27150
= 184 27467
imp 27468 89
all 27469
imp 27470 89
imp 27471 498
all 27472
all 27473
s 27158
* 27475 5
s 27476
= 349 27477
imp 27478 89
all 27479
imp 27480 89
* 1 27477
+ 27482 127
= 17 27483
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
imp 27481 27488
imp 27489 89
imp 27490 89
imp 27474 27491
imp 27492 89
imp 27493 89
imp 303 27494
imp 27495 89
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
all 27500
imp 27501 89
imp 27502 22141
imp 27503 89
imp 27504 89
all 27505
imp 27506 89
= 3828 0
imp 27508 285
= 64 26999
imp 27510 89
imp 16366 27511
imp 27512 89
imp 27513 89
all 27514
imp 27515 89
imp 27508 89
imp 27517 21685
imp 5131 27518
imp 27519 89
imp 27516 27520
imp 27521 89
imp 27522 89
imp 27509 27523
imp 27524 89
imp 27525 89
imp 16352 27526
imp 27527 89
imp 27528 89
all 27529
imp 27530 89
imp 21674 27531
imp 27532 23142
imp 27533 89
imp 27534 23145
imp 27507 27535
imp 27190 27536
imp 27233 11381
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
s 27198
= 184 27543
imp 27544 89
all 27545
imp 27546 89
imp 27547 498
all 27548
all 27549
s 27206
* 27551 5
s 27552
= 349 27553
imp 27554 89
all 27555
imp 27556 89
* 1 27553
+ 27558 127
= 17 27559
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
imp 27557 27564
imp 27565 89
imp 27566 89
imp 27550 27567
imp 27568 89
imp 27569 89
imp 303 27570
imp 27571 89
imp 27572 89
all 27573
imp 27574 89
imp 27575 89
all 27576
imp 27577 89
imp 27578 11465
imp 27579 89
imp 27580 89
all 27581
imp 27582 89
= 26999 0
imp 27584 285
= 64 27042
imp 27586 89
imp 16456 27587
imp 27588 89
imp 27589 89
all 27590
imp 27591 89
imp 27584 89
imp 27593 5207
imp 5201 27594
imp 27595 89
imp 27592 27596
imp 27597 89
imp 27598 89
imp 27585 27599
imp 27600 89
imp 27601 89
imp 16442 27602
imp 27603 89
imp 27604 89
all 27605
imp 27606 89
imp 5142 27607
imp 27608 23220
imp 27609 89
imp 27610 23223
imp 27583 27611
imp 27542 27612
all 27613
+ 23780 2801
= 184 27615
imp 27616 89
all 27617
imp 27618 89
imp 27619 498
all 27620
all 27621
* 27467 5
s 27623
= 349 27624
imp 27625 89
all 27626
imp 27627 89
* 1 27624
+ 27629 127
= 17 27630
imp 27631 89
all 27632
imp 27633 89
imp 27634 89
imp 27628 27635
imp 27636 89
imp 27637 89
imp 27622 27638
imp 27639 89
imp 27640 89
imp 303 27641
imp 27642 89
imp 27643 89
all 27644
imp 27645 89
imp 27646 89
all 27647
imp 27648 89
imp 27649 11631
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
s 27615
= 184 27655
imp 27656 89
all 27657
imp 27658 89
imp 27659 498
all 27660
all 27661
s 27467
* 27663 5
s 27664
= 349 27665
imp 27666 89
all 27667
imp 27668 89
* 1 27665
+ 27670 127
= 17 27671
imp 27672 89
all 27673
imp 27674 89
imp 27675 89
imp 27669 27676
imp 27677 89
imp 27678 89
imp 27662 27679
imp 27680 89
imp 27681 89
imp 303 27682
imp 27683 89
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
all 27688
imp 27689 89
imp 27690 11673
imp 27691 89
imp 27692 89
all 27693
imp 27694 89
= 27042 0
imp 27696 285
= 64 27158
imp 27698 89
imp 16548 27699
imp 27700 89
imp 27701 89
all 27702
imp 27703 89
imp 27696 89
imp 27705 11360
imp 5776 27706
imp 27707 89
imp 27704 27708
imp 27709 89
imp 27710 89
imp 27697 27711
imp 27712 89
imp 27713 89
imp 16534 27714
imp 27715 89
imp 27716 89
all 27717
imp 27718 89
imp 11315 27719
imp 27720 23299
imp 27721 89
imp 27722 3759
imp 27695 27723
imp 27654 27724
all 27725
all 27726
+ 24221 2830
= 184 27728
imp 27729 89
all 27730
imp 27731 89
imp 27732 498
all 27733
all 27734
* 27543 5
s 27736
= 349 27737
imp 27738 89
all 27739
imp 27740 89
* 1 27737
+ 27742 127
= 17 27743
imp 27744 89
all 27745
imp 27746 89
imp 27747 89
imp 27741 27748
imp 27749 89
imp 27750 89
imp 27735 27751
imp 27752 89
imp 27753 89
imp 303 27754
imp 27755 89
imp 27756 89
all 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
imp 27762 3661
imp 27763 89
imp 27764 89
all 27765
imp 27766 89
s 27728
= 184 27768
imp 27769 89
all 27770
imp 27771 89
imp 27772 498
all 27773
all 27774
s 27543
* 27776 5
s 27777
= 349 27778
imp 27779 89
all 27780
imp 27781 89
* 1 27778
+ 27783 127
= 17 27784
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
imp 27782 27789
imp 27790 89
imp 27791 89
imp 27775 27792
imp 27793 89
imp 27794 89
imp 303 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
all 27801
imp 27802 89
imp 27803 3724
imp 27804 89
imp 27805 89
all 27806
imp 27807 89
= 27158 0
imp 27809 285
= 64 27206
imp 27811 89
imp 1676 27812
imp 27813 89
imp 27814 89
all 27815
imp 27816 89
imp 27809 89
imp 27818 1684
imp 1646 27819
imp 27820 89
imp 27817 27821
imp 27822 89
imp 27823 89
imp 27810 27824
imp 27825 89
imp 27826 89
imp 3433 27827
imp 27828 89
imp 27829 89
all 27830
imp 27831 89
imp 3522 27832
imp 27833 3756
imp 27834 89
imp 27835 3759
imp 27808 27836
imp 27767 27837
all 27838
all 27839
all 27840
+ 2549 142
spec 3766 27842 5376
spec 27841 476 27843
spec 27727 5 27844
spec 27614 127 27845
spec 27537 1 27846
mp 27149 27847 5376
+ 2549 540
s 27842
= 27080 1
* 350 476
+ 142 27852
+ 51 27853
= 1 27399
= 27399 1
+ 27853 51
* 476 304
+ 350 27858
+ 27859 51
= 27860 1
+ 51 27852
+ 142 27862
spec 14848 27852 14854
+ 27852 51
+ 142 27865
+ 27858 51
+ 350 27867
= 27868 1740
+ 27858 1
+ 1 27858
= 27870 27871
spec 15 27852 5376
spec 27872 51 27873
refl 27866
law 27875
subst 27869 27865 27862 27874 27876
+ 27859 1
+ 350 27870
= 27878 27879
+ 17161 1
= 27881 14849
all 27882
spec 23 142 5376
spec 27883 27852 27884
spec 27880 51 27885
subst 27861 27866 27863 27877 27886
subst 27861 27863 27854 27864 27887
s 27853
= 1 27860
+ 27853 0
s 27891
+ 27859 0
s 27893
= 27894 208
add0 27853
law 27896
refl 27892
law 27898
subst 27895 27891 27853 27897 27899
addS 27853 0
law 27901
subst 27861 27892 27889 27900 27902
refl 27857
law 27904
subst 27890 27857 27889 27903 27905
= 27399 208
= 27398 1
+ 27852 142
spec 27872 142 27873
= 27398 14238
spec 20599 350 20600
refl 27842
law 27913
subst 27911 2549 27852 27912 27914
subst 27908 27909 27853 27910 27915
refl 27850
law 27917
subst 27907 27842 27853 27916 27918
subst 27856 27889 27857 27906 27919
subst 27856 27857 27854 27888 27920
subst 27855 27850 27854 27921 27918
+ 27852 15001
+ 27858 20196
= 27924 1
+ 51 27909
+ 27858 350
+ 51 27927
= 27928 663
refl 27926
law 27930
subst 27929 27909 27853 27910 27931
+ 27858 663
+ 51 27870
= 27933 27934
* 304 324
+ 27936 8
+ 27936 1
+ 5 27938
= 27937 27939
all 27940
spec 34 27852 5376
spec 27941 51 27942
spec 27935 142 27943
subst 27925 27926 27854 27932 27944
+ 27852 540
+ 27858 351
= 27947 27870
refl 27946
law 27949
subst 27948 540 15001 20274 27950
+ 1 351
= 27080 27952
refl 27849
law 27954
subst 27953 2549 27852 27912 27955
subst 27851 27946 27923 27951 27956
subst 27851 27923 27854 27945 27957
subst 27851 27854 27850 27922 27958
subst 22426 27849 27850 27959 5376
mp 27466 27848 27960
subst 21705 27849 27850 27959 5376
mp 27426 27961 27962
subst 6261 8 17 27397 27963
mp 18578 5376 27964
intro 27965
gen 27966
mp 27109 27143 27967
intro 27968
dne 27969
mp 37 5376 27970
intro 27971
gen 27972
mp 27033 27079 27973
intro 27974
dne 27975
intro 27976
intro 27977
gen 27978
gen 27979
intro 27980
intro 27981
gen 27982
mp 26864 26989 27983
gen 27984
gen 27985
mp 3951 26810 27986
intro 27987
= 391 858
imp 27989 89
all 27990
imp 27991 89
imp 27992 89
= 59 2181
imp 27994 89
all 27995
imp 27996 89
imp 27997 89
= 3784 0
imp 27999 285
= 64 27842
imp 28001 89
imp 378 28002
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
imp 27999 89
imp 28008 396
imp 389 28009
imp 28010 89
imp 28007 28011
imp 28012 89
imp 28013 89
imp 28000 28014
imp 28015 89
imp 28016 89
imp 286 28017
imp 28018 89
imp 28019 89
all 28020
imp 28021 89
imp 280 28022
imp 28023 414
imp 28024 89
imp 28025 206
all 28026
imp 27998 28027
spec 3776 1955 5376
spec 28028 17 28029
imp 1040 201
imp 2237 28031
spec 11753 17 11754
spec 28032 1 28033
mp 836 28034 5376
imp 207 1040
imp 1385 28036
spec 3780 17 5376
spec 28037 1 28038
= 391 774
imp 28040 89
all 28041
imp 28042 89
= 1381 2180
imp 28044 89
all 28045
imp 28046 89
= 1381 18580
imp 28048 89
all 28049
imp 28050 89
imp 28051 1385
imp 28047 28052
= 1679 18
imp 28054 89
all 28055
imp 28056 89
imp 28057 1683
imp 1772 28058
all 28059
spec 2035 17 5376
spec 28060 69 28061
spec 28053 1 28062
= 69 69
spec 28041 5 5376
refl 69
law 28066
mp 28064 28065 28067
intro 28068
mp 28043 28063 28069
mp 27992 28070 5376
mp 395 28039 28071
mp 676 19966 5376
mp 7356 28073 16100
intro 28074
mp 207 28072 28075
mp 136 28035 28076
mp 195 11744 28077
intro 28078
mp 27993 28030 28079
intro 28080
intro 28081
gen 28082
gen 28083
gen 28084
mp 3816 27988 28085
intro 28086
all 4404
imp 28088 89
= 128 163
imp 28090 89
all 28091
imp 28092 89
= 143 161
imp 28094 89
all 28095
imp 28096 89
imp 21010 1040
imp 28097 28098
spec 19424 70 19425
spec 28099 5 28100
= 143 2086
imp 28102 89
all 28103
imp 28104 89
imp 676 28105
spec 705 17 5376
spec 28106 1 28107
spec 13636 1 13637
mp 112 28109 5464
subst 206 0 1 5376 13642
mp 206 5376 28111
intro 28112
mp 7357 28110 28113
mp 676 28108 28114
mp 28093 28101 28115
= 163 1
imp 28117 21010
spec 125 70 5376
spec 28118 5 28119
mp 1416 28120 5376
mp 28089 28116 28121
intro 28122
= 163 391
refl 70
law 28125
subst 28124 1 0 5376 28126
subst 28117 18425 0 22698 28127
= 1 163
subst 28129 70 5 5376 28126
subst 2195 70 0 28128 28130
mp 285 5376 28131
intro 28132
mp 207 28123 28133
mp 132 5376 28134
intro 28135
gen 28136
mp 1418 5376 28137
intro 28138
dne 28139
intro 28140
intro 28141
gen 28142
gen 28143
mp 3781 28087 28144
intro 28145
mp 415 5376 15944
intro 28147
dne 28148
mp 412 28149 5376
mp 206 5376 28150
intro 28151
imp 3493 206
= 70 127
imp 28154 89
all 28155
imp 28156 89
imp 28157 89
imp 1676 1370
imp 28159 89
imp 28160 89
all 28161
imp 28162 89
imp 1380 1684
imp 1646 28164
imp 28165 89
imp 28163 28166
imp 28167 89
imp 28168 89
imp 1338 28169
imp 28170 89
imp 28171 89
imp 3433 28172
imp 28173 89
imp 28174 89
all 28175
imp 28176 89
imp 28177 206
all 28178
imp 396 28179
spec 3772 5 5376
spec 28180 17 28181
mp 28158 28182 5376
spec 28153 1 28183
mp 411 5376 5376
intro 28185
intro 28186
mp 415 5376 28187
intro 28188
dne 28189
mp 280 28190 5376
mp 410 28184 28191
mp 206 5376 28192
intro 28193
mp 412 28152 28194
intro 28195
dne 28196
intro 28197
gen 28198
intro 28199
gen 28200
gen 28201
mp 3777 28146 28202
intro 28203
imp 1335 429
imp 1337 429
= 1495 127
imp 28207 89
imp 18917 28208
imp 28209 89
imp 28210 89
all 28211
imp 28212 89
imp 2112 89
imp 1380 28214
imp 1379 28215
imp 28216 89
imp 28213 28217
imp 28218 89
imp 28219 89
imp 28206 28220
imp 28221 89
imp 28222 89
imp 28205 28223
imp 28224 89
imp 1744 429
imp 287 429
imp 18931 380
imp 28228 89
imp 28229 89
all 28230
imp 28231 89
imp 28232 3421
imp 28233 89
imp 28234 89
imp 28227 28235
imp 28236 89
imp 28237 89
imp 28226 28238
imp 28239 89
imp 28240 1337
imp 1784 28241
= 1495 476
imp 28243 89
imp 4236 28244
imp 28245 89
imp 28246 89
all 28247
imp 28248 89
= 2451 127
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
imp 2405 28254
imp 2392 28255
imp 28256 89
imp 28249 28257
imp 28258 89
imp 28259 89
imp 16800 28260
imp 28261 89
imp 28262 89
imp 4222 28263
imp 28264 89
= 142 5
imp 4099 28266
imp 28265 28267
all 28268
all 28269
= 1495 304
imp 28271 89
imp 5539 28272
imp 28273 89
imp 28274 89
all 28275
imp 28276 89
= 5404 127
imp 28278 89
all 28279
imp 28280 89
imp 28281 89
imp 6609 28282
imp 4771 28283
imp 28284 89
imp 28277 28285
imp 28286 89
imp 28287 89
imp 7724 28288
imp 28289 89
imp 28290 89
imp 5525 28291
imp 28292 89
imp 25475 1921
imp 28293 28294
all 28295
all 28296
all 28297
imp 17448 1854
imp 28299 89
imp 28300 89
all 28301
imp 28302 89
imp 1864 26008
imp 5131 28304
imp 28305 89
imp 28303 28306
imp 28307 89
imp 28308 89
imp 1822 28309
imp 28310 89
imp 28311 89
imp 17746 28312
imp 28313 89
imp 16366 1899
imp 28315 89
imp 28316 89
all 28317
imp 28318 89
imp 1864 21685
imp 5131 28320
imp 28321 89
imp 28319 28322
imp 28323 89
imp 28324 89
imp 1883 28325
imp 28326 89
imp 28327 89
imp 16352 28328
imp 28329 89
imp 28330 1921
imp 28314 28331
all 28332
all 28333
all 28334
all 28335
spec 1928 127 5376
spec 28336 17 28337
spec 28298 5 28338
spec 28270 1 28339
spec 1924 0 28340
spec 28242 17 28341
mp 1397 28342 5376
mp 28205 5376 18495
mp 28206 5376 18495
imp 647 344
all 28346
all 28347
imp 28348 651
imp 28349 89
imp 28350 89
imp 303 28351
imp 28352 89
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
= 13598 17
imp 28360 89
imp 28359 28361
imp 28362 89
spec 28211 51 5376
spec 1249 127 5376
mp 28359 5376 28365
spec 56 17 5376
mp 28360 28366 28367
intro 28368
mp 28363 28364 28369
intro 28370
mp 28213 5376 28371
intro 20000
mp 28216 28372 28373
intro 28374
mp 28219 28345 28375
intro 28376
mp 28222 28344 28377
intro 28378
mp 28225 28343 28379
mp 285 5376 28380
intro 28381
gen 28382
mp 1399 5376 28383
intro 28384
dne 28385
intro 28386
gen 28387
intro 28388
gen 28389
gen 28390
mp 3773 28204 28391
intro 28392
= 17 150
imp 23070 4258
imp 28395 89
imp 28396 89
all 28397
= 127 148
= 1 475
spec 14840 17 14841
refl 148
law 28402
subst 28400 148 14147 28401 28403
imp 2410 2404
imp 1337 2404
imp 19910 5181
imp 28407 89
imp 28408 89
imp 303 28409
imp 28410 89
imp 28411 89
all 28412
imp 28413 89
imp 28414 89
all 28415
imp 28416 89
imp 28417 1370
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 28422 16023
imp 28423 89
imp 28424 89
imp 28406 28425
imp 28426 89
imp 28427 89
imp 28405 28428
imp 28429 89
imp 28430 89
all 28431
imp 28432 89
imp 2685 28433
imp 2687 1821
imp 28435 89
imp 28434 28436
imp 28437 89
imp 22828 287
imp 2443 22831
imp 28440 89
imp 28441 89
all 28442
imp 28443 89
imp 22837 2493
imp 2392 28445
imp 28446 89
imp 28444 28447
imp 28448 89
imp 28449 89
imp 28439 28450
imp 28451 89
imp 28452 89
imp 2411 28453
imp 28454 89
imp 28455 89
all 28456
imp 28457 89
imp 2685 28458
imp 28459 2689
imp 28460 89
* 1692 17
= 28462 0
imp 28463 1821
* 542 127
= 64 28465
imp 28466 89
imp 4236 28467
imp 28468 89
imp 28469 89
all 28470
imp 28471 89
imp 28463 89
imp 28473 2493
imp 2392 28474
imp 28475 89
imp 28472 28476
imp 28477 89
imp 28478 89
imp 28464 28479
imp 28480 89
imp 28481 89
imp 4222 28482
imp 28483 89
imp 28484 89
all 28485
imp 28486 89
imp 2685 28487
imp 28488 4255
imp 28489 89
= 28465 0
imp 28491 2404
* 504 142
= 64 28493
imp 28494 89
imp 26690 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
imp 28491 89
imp 28501 5409
imp 4771 28502
imp 28503 89
imp 28500 28504
imp 28505 89
imp 28506 89
imp 28492 28507
imp 28508 89
imp 28509 89
imp 26679 28510
imp 28511 89
imp 28512 89
all 28513
imp 28514 89
imp 2403 28515
imp 5425 1821
imp 28517 89
imp 28516 28518
imp 28519 89
imp 23194 1821
imp 16814 23197
imp 28522 89
imp 28523 89
all 28524
imp 28525 89
imp 23203 5409
imp 4771 28527
imp 28528 89
imp 28526 28529
imp 28530 89
imp 28531 89
imp 28521 28532
imp 28533 89
imp 28534 89
imp 16799 28535
imp 28536 89
imp 28537 89
all 28538
imp 28539 89
imp 2403 28540
imp 5425 287
imp 28542 89
imp 28541 28543
imp 28544 89
imp 4837 380
imp 28546 89
imp 28547 89
all 28548
imp 28549 89
imp 390 5409
imp 4771 28551
imp 28552 89
imp 28550 28553
imp 28554 89
imp 28555 89
imp 288 28556
imp 28557 89
imp 28558 89
imp 4823 28559
imp 28560 89
imp 28561 89
all 28562
imp 28563 89
imp 2403 28564
imp 28565 5427
imp 28566 89
= 142 128
imp 28567 28568
imp 28545 28569
imp 28520 28570
= 28493 0
imp 28572 4486
* 3667 350
= 64 28574
imp 28575 89
imp 17558 28576
imp 28577 89
imp 28578 89
all 28579
imp 28580 89
imp 28572 89
imp 28582 21685
imp 5131 28583
imp 28584 89
imp 28581 28585
imp 28586 89
imp 28587 89
imp 28573 28588
imp 28589 89
imp 28590 89
imp 23544 28591
imp 28592 89
imp 28593 89
all 28594
imp 28595 89
imp 21674 28596
imp 28597 23563
imp 28598 89
imp 23273 1337
imp 16338 23276
imp 28601 89
imp 28602 89
all 28603
imp 28604 89
imp 23282 21685
imp 5131 28606
imp 28607 89
imp 28605 28608
imp 28609 89
imp 28610 89
imp 28600 28611
imp 28612 89
imp 28613 89
imp 16324 28614
imp 28615 89
imp 28616 89
all 28617
imp 28618 89
imp 21674 28619
imp 28620 21703
imp 28621 89
imp 28330 89
all 28623
imp 28624 89
imp 21674 28625
imp 28626 23142
imp 28627 89
imp 28628 7967
imp 28622 28629
imp 28599 28630
all 28631
= 28574 0
imp 28633 287
* 2971 476
= 64 28635
imp 28636 89
imp 5301 28637
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
imp 28633 89
imp 28643 5207
imp 5201 28644
imp 28645 89
imp 28642 28646
imp 28647 89
imp 28648 89
imp 28634 28649
imp 28650 89
imp 28651 89
imp 5287 28652
imp 28653 89
imp 28654 89
all 28655
imp 28656 89
imp 5142 28657
imp 28658 5320
imp 28659 89
imp 23352 1337
imp 16420 23355
imp 28662 89
imp 28663 89
all 28664
imp 28665 89
imp 23361 5207
imp 5201 28667
imp 28668 89
imp 28666 28669
imp 28670 89
imp 28671 89
imp 28661 28672
imp 28673 89
imp 28674 89
imp 16406 28675
imp 28676 89
imp 28677 89
all 28678
imp 28679 89
imp 5142 28680
imp 28681 21827
imp 28682 89
imp 5142 25594
imp 28684 23220
imp 28685 89
imp 28686 2662
imp 28683 28687
imp 28660 28688
all 28689
all 28690
* 2971 142
= 28692 0
imp 28693 287
* 2838 350
= 64 28695
imp 28696 89
imp 11443 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
imp 28693 89
imp 28703 11360
imp 5776 28704
imp 28705 89
imp 28702 28706
imp 28707 89
imp 28708 89
imp 28694 28709
imp 28710 89
imp 28711 89
imp 11429 28712
imp 28713 89
imp 28714 89
all 28715
imp 28716 89
imp 11315 28717
imp 28718 11462
imp 28719 89
= 2971 0
imp 28721 1337
= 64 2838
imp 28723 89
imp 16512 28724
imp 28725 89
imp 28726 89
all 28727
imp 28728 89
imp 28721 89
imp 28730 11360
imp 5776 28731
imp 28732 89
imp 28729 28733
imp 28734 89
imp 28735 89
imp 28722 28736
imp 28737 89
imp 28738 89
imp 16498 28739
imp 28740 89
imp 28741 89
all 28742
imp 28743 89
imp 11315 28744
imp 28745 21897
imp 28746 89
imp 16548 1899
imp 28748 89
imp 28749 89
all 28750
imp 28751 89
imp 1864 11360
imp 5776 28753
imp 28754 89
imp 28752 28755
imp 28756 89
imp 28757 89
imp 1883 28758
imp 28759 89
imp 28760 89
imp 16534 28761
imp 28762 89
imp 28763 89
all 28764
imp 28765 89
imp 11315 28766
imp 28767 23299
imp 28768 89
imp 28769 2662
imp 28747 28770
imp 28720 28771
all 28772
all 28773
all 28774
imp 207 28775
imp 22837 28776
imp 11651 2589
imp 28778 89
imp 28779 89
all 28780
imp 28781 89
imp 2557 5839
imp 5833 28783
imp 28784 89
imp 28782 28785
imp 28786 89
imp 28787 89
imp 2587 28788
imp 28789 89
imp 28790 89
imp 11637 28791
imp 28792 89
imp 28793 89
all 28794
imp 28795 89
imp 5787 28796
imp 28797 11670
imp 28798 89
imp 16998 2611
imp 28800 89
imp 28801 89
all 28802
imp 28803 89
imp 2405 5839
imp 5833 28805
imp 28806 89
imp 28804 28807
imp 28808 89
imp 28809 89
imp 2609 28810
imp 28811 89
imp 28812 89
imp 16984 28813
imp 28814 89
imp 28815 89
all 28816
imp 28817 89
imp 5787 28818
imp 28819 21969
imp 28820 89
imp 5859 2662
imp 28821 28822
imp 28799 28823
all 28824
all 28825
all 28826
imp 207 28827
imp 2586 28828
all 28829
spec 2711 350 5376
spec 28830 577 28831
spec 28777 5 28832
mp 22808 28833 24551
= 0 5
spec 7358 5 7359
imp 501 19923
imp 28837 89
imp 28838 89
imp 303 28839
imp 28840 89
imp 28841 89
all 28842
imp 28843 89
imp 28844 89
all 28845
imp 28846 89
imp 5127 676
spec 2763 476 5376
spec 28848 5 28849
mp 28847 28850 5376
mp 672 28836 28851
mp 28835 28852 16081
intro 28853
mp 2586 28834 28854
spec 28691 127 28855
spec 28632 17 28856
spec 28571 142 28857
imp 26690 3143
imp 28859 89
imp 28860 89
all 28861
imp 28862 89
imp 28863 5547
imp 28864 89
imp 28865 89
imp 5149 28866
imp 28867 89
imp 28868 89
imp 26679 28869
imp 28870 89
imp 28871 89
all 28872
imp 28873 89
imp 2403 28874
imp 28875 28518
imp 28876 89
s 28493
+ 28878 1
= 28879 19747
imp 28880 89
all 28881
imp 28882 89
+ 19752 28493
= 17 28884
imp 28885 89
all 28886
imp 28887 89
imp 28888 89
imp 28883 28889
imp 28890 89
imp 28891 89
imp 23046 28892
imp 28893 89
imp 28894 89
imp 303 28895
imp 28896 89
imp 28897 89
all 28898
imp 28899 89
imp 28900 89
all 28901
imp 28902 89
= 541 23090
imp 28904 89
all 28905
imp 28906 89
+ 23095 142
= 17 28908
imp 28909 89
all 28910
imp 28911 89
imp 28912 89
imp 28907 28913
imp 28914 89
imp 28915 89
imp 23087 28916
imp 28917 89
imp 28918 89
imp 303 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 28924 89
all 28925
imp 28926 89
imp 23115 119
imp 28927 28928
= 541 23163
imp 28930 89
all 28931
imp 28932 89
+ 23168 142
= 17 28934
imp 28935 89
all 28936
imp 28937 89
imp 28938 89
imp 28933 28939
imp 28940 89
imp 28941 89
imp 23160 28942
imp 28943 89
imp 28944 89
imp 303 28945
imp 28946 89
imp 28947 89
all 28948
imp 28949 89
imp 28950 89
all 28951
imp 28952 89
imp 23188 119
imp 28953 28954
all 28955
spec 2779 577 5376
spec 28956 1 28957
spec 28929 578 28958
mp 23070 28959 5376
* 3667 127
s 28961
+ 28962 1
= 28963 23090
imp 28964 89
all 28965
imp 28966 89
+ 23095 28961
= 17 28968
imp 28969 89
all 28970
imp 28971 89
imp 28972 89
imp 28967 28973
imp 28974 89
imp 28975 89
imp 23087 28976
imp 28977 89
imp 28978 89
imp 303 28979
imp 28980 89
imp 28981 89
all 28982
imp 28983 89
imp 28984 89
all 28985
imp 28986 89
imp 5127 28987
spec 1214 476 5376
spec 28988 5 28989
mp 28847 28990 5376
mp 28903 28960 28991
subst 28877 1 578 28992 5376
mp 28490 28858 28993
mp 28461 28994 5376
mp 28438 28995 5376
subst 6261 14147 148 28404 28996
intro 28997
mp 4257 5376 5376
intro 28999
intro 29000
mp 28395 5376 29001
intro 29002
dne 29003
mp 4257 28998 29004
intro 29005
mp 23070 5376 5376
intro 29007
intro 29008
mp 28395 5376 29009
intro 29010
dne 29011
mp 23070 29006 29012
intro 29013
mp 28396 29014 5376
mp 28399 5376 29015
intro 29016
gen 29017
mp 28398 5376 29018
intro 29019
dne 29020
intro 29021
mp 3660 5376 5376
intro 29023
intro 29024
mp 3662 5376 29025
intro 29026
dne 29027
mp 3660 29022 29028
intro 29029
mp 3612 5376 5376
intro 29031
intro 29032
mp 3662 5376 29033
intro 29034
dne 29035
mp 3612 29030 29036
intro 29037
mp 3663 29038 5376
mp 28394 5376 29039
intro 29040
gen 29041
mp 3665 5376 29042
intro 29043
dne 29044
intro 29045
intro 29046
intro 29047
gen 29048
gen 29049
gen 29050
gen 29051
gen 29052
mp 3767 28393 29053
intro 29054
imp 3612 3724
imp 29056 89
imp 29057 89
all 29058
imp 16031 89
all 29060
imp 29061 89
imp 2685 29062
imp 29063 2699
imp 29064 89
imp 29065 6261
imp 28438 29066
imp 4801 380
imp 29068 89
imp 29069 89
all 29070
imp 29071 89
imp 29072 28553
imp 29073 89
imp 29074 89
imp 1746 29075
imp 29076 89
imp 29077 89
imp 4767 29078
imp 29079 89
imp 29080 89
all 29081
imp 29082 89
imp 2403 29083
imp 29084 22776
imp 29085 89
imp 28567 119
imp 29086 29087
all 29088
spec 3503 1 5376
spec 3502 142 29090
spec 29089 127 29091
spec 29067 17 29092
imp 28417 3143
imp 29094 89
imp 29095 89
all 29096
imp 29097 89
imp 29098 3863
imp 29099 89
imp 29100 89
imp 5149 29101
imp 29102 89
imp 29103 89
imp 28405 29104
imp 29105 89
imp 29106 89
all 29107
imp 29108 89
imp 2685 29109
imp 29110 28436
imp 29111 89
imp 5244 2195
imp 531 29113
imp 5127 119
imp 5614 29115
all 29116
spec 2779 350 5376
spec 29117 5 29118
spec 29114 1 29119
mp 569 29120 5376
mp 3612 29121 5376
subst 29112 5 1 29122 5376
mp 3660 29093 29123
mp 3723 29124 5376
intro 29125
mp 3723 5376 5376
intro 29127
intro 29128
mp 29056 5376 29129
intro 29130
dne 29131
mp 3723 29126 29132
intro 29133
mp 29056 5376 29033
intro 29135
dne 29136
mp 3612 29134 29137
intro 29138
mp 29057 29139 5376
mp 18578 5376 29140
intro 29141
gen 29142
mp 29059 5376 29143
intro 29144
dne 29145
intro 29146
mp 3549 5376 5376
intro 29148
intro 29149
mp 3551 5376 29150
intro 29151
dne 29152
mp 3549 29147 29153
intro 29154
mp 3515 5376 5376
intro 29156
intro 29157
mp 3551 5376 29158
intro 29159
dne 29160
mp 3515 29155 29161
intro 29162
mp 3552 29163 5376
mp 37 5376 29164
intro 29165
gen 29166
mp 3554 5376 29167
intro 29168
dne 29169
intro 29170
intro 29171
gen 29172
gen 29173
gen 29174
gen 29175
mp 3588 29055 29176
intro 29177
mp 3495 5376 5376
intro 29179
intro 29180
mp 3497 5376 29181
intro 29182
dne 29183
mp 3164 29184 5376
subst 258 1 0 29185 15391
mp 3165 5376 5376
intro 29187
intro 29188
mp 3476 5376 29189
intro 29190
dne 29191
mp 3164 29192 5376
subst 2195 0 1 29186 29193
mp 119 5376 29194
intro 29195
imp 1719 2611
imp 29197 89
imp 29198 89
all 29199
imp 29200 89
imp 2405 1684
imp 1646 29202
imp 29203 89
imp 29201 29204
imp 29205 89
imp 29206 89
imp 2412 29207
imp 29208 89
imp 29209 89
imp 3523 29210
imp 29211 89
imp 29212 89
all 29213
imp 29214 89
imp 1676 2611
imp 29216 89
imp 29217 89
all 29218
imp 29219 89
imp 29220 29204
imp 29221 89
imp 29222 89
imp 4086 29223
imp 29224 89
imp 29225 89
imp 3433 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
imp 29231 2195
imp 29215 29232
imp 4365 6603
imp 29234 89
imp 29235 89
all 29236
imp 29237 89
imp 6609 1909
imp 1863 29239
imp 29240 89
imp 29238 29241
imp 29242 89
imp 29243 89
imp 4487 29244
imp 29245 89
imp 29246 89
imp 4351 29247
imp 29248 89
imp 29249 89
all 29250
imp 29251 89
imp 1897 6603
imp 29253 89
imp 29254 89
all 29255
imp 29256 89
imp 29257 29241
imp 29258 89
imp 29259 89
imp 4505 29260
imp 29261 89
imp 29262 89
imp 1882 29263
imp 29264 89
imp 29265 89
all 29266
imp 29267 89
imp 29268 119
imp 29252 29269
all 29270
imp 2645 380
imp 29272 89
imp 29273 89
all 29274
imp 29275 89
imp 29276 5384
imp 29277 89
imp 29278 89
imp 288 29279
imp 29280 89
imp 29281 89
imp 2631 29282
imp 29283 89
imp 29284 89
all 29285
imp 29286 89
imp 29287 119
imp 5395 29288
all 29289
all 29290
spec 3454 17 5376
spec 29291 127 29292
spec 29271 5 29293
spec 29233 1 29294
mp 3475 5376 5376
intro 29296
intro 29297
mp 3476 5376 29298
intro 29299
dne 29300
mp 2380 29301 5376
mp 3474 29295 29302
mp 3494 5376 5376
intro 29304
intro 29305
mp 3497 5376 29306
intro 29307
dne 29308
mp 2380 29309 5376
mp 3493 29303 29310
mp 119 5376 29311
intro 29312
mp 3164 29196 29313
intro 29314
dne 29315
intro 29316
intro 29317
gen 29318
gen 29319
gen 29320
gen 29321
mp 3504 29178 29322
intro 29323
imp 4365 1899
imp 29325 89
imp 29326 89
all 29327
imp 29328 89
imp 29329 1912
imp 29330 89
imp 29331 89
imp 2469 29332
imp 29333 89
imp 29334 89
imp 4351 29335
imp 29336 89
imp 29337 89
all 29338
= 1761 350
imp 29340 89
imp 1852 29341
imp 29342 89
imp 29343 89
all 29344
imp 29345 89
= 1865 17
imp 29347 89
all 29348
imp 29349 89
imp 29350 89
imp 1864 29351
imp 1863 29352
imp 29353 89
imp 29346 29354
imp 29355 89
imp 29356 89
imp 1822 29357
imp 29358 89
imp 29359 89
imp 1820 29360
imp 29361 89
imp 2443 2611
imp 29363 89
imp 29364 89
all 29365
imp 29366 89
imp 29367 2619
imp 29368 89
imp 29369 89
imp 2412 29370
imp 29371 89
imp 29372 89
imp 2411 29373
imp 29374 89
imp 29375 18598
imp 28265 29376
= 3968 304
imp 29378 89
imp 26690 29379
imp 29380 89
imp 29381 89
all 29382
imp 29383 89
= 5404 142
imp 29385 89
all 29386
imp 29387 89
imp 29388 89
imp 6609 29389
imp 4771 29390
imp 29391 89
imp 29384 29392
imp 29393 89
imp 29394 89
imp 17643 29395
imp 29396 89
imp 29397 89
imp 26679 29398
imp 29399 89
imp 25475 18616
imp 29400 29401
all 29402
imp 6767 4486
imp 17558 25998
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
imp 29409 26011
imp 29410 89
imp 29411 89
imp 29404 29412
imp 29413 89
imp 29414 89
imp 23544 29415
imp 29416 89
imp 25534 18636
imp 29417 29418
all 29419
all 29420
imp 5301 26063
imp 29422 89
imp 29423 89
all 29424
imp 29425 89
imp 29426 26076
imp 29427 89
imp 29428 89
imp 17303 29429
imp 29430 89
imp 29431 89
imp 5287 29432
imp 29433 89
imp 16456 6965
imp 29435 89
imp 29436 89
all 29437
imp 29438 89
imp 6971 5207
imp 5201 29440
imp 29441 89
imp 29439 29442
imp 29443 89
imp 29444 89
imp 6949 29445
imp 29446 89
imp 29447 89
imp 16442 29448
imp 29449 89
imp 29450 1921
imp 29434 29451
all 29452
all 29453
all 29454
imp 11443 1854
imp 29456 89
imp 29457 89
all 29458
imp 29459 89
imp 1864 26161
imp 5776 29461
imp 29462 89
imp 29460 29463
imp 29464 89
imp 29465 89
imp 1822 29466
imp 29467 89
imp 29468 89
imp 11429 29469
imp 29470 89
imp 28763 1921
imp 29471 29472
all 29473
all 29474
all 29475
all 29476
spec 1928 350 5376
spec 29477 142 29478
spec 29455 127 29479
spec 29421 5 29480
spec 29403 17 29481
spec 29377 1 29482
mp 29362 29483 5376
mp 29337 29484 5376
mp 18578 5376 29485
intro 29486
gen 29487
mp 29339 5376 29488
intro 29489
dne 29490
mp 37 5376 29491
intro 29492
gen 29493
mp 3431 5376 29494
intro 29495
dne 29496
intro 29497
intro 29498
gen 29499
gen 29500
gen 29501
gen 29502
mp 3455 29324 29503
intro 29504
imp 3187 89
spec 213 1 5376
mp 207 29507 5376
imp 1550 3279
imp 29509 89
imp 29510 89
all 29511
imp 29512 89
imp 906 29513
imp 1379 29514
imp 29515 89
imp 4401 29516
imp 29517 89
imp 29518 89
imp 16254 29519
imp 29520 89
imp 29521 89
all 29522
imp 29523 89
= 349 1425
imp 29525 89
all 29526
imp 29527 89
imp 29528 89
imp 710 29529
imp 29530 89
imp 29531 89
imp 3965 29532
imp 29533 89
imp 29534 89
all 29535
imp 29536 89
imp 672 29537
imp 1646 29538
imp 29539 89
imp 2166 29540
imp 29541 89
imp 29542 89
imp 5002 29543
imp 29544 89
imp 29545 89
all 29546
imp 29547 89
subst 274 5 208 5376 5462
= 3345 1425
imp 29550 89
all 29551
imp 29552 89
imp 29553 89
imp 3343 29554
imp 29555 89
imp 29556 89
imp 3965 29557
imp 29558 89
imp 29559 89
all 29560
imp 29561 89
imp 3339 29562
imp 1646 29563
imp 29564 89
imp 3335 29565
imp 29566 89
imp 29567 89
imp 5002 29568
imp 29569 89
imp 29570 89
all 29571
imp 29572 89
spec 3371 17 5376
imp 284 89
imp 18100 2148
spec 427 17 5376
spec 29576 51 29577
mp 29575 29578 5376
mp 389 29574 29579
spec 29573 1 29580
subst 29548 208 5 29549 29581
mp 29524 5376 29582
intro 29583
gen 29584
mp 211 29508 29585
intro 29586
dne 29587
mp 3411 5376 29588
intro 29589
spec 3409 0 5376
imp 284 429
imp 28348 1456
imp 29593 89
imp 29594 89
imp 303 29595
imp 29596 89
imp 29597 89
all 29598
imp 29599 89
imp 29600 89
all 29601
imp 29602 89
imp 29603 3315
imp 29604 89
imp 29605 89
all 29606
imp 29607 89
imp 676 29608
imp 389 29609
imp 29610 89
imp 3189 29611
imp 29612 89
imp 29613 89
imp 29592 29614
imp 29615 89
spec 3404 5 5376
subst 29616 0 1 16100 29617
mp 3225 29591 29618
intro 29619
mp 3411 5376 29620
intro 29621
mp 207 29590 29622
intro 29623
dne 29624
mp 3411 5376 29625
intro 29626
imp 284 29616
spec 3407 5 5376
spec 29628 1 29629
mp 3187 29630 5376
mp 3225 29591 29631
intro 29632
mp 3411 5376 29633
intro 29634
mp 29506 29627 29635
intro 29636
dne 29637
gen 29638
gen 29639
mp 3413 29505 29640
intro 29641
mp 3188 5376 18495
mp 3189 5376 18495
imp 136 251
imp 389 29645
spec 26382 5 26383
spec 29646 51 29647
mp 269 29648 5376
mp 3187 29649 5376
mp 26376 26377 29650
intro 29651
dne 29652
intro 29653
intro 29654
mp 3219 29644 29655
intro 29656
mp 3222 29643 29657
intro 29658
intro 29659
gen 29660
gen 29661
mp 3408 29642 29662
intro 29663
mp 3377 5376 18495
mp 3378 5376 18495
spec 196 0 5376
imp 15393 89
all 29668
imp 29669 89
imp 112 676
imp 3382 29671
spec 13702 0 13703
spec 29672 0 29673
mp 3382 29674 5376
spec 107 0 5376
mp 29670 29675 29676
mp 3382 29667 29677
intro 29678
dne 29679
intro 29680
intro 29681
mp 3398 29666 29682
intro 29683
mp 3401 29665 29684
intro 29685
gen 29686
mp 3405 29664 29687
intro 29688
= 26811 0
imp 29690 206
= 663 328
imp 29692 89
all 29693
imp 29694 89
= 8 3344
imp 29696 89
all 29697
imp 29698 89
s 3344
+ 29700 1
= 29701 3244
imp 29702 89
all 29703
imp 29704 89
imp 29705 89
imp 29699 29706
imp 29707 89
imp 29708 89
imp 3243 29709
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
imp 29695 29714
imp 389 29715
imp 29716 89
imp 29691 29717
imp 29718 89
imp 29719 89
imp 3229 29720
imp 29721 89
imp 29722 89
all 29723
imp 29724 89
imp 3369 29725
all 29726
imp 5049 206
= 663 51
imp 29729 89
all 29730
imp 29731 89
= 247 3204
imp 29733 89
all 29734
imp 29735 89
imp 29736 89
imp 3376 29737
imp 29738 89
imp 29739 89
imp 1297 29740
imp 29741 89
imp 29742 89
all 29743
imp 29744 89
imp 29732 29745
imp 269 29746
imp 29747 89
imp 29728 29748
imp 29749 89
imp 29750 89
imp 4667 29751
imp 29752 89
imp 29753 89
all 29754
imp 29755 89
ind 3369
imp 5049 429
= 247 3383
imp 29759 89
all 29760
imp 29761 89
imp 29762 89
imp 3376 29763
imp 29764 89
imp 29765 89
imp 1467 29766
imp 29767 89
imp 29768 89
all 29769
imp 29770 89
imp 29732 29771
imp 251 29772
imp 29773 89
imp 29758 29774
imp 29775 89
imp 29776 89
imp 3377 29777
imp 29778 89
spec 29754 0 5376
spec 3227 1 5376
spec 3226 51 29781
mp 251 29782 5376
mp 29779 29780 29783
intro 29784
mp 29756 29757 29785
= 328 0
imp 29787 206
= 663 3344
imp 29789 89
all 29790
imp 29791 89
= 8 1185
imp 29793 89
all 29794
imp 29795 89
s 1185
+ 29797 1
= 29798 1220
imp 29799 89
all 29800
imp 29801 89
imp 29802 89
imp 29796 29803
imp 29804 89
imp 29805 89
imp 1550 29806
imp 29807 89
imp 29808 89
all 29809
imp 29810 89
imp 29792 29811
imp 1379 29812
imp 29813 89
imp 29788 29814
imp 29815 89
imp 29816 89
imp 16254 29817
imp 29818 89
imp 29819 89
all 29820
imp 29821 89
= 663 348
imp 29823 89
all 29824
imp 29825 89
= 183 0
imp 29827 206
= 8 540
imp 29829 89
all 29830
imp 29831 89
+ 1185 1
= 29833 1220
imp 29834 89
all 29835
imp 29836 89
imp 29837 89
imp 29832 29838
imp 29839 89
imp 29840 89
imp 1550 29841
imp 29842 89
imp 29843 89
all 29844
imp 29845 89
imp 29826 29846
imp 1379 29847
imp 29848 89
imp 29828 29849
imp 29850 89
imp 29851 89
imp 16254 29852
imp 29853 89
imp 29854 29846
imp 29826 29855
imp 1379 29856
imp 29545 29537
imp 672 29858
imp 1646 29859
all 29860
spec 3270 17 5376
spec 29861 6 29862
spec 29857 1 29863
mp 389 29864 5376
spec 667 5 5376
mp 3339 29865 29866
mp 3366 29867 5376
= 3344 0
imp 29869 206
= 663 1185
imp 29871 89
all 29872
imp 29873 89
= 8 27260
imp 29875 89
all 29876
imp 29877 89
s 27260
+ 29879 1
= 29880 1425
imp 29881 89
all 29882
imp 29883 89
imp 29884 89
imp 29878 29885
imp 29886 89
imp 29887 89
imp 3965 29888
imp 29889 89
imp 29890 89
all 29891
imp 29892 89
imp 29874 29893
imp 1646 29894
imp 29895 89
imp 29870 29896
imp 29897 89
imp 29898 89
imp 5002 29899
imp 29900 89
imp 29901 89
all 29902
imp 29903 89
imp 1335 3334
imp 29787 3334
= 184 1692
imp 29907 89
all 29908
imp 29909 89
imp 29910 1354
all 29911
all 29912
* 27260 5
s 29914
= 349 29915
imp 29916 89
all 29917
imp 29918 89
* 1 29915
+ 29920 127
= 17 29921
imp 29922 89
all 29923
imp 29924 89
imp 29925 89
imp 29919 29926
imp 29927 89
imp 29928 89
imp 29913 29929
imp 29930 89
imp 29931 89
imp 303 29932
imp 29933 89
imp 29934 89
all 29935
imp 29936 89
imp 29937 89
all 29938
imp 29939 89
imp 29940 29806
imp 29941 89
imp 29942 89
all 29943
imp 29944 89
imp 29792 29945
imp 1379 29946
imp 29947 89
imp 29906 29948
imp 29949 89
imp 29950 89
imp 29905 29951
imp 29952 89
spec 29902 6 5376
imp 1744 29827
imp 206 29827
imp 19628 22572
imp 29957 89
imp 29958 89
imp 303 29959
imp 29960 89
imp 29961 89
all 29962
imp 29963 89
imp 29964 89
all 29965
imp 29966 89
= 184 1425
imp 29968 89
all 29969
imp 29970 89
imp 29971 89
imp 219 29972
imp 29973 89
imp 29974 89
imp 29967 29975
imp 29976 89
imp 29977 89
all 29978
imp 29979 89
imp 676 29980
imp 1646 29981
imp 29982 89
imp 29956 29983
imp 29984 89
imp 29985 89
imp 29955 29986
imp 29987 89
+ 3244 1
= 29989 3344
imp 29990 89
all 29991
imp 29992 89
+ 2298 1
= 29994 5
imp 29995 89
all 29996
imp 29997 89
= 8 2298
imp 29999 89
all 30000
imp 30001 89
= 3244 1
imp 30002 30003
imp 29998 30004
spec 229 1495 5376
spec 30005 328 30006
= 29798 5
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
imp 30012 29796
spec 3182 328 5376
spec 30013 1495 30014
mp 29706 30015 5376
mp 29993 30007 30016
mp 3349 30017 5376
imp 1178 344
all 30019
all 30020
s 25434
+ 30022 1
= 30023 1187
imp 30024 89
all 30025
imp 30026 89
+ 1192 25434
= 17 30028
imp 30029 89
all 30030
imp 30031 89
imp 30032 89
imp 30027 30033
imp 30034 89
imp 30035 89
imp 30021 30036
imp 30037 89
imp 30038 89
imp 303 30039
imp 30040 89
imp 30041 89
all 30042
imp 30043 89
imp 30044 89
all 30045
imp 30046 89
imp 29940 29988
imp 1646 30048
= 184 1268
imp 30050 89
all 30051
imp 30052 89
imp 30053 89
imp 219 30054
imp 30055 89
imp 30056 89
imp 1897 30057
imp 30058 89
imp 30059 89
all 30060
imp 30061 89
imp 676 30062
imp 1863 30063
imp 30064 89
imp 3307 30065
imp 30066 89
imp 30067 89
imp 1882 30068
imp 30069 89
imp 3965 30070
imp 1863 30071
all 30072
spec 3332 127 5376
spec 30073 6 30074
spec 30049 1495 30075
mp 1379 30076 5376
s 20525
+ 30078 1
= 30079 29915
imp 30080 89
all 30081
imp 30082 89
+ 29920 20525
= 17 30084
imp 30085 89
all 30086
imp 30087 89
imp 30088 89
imp 30083 30089
imp 30090 89
imp 30091 89
imp 29913 30092
imp 30093 89
imp 30094 89
imp 303 30095
imp 30096 89
imp 30097 89
all 30098
imp 30099 89
imp 30100 89
all 30101
imp 30102 89
imp 1368 30103
imp 1178 1662
all 30105
all 30106
= 19631 1187
imp 30108 89
all 30109
imp 30110 89
+ 1192 19629
= 17 30112
imp 30113 89
all 30114
imp 30115 89
imp 30116 89
imp 30111 30117
imp 30118 89
imp 30119 89
imp 30107 30120
imp 30121 89
imp 30122 89
imp 303 30123
imp 30124 89
imp 30125 89
all 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
imp 3965 30131
all 30132
spec 1330 127 5376
spec 30133 5 30134
spec 30104 1 30135
mp 3243 30136 5376
mp 30047 30077 30137
subst 29988 1495 328 30018 30138
mp 29953 29954 30139
intro 30140
mp 29904 5376 30141
intro 30142
imp 29787 285
imp 1368 29806
imp 30145 89
imp 30146 89
all 30147
imp 30148 89
imp 29792 30149
imp 1379 30150
imp 30151 89
imp 30144 30152
imp 30153 89
imp 30154 89
imp 1336 30155
imp 30156 89
spec 29902 5 5376
imp 29869 1337
imp 1760 29888
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
imp 29874 30164
imp 1646 30165
imp 30166 89
imp 30159 30167
imp 30168 89
imp 30169 89
imp 1745 30170
imp 30171 89
imp 29802 30172
imp 29796 30173
imp 1368 30174
imp 29874 30175
imp 1646 30176
= 663 27260
imp 30178 89
all 30179
imp 30180 89
= 1185 0
imp 30182 285
= 8 19632
imp 30184 89
all 30185
imp 30186 89
s 19632
+ 30188 1
= 30189 1268
imp 30190 89
all 30191
imp 30192 89
imp 30193 89
imp 30187 30194
imp 30195 89
imp 30196 89
imp 1897 30197
imp 30198 89
imp 30199 89
all 30200
imp 30201 89
imp 30181 30202
imp 1863 30203
imp 30204 89
imp 30183 30205
imp 30206 89
imp 30207 89
imp 1882 30208
imp 30209 89
imp 29884 30210
imp 29878 30211
imp 3965 30212
imp 30181 30213
imp 1863 30214
all 30215
= 349 1268
imp 30217 89
all 30218
imp 30219 89
= 541 325
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
imp 789 30225
imp 30226 89
imp 30227 89
imp 2645 30228
imp 30229 89
imp 30230 89
all 30231
imp 30232 89
imp 906 30233
imp 2392 30234
imp 30235 89
imp 1338 30236
imp 30237 89
imp 30238 89
imp 2631 30239
imp 30240 89
imp 30220 30241
imp 710 30242
imp 18831 30243
imp 906 30244
imp 2392 30245
all 30246
all 30247
spec 3300 127 5376
spec 30248 328 30249
spec 30216 5 30250
spec 30177 1 30251
mp 1379 30252 5376
spec 667 183 5376
mp 29792 30253 30254
mp 3243 30255 5376
= 349 3344
imp 30257 89
all 30258
imp 30259 89
= 25 540
imp 30261 89
all 30262
imp 30263 89
imp 4601 123
imp 30264 30265
spec 140 1 5376
spec 139 183 30267
spec 30266 328 30268
mp 3343 30269 5376
spec 117 183 5376
mp 30260 30270 30271
mp 29699 30256 30272
mp 29705 30273 5376
mp 30157 30158 30274
intro 30275
mp 29904 5376 30276
intro 30277
mp 29706 30143 30278
intro 30279
dne 30280
intro 30281
mp 3349 5376 5376
intro 30283
intro 30284
mp 3351 5376 30285
intro 30286
dne 30287
mp 3349 30282 30288
intro 30289
mp 3343 5376 5376
intro 30291
intro 30292
mp 3351 5376 30293
intro 30294
dne 30295
mp 3343 30290 30296
intro 30297
mp 3352 5376 5376
intro 30299
intro 30300
mp 3354 5376 30301
intro 30302
dne 30303
mp 3352 30298 30304
intro 30305
mp 3243 5376 5376
intro 30307
intro 30308
mp 3354 5376 30309
intro 30310
dne 30311
mp 3243 30306 30312
intro 30313
mp 3355 30314 5376
mp 29904 5376 30315
intro 30316
gen 30317
mp 3357 29868 30318
intro 30319
dne 30320
mp 29822 5376 30321
intro 30322
gen 30323
mp 3368 5376 30324
intro 30325
dne 30326
intro 30327
gen 30328
mp 29727 29786 30329
intro 30330
gen 30331
mp 3372 29689 30332
intro 30333
= 7 3204
imp 30335 89
all 30336
imp 30337 89
= 349 1220
imp 30339 89
all 30340
imp 30341 89
imp 30342 89
imp 710 30343
imp 30344 89
imp 30345 89
imp 3141 30346
imp 30347 89
imp 30348 89
all 30349
imp 30350 89
imp 672 30351
imp 1379 30352
imp 30353 89
imp 3130 30354
imp 30355 89
imp 30356 89
imp 3129 30357
imp 30358 89
imp 3311 30359
imp 219 30360
imp 378 30361
imp 672 30362
imp 1379 30363
imp 1676 5010
imp 30365 89
imp 30366 89
all 30367
imp 30368 89
imp 906 30369
imp 1646 30370
imp 30371 89
imp 1338 30372
imp 30373 89
imp 30374 89
imp 3433 30375
imp 30376 89
imp 30342 30377
imp 710 30378
imp 1550 30379
imp 906 30380
imp 1646 30381
all 30382
= 541 1268
imp 30384 89
all 30385
imp 30386 89
imp 30387 89
imp 789 30388
imp 30389 89
imp 30390 89
imp 1897 30391
imp 30392 89
imp 30393 89
all 30394
imp 30395 89
imp 906 30396
imp 1863 30397
imp 30398 89
imp 1338 30399
imp 30400 89
imp 30401 89
imp 1882 30402
imp 30403 89
imp 29528 30404
imp 710 30405
imp 3965 30406
imp 906 30407
imp 1863 30408
all 30409
all 30410
spec 3300 17 5376
spec 30411 1 30412
spec 30383 5 30413
spec 30364 1 30414
mp 389 30415 5376
imp 378 676
imp 1550 676
all 30418
spec 3305 17 5376
mp 906 30420 19573
spec 30419 5 30421
spec 30417 1 30422
mp 1297 30423 5376
mp 676 30416 30424
mp 1297 30425 5376
spec 107 1 5376
mp 107 30426 30427
+ 290 1
= 30429 3204
imp 30430 89
all 30431
imp 30432 89
= 7 290
imp 30434 89
all 30435
imp 30436 89
= 184 13599
imp 30438 89
all 30439
imp 30440 89
= 13600 5
imp 30442 89
all 30443
imp 30444 89
imp 30445 201
imp 30441 30446
s 55
spec 11753 30448 11754
spec 30447 1761 30449
= 208 30448
= 6 1
imp 30452 201
spec 125 208 5376
spec 30453 30448 30454
= 1 290
= 290 1
= 1 14728
= 14728 1
s 18508
= 20808 208
refl 30460
law 30462
subst 30461 18508 1 20032 30463
addS 1 0
law 30465
subst 30459 30460 208 30464 30466
refl 4175
law 30468
subst 30458 4175 208 30467 30469
= 290 208
refl 30448
law 30472
subst 30471 55 1 25640 30473
subst 30457 208 4175 30470 30474
subst 30457 4175 663 14900 30475
subst 30456 30448 663 30476 30473
subst 30452 4175 663 14900 30470
subst 30452 663 30448 30477 30478
mp 30451 30455 30479
mp 30437 30450 30480
= 4402 3204
imp 30482 89
all 30483
imp 30484 89
= 30429 163
imp 30486 89
all 30487
imp 30488 89
= 13600 161
imp 30490 89
all 30491
imp 30492 89
imp 21010 30445
imp 30493 30494
* 51 127
s 30496
+ 30497 1
= 30498 17
imp 30499 89
all 30500
imp 30501 89
= 30498 5
imp 30503 89
all 30504
imp 30505 89
imp 123 30506
imp 30502 30507
all 30508
spec 140 30448 5376
spec 30509 70 30510
spec 30495 1761 30511
= 13600 2086
imp 30513 89
all 30514
imp 30515 89
imp 123 30516
imp 672 30517
imp 1379 30518
= 13600 2054
imp 30520 89
all 30521
imp 30522 89
imp 123 30523
imp 672 30524
imp 1646 30525
all 30526
spec 13617 17 13618
spec 30527 1 30528
spec 30519 1 30529
mp 389 30530 5376
mp 676 30531 30424
mp 107 30532 30427
mp 30489 30512 30533
spec 28118 1761 28119
spec 21201 1 21202
mp 26636 30535 30536
mp 30485 30534 30537
mp 30433 30481 30538
mp 30338 30428 30539
intro 30540
intro 30541
gen 30542
gen 30543
gen 30544
mp 3333 30334 30545
intro 30546
imp 1494 676
all 30548
imp 3303 30549
all 30550
imp 1467 676
all 30552
ind 3303
imp 3203 256
spec 1469 5 5376
spec 30555 1 30556
mp 1467 30557 5376
subst 258 1 51 30558 15391
spec 107 51 5376
subst 676 51 1 30559 30560
intro 30561
gen 30562
mp 30553 30554 30563
imp 29910 344
all 30565
all 30566
imp 30567 29929
imp 30568 89
imp 30569 89
imp 303 30570
imp 30571 89
imp 30572 89
all 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
= 5 3968
imp 30579 89
imp 3141 30580
imp 30581 89
imp 30582 89
all 30583
imp 30584 89
imp 30578 30585
imp 1178 1354
all 30587
all 30588
imp 30589 1483
imp 30590 89
imp 30591 89
imp 303 30592
imp 30593 89
imp 30594 89
all 30595
imp 30596 89
imp 30597 89
all 30598
imp 30599 89
= 5 19617
imp 30601 89
imp 1676 30602
imp 30603 89
imp 30604 89
all 30605
imp 30606 89
imp 30600 30607
all 30608
spec 1505 17 5376
spec 30609 5 30610
spec 30586 1 30611
mp 1494 30612 5376
mp 1496 5376 5376
intro 30614
intro 30615
mp 1498 5376 30616
intro 30617
dne 30618
subst 274 5 1495 30619 5462
spec 683 1 5376
spec 682 127 30621
imp 3141 676
spec 30623 1 5376
mp 378 5376 5376
intro 30625
intro 30626
mp 1498 5376 30627
intro 30628
dne 30629
mp 378 30624 30630
mp 676 30622 30631
mp 785 30632 5376
subst 676 1495 5 30620 30633
mp 672 5376 30634
intro 30635
gen 30636
mp 1501 30613 30637
intro 30638
dne 30639
intro 30640
gen 30641
intro 30642
gen 30643
mp 30551 30564 30644
intro 30645
gen 30646
mp 3306 30547 30647
intro 30648
imp 5754 251
imp 1646 30650
spec 26382 127 26383
spec 30651 51 30652
mp 1379 30653 5376
mp 1335 30654 5376
mp 26376 26377 30655
intro 30656
dne 30657
intro 30658
mp 1336 5376 30659
= 128 0
imp 30661 89
all 30662
imp 30663 89
spec 19568 0 19569
mp 906 30665 5376
imp 16156 1040
spec 125 17 5376
spec 30667 0 30668
mp 1337 30669 5376
mp 30664 30666 30670
mp 3382 29667 30671
intro 30672
dne 30673
intro 30674
mp 1338 5376 30675
spec 3282 1 5376
mp 710 5376 5376
mp 3248 30678 5376
intro 30679
mp 3251 30307 30680
intro 30681
mp 3254 30677 30682
intro 30683
intro 30684
intro 30685
mp 3286 30676 30686
intro 30687
mp 3289 30660 30688
intro 30689
intro 30690
intro 30691
intro 30692
intro 30693
intro 30694
gen 30695
gen 30696
gen 30697
gen 30698
mp 3301 30649 30699
intro 30700
mp 3262 5376 5376
intro 30702
intro 30703
mp 3264 5376 30704
intro 30705
dne 30706
mp 3259 5376 5376
intro 30708
intro 30709
mp 3261 30707 30710
intro 30711
dne 30712
mp 389 30713 5376
mp 672 30714 5376
intro 30715
intro 30716
intro 30717
gen 30718
gen 30719
gen 30720
mp 3271 30701 30721
intro 30722
imp 1443 651
imp 30724 89
imp 30725 89
imp 303 30726
imp 30727 89
imp 30728 89
all 30729
imp 30730 89
imp 30731 89
all 30732
imp 30733 89
= 7 13598
imp 30735 89
all 30736
imp 30737 89
imp 30738 89
imp 676 30739
imp 30740 89
imp 30741 89
imp 30734 30742
imp 30743 89
spec 3215 51 5376
spec 1249 5 5376
mp 30734 5376 30746
mp 676 5376 5376
= 1 13598
spec 56 5 5376
refl 289
law 30751
subst 30749 289 5 30750 30752
subst 201 5 289 30753 5376
mp 30738 30748 30754
intro 30755
mp 30741 30747 30756
intro 30757
mp 30744 30745 30758
intro 30759
intro 30760
intro 30761
mp 3219 29644 30762
intro 30763
mp 3222 29643 30764
intro 30765
intro 30766
gen 30767
gen 30768
mp 3228 30723 30769
intro 30770
mp 201 5376 21138
intro 30772
dne 30773
intro 30774
gen 30775
gen 30776
mp 3183 30771 30777
intro 30778
imp 2750 89
all 30780
spec 1218 5 5376
imp 3582 89
all 30783
imp 30784 89
imp 2380 1400
imp 30786 3496
imp 30787 89
imp 30788 89
all 30789
spec 1409 1 5376
spec 1408 5 30791
imp 3612 4387
imp 30793 89
imp 30794 89
all 30795
imp 30796 89
imp 30797 89
all 30798
imp 30799 89
spec 30798 1 5376
imp 576 1613
imp 30802 89
imp 30803 89
imp 303 30804
imp 30805 89
imp 30806 89
all 30807
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
imp 30812 30789
imp 30813 89
spec 3580 5 5376
mp 30812 5376 5376
mp 30788 30816 5376
intro 30817
mp 30814 30815 30818
intro 30819
mp 3582 30801 30820
intro 30821
mp 30800 5376 30822
intro 30823
gen 30824
mp 30790 30792 30825
intro 30826
dne 30827
mp 30785 5376 30828
intro 30829
gen 30830
mp 30781 30782 30831
intro 30832
dne 30833
gen 30834
gen 30835
mp 3179 30779 30836
intro 30837
* 2180 17
= 30839 1
* 69 127
* 774 142
= 30842 1
* 3383 127
= 14733 4480
+ 2520 1
= 30846 476
imp 30847 89
all 30848
imp 30849 89
imp 30850 1821
= 1815 2519
imp 30852 89
all 30853
imp 30854 89
= 2791 3080
= 184 13815
imp 30857 89
all 30858
imp 30859 89
imp 30860 498
all 30861
all 30862
* 13768 5
s 30864
= 502 30865
imp 30866 89
all 30867
imp 30868 89
* 1 30865
+ 30870 350
= 17 30871
imp 30872 89
all 30873
imp 30874 89
imp 30875 89
imp 30869 30876
imp 30877 89
imp 30878 89
imp 30863 30879
imp 30880 89
imp 30881 89
imp 303 30882
imp 30883 89
imp 30884 89
all 30885
imp 30886 89
imp 30887 89
all 30888
imp 30889 89
imp 30890 2874
imp 30891 89
imp 30892 89
imp 30856 30893
imp 30894 89
imp 30895 89
all 30896
imp 30897 89
imp 30898 89
all 30899
imp 30900 89
imp 30901 89
all 30902
imp 30903 89
imp 30904 89
all 30905
imp 30906 89
imp 30855 30907
imp 30908 89
imp 30851 30909
imp 30910 89
= 12097 2913
+ 478 532
= 184 30913
imp 30914 89
all 30915
imp 30916 89
imp 30917 498
all 30918
all 30919
* 12894 5
s 30921
= 541 30922
imp 30923 89
all 30924
imp 30925 89
* 1 30922
+ 30927 142
= 17 30928
imp 30929 89
all 30930
imp 30931 89
imp 30932 89
imp 30926 30933
imp 30934 89
imp 30935 89
imp 30920 30936
imp 30937 89
imp 30938 89
imp 303 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
* 70 142
= 30948 5
imp 5244 30949
imp 3052 30950
imp 30947 30951
imp 30912 30952
imp 30911 30953
+ 3089 1
= 30955 304
imp 30956 89
all 30957
imp 30958 89
imp 30959 2404
= 2406 3088
imp 30961 89
all 30962
imp 30963 89
= 6279 30913
= 184 13872
imp 30966 89
all 30967
imp 30968 89
imp 30969 498
all 30970
all 30971
* 13773 5
s 30973
= 502 30974
imp 30975 89
all 30976
imp 30977 89
* 1 30974
+ 30979 350
= 17 30980
imp 30981 89
all 30982
imp 30983 89
imp 30984 89
imp 30978 30985
imp 30986 89
imp 30987 89
imp 30972 30988
imp 30989 89
imp 30990 89
imp 303 30991
imp 30992 89
imp 30993 89
all 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
= 541 2804
imp 31000 89
all 31001
imp 31002 89
+ 2809 142
= 17 31004
imp 31005 89
all 31006
imp 31007 89
imp 31008 89
imp 31003 31009
imp 31010 89
imp 31011 89
imp 2800 31012
imp 31013 89
imp 31014 89
imp 303 31015
imp 31016 89
imp 31017 89
all 31018
imp 31019 89
imp 31020 89
all 31021
imp 31022 89
* 59 503
= 31024 17
imp 31025 89
imp 604 31026
imp 31027 89
imp 31028 89
imp 31023 31029
imp 31030 89
imp 31031 89
imp 30999 31032
imp 31033 89
imp 31034 89
imp 30965 31035
imp 31036 89
imp 31037 89
all 31038
imp 31039 89
imp 31040 89
all 31041
imp 31042 89
imp 31043 89
all 31044
imp 31045 89
imp 31046 89
all 31047
imp 31048 89
imp 30964 31049
imp 31050 89
imp 30960 31051
imp 31052 89
= 12064 2519
= 184 2935
imp 31055 89
all 31056
imp 31057 89
imp 31058 498
all 31059
all 31060
s 3080
* 31062 5
s 31063
= 502 31064
imp 31065 89
all 31066
imp 31067 89
* 1 31064
+ 31069 350
= 17 31070
imp 31071 89
all 31072
imp 31073 89
imp 31074 89
imp 31068 31075
imp 31076 89
imp 31077 89
imp 31061 31078
imp 31079 89
imp 31080 89
imp 303 31081
imp 31082 89
imp 31083 89
all 31084
imp 31085 89
imp 31086 89
all 31087
imp 31088 89
* 59 350
= 31090 17
imp 5127 31091
imp 28847 31092
imp 31089 31093
imp 31054 31094
imp 31053 31095
all 31096
+ 12894 1
= 31098 324
imp 31099 89
all 31100
imp 31101 89
imp 31102 4486
= 4762 2511
imp 31104 89
all 31105
imp 31106 89
+ 478 127
= 31108 2935
+ 5794 6374
= 184 31110
imp 31111 89
all 31112
imp 31113 89
imp 31114 498
all 31115
all 31116
* 13816 5
s 31118
= 502 31119
imp 31120 89
all 31121
imp 31122 89
* 1 31119
+ 31124 350
= 17 31125
imp 31126 89
all 31127
imp 31128 89
imp 31129 89
imp 31123 31130
imp 31131 89
imp 31132 89
imp 31117 31133
imp 31134 89
imp 31135 89
imp 303 31136
imp 31137 89
imp 31138 89
all 31139
imp 31140 89
imp 31141 89
all 31142
imp 31143 89
= 541 6384
imp 31145 89
all 31146
imp 31147 89
+ 6389 142
= 17 31149
imp 31150 89
all 31151
imp 31152 89
imp 31153 89
imp 31148 31154
imp 31155 89
imp 31156 89
imp 8153 31157
imp 31158 89
imp 31159 89
imp 303 31160
imp 31161 89
imp 31162 89
all 31163
imp 31164 89
imp 31165 89
all 31166
imp 31167 89
* 59 532
= 31169 17
imp 31170 89
imp 604 31171
imp 31172 89
imp 31173 89
imp 31168 31174
imp 31175 89
imp 31176 89
imp 31144 31177
imp 31178 89
imp 31179 89
imp 31109 31180
imp 31181 89
imp 31182 89
all 31183
imp 31184 89
imp 31185 89
all 31186
imp 31187 89
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
all 31192
imp 31193 89
imp 31107 31194
imp 31195 89
imp 31103 31196
imp 31197 89
= 12074 3088
= 184 13767
imp 31200 89
all 31201
imp 31202 89
imp 31203 498
all 31204
all 31205
s 30913
* 31207 5
s 31208
= 502 31209
imp 31210 89
all 31211
imp 31212 89
* 1 31209
+ 31214 350
= 17 31215
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
imp 31213 31220
imp 31221 89
imp 31222 89
imp 31206 31223
imp 31224 89
imp 31225 89
imp 303 31226
imp 31227 89
imp 31228 89
all 31229
imp 31230 89
imp 31231 89
all 31232
imp 31233 89
imp 7701 5616
imp 5614 31235
imp 31234 31236
imp 31199 31237
imp 31198 31238
all 31239
all 31240
+ 31062 1
= 31242 503
imp 31243 89
all 31244
imp 31245 89
imp 31246 6767
= 6047 3080
imp 31248 89
all 31249
imp 31250 89
+ 2413 127
= 31252 13767
+ 5888 5794
= 184 31254
imp 31255 89
all 31256
imp 31257 89
imp 31258 498
all 31259
all 31260
* 13873 5
s 31262
= 502 31263
imp 31264 89
all 31265
imp 31266 89
* 1 31263
+ 31268 350
= 17 31269
imp 31270 89
all 31271
imp 31272 89
imp 31273 89
imp 31267 31274
imp 31275 89
imp 31276 89
imp 31261 31277
imp 31278 89
imp 31279 89
imp 303 31280
imp 31281 89
imp 31282 89
all 31283
imp 31284 89
imp 31285 89
all 31286
imp 31287 89
= 541 6534
imp 31289 89
all 31290
imp 31291 89
+ 6539 142
= 17 31293
imp 31294 89
all 31295
imp 31296 89
imp 31297 89
imp 31292 31298
imp 31299 89
imp 31300 89
imp 8180 31301
imp 31302 89
imp 31303 89
imp 303 31304
imp 31305 89
imp 31306 89
all 31307
imp 31308 89
imp 31309 89
all 31310
imp 31311 89
* 59 478
= 31313 17
imp 31314 89
imp 604 31315
imp 31316 89
imp 31317 89
imp 31312 31318
imp 31319 89
imp 31320 89
imp 31288 31321
imp 31322 89
imp 31323 89
imp 31253 31324
imp 31325 89
imp 31326 89
all 31327
imp 31328 89
imp 31329 89
all 31330
imp 31331 89
imp 31332 89
all 31333
imp 31334 89
imp 31335 89
all 31336
imp 31337 89
imp 31251 31338
imp 31339 89
imp 31247 31340
imp 31341 89
imp 604 3000
imp 2998 31343
imp 2963 31344
imp 2926 31345
imp 31342 31346
all 31347
all 31348
all 31349
+ 31207 1
= 31351 532
imp 31352 89
all 31353
imp 31354 89
imp 31355 1821
= 5143 30913
imp 31357 89
all 31358
imp 31359 89
+ 2801 127
= 31361 2927
+ 5978 5888
= 184 31363
imp 31364 89
all 31365
imp 31366 89
imp 31367 498
all 31368
all 31369
s 31110
* 31371 5
s 31372
= 502 31373
imp 31374 89
all 31375
imp 31376 89
* 1 31373
+ 31378 350
= 17 31379
imp 31380 89
all 31381
imp 31382 89
imp 31383 89
imp 31377 31384
imp 31385 89
imp 31386 89
imp 31370 31387
imp 31388 89
imp 31389 89
imp 303 31390
imp 31391 89
imp 31392 89
all 31393
imp 31394 89
imp 31395 89
all 31396
imp 31397 89
imp 8669 2871
imp 31399 89
imp 31400 89
imp 31398 31401
imp 31402 89
imp 31403 89
imp 31362 31404
imp 31405 89
imp 31406 89
all 31407
imp 31408 89
imp 31409 89
all 31410
imp 31411 89
imp 31412 89
all 31413
imp 31414 89
imp 31415 89
all 31416
imp 31417 89
imp 31360 31418
imp 31419 89
imp 31356 31420
imp 31421 89
imp 2865 2896
imp 30890 31423
imp 30856 31424
imp 31422 31425
all 31426
all 31427
all 31428
all 31429
+ 2936 1
= 31431 476
imp 31432 89
all 31433
imp 31434 89
imp 31435 1821
= 1815 2935
imp 31437 89
all 31438
imp 31439 89
= 2791 13815
+ 6072 5978
= 184 31442
imp 31443 89
all 31444
imp 31445 89
imp 31446 498
all 31447
all 31448
s 31254
* 31450 5
s 31451
= 502 31452
imp 31453 89
all 31454
imp 31455 89
* 1 31452
+ 31457 350
= 17 31458
imp 31459 89
all 31460
imp 31461 89
imp 31462 89
imp 31456 31463
imp 31464 89
imp 31465 89
imp 31449 31466
imp 31467 89
imp 31468 89
imp 303 31469
imp 31470 89
imp 31471 89
all 31472
imp 31473 89
imp 31474 89
all 31475
imp 31476 89
imp 31477 2874
imp 31478 89
imp 31479 89
imp 31441 31480
imp 31481 89
imp 31482 89
all 31483
imp 31484 89
imp 31485 89
all 31486
imp 31487 89
imp 31488 89
all 31489
imp 31490 89
imp 31491 89
all 31492
imp 31493 89
imp 31440 31494
imp 31495 89
imp 31436 31496
imp 31497 89
= 475 30913
imp 30999 2897
imp 31499 31500
imp 31498 31501
all 31502
all 31503
all 31504
all 31505
all 31506
spec 2906 4480 5376
spec 31507 142 31508
spec 31430 127 31509
spec 31350 350 31510
spec 31241 1 31511
spec 31097 5 31512
spec 30954 17 31513
mp 3028 31514 5376
= 1 2913
spec 23424 142 23425
refl 4480
law 31518
subst 31516 4480 14733 31517 31519
mp 30845 31515 31520
mp 3116 31521 5376
mp 3079 31522 5376
mp 3052 31523 5376
* 5 2308
* 2308 142
= 1 31526
* 2308 1
* 17 391
= 31528 31529
spec 26646 17 26647
spec 31530 127 31531
refl 30844
law 31533
subst 31527 30844 31525 31532 31534
= 30842 3968
refl 30841
law 31537
subst 31536 69 3383 21203 31538
subst 30843 30844 31525 31532 31539
subst 30843 31525 30844 31535 31540
subst 30843 30844 1 31524 31541
= 1 30842
subst 31543 30841 31525 31540 31538
* 2308 5
* 25641 17
= 31546 1
* 17 3204
* 127 2303
= 31549 1
* 127 70
= 1633 31551
* 2086 1
* 142 59
= 31553 31554
all 31555
spec 86 17 5376
spec 31556 5 31557
spec 31552 127 31558
subst 31543 30841 31548 31559 31538
subst 31550 30841 30844 31539 31560
subst 31550 30844 31525 31532 31561
* 17 163
* 127 161
= 31564 391
spec 26966 5 26967
refl 31563
law 31567
subst 31565 163 3204 31566 31568
* 25641 1
* 127 1381
= 31570 31571
spec 31556 127 31557
spec 31572 5 31573
subst 31547 31563 31548 31569 31574
subst 31547 31548 31525 31562 31575
= 30839 1761
refl 3117
law 31578
subst 31577 774 2308 26968 31579
subst 30840 31545 31525 31576 31580
subst 30840 31525 30841 31544 31581
subst 30840 30841 1 31542 31582
intro 31583
intro 31584
intro 31585
intro 31586
gen 31587
gen 31588
gen 31589
gen 31590
gen 31591
gen 31592
mp 3128 30838 31593
intro 31594
imp 3515 89
all 31596
spec 1218 127 5376
spec 7358 17 7359
spec 28848 17 28849
mp 531 31600 5376
mp 906 31599 31601
mp 18535 31602 17956
intro 31603
= 82 0
* 69 0
= 31606 1
* 64 0
mul0 64
law 31609
* 1 0
= 31606 31611
* 59 0
refl 31613
law 31614
subst 31612 59 64 26638 31615
subst 31607 31608 0 31610 31616
subst 31605 0 142 7709 31617
* 69 350
= 1 31619
= 4842 304
imp 31621 89
all 31622
imp 31623 89
imp 31624 2404
= 2406 324
imp 31626 89
all 31627
imp 31628 89
= 6279 478
imp 9023 31032
imp 31631 89
imp 31632 89
imp 31630 31633
imp 31634 89
imp 31635 89
all 31636
imp 31637 89
imp 31638 89
all 31639
imp 31640 89
imp 31641 89
all 31642
imp 31643 89
imp 31644 89
all 31645
imp 31646 89
imp 31629 31647
imp 31648 89
imp 31625 31649
imp 31650 89
= 1562 304
= 4937 5102
imp 31653 89
all 31654
imp 31655 89
+ 5107 476
= 17 31657
imp 31658 89
all 31659
imp 31660 89
imp 31661 89
imp 31656 31662
imp 31663 89
imp 31664 89
imp 5100 31665
imp 31666 89
imp 31667 89
imp 303 31668
imp 31669 89
imp 31670 89
all 31671
imp 31672 89
imp 31673 89
all 31674
imp 31675 89
* 70 350
= 31677 127
imp 3515 31678
imp 531 31679
imp 31676 31680
imp 31652 31681
imp 31651 31682
= 8238 324
imp 31684 89
all 31685
imp 31686 89
imp 31687 4486
= 4762 503
imp 31689 89
all 31690
imp 31691 89
= 31108 2413
imp 9150 31177
imp 31694 89
imp 31695 89
imp 31693 31696
imp 31697 89
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
all 31702
imp 31703 89
imp 31704 89
all 31705
imp 31706 89
imp 31707 89
all 31708
imp 31709 89
imp 31692 31710
imp 31711 89
imp 31688 31712
imp 31713 89
= 3979 324
= 2781 2973
imp 31716 89
all 31717
imp 31718 89
+ 2978 304
= 17 31720
imp 31721 89
all 31722
imp 31723 89
imp 31724 89
imp 31719 31725
imp 31726 89
imp 31727 89
imp 2970 31728
imp 31729 89
imp 31730 89
imp 303 31731
imp 31732 89
imp 31733 89
all 31734
imp 31735 89
imp 31736 89
all 31737
imp 31738 89
= 5615 142
imp 3612 31740
imp 5614 31741
imp 31739 31742
imp 31715 31743
imp 31714 31744
all 31745
= 9277 503
imp 31747 89
all 31748
imp 31749 89
imp 31750 6767
= 6047 532
imp 31752 89
all 31753
imp 31754 89
= 31252 2801
= 502 8644
imp 31757 89
all 31758
imp 31759 89
+ 8649 350
= 17 31761
imp 31762 89
all 31763
imp 31764 89
imp 31765 89
imp 31760 31766
imp 31767 89
imp 31768 89
imp 8641 31769
imp 31770 89
imp 31771 89
imp 303 31772
imp 31773 89
imp 31774 89
all 31775
imp 31776 89
imp 31777 89
all 31778
imp 31779 89
imp 31780 31321
imp 31781 89
imp 31782 89
imp 31756 31783
imp 31784 89
imp 31785 89
all 31786
imp 31787 89
imp 31788 89
all 31789
imp 31790 89
imp 31791 89
all 31792
imp 31793 89
imp 31794 89
all 31795
imp 31796 89
imp 31755 31797
imp 31798 89
imp 31751 31799
imp 31800 89
= 1551 503
imp 5244 3000
imp 2998 31803
imp 5678 31804
imp 31802 31805
imp 31801 31806
all 31807
all 31808
= 12861 532
imp 31810 89
all 31811
imp 31812 89
imp 31813 6948
= 5143 478
imp 31815 89
all 31816
imp 31817 89
= 31361 2830
= 502 8823
imp 31820 89
all 31821
imp 31822 89
+ 8828 350
= 17 31824
imp 31825 89
all 31826
imp 31827 89
imp 31828 89
imp 31823 31829
imp 31830 89
imp 31831 89
imp 8820 31832
imp 31833 89
imp 31834 89
imp 303 31835
imp 31836 89
imp 31837 89
all 31838
imp 31839 89
imp 31840 89
all 31841
imp 31842 89
* 59 2413
= 31844 17
imp 31845 89
imp 604 31846
imp 31847 89
imp 31848 89
imp 8669 31849
imp 31850 89
imp 31851 89
imp 31843 31852
imp 31853 89
imp 31854 89
imp 31819 31855
imp 31856 89
imp 31857 89
all 31858
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
imp 31863 89
all 31864
imp 31865 89
imp 31866 89
all 31867
imp 31868 89
imp 31818 31869
imp 31870 89
imp 31814 31871
imp 31872 89
imp 604 2867
imp 2865 31874
imp 2829 31875
imp 2792 31876
imp 31873 31877
all 31878
all 31879
all 31880
= 12919 478
imp 31882 89
all 31883
imp 31884 89
imp 31885 1821
= 6196 2413
imp 31887 89
all 31888
imp 31889 89
+ 2830 127
= 31891 2793
= 502 7417
imp 31893 89
all 31894
imp 31895 89
+ 7422 350
= 17 31897
imp 31898 89
all 31899
imp 31900 89
imp 31901 89
imp 31896 31902
imp 31903 89
imp 31904 89
imp 7414 31905
imp 31906 89
imp 31907 89
imp 303 31908
imp 31909 89
imp 31910 89
all 31911
imp 31912 89
imp 31913 89
all 31914
imp 31915 89
imp 8848 2871
imp 31917 89
imp 31918 89
imp 31916 31919
imp 31920 89
imp 31921 89
imp 31892 31922
imp 31923 89
imp 31924 89
all 31925
imp 31926 89
imp 31927 89
all 31928
imp 31929 89
imp 31930 89
all 31931
imp 31932 89
imp 31933 89
all 31934
imp 31935 89
imp 31890 31936
imp 31937 89
imp 31886 31938
imp 31939 89
imp 31023 2896
imp 9023 31941
imp 31630 31942
imp 31940 31943
all 31944
all 31945
all 31946
all 31947
= 7361 476
imp 31949 89
all 31950
imp 31951 89
imp 31952 1821
= 1815 2801
imp 31954 89
all 31955
imp 31956 89
= 2791 6374
imp 7407 2874
imp 31959 89
imp 31960 89
imp 31958 31961
imp 31962 89
imp 31963 89
all 31964
imp 31965 89
imp 31966 89
all 31967
imp 31968 89
imp 31969 89
all 31970
imp 31971 89
imp 31972 89
all 31973
imp 31974 89
imp 31957 31975
imp 31976 89
imp 31953 31977
imp 31978 89
= 475 2413
imp 9150 2897
imp 31980 31981
imp 31979 31982
all 31983
all 31984
all 31985
all 31986
all 31987
spec 2906 476 5376
spec 31988 350 31989
spec 31948 142 31990
spec 31881 127 31991
spec 31809 17 31992
spec 31746 5 31993
spec 31683 1 31994
mp 2895 31995 5376
mp 477 31996 5376
mp 531 31997 5376
mp 569 31998 5376
mp 604 31999 5376
refl 605
law 32001
subst 31620 605 17 32000 32002
subst 16156 605 0 31618 32003
mp 1337 31604 32004
intro 32005
mp 1821 32006 17934
intro 32007
mp 17854 17861 32008
mp 4563 5376 32009
intro 32010
gen 32011
mp 5767 5768 32012
intro 32013
dne 32014
mp 785 5376 32015
intro 32016
gen 32017
mp 31597 31598 32018
intro 32019
dne 32020
mp 906 5376 32021
intro 32022
gen 32023
mp 31597 31598 32024
intro 32025
dne 32026
mp 672 5376 32027
intro 32028
gen 32029
mp 473 5376 32030
intro 32031
dne 32032
intro 32033
intro 32034
gen 32035
gen 32036
gen 32037
mp 2912 31595 32038
intro 32039
mp 2892 5376 5376
intro 32041
intro 32042
mp 2894 5376 32043
intro 32044
dne 32045
spec 2788 127 5376
mp 477 32047 5376
intro 32048
mp 2790 32046 32049
= 31619 127
* 774 476
= 32052 142
* 2180 304
= 32054 350
* 2508 324
= 32056 476
* 2549 503
= 32058 1
= 8238 2804
imp 32060 89
all 32061
imp 32062 89
+ 2809 503
= 17 32064
imp 32065 89
all 32066
imp 32067 89
imp 32068 89
imp 32063 32069
imp 32070 89
imp 32071 89
imp 2800 32072
imp 32073 89
imp 32074 89
imp 303 32075
imp 32076 89
imp 32077 89
all 32078
imp 32079 89
imp 32080 89
all 32081
imp 32082 89
= 9277 6384
imp 32084 89
all 32085
imp 32086 89
+ 6389 532
= 17 32088
imp 32089 89
all 32090
imp 32091 89
imp 32092 89
imp 32087 32093
imp 32094 89
imp 32095 89
imp 8153 32096
imp 32097 89
imp 32098 89
imp 303 32099
imp 32100 89
imp 32101 89
all 32102
imp 32103 89
imp 32104 89
all 32105
imp 32106 89
= 304 1
imp 10093 32108
imp 32107 32109
imp 8191 119
imp 31312 32111
all 32112
spec 2779 532 5376
spec 32113 476 32114
spec 32110 17 32115
mp 32083 32116 5376
mp 2829 32117 5376
subst 2397 476 17 32118 13688
* 19617 503
= 32120 127
= 4842 2840
imp 32122 89
all 32123
imp 32124 89
+ 2845 324
= 17 32126
imp 32127 89
all 32128
imp 32129 89
imp 32130 89
imp 32125 32131
imp 32132 89
imp 32133 89
imp 2837 32134
imp 32135 89
imp 32136 89
imp 303 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
imp 32142 89
all 32143
imp 32144 89
imp 9881 15124
imp 32083 32146
imp 10093 119
imp 31168 32148
all 32149
spec 2779 503 5376
spec 32150 350 32151
spec 32147 5 32152
mp 32145 32153 5376
mp 2865 32154 5376
subst 2679 350 5 32155 8198
* 70 503
= 32157 127
imp 7701 22862
imp 8443 32159
imp 9641 119
imp 2865 32161
all 32162
spec 2779 304 5376
spec 32163 142 32164
spec 32160 1 32165
mp 7677 32166 5376
imp 9276 18950
imp 32168 89
imp 32169 89
imp 303 32170
imp 32171 89
imp 32172 89
all 32173
imp 32174 89
imp 32175 89
all 32176
imp 32177 89
= 2791 3971
= 14382 12256
= 142 324
imp 32180 32181
= 14238 13
imp 32183 18616
all 32184
spec 46 127 5376
spec 32185 304 32186
spec 32182 503 32187
= 26556 1
= 1 26313
refl 3971
law 32191
subst 32190 3971 532 5376 32192
subst 32189 532 3971 32193 5376
mp 32179 32188 32194
subst 32178 127 304 32195 5376
mp 5127 32167 32196
subst 3613 142 1 32197 7708
subst 32158 1 142 32198 5376
subst 32121 5 350 32156 32199
subst 32059 17 476 32119 32200
intro 32201
mp 2867 5376 5376
intro 32203
intro 32204
mp 2869 5376 32205
intro 32206
dne 32207
mp 2867 32202 32208
intro 32209
mp 604 5376 5376
intro 32211
intro 32212
mp 2869 5376 32213
intro 32214
dne 32215
mp 604 32210 32216
intro 32217
mp 2870 5376 5376
intro 32219
intro 32220
mp 2872 5376 32221
intro 32222
dne 32223
mp 2870 32218 32224
intro 32225
mp 2865 5376 5376
intro 32227
intro 32228
mp 2872 5376 32229
intro 32230
dne 32231
mp 2865 32226 32232
intro 32233
mp 2873 5376 5376
intro 32235
intro 32236
mp 2875 5376 32237
intro 32238
dne 32239
mp 2873 32234 32240
intro 32241
mp 2829 5376 5376
intro 32243
intro 32244
mp 2875 5376 32245
intro 32246
dne 32247
mp 2829 32242 32248
intro 32249
mp 2876 5376 5376
intro 32251
intro 32252
mp 2878 5376 32253
intro 32254
dne 32255
mp 2876 32250 32256
intro 32257
mp 2792 5376 5376
intro 32259
intro 32260
mp 2878 5376 32261
intro 32262
dne 32263
mp 2792 32258 32264
intro 32265
mp 2879 32266 5376
mp 32057 5376 32267
intro 32268
gen 32269
mp 2881 5376 32270
intro 32271
dne 32272
mp 32055 5376 32273
intro 32274
gen 32275
mp 2884 5376 32276
intro 32277
dne 32278
mp 32053 5376 32279
intro 32280
gen 32281
mp 2887 5376 32282
intro 32283
dne 32284
mp 32051 5376 32285
intro 32286
gen 32287
mp 2890 32050 32288
intro 32289
dne 32290
intro 32291
intro 32292
intro 32293
intro 32294
intro 32295
gen 32296
gen 32297
gen 32298
gen 32299
gen 32300
gen 32301
gen 32302
mp 2907 32040 32303
intro 32304
imp 29910 498
all 32306
all 32307
= 541 29915
imp 32309 89
all 32310
imp 32311 89
+ 29920 142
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
imp 32308 29929
imp 32333 89
imp 32334 89
imp 303 32335
imp 32336 89
imp 32337 89
all 32338
imp 32339 89
imp 32340 89
all 32341
imp 32342 89
imp 32343 119
imp 32332 32344
all 32345
all 32346
imp 2779 32347
all 32348
all 15905
ind 2779
spec 2724 1 5376
mp 2723 32352 5376
subst 258 1 51 32353 15391
spec 2724 5 5376
mp 15902 32355 5376
subst 2195 51 1 32354 32356
intro 32357
intro 32358
gen 32359
gen 32360
mp 32350 32351 32361
= 17 729
imp 32363 89
imp 604 32364
imp 32365 89
imp 32366 89
all 32367
= 5 976
imp 32369 89
imp 3515 32370
imp 32371 89
imp 32372 89
all 32373
imp 32374 89
imp 22583 32375
spec 2760 17 5376
spec 32376 5 32377
mp 32332 32378 5376
= 17 976
imp 32380 89
imp 3515 32381
imp 32382 89
imp 32383 89
all 32384
= 541 19634
imp 32386 89
all 32387
imp 32388 89
+ 19639 142
= 17 32390
imp 32391 89
all 32392
imp 32393 89
imp 32394 89
imp 32389 32395
imp 32396 89
imp 32397 89
imp 22559 32398
imp 32399 89
imp 32400 89
imp 303 32401
imp 32402 89
imp 32403 89
all 32404
imp 32405 89
imp 32406 89
all 32407
imp 32408 89
imp 19663 498
all 32410
all 32411
= 349 19672
imp 32413 89
all 32414
imp 32415 89
+ 19677 127
= 17 32417
imp 32418 89
all 32419
imp 32420 89
imp 32421 89
imp 32416 32422
imp 32423 89
imp 32424 89
imp 32412 32425
imp 32426 89
imp 32427 89
imp 303 32428
imp 32429 89
imp 32430 89
all 32431
imp 32432 89
imp 32433 89
all 32434
imp 32435 89
* 351 1
= 5 32437
imp 32438 89
imp 3612 32439
imp 32440 89
imp 32441 89
all 32442
imp 32443 89
imp 32436 32444
spec 2760 127 5376
spec 32445 5 32446
mp 32409 32447 5376
* 351 17
= 32449 1
mp 32380 5376 5376
intro 32451
intro 32452
mp 32382 5376 32453
intro 32454
dne 32455
subst 1969 17 976 32456 17955
= 32449 32437
imp 3612 2195
imp 3052 32459
imp 5244 119
imp 28847 32461
all 32462
spec 32463 5 5376
spec 32460 1 32464
= 127 973
imp 32466 89
imp 3079 32467
mp 3079 5376 5376
intro 32469
intro 32470
mp 32468 5376 32471
intro 32472
dne 32473
mp 3079 32465 32474
mp 32382 5376 29158
intro 32476
dne 32477
mp 3515 32475 32478
refl 973
law 32480
subst 32458 5 1 32479 32481
subst 32450 976 17 32457 32482
mp 32466 5376 5376
intro 32484
intro 32485
mp 32468 5376 32486
intro 32487
dne 32488
subst 6261 973 17 32483 32489
mp 18578 5376 32490
intro 32491
gen 32492
mp 32385 32448 32493
intro 32494
dne 32495
mp 37 5376 32496
intro 32497
gen 32498
mp 32368 32379 32499
intro 32500
dne 32501
intro 32502
intro 32503
gen 32504
gen 32505
intro 32506
gen 32507
mp 32349 32362 32508
mp 2780 32305 32509
intro 32510
imp 2736 676
all 32512
imp 2763 32513
all 32514
imp 2723 676
all 32516
ind 2763
spec 667 0 5376
subst 676 51 1 32354 32519
intro 32520
gen 32521
mp 32517 32518 32522
= 5 729
imp 32524 89
imp 604 32525
imp 32526 89
imp 32527 89
all 32528
imp 32529 89
imp 32343 32530
spec 2760 5 5376
spec 32531 1 32532
mp 2736 32533 5376
subst 274 5 2751 5376 5462
= 663 540
imp 32536 89
all 32537
imp 32538 89
= 663 973
imp 32540 89
all 32541
imp 32542 89
imp 676 32543
imp 32539 32544
spec 683 183 5376
spec 32545 1 32546
spec 667 17 5376
mp 29826 32547 32548
imp 604 676
spec 32550 1 5376
mp 2750 32551 5376
mp 676 32549 32552
subst 676 2751 5 32535 32553
intro 32554
mp 2752 5376 5376
intro 32556
intro 32557
mp 2754 5376 32558
intro 32559
dne 32560
mp 2752 32555 32561
intro 32562
mp 2750 5376 5376
intro 32564
intro 32565
mp 2754 5376 32566
intro 32567
dne 32568
mp 2750 32563 32569
intro 32570
mp 2755 32571 5376
mp 672 5376 32572
intro 32573
gen 32574
mp 2757 32534 32575
intro 32576
dne 32577
intro 32578
gen 32579
intro 32580
gen 32581
mp 32515 32523 32582
mp 2764 32511 32583
intro 32584
imp 32368 89
= 127 976
imp 32587 89
imp 3515 32588
imp 32589 89
imp 32590 89
all 32591
imp 32592 89
s 32449
= 7 32594
imp 32595 89
all 32596
imp 32597 89
* 1 32594
+ 32599 5
= 127 32600
imp 32601 89
all 32602
imp 32603 89
imp 32604 89
imp 32598 32605
imp 32606 89
imp 32607 89
all 32608
= 350 316
imp 32610 89
all 32611
imp 32612 89
imp 32613 89
imp 314 32614
imp 32615 89
imp 32616 89
all 32617
imp 32618 89
all 32619
spec 761 5 5376
spec 32620 1 32621
spec 759 127 32622
= 142 32437
imp 32624 89
imp 3612 32625
imp 32626 89
imp 32627 89
all 32628
imp 32629 89
spec 32628 1 5376
= 142 296
imp 32632 89
all 32633
imp 32634 89
imp 32635 89
imp 294 32636
imp 32637 89
= 476 316
imp 32639 89
all 32640
imp 32641 89
imp 32642 89
imp 314 32643
imp 32644 89
= 476 490
imp 32646 89
all 32647
imp 32648 89
imp 32649 89
imp 489 32650
imp 32651 89
imp 32645 32652
imp 573 32653
all 32654
all 32655
= 184 579
imp 32657 89
all 32658
imp 32659 89
+ 584 17
= 142 32661
imp 32662 89
all 32663
imp 32664 89
imp 32665 89
imp 32660 32666
imp 32667 89
imp 32668 89
imp 32656 32669
imp 32670 89
imp 32671 89
imp 32638 32672
imp 32673 89
imp 32674 89
all 32675
imp 32676 89
spec 3513 17 5376
= 247 13599
imp 32679 89
all 32680
imp 32681 89
* 1 13599
+ 32683 51
= 127 32684
imp 32685 89
all 32686
imp 32687 89
imp 32688 89
imp 32682 32689
imp 32690 89
* 328 142
s 32692
= 485 32693
imp 32694 89
all 32695
imp 32696 89
* 1 32693
+ 32698 483
= 350 32699
imp 32700 89
all 32701
imp 32702 89
imp 32703 89
imp 32697 32704
imp 32705 89
imp 1149 32706
imp 308 32707
all 32708
all 32709
imp 32710 32608
imp 32711 89
imp 32712 89
imp 32691 32713
imp 32714 89
spec 32675 5 5376
mp 32691 5376 5376
= 349 542
imp 32718 89
all 32719
imp 32720 89
= 7 801
imp 32722 89
all 32723
imp 32724 89
* 1 801
+ 32726 5
= 476 32727
imp 32728 89
all 32729
imp 32730 89
imp 32731 89
imp 32725 32732
imp 32733 89
+ 9279 1
* 3344 350
s 32736
= 32735 32737
imp 32738 89
all 32739
imp 32740 89
* 1 32737
+ 32742 9278
= 476 32743
imp 32744 89
all 32745
imp 32746 89
imp 32747 89
imp 32741 32748
imp 32749 89
imp 32734 32750
imp 32721 32751
* 328 476
s 32753
= 485 32754
imp 32755 89
all 32756
imp 32757 89
* 1 32754
+ 32759 483
= 304 32760
imp 32761 89
all 32762
imp 32763 89
imp 32764 89
imp 32758 32765
imp 32766 89
imp 939 32767
imp 19663 32768
all 32769
spec 32770 5 5376
spec 32752 1 32771
= 2406 1692
imp 32773 89
all 32774
imp 32775 89
imp 12486 11750
imp 18626 32777
spec 19471 476 19472
spec 32778 577 32779
mp 308 32780 5376
spec 117 476 5376
mp 32776 32781 32782
mp 29910 32772 32783
mp 1149 32784 5376
intro 32785
intro 32786
gen 32787
gen 32788
mp 32710 5376 32789
mp 32607 32790 5376
intro 32791
mp 32712 32717 32792
intro 32793
mp 32715 32716 32794
intro 32795
mp 32677 32678 32796
intro 32797
mp 3515 5376 32798
+ 353 1
* 27260 17
s 32801
= 32800 32802
imp 32803 89
all 32804
imp 32805 89
* 1 32802
+ 32807 352
= 127 32808
imp 32809 89
all 32810
imp 32811 89
imp 32812 89
imp 32806 32813
imp 32814 89
= 541 32802
imp 32816 89
all 32817
imp 32818 89
+ 32807 142
= 127 32820
imp 32821 89
all 32822
imp 32823 89
imp 32824 89
imp 32819 32825
imp 32826 89
* 19632 127
s 32828
= 502 32829
imp 32830 89
all 32831
imp 32832 89
* 1 32829
+ 32834 350
= 142 32835
imp 32836 89
all 32837
imp 32838 89
imp 32839 89
imp 32833 32840
imp 32841 89
= 7 32829
imp 32843 89
all 32844
imp 32845 89
+ 32834 5
= 142 32847
imp 32848 89
all 32849
imp 32850 89
imp 32851 89
imp 32846 32852
imp 32853 89
imp 32854 6261
imp 32842 32855
* 19670 142
s 32857
= 184 32858
imp 32859 89
all 32860
imp 32861 89
* 1 32858
+ 32863 17
= 350 32864
imp 32865 89
all 32866
imp 32867 89
imp 32868 89
imp 32862 32869
imp 32870 89
= 7 32858
imp 32872 89
all 32873
imp 32874 89
+ 32863 5
= 350 32876
imp 32877 89
all 32878
imp 32879 89
imp 32880 89
imp 32875 32881
imp 32882 89
imp 32883 119
imp 32871 32884
all 32885
= 184 801
imp 32887 89
all 32888
imp 32889 89
+ 32726 17
= 476 32891
imp 32892 89
all 32893
imp 32894 89
imp 32895 89
imp 32890 32896
imp 32897 89
imp 32734 119
imp 32898 32899
all 32900
all 32901
= 304 875
imp 32903 89
all 32904
imp 32905 89
imp 32906 89
imp 873 32907
imp 32908 89
= 304 1022
imp 32910 89
all 32911
imp 32912 89
imp 32913 89
imp 1021 32914
imp 32915 89
imp 32916 119
imp 32909 32917
all 32918
all 32919
all 32920
spec 1035 17 5376
spec 32921 5 32922
spec 32902 540 32923
spec 32886 127 32924
spec 32856 976 32925
mp 32827 32926 5376
* 577 127
s 32928
= 7 32929
imp 32930 89
all 32931
imp 32932 89
* 1 32929
+ 32934 5
= 142 32935
imp 32936 89
all 32937
imp 32938 89
imp 32939 89
imp 32933 32940
imp 32941 89
+ 579 1
= 32943 32829
imp 32944 89
all 32945
imp 32946 89
+ 32834 578
= 142 32948
imp 32949 89
all 32950
imp 32951 89
imp 32952 89
imp 32947 32953
imp 32954 89
imp 32942 32955
imp 27253 32956
imp 29910 32707
all 32958
spec 32959 142 5376
spec 32957 1 32960
mp 27249 32961 27258
mp 32607 32962 5376
mp 32815 32927 32963
mp 32587 32799 32964
intro 32965
mp 32590 32631 32966
intro 32967
mp 32630 5376 32968
intro 32969
gen 32970
mp 32609 32623 32971
intro 32972
dne 32973
intro 32974
mp 1482 5376 5376
intro 32976
intro 32977
mp 2726 5376 32978
intro 32979
dne 32980
mp 1482 32975 32981
intro 32982
mp 1181 5376 5376
intro 32984
intro 32985
mp 2726 5376 32986
intro 32987
dne 32988
mp 1181 32983 32989
intro 32990
mp 2727 5376 5376
intro 32992
intro 32993
mp 2729 5376 32994
intro 32995
dne 32996
mp 2727 32991 32997
intro 32998
mp 303 5376 5376
intro 33000
intro 33001
mp 2729 5376 33002
intro 33003
dne 33004
mp 303 32999 33005
intro 33006
mp 2730 33007 5376
mp 32593 5376 33008
intro 33009
gen 33010
mp 2732 5376 33011
intro 33012
dne 33013
mp 32586 5376 33014
intro 33015
gen 33016
mp 2735 5376 33017
intro 33018
dne 33019
intro 33020
gen 33021
gen 33022
mp 2761 32585 33023
intro 33024
= 5 51
= 17 51
= 541 13599
imp 33028 89
all 33029
imp 33030 89
+ 32683 142
= 127 33032
imp 33033 89
all 33034
imp 33035 89
imp 33036 89
imp 33031 33037
imp 33038 89
= 7 13599
imp 33040 89
all 33041
imp 33042 89
+ 32683 5
= 127 33044
imp 33045 89
all 33046
imp 33047 89
imp 33048 89
imp 33043 33049
imp 33050 89
imp 33051 16156
imp 33039 33052
= 184 30497
imp 33054 89
all 33055
imp 33056 89
* 1 30497
+ 33058 17
= 142 33059
imp 33060 89
all 33061
imp 33062 89
imp 33063 89
imp 33057 33064
imp 33065 89
= 7 30497
imp 33067 89
all 33068
imp 33069 89
+ 33058 5
= 142 33071
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
imp 33070 33076
imp 33077 89
imp 33078 119
imp 33066 33079
all 33080
= 476 875
imp 33082 89
all 33083
imp 33084 89
imp 33085 89
imp 873 33086
imp 33087 89
= 476 1022
imp 33089 89
all 33090
imp 33091 89
imp 33092 89
imp 1021 33093
imp 33094 89
imp 33095 119
imp 33088 33096
all 33097
all 33098
all 33099
spec 1035 5 5376
spec 33100 1 33101
spec 1033 0 33102
spec 33081 17 33103
spec 33053 51 33104
mp 1455 33105 5376
mp 303 33106 5376
intro 33107
mp 1455 5376 5376
intro 33109
intro 33110
mp 2713 5376 33111
intro 33112
dne 33113
mp 1455 33108 33114
intro 33115
mp 650 5376 5376
intro 33117
intro 33118
mp 2713 5376 33119
intro 33120
dne 33121
mp 650 33116 33122
intro 33123
mp 2714 5376 5376
intro 33125
intro 33126
mp 2716 5376 33127
intro 33128
dne 33129
mp 2714 33124 33130
intro 33131
mp 2716 5376 33002
intro 33133
dne 33134
mp 303 33132 33135
intro 33136
mp 2717 33137 5376
mp 33027 5376 33138
intro 33139
gen 33140
mp 2719 5376 33141
intro 33142
dne 33143
mp 33026 5376 33144
intro 33145
gen 33146
mp 2722 5376 33147
intro 33148
dne 33149
intro 33150
gen 33151
mp 2725 33025 33152
intro 33153
= 1 18
= 13 0
mp 2693 5376 5376
intro 33157
intro 33158
mp 2695 5376 33159
intro 33160
dne 33161
mp 2687 33162 5376
subst 274 5 0 33163 5462
mp 2698 5376 5376
intro 33165
intro 33166
mp 2700 5376 33167
intro 33168
dne 33169
mp 2687 33170 5376
subst 258 1 0 33171 15391
subst 15393 0 1 33172 15396
subst 33156 0 5 33164 33173
refl 8
law 33175
subst 33155 8 0 33174 33176
mp 2688 5376 5376
intro 33178
intro 33179
mp 2690 5376 33180
intro 33181
dne 33182
mp 2687 33183 5376
subst 16156 0 8 33177 33184
mp 2662 5376 33185
intro 33186
imp 25395 1821
imp 16814 25398
imp 33189 89
imp 33190 89
all 33191
imp 33192 89
imp 25404 5409
imp 4771 33194
imp 33195 89
imp 33193 33196
imp 33197 89
imp 33198 89
imp 33188 33199
imp 33200 89
imp 33201 89
imp 16799 33202
imp 33203 89
imp 33204 89
all 33205
imp 33206 89
imp 5539 6603
imp 33208 89
imp 33209 89
all 33210
imp 33211 89
imp 33212 25467
imp 33213 89
imp 33214 89
imp 7724 33215
imp 33216 89
imp 33217 89
imp 5525 33218
imp 33219 89
imp 33220 89
all 33221
imp 33222 89
imp 4837 2611
imp 33224 89
imp 33225 89
all 33226
imp 33227 89
imp 2405 5409
imp 4771 33229
imp 33230 89
imp 33228 33231
imp 33232 89
imp 33233 89
imp 4086 33234
imp 33235 89
imp 33236 89
imp 4823 33237
imp 33238 89
imp 33239 89
all 33240
imp 33241 89
= 127 25
imp 33242 33243
imp 33223 33244
imp 33207 33245
= 4317 0
imp 33247 2404
= 64 3826
imp 33249 89
imp 22040 33250
imp 33251 89
imp 33252 89
all 33253
imp 33254 89
imp 33247 89
imp 33256 21685
imp 5131 33257
imp 33258 89
imp 33255 33259
imp 33260 89
imp 33261 89
imp 33248 33262
imp 33263 89
imp 33264 89
imp 22026 33265
imp 33266 89
imp 33267 89
all 33268
imp 33269 89
imp 16338 6784
imp 33271 89
imp 33272 89
all 33273
imp 33274 89
imp 33275 25526
imp 33276 89
imp 33277 89
imp 17289 33278
imp 33279 89
imp 33280 89
imp 16324 33281
imp 33282 89
imp 33283 89
all 33284
imp 33285 89
imp 16366 6603
imp 33287 89
imp 33288 89
all 33289
imp 33290 89
imp 6609 21685
imp 5131 33292
imp 33293 89
imp 33291 33294
imp 33295 89
imp 33296 89
imp 4505 33297
imp 33298 89
imp 33299 89
imp 16352 33300
imp 33301 89
imp 33302 89
all 33303
imp 33304 89
imp 33305 7876
imp 33286 33306
imp 33270 33307
all 33308
= 3826 0
imp 33310 287
= 64 4309
imp 33312 89
imp 5301 33313
imp 33314 89
imp 33315 89
all 33316
imp 33317 89
imp 33310 89
imp 33319 5207
imp 5201 33320
imp 33321 89
imp 33318 33322
imp 33323 89
imp 33324 89
imp 33311 33325
imp 33326 89
imp 33327 89
imp 5287 33328
imp 33329 89
imp 33330 89
all 33331
imp 33332 89
imp 6948 1337
imp 16420 6965
imp 33335 89
imp 33336 89
all 33337
imp 33338 89
imp 33339 29442
imp 33340 89
imp 33341 89
imp 33334 33342
imp 33343 89
imp 33344 89
imp 16406 33345
imp 33346 89
imp 33347 89
all 33348
imp 33349 89
imp 16456 6784
imp 33351 89
imp 33352 89
all 33353
imp 33354 89
imp 6790 5207
imp 5201 33356
imp 33357 89
imp 33355 33358
imp 33359 89
imp 33360 89
imp 6768 33361
imp 33362 89
imp 33363 89
imp 16442 33364
imp 33365 89
imp 33366 89
all 33367
imp 33368 89
imp 33369 2662
imp 33350 33370
imp 33333 33371
all 33372
all 33373
= 18066 0
imp 33375 287
* 532 350
= 64 33377
imp 33378 89
imp 11443 33379
imp 33380 89
imp 33381 89
all 33382
imp 33383 89
imp 33375 89
imp 33385 11360
imp 5776 33386
imp 33387 89
imp 33384 33388
imp 33389 89
imp 33390 89
imp 33376 33391
imp 33392 89
imp 33393 89
imp 11429 33394
imp 33395 89
imp 33396 89
all 33397
imp 33398 89
imp 6433 1337
imp 16512 8022
imp 33401 89
imp 33402 89
all 33403
imp 33404 89
imp 8028 11360
imp 5776 33406
imp 33407 89
imp 33405 33408
imp 33409 89
imp 33410 89
imp 33400 33411
imp 33412 89
imp 33413 89
imp 16498 33414
imp 33415 89
imp 33416 89
all 33417
imp 33418 89
imp 28766 2662
imp 33419 33420
imp 33399 33421
all 33422
all 33423
all 33424
imp 207 33425
imp 2405 33426
imp 2403 33427
imp 5853 2662
imp 28818 33429
imp 28796 33430
all 33431
all 33432
all 33433
imp 207 33434
imp 2586 33435
imp 21674 33436
all 33437
spec 2673 350 5376
spec 33438 142 33439
spec 33428 127 33440
mp 2685 33441 5376
mp 1864 33442 5376
mp 390 33443 5376
spec 33374 17 33444
spec 33309 5 33445
spec 33246 1 33446
mp 2686 5376 5376
intro 33448
intro 33449
mp 2690 5376 33450
intro 33451
dne 33452
mp 2685 33453 5376
mp 2608 33447 33454
mp 2692 5376 5376
intro 33456
intro 33457
mp 2695 5376 33458
intro 33459
dne 33460
mp 2685 33461 5376
mp 2630 33455 33462
mp 2697 5376 5376
intro 33464
intro 33465
mp 2700 5376 33466
intro 33467
dne 33468
mp 2685 33469 5376
mp 2661 33463 33470
mp 2662 5376 33471
intro 33472
mp 2687 33187 33473
intro 33474
dne 33475
intro 33476
intro 33477
intro 33478
gen 33479
gen 33480
gen 33481
intro 33482
intro 33483
gen 33484
gen 33485
gen 33486
mp 2712 33154 33487
intro 33488
= 127 18
imp 4801 2611
imp 33491 89
imp 33492 89
all 33493
imp 33494 89
imp 33495 33231
imp 33496 89
imp 33497 89
imp 2609 33498
imp 33499 89
imp 33500 89
imp 4767 33501
imp 33502 89
imp 33503 89
all 33504
= 142 2505
imp 33310 285
imp 16456 33313
imp 33508 89
imp 33509 89
all 33510
imp 33511 89
imp 33512 33322
imp 33513 89
imp 33514 89
imp 33507 33515
imp 33516 89
imp 33517 89
imp 16442 33518
imp 33519 89
imp 33520 89
all 33521
imp 33522 89
= 1 6225
imp 33523 33524
imp 4766 2506
imp 25395 2506
imp 2515 4787
all 33528
all 33529
imp 33530 2536
imp 33531 89
imp 33532 89
imp 303 33533
imp 33534 89
imp 33535 89
all 33536
imp 33537 89
imp 33538 89
all 33539
imp 33540 89
= 2548 4317
imp 33542 89
imp 33541 33543
imp 33544 89
imp 33545 89
all 33546
imp 33547 89
= 5404 69
imp 33549 89
all 33550
imp 33551 89
imp 33552 89
imp 25404 33553
imp 4771 33554
imp 33555 89
imp 33548 33556
imp 33557 89
imp 33558 89
imp 33527 33559
imp 33560 89
imp 33561 89
imp 33526 33562
imp 33563 89
= 6225 0
imp 11474 33565
imp 33247 33565
imp 3084 11491
all 33568
all 33569
imp 33570 3105
imp 33571 89
imp 33572 89
imp 303 33573
imp 33574 89
imp 33575 89
all 33576
imp 33577 89
imp 33578 89
all 33579
imp 33580 89
imp 33581 33250
imp 33582 89
imp 33583 89
all 33584
imp 33585 89
imp 33586 33259
imp 33587 89
imp 33588 89
imp 33567 33589
imp 33590 89
imp 33591 89
imp 33566 33592
imp 33593 89
= 4309 0
imp 33595 285
= 64 3817
imp 33597 89
imp 16548 33598
imp 33599 89
imp 33600 89
all 33601
imp 33602 89
imp 33595 89
imp 33604 11360
imp 5776 33605
imp 33606 89
imp 33603 33607
imp 33608 89
imp 33609 89
imp 33596 33610
imp 33611 89
imp 33612 89
imp 16534 33613
imp 33614 89
imp 33615 89
all 33616
imp 33617 89
= 1 4480
imp 33618 33619
all 33620
imp 33594 33621
= 3817 0
imp 33623 285
= 64 22710
imp 33625 89
imp 5824 33626
imp 33627 89
imp 33628 89
all 33629
imp 33630 89
imp 33623 89
imp 33632 5839
imp 5833 33633
imp 33634 89
imp 33631 33635
imp 33636 89
imp 33637 89
imp 33624 33638
imp 33639 89
imp 33640 89
imp 5793 33641
imp 33642 89
imp 33643 89
all 33644
imp 33645 89
imp 33646 274
all 33647
imp 33520 33648
all 33649
imp 16548 1370
imp 33651 89
imp 33652 89
all 33653
imp 33654 89
imp 1380 11360
imp 5776 33656
imp 33657 89
imp 33655 33658
imp 33659 89
imp 33660 89
imp 1338 33661
imp 33662 89
imp 33663 89
imp 16534 33664
imp 33665 89
imp 5947 274
all 33667
imp 33666 33668
all 33669
all 33670
spec 1938 304 5376
spec 33671 2549 33672
spec 33650 2505 33673
spec 33622 59 33674
imp 5539 25948
imp 33676 89
imp 33677 89
all 33678
imp 33679 89
imp 33680 25961
imp 33681 89
imp 33682 89
imp 7724 33683
imp 33684 89
imp 33685 89
imp 5525 33686
imp 33687 89
imp 21776 25998
imp 33689 89
imp 33690 89
all 33691
imp 33692 89
imp 33693 26011
imp 33694 89
imp 33695 89
imp 11126 33696
imp 33697 89
imp 33698 89
imp 21762 33699
imp 33700 89
imp 17448 6603
imp 33702 89
imp 33703 89
all 33704
imp 33705 89
imp 33706 33294
imp 33707 89
imp 33708 89
imp 7724 33709
imp 33710 89
imp 33711 89
imp 17746 33712
imp 33713 89
* 1 163
= 33715 3826
imp 33716 89
imp 33581 33717
imp 33718 89
imp 33719 89
all 33720
imp 33721 89
= 21680 163
imp 33723 89
all 33724
imp 33725 89
imp 33726 89
imp 33256 33727
imp 5131 33728
imp 33729 89
imp 33722 33730
imp 33731 89
imp 33732 89
imp 33567 33733
imp 33734 89
imp 33735 89
imp 33566 33736
imp 33737 89
imp 33714 33738
imp 33701 33739
imp 6609 33740
imp 6790 33741
imp 5142 33742
imp 6948 2404
= 1761 503
imp 33745 89
imp 5192 33746
imp 33747 89
imp 33748 89
all 33749
imp 33750 89
= 5202 17
imp 33752 89
all 33753
imp 33754 89
imp 33755 89
imp 6971 33756
imp 5201 33757
imp 33758 89
imp 33751 33759
imp 33760 89
imp 33761 89
imp 33744 33762
imp 33763 89
imp 33764 89
imp 5148 33765
imp 33766 89
imp 5259 6784
imp 33768 89
imp 33769 89
all 33770
imp 33771 89
imp 33772 33358
imp 33773 89
imp 33774 89
imp 11126 33775
imp 33776 89
imp 33777 89
imp 5245 33778
imp 33779 89
= 4480 0
imp 5147 33781
imp 33310 33781
imp 30917 5165
all 33784
all 33785
= 349 30922
imp 33787 89
all 33788
imp 33789 89
+ 30927 127
= 17 33791
imp 33792 89
all 33793
imp 33794 89
imp 33795 89
imp 33790 33796
imp 33797 89
imp 33798 89
imp 33786 33799
imp 33800 89
imp 33801 89
imp 303 33802
imp 33803 89
imp 33804 89
all 33805
imp 33806 89
imp 33807 89
all 33808
imp 33809 89
= 2548 4309
imp 33811 89
imp 33810 33812
imp 33813 89
imp 33814 89
all 33815
imp 33816 89
= 5202 69
imp 33818 89
all 33819
imp 33820 89
imp 33821 89
imp 33319 33822
imp 5201 33823
imp 33824 89
imp 33817 33825
imp 33826 89
imp 33827 89
imp 33783 33828
imp 33829 89
imp 33830 89
imp 33782 33831
imp 33832 89
imp 33780 33833
imp 33767 33834
imp 6790 33835
imp 6971 33836
imp 11315 33837
all 33838
imp 11319 4486
imp 6433 4486
imp 5097 11335
all 33842
all 33843
imp 33844 5116
imp 33845 89
imp 33846 89
imp 303 33847
imp 33848 89
imp 33849 89
all 33850
imp 33851 89
imp 33852 89
all 33853
imp 33854 89
= 1761 532
imp 33856 89
imp 33855 33857
imp 33858 89
imp 33859 89
all 33860
imp 33861 89
= 11355 17
imp 33863 89
all 33864
imp 33865 89
imp 33866 89
imp 8028 33867
imp 5776 33868
imp 33869 89
imp 33862 33870
imp 33871 89
imp 33872 89
imp 33841 33873
imp 33874 89
imp 33875 89
imp 33840 33876
imp 33877 89
imp 16512 6965
imp 33879 89
imp 33880 89
all 33881
imp 33882 89
imp 6971 11360
imp 5776 33884
imp 33885 89
imp 33883 33886
imp 33887 89
imp 33888 89
imp 33334 33889
imp 33890 89
imp 33891 89
imp 16498 33892
imp 33893 89
= 25255 0
imp 11319 33895
imp 33595 33895
= 184 9264
imp 33898 89
all 33899
imp 33900 89
imp 33901 11335
all 33902
all 33903
+ 532 476
s 33905
* 33906 5
s 33907
= 349 33908
imp 33909 89
all 33910
imp 33911 89
* 1 33908
+ 33913 127
= 17 33914
imp 33915 89
all 33916
imp 33917 89
imp 33918 89
imp 33912 33919
imp 33920 89
imp 33921 89
imp 33904 33922
imp 33923 89
imp 33924 89
imp 303 33925
imp 33926 89
imp 33927 89
all 33928
imp 33929 89
imp 33930 89
all 33931
imp 33932 89
= 2548 3817
imp 33934 89
imp 33933 33935
imp 33936 89
imp 33937 89
all 33938
imp 33939 89
= 11355 69
imp 33941 89
all 33942
imp 33943 89
imp 33944 89
imp 33604 33945
imp 5776 33946
imp 33947 89
imp 33940 33948
imp 33949 89
imp 33950 89
imp 33897 33951
imp 33952 89
imp 33953 89
imp 33896 33954
imp 33955 89
imp 33894 33956
imp 33878 33957
imp 6971 33958
imp 8028 33959
imp 5787 33960
all 33961
all 33962
= 1761 478
imp 33964 89
imp 11651 33965
imp 33966 89
imp 33967 89
all 33968
imp 33969 89
= 5834 17
imp 33971 89
all 33972
imp 33973 89
imp 33974 89
imp 6996 33975
imp 5833 33976
imp 33977 89
imp 33970 33978
imp 33979 89
imp 33980 89
imp 16484 33981
imp 33982 89
imp 33983 89
imp 11637 33984
imp 33985 89
imp 16998 8022
imp 33987 89
imp 33988 89
all 33989
imp 33990 89
imp 8028 5839
imp 5833 33992
imp 33993 89
imp 33991 33994
imp 33995 89
imp 33996 89
imp 33400 33997
imp 33998 89
imp 33999 89
imp 16984 34000
imp 34001 89
imp 5792 2506
imp 33623 2506
imp 2515 5810
all 34005
all 34006
imp 34007 2536
imp 34008 89
imp 34009 89
imp 303 34010
imp 34011 89
imp 34012 89
all 34013
imp 34014 89
imp 34015 89
all 34016
imp 34017 89
= 2548 22710
imp 34019 89
imp 34018 34020
imp 34021 89
imp 34022 89
all 34023
imp 34024 89
= 5834 69
imp 34026 89
all 34027
imp 34028 89
imp 34029 89
imp 33632 34030
imp 5833 34031
imp 34032 89
imp 34025 34033
imp 34034 89
imp 34035 89
imp 34004 34036
imp 34037 89
imp 34038 89
imp 34003 34039
imp 34040 89
imp 34002 34041
imp 33986 34042
imp 8028 34043
imp 6996 34044
imp 5881 34045
all 34046
all 34047
all 34048
imp 6372 287
= 1761 2413
imp 34051 89
imp 15726 34052
imp 34053 89
imp 34054 89
all 34055
imp 34056 89
= 5928 17
imp 34058 89
all 34059
imp 34060 89
imp 34061 89
imp 6417 34062
imp 5927 34063
imp 34064 89
imp 34057 34065
imp 34066 89
imp 34067 89
imp 34050 34068
imp 34069 89
imp 34070 89
imp 15712 34071
imp 34072 89
imp 11824 1899
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
imp 34078 5936
imp 34079 89
imp 34080 89
imp 2469 34081
imp 34082 89
imp 34083 89
imp 11810 34084
imp 34085 89
imp 5886 2506
= 16485 0
imp 34088 2506
imp 2515 5904
all 34090
all 34091
imp 34092 2536
imp 34093 89
imp 34094 89
imp 303 34095
imp 34096 89
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
all 34101
imp 34102 89
* 2413 350
= 2548 34104
imp 34105 89
imp 34103 34106
imp 34107 89
imp 34108 89
all 34109
imp 34110 89
imp 34088 89
= 5928 69
imp 34113 89
all 34114
imp 34115 89
imp 34116 89
imp 34112 34117
imp 5927 34118
imp 34119 89
imp 34111 34120
imp 34121 89
imp 34122 89
imp 34089 34123
imp 34124 89
imp 34125 89
imp 34087 34126
imp 34127 89
imp 34086 34128
imp 34073 34129
imp 1864 34130
imp 6417 34131
imp 5971 34132
all 34133
all 34134
all 34135
all 34136
imp 15193 2445
imp 34138 89
imp 34139 89
all 34140
imp 34141 89
= 6018 17
imp 34143 89
all 34144
imp 34145 89
imp 34146 89
imp 2405 34147
imp 6017 34148
imp 34149 89
imp 34142 34150
imp 34151 89
imp 34152 89
imp 2412 34153
imp 34154 89
imp 34155 89
imp 15179 34156
imp 34157 89
imp 15145 1899
imp 34159 89
imp 34160 89
all 34161
imp 34162 89
imp 34163 6026
imp 34164 89
imp 34165 89
imp 2469 34166
imp 34167 89
imp 34168 89
imp 15131 34169
imp 34170 89
imp 5976 2506
imp 2515 5994
all 34173
all 34174
imp 34175 2536
imp 34176 89
imp 34177 89
imp 303 34178
imp 34179 89
imp 34180 89
all 34181
imp 34182 89
imp 34183 89
all 34184
imp 34185 89
imp 34186 2551
imp 34187 89
imp 34188 89
all 34189
imp 34190 89
= 6018 69
imp 34192 89
all 34193
imp 34194 89
imp 34195 89
imp 2557 34196
imp 6017 34197
imp 34198 89
imp 34191 34199
imp 34200 89
imp 34201 89
imp 2510 34202
imp 34203 89
imp 34204 89
imp 34172 34205
imp 34206 89
imp 34171 34207
imp 34158 34208
imp 1864 34209
imp 2405 34210
imp 6062 34211
all 34212
all 34213
all 34214
all 34215
all 34216
spec 2584 304 5376
spec 34217 476 34218
spec 34137 350 34219
spec 34049 127 34220
spec 33963 17 34221
spec 33839 5 34222
spec 33743 1 34223
mp 21674 34224 5376
mp 6609 34225 5376
mp 2405 34226 5376
mp 33688 34227 5376
mp 33503 34228 5376
mp 33564 33675 34229
spec 33525 142 34230
mp 33270 34231 5376
mp 33506 5376 34232
intro 34233
gen 34234
mp 33505 5376 34235
intro 34236
dne 34237
mp 33490 5376 34238
intro 34239
gen 34240
mp 2629 5376 34241
intro 34242
dne 34243
intro 34244
intro 34245
intro 34246
gen 34247
gen 34248
gen 34249
intro 34250
intro 34251
intro 34252
gen 34253
gen 34254
gen 34255
mp 2674 33489 34256
intro 34257
imp 4766 33565
imp 25395 33565
imp 3084 4787
all 34261
all 34262
imp 34263 3105
imp 34264 89
imp 34265 89
imp 303 34266
imp 34267 89
imp 34268 89
all 34269
imp 34270 89
imp 34271 89
all 34272
imp 34273 89
* 1 774
= 34275 4317
imp 34276 89
imp 34274 34277
imp 34278 89
imp 34279 89
all 34280
imp 34281 89
= 5404 774
imp 34283 89
all 34284
imp 34285 89
imp 34286 89
imp 25404 34287
imp 4771 34288
imp 34289 89
imp 34282 34290
imp 34291 89
imp 34292 89
imp 34260 34293
imp 34294 89
imp 34295 89
imp 34259 34296
imp 34297 89
imp 5539 2445
imp 34299 89
imp 34300 89
all 34301
imp 34302 89
imp 2405 25958
imp 4771 34304
imp 34305 89
imp 34303 34306
imp 34307 89
imp 34308 89
imp 2412 34309
imp 34310 89
imp 34311 89
imp 5525 34312
imp 34313 89
imp 11474 33781
imp 33247 33781
imp 30917 11491
all 34317
all 34318
imp 34319 33799
imp 34320 89
imp 34321 89
imp 303 34322
imp 34323 89
imp 34324 89
all 34325
imp 34326 89
imp 34327 89
all 34328
imp 34329 89
* 1 2180
= 34331 3826
imp 34332 89
imp 34330 34333
imp 34334 89
imp 34335 89
all 34336
imp 34337 89
= 21680 2180
imp 34339 89
all 34340
imp 34341 89
imp 34342 89
imp 33256 34343
imp 5131 34344
imp 34345 89
imp 34338 34346
imp 34347 89
imp 34348 89
imp 34316 34349
imp 34350 89
imp 34351 89
imp 34315 34352
imp 34353 89
= 5143 5
imp 34355 89
all 34356
imp 34357 89
imp 34358 251
imp 5201 34359
spec 26382 324 26383
spec 34360 51 34361
mp 5131 5376 5376
intro 34363
intro 34364
mp 5141 5376 34365
intro 34366
dne 34367
mp 5131 34362 34368
mp 11474 34369 5376
mp 26376 26377 34370
intro 34371
dne 34372
intro 34373
mp 34315 5376 34374
= 0 4317
= 663 3826
imp 34377 89
all 34378
imp 34379 89
spec 7358 4317 7359
= 663 20923
imp 34382 89
all 34383
imp 34384 89
imp 676 34385
imp 12764 34386
spec 683 304 5376
spec 34387 476 34388
mp 12631 34389 18058
mp 4479 34390 13646
mp 34380 34381 34391
= 1 3826
refl 4317
law 34394
subst 34393 4317 0 5376 34395
mp 34376 34392 34396
intro 34397
mp 33247 34398 5376
intro 34399
dne 34400
intro 34401
mp 34316 5376 34402
= 26483 3091
imp 34404 89
all 34405
imp 34406 89
+ 3096 2180
= 17 34408
imp 34409 89
all 34410
imp 34411 89
imp 34412 89
imp 34407 34413
imp 34414 89
imp 34415 89
imp 34263 34416
imp 34417 89
imp 34418 89
imp 303 34419
imp 34420 89
imp 34421 89
all 34422
imp 34423 89
imp 34424 89
all 34425
imp 34426 89
* 59 774
= 34428 4317
imp 34429 89
imp 34427 34430
imp 34431 89
spec 34336 59 5376
= 1561 30922
imp 34434 89
all 34435
imp 34436 89
+ 30927 1559
= 17 34438
imp 34439 89
all 34440
imp 34441 89
imp 34442 89
imp 34437 34443
imp 34444 89
imp 34445 89
imp 34319 34446
imp 34447 89
imp 34448 89
imp 303 34449
imp 34450 89
imp 34451 89
all 34452
imp 34453 89
imp 34454 89
all 34455
imp 34456 89
imp 21776 34457
imp 26552 5165
all 34459
all 34460
* 476 127
s 34462
+ 34463 1
= 34464 26559
imp 34465 89
all 34466
imp 34467 89
+ 26564 34462
= 17 34469
imp 34470 89
all 34471
imp 34472 89
imp 34473 89
imp 34468 34474
imp 34475 89
imp 34476 89
imp 34461 34477
imp 34478 89
imp 34479 89
imp 303 34480
imp 34481 89
imp 34482 89
all 34483
imp 34484 89
imp 34485 89
all 34486
imp 34487 89
imp 11693 34488
all 34489
imp 17480 11335
all 34491
all 34492
= 1561 17490
imp 34494 89
all 34495
imp 34496 89
+ 17495 1559
= 17 34498
imp 34499 89
all 34500
imp 34501 89
imp 34502 89
imp 34497 34503
imp 34504 89
imp 34505 89
imp 34493 34506
imp 34507 89
imp 34508 89
imp 303 34509
imp 34510 89
imp 34511 89
all 34512
imp 34513 89
imp 34514 89
all 34515
imp 34516 89
imp 15768 34517
all 34518
all 34519
imp 22040 34520
spec 17618 350 17619
spec 34521 5 34522
mp 19119 34523 5376
spec 34490 142 34524
spec 34458 1 34525
mp 5539 34526 5376
mp 34427 5376 34527
* 69 2180
= 34529 1
* 3204 1761
* 2303 3204
= 34532 1
* 304 1761
* 324 3204
= 34535 5404
refl 34534
law 34537
subst 34536 1761 476 5376 34538
= 34532 26624
refl 34531
law 34541
subst 34540 3204 304 5376 34542
subst 34533 34534 4317 34539 34543
* 1 31525
= 1 34532
* 1 2308
* 5 34547
* 5 25641
* 17 34549
= 34550 1
* 64 2308
spec 26629 2308 26631
* 59 2308
* 69 25641
* 1 25641
= 34555 34556
refl 34554
law 34558
subst 34557 59 64 26638 34559
= 1 34555
spec 84 2308 26648
subst 34561 34554 34548 34562 34559
subst 34551 34554 34552 34560 34563
subst 34551 34552 34545 34553 34564
* 127 1761
* 5 34566
* 142 3204
* 17 34568
= 34569 70
= 34568 1
* 5 2180
= 34572 59
refl 34275
law 34574
subst 34573 774 2308 26968 34575
* 1495 17
* 3244 1
* 5 1381
= 34578 34579
spec 85 127 26630
spec 34580 17 34581
* 391 17
* 2086 127
= 34584 1495
spec 26966 1 26967
refl 34583
law 34587
subst 34585 391 1495 34586 34588
= 1 34584
* 2054 1
* 350 59
= 34591 34592
all 34593
spec 86 127 5376
spec 34594 1 34595
spec 31555 17 34596
subst 34590 34583 34566 34597 34588
subst 34571 34583 34577 34589 34598
subst 34571 34577 34275 34582 34599
subst 34571 34275 34547 34576 34600
refl 34567
law 34602
subst 34570 34566 34547 34601 34603
* 2303 1
* 17 1381
= 34605 34606
spec 26646 127 26647
spec 34607 1761 34608
subst 34533 34567 34548 34604 34609
subst 34533 34548 34545 34565 34610
subst 34546 34531 34545 34611 34542
* 64 774
* 3383 2180
= 34614 26627
refl 34613
law 34616
subst 34615 774 2308 26968 34617
= 34529 34331
refl 34428
law 34620
subst 34619 59 64 26638 34621
subst 34530 34613 34552 34618 34622
subst 34530 34552 34545 34553 34623
subst 34530 34545 34531 34612 34624
subst 34530 34531 4317 34544 34625
mp 34429 34528 34626
intro 34627
mp 34432 34433 34628
intro 34629
mp 34338 5376 34630
= 21680 142
imp 34632 89
all 34633
imp 34634 89
imp 34635 89
= 5202 350
imp 34637 89
all 34638
imp 34639 89
imp 34640 89
= 5202 2054
imp 34642 89
all 34643
imp 34644 89
imp 34645 89
imp 5207 34646
imp 34641 34647
imp 11315 34648
imp 11360 33945
imp 33867 34650
imp 5787 34651
all 34652
spec 2387 324 5376
spec 34653 127 34654
spec 34649 17 34655
mp 5142 34656 5376
= 3968 324
imp 34658 89
imp 22040 34659
imp 34660 89
imp 34661 89
all 34662
imp 34663 89
imp 6790 34636
imp 5131 34665
imp 34666 89
imp 34664 34667
imp 34668 89
imp 34669 89
imp 16262 34670
imp 34671 89
imp 34672 89
imp 22026 34673
imp 34674 89
imp 22119 6965
imp 34676 89
imp 34677 89
all 34678
imp 34679 89
imp 34680 29442
imp 34681 89
imp 34682 89
imp 16306 34683
imp 34684 89
imp 34685 89
imp 22105 34686
imp 34687 89
imp 34688 29441
imp 16548 8022
imp 34690 89
imp 34691 89
all 34692
imp 34693 89
imp 34694 33408
imp 34695 89
imp 34696 89
imp 8020 34697
imp 34698 89
imp 34699 89
imp 16534 34700
imp 34701 89
imp 34702 33407
all 34703
imp 5824 1370
imp 34705 89
imp 34706 89
all 34707
imp 34708 89
imp 1380 5839
imp 5833 34710
imp 34711 89
imp 34709 34712
imp 34713 89
imp 34714 89
imp 1338 34715
imp 34716 89
imp 34717 89
imp 5793 34718
imp 34719 89
imp 34720 34711
all 34721
all 34722
spec 1801 324 5376
spec 34723 304 34724
spec 34704 350 34725
spec 34689 127 34726
mp 34675 34727 5376
mp 5131 34728 34368
mp 6790 34729 5376
mp 34636 34657 34730
imp 21776 28272
imp 34732 89
imp 34733 89
all 34734
imp 34735 89
imp 6609 26008
imp 5131 34737
imp 34738 89
imp 34736 34739
imp 34740 89
imp 34741 89
imp 16193 34742
imp 34743 89
imp 34744 89
imp 21762 34745
imp 34746 89
imp 5192 6784
imp 34748 89
imp 34749 89
all 34750
imp 34751 89
imp 34752 33358
imp 34753 89
imp 34754 89
imp 16262 34755
imp 34756 89
imp 34757 89
imp 5148 34758
imp 34759 89
imp 34760 33357
imp 16548 6965
imp 34762 89
imp 34763 89
all 34764
imp 34765 89
imp 34766 33886
imp 34767 89
imp 34768 89
imp 6949 34769
imp 34770 89
imp 34771 89
imp 16534 34772
imp 34773 89
imp 34774 33885
all 34775
spec 34723 476 34724
spec 34776 142 34777
spec 34761 17 34778
mp 34747 34779 5376
mp 5131 34780 34368
mp 6609 34781 5376
mp 26008 34731 34782
intro 34783
intro 34784
mp 34345 34631 34785
intro 34786
mp 34348 34403 34787
intro 34788
mp 34351 34375 34789
intro 34790
intro 34791
mp 2444 5376 5376
intro 34793
intro 34794
mp 34299 5376 34795
intro 34796
dne 34797
mp 2444 34792 34798
intro 34799
mp 5539 5376 5376
intro 34801
intro 34802
mp 34299 5376 34803
intro 34804
dne 34805
mp 5539 34800 34806
intro 34807
mp 34300 34808 5376
mp 34354 5376 34809
intro 34810
gen 34811
mp 34302 5376 34812
intro 34813
dne 34814
intro 34815
mp 34305 5376 5376
intro 34817
intro 34818
mp 34307 5376 34819
intro 34820
dne 34821
mp 34305 34816 34822
intro 34823
mp 34303 5376 5376
intro 34825
intro 34826
mp 34307 5376 34827
intro 34828
dne 34829
mp 34303 34824 34830
intro 34831
mp 34308 5376 5376
intro 34833
intro 34834
mp 34310 5376 34835
intro 34836
dne 34837
mp 34308 34832 34838
intro 34839
mp 2412 5376 5376
intro 34841
intro 34842
mp 34310 5376 34843
intro 34844
dne 34845
mp 2412 34840 34846
intro 34847
mp 34311 5376 5376
intro 34849
intro 34850
mp 34313 5376 34851
intro 34852
dne 34853
mp 34311 34848 34854
intro 34855
mp 5525 5376 5376
intro 34857
intro 34858
mp 34313 5376 34859
intro 34860
dne 34861
mp 5525 34856 34862
intro 34863
mp 34314 34864 5376
intro 34865
mp 2446 5376 34795
intro 34867
dne 34868
mp 2444 34866 34869
intro 34870
mp 2443 5376 5376
intro 34872
intro 34873
mp 2446 5376 34874
intro 34875
dne 34876
mp 2443 34871 34877
intro 34878
mp 2447 34879 5376
mp 34298 5376 34880
intro 34881
gen 34882
mp 2449 5376 34883
intro 34884
dne 34885
intro 34886
mp 2458 5376 5376
intro 34888
intro 34889
mp 2460 5376 34890
intro 34891
dne 34892
mp 2458 34887 34893
intro 34894
mp 2450 5376 5376
intro 34896
intro 34897
mp 2460 5376 34898
intro 34899
dne 34900
mp 2450 34895 34901
intro 34902
mp 2461 5376 5376
intro 34904
intro 34905
mp 2463 5376 34906
intro 34907
dne 34908
mp 2461 34903 34909
intro 34910
mp 2463 5376 34843
intro 34912
dne 34913
mp 2412 34911 34914
intro 34915
mp 2464 5376 5376
intro 34917
intro 34918
mp 2466 5376 34919
intro 34920
dne 34921
mp 2464 34916 34922
intro 34923
mp 2411 5376 5376
intro 34925
intro 34926
mp 2466 5376 34927
intro 34928
dne 34929
mp 2411 34924 34930
intro 34931
mp 2467 34932 5376
intro 34933
intro 34934
intro 34935
intro 34936
intro 34937
gen 34938
gen 34939
gen 34940
gen 34941
gen 34942
gen 34943
gen 34944
mp 2585 34258 34945
intro 34946
imp 692 395
imp 395 692
imp 34949 89
imp 34948 34950
imp 910 2347
all 34952
imp 793 256
imp 255 34954
all 34955
= 59 161
imp 34957 89
all 34958
imp 34959 89
imp 34960 255
imp 255 34960
imp 34962 89
imp 34961 34963
imp 34964 89
imp 34956 34965
all 34966
spec 2373 5 5376
spec 34967 1 34968
spec 2371 17 34969
mp 3519 5376 5376
intro 34971
intro 34972
mp 3521 5376 34973
intro 34974
dne 34975
spec 3518 1 34976
mp 910 34977 5376
mp 257 34978 5376
subst 910 1 127 34979 5376
mp 2112 5376 34980
intro 34981
dne 34982
intro 34983
intro 34984
gen 34985
mp 34953 34970 34986
mp 34948 5376 5376
intro 34988
intro 34989
mp 34951 34987 34990
intro 34991
dne 34992
mp 692 34993 5376
mp 395 5376 34994
intro 34995
intro 34996
intro 34997
intro 34998
gen 34999
gen 35000
gen 35001
mp 2388 34947 35002
intro 35003
imp 2312 255
imp 255 2312
imp 35006 89
imp 35005 35007
= 59 25641
imp 35009 89
all 35010
imp 35011 89
imp 35012 273
imp 273 35012
imp 35014 89
imp 35013 35015
imp 35016 89
imp 34956 35017
imp 34960 910
imp 910 34960
imp 35020 89
imp 35019 35021
imp 35022 89
imp 2349 35023
all 35024
spec 2361 5 5376
spec 35025 17 35026
spec 35018 1 35027
mp 2365 35028 5376
mp 35005 5376 5376
intro 35030
intro 35031
mp 35008 35029 35032
intro 35033
dne 35034
subst 1419 69 3383 21203 5376
mp 2312 35035 35036
intro 35037
mp 2366 5376 35038
= 1 774
subst 35040 69 3383 21203 28067
= 70 163
imp 35042 89
all 35043
imp 35044 89
imp 28157 35045
spec 695 1 5376
spec 694 5 35047
spec 35046 17 35048
mp 255 35049 5376
subst 1419 3383 69 35041 35050
intro 35051
mp 2367 35039 35052
intro 35053
intro 35054
gen 35055
gen 35056
gen 35057
mp 2374 35004 35058
intro 35059
= 59 163
imp 35061 89
all 35062
imp 35063 89
imp 273 2334
imp 255 35065
all 35066
imp 35067 89
imp 2330 35068
imp 35069 89
imp 35070 89
imp 97 35071
imp 35072 89
= 55 127
imp 35074 89
all 35075
imp 35076 89
imp 910 2334
imp 273 35078
all 35079
imp 35080 89
imp 35077 35081
imp 35082 89
imp 35083 89
imp 2330 35084
imp 35085 89
= 59 2180
imp 35087 89
all 35088
imp 35089 89
* 142 51
= 59 35091
imp 35092 89
all 35093
imp 35094 89
imp 35090 35095
imp 34960 35096
imp 35086 35097
= 55 142
imp 35099 89
all 35100
imp 35101 89
imp 793 2334
imp 910 35103
all 35104
imp 35105 89
imp 35102 35106
imp 35107 89
imp 35108 89
imp 35077 35109
imp 35110 89
= 59 21307
imp 35112 89
all 35113
imp 35114 89
imp 2307 35115
imp 2312 35116
imp 35111 35117
all 35118
imp 2288 910
imp 793 35120
all 35121
imp 35122 89
imp 2280 35123
imp 35124 89
imp 35125 89
imp 2284 35126
imp 35127 89
imp 2302 2312
imp 2307 35129
imp 35128 35130
all 35131
all 35132
spec 2319 1 5376
spec 2318 5 35134
spec 35133 51 35135
spec 35119 17 35136
spec 35098 1 35137
spec 2345 1 5376
spec 2344 5 35139
mp 2349 35140 5376
mp 35073 35138 35141
= 1761 70
spec 35062 17 5376
subst 28129 70 1761 30536 28126
mp 35143 35144 35145
intro 35146
mp 35064 35142 35147
mp 2353 35148 5376
subst 1419 21307 17 21318 35149
intro 35150
mp 2354 5376 35151
= 70 142
imp 35153 89
all 35154
imp 35155 89
= 70 2086
imp 35157 89
all 35158
imp 35159 89
imp 35156 35160
spec 694 17 35047
spec 35161 5 35162
mp 273 35163 5376
intro 35164
mp 2355 35152 35165
intro 35166
intro 35167
gen 35168
gen 35169
gen 35170
mp 2362 35060 35171
intro 35172
spec 97 5 5376
mp 2330 5376 35174
mp 97 5376 16057
spec 2322 1 5376
spec 2321 51 35177
spec 34952 1 5376
mp 273 35179 5376
mp 255 35180 5376
mp 256 35178 35181
intro 35182
intro 35183
gen 35184
mp 2337 35176 35185
intro 35186
mp 2340 35175 35187
intro 35188
intro 35189
gen 35190
gen 35191
mp 2346 35173 35192
intro 35193
spec 92 5 5376
subst 395 5 1 5376 35195
intro 35196
gen 35197
gen 35198
mp 2323 35194 35199
intro 35200
= 59 25434
imp 35202 89
all 35203
imp 35204 89
= 59 1301
imp 35206 89
all 35207
imp 35208 89
= 59 25437
imp 35210 89
all 35211
imp 35212 89
= 59 4063
imp 35214 89
all 35215
imp 35216 89
imp 35217 255
imp 35213 35218
all 35219
imp 35220 89
imp 35209 35221
imp 35222 89
imp 35223 89
imp 35205 35224
imp 35225 89
imp 35226 89
all 35227
* 350 324
= 59 35229
imp 35230 89
all 35231
imp 35232 89
imp 35233 2006
all 35234
imp 35235 89
imp 255 35236
imp 35237 89
imp 35238 89
imp 35213 35239
imp 35240 89
imp 35241 89
all 35242
imp 35243 89
spec 2271 3244 5376
spec 35244 3204 35245
= 70 25641
imp 35247 89
all 35248
imp 35249 89
= 391 1301
imp 35251 89
all 35252
imp 35253 89
= 391 25434
imp 35255 89
all 35256
imp 35257 89
mp 35223 5376 5376
intro 35259
intro 35260
mp 35225 5376 35261
intro 35262
dne 35263
mp 35220 5376 5376
intro 35265
intro 35266
mp 35222 35264 35267
intro 35268
dne 35269
spec 35219 17 35270
= 2298 2298
spec 35256 350 5376
refl 2298
law 35274
mp 35272 35273 35275
intro 35276
mp 35258 35271 35277
= 2303 2303
spec 35252 142 5376
refl 2303
law 35281
mp 35279 35280 35282
intro 35283
mp 35254 35278 35284
* 142 350
= 391 35286
imp 35287 89
all 35288
imp 35289 89
= 70 35286
imp 35291 89
all 35292
imp 35293 89
imp 395 1385
imp 2112 35295
imp 1419 1683
imp 1772 35297
all 35298
spec 1423 17 5376
spec 35299 5 35300
spec 35296 25641 35301
= 391 4063
imp 35303 89
all 35304
imp 35305 89
= 391 25437
imp 35307 89
all 35308
imp 35309 89
= 59 25682
imp 35311 89
all 35312
imp 35313 89
imp 35314 273
imp 35233 35315
= 70 4063
imp 35317 89
all 35318
imp 35319 89
all 35316
imp 35321 89
imp 35320 35322
= 70 25437
imp 35324 89
all 35325
imp 35326 89
imp 35323 89
imp 35328 89
imp 35327 35329
mp 35328 5376 5376
intro 35331
intro 35332
mp 35330 5376 35333
intro 35334
dne 35335
mp 35321 5376 5376
intro 35337
intro 35338
mp 35323 35336 35339
intro 35340
dne 35341
spec 35316 17 35342
mp 35310 35343 5376
mp 35306 35344 5376
mp 688 35302 35345
= 59 27852
imp 35347 89
all 35348
imp 35349 89
* 21033 1
= 35351 2054
imp 35352 89
all 35353
imp 35354 89
imp 1419 35355
* 20591 1
= 35357 17243
imp 35358 89
all 35359
imp 35360 89
imp 1419 35361
all 35362
spec 2275 127 5376
spec 35363 1 35364
spec 35356 142 35365
imp 2678 2288
imp 2396 35367
= 1679 476
imp 35369 89
all 35370
imp 35371 89
all 35368
imp 35373 89
imp 35372 35374
= 1679 304
imp 35376 89
all 35377
imp 35378 89
imp 35375 89
imp 35380 89
imp 35379 35381
mp 35380 5376 5376
intro 35383
intro 35384
mp 35382 5376 35385
intro 35386
dne 35387
mp 35373 5376 5376
intro 35389
intro 35390
mp 35375 35388 35391
intro 35392
dne 35393
spec 35368 1 35394
= 31553 25437
imp 35396 89
all 35397
imp 35398 89
imp 35355 1419
imp 1864 35400
imp 35361 1419
imp 2405 35402
all 35403
spec 1641 127 5376
spec 35404 1 35405
spec 35401 476 35406
mp 390 35407 5376
= 1 2086
refl 391
law 35410
subst 35409 391 5 5376 35411
mp 35327 5376 5376
intro 35413
intro 35414
mp 35330 5376 35415
intro 35416
dne 35417
subst 35233 5 391 35412 35418
mp 35399 35408 35419
mp 2678 35395 35420
= 31553 4063
imp 35422 89
all 35423
imp 35424 89
spec 35401 350 35406
mp 390 35426 5376
mp 35320 5376 5376
intro 35428
intro 35429
mp 35323 35336 35430
intro 35431
dne 35432
subst 35314 5 391 35412 35433
mp 35425 35427 35434
mp 2288 35421 35435
mp 793 35366 35436
subst 35350 391 5 5376 35437
mp 35294 35346 35438
mp 35290 5376 35439
intro 35440
gen 35441
mp 394 35285 35442
intro 35443
dne 35444
mp 35250 5376 35445
intro 35446
gen 35447
mp 35228 35246 35448
intro 35449
dne 35450
mp 2312 5376 35451
intro 35452
= 1 2308
= 1495 0
spec 49 17 5376
subst 35455 0 5 16081 35456
refl 3383
law 35458
subst 35454 3383 0 35457 35459
spec 102 1 5376
subst 1419 0 3383 35460 35461
mp 2312 5376 35462
intro 35463
mp 2586 35453 35464
intro 35465
dne 35466
intro 35467
intro 35468
intro 35469
gen 35470
gen 35471
gen 35472
gen 35473
gen 35474
mp 2320 35201 35475
intro 35476
* 2180 1
= 35478 161
imp 35479 89
all 35480
imp 35481 89
spec 35480 1 5376
* 2180 5
= 35484 1
* 142 163
= 35486 1381
refl 31551
law 35488
subst 35487 70 5 5376 35489
= 1 35486
= 35486 1
subst 35487 70 1761 30536 35489
subst 35492 34566 34547 34601 35493
subst 35491 31551 34547 35494 35489
* 25641 5
= 35496 1
* 17 1495
* 127 3244
= 35499 1
* 1761 127
* 3204 1
* 5 391
= 35502 35503
spec 85 17 26630
spec 35504 127 35505
* 70 127
* 163 142
= 35508 3968
refl 35507
law 35510
subst 35509 70 1761 30536 35511
= 1 35508
spec 31556 1 31557
spec 26645 127 35514
subst 35513 35507 35498 35515 35511
subst 35500 35507 35501 35512 35516
subst 35500 35501 34547 35506 35517
* 127 2086
= 35519 391
refl 31529
law 35521
subst 35520 391 1495 34586 35522
spec 31572 1 31573
subst 35497 31529 35498 35523 35524
subst 35497 35498 34547 35518 35525
= 35484 64
refl 1633
law 35528
subst 35527 774 2308 26968 35529
subst 35485 31528 34547 35526 35530
subst 35485 34547 31551 35495 35531
subst 35485 31551 163 35490 35532
mp 1634 35483 35533
intro 35534
mp 35482 5376 35535
intro 35536
gen 35537
mp 1418 5376 35538
intro 35539
dne 35540
intro 35541
gen 35542
gen 35543
gen 35544
mp 2276 35477 35545
intro 35546
= 25 17
imp 35548 89
all 35549
imp 35550 89
imp 793 2006
all 35552
imp 35553 89
imp 255 35554
imp 35555 89
imp 35556 89
imp 910 35557
imp 35558 89
imp 35559 89
all 35560
imp 35561 89
imp 18026 35562
imp 16144 2266
all 35564
spec 2269 5 5376
spec 35565 5 35566
spec 35563 1 35567
spec 107 5 5376
mp 35551 35568 35569
gen 35570
gen 35571
mp 2272 35547 35572
intro 35573
= 25 348
imp 35575 89
all 35576
imp 35577 89
imp 35578 2266
all 35579
all 35580
imp 2269 35581
all 35582
imp 18965 2266
all 35584
all 35585
ind 2269
imp 273 1945
all 35588
imp 35589 89
imp 92 35590
imp 35591 89
imp 35592 89
imp 255 35593
imp 35594 89
spec 2264 1 5376
= 70 17
imp 35597 89
all 35598
imp 35599 89
imp 273 273
imp 255 35601
all 35602
imp 35603 89
imp 35600 35604
imp 35605 89
imp 35606 89
imp 1419 35607
imp 35608 89
mp 18965 18966 5376
subst 274 5 0 35610 5462
spec 1953 1 5376
subst 35609 0 5 35611 35612
mp 35595 35596 35613
intro 35614
intro 35615
gen 35616
gen 35617
mp 35586 35587 35618
imp 1337 258
= 1971 17
imp 35621 89
all 35622
imp 35623 89
imp 35624 89
imp 836 35625
imp 35626 89
imp 906 35627
imp 35628 89
imp 35620 35629
imp 35630 89
imp 35631 89
all 35632
spec 2004 1 5376
spec 2003 5 35634
imp 2257 89
all 35636
imp 35637 89
imp 2138 89
all 35639
imp 17381 2266
imp 4873 2266
all 35642
spec 35643 1 5376
spec 35641 17 35644
= 7 540
imp 35646 89
all 35647
imp 35648 89
spec 698 1 5376
spec 697 127 35650
= 128 540
imp 35652 89
all 35653
imp 35654 89
spec 28032 348 28033
mp 35628 5376 5376
intro 35657
intro 35658
mp 35630 5376 35659
intro 35660
dne 35661
mp 906 35662 18546
mp 35626 35663 21357
intro 35664
dne 35665
mp 836 35656 35666
mp 35655 35667 5376
mp 35649 35651 35668
mp 789 35645 35669
imp 2288 2122
all 35671
imp 35672 89
imp 910 35673
imp 35674 89
imp 35675 89
imp 793 35676
imp 35677 89
imp 35678 89
all 35679
imp 35680 89
spec 35679 1 5376
= 17 127
imp 1821 35683
+ 1679 127
= 35685 142
imp 35686 89
all 35687
imp 35688 89
imp 35689 89
imp 2179 35690
imp 35691 89
imp 4563 35692
imp 35693 89
imp 35684 35694
imp 35695 89
imp 2288 255
imp 910 35697
all 35698
imp 35699 89
imp 793 35700
imp 35701 89
imp 35702 89
imp 273 35703
imp 35704 89
imp 35705 35678
imp 35696 35706
= 5 142
imp 2404 35708
+ 1865 17
= 35710 350
imp 35711 89
all 35712
imp 35713 89
imp 35714 89
imp 1087 35715
imp 35716 89
imp 4894 35717
imp 35718 89
imp 35709 35719
imp 35720 89
imp 2678 255
imp 273 35722
all 35723
imp 35724 89
imp 2288 35725
imp 35726 89
imp 35727 89
imp 255 35728
imp 35729 89
imp 2678 35697
all 35731
imp 35732 89
imp 793 35733
imp 35734 89
imp 35735 89
imp 2288 35736
imp 35737 89
imp 35730 35738
imp 35721 35739
all 35740
imp 4486 2232
= 22384 127
imp 35743 89
all 35744
imp 35745 89
imp 35746 89
imp 308 35747
imp 35748 89
imp 4479 35749
imp 35750 89
imp 35742 35751
imp 35752 89
imp 2396 255
imp 273 35754
all 35755
imp 35756 89
imp 2678 35757
imp 35758 89
imp 35759 89
imp 255 35760
imp 35761 89
imp 2396 2015
all 35763
imp 35764 89
imp 273 35765
imp 35766 89
imp 35767 89
imp 2678 35768
imp 35769 89
imp 35762 35770
imp 35753 35771
all 35772
all 35773
spec 2262 127 5376
spec 35774 17 35775
spec 35741 5 35776
spec 35707 1 35777
mp 2249 35778 5376
mp 2138 35779 5376
mp 2257 35682 35780
intro 35781
mp 35681 5376 35782
intro 35783
gen 35784
mp 35640 35670 35785
intro 35786
dne 35787
mp 35638 5376 35788
intro 35789
gen 35790
mp 35633 35635 35791
intro 35792
dne 35793
mp 2266 5376 35794
intro 35795
subst 35609 0 5 16081 35612
mp 35595 35596 35797
intro 35798
mp 2266 5376 35799
intro 35800
mp 2586 35796 35801
intro 35802
dne 35803
intro 35804
gen 35805
gen 35806
intro 35807
gen 35808
mp 35583 35619 35809
mp 2270 35574 35810
intro 35811
imp 793 35697
all 35813
imp 35814 89
imp 793 35815
imp 35816 89
imp 35817 89
imp 910 35818
imp 35819 89
imp 35820 35678
imp 2288 2006
all 35822
imp 35823 89
imp 255 35824
imp 35825 89
imp 35826 89
imp 793 35827
imp 35828 89
imp 273 35697
all 35830
imp 35831 89
imp 793 35832
imp 35833 89
imp 35834 89
imp 255 35835
imp 35836 89
imp 35829 35837
all 35838
spec 2026 17 5376
spec 35839 127 35840
spec 35821 1 35841
+ 142 1679
= 2064 35843
imp 35844 89
all 35845
imp 35846 89
imp 35847 89
all 35848
imp 35849 89
+ 142 17243
+ 350 1865
= 35851 35852
imp 35853 89
all 35854
imp 35855 89
imp 35856 89
all 35857
imp 35858 89
imp 35705 35820
imp 35859 35860
+ 350 4520
+ 127 2451
= 35862 35863
imp 35864 89
all 35865
imp 35866 89
imp 35867 89
all 35868
imp 35869 89
imp 793 35722
all 35871
imp 35872 89
imp 2288 35873
imp 35874 89
imp 35875 89
imp 910 35876
imp 35877 89
imp 35878 35730
imp 35870 35879
all 35880
+ 142 17680
+ 127 5404
= 35882 35883
imp 35884 89
all 35885
imp 35886 89
imp 35887 89
all 35888
imp 35889 89
imp 910 35754
all 35891
imp 35892 89
imp 2678 35893
imp 35894 89
imp 35895 89
imp 273 35896
imp 35897 89
imp 35898 35762
imp 35890 35899
all 35900
all 35901
spec 2143 127 5376
spec 35902 5 35903
spec 35881 17 35904
spec 35861 1 35905
imp 1821 1969
= 21533 142
imp 35908 89
all 35909
imp 35910 89
imp 35911 89
imp 2189 35912
imp 35913 89
imp 4563 35914
imp 35915 89
imp 35907 35916
imp 35917 89
+ 17 17243
= 35919 35852
imp 35920 89
all 35921
imp 35922 89
imp 35923 89
all 35924
imp 35925 89
imp 35918 35926
+ 476 391
= 2042 35928
imp 35929 89
all 35930
imp 35931 89
imp 35932 89
all 35933
imp 35934 89
imp 21488 35935
all 35936
spec 2230 17 5376
spec 35937 127 35938
spec 35927 5 35939
mp 2249 35940 5376
mp 35850 35906 35941
mp 2138 35942 5376
mp 2130 35842 35943
intro 35944
intro 35945
gen 35946
gen 35947
gen 35948
gen 35949
mp 2263 35812 35950
intro 35951
imp 4701 89
all 35953
= 1955 350
imp 35955 89
imp 836 35956
imp 35957 89
imp 35958 89
all 35959
imp 35960 89
imp 672 35961
imp 35962 89
imp 2166 35963
imp 35964 89
imp 35965 89
all 35966
imp 35967 89
spec 2174 17 5376
spec 35968 5 35969
+ 350 1381
= 2087 35971
imp 35972 89
all 35973
imp 35974 89
imp 35975 89
all 35976
imp 35977 89
spec 35976 1 5376
+ 5 70
+ 127 18425
= 35980 35981
spec 2222 0 5376
= 2042 1
+ 163 17
= 35985 1
* 127 0
+ 142 35987
= 1 35988
= 35988 1
= 35988 143
refl 35981
law 35992
subst 35991 18425 0 22698 35993
subst 35990 20235 127 20241 35994
subst 35989 35981 127 35995 35993
= 5 127
imp 1337 35997
+ 391 17
= 35999 142
imp 36000 89
all 36001
imp 36002 89
imp 36003 89
imp 1142 36004
imp 36005 89
imp 906 36006
imp 36007 89
imp 35998 36008
imp 36009 89
imp 18557 89
imp 21518 4461
imp 36011 36012
spec 21547 1 21576
spec 36013 5 36014
mp 4701 36015 5376
mp 36010 36016 5376
subst 35986 127 35981 35996 36017
+ 1761 5
= 1 35985
= 35985 42
refl 1989
law 36022
subst 36021 70 1761 30536 36023
subst 36020 1989 36019 36024 36023
+ 5 1761
spec 16160 1761 16161
= 2042 25
refl 35980
law 36029
subst 36028 70 1761 30536 36030
subst 35984 36026 36019 36027 36031
subst 35984 36019 1989 36025 36032
subst 35984 1989 35981 36018 36033
mp 35982 35983 36034
intro 36035
mp 2224 35979 36036
intro 36037
mp 35978 5376 36038
intro 36039
gen 36040
mp 35954 35970 36041
intro 36042
dne 36043
intro 36044
gen 36045
gen 36046
gen 36047
mp 2231 35952 36048
intro 36049
imp 21518 2153
imp 21505 36051
imp 785 36052
imp 21544 2194
imp 21531 36054
imp 4563 36055
all 36056
imp 21570 20482
imp 21558 36058
imp 906 36059
all 36060
all 36061
spec 2212 127 5376
spec 36062 17 36063
spec 36057 5 36064
spec 36053 1 36065
mp 906 36066 18546
mp 2160 36067 5376
mp 1982 36068 5376
mp 1958 36069 21349
intro 36070
dne 36071
mp 1956 5376 36072
intro 36073
mp 1970 5376 5376
intro 36075
intro 36076
mp 1981 5376 36077
intro 36078
dne 36079
mp 1337 36080 5376
spec 3 1 5376
= 774 1
spec 49 5 5376
= 774 1761
subst 36085 17 0 5376 28067
subst 36083 16119 0 36084 36086
subst 21214 69 0 36087 21216
subst 21197 2 1 36082 36088
subst 21197 1 127 36081 36089
mp 1956 5376 36090
intro 36091
mp 1380 36074 36092
intro 36093
dne 36094
intro 36095
intro 36096
gen 36097
gen 36098
gen 36099
gen 36100
mp 2219 36050 36101
intro 36102
mp 906 18534 5376
= 858 142
imp 36105 89
imp 2237 36106
imp 36107 89
= 2238 350
imp 36109 89
all 36110
imp 36111 89
imp 36112 89
imp 2237 36113
imp 36114 89
imp 2179 36110
imp 36116 89
= 4750 476
imp 36118 89
imp 4749 36119
imp 36120 89
imp 2232 89
imp 16156 36122
+ 2054 1
= 36124 476
imp 36125 89
imp 4749 36126
imp 36127 89
imp 28266 2196
imp 36129 89
imp 36128 36130
imp 18593 36131
spec 18622 1 18678
spec 36132 17 36133
mp 18584 36134 5376
mp 36117 36135 5376
mp 2232 5376 5376
intro 36137
intro 36138
mp 36123 36136 36139
intro 36140
dne 36141
subst 36121 5 17 36142 5376
intro 36143
mp 2179 5376 5376
mp 36109 36145 5376
intro 36146
mp 36117 36144 36147
mp 2185 5376 36148
intro 36149
gen 36150
mp 36111 5376 36151
intro 36152
dne 36153
intro 36154
mp 36112 5376 5376
intro 36156
intro 36157
mp 36114 5376 36158
intro 36159
dne 36160
mp 36112 36155 36161
intro 36162
mp 2237 5376 5376
intro 36164
intro 36165
mp 36114 5376 36166
intro 36167
dne 36168
mp 2237 36163 36169
intro 36170
imp 287 35708
imp 785 36115
imp 36173 89
imp 36172 36174
mp 36173 5376 5376
intro 36176
intro 36177
mp 36175 5376 36178
intro 36179
dne 36180
mp 785 36181 5376
mp 36115 36171 36182
intro 36183
mp 2150 36184 18719
intro 36185
mp 2148 36186 18727
intro 36187
mp 2153 36188 5376
mp 36108 5376 36189
intro 36190
gen 36191
mp 2155 36104 36192
intro 36193
dne 36194
intro 36195
intro 36196
intro 36197
gen 36198
gen 36199
gen 36200
gen 36201
mp 2213 36103 36202
intro 36203
imp 4601 676
imp 32539 36205
spec 13702 183 13703
spec 36206 142 36207
spec 13718 17 13719
mp 18540 36209 18166
mp 29826 36208 36210
intro 36145
intro 36212
mp 2184 5376 36213
intro 36214
dne 36215
mp 2179 36211 36216
mp 4563 23944 36217
= 142 17
imp 1921 89
imp 36219 36220
imp 36221 89
= 541 6
imp 36223 89
all 36224
imp 36225 89
* 208 142
+ 36227 127
= 36228 476
imp 36229 89
imp 36226 36230
imp 36231 89
* 208 17
+ 36233 5
= 36234 476
imp 36235 89
imp 188 36236
imp 36237 89
= 1740 127
imp 36239 89
all 36240
imp 36241 89
imp 4936 22862
imp 9345 36243
spec 229 142 5376
spec 36244 17 36245
= 349 183
imp 36247 89
all 36248
imp 36249 89
* 6 127
+ 36251 17
= 36252 304
+ 58 142
= 36254 304
imp 36255 789
imp 36253 36256
imp 36250 36257
= 541 348
imp 36259 89
all 36260
imp 36261 89
+ 483 127
= 36263 324
+ 2751 350
= 36265 324
imp 36266 219
imp 36264 36267
imp 36262 36268
all 36269
= 502 540
imp 36271 89
all 36272
imp 36273 89
+ 9278 142
= 36275 503
= 992 503
imp 36277 219
imp 36276 36278
imp 36274 36279
all 36280
all 36281
= 974 532
= 977 532
imp 36284 219
imp 36283 36285
imp 972 36286
all 36287
all 36288
all 36289
= 974 478
= 977 478
imp 36292 219
imp 36291 36293
imp 972 36294
all 36295
all 36296
all 36297
all 36298
spec 986 476 5376
spec 36299 1 36300
spec 36290 5 36301
spec 36282 127 36302
spec 36270 17 36303
spec 36258 142 36304
mp 188 36305 5376
mp 36235 36306 5376
mp 36229 36307 5376
mp 36242 36246 36308
= 502 183
imp 36310 89
all 36311
imp 36312 89
* 6 350
+ 36314 142
= 36315 304
+ 58 17
= 36317 304
imp 36318 4936
imp 36316 36319
imp 36313 36320
= 4937 348
imp 36322 89
all 36323
imp 36324 89
+ 483 350
= 36326 324
+ 2751 127
= 36328 324
imp 36329 219
imp 36327 36330
imp 36325 36331
all 36332
= 2781 540
imp 36334 89
all 36335
imp 36336 89
+ 9278 476
= 36338 503
imp 36339 36278
imp 36337 36340
all 36341
all 36342
spec 36290 127 36301
spec 36343 5 36344
spec 36333 142 36345
spec 36321 17 36346
mp 36226 36347 5376
mp 36229 36348 5376
mp 36235 36349 5376
mp 17970 36309 36350
mp 36219 5376 36351
+ 36227 5
= 36228 36353
= 14382 42
imp 36355 36219
spec 32185 5 32186
spec 36356 36227 36357
= 36315 1
= 36252 36317
subst 3613 142 17 36351 7708
refl 36234
law 36362
subst 36360 17 142 36361 36363
= 1 36252
subst 36365 36234 476 5376 36363
subst 32108 36234 36353 36364 36366
subst 36359 476 36353 36367 5376
mp 36354 36358 36368
mp 1921 36352 36369
intro 36370
intro 36371
mp 36235 5376 5376
intro 36373
intro 36374
mp 36237 5376 36375
intro 36376
dne 36377
mp 36235 36372 36378
intro 36379
mp 188 5376 5376
intro 36381
intro 36382
mp 36237 5376 36383
intro 36384
dne 36385
mp 188 36380 36386
intro 36387
+ 1495 17
= 36389 304
imp 36390 89
imp 11750 36391
imp 36392 89
subst 36393 350 208 5376 5376
mp 36238 36388 36394
intro 36395
mp 36229 5376 5376
intro 36397
intro 36398
mp 36231 5376 36399
intro 36400
dne 36401
mp 36229 36396 36402
intro 36403
mp 36226 5376 5376
intro 36405
intro 36406
mp 36231 5376 36407
intro 36408
dne 36409
mp 36226 36404 36410
intro 36411
+ 19617 142
= 36413 304
imp 36414 89
imp 19227 36415
imp 36416 89
subst 36417 350 208 5376 5376
mp 36232 36412 36418
mp 36222 5376 36419
intro 36420
gen 36421
mp 23943 36218 36422
intro 36423
dne 36424
intro 36425
intro 36426
gen 36427
gen 36428
gen 36429
gen 36430
gen 36431
gen 36432
mp 2206 36204 36433
intro 36434
= 1955 142
imp 36436 89
imp 836 36437
imp 36438 89
imp 36439 89
all 36440
imp 36441 89
imp 36442 89
all 36443
imp 36444 89
imp 676 36445
spec 1967 5 5376
spec 36446 1 36447
mp 676 36448 28114
imp 35954 89
imp 21064 89
all 36451
imp 36452 89
spec 36451 5 5376
imp 2153 21505
imp 2194 21531
all 36456
imp 20482 21558
all 36458
all 36459
spec 2164 127 5376
spec 36460 17 36461
spec 36457 5 36462
spec 36455 1 36463
mp 1959 36464 5376
mp 2160 36454 36465
intro 36466
mp 36453 5376 36467
intro 36468
gen 36469
mp 1961 5376 36470
intro 36471
dne 36472
mp 36450 5376 36473
intro 36474
gen 36475
mp 1964 36449 36476
intro 36477
dne 36478
mp 2173 5376 36479
intro 36480
+ 18497 1
= 36482 17
imp 36483 89
imp 425 36484
imp 36485 89
imp 36486 89
all 36487
imp 36488 89
imp 676 36489
imp 36490 89
imp 3189 36491
imp 36492 89
spec 2171 0 5376
dne 28075
intro 36495
mp 36490 29644 36496
intro 36497
mp 36493 36494 36498
intro 36499
mp 2173 5376 36500
intro 36501
mp 207 36481 36502
intro 36503
dne 36504
gen 36505
gen 36506
mp 2175 36435 36507
intro 36508
imp 201 676
imp 3339 36510
spec 13702 208 13703
spec 36511 17 36512
spec 13718 1 13719
mp 112 36514 5464
mp 667 36513 36515
mp 836 36516 21360
mp 906 31599 36517
mp 18535 36518 17956
intro 36519
dne 36520
intro 36521
mp 1338 5376 36522
spec 2154 1 5376
mp 1959 36524 5376
intro 36525
intro 36526
mp 2157 36523 36527
intro 36528
intro 36529
gen 36530
gen 36531
gen 36532
gen 36533
mp 2165 36509 36534
intro 36535
+ 127 69
+ 0 70
= 36537 36538
imp 36539 89
all 36540
imp 36541 89
imp 36542 89
all 36543
imp 36544 89
spec 2052 1 5376
spec 2051 5 36546
+ 142 69
= 36548 36538
imp 36549 89
all 36550
imp 36551 89
imp 36552 89
all 36553
imp 36554 89
+ 142 70
= 36537 36556
imp 36557 89
all 36558
imp 36559 89
imp 36560 89
all 36561
imp 36562 89
+ 142 163
+ 350 391
= 36564 36565
imp 36566 89
all 36567
imp 36568 89
imp 36569 89
all 36570
imp 36571 89
+ 350 163
+ 17 391
= 36573 36574
imp 36575 89
all 36576
imp 36577 89
imp 36578 89
all 36579
imp 36580 89
= 36564 36574
imp 36582 89
all 36583
imp 36584 89
imp 36585 89
all 36586
imp 36587 89
imp 36581 36588
imp 36572 36589
+ 350 2086
= 36591 2097
imp 36592 89
all 36593
imp 36594 89
imp 36595 89
all 36596
imp 36597 89
= 36591 2088
imp 36599 89
all 36600
imp 36601 89
imp 36602 89
all 36603
imp 36604 89
imp 2095 36605
imp 36598 36606
all 36607
spec 2084 1 5376
spec 2083 5 36609
spec 36608 17 36610
spec 36590 0 36611
+ 127 70
= 36548 36613
imp 36614 89
all 36615
imp 36616 89
imp 36617 89
all 36618
imp 36619 89
= 2042 36565
imp 36621 89
all 36622
imp 36623 89
imp 36624 89
all 36625
imp 36626 89
imp 36581 36627
spec 2107 1 5376
spec 2106 17 36629
spec 36628 5 36630
= 70 350
imp 36632 89
all 36633
imp 36634 89
+ 350 17243
+ 17 1865
= 36636 36637
imp 36638 89
all 36639
imp 36640 89
imp 36641 89
all 36642
imp 36643 89
imp 36644 36581
imp 36635 36645
= 391 476
imp 36647 89
all 36648
imp 36649 89
+ 127 4520
+ 17 2451
= 36651 36652
imp 36653 89
all 36654
imp 36655 89
imp 36656 89
all 36657
imp 36658 89
imp 36659 2095
imp 36650 36660
all 36661
spec 2117 1 5376
spec 2116 127 36663
spec 36662 17 36664
spec 36646 5 36665
mp 2127 5376 5376
intro 36667
intro 36668
mp 2129 5376 36669
intro 36670
dne 36671
mp 910 5376 5376
intro 36673
intro 36674
mp 2126 36672 36675
intro 36676
dne 36677
mp 910 36666 36678
mp 2063 36679 5376
mp 36620 36631 36680
mp 36563 36612 36681
spec 2120 1 5376
spec 2119 17 36683
mp 273 5376 5376
intro 36685
intro 36686
mp 2129 5376 36687
intro 36688
dne 36689
mp 273 36684 36690
mp 36555 36682 36691
mp 36545 36547 36692
mp 255 5376 36693
mp 910 5376 36678
imp 2288 273
imp 793 36696
all 36697
imp 36698 89
imp 36635 36699
imp 36700 89
imp 36701 89
imp 35156 36702
mp 36701 5376 5376
intro 36704
intro 36705
mp 36703 5376 36706
intro 36707
dne 36708
mp 36698 5376 5376
intro 36710
intro 36711
mp 36700 36709 36712
intro 36713
dne 36714
spec 36697 1 36715
+ 350 69
= 36717 36538
imp 36718 89
all 36719
imp 36720 89
imp 36721 89
all 36722
imp 36723 89
spec 2051 127 36546
= 36717 36556
imp 36726 89
all 36727
imp 36728 89
imp 36729 89
all 36730
imp 36731 89
+ 476 163
= 36733 36565
imp 36734 89
all 36735
imp 36736 89
imp 36737 89
all 36738
imp 36739 89
= 36733 36574
imp 36741 89
all 36742
imp 36743 89
imp 36744 89
all 36745
imp 36746 89
imp 36581 36747
imp 36740 36748
+ 304 2086
= 36750 2097
imp 36751 89
all 36752
imp 36753 89
imp 36754 89
all 36755
imp 36756 89
= 36750 2088
imp 36758 89
all 36759
imp 36760 89
imp 36761 89
all 36762
imp 36763 89
imp 2095 36764
imp 36757 36765
all 36766
spec 2083 127 36609
spec 36767 17 36768
spec 36749 0 36769
+ 350 70
= 36548 36771
imp 36772 89
all 36773
imp 36774 89
imp 36775 89
all 36776
imp 36777 89
spec 36628 127 36630
= 70 476
imp 36780 89
all 36781
imp 36782 89
= 35862 36652
imp 36784 89
all 36785
imp 36786 89
imp 36787 89
all 36788
imp 36789 89
imp 36790 36581
imp 36783 36791
= 391 304
imp 36793 89
all 36794
imp 36795 89
+ 127 17680
+ 17 5404
= 36797 36798
imp 36799 89
all 36800
imp 36801 89
imp 36802 89
all 36803
imp 36804 89
imp 36805 2095
imp 36796 36806
all 36807
spec 2116 142 36663
spec 36808 17 36809
spec 36792 127 36810
mp 793 36811 5376
+ 142 1865
= 36636 36813
imp 36814 89
all 36815
imp 36816 89
imp 36817 89
all 36818
imp 36819 89
+ 476 4520
= 36821 36652
imp 36822 89
all 36823
imp 36824 89
imp 36825 89
all 36826
imp 36827 89
+ 17 4520
+ 476 2451
= 36829 36830
imp 36831 89
all 36832
imp 36833 89
imp 36834 89
all 36835
imp 36836 89
imp 36828 36837
+ 17 17680
= 36839 35883
imp 36840 89
all 36841
imp 36842 89
imp 36843 89
all 36844
imp 36845 89
imp 36805 36846
all 36847
spec 2107 142 5376
spec 36848 127 36849
spec 36838 17 36850
mp 36820 36851 5376
mp 35859 36812 36852
mp 36778 36779 36853
mp 36732 36770 36854
mp 273 36684 5376
mp 36555 36855 36856
mp 36724 36725 36857
mp 910 36716 36858
mp 793 36859 5376
intro 36860
intro 36861
gen 36862
mp 2132 36695 36863
intro 36864
mp 2135 36694 36865
intro 36866
intro 36867
intro 36868
gen 36869
gen 36870
gen 36871
gen 36872
mp 2144 36536 36873
intro 36874
+ 0 1381
= 2087 36876
imp 36877 89
all 36878
imp 36879 89
imp 36880 89
all 36881
imp 36882 89
+ 17 35987
= 36884 2043
imp 36885 89
all 36886
imp 36887 89
spec 36881 0 5376
+ 5 18425
= 36890 36538
spec 36886 1 5376
= 36884 1
+ 0 163
= 1 36894
= 36894 1
+ 0 1761
spec 3 1761 5376
= 36894 2
refl 36538
law 36900
subst 36899 70 1761 30536 36901
subst 36896 36897 1761 36898 36902
subst 36895 36538 1761 36903 36901
subst 28117 1761 36538 36904 30536
subst 2195 70 36538 36905 28130
= 36884 25
refl 36890
law 36908
subst 36907 18425 0 22698 36909
subst 36893 20025 5 20813 36910
subst 36893 5 36538 36906 36911
mp 36891 36892 36912
intro 36913
mp 36888 36889 36914
intro 36915
mp 36883 5376 36916
intro 36917
gen 36918
mp 1418 5376 36919
intro 36920
dne 36921
intro 36922
gen 36923
gen 36924
mp 2121 36875 36925
intro 36926
+ 127 1865
= 35851 36928
imp 36929 89
all 36930
imp 36931 89
imp 36932 89
all 36933
imp 36934 89
+ 142 2451
= 35862 36936
imp 36937 89
all 36938
imp 36939 89
imp 36940 89
all 36941
imp 36942 89
+ 476 17680
+ 350 5404
= 36944 36945
imp 36946 89
all 36947
imp 36948 89
imp 36949 89
all 36950
imp 36951 89
* 304 774
+ 350 36953
= 36954 36936
imp 36955 89
all 36956
imp 36957 89
spec 36950 69 5376
* 476 69
+ 142 36960
* 476 70
+ 127 36962
= 36961 36963
spec 36956 70 5376
= 36954 1
* 20591 5
+ 142 36967
* 4492 17
+ 350 36969
= 36970 1
+ 350 20591
= 36972 1
= 35851 1
+ 127 35357
* 4492 5
+ 142 36976
= 36977 1
* 1 20509
+ 36979 127
* 304 163
+ 142 36981
= 1 36982
= 36982 1
+ 127 36979
spec 20230 36979 20231
= 36982 143
= 36981 1
* 476 1761
* 304 3204
= 36990 1
* 1 20591
* 5 4492
= 36993 59
refl 36992
law 36995
subst 36994 20591 20509 20601 36996
* 25970 17
* 1268 1
* 5 2451
= 36999 37000
spec 85 476 26630
spec 37001 17 37002
* 1865 17
* 4520 127
= 37005 1495
spec 20599 1 20600
refl 37004
law 37008
subst 37006 1865 25970 37007 37009
= 1 37005
* 4520 1
* 304 59
= 37012 37013
* 17680 1
* 324 59
= 37015 37016
all 37017
spec 86 476 5376
spec 37018 1 37019
spec 37014 17 37020
subst 37011 37004 36989 37021 37009
subst 36991 37004 36998 37010 37022
subst 36991 36998 36992 37003 37023
subst 36991 36992 36979 36997 37024
= 36981 2451
refl 36962
law 37027
subst 37026 70 1761 30536 37028
subst 36988 36989 36979 37025 37029
refl 36963
law 37031
subst 36987 36962 36979 37030 37032
subst 36984 36985 36980 36986 37033
subst 36983 36963 36980 37034 37032
= 36977 143
= 36976 1
* 20509 1
* 20525 5
= 37039 1
* 17 25970
* 127 1268
= 37042 1
* 1761 476
spec 35504 476 35505
* 70 476
* 163 304
= 37047 20598
refl 37046
law 37049
subst 37048 70 1761 30536 37050
= 1 37047
spec 26645 476 35514
subst 37052 37046 37041 37053 37050
subst 37043 37046 37044 37051 37054
subst 37043 37044 36979 37045 37055
* 17 1865
* 127 4520
= 37058 391
refl 37057
law 37060
subst 37059 1865 25970 37007 37061
* 20525 1
* 127 2451
= 37063 37064
spec 31556 476 31557
spec 37065 1 37066
subst 37040 37057 37041 37062 37067
subst 37040 37041 36979 37056 37068
= 36976 64
refl 35357
law 37071
subst 37070 20591 20509 20601 37072
subst 37037 37038 36979 37069 37073
refl 36975
law 37075
subst 37036 35357 36979 37074 37076
subst 36978 36985 36980 36986 37077
subst 36978 36980 36963 37035 37078
+ 142 64
= 35851 37080
= 1 4492
refl 20591
law 37083
subst 37082 20591 350 5376 37084
refl 2056
law 37086
subst 37081 350 20591 37085 37087
subst 36974 36975 36963 37079 37088
subst 36973 2056 36963 37089 5376
+ 350 1761
= 36970 37091
refl 36968
law 37093
subst 37092 20591 350 5376 37094
subst 36971 2055 36963 37090 37095
* 5 20509
+ 37097 142
= 1 36970
+ 142 37097
spec 14840 37097 14841
= 36970 1740
= 36969 1
* 20509 5
* 20525 17
= 37105 1
* 17 1425
* 127 19602
= 37108 1
* 3383 476
spec 31530 476 31531
* 69 476
* 774 304
= 37113 20598
refl 37112
law 37115
subst 37114 69 3383 21203 37116
= 1 37113
spec 31552 476 31558
subst 37118 37112 37107 37119 37116
subst 37109 37112 37110 37117 37120
subst 37109 37110 37097 37111 37121
* 17 17243
* 127 4506
= 37124 391
refl 37123
law 37126
subst 37125 17243 1425 20607 37127
spec 37065 5 37066
subst 37106 37123 37107 37128 37129
subst 37106 37107 37097 37122 37130
= 36969 1761
refl 36967
law 37133
subst 37132 20591 20509 20601 37134
subst 37103 37104 37097 37131 37135
subst 37102 36967 37097 37136 37094
subst 36971 37100 37098 37101 37137
subst 37099 36968 37098 37138 37094
= 36954 1740
= 36953 1
* 476 3383
* 304 2308
= 37143 1
* 5 20591
* 17 4492
= 37146 70
refl 37145
law 37148
subst 37147 20591 20509 20601 37149
* 1425 17
* 19602 1
* 17 2451
= 37152 37153
spec 26646 476 26647
spec 37154 17 37155
* 17243 17
* 4506 127
= 37158 1495
refl 37157
law 37160
subst 37159 17243 1425 20607 37161
= 1 37158
* 4506 1
* 304 70
= 37164 37165
spec 37018 5 37019
spec 37166 17 37167
subst 37163 37157 37142 37168 37161
subst 37144 37157 37151 37162 37169
subst 37144 37151 37145 37156 37170
subst 37144 37145 37097 37150 37171
= 36953 2451
refl 36960
law 37174
subst 37173 69 3383 21203 37175
subst 37141 37142 37097 37172 37176
refl 36961
law 37178
subst 37140 36960 37097 37177 37179
subst 36966 37100 37098 37101 37180
subst 36966 37098 36968 37139 37181
subst 36966 36968 36963 37096 37182
mp 36964 36965 37183
intro 37184
mp 36958 36959 37185
intro 37186
mp 36952 5376 37187
intro 37188
gen 37189
mp 2059 5376 37190
intro 37191
dne 37192
mp 36943 5376 37193
intro 37194
gen 37195
mp 2062 5376 37196
intro 37197
dne 37198
mp 36935 5376 37199
intro 37200
gen 37201
mp 2111 5376 37202
intro 37203
dne 37204
intro 37205
intro 37206
gen 37207
gen 37208
gen 37209
gen 37210
mp 2118 36927 37211
intro 37212
spec 35857 1 5376
= 2088 2087
spec 35845 5 5376
+ 142 21033
= 1 37217
refl 2087
law 37219
subst 37218 2087 2088 5376 37220
mp 37215 37216 37221
intro 37222
mp 35847 37214 37223
intro 37224
mp 35859 5376 37225
intro 37226
gen 37227
mp 2091 5376 37228
intro 37229
dne 37230
mp 35850 5376 37231
intro 37232
gen 37233
mp 2094 5376 37234
intro 37235
dne 37236
intro 37237
gen 37238
gen 37239
gen 37240
mp 2108 37213 37241
intro 37242
= 36636 36928
imp 37244 89
all 37245
imp 37246 89
imp 37247 89
all 37248
imp 37249 89
= 36821 36936
imp 37251 89
all 37252
imp 37253 89
imp 37254 89
all 37255
imp 37256 89
+ 304 17680
= 37258 36945
imp 37259 89
all 37260
imp 37261 89
imp 37262 89
all 37263
imp 37264 89
+ 324 20923
+ 476 21680
= 37266 37267
imp 37268 89
all 37269
imp 37270 89
imp 37271 89
all 37272
imp 37273 89
* 324 148
+ 304 37275
= 37276 36945
imp 37277 89
all 37278
imp 37279 89
spec 37272 150 5376
* 304 150
+ 476 37282
+ 142 20612
= 37283 37284
spec 37278 25 5376
= 37276 1
+ 476 4492
+ 37288 4520
* 324 142
+ 304 37290
+ 37291 17667
= 37292 1
+ 350 4506
+ 37294 4520
+ 476 17257
+ 37296 17667
= 37297 1
+ 35862 4506
+ 476 17667
+ 37300 17257
= 37301 1
+ 36936 4506
+ 350 17680
+ 37304 17257
= 37305 1
+ 19602 142
+ 20598 37307
* 324 150
+ 350 37309
= 1 37310
= 37310 1
+ 20598 19602
+ 142 37313
+ 325 19629
+ 350 37315
= 37316 1
+ 142 19602
+ 20598 37318
+ 350 19629
+ 325 37320
+ 325 1
= 37321 37322
spec 14840 19602 14841
refl 37319
law 37325
subst 37323 37318 37307 37324 37326
+ 350 37322
+ 325 1740
= 37328 37329
spec 14852 20598 14853
spec 37330 19602 37331
subst 37317 37319 37308 37327 37332
= 37310 1740
= 37309 1
* 304 42
* 324 6262
= 37337 1
+ 2451 4506
+ 17680 17257
= 37340 1
+ 20598 4506
+ 325 17257
= 37343 37322
= 5404 26087
spec 66 304 5376
spec 37345 17 37346
refl 37342
law 37348
subst 37344 4506 19602 37347 37349
+ 1 17257
= 37340 37351
spec 37345 1 37346
refl 37339
law 37354
subst 37352 2451 20598 37353 37355
subst 37341 37342 37313 37350 37356
* 503 8
+ 20923 21680
= 37358 37359
all 37360
spec 74 304 5376
spec 37361 1 37362
spec 20617 17 37363
subst 37338 37339 37313 37357 37364
= 37309 5404
refl 20612
law 37367
subst 37366 25 42 15053 37368
subst 37335 37336 37313 37365 37369
refl 37284
law 37371
subst 37334 20612 37313 37370 37372
subst 37312 37314 37308 37333 37373
subst 37311 37284 37308 37374 37372
+ 20598 142
+ 37376 19602
+ 325 350
+ 37378 19629
= 37379 1
+ 37378 1
= 37381 37329
* 17 503
+ 37383 5
+ 37384 1
+ 37383 8
= 37385 37386
all 37387
spec 23 20598 5376
spec 37388 142 37389
spec 37382 19602 37390
subst 37380 37319 37308 37327 37391
+ 37376 4506
+ 37378 17257
= 37394 37381
refl 37393
law 37396
subst 37395 4506 19602 37347 37397
= 37305 37351
= 37304 1
+ 142 20598
spec 14840 20598 14841
= 37304 1740
refl 36936
law 37404
subst 37403 2451 20598 37353 37405
subst 37400 37401 37376 37402 37406
refl 37303
law 37408
subst 37399 36936 37376 37407 37409
subst 37306 37393 37377 37398 37410
subst 37306 37377 37308 37392 37411
subst 37306 37308 37284 37375 37412
= 37301 37351
refl 37299
law 37415
subst 37414 35862 36936 5376 37416
subst 37302 37303 37284 37413 37417
+ 19602 350
+ 1268 37419
= 1 37301
+ 1268 350
+ 37422 19602
* 17 324
+ 37424 476
+ 37425 19629
= 37426 1
+ 350 19602
+ 1268 37428
+ 476 19629
+ 37424 37430
+ 37424 1
= 37431 37432
spec 23424 19602 23425
refl 37429
law 37435
subst 37433 37428 37419 37434 37436
+ 37425 1
+ 37424 1815
= 37438 37439
+ 19784 5
+ 37441 1
+ 19784 8
= 37442 37443
all 37444
spec 23 1268 5376
spec 37445 350 37446
spec 37440 19602 37447
subst 37427 37429 37420 37437 37448
+ 37422 4506
+ 37425 17257
= 37451 37438
refl 37450
law 37453
subst 37452 4506 19602 37347 37454
= 37300 1
+ 350 1268
spec 23424 1268 23425
= 37300 1815
spec 37345 5 37346
refl 35862
law 37461
subst 37459 4520 1268 37460 37462
subst 37456 37457 37422 37458 37463
subst 37414 35862 37422 37464 37416
subst 37302 37450 37423 37455 37465
subst 37302 37423 37420 37449 37466
subst 37421 37299 37420 37467 37416
+ 37419 1268
+ 19629 476
+ 37470 37424
= 37471 1
+ 19602 37422
+ 19629 37432
+ 19629 1
+ 37424 37475
= 37474 37476
+ 19667 8
+ 19667 1
+ 5 37479
= 37478 37480
all 37481
spec 34 19602 5376
spec 37482 1268 37483
spec 37477 350 37484
+ 19602 37457
+ 476 37424
+ 19629 37487
= 37488 37475
refl 37486
law 37490
subst 37489 37457 37422 37458 37491
+ 37470 1
+ 19629 1815
= 37493 37494
+ 19667 5
+ 37496 1
= 37497 37478
all 37498
spec 23 19602 5376
spec 37499 350 37500
spec 37495 1268 37501
subst 37472 37486 37473 37492 37502
subst 37472 37473 37420 37485 37503
+ 37419 4520
+ 37470 17667
= 37506 37493
refl 37505
law 37508
subst 37507 4520 1268 37460 37509
+ 1 17667
= 37297 37511
= 37296 1
= 37296 1815
refl 37294
law 37515
subst 37514 4506 19602 37347 37516
subst 37513 37428 37419 37434 37517
refl 37295
law 37519
subst 37512 37294 37419 37518 37520
subst 37298 37505 37469 37510 37521
subst 37298 37469 37420 37504 37522
subst 37298 37420 37299 37468 37523
subst 37298 37299 37284 37418 37524
= 37292 37511
refl 37289
law 37527
subst 37526 37288 37294 5376 37528
subst 37293 37295 37284 37525 37529
+ 20525 476
+ 1268 37531
= 1 37292
+ 37531 1268
+ 20749 304
+ 37535 37424
= 37536 1
+ 1268 476
+ 20525 37538
+ 20749 37432
+ 37424 20751
= 37540 37541
* 350 503
+ 37543 8
+ 37543 1
+ 5 37545
= 37544 37546
all 37547
spec 34 20525 5376
spec 37548 1268 37549
spec 37542 476 37550
+ 476 1268
+ 20525 37552
+ 304 37424
+ 20749 37554
= 37555 20751
spec 13526 1268 13527
refl 37553
law 37558
subst 37556 37552 37538 37557 37559
+ 37535 1
+ 20749 2406
= 37561 37562
+ 37543 5
+ 37564 1
= 37565 37544
all 37566
spec 23 20525 5376
spec 37567 476 37568
spec 37563 1268 37569
subst 37537 37553 37539 37560 37570
subst 37537 37539 37532 37551 37571
+ 37531 4520
+ 37535 17667
= 37574 37561
refl 37573
law 37576
subst 37575 4520 1268 37460 37577
= 37291 1
+ 476 20525
spec 13526 20525 13527
= 37291 2406
spec 37345 127 37346
refl 37288
law 37584
subst 37582 4492 20525 37583 37585
subst 37579 37580 37531 37581 37586
subst 37526 37288 37531 37587 37528
subst 37293 37573 37534 37578 37588
subst 37293 37534 37532 37572 37589
subst 37533 37289 37532 37590 37528
+ 1268 20525
+ 476 37592
+ 37424 20749
+ 304 37594
= 37595 1
+ 1268 37580
+ 304 20749
+ 37424 37598
= 37599 37432
refl 37597
law 37601
subst 37600 37580 37531 37581 37602
+ 304 37432
+ 37424 2406
= 37604 37605
spec 20542 1268 20543
spec 37606 20525 37607
subst 37596 37597 37532 37603 37608
= 37276 2406
= 37275 1
* 304 6262
* 324 14147
= 37613 1
+ 4520 4492
+ 17667 37290
= 37616 1
+ 1268 4492
+ 37424 37290
= 37619 37432
refl 37618
law 37621
subst 37620 4492 20525 37583 37622
+ 1 37290
= 37616 37624
refl 37615
law 37626
subst 37625 4520 1268 37460 37627
subst 37617 37618 37592 37623 37628
* 324 25
+ 17667 5404
= 37630 37631
spec 37361 5 37362
spec 37632 127 37633
subst 37614 37615 37592 37629 37634
= 37275 5404
spec 20230 5 20231
refl 37282
law 37638
subst 37636 150 6262 37637 37639
subst 37611 37612 37592 37635 37640
refl 37283
law 37642
subst 37610 37282 37592 37641 37643
subst 37287 37593 37532 37609 37644
subst 37287 37532 37289 37591 37645
subst 37287 37289 37284 37530 37646
mp 37285 37286 37647
intro 37648
mp 37280 37281 37649
intro 37650
mp 37274 5376 37651
intro 37652
gen 37653
mp 36939 5376 37654
intro 37655
dne 37656
mp 37265 5376 37657
intro 37658
gen 37659
mp 36942 5376 37660
intro 37661
dne 37662
mp 37257 5376 37663
intro 37664
gen 37665
mp 2059 5376 37666
intro 37667
dne 37668
mp 37250 5376 37669
intro 37670
gen 37671
mp 2062 5376 37672
intro 37673
dne 37674
intro 37675
intro 37676
gen 37677
gen 37678
gen 37679
gen 37680
mp 2085 37243 37681
intro 37682
+ 127 161
= 1381 37684
imp 37685 89
all 37686
imp 37687 89
= 1381 161
imp 37689 89
all 37690
imp 37691 89
= 1679 14877
imp 37693 89
all 37694
imp 37695 89
= 1679 142
imp 37697 89
all 37698
imp 37699 89
imp 37696 37700
imp 1683 37701
= 1865 18
imp 37703 89
all 37704
imp 37705 89
imp 37706 29350
imp 1908 37707
all 37708
spec 2040 127 5376
spec 37709 17 37710
spec 37702 163 37711
= 163 163
spec 37690 5 5376
refl 163
law 37715
mp 37713 37714 37716
intro 37717
mp 37692 37712 37718
= 391 2042
spec 37686 1 5376
= 2086 1
= 1 37684
refl 2042
law 37724
subst 37723 2042 2043 5376 37725
+ 0 2086
= 1 37727
= 37727 1
+ 0 1495
spec 3 1495 5376
= 37727 2
refl 2043
law 37733
subst 37732 391 1495 34586 37734
subst 37729 37730 1495 37731 37735
subst 37728 2043 1495 37736 37734
subst 37722 1495 2043 37737 34586
subst 37722 2043 2042 37726 37738
mp 37720 37721 37739
intro 37740
mp 37688 37719 37741
mp 2112 5376 37742
intro 37743
gen 37744
mp 2046 5376 37745
intro 37746
dne 37747
mp 688 5376 37748
intro 37749
gen 37750
mp 2049 5376 37751
intro 37752
dne 37753
intro 37754
gen 37755
gen 37756
mp 2053 37683 37757
intro 37758
= 391 6272
imp 37760 89
all 37761
imp 37762 89
= 1381 17
imp 37764 89
all 37765
imp 37766 89
= 1381 18
imp 37768 89
all 37769
imp 37770 89
imp 37771 1385
imp 37767 37772
spec 28060 1 28061
spec 37773 5 37774
mp 395 37775 5376
subst 1385 8 13 23446 5376
mp 37763 37776 37777
intro 37778
intro 37779
gen 37780
gen 37781
gen 37782
mp 2041 37759 37783
intro 37784
= 1381 2505
imp 37786 89
all 37787
= 1679 127
imp 37789 89
all 37790
imp 37791 89
+ 6225 1
= 37793 142
imp 37794 89
all 37795
imp 37796 89
spec 102 142 5376
subst 1908 0 17 17956 37798
intro 37799
spec 1943 17 5376
+ 14721 1
+ 0 142
= 37802 37803
imp 37804 89
all 37805
imp 37806 89
+ 0 5
= 14878 37808
imp 37809 89
all 37810
imp 37811 89
= 143 0
imp 37813 89
all 37814
imp 37815 89
imp 37812 37816
= 14863 18
imp 37818 89
all 37819
imp 37820 89
imp 37821 19421
all 37822
spec 181 17 5376
spec 37823 0 37824
spec 37817 127 37825
= 37793 37803
imp 37827 89
all 37828
imp 37829 89
= 37802 6225
imp 37831 89
all 37832
imp 37833 89
= 14860 4480
imp 37835 89
all 37836
imp 37837 89
+ 4480 1
= 37839 5
imp 37840 89
all 37841
imp 37842 89
= 14860 5
imp 37844 89
all 37845
imp 37846 89
imp 37843 37847
imp 37838 37848
+ 0 127
+ 12097 1
= 37851 17
imp 37852 89
all 37853
imp 37854 89
= 37851 5
imp 37856 89
all 37857
imp 37858 89
imp 123 37859
imp 37855 37860
all 37861
spec 140 6274 5376
spec 37862 2505 37863
spec 37849 37850 37864
= 6274 2505
= 14721 1
imp 37867 37847
spec 125 6274 5376
spec 37868 2505 37869
spec 20230 17 20231
refl 2505
law 37872
subst 33524 2505 6274 37871 37873
mp 37866 37870 37874
mp 37834 37865 37875
= 143 37803
imp 37877 89
all 37878
imp 37879 89
= 37839 350
imp 37881 89
all 37882
imp 37883 89
imp 5754 37843
imp 37884 37885
+ 2913 1
= 37887 17
imp 37888 89
all 37889
imp 37890 89
= 37887 5
imp 37892 89
all 37893
imp 37894 89
imp 123 37895
imp 37891 37896
all 37897
spec 140 2505 5376
spec 37898 127 37899
spec 37886 37850 37900
mp 37797 37901 5376
= 127 37850
spec 19398 37850 19399
= 1 37803
spec 3 127 5376
refl 37850
law 37907
subst 37905 37850 127 37906 37908
mp 37903 37904 37909
mp 37880 37902 37910
mp 37830 37876 37911
mp 37807 37826 37912
mp 30664 37801 37913
mp 1337 37800 37914
intro 37915
= 36124 142
imp 37917 89
all 37918
imp 37919 89
= 37793 2054
imp 37921 89
all 37922
imp 37923 89
= 37839 20591
imp 37925 89
all 37926
imp 37927 89
= 21042 5
imp 37929 89
all 37930
imp 37931 89
imp 37932 37843
imp 37928 37933
spec 37898 1381 37899
spec 37934 127 37935
= 2505 1381
= 6225 1
imp 37938 37843
spec 125 2505 5376
spec 37939 1381 37940
= 1 2054
refl 1381
law 37943
subst 37942 1381 2505 5376 37944
mp 37937 37941 37945
mp 37924 37936 37946
= 21034 142
imp 37948 89
all 37949
imp 37950 89
= 36124 21033
imp 37952 89
all 37953
imp 37954 89
= 21042 34462
imp 37956 89
all 37957
imp 37958 89
+ 34462 1
= 37960 5
imp 37961 89
all 37962
imp 37963 89
imp 37964 37932
imp 37959 37965
= 4493 17
imp 37967 89
all 37968
imp 37969 89
= 4493 5
imp 37971 89
all 37972
imp 37973 89
imp 123 37974
imp 37970 37975
all 37976
spec 140 1381 5376
spec 37977 2086 37978
spec 37966 127 37979
= 1815 476
imp 37981 89
all 37982
imp 37983 89
= 21042 17243
imp 37985 89
all 37986
imp 37987 89
imp 123 37988
imp 37984 37989
= 4507 4520
imp 37991 89
all 37992
imp 37993 89
imp 123 37994
imp 13590 37995
all 37996
= 4762 127
imp 37998 89
all 37999
imp 38000 89
= 17668 163
imp 38002 89
all 38003
imp 38004 89
imp 123 38005
imp 38001 38006
all 38007
all 38008
spec 172 142 5376
spec 38009 142 38010
spec 37997 1 38011
spec 37990 5 38012
spec 107 142 5376
mp 17792 38013 38014
mp 219 38015 19990
mp 37955 37980 38016
= 2086 127
= 21033 1
imp 38019 37964
spec 125 2086 5376
spec 38020 127 38021
mp 38018 38022 5376
mp 37951 38017 38023
mp 37920 37947 38024
mp 37797 37916 38025
mp 37792 5376 38026
intro 38027
= 1865 142
imp 38029 89
all 38030
imp 38031 89
spec 38030 1 5376
= 35843 6225
+ 1 17243
= 38035 14382
= 17243 142
imp 38036 38037
= 20796 13
= 4506 5
imp 38039 38040
all 38041
spec 46 1679 5376
spec 38042 127 38043
spec 38038 142 38044
= 36636 1
+ 21033 1679
+ 34462 17243
= 38048 1
* 350 25
* 476 150
= 38051 1
= 38051 1865
refl 38050
law 38054
subst 38053 25 5 5376 38055
subst 38052 2054 6225 5376 38056
= 1 38051
* 476 128
+ 34462 1865
= 38059 38060
* 304 8
+ 4520 2451
= 38062 38063
all 38064
spec 74 350 5376
spec 38065 17 38066
spec 38061 1 38067
subst 38058 38050 38047 38068 38055
subst 38049 38050 6225 38057 38069
= 36636 38035
= 1 34462
refl 21033
law 38073
subst 38072 21033 142 5376 38074
refl 35843
law 38076
subst 38071 142 21033 38075 38077
subst 38046 38047 6225 38070 38078
mp 38034 38045 38079
mp 37789 38033 38080
intro 38081
mp 38032 5376 38082
intro 38083
gen 38084
mp 122 5376 38085
intro 38086
dne 38087
mp 37792 5376 38088
intro 38089
mp 215 38028 38090
intro 38091
dne 38092
mp 37792 5376 38093
intro 38094
gen 38095
mp 37788 5376 38096
intro 38097
dne 38098
mp 37767 5376 38099
intro 38100
gen 38101
mp 687 5376 38102
intro 38103
dne 38104
intro 38105
intro 38106
gen 38107
gen 38108
gen 38109
mp 2036 37785 38110
intro 38111
mp 2011 5376 5376
intro 38113
intro 38114
mp 2013 5376 38115
intro 38116
dne 38117
mp 255 5376 5376
intro 38119
intro 38120
mp 2010 38118 38121
intro 38122
dne 38123
mp 255 5376 38124
mp 2013 5376 36687
intro 38126
dne 38127
mp 273 5376 38128
imp 910 273
imp 793 38130
all 38131
imp 38132 89
imp 28157 38133
imp 38134 89
imp 38135 89
imp 35156 38136
mp 38135 5376 5376
intro 38138
intro 38139
mp 38137 5376 38140
intro 38141
dne 38142
mp 38132 5376 5376
intro 38144
intro 38145
mp 38134 38143 38146
intro 38147
dne 38148
spec 38131 1 38149
mp 910 38150 5376
mp 273 38151 5376
intro 38152
intro 38153
gen 38154
mp 2017 38129 38155
intro 38156
mp 2020 38125 38157
intro 38158
intro 38159
gen 38160
gen 38161
gen 38162
mp 2027 38112 38163
intro 38164
imp 21476 89
imp 21518 89
all 38167
imp 38168 89
spec 38167 1 5376
imp 2153 21518
imp 2194 21544
all 38172
imp 20482 21570
all 38174
all 38175
spec 1986 127 5376
spec 38176 17 38177
spec 38173 5 38178
spec 38171 1 38179
mp 1959 38180 5376
mp 1982 38170 38181
intro 38182
mp 38169 5376 38183
intro 38184
gen 38185
mp 1961 5376 38186
intro 38187
dne 38188
mp 38166 5376 38189
intro 38190
gen 38191
mp 1964 36449 38192
intro 38193
dne 38194
mp 2003 5376 38195
intro 38196
= 5 5
imp 206 38198
+ 59 17
= 38200 17
imp 38201 89
all 38202
imp 38203 89
imp 38204 89
imp 201 38205
imp 38206 89
imp 676 38207
imp 38208 89
imp 38199 38209
imp 38210 89
spec 2001 5 5376
intro 5462
mp 38199 5376 38213
mp 38208 38214 36496
intro 38215
mp 38211 38212 38216
intro 38217
mp 2003 5376 38218
intro 38219
mp 207 38197 38220
intro 38221
dne 38222
gen 38223
gen 38224
mp 2005 38165 38225
intro 38226
mp 1970 5376 36522
mp 836 5376 21360
spec 1973 5 5376
mp 1956 38230 21352
intro 38231
mp 1975 38229 38232
intro 38233
intro 38234
mp 1979 38228 38235
intro 38236
intro 38237
gen 38238
gen 38239
gen 38240
gen 38241
mp 1987 38227 38242
intro 38243
spec 763 1 5376
mp 676 38245 5376
imp 4697 89
all 38247
imp 38248 89
imp 35961 89
all 38250
imp 38251 89
+ 2751 5
= 38253 142
imp 38254 89
all 38255
imp 38256 89
imp 38257 89
imp 11548 38258
imp 38259 89
imp 38260 89
all 38261
spec 741 1 5376
spec 740 17 38263
+ 9278 1
= 38265 350
imp 38266 89
imp 35649 38267
imp 38268 89
imp 38269 89
all 38270
imp 38271 89
imp 38272 89
all 38273
imp 38274 89
= 7 351
imp 38276 89
all 38277
imp 38278 89
+ 973 1
= 38280 476
imp 38281 89
imp 38279 38282
imp 38283 89
imp 38284 89
all 38285
imp 38286 89
imp 38287 89
all 38288
imp 38289 89
spec 38288 1 5376
imp 991 38255
imp 38292 89
spec 38270 5 5376
mp 991 5376 5376
mp 38254 38295 5376
intro 38296
mp 38293 38294 38297
intro 38298
mp 38272 38291 38299
intro 38300
mp 38290 5376 38301
intro 38302
gen 38303
mp 38256 5376 38304
intro 38305
dne 38306
intro 38307
mp 38257 5376 5376
intro 38309
intro 38310
mp 38259 5376 38311
intro 38312
dne 38313
mp 38257 38308 38314
intro 38315
mp 11548 5376 5376
intro 38317
intro 38318
mp 38259 5376 38319
intro 38320
dne 38321
mp 11548 38316 38322
intro 38323
mp 38260 38324 5376
mp 38275 5376 38325
intro 38326
gen 38327
mp 38262 38264 38328
intro 38329
dne 38330
subst 38252 208 5 29549 38331
mp 38249 5376 38332
intro 38333
gen 38334
mp 211 38246 38335
intro 38336
dne 38337
intro 38338
gen 38339
gen 38340
mp 1968 38244 38341
intro 38342
mp 102 5376 35461
spec 92 1 5376
mp 92 5376 38345
gen 28373
mp 1947 38346 38347
intro 38348
mp 1950 38344 38349
intro 38350
gen 38351
mp 1954 38343 38352
intro 38353
spec 228 0 20027
mp 1942 38355 5376
mp 112 38356 5464
intro 38357
gen 38358
mp 1944 38354 38359
intro 38360
imp 2483 2445
imp 38362 89
imp 38363 89
all 38364
imp 38365 89
imp 38366 2459
imp 38367 89
imp 38368 89
imp 2609 38369
imp 38370 89
imp 38371 89
imp 2468 38372
imp 38373 89
imp 4236 2611
imp 38375 89
imp 38376 89
all 38377
imp 38378 89
imp 38379 2619
imp 38380 89
imp 38381 89
imp 16800 38382
imp 38383 89
imp 38384 89
imp 4222 38385
imp 38386 89
= 17 142
imp 38387 38388
imp 38374 38389
imp 25534 28266
imp 33701 38391
all 38392
all 38393
spec 29455 5 29479
spec 38394 1 38395
spec 28296 127 38396
spec 38390 17 38397
mp 1920 38398 5376
mp 1881 38399 5376
mp 35997 5376 38400
intro 38401
gen 38402
mp 1931 5376 38403
intro 38404
dne 38405
intro 38406
gen 38407
intro 38408
gen 38409
gen 38410
gen 38411
gen 38412
mp 1939 38361 38413
intro 38414
imp 1819 89
imp 4576 6261
imp 5754 38417
spec 229 127 5376
spec 38418 5 38419
imp 1852 2288
all 38421
imp 38422 1725
imp 1725 38422
imp 38424 89
imp 38423 38425
imp 1897 1898
all 38427
imp 2483 2610
all 38429
imp 4236 2678
all 38431
imp 38432 36242
imp 36242 38432
imp 38434 89
imp 38433 38435
imp 38436 89
imp 2493 38437
imp 38430 38438
imp 2405 38439
imp 2392 38440
imp 4837 6602
all 38442
imp 26690 2396
all 38444
imp 38445 4867
imp 4867 38445
imp 38447 89
imp 38446 38448
imp 38449 89
imp 5409 38450
imp 38443 38451
imp 6609 38452
imp 4771 38453
all 38454
imp 16366 1369
all 38456
imp 17558 910
all 38458
= 2406 17
imp 38460 89
all 38461
imp 38462 89
imp 38459 38463
imp 38463 38459
imp 38465 89
imp 38464 38466
imp 38467 89
imp 21685 38468
imp 38457 38469
imp 1380 38470
imp 5131 38471
all 38472
all 38473
imp 16456 1369
all 38475
imp 5301 910
all 38477
imp 38478 1725
imp 1725 38478
imp 38480 89
imp 38479 38481
imp 38482 89
imp 5207 38483
imp 38476 38484
imp 1380 38485
imp 5201 38486
all 38487
all 38488
all 38489
spec 1738 350 5376
spec 38490 127 38491
spec 38474 142 38492
spec 38455 5 38493
spec 38441 1 38494
imp 20137 89
imp 38496 4898
spec 427 350 5376
spec 38497 51 38498
mp 38416 38499 5376
mp 1863 38495 38500
mp 1864 38501 5376
imp 2627 38430
imp 25475 38443
all 38504
imp 16366 1370
imp 38506 89
imp 38507 89
all 38508
imp 38509 89
imp 1380 21685
imp 5131 38511
imp 38512 89
imp 38510 38513
imp 38514 89
imp 38515 89
imp 1338 38516
imp 38517 89
imp 38518 89
imp 16352 38519
imp 38520 89
imp 38521 38457
all 38522
all 38523
spec 1796 350 5376
spec 38524 142 38525
spec 38505 5 38526
spec 38503 1 38527
mp 1920 38528 5376
mp 38428 38502 38529
imp 2627 2618
imp 25475 25466
all 38532
imp 38521 38512
all 38534
all 38535
spec 1801 350 5376
spec 38536 142 38537
spec 38533 5 38538
spec 38531 1 38539
mp 1920 38540 5376
mp 1863 38541 38500
mp 1864 38542 5376
mp 1909 38530 38543
mp 38423 5376 5376
intro 38545
intro 38546
mp 38426 38544 38547
intro 38548
dne 38549
imp 38387 38432
imp 4837 2396
all 38552
imp 25475 38553
all 38554
imp 16366 910
all 38556
imp 38521 38557
all 38558
all 38559
spec 1808 350 5376
spec 38560 142 38561
spec 38555 127 38562
spec 38551 17 38563
mp 1881 38564 5376
mp 38422 38550 38565
mp 1725 38420 38566
imp 1897 2288
all 38568
imp 38569 16144
imp 16144 38569
imp 38571 89
imp 38570 38572
imp 1852 1853
all 38574
imp 4236 2610
all 38576
imp 2483 2678
all 38578
imp 38579 17970
imp 17970 38579
imp 38581 89
imp 38580 38582
imp 38583 89
imp 2493 38584
imp 38577 38585
imp 2405 38586
imp 2392 38587
imp 5539 2396
all 38589
imp 38590 1725
imp 1725 38590
imp 38592 89
imp 38591 38593
imp 38594 89
imp 5409 38595
imp 38443 38596
imp 6609 38597
imp 4771 38598
all 38599
imp 21776 910
all 38601
imp 38602 19421
imp 19421 38602
imp 38604 89
imp 38603 38605
imp 38606 89
imp 21685 38607
imp 38457 38608
imp 1380 38609
imp 5131 38610
all 38611
all 38612
spec 38490 5 38491
spec 38613 142 38614
spec 38600 127 38615
spec 38588 17 38616
mp 1863 38617 38500
mp 1864 38618 5376
imp 38387 38577
spec 38505 127 38526
spec 38620 17 38621
mp 1881 38622 5376
mp 38575 38619 38623
imp 38387 2618
spec 38533 127 38538
spec 38625 17 38626
mp 1881 38627 5376
mp 1863 38628 38500
mp 1864 38629 5376
mp 1870 38624 38630
mp 38570 5376 5376
intro 38632
intro 38633
mp 38573 38631 38634
intro 38635
dne 38636
imp 2627 38579
spec 38555 5 38562
spec 38638 1 38639
mp 1920 38640 5376
mp 38569 38637 38641
mp 16144 38567 38642
mp 1921 5376 38643
intro 38644
imp 1897 432
imp 38646 89
imp 38647 89
all 38648
imp 38649 89
imp 438 1909
imp 1863 38651
imp 38652 89
imp 38650 38653
imp 38654 89
imp 38655 89
imp 430 38656
imp 38657 89
imp 38658 89
imp 1882 38659
imp 38660 89
imp 5493 1337
imp 5515 285
all 38663
spec 452 350 5376
spec 38664 5 38665
spec 38662 1 38666
= 1761 5
imp 38668 89
imp 2483 38669
imp 38670 89
imp 38671 89
all 38672
imp 38673 89
imp 207 2456
imp 2392 38675
imp 38676 89
imp 38674 38677
imp 38678 89
imp 38679 89
imp 18230 38680
imp 38681 89
imp 38682 89
imp 2468 38683
imp 38684 89
subst 38685 142 0 5376 5376
mp 38661 38667 38686
subst 274 5 0 38687 5462
imp 35455 89
imp 1852 38689
imp 38690 89
imp 38691 89
all 38692
imp 38693 89
imp 438 1870
imp 1863 38695
imp 38696 89
imp 38694 38697
imp 38698 89
imp 38699 89
imp 17862 38700
imp 38701 89
imp 38702 89
imp 1820 38703
imp 38704 89
imp 429 1821
imp 4236 432
imp 38707 89
imp 38708 89
all 38709
imp 38710 89
imp 38711 5485
imp 38712 89
imp 38713 89
imp 38706 38714
imp 38715 89
imp 38716 89
imp 4222 38717
imp 38718 89
imp 38719 1821
spec 38664 127 38665
spec 38720 17 38721
= 3968 5
imp 38723 89
imp 4236 38724
imp 38725 89
imp 38726 89
all 38727
imp 38728 89
imp 207 26361
imp 2392 38730
imp 38731 89
imp 38729 38732
imp 38733 89
imp 38734 89
imp 17908 38735
imp 38736 89
imp 38737 89
imp 4222 38738
imp 38739 89
subst 38740 142 0 5376 5376
mp 38705 38722 38741
subst 6261 0 5 38688 38742
mp 1921 5376 38743
intro 38744
mp 1864 38645 38745
intro 38746
dne 38747
mp 1921 5376 38748
intro 38749
imp 2627 2468
imp 25475 4823
all 38752
imp 38521 16352
all 38754
all 38755
spec 1813 350 5376
spec 38756 142 38757
spec 38753 5 38758
spec 38751 1 38759
mp 1920 38760 5376
mp 1819 38761 5376
subst 274 5 0 38762 5462
imp 38387 4222
spec 38753 127 38758
spec 38764 17 38765
mp 1881 38766 5376
mp 1819 38767 5376
subst 6261 0 5 38763 38768
mp 1921 5376 38769
intro 38770
mp 38416 38750 38771
intro 38772
dne 38773
intro 38774
intro 38775
gen 38776
gen 38777
gen 38778
gen 38779
gen 38780
gen 38781
mp 1929 38415 38782
intro 38783
mp 1335 5376 5376
intro 38785
mp 1388 5376 5376
intro 38787
intro 38788
mp 1390 5376 38789
intro 38790
dne 38791
mp 1388 38786 38792
intro 38793
mp 1375 5376 5376
intro 38795
intro 38796
mp 1390 5376 38797
intro 38798
dne 38799
mp 1375 38794 38800
intro 38801
mp 1391 5376 5376
intro 38803
intro 38804
mp 1393 5376 38805
intro 38806
dne 38807
mp 1391 38802 38808
intro 38809
mp 1393 5376 18749
intro 38811
dne 38812
mp 1338 38810 38813
intro 38814
mp 1394 5376 5376
intro 38816
intro 38817
mp 1396 5376 38818
intro 38819
dne 38820
mp 1394 38815 38821
intro 38822
mp 1336 5376 5376
intro 38824
intro 38825
mp 1396 5376 38826
intro 38827
dne 38828
mp 1336 38823 38829
intro 38830
mp 1397 38831 5376
intro 38832
intro 38833
gen 38834
gen 38835
gen 38836
gen 38837
mp 1814 38784 38838
intro 38839
spec 908 5 5376
imp 1760 1762
imp 1881 38842
imp 4236 2445
imp 38844 89
imp 38845 89
all 38846
imp 38847 89
imp 38848 2459
imp 38849 89
imp 38850 89
imp 16800 38851
imp 38852 89
imp 38853 89
imp 4222 38854
imp 38855 89
imp 1852 1898
imp 38856 38857
all 38858
imp 2645 2610
imp 25969 38860
all 38861
all 38862
imp 16338 1763
imp 38864 89
imp 38865 89
all 38866
imp 38867 89
= 21680 17
imp 38869 89
all 38870
imp 38871 89
imp 38872 89
imp 390 38873
imp 5131 38874
imp 38875 89
imp 38868 38876
imp 38877 89
imp 38878 89
imp 1746 38879
imp 38880 89
imp 38881 89
imp 16324 38882
imp 38883 89
imp 4837 1369
imp 38884 38885
all 38886
all 38887
all 38888
spec 1790 142 5376
spec 38889 127 38890
spec 38863 17 38891
spec 38859 5 38892
spec 38843 1 38893
mp 1784 38894 5376
mp 1368 38895 5376
mp 1369 38841 38896
intro 38897
intro 38898
gen 38899
intro 38900
gen 38901
gen 38902
gen 38903
gen 38904
mp 1809 38840 38905
intro 38906
mp 1379 5376 5376
mp 1380 38908 5376
intro 38909
mp 1388 38910 38792
intro 38911
mp 1375 38912 38800
intro 38913
mp 1391 38914 38808
intro 38915
mp 1338 38916 38813
intro 38917
mp 1394 38918 38821
intro 38919
mp 1336 38920 38829
intro 38921
mp 1397 38922 5376
intro 38923
intro 38924
intro 38925
gen 38926
gen 38927
gen 38928
gen 38929
mp 1802 38907 38930
intro 38931
intro 38896
gen 38933
intro 38934
gen 38935
gen 38936
gen 38937
gen 38938
mp 1797 38932 38939
intro 38940
= 3383 142
imp 1749 1613
imp 38943 89
imp 38944 89
imp 303 38945
imp 38946 89
imp 38947 89
all 38948
imp 38949 89
imp 38950 89
all 38951
imp 38952 89
imp 1841 3068
imp 38954 89
imp 38955 89
imp 303 38956
imp 38957 89
imp 38958 89
all 38959
imp 38960 89
imp 38961 89
all 38962
imp 38963 89
imp 1852 119
imp 38964 38965
imp 4225 558
imp 38967 89
imp 38968 89
imp 303 38969
imp 38970 89
imp 38971 89
all 38972
imp 38973 89
imp 38974 89
all 38975
imp 38976 89
imp 4236 119
imp 38977 38978
all 38979
imp 4826 1519
imp 38981 89
imp 38982 89
imp 303 38983
imp 38984 89
imp 38985 89
all 38986
imp 38987 89
imp 38988 89
all 38989
imp 38990 89
imp 4837 119
imp 38991 38992
all 38993
all 38994
spec 1535 350 5376
spec 38995 127 38996
spec 38980 1 38997
spec 38966 5 38998
mp 1760 38999 5376
mp 38953 39000 5376
subst 1853 1 5 39001 5376
intro 39002
mp 1762 5376 5376
intro 39004
intro 39005
mp 1764 5376 39006
intro 39007
dne 39008
mp 1762 39003 39009
intro 39010
mp 1764 5376 19185
intro 39012
dne 39013
mp 1760 39011 39014
intro 39015
mp 1765 39016 5376
mp 38942 5376 39017
intro 39018
gen 39019
mp 1767 5376 39020
intro 39021
dne 39022
intro 39023
mp 1775 5376 5376
intro 39025
intro 39026
mp 1777 5376 39027
intro 39028
dne 39029
mp 1775 39024 39030
intro 39031
mp 1768 5376 5376
intro 39033
intro 39034
mp 1777 5376 39035
intro 39036
dne 39037
mp 1768 39032 39038
intro 39039
mp 1778 5376 5376
intro 39041
intro 39042
mp 1780 5376 39043
intro 39044
dne 39045
mp 1778 39040 39046
intro 39047
mp 1746 5376 5376
intro 39049
intro 39050
mp 1780 5376 39051
intro 39052
dne 39053
mp 1746 39048 39054
intro 39055
mp 1781 5376 5376
intro 39057
intro 39058
mp 1783 5376 39059
intro 39060
dne 39061
mp 1781 39056 39062
intro 39063
mp 1745 5376 5376
intro 39065
intro 39066
mp 1783 5376 39067
intro 39068
dne 39069
mp 1745 39064 39070
intro 39071
mp 1784 39072 5376
intro 39073
intro 39074
gen 39075
gen 39076
gen 39077
gen 39078
gen 39079
mp 1791 38941 39080
intro 39081
imp 1676 89
all 39083
imp 18831 89
all 39085
imp 39086 89
spec 1414 142 5376
spec 39087 5 39088
imp 3635 89
all 39090
imp 16614 89
all 39092
imp 39093 89
spec 1414 350 5376
spec 39094 142 39095
= 37152 350
imp 39097 89
all 39098
imp 39099 89
= 37152 2308
imp 39101 89
all 39102
imp 39103 89
* 19629 1
= 39105 163
imp 39106 89
all 39107
imp 39108 89
imp 39109 5408
imp 1380 39110
* 161 1
= 39112 2086
imp 39113 89
all 39114
imp 39115 89
imp 39116 1419
imp 390 39117
all 39118
spec 1641 5 5376
spec 39119 476 39120
spec 39111 17 39121
subst 35454 3383 142 5376 35459
subst 22862 3383 0 35457 39123
mp 1821 5376 39124
intro 39125
mp 2586 39122 39126
= 39105 5
imp 39128 89
all 39129
imp 39130 89
subst 39131 142 3383 39123 5376
mp 39104 39127 39132
mp 28253 5376 39133
intro 39134
= 37152 5
imp 39136 89
all 39137
imp 39138 89
= 39105 17
imp 39140 89
all 39141
imp 39142 89
imp 1419 39131
imp 39143 39144
* 19667 1
= 39146 17
imp 39147 89
all 39148
imp 39149 89
= 39146 5
imp 39151 89
all 39152
imp 39153 89
imp 1419 39154
imp 39150 39155
all 39156
spec 1423 1425 5376
spec 39157 1 39158
spec 39145 142 39159
imp 19625 1838
all 39161
all 39162
= 19669 19634
imp 39164 89
all 39165
imp 39166 89
+ 19639 19667
= 17 39168
imp 39169 89
all 39170
imp 39171 89
imp 39172 89
imp 39167 39173
imp 39174 89
imp 39175 89
imp 39163 39176
imp 39177 89
imp 39178 89
imp 303 39179
imp 39180 89
imp 39181 89
all 39182
imp 39183 89
imp 39184 89
all 39185
imp 39186 89
= 541 476
imp 39188 89
all 39189
imp 39190 89
imp 19663 2429
all 39192
all 39193
* 350 532
s 39195
+ 39196 1
= 39197 19672
imp 39198 89
all 39199
imp 39200 89
+ 19677 39195
= 17 39202
imp 39203 89
all 39204
imp 39205 89
imp 39206 89
imp 39201 39207
imp 39208 89
imp 39209 89
imp 39194 39210
imp 39211 89
imp 39212 89
imp 303 39213
imp 39214 89
imp 39215 89
all 39216
imp 39217 89
imp 39218 89
all 39219
imp 39220 89
imp 28417 39131
imp 39221 39222
imp 27245 39223
= 4937 324
imp 39225 89
all 39226
imp 39227 89
imp 3671 4787
all 39229
all 39230
imp 39231 19717
imp 39232 89
imp 39233 89
imp 303 39234
imp 39235 89
imp 39236 89
all 39237
imp 39238 89
imp 39239 89
all 39240
imp 39241 89
imp 5097 4787
all 39243
all 39244
imp 39245 5116
imp 39246 89
imp 39247 89
imp 303 39248
imp 39249 89
imp 39250 89
all 39251
imp 39252 89
imp 39253 89
all 39254
imp 39255 89
imp 39256 1419
imp 39242 39257
imp 39228 39258
all 39259
imp 19741 11491
all 39261
all 39262
imp 39263 19761
imp 39264 89
imp 39265 89
imp 303 39266
imp 39267 89
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
all 39272
imp 39273 89
imp 16366 1419
imp 39274 39275
imp 19737 39276
all 39277
all 39278
imp 16409 1613
imp 39280 89
imp 39281 89
imp 303 39282
imp 39283 89
imp 39284 89
all 39285
imp 39286 89
imp 39287 89
all 39288
imp 39289 89
imp 16456 1419
imp 39290 39291
imp 147 39292
all 39293
all 39294
all 39295
spec 1631 476 5376
spec 39296 348 39297
spec 39279 350 39298
spec 39260 1425 39299
spec 39224 1 39300
= 1815 142
imp 39302 89
all 39303
imp 39304 89
imp 39305 89
spec 38497 127 38498
mp 39306 39307 5376
mp 39191 39301 39308
imp 4354 1613
imp 39310 89
imp 39311 89
imp 303 39312
imp 39313 89
imp 39314 89
all 39315
imp 39316 89
imp 39317 89
all 39318
imp 39319 89
= 19817 19672
imp 39321 89
all 39322
imp 39323 89
+ 19677 19815
= 17 39325
imp 39326 89
all 39327
imp 39328 89
imp 39329 89
imp 39324 39330
imp 39331 89
imp 39332 89
imp 39194 39333
imp 39334 89
imp 39335 89
imp 303 39336
imp 39337 89
imp 39338 89
all 39339
imp 39340 89
imp 39341 89
all 39342
imp 39343 89
imp 2443 39344
imp 1178 4787
all 39346
all 39347
* 127 478
s 39349
+ 39350 1
= 39351 1187
imp 39352 89
all 39353
imp 39354 89
+ 1192 39349
= 17 39356
imp 39357 89
all 39358
imp 39359 89
imp 39360 89
imp 39355 39361
imp 39362 89
imp 39363 89
imp 39348 39364
imp 39365 89
imp 39366 89
imp 303 39367
imp 39368 89
imp 39369 89
all 39370
imp 39371 89
imp 39372 89
all 39373
imp 39374 89
imp 5343 39375
all 39376
spec 1330 476 5376
spec 39377 127 39378
spec 39345 5 39379
mp 39320 39380 5376
mp 39187 39309 39381
mp 3635 39382 5376
mp 39139 39160 39383
imp 28417 2288
spec 39385 1 5376
mp 3635 39386 5376
mp 793 39384 39387
mp 39100 39135 39388
intro 39389
imp 2443 1853
spec 39391 5 5376
mp 39320 39392 5376
mp 38942 39390 39393
mp 89 5376 39394
intro 39395
gen 39396
mp 39091 39096 39397
intro 39398
dne 39399
mp 89 5376 39400
intro 39401
gen 39402
mp 39084 39089 39403
intro 39404
dne 39405
intro 39406
dne 39407
intro 39408
mp 1726 5376 39409
imp 4365 89
all 39411
spec 39094 17 39095
imp 1419 1385
imp 37767 39414
all 39415
spec 1423 5 5376
spec 39416 1 39417
spec 1421 142 39418
= 2406 350
imp 39420 89
all 39421
imp 39422 89
imp 19910 520
imp 39424 89
imp 39425 89
imp 303 39426
imp 39427 89
imp 39428 89
all 39429
imp 39430 89
imp 39431 89
all 39432
imp 39433 89
imp 2443 395
imp 39434 39435
imp 39423 39436
= 4762 476
imp 39438 89
all 39439
imp 39440 89
imp 39245 5603
imp 39442 89
imp 39443 89
imp 303 39444
imp 39445 89
imp 39446 89
all 39447
imp 39448 89
imp 39449 89
all 39450
imp 39451 89
imp 16814 1419
imp 39452 39453
imp 39441 39454
all 39455
imp 2967 11491
all 39457
all 39458
imp 39459 2987
imp 39460 89
imp 39461 89
imp 303 39462
imp 39463 89
imp 39464 89
all 39465
imp 39466 89
imp 39467 89
all 39468
imp 39469 89
imp 39470 39275
imp 12510 39471
all 39472
all 39473
spec 39296 350 39297
spec 39474 127 39475
spec 39456 5 39476
spec 39437 1 39477
mp 39305 39478 5376
mp 19903 39479 5376
mp 4365 39480 5376
mp 1419 39419 39481
spec 791 17 5376
spec 39391 1 5376
mp 4365 39484 5376
mp 1762 39483 39485
intro 39486
mp 793 39482 39487
mp 36635 5376 39488
intro 39489
gen 39490
mp 39412 39413 39491
intro 39492
dne 39493
intro 39494
gen 39495
intro 39496
mp 1727 39410 39497
intro 39498
intro 39499
intro 39500
intro 39501
intro 39502
gen 39503
gen 39504
gen 39505
gen 39506
gen 39507
mp 1739 39082 39508
intro 39509
spec 686 1 5376
= 142 208
imp 39512 89
all 39513
spec 213 127 5376
mp 390 39515 5376
= 163 17
* 163 208
= 39518 235
* 161 208
* 127 208
= 39520 39521
= 161 127
imp 39522 39523
* 1559 208
= 39525 236
= 1559 5
imp 39526 39527
all 39528
spec 244 163 5376
spec 39529 17 39530
spec 39524 1 39531
= 39112 391
* 161 350
= 39534 1
* 2508 17
= 39536 1
= 1679 19617
spec 66 142 5376
spec 39538 17 39539
subst 39537 161 2303 39540 5376
= 1 39536
* 35286 17
= 39543 1
* 142 2298
= 39545 1
* 3204 142
spec 34607 142 34608
= 39534 19617
refl 35508
law 39550
subst 39549 163 3204 31566 39551
= 1 39534
* 142 70
= 39112 39554
spec 34594 5 34595
spec 39555 142 39556
subst 39553 35508 35499 39557 39551
subst 39546 35508 39547 39552 39558
subst 39546 39547 34549 39548 39559
* 142 21033
= 39561 1381
spec 39538 5 39539
refl 35519
law 39564
subst 39562 2086 3244 39563 39565
* 35286 1
* 142 1679
= 39567 39568
spec 34594 142 34595
spec 39569 5 39570
subst 39544 35519 35499 39566 39571
subst 39544 35499 34549 39560 39572
= 39536 1761
spec 39538 127 39539
refl 35484
law 39576
subst 39574 2180 25641 39575 39577
subst 39537 35496 34549 39573 39578
subst 39542 35484 34549 39579 39577
subst 39535 39547 34549 39548 39552
subst 39535 34549 35484 39580 39581
subst 39535 35484 2303 39541 39582
subst 39533 142 208 5376 39583
mp 39519 39532 39584
mp 39517 5376 39585
intro 39586
gen 39587
mp 39514 39516 39588
intro 39589
dne 39590
mp 1416 39511 39591
intro 39592
mp 688 5376 39593
intro 39594
gen 39595
mp 1636 5376 39596
intro 39597
dne 39598
intro 39599
intro 39600
gen 39601
gen 39602
gen 39603
mp 1642 39510 39604
intro 39605
spec 39094 1 39095
imp 1841 9224
imp 39608 89
imp 39609 89
imp 303 39610
imp 39611 89
imp 39612 89
all 39613
imp 39614 89
imp 39615 89
all 39616
imp 39617 89
= 34464 1694
imp 39619 89
all 39620
imp 39621 89
+ 1699 34462
= 17 39623
imp 39624 89
all 39625
imp 39626 89
imp 39627 89
imp 39622 39628
imp 39629 89
imp 39630 89
imp 1841 39631
imp 39632 89
imp 39633 89
imp 303 39634
imp 39635 89
imp 39636 89
all 39637
imp 39638 89
imp 39639 89
all 39640
imp 39641 89
* 304 142
s 39643
+ 39644 1
= 39645 544
imp 39646 89
all 39647
imp 39648 89
+ 549 39643
= 17 39650
imp 39651 89
all 39652
imp 39653 89
imp 39654 89
imp 39649 39655
imp 39656 89
imp 39657 89
imp 4225 39658
imp 39659 89
imp 39660 89
imp 303 39661
imp 39662 89
imp 39663 89
all 39664
imp 39665 89
imp 39666 89
all 39667
imp 39668 89
imp 4236 37722
imp 39669 39670
imp 17520 19923
imp 39672 89
imp 39673 89
imp 303 39674
imp 39675 89
imp 39676 89
all 39677
imp 39678 89
imp 39679 89
all 39680
imp 39681 89
imp 26690 119
imp 39682 39683
all 39684
imp 16355 1519
imp 39686 89
imp 39687 89
imp 303 39688
imp 39689 89
imp 39690 89
all 39691
imp 39692 89
imp 39693 89
all 39694
imp 39695 89
imp 16366 119
imp 39696 39697
all 39698
all 39699
spec 1535 476 5376
spec 39700 142 39701
spec 39685 391 39702
spec 39671 17 39703
imp 924 2429
all 39705
all 39706
= 39645 9279
imp 39708 89
all 39709
imp 39710 89
+ 9284 39643
= 17 39712
imp 39713 89
all 39714
imp 39715 89
imp 39716 89
imp 39711 39717
imp 39718 89
imp 39719 89
imp 39707 39720
imp 39721 89
imp 39722 89
imp 303 39723
imp 39724 89
imp 39725 89
all 39726
imp 39727 89
imp 39728 89
all 39729
imp 39730 89
= 184 9259
imp 39732 89
all 39733
imp 39734 89
imp 39735 2429
all 39736
all 39737
s 4492
+ 39739 1
+ 503 350
s 39741
* 39742 5
s 39743
= 39740 39744
imp 39745 89
all 39746
imp 39747 89
* 1 39744
+ 39749 4492
= 17 39750
imp 39751 89
all 39752
imp 39753 89
imp 39754 89
imp 39748 39755
imp 39756 89
imp 39757 89
imp 39738 39758
imp 39759 89
imp 39760 89
imp 303 39761
imp 39762 89
imp 39763 89
all 39764
imp 39765 89
imp 39766 89
all 39767
imp 39768 89
imp 2645 39769
imp 26552 4787
all 39771
all 39772
= 17259 26559
imp 39774 89
all 39775
imp 39776 89
+ 26564 17257
= 17 39778
imp 39779 89
all 39780
imp 39781 89
imp 39782 89
imp 39777 39783
imp 39784 89
imp 39785 89
imp 39773 39786
imp 39787 89
imp 39788 89
imp 303 39789
imp 39790 89
imp 39791 89
all 39792
imp 39793 89
imp 39794 89
all 39795
imp 39796 89
imp 5343 39797
all 39798
= 4937 544
imp 39800 89
all 39801
imp 39802 89
+ 549 476
= 17 39804
imp 39805 89
all 39806
imp 39807 89
imp 39808 89
imp 39803 39809
imp 39810 89
imp 39811 89
imp 3624 39812
imp 39813 89
imp 39814 89
imp 303 39815
imp 39816 89
imp 39817 89
all 39818
imp 39819 89
imp 39820 89
all 39821
imp 39822 89
imp 17480 11491
all 39824
all 39825
imp 39826 34506
imp 39827 89
imp 39828 89
imp 303 39829
imp 39830 89
imp 39831 89
all 39832
imp 39833 89
imp 39834 89
all 39835
imp 39836 89
imp 11505 39837
all 39838
all 39839
imp 28417 39840
spec 26607 350 26608
spec 39841 127 39842
mp 39823 39843 5376
spec 39799 5 39844
spec 39770 1 39845
mp 18831 39846 5376
subst 39731 888 142 5376 39847
mp 39642 39704 39848
mp 39618 39849 5376
= 391 391
= 1381 2086
imp 39852 89
spec 39853 1 5376
mp 39851 39854 35411
intro 39855
subst 1683 391 17 39850 39856
mp 2112 5376 39857
intro 39858
gen 39859
mp 39086 39607 39860
intro 39861
dne 39862
mp 688 5376 39863
intro 39864
gen 39865
mp 146 5376 39866
intro 39867
dne 39868
intro 39869
intro 39870
intro 39871
gen 39872
gen 39873
gen 39874
gen 39875
gen 39876
mp 1632 39606 39877
intro 39878
+ 324 577
= 184 39880
imp 39881 89
all 39882
imp 39883 89
imp 39884 1354
all 39885
all 39886
+ 476 540
s 39888
* 39889 5
s 39890
= 1561 39891
imp 39892 89
all 39893
imp 39894 89
* 1 39891
+ 39896 1559
= 17 39897
imp 39898 89
all 39899
imp 39900 89
imp 39901 89
imp 39895 39902
imp 39903 89
imp 39904 89
imp 39887 39905
imp 39906 89
imp 39907 89
imp 303 39908
imp 39909 89
imp 39910 89
all 39911
imp 39912 89
imp 39913 89
all 39914
imp 39915 89
imp 30600 39916
all 39917
imp 1592 39918
all 39919
= 184 13534
imp 39921 89
all 39922
imp 39923 89
imp 39924 344
all 39925
all 39926
* 20261 5
s 39928
= 26483 39929
imp 39930 89
all 39931
imp 39932 89
* 1 39929
+ 39934 2180
= 17 39935
imp 39936 89
all 39937
imp 39938 89
imp 39939 89
imp 39933 39940
imp 39941 89
imp 39942 89
imp 39927 39943
imp 39944 89
imp 39945 89
imp 303 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
imp 39951 89
all 39952
imp 39953 89
imp 29603 39954
all 39955
ind 1592
+ 324 0
= 184 39958
imp 39959 89
all 39960
imp 39961 89
imp 39962 1354
all 39963
all 39964
* 13533 5
s 39966
= 349 39967
imp 39968 89
all 39969
imp 39970 89
* 1 39967
+ 39972 127
= 17 39973
imp 39974 89
all 39975
imp 39976 89
imp 39977 89
imp 39971 39978
imp 39979 89
imp 39980 89
imp 39965 39981
imp 39982 89
imp 39983 89
imp 303 39984
imp 39985 89
imp 39986 89
all 39987
imp 39988 89
imp 39989 89
all 39990
imp 39991 89
= 1 69
imp 18917 256
spec 1469 127 5376
spec 39994 1 39995
mp 29603 39996 5376
subst 258 1 51 39997 15391
spec 53 5 5376
subst 35597 51 1 39998 39999
refl 59
law 40001
subst 39993 59 5 40000 40002
imp 924 1354
all 40004
all 40005
= 502 9279
imp 40007 89
all 40008
imp 40009 89
+ 9284 350
= 17 40011
imp 40012 89
all 40013
imp 40014 89
imp 40015 89
imp 40010 40016
imp 40017 89
imp 40018 89
imp 40006 40019
imp 40020 89
imp 40021 89
imp 303 40022
imp 40023 89
imp 40024 89
all 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
= 1 20235
refl 20809
law 40032
subst 40031 20809 17 20858 40033
subst 40030 17 20809 40034 5376
subst 39992 5 59 40003 40035
intro 40036
gen 40037
mp 39956 39957 40038
imp 29910 1662
all 40040
all 40041
imp 40042 29929
imp 40043 89
imp 40044 89
imp 303 40045
imp 40046 89
imp 40047 89
all 40048
imp 40049 89
imp 40050 89
all 40051
imp 40052 89
= 5 25970
imp 40054 89
imp 4365 40055
imp 40056 89
imp 40057 89
all 40058
imp 40059 89
imp 40053 40060
imp 1178 1838
all 40062
all 40063
imp 40064 1483
imp 40065 89
imp 40066 89
imp 303 40067
imp 40068 89
imp 40069 89
all 40070
imp 40071 89
imp 40072 89
all 40073
imp 40074 89
= 5 20598
imp 40076 89
imp 2645 40077
imp 40078 89
imp 40079 89
all 40080
imp 40081 89
imp 40075 40082
all 40083
spec 1505 142 5376
spec 40084 5 40085
spec 40061 1 40086
mp 30600 40087 5376
+ 503 1692
= 184 40089
imp 40090 89
all 40091
imp 40092 89
imp 40093 1662
all 40094
all 40095
s 4899
+ 40097 1
+ 304 351
s 40099
* 40100 5
s 40101
= 40098 40102
imp 40103 89
all 40104
imp 40105 89
* 1 40102
+ 40107 4899
= 17 40108
imp 40109 89
all 40110
imp 40111 89
imp 40112 89
imp 40106 40113
imp 40114 89
imp 40115 89
imp 40096 40116
imp 40117 89
imp 40118 89
imp 303 40119
imp 40120 89
imp 40121 89
all 40122
imp 40123 89
imp 40124 89
all 40125
imp 40126 89
+ 532 542
= 184 40128
imp 40129 89
all 40130
imp 40131 89
imp 40132 1838
all 40133
all 40134
s 39880
* 40136 5
s 40137
= 349 40138
imp 40139 89
all 40140
imp 40141 89
* 1 40138
+ 40143 127
= 17 40144
imp 40145 89
all 40146
imp 40147 89
imp 40148 89
imp 40142 40149
imp 40150 89
imp 40151 89
imp 40135 40152
imp 40153 89
imp 40154 89
imp 303 40155
imp 40156 89
imp 40157 89
all 40158
imp 40159 89
imp 40160 89
all 40161
imp 40162 89
* 391 350
* 2086 476
= 40165 1
* 127 19617
* 142 1425
= 40168 1381
subst 274 5 19617 5376 5462
refl 40167
law 40171
subst 40169 19617 5 40170 40172
* 1 1301
= 1 40168
= 40168 1
* 1495 350
spec 34580 350 34581
= 40165 25970
refl 40164
law 40180
subst 40179 391 1495 34586 40181
= 1 40165
spec 31555 350 34596
subst 40183 40164 40167 40184 40181
subst 40176 40164 40177 40182 40185
subst 40176 40177 40174 40178 40186
subst 40175 40167 40174 40187 40172
subst 40166 40177 40174 40178 40182
subst 40166 40174 40167 40188 40189
subst 40166 40167 163 40173 40190
imp 924 1838
all 40192
all 40193
* 39643 503
s 40195
+ 40196 1
= 40197 9279
imp 40198 89
all 40199
imp 40200 89
+ 9284 40195
= 17 40202
imp 40203 89
all 40204
imp 40205 89
imp 40206 89
imp 40201 40207
imp 40208 89
imp 40209 89
imp 40194 40210
imp 40211 89
imp 40212 89
imp 303 40213
imp 40214 89
imp 40215 89
all 40216
imp 40217 89
imp 40218 89
all 40219
imp 40220 89
+ 142 183
= 21387 1
+ 51 14147
+ 350 348
= 1 40225
= 40225 1
+ 142 20663
+ 350 20194
= 40229 1
+ 51 148
+ 51 475
= 40232 663
refl 40231
law 40234
subst 40233 148 14147 28401 40235
spec 14848 17 14854
subst 40230 40231 40224 40236 40237
= 40225 1740
refl 40222
law 40240
subst 40239 183 20663 20868 40241
subst 40227 40228 40224 40238 40242
subst 40226 40222 40224 40243 40241
+ 14147 51
+ 14289 51
= 40246 1
+ 17 15001
spec 14796 142 14797
+ 17 15004
+ 127 15006
= 40251 128
refl 40250
law 40253
subst 40252 15004 15001 15009 40254
spec 14936 51 14937
subst 40247 40250 40248 40255 40256
subst 40247 40248 40224 40249 40257
s 14147
= 1 40246
+ 14147 0
s 40261
+ 14289 0
s 40263
= 40264 208
add0 14147
law 40266
refl 40262
law 40268
subst 40265 40261 14147 40267 40269
addS 14147 0
law 40271
subst 40247 40262 40259 40270 40272
refl 40245
law 40274
subst 40260 40245 40259 40273 40275
= 21387 208
refl 4439
law 40278
subst 40277 148 14147 28401 40279
subst 40223 40259 40245 40276 40280
subst 40223 40245 40224 40258 40281
subst 40223 40224 40222 40244 40282
imp 3975 1662
all 40284
all 40285
= 34464 3982
imp 40287 89
all 40288
imp 40289 89
+ 3987 34462
= 17 40291
imp 40292 89
all 40293
imp 40294 89
imp 40295 89
imp 40290 40296
imp 40297 89
imp 40298 89
imp 40286 40299
imp 40300 89
imp 40301 89
imp 303 40302
imp 40303 89
imp 40304 89
all 40305
imp 40306 89
imp 40307 89
all 40308
imp 40309 89
imp 26317 1838
all 40311
all 40312
imp 40313 26337
imp 40314 89
imp 40315 89
imp 303 40316
imp 40317 89
imp 40318 89
all 40319
imp 40320 89
imp 40321 89
all 40322
imp 40323 89
s 26313
= 184 40325
imp 40326 89
all 40327
imp 40328 89
imp 40329 1838
all 40330
all 40331
s 26321
* 40333 5
s 40334
= 19786 40335
imp 40336 89
all 40337
imp 40338 89
* 1 40335
+ 40340 19784
= 17 40341
imp 40342 89
all 40343
imp 40344 89
imp 40345 89
imp 40339 40346
imp 40347 89
imp 40348 89
imp 40332 40349
imp 40350 89
imp 40351 89
imp 303 40352
imp 40353 89
imp 40354 89
all 40355
imp 40356 89
imp 40357 89
all 40358
imp 40359 89
imp 40324 40360
spec 19843 148 19844
spec 40361 391 40362
= 39740 26323
imp 40364 89
all 40365
imp 40366 89
+ 26328 4492
= 17 40368
imp 40369 89
all 40370
imp 40371 89
imp 40372 89
imp 40367 40373
imp 40374 89
imp 40375 89
imp 40313 40376
imp 40377 89
imp 40378 89
imp 303 40379
imp 40380 89
imp 40381 89
all 40382
imp 40383 89
imp 40384 89
all 40385
imp 40386 89
imp 4365 40387
spec 40388 1 5376
mp 1676 40389 5376
mp 40310 40363 40390
subst 40221 4439 40222 40283 40391
subst 40163 40164 163 40191 40392
intro 40393
mp 30601 5376 5376
intro 40395
intro 40396
mp 30603 5376 40397
intro 40398
dne 40399
mp 30601 40394 40400
intro 40401
mp 1676 5376 5376
intro 40403
intro 40404
mp 30603 5376 40405
intro 40406
dne 40407
mp 1676 40402 40408
intro 40409
mp 30604 40410 5376
mp 40127 5376 40411
intro 40412
gen 40413
mp 30606 40088 40414
intro 40415
dne 40416
intro 40417
gen 40418
intro 40419
gen 40420
mp 39920 40039 40421
intro 40422
gen 40423
gen 40424
gen 40425
mp 1597 39879 40426
intro 40427
imp 30567 32321
imp 40429 89
imp 40430 89
imp 303 40431
imp 40432 89
imp 40433 89
all 40434
imp 40435 89
imp 40436 89
all 40437
imp 40438 89
imp 30578 119
imp 40439 40440
all 40441
all 40442
imp 1534 40443
all 40444
imp 3192 15891
imp 40446 89
imp 40447 89
imp 303 40448
imp 40449 89
imp 40450 89
all 40451
imp 40452 89
imp 40453 89
all 40454
imp 40455 89
imp 3203 119
imp 40456 40457
all 40458
all 40459
ind 1534
imp 29603 256
spec 1469 17 5376
spec 40462 1 40463
mp 3203 40464 5376
subst 258 1 51 40465 15391
spec 40462 5 40463
mp 40456 40467 5376
subst 2195 51 1 40466 40468
intro 40469
intro 40470
gen 40471
gen 40472
mp 40460 40461 40473
= 17 3968
imp 40475 89
imp 3141 40476
imp 40477 89
imp 40478 89
all 40479
imp 19625 1354
all 40481
all 40482
imp 40483 22572
imp 40484 89
imp 40485 89
imp 303 40486
imp 40487 89
imp 40488 89
all 40489
imp 40490 89
imp 40491 89
all 40492
imp 40493 89
imp 1719 30602
imp 40495 89
imp 40496 89
all 40497
imp 40498 89
imp 40494 40499
imp 30107 1483
imp 40501 89
imp 40502 89
imp 303 40503
imp 40504 89
imp 40505 89
all 40506
imp 40507 89
imp 40508 89
all 40509
imp 40510 89
imp 1897 40055
imp 40512 89
imp 40513 89
all 40514
imp 40515 89
imp 40511 40516
all 40517
spec 1505 127 5376
spec 40518 17 40519
spec 40500 5 40520
mp 40439 40521 5376
= 17 19617
imp 40523 89
imp 1719 40524
imp 40525 89
imp 40526 89
all 40527
imp 40483 32398
imp 40529 89
imp 40530 89
imp 303 40531
imp 40532 89
imp 40533 89
all 40534
imp 40535 89
imp 40536 89
all 40537
imp 40538 89
imp 19663 1662
all 40540
all 40541
imp 40542 32425
imp 40543 89
imp 40544 89
imp 303 40545
imp 40546 89
imp 40547 89
all 40548
imp 40549 89
imp 40550 89
all 40551
imp 40552 89
imp 3635 40055
imp 40554 89
imp 40555 89
all 40556
imp 40557 89
imp 40553 40558
spec 40084 127 40085
spec 40559 5 40560
mp 40539 40561 5376
= 20509 1
mp 40523 5376 5376
intro 40564
intro 40565
mp 40525 5376 40566
intro 40567
dne 40568
subst 1969 17 19617 40569 17955
= 20509 25970
imp 1691 3068
imp 40572 89
imp 40573 89
imp 303 40574
imp 40575 89
imp 40576 89
all 40577
imp 40578 89
imp 40579 89
all 40580
imp 40581 89
imp 3624 3041
imp 40583 89
imp 40584 89
imp 303 40585
imp 40586 89
imp 40587 89
all 40588
imp 40589 89
imp 40590 89
all 40591
imp 40592 89
imp 3635 2195
imp 40593 40594
imp 28417 119
imp 19934 40596
all 40597
spec 40598 5 5376
spec 40595 1 40599
= 127 1220
imp 40601 89
imp 40582 40602
mp 40582 5376 5376
intro 40604
intro 40605
mp 40603 5376 40606
intro 40607
dne 40608
mp 40582 40600 40609
mp 1719 5376 5376
intro 40611
intro 40612
mp 40525 5376 40613
intro 40614
dne 40615
mp 1719 40610 40616
subst 40571 5 1 40617 26443
subst 40563 19617 17 40570 40618
mp 40601 5376 5376
intro 40620
intro 40621
mp 40603 5376 40622
intro 40623
dne 40624
subst 6261 1220 17 40619 40625
mp 18578 5376 40626
intro 40627
gen 40628
mp 40528 40562 40629
intro 40630
dne 40631
mp 37 5376 40632
intro 40633
gen 40634
mp 40480 40522 40635
intro 40636
dne 40637
intro 40638
intro 40639
gen 40640
gen 40641
intro 40642
gen 40643
mp 40445 40474 40644
gen 40645
mp 1536 40428 40646
intro 40647
imp 40480 89
= 127 19617
imp 40650 89
imp 1719 40651
imp 40652 89
imp 40653 89
all 40654
imp 40655 89
= 142 25970
imp 40657 89
imp 3635 40658
imp 40659 89
imp 40660 89
all 40661
imp 40662 89
spec 40661 1 5376
= 476 1346
imp 40665 89
all 40666
imp 40667 89
imp 40668 89
imp 1345 40669
imp 40670 89
imp 32645 40671
imp 573 40672
all 40673
all 40674
imp 40675 32669
imp 40676 89
imp 40677 89
imp 32638 40678
imp 40679 89
imp 40680 89
all 40681
imp 40682 89
spec 1717 17 5376
= 327 32693
imp 40685 89
all 40686
imp 40687 89
+ 32698 325
= 350 40689
imp 40690 89
all 40691
imp 40692 89
imp 40693 89
imp 40688 40694
imp 40695 89
imp 1149 40696
imp 308 40697
all 40698
all 40699
imp 40700 32608
imp 40701 89
imp 40702 89
imp 32691 40703
imp 40704 89
spec 40681 5 5376
= 1341 32737
imp 40707 89
all 40708
imp 40709 89
+ 32742 1339
= 476 40711
imp 40712 89
all 40713
imp 40714 89
imp 40715 89
imp 40710 40716
imp 40717 89
imp 32734 40718
imp 32721 40719
= 1649 32754
imp 40721 89
all 40722
imp 40723 89
+ 32759 1647
= 304 40725
imp 40726 89
all 40727
imp 40728 89
imp 40729 89
imp 40724 40730
imp 40731 89
imp 939 40732
imp 19663 40733
all 40734
spec 40735 5 5376
spec 40720 1 40736
mp 29910 40737 32783
mp 1149 40738 5376
intro 40739
intro 40740
gen 40741
gen 40742
mp 40700 5376 40743
mp 32607 40744 5376
intro 40745
mp 40702 32717 40746
intro 40747
mp 40705 40706 40748
intro 40749
mp 40683 40684 40750
intro 40751
mp 1719 5376 40752
= 1427 32802
imp 40754 89
all 40755
imp 40756 89
+ 32807 1425
= 127 40758
imp 40759 89
all 40760
imp 40761 89
imp 40762 89
imp 40757 40763
imp 40764 89
spec 32856 19617 32925
mp 32827 40766 5376
= 1270 32829
imp 40768 89
all 40769
imp 40770 89
+ 32834 1268
= 142 40772
imp 40773 89
all 40774
imp 40775 89
imp 40776 89
imp 40771 40777
imp 40778 89
imp 32942 40779
imp 27253 40780
imp 29910 40697
all 40782
spec 40783 142 5376
spec 40781 1 40784
mp 27249 40785 27258
mp 32607 40786 5376
mp 40765 40767 40787
mp 40650 40753 40788
intro 40789
mp 40653 40664 40790
intro 40791
mp 40663 5376 40792
intro 40793
gen 40794
mp 32609 32623 40795
intro 40796
dne 40797
intro 40798
mp 1484 5376 32978
intro 40800
dne 40801
mp 1482 40799 40802
intro 40803
mp 1300 5376 5376
intro 40805
intro 40806
mp 1484 5376 40807
intro 40808
dne 40809
mp 1300 40804 40810
intro 40811
mp 1485 5376 5376
intro 40813
intro 40814
mp 1487 5376 40815
intro 40816
dne 40817
mp 1485 40812 40818
intro 40819
mp 1487 5376 33002
intro 40821
dne 40822
mp 303 40820 40823
intro 40824
mp 1488 40825 5376
mp 40656 5376 40826
intro 40827
gen 40828
mp 1490 5376 40829
intro 40830
dne 40831
mp 40649 5376 40832
intro 40833
gen 40834
mp 1493 5376 40835
intro 40836
dne 40837
intro 40838
gen 40839
gen 40840
gen 40841
mp 1506 40648 40842
intro 40843
mp 1457 5376 33111
intro 40845
dne 40846
mp 1455 33108 40847
intro 40848
mp 1443 5376 5376
intro 40850
intro 40851
mp 1457 5376 40852
intro 40853
dne 40854
mp 1443 40849 40855
intro 40856
mp 1458 5376 5376
intro 40858
intro 40859
mp 1460 5376 40860
intro 40861
dne 40862
mp 1458 40857 40863
intro 40864
mp 1460 5376 33002
intro 40866
dne 40867
mp 303 40865 40868
intro 40869
mp 1461 40870 5376
mp 33027 5376 40871
intro 40872
gen 40873
mp 1463 5376 40874
intro 40875
dne 40876
mp 33026 5376 40877
intro 40878
gen 40879
mp 1466 5376 40880
intro 40881
dne 40882
intro 40883
gen 40884
gen 40885
mp 1470 40844 40886
intro 40887
= 31554 17
spec 37790 59 5376
* 350 69
= 40891 1
* 21033 5
= 40893 1
= 40893 64
refl 31553
law 40896
subst 40895 2086 127 5376 40897
subst 40894 391 17 5376 40898
= 1 40893
* 350 70
= 35351 40901
* 17243 1
* 476 59
= 40903 40904
all 40905
spec 86 142 5376
spec 40906 5 40907
spec 40902 1 40908
subst 40900 31553 31554 40909 40897
subst 40892 31553 17 40899 40910
mp 40889 40890 40911
intro 40912
mp 37792 5376 40913
intro 40914
gen 40915
mp 687 5376 40916
intro 40917
dne 40918
mp 37767 5376 40919
intro 40920
gen 40921
mp 687 5376 40922
intro 40923
dne 40924
intro 40925
intro 40926
gen 40927
gen 40928
gen 40929
mp 1424 40888 40930
intro 40931
imp 1494 89
all 40933
imp 40934 89
imp 1413 40935
all 40936
imp 1467 89
all 40938
imp 40939 89
ind 1413
spec 40938 51 5376
mp 1249 40942 25672
intro 40943
mp 40940 40941 40944
imp 30578 89
all 40946
imp 40947 89
spec 40946 1761 5376
= 30023 29915
imp 40950 89
all 40951
imp 40952 89
+ 29920 25434
= 17 40954
imp 40955 89
all 40956
imp 40957 89
imp 40958 89
imp 40953 40959
imp 40960 89
imp 40961 89
imp 30567 40962
imp 40963 89
imp 40964 89
imp 303 40965
imp 40966 89
imp 40967 89
all 40968
imp 40969 89
imp 40970 89
all 40971
imp 40972 89
imp 378 40973
= 30079 1187
imp 40975 89
all 40976
imp 40977 89
+ 1192 20525
= 17 40979
imp 40980 89
all 40981
imp 40982 89
imp 40983 89
imp 40978 40984
imp 40985 89
imp 40986 89
imp 30589 40987
imp 40988 89
imp 40989 89
imp 303 40990
imp 40991 89
imp 40992 89
all 40993
imp 40994 89
imp 40995 89
all 40996
imp 40997 89
imp 1550 40998
all 40999
spec 1330 17 5376
spec 41000 5 41001
spec 40974 1 41002
mp 1297 41003 5376
mp 1327 40949 41004
intro 41005
mp 40948 5376 41006
intro 41007
gen 41008
mp 1412 5376 41009
intro 41010
dne 41011
intro 41012
gen 41013
mp 40937 40945 41014
gen 41015
mp 1415 40932 41016
intro 41017
imp 3203 1370
imp 41019 89
imp 41020 89
all 41021
imp 41022 89
imp 1380 3768
imp 269 41024
imp 41025 89
imp 41023 41026
imp 41027 89
imp 41028 89
imp 28206 41029
imp 41030 89
imp 41031 89
imp 3188 41032
imp 41033 89
imp 41034 89
all 41035
imp 41036 89
imp 264 41037
imp 265 429
imp 41039 89
imp 41038 41040
imp 41041 89
spec 1406 0 5376
mp 264 5376 5376
intro 41044
dne 41045
intro 41046
mp 41038 5376 41047
mp 41039 41048 18495
intro 41049
mp 41042 41043 41050
intro 41051
mp 1408 5376 41052
intro 41053
imp 410 89
all 41055
spec 1404 1 5376
spec 1403 5 41057
imp 3498 89
all 41059
imp 41060 89
spec 41059 1 5376
mp 411 5376 20000
mp 280 5376 5376
intro 41064
dne 41065
intro 41066
mp 413 41063 41067
intro 41068
mp 416 41062 41069
intro 41070
mp 41061 5376 41071
intro 41072
gen 41073
mp 41056 41058 41074
intro 41075
dne 41076
mp 1408 5376 41077
intro 41078
mp 265 41054 41079
intro 41080
dne 41081
gen 41082
gen 41083
mp 1410 41018 41084
intro 41085
imp 28177 89
all 41087
imp 41088 89
spec 1404 5 5376
spec 41089 1 41090
imp 3449 89
all 41092
imp 41093 89
imp 1932 89
all 41095
imp 41096 89
spec 41095 5 5376
spec 3430 1 5376
mp 1397 41099 5376
intro 41100
mp 3432 41098 41101
intro 41102
mp 41097 5376 41103
intro 41104
gen 41105
mp 1399 5376 41106
intro 41107
dne 41108
mp 41094 5376 41109
intro 41110
gen 41111
mp 1402 41091 41112
intro 41113
dne 41114
gen 41115
gen 41116
mp 1405 41086 41117
intro 41118
imp 425 41089
all 41120
all 41121
imp 11548 41089
imp 1897 1370
imp 41124 89
imp 41125 89
all 41126
imp 41127 89
imp 1380 1909
imp 1863 41129
imp 41130 89
imp 41128 41131
imp 41132 89
imp 41133 89
imp 1338 41134
imp 41135 89
imp 41136 89
imp 1882 41137
imp 41138 89
imp 41139 89
all 41140
imp 41141 89
imp 41142 89
all 41143
imp 41144 89
imp 425 41145
all 41146
spec 41147 208 5376
spec 41123 1 41148
mp 11544 41149 11730
gen 41150
intro 41151
all 41123
imp 41121 41153
all 41154
imp 11740 1403
all 41156
ind 41121
mp 41157 41158 11763
imp 18917 3143
imp 41160 89
imp 41161 89
all 41162
imp 41163 89
imp 41164 3151
imp 41165 89
imp 41166 89
imp 18424 41167
imp 41168 89
imp 41169 89
imp 28205 41170
imp 41171 89
imp 41172 89
all 41173
imp 41174 89
spec 41087 0 5376
= 64 5
imp 41177 89
imp 29603 41178
imp 41179 89
imp 41180 89
all 41181
imp 41182 89
imp 207 396
imp 389 41184
imp 41185 89
imp 41183 41186
imp 41187 89
imp 41188 89
imp 3189 41189
imp 41190 89
imp 41191 89
imp 29592 41192
imp 41193 89
spec 41173 1 5376
mp 29592 5376 18495
imp 3192 651
imp 41197 89
imp 41198 89
imp 303 41199
imp 41200 89
imp 41201 89
all 41202
imp 41203 89
imp 41204 89
all 41205
imp 41206 89
imp 56 89
imp 41207 41208
imp 41209 89
spec 41181 51 5376
spec 1249 17 5376
mp 41207 5376 41212
mp 56 41213 25640
intro 41214
mp 41210 41211 41215
intro 41216
mp 41183 5376 41217
mp 41185 41218 28373
intro 41219
mp 41188 29644 41220
intro 41221
mp 41191 41196 41222
intro 41223
mp 41194 41195 41224
intro 41225
mp 41175 41176 41226
intro 41227
mp 41089 5376 41228
intro 41229
imp 1897 380
imp 41231 89
imp 41232 89
all 41233
imp 41234 89
imp 390 1909
imp 1863 41236
imp 41237 89
imp 41235 41238
imp 41239 89
imp 41240 89
imp 288 41241
imp 41242 89
imp 41243 89
imp 1882 41244
imp 41245 89
imp 41246 89
all 41247
imp 41248 89
imp 41249 89
all 41250
imp 41251 89
imp 29062 89
all 41253
imp 41254 89
imp 836 41255
spec 41256 1 5376
= 30429 17
imp 41258 89
all 41259
imp 41260 89
spec 30447 5 30449
mp 30437 41262 30480
= 2190 17
imp 41264 89
all 41265
imp 41266 89
= 30429 2086
imp 41268 89
all 41269
imp 41270 89
= 13600 21033
imp 41272 89
all 41273
imp 41274 89
= 21034 5
imp 41276 89
all 41277
imp 41278 89
imp 41279 30445
imp 41275 41280
spec 30509 391 30510
spec 41281 5 41282
= 13600 17243
imp 41284 89
all 41285
imp 41286 89
imp 123 41287
imp 672 41288
imp 1863 41289
all 41290
spec 13617 127 13618
spec 41291 1 41292
spec 30526 1 41293
imp 1335 89
spec 5756 51 5757
mp 41295 41296 5376
mp 1379 41294 41297
= 1381 0
mul0 127
law 41300
subst 41299 0 1 16100 41301
subst 2195 391 0 41302 35412
mp 285 5376 41303
intro 41304
mp 206 41305 28111
intro 41306
mp 7357 28110 41307
mp 676 41298 41308
mp 107 41309 30427
mp 41271 41283 41310
imp 37722 41279
spec 125 391 5376
spec 41312 5 41313
mp 392 41314 5376
mp 41267 41311 41315
mp 41261 41263 41316
mp 425 41257 41317
imp 2661 89
all 41319
imp 41320 89
imp 33242 89
all 41322
imp 41323 89
imp 33305 89
all 41325
imp 41326 89
= 348 0
imp 4766 41328
imp 2404 41328
imp 19663 4787
all 41331
all 41332
imp 41333 32425
imp 41334 89
imp 41335 89
imp 303 41336
imp 41337 89
imp 41338 89
all 41339
imp 41340 89
imp 41341 89
all 41342
imp 41343 89
imp 41344 2611
imp 41345 89
imp 41346 89
all 41347
imp 41348 89
imp 41349 33231
imp 41350 89
imp 41351 89
imp 41330 41352
imp 41353 89
imp 41354 89
imp 41329 41355
imp 41356 89
imp 41357 89
all 41358
imp 41359 89
spec 41325 183 5376
imp 2410 29827
imp 1821 29827
imp 19625 2429
all 41364
all 41365
imp 41366 22572
imp 41367 89
imp 41368 89
imp 303 41369
imp 41370 89
imp 41371 89
all 41372
imp 41373 89
imp 41374 89
all 41375
imp 41376 89
imp 41377 29341
imp 41378 89
imp 41379 89
all 41380
imp 41381 89
imp 1864 2456
imp 2392 41383
imp 41384 89
imp 41382 41385
imp 41386 89
imp 41387 89
imp 41363 41388
imp 41389 89
imp 41390 89
imp 41362 41391
imp 41392 89
spec 41358 5 5376
mp 2410 5376 5376
intro 41395
dne 41396
intro 41397
mp 41362 5376 41398
mp 1821 5376 5376
intro 41400
dne 41401
intro 41402
mp 41363 5376 41403
imp 29910 1838
all 41405
all 41406
= 19786 29915
imp 41408 89
all 41409
imp 41410 89
+ 29920 19784
= 17 41412
imp 41413 89
all 41414
imp 41415 89
imp 41416 89
imp 41411 41417
imp 41418 89
imp 41419 89
imp 41407 41420
imp 41421 89
imp 41422 89
imp 303 41423
imp 41424 89
imp 41425 89
all 41426
imp 41427 89
imp 41428 89
all 41429
imp 41430 89
* 25970 5
= 41432 142
imp 41433 89
imp 41431 41434
imp 41435 89
spec 41380 25970 5376
= 19817 19634
imp 41438 89
all 41439
imp 41440 89
+ 19639 19815
= 17 41442
imp 41443 89
all 41444
imp 41445 89
imp 41446 89
imp 41441 41447
imp 41448 89
imp 41449 89
imp 41366 41450
imp 41451 89
imp 41452 89
imp 303 41453
imp 41454 89
imp 41455 89
all 41456
imp 41457 89
imp 41458 89
all 41459
imp 41460 89
imp 2483 41461
spec 39377 17 39378
spec 41462 1 41463
mp 1897 41464 5376
mp 41431 5376 41465
* 1268 17
= 41467 1
* 476 64
* 304 3383
= 41470 1
= 41470 2451
refl 41469
law 41473
subst 41472 64 127 5376 41474
subst 41471 34462 142 5376 41475
* 1 1425
= 1 41470
* 1 17243
* 5 4506
= 41480 59
refl 41479
law 41482
subst 41481 17243 1425 20607 41483
spec 37001 5 37002
* 1865 5
* 4520 17
= 41487 1761
refl 41486
law 41489
subst 41488 1865 25970 37007 41490
= 1 41487
spec 37014 5 37020
subst 41492 41486 41469 41493 41490
subst 41471 41486 41432 41491 41494
subst 41471 41432 41479 41485 41495
subst 41471 41479 41477 41484 41496
subst 41478 41469 41477 41497 41474
subst 41468 41479 41477 41484 41485
subst 41468 41477 41469 41498 41499
subst 41468 41469 142 41476 41500
mp 41433 41466 41501
intro 41502
mp 41436 41437 41503
intro 41504
mp 41382 5376 41505
= 2451 0
subst 3516 127 0 5376 9316
mul0 476
law 41509
subst 41507 0 127 41508 41510
= 1 39643
refl 34462
law 41513
subst 41512 34462 142 5376 41514
subst 22862 34462 0 41511 41515
mp 1821 5376 41516
intro 41517
mp 390 22405 41518
intro 41519
intro 41520
mp 41384 41506 41521
intro 41522
mp 41387 41404 41523
intro 41524
mp 41390 41399 41525
intro 41526
mp 41393 41394 41527
intro 41528
mp 41360 41361 41529
intro 41530
intro 41531
mp 1369 5376 5376
intro 41533
intro 41534
mp 41124 5376 41535
intro 41536
dne 41537
mp 1369 41532 41538
intro 41539
mp 1897 5376 5376
intro 41541
intro 41542
mp 41124 5376 41543
intro 41544
dne 41545
mp 1897 41540 41546
intro 41547
mp 41125 41548 5376
mp 41327 5376 41549
intro 41550
gen 41551
mp 41127 5376 41552
intro 41553
dne 41554
intro 41555
mp 41130 5376 5376
intro 41557
intro 41558
mp 41132 5376 41559
intro 41560
dne 41561
mp 41130 41556 41562
intro 41563
mp 41128 5376 5376
intro 41565
intro 41566
mp 41132 5376 41567
intro 41568
dne 41569
mp 41128 41564 41570
intro 41571
mp 41133 5376 5376
intro 41573
intro 41574
mp 41135 5376 41575
intro 41576
dne 41577
mp 41133 41572 41578
intro 41579
mp 41135 5376 18749
intro 41581
dne 41582
mp 1338 41580 41583
intro 41584
mp 41136 5376 5376
intro 41586
intro 41587
mp 41138 5376 41588
intro 41589
dne 41590
mp 41136 41585 41591
intro 41592
mp 1882 5376 5376
intro 41594
intro 41595
mp 41138 5376 41596
intro 41597
dne 41598
mp 1882 41593 41599
intro 41600
mp 41139 41601 5376
mp 41324 5376 41602
intro 41603
gen 41604
mp 41141 5376 41605
intro 41606
dne 41607
mp 41321 5376 41608
intro 41609
gen 41610
mp 41144 41318 41611
intro 41612
dne 41613
mp 41252 5376 41614
intro 41615
gen 41616
mp 394 5376 41617
intro 41618
dne 41619
mp 41089 5376 41620
intro 41621
mp 396 41230 41622
intro 41623
dne 41624
mp 41089 5376 41625
intro 41626
mp 206 5376 5376
intro 41628
dne 41629
intro 41630
intro 41631
mp 41185 41218 41632
intro 41633
mp 41188 29644 41634
intro 41635
mp 41191 41196 41636
intro 41637
mp 41194 41195 41638
intro 41639
mp 41175 41176 41640
intro 41641
mp 41089 5376 41642
intro 41643
mp 207 41627 41644
intro 41645
dne 41646
mp 41089 5376 41647
intro 41648
imp 1040 251
imp 1379 41650
spec 26382 17 26383
spec 41651 51 41652
mp 389 41653 5376
mp 284 41654 5376
mp 26376 26377 41655
intro 41656
dne 41657
intro 41658
intro 41659
mp 41185 41218 41660
intro 41661
mp 41188 29644 41662
intro 41663
mp 41191 41196 41664
intro 41665
mp 41194 41195 41666
intro 41667
mp 41175 41176 41668
intro 41669
mp 41089 5376 41670
intro 41671
mp 29575 41649 41672
intro 41673
dne 41674
intro 41675
imp 2148 41255
spec 41677 1 5376
mp 836 41678 15816
intro 41679
gen 41680
mp 41147 41676 41681
intro 41682
gen 41683
intro 41684
gen 41685
mp 41155 41159 41686
mp 41122 41152 41687
gen 41688
mp 1405 41119 41689
intro 41690
s 4063
+ 41692 1
= 41693 29915
imp 41694 89
all 41695
imp 41696 89
+ 29920 4063
= 17 41698
imp 41699 89
all 41700
imp 41701 89
imp 41702 89
imp 41697 41703
imp 41704 89
imp 41705 89
imp 30567 41706
imp 41707 89
imp 41708 89
imp 303 41709
imp 41710 89
imp 41711 89
all 41712
imp 41713 89
imp 41714 89
all 41715
imp 41716 89
s 25682
+ 41718 1
= 41719 19634
imp 41720 89
all 41721
imp 41722 89
+ 19639 25682
= 17 41724
imp 41725 89
all 41726
imp 41727 89
imp 41728 89
imp 41723 41729
imp 41730 89
imp 41731 89
imp 40483 41732
imp 41733 89
imp 41734 89
imp 303 41735
imp 41736 89
imp 41737 89
all 41738
imp 41739 89
imp 41740 89
all 41741
imp 41742 89
= 7 798
imp 41744 89
all 41745
imp 41746 89
* 1 798
+ 41748 5
= 476 41749
imp 41750 89
all 41751
imp 41752 89
imp 41753 89
imp 41747 41754
imp 41755 89
imp 41756 323
imp 19625 41757
all 41758
all 41759
imp 41760 89
imp 41731 41761
imp 41762 89
imp 41763 89
all 41764
imp 41765 89
imp 41766 89
all 41767
imp 939 323
imp 19663 41769
all 41770
all 41771
imp 41772 89
imp 32424 41773
imp 41774 89
imp 41775 89
all 41776
imp 41777 89
imp 41778 89
all 41779
imp 41780 89
= 503 1095
imp 41782 89
all 41783
imp 41784 89
imp 41785 89
imp 1093 41786
imp 41787 89
imp 41788 323
imp 1087 41789
all 41790
all 41791
imp 41792 89
imp 1083 41793
imp 41794 89
imp 41795 89
all 41796
imp 41797 89
imp 41798 89
all 41799
imp 41800 89
all 41801
all 41802
spec 1118 5 5376
spec 41803 1 41804
spec 1116 348 41805
spec 41781 2303 41806
s 25707
+ 41808 1
= 41809 19672
imp 41810 89
all 41811
imp 41812 89
+ 19677 25707
= 17 41814
imp 41815 89
all 41816
imp 41817 89
imp 41818 89
imp 41813 41819
imp 41820 89
imp 41821 89
imp 40542 41822
imp 41823 89
imp 41824 89
imp 303 41825
imp 41826 89
imp 41827 89
all 41828
imp 41829 89
imp 41830 89
all 41831
imp 41832 89
imp 3671 1838
all 41834
all 41835
s 25841
+ 41837 1
= 41838 3677
imp 41839 89
all 41840
imp 41841 89
+ 3682 25841
= 17 41843
imp 41844 89
all 41845
imp 41846 89
imp 41847 89
imp 41842 41848
imp 41849 89
imp 41850 89
imp 41836 41851
imp 41852 89
imp 41853 89
imp 303 41854
imp 41855 89
imp 41856 89
all 41857
imp 41858 89
imp 41859 89
all 41860
imp 41861 89
= 127 296
imp 41863 89
all 41864
imp 41865 89
imp 41866 89
imp 294 41867
imp 41868 89
= 350 1654
imp 41870 89
all 41871
imp 41872 89
imp 41873 89
imp 1653 41874
imp 41875 89
imp 32616 41876
imp 19663 41877
all 41878
all 41879
= 127 41814
imp 41881 89
all 41882
imp 41883 89
imp 41884 89
imp 41813 41885
imp 41886 89
imp 41887 89
imp 41880 41888
imp 41889 89
imp 41890 89
imp 41869 41891
imp 41892 89
imp 41893 89
all 41894
imp 41895 89
spec 41860 5 5376
spec 41894 1 5376
= 247 30497
imp 41899 89
all 41900
imp 41901 89
+ 33058 51
= 142 41903
imp 41904 89
all 41905
imp 41906 89
imp 41907 89
imp 41902 41908
imp 41909 89
= 663 577
imp 41911 89
all 41912
imp 41913 89
* 51 142
s 41915
= 7 41916
imp 41917 89
all 41918
imp 41919 89
* 1 41916
+ 41921 5
= 350 41922
imp 41923 89
all 41924
imp 41925 89
imp 41926 89
imp 41920 41927
imp 41928 89
imp 41929 33051
imp 24542 41930
spec 41759 0 5376
spec 41931 51 41932
spec 667 350 5376
mp 41914 41933 41934
mp 41910 41935 5376
mp 303 5376 41936
= 5 304
imp 41938 89
* 328 350
s 41940
= 1341 41941
imp 41942 89
all 41943
imp 41944 89
* 1 41941
+ 41946 1339
= 476 41947
imp 41948 89
all 41949
imp 41950 89
imp 41951 89
imp 41945 41952
imp 41953 89
+ 328 1
= 41955 542
imp 41956 89
all 41957
imp 41958 89
= 3345 504
imp 41960 89
all 41961
imp 41962 89
* 3344 476
s 41964
= 7 41965
imp 41966 89
all 41967
imp 41968 89
* 1 41965
+ 41970 5
= 304 41971
imp 41972 89
all 41973
imp 41974 89
imp 41975 89
imp 41969 41976
imp 41977 89
* 3344 142
s 41979
= 7 41980
imp 41981 89
all 41982
imp 41983 89
* 1 41980
+ 41985 5
= 350 41986
imp 41987 89
all 41988
imp 41989 89
imp 41990 89
imp 41984 41991
imp 41992 89
imp 41978 41993
imp 41963 41994
imp 1102 41756
imp 3671 41996
all 41997
spec 41998 6 5376
spec 41995 26087 41999
= 3345 6
imp 42001 89
all 42002
imp 42003 89
imp 11750 42004
spec 190 6 5376
spec 42005 304 42006
mp 573 42007 5376
mp 41959 42000 42008
* 348 476
s 42010
= 7 42011
imp 42012 89
all 42013
imp 42014 89
* 1 42011
+ 42016 5
= 304 42017
imp 42018 89
all 42019
imp 42020 89
imp 42021 89
imp 42015 42022
imp 42023 89
= 1649 41965
imp 42025 89
all 42026
imp 42027 89
+ 41970 1647
= 304 42029
imp 42030 89
all 42031
imp 42032 89
imp 42033 89
imp 42028 42034
imp 42035 89
imp 42024 42036
imp 18646 42037
* 328 304
s 42039
= 1825 42040
imp 42041 89
all 42042
imp 42043 89
* 1 42040
+ 42045 1823
= 324 42046
imp 42047 89
all 42048
imp 42049 89
imp 42050 89
imp 42044 42051
imp 42052 89
imp 1102 42053
imp 536 42054
all 42055
spec 42056 5 5376
spec 42038 1 42057
mp 573 42058 5376
all 41998
imp 19741 1135
all 42061
all 42062
= 349 504
imp 42064 89
all 42065
imp 42066 89
imp 1029 42024
imp 42067 42068
imp 42063 42069
* 183 503
s 42071
= 7 42072
imp 42073 89
all 42074
imp 42075 89
* 1 42072
+ 42077 5
= 532 42078
imp 42079 89
all 42080
imp 42081 89
imp 42082 89
imp 42076 42083
imp 42084 89
imp 42085 1102
imp 23084 42086
all 42087
all 42088
imp 41756 1102
imp 3671 42090
imp 42089 42091
all 42092
* 183 532
s 42094
= 7 42095
imp 42096 89
all 42097
imp 42098 89
* 1 42095
+ 42100 5
= 478 42101
imp 42102 89
all 42103
imp 42104 89
imp 42105 89
imp 42099 42106
imp 42107 89
imp 42108 1134
imp 924 42109
all 42110
all 42111
imp 939 1134
imp 1142 42113
imp 42112 42114
all 42115
all 42116
* 183 478
s 42118
= 7 42119
imp 42120 89
all 42121
imp 42122 89
* 1 42119
+ 42124 5
= 2413 42125
imp 42126 89
all 42127
imp 42128 89
imp 42129 89
imp 42123 42130
imp 42131 89
= 532 932
imp 42133 89
all 42134
imp 42135 89
imp 42136 89
imp 930 42137
imp 42138 89
imp 42132 42139
imp 924 42140
all 42141
all 42142
= 324 1048
imp 42144 89
all 42145
imp 42146 89
imp 42147 89
imp 1046 42148
imp 42149 89
imp 42150 42085
imp 1142 42151
imp 42143 42152
all 42153
all 42154
all 42155
* 183 2413
s 42157
= 7 42158
imp 42159 89
all 42160
imp 42161 89
* 1 42158
+ 42163 5
= 2801 42164
imp 42165 89
all 42166
imp 42167 89
imp 42168 89
imp 42162 42169
imp 42170 89
imp 42171 939
imp 924 42172
all 42173
all 42174
imp 1149 42108
imp 1142 42176
imp 42175 42177
all 42178
all 42179
all 42180
all 42181
= 2830 1127
imp 42183 89
all 42184
imp 42185 89
imp 42186 89
imp 1125 42187
imp 42188 89
imp 42189 939
imp 924 42190
all 42191
all 42192
= 2413 932
imp 42194 89
all 42195
imp 42196 89
imp 42197 89
imp 930 42198
imp 42199 89
imp 1149 42200
imp 1142 42201
imp 42193 42202
all 42203
all 42204
all 42205
all 42206
all 42207
spec 1158 350 5376
spec 42208 142 42209
spec 42182 127 42210
spec 42156 17 42211
spec 42117 1692 42212
spec 42093 5 42213
spec 42070 1 42214
mp 42060 42215 5376
mp 19625 42216 5376
mp 323 42217 5376
mp 41756 42059 42218
mp 41954 42009 42219
intro 42220
= 25 324
imp 42222 89
all 42223
imp 42224 89
imp 2196 11750
imp 136 42226
spec 225 5 5376
spec 42227 304 42228
spec 15812 304 15813
mp 19625 42230 5376
mp 42225 42229 42231
mp 41939 42232 5376
mp 573 42221 42233
mp 1353 5376 42234
intro 42235
* 17 532
s 42237
+ 42238 1
* 26811 142
s 42240
= 42239 42241
imp 42242 89
all 42243
imp 42244 89
* 1 42241
+ 42246 42237
= 350 42247
imp 42248 89
all 42249
imp 42250 89
imp 42251 89
imp 42245 42252
imp 42253 89
subst 274 5 304 5376 5462
* 19745 142
s 42256
= 1649 42257
imp 42258 89
all 42259
imp 42260 89
* 1 42257
+ 42262 1647
= 350 42263
imp 42264 89
all 42265
imp 42266 89
imp 42267 89
imp 42261 42268
imp 42269 89
s 28465
= 7 42271
imp 42272 89
all 42273
imp 42274 89
* 1 42271
+ 42276 5
= 142 42277
imp 42278 89
all 42279
imp 42280 89
imp 42281 89
imp 42275 42282
imp 42283 89
= 2781 42271
imp 42285 89
all 42286
imp 42287 89
+ 42276 304
= 142 42289
imp 42290 89
all 42291
imp 42292 89
imp 42293 89
imp 42288 42294
imp 42295 89
= 4842 28878
imp 42297 89
all 42298
imp 42299 89
* 1 28878
+ 42301 324
= 350 42302
imp 42303 89
all 42304
imp 42305 89
imp 42306 89
imp 42300 42307
imp 42308 89
= 7 28878
imp 42310 89
all 42311
imp 42312 89
+ 42301 5
= 350 42314
imp 42315 89
all 42316
imp 42317 89
imp 42318 89
imp 42313 42319
imp 42320 89
imp 42321 32108
imp 42309 42322
s 28574
= 184 42324
imp 42325 89
all 42326
imp 42327 89
* 1 42324
+ 42329 17
= 476 42330
imp 42331 89
all 42332
imp 42333 89
imp 42334 89
imp 42328 42335
imp 42336 89
= 7 42324
imp 42338 89
all 42339
imp 42340 89
+ 42329 5
= 476 42342
imp 42343 89
all 42344
imp 42345 89
imp 42346 89
imp 42341 42347
imp 42348 89
imp 42349 119
imp 42337 42350
all 42351
= 184 42011
imp 42353 89
all 42354
imp 42355 89
+ 42016 17
= 304 42357
imp 42358 89
all 42359
imp 42360 89
imp 42361 89
imp 42356 42362
imp 42363 89
imp 42024 119
imp 42364 42365
all 42366
all 42367
= 324 875
imp 42369 89
all 42370
imp 42371 89
imp 42372 89
imp 873 42373
imp 42374 89
= 324 1022
imp 42376 89
all 42377
imp 42378 89
imp 42379 89
imp 1021 42380
imp 42381 89
imp 42382 119
imp 42375 42383
all 42384
all 42385
all 42386
spec 1035 127 5376
spec 42387 17 42388
spec 42368 304 42389
spec 42352 476 42390
spec 42323 1 42391
* 542 350
s 42393
= 2781 42394
imp 42395 89
all 42396
imp 42397 89
* 1 42394
+ 42399 304
= 476 42400
imp 42401 89
all 42402
imp 42403 89
imp 42404 89
imp 42398 42405
imp 42406 89
= 4842 542
imp 42408 89
all 42409
imp 42410 89
= 8238 504
imp 42412 89
all 42413
imp 42414 89
* 504 476
s 42416
= 7 42417
imp 42418 89
all 42419
imp 42420 89
* 1 42417
+ 42422 5
= 304 42423
imp 42424 89
all 42425
imp 42426 89
imp 42427 89
imp 42421 42428
imp 42429 89
imp 42430 42321
imp 42415 42431
spec 41998 304 5376
spec 42432 476 42433
spec 107 1692 5376
mp 42411 42434 42435
mp 42407 42436 5376
mp 42296 42392 42437
= 184 838
imp 42439 89
all 42440
imp 42441 89
* 1 838
+ 42443 17
= 350 42444
imp 42445 89
all 42446
imp 42447 89
imp 42448 89
imp 42442 42449
imp 42450 89
subst 42451 5 304 5376 5376
mp 42284 42438 42452
subst 42270 476 1 42453 5376
subst 42254 304 5 42255 42454
mp 1353 5376 42455
intro 42456
mp 41939 42236 42457
intro 42458
dne 42459
intro 42460
intro 42461
gen 42462
gen 42463
mp 40483 5376 42464
mp 41731 42465 5376
intro 42466
mp 41734 41937 42467
intro 42468
mp 41737 41898 42469
intro 42470
mp 41896 41897 42471
intro 42472
intro 42473
mp 41760 5376 5376
intro 42475
intro 42476
mp 41762 5376 42477
intro 42478
dne 42479
mp 41760 42474 42480
intro 42481
mp 41731 5376 5376
intro 42483
intro 42484
mp 41762 5376 42485
intro 42486
dne 42487
mp 41731 42482 42488
intro 42489
mp 41763 42490 5376
mp 41862 5376 42491
intro 42492
gen 42493
mp 41765 5376 42494
intro 42495
dne 42496
mp 41833 5376 42497
intro 42498
gen 42499
mp 41768 41807 42500
intro 42501
dne 42502
intro 42503
mp 1083 5376 5376
intro 42505
intro 42506
mp 1287 5376 42507
intro 42508
dne 42509
mp 1083 42504 42510
intro 42511
mp 1286 5376 5376
intro 42513
intro 42514
mp 1287 5376 42515
intro 42516
dne 42517
mp 1286 42512 42518
intro 42519
mp 1288 5376 5376
intro 42521
intro 42522
mp 1290 5376 42523
intro 42524
dne 42525
mp 1288 42520 42526
intro 42527
mp 1290 5376 33002
intro 42529
dne 42530
mp 303 42528 42531
intro 42532
mp 1291 42533 5376
mp 41743 5376 42534
intro 42535
gen 42536
mp 1293 5376 42537
intro 42538
dne 42539
mp 41717 5376 42540
intro 42541
gen 42542
mp 1296 5376 42543
intro 42544
dne 42545
intro 42546
gen 42547
gen 42548
gen 42549
mp 1331 41691 42550
intro 42551
* 540 17
+ 42553 1
= 42554 163
imp 42555 89
all 42556
imp 42557 89
= 1256 42553
imp 42559 89
all 42560
imp 42561 89
* 351 127
= 1561 42563
imp 42564 89
all 42565
imp 42566 89
+ 42563 1
= 42568 5
imp 42569 89
all 42570
imp 42571 89
= 1561 5
imp 42573 89
all 42574
imp 42575 89
imp 42572 42576
imp 42567 42577
= 40098 17
imp 42579 89
all 42580
imp 42581 89
= 40098 5
imp 42583 89
all 42584
imp 42585 89
imp 123 42586
imp 42582 42587
all 42588
s 163
spec 140 42590 5376
spec 42589 9278 42591
spec 42578 70 42592
+ 161 51
+ 42594 1
= 42595 42553
imp 42596 89
all 42597
imp 42598 89
= 1256 42594
imp 42600 89
all 42601
imp 42602 89
+ 1559 51
= 1561 42604
imp 42605 89
all 42606
imp 42607 89
+ 42604 1
= 42609 5
imp 42610 89
all 42611
imp 42612 89
imp 42613 42576
imp 42608 42614
+ 163 51
spec 42589 42616 42591
spec 42615 9278 42617
= 42590 42616
= 1255 1
imp 42620 42576
spec 125 42590 5376
spec 42621 42616 42622
+ 51 3204
= 1 42594
= 42594 1
+ 3204 51
+ 2303 1
+ 1 2303
= 42628 42629
spec 15 3204 5376
spec 42630 51 42631
= 42594 4175
refl 42616
law 42634
subst 42633 163 3204 31566 42635
subst 42626 42627 42624 42632 42636
subst 42625 42616 42624 42637 42635
s 3204
+ 2303 51
= 1 42640
= 42640 1
+ 3204 0
s 42643
+ 2303 0
s 42645
= 42646 208
add0 3204
law 42648
refl 42644
law 42650
subst 42647 42643 3204 42649 42651
addS 3204 0
law 42653
subst 42642 42644 42639 42652 42654
refl 42627
law 42656
subst 42641 42627 42639 42655 42657
= 1255 208
refl 42590
law 42660
subst 42659 163 3204 31566 42661
subst 42620 42639 42627 42658 42662
subst 42620 42627 42624 42632 42663
subst 42620 42624 42616 42638 42664
mp 42619 42623 42665
mp 42603 42618 42666
+ 161 17
+ 42668 1
= 42669 42553
imp 42670 89
all 42671
imp 42672 89
= 42595 42668
imp 42674 89
all 42675
imp 42676 89
+ 1559 127
= 42609 42678
imp 42679 89
all 42680
imp 42681 89
+ 42678 1
= 42683 5
imp 42684 89
all 42685
imp 42686 89
imp 42687 42613
imp 42682 42688
+ 4899 51
+ 42690 1
= 42691 17
imp 42692 89
all 42693
imp 42694 89
= 42691 5
imp 42696 89
all 42697
imp 42698 89
imp 123 42699
imp 42695 42700
all 42701
+ 163 5
spec 140 42616 5376
spec 42702 42703 42704
spec 42689 9278 42705
= 162 161
imp 42707 89
all 42708
imp 42709 89
= 4977 1559
imp 42711 89
all 42712
imp 42713 89
+ 1559 5
= 42609 42715
imp 42716 89
all 42717
imp 42718 89
imp 676 42719
imp 42714 42720
= 4900 4899
imp 42722 89
all 42723
imp 42724 89
+ 4899 17
+ 42726 1
= 42727 22427
imp 42728 89
all 42729
imp 42730 89
imp 123 42731
imp 42725 42732
all 42733
= 16195 127
imp 42735 89
all 42736
imp 42737 89
+ 22428 1
= 42739 150
imp 42740 89
all 42741
imp 42742 89
imp 123 42743
imp 42738 42744
all 42745
all 42746
spec 159 163 5376
spec 42747 163 42748
spec 42734 51 42749
spec 42721 5 42750
spec 107 163 5376
mp 42710 42751 42752
mp 672 42753 5376
mp 42677 42706 42754
= 42703 9278
= 42668 1
imp 42757 42687
spec 125 42703 5376
spec 42758 9278 42759
+ 5 3204
= 1 42553
= 42553 1
* 20194 5
* 15001 17
= 42765 1
+ 289 163
+ 13598 161
= 42768 1
+ 5 163
+ 17 161
= 42771 25
refl 42770
law 42773
subst 42772 163 3204 31566 42774
+ 1 161
= 42768 42776
refl 42767
law 42778
subst 42777 289 5 30750 42779
subst 42769 42770 42761 42775 42780
* 15001 1
+ 55 1381
= 42782 42783
spec 25168 127 25169
spec 42784 5 42785
subst 42766 42767 42761 42781 42786
= 42553 1761
refl 9278
law 42789
subst 42788 348 20194 20251 42790
subst 42763 42764 42761 42787 42791
subst 42762 9278 42761 42792 42790
+ 3204 5
spec 42630 5 42631
= 42668 42
refl 42703
law 42797
subst 42796 163 3204 31566 42798
subst 42757 42794 42761 42795 42799
subst 42757 42761 9278 42793 42800
mp 42756 42760 42801
mp 42673 42755 42802
mp 42599 42667 42803
mp 42562 42593 42804
= 42568 2086
imp 42806 89
all 42807
imp 42808 89
imp 136 42809
imp 5476 42810
* 577 17
+ 42812 1
= 42813 2054
imp 42814 89
all 42815
imp 42816 89
imp 123 42817
imp 5648 42818
all 42819
+ 28462 1
= 42821 163
imp 42822 89
all 42823
imp 42824 89
imp 123 42825
imp 19737 42826
all 42827
all 42828
spec 172 348 5376
spec 42829 17 42830
spec 42820 5 42831
spec 42811 1 42832
mp 1254 42833 5376
mp 123 42834 5376
mp 42558 42805 42835
intro 42836
intro 42837
intro 42838
gen 42839
gen 42840
gen 42841
gen 42842
mp 1267 42552 42843
intro 42844
= 51 296
imp 42846 89
all 42847
imp 42848 89
imp 42849 89
imp 294 42850
imp 42851 89
= 51 316
imp 42853 89
all 42854
imp 42855 89
imp 42856 89
imp 314 42857
imp 42858 89
s 3244
+ 42860 1
= 42861 330
imp 42862 89
all 42863
imp 42864 89
+ 335 3244
= 51 42866
imp 42867 89
all 42868
imp 42869 89
imp 42870 89
imp 42865 42871
imp 42872 89
imp 42859 42873
imp 647 42874
all 42875
all 42876
imp 42852 89
imp 42877 42878
imp 42879 89
imp 42880 89
imp 42852 42881
imp 42882 89
imp 42883 89
all 42884
imp 42885 89
spec 1247 51 5376
s 25130
= 247 42888
imp 42889 89
all 42890
imp 42891 89
* 1 42888
+ 42893 51
= 51 42894
imp 42895 89
all 42896
imp 42897 89
imp 42898 89
imp 42892 42899
imp 42900 89
* 183 51
s 42902
= 7 42903
imp 42904 89
all 42905
imp 42906 89
* 1 42903
+ 42908 5
= 51 42909
imp 42910 89
all 42911
imp 42912 89
imp 42913 89
imp 42907 42914
imp 42915 89
+ 42639 1
* 328 51
s 42918
= 42917 42919
imp 42920 89
all 42921
imp 42922 89
* 1 42919
+ 42924 3204
= 51 42925
imp 42926 89
all 42927
imp 42928 89
imp 42929 89
imp 42923 42930
imp 42931 89
imp 42916 42932
imp 647 42933
all 42934
all 42935
imp 42901 89
imp 42936 42937
imp 42938 89
imp 42939 89
imp 42901 42940
imp 42941 89
spec 42884 51 5376
+ 246 0
= 42944 42888
spec 42890 0 5376
= 42944 1
+ 51 51
= 1 42888
= 42888 1
= 1 42948
= 42948 1
+ 51 0
s 42953
= 42954 208
add0 51
law 42956
refl 42954
law 42958
subst 42955 42953 51 42957 42959
addS 51 0
law 42961
subst 42952 42954 246 42960 42962
refl 42948
law 42964
subst 42951 42948 246 42963 42965
= 42888 208
refl 42888
law 42968
subst 42967 25130 51 25142 42969
subst 42950 246 42948 42966 42970
subst 42949 42888 42948 42971 42969
+ 42948 0
add0 42948
law 42974
= 42944 18508
refl 42944
law 42977
subst 42976 246 42948 42966 42978
subst 42947 42973 42948 42975 42979
subst 42947 42948 42888 42972 42980
mp 42945 42946 42981
intro 42982
mp 42892 5376 42983
* 0 42888
+ 42985 51
= 51 42986
spec 42896 0 5376
= 1 42986
= 42986 1
+ 0 51
spec 3 51 5376
= 42986 4175
= 42985 1
* 0 42948
spec 49 42948 5376
= 42985 48
refl 42985
law 42998
subst 42997 42888 42948 42971 42999
subst 42994 42995 0 42996 43000
refl 42986
law 43002
subst 42993 42985 0 43001 43003
subst 42990 42991 51 42992 43004
subst 42989 42986 51 43005 43003
mp 42987 42988 43006
intro 43007
mp 42898 42984 43008
intro 43009
mp 42901 5376 43010
= 2 17
imp 43012 89
all 43013
imp 43014 89
= 349 0
imp 43016 89
all 43017
imp 43018 89
imp 112 11750
imp 43019 43020
spec 19471 0 19472
spec 43021 5 43022
mp 647 43023 5376
spec 112 5 5376
mp 43015 43024 43025
mp 19457 19458 43026
intro 43027
dne 43028
intro 43029
intro 43030
gen 43031
gen 43032
mp 42936 5376 43033
mp 42901 43034 43010
intro 43035
mp 42939 43011 43036
intro 43037
mp 42942 42943 43038
intro 43039
mp 42886 42887 43040
intro 43041
gen 43042
mp 1250 42845 43043
intro 43044
imp 2736 89
all 43046
imp 43047 89
imp 1218 43048
all 43049
imp 2723 89
all 43051
imp 43052 89
ind 1218
spec 43051 51 5376
mp 662 43055 5376
intro 43056
mp 43053 43054 43057
imp 32343 89
all 43059
imp 43060 89
spec 43059 58 5376
s 42563
+ 43063 1
= 43064 29915
imp 43065 89
all 43066
imp 43067 89
+ 29920 42563
= 17 43069
imp 43070 89
all 43071
imp 43072 89
imp 43073 89
imp 43068 43074
imp 43075 89
imp 43076 89
imp 32308 43077
imp 43078 89
imp 43079 89
imp 303 43080
imp 43081 89
imp 43082 89
all 43083
imp 43084 89
imp 43085 89
all 43086
imp 43087 89
imp 2750 43088
spec 1214 5 5376
spec 43089 1 43090
mp 1174 43091 5376
mp 1212 43062 43092
intro 43093
mp 43061 5376 43094
intro 43095
gen 43096
mp 1217 5376 43097
intro 43098
dne 43099
intro 43100
gen 43101
mp 43050 43058 43102
mp 1219 43045 43103
intro 43104
* 351 142
s 43106
+ 43107 1
= 43108 29915
imp 43109 89
all 43110
imp 43111 89
+ 29920 43106
= 17 43113
imp 43114 89
all 43115
imp 43116 89
imp 43117 89
imp 43112 43118
imp 43119 89
imp 43120 89
imp 32308 43121
imp 43122 89
imp 43123 89
imp 303 43124
imp 43125 89
imp 43126 89
all 43127
imp 43128 89
imp 43129 89
all 43130
imp 43131 89
* 577 350
s 43133
+ 43134 1
= 43135 19634
imp 43136 89
all 43137
imp 43138 89
+ 19639 43133
= 17 43140
imp 43141 89
all 43142
imp 43143 89
imp 43144 89
imp 43139 43145
imp 43146 89
imp 43147 89
imp 22559 43148
imp 43149 89
imp 43150 89
imp 303 43151
imp 43152 89
imp 43153 89
all 43154
imp 43155 89
imp 43156 89
all 43157
imp 43158 89
imp 43147 41761
imp 43160 89
imp 43161 89
all 43162
imp 43163 89
imp 43164 89
all 43165
* 348 17
spec 41781 43167 41806
* 1692 476
s 43169
+ 43170 1
= 43171 19672
imp 43172 89
all 43173
imp 43174 89
+ 19677 43169
= 17 43176
imp 43177 89
all 43178
imp 43179 89
imp 43180 89
imp 43175 43181
imp 43182 89
imp 43183 89
imp 32412 43184
imp 43185 89
imp 43186 89
imp 303 43187
imp 43188 89
imp 43189 89
all 43190
imp 43191 89
imp 43192 89
all 43193
imp 43194 89
* 542 304
s 43196
+ 43197 1
= 43198 3677
imp 43199 89
all 43200
imp 43201 89
+ 3682 43196
= 17 43203
imp 43204 89
all 43205
imp 43206 89
imp 43207 89
imp 43202 43208
imp 43209 89
imp 43210 89
imp 3674 43211
imp 43212 89
imp 43213 89
imp 303 43214
imp 43215 89
imp 43216 89
all 43217
imp 43218 89
imp 43219 89
all 43220
imp 43221 89
= 350 490
imp 43223 89
all 43224
imp 43225 89
imp 43226 89
imp 489 43227
imp 43228 89
imp 32616 43229
imp 19663 43230
all 43231
all 43232
= 127 43176
imp 43234 89
all 43235
imp 43236 89
imp 43237 89
imp 43175 43238
imp 43239 89
imp 43240 89
imp 43233 43241
imp 43242 89
imp 43243 89
imp 41869 43244
imp 43245 89
imp 43246 89
all 43247
imp 43248 89
spec 43220 5 5376
spec 43247 1 5376
= 485 41941
imp 43252 89
all 43253
imp 43254 89
+ 41946 483
= 476 43256
imp 43257 89
all 43258
imp 43259 89
imp 43260 89
imp 43255 43261
imp 43262 89
spec 41995 58 41999
mp 41959 43264 42008
= 32735 41965
imp 43266 89
all 43267
imp 43268 89
+ 41970 9278
= 304 43270
imp 43271 89
all 43272
imp 43273 89
imp 43274 89
imp 43269 43275
imp 43276 89
imp 42024 43277
imp 18646 43278
= 485 42040
imp 43280 89
all 43281
imp 43282 89
+ 42045 483
= 324 43284
imp 43285 89
all 43286
imp 43287 89
imp 43288 89
imp 43283 43289
imp 43290 89
imp 1102 43291
imp 536 43292
all 43293
spec 43294 5 5376
spec 43279 1 43295
mp 573 43296 5376
mp 41756 43297 42218
mp 43263 43265 43298
intro 43299
mp 573 43300 42233
mp 497 5376 43301
intro 43302
* 6 17
s 43304
+ 43305 1
= 43306 42241
imp 43307 89
all 43308
imp 43309 89
+ 42246 43304
= 350 43311
imp 43312 89
all 43313
imp 43314 89
imp 43315 89
imp 43310 43316
imp 43317 89
+ 506 1
= 43319 42257
imp 43320 89
all 43321
imp 43322 89
+ 42262 505
= 350 43324
imp 43325 89
all 43326
imp 43327 89
imp 43328 89
imp 43323 43329
imp 43330 89
subst 43331 476 1 42453 5376
subst 43318 304 5 42255 43332
mp 497 5376 43333
intro 43334
mp 41939 43303 43335
intro 43336
dne 43337
intro 43338
intro 43339
gen 43340
gen 43341
mp 22559 5376 43342
mp 43147 43343 5376
intro 43344
mp 43150 41937 43345
intro 43346
mp 43153 43251 43347
intro 43348
mp 43249 43250 43349
intro 43350
intro 43351
mp 43160 5376 42477
intro 43353
dne 43354
mp 41760 43352 43355
intro 43356
mp 43147 5376 5376
intro 43358
intro 43359
mp 43160 5376 43360
intro 43361
dne 43362
mp 43147 43357 43363
intro 43364
mp 43161 43365 5376
mp 43222 5376 43366
intro 43367
gen 43368
mp 43163 5376 43369
intro 43370
dne 43371
mp 43195 5376 43372
intro 43373
gen 43374
mp 43166 43168 43375
intro 43376
dne 43377
intro 43378
mp 1164 5376 42507
intro 43380
dne 43381
mp 1083 43379 43382
intro 43383
mp 1162 5376 5376
intro 43385
intro 43386
mp 1164 5376 43387
intro 43388
dne 43389
mp 1162 43384 43390
intro 43391
mp 1165 5376 5376
intro 43393
intro 43394
mp 1167 5376 43395
intro 43396
dne 43397
mp 1165 43392 43398
intro 43399
mp 1167 5376 33002
intro 43401
dne 43402
mp 303 43400 43403
intro 43404
mp 1168 43405 5376
mp 43159 5376 43406
intro 43407
gen 43408
mp 1170 5376 43409
intro 43410
dne 43411
mp 43132 5376 43412
intro 43413
gen 43414
mp 1173 5376 43415
intro 43416
dne 43417
intro 43418
gen 43419
gen 43420
mp 1215 43105 43421
intro 43422
s 25058
= 7 43424
imp 43425 89
all 43426
imp 43427 89
* 1 43424
+ 43429 5
= 324 43430
imp 43431 89
all 43432
imp 43433 89
imp 43434 89
imp 43428 43435
imp 43436 89
imp 43437 89
all 43438
imp 1134 89
all 43440
imp 43441 89
= 532 316
imp 43443 89
all 43444
imp 43445 89
imp 43446 89
imp 314 43447
imp 43448 89
imp 43449 89
all 43450
imp 43451 89
all 43452
spec 761 476 5376
spec 43453 350 43454
spec 43442 5 43455
= 184 43424
imp 43457 89
all 43458
imp 43459 89
+ 43429 17
= 324 43461
imp 43462 89
all 43463
imp 43464 89
imp 43465 89
imp 43460 43466
imp 43467 89
* 540 324
s 43469
= 7 43470
imp 43471 89
all 43472
imp 43473 89
* 1 43470
+ 43475 5
= 503 43476
imp 43477 89
all 43478
imp 43479 89
imp 43480 89
imp 43474 43481
imp 43482 89
* 540 476
s 43484
= 184 43485
imp 43486 89
all 43487
imp 43488 89
* 1 43485
+ 43490 17
= 304 43491
imp 43492 89
all 43493
imp 43494 89
imp 43495 89
imp 43489 43496
imp 43497 89
= 7 43485
imp 43499 89
all 43500
imp 43501 89
+ 43490 5
= 304 43503
imp 43504 89
all 43505
imp 43506 89
imp 43507 89
imp 43502 43508
imp 43509 89
imp 43510 119
imp 43498 43511
* 351 304
s 43513
= 184 43514
imp 43515 89
all 43516
imp 43517 89
* 1 43514
+ 43519 17
= 324 43520
imp 43521 89
all 43522
imp 43523 89
imp 43524 89
imp 43518 43525
imp 43526 89
= 7 43514
imp 43528 89
all 43529
imp 43530 89
+ 43519 5
= 324 43532
imp 43533 89
all 43534
imp 43535 89
imp 43536 89
imp 43531 43537
imp 43538 89
imp 43539 119
imp 43527 43540
all 43541
* 348 324
s 43543
= 184 43544
imp 43545 89
all 43546
imp 43547 89
* 1 43544
+ 43549 17
= 503 43550
imp 43551 89
all 43552
imp 43553 89
imp 43554 89
imp 43548 43555
imp 43556 89
= 7 43544
imp 43558 89
all 43559
imp 43560 89
+ 43549 5
= 503 43562
imp 43563 89
all 43564
imp 43565 89
imp 43566 89
imp 43561 43567
imp 43568 89
imp 43569 119
imp 43557 43570
all 43571
all 43572
= 532 875
imp 43574 89
all 43575
imp 43576 89
imp 43577 89
imp 873 43578
imp 43579 89
= 532 1022
imp 43581 89
all 43582
imp 43583 89
imp 43584 89
imp 1021 43585
imp 43586 89
imp 43587 119
imp 43580 43588
all 43589
all 43590
all 43591
spec 1035 350 5376
spec 43592 142 43593
spec 43573 17 43594
spec 43542 1 43595
spec 43512 5 43596
= 541 350
imp 43598 89
all 43599
imp 43600 89
imp 43483 43510
imp 43601 43602
imp 1087 42086
all 43604
spec 43605 17 5376
spec 43603 1 43606
mp 19462 43607 5376
mp 43437 43608 5376
mp 32734 43597 43609
mp 32898 43610 5376
subst 43483 1 5 43611 5376
mp 43468 5376 43612
intro 43613
gen 43614
mp 43439 43456 43615
intro 43616
dne 43617
intro 43618
intro 43619
intro 43620
gen 43621
gen 43622
gen 43623
gen 43624
gen 43625
gen 43626
gen 43627
mp 1159 43423 43628
intro 43629
imp 789 255
imp 676 43631
all 43632
+ 9953 1
= 43634 5
imp 43635 89
all 43636
imp 43637 89
imp 43638 89
imp 43633 43639
imp 43640 89
imp 43641 89
imp 676 43642
imp 43643 89
imp 43644 89
all 43645
+ 17387 1
= 43647 5
imp 43648 89
all 43649
imp 43650 89
imp 43651 89
imp 713 43652
imp 43653 89
imp 43654 89
imp 676 43655
imp 43656 89
imp 43657 89
all 43658
imp 43659 89
spec 723 128 5376
spec 43660 5 43661
imp 1134 323
imp 308 43663
all 43664
all 43665
imp 43666 89
imp 1518 43667
imp 43668 89
imp 43669 89
all 43670
imp 43671 89
imp 43672 89
all 43673
imp 43674 89
imp 1102 1055
imp 1087 43676
all 43677
all 43678
imp 43679 89
all 43680
imp 4576 255
imp 676 43682
all 43683
imp 1134 1055
imp 308 43685
all 43686
all 43687
imp 43688 89
all 43689
imp 43690 89
imp 9345 43691
imp 43684 43692
imp 676 43693
imp 42085 1055
imp 924 43695
all 43696
all 43697
imp 43698 89
all 43699
imp 43700 89
imp 20137 43701
imp 713 43702
imp 676 43703
all 43704
= 478 932
imp 43706 89
all 43707
imp 43708 89
imp 43709 89
imp 930 43710
imp 43711 89
imp 43712 1055
imp 924 43713
all 43714
all 43715
imp 43716 89
all 43717
imp 43718 89
imp 12486 43719
imp 713 43720
imp 676 43721
all 43722
all 43723
spec 1068 142 5376
spec 43724 127 43725
spec 43705 17 43726
spec 43694 1 43727
mp 676 43728 5376
mp 43633 43729 5376
= 1740 9953
imp 43731 89
all 43732
imp 43733 89
= 1815 17387
imp 43735 89
all 43736
imp 43737 89
imp 43651 9345
imp 43738 43739
imp 123 20137
imp 38463 43741
all 43742
spec 140 142 5376
spec 43743 14877 43744
spec 43740 1 43745
= 14877 14877
spec 43732 5 5376
refl 14877
law 43749
mp 43747 43748 43750
intro 43751
mp 43734 43746 43752
mp 43638 43753 5376
mp 5754 43730 43754
imp 42085 323
imp 573 43756
all 43757
all 43758
imp 43759 89
imp 4048 43760
imp 43761 89
imp 43762 89
all 43763
imp 43764 89
imp 43765 89
all 43766
imp 43767 89
= 541 43063
imp 43769 89
all 43770
imp 43771 89
* 1 43063
+ 43773 142
= 5 43774
imp 43775 89
all 43776
imp 43777 89
imp 43778 89
imp 43772 43779
imp 43780 89
= 142 41749
imp 43782 89
all 43783
imp 43784 89
imp 43785 89
imp 41747 43786
imp 43787 89
= 127 41749
imp 43789 89
all 43790
imp 43791 89
imp 43792 89
imp 41747 43793
imp 43794 89
imp 43788 43795
imp 308 43796
all 43797
all 43798
imp 43799 89
imp 43781 43800
imp 43801 89
imp 43802 89
all 43803
imp 4576 273
imp 676 43805
all 43806
imp 4936 910
imp 676 43808
all 43809
* 577 142
s 43811
= 184 43812
imp 43813 89
all 43814
imp 43815 89
* 1 43812
+ 43817 17
= 5 43818
imp 43819 89
all 43820
imp 43821 89
imp 43822 89
imp 43816 43823
imp 43824 89
= 350 932
imp 43826 89
all 43827
imp 43828 89
imp 43829 89
imp 930 43830
imp 43831 89
imp 43832 946
imp 573 43833
all 43834
all 43835
imp 43836 89
imp 43825 43837
imp 43838 89
imp 43839 89
all 43840
imp 43841 89
imp 710 43842
imp 43810 43843
imp 906 43844
imp 710 793
imp 676 43846
all 43847
= 5 32891
imp 43849 89
all 43850
imp 43851 89
imp 43852 89
imp 32890 43853
imp 43854 89
= 476 1095
imp 43856 89
all 43857
imp 43858 89
imp 43859 89
imp 1093 43860
imp 43861 89
= 127 1095
imp 43863 89
all 43864
imp 43865 89
imp 43866 89
imp 1093 43867
imp 43868 89
imp 43862 43869
imp 924 43870
all 43871
all 43872
imp 43873 89
imp 43855 43874
imp 43875 89
imp 43876 89
all 43877
imp 43878 89
imp 789 43879
imp 43848 43880
imp 785 43881
all 43882
spec 962 1 5376
spec 961 5 43884
spec 43883 127 43885
spec 43845 17 43886
mp 672 43887 5376
mp 43807 43888 5376
= 43647 17
imp 43890 89
all 43891
imp 43892 89
= 128 17387
imp 43894 89
all 43895
imp 43896 89
= 143 17151
imp 43898 89
all 43899
imp 43900 89
= 17152 5
imp 43902 89
all 43903
imp 43904 89
imp 43905 1040
imp 43901 43906
spec 19424 9953 19425
spec 43907 5 43908
= 25730 9953
spec 43895 350 5376
spec 6301 350 6302
mp 43910 43911 43912
intro 43913
mp 43897 43909 43914
mp 43893 43915 5376
mp 132 43889 43916
imp 42108 323
imp 1688 43918
all 43919
all 43920
imp 43921 89
imp 25934 43922
imp 43923 89
imp 43924 89
all 43925
imp 43926 89
imp 43927 89
all 43928
imp 43929 89
spec 43928 1 5376
imp 1134 43795
imp 308 43932
all 43933
all 43934
imp 43935 89
imp 43781 43936
imp 43937 89
spec 43763 17 5376
mp 43781 5376 5376
= 350 42017
imp 43941 89
all 43942
imp 43943 89
imp 43944 89
imp 42015 43945
imp 43946 89
= 142 42017
imp 43948 89
all 43949
imp 43950 89
imp 43951 89
imp 42015 43952
imp 43953 89
imp 43947 43954
imp 18626 43955
= 350 1095
imp 43957 89
all 43958
imp 43959 89
imp 43960 89
imp 1093 43961
imp 43962 89
imp 43862 43963
imp 1688 43964
all 43965
spec 43966 5 5376
spec 43956 1 43967
mp 308 43968 5376
* 348 503
s 43970
= 7 43971
imp 43972 89
all 43973
imp 43974 89
* 1 43971
+ 43976 5
= 532 43977
imp 43978 89
all 43979
imp 43980 89
imp 43981 89
imp 43975 43982
imp 43983 89
imp 43984 43947
imp 18626 43985
imp 42108 43862
imp 1688 43987
all 43988
spec 43989 5 5376
spec 43986 1 43990
mp 308 43991 5376
mp 1134 43992 5376
mp 43788 43969 43993
intro 43994
intro 43995
gen 43996
gen 43997
mp 43935 43940 43998
intro 43999
mp 43938 43939 44000
intro 44001
mp 43765 43931 44002
intro 44003
intro 44004
mp 43799 5376 5376
intro 44006
intro 44007
mp 43801 5376 44008
intro 44009
dne 44010
mp 43799 44005 44011
intro 44012
intro 43940
intro 44014
mp 43801 5376 44015
intro 44016
dne 44017
mp 43781 44013 44018
intro 44019
mp 43802 44020 5376
mp 43930 5376 44021
intro 44022
gen 44023
mp 43804 43917 44024
intro 44025
dne 44026
mp 43768 5376 44027
intro 44028
gen 44029
mp 43681 43755 44030
intro 44031
dne 44032
intro 44033
mp 43638 5376 5376
intro 44035
intro 44036
mp 43640 5376 44037
intro 44038
dne 44039
mp 43638 44034 44040
intro 44041
mp 43633 5376 5376
intro 44043
intro 44044
mp 43640 5376 44045
intro 44046
dne 44047
mp 43633 44042 44048
intro 44049
mp 43641 5376 5376
intro 44051
intro 44052
mp 43643 5376 44053
intro 44054
dne 44055
mp 43641 44050 44056
intro 44057
intro 30748
intro 44059
mp 43643 5376 44060
intro 44061
dne 44062
mp 676 44058 44063
intro 44064
mp 43644 44065 5376
mp 43675 5376 44066
intro 44067
gen 44068
mp 43646 43662 44069
intro 44070
dne 44071
gen 44072
gen 44073
gen 44074
gen 44075
mp 1119 43630 44076
intro 44077
imp 1102 43795
imp 2237 44079
all 44080
all 44081
imp 44082 89
all 44083
imp 44084 89
imp 710 44085
all 44086
spec 44086 5 5376
mp 35551 44088 35569
intro 44089
= 184 540
imp 44091 89
all 44092
imp 44093 89
imp 44094 44079
all 44095
all 44096
imp 44097 89
all 44098
imp 44099 89
imp 836 44100
imp 44086 44101
all 44102
imp 647 1056
all 44104
all 44105
imp 44106 89
all 44107
imp 44108 89
imp 43015 44109
ind 44086
= 0 316
imp 44112 89
all 44113
imp 44114 89
imp 44115 89
imp 314 44116
imp 44117 89
imp 41756 44118
imp 647 44119
all 44120
all 44121
spec 44107 0 5376
mp 44122 44123 43033
intro 44124
intro 44125
mp 44110 44111 44126
= 184 351
imp 44128 89
all 44129
imp 44130 89
imp 1134 946
imp 44131 44132
all 44133
all 44134
imp 44135 89
all 44136
imp 44137 89
imp 42024 89
all 44139
imp 1102 89
all 44141
imp 44142 89
= 503 316
imp 44144 89
all 44145
imp 44146 89
imp 44147 89
imp 314 44148
imp 44149 89
imp 44150 89
all 44151
imp 44152 89
all 44153
spec 761 350 5376
spec 44154 142 44155
spec 44143 5 44156
imp 42085 43869
imp 1178 44158
all 44159
all 44160
imp 44161 89
all 44162
imp 44163 89
* 540 350
s 44165
= 184 44166
imp 44167 89
all 44168
imp 44169 89
* 1 44166
+ 44171 17
= 5 44172
imp 44173 89
all 44174
imp 44175 89
imp 44176 89
imp 44170 44177
imp 44178 89
imp 43963 43869
imp 1087 44180
all 44181
all 44182
imp 44183 89
imp 44179 44184
imp 44185 89
imp 44186 89
all 44187
imp 4576 2288
imp 676 44189
all 44190
* 351 476
s 44192
= 184 44193
imp 44194 89
all 44195
imp 44196 89
* 1 44193
+ 44198 17
= 5 44199
imp 44200 89
all 44201
imp 44202 89
imp 44203 89
imp 44197 44204
imp 44205 89
= 476 1127
imp 44207 89
all 44208
imp 44209 89
imp 44210 89
imp 1125 44211
imp 44212 89
= 127 1127
imp 44214 89
all 44215
imp 44216 89
imp 44217 89
imp 1125 44218
imp 44219 89
imp 44213 44220
imp 308 44221
all 44222
all 44223
imp 44224 89
imp 44206 44225
imp 44226 89
imp 44227 89
all 44228
imp 44229 89
imp 4576 44230
imp 44191 44231
imp 4563 44232
imp 710 2678
imp 676 44234
all 44235
= 5 43461
imp 44237 89
all 44238
imp 44239 89
imp 44240 89
imp 43460 44241
imp 44242 89
= 304 42078
imp 44244 89
all 44245
imp 44246 89
imp 44247 89
imp 42076 44248
imp 44249 89
= 127 42078
imp 44251 89
all 44252
imp 44253 89
imp 44254 89
imp 42076 44255
imp 44256 89
imp 44250 44257
imp 924 44258
all 44259
all 44260
imp 44261 89
imp 44243 44262
imp 44263 89
imp 44264 89
all 44265
imp 44266 89
imp 4936 44267
imp 44236 44268
imp 4894 44269
all 44270
= 324 932
imp 44272 89
all 44273
imp 44274 89
imp 44275 89
imp 930 44276
imp 44277 89
imp 44278 946
imp 924 44279
all 44280
all 44281
imp 44282 89
imp 920 44283
imp 44284 89
imp 44285 89
all 44286
imp 44287 89
imp 710 44288
imp 913 44289
imp 906 44290
all 44291
all 44292
spec 962 5 5376
spec 44293 127 44294
spec 44271 17 44295
spec 44233 1 44296
mp 785 44297 5376
imp 16231 2288
imp 676 44299
spec 44300 1 5376
mp 676 44301 5376
= 143 476
imp 44303 89
all 44304
imp 44305 89
imp 5754 123
imp 17381 44307
spec 139 127 30267
spec 44308 350 44309
mp 789 44310 5376
mp 44306 44311 5376
mp 4936 44302 44312
intro 44313
intro 44314
gen 44315
mp 796 44298 44316
= 2406 142
imp 44318 89
all 44319
imp 44320 89
imp 12486 123
imp 42225 44322
spec 139 476 30267
spec 44323 127 44324
* 540 304
s 44326
= 7 44327
imp 44328 89
all 44329
imp 44330 89
* 1 44327
+ 44332 5
= 324 44333
imp 44334 89
all 44335
imp 44336 89
imp 44337 89
imp 44331 44338
imp 44339 89
imp 44340 4841
imp 1134 12635
all 44342
imp 43449 12768
all 44344
all 44345
spec 967 476 5376
spec 44346 350 44347
spec 44343 17 44348
spec 44341 1 44349
mp 42024 44350 5376
mp 16231 44325 44351
mp 44321 44352 5376
mp 789 44317 44353
imp 42108 44220
imp 29910 44355
all 44356
all 44357
imp 44358 89
all 44359
imp 44360 89
spec 44359 1 5376
imp 22391 89
= 349 304
imp 44364 89
all 44365
imp 44366 89
= 476 43562
imp 44368 89
all 44369
imp 44370 89
imp 44371 89
imp 43561 44372
imp 44373 89
= 142 43562
imp 44375 89
all 44376
imp 44377 89
imp 44378 89
imp 43561 44379
imp 44380 89
imp 44374 44381
imp 44367 44382
= 350 42078
imp 44384 89
all 44385
imp 44386 89
imp 44387 89
imp 42076 44388
imp 44389 89
imp 44250 44390
imp 573 44391
all 44392
spec 44393 5 5376
spec 44383 1 44394
mp 1087 44395 5376
* 348 532
s 44397
= 7 44398
imp 44399 89
all 44400
imp 44401 89
* 1 44398
+ 44403 5
= 478 44404
imp 44405 89
all 44406
imp 44407 89
imp 44408 89
imp 44402 44409
imp 44410 89
imp 44411 44374
imp 44367 44412
imp 42132 44250
imp 573 44414
all 44415
spec 44416 5 5376
spec 44413 1 44417
mp 1087 44418 5376
mp 42085 44419 5376
mp 43963 44396 44420
intro 44421
spec 42227 350 42228
spec 15812 350 15813
mp 1178 44424 5376
mp 4873 44423 44425
mp 44363 44426 5376
mp 1087 44422 44427
mp 43869 5376 44428
intro 44429
* 6 324
s 44431
= 184 44432
imp 44433 89
all 44434
imp 44435 89
* 1 44432
+ 44437 17
= 142 44438
imp 44439 89
all 44440
imp 44441 89
imp 44442 89
imp 44436 44443
imp 44444 89
subst 274 5 350 5376 5462
* 577 503
s 44447
= 7 44448
imp 44449 89
all 44450
imp 44451 89
* 1 44448
+ 44453 5
= 532 44454
imp 44455 89
all 44456
imp 44457 89
imp 44458 89
imp 44452 44459
imp 44460 89
* 1692 324
s 44462
= 7 44463
imp 44464 89
all 44465
imp 44466 89
* 1 44463
+ 44468 5
= 142 44469
imp 44470 89
all 44471
imp 44472 89
imp 44473 89
imp 44467 44474
imp 44475 89
= 541 44448
imp 44477 89
all 44478
imp 44479 89
+ 44453 142
= 532 44481
imp 44482 89
all 44483
imp 44484 89
imp 44485 89
imp 44480 44486
imp 44487 89
* 1692 532
s 44489
= 502 44490
imp 44491 89
all 44492
imp 44493 89
* 1 44490
+ 44495 350
= 478 44496
imp 44497 89
all 44498
imp 44499 89
imp 44500 89
imp 44494 44501
imp 44502 89
= 7 44490
imp 44504 89
all 44505
imp 44506 89
+ 44495 5
= 478 44508
imp 44509 89
all 44510
imp 44511 89
imp 44512 89
imp 44507 44513
imp 44514 89
imp 44515 6261
imp 44503 44516
* 542 478
s 44518
= 184 44519
imp 44520 89
all 44521
imp 44522 89
* 1 44519
+ 44524 17
= 2413 44525
imp 44526 89
all 44527
imp 44528 89
imp 44529 89
imp 44523 44530
imp 44531 89
= 7 44519
imp 44533 89
all 44534
imp 44535 89
+ 44524 5
= 2413 44537
imp 44538 89
all 44539
imp 44540 89
imp 44541 89
imp 44536 44542
imp 44543 89
imp 44544 119
imp 44532 44545
all 44546
* 348 2413
s 44548
= 184 44549
imp 44550 89
all 44551
imp 44552 89
* 1 44549
+ 44554 17
= 2801 44555
imp 44556 89
all 44557
imp 44558 89
imp 44559 89
imp 44553 44560
imp 44561 89
= 7 44549
imp 44563 89
all 44564
imp 44565 89
+ 44554 5
= 2801 44567
imp 44568 89
all 44569
imp 44570 89
imp 44571 89
imp 44566 44572
imp 44573 89
imp 44574 119
imp 44562 44575
all 44576
all 44577
= 2830 875
imp 44579 89
all 44580
imp 44581 89
imp 44582 89
imp 873 44583
imp 44584 89
= 2830 1022
imp 44586 89
all 44587
imp 44588 89
imp 44589 89
imp 1021 44590
imp 44591 89
imp 44592 119
imp 44585 44593
all 44594
all 44595
all 44596
spec 1035 503 5376
spec 44597 324 44598
spec 44578 350 44599
spec 44547 127 44600
spec 44517 1 44601
mp 44488 44602 5376
mp 44461 44603 5376
subst 44476 127 1 44604 5376
intro 44605
* 6 532
s 44607
= 184 44608
imp 44609 89
all 44610
imp 44611 89
* 1 44608
+ 44613 17
= 478 44614
imp 44615 89
all 44616
imp 44617 89
imp 44618 89
imp 44612 44619
imp 44620 89
subst 2679 350 5 44446 8198
subst 44621 5 350 44622 5376
mp 44461 44606 44623
subst 44445 350 5 44446 44624
mp 43869 5376 44625
intro 44626
mp 44363 44430 44627
intro 44628
dne 44629
intro 44630
intro 44631
gen 44632
gen 44633
mp 44161 44362 44634
intro 44635
intro 44636
mp 44183 5376 5376
intro 44638
intro 44639
mp 44185 5376 44640
intro 44641
dne 44642
mp 44183 44637 44643
intro 44644
mp 44179 5376 5376
intro 44646
intro 44647
mp 44185 5376 44648
intro 44649
dne 44650
mp 44179 44645 44651
intro 44652
mp 44186 44653 5376
mp 44361 5376 44654
intro 44655
gen 44656
mp 44188 44354 44657
intro 44658
dne 44659
mp 44164 5376 44660
intro 44661
gen 44662
mp 44140 44157 44663
intro 44664
dne 44665
mp 44138 5376 44666
intro 44667
gen 44668
mp 44084 30678 44669
intro 44670
dne 44671
intro 44672
= 25 183
imp 44674 89
all 44675
imp 44676 89
imp 201 123
imp 44677 44678
spec 139 208 30267
spec 44679 17 44680
spec 117 1 5376
mp 117 44681 44682
mp 836 44683 5376
mp 710 44673 44684
intro 44685
intro 44686
gen 44687
mp 44103 44127 44688
mp 44087 44090 44689
intro 44690
intro 44691
intro 44692
gen 44693
gen 44694
gen 44695
gen 44696
mp 1069 44078 44697
intro 44698
+ 883 5
= 44700 350
imp 44701 89
all 44702
imp 44703 89
imp 44704 89
imp 1021 44705
imp 44706 89
+ 883 17
= 44708 350
imp 44709 89
all 44710
imp 44711 89
imp 44712 89
imp 873 44713
imp 44714 89
= 349 44166
imp 44716 89
all 44717
imp 44718 89
* 44166 1
+ 44720 127
= 44721 476
imp 44722 89
all 44723
imp 44724 89
imp 44725 89
imp 44719 44726
imp 44727 89
= 7 44166
imp 44729 89
all 44730
imp 44731 89
+ 44720 5
= 44733 476
imp 44734 89
all 44735
imp 44736 89
imp 44737 89
imp 44732 44738
imp 44739 89
imp 44740 2195
imp 44728 44741
* 44193 1
+ 44743 17
= 44744 304
imp 44745 89
all 44746
imp 44747 89
imp 44748 89
imp 44197 44749
imp 44750 89
= 7 44193
imp 44752 89
all 44753
imp 44754 89
+ 44743 5
= 44756 304
imp 44757 89
all 44758
imp 44759 89
imp 44760 89
imp 44755 44761
imp 44762 89
imp 44763 119
imp 44751 44764
all 44765
= 992 324
imp 44767 89
all 44768
imp 44769 89
imp 44770 89
imp 991 44771
imp 44772 89
= 730 324
imp 44774 89
all 44775
imp 44776 89
imp 44777 89
imp 728 44778
imp 44779 89
imp 44780 119
imp 44773 44781
all 44782
all 44783
spec 1011 142 5376
spec 44784 309 44785
spec 44766 5 44786
spec 44742 1 44787
+ 44171 5
= 476 44789
imp 44790 89
all 44791
imp 44792 89
imp 44793 89
imp 44732 44794
imp 44795 89
imp 44796 44740
* 926 1
+ 44798 5
= 44799 304
imp 44800 89
all 44801
imp 44802 89
imp 44803 89
imp 930 44804
imp 44805 89
imp 939 44806
all 44807
= 324 316
imp 44809 89
all 44810
imp 44811 89
imp 44812 89
imp 314 44813
imp 44814 89
= 744 324
imp 44816 89
all 44817
imp 44818 89
imp 44819 89
imp 314 44820
imp 44821 89
imp 44815 44822
all 44823
all 44824
spec 1016 142 5376
spec 44825 127 44826
spec 44808 17 44827
spec 44797 5 44828
mp 882 44829 5376
mp 44715 44788 44830
spec 44797 1 44828
mp 1029 44832 5376
mp 44707 44831 44833
intro 44834
intro 44835
gen 44836
gen 44837
gen 44838
gen 44839
gen 44840
mp 1036 44699 44841
intro 44842
mp 314 5376 5376
intro 44844
intro 44845
mp 322 5376 44846
intro 44847
dne 44848
mp 314 5376 44849
mp 320 5376 5376
intro 44851
intro 44852
mp 322 5376 44853
intro 44854
dne 44855
spec 44710 1 5376
* 841 5
+ 44858 17
= 44859 1
subst 3613 142 316 5376 7708
= 44859 42
= 883 874
spec 66 310 5376
spec 44863 1 44864
refl 744
law 44866
subst 44862 743 315 44865 44867
subst 44860 316 142 44861 44868
mp 745 44857 44869
intro 44870
mp 44712 5376 44871
intro 44872
gen 44873
mp 319 44856 44874
intro 44875
dne 44876
mp 748 44850 44877
intro 44878
intro 44879
gen 44880
gen 44881
gen 44882
gen 44883
mp 1017 44843 44884
intro 44885
imp 978 89
all 44887
+ 973 17
= 974 44889
= 14382 4103
imp 44891 18598
spec 32185 17 32186
spec 44892 973 44893
+ 32449 142
= 44895 1
+ 32437 127
+ 32449 127
= 44897 44898
= 349 351
imp 44900 89
all 44901
imp 44902 89
= 541 577
imp 44904 89
all 44905
imp 44906 89
+ 352 127
= 44908 476
+ 32437 142
= 44910 476
imp 44911 219
imp 44909 44912
imp 44907 44913
= 502 1692
imp 44915 89
all 44916
imp 44917 89
+ 578 142
= 44919 304
* 577 1
+ 44921 350
= 44922 304
imp 44923 219
imp 44920 44924
imp 44918 44925
all 44926
= 4937 542
imp 44928 89
all 44929
imp 44930 89
+ 1693 350
= 44932 324
* 1692 1
+ 44934 17
= 44935 324
imp 44936 219
imp 44933 44937
imp 44931 44938
all 44939
all 44940
= 541 504
imp 44942 89
all 44943
imp 44944 89
+ 543 127
= 44946 503
* 542 1
+ 44948 17
= 44949 503
imp 44950 219
imp 44947 44951
imp 44945 44952
all 44953
all 44954
all 44955
all 36290
spec 986 350 5376
spec 44957 142 44958
spec 44956 17 44959
spec 44941 127 44960
spec 44927 1 44961
spec 44914 5 44962
mp 44903 44963 5376
mp 978 44964 5376
mp 975 44965 5376
mp 123 16066 44966
= 502 577
imp 44968 89
all 44969
imp 44970 89
= 44895 476
= 44897 476
imp 44973 710
imp 44972 44974
imp 44971 44975
= 4937 1692
imp 44977 89
all 44978
imp 44979 89
+ 578 350
= 44981 304
+ 44921 142
= 44983 304
imp 44984 219
imp 44982 44985
imp 44980 44986
all 44987
= 2781 542
imp 44989 89
all 44990
imp 44991 89
+ 1693 476
= 44993 324
imp 44994 44937
imp 44992 44995
all 44996
all 44997
spec 44956 127 44959
spec 44998 17 44999
spec 44988 5 45000
spec 44976 1 45001
mp 972 45002 5376
mp 975 45003 5376
mp 978 45004 5376
mp 219 44967 45005
subst 274 5 1 45006 5462
subst 258 1 5 45007 15391
refl 44889
law 45009
subst 44899 5 1 45008 45010
= 1 44908
refl 977
law 45013
subst 45012 977 350 5376 45014
subst 15124 977 44889 45011 45015
subst 44896 350 44889 45016 5376
mp 44890 44894 45017
mp 18578 5376 45018
intro 45019
gen 45020
mp 44888 5376 45021
intro 45022
dne 45023
mp 37 5376 45024
intro 45025
gen 45026
mp 995 5376 45027
intro 45028
dne 45029
intro 45030
mp 1003 5376 5376
intro 45032
intro 45033
mp 1005 5376 45034
intro 45035
dne 45036
mp 1003 45031 45037
intro 45038
mp 728 5376 5376
intro 45040
intro 45041
mp 1005 5376 45042
intro 45043
dne 45044
mp 728 45039 45045
intro 45046
mp 1006 45047 5376
intro 45048
mp 996 5376 5376
intro 45050
intro 45051
mp 998 5376 45052
intro 45053
dne 45054
mp 996 45049 45055
intro 45056
intro 38295
intro 45058
mp 998 5376 45059
intro 45060
dne 45061
mp 991 45057 45062
intro 45063
mp 999 45064 5376
intro 45065
intro 45066
gen 45067
gen 45068
gen 45069
gen 45070
mp 1012 44886 45071
intro 45072
s 44895
+ 45074 1
= 45075 44895
imp 45076 89
all 45077
imp 45078 89
spec 196 974 5376
+ 44908 1
= 45081 44895
imp 45082 89
all 45083
imp 45084 89
= 45075 44908
imp 45086 89
all 45087
imp 45088 89
+ 32928 350
s 45090
+ 45091 1
+ 42812 142
= 45092 45093
imp 45094 89
all 45095
imp 45096 89
+ 45093 1
= 45098 5
imp 45099 89
all 45100
imp 45101 89
= 45092 5
imp 45103 89
all 45104
imp 45105 89
imp 45102 45106
imp 45097 45107
* 1692 142
+ 45109 476
s 45110
+ 45111 1
= 45112 17
imp 45113 89
all 45114
imp 45115 89
= 45112 5
imp 45117 89
all 45118
imp 45119 89
imp 123 45120
imp 45116 45121
all 45122
s 974
spec 140 45124 5376
spec 45123 977 45125
spec 45108 974 45126
+ 32449 351
+ 45128 1
= 45129 44908
imp 45130 89
all 45131
imp 45132 89
= 45075 45128
imp 45134 89
all 45135
imp 45136 89
+ 32928 577
= 45092 45138
imp 45139 89
all 45140
imp 45141 89
+ 45138 1
= 45143 5
imp 45144 89
all 45145
imp 45146 89
imp 45147 45106
imp 45142 45148
+ 973 540
spec 45123 45150 45125
spec 45149 977 45151
+ 32449 540
+ 45153 1
= 45154 45128
imp 45155 89
all 45156
imp 45157 89
= 45075 45153
imp 45159 89
all 45160
imp 45161 89
+ 32928 351
= 45092 45163
imp 45164 89
all 45165
imp 45166 89
+ 45163 1
= 45168 5
imp 45169 89
all 45170
imp 45171 89
imp 45172 45106
imp 45167 45173
+ 973 348
spec 45123 45175 45125
spec 45174 45150 45176
= 45124 45175
= 45074 1
imp 45179 45106
spec 125 45124 5376
spec 45180 45175 45181
= 1 45153
addS 973 127
law 45184
refl 45175
law 45186
subst 45183 45175 45124 45185 45187
mp 45178 45182 45188
mp 45162 45177 45189
+ 32449 1
= 45191 32449
imp 45192 89
all 45193
imp 45194 89
+ 32928 1
= 45196 32928
imp 45197 89
all 45198
imp 45199 89
+ 32928 5
= 45168 45201
imp 45202 89
all 45203
imp 45204 89
imp 19227 45205
imp 45200 45206
+ 45109 1
= 45208 45109
imp 45209 89
all 45210
imp 45211 89
+ 45109 17
+ 45213 1
+ 45109 5
= 45214 45215
imp 45216 89
all 45217
imp 45218 89
imp 123 45219
imp 45212 45220
all 45221
+ 42393 1
= 45223 127
imp 45224 89
all 45225
imp 45226 89
+ 42393 17
+ 45228 1
= 45229 150
imp 45230 89
all 45231
imp 45232 89
imp 123 45233
imp 45227 45234
all 45235
all 45236
spec 159 973 5376
spec 45237 973 45238
spec 45222 348 45239
spec 45207 540 45240
spec 107 973 5376
mp 45195 45241 45242
mp 972 45243 5376
mp 45158 45190 45244
mp 45137 45152 45245
+ 352 1
= 45247 44908
imp 45248 89
all 45249
imp 45250 89
= 45129 352
imp 45252 89
all 45253
imp 45254 89
= 45143 42812
imp 45256 89
all 45257
imp 45258 89
= 42813 5
imp 45260 89
all 45261
imp 45262 89
imp 45263 45147
imp 45259 45264
+ 45109 1692
+ 45266 1
= 45267 17
imp 45268 89
all 45269
imp 45270 89
= 45267 5
imp 45272 89
all 45273
imp 45274 89
imp 123 45275
imp 45271 45276
all 45277
spec 140 45150 5376
spec 45278 976 45279
spec 45265 977 45280
* 351 183
+ 45282 1
= 45283 352
imp 45284 89
all 45285
imp 45286 89
= 45129 45282
imp 45288 89
all 45289
imp 45290 89
* 577 348
= 45143 45292
imp 45293 89
all 45294
imp 45295 89
+ 45292 1
= 45297 5
imp 45298 89
all 45299
imp 45300 89
imp 45301 45147
imp 45296 45302
* 540 6
spec 45278 45304 45279
spec 45303 976 45305
= 45150 45304
= 45128 1
imp 45308 45147
spec 125 45150 5376
spec 45309 45304 45310
= 1 45282
mulS 540 5
law 45313
refl 45304
law 45315
subst 45312 45304 45150 45314 45316
mp 45307 45311 45317
mp 45291 45306 45318
= 45297 578
imp 45320 89
all 45321
imp 45322 89
imp 11750 45323
imp 27253 45324
= 2781 1692
imp 45326 89
all 45327
imp 45328 89
= 42821 1693
imp 45330 89
all 45331
imp 45332 89
imp 123 45333
imp 45329 45334
all 45335
* 542 17
+ 45337 1
= 45338 163
imp 45339 89
all 45340
imp 45341 89
imp 123 45342
imp 20405 45343
all 45344
all 45345
spec 172 540 5376
spec 45346 540 45347
spec 45336 6 45348
spec 45325 1 45349
mp 27249 45350 27258
mp 201 45351 5376
mp 45287 45319 45352
mp 45255 45281 45353
= 977 977
spec 45249 17 5376
mp 45355 45356 45014
intro 45357
mp 45251 45354 45358
mp 45133 45246 45359
mp 45089 45127 45360
= 977 974
= 44908 1
imp 45363 45102
spec 125 977 5376
spec 45364 974 45365
= 1 44895
refl 974
law 45368
subst 45367 974 350 5376 45369
subst 45363 350 974 45370 5376
mp 45362 45366 45371
mp 45085 45361 45372
mp 45079 45080 45373
intro 45374
mp 201 45375 21138
intro 45376
dne 45377
intro 45378
intro 45379
intro 45380
gen 45381
gen 45382
gen 45383
gen 45384
gen 45385
gen 45386
mp 987 45073 45387
intro 45388
+ 5 315
= 45390 142
spec 17379 315 5376
* 5 841
+ 17 45393
= 45394 1
spec 16160 315 16161
subst 45395 316 142 44861 45396
mp 45391 45392 45397
intro 45398
mp 17381 5376 45399
intro 45400
gen 45401
mp 319 44856 45402
intro 45403
dne 45404
intro 45405
gen 45406
gen 45407
gen 45408
gen 45409
mp 968 45389 45410
intro 45411
s 36314
* 45413 1
* 44166 17
s 45415
= 45414 45416
imp 45417 89
all 45418
imp 45419 89
imp 2148 45420
all 45421
imp 45422 89
all 45423
imp 219 793
imp 676 45425
all 45426
* 6 476
s 45428
* 45429 1
* 42011 17
s 45431
= 45430 45432
imp 45433 89
all 45434
imp 45435 89
imp 836 45436
all 45437
imp 45438 89
all 45439
imp 45440 89
imp 45427 45441
imp 785 45442
spec 855 17 5376
spec 45443 5 45444
mp 906 45445 5376
mp 913 45446 5376
+ 44171 127
= 5 45448
imp 45449 89
all 45450
imp 45451 89
imp 45452 89
imp 44719 45453
imp 45454 89
imp 1102 43869
imp 1087 45456
all 45457
all 45458
imp 45459 89
imp 45455 45460
imp 45461 89
imp 45462 89
all 45463
imp 45464 89
s 44858
* 840 350
+ 45467 17
* 45466 45468
+ 350 45469
= 45470 875
imp 45471 89
all 45472
imp 45473 89
imp 45474 89
imp 873 45475
imp 45476 89
* 44193 127
s 45478
* 44192 304
+ 45480 142
* 45479 45481
+ 304 45482
= 45483 932
imp 45484 89
all 45485
imp 45486 89
imp 45487 89
imp 930 45488
imp 45489 89
imp 939 45490
imp 924 45491
all 45492
all 45493
imp 45494 89
imp 45477 45495
imp 45496 89
s 743
* 309 142
+ 45499 5
* 45498 45500
+ 142 45501
spec 45463 45502 5376
= 25 840
imp 45504 89
all 45505
imp 45506 89
imp 136 15811
spec 190 5 5376
spec 45508 309 45509
= 143 840
imp 45511 89
all 45512
imp 45513 89
imp 5754 136
imp 17970 45515
spec 19063 127 19064
spec 45516 309 45517
mp 16144 45518 5376
+ 41915 1
= 45520 840
imp 45521 89
all 45522
imp 45523 89
= 143 41915
imp 45525 89
all 45526
imp 45527 89
* 51 350
= 1740 45529
imp 45530 89
all 45531
imp 45532 89
+ 45529 1
= 45534 5
imp 45535 89
all 45536
imp 45537 89
imp 45538 5754
imp 45533 45539
spec 9348 30496 9350
spec 45540 309 45541
= 127 30496
spec 19398 30496 19399
= 1 41915
spec 56 127 5376
refl 30496
law 45547
subst 45545 30496 127 45546 45548
mp 45543 45544 45549
mp 45528 45542 45550
= 45534 973
imp 45552 89
all 45553
imp 45554 89
imp 5754 45555
imp 32539 45556
+ 13598 1
= 45558 352
imp 45559 89
all 45560
imp 45561 89
imp 123 45562
imp 27319 45563
all 45564
= 45558 163
imp 45566 89
all 45567
imp 45568 89
imp 123 45569
imp 906 45570
all 45571
all 45572
spec 172 51 5376
spec 45573 183 45574
spec 45565 127 45575
spec 45557 127 45576
mp 29826 45577 32548
mp 17745 45578 17940
mp 45524 45551 45579
mp 45514 45519 45580
mp 45507 45510 45581
mp 873 5376 45582
* 1 45500
+ 45584 142
* 45585 310
+ 45586 5
= 45502 45587
spec 45472 45585 5376
s 883
* 45590 45468
+ 350 45591
* 1 45468
+ 45593 350
* 45594 841
+ 45595 17
= 45592 45596
s 44720
* 44165 476
+ 45599 5
* 45598 45600
+ 476 45601
* 1 45600
+ 45603 476
* 45604 44166
+ 45605 5
= 45602 45606
all 45607
s 44743
* 44192 17
+ 45610 5
* 45609 45611
+ 17 45612
* 1 45611
+ 45614 17
* 45615 44193
+ 45616 5
= 45613 45617
all 45618
all 45619
spec 868 309 5376
spec 45620 142 45621
spec 45608 5 45622
spec 45597 1 45623
mp 45588 45589 45624
intro 45625
mp 45474 45583 45626
intro 45627
mp 45477 5376 45628
= 44798 45482
imp 45630 89
all 45631
imp 45632 89
* 43424 1
= 45634 5
imp 45635 89
all 45636
imp 45637 89
= 17186 43461
imp 45639 89
all 45640
imp 45641 89
imp 45642 89
imp 43460 45643
imp 45644 89
imp 45638 45645
imp 43468 45646
+ 45599 127
* 45416 45648
= 184 43470
imp 45650 89
all 45651
imp 45652 89
+ 43475 17
= 503 45654
imp 45655 89
all 45656
imp 45657 89
imp 45658 89
imp 45653 45659
imp 45660 89
* 43470 1
= 45662 5
imp 45663 89
all 45664
imp 45665 89
= 6264 45654
imp 45667 89
all 45668
imp 45669 89
imp 45670 89
imp 45653 45671
imp 45672 89
imp 45666 45673
imp 45661 45674
all 45675
= 184 43971
imp 45677 89
all 45678
imp 45679 89
+ 43976 17
= 532 45681
imp 45682 89
all 45683
imp 45684 89
imp 45685 89
imp 45680 45686
imp 45687 89
* 43971 1
= 45689 5
imp 45690 89
all 45691
imp 45692 89
= 6191 45681
imp 45694 89
all 45695
imp 45696 89
imp 45697 89
imp 45680 45698
imp 45699 89
imp 45693 45700
imp 45688 45701
all 45702
all 45703
= 478 875
imp 45705 89
all 45706
imp 45707 89
imp 45708 89
imp 873 45709
imp 45710 89
= 6189 875
imp 45712 89
all 45713
imp 45714 89
imp 45715 89
imp 873 45716
imp 45717 89
imp 887 45718
imp 45711 45719
all 45720
all 45721
all 45722
spec 901 476 5376
spec 45723 350 45724
spec 45704 5 45725
spec 45676 1 45726
spec 45647 45649 45727
mp 939 45728 5376
= 44798 45479
imp 45730 89
all 45731
imp 45732 89
* 577 304
s 45734
* 45735 142
s 45736
= 45634 45737
imp 45738 89
all 45739
imp 45740 89
* 45737 5
= 45634 45742
imp 45743 89
all 45744
imp 45745 89
imp 45741 45746
= 45662 17
imp 45748 89
all 45749
imp 45750 89
= 45662 69
imp 45752 89
all 45753
imp 45754 89
imp 45751 45755
all 45756
spec 695 45413 5376
spec 45757 45416 45758
spec 45747 45648 45759
* 6 304
s 45761
* 45762 1
= 45763 45737
imp 45764 89
all 45765
imp 45766 89
imp 4749 45767
spec 45768 5 5376
mp 924 45769 5376
mp 45733 45760 45770
mp 45633 45729 45771
intro 45772
intro 45773
gen 45774
gen 45775
mp 45494 45629 45776
intro 45777
mp 45497 45503 45778
intro 45779
mp 45465 5376 45780
intro 45781
gen 45782
mp 45424 45447 45783
intro 45784
dne 45785
intro 45786
intro 45787
intro 45788
gen 45789
gen 45790
gen 45791
gen 45792
mp 963 45412 45793
intro 45794
mp 873 5376 5376
intro 45796
intro 45797
mp 881 5376 45798
intro 45799
dne 45800
mp 873 5376 45801
mp 879 5376 5376
intro 45803
intro 45804
mp 881 5376 45805
intro 45806
dne 45807
= 25255 45448
imp 45809 89
all 45810
imp 45811 89
= 44720 17
imp 45813 89
all 45814
+ 44198 142
= 5565 45816
imp 45817 89
all 45818
imp 45819 89
* 8 44166
+ 45821 127
= 25255 45822
spec 45818 8 5376
* 18 44193
+ 45825 142
= 4103 45826
* 5 44166
+ 45828 127
subst 2397 476 45829 5376 13688
* 17 44193
+ 45831 142
+ 45832 1
= 45833 45826
* 44193 5
= 1 45835
refl 44720
law 45837
subst 45836 44720 17 5376 45838
subst 1969 17 44720 45839 17955
+ 45832 45835
= 45841 1
* 1 35286
* 5 35286
+ 1220 127
+ 45844 45845
+ 5 45846
+ 19617 45847
+ 45843 45848
+ 1 45849
= 1 45826
= 45826 1
+ 45844 1220
+ 5 45853
+ 19617 45854
+ 45843 45855
+ 1 45856
+ 45857 127
* 5 27852
* 17 27852
+ 45860 20509
+ 17 45861
+ 1425 45862
+ 45859 45863
+ 5 45864
+ 45865 142
= 45866 1
+ 45856 127
+ 1 45868
+ 45864 142
+ 5 45870
= 45871 8
= 45870 1
+ 45855 127
+ 45843 45874
+ 45863 142
+ 45859 45876
+ 45859 1
= 45877 45878
= 45876 1
+ 45854 127
+ 19617 45881
+ 45862 142
+ 1425 45883
= 45884 19597
= 45883 1
+ 45853 127
+ 5 45887
+ 45861 142
+ 17 45889
= 45890 25
+ 45861 1
+ 20509 1
+ 45860 45893
= 45892 45894
* 127 27858
+ 45896 5
+ 45897 1
+ 45896 8
= 45898 45899
all 45900
spec 23 45844 5376
spec 45901 1220 45902
spec 45895 127 45903
refl 45888
law 45905
subst 45891 45887 45846 45904 45906
+ 45862 1
+ 17 45892
= 45908 45909
spec 6318 45853 6319
spec 45910 127 45911
subst 45886 45888 45847 45907 45912
refl 45882
law 45914
subst 45885 45881 45847 45913 45915
+ 45863 1
+ 1425 45908
= 45917 45918
+ 19602 5
+ 45920 1
+ 19602 8
= 45921 45922
all 45923
spec 23 19617 5376
spec 45924 45854 45925
spec 45919 127 45926
subst 45880 45882 45848 45916 45927
refl 45875
law 45929
subst 45879 45874 45848 45928 45930
+ 45864 1
+ 45859 45917
= 45932 45933
* 17 27858
+ 45935 5
+ 45936 1
+ 45935 8
= 45937 45938
all 45939
spec 23 45843 5376
spec 45940 45855 45941
spec 45934 127 45942
subst 45873 45875 45849 45931 45943
refl 45869
law 45945
subst 45872 45868 45849 45944 45946
+ 45865 1
+ 5 45932
= 45948 45949
spec 22 45856 14989
spec 45950 127 45951
subst 45867 45869 45850 45947 45952
= 45826 14382
= 45825 1
+ 35286 350
+ 51 45956
* 13 45957
+ 27852 476
+ 51 45959
* 6272 45960
= 45961 1
+ 45843 19617
+ 1 45963
+ 45964 45854
+ 45859 1425
+ 5 45966
+ 45967 45862
= 45968 1
+ 45963 45854
+ 1 45970
+ 45966 45862
+ 5 45972
= 45973 8
+ 45966 1
+ 45859 19597
= 45975 45976
spec 45940 19617 45941
spec 45977 45854 45978
refl 45971
law 45980
subst 45974 45970 45856 45979 45981
+ 45967 1
+ 5 45975
= 45983 45984
spec 22 45963 14989
spec 45985 45854 45986
subst 45969 45971 45857 45982 45987
* 1 45957
* 5 45957
+ 45989 45990
* 5 45960
* 17 45960
+ 45992 45993
= 45994 1
+ 45964 45990
+ 45967 45993
= 45997 45983
= 45993 1
* 5 51
* 5 45956
+ 46000 46001
* 17 45959
+ 21307 46003
= 46004 1
+ 5 46001
+ 17 46003
= 46007 25
+ 27852 1
* 17 46009
+ 45860 70
= 46010 46011
* 127 8
+ 163 391
= 46013 46014
all 46015
spec 74 5 5376
spec 46016 35286 46017
spec 46012 350 46018
refl 46006
law 46020
subst 46008 46001 45853 46019 46021
+ 1 46003
= 46004 46023
refl 46002
law 46025
subst 46024 46000 5 39999 46026
subst 46005 46006 45854 46022 46027
* 17 663
+ 21307 70
= 46029 46030
spec 46016 51 46017
spec 46031 45956 46032
subst 45999 46002 45854 46028 46033
refl 45996
law 46035
subst 45998 45990 45854 46034 46036
+ 1 45993
= 45994 46038
= 45992 1
* 1 45956
+ 52 46041
* 5 45959
+ 46000 46043
= 46044 1
+ 1 46041
+ 5 46043
= 46047 8
* 5 46009
+ 45859 59
= 46049 46050
spec 74 1 5376
spec 73 35286 46052
spec 46051 350 46053
refl 46046
law 46055
subst 46048 46041 45963 46054 46056
+ 1 46043
= 46044 46058
spec 53 1 5376
refl 46042
law 46061
subst 46059 52 1 46060 46062
subst 46045 46046 45964 46057 46063
* 5 663
+ 46000 59
= 46065 46066
spec 73 51 46052
spec 46067 45956 46068
subst 46040 46042 45964 46064 46069
refl 45991
law 46071
subst 46039 45989 45964 46070 46072
subst 45995 45996 45965 46037 46073
* 6272 1
+ 59 70
= 46075 46076
spec 80 1 5376
spec 79 5 46078
spec 46077 45957 46079
subst 45962 45991 45965 46074 46080
subst 45962 45965 45857 45988 46081
* 13 44166
* 6272 44193
= 46084 46075
= 44193 1
+ 45956 51
+ 45959 51
= 46088 1
+ 35286 20196
+ 27852 663
+ 51 46009
= 46091 46092
+ 27858 8
+ 5 27870
= 46094 46095
all 46096
spec 34 35286 5376
spec 46097 51 46098
spec 46093 350 46099
+ 35286 15006
+ 27852 13525
= 46102 46009
refl 46101
law 46104
subst 46103 15006 20196 23426 46105
+ 45959 1
+ 27852 1815
= 46107 46108
+ 27858 5
+ 46110 1
= 46111 46094
all 46112
spec 23 35286 5376
spec 46113 350 46114
spec 46109 51 46115
subst 46089 46101 46090 46106 46116
subst 46089 46090 45957 46100 46117
s 45956
= 1 46088
+ 45956 0
s 46121
+ 45959 0
s 46123
= 46124 208
add0 45956
law 46126
refl 46122
law 46128
subst 46125 46121 45956 46127 46129
addS 45956 0
law 46131
subst 46089 46122 46119 46130 46132
refl 46087
law 46134
subst 46120 46087 46119 46133 46135
= 44193 208
= 44192 1
* 15001 350
* 20196 476
= 46140 1
+ 350 35286
spec 23424 35286 23425
+ 45529 35286
+ 13513 27852
+ 1 27852
= 46145 46146
spec 56 350 5376
refl 46144
law 46149
subst 46147 45529 350 46148 46150
* 20196 1
+ 55 1679
= 46152 46153
spec 25168 142 25169
spec 46154 350 46155
subst 46141 46144 46142 46151 46156
subst 46141 46142 45956 46143 46157
= 44192 25970
refl 44165
law 46160
subst 46159 540 15001 20274 46161
subst 46138 46139 45956 46158 46162
refl 44166
law 46164
subst 46137 44165 45956 46163 46165
subst 46086 46119 46087 46136 46166
subst 46086 46087 45957 46118 46167
refl 46083
law 46169
subst 46085 44166 45957 46168 46170
= 45825 44198
refl 45821
law 46173
subst 46172 8 13 23446 46174
subst 45955 46083 45958 46171 46175
subst 45955 45958 45857 46082 46176
refl 45822
law 46178
subst 45954 45821 45857 46177 46179
subst 45852 45858 45850 45953 46180
subst 45851 45822 45850 46181 46179
+ 45847 45964
+ 20509 142
+ 45860 46184
+ 17 46185
+ 46186 45967
= 46187 1
+ 19617 45846
+ 45843 46189
+ 1 46190
+ 5 46191
+ 1425 46185
+ 45859 46193
+ 5 46194
+ 17 46195
= 46196 1
+ 5 46190
+ 1 46198
+ 17 46194
+ 5 46200
= 46201 8
= 46200 1
+ 5 46189
+ 45843 46204
+ 17 46193
+ 45859 46206
= 46207 45878
+ 17 19597
+ 1425 25
= 46209 46210
spec 14753 19617 14754
spec 46211 45846 46212
refl 46205
law 46214
subst 46208 46204 45848 46213 46215
+ 17 45878
+ 45859 25
= 46217 46218
spec 14753 45843 14754
spec 46219 46189 46220
subst 46203 46205 45849 46216 46221
refl 46199
law 46223
subst 46202 46198 45849 46222 46224
spec 32 46190 14755
subst 46197 46199 45850 46225 46226
+ 45846 45964
+ 5 46228
+ 46185 45967
+ 17 46230
= 46231 25
= 46230 1
+ 19617 45845
+ 45843 46234
+ 1 46235
+ 45844 46236
+ 1425 46184
+ 45859 46238
+ 5 46239
+ 45860 46240
= 46241 1
+ 45844 46235
+ 1 46243
+ 45860 46239
+ 5 46245
= 46246 8
= 46245 1
+ 45844 46234
+ 45843 46249
+ 45860 46238
+ 45859 46251
= 46252 45878
+ 45860 19597
+ 45860 1
+ 1425 46255
= 46254 46256
+ 45896 1
+ 5 46258
= 45899 46259
all 46260
spec 34 45844 5376
spec 46261 19617 46262
spec 46257 45845 46263
refl 46250
law 46265
subst 46253 46249 46189 46264 46266
+ 45860 45878
+ 45859 46255
= 46268 46269
spec 46261 45843 46262
spec 46270 46234 46271
subst 46248 46250 46190 46267 46272
refl 46244
law 46274
subst 46247 46243 46190 46273 46275
+ 45860 8
+ 5 46255
= 46277 46278
spec 46261 1 46262
spec 46279 46235 46280
subst 46242 46244 46191 46276 46281
+ 45845 45964
+ 45844 46283
+ 46184 45967
+ 45860 46285
= 46286 46255
= 46285 1
+ 19617 127
+ 45843 46289
+ 1 46290
+ 1220 46291
+ 1425 142
+ 45859 46293
+ 5 46294
+ 20509 46295
= 46296 1
+ 1220 46290
+ 1 46298
+ 20509 46294
+ 5 46300
= 46301 8
= 46300 1
+ 1220 46289
+ 45843 46304
+ 20509 46293
+ 45859 46306
= 46307 45878
+ 20509 19597
+ 1425 45893
= 46309 46310
+ 20525 8
+ 5 20535
= 46312 46313
all 46314
spec 34 1220 5376
spec 46315 19617 46316
spec 46311 127 46317
refl 46305
law 46319
subst 46308 46304 46234 46318 46320
+ 20509 45878
+ 45859 45893
= 46322 46323
spec 46315 45843 46316
spec 46324 46289 46325
subst 46303 46305 46235 46321 46326
refl 46299
law 46328
subst 46302 46298 46235 46327 46329
+ 20509 8
+ 5 45893
= 46331 46332
spec 46315 1 46316
spec 46333 46290 46334
subst 46297 46299 46236 46330 46335
+ 127 45964
+ 1220 46337
+ 142 45967
+ 20509 46339
= 46340 45893
= 46339 1
+ 127 45963
+ 1 46343
+ 142 45966
+ 5 46345
= 46346 8
= 46345 1
+ 127 19617
+ 45843 46349
+ 142 1425
+ 45859 46351
= 46352 45878
spec 20230 19617 20231
refl 46350
law 46355
subst 46353 46349 46289 46354 46356
+ 142 45878
+ 45859 143
= 46358 46359
spec 14820 45843 14821
spec 46360 19617 46361
subst 46348 46350 46290 46357 46362
refl 46344
law 46364
subst 46347 46343 46290 46363 46365
spec 14786 45963 14822
subst 46342 46344 46291 46366 46367
refl 46338
law 46369
subst 46341 46337 46291 46368 46370
+ 46184 1
+ 20509 143
= 46372 46373
+ 20525 5
+ 46375 1
= 46376 46312
all 46377
spec 23 1220 5376
spec 46378 127 46379
spec 46374 45964 46380
subst 46288 46338 46292 46371 46381
subst 46288 46292 46236 46336 46382
refl 46284
law 46384
subst 46287 46283 46236 46383 46385
+ 46185 1
+ 45860 46372
= 46387 46388
spec 45901 45845 45902
spec 46389 45964 46390
subst 46233 46284 46237 46386 46391
subst 46233 46237 46191 46282 46392
refl 46229
law 46394
subst 46232 46228 46191 46393 46395
+ 46186 1
+ 17 46387
= 46397 46398
spec 6318 45846 6319
spec 46399 45964 46400
subst 46188 46229 46192 46396 46401
subst 46188 46192 45850 46227 46402
+ 45847 44720
+ 46186 45835
= 46405 46397
= 45835 1
* 45957 1
* 45960 5
= 46409 1
* 45956 1
+ 55 46411
* 45959 5
+ 289 46413
= 46414 1
+ 1 46411
+ 5 46413
= 46417 8
= 46413 1
+ 39567 1679
* 27852 5
+ 46421 17243
= 46422 1
+ 45843 1679
+ 45859 17243
= 46425 45878
= 1865 25970
spec 66 350 5376
spec 46427 1 46428
refl 46424
law 46430
subst 46426 1679 19617 46429 46431
= 46422 38035
= 46421 1
* 142 19617
* 350 1425
= 46436 1
* 3968 350
* 1220 1
* 5 1679
= 46439 46440
spec 85 142 26630
spec 46441 350 46442
* 1381 350
* 2054 476
= 46445 25970
spec 39538 1 39539
refl 46444
law 46448
subst 46446 1381 3968 46447 46449
= 1 46445
spec 40906 1 40907
spec 34593 350 46452
subst 46451 46444 46435 46453 46449
subst 46437 46444 46438 46450 46454
subst 46437 46438 45843 46443 46455
* 350 17243
= 46457 1679
refl 39568
law 46459
subst 46458 1679 19617 46429 46460
* 27852 1
* 350 1865
= 46462 46463
spec 40906 350 40907
spec 46464 1 46465
subst 46434 39568 46435 46461 46466
subst 46434 46435 45843 46456 46467
refl 46420
law 46469
subst 46433 39567 45843 46468 46470
subst 46423 46424 45963 46432 46471
* 45959 1
+ 46462 1865
= 46473 46474
* 46110 1
* 27858 1
+ 46477 59
= 46476 46478
all 46479
spec 80 35286 5376
spec 46480 350 46481
spec 46475 1 46482
subst 46419 46420 45963 46472 46483
refl 46416
law 46485
subst 46418 46411 45963 46484 46486
+ 1 46413
= 46414 46488
refl 46412
law 46490
subst 46489 55 1 25640 46491
subst 46415 46416 45964 46487 46492
* 45960 1
+ 55 46473
= 46494 46495
spec 25168 45956 25169
spec 46496 1 46497
subst 46410 46412 45964 46493 46498
= 45835 64
subst 46500 44166 45957 46168 45838
subst 46407 46408 45964 46499 46501
refl 46404
law 46503
subst 46406 44720 45964 46502 46504
+ 1 45835
= 45841 46506
= 45832 1
= 45832 14382
= 45831 1
= 45831 70
refl 45828
law 46512
subst 46511 44166 45957 46168 46513
subst 46510 45990 45854 46034 46514
refl 45829
law 46516
subst 46509 45828 45854 46515 46517
subst 46508 45881 45847 45913 46518
+ 45829 44720
refl 46520
law 46521
subst 46507 45829 45847 46519 46522
subst 45842 46404 46183 46505 46523
subst 45842 46183 45850 46403 46524
subst 45842 45850 45822 46182 46525
subst 45834 44720 17 45840 46526
subst 45827 45829 476 45830 46527
mp 45823 45824 46528
intro 46529
mp 45820 5376 46530
intro 46531
gen 46532
mp 45815 5376 46533
intro 46534
dne 46535
mp 45812 5376 46536
intro 46537
gen 46538
mp 878 45808 46539
intro 46540
dne 46541
mp 892 45802 46542
intro 46543
intro 46544
intro 46545
gen 46546
gen 46547
gen 46548
gen 46549
gen 46550
mp 902 45795 46551
intro 46552
* 1070 2181
+ 127 46554
= 46555 1
* 127 127
* 17 46557
* 1 46558
+ 17 2308
+ 5 46560
+ 46559 46561
+ 34547 46562
+ 26624 46563
+ 64 46564
* 5 2181
+ 46566 127
* 46567 540
+ 46568 17
= 1 46569
= 46569 1
+ 46559 46560
+ 34547 46572
+ 26624 46573
+ 64 46574
+ 46575 5
* 5 2303
* 142 142
* 127 46578
* 5 46579
+ 127 25641
+ 46580 46581
+ 34549 46582
+ 46577 46583
+ 3383 46584
+ 46585 17
= 46586 1
+ 46574 5
+ 64 46588
+ 46584 17
+ 3383 46590
= 46591 21208
= 46590 1
+ 46573 5
+ 26624 46594
+ 46583 17
+ 46577 46596
+ 46577 1
= 46597 46598
= 46596 1
+ 46572 5
+ 34547 46601
+ 46582 17
+ 34549 46603
+ 34549 1
= 46604 46605
= 46603 1
+ 46560 5
+ 46559 46608
+ 46581 17
+ 46580 46610
+ 46580 1
= 46611 46612
= 46610 1
+ 5 2308
+ 17 46615
spec 14910 2308 14911
+ 2308 5
+ 17 46618
+ 25641 17
+ 127 46620
= 46621 128
+ 25641 1
+ 1 25641
= 46623 46624
spec 15 2308 5376
spec 46625 5 46626
refl 46619
law 46628
subst 46622 46618 46615 46627 46629
+ 46581 1
+ 127 46623
= 46631 46632
spec 14880 2308 14881
spec 46633 5 46634
subst 46614 46619 46616 46630 46635
subst 46614 46616 46561 46617 46636
refl 46609
law 46638
subst 46613 46608 46561 46637 46639
+ 46582 1
+ 46580 46631
= 46641 46642
* 350 350
* 142 46644
* 17 46645
+ 46646 5
+ 46647 1
+ 46646 8
= 46648 46649
all 46650
spec 23 46559 5376
spec 46651 46560 46652
spec 46643 5 46653
subst 46607 46609 46562 46640 46654
refl 46602
law 46656
subst 46606 46601 46562 46655 46657
+ 46583 1
+ 34549 46641
= 46659 46660
* 17 35286
+ 46662 5
+ 46663 1
+ 46662 8
= 46664 46665
all 46666
spec 23 34547 5376
spec 46667 46572 46668
spec 46661 5 46669
subst 46600 46602 46563 46658 46670
refl 46595
law 46672
subst 46599 46594 46563 46671 46673
+ 46584 1
+ 46577 46659
= 46675 46676
* 17 1301
+ 46678 5
+ 46679 1
+ 46678 8
= 46680 46681
all 46682
spec 23 26624 5376
spec 46683 46573 46684
spec 46677 5 46685
subst 46593 46595 46564 46674 46686
refl 46589
law 46688
subst 46592 46588 46564 46687 46689
+ 46585 1
+ 3383 46675
= 46691 46692
+ 46618 1
+ 2308 8
= 46694 46695
all 46696
spec 23 64 5376
spec 46697 46574 46698
spec 46693 5 46699
subst 46587 46589 46565 46690 46700
= 46569 42
= 46568 1
+ 34547 17
+ 64 46704
* 46705 20194
+ 34549 127
+ 3383 46707
* 46708 15001
= 46709 1
+ 64 26624
+ 46711 46573
+ 3383 46577
+ 46713 1
+ 3383 46598
= 46714 46715
spec 46697 26624 46698
spec 46716 46573 46717
* 64 20194
* 46704 20194
+ 46719 46720
* 3383 15001
* 46707 15001
+ 46722 46723
= 46724 1
+ 46711 46720
+ 46713 46723
= 46727 46714
= 46723 1
+ 34547 46559
+ 46730 46560
+ 34549 46580
+ 46732 1
+ 34549 46612
= 46733 46734
spec 46667 46559 46668
spec 46735 46560 46736
* 34547 20194
* 17 20194
+ 46738 46739
* 34549 15001
* 127 15001
+ 46741 46742
= 46743 1
+ 46730 46739
+ 46732 46742
= 46746 46733
= 46742 1
+ 21307 2308
+ 21309 25641
= 46750 46624
refl 46749
law 46752
subst 46751 21307 17 21318 46753
spec 21325 127 21331
subst 46748 46749 46560 46754 46755
refl 46745
law 46757
subst 46747 46739 46560 46756 46758
+ 1 46742
= 46743 46760
= 46741 1
* 34547 51
* 34547 127
+ 46763 46764
* 34549 51
* 34549 142
+ 46766 46767
= 46768 1
+ 34547 46764
+ 34549 46767
= 46771 46605
= 46767 1
* 2308 127
* 1 46774
* 25641 142
* 5 46776
= 46777 59
spec 31572 127 31573
refl 46775
law 46780
subst 46778 46774 46558 46779 46781
* 34549 1
* 5 31570
= 46783 46784
spec 85 2308 26630
spec 46785 127 46786
subst 46773 46775 46559 46782 46787
refl 46770
law 46789
subst 46772 46764 46559 46788 46790
+ 1 46767
= 46768 46792
spec 53 34547 5376
refl 46765
law 46795
subst 46793 46763 34547 46794 46796
subst 46769 46770 46730 46791 46797
* 34549 663
+ 46766 46783
= 46799 46800
* 46662 8
* 46662 5
* 46662 1
+ 46803 46804
= 46802 46805
all 46806
spec 74 34547 5376
spec 46807 51 46808
spec 46801 127 46809
subst 46762 46765 46730 46798 46810
refl 46740
law 46812
subst 46761 46738 46730 46811 46813
subst 46744 46745 46731 46759 46814
* 46707 1
+ 46783 391
= 46816 46817
* 46663 1
+ 46804 59
= 46819 46820
all 46821
spec 80 34547 5376
spec 46822 17 46823
spec 46818 20194 46824
subst 46729 46740 46731 46815 46825
subst 46729 46731 46573 46737 46826
refl 46726
law 46828
subst 46728 46720 46573 46827 46829
+ 1 46723
= 46724 46831
= 46722 1
* 64 51
+ 46834 26476
* 3383 51
+ 46836 26616
= 46837 1
+ 64 26476
+ 3383 26616
= 46840 21208
refl 46839
law 46842
subst 46841 26476 26624 26632 46843
+ 1 26616
= 46837 46845
spec 53 64 5376
refl 46835
law 46848
subst 46846 46834 64 46847 46849
subst 46838 46839 46711 46844 46850
* 3383 663
+ 46836 26627
= 46852 46853
* 2308 8
+ 31545 31528
= 46855 46856
all 46857
spec 74 64 5376
spec 46858 51 46859
spec 46854 127 46860
subst 46833 46835 46711 46851 46861
refl 46721
law 46863
subst 46832 46719 46711 46862 46864
subst 46725 46726 46712 46830 46865
* 46708 1
+ 26627 46816
= 46867 46868
* 46618 1
+ 31528 59
= 46870 46871
all 46872
spec 80 64 5376
spec 46873 46704 46874
spec 46869 20194 46875
subst 46710 46721 46712 46866 46876
subst 46710 46712 46575 46718 46877
* 46705 348
* 46708 540
= 46880 46867
refl 46879
law 46882
subst 46881 348 20194 20251 46883
* 1 540
= 46568 46885
= 46567 1
+ 64 34547
+ 46888 17
+ 3383 34549
+ 46890 1
+ 3383 46605
= 46891 46892
spec 46697 34547 46698
spec 46893 17 46894
= 46567 4103
= 46566 1
* 1 46615
* 5 25
+ 3383 59
= 46899 46900
spec 73 5 46052
spec 46901 2308 46902
= 46566 59
= 2181 1
= 2181 42
refl 858
law 46907
subst 46906 774 2308 26968 46908
subst 46905 46618 46615 46627 46909
refl 861
law 46911
subst 46904 858 46615 46910 46912
subst 46897 46898 46888 46903 46913
refl 862
law 46915
subst 46896 861 46888 46914 46916
subst 46887 46889 46705 46895 46917
refl 863
law 46919
subst 46886 862 46705 46918 46920
subst 46703 46879 46706 46884 46921
subst 46703 46706 46575 46878 46922
refl 864
law 46924
subst 46702 863 46575 46923 46925
subst 46571 46576 46565 46701 46926
subst 46570 864 46565 46927 46925
+ 46559 46615
+ 34547 46929
+ 26624 46930
+ 64 46931
+ 17 46932
+ 17 25641
+ 46580 46934
+ 34549 46935
+ 46577 46936
+ 3383 46937
+ 127 46938
= 46939 1
+ 17 46931
+ 64 46941
+ 127 46937
+ 3383 46943
= 46944 21208
= 46943 1
+ 17 46930
+ 26624 46947
+ 127 46936
+ 46577 46949
= 46950 46598
= 46949 1
+ 17 46929
+ 34547 46953
+ 127 46935
+ 34549 46955
= 46956 46605
= 46955 1
+ 46559 46616
+ 127 46934
+ 46580 46960
= 46961 46612
refl 46959
law 46963
subst 46962 46616 46561 46617 46964
+ 127 46612
+ 46580 128
= 46966 46967
spec 14787 46559 14788
spec 46968 46615 46969
subst 46958 46959 46562 46965 46970
refl 46954
law 46972
subst 46957 46953 46562 46971 46973
+ 127 46605
+ 34549 128
= 46975 46976
spec 14787 34547 14788
spec 46977 46929 46978
subst 46952 46954 46563 46974 46979
refl 46948
law 46981
subst 46951 46947 46563 46980 46982
+ 127 46598
+ 46577 128
= 46984 46985
spec 14787 26624 14788
spec 46986 46930 46987
subst 46946 46948 46564 46983 46988
refl 46942
law 46990
subst 46945 46941 46564 46989 46991
+ 127 21208
+ 3383 128
= 46993 46994
spec 14787 64 14788
spec 46995 46931 46996
subst 46940 46942 46565 46992 46997
= 46555 128
= 46554 1
+ 1 1495
+ 51 47001
* 47002 46615
+ 5 3244
+ 51 47004
* 47005 46934
= 47006 1
+ 26624 46730
+ 64 47008
+ 46615 47009
+ 46577 46732
+ 3383 47011
+ 46934 47012
= 47013 1
+ 46559 2308
+ 34547 47015
+ 26624 47016
+ 64 47017
+ 5 47018
+ 46580 25641
+ 34549 47020
+ 46577 47021
+ 3383 47022
+ 17 47023
= 47024 1
+ 5 47017
+ 64 47026
+ 17 47022
+ 3383 47028
= 47029 21208
= 47028 1
+ 5 47016
+ 26624 47032
+ 17 47021
+ 46577 47034
= 47035 46598
= 47034 1
+ 5 47015
+ 34547 47038
+ 17 47020
+ 34549 47040
= 47041 46605
+ 17 46612
+ 46580 25
= 47043 47044
spec 14753 46559 14754
spec 47045 2308 47046
refl 47039
law 47048
subst 47042 47038 46929 47047 47049
+ 17 46605
+ 34549 25
= 47051 47052
spec 14753 34547 14754
spec 47053 47015 47054
subst 47037 47039 46930 47050 47055
refl 47033
law 47057
subst 47036 47032 46930 47056 47058
+ 17 46598
+ 46577 25
= 47060 47061
spec 14753 26624 14754
spec 47062 47016 47063
subst 47031 47033 46931 47059 47064
refl 47027
law 47066
subst 47030 47026 46931 47065 47067
+ 17 21208
+ 3383 25
= 47069 47070
spec 14753 64 14754
spec 47071 47017 47072
subst 47025 47027 46932 47068 47073
+ 2308 47009
+ 5 47075
+ 25641 47012
+ 17 47077
= 47078 25
= 47077 1
+ 2308 47008
+ 64 47081
+ 25641 47011
+ 3383 47083
= 47084 21208
= 47083 1
+ 2308 46730
+ 26624 47087
+ 25641 46732
+ 46577 47089
= 47090 46598
= 47089 1
+ 2308 46559
+ 34547 47093
+ 25641 46580
+ 34549 47095
= 47096 46605
spec 46625 46559 46626
refl 47094
law 47099
subst 47097 47093 47015 47098 47100
+ 25641 46605
+ 34549 46623
= 47102 47103
+ 35286 8
+ 35286 1
+ 5 47106
= 47105 47107
all 47108
spec 34 2308 5376
spec 47109 34547 47110
spec 47104 46559 47111
subst 47092 47094 47016 47101 47112
refl 47088
law 47114
subst 47091 47087 47016 47113 47115
+ 25641 46598
+ 46577 46623
= 47117 47118
spec 47109 26624 47110
spec 47119 46730 47120
subst 47086 47088 47017 47116 47121
refl 47082
law 47123
subst 47085 47081 47017 47122 47124
+ 25641 21208
+ 3383 46623
= 47126 47127
spec 47109 64 47110
spec 47128 47008 47129
subst 47080 47082 47018 47125 47130
refl 47076
law 47132
subst 47079 47075 47018 47131 47133
+ 46934 1
+ 17 46623
= 47135 47136
spec 6318 2308 6319
spec 47137 47009 47138
subst 47014 47076 47019 47134 47139
subst 47014 47019 46932 47074 47140
* 51 46615
* 47001 46615
+ 47142 47143
* 51 46934
* 47004 46934
+ 47145 47146
= 47147 1
+ 46615 47143
+ 46934 47146
= 47150 47135
= 47146 1
+ 26624 46559
+ 46888 47153
+ 46577 46580
+ 46890 47155
= 47156 1
+ 34547 47153
+ 64 47158
+ 34549 47155
+ 3383 47160
= 47161 21208
+ 34549 46598
+ 46577 46605
= 47163 47164
+ 46662 1
+ 5 47166
= 46665 47167
all 47168
spec 34 34547 5376
spec 47169 26624 47170
spec 47165 46559 47171
refl 47159
law 47173
subst 47162 47158 47008 47172 47174
spec 46893 47153 46894
subst 47157 47159 47009 47175 47176
* 1495 46615
+ 46898 47178
* 5 46934
* 3244 46934
+ 47180 47181
= 47182 1
+ 46888 47178
+ 46890 47181
= 47185 46891
= 47181 1
* 1495 5
* 1495 2308
+ 47188 47189
* 3244 17
* 3244 25641
+ 47191 47192
= 47193 1
+ 26624 47189
+ 46577 47192
= 47196 46598
= 47192 1
* 127 2308
* 1 47199
* 142 25641
* 5 47201
= 47202 59
= 47201 1
* 774 127
* 2180 142
= 47206 3968
refl 47205
law 47208
subst 47207 774 2308 26968 47209
= 1 47206
* 142 391
= 35478 47212
spec 34594 17 34595
spec 47213 127 47214
subst 47211 47205 47199 47215 47209
subst 47204 47205 46774 47210 47216
subst 47204 46774 46558 46779 47217
refl 47200
law 47219
subst 47203 47199 46558 47218 47220
spec 34580 2308 34581
subst 47198 47200 46559 47221 47222
refl 47195
law 47224
subst 47197 47189 46559 47223 47225
+ 1 47192
= 47193 47227
= 47191 1
* 5 161
= 47230 59
refl 33715
law 47232
subst 47231 163 3204 31566 47233
spec 34580 5 34581
subst 47229 33715 26624 47234 47235
refl 47190
law 47237
subst 47228 47188 26624 47236 47238
subst 47194 47195 47153 47226 47239
* 3244 25
+ 47191 34578
= 47241 47242
* 2298 8
* 2298 5
* 2298 1
+ 47245 47246
= 47244 47247
all 47248
spec 74 1495 5376
spec 47249 5 47250
spec 47243 2308 47251
subst 47187 47190 47153 47240 47252
refl 47184
law 47254
subst 47186 47178 47153 47253 47255
+ 1 47181
= 47182 47257
refl 47179
law 47259
subst 47258 46898 46888 46903 47260
subst 47183 47184 47154 47256 47261
* 47004 1
+ 59 34578
= 47263 47264
spec 79 1495 46078
spec 47265 46615 47266
subst 47152 47179 47154 47262 47267
subst 47152 47154 47009 47177 47268
refl 47149
law 47270
subst 47151 47143 47009 47269 47271
+ 1 47146
= 47147 47273
= 47145 1
* 51 2308
+ 289 47276
* 51 25641
+ 13598 47278
= 47279 1
+ 5 47276
+ 17 47278
= 47282 25
spec 56 2308 5376
refl 47281
law 47285
subst 47283 47276 2308 47284 47286
+ 1 47278
= 47279 47288
refl 47277
law 47290
subst 47289 289 5 30750 47291
subst 47280 47281 46615 47287 47292
* 51 25
+ 13598 55
= 47294 47295
spec 25153 5 25154
spec 47296 2308 47297
subst 47275 47277 46615 47293 47298
refl 47144
law 47300
subst 47274 47142 46615 47299 47301
subst 47148 47149 47010 47272 47302
* 47005 1
+ 55 47263
= 47304 47305
spec 25168 47001 25169
spec 47306 46615 47307
subst 47007 47144 47010 47303 47308
subst 47007 47010 46932 47141 47309
* 47002 858
* 47005 2181
= 47312 47304
refl 47311
law 47314
subst 47313 858 46615 46910 47315
* 1 2181
= 46554 47317
= 1070 1
+ 47001 51
+ 47004 51
= 47321 1
+ 51 1495
+ 1 47323
spec 14958 1495 14960
+ 1495 51
+ 1 47326
+ 3244 51
+ 5 47328
= 47329 8
+ 1 3244
= 29989 47331
spec 15 1495 5376
spec 47332 51 47333
refl 47327
law 47335
subst 47330 47326 47323 47334 47336
+ 47004 1
+ 5 29989
= 47338 47339
spec 22 1495 14989
spec 47340 51 47341
subst 47322 47327 47324 47337 47342
subst 47322 47324 47002 47325 47343
s 47001
= 1 47321
+ 47001 0
s 47347
+ 47004 0
s 47349
= 47350 208
add0 47001
law 47352
refl 47348
law 47354
subst 47351 47347 47001 47353 47355
addS 47001 0
law 47357
subst 47322 47348 47345 47356 47358
refl 47320
law 47360
subst 47346 47320 47345 47359 47361
= 1070 208
= 973 1
* 15001 5
= 47365 1
+ 289 2086
= 47367 1
+ 1 391
+ 5 2086
= 47370 8
refl 47369
law 47372
subst 47371 391 1495 34586 47373
+ 1 2086
= 47367 47375
refl 25163
law 47377
subst 47376 55 1 25640 47378
subst 47368 47369 47001 47374 47379
spec 42784 1 42785
subst 47366 25163 47001 47380 47381
= 973 64
refl 729
law 47384
subst 47383 348 20194 20251 47385
subst 47364 25162 47001 47382 47386
refl 857
law 47388
subst 47363 729 47001 47387 47389
subst 47319 47345 47320 47362 47390
subst 47319 47320 47002 47344 47391
refl 859
law 47393
subst 47318 857 47002 47392 47394
subst 47000 47311 47003 47316 47395
subst 47000 47003 46932 47310 47396
refl 860
law 47398
subst 46999 859 46932 47397 47399
subst 46556 46933 46565 46998 47400
subst 46556 46565 864 46928 47401
gen 47402
gen 47403
gen 47404
gen 47405
mp 869 46553 47406
intro 47407
imp 836 45420
all 47409
imp 47410 89
all 47411
imp 47412 89
imp 219 47413
all 47414
spec 47414 1 5376
mp 107 47416 30427
intro 47417
imp 728 45420
all 47419
imp 47420 89
all 47421
imp 47422 89
imp 425 47423
imp 47414 47424
all 47425
imp 11740 847
all 47427
imp 47428 89
all 47429
imp 47430 89
imp 112 47431
ind 47414
s 36251
* 47434 1
* 310 0
s 47436
= 47435 47437
imp 47438 89
all 47439
imp 47440 89
imp 11740 47441
all 47442
spec 47429 0 5376
mp 47443 47444 11763
intro 47445
intro 47446
mp 47432 47433 47447
spec 44679 5 44680
mp 117 47449 44682
mp 425 47450 5376
mp 219 5376 47451
* 44193 17
s 47453
= 45430 47454
imp 47455 89
all 47456
imp 47457 89
imp 35649 47458
all 47459
imp 47460 89
all 47461
imp 47462 89
* 801 5
= 47464 45598
imp 47465 89
all 47466
imp 47467 89
imp 47468 89
all 47469
* 926 5
= 47471 45609
imp 47472 89
all 47473
imp 47474 89
imp 47475 89
all 47476
imp 47477 89
imp 2148 47478
imp 17745 47479
imp 44191 47480
imp 4563 47481
imp 4936 2678
imp 676 47483
all 47484
* 1089 5
s 45634
= 47486 47487
imp 47488 89
all 47489
imp 47490 89
imp 47491 89
all 47492
imp 47493 89
imp 425 47494
imp 17381 47495
imp 47485 47496
imp 4894 47497
all 47498
imp 789 2396
imp 676 47500
all 47501
* 1121 5
* 43544 1
s 47504
= 47503 47505
imp 47506 89
all 47507
imp 47508 89
imp 47509 89
all 47510
imp 47511 89
imp 425 47512
imp 474 47513
imp 47502 47514
imp 4479 47515
all 47516
all 47517
spec 817 127 5376
spec 47518 17 47519
spec 47499 17 47520
spec 47482 5 47521
mp 785 47522 5376
mp 796 47523 5376
mp 18026 47524 18061
mp 1142 47525 5376
* 45735 17
s 47527
= 45763 47528
imp 47529 89
all 47530
imp 47531 89
imp 38279 47532
all 47533
imp 47534 89
all 47535
imp 47536 89
= 7 577
imp 47538 89
all 47539
imp 47540 89
* 44432 1
* 44463 17
s 47543
= 47542 47544
imp 47545 89
all 47546
imp 47547 89
imp 47541 47548
all 47549
imp 47550 89
all 47551
imp 47552 89
* 142 47528
+ 47554 17
* 45735 47555
s 47556
= 45763 47557
imp 47558 89
all 47559
imp 47560 89
imp 38279 47561
all 47562
* 17 45598
+ 47564 1
spec 47551 47565 5376
* 1121 1
= 47567 5
imp 47568 89
all 47569
imp 47570 89
s 45835
* 45479 47572
* 127 47572
+ 47574 5
* 44193 47575
s 47576
= 1 47557
* 45735 1
s 47579
* 142 47580
+ 47581 1
* 45735 47582
s 47583
* 45737 47580
= 47584 47585
* 44463 1
s 47587
* 5 47588
+ 47589 1
* 44463 47590
s 47591
* 44463 5
s 47593
* 47594 47588
= 47592 47595
all 47596
spec 828 44193 5376
spec 47597 127 47598
spec 47586 5 47599
refl 47577
law 47601
subst 47578 47577 47573 47600 47602
imp 3516 89
* 45737 47528
= 45763 47605
imp 47606 89
all 47607
imp 47608 89
* 44463 350
s 47610
= 47567 47611
imp 47612 89
all 47613
imp 47614 89
* 47611 5
= 47567 47616
imp 47617 89
all 47618
imp 47619 89
imp 47615 47620
= 45689 17
imp 47622 89
all 47623
imp 47624 89
= 45689 69
imp 47626 89
all 47627
imp 47628 89
imp 47625 47629
all 47630
* 208 476
s 47632
spec 695 47633 5376
spec 47631 45479 47634
spec 47621 47572 47635
= 47542 47611
imp 47637 89
all 47638
imp 47639 89
imp 4749 47640
spec 47641 1 5376
spec 225 1 5376
spec 224 142 47643
spec 697 142 35650
mp 38279 47645 5376
mp 4576 47644 47646
mp 47604 47647 5376
mp 2189 47642 47648
mp 45767 47636 47649
mp 47609 5376 47650
intro 47651
* 44463 127
s 47653
* 47611 47654
= 47542 47655
imp 47656 89
all 47657
imp 47658 89
subst 258 1 142 5376 15391
* 577 324
s 47661
* 47662 1
= 47663 5
imp 47664 89
all 47665
imp 47666 89
* 47572 45479
= 1 47605
* 45737 1
* 1 45737
= 47670 47671
spec 66 45479 5376
spec 47672 47572 47673
refl 47573
law 47675
subst 47669 47573 47668 47674 47676
* 43514 1
= 47678 47528
imp 47679 89
all 47680
imp 47681 89
= 47663 47654
imp 47683 89
all 47684
imp 47685 89
* 47654 5
= 47663 47687
imp 47688 89
all 47689
imp 47690 89
imp 47686 47691
* 1692 503
s 47693
* 47694 1
= 47695 17
imp 47696 89
all 47697
imp 47698 89
= 47695 69
imp 47700 89
all 47701
imp 47702 89
imp 47699 47703
all 47704
spec 695 43485 5376
spec 47705 47572 47706
spec 47692 45479 47707
* 43485 17
= 47709 47572
spec 47680 17 5376
mp 47710 47711 5376
intro 47712
mp 47682 47708 47713
subst 47667 47668 47573 47677 47714
subst 47659 142 1 47660 47715
mp 47609 5376 47716
intro 47717
mp 47604 47652 47718
intro 47719
dne 47720
subst 47571 47573 47577 47603 47721
intro 47722
gen 47723
mp 47563 47566 47724
intro 47725
mp 47553 5376 47726
intro 47727
gen 47728
mp 47467 5376 47729
intro 47730
dne 47731
mp 47537 5376 47732
intro 47733
gen 47734
mp 47470 47526 47735
intro 47736
dne 47737
mp 47463 5376 47738
intro 47739
gen 47740
mp 47412 47452 47741
intro 47742
dne 47743
intro 47744
intro 47745
gen 47746
mp 47426 47448 47747
mp 47415 47418 47748
intro 47749
intro 47750
gen 47751
gen 47752
mp 856 47408 47753
intro 47754
* 17 42590
+ 47756 5
* 127 47757
s 47758
= 47759 1
* 17 17
* 5 47761
* 1 47762
+ 1761 3383
+ 47763 47764
+ 51 47765
s 774
* 47767 42590
= 1 47768
= 47768 1
+ 51 3383
+ 51 1761
* 47771 47772
+ 51 2308
* 47774 42624
= 47775 1
+ 47763 3383
+ 47772 47777
* 5 46558
+ 47779 2308
+ 42624 47780
= 47781 1
+ 1761 47777
+ 51 47783
+ 3204 47780
+ 51 47785
= 47786 663
+ 47779 1
+ 3204 47788
+ 3204 1
+ 47779 47790
= 47789 47791
+ 2303 8
+ 5 42628
= 47793 47794
all 47795
spec 34 1761 5376
spec 47796 47763 47797
spec 47792 3383 47798
refl 47784
law 47800
subst 47787 47783 47765 47799 47801
+ 42624 1
+ 51 47790
= 47803 47804
spec 20220 1761 20221
spec 47805 47777 47806
subst 47782 47784 47766 47802 47807
* 51 47772
* 3383 47772
+ 47809 47810
* 51 42624
* 2308 42624
+ 47812 47813
= 47814 1
+ 47772 47810
+ 42624 47813
= 47817 47803
= 47813 1
+ 3383 47763
spec 21211 47763 21212
* 3383 1761
+ 46836 47822
* 2308 51
* 2308 3204
+ 47824 47825
= 47826 1
+ 3383 47822
+ 2308 47825
= 47829 21209
= 47825 1
* 1 47761
* 5 47832
* 5 46557
* 17 47834
= 47835 1
* 64 47761
spec 26629 47761 26631
* 59 47761
* 69 46557
* 1 46557
= 47840 47841
refl 47839
law 47843
subst 47842 59 64 26638 47844
= 1 47840
spec 84 47761 26648
subst 47846 47839 47833 47847 47844
subst 47836 47839 47837 47845 47848
subst 47836 47837 47763 47838 47849
* 17 1761
* 5 47851
* 127 3204
* 17 47853
= 47854 70
= 47853 1
* 1761 17
spec 35504 17 35505
* 70 17
* 163 127
= 47860 1495
refl 47859
law 47862
subst 47861 70 1761 30536 47863
= 1 47860
spec 26645 17 35514
subst 47865 47859 47851 47866 47863
subst 47856 47859 47857 47864 47867
subst 47856 47857 47832 47858 47868
refl 47852
law 47870
subst 47855 47851 47832 47869 47871
spec 31530 1761 31531
subst 47831 47852 47833 47872 47873
subst 47831 47833 47763 47850 47874
refl 47828
law 47876
subst 47830 47822 47763 47875 47877
+ 1 47825
= 47826 47879
spec 53 3383 5376
refl 47823
law 47882
subst 47880 46836 3383 47881 47883
subst 47827 47828 47820 47878 47884
* 2308 663
+ 47824 31528
= 47886 47887
* 25641 8
+ 35496 31570
= 47889 47890
all 47891
spec 74 3383 5376
spec 47892 51 47893
spec 47888 1761 47894
subst 47819 47823 47820 47885 47895
subst 47819 47820 47777 47821 47896
refl 47816
law 47898
subst 47818 47810 47777 47897 47899
+ 1 47813
= 47814 47901
= 47812 1
* 51 1761
+ 25130 47904
* 51 3204
+ 25130 47906
= 47907 1
+ 51 47904
+ 51 47906
= 47910 663
spec 56 1761 5376
refl 47909
law 47913
subst 47911 47904 1761 47912 47914
+ 1 47906
= 47907 47916
refl 47905
law 47918
subst 47917 25130 51 25142 47919
subst 47908 47909 47772 47915 47920
spec 25149 1761 25155
subst 47903 47905 47772 47921 47922
refl 47811
law 47924
subst 47902 47809 47772 47923 47925
subst 47815 47816 47778 47900 47926
* 47774 1
+ 55 31528
= 47928 47929
spec 25168 3383 25169
spec 47930 47772 47931
subst 47776 47811 47778 47927 47932
subst 47776 47778 47766 47808 47933
* 47771 819
* 47774 42590
= 47936 47928
= 42590 1
+ 1761 51
+ 1 3204
= 47790 47940
spec 15 1761 5376
spec 47941 51 47942
s 1761
= 1 42627
= 42627 1
+ 1761 0
s 47947
= 42644 208
add0 1761
law 47950
refl 47948
law 47952
subst 47949 47947 1761 47951 47953
addS 1761 0
law 47955
subst 47946 47948 47944 47954 47956
refl 47939
law 47958
subst 47945 47939 47944 47957 47959
= 42590 208
refl 819
law 47962
subst 47961 70 1761 30536 47963
subst 47938 47944 47939 47960 47964
subst 47938 47939 47772 47943 47965
refl 47935
law 47967
subst 47937 819 47772 47966 47968
* 1 42590
= 47768 47970
= 47767 1
+ 3383 51
spec 21211 51 21212
s 3383
+ 2308 51
= 1 47976
= 47976 1
+ 3383 0
s 47979
s 26972
= 47981 208
add0 3383
law 47983
refl 47980
law 47985
subst 47982 47979 3383 47984 47986
addS 3383 0
law 47988
subst 47978 47980 47975 47987 47989
refl 47973
law 47991
subst 47977 47973 47975 47990 47992
= 47767 208
refl 824
law 47995
subst 47994 69 3383 21203 47996
subst 47972 47975 47973 47993 47997
subst 47972 47973 47771 47974 47998
refl 825
law 48000
subst 47971 824 47771 47999 48001
subst 47770 47935 47773 47969 48002
subst 47770 47773 47766 47934 48003
subst 47769 825 47766 48004 48001
+ 47765 51
+ 3204 2308
+ 47779 48007
+ 48008 51
= 48009 1
+ 51 47764
+ 47763 48011
+ 47779 663
+ 51 47788
= 48013 48014
* 17 46579
+ 48016 8
+ 48016 1
+ 5 48018
= 48017 48019
all 48020
spec 34 47763 5376
spec 48021 51 48022
spec 48015 47764 48023
+ 47764 51
+ 47763 48025
+ 48007 51
+ 47779 48027
= 48028 47788
= 48027 1
+ 1761 47771
+ 3204 663
= 48032 47804
spec 47796 51 47797
spec 48033 3383 48034
+ 1761 47973
+ 3204 47976
= 48037 47790
refl 48036
law 48039
subst 48038 47973 47771 47974 48040
+ 48007 1
+ 3204 21209
= 48042 48043
+ 2303 5
+ 48045 1
= 48046 47793
all 48047
spec 23 1761 5376
spec 48048 3383 48049
spec 48044 51 48050
subst 48030 48036 48031 48041 48051
subst 48030 48031 48011 48035 48052
refl 48026
law 48054
subst 48029 48025 48011 48053 48055
+ 48008 1
+ 47779 48042
= 48057 48058
+ 48016 5
+ 48060 1
= 48061 48017
all 48062
spec 23 47763 5376
spec 48063 47764 48064
spec 48059 51 48065
subst 48010 48026 48012 48056 48066
subst 48010 48012 47766 48024 48067
s 47765
= 1 48009
+ 47765 0
s 48071
+ 48008 0
s 48073
= 48074 208
add0 47765
law 48076
refl 48072
law 48078
subst 48075 48071 47765 48077 48079
addS 47765 0
law 48081
subst 48010 48072 48069 48080 48082
refl 48006
law 48084
subst 48070 48006 48069 48083 48085
= 47759 208
= 47758 1
* 1 3383
+ 48089 5
+ 1 48090
* 17 48091
+ 31525 17
+ 5 48093
* 127 48094
= 48095 1
* 17 48090
+ 70 48097
* 127 48093
+ 163 48099
= 48100 1
+ 1761 48097
+ 3204 48099
= 48103 47790
= 48099 1
* 17 48089
+ 48106 69
* 127 31525
+ 48108 774
= 48109 1
+ 47763 69
+ 47779 774
= 48112 47788
refl 48111
law 48114
subst 48113 69 3383 21203 48115
= 48109 21316
= 48108 1
* 17 3383
* 1 48119
* 5 47199
= 48121 59
= 47199 1
* 3383 17
spec 31530 17 31531
* 69 17
= 47205 1495
refl 48126
law 48128
subst 48127 69 3383 21203 48129
= 1 47205
spec 31552 17 31558
subst 48131 48126 48119 48132 48129
subst 48123 48126 48124 48130 48133
subst 48123 48124 47762 48125 48134
refl 48120
law 48136
subst 48122 48119 47762 48135 48137
* 1761 3383
spec 35504 3383 35505
* 70 3383
* 163 2308
= 48142 34547
refl 48141
law 48144
subst 48143 70 1761 30536 48145
= 1 48142
spec 26645 3383 35514
subst 48147 48141 48106 48148 48145
subst 48118 48141 48139 48146 48149
subst 48118 48139 48120 48140 48150
subst 48118 48120 47763 48138 48151
refl 48107
law 48153
subst 48117 48106 47763 48152 48154
subst 48110 48111 47777 48116 48155
+ 31525 1
* 127 48157
+ 48108 391
= 48158 48159
spec 21329 48089 21330
spec 48160 5 48161
subst 48105 48107 47777 48156 48162
refl 48102
law 48164
subst 48104 48097 47777 48163 48165
+ 1 48099
= 48100 48167
refl 48098
law 48169
subst 48168 70 1761 30536 48170
subst 48101 48102 47783 48166 48171
spec 21329 1 21330
spec 46015 48090 48173
subst 48096 48098 47783 48172 48174
subst 48096 47783 47765 47799 48175
= 47758 391
= 47757 1
+ 48090 1
+ 48093 5
= 48180 1
+ 48089 13
+ 31525 8
+ 5 48157
= 48183 48184
* 17 25641
+ 48186 8
+ 48186 1
+ 5 48188
= 48187 48189
all 48190
spec 34 48089 5376
spec 48191 1 48192
spec 48185 5 48193
+ 48089 8
+ 31525 18
= 48196 48157
refl 48195
law 48198
subst 48197 8 13 23446 48199
+ 48093 1
+ 31525 25
= 48201 48202
+ 48186 5
+ 48204 1
= 48205 48187
all 48206
spec 23 48089 5376
spec 48207 5 48208
spec 48203 1 48209
subst 48181 48195 48182 48200 48210
subst 48181 48182 48091 48194 48211
= 47757 13
= 47756 1
* 5 47772
* 17 42624
= 48216 1
+ 5 48089
spec 16160 48089 16161
* 5 1761
+ 46000 48220
+ 21307 31548
= 48222 1
+ 5 48220
+ 17 31548
= 48225 25
= 31548 1
* 64 17
spec 26629 17 26631
* 59 17
= 30841 1495
refl 48230
law 48232
subst 48231 59 64 26638 48233
= 1 30841
spec 84 17 26648
subst 48235 48230 48220 48236 48233
subst 48227 48230 48228 48234 48237
subst 48227 48228 48089 48229 48238
refl 48224
law 48240
subst 48226 48220 48089 48239 48241
+ 1 31548
= 48222 48243
refl 48221
law 48245
subst 48244 46000 5 39999 48246
subst 48223 48224 48218 48242 48247
spec 46031 1761 46032
subst 48217 48221 48218 48248 48249
subst 48217 48218 48090 48219 48250
= 47756 70
refl 820
law 48253
subst 48252 819 47772 47966 48254
subst 48214 48215 48090 48251 48255
refl 821
law 48257
subst 48213 820 48090 48256 48258
subst 48178 48179 48091 48212 48259
refl 822
law 48261
subst 48177 821 48091 48260 48262
subst 48088 48092 47765 48176 48263
refl 823
law 48265
subst 48087 822 47765 48264 48266
subst 47760 48069 48006 48086 48267
subst 47760 48006 47766 48068 48268
subst 47760 47766 825 48005 48269
gen 48270
gen 48271
gen 48272
mp 829 47755 48273
intro 48274
* 42011 5
* 43485 1
s 48277
= 48276 48278
imp 48279 89
all 48280
imp 48281 89
imp 48282 89
all 48283
imp 48284 89
= 58 350
imp 48286 89
all 48287
spec 44190 208 5376
spec 667 1 5376
mp 667 48289 48290
spec 28032 127 28033
+ 208 5
= 48293 17
spec 834 5 5376
+ 6 17
= 48296 1
+ 51 13
+ 183 5
= 1 48299
= 48299 1
+ 20663 5
= 48302 1
+ 51 18
= 48304 663
refl 14957
law 48306
subst 48305 8 13 23446 48307
+ 20663 1
= 48309 14761
spec 20220 5 20221
spec 48310 1 48311
subst 48303 14957 48298 48308 48312
= 48299 13
refl 7
law 48315
subst 48314 6 14736 20821 48316
subst 48301 20218 48298 48313 48317
subst 48300 7 48298 48318 48316
+ 663 5
spec 20220 1 20221
spec 20219 5 48321
= 48296 42
refl 48293
law 48324
subst 48323 208 663 30478 48325
subst 48297 48320 48298 48322 48326
subst 48297 48298 7 48319 48327
subst 48297 7 17 5376 48328
mp 48294 48295 48329
intro 48330
mp 836 48292 48331
mp 4621 48332 5376
mp 2148 48291 48333
* 44327 5
s 47678
= 48335 48336
imp 48337 89
all 48338
imp 48339 89
imp 48340 89
all 48341
imp 48342 89
* 42011 1
* 42010 42010
* 42010 48345
s 48346
= 48344 48347
imp 48348 89
all 48349
= 663 42010
imp 48351 89
all 48352
imp 48353 89
spec 772 797 5376
spec 32545 350 32546
mp 29826 48356 32548
mp 4894 48357 5376
mp 48354 48355 48358
* 351 324
s 48360
* 48361 5
s 47663
= 48362 48363
imp 48364 89
all 48365
imp 48366 89
imp 48367 89
all 48368
imp 48369 89
* 540 44326
* 42553 48371
+ 48372 5
* 44327 48373
= 48374 48336
imp 48375 89
all 48376
imp 48377 89
* 348 42010
* 9278 48379
+ 48380 1
spec 48368 48381 5376
* 42011 48381
* 43485 48380
s 48384
= 48383 48385
spec 48376 48380 5376
= 48374 1
* 42011 48380
+ 48389 48344
* 44327 48372
+ 48391 48335
= 48392 1
+ 48389 48347
* 44326 44326
* 44326 48395
s 48396
+ 48391 48397
= 48398 1
* 925 48380
s 48400
+ 48389 48401
* 25058 48372
s 48403
+ 48391 48404
= 48405 1
+ 42011 925
* 48407 48380
s 48408
+ 44327 25058
* 48410 48372
s 48411
* 1 48372
s 48413
= 48412 48414
= 1 43514
= 43514 1
+ 348 183
* 48418 476
s 48419
* 20182 304
s 48421
= 48422 1
+ 42010 925
s 48424
= 1 48410
+ 44327 1
+ 44326 1
s 48428
= 48427 48429
spec 11 42010 5376
spec 48430 925 48431
refl 48407
law 48433
subst 48426 48407 48425 48432 48434
= 48422 208
* 20182 1
+ 976 729
= 48437 48438
+ 351 5
* 48440 1
+ 32437 59
= 48441 48442
all 48443
spec 80 348 5376
spec 48444 183 48445
spec 48439 476 48446
refl 48420
law 48448
subst 48436 48419 48424 48447 48449
subst 48423 48425 48407 48435 48450
s 20598
= 43514 48452
+ 348 17
s 48454
= 1 20182
addS 348 17
law 48457
refl 48418
law 48459
subst 48456 48418 48455 48458 48460
= 351 208
+ 540 127
= 1 48463
refl 48454
law 48465
subst 48464 48454 142 5376 48466
refl 540
law 48468
subst 48462 142 48454 48467 48469
subst 20257 48455 48418 48461 48470
refl 43485
law 48472
subst 48453 540 48418 48471 48473
subst 48417 48420 48407 48451 48474
subst 48416 43485 48407 48475 48473
refl 48409
law 48477
subst 48415 48407 43485 48476 48478
+ 48389 48400
s 48480
+ 48391 48403
s 48482
= 48483 208
= 1 48411
* 48410 1
* 44327 1
* 25058 1
+ 48487 48488
= 48486 48489
+ 48361 5
* 48491 1
* 48361 1
+ 48493 59
= 48492 48494
all 48495
spec 80 42011 5376
spec 48496 925 48497
spec 48490 48380 48498
refl 48408
law 48500
subst 48485 48408 48480 48499 48501
refl 48481
law 48503
subst 48484 48480 48408 48502 48504
addS 48389 48400
law 48506
subst 48406 48481 48409 48505 48507
subst 48406 48409 48385 48479 48508
+ 48391 208
= 48398 48510
= 1 48403
= 48403 1
* 183 9278
* 476 48379
* 48514 48515
* 304 48371
* 1 48517
= 48518 48396
* 348 42553
= 1 48520
= 48520 1
* 348 483
* 540 43167
= 48524 976
refl 48523
law 48526
subst 48525 483 476 5376 48527
+ 31525 3204
+ 3383 48529
+ 5 48530
= 1 48524
= 48524 1
+ 5 3383
* 20194 48534
* 15001 46560
= 48536 1
+ 48534 48529
+ 46560 1
+ 17 21209
= 48539 48540
spec 6318 3383 6319
spec 48541 48529 48542
* 51 48534
* 127 48534
+ 48544 48545
* 51 46560
* 142 46560
+ 48547 48548
= 48549 1
+ 48534 48545
+ 46560 48548
= 48552 48539
= 48548 1
+ 3204 31525
spec 42630 31525 42631
* 127 3383
+ 163 48557
* 142 2308
+ 161 48559
= 48560 1
+ 3204 48557
+ 2303 48559
= 48563 42628
= 48559 1
* 5 774
* 17 2180
= 48567 70
refl 48566
law 48569
subst 48568 774 2308 26968 48570
* 3204 17
spec 34607 17 34608
* 163 17
* 161 127
= 48575 1495
refl 48574
law 48577
subst 48576 163 3204 31566 48578
= 1 48575
spec 39555 17 39556
subst 48580 48574 48557 48581 48578
subst 48565 48574 48572 48579 48582
subst 48565 48572 48566 48573 48583
subst 48565 48566 31525 48571 48584
refl 48562
law 48586
subst 48564 48557 31525 48585 48587
+ 1 48559
= 48560 48589
refl 48558
law 48591
subst 48590 163 3204 31566 48592
subst 48561 48562 48555 48588 48593
* 142 25
+ 161 1381
= 48595 48596
* 350 8
+ 2054 1679
= 48598 48599
all 48600
spec 74 127 5376
spec 48601 5 48602
spec 48597 3383 48603
subst 48554 48558 48555 48594 48604
subst 48554 48555 48529 48556 48605
refl 48551
law 48607
subst 48553 48545 48529 48606 48608
+ 1 48548
= 48549 48610
= 48547 1
* 51 3383
+ 289 48613
+ 13598 47276
= 48615 1
+ 5 48613
+ 17 47276
= 48618 25
spec 56 3383 5376
refl 48617
law 48621
subst 48619 48613 3383 48620 48622
+ 1 47276
= 48615 48624
refl 48614
law 48626
subst 48625 289 5 30750 48627
subst 48616 48617 48534 48623 48628
spec 47296 3383 47297
subst 48612 48614 48534 48629 48630
refl 48546
law 48632
subst 48611 48544 48534 48631 48633
subst 48550 48551 48538 48609 48634
spec 42784 48534 42785
subst 48537 48546 48538 48635 48636
subst 48537 48538 48531 48543 48637
* 20194 483
* 15001 43167
= 48640 42782
= 43167 1
* 20663 5
* 20194 17
= 48644 1
+ 289 69
+ 13598 774
= 48647 1
+ 5 69
+ 17 774
= 48650 25
refl 48649
law 48652
subst 48651 69 3383 21203 48653
= 48647 21316
refl 48646
law 48656
subst 48655 289 5 30750 48657
subst 48648 48649 48534 48654 48658
spec 25164 5 25170
subst 48645 48646 48534 48659 48660
= 43167 1761
refl 483
law 48663
subst 48662 183 20663 20868 48664
subst 48642 48643 48534 48661 48665
refl 48639
law 48667
subst 48641 483 48534 48666 48668
* 1 43167
= 48524 48670
subst 48671 348 20194 20251 48527
subst 48533 48639 48535 48669 48672
subst 48533 48535 48531 48638 48673
subst 48532 48523 48531 48674 48527
* 20663 42761
+ 17 2303
* 20194 48677
= 48678 1
+ 3383 31525
+ 42761 48680
+ 2308 48186
+ 48677 48682
= 48683 1
+ 3204 48680
+ 5 48685
+ 2303 48682
+ 17 48687
= 48688 25
= 48687 1
+ 3383 48555
+ 2303 48186
+ 2308 48692
= 48693 21209
refl 48691
law 48695
subst 48694 48555 48529 48556 48696
+ 2303 21209
+ 2308 42628
= 48698 48699
+ 1301 8
+ 1301 1
+ 5 48702
= 48701 48703
all 48704
spec 34 3204 5376
spec 48705 3383 48706
spec 48700 31525 48707
subst 48690 48691 48530 48697 48708
refl 48686
law 48710
subst 48689 48685 48530 48709 48711
+ 48677 1
+ 17 42628
= 48713 48714
spec 6318 3204 6319
spec 48715 48680 48716
subst 48684 48686 48531 48712 48717
* 51 42761
* 17 42761
+ 48719 48720
* 51 48677
* 127 48677
+ 48722 48723
= 48724 1
+ 42761 48720
+ 48677 48723
= 48727 48713
= 48723 1
+ 69 31548
+ 774 31549
= 48731 1
+ 3383 31548
+ 2308 31549
= 48734 21209
refl 48733
law 48736
subst 48735 31548 31525 31562 48737
+ 1 31549
= 48731 48739
refl 48730
law 48741
subst 48740 69 3383 21203 48742
subst 48732 48733 48680 48738 48743
* 127 25
+ 774 391
= 48745 48746
spec 21329 5 21330
spec 48747 3204 48748
subst 48729 48730 48680 48744 48749
refl 48726
law 48751
subst 48728 48720 48680 48750 48752
+ 1 48723
= 48724 48754
= 48722 1
+ 289 47906
* 51 2303
+ 13598 48758
= 48759 1
+ 5 47906
+ 17 48758
= 48762 25
spec 56 3204 5376
refl 48761
law 48765
subst 48763 47906 3204 48764 48766
+ 1 48758
= 48759 48768
refl 48757
law 48770
subst 48769 289 5 30750 48771
subst 48760 48761 42761 48767 48772
spec 47296 3204 47297
subst 48756 48757 42761 48773 48774
refl 48721
law 48776
subst 48755 48719 42761 48775 48777
subst 48725 48726 48681 48753 48778
spec 25164 42761 25170
subst 48679 48721 48681 48779 48780
subst 48679 48681 48531 48718 48781
* 20663 9278
* 20194 42553
= 48784 25162
refl 48783
law 48786
subst 48785 9278 42761 42792 48787
* 1 42553
= 48520 48789
refl 48514
law 48791
subst 48790 183 20663 20868 48792
subst 48522 48783 48676 48788 48793
subst 48522 48676 48531 48782 48794
subst 48522 48531 48523 48675 48795
subst 48522 48523 42010 48528 48796
subst 48521 48514 42010 48797 48792
* 44326 1
= 48799 48396
= 1 48517
= 48517 1
* 476 348
* 48803 42010
* 304 540
* 48805 44326
* 1 44326
= 48806 48807
spec 20599 348 20600
refl 48804
law 48810
subst 48808 48803 42010 48809 48811
= 1 48806
* 48805 1
* 304 976
= 48814 48815
spec 37018 348 37019
spec 48816 42010 48817
subst 48813 48804 48515 48818 48811
subst 48802 48804 48345 48812 48819
refl 48515
law 48821
subst 48801 48515 48345 48820 48822
refl 48346
law 48824
subst 48800 48345 48515 48823 48825
subst 48519 42010 48514 48798 48826
* 42553 1
* 25058 48828
* 48520 2451
= 48829 48830
* 43469 59
* 973 5404
= 48832 48833
all 48834
* 32449 59
* 352 70
= 48836 48837
all 48838
all 48839
spec 780 183 5376
spec 48840 476 48841
spec 48835 9278 48842
spec 48831 48379 48843
subst 48513 48516 48346 48827 48844
refl 48400
law 48846
subst 48512 48400 48346 48845 48847
refl 48394
law 48849
subst 48511 48346 48400 48848 48850
subst 48399 48402 48385 48509 48851
+ 48391 1
= 48392 48853
refl 48390
law 48855
subst 48854 48344 48347 5376 48856
subst 48393 48394 48385 48852 48857
+ 48372 1
* 44327 48859
+ 48391 48487
= 48860 48861
* 48361 8
+ 48362 48493
= 48863 48864
all 48865
spec 74 42011 5376
spec 48866 48380 48867
spec 48862 1 48868
subst 48388 48390 48385 48858 48869
mp 48386 48387 48870
intro 48871
mp 48378 48382 48872
intro 48873
mp 48370 5376 48874
intro 48875
gen 48876
mp 48350 48359 48877
intro 48878
dne 48879
mp 48343 5376 48880
intro 48881
gen 48882
mp 48288 48334 48883
intro 48884
dne 48885
mp 48285 5376 48886
intro 48887
gen 48888
mp 424 5376 48889
intro 48890
dne 48891
intro 48892
intro 48893
intro 48894
intro 48895
gen 48896
gen 48897
gen 48898
gen 48899
mp 818 48275 48900
intro 48901
* 2180 69
= 48903 1
* 127 83
* 127 69
* 142 48906
= 48907 1
* 127 26628
* 161 163
= 1 48910
spec 39555 70 39556
refl 776
law 48913
subst 48911 776 48909 48912 48914
= 48907 1381
= 48906 1
= 1 31563
= 31563 1
= 31563 70
refl 26628
law 48921
subst 48920 70 1761 30536 48922
subst 48919 48220 48089 48239 48923
subst 48918 26628 48089 48924 48922
* 17 64
= 48557 1
= 48566 59
refl 2548
law 48929
subst 48928 69 3383 21203 48930
* 1761 5
spec 35504 5 35505
* 70 5
= 48574 1761
refl 48934
law 48936
subst 48935 70 1761 30536 48937
= 1 48574
spec 26645 5 35514
subst 48939 48934 48926 48940 48937
subst 48927 48934 48932 48938 48941
subst 48927 48932 2548 48933 48942
subst 48927 2548 48089 48931 48943
= 48906 391
refl 83
law 48946
subst 48945 59 64 26638 48947
subst 48917 48926 48089 48944 48948
subst 48917 48089 26628 48925 48949
refl 48905
law 48951
subst 48916 83 26628 48950 48952
subst 48908 48909 776 48915 48953
spec 47213 59 47214
subst 48904 48905 776 48954 48955
gen 48956
gen 48957
gen 48958
gen 48959
mp 781 48902 48960
intro 48961
* 17 47761
s 48963
= 2751 48964
imp 48965 89
all 48966
imp 48967 89
s 59
* 6 48969
= 48970 767
spec 48966 48969 5376
s 64
* 208 48973
* 1 1
* 1 48975
s 48976
= 48974 48977
* 6 5
s 48979
* 26811 48980
= 48981 1
+ 48975 48976
+ 48975 48983
+ 48975 48984
+ 1 48985
+ 1 48986
+ 1 48987
+ 51 48988
+ 51 48989
* 208 208
* 208 48991
s 48992
* 6 6
* 6 48994
s 48995
= 1 48996
= 48996 1
+ 48989 51
+ 765 766
+ 765 49000
+ 765 49001
+ 5 49002
+ 5 49003
+ 5 49004
+ 51 49005
+ 49006 51
= 49007 1
+ 48988 51
+ 51 49009
+ 49005 51
+ 51 49011
= 49012 663
= 49011 1
+ 51 48987
+ 1 49015
spec 14958 48987 14960
+ 48987 51
+ 1 49018
+ 49004 51
+ 5 49020
= 49021 8
= 49020 1
+ 51 48986
+ 1 49024
spec 14958 48986 14960
+ 48986 51
+ 1 49027
+ 49003 51
+ 5 49029
= 49030 8
= 49029 1
+ 51 48985
+ 1 49033
spec 14958 48985 14960
+ 48985 51
+ 1 49036
+ 49002 51
+ 5 49038
= 49039 8
= 49038 1
+ 51 48984
+ 48975 49042
+ 765 663
+ 765 1
+ 51 49045
= 49044 49046
+ 47761 8
+ 47761 1
+ 5 49049
= 49048 49050
all 49051
spec 34 48975 5376
spec 49052 51 49053
spec 49047 48984 49054
+ 48984 51
+ 48975 49056
+ 49001 51
+ 765 49058
= 49059 49045
= 49058 1
+ 51 48983
+ 48975 49062
spec 49047 48983 49054
+ 48983 51
+ 48975 49065
+ 49000 51
+ 765 49067
= 49068 49045
= 49067 1
+ 51 48976
+ 48975 49071
spec 49047 48976 49054
+ 48976 51
+ 48975 49074
+ 766 51
+ 765 49076
= 49077 49045
+ 766 1
+ 1 766
= 49079 49080
spec 15 48976 5376
spec 49081 51 49082
refl 49075
law 49084
subst 49078 49074 49071 49083 49085
+ 49000 1
+ 765 49079
= 49087 49088
+ 47761 5
+ 49090 1
= 49091 49048
all 49092
spec 23 48975 5376
spec 49093 48976 49094
spec 49089 51 49095
subst 49070 49075 49072 49086 49096
subst 49070 49072 49062 49073 49097
refl 49066
law 49099
subst 49069 49065 49062 49098 49100
+ 49001 1
+ 765 49087
= 49102 49103
spec 49093 48983 49094
spec 49104 51 49105
subst 49061 49066 49063 49101 49106
subst 49061 49063 49042 49064 49107
refl 49057
law 49109
subst 49060 49056 49042 49108 49110
+ 49002 1
+ 765 49102
= 49112 49113
spec 49093 48984 49094
spec 49114 51 49115
subst 49041 49057 49043 49111 49116
subst 49041 49043 49033 49055 49117
refl 49037
law 49119
subst 49040 49036 49033 49118 49120
+ 49003 1
+ 5 49112
= 49122 49123
spec 22 48985 14989
spec 49124 51 49125
subst 49032 49037 49034 49121 49126
subst 49032 49034 49024 49035 49127
refl 49028
law 49129
subst 49031 49027 49024 49128 49130
+ 49004 1
+ 5 49122
= 49132 49133
spec 22 48986 14989
spec 49134 51 49135
subst 49023 49028 49025 49131 49136
subst 49023 49025 49015 49026 49137
refl 49019
law 49139
subst 49022 49018 49015 49138 49140
+ 49005 1
+ 5 49132
= 49142 49143
spec 22 48987 14989
spec 49144 51 49145
subst 49014 49019 49016 49141 49146
subst 49014 49016 48989 49017 49147
refl 49010
law 49149
subst 49013 49009 48989 49148 49150
+ 49006 1
+ 51 49142
= 49152 49153
spec 20220 48988 20221
spec 49154 51 49155
subst 49008 49010 48990 49151 49156
s 48989
= 1 49007
+ 48989 0
s 49160
+ 49006 0
s 49162
= 49163 208
add0 48989
law 49165
refl 49161
law 49167
subst 49164 49160 48989 49166 49168
addS 48989 0
law 49170
subst 49008 49161 49158 49169 49171
refl 48999
law 49173
subst 49159 48999 49158 49172 49174
= 48996 208
= 48995 1
+ 1 48975
+ 1 49178
+ 51 49179
* 663 49180
+ 5 765
+ 5 49182
+ 51 49183
* 14736 49184
= 49185 1
+ 1 48984
+ 49180 49187
+ 5 49001
+ 49184 49189
= 49190 1
+ 49179 49187
+ 51 49192
+ 49183 49189
+ 51 49194
= 49195 663
= 49194 1
+ 49178 49187
+ 1 49198
+ 49182 49189
+ 5 49200
= 49201 8
= 49200 1
+ 48975 49187
+ 1 49204
+ 765 49189
+ 5 49206
= 49207 8
+ 765 8
+ 5 49045
= 49209 49210
spec 49052 1 49053
spec 49211 48984 49212
refl 49205
law 49214
subst 49208 49204 48986 49213 49215
+ 49182 1
= 49217 49210
spec 22 48975 14989
spec 49218 49187 49219
subst 49203 49205 48987 49216 49220
refl 49199
law 49222
subst 49202 49198 48987 49221 49223
+ 49183 1
+ 5 49217
= 49225 49226
spec 22 49178 14989
spec 49227 49187 49228
subst 49197 49199 48988 49224 49229
refl 49193
law 49231
subst 49196 49192 48988 49230 49232
+ 49184 1
+ 51 49225
= 49234 49235
spec 20220 49179 20221
spec 49236 49187 49237
subst 49191 49193 48989 49233 49238
* 51 49180
* 1 49180
+ 49240 49241
* 51 49184
* 5 49184
+ 49243 49244
= 49245 1
+ 49180 49241
+ 49184 49244
= 49248 49234
= 49244 1
* 1 49179
+ 52 49251
* 5 49183
+ 46000 49253
= 49254 1
+ 1 49251
+ 5 49253
= 49257 8
= 49253 1
* 1 49178
+ 48975 49260
* 5 49182
+ 765 49262
= 49263 49045
* 5 8
+ 765 59
= 49265 49266
spec 73 1 46052
spec 49267 48975 49268
refl 49261
law 49270
subst 49264 49260 48983 49269 49271
spec 49267 49178 49268
subst 49259 49261 48984 49272 49273
refl 49256
law 49275
subst 49258 49251 48984 49274 49276
+ 1 49253
= 49254 49278
refl 49252
law 49280
subst 49279 52 1 46060 49281
subst 49255 49256 49187 49277 49282
spec 46067 49179 46068
subst 49250 49252 49187 49283 49284
refl 49247
law 49286
subst 49249 49241 49187 49285 49287
+ 1 49244
= 49245 49289
= 49243 1
* 51 49179
+ 25130 49292
* 51 49183
+ 25130 49294
= 49295 1
+ 51 49292
+ 51 49294
= 49298 663
= 49294 1
* 51 49178
+ 55 49301
* 51 49182
+ 289 49303
= 49304 1
+ 1 49301
+ 5 49303
= 49307 8
= 49303 1
* 51 48975
+ 55 49310
* 51 765
+ 289 49312
= 49313 1
+ 1 49310
+ 5 49312
= 49316 8
spec 56 48975 5376
refl 49315
law 49319
subst 49317 49310 48975 49318 49320
+ 1 49312
= 49313 49322
refl 49311
law 49324
subst 49323 55 1 25640 49325
subst 49314 49315 49178 49321 49326
spec 25153 1 25154
spec 25152 48975 49328
subst 49309 49311 49178 49327 49329
refl 49306
law 49331
subst 49308 49301 49178 49330 49332
+ 1 49303
= 49304 49334
refl 49302
law 49336
subst 49335 55 1 25640 49337
subst 49305 49306 49179 49333 49338
spec 25152 49178 49328
subst 49300 49302 49179 49339 49340
refl 49297
law 49342
subst 49299 49292 49179 49341 49343
+ 1 49294
= 49295 49345
refl 49293
law 49347
subst 49346 25130 51 25142 49348
subst 49296 49297 49180 49344 49349
spec 25149 49179 25155
subst 49291 49293 49180 49350 49351
refl 49242
law 49353
subst 49290 49240 49180 49352 49354
subst 49246 49247 49188 49288 49355
spec 25168 1 25169
spec 25167 49180 49357
subst 49186 49242 49188 49356 49358
subst 49186 49188 48989 49239 49359
* 663 48991
* 14736 48994
= 49362 25165
= 48994 1
* 663 663
* 14736 14736
= 49366 1
+ 663 49178
spec 20219 49178 48321
* 1 663
+ 25147 49370
* 51 14736
* 5 14736
+ 49372 49373
= 49374 1
+ 663 49370
+ 14736 49373
= 49377 20218
= 49373 1
+ 52 48975
+ 46000 765
+ 1 765
= 49381 49382
refl 49380
law 49384
subst 49383 52 1 46060 49385
spec 46067 1 46068
subst 49379 49380 49178 49386 49387
refl 49376
law 49389
subst 49378 49370 49178 49388 49390
+ 1 49373
= 49374 49392
= 49372 1
+ 25130 289
= 49395 1
+ 51 55
+ 51 289
= 49398 663
refl 49397
law 49400
subst 49399 55 1 25640 49401
+ 1 289
= 49395 49403
refl 25148
law 49405
subst 49404 25130 51 25142 49406
subst 49396 49397 663 49402 49407
spec 25149 1 25155
subst 49394 25148 663 49408 49409
refl 49371
law 49411
subst 49393 25147 663 49410 49412
subst 49375 49376 49368 49391 49413
spec 25167 663 49357
subst 49367 49371 49368 49414 49415
subst 49367 49368 49180 49369 49416
* 663 208
* 14736 6
= 49419 25165
refl 49418
law 49421
subst 49420 208 663 30478 49422
* 1 6
= 48994 49424
refl 48991
law 49426
subst 49425 208 663 30478 49427
subst 49364 49418 49365 49423 49428
subst 49364 49365 49180 49417 49429
refl 49361
law 49431
subst 49363 48991 49180 49430 49432
* 1 48994
= 48995 49434
refl 48992
law 49436
subst 49435 208 663 30478 49437
subst 49177 49361 49181 49433 49438
subst 49177 49181 48989 49360 49439
refl 48993
law 49441
subst 49176 48992 48989 49440 49442
subst 48998 49158 48999 49175 49443
subst 48998 48999 48990 49157 49444
subst 48997 48993 48990 49445 49442
+ 51 663
+ 51 49178
* 49447 49448
+ 51 14736
+ 51 49182
* 49450 49451
= 49452 1
+ 1 49187
+ 51 49454
+ 49448 49455
+ 5 49189
+ 51 49457
+ 49451 49458
= 49459 1
+ 49178 49455
+ 51 49461
+ 49182 49458
+ 51 49463
= 49464 663
= 49463 1
+ 48975 49455
+ 1 49467
+ 765 49458
+ 5 49469
= 49470 8
= 49469 1
+ 48975 49454
+ 51 49473
+ 765 49457
+ 51 49475
= 49476 663
= 49475 1
spec 49211 49187 49212
subst 49478 49205 48987 49216 49479
refl 49474
law 49481
subst 49477 49473 48987 49480 49482
spec 49047 49454 49054
subst 49472 49474 49015 49483 49484
refl 49468
law 49486
subst 49471 49467 49015 49485 49487
spec 49218 49455 49219
subst 49466 49468 49016 49488 49489
subst 49466 49016 48989 49017 49490
refl 49462
law 49492
subst 49465 49461 48989 49491 49493
+ 49451 1
+ 51 49217
= 49495 49496
spec 20220 49178 20221
spec 49497 49455 49498
subst 49460 49462 48990 49494 49499
* 51 49448
* 663 49448
+ 49501 49502
* 51 49451
* 14736 49451
+ 49504 49505
= 49506 1
+ 49448 49502
+ 49451 49505
= 49509 49495
= 49505 1
+ 1 48983
+ 49448 49512
+ 5 49000
+ 49451 49514
= 49515 1
+ 49178 49512
+ 51 49517
+ 49182 49514
+ 51 49519
= 49520 663
= 49519 1
+ 48975 49512
+ 1 49523
+ 765 49514
+ 5 49525
= 49526 8
spec 49211 48983 49212
refl 49524
law 49529
subst 49527 49523 49187 49528 49530
spec 49218 49512 49219
subst 49522 49524 49454 49531 49532
refl 49518
law 49534
subst 49521 49517 49454 49533 49535
spec 49497 49512 49498
subst 49516 49518 49455 49536 49537
* 1 49448
+ 49501 49539
* 5 49451
+ 49504 49541
= 49542 1
+ 49448 49539
+ 49451 49541
= 49545 49495
= 49541 1
+ 52 49260
+ 46000 49262
= 49549 1
+ 1 49260
+ 5 49262
= 49552 8
refl 49551
law 49554
subst 49553 49260 48983 49269 49555
+ 1 49262
= 49549 49557
refl 49548
law 49559
subst 49558 52 1 46060 49560
subst 49550 49551 49512 49556 49561
spec 46067 49178 46068
subst 49547 49548 49512 49562 49563
refl 49544
law 49565
subst 49546 49539 49512 49564 49566
+ 1 49541
= 49542 49568
= 49504 1
+ 25130 49301
+ 25130 49303
= 49572 1
+ 51 49301
+ 51 49303
= 49575 663
refl 49574
law 49577
subst 49576 49301 49178 49330 49578
= 49572 49334
refl 49571
law 49581
subst 49580 25130 51 25142 49582
subst 49573 49574 49448 49579 49583
spec 25149 49178 25155
subst 49570 49571 49448 49584 49585
refl 49540
law 49587
subst 49569 49501 49448 49586 49588
subst 49543 49544 49513 49567 49589
spec 25167 49448 49357
subst 49511 49540 49513 49590 49591
subst 49511 49513 49455 49538 49592
refl 49508
law 49594
subst 49510 49502 49455 49593 49595
+ 1 49505
= 49506 49597
refl 49503
law 49599
subst 49598 49501 49448 49586 49600
subst 49507 49508 49456 49596 49601
* 49450 1
+ 55 25165
= 49603 49604
spec 25168 663 25169
spec 49605 49448 49606
subst 49453 49503 49456 49602 49607
subst 49453 49456 48990 49500 49608
* 208 1
s 49610
* 49447 49611
* 49450 48980
= 49613 49603
= 48980 1
+ 49178 51
+ 49182 51
= 49617 1
+ 51 48975
+ 1 49619
spec 14958 48975 14960
+ 48975 51
+ 1 49622
+ 765 51
+ 5 49624
= 49625 8
= 49045 49382
spec 15 48975 5376
spec 49627 51 49628
refl 49623
law 49630
subst 49626 49622 49619 49629 49631
spec 49218 51 49219
subst 49618 49623 49620 49632 49633
subst 49618 49620 49448 49621 49634
s 49178
= 1 49617
+ 49178 0
s 49638
+ 49182 0
s 49640
= 49641 208
add0 49178
law 49643
refl 49639
law 49645
subst 49642 49638 49178 49644 49646
addS 49178 0
law 49648
subst 49618 49639 49636 49647 49649
refl 49616
law 49651
subst 49637 49616 49636 49650 49652
= 48980 208
= 48979 1
* 663 1
* 14736 5
= 49657 1
+ 55 48975
+ 289 765
= 49660 49382
refl 49659
law 49662
subst 49661 55 1 25640 49663
spec 25167 1 49357
subst 49658 49659 49178 49664 49665
= 48979 64
refl 49610
law 49668
subst 49667 208 663 30478 49669
subst 49655 49656 49178 49666 49670
refl 49611
law 49672
subst 49654 49610 49178 49671 49673
subst 49615 49636 49616 49653 49674
subst 49615 49616 49448 49635 49675
refl 49612
law 49677
subst 49614 49611 49448 49676 49678
* 1 48980
= 48981 49680
s 208
= 26811 1
+ 663 51
+ 14736 51
= 49685 1
+ 51 4175
+ 51 14728
= 49688 663
refl 49687
law 49690
subst 49689 4175 663 14900 49691
spec 20219 51 48321
subst 49686 49687 49447 49692 49693
s 663
= 1 49685
+ 663 0
s 49697
+ 14736 0
s 49699
= 49700 208
add0 663
law 49702
refl 49698
law 49704
subst 49701 49697 663 49703 49705
addS 663 0
law 49707
subst 49686 49698 49695 49706 49708
refl 49684
law 49710
subst 49696 49684 49695 49709 49711
= 26811 208
refl 49682
law 49714
subst 49713 208 663 30478 49715
subst 49683 49695 49684 49712 49716
subst 49683 49684 49447 49694 49717
* 49682 49611
refl 49719
law 49720
subst 49681 49682 49447 49718 49721
subst 48982 49612 49449 49679 49722
subst 48982 49449 48990 49609 49723
subst 48982 48990 48993 49446 49724
subst 48978 208 5 29549 49725
mp 48971 48972 49726
intro 49727
mp 48968 5376 49728
intro 49729
gen 49730
mp 211 38246 49731
intro 49732
dne 49733
intro 49734
gen 49735
mp 773 48962 49736
intro 49737
mp 207 29507 28075
intro 49739
gen 49740
mp 764 49738 49741
intro 49742
imp 751 89
all 49744
= 44700 17
imp 49746 89
all 49747
imp 49748 89
imp 49749 89
imp 1021 49750
imp 49751 89
imp 49752 89
all 49753
imp 49754 89
* 208 5
spec 741 49756 5376
spec 49755 17 49757
imp 1029 89
all 49759
imp 49760 89
spec 49759 1 5376
imp 44707 1029
* 798 1
+ 49764 5
= 49765 476
imp 49766 89
all 49767
imp 49768 89
imp 49769 89
imp 41747 49770
imp 49771 89
imp 49772 41756
all 49773
= 744 304
imp 49775 89
all 49776
imp 49777 89
imp 49778 89
imp 314 49779
imp 49780 89
= 304 316
imp 49782 89
all 49783
imp 49784 89
imp 49785 89
imp 314 49786
imp 49787 89
imp 49781 49788
all 49789
all 49790
spec 755 127 5376
spec 49791 17 49792
spec 49774 5 49793
spec 49763 1 49794
mp 751 49795 5376
mp 323 49762 49796
intro 49797
mp 49761 5376 49798
intro 49799
gen 49800
mp 49745 49758 49801
intro 49802
dne 49803
gen 49804
gen 49805
gen 49806
mp 762 49743 49807
intro 49808
mp 750 5376 44846
intro 49810
dne 49811
mp 314 5376 49812
mp 748 5376 5376
intro 49814
intro 49815
mp 750 5376 49816
intro 49817
dne 49818
spec 877 1 5376
= 1 44859
subst 49821 744 142 5376 44867
subst 22862 744 316 44868 49822
mp 317 49820 49823
intro 49824
mp 879 5376 49825
intro 49826
gen 49827
mp 747 49819 49828
intro 49829
dne 49830
mp 320 49813 49831
intro 49832
intro 49833
gen 49834
gen 49835
gen 49836
gen 49837
mp 756 49809 49838
intro 49839
= 730 183
imp 49841 89
all 49842
imp 49843 89
imp 49844 89
imp 728 49845
imp 49846 89
imp 49847 89
all 49848
imp 49849 89
imp 740 49850
all 49851
= 38253 0
imp 49853 89
all 49854
imp 49855 89
imp 49856 89
imp 11548 49857
imp 49858 89
imp 49859 89
all 49860
imp 49861 89
ind 740
+ 58 0
= 49864 0
imp 49865 89
all 49866
imp 49867 89
imp 49868 89
imp 667 49869
imp 49870 89
spec 49860 0 5376
mp 667 5376 48290
* 208 0
+ 49874 0
= 49875 0
spec 49866 0 5376
* 6 0
+ 49878 0
= 49879 1
mul0 208
law 49881
add0 49874
law 49883
subst 49880 49874 0 49882 49884
mp 49876 49877 49885
intro 49886
mp 49868 49873 49887
intro 49888
mp 49871 49872 49889
intro 49890
mp 49862 49863 49891
+ 976 5
= 49893 348
imp 49894 89
all 49895
imp 49896 89
imp 49897 89
imp 35649 49898
imp 49899 89
imp 49900 89
all 49901
imp 49902 89
mp 734 5376 5376
intro 49904
intro 49905
mp 736 5376 49906
intro 49907
dne 49908
+ 32437 5
= 49910 540
imp 49911 89
all 49912
imp 49913 89
imp 49914 89
imp 38279 49915
imp 49916 89
imp 49917 89
all 49918
imp 49919 89
= 6 348
imp 49921 89
= 41955 540
imp 49923 89
all 49924
imp 49925 89
+ 976 183
= 49927 348
imp 49928 89
all 49929
imp 49930 89
imp 49931 89
imp 49926 49932
imp 49933 89
spec 49918 6 5376
imp 20806 89
= 3345 5
imp 49937 89
all 49938
imp 49939 89
imp 49936 49940
imp 11750 49941
spec 225 6 5376
spec 49942 348 49943
mp 44094 49944 5376
mp 49922 49945 5376
mp 49926 5376 49946
+ 729 6
= 49948 183
spec 49929 1 5376
+ 973 183
= 49951 1
s 730
s 44889
= 49954 208
refl 49953
law 49956
subst 49955 730 17 5376 49957
addS 729 5
law 49959
subst 49952 49953 183 49958 49960
mp 49949 49950 49961
intro 49962
mp 49931 49947 49963
intro 49964
mp 49934 49935 49965
intro 49966
mp 49920 5376 49967
intro 49968
+ 976 0
= 49970 348
imp 49971 89
all 49972
imp 49973 89
imp 49974 89
imp 32539 49975
imp 49976 89
spec 49918 0 5376
spec 667 127 5376
mp 32539 5376 49979
* 348 208
+ 49981 0
= 49982 183
spec 49972 208 5376
+ 45304 0
= 49985 1
+ 729 348
= 45150 1
+ 64 1
+ 64 183
= 49989 49990
= 1 540
= 1 183
refl 6
law 49994
subst 49993 6 348 5376 49995
subst 49992 348 6 49996 21224
+ 58 6
refl 49998
law 49999
subst 49991 6 348 49997 50000
subst 49988 49948 183 49961 50001
mulS 348 1
law 50003
add0 49981
law 50005
subst 49986 49981 49987 50004 50006
subst 49986 49987 183 50002 50007
mp 49983 49984 50008
intro 50009
mp 49974 49980 50010
intro 50011
mp 49977 49978 50012
intro 50013
mp 49920 5376 50014
intro 50015
mp 49922 49969 50016
intro 50017
dne 50018
mp 49920 5376 50019
intro 50020
gen 50021
mp 733 49909 50022
intro 50023
dne 50024
intro 50025
mp 736 5376 45042
intro 50027
dne 50028
mp 728 50026 50029
mp 49903 5376 50030
intro 50031
gen 50032
mp 739 5376 50033
intro 50034
dne 50035
intro 50036
gen 50037
mp 49852 49892 50038
gen 50039
mp 742 49840 50040
intro 50041
imp 3343 255
imp 676 50043
all 50044
imp 50045 714
imp 50046 89
imp 50047 89
imp 676 50048
imp 50049 89
imp 50050 89
all 50051
imp 50052 89
imp 722 50053
all 50054
imp 1942 255
imp 676 50056
all 50057
imp 50058 215
imp 50059 89
imp 50060 89
imp 676 50061
imp 50062 89
imp 50063 89
all 50064
imp 50065 89
ind 722
= 59 183
imp 50068 89
all 50069
imp 50070 89
imp 1942 50071
imp 676 50072
all 50073
imp 117 89
imp 50074 50075
imp 50076 89
imp 50077 89
imp 667 50078
imp 50079 89
spec 50064 208 5376
spec 13701 0 19276
mp 676 50082 5376
mp 1942 50083 5376
mp 3382 29667 50084
intro 50085
dne 50086
intro 50087
intro 50088
gen 50089
mp 50074 5376 50090
mp 117 50091 44682
intro 50092
mp 50077 49873 50093
intro 50094
mp 50080 50081 50095
intro 50096
mp 50066 50067 50097
imp 29832 255
imp 676 50099
all 50100
imp 50101 18100
imp 50102 89
imp 50103 89
imp 676 50104
imp 50105 89
imp 50106 89
all 50107
imp 50108 89
* 5 183
= 663 50110
imp 50111 89
all 50112
imp 50113 89
* 17 348
= 59 50115
imp 50116 89
all 50117
imp 50118 89
imp 3343 50119
imp 676 50120
all 50121
= 128 50110
imp 50123 89
all 50124
imp 50125 89
imp 50126 89
imp 50122 50127
imp 50128 89
imp 50129 89
imp 50114 50130
imp 50131 89
spec 50107 49424 5376
spec 682 6 30621
mp 676 50134 5376
mp 3339 50135 29866
mp 50114 5376 50136
imp 49993 89
spec 35046 183 35048
imp 789 273
imp 676 50140
spec 50141 1 5376
mp 676 50142 5376
spec 697 17 35650
spec 224 183 47643
mp 3343 50145 5376
mp 50138 50146 5376
mp 728 50144 50147
mp 710 50143 50148
mp 255 50139 50149
mp 50119 5376 50150
intro 50151
= 64 50110
spec 50117 5 5376
= 1761 50115
subst 258 1 183 5376 15391
* 1 348
= 729 50157
spec 66 183 5376
spec 50158 5 50159
subst 50155 183 1 50156 50160
mp 50153 50154 50161
intro 50162
mp 50119 5376 50163
intro 50164
mp 50138 50152 50165
intro 50166
dne 50167
intro 50168
intro 50169
gen 50170
mp 50122 5376 50171
= 8 50110
imp 50173 89
all 50174
imp 50175 89
spec 19424 1 19425
spec 19062 49424 50177
mp 136 50178 5376
spec 705 1 5376
spec 704 6 50180
mp 3339 50181 29866
mp 50176 50179 50182
mp 50126 50172 50183
intro 50184
mp 50129 50137 50185
intro 50186
mp 50132 50133 50187
intro 50188
intro 50189
mp 136 5376 5376
intro 50191
intro 50192
mp 715 5376 50193
intro 50194
dne 50195
mp 136 50190 50196
intro 50197
mp 713 5376 5376
intro 50199
intro 50200
mp 715 5376 50201
intro 50202
dne 50203
mp 713 50198 50204
intro 50205
mp 716 5376 5376
intro 50207
intro 50208
mp 718 5376 50209
intro 50210
dne 50211
mp 716 50206 50212
intro 50213
mp 718 5376 44060
intro 50215
dne 50216
mp 676 50214 50217
intro 50218
mp 719 50219 5376
mp 50109 5376 50220
intro 50221
gen 50222
mp 721 5376 50223
intro 50224
dne 50225
intro 50226
gen 50227
mp 50055 50098 50228
gen 50229
mp 724 50042 50230
intro 50231
+ 21307 1
= 50233 69
imp 50234 89
all 50235
imp 50236 89
= 25 21307
imp 50238 89
all 50239
imp 50240 89
= 128 21309
imp 50242 89
all 50243
imp 50244 89
+ 21309 1
= 50246 5
imp 50247 89
all 50248
imp 50249 89
imp 50250 136
imp 50245 50251
spec 19063 46000 19064
spec 50252 59 50253
= 5 46000
imp 2195 136
spec 125 5 5376
spec 50256 46000 50257
= 1 21307
refl 46000
law 50260
subst 50259 46000 5 39999 50261
mp 50255 50258 50262
mp 50241 50254 50263
= 50246 163
imp 50265 89
all 50266
imp 50267 89
imp 676 50268
imp 18026 50269
all 21032
= 21034 163
imp 50272 89
all 50273
imp 50274 89
imp 123 50275
imp 36242 50276
all 50277
all 50278
spec 172 5 5376
spec 50279 5 50280
spec 50271 51 50281
spec 50270 1 50282
mp 35551 50283 35569
mp 676 50284 5376
mp 50237 50264 50285
intro 50286
gen 50287
gen 50288
mp 706 50232 50289
intro 50290
+ 16158 1
= 50292 14728
imp 50293 89
all 50294
imp 50295 89
= 14878 18
imp 50297 89
all 50298
imp 50299 89
imp 50300 1725
all 50301
spec 181 5 5376
spec 50302 1 50303
spec 179 51 50304
= 184 14728
imp 50306 89
all 50307
imp 50308 89
= 50292 183
imp 50310 89
all 50311
imp 50312 89
+ 20229 1
= 50314 348
imp 50315 89
all 50316
imp 50317 89
= 50314 5
imp 50319 89
all 50320
imp 50321 89
imp 11750 50322
imp 50318 50323
+ 15004 1
= 50325 17
imp 50326 89
all 50327
imp 50328 89
= 50325 5
imp 50330 89
all 50331
imp 50332 89
imp 123 50333
imp 50329 50334
all 50335
spec 140 14728 5376
spec 50336 6 50337
spec 50324 4175 50338
= 14728 6
imp 20807 50322
spec 125 14728 5376
spec 50341 6 50342
subst 49993 6 14736 20821 49995
subst 20807 14736 6 50344 16162
mp 50340 50343 50345
mp 50313 50339 50346
= 7 14728
imp 50348 89
all 50349
imp 50350 89
imp 201 11750
imp 36250 50352
spec 19471 208 19472
spec 50353 4175 50354
mp 188 50355 5376
= 208 4175
spec 30453 4175 30454
subst 30458 4175 663 14900 30469
subst 30452 663 4175 50359 30478
mp 50357 50358 50360
mp 50351 50356 50361
mp 50309 50347 50362
mp 50296 50305 50363
intro 50364
gen 50365
gen 50366
mp 699 50291 50367
intro 50368
= 1381 774
imp 50370 89
all 50371
imp 50372 89
* 127 64
= 50374 69
spec 50371 64 5376
* 142 3383
= 50377 1
* 391 5
* 2086 17
= 50380 1761
refl 50379
law 50382
subst 50381 391 17 5376 50383
= 1 50380
spec 31555 5 34596
subst 50385 50379 50374 50386 50383
subst 50378 50379 69 50384 50387
mp 50375 50376 50388
intro 50389
mp 50373 5376 50390
intro 50391
gen 50392
mp 687 5376 50393
intro 50394
dne 50395
intro 50396
gen 50397
gen 50398
gen 50399
mp 696 50369 50400
intro 50401
+ 25130 1
= 50403 69
imp 50404 89
all 50405
imp 50406 89
= 663 25130
imp 50408 89
all 50409
imp 50410 89
= 50403 5
imp 50412 89
all 50413
imp 50414 89
imp 50415 676
imp 50411 50416
spec 13702 25130 13703
spec 50417 59 50418
= 51 25130
= 51 1
imp 50421 676
spec 125 51 5376
spec 50422 25130 50423
= 1 25130
refl 25130
law 50426
subst 50425 25130 51 25142 50427
mp 50420 50424 50428
mp 50411 50419 50429
= 50403 163
imp 50431 89
all 50432
imp 50433 89
imp 676 50434
imp 906 50435
= 45558 2086
imp 50437 89
all 50438
imp 50439 89
imp 123 50440
imp 785 50441
all 50442
spec 45573 5 45574
spec 50443 51 50444
spec 50436 1 50445
mp 672 50446 5376
mp 676 50447 5376
mp 50407 50430 50448
intro 50449
intro 50450
gen 50451
gen 50452
mp 684 50402 50453
intro 50454
gen 36515
mp 668 50455 50456
intro 50457
= 51 490
imp 50459 89
all 50460
imp 50461 89
imp 50462 89
imp 489 50463
imp 50464 89
imp 42859 50465
imp 647 50466
all 50467
all 50468
imp 50469 42878
imp 50470 89
imp 50471 89
imp 42852 50472
imp 50473 89
imp 50474 89
all 50475
imp 50476 89
spec 660 51 5376
= 485 42919
imp 50479 89
all 50480
imp 50481 89
+ 42924 483
= 51 50483
imp 50484 89
all 50485
imp 50486 89
imp 50487 89
imp 50482 50488
imp 50489 89
imp 42916 50490
imp 647 50491
all 50492
all 50493
imp 50494 42937
imp 50495 89
imp 50496 89
imp 42901 50497
imp 50498 89
spec 50475 51 5376
mp 50494 5376 43033
mp 42901 50501 43010
intro 50502
mp 50496 43011 50503
intro 50504
mp 50499 50500 50505
intro 50506
mp 50477 50478 50507
intro 50508
mp 662 50458 50509
intro 50510
imp 1254 206
= 17387 304
= 502 5102
imp 50514 89
all 50515
imp 50516 89
+ 5107 350
= 17 50518
imp 50519 89
all 50520
imp 50521 89
imp 50522 89
imp 50517 50523
imp 50524 89
imp 50525 89
imp 5100 50526
imp 50527 89
imp 50528 89
imp 303 50529
imp 50530 89
imp 50531 89
all 50532
imp 50533 89
imp 50534 89
all 50535
imp 50536 89
imp 28847 610
imp 50538 89
imp 50539 89
imp 50537 50540
imp 50541 89
imp 50542 89
imp 50513 50543
imp 50544 89
imp 50545 89
all 50546
imp 50547 89
imp 50548 89
all 50549
imp 50550 89
imp 50551 89
all 50552
imp 50553 89
imp 50554 89
all 50555
imp 50556 89
imp 4621 50557
imp 50558 89
imp 50512 50559
imp 50560 89
imp 50561 206
imp 1254 50562
imp 19223 206
= 475 324
imp 5590 613
imp 50566 89
imp 50567 89
imp 50565 50568
imp 50569 89
imp 50570 89
all 50571
imp 50572 89
imp 50573 89
all 50574
imp 50575 89
imp 50576 89
all 50577
imp 50578 89
imp 50579 89
all 50580
imp 50581 89
imp 17381 50582
imp 50583 89
imp 50564 50584
imp 50585 89
imp 50586 206
imp 19223 50587
all 50588
spec 638 17 5376
spec 50589 5 50590
spec 50563 1 50591
mp 469 50592 5376
mp 634 50593 5376
intro 50594
gen 50595
intro 50596
gen 50597
gen 50598
mp 643 50511 50599
intro 50600
mp 470 5376 5376
intro 50602
intro 50603
mp 633 5376 50604
intro 50605
dne 50606
mp 469 50607 5376
intro 50608
intro 50609
gen 50610
gen 50611
gen 50612
mp 639 50601 50613
intro 50614
mp 461 5376 15944
intro 50616
dne 50617
mp 412 50618 5376
mp 206 5376 50619
intro 50620
imp 1368 432
imp 50622 89
imp 50623 89
all 50624
imp 50625 89
imp 438 1386
imp 1379 50627
imp 50628 89
imp 50626 50629
imp 50630 89
imp 50631 89
imp 430 50632
imp 50633 89
imp 50634 89
imp 1336 50635
imp 50636 89
imp 50637 89
all 50638
imp 50639 89
imp 50640 206
spec 458 5 5376
spec 50641 1 50642
mp 460 5376 5376
intro 50644
intro 50645
mp 461 5376 50646
intro 50647
dne 50648
mp 280 50649 5376
mp 456 50643 50650
mp 206 5376 50651
intro 50652
mp 412 50621 50653
intro 50654
dne 50655
intro 50656
gen 50657
gen 50658
mp 465 50615 50659
intro 50660
imp 3141 432
imp 50662 89
imp 50663 89
all 50664
imp 50665 89
imp 50666 50629
imp 50667 89
imp 50668 89
imp 5477 50669
imp 50670 89
imp 50671 89
imp 3129 50672
imp 50673 89
imp 50674 1337
imp 1676 432
imp 50676 89
imp 50677 89
all 50678
imp 50679 89
imp 438 1684
imp 1646 50681
imp 50682 89
imp 50680 50683
imp 50684 89
imp 50685 89
imp 430 50686
imp 50687 89
imp 50688 89
imp 3433 50689
imp 50690 89
imp 50691 285
all 50692
spec 452 17 5376
spec 50693 5 50694
spec 50675 1 50695
mp 449 50696 5376
mp 285 5376 50697
intro 50698
gen 50699
mp 455 5376 50700
intro 50701
dne 50702
intro 50703
gen 50704
gen 50705
mp 459 50661 50706
intro 50707
mp 429 5376 13642
intro 50709
mp 440 5376 5376
intro 50711
intro 50712
mp 442 5376 50713
intro 50714
dne 50715
mp 440 50710 50716
intro 50717
mp 437 5376 5376
intro 50719
intro 50720
mp 442 5376 50721
intro 50722
dne 50723
mp 437 50718 50724
intro 50725
mp 443 5376 5376
intro 50727
intro 50728
mp 445 5376 50729
intro 50730
dne 50731
mp 443 50726 50732
intro 50733
mp 430 5376 5376
intro 50735
intro 50736
mp 445 5376 50737
intro 50738
dne 50739
mp 430 50734 50740
intro 50741
mp 446 5376 5376
intro 50743
intro 50744
mp 448 5376 50745
intro 50746
dne 50747
mp 446 50742 50748
intro 50749
mp 286 5376 5376
intro 50751
intro 50752
mp 448 5376 50753
intro 50754
dne 50755
mp 286 50750 50756
intro 50757
mp 449 50758 5376
intro 50759
gen 50760
gen 50761
gen 50762
mp 453 50708 50763
intro 50764
imp 258 89
spec 224 5 47643
mp 219 50767 19990
spec 50256 1 50257
subst 258 1 5 5376 15391
mp 119 50769 50770
mp 123 5376 50771
intro 50772
mp 50766 50768 50773
intro 50774
gen 50775
gen 50776
mp 428 50765 50777
intro 50778
intro 28150
gen 50780
intro 50781
gen 50782
gen 50783
mp 421 50779 50784
intro 50785
imp 132 89
= 236 235
= 235 39521
imp 50789 35683
imp 4621 50790
= 39521 236
imp 50792 1921
imp 1725 50793
all 50794
spec 241 5 5376
spec 50795 17 50796
spec 50791 1 50797
spec 18101 5 18102
mp 50787 50799 5376
mp 474 50798 50800
* 127 6
= 1 50802
refl 235
law 50804
subst 50803 235 236 5376 50805
mp 50788 50801 50806
subst 274 5 17 50807 5462
mp 37 5376 50808
intro 50809
= 39521 235
imp 50811 18578
imp 147 50812
* 142 208
= 50814 236
imp 50815 28266
imp 19421 50816
all 50817
spec 241 17 5376
spec 50818 5 50819
spec 50813 1 50820
mp 132 50821 5376
mp 237 50822 5376
mp 37 5376 50823
intro 50824
mp 50787 50810 50825
intro 50826
dne 50827
intro 50828
gen 50829
gen 50830
gen 50831
mp 245 50786 50832
intro 50833
= 49424 0
= 142 143
= 1 20237
refl 20235
law 50838
subst 50837 20235 127 20241 50839
subst 50836 0 1 16100 50840
subst 6261 128 17 5376 50841
intro 50842
= 49989 0
= 21208 0
imp 50845 206
spec 233 64 5376
spec 50846 1 50847
+ 3383 5
= 50849 1
= 1 50110
mulS 1 5
law 50852
refl 49424
law 50854
subst 50851 49424 49989 50853 50855
subst 50850 49424 0 5376 50856
mp 50844 50848 50857
mp 206 50843 50858
intro 50859
+ 50802 49424
+ 50802 0
= 50861 50862
+ 1 50110
= 50864 18508
= 50110 0
imp 50865 50866
+ 1 50115
= 50868 13
= 50115 5
imp 50869 50870
all 50871
spec 46 49424 5376
spec 50872 0 50873
spec 50867 50802 50874
* 142 183
+ 50876 50110
= 50877 1
* 128 6
* 14877 183
= 50880 1
+ 50876 0
= 1 50882
add0 50802
law 50884
refl 50862
law 50886
subst 50883 50862 50802 50885 50887
= 1 50876
refl 50802
law 50890
subst 50889 50802 4451 5376 50891
subst 21301 50802 50862 50888 50892
* 1 183
= 50880 50894
refl 50879
law 50896
subst 50895 128 17 5376 50897
subst 50881 4451 50862 50893 50898
+ 3204 127
+ 64 50900
+ 1 50901
= 1 50880
* 4103 14736
* 25678 20663
= 50905 1
+ 1 64
+ 50907 50900
+ 48534 1
+ 5 21208
= 50909 50910
spec 22 64 14989
spec 50911 50900 50912
* 1 14736
* 127 14736
+ 50914 50915
* 5 20663
* 142 20663
+ 50917 50918
= 50919 1
+ 50907 50915
+ 48534 50918
= 50922 50909
= 50918 1
+ 127 3204
spec 20230 3204 20231
+ 21309 163
+ 35091 161
= 50928 1
+ 127 163
+ 142 161
= 50931 143
refl 50930
law 50933
subst 50932 163 3204 31566 50934
= 50928 42776
spec 53 127 5376
refl 50927
law 50938
subst 50936 21309 127 50937 50939
subst 50929 50930 50925 50935 50940
* 142 663
+ 35091 1381
= 50942 50943
spec 48601 51 48602
spec 50944 5 50945
subst 50924 50927 50925 50941 50946
subst 50924 50925 50900 50926 50947
refl 50921
law 50949
subst 50923 50915 50900 50948 50950
+ 1 50918
= 50919 50952
= 50917 1
+ 52 64
+ 46000 3383
= 50956 21198
refl 50955
law 50958
subst 50957 52 1 46060 50959
spec 46067 5 46068
subst 50954 50955 50907 50960 50961
refl 50916
law 50963
subst 50953 50914 50907 50962 50964
subst 50920 50921 50908 50951 50965
* 25678 1
+ 59 1381
= 50967 50968
spec 79 127 46078
spec 50969 14736 50970
subst 50906 50916 50908 50966 50971
subst 50906 50908 50902 50913 50972
* 4103 6
* 25678 183
= 50975 50967
refl 50974
law 50977
subst 50976 6 14736 20821 50978
spec 20230 1 20231
subst 50895 128 4103 50980 50897
subst 50881 50974 50904 50979 50981
subst 50881 50904 50902 50973 50982
subst 50903 50879 50902 50983 50897
+ 50900 50907
+ 2303 142
+ 50986 48534
= 50987 1
+ 64 127
+ 1 50989
+ 3204 50990
+ 3383 142
+ 5 50992
+ 2303 50993
= 50994 1
+ 3204 50989
+ 1 50996
+ 2303 50992
+ 5 50998
= 50999 8
+ 2303 21208
+ 3383 42628
= 51001 51002
spec 48705 64 48706
spec 51003 127 51004
refl 50997
law 51006
subst 51000 50996 50901 51005 51007
spec 48705 1 48706
spec 47795 50989 51009
subst 50995 50997 50902 51008 51010
+ 127 50907
+ 3204 51012
+ 142 48534
+ 2303 51014
= 51015 42628
= 51014 1
+ 127 64
+ 1 51018
+ 142 3383
+ 5 51020
= 51021 8
spec 20230 64 20231
refl 51019
law 51024
subst 51022 51018 50989 51023 51025
spec 14786 64 14822
subst 51017 51019 50990 51026 51027
refl 51013
law 51029
subst 51016 51012 50990 51028 51030
+ 50986 1
+ 2303 143
= 51032 51033
+ 1301 5
+ 51035 1
= 51036 48701
all 51037
spec 23 3204 5376
spec 51038 127 51039
spec 51034 50907 51040
subst 50988 51013 50991 51031 51041
subst 50988 50991 50902 51011 51042
+ 50900 49424
+ 50986 50110
= 51045 51032
= 50110 1
= 50110 59
subst 51048 6 14736 20821 50855
subst 51047 50914 50907 50962 51049
refl 51044
law 51051
subst 51046 49424 50907 51050 51052
= 50877 50864
= 50876 1
= 50876 1381
subst 51056 6 14736 20821 50891
subst 51055 50915 50900 50948 51057
refl 50861
law 51059
subst 51054 50802 50900 51058 51060
subst 50878 51044 50985 51053 51061
subst 50878 50985 50902 51043 51062
subst 50878 50902 50879 50984 51063
subst 50878 50879 50862 50899 51064
mp 50863 50875 51065
mp 50835 50860 51066
mp 18578 5376 51067
intro 51068
gen 51069
mp 131 5376 51070
intro 51071
dne 51072
intro 51073
intro 51074
gen 51075
gen 51076
gen 51077
mp 242 50834 51078
intro 51079
+ 5 208
= 51081 0
= 208 0
imp 51082 51083
imp 232 51084
all 51085
= 18508 0
imp 51087 429
ind 232
mp 51088 51089 18495
= 9 0
nz 8
law 51092
= 20068 1
+ 17 6
= 1 51095
addS 5 1
law 51097
refl 51081
law 51099
subst 51096 51081 9 51098 51100
subst 51094 51081 0 5376 51101
mp 51091 51093 51102
intro 51103
dne 51104
intro 51105
intro 51106
gen 51107
mp 51086 51090 51108
gen 51109
mp 234 51080 51110
intro 51111
spec 19471 1 19472
spec 11752 5 51113
spec 42227 1 42228
mp 123 51115 5376
mp 202 51116 5376
mp 201 51114 51117
mp 219 51118 5376
mp 19457 19458 51119
intro 51120
dne 51121
intro 51122
intro 51123
gen 51124
gen 51125
mp 230 51112 51126
intro 51127
spec 1252 1 5376
+ 540 5
= 51130 1
= 1 148
refl 150
law 51133
subst 51132 150 17 5376 51134
subst 1969 17 150 51135 17955
= 51130 143
+ 51 4103
+ 127 208
+ 142 6
= 1 51140
= 51140 1
+ 142 14736
= 51143 1
+ 51 14877
= 51145 663
refl 14795
law 51147
subst 51146 128 4103 50980 51148
spec 14829 1 14830
subst 51144 14795 51138 51149 51150
= 51140 143
refl 51139
law 51153
subst 51152 208 663 30478 51154
subst 51142 14794 51138 51151 51155
subst 51141 51139 51138 51156 51154
+ 20194 1
+ 15001 5
= 51159 1
+ 15001 1
= 51161 14828
spec 20220 127 20221
spec 51162 1 51163
subst 51160 14795 51138 51149 51164
= 51130 13
refl 349
law 51167
subst 51166 348 20194 20251 51168
subst 51131 51158 51138 51165 51169
subst 51131 51138 51139 51157 51170
subst 51137 208 5 29549 51171
subst 51131 150 17 51136 51172
mp 466 51129 51173
intro 51174
mp 1254 5376 51175
intro 51176
gen 51177
mp 211 29508 51178
intro 51179
dne 51180
mp 469 5376 51181
intro 51182
= 127 128
subst 51184 0 1 16100 40034
subst 16156 25 5 5376 51185
mp 37 5376 51186
intro 51187
dne 51188
mp 469 5376 51189
intro 51190
mp 207 51183 51191
intro 51192
dne 51193
mp 469 5376 51194
intro 51195
gen 51196
mp 122 5376 51197
intro 51198
dne 51199
intro 51200
intro 51201
gen 51202
gen 51203
mp 226 51128 51204
intro 51205
= 8 183
imp 51207 89
all 51208
imp 51209 89
imp 3180 51210
all 51211
imp 221 51212
all 51213
imp 112 89
imp 51215 1942
all 51216
ind 221
mp 112 5376 5464
intro 51219
dne 51220
intro 51221
gen 51222
mp 51217 51218 51223
spec 189 17 19578
spec 18101 1 5376
imp 1040 36226
spec 190 17 5376
spec 51227 1 51228
mp 136 51229 5376
subst 4601 208 5 29549 51230
mp 469 5376 51231
intro 51232
mp 714 51226 51233
mp 710 51225 51234
subst 29832 208 5 29549 51235
mp 35578 5376 51236
intro 51237
gen 51238
mp 211 29508 51239
intro 51240
dne 51241
mp 51210 5376 51242
intro 51243
spec 112 6 5376
subst 3343 0 1 16100 51245
mp 51210 5376 51246
intro 51247
mp 207 51244 51248
intro 51249
dne 51250
intro 51251
gen 51252
intro 51253
gen 51254
mp 51214 51224 51255
mp 222 51206 51256
intro 51257
imp 51083 89
= 6 208
imp 51260 89
all 51261
imp 51262 89
imp 51259 51263
imp 213 51264
all 51265
= 0 208
imp 51267 89
all 51268
imp 51269 89
imp 438 51270
ind 213
dne 50710
intro 51273
mp 51271 51272 51274
= 208 208
spec 51261 1 5376
refl 208
law 51278
mp 51276 51277 51279
intro 51280
intro 51281
intro 51282
gen 51283
mp 51266 51275 51284
mp 214 51258 51285
intro 51286
mp 201 51114 5376
spec 124 5 15992
subst 274 5 1 5376 5462
mp 258 51289 51290
mp 219 51288 51291
mp 19457 19458 51292
intro 51293
intro 51294
gen 51295
gen 51296
mp 205 51287 51297
intro 51298
nz 1
law 51300
= 51081 20025
+ 1 6
= 51303 18508
imp 51304 3334
= 22589 13
= 183 5
imp 51306 51307
all 51308
spec 46 208 5376
spec 51309 0 51310
spec 51305 5 51311
= 51095 1
= 1 20809
refl 20025
law 51315
subst 51314 20025 5 20813 51316
subst 48301 5 20025 51317 5376
+ 17 14736
= 51319 1
spec 14762 1 14763
subst 51320 14957 48298 48308 51321
= 51095 25
subst 51323 208 663 30478 51100
subst 51313 14956 48298 51322 51324
subst 51313 48298 7 48319 51325
subst 51313 7 20025 51318 51326
mp 51302 51312 51327
mp 51083 51301 51328
mp 89 5376 51329
intro 51330
gen 51331
mp 194 5376 51332
intro 51333
dne 51334
intro 51335
gen 51336
mp 197 51299 51337
intro 51338
spec 36248 1 5376
= 21417 208
subst 19365 25 5 5376 19367
subst 274 5 25 51342 5462
= 21417 1
+ 51 42
s 25
= 1 21418
= 21418 1
+ 42 51
+ 6262 51
= 51350 1
+ 1 20663
spec 14958 17 14960
+ 1 16158
+ 5 20229
= 51355 8
refl 51354
law 51357
subst 51356 16158 20663 20669 51358
= 19311 14751
spec 22 17 14989
spec 51360 51 51361
subst 51351 51354 51352 51359 51362
subst 51351 51352 51345 51353 51363
s 42
= 1 51350
+ 42 0
s 51367
+ 6262 0
s 51369
= 51370 208
add0 42
law 51372
refl 51368
law 51374
subst 51371 51367 42 51373 51375
addS 42 0
law 51377
subst 51351 51368 51365 51376 51378
refl 51349
law 51380
subst 51366 51349 51365 51379 51381
= 21418 208
refl 51346
law 51384
subst 51383 25 42 15053 51385
subst 51348 51365 51349 51382 51386
subst 51348 51349 51345 51364 51387
subst 51347 51346 51345 51388 51385
+ 20194 5
= 51390 1
+ 51 150
= 51392 663
refl 14761
law 51394
subst 51393 25 42 15053 51395
= 51158 14795
spec 20220 17 20221
spec 51397 1 51398
subst 51391 14761 51345 51396 51399
= 21417 13
refl 184
law 51402
subst 51401 183 20663 20868 51403
subst 51344 48309 51345 51400 51404
subst 51344 51345 51346 51389 51405
subst 51341 25 5 51343 51406
mp 185 51340 51407
intro 51408
mp 36250 5376 51409
intro 51410
gen 51411
mp 122 5376 51412
intro 51413
dne 51414
intro 51415
gen 51416
gen 51417
mp 191 51339 51418
intro 51419
spec 145 1 5376
+ 128 5
= 51422 18
= 14878 128
= 14877 127
imp 51424 51425
= 43634 8
= 9953 5
imp 51427 51428
all 51429
spec 40 128 5376
spec 51430 17 51431
spec 51426 5 51432
+ 14877 17
= 51434 1
+ 1 6262
+ 148 5
= 1 51437
= 51437 1
+ 14147 5
= 51440 1
+ 5 4103
spec 32 127 14755
+ 17 14877
= 51444 25
refl 14751
law 51446
subst 51445 128 4103 50980 51447
+ 17 143
= 19332 51449
spec 6318 127 6319
spec 51450 1 51451
subst 51441 14751 51442 51448 51452
subst 51441 51442 51436 51443 51453
= 51437 13
refl 174
law 51456
subst 51455 150 6262 37637 51457
subst 51439 19311 51436 51454 51458
subst 51438 174 51436 51459 51457
+ 4103 5
+ 25678 17
= 51462 1
+ 1 150
+ 5 148
= 51465 8
refl 51464
law 51467
subst 51466 150 6262 37637 51468
+ 25678 1
= 51470 14785
spec 22 127 14989
spec 51471 5 51472
subst 51463 51464 51436 51469 51473
= 51434 42
refl 51422
law 51476
subst 51475 128 4103 50980 51477
subst 51435 51461 51436 51474 51478
subst 51435 51436 174 51460 51479
subst 51435 174 18 5376 51480
mp 51423 51433 51481
mp 129 51421 51482
intro 51483
mp 147 5376 51484
intro 51485
gen 51486
mp 177 5376 51487
intro 51488
dne 51489
intro 51490
gen 51491
gen 51492
gen 51493
mp 182 51420 51494
intro 51495
= 4977 161
imp 51497 89
all 51498
imp 51499 89
= 4900 1559
imp 51501 89
all 51502
imp 51503 89
+ 3204 1381
+ 1559 51505
= 51506 161
spec 51502 51505 5376
+ 2303 64
+ 4899 51509
= 51510 1495
= 1 25255
refl 888
law 51513
subst 51512 888 142 5376 51514
subst 3613 142 888 51515 7708
* 25255 5
+ 2303 51517
+ 4899 51518
* 25255 1
= 51519 51520
= 1 14877
refl 128
law 51523
subst 51522 128 17 5376 51524
subst 1969 17 128 51525 17955
= 51519 1
+ 3204 1301
+ 19617 51528
+ 64 51529
* 888 128
* 25255 14877
= 1 51532
= 51532 1
* 14808 4103
* 23039 25678
= 51536 1
+ 64 3204
+ 19617 1301
+ 51538 51539
+ 3383 2303
+ 1425 4063
+ 51541 51542
= 51543 1
+ 3204 51539
+ 64 51545
+ 2303 51542
+ 3383 51547
= 51548 21208
+ 2303 19597
+ 1425 42628
= 51550 51551
spec 48705 19617 48706
spec 51552 1301 51553
refl 51546
law 51555
subst 51549 51545 51529 51554 51556
+ 51541 1
= 51558 51002
spec 46697 3204 46698
spec 51559 51539 51560
subst 51544 51546 51530 51557 51561
* 5 4103
* 350 4103
+ 51563 51564
* 17 25678
* 476 25678
+ 51566 51567
= 51568 1
+ 51538 51564
+ 51541 51567
= 51571 51558
= 51567 1
+ 1679 1559
+ 17243 4899
= 51575 1
+ 19617 1559
+ 1425 4899
= 51578 19597
spec 46427 127 46428
refl 51577
law 51581
subst 51579 1559 1301 51580 51582
+ 1 4899
= 51575 51584
refl 51574
law 51586
subst 51585 1679 19617 46429 51587
subst 51576 51577 51539 51583 51588
* 476 8
+ 17243 1865
= 51590 51591
spec 38065 1 38066
spec 51592 127 51593
subst 51573 51574 51539 51589 51594
refl 51570
law 51596
subst 51572 51564 51539 51595 51597
+ 1 51567
= 51568 51599
= 51566 1
+ 59 3204
+ 69 2303
= 51603 42629
refl 51602
law 51605
subst 51604 59 64 26638 51606
spec 46016 1 46017
spec 72 127 51608
subst 51601 51602 51538 51607 51609
refl 51565
law 51611
subst 51600 51563 51538 51610 51612
subst 51569 51570 51540 51598 51613
* 23039 1
+ 70 1865
= 51615 51616
* 150 1
+ 391 59
= 51618 51619
all 51620
spec 80 5 5376
spec 51621 350 51622
spec 51617 4103 51623
subst 51537 51565 51540 51614 51624
subst 51537 51540 51530 51562 51625
* 14808 128
* 23039 14877
= 51628 51615
refl 51627
law 51630
subst 51629 128 4103 50980 51631
* 1 14877
= 51532 51633
spec 23424 5 23425
refl 51531
law 51636
subst 51634 888 14808 51635 51637
subst 51534 51627 51535 51632 51638
subst 51534 51535 51530 51626 51639
subst 51533 51531 51530 51640 51637
+ 19617 3204
+ 64 51642
+ 1301 51643
+ 1425 2303
+ 3383 51645
+ 4063 51646
= 51647 1
+ 1301 51642
+ 64 51649
+ 4063 51645
+ 3383 51651
= 51652 21208
= 51651 1
+ 1301 3204
+ 19617 51655
+ 4063 2303
+ 1425 51657
= 51658 19597
+ 4063 1
+ 1 4063
= 51660 51661
spec 15 1301 5376
spec 51662 3204 51663
refl 51656
law 51665
subst 51659 51655 51528 51664 51666
+ 4063 19597
+ 1425 51660
= 51668 51669
+ 25682 8
+ 25682 1
+ 5 51672
= 51671 51673
all 51674
spec 34 1301 5376
spec 51675 19617 51676
spec 51670 3204 51677
subst 51654 51656 51529 51667 51678
refl 51650
law 51680
subst 51653 51649 51529 51679 51681
+ 4063 21208
+ 3383 51660
= 51683 51684
spec 51675 64 51676
spec 51685 51642 51686
subst 51648 51650 51530 51682 51687
* 888 1
+ 3204 51689
+ 1301 51690
+ 4063 51518
= 51692 51660
= 51518 1
+ 64 19617
+ 3204 51695
+ 3383 1425
+ 2303 51697
= 51698 1
+ 3204 19617
+ 64 51700
+ 2303 1425
+ 3383 51702
= 51703 21208
spec 42630 19617 42631
refl 51701
law 51706
subst 51704 51700 51642 51705 51707
spec 51003 19617 51004
subst 51699 51701 51643 51708 51709
= 51518 42628
= 51517 1
* 14808 1
* 23039 5
= 51714 1
+ 59 1679
+ 69 17243
= 51717 1
+ 64 1679
+ 3383 17243
= 51720 21208
refl 51719
law 51722
subst 51721 1679 19617 46429 51723
= 51717 38035
refl 51716
law 51726
subst 51725 59 64 26638 51727
subst 51718 51719 51695 51724 51728
spec 51617 1 51623
subst 51715 51716 51695 51729 51730
= 51517 64
refl 51689
law 51733
subst 51732 888 14808 51635 51734
subst 51712 51713 51695 51731 51735
refl 51690
law 51737
subst 51711 51689 51695 51736 51738
subst 51694 51696 51643 51710 51739
refl 51691
law 51741
subst 51693 51690 51643 51740 51742
+ 1 51518
= 51519 51744
+ 1559 51690
refl 51746
law 51747
subst 51745 1559 1301 51580 51748
subst 51527 51691 51644 51743 51749
subst 51527 51644 51530 51688 51750
subst 51527 51530 51531 51641 51751
subst 51521 128 17 51526 51752
subst 51511 888 142 51516 51753
mp 51507 51508 51754
intro 51755
mp 51504 5376 51756
intro 51757
gen 51758
mp 131 5376 51759
intro 51760
dne 51761
mp 51500 5376 51762
intro 51763
gen 51764
mp 146 5376 51765
intro 51766
dne 51767
intro 51768
intro 51769
gen 51770
gen 51771
gen 51772
gen 51773
mp 173 51496 51774
intro 51775
= 19381 148
imp 51777 89
all 51778
imp 51779 89
+ 1562 1
= 51781 475
imp 51782 89
all 51783
imp 51784 89
+ 475 8
= 51786 148
spec 51783 8 5376
+ 1562 18
= 51789 4103
+ 25255 1
= 51789 51791
= 51789 1
+ 5 14289
+ 1 51794
+ 888 128
+ 25255 14877
= 1 51797
= 51797 1
+ 14808 4103
+ 23039 25678
= 51801 1
+ 1 14289
+ 5 51803
spec 32 14289 14755
+ 350 4103
+ 5 51806
+ 476 25678
+ 17 51808
= 51809 25
= 51808 1
+ 1 475
+ 5 1562
= 51813 8
spec 23424 127 23425
refl 51812
law 51816
subst 51814 475 14289 51815 51817
+ 304 8
+ 5 2406
= 51819 51820
all 51821
spec 34 350 5376
spec 51822 1 51823
spec 14851 127 51824
subst 51811 51812 51803 51818 51825
refl 51807
law 51827
subst 51810 51806 51803 51826 51828
spec 23471 4103 23472
subst 51802 51807 51804 51829 51830
subst 51802 51804 51795 51805 51831
+ 14808 128
+ 23039 14877
= 51834 23469
refl 51833
law 51836
subst 51835 128 4103 50980 51837
+ 1 14877
= 51797 51839
refl 51796
law 51841
subst 51840 888 14808 51635 51842
subst 51799 51833 51800 51838 51843
subst 51799 51800 51795 51832 51844
subst 51798 51796 51795 51845 51842
+ 14289 13
+ 142 476
+ 51848 6272
= 51849 1
+ 127 23395
+ 142 23454
= 51852 1
+ 127 14808
+ 1 51854
+ 142 23039
+ 5 51856
= 51857 8
+ 142 25
= 51859 51449
spec 14820 5 14821
spec 51860 350 51861
refl 51855
law 51863
subst 51858 51854 51794 51862 51864
spec 14786 14808 14822
subst 51853 51855 51795 51865 51866
+ 350 13
+ 127 51868
+ 476 6272
+ 142 51870
= 51871 143
= 51870 1
+ 1 888
+ 5 25255
= 51875 8
refl 51874
law 51877
subst 51876 888 14808 51635 51878
spec 14851 5 51824
subst 51873 51874 23395 51879 51880
refl 51869
law 51882
subst 51872 51868 23395 51881 51883
+ 51848 1
+ 142 1815
= 51885 51886
spec 14865 350 14866
spec 51887 13 51888
subst 51850 51869 51851 51884 51889
subst 51850 51851 51795 51867 51890
+ 14289 8
+ 51848 18
= 51893 51885
refl 51892
law 51895
subst 51894 8 13 23446 51896
+ 1 18
= 51789 51898
refl 51786
law 51900
subst 51899 475 14289 51815 51901
subst 51793 51892 51847 51897 51902
subst 51793 51847 51795 51891 51903
subst 51793 51795 51796 51846 51904
subst 51792 128 17 51526 51905
subst 51790 888 142 51516 51906
mp 51787 51788 51907
intro 51908
mp 51785 5376 51909
intro 51910
gen 51911
mp 131 5376 51912
intro 51913
dne 51914
mp 51780 5376 51915
intro 51916
gen 51917
mp 146 5376 51918
intro 51919
dne 51920
intro 51921
intro 51922
gen 51923
gen 51924
gen 51925
gen 51926
mp 160 51776 51927
intro 51928
= 14784 17
spec 36240 8 5376
+ 350 18
= 51932 1
= 51932 13
= 1 9953
subst 51935 14877 127 5376 43750
subst 3516 127 14877 51936 9316
+ 1 25678
= 1 9954
= 9954 1
+ 25730 5
= 51941 1
+ 5 14382
spec 32 142 14755
+ 17 888
= 51945 25
refl 14785
law 51947
subst 51946 143 14382 14842 51948
+ 25730 1
= 51950 14927
spec 6318 142 6319
spec 51951 1 51952
subst 51942 14785 51943 51949 51953
subst 51942 51943 51938 51944 51954
= 9954 13
spec 14840 5 14841
refl 14878
law 51958
subst 51956 14877 25678 51957 51959
subst 51940 51470 51938 51955 51960
subst 51939 14878 51938 51961 51959
+ 142 13
+ 350 6272
= 51964 1
+ 5 9953
= 51966 8
refl 51839
law 51968
subst 51967 14877 25678 51957 51969
spec 14852 1 14853
spec 14819 5 51971
subst 51965 51839 51938 51970 51972
= 51932 1740
refl 14784
law 51975
subst 51974 8 13 23446 51976
subst 51933 51963 51938 51973 51977
subst 51933 51938 14878 51962 51978
subst 51934 14877 127 51937 51979
subst 51933 128 17 51526 51980
mp 51930 51931 51981
intro 51982
mp 36242 5376 51983
intro 51984
gen 51985
mp 131 5376 51986
intro 51987
dne 51988
mp 1725 5376 51989
intro 51990
gen 51991
mp 131 5376 51992
intro 51993
dne 51994
intro 51995
intro 51996
gen 51997
gen 51998
gen 51999
mp 141 51929 52000
intro 52001
spec 121 0 5376
= 20809 1
subst 52004 5 1 5376 20813
mp 20026 52003 52005
intro 52006
intro 52007
gen 52008
gen 52009
mp 126 52002 52010
intro 52011
= 4175 208
spec 115 51 5376
= 1 6
subst 52015 208 663 30478 51279
subst 30459 663 208 52016 14900
mp 52013 52014 52017
intro 52018
gen 52019
mp 118 52012 52020
intro 52021
spec 110 1 5376
mp 3 52023 36082
intro 52024
gen 52025
mp 113 52022 52026
intro 52027
= 18508 1
spec 105 0 5376
mp 52029 52030 20032
intro 52031
gen 52032
mp 108 52028 52033
intro 52034
= 31611 0
spec 100 0 5376
mul0 1
law 52038
mp 52036 52037 52039
intro 52040
gen 52041
mp 103 52035 52042
intro 52043
spec 95 1 5376
mp 56 52045 25640
intro 52046
gen 52047
mp 98 52044 52048
intro 52049
spec 90 51 5376
mp 53 52051 46060
intro 52052
gen 52053
mp 93 52050 52054
intro 52055
* 69 208
* 17 236
= 52057 52058
imp 84 52059
all 52060
* 5 31611
= 31613 52062
ind 84
= 18425 70
= 1 18497
refl 31611
law 52067
subst 52066 31611 0 52039 52068
refl 18497
law 52070
subst 52065 0 31611 52069 52071
= 1 18425
subst 52073 18497 0 18511 52071
subst 7356 18497 52062 52072 52074
mul0 59
law 52076
subst 31607 0 52062 52075 52077
mp 52063 52064 52078
* 774 6
= 52080 1
+ 82 69
+ 3117 774
= 52083 1
+ 83 69
+ 48906 774
= 52086 1
+ 59 5
* 17 52088
+ 69 17
* 127 52090
= 52091 391
= 1 4451
mulS 5 1
law 52094
refl 236
law 52096
subst 52093 236 52088 52095 52097
refl 52089
law 52099
subst 52092 52088 236 52098 52100
= 1 52091
* 127 1955
+ 48906 391
= 52103 52104
spec 21329 59 21330
spec 52105 5 52106
subst 52102 52089 52085 52107 52100
subst 52087 52089 52058 52101 52108
= 52083 21316
refl 52082
law 52111
subst 52110 82 83 5376 52112
subst 52084 52085 52058 52109 52113
mulS 69 1
law 52115
subst 52081 52082 52058 52114 52116
intro 52117
gen 52118
mp 52061 52079 52119
gen 52120
gen 52121
mp 87 52056 52122
intro 52123
* 2505 5
= 52125 1
* 1 18
* 5 2505
= 52128 1
+ 1761 64
+ 3204 3383
= 52131 1
+ 70 64
+ 163 3383
= 52134 4402
spec 66 1 5376
spec 65 5 52136
refl 52133
law 52138
subst 52135 64 59 52137 52139
= 52131 21198
spec 65 17 52136
refl 52130
law 52143
subst 52141 1761 70 52142 52144
subst 52132 52133 77 52140 52145
* 5 128
+ 3204 59
= 52147 52148
spec 73 17 46052
spec 52149 5 52150
subst 52129 52130 77 52146 52151
* 2505 1
* 1 2505
= 52153 52154
spec 66 18 5376
spec 52155 1 52156
subst 52126 52127 77 52152 52157
gen 52158
gen 52159
gen 52160
mp 81 52124 52161
intro 52162
* 17 51081
+ 69 235
= 52164 52165
imp 72 52166
all 52167
* 5 18508
+ 59 18497
= 52169 52170
ind 72
* 17 20025
= 52173 1
= 69 1
+ 59 0
+ 69 0
= 52177 1955
refl 52176
law 52179
subst 52178 0 18497 52074 52180
= 1 52177
add0 59
law 52183
subst 52182 52176 59 52184 52180
subst 52175 52176 52170 52181 52185
= 52173 70
refl 52169
law 52188
subst 52187 18508 1 20032 52189
subst 52174 59 52170 52186 52190
mp 52171 52172 52191
* 127 51095
= 52193 1
* 17 9
* 127 20068
= 52196 1
+ 68 17
* 127 18
+ 52199 127
= 52200 1
+ 71 17
+ 774 163
+ 52203 127
= 52204 1
+ 70 17
+ 69 52206
+ 163 127
+ 774 52208
= 52209 2149
mulS 17 1
law 52211
subst 50803 235 52206 52212 50805
refl 52207
law 52214
subst 52210 52206 235 52213 52215
+ 52203 1
+ 774 4402
= 52217 52218
+ 18580 1
+ 2180 8
= 52220 52221
all 52222
spec 23 69 5376
spec 52223 70 52224
spec 52219 17 52225
subst 52205 52207 52165 52216 52226
= 52200 4103
refl 52198
law 52229
subst 52228 68 71 5376 52230
subst 52201 52202 52165 52227 52231
mulS 17 8
law 52233
subst 52197 52198 52165 52232 52234
= 52193 391
refl 52164
law 52237
subst 52236 51081 9 51098 52238
subst 52194 52195 52165 52235 52239
intro 52240
gen 52241
mp 52168 52192 52242
gen 52243
gen 52244
mp 75 52163 52245
intro 52246
= 236 49756
imp 65 52248
all 52249
= 31611 48
ind 65
= 18497 1
subst 16120 48 0 16118 16122
subst 52253 0 48 52254 52039
mp 52251 52252 52255
= 4451 1
= 52090 1
+ 64 5
= 1 43304
spec 62 1 5376
spec 61 5 52261
refl 49756
law 52263
subst 52260 49756 52259 52262 52264
= 52090 42
refl 52088
law 52267
subst 52266 59 64 5376 52268
subst 52258 52259 49756 52265 52269
subst 52257 52088 49756 52270 52095
intro 52271
gen 52272
mp 52250 52256 52273
gen 52274
mp 67 52247 52275
intro 52276
* 6 208
+ 236 208
= 52278 52279
imp 61 52280
all 52281
+ 31611 0
= 49874 52283
ind 61
= 49878 1
= 1 18498
add0 31611
law 52288
refl 52283
law 52290
subst 52287 52283 31611 52289 52291
subst 7356 31611 52283 52292 52069
subst 52286 0 52283 52293 49882
mp 52284 52285 52294
* 183 6
= 52296 1
+ 483 183
= 52298 1
+ 60 6
+ 69 5
+ 52301 183
= 52302 1
+ 60 5
s 52304
+ 52301 17
s 52306
= 52307 1
+ 52088 1
s 52309
+ 52090 5
s 52311
= 52312 1
+ 52088 208
+ 52090 6
= 52315 51303
refl 52314
law 52317
subst 52316 52088 236 52098 52318
= 1 52315
addS 52088 1
law 52321
subst 52320 52314 52310 52322 52318
subst 52313 52314 52279 52319 52323
= 52307 208
+ 52301 1
+ 1955 5
= 52326 52327
+ 858 1
+ 2149 5
= 52329 52330
all 52331
spec 29 59 5376
spec 52332 1 52333
spec 52328 5 52334
refl 52305
law 52336
subst 52325 52304 52309 52335 52337
subst 52308 52310 52279 52324 52338
addS 60 5
law 52340
subst 52303 52305 52279 52339 52341
= 52298 22589
subst 52343 58 60 5376 50000
subst 52299 52300 52279 52342 52344
mulS 6 1
law 52346
subst 52297 49998 52279 52345 52347
intro 52348
gen 52349
mp 52282 52295 52350
gen 52351
mp 63 52277 52352
intro 52353
* 51 208
= 52355 208
imp 56 52356
all 52357
* 51 0
= 52359 0
ind 56
mul0 51
law 52362
mp 52360 52361 52363
* 51 6
= 52365 1
+ 55 51
+ 289 51
= 52368 1
+ 55 0
s 52370
+ 289 0
s 52372
= 52373 1
subst 30471 55 1 5376 30473
= 52373 208
add0 55
law 52377
refl 52371
law 52379
subst 52376 52370 55 52378 52380
subst 52374 30448 208 52375 52381
addS 55 0
law 52383
subst 52369 52371 208 52382 52384
mulS 51 1
law 52386
subst 52366 52367 208 52385 52387
intro 52388
gen 52389
mp 52358 52364 52390
mp 57 52354 52391
intro 52392
= 46000 1
+ 31611 1
+ 18497 5
= 52396 1
= 52396 13
refl 52395
law 52399
subst 52398 31611 0 52039 52400
subst 52397 2 1 36082 52401
mulS 1 0
law 52403
subst 52394 52395 1 52402 52404
gen 52405
mp 54 52393 52406
intro 52407
* 0 208
= 52409 0
imp 49 52410
all 52411
* 0 0
= 52413 0
ind 49
mul0 0
law 52416
mp 52414 52415 52417
* 0 6
= 52419 1
+ 48 0
+ 16119 0
= 52422 1
add0 48
law 52424
subst 52423 48 0 5376 52425
mulS 0 1
law 52427
subst 52420 52421 0 52426 52428
intro 52429
gen 52430
mp 52412 52418 52431
mp 50 52408 52432
intro 52433
= 128 25
imp 52435 18578
= 143 8
imp 52437 28266
all 52438
spec 40 17 5376
spec 52439 5 52440
spec 52436 1 52441
= 150 1
spec 14 5 14899
subst 6263 13 8 52444 5376
subst 52443 42 8 52445 15053
mp 36 52442 52446
intro 52447
gen 52448
gen 52449
gen 52450
mp 47 52434 52451
intro 52452
+ 17 208
= 52454 51081
imp 52455 37
imp 38 52456
all 52457
= 20025 18508
imp 52459 119
ind 38
subst 52004 18508 1 20032 5376
subst 2195 20025 1 52462 51317
intro 52463
mp 52460 52461 52464
= 51346 9
inj 25 8
law 52467
+ 127 6
= 52469 1
subst 52470 51081 9 51098 5376
= 1 52469
addS 17 1
law 52473
refl 52454
law 52475
subst 52472 52454 51346 52474 52476
subst 51348 52454 9 52471 52477
mp 52466 52468 52478
mp 36 5376 52479
intro 52480
intro 52481
gen 52482
mp 52458 52465 52483
gen 52484
gen 52485
mp 41 52453 52486
intro 52487
+ 127 18
= 52489 1
subst 15045 15046 31 15057 15063
= 1 5357
+ 2505 1
= 52493 14909
spec 14880 5 14881
spec 52494 1 52495
subst 52492 19 20 52496 15062
subst 52490 19 31 52491 52497
gen 52498
gen 52499
gen 52500
mp 35 52488 52501
intro 52502
+ 17 13
+ 150 17
= 1 52505
spec 14880 1 14881
spec 6317 5 52507
refl 26
law 52509
subst 52506 26 52504 52508 52510
= 52489 128
refl 20
law 52513
subst 52512 8 13 23446 52514
subst 52490 52504 26 52511 52515
subst 15045 20 26 52516 52496
gen 52517
gen 52518
gen 52519
mp 30 52503 52520
intro 52521
+ 18 208
+ 17 51081
= 52523 52524
imp 21 52525
all 52526
+ 8 0
+ 5 18508
= 52528 52529
ind 21
+ 18 0
= 52532 1
= 18 25
subst 52534 1 18508 22653 33176
add0 8
law 52536
subst 52533 8 52529 52535 52537
mp 52530 52531 52538
+ 2505 6
= 52540 1
s 19
s 5357
= 52543 1
s 20
s 52489
= 52546 1
+ 17 9
+ 127 20068
= 52549 128
refl 52548
law 52551
subst 52550 9 51081 51101 52552
= 1 52549
addS 17 8
law 52555
subst 52554 52548 52545 52556 52552
subst 52547 52548 52524 52553 52557
= 52543 208
refl 52542
law 52560
subst 52559 19 20 5376 52561
subst 52544 52545 52524 52558 52562
addS 18 1
law 52564
subst 52541 52542 52524 52563 52565
intro 52566
gen 52567
mp 52527 52539 52568
gen 52569
gen 52570
mp 24 52522 52571
intro 52572
= 51081 48293
imp 14 52574
all 52575
= 18508 2
ind 14
= 1 37808
refl 2
law 52580
subst 52579 2 1 36082 52581
subst 20026 1 2 52582 20032
mp 52577 52578 52583
s 13
= 1 48296
spec 11 1 5376
spec 10 5 52587
subst 52586 48293 52585 52588 48325
= 20068 208
refl 9
law 52591
subst 52590 8 13 5376 52592
subst 51094 52585 48293 52589 52593
subst 51313 9 48293 52594 51098
intro 52595
gen 52596
mp 52576 52584 52597
gen 52598
mp 16 52573 52599
intro 52600
+ 6 208
s 51081
= 52602 52603
imp 10 52604
all 52605
+ 208 0
= 52607 30460
ind 10
+ 6 0
= 52610 1
subst 51260 1 18508 22653 51279
add0 208
law 52613
subst 52611 208 30460 52612 52614
mp 52608 52609 52615
+ 183 6
= 52617 1
s 7
s 48299
= 52620 1
s 9
= 20105 208
refl 52622
law 52624
subst 52623 9 51081 51101 52625
= 52620 208
refl 52619
law 52628
subst 52627 7 9 5376 52629
subst 52621 52622 52603 52626 52630
addS 6 1
law 52632
subst 52618 52619 52603 52631 52633
intro 52634
gen 52635
mp 52606 52616 52636
gen 52637
mp 12 52601 52638
intro 52639
+ 0 208
= 52641 208
imp 3 52642
all 52643
= 18507 0
ind 3
mp 52645 52646 15396
+ 0 6
= 52648 1
s 2
s 37808
= 52651 208
refl 52650
law 52653
subst 52652 2 1 5376 52654
addS 0 1
law 52656
subst 52649 52650 208 52655 52657
intro 52658
gen 52659
mp 52644 52647 52660
mp 4 52640 52661"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 12
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 11
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 6
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 4
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 5
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 10
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part26.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 12 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 11 result18
    (link Peanis.Theory.pa target part18.rest 6 result19
    (link Peanis.Theory.pa target part19.rest 4 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 5 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 10 result25
    (link Peanis.Theory.pa target part25.rest 1 result26 bodyOk)))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 + n6) = n1) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n3) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n3) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n6) = n1) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n3) = n7))))))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n3))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n3 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n4 = 0))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n1)) ∧ (∃ n7 : Nat, (((Nat.succ n1) + n7) = (n6 * n0)))))))))) → (∃ n6 : Nat, ((n4 + n6) = n5))))))))))) :=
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
