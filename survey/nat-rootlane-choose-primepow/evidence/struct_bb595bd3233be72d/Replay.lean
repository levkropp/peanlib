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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n7
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n8
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
s 5
+ 91 3
v n5
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 5
= 33 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 90 110
imp 111 7
imp 112 7
imp 42 113
imp 114 7
imp 115 7
all 116
imp 117 7
imp 118 7
all 119
imp 120 7
+ 33 3
= 122 11
imp 123 7
all 124
imp 125 7
imp 121 126
all 127
= 3 0
imp 129 7
v n10
= 44 131
imp 132 7
all 133
imp 134 7
v n11
* 11 136
s 137
+ 138 3
= 139 73
imp 140 7
all 141
imp 142 7
+ 78 137
= 13 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 143 149
imp 150 7
imp 66 151
imp 135 152
all 153
all 154
v n6
s 156
+ 157 3
s 67
* 159 11
s 160
= 158 161
imp 162 7
all 163
imp 164 7
* 3 161
+ 166 156
= 33 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 174 7
imp 155 175
imp 176 7
imp 177 7
imp 42 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
s 13
+ 187 3
= 188 93
imp 189 7
all 190
imp 191 7
= 33 0
imp 192 193
+ 93 3
= 195 13
imp 196 7
all 197
imp 198 7
+ 67 5
= 200 45
v n12
= 44 202
imp 203 7
all 204
imp 205 7
* 43 11
s 207
+ 208 3
= 209 73
imp 210 7
all 211
imp 212 7
+ 78 207
= 13 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 213 219
imp 220 7
imp 66 221
imp 206 222
all 223
all 224
+ 94 3
s 131
* 227 11
s 228
= 226 229
imp 230 7
all 231
imp 232 7
* 3 229
+ 234 93
= 33 235
imp 236 7
all 237
imp 238 7
imp 239 7
imp 233 240
imp 241 7
imp 242 7
imp 225 243
imp 244 7
imp 245 7
imp 42 246
imp 247 7
imp 248 7
all 249
imp 250 7
imp 251 7
all 252
imp 253 7
v n13
= 44 255
imp 256 7
all 257
imp 258 7
imp 259 222
all 260
all 261
s 136
* 263 11
s 264
= 188 265
imp 266 7
all 267
imp 268 7
* 3 265
+ 270 13
= 33 271
imp 272 7
all 273
imp 274 7
imp 275 7
imp 269 276
imp 277 7
imp 278 7
imp 262 279
imp 280 7
imp 281 7
imp 42 282
imp 283 7
imp 284 7
all 285
imp 286 7
imp 287 7
all 288
imp 289 7
= 44 67
imp 291 7
all 292
imp 293 7
imp 294 222
all 295
all 296
* 157 11
s 298
= 92 299
imp 300 7
all 301
imp 302 7
* 3 299
+ 304 5
= 33 305
imp 306 7
all 307
imp 308 7
imp 309 7
imp 303 310
imp 311 7
imp 312 7
imp 297 313
imp 314 7
imp 315 7
imp 42 316
imp 317 7
imp 318 7
all 319
imp 320 7
imp 321 7
all 322
imp 323 7
* 12 156
= 325 33
imp 326 7
imp 324 327
imp 328 7
imp 329 7
imp 290 330
imp 331 7
imp 332 7
imp 254 333
imp 334 7
imp 335 7
imp 201 336
imp 337 7
imp 338 7
all 339
imp 340 7
imp 341 7
all 342
imp 343 7
imp 344 7
all 345
imp 346 7
imp 347 7
all 348
imp 349 7
imp 199 350
imp 351 7
imp 194 352
imp 353 7
= 4 45
imp 355 7
all 356
imp 357 7
= 12 67
imp 359 7
all 360
imp 361 7
= 3 45
imp 19 363
imp 362 364
all 365
imp 366 7
imp 358 367
imp 368 7
+ 67 3
= 370 1
imp 371 7
all 372
imp 373 7
imp 374 193
= 5 0
imp 376 193
* 11 255
s 378
+ 379 3
= 380 73
imp 381 7
all 382
imp 383 7
+ 78 378
= 13 385
imp 386 7
all 387
imp 388 7
imp 389 7
imp 384 390
imp 391 7
imp 66 392
imp 294 393
all 394
all 395
imp 396 313
imp 397 7
imp 398 7
imp 42 399
imp 400 7
imp 401 7
all 402
imp 403 7
imp 404 7
all 405
imp 406 7
* 3 11
= 408 13
imp 409 7
imp 407 410
imp 411 7
imp 412 7
all 413
imp 414 7
= 4 67
imp 416 7
all 417
imp 418 7
imp 376 7
* 67 3
= 421 11
imp 422 7
all 423
imp 424 7
imp 425 7
imp 420 426
imp 419 427
imp 428 7
imp 415 429
imp 430 7
imp 431 7
imp 377 432
imp 433 7
imp 434 7
imp 375 435
imp 436 7
imp 437 7
all 438
imp 439 7
imp 369 440
imp 369 7
= 11 0
imp 442 443
imp 444 7
imp 441 445
imp 446 7
imp 374 443
= 93 0
imp 449 443
imp 49 393
all 451
all 452
imp 453 110
imp 454 7
imp 455 7
imp 42 456
imp 457 7
imp 458 7
all 459
imp 460 7
imp 461 7
all 462
imp 463 7
= 408 156
imp 465 7
imp 464 466
imp 467 7
imp 468 7
all 469
imp 470 7
imp 449 7
imp 472 426
imp 419 473
imp 474 7
imp 471 475
imp 476 7
imp 477 7
imp 450 478
imp 479 7
imp 480 7
imp 448 481
imp 482 7
imp 483 7
all 484
imp 485 7
imp 369 486
imp 442 129
imp 488 7
imp 487 489
imp 490 7
+ 11 3
= 492 93
imp 491 493
imp 447 494
imp 354 495
imp 186 496
all 497
all 498
all 499
all 500
imp 130 501
imp 128 502
imp 26 503
all 504
all 505
all 506"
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
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 7 17
imp 253 89
all 254
imp 255 89
imp 215 256
all 257
all 258
s 142
+ 260 1
v n5
s 262
= 261 263
imp 264 89
all 265
imp 266 89
* 260 5
+ 268 127
= 269 262
* 260 1
+ 271 17
= 272 262
imp 273 219
imp 270 274
imp 267 275
all 276
all 277
all 278
all 279
all 280
all 281
s 127
= 184 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 17
= 289 142
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
= 7 283
imp 297 89
all 298
imp 299 89
+ 288 5
= 301 142
imp 302 89
all 303
imp 304 89
imp 305 89
imp 300 306
imp 307 89
imp 308 119
imp 296 309
all 310
all 311
all 312
all 313
* 183 127
s 315
= 7 316
imp 317 89
all 318
imp 319 89
* 1 316
+ 321 5
= 142 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 320 327
imp 328 89
* 316 1
+ 330 5
= 331 142
imp 332 89
all 333
imp 334 89
imp 335 89
imp 320 336
imp 337 89
imp 329 338
all 339
all 340
all 341
all 342
* 283 142
s 344
= 184 345
imp 346 89
all 347
imp 348 89
* 1 345
+ 350 17
= 262 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 349 356
imp 357 89
= 7 345
imp 359 89
all 360
imp 361 89
+ 350 5
= 262 363
imp 364 89
all 365
imp 366 89
imp 367 89
imp 362 368
imp 369 89
imp 370 119
imp 358 371
all 372
all 373
all 374
all 375
all 376
s 51
+ 378 1
* 51 5
s 380
= 379 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 51
= 17 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
= 184 0
imp 395 89
all 396
imp 397 89
v n6
* 5 399
s 400
+ 401 1
s 183
* 403 127
s 404
= 402 405
imp 406 89
all 407
imp 408 89
* 1 405
+ 410 400
= 142 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 409 416
imp 417 89
imp 329 418
imp 398 419
all 420
all 421
+ 283 1
= 423 381
imp 424 89
all 425
imp 426 89
+ 386 127
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 435 89
imp 422 436
imp 437 89
imp 438 89
imp 394 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 1 51
imp 447 448
all 449
all 450
= 246 6
imp 452 89
all 453
imp 454 89
all 455
= 301 17
imp 457 89
all 458
imp 459 89
imp 460 89
imp 300 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
imp 338 329
all 469
all 470
all 471
all 472
imp 329 89
all 474
imp 475 89
all 476
all 477
all 478
s 399
= 184 480
imp 481 89
all 482
imp 483 89
v n7
* 5 485
s 486
+ 487 1
= 488 405
imp 489 89
all 490
imp 491 89
+ 410 486
= 142 493
imp 494 89
all 495
imp 496 89
imp 497 89
imp 492 498
imp 499 89
imp 329 500
imp 484 501
all 502
all 503
s 260
* 505 5
s 506
= 423 507
imp 508 89
all 509
imp 510 89
* 1 507
+ 512 127
= 17 513
imp 514 89
all 515
imp 516 89
imp 517 89
imp 511 518
imp 519 89
imp 520 89
imp 504 521
imp 522 89
imp 523 89
imp 394 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 529 89
all 530
imp 531 89
= 184 485
imp 533 89
all 534
imp 535 89
v n8
* 5 537
s 538
+ 539 1
= 540 405
imp 541 89
all 542
imp 543 89
+ 410 538
= 142 545
imp 546 89
all 547
imp 548 89
imp 549 89
imp 544 550
imp 551 89
imp 329 552
imp 536 553
all 554
all 555
* 263 5
s 557
= 423 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
imp 571 89
imp 556 572
imp 573 89
imp 574 89
imp 394 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
* 1 127
= 5 584
imp 585 89
imp 583 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 532 591
all 592
all 593
all 594
= 246 17
imp 596 89
all 597
imp 598 89
= 246 69
imp 600 89
all 601
imp 602 89
imp 250 603
imp 599 604
all 605
all 606
= 184 399
imp 608 89
all 609
imp 610 89
imp 611 501
all 612
all 613
s 268
= 423 615
imp 616 89
all 617
imp 618 89
* 1 615
+ 620 127
= 17 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 619 626
imp 627 89
imp 628 89
imp 614 629
imp 630 89
imp 631 89
imp 394 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 640 250
all 641
all 642
imp 250 643
all 644
= 0 0
imp 201 646
+ 142 127
= 648 262
v n10
= 184 650
imp 651 89
all 652
imp 653 89
* 183 5
s 655
+ 656 1
= 657 405
imp 658 89
all 659
imp 660 89
+ 410 655
= 142 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
imp 329 669
imp 654 670
all 671
all 672
+ 263 1
s 537
* 675 5
s 676
= 674 677
imp 678 89
all 679
imp 680 89
* 1 677
+ 682 262
= 17 683
imp 684 89
all 685
imp 686 89
imp 687 89
imp 681 688
imp 689 89
imp 690 89
imp 673 691
imp 692 89
imp 693 89
imp 394 694
imp 695 89
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
v n9
= 184 703
imp 704 89
all 705
imp 706 89
imp 707 670
all 708
all 709
s 485
* 711 5
s 712
= 261 713
imp 714 89
all 715
imp 716 89
* 1 713
+ 718 142
= 17 719
imp 720 89
all 721
imp 722 89
imp 723 89
imp 717 724
imp 725 89
imp 726 89
imp 710 727
imp 728 89
imp 729 89
imp 394 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
= 184 537
imp 739 89
all 740
imp 741 89
imp 742 670
all 743
all 744
* 480 5
s 746
= 423 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 127
= 17 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 760 89
imp 745 761
imp 762 89
imp 763 89
imp 394 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
* 59 0
= 773 17
imp 774 89
imp 772 775
imp 776 89
imp 777 89
imp 738 778
imp 779 89
imp 780 89
imp 702 781
imp 782 89
imp 783 89
imp 649 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 219 798
imp 799 89
imp 647 800
imp 801 89
imp 201 802
all 803
all 804
imp 398 670
all 806
all 807
imp 394 89
imp 808 809
imp 810 89
imp 811 89
imp 394 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
* 127 1
= 821 17
imp 822 89
all 823
imp 824 89
= 821 69
imp 826 89
all 827
imp 828 89
imp 825 829
all 830
all 831
all 832
imp 188 123
all 834
all 835
= 25 69
imp 837 89
all 838
imp 839 89
imp 250 840
all 841
all 842
= 8 127
imp 844 89
all 845
imp 846 89
= 59 17
imp 848 89
all 849
imp 850 89
imp 847 851
imp 250 852
all 853
imp 136 89
imp 854 855
imp 856 89
imp 857 89
imp 250 858
imp 859 89
imp 860 89
all 861
imp 862 89
all 863
all 864
* 5 5
* 5 866
s 867
= 58 868
imp 869 89
all 870
imp 871 89
imp 250 872
all 873
* 127 17
* 875 59
* 163 70
= 876 877
all 878
all 879
all 880
all 881
= 246 142
imp 883 89
all 884
imp 885 89
= 8 142
imp 887 89
all 888
imp 889 89
= 59 262
imp 891 89
all 892
imp 893 89
imp 890 894
imp 250 895
all 896
= 25 127
imp 898 89
all 899
imp 900 89
* 183 262
s 902
* 903 5
* 283 262
s 905
* 906 1
s 907
= 904 908
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
imp 256 915
imp 901 916
imp 897 917
imp 886 918
all 919
all 920
all 921
all 922
s 70
* 5 924
+ 925 1
* 17 926
s 927
s 69
* 929 924
= 928 930
all 931
all 932
all 933
= 59 127
imp 935 89
all 936
imp 937 89
imp 219 938
imp 250 939
all 940
= 7 127
imp 942 89
all 943
imp 944 89
* 6 142
s 946
* 947 1
* 345 17
s 949
= 948 950
imp 951 89
all 952
imp 953 89
imp 945 954
all 955
imp 956 89
all 957
imp 958 89
imp 941 959
imp 599 960
all 961
all 962
s 288
+ 875 5
* 964 965
+ 17 966
* 1 965
+ 968 17
* 969 283
+ 970 5
= 967 971
all 972
all 973
all 974
all 975
* 345 1
= 977 5
imp 978 89
all 979
imp 980 89
+ 262 5
= 982 351
imp 983 89
all 984
imp 985 89
imp 986 89
imp 349 987
imp 988 89
imp 981 989
imp 358 990
all 991
all 992
all 993
all 994
all 995
= 246 127
imp 997 89
all 998
imp 999 89
= 59 142
imp 1001 89
all 1002
imp 1003 89
imp 847 1004
imp 250 1005
all 1006
= 5 351
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 349 1012
imp 1013 89
= 184 262
imp 1015 89
all 1016
imp 1017 89
* 183 399
s 1019
= 7 1020
imp 1021 89
all 1022
imp 1023 89
* 1 1020
+ 1025 5
= 485 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
= 127 1026
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1024 1038
imp 1039 89
imp 1033 1040
imp 1018 1041
all 1042
all 1043
imp 1044 89
imp 1014 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 847 1050
imp 1007 1051
imp 1000 1052
all 1053
all 1054
all 1055
all 1056
imp 329 890
all 1058
all 1059
all 1060
all 1061
= 143 5
imp 1063 89
all 1064
imp 1065 89
* 183 142
s 1067
= 7 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 5
= 127 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
imp 1033 1081
imp 1018 1082
all 1083
all 1084
imp 1085 89
all 1086
imp 1087 89
imp 1066 1088
imp 854 1089
imp 250 1090
all 1091
all 1092
all 1093
all 1094
* 183 485
s 1096
= 7 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 5
= 537 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
imp 1110 329
imp 611 1111
all 1112
all 1113
imp 1114 89
imp 628 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
all 1123
all 1124
all 1125
all 1126
* 183 537
s 1128
= 7 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 5
= 703 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 1033
imp 1018 1143
all 1144
all 1145
= 184 127
imp 1147 89
all 1148
imp 1149 89
= 262 1074
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1072 1155
imp 1156 89
imp 1157 1033
imp 1150 1158
imp 1146 1159
all 1160
all 1161
all 1162
all 1163
all 1164
all 1165
all 1166
imp 611 670
all 1168
all 1169
imp 1170 629
imp 1171 89
imp 1172 89
imp 394 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 484 670
all 1182
all 1183
* 260 127
s 1185
+ 1186 1
= 1187 507
imp 1188 89
all 1189
imp 1190 89
+ 512 1185
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
imp 1199 89
imp 1184 1200
imp 1201 89
imp 1202 89
imp 394 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1181 1211
all 1212
all 1213
imp 1181 89
all 1215
imp 1216 89
all 1217
+ 262 127
= 1219 399
v n11
= 184 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 670
all 1226
all 1227
s 703
* 1229 5
s 1230
= 674 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 262
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
imp 1244 89
imp 1228 1245
imp 1246 89
imp 1247 89
imp 394 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 261 677
imp 1257 89
all 1258
imp 1259 89
+ 682 142
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 89
imp 673 1269
imp 1270 89
imp 1271 89
imp 394 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
* 59 142
= 1281 17
+ 711 1
= 1283 399
imp 1284 89
all 1285
imp 1286 89
= 142 0
imp 1287 1288
+ 399 1
= 1290 485
imp 1291 89
all 1292
imp 1293 89
+ 703 127
= 1295 650
v n15
= 184 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 670
all 1302
all 1303
v n13
s 1305
* 1306 5
s 1307
= 674 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 262
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 89
imp 1304 1322
imp 1323 89
imp 1324 89
imp 394 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
v n14
= 184 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 670
all 1339
all 1340
v n12
s 1342
* 1343 5
s 1344
= 261 1345
imp 1346 89
all 1347
imp 1348 89
* 1 1345
+ 1350 142
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1349 1356
imp 1357 89
imp 1358 89
imp 1341 1359
imp 1360 89
imp 1361 89
imp 394 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
* 59 537
= 1371 17
imp 1372 89
imp 772 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 1378 89
imp 1333 1379
imp 1380 89
imp 1381 89
imp 1296 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1294 1396
imp 1397 89
imp 1289 1398
imp 1399 89
imp 1282 1400
imp 772 1401
imp 1280 1402
imp 1256 1403
imp 1220 1404
all 1405
all 1406
all 1407
all 1408
all 1409
all 1410
all 1411
= 7 0
imp 1413 89
all 1414
imp 1415 89
= 51 0
imp 1416 1417
+ 0 127
= 1419 142
= 674 713
imp 1421 89
all 1422
imp 1423 89
+ 718 262
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
imp 1432 89
imp 710 1433
imp 1434 89
imp 1435 89
imp 394 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 261 381
imp 1445 89
all 1446
imp 1447 89
+ 386 142
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 808 1457
imp 1458 89
imp 1459 89
imp 394 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
* 59 51
= 1469 17
imp 1470 89
imp 772 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
imp 1476 89
imp 1444 1477
imp 1478 89
imp 1479 89
imp 1420 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 112 1494
imp 1495 89
imp 1418 1496
imp 1497 89
all 1498
imp 201 89
imp 1500 219
all 1501
all 1502
imp 808 436
imp 1504 89
imp 1505 89
imp 394 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 448
all 1515
imp 1184 521
imp 1517 89
imp 1518 89
imp 394 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 536 670
all 1528
all 1529
imp 1530 572
imp 1531 89
imp 1532 89
imp 394 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
* 183 1
= 5 1542
imp 1543 89
imp 1541 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1527 1549
all 1550
all 1551
= 261 558
imp 1553 89
all 1554
imp 1555 89
+ 563 142
= 17 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 1564 89
imp 1530 1565
imp 1566 89
imp 1567 89
imp 394 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1541 119
imp 1576 1577
all 1578
all 1579
all 1580
imp 772 1282
imp 1280 1582
imp 1256 1583
imp 1220 1584
imp 1400 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
+ 283 17
= 1594 142
= 674 142
imp 1596 89
all 1597
imp 1598 89
= 5 0
imp 1599 1600
= 143 262
imp 1602 89
all 1603
imp 1604 89
+ 485 127
= 1606 537
= 184 1305
imp 1608 89
all 1609
imp 1610 89
imp 1611 670
all 1612
all 1613
s 1221
* 1615 5
s 1616
= 674 1617
imp 1618 89
all 1619
imp 1620 89
* 1 1617
+ 1622 262
= 17 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1621 1628
imp 1629 89
imp 1630 89
imp 1614 1631
imp 1632 89
imp 1633 89
imp 394 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 184 1342
imp 1643 89
all 1644
imp 1645 89
imp 1646 670
all 1647
all 1648
s 650
* 1650 5
s 1651
= 261 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 142
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1649 1666
imp 1667 89
imp 1668 89
imp 394 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
* 59 262
= 1678 17
imp 1679 89
imp 772 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
imp 1685 89
imp 1642 1686
imp 1687 89
imp 1688 89
imp 1607 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1605 1703
imp 1704 89
imp 1601 1705
imp 1706 89
= 674 260
imp 1708 89
all 1709
imp 1710 89
imp 1711 206
= 261 262
imp 1713 89
all 1714
imp 1715 89
+ 711 127
= 1717 537
= 184 1343
imp 1719 89
all 1720
imp 1721 89
imp 1722 670
all 1723
all 1724
s 1650
* 1726 5
s 1727
= 261 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 142
= 17 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
imp 1741 89
imp 1725 1742
imp 1743 89
imp 1744 89
imp 394 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1282 89
imp 772 1754
imp 1755 89
imp 1756 89
imp 1753 1757
imp 1758 89
imp 1759 89
imp 1642 1760
imp 1761 89
imp 1762 89
imp 1718 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1716 1777
imp 1778 89
imp 1712 1779
imp 1780 89
s 263
+ 1782 1
= 1783 260
imp 1784 89
all 1785
imp 1786 89
imp 1787 231
= 1717 675
= 184 1306
imp 1790 89
all 1791
imp 1792 89
imp 1793 670
all 1794
all 1795
s 1615
* 1797 5
s 1798
= 674 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 262
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1796 1813
imp 1814 89
imp 1815 89
imp 394 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
+ 262 142
* 59 1825
= 1826 17
imp 1827 89
imp 772 1828
imp 1829 89
imp 1830 89
imp 1753 1831
imp 1832 89
imp 1833 89
imp 1824 1834
imp 1835 89
imp 1836 89
imp 1789 1837
imp 1838 89
imp 1839 89
all 1840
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
imp 267 1851
imp 1852 89
imp 1788 1853
imp 1854 89
imp 1781 1855
imp 1707 1856
imp 1595 1857
all 1858
all 1859
all 1860
all 1861
all 1862
imp 1181 250
all 1864
all 1865
= 423 17
imp 1867 89
all 1868
imp 1869 89
imp 1870 206
imp 1280 1757
imp 1872 89
imp 1873 89
imp 1256 1874
imp 1875 89
imp 1876 89
imp 1220 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 901 1891
imp 1892 89
imp 1871 1893
imp 1894 89
imp 1895 206
imp 1870 1896
all 1897
all 1898
all 1899
= 261 127
imp 1901 89
all 1902
imp 1903 89
imp 1904 1600
= 128 142
imp 1906 89
all 1907
imp 1908 89
+ 399 127
= 1910 485
= 674 1652
imp 1912 89
all 1913
imp 1914 89
+ 1657 262
= 17 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1915 1921
imp 1922 89
imp 1923 89
imp 1649 1924
imp 1925 89
imp 1926 89
imp 394 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
= 261 1231
imp 1936 89
all 1937
imp 1938 89
+ 1236 142
= 17 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
imp 1947 89
imp 1228 1948
imp 1949 89
imp 1950 89
imp 394 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 1683
imp 1960 89
imp 1961 89
imp 1935 1962
imp 1963 89
imp 1964 89
imp 1911 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1909 1979
imp 1980 89
imp 1905 1981
imp 1982 89
imp 1904 206
imp 1959 1757
imp 1985 89
imp 1986 89
imp 1935 1987
imp 1988 89
imp 1989 89
imp 1911 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1909 2004
imp 2005 89
imp 1984 2006
imp 2007 89
imp 2008 119
imp 1983 2009
all 2010
all 2011
all 2012
all 2013
imp 195 1417
= 648 142
imp 738 1474
imp 2017 89
imp 2018 89
imp 1444 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 107 2036
imp 2037 89
imp 2015 2038
imp 2039 89
all 2040
= 261 283
imp 2042 89
all 2043
imp 2044 89
imp 2045 206
= 423 142
imp 2047 89
all 2048
imp 2049 89
+ 480 127
= 2051 485
= 184 1615
imp 2053 89
all 2054
imp 2055 89
imp 2056 670
all 2057
all 2058
s 1229
* 2060 5
s 2061
= 261 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 142
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 89
imp 2059 2076
imp 2077 89
imp 2078 89
imp 394 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 1757
imp 2088 89
imp 2089 89
imp 1935 2090
imp 2091 89
imp 2092 89
imp 2052 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2050 2107
imp 2108 89
imp 2046 2109
imp 2110 89
+ 505 1
= 2112 283
imp 2113 89
all 2114
imp 2115 89
imp 2116 231
= 423 260
imp 2118 89
all 2119
imp 2120 89
= 2051 711
= 674 1728
imp 2123 89
all 2124
imp 2125 89
+ 1733 262
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2134 89
imp 1725 2135
imp 2136 89
imp 2137 89
imp 394 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2087 1831
imp 2147 89
imp 2148 89
imp 2146 2149
imp 2150 89
imp 2151 89
imp 2122 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2121 2166
imp 2167 89
imp 2117 2168
imp 2169 89
imp 2111 2170
imp 1983 2171
all 2172
all 2173
all 2174
all 2175
imp 1895 89
all 2177
imp 2178 89
all 2179
all 2180
* 5 262
s 2182
+ 2183 1
= 2184 405
imp 2185 89
all 2186
imp 2187 89
+ 410 2182
= 142 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2188 2194
imp 2195 89
imp 329 2196
imp 398 2197
all 2198
all 2199
imp 2200 809
imp 2201 89
imp 2202 89
imp 394 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
all 2211
s 161
+ 2213 1
= 2214 163
imp 2215 89
all 2216
imp 2217 89
imp 123 2218
imp 599 2219
imp 1904 2220
all 2221
all 2222
all 2223
all 2224
* 127 262
s 2226
+ 2227 1
= 2228 507
imp 2229 89
all 2230
imp 2231 89
+ 512 2226
= 17 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2232 2238
imp 2239 89
imp 2240 89
imp 504 2241
imp 2242 89
imp 2243 89
imp 394 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 640 2252
all 2253
all 2254
all 2255
= 143 51
imp 2257 89
all 2258
imp 2259 89
imp 2260 1600
= 17 0
imp 2262 1600
* 5 703
s 2264
+ 2265 1
= 2266 405
imp 2267 89
all 2268
imp 2269 89
+ 410 2264
= 142 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 329 2278
imp 536 2279
all 2280
all 2281
imp 2282 572
imp 2283 89
imp 2284 89
imp 394 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
= 64 127
imp 2294 89
imp 2293 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
= 379 142
imp 2301 89
all 2302
imp 2303 89
imp 2262 89
* 142 1
= 2306 5
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2304 2312
imp 2313 89
imp 2300 2314
imp 2315 89
imp 2316 89
imp 2263 2317
imp 2318 89
imp 2319 89
imp 2261 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
all 2328
all 2329
= 379 17
imp 2331 89
all 2332
imp 2333 89
imp 448 89
= 1 17
imp 2335 2336
imp 938 2337
all 2338
imp 2339 89
imp 2334 2340
imp 2341 89
= 128 51
imp 2343 89
all 2344
imp 2345 89
imp 2346 1600
= 127 0
imp 2348 1600
= 64 142
imp 2350 89
imp 583 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
= 379 127
imp 2357 89
all 2358
imp 2359 89
imp 2348 89
= 821 5
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2361 2366
imp 2360 2367
imp 2368 89
imp 2356 2369
imp 2370 89
imp 2371 89
imp 2349 2372
imp 2373 89
imp 2374 89
imp 2347 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2342 2380
imp 2342 89
imp 2382 206
imp 2383 89
imp 2381 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
all 2389
all 2390
imp 640 89
all 2392
imp 2393 89
all 2394
all 2395
= 70 5
imp 2397 89
all 2398
imp 2399 89
imp 2400 2365
imp 825 2401
all 2402
all 2403
all 2404
imp 556 1565
imp 2406 89
imp 2407 89
imp 394 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 583 119
imp 2416 2417
all 2418
all 2419
all 2420
all 2421
imp 611 2279
all 2423
all 2424
imp 2425 629
imp 2426 89
imp 2427 89
imp 394 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
+ 537 399
= 184 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 2279
all 2442
all 2443
* 262 127
s 2445
+ 2446 1
+ 399 142
s 2448
* 2449 5
s 2450
= 2447 2451
imp 2452 89
all 2453
imp 2454 89
* 1 2451
+ 2456 2445
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
imp 2464 89
imp 2444 2465
imp 2466 89
imp 2467 89
imp 394 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2436 2476
all 2477
all 2478
imp 640 2479
all 2480
all 2481
all 2482
imp 742 2279
all 2484
all 2485
= 261 747
imp 2487 89
all 2488
imp 2489 89
+ 752 142
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2498 89
imp 2486 2499
imp 2500 89
imp 2501 89
imp 394 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2293 2400
imp 2510 2511
imp 147 2512
all 2513
all 2514
all 2515
all 2516
all 2517
* 875 1
= 2519 163
imp 2520 89
all 2521
imp 2522 89
imp 2523 2400
imp 2305 2524
all 2525
all 2526
all 2527
= 379 262
imp 2529 89
all 2530
imp 2531 89
* 5 650
s 2533
+ 2534 1
= 2535 405
imp 2536 89
all 2537
imp 2538 89
+ 410 2533
= 142 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2539 2545
imp 2546 89
imp 329 2547
imp 536 2548
all 2549
all 2550
imp 2551 572
imp 2552 89
imp 2553 89
imp 394 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 2294
all 2563
* 262 1
= 2565 5
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 707 2548
all 2571
all 2572
= 423 713
imp 2574 89
all 2575
imp 2576 89
+ 718 127
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 2573 2586
imp 2587 89
imp 2588 89
imp 394 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 1004
all 2598
= 143 17
imp 2600 89
all 2601
imp 2602 89
imp 2599 2603
imp 2603 2599
imp 2605 89
imp 2604 2606
imp 2607 89
imp 2570 2608
imp 2564 2609
imp 2305 2610
imp 2532 2611
all 2612
all 2613
all 2614
all 2615
all 2616
+ 262 1
= 2618 51
imp 2619 89
all 2620
imp 2621 89
imp 2622 2262
imp 2348 2262
imp 742 2548
all 2625
all 2626
imp 2627 761
imp 2628 89
imp 2629 89
imp 394 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
* 1 17
= 2639 142
imp 2640 89
imp 2638 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
= 2565 17
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2361 2651
imp 2532 2652
imp 2653 89
imp 2646 2654
imp 2655 89
imp 2656 89
imp 2624 2657
imp 2658 89
imp 2659 89
imp 2623 2660
imp 2661 89
imp 2293 2294
imp 2662 2663
all 2664
all 2665
all 2666
all 2667
all 2668
all 2663
imp 2322 2670
all 2671
all 2672
all 2673
all 2674
imp 2322 2313
all 2676
all 2677
all 2678
all 2679
imp 2293 1004
all 2681
imp 2322 2682
all 2683
all 2684
all 2685
all 2686
imp 646 1600
= 64 0
imp 2689 89
imp 583 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 646 89
imp 2696 2366
imp 2360 2697
imp 2698 89
imp 2695 2699
imp 2700 89
imp 2701 89
imp 2688 2702
imp 2703 89
imp 2704 89
imp 2347 2705
imp 2706 89
imp 2707 1600
all 2708
all 2709
all 2710
imp 2322 2261
all 2712
all 2713
all 2714
all 2715
= 1290 51
imp 2717 89
all 2718
imp 2719 89
imp 2720 2348
imp 1288 2348
* 5 1221
s 2723
+ 2724 1
= 2725 405
imp 2726 89
all 2727
imp 2728 89
+ 410 2723
= 142 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2729 2735
imp 2736 89
imp 329 2737
imp 707 2738
all 2739
all 2740
imp 2741 2586
imp 2742 89
imp 2743 89
imp 394 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 584 262
imp 2753 89
imp 2752 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
= 379 399
imp 2760 89
all 2761
imp 2762 89
imp 1288 89
* 399 1
= 2765 127
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2763 2771
imp 2772 89
imp 2759 2773
imp 2774 89
imp 2775 89
imp 2722 2776
imp 2777 89
imp 2778 89
imp 2721 2779
imp 2780 89
imp 2720 1600
imp 1288 1600
imp 536 2738
all 2784
all 2785
imp 2786 572
imp 2787 89
imp 2788 89
imp 394 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 64 262
imp 2798 89
imp 2797 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
= 2765 5
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2764 2809
imp 2763 2810
imp 2811 89
imp 2804 2812
imp 2813 89
imp 2814 89
imp 2783 2815
imp 2816 89
imp 2817 89
imp 2782 2818
imp 2819 89
= 127 5
imp 2820 2821
imp 2781 2822
all 2823
all 2824
all 2825
all 2826
all 2827
all 2828
imp 2820 89
all 2830
imp 2831 89
imp 2832 2336
all 2833
imp 2322 2834
all 2835
all 2836
all 2837
all 2838
imp 231 89
all 2840
imp 2841 89
imp 2842 206
all 2843
imp 851 851
imp 102 2845
all 2846
imp 2847 89
imp 92 2848
imp 2849 89
imp 2850 89
imp 102 2851
imp 2852 89
all 2853
+ 69 1
= 2855 127
imp 2856 89
imp 945 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 250 2865
all 2866
all 2867
= 1 127
imp 2262 2869
+ 821 5
= 2871 142
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 945 2876
imp 2877 89
imp 1000 2878
imp 2879 89
imp 2870 2880
imp 2881 89
imp 2859 2882
all 2883
all 2884
all 2885
all 2886
imp 1600 2336
+ 70 5
= 2889 127
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 256 2894
imp 2895 89
imp 599 2896
imp 2897 89
imp 2888 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
all 2903
all 2904
imp 938 851
imp 1004 2906
all 2907
imp 2908 89
imp 851 2909
imp 2910 89
imp 2911 89
imp 938 2912
imp 2913 89
imp 1004 851
imp 938 2915
all 2916
imp 2917 89
imp 938 2918
imp 2919 89
imp 2920 89
imp 851 2921
imp 2922 89
imp 2914 2923
all 2924
all 2925
all 2926
= 821 18
imp 2928 89
all 2929
imp 2930 89
imp 2931 2365
imp 825 2932
all 2933
all 2934
all 2935
imp 2931 825
imp 2365 2937
all 2938
all 2939
all 2940
+ 17 163
+ 0 821
= 2942 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 2400
all 2951
all 2952
* 262 5
+ 142 2954
+ 127 2565
= 2955 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
+ 127 2954
+ 17 2565
= 2964 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
= 2955 2965
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2972 2979
imp 2963 2980
all 2981
all 2982
all 2983
all 2984
* 142 5
+ 127 2986
+ 17 2306
= 2987 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
+ 17 2986
+ 127 2306
= 2996 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2995 3004
all 3005
all 3006
all 3007
= 2306 127
imp 3009 89
all 3010
imp 3011 89
imp 2995 2972
imp 3012 3013
all 3014
all 3015
all 3016
all 3017
imp 2400 2950
all 3019
all 3020
imp 894 851
imp 1004 3022
all 3023
imp 3024 89
imp 1004 3025
imp 3026 89
imp 3027 89
imp 938 3028
imp 3029 89
imp 938 3022
all 3031
imp 3032 89
imp 1004 3033
imp 3034 89
imp 3035 89
imp 851 3036
imp 3037 89
imp 3030 3038
imp 2963 3039
all 3040
all 3041
all 3042
all 3043
= 7 142
imp 3045 89
all 3046
imp 3047 89
+ 875 1
= 3049 142
imp 3050 89
imp 3048 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 1000 3056
imp 3057 89
imp 2263 3058
imp 3059 89
imp 2859 3060
all 3061
all 3062
all 3063
all 3064
imp 1600 206
imp 599 2862
imp 3067 89
imp 3066 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
all 3073
all 3074
= 423 262
imp 3076 89
all 3077
imp 3078 89
* 142 127
+ 3080 17
= 3081 262
imp 3082 89
imp 3079 3083
imp 3084 89
= 7 262
imp 3086 89
all 3087
imp 3088 89
+ 2986 1
= 3090 262
imp 3091 89
imp 3089 3092
imp 3093 89
= 17 1
imp 3095 89
imp 2821 3096
imp 3097 89
imp 3094 3098
imp 3085 3099
all 3100
all 3101
all 3102
all 3103
all 3104
all 3105
imp 2882 2859
imp 3060 3107
imp 1000 3108
all 3109
all 3110
all 3111
all 3112
imp 2882 2856
imp 3060 3114
all 3115
all 3116
all 3117
all 3118
+ 142 821
= 2942 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2900 3127
all 3128
all 3129
all 3130
= 5 17
imp 2348 3132
= 184 142
imp 3134 89
all 3135
imp 3136 89
+ 2306 17
= 3138 127
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 886 3145
imp 3146 89
imp 3133 3147
imp 3148 89
imp 894 2915
all 3150
imp 3151 89
imp 938 3152
imp 3153 89
imp 3154 89
imp 1004 3155
imp 3156 89
imp 3038 3157
imp 3149 3158
all 3159
all 3160
all 3161
all 3162
imp 2914 89
all 3164
imp 3165 89
imp 901 3166
all 3167
all 3168
all 3169
all 3166
all 3171
imp 2400 2523
all 3173
all 3174
all 3175
= 821 262
imp 3177 89
all 3178
imp 3179 89
= 821 142
imp 3181 89
all 3182
imp 3183 89
= 59 399
imp 3185 89
all 3186
imp 3187 89
imp 894 1004
imp 3188 3189
all 3190
imp 3191 89
imp 3184 3192
imp 3193 89
imp 3194 89
imp 3180 3195
imp 3196 89
* 17 262
= 59 3198
imp 3199 89
all 3200
imp 3201 89
* 17 142
= 59 3203
imp 3204 89
all 3205
imp 3206 89
* 17 127
= 59 3208
imp 3209 89
all 3210
imp 3211 89
imp 3207 3212
imp 3202 3213
imp 3197 3214
all 3215
all 3216
all 3217
all 3218
all 3219
imp 119 2400
all 3221
all 3222
imp 851 448
imp 938 3224
all 3225
= 55 17
imp 3227 89
all 3228
imp 3229 89
= 59 51
imp 3231 89
all 3232
imp 3233 89
imp 851 3234
imp 938 3235
all 3236
imp 3237 89
imp 97 3238
imp 3239 89
imp 3240 89
imp 3230 3241
imp 3242 89
imp 3226 3243
all 3244
all 3245
imp 938 448
imp 851 3247
all 3248
= 59 875
imp 3250 89
all 3251
imp 3252 89
imp 3253 938
imp 938 3253
imp 3255 89
imp 3254 3256
imp 3257 89
imp 3249 3258
all 3259
all 3260
all 3261
imp 1004 448
imp 851 3263
all 3264
imp 3253 851
imp 851 3253
imp 3267 89
imp 3266 3268
imp 3269 89
imp 3265 3270
all 3271
all 3272
all 3273
imp 2335 2869
imp 1004 3275
all 3276
imp 3277 89
imp 2360 3278
imp 3279 89
imp 825 89
imp 829 89
imp 2366 3282
imp 3281 3283
imp 3280 3284
all 3285
all 3286
all 3287
= 379 485
imp 3289 89
all 3290
imp 3291 89
= 59 537
imp 3293 89
all 3294
imp 3295 89
= 1 485
imp 2335 3297
imp 3296 3298
all 3299
imp 3300 89
imp 3292 3301
imp 3302 89
= 262 0
imp 3304 89
+ 485 1
= 3306 51
imp 3307 89
all 3308
imp 3309 89
imp 3310 2348
imp 3304 2348
* 5 1342
s 3313
+ 3314 1
= 3315 405
imp 3316 89
all 3317
imp 3318 89
+ 410 3313
= 142 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 329 3327
imp 707 3328
all 3329
all 3330
imp 3331 2586
imp 3332 89
imp 3333 89
imp 394 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
= 2639 399
imp 3343 89
imp 3342 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
* 485 1
= 3350 17
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3305 3355
imp 3292 3356
imp 3357 89
imp 3349 3358
imp 3359 89
imp 3360 89
imp 3312 3361
imp 3362 89
imp 3363 89
imp 3311 3364
imp 3365 89
imp 3310 2262
imp 1288 2262
imp 742 3328
all 3369
all 3370
imp 3371 761
imp 3372 89
imp 3373 89
imp 394 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 2799
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
= 3350 5
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 2764 3392
imp 3292 3393
imp 3394 89
imp 3387 3395
imp 3396 89
imp 3397 89
imp 3368 3398
imp 3399 89
imp 3400 89
imp 3367 3401
imp 3402 89
+ 127 17
= 3404 0
imp 3310 3405
* 262 142
= 3407 0
imp 3408 3405
+ 703 537
= 184 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 3328
all 3415
all 3416
+ 485 399
s 3418
* 3419 5
s 3420
= 423 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 127
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
imp 3434 89
imp 3417 3435
imp 3436 89
imp 3437 89
imp 394 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
* 1 69
* 399 262
= 3447 3448
imp 3449 89
imp 3446 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3408 89
= 3350 69
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3456 3461
imp 3292 3462
imp 3463 89
imp 3455 3464
imp 3465 89
imp 3466 89
imp 3409 3467
imp 3468 89
imp 3469 89
imp 3406 3470
imp 3471 89
imp 3403 3472
imp 3366 3473
imp 2764 3474
imp 3305 3475
imp 3303 3476
all 3477
all 3478
all 3479
all 3480
all 3481
all 3482
all 3483
imp 1600 89
imp 3408 2348
= 64 3448
imp 3487 89
imp 3342 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3456 3392
imp 3292 3494
imp 3495 89
imp 3493 3496
imp 3497 89
imp 3498 89
imp 3486 3499
imp 3500 89
imp 3501 89
imp 3311 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3304 2262
= 64 399
imp 3509 89
imp 3382 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3305 3392
imp 3292 3516
imp 3517 89
imp 3515 3518
imp 3519 89
imp 3520 89
imp 3508 3521
imp 3522 89
imp 3523 89
imp 3367 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3310 1600
imp 536 3328
all 3531
all 3532
imp 3533 572
imp 3534 89
imp 3535 89
imp 394 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 2799
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 3395
imp 3550 89
imp 3551 89
imp 2783 3552
imp 3553 89
imp 3554 89
imp 3530 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
= 17 8
imp 3560 3561
imp 3529 3562
imp 3507 3563
all 3564
all 3565
all 3566
imp 207 3567
imp 3485 3568
imp 3280 3569
all 3570
all 3571
all 3572
= 59 485
imp 3574 89
all 3575
imp 3576 89
= 1 399
imp 2335 3578
imp 3577 3579
all 3580
imp 3581 89
imp 2763 3582
imp 3583 89
imp 3584 3507
imp 3584 89
imp 3586 2262
imp 3587 89
imp 3585 3588
imp 3589 89
imp 3584 3529
imp 3586 1600
imp 3592 89
imp 3591 3593
imp 3594 89
imp 3584 3560
imp 3586 206
imp 3597 89
imp 3596 3598
imp 3599 89
imp 3600 3561
imp 3595 3601
imp 3590 3602
all 3603
all 3604
all 3605
imp 207 3606
imp 3485 3607
all 3608
all 3609
all 3610
imp 1895 250
imp 901 3612
all 3613
all 3614
all 3615
imp 2116 206
imp 2146 2090
imp 3618 89
imp 3619 89
imp 2122 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 2121 3634
imp 3635 89
imp 3617 3636
imp 3637 89
* 283 5
* 1 183
= 3639 3640
imp 3638 3641
imp 1983 3642
all 3643
all 3644
all 3645
all 3646
imp 207 123
imp 2400 3648
all 3649
all 3650
= 48 5
imp 3652 89
all 3653
imp 3654 89
imp 3655 206
all 3656
imp 851 119
imp 2400 3658
all 3659
all 3660
imp 3234 448
all 3662
imp 206 1600
= 52 5
imp 3665 89
imp 583 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 821 51
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 207 3676
imp 2360 3677
imp 3678 89
imp 3671 3679
imp 3680 89
imp 3681 89
imp 3664 3682
imp 3683 89
imp 3684 89
imp 2347 3685
imp 3686 89
imp 640 3687
imp 2360 3688
all 3689
all 3690
all 3691
imp 2622 1600
imp 2562 2295
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 2305 2570
imp 2532 3699
imp 3700 89
imp 3698 3701
imp 3702 89
imp 3703 89
imp 2263 3704
imp 3705 89
imp 3706 89
imp 3693 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 2336
imp 2416 3713
all 3714
all 3715
imp 2334 3716
all 3717
all 3718
imp 2386 2380
imp 2342 3720
all 3721
all 3722
all 3723
= 1 142
imp 2335 3725
imp 894 3726
all 3727
imp 3728 89
imp 2304 3729
imp 3730 89
imp 3731 3712
imp 3731 89
imp 3733 206
imp 3734 89
imp 3732 3735
imp 3736 89
imp 3737 2336
imp 2416 3738
all 3739
all 3740
imp 2342 3741
all 3742
all 3743
+ 399 262
s 3745
+ 3746 1
= 3747 262
imp 3748 89
all 3749
imp 3750 89
imp 3751 2348
= 2618 3745
imp 3753 89
all 3754
imp 3755 89
+ 537 127
= 3757 3410
+ 1334 1305
= 184 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 670
all 3764
all 3765
+ 1342 1221
s 3767
* 3768 5
s 3769
= 674 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 262
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
imp 3783 89
imp 3766 3784
imp 3785 89
imp 3786 89
imp 394 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
= 261 1617
imp 3796 89
all 3797
imp 3798 89
+ 1622 142
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
imp 3807 89
imp 1614 3808
imp 3809 89
imp 3810 89
imp 394 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
* 59 485
= 3820 17
imp 3821 89
imp 772 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 89
imp 3795 3828
imp 3829 89
imp 3830 89
imp 3758 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3756 3845
imp 3846 89
imp 3752 3847
imp 3848 89
+ 650 703
= 184 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 670
all 3855
all 3856
+ 537 485
s 3858
* 3859 5
s 3860
= 423 3861
imp 3862 89
all 3863
imp 3864 89
* 1 3861
+ 3866 127
= 17 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3865 3872
imp 3873 89
imp 3874 89
imp 3857 3875
imp 3876 89
imp 3877 89
imp 394 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
* 875 5
= 3887 1
imp 3886 3888
imp 738 3889
imp 702 3890
imp 3849 3891
all 3892
all 3893
all 3894
all 3895
all 3896
all 3897
imp 2400 89
imp 2325 206
all 3900
imp 3899 3901
all 3902
all 3903
= 25 51
imp 3905 89
all 3906
imp 3907 89
imp 3908 3901
all 3909
all 3910
imp 1417 1600
= 64 51
imp 3913 89
imp 583 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 1417 89
imp 3920 2366
imp 2360 3921
imp 3922 89
imp 3919 3923
imp 3924 89
imp 3925 89
imp 3912 3926
imp 3927 89
imp 3928 89
imp 2347 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 206
all 3935
all 3936
imp 2342 3934
imp 3938 2384
imp 3939 89
imp 3940 206
all 3941
all 3942
imp 2260 2262
imp 1600 2262
imp 2486 761
imp 3946 89
imp 3947 89
imp 394 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
= 64 17
imp 3957 89
imp 3956 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3485 2311
imp 2304 3964
imp 3965 89
imp 3963 3966
imp 3967 89
imp 3968 89
imp 3945 3969
imp 3970 89
imp 3971 89
imp 3944 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3280 3977
imp 3280 89
imp 3979 1600
imp 3980 89
imp 3978 3981
imp 3982 89
imp 3983 89
imp 1514 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 206
all 3990
all 3991
imp 772 3984
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
all 4000
all 4001
imp 2638 2351
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 2361 2570
imp 2532 4008
imp 4009 89
imp 4007 4010
imp 4011 89
imp 4012 89
imp 2624 4013
imp 4014 89
imp 4015 89
imp 2623 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 2562 2351
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 4010
imp 4027 89
imp 4028 89
imp 2349 4029
imp 4030 89
imp 4031 89
imp 3693 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 119
imp 4021 4038
all 4039
all 4040
all 4041
all 4042
imp 3956 2799
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 2764 2311
imp 2304 4049
imp 4050 89
imp 4048 4051
imp 4052 89
imp 4053 89
imp 3368 4054
imp 4055 89
imp 4056 89
imp 3944 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 3280 4062
imp 4063 3981
imp 4064 89
imp 2293 2799
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 4051
imp 4071 89
imp 4072 89
imp 2783 4073
imp 4074 89
imp 4075 89
imp 2261 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 3280 4081
imp 3979 206
imp 4083 89
imp 4082 4084
imp 4085 89
imp 4086 119
imp 4065 4087
all 4088
all 4089
all 4090
all 4091
imp 710 2586
imp 4093 89
imp 4094 89
imp 394 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 2622 2348
imp 1600 2348
imp 2597 3958
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 3485 2570
imp 2532 4111
imp 4112 89
imp 4110 4113
imp 4114 89
imp 4115 89
imp 4105 4116
imp 4117 89
imp 4118 89
imp 4104 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 3731 4124
imp 3733 2262
imp 4126 89
imp 4125 4127
imp 4128 89
imp 4129 89
imp 4103 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 2638 3958
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 4113
imp 4141 89
imp 4142 89
imp 3945 4143
imp 4144 89
imp 4145 89
imp 2623 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 3731 4151
imp 3733 1600
imp 4153 89
imp 4152 4154
imp 4155 89
imp 4156 89
imp 4103 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 119
imp 4135 4163
all 4164
all 4165
all 4166
all 4167
= 423 677
imp 4169 89
all 4170
imp 4171 89
+ 682 127
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 89
imp 673 4181
imp 4182 89
imp 4183 89
imp 394 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
= 1 262
imp 2335 4193
imp 3188 4194
all 4195
imp 4196 89
imp 2532 4197
imp 4198 89
imp 2720 1288
imp 1600 1288
imp 654 2738
all 4202
all 4203
imp 4204 4181
imp 4205 89
imp 4206 89
imp 394 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 3958
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 3485 2809
imp 2763 4221
imp 4222 89
imp 4220 4223
imp 4224 89
imp 4225 89
imp 4201 4226
imp 4227 89
imp 4228 89
imp 4200 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4199 4234
imp 4199 89
imp 4236 2348
imp 4237 89
imp 4235 4238
imp 4239 89
imp 4240 89
imp 4192 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
= 184 1650
imp 4247 89
all 4248
imp 4249 89
imp 4250 670
all 4251
all 4252
s 675
* 4254 5
s 4255
= 423 4256
imp 4257 89
all 4258
imp 4259 89
* 1 4256
+ 4261 127
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4260 4267
imp 4268 89
imp 4269 89
imp 4253 4270
imp 4271 89
imp 4272 89
imp 394 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 2752 3958
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 4223
imp 4287 89
imp 4288 89
imp 4105 4289
imp 4290 89
imp 4291 89
imp 2721 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4199 4297
imp 4236 2262
imp 4299 89
imp 4298 4300
imp 4301 89
imp 4302 89
imp 4281 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
= 263 0
imp 4309 1600
= 64 480
imp 4311 89
imp 2562 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4309 89
imp 4318 2570
imp 2532 4319
imp 4320 89
imp 4317 4321
imp 4322 89
imp 4323 89
imp 4310 4324
imp 4325 89
imp 4326 89
imp 3693 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 3731 4332
imp 4333 3735
imp 4334 89
= 5 25
imp 4335 4336
imp 4308 4337
imp 4246 4338
all 4339
all 4340
all 4341
all 4342
all 4343
imp 851 89
imp 2386 206
all 4346
imp 4345 4347
all 4348
all 4349
= 3081 0
imp 4351 1600
+ 3407 127
= 64 4353
imp 4354 89
imp 2562 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4351 89
imp 4361 2570
imp 2532 4362
imp 4363 89
imp 4360 4364
imp 4365 89
imp 4366 89
imp 4352 4367
imp 4368 89
imp 4369 89
imp 3693 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 3731 4375
imp 4376 3735
imp 4377 89
imp 4378 206
all 4379
imp 945 4380
imp 250 4381
all 4382
all 4383
all 4384
* 650 703
+ 4386 537
= 184 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 670
all 4392
all 4393
* 537 485
+ 4395 399
s 4396
* 4397 5
s 4398
= 423 4399
imp 4400 89
all 4401
imp 4402 89
* 1 4399
+ 4404 127
= 17 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4403 4410
imp 4411 89
imp 4412 89
imp 4394 4413
imp 4414 89
imp 4415 89
imp 394 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 3342 3958
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 3485 3392
imp 3292 4430
imp 4431 89
imp 4429 4432
imp 4433 89
imp 4434 89
imp 4105 4435
imp 4436 89
imp 4437 89
imp 3311 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 3584 4443
imp 4444 3588
imp 4445 89
imp 4446 89
imp 4424 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
= 184 4386
imp 4453 89
all 4454
imp 4455 89
imp 4456 670
all 4457
all 4458
s 4395
* 4460 5
s 4461
= 423 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 127
= 17 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
imp 4475 89
imp 4459 4476
imp 4477 89
imp 4478 89
imp 394 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 3382 3958
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 4432
imp 4493 89
imp 4494 89
imp 3945 4495
imp 4496 89
imp 4497 89
imp 3367 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 3584 4503
imp 4504 3593
imp 4505 89
imp 4506 89
imp 4487 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 119
imp 4452 4513
all 4514
all 4515
imp 945 4516
all 4517
all 4518
all 4519
imp 611 2548
all 4521
all 4522
imp 4523 629
imp 4524 89
imp 4525 89
imp 394 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
= 150 0
imp 2720 4535
* 1 142
= 4537 0
imp 4538 4535
+ 703 485
= 184 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 2738
all 4545
all 4546
+ 485 262
s 4548
* 4549 5
s 4550
= 423 4551
imp 4552 89
all 4553
imp 4554 89
* 1 4551
+ 4556 127
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4555 4562
imp 4563 89
imp 4564 89
imp 4547 4565
imp 4566 89
imp 4567 89
imp 394 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 584 2182
imp 4577 89
imp 4576 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4538 89
imp 4584 2770
imp 2763 4585
imp 4586 89
imp 4583 4587
imp 4588 89
imp 4589 89
imp 4539 4590
imp 4591 89
imp 4592 89
imp 4536 4593
imp 4594 89
imp 4534 4595
imp 2781 4596
imp 2764 4597
imp 2763 4598
all 4599
all 4600
all 4601
all 4602
all 4603
all 4604
= 674 747
imp 4606 89
all 4607
imp 4608 89
+ 752 262
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 2627 4618
imp 4619 89
imp 4620 89
imp 394 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
= 2226 0
imp 4630 2262
* 142 399
= 64 4632
imp 4633 89
imp 3382 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4630 89
imp 4640 3392
imp 3292 4641
imp 4642 89
imp 4639 4643
imp 4644 89
imp 4645 89
imp 4631 4646
imp 4647 89
imp 4648 89
imp 3367 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 3304 1600
imp 3544 3510
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 3518
imp 4661 89
imp 4662 89
imp 4655 4663
imp 4664 89
imp 4665 89
imp 3530 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
+ 1 127
= 5 4672
imp 4671 4673
imp 4654 4674
imp 4629 4675
all 4676
all 4677
all 4678
imp 3485 4679
imp 2360 4680
all 4681
all 4682
all 4683
= 184 51
imp 4685 89
all 4686
imp 4687 89
imp 4688 2197
all 4689
all 4690
* 378 5
s 4692
= 423 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 127
= 17 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
imp 4706 89
imp 4691 4707
imp 4708 89
imp 4709 89
imp 394 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
all 4718
= 3080 0
imp 4720 2262
= 64 3407
imp 4722 89
imp 2638 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4720 89
imp 4729 2570
imp 2532 4730
imp 4731 89
imp 4728 4732
imp 4733 89
imp 4734 89
imp 4721 4735
imp 4736 89
imp 4737 89
imp 2623 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
+ 1 51
= 5 4744
imp 4037 4745
imp 4743 4746
all 4747
all 4748
imp 207 4749
imp 2334 4750
all 4751
all 4752
* 650 1229
= 184 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 670
all 4759
all 4760
* 537 711
s 4762
* 4763 5
s 4764
= 423 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 127
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
imp 4761 4779
imp 4780 89
imp 4781 89
imp 394 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 3310 1288
imp 654 3328
all 4792
all 4793
imp 4794 4181
imp 4795 89
imp 4796 89
imp 394 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 3958
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 4432
imp 4811 89
imp 4812 89
imp 4201 4813
imp 4814 89
imp 4815 89
imp 4791 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 3584 4821
imp 3586 2348
imp 4823 89
imp 4822 4824
imp 4825 89
imp 4826 89
imp 4790 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4487 4447
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
= 260 0
imp 4838 1600
= 64 263
imp 4840 89
imp 2797 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4838 89
imp 4847 2809
imp 2763 4848
imp 4849 89
imp 4846 4850
imp 4851 89
imp 4852 89
imp 4839 4853
imp 4854 89
imp 4855 89
imp 2782 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4199 4861
imp 4236 206
imp 4863 89
imp 4862 4864
imp 4865 89
+ 8 51
= 17 4867
imp 4866 4868
imp 4837 4869
imp 4832 4870
all 4871
all 4872
all 4873
imp 2342 4874
all 4875
all 4876
= 379 5
imp 4878 89
all 4879
imp 4880 89
= 1 5
imp 2335 4882
imp 851 4883
all 4884
imp 4885 89
imp 4881 4886
imp 4887 89
* 703 537
= 184 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 670
all 4894
all 4895
* 485 399
s 4897
* 4898 5
s 4899
= 423 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 127
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
imp 4913 89
imp 4896 4914
imp 4915 89
imp 4916 89
imp 394 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 4303
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 2720 2262
imp 742 2738
all 4932
all 4933
imp 4934 761
imp 4935 89
imp 4936 89
imp 394 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 3958
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 4223
imp 4951 89
imp 4952 89
imp 3945 4953
imp 4954 89
imp 4955 89
imp 4931 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4199 4961
imp 4236 1600
imp 4963 89
imp 4962 4964
imp 4965 89
imp 4966 89
imp 772 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
= 5 42
imp 4972 4973
imp 4930 4974
all 4975
all 4976
all 4977
imp 4888 4978
all 4979
imp 2262 206
+ 163 1
= 4982 17
imp 4983 89
imp 3048 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 1000 4989
imp 4990 89
imp 4981 4991
imp 4992 89
imp 4103 4447
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 772 4507
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 4973
imp 4998 5004
all 5005
all 5006
imp 4993 5007
imp 3280 5008
all 5009
all 5010
all 5011
all 2857
imp 5013 89
imp 3070 5014
all 5015
all 5016
all 5017
s 148
+ 5019 1
= 5020 150
imp 5021 89
all 5022
imp 5023 89
imp 123 5024
imp 1904 5025
all 5026
all 5027
all 5028
all 5029
* 17 6
= 423 5031
imp 5032 89
all 5033
imp 5034 89
imp 3070 5035
imp 599 5036
all 5037
all 5038
all 5039
= 4982 142
imp 5041 89
all 5042
imp 5043 89
imp 219 5044
imp 5044 219
imp 5046 89
imp 5045 5047
imp 5048 89
imp 3060 5049
imp 1000 5050
all 5051
all 5052
all 5053
all 5054
= 162 127
imp 5056 89
all 5057
imp 5058 89
* 142 183
= 423 5060
imp 5061 89
all 5062
imp 5063 89
imp 2348 206
= 3090 127
imp 5066 89
imp 3089 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 886 5072
imp 5073 89
imp 5065 5074
imp 5075 89
imp 5076 4882
imp 5064 5077
imp 5059 5078
imp 886 5079
all 5080
all 5081
all 5082
all 5083
* 127 6
= 183 5085
imp 5086 5077
imp 886 5087
all 5088
all 5089
all 5090
all 5091
= 184 711
imp 5093 89
all 5094
imp 5095 89
imp 5096 553
all 5097
all 5098
* 1782 5
s 5100
= 423 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 127
= 17 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
imp 5114 89
imp 5099 5115
imp 5116 89
imp 5117 89
imp 394 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
* 5 127
= 1 5127
imp 5126 5128
imp 2416 5129
all 5130
all 5131
all 5132
all 5133
s 163
+ 5135 1
= 5136 69
imp 5137 89
all 5138
imp 5139 89
imp 5140 1870
all 5141
all 5142
all 5143
= 246 485
imp 5145 89
all 5146
imp 5147 89
= 399 0
imp 5149 2262
= 7 537
imp 5151 89
all 5152
imp 5153 89
* 485 127
+ 5155 1
= 5156 262
imp 5157 89
imp 5154 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5148 5163
imp 5164 89
imp 5150 5165
imp 5166 89
imp 5149 1600
* 485 17
+ 5169 1
= 5170 142
imp 5171 89
imp 5154 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5148 5177
imp 5178 89
imp 5168 5179
imp 5180 89
imp 5149 206
* 485 5
+ 5183 1
= 5184 399
imp 5185 89
imp 5154 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5148 5191
imp 5192 89
imp 5182 5193
imp 5194 89
* 399 208
= 263 5196
= 1 18
imp 5197 5198
imp 5195 5199
imp 5181 5200
imp 5167 5201
imp 649 5202
imp 5148 5203
all 5204
all 5205
all 5206
all 5207
all 5208
all 5209
all 5210
* 5 1305
s 5212
+ 5213 1
= 5214 405
imp 5215 89
all 5216
imp 5217 89
+ 410 5212
= 142 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 329 5226
imp 1646 5227
all 5228
all 5229
+ 1229 1
= 5231 1652
imp 5232 89
all 5233
imp 5234 89
+ 1657 703
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 5230 5244
imp 5245 89
imp 5246 89
imp 394 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
= 263 399
= 423 1231
imp 5257 89
all 5258
imp 5259 89
+ 1236 127
= 17 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5260 5266
imp 5267 89
imp 5268 89
imp 1228 5269
imp 5270 89
imp 5271 89
imp 394 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
= 379 650
imp 5281 89
all 5282
imp 5283 89
= 59 1221
imp 5285 89
all 5286
imp 5287 89
= 1 650
imp 2335 5289
imp 5288 5290
all 5291
imp 5292 89
imp 5284 5293
imp 5294 89
+ 1221 1
= 5296 51
imp 5297 89
all 5298
imp 5299 89
imp 5300 1288
v n16
* 5 5302
s 5303
+ 5304 1
= 5305 405
imp 5306 89
all 5307
imp 5308 89
+ 410 5303
= 142 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5309 5315
imp 5316 89
imp 329 5317
imp 654 5318
all 5319
all 5320
imp 5321 4181
imp 5322 89
imp 5323 89
imp 394 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 3958
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
= 379 1221
imp 5338 89
all 5339
imp 5340 89
* 1221 1
= 5342 5
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 3485 5347
imp 5341 5348
imp 5349 89
imp 5337 5350
imp 5351 89
imp 5352 89
imp 4201 5353
imp 5354 89
imp 5355 89
imp 5301 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5295 5361
imp 5295 89
imp 5363 2348
imp 5364 89
imp 5362 5365
imp 5366 89
imp 5367 89
imp 5280 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5300 2348
imp 707 5318
all 5375
all 5376
imp 5377 2586
imp 5378 89
imp 5379 89
imp 394 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 3958
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 5350
imp 5394 89
imp 5395 89
imp 4105 5396
imp 5397 89
imp 5398 89
imp 5374 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5295 5404
imp 5363 2262
imp 5406 89
imp 5405 5407
imp 5408 89
imp 5409 89
imp 4192 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5300 2262
imp 742 5318
all 5417
all 5418
imp 5419 761
imp 5420 89
imp 5421 89
imp 394 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 3958
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 5350
imp 5436 89
imp 5437 89
imp 3945 5438
imp 5439 89
imp 5440 89
imp 5416 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5295 5446
imp 5363 1600
imp 5448 89
imp 5447 5449
imp 5450 89
imp 5451 89
imp 4103 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 3561
imp 5415 5458
imp 5373 5459
imp 649 5460
imp 5256 5461
imp 5255 5462
all 5463
all 5464
all 5465
all 5466
all 5467
all 5468
all 5469
all 5470
imp 4888 5471
all 5472
imp 2486 4618
imp 5474 89
imp 5475 89
imp 394 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
= 6 17
+ 537 1
= 5486 51
imp 5487 89
all 5488
imp 5489 89
imp 5490 1600
imp 536 5227
all 5492
all 5493
imp 5494 572
imp 5495 89
imp 5496 89
imp 394 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 2295
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
= 379 537
imp 5511 89
all 5512
imp 5513 89
* 537 1
= 5515 5
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 2305 5520
imp 5514 5521
imp 5522 89
imp 5510 5523
imp 5524 89
imp 5525 89
imp 2263 5526
imp 5527 89
imp 5528 89
imp 5491 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 3303 5534
imp 3303 89
imp 5536 206
imp 5537 89
imp 5535 5538
imp 5539 89
imp 5540 206
imp 1983 5541
all 5542
all 5543
imp 219 5544
imp 5485 5545
imp 5484 5546
imp 4199 5547
all 5548
all 5549
all 5550
all 5551
all 5552
= 142 208
imp 5554 89
all 5555
hyp
spec 251 127 5557
+ 480 1
= 5559 677
imp 5560 89
all 5561
imp 5562 89
+ 682 399
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 89
imp 4204 5572
imp 5573 89
imp 5574 89
imp 394 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 1225 3328
all 5584
all 5585
imp 5586 5269
imp 5587 89
imp 5588 89
imp 394 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 250
imp 611 5227
all 5599
all 5600
imp 5601 629
imp 5602 89
imp 5603 89
imp 394 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 250
all 5613
spec 644 399 5557
= 246 378
imp 5616 89
all 5617
imp 5618 89
imp 4881 250
imp 5619 5620
imp 123 250
imp 599 5622
all 5623
spec 140 51 5557
spec 5624 378 5625
spec 5621 399 5626
spec 117 51 5557
mp 5619 5627 5628
mp 3292 5557 5557
intro 5630
intro 5631
mp 3302 5557 5632
intro 5633
dne 5634
mp 3292 5629 5635
mp 5148 5615 5636
spec 5614 262 5637
spec 5598 127 5638
mp 5583 5639 5557
mp 886 5558 5640
= 18 399
= 399 208
imp 5643 89
all 5644
spec 213 262 5557
mp 3305 5646 5557
= 3404 485
= 261 17
imp 5649 89
all 5650
imp 5651 89
imp 5652 206
= 25 142
imp 5654 89
all 5655
imp 5656 89
= 1219 485
imp 1935 1874
imp 5659 89
imp 5660 89
imp 5658 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5657 5675
imp 5676 89
imp 5653 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
spec 2180 5 5557
spec 5682 1 5683
= 648 537
= 59 1342
imp 5686 89
all 5687
imp 5688 89
= 1 1221
imp 2335 5690
imp 5689 5691
all 5692
imp 5693 89
imp 5341 5694
imp 5695 89
+ 1342 1
= 5697 51
imp 5698 89
all 5699
imp 5700 89
imp 5701 1600
v n17
* 5 5703
s 5704
+ 5705 1
= 5706 405
imp 5707 89
all 5708
imp 5709 89
+ 410 5704
= 142 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 5710 5716
imp 5717 89
imp 329 5718
imp 536 5719
all 5720
all 5721
imp 5722 572
imp 5723 89
imp 5724 89
imp 394 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 2295
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
= 379 1342
imp 5739 89
all 5740
imp 5741 89
* 1342 1
= 5743 5
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 2305 5748
imp 5742 5749
imp 5750 89
imp 5738 5751
imp 5752 89
imp 5753 89
imp 2263 5754
imp 5755 89
imp 5756 89
imp 5702 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5696 5762
imp 5696 89
imp 5764 206
imp 5765 89
imp 5763 5766
imp 5767 89
imp 5768 89
all 5769
spec 2390 1 5557
spec 2389 703 5771
= 1825 703
= 59 1305
imp 5774 89
all 5775
imp 5776 89
= 1 1342
imp 2335 5778
imp 5777 5779
all 5780
imp 5781 89
imp 5742 5782
imp 5783 89
+ 1305 1
= 5785 51
imp 5786 89
all 5787
imp 5788 89
imp 5789 1600
= 703 0
imp 5791 1600
v n18
* 5 5793
s 5794
+ 5795 1
= 5796 405
imp 5797 89
all 5798
imp 5799 89
+ 410 5794
= 142 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5800 5806
imp 5807 89
imp 329 5808
imp 536 5809
all 5810
all 5811
imp 5812 572
imp 5813 89
imp 5814 89
imp 394 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
= 64 650
imp 5824 89
imp 5823 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
= 379 1305
imp 5831 89
all 5832
imp 5833 89
imp 5791 89
* 1305 1
= 5836 5
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5834 5842
imp 5843 89
imp 5830 5844
imp 5845 89
imp 5846 89
imp 5792 5847
imp 5848 89
imp 5849 89
imp 5790 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5784 5855
imp 5784 89
imp 5857 206
imp 5858 89
imp 5856 5859
imp 5860 89
imp 5861 89
all 5862
= 650 0
imp 5864 1600
= 64 1221
imp 5866 89
imp 583 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5864 89
imp 5873 2366
imp 2360 5874
imp 5875 89
imp 5872 5876
imp 5877 89
imp 5878 89
imp 5865 5879
imp 5880 89
imp 5881 89
imp 2347 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 2342 5887
imp 5888 2384
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
spec 2390 485 5557
spec 5893 650 5894
= 3745 650
= 59 1334
imp 5897 89
all 5898
imp 5899 89
= 1 1305
imp 2335 5901
imp 5900 5902
all 5903
imp 5904 89
imp 5834 5905
imp 5906 89
+ 1334 1
= 5908 51
imp 5909 89
all 5910
imp 5911 89
imp 5912 1600
* 650 142
= 5914 0
imp 5915 1600
v n19
* 5 5917
s 5918
+ 5919 1
= 5920 405
imp 5921 89
all 5922
imp 5923 89
+ 410 5918
= 142 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 329 5932
imp 536 5933
all 5934
all 5935
imp 5936 572
imp 5937 89
imp 5938 89
imp 394 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
* 1221 262
= 64 5948
imp 5949 89
imp 5947 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
= 379 1334
imp 5956 89
all 5957
imp 5958 89
imp 5915 89
* 1334 1
= 5961 5
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5959 5967
imp 5968 89
imp 5955 5969
imp 5970 89
imp 5971 89
imp 5916 5972
imp 5973 89
imp 5974 89
imp 5913 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5907 5980
imp 5907 89
imp 5982 206
imp 5983 89
imp 5981 5984
imp 5985 89
imp 5986 89
all 5987
= 5948 0
imp 5989 1600
* 1342 399
= 64 5991
imp 5992 89
imp 583 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5989 89
imp 5999 2366
imp 2360 6000
imp 6001 89
imp 5998 6002
imp 6003 89
imp 6004 89
imp 5990 6005
imp 6006 89
imp 6007 89
imp 2347 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 2342 6013
imp 6014 2384
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
* 537 17
spec 2390 6020 5557
spec 6019 1221 6021
= 3418 1221
= 3858 1
+ 5 17
= 4672 1342
imp 5912 2262
imp 5864 2262
imp 742 5933
all 6029
all 6030
imp 6031 761
imp 6032 89
imp 6033 89
imp 394 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 5867
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 5873 5966
imp 5959 6048
imp 6049 89
imp 6047 6050
imp 6051 89
imp 6052 89
imp 6028 6053
imp 6054 89
imp 6055 89
imp 6027 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 5907 6061
imp 5982 1600
imp 6063 89
imp 6062 6064
imp 6065 89
= 184 5302
imp 6067 89
all 6068
imp 6069 89
imp 6070 5719
all 6071
all 6072
+ 1343 1
s 1334
* 6075 5
s 6076
= 6074 6077
imp 6078 89
all 6079
imp 6080 89
* 1 6077
+ 6082 1342
= 17 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6081 6088
imp 6089 89
imp 6090 89
imp 6073 6091
imp 6092 89
imp 6093 89
imp 394 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
= 184 5703
imp 6103 89
all 6104
imp 6105 89
imp 6106 5809
all 6107
all 6108
+ 1306 1
s 1297
* 6111 5
s 6112
= 6110 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 1305
= 17 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 89
imp 6109 6127
imp 6128 89
imp 6129 89
imp 394 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
= 59 1297
imp 6139 89
all 6140
imp 6141 89
= 1 1334
imp 2335 6143
imp 6142 6144
all 6145
imp 6146 89
imp 5959 6147
imp 6148 89
+ 1297 1
= 6150 51
imp 6151 89
all 6152
imp 6153 89
imp 6154 1600
= 1221 0
imp 6156 1600
v n20
* 5 6158
s 6159
+ 6160 1
= 6161 405
imp 6162 89
all 6163
imp 6164 89
+ 410 6159
= 142 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6165 6171
imp 6172 89
imp 329 6173
imp 536 6174
all 6175
all 6176
imp 6177 572
imp 6178 89
imp 6179 89
imp 394 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
= 64 1342
imp 6189 89
imp 6188 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 379 1297
imp 6196 89
all 6197
imp 6198 89
imp 6156 89
* 1297 1
= 6201 5
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6199 6207
imp 6208 89
imp 6195 6209
imp 6210 89
imp 6211 89
imp 6157 6212
imp 6213 89
imp 6214 89
imp 6155 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6149 6220
imp 6149 89
imp 6222 206
imp 6223 89
imp 6221 6224
imp 6225 89
imp 6226 5778
imp 6138 6227
= 184 5793
imp 6229 89
all 6230
imp 6231 89
imp 6232 5933
all 6233
all 6234
s 5302
* 6236 5
s 6237
= 261 6238
imp 6239 89
all 6240
imp 6241 89
* 1 6238
+ 6243 142
= 17 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6242 6249
imp 6250 89
imp 6251 89
imp 6235 6252
imp 6253 89
imp 6254 89
imp 394 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
= 59 5302
imp 6264 89
all 6265
imp 6266 89
= 1 1297
imp 2335 6268
imp 6267 6269
all 6270
imp 6271 89
imp 6199 6272
imp 6273 89
+ 5302 1
= 6275 51
imp 6276 89
all 6277
imp 6278 89
imp 6279 1600
v n21
* 5 6281
s 6282
+ 6283 1
= 6284 405
imp 6285 89
all 6286
imp 6287 89
+ 410 6282
= 142 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 329 6296
imp 536 6297
all 6298
all 6299
imp 6300 572
imp 6301 89
imp 6302 89
imp 394 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 2295
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
= 379 5302
imp 6317 89
all 6318
imp 6319 89
* 5302 1
= 6321 5
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 2305 6326
imp 6320 6327
imp 6328 89
imp 6316 6329
imp 6330 89
imp 6331 89
imp 2263 6332
imp 6333 89
imp 6334 89
imp 6280 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6274 6340
imp 6274 89
imp 6342 206
imp 6343 89
imp 6341 6344
imp 6345 89
imp 6346 5901
imp 6263 6347
all 6348
imp 6177 1565
imp 6350 89
imp 6351 89
imp 394 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
= 59 5703
imp 6361 89
all 6362
imp 6363 89
= 1 5302
imp 2335 6365
imp 6364 6366
all 6367
imp 6368 89
imp 6320 6369
imp 6370 89
+ 5703 1
= 6372 51
imp 6373 89
all 6374
imp 6375 89
imp 6376 1600
v n22
* 5 6378
s 6379
+ 6380 1
= 6381 405
imp 6382 89
all 6383
imp 6384 89
+ 410 6379
= 142 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6385 6391
imp 6392 89
imp 329 6393
imp 536 6394
all 6395
all 6396
imp 6397 572
imp 6398 89
imp 6399 89
imp 394 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 2295
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
= 379 5703
imp 6414 89
all 6415
imp 6416 89
* 5703 1
= 6418 5
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 2305 6423
imp 6417 6424
imp 6425 89
imp 6413 6426
imp 6427 89
imp 6428 89
imp 2263 6429
imp 6430 89
imp 6431 89
imp 6377 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6371 6437
imp 6371 89
imp 6439 206
imp 6440 89
imp 6438 6441
imp 6442 89
imp 6443 2336
imp 6360 6444
all 6445
all 6446
imp 6149 6447
spec 3743 1342 5557
spec 6448 1221 6449
mp 5907 6450 5557
spec 6349 703 6451
spec 6228 5 6452
mp 6102 6453 5557
mp 6066 6454 5557
refl 5
law 6456
subst 2336 5 1221 6455 6457
= 5697 1342
imp 5912 2348
imp 707 5933
all 6461
all 6462
imp 6463 2586
imp 6464 89
imp 6465 89
imp 394 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 2799
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 2764 5966
imp 5959 6480
imp 6481 89
imp 6479 6482
imp 6483 89
imp 6484 89
imp 2722 6485
imp 6486 89
imp 6487 89
imp 6460 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 5907 6493
imp 5982 2262
imp 6495 89
imp 6494 6496
imp 6497 89
= 5559 262
imp 6499 89
all 6500
imp 6501 89
imp 6502 2348
= 2618 399
imp 6504 89
all 6505
imp 6506 89
= 3757 703
= 674 1345
imp 6509 89
all 6510
imp 6511 89
+ 1350 262
= 17 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6512 6518
imp 6519 89
imp 6520 89
imp 1341 6521
imp 6522 89
imp 6523 89
imp 394 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 3828
imp 6533 89
imp 6534 89
imp 6508 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6507 6549
imp 6550 89
imp 6503 6551
imp 6552 89
imp 6188 3510
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 3305 6206
imp 6199 6559
imp 6560 89
imp 6558 6561
imp 6562 89
imp 6563 89
imp 4655 6564
imp 6565 89
imp 6566 89
imp 6155 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6149 6572
imp 6573 6224
imp 6574 89
imp 6575 206
imp 1400 6576
+ 675 1
= 6578 485
imp 6579 89
all 6580
imp 6581 89
imp 6582 1600
= 3306 537
imp 6584 89
all 6585
imp 6586 89
+ 650 127
= 6588 1221
imp 6070 670
all 6590
all 6591
= 674 6077
imp 6593 89
all 6594
imp 6595 89
+ 6082 262
= 17 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6596 6602
imp 6603 89
imp 6604 89
imp 6592 6605
imp 6606 89
imp 6607 89
imp 394 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
= 261 1308
imp 6617 89
all 6618
imp 6619 89
+ 1313 142
= 17 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6620 6626
imp 6627 89
imp 6628 89
imp 1304 6629
imp 6630 89
imp 6631 89
imp 394 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 1683
imp 6641 89
imp 6642 89
imp 6616 6643
imp 6644 89
imp 6645 89
imp 6589 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6587 6660
imp 6661 89
imp 6583 6662
imp 6663 89
imp 6346 206
imp 6664 6665
all 6666
= 263 703
= 480 650
= 8 485
imp 6670 89
all 6671
imp 6672 89
= 5231 127
imp 6674 89
all 6675
imp 6676 89
imp 6677 1600
= 128 703
imp 6679 89
all 6680
imp 6681 89
= 1910 1342
imp 6106 670
all 6684
all 6685
= 674 6113
imp 6687 89
all 6688
imp 6689 89
+ 6118 262
= 17 6691
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 6690 6696
imp 6697 89
imp 6698 89
imp 6686 6699
imp 6700 89
imp 6701 89
imp 394 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 1962
imp 6711 89
imp 6712 89
imp 6683 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6682 6727
imp 6728 89
imp 6678 6729
imp 6730 89
imp 6443 206
imp 6731 6732
all 6733
all 6734
imp 6673 6735
imp 6669 6736
imp 6138 6737
imp 6149 6738
+ 6075 1
= 6740 6238
imp 6741 89
all 6742
imp 6743 89
+ 6243 1334
= 17 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
imp 6752 89
imp 6235 6753
imp 6754 89
imp 6755 89
imp 394 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
= 6 1221
= 59 5793
imp 6766 89
all 6767
imp 6768 89
= 1 5703
imp 2335 6770
imp 6769 6771
all 6772
imp 6773 89
imp 6417 6774
imp 6775 89
+ 5793 1
= 6777 51
imp 6778 89
all 6779
imp 6780 89
imp 6781 1600
v n23
* 5 6783
s 6784
+ 6785 1
= 6786 405
imp 6787 89
all 6788
imp 6789 89
+ 410 6784
= 142 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6790 6796
imp 6797 89
imp 329 6798
imp 536 6799
all 6800
all 6801
imp 6802 572
imp 6803 89
imp 6804 89
imp 394 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 2295
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
= 379 5793
imp 6819 89
all 6820
imp 6821 89
* 5793 1
= 6823 5
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 2305 6828
imp 6822 6829
imp 6830 89
imp 6818 6831
imp 6832 89
imp 6833 89
imp 2263 6834
imp 6835 89
imp 6836 89
imp 6782 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6776 6842
imp 6776 89
imp 6844 206
imp 6845 89
imp 6843 6846
imp 6847 89
imp 6848 206
imp 1983 6849
all 6850
all 6851
imp 219 6852
imp 6765 6853
imp 6764 6854
imp 6274 6855
all 6856
= 184 5917
imp 6858 89
all 6859
imp 6860 89
imp 6861 6174
all 6862
all 6863
s 5703
* 6865 5
s 6866
= 674 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 262
= 17 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
imp 6880 89
imp 6864 6881
imp 6882 89
imp 6883 89
imp 394 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
= 59 5917
imp 6893 89
all 6894
imp 6895 89
= 1 5793
imp 2335 6897
imp 6896 6898
all 6899
imp 6900 89
imp 6822 6901
imp 6902 89
+ 5917 1
= 6904 51
imp 6905 89
all 6906
imp 6907 89
imp 6908 1600
v n24
* 5 6910
s 6911
+ 6912 1
= 6913 405
imp 6914 89
all 6915
imp 6916 89
+ 410 6911
= 142 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 329 6925
imp 536 6926
all 6927
all 6928
imp 6929 572
imp 6930 89
imp 6931 89
imp 394 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 2295
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
= 379 5917
imp 6946 89
all 6947
imp 6948 89
* 5917 1
= 6950 5
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 2305 6955
imp 6949 6956
imp 6957 89
imp 6945 6958
imp 6959 89
imp 6960 89
imp 2263 6961
imp 6962 89
imp 6963 89
imp 6909 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6903 6969
imp 6903 89
imp 6971 206
imp 6972 89
imp 6970 6973
imp 6974 89
imp 6975 206
imp 1983 6976
all 6977
all 6978
imp 219 6979
imp 5485 6980
imp 6892 6981
imp 6371 6982
all 6983
all 6984
imp 742 6297
all 6986
all 6987
imp 6988 4618
imp 6989 89
imp 6990 89
imp 394 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
= 59 6158
imp 7000 89
all 7001
imp 7002 89
= 1 5917
imp 2335 7004
imp 7003 7005
all 7006
imp 7007 89
imp 6949 7008
imp 7009 89
+ 6158 1
= 7011 51
imp 7012 89
all 7013
imp 7014 89
imp 7015 1600
v n25
* 5 7017
s 7018
+ 7019 1
= 7020 405
imp 7021 89
all 7022
imp 7023 89
+ 410 7018
= 142 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7024 7030
imp 7031 89
imp 329 7032
imp 536 7033
all 7034
all 7035
imp 7036 572
imp 7037 89
imp 7038 89
imp 394 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 2295
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
= 379 6158
imp 7053 89
all 7054
imp 7055 89
* 6158 1
= 7057 5
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 2305 7062
imp 7056 7063
imp 7064 89
imp 7052 7065
imp 7066 89
imp 7067 89
imp 2263 7068
imp 7069 89
imp 7070 89
imp 7016 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7010 7076
imp 7010 89
imp 7078 206
imp 7079 89
imp 7077 7080
imp 7081 89
imp 7082 206
imp 1983 7083
all 7084
all 7085
imp 219 7086
imp 5485 7087
imp 6999 7088
imp 6776 7089
all 7090
all 7091
all 7092
spec 5552 1342 5557
spec 7093 1221 7094
spec 6985 703 7095
spec 6857 262 7096
spec 6739 142 7097
mp 5907 7098 5557
mp 6102 7099 5557
refl 703
law 7101
subst 5289 703 263 5557 7102
mp 6668 7100 7103
= 674 480
imp 7105 89
all 7106
imp 7107 89
= 5559 6
imp 7109 89
all 7110
imp 7111 89
= 1290 5
imp 7113 89
all 7114
imp 7115 89
imp 7112 7116
spec 835 142 5557
spec 7117 262 7118
= 5559 5
imp 7120 89
all 7121
imp 7122 89
= 8 1221
imp 7124 89
all 7125
imp 7126 89
= 423 6113
imp 7128 89
all 7129
imp 7130 89
+ 6118 127
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 6109 7140
imp 7141 89
imp 7142 89
imp 394 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 5697 5
imp 7152 89
all 7153
imp 7154 89
imp 7151 7155
spec 7156 703 5557
mp 6102 7157 5557
subst 7127 650 260 5557 7158
subst 7123 703 263 5557 7159
mp 7108 7119 7160
mp 6507 7104 7161
spec 6667 127 7162
spec 6577 17 7163
mp 6553 7164 5557
mp 6498 7165 5557
refl 17
law 7167
subst 2869 17 0 7166 7168
add0 1221
law 7170
subst 6459 0 17 7169 7171
subst 6026 1221 5 6458 7172
imp 6154 2262
imp 5989 2262
imp 742 6174
all 7176
all 7177
imp 7178 761
imp 7179 89
imp 7180 89
imp 394 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 5993
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 5999 6206
imp 6199 7195
imp 7196 89
imp 7194 7197
imp 7198 89
imp 7199 89
imp 7175 7200
imp 7201 89
imp 7202 89
imp 7174 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 6149 7208
imp 6222 1600
imp 7210 89
imp 7209 7211
imp 7212 89
imp 6154 2348
imp 6156 2348
imp 707 6174
all 7216
all 7217
imp 7218 2586
imp 7219 89
imp 7220 89
imp 394 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 6190
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 6209
imp 7235 89
imp 7236 89
imp 7215 7237
imp 7238 89
imp 7239 89
imp 7214 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 6149 7245
imp 6222 2262
imp 7247 89
imp 7246 7248
imp 7249 89
imp 6575 4336
imp 7250 7251
imp 7213 7252
imp 6279 2348
= 5991 0
imp 7255 2348
imp 707 6297
all 7257
all 7258
imp 7259 2586
imp 7260 89
imp 7261 89
imp 394 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
* 1305 485
= 64 7271
imp 7272 89
imp 7270 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7255 89
imp 7279 6326
imp 6320 7280
imp 7281 89
imp 7278 7282
imp 7283 89
imp 7284 89
imp 7256 7285
imp 7286 89
imp 7287 89
imp 7254 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 6274 7293
imp 6342 2262
imp 7295 89
imp 7294 7296
imp 7297 89
imp 6279 2262
= 1342 0
imp 7300 2262
imp 6988 761
imp 7302 89
imp 7303 89
imp 394 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
= 64 1305
imp 7313 89
imp 7312 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7300 89
imp 7320 6326
imp 6320 7321
imp 7322 89
imp 7319 7323
imp 7324 89
imp 7325 89
imp 7301 7326
imp 7327 89
imp 7328 89
imp 7299 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 6274 7334
imp 6342 1600
imp 7336 89
imp 7335 7337
imp 7338 89
= 64 485
imp 7340 89
imp 6311 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 5149 89
imp 7347 6326
imp 6320 7348
imp 7349 89
imp 7346 7350
imp 7351 89
imp 7352 89
imp 5168 7353
imp 7354 89
imp 7355 89
imp 6280 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 6274 7361
imp 7362 6344
imp 7363 89
imp 7364 3561
imp 7339 7365
imp 7298 7366
all 7367
imp 6376 2348
= 7271 0
imp 7370 2348
imp 707 6394
all 7372
all 7373
imp 7374 2586
imp 7375 89
imp 7376 89
imp 394 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
* 1334 537
= 64 7386
imp 7387 89
imp 7385 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7370 89
imp 7394 6423
imp 6417 7395
imp 7396 89
imp 7393 7397
imp 7398 89
imp 7399 89
imp 7371 7400
imp 7401 89
imp 7402 89
imp 7369 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 6371 7408
imp 6439 2262
imp 7410 89
imp 7409 7411
imp 7412 89
imp 6376 2262
= 1305 0
imp 7415 2262
imp 742 6394
all 7417
all 7418
imp 7419 761
imp 7420 89
imp 7421 89
imp 394 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
= 64 1334
imp 7431 89
imp 7430 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7415 89
imp 7438 6423
imp 6417 7439
imp 7440 89
imp 7437 7441
imp 7442 89
imp 7443 89
imp 7416 7444
imp 7445 89
imp 7446 89
imp 7414 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 6371 7452
imp 6439 1600
imp 7454 89
imp 7453 7455
imp 7456 89
= 485 0
imp 7458 1600
= 64 537
imp 7460 89
imp 6408 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7458 89
imp 7467 6423
imp 6417 7468
imp 7469 89
imp 7466 7470
imp 7471 89
imp 7472 89
imp 7459 7473
imp 7474 89
imp 7475 89
imp 6377 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 6371 7481
imp 7482 6441
imp 7483 89
imp 7484 3561
imp 7457 7485
imp 7413 7486
all 7487
all 7488
imp 6781 2348
* 1334 142
= 7491 0
imp 7492 2348
imp 707 6799
all 7494
all 7495
imp 7496 2586
imp 7497 89
imp 7498 89
imp 394 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
* 1297 262
= 64 7508
imp 7509 89
imp 7507 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7492 89
imp 7516 6828
imp 6822 7517
imp 7518 89
imp 7515 7519
imp 7520 89
imp 7521 89
imp 7493 7522
imp 7523 89
imp 7524 89
imp 7490 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 6776 7530
imp 6844 2262
imp 7532 89
imp 7531 7533
imp 7534 89
imp 6781 2262
= 1334 0
imp 7537 2262
imp 742 6799
all 7539
all 7540
imp 7541 761
imp 7542 89
imp 7543 89
imp 394 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
= 64 1297
imp 7553 89
imp 7552 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7537 89
imp 7560 6828
imp 6822 7561
imp 7562 89
imp 7559 7563
imp 7564 89
imp 7565 89
imp 7538 7566
imp 7567 89
imp 7568 89
imp 7536 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 6776 7574
imp 6844 1600
imp 7576 89
imp 7575 7577
imp 7578 89
imp 6813 2799
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 2764 6828
imp 6822 7585
imp 7586 89
imp 7584 7587
imp 7588 89
imp 7589 89
imp 2783 7590
imp 7591 89
imp 7592 89
imp 6782 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 6776 7598
imp 7599 6846
imp 7600 89
imp 7601 3561
imp 7579 7602
imp 7535 7603
all 7604
all 7605
all 7606
imp 207 7607
imp 5873 7608
imp 6908 2348
imp 707 6926
all 7611
all 7612
imp 7613 2586
imp 7614 89
imp 7615 89
imp 394 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 3488
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 3456 6955
imp 6949 7630
imp 7631 89
imp 7629 7632
imp 7633 89
imp 7634 89
imp 3486 7635
imp 7636 89
imp 7637 89
imp 7610 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 6903 7643
imp 6971 2262
imp 7645 89
imp 7644 7646
imp 7647 89
imp 6908 2262
imp 742 6926
all 7650
all 7651
imp 7652 761
imp 7653 89
imp 7654 89
imp 394 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 3510
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 3305 6955
imp 6949 7669
imp 7670 89
imp 7668 7671
imp 7672 89
imp 7673 89
imp 3508 7674
imp 7675 89
imp 7676 89
imp 7649 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 6903 7682
imp 6971 1600
imp 7684 89
imp 7683 7685
imp 7686 89
imp 6940 2799
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 2764 6955
imp 6949 7693
imp 7694 89
imp 7692 7695
imp 7696 89
imp 7697 89
imp 2783 7698
imp 7699 89
imp 7700 89
imp 6909 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 6903 7706
imp 7707 6973
imp 7708 89
imp 7709 3561
imp 7687 7710
imp 7648 7711
all 7712
all 7713
all 7714
imp 207 7715
imp 3485 7716
all 7717
spec 3610 1342 5557
spec 7718 703 7719
spec 7609 127 7720
= 0 703
= 246 650
imp 7723 89
all 7724
imp 7725 89
= 0 1
imp 7727 89
imp 250 7728
spec 204 0 5557
spec 7729 703 7730
imp 7151 250
imp 611 5933
all 7733
all 7734
imp 7735 629
imp 7736 89
imp 7737 89
imp 394 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 250
all 7747
= 246 1305
imp 7749 89
all 7750
imp 7751 89
spec 644 1342 5557
spec 5621 1342 5626
mp 5619 7754 5628
mp 5834 5557 5557
intro 7756
intro 7757
mp 5906 5557 7758
intro 7759
dne 7760
mp 5834 7755 7761
mp 7752 7753 7762
spec 7748 1221 7763
spec 7732 703 7764
mp 6102 7765 5557
mp 7726 7731 7766
subst 5289 703 0 5557 7102
mp 7722 7767 7768
intro 7769
mp 5835 7721 7770
= 0 127
spec 7729 127 7730
imp 1287 206
imp 1370 1757
imp 7775 89
imp 7776 89
imp 1333 7777
imp 7778 89
imp 7779 89
imp 1296 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 1294 7794
imp 7795 89
imp 7774 7796
imp 7797 89
imp 7798 250
imp 1294 7799
= 25 537
imp 7801 89
all 7802
imp 7803 89
= 6578 17
imp 7805 89
all 7806
imp 7807 89
imp 7808 206
= 1219 1221
imp 6616 1874
imp 7811 89
imp 7812 89
imp 7810 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7804 7827
imp 7828 89
imp 7809 7829
imp 7830 89
imp 7831 250
imp 7804 7832
all 7833
spec 3615 262 5557
spec 7834 142 7835
spec 7800 127 7836
mp 6507 7837 7161
mp 6553 7838 5557
mp 886 7773 7839
refl 127
law 7841
subst 3725 127 0 5557 7842
mp 7772 7840 7843
intro 7844
mp 2361 7771 7845
spec 7489 1 7846
spec 7368 5 7847
spec 7253 17 7848
mp 5986 7849 5557
mp 6066 7850 5557
mp 6498 7851 5557
subst 119 6025 1221 7173 7852
imp 5912 7458
imp 6156 7458
imp 1611 5933
all 7856
all 7857
= 423 1617
imp 7859 89
all 7860
imp 7861 89
+ 1622 127
= 17 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7862 7868
imp 7869 89
imp 7870 89
imp 7858 7871
imp 7872 89
imp 7873 89
imp 394 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 6190
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 6200 5966
imp 5959 7888
imp 7889 89
imp 7887 7890
imp 7891 89
imp 7892 89
imp 7855 7893
imp 7894 89
imp 7895 89
imp 7854 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 5907 7901
imp 5982 5149
imp 7903 89
imp 7902 7904
imp 7905 89
= 537 0
imp 5912 7907
imp 5791 7907
imp 1338 5933
all 7910
all 7911
= 423 1345
imp 7913 89
all 7914
imp 7915 89
+ 1350 127
= 17 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7916 7922
imp 7923 89
imp 7924 89
imp 7912 7925
imp 7926 89
imp 7927 89
imp 394 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 5825
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 5835 5966
imp 5959 7942
imp 7943 89
imp 7941 7944
imp 7945 89
imp 7946 89
imp 7909 7947
imp 7948 89
imp 7949 89
imp 7908 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 5907 7955
imp 5982 7458
imp 7957 89
imp 7956 7958
imp 7959 89
* 703 1221
= 7961 0
imp 7962 1600
* 650 1342
= 64 7964
imp 7965 89
imp 5947 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7962 89
imp 7972 5966
imp 5959 7973
imp 7974 89
imp 7971 7975
imp 7976 89
imp 7977 89
imp 7963 7978
imp 7979 89
imp 7980 89
imp 5913 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 5907 7986
imp 7987 5984
imp 7988 89
= 7964 0
imp 7990 2262
* 1221 1305
= 64 7992
imp 7993 89
imp 7189 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7990 89
imp 8000 6206
imp 6199 8001
imp 8002 89
imp 7999 8003
imp 8004 89
imp 8005 89
imp 7991 8006
imp 8007 89
imp 8008 89
imp 7174 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 6149 8014
imp 8015 7211
imp 8016 89
imp 6154 5791
imp 5864 5791
imp 1301 6174
all 8020
all 8021
= 423 1308
imp 8023 89
all 8024
imp 8025 89
+ 1313 127
= 17 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8026 8032
imp 8033 89
imp 8034 89
imp 8022 8035
imp 8036 89
imp 8037 89
imp 394 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 5867
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 5873 6206
imp 6199 8052
imp 8053 89
imp 8051 8054
imp 8055 89
imp 8056 89
imp 8019 8057
imp 8058 89
imp 8059 89
imp 8018 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 6149 8065
imp 6222 7907
imp 8067 89
imp 8066 8068
imp 8069 89
imp 7300 1600
imp 6188 7314
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 7320 6206
imp 6199 8077
imp 8078 89
imp 8076 8079
imp 8080 89
imp 8081 89
imp 8071 8082
imp 8083 89
imp 8084 89
imp 6155 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 6149 8090
imp 8091 6224
imp 8092 89
= 5 5486
imp 8093 8094
imp 8070 8095
imp 8017 8096
= 7992 0
imp 8098 2348
* 1342 1334
= 64 8100
imp 8101 89
imp 7270 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8098 89
imp 8108 6326
imp 6320 8109
imp 8110 89
imp 8107 8111
imp 8112 89
imp 8113 89
imp 8099 8114
imp 8115 89
imp 8116 89
imp 7254 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 6274 8122
imp 8123 7296
imp 8124 89
imp 6156 2262
imp 7312 6190
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 6200 6326
imp 6320 8132
imp 8133 89
imp 8131 8134
imp 8135 89
imp 8136 89
imp 8126 8137
imp 8138 89
imp 8139 89
imp 7299 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 6274 8145
imp 8146 7337
imp 8147 89
imp 7415 1600
imp 6311 7432
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 7438 6326
imp 6320 8155
imp 8156 89
imp 8154 8157
imp 8158 89
imp 8159 89
imp 8149 8160
imp 8161 89
imp 8162 89
imp 6280 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 6274 8168
imp 8169 6344
imp 8170 89
imp 8171 3561
imp 8148 8172
imp 8125 8173
all 8174
= 8100 0
imp 8176 2348
* 1305 1297
= 64 8178
imp 8179 89
imp 7385 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8176 89
imp 8186 6423
imp 6417 8187
imp 8188 89
imp 8185 8189
imp 8190 89
imp 8191 89
imp 8177 8192
imp 8193 89
imp 8194 89
imp 7369 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 6371 8200
imp 8201 7411
imp 8202 89
imp 7430 7314
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 7320 6423
imp 6417 8209
imp 8210 89
imp 8208 8211
imp 8212 89
imp 8213 89
imp 7301 8214
imp 8215 89
imp 8216 89
imp 7414 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 6371 8222
imp 8223 7455
imp 8224 89
imp 7537 1600
imp 6408 7554
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 7560 6423
imp 6417 8232
imp 8233 89
imp 8231 8234
imp 8235 89
imp 8236 89
imp 8226 8237
imp 8238 89
imp 8239 89
imp 6377 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 6371 8245
imp 8246 6441
imp 8247 89
imp 8248 3561
imp 8225 8249
imp 8203 8250
all 8251
all 8252
imp 7907 89
* 1305 142
= 8255 0
imp 8256 2348
* 1334 262
= 64 8258
imp 8259 89
imp 7507 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8256 89
imp 8266 6828
imp 6822 8267
imp 8268 89
imp 8265 8269
imp 8270 89
imp 8271 89
imp 8257 8272
imp 8273 89
imp 8274 89
imp 7490 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 6776 8280
imp 8281 7533
imp 8282 89
imp 7552 7432
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 7438 6828
imp 6822 8289
imp 8290 89
imp 8288 8291
imp 8292 89
imp 8293 89
imp 7416 8294
imp 8295 89
imp 8296 89
imp 7536 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 6776 8302
imp 8303 7577
imp 8304 89
imp 8305 7602
imp 8283 8306
all 8307
all 8308
all 8309
imp 207 8310
imp 5835 8311
spec 7718 537 7719
spec 8312 650 8313
= 0 537
= 246 703
imp 8316 89
all 8317
imp 8318 89
spec 7729 537 7730
+ 1650 1
= 8321 1221
imp 8322 89
all 8323
imp 8324 89
imp 8325 7907
= 5296 650
imp 8327 89
all 8328
imp 8329 89
+ 1334 127
= 8331 1305
imp 6232 670
all 8333
all 8334
= 674 6238
imp 8336 89
all 8337
imp 8338 89
+ 6243 262
= 17 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8339 8345
imp 8346 89
imp 8347 89
imp 8335 8348
imp 8349 89
imp 8350 89
imp 394 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 6861 670
all 8360
all 8361
= 261 6867
imp 8363 89
all 8364
imp 8365 89
+ 6872 142
= 17 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8366 8372
imp 8373 89
imp 8374 89
imp 8362 8375
imp 8376 89
imp 8377 89
imp 394 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
* 59 1342
= 8387 17
imp 8388 89
imp 772 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 89
imp 8359 8395
imp 8396 89
imp 8397 89
imp 8332 8398
imp 8399 89
imp 8400 89
all 8401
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
imp 8330 8412
imp 8413 89
imp 8326 8414
imp 8415 89
= 5697 1221
imp 8417 89
all 8418
imp 8419 89
+ 1615 1
= 8421 1342
imp 8422 89
all 8423
imp 8424 89
imp 8425 206
+ 1297 127
= 8427 1334
imp 8362 6881
imp 8429 89
imp 8430 89
imp 394 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
= 184 6158
imp 8440 89
all 8441
imp 8442 89
imp 8443 670
all 8444
all 8445
s 5793
* 8447 5
s 8448
= 261 8449
imp 8450 89
all 8451
imp 8452 89
* 1 8449
+ 8454 142
= 17 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8453 8460
imp 8461 89
imp 8462 89
imp 8446 8463
imp 8464 89
imp 8465 89
imp 394 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 1757
imp 8475 89
imp 8476 89
imp 8439 8477
imp 8478 89
imp 8479 89
imp 8428 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8420 8494
imp 8495 89
imp 8426 8496
imp 8497 89
imp 8498 250
imp 8420 8499
= 25 1342
imp 8501 89
all 8502
imp 8503 89
= 6074 17
imp 8505 89
all 8506
imp 8507 89
imp 8508 206
= 1219 1297
= 674 8449
imp 8511 89
all 8512
imp 8513 89
+ 8454 262
= 17 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8514 8520
imp 8521 89
imp 8522 89
imp 8446 8523
imp 8524 89
imp 8525 89
imp 394 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 1874
imp 8535 89
imp 8536 89
imp 8510 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8504 8551
imp 8552 89
imp 8509 8553
imp 8554 89
imp 8555 250
imp 8504 8556
all 8557
spec 3615 703 5557
spec 8558 650 8559
spec 8500 537 8560
mp 8330 8561 7158
mp 8416 8562 5557
mp 8319 8320 8563
= 1 703
refl 537
law 8566
subst 8565 537 0 5557 8567
mp 8315 8564 8568
intro 8569
mp 8254 8314 8570
mp 5873 8571 5557
spec 8253 1 8572
spec 8175 485 8573
spec 8097 399 8574
imp 7189 3958
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 3485 6206
imp 6199 8581
imp 8582 89
imp 8580 8583
imp 8584 89
imp 8585 89
imp 3945 8586
imp 8587 89
imp 8588 89
imp 7174 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 6149 8594
imp 8595 7211
imp 8596 89
* 703 127
* 537 650
= 5914 1
* 263 127
* 480 142
= 8602 1
* 537 260
* 703 263
* 703 1
= 8605 8606
refl 650
law 8608
subst 5690 650 260 5557 8609
refl 8604
law 8611
subst 8607 260 650 8610 8612
s 480
+ 8614 1
= 8615 263
imp 8616 89
all 8617
imp 8618 89
imp 8619 7907
+ 675 127
= 8621 1229
= 184 6075
imp 8623 89
all 8624
imp 8625 89
imp 8626 670
all 8627
all 8628
s 1343
* 8630 5
s 8631
= 674 8632
imp 8633 89
all 8634
imp 8635 89
* 1 8632
+ 8637 262
= 17 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8636 8643
imp 8644 89
imp 8645 89
imp 8629 8646
imp 8647 89
imp 8648 89
imp 394 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
= 261 1799
imp 8658 89
all 8659
imp 8660 89
+ 1804 142
= 17 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8661 8667
imp 8668 89
imp 8669 89
imp 1796 8670
imp 8671 89
imp 8672 89
imp 394 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 8392
imp 8682 89
imp 8683 89
imp 8657 8684
imp 8685 89
imp 8686 89
imp 8622 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 7108 8701
imp 8702 89
imp 8620 8703
imp 8704 89
s 711
+ 8706 1
= 8707 480
imp 8708 89
all 8709
imp 8710 89
imp 8711 206
= 5559 711
imp 8713 89
all 8714
imp 8715 89
+ 1229 127
= 8717 1650
= 184 6111
imp 8719 89
all 8720
imp 8721 89
imp 8722 670
all 8723
all 8724
s 1306
* 8726 5
s 8727
= 674 8728
imp 8729 89
all 8730
imp 8731 89
* 1 8728
+ 8733 262
= 17 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8732 8739
imp 8740 89
imp 8741 89
imp 8725 8742
imp 8743 89
imp 8744 89
imp 394 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
= 261 8632
imp 8754 89
all 8755
imp 8756 89
+ 8637 142
= 17 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 8757 8763
imp 8764 89
imp 8765 89
imp 8629 8766
imp 8767 89
imp 8768 89
imp 394 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 1757
imp 8778 89
imp 8779 89
imp 8753 8780
imp 8781 89
imp 8782 89
imp 8718 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8716 8797
imp 8798 89
imp 8712 8799
imp 8800 89
* 1 263
= 8602 8802
imp 8801 8803
imp 1400 8804
+ 4254 1
= 8806 711
imp 8807 89
all 8808
imp 8809 89
imp 8810 206
= 1283 675
imp 8812 89
all 8813
imp 8814 89
+ 1650 127
= 8816 1615
= 184 6236
imp 8818 89
all 8819
imp 8820 89
imp 8821 670
all 8822
all 8823
s 6075
* 8825 5
s 8826
= 674 8827
imp 8828 89
all 8829
imp 8830 89
* 1 8827
+ 8832 262
= 17 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8831 8838
imp 8839 89
imp 8840 89
imp 8824 8841
imp 8842 89
imp 8843 89
imp 394 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
= 261 8728
imp 8853 89
all 8854
imp 8855 89
+ 8733 142
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 89
imp 8725 8865
imp 8866 89
imp 8867 89
imp 394 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 1757
imp 8877 89
imp 8878 89
imp 8852 8879
imp 8880 89
imp 8881 89
imp 8817 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8815 8896
imp 8897 89
imp 8811 8898
imp 8899 89
* 1 480
= 712 8901
imp 8900 8902
imp 6664 8903
all 8904
+ 2060 1
= 8906 283
imp 8907 89
all 8908
imp 8909 89
imp 8910 206
= 423 1229
imp 8912 89
all 8913
imp 8914 89
= 2051 1343
= 184 6865
imp 8917 89
all 8918
imp 8919 89
imp 8920 670
all 8921
all 8922
s 6111
* 8924 5
s 8925
= 674 8926
imp 8927 89
all 8928
imp 8929 89
* 1 8926
+ 8931 262
= 17 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8930 8937
imp 8938 89
imp 8939 89
imp 8923 8940
imp 8941 89
imp 8942 89
imp 394 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 2090
imp 8952 89
imp 8953 89
imp 8916 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8915 8968
imp 8969 89
imp 8911 8970
imp 8971 89
= 676 3640
imp 8972 8973
imp 6731 8974
all 8975
all 8976
spec 3646 262 5557
spec 8977 142 8978
spec 8905 127 8979
spec 8805 537 8980
mp 6553 8981 5557
= 7 480
imp 8983 89
all 8984
imp 8985 89
imp 8986 5791
= 8717 142
* 59 1305
= 8989 17
imp 8990 89
imp 772 8991
imp 8992 89
imp 8993 89
imp 8777 8994
imp 8995 89
imp 8996 89
imp 1444 8997
imp 8998 89
imp 8999 89
imp 8988 9000
imp 9001 89
imp 9002 89
all 9003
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
imp 7123 9014
imp 9015 89
imp 8987 9016
imp 9017 89
= 8421 5
imp 9019 89
all 9020
imp 9021 89
imp 9022 5791
= 648 1334
imp 738 8994
imp 9025 89
imp 9026 89
imp 8439 9027
imp 9028 89
imp 9029 89
imp 9024 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 7127 9044
imp 9045 89
imp 9023 9046
imp 9047 89
subst 9048 650 260 5557 5557
subst 9018 703 263 5557 9049
mp 8705 8982 9050
subst 8603 8604 8599 8613 9051
= 5914 4537
refl 8598
law 9054
subst 9053 703 263 5557 9055
subst 8600 8601 8599 9052 9056
subst 8597 8598 8599 9057 5557
mp 7989 8575 9058
mp 7960 9059 5557
mp 7906 9060 5557
refl 1
law 9062
subst 4882 1 3418 9061 9063
subst 6024 1 1221 7853 9064
mp 6023 5557 9065
intro 9066
gen 9067
mp 5988 6022 9068
intro 9069
dne 9070
mp 5896 5557 9071
intro 9072
gen 9073
mp 5863 5895 9074
intro 9075
dne 9076
mp 5773 5557 9077
intro 9078
gen 9079
mp 5770 5772 9080
intro 9081
dne 9082
mp 5685 5557 9083
intro 9084
gen 9085
mp 2178 5684 9086
intro 9087
dne 9088
mp 5648 5557 9089
intro 9090
gen 9091
mp 5645 5647 9092
intro 9093
dne 9094
mp 5642 5557 9095
intro 9096
gen 9097
mp 5556 5641 9098
intro 9099
dne 9100
intro 9101
intro 9102
intro 9103
intro 9104
gen 9105
gen 9106
gen 9107
gen 9108
intro 9109
intro 9110
intro 9111
gen 9112
gen 9113
gen 9114
intro 9115
imp 4192 89
all 9117
spec 1217 142 5557
imp 772 89
all 9120
spec 1217 17 5557
imp 5823 2799
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 2764 5841
imp 5834 9128
imp 9129 89
imp 9127 9130
imp 9131 89
imp 9132 89
imp 2783 9133
imp 9134 89
imp 9135 89
imp 5790 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 5784 9141
imp 9142 5859
imp 9143 89
imp 9144 89
all 9145
imp 583 3510
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 3305 2366
imp 2360 9152
imp 9153 89
imp 9151 9154
imp 9155 89
imp 9156 89
imp 4655 9157
imp 9158 89
imp 9159 89
imp 2347 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 2342 9165
imp 9166 2384
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
spec 2390 17 5557
spec 9171 650 9172
imp 5947 2799
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 6482
imp 9179 89
imp 9180 89
imp 2783 9181
imp 9182 89
imp 9183 89
imp 5913 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 5907 9189
imp 9190 5984
imp 9191 89
imp 9192 89
all 9193
spec 9171 1221 9172
imp 6188 2799
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 2764 6206
imp 6199 9201
imp 9202 89
imp 9200 9203
imp 9204 89
imp 9205 89
imp 2783 9206
imp 9207 89
imp 9208 89
imp 6155 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 6149 9214
imp 9215 6224
imp 9216 89
imp 9217 89
all 9218
spec 9171 1342 9172
* 650 262
= 9221 0
imp 9222 1600
* 1221 399
= 64 9224
imp 9225 89
imp 6311 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9222 89
imp 9232 6326
imp 6320 9233
imp 9234 89
imp 9231 9235
imp 9236 89
imp 9237 89
imp 9223 9238
imp 9239 89
imp 9240 89
imp 6280 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 6274 9246
imp 9247 6344
imp 9248 89
imp 9249 89
all 9250
= 9224 0
imp 9252 1600
* 1342 485
= 64 9254
imp 9255 89
imp 583 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9252 89
imp 9262 2366
imp 2360 9263
imp 9264 89
imp 9261 9265
imp 9266 89
imp 9267 89
imp 9253 9268
imp 9269 89
imp 9270 89
imp 2347 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 2342 9276
imp 9277 2384
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
* 537 127
spec 2390 9283 5557
spec 9282 1305 9284
+ 703 1
= 9286 0
imp 9287 89
all 9288
imp 9289 89
spec 2843 537 5557
+ 703 3404
+ 9292 1
+ 0 3404
= 9293 9294
imp 9295 89
all 9296
imp 9297 89
+ 650 5
+ 9299 1
+ 0 5
= 9300 9301
imp 9302 89
all 9303
imp 9304 89
+ 650 1
= 9306 0
imp 9307 89
all 9308
imp 9309 89
imp 9305 9310
+ 1221 5
+ 9312 1
= 9313 18
imp 9314 89
all 9315
imp 9316 89
= 5296 17
imp 9318 89
all 9319
imp 9320 89
imp 9317 9321
all 9322
spec 181 537 5557
spec 9323 0 9324
spec 9311 18 9325
= 143 9294
imp 9327 89
all 9328
imp 9329 89
= 9293 142
imp 9331 89
all 9332
imp 9333 89
+ 650 648
+ 9335 1
= 9336 262
imp 9337 89
all 9338
imp 9339 89
= 2618 5
imp 9341 89
all 9342
imp 9343 89
= 9336 5
imp 9345 89
all 9346
imp 9347 89
imp 9344 9348
imp 9340 9349
+ 0 18
+ 1221 1825
+ 9352 1
= 9353 17
imp 9354 89
all 9355
imp 9356 89
= 9353 5
imp 9358 89
all 9359
imp 9360 89
imp 123 9361
imp 9357 9362
all 9363
+ 537 18
spec 140 9365 5557
spec 9364 127 9366
spec 9350 9351 9367
= 9365 127
= 9292 1
imp 9370 9348
spec 125 9365 5557
spec 9371 127 9372
= 142 1
+ 5 127
= 9375 1
+ 537 5
+ 9377 17
+ 703 17
+ 9379 127
= 9380 1
+ 17 537
+ 5 9382
= 1 9292
+ 537 6025
+ 17 127
+ 703 9386
= 9387 1
+ 537 17
+ 5 9389
+ 17 1295
= 9391 25
+ 1 703
= 9286 9393
spec 15 537 5557
spec 9394 17 9395
refl 9390
law 9397
subst 9392 9389 9382 9396 9398
+ 703 25
+ 17 9286
= 9400 9401
+ 650 8
+ 5 9306
= 9403 9404
all 9405
spec 34 537 5557
spec 9406 5 9407
spec 9402 17 9408
subst 9388 9390 9383 9399 9409
= 9292 9286
= 128 4672
spec 15 17 5557
spec 9412 5 9413
refl 9365
law 9415
subst 9411 18 6025 9414 9416
subst 9370 9385 9383 9410 9417
subst 9384 9365 9383 9418 9416
+ 5 537
+ 9420 17
+ 17 703
+ 9422 127
= 9423 1
+ 9422 1
= 9425 9401
+ 127 8
= 174 9427
all 9428
spec 23 5 5557
spec 9429 537 9430
spec 9426 17 9431
subst 9424 9390 9383 9399 9432
= 9380 4672
spec 9394 5 9395
refl 9378
law 9436
subst 9434 9377 9420 9435 9437
subst 9381 9421 9383 9433 9438
subst 9381 9383 9365 9419 9439
= 9375 4672
imp 7312 3510
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 3305 6326
imp 6320 9447
imp 9448 89
imp 9446 9449
imp 9450 89
imp 9451 89
imp 3508 9452
imp 9453 89
imp 9454 89
imp 7299 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 6274 9460
imp 9461 7337
imp 9462 89
imp 6279 5791
imp 1301 6297
all 9465
all 9466
imp 9467 8035
imp 9468 89
imp 9469 89
imp 394 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 5867
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 5873 6326
imp 6320 9484
imp 9485 89
imp 9483 9486
imp 9487 89
imp 9488 89
imp 8019 9489
imp 9490 89
imp 9491 89
imp 9464 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 6274 9497
imp 6342 7907
imp 9499 89
imp 9498 9500
imp 9501 89
imp 9252 2262
imp 7430 9256
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9262 6423
imp 6417 9509
imp 9510 89
imp 9508 9511
imp 9512 89
imp 9513 89
imp 9503 9514
imp 9515 89
imp 9516 89
imp 7414 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 6371 9522
imp 9523 7455
imp 9524 89
imp 6376 5864
imp 6156 5864
imp 6070 6394
all 9528
all 9529
= 423 6077
imp 9531 89
all 9532
imp 9533 89
+ 6082 127
= 17 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9534 9540
imp 9541 89
imp 9542 89
imp 9530 9543
imp 9544 89
imp 9545 89
imp 394 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 6190
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 6200 6423
imp 6417 9560
imp 9561 89
imp 9559 9562
imp 9563 89
imp 9564 89
imp 9527 9565
imp 9566 89
imp 9567 89
imp 9526 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 6371 9573
imp 6439 5791
imp 9575 89
imp 9574 9576
imp 9577 89
imp 6408 7341
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 7347 6423
imp 6417 9584
imp 9585 89
imp 9583 9586
imp 9587 89
imp 9588 89
imp 5168 9589
imp 9590 89
imp 9591 89
imp 6377 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 6371 9597
imp 9598 6441
imp 9599 89
= 5 9286
imp 9600 9601
imp 9578 9602
imp 9525 9603
= 9254 0
imp 9605 2348
* 1305 537
= 64 9607
imp 9608 89
imp 7507 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9605 89
imp 9615 6828
imp 6822 9616
imp 9617 89
imp 9614 9618
imp 9619 89
imp 9620 89
imp 9606 9621
imp 9622 89
imp 9623 89
imp 7490 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 6776 9629
imp 9630 7533
imp 9631 89
imp 7552 7314
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 7320 6828
imp 6822 9638
imp 9639 89
imp 9637 9640
imp 9641 89
imp 9642 89
imp 7301 9643
imp 9644 89
imp 9645 89
imp 7536 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 6776 9651
imp 9652 7577
imp 9653 89
imp 6813 7461
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 7467 6828
imp 6822 9660
imp 9661 89
imp 9659 9662
imp 9663 89
imp 9664 89
imp 7459 9665
imp 9666 89
imp 9667 89
imp 6782 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 6776 9673
imp 9674 6846
imp 9675 89
imp 9676 3561
imp 9654 9677
imp 9632 9678
all 9679
= 9607 0
imp 9681 2348
* 1334 703
= 64 9683
imp 9684 89
imp 7624 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9681 89
imp 9691 6955
imp 6949 9692
imp 9693 89
imp 9690 9694
imp 9695 89
imp 9696 89
imp 9682 9697
imp 9698 89
imp 9699 89
imp 7610 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 6903 9705
imp 9706 7646
imp 9707 89
imp 7663 7432
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 7438 6955
imp 6949 9714
imp 9715 89
imp 9713 9716
imp 9717 89
imp 9718 89
imp 7416 9719
imp 9720 89
imp 9721 89
imp 7649 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 6903 9727
imp 9728 7685
imp 9729 89
imp 7907 1600
= 64 703
imp 9732 89
imp 6940 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 8254 6955
imp 6949 9739
imp 9740 89
imp 9738 9741
imp 9742 89
imp 9743 89
imp 9731 9744
imp 9745 89
imp 9746 89
imp 6909 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 6903 9752
imp 9753 6973
imp 9754 89
imp 9755 3561
imp 9730 9756
imp 9708 9757
all 9758
all 9759
imp 7015 2348
imp 707 7033
all 9762
all 9763
imp 9764 2586
imp 9765 89
imp 9766 89
imp 394 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 7510
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 7516 7062
imp 7056 9781
imp 9782 89
imp 9780 9783
imp 9784 89
imp 9785 89
imp 7493 9786
imp 9787 89
imp 9788 89
imp 9761 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 7010 9794
imp 7078 2262
imp 9796 89
imp 9795 9797
imp 9798 89
imp 7015 2262
imp 742 7033
all 9801
all 9802
imp 9803 761
imp 9804 89
imp 9805 89
imp 394 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 7554
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 7560 7062
imp 7056 9820
imp 9821 89
imp 9819 9822
imp 9823 89
imp 9824 89
imp 7538 9825
imp 9826 89
imp 9827 89
imp 9800 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 7010 9833
imp 7078 1600
imp 9835 89
imp 9834 9836
imp 9837 89
imp 7047 2799
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 2764 7062
imp 7056 9844
imp 9845 89
imp 9843 9846
imp 9847 89
imp 9848 89
imp 2783 9849
imp 9850 89
imp 9851 89
imp 7016 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 7010 9857
imp 9858 7080
imp 9859 89
imp 9860 3561
imp 9838 9861
imp 9799 9862
all 9863
all 9864
all 9865
imp 207 9866
imp 5873 9867
= 59 6281
imp 9869 89
all 9870
imp 9871 89
= 1 6158
imp 2335 9873
imp 9872 9874
all 9875
imp 9876 89
imp 7056 9877
imp 9878 89
+ 6281 1
= 9880 51
imp 9881 89
all 9882
imp 9883 89
imp 9884 2348
v n26
* 5 9886
s 9887
+ 9888 1
= 9889 405
imp 9890 89
all 9891
imp 9892 89
+ 410 9887
= 142 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
imp 9893 9899
imp 9900 89
imp 329 9901
imp 707 9902
all 9903
all 9904
imp 9905 2586
imp 9906 89
imp 9907 89
imp 394 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 3488
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
= 379 6281
imp 9922 89
all 9923
imp 9924 89
* 6281 1
= 9926 5
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 3456 9931
imp 9925 9932
imp 9933 89
imp 9921 9934
imp 9935 89
imp 9936 89
imp 3486 9937
imp 9938 89
imp 9939 89
imp 9885 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9879 9945
imp 9879 89
imp 9947 2262
imp 9948 89
imp 9946 9949
imp 9950 89
imp 9884 2262
imp 742 9902
all 9953
all 9954
imp 9955 761
imp 9956 89
imp 9957 89
imp 394 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 3510
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 3305 9931
imp 9925 9972
imp 9973 89
imp 9971 9974
imp 9975 89
imp 9976 89
imp 3508 9977
imp 9978 89
imp 9979 89
imp 9952 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9879 9985
imp 9947 1600
imp 9987 89
imp 9986 9988
imp 9989 89
imp 9884 1600
imp 536 9902
all 9992
all 9993
imp 9994 572
imp 9995 89
imp 9996 89
imp 394 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 2799
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 2764 9931
imp 9925 10011
imp 10012 89
imp 10010 10013
imp 10014 89
imp 10015 89
imp 2783 10016
imp 10017 89
imp 10018 89
imp 9991 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 9879 10024
imp 9947 206
imp 10026 89
imp 10025 10027
imp 10028 89
imp 10029 3561
imp 9990 10030
imp 9951 10031
all 10032
all 10033
all 10034
imp 207 10035
imp 3485 10036
all 10037
spec 3610 1334 5557
spec 10038 703 10039
spec 9868 142 10040
= 6074 1221
imp 10042 89
all 10043
imp 10044 89
imp 10045 5791
= 5296 1342
imp 10047 89
all 10048
imp 10049 89
= 8331 1297
imp 8386 8994
imp 10052 89
imp 10053 89
imp 8534 10054
imp 10055 89
imp 10056 89
imp 10051 10057
imp 10058 89
imp 10059 89
all 10060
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
imp 10050 10071
imp 10072 89
imp 10046 10073
imp 10074 89
= 5697 1305
imp 10076 89
all 10077
imp 10078 89
= 6110 1342
imp 10080 89
all 10081
imp 10082 89
imp 10083 206
= 8427 5302
= 184 6281
imp 10086 89
all 10087
imp 10088 89
imp 10089 670
all 10090
all 10091
s 5917
* 10093 5
s 10094
= 674 10095
imp 10096 89
all 10097
imp 10098 89
* 1 10095
+ 10100 262
= 17 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10099 10106
imp 10107 89
imp 10108 89
imp 10092 10109
imp 10110 89
imp 10111 89
imp 394 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 8477
imp 10121 89
imp 10122 89
imp 10085 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10079 10137
imp 10138 89
imp 10084 10139
imp 10140 89
imp 10141 250
imp 10079 10142
= 25 1334
imp 10144 89
all 10145
imp 10146 89
= 6740 17
imp 10148 89
all 10149
imp 10150 89
imp 10151 206
= 1219 5703
= 184 6378
imp 10154 89
all 10155
imp 10156 89
imp 10157 670
all 10158
all 10159
s 6158
* 10161 5
s 10162
= 674 10163
imp 10164 89
all 10165
imp 10166 89
* 1 10163
+ 10168 262
= 17 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10167 10174
imp 10175 89
imp 10176 89
imp 10160 10177
imp 10178 89
imp 10179 89
imp 394 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 1874
imp 10189 89
imp 10190 89
imp 10153 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10147 10205
imp 10206 89
imp 10152 10207
imp 10208 89
imp 10209 250
imp 10147 10210
all 10211
spec 3615 1221 5557
spec 10212 650 10213
spec 10143 703 10214
mp 10050 10215 5557
mp 10075 10216 5557
mp 7726 7731 10217
mp 7722 10218 7768
intro 10219
mp 5835 10041 10220
= 0 142
= 246 262
imp 10223 89
all 10224
imp 10225 89
spec 7729 142 7730
= 1283 1652
imp 10228 89
all 10229
imp 10230 89
+ 1657 485
= 17 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10231 10237
imp 10238 89
imp 10239 89
imp 1649 10240
imp 10241 89
imp 10242 89
imp 394 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 1614 7871
imp 10252 89
imp 10253 89
imp 394 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 250
spec 1865 485 5557
spec 10263 142 10264
mp 10251 10265 5557
mp 10226 10227 10266
refl 142
law 10268
subst 4193 142 0 5557 10269
mp 10222 10267 10270
intro 10271
mp 2764 10221 10272
spec 9760 1 10273
spec 9680 537 10274
spec 9604 5 10275
mp 9249 10276 5557
mp 9502 10277 5557
mp 9463 10278 5557
refl 42
law 10280
subst 9441 1 9377 10279 10281
subst 9376 9378 9365 9440 10282
imp 5149 2348
imp 7270 7341
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 7350
imp 10290 89
imp 10291 89
imp 10284 10292
imp 10293 89
imp 10294 89
imp 7254 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 6274 10300
imp 10301 7296
imp 10302 89
imp 6279 1288
* 9221 399
= 10305 0
imp 10306 1288
imp 654 6297
all 10308
all 10309
imp 10310 4181
imp 10311 89
imp 10312 89
imp 394 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
* 9224 485
= 64 10322
imp 10323 89
imp 10321 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10306 89
imp 10330 6326
imp 6320 10331
imp 10332 89
imp 10329 10333
imp 10334 89
imp 10335 89
imp 10307 10336
imp 10337 89
imp 10338 89
imp 10304 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 6274 10344
imp 6342 2348
imp 10346 89
imp 10345 10347
imp 10348 89
imp 6376 3304
= 10322 0
imp 10351 3304
imp 1225 6394
all 10353
all 10354
imp 10355 5269
imp 10356 89
imp 10357 89
imp 394 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
* 9254 537
= 64 10367
imp 10368 89
imp 10366 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10351 89
imp 10375 6423
imp 6417 10376
imp 10377 89
imp 10374 10378
imp 10379 89
imp 10380 89
imp 10352 10381
imp 10382 89
imp 10383 89
imp 10350 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 6371 10389
imp 6439 1288
imp 10391 89
imp 10390 10392
imp 10393 89
= 142 8
imp 7484 10395
imp 9525 10396
imp 10394 10397
imp 6781 5149
= 10367 0
imp 10400 5149
imp 1646 6799
all 10402
all 10403
= 423 1652
imp 10405 89
all 10406
imp 10407 89
+ 1657 127
= 17 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
imp 10404 10417
imp 10418 89
imp 10419 89
imp 394 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
* 9607 703
= 64 10429
imp 10430 89
imp 10428 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10400 89
imp 10437 6828
imp 6822 10438
imp 10439 89
imp 10436 10440
imp 10441 89
imp 10442 89
imp 10401 10443
imp 10444 89
imp 10445 89
imp 10399 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 6776 10451
imp 6844 3304
imp 10453 89
imp 10452 10454
imp 10455 89
imp 9605 2262
imp 7552 9609
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 9618
imp 10463 89
imp 10464 89
imp 10457 10465
imp 10466 89
imp 10467 89
imp 7536 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 6776 10473
imp 10474 7577
imp 10475 89
imp 6813 9733
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 8254 6828
imp 6822 10482
imp 10483 89
imp 10481 10484
imp 10485 89
imp 10486 89
imp 9731 10487
imp 10488 89
imp 10489 89
imp 6782 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 6776 10495
imp 10496 6846
imp 10497 89
= 262 8
imp 10498 10499
imp 10476 10500
imp 10456 10501
all 10502
= 10429 0
imp 10504 2348
* 9683 650
= 64 10506
imp 10507 89
imp 7624 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10504 89
imp 10514 6955
imp 6949 10515
imp 10516 89
imp 10513 10517
imp 10518 89
imp 10519 89
imp 10505 10520
imp 10521 89
imp 10522 89
imp 7610 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 6903 10528
imp 10529 7646
imp 10530 89
imp 9681 2262
imp 7663 9685
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 9694
imp 10538 89
imp 10539 89
imp 10532 10540
imp 10541 89
imp 10542 89
imp 7649 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 6903 10548
imp 10549 7685
imp 10550 89
imp 6940 5825
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 5835 6955
imp 6949 10557
imp 10558 89
imp 10556 10559
imp 10560 89
imp 10561 89
imp 5792 10562
imp 10563 89
imp 10564 89
imp 6909 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 6903 10570
imp 10571 6973
imp 10572 89
imp 10573 3561
imp 10551 10574
imp 10531 10575
all 10576
all 10577
* 703 142
= 10579 0
imp 10580 89
* 9683 142
= 10582 0
imp 10583 2348
* 1297 650
* 10585 262
= 64 10586
imp 10587 89
imp 9775 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10583 89
imp 10594 7062
imp 7056 10595
imp 10596 89
imp 10593 10597
imp 10598 89
imp 10599 89
imp 10584 10600
imp 10601 89
imp 10602 89
imp 9761 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 7010 10608
imp 10609 9797
imp 10610 89
= 9683 0
imp 10612 2262
= 64 10585
imp 10614 89
imp 9814 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10612 89
imp 10621 7062
imp 7056 10622
imp 10623 89
imp 10620 10624
imp 10625 89
imp 10626 89
imp 10613 10627
imp 10628 89
imp 10629 89
imp 9800 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 7010 10635
imp 10636 9836
imp 10637 89
imp 10638 9861
imp 10611 10639
all 10640
all 10641
all 10642
imp 207 10643
imp 9232 10644
spec 10038 10579 10039
spec 10645 262 10646
= 0 10579
= 246 9221
imp 10649 89
all 10650
imp 10651 89
spec 7729 10579 7730
= 246 1221
imp 10654 89
all 10655
imp 10656 89
* 1221 5
= 246 10658
imp 10659 89
all 10660
imp 10661 89
imp 250 10662
imp 10657 10663
spec 606 703 5557
spec 10664 142 10665
mp 7726 10666 10217
mp 10226 10667 10266
mp 10652 10653 10668
= 1 9221
refl 10579
law 10671
subst 10670 10579 0 5557 10672
mp 10648 10669 10673
intro 10674
mp 10581 10647 10675
= 0 262
= 246 399
imp 10678 89
all 10679
imp 10680 89
spec 7729 262 7730
= 6578 1308
imp 10683 89
all 10684
imp 10685 89
+ 1313 537
= 17 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 10686 10692
imp 10693 89
imp 10694 89
imp 1304 10695
imp 10696 89
imp 10697 89
imp 394 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 6592 9543
imp 10707 89
imp 10708 89
imp 394 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 250
spec 1865 650 5557
spec 10718 262 10719
mp 10706 10720 5557
mp 10681 10682 10721
refl 262
law 10723
subst 3578 262 0 5557 10724
mp 10677 10722 10725
intro 10726
mp 3305 10676 10727
spec 10578 127 10728
spec 10503 1 10729
spec 10398 17 10730
imp 1600 3304
imp 10366 3958
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 3485 6423
imp 6417 10738
imp 10739 89
imp 10737 10740
imp 10741 89
imp 10742 89
imp 10732 10743
imp 10744 89
imp 10745 89
imp 10350 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 6371 10751
imp 10752 10392
imp 10753 89
* 10579 262
= 1 10305
+ 1342 1297
= 184 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 670
all 10762
all 10763
+ 650 1305
s 10765
* 10766 5
s 10767
= 5231 10768
imp 10769 89
all 10770
imp 10771 89
* 1 10768
+ 10773 703
= 17 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10772 10779
imp 10780 89
imp 10781 89
imp 10764 10782
imp 10783 89
imp 10784 89
imp 394 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
+ 537 1221
s 10794
+ 10795 1
= 10796 1221
imp 10797 89
all 10798
imp 10799 89
imp 10800 5791
= 5296 10794
imp 10802 89
all 10803
imp 10804 89
+ 1221 1334
= 8331 10806
+ 5302 5917
= 184 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 670
all 10813
all 10814
+ 1334 5703
s 10816
* 10817 5
s 10818
= 674 10819
imp 10820 89
all 10821
imp 10822 89
* 1 10819
+ 10824 262
= 17 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10823 10830
imp 10831 89
imp 10832 89
imp 10815 10833
imp 10834 89
imp 10835 89
imp 394 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 10054
imp 10845 89
imp 10846 89
imp 10807 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10805 10861
imp 10862 89
imp 10801 10863
imp 10864 89
+ 703 1342
s 10866
+ 10867 1
= 10868 1342
imp 10869 89
all 10870
imp 10871 89
imp 10872 5864
= 5697 10866
imp 10874 89
all 10875
imp 10876 89
= 8427 10757
+ 5703 6158
= 184 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 670
all 10884
all 10885
+ 1297 5793
s 10887
* 10888 5
s 10889
= 674 10890
imp 10891 89
all 10892
imp 10893 89
* 1 10890
+ 10895 262
= 17 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10894 10901
imp 10902 89
imp 10903 89
imp 10886 10904
imp 10905 89
imp 10906 89
imp 394 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
* 59 1334
= 10916 17
imp 10917 89
imp 772 10918
imp 10919 89
imp 10920 89
imp 8474 10921
imp 10922 89
imp 10923 89
imp 10915 10924
imp 10925 89
imp 10926 89
imp 10878 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10877 10941
imp 10942 89
imp 10873 10943
imp 10944 89
= 6578 1617
imp 10946 89
all 10947
imp 10948 89
+ 1622 537
= 17 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10949 10955
imp 10956 89
imp 10957 89
imp 1614 10958
imp 10959 89
imp 10960 89
imp 394 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
= 5231 6077
imp 10970 89
all 10971
imp 10972 89
+ 6082 703
= 17 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10973 10979
imp 10980 89
imp 10981 89
imp 6592 10982
imp 10983 89
imp 10984 89
imp 394 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
+ 1305 5302
= 184 10994
imp 10995 89
all 10996
imp 10997 89
imp 10998 670
all 10999
all 11000
s 10806
* 11002 5
s 11003
= 423 11004
imp 11005 89
all 11006
imp 11007 89
* 1 11004
+ 11009 127
= 17 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11008 11015
imp 11016 89
imp 11017 89
imp 11001 11018
imp 11019 89
imp 11020 89
imp 394 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
= 10305 1
imp 11029 11030
imp 10993 11031
imp 10969 11032
imp 10945 11033
+ 10766 1
= 11035 1305
imp 11036 89
all 11037
imp 11038 89
imp 11039 6156
= 5785 10765
imp 11041 89
all 11042
imp 11043 89
+ 5302 127
= 11045 10994
+ 5793 6281
= 184 11047
imp 11048 89
all 11049
imp 11050 89
imp 11051 670
all 11052
all 11053
s 10808
* 11055 5
s 11056
= 674 11057
imp 11058 89
all 11059
imp 11060 89
* 1 11057
+ 11062 262
= 17 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11061 11068
imp 11069 89
imp 11070 89
imp 11054 11071
imp 11072 89
imp 11073 89
imp 394 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
= 261 10095
imp 11083 89
all 11084
imp 11085 89
+ 10100 142
= 17 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11086 11092
imp 11093 89
imp 11094 89
imp 10092 11095
imp 11096 89
imp 11097 89
imp 394 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
* 59 1297
= 11107 17
imp 11108 89
imp 772 11109
imp 11110 89
imp 11111 89
imp 11106 11112
imp 11113 89
imp 11114 89
imp 11082 11115
imp 11116 89
imp 11117 89
imp 11046 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11044 11132
imp 11133 89
imp 11040 11134
imp 11135 89
= 5231 1345
imp 11137 89
all 11138
imp 11139 89
+ 1350 703
= 17 11141
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 11140 11146
imp 11147 89
imp 11148 89
imp 1341 11149
imp 11150 89
imp 11151 89
imp 394 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
= 261 6113
imp 11161 89
all 11162
imp 11163 89
+ 6118 142
= 17 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11164 11170
imp 11171 89
imp 11172 89
imp 6686 11173
imp 11174 89
imp 11175 89
imp 394 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
= 184 10816
imp 11185 89
all 11186
imp 11187 89
imp 11188 670
all 11189
all 11190
s 10757
* 11192 5
s 11193
= 423 11194
imp 11195 89
all 11196
imp 11197 89
* 1 11194
+ 11199 127
= 17 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 11198 11205
imp 11206 89
imp 11207 89
imp 11191 11208
imp 11209 89
imp 11210 89
imp 394 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
* 9224 5
= 11220 1
imp 11219 11221
imp 11184 11222
imp 11160 11223
imp 11136 11224
all 11225
+ 11002 1
= 11227 1334
imp 11228 89
all 11229
imp 11230 89
imp 11231 7300
= 5908 10806
imp 11233 89
all 11234
imp 11235 89
+ 5703 127
= 11237 10816
+ 5917 6378
= 184 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 670
all 11244
all 11245
s 10879
* 11247 5
s 11248
= 674 11249
imp 11250 89
all 11251
imp 11252 89
* 1 11249
+ 11254 262
= 17 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11253 11260
imp 11261 89
imp 11262 89
imp 11246 11263
imp 11264 89
imp 11265 89
imp 394 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
= 261 10163
imp 11275 89
all 11276
imp 11277 89
+ 10168 142
= 17 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11278 11284
imp 11285 89
imp 11286 89
imp 10160 11287
imp 11288 89
imp 11289 89
imp 394 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
* 59 5302
= 11299 17
imp 11300 89
imp 772 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
imp 11306 89
imp 11274 11307
imp 11308 89
imp 11309 89
imp 11238 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11236 11324
imp 11325 89
imp 11232 11326
imp 11327 89
imp 8335 6252
imp 11329 89
imp 11330 89
imp 394 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
= 184 10887
imp 11340 89
all 11341
imp 11342 89
imp 11343 670
all 11344
all 11345
s 10994
* 11347 5
s 11348
= 423 11349
imp 11350 89
all 11351
imp 11352 89
* 1 11349
+ 11354 127
= 17 11355
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
imp 11353 11360
imp 11361 89
imp 11362 89
imp 11346 11363
imp 11364 89
imp 11365 89
imp 394 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
* 1342 17
* 11375 5
= 11376 1
imp 11374 11377
imp 11339 11378
imp 1333 11379
imp 11328 11380
all 11381
all 11382
+ 11192 1
= 11384 1297
imp 11385 89
all 11386
imp 11387 89
imp 11388 2348
= 6150 10757
imp 11390 89
all 11391
imp 11392 89
+ 5793 127
= 11394 10887
+ 6158 6783
= 184 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 670
all 11401
all 11402
s 11047
* 11404 5
s 11405
= 674 11406
imp 11407 89
all 11408
imp 11409 89
* 1 11406
+ 11411 262
= 17 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
imp 11410 11417
imp 11418 89
imp 11419 89
imp 11403 11420
imp 11421 89
imp 11422 89
imp 394 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
= 184 6783
imp 11432 89
all 11433
imp 11434 89
imp 11435 670
all 11436
all 11437
s 6281
* 11439 5
s 11440
= 261 11441
imp 11442 89
all 11443
imp 11444 89
* 1 11441
+ 11446 142
= 17 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 11445 11452
imp 11453 89
imp 11454 89
imp 11438 11455
imp 11456 89
imp 11457 89
imp 394 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 11466 3825
imp 11467 89
imp 11468 89
imp 11431 11469
imp 11470 89
imp 11471 89
imp 11395 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11393 11486
imp 11487 89
imp 11389 11488
imp 11489 89
= 423 10819
imp 11491 89
all 11492
imp 11493 89
+ 10824 127
= 17 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 11494 11500
imp 11501 89
imp 11502 89
imp 10815 11503
imp 11504 89
imp 11505 89
imp 394 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11514 3888
imp 8386 11515
imp 6616 11516
imp 11490 11517
all 11518
all 11519
all 11520
+ 1305 262
s 11522
+ 11523 1
= 11524 262
imp 11525 89
all 11526
imp 11527 89
imp 11528 2348
= 2618 11522
imp 11530 89
all 11531
imp 11532 89
+ 5302 537
= 3757 11534
+ 6281 1305
= 184 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 670
all 11541
all 11542
+ 5917 1221
s 11544
* 11545 5
s 11546
= 674 11547
imp 11548 89
all 11549
imp 11550 89
* 1 11547
+ 11552 262
= 17 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11551 11558
imp 11559 89
imp 11560 89
imp 11543 11561
imp 11562 89
imp 11563 89
imp 394 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 3828
imp 11573 89
imp 11574 89
imp 11535 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11533 11589
imp 11590 89
imp 11529 11591
imp 11592 89
+ 5703 703
= 184 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 670
all 11599
all 11600
+ 1297 485
s 11602
* 11603 5
s 11604
= 423 11605
imp 11606 89
all 11607
imp 11608 89
* 1 11605
+ 11610 127
= 17 11611
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 11609 11616
imp 11617 89
imp 11618 89
imp 11601 11619
imp 11620 89
imp 11621 89
imp 394 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 11630 3888
imp 738 11631
imp 6710 11632
imp 11593 11633
all 11634
all 11635
all 11636
all 11637
spec 3897 485 5557
spec 11638 650 11639
spec 11521 703 11640
spec 11383 142 11641
spec 11226 262 11642
spec 11034 399 11643
= 7 1342
imp 11645 89
all 11646
imp 11647 89
imp 11648 5864
= 8427 142
imp 1444 10924
imp 11651 89
imp 11652 89
imp 11650 11653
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
imp 11664 89
all 11665
imp 11666 89
imp 7155 11667
imp 11668 89
imp 11649 11669
imp 11670 89
+ 485 650
= 1342 1
+ 650 485
+ 1 1221
= 5296 11675
spec 15 650 5557
spec 11676 485 11677
+ 1221 537
= 1 11679
refl 11674
law 11681
subst 11680 11674 1221 5557 11682
subst 11673 11674 11672 11678 11683
subst 11671 1221 11672 11684 5557
mp 10865 11644 11685
mp 10251 11686 5557
mp 10706 11687 5557
imp 1018 670
all 11689
all 11690
s 3639
= 8321 11692
imp 11693 89
all 11694
imp 11695 89
* 1 11692
+ 11697 650
= 17 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 11696 11703
imp 11704 89
imp 11705 89
imp 11691 11706
imp 11707 89
imp 11708 89
imp 394 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
subst 11717 1221 11672 11684 5557
mp 10793 11688 11718
refl 10755
law 11720
subst 10756 10755 399 11719 11721
subst 10754 399 10755 11722 5557
mp 10349 10731 11723
mp 9249 11724 5557
mp 10303 11725 5557
subst 9374 42 9365 10283 11726
subst 3725 127 9365 11727 7842
mp 9369 9373 11728
mp 9334 9368 11729
+ 3404 1
= 11731 9294
imp 11732 89
all 11733
imp 11734 89
= 143 3404
imp 11736 89
all 11737
imp 11738 89
= 2618 648
imp 11740 89
all 11741
imp 11742 89
+ 648 1
= 11744 5
imp 11745 89
all 11746
imp 11747 89
imp 11748 9344
imp 11743 11749
= 1290 17
imp 11751 89
all 11752
imp 11753 89
imp 123 7116
imp 11754 11755
all 11756
spec 140 127 5557
spec 11757 18 11758
spec 11750 9351 11759
= 127 18
imp 9374 9344
spec 125 127 5557
spec 11762 18 11763
imp 7385 3958
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 10740
imp 11770 89
imp 11771 89
imp 4105 11772
imp 11773 89
imp 11774 89
imp 7369 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 6371 11780
imp 11781 7411
imp 11782 89
imp 11783 89
imp 10262 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 6376 1288
imp 654 6394
all 11791
all 11792
imp 11793 4181
imp 11794 89
imp 11795 89
imp 394 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 3958
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 10740
imp 11810 89
imp 11811 89
imp 4201 11812
imp 11813 89
imp 11814 89
imp 11790 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 6371 11820
imp 6439 2348
imp 11822 89
imp 11821 11823
imp 11824 89
imp 11825 89
imp 10717 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 6686 7140
imp 11832 89
imp 11833 89
imp 394 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 10754 89
imp 11842 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
= 11674 1221
= 1615 1342
+ 6111 1
= 11851 6238
imp 11852 89
all 11853
imp 11854 89
+ 6243 1297
= 17 11856
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 11855 11861
imp 11862 89
imp 11863 89
imp 6235 11864
imp 11865 89
imp 11866 89
imp 394 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
+ 6236 1
= 11876 6867
imp 11877 89
all 11878
imp 11879 89
+ 6872 5302
= 17 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11880 11886
imp 11887 89
imp 11888 89
imp 6864 11889
imp 11890 89
imp 11891 89
imp 394 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
= 1343 1305
= 11679 1342
= 423 6238
imp 11903 89
all 11904
imp 11905 89
+ 6243 127
= 17 11907
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 11906 11912
imp 11913 89
imp 11914 89
imp 8335 11915
imp 11916 89
imp 11917 89
imp 394 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 1600 5149
imp 10428 3958
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 3485 6828
imp 6822 11933
imp 11934 89
imp 11932 11935
imp 11936 89
imp 11937 89
imp 11927 11938
imp 11939 89
imp 11940 89
imp 10399 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 6776 11946
imp 11947 10454
imp 11948 89
imp 11949 89
imp 11926 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 6781 3304
imp 1225 6799
all 11957
all 11958
imp 11959 5269
imp 11960 89
imp 11961 89
imp 394 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 3958
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 11935
imp 11976 89
imp 11977 89
imp 10732 11978
imp 11979 89
imp 11980 89
imp 11956 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 6776 11986
imp 6844 1288
imp 11988 89
imp 11987 11989
imp 11990 89
imp 11991 89
imp 11842 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 1341 7925
imp 11998 89
imp 11999 89
imp 394 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 7552 3958
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 11935
imp 12014 89
imp 12015 89
imp 3945 12016
imp 12017 89
imp 12018 89
imp 7536 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 6776 12024
imp 12025 7577
imp 12026 89
imp 12027 89
imp 12008 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
= 142 128
imp 12033 12034
imp 11997 12035
imp 11955 12036
imp 11902 12037
imp 11901 12038
imp 11900 12039
imp 8443 6297
all 12041
all 12042
+ 6865 1
= 12044 8449
imp 12045 89
all 12046
imp 12047 89
+ 8454 5703
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12048 12054
imp 12055 89
imp 12056 89
imp 12043 12057
imp 12058 89
imp 12059 89
imp 394 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
= 1306 1334
+ 1342 703
= 12070 1305
= 423 6867
imp 12072 89
all 12073
imp 12074 89
+ 6872 127
= 17 12076
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
imp 12075 12081
imp 12082 89
imp 12083 89
imp 8362 12084
imp 12085 89
imp 12086 89
imp 394 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 6908 7458
imp 1600 7458
imp 1611 6926
all 12098
all 12099
imp 12100 7871
imp 12101 89
imp 12102 89
imp 394 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 3958
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 3485 6955
imp 6949 12117
imp 12118 89
imp 12116 12119
imp 12120 89
imp 12121 89
imp 12097 12122
imp 12123 89
imp 12124 89
imp 12096 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 6903 12130
imp 6971 5149
imp 12132 89
imp 12131 12133
imp 12134 89
imp 12135 89
imp 12095 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 7624 3958
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 12119
imp 12147 89
imp 12148 89
imp 4105 12149
imp 12150 89
imp 12151 89
imp 7610 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 6903 12157
imp 12158 7646
imp 12159 89
imp 12160 89
imp 11926 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 1304 8035
imp 12167 89
imp 12168 89
imp 394 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 7663 3958
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 12119
imp 12183 89
imp 12184 89
imp 3945 12185
imp 12186 89
imp 12187 89
imp 7649 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 6903 12193
imp 12194 7685
imp 12195 89
imp 12196 89
imp 12177 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 10499
imp 12166 12203
imp 12141 12204
imp 12071 12205
imp 12069 12206
imp 12068 12207
all 12208
imp 10089 6394
all 12210
all 12211
+ 8447 1
= 12213 10095
imp 12214 89
all 12215
imp 12216 89
+ 10100 5793
= 17 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12217 12223
imp 12224 89
imp 12225 89
imp 12212 12226
imp 12227 89
imp 12228 89
imp 394 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
= 6075 1297
+ 1305 650
= 12239 1334
= 423 8449
imp 12241 89
all 12242
imp 12243 89
+ 8454 127
= 17 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 12244 12250
imp 12251 89
imp 12252 89
imp 8446 12253
imp 12254 89
imp 12255 89
imp 394 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 7015 1288
imp 654 7033
all 12266
all 12267
imp 12268 4181
imp 12269 89
imp 12270 89
imp 394 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 3958
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 3485 7062
imp 7056 12285
imp 12286 89
imp 12284 12287
imp 12288 89
imp 12289 89
imp 4201 12290
imp 12291 89
imp 12292 89
imp 12265 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 7010 12298
imp 7078 2348
imp 12300 89
imp 12299 12301
imp 12302 89
imp 12303 89
imp 12264 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 9775 3958
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 12287
imp 12315 89
imp 12316 89
imp 4105 12317
imp 12318 89
imp 12319 89
imp 9761 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 7010 12325
imp 12326 9797
imp 12327 89
imp 12328 89
imp 12095 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 9814 3958
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 12287
imp 12340 89
imp 12341 89
imp 3945 12342
imp 12343 89
imp 12344 89
imp 9800 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 7010 12350
imp 12351 9836
imp 12352 89
imp 12353 89
imp 10717 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 3561
imp 12334 12360
imp 12309 12361
imp 12240 12362
imp 12238 12363
imp 12237 12364
all 12365
all 12366
imp 10157 6799
all 12368
all 12369
+ 10093 1
= 12371 10163
imp 12372 89
all 12373
imp 12374 89
+ 10168 5917
= 17 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12375 12381
imp 12382 89
imp 12383 89
imp 12370 12384
imp 12385 89
imp 12386 89
imp 394 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
= 6111 5302
= 423 10095
imp 12397 89
all 12398
imp 12399 89
+ 10100 127
= 17 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 12400 12406
imp 12407 89
imp 12408 89
imp 10092 12409
imp 12410 89
imp 12411 89
imp 394 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 9884 1288
imp 654 9902
all 12422
all 12423
imp 12424 4181
imp 12425 89
imp 12426 89
imp 394 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12435 3958
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 3485 9931
imp 9925 12441
imp 12442 89
imp 12440 12443
imp 12444 89
imp 12445 89
imp 4201 12446
imp 12447 89
imp 12448 89
imp 12421 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 9879 12454
imp 9947 2348
imp 12456 89
imp 12455 12457
imp 12458 89
imp 12459 89
imp 12420 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 9916 3958
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 12443
imp 12471 89
imp 12472 89
imp 4105 12473
imp 12474 89
imp 12475 89
imp 9885 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 9879 12481
imp 12482 9949
imp 12483 89
imp 12484 89
imp 12264 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 9966 3958
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 12443
imp 12496 89
imp 12497 89
imp 3945 12498
imp 12499 89
imp 12500 89
imp 9952 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 9879 12506
imp 12507 9988
imp 12508 89
imp 12509 89
imp 4103 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 3561
imp 12490 12516
imp 12465 12517
imp 10051 12518
imp 12396 12519
imp 12395 12520
all 12521
all 12522
all 12523
imp 11435 6926
all 12525
all 12526
+ 10161 1
= 12528 11441
imp 12529 89
all 12530
imp 12531 89
+ 11446 6158
= 17 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12532 12538
imp 12539 89
imp 12540 89
imp 12527 12541
imp 12542 89
imp 12543 89
imp 394 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
= 6236 5703
= 648 5302
= 423 10163
imp 12555 89
all 12556
imp 12557 89
+ 10168 127
= 17 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 12558 12564
imp 12565 89
imp 12566 89
imp 10160 12567
imp 12568 89
imp 12569 89
imp 394 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
= 59 6378
imp 12579 89
all 12580
imp 12581 89
= 1 6281
imp 2335 12583
imp 12582 12584
all 12585
imp 12586 89
imp 9925 12587
imp 12588 89
+ 6378 1
= 12590 51
imp 12591 89
all 12592
imp 12593 89
imp 12594 1288
v n27
* 5 12596
s 12597
+ 12598 1
= 12599 405
imp 12600 89
all 12601
imp 12602 89
+ 410 12597
= 142 12604
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 12603 12609
imp 12610 89
imp 329 12611
imp 654 12612
all 12613
all 12614
imp 12615 4181
imp 12616 89
imp 12617 89
imp 394 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 3958
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
= 379 6378
imp 12632 89
all 12633
imp 12634 89
* 6378 1
= 12636 5
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 3485 12641
imp 12635 12642
imp 12643 89
imp 12631 12644
imp 12645 89
imp 12646 89
imp 4201 12647
imp 12648 89
imp 12649 89
imp 12595 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12589 12655
imp 12589 89
imp 12657 2348
imp 12658 89
imp 12656 12659
imp 12660 89
imp 12661 89
imp 12578 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12594 2348
imp 707 12612
all 12669
all 12670
imp 12671 2586
imp 12672 89
imp 12673 89
imp 394 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 3958
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 12644
imp 12688 89
imp 12689 89
imp 4105 12690
imp 12691 89
imp 12692 89
imp 12668 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12589 12698
imp 12657 2262
imp 12700 89
imp 12699 12701
imp 12702 89
imp 12703 89
imp 4192 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12594 2262
imp 742 12612
all 12711
all 12712
imp 12713 761
imp 12714 89
imp 12715 89
imp 394 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 3958
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 12644
imp 12730 89
imp 12731 89
imp 3945 12732
imp 12733 89
imp 12734 89
imp 12710 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12589 12740
imp 12657 1600
imp 12742 89
imp 12741 12743
imp 12744 89
imp 12745 89
imp 4103 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 12751 3561
imp 12709 12752
imp 12667 12753
imp 12554 12754
imp 12553 12755
imp 12552 12756
all 12757
all 12758
all 12759
all 12760
= 184 6910
imp 12762 89
all 12763
imp 12764 89
imp 12765 7033
all 12766
all 12767
+ 11439 1
s 6378
* 12770 5
s 12771
= 12769 12772
imp 12773 89
all 12774
imp 12775 89
* 1 12772
+ 12777 6281
= 17 12778
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
imp 12776 12783
imp 12784 89
imp 12785 89
imp 12768 12786
imp 12787 89
imp 12788 89
imp 394 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
= 263 5793
= 59 6783
imp 12799 89
all 12800
imp 12801 89
= 1 6378
imp 2335 12803
imp 12802 12804
all 12805
imp 12806 89
imp 12635 12807
imp 12808 89
+ 6783 1
= 12810 51
imp 12811 89
all 12812
imp 12813 89
imp 12814 1288
v n28
* 5 12816
s 12817
+ 12818 1
= 12819 405
imp 12820 89
all 12821
imp 12822 89
+ 410 12817
= 142 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12823 12829
imp 12830 89
imp 329 12831
imp 654 12832
all 12833
all 12834
imp 12835 4181
imp 12836 89
imp 12837 89
imp 394 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 3958
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
= 379 6783
imp 12852 89
all 12853
imp 12854 89
* 6783 1
= 12856 5
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 3485 12861
imp 12855 12862
imp 12863 89
imp 12851 12864
imp 12865 89
imp 12866 89
imp 4201 12867
imp 12868 89
imp 12869 89
imp 12815 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12809 12875
imp 12809 89
imp 12877 2348
imp 12878 89
imp 12876 12879
imp 12880 89
imp 12881 89
imp 5280 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12814 2348
imp 707 12832
all 12889
all 12890
imp 12891 2586
imp 12892 89
imp 12893 89
imp 394 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 3958
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 12864
imp 12908 89
imp 12909 89
imp 4105 12910
imp 12911 89
imp 12912 89
imp 12888 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12809 12918
imp 12877 2262
imp 12920 89
imp 12919 12921
imp 12922 89
imp 12923 89
imp 4192 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12814 2262
imp 742 12832
all 12931
all 12932
imp 12933 761
imp 12934 89
imp 12935 89
imp 394 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12944 3958
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 12864
imp 12950 89
imp 12951 89
imp 3945 12952
imp 12953 89
imp 12954 89
imp 12930 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12809 12960
imp 12877 1600
imp 12962 89
imp 12961 12963
imp 12964 89
imp 12965 89
imp 4103 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 3561
imp 12929 12972
imp 12887 12973
imp 649 12974
imp 12798 12975
imp 12797 12976
all 12977
all 12978
all 12979
all 12980
all 12981
= 184 7017
imp 12983 89
all 12984
imp 12985 89
imp 12986 9902
all 12987
all 12988
s 6783
* 12990 5
s 12991
= 5231 12992
imp 12993 89
all 12994
imp 12995 89
* 1 12992
+ 12997 703
= 17 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12996 13003
imp 13004 89
imp 13005 89
imp 12989 13006
imp 13007 89
imp 13008 89
imp 394 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
= 59 6910
imp 13018 89
all 13019
imp 13020 89
= 1 6783
imp 2335 13022
imp 13021 13023
all 13024
imp 13025 89
imp 12855 13026
imp 13027 89
+ 6910 1
= 13029 51
imp 13030 89
all 13031
imp 13032 89
imp 13033 1288
v n29
* 5 13035
s 13036
+ 13037 1
= 13038 405
imp 13039 89
all 13040
imp 13041 89
+ 410 13036
= 142 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 13042 13048
imp 13049 89
imp 329 13050
imp 654 13051
all 13052
all 13053
imp 13054 4181
imp 13055 89
imp 13056 89
imp 394 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 3958
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
= 379 6910
imp 13071 89
all 13072
imp 13073 89
* 6910 1
= 13075 5
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 3485 13080
imp 13074 13081
imp 13082 89
imp 13070 13083
imp 13084 89
imp 13085 89
imp 4201 13086
imp 13087 89
imp 13088 89
imp 13034 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13028 13094
imp 13028 89
imp 13096 2348
imp 13097 89
imp 13095 13098
imp 13099 89
imp 13100 89
imp 5280 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13033 2348
imp 707 13051
all 13108
all 13109
imp 13110 2586
imp 13111 89
imp 13112 89
imp 394 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 3958
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 13083
imp 13127 89
imp 13128 89
imp 4105 13129
imp 13130 89
imp 13131 89
imp 13107 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13028 13137
imp 13096 2262
imp 13139 89
imp 13138 13140
imp 13141 89
imp 13142 89
imp 4192 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13033 2262
imp 742 13051
all 13150
all 13151
imp 13152 761
imp 13153 89
imp 13154 89
imp 394 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 3958
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 13083
imp 13169 89
imp 13170 89
imp 3945 13171
imp 13172 89
imp 13173 89
imp 13149 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13028 13179
imp 13096 1600
imp 13181 89
imp 13180 13182
imp 13183 89
imp 13184 89
imp 4103 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 3561
imp 13148 13191
imp 13106 13192
imp 649 13193
imp 5256 13194
imp 13017 13195
all 13196
all 13197
all 13198
all 13199
all 13200
all 13201
imp 1646 12612
all 13203
all 13204
imp 13205 5244
imp 13206 89
imp 13207 89
imp 394 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
= 59 7017
imp 13217 89
all 13218
imp 13219 89
= 1 6910
imp 2335 13221
imp 13220 13222
all 13223
imp 13224 89
imp 13074 13225
imp 13226 89
+ 7017 1
= 13228 51
imp 13229 89
all 13230
imp 13231 89
imp 13232 1288
v n30
* 5 13234
s 13235
+ 13236 1
= 13237 405
imp 13238 89
all 13239
imp 13240 89
+ 410 13235
= 142 13242
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 13241 13247
imp 13248 89
imp 329 13249
imp 654 13250
all 13251
all 13252
imp 13253 4181
imp 13254 89
imp 13255 89
imp 394 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 3958
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
= 379 7017
imp 13270 89
all 13271
imp 13272 89
* 7017 1
= 13274 5
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 3485 13279
imp 13273 13280
imp 13281 89
imp 13269 13282
imp 13283 89
imp 13284 89
imp 4201 13285
imp 13286 89
imp 13287 89
imp 13233 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13227 13293
imp 13227 89
imp 13295 2348
imp 13296 89
imp 13294 13297
imp 13298 89
imp 13299 89
imp 5280 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13232 2348
imp 707 13250
all 13307
all 13308
imp 13309 2586
imp 13310 89
imp 13311 89
imp 394 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 3958
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 13282
imp 13326 89
imp 13327 89
imp 4105 13328
imp 13329 89
imp 13330 89
imp 13306 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13227 13336
imp 13295 2262
imp 13338 89
imp 13337 13339
imp 13340 89
imp 13341 89
imp 4192 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 13232 2262
imp 742 13250
all 13349
all 13350
imp 13351 761
imp 13352 89
imp 13353 89
imp 394 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 3958
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 13367 13282
imp 13368 89
imp 13369 89
imp 3945 13370
imp 13371 89
imp 13372 89
imp 13348 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13227 13378
imp 13295 1600
imp 13380 89
imp 13379 13381
imp 13382 89
imp 13383 89
imp 4103 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 3561
imp 13347 13390
imp 13305 13391
imp 649 13392
imp 5256 13393
imp 13216 13394
all 13395
all 13396
all 13397
all 13398
all 13399
all 13400
all 13401
spec 5472 1334 5557
mp 6274 13403 5557
spec 13402 1305 13404
spec 13202 1342 13405
spec 12982 1221 13406
spec 12761 650 13407
spec 12524 485 13408
spec 12367 127 13409
spec 12209 17 13410
spec 12040 5 13411
mp 11875 13412 5557
mp 11850 13413 5557
mp 11849 13414 5557
imp 7458 1288
imp 10321 7461
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 7467 6326
imp 6320 13422
imp 13423 89
imp 13421 13424
imp 13425 89
imp 13426 89
imp 13416 13427
imp 13428 89
imp 13429 89
imp 10304 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 6274 13435
imp 13436 10347
imp 13437 89
imp 13438 89
imp 10993 13439
imp 13440 89
spec 11846 399 5557
mp 10993 5557 5557
mp 13438 13443 5557
intro 13444
mp 13441 13442 13445
intro 13446
mp 11848 13415 13447
imp 10303 89
imp 10706 13449
imp 13450 89
spec 11829 262 5557
mp 10706 5557 5557
mp 10303 13453 5557
intro 13454
mp 13451 13452 13455
intro 13456
mp 11831 13448 13457
imp 9463 89
imp 10251 13459
imp 13460 89
spec 11787 142 5557
mp 10251 5557 5557
mp 9463 13463 5557
intro 13464
mp 13461 13462 13465
intro 13466
mp 11789 13458 13467
mp 11761 11764 13468
mp 11739 11760 13469
= 18 9351
= 3404 1
imp 13472 11748
spec 125 18 5557
spec 13473 9351 13474
= 1 9294
= 9294 1
+ 0 6025
spec 3 6025 5557
= 9294 2
refl 9351
law 13481
subst 13480 18 6025 9414 13482
subst 13477 13478 6025 13479 13483
subst 13476 9351 6025 13484 13482
subst 13472 6025 9351 13485 9414
mp 13471 13475 13486
mp 11735 13470 13487
mp 9330 11730 13488
mp 9298 9326 13489
mp 9290 9291 13490
mp 7907 5557 13491
intro 13492
gen 13493
mp 9251 9285 13494
intro 13495
dne 13496
mp 7458 5557 13497
intro 13498
gen 13499
mp 9219 9220 13500
intro 13501
dne 13502
mp 5149 5557 13503
intro 13504
gen 13505
mp 9194 9195 13506
intro 13507
dne 13508
mp 3304 5557 13509
intro 13510
gen 13511
mp 9146 9173 13512
intro 13513
dne 13514
mp 1288 5557 13515
intro 13516
gen 13517
mp 9121 9122 13518
intro 13519
dne 13520
mp 2348 5557 13521
intro 13522
gen 13523
mp 9118 9119 13524
intro 13525
dne 13526
mp 2262 5557 13527
intro 13528
gen 13529
mp 9118 9119 13530
intro 13531
dne 13532
mp 1600 5557 13533
intro 13534
gen 13535
mp 1908 5557 13536
intro 13537
dne 13538
intro 13539
intro 13540
gen 13541
gen 13542
intro 13543
intro 13544
intro 13545
intro 13546
gen 13547
gen 13548
gen 13549
gen 13550
gen 13551
mp 5553 9116 13552
intro 13553
imp 1722 5227
all 13555
all 13556
= 5231 1728
imp 13558 89
all 13559
imp 13560 89
+ 1733 703
= 17 13562
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 13561 13567
imp 13568 89
imp 13569 89
imp 13557 13570
imp 13571 89
imp 13572 89
imp 394 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 5462
all 13582
all 13583
all 13584
all 13585
all 13586
all 13587
all 13588
imp 5470 13589
all 13590
imp 398 3328
all 13592
all 13593
= 5231 381
imp 13595 89
all 13596
imp 13597 89
+ 386 703
= 17 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 89
imp 13594 13607
imp 13608 89
imp 13609 89
imp 394 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
= 379 703
imp 13619 89
all 13620
imp 13621 89
= 59 650
imp 13623 89
all 13624
imp 13625 89
imp 2335 8565
imp 13626 13627
all 13628
imp 13629 89
imp 13622 13630
imp 13631 89
= 9306 51
imp 13633 89
all 13634
imp 13635 89
imp 13636 1288
* 5 1297
s 13638
+ 13639 1
= 13640 405
imp 13641 89
all 13642
imp 13643 89
+ 410 13638
= 142 13645
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
imp 13644 13650
imp 13651 89
imp 329 13652
imp 654 13653
all 13654
all 13655
imp 13656 4181
imp 13657 89
imp 13658 89
imp 394 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 3958
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
* 650 1
= 13673 5
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 3485 13678
imp 5284 13679
imp 13680 89
imp 13672 13681
imp 13682 89
imp 13683 89
imp 4201 13684
imp 13685 89
imp 13686 89
imp 13637 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13632 13692
imp 13632 89
imp 13694 2348
imp 13695 89
imp 13693 13696
imp 13697 89
imp 13698 89
imp 5280 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13636 2348
imp 707 13653
all 13706
all 13707
imp 13708 2586
imp 13709 89
imp 13710 89
imp 394 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 3958
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 13681
imp 13725 89
imp 13726 89
imp 4105 13727
imp 13728 89
imp 13729 89
imp 13705 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13632 13735
imp 13694 2262
imp 13737 89
imp 13736 13738
imp 13739 89
imp 13740 89
imp 4192 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13636 2262
imp 742 13653
all 13748
all 13749
imp 13750 761
imp 13751 89
imp 13752 89
imp 394 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 3958
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 13681
imp 13767 89
imp 13768 89
imp 3945 13769
imp 13770 89
imp 13771 89
imp 13747 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13632 13777
imp 13694 1600
imp 13779 89
imp 13778 13780
imp 13781 89
imp 13782 89
imp 4103 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13788 3561
imp 13746 13789
imp 13704 13790
imp 649 13791
imp 5256 13792
imp 13618 13793
all 13794
all 13795
all 13796
all 13797
all 13798
all 13799
all 13800
ind 5470
= 127 1
= 0 13
imp 1514 13741
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 1514 5452
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 206
spec 3991 485 5557
spec 13815 5 13816
imp 1181 5368
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
= 2618 0
imp 13823 89
all 13824
imp 13825 89
spec 2843 142 5557
+ 1825 1
= 13828 0
imp 13829 89
all 13830
imp 13831 89
= 2618 1825
imp 13833 89
all 13834
imp 13835 89
= 1290 3745
imp 13837 89
all 13838
imp 13839 89
+ 3745 1
= 13841 5
imp 13842 89
all 13843
imp 13844 89
imp 13845 7116
imp 13840 13846
= 3306 17
imp 13848 89
all 13849
imp 13850 89
= 3306 5
imp 13852 89
all 13853
imp 13854 89
imp 123 13855
imp 13851 13856
all 13857
spec 140 142 5557
spec 13858 648 13859
spec 13847 0 13860
+ 262 0
+ 13862 1
= 13863 1825
imp 13864 89
all 13865
imp 13866 89
= 2618 13862
imp 13868 89
all 13869
imp 13870 89
+ 399 0
= 1290 13872
imp 13873 89
all 13874
imp 13875 89
+ 13872 1
= 13877 5
imp 13878 89
all 13879
imp 13880 89
imp 13881 7116
imp 13876 13882
+ 142 0
spec 13858 13884 13859
spec 13883 648 13885
= 142 13884
= 262 1
imp 13888 7116
spec 125 142 5557
spec 13889 13884 13890
= 1 13862
add0 142
law 13893
refl 13884
law 13895
subst 13892 13884 142 13894 13896
mp 13887 13891 13897
mp 13871 13886 13898
= 13828 1825
imp 13900 89
all 13901
imp 13902 89
= 13877 3745
imp 13904 89
all 13905
imp 13906 89
imp 13845 13881
imp 13907 13908
+ 485 0
+ 13910 1
= 13911 17
imp 13912 89
all 13913
imp 13914 89
= 13911 5
imp 13916 89
all 13917
imp 13918 89
imp 123 13919
imp 13915 13920
all 13921
spec 140 13884 5557
spec 13922 648 13923
spec 13909 648 13924
= 2 142
imp 13926 89
all 13927
imp 13928 89
= 2618 262
imp 13930 89
all 13931
imp 13932 89
= 1290 399
imp 13934 89
all 13935
imp 13936 89
+ 399 5
= 13877 13938
imp 13939 89
all 13940
imp 13941 89
imp 112 13942
imp 13937 13943
= 3306 485
imp 13945 89
all 13946
imp 13947 89
+ 485 17
+ 13949 1
+ 485 5
= 13950 13951
imp 13952 89
all 13953
imp 13954 89
imp 123 13955
imp 13948 13956
all 13957
= 5486 127
imp 13959 89
all 13960
imp 13961 89
+ 9389 1
= 13963 150
imp 13964 89
all 13965
imp 13966 89
imp 123 13967
imp 13962 13968
all 13969
all 13970
spec 159 142 5557
spec 13971 142 13972
spec 13958 0 13973
spec 13944 127 13974
spec 107 142 5557
mp 13933 13975 13976
spec 112 127 5557
mp 13929 13977 13978
mp 13867 13925 13979
= 648 648
= 1825 1
imp 13982 13845
spec 125 648 5557
spec 13983 648 13984
refl 648
law 13986
mp 13981 13985 13987
mp 13903 13980 13988
mp 13867 13899 13989
mp 13836 13861 13990
= 648 0
spec 13983 0 13984
= 1290 0
imp 13994 89
all 13995
imp 13996 89
spec 2843 262 5557
= 5559 51
imp 13999 89
all 14000
imp 14001 89
= 1283 6
imp 14003 89
all 14004
imp 14005 89
imp 14006 13855
spec 835 262 5557
spec 14007 0 14008
= 263 51
= 480 1
= 1283 5
imp 14012 89
all 14013
imp 14014 89
imp 14011 14015
spec 125 263 5557
spec 14016 51 14017
imp 398 5227
all 14019
all 14020
imp 14021 436
imp 14022 89
imp 14023 89
imp 394 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 448
spec 450 485 5557
spec 14033 399 14034
mp 13618 14035 5557
subst 14011 399 51 14036 5557
mp 14010 14018 14037
mp 14002 14009 14038
mp 13997 13998 14039
subst 13982 262 0 14040 5557
subst 13982 648 0 14041 13987
mp 13992 13993 14042
mp 13832 13991 14043
mp 13826 13827 14044
subst 13822 142 0 14045 5557
mp 13809 13817 14046
subst 2336 5 0 14047 6457
= 0 2
imp 1514 13783
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
spec 13815 1 13816
imp 1181 5410
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
= 143 0
imp 14061 89
all 14062
imp 14063 89
spec 2843 127 5557
+ 142 262
+ 14066 1
= 14067 0
imp 14068 89
all 14069
imp 14070 89
= 143 14066
imp 14072 89
all 14073
imp 14074 89
+ 262 399
= 2618 14076
imp 14077 89
all 14078
imp 14079 89
+ 14076 1
= 14081 5
imp 14082 89
all 14083
imp 14084 89
imp 14085 9344
imp 14080 14086
+ 127 142
spec 11757 14088 11758
spec 14087 0 14089
+ 13884 1
= 14091 14066
imp 14092 89
all 14093
imp 14094 89
= 143 13884
imp 14096 89
all 14097
imp 14098 89
= 13863 5
imp 14100 89
all 14101
imp 14102 89
imp 14103 9344
imp 13871 14104
+ 127 0
spec 11757 14106 11758
spec 14105 14088 14107
= 127 14106
spec 11762 14106 11763
= 1 13884
add0 127
law 14112
refl 14106
law 14114
subst 14111 14106 127 14113 14115
mp 14109 14110 14116
mp 14099 14108 14117
= 14067 14066
imp 14119 89
all 14120
imp 14121 89
= 13863 14076
imp 14123 89
all 14124
imp 14125 89
imp 14085 14103
imp 14126 14127
= 13877 17
imp 14129 89
all 14130
imp 14131 89
imp 123 13881
imp 14132 14133
all 14134
spec 140 14106 5557
spec 14135 14088 14136
spec 14128 14088 14137
= 2 262
imp 14139 89
all 14140
imp 14141 89
= 143 142
imp 14143 89
all 14144
imp 14145 89
= 13863 982
imp 14147 89
all 14148
imp 14149 89
imp 112 14150
imp 13933 14151
+ 399 17
+ 14153 1
= 14154 13938
imp 14155 89
all 14156
imp 14157 89
imp 123 14158
imp 13937 14159
all 14160
= 3306 127
imp 14162 89
all 14163
imp 14164 89
= 13950 150
imp 14166 89
all 14167
imp 14168 89
imp 123 14169
imp 14165 14170
all 14171
all 14172
spec 159 127 5557
spec 14173 127 14174
spec 14161 0 14175
spec 14152 142 14176
spec 107 127 5557
mp 14146 14177 14178
spec 112 142 5557
mp 14142 14179 14180
mp 14095 14138 14181
= 14088 14088
= 14066 1
imp 14184 14085
spec 125 14088 5557
spec 14185 14088 14186
refl 14088
law 14188
mp 14183 14187 14189
mp 14122 14182 14190
mp 14095 14118 14191
mp 14075 14090 14192
= 14088 0
spec 14185 0 14186
= 1 1825
+ 1 262
= 2618 14197
spec 15 142 5557
spec 14198 127 14199
subst 14196 648 14088 14200 13987
subst 14184 648 0 14041 14201
mp 14194 14195 14202
mp 14071 14193 14203
mp 14064 14065 14204
subst 14060 127 0 14205 5557
mp 14054 14055 14206
subst 4882 1 0 14207 9063
+ 0 0
= 1 14209
add0 0
law 14211
refl 14209
law 14213
subst 14210 14209 0 14212 14214
subst 14049 0 1 14208 14215
subst 13804 0 5 14048 14216
imp 1514 13699
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
spec 13815 17 13816
imp 5300 3304
imp 1225 5318
all 14225
all 14226
imp 14227 5269
imp 14228 89
imp 14229 89
imp 394 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 3958
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 5350
imp 14244 89
imp 14245 89
imp 10732 14246
imp 14247 89
imp 14248 89
imp 14224 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 5295 14254
imp 5363 1288
imp 14256 89
imp 14255 14257
imp 14258 89
imp 14259 89
imp 1181 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
subst 14265 262 0 14040 5557
mp 14222 14223 14266
subst 13803 0 8 14217 14267
intro 14268
intro 14269
intro 14270
intro 14271
intro 14272
intro 14273
gen 14274
gen 14275
gen 14276
gen 14277
gen 14278
gen 14279
gen 14280
mp 13801 13802 14281
* 5 1334
s 14283
+ 14284 1
= 14285 405
imp 14286 89
all 14287
imp 14288 89
+ 410 14283
= 142 14290
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 14289 14295
imp 14296 89
imp 329 14297
imp 1611 14298
all 14299
all 14300
imp 14301 7871
imp 14302 89
imp 14303 89
imp 394 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 611 13653
all 14315
all 14316
imp 14317 629
imp 14318 89
imp 14319 89
imp 394 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
spec 2395 537 5557
spec 14331 485 14332
spec 251 1 5557
imp 1338 13653
all 14335
all 14336
imp 14337 7925
imp 14338 89
imp 14339 89
imp 394 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 250
imp 611 5318
all 14350
all 14351
imp 14352 629
imp 14353 89
imp 14354 89
imp 394 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 250
all 14364
spec 644 703 5557
spec 5621 703 5626
mp 5619 14367 5628
mp 5284 5557 5557
intro 14369
intro 14370
mp 5294 5557 14371
intro 14372
dne 14373
mp 5284 14368 14374
mp 7726 14366 14375
spec 14365 537 14376
spec 14349 1 14377
mp 14312 14378 5557
mp 250 14334 14379
= 142 3404
imp 6156 206
= 246 1342
imp 14383 89
all 14384
imp 14385 89
= 7 1305
imp 14387 89
all 14388
imp 14389 89
* 1342 5
+ 14391 1
= 14392 703
imp 14393 89
imp 14390 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14386 14399
imp 14400 89
imp 14382 14401
imp 14402 89
imp 14403 89
all 14404
= 2855 650
imp 14406 89
imp 945 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 599 14412
imp 14413 89
imp 3066 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
spec 3074 485 5557
spec 14419 650 14420
= 262 648
imp 7300 206
= 7 1334
imp 14424 89
all 14425
imp 14426 89
* 1305 5
+ 14428 1
= 14429 703
imp 14430 89
imp 14427 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 7752 14436
imp 14437 89
imp 14423 14438
imp 14439 89
imp 14440 89
all 14441
spec 14419 1221 14420
= 399 1825
imp 7415 206
= 246 1334
imp 14446 89
all 14447
imp 14448 89
= 7 1297
imp 14450 89
all 14451
imp 14452 89
* 1334 5
+ 14454 1
= 14455 703
imp 14456 89
imp 14453 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 14449 14462
imp 14463 89
imp 14445 14464
imp 14465 89
imp 14466 89
all 14467
spec 14419 1342 14420
= 485 3745
imp 7430 3958
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 10740
imp 14476 89
imp 14477 89
imp 3945 14478
imp 14479 89
imp 14480 89
imp 7414 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 6371 14486
imp 14487 7455
imp 14488 89
imp 14489 89
imp 4103 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
all 14496
imp 4192 3984
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
spec 4001 17 5557
spec 14505 1305 14506
= 537 3418
imp 4103 12028
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
spec 14505 1334 14506
= 703 3858
imp 4103 12197
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
spec 14505 1297 14506
= 650 3410
= 1221 1
+ 17 262
+ 127 399
= 14529 1
+ 8 648
+ 18 1825
= 14532 1
+ 5 142
+ 14534 4672
+ 14528 14534
= 14536 9393
imp 4192 12161
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 6908 6156
imp 1600 6156
imp 6106 6926
all 14545
all 14546
imp 14547 7140
imp 14548 89
imp 14549 89
imp 394 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 3958
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 12119
imp 14564 89
imp 14565 89
imp 14544 14566
imp 14567 89
imp 14568 89
imp 14543 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 6903 14574
imp 6971 5864
imp 14576 89
imp 14575 14577
imp 14578 89
imp 14579 89
imp 11926 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 7015 7300
imp 1600 7300
imp 6232 7033
all 14588
all 14589
imp 14590 11915
imp 14591 89
imp 14592 89
imp 394 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 3958
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 12287
imp 14607 89
imp 14608 89
imp 14587 14609
imp 14610 89
imp 14611 89
imp 14586 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 7010 14617
imp 7078 6156
imp 14619 89
imp 14618 14620
imp 14621 89
imp 14622 89
imp 12095 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 5280 12354
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
= 650 14197
imp 14633 14634
imp 14628 14635
imp 1649 10417
imp 14637 89
imp 14638 89
imp 394 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 12510
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
+ 1 399
= 5 14653
imp 14652 14654
imp 12490 14655
all 14656
= 5302 0
imp 14658 1288
= 246 5703
imp 14660 89
all 14661
imp 14662 89
= 7 5793
imp 14664 89
all 14665
imp 14666 89
* 5703 262
+ 14668 1
= 14669 1305
imp 14670 89
imp 14667 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14663 14676
imp 14677 89
imp 14659 14678
imp 14679 89
= 5703 0
imp 14681 206
= 246 5793
imp 14683 89
all 14684
imp 14685 89
= 7 5917
imp 14687 89
all 14688
imp 14689 89
* 5793 5
+ 14691 1
= 14692 1334
imp 14693 89
imp 14690 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14686 14699
imp 14700 89
imp 14682 14701
imp 14702 89
imp 12420 12704
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 772 12746
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 4973
imp 14708 14714
all 14715
all 14716
imp 14703 14717
imp 6903 14718
= 5793 0
imp 14720 206
= 246 5917
imp 14722 89
all 14723
imp 14724 89
= 7 6158
imp 14726 89
all 14727
imp 14728 89
* 5917 5
+ 14730 1
= 14731 17
imp 14732 89
imp 14729 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14725 14738
imp 14739 89
imp 14721 14740
imp 14741 89
imp 4103 12924
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 772 12966
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14752 4973
imp 14747 14753
all 14754
all 14755
imp 14742 14756
imp 7010 14757
all 14758
spec 5011 5302 5557
spec 14759 1342 14760
spec 14719 142 14761
mp 6776 14762 5557
mp 14680 14763 5557
spec 14657 703 14764
spec 14636 5 14765
mp 14585 14766 5557
mp 14542 14767 5557
subst 5289 703 14534 14768 7102
+ 14528 1
= 14536 14770
imp 6908 5864
imp 1600 5864
imp 6070 6926
all 14774
all 14775
imp 14776 9543
imp 14777 89
imp 14778 89
imp 394 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 3958
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 12119
imp 14793 89
imp 14794 89
imp 14773 14795
imp 14796 89
imp 14797 89
imp 14772 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 6903 14803
imp 6971 5791
imp 14805 89
imp 14804 14806
imp 14807 89
imp 14808 89
imp 11842 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 7015 6156
imp 6106 7033
all 14816
all 14817
imp 14818 7140
imp 14819 89
imp 14820 89
imp 394 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 3958
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14834 12287
imp 14835 89
imp 14836 89
imp 14544 14837
imp 14838 89
imp 14839 89
imp 14815 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 7010 14845
imp 7078 5864
imp 14847 89
imp 14846 14848
imp 14849 89
imp 14850 89
imp 11926 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 4192 12354
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
+ 1 142
= 703 14862
imp 14861 14863
imp 14856 14864
imp 12095 12485
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 5280 12510
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
= 5 14197
imp 14875 14876
imp 14870 14877
all 14878
imp 14658 2348
* 5703 142
+ 14881 1
= 14882 1342
imp 14883 89
imp 14667 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14663 14889
imp 14890 89
imp 14880 14891
imp 14892 89
= 14692 1305
imp 14894 89
imp 14690 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14686 14900
imp 14901 89
imp 14682 14902
imp 14903 89
imp 12264 12704
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
imp 14909 14714
all 14910
all 14911
imp 14904 14912
imp 6903 14913
spec 14759 1221 14760
spec 14914 127 14915
mp 6776 14916 5557
mp 14893 14917 5557
spec 14879 537 14918
spec 14865 1 14919
mp 14814 14920 5557
mp 14522 14921 5557
subst 8565 537 4672 14922 8567
refl 14535
law 14924
subst 14771 4672 537 14923 14925
subst 14537 14534 703 14769 14926
+ 5 14088
+ 1 14928
= 1 14536
= 14536 1
+ 1 14088
+ 5 14932
+ 5 128
= 9427 14934
all 14935
spec 34 5 5557
spec 14936 1 14937
spec 32 14088 14938
+ 142 4672
+ 5 14940
+ 262 14534
+ 17 14942
= 14943 25
= 14942 1
+ 1 648
+ 5 1825
= 14947 8
refl 14946
law 14949
subst 14948 648 14088 14200 14950
+ 262 8
+ 5 2618
= 14952 14953
+ 399 8
+ 5 1290
= 14955 14956
all 14957
spec 34 142 5557
spec 14958 1 14959
spec 14954 127 14960
subst 14945 14946 14932 14951 14961
refl 14941
law 14963
subst 14944 14940 14932 14962 14964
+ 17 2618
= 14770 14966
spec 9429 142 9430
spec 14967 4672 14968
subst 14931 14941 14933 14965 14969
subst 14931 14933 14929 14939 14970
subst 14930 14535 14929 14971 14925
+ 13 14088
+ 6025 1
= 14974 31
spec 23 1 5557
spec 22 5 14976
spec 14975 14088 14977
+ 13 648
+ 6025 1825
= 14980 14974
refl 14979
law 14982
subst 14981 648 14088 14200 14983
+ 1 1825
= 14532 14985
= 25 42
spec 15 5 5557
spec 14987 1 14988
refl 14531
law 14990
subst 14986 8 13 14989 14991
subst 14533 14979 14973 14984 14992
subst 14533 14973 14929 14978 14993
subst 14533 14929 14535 14972 14994
subst 14533 14535 3410 14927 14995
= 14653 14532
imp 6908 1288
imp 654 6926
all 14999
all 15000
imp 15001 4181
imp 15002 89
imp 15003 89
imp 394 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 15012 3958
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 12119
imp 15018 89
imp 15019 89
imp 4201 15020
imp 15021 89
imp 15022 89
imp 14998 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 6903 15028
imp 6971 2348
imp 15030 89
imp 15029 15031
imp 15032 89
imp 15033 89
imp 5280 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
= 263 485
= 8321 8449
imp 15041 89
all 15042
imp 15043 89
+ 8454 650
= 17 15045
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 15044 15050
imp 15051 89
imp 15052 89
imp 12043 15053
imp 15054 89
imp 15055 89
imp 394 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
= 8421 10095
imp 15065 89
all 15066
imp 15067 89
+ 10100 1221
= 17 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 15068 15074
imp 15075 89
imp 15076 89
imp 12212 15077
imp 15078 89
imp 15079 89
imp 394 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
= 480 537
= 1825 399
imp 7015 3304
imp 1225 7033
all 15092
all 15093
imp 15094 5269
imp 15095 89
imp 15096 89
imp 394 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 3958
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15110 12287
imp 15111 89
imp 15112 89
imp 10732 15113
imp 15114 89
imp 15115 89
imp 15091 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 7010 15121
imp 7078 1288
imp 15123 89
imp 15122 15124
imp 15125 89
imp 15126 89
imp 14647 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 5280 12304
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
= 127 25
imp 14861 15138
imp 15137 15139
imp 15132 15140
imp 15090 15141
imp 15089 15142
imp 15088 15143
= 6074 10163
imp 15145 89
all 15146
imp 15147 89
+ 10168 1342
= 17 15149
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
imp 15148 15154
imp 15155 89
imp 15156 89
imp 12370 15157
imp 15158 89
imp 15159 89
imp 394 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
= 711 703
= 3745 485
imp 9884 5149
imp 1646 9902
all 15172
all 15173
imp 15174 10417
imp 15175 89
imp 15176 89
imp 394 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 15185 3958
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 12443
imp 15191 89
imp 15192 89
imp 11927 15193
imp 15194 89
imp 15195 89
imp 15171 15196
imp 15197 89
imp 15198 89
all 15199
imp 15200 89
imp 9879 15201
imp 9947 3304
imp 15203 89
imp 15202 15204
imp 15205 89
imp 15206 89
imp 10262 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 14647 12485
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 14875 10395
imp 15217 15218
imp 15212 15219
imp 15170 15220
imp 15169 15221
imp 15168 15222
all 15223
= 6110 11441
imp 15225 89
all 15226
imp 15227 89
+ 11446 1305
= 17 15229
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 15228 15234
imp 15235 89
imp 15236 89
imp 12527 15237
imp 15238 89
imp 15239 89
imp 394 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
= 675 650
= 3418 537
imp 12008 12662
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 10262 12704
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 14647 12746
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 3561
imp 15260 15266
imp 15255 15267
imp 15250 15268
imp 15249 15269
imp 15248 15270
all 15271
all 15272
= 6740 12772
imp 15274 89
all 15275
imp 15276 89
+ 12777 1334
= 17 15278
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15277 15283
imp 15284 89
imp 15285 89
imp 12768 15286
imp 15287 89
imp 15288 89
imp 394 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
= 1229 1221
imp 12177 12882
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 12008 12924
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 12972
imp 15303 15309
imp 6508 15310
imp 15298 15311
imp 15297 15312
all 15313
all 15314
all 15315
= 11851 12992
imp 15317 89
all 15318
imp 15319 89
+ 12997 1297
= 17 15321
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 15320 15326
imp 15327 89
imp 15328 89
imp 12989 15329
imp 15330 89
imp 15331 89
imp 394 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
= 1650 1342
= 648 650
imp 10717 13101
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
imp 15347 13192
imp 15342 15348
imp 15341 15349
imp 15340 15350
all 15351
all 15352
all 15353
all 15354
= 184 9886
imp 15356 89
all 15357
imp 15358 89
imp 15359 12612
all 15360
all 15361
s 6910
* 15363 5
s 15364
= 11876 15365
imp 15366 89
all 15367
imp 15368 89
* 1 15365
+ 15370 5302
= 17 15371
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
imp 15369 15376
imp 15377 89
imp 15378 89
imp 15362 15379
imp 15380 89
imp 15381 89
imp 394 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
= 263 1305
imp 15391 13393
imp 15390 15392
all 15393
all 15394
all 15395
all 15396
all 15397
= 184 12596
imp 15399 89
all 15400
imp 15401 89
imp 15402 12832
all 15403
all 15404
s 7017
* 15406 5
s 15407
= 5231 15408
imp 15409 89
all 15410
imp 15411 89
* 1 15408
+ 15413 703
= 17 15414
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15412 15419
imp 15420 89
imp 15421 89
imp 15405 15422
imp 15423 89
imp 15424 89
imp 394 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
= 59 9886
imp 15434 89
all 15435
imp 15436 89
= 1 7017
imp 2335 15438
imp 15437 15439
all 15440
imp 15441 89
imp 13273 15442
imp 15443 89
+ 9886 1
= 15445 51
imp 15446 89
all 15447
imp 15448 89
imp 15449 1288
v n31
* 5 15451
s 15452
+ 15453 1
= 15454 405
imp 15455 89
all 15456
imp 15457 89
+ 410 15452
= 142 15459
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 15458 15464
imp 15465 89
imp 329 15466
imp 654 15467
all 15468
all 15469
imp 15470 4181
imp 15471 89
imp 15472 89
imp 394 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 3958
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
= 379 9886
imp 15487 89
all 15488
imp 15489 89
* 9886 1
= 15491 5
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 3485 15496
imp 15490 15497
imp 15498 89
imp 15486 15499
imp 15500 89
imp 15501 89
imp 4201 15502
imp 15503 89
imp 15504 89
imp 15450 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15444 15510
imp 15444 89
imp 15512 2348
imp 15513 89
imp 15511 15514
imp 15515 89
imp 15516 89
imp 5280 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15449 2348
imp 707 15467
all 15524
all 15525
imp 15526 2586
imp 15527 89
imp 15528 89
imp 394 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15537 3958
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 15499
imp 15543 89
imp 15544 89
imp 4105 15545
imp 15546 89
imp 15547 89
imp 15523 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15444 15553
imp 15512 2262
imp 15555 89
imp 15554 15556
imp 15557 89
imp 15558 89
imp 4192 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15449 2262
imp 742 15467
all 15566
all 15567
imp 15568 761
imp 15569 89
imp 15570 89
imp 394 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 3958
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 15499
imp 15585 89
imp 15586 89
imp 3945 15587
imp 15588 89
imp 15589 89
imp 15565 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15444 15595
imp 15512 1600
imp 15597 89
imp 15596 15598
imp 15599 89
imp 15600 89
imp 4103 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 3561
imp 15564 15607
imp 15522 15608
imp 649 15609
imp 5256 15610
imp 15433 15611
all 15612
all 15613
all 15614
all 15615
all 15616
all 15617
spec 15618 485 5557
spec 15398 262 15619
spec 15355 142 15620
spec 15316 127 15621
spec 15273 17 15622
spec 15224 5 15623
spec 15144 1 15624
mp 15064 15625 5557
= 1 537
refl 485
law 15628
subst 15627 485 480 5557 15629
= 480 208
imp 14658 3304
* 5703 399
+ 15633 1
= 15634 1334
imp 15635 89
imp 14667 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 14663 15641
imp 15642 89
imp 15632 15643
imp 15644 89
* 5302 480
= 1306 15646
* 5703 711
= 6075 15648
= 14692 1297
imp 15650 89
imp 14690 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 14686 15656
imp 15657 89
imp 14682 15658
imp 15659 89
imp 15660 3297
imp 15649 15661
imp 14686 15662
* 5793 6
= 6111 15664
= 14731 5302
imp 15666 89
imp 14729 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 14725 15672
imp 15673 89
imp 14721 15674
imp 15675 89
imp 15676 4882
imp 15665 15677
imp 14725 15678
all 15679
= 246 6158
imp 15681 89
all 15682
imp 15683 89
* 5917 6
= 183 15685
= 5917 0
imp 15687 206
= 7 6281
imp 15689 89
all 15690
imp 15691 89
* 6158 5
+ 15693 1
= 15694 127
imp 15695 89
imp 15692 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 15684 15701
imp 15702 89
imp 15688 15703
imp 15704 89
imp 15705 4882
imp 15686 15706
imp 15684 15707
all 15708
all 15709
spec 5091 5302 5557
spec 15710 1305 15711
spec 15680 399 15712
spec 15663 262 15713
spec 5621 5302 5626
= 2 51
imp 15716 89
all 15717
imp 15718 89
imp 112 455
spec 190 0 5557
spec 15720 51 15721
spec 112 51 5557
mp 15719 15722 15723
mp 5619 15715 15724
mp 6417 5557 5557
intro 15726
intro 15727
mp 6775 5557 15728
intro 15729
dne 15730
mp 6417 15725 15731
mp 14663 15714 15732
= 6075 1
* 5302 485
* 5703 537
= 15736 6418
refl 15735
law 15738
subst 15737 485 480 5557 15739
= 1297 1
* 485 5302
= 1 15736
* 1 5703
= 6418 15744
spec 66 5302 5557
spec 15745 485 15746
subst 15743 15735 15742 15747 15739
= 184 10161
imp 15749 89
all 15750
imp 15751 89
imp 15752 6297
all 15753
all 15754
s 8447
* 15756 5
s 15757
= 12044 15758
imp 15759 89
all 15760
imp 15761 89
* 1 15758
+ 15763 5703
= 17 15764
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
imp 15762 15769
imp 15770 89
imp 15771 89
imp 15755 15772
imp 15773 89
imp 15774 89
imp 394 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
= 184 11439
imp 15784 89
all 15785
imp 15786 89
imp 15787 6394
all 15788
all 15789
s 10093
* 15791 5
s 15792
= 423 15793
imp 15794 89
all 15795
imp 15796 89
* 1 15793
+ 15798 127
= 17 15799
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 15797 15804
imp 15805 89
imp 15806 89
imp 15790 15807
imp 15808 89
imp 15809 89
imp 394 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
* 537 5703
= 1 15819
imp 15818 15820
imp 15088 15821
imp 12370 11287
imp 15823 89
imp 15824 89
imp 394 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
= 184 12770
imp 15834 89
all 15835
imp 15836 89
imp 15837 6799
all 15838
all 15839
s 10161
* 15841 5
s 15842
= 423 15843
imp 15844 89
all 15845
imp 15846 89
* 1 15843
+ 15848 127
= 17 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15847 15854
imp 15855 89
imp 15856 89
imp 15840 15857
imp 15858 89
imp 15859 89
imp 394 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
= 1 5794
imp 15868 15869
imp 15833 15870
all 15871
imp 6929 1565
imp 15873 89
imp 15874 89
imp 394 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 5096 6926
all 15884
all 15885
imp 15886 5115
imp 15887 89
imp 15888 89
imp 394 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
= 1 5918
imp 15897 15898
imp 15883 15899
all 15900
all 15901
spec 5133 5302 5557
spec 15902 1297 15903
spec 15872 485 15904
spec 15822 1334 15905
mp 15064 15906 5557
mp 15783 15907 5557
subst 15741 15742 15735 15748 15908
subst 15734 1334 15735 15909 5557
subst 15734 15735 15646 15740 15910
mp 15647 15733 15911
mp 15645 15912 5557
refl 263
law 15914
subst 15631 262 399 15913 15915
subst 14011 480 485 15630 15916
mp 15040 15626 15917
* 5302 263
= 1306 15919
= 3767 1305
+ 1305 1342
= 15922 1334
imp 14681 3304
* 5793 399
+ 15925 1
= 15926 1334
imp 15927 89
imp 14690 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 14686 15933
imp 15934 89
imp 15924 15935
imp 15936 89
imp 14681 1288
* 5793 262
+ 15939 1
= 15940 1305
imp 15941 89
imp 14690 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 14686 15947
imp 15948 89
imp 15938 15949
imp 15950 89
* 5703 208
= 6075 15952
imp 15953 14196
imp 15660 15954
imp 15951 15955
imp 15937 15956
imp 15923 15957
imp 14686 15958
= 3759 1297
imp 14720 5149
* 5917 485
+ 15962 1
= 15963 1297
imp 15964 89
imp 14729 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 14725 15970
imp 15971 89
imp 15961 15972
imp 15973 89
imp 14720 1600
* 5917 17
+ 15976 1
= 15977 1334
imp 15978 89
imp 14729 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 14725 15984
imp 15985 89
imp 15975 15986
imp 15987 89
* 5793 208
= 6111 15989
= 1 13938
imp 15990 15991
imp 15676 15992
imp 15988 15993
imp 15974 15994
imp 15960 15995
imp 14725 15996
all 15997
+ 1297 1334
= 15999 5302
imp 15687 2262
* 6158 127
+ 16002 1
= 16003 5302
imp 16004 89
imp 15692 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 15684 16010
imp 16011 89
imp 16001 16012
imp 16013 89
imp 15687 1600
* 6158 17
+ 16016 1
= 16017 1297
imp 16018 89
imp 15692 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 15684 16024
imp 16025 89
imp 16015 16026
imp 16027 89
= 15694 5703
imp 16029 89
imp 15692 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 15684 16035
imp 16036 89
imp 15688 16037
imp 16038 89
* 5917 208
= 6236 16040
imp 16041 5198
imp 16039 16042
imp 16028 16043
imp 16014 16044
imp 16000 16045
imp 15684 16046
all 16047
all 16048
= 246 6281
imp 16050 89
all 16051
imp 16052 89
= 11045 5703
= 6158 0
imp 16055 2262
= 7 6378
imp 16057 89
all 16058
imp 16059 89
* 6281 127
+ 16061 1
= 16062 5703
imp 16063 89
imp 16060 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 16053 16069
imp 16070 89
imp 16056 16071
imp 16072 89
imp 16055 1600
* 6281 17
+ 16075 1
= 16076 142
imp 16077 89
imp 16060 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16053 16083
imp 16084 89
imp 16074 16085
imp 16086 89
imp 16055 206
* 6281 5
+ 16089 1
= 16090 5793
imp 16091 89
imp 16060 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 16053 16097
imp 16098 89
imp 16088 16099
imp 16100 89
* 6158 208
= 6865 16102
imp 16103 5198
imp 16101 16104
imp 16087 16105
imp 16073 16106
imp 16054 16107
imp 16053 16108
all 16109
all 16110
all 16111
= 246 6378
imp 16113 89
all 16114
imp 16115 89
= 648 5793
= 6281 0
imp 16118 2262
= 7 6783
imp 16120 89
all 16121
imp 16122 89
* 6378 127
+ 16124 1
= 16125 262
imp 16126 89
imp 16123 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16116 16132
imp 16133 89
imp 16119 16134
imp 16135 89
imp 16118 1600
* 6378 17
+ 16138 1
= 16139 142
imp 16140 89
imp 16123 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16116 16146
imp 16147 89
imp 16137 16148
imp 16149 89
imp 16118 206
* 6378 5
+ 16152 1
= 16153 5917
imp 16154 89
imp 16123 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16116 16160
imp 16161 89
imp 16151 16162
imp 16163 89
* 6281 208
= 8447 16165
imp 16166 5198
imp 16164 16167
imp 16150 16168
imp 16136 16169
imp 16117 16170
imp 16116 16171
all 16172
all 16173
all 16174
all 16175
= 246 6783
imp 16177 89
all 16178
imp 16179 89
= 6378 0
imp 16181 2262
= 7 6910
imp 16183 89
all 16184
imp 16185 89
* 6783 127
+ 16187 1
= 16188 262
imp 16189 89
imp 16186 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16180 16195
imp 16196 89
imp 16182 16197
imp 16198 89
imp 16181 1600
* 6783 17
+ 16201 1
= 16202 142
imp 16203 89
imp 16186 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16180 16209
imp 16210 89
imp 16200 16211
imp 16212 89
imp 16181 206
* 6783 5
+ 16215 1
= 16216 399
imp 16217 89
imp 16186 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16180 16223
imp 16224 89
imp 16214 16225
imp 16226 89
* 6378 208
= 263 16228
imp 16229 5198
imp 16227 16230
imp 16213 16231
imp 16199 16232
imp 649 16233
imp 16180 16234
all 16235
all 16236
all 16237
all 16238
all 16239
spec 5210 5302 5557
spec 16240 1305 16241
spec 16176 1342 16242
spec 16112 1221 16243
spec 16049 142 16244
spec 15998 127 16245
spec 15959 262 16246
mp 14663 16247 15732
mp 15921 16248 5557
mp 14680 16249 5557
mp 14893 16250 5557
mp 15645 16251 5557
subst 3578 262 399 15913 10724
subst 15953 399 262 16253 15911
mp 15920 16252 16254
subst 3578 262 648 16255 10724
mp 649 15918 16256
mp 15039 16257 5557
mp 14542 16258 5557
mp 14522 16259 5557
subst 2869 17 8 16260 7168
= 19 14532
subst 16262 648 262 16256 14991
subst 14997 8 17 16261 16263
subst 14530 14531 3410 14996 16264
imp 6908 7300
imp 6232 6926
all 16267
all 16268
imp 16269 11915
imp 16270 89
imp 16271 89
imp 394 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 16280 3958
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 12119
imp 16286 89
imp 16287 89
imp 14587 16288
imp 16289 89
imp 16290 89
imp 16266 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 6903 16296
imp 6971 6156
imp 16298 89
imp 16297 16299
imp 16300 89
imp 16301 89
imp 12095 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 7015 7415
imp 1600 7415
imp 6861 7033
all 16310
all 16311
imp 16312 12084
imp 16313 89
imp 16314 89
imp 394 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 3958
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16328 12287
imp 16329 89
imp 16330 89
imp 16309 16331
imp 16332 89
imp 16333 89
imp 16308 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 7010 16339
imp 7078 7300
imp 16341 89
imp 16340 16342
imp 16343 89
imp 16344 89
imp 12264 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 14647 12354
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
= 1221 14653
imp 16355 16356
imp 16350 16357
imp 12420 12485
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 10262 12510
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
+ 1 485
= 5 16369
imp 16368 16370
imp 16363 16371
all 16372
imp 12578 12704
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 14714
all 16379
all 16380
imp 15660 16381
imp 6903 16382
spec 14759 1305 14760
spec 16383 262 16384
mp 6776 16385 5557
mp 15645 16386 5557
spec 16373 650 16387
spec 16358 17 16388
mp 16307 16389 5557
mp 15039 16390 5557
subst 14527 14528 3410 16265 16391
mp 14526 5557 16392
intro 16393
gen 16394
mp 14524 14525 16395
intro 16396
dne 16397
mp 14517 5557 16398
intro 16399
gen 16400
mp 14515 14516 16401
intro 16402
dne 16403
mp 14508 5557 16404
intro 16405
gen 16406
mp 14497 14507 16407
intro 16408
dne 16409
mp 14470 5557 16410
intro 16411
gen 16412
mp 14468 14469 16413
intro 16414
dne 16415
mp 14444 5557 16416
intro 16417
gen 16418
mp 14442 14443 16419
intro 16420
dne 16421
mp 14422 5557 16422
intro 16423
gen 16424
mp 14405 14421 16425
intro 16426
dne 16427
mp 14381 5557 16428
intro 16429
gen 16430
mp 211 14380 16431
intro 16432
dne 16433
mp 11761 5557 16434
intro 16435
gen 16436
mp 14314 14333 16437
intro 16438
dne 16439
intro 16440
intro 16441
intro 16442
intro 16443
intro 16444
intro 16445
gen 16446
gen 16447
gen 16448
gen 16449
gen 16450
gen 16451
gen 16452
intro 16453
gen 16454
mp 13591 14282 16455
intro 16456
gen 16457
mp 5473 13554 16458
intro 16459
= 11731 5
imp 16461 89
all 16462
imp 16463 89
= 8 3404
imp 16465 89
all 16466
imp 16467 89
spec 229 1 5557
spec 228 18 16469
s 3404
= 7 16471
imp 16472 89
all 16473
imp 16474 89
spec 835 1 5557
spec 834 18 16476
s 6
+ 16478 1
s 16471
= 16479 16480
imp 16481 89
all 16482
imp 16483 89
+ 403 1
= 16485 6
imp 16486 89
all 16487
imp 16488 89
imp 16489 201
s 18
spec 835 208 5557
spec 16490 16491 16492
* 6 485
s 16494
+ 16495 1
* 16480 485
= 16496 16497
imp 16498 89
all 16499
imp 16500 89
s 648
s 16502
* 16503 5
= 657 16504
imp 16505 89
all 16506
imp 16507 89
= 16485 16503
imp 16509 89
all 16510
imp 16511 89
imp 16508 16512
+ 11692 1
= 16514 69
imp 16515 89
all 16516
imp 16517 89
s 283
+ 16519 1
= 16520 17
imp 16521 89
all 16522
imp 16523 89
imp 16518 16524
all 16525
s 16491
spec 5143 208 5557
spec 16526 16527 16528
spec 16513 399 16529
* 16503 537
= 7 16531
imp 16532 89
all 16533
imp 16534 89
* 208 399
* 485 6
= 16537 1
* 1 399
+ 16539 399
= 1 16494
= 16494 1
* 246 399
+ 51 5
* 16544 485
= 16545 1
+ 399 16539
= 3306 16369
spec 15 399 5557
spec 16548 16539 16549
* 51 399
+ 16551 16539
* 51 485
+ 16553 486
+ 1 486
= 16554 16555
spec 56 399 5557
refl 16552
law 16558
subst 16556 16551 399 16557 16559
* 16544 1
+ 55 59
= 16561 16562
all 16563
spec 80 51 5557
spec 16564 1 16565
spec 16563 399 16566
subst 16546 16552 16547 16560 16567
subst 16546 16547 16540 16550 16568
* 1 485
= 16494 16570
= 6 1
spec 15 1 5557
spec 14 51 16573
+ 5 51
= 1 16575
= 16575 1
+ 1 0
s 16578
+ 5 0
s 16580
= 16581 208
add0 1
law 16583
refl 16579
law 16585
subst 16582 16578 1 16584 16586
addS 1 0
law 16588
subst 16577 16579 208 16587 16589
refl 4744
law 16591
subst 16576 4744 208 16590 16592
subst 16572 4744 246 16574 16593
refl 16536
law 16595
subst 16571 208 246 16594 16596
subst 16542 16543 16540 16569 16597
subst 16541 16536 16540 16598 16596
* 399 246
* 485 16544
= 16601 1
* 399 51
+ 16603 2765
* 485 51
+ 16605 5183
= 16606 1
+ 399 2765
+ 485 5183
= 16609 3306
= 3350 16570
spec 66 399 5557
spec 16611 1 16612
refl 16608
law 16614
subst 16610 2765 16539 16613 16615
+ 1 5183
= 16606 16617
spec 53 399 5557
refl 16604
law 16620
subst 16618 16603 399 16619 16621
subst 16607 16608 16547 16616 16622
* 485 246
+ 16605 3350
= 16624 16625
* 537 8
* 537 5
+ 16628 5515
= 16627 16629
all 16630
spec 74 399 5557
spec 16631 51 16632
spec 16626 1 16633
subst 16602 16604 16547 16623 16634
subst 16602 16547 16540 16550 16635
= 16537 3350
refl 5196
law 16638
subst 16637 208 246 16594 16639
subst 16538 16600 16540 16636 16640
subst 16538 16540 16536 16599 16641
subst 14011 5196 16536 16642 5557
= 8707 5
imp 16644 89
all 16645
imp 16646 89
* 399 16527
* 16527 399
* 485 16480
= 16650 1
* 17 399
+ 399 399
+ 16652 16653
+ 400 16654
= 1 16497
= 16497 1
+ 51 6025
+ 51 16658
* 16659 399
+ 51 9386
+ 51 16661
* 16662 485
= 16663 1
+ 16652 399
+ 400 16665
+ 399 16666
* 17 485
* 127 485
+ 16669 485
+ 16668 16670
+ 485 16671
= 16672 1
+ 399 16665
+ 400 16674
+ 485 16670
+ 16668 16676
+ 16668 1
= 16677 16678
+ 16669 1
+ 485 16680
+ 16669 3306
= 16681 16682
+ 537 8
+ 5 5486
= 16684 16685
all 16686
spec 34 399 5557
spec 16687 16652 16688
spec 16683 399 16689
refl 16675
law 16691
subst 16679 16674 16654 16690 16692
+ 485 16678
+ 16668 3306
= 16694 16695
spec 16687 400 16688
spec 16696 16665 16697
subst 16673 16675 16655 16693 16698
* 16658 399
+ 16551 16700
* 16661 485
+ 16553 16702
= 16703 1
+ 399 16700
+ 485 16702
= 16706 3306
= 16702 1
+ 400 16652
+ 399 16709
+ 16668 16669
+ 485 16711
= 16712 1
+ 399 16652
+ 400 16714
+ 485 16669
+ 16668 16716
= 16717 16678
spec 16548 16652 16549
refl 16715
law 16720
subst 16718 16714 16665 16719 16721
spec 16696 16652 16697
subst 16713 16715 16666 16722 16723
* 6025 399
+ 16551 16725
* 9386 485
+ 16553 16727
= 16728 1
+ 399 16725
+ 485 16727
= 16731 3306
* 9386 1
+ 70 821
= 16733 16734
* 150 1
+ 821 59
= 16736 16737
all 16738
spec 80 5 5557
spec 16739 17 16740
spec 16735 399 16741
refl 16730
law 16743
subst 16732 16725 16709 16742 16744
+ 1 16727
= 16728 16746
refl 16726
law 16748
subst 16747 16551 399 16557 16749
subst 16729 16730 16710 16745 16750
* 16661 1
+ 55 16733
= 16752 16753
spec 16564 6025 16565
spec 16754 399 16755
subst 16708 16726 16710 16751 16756
subst 16708 16710 16666 16724 16757
refl 16705
law 16759
subst 16707 16700 16666 16758 16760
+ 1 16702
= 16703 16762
refl 16701
law 16764
subst 16763 16551 399 16557 16765
subst 16704 16705 16667 16761 16766
* 16662 1
+ 55 16752
= 16768 16769
spec 16564 16658 16565
spec 16770 399 16771
subst 16664 16701 16667 16767 16772
subst 16664 16667 16655 16699 16773
= 16497 16570
= 16480 1
+ 16658 51
+ 16661 51
= 16778 1
+ 6025 51
+ 51 16780
+ 9386 51
+ 51 16782
= 16783 246
= 16782 1
+ 51 17
+ 5 16786
+ 17 246
+ 51 25
= 16788 16789
spec 14936 51 14937
spec 16790 17 16791
+ 17 51
+ 5 16793
+ 127 51
+ 17 16795
= 16796 25
spec 9412 51 9413
refl 16794
law 16799
subst 16797 16793 16786 16798 16800
+ 9386 1
+ 17 128
= 16802 16803
spec 9429 17 9430
spec 16804 51 16805
subst 16785 16794 16787 16801 16806
subst 16785 16787 16658 16792 16807
refl 16781
law 16809
subst 16784 16780 16658 16808 16810
+ 16661 1
+ 51 16802
= 16812 16813
+ 16544 1
+ 51 8
= 16815 16816
all 16817
spec 23 51 5557
spec 16818 6025 16819
spec 16814 51 16820
subst 16779 16781 16659 16811 16821
s 16658
= 1 16778
+ 16658 0
s 16825
+ 16661 0
s 16827
= 16828 208
add0 16658
law 16830
refl 16826
law 16832
subst 16829 16825 16658 16831 16833
addS 16658 0
law 16835
subst 16779 16826 16823 16834 16836
refl 16777
law 16838
subst 16824 16777 16823 16837 16839
= 16480 208
= 16471 1
s 6025
= 1 16782
+ 6025 0
s 16845
+ 9386 0
s 16847
= 16848 208
add0 6025
law 16850
refl 16846
law 16852
subst 16849 16845 6025 16851 16853
addS 6025 0
law 16855
subst 16785 16846 16843 16854 16856
refl 16780
law 16858
subst 16844 16780 16843 16857 16859
= 16471 208
refl 16491
law 16862
subst 16861 18 6025 9414 16863
subst 16842 16843 16780 16860 16864
subst 16842 16780 16658 16808 16865
refl 16527
law 16867
subst 16841 16491 16658 16866 16868
subst 16776 16823 16777 16840 16869
subst 16776 16777 16659 16822 16870
refl 16649
law 16872
subst 16775 16527 16659 16871 16873
subst 16657 16660 16655 16774 16874
subst 16656 16649 16655 16875 16873
* 399 16659
* 485 16662
= 16878 1
* 399 16658
+ 16603 16880
* 485 16661
+ 16605 16882
= 16883 1
+ 399 16880
+ 485 16882
= 16886 3306
= 16882 1
* 399 6025
+ 16603 16889
* 485 9386
+ 16605 16891
= 16892 1
+ 399 16889
+ 485 16891
= 16895 3306
= 16891 1
* 399 5
* 399 17
+ 16898 16899
+ 5169 5155
= 16901 1
+ 400 16899
+ 16668 5155
= 16904 16678
spec 16611 17 16612
refl 16903
law 16907
subst 16905 16899 16652 16906 16908
+ 1 5155
= 16901 16910
spec 16611 5 16612
refl 16900
law 16913
subst 16911 16898 400 16912 16914
subst 16902 16903 16709 16909 16915
* 485 25
+ 5169 3350
= 16917 16918
spec 16631 5 16632
spec 16919 17 16920
subst 16897 16900 16709 16916 16921
refl 16894
law 16923
subst 16896 16889 16709 16922 16924
+ 1 16891
= 16892 16926
refl 16890
law 16928
subst 16927 16603 399 16619 16929
subst 16893 16894 16710 16925 16930
spec 16626 6025 16633
subst 16888 16890 16710 16931 16932
subst 16888 16710 16666 16724 16933
refl 16885
law 16935
subst 16887 16880 16666 16934 16936
+ 1 16882
= 16883 16938
refl 16881
law 16940
subst 16939 16603 399 16619 16941
subst 16884 16885 16667 16937 16942
spec 16626 16658 16633
subst 16879 16881 16667 16943 16944
subst 16879 16667 16655 16699 16945
= 16650 3350
refl 16648
law 16948
subst 16947 16527 16659 16871 16949
subst 16651 16877 16655 16946 16950
subst 16651 16655 16649 16876 16951
* 537 16503
= 7 16953
imp 16954 89
all 16955
imp 16956 89
s 1825
= 16958 208
refl 16502
law 16960
subst 16959 648 262 5557 16961
+ 263 260
+ 16963 1
= 16964 16650
imp 16965 89
all 16966
imp 16967 89
s 16958
+ 16969 1
= 16970 16963
imp 16971 89
all 16972
imp 16973 89
s 3746
+ 16975 1
+ 480 263
= 16976 16977
imp 16978 89
all 16979
imp 16980 89
+ 16977 1
= 16982 5
imp 16983 89
all 16984
imp 16985 89
= 16976 5
imp 16987 89
all 16988
imp 16989 89
imp 16986 16990
imp 16981 16991
s 3419
+ 16993 1
= 16994 17
imp 16995 89
all 16996
imp 16997 89
= 16994 5
imp 16999 89
all 17000
imp 17001 89
imp 123 17002
imp 16998 17003
all 17004
+ 260 283
spec 140 16503 5557
spec 17005 17006 17007
spec 16992 16648 17008
= 16503 17006
= 16969 1
imp 17011 16990
spec 125 16503 5557
spec 17012 17006 17013
+ 51 14088
+ 51 17015
= 1 16963
= 16963 1
+ 51 142
+ 51 127
+ 17019 17020
+ 51 262
+ 17022 17019
= 17023 1
+ 142 17020
+ 51 17025
+ 262 17019
+ 51 17027
= 17028 246
= 17027 1
+ 51 648
+ 51 1825
= 17032 246
refl 17031
law 17034
subst 17033 648 14088 14200 17035
+ 262 246
+ 51 2618
= 17037 17038
spec 14958 51 14959
spec 17039 127 17040
subst 17030 17031 17015 17036 17041
refl 17026
law 17043
subst 17029 17025 17015 17042 17044
+ 17022 1
= 17046 17038
spec 16818 142 16819
spec 17047 17020 17048
subst 17024 17026 17016 17045 17049
+ 17019 283
+ 17022 260
= 17052 17046
= 260 1
= 143 14862
spec 15 127 5557
spec 17055 51 17056
+ 142 51
= 1 17058
= 17058 1
s 14106
s 13884
= 17062 208
refl 17061
law 17064
subst 17063 14106 127 14113 17065
addS 127 0
law 17067
subst 17060 17061 283 17066 17068
refl 16795
law 17070
subst 17059 16795 283 17069 17071
subst 17054 16795 17020 17057 17072
refl 17051
law 17074
subst 17053 283 17020 17073 17075
+ 1 260
= 16963 17077
= 263 1
spec 14198 51 14199
+ 262 51
= 1 17081
= 17081 1
s 13862
= 17084 208
refl 17062
law 17086
subst 17085 13884 142 13894 17087
addS 142 0
law 17089
subst 17083 17062 260 17088 17090
refl 17058
law 17092
subst 17082 17058 260 17091 17093
subst 17079 17058 17019 17080 17094
refl 17006
law 17096
subst 17078 260 17019 17095 17097
subst 17018 17051 17021 17076 17098
subst 17018 17021 17016 17050 17099
subst 17017 17006 17016 17100 17097
+ 17015 51
+ 51 14066
+ 17103 51
= 17104 1
+ 14088 51
+ 51 17106
+ 14066 51
+ 51 17108
= 17109 246
= 17108 1
+ 127 17019
+ 142 246
+ 51 143
= 17113 17114
all 14954
spec 34 127 5557
spec 17116 51 17117
spec 17115 142 17118
+ 127 17058
+ 142 17081
= 17121 143
refl 17120
law 17123
subst 17122 17058 17019 17080 17124
+ 142 2618
= 14067 17126
+ 982 1
= 17128 14952
all 17129
spec 23 127 5557
spec 17130 142 17131
spec 17127 51 17132
subst 17111 17120 17112 17125 17133
subst 17111 17112 17015 17119 17134
refl 17107
law 17136
subst 17110 17106 17015 17135 17137
+ 17103 1
+ 51 14067
= 17139 17140
spec 16818 14088 16819
spec 17141 51 17142
subst 17105 17107 17016 17138 17143
s 17015
= 1 17104
+ 17015 0
s 17147
+ 17103 0
s 17149
= 17150 208
add0 17015
law 17152
refl 17148
law 17154
subst 17151 17147 17015 17153 17155
addS 17015 0
law 17157
subst 17105 17148 17145 17156 17158
refl 17102
law 17160
subst 17146 17102 17145 17159 17161
= 16969 208
= 16958 1
s 14088
= 1 17108
+ 14088 0
s 17167
+ 14066 0
s 17169
= 17170 208
add0 14088
law 17172
refl 17168
law 17174
subst 17171 17167 14088 17173 17175
addS 14088 0
law 17177
subst 17111 17168 17165 17176 17178
refl 17106
law 17180
subst 17166 17106 17165 17179 17181
subst 16959 648 14088 14200 16961
subst 17164 17165 17106 17182 17183
subst 17164 17106 17015 17135 17184
refl 16503
law 17186
subst 17163 16502 17015 17185 17187
subst 17011 17145 17102 17162 17188
subst 17011 17102 17016 17144 17189
subst 17011 17016 17006 17101 17190
mp 17010 17014 17191
mp 16974 17009 17192
* 485 283
* 485 183
+ 17194 17195
+ 17196 1
= 17197 16650
imp 17198 89
all 17199
imp 17200 89
= 16964 17196
imp 17202 89
all 17203
imp 17204 89
* 537 283
+ 8604 17206
= 16982 17207
imp 17208 89
all 17209
imp 17210 89
+ 17207 1
= 17212 5
imp 17213 89
all 17214
imp 17215 89
imp 17216 16986
imp 17211 17217
+ 711 480
+ 17219 1
= 17220 17
imp 17221 89
all 17222
imp 17223 89
= 17220 5
imp 17225 89
all 17226
imp 17227 89
imp 123 17228
imp 17224 17229
all 17230
* 399 183
* 399 6
+ 17232 17233
spec 140 17006 5557
spec 17231 17234 17235
spec 17218 16648 17236
= 261 17195
imp 17238 89
all 17239
imp 17240 89
= 674 17194
imp 17242 89
all 17243
imp 17244 89
= 5559 8604
imp 17246 89
all 17247
imp 17248 89
= 674 5
imp 17250 89
all 17251
imp 17252 89
+ 8604 5
= 16982 17254
imp 17255 89
all 17256
imp 17257 89
imp 17253 17258
imp 17249 17259
= 1283 8605
imp 17261 89
all 17262
imp 17263 89
+ 711 17
+ 17265 1
+ 8605 5
= 17266 17267
imp 17268 89
all 17269
imp 17270 89
imp 123 17271
imp 17264 17272
all 17273
= 6578 127
imp 17275 89
all 17276
imp 17277 89
+ 675 17
+ 17279 1
= 17280 150
imp 17281 89
all 17282
imp 17283 89
imp 123 17284
imp 17278 17285
all 17286
all 17287
spec 159 260 5557
spec 17288 17232 17289
spec 17274 283 17290
spec 17260 17233 17291
= 246 537
imp 17293 89
all 17294
imp 17295 89
imp 7458 206
= 7 703
imp 17298 89
all 17299
imp 17300 89
+ 16628 1
= 17302 399
imp 17303 89
imp 17301 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17296 17309
imp 17310 89
imp 17297 17311
imp 17312 89
* 537 6
= 5559 17314
imp 17315 89
all 17316
imp 17317 89
imp 17313 17318
imp 17296 17319
= 2855 485
imp 17321 89
imp 945 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 599 17327
imp 17328 89
imp 3066 17329
imp 17330 89
= 1283 5031
imp 17332 89
all 17333
imp 17334 89
imp 17331 17335
imp 599 17336
all 17337
spec 5039 142 5557
spec 17338 399 17339
spec 17320 17 17340
mp 5148 17341 5557
mp 5167 17342 5557
mp 17245 17292 17343
= 17302 262
imp 17345 89
imp 17301 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17296 17351
imp 17352 89
imp 17297 17353
imp 17354 89
= 674 17314
imp 17356 89
all 17357
imp 17358 89
imp 17355 17359
imp 17296 17360
= 2855 399
imp 17362 89
imp 945 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 599 17368
imp 17369 89
imp 3066 17370
imp 17371 89
= 5559 5031
imp 17373 89
all 17374
imp 17375 89
imp 17372 17376
imp 599 17377
all 17378
spec 5039 127 5557
spec 17379 399 17380
spec 17361 5 17381
mp 5148 17382 5557
mp 5181 17383 5557
mp 17241 17344 17384
mp 17205 17237 17385
= 17234 16648
= 17196 1
imp 17388 17216
spec 125 17234 5557
spec 17389 16648 17390
= 1 16650
subst 17392 16648 16655 16951 16949
+ 400 399
+ 16665 17394
+ 16668 485
+ 16670 17396
= 17397 1
+ 400 16653
+ 16652 17399
+ 16669 16678
+ 16668 16680
= 17401 17402
* 142 537
+ 17404 8
+ 17404 1
+ 5 17406
= 17405 17407
all 17408
spec 34 16652 5557
spec 17409 400 17410
spec 17403 16653 17411
+ 399 17394
+ 16652 17413
+ 485 17396
+ 16669 17415
= 17416 16680
spec 16696 399 16697
refl 17414
law 17419
subst 17417 17413 17399 17418 17420
+ 16670 1
= 17422 16682
+ 17404 5
+ 17424 1
= 17425 17405
all 17426
spec 23 16652 5557
spec 17427 399 17428
spec 17423 17394 17429
subst 17398 17414 17400 17421 17430
subst 17398 17400 16655 17412 17431
+ 16665 17233
+ 16670 17195
= 17434 17422
= 17195 1
* 399 16544
* 485 16786
= 17438 1
+ 399 400
spec 16548 400 16549
+ 16603 16898
+ 16605 5169
= 17443 1
+ 399 16898
+ 485 5169
= 17446 3306
refl 17445
law 17448
subst 17447 16898 400 16912 17449
+ 1 5169
= 17443 17451
refl 17442
law 17453
subst 17452 16603 399 16619 17454
subst 17444 17445 17440 17450 17455
spec 16626 5 16633
subst 17439 17442 17440 17456 17457
subst 17439 17440 17394 17441 17458
= 17195 3350
= 183 1
spec 14987 51 14988
= 1 16793
= 16793 1
+ 17 0
s 17465
= 17466 208
add0 5
law 17468
refl 16581
law 17470
subst 17467 16580 5 17469 17471
addS 5 0
law 17473
subst 17464 16581 6 17472 17474
refl 16575
law 17476
subst 17463 16575 6 17475 17477
subst 17461 16575 16544 17462 17478
refl 17233
law 17480
subst 17460 6 16544 17479 17481
subst 17436 17437 17394 17459 17482
refl 17433
law 17484
subst 17435 17233 17394 17483 17485
+ 1 17195
= 17196 17487
= 17194 1
* 399 16786
* 485 17020
= 17491 1
+ 16603 16899
+ 16605 5155
= 17494 1
+ 399 16899
+ 485 5155
= 17497 3306
refl 17496
law 17499
subst 17498 16899 16652 16906 17500
= 17494 16910
refl 17493
law 17503
subst 17502 16603 399 16619 17504
subst 17495 17496 16714 17501 17505
spec 16626 17 16633
subst 17492 17493 16714 17506 17507
subst 17492 16714 16665 16719 17508
= 17194 3350
= 283 1
= 1 16795
= 16795 1
= 17061 208
add0 17
law 17515
refl 17466
law 17517
subst 17514 17465 17 17516 17518
addS 17 0
law 17520
subst 17513 17466 183 17519 17521
refl 16793
law 17523
subst 17512 16793 183 17522 17524
subst 17511 16793 16786 16798 17525
refl 17232
law 17527
subst 17510 183 16786 17526 17528
subst 17489 17490 16665 17509 17529
refl 17234
law 17531
subst 17488 17232 16665 17530 17532
subst 17388 17433 17395 17486 17533
subst 17388 17395 16655 17432 17534
subst 17388 16655 16648 17393 17535
mp 17387 17391 17536
mp 17201 17386 17537
mp 16968 17193 17538
subst 16957 16502 263 16962 17539
subst 16647 16648 16649 16952 17540
subst 16535 263 16536 16643 17541
mp 16501 16530 17542
mp 16484 16493 17543
mp 16475 16477 17544
mp 16468 16470 17545
* 485 3404
+ 17547 1
= 17548 399
imp 17549 89
all 17550
imp 17551 89
imp 16464 17552
imp 17552 16464
imp 17554 89
imp 17553 17555
+ 6020 1
= 17557 485
imp 17558 89
imp 17301 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17296 17564
imp 17565 89
imp 7459 17566
imp 17567 89
= 17302 485
imp 17569 89
all 17570
imp 17571 89
imp 219 17572
imp 17572 219
imp 17574 89
imp 17573 17575
imp 17576 89
imp 17568 17577
imp 17296 17578
= 7 650
imp 17580 89
all 17581
imp 17582 89
* 703 17
+ 17584 1
= 17585 537
imp 17586 89
imp 17583 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
imp 8319 17592
imp 17593 89
imp 9731 17594
imp 17595 89
* 703 5
+ 17597 1
= 17598 537
imp 17599 89
all 17600
imp 17601 89
imp 219 17602
imp 17602 219
imp 17604 89
imp 17603 17605
imp 17606 89
imp 17596 17607
imp 8319 17608
all 17609
= 3049 703
imp 17611 89
imp 3048 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 1000 17617
imp 17618 89
imp 2263 17619
imp 17620 89
= 4982 703
imp 17622 89
all 17623
imp 17624 89
imp 219 17625
imp 17625 219
imp 17627 89
imp 17626 17628
imp 17629 89
imp 17621 17630
imp 1000 17631
all 17632
all 17633
spec 5054 262 5557
spec 17634 399 17635
spec 17610 1 17636
spec 17579 18 17637
mp 5148 17638 5557
mp 5195 17639 5557
mp 17554 5557 5557
intro 17641
intro 17642
mp 17556 17640 17643
intro 17644
dne 17645
+ 5155 5169
+ 17647 1
= 17648 399
imp 17649 89
all 17650
imp 17651 89
= 17548 17647
imp 17653 89
all 17654
imp 17655 89
* 537 648
+ 17657 1
* 537 142
+ 17659 9283
= 17658 17660
imp 17661 89
all 17662
imp 17663 89
+ 17660 1
= 17665 5
imp 17666 89
all 17667
imp 17668 89
= 17658 5
imp 17670 89
all 17671
imp 17672 89
imp 17669 17673
imp 17664 17674
* 703 1825
+ 17676 1
= 17677 17
imp 17678 89
all 17679
imp 17680 89
= 17677 5
imp 17682 89
all 17683
imp 17684 89
imp 123 17685
imp 17681 17686
all 17687
+ 16899 16898
* 399 18
spec 140 17690 5557
spec 17688 17689 17691
spec 17675 262 17692
= 17690 17689
= 17547 1
imp 17695 17673
spec 125 17690 5557
spec 17696 17689 17697
= 1 17647
= 17647 1
+ 16652 400
+ 1 16669
= 16680 17702
spec 15 16652 5557
spec 17703 400 17704
+ 16652 16898
+ 16669 5169
= 17707 16680
refl 17706
law 17709
subst 17708 16898 400 16912 17710
= 17647 17451
refl 17689
law 17713
subst 17712 16899 16652 16906 17714
subst 17700 17706 17701 17711 17715
subst 17700 17701 16709 17705 17716
subst 17699 17689 16709 17717 17714
= 17547 3350
refl 17690
law 17720
subst 17719 18 6025 9414 17721
subst 17695 16889 16709 16922 17722
subst 17695 16709 17689 17718 17723
mp 17694 17698 17724
mp 17656 17693 17725
= 13828 399
imp 17727 89
all 17728
imp 17729 89
= 17648 1825
imp 17731 89
all 17732
imp 17733 89
= 17665 3745
imp 17735 89
all 17736
imp 17737 89
imp 13845 17669
imp 17738 17739
* 703 262
+ 17741 10579
+ 17742 1
= 17743 17
imp 17744 89
all 17745
imp 17746 89
= 17743 5
imp 17748 89
all 17749
imp 17750 89
imp 123 17751
imp 17747 17752
all 17753
spec 140 17689 5557
spec 17754 648 17755
spec 17740 262 17756
all 5172
imp 17758 89
all 5158
imp 17760 89
+ 17659 1
= 17762 399
imp 17763 89
all 17764
imp 17765 89
+ 9283 1
= 17767 5
imp 17768 89
all 17769
imp 17770 89
= 17665 13938
imp 17772 89
all 17773
imp 17774 89
imp 17771 17775
imp 17766 17776
+ 17741 1
= 17778 485
imp 17779 89
all 17780
imp 17781 89
+ 17741 17
+ 17783 1
= 17784 13951
imp 17785 89
all 17786
imp 17787 89
imp 123 17788
imp 17782 17789
all 17790
* 650 399
+ 17792 1
= 17793 127
imp 17794 89
all 17795
imp 17796 89
+ 17792 17
+ 17798 1
= 17799 150
imp 17800 89
all 17801
imp 17802 89
imp 123 17803
imp 17797 17804
all 17805
all 17806
spec 159 16899 5557
spec 17807 142 17808
spec 17791 16898 17809
spec 17777 127 17810
all 17304
imp 17812 89
imp 17313 17813
all 17322
imp 17815 89
imp 17331 17816
all 17817
spec 5017 142 5557
spec 17818 399 17819
spec 17814 17 17820
mp 5167 17821 5557
mp 17761 17811 17822
all 17346
imp 17824 89
imp 17355 17825
all 17363
imp 17827 89
imp 17372 17828
all 17829
spec 5017 127 5557
spec 17830 399 17831
spec 17826 5 17832
mp 5181 17833 5557
mp 17759 17823 17834
mp 17734 17757 17835
spec 13983 262 13984
mp 649 17837 5557
mp 17730 17836 17838
mp 17652 17726 17839
mp 17552 17646 17840
mp 16464 17546 17841
intro 17842
intro 17843
intro 17844
intro 17845
intro 17846
intro 17847
gen 17848
gen 17849
gen 17850
gen 17851
gen 17852
gen 17853
gen 17854
mp 5211 16460 17855
intro 17856
imp 901 89
imp 855 945
spec 258 5 5557
spec 17859 17 17860
= 5136 163
imp 17862 89
all 17863
imp 17864 89
spec 196 70 5557
= 2855 163
imp 17867 89
all 17868
imp 17869 89
= 2214 875
imp 17871 89
all 17872
imp 17873 89
= 3049 5
imp 17875 89
all 17876
imp 17877 89
= 2214 5
imp 17879 89
all 17880
imp 17881 89
imp 17878 17882
imp 17874 17883
= 2447 17
imp 17885 89
all 17886
imp 17887 89
= 2447 5
imp 17889 89
all 17890
imp 17891 89
imp 123 17892
imp 17888 17893
all 17894
spec 140 924 5557
spec 17895 59 17896
spec 17884 70 17897
mp 5140 17898 5557
= 3049 2986
imp 17900 89
all 17901
imp 17902 89
imp 123 17903
imp 1909 17904
= 162 2954
imp 17906 89
all 17907
imp 17908 89
imp 123 17909
imp 1605 17910
all 17911
= 2618 127
imp 17913 89
all 17914
imp 17915 89
* 262 17
+ 17917 1
= 17918 163
imp 17919 89
all 17920
imp 17921 89
imp 123 17922
imp 17916 17923
all 17924
all 17925
spec 172 5 5557
spec 17926 17 17927
spec 17912 1 17928
spec 17905 1 17929
mp 901 17930 5557
spec 107 1 5557
mp 107 17931 17932
mp 17870 17899 17933
mp 17865 17866 17934
intro 17935
mp 17858 17861 17936
intro 17937
gen 17938
gen 17939
gen 17940
mp 5144 17857 17941
intro 17942
s 4632
+ 17944 1
= 17945 5101
imp 17946 89
all 17947
imp 17948 89
+ 5106 4632
= 17 17950
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 17949 17955
imp 17956 89
imp 17957 89
imp 5099 17958
imp 17959 89
imp 17960 89
imp 394 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
= 184 675
imp 17970 89
all 17971
imp 17972 89
imp 17973 2279
all 17974
all 17975
* 8614 5
s 17977
= 261 17978
imp 17979 89
all 17980
imp 17981 89
* 1 17978
+ 17983 142
= 17 17984
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 17982 17989
imp 17990 89
imp 17991 89
imp 17976 17992
imp 17993 89
imp 17994 89
imp 394 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
= 423 17978
imp 18004 89
all 18005
imp 18006 89
+ 17983 127
= 17 18008
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 18007 18013
imp 18014 89
imp 18015 89
imp 17976 18016
imp 18017 89
imp 18018 89
imp 394 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 18027 119
imp 18003 18028
= 184 1229
imp 18030 89
all 18031
imp 18032 89
imp 18033 2548
all 18034
all 18035
* 8706 5
s 18037
= 261 18038
imp 18039 89
all 18040
imp 18041 89
* 1 18038
+ 18043 142
= 17 18044
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 18042 18049
imp 18050 89
imp 18051 89
imp 18036 18052
imp 18053 89
imp 18054 89
imp 394 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
= 423 18038
imp 18064 89
all 18065
imp 18066 89
+ 18043 127
= 17 18068
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 18067 18073
imp 18074 89
imp 18075 89
imp 18036 18076
imp 18077 89
imp 18078 89
imp 394 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 119
imp 18063 18088
all 18089
imp 2786 1565
imp 18091 89
imp 18092 89
imp 394 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 2797 119
imp 18101 18102
all 18103
all 18104
spec 2421 127 5557
spec 18105 183 18106
spec 18090 1 18107
spec 18029 5127 18108
mp 5126 18109 5557
s 16669
+ 18111 1
= 18112 17978
imp 18113 89
all 18114
imp 18115 89
+ 17983 16669
= 17 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18116 18122
imp 18123 89
imp 18124 89
imp 17976 18125
imp 18126 89
imp 18127 89
imp 394 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 3956 18136
imp 484 2548
all 18138
all 18139
* 127 537
s 18141
+ 18142 1
= 18143 507
imp 18144 89
all 18145
imp 18146 89
+ 512 18141
= 17 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
imp 18147 18153
imp 18154 89
imp 18155 89
imp 18140 18156
imp 18157 89
imp 18158 89
imp 394 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 4534 18167
all 18168
spec 2255 127 5557
spec 18169 17 18170
spec 18137 5 18171
mp 2416 18172 5557
mp 17969 18110 18173
intro 18174
intro 18175
gen 18176
gen 18177
gen 18178
gen 18179
mp 5134 17943 18180
intro 18181
+ 2445 1
= 18183 142
imp 18184 89
all 18185
imp 18186 89
* 262 283
= 261 18188
imp 18189 89
all 18190
imp 18191 89
imp 1288 206
= 7 399
imp 18194 89
all 18195
imp 18196 89
+ 2954 1
= 18198 142
imp 18199 89
imp 18197 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 10226 18205
imp 18206 89
imp 18193 18207
imp 18208 89
imp 18209 2336
imp 18192 18210
imp 18187 18211
imp 10226 18212
+ 16899 1
= 18214 262
imp 18215 89
all 18216
imp 18217 89
= 674 17232
imp 18219 89
all 18220
imp 18221 89
imp 3304 206
= 7 485
imp 18224 89
all 18225
imp 18226 89
+ 16898 1
= 18228 262
imp 18229 89
imp 18227 18230
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
imp 10681 18235
imp 18236 89
imp 18223 18237
imp 18238 89
imp 18239 4882
imp 18222 18240
imp 18218 18241
imp 10681 18242
all 18243
= 5170 127
imp 18245 89
all 18246
imp 18247 89
= 423 17195
imp 18249 89
all 18250
imp 18251 89
= 5184 127
imp 18253 89
imp 5154 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
imp 5148 18259
imp 18260 89
imp 5182 18261
imp 18262 89
imp 18263 4882
imp 18252 18264
imp 18248 18265
imp 5148 18266
all 18267
all 18268
spec 5083 127 5557
spec 18269 17 18270
spec 18244 5 18271
spec 18213 1 18272
mp 886 18273 5557
= 2214 283
imp 18275 89
all 18276
imp 18277 89
= 2447 6
imp 18279 89
all 18280
imp 18281 89
= 18183 5
imp 18283 89
all 18284
imp 18285 89
imp 18282 18286
spec 835 163 5557
spec 18287 17 18288
+ 161 51
+ 18290 1
= 18291 283
imp 18292 89
all 18293
imp 18294 89
= 2214 18290
imp 18296 89
all 18297
imp 18298 89
+ 2445 51
= 2447 18300
imp 18301 89
all 18302
imp 18303 89
+ 18300 1
= 18305 5
imp 18306 89
all 18307
imp 18308 89
imp 18309 17892
imp 18304 18310
* 399 142
s 18312
+ 18313 1
= 18314 17
imp 18315 89
all 18316
imp 18317 89
= 18314 5
imp 18319 89
all 18320
imp 18321 89
imp 123 18322
imp 18318 18323
all 18324
+ 163 51
spec 140 5135 5557
spec 18325 18326 18327
spec 18311 183 18328
= 5135 18326
= 2213 1
imp 18331 17892
spec 125 5135 5557
spec 18332 18326 18333
+ 51 5127
= 1 18290
= 18290 1
+ 5127 51
+ 3203 1
+ 1 3203
= 18339 18340
spec 15 5127 5557
spec 18341 51 18342
= 18290 4744
= 2306 4537
spec 66 127 5557
spec 18345 5 18346
refl 18326
law 18348
subst 18344 163 5127 18347 18349
subst 18337 18338 18335 18343 18350
subst 18336 18326 18335 18351 18349
s 5127
+ 3203 51
= 1 18354
= 18354 1
+ 5127 0
s 18357
+ 3203 0
s 18359
= 18360 208
add0 5127
law 18362
refl 18358
law 18364
subst 18361 18357 5127 18363 18365
addS 5127 0
law 18367
subst 18356 18358 18353 18366 18368
refl 18338
law 18370
subst 18355 18338 18353 18369 18371
= 2213 208
refl 5135
law 18374
subst 18373 163 5127 18347 18375
subst 18331 18353 18338 18372 18376
subst 18331 18338 18335 18343 18377
subst 18331 18335 18326 18352 18378
mp 18330 18334 18379
mp 18299 18329 18380
+ 161 142
+ 18382 1
= 18383 283
imp 18384 89
all 18385
imp 18386 89
= 18291 18382
imp 18388 89
all 18389
imp 18390 89
+ 2445 262
= 18305 18392
imp 18393 89
all 18394
imp 18395 89
+ 18392 1
= 18397 5
imp 18398 89
all 18399
imp 18400 89
imp 18401 18309
imp 18396 18402
+ 18312 51
+ 18404 1
= 18405 17
imp 18406 89
all 18407
imp 18408 89
= 18405 5
imp 18410 89
all 18411
imp 18412 89
imp 123 18413
imp 18409 18414
all 18415
+ 163 127
spec 140 18326 5557
spec 18416 18417 18418
spec 18403 183 18419
= 162 161
imp 18421 89
all 18422
imp 18423 89
= 18183 2445
imp 18425 89
all 18426
imp 18427 89
+ 2445 5
= 18305 18429
imp 18430 89
all 18431
imp 18432 89
imp 250 18433
imp 18428 18434
+ 18312 1
= 18436 18312
imp 18437 89
all 18438
imp 18439 89
+ 18312 17
+ 18441 1
+ 18312 5
= 18442 18443
imp 18444 89
all 18445
imp 18446 89
imp 123 18447
imp 18440 18448
all 18449
* 485 262
+ 18451 1
= 18452 127
imp 18453 89
all 18454
imp 18455 89
+ 18451 17
+ 18457 1
= 18458 150
imp 18459 89
all 18460
imp 18461 89
imp 123 18462
imp 18456 18463
all 18464
all 18465
spec 159 163 5557
spec 18466 163 18467
spec 18450 51 18468
spec 18435 127 18469
spec 107 163 5557
mp 18424 18470 18471
mp 886 18472 5557
mp 18391 18420 18473
= 18417 183
= 18382 1
imp 18476 18401
spec 125 18417 5557
spec 18477 183 18478
= 1 283
refl 183
law 18481
subst 18480 183 5085 5557 18482
+ 5127 127
= 1 5060
= 5060 1
* 127 16544
* 142 16786
= 18488 1
+ 127 5127
spec 17055 5127 17056
* 127 51
+ 18492 163
* 142 51
+ 18494 161
= 18495 1
+ 127 163
+ 142 161
= 18498 143
refl 18497
law 18500
subst 18499 163 5127 18347 18501
+ 1 161
= 18495 18503
spec 53 127 5557
refl 18493
law 18506
subst 18504 18492 127 18505 18507
subst 18496 18497 18490 18502 18508
* 142 246
+ 18494 2306
= 18510 18511
* 262 8
+ 2954 2565
= 18513 18514
all 18515
spec 74 127 5557
spec 18516 51 18517
spec 18512 5 18518
subst 18489 18493 18490 18509 18519
subst 18489 18490 18484 18491 18520
= 5060 2306
refl 5085
law 18523
subst 18522 6 16544 17479 18524
subst 18486 18487 18484 18521 18525
subst 18485 5085 18484 18526 18524
= 18382 14862
refl 18417
law 18529
subst 18528 163 5127 18347 18530
subst 18476 18484 5085 18527 18531
subst 18476 5085 183 18483 18532
mp 18475 18479 18533
mp 18387 18474 18534
mp 18295 18381 18535
mp 18278 18289 18536
mp 5059 18274 18537
= 261 5
imp 18539 89
all 18540
imp 18541 89
spec 107 183 5557
subst 18542 183 5085 5557 18543
mp 5064 18538 18544
mp 5076 18545 5557
intro 18546
intro 18547
intro 18548
gen 18549
gen 18550
gen 18551
gen 18552
mp 5092 18182 18553
intro 18554
spec 228 5 16469
= 423 5
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
imp 18561 847
spec 1502 5 5557
spec 18562 1 18563
= 423 127
imp 18565 89
all 18566
imp 18567 89
spec 196 17 5557
+ 5060 1
= 18570 127
imp 18571 89
all 18572
imp 18573 89
+ 18188 1
= 18575 5
imp 18576 89
all 18577
imp 18578 89
imp 18579 18542
imp 18192 18580
= 674 17
imp 18582 89
all 18583
imp 18584 89
imp 123 17253
imp 18585 18586
all 18587
spec 140 183 5557
spec 18588 5085 18589
spec 18581 17 18590
mp 5064 18591 5557
imp 201 18574
imp 18574 201
imp 18594 89
imp 18593 18595
= 17918 142
imp 18597 89
imp 18197 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 10226 18603
imp 18604 89
imp 2783 18605
imp 18606 89
all 18200
imp 18608 89
imp 219 18609
imp 18609 219
imp 18611 89
imp 18610 18612
imp 18613 89
imp 18607 18614
imp 10226 18615
imp 18227 18216
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 10681 18621
imp 18622 89
imp 4655 18623
imp 18624 89
all 18230
imp 18626 89
imp 219 18627
imp 18627 219
imp 18629 89
imp 18628 18630
imp 18631 89
imp 18625 18632
imp 10681 18633
all 18634
= 3049 399
imp 18636 89
imp 3048 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 1000 18642
imp 18643 89
imp 2263 18644
imp 18645 89
= 4982 399
imp 18647 89
all 18648
imp 18649 89
imp 219 18650
imp 18650 219
imp 18652 89
imp 18651 18653
imp 18654 89
imp 18646 18655
imp 1000 18656
all 18657
all 18658
spec 5054 17 5557
spec 18659 127 18660
spec 18635 1 18661
spec 18616 6 18662
mp 886 18663 5557
mp 5076 18664 5557
mp 18593 5557 5557
intro 18666
intro 18667
mp 18596 18665 18668
intro 18669
dne 18670
mp 201 18671 5557
mp 18574 18592 18672
mp 18568 18569 18673
intro 18674
mp 1500 18564 18675
mp 219 18556 18676
imp 123 5059
imp 5059 123
imp 18679 89
imp 18678 18680
spec 18616 5 18662
mp 886 18682 5557
mp 5076 18683 5557
mp 18679 5557 5557
intro 18685
intro 18686
mp 18681 18684 18687
intro 18688
dne 18689
mp 5059 18690 5557
mp 123 18677 18691
intro 18692
intro 18693
intro 18694
intro 18695
gen 18696
gen 18697
gen 18698
gen 18699
mp 5084 18555 18700
intro 18701
all 3051
imp 18703 89
= 4982 875
imp 18705 89
all 18706
imp 18707 89
= 162 3080
imp 18709 89
all 18710
imp 18711 89
+ 3080 1
= 18713 5
imp 18714 89
all 18715
imp 18716 89
= 162 5
imp 18718 89
all 18719
imp 18720 89
imp 18717 18721
imp 18712 18722
= 18183 17
imp 18724 89
all 18725
imp 18726 89
imp 123 18286
imp 18727 18728
all 18729
spec 140 70 5557
spec 18730 69 18731
spec 18723 127 18732
= 128 127
imp 18734 89
all 18735
imp 18736 89
= 162 2986
imp 18738 89
all 18739
imp 18740 89
imp 123 18741
imp 14146 18742
= 17918 2954
imp 18744 89
all 18745
imp 18746 89
imp 123 18747
imp 13933 18748
all 18749
= 1290 127
imp 18751 89
all 18752
imp 18753 89
= 18214 163
imp 18755 89
all 18756
imp 18757 89
imp 123 18758
imp 18754 18759
all 18760
all 18761
spec 172 17 5557
spec 18762 17 18763
spec 18750 1 18764
spec 18743 5 18765
spec 107 17 5557
mp 18737 18766 18767
mp 219 18768 5557
mp 18708 18733 18769
imp 3094 89
all 18771
imp 18772 89
imp 886 18773
imp 18774 89
imp 5065 18775
imp 18776 89
all 3092
imp 18778 89
imp 18777 18779
spec 17830 17 17831
spec 18780 5 18781
mp 3060 18782 5557
mp 18704 18770 18783
intro 18784
mp 5045 5557 18785
= 261 142
imp 18787 89
all 18788
imp 18789 89
spec 196 127 5557
= 261 163
imp 18792 89
all 18793
imp 18794 89
= 674 161
imp 18796 89
all 18797
imp 18798 89
imp 18721 17253
imp 18799 18800
= 5559 17
imp 18802 89
all 18803
imp 18804 89
imp 123 7123
imp 18805 18806
all 18807
spec 140 283 5557
spec 18808 70 18809
spec 18801 127 18810
* 127 183
+ 18812 1
= 18813 163
imp 18814 89
all 18815
imp 18816 89
= 261 18812
imp 18818 89
all 18819
imp 18820 89
* 142 283
= 674 18822
imp 18823 89
all 18824
imp 18825 89
+ 18822 1
= 18827 5
imp 18828 89
all 18829
imp 18830 89
imp 18831 17253
imp 18826 18832
spec 18808 5031 18809
spec 18833 70 18834
* 142 6
= 674 18836
imp 18837 89
all 18838
imp 18839 89
imp 18777 18840
imp 886 18841
spec 17379 17 17380
spec 18842 5 18843
mp 1000 18844 5557
mp 3060 18845 5557
mp 18821 18835 18846
= 18827 2986
imp 18848 89
all 18849
imp 18850 89
imp 18560 18851
imp 14146 18852
spec 18750 6 18764
spec 18853 1 18854
mp 18737 18855 18767
imp 219 89
spec 258 1 5557
spec 257 5 18858
mp 18857 18859 5557
mp 201 18856 18860
mp 18817 18847 18861
mp 18795 18811 18862
mp 5044 18863 5557
mp 18790 18791 18864
intro 18865
dne 18866
intro 18867
mp 5046 18786 18868
intro 18869
intro 18870
intro 18871
gen 18872
gen 18873
gen 18874
gen 18875
mp 5055 18702 18876
intro 18877
mp 3067 5557 5557
intro 18879
intro 18880
mp 3069 5557 18881
intro 18882
dne 18883
mp 599 18884 5557
+ 5 875
s 18886
+ 18887 1
= 18888 18812
imp 18889 89
all 18890
imp 18891 89
= 261 18887
imp 18893 89
all 18894
imp 18895 89
+ 17 3080
s 18897
= 674 18898
imp 18899 89
all 18900
imp 18901 89
+ 18898 1
= 18903 5
imp 18904 89
all 18905
imp 18906 89
imp 18907 17253
imp 18902 18908
+ 1 69
s 18910
spec 18808 18911 18809
spec 18909 5031 18912
= 283 18911
imp 17054 17253
spec 125 283 5557
spec 18915 18911 18916
= 260 208
= 965 1
* 5 17
+ 1 18920
= 1 18886
= 18886 8
= 821 584
spec 66 17 5557
spec 18924 5 18925
refl 18910
law 18927
subst 18923 69 18920 18926 18928
subst 18922 18910 18921 18929 18928
+ 18920 1
+ 3208 1
+ 1 3208
= 18932 18933
spec 15 18920 5557
spec 18934 1 18935
= 965 13
refl 2855
law 18938
subst 18937 69 18920 18926 18939
subst 18919 18931 18921 18936 18940
subst 18919 18921 18910 18930 18941
= 1 965
subst 18943 2855 127 5557 18939
subst 9374 2855 18910 18942 18944
refl 283
law 18946
subst 18918 127 18910 18945 18947
mp 18914 18917 18948
mp 18896 18913 18949
+ 127 875
+ 18951 1
= 18952 18812
imp 18953 89
all 18954
imp 18955 89
= 18888 18951
imp 18957 89
all 18958
imp 18959 89
+ 142 3080
= 18903 18961
imp 18962 89
all 18963
imp 18964 89
+ 18961 1
= 18966 5
imp 18967 89
all 18968
imp 18969 89
imp 18970 18907
imp 18965 18971
+ 127 3407
s 18973
+ 18974 1
= 18975 17
imp 18976 89
all 18977
imp 18978 89
= 18975 5
imp 18980 89
all 18981
imp 18982 89
imp 123 18983
imp 18979 18984
all 18985
+ 17 69
spec 140 18911 5557
spec 18986 18987 18988
spec 18972 5031 18989
= 3049 875
imp 18991 89
all 18992
imp 18993 89
+ 142 5
= 18903 18995
imp 18996 89
all 18997
imp 18998 89
imp 18717 18999
imp 3137 19000
+ 16471 1
= 19002 982
imp 19003 89
all 19004
imp 19005 89
imp 123 19006
imp 3079 19007
all 19008
spec 5029 1 5557
spec 5028 17 19010
spec 19009 69 19011
spec 19001 69 19012
mp 945 19013 5557
spec 107 69 5557
mp 18994 19014 19015
mp 18960 18990 19016
= 18987 5031
= 18951 1
imp 19019 18970
spec 125 18987 5557
spec 19020 5031 19021
+ 18920 17
= 1 18812
= 18812 1
* 17 16544
* 127 16786
= 19027 1
+ 17 18920
spec 9412 18920 9413
* 17 51
+ 19031 69
+ 18492 875
= 19033 1
= 18951 128
refl 18987
law 19036
subst 19035 69 18920 18926 19037
+ 1 875
= 19033 19039
spec 53 17 5557
refl 19032
law 19042
subst 19040 19031 17 19041 19043
subst 19034 18987 19029 19038 19044
* 127 246
+ 18492 821
= 19046 19047
* 142 8
+ 2986 2306
= 19049 19050
all 19051
spec 74 17 5557
spec 19052 51 19053
spec 19048 5 19054
subst 19028 19032 19029 19045 19055
subst 19028 19029 19023 19030 19056
= 18812 821
refl 5031
law 19059
subst 19058 6 16544 17479 19060
subst 19025 19026 19023 19057 19061
subst 19024 5031 19023 19062 19060
subst 19019 19029 19023 19030 19038
subst 19019 19023 5031 19063 19064
mp 19018 19022 19065
mp 18956 19017 19066
mp 18892 18950 19067
intro 19068
mp 2856 5557 5557
intro 19070
intro 19071
mp 2858 5557 19072
intro 19073
dne 19074
mp 2856 19069 19075
intro 19076
mp 945 5557 5557
intro 19078
intro 19079
mp 2858 5557 19080
intro 19081
dne 19082
mp 945 19077 19083
intro 19084
mp 2859 19085 5557
mp 18821 5557 19086
intro 19087
gen 19088
mp 2861 18885 19089
intro 19090
dne 19091
intro 19092
intro 19093
gen 19094
gen 19095
gen 19096
mp 5040 18878 19097
intro 19098
+ 260 17
+ 19100 1
= 19101 150
imp 19102 89
all 19103
imp 19104 89
= 5020 19100
imp 19106 89
all 19107
imp 19108 89
s 1219
+ 19110 1
+ 263 127
= 19111 19112
imp 19113 89
all 19114
imp 19115 89
+ 19112 1
= 19117 5
imp 19118 89
all 19119
imp 19120 89
= 19111 5
imp 19122 89
all 19123
imp 19124 89
imp 19121 19125
imp 19116 19126
+ 2449 1
= 19128 17
imp 19129 89
all 19130
imp 19131 89
= 19128 5
imp 19133 89
all 19134
imp 19135 89
imp 123 19136
imp 19132 19137
all 19138
+ 283 5
s 150
spec 140 19141 5557
spec 19139 19140 19142
spec 19127 25 19143
= 19141 19140
= 5019 1
imp 19146 19125
spec 125 19141 5557
spec 19147 19140 19148
= 1 19100
s 143
= 261 19151
spec 11 127 5557
spec 19152 5 19153
refl 19140
law 19155
subst 19150 19140 19141 19154 19156
mp 19145 19149 19157
mp 19109 19144 19158
= 19117 18995
imp 19160 89
all 19161
imp 19162 89
imp 136 19163
imp 1599 19164
+ 480 17
+ 19166 1
= 19167 982
imp 19168 89
all 19169
imp 19170 89
imp 123 19171
imp 6502 19172
all 19173
= 1283 127
imp 19175 89
all 19176
imp 19177 89
= 17266 150
imp 19179 89
all 19180
imp 19181 89
imp 123 19182
imp 19178 19183
all 19184
all 19185
spec 159 283 5557
spec 19186 17 19187
spec 19174 5 19188
spec 19165 1 19189
mp 1904 19190 5557
mp 123 19191 5557
mp 19105 19159 19192
intro 19193
intro 19194
gen 19195
gen 19196
gen 19197
gen 19198
mp 5030 19099 19199
intro 19200
imp 2882 89
all 19202
imp 1600 3725
= 2889 262
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 256 19209
imp 19210 89
imp 599 19211
imp 19212 89
imp 19204 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
spec 2904 17 5557
spec 19218 5 19219
spec 3051 1 5557
= 18713 262
imp 19222 89
imp 3089 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
imp 886 19228
imp 19229 89
imp 2624 19230
imp 19231 89
imp 2348 3725
+ 2306 5
= 19234 262
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
imp 3048 19239
imp 19240 89
imp 886 19241
imp 19242 89
imp 19233 19243
imp 19244 89
imp 19245 3050
imp 19232 19246
= 17918 399
imp 19248 89
imp 18197 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 10226 19254
imp 19255 89
imp 2783 19256
imp 19257 89
imp 1288 4193
+ 2565 5
= 19260 399
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 3089 19265
imp 19266 89
imp 10226 19267
imp 19268 89
imp 19259 19269
imp 19270 89
imp 19271 3091
imp 19258 19272
all 19273
= 3049 485
imp 19275 89
imp 3048 19276
imp 19277 89
imp 19278 89
all 19279
imp 19280 89
imp 1000 19281
imp 19282 89
imp 2263 19283
imp 19284 89
imp 2262 3578
= 2871 485
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
imp 945 19291
imp 19292 89
imp 1000 19293
imp 19294 89
imp 19286 19295
imp 19296 89
imp 19297 17362
imp 19285 19298
all 19299
all 19300
spec 3118 127 5557
spec 19301 17 19302
spec 19274 5 19303
spec 19247 1 19304
mp 3060 19305 5557
mp 2882 19306 5557
mp 2856 19221 19307
intro 19308
mp 18704 5557 19309
intro 19310
gen 19311
mp 19203 19220 19312
intro 19313
dne 19314
intro 19315
gen 19316
gen 19317
gen 19318
mp 5018 19201 19319
intro 19320
imp 3304 3725
+ 2765 5
= 19323 262
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
imp 18197 19328
imp 19329 89
imp 10681 19330
imp 19331 89
imp 19322 19332
imp 19333 89
imp 19334 89
all 19335
imp 1600 4193
= 2889 399
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
imp 256 19342
imp 19343 89
imp 599 19344
imp 19345 89
imp 19337 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
spec 2904 127 5557
spec 19351 142 19352
= 17 9375
* 1342 650
= 184 19355
imp 19356 89
all 19357
imp 19358 89
imp 19359 670
all 19360
all 19361
* 650 537
s 19363
* 19364 5
s 19365
= 423 19366
imp 19367 89
all 19368
imp 19369 89
* 1 19366
+ 19371 127
= 17 19372
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
imp 19370 19377
imp 19378 89
imp 19379 89
imp 19362 19380
imp 19381 89
imp 19382 89
imp 394 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
= 59 703
imp 19392 89
all 19393
imp 19394 89
imp 2335 15627
imp 19395 19396
all 19397
imp 19398 89
imp 5514 19399
imp 19400 89
= 9286 51
imp 19402 89
all 19403
imp 19404 89
imp 19405 2262
imp 742 14298
all 19407
all 19408
imp 19409 761
imp 19410 89
imp 19411 89
imp 394 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 19420 3958
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
= 8606 5
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
imp 3485 19430
imp 13622 19431
imp 19432 89
imp 19425 19433
imp 19434 89
imp 19435 89
imp 3945 19436
imp 19437 89
imp 19438 89
imp 19406 19439
imp 19440 89
imp 19441 89
all 19442
imp 19443 89
imp 19401 19444
imp 19401 89
imp 19446 1600
imp 19447 89
imp 19445 19448
imp 19449 89
imp 19450 89
imp 19391 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
* 1305 1221
= 184 19459
imp 19460 89
all 19461
imp 19462 89
imp 19463 670
all 19464
all 19465
* 1221 703
s 19467
* 19468 5
s 19469
= 423 19470
imp 19471 89
all 19472
imp 19473 89
* 1 19470
+ 19475 127
= 17 19476
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
imp 19474 19481
imp 19482 89
imp 19483 89
imp 19466 19484
imp 19485 89
imp 19486 89
imp 394 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 19495 3984
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
spec 4001 2445 5557
spec 19503 262 19504
+ 17 142
= 127 19506
imp 19405 1288
imp 654 14298
all 19509
all 19510
imp 19511 4181
imp 19512 89
imp 19513 89
imp 394 19514
imp 19515 89
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 3958
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 19527 19433
imp 19528 89
imp 19529 89
imp 4201 19530
imp 19531 89
imp 19532 89
imp 19508 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19401 19538
imp 19446 2348
imp 19540 89
imp 19539 19541
imp 19542 89
imp 19543 89
imp 4192 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 19495 13741
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 5280 13783
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19559 14876
imp 19554 19560
* 1334 1342
= 184 19562
imp 19563 89
all 19564
imp 19565 89
imp 19566 670
all 19567
all 19568
s 19355
* 19570 5
s 19571
= 423 19572
imp 19573 89
all 19574
imp 19575 89
* 1 19572
+ 19577 127
= 17 19578
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
imp 19576 19583
imp 19584 89
imp 19585 89
imp 19569 19586
imp 19587 89
imp 19588 89
imp 394 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 19597 5410
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
imp 14647 5452
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 14654
imp 19602 19608
all 19609
* 1297 537
= 184 19611
imp 19612 89
all 19613
imp 19614 89
imp 19615 670
all 19616
all 19617
* 1305 399
s 19619
* 19620 5
s 19621
= 423 19622
imp 19623 89
all 19624
imp 19625 89
* 1 19622
+ 19627 127
= 17 19628
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
imp 19626 19633
imp 19634 89
imp 19635 89
imp 19618 19636
imp 19637 89
imp 19638 89
imp 394 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
imp 5701 2348
imp 707 5719
all 19649
all 19650
imp 19651 2586
imp 19652 89
imp 19653 89
imp 394 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 3958
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 3485 5748
imp 5742 19668
imp 19669 89
imp 19667 19670
imp 19671 89
imp 19672 89
imp 4105 19673
imp 19674 89
imp 19675 89
imp 19648 19676
imp 19677 89
imp 19678 89
all 19679
imp 19680 89
imp 5696 19681
imp 5764 2262
imp 19683 89
imp 19682 19684
imp 19685 89
imp 19686 89
imp 19647 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 5701 2262
imp 742 5719
all 19694
all 19695
imp 19696 761
imp 19697 89
imp 19698 89
imp 394 19699
imp 19700 89
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
imp 19707 3958
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
imp 19712 19670
imp 19713 89
imp 19714 89
imp 3945 19715
imp 19716 89
imp 19717 89
imp 19693 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 5696 19723
imp 5764 1600
imp 19725 89
imp 19724 19726
imp 19727 89
imp 19728 89
imp 772 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 4973
imp 19692 19735
all 19736
all 19737
spec 4979 399 5557
mp 3303 19739 5557
spec 19738 142 19740
spec 19610 1 19741
spec 19561 17 19742
mp 19456 19743 5557
mp 19549 19744 5557
+ 19355 485
= 184 19746
imp 19747 89
all 19748
imp 19749 89
imp 19750 670
all 19751
all 19752
+ 19363 262
s 19754
* 19755 5
s 19756
= 423 19757
imp 19758 89
all 19759
imp 19760 89
* 1 19757
+ 19762 127
= 17 19763
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
imp 19761 19768
imp 19769 89
imp 19770 89
imp 19753 19771
imp 19772 89
imp 19773 89
imp 394 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19405 3304
imp 1225 14298
all 19784
all 19785
imp 19786 5269
imp 19787 89
imp 19788 89
imp 394 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 19797 3958
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 19802 19433
imp 19803 89
imp 19804 89
imp 10732 19805
imp 19806 89
imp 19807 89
imp 19783 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 19401 19813
imp 19446 1288
imp 19815 89
imp 19814 19816
imp 19817 89
imp 19818 89
imp 19782 19819
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
+ 19459 537
= 184 19825
imp 19826 89
all 19827
imp 19828 89
imp 19829 670
all 19830
all 19831
+ 19467 399
s 19833
* 19834 5
s 19835
= 423 19836
imp 19837 89
all 19838
imp 19839 89
* 1 19836
+ 19841 127
= 17 19842
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
imp 19840 19847
imp 19848 89
imp 19849 89
imp 19832 19850
imp 19851 89
imp 19852 89
imp 394 19853
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 13636 5149
imp 1646 13653
all 19863
all 19864
imp 19865 10417
imp 19866 89
imp 19867 89
imp 394 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 3958
imp 19877 89
imp 19878 89
all 19879
imp 19880 89
imp 19881 13681
imp 19882 89
imp 19883 89
imp 11927 19884
imp 19885 89
imp 19886 89
imp 19862 19887
imp 19888 89
imp 19889 89
all 19890
imp 19891 89
imp 13632 19892
imp 13694 3304
imp 19894 89
imp 19893 19895
imp 19896 89
imp 19897 89
imp 19861 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
imp 19495 13783
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 19908 9374
imp 19903 19909
+ 19562 703
= 184 19911
imp 19912 89
all 19913
imp 19914 89
imp 19915 670
all 19916
all 19917
s 19746
* 19919 5
s 19920
= 423 19921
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
imp 394 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 19946 5410
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 19597 5452
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 119
imp 19951 19957
all 19958
* 1297 1305
+ 19960 537
= 184 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 670
all 19966
all 19967
+ 19459 399
s 19969
* 19970 5
s 19971
= 423 19972
imp 19973 89
all 19974
imp 19975 89
* 1 19972
+ 19977 127
= 17 19978
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
imp 19976 19983
imp 19984 89
imp 19985 89
imp 19968 19986
imp 19987 89
imp 19988 89
imp 394 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 19997 19687
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
= 184 19960
imp 20003 89
all 20004
imp 20005 89
imp 20006 670
all 20007
all 20008
s 19459
* 20010 5
s 20011
= 423 20012
imp 20013 89
all 20014
imp 20015 89
* 1 20012
+ 20017 127
= 17 20018
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
imp 20016 20023
imp 20024 89
imp 20025 89
imp 20009 20026
imp 20027 89
imp 20028 89
imp 394 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 19729
imp 20038 89
imp 20039 89
all 20040
imp 20041 89
imp 20042 119
imp 20002 20043
all 20044
all 20045
imp 5154 20046
* 5302 703
+ 20048 537
= 184 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 670
all 20054
all 20055
* 1334 485
+ 20057 399
s 20058
* 20059 5
s 20060
= 423 20061
imp 20062 89
all 20063
imp 20064 89
* 1 20061
+ 20066 127
= 17 20067
imp 20068 89
all 20069
imp 20070 89
imp 20071 89
imp 20065 20072
imp 20073 89
imp 20074 89
imp 20056 20075
imp 20076 89
imp 20077 89
imp 394 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 5789 2348
imp 707 5809
all 20088
all 20089
imp 20090 2586
imp 20091 89
imp 20092 89
imp 394 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 3958
imp 20102 89
imp 20103 89
all 20104
imp 20105 89
imp 3485 5841
imp 5834 20107
imp 20108 89
imp 20106 20109
imp 20110 89
imp 20111 89
imp 4105 20112
imp 20113 89
imp 20114 89
imp 20087 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 5784 20120
imp 5857 2262
imp 20122 89
imp 20121 20123
imp 20124 89
imp 20125 89
imp 20086 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
= 184 20048
imp 20132 89
all 20133
imp 20134 89
imp 20135 670
all 20136
all 20137
s 20057
* 20139 5
s 20140
= 423 20141
imp 20142 89
all 20143
imp 20144 89
* 1 20141
+ 20146 127
= 17 20147
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
imp 20145 20152
imp 20153 89
imp 20154 89
imp 20138 20155
imp 20156 89
imp 20157 89
imp 394 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 5789 2262
imp 742 5809
all 20168
all 20169
imp 20170 761
imp 20171 89
imp 20172 89
imp 394 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 20181 3958
imp 20182 89
imp 20183 89
all 20184
imp 20185 89
imp 20186 20109
imp 20187 89
imp 20188 89
imp 3945 20189
imp 20190 89
imp 20191 89
imp 20167 20192
imp 20193 89
imp 20194 89
all 20195
imp 20196 89
imp 5784 20197
imp 5857 1600
imp 20199 89
imp 20198 20200
imp 20201 89
imp 20202 89
imp 20166 20203
imp 20204 89
imp 20205 89
all 20206
imp 20207 89
imp 20208 119
imp 20131 20209
all 20210
all 20211
imp 17301 20212
all 20213
spec 4519 399 5557
spec 20214 142 20215
spec 20047 5 20216
+ 3350 17
= 20218 399
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
imp 536 20223
= 5 262
imp 5149 20225
imp 20224 89
imp 5148 20227
imp 20228 89
imp 20226 20229
mp 20228 5557 5557
intro 20231
intro 20232
mp 20230 5557 20233
intro 20234
dne 20235
mp 5148 20236 5636
mp 536 5557 5557
intro 20238
intro 20239
mp 20224 20237 20240
intro 20241
dne 20242
mp 536 20217 20243
spec 19959 127 20244
spec 19910 1 20245
imp 1181 19898
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
= 1 18457
imp 20230 89
imp 5149 1288
= 18452 399
imp 20255 89
imp 5154 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 5148 20261
imp 20262 89
imp 20254 20263
imp 20264 89
imp 7458 3304
* 537 399
+ 20267 1
= 20268 485
imp 20269 89
imp 17301 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
imp 17296 20275
imp 20276 89
imp 20266 20277
imp 20278 89
imp 7458 3578
+ 5515 5
= 20281 485
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
imp 5154 20286
imp 20287 89
imp 17296 20288
imp 20289 89
imp 20280 20290
imp 20291 89
imp 20292 20255
imp 20279 20293
imp 7907 3297
+ 8606 5
= 20296 537
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 17301 20301
imp 20302 89
imp 8319 20303
imp 20304 89
imp 20295 20305
imp 20306 89
imp 20307 17569
imp 17596 20308
all 20309
imp 2262 15627
= 2871 703
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 945 20316
imp 20317 89
imp 1000 20318
imp 20319 89
imp 20311 20320
imp 20321 89
= 2855 537
imp 20322 20323
imp 17621 20324
all 20325
all 20326
spec 3118 262 5557
spec 20327 399 20328
spec 20310 142 20329
spec 20294 5 20330
mp 20265 20331 5557
mp 20253 20332 5557
refl 18443
law 20334
subst 20252 18443 262 20333 20335
subst 20251 262 18443 20336 5557
mp 19824 20246 20337
mp 19456 20338 5557
subst 9374 1 19506 19745 20339
mp 19507 5557 20340
intro 20341
gen 20342
mp 19458 19505 20343
intro 20344
dne 20345
mp 19354 5557 20346
intro 20347
gen 20348
mp 19336 19353 20349
intro 20350
dne 20351
intro 20352
intro 20353
gen 20354
gen 20355
intro 20356
intro 20357
gen 20358
gen 20359
gen 20360
mp 5012 19321 20361
intro 20362
* 703 675
= 184 20364
imp 20365 89
all 20366
imp 20367 89
imp 20368 670
all 20369
all 20370
* 485 480
s 20372
* 20373 5
s 20374
= 423 20375
imp 20376 89
all 20377
imp 20378 89
* 1 20375
+ 20380 127
= 17 20381
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
imp 20379 20386
imp 20387 89
imp 20388 89
imp 20371 20389
imp 20390 89
imp 20391 89
imp 394 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 20400 4303
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
imp 17973 670
all 20406
all 20407
imp 20408 18016
imp 20409 89
imp 20410 89
imp 394 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
all 20417
imp 20418 89
imp 20419 4967
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
+ 1 183
= 5 20425
imp 20424 20426
imp 20405 20427
all 20428
all 20429
imp 4977 20430
all 20431
* 537 0
= 184 20433
imp 20434 89
all 20435
imp 20436 89
imp 20437 670
all 20438
all 20439
* 399 0
s 20441
* 20442 5
s 20443
= 423 20444
imp 20445 89
all 20446
imp 20447 89
* 1 20444
+ 20449 127
= 17 20450
imp 20451 89
all 20452
imp 20453 89
imp 20454 89
imp 20448 20455
imp 20456 89
imp 20457 89
imp 20440 20458
imp 20459 89
imp 20460 89
imp 394 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
all 20467
imp 20468 89
imp 20469 4130
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 1514 4157
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
= 5 16578
imp 20479 20480
imp 20474 20481
all 20482
all 20483
ind 4977
= 1 16580
refl 16578
law 20487
subst 20486 16578 1 16584 20488
imp 1514 4130
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 1514 4241
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 1514 4967
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20504 3095
imp 20499 20505
imp 1514 4447
imp 20507 89
imp 20508 89
all 20509
imp 20510 89
imp 1514 4507
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 20516 119
imp 20511 20517
all 20518
imp 20479 119
imp 20494 20520
all 20521
all 20522
spec 4167 0 5557
spec 20523 17 20524
spec 20519 5 20525
spec 20506 1 20526
imp 1181 4241
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
* 17 0
mul0 17
law 20534
subst 20532 20533 0 20535 5557
mp 20494 20527 20536
mp 20479 20537 5557
subst 3095 1 16578 20489 20538
intro 20539
intro 20540
gen 20541
gen 20542
mp 20484 20485 20543
imp 4512 89
all 20545
* 1221 650
= 184 20547
imp 20548 89
all 20549
imp 20550 89
imp 20551 670
all 20552
all 20553
s 4889
* 20555 5
s 20556
= 423 20557
imp 20558 89
all 20559
imp 20560 89
* 1 20557
+ 20562 127
= 17 20563
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
imp 20561 20568
imp 20569 89
imp 20570 89
imp 20554 20571
imp 20572 89
imp 20573 89
imp 394 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 3984
imp 20583 89
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
spec 4001 875 5557
spec 20590 127 20591
+ 5 283
= 17 20593
imp 5490 2262
imp 742 5227
all 20596
all 20597
imp 20598 761
imp 20599 89
imp 20600 89
imp 394 20601
imp 20602 89
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 3958
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 3485 5520
imp 5514 20615
imp 20616 89
imp 20614 20617
imp 20618 89
imp 20619 89
imp 3945 20620
imp 20621 89
imp 20622 89
imp 20595 20623
imp 20624 89
imp 20625 89
all 20626
imp 20627 89
imp 3303 20628
imp 5536 1600
imp 20630 89
imp 20629 20631
imp 20632 89
imp 20633 89
imp 4192 20634
imp 20635 89
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
all 20640
imp 5280 3984
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
spec 4001 127 5557
spec 20649 142 20650
+ 17 260
= 127 20652
= 480 0
imp 20654 1600
= 64 711
imp 20656 89
imp 5505 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 20654 89
imp 20663 5520
imp 5514 20664
imp 20665 89
imp 20662 20666
imp 20667 89
imp 20668 89
imp 20655 20669
imp 20670 89
imp 20671 89
imp 5491 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 3303 20677
imp 20678 5538
imp 20679 89
imp 20680 89
all 20681
= 711 0
imp 20683 1600
= 64 675
imp 20685 89
imp 583 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20683 89
imp 20692 2366
imp 2360 20693
imp 20694 89
imp 20691 20695
imp 20696 89
imp 20697 89
imp 20684 20698
imp 20699 89
imp 20700 89
imp 2347 20701
imp 20702 89
imp 20703 89
all 20704
imp 20705 89
imp 2342 20706
imp 20707 2384
imp 20708 89
imp 20709 89
all 20710
imp 20711 89
spec 2390 260 5557
spec 20712 262 20713
+ 127 263
= 142 20715
+ 25 51
+ 13 51
+ 142 480
= 20718 20719
+ 5 262
imp 19405 2348
imp 707 14298
all 20723
all 20724
imp 20725 2586
imp 20726 89
imp 20727 89
imp 394 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 20736 3958
imp 20737 89
imp 20738 89
all 20739
imp 20740 89
imp 20741 19433
imp 20742 89
imp 20743 89
imp 4105 20744
imp 20745 89
imp 20746 89
imp 20722 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 19401 20752
imp 19446 2262
imp 20754 89
imp 20753 20755
imp 20756 89
imp 20757 89
imp 5280 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
* 1342 1221
= 184 20764
imp 20765 89
all 20766
imp 20767 89
imp 20768 670
all 20769
all 20770
s 4386
* 20772 5
s 20773
= 423 20774
imp 20775 89
all 20776
imp 20777 89
* 1 20774
+ 20779 127
= 17 20780
imp 20781 89
all 20782
imp 20783 89
imp 20784 89
imp 20778 20785
imp 20786 89
imp 20787 89
imp 20771 20788
imp 20789 89
imp 20790 89
imp 394 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 20799 19544
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
* 1305 1342
= 184 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 670
all 20810
all 20811
s 20547
* 20813 5
s 20814
= 423 20815
imp 20816 89
all 20817
imp 20818 89
* 1 20815
+ 20820 127
= 17 20821
imp 20822 89
all 20823
imp 20824 89
imp 20825 89
imp 20819 20826
imp 20827 89
imp 20828 89
imp 20812 20829
imp 20830 89
imp 20831 89
imp 394 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 13636 3304
imp 1225 13653
all 20842
all 20843
imp 20844 5269
imp 20845 89
imp 20846 89
imp 394 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20855 3958
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 13681
imp 20861 89
imp 20862 89
imp 10732 20863
imp 20864 89
imp 20865 89
imp 20841 20866
imp 20867 89
imp 20868 89
all 20869
imp 20870 89
imp 13632 20871
imp 13694 1288
imp 20873 89
imp 20872 20874
imp 20875 89
imp 20876 89
imp 20840 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 14647 13783
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
= 127 14653
imp 20887 20888
imp 20882 20889
* 1334 1305
= 184 20891
imp 20892 89
all 20893
imp 20894 89
imp 20895 670
all 20896
all 20897
s 20764
* 20899 5
s 20900
= 423 20901
imp 20902 89
all 20903
imp 20904 89
* 1 20901
+ 20906 127
= 17 20907
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
imp 20905 20912
imp 20913 89
imp 20914 89
imp 20898 20915
imp 20916 89
imp 20917 89
imp 394 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 20926 5410
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 10262 5452
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20936 16370
imp 20931 20937
all 20938
spec 20939 17 5557
spec 20890 5 20940
mp 20804 20941 5557
mp 20763 20942 5557
subst 2869 17 20721 20943 7168
+ 17 399
+ 20945 5
+ 20946 51
+ 1 480
= 20947 20948
= 423 2062
imp 20950 89
all 20951
imp 20952 89
+ 2067 127
= 17 20954
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 20953 20959
imp 20960 89
imp 20961 89
imp 2059 20962
imp 20963 89
imp 20964 89
imp 394 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
imp 20973 19819
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 14647 13699
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
= 423 1728
imp 20984 89
all 20985
imp 20986 89
+ 1733 127
= 17 20988
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
imp 20987 20993
imp 20994 89
imp 20995 89
imp 1725 20996
imp 20997 89
imp 20998 89
imp 394 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 21007 19898
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 19405 1600
imp 536 14298
all 21014
all 21015
imp 21016 572
imp 21017 89
imp 21018 89
imp 394 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 21027 20686
imp 21028 89
imp 21029 89
all 21030
imp 21031 89
imp 20692 19430
imp 13622 21033
imp 21034 89
imp 21032 21035
imp 21036 89
imp 21037 89
imp 20684 21038
imp 21039 89
imp 21040 89
imp 21013 21041
imp 21042 89
imp 21043 89
all 21044
imp 21045 89
imp 19401 21046
imp 19446 206
imp 21048 89
imp 21047 21049
imp 21050 89
= 142 25
imp 21051 21052
imp 21012 21053
imp 20983 21054
imp 10262 14260
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
= 423 1799
imp 21061 89
all 21062
imp 21063 89
+ 1804 127
= 17 21065
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
imp 21064 21070
imp 21071 89
imp 21072 89
imp 1796 21073
imp 21074 89
imp 21075 89
imp 394 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21084 5410
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
imp 13636 1600
= 675 0
imp 21091 1600
imp 536 13653
all 21093
all 21094
imp 21095 572
imp 21096 89
imp 21097 89
imp 394 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
all 21104
imp 21105 89
= 64 1229
imp 21107 89
imp 21106 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 21091 89
imp 21114 13678
imp 5284 21115
imp 21116 89
imp 21113 21117
imp 21118 89
imp 21119 89
imp 21092 21120
imp 21121 89
imp 21122 89
imp 21090 21123
imp 21124 89
imp 21125 89
all 21126
imp 21127 89
imp 13632 21128
imp 13694 206
imp 21130 89
imp 21129 21131
imp 21132 89
= 5 128
imp 21133 21134
imp 21089 21135
imp 21060 21136
all 21137
imp 5701 1288
imp 654 5719
all 21140
all 21141
imp 21142 4181
imp 21143 89
imp 21144 89
imp 394 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 21153 3958
imp 21154 89
imp 21155 89
all 21156
imp 21157 89
imp 21158 19670
imp 21159 89
imp 21160 89
imp 4201 21161
imp 21162 89
imp 21163 89
imp 21139 21164
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
imp 5696 21169
imp 5764 2348
imp 21171 89
imp 21170 21172
imp 21173 89
imp 21174 89
imp 12008 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
= 423 8632
imp 21181 89
all 21182
imp 21183 89
+ 8637 127
= 17 21185
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 21184 21190
imp 21191 89
imp 21192 89
imp 8629 21193
imp 21194 89
imp 21195 89
imp 394 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
all 21202
imp 21203 89
imp 21204 19687
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 5300 1600
= 1229 0
imp 21211 1600
imp 536 5318
all 21213
all 21214
imp 21215 572
imp 21216 89
imp 21217 89
imp 394 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
= 64 1650
imp 21227 89
imp 21226 21228
imp 21229 89
imp 21230 89
all 21231
imp 21232 89
imp 21211 89
imp 21234 5347
imp 5341 21235
imp 21236 89
imp 21233 21237
imp 21238 89
imp 21239 89
imp 21212 21240
imp 21241 89
imp 21242 89
imp 21210 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 5295 21248
imp 5363 206
imp 21250 89
imp 21249 21251
imp 21252 89
imp 21253 4336
imp 21209 21254
imp 21180 21255
all 21256
all 21257
imp 12177 4241
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
= 423 8728
imp 21264 89
all 21265
imp 21266 89
+ 8733 127
= 17 21268
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
imp 21267 21273
imp 21274 89
imp 21275 89
imp 8725 21276
imp 21277 89
imp 21278 89
imp 394 21279
imp 21280 89
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21287 4303
imp 21288 89
imp 21289 89
all 21290
imp 21291 89
= 1650 0
imp 21293 1600
= 64 1615
imp 21295 89
imp 2562 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 21293 89
imp 21302 2570
imp 2532 21303
imp 21304 89
imp 21301 21305
imp 21306 89
imp 21307 89
imp 21294 21308
imp 21309 89
imp 21310 89
imp 3693 21311
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
imp 3731 21316
imp 21317 3735
imp 21318 89
imp 21319 4336
imp 21292 21320
imp 21263 21321
all 21322
all 21323
all 21324
spec 4343 262 5557
spec 21325 399 21326
spec 21258 5 21327
spec 21138 127 21328
spec 21055 1 21329
mp 20763 21330 5557
mp 20978 21331 5557
mp 20680 21332 5557
subst 3725 127 8 21333 7842
= 20947 1
+ 1 20721
+ 51 21336
+ 8 263
+ 18 480
= 1 21339
= 21339 1
+ 13 17022
+ 51 399
+ 6025 21343
= 21344 1
+ 51 20721
+ 1 21346
+ 5 246
= 21348 16816
spec 34 1 5557
spec 33 51 21350
spec 21349 20721 21351
+ 5 17022
+ 1 21353
+ 17 21343
+ 5 21355
= 21356 8
spec 16790 262 16791
refl 21354
law 21359
subst 21357 21353 21346 21358 21360
spec 14975 17022 14977
subst 21345 21354 21347 21361 21362
subst 21345 21347 21337 21352 21363
+ 13 263
+ 6025 480
= 21366 14974
= 1290 14653
spec 15 262 5557
spec 21368 51 21369
+ 399 51
= 1 21371
= 21371 1
s 13872
= 21374 208
add0 262
law 21376
refl 17084
law 21378
subst 21375 13862 262 21377 21379
addS 262 0
law 21381
subst 21373 17084 263 21380 21382
refl 17081
law 21384
subst 21372 17081 263 21383 21385
subst 14011 17081 17022 21370 21386
refl 21365
law 21388
subst 21367 263 17022 21387 21389
= 21339 20948
refl 21338
law 21392
subst 21391 8 13 14989 21393
subst 21341 21365 21342 21390 21394
subst 21341 21342 21337 21364 21395
subst 21340 21338 21337 21396 21393
+ 21336 51
+ 5 20945
+ 21399 51
= 21400 1
+ 20721 51
+ 1 21402
+ 20945 51
+ 5 21404
= 21405 8
= 21404 1
+ 5 17081
+ 17 21371
= 21409 25
refl 21408
law 21411
subst 21410 17081 17022 21370 21412
+ 20945 1
+ 17 1290
= 21414 21415
spec 9429 262 9430
spec 21416 51 21417
subst 21407 21408 21353 21413 21418
subst 21407 21353 21346 21358 21419
refl 21403
law 21421
subst 21406 21402 21346 21420 21422
+ 21399 1
+ 5 21414
= 21424 21425
spec 22 20721 14976
spec 21426 51 21427
subst 21401 21403 21347 21423 21428
subst 21401 21347 21337 21352 21429
= 20947 4744
+ 20721 1
= 20946 1
+ 5 14197
spec 32 262 14938
+ 17 13938
= 21436 25
spec 21368 1 21369
refl 14953
law 21439
subst 21437 2618 14197 21438 21440
spec 21416 1 21417
subst 21433 14953 21434 21441 21442
subst 21433 21434 21336 21435 21443
+ 21432 51
refl 21445
law 21446
subst 21431 21432 21336 21444 21447
subst 21335 21398 21337 21430 21448
subst 21335 21337 21338 21397 21449
subst 20949 8 127 21334 21450
subst 20720 20721 17 20944 21451
* 1342 1615
= 184 21453
imp 21454 89
all 21455
imp 21456 89
imp 21457 670
all 21458
all 21459
s 4754
* 21461 5
s 21462
= 423 21463
imp 21464 89
all 21465
imp 21466 89
* 1 21463
+ 21468 127
= 17 21469
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
imp 21467 21474
imp 21475 89
imp 21476 89
imp 21460 21477
imp 21478 89
imp 21479 89
imp 394 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 19405 5149
imp 1646 14298
all 21490
all 21491
imp 21492 10417
imp 21493 89
imp 21494 89
imp 394 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21503 3958
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
imp 21508 19433
imp 21509 89
imp 21510 89
imp 11927 21511
imp 21512 89
imp 21513 89
imp 21489 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
imp 19401 21519
imp 19446 3304
imp 21521 89
imp 21520 21522
imp 21523 89
imp 21524 89
imp 21488 21525
imp 21526 89
imp 21527 89
all 21528
imp 21529 89
* 1305 1343
= 184 21531
imp 21532 89
all 21533
imp 21534 89
imp 21535 670
all 21536
all 21537
* 1221 1650
s 21539
* 21540 5
s 21541
= 423 21542
imp 21543 89
all 21544
imp 21545 89
* 1 21542
+ 21547 127
= 17 21548
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
imp 21546 21553
imp 21554 89
imp 21555 89
imp 21538 21556
imp 21557 89
imp 21558 89
imp 394 21559
imp 21560 89
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 13636 7458
imp 1611 13653
all 21569
all 21570
imp 21571 7871
imp 21572 89
imp 21573 89
imp 394 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
imp 21582 3958
imp 21583 89
imp 21584 89
all 21585
imp 21586 89
imp 21587 13681
imp 21588 89
imp 21589 89
imp 12097 21590
imp 21591 89
imp 21592 89
imp 21568 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
imp 13632 21598
imp 13694 5149
imp 21600 89
imp 21599 21601
imp 21602 89
imp 21603 89
imp 21567 21604
imp 21605 89
imp 21606 89
all 21607
imp 21608 89
+ 128 51
= 262 21610
imp 21051 21611
imp 20882 21612
imp 21609 21613
* 1334 1306
= 184 21615
imp 21616 89
all 21617
imp 21618 89
imp 21619 670
all 21620
all 21621
s 21453
* 21623 5
s 21624
= 423 21625
imp 21626 89
all 21627
imp 21628 89
* 1 21625
+ 21630 127
= 17 21631
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
imp 21629 21636
imp 21637 89
imp 21638 89
imp 21622 21639
imp 21640 89
imp 21641 89
imp 394 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
imp 21647 89
all 21648
imp 21649 89
imp 5300 7907
imp 1600 7907
imp 1338 5318
all 21653
all 21654
imp 21655 7925
imp 21656 89
imp 21657 89
imp 394 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
imp 21666 3958
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 21671 5350
imp 21672 89
imp 21673 89
imp 21652 21674
imp 21675 89
imp 21676 89
imp 21651 21677
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 5295 21682
imp 5363 7458
imp 21684 89
imp 21683 21685
imp 21686 89
imp 21687 89
imp 21650 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
= 399 4867
imp 21133 21694
imp 20931 21695
imp 21693 21696
all 21697
* 1297 6075
= 184 21699
imp 21700 89
all 21701
imp 21702 89
imp 21703 670
all 21704
all 21705
s 21531
* 21707 5
s 21708
= 423 21709
imp 21710 89
all 21711
imp 21712 89
* 1 21709
+ 21714 127
= 17 21715
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
imp 21713 21720
imp 21721 89
imp 21722 89
imp 21706 21723
imp 21724 89
imp 21725 89
imp 394 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 21175
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
* 1297 1334
= 184 21740
imp 21741 89
all 21742
imp 21743 89
imp 21744 670
all 21745
all 21746
s 20805
* 21748 5
s 21749
= 423 21750
imp 21751 89
all 21752
imp 21753 89
* 1 21750
+ 21755 127
= 17 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21754 21761
imp 21762 89
imp 21763 89
imp 21747 21764
imp 21765 89
imp 21766 89
imp 394 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 21775 19687
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 21253 4868
imp 21780 21781
imp 21739 21782
all 21783
all 21784
* 5302 1229
= 184 21786
imp 21787 89
all 21788
imp 21789 89
imp 21790 670
all 21791
all 21792
* 1334 711
s 21794
* 21795 5
s 21796
= 423 21797
imp 21798 89
all 21799
imp 21800 89
* 1 21797
+ 21802 127
= 17 21803
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
imp 21801 21808
imp 21809 89
imp 21810 89
imp 21793 21811
imp 21812 89
imp 21813 89
imp 394 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
imp 5789 1288
imp 654 5809
all 21824
all 21825
imp 21826 4181
imp 21827 89
imp 21828 89
imp 394 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
all 21835
imp 21836 89
imp 21837 3958
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 20109
imp 21843 89
imp 21844 89
imp 4201 21845
imp 21846 89
imp 21847 89
imp 21823 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 5784 21853
imp 5857 2348
imp 21855 89
imp 21854 21856
imp 21857 89
imp 21858 89
imp 21822 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 20166 20126
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 5733 4841
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 4847 5748
imp 5742 21875
imp 21876 89
imp 21874 21877
imp 21878 89
imp 21879 89
imp 4839 21880
imp 21881 89
imp 21882 89
imp 5702 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 5696 21888
imp 21889 5766
imp 21890 89
imp 21891 4868
imp 21869 21892
imp 21864 21893
all 21894
all 21895
all 21896
imp 19401 21897
spec 4876 399 5557
spec 21898 262 21899
mp 3303 21900 5557
spec 21785 142 21901
spec 21698 17 21902
spec 21614 1 21903
mp 21530 21904 5557
mp 20804 21905 5557
mp 20680 21906 5557
subst 13888 20717 20715 21452 21907
mp 20716 5557 21908
intro 21909
gen 21910
mp 20682 20714 21911
intro 21912
dne 21913
mp 20653 5557 21914
intro 21915
gen 21916
mp 20641 20651 21917
intro 21918
dne 21919
mp 20594 5557 21920
intro 21921
gen 21922
mp 20546 20592 21923
intro 21924
dne 21925
intro 21926
intro 21927
gen 21928
gen 21929
intro 21930
gen 21931
mp 20432 20544 21932
intro 21933
gen 21934
mp 4980 20363 21935
intro 21936
= 262 208
imp 21938 89
all 21939
spec 251 142 5557
spec 5621 142 5626
mp 5619 21942 5628
mp 2532 5557 5557
intro 21944
intro 21945
mp 4198 5557 21946
intro 21947
dne 21948
mp 2532 21943 21949
mp 10226 21941 21950
+ 18 51
= 127 21952
+ 20764 485
= 184 21954
imp 21955 89
all 21956
imp 21957 89
imp 21958 670
all 21959
all 21960
+ 4386 262
s 21962
* 21963 5
s 21964
= 423 21965
imp 21966 89
all 21967
imp 21968 89
* 1 21965
+ 21970 127
= 17 21971
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
imp 21969 21976
imp 21977 89
imp 21978 89
imp 21961 21979
imp 21980 89
imp 21981 89
imp 394 21982
imp 21983 89
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21990 19451
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
all 21996
+ 20805 537
= 184 21998
imp 21999 89
all 22000
imp 22001 89
imp 22002 670
all 22003
all 22004
+ 20547 399
s 22006
* 22007 5
s 22008
= 423 22009
imp 22010 89
all 22011
imp 22012 89
* 1 22009
+ 22014 127
= 17 22015
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
imp 22013 22020
imp 22021 89
imp 22022 89
imp 22005 22023
imp 22024 89
imp 22025 89
imp 394 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 22034 3984
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
+ 3407 1
spec 4001 22043 5557
spec 22042 262 22044
+ 3404 51
= 142 22046
= 4762 0
imp 22048 1600
= 64 20364
imp 22050 89
imp 21027 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
imp 22048 89
imp 22057 19430
imp 13622 22058
imp 22059 89
imp 22056 22060
imp 22061 89
imp 22062 89
imp 22049 22063
imp 22064 89
imp 22065 89
imp 21013 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 19401 22071
imp 22072 21049
imp 22073 89
imp 22074 89
all 22075
= 20364 0
imp 22077 1600
= 64 4754
imp 22079 89
imp 583 22080
imp 22081 89
imp 22082 89
all 22083
imp 22084 89
imp 22077 89
imp 22086 2366
imp 2360 22087
imp 22088 89
imp 22085 22089
imp 22090 89
imp 22091 89
imp 22078 22092
imp 22093 89
imp 22094 89
imp 2347 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
imp 2342 22100
imp 22101 2384
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
* 399 263
spec 2390 22107 5557
spec 22106 399 22108
+ 648 51
= 262 22110
= 399 1
+ 1825 51
= 13 22113
imp 20840 19898
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
imp 22034 13741
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
+ 20891 703
= 184 22125
imp 22126 89
all 22127
imp 22128 89
imp 22129 670
all 22130
all 22131
s 21954
* 22133 5
s 22134
= 423 22135
imp 22136 89
all 22137
imp 22138 89
* 1 22135
+ 22140 127
= 17 22141
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
imp 22139 22146
imp 22147 89
imp 22148 89
imp 22132 22149
imp 22150 89
imp 22151 89
imp 394 22152
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
imp 22157 89
all 22158
imp 22159 89
imp 22160 5368
imp 22161 89
imp 22162 89
all 22163
imp 22164 89
imp 20926 5452
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
imp 22170 3095
imp 22165 22171
+ 21740 650
= 184 22173
imp 22174 89
all 22175
imp 22176 89
imp 22177 670
all 22178
all 22179
s 21998
* 22181 5
s 22182
= 423 22183
imp 22184 89
all 22185
imp 22186 89
* 1 22183
+ 22188 127
= 17 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22187 22194
imp 22195 89
imp 22196 89
imp 22180 22197
imp 22198 89
imp 22199 89
imp 394 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 22208 19687
imp 22209 89
imp 22210 89
all 22211
imp 22212 89
imp 21775 19729
imp 22214 89
imp 22215 89
all 22216
imp 22217 89
imp 22218 119
imp 22213 22219
all 22220
= 423 537
imp 22222 89
all 22223
imp 22224 89
* 5302 1297
+ 22226 537
= 184 22227
imp 22228 89
all 22229
imp 22230 89
imp 22231 670
all 22232
all 22233
+ 20891 399
s 22235
* 22236 5
s 22237
= 423 22238
imp 22239 89
all 22240
imp 22241 89
* 1 22238
+ 22243 127
= 17 22244
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
imp 22242 22249
imp 22250 89
imp 22251 89
imp 22234 22252
imp 22253 89
imp 22254 89
imp 394 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 22263 20126
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
= 184 22226
imp 22269 89
all 22270
imp 22271 89
imp 22272 670
all 22273
all 22274
s 20891
* 22276 5
s 22277
= 423 22278
imp 22279 89
all 22280
imp 22281 89
* 1 22278
+ 22283 127
= 17 22284
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
imp 22282 22289
imp 22290 89
imp 22291 89
imp 22275 22292
imp 22293 89
imp 22294 89
imp 394 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
imp 22303 20203
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 22308 119
imp 22268 22309
all 22310
all 22311
imp 17301 22312
* 5703 703
+ 22314 537
= 184 22315
imp 22316 89
all 22317
imp 22318 89
imp 22319 670
all 22320
all 22321
* 1297 485
+ 22323 399
s 22324
* 22325 5
s 22326
= 423 22327
imp 22328 89
all 22329
imp 22330 89
* 1 22327
+ 22332 127
= 17 22333
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
imp 22331 22338
imp 22339 89
imp 22340 89
imp 22322 22341
imp 22342 89
imp 22343 89
imp 394 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
imp 22349 89
all 22350
imp 22351 89
imp 6474 3958
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 3485 5966
imp 5959 22358
imp 22359 89
imp 22357 22360
imp 22361 89
imp 22362 89
imp 4105 22363
imp 22364 89
imp 22365 89
imp 6460 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
imp 5907 22371
imp 22372 6496
imp 22373 89
imp 22374 89
imp 22352 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
= 184 22314
imp 22381 89
all 22382
imp 22383 89
imp 22384 670
all 22385
all 22386
s 22323
* 22388 5
s 22389
= 423 22390
imp 22391 89
all 22392
imp 22393 89
* 1 22390
+ 22395 127
= 17 22396
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
imp 22394 22401
imp 22402 89
imp 22403 89
imp 22387 22404
imp 22405 89
imp 22406 89
imp 394 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
imp 22412 89
all 22413
imp 22414 89
imp 6042 3958
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 22360
imp 22421 89
imp 22422 89
imp 3945 22423
imp 22424 89
imp 22425 89
imp 6027 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 5907 22431
imp 22432 6064
imp 22433 89
imp 22434 89
imp 22415 22435
imp 22436 89
imp 22437 89
all 22438
imp 22439 89
imp 22440 119
imp 22380 22441
all 22442
all 22443
imp 17583 22444
all 22445
spec 4519 485 5557
spec 22446 399 22447
spec 22313 17 22448
subst 15627 485 183 5557 15629
subst 18542 183 485 22450 18543
mp 22225 22449 22451
spec 22221 5 22452
spec 22172 142 22453
mp 22124 22454 5557
mp 22119 22455 5557
subst 2336 5 142 22456 6457
= 2618 22113
imp 20683 1288
imp 19522 20686
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
imp 22464 21035
imp 22465 89
imp 22466 89
imp 22459 22467
imp 22468 89
imp 22469 89
imp 19508 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 22077 2262
imp 13761 22080
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22086 13678
imp 5284 22482
imp 22483 89
imp 22481 22484
imp 22485 89
imp 22486 89
imp 22476 22487
imp 22488 89
imp 22489 89
imp 13747 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 21128 4745
imp 22495 22496
= 4754 0
imp 22498 2262
= 64 21539
imp 22500 89
imp 5430 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
imp 22498 89
imp 22507 5347
imp 5341 22508
imp 22509 89
imp 22506 22510
imp 22511 89
imp 22512 89
imp 22499 22513
imp 22514 89
imp 22515 89
imp 5416 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
imp 21248 4745
imp 22521 22522
all 22523
* 1221 127
= 22525 0
imp 22526 2262
* 1342 142
= 64 22528
imp 22529 89
imp 19707 22530
imp 22531 89
imp 22532 89
all 22533
imp 22534 89
imp 22526 89
imp 22536 5748
imp 5742 22537
imp 22538 89
imp 22535 22539
imp 22540 89
imp 22541 89
imp 22527 22542
imp 22543 89
imp 22544 89
imp 19693 22545
imp 22546 89
imp 22547 89
all 22548
imp 22549 89
imp 5733 2351
imp 22551 89
imp 22552 89
all 22553
imp 22554 89
imp 2361 5748
imp 5742 22556
imp 22557 89
imp 22555 22558
imp 22559 89
imp 22560 89
imp 2349 22561
imp 22562 89
imp 22563 89
imp 5702 22564
imp 22565 89
imp 22566 89
all 22567
imp 22568 89
imp 22569 4745
imp 22550 22570
all 22571
all 22572
imp 207 22573
imp 13622 22574
spec 4752 485 5557
spec 22575 480 22576
mp 5514 5557 5557
intro 22578
intro 22579
mp 19400 5557 22580
intro 22581
dne 22582
mp 5514 22577 22583
= 0 480
= 246 711
imp 22586 89
all 22587
imp 22588 89
spec 7729 480 7730
spec 455 399 5557
mp 22589 22590 22591
= 1 711
refl 480
law 22594
subst 22593 480 0 5557 22595
mp 22585 22592 22596
intro 22597
mp 20663 22584 22598
spec 22524 1 22599
spec 22497 127 22600
mp 22072 5557 5557
intro 22602
intro 22603
mp 22073 5557 22604
intro 22605
dne 22606
mp 19401 22607 5557
mp 22071 22601 22608
imp 19401 22475
imp 22610 19541
mp 22610 5557 5557
intro 22612
intro 22613
mp 22611 5557 22614
intro 22615
dne 22616
mp 19401 22617 5557
mp 22475 22609 22618
subst 4882 1 16795 22619 9063
+ 262 17058
= 22621 1
= 1 22113
= 22113 1
= 22113 4744
refl 22110
law 22626
subst 22625 648 14088 14200 22627
subst 22624 17106 17015 17135 22628
subst 22623 22110 17015 22629 22627
= 22621 2618
+ 142 16795
refl 22632
law 22633
subst 22631 16795 17020 17057 22634
subst 22622 17025 17015 17042 22635
subst 22622 17015 22110 22630 22636
subst 22458 16795 1 22620 22637
subst 22114 142 5 22457 22638
+ 4395 127
s 22640
= 22641 0
imp 22642 1600
+ 4889 142
s 22644
= 64 22645
imp 22646 89
imp 21027 22647
imp 22648 89
imp 22649 89
all 22650
imp 22651 89
imp 22642 89
imp 22653 19430
imp 13622 22654
imp 22655 89
imp 22652 22656
imp 22657 89
imp 22658 89
imp 22643 22659
imp 22660 89
imp 22661 89
imp 21013 22662
imp 22663 89
imp 22664 89
all 22665
imp 22666 89
imp 19401 22667
imp 22668 21049
imp 22669 89
= 184 22181
imp 22671 89
all 22672
imp 22673 89
imp 22674 670
all 22675
all 22676
s 22007
* 22678 5
s 22679
= 423 22680
imp 22681 89
all 22682
imp 22683 89
* 1 22680
+ 22685 127
= 17 22686
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
imp 22684 22691
imp 22692 89
imp 22693 89
imp 22677 22694
imp 22695 89
imp 22696 89
imp 394 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 22705 21604
imp 22706 89
imp 22707 89
all 22708
imp 22709 89
s 22125
= 184 22711
imp 22712 89
all 22713
imp 22714 89
imp 22715 670
all 22716
all 22717
s 22133
* 22719 5
s 22720
= 423 22721
imp 22722 89
all 22723
imp 22724 89
* 1 22721
+ 22726 127
= 17 22727
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
imp 22725 22732
imp 22733 89
imp 22734 89
imp 22718 22735
imp 22736 89
imp 22737 89
imp 394 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 21688
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
= 22645 0
imp 22752 1600
= 64 21963
imp 22754 89
imp 21106 22755
imp 22756 89
imp 22757 89
all 22758
imp 22759 89
imp 22752 89
imp 22761 13678
imp 5284 22762
imp 22763 89
imp 22760 22764
imp 22765 89
imp 22766 89
imp 22753 22767
imp 22768 89
imp 22769 89
imp 21090 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 13632 22775
imp 22776 21131
imp 22777 89
= 399 25
imp 22778 22779
imp 22751 22780
imp 22165 22781
imp 5701 3304
imp 1225 5719
all 22784
all 22785
imp 22786 5269
imp 22787 89
imp 22788 89
imp 394 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
imp 22797 3958
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
imp 22802 19670
imp 22803 89
imp 22804 89
imp 10732 22805
imp 22806 89
imp 22807 89
imp 22783 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
imp 5696 22813
imp 5764 1288
imp 22815 89
imp 22814 22816
imp 22817 89
imp 22818 89
imp 22208 22819
imp 22820 89
imp 22821 89
all 22822
imp 22823 89
s 22173
= 184 22825
imp 22826 89
all 22827
imp 22828 89
imp 22829 670
all 22830
all 22831
s 22181
* 22833 5
s 22834
= 423 22835
imp 22836 89
all 22837
imp 22838 89
* 1 22835
+ 22840 127
= 17 22841
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
imp 22839 22846
imp 22847 89
imp 22848 89
imp 22832 22849
imp 22850 89
imp 22851 89
imp 394 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
all 22858
imp 22859 89
imp 22860 19687
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
= 21963 0
imp 22866 1600
= 64 22007
imp 22868 89
imp 21226 22869
imp 22870 89
imp 22871 89
all 22872
imp 22873 89
imp 22866 89
imp 22875 5347
imp 5341 22876
imp 22877 89
imp 22874 22878
imp 22879 89
imp 22880 89
imp 22867 22881
imp 22882 89
imp 22883 89
imp 21210 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 5295 22889
imp 22890 21251
imp 22891 89
imp 22892 21134
imp 22865 22893
imp 22824 22894
all 22895
+ 22226 1221
= 184 22897
imp 22898 89
all 22899
imp 22900 89
imp 22901 670
all 22902
all 22903
* 22711 5
s 22905
= 423 22906
imp 22907 89
all 22908
imp 22909 89
* 1 22906
+ 22911 127
= 17 22912
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
imp 22910 22917
imp 22918 89
imp 22919 89
imp 22904 22920
imp 22921 89
imp 22922 89
imp 394 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
all 22929
imp 22930 89
imp 22931 21859
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
s 22897
= 184 22937
imp 22938 89
all 22939
imp 22940 89
imp 22941 670
all 22942
all 22943
s 22711
* 22945 5
s 22946
= 423 22947
imp 22948 89
all 22949
imp 22950 89
* 1 22947
+ 22952 127
= 17 22953
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
imp 22951 22958
imp 22959 89
imp 22960 89
imp 22944 22961
imp 22962 89
imp 22963 89
imp 394 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
imp 22972 20126
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
= 22007 0
imp 22978 1600
= 64 22133
imp 22980 89
imp 5733 22981
imp 22982 89
imp 22983 89
all 22984
imp 22985 89
imp 22978 89
imp 22987 5748
imp 5742 22988
imp 22989 89
imp 22986 22990
imp 22991 89
imp 22992 89
imp 22979 22993
imp 22994 89
imp 22995 89
imp 5702 22996
imp 22997 89
imp 22998 89
all 22999
imp 23000 89
imp 5696 23001
imp 23002 5766
imp 23003 89
imp 23004 4336
imp 22977 23005
imp 22936 23006
all 23007
all 23008
* 5703 5302
+ 23010 1342
= 184 23011
imp 23012 89
all 23013
imp 23014 89
imp 23015 670
all 23016
all 23017
* 22825 5
s 23019
= 423 23020
imp 23021 89
all 23022
imp 23023 89
* 1 23020
+ 23025 127
= 17 23026
imp 23027 89
all 23028
imp 23029 89
imp 23030 89
imp 23024 23031
imp 23032 89
imp 23033 89
imp 23018 23034
imp 23035 89
imp 23036 89
imp 394 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23045 4241
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
s 23011
= 184 23051
imp 23052 89
all 23053
imp 23054 89
imp 23055 670
all 23056
all 23057
s 22825
* 23059 5
s 23060
= 423 23061
imp 23062 89
all 23063
imp 23064 89
* 1 23061
+ 23066 127
= 17 23067
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
imp 23065 23072
imp 23073 89
imp 23074 89
imp 23058 23075
imp 23076 89
imp 23077 89
imp 394 23078
imp 23079 89
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
all 23084
imp 23085 89
imp 23086 4303
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
= 22133 0
imp 23092 1600
= 64 22181
imp 23094 89
imp 2562 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 23092 89
imp 23101 2570
imp 2532 23102
imp 23103 89
imp 23100 23104
imp 23105 89
imp 23106 89
imp 23093 23107
imp 23108 89
imp 23109 89
imp 3693 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
imp 3731 23115
imp 23116 3735
imp 23117 89
imp 23118 4336
imp 23091 23119
imp 23050 23120
all 23121
all 23122
all 23123
+ 4897 17
spec 4343 23125 5557
spec 23124 485 23126
spec 23009 5 23127
spec 22896 262 23128
spec 22782 1 23129
mp 22124 23130 5557
imp 1181 21688
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
s 23125
= 1 22641
+ 16570 127
s 23139
* 1 711
= 23140 23141
* 283 485
+ 23143 127
s 23144
= 23145 1
+ 17 16665
+ 51 23147
* 183 480
* 283 711
= 1 23150
= 23150 1
* 16786 21343
+ 51 485
* 17020 23154
= 23155 1
+ 17 16652
+ 21343 23157
+ 127 16669
+ 23154 23159
= 23160 1
+ 399 23157
+ 51 23162
+ 485 23159
+ 51 23164
= 23165 246
= 23164 1
+ 17 16714
+ 127 16716
= 23169 128
refl 23168
law 23171
subst 23170 16714 16665 16719 23172
+ 485 128
+ 127 3306
= 23174 23175
spec 16687 17 16688
spec 23176 16652 23177
subst 23167 23168 23147 23173 23178
refl 23163
law 23180
subst 23166 23162 23147 23179 23181
+ 23154 1
+ 51 3306
= 23183 23184
spec 16818 399 16819
spec 23185 23157 23186
subst 23161 23163 23148 23182 23187
* 51 21343
* 17 21343
+ 23189 23190
* 51 23154
* 127 23154
+ 23192 23193
= 23194 1
+ 21343 23190
+ 23154 23193
= 23197 23183
= 23193 1
+ 19031 16652
+ 18492 16669
= 23201 17702
refl 23200
law 23203
subst 23202 19031 17 19041 23204
spec 19048 399 19054
subst 23199 23200 23157 23205 23206
refl 23196
law 23208
subst 23198 23190 23157 23207 23209
+ 1 23193
= 23194 23211
= 23192 1
* 51 51
+ 23214 16551
+ 23214 16553
= 23216 1
+ 51 16551
+ 51 16553
= 23219 246
refl 23218
law 23221
subst 23220 16551 399 16557 23222
+ 1 16553
= 23216 23224
spec 56 51 5557
refl 23215
law 23227
subst 23225 23214 51 23226 23228
subst 23217 23218 21343 23223 23229
* 51 246
+ 23214 55
= 23231 23232
* 51 8
+ 380 55
= 23234 23235
all 23236
spec 74 51 5557
spec 23237 51 23238
spec 23233 399 23239
subst 23213 23215 21343 23230 23240
refl 23191
law 23242
subst 23212 23189 21343 23241 23243
subst 23195 23196 23158 23210 23244
* 17020 1
+ 55 821
= 23246 23247
spec 16564 17 16565
spec 23248 21343 23249
subst 23156 23191 23158 23245 23250
subst 23156 23158 23148 23188 23251
* 16786 480
* 17020 711
= 23254 23246
= 711 1
spec 16548 51 16549
+ 485 51
= 1 23258
= 23258 1
s 13910
= 23261 208
add0 399
law 23263
refl 21374
law 23265
subst 23262 13872 399 23264 23266
addS 399 0
law 23268
subst 23260 21374 480 23267 23269
refl 21371
law 23271
subst 23259 21371 480 23270 23272
subst 23256 21371 21343 23257 23273
refl 23253
law 23275
subst 23255 480 21343 23274 23276
= 23150 23141
refl 23149
law 23279
subst 23278 183 16786 17526 23280
subst 23152 23253 23153 23277 23281
subst 23152 23153 23148 23252 23282
subst 23151 23149 23148 23283 23280
+ 23147 51
+ 127 16670
+ 23286 51
= 23287 1
+ 51 16665
+ 17 23289
+ 127 246
+ 51 128
= 23291 23292
+ 142 8
+ 5 143
= 23294 23295
all 23296
spec 34 17 5557
spec 23297 51 23298
spec 23293 16665 23299
+ 16665 51
+ 17 23301
+ 16670 51
+ 127 23303
= 23304 128
= 23303 1
+ 16652 21343
+ 16669 246
+ 51 16680
= 23308 23309
spec 17409 51 17410
spec 23310 399 23311
+ 16652 21371
+ 16669 23258
= 23314 16680
refl 23313
law 23316
subst 23315 21371 21343 23257 23317
spec 17423 51 17429
subst 23306 23313 23307 23318 23319
subst 23306 23307 23289 23312 23320
refl 23302
law 23322
subst 23305 23301 23289 23321 23323
+ 23286 1
+ 127 17422
= 23325 23326
+ 18995 1
= 23328 23294
all 23329
spec 23 17 5557
spec 23330 16665 23331
spec 23327 51 23332
subst 23288 23302 23290 23324 23333
subst 23288 23290 23148 23300 23334
s 23147
= 1 23287
+ 23147 0
s 23338
+ 23286 0
s 23340
= 23341 208
add0 23147
law 23343
refl 23339
law 23345
subst 23342 23338 23147 23344 23346
addS 23147 0
law 23348
subst 23288 23339 23336 23347 23349
refl 23285
law 23351
subst 23337 23285 23336 23350 23352
= 23145 208
+ 1019 17
= 23144 1
+ 16665 17
+ 16670 127
= 23358 1
+ 16652 20945
+ 16669 128
+ 127 16680
= 23361 23362
spec 17409 17 17410
spec 23363 399 23364
+ 16652 14153
+ 16669 1606
= 23367 16680
spec 16548 17 16549
refl 23366
law 23370
subst 23368 14153 20945 23369 23371
spec 17423 17 17429
subst 23359 23366 23360 23372 23373
subst 23359 23360 23147 23365 23374
= 23144 4672
= 23143 1
* 16786 399
* 17020 485
= 23379 1
+ 16551 16652
+ 16553 16669
= 23382 17702
refl 23381
law 23384
subst 23383 16551 399 16557 23385
spec 23248 399 23249
subst 23380 23381 16714 23386 23387
subst 23380 16714 16665 16719 23388
= 23143 16570
refl 1019
law 23391
subst 23390 183 16786 17526 23392
subst 23377 23378 16665 23389 23393
refl 23355
law 23395
subst 23376 1019 16665 23394 23396
subst 23356 23357 23147 23375 23397
s 23355
refl 23399
law 23400
subst 23354 23355 23147 23398 23401
subst 23146 23336 23285 23353 23402
subst 23146 23285 23148 23335 23403
subst 23146 23148 23149 23284 23404
subst 23142 183 485 22450 23405
refl 23137
law 23407
subst 23138 23137 20372 23406 23408
subst 23136 20372 23137 23409 5557
mp 22710 23131 23410
subst 13782 20372 23137 23409 5557
mp 22670 23411 23412
subst 22112 8 22110 22639 23413
mp 22111 5557 23414
intro 23415
gen 23416
mp 22076 22109 23417
intro 23418
dne 23419
mp 22047 5557 23420
intro 23421
gen 23422
mp 21997 22045 23423
intro 23424
dne 23425
mp 21953 5557 23426
intro 23427
gen 23428
mp 21940 21951 23429
intro 23430
dne 23431
intro 23432
intro 23433
intro 23434
gen 23435
gen 23436
gen 23437
intro 23438
gen 23439
gen 23440
mp 4877 21937 23441
intro 23442
imp 4688 553
all 23444
all 23445
= 5559 4693
imp 23447 89
all 23448
imp 23449 89
+ 4698 399
= 17 23451
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
imp 23450 23456
imp 23457 89
imp 23458 89
imp 23446 23459
imp 23460 89
imp 23461 89
imp 394 23462
imp 23463 89
imp 23464 89
all 23465
imp 23466 89
imp 23467 89
all 23468
imp 23469 89
imp 4688 2279
all 23471
all 23472
= 1283 4693
imp 23474 89
all 23475
imp 23476 89
+ 4698 485
= 17 23478
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 23477 23483
imp 23484 89
imp 23485 89
imp 23473 23486
imp 23487 89
imp 23488 89
imp 394 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
imp 2752 3488
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
imp 3456 2809
imp 2763 23503
imp 23504 89
imp 23502 23505
imp 23506 89
imp 23507 89
imp 3486 23508
imp 23509 89
imp 23510 89
imp 2721 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
= 17 4744
imp 2832 23517
imp 23516 23518
imp 23497 23519
imp 4688 2548
all 23521
all 23522
= 6578 4693
imp 23524 89
all 23525
imp 23526 89
+ 4698 537
= 17 23528
imp 23529 89
all 23530
imp 23531 89
imp 23532 89
imp 23527 23533
imp 23534 89
imp 23535 89
imp 23523 23536
imp 23537 89
imp 23538 89
imp 394 23539
imp 23540 89
imp 23541 89
all 23542
imp 23543 89
imp 23544 89
all 23545
imp 23546 89
= 3448 0
imp 23548 2262
= 64 4897
imp 23550 89
imp 3382 23551
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
imp 23548 89
imp 23557 3392
imp 3292 23558
imp 23559 89
imp 23556 23560
imp 23561 89
imp 23562 89
imp 23549 23563
imp 23564 89
imp 23565 89
imp 3367 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 4671 4745
imp 23571 23572
imp 23547 23573
all 23574
imp 4688 2738
all 23576
all 23577
= 674 4693
imp 23579 89
all 23580
imp 23581 89
+ 4698 262
= 17 23583
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
imp 23582 23588
imp 23589 89
imp 23590 89
imp 23578 23591
imp 23592 89
imp 23593 89
imp 394 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
* 127 399
= 23603 0
imp 23604 2262
* 142 485
= 64 23606
imp 23607 89
imp 20609 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
imp 23604 89
imp 23614 5520
imp 5514 23615
imp 23616 89
imp 23613 23617
imp 23618 89
imp 23619 89
imp 23605 23620
imp 23621 89
imp 23622 89
imp 20595 23623
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
imp 5505 7341
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
imp 7347 5520
imp 5514 23634
imp 23635 89
imp 23633 23636
imp 23637 89
imp 23638 89
imp 5168 23639
imp 23640 89
imp 23641 89
imp 5491 23642
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 23647 4745
imp 23628 23648
imp 23602 23649
all 23650
all 23651
imp 3371 4618
imp 23653 89
imp 23654 89
imp 394 23655
imp 23656 89
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
= 16669 0
imp 23664 2262
= 64 17404
imp 23666 89
imp 19420 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23664 89
imp 23673 19430
imp 13622 23674
imp 23675 89
imp 23672 23676
imp 23677 89
imp 23678 89
imp 23665 23679
imp 23680 89
imp 23681 89
imp 19406 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 21027 7461
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 7467 19430
imp 13622 23693
imp 23694 89
imp 23692 23695
imp 23696 89
imp 23697 89
imp 7459 23698
imp 23699 89
imp 23700 89
imp 21013 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
imp 23706 4673
imp 23687 23707
imp 23663 23708
all 23709
all 23710
all 23711
imp 2361 23712
imp 2532 23713
imp 20598 4618
imp 23715 89
imp 23716 89
imp 394 23717
imp 23718 89
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
all 23723
imp 23724 89
imp 13761 4634
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 4640 13678
imp 5284 23731
imp 23732 89
imp 23730 23733
imp 23734 89
imp 23735 89
imp 4631 23736
imp 23737 89
imp 23738 89
imp 13747 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 21106 3510
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 3305 13678
imp 5284 23750
imp 23751 89
imp 23749 23752
imp 23753 89
imp 23754 89
imp 4655 23755
imp 23756 89
imp 23757 89
imp 21090 23758
imp 23759 89
imp 23760 89
all 23761
imp 23762 89
imp 23763 4673
imp 23744 23764
imp 23725 23765
all 23766
all 23767
all 23768
imp 3485 23769
imp 2763 23770
all 23771
spec 4683 127 5557
spec 23772 17 23773
spec 23714 51 23774
mp 2304 23775 5557
mp 2305 23776 5557
spec 23652 127 23777
spec 23575 5 23778
spec 23520 1 23779
spec 4718 127 5557
mp 23470 23780 23781
mp 4743 23782 5557
mp 4037 23783 5557
intro 23784
intro 23785
gen 23786
gen 23787
intro 23788
intro 23789
gen 23790
gen 23791
mp 4753 23443 23792
intro 23793
imp 4688 419
all 23795
all 23796
imp 23797 4707
imp 23798 89
imp 23799 89
imp 394 23800
imp 23801 89
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
all 23806
imp 23807 89
spec 56 1 5557
* 127 142
s 23810
+ 23811 1
= 23812 4693
imp 23813 89
all 23814
imp 23815 89
+ 4698 23810
= 17 23817
imp 23818 89
all 23819
imp 23820 89
imp 23821 89
imp 23816 23822
imp 23823 89
imp 23824 89
imp 23797 23825
imp 23826 89
imp 23827 89
imp 394 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
imp 447 23836
spec 2255 1 5557
spec 2254 0 23838
spec 23837 51 23839
spec 2211 1 5557
mp 2211 23840 23841
subst 23808 55 1 23809 23842
gen 23843
mp 4719 23794 23844
intro 23845
= 17 14534
imp 5490 2348
= 4632 0
imp 23849 2348
imp 707 5227
all 23851
all 23852
imp 23853 2586
imp 23854 89
imp 23855 89
imp 394 23856
imp 23857 89
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
all 23862
imp 23863 89
* 262 485
= 64 23865
imp 23866 89
imp 23864 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 23849 89
imp 23873 5520
imp 5514 23874
imp 23875 89
imp 23872 23876
imp 23877 89
imp 23878 89
imp 23850 23879
imp 23880 89
imp 23881 89
imp 23848 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
= 23865 0
imp 23888 1600
* 399 537
= 64 23890
imp 23891 89
imp 21027 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 23888 89
imp 23898 19430
imp 13622 23899
imp 23900 89
imp 23897 23901
imp 23902 89
imp 23903 89
imp 23889 23904
imp 23905 89
imp 23906 89
imp 21013 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
= 1 14528
imp 23912 23913
= 14534 0
imp 3310 23915
imp 4630 23915
= 184 11672
imp 23918 89
all 23919
imp 23920 89
imp 23921 3328
all 23922
all 23923
+ 262 537
s 23925
* 23926 5
s 23927
= 423 23928
imp 23929 89
all 23930
imp 23931 89
* 1 23928
+ 23933 127
= 17 23934
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 23932 23939
imp 23940 89
imp 23941 89
imp 23924 23942
imp 23943 89
imp 23944 89
imp 394 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
all 23951
imp 23952 89
imp 23953 4634
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 23958 4643
imp 23959 89
imp 23960 89
imp 23917 23961
imp 23962 89
imp 23963 89
imp 23916 23964
imp 23965 89
= 14528 0
imp 5490 23967
imp 23849 23967
= 184 10794
imp 23970 89
all 23971
imp 23972 89
imp 23973 5227
all 23974
all 23975
+ 399 703
s 23977
* 23978 5
s 23979
= 423 23980
imp 23981 89
all 23982
imp 23983 89
* 1 23980
+ 23985 127
= 17 23986
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
imp 23984 23991
imp 23992 89
imp 23993 89
imp 23976 23994
imp 23995 89
imp 23996 89
imp 394 23997
imp 23998 89
imp 23999 89
all 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 24005 23867
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
imp 24010 23876
imp 24011 89
imp 24012 89
imp 23969 24013
imp 24014 89
imp 24015 89
imp 23968 24016
imp 24017 89
= 23890 0
imp 24019 1600
* 485 703
= 64 24021
imp 24022 89
imp 21106 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 24019 89
imp 24029 13678
imp 5284 24030
imp 24031 89
imp 24028 24032
imp 24033 89
imp 24034 89
imp 24020 24035
imp 24036 89
imp 24037 89
imp 21090 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
= 1 14529
imp 24043 24044
all 24045
imp 24018 24046
= 24021 0
imp 24048 1600
= 64 8599
imp 24050 89
imp 21226 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24048 89
imp 24057 5347
imp 5341 24058
imp 24059 89
imp 24056 24060
imp 24061 89
imp 24062 89
imp 24049 24063
imp 24064 89
imp 24065 89
imp 21210 24066
imp 24067 89
imp 24068 89
all 24069
imp 24070 89
imp 24071 2336
all 24072
imp 23909 24073
all 24074
imp 21106 2295
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
imp 2305 13678
imp 5284 24081
imp 24082 89
imp 24080 24083
imp 24084 89
imp 24085 89
imp 2263 24086
imp 24087 89
imp 24088 89
imp 21090 24089
imp 24090 89
imp 5733 2799
imp 24092 89
imp 24093 89
all 24094
imp 24095 89
imp 2764 5748
imp 5742 24097
imp 24098 89
imp 24096 24099
imp 24100 89
imp 24101 89
imp 2783 24102
imp 24103 89
imp 24104 89
imp 5702 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
imp 24110 2336
all 24111
imp 24091 24112
all 24113
all 24114
spec 2838 399 5557
spec 24115 2226 24116
spec 24075 14534 24117
spec 24047 1 24118
= 5559 713
imp 24120 89
all 24121
imp 24122 89
+ 718 399
= 17 24124
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
imp 24123 24129
imp 24130 89
imp 24131 89
imp 2741 24132
imp 24133 89
imp 24134 89
imp 394 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
all 24141
imp 24142 89
= 2639 485
imp 24144 89
imp 20609 24145
imp 24146 89
imp 24147 89
all 24148
imp 24149 89
= 5515 17
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
imp 7347 24155
imp 5514 24156
imp 24157 89
imp 24150 24158
imp 24159 89
imp 24160 89
imp 5150 24161
imp 24162 89
imp 24163 89
imp 20595 24164
imp 24165 89
= 16539 0
imp 24167 23967
= 2639 486
imp 24169 89
imp 24005 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
imp 24167 89
imp 24176 24155
imp 5514 24177
imp 24178 89
imp 24175 24179
imp 24180 89
imp 24181 89
imp 24168 24182
imp 24183 89
imp 24184 89
imp 23968 24185
imp 24186 89
imp 4805 24187
imp 24166 24188
imp 7347 24189
imp 5514 24190
imp 7458 2348
= 584 537
imp 24193 89
imp 20736 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
= 8606 127
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
imp 7467 24204
imp 13622 24205
imp 24206 89
imp 24199 24207
imp 24208 89
imp 24209 89
imp 24192 24210
imp 24211 89
imp 24212 89
imp 20722 24213
imp 24214 89
imp 19405 4535
= 16570 0
imp 24217 4535
imp 4544 14298
all 24219
all 24220
imp 24221 4565
imp 24222 89
imp 24223 89
imp 394 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
= 584 538
imp 24233 89
imp 24232 24234
imp 24235 89
imp 24236 89
all 24237
imp 24238 89
imp 24217 89
imp 24240 24204
imp 13622 24241
imp 24242 89
imp 24239 24243
imp 24244 89
imp 24245 89
imp 24218 24246
imp 24247 89
imp 24248 89
imp 24216 24249
imp 24250 89
imp 5612 24251
imp 24215 24252
imp 7467 24253
imp 13622 24254
all 24255
imp 7907 1288
= 584 703
imp 24258 89
imp 13667 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
= 13673 127
imp 24265 89
all 24266
imp 24267 89
imp 24268 89
imp 8254 24269
imp 5284 24270
imp 24271 89
imp 24264 24272
imp 24273 89
imp 24274 89
imp 24257 24275
imp 24276 89
imp 24277 89
imp 13637 24278
imp 24279 89
imp 611 14298
all 24281
all 24282
imp 24283 629
imp 24284 89
imp 24285 89
imp 394 24286
imp 24287 89
imp 24288 89
all 24289
imp 24290 89
imp 24291 89
all 24292
imp 24293 89
= 18995 0
imp 13636 24295
* 1 537
= 24297 0
imp 24298 24295
= 184 11674
imp 24300 89
all 24301
imp 24302 89
imp 24303 13653
all 24304
all 24305
+ 537 262
s 24307
* 24308 5
s 24309
= 423 24310
imp 24311 89
all 24312
imp 24313 89
* 1 24310
+ 24315 127
= 17 24316
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
imp 24314 24321
imp 24322 89
imp 24323 89
imp 24306 24324
imp 24325 89
imp 24326 89
imp 394 24327
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
= 584 2264
imp 24336 89
imp 24335 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 24298 89
imp 24343 24269
imp 5284 24344
imp 24345 89
imp 24342 24346
imp 24347 89
imp 24348 89
imp 24299 24349
imp 24350 89
imp 24351 89
imp 24296 24352
imp 24353 89
imp 24294 24354
imp 24280 24355
imp 8254 24356
imp 5284 24357
all 24358
all 24359
imp 5791 2348
= 584 650
imp 24362 89
imp 5388 24363
imp 24364 89
imp 24365 89
all 24366
imp 24367 89
= 5342 127
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
imp 5835 24373
imp 5341 24374
imp 24375 89
imp 24368 24376
imp 24377 89
imp 24378 89
imp 24361 24379
imp 24380 89
imp 24381 89
imp 5374 24382
imp 24383 89
imp 5300 4535
* 1 703
= 24386 0
imp 24387 4535
imp 4544 5318
all 24389
all 24390
imp 24391 4565
imp 24392 89
imp 24393 89
imp 394 24394
imp 24395 89
imp 24396 89
all 24397
imp 24398 89
imp 24399 89
all 24400
imp 24401 89
= 584 2533
imp 24403 89
imp 24402 24404
imp 24405 89
imp 24406 89
all 24407
imp 24408 89
imp 24387 89
imp 24410 24373
imp 5341 24411
imp 24412 89
imp 24409 24413
imp 24414 89
imp 24415 89
imp 24388 24416
imp 24417 89
imp 24418 89
imp 24385 24419
imp 24420 89
imp 14328 24421
imp 24384 24422
imp 5835 24423
imp 5341 24424
all 24425
all 24426
all 24427
imp 19662 2754
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
= 5743 127
imp 24434 89
all 24435
imp 24436 89
imp 24437 89
imp 2764 24438
imp 5742 24439
imp 24440 89
imp 24433 24441
imp 24442 89
imp 24443 89
imp 2722 24444
imp 24445 89
imp 24446 89
imp 19648 24447
imp 24448 89
imp 5701 4535
imp 4544 5719
all 24451
all 24452
imp 24453 4565
imp 24454 89
imp 24455 89
imp 394 24456
imp 24457 89
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
imp 24464 4578
imp 24465 89
imp 24466 89
all 24467
imp 24468 89
imp 4584 24438
imp 5742 24470
imp 24471 89
imp 24469 24472
imp 24473 89
imp 24474 89
imp 4539 24475
imp 24476 89
imp 24477 89
imp 24450 24478
imp 24479 89
imp 14363 24480
imp 24449 24481
imp 2764 24482
imp 5742 24483
all 24484
all 24485
all 24486
all 24487
spec 4604 399 5557
spec 24488 262 24489
spec 24428 5 24490
spec 24360 1 24491
spec 24256 142 24492
spec 24191 127 24493
mp 3292 24494 5557
mp 3305 24495 5557
mp 4668 24496 5557
mp 24143 24497 5557
mp 23966 24119 24498
spec 23914 17 24499
mp 23887 24500 5557
mp 23847 5557 24501
intro 24502
gen 24503
mp 4670 5557 24504
intro 24505
dne 24506
intro 24507
intro 24508
intro 24509
gen 24510
gen 24511
gen 24512
intro 24513
intro 24514
gen 24515
gen 24516
gen 24517
mp 4684 23846 24518
intro 24519
= 148 0
imp 3310 24521
= 2182 0
imp 24523 24521
+ 650 537
= 184 24525
imp 24526 89
all 24527
imp 24528 89
imp 24529 3328
all 24530
all 24531
s 2437
* 24533 5
s 24534
= 423 24535
imp 24536 89
all 24537
imp 24538 89
* 1 24535
+ 24540 127
= 17 24541
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
imp 24539 24546
imp 24547 89
imp 24548 89
imp 24532 24549
imp 24550 89
imp 24551 89
imp 394 24552
imp 24553 89
imp 24554 89
all 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
= 4537 16652
imp 24561 89
imp 24560 24562
imp 24563 89
imp 24564 89
all 24565
imp 24566 89
imp 24523 89
= 3350 142
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
imp 24568 24573
imp 3292 24574
imp 24575 89
imp 24567 24576
imp 24577 89
imp 24578 89
imp 24524 24579
imp 24580 89
imp 24581 89
imp 24522 24582
imp 24583 89
= 379 51
imp 24585 89
all 24586
imp 24587 89
spec 196 51 5557
= 5486 5
imp 24590 89
all 24591
imp 24592 89
imp 24593 4881
imp 5514 24594
imp 123 4881
imp 2334 24596
all 24597
spec 140 378 5557
spec 24598 399 24599
spec 24595 51 24600
mp 3292 24601 5557
mp 3310 24602 5557
mp 24588 24589 24603
intro 24604
dne 24605
intro 24606
mp 24522 5557 24607
= 0 2182
= 246 16652
imp 24610 89
all 24611
imp 24612 89
spec 7729 2182 7730
= 246 163
imp 24615 89
all 24616
imp 24617 89
imp 250 24618
imp 1000 24619
spec 606 5 5557
spec 24620 262 24621
imp 3382 250
mp 3292 5629 5557
mp 5148 5615 24624
spec 5614 17 24625
spec 24623 5 24626
mp 18101 24627 5557
mp 599 24622 24628
imp 10677 89
= 2 399
imp 24631 89
all 24632
imp 24633 89
imp 7728 250
imp 112 24635
spec 225 0 5557
spec 24636 262 24637
spec 112 262 5557
mp 24634 24638 24639
refl 0
law 24641
subst 206 0 262 5557 24642
mp 3304 5557 24643
intro 24644
mp 24630 24640 24645
mp 10681 24629 24646
mp 24613 24614 24647
= 1 16652
refl 2182
law 24650
subst 24649 2182 0 5557 24651
mp 24609 24648 24652
intro 24653
mp 24523 24654 5557
intro 24655
dne 24656
intro 24657
mp 24524 5557 24658
= 23812 4551
imp 24660 89
all 24661
imp 24662 89
+ 4556 23810
= 17 24664
imp 24665 89
all 24666
imp 24667 89
imp 24668 89
imp 24663 24669
imp 24670 89
imp 24671 89
imp 4547 24672
imp 24673 89
imp 24674 89
imp 394 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
* 64 127
= 24684 2182
imp 24685 89
imp 24683 24686
imp 24687 89
spec 24565 64 5557
s 3080
+ 24690 1
= 24691 24535
imp 24692 89
all 24693
imp 24694 89
+ 24540 3080
= 17 24696
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
imp 24695 24701
imp 24702 89
imp 24703 89
imp 24532 24704
imp 24705 89
imp 24706 89
imp 394 24707
imp 24708 89
imp 24709 89
all 24710
imp 24711 89
imp 24712 89
all 24713
imp 24714 89
imp 3382 24715
+ 1221 399
= 184 24717
imp 24718 89
all 24719
imp 24720 89
imp 24721 5227
all 24722
all 24723
+ 703 142
s 24725
* 24726 5
s 24727
= 2447 24728
imp 24729 89
all 24730
imp 24731 89
* 1 24728
+ 24733 2445
= 17 24734
imp 24735 89
all 24736
imp 24737 89
imp 24738 89
imp 24732 24739
imp 24740 89
imp 24741 89
imp 24724 24742
imp 24743 89
imp 24744 89
imp 394 24745
imp 24746 89
imp 24747 89
all 24748
imp 24749 89
imp 24750 89
all 24751
imp 24752 89
imp 5612 24753
all 24754
+ 1342 399
= 184 24756
imp 24757 89
all 24758
imp 24759 89
imp 24760 14298
all 24761
all 24762
+ 650 142
s 24764
* 24765 5
s 24766
= 2447 24767
imp 24768 89
all 24769
imp 24770 89
* 1 24767
+ 24772 2445
= 17 24773
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
imp 24771 24778
imp 24779 89
imp 24780 89
imp 24763 24781
imp 24782 89
imp 24783 89
imp 394 24784
imp 24785 89
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
all 24790
imp 24791 89
imp 24294 24792
all 24793
all 24794
imp 4805 24795
imp 2441 13653
all 24797
all 24798
imp 24799 2465
imp 24800 89
imp 24801 89
imp 394 24802
imp 24803 89
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
imp 14328 24810
all 24811
all 24812
imp 5612 24813
all 24814
spec 2482 399 5557
spec 24815 142 24816
spec 24796 1 24817
mp 2752 24818 5557
spec 24755 17 24819
spec 24716 5 24820
mp 18101 24821 5557
mp 24683 5557 24822
* 18920 142
= 24824 1
* 5 584
* 5 142
* 17 24827
= 24828 70
refl 24826
law 24830
subst 24829 584 262 5557 24831
* 1 5127
= 1 24828
= 24828 1
* 18920 1
* 5 70
= 24836 24837
spec 86 1 5557
spec 85 5 24839
spec 24838 127 24840
* 59 127
* 69 142
= 24843 4537
= 70 2639
spec 66 5 5557
spec 24845 1 24846
refl 24842
law 24848
subst 24844 59 64 24847 24849
= 1 24843
* 163 1
* 127 59
= 24852 24853
all 24854
spec 86 5 5557
spec 24855 1 24856
spec 84 127 24857
subst 24851 24842 24826 24858 24849
subst 24835 24842 24684 24850 24859
subst 24835 24684 24833 24841 24860
subst 24834 24826 24833 24861 24831
subst 24825 24833 24826 24862 24841
subst 24825 24826 2182 24832 24863
mp 24685 24823 24864
intro 24865
mp 24688 24689 24866
intro 24867
mp 24567 5557 24868
imp 3304 1288
= 4537 399
imp 24871 89
imp 4805 24872
imp 24873 89
imp 24874 89
all 24875
imp 24876 89
imp 3305 24573
imp 3292 24878
imp 24879 89
imp 24877 24880
imp 24881 89
imp 24882 89
imp 24870 24883
imp 24884 89
imp 24885 89
imp 4791 24886
imp 24887 89
imp 5490 3304
imp 5149 3304
imp 1225 5227
all 24891
all 24892
imp 24893 5269
imp 24894 89
imp 24895 89
imp 394 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 24901 89
all 24902
imp 24903 89
imp 24904 7341
imp 24905 89
imp 24906 89
all 24907
imp 24908 89
imp 24909 23636
imp 24910 89
imp 24911 89
imp 24890 24912
imp 24913 89
imp 24914 89
imp 24889 24915
imp 24916 89
imp 24917 23635
imp 23703 23694
all 24919
imp 24091 24082
all 24921
all 24922
spec 2679 399 5557
spec 24923 262 24924
spec 24920 142 24925
spec 24918 127 24926
mp 24888 24927 5557
mp 3292 24928 5557
mp 3305 24929 5557
intro 24930
intro 24931
mp 24575 24869 24932
intro 24933
mp 24578 24659 24934
intro 24935
mp 24581 24608 24936
intro 24937
intro 24938
mp 2753 5557 5557
intro 24940
intro 24941
mp 2755 5557 24942
intro 24943
dne 24944
mp 2753 24939 24945
intro 24946
mp 2752 5557 5557
intro 24948
intro 24949
mp 2755 5557 24950
intro 24951
dne 24952
mp 2752 24947 24953
intro 24954
mp 2756 24955 5557
mp 24584 5557 24956
intro 24957
gen 24958
mp 2758 5557 24959
intro 24960
dne 24961
intro 24962
mp 2772 5557 5557
intro 24964
intro 24965
mp 2774 5557 24966
intro 24967
dne 24968
mp 2772 24963 24969
intro 24970
mp 2759 5557 5557
intro 24972
intro 24973
mp 2774 5557 24974
intro 24975
dne 24976
mp 2759 24971 24977
intro 24978
mp 2775 5557 5557
intro 24980
intro 24981
mp 2777 5557 24982
intro 24983
dne 24984
mp 2775 24979 24985
intro 24986
mp 2722 5557 5557
intro 24988
intro 24989
mp 2777 5557 24990
intro 24991
dne 24992
mp 2722 24987 24993
intro 24994
mp 2778 5557 5557
intro 24996
intro 24997
mp 2780 5557 24998
intro 24999
dne 25000
mp 2778 24995 25001
intro 25002
mp 2721 5557 5557
intro 25004
intro 25005
mp 2780 5557 25006
intro 25007
dne 25008
mp 2721 25003 25009
intro 25010
mp 2781 25011 5557
intro 25012
intro 25013
intro 25014
intro 25015
gen 25016
gen 25017
gen 25018
gen 25019
gen 25020
gen 25021
mp 4605 24520 25022
intro 25023
= 16479 127
imp 25025 89
all 25026
imp 25027 89
+ 4386 675
= 184 25029
imp 25030 89
all 25031
imp 25032 89
imp 25033 670
all 25034
all 25035
+ 4395 480
s 25037
* 25038 5
s 25039
= 423 25040
imp 25041 89
all 25042
imp 25043 89
* 1 25040
+ 25045 127
= 17 25046
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 25044 25051
imp 25052 89
imp 25053 89
imp 25036 25054
imp 25055 89
imp 25056 89
imp 394 25057
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
all 25063
imp 25064 89
imp 25065 4447
imp 25066 89
imp 25067 89
all 25068
imp 25069 89
imp 25070 4513
all 25071
all 25072
imp 25028 25073
imp 4517 25074
all 25075
+ 4889 0
= 184 25077
imp 25078 89
all 25079
imp 25080 89
imp 25081 670
all 25082
all 25083
+ 4897 0
s 25085
* 25086 5
s 25087
= 423 25088
imp 25089 89
all 25090
imp 25091 89
* 1 25088
+ 25093 127
= 17 25094
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
imp 25092 25099
imp 25100 89
imp 25101 89
imp 25084 25102
imp 25103 89
imp 25104 89
imp 394 25105
imp 25106 89
imp 25107 89
all 25108
imp 25109 89
imp 25110 89
all 25111
imp 25112 89
imp 25113 4303
imp 25114 89
imp 25115 89
all 25116
imp 25117 89
imp 4925 4967
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
imp 25123 119
imp 25118 25124
all 25125
all 25126
imp 599 25127
ind 4517
imp 4487 4827
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
imp 4512 3095
imp 25134 25135
imp 23864 3958
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
imp 25141 20617
imp 25142 89
imp 25143 89
imp 4105 25144
imp 25145 89
imp 25146 89
imp 23848 25147
imp 25148 89
imp 25149 89
all 25150
imp 25151 89
imp 3303 25152
imp 5536 2262
imp 25154 89
imp 25153 25155
imp 25156 89
imp 25157 89
imp 20582 25158
imp 25159 89
imp 25160 89
all 25161
imp 25162 89
imp 20582 20634
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 119
imp 25163 25169
all 25170
imp 20799 4130
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
imp 20799 4157
imp 25177 89
imp 25178 89
all 25179
imp 25180 89
imp 25181 119
imp 25176 25182
all 25183
all 25184
spec 4167 875 5557
spec 25185 127 25186
spec 25171 5 25187
spec 25136 1 25188
imp 1181 4827
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
+ 875 0
+ 3080 0
= 25196 1
= 1 3080
spec 18345 17 18346
refl 875
law 25200
subst 25198 875 3208 25199 25201
+ 3208 0
add0 3208
law 25204
= 25196 16578
refl 25195
law 25207
subst 25206 875 3208 25199 25208
subst 25197 25203 3208 25205 25209
subst 25197 3208 875 25202 25210
subst 25194 25195 875 25211 5557
mp 4930 25189 25212
mp 25123 25213 5557
intro 25214
intro 25215
gen 25216
gen 25217
intro 25218
mp 25128 25129 25219
+ 20547 703
= 184 25221
imp 25222 89
all 25223
imp 25224 89
imp 25225 670
all 25226
all 25227
+ 4889 485
s 25229
* 25230 5
s 25231
= 423 25232
imp 25233 89
all 25234
imp 25235 89
* 1 25232
+ 25237 127
= 17 25238
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
imp 25236 25243
imp 25244 89
imp 25245 89
imp 25228 25246
imp 25247 89
imp 25248 89
imp 394 25249
imp 25250 89
imp 25251 89
all 25252
imp 25253 89
imp 25254 89
all 25255
imp 25256 89
imp 25257 20634
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 25262 89
all 25263
+ 20764 650
= 184 25265
imp 25266 89
all 25267
imp 25268 89
imp 25269 670
all 25270
all 25271
s 4387
* 25273 5
s 25274
= 423 25275
imp 25276 89
all 25277
imp 25278 89
* 1 25275
+ 25280 127
= 17 25281
imp 25282 89
all 25283
imp 25284 89
imp 25285 89
imp 25279 25286
imp 25287 89
imp 25288 89
imp 25272 25289
imp 25290 89
imp 25291 89
imp 394 25292
imp 25293 89
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 25300 3984
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
all 25306
imp 25307 89
spec 4001 3081 5557
spec 25308 142 25309
+ 4897 263
= 25311 0
imp 25312 1600
= 64 25037
imp 25314 89
imp 5505 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 25312 89
imp 25321 5520
imp 5514 25322
imp 25323 89
imp 25320 25324
imp 25325 89
imp 25326 89
imp 25313 25327
imp 25328 89
imp 25329 89
imp 5491 25330
imp 25331 89
imp 25332 89
all 25333
imp 25334 89
imp 3303 25335
imp 25336 5538
imp 25337 89
imp 25338 89
all 25339
= 25037 0
imp 25341 1600
+ 4889 711
= 64 25343
imp 25344 89
imp 583 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
imp 25341 89
imp 25351 2366
imp 2360 25352
imp 25353 89
imp 25350 25354
imp 25355 89
imp 25356 89
imp 25342 25357
imp 25358 89
imp 25359 89
imp 2347 25360
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 2342 25365
imp 25366 2384
imp 25367 89
imp 25368 89
all 25369
imp 25370 89
+ 3407 283
spec 2390 25372 5557
spec 25371 262 25373
= 127 17
= 13 127
imp 25300 20758
imp 25377 89
imp 25378 89
all 25379
imp 25380 89
+ 20805 1221
= 184 25382
imp 25383 89
all 25384
imp 25385 89
imp 25386 670
all 25387
all 25388
s 25221
* 25390 5
s 25391
= 423 25392
imp 25393 89
all 25394
imp 25395 89
* 1 25392
+ 25397 127
= 17 25398
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
imp 25396 25403
imp 25404 89
imp 25405 89
imp 25389 25406
imp 25407 89
imp 25408 89
imp 394 25409
imp 25410 89
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 25417 13699
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
imp 20840 13783
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
imp 25427 3095
imp 25422 25428
+ 20891 1342
= 184 25430
imp 25431 89
all 25432
imp 25433 89
imp 25434 670
all 25435
all 25436
s 25265
* 25438 5
s 25439
= 423 25440
imp 25441 89
all 25442
imp 25443 89
* 1 25440
+ 25445 127
= 17 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25444 25451
imp 25452 89
imp 25453 89
imp 25437 25454
imp 25455 89
imp 25456 89
imp 394 25457
imp 25458 89
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
all 25463
imp 25464 89
imp 25465 5410
imp 25466 89
imp 25467 89
all 25468
imp 25469 89
imp 22170 119
imp 25470 25471
all 25472
= 674 485
imp 25474 89
all 25475
imp 25476 89
= 674 263
imp 25478 89
all 25479
imp 25480 89
= 5559 480
imp 25482 89
all 25483
imp 25484 89
imp 7123 7123
imp 25485 25486
= 1283 17
imp 25488 89
all 25489
imp 25490 89
imp 123 14015
imp 25491 25492
all 25493
spec 140 260 5557
spec 25494 260 25495
spec 25487 399 25496
spec 107 260 5557
mp 25481 25497 25498
= 1783 485
imp 25500 89
all 25501
imp 25502 89
= 674 1782
imp 25504 89
all 25505
imp 25506 89
= 5559 8614
imp 25508 89
all 25509
imp 25510 89
= 8615 5
imp 25512 89
all 25513
imp 25514 89
imp 25515 7123
imp 25511 25516
spec 25494 505 25495
spec 25517 399 25518
spec 117 260 5557
mp 25507 25519 25520
mp 25503 25521 5557
mp 25477 25499 25522
mp 25477 5557 25523
spec 25473 5 25524
spec 25429 17 25525
mp 25381 25526 5557
mp 20804 25527 5557
subst 2336 5 17 25528 6457
imp 21027 25345
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
imp 25351 19430
imp 13622 25535
imp 25536 89
imp 25534 25537
imp 25538 89
imp 25539 89
imp 25342 25540
imp 25541 89
imp 25542 89
imp 21013 25543
imp 25544 89
imp 25545 89
all 25546
imp 25547 89
imp 19401 25548
imp 25549 21049
imp 25550 89
imp 25551 206
= 246 263
imp 25553 89
all 25554
imp 25555 89
+ 4889 17
= 25557 0
imp 25558 1600
+ 4386 127
= 64 25560
imp 25561 89
imp 21106 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
imp 25558 89
imp 25568 13678
imp 5284 25569
imp 25570 89
imp 25567 25571
imp 25572 89
imp 25573 89
imp 25559 25574
imp 25575 89
imp 25576 89
imp 21090 25577
imp 25578 89
imp 25579 89
all 25580
imp 25581 89
imp 13632 25582
imp 25583 21131
imp 25584 89
imp 25585 206
all 25586
imp 5154 25587
imp 250 25588
* 650 127
+ 25590 17
= 25591 0
imp 25592 1600
* 1221 142
+ 25594 127
= 64 25595
imp 25596 89
imp 21226 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
imp 25592 89
imp 25603 5347
imp 5341 25604
imp 25605 89
imp 25602 25606
imp 25607 89
imp 25608 89
imp 25593 25609
imp 25610 89
imp 25611 89
imp 21210 25612
imp 25613 89
imp 25614 89
all 25615
imp 25616 89
imp 5295 25617
imp 25618 21251
imp 25619 89
imp 25620 206
all 25621
imp 17301 25622
imp 250 25623
all 25624
spec 4384 399 5557
spec 25625 262 25626
spec 25589 260 25627
spec 455 142 5557
mp 25556 25628 25629
mp 25503 25630 5557
spec 25552 1 25631
mp 25338 25632 5557
subst 4882 1 0 25633 9063
subst 18734 0 1 25634 17516
subst 25376 17 5 25529 25635
+ 4897 262
s 25637
= 25638 0
imp 25639 1600
= 64 4397
imp 25641 89
imp 5505 25642
imp 25643 89
imp 25644 89
all 25645
imp 25646 89
imp 25639 89
imp 25648 5520
imp 5514 25649
imp 25650 89
imp 25647 25651
imp 25652 89
imp 25653 89
imp 25640 25654
imp 25655 89
imp 25656 89
imp 5491 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
imp 3303 25662
imp 25663 5538
imp 25664 89
= 184 25438
imp 25666 89
all 25667
imp 25668 89
imp 25669 670
all 25670
all 25671
s 25273
* 25673 5
s 25674
= 423 25675
imp 25676 89
all 25677
imp 25678 89
* 1 25675
+ 25680 127
= 17 25681
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
imp 25679 25686
imp 25687 89
imp 25688 89
imp 25672 25689
imp 25690 89
imp 25691 89
imp 394 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 25700 19819
imp 25701 89
imp 25702 89
all 25703
imp 25704 89
s 25382
= 184 25706
imp 25707 89
all 25708
imp 25709 89
imp 25710 670
all 25711
all 25712
s 25390
* 25714 5
s 25715
= 423 25716
imp 25717 89
all 25718
imp 25719 89
* 1 25716
+ 25721 127
= 17 25722
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
imp 25720 25727
imp 25728 89
imp 25729 89
imp 25713 25730
imp 25731 89
imp 25732 89
imp 394 25733
imp 25734 89
imp 25735 89
all 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
imp 25741 19898
imp 25742 89
imp 25743 89
all 25744
imp 25745 89
= 4397 0
imp 25747 1600
= 64 25230
imp 25749 89
imp 21027 25750
imp 25751 89
imp 25752 89
all 25753
imp 25754 89
imp 25747 89
imp 25756 19430
imp 13622 25757
imp 25758 89
imp 25755 25759
imp 25760 89
imp 25761 89
imp 25748 25762
imp 25763 89
imp 25764 89
imp 21013 25765
imp 25766 89
imp 25767 89
all 25768
imp 25769 89
imp 19401 25770
imp 25771 21049
imp 25772 89
imp 25773 21052
imp 25746 25774
imp 25422 25775
imp 25465 14260
imp 25777 89
imp 25778 89
all 25779
imp 25780 89
s 25430
= 184 25782
imp 25783 89
all 25784
imp 25785 89
imp 25786 670
all 25787
all 25788
s 25438
* 25790 5
s 25791
= 423 25792
imp 25793 89
all 25794
imp 25795 89
* 1 25792
+ 25797 127
= 17 25798
imp 25799 89
all 25800
imp 25801 89
imp 25802 89
imp 25796 25803
imp 25804 89
imp 25805 89
imp 25789 25806
imp 25807 89
imp 25808 89
imp 394 25809
imp 25810 89
imp 25811 89
all 25812
imp 25813 89
imp 25814 89
all 25815
imp 25816 89
imp 25817 5410
imp 25818 89
imp 25819 89
all 25820
imp 25821 89
= 25230 0
imp 25823 1600
= 64 25273
imp 25825 89
imp 21106 25826
imp 25827 89
imp 25828 89
all 25829
imp 25830 89
imp 25823 89
imp 25832 13678
imp 5284 25833
imp 25834 89
imp 25831 25835
imp 25836 89
imp 25837 89
imp 25824 25838
imp 25839 89
imp 25840 89
imp 21090 25841
imp 25842 89
imp 25843 89
all 25844
imp 25845 89
imp 13632 25846
imp 25847 21131
imp 25848 89
imp 25849 21134
imp 25822 25850
imp 25781 25851
all 25852
+ 21740 1305
= 184 25854
imp 25855 89
all 25856
imp 25857 89
imp 25858 670
all 25859
all 25860
* 25706 5
s 25862
= 423 25863
imp 25864 89
all 25865
imp 25866 89
* 1 25863
+ 25868 127
= 17 25869
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
imp 25867 25874
imp 25875 89
imp 25876 89
imp 25861 25877
imp 25878 89
imp 25879 89
imp 394 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 25888 21175
imp 25889 89
imp 25890 89
all 25891
imp 25892 89
s 25854
= 184 25894
imp 25895 89
all 25896
imp 25897 89
imp 25898 670
all 25899
all 25900
s 25706
* 25902 5
s 25903
= 423 25904
imp 25905 89
all 25906
imp 25907 89
* 1 25904
+ 25909 127
= 17 25910
imp 25911 89
all 25912
imp 25913 89
imp 25914 89
imp 25908 25915
imp 25916 89
imp 25917 89
imp 25901 25918
imp 25919 89
imp 25920 89
imp 394 25921
imp 25922 89
imp 25923 89
all 25924
imp 25925 89
imp 25926 89
all 25927
imp 25928 89
imp 25929 19687
imp 25930 89
imp 25931 89
all 25932
imp 25933 89
= 25273 0
imp 25935 1600
= 64 25390
imp 25937 89
imp 21226 25938
imp 25939 89
imp 25940 89
all 25941
imp 25942 89
imp 25935 89
imp 25944 5347
imp 5341 25945
imp 25946 89
imp 25943 25947
imp 25948 89
imp 25949 89
imp 25936 25950
imp 25951 89
imp 25952 89
imp 21210 25953
imp 25954 89
imp 25955 89
all 25956
imp 25957 89
imp 5295 25958
imp 25959 21251
imp 25960 89
imp 25961 4336
imp 25934 25962
imp 25893 25963
all 25964
all 25965
+ 22226 1334
= 184 25967
imp 25968 89
all 25969
imp 25970 89
imp 25971 670
all 25972
all 25973
* 25782 5
s 25975
= 423 25976
imp 25977 89
all 25978
imp 25979 89
* 1 25976
+ 25981 127
= 17 25982
imp 25983 89
all 25984
imp 25985 89
imp 25986 89
imp 25980 25987
imp 25988 89
imp 25989 89
imp 25974 25990
imp 25991 89
imp 25992 89
imp 394 25993
imp 25994 89
imp 25995 89
all 25996
imp 25997 89
imp 25998 89
all 25999
imp 26000 89
imp 26001 4241
imp 26002 89
imp 26003 89
all 26004
imp 26005 89
s 25967
= 184 26007
imp 26008 89
all 26009
imp 26010 89
imp 26011 670
all 26012
all 26013
s 25782
* 26015 5
s 26016
= 423 26017
imp 26018 89
all 26019
imp 26020 89
* 1 26017
+ 26022 127
= 17 26023
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
imp 26021 26028
imp 26029 89
imp 26030 89
imp 26014 26031
imp 26032 89
imp 26033 89
imp 394 26034
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 4303
imp 26043 89
imp 26044 89
all 26045
imp 26046 89
= 25390 0
imp 26048 1600
= 64 25438
imp 26050 89
imp 2562 26051
imp 26052 89
imp 26053 89
all 26054
imp 26055 89
imp 26048 89
imp 26057 2570
imp 2532 26058
imp 26059 89
imp 26056 26060
imp 26061 89
imp 26062 89
imp 26049 26063
imp 26064 89
imp 26065 89
imp 3693 26066
imp 26067 89
imp 26068 89
all 26069
imp 26070 89
imp 3731 26071
imp 26072 3735
imp 26073 89
imp 26074 4336
imp 26047 26075
imp 26006 26076
all 26077
all 26078
all 26079
+ 3448 142
spec 4343 26081 5557
spec 26080 399 26082
spec 25966 5 26083
spec 25853 127 26084
spec 25776 1 26085
mp 25381 26086 5557
+ 3448 260
s 26081
= 25311 1
* 262 399
+ 142 26091
+ 51 26092
= 1 25638
= 25638 1
+ 26092 51
* 399 485
+ 262 26097
+ 26098 51
= 26099 1
+ 51 26091
+ 142 26101
spec 17039 26091 17040
+ 26091 51
+ 142 26104
+ 26097 51
+ 262 26106
= 26107 2618
+ 26097 1
+ 1 26097
= 26109 26110
spec 15 26091 5557
spec 26111 51 26112
refl 26105
law 26114
subst 26108 26104 26101 26113 26115
+ 26098 1
+ 262 26109
= 26117 26118
+ 13938 1
= 26120 14955
all 26121
spec 23 142 5557
spec 26122 26091 26123
spec 26119 51 26124
subst 26100 26105 26102 26116 26125
subst 26100 26102 26093 26103 26126
s 26092
= 1 26099
+ 26092 0
s 26130
+ 26098 0
s 26132
= 26133 208
add0 26092
law 26135
refl 26131
law 26137
subst 26134 26130 26092 26136 26138
addS 26092 0
law 26140
subst 26100 26131 26128 26139 26141
refl 26096
law 26143
subst 26129 26096 26128 26142 26144
= 25638 208
= 25637 1
+ 26091 142
spec 26111 142 26112
= 25637 14197
spec 16611 262 16612
refl 26081
law 26152
subst 26150 3448 26091 26151 26153
subst 26147 26148 26092 26149 26154
refl 26089
law 26156
subst 26146 26081 26092 26155 26157
subst 26095 26128 26096 26145 26158
subst 26095 26096 26093 26127 26159
subst 26094 26089 26093 26160 26157
+ 26091 17019
+ 26097 17022
= 26163 1
+ 51 26148
+ 26097 262
+ 51 26166
= 26167 246
refl 26165
law 26169
subst 26168 26148 26092 26149 26170
+ 26097 246
+ 51 26109
= 26172 26173
* 485 537
+ 26175 8
+ 26175 1
+ 5 26177
= 26176 26178
all 26179
spec 34 26091 5557
spec 26180 51 26181
spec 26174 142 26182
subst 26164 26165 26093 26171 26183
+ 26091 260
+ 26097 263
= 26186 26109
refl 26185
law 26188
subst 26187 260 17019 17095 26189
+ 1 263
= 25311 26191
refl 26088
law 26193
subst 26192 3448 26091 26151 26194
subst 26090 26185 26162 26190 26195
subst 26090 26162 26093 26184 26196
subst 26090 26093 26089 26161 26197
subst 20251 26088 26089 26198 5557
mp 25705 26087 26199
subst 19450 26088 26089 26198 5557
mp 25665 26200 26201
subst 9374 8 17 25636 26202
mp 25375 5557 26203
intro 26204
gen 26205
mp 25340 25374 26206
intro 26207
dne 26208
mp 37 5557 26209
intro 26210
gen 26211
mp 25264 25310 26212
intro 26213
dne 26214
intro 26215
intro 26216
gen 26217
gen 26218
intro 26219
intro 26220
gen 26221
mp 25076 25220 26222
gen 26223
gen 26224
mp 4520 25024 26225
intro 26226
= 821 965
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
= 59 3081
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
= 4353 0
imp 26238 1600
= 64 26081
imp 26240 89
imp 583 26241
imp 26242 89
imp 26243 89
all 26244
imp 26245 89
imp 26238 89
imp 26247 2366
imp 2360 26248
imp 26249 89
imp 26246 26250
imp 26251 89
imp 26252 89
imp 26239 26253
imp 26254 89
imp 26255 89
imp 2347 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
imp 2342 26261
imp 26262 2384
imp 26263 89
imp 26264 206
all 26265
imp 26237 26266
spec 4349 2855 5557
spec 26267 17 26268
spec 196 1 5557
imp 1066 201
imp 3137 26271
imp 123 18560
imp 1870 26273
all 26274
spec 140 208 5557
spec 26275 17 26276
spec 26272 1 26277
mp 945 26278 5557
imp 207 1066
imp 2310 26280
spec 3650 17 5557
spec 26281 1 26282
= 821 875
imp 26284 89
all 26285
imp 26286 89
= 2306 3080
imp 26288 89
all 26289
imp 26290 89
+ 3080 5
= 2306 26292
imp 26293 89
all 26294
imp 26295 89
imp 26296 2310
imp 26291 26297
= 2565 18
imp 26299 89
all 26300
imp 26301 89
imp 26302 2569
imp 2650 26303
all 26304
spec 2935 17 5557
spec 26305 69 26306
spec 26298 1 26307
= 69 69
spec 26285 5 5557
refl 69
law 26311
mp 26309 26310 26312
intro 26313
mp 26287 26308 26314
mp 26231 26315 5557
mp 2365 26283 26316
spec 7729 1 7730
mp 250 26318 5557
subst 4882 1 0 5557 9063
mp 7727 26319 26320
intro 26321
mp 207 26317 26322
mp 136 26279 26323
mp 195 26270 26324
intro 26325
mp 26232 26269 26326
intro 26327
intro 26328
gen 26329
gen 26330
gen 26331
mp 4385 26227 26332
intro 26333
mp 2383 5557 5557
intro 26335
intro 26336
mp 2385 5557 26337
intro 26338
dne 26339
mp 2382 26340 5557
mp 206 5557 26341
intro 26342
imp 4081 206
= 70 127
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
imp 3712 206
all 26350
imp 2366 26351
spec 3903 5 5557
spec 26352 17 26353
mp 26349 26354 5557
spec 26344 1 26355
mp 2381 5557 5557
intro 26357
intro 26358
mp 2385 5557 26359
intro 26360
dne 26361
mp 2342 26362 5557
mp 2380 26356 26363
mp 206 5557 26364
intro 26365
mp 2382 26343 26366
intro 26367
dne 26368
intro 26369
gen 26370
intro 26371
gen 26372
gen 26373
mp 4350 26334 26374
intro 26375
= 17 150
imp 20973 4827
imp 26378 89
imp 26379 89
all 26380
= 127 148
= 1 1219
spec 14198 17 14199
refl 148
law 26385
subst 26383 148 19506 26384 26386
imp 3310 3304
imp 2262 3304
imp 5597 2295
imp 26390 89
imp 26391 89
all 26392
imp 26393 89
imp 2305 3392
imp 3292 26395
imp 26396 89
imp 26394 26397
imp 26398 89
imp 26399 89
imp 26389 26400
imp 26401 89
imp 26402 89
imp 26388 26403
imp 26404 89
imp 26405 89
all 26406
imp 26407 89
imp 3584 26408
imp 3586 1288
imp 26410 89
imp 26409 26411
imp 26412 89
imp 20683 2348
imp 3342 20686
imp 26415 89
imp 26416 89
all 26417
imp 26418 89
imp 20692 3392
imp 3292 26420
imp 26421 89
imp 26419 26422
imp 26423 89
imp 26424 89
imp 26414 26425
imp 26426 89
imp 26427 89
imp 3311 26428
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
imp 3584 26433
imp 26434 3588
imp 26435 89
* 711 17
= 26437 0
imp 26438 1288
* 675 127
= 64 26440
imp 26441 89
imp 4805 26442
imp 26443 89
imp 26444 89
all 26445
imp 26446 89
imp 26438 89
imp 26448 3392
imp 3292 26449
imp 26450 89
imp 26447 26451
imp 26452 89
imp 26453 89
imp 26439 26454
imp 26455 89
imp 26456 89
imp 4791 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 3584 26462
imp 26463 4824
imp 26464 89
= 26440 0
imp 26466 3304
* 1229 142
= 64 26468
imp 26469 89
imp 24904 26470
imp 26471 89
imp 26472 89
all 26473
imp 26474 89
imp 26466 89
imp 26476 5520
imp 5514 26477
imp 26478 89
imp 26475 26479
imp 26480 89
imp 26481 89
imp 26467 26482
imp 26483 89
imp 26484 89
imp 24889 26485
imp 26486 89
imp 26487 89
all 26488
imp 26489 89
imp 3303 26490
imp 5536 1288
imp 26492 89
imp 26491 26493
imp 26494 89
imp 5490 1288
imp 21091 1288
imp 654 5227
all 26498
all 26499
imp 26500 4181
imp 26501 89
imp 26502 89
imp 394 26503
imp 26504 89
imp 26505 89
all 26506
imp 26507 89
imp 26508 89
all 26509
imp 26510 89
imp 26511 21108
imp 26512 89
imp 26513 89
all 26514
imp 26515 89
imp 21114 5520
imp 5514 26517
imp 26518 89
imp 26516 26519
imp 26520 89
imp 26521 89
imp 26497 26522
imp 26523 89
imp 26524 89
imp 26496 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 3303 26530
imp 5536 2348
imp 26532 89
imp 26531 26533
imp 26534 89
imp 5505 2351
imp 26536 89
imp 26537 89
all 26538
imp 26539 89
imp 2361 5520
imp 5514 26541
imp 26542 89
imp 26540 26543
imp 26544 89
imp 26545 89
imp 2349 26546
imp 26547 89
imp 26548 89
imp 5491 26549
imp 26550 89
imp 26551 89
all 26552
imp 26553 89
imp 3303 26554
imp 26555 5538
imp 26556 89
imp 26557 12034
imp 26535 26558
imp 26495 26559
= 26468 0
imp 26561 5149
* 1650 262
= 64 26563
imp 26564 89
imp 21503 26565
imp 26566 89
imp 26567 89
all 26568
imp 26569 89
imp 26561 89
imp 26571 19430
imp 13622 26572
imp 26573 89
imp 26570 26574
imp 26575 89
imp 26576 89
imp 26562 26577
imp 26578 89
imp 26579 89
imp 21489 26580
imp 26581 89
imp 26582 89
all 26583
imp 26584 89
imp 19401 26585
imp 26586 21522
imp 26587 89
imp 21211 2262
imp 19420 21228
imp 26590 89
imp 26591 89
all 26592
imp 26593 89
imp 21234 19430
imp 13622 26595
imp 26596 89
imp 26594 26597
imp 26598 89
imp 26599 89
imp 26589 26600
imp 26601 89
imp 26602 89
imp 19406 26603
imp 26604 89
imp 26605 89
all 26606
imp 26607 89
imp 19401 26608
imp 26609 19448
imp 26610 89
imp 21027 2799
imp 26612 89
imp 26613 89
all 26614
imp 26615 89
imp 2764 19430
imp 13622 26617
imp 26618 89
imp 26616 26619
imp 26620 89
imp 26621 89
imp 2783 26622
imp 26623 89
imp 26624 89
imp 21013 26625
imp 26626 89
imp 26627 89
all 26628
imp 26629 89
imp 19401 26630
imp 26631 21049
imp 26632 89
imp 26633 10499
imp 26611 26634
imp 26588 26635
all 26636
= 26563 0
imp 26638 2348
* 1615 399
= 64 26640
imp 26641 89
imp 13719 26642
imp 26643 89
imp 26644 89
all 26645
imp 26646 89
imp 26638 89
imp 26648 13678
imp 5284 26649
imp 26650 89
imp 26647 26651
imp 26652 89
imp 26653 89
imp 26639 26654
imp 26655 89
imp 26656 89
imp 13705 26657
imp 26658 89
imp 26659 89
all 26660
imp 26661 89
imp 13632 26662
imp 26663 13738
imp 26664 89
imp 21293 2262
imp 13761 21296
imp 26667 89
imp 26668 89
all 26669
imp 26670 89
imp 21302 13678
imp 5284 26672
imp 26673 89
imp 26671 26674
imp 26675 89
imp 26676 89
imp 26666 26677
imp 26678 89
imp 26679 89
imp 13747 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
imp 13632 26685
imp 26686 13780
imp 26687 89
imp 13632 23763
imp 26689 21131
imp 26690 89
imp 26691 3561
imp 26688 26692
imp 26665 26693
all 26694
all 26695
* 1615 142
= 26697 0
imp 26698 2348
* 1343 262
= 64 26700
imp 26701 89
imp 5388 26702
imp 26703 89
imp 26704 89
all 26705
imp 26706 89
imp 26698 89
imp 26708 5347
imp 5341 26709
imp 26710 89
imp 26707 26711
imp 26712 89
imp 26713 89
imp 26699 26714
imp 26715 89
imp 26716 89
imp 5374 26717
imp 26718 89
imp 26719 89
all 26720
imp 26721 89
imp 5295 26722
imp 26723 5407
imp 26724 89
= 1615 0
imp 26726 2262
= 64 1343
imp 26728 89
imp 5430 26729
imp 26730 89
imp 26731 89
all 26732
imp 26733 89
imp 26726 89
imp 26735 5347
imp 5341 26736
imp 26737 89
imp 26734 26738
imp 26739 89
imp 26740 89
imp 26727 26741
imp 26742 89
imp 26743 89
imp 5416 26744
imp 26745 89
imp 26746 89
all 26747
imp 26748 89
imp 5295 26749
imp 26750 5449
imp 26751 89
imp 21226 2799
imp 26753 89
imp 26754 89
all 26755
imp 26756 89
imp 2764 5347
imp 5341 26758
imp 26759 89
imp 26757 26760
imp 26761 89
imp 26762 89
imp 2783 26763
imp 26764 89
imp 26765 89
imp 21210 26766
imp 26767 89
imp 26768 89
all 26769
imp 26770 89
imp 5295 26771
imp 26772 21251
imp 26773 89
imp 26774 3561
imp 26752 26775
imp 26725 26776
all 26777
all 26778
all 26779
imp 207 26780
imp 20692 26781
imp 19662 3488
imp 26783 89
imp 26784 89
all 26785
imp 26786 89
imp 3456 5748
imp 5742 26788
imp 26789 89
imp 26787 26790
imp 26791 89
imp 26792 89
imp 3486 26793
imp 26794 89
imp 26795 89
imp 19648 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 5696 26801
imp 26802 19684
imp 26803 89
imp 19707 3510
imp 26805 89
imp 26806 89
all 26807
imp 26808 89
imp 3305 5748
imp 5742 26810
imp 26811 89
imp 26809 26812
imp 26813 89
imp 26814 89
imp 3508 26815
imp 26816 89
imp 26817 89
imp 19693 26818
imp 26819 89
imp 26820 89
all 26821
imp 26822 89
imp 5696 26823
imp 26824 19726
imp 26825 89
imp 5696 24110
imp 26827 5766
imp 26828 89
imp 26829 3561
imp 26826 26830
imp 26804 26831
all 26832
all 26833
all 26834
imp 207 26835
imp 3485 26836
all 26837
spec 3610 262 5557
spec 26838 480 26839
spec 26782 5 26840
mp 20663 26841 22598
= 0 5
spec 7729 5 7730
imp 14647 250
spec 1865 399 5557
spec 26845 5 26846
mp 1959 26847 5557
mp 599 26844 26848
subst 2336 5 0 5557 6457
mp 26843 26849 26850
intro 26851
mp 3485 26842 26852
spec 26696 127 26853
spec 26637 17 26854
spec 26560 142 26855
imp 24904 3958
imp 26857 89
imp 26858 89
all 26859
imp 26860 89
imp 26861 20617
imp 26862 89
imp 26863 89
imp 10732 26864
imp 26865 89
imp 26866 89
imp 24889 26867
imp 26868 89
imp 26869 89
all 26870
imp 26871 89
imp 3303 26872
imp 26873 26493
imp 26874 89
s 26468
+ 26876 1
= 26877 2062
imp 26878 89
all 26879
imp 26880 89
+ 2067 26468
= 17 26882
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 26881 26887
imp 26888 89
imp 26889 89
imp 2059 26890
imp 26891 89
imp 26892 89
imp 394 26893
imp 26894 89
imp 26895 89
all 26896
imp 26897 89
imp 26898 89
all 26899
imp 26900 89
imp 21007 119
imp 1753 26902
imp 21084 119
imp 8681 26904
all 26905
spec 1580 480 5557
spec 26906 1 26907
spec 26903 746 26908
mp 20973 26909 5557
* 1650 127
s 26911
+ 26912 1
= 26913 1728
imp 26914 89
all 26915
imp 26916 89
+ 1733 26911
= 17 26918
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 26917 26923
imp 26924 89
imp 26925 89
imp 1725 26926
imp 26927 89
imp 26928 89
imp 394 26929
imp 26930 89
imp 26931 89
all 26932
imp 26933 89
imp 26934 89
all 26935
imp 26936 89
imp 14647 26937
spec 1213 399 5557
spec 26938 5 26939
mp 1959 26940 5557
mp 26901 26910 26941
subst 26875 1 746 26942 5557
mp 26465 26856 26943
mp 26436 26944 5557
mp 26413 26945 5557
subst 9374 19506 148 26387 26946
intro 26947
mp 4826 5557 5557
intro 26949
intro 26950
mp 26378 5557 26951
intro 26952
dne 26953
mp 4826 26948 26954
intro 26955
mp 20973 5557 5557
intro 26957
intro 26958
mp 26378 5557 26959
intro 26960
dne 26961
mp 20973 26956 26962
intro 26963
mp 26379 26964 5557
mp 26382 5557 26965
intro 26966
gen 26967
mp 26381 5557 26968
intro 26969
dne 26970
intro 26971
mp 4240 5557 5557
intro 26973
intro 26974
mp 4242 5557 26975
intro 26976
dne 26977
mp 4240 26972 26978
intro 26979
mp 4192 5557 5557
intro 26981
intro 26982
mp 4242 5557 26983
intro 26984
dne 26985
mp 4192 26980 26986
intro 26987
mp 4243 26988 5557
mp 26377 5557 26989
intro 26990
gen 26991
mp 4245 5557 26992
intro 26993
dne 26994
intro 26995
intro 26996
intro 26997
gen 26998
gen 26999
gen 27000
gen 27001
gen 27002
mp 4344 26376 27003
intro 27004
imp 4192 4303
imp 27006 89
imp 27007 89
all 27008
imp 3544 2295
imp 27010 89
imp 27011 89
all 27012
imp 27013 89
imp 27014 26397
imp 27015 89
imp 27016 89
imp 2263 27017
imp 27018 89
imp 27019 89
imp 3530 27020
imp 27021 89
imp 27022 89
all 27023
imp 27024 89
imp 3584 27025
imp 27026 3598
imp 27027 89
imp 27028 9374
imp 26413 27029
imp 20609 2351
imp 27031 89
imp 27032 89
all 27033
imp 27034 89
imp 27035 26543
imp 27036 89
imp 27037 89
imp 2624 27038
imp 27039 89
imp 27040 89
imp 20595 27041
imp 27042 89
imp 27043 89
all 27044
imp 27045 89
imp 3303 27046
imp 27047 20631
imp 27048 89
imp 26557 119
imp 27049 27050
all 27051
spec 4091 1 5557
spec 4090 142 27053
spec 27052 127 27054
spec 27030 17 27055
imp 5597 3958
imp 27057 89
imp 27058 89
all 27059
imp 27060 89
imp 27061 4432
imp 27062 89
imp 27063 89
imp 10732 27064
imp 27065 89
imp 27066 89
imp 26388 27067
imp 27068 89
imp 27069 89
all 27070
imp 27071 89
imp 3584 27072
imp 27073 26411
imp 27074 89
imp 5280 3095
imp 1256 27076
imp 14647 119
imp 1677 27078
all 27079
spec 1580 262 5557
spec 27080 5 27081
spec 27077 1 27082
mp 1280 27083 5557
mp 4192 27084 5557
subst 27075 5 1 27085 5557
mp 4240 27056 27086
mp 4302 27087 5557
intro 27088
mp 4302 5557 5557
intro 27090
intro 27091
mp 27006 5557 27092
intro 27093
dne 27094
mp 4302 27089 27095
intro 27096
mp 27006 5557 26983
intro 27098
dne 27099
mp 4192 27097 27100
intro 27101
mp 27007 27102 5557
mp 25375 5557 27103
intro 27104
gen 27105
mp 27009 5557 27106
intro 27107
dne 27108
intro 27109
mp 4129 5557 5557
intro 27111
intro 27112
mp 4131 5557 27113
intro 27114
dne 27115
mp 4129 27110 27116
intro 27117
mp 4103 5557 5557
intro 27119
intro 27120
mp 4131 5557 27121
intro 27122
dne 27123
mp 4103 27118 27124
intro 27125
mp 4132 27126 5557
mp 37 5557 27127
intro 27128
gen 27129
mp 4134 5557 27130
intro 27131
dne 27132
intro 27133
intro 27134
gen 27135
gen 27136
gen 27137
gen 27138
mp 4168 27005 27139
intro 27140
mp 4083 5557 5557
intro 27142
intro 27143
mp 4085 5557 27144
intro 27145
dne 27146
mp 3979 27147 5557
subst 4882 1 0 27148 9063
mp 3980 5557 5557
intro 27150
intro 27151
mp 4064 5557 27152
intro 27153
dne 27154
mp 3979 27155 5557
subst 3095 0 1 27149 27156
mp 119 5557 27157
intro 27158
imp 2597 3510
imp 27160 89
imp 27161 89
all 27162
imp 27163 89
imp 3305 2570
imp 2532 27165
imp 27166 89
imp 27164 27167
imp 27168 89
imp 27169 89
imp 3312 27170
imp 27171 89
imp 27172 89
imp 4104 27173
imp 27174 89
imp 27175 89
all 27176
imp 27177 89
imp 2562 3510
imp 27179 89
imp 27180 89
all 27181
imp 27182 89
imp 27183 27167
imp 27184 89
imp 27185 89
imp 4655 27186
imp 27187 89
imp 27188 89
imp 3693 27189
imp 27190 89
imp 27191 89
all 27192
imp 27193 89
imp 27194 3095
imp 27178 27195
imp 4945 7341
imp 27197 89
imp 27198 89
all 27199
imp 27200 89
imp 7347 2809
imp 2763 27202
imp 27203 89
imp 27201 27204
imp 27205 89
imp 27206 89
imp 5150 27207
imp 27208 89
imp 27209 89
imp 4931 27210
imp 27211 89
imp 27212 89
all 27213
imp 27214 89
imp 2797 7341
imp 27216 89
imp 27217 89
all 27218
imp 27219 89
imp 27220 27204
imp 27221 89
imp 27222 89
imp 5168 27223
imp 27224 89
imp 27225 89
imp 2782 27226
imp 27227 89
imp 27228 89
all 27229
imp 27230 89
imp 27231 119
imp 27215 27232
all 27233
imp 3382 2351
imp 27235 89
imp 27236 89
all 27237
imp 27238 89
imp 2361 3392
imp 3292 27240
imp 27241 89
imp 27239 27242
imp 27243 89
imp 27244 89
imp 2624 27245
imp 27246 89
imp 27247 89
imp 3367 27248
imp 27249 89
imp 27250 89
all 27251
imp 27252 89
imp 3544 2351
imp 27254 89
imp 27255 89
all 27256
imp 27257 89
imp 27258 27242
imp 27259 89
imp 27260 89
imp 2349 27261
imp 27262 89
imp 27263 89
imp 3530 27264
imp 27265 89
imp 27266 89
all 27267
imp 27268 89
imp 27269 119
imp 27253 27270
all 27271
all 27272
spec 4042 17 5557
spec 27273 127 27274
spec 27234 5 27275
spec 27196 1 27276
mp 4063 5557 5557
intro 27278
intro 27279
mp 4064 5557 27280
intro 27281
dne 27282
mp 3280 27283 5557
mp 4062 27277 27284
mp 4082 5557 5557
intro 27286
intro 27287
mp 4085 5557 27288
intro 27289
dne 27290
mp 3280 27291 5557
mp 4081 27285 27292
mp 119 5557 27293
intro 27294
mp 3979 27159 27295
intro 27296
dne 27297
intro 27298
intro 27299
gen 27300
gen 27301
gen 27302
gen 27303
mp 4092 27141 27304
intro 27305
imp 4945 2799
imp 27307 89
imp 27308 89
all 27309
imp 27310 89
imp 27311 2812
imp 27312 89
imp 27313 89
imp 3368 27314
imp 27315 89
imp 27316 89
imp 4931 27317
imp 27318 89
imp 27319 89
all 27320
= 2639 262
imp 27322 89
imp 2752 27323
imp 27324 89
imp 27325 89
all 27326
imp 27327 89
= 2765 17
imp 27329 89
all 27330
imp 27331 89
imp 27332 89
imp 2764 27333
imp 2763 27334
imp 27335 89
imp 27328 27336
imp 27337 89
imp 27338 89
imp 2722 27339
imp 27340 89
imp 27341 89
imp 2721 27342
imp 27343 89
= 584 399
imp 27345 89
imp 4805 27346
imp 27347 89
imp 27348 89
all 27349
imp 27350 89
= 3350 127
imp 27352 89
all 27353
imp 27354 89
imp 27355 89
imp 3305 27356
imp 3292 27357
imp 27358 89
imp 27351 27359
imp 27360 89
imp 27361 89
imp 24870 27362
imp 27363 89
imp 27364 89
imp 4791 27365
imp 27366 89
imp 3342 3510
imp 27368 89
imp 27369 89
all 27370
imp 27371 89
imp 27372 3518
imp 27373 89
imp 27374 89
imp 3312 27375
imp 27376 89
imp 27377 89
imp 3311 27378
imp 27379 89
= 142 127
imp 27380 27381
imp 27367 27382
= 4537 485
imp 27384 89
imp 24904 27385
imp 27386 89
imp 27387 89
all 27388
imp 27389 89
= 5515 142
imp 27391 89
all 27392
imp 27393 89
imp 27394 89
imp 7347 27395
imp 5514 27396
imp 27397 89
imp 27390 27398
imp 27399 89
imp 27400 89
imp 24890 27401
imp 27402 89
imp 27403 89
imp 24889 27404
imp 27405 89
= 262 5
imp 23644 27407
imp 27406 27408
all 27409
imp 7458 5149
imp 21503 24194
imp 27412 89
imp 27413 89
all 27414
imp 27415 89
imp 27416 24207
imp 27417 89
imp 27418 89
imp 27411 27419
imp 27420 89
imp 27421 89
imp 21489 27422
imp 27423 89
= 399 5
imp 23703 27425
imp 27424 27426
all 27427
all 27428
imp 7907 2348
imp 13719 24259
imp 27431 89
imp 27432 89
all 27433
imp 27434 89
imp 27435 24272
imp 27436 89
imp 27437 89
imp 27430 27438
imp 27439 89
imp 27440 89
imp 13705 27441
imp 27442 89
imp 21106 9733
imp 27444 89
imp 27445 89
all 27446
imp 27447 89
imp 8254 13678
imp 5284 27449
imp 27450 89
imp 27448 27451
imp 27452 89
imp 27453 89
imp 9731 27454
imp 27455 89
imp 27456 89
imp 21090 27457
imp 27458 89
imp 27459 2821
imp 27443 27460
all 27461
all 27462
all 27463
imp 5388 2754
imp 27465 89
imp 27466 89
all 27467
imp 27468 89
imp 2764 24373
imp 5341 27470
imp 27471 89
imp 27469 27472
imp 27473 89
imp 27474 89
imp 2722 27475
imp 27476 89
imp 27477 89
imp 5374 27478
imp 27479 89
imp 26768 2821
imp 27480 27481
all 27482
all 27483
all 27484
all 27485
spec 2828 262 5557
spec 27486 142 27487
spec 27464 127 27488
spec 27429 5 27489
spec 27410 17 27490
spec 27383 1 27491
mp 27344 27492 5557
mp 27319 27493 5557
mp 25375 5557 27494
intro 27495
gen 27496
mp 27321 5557 27497
intro 27498
dne 27499
mp 37 5557 27500
intro 27501
gen 27502
mp 4020 5557 27503
intro 27504
dne 27505
intro 27506
intro 27507
gen 27508
gen 27509
gen 27510
gen 27511
mp 4043 27306 27512
intro 27513
imp 1541 89
all 27515
spec 1217 5 5557
imp 4162 89
all 27518
imp 27519 89
imp 3280 2325
imp 27521 4084
imp 27522 89
imp 27523 89
all 27524
spec 2389 5 5771
imp 4192 4967
imp 27527 89
imp 27528 89
all 27529
imp 27530 89
imp 27531 89
all 27532
imp 27533 89
spec 27532 1 5557
imp 745 2499
imp 27536 89
imp 27537 89
imp 394 27538
imp 27539 89
imp 27540 89
all 27541
imp 27542 89
imp 27543 89
all 27544
imp 27545 89
imp 27546 27524
imp 27547 89
spec 4160 5 5557
mp 27546 5557 5557
mp 27523 27550 5557
intro 27551
mp 27548 27549 27552
intro 27553
mp 4162 27535 27554
intro 27555
mp 27534 5557 27556
intro 27557
gen 27558
mp 27525 27526 27559
intro 27560
dne 27561
mp 27520 5557 27562
intro 27563
gen 27564
mp 27516 27517 27565
intro 27566
dne 27567
gen 27568
gen 27569
mp 4002 27514 27570
intro 27571
imp 1417 2262
imp 3956 3914
imp 27574 89
imp 27575 89
all 27576
imp 27577 89
imp 3920 2311
imp 2304 27579
imp 27580 89
imp 27578 27581
imp 27582 89
imp 27583 89
imp 27573 27584
imp 27585 89
imp 27586 89
imp 3944 27587
imp 27588 89
imp 27589 89
all 27590
imp 27591 89
imp 3280 27592
imp 27593 3981
imp 27594 89
imp 2562 3914
imp 27596 89
imp 27597 89
all 27598
imp 27599 89
imp 3920 2570
imp 2532 27601
imp 27602 89
imp 27600 27603
imp 27604 89
imp 27605 89
imp 3912 27606
imp 27607 89
imp 27608 89
imp 3693 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
imp 3731 27614
imp 27615 3735
imp 27616 89
imp 27617 206
spec 3942 17 5557
spec 27618 5 27619
imp 1514 119
imp 1468 27621
all 27622
spec 1580 0 5557
spec 27623 1 27624
spec 27622 51 27625
mp 1514 27626 5557
mp 820 27627 5557
subst 4129 1 51 27628 5557
mp 27595 27620 27629
intro 27630
mp 3983 5557 5557
intro 27632
intro 27633
mp 3985 5557 27634
intro 27635
dne 27636
mp 3983 27631 27637
intro 27638
mp 1514 5557 5557
intro 27640
intro 27641
mp 3985 5557 27642
intro 27643
dne 27644
mp 1514 27639 27645
intro 27646
mp 3986 27647 5557
mp 1600 5557 27648
intro 27649
gen 27650
mp 3988 5557 27651
intro 27652
dne 27653
intro 27654
gen 27655
gen 27656
mp 3992 27572 27657
intro 27658
mp 3939 5557 26337
intro 27660
dne 27661
mp 2382 27662 5557
mp 206 5557 27663
intro 27664
imp 2293 3914
imp 27666 89
imp 27667 89
all 27668
imp 27669 89
imp 27670 27581
imp 27671 89
imp 27672 89
imp 3912 27673
imp 27674 89
imp 27675 89
imp 2261 27676
imp 27677 89
imp 27678 89
all 27679
imp 27680 89
imp 27681 206
spec 3936 5 5557
spec 27682 1 27683
mp 3938 5557 5557
intro 27685
intro 27686
mp 3939 5557 27687
intro 27688
dne 27689
mp 2342 27690 5557
mp 3934 27684 27691
mp 206 5557 27692
intro 27693
mp 2382 27665 27694
intro 27695
dne 27696
intro 27697
gen 27698
gen 27699
mp 3943 27659 27700
intro 27701
= 8 51
imp 27703 89
all 27704
imp 27705 89
imp 27706 89
imp 3234 89
spec 3903 1 5557
spec 3902 51 27709
spec 125 1 5557
spec 124 51 27711
spec 3662 1 5557
mp 3234 27713 5557
mp 448 27712 27714
mp 27706 5557 27715
intro 27716
mp 27708 27710 27717
mp 3936 5557 27718
intro 27719
spec 3910 1 5557
spec 3909 51 27721
mp 27706 27722 5557
mp 3936 5557 27723
intro 27724
mp 27707 27720 27725
intro 27726
dne 27727
gen 27728
mp 3937 27702 27729
intro 27730
imp 4018 2623
imp 2820 2782
all 27733
imp 27022 3530
all 27735
all 27736
spec 2715 127 5557
spec 27737 17 27738
spec 27734 5 27739
spec 27732 1 27740
mp 2322 27741 5557
mp 2260 27742 5557
mp 1600 5557 27743
intro 27744
gen 27745
mp 2324 5557 27746
intro 27747
dne 27748
intro 27749
gen 27750
intro 27751
gen 27752
gen 27753
mp 3911 27731 27754
intro 27755
imp 2260 646
imp 2262 646
imp 398 2279
all 27759
all 27760
imp 27761 436
imp 27762 89
imp 27763 89
imp 394 27764
imp 27765 89
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
all 27770
imp 27771 89
= 584 127
imp 27773 89
imp 27772 27774
imp 27775 89
imp 27776 89
all 27777
imp 27778 89
imp 3012 89
imp 2305 27780
imp 2304 27781
imp 27782 89
imp 27779 27783
imp 27784 89
imp 27785 89
imp 27758 27786
imp 27787 89
imp 27788 89
imp 27757 27789
imp 27790 89
imp 2622 646
imp 2348 646
imp 398 2548
all 27794
all 27795
imp 27796 436
imp 27797 89
imp 27798 89
imp 394 27799
imp 27800 89
imp 27801 89
all 27802
imp 27803 89
imp 27804 89
all 27805
imp 27806 89
imp 27807 2351
imp 27808 89
imp 27809 89
all 27810
imp 27811 89
imp 27812 4010
imp 27813 89
imp 27814 89
imp 27793 27815
imp 27816 89
imp 27817 89
imp 27792 27818
imp 27819 89
imp 27820 2262
imp 2662 27821
= 142 5
imp 4668 27823
imp 27367 27824
all 27825
all 27826
= 584 485
imp 27828 89
imp 23864 27829
imp 27830 89
imp 27831 89
all 27832
imp 27833 89
= 5515 127
imp 27835 89
all 27836
imp 27837 89
imp 27838 89
imp 7347 27839
imp 5514 27840
imp 27841 89
imp 27834 27842
imp 27843 89
imp 27844 89
imp 10284 27845
imp 27846 89
imp 27847 89
imp 23848 27848
imp 27849 89
imp 23644 2821
imp 27850 27851
all 27852
all 27853
all 27854
imp 20736 2754
imp 27856 89
imp 27857 89
all 27858
imp 27859 89
imp 2764 24204
imp 13622 27861
imp 27862 89
imp 27860 27863
imp 27864 89
imp 27865 89
imp 2722 27866
imp 27867 89
imp 27868 89
imp 20722 27869
imp 27870 89
imp 26627 2821
imp 27871 27872
all 27873
all 27874
all 27875
all 27876
spec 2828 127 5557
spec 27877 17 27878
spec 27855 5 27879
spec 27827 1 27880
spec 2824 0 27881
spec 27822 17 27882
mp 2322 27883 5557
intro 24642
mp 27757 5557 27885
mp 27758 5557 27885
imp 398 553
all 27888
all 27889
imp 27890 809
imp 27891 89
imp 27892 89
imp 394 27893
imp 27894 89
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
* 51 17
= 27902 17
imp 27903 89
imp 27901 27904
imp 27905 89
spec 27777 51 5557
spec 2211 127 5557
mp 27901 5557 27908
spec 56 17 5557
mp 27903 27909 27910
intro 27911
mp 27906 27907 27912
intro 27913
mp 27779 5557 27914
intro 5557
intro 27916
mp 27782 27915 27917
intro 27918
mp 27785 27887 27919
intro 27920
mp 27788 27886 27921
intro 27922
mp 27791 27884 27923
mp 1600 5557 27924
intro 27925
gen 27926
mp 2324 5557 27927
intro 27928
dne 27929
intro 27930
gen 27931
intro 27932
gen 27933
gen 27934
mp 3904 27756 27935
intro 27936
* 3080 17
= 27938 1
* 69 127
* 875 142
= 27941 1
* 18920 127
= 14066 1825
+ 3419 1
= 27945 399
imp 27946 89
all 27947
imp 27948 89
imp 27949 1288
= 1290 3418
imp 27951 89
all 27952
imp 27953 89
= 1295 3850
= 184 15999
imp 27956 89
all 27957
imp 27958 89
imp 27959 670
all 27960
all 27961
s 15922
* 27963 5
s 27964
= 674 27965
imp 27966 89
all 27967
imp 27968 89
* 1 27965
+ 27970 262
= 17 27971
imp 27972 89
all 27973
imp 27974 89
imp 27975 89
imp 27969 27976
imp 27977 89
imp 27978 89
imp 27962 27979
imp 27980 89
imp 27981 89
imp 394 27982
imp 27983 89
imp 27984 89
all 27985
imp 27986 89
imp 27987 89
all 27988
imp 27989 89
imp 27990 1379
imp 27991 89
imp 27992 89
imp 27955 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
all 27999
imp 28000 89
imp 28001 89
all 28002
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
imp 27954 28007
imp 28008 89
imp 27950 28009
imp 28010 89
= 14076 3745
+ 1221 650
= 184 28013
imp 28014 89
all 28015
imp 28016 89
imp 28017 670
all 28018
all 28019
s 3410
* 28021 5
s 28022
= 261 28023
imp 28024 89
all 28025
imp 28026 89
* 1 28023
+ 28028 142
= 17 28029
imp 28030 89
all 28031
imp 28032 89
imp 28033 89
imp 28027 28034
imp 28035 89
imp 28036 89
imp 28020 28037
imp 28038 89
imp 28039 89
imp 394 28040
imp 28041 89
imp 28042 89
all 28043
imp 28044 89
imp 28045 89
all 28046
imp 28047 89
* 70 142
= 28049 5
imp 5280 28050
imp 702 28051
imp 28048 28052
imp 28012 28053
imp 28011 28054
+ 3859 1
= 28056 485
imp 28057 89
all 28058
imp 28059 89
imp 28060 3304
= 3306 3858
imp 28062 89
all 28063
imp 28064 89
= 6588 28013
+ 5302 1297
= 184 28067
imp 28068 89
all 28069
imp 28070 89
imp 28071 670
all 28072
all 28073
s 3759
* 28075 5
s 28076
= 674 28077
imp 28078 89
all 28079
imp 28080 89
* 1 28077
+ 28082 262
= 17 28083
imp 28084 89
all 28085
imp 28086 89
imp 28087 89
imp 28081 28088
imp 28089 89
imp 28090 89
imp 28074 28091
imp 28092 89
imp 28093 89
imp 394 28094
imp 28095 89
imp 28096 89
all 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
* 59 703
= 28103 17
imp 28104 89
imp 772 28105
imp 28106 89
imp 28107 89
imp 6640 28108
imp 28109 89
imp 28110 89
imp 28102 28111
imp 28112 89
imp 28113 89
imp 28066 28114
imp 28115 89
imp 28116 89
all 28117
imp 28118 89
imp 28119 89
all 28120
imp 28121 89
imp 28122 89
all 28123
imp 28124 89
imp 28125 89
all 28126
imp 28127 89
imp 28065 28128
imp 28129 89
imp 28061 28130
imp 28131 89
+ 399 485
= 28133 3418
= 184 3767
imp 28135 89
all 28136
imp 28137 89
imp 28138 670
all 28139
all 28140
s 3850
* 28142 5
s 28143
= 674 28144
imp 28145 89
all 28146
imp 28147 89
* 1 28144
+ 28149 262
= 17 28150
imp 28151 89
all 28152
imp 28153 89
imp 28154 89
imp 28148 28155
imp 28156 89
imp 28157 89
imp 28141 28158
imp 28159 89
imp 28160 89
imp 394 28161
imp 28162 89
imp 28163 89
all 28164
imp 28165 89
imp 28166 89
all 28167
imp 28168 89
imp 14647 1679
imp 1959 28170
imp 28169 28171
imp 28134 28172
imp 28132 28173
all 28174
+ 28021 1
= 28176 537
imp 28177 89
all 28178
imp 28179 89
imp 28180 5149
= 5486 3410
imp 28182 89
all 28183
imp 28184 89
+ 1221 127
= 28186 3767
+ 5703 5302
= 184 28188
imp 28189 89
all 28190
imp 28191 89
imp 28192 670
all 28193
all 28194
s 15999
* 28196 5
s 28197
= 674 28198
imp 28199 89
all 28200
imp 28201 89
* 1 28198
+ 28203 262
= 17 28204
imp 28205 89
all 28206
imp 28207 89
imp 28208 89
imp 28202 28209
imp 28210 89
imp 28211 89
imp 28195 28212
imp 28213 89
imp 28214 89
imp 394 28215
imp 28216 89
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
= 261 6077
imp 28224 89
all 28225
imp 28226 89
+ 6082 142
= 17 28228
imp 28229 89
all 28230
imp 28231 89
imp 28232 89
imp 28227 28233
imp 28234 89
imp 28235 89
imp 6592 28236
imp 28237 89
imp 28238 89
imp 394 28239
imp 28240 89
imp 28241 89
all 28242
imp 28243 89
imp 28244 89
all 28245
imp 28246 89
* 59 650
= 28248 17
imp 28249 89
imp 772 28250
imp 28251 89
imp 28252 89
imp 28247 28253
imp 28254 89
imp 28255 89
imp 28223 28256
imp 28257 89
imp 28258 89
imp 28187 28259
imp 28260 89
imp 28261 89
all 28262
imp 28263 89
imp 28264 89
all 28265
imp 28266 89
imp 28267 89
all 28268
imp 28269 89
imp 28270 89
all 28271
imp 28272 89
imp 28185 28273
imp 28274 89
imp 28181 28275
imp 28276 89
+ 485 537
= 28278 3858
= 184 15922
imp 28280 89
all 28281
imp 28282 89
imp 28283 670
all 28284
all 28285
s 28013
* 28287 5
s 28288
= 674 28289
imp 28290 89
all 28291
imp 28292 89
* 1 28289
+ 28294 262
= 17 28295
imp 28296 89
all 28297
imp 28298 89
imp 28299 89
imp 28293 28300
imp 28301 89
imp 28302 89
imp 28286 28303
imp 28304 89
imp 28305 89
imp 394 28306
imp 28307 89
imp 28308 89
all 28309
imp 28310 89
imp 28311 89
all 28312
imp 28313 89
* 59 399
= 28315 17
imp 10262 28316
imp 1677 28317
imp 28314 28318
imp 28279 28319
imp 28277 28320
all 28321
all 28322
+ 28142 1
= 28324 703
imp 28325 89
all 28326
imp 28327 89
imp 28328 7458
= 9286 3850
imp 28330 89
all 28331
imp 28332 89
+ 1342 127
= 28334 15922
+ 5793 5703
= 184 28336
imp 28337 89
all 28338
imp 28339 89
imp 28340 670
all 28341
all 28342
s 28067
* 28344 5
s 28345
= 674 28346
imp 28347 89
all 28348
imp 28349 89
* 1 28346
+ 28351 262
= 17 28352
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
imp 28350 28357
imp 28358 89
imp 28359 89
imp 28343 28360
imp 28361 89
imp 28362 89
imp 394 28363
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 28368 89
all 28369
imp 28370 89
* 59 1221
= 28372 17
imp 28373 89
imp 772 28374
imp 28375 89
imp 28376 89
imp 11184 28377
imp 28378 89
imp 28379 89
imp 28371 28380
imp 28381 89
imp 28382 89
imp 28335 28383
imp 28384 89
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
all 28389
imp 28390 89
imp 28391 89
all 28392
imp 28393 89
imp 28394 89
all 28395
imp 28396 89
imp 28333 28397
imp 28398 89
imp 28329 28399
imp 28400 89
imp 772 3821
imp 3819 28402
imp 3795 28403
imp 3758 28404
imp 28401 28405
all 28406
all 28407
all 28408
+ 28287 1
= 28410 650
imp 28411 89
all 28412
imp 28413 89
imp 28414 1288
= 9306 28013
imp 28416 89
all 28417
imp 28418 89
+ 1305 127
= 28420 3759
+ 5917 5793
= 184 28422
imp 28423 89
all 28424
imp 28425 89
imp 28426 670
all 28427
all 28428
s 28188
* 28430 5
s 28431
= 674 28432
imp 28433 89
all 28434
imp 28435 89
* 1 28432
+ 28437 262
= 17 28438
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
imp 28436 28443
imp 28444 89
imp 28445 89
imp 28429 28446
imp 28447 89
imp 28448 89
imp 394 28449
imp 28450 89
imp 28451 89
all 28452
imp 28453 89
imp 28454 89
all 28455
imp 28456 89
imp 11339 1376
imp 28458 89
imp 28459 89
imp 28457 28460
imp 28461 89
imp 28462 89
imp 28421 28463
imp 28464 89
imp 28465 89
all 28466
imp 28467 89
imp 28468 89
all 28469
imp 28470 89
imp 28471 89
all 28472
imp 28473 89
imp 28474 89
all 28475
imp 28476 89
imp 28419 28477
imp 28478 89
imp 28415 28479
imp 28480 89
imp 1370 1582
imp 27990 28482
imp 27955 28483
imp 28481 28484
all 28485
all 28486
all 28487
all 28488
+ 3768 1
= 28490 399
imp 28491 89
all 28492
imp 28493 89
imp 28494 1288
= 1290 3767
imp 28496 89
all 28497
imp 28498 89
= 1295 15999
+ 6158 5917
= 184 28501
imp 28502 89
all 28503
imp 28504 89
imp 28505 670
all 28506
all 28507
s 28336
* 28509 5
s 28510
= 674 28511
imp 28512 89
all 28513
imp 28514 89
* 1 28511
+ 28516 262
= 17 28517
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
imp 28515 28522
imp 28523 89
imp 28524 89
imp 28508 28525
imp 28526 89
imp 28527 89
imp 394 28528
imp 28529 89
imp 28530 89
all 28531
imp 28532 89
imp 28533 89
all 28534
imp 28535 89
imp 28536 1379
imp 28537 89
imp 28538 89
imp 28500 28539
imp 28540 89
imp 28541 89
all 28542
imp 28543 89
imp 28544 89
all 28545
imp 28546 89
imp 28547 89
all 28548
imp 28549 89
imp 28550 89
all 28551
imp 28552 89
imp 28499 28553
imp 28554 89
imp 28495 28555
imp 28556 89
= 1219 28013
imp 28102 1583
imp 28558 28559
imp 28557 28560
all 28561
all 28562
all 28563
all 28564
all 28565
spec 1592 1825 5557
spec 28566 142 28567
spec 28489 127 28568
spec 28409 262 28569
spec 28323 1 28570
spec 28175 5 28571
spec 28055 17 28572
mp 3849 28573 5557
= 1 3745
spec 21368 142 21369
refl 1825
law 28577
subst 28575 1825 14066 28576 28578
mp 27944 28574 28579
mp 3886 28580 5557
mp 738 28581 5557
mp 702 28582 5557
* 5 3208
* 3208 142
= 1 28585
* 3208 1
* 17 821
= 28587 28588
spec 24855 17 24856
spec 28589 127 28590
refl 27943
law 28592
subst 28586 27943 28584 28591 28593
= 27941 4537
refl 27940
law 28596
subst 28595 69 18920 18926 28597
subst 27942 27943 28584 28591 28598
subst 27942 28584 27943 28594 28599
subst 27942 27943 1 28583 28600
= 1 27941
subst 28602 27940 28584 28599 28597
* 3208 5
* 23810 17
= 28605 1
* 17 5127
* 127 3203
= 28608 1
* 127 70
= 2519 28610
* 2986 1
* 142 59
= 28612 28613
all 28614
spec 86 17 5557
spec 28615 5 28616
spec 28611 127 28617
subst 28602 27940 28607 28618 28597
subst 28609 27940 27943 28598 28619
subst 28609 27943 28584 28591 28620
* 17 163
* 127 161
= 28623 821
refl 28622
law 28625
subst 28624 163 5127 18347 28626
* 23810 1
* 127 2306
= 28628 28629
spec 28615 127 28616
spec 28630 5 28631
subst 28606 28622 28607 28627 28632
subst 28606 28607 28584 28621 28633
= 27938 2639
refl 3887
law 28636
subst 28635 875 3208 25199 28637
subst 27939 28604 28584 28634 28638
subst 27939 28584 27940 28603 28639
subst 27939 27940 1 28601 28640
intro 28641
intro 28642
intro 28643
intro 28644
gen 28645
gen 28646
gen 28647
gen 28648
gen 28649
gen 28650
mp 3898 27937 28651
intro 28652
imp 2797 2351
imp 28654 89
imp 28655 89
all 28656
imp 28657 89
imp 2361 2809
imp 2763 28659
imp 28660 89
imp 28658 28661
imp 28662 89
imp 28663 89
imp 2349 28664
imp 28665 89
imp 28666 89
imp 2782 28667
imp 28668 89
imp 28669 89
all 28670
imp 28671 89
imp 28672 2869
imp 5484 28673
imp 2573 727
imp 28675 89
imp 28676 89
imp 394 28677
imp 28678 89
imp 28679 89
all 28680
imp 28681 89
imp 28682 89
all 28683
imp 28684 89
imp 27025 3725
imp 28685 28686
all 28687
imp 5534 2336
imp 18101 28689
all 28690
all 28691
imp 2532 28692
spec 3718 127 5557
spec 28693 17 28694
mp 2304 5557 5557
intro 28696
intro 28697
mp 3730 5557 28698
intro 28699
dne 28700
mp 2304 28695 28701
spec 28688 5 28702
spec 28674 1 28703
mp 2416 28704 5557
imp 4199 28672
imp 28706 4864
imp 28707 89
imp 28708 28672
imp 4199 28709
imp 583 2799
imp 28711 89
imp 28712 89
all 28713
imp 28714 89
imp 2764 2366
imp 2360 28716
imp 28717 89
imp 28715 28718
imp 28719 89
imp 28720 89
imp 2783 28721
imp 28722 89
imp 28723 89
imp 2347 28724
imp 28725 89
imp 28726 89
all 28727
imp 28728 89
imp 2342 28729
imp 28730 2384
imp 28731 89
imp 28732 28729
imp 2342 28733
all 28734
spec 3723 5 5557
spec 28735 127 28736
spec 28710 1 28737
mp 3731 28738 5557
mp 3737 28739 5557
mp 3712 28705 28740
intro 28741
intro 28742
gen 28743
gen 28744
intro 28745
gen 28746
gen 28747
mp 3744 28653 28748
intro 28749
intro 26363
intro 28751
gen 28752
gen 28753
gen 28754
mp 3724 28750 28755
intro 28756
= 52 17
imp 28758 89
imp 3956 28759
imp 28760 89
imp 28761 89
all 28762
imp 28763 89
= 2306 51
imp 28765 89
all 28766
imp 28767 89
imp 28768 89
imp 3485 28769
imp 2304 28770
imp 28771 89
imp 28764 28772
imp 28773 89
imp 28774 89
imp 3945 28775
imp 28776 89
imp 28777 89
imp 3944 28778
imp 28779 89
imp 2262 2348
imp 2597 2295
imp 28782 89
imp 28783 89
all 28784
imp 28785 89
imp 28786 3701
imp 28787 89
imp 28788 89
imp 28781 28789
imp 28790 89
imp 28791 89
imp 4104 28792
imp 28793 89
imp 3560 3725
all 28795
imp 28794 28796
imp 5505 3510
imp 28798 89
imp 28799 89
all 28800
imp 28801 89
imp 3305 5520
imp 5514 28803
imp 28804 89
imp 28802 28805
imp 28806 89
imp 28807 89
imp 4655 28808
imp 28809 89
imp 28810 89
imp 5491 28811
imp 28812 89
imp 28813 89
all 28814
imp 28815 89
imp 28816 2336
all 28817
imp 28669 28818
all 28819
imp 26630 2336
all 28821
imp 27022 28822
all 28823
all 28824
spec 2838 127 5557
spec 28825 5 28826
spec 28820 17 28827
spec 28797 51 28828
imp 206 2348
imp 2597 3666
imp 28831 89
imp 28832 89
all 28833
imp 28834 89
= 2565 51
imp 28836 89
all 28837
imp 28838 89
imp 28839 89
imp 207 28840
imp 2532 28841
imp 28842 89
imp 28835 28843
imp 28844 89
imp 28845 89
imp 28830 28846
imp 28847 89
imp 28848 89
imp 4104 28849
imp 28850 89
imp 3956 28851
imp 2532 28852
imp 2797 3666
imp 28854 89
imp 28855 89
all 28856
imp 28857 89
= 2765 51
imp 28859 89
all 28860
imp 28861 89
imp 28862 89
imp 207 28863
imp 2763 28864
imp 28865 89
imp 28858 28866
imp 28867 89
imp 28868 89
imp 3664 28869
imp 28870 89
imp 28871 89
imp 2782 28872
imp 28873 89
imp 4534 28874
imp 2763 28875
all 28876
spec 3691 127 5557
spec 28877 17 28878
spec 28853 5 28879
mp 2304 28880 5557
mp 2416 28881 5557
mp 28780 28829 28882
spec 28673 1 28883
mp 3712 28884 5557
intro 28885
intro 28886
gen 28887
gen 28888
intro 28889
gen 28890
gen 28891
mp 3719 28757 28892
intro 28893
imp 1066 4881
imp 2304 28895
spec 24598 17 24599
spec 28896 51 28897
mp 2360 28898 5557
mp 2346 28899 5557
mp 24588 24589 28900
intro 28901
dne 28902
intro 28903
mp 2347 5557 28904
imp 583 250
imp 2436 250
all 28907
spec 644 17 5557
spec 5621 17 5626
mp 5619 28910 5628
mp 2360 28911 5557
mp 1000 28909 28912
spec 28908 5 28913
spec 28906 1 28914
mp 640 28915 5557
mp 250 26318 28916
mp 7727 28917 26320
intro 28918
mp 206 28919 5557
intro 28920
dne 28921
intro 28922
mp 3664 5557 28923
imp 53 89
imp 640 28925
imp 28926 89
spec 3669 1 5557
mp 640 5557 5557
spec 53 1 5557
mp 53 28929 28930
intro 28931
mp 28927 28928 28932
intro 28933
mp 3671 5557 28934
= 17 51
= 51 17
= 51 1
imp 28938 89
imp 4881 28939
spec 204 51 5557
spec 28940 17 28941
mp 2360 28942 5557
subst 2869 17 51 5557 7168
mp 28937 28943 28944
intro 28945
spec 3662 17 5557
mp 3675 28947 5557
mp 28936 28946 28948
intro 28949
intro 28950
intro 28951
mp 3678 28935 28952
intro 28953
mp 3681 28924 28954
intro 28955
mp 3684 28905 28956
intro 28957
intro 28958
intro 28959
gen 28960
gen 28961
gen 28962
mp 3692 28894 28963
intro 28964
spec 3660 1 5557
spec 3659 51 28966
mp 3234 28967 5557
spec 97 1 5557
mp 97 28968 28969
intro 28970
gen 28971
mp 3663 28965 28972
intro 28973
imp 847 3095
imp 136 28975
spec 229 5 5557
spec 28976 1 28977
imp 207 136
imp 2365 28979
spec 3650 5 5557
spec 28980 1 28981
mp 2400 28982 5557
mp 207 28983 5557
mp 123 28978 28984
spec 3650 1 5557
spec 3649 5 28986
mp 851 28987 5557
mp 3485 28988 5557
mp 219 28985 28989
mp 119 5557 28990
intro 28991
subst 119 0 5 26850 5557
intro 28993
= 48 17
imp 28995 89
all 28996
imp 28997 89
spec 3656 5 5557
subst 938 1 0 5557 5557
mp 28998 28999 29000
mp 1600 28994 29001
subst 4882 1 5 29002 9063
mp 119 5557 29003
intro 29004
mp 207 28992 29005
intro 29006
dne 29007
mp 119 5557 29008
intro 29009
subst 3095 0 1 26320 5557
intro 29011
spec 3656 1 5557
subst 851 5 0 5557 5557
mp 3655 29013 29014
mp 206 29012 29015
mp 119 5557 29016
intro 29017
mp 3485 29010 29018
intro 29019
dne 29020
intro 29021
intro 29022
gen 29023
gen 29024
mp 3661 28974 29025
intro 29026
spec 49 1 5557
* 0 5
= 1 29029
refl 48
law 29031
subst 29030 48 5 5557 29032
subst 3095 48 0 29028 29033
mp 1600 5557 29034
intro 29035
gen 29036
mp 3654 5557 29037
intro 29038
dne 29039
intro 29040
gen 29041
mp 3657 29027 29042
intro 29043
all 4984
imp 29045 89
= 128 163
imp 29047 89
all 29048
imp 29049 89
= 143 161
imp 29051 89
all 29052
imp 29053 89
imp 18721 1066
imp 29054 29055
= 2618 17
imp 29057 89
all 29058
imp 29059 89
imp 123 9344
imp 29060 29061
all 29062
spec 140 17 5557
spec 29063 70 29064
spec 29056 5 29065
= 143 2986
imp 29067 89
all 29068
imp 29069 89
imp 250 29070
spec 842 17 5557
spec 29071 1 29072
spec 24636 1 24637
spec 112 1 5557
mp 112 29074 29075
subst 206 0 1 5557 24642
mp 206 5557 29077
intro 29078
mp 7728 29076 29079
mp 250 29073 29080
mp 29050 29066 29081
= 163 1
imp 29083 18721
spec 125 70 5557
spec 29084 5 29085
mp 2397 29086 5557
mp 29046 29082 29087
intro 29088
= 163 821
refl 70
law 29091
subst 29090 1 0 5557 29092
subst 29083 20533 0 20535 29093
= 1 163
subst 29095 70 5 5557 29092
subst 3095 70 0 29094 29096
mp 1600 5557 29097
intro 29098
mp 207 29089 29099
mp 132 5557 29100
intro 29101
gen 29102
mp 2399 5557 29103
intro 29104
dne 29105
intro 29106
intro 29107
gen 29108
gen 29109
mp 3651 29044 29110
intro 29111
imp 1904 89
imp 17253 89
= 8 262
imp 29115 89
all 29116
imp 29117 89
imp 29114 29118
spec 1502 127 5557
spec 29119 17 29120
mp 29113 29121 5557
* 260 17
* 5 283
= 29123 29124
* 17 260
= 8601 29126
* 127 263
= 8602 29128
* 711 262
* 142 480
= 29130 29131
= 69 208
imp 29133 89
all 29134
spec 213 59 5557
= 0 59
spec 7729 59 7730
spec 24620 1 24621
mp 599 29139 26848
imp 4103 250
spec 1865 127 5557
spec 29141 1 29142
mp 772 29143 5557
mp 250 29140 29144
mp 603 29138 29145
= 1 69
refl 59
law 29148
subst 29147 59 0 5557 29149
mp 29137 29146 29150
intro 29151
mp 100 29136 29152
* 675 399
* 262 711
= 29154 29155
* 29154 208
* 29155 208
= 29157 29158
* 1229 485
* 29160 208
* 399 675
* 29162 208
= 29161 29163
= 29160 29162
imp 29164 29165
* 1650 537
* 29167 208
= 29168 236
= 29167 5
imp 29169 29170
all 29171
spec 244 29154 5557
spec 29172 29155 29173
spec 29166 1 29174
* 29160 1
* 29162 1
= 29176 29177
* 29160 875
= 29179 1
* 69 399
* 675 29181
* 29155 69
* 875 485
* 1229 29184
= 29185 1
= 26468 1
* 26437 5
* 29188 262
* 26440 17
* 29190 399
= 29191 1
* 5 3198
* 17 23865
* 5 29194
+ 29193 29195
* 29162 875
= 1 29197
= 29197 1
+ 262 23865
* 29200 18920
+ 399 23890
* 29202 3208
= 29203 1
* 262 18920
* 23865 18920
+ 29205 29206
* 399 3208
* 23890 3208
+ 29208 29209
= 29210 1
+ 29193 29206
* 17 23603
+ 29213 29209
+ 29213 1
= 29214 29215
= 29209 1
* 5 16668
* 262 29218
* 17 18141
* 399 29220
= 29221 1
* 262 16668
* 5 29223
* 399 18141
* 17 29225
= 29226 70
= 29225 1
* 3198 485
* 23603 1
* 127 2765
= 29230 29231
spec 28615 262 28616
spec 29232 485 29233
* 17917 485
* 399 127
* 29236 537
= 29237 24297
= 2765 16539
spec 66 262 5557
spec 29239 17 29240
refl 29235
law 29242
subst 29238 17917 3198 29241 29243
= 1 29237
* 29236 1
* 399 821
= 29246 29247
* 5183 1
* 485 59
= 29249 29250
all 29251
spec 86 262 5557
spec 29252 17 29253
spec 29248 485 29254
subst 29245 29235 29223 29255 29243
subst 29228 29235 29229 29244 29256
subst 29228 29229 29194 29234 29257
refl 29224
law 29259
subst 29227 29223 29194 29258 29260
* 2182 16668
* 16652 1
* 17 2765
= 29263 29264
spec 24855 262 24856
spec 29265 16668 29266
* 2954 16668
* 16899 18141
* 1 18141
= 29269 29270
spec 29239 5 29240
refl 29268
law 29273
subst 29271 2954 2182 29272 29274
= 1 29269
* 16899 1
* 399 70
= 29277 29278
spec 29252 5 29253
spec 29279 16668 29280
subst 29276 29268 29219 29281 29274
subst 29222 29268 29262 29275 29282
subst 29222 29262 29224 29267 29283
subst 29222 29224 29195 29261 29284
* 485 18920
* 262 29286
* 537 3208
* 399 29288
= 29289 2765
= 29288 1
* 5 5169
* 17 9283
= 29293 70
= 5515 24297
spec 66 485 5557
spec 29295 17 29296
refl 29292
law 29298
subst 29294 5169 16668 29297 29299
* 486 17
* 17 537
* 29302 1
* 17 5515
= 29303 29304
spec 24855 485 24856
spec 29305 17 29306
* 5183 17
* 6020 127
= 29309 584
spec 29295 5 29296
refl 29308
law 29312
subst 29310 5183 486 29311 29313
= 1 29309
* 6020 1
* 537 70
= 29316 29317
* 17597 1
* 703 59
= 29319 29320
all 29321
spec 86 485 5557
spec 29322 5 29323
spec 29318 17 29324
subst 29315 29308 29286 29325 29313
subst 29291 29308 29301 29314 29326
subst 29291 29301 29292 29307 29327
subst 29291 29292 29218 29300 29328
refl 29287
law 29330
subst 29290 29286 29218 29329 29331
* 23890 1
* 399 5515
= 29333 29334
spec 29252 485 29253
spec 29335 18920 29336
subst 29217 29287 29219 29332 29337
subst 29217 29219 29195 29285 29338
refl 29212
law 29340
subst 29216 29206 29195 29339 29341
+ 1 29209
= 29210 29343
= 29208 1
* 5 17917
* 17 29236
= 29347 70
refl 29346
law 29349
subst 29348 17917 3198 29241 29350
* 2182 17
spec 29265 17 29266
* 2954 17
* 16899 127
= 29355 584
refl 29354
law 29357
subst 29356 2954 2182 29272 29358
= 1 29355
spec 29279 17 29280
subst 29360 29354 29205 29361 29358
subst 29345 29354 29352 29359 29362
subst 29345 29352 29346 29353 29363
subst 29345 29346 29193 29351 29364
refl 29207
law 29366
subst 29344 29205 29193 29365 29367
subst 29211 29212 29196 29342 29368
* 29202 1
+ 2765 29333
= 29370 29371
* 13951 1
+ 3350 59
= 29373 29374
all 29375
spec 80 262 5557
spec 29376 23865 29377
spec 29372 18920 29378
subst 29204 29207 29196 29369 29379
* 29200 69
* 29202 875
= 29382 29370
refl 29381
law 29384
subst 29383 69 18920 18926 29385
* 1 875
= 29197 29387
= 29162 1
* 262 23154
+ 51 537
* 399 29391
= 29392 1
* 262 51
+ 29394 23865
+ 16603 23890
+ 1 23890
= 29396 29397
spec 53 262 5557
refl 29395
law 29400
subst 29398 29394 262 29399 29401
= 16600 16604
* 485 8
+ 5183 3350
= 29404 29405
all 29406
spec 74 262 5557
spec 29407 51 29408
spec 29403 485 29409
subst 29393 29395 29200 29402 29410
= 29162 2765
= 675 1
+ 1 537
= 5486 29414
spec 15 485 5557
spec 29415 51 29416
+ 537 51
= 1 29418
= 29418 1
+ 537 0
s 29421
= 29422 208
add0 485
law 29424
refl 23261
law 29426
subst 29423 13910 485 29425 29427
addS 485 0
law 29429
subst 29420 23261 711 29428 29430
refl 23258
law 29432
subst 29419 23258 711 29431 29433
subst 29413 23258 23154 29417 29434
refl 29155
law 29436
subst 29412 711 23154 29435 29437
subst 29389 29390 29200 29411 29438
refl 29183
law 29440
subst 29388 29155 29200 29439 29441
subst 29199 29381 29201 29386 29442
subst 29199 29201 29196 29380 29443
subst 29198 29183 29196 29444 29441
+ 18920 29218
* 29446 262
+ 3208 29220
* 29448 399
= 29449 1
* 18920 262
* 29218 262
+ 29451 29452
* 3208 399
* 29220 399
+ 29454 29455
= 29456 1
+ 29193 29452
+ 29213 29455
= 29459 29215
= 29455 1
* 16668 262
* 5 29462
* 18141 399
* 17 29464
= 29465 70
= 29464 1
* 17 18451
* 127 20267
= 29469 821
spec 29295 262 29296
refl 29468
law 29472
subst 29470 18451 23865 29471 29473
* 18141 1
* 127 5515
= 29475 29476
spec 28615 485 28616
spec 29477 262 29478
subst 29467 29468 29194 29474 29479
refl 29463
law 29481
subst 29466 29462 29194 29480 29482
* 29220 1
* 17 29475
= 29484 29485
spec 24855 16668 24856
spec 29486 262 29487
subst 29461 29463 29195 29483 29488
refl 29458
law 29490
subst 29460 29452 29195 29489 29491
+ 1 29455
= 29456 29493
spec 28589 262 28590
refl 29453
law 29496
subst 29494 29451 29193 29495 29497
subst 29457 29458 29196 29492 29498
* 29448 1
+ 28587 29484
= 29500 29501
+ 23810 5
* 29503 1
+ 28628 59
= 29504 29505
all 29506
spec 80 18920 5557
spec 29507 29218 29508
spec 29502 262 29509
subst 29450 29453 29196 29499 29510
= 29191 16539
= 29190 1
+ 17 16668
* 29514 5
+ 127 18141
* 29516 17
= 29517 1
* 16668 5
+ 69 29519
* 18141 17
+ 875 29521
= 29522 1
+ 18920 29519
+ 3208 29521
= 29525 18932
= 29521 1
* 17 486
* 127 29302
= 29529 1
* 18920 485
spec 28589 485 28590
* 69 485
* 875 537
= 29534 24297
refl 29533
law 29536
subst 29535 69 18920 18926 29537
= 1 29534
spec 28611 485 28617
subst 29539 29533 29528 29540 29537
subst 29530 29533 29531 29538 29541
subst 29530 29531 29218 29532 29542
* 17 5183
* 127 6020
= 29545 821
refl 29544
law 29547
subst 29546 5183 486 29311 29548
spec 29477 5 29478
subst 29527 29544 29528 29549 29550
subst 29527 29528 29218 29543 29551
refl 29524
law 29553
subst 29526 29519 29218 29552 29554
+ 1 29521
= 29522 29556
refl 29520
law 29558
subst 29557 69 18920 18926 29559
subst 29523 29524 29446 29555 29560
* 29516 1
+ 821 29475
= 29562 29563
* 18995 1
+ 2306 59
= 29565 29566
all 29567
spec 80 17 5557
spec 29568 16668 29569
spec 29564 5 29570
subst 29518 29520 29446 29561 29571
= 29190 2639
= 26440 1
* 23154 17
* 29391 127
= 29576 1
+ 27902 5169
* 51 127
+ 29579 9283
= 29580 1
+ 17 5169
+ 127 9283
= 29583 128
refl 29582
law 29585
subst 29584 5169 16668 29297 29586
+ 1 9283
= 29580 29588
refl 29578
law 29590
subst 29589 27902 17 27910 29591
subst 29581 29582 29514 29587 29592
* 29391 1
+ 55 5515
= 29594 29595
spec 16564 485 16565
spec 29596 17 29597
subst 29577 29578 29514 29593 29598
= 26440 584
refl 26437
law 29601
subst 29600 711 23154 29435 29602
subst 29574 29575 29514 29599 29603
refl 29188
law 29605
subst 29573 26437 29514 29604 29606
subst 29513 29515 29446 29572 29607
refl 29189
law 29609
subst 29512 29188 29446 29608 29610
subst 29192 29447 29196 29511 29611
subst 29192 29196 29183 29445 29612
= 1 29191
s 26563
+ 29615 1
= 29616 1728
imp 29617 89
all 29618
imp 29619 89
+ 1733 26563
= 17 29621
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
imp 29620 29626
imp 29627 89
imp 29628 89
imp 1725 29629
imp 29630 89
imp 29631 89
imp 394 29632
imp 29633 89
imp 29634 89
all 29635
imp 29636 89
imp 29637 89
all 29638
imp 29639 89
s 26640
+ 29641 1
= 29642 1799
imp 29643 89
all 29644
imp 29645 89
+ 1804 26640
= 17 29647
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
imp 29646 29652
imp 29653 89
imp 29654 89
imp 1796 29655
imp 29656 89
imp 29657 89
imp 394 29658
imp 29659 89
imp 29660 89
all 29661
imp 29662 89
imp 29663 89
all 29664
imp 29665 89
+ 711 142
= 29667 675
= 8906 675
imp 29669 89
all 29670
imp 29671 89
imp 29672 3304
= 6578 1229
imp 29674 89
all 29675
imp 29676 89
+ 1615 127
= 29678 1343
= 261 8827
imp 29680 89
all 29681
imp 29682 89
+ 8832 142
= 17 29684
imp 29685 89
all 29686
imp 29687 89
imp 29688 89
imp 29683 29689
imp 29690 89
imp 29691 89
imp 8824 29692
imp 29693 89
imp 29694 89
imp 394 29695
imp 29696 89
imp 29697 89
all 29698
imp 29699 89
imp 29700 89
all 29701
imp 29702 89
imp 29703 28108
imp 29704 89
imp 29705 89
imp 8951 29706
imp 29707 89
imp 29708 89
imp 29679 29709
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
imp 29714 89
all 29715
imp 29716 89
imp 29717 89
all 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
imp 29677 29723
imp 29724 89
imp 29673 29725
imp 29726 89
+ 1726 1
= 29728 1229
imp 29729 89
all 29730
imp 29731 89
imp 29732 5149
= 5231 1650
imp 29734 89
all 29735
imp 29736 89
+ 1343 127
= 29738 1306
= 184 8447
imp 29740 89
all 29741
imp 29742 89
imp 29743 670
all 29744
all 29745
s 6236
* 29747 5
s 29748
= 674 29749
imp 29750 89
all 29751
imp 29752 89
* 1 29749
+ 29754 262
= 17 29755
imp 29756 89
all 29757
imp 29758 89
imp 29759 89
imp 29753 29760
imp 29761 89
imp 29762 89
imp 29746 29763
imp 29764 89
imp 29765 89
imp 394 29766
imp 29767 89
imp 29768 89
all 29769
imp 29770 89
imp 29771 89
all 29772
imp 29773 89
= 261 8926
imp 29775 89
all 29776
imp 29777 89
+ 8931 142
= 17 29779
imp 29780 89
all 29781
imp 29782 89
imp 29783 89
imp 29778 29784
imp 29785 89
imp 29786 89
imp 8923 29787
imp 29788 89
imp 29789 89
imp 394 29790
imp 29791 89
imp 29792 89
all 29793
imp 29794 89
imp 29795 89
all 29796
imp 29797 89
imp 29798 28253
imp 29799 89
imp 29800 89
imp 29774 29801
imp 29802 89
imp 29803 89
imp 29739 29804
imp 29805 89
imp 29806 89
all 29807
imp 29808 89
imp 29809 89
all 29810
imp 29811 89
imp 29812 89
all 29813
imp 29814 89
imp 29815 89
all 29816
imp 29817 89
imp 29737 29818
imp 29819 89
imp 29733 29820
imp 29821 89
+ 675 262
= 29823 1229
* 1343 485
s 29825
+ 29826 1
= 29827 8632
imp 29828 89
all 29829
imp 29830 89
+ 8637 29825
= 17 29832
imp 29833 89
all 29834
imp 29835 89
imp 29836 89
imp 29831 29837
imp 29838 89
imp 29839 89
imp 8629 29840
imp 29841 89
imp 29842 89
imp 394 29843
imp 29844 89
imp 29845 89
all 29846
imp 29847 89
imp 29848 89
all 29849
imp 29850 89
* 26440 1
* 29852 399
= 29853 26468
imp 4192 29854
imp 29666 29855
imp 29851 29856
imp 29824 29857
imp 29822 29858
+ 1797 1
= 29860 1650
imp 29861 89
all 29862
imp 29863 89
imp 29864 7458
= 8321 1615
imp 29866 89
all 29867
imp 29868 89
+ 1306 127
= 29870 6075
= 184 10093
imp 29872 89
all 29873
imp 29874 89
imp 29875 670
all 29876
all 29877
s 6865
* 29879 5
s 29880
= 674 29881
imp 29882 89
all 29883
imp 29884 89
* 1 29881
+ 29886 262
= 17 29887
imp 29888 89
all 29889
imp 29890 89
imp 29891 89
imp 29885 29892
imp 29893 89
imp 29894 89
imp 29878 29895
imp 29896 89
imp 29897 89
imp 394 29898
imp 29899 89
imp 29900 89
all 29901
imp 29902 89
imp 29903 89
all 29904
imp 29905 89
= 261 29749
imp 29907 89
all 29908
imp 29909 89
+ 29754 142
= 17 29911
imp 29912 89
all 29913
imp 29914 89
imp 29915 89
imp 29910 29916
imp 29917 89
imp 29918 89
imp 29746 29919
imp 29920 89
imp 29921 89
imp 394 29922
imp 29923 89
imp 29924 89
all 29925
imp 29926 89
imp 29927 89
all 29928
imp 29929 89
imp 29930 28377
imp 29931 89
imp 29932 89
imp 29906 29933
imp 29934 89
imp 29935 89
imp 29871 29936
imp 29937 89
imp 29938 89
all 29939
imp 29940 89
imp 29941 89
all 29942
imp 29943 89
imp 29944 89
all 29945
imp 29946 89
imp 29947 89
all 29948
imp 29949 89
imp 29869 29950
imp 29951 89
imp 29865 29952
imp 29953 89
+ 1229 399
= 29955 1650
* 1306 537
s 29957
+ 29958 1
= 29959 8728
imp 29960 89
all 29961
imp 29962 89
+ 8733 29957
= 17 29964
imp 29965 89
all 29966
imp 29967 89
imp 29968 89
imp 29963 29969
imp 29970 89
imp 29971 89
imp 8725 29972
imp 29973 89
imp 29974 89
imp 394 29975
imp 29976 89
imp 29977 89
all 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
= 3820 26563
imp 5280 29984
imp 8777 29985
imp 29983 29986
imp 29956 29987
imp 29954 29988
all 29989
+ 8630 1
= 29991 1615
imp 29992 89
all 29993
imp 29994 89
imp 29995 7907
= 8421 1343
imp 29997 89
all 29998
imp 29999 89
+ 6075 127
= 30001 6111
imp 15752 670
all 30003
all 30004
= 674 15758
imp 30006 89
all 30007
imp 30008 89
+ 15763 262
= 17 30010
imp 30011 89
all 30012
imp 30013 89
imp 30014 89
imp 30009 30015
imp 30016 89
imp 30017 89
imp 30005 30018
imp 30019 89
imp 30020 89
imp 394 30021
imp 30022 89
imp 30023 89
all 30024
imp 30025 89
imp 30026 89
all 30027
imp 30028 89
= 261 29881
imp 30030 89
all 30031
imp 30032 89
+ 29886 142
= 17 30034
imp 30035 89
all 30036
imp 30037 89
imp 30038 89
imp 30033 30039
imp 30040 89
imp 30041 89
imp 29878 30042
imp 30043 89
imp 30044 89
imp 394 30045
imp 30046 89
imp 30047 89
all 30048
imp 30049 89
imp 30050 89
all 30051
imp 30052 89
imp 30053 8392
imp 30054 89
imp 30055 89
imp 30029 30056
imp 30057 89
imp 30058 89
imp 30002 30059
imp 30060 89
imp 30061 89
all 30062
imp 30063 89
imp 30064 89
all 30065
imp 30066 89
imp 30067 89
all 30068
imp 30069 89
imp 30070 89
all 30071
imp 30072 89
imp 30000 30073
imp 30074 89
imp 29996 30075
imp 30076 89
+ 1650 485
= 30078 1615
imp 14647 1372
imp 8876 30080
imp 8852 30081
imp 30079 30082
imp 30077 30083
all 30084
all 30085
+ 8726 1
= 30087 1343
imp 30088 89
all 30089
imp 30090 89
imp 30091 5791
= 6074 1306
imp 30093 89
all 30094
imp 30095 89
+ 6111 127
= 30097 6236
imp 15787 670
all 30099
all 30100
= 674 15793
imp 30102 89
all 30103
imp 30104 89
+ 15798 262
= 17 30106
imp 30107 89
all 30108
imp 30109 89
imp 30110 89
imp 30105 30111
imp 30112 89
imp 30113 89
imp 30101 30114
imp 30115 89
imp 30116 89
imp 394 30117
imp 30118 89
imp 30119 89
all 30120
imp 30121 89
imp 30122 89
all 30123
imp 30124 89
= 261 15758
imp 30126 89
all 30127
imp 30128 89
+ 15763 142
= 17 30130
imp 30131 89
all 30132
imp 30133 89
imp 30134 89
imp 30129 30135
imp 30136 89
imp 30137 89
imp 30005 30138
imp 30139 89
imp 30140 89
imp 394 30141
imp 30142 89
imp 30143 89
all 30144
imp 30145 89
imp 30146 89
all 30147
imp 30148 89
imp 30149 8994
imp 30150 89
imp 30151 89
imp 30125 30152
imp 30153 89
imp 30154 89
imp 30098 30155
imp 30156 89
imp 30157 89
all 30158
imp 30159 89
imp 30160 89
all 30161
imp 30162 89
imp 30163 89
all 30164
imp 30165 89
imp 30166 89
all 30167
imp 30168 89
imp 30096 30169
imp 30170 89
imp 30092 30171
imp 30172 89
imp 772 28104
imp 29703 30174
imp 8951 30175
imp 29679 30176
imp 30173 30177
all 30178
all 30179
all 30180
+ 8825 1
= 30182 1306
imp 30183 89
all 30184
imp 30185 89
imp 30186 1288
= 6110 6075
imp 30188 89
all 30189
imp 30190 89
+ 6236 127
= 30192 6865
imp 15837 670
all 30194
all 30195
= 674 15843
imp 30197 89
all 30198
imp 30199 89
+ 15848 262
= 17 30201
imp 30202 89
all 30203
imp 30204 89
imp 30205 89
imp 30200 30206
imp 30207 89
imp 30208 89
imp 30196 30209
imp 30210 89
imp 30211 89
imp 394 30212
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
imp 30217 89
all 30218
imp 30219 89
= 261 15793
imp 30221 89
all 30222
imp 30223 89
+ 15798 142
= 17 30225
imp 30226 89
all 30227
imp 30228 89
imp 30229 89
imp 30224 30230
imp 30231 89
imp 30232 89
imp 30101 30233
imp 30234 89
imp 30235 89
imp 394 30236
imp 30237 89
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
all 30242
imp 30243 89
imp 30244 1376
imp 30245 89
imp 30246 89
imp 30220 30247
imp 30248 89
imp 30249 89
imp 30193 30250
imp 30251 89
imp 30252 89
all 30253
imp 30254 89
imp 30255 89
all 30256
imp 30257 89
imp 30258 89
all 30259
imp 30260 89
imp 30261 89
all 30262
imp 30263 89
imp 30191 30264
imp 30265 89
imp 30187 30266
imp 30267 89
imp 29798 1582
imp 29774 30269
imp 29739 30270
imp 30268 30271
all 30272
all 30273
all 30274
all 30275
+ 8924 1
= 30277 399
imp 30278 89
all 30279
imp 30280 89
imp 30281 1288
= 1290 6111
imp 30283 89
all 30284
imp 30285 89
= 1295 8447
= 184 12990
imp 30288 89
all 30289
imp 30290 89
imp 30291 670
all 30292
all 30293
s 11439
* 30295 5
s 30296
= 674 30297
imp 30298 89
all 30299
imp 30300 89
* 1 30297
+ 30302 262
= 17 30303
imp 30304 89
all 30305
imp 30306 89
imp 30307 89
imp 30301 30308
imp 30309 89
imp 30310 89
imp 30294 30311
imp 30312 89
imp 30313 89
imp 394 30314
imp 30315 89
imp 30316 89
all 30317
imp 30318 89
imp 30319 89
all 30320
imp 30321 89
imp 30322 1379
imp 30323 89
imp 30324 89
imp 30287 30325
imp 30326 89
imp 30327 89
all 30328
imp 30329 89
imp 30330 89
all 30331
imp 30332 89
imp 30333 89
all 30334
imp 30335 89
imp 30336 89
all 30337
imp 30338 89
imp 30286 30339
imp 30340 89
imp 30282 30341
imp 30342 89
= 1219 6075
imp 29906 1583
imp 30344 30345
imp 30343 30346
all 30347
all 30348
all 30349
all 30350
all 30351
spec 1592 675 5557
spec 30352 711 30353
spec 30276 262 30354
spec 30181 142 30355
spec 30086 26440 30356
spec 29990 26437 30357
spec 29859 5 30358
mp 29727 30359 5557
= 29823 1
+ 485 142
s 30362
= 24308 208
refl 30363
law 30365
subst 30364 30362 537 5557 30366
+ 142 485
+ 51 30368
= 1 24308
= 24308 1
+ 30368 51
+ 23925 51
= 30373 1
+ 142 23154
spec 17039 485 17040
+ 142 23258
+ 262 29418
= 30378 2618
refl 30377
law 30380
subst 30379 23258 23154 29417 30381
+ 23925 1
+ 262 5486
= 30383 30384
spec 26122 485 26123
spec 30385 51 30386
subst 30374 30377 30375 30382 30387
subst 30374 30375 30369 30376 30388
s 30368
= 1 30373
+ 30368 0
s 30392
+ 23925 0
s 30394
= 30395 208
add0 30368
law 30397
refl 30393
law 30399
subst 30396 30392 30368 30398 30400
addS 30368 0
law 30402
subst 30374 30393 30390 30401 30403
refl 30372
law 30405
subst 30391 30372 30390 30404 30406
spec 29415 142 29416
subst 30364 30362 30368 30408 30366
subst 30371 30390 30372 30407 30409
subst 30371 30372 30369 30389 30410
subst 30370 30363 30369 30411 30366
+ 23154 142
+ 29391 262
= 30414 1
+ 51 30362
+ 51 24307
= 30417 246
refl 30416
law 30419
subst 30418 30362 30368 30408 30420
+ 29391 1
+ 51 5486
= 30422 30423
spec 16818 485 16819
spec 30424 142 30425
subst 30415 30416 30369 30421 30426
= 29823 14197
refl 29667
law 30429
subst 30428 711 23154 29435 30430
subst 30361 30413 30369 30427 30431
subst 30361 30369 30363 30412 30432
subst 30361 30363 675 30367 30433
mp 29668 30360 30434
= 5559 1617
imp 30436 89
all 30437
imp 30438 89
+ 1622 399
= 17 30440
imp 30441 89
all 30442
imp 30443 89
imp 30444 89
imp 30439 30445
imp 30446 89
imp 30447 89
imp 1614 30448
imp 30449 89
imp 30450 89
imp 394 30451
imp 30452 89
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
all 30457
imp 30458 89
* 1343 127
s 30460
+ 30461 1
= 30462 8632
imp 30463 89
all 30464
imp 30465 89
+ 8637 30460
= 17 30467
imp 30468 89
all 30469
imp 30470 89
imp 30471 89
imp 30466 30472
imp 30473 89
imp 30474 89
imp 8629 30475
imp 30476 89
imp 30477 89
imp 394 30478
imp 30479 89
imp 30480 89
all 30481
imp 30482 89
imp 30483 89
all 30484
imp 30485 89
imp 12008 30486
spec 1213 537 5557
spec 30487 127 30488
mp 30459 30489 5557
mp 29666 30435 30490
* 1615 127
s 30492
+ 30493 1
= 30494 1799
imp 30495 89
all 30496
imp 30497 89
+ 1804 30492
= 17 30499
imp 30500 89
all 30501
imp 30502 89
imp 30503 89
imp 30498 30504
imp 30505 89
imp 30506 89
imp 1796 30507
imp 30508 89
imp 30509 89
imp 394 30510
imp 30511 89
imp 30512 89
all 30513
imp 30514 89
imp 30515 89
all 30516
imp 30517 89
imp 10262 30518
spec 1213 485 5557
spec 30519 17 30520
mp 1935 30521 5557
mp 29640 30491 30522
mp 738 30523 5557
subst 29614 29189 26440 30524 29610
subst 29187 29189 29183 29613 30525
* 1229 1
= 29185 30527
= 30362 537
= 5231 537
imp 30530 89
all 30531
imp 30532 89
imp 30533 5149
= 5486 703
imp 30535 89
all 30536
imp 30537 89
= 28186 1342
imp 6710 28256
imp 30540 89
imp 30541 89
imp 30539 30542
imp 30543 89
imp 30544 89
all 30545
imp 30546 89
imp 30547 89
all 30548
imp 30549 89
imp 30550 89
all 30551
imp 30552 89
imp 30553 89
all 30554
imp 30555 89
imp 30538 30556
imp 30557 89
imp 30534 30558
imp 30559 89
= 8321 703
imp 30561 89
all 30562
imp 30563 89
imp 30564 7458
= 9286 650
imp 30566 89
all 30567
imp 30568 89
= 28334 1305
imp 8359 28380
imp 30571 89
imp 30572 89
imp 30570 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
imp 30578 89
all 30579
imp 30580 89
imp 30581 89
all 30582
imp 30583 89
imp 30584 89
all 30585
imp 30586 89
imp 30569 30587
imp 30588 89
imp 30565 30589
imp 30590 89
= 24307 703
= 1283 1345
imp 30593 89
all 30594
imp 30595 89
+ 1350 485
= 17 30597
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
imp 30596 30602
imp 30603 89
imp 30604 89
imp 1341 30605
imp 30606 89
imp 30607 89
imp 394 30608
imp 30609 89
imp 30610 89
all 30611
imp 30612 89
imp 30613 89
all 30614
imp 30615 89
* 821 485
= 30617 142
imp 4192 30618
imp 30459 30619
imp 30616 30620
imp 30592 30621
imp 30591 30622
= 8421 650
imp 30624 89
all 30625
imp 30626 89
imp 30627 7907
= 9306 1221
imp 30629 89
all 30630
imp 30631 89
= 28420 1334
imp 11339 8392
imp 30634 89
imp 30635 89
imp 8439 30636
imp 30637 89
imp 30638 89
imp 30633 30639
imp 30640 89
imp 30641 89
all 30642
imp 30643 89
imp 30644 89
all 30645
imp 30646 89
imp 30647 89
all 30648
imp 30649 89
imp 30650 89
all 30651
imp 30652 89
imp 30632 30653
imp 30654 89
imp 30628 30655
imp 30656 89
+ 703 399
= 30658 650
= 1371 262
imp 5280 30660
imp 1370 30661
imp 10706 30662
imp 30659 30663
imp 30657 30664
all 30665
imp 14647 28104
imp 6640 30667
imp 6616 30668
imp 11849 30669
imp 10075 30670
all 30671
all 30672
imp 10083 5864
imp 10120 10924
imp 30675 89
imp 30676 89
imp 10085 30677
imp 30678 89
imp 30679 89
all 30680
imp 30681 89
imp 30682 89
all 30683
imp 30684 89
imp 30685 89
all 30686
imp 30687 89
imp 30688 89
all 30689
imp 30690 89
imp 10079 30691
imp 30692 89
imp 30674 30693
imp 30694 89
imp 772 28249
imp 28247 30696
imp 6710 30697
imp 30539 30698
imp 30695 30699
all 30700
all 30701
all 30702
= 6740 1305
imp 30704 89
all 30705
imp 30706 89
imp 30707 1288
= 5785 1334
imp 30709 89
all 30710
imp 30711 89
imp 11106 1376
imp 30713 89
imp 30714 89
imp 10188 30715
imp 30716 89
imp 30717 89
imp 16054 30718
imp 30719 89
imp 30720 89
all 30721
imp 30722 89
imp 30723 89
all 30724
imp 30725 89
imp 30726 89
all 30727
imp 30728 89
imp 30729 89
all 30730
imp 30731 89
imp 30712 30732
imp 30733 89
imp 30708 30734
imp 30735 89
imp 11184 1582
imp 8359 30737
imp 30570 30738
imp 30736 30739
all 30740
all 30741
all 30742
all 30743
= 11851 399
imp 30745 89
all 30746
imp 30747 89
imp 30748 1288
= 1290 1297
imp 30750 89
all 30751
imp 30752 89
= 1295 5793
= 674 11441
imp 30755 89
all 30756
imp 30757 89
+ 11446 262
= 17 30759
imp 30760 89
all 30761
imp 30762 89
imp 30763 89
imp 30758 30764
imp 30765 89
imp 30766 89
imp 11438 30767
imp 30768 89
imp 30769 89
imp 394 30770
imp 30771 89
imp 30772 89
all 30773
imp 30774 89
imp 30775 89
all 30776
imp 30777 89
imp 30778 1379
imp 30779 89
imp 30780 89
imp 30754 30781
imp 30782 89
imp 30783 89
all 30784
imp 30785 89
imp 30786 89
all 30787
imp 30788 89
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
imp 30753 30795
imp 30796 89
imp 30749 30797
imp 30798 89
= 1219 1334
imp 8439 1583
imp 30800 30801
imp 30799 30802
all 30803
all 30804
all 30805
all 30806
all 30807
spec 1592 537 5557
spec 30808 485 30809
spec 30744 399 30810
spec 30703 142 30811
spec 30673 127 30812
spec 30666 17 30813
spec 30623 5 30814
mp 30560 30815 5557
mp 30529 30816 5557
mp 30459 30817 5557
mp 1935 30818 5557
mp 738 30819 5557
refl 29182
law 30821
subst 30528 29181 127 30820 30822
subst 29186 26440 29183 30526 30823
* 5 16652
* 17 23890
* 5 30826
+ 30825 30827
= 1 29185
* 29391 30825
+ 51 703
* 17 16669
* 30831 30832
= 30833 1
* 51 30825
* 537 30825
+ 30835 30836
* 51 30832
* 703 30832
+ 30838 30839
= 30840 1
+ 30825 30836
+ 30832 30839
+ 30832 1
= 30843 30844
= 30839 1
* 537 16652
* 5 30847
* 703 16669
* 17 30849
= 30850 70
= 30849 1
* 17 20267
* 703 485
* 127 30854
= 30855 821
= 8606 24386
spec 66 537 5557
spec 30857 399 30858
refl 30853
law 30860
subst 30856 20267 23890 30859 30861
* 29302 399
* 127 703
* 30864 1
* 127 8606
= 30865 30866
spec 28615 537 28616
spec 30867 399 30868
* 6020 399
* 8598 485
= 30871 16570
spec 30857 17 30858
refl 30870
law 30874
subst 30872 6020 29302 30873 30875
= 1 30871
* 8598 1
* 703 821
= 30878 30879
* 650 5
* 30881 1
* 650 59
= 30882 30883
all 30884
spec 86 537 5557
spec 30885 17 30886
spec 30880 399 30887
subst 30877 30870 30847 30888 30875
subst 30852 30870 30863 30876 30889
subst 30852 30863 30853 30869 30890
subst 30852 30853 30826 30862 30891
refl 30848
law 30893
subst 30851 30847 30826 30892 30894
* 538 16652
* 17 703
* 30897 1
* 17 8606
= 30898 30899
spec 24855 537 24856
spec 30900 16652 30901
* 16628 16652
* 17584 16669
* 1 16669
= 30904 30905
spec 30857 5 30858
refl 30903
law 30908
subst 30906 16628 538 30907 30909
= 1 30904
* 17584 1
* 703 70
= 30912 30913
spec 30885 5 30886
spec 30914 16652 30915
subst 30911 30903 30836 30916 30909
subst 30846 30903 30896 30910 30917
subst 30846 30896 30848 30902 30918
subst 30846 30848 30827 30895 30919
refl 30842
law 30921
subst 30845 30836 30827 30920 30922
+ 1 30839
= 30840 30924
spec 56 30825 5557
refl 30837
law 30927
subst 30925 30835 30825 30926 30928
subst 30841 30842 30828 30923 30929
* 30831 1
+ 55 8606
= 30931 30932
spec 16564 537 16565
spec 30933 30825 30934
subst 30834 30837 30828 30930 30935
* 29391 29181
* 30831 29184
= 30938 30931
= 29184 1
* 18920 399
spec 28589 399 28590
= 29184 16570
refl 29181
law 30944
subst 30943 69 18920 18926 30945
subst 30940 30941 30825 30942 30946
refl 30937
law 30948
subst 30939 29181 30825 30947 30949
* 1 29184
= 29185 30951
= 1229 1
spec 9394 51 9395
+ 703 51
= 1 30955
= 30955 1
+ 703 0
s 30958
= 30959 208
add0 537
law 30961
refl 29422
law 30963
subst 30960 29421 537 30962 30964
addS 537 0
law 30966
subst 30957 29422 675 30965 30967
refl 29418
law 30969
subst 30956 29418 675 30968 30970
subst 30953 29418 29391 30954 30971
subst 30952 675 29391 30972 30822
subst 29186 30937 30830 30950 30973
subst 29186 30830 30828 30936 30974
subst 30829 29182 30828 30975 30822
* 29202 18920
+ 485 24021
* 30978 3208
= 30979 1
* 399 18920
* 23890 18920
+ 30981 30982
* 485 3208
* 24021 3208
+ 30984 30985
= 30986 1
+ 30825 30982
+ 30832 30985
= 30989 30844
= 30985 1
* 5 29302
* 399 30992
* 17 30864
* 485 30994
= 30995 1
* 399 29302
* 5 30997
* 485 30864
* 17 30999
= 31000 70
= 30999 1
* 16652 537
* 16669 1
* 127 3350
= 31004 31005
spec 28615 399 28616
spec 31006 537 31007
* 16899 537
* 5155 703
= 31010 24386
refl 31009
law 31012
subst 31011 16899 16652 16906 31013
= 1 31010
* 5155 1
* 485 821
= 31016 31017
* 16628 1
* 537 59
= 31019 31020
all 31021
spec 86 399 5557
spec 31022 17 31023
spec 31018 537 31024
subst 31015 31009 30997 31025 31013
subst 31002 31009 31003 31014 31026
subst 31002 31003 30826 31008 31027
refl 30998
law 31029
subst 31001 30997 30826 31028 31030
* 400 29302
* 16668 1
* 17 3350
= 31033 31034
spec 24855 399 24856
spec 31035 29302 31036
* 16898 29302
* 5169 30864
* 1 30864
= 31039 31040
refl 31038
law 31042
subst 31041 16898 400 16912 31043
= 1 31039
* 5169 1
* 485 70
= 31046 31047
spec 31022 5 31023
spec 31048 29302 31049
subst 31045 31038 30993 31050 31043
subst 30996 31038 31032 31044 31051
subst 30996 31032 30998 31037 31052
subst 30996 30998 30827 31031 31053
* 537 18920
* 399 31055
* 703 3208
* 485 31057
= 31058 3350
= 31057 1
* 5 6020
* 17 8598
= 31062 70
refl 31061
law 31064
subst 31063 6020 29302 30873 31065
* 538 17
spec 30900 17 30901
* 16628 17
* 17584 127
= 31070 584
refl 31069
law 31072
subst 31071 16628 538 30907 31073
= 1 31070
spec 30914 17 30915
subst 31075 31069 31055 31076 31073
subst 31060 31069 31067 31074 31077
subst 31060 31067 31061 31068 31078
subst 31060 31061 30992 31066 31079
refl 31056
law 31081
subst 31059 31055 30992 31080 31082
* 24021 1
* 485 8606
= 31084 31085
spec 31022 537 31023
spec 31086 18920 31087
subst 30991 31056 30993 31083 31088
subst 30991 30993 30827 31054 31089
refl 30988
law 31091
subst 30990 30982 30827 31090 31092
+ 1 30985
= 30986 31094
= 30984 1
* 5 16899
* 17 5155
= 31098 70
refl 31097
law 31100
subst 31099 16899 16652 16906 31101
* 400 17
spec 31035 17 31036
* 16898 17
* 5169 127
= 31106 584
refl 31105
law 31108
subst 31107 16898 400 16912 31109
= 1 31106
spec 31048 17 31049
subst 31111 31105 30981 31112 31109
subst 31096 31105 31103 31110 31113
subst 31096 31103 31097 31104 31114
subst 31096 31097 30825 31102 31115
refl 30983
law 31117
subst 31095 30981 30825 31116 31118
subst 30987 30988 30828 31093 31119
* 30978 1
+ 3350 31084
= 31121 31122
* 9377 1
+ 5515 59
= 31124 31125
all 31126
spec 80 399 5557
spec 31127 23890 31128
spec 31123 18920 31129
subst 30980 30983 30828 31120 31130
* 29202 69
* 30978 875
= 31133 31121
refl 31132
law 31135
subst 31134 69 18920 18926 31136
= 29179 29387
= 29160 1
* 29391 399
* 30831 485
= 31141 1
+ 16551 20267
+ 16553 30854
= 31144 1
+ 399 20267
+ 485 30854
= 31147 3306
refl 31146
law 31149
subst 31148 20267 23890 30859 31150
+ 1 30854
= 31144 31152
refl 31143
law 31154
subst 31153 16551 399 16557 31155
subst 31145 31146 29202 31151 31156
spec 30933 399 30934
subst 31142 31143 29202 31157 31158
= 29160 16570
refl 29154
law 31161
subst 31160 675 29391 30972 31162
subst 31139 31140 29202 31159 31163
* 29154 69
refl 31165
law 31166
subst 31138 29154 29202 31164 31167
subst 29180 31132 30977 31137 31168
subst 29180 30977 30828 31131 31169
subst 29180 30828 29182 30976 31170
subst 29180 29182 29183 30824 31171
subst 29178 69 208 5557 31172
mp 29159 29175 31173
mp 29156 5557 31174
intro 31175
gen 31176
mp 29135 29153 31177
intro 31178
dne 31179
mp 29132 5557 31180
intro 31181
gen 31182
mp 9121 9122 31183
intro 31184
dne 31185
mp 29129 5557 31186
intro 31187
gen 31188
mp 9118 9119 31189
intro 31190
dne 31191
mp 29127 5557 31192
intro 31193
gen 31194
mp 9118 9119 31195
intro 31196
dne 31197
mp 29125 5557 31198
intro 31199
gen 31200
mp 1908 29122 31201
intro 31202
dne 31203
mp 3641 5557 31204
intro 31205
= 271 29124
imp 1599 206
imp 1677 1757
imp 31209 89
imp 31210 89
imp 1642 31211
imp 31212 89
imp 31213 89
imp 1607 31214
imp 31215 89
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
all 31220
imp 31221 89
imp 31222 89
all 31223
imp 31224 89
imp 31225 89
all 31226
imp 31227 89
imp 1605 31228
imp 31229 89
imp 31208 31230
imp 31231 89
imp 31232 206
imp 1599 31233
imp 18805 206
= 25 399
imp 31236 89
all 31237
imp 31238 89
= 1219 703
imp 6532 1874
imp 31241 89
imp 31242 89
imp 31240 31243
imp 31244 89
imp 31245 89
all 31246
imp 31247 89
imp 31248 89
all 31249
imp 31250 89
imp 31251 89
all 31252
imp 31253 89
imp 31254 89
all 31255
imp 31256 89
imp 31239 31257
imp 31258 89
imp 31235 31259
imp 31260 89
imp 31261 206
imp 18805 31262
all 31263
spec 1899 127 5557
spec 31264 17 31265
spec 31234 5 31266
mp 1904 31267 5557
mp 1983 31268 5557
subst 2336 5 0 31269 6457
* 260 0
* 1 283
= 31271 31272
imp 1787 206
imp 1824 1760
imp 31275 89
imp 31276 89
imp 1789 31277
imp 31278 89
imp 31279 89
all 31280
imp 31281 89
imp 31282 89
all 31283
imp 31284 89
imp 31285 89
all 31286
imp 31287 89
imp 31288 89
all 31289
imp 31290 89
imp 267 31291
imp 31292 89
imp 31274 31293
imp 31294 89
imp 31295 206
imp 1787 31296
= 8615 17
imp 31298 89
all 31299
imp 31300 89
imp 31301 206
= 25 480
imp 31303 89
all 31304
imp 31305 89
= 1219 1229
imp 8657 1874
imp 31308 89
imp 31309 89
imp 31307 31310
imp 31311 89
imp 31312 89
all 31313
imp 31314 89
imp 31315 89
all 31316
imp 31317 89
imp 31318 89
all 31319
imp 31320 89
imp 31321 89
all 31322
imp 31323 89
imp 31306 31324
imp 31325 89
imp 31302 31326
imp 31327 89
imp 31328 206
imp 31301 31329
all 31330
spec 1899 283 5557
spec 31331 183 31332
spec 31297 1 31333
= 1783 6
imp 31335 89
all 31336
imp 31337 89
imp 17253 31338
spec 190 283 5557
spec 31339 17 31340
mp 1904 31341 5557
mp 2116 31334 31342
mp 3638 31343 5557
subst 4882 1 0 31344 9063
= 31271 1
* 0 183
* 0 283
= 1 31348
= 31348 1
* 0 16786
spec 49 16786 5557
= 31348 48
refl 31347
law 31354
subst 31353 183 16786 17526 31355
subst 31350 31351 0 31352 31356
subst 31349 31347 0 31357 31355
* 17020 0
mul0 17020
law 31360
* 1 0
= 31271 31362
* 283 0
refl 31364
law 31365
subst 31363 283 17020 17073 31366
subst 31346 31359 0 31361 31367
subst 31346 0 31347 31358 31368
subst 31273 0 1 31345 31369
subst 31207 0 5 31270 31370
mp 3641 5557 31371
intro 31372
mp 29113 31206 31373
intro 31374
dne 31375
intro 31376
intro 31377
gen 31378
gen 31379
gen 31380
gen 31381
mp 3647 29112 31382
intro 31383
imp 4103 89
all 31385
spec 1217 127 5557
imp 10222 89
spec 24636 142 24637
mp 14142 31389 14180
= 0 17
spec 7729 17 7730
spec 26845 17 26846
mp 1256 31393 5557
mp 1000 31392 31394
subst 2869 17 0 5557 7168
mp 31391 31395 31396
intro 31397
= 82 0
* 69 0
= 31400 1
* 64 0
mul0 64
law 31403
= 31400 31362
refl 773
law 31406
subst 31405 59 64 24847 31407
subst 31401 31402 0 31404 31408
subst 31399 0 142 10270 31409
* 69 262
= 1 31411
imp 6582 3304
imp 6616 28111
imp 31414 89
imp 31415 89
imp 6589 31416
imp 31417 89
imp 31418 89
all 31419
imp 31420 89
imp 31421 89
all 31422
imp 31423 89
imp 31424 89
all 31425
imp 31426 89
imp 31427 89
all 31428
imp 31429 89
imp 6587 31430
imp 31431 89
imp 31413 31432
imp 31433 89
= 2448 485
= 5559 1652
imp 31436 89
all 31437
imp 31438 89
+ 1657 399
= 17 31440
imp 31441 89
all 31442
imp 31443 89
imp 31444 89
imp 31439 31445
imp 31446 89
imp 31447 89
imp 1649 31448
imp 31449 89
imp 31450 89
imp 394 31451
imp 31452 89
imp 31453 89
all 31454
imp 31455 89
imp 31456 89
all 31457
imp 31458 89
* 70 262
= 31460 127
imp 4103 31461
imp 1256 31462
imp 31459 31463
imp 31435 31464
imp 31434 31465
= 4548 537
= 1283 1617
imp 31468 89
all 31469
imp 31470 89
+ 1622 485
= 17 31472
imp 31473 89
all 31474
imp 31475 89
imp 31476 89
imp 31471 31477
imp 31478 89
imp 31479 89
imp 1614 31480
imp 31481 89
imp 31482 89
imp 394 31483
imp 31484 89
imp 31485 89
all 31486
imp 31487 89
imp 31488 89
all 31489
imp 31490 89
= 28315 142
imp 4192 31492
imp 1677 31493
imp 31491 31494
imp 31467 31495
imp 30560 31496
all 31497
= 2437 703
imp 5280 3821
imp 3819 31500
imp 6532 31501
imp 31499 31502
imp 30591 31503
all 31504
all 31505
imp 772 1372
imp 1370 31507
imp 1333 31508
imp 1296 31509
imp 30657 31510
all 31511
all 31512
all 31513
imp 10045 1288
imp 8386 1376
imp 31516 89
imp 31517 89
imp 8534 31518
imp 31519 89
imp 31520 89
imp 10051 31521
imp 31522 89
imp 31523 89
all 31524
imp 31525 89
imp 31526 89
all 31527
imp 31528 89
imp 31529 89
all 31530
imp 31531 89
imp 31532 89
all 31533
imp 31534 89
imp 10050 31535
imp 31536 89
imp 31515 31537
imp 31538 89
imp 6640 1582
imp 6616 31540
imp 6589 31541
imp 31539 31542
all 31543
all 31544
all 31545
all 31546
= 6110 399
imp 31548 89
all 31549
imp 31550 89
imp 31551 1288
= 1290 1305
imp 31553 89
all 31554
imp 31555 89
= 1295 5302
imp 10120 1379
imp 31558 89
imp 31559 89
imp 31557 31560
imp 31561 89
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
all 31569
imp 31570 89
imp 31571 89
all 31572
imp 31573 89
imp 31556 31574
imp 31575 89
imp 31552 31576
imp 31577 89
= 1219 1342
imp 6710 1583
imp 31579 31580
imp 31578 31581
all 31582
all 31583
all 31584
all 31585
all 31586
spec 1592 399 5557
spec 31587 262 31588
spec 31547 142 31589
spec 31514 127 31590
spec 31506 17 31591
spec 31498 5 31592
spec 31466 1 31593
mp 1400 31594 5557
mp 1220 31595 5557
mp 1256 31596 5557
mp 1280 31597 5557
mp 772 31598 5557
refl 1281
law 31600
subst 31412 1281 17 31599 31601
subst 13803 1281 0 31410 31602
mp 2262 31398 31603
intro 31604
subst 206 0 142 5557 24642
mp 1288 31605 31606
intro 31607
mp 31388 31390 31608
mp 10226 5557 31609
intro 31610
gen 31611
mp 9121 9122 31612
intro 31613
dne 31614
mp 886 5557 31615
intro 31616
gen 31617
mp 31386 31387 31618
intro 31619
dne 31620
mp 1000 5557 31621
intro 31622
gen 31623
mp 31386 31387 31624
intro 31625
dne 31626
mp 599 5557 31627
intro 31628
gen 31629
mp 900 5557 31630
intro 31631
dne 31632
intro 31633
intro 31634
gen 31635
gen 31636
gen 31637
mp 3616 31384 31638
intro 31639
= 13 0
mp 3592 5557 5557
intro 31642
intro 31643
mp 3594 5557 31644
intro 31645
dne 31646
mp 3586 31647 5557
subst 2336 5 0 31648 6457
= 2 0
mp 3597 5557 5557
intro 31651
intro 31652
mp 3599 5557 31653
intro 31654
dne 31655
mp 3586 31656 5557
subst 4882 1 0 31657 9063
subst 31650 0 1 31658 14212
subst 31641 0 5 31649 31659
refl 8
law 31661
subst 5198 8 0 31660 31662
mp 3587 5557 5557
intro 31664
intro 31665
mp 3589 5557 31666
intro 31667
dne 31668
mp 3586 31669 5557
subst 13803 0 8 31663 31670
mp 3561 5557 31671
intro 31672
imp 23548 1288
imp 26511 23551
imp 31675 89
imp 31676 89
all 31677
imp 31678 89
imp 23557 5520
imp 5514 31680
imp 31681 89
imp 31679 31682
imp 31683 89
imp 31684 89
imp 31674 31685
imp 31686 89
imp 31687 89
imp 26496 31688
imp 31689 89
imp 31690 89
all 31691
imp 31692 89
imp 23864 7341
imp 31694 89
imp 31695 89
all 31696
imp 31697 89
imp 31698 23636
imp 31699 89
imp 31700 89
imp 10284 31701
imp 31702 89
imp 31703 89
imp 23848 31704
imp 31705 89
imp 31706 89
all 31707
imp 31708 89
imp 28816 15138
imp 31709 31710
imp 31693 31711
= 4897 0
imp 31713 3304
= 64 4395
imp 31715 89
imp 19797 31716
imp 31717 89
imp 31718 89
all 31719
imp 31720 89
imp 31713 89
imp 31722 19430
imp 13622 31723
imp 31724 89
imp 31721 31725
imp 31726 89
imp 31727 89
imp 31714 31728
imp 31729 89
imp 31730 89
imp 19783 31731
imp 31732 89
imp 31733 89
all 31734
imp 31735 89
imp 7458 2262
imp 19420 7461
imp 31738 89
imp 31739 89
all 31740
imp 31741 89
imp 31742 23695
imp 31743 89
imp 31744 89
imp 31737 31745
imp 31746 89
imp 31747 89
imp 19406 31748
imp 31749 89
imp 31750 89
all 31751
imp 31752 89
imp 21027 7341
imp 31754 89
imp 31755 89
all 31756
imp 31757 89
imp 7347 19430
imp 13622 31759
imp 31760 89
imp 31758 31761
imp 31762 89
imp 31763 89
imp 5168 31764
imp 31765 89
imp 31766 89
imp 21013 31767
imp 31768 89
imp 31769 89
all 31770
imp 31771 89
imp 31772 10395
imp 31753 31773
imp 31736 31774
all 31775
= 4395 0
imp 31777 2348
= 64 4889
imp 31779 89
imp 13719 31780
imp 31781 89
imp 31782 89
all 31783
imp 31784 89
imp 31777 89
imp 31786 13678
imp 5284 31787
imp 31788 89
imp 31785 31789
imp 31790 89
imp 31791 89
imp 31778 31792
imp 31793 89
imp 31794 89
imp 13705 31795
imp 31796 89
imp 31797 89
all 31798
imp 31799 89
imp 7907 2262
imp 13761 9733
imp 31802 89
imp 31803 89
all 31804
imp 31805 89
imp 31806 27451
imp 31807 89
imp 31808 89
imp 31801 31809
imp 31810 89
imp 31811 89
imp 13747 31812
imp 31813 89
imp 31814 89
all 31815
imp 31816 89
imp 21106 7461
imp 31818 89
imp 31819 89
all 31820
imp 31821 89
imp 7467 13678
imp 5284 31823
imp 31824 89
imp 31822 31825
imp 31826 89
imp 31827 89
imp 7459 31828
imp 31829 89
imp 31830 89
imp 21090 31831
imp 31832 89
imp 31833 89
all 31834
imp 31835 89
imp 31836 3561
imp 31817 31837
imp 31800 31838
all 31839
all 31840
imp 10580 2348
= 64 9221
imp 31843 89
imp 5388 31844
imp 31845 89
imp 31846 89
all 31847
imp 31848 89
imp 10581 5347
imp 5341 31850
imp 31851 89
imp 31849 31852
imp 31853 89
imp 31854 89
imp 31842 31855
imp 31856 89
imp 31857 89
imp 5374 31858
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
imp 5791 2262
imp 5430 5825
imp 31865 89
imp 31866 89
all 31867
imp 31868 89
imp 5835 5347
imp 5341 31870
imp 31871 89
imp 31869 31872
imp 31873 89
imp 31874 89
imp 31864 31875
imp 31876 89
imp 31877 89
imp 5416 31878
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 26771 3561
imp 31883 31884
imp 31863 31885
all 31886
all 31887
all 31888
imp 207 31889
imp 3305 31890
imp 3303 31891
imp 24110 3561
imp 26823 31893
imp 26801 31894
all 31895
all 31896
all 31897
imp 207 31898
imp 3485 31899
imp 19401 31900
all 31901
spec 3572 262 5557
spec 31902 142 31903
spec 31892 127 31904
mp 3584 31905 5557
mp 2764 31906 5557
mp 2361 31907 5557
spec 31841 17 31908
spec 31776 5 31909
spec 31712 1 31910
mp 3585 5557 5557
intro 31912
intro 31913
mp 3589 5557 31914
intro 31915
dne 31916
mp 3584 31917 5557
mp 3507 31911 31918
mp 3591 5557 5557
intro 31920
intro 31921
mp 3594 5557 31922
intro 31923
dne 31924
mp 3584 31925 5557
mp 3529 31919 31926
mp 3596 5557 5557
intro 31928
intro 31929
mp 3599 5557 31930
intro 31931
dne 31932
mp 3584 31933 5557
mp 3560 31927 31934
mp 3561 5557 31935
intro 31936
mp 3586 31673 31937
intro 31938
dne 31939
intro 31940
intro 31941
intro 31942
gen 31943
gen 31944
gen 31945
intro 31946
intro 31947
gen 31948
gen 31949
gen 31950
mp 3611 31640 31951
intro 31952
imp 20609 3510
imp 31954 89
imp 31955 89
all 31956
imp 31957 89
imp 31958 28805
imp 31959 89
imp 31960 89
imp 3508 31961
imp 31962 89
imp 31963 89
imp 20595 31964
imp 31965 89
imp 31966 89
all 31967
imp 31777 1600
imp 21106 31780
imp 31970 89
imp 31971 89
all 31972
imp 31973 89
imp 31974 31789
imp 31975 89
imp 31976 89
imp 31969 31977
imp 31978 89
imp 31979 89
imp 21090 31980
imp 31981 89
imp 31982 89
all 31983
imp 31984 89
= 1 648
imp 31985 31986
imp 5490 3405
imp 23548 3405
imp 3414 5227
all 31990
all 31991
imp 31992 3435
imp 31993 89
imp 31994 89
imp 394 31995
imp 31996 89
imp 31997 89
all 31998
imp 31999 89
imp 32000 89
all 32001
imp 32002 89
= 3447 4897
imp 32004 89
imp 32003 32005
imp 32006 89
imp 32007 89
all 32008
imp 32009 89
= 5515 69
imp 32011 89
all 32012
imp 32013 89
imp 32014 89
imp 23557 32015
imp 5514 32016
imp 32017 89
imp 32010 32018
imp 32019 89
imp 32020 89
imp 31989 32021
imp 32022 89
imp 32023 89
imp 31988 32024
imp 32025 89
imp 19405 13992
imp 31713 13992
imp 3854 14298
all 32029
all 32030
imp 32031 3875
imp 32032 89
imp 32033 89
imp 394 32034
imp 32035 89
imp 32036 89
all 32037
imp 32038 89
imp 32039 89
all 32040
imp 32041 89
imp 32042 31716
imp 32043 89
imp 32044 89
all 32045
imp 32046 89
imp 32047 31725
imp 32048 89
imp 32049 89
imp 32028 32050
imp 32051 89
imp 32052 89
imp 32027 32053
imp 32054 89
= 4889 0
imp 32056 1600
= 64 4386
imp 32058 89
imp 21226 32059
imp 32060 89
imp 32061 89
all 32062
imp 32063 89
imp 32056 89
imp 32065 5347
imp 5341 32066
imp 32067 89
imp 32064 32068
imp 32069 89
imp 32070 89
imp 32057 32071
imp 32072 89
imp 32073 89
imp 21210 32074
imp 32075 89
imp 32076 89
all 32077
imp 32078 89
imp 32079 14196
all 32080
imp 32055 32081
= 4386 0
imp 32083 1600
= 64 20547
imp 32085 89
imp 5733 32086
imp 32087 89
imp 32088 89
all 32089
imp 32090 89
imp 32083 89
imp 32092 5748
imp 5742 32093
imp 32094 89
imp 32091 32095
imp 32096 89
imp 32097 89
imp 32084 32098
imp 32099 89
imp 32100 89
imp 5702 32101
imp 32102 89
imp 32103 89
all 32104
imp 32105 89
imp 32106 2336
all 32107
imp 31982 32108
all 32109
imp 21226 2295
imp 32111 89
imp 32112 89
all 32113
imp 32114 89
imp 2305 5347
imp 5341 32116
imp 32117 89
imp 32115 32118
imp 32119 89
imp 32120 89
imp 2263 32121
imp 32122 89
imp 32123 89
imp 21210 32124
imp 32125 89
imp 9141 2336
all 32127
imp 32126 32128
all 32129
all 32130
spec 2838 485 5557
spec 32131 3448 32132
spec 32110 3404 32133
spec 32082 59 32134
imp 23864 24145
imp 32136 89
imp 32137 89
all 32138
imp 32139 89
imp 32140 24158
imp 32141 89
imp 32142 89
imp 10284 32143
imp 32144 89
imp 32145 89
imp 23848 32146
imp 32147 89
imp 19522 24194
imp 32149 89
imp 32150 89
all 32151
imp 32152 89
imp 32153 24207
imp 32154 89
imp 32155 89
imp 13416 32156
imp 32157 89
imp 32158 89
imp 19508 32159
imp 32160 89
imp 20736 7341
imp 32162 89
imp 32163 89
all 32164
imp 32165 89
imp 32166 31761
imp 32167 89
imp 32168 89
imp 10284 32169
imp 32170 89
imp 32171 89
imp 20722 32172
imp 32173 89
* 1 163
= 32175 4395
imp 32176 89
imp 32042 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
= 8606 163
imp 32183 89
all 32184
imp 32185 89
imp 32186 89
imp 31722 32187
imp 13622 32188
imp 32189 89
imp 32182 32190
imp 32191 89
imp 32192 89
imp 32028 32193
imp 32194 89
imp 32195 89
imp 32027 32196
imp 32197 89
imp 32174 32198
imp 32161 32199
imp 7347 32200
imp 7467 32201
imp 13632 32202
imp 7907 3304
= 2639 703
imp 32205 89
imp 20855 32206
imp 32207 89
imp 32208 89
all 32209
imp 32210 89
= 13673 17
imp 32212 89
all 32213
imp 32214 89
imp 32215 89
imp 8254 32216
imp 5284 32217
imp 32218 89
imp 32211 32219
imp 32220 89
imp 32221 89
imp 32204 32222
imp 32223 89
imp 32224 89
imp 20841 32225
imp 32226 89
imp 13667 7461
imp 32228 89
imp 32229 89
all 32230
imp 32231 89
imp 32232 31825
imp 32233 89
imp 32234 89
imp 13416 32235
imp 32236 89
imp 32237 89
imp 13637 32238
imp 32239 89
= 1825 0
imp 13636 32241
imp 31777 32241
imp 28017 13653
all 32244
all 32245
= 423 28023
imp 32247 89
all 32248
imp 32249 89
+ 28028 127
= 17 32251
imp 32252 89
all 32253
imp 32254 89
imp 32255 89
imp 32250 32256
imp 32257 89
imp 32258 89
imp 32246 32259
imp 32260 89
imp 32261 89
imp 394 32262
imp 32263 89
imp 32264 89
all 32265
imp 32266 89
imp 32267 89
all 32268
imp 32269 89
= 3447 4889
imp 32271 89
imp 32270 32272
imp 32273 89
imp 32274 89
all 32275
imp 32276 89
= 13673 69
imp 32278 89
all 32279
imp 32280 89
imp 32281 89
imp 31786 32282
imp 5284 32283
imp 32284 89
imp 32277 32285
imp 32286 89
imp 32287 89
imp 32243 32288
imp 32289 89
imp 32290 89
imp 32242 32291
imp 32292 89
imp 32240 32293
imp 32227 32294
imp 7467 32295
imp 8254 32296
imp 5295 32297
all 32298
imp 5300 5149
imp 5791 5149
imp 1646 5318
all 32302
all 32303
imp 32304 10417
imp 32305 89
imp 32306 89
imp 394 32307
imp 32308 89
imp 32309 89
all 32310
imp 32311 89
imp 32312 89
all 32313
imp 32314 89
= 2639 650
imp 32316 89
imp 32315 32317
imp 32318 89
imp 32319 89
all 32320
imp 32321 89
= 5342 17
imp 32323 89
all 32324
imp 32325 89
imp 32326 89
imp 5835 32327
imp 5341 32328
imp 32329 89
imp 32322 32330
imp 32331 89
imp 32332 89
imp 32301 32333
imp 32334 89
imp 32335 89
imp 32300 32336
imp 32337 89
imp 5430 9733
imp 32339 89
imp 32340 89
all 32341
imp 32342 89
imp 8254 5347
imp 5341 32344
imp 32345 89
imp 32343 32346
imp 32347 89
imp 32348 89
imp 31801 32349
imp 32350 89
imp 32351 89
imp 5416 32352
imp 32353 89
= 14153 0
imp 5300 32355
imp 32056 32355
+ 1342 537
= 184 32358
imp 32359 89
all 32360
imp 32361 89
imp 32362 5318
all 32363
all 32364
+ 650 399
s 32366
* 32367 5
s 32368
= 423 32369
imp 32370 89
all 32371
imp 32372 89
* 1 32369
+ 32374 127
= 17 32375
imp 32376 89
all 32377
imp 32378 89
imp 32379 89
imp 32373 32380
imp 32381 89
imp 32382 89
imp 32365 32383
imp 32384 89
imp 32385 89
imp 394 32386
imp 32387 89
imp 32388 89
all 32389
imp 32390 89
imp 32391 89
all 32392
imp 32393 89
= 3447 4386
imp 32395 89
imp 32394 32396
imp 32397 89
imp 32398 89
all 32399
imp 32400 89
= 5342 69
imp 32402 89
all 32403
imp 32404 89
imp 32405 89
imp 32065 32406
imp 5341 32407
imp 32408 89
imp 32401 32409
imp 32410 89
imp 32411 89
imp 32357 32412
imp 32413 89
imp 32414 89
imp 32356 32415
imp 32416 89
imp 32354 32417
imp 32338 32418
imp 8254 32419
imp 5835 32420
imp 5696 32421
all 32422
all 32423
imp 5864 2348
= 2639 1221
imp 32426 89
imp 19662 32427
imp 32428 89
imp 32429 89
all 32430
imp 32431 89
= 5743 17
imp 32433 89
all 32434
imp 32435 89
imp 32436 89
imp 5873 32437
imp 5742 32438
imp 32439 89
imp 32432 32440
imp 32441 89
imp 32442 89
imp 32425 32443
imp 32444 89
imp 32445 89
imp 19648 32446
imp 32447 89
imp 19707 5825
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
imp 5835 5748
imp 5742 32454
imp 32455 89
imp 32453 32456
imp 32457 89
imp 32458 89
imp 31864 32459
imp 32460 89
imp 32461 89
imp 19693 32462
imp 32463 89
imp 5701 3405
imp 32083 3405
imp 3414 5719
all 32467
all 32468
imp 32469 3435
imp 32470 89
imp 32471 89
imp 394 32472
imp 32473 89
imp 32474 89
all 32475
imp 32476 89
imp 32477 89
all 32478
imp 32479 89
= 3447 20547
imp 32481 89
imp 32480 32482
imp 32483 89
imp 32484 89
all 32485
imp 32486 89
= 5743 69
imp 32488 89
all 32489
imp 32490 89
imp 32491 89
imp 32092 32492
imp 5742 32493
imp 32494 89
imp 32487 32495
imp 32496 89
imp 32497 89
imp 32466 32498
imp 32499 89
imp 32500 89
imp 32465 32501
imp 32502 89
imp 32464 32503
imp 32448 32504
imp 5835 32505
imp 5873 32506
imp 5784 32507
all 32508
all 32509
all 32510
= 2639 1342
imp 32512 89
imp 20101 32513
imp 32514 89
imp 32515 89
all 32516
imp 32517 89
= 5836 17
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
imp 6200 32523
imp 5834 32524
imp 32525 89
imp 32518 32526
imp 32527 89
imp 32528 89
imp 7215 32529
imp 32530 89
imp 32531 89
imp 20087 32532
imp 32533 89
imp 20181 2799
imp 32535 89
imp 32536 89
all 32537
imp 32538 89
imp 32539 9130
imp 32540 89
imp 32541 89
imp 3368 32542
imp 32543 89
imp 32544 89
imp 20167 32545
imp 32546 89
imp 5789 3405
= 25594 0
imp 32549 3405
imp 3414 5809
all 32551
all 32552
imp 32553 3435
imp 32554 89
imp 32555 89
imp 394 32556
imp 32557 89
imp 32558 89
all 32559
imp 32560 89
imp 32561 89
all 32562
imp 32563 89
* 1342 262
= 3447 32565
imp 32566 89
imp 32564 32567
imp 32568 89
imp 32569 89
all 32570
imp 32571 89
imp 32549 89
= 5836 69
imp 32574 89
all 32575
imp 32576 89
imp 32577 89
imp 32573 32578
imp 5834 32579
imp 32580 89
imp 32572 32581
imp 32582 89
imp 32583 89
imp 32550 32584
imp 32585 89
imp 32586 89
imp 32548 32587
imp 32588 89
imp 32547 32589
imp 32534 32590
imp 2764 32591
imp 6200 32592
imp 5907 32593
all 32594
all 32595
all 32596
all 32597
imp 6474 3344
imp 32599 89
imp 32600 89
all 32601
imp 32602 89
= 5961 17
imp 32604 89
all 32605
imp 32606 89
imp 32607 89
imp 3305 32608
imp 5959 32609
imp 32610 89
imp 32603 32611
imp 32612 89
imp 32613 89
imp 3312 32614
imp 32615 89
imp 32616 89
imp 6460 32617
imp 32618 89
imp 6042 2799
imp 32620 89
imp 32621 89
all 32622
imp 32623 89
imp 32624 6482
imp 32625 89
imp 32626 89
imp 3368 32627
imp 32628 89
imp 32629 89
imp 6027 32630
imp 32631 89
imp 5912 3405
imp 3414 5933
all 32634
all 32635
imp 32636 3435
imp 32637 89
imp 32638 89
imp 394 32639
imp 32640 89
imp 32641 89
all 32642
imp 32643 89
imp 32644 89
all 32645
imp 32646 89
imp 32647 3450
imp 32648 89
imp 32649 89
all 32650
imp 32651 89
= 5961 69
imp 32653 89
all 32654
imp 32655 89
imp 32656 89
imp 3456 32657
imp 5959 32658
imp 32659 89
imp 32652 32660
imp 32661 89
imp 32662 89
imp 3409 32663
imp 32664 89
imp 32665 89
imp 32633 32666
imp 32667 89
imp 32632 32668
imp 32619 32669
imp 2764 32670
imp 3305 32671
imp 6149 32672
all 32673
all 32674
all 32675
all 32676
all 32677
spec 3483 485 5557
spec 32678 399 32679
spec 32598 262 32680
spec 32511 127 32681
spec 32424 17 32682
spec 32299 5 32683
spec 32203 1 32684
mp 19401 32685 5557
mp 7347 32686 5557
mp 3305 32687 5557
mp 32148 32688 5557
mp 31966 32689 5557
mp 32026 32135 32690
spec 31987 142 32691
mp 31736 32692 5557
mp 14381 5557 32693
intro 32694
gen 32695
mp 31968 5557 32696
intro 32697
dne 32698
mp 11761 5557 32699
intro 32700
gen 32701
mp 3528 5557 32702
intro 32703
dne 32704
intro 32705
intro 32706
intro 32707
gen 32708
gen 32709
gen 32710
intro 32711
intro 32712
intro 32713
gen 32714
gen 32715
gen 32716
mp 3573 31953 32717
intro 32718
imp 5490 13992
imp 23548 13992
imp 3854 5227
all 32722
all 32723
imp 32724 3875
imp 32725 89
imp 32726 89
imp 394 32727
imp 32728 89
imp 32729 89
all 32730
imp 32731 89
imp 32732 89
all 32733
imp 32734 89
= 29387 4897
imp 32736 89
imp 32735 32737
imp 32738 89
imp 32739 89
all 32740
imp 32741 89
= 5515 875
imp 32743 89
all 32744
imp 32745 89
imp 32746 89
imp 23557 32747
imp 5514 32748
imp 32749 89
imp 32742 32750
imp 32751 89
imp 32752 89
imp 32721 32753
imp 32754 89
imp 32755 89
imp 32720 32756
imp 32757 89
imp 23864 3344
imp 32759 89
imp 32760 89
all 32761
imp 32762 89
imp 3305 24155
imp 5514 32764
imp 32765 89
imp 32763 32766
imp 32767 89
imp 32768 89
imp 3312 32769
imp 32770 89
imp 32771 89
imp 23848 32772
imp 32773 89
imp 19405 32241
imp 31713 32241
imp 28017 14298
all 32777
all 32778
imp 32779 32259
imp 32780 89
imp 32781 89
imp 394 32782
imp 32783 89
imp 32784 89
all 32785
imp 32786 89
imp 32787 89
all 32788
imp 32789 89
* 1 3080
= 32791 4395
imp 32792 89
imp 32790 32793
imp 32794 89
imp 32795 89
all 32796
imp 32797 89
= 8606 3080
imp 32799 89
all 32800
imp 32801 89
imp 32802 89
imp 31722 32803
imp 13622 32804
imp 32805 89
imp 32798 32806
imp 32807 89
imp 32808 89
imp 32776 32809
imp 32810 89
imp 32811 89
imp 32775 32812
imp 32813 89
= 9306 5
imp 32815 89
all 32816
imp 32817 89
imp 32818 4881
imp 5284 32819
spec 24598 537 24599
spec 32820 51 32821
mp 13622 5557 5557
intro 32823
intro 32824
mp 13631 5557 32825
intro 32826
dne 32827
mp 13622 32822 32828
mp 19405 32829 5557
mp 24588 24589 32830
intro 32831
dne 32832
intro 32833
mp 32775 5557 32834
= 0 4897
= 246 4395
imp 32837 89
all 32838
imp 32839 89
spec 7729 4897 7730
= 246 17597
imp 32842 89
all 32843
imp 32844 89
imp 250 32845
imp 8319 32846
spec 606 485 5557
spec 32847 399 32848
= 0 485
imp 32850 89
= 2 537
imp 32852 89
all 32853
imp 32854 89
spec 24636 485 24637
spec 112 485 5557
mp 32855 32856 32857
subst 206 0 485 5557 24642
mp 7458 5557 32859
intro 32860
mp 32851 32858 32861
mp 17296 32849 32862
= 0 399
imp 32864 89
= 2 485
imp 32866 89
all 32867
imp 32868 89
spec 24636 399 24637
spec 112 399 5557
mp 32869 32870 32871
subst 206 0 399 5557 24642
mp 5149 5557 32873
intro 32874
mp 32865 32872 32875
mp 5148 32863 32876
mp 32840 32841 32877
= 1 4395
refl 4897
law 32880
subst 32879 4897 0 5557 32881
mp 32836 32878 32882
intro 32883
mp 31713 32884 5557
intro 32885
dne 32886
intro 32887
mp 32776 5557 32888
= 24691 3861
imp 32890 89
all 32891
imp 32892 89
+ 3866 3080
= 17 32894
imp 32895 89
all 32896
imp 32897 89
imp 32898 89
imp 32893 32899
imp 32900 89
imp 32901 89
imp 32724 32902
imp 32903 89
imp 32904 89
imp 394 32905
imp 32906 89
imp 32907 89
all 32908
imp 32909 89
imp 32910 89
all 32911
imp 32912 89
* 59 875
= 32914 4897
imp 32915 89
imp 32913 32916
imp 32917 89
spec 32796 59 5557
= 2447 28023
imp 32920 89
all 32921
imp 32922 89
+ 28028 2445
= 17 32924
imp 32925 89
all 32926
imp 32927 89
imp 32928 89
imp 32923 32929
imp 32930 89
imp 32931 89
imp 32779 32932
imp 32933 89
imp 32934 89
imp 394 32935
imp 32936 89
imp 32937 89
all 32938
imp 32939 89
imp 32940 89
all 32941
imp 32942 89
imp 19522 32943
imp 24760 13653
all 32945
all 32946
s 29236
+ 32948 1
= 32949 24767
imp 32950 89
all 32951
imp 32952 89
+ 24772 29236
= 17 32954
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
imp 32953 32959
imp 32960 89
imp 32961 89
imp 32947 32962
imp 32963 89
imp 32964 89
imp 394 32965
imp 32966 89
imp 32967 89
all 32968
imp 32969 89
imp 32970 89
all 32971
imp 32972 89
imp 14328 32973
all 32974
imp 26500 1269
imp 32976 89
imp 32977 89
imp 394 32978
imp 32979 89
imp 32980 89
all 32981
imp 32982 89
imp 32983 89
all 32984
imp 32985 89
+ 1305 399
= 184 32987
imp 32988 89
all 32989
imp 32990 89
imp 32991 5318
all 32992
all 32993
+ 1221 142
s 32995
* 32996 5
s 32997
= 2447 32998
imp 32999 89
all 33000
imp 33001 89
* 1 32998
+ 33003 2445
= 17 33004
imp 33005 89
all 33006
imp 33007 89
imp 33008 89
imp 33002 33009
imp 33010 89
imp 33011 89
imp 32994 33012
imp 33013 89
imp 33014 89
imp 394 33015
imp 33016 89
imp 33017 89
all 33018
imp 33019 89
imp 33020 89
all 33021
imp 33022 89
imp 14363 33023
all 33024
all 33025
imp 19797 33026
imp 611 5719
all 33028
all 33029
imp 33030 629
imp 33031 89
imp 33032 89
imp 394 33033
imp 33034 89
imp 33035 89
all 33036
imp 33037 89
imp 33038 89
all 33039
imp 33040 89
imp 2441 5719
all 33042
all 33043
imp 33044 2465
imp 33045 89
imp 33046 89
imp 394 33047
imp 33048 89
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
all 33053
imp 33054 89
imp 33041 33055
all 33056
all 33057
imp 14328 33058
all 33059
spec 2482 537 5557
spec 33060 262 33061
spec 33027 5 33062
mp 32986 33063 5557
spec 32975 142 33064
spec 32944 1 33065
mp 23864 33066 5557
mp 32913 5557 33067
* 69 3080
= 33069 1
* 5127 2639
* 3203 5127
= 33072 1
* 485 2639
* 537 5127
= 33075 5515
refl 33074
law 33077
subst 33076 2639 399 5557 33078
= 33072 24833
refl 33071
law 33081
subst 33080 5127 485 5557 33082
subst 33073 33074 4897 33079 33083
* 1 28584
= 1 33072
* 1 3208
* 5 33087
* 5 23810
* 17 33089
= 33090 1
* 64 3208
spec 24838 3208 24840
* 59 3208
* 69 23810
* 1 23810
= 33095 33096
refl 33094
law 33098
subst 33097 59 64 24847 33099
= 1 33095
spec 84 3208 24857
subst 33101 33094 33088 33102 33099
subst 33091 33094 33092 33100 33103
subst 33091 33092 33085 33093 33104
* 127 2639
* 5 33106
* 142 5127
* 17 33108
= 33109 70
= 33108 1
* 5 3080
= 33112 59
refl 29387
law 33114
subst 33113 875 3208 25199 33115
* 584 17
* 24827 1
* 5 2306
= 33118 33119
spec 85 127 24839
spec 33120 17 33121
* 821 17
* 2986 127
= 33124 584
spec 18345 1 18346
refl 33123
law 33127
subst 33125 821 584 33126 33128
= 1 33124
* 2954 1
* 262 59
= 33131 33132
all 33133
spec 86 127 5557
spec 33134 1 33135
spec 28614 17 33136
subst 33130 33123 33106 33137 33128
subst 33111 33123 33117 33129 33138
subst 33111 33117 29387 33122 33139
subst 33111 29387 33087 33116 33140
refl 33107
law 33142
subst 33110 33106 33087 33141 33143
* 3203 1
* 17 2306
= 33145 33146
spec 24855 127 24856
spec 33147 2639 33148
subst 33073 33107 33088 33144 33149
subst 33073 33088 33085 33105 33150
subst 33086 33071 33085 33151 33082
* 64 875
* 18920 3080
= 33154 24836
refl 33153
law 33156
subst 33155 875 3208 25199 33157
= 33069 32791
refl 32914
law 33160
subst 33159 59 64 24847 33161
subst 33070 33153 33092 33158 33162
subst 33070 33092 33085 33093 33163
subst 33070 33085 33071 33152 33164
subst 33070 33071 4897 33084 33165
mp 32915 33068 33166
intro 33167
mp 32918 32919 33168
intro 33169
mp 32798 5557 33170
= 8606 142
imp 33172 89
all 33173
imp 33174 89
imp 33175 89
= 13673 262
imp 33177 89
all 33178
imp 33179 89
imp 33180 89
= 13673 2954
imp 33182 89
all 33183
imp 33184 89
imp 33185 89
imp 13678 33186
imp 33181 33187
imp 5295 33188
imp 5347 32406
imp 32327 33190
imp 5696 33191
all 33192
spec 3287 537 5557
spec 33193 127 33194
spec 33189 17 33195
mp 13632 33196 5557
= 4537 537
imp 33198 89
imp 19797 33199
imp 33200 89
imp 33201 89
all 33202
imp 33203 89
imp 7467 33176
imp 13622 33205
imp 33206 89
imp 33204 33207
imp 33208 89
imp 33209 89
imp 20266 33210
imp 33211 89
imp 33212 89
imp 19783 33213
imp 33214 89
imp 7907 5149
imp 19876 9733
imp 33217 89
imp 33218 89
all 33219
imp 33220 89
imp 33221 27451
imp 33222 89
imp 33223 89
imp 33216 33224
imp 33225 89
imp 33226 89
imp 19862 33227
imp 33228 89
imp 33229 27450
imp 21226 5825
imp 33231 89
imp 33232 89
all 33233
imp 33234 89
imp 33235 31872
imp 33236 89
imp 33237 89
imp 5792 33238
imp 33239 89
imp 33240 89
imp 21210 33241
imp 33242 89
imp 33243 31871
all 33244
imp 5759 5750
all 33246
all 33247
spec 2679 537 5557
spec 33248 485 33249
spec 33245 262 33250
spec 33230 127 33251
mp 33215 33252 5557
mp 13622 33253 32828
mp 7467 33254 5557
mp 33176 33197 33255
imp 19522 27829
imp 33257 89
imp 33258 89
all 33259
imp 33260 89
imp 7347 24204
imp 13622 33262
imp 33263 89
imp 33261 33264
imp 33265 89
imp 33266 89
imp 20254 33267
imp 33268 89
imp 33269 89
imp 19508 33270
imp 33271 89
imp 20855 7461
imp 33273 89
imp 33274 89
all 33275
imp 33276 89
imp 33277 31825
imp 33278 89
imp 33279 89
imp 20266 33280
imp 33281 89
imp 33282 89
imp 20841 33283
imp 33284 89
imp 33285 31824
imp 21226 9733
imp 33287 89
imp 33288 89
all 33289
imp 33290 89
imp 33291 32346
imp 33292 89
imp 33293 89
imp 9731 33294
imp 33295 89
imp 33296 89
imp 21210 33297
imp 33298 89
imp 33299 32345
all 33300
spec 33248 399 33249
spec 33301 142 33302
spec 33286 17 33303
mp 33272 33304 5557
mp 13622 33305 32828
mp 7347 33306 5557
mp 24204 33256 33307
intro 33308
intro 33309
mp 32805 33171 33310
intro 33311
mp 32808 32889 33312
intro 33313
mp 32811 32835 33314
intro 33315
intro 33316
mp 3343 5557 5557
intro 33318
intro 33319
mp 32759 5557 33320
intro 33321
dne 33322
mp 3343 33317 33323
intro 33324
mp 23864 5557 5557
intro 33326
intro 33327
mp 32759 5557 33328
intro 33329
dne 33330
mp 23864 33325 33331
intro 33332
mp 32760 33333 5557
mp 32814 5557 33334
intro 33335
gen 33336
mp 32762 5557 33337
intro 33338
dne 33339
intro 33340
mp 32765 5557 5557
intro 33342
intro 33343
mp 32767 5557 33344
intro 33345
dne 33346
mp 32765 33341 33347
intro 33348
mp 32763 5557 5557
intro 33350
intro 33351
mp 32767 5557 33352
intro 33353
dne 33354
mp 32763 33349 33355
intro 33356
mp 32768 5557 5557
intro 33358
intro 33359
mp 32770 5557 33360
intro 33361
dne 33362
mp 32768 33357 33363
intro 33364
mp 3312 5557 5557
intro 33366
intro 33367
mp 32770 5557 33368
intro 33369
dne 33370
mp 3312 33365 33371
intro 33372
mp 32771 5557 5557
intro 33374
intro 33375
mp 32773 5557 33376
intro 33377
dne 33378
mp 32771 33373 33379
intro 33380
mp 23848 5557 5557
intro 33382
intro 33383
mp 32773 5557 33384
intro 33385
dne 33386
mp 23848 33381 33387
intro 33388
mp 32774 33389 5557
intro 33390
mp 3345 5557 33320
intro 33392
dne 33393
mp 3343 33391 33394
intro 33395
mp 3342 5557 5557
intro 33397
intro 33398
mp 3345 5557 33399
intro 33400
dne 33401
mp 3342 33396 33402
intro 33403
mp 3346 33404 5557
mp 32758 5557 33405
intro 33406
gen 33407
mp 3348 5557 33408
intro 33409
dne 33410
intro 33411
mp 3357 5557 5557
intro 33413
intro 33414
mp 3359 5557 33415
intro 33416
dne 33417
mp 3357 33412 33418
intro 33419
mp 3349 5557 5557
intro 33421
intro 33422
mp 3359 5557 33423
intro 33424
dne 33425
mp 3349 33420 33426
intro 33427
mp 3360 5557 5557
intro 33429
intro 33430
mp 3362 5557 33431
intro 33432
dne 33433
mp 3360 33428 33434
intro 33435
mp 3362 5557 33368
intro 33437
dne 33438
mp 3312 33436 33439
intro 33440
mp 3363 5557 5557
intro 33442
intro 33443
mp 3365 5557 33444
intro 33445
dne 33446
mp 3363 33441 33447
intro 33448
mp 3311 5557 5557
intro 33450
intro 33451
mp 3365 5557 33452
intro 33453
dne 33454
mp 3311 33449 33455
intro 33456
mp 3366 33457 5557
intro 33458
intro 33459
intro 33460
intro 33461
intro 33462
gen 33463
gen 33464
gen 33465
gen 33466
gen 33467
gen 33468
gen 33469
mp 3484 32719 33470
intro 33471
imp 829 2365
imp 2365 829
imp 33474 89
imp 33473 33475
imp 1004 3247
all 33477
imp 894 448
imp 851 33479
all 33480
= 59 161
imp 33482 89
all 33483
imp 33484 89
imp 33485 851
imp 851 33485
imp 33487 89
imp 33486 33488
imp 33489 89
imp 33481 33490
all 33491
spec 3273 5 5557
spec 33492 1 33493
spec 3271 17 33494
mp 3728 5557 5557
intro 33496
intro 33497
mp 3730 5557 33498
intro 33499
dne 33500
spec 3727 1 33501
mp 1004 33502 5557
mp 2335 33503 5557
subst 1004 1 127 33504 5557
mp 3012 5557 33505
intro 33506
dne 33507
intro 33508
intro 33509
gen 33510
mp 33478 33495 33511
mp 33473 5557 5557
intro 33513
intro 33514
mp 33476 33512 33515
intro 33516
dne 33517
mp 829 33518 5557
mp 2365 5557 33519
intro 33520
intro 33521
intro 33522
intro 33523
gen 33524
gen 33525
gen 33526
mp 3288 33472 33527
intro 33528
imp 3212 851
imp 851 3212
imp 33531 89
imp 33530 33532
= 59 23810
imp 33534 89
all 33535
imp 33536 89
imp 33537 938
imp 938 33537
imp 33539 89
imp 33538 33540
imp 33541 89
imp 33481 33542
imp 33485 1004
imp 1004 33485
imp 33545 89
imp 33544 33546
imp 33547 89
imp 3249 33548
all 33549
spec 3261 5 5557
spec 33550 17 33551
spec 33543 1 33552
mp 3265 33553 5557
mp 33530 5557 5557
intro 33555
intro 33556
mp 33533 33554 33557
intro 33558
dne 33559
subst 2400 69 18920 18926 5557
mp 3212 33560 33561
intro 33562
mp 3266 5557 33563
= 1 875
subst 33565 69 18920 18926 26312
= 70 163
imp 33567 89
all 33568
imp 33569 89
imp 26348 33570
spec 832 1 5557
spec 831 5 33572
spec 33571 17 33573
mp 851 33574 5557
subst 2400 18920 69 33566 33575
intro 33576
mp 3267 33564 33577
intro 33578
intro 33579
gen 33580
gen 33581
gen 33582
mp 3274 33529 33583
intro 33584
= 59 163
imp 33586 89
all 33587
imp 33588 89
imp 938 3234
imp 851 33590
all 33591
imp 33592 89
imp 3230 33593
imp 33594 89
imp 33595 89
imp 97 33596
imp 33597 89
= 55 127
imp 33599 89
all 33600
imp 33601 89
imp 1004 3234
imp 938 33603
all 33604
imp 33605 89
imp 33602 33606
imp 33607 89
imp 33608 89
imp 3230 33609
imp 33610 89
= 59 3080
imp 33612 89
all 33613
imp 33614 89
= 59 18494
imp 33616 89
all 33617
imp 33618 89
imp 33615 33619
imp 33485 33620
imp 33611 33621
= 55 142
imp 33623 89
all 33624
imp 33625 89
imp 894 3234
imp 1004 33627
all 33628
imp 33629 89
imp 33626 33630
imp 33631 89
imp 33632 89
imp 33602 33633
imp 33634 89
= 59 19031
imp 33636 89
all 33637
imp 33638 89
imp 3207 33639
imp 3212 33640
imp 33635 33641
all 33642
imp 3188 1004
imp 894 33644
all 33645
imp 33646 89
imp 3180 33647
imp 33648 89
imp 33649 89
imp 3184 33650
imp 33651 89
imp 3202 3212
imp 3207 33653
imp 33652 33654
all 33655
all 33656
spec 3219 1 5557
spec 3218 5 33658
spec 33657 51 33659
spec 33643 17 33660
spec 33622 1 33661
spec 3245 1 5557
spec 3244 5 33663
mp 3249 33664 5557
mp 33598 33662 33665
= 2639 70
spec 33587 17 5557
spec 18924 1 18925
subst 29095 70 2639 33669 29092
mp 33667 33668 33670
intro 33671
mp 33589 33666 33672
mp 3253 33673 5557
subst 2400 19031 17 19041 33674
intro 33675
mp 3254 5557 33676
= 70 142
imp 33678 89
all 33679
imp 33680 89
= 70 2986
imp 33682 89
all 33683
imp 33684 89
imp 33681 33685
spec 831 17 33572
spec 33686 5 33687
mp 938 33688 5557
intro 33689
mp 3255 33677 33690
intro 33691
intro 33692
gen 33693
gen 33694
gen 33695
mp 3262 33585 33696
intro 33697
spec 97 5 5557
mp 3230 5557 33699
mp 97 5557 28969
spec 3222 1 5557
spec 3221 51 33702
spec 33477 1 5557
mp 938 33704 5557
mp 851 33705 5557
mp 448 33703 33706
intro 33707
intro 33708
gen 33709
mp 3237 33701 33710
intro 33711
mp 3240 33700 33712
intro 33713
intro 33714
gen 33715
gen 33716
mp 3246 33698 33717
intro 33718
spec 92 5 5557
subst 2365 5 1 5557 33720
intro 33721
gen 33722
gen 33723
mp 3223 33719 33724
intro 33725
= 59 23603
imp 33727 89
all 33728
imp 33729 89
= 59 2226
imp 33731 89
all 33732
imp 33733 89
= 59 23606
imp 33735 89
all 33736
imp 33737 89
= 59 4632
imp 33739 89
all 33740
imp 33741 89
imp 33742 851
imp 33738 33743
all 33744
imp 33745 89
imp 33734 33746
imp 33747 89
imp 33748 89
imp 33730 33749
imp 33750 89
imp 33751 89
all 33752
* 262 537
= 59 33754
imp 33755 89
all 33756
imp 33757 89
imp 33758 2906
all 33759
imp 33760 89
imp 851 33761
imp 33762 89
imp 33763 89
imp 33738 33764
imp 33765 89
imp 33766 89
all 33767
imp 33768 89
spec 3171 24827 5557
spec 33769 5127 33770
= 70 23810
imp 33772 89
all 33773
imp 33774 89
= 821 2226
imp 33776 89
all 33777
imp 33778 89
= 821 23603
imp 33780 89
all 33781
imp 33782 89
mp 33748 5557 5557
intro 33784
intro 33785
mp 33750 5557 33786
intro 33787
dne 33788
mp 33745 5557 5557
intro 33790
intro 33791
mp 33747 33789 33792
intro 33793
dne 33794
spec 33744 17 33795
= 3198 3198
spec 33781 262 5557
refl 3198
law 33799
mp 33797 33798 33800
intro 33801
mp 33783 33796 33802
= 3203 3203
spec 33777 142 5557
refl 3203
law 33806
mp 33804 33805 33807
intro 33808
mp 33779 33803 33809
* 142 262
= 821 33811
imp 33812 89
all 33813
imp 33814 89
= 70 33811
imp 33816 89
all 33817
imp 33818 89
imp 2365 2310
imp 3012 33820
imp 2400 2569
imp 2650 33822
all 33823
spec 2404 17 5557
spec 33824 5 33825
spec 33821 23810 33826
= 821 4632
imp 33828 89
all 33829
imp 33830 89
= 821 23606
imp 33832 89
all 33833
imp 33834 89
= 59 23865
imp 33836 89
all 33837
imp 33838 89
imp 33839 938
imp 33758 33840
= 70 4632
imp 33842 89
all 33843
imp 33844 89
all 33841
imp 33846 89
imp 33845 33847
= 70 23606
imp 33849 89
all 33850
imp 33851 89
imp 33848 89
imp 33853 89
imp 33852 33854
mp 33853 5557 5557
intro 33856
intro 33857
mp 33855 5557 33858
intro 33859
dne 33860
mp 33846 5557 5557
intro 33862
intro 33863
mp 33848 33861 33864
intro 33865
dne 33866
spec 33841 17 33867
mp 33835 33868 5557
mp 33831 33869 5557
mp 825 33827 33870
= 59 26091
imp 33872 89
all 33873
imp 33874 89
* 17917 1
= 33876 2954
imp 33877 89
all 33878
imp 33879 89
imp 2400 33880
= 29277 16898
imp 33882 89
all 33883
imp 33884 89
imp 2400 33885
all 33886
spec 3175 127 5557
spec 33887 1 33888
spec 33881 142 33889
imp 3577 3188
imp 3296 33891
= 2565 399
imp 33893 89
all 33894
imp 33895 89
all 33892
imp 33897 89
imp 33896 33898
= 2565 485
imp 33900 89
all 33901
imp 33902 89
imp 33899 89
imp 33904 89
imp 33903 33905
mp 33904 5557 5557
intro 33907
intro 33908
mp 33906 5557 33909
intro 33910
dne 33911
mp 33897 5557 5557
intro 33913
intro 33914
mp 33899 33912 33915
intro 33916
dne 33917
spec 33892 1 33918
= 28612 23606
imp 33920 89
all 33921
imp 33922 89
imp 33880 2400
imp 2764 33924
imp 33885 2400
imp 3305 33926
all 33927
spec 2527 127 5557
spec 33928 1 33929
spec 33925 399 33930
mp 2361 33931 5557
= 1 2986
refl 821
law 33934
subst 33933 821 5 5557 33935
mp 33852 5557 5557
intro 33937
intro 33938
mp 33855 5557 33939
intro 33940
dne 33941
subst 33758 5 821 33936 33942
mp 33923 33932 33943
mp 3577 33919 33944
= 28612 4632
imp 33946 89
all 33947
imp 33948 89
spec 33925 262 33930
mp 2361 33950 5557
mp 33845 5557 5557
intro 33952
intro 33953
mp 33848 33861 33954
intro 33955
dne 33956
subst 33839 5 821 33936 33957
mp 33949 33951 33958
mp 3188 33945 33959
mp 894 33890 33960
subst 33875 821 5 5557 33961
mp 33819 33871 33962
mp 33815 5557 33963
intro 33964
gen 33965
mp 2364 33810 33966
intro 33967
dne 33968
mp 33775 5557 33969
intro 33970
gen 33971
mp 33753 33771 33972
intro 33973
dne 33974
mp 3212 5557 33975
intro 33976
= 1 3208
= 584 0
spec 49 17 5557
subst 33979 0 5 26850 33980
refl 18920
law 33982
subst 33978 18920 0 33981 33983
spec 102 1 5557
subst 2400 0 18920 33984 33985
mp 3212 5557 33986
intro 33987
mp 3485 33977 33988
intro 33989
dne 33990
intro 33991
intro 33992
intro 33993
gen 33994
gen 33995
gen 33996
gen 33997
gen 33998
mp 3220 33726 33999
intro 34000
* 3080 1
= 34002 161
imp 34003 89
all 34004
imp 34005 89
spec 34004 1 5557
* 3080 5
= 34008 1
* 142 163
= 34010 2306
refl 28610
law 34012
subst 34011 70 5 5557 34013
= 1 34010
= 34010 1
subst 34011 70 2639 33669 34013
subst 34016 33106 33087 33141 34017
subst 34015 28610 33087 34018 34013
* 23810 5
= 34020 1
* 17 584
* 127 24827
= 34023 1
* 2639 127
* 5127 1
* 5 821
= 34026 34027
spec 85 17 24839
spec 34028 127 34029
* 70 127
* 163 142
= 34032 4537
refl 34031
law 34034
subst 34033 70 2639 33669 34035
= 1 34032
spec 28615 1 28616
spec 24854 127 34038
subst 34037 34031 34022 34039 34035
subst 34024 34031 34025 34036 34040
subst 34024 34025 33087 34030 34041
* 127 2986
= 34043 821
refl 28588
law 34045
subst 34044 821 584 33126 34046
spec 28630 1 28631
subst 34021 28588 34022 34047 34048
subst 34021 34022 33087 34042 34049
= 34008 64
refl 2519
law 34052
subst 34051 875 3208 25199 34053
subst 34009 28587 33087 34050 34054
subst 34009 33087 28610 34019 34055
subst 34009 28610 163 34014 34056
mp 2520 34007 34057
intro 34058
mp 34006 5557 34059
intro 34060
gen 34061
mp 2399 5557 34062
intro 34063
dne 34064
intro 34065
gen 34066
gen 34067
gen 34068
mp 3176 34001 34069
intro 34070
= 25 17
imp 34072 89
all 34073
imp 34074 89
imp 894 2906
all 34076
imp 34077 89
imp 851 34078
imp 34079 89
imp 34080 89
imp 1004 34081
imp 34082 89
imp 34083 89
all 34084
imp 34085 89
imp 18737 34086
imp 5657 3166
all 34088
spec 3169 5 5557
spec 34089 5 34090
spec 34087 1 34091
spec 107 5 5557
mp 34075 34092 34093
gen 34094
gen 34095
mp 3172 34071 34096
intro 34097
= 25 283
imp 34099 89
all 34100
imp 34101 89
imp 34102 3166
all 34103
all 34104
imp 3169 34105
all 34106
= 25 0
imp 34108 89
all 34109
imp 34110 89
imp 34111 3166
all 34112
all 34113
ind 3169
imp 938 2845
all 34116
imp 34117 89
imp 92 34118
imp 34119 89
imp 34120 89
imp 851 34121
imp 34122 89
spec 3164 1 5557
= 70 17
imp 34125 89
all 34126
imp 34127 89
imp 938 938
imp 851 34129
all 34130
imp 34131 89
imp 34128 34132
imp 34133 89
imp 34134 89
imp 2400 34135
imp 34136 89
spec 2843 5 5557
mp 34111 34138 5557
subst 2336 5 0 34139 6457
spec 2853 1 5557
subst 34137 0 5 34140 34141
mp 34123 34124 34142
intro 34143
intro 34144
gen 34145
gen 34146
mp 34114 34115 34147
imp 2262 4882
= 2871 17
imp 34150 89
all 34151
imp 34152 89
imp 34153 89
imp 945 34154
imp 34155 89
imp 1000 34156
imp 34157 89
imp 34149 34158
imp 34159 89
imp 34160 89
all 34161
spec 2904 1 5557
spec 2903 5 34163
imp 3157 89
all 34165
imp 34166 89
imp 3038 89
all 34168
= 25 262
imp 34170 89
all 34171
imp 34172 89
imp 34173 3166
imp 31239 3166
all 34175
spec 34176 1 5557
spec 34174 17 34177
= 7 260
imp 34179 89
all 34180
imp 34181 89
spec 834 127 16476
= 128 260
imp 34184 89
all 34185
imp 34186 89
spec 26272 283 26277
mp 34157 5557 5557
intro 34189
intro 34190
mp 34159 5557 34191
intro 34192
dne 34193
imp 31391 89
= 2 127
imp 34196 89
all 34197
imp 34198 89
spec 24636 17 24637
spec 112 17 5557
mp 34199 34200 34201
subst 206 0 17 5557 24642
mp 2262 5557 34203
intro 34204
mp 34195 34202 34205
mp 1000 34194 34206
mp 34155 34207 19080
intro 34208
dne 34209
mp 945 34188 34210
mp 34187 34211 5557
mp 34182 34183 34212
mp 890 34178 34213
imp 3188 3022
all 34215
imp 34216 89
imp 1004 34217
imp 34218 89
imp 34219 89
imp 894 34220
imp 34221 89
imp 34222 89
all 34223
imp 34224 89
spec 34223 1 5557
= 17 127
imp 1288 34227
+ 2565 127
= 34229 142
imp 34230 89
all 34231
imp 34232 89
imp 34233 89
imp 3079 34234
imp 34235 89
imp 10226 34236
imp 34237 89
imp 34228 34238
imp 34239 89
imp 3188 851
imp 1004 34241
all 34242
imp 34243 89
imp 894 34244
imp 34245 89
imp 34246 89
imp 938 34247
imp 34248 89
imp 34249 34222
imp 34240 34250
= 5 142
imp 3304 34252
+ 2765 17
= 34254 262
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
imp 611 34259
imp 34260 89
imp 10681 34261
imp 34262 89
imp 34253 34263
imp 34264 89
imp 3577 851
imp 938 34266
all 34267
imp 34268 89
imp 3188 34269
imp 34270 89
imp 34271 89
imp 851 34272
imp 34273 89
imp 3577 34241
all 34275
imp 34276 89
imp 894 34277
imp 34278 89
imp 34279 89
imp 3188 34280
imp 34281 89
imp 34274 34282
imp 34265 34283
all 34284
imp 5149 3132
= 20218 127
imp 34287 89
all 34288
imp 34289 89
imp 34290 89
imp 536 34291
imp 34292 89
imp 5148 34293
imp 34294 89
imp 34286 34295
imp 34296 89
imp 3296 851
imp 938 34298
all 34299
imp 34300 89
imp 3577 34301
imp 34302 89
imp 34303 89
imp 851 34304
imp 34305 89
imp 3296 2915
all 34307
imp 34308 89
imp 938 34309
imp 34310 89
imp 34311 89
imp 3577 34312
imp 34313 89
imp 34306 34314
imp 34297 34315
all 34316
all 34317
spec 3162 127 5557
spec 34318 17 34319
spec 34285 5 34320
spec 34251 1 34321
mp 3149 34322 5557
mp 3038 34323 5557
mp 3157 34226 34324
intro 34325
mp 34225 5557 34326
intro 34327
gen 34328
mp 34169 34214 34329
intro 34330
dne 34331
mp 34167 5557 34332
intro 34333
gen 34334
mp 34162 34164 34335
intro 34336
dne 34337
mp 3166 5557 34338
intro 34339
subst 34137 0 5 26850 34141
mp 34123 34124 34341
intro 34342
mp 3166 5557 34343
intro 34344
mp 3485 34340 34345
intro 34346
dne 34347
intro 34348
gen 34349
gen 34350
intro 34351
gen 34352
mp 34107 34148 34353
mp 3170 34098 34354
intro 34355
imp 894 34241
all 34357
imp 34358 89
imp 894 34359
imp 34360 89
imp 34361 89
imp 1004 34362
imp 34363 89
imp 34364 34222
imp 3188 2906
all 34366
imp 34367 89
imp 851 34368
imp 34369 89
imp 34370 89
imp 894 34371
imp 34372 89
imp 938 34241
all 34374
imp 34375 89
imp 894 34376
imp 34377 89
imp 34378 89
imp 851 34379
imp 34380 89
imp 34373 34381
all 34382
spec 2926 17 5557
spec 34383 127 34384
spec 34365 1 34385
+ 142 2565
= 2964 34387
imp 34388 89
all 34389
imp 34390 89
imp 34391 89
all 34392
imp 34393 89
+ 142 16898
+ 262 2765
= 34395 34396
imp 34397 89
all 34398
imp 34399 89
imp 34400 89
all 34401
imp 34402 89
imp 34249 34364
imp 34403 34404
+ 262 5183
+ 127 3350
= 34406 34407
imp 34408 89
all 34409
imp 34410 89
imp 34411 89
all 34412
imp 34413 89
imp 894 34266
all 34415
imp 34416 89
imp 3188 34417
imp 34418 89
imp 34419 89
imp 1004 34420
imp 34421 89
imp 34422 34274
imp 34414 34423
all 34424
+ 142 16628
+ 127 5515
= 34426 34427
imp 34428 89
all 34429
imp 34430 89
imp 34431 89
all 34432
imp 34433 89
imp 1004 34298
all 34435
imp 34436 89
imp 3577 34437
imp 34438 89
imp 34439 89
imp 938 34440
imp 34441 89
imp 34442 34306
imp 34434 34443
all 34444
all 34445
spec 3043 127 5557
spec 34446 5 34447
spec 34425 17 34448
spec 34405 1 34449
imp 1288 2869
= 19260 142
imp 34452 89
all 34453
imp 34454 89
imp 34455 89
imp 3089 34456
imp 34457 89
imp 10226 34458
imp 34459 89
imp 34451 34460
imp 34461 89
+ 17 16898
= 34463 34396
imp 34464 89
all 34465
imp 34466 89
imp 34467 89
all 34468
imp 34469 89
imp 34462 34470
+ 399 821
= 2942 34472
imp 34473 89
all 34474
imp 34475 89
imp 34476 89
all 34477
imp 34478 89
imp 19215 34479
all 34480
spec 3130 17 5557
spec 34481 127 34482
spec 34471 5 34483
mp 3149 34484 5557
mp 34394 34450 34485
mp 3038 34486 5557
mp 3030 34386 34487
intro 34488
intro 34489
gen 34490
gen 34491
gen 34492
gen 34493
mp 3163 34356 34494
intro 34495
imp 3048 5042
imp 34497 89
imp 34498 89
all 34499
imp 34500 89
imp 1000 34501
imp 34502 89
imp 4981 34503
imp 34504 89
imp 34505 89
all 34506
= 2855 262
imp 34508 89
imp 945 34509
imp 34510 89
imp 34511 89
all 34512
imp 34513 89
imp 599 34514
imp 34515 89
imp 3066 34516
imp 34517 89
imp 34518 89
all 34519
imp 34520 89
spec 3074 17 5557
spec 34521 5 34522
+ 262 2306
= 2987 34524
imp 34525 89
all 34526
imp 34527 89
imp 34528 89
all 34529
imp 34530 89
spec 34529 1 5557
+ 5 70
+ 127 20533
= 34533 34534
spec 3122 0 5557
= 2942 1
+ 163 17
= 34538 1
* 127 0
+ 142 34540
= 1 34541
= 34541 1
= 34541 143
refl 34534
law 34545
subst 34544 20533 0 20535 34546
subst 34543 14106 127 14113 34547
subst 34542 34534 127 34548 34546
= 5 127
imp 2262 34550
+ 821 17
= 34552 142
imp 34553 89
all 34554
imp 34555 89
imp 34556 89
imp 1150 34557
imp 34558 89
imp 1000 34559
imp 34560 89
imp 34551 34561
imp 34562 89
= 162 262
imp 34564 89
imp 3089 34565
imp 34566 89
imp 34567 89
all 34568
imp 34569 89
imp 886 34570
imp 34571 89
imp 2349 34572
imp 34573 89
imp 19245 5041
imp 34574 34575
spec 19274 1 19303
spec 34576 5 34577
mp 34505 34578 5557
mp 34563 34579 5557
subst 34539 127 34534 34549 34580
+ 2639 5
= 1 34538
= 34538 42
refl 2889
law 34585
subst 34584 70 2639 33669 34586
subst 34583 2889 34582 34587 34586
+ 5 2639
spec 14987 2639 14988
= 2942 25
refl 34533
law 34592
subst 34591 70 2639 33669 34593
subst 34537 34589 34582 34590 34594
subst 34537 34582 2889 34588 34595
subst 34537 2889 34534 34581 34596
mp 34535 34536 34597
intro 34598
mp 3124 34532 34599
intro 34600
mp 34531 5557 34601
intro 34602
gen 34603
mp 34507 34523 34604
intro 34605
dne 34606
intro 34607
gen 34608
gen 34609
gen 34610
mp 3131 34496 34611
intro 34612
imp 19245 3053
imp 19232 34614
imp 886 34615
imp 19271 3094
imp 19258 34617
imp 10226 34618
all 34619
imp 19297 17365
imp 19285 34621
imp 1000 34622
all 34623
all 34624
spec 3112 127 5557
spec 34625 17 34626
spec 34620 5 34627
spec 34616 1 34628
mp 1000 34629 34206
mp 3060 34630 5557
mp 2882 34631 5557
mp 2858 34632 19072
intro 34633
dne 34634
mp 2856 5557 34635
intro 34636
mp 2870 5557 5557
intro 34638
intro 34639
mp 2881 5557 34640
intro 34641
dne 34642
mp 2262 34643 5557
spec 3 1 5557
= 875 1
spec 49 5 5557
= 875 2639
subst 34648 17 0 5557 26312
subst 34646 29029 0 34647 34649
subst 18937 69 0 34650 18939
subst 18919 2 1 34645 34651
subst 18919 1 127 34644 34652
mp 2856 5557 34653
intro 34654
mp 2305 34637 34655
intro 34656
dne 34657
intro 34658
intro 34659
gen 34660
gen 34661
gen 34662
gen 34663
mp 3119 34613 34664
intro 34665
mp 3057 5557 5557
intro 34667
intro 34668
mp 3059 5557 34669
intro 34670
dne 34671
mp 1000 34672 5557
= 965 142
imp 34674 89
imp 3137 34675
imp 34676 89
= 3138 262
imp 34678 89
all 34679
imp 34680 89
imp 34681 89
imp 3137 34682
imp 34683 89
imp 3079 34679
imp 34685 89
= 22043 399
imp 34687 89
imp 18197 34688
imp 34689 89
imp 3132 89
imp 13803 34691
= 26292 262
imp 34693 89
imp 1018 34694
imp 34695 89
= 423 399
imp 34697 89
all 34698
imp 34699 89
+ 3407 17
= 34701 399
imp 34702 89
imp 34700 34703
imp 34704 89
= 18198 399
imp 34706 89
imp 18197 34707
imp 34708 89
imp 27823 3096
imp 34710 89
imp 34709 34711
imp 34705 34712
= 261 485
imp 34714 89
all 34715
imp 34716 89
+ 3448 127
= 34718 485
imp 34719 89
imp 34717 34720
imp 34721 89
= 18228 485
imp 34723 89
imp 18227 34724
imp 34725 89
imp 13803 89
imp 27407 34727
imp 34728 89
imp 34726 34729
imp 34722 34730
all 34731
= 23125 537
imp 34733 89
imp 22225 34734
imp 34735 89
= 5184 537
imp 34737 89
imp 5154 34738
imp 34739 89
imp 27425 3096
imp 34741 89
imp 34740 34742
imp 34736 34743
all 34744
all 34745
= 423 703
imp 34747 89
all 34748
imp 34749 89
+ 9283 17
= 34751 703
imp 34752 89
imp 34750 34753
imp 34754 89
= 17302 703
imp 34756 89
imp 17301 34757
imp 34758 89
imp 34759 3098
imp 34755 34760
all 34761
all 34762
all 34763
= 3081 650
imp 34765 89
imp 3079 34766
imp 34767 89
= 3090 650
imp 34769 89
imp 3089 34770
imp 34771 89
imp 34772 3098
imp 34768 34773
all 34774
all 34775
all 34776
all 34777
spec 3105 262 5557
spec 34778 142 34779
spec 34764 127 34780
spec 34746 5 34781
spec 34732 1 34782
spec 34713 17 34783
mp 34696 34784 5557
mp 34686 34785 5557
mp 3132 5557 5557
intro 34787
intro 34788
mp 34692 34786 34789
intro 34790
dne 34791
subst 34690 5 17 34792 5557
intro 34793
mp 3079 5557 5557
mp 34678 34795 5557
intro 34796
mp 34686 34794 34797
mp 3085 5557 34798
intro 34799
gen 34800
mp 34680 5557 34801
intro 34802
dne 34803
intro 34804
mp 34681 5557 5557
intro 34806
intro 34807
mp 34683 5557 34808
intro 34809
dne 34810
mp 34681 34805 34811
intro 34812
mp 3137 5557 5557
intro 34814
intro 34815
mp 34683 5557 34816
intro 34817
dne 34818
mp 3137 34813 34819
intro 34820
imp 2348 34252
imp 886 34684
imp 34823 89
imp 34822 34824
mp 34823 5557 5557
intro 34826
intro 34827
mp 34825 5557 34828
intro 34829
dne 34830
mp 886 34831 5557
mp 34684 34821 34832
intro 34833
mp 3050 5557 5557
intro 34835
intro 34836
mp 3052 5557 34837
intro 34838
dne 34839
mp 3050 34834 34840
intro 34841
mp 3048 5557 5557
intro 34843
intro 34844
mp 3052 5557 34845
intro 34846
dne 34847
mp 3048 34842 34848
intro 34849
mp 3053 34850 5557
mp 34677 5557 34851
intro 34852
gen 34853
mp 3055 34673 34854
intro 34855
dne 34856
intro 34857
intro 34858
intro 34859
gen 34860
gen 34861
gen 34862
gen 34863
mp 3113 34666 34864
intro 34865
= 246 283
imp 34867 89
all 34868
imp 34869 89
= 246 260
imp 34871 89
all 34872
imp 34873 89
imp 18542 250
imp 34874 34875
spec 5624 183 5625
spec 34876 142 34877
spec 15720 17 15721
mp 34199 34879 34201
mp 34870 34878 34880
intro 34795
intro 34882
mp 3084 5557 34883
intro 34884
dne 34885
mp 3079 34881 34886
mp 10226 21941 34887
= 142 17
imp 2821 89
imp 34889 34890
imp 34891 89
= 261 6
imp 34893 89
all 34894
imp 34895 89
* 208 142
+ 34897 127
= 34898 399
imp 34899 89
imp 34896 34900
imp 34901 89
* 208 17
+ 34903 5
= 34904 399
imp 34905 89
imp 188 34906
imp 34907 89
= 128 262
imp 34909 89
all 34910
imp 34911 89
= 8 399
imp 34913 89
all 34914
imp 34915 89
imp 34916 13888
imp 7116 34917
spec 229 142 5557
spec 34918 17 34919
= 423 183
imp 34921 89
all 34922
imp 34923 89
* 6 127
+ 34925 17
= 34926 485
+ 58 142
= 34928 485
imp 34929 890
imp 34927 34930
imp 34924 34931
+ 655 127
= 34933 537
+ 1542 262
= 34935 537
imp 34936 219
imp 34934 34937
imp 2045 34938
all 34939
+ 3639 142
= 34941 703
= 289 703
imp 34943 219
imp 34942 34944
imp 1711 34945
all 34946
all 34947
= 269 650
= 272 650
imp 34950 219
imp 34949 34951
imp 267 34952
all 34953
all 34954
all 34955
= 269 1221
= 272 1221
imp 34958 219
imp 34957 34959
imp 267 34960
all 34961
all 34962
all 34963
all 34964
spec 281 399 5557
spec 34965 1 34966
spec 34956 5 34967
spec 34948 127 34968
spec 34940 17 34969
spec 34932 142 34970
mp 188 34971 5557
mp 34905 34972 5557
mp 34899 34973 5557
mp 17916 34920 34974
= 674 183
imp 34976 89
all 34977
imp 34978 89
* 6 262
+ 34980 142
= 34981 485
+ 58 17
= 34983 485
imp 34984 34916
imp 34982 34985
imp 34979 34986
= 5559 283
imp 34988 89
all 34989
imp 34990 89
+ 655 262
= 34992 537
+ 1542 127
= 34994 537
imp 34995 219
imp 34993 34996
imp 34991 34997
all 34998
= 1283 260
imp 35000 89
all 35001
imp 35002 89
+ 3639 399
= 35004 703
imp 35005 34944
imp 35003 35006
all 35007
all 35008
spec 34956 127 34967
spec 35009 5 35010
spec 34999 142 35011
spec 34987 17 35012
mp 34896 35013 5557
mp 34899 35014 5557
mp 34905 35015 5557
mp 34912 34975 35016
mp 34889 5557 35017
+ 34897 5
= 34898 35019
= 14862 42
imp 35021 34889
= 14197 13
imp 35023 27407
all 35024
spec 46 127 5557
spec 35025 5 35026
spec 35022 34897 35027
= 34981 1
= 485 1
= 34926 34983
subst 4193 142 17 35017 10269
refl 34904
law 35033
subst 35031 17 142 35032 35034
= 1 34926
subst 35036 34904 399 5557 35034
subst 35030 34904 35019 35035 35037
subst 35029 399 35019 35038 5557
mp 35020 35028 35039
mp 2821 35018 35040
intro 35041
intro 35042
mp 34905 5557 5557
intro 35044
intro 35045
mp 34907 5557 35046
intro 35047
dne 35048
mp 34905 35043 35049
intro 35050
mp 188 5557 5557
intro 35052
intro 35053
mp 34907 5557 35054
intro 35055
dne 35056
mp 188 35051 35057
intro 35058
+ 584 17
= 35060 485
imp 35061 89
imp 18560 35062
imp 35063 89
subst 35064 262 208 5557 5557
mp 34908 35059 35065
intro 35066
mp 34899 5557 5557
intro 35068
intro 35069
mp 34901 5557 35070
intro 35071
dne 35072
mp 34899 35067 35073
intro 35074
mp 34896 5557 5557
intro 35076
intro 35077
mp 34901 5557 35078
intro 35079
dne 35080
mp 34896 35075 35081
intro 35082
* 1 262
+ 35084 142
= 35085 485
imp 35086 89
imp 17253 35087
imp 35088 89
subst 35089 262 208 5557 5557
mp 34902 35083 35090
mp 34892 5557 35091
intro 35092
gen 35093
mp 21940 34888 35094
intro 35095
dne 35096
intro 35097
intro 35098
gen 35099
gen 35100
gen 35101
gen 35102
gen 35103
gen 35104
mp 3106 34866 35105
intro 35106
= 2855 142
imp 35108 89
imp 945 35109
imp 35110 89
imp 35111 89
all 35112
imp 35113 89
imp 35114 89
all 35115
imp 35116 89
imp 250 35117
spec 2867 5 5557
spec 35118 1 35119
mp 250 35120 29080
imp 34507 89
imp 18777 89
all 35123
imp 35124 89
spec 35123 5 5557
imp 3053 19232
imp 3094 19258
all 35128
imp 17365 19285
all 35130
all 35131
spec 3064 127 5557
spec 35132 17 35133
spec 35129 5 35134
spec 35127 1 35135
mp 2859 35136 5557
mp 3060 35126 35137
intro 35138
mp 35125 5557 35139
intro 35140
gen 35141
mp 2861 5557 35142
intro 35143
dne 35144
mp 35122 5557 35145
intro 35146
gen 35147
mp 2864 35121 35148
intro 35149
dne 35150
mp 3073 5557 35151
intro 35152
imp 206 646
* 5 0
+ 35155 1
= 35156 17
imp 35157 89
imp 256 35158
imp 35159 89
imp 35160 89
all 35161
imp 35162 89
imp 250 35163
imp 35164 89
imp 35154 35165
imp 35166 89
spec 3071 0 5557
mp 35154 5557 27885
dne 26322
intro 35170
mp 35164 35169 35171
intro 35172
mp 35167 35168 35173
intro 35174
mp 3073 5557 35175
intro 35176
mp 207 35153 35177
intro 35178
dne 35179
gen 35180
gen 35181
mp 3075 35107 35182
intro 35183
= 246 183
imp 35185 89
all 35186
imp 35187 89
imp 201 250
imp 35188 35189
spec 5624 208 5625
spec 35190 17 35191
spec 15720 1 15721
mp 112 35193 29075
mp 455 35192 35194
mp 945 35195 19083
mp 1000 31392 35196
mp 31391 35197 31396
intro 35198
dne 35199
intro 35200
mp 2263 5557 35201
spec 3054 1 5557
mp 2859 35203 5557
intro 35204
intro 35205
mp 3057 35202 35206
intro 35207
intro 35208
gen 35209
gen 35210
gen 35211
gen 35212
mp 3065 35184 35213
intro 35214
+ 127 69
+ 0 70
= 35216 35217
imp 35218 89
all 35219
imp 35220 89
imp 35221 89
all 35222
imp 35223 89
spec 2952 1 5557
spec 2951 5 35225
+ 142 69
= 35227 35217
imp 35228 89
all 35229
imp 35230 89
imp 35231 89
all 35232
imp 35233 89
+ 142 70
= 35216 35235
imp 35236 89
all 35237
imp 35238 89
imp 35239 89
all 35240
imp 35241 89
+ 142 163
+ 262 821
= 35243 35244
imp 35245 89
all 35246
imp 35247 89
imp 35248 89
all 35249
imp 35250 89
+ 262 163
+ 17 821
= 35252 35253
imp 35254 89
all 35255
imp 35256 89
imp 35257 89
all 35258
imp 35259 89
= 35243 35253
imp 35261 89
all 35262
imp 35263 89
imp 35264 89
all 35265
imp 35266 89
imp 35260 35267
imp 35251 35268
+ 262 2986
= 35270 2997
imp 35271 89
all 35272
imp 35273 89
imp 35274 89
all 35275
imp 35276 89
= 35270 2988
imp 35278 89
all 35279
imp 35280 89
imp 35281 89
all 35282
imp 35283 89
imp 2995 35284
imp 35277 35285
all 35286
spec 2984 1 5557
spec 2983 5 35288
spec 35287 17 35289
spec 35269 0 35290
+ 127 70
= 35227 35292
imp 35293 89
all 35294
imp 35295 89
imp 35296 89
all 35297
imp 35298 89
= 2942 35244
imp 35300 89
all 35301
imp 35302 89
imp 35303 89
all 35304
imp 35305 89
imp 35260 35306
spec 3007 1 5557
spec 3006 17 35308
spec 35307 5 35309
= 70 262
imp 35311 89
all 35312
imp 35313 89
+ 262 16898
+ 17 2765
= 35315 35316
imp 35317 89
all 35318
imp 35319 89
imp 35320 89
all 35321
imp 35322 89
imp 35323 35260
imp 35314 35324
= 821 399
imp 35326 89
all 35327
imp 35328 89
+ 127 5183
+ 17 3350
= 35330 35331
imp 35332 89
all 35333
imp 35334 89
imp 35335 89
all 35336
imp 35337 89
imp 35338 2995
imp 35329 35339
all 35340
spec 3017 1 5557
spec 3016 127 35342
spec 35341 17 35343
spec 35325 5 35344
mp 3027 5557 5557
intro 35346
intro 35347
mp 3029 5557 35348
intro 35349
dne 35350
mp 1004 5557 5557
intro 35352
intro 35353
mp 3026 35351 35354
intro 35355
dne 35356
mp 1004 35345 35357
mp 2963 35358 5557
mp 35299 35310 35359
mp 35242 35291 35360
spec 3020 1 5557
spec 3019 17 35362
mp 938 5557 5557
intro 35364
intro 35365
mp 3029 5557 35366
intro 35367
dne 35368
mp 938 35363 35369
mp 35234 35361 35370
mp 35224 35226 35371
mp 851 5557 35372
mp 1004 5557 35357
imp 3188 938
imp 894 35375
all 35376
imp 35377 89
imp 35314 35378
imp 35379 89
imp 35380 89
imp 33681 35381
mp 35380 5557 5557
intro 35383
intro 35384
mp 35382 5557 35385
intro 35386
dne 35387
mp 35377 5557 5557
intro 35389
intro 35390
mp 35379 35388 35391
intro 35392
dne 35393
spec 35376 1 35394
+ 262 69
= 35396 35217
imp 35397 89
all 35398
imp 35399 89
imp 35400 89
all 35401
imp 35402 89
spec 2951 127 35225
= 35396 35235
imp 35405 89
all 35406
imp 35407 89
imp 35408 89
all 35409
imp 35410 89
+ 399 163
= 35412 35244
imp 35413 89
all 35414
imp 35415 89
imp 35416 89
all 35417
imp 35418 89
= 35412 35253
imp 35420 89
all 35421
imp 35422 89
imp 35423 89
all 35424
imp 35425 89
imp 35260 35426
imp 35419 35427
+ 485 2986
= 35429 2997
imp 35430 89
all 35431
imp 35432 89
imp 35433 89
all 35434
imp 35435 89
= 35429 2988
imp 35437 89
all 35438
imp 35439 89
imp 35440 89
all 35441
imp 35442 89
imp 2995 35443
imp 35436 35444
all 35445
spec 2983 127 35288
spec 35446 17 35447
spec 35428 0 35448
+ 262 70
= 35227 35450
imp 35451 89
all 35452
imp 35453 89
imp 35454 89
all 35455
imp 35456 89
spec 35307 127 35309
= 70 399
imp 35459 89
all 35460
imp 35461 89
= 34406 35331
imp 35463 89
all 35464
imp 35465 89
imp 35466 89
all 35467
imp 35468 89
imp 35469 35260
imp 35462 35470
= 821 485
imp 35472 89
all 35473
imp 35474 89
+ 127 16628
+ 17 5515
= 35476 35477
imp 35478 89
all 35479
imp 35480 89
imp 35481 89
all 35482
imp 35483 89
imp 35484 2995
imp 35475 35485
all 35486
spec 3016 142 35342
spec 35487 17 35488
spec 35471 127 35489
mp 894 35490 5557
+ 142 2765
= 35315 35492
imp 35493 89
all 35494
imp 35495 89
imp 35496 89
all 35497
imp 35498 89
+ 399 5183
= 35500 35331
imp 35501 89
all 35502
imp 35503 89
imp 35504 89
all 35505
imp 35506 89
+ 17 5183
+ 399 3350
= 35508 35509
imp 35510 89
all 35511
imp 35512 89
imp 35513 89
all 35514
imp 35515 89
imp 35507 35516
+ 17 16628
= 35518 34427
imp 35519 89
all 35520
imp 35521 89
imp 35522 89
all 35523
imp 35524 89
imp 35484 35525
all 35526
spec 3007 142 5557
spec 35527 127 35528
spec 35517 17 35529
mp 35499 35530 5557
mp 34403 35491 35531
mp 35457 35458 35532
mp 35411 35449 35533
mp 938 35363 5557
mp 35234 35534 35535
mp 35403 35404 35536
mp 1004 35395 35537
mp 894 35538 5557
intro 35539
intro 35540
gen 35541
mp 3032 35374 35542
intro 35543
mp 3035 35373 35544
intro 35545
intro 35546
intro 35547
gen 35548
gen 35549
gen 35550
gen 35551
mp 3044 35215 35552
intro 35553
+ 0 2306
= 2987 35555
imp 35556 89
all 35557
imp 35558 89
imp 35559 89
all 35560
imp 35561 89
+ 17 34540
= 35563 2943
imp 35564 89
all 35565
imp 35566 89
spec 35560 0 5557
+ 5 20533
= 35569 35217
spec 35565 1 5557
= 35563 1
+ 0 163
= 1 35573
= 35573 1
+ 0 2639
spec 3 2639 5557
= 35573 2
refl 35217
law 35579
subst 35578 70 2639 33669 35580
subst 35575 35576 2639 35577 35581
subst 35574 35217 2639 35582 35580
subst 29083 2639 35217 35583 33669
subst 3095 70 35217 35584 29096
= 35563 25
refl 35569
law 35587
subst 35586 20533 0 20535 35588
subst 35572 16580 5 17469 35589
subst 35572 5 35217 35585 35590
mp 35570 35571 35591
intro 35592
mp 35567 35568 35593
intro 35594
mp 35562 5557 35595
intro 35596
gen 35597
mp 2399 5557 35598
intro 35599
dne 35600
intro 35601
gen 35602
gen 35603
mp 3021 35554 35604
intro 35605
+ 127 2765
= 34395 35607
imp 35608 89
all 35609
imp 35610 89
imp 35611 89
all 35612
imp 35613 89
+ 142 3350
= 34406 35615
imp 35616 89
all 35617
imp 35618 89
imp 35619 89
all 35620
imp 35621 89
+ 399 16628
+ 262 5515
= 35623 35624
imp 35625 89
all 35626
imp 35627 89
imp 35628 89
all 35629
imp 35630 89
* 485 875
+ 262 35632
= 35633 35615
imp 35634 89
all 35635
imp 35636 89
spec 35629 69 5557
* 399 69
+ 142 35639
+ 127 29278
= 35640 35641
spec 35635 70 5557
= 35633 1
* 16899 5
+ 142 35645
* 5155 17
+ 262 35647
= 35648 1
+ 262 16899
= 35650 1
= 34395 1
+ 127 29277
* 5155 5
+ 142 35654
= 35655 1
* 1 16652
+ 35657 127
* 485 163
+ 142 35659
= 1 35660
= 35660 1
+ 127 35657
spec 17055 35657 17056
= 35660 143
= 35659 1
* 399 2639
* 485 5127
= 35668 1
* 1 16899
* 5 5155
= 35671 59
refl 35670
law 35673
subst 35672 16899 16652 16906 35674
* 16539 17
* 486 1
* 5 3350
= 35677 35678
spec 85 399 24839
spec 35679 17 35680
* 2765 17
* 5183 127
= 35683 584
refl 35682
law 35685
subst 35684 2765 16539 16613 35686
= 1 35683
spec 31022 1 31023
spec 29251 17 35689
subst 35688 35682 35667 35690 35686
subst 35669 35682 35676 35687 35691
subst 35669 35676 35670 35681 35692
subst 35669 35670 35657 35675 35693
= 35659 3350
refl 29278
law 35696
subst 35695 70 2639 33669 35697
subst 35666 35667 35657 35694 35698
refl 35641
law 35700
subst 35665 29278 35657 35699 35701
subst 35662 35663 35658 35664 35702
subst 35661 35641 35658 35703 35701
= 35655 143
= 35654 1
* 16669 5
= 35707 1
* 17 16539
* 127 486
= 35710 1
* 2639 399
spec 34028 399 34029
* 70 399
* 163 485
= 35715 16570
refl 35714
law 35717
subst 35716 70 2639 33669 35718
= 1 35715
spec 24854 399 34038
subst 35720 35714 35709 35721 35718
subst 35711 35714 35712 35719 35722
subst 35711 35712 35657 35713 35723
* 127 5183
= 35725 821
refl 29264
law 35727
subst 35726 2765 16539 16613 35728
spec 31006 1 31007
subst 35708 29264 35709 35729 35730
subst 35708 35709 35657 35724 35731
= 35654 64
refl 29277
law 35734
subst 35733 16899 16652 16906 35735
subst 35706 29263 35657 35732 35736
refl 35653
law 35738
subst 35705 29277 35657 35737 35739
subst 35656 35663 35658 35664 35740
subst 35656 35658 35641 35704 35741
+ 142 64
= 34395 35743
= 1 5155
refl 16899
law 35746
subst 35745 16899 262 5557 35747
refl 2956
law 35749
subst 35744 262 16899 35748 35750
subst 35652 35653 35641 35742 35751
subst 35651 2956 35641 35752 5557
+ 262 2639
= 35648 35754
refl 35646
law 35756
subst 35755 16899 262 5557 35757
subst 35649 2955 35641 35753 35758
+ 30825 142
= 1 35648
+ 142 30825
spec 14198 30825 14199
= 35648 2618
= 35647 1
* 16652 5
* 16669 17
= 35767 1
* 17 400
* 127 16668
= 35770 1
= 1 29184
spec 28611 399 28617
subst 35772 29181 35769 35773 30945
subst 35771 29181 30941 30946 35774
subst 35771 30941 30825 30942 35775
* 17 16898
* 127 5169
= 35778 821
refl 35777
law 35780
subst 35779 16898 400 16912 35781
spec 31006 5 31007
subst 35768 35777 35769 35782 35783
subst 35768 35769 30825 35776 35784
= 35647 2639
refl 35645
law 35787
subst 35786 16899 16652 16906 35788
subst 35765 35766 30825 35785 35789
subst 35764 35645 30825 35790 35757
subst 35649 35762 35760 35763 35791
subst 35761 35646 35760 35792 35757
= 35633 2618
= 35632 1
= 35632 3350
refl 35639
law 35797
subst 35796 69 18920 18926 35798
subst 35795 30981 30825 31116 35799
refl 35640
law 35801
subst 35794 35639 30825 35800 35802
subst 35644 35762 35760 35763 35803
subst 35644 35760 35646 35793 35804
subst 35644 35646 35641 35759 35805
mp 35642 35643 35806
intro 35807
mp 35637 35638 35808
intro 35809
mp 35631 5557 35810
intro 35811
gen 35812
mp 2959 5557 35813
intro 35814
dne 35815
mp 35622 5557 35816
intro 35817
gen 35818
mp 2962 5557 35819
intro 35820
dne 35821
mp 35614 5557 35822
intro 35823
gen 35824
mp 3011 5557 35825
intro 35826
dne 35827
intro 35828
intro 35829
gen 35830
gen 35831
gen 35832
gen 35833
mp 3018 35606 35834
intro 35835
spec 34401 1 5557
= 2988 2987
spec 34389 5 5557
+ 142 17917
= 1 35840
refl 2987
law 35842
subst 35841 2987 2988 5557 35843
mp 35838 35839 35844
intro 35845
mp 34391 35837 35846
intro 35847
mp 34403 5557 35848
intro 35849
gen 35850
mp 2991 5557 35851
intro 35852
dne 35853
mp 34394 5557 35854
intro 35855
gen 35856
mp 2994 5557 35857
intro 35858
dne 35859
intro 35860
gen 35861
gen 35862
gen 35863
mp 3008 35836 35864
intro 35865
= 35315 35607
imp 35867 89
all 35868
imp 35869 89
imp 35870 89
all 35871
imp 35872 89
= 35500 35615
imp 35874 89
all 35875
imp 35876 89
imp 35877 89
all 35878
imp 35879 89
+ 485 16628
= 35881 35624
imp 35882 89
all 35883
imp 35884 89
imp 35885 89
all 35886
imp 35887 89
+ 537 17597
+ 399 8606
= 35889 35890
imp 35891 89
all 35892
imp 35893 89
imp 35894 89
all 35895
imp 35896 89
* 537 148
+ 485 35898
= 35899 35624
imp 35900 89
all 35901
imp 35902 89
spec 35895 150 5557
* 485 150
+ 399 35905
+ 142 16917
= 35906 35907
spec 35901 25 5557
= 35899 1
+ 399 5155
+ 35911 5183
+ 485 17659
+ 35913 6020
= 35914 1
+ 262 5169
+ 35916 5183
+ 399 9283
+ 35918 6020
= 35919 1
+ 34406 5169
+ 399 6020
+ 35922 9283
= 35923 1
+ 35615 5169
+ 262 16628
+ 35926 9283
= 35927 1
+ 16668 142
+ 16570 35929
* 537 150
+ 262 35931
= 1 35932
= 35932 1
+ 16570 16668
+ 142 35935
+ 538 18141
+ 262 35937
= 35938 1
+ 142 16668
+ 16570 35940
+ 262 18141
+ 538 35942
+ 538 1
= 35943 35944
spec 14198 16668 14199
refl 35941
law 35947
subst 35945 35940 35929 35946 35948
+ 262 35944
+ 538 2618
= 35950 35951
spec 14958 16570 14959
spec 35952 16668 35953
subst 35939 35941 35930 35949 35954
= 35932 2618
= 35931 1
* 485 42
* 537 9375
= 35959 1
+ 3350 5169
+ 16628 9283
= 35962 1
+ 16570 5169
+ 538 9283
= 35965 35944
refl 35964
law 35967
subst 35966 5169 16668 29297 35968
= 35962 29588
spec 29295 1 29296
refl 35961
law 35972
subst 35970 3350 16570 35971 35973
subst 35963 35964 35935 35969 35974
* 703 8
+ 17597 8606
= 35976 35977
all 35978
spec 74 485 5557
spec 35979 1 35980
spec 16630 17 35981
subst 35960 35961 35935 35975 35982
= 35931 5515
spec 9412 1 9413
refl 16917
law 35986
subst 35984 25 42 35985 35987
subst 35957 35958 35935 35983 35988
refl 35907
law 35990
subst 35956 16917 35935 35989 35991
subst 35934 35936 35930 35955 35992
subst 35933 35907 35930 35993 35991
+ 16570 142
+ 35995 16668
+ 538 262
+ 35997 18141
= 35998 1
+ 35997 1
= 36000 35951
+ 30897 5
+ 36002 1
+ 30897 8
= 36003 36004
all 36005
spec 23 16570 5557
spec 36006 142 36007
spec 36001 16668 36008
subst 35999 35941 35930 35949 36009
+ 35995 5169
+ 35997 9283
= 36012 36000
refl 36011
law 36014
subst 36013 5169 16668 29297 36015
= 35927 29588
= 35926 1
+ 142 16570
spec 14198 16570 14199
= 35926 2618
refl 35615
law 36022
subst 36021 3350 16570 35971 36023
subst 36018 36019 35995 36020 36024
refl 35925
law 36026
subst 36017 35615 35995 36025 36027
subst 35928 36011 35996 36016 36028
subst 35928 35996 35930 36010 36029
subst 35928 35930 35907 35994 36030
= 35923 29588
refl 35921
law 36033
subst 36032 34406 35615 5557 36034
subst 35924 35925 35907 36031 36035
+ 16668 262
+ 486 36037
= 1 35923
+ 486 262
+ 36040 16668
+ 29302 399
+ 36042 18141
= 36043 1
+ 262 16668
+ 486 36045
+ 399 18141
+ 29302 36047
+ 29302 1
= 36048 36049
spec 21368 16668 21369
refl 36046
law 36052
subst 36050 36045 36037 36051 36053
+ 36042 1
+ 29302 1290
= 36055 36056
+ 30864 5
+ 36058 1
+ 30864 8
= 36059 36060
all 36061
spec 23 486 5557
spec 36062 262 36063
spec 36057 16668 36064
subst 36044 36046 36038 36054 36065
+ 36040 5169
+ 36042 9283
= 36068 36055
refl 36067
law 36070
subst 36069 5169 16668 29297 36071
= 35922 1
+ 262 486
spec 21368 486 21369
= 35922 1290
refl 34406
law 36077
subst 36076 5183 486 29311 36078
subst 36073 36074 36040 36075 36079
subst 36032 34406 36040 36080 36034
subst 35924 36067 36041 36072 36081
subst 35924 36041 36038 36066 36082
subst 36039 35921 36038 36083 36034
+ 36037 486
+ 18141 399
+ 36086 29302
= 36087 1
+ 16668 36040
+ 18141 36049
+ 18141 1
+ 29302 36091
= 36090 36092
* 142 703
+ 36094 8
+ 36094 1
+ 5 36096
= 36095 36097
all 36098
spec 34 16668 5557
spec 36099 486 36100
spec 36093 262 36101
+ 16668 36074
+ 399 29302
+ 18141 36104
= 36105 36091
refl 36103
law 36107
subst 36106 36074 36040 36075 36108
+ 36086 1
+ 18141 1290
= 36110 36111
+ 36094 5
+ 36113 1
= 36114 36095
all 36115
spec 23 16668 5557
spec 36116 262 36117
spec 36112 486 36118
subst 36088 36103 36089 36109 36119
subst 36088 36089 36038 36102 36120
+ 36037 5183
+ 36086 6020
= 36123 36110
refl 36122
law 36125
subst 36124 5183 486 29311 36126
+ 1 6020
= 35919 36128
= 35918 1
= 35918 1290
refl 35916
law 36132
subst 36131 5169 16668 29297 36133
subst 36130 36045 36037 36051 36134
refl 35917
law 36136
subst 36129 35916 36037 36135 36137
subst 35920 36122 36085 36127 36138
subst 35920 36085 36038 36121 36139
subst 35920 36038 35921 36084 36140
subst 35920 35921 35907 36036 36141
= 35914 36128
refl 35912
law 36144
subst 36143 35911 35916 5557 36145
subst 35915 35917 35907 36142 36146
+ 16669 399
+ 486 36148
= 1 35914
+ 36148 486
+ 17404 485
+ 36152 29302
= 36153 1
+ 486 399
+ 16669 36155
+ 17404 36049
+ 29302 17406
= 36157 36158
* 262 703
+ 36160 8
+ 36160 1
+ 5 36162
= 36161 36163
all 36164
spec 34 16669 5557
spec 36165 486 36166
spec 36159 399 36167
+ 399 486
+ 16669 36169
+ 485 29302
+ 17404 36171
= 36172 17406
spec 16548 486 16549
refl 36170
law 36175
subst 36173 36169 36155 36174 36176
+ 36152 1
+ 17404 3306
= 36178 36179
+ 36160 5
+ 36181 1
= 36182 36161
all 36183
spec 23 16669 5557
spec 36184 399 36185
spec 36180 486 36186
subst 36154 36170 36156 36177 36187
subst 36154 36156 36149 36168 36188
+ 36148 5183
+ 36152 6020
= 36191 36178
refl 36190
law 36193
subst 36192 5183 486 29311 36194
= 35913 1
+ 399 16669
spec 16548 16669 16549
= 35913 3306
spec 29295 127 29296
refl 35911
law 36201
subst 36199 5155 16669 36200 36202
subst 36196 36197 36148 36198 36203
subst 36143 35911 36148 36204 36145
subst 35915 36190 36151 36195 36205
subst 35915 36151 36149 36189 36206
subst 36150 35912 36149 36207 36145
+ 486 16669
+ 399 36209
+ 29302 17404
+ 485 36211
= 36212 1
+ 486 36197
+ 485 17404
+ 29302 36215
= 36216 36049
refl 36214
law 36218
subst 36217 36197 36148 36198 36219
+ 485 36049
+ 29302 3306
= 36221 36222
spec 16687 486 16688
spec 36223 16669 36224
subst 36213 36214 36149 36220 36225
= 35899 3306
= 35898 1
* 485 9375
* 537 19506
= 36230 1
+ 5183 5155
+ 6020 17659
= 36233 1
+ 486 5155
+ 29302 17659
= 36236 36049
refl 36235
law 36238
subst 36237 5155 16669 36200 36239
+ 1 17659
= 36233 36241
refl 36232
law 36243
subst 36242 5183 486 29311 36244
subst 36234 36235 36209 36240 36245
* 537 25
+ 6020 5515
= 36247 36248
spec 35979 5 35980
spec 36249 127 36250
subst 36231 36232 36209 36246 36251
= 35898 5515
spec 17055 5 17056
refl 35905
law 36255
subst 36253 150 9375 36254 36256
subst 36228 36229 36209 36252 36257
refl 35906
law 36259
subst 36227 35905 36209 36258 36260
subst 35910 36210 36149 36226 36261
subst 35910 36149 35912 36208 36262
subst 35910 35912 35907 36147 36263
mp 35908 35909 36264
intro 36265
mp 35903 35904 36266
intro 36267
mp 35897 5557 36268
intro 36269
gen 36270
mp 35618 5557 36271
intro 36272
dne 36273
mp 35888 5557 36274
intro 36275
gen 36276
mp 35621 5557 36277
intro 36278
dne 36279
mp 35880 5557 36280
intro 36281
gen 36282
mp 2959 5557 36283
intro 36284
dne 36285
mp 35873 5557 36286
intro 36287
gen 36288
mp 2962 5557 36289
intro 36290
dne 36291
intro 36292
intro 36293
gen 36294
gen 36295
gen 36296
gen 36297
mp 2985 35866 36298
intro 36299
+ 127 161
= 2306 36301
imp 36302 89
all 36303
imp 36304 89
= 2306 161
imp 36306 89
all 36307
imp 36308 89
= 2565 18995
imp 36310 89
all 36311
imp 36312 89
= 2565 142
imp 36314 89
all 36315
imp 36316 89
imp 36313 36317
imp 2569 36318
= 2765 18
imp 36320 89
all 36321
imp 36322 89
imp 36323 27332
imp 2808 36324
all 36325
spec 2940 127 5557
spec 36326 17 36327
spec 36319 163 36328
= 163 163
spec 36307 5 5557
refl 163
law 36332
mp 36330 36331 36333
intro 36334
mp 36309 36329 36335
= 821 2942
spec 36303 1 5557
= 2986 1
= 1 36301
refl 2942
law 36341
subst 36340 2942 2943 5557 36342
+ 0 2986
= 1 36344
= 36344 1
+ 0 584
spec 3 584 5557
= 36344 2
refl 2943
law 36350
subst 36349 821 584 33126 36351
subst 36346 36347 584 36348 36352
subst 36345 2943 584 36353 36351
subst 36339 584 2943 36354 33126
subst 36339 2943 2942 36343 36355
mp 36337 36338 36356
intro 36357
mp 36305 36336 36358
mp 3012 5557 36359
intro 36360
gen 36361
mp 2946 5557 36362
intro 36363
dne 36364
mp 825 5557 36365
intro 36366
gen 36367
mp 2949 5557 36368
intro 36369
dne 36370
intro 36371
gen 36372
gen 36373
mp 2953 36300 36374
intro 36375
= 821 6025
imp 36377 89
all 36378
imp 36379 89
= 2306 17
imp 36381 89
all 36382
imp 36383 89
= 2306 18
imp 36385 89
all 36386
imp 36387 89
imp 36388 2310
imp 36384 36389
spec 26305 1 26306
spec 36390 5 36391
mp 2365 36392 5557
subst 2310 8 13 14989 5557
mp 36380 36393 36394
intro 36395
intro 36396
gen 36397
gen 36398
gen 36399
mp 2941 36376 36400
intro 36401
= 2306 3404
imp 36403 89
all 36404
= 2565 127
imp 36406 89
all 36407
imp 36408 89
= 11744 142
imp 36410 89
all 36411
imp 36412 89
spec 102 142 5557
subst 2808 0 17 31396 36414
intro 36415
= 128 0
imp 36417 89
all 36418
imp 36419 89
spec 2843 17 5557
+ 14088 1
+ 0 142
= 36422 36423
imp 36424 89
all 36425
imp 36426 89
= 23328 9301
imp 36428 89
all 36429
imp 36430 89
imp 36431 14064
= 17128 18
imp 36433 89
all 36434
imp 36435 89
imp 36436 29060
all 36437
spec 181 17 5557
spec 36438 0 36439
spec 36432 127 36440
= 11744 36423
imp 36442 89
all 36443
imp 36444 89
= 36422 648
imp 36446 89
all 36447
imp 36448 89
= 14067 1825
imp 36450 89
all 36451
imp 36452 89
= 13828 5
imp 36454 89
all 36455
imp 36456 89
= 14067 5
imp 36458 89
all 36459
imp 36460 89
imp 36457 36461
imp 36453 36462
= 14081 17
imp 36464 89
all 36465
imp 36466 89
imp 123 14085
imp 36467 36468
all 36469
spec 140 9386 5557
spec 36470 3404 36471
spec 36463 1419 36472
= 9386 3404
= 14088 1
imp 36475 36461
spec 125 9386 5557
spec 36476 3404 36477
spec 17055 17 17056
refl 3404
law 36480
subst 31986 3404 9386 36479 36481
mp 36474 36478 36482
mp 36449 36473 36483
= 143 36423
imp 36485 89
all 36486
imp 36487 89
= 13828 262
imp 36489 89
all 36490
imp 36491 89
imp 9344 36457
imp 36492 36493
= 13841 17
imp 36495 89
all 36496
imp 36497 89
imp 123 13845
imp 36498 36499
all 36500
spec 140 3404 5557
spec 36501 127 36502
spec 36494 1419 36503
mp 36413 36504 5557
= 127 1419
spec 11762 1419 11763
= 1 36423
spec 3 127 5557
refl 1419
law 36510
subst 36508 1419 127 36509 36511
mp 36506 36507 36512
mp 36488 36505 36513
mp 36445 36484 36514
mp 36427 36441 36515
mp 36420 36421 36516
mp 2262 36416 36517
intro 36518
= 11744 2954
imp 36520 89
all 36521
imp 36522 89
= 13828 16899
imp 36524 89
all 36525
imp 36526 89
= 18214 5
imp 36528 89
all 36529
imp 36530 89
imp 36531 36457
imp 36527 36532
spec 36501 2306 36502
spec 36533 127 36534
= 3404 2306
= 648 1
imp 36537 36457
spec 125 3404 5557
spec 36538 2306 36539
= 1 2954
refl 2306
law 36542
subst 36541 2306 3404 5557 36543
mp 36536 36540 36544
mp 36523 36535 36545
all 18598
imp 36547 89
= 18198 17917
imp 36549 89
all 36550
imp 36551 89
= 18214 29236
imp 36553 89
all 36554
imp 36555 89
+ 29236 1
= 36557 5
imp 36558 89
all 36559
imp 36560 89
imp 36561 36531
imp 36556 36562
= 5156 17
imp 36564 89
all 36565
imp 36566 89
= 5156 5
imp 36568 89
all 36569
imp 36570 89
imp 123 36571
imp 36567 36572
all 36573
spec 140 2306 5557
spec 36574 2986 36575
spec 36563 127 36576
= 18214 16898
imp 36578 89
all 36579
imp 36580 89
imp 123 36581
imp 13937 36582
= 5170 5183
imp 36584 89
all 36585
imp 36586 89
imp 123 36587
imp 13948 36588
all 36589
= 17557 163
imp 36591 89
all 36592
imp 36593 89
imp 123 36594
imp 13962 36595
all 36596
all 36597
spec 172 142 5557
spec 36598 142 36599
spec 36590 1 36600
spec 36583 5 36601
mp 13933 36602 13976
imp 855 847
spec 221 5 5557
spec 36604 1 36605
mp 215 36606 5557
mp 219 36603 36607
mp 36552 36577 36608
= 2986 127
= 17917 1
imp 36611 36561
spec 125 2986 5557
spec 36612 127 36613
mp 36610 36614 5557
mp 36548 36609 36615
mp 18609 36546 36616
mp 36413 36519 36617
mp 36409 5557 36618
intro 36619
= 2765 142
imp 36621 89
all 36622
imp 36623 89
spec 36622 1 5557
= 34387 648
+ 1 16898
= 36627 14862
= 16898 142
imp 36628 36629
= 17451 13
= 5169 5
imp 36631 36632
all 36633
spec 46 2565 5557
spec 36634 127 36635
spec 36630 142 36636
= 35315 1
+ 17917 2565
+ 29236 16898
= 36640 1
* 262 25
* 399 150
= 36643 1
= 36643 2765
refl 36642
law 36646
subst 36645 25 5 5557 36647
subst 36644 2954 648 5557 36648
= 1 36643
* 399 128
+ 29236 2765
= 36651 36652
spec 29407 17 29408
spec 36653 1 36654
subst 36650 36642 36639 36655 36647
subst 36641 36642 648 36649 36656
= 35315 36627
= 1 29236
refl 17917
law 36660
subst 36659 17917 142 5557 36661
refl 34387
law 36663
subst 36658 142 17917 36662 36664
subst 36638 36639 648 36657 36665
mp 36626 36637 36666
mp 36406 36625 36667
intro 36668
mp 36624 5557 36669
intro 36670
gen 36671
mp 122 5557 36672
intro 36673
dne 36674
mp 36409 5557 36675
intro 36676
mp 215 36620 36677
intro 36678
dne 36679
mp 36409 5557 36680
intro 36681
gen 36682
mp 36405 5557 36683
intro 36684
dne 36685
mp 36384 5557 36686
intro 36687
gen 36688
mp 824 5557 36689
intro 36690
dne 36691
intro 36692
intro 36693
gen 36694
gen 36695
gen 36696
mp 2936 36402 36697
intro 36698
mp 2911 5557 5557
intro 36700
intro 36701
mp 2913 5557 36702
intro 36703
dne 36704
mp 851 5557 5557
intro 36706
intro 36707
mp 2910 36705 36708
intro 36709
dne 36710
mp 851 5557 36711
mp 2913 5557 35366
intro 36713
dne 36714
mp 938 5557 36715
imp 1004 938
imp 894 36717
all 36718
imp 36719 89
imp 26348 36720
imp 36721 89
imp 36722 89
imp 33681 36723
mp 36722 5557 5557
intro 36725
intro 36726
mp 36724 5557 36727
intro 36728
dne 36729
mp 36719 5557 5557
intro 36731
intro 36732
mp 36721 36730 36733
intro 36734
dne 36735
spec 36718 1 36736
mp 1004 36737 5557
mp 938 36738 5557
intro 36739
intro 36740
gen 36741
mp 2917 36716 36742
intro 36743
mp 2920 36712 36744
intro 36745
intro 36746
gen 36747
gen 36748
gen 36749
mp 2927 36699 36750
intro 36751
imp 19203 89
imp 19245 89
all 36754
imp 36755 89
spec 36754 1 5557
imp 3053 19245
imp 3094 19271
all 36759
imp 17365 19297
all 36761
all 36762
spec 2886 127 5557
spec 36763 17 36764
spec 36760 5 36765
spec 36758 1 36766
mp 2859 36767 5557
mp 2882 36757 36768
intro 36769
mp 36756 5557 36770
intro 36771
gen 36772
mp 2861 5557 36773
intro 36774
dne 36775
mp 36753 5557 36776
intro 36777
gen 36778
mp 2864 35121 36779
intro 36780
dne 36781
mp 2903 5557 36782
intro 36783
= 5 5
imp 206 36785
+ 59 17
= 36787 17
imp 36788 89
all 36789
imp 36790 89
imp 36791 89
imp 201 36792
imp 36793 89
imp 250 36794
imp 36795 89
imp 36786 36796
imp 36797 89
spec 2901 5 5557
intro 6457
mp 36786 5557 36800
mp 36795 36801 35171
intro 36802
mp 36798 36799 36803
intro 36804
mp 2903 5557 36805
intro 36806
mp 207 36784 36807
intro 36808
dne 36809
gen 36810
gen 36811
mp 2905 36752 36812
intro 36813
mp 2870 5557 35201
mp 945 5557 19083
spec 2873 5 5557
mp 2856 36817 19075
intro 36818
mp 2875 36816 36819
intro 36820
intro 36821
mp 2879 36815 36822
intro 36823
intro 36824
gen 36825
gen 36826
gen 36827
gen 36828
mp 2887 36814 36829
intro 36830
mp 250 14334 5557
imp 34501 89
all 36833
imp 36834 89
imp 34514 89
all 36836
imp 36837 89
subst 2336 5 208 5557 6457
= 7 183
imp 36840 89
all 36841
imp 36842 89
+ 1542 5
= 36844 142
imp 36845 89
all 36846
imp 36847 89
imp 36848 89
imp 36843 36849
imp 36850 89
imp 36851 89
all 36852
spec 467 1 5557
spec 466 17 36854
+ 3639 1
= 36856 262
imp 36857 89
imp 34182 36858
imp 36859 89
imp 36860 89
all 36861
imp 36862 89
imp 36863 89
all 36864
imp 36865 89
= 7 263
imp 36867 89
all 36868
imp 36869 89
+ 268 1
= 36871 399
imp 36872 89
imp 36870 36873
imp 36874 89
imp 36875 89
all 36876
imp 36877 89
imp 36878 89
all 36879
imp 36880 89
spec 36879 1 5557
imp 287 36846
imp 36883 89
spec 36861 5 5557
mp 287 5557 5557
mp 36845 36886 5557
intro 36887
mp 36884 36885 36888
intro 36889
mp 36863 36882 36890
intro 36891
mp 36881 5557 36892
intro 36893
gen 36894
mp 36847 5557 36895
intro 36896
dne 36897
intro 36898
mp 36848 5557 5557
intro 36900
intro 36901
mp 36850 5557 36902
intro 36903
dne 36904
mp 36848 36899 36905
intro 36906
mp 36843 5557 5557
intro 36908
intro 36909
mp 36850 5557 36910
intro 36911
dne 36912
mp 36843 36907 36913
intro 36914
mp 36851 36915 5557
mp 36866 5557 36916
intro 36917
gen 36918
mp 36853 36855 36919
intro 36920
dne 36921
subst 36838 208 5 36839 36922
mp 36835 5557 36923
intro 36924
gen 36925
mp 211 36832 36926
intro 36927
dne 36928
intro 36929
gen 36930
gen 36931
mp 2868 36831 36932
intro 36933
mp 102 5557 33985
spec 92 1 5557
mp 92 5557 36936
gen 27917
mp 2847 36937 36938
intro 36939
mp 2850 36935 36940
intro 36941
gen 36942
mp 2854 36934 36943
intro 36944
spec 228 0 16469
mp 2842 36946 5557
mp 112 36947 29075
intro 36948
gen 36949
mp 2844 36945 36950
intro 36951
imp 3382 3344
imp 36953 89
imp 36954 89
all 36955
imp 36956 89
imp 36957 3358
imp 36958 89
imp 36959 89
imp 3508 36960
imp 36961 89
imp 36962 89
imp 3367 36963
imp 36964 89
imp 4805 3510
imp 36966 89
imp 36967 89
all 36968
imp 36969 89
imp 36970 3518
imp 36971 89
imp 36972 89
imp 24870 36973
imp 36974 89
imp 36975 89
imp 4791 36976
imp 36977 89
= 17 142
imp 36978 36979
imp 36965 36980
imp 23703 27823
imp 32161 36982
all 36983
all 36984
spec 27464 5 27488
spec 36985 1 36986
spec 27853 127 36987
spec 36981 17 36988
mp 2820 36989 5557
mp 2781 36990 5557
mp 34550 5557 36991
intro 36992
gen 36993
mp 2831 5557 36994
intro 36995
dne 36996
intro 36997
gen 36998
intro 36999
gen 37000
gen 37001
gen 37002
gen 37003
mp 2839 36952 37004
intro 37005
imp 2720 89
imp 29118 9374
imp 9344 37008
spec 229 127 5557
spec 37009 5 37010
imp 2752 3188
all 37012
imp 37013 2603
imp 2603 37013
imp 37015 89
imp 37014 37016
imp 2797 2798
all 37018
imp 3382 3509
all 37020
imp 4805 3577
all 37022
imp 37023 17916
imp 17916 37023
imp 37025 89
imp 37024 37026
imp 37027 89
imp 3392 37028
imp 37021 37029
imp 3305 37030
imp 3292 37031
imp 5505 7340
all 37033
imp 24904 3296
all 37035
imp 37036 11754
imp 11754 37036
imp 37038 89
imp 37037 37039
imp 37040 89
imp 5520 37041
imp 37034 37042
imp 7347 37043
imp 5514 37044
all 37045
imp 21027 2294
all 37047
imp 21503 1004
all 37049
imp 37050 13851
imp 13851 37050
imp 37052 89
imp 37051 37053
imp 37054 89
imp 19430 37055
imp 37048 37056
imp 2305 37057
imp 13622 37058
all 37059
all 37060
imp 21106 2294
all 37062
imp 13719 1004
all 37064
imp 37065 2603
imp 2603 37065
imp 37067 89
imp 37066 37068
imp 37069 89
imp 13678 37070
imp 37063 37071
imp 2305 37072
imp 5284 37073
all 37074
all 37075
all 37076
spec 2616 262 5557
spec 37077 127 37078
spec 37061 142 37079
spec 37046 5 37080
spec 37032 1 37081
imp 13855 89
imp 37083 18227
spec 258 262 5557
spec 37084 51 37085
mp 37007 37086 5557
mp 2763 37082 37087
mp 2764 37088 5557
imp 3526 37021
imp 23644 37034
all 37091
imp 21027 2295
imp 37093 89
imp 37094 89
all 37095
imp 37096 89
imp 2305 19430
imp 13622 37098
imp 37099 89
imp 37097 37100
imp 37101 89
imp 37102 89
imp 2263 37103
imp 37104 89
imp 37105 89
imp 21013 37106
imp 37107 89
imp 37108 37048
all 37109
all 37110
spec 2674 262 5557
spec 37111 142 37112
spec 37092 5 37113
spec 37090 1 37114
mp 2820 37115 5557
mp 37019 37089 37116
imp 3526 3517
imp 23644 23635
all 37119
imp 37108 37099
all 37121
all 37122
spec 2679 262 5557
spec 37123 142 37124
spec 37120 5 37125
spec 37118 1 37126
mp 2820 37127 5557
mp 2763 37128 37087
mp 2764 37129 5557
mp 2809 37117 37130
mp 37014 5557 5557
intro 37132
intro 37133
mp 37017 37131 37134
intro 37135
dne 37136
imp 36978 37023
imp 5505 3296
all 37139
imp 23644 37140
all 37141
imp 21027 1004
all 37143
imp 37108 37144
all 37145
all 37146
spec 2686 262 5557
spec 37147 142 37148
spec 37142 127 37149
spec 37138 17 37150
mp 2781 37151 5557
mp 37013 37137 37152
mp 2603 37011 37153
imp 2797 3188
all 37155
imp 37156 5657
imp 5657 37156
imp 37158 89
imp 37157 37159
imp 2752 2753
all 37161
imp 4805 3509
all 37163
imp 3382 3577
all 37165
imp 37166 34912
imp 34912 37166
imp 37168 89
imp 37167 37169
imp 37170 89
imp 3392 37171
imp 37164 37172
imp 3305 37173
imp 3292 37174
imp 23864 3296
all 37176
imp 37177 2603
imp 2603 37177
imp 37179 89
imp 37178 37180
imp 37181 89
imp 5520 37182
imp 37034 37183
imp 7347 37184
imp 5514 37185
all 37186
imp 19522 1004
all 37188
imp 37189 29060
imp 29060 37189
imp 37191 89
imp 37190 37192
imp 37193 89
imp 19430 37194
imp 37048 37195
imp 2305 37196
imp 13622 37197
all 37198
all 37199
spec 37077 5 37078
spec 37200 142 37201
spec 37187 127 37202
spec 37175 17 37203
mp 2763 37204 37087
mp 2764 37205 5557
imp 36978 37164
spec 37092 127 37113
spec 37207 17 37208
mp 2781 37209 5557
mp 37162 37206 37210
imp 36978 3517
spec 37120 127 37125
spec 37212 17 37213
mp 2781 37214 5557
mp 2763 37215 37087
mp 2764 37216 5557
mp 2770 37211 37217
mp 37157 5557 5557
intro 37219
intro 37220
mp 37160 37218 37221
intro 37222
dne 37223
imp 3526 37166
spec 37142 5 37149
spec 37225 1 37226
mp 2820 37227 5557
mp 37156 37224 37228
mp 5657 37154 37229
mp 2821 5557 37230
intro 37231
imp 2797 2690
imp 37233 89
imp 37234 89
all 37235
imp 37236 89
imp 2696 2809
imp 2763 37238
imp 37239 89
imp 37237 37240
imp 37241 89
imp 37242 89
imp 2688 37243
imp 37244 89
imp 37245 89
imp 2782 37246
imp 37247 89
imp 646 2262
imp 3382 2690
imp 37250 89
imp 37251 89
all 37252
imp 37253 89
imp 2696 3392
imp 3292 37255
imp 37256 89
imp 37254 37257
imp 37258 89
imp 37259 89
imp 37249 37260
imp 37261 89
imp 37262 89
imp 3367 37263
imp 37264 89
imp 37265 2262
imp 5505 2690
imp 37267 89
imp 37268 89
all 37269
imp 37270 89
imp 2696 5520
imp 5514 37272
imp 37273 89
imp 37271 37274
imp 37275 89
imp 37276 89
imp 2688 37277
imp 37278 89
imp 37279 89
imp 5491 37280
imp 37281 89
imp 37282 1600
all 37283
spec 2710 262 5557
spec 37284 5 37285
spec 37266 1 37286
imp 206 2262
= 2639 5
imp 37289 89
imp 3382 37290
imp 37291 89
imp 37292 89
all 37293
imp 37294 89
imp 207 3355
imp 3292 37296
imp 37297 89
imp 37295 37298
imp 37299 89
imp 37300 89
imp 37288 37301
imp 37302 89
imp 37303 89
imp 3367 37304
imp 37305 89
subst 37306 142 0 5557 5557
mp 37248 37287 37307
subst 2336 5 0 37308 6457
imp 646 2348
imp 33979 89
imp 2752 37311
imp 37312 89
imp 37313 89
all 37314
imp 37315 89
imp 2696 2770
imp 2763 37317
imp 37318 89
imp 37316 37319
imp 37320 89
imp 37321 89
imp 37310 37322
imp 37323 89
imp 37324 89
imp 2721 37325
imp 37326 89
imp 646 1288
imp 4805 2690
imp 37329 89
imp 37330 89
all 37331
imp 37332 89
imp 37333 37257
imp 37334 89
imp 37335 89
imp 37328 37336
imp 37337 89
imp 37338 89
imp 4791 37339
imp 37340 89
imp 37341 1288
spec 37284 127 37285
spec 37342 17 37343
imp 206 1288
= 4537 5
imp 37346 89
imp 4805 37347
imp 37348 89
imp 37349 89
all 37350
imp 37351 89
imp 207 24573
imp 3292 37353
imp 37354 89
imp 37352 37355
imp 37356 89
imp 37357 89
imp 37345 37358
imp 37359 89
imp 37360 89
imp 4791 37361
imp 37362 89
subst 37363 142 0 5557 5557
mp 37327 37344 37364
subst 9374 0 5 37309 37365
mp 2821 5557 37366
intro 37367
mp 2764 37232 37368
intro 37369
dne 37370
mp 2821 5557 37371
intro 37372
imp 3526 3367
imp 23644 5491
all 37375
imp 37108 21013
all 37377
all 37378
spec 2715 262 5557
spec 37379 142 37380
spec 37376 5 37381
spec 37374 1 37382
mp 2820 37383 5557
mp 2720 37384 5557
subst 2336 5 0 37385 6457
imp 36978 4791
spec 37376 127 37381
spec 37387 17 37388
mp 2781 37389 5557
mp 2720 37390 5557
subst 9374 0 5 37386 37391
mp 2821 5557 37392
intro 37393
mp 37007 37373 37394
intro 37395
dne 37396
intro 37397
intro 37398
gen 37399
gen 37400
gen 37401
gen 37402
gen 37403
gen 37404
mp 2829 37006 37405
intro 37406
mp 2260 5557 5557
intro 37408
mp 2313 5557 5557
intro 37410
intro 37411
mp 2315 5557 37412
intro 37413
dne 37414
mp 2313 37409 37415
intro 37416
mp 2300 5557 5557
intro 37418
intro 37419
mp 2315 5557 37420
intro 37421
dne 37422
mp 2300 37417 37423
intro 37424
mp 2316 5557 5557
intro 37426
intro 37427
mp 2318 5557 37428
intro 37429
dne 37430
mp 2316 37425 37431
intro 37432
mp 2263 5557 5557
intro 37434
intro 37435
mp 2318 5557 37436
intro 37437
dne 37438
mp 2263 37433 37439
intro 37440
mp 2319 5557 5557
intro 37442
intro 37443
mp 2321 5557 37444
intro 37445
dne 37446
mp 2319 37441 37447
intro 37448
mp 2261 5557 5557
intro 37450
intro 37451
mp 2321 5557 37452
intro 37453
dne 37454
mp 2261 37449 37455
intro 37456
mp 2322 37457 5557
intro 37458
intro 37459
gen 37460
gen 37461
gen 37462
gen 37463
mp 2716 37407 37464
intro 37465
mp 646 5557 24642
intro 37467
mp 2698 5557 5557
intro 37469
intro 37470
mp 2700 5557 37471
intro 37472
dne 37473
mp 2698 37468 37474
intro 37475
mp 2695 5557 5557
intro 37477
intro 37478
mp 2700 5557 37479
intro 37480
dne 37481
mp 2695 37476 37482
intro 37483
mp 2701 5557 5557
intro 37485
intro 37486
mp 2703 5557 37487
intro 37488
dne 37489
mp 2701 37484 37490
intro 37491
mp 2688 5557 5557
intro 37493
intro 37494
mp 2703 5557 37495
intro 37496
dne 37497
mp 2688 37492 37498
intro 37499
mp 2704 5557 5557
intro 37501
intro 37502
mp 2706 5557 37503
intro 37504
dne 37505
mp 2704 37500 37506
intro 37507
mp 2347 5557 5557
intro 37509
intro 37510
mp 2706 5557 37511
intro 37512
dne 37513
mp 2347 37508 37514
intro 37515
mp 2707 37516 5557
intro 37517
gen 37518
gen 37519
gen 37520
mp 2711 37466 37521
intro 37522
spec 1002 5 5557
imp 2638 2640
imp 2781 37525
imp 4805 3344
imp 37527 89
imp 37528 89
all 37529
imp 37530 89
imp 37531 3358
imp 37532 89
imp 37533 89
imp 24870 37534
imp 37535 89
imp 37536 89
imp 4791 37537
imp 37538 89
imp 2752 2798
imp 37539 37540
all 37541
imp 3544 3509
imp 24166 37543
all 37544
all 37545
imp 19420 2641
imp 37547 89
imp 37548 89
all 37549
imp 37550 89
= 8606 17
imp 37552 89
all 37553
imp 37554 89
imp 37555 89
imp 2361 37556
imp 13622 37557
imp 37558 89
imp 37551 37559
imp 37560 89
imp 37561 89
imp 2624 37562
imp 37563 89
imp 37564 89
imp 19406 37565
imp 37566 89
imp 5505 2294
imp 37567 37568
all 37569
all 37570
all 37571
spec 2668 142 5557
spec 37572 127 37573
spec 37546 17 37574
spec 37542 5 37575
spec 37526 1 37576
mp 2662 37577 5557
mp 2293 37578 5557
mp 2294 37524 37579
intro 37580
intro 37581
gen 37582
intro 37583
gen 37584
gen 37585
gen 37586
gen 37587
mp 2687 37523 37588
intro 37589
mp 2305 28696 5557
intro 37591
mp 2313 37592 37415
intro 37593
mp 2300 37594 37423
intro 37595
mp 2316 37596 37431
intro 37597
mp 2263 37598 37439
intro 37599
mp 2319 37600 37447
intro 37601
mp 2261 37602 37455
intro 37603
mp 2322 37604 5557
intro 37605
intro 37606
intro 37607
gen 37608
gen 37609
gen 37610
gen 37611
mp 2680 37590 37612
intro 37613
intro 37579
gen 37615
intro 37616
gen 37617
gen 37618
gen 37619
gen 37620
mp 2675 37614 37621
intro 37622
= 18920 142
imp 2627 2499
imp 37625 89
imp 37626 89
imp 394 37627
imp 37628 89
imp 37629 89
all 37630
imp 37631 89
imp 37632 89
all 37633
imp 37634 89
imp 2741 727
imp 37636 89
imp 37637 89
imp 394 37638
imp 37639 89
imp 37640 89
all 37641
imp 37642 89
imp 37643 89
all 37644
imp 37645 89
imp 2752 119
imp 37646 37647
imp 4794 1269
imp 37649 89
imp 37650 89
imp 394 37651
imp 37652 89
imp 37653 89
all 37654
imp 37655 89
imp 37656 89
all 37657
imp 37658 89
imp 4805 119
imp 37659 37660
all 37661
imp 5494 1565
imp 37663 89
imp 37664 89
imp 394 37665
imp 37666 89
imp 37667 89
all 37668
imp 37669 89
imp 37670 89
all 37671
imp 37672 89
imp 5505 119
imp 37673 37674
all 37675
all 37676
spec 2421 262 5557
spec 37677 127 37678
spec 37662 1 37679
spec 37648 5 37680
mp 2638 37681 5557
mp 37635 37682 5557
subst 2753 1 5 37683 5557
intro 37684
mp 2640 5557 5557
intro 37686
intro 37687
mp 2642 5557 37688
intro 37689
dne 37690
mp 2640 37685 37691
intro 37692
mp 2638 5557 5557
intro 37694
intro 37695
mp 2642 5557 37696
intro 37697
dne 37698
mp 2638 37693 37699
intro 37700
mp 2643 37701 5557
mp 37624 5557 37702
intro 37703
gen 37704
mp 2645 5557 37705
intro 37706
dne 37707
intro 37708
mp 2653 5557 5557
intro 37710
intro 37711
mp 2655 5557 37712
intro 37713
dne 37714
mp 2653 37709 37715
intro 37716
mp 2646 5557 5557
intro 37718
intro 37719
mp 2655 5557 37720
intro 37721
dne 37722
mp 2646 37717 37723
intro 37724
mp 2656 5557 5557
intro 37726
intro 37727
mp 2658 5557 37728
intro 37729
dne 37730
mp 2656 37725 37731
intro 37732
mp 2624 5557 5557
intro 37734
intro 37735
mp 2658 5557 37736
intro 37737
dne 37738
mp 2624 37733 37739
intro 37740
mp 2659 5557 5557
intro 37742
intro 37743
mp 2661 5557 37744
intro 37745
dne 37746
mp 2659 37741 37747
intro 37748
mp 2623 5557 5557
intro 37750
intro 37751
mp 2661 5557 37752
intro 37753
dne 37754
mp 2623 37749 37755
intro 37756
mp 2662 37757 5557
intro 37758
intro 37759
gen 37760
gen 37761
gen 37762
gen 37763
gen 37764
mp 2669 37623 37765
intro 37766
imp 2562 89
all 37768
imp 611 2738
all 37770
all 37771
imp 37772 629
imp 37773 89
imp 37774 89
imp 394 37775
imp 37776 89
imp 37777 89
all 37778
imp 37779 89
imp 37780 89
all 37781
imp 37782 89
imp 37783 89
all 37784
imp 37785 89
spec 2395 142 5557
spec 37786 5 37787
imp 4215 89
all 37789
imp 611 3328
all 37791
all 37792
imp 37793 629
imp 37794 89
imp 37795 89
imp 394 37796
imp 37797 89
imp 37798 89
all 37799
imp 37800 89
imp 37801 89
all 37802
imp 37803 89
imp 37804 89
all 37805
imp 37806 89
spec 2395 262 5557
spec 37807 142 37808
= 31033 262
imp 37810 89
all 37811
imp 37812 89
= 31033 3208
imp 37814 89
all 37815
imp 37816 89
= 29475 163
imp 37818 89
all 37819
imp 37820 89
imp 37821 5519
imp 2305 37822
* 161 1
= 37824 2986
imp 37825 89
all 37826
imp 37827 89
imp 37828 2400
imp 2361 37829
all 37830
spec 2527 5 5557
spec 37831 399 37832
spec 37823 17 37833
subst 33978 18920 142 5557 33983
subst 13888 18920 0 33981 37835
mp 1288 5557 37836
intro 37837
mp 3485 37834 37838
= 29475 5
imp 37840 89
all 37841
imp 37842 89
subst 37843 142 18920 37835 5557
mp 37817 37839 37844
mp 27355 5557 37845
intro 37846
= 31033 5
imp 37848 89
all 37849
imp 37850 89
= 29475 17
imp 37852 89
all 37853
imp 37854 89
imp 2400 37843
imp 37855 37856
* 36094 1
= 37858 17
imp 37859 89
all 37860
imp 37861 89
= 37858 5
imp 37863 89
all 37864
imp 37865 89
imp 2400 37866
imp 37862 37867
all 37868
spec 2404 400 5557
spec 37869 1 37870
spec 37857 142 37871
imp 17973 2738
all 37873
all 37874
s 36094
+ 37876 1
= 37877 17978
imp 37878 89
all 37879
imp 37880 89
+ 17983 36094
= 17 37882
imp 37883 89
all 37884
imp 37885 89
imp 37886 89
imp 37881 37887
imp 37888 89
imp 37889 89
imp 37875 37890
imp 37891 89
imp 37892 89
imp 394 37893
imp 37894 89
imp 37895 89
all 37896
imp 37897 89
imp 37898 89
all 37899
imp 37900 89
= 261 399
imp 37902 89
all 37903
imp 37904 89
imp 18033 3328
all 37906
all 37907
* 262 650
s 37909
+ 37910 1
= 37911 18038
imp 37912 89
all 37913
imp 37914 89
+ 18043 37909
= 17 37916
imp 37917 89
all 37918
imp 37919 89
imp 37920 89
imp 37915 37921
imp 37922 89
imp 37923 89
imp 37908 37924
imp 37925 89
imp 37926 89
imp 394 37927
imp 37928 89
imp 37929 89
all 37930
imp 37931 89
imp 37932 89
all 37933
imp 37934 89
imp 5597 37843
imp 37935 37936
imp 25477 37937
= 5559 537
imp 37939 89
all 37940
imp 37941 89
imp 4250 5227
all 37943
all 37944
= 261 4256
imp 37946 89
all 37947
imp 37948 89
+ 4261 142
= 17 37950
imp 37951 89
all 37952
imp 37953 89
imp 37954 89
imp 37949 37955
imp 37956 89
imp 37957 89
imp 37945 37958
imp 37959 89
imp 37960 89
imp 394 37961
imp 37962 89
imp 37963 89
all 37964
imp 37965 89
imp 37966 89
all 37967
imp 37968 89
imp 5230 10417
imp 37970 89
imp 37971 89
imp 394 37972
imp 37973 89
imp 37974 89
all 37975
imp 37976 89
imp 37977 89
all 37978
imp 37979 89
imp 37980 2400
imp 37969 37981
imp 37942 37982
all 37983
imp 2056 14298
all 37985
all 37986
imp 37987 2076
imp 37988 89
imp 37989 89
imp 394 37990
imp 37991 89
imp 37992 89
all 37993
imp 37994 89
imp 37995 89
all 37996
imp 37997 89
imp 21027 2400
imp 37998 37999
imp 19178 38000
all 38001
all 38002
imp 13750 2499
imp 38004 89
imp 38005 89
imp 394 38006
imp 38007 89
imp 38008 89
all 38009
imp 38010 89
imp 38011 89
all 38012
imp 38013 89
imp 21106 2400
imp 38014 38015
imp 147 38016
all 38017
all 38018
all 38019
spec 2517 399 5557
spec 38020 283 38021
spec 38003 262 38022
spec 37984 400 38023
spec 37938 1 38024
= 1290 142
imp 38026 89
all 38027
imp 38028 89
imp 38029 89
spec 37084 127 37085
mp 38030 38031 5557
mp 37905 38025 38032
imp 4934 2499
imp 38034 89
imp 38035 89
imp 394 38036
imp 38037 89
imp 38038 89
all 38039
imp 38040 89
imp 38041 89
all 38042
imp 38043 89
* 127 650
s 38045
+ 38046 1
= 38047 18038
imp 38048 89
all 38049
imp 38050 89
+ 18043 38045
= 17 38052
imp 38053 89
all 38054
imp 38055 89
imp 38056 89
imp 38051 38057
imp 38058 89
imp 38059 89
imp 37908 38060
imp 38061 89
imp 38062 89
imp 394 38063
imp 38064 89
imp 38065 89
all 38066
imp 38067 89
imp 38068 89
all 38069
imp 38070 89
imp 3342 38071
imp 484 5227
all 38073
all 38074
* 127 1221
s 38076
+ 38077 1
= 38078 507
imp 38079 89
all 38080
imp 38081 89
+ 512 38076
= 17 38083
imp 38084 89
all 38085
imp 38086 89
imp 38087 89
imp 38082 38088
imp 38089 89
imp 38090 89
imp 38075 38091
imp 38092 89
imp 38093 89
imp 394 38094
imp 38095 89
imp 38096 89
all 38097
imp 38098 89
imp 38099 89
all 38100
imp 38101 89
imp 5612 38102
all 38103
spec 2255 399 5557
spec 38104 127 38105
spec 38072 5 38106
mp 38044 38107 5557
mp 37901 38033 38108
mp 4215 38109 5557
mp 37851 37872 38110
imp 5597 3188
spec 38112 1 5557
mp 4215 38113 5557
mp 894 38111 38114
mp 37813 37847 38115
intro 38116
imp 3342 2753
spec 38118 5 5557
mp 38044 38119 5557
mp 37624 38117 38120
mp 89 5557 38121
intro 38122
gen 38123
mp 37790 37809 38124
intro 38125
dne 38126
mp 89 5557 38127
intro 38128
gen 38129
mp 37769 37788 38130
intro 38131
dne 38132
intro 38133
dne 38134
intro 38135
mp 2604 5557 38136
imp 4945 89
all 38138
spec 37807 17 37808
imp 2400 2310
imp 36384 38141
all 38142
spec 2404 5 5557
spec 38143 1 38144
spec 2402 142 38145
imp 4204 1269
imp 38147 89
imp 38148 89
imp 394 38149
imp 38150 89
imp 38151 89
all 38152
imp 38153 89
imp 38154 89
all 38155
imp 38156 89
= 3306 262
imp 38158 89
all 38159
imp 38160 89
imp 5586 1245
imp 38162 89
imp 38163 89
imp 394 38164
imp 38165 89
imp 38166 89
all 38167
imp 38168 89
imp 38169 89
all 38170
imp 38171 89
imp 3342 2365
imp 38172 38173
imp 38161 38174
= 5486 399
imp 38176 89
all 38177
imp 38178 89
imp 5230 1666
imp 38180 89
imp 38181 89
imp 394 38182
imp 38183 89
imp 38184 89
all 38185
imp 38186 89
imp 38187 89
all 38188
imp 38189 89
imp 26511 2400
imp 38190 38191
imp 38179 38192
all 38193
= 9286 127
imp 38195 89
all 38196
imp 38197 89
imp 14301 3808
imp 38199 89
imp 38200 89
imp 394 38201
imp 38202 89
imp 38203 89
all 38204
imp 38205 89
imp 38206 89
all 38207
imp 38208 89
imp 38209 37999
imp 38198 38210
all 38211
all 38212
spec 38020 262 38021
spec 38213 127 38214
spec 38194 5 38215
spec 38175 1 38216
mp 38029 38217 5557
mp 38157 38218 5557
mp 4945 38219 5557
mp 2400 38146 38220
spec 892 17 5557
spec 38118 1 5557
mp 4945 38223 5557
mp 2640 38222 38224
intro 38225
mp 894 38221 38226
mp 35314 5557 38227
intro 38228
gen 38229
mp 38139 38140 38230
intro 38231
dne 38232
intro 38233
gen 38234
intro 38235
mp 2605 38137 38236
intro 38237
intro 38238
intro 38239
intro 38240
intro 38241
gen 38242
gen 38243
gen 38244
gen 38245
gen 38246
mp 2617 37767 38247
intro 38248
spec 823 1 5557
spec 213 127 5557
mp 2361 38251 5557
= 163 17
* 163 208
= 38254 235
* 161 208
* 127 208
= 38256 38257
= 161 127
imp 38258 38259
* 2445 208
= 38261 236
= 2445 5
imp 38262 38263
all 38264
spec 244 163 5557
spec 38265 17 38266
spec 38260 1 38267
= 37824 821
* 161 262
= 38270 1
* 3407 17
= 38272 1
= 2565 35084
spec 66 142 5557
spec 38274 17 38275
subst 38273 161 3203 38276 5557
= 1 38272
* 33811 17
= 38279 1
* 142 3198
= 38281 1
* 5127 142
spec 33147 142 33148
= 38270 35084
refl 34032
law 38286
subst 38285 163 5127 18347 38287
= 1 38270
* 142 70
= 37824 38290
spec 33134 5 33135
spec 38291 142 38292
subst 38289 34032 34023 38293 38287
subst 38282 34032 38283 38288 38294
subst 38282 38283 33089 38284 38295
* 142 17917
= 38297 2306
spec 38274 5 38275
refl 34043
law 38300
subst 38298 2986 24827 38299 38301
* 33811 1
* 142 2565
= 38303 38304
spec 33134 142 33135
spec 38305 5 38306
subst 38280 34043 34023 38302 38307
subst 38280 34023 33089 38296 38308
= 38272 2639
spec 38274 127 38275
refl 34008
law 38312
subst 38310 3080 23810 38311 38313
subst 38273 34020 33089 38309 38314
subst 38278 34008 33089 38315 38313
subst 38271 38283 33089 38284 38288
subst 38271 33089 34008 38316 38317
subst 38271 34008 3203 38277 38318
subst 38269 142 208 5557 38319
mp 38255 38268 38320
mp 38253 5557 38321
intro 38322
gen 38323
mp 5556 38252 38324
intro 38325
dne 38326
mp 2397 38250 38327
intro 38328
mp 825 5557 38329
intro 38330
gen 38331
mp 2522 5557 38332
intro 38333
dne 38334
intro 38335
intro 38336
gen 38337
gen 38338
gen 38339
mp 2528 38249 38340
intro 38341
spec 37807 1 37808
imp 2741 1433
imp 38344 89
imp 38345 89
imp 394 38346
imp 38347 89
imp 38348 89
all 38349
imp 38350 89
imp 38351 89
all 38352
imp 38353 89
= 32949 713
imp 38355 89
all 38356
imp 38357 89
+ 718 29236
= 17 38359
imp 38360 89
all 38361
imp 38362 89
imp 38363 89
imp 38358 38364
imp 38365 89
imp 38366 89
imp 2741 38367
imp 38368 89
imp 38369 89
imp 394 38370
imp 38371 89
imp 38372 89
all 38373
imp 38374 89
imp 38375 89
all 38376
imp 38377 89
* 485 142
s 38379
+ 38380 1
= 38381 677
imp 38382 89
all 38383
imp 38384 89
+ 682 38379
= 17 38386
imp 38387 89
all 38388
imp 38389 89
imp 38390 89
imp 38385 38391
imp 38392 89
imp 38393 89
imp 4794 38394
imp 38395 89
imp 38396 89
imp 394 38397
imp 38398 89
imp 38399 89
all 38400
imp 38401 89
imp 38402 89
all 38403
imp 38404 89
imp 4805 36339
imp 38405 38406
imp 24893 1948
imp 38408 89
imp 38409 89
imp 394 38410
imp 38411 89
imp 38412 89
all 38413
imp 38414 89
imp 38415 89
all 38416
imp 38417 89
imp 24904 119
imp 38418 38419
all 38420
imp 21016 1565
imp 38422 89
imp 38423 89
imp 394 38424
imp 38425 89
imp 38426 89
all 38427
imp 38428 89
imp 38429 89
all 38430
imp 38431 89
imp 21027 119
imp 38432 38433
all 38434
all 38435
spec 2421 399 5557
spec 38436 142 38437
spec 38421 821 38438
spec 38407 17 38439
imp 1018 3328
all 38441
all 38442
= 38381 11692
imp 38444 89
all 38445
imp 38446 89
+ 11697 38379
= 17 38448
imp 38449 89
all 38450
imp 38451 89
imp 38452 89
imp 38447 38453
imp 38454 89
imp 38455 89
imp 38443 38456
imp 38457 89
imp 38458 89
imp 394 38459
imp 38460 89
imp 38461 89
all 38462
imp 38463 89
imp 38464 89
all 38465
imp 38466 89
+ 1221 485
= 184 38468
imp 38469 89
all 38470
imp 38471 89
imp 38472 3328
all 38473
all 38474
s 5155
+ 38476 1
+ 703 262
s 38478
* 38479 5
s 38480
= 38477 38481
imp 38482 89
all 38483
imp 38484 89
* 1 38481
+ 38486 5155
= 17 38487
imp 38488 89
all 38489
imp 38490 89
imp 38491 89
imp 38485 38492
imp 38493 89
imp 38494 89
imp 38475 38495
imp 38496 89
imp 38497 89
imp 394 38498
imp 38499 89
imp 38500 89
all 38501
imp 38502 89
imp 38503 89
all 38504
imp 38505 89
imp 3544 38506
imp 24760 5227
all 38508
all 38509
s 9283
+ 38511 1
= 38512 24767
imp 38513 89
all 38514
imp 38515 89
+ 24772 9283
= 17 38517
imp 38518 89
all 38519
imp 38520 89
imp 38521 89
imp 38516 38522
imp 38523 89
imp 38524 89
imp 38510 38525
imp 38526 89
imp 38527 89
imp 394 38528
imp 38529 89
imp 38530 89
all 38531
imp 38532 89
imp 38533 89
all 38534
imp 38535 89
imp 5612 38536
all 38537
imp 32991 14298
all 38539
all 38540
imp 38541 33012
imp 38542 89
imp 38543 89
imp 394 38544
imp 38545 89
imp 38546 89
all 38547
imp 38548 89
imp 38549 89
all 38550
imp 38551 89
imp 24294 38552
all 38553
all 38554
imp 5597 38555
spec 24815 262 24816
spec 38556 127 38557
mp 5583 38558 5557
spec 38538 5 38559
spec 38507 1 38560
mp 37783 38561 5557
subst 38467 982 142 5557 38562
mp 38378 38440 38563
mp 38354 38564 5557
= 821 821
= 2306 2986
imp 38567 89
spec 38568 1 5557
mp 38566 38569 33935
intro 38570
subst 2569 821 17 38565 38571
mp 3012 5557 38572
intro 38573
gen 38574
mp 37785 38343 38575
intro 38576
dne 38577
mp 825 5557 38578
intro 38579
gen 38580
mp 146 5557 38581
intro 38582
dne 38583
intro 38584
intro 38585
intro 38586
gen 38587
gen 38588
gen 38589
gen 38590
gen 38591
mp 2518 38342 38592
intro 38593
imp 484 2279
all 38595
all 38596
imp 38597 521
imp 38598 89
imp 38599 89
imp 394 38600
imp 38601 89
imp 38602 89
all 38603
imp 38604 89
imp 38605 89
all 38606
imp 38607 89
+ 537 480
= 184 38609
imp 38610 89
all 38611
imp 38612 89
imp 38613 2279
all 38614
all 38615
+ 399 260
s 38617
* 38618 5
s 38619
= 2447 38620
imp 38621 89
all 38622
imp 38623 89
* 1 38620
+ 38625 2445
= 17 38626
imp 38627 89
all 38628
imp 38629 89
imp 38630 89
imp 38624 38631
imp 38632 89
imp 38633 89
imp 38616 38634
imp 38635 89
imp 38636 89
imp 394 38637
imp 38638 89
imp 38639 89
all 38640
imp 38641 89
imp 38642 89
all 38643
imp 38644 89
imp 38608 38645
all 38646
imp 2478 38647
all 38648
imp 27890 436
imp 38650 89
imp 38651 89
imp 394 38652
imp 38653 89
imp 38654 89
all 38655
imp 38656 89
imp 38657 89
all 38658
imp 38659 89
= 184 13910
imp 38661 89
all 38662
imp 38663 89
imp 38664 553
all 38665
all 38666
* 17084 5
s 38668
= 24691 38669
imp 38670 89
all 38671
imp 38672 89
* 1 38669
+ 38674 3080
= 17 38675
imp 38676 89
all 38677
imp 38678 89
imp 38679 89
imp 38673 38680
imp 38681 89
imp 38682 89
imp 38667 38683
imp 38684 89
imp 38685 89
imp 394 38686
imp 38687 89
imp 38688 89
all 38689
imp 38690 89
imp 38691 89
all 38692
imp 38693 89
imp 38660 38694
all 38695
ind 2478
= 184 29421
imp 38698 89
all 38699
imp 38700 89
imp 38701 2279
all 38702
all 38703
* 21374 5
s 38705
= 423 38706
imp 38707 89
all 38708
imp 38709 89
* 1 38706
+ 38711 127
= 17 38712
imp 38713 89
all 38714
imp 38715 89
imp 38716 89
imp 38710 38717
imp 38718 89
imp 38719 89
imp 38704 38720
imp 38721 89
imp 38722 89
imp 394 38723
imp 38724 89
imp 38725 89
all 38726
imp 38727 89
imp 38728 89
all 38729
imp 38730 89
imp 27772 448
spec 450 127 5557
spec 38732 1 38733
mp 38660 38734 5557
subst 4882 1 51 38735 9063
spec 53 5 5557
subst 34125 51 1 38736 38737
subst 29147 59 5 38738 29149
imp 1018 2279
all 38740
all 38741
= 674 11692
imp 38743 89
all 38744
imp 38745 89
+ 11697 262
= 17 38747
imp 38748 89
all 38749
imp 38750 89
imp 38751 89
imp 38746 38752
imp 38753 89
imp 38754 89
imp 38742 38755
imp 38756 89
imp 38757 89
imp 394 38758
imp 38759 89
imp 38760 89
all 38761
imp 38762 89
imp 38763 89
all 38764
imp 38765 89
= 1 14106
refl 17465
law 38768
subst 38767 17465 17 17516 38769
subst 38766 17 17465 38770 5557
subst 38731 5 59 38739 38771
intro 38772
gen 38773
mp 38696 38697 38774
= 5 35084
imp 38776 89
imp 2562 38777
imp 38778 89
imp 38779 89
all 38780
imp 5096 2548
all 38782
all 38783
imp 38784 5115
imp 38785 89
imp 38786 89
imp 394 38787
imp 38788 89
imp 38789 89
all 38790
imp 38791 89
imp 38792 89
all 38793
imp 38794 89
= 5 16539
imp 38796 89
imp 4945 38797
imp 38798 89
imp 38799 89
all 38800
imp 38801 89
imp 38795 38802
imp 484 2738
all 38804
all 38805
imp 38806 521
imp 38807 89
imp 38808 89
imp 394 38809
imp 38810 89
imp 38811 89
all 38812
imp 38813 89
imp 38814 89
all 38815
imp 38816 89
= 5 16570
imp 38818 89
imp 3544 38819
imp 38820 89
imp 38821 89
all 38822
imp 38823 89
imp 38817 38824
all 38825
spec 594 142 5557
spec 38826 5 38827
spec 38803 1 38828
mp 38608 38829 5557
+ 703 711
= 184 38831
imp 38832 89
all 38833
imp 38834 89
imp 38835 2548
all 38836
all 38837
+ 485 263
s 38839
* 38840 5
s 38841
= 18314 38842
imp 38843 89
all 38844
imp 38845 89
* 1 38842
+ 38847 18312
= 17 38848
imp 38849 89
all 38850
imp 38851 89
imp 38852 89
imp 38846 38853
imp 38854 89
imp 38855 89
imp 38838 38856
imp 38857 89
imp 38858 89
imp 394 38859
imp 38860 89
imp 38861 89
all 38862
imp 38863 89
imp 38864 89
all 38865
imp 38866 89
+ 650 675
= 184 38868
imp 38869 89
all 38870
imp 38871 89
imp 38872 2738
all 38873
all 38874
s 38609
* 38876 5
s 38877
= 423 38878
imp 38879 89
all 38880
imp 38881 89
* 1 38878
+ 38883 127
= 17 38884
imp 38885 89
all 38886
imp 38887 89
imp 38888 89
imp 38882 38889
imp 38890 89
imp 38891 89
imp 38875 38892
imp 38893 89
imp 38894 89
imp 394 38895
imp 38896 89
imp 38897 89
all 38898
imp 38899 89
imp 38900 89
all 38901
imp 38902 89
* 821 262
* 2986 399
= 38905 1
* 127 35084
* 142 400
= 38908 2306
subst 2336 5 35084 5557 6457
refl 38907
law 38911
subst 38909 35084 5 38910 38912
* 1 2226
= 1 38908
= 38908 1
* 584 262
spec 33120 262 33121
= 38905 16539
refl 38904
law 38920
subst 38919 821 584 33126 38921
= 1 38905
spec 28614 262 33136
subst 38923 38904 38907 38924 38921
subst 38916 38904 38917 38922 38925
subst 38916 38917 38914 38918 38926
subst 38915 38907 38914 38927 38912
subst 38906 38917 38914 38918 38922
subst 38906 38914 38907 38928 38929
subst 38906 38907 163 38913 38930
imp 1018 2738
all 38932
all 38933
* 38379 703
s 38935
+ 38936 1
= 38937 11692
imp 38938 89
all 38939
imp 38940 89
+ 11697 38935
= 17 38942
imp 38943 89
all 38944
imp 38945 89
imp 38946 89
imp 38941 38947
imp 38948 89
imp 38949 89
imp 38934 38950
imp 38951 89
imp 38952 89
imp 394 38953
imp 38954 89
imp 38955 89
all 38956
imp 38957 89
imp 38958 89
all 38959
imp 38960 89
+ 142 183
= 19110 1
+ 51 19506
+ 262 283
= 1 38965
= 38965 1
+ 142 16786
+ 262 17020
= 38969 1
+ 51 148
+ 51 1219
= 38972 246
refl 38971
law 38974
subst 38973 148 19506 26384 38975
spec 17039 17 17040
subst 38970 38971 38964 38976 38977
= 38965 2618
refl 38962
law 38980
subst 38979 183 16786 17526 38981
subst 38967 38968 38964 38978 38982
subst 38966 38962 38964 38983 38981
+ 19506 51
+ 127 262
+ 38986 51
= 38987 1
+ 17 17019
spec 23293 142 23299
+ 17 17058
+ 127 17081
= 38992 128
refl 38991
law 38994
subst 38993 17058 17019 17080 38995
+ 38986 1
+ 127 2618
= 38997 38998
spec 23330 142 23331
spec 38999 51 39000
subst 38988 38991 38989 38996 39001
subst 38988 38989 38964 38990 39002
s 19506
= 1 38987
+ 19506 0
s 39006
+ 38986 0
s 39008
= 39009 208
add0 19506
law 39011
refl 39007
law 39013
subst 39010 39006 19506 39012 39014
addS 19506 0
law 39016
subst 38988 39007 39004 39015 39017
refl 38985
law 39019
subst 39005 38985 39004 39018 39020
= 19110 208
refl 5019
law 39023
subst 39022 148 19506 26384 39024
subst 38963 39004 38985 39021 39025
subst 38963 38985 38964 39003 39026
subst 38963 38964 38962 38984 39027
imp 4544 2548
all 39029
all 39030
= 32949 4551
imp 39032 89
all 39033
imp 39034 89
+ 4556 29236
= 17 39036
imp 39037 89
all 39038
imp 39039 89
imp 39040 89
imp 39035 39041
imp 39042 89
imp 39043 89
imp 39031 39044
imp 39045 89
imp 39046 89
imp 394 39047
imp 39048 89
imp 39049 89
all 39050
imp 39051 89
imp 39052 89
all 39053
imp 39054 89
imp 24529 2738
all 39056
all 39057
imp 39058 24549
imp 39059 89
imp 39060 89
imp 394 39061
imp 39062 89
imp 39063 89
all 39064
imp 39065 89
imp 39066 89
all 39067
imp 39068 89
s 24525
= 184 39070
imp 39071 89
all 39072
imp 39073 89
imp 39074 2738
all 39075
all 39076
s 30864
+ 39078 1
s 24533
* 39080 5
s 39081
= 39079 39082
imp 39083 89
all 39084
imp 39085 89
* 1 39082
+ 39087 30864
= 17 39088
imp 39089 89
all 39090
imp 39091 89
imp 39092 89
imp 39086 39093
imp 39094 89
imp 39095 89
imp 39077 39096
imp 39097 89
imp 39098 89
imp 394 39099
imp 39100 89
imp 39101 89
all 39102
imp 39103 89
imp 39104 89
all 39105
imp 39106 89
imp 39069 39107
imp 484 3328
all 39109
all 39110
= 38047 507
imp 39112 89
all 39113
imp 39114 89
+ 512 38045
= 17 39116
imp 39117 89
all 39118
imp 39119 89
imp 39120 89
imp 39115 39121
imp 39122 89
imp 39123 89
imp 39111 39124
imp 39125 89
imp 39126 89
imp 394 39127
imp 39128 89
imp 39129 89
all 39130
imp 39131 89
imp 39132 89
all 39133
imp 39134 89
imp 37804 39135
all 39136
spec 2255 262 5557
spec 39137 148 39138
spec 39108 821 39139
= 38477 24535
imp 39141 89
all 39142
imp 39143 89
+ 24540 5155
= 17 39145
imp 39146 89
all 39147
imp 39148 89
imp 39149 89
imp 39144 39150
imp 39151 89
imp 39152 89
imp 39058 39153
imp 39154 89
imp 39155 89
imp 394 39156
imp 39157 89
imp 39158 89
all 39159
imp 39160 89
imp 39161 89
all 39162
imp 39163 89
imp 4945 39164
spec 39165 1 5557
mp 2562 39166 5557
mp 39055 39140 39167
subst 38961 5019 38962 39028 39168
subst 38903 38904 163 38931 39169
intro 39170
mp 38776 5557 5557
intro 39172
intro 39173
mp 38778 5557 39174
intro 39175
dne 39176
mp 38776 39171 39177
intro 39178
mp 2562 5557 5557
intro 39180
intro 39181
mp 38778 5557 39182
intro 39183
dne 39184
mp 2562 39179 39185
intro 39186
mp 38779 39187 5557
mp 38867 5557 39188
intro 39189
gen 39190
mp 38781 38830 39191
intro 39192
dne 39193
intro 39194
gen 39195
intro 39196
gen 39197
mp 38649 38775 39198
intro 39199
gen 39200
gen 39201
gen 39202
mp 2483 38594 39203
intro 39204
= 261 5101
imp 39206 89
all 39207
imp 39208 89
+ 5106 142
= 17 39210
imp 39211 89
all 39212
imp 39213 89
imp 39214 89
imp 39209 39215
imp 39216 89
imp 39217 89
imp 5099 39218
imp 39219 89
imp 39220 89
imp 394 39221
imp 39222 89
imp 39223 89
all 39224
imp 39225 89
imp 39226 89
all 39227
imp 39228 89
imp 5126 119
imp 39229 39230
all 39231
all 39232
imp 2420 39233
all 39234
imp 398 501
all 39236
all 39237
imp 39238 1457
imp 39239 89
imp 39240 89
imp 394 39241
imp 39242 89
imp 39243 89
all 39244
imp 39245 89
imp 39246 89
all 39247
imp 39248 89
imp 39238 436
imp 39250 89
imp 39251 89
imp 394 39252
imp 39253 89
imp 39254 89
all 39255
imp 39256 89
imp 39257 89
all 39258
imp 39259 89
imp 39260 119
imp 39249 39261
all 39262
all 39263
ind 2420
imp 38660 448
spec 450 17 5557
spec 39266 1 39267
mp 39260 39268 5557
subst 4882 1 51 39269 9063
spec 39266 5 39267
mp 39249 39271 5557
subst 3095 51 1 39270 39272
intro 39273
intro 39274
gen 39275
gen 39276
mp 39264 39265 39277
= 17 4537
imp 39279 89
imp 3956 39280
imp 39281 89
imp 39282 89
all 39283
imp 2597 38777
imp 39285 89
imp 39286 89
all 39287
imp 39288 89
imp 18027 39289
imp 18140 521
imp 39291 89
imp 39292 89
imp 394 39293
imp 39294 89
imp 39295 89
all 39296
imp 39297 89
imp 39298 89
all 39299
imp 39300 89
imp 2797 38797
imp 39302 89
imp 39303 89
all 39304
imp 39305 89
imp 39301 39306
all 39307
spec 594 127 5557
spec 39308 17 39309
spec 39290 5 39310
mp 39229 39311 5557
= 17 35084
imp 39313 89
imp 2597 39314
imp 39315 89
imp 39316 89
all 39317
imp 4215 38797
imp 39319 89
imp 39320 89
all 39321
imp 39322 89
imp 18087 39323
spec 38826 127 38827
spec 39324 5 39325
mp 18003 39326 5557
= 16652 1
mp 39313 5557 5557
intro 39329
intro 39330
mp 39315 5557 39331
intro 39332
dne 39333
subst 2869 17 35084 39334 7168
= 16652 16539
imp 4204 691
imp 39337 89
imp 39338 89
imp 394 39339
imp 39340 89
imp 39341 89
all 39342
imp 39343 89
imp 39344 89
all 39345
imp 39346 89
imp 4215 3095
imp 39347 39348
imp 5586 1948
imp 39350 89
imp 39351 89
imp 394 39352
imp 39353 89
imp 39354 89
all 39355
imp 39356 89
imp 39357 89
all 39358
imp 39359 89
imp 5597 119
imp 39360 39361
all 39362
spec 39363 5 5557
spec 39349 1 39364
= 127 2182
imp 39366 89
imp 28685 39367
mp 28685 5557 5557
intro 39369
intro 39370
mp 39368 5557 39371
intro 39372
dne 39373
mp 28685 39365 39374
mp 2597 5557 5557
intro 39376
intro 39377
mp 39315 5557 39378
intro 39379
dne 39380
mp 2597 39375 39381
subst 39336 5 1 39382 24651
subst 39328 35084 17 39335 39383
mp 39366 5557 5557
intro 39385
intro 39386
mp 39368 5557 39387
intro 39388
dne 39389
subst 9374 2182 17 39384 39390
mp 25375 5557 39391
intro 39392
gen 39393
mp 39318 39327 39394
intro 39395
dne 39396
mp 37 5557 39397
intro 39398
gen 39399
mp 39284 39312 39400
intro 39401
dne 39402
intro 39403
intro 39404
gen 39405
gen 39406
intro 39407
gen 39408
mp 39235 39278 39409
gen 39410
mp 2422 39205 39411
intro 39412
= 28613 17
spec 36407 59 5557
* 262 69
= 39416 1
* 17917 5
= 39418 1
= 39418 64
refl 28612
law 39421
subst 39420 2986 127 5557 39422
subst 39419 821 17 5557 39423
= 1 39418
* 262 70
= 33876 39426
* 16898 1
* 399 59
= 39428 39429
all 39430
spec 86 142 5557
spec 39431 5 39432
spec 39427 1 39433
subst 39425 28612 28613 39434 39422
subst 39417 28612 17 39424 39435
mp 39414 39415 39436
intro 39437
mp 36409 5557 39438
intro 39439
gen 39440
mp 824 5557 39441
intro 39442
dne 39443
mp 36384 5557 39444
intro 39445
gen 39446
mp 824 5557 39447
intro 39448
dne 39449
intro 39450
intro 39451
gen 39452
gen 39453
gen 39454
mp 2405 39413 39455
intro 39456
imp 532 89
all 39458
imp 39459 89
imp 2394 39460
all 39461
imp 447 89
all 39463
imp 39464 89
ind 2394
spec 39463 51 5557
mp 2211 39467 23841
intro 39468
mp 39465 39466 39469
imp 5126 89
all 39471
imp 39472 89
spec 39471 2639 5557
s 23603
+ 39475 1
= 39476 5101
imp 39477 89
all 39478
imp 39479 89
+ 5106 23603
= 17 39481
imp 39482 89
all 39483
imp 39484 89
imp 39485 89
imp 39480 39486
imp 39487 89
imp 39488 89
imp 5099 39489
imp 39490 89
imp 39491 89
imp 394 39492
imp 39493 89
imp 39494 89
all 39495
imp 39496 89
imp 39497 89
all 39498
imp 39499 89
imp 583 39500
= 18112 507
imp 39502 89
all 39503
imp 39504 89
+ 512 16669
= 17 39506
imp 39507 89
all 39508
imp 39509 89
imp 39510 89
imp 39505 39511
imp 39512 89
imp 39513 89
imp 38597 39514
imp 39515 89
imp 39516 89
imp 394 39517
imp 39518 89
imp 39519 89
all 39520
imp 39521 89
imp 39522 89
all 39523
imp 39524 89
imp 2436 39525
all 39526
spec 2255 17 5557
spec 39527 5 39528
spec 39501 1 39529
mp 640 39530 5557
mp 2252 39474 39531
intro 39532
mp 39473 5557 39533
intro 39534
gen 39535
mp 2393 5557 39536
intro 39537
dne 39538
intro 39539
gen 39540
mp 39462 39470 39541
gen 39542
mp 2396 39457 39543
intro 39544
imp 4888 89
imp 3908 646
imp 39260 2295
imp 39548 89
imp 39549 89
all 39550
imp 39551 89
imp 2305 3899
imp 2334 39553
imp 39554 89
imp 39552 39555
imp 39556 89
imp 39557 89
imp 27758 39558
imp 39559 89
imp 39560 89
imp 39547 39561
imp 39562 89
imp 39563 89
all 39564
imp 39565 89
imp 4888 39566
imp 39546 646
imp 39568 89
imp 39567 39569
imp 39570 89
spec 2387 0 5557
mp 4888 5557 5557
intro 39573
dne 39574
intro 39575
mp 39567 5557 39576
mp 39568 39577 27885
intro 39578
mp 39571 39572 39579
intro 39580
mp 2389 5557 39581
intro 39582
imp 2380 89
all 39584
spec 2329 1 5557
spec 2328 5 39586
imp 4086 89
all 39588
imp 39589 89
spec 39588 1 5557
mp 2381 5557 27916
mp 2342 5557 5557
intro 39593
dne 39594
intro 39595
mp 2383 39592 39596
intro 39597
mp 2386 39591 39598
intro 39599
mp 39590 5557 39600
intro 39601
gen 39602
mp 39585 39587 39603
intro 39604
dne 39605
mp 2389 5557 39606
intro 39607
mp 39546 39583 39608
intro 39609
dne 39610
gen 39611
gen 39612
mp 2391 39545 39613
intro 39614
imp 3712 89
all 39616
imp 39617 89
spec 2329 5 5557
spec 39618 1 39619
imp 4037 89
all 39621
imp 39622 89
imp 2832 89
all 39624
imp 39625 89
spec 39624 5 5557
spec 4019 1 5557
mp 2322 39628 5557
intro 39629
mp 4021 39627 39630
intro 39631
mp 39626 5557 39632
intro 39633
gen 39634
mp 2324 5557 39635
intro 39636
dne 39637
mp 39623 5557 39638
intro 39639
gen 39640
mp 2327 39620 39641
intro 39642
dne 39643
gen 39644
gen 39645
mp 2330 39615 39646
intro 39647
imp 256 39618
all 39649
all 39650
= 7 6
imp 39652 89
all 39653
imp 39654 89
imp 36843 39618
imp 2797 2295
imp 39657 89
imp 39658 89
all 39659
imp 39660 89
imp 2305 2809
imp 2763 39662
imp 39663 89
imp 39661 39664
imp 39665 89
imp 39666 89
imp 2263 39667
imp 39668 89
imp 39669 89
imp 2782 39670
imp 39671 89
imp 39672 89
all 39673
imp 39674 89
imp 39675 89
all 39676
imp 39677 89
imp 256 39678
all 39679
spec 39680 208 5557
spec 39656 1 39681
spec 107 208 5557
mp 39655 39682 39683
gen 39684
intro 39685
all 39656
imp 39650 39687
all 39688
imp 1416 2328
all 39690
ind 39650
imp 112 201
imp 398 39693
spec 26275 0 26276
spec 39694 1 39695
mp 1416 39696 5557
mp 112 39697 29075
mp 195 26270 39698
intro 39699
dne 39700
intro 39701
gen 39702
mp 39691 39692 39703
imp 2346 89
imp 1600 646
imp 27772 3958
imp 39707 89
imp 39708 89
all 39709
imp 39710 89
imp 39711 3966
imp 39712 89
imp 39713 89
imp 39706 39714
imp 39715 89
imp 39716 89
imp 27757 39717
imp 39718 89
imp 39719 89
all 39720
imp 39721 89
spec 39616 0 5557
imp 2346 646
= 64 5
imp 39725 89
imp 38660 39726
imp 39727 89
imp 39728 89
all 39729
imp 39730 89
imp 207 2366
imp 2360 39732
imp 39733 89
imp 39731 39734
imp 39735 89
imp 39736 89
imp 35154 39737
imp 39738 89
imp 39739 89
imp 39724 39740
imp 39741 89
spec 39720 1 5557
mp 39724 5557 27885
imp 39238 809
imp 39745 89
imp 39746 89
imp 394 39747
imp 39748 89
imp 39749 89
all 39750
imp 39751 89
imp 39752 89
all 39753
imp 39754 89
imp 56 89
imp 39755 39756
imp 39757 89
spec 39729 51 5557
spec 2211 17 5557
mp 39755 5557 39760
mp 56 39761 23809
intro 39762
mp 39758 39759 39763
intro 39764
mp 39731 5557 39765
mp 39733 39766 27917
intro 39767
mp 39736 35169 39768
intro 39769
mp 39739 39744 39770
intro 39771
mp 39742 39743 39772
intro 39773
mp 39722 39723 39774
intro 39775
mp 39618 5557 39776
intro 39777
imp 28672 89
all 39779
imp 39780 89
imp 27025 89
all 39782
imp 39783 89
imp 945 39784
spec 39785 1 5557
+ 381 1
= 39787 17
imp 39788 89
all 39789
imp 39790 89
= 7 381
imp 39792 89
all 39793
imp 39794 89
s 27902
= 184 39796
imp 39797 89
all 39798
imp 39799 89
+ 39796 1
= 39801 5
imp 39802 89
all 39803
imp 39804 89
imp 39805 201
imp 39800 39806
s 55
spec 26275 39808 26276
spec 39807 5 39809
= 208 39808
imp 16572 201
spec 125 208 5557
spec 39812 39808 39813
= 1 381
= 381 1
= 381 208
refl 39808
law 39818
subst 39817 55 1 23809 39819
subst 39816 208 4744 16593 39820
subst 39816 4744 246 16574 39821
subst 39815 39808 246 39822 39819
subst 16572 246 39808 39823 16594
mp 39811 39814 39824
mp 39795 39810 39825
= 3090 17
imp 39827 89
all 39828
imp 39829 89
= 39787 2986
imp 39831 89
all 39832
imp 39833 89
= 39801 17917
imp 39835 89
all 39836
imp 39837 89
= 17918 5
imp 39839 89
all 39840
imp 39841 89
imp 39842 39805
imp 39838 39843
s 29579
+ 39845 1
= 39846 17
imp 39847 89
all 39848
imp 39849 89
= 39846 5
imp 39851 89
all 39852
imp 39853 89
imp 123 39854
imp 39850 39855
all 39856
spec 140 39808 5557
spec 39857 821 39858
spec 39844 5 39859
= 39801 2954
imp 39861 89
all 39862
imp 39863 89
imp 123 39864
imp 599 39865
imp 2532 39866
= 39801 16898
imp 39868 89
all 39869
imp 39870 89
imp 123 39871
imp 599 39872
imp 2763 39873
all 39874
= 39801 163
imp 39876 89
all 39877
imp 39878 89
imp 123 39879
imp 599 39880
imp 2360 39881
all 39882
all 39883
spec 2224 51 5557
spec 39884 127 39885
spec 39875 1 39886
spec 39867 1 39887
imp 2260 89
imp 9344 89
imp 39890 3089
spec 258 127 5557
spec 39891 51 39892
mp 39889 39893 5557
mp 2304 39888 39894
= 2306 0
mul0 127
law 39897
subst 39896 0 1 26320 39898
subst 3095 821 0 39899 33936
mp 1600 5557 39900
intro 39901
mp 206 39902 29077
intro 39903
mp 7728 29076 39904
mp 250 39895 39905
mp 107 39906 17932
mp 39834 39860 39907
imp 36339 39842
spec 125 821 5557
spec 39909 5 39910
mp 2362 39911 5557
mp 39830 39908 39912
mp 39791 39826 39913
mp 256 39786 39914
imp 3560 89
all 39916
imp 39917 89
imp 28816 89
all 39919
imp 39920 89
imp 31772 89
all 39922
imp 39923 89
= 283 0
imp 5490 39925
imp 3304 39925
imp 18033 5227
all 39928
all 39929
imp 39930 18076
imp 39931 89
imp 39932 89
imp 394 39933
imp 39934 89
imp 39935 89
all 39936
imp 39937 89
imp 39938 89
all 39939
imp 39940 89
imp 39941 3510
imp 39942 89
imp 39943 89
all 39944
imp 39945 89
imp 39946 28805
imp 39947 89
imp 39948 89
imp 39927 39949
imp 39950 89
imp 39951 89
imp 39926 39952
imp 39953 89
imp 39954 89
all 39955
imp 39956 89
spec 39922 183 5557
= 183 0
imp 3310 39959
imp 1288 39959
imp 17973 3328
all 39962
all 39963
imp 39964 18016
imp 39965 89
imp 39966 89
imp 394 39967
imp 39968 89
imp 39969 89
all 39970
imp 39971 89
imp 39972 89
all 39973
imp 39974 89
imp 39975 27323
imp 39976 89
imp 39977 89
all 39978
imp 39979 89
imp 2764 3355
imp 3292 39981
imp 39982 89
imp 39980 39983
imp 39984 89
imp 39985 89
imp 39961 39986
imp 39987 89
imp 39988 89
imp 39960 39989
imp 39990 89
spec 39955 5 5557
mp 3310 5557 5557
intro 39993
dne 39994
intro 39995
mp 39960 5557 39996
mp 1288 5557 5557
intro 39998
dne 39999
intro 40000
mp 39961 5557 40001
imp 5096 2738
all 40003
all 40004
= 39079 5101
imp 40006 89
all 40007
imp 40008 89
+ 5106 30864
= 17 40010
imp 40011 89
all 40012
imp 40013 89
imp 40014 89
imp 40009 40015
imp 40016 89
imp 40017 89
imp 40005 40018
imp 40019 89
imp 40020 89
imp 394 40021
imp 40022 89
imp 40023 89
all 40024
imp 40025 89
imp 40026 89
all 40027
imp 40028 89
* 16539 5
= 40030 142
imp 40031 89
imp 40029 40032
imp 40033 89
spec 39978 16539 5557
= 38047 17978
imp 40036 89
all 40037
imp 40038 89
+ 17983 38045
= 17 40040
imp 40041 89
all 40042
imp 40043 89
imp 40044 89
imp 40039 40045
imp 40046 89
imp 40047 89
imp 39964 40048
imp 40049 89
imp 40050 89
imp 394 40051
imp 40052 89
imp 40053 89
all 40054
imp 40055 89
imp 40056 89
all 40057
imp 40058 89
imp 3382 40059
spec 38104 17 38105
spec 40060 1 40061
mp 2797 40062 5557
mp 40029 5557 40063
= 29301 1
* 399 64
= 29286 1
= 29286 3350
refl 40066
law 40069
subst 40068 64 127 5557 40070
subst 40067 29236 142 5557 40071
* 1 400
= 1 29286
* 1 16898
= 29292 59
refl 40075
law 40077
subst 40076 16898 400 16912 40078
spec 35679 5 35680
* 2765 5
= 29308 2639
refl 40081
law 40083
subst 40082 2765 16539 16613 40084
= 1 29308
spec 29251 5 35689
subst 40086 40081 40066 40087 40084
subst 40067 40081 40030 40085 40088
subst 40067 40030 40075 40080 40089
subst 40067 40075 40073 40079 40090
subst 40074 40066 40073 40091 40070
subst 40065 40075 40073 40079 40080
subst 40065 40073 40066 40092 40093
subst 40065 40066 142 40072 40094
mp 40031 40064 40095
intro 40096
mp 40034 40035 40097
intro 40098
mp 39980 5557 40099
= 3350 0
mul0 399
law 40102
subst 40101 0 127 7843 40103
= 1 38379
refl 29236
law 40106
subst 40105 29236 142 5557 40107
subst 13888 29236 0 40104 40108
mp 1288 5557 40109
intro 40110
mp 2361 5630 40111
intro 40112
intro 40113
mp 39982 40100 40114
intro 40115
mp 39985 40002 40116
intro 40117
mp 39988 39997 40118
intro 40119
mp 39991 39992 40120
intro 40121
mp 39957 39958 40122
intro 40123
intro 40124
mp 2294 5557 5557
intro 40126
intro 40127
mp 39657 5557 40128
intro 40129
dne 40130
mp 2294 40125 40131
intro 40132
mp 2797 5557 5557
intro 40134
intro 40135
mp 39657 5557 40136
intro 40137
dne 40138
mp 2797 40133 40139
intro 40140
mp 39658 40141 5557
mp 39924 5557 40142
intro 40143
gen 40144
mp 39660 5557 40145
intro 40146
dne 40147
intro 40148
mp 39663 5557 5557
intro 40150
intro 40151
mp 39665 5557 40152
intro 40153
dne 40154
mp 39663 40149 40155
intro 40156
mp 39661 5557 5557
intro 40158
intro 40159
mp 39665 5557 40160
intro 40161
dne 40162
mp 39661 40157 40163
intro 40164
mp 39666 5557 5557
intro 40166
intro 40167
mp 39668 5557 40168
intro 40169
dne 40170
mp 39666 40165 40171
intro 40172
mp 39668 5557 37436
intro 40174
dne 40175
mp 2263 40173 40176
intro 40177
mp 39669 5557 5557
intro 40179
intro 40180
mp 39671 5557 40181
intro 40182
dne 40183
mp 39669 40178 40184
intro 40185
mp 2782 5557 5557
intro 40187
intro 40188
mp 39671 5557 40189
intro 40190
dne 40191
mp 2782 40186 40192
intro 40193
mp 39672 40194 5557
mp 39921 5557 40195
intro 40196
gen 40197
mp 39674 5557 40198
intro 40199
dne 40200
mp 39918 5557 40201
intro 40202
gen 40203
mp 39677 39915 40204
intro 40205
dne 40206
mp 39781 5557 40207
intro 40208
gen 40209
mp 2364 5557 40210
intro 40211
dne 40212
mp 39618 5557 40213
intro 40214
mp 2366 39778 40215
intro 40216
dne 40217
mp 39618 5557 40218
intro 40219
mp 206 5557 5557
intro 40221
dne 40222
intro 40223
intro 40224
mp 39733 39766 40225
intro 40226
mp 39736 35169 40227
intro 40228
mp 39739 39744 40229
intro 40230
mp 39742 39743 40231
intro 40232
mp 39722 39723 40233
intro 40234
mp 39618 5557 40235
intro 40236
mp 207 40220 40237
intro 40238
dne 40239
mp 39618 5557 40240
intro 40241
intro 28904
mp 39733 39766 40243
intro 40244
mp 39736 35169 40245
intro 40246
mp 39739 39744 40247
intro 40248
mp 39742 39743 40249
intro 40250
mp 39722 39723 40251
intro 40252
mp 39618 5557 40253
intro 40254
mp 39705 40242 40255
intro 40256
dne 40257
intro 40258
imp 3048 39784
spec 40260 1 5557
imp 136 201
imp 1150 40262
spec 26275 5 26276
spec 40263 17 40264
mp 256 40265 5557
= 423 6
imp 40267 89
all 40268
imp 40269 89
imp 40270 136
spec 835 5 5557
spec 40271 17 40272
mp 287 40273 5557
mp 901 40266 40274
mp 945 40261 40275
intro 40276
gen 40277
mp 39680 40259 40278
intro 40279
gen 40280
intro 40281
gen 40282
mp 39689 39704 40283
mp 39651 39686 40284
gen 40285
mp 2330 39648 40286
intro 40287
s 23865
+ 40289 1
= 40290 17978
imp 40291 89
all 40292
imp 40293 89
+ 17983 23865
= 17 40295
imp 40296 89
all 40297
imp 40298 89
imp 40299 89
imp 40294 40300
imp 40301 89
imp 40302 89
imp 17976 40303
imp 40304 89
imp 40305 89
imp 394 40306
imp 40307 89
imp 40308 89
all 40309
imp 40310 89
imp 40311 89
all 40312
imp 40313 89
= 7 903
imp 40315 89
all 40316
imp 40317 89
* 1 903
+ 40319 5
= 399 40320
imp 40321 89
all 40322
imp 40323 89
imp 40324 89
imp 40318 40325
imp 40326 89
imp 40327 329
imp 17973 40328
all 40329
all 40330
imp 40331 89
imp 40302 40332
imp 40333 89
imp 40334 89
all 40335
imp 40336 89
imp 40337 89
all 40338
imp 1033 329
imp 18033 40340
all 40341
all 40342
imp 40343 89
imp 18075 40344
imp 40345 89
imp 40346 89
all 40347
imp 40348 89
imp 40349 89
all 40350
imp 40351 89
= 703 1103
imp 40353 89
all 40354
imp 40355 89
imp 40356 89
imp 1101 40357
imp 40358 89
imp 40359 329
imp 611 40360
all 40361
all 40362
imp 40363 89
imp 628 40364
imp 40365 89
imp 40366 89
all 40367
imp 40368 89
imp 40369 89
all 40370
imp 40371 89
all 40372
all 40373
spec 1126 5 5557
spec 40374 1 40375
spec 1124 283 40376
spec 40352 3203 40377
s 23890
+ 40379 1
= 40380 18038
imp 40381 89
all 40382
imp 40383 89
+ 18043 23890
= 17 40385
imp 40386 89
all 40387
imp 40388 89
imp 40389 89
imp 40384 40390
imp 40391 89
imp 40392 89
imp 18036 40393
imp 40394 89
imp 40395 89
imp 394 40396
imp 40397 89
imp 40398 89
all 40399
imp 40400 89
imp 40401 89
all 40402
imp 40403 89
imp 4250 2738
all 40405
all 40406
s 24021
+ 40408 1
= 40409 4256
imp 40410 89
all 40411
imp 40412 89
+ 4261 24021
= 17 40414
imp 40415 89
all 40416
imp 40417 89
imp 40418 89
imp 40413 40419
imp 40420 89
imp 40421 89
imp 40407 40422
imp 40423 89
imp 40424 89
imp 394 40425
imp 40426 89
imp 40427 89
all 40428
imp 40429 89
imp 40430 89
all 40431
imp 40432 89
= 127 387
imp 40434 89
all 40435
imp 40436 89
imp 40437 89
imp 385 40438
imp 40439 89
= 262 322
imp 40441 89
all 40442
imp 40443 89
imp 40444 89
imp 320 40445
imp 40446 89
= 262 2540
imp 40448 89
all 40449
imp 40450 89
imp 40451 89
imp 2539 40452
imp 40453 89
imp 40447 40454
imp 18033 40455
all 40456
all 40457
= 127 40385
imp 40459 89
all 40460
imp 40461 89
imp 40462 89
imp 40384 40463
imp 40464 89
imp 40465 89
imp 40458 40466
imp 40467 89
imp 40468 89
imp 40440 40469
imp 40470 89
imp 40471 89
all 40472
imp 40473 89
spec 40431 5 5557
spec 40472 1 5557
= 379 39845
imp 40477 89
all 40478
imp 40479 89
* 1 39845
+ 40481 51
= 142 40482
imp 40483 89
all 40484
imp 40485 89
imp 40486 89
imp 40480 40487
imp 40488 89
= 246 480
imp 40490 89
all 40491
imp 40492 89
* 51 142
s 40494
= 7 40495
imp 40496 89
all 40497
imp 40498 89
* 1 40495
+ 40500 5
= 262 40501
imp 40502 89
all 40503
imp 40504 89
imp 40505 89
imp 40499 40506
imp 40507 89
= 7 39796
imp 40509 89
all 40510
imp 40511 89
* 1 39796
+ 40513 5
= 127 40514
imp 40515 89
all 40516
imp 40517 89
imp 40518 89
imp 40512 40519
imp 40520 89
imp 40508 40521
imp 22589 40522
spec 40330 0 5557
spec 40523 51 40524
spec 455 262 5557
mp 40493 40525 40526
mp 40489 40527 5557
mp 394 5557 40528
= 5 485
imp 40530 89
* 403 262
s 40532
= 2266 40533
imp 40534 89
all 40535
imp 40536 89
* 1 40533
+ 40538 2264
= 399 40539
imp 40540 89
all 40541
imp 40542 89
imp 40543 89
imp 40537 40544
imp 40545 89
= 16485 675
imp 40547 89
all 40548
imp 40549 89
= 16520 1229
imp 40551 89
all 40552
imp 40553 89
* 16519 399
s 40555
= 7 40556
imp 40557 89
all 40558
imp 40559 89
* 1 40556
+ 40561 5
= 485 40562
imp 40563 89
all 40564
imp 40565 89
imp 40566 89
imp 40560 40567
imp 40568 89
* 16519 142
s 40570
= 7 40571
imp 40572 89
all 40573
imp 40574 89
* 1 40571
+ 40576 5
= 262 40577
imp 40578 89
all 40579
imp 40580 89
imp 40581 89
imp 40575 40582
imp 40583 89
imp 40569 40584
imp 40554 40585
imp 1110 40327
imp 4250 40587
all 40588
spec 40589 6 5557
spec 40586 24297 40590
= 16520 6
imp 40592 89
all 40593
imp 40594 89
imp 18560 40595
spec 190 6 5557
spec 40596 485 40597
mp 742 40598 5557
mp 40550 40591 40599
* 283 399
s 40601
= 7 40602
imp 40603 89
all 40604
imp 40605 89
* 1 40602
+ 40607 5
= 485 40608
imp 40609 89
all 40610
imp 40611 89
imp 40612 89
imp 40606 40613
imp 40614 89
= 2535 40556
imp 40616 89
all 40617
imp 40618 89
+ 40561 2533
= 485 40620
imp 40621 89
all 40622
imp 40623 89
imp 40624 89
imp 40619 40625
imp 40626 89
imp 40615 40627
imp 34750 40628
* 403 485
s 40630
= 2725 40631
imp 40632 89
all 40633
imp 40634 89
* 1 40631
+ 40636 2723
= 537 40637
imp 40638 89
all 40639
imp 40640 89
imp 40641 89
imp 40635 40642
imp 40643 89
imp 1110 40644
imp 654 40645
all 40646
spec 40647 5 5557
spec 40629 1 40648
mp 742 40649 5557
all 40589
imp 2056 1143
all 40652
all 40653
imp 370 40615
imp 8915 40655
imp 40654 40656
* 183 703
s 40658
= 7 40659
imp 40660 89
all 40661
imp 40662 89
* 1 40659
+ 40664 5
= 650 40665
imp 40666 89
all 40667
imp 40668 89
imp 40669 89
imp 40663 40670
imp 40671 89
imp 40672 1110
imp 1722 40673
all 40674
all 40675
imp 40327 1110
imp 4250 40677
imp 40676 40678
all 40679
* 183 650
s 40681
= 7 40682
imp 40683 89
all 40684
imp 40685 89
* 1 40682
+ 40687 5
= 1221 40688
imp 40689 89
all 40690
imp 40691 89
imp 40692 89
imp 40686 40693
imp 40694 89
imp 40695 1142
imp 1018 40696
all 40697
all 40698
imp 1033 1142
imp 1150 40700
imp 40699 40701
all 40702
all 40703
* 183 1221
s 40705
= 7 40706
imp 40707 89
all 40708
imp 40709 89
* 1 40706
+ 40711 5
= 1342 40712
imp 40713 89
all 40714
imp 40715 89
imp 40716 89
imp 40710 40717
imp 40718 89
= 650 1026
imp 40720 89
all 40721
imp 40722 89
imp 40723 89
imp 1024 40724
imp 40725 89
imp 40719 40726
imp 1018 40727
all 40728
all 40729
= 537 1074
imp 40731 89
all 40732
imp 40733 89
imp 40734 89
imp 1072 40735
imp 40736 89
imp 40737 40672
imp 1150 40738
imp 40730 40739
all 40740
all 40741
all 40742
* 183 1342
s 40744
= 7 40745
imp 40746 89
all 40747
imp 40748 89
* 1 40745
+ 40750 5
= 1305 40751
imp 40752 89
all 40753
imp 40754 89
imp 40755 89
imp 40749 40756
imp 40757 89
imp 40758 1033
imp 1018 40759
all 40760
all 40761
imp 1157 40695
imp 1150 40763
imp 40762 40764
all 40765
all 40766
all 40767
all 40768
= 1334 1135
imp 40770 89
all 40771
imp 40772 89
imp 40773 89
imp 1133 40774
imp 40775 89
imp 40776 1033
imp 1018 40777
all 40778
all 40779
= 1342 1026
imp 40781 89
all 40782
imp 40783 89
imp 40784 89
imp 1024 40785
imp 40786 89
imp 1157 40787
imp 1150 40788
imp 40780 40789
all 40790
all 40791
all 40792
all 40793
all 40794
spec 1166 262 5557
spec 40795 142 40796
spec 40769 127 40797
spec 40743 17 40798
spec 40704 711 40799
spec 40680 5 40800
spec 40657 1 40801
mp 40651 40802 5557
mp 17973 40803 5557
mp 329 40804 5557
mp 40327 40650 40805
mp 40546 40600 40806
intro 40807
imp 3096 18560
imp 136 40809
spec 225 5 5557
spec 40810 485 40811
spec 40271 485 40272
mp 17973 40813 5557
mp 7804 40812 40814
mp 40531 40815 5557
mp 742 40808 40816
mp 2278 5557 40817
intro 40818
* 17 650
s 40820
+ 40821 1
* 16478 142
s 40823
= 40822 40824
imp 40825 89
all 40826
imp 40827 89
* 1 40824
+ 40829 40820
= 262 40830
imp 40831 89
all 40832
imp 40833 89
imp 40834 89
imp 40828 40835
imp 40836 89
subst 2336 5 485 5557 6457
* 2060 142
s 40839
= 2535 40840
imp 40841 89
all 40842
imp 40843 89
* 1 40840
+ 40845 2533
= 262 40846
imp 40847 89
all 40848
imp 40849 89
imp 40850 89
imp 40844 40851
imp 40852 89
s 26440
= 7 40854
imp 40855 89
all 40856
imp 40857 89
* 1 40854
+ 40859 5
= 142 40860
imp 40861 89
all 40862
imp 40863 89
imp 40864 89
imp 40858 40865
imp 40866 89
= 1283 40854
imp 40868 89
all 40869
imp 40870 89
+ 40859 485
= 142 40872
imp 40873 89
all 40874
imp 40875 89
imp 40876 89
imp 40871 40877
imp 40878 89
= 6578 26876
imp 40880 89
all 40881
imp 40882 89
* 1 26876
+ 40884 537
= 262 40885
imp 40886 89
all 40887
imp 40888 89
imp 40889 89
imp 40883 40890
imp 40891 89
= 7 26876
imp 40893 89
all 40894
imp 40895 89
+ 40884 5
= 262 40897
imp 40898 89
all 40899
imp 40900 89
imp 40901 89
imp 40896 40902
imp 40903 89
imp 40904 35030
imp 40892 40905
= 184 29615
imp 40907 89
all 40908
imp 40909 89
* 1 29615
+ 40911 17
= 399 40912
imp 40913 89
all 40914
imp 40915 89
imp 40916 89
imp 40910 40917
imp 40918 89
= 7 29615
imp 40920 89
all 40921
imp 40922 89
+ 40911 5
= 399 40924
imp 40925 89
all 40926
imp 40927 89
imp 40928 89
imp 40923 40929
imp 40930 89
imp 40931 119
imp 40919 40932
all 40933
= 184 40602
imp 40935 89
all 40936
imp 40937 89
+ 40607 17
= 485 40939
imp 40940 89
all 40941
imp 40942 89
imp 40943 89
imp 40938 40944
imp 40945 89
imp 40615 119
imp 40946 40947
all 40948
all 40949
= 537 351
imp 40951 89
all 40952
imp 40953 89
imp 40954 89
imp 349 40955
imp 40956 89
= 537 363
imp 40958 89
all 40959
imp 40960 89
imp 40961 89
imp 362 40962
imp 40963 89
imp 40964 119
imp 40957 40965
all 40966
all 40967
all 40968
spec 376 127 5557
spec 40969 17 40970
spec 40950 485 40971
spec 40934 399 40972
spec 40906 1 40973
* 675 262
s 40975
= 1283 40976
imp 40977 89
all 40978
imp 40979 89
* 1 40976
+ 40981 485
= 399 40982
imp 40983 89
all 40984
imp 40985 89
imp 40986 89
imp 40980 40987
imp 40988 89
= 6578 675
imp 40990 89
all 40991
imp 40992 89
= 5231 1229
imp 40994 89
all 40995
imp 40996 89
* 1229 399
s 40998
= 7 40999
imp 41000 89
all 41001
imp 41002 89
* 1 40999
+ 41004 5
= 485 41005
imp 41006 89
all 41007
imp 41008 89
imp 41009 89
imp 41003 41010
imp 41011 89
imp 41012 40904
imp 40997 41013
spec 40589 485 5557
spec 41014 399 41015
spec 107 711 5557
mp 40993 41016 41017
mp 40989 41018 5557
mp 40879 40974 41019
= 184 947
imp 41021 89
all 41022
imp 41023 89
* 1 947
+ 41025 17
= 262 41026
imp 41027 89
all 41028
imp 41029 89
imp 41030 89
imp 41024 41031
imp 41032 89
subst 41033 5 485 5557 5557
mp 40867 41020 41034
subst 40853 399 1 41035 5557
subst 40837 485 5 40838 41036
mp 2278 5557 41037
intro 41038
mp 40531 40819 41039
intro 41040
dne 41041
intro 41042
intro 41043
gen 41044
gen 41045
mp 17976 5557 41046
mp 40302 41047 5557
intro 41048
mp 40305 40529 41049
intro 41050
mp 40308 40476 41051
intro 41052
mp 40474 40475 41053
intro 41054
intro 41055
mp 40331 5557 5557
intro 41057
intro 41058
mp 40333 5557 41059
intro 41060
dne 41061
mp 40331 41056 41062
intro 41063
mp 40302 5557 5557
intro 41065
intro 41066
mp 40333 5557 41067
intro 41068
dne 41069
mp 40302 41064 41070
intro 41071
mp 40334 41072 5557
mp 40433 5557 41073
intro 41074
gen 41075
mp 40336 5557 41076
intro 41077
dne 41078
mp 40404 5557 41079
intro 41080
gen 41081
mp 40339 40378 41082
intro 41083
dne 41084
intro 41085
mp 628 5557 5557
intro 41087
intro 41088
mp 630 5557 41089
intro 41090
dne 41091
mp 628 41086 41092
intro 41093
mp 614 5557 5557
intro 41095
intro 41096
mp 630 5557 41097
intro 41098
dne 41099
mp 614 41094 41100
intro 41101
mp 631 5557 5557
intro 41103
intro 41104
mp 633 5557 41105
intro 41106
dne 41107
mp 631 41102 41108
intro 41109
mp 394 5557 5557
intro 41111
intro 41112
mp 633 5557 41113
intro 41114
dne 41115
mp 394 41110 41116
intro 41117
mp 634 41118 5557
mp 40314 5557 41119
intro 41120
gen 41121
mp 636 5557 41122
intro 41123
dne 41124
mp 17969 5557 41125
intro 41126
gen 41127
mp 639 5557 41128
intro 41129
dne 41130
intro 41131
gen 41132
gen 41133
gen 41134
mp 2256 40288 41135
intro 41136
+ 29123 1
= 41138 163
imp 41139 89
all 41140
imp 41141 89
= 2214 29123
imp 41143 89
all 41144
imp 41145 89
= 2447 8601
imp 41147 89
all 41148
imp 41149 89
+ 8601 1
= 41151 5
imp 41152 89
all 41153
imp 41154 89
imp 41155 17892
imp 41150 41156
spec 18325 3639 18327
spec 41157 70 41158
= 18291 29123
imp 41160 89
all 41161
imp 41162 89
spec 18311 3639 18328
mp 18299 41164 18380
+ 161 17
+ 41166 1
= 41167 29123
imp 41168 89
all 41169
imp 41170 89
= 18291 41166
imp 41172 89
all 41173
imp 41174 89
+ 2445 127
= 18305 41176
imp 41177 89
all 41178
imp 41179 89
+ 41176 1
= 41181 5
imp 41182 89
all 41183
imp 41184 89
imp 41185 18309
imp 41180 41186
+ 163 5
spec 18416 41188 18418
spec 41187 3639 41189
spec 18435 5 18469
mp 18424 41191 18471
mp 599 41192 5557
mp 41175 41190 41193
= 41188 3639
= 41166 1
imp 41196 41185
spec 125 41188 5557
spec 41197 3639 41198
+ 5 5127
= 1 29123
= 29123 1
* 17020 5
* 17019 17
= 41204 1
+ 380 163
+ 27902 161
= 41207 1
+ 5 163
+ 17 161
= 41210 25
refl 41209
law 41212
subst 41211 163 5127 18347 41213
= 41207 18503
spec 56 5 5557
refl 41206
law 41217
subst 41215 380 5 41216 41218
subst 41208 41209 41200 41214 41219
* 17019 1
+ 55 2306
= 41221 41222
spec 16564 127 16565
spec 41223 5 41224
subst 41205 41206 41200 41220 41225
= 29123 2639
refl 3639
law 41228
subst 41227 283 17020 17073 41229
subst 41202 41203 41200 41226 41230
subst 41201 3639 41200 41231 41229
+ 5127 5
spec 18341 5 18342
= 41166 42
refl 41188
law 41236
subst 41235 163 5127 18347 41237
subst 41196 41233 41200 41234 41238
subst 41196 41200 3639 41232 41239
mp 41195 41199 41240
mp 41171 41194 41241
mp 41163 41165 41242
mp 41146 41159 41243
= 41151 2986
imp 41245 89
all 41246
imp 41247 89
imp 136 41248
imp 1599 41249
* 480 17
+ 41251 1
= 41252 2954
imp 41253 89
all 41254
imp 41255 89
imp 123 41256
imp 6502 41257
all 41258
+ 26437 1
= 41260 163
imp 41261 89
all 41262
imp 41263 89
imp 123 41264
imp 19178 41265
all 41266
all 41267
spec 172 283 5557
spec 41268 17 41269
spec 41259 5 41270
spec 41250 1 41271
mp 1904 41272 5557
mp 123 41273 5557
mp 41142 41244 41274
intro 41275
intro 41276
intro 41277
gen 41278
gen 41279
gen 41280
gen 41281
mp 2225 41137 41282
intro 41283
= 51 387
imp 41285 89
all 41286
imp 41287 89
imp 41288 89
imp 385 41289
imp 41290 89
= 51 322
imp 41292 89
all 41293
imp 41294 89
imp 41295 89
imp 320 41296
imp 41297 89
s 24827
+ 41299 1
= 41300 405
imp 41301 89
all 41302
imp 41303 89
+ 410 24827
= 51 41305
imp 41306 89
all 41307
imp 41308 89
imp 41309 89
imp 41304 41310
imp 41311 89
imp 41298 41312
imp 398 41313
all 41314
all 41315
imp 41291 89
imp 41316 41317
imp 41318 89
imp 41319 89
imp 41291 41320
imp 41321 89
imp 41322 89
all 41323
imp 41324 89
spec 2209 51 5557
s 23214
= 379 41327
imp 41328 89
all 41329
imp 41330 89
* 1 41327
+ 41332 51
= 51 41333
imp 41334 89
all 41335
imp 41336 89
imp 41337 89
imp 41331 41338
imp 41339 89
* 183 51
s 41341
= 7 41342
imp 41343 89
all 41344
imp 41345 89
* 1 41342
+ 41347 5
= 51 41348
imp 41349 89
all 41350
imp 41351 89
imp 41352 89
imp 41346 41353
imp 41354 89
+ 18353 1
* 403 51
s 41357
= 41356 41358
imp 41359 89
all 41360
imp 41361 89
* 1 41358
+ 41363 5127
= 51 41364
imp 41365 89
all 41366
imp 41367 89
imp 41368 89
imp 41362 41369
imp 41370 89
imp 41355 41371
imp 398 41372
all 41373
all 41374
imp 41340 89
imp 41375 41376
imp 41377 89
imp 41378 89
imp 41340 41379
imp 41380 89
spec 41323 51 5557
+ 378 0
= 41383 41327
spec 41329 0 5557
= 41383 1
+ 51 51
= 1 41327
= 41327 1
= 1 41387
= 41387 1
+ 51 0
s 41392
= 41393 208
add0 51
law 41395
refl 41393
law 41397
subst 41394 41392 51 41396 41398
addS 51 0
law 41400
subst 41391 41393 378 41399 41401
refl 41387
law 41403
subst 41390 41387 378 41402 41404
= 41327 208
refl 41327
law 41407
subst 41406 23214 51 23226 41408
subst 41389 378 41387 41405 41409
subst 41388 41327 41387 41410 41408
+ 41387 0
add0 41387
law 41413
= 41383 16578
refl 41383
law 41416
subst 41415 378 41387 41405 41417
subst 41386 41412 41387 41414 41418
subst 41386 41387 41327 41411 41419
mp 41384 41385 41420
intro 41421
mp 41331 5557 41422
* 0 41327
+ 41424 51
= 51 41425
spec 41335 0 5557
= 1 41425
= 41425 1
+ 0 51
spec 3 51 5557
= 41425 4744
= 41424 1
* 0 41387
spec 49 41387 5557
= 41424 48
refl 41424
law 41437
subst 41436 41327 41387 41410 41438
subst 41433 41434 0 41435 41439
refl 41425
law 41441
subst 41432 41424 0 41440 41442
subst 41429 41430 51 41431 41443
subst 41428 41425 51 41444 41442
mp 41426 41427 41445
intro 41446
mp 41337 41423 41447
intro 41448
mp 41340 5557 41449
= 184 17
imp 41451 89
all 41452
imp 41453 89
spec 196 5 5557
= 2 17
imp 41456 89
all 41457
imp 41458 89
= 423 0
imp 41460 89
all 41461
imp 41462 89
imp 112 18560
imp 41463 41464
imp 123 18542
imp 5652 41466
all 41467
spec 140 6 5557
spec 41468 0 41469
spec 41465 5 41470
mp 398 41471 5557
spec 112 5 5557
mp 41459 41472 41473
mp 41454 41455 41474
intro 41475
dne 41476
intro 41477
intro 41478
gen 41479
gen 41480
mp 41375 5557 41481
mp 41340 41482 41449
intro 41483
mp 41378 41450 41484
intro 41485
mp 41381 41382 41486
intro 41487
mp 41325 41326 41488
intro 41489
gen 41490
mp 2212 41284 41491
intro 41492
imp 16524 206
= 1219 480
= 674 2062
imp 41496 89
all 41497
imp 41498 89
+ 2067 262
= 17 41500
imp 41501 89
all 41502
imp 41503 89
imp 41504 89
imp 41499 41505
imp 41506 89
imp 41507 89
imp 2059 41508
imp 41509 89
imp 41510 89
imp 394 41511
imp 41512 89
imp 41513 89
all 41514
imp 41515 89
imp 41516 89
all 41517
imp 41518 89
imp 41519 1874
imp 41520 89
imp 41521 89
imp 41495 41522
imp 41523 89
imp 41524 89
all 41525
imp 41526 89
imp 41527 89
all 41528
imp 41529 89
imp 41530 89
all 41531
imp 41532 89
imp 41533 89
all 41534
imp 41535 89
imp 34102 41536
imp 41537 89
imp 41494 41538
imp 41539 89
imp 41540 89
all 41541
imp 41542 89
all 41543
imp 2180 41544
all 41545
imp 599 206
= 1219 0
= 674 381
imp 41549 89
all 41550
imp 41551 89
+ 386 262
= 17 41553
imp 41554 89
all 41555
imp 41556 89
imp 41557 89
imp 41552 41558
imp 41559 89
imp 41560 89
imp 808 41561
imp 41562 89
imp 41563 89
imp 394 41564
imp 41565 89
imp 41566 89
all 41567
imp 41568 89
imp 41569 89
all 41570
imp 41571 89
imp 41572 1874
imp 41573 89
imp 41574 89
imp 41548 41575
imp 41576 89
imp 41577 89
all 41578
imp 41579 89
imp 41580 89
all 41581
imp 41582 89
imp 41583 89
all 41584
imp 41585 89
imp 41586 89
all 41587
imp 41588 89
imp 34111 41589
imp 41590 89
imp 41547 41591
imp 41592 89
imp 41593 89
all 41594
imp 41595 89
all 41596
ind 2180
imp 250 646
imp 41572 781
imp 41600 89
imp 41601 89
imp 13992 41602
imp 41603 89
imp 41604 89
all 41605
imp 41606 89
imp 41607 89
all 41608
imp 41609 89
imp 41610 89
all 41611
imp 41612 89
imp 41613 89
all 41614
imp 41615 89
imp 2842 41616
imp 41617 89
imp 41599 41618
imp 41619 89
spec 41594 0 5557
imp 250 41620
spec 804 0 5557
spec 41622 1 41623
mp 250 41624 29080
mp 41620 41621 41625
intro 41626
mp 41596 5557 41627
intro 41628
imp 250 1417
imp 41572 2019
imp 41631 89
imp 41632 89
imp 13992 41633
imp 41634 89
imp 41635 89
all 41636
imp 41637 89
imp 41638 89
all 41639
imp 41640 89
imp 41641 89
all 41642
imp 41643 89
imp 41644 89
all 41645
imp 41646 89
imp 2842 41647
imp 41648 89
imp 41630 41649
imp 41650 89
spec 41594 51 5557
spec 1498 0 5557
subst 41651 0 1 26320 41653
mp 41651 41652 41654
intro 41655
mp 41596 5557 41656
intro 41657
mp 207 41629 41658
intro 41659
dne 41660
gen 41661
mp 41597 41598 41662
spec 213 1 5557
mp 207 41664 5557
= 2112 127
imp 41666 89
all 41667
imp 41668 89
imp 41669 206
= 1910 711
imp 2146 1987
imp 41672 89
imp 41673 89
imp 41671 41674
imp 41675 89
imp 41676 89
all 41677
imp 41678 89
imp 41679 89
all 41680
imp 41681 89
imp 41682 89
all 41683
imp 41684 89
imp 41685 89
all 41686
imp 41687 89
imp 34187 41688
imp 41689 89
imp 41670 41690
imp 41691 89
imp 41692 89
all 41693
imp 41694 89
imp 18585 206
= 1219 537
imp 1642 1874
imp 41698 89
imp 41699 89
imp 41697 41700
imp 41701 89
imp 41702 89
all 41703
imp 41704 89
imp 41705 89
all 41706
imp 41707 89
imp 41708 89
all 41709
imp 41710 89
imp 41711 89
all 41712
imp 41713 89
imp 34173 41714
imp 41715 89
imp 41696 41716
imp 41717 89
imp 41718 89
all 41719
imp 41720 89
spec 41721 1 5557
= 1783 142
imp 41723 89
all 41724
imp 41725 89
imp 41726 206
= 143 263
imp 41728 89
all 41729
imp 41730 89
= 1606 675
imp 1824 31211
imp 41733 89
imp 41734 89
imp 41732 41735
imp 41736 89
imp 41737 89
all 41738
imp 41739 89
imp 41740 89
all 41741
imp 41742 89
imp 41743 89
all 41744
imp 41745 89
imp 41746 89
all 41747
imp 41748 89
imp 41731 41749
imp 41750 89
imp 41727 41751
imp 41752 89
imp 41753 89
all 41754
imp 41755 89
= 674 283
imp 41757 89
all 41758
imp 41759 89
imp 41760 206
= 2051 537
imp 1642 2090
imp 41763 89
imp 41764 89
imp 41762 41765
imp 41766 89
imp 41767 89
all 41768
imp 41769 89
imp 41770 89
all 41771
imp 41772 89
imp 41773 89
all 41774
imp 41775 89
imp 41776 89
all 41777
imp 41778 89
imp 3079 41779
imp 41780 89
imp 41761 41781
imp 41782 89
imp 41783 89
all 41784
imp 31261 89
all 41786
imp 41787 89
spec 41788 6 5557
= 8615 262
imp 41790 89
all 41791
imp 41792 89
imp 41793 206
= 2618 480
imp 41795 89
all 41796
imp 41797 89
= 3757 1229
imp 3819 1757
imp 41800 89
imp 41801 89
imp 8657 41802
imp 41803 89
imp 41804 89
imp 41799 41805
imp 41806 89
imp 41807 89
all 41808
imp 41809 89
imp 41810 89
all 41811
imp 41812 89
imp 41813 89
all 41814
imp 41815 89
imp 41816 89
all 41817
imp 41818 89
imp 41798 41819
imp 41820 89
imp 41794 41821
imp 41822 89
imp 41823 89
all 41824
imp 41825 89
imp 41726 231
imp 1677 1831
imp 41828 89
imp 41829 89
imp 1824 41830
imp 41831 89
imp 41832 89
imp 41732 41833
imp 41834 89
imp 41835 89
all 41836
imp 41837 89
imp 41838 89
all 41839
imp 41840 89
imp 41841 89
all 41842
imp 41843 89
imp 41844 89
all 41845
imp 41846 89
imp 41731 41847
imp 41848 89
imp 41827 41849
imp 41850 89
spec 41824 8 5557
= 18 0
imp 25515 41853
= 8 480
imp 41855 89
all 41856
imp 41857 89
= 648 1229
* 59 3745
= 41860 17
imp 41861 89
imp 772 41862
imp 41863 89
imp 41864 89
imp 738 41865
imp 41866 89
imp 41867 89
imp 8657 41868
imp 41869 89
imp 41870 89
imp 41859 41871
imp 41872 89
imp 41873 89
all 41874
imp 41875 89
imp 41876 89
all 41877
imp 41878 89
imp 41879 89
all 41880
imp 41881 89
imp 41882 89
all 41883
imp 41884 89
imp 41858 41885
imp 41886 89
imp 41854 41887
imp 41888 89
subst 3725 127 183 5557 7842
= 674 127
imp 41891 89
all 41892
imp 41893 89
imp 41894 1600
= 1910 537
imp 1642 1962
imp 41897 89
imp 41898 89
imp 41896 41899
imp 41900 89
imp 41901 89
all 41902
imp 41903 89
imp 41904 89
all 41905
imp 41906 89
imp 41907 89
all 41908
imp 41909 89
imp 41910 89
all 41911
imp 41912 89
imp 34912 41913
imp 41914 89
imp 41895 41915
imp 41916 89
= 5559 142
imp 41918 89
all 41919
imp 41920 89
imp 41921 2262
= 143 399
imp 41923 89
all 41924
imp 41925 89
= 1606 703
imp 28316 89
imp 772 41928
imp 41929 89
imp 41930 89
imp 1677 41931
imp 41932 89
imp 41933 89
imp 6532 41934
imp 41935 89
imp 41936 89
imp 41927 41937
imp 41938 89
imp 41939 89
all 41940
imp 41941 89
imp 41942 89
all 41943
imp 41944 89
imp 41945 89
all 41946
imp 41947 89
imp 41948 89
all 41949
imp 41950 89
imp 41926 41951
imp 41952 89
imp 41922 41953
imp 41954 89
= 5559 260
imp 41956 89
all 41957
imp 41958 89
imp 41959 206
= 1717 703
imp 6532 1760
imp 41962 89
imp 41963 89
imp 41961 41964
imp 41965 89
imp 41966 89
all 41967
imp 41968 89
imp 41969 89
all 41970
imp 41971 89
imp 41972 89
all 41973
imp 41974 89
imp 41975 89
all 41976
imp 41977 89
imp 37905 41978
imp 41979 89
imp 41960 41980
imp 41981 89
= 8615 260
imp 41983 89
all 41984
imp 41985 89
imp 41986 34108
= 261 480
imp 41988 89
all 41989
imp 41990 89
= 1717 1229
* 59 2448
= 41993 17
imp 41994 89
imp 772 41995
imp 41996 89
imp 41997 89
imp 1753 41998
imp 41999 89
imp 42000 89
imp 8657 42001
imp 42002 89
imp 42003 89
imp 41992 42004
imp 42005 89
imp 42006 89
all 42007
imp 42008 89
imp 42009 89
all 42010
imp 42011 89
imp 42012 89
all 42013
imp 42014 89
imp 42015 89
all 42016
imp 42017 89
imp 41991 42018
imp 42019 89
imp 41987 42020
imp 42021 89
imp 41982 42022
imp 41955 42023
= 1283 262
imp 42025 89
all 42026
imp 42027 89
imp 42028 1600
= 2618 485
imp 42030 89
all 42031
imp 42032 89
= 3757 650
imp 3819 1683
imp 42035 89
imp 42036 89
imp 1333 42037
imp 42038 89
imp 42039 89
imp 42034 42040
imp 42041 89
imp 42042 89
all 42043
imp 42044 89
imp 42045 89
all 42046
imp 42047 89
imp 42048 89
all 42049
imp 42050 89
imp 42051 89
all 42052
imp 42053 89
imp 42033 42054
imp 42055 89
imp 42029 42056
imp 42057 89
= 1283 263
imp 42059 89
all 42060
imp 42061 89
imp 42062 206
= 8621 650
imp 8681 1757
imp 42065 89
imp 42066 89
imp 1333 42067
imp 42068 89
imp 42069 89
imp 42064 42070
imp 42071 89
imp 42072 89
all 42073
imp 42074 89
imp 42075 89
all 42076
imp 42077 89
imp 42078 89
all 42079
imp 42080 89
imp 42081 89
all 42082
imp 42083 89
imp 25477 42084
imp 42085 89
imp 42063 42086
imp 42087 89
= 8707 263
imp 42089 89
all 42090
imp 42091 89
imp 42092 231
= 674 711
imp 42094 89
all 42095
imp 42096 89
= 8621 1650
imp 8681 1831
imp 42099 89
imp 42100 89
imp 8753 42101
imp 42102 89
imp 42103 89
imp 42098 42104
imp 42105 89
imp 42106 89
all 42107
imp 42108 89
imp 42109 89
all 42110
imp 42111 89
imp 42112 89
all 42113
imp 42114 89
imp 42115 89
all 42116
imp 42117 89
imp 42097 42118
imp 42119 89
imp 42093 42120
imp 42121 89
imp 42088 42122
imp 42058 42123
all 42124
imp 17278 1600
= 128 537
imp 42127 89
all 42128
imp 42129 89
= 1910 1221
imp 6616 1962
imp 42132 89
imp 42133 89
imp 42131 42134
imp 42135 89
imp 42136 89
all 42137
imp 42138 89
imp 42139 89
all 42140
imp 42141 89
imp 42142 89
all 42143
imp 42144 89
imp 42145 89
all 42146
imp 42147 89
imp 42130 42148
imp 42149 89
imp 42126 42150
imp 42151 89
= 6578 283
imp 42153 89
all 42154
imp 42155 89
imp 42156 206
= 2051 1221
imp 6616 2090
imp 42159 89
imp 42160 89
imp 42158 42161
imp 42162 89
imp 42163 89
all 42164
imp 42165 89
imp 42166 89
all 42167
imp 42168 89
imp 42169 89
all 42170
imp 42171 89
imp 42172 89
all 42173
imp 42174 89
imp 22225 42175
imp 42176 89
imp 42157 42177
imp 42178 89
= 8806 283
imp 42180 89
all 42181
imp 42182 89
imp 42183 231
= 423 675
imp 42185 89
all 42186
imp 42187 89
= 2051 1615
imp 8852 2149
imp 42190 89
imp 42191 89
imp 42189 42192
imp 42193 89
imp 42194 89
all 42195
imp 42196 89
imp 42197 89
all 42198
imp 42199 89
imp 42200 89
all 42201
imp 42202 89
imp 42203 89
all 42204
imp 42205 89
imp 42188 42206
imp 42207 89
imp 42184 42208
imp 42209 89
imp 42179 42210
imp 42152 42211
all 42212
all 42213
spec 2175 142 5557
spec 42214 17 42215
spec 42125 5 42216
spec 42024 1 42217
mp 41917 42218 5557
mp 41783 42219 5557
subst 41889 183 127 41890 42220
mp 41851 41852 42221
intro 42222
mp 41826 5557 42223
intro 42224
gen 42225
mp 41785 41789 42226
intro 42227
dne 42228
mp 41756 5557 42229
intro 42230
gen 42231
mp 5681 41722 42232
intro 42233
dne 42234
mp 41695 5557 42235
intro 42236
gen 42237
mp 211 41665 42238
intro 42239
dne 42240
mp 41543 5557 42241
intro 42242
= 16485 5
imp 42244 89
all 42245
imp 42246 89
imp 42247 1417
= 8 183
imp 42249 89
all 42250
imp 42251 89
= 648 263
= 674 4256
imp 42254 89
all 42255
imp 42256 89
+ 4261 262
= 17 42258
imp 42259 89
all 42260
imp 42261 89
imp 42262 89
imp 42257 42263
imp 42264 89
imp 42265 89
imp 4253 42266
imp 42267 89
imp 42268 89
imp 394 42269
imp 42270 89
imp 42271 89
all 42272
imp 42273 89
imp 42274 89
all 42275
imp 42276 89
imp 42277 2019
imp 42278 89
imp 42279 89
imp 42253 42280
imp 42281 89
imp 42282 89
all 42283
imp 42284 89
imp 42285 89
all 42286
imp 42287 89
imp 42288 89
all 42289
imp 42290 89
imp 42291 89
all 42292
imp 42293 89
imp 42252 42294
imp 42295 89
imp 42248 42296
imp 42297 89
spec 41541 51 5557
= 16520 5
imp 42300 89
all 42301
imp 42302 89
imp 42303 1417
= 8 283
imp 42305 89
all 42306
imp 42307 89
= 648 480
imp 41519 2019
imp 42310 89
imp 42311 89
imp 42309 42312
imp 42313 89
imp 42314 89
all 42315
imp 42316 89
imp 42317 89
all 42318
imp 42319 89
imp 42320 89
all 42321
imp 42322 89
imp 42323 89
all 42324
imp 42325 89
imp 42308 42326
imp 42327 89
imp 42304 42328
imp 42329 89
spec 1498 6 5557
subst 42330 0 1 26320 42331
mp 42298 42299 42332
intro 42333
mp 41543 5557 42334
intro 42335
mp 207 42243 42336
intro 42337
dne 42338
gen 42339
intro 42340
gen 42341
mp 41546 41663 42342
mp 2181 41493 42343
intro 42344
imp 25375 89
imp 34227 89
imp 34727 18542
imp 1066 42348
spec 225 17 5557
spec 42349 127 42350
mp 1909 42351 29122
subst 2869 17 127 5557 7168
mp 25375 5557 42353
intro 42354
mp 42347 42352 42355
imp 1787 41853
imp 1753 41865
imp 42358 89
imp 42359 89
imp 1824 42360
imp 42361 89
imp 42362 89
imp 1789 42363
imp 42364 89
imp 42365 89
all 42366
imp 42367 89
imp 42368 89
all 42369
imp 42370 89
imp 42371 89
all 42372
imp 42373 89
imp 42374 89
all 42375
imp 42376 89
imp 267 42377
imp 42378 89
imp 42357 42379
imp 42380 89
imp 1711 1600
imp 1753 1683
imp 42383 89
imp 42384 89
imp 1642 42385
imp 42386 89
imp 42387 89
imp 1718 42388
imp 42389 89
imp 42390 89
all 42391
imp 42392 89
imp 42393 89
all 42394
imp 42395 89
imp 42396 89
all 42397
imp 42398 89
imp 42399 89
all 42400
imp 42401 89
imp 1716 42402
imp 42403 89
imp 42382 42404
imp 42405 89
imp 1599 2262
imp 1642 41934
imp 42408 89
imp 42409 89
imp 1607 42410
imp 42411 89
imp 42412 89
all 42413
imp 42414 89
imp 42415 89
all 42416
imp 42417 89
imp 42418 89
all 42419
imp 42420 89
imp 42421 89
all 42422
imp 42423 89
imp 1605 42424
imp 42425 89
imp 42407 42426
imp 42427 89
+ 260 5
= 42429 262
= 5559 263
imp 42431 89
all 42432
imp 42433 89
imp 42434 206
= 674 399
imp 42436 89
all 42437
imp 42438 89
= 8621 703
imp 6532 42067
imp 42441 89
imp 42442 89
imp 42440 42443
imp 42444 89
imp 42445 89
all 42446
imp 42447 89
imp 42448 89
all 42449
imp 42450 89
imp 42451 89
all 42452
imp 42453 89
imp 42454 89
all 42455
imp 42456 89
imp 42439 42457
imp 42458 89
imp 42435 42459
imp 42460 89
imp 8619 36417
* 59 30362
= 42463 17
imp 42464 89
imp 772 42465
imp 42466 89
imp 42467 89
imp 8681 42468
imp 42469 89
imp 42470 89
imp 8657 42471
imp 42472 89
imp 42473 89
imp 8622 42474
imp 42475 89
imp 42476 89
all 42477
imp 42478 89
imp 42479 89
all 42480
imp 42481 89
imp 42482 89
all 42483
imp 42484 89
imp 42485 89
all 42486
imp 42487 89
imp 7108 42488
imp 42489 89
imp 42462 42490
imp 42491 89
imp 42461 42492
imp 6553 42493
imp 42430 42494
+ 263 17
= 42496 399
imp 1287 1600
imp 1370 1683
imp 42499 89
imp 42500 89
imp 1333 42501
imp 42502 89
imp 42503 89
imp 1296 42504
imp 42505 89
imp 42506 89
all 42507
imp 42508 89
imp 42509 89
all 42510
imp 42511 89
imp 42512 89
all 42513
imp 42514 89
imp 42515 89
all 42516
imp 42517 89
imp 1294 42518
imp 42519 89
imp 42498 42520
imp 42521 89
= 1283 480
imp 42523 89
all 42524
imp 42525 89
imp 42526 206
= 5559 485
imp 42528 89
all 42529
imp 42530 89
= 8717 650
imp 1333 8780
imp 42533 89
imp 42534 89
imp 42532 42535
imp 42536 89
imp 42537 89
all 42538
imp 42539 89
imp 42540 89
all 42541
imp 42542 89
imp 42543 89
all 42544
imp 42545 89
imp 42546 89
all 42547
imp 42548 89
imp 42531 42549
imp 42550 89
imp 42527 42551
imp 42552 89
imp 8711 231
imp 8777 1831
imp 42555 89
imp 42556 89
imp 8753 42557
imp 42558 89
imp 42559 89
imp 8718 42560
imp 42561 89
imp 42562 89
all 42563
imp 42564 89
imp 42565 89
all 42566
imp 42567 89
imp 42568 89
all 42569
imp 42570 89
imp 42571 89
all 42572
imp 42573 89
imp 8716 42574
imp 42575 89
imp 42554 42576
imp 42577 89
imp 42553 42578
imp 42522 42579
imp 42497 42580
all 42581
= 19166 485
= 6578 711
imp 42584 89
all 42585
imp 42586 89
imp 42587 206
= 1283 537
imp 42589 89
all 42590
imp 42591 89
= 8816 1221
imp 6616 8879
imp 42594 89
imp 42595 89
imp 42593 42596
imp 42597 89
imp 42598 89
all 42599
imp 42600 89
imp 42601 89
all 42602
imp 42603 89
imp 42604 89
all 42605
imp 42606 89
imp 42607 89
all 42608
imp 42609 89
imp 42592 42610
imp 42611 89
imp 42588 42612
imp 42613 89
imp 8810 231
imp 8876 1831
imp 42616 89
imp 42617 89
imp 8852 42618
imp 42619 89
imp 42620 89
imp 8817 42621
imp 42622 89
imp 42623 89
all 42624
imp 42625 89
imp 42626 89
all 42627
imp 42628 89
imp 42629 89
all 42630
imp 42631 89
imp 42632 89
all 42633
imp 42634 89
imp 8815 42635
imp 42636 89
imp 42615 42637
imp 42638 89
imp 42614 42639
imp 6664 42640
imp 42583 42641
all 42642
all 42643
= 1594 537
= 5231 142
imp 42646 89
all 42647
imp 42648 89
imp 42649 1600
= 143 703
imp 42651 89
all 42652
imp 42653 89
= 1606 1342
imp 6710 1686
imp 42656 89
imp 42657 89
imp 42655 42658
imp 42659 89
imp 42660 89
all 42661
imp 42662 89
imp 42663 89
all 42664
imp 42665 89
imp 42666 89
all 42667
imp 42668 89
imp 42669 89
all 42670
imp 42671 89
imp 42654 42672
imp 42673 89
imp 42650 42674
imp 42675 89
= 5231 260
imp 42677 89
all 42678
imp 42679 89
imp 42680 206
= 261 703
imp 42682 89
all 42683
imp 42684 89
= 1717 1342
imp 6710 1760
imp 42687 89
imp 42688 89
imp 42686 42689
imp 42690 89
imp 42691 89
all 42692
imp 42693 89
imp 42694 89
all 42695
imp 42696 89
imp 42697 89
all 42698
imp 42699 89
imp 42700 89
all 42701
imp 42702 89
imp 42685 42703
imp 42704 89
imp 42681 42705
imp 42706 89
= 8906 260
imp 42708 89
all 42709
imp 42710 89
imp 42711 231
= 261 1229
imp 42713 89
all 42714
imp 42715 89
= 1717 1343
imp 8951 1834
imp 42718 89
imp 42719 89
imp 42717 42720
imp 42721 89
imp 42722 89
all 42723
imp 42724 89
imp 42725 89
all 42726
imp 42727 89
imp 42728 89
all 42729
imp 42730 89
imp 42731 89
all 42732
imp 42733 89
imp 42716 42734
imp 42735 89
imp 42712 42736
imp 42737 89
imp 42707 42738
imp 42676 42739
imp 42645 42740
all 42741
all 42742
all 42743
spec 1862 142 5557
spec 42744 127 42745
spec 42644 1 42746
spec 42582 17 42747
spec 42495 5 42748
mp 2047 42749 5557
mp 42428 42750 5557
mp 42406 42751 5557
mp 42381 5557 42752
intro 42753
gen 42754
mp 2049 42356 42755
intro 42756
dne 42757
mp 2170 5557 42758
intro 42759
= 13 51
imp 18568 1417
= 1910 399
imp 1959 1474
imp 42764 89
imp 42765 89
imp 1256 42766
imp 42767 89
imp 42768 89
imp 42763 42769
imp 42770 89
imp 42771 89
all 42772
imp 42773 89
imp 42774 89
all 42775
imp 42776 89
imp 42777 89
all 42778
imp 42779 89
imp 42780 89
all 42781
imp 42782 89
imp 18737 42783
imp 42784 89
imp 42762 42785
imp 42786 89
imp 18568 1600
imp 1256 1962
imp 42789 89
imp 42790 89
imp 42763 42791
imp 42792 89
imp 42793 89
all 42794
imp 42795 89
imp 42796 89
all 42797
imp 42798 89
imp 42799 89
all 42800
imp 42801 89
imp 42802 89
all 42803
imp 42804 89
imp 18737 42805
imp 42806 89
imp 42788 42807
imp 42808 89
imp 18790 2262
= 1606 485
imp 1935 41934
imp 42812 89
imp 42813 89
imp 42811 42814
imp 42815 89
imp 42816 89
all 42817
imp 42818 89
imp 42819 89
all 42820
imp 42821 89
imp 42822 89
all 42823
imp 42824 89
imp 42825 89
all 42826
imp 42827 89
imp 14146 42828
imp 42829 89
imp 42810 42830
imp 42831 89
imp 18790 206
imp 1935 31211
imp 42834 89
imp 42835 89
imp 42811 42836
imp 42837 89
imp 42838 89
all 42839
imp 42840 89
imp 42841 89
all 42842
imp 42843 89
imp 42844 89
all 42845
imp 42846 89
imp 42847 89
all 42848
imp 42849 89
imp 14146 42850
imp 42851 89
imp 42833 42852
imp 42853 89
imp 42854 3095
imp 42832 42855
= 674 262
imp 42857 89
all 42858
imp 42859 89
imp 42860 1600
= 3757 537
imp 1642 42037
imp 42863 89
imp 42864 89
imp 42862 42865
imp 42866 89
imp 42867 89
all 42868
imp 42869 89
imp 42870 89
all 42871
imp 42872 89
imp 42873 89
all 42874
imp 42875 89
imp 42876 89
all 42877
imp 42878 89
imp 13933 42879
imp 42880 89
imp 42861 42881
imp 42882 89
imp 42860 206
imp 1642 41802
imp 42885 89
imp 42886 89
imp 42862 42887
imp 42888 89
imp 42889 89
all 42890
imp 42891 89
imp 42892 89
all 42893
imp 42894 89
imp 42895 89
all 42896
imp 42897 89
imp 42898 89
all 42899
imp 42900 89
imp 13933 42901
imp 42902 89
imp 42884 42903
imp 42904 89
imp 42905 119
imp 42883 42906
all 42907
= 5559 127
imp 42909 89
all 42910
imp 42911 89
imp 42912 1600
= 128 399
imp 42914 89
all 42915
imp 42916 89
= 1910 703
imp 6532 1962
imp 42919 89
imp 42920 89
imp 42918 42921
imp 42922 89
imp 42923 89
all 42924
imp 42925 89
imp 42926 89
all 42927
imp 42928 89
imp 42929 89
all 42930
imp 42931 89
imp 42932 89
all 42933
imp 42934 89
imp 42917 42935
imp 42936 89
imp 42913 42937
imp 42938 89
imp 42912 206
imp 6532 1987
imp 42941 89
imp 42942 89
imp 42918 42943
imp 42944 89
imp 42945 89
all 42946
imp 42947 89
imp 42948 89
all 42949
imp 42950 89
imp 42951 89
all 42952
imp 42953 89
imp 42954 89
all 42955
imp 42956 89
imp 42917 42957
imp 42958 89
imp 42940 42959
imp 42960 89
imp 42961 119
imp 42939 42962
all 42963
all 42964
spec 2013 17 5557
spec 42965 17 42966
spec 42908 5 42967
spec 42856 51 42968
imp 3048 2262
= 1606 142
imp 1444 41934
imp 42972 89
imp 42973 89
imp 42971 42974
imp 42975 89
imp 42976 89
all 42977
imp 42978 89
imp 42979 89
all 42980
imp 42981 89
imp 42982 89
all 42983
imp 42984 89
imp 42985 89
all 42986
imp 42987 89
imp 1066 42988
imp 42989 89
imp 42970 42990
imp 42991 89
subst 42992 127 17 5557 5557
mp 42809 42969 42993
spec 2040 17 5557
mp 42787 42994 42995
subst 2336 5 51 42996 6457
= 246 51
imp 1781 206
imp 1711 42999
spec 31264 183 31265
spec 43000 1 43001
subst 3725 127 17 5557 7842
subst 34182 17 127 43003 18543
mp 2045 43002 43004
mp 2111 43005 5557
subst 4882 1 0 43006 9063
subst 42998 0 1 43007 41396
subst 42761 51 5 42997 43008
subst 5198 8 51 43009 31662
imp 34182 1417
= 1717 142
imp 1753 1474
imp 43013 89
imp 43014 89
imp 1444 43015
imp 43016 89
imp 43017 89
imp 43012 43018
imp 43019 89
imp 43020 89
all 43021
imp 43022 89
imp 43023 89
all 43024
imp 43025 89
imp 43026 89
all 43027
imp 43028 89
imp 43029 89
all 43030
imp 43031 89
imp 18542 43032
imp 43033 89
imp 43011 43034
imp 43035 89
= 283 208
subst 43037 17 127 43003 18482
spec 2040 183 5557
subst 43036 183 283 43038 43039
subst 31295 51 8 43010 43040
mp 2170 5557 43041
intro 43042
mp 42346 42760 43043
intro 43044
dne 43045
mp 2170 5557 43046
intro 43047
= 128 283
imp 43049 89
all 43050
imp 43051 89
imp 1066 17253
imp 1599 43053
spec 18808 17 18809
spec 43054 183 43055
mp 1904 43056 5557
spec 117 17 5557
mp 43052 43057 43058
mp 2045 43002 43059
mp 2111 43060 5557
subst 4882 1 0 43061 9063
subst 31650 0 1 43062 14212
subst 31641 0 5 31270 43063
subst 5198 8 0 43064 31662
= 1783 5
imp 43066 89
all 43067
imp 43068 89
imp 43069 646
= 8 263
imp 43071 89
all 43072
imp 43073 89
= 648 675
imp 1824 781
imp 43076 89
imp 43077 89
imp 43075 43078
imp 43079 89
imp 43080 89
all 43081
imp 43082 89
imp 43083 89
all 43084
imp 43085 89
imp 43086 89
all 43087
imp 43088 89
imp 43089 89
all 43090
imp 43091 89
imp 43074 43092
imp 43093 89
imp 43070 43094
imp 43095 89
imp 43069 43096
spec 804 283 5557
spec 43097 183 43098
mp 2116 43099 31342
subst 31295 0 8 43065 43100
mp 2170 5557 43101
intro 43102
mp 29113 43048 43103
intro 43104
dne 43105
intro 43106
intro 43107
gen 43108
gen 43109
gen 43110
gen 43111
mp 2176 42345 43112
intro 43113
spec 1217 1 5557
imp 41454 1417
= 1219 262
imp 1280 1474
imp 43118 89
imp 43119 89
imp 702 43120
imp 43121 89
imp 43122 89
imp 43117 43123
imp 43124 89
imp 43125 89
all 43126
imp 43127 89
imp 43128 89
all 43129
imp 43130 89
imp 43131 89
all 43132
imp 43133 89
imp 43134 89
all 43135
imp 43136 89
imp 34075 43137
imp 43138 89
imp 43116 43139
imp 43140 89
* 52 51
= 43142 1
= 16580 5
= 17465 17
= 1469 5
imp 43146 42787
imp 1514 43147
imp 1576 43148
imp 1576 43149
imp 43145 43150
= 14106 127
imp 745 4618
imp 43153 89
imp 43154 89
imp 394 43155
imp 43156 89
imp 43157 89
all 43158
imp 43159 89
imp 43160 89
all 43161
imp 43162 89
imp 18790 1417
imp 1677 1474
imp 43165 89
imp 43166 89
imp 1935 43167
imp 43168 89
imp 43169 89
imp 42811 43170
imp 43171 89
imp 43172 89
all 43173
imp 43174 89
imp 43175 89
all 43176
imp 43177 89
imp 43178 89
all 43179
imp 43180 89
imp 43181 89
all 43182
imp 43183 89
imp 14146 43184
imp 43185 89
imp 43164 43186
imp 43187 89
imp 1470 43188
imp 1514 43189
imp 27546 43190
imp 43163 43191
imp 43152 43192
all 43193
= 13884 142
imp 42860 1417
imp 3819 1474
imp 43197 89
imp 43198 89
imp 1642 43199
imp 43200 89
imp 43201 89
imp 42862 43202
imp 43203 89
imp 43204 89
all 43205
imp 43206 89
imp 43207 89
all 43208
imp 43209 89
imp 43210 89
all 43211
imp 43212 89
imp 43213 89
all 43214
imp 43215 89
imp 13933 43216
imp 43217 89
imp 43196 43218
imp 43219 89
imp 1470 43220
imp 1514 43221
imp 738 43222
imp 1444 43223
imp 43195 43224
all 43225
all 43226
= 5559 399
imp 43228 89
all 43229
imp 43230 89
imp 43231 1417
= 1295 703
imp 1370 1474
imp 43234 89
imp 43235 89
imp 6532 43236
imp 43237 89
imp 43238 89
imp 43233 43239
imp 43240 89
imp 43241 89
all 43242
imp 43243 89
imp 43244 89
all 43245
imp 43246 89
imp 43247 89
all 43248
imp 43249 89
imp 43250 89
all 43251
imp 43252 89
imp 13937 43253
imp 43254 89
imp 43232 43255
imp 43256 89
imp 1470 43257
imp 772 43258
imp 1280 43259
imp 702 43260
imp 43117 43261
all 43262
all 43263
all 43264
= 1283 485
imp 43266 89
all 43267
imp 43268 89
imp 43269 1288
= 6588 650
imp 6640 1376
imp 43272 89
imp 43273 89
imp 1333 43274
imp 43275 89
imp 43276 89
imp 43271 43277
imp 43278 89
imp 43279 89
all 43280
imp 43281 89
imp 43282 89
all 43283
imp 43284 89
imp 43285 89
all 43286
imp 43287 89
imp 43288 89
all 43289
imp 43290 89
imp 13948 43291
imp 43292 89
imp 43270 43293
imp 43294 89
imp 1282 43295
imp 772 43296
imp 1959 43297
imp 1256 43298
imp 42763 43299
all 43300
all 43301
all 43302
all 43303
= 6578 399
imp 43305 89
all 43306
imp 43307 89
imp 43308 1288
= 1290 537
imp 43310 89
all 43311
imp 43312 89
= 1295 1221
imp 6616 1379
imp 43315 89
imp 43316 89
imp 43314 43317
imp 43318 89
imp 43319 89
all 43320
imp 43321 89
imp 43322 89
all 43323
imp 43324 89
imp 43325 89
all 43326
imp 43327 89
imp 43328 89
all 43329
imp 43330 89
imp 43313 43331
imp 43332 89
imp 43309 43333
imp 43334 89
imp 1282 43335
imp 772 43336
imp 1280 43337
imp 1935 43338
imp 5658 43339
all 43340
all 43341
all 43342
all 43343
all 43344
spec 1411 5 5557
spec 43345 5 43346
spec 43304 51 43347
spec 43265 0 43348
spec 43227 1 43349
spec 43194 1 43350
spec 43151 51 43351
mp 43144 43352 17469
mp 1181 43353 5557
mp 1181 43354 5557
mp 820 43355 5557
* 5 51
* 43357 51
= 43358 1
= 43358 52
refl 43142
law 43361
subst 43360 52 1 28930 43362
subst 43359 52 1 28930 43363
mp 43143 43356 43364
mp 43141 5557 43365
intro 43366
gen 43367
mp 1216 43115 43368
intro 43369
dne 43370
gen 43371
mp 2041 43114 43372
intro 43373
= 262 142
= 399 262
* 262 208
= 5196 43377
* 485 208
= 43379 5196
= 485 399
imp 43380 43381
* 537 208
= 43383 236
= 537 5
imp 43384 43385
all 43386
spec 244 399 5557
spec 43387 262 43388
spec 43382 1 43389
= 3350 2765
* 875 399
= 43392 1
* 399 875
= 1 43394
= 43394 1
= 43394 2765
refl 39416
law 43398
subst 43397 69 18920 18926 43399
subst 43396 29205 29193 29365 43400
subst 43395 39416 29193 43401 43399
= 43392 16539
refl 31411
law 43404
subst 43403 69 18920 18926 43405
subst 43393 29451 29193 29495 43406
subst 43393 29193 39416 43402 43407
= 1 43392
imp 30533 3304
imp 28247 28108
imp 43411 89
imp 43412 89
imp 6710 43413
imp 43414 89
imp 43415 89
imp 30539 43416
imp 43417 89
imp 43418 89
all 43419
imp 43420 89
imp 43421 89
all 43422
imp 43423 89
imp 43424 89
all 43425
imp 43426 89
imp 43427 89
all 43428
imp 43429 89
imp 30538 43430
imp 43431 89
imp 43410 43432
imp 43433 89
imp 30564 5149
imp 11184 28253
imp 43436 89
imp 43437 89
imp 8359 43438
imp 43439 89
imp 43440 89
imp 30570 43441
imp 43442 89
imp 43443 89
all 43444
imp 43445 89
imp 43446 89
all 43447
imp 43448 89
imp 43449 89
all 43450
imp 43451 89
imp 43452 89
all 43453
imp 43454 89
imp 30569 43455
imp 43456 89
imp 43435 43457
imp 43458 89
* 821 399
= 43460 142
imp 4192 43461
imp 30459 43462
imp 30616 43463
imp 30592 43464
imp 43459 43465
imp 30627 7458
imp 11339 28377
imp 43468 89
imp 43469 89
imp 8439 43470
imp 43471 89
imp 43472 89
imp 30633 43473
imp 43474 89
imp 43475 89
all 43476
imp 43477 89
imp 43478 89
all 43479
imp 43480 89
imp 43481 89
all 43482
imp 43483 89
imp 43484 89
all 43485
imp 43486 89
imp 30632 43487
imp 43488 89
imp 43467 43489
imp 43490 89
= 3820 262
imp 5280 43492
imp 1370 43493
imp 10706 43494
imp 30659 43495
imp 43491 43496
all 43497
imp 10045 7907
imp 8534 8395
imp 43500 89
imp 43501 89
imp 10051 43502
imp 43503 89
imp 43504 89
all 43505
imp 43506 89
imp 43507 89
all 43508
imp 43509 89
imp 43510 89
all 43511
imp 43512 89
imp 43513 89
all 43514
imp 43515 89
imp 10050 43516
imp 43517 89
imp 43499 43518
imp 43519 89
imp 6640 30080
imp 6616 43521
imp 11849 43522
imp 43520 43523
all 43524
all 43525
imp 10083 5791
imp 8474 8994
imp 43528 89
imp 43529 89
imp 10120 43530
imp 43531 89
imp 43532 89
imp 10085 43533
imp 43534 89
imp 43535 89
all 43536
imp 43537 89
imp 43538 89
all 43539
imp 43540 89
imp 43541 89
all 43542
imp 43543 89
imp 43544 89
all 43545
imp 43546 89
imp 10079 43547
imp 43548 89
imp 43527 43549
imp 43550 89
imp 28247 30174
imp 6710 43552
imp 30539 43553
imp 43551 43554
all 43555
all 43556
all 43557
spec 30744 262 30810
spec 43558 142 43559
spec 43526 127 43560
spec 43498 17 43561
spec 43466 5 43562
mp 43434 43563 5557
mp 30529 43564 5557
mp 30459 43565 5557
mp 1935 43566 5557
mp 738 43567 5557
subst 43409 31411 127 43568 43405
subst 9374 31411 39416 43408 43569
subst 30940 127 39416 43570 30820
subst 35772 29181 30825 30947 30945
subst 35795 30825 29181 43572 35800
subst 35795 29181 39416 43571 43573
subst 43391 69 208 5557 43574
mp 43378 43390 43575
mp 43376 5557 43576
intro 43577
gen 43578
mp 29135 29153 43579
intro 43580
dne 43581
mp 43375 5557 43582
intro 43583
gen 43584
mp 9121 9122 43585
intro 43586
dne 43587
mp 27381 5557 43588
intro 43589
gen 43590
mp 9118 9119 43591
intro 43592
dne 43593
mp 25375 5557 43594
intro 43595
gen 43596
mp 9118 9119 43597
intro 43598
dne 43599
mp 37 5557 43600
intro 43601
gen 43602
mp 1908 29122 43603
intro 43604
dne 43605
mp 119 5557 43606
intro 43607
spec 31234 1 31266
mp 1904 43609 5557
mp 2008 43610 5557
subst 4882 1 0 43611 9063
subst 3095 0 1 43612 31269
mp 119 5557 43613
intro 43614
mp 29113 43608 43615
intro 43616
dne 43617
intro 43618
intro 43619
gen 43620
gen 43621
gen 43622
gen 43623
mp 2014 43374 43624
intro 43625
mp 1871 5557 5557
intro 43627
intro 43628
mp 1894 5557 43629
intro 43630
dne 43631
mp 1870 43632 5557
intro 43633
intro 43634
gen 43635
gen 43636
gen 43637
mp 1900 43626 43638
intro 43639
imp 1527 250
all 43641
imp 1865 43642
all 43643
imp 1514 250
all 43645
ind 1865
spec 1515 1 5557
mp 1514 43648 5557
subst 4882 1 51 43649 9063
spec 455 0 5557
subst 250 51 1 43650 43651
intro 43652
gen 43653
mp 43646 43647 43654
imp 5096 670
all 43656
all 43657
imp 43658 5115
imp 43659 89
imp 43660 89
imp 394 43661
imp 43662 89
imp 43663 89
all 43664
imp 43665 89
imp 43666 89
all 43667
imp 43668 89
= 5 288
imp 43670 89
imp 772 43671
imp 43672 89
imp 43673 89
all 43674
imp 43675 89
imp 43669 43676
spec 1551 5 5557
spec 43677 1 43678
mp 1527 43679 5557
subst 2336 5 1542 5557 6457
= 246 268
imp 43682 89
all 43683
imp 43684 89
imp 250 43685
imp 34874 43686
spec 606 183 5557
spec 43687 1 43688
spec 455 17 5557
mp 34870 43689 43690
imp 772 250
spec 43692 1 5557
mp 1541 43693 5557
mp 250 43691 43694
subst 250 1542 5 43681 43695
intro 43696
mp 1543 5557 5557
intro 43698
intro 43699
mp 1545 5557 43700
intro 43701
dne 43702
mp 1543 43697 43703
intro 43704
mp 1541 5557 5557
intro 43706
intro 43707
mp 1545 5557 43708
intro 43709
dne 43710
mp 1541 43705 43711
intro 43712
mp 1546 43713 5557
mp 599 5557 43714
intro 43715
gen 43716
mp 1548 43680 43717
intro 43718
dne 43719
intro 43720
gen 43721
intro 43722
gen 43723
mp 43644 43655 43724
mp 1866 43640 43725
intro 43726
imp 8619 41853
imp 8681 41865
imp 43729 89
imp 43730 89
imp 8657 43731
imp 43732 89
imp 43733 89
imp 8622 43734
imp 43735 89
imp 43736 89
all 43737
imp 43738 89
imp 43739 89
all 43740
imp 43741 89
imp 43742 89
all 43743
imp 43744 89
imp 43745 89
all 43746
imp 43747 89
imp 7108 43748
imp 43749 89
imp 43728 43750
imp 43751 89
imp 8711 3405
* 59 3418
= 43754 17
imp 43755 89
imp 772 43756
imp 43757 89
imp 43758 89
imp 8777 43759
imp 43760 89
imp 43761 89
imp 8753 43762
imp 43763 89
imp 43764 89
imp 8718 43765
imp 43766 89
imp 43767 89
all 43768
imp 43769 89
imp 43770 89
all 43771
imp 43772 89
imp 43773 89
all 43774
imp 43775 89
imp 43776 89
all 43777
imp 43778 89
imp 8716 43779
imp 43780 89
imp 43753 43781
imp 43782 89
imp 8810 13992
* 59 3858
= 43785 17
imp 43786 89
imp 772 43787
imp 43788 89
imp 43789 89
imp 8876 43790
imp 43791 89
imp 43792 89
imp 8852 43793
imp 43794 89
imp 43795 89
imp 8817 43796
imp 43797 89
imp 43798 89
all 43799
imp 43800 89
imp 43801 89
all 43802
imp 43803 89
imp 43804 89
all 43805
imp 43806 89
imp 43807 89
all 43808
imp 43809 89
imp 8815 43810
imp 43811 89
imp 43784 43812
imp 43813 89
* 263 1
* 746 43815
* 43816 648
= 43817 26437
+ 40854 1
= 43819 4256
imp 43820 89
all 43821
imp 43822 89
+ 4261 26440
= 17 43824
imp 43825 89
all 43826
imp 43827 89
imp 43828 89
imp 43823 43829
imp 43830 89
imp 43831 89
imp 4253 43832
imp 43833 89
imp 43834 89
imp 394 43835
imp 43836 89
imp 43837 89
all 43838
imp 43839 89
imp 43840 89
all 43841
imp 43842 89
= 16977 711
= 17219 675
* 26437 1
* 43846 1825
= 43847 26440
imp 29672 32241
* 59 3410
= 43850 17
imp 43851 89
imp 772 43852
imp 43853 89
imp 43854 89
imp 29703 43855
imp 43856 89
imp 43857 89
imp 8951 43858
imp 43859 89
imp 43860 89
imp 29679 43861
imp 43862 89
imp 43863 89
all 43864
imp 43865 89
imp 43866 89
all 43867
imp 43868 89
imp 43869 89
all 43870
imp 43871 89
imp 43872 89
all 43873
imp 43874 89
imp 29677 43875
imp 43876 89
imp 43849 43877
imp 43878 89
imp 43848 43879
imp 20973 43880
imp 29640 43881
imp 29666 43882
imp 43845 43883
+ 675 711
= 43885 1229
= 41860 26468
= 3745 0
imp 29732 43888
* 59 3850
= 43890 17
imp 43891 89
imp 772 43892
imp 43893 89
imp 43894 89
imp 29798 43895
imp 43896 89
imp 43897 89
imp 29774 43898
imp 43899 89
imp 43900 89
imp 29739 43901
imp 43902 89
imp 43903 89
all 43904
imp 43905 89
imp 43906 89
all 43907
imp 43908 89
imp 43909 89
all 43910
imp 43911 89
imp 43912 89
all 43913
imp 43914 89
imp 29737 43915
imp 43916 89
imp 43889 43917
imp 43918 89
imp 43887 43919
imp 21007 43920
imp 8681 43921
imp 29851 43922
imp 43886 43923
all 43924
+ 1229 675
= 43926 1650
= 3418 0
imp 29864 43928
* 59 28013
= 43930 17
imp 43931 89
imp 772 43932
imp 43933 89
imp 43934 89
imp 29930 43935
imp 43936 89
imp 43937 89
imp 29906 43938
imp 43939 89
imp 43940 89
imp 29871 43941
imp 43942 89
imp 43943 89
all 43944
imp 43945 89
imp 43946 89
all 43947
imp 43948 89
imp 43949 89
all 43950
imp 43951 89
imp 43952 89
all 43953
imp 43954 89
imp 29869 43955
imp 43956 89
imp 43929 43957
imp 43958 89
imp 43755 43959
imp 21084 43960
imp 8777 43961
imp 8753 43962
imp 43927 43963
all 43964
all 43965
= 3858 0
imp 29995 43967
* 59 3767
= 43969 17
imp 43970 89
imp 772 43971
imp 43972 89
imp 43973 89
imp 30053 43974
imp 43975 89
imp 43976 89
imp 30029 43977
imp 43978 89
imp 43979 89
imp 30002 43980
imp 43981 89
imp 43982 89
all 43983
imp 43984 89
imp 43985 89
all 43986
imp 43987 89
imp 43988 89
all 43989
imp 43990 89
imp 43991 89
all 43992
imp 43993 89
imp 30000 43994
imp 43995 89
imp 43968 43996
imp 43997 89
imp 43786 43998
imp 772 43999
imp 8876 44000
imp 8852 44001
imp 8817 44002
all 44003
all 44004
all 44005
imp 30091 1288
imp 30149 1376
imp 44008 89
imp 44009 89
imp 30125 44010
imp 44011 89
imp 44012 89
imp 30098 44013
imp 44014 89
imp 44015 89
all 44016
imp 44017 89
imp 44018 89
all 44019
imp 44020 89
imp 44021 89
all 44022
imp 44023 89
imp 44024 89
all 44025
imp 44026 89
imp 30096 44027
imp 44028 89
imp 44007 44029
imp 44030 89
imp 1282 44031
imp 772 44032
imp 29703 44033
imp 8951 44034
imp 29679 44035
all 44036
all 44037
all 44038
all 44039
= 1219 1306
= 30182 399
imp 44042 89
all 44043
imp 44044 89
imp 44045 1288
= 1290 6075
imp 44047 89
all 44048
imp 44049 89
= 1295 6865
imp 30220 1379
imp 44052 89
imp 44053 89
imp 44051 44054
imp 44055 89
imp 44056 89
all 44057
imp 44058 89
imp 44059 89
all 44060
imp 44061 89
imp 44062 89
all 44063
imp 44064 89
imp 44065 89
all 44066
imp 44067 89
imp 44050 44068
imp 44069 89
imp 44046 44070
imp 44071 89
imp 1282 44072
imp 772 44073
imp 1280 44074
imp 29774 44075
imp 44041 44076
all 44077
all 44078
all 44079
all 44080
all 44081
spec 1411 711 5557
spec 44082 480 44083
spec 44040 648 44084
spec 44006 263 44085
spec 43966 26437 44086
spec 43925 746 44087
spec 43884 43815 44088
= 17219 1
+ 480 262
s 44091
+ 711 399
s 44093
= 44094 208
refl 44092
law 44096
subst 44095 44091 485 5557 44097
+ 51 14076
+ 51 44099
= 1 44094
= 44094 1
+ 44099 51
+ 51 28133
+ 44104 51
= 44105 1
+ 14076 51
+ 51 44107
+ 28133 51
+ 51 44109
= 44110 246
= 44109 1
+ 262 21343
+ 399 246
+ 51 1290
= 44114 44115
+ 485 8
+ 5 3306
= 44117 44118
all 44119
spec 34 262 5557
spec 44120 51 44121
spec 44116 399 44122
+ 262 21371
+ 399 23258
= 44125 1290
refl 44124
law 44127
subst 44126 21371 21343 23257 44128
+ 28133 1
+ 399 3306
= 44130 44131
+ 13951 1
= 44133 44117
all 44134
spec 23 262 5557
spec 44135 399 44136
spec 44132 51 44137
subst 44112 44124 44113 44129 44138
subst 44112 44113 44099 44123 44139
refl 44108
law 44141
subst 44111 44107 44099 44140 44142
+ 44104 1
+ 51 44130
= 44144 44145
spec 16818 14076 16819
spec 44146 51 44147
subst 44106 44108 44100 44143 44148
s 44099
= 1 44105
+ 44099 0
s 44152
+ 44104 0
s 44154
= 44155 208
add0 44099
law 44157
refl 44153
law 44159
subst 44156 44152 44099 44158 44160
addS 44099 0
law 44162
subst 44106 44153 44150 44161 44163
refl 44103
law 44165
subst 44151 44103 44150 44164 44166
= 44093 1
+ 21343 262
+ 23154 399
= 44170 1
+ 51 3745
+ 51 3418
= 44173 246
spec 16548 262 16549
refl 44172
law 44176
subst 44174 3745 14076 44175 44177
spec 23185 262 23186
subst 44171 44172 44099 44178 44179
= 44093 14653
refl 44091
law 44182
subst 44181 480 21343 23274 44183
subst 44168 44169 44099 44180 44184
subst 44095 44091 44099 44185 44097
subst 44102 44150 44103 44167 44186
subst 44102 44103 44100 44149 44187
subst 44101 44092 44100 44188 44097
+ 21343 17022
+ 23154 21343
= 44191 1
+ 399 17022
+ 51 44193
+ 485 21343
+ 51 44195
= 44196 246
= 44195 1
+ 485 246
= 44199 23184
spec 16687 51 16688
spec 44200 262 44201
subst 44198 44172 44099 44178 44202
refl 44194
law 44204
subst 44197 44193 44099 44203 44205
spec 23185 17022 23186
subst 44192 44194 44100 44206 44207
+ 21343 263
+ 23154 480
= 44210 23183
refl 44209
law 44212
subst 44211 263 17022 21387 44213
= 17219 20948
refl 16977
law 44216
subst 44215 480 21343 23274 44217
subst 44090 44209 44190 44214 44218
subst 44090 44190 44100 44208 44219
subst 44090 44100 44092 44189 44220
subst 44090 44092 711 44098 44221
mp 43844 44089 44222
mp 29640 44223 30522
mp 26901 44224 26941
* 1229 127
s 44226
+ 44227 1
= 44228 2062
imp 44229 89
all 44230
imp 44231 89
+ 2067 44226
= 17 44233
imp 44234 89
all 44235
imp 44236 89
imp 44237 89
imp 44232 44238
imp 44239 89
imp 44240 89
imp 2059 44241
imp 44242 89
imp 44243 89
imp 394 44244
imp 44245 89
imp 44246 89
all 44247
imp 44248 89
imp 44249 89
all 44250
imp 44251 89
imp 5280 44252
spec 1213 262 5557
spec 44253 1 44254
mp 4192 44255 5557
mp 43843 44225 44256
* 26437 746
* 44258 1825
= 44259 1
* 5 43815
* 44261 142
* 480 44262
* 746 1
* 44264 127
* 263 44265
+ 44263 44266
* 17 746
* 44268 262
* 711 44269
* 29188 142
* 480 44271
+ 44270 44272
= 44273 1
* 263 17
+ 41251 44275
* 711 127
* 480 127
+ 44277 44278
* 208 127
= 44279 44280
= 1 44093
subst 44282 44091 485 5557 44183
subst 15627 485 44091 44283 15629
= 44279 1
+ 3198 16652
+ 17 44286
+ 17 44287
* 44092 17
* 44094 127
= 1 44290
= 44290 1
* 44100 17
+ 51 44104
* 44294 127
= 44295 1
* 44099 17
+ 27902 44297
* 44104 127
+ 29579 44299
= 44300 1
+ 17 44297
+ 127 44299
= 44303 128
= 44299 1
* 14076 17
+ 27902 44306
* 28133 127
+ 29579 44308
= 44309 1
+ 17 44306
+ 127 44308
= 44312 128
= 44308 1
+ 17917 16899
+ 29236 5155
= 44316 1
+ 3198 16899
+ 23603 5155
+ 23603 1
= 44319 44320
refl 44318
law 44322
subst 44321 16899 16652 16906 44323
= 44316 16910
refl 44315
law 44326
subst 44325 17917 3198 29241 44327
subst 44317 44318 44286 44324 44328
* 28133 1
+ 2765 3350
= 44330 44331
spec 29376 399 29377
spec 44332 17 44333
subst 44314 44315 44286 44329 44334
refl 44311
law 44336
subst 44313 44306 44286 44335 44337
+ 1 44308
= 44309 44339
refl 44307
law 44341
subst 44340 27902 17 27910 44342
subst 44310 44311 44287 44338 44343
* 44104 1
+ 55 44330
= 44345 44346
spec 16564 14076 16565
spec 44347 17 44348
subst 44305 44307 44287 44344 44349
refl 44302
law 44351
subst 44304 44297 44287 44350 44352
+ 1 44299
= 44300 44354
refl 44298
law 44356
subst 44355 27902 17 27910 44357
subst 44301 44302 44288 44353 44358
* 44294 1
+ 55 44345
= 44360 44361
spec 16564 44099 16565
spec 44362 17 44363
subst 44296 44298 44288 44359 44364
= 44290 584
refl 44289
law 44367
subst 44366 44092 44100 44188 44368
subst 44292 44293 44288 44365 44369
subst 44291 44289 44288 44370 44368
+ 17 3198
+ 23157 44372
+ 127 23603
+ 23159 44374
= 44375 1
+ 16652 44372
+ 17 44377
+ 16669 44374
+ 127 44379
= 44380 128
= 44379 1
+ 16652 3198
+ 17 44383
+ 16669 23603
+ 127 44385
= 44386 128
spec 17703 3198 17704
refl 44384
law 44389
subst 44387 44383 44286 44388 44390
spec 23363 3198 23364
subst 44382 44384 44287 44391 44392
refl 44378
law 44394
subst 44381 44377 44287 44393 44395
+ 23159 1
= 44397 23362
spec 23330 16652 23331
spec 44398 44372 44399
subst 44376 44378 44288 44396 44400
+ 23157 44275
+ 23159 44278
= 44403 44397
= 44278 1
* 17022 17
* 21343 127
= 44407 1
+ 27902 17917
+ 29579 29236
= 44410 1
+ 17 17917
+ 127 29236
= 44413 128
refl 44412
law 44415
subst 44414 17917 3198 29241 44416
+ 1 29236
= 44410 44418
refl 44409
law 44420
subst 44419 27902 17 27910 44421
subst 44411 44412 44372 44417 44422
* 21343 1
+ 55 2765
= 44424 44425
spec 16564 262 16565
spec 44426 17 44427
subst 44408 44409 44372 44423 44428
= 44278 584
refl 44275
law 44431
subst 44430 263 17022 21387 44432
subst 44405 44406 44372 44429 44433
refl 44402
law 44435
subst 44404 44275 44372 44434 44436
+ 1 44278
= 44279 44438
= 44277 1
* 21343 17
* 23154 127
= 44442 1
+ 27902 16899
+ 29579 5155
= 44445 1
+ 17 16899
+ 127 5155
= 44448 128
refl 44447
law 44450
subst 44449 16899 16652 16906 44451
= 44445 16910
refl 44444
law 44454
subst 44453 27902 17 27910 44455
subst 44446 44447 23157 44452 44456
* 23154 1
+ 55 3350
= 44458 44459
spec 16564 399 16565
spec 44460 17 44461
subst 44443 44444 23157 44457 44462
= 44277 584
refl 41251
law 44465
subst 44464 480 21343 23274 44466
subst 44440 44441 23157 44463 44467
refl 44276
law 44469
subst 44439 41251 23157 44468 44470
subst 44285 44402 44373 44437 44471
subst 44285 44373 44288 44401 44472
subst 44285 44288 44289 44371 44473
subst 44281 44091 485 44284 44474
* 711 1
+ 44476 44272
= 44477 44279
= 1 44269
+ 399 263
= 44480 485
imp 6582 1288
imp 6616 43274
imp 44483 89
imp 44484 89
imp 6589 44485
imp 44486 89
imp 44487 89
all 44488
imp 44489 89
imp 44490 89
all 44491
imp 44492 89
imp 44493 89
all 44494
imp 44495 89
imp 44496 89
all 44497
imp 44498 89
imp 6587 44499
imp 44500 89
imp 44482 44501
imp 44502 89
+ 485 480
= 44504 537
imp 20973 31461
imp 1935 44506
imp 30459 44507
imp 44505 44508
imp 43434 44509
+ 537 711
= 44511 703
imp 21007 31492
imp 3819 44513
imp 30616 44514
imp 44512 44515
imp 43459 44516
all 44517
+ 703 675
= 44519 650
imp 21084 3821
imp 1370 44521
imp 1333 44522
imp 44520 44523
imp 43491 44524
all 44525
all 44526
imp 6640 31507
imp 6616 44528
imp 6589 44529
imp 43520 44530
all 44531
all 44532
all 44533
imp 10083 1288
imp 8474 1376
imp 44536 89
imp 44537 89
imp 10120 44538
imp 44539 89
imp 44540 89
imp 10085 44541
imp 44542 89
imp 44543 89
all 44544
imp 44545 89
imp 44546 89
all 44547
imp 44548 89
imp 44549 89
all 44550
imp 44551 89
imp 44552 89
all 44553
imp 44554 89
imp 10079 44555
imp 44556 89
imp 44535 44557
imp 44558 89
imp 28247 1582
imp 6710 44560
imp 30539 44561
imp 44559 44562
all 44563
all 44564
all 44565
all 44566
= 6740 399
imp 44568 89
all 44569
imp 44570 89
imp 44571 1288
= 1290 1334
imp 44573 89
all 44574
imp 44575 89
= 1295 5703
imp 10188 1379
imp 44578 89
imp 44579 89
imp 44577 44580
imp 44581 89
imp 44582 89
all 44583
imp 44584 89
imp 44585 89
all 44586
imp 44587 89
imp 44588 89
all 44589
imp 44590 89
imp 44591 89
all 44592
imp 44593 89
imp 44576 44594
imp 44595 89
imp 44572 44596
imp 44597 89
= 1219 1305
imp 8359 1583
imp 44599 44600
imp 44598 44601
all 44602
all 44603
all 44604
all 44605
all 44606
spec 1592 485 5557
spec 44607 399 44608
spec 44567 142 44609
spec 44534 263 44610
spec 44527 17 44611
spec 44518 5 44612
spec 44510 43815 44613
mp 44503 44614 5557
= 44504 1
subst 44282 44091 44099 44185 44183
= 44504 3306
refl 44480
law 44619
subst 44618 263 17022 21387 44620
subst 44616 44193 44099 44203 44621
subst 44616 44099 44091 44617 44622
subst 44616 44091 485 5557 44623
mp 44481 44615 44624
mp 1935 44625 5557
mp 1959 44626 5557
mp 43843 44627 44256
refl 44262
law 44629
subst 44479 44262 17 44628 44630
* 480 1
+ 44277 44632
= 44633 44279
= 1 44271
= 44091 485
imp 42587 2348
imp 8876 3825
imp 44638 89
imp 44639 89
imp 6616 44640
imp 44641 89
imp 44642 89
imp 42593 44643
imp 44644 89
imp 44645 89
all 44646
imp 44647 89
imp 44648 89
all 44649
imp 44650 89
imp 44651 89
all 44652
imp 44653 89
imp 44654 89
all 44655
imp 44656 89
imp 42592 44657
imp 44658 89
imp 44637 44659
imp 44660 89
= 5231 675
imp 44662 89
all 44663
imp 44664 89
imp 44665 1288
= 6578 703
imp 44667 89
all 44668
imp 44669 89
= 29678 1342
imp 29703 1376
imp 44672 89
imp 44673 89
imp 6710 44674
imp 44675 89
imp 44676 89
imp 44671 44677
imp 44678 89
imp 44679 89
all 44680
imp 44681 89
imp 44682 89
all 44683
imp 44684 89
imp 44685 89
all 44686
imp 44687 89
imp 44688 89
all 44689
imp 44690 89
imp 44670 44691
imp 44692 89
imp 44666 44693
imp 44694 89
= 44093 537
* 43846 142
= 44697 127
imp 5280 44698
imp 29640 44699
imp 30459 44700
imp 44696 44701
imp 44695 44702
= 8321 1229
imp 44704 89
all 44705
imp 44706 89
imp 44707 3304
= 5231 650
imp 44709 89
all 44710
imp 44711 89
= 29738 1305
imp 29798 28108
imp 44714 89
imp 44715 89
imp 8359 44716
imp 44717 89
imp 44718 89
imp 44713 44719
imp 44720 89
imp 44721 89
all 44722
imp 44723 89
imp 44724 89
all 44725
imp 44726 89
imp 44727 89
all 44728
imp 44729 89
imp 44730 89
all 44731
imp 44732 89
imp 44712 44733
imp 44734 89
imp 44708 44735
imp 44736 89
+ 675 485
= 44738 703
= 1678 142
imp 14647 44740
imp 8681 44741
imp 30616 44742
imp 44739 44743
imp 44737 44744
all 44745
= 8421 1650
imp 44747 89
all 44748
imp 44749 89
imp 44750 5149
= 29870 1334
imp 29930 28253
imp 44753 89
imp 44754 89
imp 8439 44755
imp 44756 89
imp 44757 89
imp 44752 44758
imp 44759 89
imp 44760 89
all 44761
imp 44762 89
imp 44763 89
all 44764
imp 44765 89
imp 44766 89
all 44767
imp 44768 89
imp 44769 89
all 44770
imp 44771 89
imp 8325 44772
imp 44773 89
imp 44751 44774
imp 44775 89
+ 1229 537
= 44777 650
imp 8777 28317
imp 1333 44779
imp 44778 44780
imp 44776 44781
all 44782
all 44783
= 6074 1615
imp 44785 89
all 44786
imp 44787 89
imp 44788 7458
= 30001 1297
imp 30053 28377
imp 44791 89
imp 44792 89
imp 8534 44793
imp 44794 89
imp 44795 89
imp 44790 44796
imp 44797 89
imp 44798 89
all 44799
imp 44800 89
imp 44801 89
all 44802
imp 44803 89
imp 44804 89
all 44805
imp 44806 89
imp 44807 89
all 44808
imp 44809 89
imp 8425 44810
imp 44811 89
imp 44789 44812
imp 44813 89
imp 8876 28402
imp 6616 44815
imp 42593 44816
imp 44814 44817
all 44818
all 44819
all 44820
= 6110 1343
imp 44822 89
all 44823
imp 44824 89
imp 44825 1288
= 6074 1305
imp 44827 89
all 44828
imp 44829 89
= 30097 5302
imp 10120 44010
imp 44832 89
imp 44833 89
imp 44831 44834
imp 44835 89
imp 44836 89
all 44837
imp 44838 89
imp 44839 89
all 44840
imp 44841 89
imp 44842 89
all 44843
imp 44844 89
imp 44845 89
all 44846
imp 44847 89
imp 44830 44848
imp 44849 89
imp 44826 44850
imp 44851 89
imp 29703 1582
imp 6710 44853
imp 44671 44854
imp 44852 44855
all 44856
all 44857
all 44858
all 44859
spec 44607 480 44608
spec 44860 127 44861
spec 44821 262 44862
spec 44784 17 44863
spec 44746 746 44864
spec 44703 1 44865
mp 44661 44866 5557
mp 44636 44867 5557
mp 1935 44868 5557
mp 26901 44869 26941
mp 4192 44870 5557
refl 44265
law 44872
subst 44635 44265 17 44871 44873
subst 44634 17 44265 44874 44470
subst 44478 17 44262 44631 44875
subst 44274 44276 26437 44475 44876
* 5 2226
* 1 44878
* 127 26091
* 5 44880
* 1 44881
* 5 23603
* 1 44883
* 1 24827
* 5 33811
* 1 44886
* 142 26091
* 5 44888
* 1 44889
* 5 4632
* 1 44891
+ 44890 44892
+ 44887 44893
+ 44885 44894
+ 44884 44895
+ 44882 44896
+ 44879 44897
+ 24833 44898
= 1 44273
+ 44882 44884
+ 44879 44901
+ 24833 44902
+ 44895 44903
* 17 26091
* 5 44905
* 262 26097
* 17 44907
* 5 44908
+ 44909 29195
+ 44906 44910
+ 29193 44911
* 5 3203
* 17 4632
* 5 44914
* 142 26097
* 17 44916
* 5 44917
* 17 23606
* 5 44919
+ 44918 44920
+ 44915 44921
+ 44913 44922
+ 44912 44923
= 44924 1
+ 44884 44894
+ 44882 44926
+ 44879 44927
+ 24833 44928
+ 44885 44929
+ 44920 44911
+ 44918 44931
+ 44915 44932
+ 44913 44933
+ 29193 44934
= 44935 1
+ 44885 44928
+ 24833 44937
+ 29193 44933
+ 44913 44939
+ 44913 1
= 44940 44941
= 44939 1
+ 44885 44927
+ 44879 44944
+ 29193 44932
+ 44915 44946
+ 44915 1
= 44947 44948
= 44946 1
+ 44885 44926
+ 44882 44951
+ 29193 44931
+ 44918 44953
+ 44918 1
= 44954 44955
+ 44920 1
+ 29193 44957
+ 29193 1
+ 44920 44959
= 44958 44960
+ 29213 8
+ 5 29215
= 44962 44963
all 44964
spec 34 44885 5557
spec 44965 44884 44966
spec 44961 44894 44967
refl 44952
law 44969
subst 44956 44951 44896 44968 44970
+ 29193 44955
+ 44918 44959
= 44972 44973
spec 44965 44882 44966
spec 44974 44926 44975
subst 44950 44952 44897 44971 44976
refl 44945
law 44978
subst 44949 44944 44897 44977 44979
+ 29193 44948
+ 44915 44959
= 44981 44982
spec 44965 44879 44966
spec 44983 44927 44984
subst 44943 44945 44898 44980 44985
refl 44938
law 44987
subst 44942 44937 44898 44986 44988
+ 29193 44941
+ 44913 44959
= 44990 44991
spec 44965 24833 44966
spec 44992 44928 44993
subst 44936 44938 44899 44989 44994
+ 44894 44903
+ 44885 44996
+ 44911 44923
+ 29193 44998
= 44999 44959
= 44998 1
+ 44884 44893
+ 44882 45002
+ 44879 45003
+ 24833 45004
+ 44887 45005
+ 44920 44910
+ 44918 45007
+ 44915 45008
+ 44913 45009
+ 44906 45010
= 45011 1
+ 44887 45004
+ 24833 45013
+ 44906 45009
+ 44913 45015
= 45016 44941
= 45015 1
+ 44887 45003
+ 44879 45019
+ 44906 45008
+ 44915 45021
= 45022 44948
= 45021 1
+ 44887 45002
+ 44882 45025
+ 44906 45007
+ 44918 45027
= 45028 44955
+ 44906 44957
+ 44906 1
+ 44920 45031
= 45030 45032
* 127 26097
* 17 45034
+ 45035 8
+ 45035 1
+ 5 45037
= 45036 45038
all 45039
spec 34 44887 5557
spec 45040 44884 45041
spec 45033 44893 45042
refl 45026
law 45044
subst 45029 45025 44926 45043 45045
+ 44906 44955
+ 44918 45031
= 45047 45048
spec 45040 44882 45041
spec 45049 45002 45050
subst 45024 45026 44927 45046 45051
refl 45020
law 45053
subst 45023 45019 44927 45052 45054
+ 44906 44948
+ 44915 45031
= 45056 45057
spec 45040 44879 45041
spec 45058 45003 45059
subst 45018 45020 44928 45055 45060
refl 45014
law 45062
subst 45017 45013 44928 45061 45063
+ 44906 44941
+ 44913 45031
= 45065 45066
spec 45040 24833 45041
spec 45067 45004 45068
subst 45012 45014 44929 45064 45069
+ 44893 44903
+ 44887 45071
+ 44910 44923
+ 44906 45073
= 45074 45031
= 45073 1
+ 44884 44892
+ 44882 45077
+ 44879 45078
+ 24833 45079
+ 44890 45080
+ 44920 29195
+ 44918 45082
+ 44915 45083
+ 44913 45084
+ 44909 45085
= 45086 1
+ 44890 45079
+ 24833 45088
+ 44909 45084
+ 44913 45090
= 45091 44941
= 45090 1
+ 44890 45078
+ 44879 45094
+ 44909 45083
+ 44915 45096
= 45097 44948
= 45096 1
+ 44890 45077
+ 44882 45100
+ 44909 45082
+ 44918 45102
= 45103 44955
+ 44909 44957
+ 44909 1
+ 44920 45106
= 45105 45107
* 399 26175
* 127 45109
* 17 45110
+ 45111 8
+ 45111 1
+ 5 45113
= 45112 45114
all 45115
spec 34 44890 5557
spec 45116 44884 45117
spec 45108 44892 45118
refl 45101
law 45120
subst 45104 45100 45002 45119 45121
+ 44909 44955
+ 44918 45106
= 45123 45124
spec 45116 44882 45117
spec 45125 45077 45126
subst 45099 45101 45003 45122 45127
refl 45095
law 45129
subst 45098 45094 45003 45128 45130
+ 44909 44948
+ 44915 45106
= 45132 45133
spec 45116 44879 45117
spec 45134 45078 45135
subst 45093 45095 45004 45131 45136
refl 45089
law 45138
subst 45092 45088 45004 45137 45139
+ 44909 44941
+ 44913 45106
= 45141 45142
spec 45116 24833 45117
spec 45143 45079 45144
subst 45087 45089 45005 45140 45145
+ 44892 44903
+ 44890 45147
+ 29195 44923
+ 44909 45149
= 45150 45106
= 45149 1
+ 44892 44902
+ 24833 45153
+ 29195 44922
+ 44913 45155
= 45156 44941
= 45155 1
+ 44892 44901
+ 44879 45159
+ 29195 44921
+ 44915 45161
= 45162 44948
= 45161 1
+ 44892 44884
+ 44882 45165
+ 29195 44920
+ 44918 45167
= 45168 44955
+ 29195 1
+ 1 29195
= 45170 45171
spec 15 44892 5557
spec 45172 44884 45173
refl 45166
law 45175
subst 45169 45165 45077 45174 45176
+ 29195 44955
+ 44918 45170
= 45178 45179
* 127 23890
* 17 45181
+ 45182 8
+ 45182 1
+ 5 45184
= 45183 45185
all 45186
spec 34 44892 5557
spec 45187 44882 45188
spec 45180 44884 45189
subst 45164 45166 45078 45177 45190
refl 45160
law 45192
subst 45163 45159 45078 45191 45193
+ 29195 44948
+ 44915 45170
= 45195 45196
spec 45187 44879 45188
spec 45197 44901 45198
subst 45158 45160 45079 45194 45199
refl 45154
law 45201
subst 45157 45153 45079 45200 45202
+ 29195 44941
+ 44913 45170
= 45204 45205
spec 45187 24833 45188
spec 45206 44902 45207
subst 45152 45154 45080 45203 45208
refl 45148
law 45210
subst 45151 45147 45080 45209 45211
+ 44910 1
+ 44909 45170
= 45213 45214
+ 45111 5
+ 45216 1
= 45217 45112
all 45218
spec 23 44890 5557
spec 45219 44892 45220
spec 45215 44903 45221
subst 45076 45148 45081 45212 45222
subst 45076 45081 45005 45146 45223
refl 45072
law 45225
subst 45075 45071 45005 45224 45226
+ 44911 1
+ 44906 45213
= 45228 45229
+ 45035 5
+ 45231 1
= 45232 45036
all 45233
spec 23 44887 5557
spec 45234 44893 45235
spec 45230 44903 45236
subst 45001 45072 45006 45227 45237
subst 45001 45006 44929 45070 45238
refl 44997
law 45240
subst 45000 44996 44929 45239 45241
+ 44912 1
+ 29193 45228
= 45243 45244
+ 29213 5
+ 45246 1
= 45247 44962
all 45248
spec 23 44885 5557
spec 45249 44894 45250
spec 45245 44903 45251
subst 44925 44997 44930 45242 45252
subst 44925 44930 44899 44995 45253
+ 44895 44266
+ 44912 44272
= 45256 45243
= 44272 1
+ 24833 44884
* 17022 45259
+ 44913 44920
* 21343 45261
= 45262 1
+ 44879 44882
+ 45259 45264
+ 44915 44918
+ 45261 45266
= 45267 1
+ 44884 45264
+ 24833 45269
+ 44920 45266
+ 44913 45271
= 45272 44941
= 45271 1
+ 44884 44882
+ 44879 45275
+ 44920 44918
+ 44915 45277
= 45278 44948
+ 1 44920
= 44957 45280
spec 15 44884 5557
spec 45281 44882 45282
refl 45276
law 45284
subst 45279 45275 44901 45283 45285
+ 44920 44948
+ 44915 44957
= 45287 45288
* 127 33754
* 17 45290
+ 45291 8
+ 45291 1
+ 5 45293
= 45292 45294
all 45295
spec 34 44884 5557
spec 45296 44879 45297
spec 45289 44882 45298
subst 45274 45276 44902 45286 45299
refl 45270
law 45301
subst 45273 45269 44902 45300 45302
+ 45261 1
+ 44913 44957
= 45304 45305
* 17 2226
+ 45307 5
+ 45308 1
+ 45307 8
= 45309 45310
all 45311
spec 23 24833 5557
spec 45312 44884 45313
spec 45306 45264 45314
subst 45268 45270 44903 45303 45315
* 51 45259
* 262 45259
+ 45317 45318
* 51 45261
* 399 45261
+ 45320 45321
= 45322 1
+ 45259 45318
+ 45261 45321
= 45325 45304
= 45321 1
* 262 24833
* 262 44884
+ 45328 45329
* 399 44913
* 399 44920
+ 45331 45332
= 45333 1
+ 44879 45329
+ 44915 45332
= 45336 44948
= 45332 1
* 262 44883
* 1 45339
* 399 44919
* 5 45341
= 45342 59
= 45341 1
* 262 23603
* 5 45345
* 399 23606
* 17 45347
= 45348 70
= 45347 1
* 2226 399
* 4632 1
* 142 2765
= 45352 45353
spec 33134 262 33135
spec 45354 399 45355
* 2445 399
* 18312 485
= 45358 16570
spec 29239 127 29240
refl 45357
law 45361
subst 45359 2445 2226 45360 45362
= 1 45358
* 18312 1
* 399 2306
= 45365 45366
spec 29252 127 29253
spec 45367 399 45368
subst 45364 45357 45345 45369 45362
subst 45350 45357 45351 45363 45370
subst 45350 45351 44880 45356 45371
refl 45346
law 45373
subst 45349 45345 44880 45372 45374
* 2182 23603
spec 29265 23603 29266
* 2954 23603
* 16899 23606
* 1 23606
= 45379 45380
refl 45378
law 45382
subst 45381 2954 2182 29272 45383
= 1 45379
spec 29279 23603 29280
subst 45385 45378 45339 45386 45383
subst 45344 45378 45376 45384 45387
subst 45344 45376 45346 45377 45388
subst 45344 45346 44881 45375 45389
refl 45340
law 45391
subst 45343 45339 44881 45390 45392
* 35084 44883
* 400 1
* 5 2765
= 45395 45396
spec 85 262 24839
spec 45397 44883 45398
* 2565 44883
* 16898 44919
* 1 44919
= 45401 45402
spec 29239 1 29240
refl 45400
law 45405
subst 45403 2565 35084 45404 45406
= 1 45401
spec 29252 1 29253
spec 39430 44883 45409
subst 45408 45400 45329 45410 45406
subst 45338 45400 45394 45407 45411
subst 45338 45394 45340 45399 45412
subst 45338 45340 44882 45393 45413
refl 45335
law 45415
subst 45337 45329 44882 45414 45416
+ 1 45332
= 45333 45418
= 45331 1
* 262 5127
* 1 45421
* 399 3203
* 5 45423
= 45424 59
= 45423 1
* 5 2445
* 17 18312
= 45428 70
refl 45427
law 45430
subst 45429 2445 2226 45360 45431
* 2182 127
spec 29265 127 29266
* 2954 127
* 16899 142
= 45436 4537
refl 45435
law 45438
subst 45437 2954 2182 29272 45439
= 1 45436
spec 29279 127 29280
subst 45441 45435 45421 45442 45439
subst 45426 45435 45433 45440 45443
subst 45426 45433 45427 45434 45444
subst 45426 45427 44878 45432 45445
refl 45422
law 45447
subst 45425 45421 44878 45446 45448
* 35084 5127
spec 45397 5127 45398
* 2565 5127
* 16898 3203
* 1 3203
= 45453 45454
refl 45452
law 45456
subst 45455 2565 35084 45404 45457
= 1 45453
spec 39430 5127 45409
subst 45459 45452 45328 45460 45457
subst 45420 45452 45450 45458 45461
subst 45420 45450 45422 45451 45462
subst 45420 45422 44879 45449 45463
refl 45330
law 45465
subst 45419 45328 44879 45464 45466
subst 45334 45335 45264 45417 45467
* 399 44941
+ 45331 2765
= 45469 45470
spec 29407 24833 29408
spec 45471 44884 45472
subst 45327 45330 45264 45468 45473
refl 45324
law 45475
subst 45326 45318 45264 45474 45476
+ 1 45321
= 45322 45478
= 45320 1
* 51 24833
* 51 44884
+ 45481 45482
* 51 44913
* 51 44920
+ 45484 45485
= 45486 1
+ 24833 45482
+ 44913 45485
= 45489 44941
spec 56 44884 5557
refl 45488
law 45492
subst 45490 45482 44884 45491 45493
+ 1 45485
= 45486 45495
spec 56 24833 5557
refl 45483
law 45498
subst 45496 45481 24833 45497 45499
subst 45487 45488 45259 45494 45500
* 51 44941
+ 45484 55
= 45502 45503
spec 23237 24833 23238
spec 45504 44884 45505
subst 45480 45483 45259 45501 45506
refl 45319
law 45508
subst 45479 45317 45259 45507 45509
subst 45323 45324 45265 45477 45510
spec 44426 45259 44427
subst 45263 45319 45265 45511 45512
subst 45263 45265 44903 45316 45513
* 17022 44265
* 21343 44271
= 45516 44424
= 44271 1
+ 64 40073
* 45519 127
* 29446 142
= 45521 1
* 40073 127
+ 24684 45523
* 29218 142
+ 24824 45525
= 45526 1
+ 24833 45523
+ 44913 45525
= 45529 44941
= 45525 1
* 400 127
* 1 45532
* 16668 142
* 5 45534
= 45535 59
= 45534 1
* 5 29236
* 17 38379
= 45539 70
spec 16611 127 16612
refl 45538
law 45542
subst 45540 29236 23603 45541 45543
spec 31035 127 31036
subst 45537 45538 44883 45544 45545
refl 45533
law 45547
subst 45536 45532 44883 45546 45548
* 29218 1
* 5 31033
= 45550 45551
spec 85 400 24839
spec 45552 127 45553
subst 45531 45533 44884 45549 45554
refl 45528
law 45556
subst 45530 45523 44884 45555 45557
+ 1 45525
= 45526 45559
refl 45524
law 45561
subst 45560 24684 24833 24841 45562
subst 45527 45528 45259 45558 45563
* 29446 1
+ 24836 45550
= 45565 45566
+ 3208 5
* 45568 1
+ 28587 59
= 45569 45570
all 45571
spec 80 64 5557
spec 45572 40073 45573
spec 45567 127 45574
subst 45522 45524 45259 45564 45575
= 44271 4537
= 29188 1
+ 5 400
* 45579 1
= 29515 1
+ 59 45395
= 29520 1
+ 64 45395
= 29524 18931
= 29519 1
* 5 16539
= 29528 1
* 64 399
spec 24838 399 24840
= 29533 16570
refl 28315
law 45592
subst 45591 59 64 24847 45593
= 1 29533
spec 84 399 24857
subst 45595 28315 45587 45596 45593
subst 45588 28315 45589 45594 45597
subst 45588 45589 40073 45590 45598
= 29544 70
refl 45396
law 45601
subst 45600 2765 16539 16613 45602
spec 31035 1 31036
subst 45586 45396 45587 45603 45604
subst 45586 45587 40073 45599 45605
refl 45584
law 45607
subst 45585 45395 40073 45606 45608
+ 1 29519
= 29520 45610
refl 45582
law 45612
subst 45611 59 64 24847 45613
subst 45583 45584 45519 45609 45614
* 29514 1
+ 70 31033
= 45616 45617
spec 16739 400 16740
spec 45618 1 45619
subst 45581 45582 45519 45615 45620
= 29188 64
= 26437 1
* 21343 5
= 29575 1
+ 380 16898
= 29578 1
+ 5 16898
= 29582 25
refl 45628
law 45630
subst 45629 16898 400 16912 45631
= 29578 17451
refl 45626
law 45634
subst 45633 380 5 41216 45635
subst 45627 45628 45579 45632 45636
spec 44460 5 44461
subst 45625 45626 45579 45637 45638
= 26437 2639
refl 746
law 45641
subst 45640 480 21343 23274 45642
subst 45623 45624 45579 45639 45643
refl 44264
law 45645
subst 45622 746 45579 45644 45646
subst 45578 45580 45519 45621 45647
subst 45577 44264 45519 45648 44873
subst 45518 45520 45259 45576 45649
refl 45515
law 45651
subst 45517 44265 45259 45650 45652
* 1 44271
= 44272 45654
refl 44266
law 45656
subst 45655 263 17022 21387 45657
subst 45258 45515 45260 45653 45658
subst 45258 45260 44903 45514 45659
refl 45255
law 45661
subst 45257 44266 44903 45660 45662
+ 1 44272
= 44273 45664
= 44270 1
+ 44885 44887
* 21343 45667
+ 29193 44906
* 23154 45669
= 45670 1
+ 45667 44893
+ 45669 1
+ 29193 45031
= 45673 45674
spec 45249 44887 45250
spec 45675 44893 45676
* 51 45667
* 399 45667
+ 45678 45679
* 51 45669
* 485 45669
+ 45681 45682
= 45683 1
+ 45667 45679
+ 45669 45682
= 45686 45673
= 45682 1
+ 44892 44890
spec 45172 44890 45173
* 399 44885
* 399 44887
+ 45691 45692
* 485 29193
* 485 44906
+ 45694 45695
= 45696 1
+ 44892 45692
+ 29195 45695
= 45699 45170
= 45695 1
* 399 44886
* 1 45702
* 485 44905
* 5 45704
= 45705 59
= 45704 1
* 399 33811
* 5 45708
* 485 26091
* 17 45710
= 45711 70
= 45710 1
* 142 3448
* 262 4897
= 45715 2565
refl 45714
law 45717
subst 45716 3448 26091 26151 45718
* 4632 262
* 23865 1
* 262 3350
= 45721 45722
spec 39431 399 39432
spec 45723 262 45724
* 18312 262
* 18451 399
= 45727 16539
spec 16611 142 16612
refl 45726
law 45730
subst 45728 18312 4632 45729 45731
= 1 45727
* 18451 1
* 485 2565
= 45734 45735
spec 31022 142 31023
spec 45736 262 45737
subst 45733 45726 45708 45738 45731
subst 45713 45726 45720 45732 45739
subst 45713 45720 45714 45725 45740
subst 45713 45714 44888 45719 45741
refl 45709
law 45743
subst 45712 45708 44888 45742 45744
* 400 33811
spec 31035 33811 31036
* 16898 33811
* 5169 26091
* 1 26091
= 45749 45750
refl 45748
law 45752
subst 45751 16898 400 16912 45753
= 1 45749
spec 31048 33811 31049
subst 45755 45748 45702 45756 45753
subst 45707 45748 45746 45754 45757
subst 45707 45746 45709 45747 45758
subst 45707 45709 44889 45745 45759
refl 45703
law 45761
subst 45706 45702 44889 45760 45762
* 16539 44886
spec 35679 44886 35680
* 2765 44886
* 5183 44905
* 1 44905
= 45767 45768
refl 45766
law 45770
subst 45769 2765 16539 16613 45771
= 1 45767
spec 29251 44886 35689
subst 45773 45766 45692 45774 45771
subst 45701 45766 45764 45772 45775
subst 45701 45764 45703 45765 45776
subst 45701 45703 44890 45763 45777
refl 45698
law 45779
subst 45700 45692 44890 45778 45780
+ 1 45695
= 45696 45782
= 45694 1
* 399 24827
* 1 45785
* 485 3198
* 5 45787
= 45788 59
= 45787 1
* 5 18312
= 29468 70
refl 45791
law 45793
subst 45792 18312 4632 45729 45794
* 400 142
spec 31035 142 31036
* 16898 142
* 5169 262
= 45799 35084
refl 45798
law 45801
subst 45800 16898 400 16912 45802
= 1 45799
spec 31048 142 31049
subst 45804 45798 45785 45805 45802
subst 45790 45798 45796 45803 45806
subst 45790 45796 45791 45797 45807
subst 45790 45791 44891 45795 45808
refl 45786
law 45810
subst 45789 45785 44891 45809 45811
* 16539 24827
spec 35679 24827 35680
* 2765 24827
* 5183 3198
* 1 3198
= 45816 45817
refl 45815
law 45819
subst 45818 2765 16539 16613 45820
= 1 45816
spec 29251 24827 35689
subst 45822 45815 45691 45823 45820
subst 45784 45815 45813 45821 45824
subst 45784 45813 45786 45814 45825
subst 45784 45786 44892 45812 45826
refl 45693
law 45828
subst 45783 45691 44892 45827 45829
subst 45697 45698 45689 45781 45830
* 485 44959
+ 45694 3350
= 45832 45833
spec 16631 44885 16632
spec 45834 44887 45835
subst 45688 45693 45689 45831 45836
subst 45688 45689 44893 45690 45837
refl 45685
law 45839
subst 45687 45679 44893 45838 45840
+ 1 45682
= 45683 45842
= 45681 1
* 51 44885
* 51 44887
+ 45845 45846
* 51 29193
* 51 44906
+ 45848 45849
= 45850 1
+ 44885 45846
+ 29193 45849
= 45853 44959
spec 56 44887 5557
refl 45852
law 45856
subst 45854 45846 44887 45855 45857
+ 1 45849
= 45850 45859
spec 56 44885 5557
refl 45847
law 45862
subst 45860 45845 44885 45861 45863
subst 45851 45852 45667 45858 45864
* 51 44959
+ 45848 55
= 45866 45867
spec 23237 44885 23238
spec 45868 44887 45869
subst 45844 45847 45667 45865 45870
refl 45680
law 45872
subst 45843 45678 45667 45871 45873
subst 45684 45685 45672 45841 45874
spec 44460 45667 44461
subst 45671 45680 45672 45875 45876
subst 45671 45672 44895 45677 45877
* 21343 44262
* 23154 44269
= 45880 44458
= 44269 1
* 1 2182
+ 64 45883
* 45884 142
+ 18920 30825
* 45886 262
= 45887 1
* 64 142
* 45883 142
+ 45889 45890
* 30825 262
+ 29451 45892
= 45893 1
+ 44885 45890
+ 29193 45892
= 45896 44959
= 45892 1
* 2182 142
* 1 45899
* 16652 262
* 5 45901
= 45902 59
= 45901 1
* 5 3407
* 17 3448
= 45906 70
spec 29239 142 29240
refl 45905
law 45909
subst 45907 3407 33811 45908 45910
spec 29265 142 29266
subst 45904 45905 44886 45911 45912
refl 45900
law 45914
subst 45903 45899 44886 45913 45915
* 30825 1
* 5 29263
= 45917 45918
spec 85 2182 24839
spec 45919 142 45920
subst 45898 45900 44887 45916 45921
refl 45895
law 45923
subst 45897 45890 44887 45922 45924
+ 1 45892
= 45893 45926
spec 24838 142 24840
refl 45891
law 45929
subst 45927 45889 44885 45928 45930
subst 45894 45895 45667 45925 45931
* 45886 1
+ 24836 45917
= 45933 45934
spec 45572 45883 45573
spec 45935 142 45936
subst 45888 45891 45667 45932 45937
= 44269 35084
= 44268 1
+ 1 35084
* 5 45941
* 17 45579
= 45943 1
* 5 35084
+ 59 45945
+ 69 35769
= 45947 1
+ 64 45945
+ 18920 35769
= 45950 18931
= 35769 1
* 64 262
spec 24838 262 24840
= 29181 16539
refl 1678
law 45956
subst 45955 59 64 24847 45957
= 1 29181
spec 84 262 24857
subst 45959 1678 45945 45960 45957
subst 45952 1678 45953 45958 45961
subst 45952 45953 45883 45954 45962
refl 45949
law 45964
subst 45951 45945 45883 45963 45965
+ 1 35769
= 45947 45967
refl 45946
law 45969
subst 45968 59 64 24847 45970
subst 45948 45949 45884 45966 45971
* 127 8
+ 163 821
= 45973 45974
all 45975
spec 74 5 5557
spec 45976 1 45977
spec 72 35084 45978
subst 45944 45946 45884 45972 45979
= 44268 70
= 746 1
* 17022 1
= 45624 1
+ 55 2565
= 45626 1
+ 1 2565
= 45628 8
refl 45987
law 45989
subst 45988 2565 35084 45404 45990
= 45626 36627
refl 45985
law 45993
subst 45992 55 1 23809 45994
subst 45986 45987 45941 45991 45995
spec 44426 1 44427
subst 45984 45985 45941 45996 45997
= 746 64
refl 43815
law 46000
subst 45999 263 17022 21387 46001
subst 45982 45983 45941 45998 46002
refl 44261
law 46004
subst 45981 43815 45941 46003 46005
subst 45940 45942 45884 45980 46006
subst 45939 44261 45884 46007 44630
subst 45882 45885 45667 45938 46008
refl 45879
law 46010
subst 45881 44262 45667 46009 46011
* 1 44269
= 44270 46013
refl 44263
law 46015
subst 46014 480 21343 23274 46016
subst 45666 45879 45668 46012 46017
subst 45666 45668 44895 45878 46018
refl 44267
law 46020
subst 45665 44263 44895 46019 46021
subst 44274 45255 44904 45663 46022
subst 44274 44904 44899 45254 46023
subst 44900 44267 44899 46024 46021
* 5 26091
* 1 46026
+ 46027 40073
+ 45883 46028
+ 64 46029
* 46030 14088
* 17 26097
* 5 46032
+ 46033 29218
+ 30825 46034
+ 18920 46035
* 46036 14066
= 46037 1
+ 24833 44885
+ 46039 44928
+ 44913 29193
+ 46041 44933
= 46042 1
+ 46041 1
= 46044 44991
spec 45312 44885 45313
spec 46045 44928 46046
subst 46043 44938 44899 44989 46047
* 64 14088
* 46029 14088
+ 46049 46050
* 18920 14066
* 46035 14066
+ 46052 46053
= 46054 1
+ 46039 46050
+ 46041 46053
= 46057 46044
= 46053 1
+ 44879 44887
+ 46060 45003
+ 44915 44906
+ 46062 45008
= 46063 1
+ 46062 1
= 46065 45057
* 127 23865
* 17 46067
+ 46068 5
+ 46069 1
+ 46068 8
= 46070 46071
all 46072
spec 23 44879 5557
spec 46073 44887 46074
spec 46066 45003 46075
subst 46064 45020 44928 45055 46076
* 45883 14088
* 46028 14088
+ 46078 46079
* 30825 14066
* 46034 14066
+ 46081 46082
= 46083 1
+ 46060 46079
+ 46062 46082
= 46086 46065
= 46082 1
+ 44882 44890
+ 46089 45077
+ 44918 44909
+ 46091 45082
= 46092 1
+ 46091 1
= 46094 45124
* 262 26175
* 127 46096
* 17 46097
+ 46098 5
+ 46099 1
+ 46098 8
= 46100 46101
all 46102
spec 23 44882 5557
spec 46103 44890 46104
spec 46095 45077 46105
subst 46093 45101 45003 45122 46106
* 46027 14088
* 40073 14088
+ 46108 46109
* 46033 14066
* 29218 14066
+ 46111 46112
= 46113 1
+ 46089 46109
+ 46091 46112
= 46116 46094
= 46112 1
* 40073 142
+ 45523 46119
+ 45525 29452
= 46121 1
+ 44884 46119
+ 44920 29452
= 46124 44957
= 29452 1
* 1 45796
= 29463 59
= 29462 1
subst 46129 45791 44891 45795 45797
refl 46127
law 46131
subst 46128 45796 44891 46130 46132
spec 45552 142 45553
subst 46126 46127 44892 46133 46134
refl 46123
law 46136
subst 46125 46119 44892 46135 46137
+ 1 29452
= 46121 46139
refl 46120
law 46141
subst 46140 45523 44884 45555 46142
subst 46122 46123 45077 46138 46143
* 29218 143
+ 45525 45550
= 46145 46146
* 29220 8
* 29220 5
+ 46149 29484
= 46148 46150
all 46151
spec 74 40073 5557
spec 46152 127 46153
spec 46147 142 46154
subst 46118 46120 45077 46144 46155
refl 46115
law 46157
subst 46117 46109 45077 46156 46158
+ 1 46112
= 46113 46160
= 46111 1
* 46027 127
* 46027 142
+ 46163 46164
* 46033 142
* 46033 262
+ 46166 46167
= 46168 1
+ 44882 46164
+ 44918 46167
= 46171 44955
= 46167 1
* 46026 142
* 1 46174
* 46032 262
* 5 46176
= 46177 59
= 46176 1
* 26091 142
* 5 46180
* 26097 262
* 17 46182
= 46183 70
= 46182 1
* 262 4632
* 399 23865
= 46187 1
* 33811 399
* 26091 1
* 262 2765
= 46190 46191
spec 39431 262 39432
spec 46192 399 46193
* 3407 399
* 3448 485
= 46196 16570
refl 46195
law 46198
subst 46197 3407 33811 45908 46199
= 1 46196
* 3448 1
* 399 2565
= 46202 46203
spec 29252 142 29253
spec 46204 399 46205
subst 46201 46195 46186 46206 46199
subst 46188 46195 46189 46200 46207
subst 46188 46189 44888 46194 46208
* 262 18312
* 399 18451
= 46211 2765
refl 46210
law 46213
subst 46212 18312 4632 45729 46214
* 26097 1
* 399 3350
= 46216 46217
spec 29252 399 29253
spec 46218 142 46219
subst 46185 46210 46186 46215 46220
subst 46185 46186 44888 46209 46221
refl 46181
law 46223
subst 46184 46180 44888 46222 46224
* 46032 1
* 17 46216
= 46226 46227
spec 24855 26091 24856
spec 46228 142 46229
subst 46179 46181 44889 46225 46230
refl 46175
law 46232
subst 46178 46174 44889 46231 46233
* 46033 1
* 5 46226
= 46235 46236
spec 85 46026 24839
spec 46237 142 46238
subst 46173 46175 44890 46234 46239
refl 46170
law 46241
subst 46172 46164 44890 46240 46242
+ 1 46167
= 46168 46244
= 46166 1
* 46026 127
* 1 46247
* 46032 142
* 5 46249
= 46250 59
= 46249 1
* 26091 127
* 5 46253
* 26097 142
* 17 46255
= 46256 70
= 46255 1
* 262 29236
* 399 38379
= 46260 2765
refl 46259
law 46262
subst 46261 29236 23603 45541 46263
spec 46218 127 46219
subst 46258 46259 45345 46264 46265
subst 46258 45345 44880 45372 46266
refl 46254
law 46268
subst 46257 46253 44880 46267 46269
spec 46228 127 46229
subst 46252 46254 44881 46270 46271
refl 46248
law 46273
subst 46251 46247 44881 46272 46274
spec 46237 127 46238
subst 46246 46248 44882 46275 46276
refl 46165
law 46278
subst 46245 46163 44882 46277 46279
subst 46169 46170 46089 46243 46280
* 46033 143
+ 46166 46235
= 46282 46283
* 127 26175
* 17 46285
* 46286 8
* 46286 5
* 46286 1
+ 46288 46289
= 46287 46290
all 46291
spec 74 46027 5557
spec 46292 127 46293
spec 46284 142 46294
subst 46162 46165 46089 46281 46295
refl 46110
law 46297
subst 46161 46108 46089 46296 46298
subst 46114 46115 46090 46159 46299
* 46034 1
+ 46235 45550
= 46301 46302
+ 46286 5
* 46304 1
+ 46289 59
= 46305 46306
all 46307
spec 80 46027 5557
spec 46308 40073 46309
spec 46303 14088 46310
subst 46088 46110 46090 46300 46311
subst 46088 46090 45003 46107 46312
refl 46085
law 46314
subst 46087 46079 45003 46313 46315
+ 1 46082
= 46083 46317
= 46081 1
* 45883 127
+ 46320 45890
* 30825 142
+ 46322 45892
= 46323 1
+ 44879 45890
+ 44915 45892
= 46326 44948
refl 46325
law 46328
subst 46327 45890 44887 45922 46329
= 46323 45926
= 46322 1
* 1 45433
* 16652 142
* 5 46334
= 46335 59
= 46334 1
subst 46337 45427 44878 45432 45434
refl 46333
law 46339
subst 46336 45433 44878 46338 46340
spec 45919 127 45920
subst 46332 46333 44879 46341 46342
refl 46321
law 46344
subst 46331 46320 44879 46343 46345
subst 46324 46325 46060 46330 46346
* 30825 143
+ 46322 45917
= 46348 46349
* 30832 8
* 30832 5
* 30832 1
+ 46352 46353
= 46351 46354
all 46355
spec 74 45883 5557
spec 46356 127 46357
spec 46350 142 46358
subst 46319 46321 46060 46347 46359
refl 46080
law 46361
subst 46318 46078 46060 46360 46362
subst 46084 46085 46061 46316 46363
* 46035 1
+ 45917 46301
= 46365 46366
+ 30832 5
* 46368 1
+ 46353 59
= 46369 46370
all 46371
spec 80 45883 5557
spec 46372 46028 46373
spec 46367 14088 46374
subst 46059 46080 46061 46364 46375
subst 46059 46061 44928 46077 46376
refl 46056
law 46378
subst 46058 46050 44928 46377 46379
+ 1 46053
= 46054 46381
= 46052 1
+ 24684 45889
+ 24824 29451
= 46385 1
+ 24833 45889
+ 44913 29451
= 46388 44941
refl 46387
law 46390
subst 46389 45889 44885 45928 46391
+ 1 29451
= 46385 46393
refl 46384
law 46395
subst 46394 24684 24833 24841 46396
subst 46386 46387 46039 46392 46397
* 18920 143
+ 24824 24836
= 46399 46400
* 3208 8
+ 28604 28587
= 46402 46403
all 46404
spec 74 64 5557
spec 46405 127 46406
spec 46401 142 46407
subst 46383 46384 46039 46398 46408
refl 46051
law 46410
subst 46382 46049 46039 46409 46411
subst 46055 46056 46040 46380 46412
* 46036 1
+ 24836 46365
= 46414 46415
spec 45572 46029 45573
spec 46416 14088 46417
subst 46038 46051 46040 46413 46418
subst 46038 46040 44899 46048 46419
* 46030 648
* 46036 1825
= 46422 46414
refl 46421
law 46424
subst 46423 648 14088 14200 46425
* 1 1825
= 44259 46427
= 44258 1
* 45579 45941
* 29514 45579
= 46431 1
+ 45884 46028
+ 45886 1
+ 30825 1
+ 18920 46435
= 46434 46436
+ 45568 1
+ 3208 8
= 46438 46439
all 46440
spec 23 64 5557
spec 46441 45883 46442
spec 46437 46028 46443
* 400 45941
+ 45942 46445
* 16668 45579
+ 45943 46447
= 46448 1
+ 45884 46445
+ 45886 46447
= 46451 46434
= 46447 1
+ 40073 46027
+ 29218 1
+ 1 29218
= 46455 46456
spec 15 40073 5557
spec 46457 46027 46458
* 400 35084
+ 45395 46460
* 16668 400
+ 29519 46462
= 46463 1
+ 40073 46460
+ 29218 46462
= 46466 46455
= 46462 1
* 5 45750
* 5 26097
* 17 46470
= 46471 1
* 64 26091
spec 24838 26091 24840
* 59 26091
* 69 26097
* 1 26097
= 46476 46477
refl 46475
law 46479
subst 46478 59 64 24847 46480
= 1 46476
spec 84 26091 24857
subst 46482 46475 46469 46483 46480
subst 46472 46475 46473 46481 46484
subst 46472 46473 46027 46474 46485
* 399 35084
* 5 46487
* 485 400
* 17 46489
= 46490 70
= 46489 1
* 1 3448
* 5 4897
= 46494 59
refl 46493
law 46496
subst 46495 3448 26091 26151 46497
* 16539 262
spec 35679 262 35680
* 2765 262
* 5183 399
= 46502 16539
refl 46501
law 46504
subst 46503 2765 16539 16613 46505
= 1 46502
spec 29251 262 35689
subst 46507 46501 46487 46508 46505
subst 46492 46501 46499 46506 46509
subst 46492 46499 46493 46500 46510
subst 46492 46493 45750 46498 46511
refl 46488
law 46513
subst 46491 46487 45750 46512 46514
spec 31035 35084 31036
subst 46468 46488 46469 46515 46516
subst 46468 46469 46027 46486 46517
refl 46465
law 46519
subst 46467 46460 46027 46518 46520
+ 1 46462
= 46463 46522
refl 46461
law 46524
subst 46523 45395 40073 45606 46525
subst 46464 46465 46454 46521 46526
* 16668 8
+ 29519 31033
= 46528 46529
* 18141 8
* 18141 5
+ 46532 29475
= 46531 46533
all 46534
spec 74 400 5557
spec 46535 1 46536
spec 46530 35084 46537
subst 46453 46461 46454 46527 46538
subst 46453 46454 46028 46459 46539
refl 46450
law 46541
subst 46452 46445 46028 46540 46542
+ 1 46447
= 46448 46544
refl 46446
law 46546
subst 46545 45942 45884 45980 46547
subst 46449 46450 46433 46543 46548
spec 45618 45941 45619
subst 46432 46446 46433 46549 46550
subst 46432 46433 46030 46444 46551
* 45579 43815
* 29514 746
= 46554 45616
refl 46553
law 46556
subst 46555 43815 45941 46003 46557
* 1 746
= 44258 46559
refl 43816
law 46561
subst 46560 746 45579 45644 46562
subst 46429 46553 46430 46558 46563
subst 46429 46430 46030 46552 46564
refl 43817
law 46566
subst 46428 43816 46030 46565 46567
subst 44260 46421 46031 46426 46568
subst 44260 46031 44899 46420 46569
subst 44260 44899 44267 46025 46570
subst 44260 44267 26437 44877 46571
mp 43818 44257 46572
mp 43814 5557 46573
intro 46574
gen 46575
mp 9118 9119 46576
intro 46577
dne 46578
mp 43783 5557 46579
intro 46580
gen 46581
mp 9118 9119 46582
intro 46583
dne 46584
mp 43752 5557 46585
intro 46586
gen 46587
mp 9118 9119 46588
intro 46589
dne 46590
intro 46591
intro 46592
intro 46593
gen 46594
gen 46595
gen 46596
gen 46597
gen 46598
mp 1863 43727 46599
intro 46600
mp 1397 5557 5557
intro 46602
intro 46603
mp 1399 5557 46604
intro 46605
dne 46606
spec 1292 127 5557
mp 1220 46608 5557
intro 46609
mp 1294 46607 46610
= 31411 127
= 43392 142
* 3080 485
= 46614 262
* 3407 537
= 46616 399
* 3448 703
= 46618 1
= 5231 1308
imp 46620 89
all 46621
imp 46622 89
+ 1313 703
= 17 46624
imp 46625 89
all 46626
imp 46627 89
imp 46628 89
imp 46623 46629
imp 46630 89
imp 46631 89
imp 1304 46632
imp 46633 89
imp 46634 89
imp 394 46635
imp 46636 89
imp 46637 89
all 46638
imp 46639 89
imp 46640 89
all 46641
imp 46642 89
= 8321 6077
imp 46644 89
all 46645
imp 46646 89
+ 6082 650
= 17 46648
imp 46649 89
all 46650
imp 46651 89
imp 46652 89
imp 46647 46653
imp 46654 89
imp 46655 89
imp 6592 46656
imp 46657 89
imp 46658 89
imp 394 46659
imp 46660 89
imp 46661 89
all 46662
imp 46663 89
imp 46664 89
all 46665
imp 46666 89
imp 10717 35030
imp 46667 46668
imp 11842 119
imp 11184 46670
all 46671
spec 1580 650 5557
spec 46672 399 46673
spec 46669 17 46674
mp 46643 46675 5557
mp 1333 46676 5557
refl 399
law 46678
subst 3297 399 17 46677 46679
* 35084 703
= 46681 127
= 6578 1345
imp 46683 89
all 46684
imp 46685 89
+ 1350 537
= 17 46687
imp 46688 89
all 46689
imp 46690 89
imp 46691 89
imp 46686 46692
imp 46693 89
imp 46694 89
imp 1341 46695
imp 46696 89
imp 46697 89
imp 394 46698
imp 46699 89
imp 46700 89
all 46701
imp 46702 89
imp 46703 89
all 46704
imp 46705 89
imp 12177 22112
imp 46643 46707
imp 10717 119
imp 28247 46709
all 46710
spec 1580 703 5557
spec 46711 262 46712
spec 46708 5 46713
mp 46706 46714 5557
mp 1370 46715 5557
subst 3578 262 5 46716 10724
* 70 703
= 46718 127
imp 10262 13888
imp 10969 46720
imp 12008 119
imp 1370 46722
all 46723
spec 1580 485 5557
spec 46724 142 46725
spec 46721 1 46726
mp 10251 46727 5557
= 261 11692
imp 46729 89
all 46730
imp 46731 89
+ 11697 142
= 17 46733
imp 46734 89
all 46735
imp 46736 89
imp 46737 89
imp 46732 46738
imp 46739 89
imp 46740 89
imp 11691 46741
imp 46742 89
imp 46743 89
imp 394 46744
imp 46745 89
imp 46746 89
all 46747
imp 46748 89
imp 46749 89
all 46750
imp 46751 89
= 1295 4540
= 14862 29414
= 142 537
imp 46754 46755
spec 35025 485 35026
spec 46756 703 46757
= 24764 1
= 1 24525
refl 4540
law 46761
subst 46760 4540 650 5557 46762
subst 46759 650 4540 46763 5557
mp 46753 46758 46764
subst 46752 127 485 46765 5557
mp 14647 46728 46766
subst 4193 142 1 46767 10269
subst 46719 1 142 46768 5557
subst 46682 5 262 46717 46769
subst 46619 17 399 46680 46770
intro 46771
mp 1372 5557 5557
intro 46773
intro 46774
mp 1374 5557 46775
intro 46776
dne 46777
mp 1372 46772 46778
intro 46779
mp 772 5557 5557
intro 46781
intro 46782
mp 1374 5557 46783
intro 46784
dne 46785
mp 772 46780 46786
intro 46787
mp 1375 5557 5557
intro 46789
intro 46790
mp 1377 5557 46791
intro 46792
dne 46793
mp 1375 46788 46794
intro 46795
mp 1370 5557 5557
intro 46797
intro 46798
mp 1377 5557 46799
intro 46800
dne 46801
mp 1370 46796 46802
intro 46803
mp 1378 5557 5557
intro 46805
intro 46806
mp 1380 5557 46807
intro 46808
dne 46809
mp 1378 46804 46810
intro 46811
mp 1333 5557 5557
intro 46813
intro 46814
mp 1380 5557 46815
intro 46816
dne 46817
mp 1333 46812 46818
intro 46819
mp 1381 5557 5557
intro 46821
intro 46822
mp 1383 5557 46823
intro 46824
dne 46825
mp 1381 46820 46826
intro 46827
mp 1296 5557 5557
intro 46829
intro 46830
mp 1383 5557 46831
intro 46832
dne 46833
mp 1296 46828 46834
intro 46835
mp 1384 46836 5557
mp 46617 5557 46837
intro 46838
gen 46839
mp 1386 5557 46840
intro 46841
dne 46842
mp 46615 5557 46843
intro 46844
gen 46845
mp 1389 5557 46846
intro 46847
dne 46848
mp 46613 5557 46849
intro 46850
gen 46851
mp 1392 5557 46852
intro 46853
dne 46854
mp 46612 5557 46855
intro 46856
gen 46857
mp 1395 46611 46858
intro 46859
dne 46860
intro 46861
intro 46862
intro 46863
intro 46864
intro 46865
gen 46866
gen 46867
gen 46868
gen 46869
gen 46870
gen 46871
gen 46872
mp 1593 46601 46873
intro 46874
imp 43658 39218
imp 46876 89
imp 46877 89
imp 394 46878
imp 46879 89
imp 46880 89
all 46881
imp 46882 89
imp 46883 89
all 46884
imp 46885 89
imp 43669 119
imp 46886 46887
all 46888
all 46889
imp 1580 46890
all 46891
all 27623
ind 1580
spec 1515 5 5557
mp 1468 46895 5557
subst 3095 51 1 43650 46896
intro 46897
intro 46898
gen 46899
gen 46900
mp 46893 46894 46901
= 17 288
imp 46903 89
imp 772 46904
imp 46905 89
imp 46906 89
all 46907
= 5 271
imp 46909 89
imp 4103 46910
imp 46911 89
imp 46912 89
all 46913
imp 46914 89
imp 20419 46915
spec 1551 17 5557
spec 46916 5 46917
mp 46886 46918 5557
= 17 271
imp 46920 89
imp 4103 46921
imp 46922 89
imp 46923 89
all 46924
imp 20408 17992
imp 46926 89
imp 46927 89
imp 394 46928
imp 46929 89
imp 46930 89
all 46931
imp 46932 89
imp 46933 89
all 46934
imp 46935 89
imp 18033 670
all 46937
all 46938
imp 46939 18076
imp 46940 89
imp 46941 89
imp 394 46942
imp 46943 89
imp 46944 89
all 46945
imp 46946 89
imp 46947 89
all 46948
imp 46949 89
= 5 43815
imp 46951 89
imp 4192 46952
imp 46953 89
imp 46954 89
all 46955
imp 46956 89
imp 46950 46957
spec 1551 127 5557
spec 46958 5 46959
mp 46936 46960 5557
= 44275 1
mp 46920 5557 5557
intro 46963
intro 46964
mp 46922 5557 46965
intro 46966
dne 46967
subst 2869 17 271 46968 7168
= 44275 43815
imp 4192 3095
imp 702 46971
imp 5280 119
imp 1959 46973
all 46974
spec 46975 5 5557
spec 46972 1 46976
= 127 268
imp 46978 89
imp 738 46979
mp 738 5557 5557
intro 46981
intro 46982
mp 46980 5557 46983
intro 46984
dne 46985
mp 738 46977 46986
mp 46922 5557 27121
intro 46988
dne 46989
mp 4103 46987 46990
refl 268
law 46992
subst 46970 5 1 46991 46993
subst 46962 271 17 46969 46994
mp 46978 5557 5557
intro 46996
intro 46997
mp 46980 5557 46998
intro 46999
dne 47000
subst 9374 268 17 46995 47001
mp 25375 5557 47002
intro 47003
gen 47004
mp 46925 46961 47005
intro 47006
dne 47007
mp 37 5557 47008
intro 47009
gen 47010
mp 46908 46919 47011
intro 47012
dne 47013
intro 47014
intro 47015
gen 47016
gen 47017
intro 47018
gen 47019
mp 46892 46902 47020
mp 1581 46875 47021
intro 47022
imp 46908 89
= 127 271
imp 47025 89
imp 4103 47026
imp 47027 89
imp 47028 89
all 47029
imp 47030 89
s 44275
= 7 47032
imp 47033 89
all 47034
imp 47035 89
* 1 47032
+ 47037 5
= 127 47038
imp 47039 89
all 47040
imp 47041 89
imp 47042 89
imp 47036 47043
imp 47044 89
imp 47045 89
all 47046
imp 40447 89
all 47048
imp 47049 89
all 47050
spec 478 5 5557
spec 47051 1 47052
spec 476 127 47053
= 142 43815
imp 47055 89
imp 4192 47056
imp 47057 89
imp 47058 89
all 47059
imp 47060 89
spec 47059 1 5557
= 142 387
imp 47063 89
all 47064
imp 47065 89
imp 47066 89
imp 385 47067
imp 47068 89
= 399 322
imp 47070 89
all 47071
imp 47072 89
imp 47073 89
imp 320 47074
imp 47075 89
= 399 662
imp 47077 89
all 47078
imp 47079 89
imp 47080 89
imp 661 47081
imp 47082 89
imp 47076 47083
imp 742 47084
all 47085
all 47086
= 184 747
imp 47088 89
all 47089
imp 47090 89
+ 752 17
= 142 47092
imp 47093 89
all 47094
imp 47095 89
imp 47096 89
imp 47091 47097
imp 47098 89
imp 47099 89
imp 47087 47100
imp 47101 89
imp 47102 89
imp 47069 47103
imp 47104 89
imp 47105 89
all 47106
imp 47107 89
spec 4101 17 5557
= 379 39796
imp 47110 89
all 47111
imp 47112 89
+ 40513 51
= 127 47114
imp 47115 89
all 47116
imp 47117 89
imp 47118 89
imp 47113 47119
imp 47120 89
* 403 142
s 47122
= 657 47123
imp 47124 89
all 47125
imp 47126 89
* 1 47123
+ 47128 655
= 262 47129
imp 47130 89
all 47131
imp 47132 89
imp 47133 89
imp 47127 47134
imp 47135 89
imp 1157 47136
imp 536 47137
all 47138
all 47139
imp 47140 47046
imp 47141 89
imp 47142 89
imp 47121 47143
imp 47144 89
spec 47106 5 5557
mp 47121 5557 5557
= 7 906
imp 47148 89
all 47149
imp 47150 89
* 1 906
+ 47152 5
= 399 47153
imp 47154 89
all 47155
imp 47156 89
imp 47157 89
imp 47151 47158
imp 47159 89
* 16519 262
s 47161
= 16514 47162
imp 47163 89
all 47164
imp 47165 89
* 1 47162
+ 47167 3639
= 399 47168
imp 47169 89
all 47170
imp 47171 89
imp 47172 89
imp 47166 47173
imp 47174 89
imp 47160 47175
imp 42188 47176
* 403 399
s 47178
= 657 47179
imp 47180 89
all 47181
imp 47182 89
* 1 47179
+ 47184 655
= 485 47185
imp 47186 89
all 47187
imp 47188 89
imp 47189 89
imp 47183 47190
imp 47191 89
imp 1033 47192
imp 18033 47193
all 47194
spec 47195 5 5557
spec 47177 1 47196
= 3306 711
imp 47198 89
all 47199
imp 47200 89
imp 24593 18560
imp 22225 47202
spec 41468 399 41469
spec 47203 480 47204
mp 536 47205 5557
spec 117 399 5557
mp 47201 47206 47207
mp 5096 47197 47208
mp 1157 47209 5557
intro 47210
intro 47211
gen 47212
gen 47213
mp 47140 5557 47214
mp 47045 47215 5557
intro 47216
mp 47142 47147 47217
intro 47218
mp 47145 47146 47219
intro 47220
mp 47108 47109 47221
intro 47222
mp 4103 5557 47223
+ 558 1
* 1782 17
s 47226
= 47225 47227
imp 47228 89
all 47229
imp 47230 89
* 1 47227
+ 47232 557
= 127 47233
imp 47234 89
all 47235
imp 47236 89
imp 47237 89
imp 47231 47238
imp 47239 89
= 261 47227
imp 47241 89
all 47242
imp 47243 89
+ 47232 142
= 127 47245
imp 47246 89
all 47247
imp 47248 89
imp 47249 89
imp 47244 47250
imp 47251 89
* 8614 127
s 47253
= 674 47254
imp 47255 89
all 47256
imp 47257 89
* 1 47254
+ 47259 262
= 142 47260
imp 47261 89
all 47262
imp 47263 89
imp 47264 89
imp 47258 47265
imp 47266 89
= 7 47254
imp 47268 89
all 47269
imp 47270 89
+ 47259 5
= 142 47272
imp 47273 89
all 47274
imp 47275 89
imp 47276 89
imp 47271 47277
imp 47278 89
imp 47279 9374
imp 47267 47280
* 8706 142
s 47282
= 184 47283
imp 47284 89
all 47285
imp 47286 89
* 1 47283
+ 47288 17
= 262 47289
imp 47290 89
all 47291
imp 47292 89
imp 47293 89
imp 47287 47294
imp 47295 89
= 7 47283
imp 47297 89
all 47298
imp 47299 89
+ 47288 5
= 262 47301
imp 47302 89
all 47303
imp 47304 89
imp 47305 89
imp 47300 47306
imp 47307 89
imp 47308 119
imp 47296 47309
all 47310
= 184 906
imp 47312 89
all 47313
imp 47314 89
+ 47152 17
= 399 47316
imp 47317 89
all 47318
imp 47319 89
imp 47320 89
imp 47315 47321
imp 47322 89
imp 47160 119
imp 47323 47324
all 47325
all 47326
= 485 351
imp 47328 89
all 47329
imp 47330 89
imp 47331 89
imp 349 47332
imp 47333 89
= 485 363
imp 47335 89
all 47336
imp 47337 89
imp 47338 89
imp 362 47339
imp 47340 89
imp 47341 119
imp 47334 47342
all 47343
all 47344
all 47345
spec 376 17 5557
spec 47346 5 47347
spec 47327 260 47348
spec 47311 127 47349
spec 47281 271 47350
mp 47252 47351 5557
s 44278
= 7 47353
imp 47354 89
all 47355
imp 47356 89
* 1 47353
+ 47358 5
= 142 47359
imp 47360 89
all 47361
imp 47362 89
imp 47363 89
imp 47357 47364
imp 47365 89
+ 747 1
= 47367 47254
imp 47368 89
all 47369
imp 47370 89
+ 47259 746
= 142 47372
imp 47373 89
all 47374
imp 47375 89
imp 47376 89
imp 47371 47377
imp 47378 89
imp 47366 47379
imp 25485 47380
imp 5096 47137
all 47382
spec 47383 142 5557
spec 47381 1 47384
mp 25481 47385 25498
mp 47045 47386 5557
mp 47240 47352 47387
mp 47025 47224 47388
intro 47389
mp 47028 47062 47390
intro 47391
mp 47061 5557 47392
intro 47393
gen 47394
mp 47047 47054 47395
intro 47396
dne 47397
intro 47398
mp 520 5557 5557
intro 47400
intro 47401
mp 1517 5557 47402
intro 47403
dne 47404
mp 520 47399 47405
intro 47406
mp 1184 5557 5557
intro 47408
intro 47409
mp 1517 5557 47410
intro 47411
dne 47412
mp 1184 47407 47413
intro 47414
mp 1518 5557 5557
intro 47416
intro 47417
mp 1520 5557 47418
intro 47419
dne 47420
mp 1518 47415 47421
intro 47422
mp 1520 5557 41113
intro 47424
dne 47425
mp 394 47423 47426
intro 47427
mp 1521 47428 5557
mp 47031 5557 47429
intro 47430
gen 47431
mp 1523 5557 47432
intro 47433
dne 47434
mp 47024 5557 47435
intro 47436
gen 47437
mp 1526 5557 47438
intro 47439
dne 47440
intro 47441
gen 47442
gen 47443
mp 1552 47023 47444
intro 47445
= 5 51
= 261 39796
imp 47448 89
all 47449
imp 47450 89
+ 40513 142
= 127 47452
imp 47453 89
all 47454
imp 47455 89
imp 47456 89
imp 47451 47457
imp 47458 89
imp 40521 13803
imp 47459 47460
= 184 39845
imp 47462 89
all 47463
imp 47464 89
+ 40481 17
= 142 47466
imp 47467 89
all 47468
imp 47469 89
imp 47470 89
imp 47465 47471
imp 47472 89
= 7 39845
imp 47474 89
all 47475
imp 47476 89
+ 40481 5
= 142 47478
imp 47479 89
all 47480
imp 47481 89
imp 47482 89
imp 47477 47483
imp 47484 89
imp 47485 119
imp 47473 47486
all 47487
= 399 351
imp 47489 89
all 47490
imp 47491 89
imp 47492 89
imp 349 47493
imp 47494 89
= 399 363
imp 47496 89
all 47497
imp 47498 89
imp 47499 89
imp 362 47500
imp 47501 89
imp 47502 119
imp 47495 47503
all 47504
all 47505
all 47506
spec 376 5 5557
spec 47507 1 47508
spec 374 0 47509
spec 47488 17 47510
spec 47461 51 47511
mp 435 47512 5557
mp 394 47513 5557
intro 47514
mp 435 5557 5557
intro 47516
intro 47517
mp 1504 5557 47518
intro 47519
dne 47520
mp 435 47515 47521
intro 47522
mp 808 5557 5557
intro 47524
intro 47525
mp 1504 5557 47526
intro 47527
dne 47528
mp 808 47523 47529
intro 47530
mp 1505 5557 5557
intro 47532
intro 47533
mp 1507 5557 47534
intro 47535
dne 47536
mp 1505 47531 47537
intro 47538
mp 1507 5557 41113
intro 47540
dne 47541
mp 394 47539 47542
intro 47543
mp 1508 47544 5557
mp 28936 5557 47545
intro 47546
gen 47547
mp 1510 5557 47548
intro 47549
dne 47550
mp 47447 5557 47551
intro 47552
gen 47553
mp 1513 5557 47554
intro 47555
dne 47556
intro 47557
gen 47558
mp 1516 47446 47559
intro 47560
mp 201 5557 18860
intro 47562
dne 47563
intro 47564
gen 47565
gen 47566
mp 1503 47561 47567
intro 47568
imp 398 1417
= 1419 262
imp 702 1477
imp 47572 89
imp 47573 89
imp 47571 47574
imp 47575 89
imp 47576 89
all 47577
imp 47578 89
imp 47579 89
all 47580
imp 47581 89
imp 47582 89
all 47583
imp 47584 89
imp 47585 89
all 47586
imp 47587 89
imp 41459 47588
imp 47589 89
imp 47570 47590
imp 47591 89
* 55 51
= 47593 1
= 9301 5
+ 0 17
= 47596 17
= 47593 5
imp 41463 1417
= 1419 399
imp 1256 1477
imp 47601 89
imp 47602 89
imp 47600 47603
imp 47604 89
imp 47605 89
all 47606
imp 47607 89
imp 47608 89
all 47609
imp 47610 89
imp 47611 89
all 47612
imp 47613 89
imp 47614 89
all 47615
imp 47616 89
imp 34199 47617
imp 47618 89
imp 47599 47619
imp 47620 89
imp 47598 47621
imp 1541 47622
imp 820 47623
imp 1576 47624
imp 47597 47625
= 1419 127
= 261 0
imp 47628 89
all 47629
imp 47630 89
imp 47631 1417
= 1419 485
imp 1935 1477
imp 47634 89
imp 47635 89
imp 47633 47636
imp 47637 89
imp 47638 89
all 47639
imp 47640 89
imp 47641 89
all 47642
imp 47643 89
imp 47644 89
all 47645
imp 47646 89
imp 47647 89
all 47648
imp 47649 89
imp 13929 47650
imp 47651 89
imp 47632 47652
imp 47653 89
imp 1470 47654
imp 772 47655
imp 1468 47656
imp 43163 47657
imp 47627 47658
all 47659
= 36423 142
= 674 0
imp 47662 89
all 47663
imp 47664 89
imp 47665 1417
= 1419 537
imp 1642 1477
imp 47668 89
imp 47669 89
imp 47667 47670
imp 47671 89
imp 47672 89
all 47673
imp 47674 89
imp 47675 89
all 47676
imp 47677 89
imp 47678 89
all 47679
imp 47680 89
imp 47681 89
all 47682
imp 47683 89
imp 14142 47684
imp 47685 89
imp 47666 47686
imp 47687 89
imp 1470 47688
imp 4103 47689
imp 1468 47690
imp 1444 47691
imp 47661 47692
all 47693
all 47694
= 5559 0
imp 47696 89
all 47697
imp 47698 89
imp 47699 1417
= 1419 703
imp 6532 1477
imp 47702 89
imp 47703 89
imp 47701 47704
imp 47705 89
imp 47706 89
all 47707
imp 47708 89
imp 47709 89
all 47710
imp 47711 89
imp 47712 89
all 47713
imp 47714 89
imp 47715 89
all 47716
imp 47717 89
imp 24634 47718
imp 47719 89
imp 47700 47720
imp 47721 89
imp 1470 47722
imp 772 47723
imp 1468 47724
imp 702 47725
imp 47571 47726
all 47727
all 47728
all 47729
= 1283 0
imp 47731 89
all 47732
imp 47733 89
imp 47734 1288
= 1419 650
imp 1468 1376
imp 47737 89
imp 47738 89
imp 1333 47739
imp 47740 89
imp 47741 89
imp 47736 47742
imp 47743 89
imp 47744 89
all 47745
imp 47746 89
imp 47747 89
all 47748
imp 47749 89
imp 47750 89
all 47751
imp 47752 89
imp 47753 89
all 47754
imp 47755 89
imp 32869 47756
imp 47757 89
imp 47735 47758
imp 47759 89
imp 1282 47760
imp 772 47761
imp 1468 47762
imp 1256 47763
imp 47600 47764
all 47765
all 47766
all 47767
all 47768
spec 43345 0 43346
spec 47769 51 47770
spec 47730 5 47771
spec 47695 1 47772
spec 47660 51 47773
spec 47626 1 47774
spec 3 5 5557
mp 47595 47775 47776
mp 1181 47777 5557
mp 820 47778 5557
mp 1181 47779 5557
* 380 51
= 47781 1
= 47781 52
refl 47593
law 47784
subst 47783 55 1 23809 47785
subst 47782 52 1 28930 47786
mp 47594 47780 47787
mp 47592 5557 47788
intro 47789
gen 47790
mp 1216 43115 47791
intro 47792
dne 47793
gen 47794
mp 1499 47569 47795
intro 47796
spec 196 399 5557
= 6578 5
imp 47799 89
all 47800
imp 47801 89
imp 13855 47802
imp 6582 47803
= 5231 17
imp 47805 89
all 47806
imp 47807 89
= 5231 5
imp 47809 89
all 47810
imp 47811 89
imp 123 47812
imp 47808 47813
all 47814
spec 140 480 5557
spec 47815 262 47816
spec 47804 399 47817
mp 1287 47818 5557
mp 1294 47819 46610
mp 43269 47798 47820
intro 47821
dne 47822
intro 47823
mp 1289 5557 47824
imp 5280 3822
imp 47826 89
imp 47827 89
imp 3819 47828
imp 47829 89
imp 47830 89
imp 6532 47831
imp 47832 89
imp 47833 89
imp 31499 47834
imp 47835 89
imp 47836 89
all 47837
imp 47838 89
imp 47839 89
all 47840
imp 47841 89
imp 47842 89
all 47843
imp 47844 89
spec 1394 127 5557
imp 31492 89
imp 4192 47847
imp 47848 89
imp 47849 89
imp 1677 47850
imp 47851 89
imp 47852 89
imp 31491 47853
imp 47854 89
imp 47855 89
imp 31467 47856
imp 47857 89
imp 47858 89
all 47859
imp 47860 89
imp 47861 89
all 47862
imp 47863 89
spec 47843 17 5557
imp 31461 89
imp 4103 47866
imp 47867 89
imp 47868 89
imp 1256 47869
imp 47870 89
imp 47871 89
imp 31459 47872
imp 47873 89
imp 47874 89
imp 31435 47875
imp 47876 89
imp 47877 89
all 47878
imp 47879 89
spec 47862 5 5557
spec 47878 1 5557
mp 1220 5557 5557
mp 1256 5557 5557
mp 1280 5557 5557
mp 1282 46781 5557
intro 47886
mp 1756 47885 47887
intro 47888
mp 1873 47884 47889
intro 47890
mp 1876 47883 47891
intro 47892
mp 1879 47882 47893
intro 47894
mp 47880 47881 47895
intro 47896
mp 47864 47865 47897
intro 47898
mp 47845 47846 47899
intro 47900
intro 47901
mp 1397 47825 47902
intro 47903
intro 47904
intro 47905
intro 47906
intro 47907
intro 47908
gen 47909
gen 47910
gen 47911
gen 47912
gen 47913
gen 47914
gen 47915
mp 1412 47797 47916
intro 47917
imp 1527 89
all 47919
imp 47920 89
imp 1217 47921
all 47922
imp 1514 89
all 47924
imp 47925 89
ind 1217
spec 47924 51 5557
mp 820 47928 5557
intro 47929
mp 47926 47927 47930
imp 43669 89
all 47932
imp 47933 89
spec 47932 58 5557
s 8601
+ 47936 1
= 47937 5101
imp 47938 89
all 47939
imp 47940 89
+ 5106 8601
= 17 47942
imp 47943 89
all 47944
imp 47945 89
imp 47946 89
imp 47941 47947
imp 47948 89
imp 47949 89
imp 43658 47950
imp 47951 89
imp 47952 89
imp 394 47953
imp 47954 89
imp 47955 89
all 47956
imp 47957 89
imp 47958 89
all 47959
imp 47960 89
imp 1541 47961
spec 1213 5 5557
spec 47962 1 47963
mp 1181 47964 5557
mp 1211 47935 47965
intro 47966
mp 47934 5557 47967
intro 47968
gen 47969
mp 1216 5557 47970
intro 47971
dne 47972
intro 47973
gen 47974
mp 47923 47931 47975
mp 1218 47918 47976
intro 47977
* 263 142
s 47979
+ 47980 1
= 47981 5101
imp 47982 89
all 47983
imp 47984 89
+ 5106 47979
= 17 47986
imp 47987 89
all 47988
imp 47989 89
imp 47990 89
imp 47985 47991
imp 47992 89
imp 47993 89
imp 43658 47994
imp 47995 89
imp 47996 89
imp 394 47997
imp 47998 89
imp 47999 89
all 48000
imp 48001 89
imp 48002 89
all 48003
imp 48004 89
* 480 262
s 48006
+ 48007 1
= 48008 17978
imp 48009 89
all 48010
imp 48011 89
+ 17983 48006
= 17 48013
imp 48014 89
all 48015
imp 48016 89
imp 48017 89
imp 48012 48018
imp 48019 89
imp 48020 89
imp 20408 48021
imp 48022 89
imp 48023 89
imp 394 48024
imp 48025 89
imp 48026 89
all 48027
imp 48028 89
imp 48029 89
all 48030
imp 48031 89
imp 48020 40332
imp 48033 89
imp 48034 89
all 48035
imp 48036 89
imp 48037 89
all 48038
* 283 17
spec 40352 48040 40377
* 711 399
s 48042
+ 48043 1
= 48044 18038
imp 48045 89
all 48046
imp 48047 89
+ 18043 48042
= 17 48049
imp 48050 89
all 48051
imp 48052 89
imp 48053 89
imp 48048 48054
imp 48055 89
imp 48056 89
imp 46939 48057
imp 48058 89
imp 48059 89
imp 394 48060
imp 48061 89
imp 48062 89
all 48063
imp 48064 89
imp 48065 89
all 48066
imp 48067 89
* 675 485
s 48069
+ 48070 1
= 48071 4256
imp 48072 89
all 48073
imp 48074 89
+ 4261 48069
= 17 48076
imp 48077 89
all 48078
imp 48079 89
imp 48080 89
imp 48075 48081
imp 48082 89
imp 48083 89
imp 4253 48084
imp 48085 89
imp 48086 89
imp 394 48087
imp 48088 89
imp 48089 89
all 48090
imp 48091 89
imp 48092 89
all 48093
imp 48094 89
= 262 662
imp 48096 89
all 48097
imp 48098 89
imp 48099 89
imp 661 48100
imp 48101 89
imp 40447 48102
imp 18033 48103
all 48104
all 48105
= 127 48049
imp 48107 89
all 48108
imp 48109 89
imp 48110 89
imp 48048 48111
imp 48112 89
imp 48113 89
imp 48106 48114
imp 48115 89
imp 48116 89
imp 40440 48117
imp 48118 89
imp 48119 89
all 48120
imp 48121 89
spec 48093 5 5557
spec 48120 1 5557
= 657 40533
imp 48125 89
all 48126
imp 48127 89
+ 40538 655
= 399 48129
imp 48130 89
all 48131
imp 48132 89
imp 48133 89
imp 48128 48134
imp 48135 89
spec 40586 58 40590
mp 40550 48137 40599
= 16514 40556
imp 48139 89
all 48140
imp 48141 89
+ 40561 3639
= 485 48143
imp 48144 89
all 48145
imp 48146 89
imp 48147 89
imp 48142 48148
imp 48149 89
imp 40615 48150
imp 34750 48151
= 657 40631
imp 48153 89
all 48154
imp 48155 89
+ 40636 655
= 537 48157
imp 48158 89
all 48159
imp 48160 89
imp 48161 89
imp 48156 48162
imp 48163 89
imp 1110 48164
imp 654 48165
all 48166
spec 48167 5 5557
spec 48152 1 48168
mp 742 48169 5557
mp 40327 48170 40805
mp 48136 48138 48171
intro 48172
mp 742 48173 40816
mp 669 5557 48174
intro 48175
* 6 17
s 48177
+ 48178 1
= 48179 40824
imp 48180 89
all 48181
imp 48182 89
+ 40829 48177
= 262 48184
imp 48185 89
all 48186
imp 48187 89
imp 48188 89
imp 48183 48189
imp 48190 89
+ 1231 1
= 48192 40840
imp 48193 89
all 48194
imp 48195 89
+ 40845 1230
= 262 48197
imp 48198 89
all 48199
imp 48200 89
imp 48201 89
imp 48196 48202
imp 48203 89
subst 48204 399 1 41035 5557
subst 48191 485 5 40838 48205
mp 669 5557 48206
intro 48207
mp 40531 48176 48208
intro 48209
dne 48210
intro 48211
intro 48212
gen 48213
gen 48214
mp 20408 5557 48215
mp 48020 48216 5557
intro 48217
mp 48023 40529 48218
intro 48219
mp 48026 48124 48220
intro 48221
mp 48122 48123 48222
intro 48223
intro 48224
mp 48033 5557 41059
intro 48226
dne 48227
mp 40331 48225 48228
intro 48229
mp 48020 5557 5557
intro 48231
intro 48232
mp 48033 5557 48233
intro 48234
dne 48235
mp 48020 48230 48236
intro 48237
mp 48034 48238 5557
mp 48095 5557 48239
intro 48240
gen 48241
mp 48036 5557 48242
intro 48243
dne 48244
mp 48068 5557 48245
intro 48246
gen 48247
mp 48039 48041 48248
intro 48249
dne 48250
intro 48251
mp 1171 5557 41089
intro 48253
dne 48254
mp 628 48252 48255
intro 48256
mp 1170 5557 5557
intro 48258
intro 48259
mp 1171 5557 48260
intro 48261
dne 48262
mp 1170 48257 48263
intro 48264
mp 1172 5557 5557
intro 48266
intro 48267
mp 1174 5557 48268
intro 48269
dne 48270
mp 1172 48265 48271
intro 48272
mp 1174 5557 41113
intro 48274
dne 48275
mp 394 48273 48276
intro 48277
mp 1175 48278 5557
mp 48032 5557 48279
intro 48280
gen 48281
mp 1177 5557 48282
intro 48283
dne 48284
mp 48005 5557 48285
intro 48286
gen 48287
mp 1180 5557 48288
intro 48289
dne 48290
intro 48291
gen 48292
gen 48293
mp 1214 47978 48294
intro 48295
s 23143
= 7 48297
imp 48298 89
all 48299
imp 48300 89
* 1 48297
+ 48302 5
= 537 48303
imp 48304 89
all 48305
imp 48306 89
imp 48307 89
imp 48301 48308
imp 48309 89
imp 48310 89
all 48311
imp 1142 89
all 48313
imp 48314 89
= 650 322
imp 48316 89
all 48317
imp 48318 89
imp 48319 89
imp 320 48320
imp 48321 89
imp 48322 89
all 48323
imp 48324 89
all 48325
spec 478 399 5557
spec 48326 262 48327
spec 48315 5 48328
= 184 48297
imp 48330 89
all 48331
imp 48332 89
+ 48302 17
= 537 48334
imp 48335 89
all 48336
imp 48337 89
imp 48338 89
imp 48333 48339
imp 48340 89
* 260 537
s 48342
= 7 48343
imp 48344 89
all 48345
imp 48346 89
* 1 48343
+ 48348 5
= 703 48349
imp 48350 89
all 48351
imp 48352 89
imp 48353 89
imp 48347 48354
imp 48355 89
* 260 399
s 48357
= 184 48358
imp 48359 89
all 48360
imp 48361 89
* 1 48358
+ 48363 17
= 485 48364
imp 48365 89
all 48366
imp 48367 89
imp 48368 89
imp 48362 48369
imp 48370 89
= 7 48358
imp 48372 89
all 48373
imp 48374 89
+ 48363 5
= 485 48376
imp 48377 89
all 48378
imp 48379 89
imp 48380 89
imp 48375 48381
imp 48382 89
imp 48383 119
imp 48371 48384
* 263 485
s 48386
= 184 48387
imp 48388 89
all 48389
imp 48390 89
* 1 48387
+ 48392 17
= 537 48393
imp 48394 89
all 48395
imp 48396 89
imp 48397 89
imp 48391 48398
imp 48399 89
= 7 48387
imp 48401 89
all 48402
imp 48403 89
+ 48392 5
= 537 48405
imp 48406 89
all 48407
imp 48408 89
imp 48409 89
imp 48404 48410
imp 48411 89
imp 48412 119
imp 48400 48413
all 48414
* 283 537
s 48416
= 184 48417
imp 48418 89
all 48419
imp 48420 89
* 1 48417
+ 48422 17
= 703 48423
imp 48424 89
all 48425
imp 48426 89
imp 48427 89
imp 48421 48428
imp 48429 89
= 7 48417
imp 48431 89
all 48432
imp 48433 89
+ 48422 5
= 703 48435
imp 48436 89
all 48437
imp 48438 89
imp 48439 89
imp 48434 48440
imp 48441 89
imp 48442 119
imp 48430 48443
all 48444
all 48445
= 650 351
imp 48447 89
all 48448
imp 48449 89
imp 48450 89
imp 349 48451
imp 48452 89
= 650 363
imp 48454 89
all 48455
imp 48456 89
imp 48457 89
imp 362 48458
imp 48459 89
imp 48460 119
imp 48453 48461
all 48462
all 48463
all 48464
spec 376 262 5557
spec 48465 142 48466
spec 48446 17 48467
spec 48415 1 48468
spec 48385 5 48469
imp 48356 48383
imp 1716 48471
imp 611 40673
all 48473
spec 48474 17 5557
spec 48472 1 48475
mp 2050 48476 5557
mp 48310 48477 5557
mp 47160 48470 48478
mp 47323 48479 5557
subst 48356 1 5 48480 5557
mp 48341 5557 48481
intro 48482
gen 48483
mp 48312 48329 48484
intro 48485
dne 48486
intro 48487
intro 48488
intro 48489
gen 48490
gen 48491
gen 48492
gen 48493
gen 48494
gen 48495
gen 48496
mp 1167 48296 48497
intro 48498
imp 890 851
imp 250 48500
all 48501
+ 262 17
+ 48503 1
= 48504 5
imp 48505 89
all 48506
imp 48507 89
imp 48508 89
imp 48502 48509
imp 48510 89
imp 48511 89
imp 250 48512
imp 48513 89
imp 48514 89
all 48515
+ 1910 1
= 48517 5
imp 48518 89
all 48519
imp 48520 89
imp 48521 89
imp 854 48522
imp 48523 89
imp 48524 89
imp 250 48525
imp 48526 89
imp 48527 89
all 48528
imp 48529 89
spec 864 128 5557
spec 48530 5 48531
imp 1142 329
imp 536 48533
all 48534
all 48535
imp 48536 89
imp 1564 48537
imp 48538 89
imp 48539 89
all 48540
imp 48541 89
imp 48542 89
all 48543
imp 48544 89
imp 1110 1081
imp 611 48546
all 48547
all 48548
imp 48549 89
all 48550
imp 29118 851
imp 250 48552
all 48553
imp 1142 1081
imp 536 48555
all 48556
all 48557
imp 48558 89
all 48559
imp 48560 89
imp 7116 48561
imp 48554 48562
imp 250 48563
imp 40672 1081
imp 1018 48565
all 48566
all 48567
imp 48568 89
all 48569
imp 48570 89
imp 13855 48571
imp 854 48572
imp 250 48573
all 48574
= 1221 1026
imp 48576 89
all 48577
imp 48578 89
imp 48579 89
imp 1024 48580
imp 48581 89
imp 48582 1081
imp 1018 48583
all 48584
all 48585
imp 48586 89
all 48587
imp 48588 89
imp 24593 48589
imp 854 48590
imp 250 48591
all 48592
all 48593
spec 1094 142 5557
spec 48594 127 48595
spec 48575 17 48596
spec 48564 1 48597
mp 250 48598 5557
mp 48502 48599 5557
= 2618 48503
imp 48601 89
all 48602
imp 48603 89
= 1290 1910
imp 48605 89
all 48606
imp 48607 89
imp 48521 7116
imp 48608 48609
spec 13858 18995 13859
spec 48610 1 48611
= 18995 18995
spec 48602 5 5557
refl 18995
law 48615
mp 48613 48614 48616
intro 48617
mp 48604 48612 48618
mp 48508 48619 5557
mp 9344 48600 48620
imp 40672 329
imp 742 48622
all 48623
all 48624
imp 48625 89
imp 4617 48626
imp 48627 89
imp 48628 89
all 48629
imp 48630 89
imp 48631 89
all 48632
imp 48633 89
= 261 47936
imp 48635 89
all 48636
imp 48637 89
* 1 47936
+ 48639 142
= 5 48640
imp 48641 89
all 48642
imp 48643 89
imp 48644 89
imp 48638 48645
imp 48646 89
= 142 40320
imp 48648 89
all 48649
imp 48650 89
imp 48651 89
imp 40318 48652
imp 48653 89
= 127 40320
imp 48655 89
all 48656
imp 48657 89
imp 48658 89
imp 40318 48659
imp 48660 89
imp 48654 48661
imp 536 48662
all 48663
all 48664
imp 48665 89
imp 48647 48666
imp 48667 89
imp 48668 89
all 48669
imp 29118 938
imp 250 48671
all 48672
imp 34916 1004
imp 250 48674
all 48675
s 8602
= 184 48677
imp 48678 89
all 48679
imp 48680 89
* 1 48677
+ 48682 17
= 5 48683
imp 48684 89
all 48685
imp 48686 89
imp 48687 89
imp 48681 48688
imp 48689 89
= 262 1026
imp 48691 89
all 48692
imp 48693 89
imp 48694 89
imp 1024 48695
imp 48696 89
imp 48697 1040
imp 742 48698
all 48699
all 48700
imp 48701 89
imp 48690 48702
imp 48703 89
imp 48704 89
all 48705
imp 48706 89
imp 847 48707
imp 48676 48708
imp 1000 48709
imp 847 894
imp 250 48711
all 48712
= 5 47316
imp 48714 89
all 48715
imp 48716 89
imp 48717 89
imp 47315 48718
imp 48719 89
= 399 1103
imp 48721 89
all 48722
imp 48723 89
imp 48724 89
imp 1101 48725
imp 48726 89
= 127 1103
imp 48728 89
all 48729
imp 48730 89
imp 48731 89
imp 1101 48732
imp 48733 89
imp 48727 48734
imp 1018 48735
all 48736
all 48737
imp 48738 89
imp 48720 48739
imp 48740 89
imp 48741 89
all 48742
imp 48743 89
imp 890 48744
imp 48713 48745
imp 886 48746
all 48747
spec 1056 1 5557
spec 1055 5 48749
spec 48748 127 48750
spec 48710 17 48751
mp 599 48752 5557
mp 48673 48753 5557
= 48517 17
imp 48755 89
all 48756
imp 48757 89
= 128 1910
imp 48759 89
all 48760
imp 48761 89
= 143 30362
imp 48763 89
all 48764
imp 48765 89
+ 30362 1
= 48767 5
imp 48768 89
all 48769
imp 48770 89
imp 48771 1066
imp 48766 48772
spec 29063 48503 29064
spec 48773 5 48774
= 14528 48503
spec 48760 262 5557
spec 9412 262 9413
mp 48776 48777 48778
intro 48779
mp 48762 48775 48780
mp 48758 48781 5557
mp 132 48754 48782
imp 40695 329
imp 707 48784
all 48785
all 48786
imp 48787 89
imp 24131 48788
imp 48789 89
imp 48790 89
all 48791
imp 48792 89
imp 48793 89
all 48794
imp 48795 89
spec 48794 1 5557
imp 1142 48661
imp 536 48798
all 48799
all 48800
imp 48801 89
imp 48647 48802
imp 48803 89
spec 48629 17 5557
mp 48647 5557 5557
= 262 40608
imp 48807 89
all 48808
imp 48809 89
imp 48810 89
imp 40606 48811
imp 48812 89
= 142 40608
imp 48814 89
all 48815
imp 48816 89
imp 48817 89
imp 40606 48818
imp 48819 89
imp 48813 48820
imp 22225 48821
= 262 1103
imp 48823 89
all 48824
imp 48825 89
imp 48826 89
imp 1101 48827
imp 48828 89
imp 48727 48829
imp 707 48830
all 48831
spec 48832 5 5557
spec 48822 1 48833
mp 536 48834 5557
* 283 703
s 48836
= 7 48837
imp 48838 89
all 48839
imp 48840 89
* 1 48837
+ 48842 5
= 650 48843
imp 48844 89
all 48845
imp 48846 89
imp 48847 89
imp 48841 48848
imp 48849 89
imp 48850 48813
imp 22225 48851
imp 40695 48727
imp 707 48853
all 48854
spec 48855 5 5557
spec 48852 1 48856
mp 536 48857 5557
mp 1142 48858 5557
mp 48654 48835 48859
intro 48860
intro 48861
gen 48862
gen 48863
mp 48801 48806 48864
intro 48865
mp 48804 48805 48866
intro 48867
mp 48631 48797 48868
intro 48869
intro 48870
mp 48665 5557 5557
intro 48872
intro 48873
mp 48667 5557 48874
intro 48875
dne 48876
mp 48665 48871 48877
intro 48878
intro 48806
intro 48880
mp 48667 5557 48881
intro 48882
dne 48883
mp 48647 48879 48884
intro 48885
mp 48668 48886 5557
mp 48796 5557 48887
intro 48888
gen 48889
mp 48670 48783 48890
intro 48891
dne 48892
mp 48634 5557 48893
intro 48894
gen 48895
mp 48551 48621 48896
intro 48897
dne 48898
intro 48899
mp 48508 5557 5557
intro 48901
intro 48902
mp 48510 5557 48903
intro 48904
dne 48905
mp 48508 48900 48906
intro 48907
mp 48502 5557 5557
intro 48909
intro 48910
mp 48510 5557 48911
intro 48912
dne 48913
mp 48502 48908 48914
intro 48915
mp 48511 5557 5557
intro 48917
intro 48918
mp 48513 5557 48919
intro 48920
dne 48921
mp 48511 48916 48922
intro 48923
mp 250 5557 5557
intro 48925
intro 48926
mp 48513 5557 48927
intro 48928
dne 48929
mp 250 48924 48930
intro 48931
mp 48514 48932 5557
mp 48545 5557 48933
intro 48934
gen 48935
mp 48516 48532 48936
intro 48937
dne 48938
gen 48939
gen 48940
gen 48941
gen 48942
mp 1127 48499 48943
intro 48944
imp 1110 48661
imp 3137 48946
all 48947
all 48948
imp 48949 89
all 48950
imp 48951 89
imp 847 48952
all 48953
spec 48953 5 5557
mp 34075 48955 34093
intro 48956
= 184 260
imp 48958 89
all 48959
imp 48960 89
imp 48961 48946
all 48962
all 48963
imp 48964 89
all 48965
imp 48966 89
imp 945 48967
imp 48953 48968
all 48969
imp 398 1082
all 48971
all 48972
imp 48973 89
all 48974
imp 48975 89
imp 41459 48976
ind 48953
= 0 322
imp 48979 89
all 48980
imp 48981 89
imp 48982 89
imp 320 48983
imp 48984 89
imp 40327 48985
imp 398 48986
all 48987
all 48988
spec 48974 0 5557
mp 48989 48990 41481
intro 48991
intro 48992
mp 48977 48978 48993
mp 847 5557 5557
= 184 263
imp 48996 89
all 48997
imp 48998 89
imp 1142 1040
imp 48999 49000
all 49001
all 49002
imp 49003 89
all 49004
imp 49005 89
imp 40615 89
all 49007
imp 1110 89
all 49009
imp 49010 89
= 703 322
imp 49012 89
all 49013
imp 49014 89
imp 49015 89
imp 320 49016
imp 49017 89
imp 49018 89
all 49019
imp 49020 89
all 49021
spec 478 262 5557
spec 49022 142 49023
spec 49011 5 49024
imp 40672 48734
imp 484 49026
all 49027
all 49028
imp 49029 89
all 49030
imp 49031 89
* 260 262
s 49033
= 184 49034
imp 49035 89
all 49036
imp 49037 89
* 1 49034
+ 49039 17
= 5 49040
imp 49041 89
all 49042
imp 49043 89
imp 49044 89
imp 49038 49045
imp 49046 89
imp 48829 48734
imp 611 49048
all 49049
all 49050
imp 49051 89
imp 49047 49052
imp 49053 89
imp 49054 89
all 49055
imp 29118 3188
imp 250 49057
all 49058
* 263 399
s 49060
= 184 49061
imp 49062 89
all 49063
imp 49064 89
* 1 49061
+ 49066 17
= 5 49067
imp 49068 89
all 49069
imp 49070 89
imp 49071 89
imp 49065 49072
imp 49073 89
= 399 1135
imp 49075 89
all 49076
imp 49077 89
imp 49078 89
imp 1133 49079
imp 49080 89
= 127 1135
imp 49082 89
all 49083
imp 49084 89
imp 49085 89
imp 1133 49086
imp 49087 89
imp 49081 49088
imp 536 49089
all 49090
all 49091
imp 49092 89
imp 49074 49093
imp 49094 89
imp 49095 89
all 49096
imp 49097 89
imp 29118 49098
imp 49059 49099
imp 10226 49100
imp 847 3577
imp 250 49102
all 49103
= 5 48334
imp 49105 89
all 49106
imp 49107 89
imp 49108 89
imp 48333 49109
imp 49110 89
= 485 40665
imp 49112 89
all 49113
imp 49114 89
imp 49115 89
imp 40663 49116
imp 49117 89
= 127 40665
imp 49119 89
all 49120
imp 49121 89
imp 49122 89
imp 40663 49123
imp 49124 89
imp 49118 49125
imp 1018 49126
all 49127
all 49128
imp 49129 89
imp 49111 49130
imp 49131 89
imp 49132 89
all 49133
imp 49134 89
imp 34916 49135
imp 49104 49136
imp 10681 49137
all 49138
= 537 1026
imp 49140 89
all 49141
imp 49142 89
imp 49143 89
imp 1024 49144
imp 49145 89
imp 49146 1040
imp 1018 49147
all 49148
all 49149
imp 49150 89
imp 1014 49151
imp 49152 89
imp 49153 89
all 49154
imp 49155 89
imp 847 49156
imp 1007 49157
imp 1000 49158
all 49159
all 49160
spec 1056 5 5557
spec 49161 127 49162
spec 49139 17 49163
spec 49101 1 49164
mp 886 49165 5557
imp 6673 3188
imp 250 49167
spec 49168 1 5557
mp 250 49169 5557
imp 9344 123
imp 34173 49171
spec 140 1 5557
spec 139 127 49173
spec 49172 262 49174
mp 890 49175 5557
mp 41926 49176 5557
mp 34916 49170 49177
intro 49178
intro 49179
gen 49180
mp 897 49166 49181
= 3306 142
imp 49183 89
all 49184
imp 49185 89
imp 24593 123
imp 7804 49187
spec 139 399 49173
spec 49188 127 49189
* 260 485
s 49191
= 7 49192
imp 49193 89
all 49194
imp 49195 89
* 1 49192
+ 49197 5
= 537 49198
imp 49199 89
all 49200
imp 49201 89
imp 49202 89
imp 49196 49203
imp 49204 89
= 8 537
imp 49206 89
all 49207
imp 49208 89
imp 49205 49209
= 8 703
imp 49211 89
all 49212
imp 49213 89
imp 1142 49214
all 49215
= 8 650
imp 49217 89
all 49218
imp 49219 89
imp 48322 49220
all 49221
all 49222
spec 1061 399 5557
spec 49223 262 49224
spec 49216 17 49225
spec 49210 1 49226
mp 40615 49227 5557
mp 6673 49190 49228
mp 49186 49229 5557
mp 890 49182 49230
imp 40695 49088
imp 5096 49232
all 49233
all 49234
imp 49235 89
all 49236
imp 49237 89
spec 49236 1 5557
imp 20225 89
= 423 485
imp 49241 89
all 49242
imp 49243 89
= 399 48435
imp 49245 89
all 49246
imp 49247 89
imp 49248 89
imp 48434 49249
imp 49250 89
= 142 48435
imp 49252 89
all 49253
imp 49254 89
imp 49255 89
imp 48434 49256
imp 49257 89
imp 49251 49258
imp 49244 49259
= 262 40665
imp 49261 89
all 49262
imp 49263 89
imp 49264 89
imp 40663 49265
imp 49266 89
imp 49118 49267
imp 742 49268
all 49269
spec 49270 5 5557
spec 49260 1 49271
mp 611 49272 5557
* 283 650
s 49274
= 7 49275
imp 49276 89
all 49277
imp 49278 89
* 1 49275
+ 49280 5
= 1221 49281
imp 49282 89
all 49283
imp 49284 89
imp 49285 89
imp 49279 49286
imp 49287 89
imp 49288 49251
imp 49244 49289
imp 40719 49118
imp 742 49291
all 49292
spec 49293 5 5557
spec 49290 1 49294
mp 611 49295 5557
mp 40672 49296 5557
mp 48829 49273 49297
intro 49298
spec 40810 262 40811
spec 40271 262 40272
mp 484 49301 5557
mp 31239 49300 49302
mp 49240 49303 5557
mp 611 49299 49304
mp 48734 5557 49305
intro 49306
* 6 537
s 49308
= 184 49309
imp 49310 89
all 49311
imp 49312 89
* 1 49309
+ 49314 17
= 142 49315
imp 49316 89
all 49317
imp 49318 89
imp 49319 89
imp 49313 49320
imp 49321 89
subst 2336 5 262 5557 6457
* 480 703
s 49324
= 7 49325
imp 49326 89
all 49327
imp 49328 89
* 1 49325
+ 49330 5
= 650 49331
imp 49332 89
all 49333
imp 49334 89
imp 49335 89
imp 49329 49336
imp 49337 89
* 711 537
s 49339
= 7 49340
imp 49341 89
all 49342
imp 49343 89
* 1 49340
+ 49345 5
= 142 49346
imp 49347 89
all 49348
imp 49349 89
imp 49350 89
imp 49344 49351
imp 49352 89
= 261 49325
imp 49354 89
all 49355
imp 49356 89
+ 49330 142
= 650 49358
imp 49359 89
all 49360
imp 49361 89
imp 49362 89
imp 49357 49363
imp 49364 89
* 711 650
s 49366
= 674 49367
imp 49368 89
all 49369
imp 49370 89
* 1 49367
+ 49372 262
= 1221 49373
imp 49374 89
all 49375
imp 49376 89
imp 49377 89
imp 49371 49378
imp 49379 89
= 7 49367
imp 49381 89
all 49382
imp 49383 89
+ 49372 5
= 1221 49385
imp 49386 89
all 49387
imp 49388 89
imp 49389 89
imp 49384 49390
imp 49391 89
imp 49392 9374
imp 49380 49393
* 675 1221
s 49395
= 184 49396
imp 49397 89
all 49398
imp 49399 89
* 1 49396
+ 49401 17
= 1342 49402
imp 49403 89
all 49404
imp 49405 89
imp 49406 89
imp 49400 49407
imp 49408 89
= 7 49396
imp 49410 89
all 49411
imp 49412 89
+ 49401 5
= 1342 49414
imp 49415 89
all 49416
imp 49417 89
imp 49418 89
imp 49413 49419
imp 49420 89
imp 49421 119
imp 49409 49422
all 49423
* 283 1342
s 49425
= 184 49426
imp 49427 89
all 49428
imp 49429 89
* 1 49426
+ 49431 17
= 1305 49432
imp 49433 89
all 49434
imp 49435 89
imp 49436 89
imp 49430 49437
imp 49438 89
= 7 49426
imp 49440 89
all 49441
imp 49442 89
+ 49431 5
= 1305 49444
imp 49445 89
all 49446
imp 49447 89
imp 49448 89
imp 49443 49449
imp 49450 89
imp 49451 119
imp 49439 49452
all 49453
all 49454
= 1334 351
imp 49456 89
all 49457
imp 49458 89
imp 49459 89
imp 349 49460
imp 49461 89
= 1334 363
imp 49463 89
all 49464
imp 49465 89
imp 49466 89
imp 362 49467
imp 49468 89
imp 49469 119
imp 49462 49470
all 49471
all 49472
all 49473
spec 376 703 5557
spec 49474 537 49475
spec 49455 262 49476
spec 49424 127 49477
spec 49394 1 49478
mp 49365 49479 5557
mp 49338 49480 5557
subst 49353 127 1 49481 5557
intro 49482
* 6 650
s 49484
= 184 49485
imp 49486 89
all 49487
imp 49488 89
* 1 49485
+ 49490 17
= 1221 49491
imp 49492 89
all 49493
imp 49494 89
imp 49495 89
imp 49489 49496
imp 49497 89
subst 3578 262 5 49323 10724
subst 49498 5 262 49499 5557
mp 49338 49483 49500
subst 49322 262 5 49323 49501
mp 48734 5557 49502
intro 49503
mp 49240 49307 49504
intro 49505
dne 49506
intro 49507
intro 49508
gen 49509
gen 49510
mp 49029 49239 49511
intro 49512
intro 49513
mp 49051 5557 5557
intro 49515
intro 49516
mp 49053 5557 49517
intro 49518
dne 49519
mp 49051 49514 49520
intro 49521
mp 49047 5557 5557
intro 49523
intro 49524
mp 49053 5557 49525
intro 49526
dne 49527
mp 49047 49522 49528
intro 49529
mp 49054 49530 5557
mp 49238 5557 49531
intro 49532
gen 49533
mp 49056 49231 49534
intro 49535
dne 49536
mp 49032 5557 49537
intro 49538
gen 49539
mp 49008 49025 49540
intro 49541
dne 49542
mp 49006 5557 49543
intro 49544
gen 49545
mp 48951 48995 49546
intro 49547
dne 49548
intro 49549
= 25 183
imp 49551 89
all 49552
imp 49553 89
imp 201 123
imp 49554 49555
spec 139 208 49173
spec 49556 17 49557
spec 117 1 5557
mp 117 49558 49559
mp 945 49560 5557
mp 847 49550 49561
intro 49562
intro 49563
gen 49564
mp 48970 48994 49565
mp 48954 48957 49566
intro 49567
intro 49568
intro 49569
gen 49570
gen 49571
gen 49572
gen 49573
mp 1095 48945 49574
intro 49575
mp 326 5557 5557
intro 49577
intro 49578
mp 328 5557 49579
intro 49580
dne 49581
+ 5 321
= 49583 142
spec 34171 321 5557
* 5 345
+ 17 49586
= 49587 1
subst 4193 142 322 5557 10269
spec 14987 321 14988
subst 49588 322 142 49589 49590
mp 49584 49585 49591
intro 49592
mp 34173 5557 49593
intro 49594
gen 49595
mp 325 49582 49596
intro 49597
dne 49598
intro 49599
gen 49600
gen 49601
gen 49602
gen 49603
mp 1062 49576 49604
intro 49605
s 34980
* 49607 1
* 49034 17
s 49609
= 49608 49610
imp 49611 89
all 49612
imp 49613 89
imp 3048 49614
all 49615
imp 49616 89
all 49617
imp 219 894
imp 250 49619
all 49620
* 6 399
s 49622
* 49623 1
* 40602 17
s 49625
= 49624 49626
imp 49627 89
all 49628
imp 49629 89
imp 945 49630
all 49631
imp 49632 89
all 49633
imp 49634 89
imp 49621 49635
imp 886 49636
spec 962 17 5557
spec 49637 5 49638
mp 1000 49639 5557
mp 1007 49640 5557
= 423 49034
imp 49642 89
all 49643
imp 49644 89
+ 49039 127
= 5 49646
imp 49647 89
all 49648
imp 49649 89
imp 49650 89
imp 49645 49651
imp 49652 89
imp 1110 48734
imp 611 49654
all 49655
all 49656
imp 49657 89
imp 49653 49658
imp 49659 89
imp 49660 89
all 49661
imp 49662 89
* 345 5
s 49664
* 344 262
+ 49666 17
* 49665 49667
+ 262 49668
= 49669 351
imp 49670 89
all 49671
imp 49672 89
imp 49673 89
imp 349 49674
imp 49675 89
* 49061 127
s 49677
* 49060 485
+ 49679 142
* 49678 49680
+ 485 49681
= 49682 1026
imp 49683 89
all 49684
imp 49685 89
imp 49686 89
imp 1024 49687
imp 49688 89
imp 1033 49689
imp 1018 49690
all 49691
all 49692
imp 49693 89
imp 49676 49694
imp 49695 89
s 330
* 315 142
+ 49698 5
* 49697 49699
+ 142 49700
spec 49661 49701 5557
= 25 344
imp 49703 89
all 49704
imp 49705 89
imp 136 40270
spec 190 5 5557
spec 49707 315 49708
= 143 344
imp 49710 89
all 49711
imp 49712 89
imp 9344 136
imp 34912 49714
imp 123 1066
imp 2603 49716
all 49717
spec 140 5 5557
spec 49718 127 49719
spec 49715 315 49720
mp 5657 49721 5557
+ 40494 1
= 49723 344
imp 49724 89
all 49725
imp 49726 89
= 143 40494
imp 49728 89
all 49729
imp 49730 89
* 51 262
= 2618 49732
imp 49733 89
all 49734
imp 49735 89
+ 49732 1
= 49737 5
imp 49738 89
all 49739
imp 49740 89
imp 49741 9344
imp 49736 49742
spec 11757 29579 11758
spec 49743 315 49744
= 127 29579
spec 11762 29579 11763
= 1 40494
spec 56 127 5557
refl 29579
law 49750
subst 49748 29579 127 49749 49751
mp 49746 49747 49752
mp 49731 49745 49753
= 49737 268
imp 49755 89
all 49756
imp 49757 89
imp 9344 49758
imp 34874 49759
+ 27902 1
= 49761 557
imp 49762 89
all 49763
imp 49764 89
imp 123 49765
imp 25556 49766
all 49767
= 49761 163
imp 49769 89
all 49770
imp 49771 89
imp 123 49772
imp 1000 49773
all 49774
all 49775
spec 172 51 5557
spec 49776 183 49777
spec 49768 127 49778
spec 49760 127 49779
mp 34870 49780 43690
mp 14146 49781 14178
mp 49727 49754 49782
mp 49713 49722 49783
mp 49706 49709 49784
mp 349 5557 49785
* 1 49699
+ 49787 142
* 49788 316
+ 49789 5
= 49701 49790
spec 49671 49788 5557
s 977
* 49793 49667
+ 262 49794
* 1 49667
+ 49796 262
* 49797 345
+ 49798 17
= 49795 49799
* 49034 1
s 49801
* 49033 399
+ 49803 5
* 49802 49804
+ 399 49805
* 1 49804
+ 49807 399
* 49808 49034
+ 49809 5
= 49806 49810
all 49811
* 49061 1
s 49813
* 49060 17
+ 49815 5
* 49814 49816
+ 17 49817
* 1 49816
+ 49819 17
* 49820 49061
+ 49821 5
= 49818 49822
all 49823
all 49824
spec 975 315 5557
spec 49825 142 49826
spec 49812 5 49827
spec 49800 1 49828
mp 49791 49792 49829
intro 49830
mp 49673 49786 49831
intro 49832
mp 49676 5557 49833
* 1020 1
= 49835 49681
imp 49836 89
all 49837
imp 49838 89
* 48297 1
= 49840 5
imp 49841 89
all 49842
imp 49843 89
= 9377 48334
imp 49845 89
all 49846
imp 49847 89
imp 49848 89
imp 48333 49849
imp 49850 89
imp 49844 49851
imp 48341 49852
+ 49803 127
* 49610 49854
= 184 48343
imp 49856 89
all 49857
imp 49858 89
+ 48348 17
= 703 49860
imp 49861 89
all 49862
imp 49863 89
imp 49864 89
imp 49859 49865
imp 49866 89
* 48343 1
= 49868 5
imp 49869 89
all 49870
imp 49871 89
+ 703 5
= 49873 49860
imp 49874 89
all 49875
imp 49876 89
imp 49877 89
imp 49859 49878
imp 49879 89
imp 49872 49880
imp 49867 49881
all 49882
= 184 48837
imp 49884 89
all 49885
imp 49886 89
+ 48842 17
= 650 49888
imp 49889 89
all 49890
imp 49891 89
imp 49892 89
imp 49887 49893
imp 49894 89
* 48837 1
= 49896 5
imp 49897 89
all 49898
imp 49899 89
= 9299 49888
imp 49901 89
all 49902
imp 49903 89
imp 49904 89
imp 49887 49905
imp 49906 89
imp 49900 49907
imp 49895 49908
all 49909
all 49910
= 1221 351
imp 49912 89
all 49913
imp 49914 89
imp 49915 89
imp 349 49916
imp 49917 89
= 9312 351
imp 49919 89
all 49920
imp 49921 89
imp 49922 89
imp 349 49923
imp 49924 89
imp 981 49925
imp 49918 49926
all 49927
all 49928
all 49929
spec 995 399 5557
spec 49930 262 49931
spec 49911 5 49932
spec 49883 1 49933
spec 49853 49855 49934
mp 1033 49935 5557
= 49835 49678
imp 49937 89
all 49938
imp 49939 89
* 480 485
s 49941
* 49942 142
s 49943
= 49840 49944
imp 49945 89
all 49946
imp 49947 89
* 49944 5
= 49840 49949
imp 49950 89
all 49951
imp 49952 89
imp 49948 49953
= 49868 17
imp 49955 89
all 49956
imp 49957 89
= 49868 69
imp 49959 89
all 49960
imp 49961 89
imp 49958 49962
all 49963
spec 832 49607 5557
spec 49964 49610 49965
spec 49954 49854 49966
* 16495 1
= 49968 49944
imp 49969 89
all 49970
imp 49971 89
imp 18197 49972
spec 49973 5 5557
mp 1018 49974 5557
mp 49940 49967 49975
mp 49839 49936 49976
intro 49977
intro 49978
gen 49979
gen 49980
mp 49693 49834 49981
intro 49982
mp 49696 49702 49983
intro 49984
mp 49663 5557 49985
intro 49986
gen 49987
mp 49618 49641 49988
intro 49989
dne 49990
intro 49991
intro 49992
intro 49993
gen 49994
gen 49995
gen 49996
gen 49997
mp 1057 49606 49998
intro 49999
mp 349 5557 5557
intro 50001
intro 50002
mp 357 5557 50003
intro 50004
dne 50005
mp 349 5557 50006
mp 355 5557 5557
intro 50008
intro 50009
mp 357 5557 50010
intro 50011
dne 50012
= 14153 49646
imp 50014 89
all 50015
imp 50016 89
= 49801 17
imp 50018 89
all 50019
+ 49066 142
= 1606 50021
imp 50022 89
all 50023
imp 50024 89
* 8 49034
+ 50026 127
= 14153 50027
spec 50023 8 5557
* 18 49061
+ 50030 142
= 4672 50031
* 5 49034
+ 50033 127
subst 3297 399 50034 5557 46679
* 17 49061
+ 50036 142
+ 50037 1
= 50038 50031
* 49061 5
= 1 50040
refl 49801
law 50042
subst 50041 49801 17 5557 50043
subst 2869 17 49801 50044 7168
+ 50037 50040
= 50046 1
* 1 33811
+ 2182 127
+ 44886 50049
+ 5 50050
+ 35084 50051
+ 50048 50052
+ 1 50053
= 1 50031
= 50031 1
+ 44886 2182
+ 5 50057
+ 35084 50058
+ 50048 50059
+ 1 50060
+ 50061 127
+ 44905 16652
+ 17 50063
+ 400 50064
+ 46026 50065
+ 5 50066
+ 50067 142
= 50068 1
+ 50060 127
+ 1 50070
+ 50066 142
+ 5 50072
= 50073 8
= 50072 1
+ 50059 127
+ 50048 50076
+ 50065 142
+ 46026 50078
+ 46026 1
= 50079 50080
= 50078 1
+ 50058 127
+ 35084 50083
+ 50064 142
+ 400 50085
+ 400 1
= 50086 50087
= 50085 1
+ 50057 127
+ 5 50090
+ 50063 142
+ 17 50092
= 50093 25
+ 50063 1
+ 16652 1
+ 44905 50096
= 50095 50097
+ 45034 5
+ 50099 1
+ 45034 8
= 50100 50101
all 50102
spec 23 44886 5557
spec 50103 2182 50104
spec 50098 127 50105
refl 50091
law 50107
subst 50094 50090 50050 50106 50108
+ 50064 1
+ 17 50095
= 50110 50111
spec 9429 50057 9430
spec 50112 127 50113
subst 50089 50091 50051 50109 50114
refl 50084
law 50116
subst 50088 50083 50051 50115 50117
+ 50065 1
+ 400 50110
= 50119 50120
+ 16668 5
+ 50122 1
+ 16668 8
= 50123 50124
all 50125
spec 23 35084 5557
spec 50126 50058 50127
spec 50121 127 50128
subst 50082 50084 50052 50118 50129
refl 50077
law 50131
subst 50081 50076 50052 50130 50132
+ 50066 1
+ 46026 50119
= 50134 50135
+ 46032 5
+ 50137 1
+ 46032 8
= 50138 50139
all 50140
spec 23 50048 5557
spec 50141 50059 50142
spec 50136 127 50143
subst 50075 50077 50053 50133 50144
refl 50071
law 50146
subst 50074 50070 50053 50145 50147
+ 50067 1
+ 5 50134
= 50149 50150
spec 22 50060 14976
spec 50151 127 50152
subst 50069 50071 50054 50148 50153
= 50031 14862
= 50030 1
+ 33811 262
+ 51 50157
* 13 50158
+ 26091 399
+ 51 50160
* 6025 50161
= 50162 1
+ 50048 35084
+ 1 50164
+ 50165 50058
+ 46026 400
+ 5 50167
+ 50168 50064
= 50169 1
+ 50164 50058
+ 1 50171
+ 50167 50064
+ 5 50173
= 50174 8
+ 50167 1
+ 46026 50087
= 50176 50177
spec 50141 35084 50142
spec 50178 50058 50179
refl 50172
law 50181
subst 50175 50171 50060 50180 50182
+ 50168 1
+ 5 50176
= 50184 50185
spec 22 50164 14976
spec 50186 50058 50187
subst 50170 50172 50061 50183 50188
* 1 50158
* 5 50158
+ 50190 50191
* 5 50161
* 17 50161
+ 50193 50194
= 50195 1
+ 50165 50191
+ 50168 50194
= 50198 50184
= 50194 1
* 5 50157
+ 43357 50201
* 17 50160
+ 19031 50203
= 50204 1
+ 5 50201
+ 17 50203
= 50207 25
+ 26091 1
* 17 50209
+ 44905 70
= 50210 50211
spec 45976 33811 45977
spec 50212 262 50213
refl 50206
law 50215
subst 50208 50201 50057 50214 50216
+ 1 50203
= 50204 50218
refl 50202
law 50220
subst 50219 43357 5 38737 50221
subst 50205 50206 50058 50217 50222
* 17 246
+ 19031 70
= 50224 50225
spec 45976 51 45977
spec 50226 50157 50227
subst 50200 50202 50058 50223 50228
refl 50197
law 50230
subst 50199 50191 50058 50229 50231
+ 1 50194
= 50195 50233
= 50193 1
* 1 50157
+ 52 50236
* 5 50160
+ 43357 50238
= 50239 1
+ 1 50236
+ 5 50238
= 50242 8
* 5 50209
+ 46026 59
= 50244 50245
spec 74 1 5557
spec 73 33811 50247
spec 50246 262 50248
refl 50241
law 50250
subst 50243 50236 50164 50249 50251
+ 1 50238
= 50239 50253
refl 50237
law 50255
subst 50254 52 1 28930 50256
subst 50240 50241 50165 50252 50257
* 5 246
+ 43357 59
= 50259 50260
spec 73 51 50247
spec 50261 50157 50262
subst 50235 50237 50165 50258 50263
refl 50192
law 50265
subst 50234 50190 50165 50264 50266
subst 50196 50197 50166 50232 50267
* 6025 1
+ 59 70
= 50269 50270
spec 80 1 5557
spec 79 5 50272
spec 50271 50158 50273
subst 50163 50192 50166 50268 50274
subst 50163 50166 50061 50189 50275
* 13 49034
* 6025 49061
= 50278 50269
= 49061 1
+ 50157 51
+ 50160 51
= 50282 1
+ 33811 17022
+ 26091 246
+ 51 50209
= 50285 50286
+ 26097 8
+ 5 26109
= 50288 50289
all 50290
spec 34 33811 5557
spec 50291 51 50292
spec 50287 262 50293
+ 33811 17081
+ 26091 21371
= 50296 50209
refl 50295
law 50298
subst 50297 17081 17022 21370 50299
+ 50160 1
+ 26091 1290
= 50301 50302
+ 26097 5
+ 50304 1
= 50305 50288
all 50306
spec 23 33811 5557
spec 50307 262 50308
spec 50303 51 50309
subst 50283 50295 50284 50300 50310
subst 50283 50284 50158 50294 50311
s 50157
= 1 50282
+ 50157 0
s 50315
+ 50160 0
s 50317
= 50318 208
add0 50157
law 50320
refl 50316
law 50322
subst 50319 50315 50157 50321 50323
addS 50157 0
law 50325
subst 50283 50316 50313 50324 50326
refl 50281
law 50328
subst 50314 50281 50313 50327 50329
= 49061 208
= 49060 1
* 17019 262
* 17022 399
= 50334 1
+ 262 33811
spec 21368 33811 21369
+ 49732 33811
+ 16551 26091
+ 1 26091
= 50339 50340
spec 56 262 5557
refl 50338
law 50343
subst 50341 49732 262 50342 50344
= 45983 45985
spec 16564 142 16565
spec 50346 262 50347
subst 50335 50338 50336 50345 50348
subst 50335 50336 50157 50337 50349
= 49060 16539
refl 49033
law 50352
subst 50351 260 17019 17095 50353
subst 50332 50333 50157 50350 50354
refl 49034
law 50356
subst 50331 49033 50157 50355 50357
subst 50280 50313 50281 50330 50358
subst 50280 50281 50158 50312 50359
refl 50277
law 50361
subst 50279 49034 50158 50360 50362
= 50030 49066
refl 50026
law 50365
subst 50364 8 13 14989 50366
subst 50156 50277 50159 50363 50367
subst 50156 50159 50061 50276 50368
refl 50027
law 50370
subst 50155 50026 50061 50369 50371
subst 50056 50062 50054 50154 50372
subst 50055 50027 50054 50373 50371
+ 50051 50165
+ 16652 142
+ 44905 50376
+ 17 50377
+ 50378 50168
= 50379 1
+ 35084 50050
+ 50048 50381
+ 1 50382
+ 5 50383
+ 400 50377
+ 46026 50385
+ 5 50386
+ 17 50387
= 50388 1
+ 5 50382
+ 1 50390
+ 17 50386
+ 5 50392
= 50393 8
= 50392 1
+ 5 50381
+ 50048 50396
+ 17 50385
+ 46026 50398
= 50399 50080
+ 17 50087
+ 400 25
= 50401 50402
spec 14936 35084 14937
spec 50403 50050 50404
refl 50397
law 50406
subst 50400 50396 50052 50405 50407
+ 17 50080
+ 46026 25
= 50409 50410
spec 14936 50048 14937
spec 50411 50381 50412
subst 50395 50397 50053 50408 50413
refl 50391
law 50415
subst 50394 50390 50053 50414 50416
spec 32 50382 14938
subst 50389 50391 50054 50417 50418
+ 50050 50165
+ 5 50420
+ 50377 50168
+ 17 50422
= 50423 25
= 50422 1
+ 35084 50049
+ 50048 50426
+ 1 50427
+ 44886 50428
+ 400 50376
+ 46026 50430
+ 5 50431
+ 44905 50432
= 50433 1
+ 44886 50427
+ 1 50435
+ 44905 50431
+ 5 50437
= 50438 8
= 50437 1
+ 44886 50426
+ 50048 50441
+ 44905 50430
+ 46026 50443
= 50444 50080
+ 44905 50087
+ 44905 1
+ 400 50447
= 50446 50448
+ 45034 1
+ 5 50450
= 50101 50451
all 50452
spec 34 44886 5557
spec 50453 35084 50454
spec 50449 50049 50455
refl 50442
law 50457
subst 50445 50441 50381 50456 50458
+ 44905 50080
+ 46026 50447
= 50460 50461
spec 50453 50048 50454
spec 50462 50426 50463
subst 50440 50442 50382 50459 50464
refl 50436
law 50466
subst 50439 50435 50382 50465 50467
+ 44905 8
+ 5 50447
= 50469 50470
spec 50453 1 50454
spec 50471 50427 50472
subst 50434 50436 50383 50468 50473
+ 50049 50165
+ 44886 50475
+ 50376 50168
+ 44905 50477
= 50478 50447
= 50477 1
+ 35084 127
+ 50048 50481
+ 1 50482
+ 2182 50483
+ 400 142
+ 46026 50485
+ 5 50486
+ 16652 50487
= 50488 1
+ 2182 50482
+ 1 50490
+ 16652 50486
+ 5 50492
= 50493 8
= 50492 1
+ 2182 50481
+ 50048 50496
+ 16652 50485
+ 46026 50498
= 50499 50080
+ 16652 50087
+ 400 50096
= 50501 50502
+ 16669 8
+ 5 16680
= 50504 50505
all 50506
spec 34 2182 5557
spec 50507 35084 50508
spec 50503 127 50509
refl 50497
law 50511
subst 50500 50496 50426 50510 50512
+ 16652 50080
+ 46026 50096
= 50514 50515
spec 50507 50048 50508
spec 50516 50481 50517
subst 50495 50497 50427 50513 50518
refl 50491
law 50520
subst 50494 50490 50427 50519 50521
+ 16652 8
+ 5 50096
= 50523 50524
spec 50507 1 50508
spec 50525 50482 50526
subst 50489 50491 50428 50522 50527
+ 127 50165
+ 2182 50529
+ 142 50168
+ 16652 50531
= 50532 50096
= 50531 1
+ 127 50164
+ 1 50535
+ 142 50167
+ 5 50537
= 50538 8
= 50537 1
+ 127 35084
+ 50048 50541
+ 142 400
+ 46026 50543
= 50544 50080
spec 17055 35084 17056
refl 50542
law 50547
subst 50545 50541 50481 50546 50548
+ 142 50080
+ 46026 143
= 50550 50551
spec 17116 50048 17117
spec 50552 35084 50553
subst 50540 50542 50482 50549 50554
refl 50536
law 50556
subst 50539 50535 50482 50555 50557
spec 17116 1 17117
spec 23296 50164 50559
subst 50534 50536 50483 50558 50560
refl 50530
law 50562
subst 50533 50529 50483 50561 50563
+ 50376 1
+ 16652 143
= 50565 50566
+ 16669 5
+ 50568 1
= 50569 50504
all 50570
spec 23 2182 5557
spec 50571 127 50572
spec 50567 50165 50573
subst 50480 50530 50484 50564 50574
subst 50480 50484 50428 50528 50575
refl 50476
law 50577
subst 50479 50475 50428 50576 50578
+ 50377 1
+ 44905 50565
= 50580 50581
spec 50103 50049 50104
spec 50582 50165 50583
subst 50425 50476 50429 50579 50584
subst 50425 50429 50383 50474 50585
refl 50421
law 50587
subst 50424 50420 50383 50586 50588
+ 50378 1
+ 17 50580
= 50590 50591
spec 9429 50050 9430
spec 50592 50165 50593
subst 50380 50421 50384 50589 50594
subst 50380 50384 50054 50419 50595
+ 50051 49801
+ 50378 50040
= 50598 50590
= 50040 1
* 50158 1
* 50161 5
= 50602 1
* 50157 1
+ 55 50604
* 50160 5
+ 380 50606
= 50607 1
+ 1 50604
+ 5 50606
= 50610 8
= 50606 1
+ 38303 2565
* 26091 5
+ 50614 16898
= 50615 1
+ 50048 2565
+ 46026 16898
= 50618 50080
refl 50617
law 50620
subst 50619 2565 35084 45404 50621
= 50615 36627
= 50614 1
* 142 35084
* 262 400
= 50626 1
* 4537 262
* 2182 1
* 5 2565
= 50629 50630
spec 85 142 24839
spec 50631 262 50632
* 2306 262
* 2954 399
= 50635 16539
spec 38274 1 38275
refl 50634
law 50638
subst 50636 2306 4537 50637 50639
= 1 50635
spec 39431 1 39432
spec 33133 262 50642
subst 50641 50634 50625 50643 50639
subst 50627 50634 50628 50640 50644
subst 50627 50628 50048 50633 50645
* 262 16898
= 50647 2565
refl 38304
law 50649
subst 50648 2565 35084 45404 50650
spec 46192 1 46193
subst 50624 38304 50625 50651 50652
subst 50624 50625 50048 50646 50653
refl 50613
law 50655
subst 50623 38303 50048 50654 50656
subst 50616 50617 50164 50622 50657
* 50160 1
+ 46190 2765
= 50659 50660
* 50304 1
+ 46216 59
= 50662 50663
all 50664
spec 80 33811 5557
spec 50665 262 50666
spec 50661 1 50667
subst 50612 50613 50164 50658 50668
refl 50609
law 50670
subst 50611 50604 50164 50669 50671
+ 1 50606
= 50607 50673
refl 50605
law 50675
subst 50674 55 1 23809 50676
subst 50608 50609 50165 50672 50677
* 50161 1
+ 55 50659
= 50679 50680
spec 16564 50157 16565
spec 50681 1 50682
subst 50603 50605 50165 50678 50683
= 50040 64
subst 50685 49034 50158 50360 50043
subst 50600 50601 50165 50684 50686
refl 50597
law 50688
subst 50599 49801 50165 50687 50689
+ 1 50040
= 50046 50691
= 50037 1
= 50037 14862
= 50036 1
= 50036 70
refl 50033
law 50697
subst 50696 49034 50158 50360 50698
subst 50695 50191 50058 50229 50699
refl 50034
law 50701
subst 50694 50033 50058 50700 50702
subst 50693 50083 50051 50115 50703
+ 50034 49801
refl 50705
law 50706
subst 50692 50034 50051 50704 50707
subst 50047 50597 50375 50690 50708
subst 50047 50375 50054 50596 50709
subst 50047 50054 50027 50374 50710
subst 50039 49801 17 50045 50711
subst 50032 50034 399 50035 50712
mp 50028 50029 50713
intro 50714
mp 50025 5557 50715
intro 50716
gen 50717
mp 50020 5557 50718
intro 50719
dne 50720
mp 50017 5557 50721
intro 50722
gen 50723
mp 354 50013 50724
intro 50725
dne 50726
mp 986 50007 50727
intro 50728
intro 50729
intro 50730
gen 50731
gen 50732
gen 50733
gen 50734
gen 50735
mp 996 50000 50736
intro 50737
* 615 3081
+ 127 50739
= 50740 1
* 127 127
* 17 50742
* 1 50743
+ 17 3208
+ 5 50745
+ 50744 50746
+ 33087 50747
+ 24833 50748
+ 64 50749
* 5 3081
+ 50751 127
* 50752 260
+ 50753 17
= 1 50754
= 50754 1
+ 50744 50745
+ 33087 50757
+ 24833 50758
+ 64 50759
+ 50760 5
* 142 142
* 127 50762
* 5 50763
+ 127 23810
+ 50764 50765
+ 33089 50766
+ 44913 50767
+ 18920 50768
+ 50769 17
= 50770 1
+ 50759 5
+ 64 50772
+ 50768 17
+ 18920 50774
= 50775 18931
= 50774 1
+ 50758 5
+ 24833 50778
+ 50767 17
+ 44913 50780
= 50781 44941
= 50780 1
+ 50757 5
+ 33087 50784
+ 50766 17
+ 33089 50786
+ 33089 1
= 50787 50788
= 50786 1
+ 50745 5
+ 50744 50791
+ 50765 17
+ 50764 50793
+ 50764 1
= 50794 50795
= 50793 1
+ 5 3208
+ 17 50798
+ 127 25
= 50800 16803
spec 23297 5 23298
spec 50801 3208 50802
+ 17 45568
+ 23810 17
+ 127 50805
= 50806 128
+ 23810 1
+ 1 23810
= 50808 50809
spec 15 3208 5557
spec 50810 5 50811
refl 50804
law 50813
subst 50807 45568 50798 50812 50814
+ 50765 1
+ 127 50808
= 50816 50817
spec 23330 3208 23331
spec 50818 5 50819
subst 50797 50804 50799 50815 50820
subst 50797 50799 50746 50803 50821
refl 50792
law 50823
subst 50796 50791 50746 50822 50824
+ 50766 1
+ 50764 50816
= 50826 50827
* 262 262
* 142 50829
* 17 50830
+ 50831 5
+ 50832 1
+ 50831 8
= 50833 50834
all 50835
spec 23 50744 5557
spec 50836 50745 50837
spec 50828 5 50838
subst 50790 50792 50747 50825 50839
refl 50785
law 50841
subst 50789 50784 50747 50840 50842
+ 50767 1
+ 33089 50826
= 50844 50845
* 17 33811
+ 50847 5
+ 50848 1
+ 50847 8
= 50849 50850
all 50851
spec 23 33087 5557
spec 50852 50757 50853
spec 50846 5 50854
subst 50783 50785 50748 50843 50855
refl 50779
law 50857
subst 50782 50778 50748 50856 50858
+ 50768 1
+ 44913 50844
= 50860 50861
spec 45312 50758 45313
spec 50862 5 50863
subst 50777 50779 50749 50859 50864
refl 50773
law 50866
subst 50776 50772 50749 50865 50867
+ 50769 1
+ 18920 50860
= 50869 50870
spec 46441 50759 46442
spec 50871 5 50872
subst 50771 50773 50750 50868 50873
= 50754 42
= 50753 1
+ 33087 17
+ 64 50877
* 50878 17020
+ 33089 127
+ 18920 50880
* 50881 17019
= 50882 1
+ 64 24833
+ 50884 50758
+ 18920 44913
+ 50886 1
+ 18920 44941
= 50887 50888
spec 46441 24833 46442
spec 50889 50758 50890
* 64 17020
* 50877 17020
+ 50892 50893
* 18920 17019
* 50880 17019
+ 50895 50896
= 50897 1
+ 50884 50893
+ 50886 50896
= 50900 50887
= 50896 1
+ 33087 50744
+ 50903 50745
+ 33089 50764
+ 50905 1
+ 33089 50795
= 50906 50907
spec 50852 50744 50853
spec 50908 50745 50909
* 33087 17020
* 17 17020
+ 50911 50912
* 33089 17019
* 127 17019
+ 50914 50915
= 50916 1
+ 50903 50912
+ 50905 50915
= 50919 50906
= 50915 1
+ 19031 3208
+ 18492 23810
= 50923 50809
refl 50922
law 50925
subst 50924 19031 17 19041 50926
spec 19048 127 19054
subst 50921 50922 50745 50927 50928
refl 50918
law 50930
subst 50920 50912 50745 50929 50931
+ 1 50915
= 50916 50933
= 50914 1
* 33087 51
* 33087 127
+ 50936 50937
* 33089 51
* 33089 142
+ 50939 50940
= 50941 1
+ 33087 50937
+ 33089 50940
= 50944 50788
= 50940 1
* 3208 127
* 1 50947
* 23810 142
* 5 50949
= 50950 59
spec 28630 127 28631
refl 50948
law 50953
subst 50951 50947 50743 50952 50954
* 33089 1
* 5 28628
= 50956 50957
spec 85 3208 24839
spec 50958 127 50959
subst 50946 50948 50744 50955 50960
refl 50943
law 50962
subst 50945 50937 50744 50961 50963
+ 1 50940
= 50941 50965
spec 53 33087 5557
refl 50938
law 50968
subst 50966 50936 33087 50967 50969
subst 50942 50943 50903 50964 50970
* 33089 246
+ 50939 50956
= 50972 50973
* 50847 8
* 50847 5
* 50847 1
+ 50976 50977
= 50975 50978
all 50979
spec 74 33087 5557
spec 50980 51 50981
spec 50974 127 50982
subst 50935 50938 50903 50971 50983
refl 50913
law 50985
subst 50934 50911 50903 50984 50986
subst 50917 50918 50904 50932 50987
* 50880 1
+ 50956 821
= 50989 50990
* 50848 1
+ 50977 59
= 50992 50993
all 50994
spec 80 33087 5557
spec 50995 17 50996
spec 50991 17020 50997
subst 50902 50913 50904 50988 50998
subst 50902 50904 50758 50910 50999
refl 50899
law 51001
subst 50901 50893 50758 51000 51002
+ 1 50896
= 50897 51004
= 50895 1
* 64 51
+ 51007 24684
* 18920 51
+ 51009 24824
= 51010 1
+ 64 24684
+ 18920 24824
= 51013 18931
refl 51012
law 51015
subst 51014 24684 24833 24841 51016
+ 1 24824
= 51010 51018
spec 53 64 5557
refl 51008
law 51021
subst 51019 51007 64 51020 51022
subst 51011 51012 50884 51017 51023
* 18920 246
+ 51009 24836
= 51025 51026
spec 46405 51 46406
spec 51027 127 51028
subst 51006 51008 50884 51024 51029
refl 50894
law 51031
subst 51005 50892 50884 51030 51032
subst 50898 50899 50885 51003 51033
* 50881 1
+ 24836 50989
= 51035 51036
spec 45572 50877 45573
spec 51037 17020 51038
subst 50883 50894 50885 51034 51039
subst 50883 50885 50760 50891 51040
* 50878 283
* 50881 260
= 51043 51035
refl 51042
law 51045
subst 51044 283 17020 17073 51046
* 1 260
= 50753 51048
= 50752 1
+ 64 33087
+ 51051 17
+ 18920 33089
+ 51053 1
+ 18920 50788
= 51054 51055
spec 46441 33087 46442
spec 51056 17 51057
= 50752 4672
= 50751 1
* 1 50798
* 5 25
+ 18920 59
= 51062 51063
spec 73 5 50247
spec 51064 3208 51065
= 50751 59
= 3081 1
= 3081 42
refl 965
law 51070
subst 51069 875 3208 25199 51071
subst 51068 45568 50798 50812 51072
refl 968
law 51074
subst 51067 965 50798 51073 51075
subst 51060 51061 51051 51066 51076
refl 969
law 51078
subst 51059 968 51051 51077 51079
subst 51050 51052 50878 51058 51080
refl 970
law 51082
subst 51049 969 50878 51081 51083
subst 50876 51042 50879 51047 51084
subst 50876 50879 50760 51041 51085
refl 971
law 51087
subst 50875 970 50760 51086 51088
subst 50756 50761 50750 50874 51089
subst 50755 971 50750 51090 51088
+ 50744 50798
+ 33087 51092
+ 24833 51093
+ 64 51094
+ 17 51095
+ 17 23810
+ 50764 51097
+ 33089 51098
+ 44913 51099
+ 18920 51100
+ 127 51101
= 51102 1
+ 17 51094
+ 64 51104
+ 127 51100
+ 18920 51106
= 51107 18931
= 51106 1
+ 17 51093
+ 24833 51110
+ 127 51099
+ 44913 51112
= 51113 44941
= 51112 1
+ 17 51092
+ 33087 51116
+ 127 51098
+ 33089 51118
= 51119 50788
= 51118 1
+ 50744 50799
+ 127 51097
+ 50764 51123
= 51124 50795
refl 51122
law 51126
subst 51125 50799 50746 50803 51127
+ 127 50795
+ 50764 128
= 51129 51130
spec 23297 50744 23298
spec 51131 50798 51132
subst 51121 51122 50747 51128 51133
refl 51117
law 51135
subst 51120 51116 50747 51134 51136
+ 127 50788
+ 33089 128
= 51138 51139
spec 23297 33087 23298
spec 51140 51092 51141
subst 51115 51117 50748 51137 51142
refl 51111
law 51144
subst 51114 51110 50748 51143 51145
+ 127 44941
+ 44913 128
= 51147 51148
spec 23297 24833 23298
spec 51149 51093 51150
subst 51109 51111 50749 51146 51151
refl 51105
law 51153
subst 51108 51104 50749 51152 51154
+ 127 18931
+ 18920 128
= 51156 51157
spec 23297 64 23298
spec 51158 51094 51159
subst 51103 51105 50750 51155 51160
= 50740 128
= 50739 1
+ 1 584
+ 51 51164
* 51165 50798
+ 5 24827
+ 51 51167
* 51168 51097
= 51169 1
+ 24833 50903
+ 64 51171
+ 50798 51172
+ 44913 50905
+ 18920 51174
+ 51097 51175
= 51176 1
+ 50744 3208
+ 33087 51178
+ 24833 51179
+ 64 51180
+ 5 51181
+ 50764 23810
+ 33089 51183
+ 44913 51184
+ 18920 51185
+ 17 51186
= 51187 1
+ 5 51180
+ 64 51189
+ 17 51185
+ 18920 51191
= 51192 18931
= 51191 1
+ 5 51179
+ 24833 51195
+ 17 51184
+ 44913 51197
= 51198 44941
= 51197 1
+ 5 51178
+ 33087 51201
+ 17 51183
+ 33089 51203
= 51204 50788
+ 17 50795
+ 50764 25
= 51206 51207
spec 14936 50744 14937
spec 51208 3208 51209
refl 51202
law 51211
subst 51205 51201 51092 51210 51212
+ 17 50788
+ 33089 25
= 51214 51215
spec 14936 33087 14937
spec 51216 51178 51217
subst 51200 51202 51093 51213 51218
refl 51196
law 51220
subst 51199 51195 51093 51219 51221
+ 17 44941
+ 44913 25
= 51223 51224
spec 14936 24833 14937
spec 51225 51179 51226
subst 51194 51196 51094 51222 51227
refl 51190
law 51229
subst 51193 51189 51094 51228 51230
+ 17 18931
+ 18920 25
= 51232 51233
spec 14936 64 14937
spec 51234 51180 51235
subst 51188 51190 51095 51231 51236
+ 3208 51172
+ 5 51238
+ 23810 51175
+ 17 51240
= 51241 25
= 51240 1
+ 3208 51171
+ 64 51244
+ 23810 51174
+ 18920 51246
= 51247 18931
= 51246 1
+ 3208 50903
+ 24833 51250
+ 23810 50905
+ 44913 51252
= 51253 44941
= 51252 1
+ 3208 50744
+ 33087 51256
+ 23810 50764
+ 33089 51258
= 51259 50788
spec 50810 50744 50811
refl 51257
law 51262
subst 51260 51256 51178 51261 51263
+ 23810 50788
+ 33089 50808
= 51265 51266
+ 33811 8
+ 33811 1
+ 5 51269
= 51268 51270
all 51271
spec 34 3208 5557
spec 51272 33087 51273
spec 51267 50744 51274
subst 51255 51257 51179 51264 51275
refl 51251
law 51277
subst 51254 51250 51179 51276 51278
+ 23810 44941
+ 44913 50808
= 51280 51281
spec 51272 24833 51273
spec 51282 50903 51283
subst 51249 51251 51180 51279 51284
refl 51245
law 51286
subst 51248 51244 51180 51285 51287
+ 23810 18931
+ 18920 50808
= 51289 51290
spec 51272 64 51273
spec 51291 51171 51292
subst 51243 51245 51181 51288 51293
refl 51239
law 51295
subst 51242 51238 51181 51294 51296
+ 51097 1
+ 17 50808
= 51298 51299
spec 9429 3208 9430
spec 51300 51172 51301
subst 51177 51239 51182 51297 51302
subst 51177 51182 51095 51237 51303
* 51 50798
* 51164 50798
+ 51305 51306
* 51 51097
* 51167 51097
+ 51308 51309
= 51310 1
+ 50798 51306
+ 51097 51309
= 51313 51298
= 51309 1
+ 24833 50744
+ 51051 51316
+ 44913 50764
+ 51053 51318
= 51319 1
+ 33087 51316
+ 64 51321
+ 33089 51318
+ 18920 51323
= 51324 18931
+ 33089 44941
+ 44913 50788
= 51326 51327
+ 50847 1
+ 5 51329
= 50850 51330
all 51331
spec 34 33087 5557
spec 51332 24833 51333
spec 51328 50744 51334
refl 51322
law 51336
subst 51325 51321 51171 51335 51337
spec 51056 51316 51057
subst 51320 51322 51172 51338 51339
* 584 50798
+ 51061 51341
* 5 51097
* 24827 51097
+ 51343 51344
= 51345 1
+ 51051 51341
+ 51053 51344
= 51348 51054
= 51344 1
* 584 5
* 584 3208
+ 51351 51352
* 24827 17
* 24827 23810
+ 51354 51355
= 51356 1
+ 24833 51352
+ 44913 51355
= 51359 44941
= 51355 1
* 127 3208
* 1 51362
* 142 23810
* 5 51364
= 51365 59
= 51364 1
* 875 127
* 3080 142
= 51369 4537
refl 51368
law 51371
subst 51370 875 3208 25199 51372
= 1 51369
* 142 821
= 34002 51375
spec 33134 17 33135
spec 51376 127 51377
subst 51374 51368 51362 51378 51372
subst 51367 51368 50947 51373 51379
subst 51367 50947 50743 50952 51380
refl 51363
law 51382
subst 51366 51362 50743 51381 51383
spec 33120 3208 33121
subst 51361 51363 50744 51384 51385
refl 51358
law 51387
subst 51360 51352 50744 51386 51388
+ 1 51355
= 51356 51390
= 51354 1
* 5 161
= 51393 59
refl 32175
law 51395
subst 51394 163 5127 18347 51396
spec 33120 5 33121
subst 51392 32175 24833 51397 51398
refl 51353
law 51400
subst 51391 51351 24833 51399 51401
subst 51357 51358 51316 51389 51402
* 24827 25
+ 51354 33118
= 51404 51405
* 3198 8
* 3198 5
* 3198 1
+ 51408 51409
= 51407 51410
all 51411
spec 74 584 5557
spec 51412 5 51413
spec 51406 3208 51414
subst 51350 51353 51316 51403 51415
refl 51347
law 51417
subst 51349 51341 51316 51416 51418
+ 1 51344
= 51345 51420
refl 51342
law 51422
subst 51421 51061 51051 51066 51423
subst 51346 51347 51317 51419 51424
* 51167 1
+ 59 33118
= 51426 51427
spec 79 584 50272
spec 51428 50798 51429
subst 51315 51342 51317 51425 51430
subst 51315 51317 51172 51340 51431
refl 51312
law 51433
subst 51314 51306 51172 51432 51434
+ 1 51309
= 51310 51436
= 51308 1
* 51 3208
+ 380 51439
* 51 23810
+ 27902 51441
= 51442 1
+ 5 51439
+ 17 51441
= 51445 25
spec 56 3208 5557
refl 51444
law 51448
subst 51446 51439 3208 51447 51449
+ 1 51441
= 51442 51451
refl 51440
law 51453
subst 51452 380 5 41216 51454
subst 51443 51444 50798 51450 51455
* 51 25
+ 27902 55
= 51457 51458
spec 23237 5 23238
spec 51459 3208 51460
subst 51438 51440 50798 51456 51461
refl 51307
law 51463
subst 51437 51305 50798 51462 51464
subst 51311 51312 51173 51435 51465
* 51168 1
+ 55 51426
= 51467 51468
spec 16564 51164 16565
spec 51469 50798 51470
subst 51170 51307 51173 51466 51471
subst 51170 51173 51095 51304 51472
* 51165 965
* 51168 3081
= 51475 51467
refl 51474
law 51477
subst 51476 965 50798 51073 51478
* 1 3081
= 50739 51480
= 615 1
+ 51164 51
+ 51167 51
= 51484 1
+ 51 584
+ 1 51486
spec 21349 584 21351
+ 584 51
+ 1 51489
+ 24827 51
+ 5 51491
= 51492 8
+ 24827 1
+ 1 24827
= 51494 51495
spec 15 584 5557
spec 51496 51 51497
refl 51490
law 51499
subst 51493 51489 51486 51498 51500
+ 51167 1
+ 5 51494
= 51502 51503
spec 22 584 14976
spec 51504 51 51505
subst 51485 51490 51487 51501 51506
subst 51485 51487 51165 51488 51507
s 51164
= 1 51484
+ 51164 0
s 51511
+ 51167 0
s 51513
= 51514 208
add0 51164
law 51516
refl 51512
law 51518
subst 51515 51511 51164 51517 51519
addS 51164 0
law 51521
subst 51485 51512 51509 51520 51522
refl 51483
law 51524
subst 51510 51483 51509 51523 51525
= 615 208
= 268 1
* 17019 5
= 51529 1
+ 380 2986
= 51531 1
+ 1 821
+ 5 2986
= 51534 8
refl 51533
law 51536
subst 51535 821 584 33126 51537
+ 1 2986
= 51531 51539
refl 23247
law 51541
subst 51540 55 1 23809 51542
subst 51532 51533 51164 51538 51543
spec 41223 1 41224
subst 51530 23247 51164 51544 51545
= 268 64
refl 288
law 51548
subst 51547 283 17020 17073 51549
subst 51528 23246 51164 51546 51550
refl 964
law 51552
subst 51527 288 51164 51551 51553
subst 51482 51509 51483 51526 51554
subst 51482 51483 51165 51508 51555
refl 966
law 51557
subst 51481 964 51165 51556 51558
subst 51163 51474 51166 51479 51559
subst 51163 51166 51095 51473 51560
refl 967
law 51562
subst 51162 966 51095 51561 51563
subst 50741 51096 50750 51161 51564
subst 50741 50750 971 51091 51565
gen 51566
gen 51567
gen 51568
gen 51569
mp 976 50738 51570
intro 51571
imp 945 49614
all 51573
imp 51574 89
all 51575
imp 51576 89
imp 219 51577
all 51578
spec 51578 1 5557
mp 107 51580 17932
intro 51581
imp 300 49614
all 51583
imp 51584 89
all 51585
imp 51586 89
imp 256 51587
imp 51578 51588
all 51589
imp 1416 954
all 51591
imp 51592 89
all 51593
imp 51594 89
imp 112 51595
ind 51578
s 34925
* 51598 1
* 316 0
s 51600
= 51599 51601
imp 51602 89
all 51603
imp 51604 89
imp 1416 51605
all 51606
spec 51593 0 5557
mp 51607 51608 39703
intro 51609
intro 51610
mp 51596 51597 51611
spec 49556 5 49557
mp 117 51613 49559
mp 256 51614 5557
mp 219 5557 51615
* 49061 17
s 51617
= 49624 51618
imp 51619 89
all 51620
imp 51621 89
imp 34182 51622
all 51623
imp 51624 89
all 51625
imp 51626 89
* 906 5
= 51628 49802
imp 51629 89
all 51630
imp 51631 89
imp 51632 89
all 51633
* 1020 5
= 51635 49814
imp 51636 89
all 51637
imp 51638 89
imp 51639 89
all 51640
imp 51641 89
imp 3048 51642
imp 14146 51643
imp 49059 51644
imp 10226 51645
imp 34916 3577
imp 250 51647
all 51648
* 1097 5
s 49840
= 51650 51651
imp 51652 89
all 51653
imp 51654 89
imp 51655 89
all 51656
imp 51657 89
imp 256 51658
imp 34173 51659
imp 51649 51660
imp 10681 51661
all 51662
imp 890 3296
imp 250 51664
all 51665
* 1129 5
* 48417 1
s 51668
= 51667 51669
imp 51670 89
all 51671
imp 51672 89
imp 51673 89
all 51674
imp 51675 89
imp 256 51676
imp 901 51677
imp 51666 51678
imp 5148 51679
all 51680
all 51681
spec 922 127 5557
spec 51682 17 51683
spec 51663 17 51684
spec 51646 5 51685
mp 886 51686 5557
mp 897 51687 5557
mp 18737 51688 18767
mp 1150 51689 5557
* 49942 17
s 51691
= 49968 51692
imp 51693 89
all 51694
imp 51695 89
imp 36870 51696
all 51697
imp 51698 89
all 51699
imp 51700 89
* 49309 1
* 49340 17
s 51703
= 51702 51704
imp 51705 89
all 51706
imp 51707 89
imp 8986 51708
all 51709
imp 51710 89
all 51711
imp 51712 89
* 142 51692
+ 51714 17
* 49942 51715
s 51716
= 49968 51717
imp 51718 89
all 51719
imp 51720 89
imp 36870 51721
all 51722
* 17 49802
+ 51724 1
spec 51711 51725 5557
* 1129 1
= 51727 5
imp 51728 89
all 51729
imp 51730 89
s 50040
* 49678 51732
* 127 51732
+ 51734 5
* 49061 51735
s 51736
= 1 51717
* 49942 1
s 51739
* 142 51740
+ 51741 1
* 49942 51742
s 51743
* 49944 51740
= 51744 51745
* 49340 1
s 51747
* 5 51748
+ 51749 1
* 49340 51750
s 51751
* 49340 5
s 51753
* 51754 51748
= 51752 51755
all 51756
spec 933 49061 5557
spec 51757 127 51758
spec 51746 5 51759
refl 51737
law 51761
subst 51738 51737 51733 51760 51762
imp 3725 89
* 49944 51692
= 49968 51765
imp 51766 89
all 51767
imp 51768 89
* 49340 262
s 51770
= 51727 51771
imp 51772 89
all 51773
imp 51774 89
* 51771 5
= 51727 51776
imp 51777 89
all 51778
imp 51779 89
imp 51775 51780
= 49896 17
imp 51782 89
all 51783
imp 51784 89
= 49896 69
imp 51786 89
all 51787
imp 51788 89
imp 51785 51789
all 51790
s 16536
spec 832 51792 5557
spec 51791 49678 51793
spec 51781 51732 51794
= 51702 51771
imp 51796 89
all 51797
imp 51798 89
imp 18197 51799
spec 51800 1 5557
spec 225 1 5557
spec 224 142 51802
spec 834 142 16476
mp 36870 51804 5557
mp 29118 51803 51805
mp 51764 51806 5557
mp 3089 51801 51807
mp 49972 51795 51808
mp 51769 5557 51809
intro 51810
* 49340 127
s 51812
* 51771 51813
= 51702 51814
imp 51815 89
all 51816
imp 51817 89
subst 4882 1 142 5557 9063
* 480 537
s 51820
* 51821 1
= 51822 5
imp 51823 89
all 51824
imp 51825 89
* 51732 49678
= 1 51765
* 49944 1
* 1 49944
= 51829 51830
spec 66 49678 5557
spec 51831 51732 51832
refl 51733
law 51834
subst 51828 51733 51827 51833 51835
* 48387 1
= 51837 51692
imp 51838 89
all 51839
imp 51840 89
= 51822 51813
imp 51842 89
all 51843
imp 51844 89
* 51813 5
= 51822 51846
imp 51847 89
all 51848
imp 51849 89
imp 51845 51850
* 711 703
s 51852
* 51853 1
= 51854 17
imp 51855 89
all 51856
imp 51857 89
= 51854 69
imp 51859 89
all 51860
imp 51861 89
imp 51858 51862
all 51863
spec 832 48358 5557
spec 51864 51732 51865
spec 51851 49678 51866
* 48358 17
= 51868 51732
spec 51839 17 5557
mp 51869 51870 5557
intro 51871
mp 51841 51867 51872
subst 51826 51827 51733 51836 51873
subst 51818 142 1 51819 51874
mp 51769 5557 51875
intro 51876
mp 51764 51811 51877
intro 51878
dne 51879
subst 51731 51733 51737 51763 51880
intro 51881
gen 51882
mp 51723 51726 51883
intro 51884
mp 51713 5557 51885
intro 51886
gen 51887
mp 51631 5557 51888
intro 51889
dne 51890
mp 51701 5557 51891
intro 51892
gen 51893
mp 51634 51690 51894
intro 51895
dne 51896
mp 51627 5557 51897
intro 51898
gen 51899
mp 51576 51616 51900
intro 51901
dne 51902
intro 51903
intro 51904
gen 51905
mp 51590 51612 51906
mp 51579 51582 51907
intro 51908
intro 51909
gen 51910
gen 51911
mp 963 51572 51912
intro 51913
* 17 5135
+ 51915 5
* 127 51916
s 51917
= 51918 1
* 17 17
* 5 51920
* 1 51921
+ 2639 18920
+ 51922 51923
+ 51 51924
s 875
* 51926 5135
= 1 51927
= 51927 1
+ 51 18920
+ 51 2639
* 51930 51931
+ 51 3208
* 51933 18335
= 51934 1
+ 51922 18920
+ 51931 51936
* 5 50743
+ 51938 3208
+ 18335 51939
= 51940 1
+ 2639 51936
+ 51 51942
+ 5127 51939
+ 51 51944
= 51945 246
+ 51938 1
+ 5127 51947
+ 5127 1
+ 51938 51949
= 51948 51950
+ 3203 8
+ 5 18339
= 51952 51953
all 51954
spec 34 2639 5557
spec 51955 51922 51956
spec 51951 18920 51957
refl 51943
law 51959
subst 51946 51942 51924 51958 51960
+ 18335 1
+ 51 51949
= 51962 51963
spec 16818 2639 16819
spec 51964 51936 51965
subst 51941 51943 51925 51961 51966
* 51 51931
* 18920 51931
+ 51968 51969
* 51 18335
* 3208 18335
+ 51971 51972
= 51973 1
+ 51931 51969
+ 18335 51972
= 51976 51962
= 51972 1
+ 18920 51922
spec 18934 51922 18935
* 18920 2639
+ 51009 51981
* 3208 51
* 3208 5127
+ 51983 51984
= 51985 1
+ 18920 51981
+ 3208 51984
= 51988 18932
= 51984 1
* 1 51920
* 5 51991
* 5 50742
* 17 51993
= 51994 1
* 64 51920
spec 24838 51920 24840
* 59 51920
* 69 50742
* 1 50742
= 51999 52000
refl 51998
law 52002
subst 52001 59 64 24847 52003
= 1 51999
spec 84 51920 24857
subst 52005 51998 51992 52006 52003
subst 51995 51998 51996 52004 52007
subst 51995 51996 51922 51997 52008
* 17 2639
* 5 52010
* 127 5127
* 17 52012
= 52013 70
= 52012 1
* 2639 17
spec 34028 17 34029
* 70 17
* 163 127
= 52019 584
refl 52018
law 52021
subst 52020 70 2639 33669 52022
= 1 52019
spec 24854 17 34038
subst 52024 52018 52010 52025 52022
subst 52015 52018 52016 52023 52026
subst 52015 52016 51991 52017 52027
refl 52011
law 52029
subst 52014 52010 51991 52028 52030
spec 28589 2639 28590
subst 51990 52011 51992 52031 52032
subst 51990 51992 51922 52009 52033
refl 51987
law 52035
subst 51989 51981 51922 52034 52036
+ 1 51984
= 51985 52038
spec 53 18920 5557
refl 51982
law 52041
subst 52039 51009 18920 52040 52042
subst 51986 51987 51979 52037 52043
* 3208 246
+ 51983 28587
= 52045 52046
* 23810 8
+ 34020 28628
= 52048 52049
all 52050
spec 74 18920 5557
spec 52051 51 52052
spec 52047 2639 52053
subst 51978 51982 51979 52044 52054
subst 51978 51979 51936 51980 52055
refl 51975
law 52057
subst 51977 51969 51936 52056 52058
+ 1 51972
= 51973 52060
= 51971 1
* 51 2639
+ 23214 52063
* 51 5127
+ 23214 52065
= 52066 1
+ 51 52063
+ 51 52065
= 52069 246
spec 56 2639 5557
refl 52068
law 52072
subst 52070 52063 2639 52071 52073
+ 1 52065
= 52066 52075
refl 52064
law 52077
subst 52076 23214 51 23226 52078
subst 52067 52068 51931 52074 52079
spec 23233 2639 23239
subst 52062 52064 51931 52080 52081
refl 51970
law 52083
subst 52061 51968 51931 52082 52084
subst 51974 51975 51937 52059 52085
* 51933 1
+ 55 28587
= 52087 52088
spec 16564 18920 16565
spec 52089 51931 52090
subst 51935 51970 51937 52086 52091
subst 51935 51937 51925 51967 52092
* 51930 924
* 51933 5135
= 52095 52087
= 5135 1
+ 2639 51
+ 1 5127
= 51949 52099
spec 15 2639 5557
spec 52100 51 52101
s 2639
= 1 18338
= 18338 1
+ 2639 0
s 52106
= 18358 208
add0 2639
law 52109
refl 52107
law 52111
subst 52108 52106 2639 52110 52112
addS 2639 0
law 52114
subst 52105 52107 52103 52113 52115
refl 52098
law 52117
subst 52104 52098 52103 52116 52118
= 5135 208
refl 924
law 52121
subst 52120 70 2639 33669 52122
subst 52097 52103 52098 52119 52123
subst 52097 52098 51931 52102 52124
refl 52094
law 52126
subst 52096 924 51931 52125 52127
* 1 5135
= 51927 52129
= 51926 1
+ 18920 51
spec 18934 51 18935
s 18920
+ 3208 51
= 1 52135
= 52135 1
+ 18920 0
s 52138
s 25203
= 52140 208
add0 18920
law 52142
refl 52139
law 52144
subst 52141 52138 18920 52143 52145
addS 18920 0
law 52147
subst 52137 52139 52134 52146 52148
refl 52132
law 52150
subst 52136 52132 52134 52149 52151
= 51926 208
refl 929
law 52154
subst 52153 69 18920 18926 52155
subst 52131 52134 52132 52152 52156
subst 52131 52132 51930 52133 52157
refl 930
law 52159
subst 52130 929 51930 52158 52160
subst 51929 52094 51932 52128 52161
subst 51929 51932 51925 52093 52162
subst 51928 930 51925 52163 52160
+ 51924 51
+ 5127 3208
+ 51938 52166
+ 52167 51
= 52168 1
+ 51 51923
+ 51922 52170
+ 51938 246
+ 51 51947
= 52172 52173
* 17 50763
+ 52175 8
+ 52175 1
+ 5 52177
= 52176 52178
all 52179
spec 34 51922 5557
spec 52180 51 52181
spec 52174 51923 52182
+ 51923 51
+ 51922 52184
+ 52166 51
+ 51938 52186
= 52187 51947
= 52186 1
+ 2639 51930
+ 5127 246
= 52191 51963
spec 51955 51 51956
spec 52192 18920 52193
+ 2639 52132
+ 5127 52135
= 52196 51949
refl 52195
law 52198
subst 52197 52132 51930 52133 52199
+ 52166 1
+ 5127 18932
= 52201 52202
+ 3203 5
+ 52204 1
= 52205 51952
all 52206
spec 23 2639 5557
spec 52207 18920 52208
spec 52203 51 52209
subst 52189 52195 52190 52200 52210
subst 52189 52190 52170 52194 52211
refl 52185
law 52213
subst 52188 52184 52170 52212 52214
+ 52167 1
+ 51938 52201
= 52216 52217
+ 52175 5
+ 52219 1
= 52220 52176
all 52221
spec 23 51922 5557
spec 52222 51923 52223
spec 52218 51 52224
subst 52169 52185 52171 52215 52225
subst 52169 52171 51925 52183 52226
s 51924
= 1 52168
+ 51924 0
s 52230
+ 52167 0
s 52232
= 52233 208
add0 51924
law 52235
refl 52231
law 52237
subst 52234 52230 51924 52236 52238
addS 51924 0
law 52240
subst 52169 52231 52228 52239 52241
refl 52165
law 52243
subst 52229 52165 52228 52242 52244
= 51918 208
= 51917 1
* 1 18920
+ 52248 5
+ 1 52249
* 17 52250
+ 28584 17
+ 5 52252
* 127 52253
= 52254 1
* 17 52249
+ 70 52256
* 127 52252
+ 163 52258
= 52259 1
+ 2639 52256
+ 5127 52258
= 52262 51949
= 52258 1
* 17 52248
+ 52265 69
* 127 28584
+ 52267 875
= 52268 1
+ 51922 69
+ 51938 875
= 52271 51947
refl 52270
law 52273
subst 52272 69 18920 18926 52274
= 52268 19039
= 52267 1
* 17 18920
* 1 52278
* 5 51362
= 52280 59
= 51362 1
* 18920 17
spec 28589 17 28590
* 69 17
= 51368 584
refl 52285
law 52287
subst 52286 69 18920 18926 52288
= 1 51368
spec 28611 17 28617
subst 52290 52285 52278 52291 52288
subst 52282 52285 52283 52289 52292
subst 52282 52283 51921 52284 52293
refl 52279
law 52295
subst 52281 52278 51921 52294 52296
* 2639 18920
spec 34028 18920 34029
* 70 18920
* 163 3208
= 52301 33087
refl 52300
law 52303
subst 52302 70 2639 33669 52304
= 1 52301
spec 24854 18920 34038
subst 52306 52300 52265 52307 52304
subst 52277 52300 52298 52305 52308
subst 52277 52298 52279 52299 52309
subst 52277 52279 51922 52297 52310
refl 52266
law 52312
subst 52276 52265 51922 52311 52313
subst 52269 52270 51936 52275 52314
+ 28584 1
* 127 52316
+ 52267 821
= 52317 52318
spec 19052 52248 19053
spec 52319 5 52320
subst 52264 52266 51936 52315 52321
refl 52261
law 52323
subst 52263 52256 51936 52322 52324
+ 1 52258
= 52259 52326
refl 52257
law 52328
subst 52327 70 2639 33669 52329
subst 52260 52261 51942 52325 52330
spec 19052 1 19053
spec 45975 52249 52332
subst 52255 52257 51942 52331 52333
subst 52255 51942 51924 51958 52334
= 51917 821
= 51916 1
+ 52249 1
+ 52252 5
= 52339 1
+ 52248 13
+ 28584 8
+ 5 52316
= 52342 52343
* 17 23810
+ 52345 8
+ 52345 1
+ 5 52347
= 52346 52348
all 52349
spec 34 52248 5557
spec 52350 1 52351
spec 52344 5 52352
+ 52248 8
+ 28584 18
= 52355 52316
refl 52354
law 52357
subst 52356 8 13 14989 52358
+ 52252 1
+ 28584 25
= 52360 52361
+ 52345 5
+ 52363 1
= 52364 52346
all 52365
spec 23 52248 5557
spec 52366 5 52367
spec 52362 1 52368
subst 52340 52354 52341 52359 52369
subst 52340 52341 52250 52353 52370
= 51916 13
= 51915 1
* 5 51931
* 17 18335
= 52375 1
+ 5 52248
spec 14987 52248 14988
* 5 2639
+ 43357 52379
+ 19031 28607
= 52381 1
+ 5 52379
+ 17 28607
= 52384 25
= 28607 1
* 64 17
spec 24838 17 24840
* 59 17
= 27940 584
refl 52389
law 52391
subst 52390 59 64 24847 52392
= 1 27940
spec 84 17 24857
subst 52394 52389 52379 52395 52392
subst 52386 52389 52387 52393 52396
subst 52386 52387 52248 52388 52397
refl 52383
law 52399
subst 52385 52379 52248 52398 52400
+ 1 28607
= 52381 52402
refl 52380
law 52404
subst 52403 43357 5 38737 52405
subst 52382 52383 52377 52401 52406
spec 50226 2639 50227
subst 52376 52380 52377 52407 52408
subst 52376 52377 52249 52378 52409
= 51915 70
refl 925
law 52412
subst 52411 924 51931 52125 52413
subst 52373 52374 52249 52410 52414
refl 926
law 52416
subst 52372 925 52249 52415 52417
subst 52337 52338 52250 52371 52418
refl 927
law 52420
subst 52336 926 52250 52419 52421
subst 52247 52251 51924 52335 52422
refl 928
law 52424
subst 52246 927 51924 52423 52425
subst 51919 52228 52165 52245 52426
subst 51919 52165 51925 52227 52427
subst 51919 51925 930 52164 52428
gen 52429
gen 52430
gen 52431
mp 934 51914 52432
intro 52433
* 40602 5
* 48358 1
s 52436
= 52435 52437
imp 52438 89
all 52439
imp 52440 89
imp 52441 89
all 52442
imp 52443 89
= 58 262
imp 52445 89
all 52446
spec 49058 208 5557
spec 455 1 5557
mp 455 52448 52449
spec 26272 127 26277
+ 208 5
= 52452 17
spec 943 5 5557
+ 6 17
= 52455 1
+ 51 13
+ 183 5
= 1 52458
= 52458 1
+ 16786 5
= 52461 1
+ 51 18
= 52463 246
refl 16816
law 52465
subst 52464 8 13 14989 52466
+ 16786 1
= 52468 16789
spec 16818 5 16819
spec 52469 1 52470
subst 52462 16816 52457 52467 52471
= 52458 13
refl 7
law 52474
subst 52473 6 16544 17479 52475
subst 52460 16815 52457 52472 52476
subst 52459 7 52457 52477 52475
+ 246 5
spec 16818 1 16819
spec 16817 5 52480
= 52455 42
refl 52452
law 52483
subst 52482 208 246 16594 52484
subst 52456 52479 52457 52481 52485
subst 52456 52457 7 52478 52486
subst 52456 7 17 5557 52487
mp 52453 52454 52488
intro 52489
mp 945 52451 52490
mp 1909 52491 5557
mp 3048 52450 52492
* 49192 5
s 51837
= 52494 52495
imp 52496 89
all 52497
imp 52498 89
imp 52499 89
all 52500
imp 52501 89
* 40602 1
* 40601 40601
* 40601 52504
s 52505
= 52503 52506
imp 52507 89
all 52508
= 246 40601
imp 52510 89
all 52511
imp 52512 89
spec 873 902 5557
spec 43687 262 43688
mp 34870 52515 43690
mp 10681 52516 5557
mp 52513 52514 52517
* 263 537
s 52519
* 52520 5
s 51822
= 52521 52522
imp 52523 89
all 52524
imp 52525 89
imp 52526 89
all 52527
imp 52528 89
* 260 49191
* 29123 52530
+ 52531 5
* 49192 52532
= 52533 52495
imp 52534 89
all 52535
imp 52536 89
* 283 40601
* 3639 52538
+ 52539 1
spec 52527 52540 5557
* 40602 52540
* 48358 52539
s 52543
= 52542 52544
spec 52535 52539 5557
= 52533 1
* 40602 52539
+ 52548 52503
* 49192 52531
+ 52550 52494
= 52551 1
+ 52548 52506
* 49191 49191
* 49191 52554
s 52555
+ 52550 52556
= 52557 1
* 1019 52539
s 52559
+ 52548 52560
* 23143 52531
s 52562
+ 52550 52563
= 52564 1
+ 40602 1019
* 52566 52539
s 52567
+ 49192 23143
* 52569 52531
s 52570
* 1 52531
s 52572
= 52571 52573
= 1 48387
= 48387 1
+ 283 183
* 52577 399
s 52578
* 17006 485
s 52580
= 52581 1
+ 40601 1019
s 52583
= 1 52569
+ 49192 1
+ 49191 1
s 52587
= 52586 52588
spec 11 40601 5557
spec 52589 1019 52590
refl 52566
law 52592
subst 52585 52566 52584 52591 52593
= 52581 208
* 17006 1
+ 271 288
= 52596 52597
+ 263 5
* 52599 1
+ 43815 59
= 52600 52601
all 52602
spec 80 283 5557
spec 52603 183 52604
spec 52598 399 52605
refl 52579
law 52607
subst 52595 52578 52583 52606 52608
subst 52582 52584 52566 52594 52609
s 16570
= 48387 52611
s 1594
= 1 17006
addS 283 17
law 52615
refl 52577
law 52617
subst 52614 52577 52613 52616 52618
= 263 208
+ 260 127
= 1 52621
refl 1594
law 52623
subst 52622 1594 142 5557 52624
refl 260
law 52626
subst 52620 142 1594 52625 52627
subst 17079 52613 52577 52619 52628
refl 48358
law 52630
subst 52612 260 52577 52629 52631
subst 52576 52579 52566 52610 52632
subst 52575 48358 52566 52633 52631
refl 52568
law 52635
subst 52574 52566 48358 52634 52636
+ 52548 52559
s 52638
+ 52550 52562
s 52640
= 52641 208
= 1 52570
* 52569 1
* 49192 1
* 23143 1
+ 52645 52646
= 52644 52647
+ 52520 5
* 52649 1
* 52520 1
+ 52651 59
= 52650 52652
all 52653
spec 80 40602 5557
spec 52654 1019 52655
spec 52648 52539 52656
refl 52567
law 52658
subst 52643 52567 52638 52657 52659
refl 52639
law 52661
subst 52642 52638 52567 52660 52662
addS 52548 52559
law 52664
subst 52565 52639 52568 52663 52665
subst 52565 52568 52544 52637 52666
+ 52550 208
= 52557 52668
= 1 52562
= 52562 1
* 183 3639
* 399 52538
* 52672 52673
* 485 52530
* 1 52675
= 52676 52555
* 283 29123
= 1 52678
= 52678 1
* 283 655
* 260 48040
= 52682 271
refl 52681
law 52684
subst 52683 655 399 5557 52685
+ 28584 5127
+ 18920 52687
+ 5 52688
= 1 52682
= 52682 1
+ 5 18920
* 17020 52692
* 17019 50745
= 52694 1
+ 52692 52687
+ 50745 1
+ 17 18932
= 52697 52698
spec 9429 18920 9430
spec 52699 52687 52700
* 51 52692
* 127 52692
+ 52702 52703
* 51 50745
* 142 50745
+ 52705 52706
= 52707 1
+ 52692 52703
+ 50745 52706
= 52710 52697
= 52706 1
+ 5127 28584
spec 18341 28584 18342
* 127 18920
+ 163 52715
* 142 3208
+ 161 52717
= 52718 1
+ 5127 52715
+ 3203 52717
= 52721 18339
= 52717 1
* 5 875
* 17 3080
= 52725 70
refl 52724
law 52727
subst 52726 875 3208 25199 52728
* 5127 17
spec 33147 17 33148
* 163 17
* 161 127
= 52733 584
refl 52732
law 52735
subst 52734 163 5127 18347 52736
= 1 52733
spec 38291 17 38292
subst 52738 52732 52715 52739 52736
subst 52723 52732 52730 52737 52740
subst 52723 52730 52724 52731 52741
subst 52723 52724 28584 52729 52742
refl 52720
law 52744
subst 52722 52715 28584 52743 52745
+ 1 52717
= 52718 52747
refl 52716
law 52749
subst 52748 163 5127 18347 52750
subst 52719 52720 52713 52746 52751
* 142 25
+ 161 2306
= 52753 52754
spec 18516 5 18517
spec 52755 18920 52756
subst 52712 52716 52713 52752 52757
subst 52712 52713 52687 52714 52758
refl 52709
law 52760
subst 52711 52703 52687 52759 52761
+ 1 52706
= 52707 52763
= 52705 1
* 51 18920
+ 380 52766
+ 27902 51439
= 52768 1
+ 5 52766
+ 17 51439
= 52771 25
spec 56 18920 5557
refl 52770
law 52774
subst 52772 52766 18920 52773 52775
+ 1 51439
= 52768 52777
refl 52767
law 52779
subst 52778 380 5 41216 52780
subst 52769 52770 52692 52776 52781
spec 51459 18920 51460
subst 52765 52767 52692 52782 52783
refl 52704
law 52785
subst 52764 52702 52692 52784 52786
subst 52708 52709 52696 52762 52787
spec 41223 52692 41224
subst 52695 52704 52696 52788 52789
subst 52695 52696 52689 52701 52790
* 17020 655
* 17019 48040
= 52793 41221
= 48040 1
* 16786 5
* 17020 17
= 52797 1
+ 380 69
+ 27902 875
= 52800 1
+ 5 69
+ 17 875
= 52803 25
refl 52802
law 52805
subst 52804 69 18920 18926 52806
= 52800 19039
refl 52799
law 52809
subst 52808 380 5 41216 52810
subst 52801 52802 52692 52807 52811
spec 23248 5 23249
subst 52798 52799 52692 52812 52813
= 48040 2639
refl 655
law 52816
subst 52815 183 16786 17526 52817
subst 52795 52796 52692 52814 52818
refl 52792
law 52820
subst 52794 655 52692 52819 52821
* 1 48040
= 52682 52823
subst 52824 283 17020 17073 52685
subst 52691 52792 52693 52822 52825
subst 52691 52693 52689 52791 52826
subst 52690 52681 52689 52827 52685
* 16786 41200
+ 17 3203
* 17020 52830
= 52831 1
+ 18920 28584
+ 41200 52833
+ 3208 52345
+ 52830 52835
= 52836 1
+ 5127 52833
+ 5 52838
+ 3203 52835
+ 17 52840
= 52841 25
= 52840 1
+ 18920 52713
+ 3203 52345
+ 3208 52845
= 52846 18932
refl 52844
law 52848
subst 52847 52713 52687 52714 52849
+ 3203 18932
+ 3208 18339
= 52851 52852
+ 2226 8
+ 2226 1
+ 5 52855
= 52854 52856
all 52857
spec 34 5127 5557
spec 52858 18920 52859
spec 52853 28584 52860
subst 52843 52844 52688 52850 52861
refl 52839
law 52863
subst 52842 52838 52688 52862 52864
+ 52830 1
+ 17 18339
= 52866 52867
spec 9429 5127 9430
spec 52868 52833 52869
subst 52837 52839 52689 52865 52870
* 51 41200
* 17 41200
+ 52872 52873
* 51 52830
* 127 52830
+ 52875 52876
= 52877 1
+ 41200 52873
+ 52830 52876
= 52880 52866
= 52876 1
+ 69 28607
+ 875 28608
= 52884 1
+ 18920 28607
+ 3208 28608
= 52887 18932
refl 52886
law 52889
subst 52888 28607 28584 28621 52890
+ 1 28608
= 52884 52892
refl 52883
law 52894
subst 52893 69 18920 18926 52895
subst 52885 52886 52833 52891 52896
* 127 25
+ 875 821
= 52898 52899
spec 19052 5 19053
spec 52900 5127 52901
subst 52882 52883 52833 52897 52902
refl 52879
law 52904
subst 52881 52873 52833 52903 52905
+ 1 52876
= 52877 52907
= 52875 1
+ 380 52065
* 51 3203
+ 27902 52911
= 52912 1
+ 5 52065
+ 17 52911
= 52915 25
spec 56 5127 5557
refl 52914
law 52918
subst 52916 52065 5127 52917 52919
+ 1 52911
= 52912 52921
refl 52910
law 52923
subst 52922 380 5 41216 52924
subst 52913 52914 41200 52920 52925
spec 51459 5127 51460
subst 52909 52910 41200 52926 52927
refl 52874
law 52929
subst 52908 52872 41200 52928 52930
subst 52878 52879 52834 52906 52931
spec 23248 41200 23249
subst 52832 52874 52834 52932 52933
subst 52832 52834 52689 52871 52934
* 16786 3639
* 17020 29123
= 52937 23246
refl 52936
law 52939
subst 52938 3639 41200 41231 52940
* 1 29123
= 52678 52942
refl 52672
law 52944
subst 52943 183 16786 17526 52945
subst 52680 52936 52829 52941 52946
subst 52680 52829 52689 52935 52947
subst 52680 52689 52681 52828 52948
subst 52680 52681 40601 52686 52949
subst 52679 52672 40601 52950 52945
* 49191 1
= 52952 52555
= 1 52675
= 52675 1
* 399 283
* 52956 40601
* 485 260
* 52958 49191
* 1 49191
= 52959 52960
spec 16611 283 16612
refl 52957
law 52963
subst 52961 52956 40601 52962 52964
= 1 52959
* 52958 1
* 485 271
= 52967 52968
spec 31022 283 31023
spec 52969 40601 52970
subst 52966 52957 52673 52971 52964
subst 52955 52957 52504 52965 52972
refl 52673
law 52974
subst 52954 52673 52504 52973 52975
refl 52505
law 52977
subst 52953 52504 52673 52976 52978
subst 52677 40601 52672 52951 52979
* 29123 1
* 23143 52981
* 52678 3350
= 52982 52983
* 48342 59
* 268 5515
= 52985 52986
all 52987
* 44275 59
* 557 70
= 52989 52990
all 52991
all 52992
spec 881 183 5557
spec 52993 399 52994
spec 52988 3639 52995
spec 52984 52538 52996
subst 52671 52674 52505 52980 52997
refl 52559
law 52999
subst 52670 52559 52505 52998 53000
refl 52553
law 53002
subst 52669 52505 52559 53001 53003
subst 52558 52561 52544 52667 53004
+ 52550 1
= 52551 53006
refl 52549
law 53008
subst 53007 52503 52506 5557 53009
subst 52552 52553 52544 53005 53010
+ 52531 1
* 49192 53012
+ 52550 52645
= 53013 53014
* 52520 8
+ 52521 52651
= 53016 53017
all 53018
spec 74 40602 5557
spec 53019 52539 53020
spec 53015 1 53021
subst 52547 52549 52544 53011 53022
mp 52545 52546 53023
intro 53024
mp 52537 52541 53025
intro 53026
mp 52529 5557 53027
intro 53028
gen 53029
mp 52509 52518 53030
intro 53031
dne 53032
mp 52502 5557 53033
intro 53034
gen 53035
mp 52447 52493 53036
intro 53037
dne 53038
mp 52444 5557 53039
intro 53040
gen 53041
mp 255 5557 53042
intro 53043
dne 53044
intro 53045
intro 53046
intro 53047
intro 53048
gen 53049
gen 53050
gen 53051
gen 53052
mp 923 52434 53053
intro 53054
* 3080 69
= 53056 1
* 127 83
* 127 69
* 142 53059
= 53060 1
* 127 24837
* 161 163
= 1 53063
spec 38291 70 38292
refl 877
law 53066
subst 53064 877 53062 53065 53067
= 53060 2306
= 53059 1
= 1 28622
= 28622 1
= 28622 70
refl 24837
law 53074
subst 53073 70 2639 33669 53075
subst 53072 52379 52248 52398 53076
subst 53071 24837 52248 53077 53075
* 17 64
= 52715 1
= 52724 59
refl 3447
law 53082
subst 53081 69 18920 18926 53083
* 2639 5
spec 34028 5 34029
* 70 5
= 52732 2639
refl 53087
law 53089
subst 53088 70 2639 33669 53090
= 1 52732
spec 24854 5 34038
subst 53092 53087 53079 53093 53090
subst 53080 53087 53085 53091 53094
subst 53080 53085 3447 53086 53095
subst 53080 3447 52248 53084 53096
= 53059 821
refl 83
law 53099
subst 53098 59 64 24847 53100
subst 53070 53079 52248 53097 53101
subst 53070 52248 24837 53078 53102
refl 53058
law 53104
subst 53069 83 24837 53103 53105
subst 53061 53062 877 53068 53106
spec 51376 59 51377
subst 53057 53058 877 53107 53108
gen 53109
gen 53110
gen 53111
gen 53112
mp 882 53055 53113
intro 53114
* 17 51920
s 53116
= 1542 53117
imp 53118 89
all 53119
imp 53120 89
s 59
* 6 53122
= 53123 868
spec 53119 53122 5557
s 64
* 208 53126
* 1 1
* 1 53128
s 53129
= 53127 53130
* 6 5
s 53132
* 16478 53133
= 53134 1
+ 53128 53129
+ 53128 53136
+ 53128 53137
+ 1 53138
+ 1 53139
+ 1 53140
+ 51 53141
+ 51 53142
* 208 208
* 208 53144
s 53145
* 6 6
* 6 53147
s 53148
= 1 53149
= 53149 1
+ 53142 51
+ 866 867
+ 866 53153
+ 866 53154
+ 5 53155
+ 5 53156
+ 5 53157
+ 51 53158
+ 53159 51
= 53160 1
+ 53141 51
+ 51 53162
+ 53158 51
+ 51 53164
= 53165 246
= 53164 1
+ 51 53140
+ 1 53168
spec 21349 53140 21351
+ 53140 51
+ 1 53171
+ 53157 51
+ 5 53173
= 53174 8
= 53173 1
+ 51 53139
+ 1 53177
spec 21349 53139 21351
+ 53139 51
+ 1 53180
+ 53156 51
+ 5 53182
= 53183 8
= 53182 1
+ 51 53138
+ 1 53186
spec 21349 53138 21351
+ 53138 51
+ 1 53189
+ 53155 51
+ 5 53191
= 53192 8
= 53191 1
+ 51 53137
+ 53128 53195
+ 866 246
+ 866 1
+ 51 53198
= 53197 53199
+ 51920 8
+ 51920 1
+ 5 53202
= 53201 53203
all 53204
spec 34 53128 5557
spec 53205 51 53206
spec 53200 53137 53207
+ 53137 51
+ 53128 53209
+ 53154 51
+ 866 53211
= 53212 53198
= 53211 1
+ 51 53136
+ 53128 53215
spec 53200 53136 53207
+ 53136 51
+ 53128 53218
+ 53153 51
+ 866 53220
= 53221 53198
= 53220 1
+ 51 53129
+ 53128 53224
spec 53200 53129 53207
+ 53129 51
+ 53128 53227
+ 867 51
+ 866 53229
= 53230 53198
+ 867 1
+ 1 867
= 53232 53233
spec 15 53129 5557
spec 53234 51 53235
refl 53228
law 53237
subst 53231 53227 53224 53236 53238
+ 53153 1
+ 866 53232
= 53240 53241
+ 51920 5
+ 53243 1
= 53244 53201
all 53245
spec 23 53128 5557
spec 53246 53129 53247
spec 53242 51 53248
subst 53223 53228 53225 53239 53249
subst 53223 53225 53215 53226 53250
refl 53219
law 53252
subst 53222 53218 53215 53251 53253
+ 53154 1
+ 866 53240
= 53255 53256
spec 53246 53136 53247
spec 53257 51 53258
subst 53214 53219 53216 53254 53259
subst 53214 53216 53195 53217 53260
refl 53210
law 53262
subst 53213 53209 53195 53261 53263
+ 53155 1
+ 866 53255
= 53265 53266
spec 53246 53137 53247
spec 53267 51 53268
subst 53194 53210 53196 53264 53269
subst 53194 53196 53186 53208 53270
refl 53190
law 53272
subst 53193 53189 53186 53271 53273
+ 53156 1
+ 5 53265
= 53275 53276
spec 22 53138 14976
spec 53277 51 53278
subst 53185 53190 53187 53274 53279
subst 53185 53187 53177 53188 53280
refl 53181
law 53282
subst 53184 53180 53177 53281 53283
+ 53157 1
+ 5 53275
= 53285 53286
spec 22 53139 14976
spec 53287 51 53288
subst 53176 53181 53178 53284 53289
subst 53176 53178 53168 53179 53290
refl 53172
law 53292
subst 53175 53171 53168 53291 53293
+ 53158 1
+ 5 53285
= 53295 53296
spec 22 53140 14976
spec 53297 51 53298
subst 53167 53172 53169 53294 53299
subst 53167 53169 53142 53170 53300
refl 53163
law 53302
subst 53166 53162 53142 53301 53303
+ 53159 1
+ 51 53295
= 53305 53306
spec 16818 53141 16819
spec 53307 51 53308
subst 53161 53163 53143 53304 53309
s 53142
= 1 53160
+ 53142 0
s 53313
+ 53159 0
s 53315
= 53316 208
add0 53142
law 53318
refl 53314
law 53320
subst 53317 53313 53142 53319 53321
addS 53142 0
law 53323
subst 53161 53314 53311 53322 53324
refl 53152
law 53326
subst 53312 53152 53311 53325 53327
= 53149 208
= 53148 1
+ 1 53128
+ 1 53331
+ 51 53332
* 246 53333
+ 5 866
+ 5 53335
+ 51 53336
* 16544 53337
= 53338 1
+ 1 53137
+ 53333 53340
+ 5 53154
+ 53337 53342
= 53343 1
+ 53332 53340
+ 51 53345
+ 53336 53342
+ 51 53347
= 53348 246
= 53347 1
+ 53331 53340
+ 1 53351
+ 53335 53342
+ 5 53353
= 53354 8
= 53353 1
+ 53128 53340
+ 1 53357
+ 866 53342
+ 5 53359
= 53360 8
+ 866 8
+ 5 53198
= 53362 53363
spec 53205 1 53206
spec 53364 53137 53365
refl 53358
law 53367
subst 53361 53357 53139 53366 53368
+ 53335 1
= 53370 53363
spec 22 53128 14976
spec 53371 53340 53372
subst 53356 53358 53140 53369 53373
refl 53352
law 53375
subst 53355 53351 53140 53374 53376
+ 53336 1
+ 5 53370
= 53378 53379
spec 22 53331 14976
spec 53380 53340 53381
subst 53350 53352 53141 53377 53382
refl 53346
law 53384
subst 53349 53345 53141 53383 53385
+ 53337 1
+ 51 53378
= 53387 53388
spec 16818 53332 16819
spec 53389 53340 53390
subst 53344 53346 53142 53386 53391
* 51 53333
* 1 53333
+ 53393 53394
* 51 53337
* 5 53337
+ 53396 53397
= 53398 1
+ 53333 53394
+ 53337 53397
= 53401 53387
= 53397 1
* 1 53332
+ 52 53404
* 5 53336
+ 43357 53406
= 53407 1
+ 1 53404
+ 5 53406
= 53410 8
= 53406 1
* 1 53331
+ 53128 53413
* 5 53335
+ 866 53415
= 53416 53198
* 5 8
+ 866 59
= 53418 53419
spec 73 1 50247
spec 53420 53128 53421
refl 53414
law 53423
subst 53417 53413 53136 53422 53424
spec 53420 53331 53421
subst 53412 53414 53137 53425 53426
refl 53409
law 53428
subst 53411 53404 53137 53427 53429
+ 1 53406
= 53407 53431
refl 53405
law 53433
subst 53432 52 1 28930 53434
subst 53408 53409 53340 53430 53435
spec 50261 53332 50262
subst 53403 53405 53340 53436 53437
refl 53400
law 53439
subst 53402 53394 53340 53438 53440
+ 1 53397
= 53398 53442
= 53396 1
* 51 53332
+ 23214 53445
* 51 53336
+ 23214 53447
= 53448 1
+ 51 53445
+ 51 53447
= 53451 246
= 53447 1
* 51 53331
+ 55 53454
* 51 53335
+ 380 53456
= 53457 1
+ 1 53454
+ 5 53456
= 53460 8
= 53456 1
* 51 53128
+ 55 53463
* 51 866
+ 380 53465
= 53466 1
+ 1 53463
+ 5 53465
= 53469 8
spec 56 53128 5557
refl 53468
law 53472
subst 53470 53463 53128 53471 53473
+ 1 53465
= 53466 53475
refl 53464
law 53477
subst 53476 55 1 23809 53478
subst 53467 53468 53331 53474 53479
spec 23237 1 23238
spec 23236 53128 53481
subst 53462 53464 53331 53480 53482
refl 53459
law 53484
subst 53461 53454 53331 53483 53485
+ 1 53456
= 53457 53487
refl 53455
law 53489
subst 53488 55 1 23809 53490
subst 53458 53459 53332 53486 53491
spec 23236 53331 53481
subst 53453 53455 53332 53492 53493
refl 53450
law 53495
subst 53452 53445 53332 53494 53496
+ 1 53447
= 53448 53498
refl 53446
law 53500
subst 53499 23214 51 23226 53501
subst 53449 53450 53333 53497 53502
spec 23233 53332 23239
subst 53444 53446 53333 53503 53504
refl 53395
law 53506
subst 53443 53393 53333 53505 53507
subst 53399 53400 53341 53441 53508
spec 16563 53333 16566
subst 53339 53395 53341 53509 53510
subst 53339 53341 53142 53392 53511
* 246 53144
* 16544 53147
= 53514 16561
= 53147 1
* 246 246
* 16544 16544
= 53518 1
+ 246 53331
spec 16817 53331 52480
* 1 246
+ 23231 53522
* 51 16544
* 5 16544
+ 53524 53525
= 53526 1
+ 246 53522
+ 16544 53525
= 53529 16815
= 53525 1
+ 52 53128
+ 43357 866
+ 1 866
= 53533 53534
refl 53532
law 53536
subst 53535 52 1 28930 53537
spec 50261 1 50262
subst 53531 53532 53331 53538 53539
refl 53528
law 53541
subst 53530 53522 53331 53540 53542
+ 1 53525
= 53526 53544
= 53524 1
+ 23214 380
= 53547 1
+ 51 55
+ 51 380
= 53550 246
refl 53549
law 53552
subst 53551 55 1 23809 53553
+ 1 380
= 53547 53555
refl 23232
law 53557
subst 53556 23214 51 23226 53558
subst 53548 53549 246 53554 53559
spec 23233 1 23239
subst 53546 23232 246 53560 53561
refl 53523
law 53563
subst 53545 23231 246 53562 53564
subst 53527 53528 53520 53543 53565
spec 16563 246 16566
subst 53519 53523 53520 53566 53567
subst 53519 53520 53333 53521 53568
* 246 208
* 16544 6
= 53571 16561
refl 53570
law 53573
subst 53572 208 246 16594 53574
* 1 6
= 53147 53576
refl 53144
law 53578
subst 53577 208 246 16594 53579
subst 53516 53570 53517 53575 53580
subst 53516 53517 53333 53569 53581
refl 53513
law 53583
subst 53515 53144 53333 53582 53584
* 1 53147
= 53148 53586
refl 53145
law 53588
subst 53587 208 246 16594 53589
subst 53330 53513 53334 53585 53590
subst 53330 53334 53142 53512 53591
refl 53146
law 53593
subst 53329 53145 53142 53592 53594
subst 53151 53311 53152 53328 53595
subst 53151 53152 53143 53310 53596
subst 53150 53146 53143 53597 53594
+ 51 246
+ 51 53331
* 53599 53600
+ 51 16544
+ 51 53335
* 53602 53603
= 53604 1
+ 1 53340
+ 51 53606
+ 53600 53607
+ 5 53342
+ 51 53609
+ 53603 53610
= 53611 1
+ 53331 53607
+ 51 53613
+ 53335 53610
+ 51 53615
= 53616 246
= 53615 1
+ 53128 53607
+ 1 53619
+ 866 53610
+ 5 53621
= 53622 8
= 53621 1
+ 53128 53606
+ 51 53625
+ 866 53609
+ 51 53627
= 53628 246
= 53627 1
spec 53364 53340 53365
subst 53630 53358 53140 53369 53631
refl 53626
law 53633
subst 53629 53625 53140 53632 53634
spec 53200 53606 53207
subst 53624 53626 53168 53635 53636
refl 53620
law 53638
subst 53623 53619 53168 53637 53639
spec 53371 53607 53372
subst 53618 53620 53169 53640 53641
subst 53618 53169 53142 53170 53642
refl 53614
law 53644
subst 53617 53613 53142 53643 53645
+ 53603 1
+ 51 53370
= 53647 53648
spec 16818 53331 16819
spec 53649 53607 53650
subst 53612 53614 53143 53646 53651
* 51 53600
* 246 53600
+ 53653 53654
* 51 53603
* 16544 53603
+ 53656 53657
= 53658 1
+ 53600 53654
+ 53603 53657
= 53661 53647
= 53657 1
+ 1 53136
+ 53600 53664
+ 5 53153
+ 53603 53666
= 53667 1
+ 53331 53664
+ 51 53669
+ 53335 53666
+ 51 53671
= 53672 246
= 53671 1
+ 53128 53664
+ 1 53675
+ 866 53666
+ 5 53677
= 53678 8
spec 53364 53136 53365
refl 53676
law 53681
subst 53679 53675 53340 53680 53682
spec 53371 53664 53372
subst 53674 53676 53606 53683 53684
refl 53670
law 53686
subst 53673 53669 53606 53685 53687
spec 53649 53664 53650
subst 53668 53670 53607 53688 53689
* 1 53600
+ 53653 53691
* 5 53603
+ 53656 53693
= 53694 1
+ 53600 53691
+ 53603 53693
= 53697 53647
= 53693 1
+ 52 53413
+ 43357 53415
= 53701 1
+ 1 53413
+ 5 53415
= 53704 8
refl 53703
law 53706
subst 53705 53413 53136 53422 53707
+ 1 53415
= 53701 53709
refl 53700
law 53711
subst 53710 52 1 28930 53712
subst 53702 53703 53664 53708 53713
spec 50261 53331 50262
subst 53699 53700 53664 53714 53715
refl 53696
law 53717
subst 53698 53691 53664 53716 53718
+ 1 53693
= 53694 53720
= 53656 1
+ 23214 53454
+ 23214 53456
= 53724 1
+ 51 53454
+ 51 53456
= 53727 246
refl 53726
law 53729
subst 53728 53454 53331 53483 53730
= 53724 53487
refl 53723
law 53733
subst 53732 23214 51 23226 53734
subst 53725 53726 53600 53731 53735
spec 23233 53331 23239
subst 53722 53723 53600 53736 53737
refl 53692
law 53739
subst 53721 53653 53600 53738 53740
subst 53695 53696 53665 53719 53741
spec 16563 53600 16566
subst 53663 53692 53665 53742 53743
subst 53663 53665 53607 53690 53744
refl 53660
law 53746
subst 53662 53654 53607 53745 53747
+ 1 53657
= 53658 53749
refl 53655
law 53751
subst 53750 53653 53600 53738 53752
subst 53659 53660 53608 53748 53753
* 53602 1
+ 55 16561
= 53755 53756
spec 16564 246 16565
spec 53757 53600 53758
subst 53605 53655 53608 53754 53759
subst 53605 53608 53143 53652 53760
* 208 1
s 53762
* 53599 53763
* 53602 53133
= 53765 53755
= 53133 1
+ 53331 51
+ 53335 51
= 53769 1
+ 51 53128
+ 1 53771
spec 21349 53128 21351
+ 53128 51
+ 1 53774
+ 866 51
+ 5 53776
= 53777 8
= 53198 53534
spec 15 53128 5557
spec 53779 51 53780
refl 53775
law 53782
subst 53778 53774 53771 53781 53783
spec 53371 51 53372
subst 53770 53775 53772 53784 53785
subst 53770 53772 53600 53773 53786
s 53331
= 1 53769
+ 53331 0
s 53790
+ 53335 0
s 53792
= 53793 208
add0 53331
law 53795
refl 53791
law 53797
subst 53794 53790 53331 53796 53798
addS 53331 0
law 53800
subst 53770 53791 53788 53799 53801
refl 53768
law 53803
subst 53789 53768 53788 53802 53804
= 53133 208
= 53132 1
* 246 1
* 16544 5
= 53809 1
+ 55 53128
+ 380 866
= 53812 53534
refl 53811
law 53814
subst 53813 55 1 23809 53815
spec 16563 1 16566
subst 53810 53811 53331 53816 53817
= 53132 64
refl 53762
law 53820
subst 53819 208 246 16594 53821
subst 53807 53808 53331 53818 53822
refl 53763
law 53824
subst 53806 53762 53331 53823 53825
subst 53767 53788 53768 53805 53826
subst 53767 53768 53600 53787 53827
refl 53764
law 53829
subst 53766 53763 53600 53828 53830
* 1 53133
= 53134 53832
s 208
= 16478 1
+ 246 51
+ 16544 51
= 53837 1
+ 51 4744
+ 51 16575
= 53840 246
refl 53839
law 53842
subst 53841 4744 246 16574 53843
spec 16817 51 52480
subst 53838 53839 53599 53844 53845
s 246
= 1 53837
+ 246 0
s 53849
+ 16544 0
s 53851
= 53852 208
add0 246
law 53854
refl 53850
law 53856
subst 53853 53849 246 53855 53857
addS 246 0
law 53859
subst 53838 53850 53847 53858 53860
refl 53836
law 53862
subst 53848 53836 53847 53861 53863
= 16478 208
refl 53834
law 53866
subst 53865 208 246 16594 53867
subst 53835 53847 53836 53864 53868
subst 53835 53836 53599 53846 53869
* 53834 53763
refl 53871
law 53872
subst 53833 53834 53599 53870 53873
subst 53135 53764 53601 53831 53874
subst 53135 53601 53143 53761 53875
subst 53135 53143 53146 53598 53876
subst 53131 208 5 36839 53877
mp 53124 53125 53878
intro 53879
mp 53121 5557 53880
intro 53881
gen 53882
mp 211 36832 53883
intro 53884
dne 53885
intro 53886
gen 53887
mp 874 53115 53888
intro 53889
imp 42308 851
imp 250 53891
all 53892
imp 53893 855
imp 53894 89
imp 53895 89
imp 250 53896
imp 53897 89
imp 53898 89
all 53899
imp 53900 89
imp 863 53901
all 53902
imp 2842 851
imp 250 53904
all 53905
imp 53906 215
imp 53907 89
imp 53908 89
imp 250 53909
imp 53910 89
imp 53911 89
all 53912
imp 53913 89
ind 863
= 59 183
imp 53916 89
all 53917
imp 53918 89
imp 2842 53919
imp 250 53920
all 53921
imp 117 89
imp 53922 53923
imp 53924 89
imp 53925 89
imp 455 53926
imp 53927 89
spec 53912 208 5557
mp 455 5557 52449
= 246 0
imp 53931 89
all 53932
imp 53933 89
spec 196 0 5557
spec 5624 1 5625
spec 5623 0 53936
mp 250 53937 5557
mp 2842 53938 5557
mp 53934 53935 53939
intro 53940
dne 53941
intro 53942
intro 53943
gen 53944
mp 53922 5557 53945
mp 117 53946 49559
intro 53947
mp 53925 53930 53948
intro 53949
mp 53928 53929 53950
intro 53951
mp 53914 53915 53952
= 8 260
imp 53954 89
all 53955
imp 53956 89
imp 53957 851
imp 250 53958
all 53959
imp 1066 89
imp 53960 53961
imp 53962 89
imp 53963 89
imp 250 53964
imp 53965 89
imp 53966 89
all 53967
imp 53968 89
* 5 183
= 246 53970
imp 53971 89
all 53972
imp 53973 89
* 17 283
= 59 53975
imp 53976 89
all 53977
imp 53978 89
imp 42308 53979
imp 250 53980
all 53981
= 128 53970
imp 53983 89
all 53984
imp 53985 89
imp 53986 89
imp 53982 53987
imp 53988 89
imp 53989 89
imp 53974 53990
imp 53991 89
spec 53967 53576 5557
spec 606 1 5557
spec 605 6 53994
mp 250 53995 5557
spec 455 5 5557
mp 35188 53996 53997
mp 53974 5557 53998
= 1 183
imp 54000 89
spec 33571 183 33573
imp 890 938
imp 250 54003
spec 54004 1 5557
mp 250 54005 5557
spec 834 17 16476
spec 224 183 51802
mp 42308 54008 5557
mp 54001 54009 5557
mp 300 54007 54010
mp 847 54006 54011
mp 851 54002 54012
mp 53979 5557 54013
intro 54014
= 64 53970
spec 53977 5 5557
= 2639 53975
subst 4882 1 183 5557 9063
= 288 31272
spec 66 183 5557
spec 54020 5 54021
subst 54018 183 1 54019 54022
mp 54016 54017 54023
intro 54024
mp 53979 5557 54025
intro 54026
mp 54001 54015 54027
intro 54028
dne 54029
intro 54030
intro 54031
gen 54032
mp 53982 5557 54033
= 8 53970
imp 54035 89
all 54036
imp 54037 89
spec 29063 1 29064
spec 49717 53576 54039
mp 136 54040 5557
spec 842 1 5557
spec 841 6 54042
mp 35188 54043 53997
mp 54038 54041 54044
mp 53986 54034 54045
intro 54046
mp 53989 53999 54047
intro 54048
mp 53992 53993 54049
intro 54050
intro 54051
mp 136 5557 5557
intro 54053
intro 54054
mp 856 5557 54055
intro 54056
dne 54057
mp 136 54052 54058
intro 54059
mp 854 5557 5557
intro 54061
intro 54062
mp 856 5557 54063
intro 54064
dne 54065
mp 854 54060 54066
intro 54067
mp 857 5557 5557
intro 54069
intro 54070
mp 859 5557 54071
intro 54072
dne 54073
mp 857 54068 54074
intro 54075
mp 859 5557 48927
intro 54077
dne 54078
mp 250 54076 54079
intro 54080
mp 860 54081 5557
mp 53969 5557 54082
intro 54083
gen 54084
mp 862 5557 54085
intro 54086
dne 54087
intro 54088
gen 54089
mp 53903 53953 54090
gen 54091
mp 865 53890 54092
intro 54093
+ 19031 1
= 54095 69
imp 54096 89
all 54097
imp 54098 89
= 25 19031
imp 54100 89
all 54101
imp 54102 89
= 128 18492
imp 54104 89
all 54105
imp 54106 89
+ 18492 1
= 54108 5
imp 54109 89
all 54110
imp 54111 89
imp 54112 136
imp 54107 54113
spec 49718 43357 49719
spec 54114 59 54115
= 5 43357
imp 3095 136
spec 125 5 5557
spec 54118 43357 54119
= 1 19031
refl 43357
law 54122
subst 54121 43357 5 38737 54123
mp 54117 54120 54124
mp 54103 54116 54125
= 54108 163
imp 54127 89
all 54128
imp 54129 89
imp 250 54130
imp 18737 54131
all 18743
spec 17926 5 17927
spec 54133 51 54134
spec 54132 1 54135
mp 34075 54136 34093
mp 250 54137 5557
mp 54099 54126 54138
intro 54139
gen 54140
gen 54141
mp 843 54094 54142
intro 54143
+ 16793 1
= 54145 16575
imp 54146 89
all 54147
imp 54148 89
= 23328 18
imp 54150 89
all 54151
imp 54152 89
imp 54153 2603
all 54154
spec 181 5 5557
spec 54155 1 54156
spec 179 51 54157
= 184 16575
imp 54159 89
all 54160
imp 54161 89
= 54145 183
imp 54163 89
all 54164
imp 54165 89
+ 16795 1
= 54167 283
imp 54168 89
all 54169
imp 54170 89
= 54167 5
imp 54172 89
all 54173
imp 54174 89
imp 18560 54175
imp 54171 54176
+ 17058 1
= 54178 17
imp 54179 89
all 54180
imp 54181 89
= 54178 5
imp 54183 89
all 54184
imp 54185 89
imp 123 54186
imp 54182 54187
all 54188
spec 140 16575 5557
spec 54189 6 54190
spec 54177 4744 54191
= 16575 6
imp 17464 54175
spec 125 16575 5557
spec 54194 6 54195
refl 6
law 54197
subst 54000 6 16544 17479 54198
subst 17464 16544 6 54199 17462
mp 54193 54196 54200
mp 54166 54192 54201
= 7 16575
imp 54203 89
all 54204
imp 54205 89
imp 201 18560
imp 34924 54207
spec 41468 208 41469
spec 54208 4744 54209
mp 188 54210 5557
= 208 4744
spec 39812 4744 39813
subst 16576 4744 246 16574 16592
subst 16572 246 4744 54214 16594
mp 54212 54213 54215
mp 54206 54211 54216
mp 54162 54202 54217
mp 54149 54158 54218
intro 54219
gen 54220
gen 54221
mp 836 54144 54222
intro 54223
= 2306 875
imp 54225 89
all 54226
imp 54227 89
* 127 64
= 54229 69
spec 54226 64 5557
* 142 18920
= 54232 1
* 821 5
* 2986 17
= 54235 2639
refl 54234
law 54237
subst 54236 821 17 5557 54238
= 1 54235
spec 28614 5 33136
subst 54240 54234 54229 54241 54238
subst 54233 54234 69 54239 54242
mp 54230 54231 54243
intro 54244
mp 54228 5557 54245
intro 54246
gen 54247
mp 824 5557 54248
intro 54249
dne 54250
intro 54251
gen 54252
gen 54253
gen 54254
mp 833 54224 54255
intro 54256
= 51 662
imp 54258 89
all 54259
imp 54260 89
imp 54261 89
imp 661 54262
imp 54263 89
imp 41298 54264
imp 398 54265
all 54266
all 54267
imp 54268 41317
imp 54269 89
imp 54270 89
imp 41291 54271
imp 54272 89
imp 54273 89
all 54274
imp 54275 89
spec 818 51 5557
= 657 41358
imp 54278 89
all 54279
imp 54280 89
+ 41363 655
= 51 54282
imp 54283 89
all 54284
imp 54285 89
imp 54286 89
imp 54281 54287
imp 54288 89
imp 41355 54289
imp 398 54290
all 54291
all 54292
imp 54293 41376
imp 54294 89
imp 54295 89
imp 41340 54296
imp 54297 89
spec 54274 51 5557
mp 54293 5557 41481
mp 41340 54300 41449
intro 54301
mp 54295 41450 54302
intro 54303
mp 54298 54299 54304
intro 54305
mp 54276 54277 54306
intro 54307
mp 820 54257 54308
intro 54309
mp 647 5557 27885
spec 41468 1 41469
spec 26274 5 54312
mp 201 54313 5557
mp 219 54314 5557
mp 41454 41455 54315
intro 54316
dne 54317
intro 54318
mp 799 54311 54319
intro 54320
intro 54321
gen 54322
gen 54323
mp 805 54310 54324
intro 54325
imp 532 250
all 54327
imp 642 54328
all 54329
imp 447 250
all 54331
ind 642
imp 39260 448
spec 450 5 5557
spec 54334 1 54335
mp 447 54336 5557
subst 4882 1 51 54337 9063
spec 107 51 5557
subst 250 51 1 54338 54339
intro 54340
gen 54341
mp 54332 54333 54342
= 5 4537
imp 54344 89
imp 3956 54345
imp 54346 89
imp 54347 89
all 54348
imp 54349 89
imp 5126 54350
imp 38781 89
imp 38608 54352
all 54353
spec 594 17 5557
spec 54354 5 54355
spec 54351 1 54356
mp 532 54357 5557
mp 585 5557 5557
intro 54359
intro 54360
mp 587 5557 54361
intro 54362
dne 54363
subst 2336 5 584 54364 6457
spec 605 127 53994
imp 3956 250
spec 54367 1 5557
mp 583 5557 5557
intro 54369
intro 54370
mp 587 5557 54371
intro 54372
dne 54373
mp 583 54368 54374
mp 250 54366 54375
mp 886 54376 5557
subst 250 584 5 54365 54377
mp 599 5557 54378
intro 54379
gen 54380
mp 590 54358 54381
intro 54382
dne 54383
intro 54384
gen 54385
intro 54386
gen 54387
mp 54330 54343 54388
intro 54389
gen 54390
mp 645 54326 54391
intro 54392
+ 23214 1
= 54394 69
imp 54395 89
all 54396
imp 54397 89
= 246 23214
imp 54399 89
all 54400
imp 54401 89
= 54394 5
imp 54403 89
all 54404
imp 54405 89
imp 54406 250
imp 54402 54407
spec 5624 23214 5625
spec 54408 59 54409
= 51 23214
imp 28938 250
spec 125 51 5557
spec 54412 23214 54413
= 1 23214
refl 23214
law 54416
subst 54415 23214 51 23226 54417
mp 54411 54414 54418
mp 54402 54410 54419
= 54394 163
imp 54421 89
all 54422
imp 54423 89
imp 250 54424
imp 1000 54425
= 49761 2986
imp 54427 89
all 54428
imp 54429 89
imp 123 54430
imp 886 54431
all 54432
spec 49776 5 49777
spec 54433 51 54434
spec 54426 1 54435
mp 599 54436 5557
mp 250 54437 5557
mp 54398 54420 54438
intro 54439
intro 54440
gen 54441
gen 54442
mp 607 54393 54443
intro 54444
imp 39284 89
= 127 35084
imp 54447 89
imp 2597 54448
imp 54449 89
imp 54450 89
all 54451
imp 54452 89
= 142 16539
imp 54454 89
imp 4215 54455
imp 54456 89
imp 54457 89
all 54458
imp 54459 89
spec 54458 1 5557
= 399 2271
imp 54462 89
all 54463
imp 54464 89
imp 54465 89
imp 2270 54466
imp 54467 89
imp 47076 54468
imp 742 54469
all 54470
all 54471
imp 54472 47100
imp 54473 89
imp 54474 89
imp 47069 54475
imp 54476 89
imp 54477 89
all 54478
imp 54479 89
spec 2595 17 5557
= 540 47123
imp 54482 89
all 54483
imp 54484 89
+ 47128 538
= 262 54486
imp 54487 89
all 54488
imp 54489 89
imp 54490 89
imp 54485 54491
imp 54492 89
imp 1157 54493
imp 536 54494
all 54495
all 54496
imp 54497 47046
imp 54498 89
imp 54499 89
imp 47121 54500
imp 54501 89
spec 54478 5 5557
= 2266 47162
imp 54504 89
all 54505
imp 54506 89
+ 47167 2264
= 399 54508
imp 54509 89
all 54510
imp 54511 89
imp 54512 89
imp 54507 54513
imp 54514 89
imp 47160 54515
imp 42188 54516
= 2535 47179
imp 54518 89
all 54519
imp 54520 89
+ 47184 2533
= 485 54522
imp 54523 89
all 54524
imp 54525 89
imp 54526 89
imp 54521 54527
imp 54528 89
imp 1033 54529
imp 18033 54530
all 54531
spec 54532 5 5557
spec 54517 1 54533
mp 5096 54534 47208
mp 1157 54535 5557
intro 54536
intro 54537
gen 54538
gen 54539
mp 54497 5557 54540
mp 47045 54541 5557
intro 54542
mp 54499 47147 54543
intro 54544
mp 54502 54503 54545
intro 54546
mp 54480 54481 54547
intro 54548
mp 2597 5557 54549
= 402 47227
imp 54551 89
all 54552
imp 54553 89
+ 47232 400
= 127 54555
imp 54556 89
all 54557
imp 54558 89
imp 54559 89
imp 54554 54560
imp 54561 89
spec 47281 35084 47350
mp 47252 54563 5557
= 488 47254
imp 54565 89
all 54566
imp 54567 89
+ 47259 486
= 142 54569
imp 54570 89
all 54571
imp 54572 89
imp 54573 89
imp 54568 54574
imp 54575 89
imp 47366 54576
imp 25485 54577
imp 5096 54494
all 54579
spec 54580 142 5557
spec 54578 1 54581
mp 25481 54582 25498
mp 47045 54583 5557
mp 54562 54564 54584
mp 54447 54550 54585
intro 54586
mp 54450 54461 54587
intro 54588
mp 54460 5557 54589
intro 54590
gen 54591
mp 47047 47054 54592
intro 54593
dne 54594
intro 54595
mp 522 5557 47402
intro 54597
dne 54598
mp 520 54596 54599
intro 54600
mp 504 5557 5557
intro 54602
intro 54603
mp 522 5557 54604
intro 54605
dne 54606
mp 504 54601 54607
intro 54608
mp 523 5557 5557
intro 54610
intro 54611
mp 525 5557 54612
intro 54613
dne 54614
mp 523 54609 54615
intro 54616
mp 525 5557 41113
intro 54618
dne 54619
mp 394 54617 54620
intro 54621
mp 526 54622 5557
mp 54453 5557 54623
intro 54624
gen 54625
mp 528 5557 54626
intro 54627
dne 54628
mp 54446 5557 54629
intro 54630
gen 54631
mp 531 5557 54632
intro 54633
dne 54634
intro 54635
gen 54636
gen 54637
gen 54638
mp 595 54445 54639
intro 54640
imp 338 89
all 54642
+ 977 5
= 54644 17
imp 54645 89
all 54646
imp 54647 89
imp 54648 89
imp 362 54649
imp 54650 89
imp 54651 89
all 54652
imp 54653 89
* 208 5
spec 467 54655 5557
spec 54654 17 54656
imp 370 89
all 54658
imp 54659 89
spec 54658 1 5557
= 54644 262
imp 54662 89
all 54663
imp 54664 89
imp 54665 89
imp 362 54666
imp 54667 89
imp 54668 370
* 903 1
+ 54670 5
= 54671 399
imp 54672 89
all 54673
imp 54674 89
imp 54675 89
imp 40318 54676
imp 54677 89
imp 54678 40327
all 54679
= 331 485
imp 54681 89
all 54682
imp 54683 89
imp 54684 89
imp 320 54685
imp 54686 89
= 485 322
imp 54688 89
all 54689
imp 54690 89
imp 54691 89
imp 320 54692
imp 54693 89
imp 54687 54694
all 54695
all 54696
spec 472 127 5557
spec 54697 17 54698
spec 54680 5 54699
spec 54669 1 54700
mp 338 54701 5557
mp 329 54661 54702
intro 54703
mp 54660 5557 54704
intro 54705
gen 54706
mp 54643 54657 54707
intro 54708
dne 54709
gen 54710
gen 54711
gen 54712
mp 479 54641 54713
intro 54714
mp 320 5557 5557
intro 54716
intro 54717
mp 337 5557 54718
intro 54719
dne 54720
mp 320 5557 54721
mp 335 5557 5557
intro 54723
intro 54724
mp 337 5557 54725
intro 54726
dne 54727
spec 353 1 5557
+ 49664 17
= 54730 42
= 977 350
spec 66 316 5557
spec 54732 1 54733
refl 331
law 54735
subst 54731 330 321 54734 54736
= 1 54730
subst 54738 331 142 5557 54736
subst 13888 331 322 54737 54739
mp 323 54729 54740
intro 54741
mp 355 5557 54742
intro 54743
gen 54744
mp 334 54728 54745
intro 54746
dne 54747
mp 326 54722 54748
intro 54749
intro 54750
gen 54751
gen 54752
gen 54753
gen 54754
mp 473 54715 54755
intro 54756
= 301 183
imp 54758 89
all 54759
imp 54760 89
imp 54761 89
imp 300 54762
imp 54763 89
imp 54764 89
all 54765
imp 54766 89
imp 466 54767
all 54768
= 36844 0
imp 54770 89
all 54771
imp 54772 89
imp 54773 89
imp 36843 54774
imp 54775 89
imp 54776 89
all 54777
imp 54778 89
ind 466
+ 58 0
= 54781 0
imp 54782 89
all 54783
imp 54784 89
imp 54785 89
imp 455 54786
imp 54787 89
spec 54777 0 5557
* 208 0
+ 54790 0
= 54791 0
spec 54783 0 5557
* 6 0
+ 54794 0
= 54795 1
mul0 208
law 54797
add0 54790
law 54799
subst 54796 54790 0 54798 54800
mp 54792 54793 54801
intro 54802
mp 54785 53930 54803
intro 54804
mp 54788 54789 54805
intro 54806
mp 54779 54780 54807
+ 271 5
= 54809 283
imp 54810 89
all 54811
imp 54812 89
imp 54813 89
imp 34182 54814
imp 54815 89
imp 54816 89
all 54817
imp 54818 89
mp 460 5557 5557
intro 54820
intro 54821
mp 462 5557 54822
intro 54823
dne 54824
+ 43815 5
= 54826 260
imp 54827 89
all 54828
imp 54829 89
imp 54830 89
imp 36870 54831
imp 54832 89
imp 54833 89
all 54834
imp 54835 89
= 6 283
imp 54837 89
= 16485 260
imp 54839 89
all 54840
imp 54841 89
+ 271 183
= 54843 283
imp 54844 89
all 54845
imp 54846 89
imp 54847 89
imp 54842 54848
imp 54849 89
spec 54834 6 5557
imp 17461 89
imp 54852 42303
imp 18560 54853
spec 225 6 5557
spec 54854 283 54855
mp 48961 54856 5557
mp 54838 54857 5557
mp 54842 5557 54858
+ 288 6
= 54860 183
spec 54845 1 5557
+ 268 183
= 54863 1
s 301
+ 268 17
s 54866
= 54867 208
refl 54865
law 54869
subst 54868 301 17 5557 54870
addS 288 5
law 54872
subst 54864 54865 183 54871 54873
mp 54861 54862 54874
intro 54875
mp 54847 54859 54876
intro 54877
mp 54850 54851 54878
intro 54879
mp 54836 5557 54880
intro 54881
+ 271 0
= 54883 283
imp 54884 89
all 54885
imp 54886 89
imp 54887 89
imp 34874 54888
imp 54889 89
spec 54834 0 5557
spec 455 127 5557
mp 34874 5557 54892
* 283 208
+ 54894 0
= 54895 183
spec 54885 208 5557
* 260 6
+ 54898 0
= 54899 1
+ 288 283
+ 268 260
= 54902 1
+ 64 1
+ 64 183
= 54904 54905
= 1 260
subst 54000 6 283 5557 54198
subst 54907 283 6 54908 18947
+ 58 6
refl 54910
law 54911
subst 54906 6 283 54909 54912
subst 54903 54860 183 54874 54913
mulS 283 1
law 54915
add0 54894
law 54917
subst 54900 54894 54901 54916 54918
subst 54900 54901 183 54914 54919
mp 54896 54897 54920
intro 54921
mp 54887 54893 54922
intro 54923
mp 54890 54891 54924
intro 54925
mp 54836 5557 54926
intro 54927
mp 54838 54882 54928
intro 54929
dne 54930
mp 54836 5557 54931
intro 54932
gen 54933
mp 459 54825 54934
intro 54935
dne 54936
intro 54937
mp 300 5557 5557
intro 54939
intro 54940
mp 462 5557 54941
intro 54942
dne 54943
mp 300 54938 54944
mp 54819 5557 54945
intro 54946
gen 54947
mp 465 5557 54948
intro 54949
dne 54950
intro 54951
gen 54952
mp 54769 54808 54953
gen 54954
mp 468 54757 54955
intro 54956
gen 35194
mp 456 54957 54958
intro 54959
mp 437 5557 47518
intro 54961
dne 54962
mp 435 47515 54963
intro 54964
mp 422 5557 5557
intro 54966
intro 54967
mp 437 5557 54968
intro 54969
dne 54970
mp 422 54965 54971
intro 54972
mp 438 5557 5557
intro 54974
intro 54975
mp 440 5557 54976
intro 54977
dne 54978
mp 438 54973 54979
intro 54980
mp 440 5557 41113
intro 54982
dne 54983
mp 394 54981 54984
intro 54985
mp 441 54986 5557
mp 28936 5557 54987
intro 54988
gen 54989
mp 443 5557 54990
intro 54991
dne 54992
mp 47447 5557 54993
intro 54994
gen 54995
mp 446 5557 54996
intro 54997
dne 54998
intro 54999
gen 55000
gen 55001
mp 451 54960 55002
intro 55003
+ 977 17
= 55005 262
imp 55006 89
all 55007
imp 55008 89
imp 55009 89
imp 349 55010
imp 55011 89
+ 49801 127
= 55013 399
imp 55014 89
all 55015
imp 55016 89
imp 55017 89
imp 49645 55018
imp 55019 89
= 7 49034
imp 55021 89
all 55022
imp 55023 89
+ 49801 5
= 55025 399
imp 55026 89
all 55027
imp 55028 89
imp 55029 89
imp 55024 55030
imp 55031 89
imp 55032 3095
imp 55020 55033
+ 49813 17
= 55035 485
imp 55036 89
all 55037
imp 55038 89
imp 55039 89
imp 49065 55040
imp 55041 89
= 7 49061
imp 55043 89
all 55044
imp 55045 89
+ 49813 5
= 55047 485
imp 55048 89
all 55049
imp 55050 89
imp 55051 89
imp 55046 55052
imp 55053 89
imp 55054 119
imp 55042 55055
all 55056
= 289 537
imp 55058 89
all 55059
imp 55060 89
imp 55061 89
imp 287 55062
imp 55063 89
= 301 537
imp 55065 89
all 55066
imp 55067 89
imp 55068 89
imp 300 55069
imp 55070 89
imp 55071 119
imp 55064 55072
all 55073
all 55074
spec 313 142 5557
spec 55075 315 55076
spec 55057 5 55077
spec 55034 1 55078
+ 49039 5
= 399 55080
imp 55081 89
all 55082
imp 55083 89
imp 55084 89
imp 55024 55085
imp 55086 89
imp 55087 55032
+ 49835 5
= 55089 485
imp 55090 89
all 55091
imp 55092 89
imp 55093 89
imp 1024 55094
imp 55095 89
imp 1033 55096
all 55097
= 537 322
imp 55099 89
all 55100
imp 55101 89
imp 55102 89
imp 320 55103
imp 55104 89
= 331 537
imp 55106 89
all 55107
imp 55108 89
imp 55109 89
imp 320 55110
imp 55111 89
imp 55105 55112
all 55113
all 55114
spec 342 142 5557
spec 55115 127 55116
spec 55098 17 55117
spec 55088 5 55118
mp 358 55119 5557
mp 55012 55079 55120
spec 55088 1 55118
mp 370 55122 5557
mp 54668 55121 55123
intro 55124
intro 55125
gen 55126
gen 55127
gen 55128
gen 55129
gen 55130
mp 377 55004 55131
intro 55132
mp 328 5557 54718
intro 55134
dne 55135
mp 320 5557 55136
spec 55007 1 5557
= 54730 1
subst 55139 322 142 49589 54737
mp 332 55138 55140
intro 55141
mp 55009 5557 55142
intro 55143
gen 55144
mp 325 49582 55145
intro 55146
dne 55147
mp 335 55137 55148
intro 55149
intro 55150
gen 55151
gen 55152
gen 55153
gen 55154
mp 343 55133 55155
intro 55156
imp 273 89
all 55158
= 269 54866
= 14862 4672
imp 55161 27381
spec 35025 17 35026
spec 55162 268 55163
+ 44275 142
= 55165 1
+ 43815 127
+ 44275 127
= 55167 55168
= 423 263
imp 55170 89
all 55171
imp 55172 89
+ 557 127
= 55174 399
+ 43815 142
= 55176 399
imp 55177 219
imp 55175 55178
imp 41991 55179
+ 746 142
= 55181 485
+ 44632 262
= 55183 485
imp 55184 219
imp 55182 55185
imp 42097 55186
all 55187
= 5559 675
imp 55189 89
all 55190
imp 55191 89
+ 712 262
= 55193 537
+ 44476 17
= 55195 537
imp 55196 219
imp 55194 55197
imp 55192 55198
all 55199
all 55200
+ 676 127
= 55202 703
* 675 1
+ 55204 17
= 55205 703
imp 55206 219
imp 55203 55207
imp 42716 55208
all 55209
all 55210
all 55211
all 34956
spec 281 262 5557
spec 55213 142 55214
spec 55212 17 55215
spec 55201 127 55216
spec 55188 1 55217
spec 55180 5 55218
mp 55173 55219 5557
mp 273 55220 5557
mp 270 55221 5557
mp 123 28978 55222
= 55165 399
= 55167 399
imp 55225 847
imp 55224 55226
imp 7108 55227
+ 746 262
= 55229 485
+ 44632 142
= 55231 485
imp 55232 219
imp 55230 55233
imp 8716 55234
all 55235
+ 712 399
= 55237 537
imp 55238 55197
imp 8815 55239
all 55240
all 55241
spec 55212 127 55215
spec 55242 17 55243
spec 55236 5 55244
spec 55228 1 55245
mp 267 55246 5557
mp 270 55247 5557
mp 273 55248 5557
mp 219 55223 55249
subst 2336 5 1 55250 6457
subst 4882 1 5 55251 9063
refl 54866
law 55253
subst 55169 5 1 55252 55254
= 1 55174
refl 272
law 55257
subst 55256 272 262 5557 55258
subst 22112 272 54866 55255 55259
subst 55166 262 54866 55260 5557
mp 55160 55164 55261
mp 25375 5557 55262
intro 55263
gen 55264
mp 55159 5557 55265
intro 55266
dne 55267
mp 37 5557 55268
intro 55269
gen 55270
mp 292 5557 55271
intro 55272
dne 55273
intro 55274
mp 305 5557 5557
intro 55276
intro 55277
mp 307 5557 55278
intro 55279
dne 55280
mp 305 55275 55281
intro 55282
mp 307 5557 54941
intro 55284
dne 55285
mp 300 55283 55286
intro 55287
mp 308 55288 5557
intro 55289
mp 293 5557 5557
intro 55291
intro 55292
mp 295 5557 55293
intro 55294
dne 55295
mp 293 55290 55296
intro 55297
intro 36886
intro 55299
mp 295 5557 55300
intro 55301
dne 55302
mp 287 55298 55303
intro 55304
mp 296 55305 5557
intro 55306
intro 55307
gen 55308
gen 55309
gen 55310
gen 55311
mp 314 55157 55312
intro 55313
s 55165
+ 55315 1
= 55316 55165
imp 55317 89
all 55318
imp 55319 89
spec 196 269 5557
+ 55174 1
= 55322 55165
imp 55323 89
all 55324
imp 55325 89
= 55316 55174
imp 55327 89
all 55328
imp 55329 89
+ 44278 262
s 55331
+ 55332 1
+ 41251 142
= 55333 55334
imp 55335 89
all 55336
imp 55337 89
+ 55334 1
= 55339 5
imp 55340 89
all 55341
imp 55342 89
= 55333 5
imp 55344 89
all 55345
imp 55346 89
imp 55343 55347
imp 55338 55348
* 711 142
+ 55350 399
s 55351
+ 55352 1
= 55353 17
imp 55354 89
all 55355
imp 55356 89
= 55353 5
imp 55358 89
all 55359
imp 55360 89
imp 123 55361
imp 55357 55362
all 55363
s 269
spec 140 55365 5557
spec 55364 272 55366
spec 55349 269 55367
+ 44275 263
+ 55369 1
= 55370 55174
imp 55371 89
all 55372
imp 55373 89
= 55316 55369
imp 55375 89
all 55376
imp 55377 89
+ 44278 480
= 55333 55379
imp 55380 89
all 55381
imp 55382 89
+ 55379 1
= 55384 5
imp 55385 89
all 55386
imp 55387 89
imp 55388 55347
imp 55383 55389
spec 55364 54902 55366
spec 55390 272 55391
+ 44275 260
+ 55393 1
= 55394 55369
imp 55395 89
all 55396
imp 55397 89
= 55316 55393
imp 55399 89
all 55400
imp 55401 89
+ 44278 263
= 55333 55403
imp 55404 89
all 55405
imp 55406 89
+ 55403 1
= 55408 5
imp 55409 89
all 55410
imp 55411 89
imp 55412 55347
imp 55407 55413
+ 268 283
spec 55364 55415 55366
spec 55414 54902 55416
= 55365 55415
= 55315 1
imp 55419 55347
spec 125 55365 5557
spec 55420 55415 55421
= 1 55393
addS 268 127
law 55424
refl 55415
law 55426
subst 55423 55415 55365 55425 55427
mp 55418 55422 55428
mp 55402 55417 55429
+ 44275 1
= 55431 44275
imp 55432 89
all 55433
imp 55434 89
+ 44278 1
= 55436 44278
imp 55437 89
all 55438
imp 55439 89
+ 44278 5
= 55408 55441
imp 55442 89
all 55443
imp 55444 89
imp 17253 55445
imp 55440 55446
+ 55350 1
= 55448 55350
imp 55449 89
all 55450
imp 55451 89
+ 55350 17
+ 55453 1
+ 55350 5
= 55454 55455
imp 55456 89
all 55457
imp 55458 89
imp 123 55459
imp 55452 55460
all 55461
+ 40975 1
= 55463 127
imp 55464 89
all 55465
imp 55466 89
+ 40975 17
+ 55468 1
= 55469 150
imp 55470 89
all 55471
imp 55472 89
imp 123 55473
imp 55467 55474
all 55475
all 55476
spec 159 268 5557
spec 55477 268 55478
spec 55462 283 55479
spec 55447 260 55480
spec 107 268 5557
mp 55435 55481 55482
mp 267 55483 5557
mp 55398 55430 55484
mp 55378 55392 55485
+ 557 1
= 55487 55174
imp 55488 89
all 55489
imp 55490 89
= 55370 557
imp 55492 89
all 55493
imp 55494 89
= 55384 41251
imp 55496 89
all 55497
imp 55498 89
= 41252 5
imp 55500 89
all 55501
imp 55502 89
imp 55503 55388
imp 55499 55504
+ 55350 711
+ 55506 1
= 55507 17
imp 55508 89
all 55509
imp 55510 89
= 55507 5
imp 55512 89
all 55513
imp 55514 89
imp 123 55515
imp 55511 55516
all 55517
spec 140 54902 5557
spec 55518 271 55519
spec 55505 272 55520
* 263 183
+ 55522 1
= 55523 557
imp 55524 89
all 55525
imp 55526 89
= 55370 55522
imp 55528 89
all 55529
imp 55530 89
* 480 283
= 55384 55532
imp 55533 89
all 55534
imp 55535 89
+ 55532 1
= 55537 5
imp 55538 89
all 55539
imp 55540 89
imp 55541 55388
imp 55536 55542
spec 55518 54898 55519
spec 55543 271 55544
= 54902 54898
= 55369 1
imp 55547 55388
spec 125 54902 5557
spec 55548 54898 55549
= 1 55522
mulS 260 5
law 55552
refl 54898
law 55554
subst 55551 54898 54902 55553 55555
mp 55546 55550 55556
mp 55531 55545 55557
= 55537 746
imp 55559 89
all 55560
imp 55561 89
imp 18560 55562
imp 25485 55563
= 1283 711
imp 55565 89
all 55566
imp 55567 89
= 41260 712
imp 55569 89
all 55570
imp 55571 89
imp 123 55572
imp 55568 55573
all 55574
* 675 17
+ 55576 1
= 55577 163
imp 55578 89
all 55579
imp 55580 89
imp 123 55581
imp 17278 55582
all 55583
all 55584
spec 172 260 5557
spec 55585 260 55586
spec 55575 6 55587
spec 55564 1 55588
mp 25481 55589 25498
mp 201 55590 5557
mp 55527 55558 55591
mp 55495 55521 55592
= 272 272
spec 55489 17 5557
mp 55594 55595 55258
intro 55596
mp 55491 55593 55597
mp 55374 55486 55598
mp 55330 55368 55599
= 272 269
= 55174 1
imp 55602 55343
spec 125 272 5557
spec 55603 269 55604
= 1 55165
refl 269
law 55607
subst 55606 269 262 5557 55608
subst 55602 262 269 55609 5557
mp 55601 55605 55610
mp 55326 55600 55611
mp 55320 55321 55612
intro 55613
mp 201 55614 18860
intro 55615
dne 55616
intro 55617
intro 55618
intro 55619
gen 55620
gen 55621
gen 55622
gen 55623
gen 55624
gen 55625
mp 282 55314 55626
intro 55627
imp 4882 89
spec 224 5 51802
mp 219 55630 36607
spec 54118 1 54119
subst 4882 1 5 5557 9063
mp 119 55632 55633
mp 123 5557 55634
intro 55635
mp 55629 55631 55636
intro 55637
gen 55638
gen 55639
mp 259 55628 55640
intro 55641
mp 207 41664 26322
intro 55643
gen 55644
mp 252 55642 55645
intro 55646
imp 132 89
= 236 235
= 235 38257
imp 55650 34227
imp 1909 55651
= 38257 236
imp 55653 2821
imp 2603 55654
all 55655
spec 241 5 5557
spec 55656 17 55657
spec 55652 1 55658
imp 53961 890
spec 221 17 5557
spec 55660 5 55661
mp 55648 55662 5557
mp 901 55659 55663
= 1 5085
refl 235
law 55666
subst 55665 235 236 5557 55667
mp 55649 55664 55668
subst 2336 5 17 55669 6457
mp 37 5557 55670
intro 55671
= 38257 235
imp 55673 25375
imp 147 55674
* 142 208
= 55676 236
imp 55677 27823
imp 29060 55678
all 55679
spec 241 17 5557
spec 55680 5 55681
spec 55675 1 55682
mp 132 55683 5557
mp 237 55684 5557
mp 37 5557 55685
intro 55686
mp 55648 55672 55687
intro 55688
dne 55689
intro 55690
gen 55691
gen 55692
gen 55693
mp 245 55647 55694
intro 55695
= 53576 0
= 142 143
subst 55698 0 1 26320 14116
subst 9374 128 17 5557 55699
intro 55700
= 54904 0
= 18931 0
imp 55703 206
spec 233 64 5557
spec 55704 1 55705
+ 18920 5
= 55707 1
= 1 53970
mulS 1 5
law 55710
refl 53576
law 55712
subst 55709 53576 54904 55711 55713
subst 55708 53576 0 5557 55714
mp 55702 55706 55715
mp 206 55701 55716
intro 55717
+ 5085 53576
+ 5085 0
= 55719 55720
+ 1 53970
= 55722 16578
= 53970 0
imp 55723 55724
+ 1 53975
= 55726 13
= 53975 5
imp 55727 55728
all 55729
spec 46 53576 5557
spec 55730 0 55731
spec 55725 5085 55732
+ 5060 53970
= 55734 1
* 128 6
* 18995 183
= 55737 1
+ 5060 0
= 1 55739
add0 5085
law 55741
refl 55720
law 55743
subst 55740 55720 5085 55742 55744
subst 18485 5085 5031 5557 18524
subst 19025 5085 55720 55745 55746
= 55737 3640
refl 55736
law 55749
subst 55748 128 17 5557 55750
subst 55738 5031 55720 55747 55751
+ 64 18484
+ 1 55753
= 1 55737
* 4672 16544
* 14534 16786
= 55757 1
+ 1 64
+ 55759 18484
+ 52692 1
+ 5 18931
= 55761 55762
spec 22 64 14976
spec 55763 18484 55764
* 1 16544
+ 55766 18487
* 5 16786
+ 55768 18488
= 55769 1
+ 55759 18487
+ 52692 18488
= 55772 55761
refl 55771
law 55774
subst 55773 18487 18484 18521 55775
+ 1 18488
= 55769 55777
= 55768 1
+ 52 64
+ 43357 18920
= 55781 18921
refl 55780
law 55783
subst 55782 52 1 28930 55784
spec 50261 5 50262
subst 55779 55780 55759 55785 55786
refl 55767
law 55788
subst 55778 55766 55759 55787 55789
subst 55770 55771 55760 55776 55790
* 14534 1
+ 59 2306
= 55792 55793
spec 79 127 50272
spec 55794 16544 55795
subst 55758 55767 55760 55791 55796
subst 55758 55760 55754 55765 55797
* 4672 6
* 14534 183
= 55800 55792
refl 55799
law 55802
subst 55801 6 16544 17479 55803
spec 17055 1 17056
subst 55748 128 4672 55805 55750
subst 55738 55799 55756 55804 55806
subst 55738 55756 55754 55798 55807
subst 55755 55736 55754 55808 55750
+ 18484 55759
+ 3203 142
+ 55811 52692
= 55812 1
+ 64 127
+ 1 55814
+ 5127 55815
+ 18920 142
+ 5 55817
+ 3203 55818
= 55819 1
+ 5127 55814
+ 1 55821
+ 3203 55817
+ 5 55823
= 55824 8
+ 3203 18931
+ 18920 18339
= 55826 55827
spec 52858 64 52859
spec 55828 127 55829
refl 55822
law 55831
subst 55825 55821 55753 55830 55832
spec 52858 1 52859
spec 51954 55814 55834
subst 55820 55822 55754 55833 55835
+ 127 55759
+ 5127 55837
+ 142 52692
+ 3203 55839
= 55840 18339
= 55839 1
+ 127 64
+ 1 55843
+ 142 18920
+ 5 55845
= 55846 8
spec 17055 64 17056
refl 55844
law 55849
subst 55847 55843 55814 55848 55850
spec 23296 64 50559
subst 55842 55844 55815 55851 55852
refl 55838
law 55854
subst 55841 55837 55815 55853 55855
+ 55811 1
+ 3203 143
= 55857 55858
+ 2226 5
+ 55860 1
= 55861 52854
all 55862
spec 23 5127 5557
spec 55863 127 55864
spec 55859 55759 55865
subst 55813 55838 55816 55856 55866
subst 55813 55816 55754 55836 55867
+ 18484 53576
+ 55811 53970
= 55870 55857
= 53970 1
= 53970 59
subst 55873 6 16544 17479 55713
subst 55872 55766 55759 55787 55874
refl 55869
law 55876
subst 55871 53576 55759 55875 55877
= 55734 55722
refl 55719
law 55880
subst 55879 5085 18484 18526 55881
subst 55735 55869 55810 55878 55882
subst 55735 55810 55754 55868 55883
subst 55735 55754 55736 55809 55884
subst 55735 55736 55720 55752 55885
mp 55721 55733 55886
mp 55697 55718 55887
mp 25375 5557 55888
intro 55889
gen 55890
mp 131 5557 55891
intro 55892
dne 55893
intro 55894
intro 55895
gen 55896
gen 55897
gen 55898
mp 242 55696 55899
intro 55900
+ 5 208
= 55902 0
= 208 0
imp 55903 55904
imp 232 55905
all 55906
= 16578 0
imp 55908 646
ind 232
mp 55909 55910 27885
= 9 0
nz 8
law 55913
= 16491 1
+ 17 6
= 1 55916
addS 5 1
law 55918
refl 55902
law 55920
subst 55917 55902 9 55919 55921
subst 55915 55902 0 5557 55922
mp 55912 55914 55923
intro 55924
dne 55925
intro 55926
intro 55927
gen 55928
mp 55907 55911 55929
gen 55930
mp 234 55901 55931
intro 55932
spec 40810 1 40811
mp 123 55934 5557
mp 202 55935 5557
mp 201 54313 55936
mp 219 55937 5557
mp 41454 41455 55938
intro 55939
dne 55940
intro 55941
intro 55942
gen 55943
gen 55944
mp 230 55933 55945
intro 55946
spec 1902 1 5557
= 42429 1
= 1 148
refl 150
law 55951
subst 55950 150 17 5557 55952
subst 2869 17 150 55953 7168
= 42429 143
+ 51 4672
+ 127 208
+ 142 6
= 1 55958
= 55958 1
+ 142 16544
= 55961 1
+ 51 18995
= 55963 246
refl 23292
law 55965
subst 55964 128 4672 55805 55966
spec 17115 1 17118
subst 55962 23292 55956 55967 55968
= 55958 143
refl 55957
law 55971
subst 55970 208 246 16594 55972
subst 55960 23291 55956 55969 55973
subst 55959 55957 55956 55974 55972
+ 17020 1
+ 17019 5
= 55977 1
+ 17019 1
= 55979 17114
spec 16818 127 16819
spec 55980 1 55981
subst 55978 23292 55956 55967 55982
= 42429 13
refl 423
law 55985
subst 55984 283 17020 17073 55986
subst 55949 55976 55956 55983 55987
subst 55949 55956 55957 55975 55988
subst 55955 208 5 36839 55989
subst 55949 150 17 55954 55990
mp 1867 55948 55991
intro 55992
mp 1904 5557 55993
intro 55994
gen 55995
mp 211 41665 55996
intro 55997
dne 55998
mp 1870 5557 55999
intro 56000
= 127 128
subst 56002 0 1 26320 38770
subst 13803 25 5 5557 56003
mp 37 5557 56004
intro 56005
dne 56006
mp 1870 5557 56007
intro 56008
mp 207 56001 56009
intro 56010
dne 56011
mp 1870 5557 56012
intro 56013
gen 56014
mp 122 5557 56015
intro 56016
dne 56017
intro 56018
intro 56019
gen 56020
gen 56021
mp 226 55947 56022
intro 56023
imp 1500 42252
all 56025
imp 221 56026
all 56027
imp 112 89
imp 56029 2842
all 56030
ind 221
mp 112 5557 29075
intro 56033
dne 56034
intro 56035
gen 56036
mp 56031 56032 56037
spec 190 1 5557
spec 189 17 56039
spec 55660 1 5557
imp 1066 34896
spec 190 17 5557
spec 56042 1 56043
mp 136 56044 5557
subst 18542 208 5 36839 56045
mp 1870 5557 56046
intro 56047
mp 855 56041 56048
mp 847 56040 56049
subst 53957 208 5 36839 56050
mp 34102 5557 56051
intro 56052
gen 56053
mp 211 41665 56054
intro 56055
dne 56056
mp 42252 5557 56057
intro 56058
spec 112 6 5557
subst 42308 0 1 26320 56060
mp 42252 5557 56061
intro 56062
mp 207 56059 56063
intro 56064
dne 56065
intro 56066
gen 56067
intro 56068
gen 56069
mp 56028 56038 56070
mp 222 56024 56071
intro 56072
imp 55904 89
= 6 208
imp 56075 89
all 56076
imp 56077 89
imp 56074 56078
imp 213 56079
all 56080
= 0 208
imp 56082 89
all 56083
imp 56084 89
imp 2696 56085
ind 213
dne 37468
intro 56088
mp 56086 56087 56089
= 208 208
spec 56076 1 5557
refl 208
law 56093
mp 56091 56092 56094
intro 56095
intro 56096
intro 56097
gen 56098
mp 56081 56090 56099
mp 214 56073 56100
intro 56101
spec 124 5 27711
subst 2336 5 1 5557 6457
mp 4882 56103 56104
mp 219 54314 56105
mp 41454 41455 56106
intro 56107
intro 56108
gen 56109
gen 56110
mp 205 56102 56111
intro 56112
nz 1
law 56114
= 55902 16580
+ 1 6
= 56117 16578
= 6 0
imp 56118 56119
= 20425 13
= 183 5
imp 56121 56122
all 56123
spec 46 208 5557
spec 56124 0 56125
spec 56120 5 56126
= 55916 1
= 1 17465
refl 16580
law 56130
subst 56129 16580 5 17469 56131
subst 52460 5 16580 56132 5557
+ 17 16544
= 56134 1
spec 16790 1 16791
subst 56135 16816 52457 52467 56136
= 55916 25
subst 56138 208 246 16594 55921
subst 56128 21348 52457 56137 56139
subst 56128 52457 7 52478 56140
subst 56128 7 16580 56133 56141
mp 56116 56127 56142
mp 55904 56115 56143
mp 89 5557 56144
intro 56145
gen 56146
mp 194 5557 56147
intro 56148
dne 56149
intro 56150
gen 56151
mp 197 56113 56152
intro 56153
spec 34922 1 5557
= 19140 208
= 1 150
refl 25
law 56158
subst 56157 25 5 5557 56159
subst 2336 5 25 56160 6457
= 19140 1
+ 51 42
s 25
= 1 19141
= 19141 1
+ 42 51
+ 9375 51
= 56168 1
+ 1 16786
spec 21349 17 21351
+ 1 16793
+ 5 16795
= 56173 8
refl 56172
law 56175
subst 56174 16793 16786 16798 56176
+ 9375 1
= 56178 14934
spec 22 17 14976
spec 56179 51 56180
subst 56169 56172 56170 56177 56181
subst 56169 56170 56163 56171 56182
s 42
= 1 56168
+ 42 0
s 56186
+ 9375 0
s 56188
= 56189 208
add0 42
law 56191
refl 56187
law 56193
subst 56190 56186 42 56192 56194
addS 42 0
law 56196
subst 56169 56187 56184 56195 56197
refl 56167
law 56199
subst 56185 56167 56184 56198 56200
= 19141 208
refl 56164
law 56203
subst 56202 25 42 35985 56204
subst 56166 56184 56167 56201 56205
subst 56166 56167 56163 56183 56206
subst 56165 56164 56163 56207 56204
+ 17020 5
= 56209 1
+ 51 150
= 56211 246
refl 16789
law 56213
subst 56212 25 42 35985 56214
= 55976 23292
spec 16818 17 16819
spec 56216 1 56217
subst 56210 16789 56163 56215 56218
= 19140 13
refl 184
law 56221
subst 56220 183 16786 17526 56222
subst 56162 52468 56163 56219 56223
subst 56162 56163 56164 56208 56224
subst 56156 25 5 56161 56225
mp 185 56155 56226
intro 56227
mp 34924 5557 56228
intro 56229
gen 56230
mp 122 5557 56231
intro 56232
dne 56233
intro 56234
gen 56235
gen 56236
mp 191 56154 56237
intro 56238
spec 145 1 5557
+ 128 5
= 56241 18
= 23328 128
= 18995 127
imp 56243 56244
= 48504 8
= 48503 5
imp 56246 56247
all 56248
spec 40 128 5557
spec 56249 17 56250
spec 56245 5 56251
+ 18995 17
= 56253 1
+ 1 9375
+ 148 5
= 1 56256
= 56256 1
+ 19506 5
= 56259 1
+ 5 4672
spec 32 127 14938
+ 17 18995
= 56263 25
refl 14934
law 56265
subst 56264 128 4672 55805 56266
+ 19506 1
+ 17 143
= 56268 56269
spec 9429 127 9430
spec 56270 1 56271
subst 56260 14934 56261 56267 56272
subst 56260 56261 56255 56262 56273
= 56256 13
refl 174
law 56276
subst 56275 150 9375 36254 56277
subst 56258 56178 56255 56274 56278
subst 56257 174 56255 56279 56277
+ 4672 5
+ 14534 17
= 56282 1
+ 1 150
+ 5 148
= 56285 8
refl 56284
law 56287
subst 56286 150 9375 36254 56288
+ 14534 1
= 56290 23295
spec 22 127 14976
spec 56291 5 56292
subst 56283 56284 56255 56289 56293
= 56253 42
refl 56241
law 56296
subst 56295 128 4672 55805 56297
subst 56254 56281 56255 56294 56298
subst 56254 56255 174 56280 56299
subst 56254 174 18 5557 56300
mp 56242 56252 56301
mp 129 56240 56302
intro 56303
mp 147 5557 56304
intro 56305
gen 56306
mp 177 5557 56307
intro 56308
dne 56309
intro 56310
gen 56311
gen 56312
gen 56313
mp 182 56239 56314
intro 56315
= 18183 161
imp 56317 89
all 56318
imp 56319 89
= 18436 2445
imp 56321 89
all 56322
imp 56323 89
+ 5127 2306
+ 2445 56325
= 56326 161
spec 56322 56325 5557
+ 3203 64
+ 18312 56329
= 56330 584
= 1 14153
refl 982
law 56333
subst 56332 982 142 5557 56334
subst 4193 142 982 56335 10269
* 14153 5
+ 3203 56337
+ 18312 56338
* 14153 1
= 56339 56340
= 1 18995
refl 128
law 56343
subst 56342 128 17 5557 56344
subst 2869 17 128 56345 7168
= 56339 1
+ 5127 2226
+ 35084 56348
+ 64 56349
* 982 128
* 14153 18995
= 1 56352
= 56352 1
* 20721 4672
* 20945 14534
= 56356 1
+ 64 5127
+ 35084 2226
+ 56358 56359
+ 18920 3203
+ 400 4632
+ 56361 56362
= 56363 1
+ 5127 56359
+ 64 56365
+ 3203 56362
+ 18920 56367
= 56368 18931
+ 3203 50087
+ 400 18339
= 56370 56371
spec 52858 35084 52859
spec 56372 2226 56373
refl 56366
law 56375
subst 56369 56365 56349 56374 56376
+ 56361 1
= 56378 55827
spec 46441 5127 46442
spec 56379 56359 56380
subst 56364 56366 56350 56377 56381
* 5 4672
* 262 4672
+ 56383 56384
* 17 14534
* 399 14534
+ 56386 56387
= 56388 1
+ 56358 56384
+ 56361 56387
= 56391 56378
= 56387 1
+ 2565 2445
+ 16898 18312
= 56395 1
+ 35084 2445
+ 400 18312
= 56398 50087
refl 56397
law 56400
subst 56399 2445 2226 45360 56401
+ 1 18312
= 56395 56403
refl 56394
law 56405
subst 56404 2565 35084 45404 56406
subst 56396 56397 56359 56402 56407
* 399 8
+ 16898 2765
= 56409 56410
spec 29407 1 29408
spec 56411 127 56412
subst 56393 56394 56359 56408 56413
refl 56390
law 56415
subst 56392 56384 56359 56414 56416
+ 1 56387
= 56388 56418
= 56386 1
+ 59 5127
+ 69 3203
= 56422 18340
refl 56421
law 56424
subst 56423 59 64 24847 56425
spec 72 127 45978
subst 56420 56421 56358 56426 56427
refl 56385
law 56429
subst 56419 56383 56358 56428 56430
subst 56389 56390 56360 56417 56431
* 20945 1
+ 70 2765
= 56433 56434
spec 16739 262 16740
spec 56435 4672 56436
subst 56357 56385 56360 56432 56437
subst 56357 56360 56350 56382 56438
* 20721 128
* 20945 18995
= 56441 56433
refl 56440
law 56443
subst 56442 128 4672 55805 56444
* 1 18995
= 56352 56446
spec 21368 5 21369
refl 56351
law 56449
subst 56447 982 20721 56448 56450
subst 56354 56440 56355 56445 56451
subst 56354 56355 56350 56439 56452
subst 56353 56351 56350 56453 56450
+ 35084 5127
+ 64 56455
+ 2226 56456
+ 400 3203
+ 18920 56458
+ 4632 56459
= 56460 1
+ 2226 56455
+ 64 56462
+ 4632 56458
+ 18920 56464
= 56465 18931
= 56464 1
+ 2226 5127
+ 35084 56468
+ 4632 3203
+ 400 56470
= 56471 50087
+ 4632 1
+ 1 4632
= 56473 56474
spec 15 2226 5557
spec 56475 5127 56476
refl 56469
law 56478
subst 56472 56468 56348 56477 56479
+ 4632 50087
+ 400 56473
= 56481 56482
+ 23865 8
+ 23865 1
+ 5 56485
= 56484 56486
all 56487
spec 34 2226 5557
spec 56488 35084 56489
spec 56483 5127 56490
subst 56467 56469 56349 56480 56491
refl 56463
law 56493
subst 56466 56462 56349 56492 56494
+ 4632 18931
+ 18920 56473
= 56496 56497
spec 56488 64 56489
spec 56498 56455 56499
subst 56461 56463 56350 56495 56500
* 982 1
+ 5127 56502
+ 2226 56503
+ 4632 56338
= 56505 56473
= 56338 1
+ 64 35084
+ 5127 56508
+ 18920 400
+ 3203 56510
= 56511 1
+ 5127 35084
+ 64 56513
+ 3203 400
+ 18920 56515
= 56516 18931
spec 18341 35084 18342
refl 56514
law 56519
subst 56517 56513 56455 56518 56520
spec 55828 35084 55829
subst 56512 56514 56456 56521 56522
= 56338 18339
= 56337 1
* 20721 1
* 20945 5
= 56527 1
+ 59 2565
+ 69 16898
= 56530 1
+ 64 2565
+ 18920 16898
= 56533 18931
refl 56532
law 56535
subst 56534 2565 35084 45404 56536
= 56530 36627
refl 56529
law 56539
subst 56538 59 64 24847 56540
subst 56531 56532 56508 56537 56541
spec 56435 1 56436
subst 56528 56529 56508 56542 56543
= 56337 64
refl 56502
law 56546
subst 56545 982 20721 56448 56547
subst 56525 56526 56508 56544 56548
refl 56503
law 56550
subst 56524 56502 56508 56549 56551
subst 56507 56509 56456 56523 56552
refl 56504
law 56554
subst 56506 56503 56456 56553 56555
+ 1 56338
= 56339 56557
+ 2445 56503
refl 56559
law 56560
subst 56558 2445 2226 45360 56561
subst 56347 56504 56457 56556 56562
subst 56347 56457 56350 56501 56563
subst 56347 56350 56351 56454 56564
subst 56341 128 17 56346 56565
subst 56331 982 142 56336 56566
mp 56327 56328 56567
intro 56568
mp 56324 5557 56569
intro 56570
gen 56571
mp 131 5557 56572
intro 56573
dne 56574
mp 56320 5557 56575
intro 56576
gen 56577
mp 146 5557 56578
intro 56579
dne 56580
intro 56581
intro 56582
gen 56583
gen 56584
gen 56585
gen 56586
mp 173 56316 56587
intro 56588
+ 1219 1
= 56590 148
imp 56591 89
all 56592
imp 56593 89
+ 2448 1
= 56595 1219
imp 56596 89
all 56597
imp 56598 89
+ 1219 8
= 56600 148
spec 56597 8 5557
+ 2448 18
= 56603 4672
= 56603 14154
= 56603 1
+ 5 38986
+ 1 56607
+ 982 128
+ 14153 18995
= 1 56610
= 56610 1
+ 20721 4672
+ 20945 14534
= 56614 1
+ 1 38986
+ 5 56616
spec 32 38986 14938
+ 262 4672
+ 5 56619
+ 399 14534
+ 17 56621
= 56622 25
= 56621 1
+ 1 1219
+ 5 2448
= 56626 8
spec 21368 127 21369
refl 56625
law 56629
subst 56627 1219 38986 56628 56630
spec 44120 1 44121
spec 14957 127 56632
subst 56624 56625 56616 56631 56633
refl 56620
law 56635
subst 56623 56619 56616 56634 56636
spec 21416 4672 21417
subst 56615 56620 56617 56637 56638
subst 56615 56617 56608 56618 56639
+ 20721 128
+ 20945 18995
= 56642 21414
refl 56641
law 56644
subst 56643 128 4672 55805 56645
+ 1 18995
= 56610 56647
refl 56609
law 56649
subst 56648 982 20721 56448 56650
subst 56612 56641 56613 56646 56651
subst 56612 56613 56608 56640 56652
subst 56611 56609 56608 56653 56650
+ 38986 13
+ 142 399
+ 56656 6025
= 56657 1
+ 127 21336
+ 142 21399
= 56660 1
+ 127 20721
+ 1 56662
+ 142 20945
+ 5 56664
= 56665 8
+ 142 25
= 56667 56269
spec 17116 5 17117
spec 56668 262 56669
refl 56663
law 56671
subst 56666 56662 56607 56670 56672
spec 23296 20721 50559
subst 56661 56663 56608 56673 56674
+ 262 13
+ 127 56676
+ 399 6025
+ 142 56678
= 56679 143
= 56678 1
+ 1 982
+ 5 14153
= 56683 8
refl 56682
law 56685
subst 56684 982 20721 56448 56686
spec 14957 5 56632
subst 56681 56682 21336 56687 56688
refl 56677
law 56690
subst 56680 56676 21336 56689 56691
+ 56656 1
+ 142 1290
= 56693 56694
spec 17130 262 17131
spec 56695 13 56696
subst 56658 56677 56659 56692 56697
subst 56658 56659 56608 56675 56698
+ 38986 8
+ 56656 18
= 56701 56693
refl 56700
law 56703
subst 56702 8 13 14989 56704
+ 1 18
= 56603 56706
refl 56600
law 56708
subst 56707 1219 38986 56628 56709
subst 56606 56700 56655 56705 56710
subst 56606 56655 56608 56699 56711
subst 56606 56608 56609 56654 56712
subst 56605 128 17 56346 56713
subst 56604 982 142 56336 56714
mp 56601 56602 56715
intro 56716
mp 56599 5557 56717
intro 56718
gen 56719
mp 131 5557 56720
intro 56721
dne 56722
mp 56594 5557 56723
intro 56724
gen 56725
mp 146 5557 56726
intro 56727
dne 56728
intro 56729
intro 56730
gen 56731
gen 56732
gen 56733
gen 56734
mp 160 56589 56735
intro 56736
= 23294 17
spec 17914 8 5557
+ 262 18
= 56740 1
= 56740 13
= 1 48503
subst 56743 18995 127 5557 48616
subst 3725 127 18995 56744 7842
+ 1 14534
+ 48503 5
= 1 56747
= 56747 1
+ 14528 5
= 56750 1
+ 5 14862
spec 32 142 14938
+ 17 982
= 56754 25
spec 14198 1 14199
refl 23295
law 56757
subst 56755 143 14862 56756 56758
spec 14967 1 14968
subst 56751 23295 56752 56759 56760
subst 56751 56752 56746 56753 56761
= 56747 13
spec 14198 5 14199
refl 23328
law 56765
subst 56763 18995 14534 56764 56766
subst 56749 56290 56746 56762 56767
subst 56748 23328 56746 56768 56766
+ 142 13
+ 262 6025
= 56771 1
+ 5 48503
= 56773 8
refl 56647
law 56775
subst 56774 18995 14534 56764 56776
spec 14954 5 14960
subst 56772 56647 56746 56777 56778
= 56740 2618
refl 23294
law 56781
subst 56780 8 13 14989 56782
subst 56741 56770 56746 56779 56783
subst 56741 56746 23328 56769 56784
subst 56742 18995 127 56745 56785
subst 56741 128 17 56346 56786
mp 56738 56739 56787
intro 56788
mp 17916 5557 56789
intro 56790
gen 56791
mp 131 5557 56792
intro 56793
dne 56794
mp 2603 5557 56795
intro 56796
gen 56797
mp 131 5557 56798
intro 56799
dne 56800
intro 56801
intro 56802
gen 56803
gen 56804
gen 56805
mp 141 56737 56806
intro 56807
= 16580 1
spec 121 0 5557
= 17465 1
subst 56811 5 1 5557 17469
mp 56809 56810 56812
intro 56813
intro 56814
gen 56815
gen 56816
mp 126 56808 56817
intro 56818
= 4744 208
spec 115 51 5557
= 1 6
subst 56822 208 246 16594 56094
subst 16577 246 208 56823 16574
mp 56820 56821 56824
intro 56825
gen 56826
mp 118 56819 56827
intro 56828
spec 110 1 5557
mp 3 56830 34645
intro 56831
gen 56832
mp 113 56829 56833
intro 56834
= 16578 1
spec 105 0 5557
mp 56836 56837 16584
intro 56838
gen 56839
mp 108 56835 56840
intro 56841
= 31362 0
spec 100 0 5557
mul0 1
law 56845
mp 56843 56844 56846
intro 56847
gen 56848
mp 103 56842 56849
intro 56850
spec 95 1 5557
mp 56 56852 23809
intro 56853
gen 56854
mp 98 56851 56855
intro 56856
spec 90 51 5557
mp 53 56858 28930
intro 56859
gen 56860
mp 93 56857 56861
intro 56862
* 69 208
* 17 236
= 56864 56865
imp 84 56866
all 56867
* 5 31362
= 773 56869
ind 84
= 20533 70
= 1 35155
refl 31362
law 56874
subst 56873 31362 0 56846 56875
refl 35155
law 56877
subst 56872 0 31362 56876 56878
= 1 20533
mul0 5
law 56881
subst 56880 35155 0 56882 56878
subst 7727 35155 56869 56879 56883
mul0 59
law 56885
subst 31401 0 56869 56884 56886
mp 56870 56871 56887
* 875 6
= 56889 1
+ 82 69
+ 3887 875
= 56892 1
+ 83 69
+ 53059 875
= 56895 1
+ 59 5
* 17 56897
+ 69 17
* 127 56899
= 56900 821
= 1 5031
mulS 5 1
law 56903
refl 236
law 56905
subst 56902 236 56897 56904 56906
refl 56898
law 56908
subst 56901 56897 236 56907 56909
= 1 56900
* 127 2855
+ 53059 821
= 56912 56913
spec 19052 59 19053
spec 56914 5 56915
subst 56911 56898 56894 56916 56909
subst 56896 56898 56865 56910 56917
= 56892 19039
refl 56891
law 56920
subst 56919 82 83 5557 56921
subst 56893 56894 56865 56918 56922
mulS 69 1
law 56924
subst 56890 56891 56865 56923 56925
intro 56926
gen 56927
mp 56868 56888 56928
gen 56929
gen 56930
mp 87 56863 56931
intro 56932
* 3404 5
= 56934 1
* 1 18
* 5 3404
= 56937 1
+ 2639 64
+ 5127 18920
= 56940 1
+ 70 64
+ 163 18920
= 56943 4982
spec 66 1 5557
spec 65 5 56945
refl 56942
law 56947
subst 56944 64 59 56946 56948
= 56940 18921
spec 65 17 56945
refl 56939
law 56952
subst 56950 2639 70 56951 56953
subst 56941 56942 77 56949 56954
* 5 128
+ 5127 59
= 56956 56957
spec 73 17 50247
spec 56958 5 56959
subst 56938 56939 77 56955 56960
* 3404 1
* 1 3404
= 56962 56963
spec 66 18 5557
spec 56964 1 56965
subst 56935 56936 77 56961 56966
gen 56967
gen 56968
gen 56969
mp 81 56933 56970
intro 56971
* 17 55902
+ 69 235
= 56973 56974
imp 72 56975
all 56976
* 5 16578
+ 59 35155
= 56978 56979
ind 72
* 17 16580
= 56982 1
= 69 1
+ 59 0
+ 69 0
= 56986 2855
refl 56985
law 56988
subst 56987 0 35155 56883 56989
= 1 56986
add0 59
law 56992
subst 56991 56985 59 56993 56989
subst 56984 56985 56979 56990 56994
= 56982 70
refl 56978
law 56997
subst 56996 16578 1 16584 56998
subst 56983 59 56979 56995 56999
mp 56980 56981 57000
* 127 55916
= 57002 1
* 17 9
* 127 16491
= 57005 1
+ 68 17
* 127 18
+ 57008 127
= 57009 1
+ 71 17
+ 875 163
+ 57012 127
= 57013 1
+ 70 17
+ 69 57015
+ 875 18417
= 57017 3049
mulS 17 1
law 57019
subst 55665 235 57015 57020 55667
refl 57016
law 57022
subst 57018 57015 235 57021 57023
+ 57012 1
+ 875 4982
= 57025 57026
+ 26292 1
+ 3080 8
= 57028 57029
all 57030
spec 23 69 5557
spec 57031 70 57032
spec 57027 17 57033
subst 57014 57016 56974 57024 57034
= 57009 4672
refl 57007
law 57037
subst 57036 68 71 5557 57038
subst 57010 57011 56974 57035 57039
mulS 17 8
law 57041
subst 57006 57007 56974 57040 57042
= 57002 821
refl 56973
law 57045
subst 57044 55902 9 55919 57046
subst 57003 57004 56974 57043 57047
intro 57048
gen 57049
mp 56977 57001 57050
gen 57051
gen 57052
mp 75 56972 57053
intro 57054
= 236 54655
imp 65 57056
all 57057
= 31362 48
ind 65
= 35155 1
subst 29030 48 0 29028 29032
subst 57061 0 48 57062 56846
mp 57059 57060 57063
= 5031 1
= 56899 1
+ 64 5
= 1 48177
spec 62 1 5557
spec 61 5 57069
refl 54655
law 57071
subst 57068 54655 57067 57070 57072
= 56899 42
refl 56897
law 57075
subst 57074 59 64 5557 57076
subst 57066 57067 54655 57073 57077
subst 57065 56897 54655 57078 56904
intro 57079
gen 57080
mp 57058 57064 57081
gen 57082
mp 67 57055 57083
intro 57084
* 6 208
+ 236 208
= 57086 57087
imp 61 57088
all 57089
+ 31362 0
= 54790 57091
ind 61
= 54794 1
+ 35155 0
= 1 57095
add0 31362
law 57097
refl 57091
law 57099
subst 57096 57091 31362 57098 57100
subst 7727 31362 57091 57101 56876
subst 57094 0 57091 57102 54798
mp 57092 57093 57103
* 183 6
= 57105 1
+ 655 183
= 57107 1
+ 60 6
+ 69 5
+ 57110 183
= 57111 1
+ 60 5
s 57113
+ 57110 17
s 57115
= 57116 1
+ 56897 1
s 57118
+ 56899 5
s 57120
= 57121 1
+ 56897 208
+ 56899 6
= 57124 56117
refl 57123
law 57126
subst 57125 56897 236 56907 57127
= 1 57124
addS 56897 1
law 57130
subst 57129 57123 57119 57131 57127
subst 57122 57123 57087 57128 57132
= 57116 208
+ 57110 1
+ 2855 5
= 57135 57136
+ 965 1
+ 3049 5
= 57138 57139
all 57140
spec 29 59 5557
spec 57141 1 57142
spec 57137 5 57143
refl 57114
law 57145
subst 57134 57113 57118 57144 57146
subst 57117 57119 57087 57133 57147
addS 60 5
law 57149
subst 57112 57114 57087 57148 57150
= 57107 20425
subst 57152 58 60 5557 54912
subst 57108 57109 57087 57151 57153
mulS 6 1
law 57155
subst 57106 54910 57087 57154 57156
intro 57157
gen 57158
mp 57090 57104 57159
gen 57160
mp 63 57085 57161
intro 57162
* 51 208
= 57164 208
imp 56 57165
all 57166
* 51 0
= 57168 0
ind 56
mul0 51
law 57171
mp 57169 57170 57172
* 51 6
= 57174 1
+ 55 51
+ 380 51
= 57177 1
+ 55 0
s 57179
+ 380 0
s 57181
= 57182 1
subst 39817 55 1 5557 39819
= 57182 208
add0 55
law 57186
refl 57180
law 57188
subst 57185 57179 55 57187 57189
subst 57183 39808 208 57184 57190
addS 55 0
law 57192
subst 57178 57180 208 57191 57193
mulS 51 1
law 57195
subst 57175 57176 208 57194 57196
intro 57197
gen 57198
mp 57167 57173 57199
mp 57 57163 57200
intro 57201
= 43357 1
+ 31362 1
+ 35155 5
= 57205 1
= 57205 13
refl 57204
law 57208
subst 57207 31362 0 56846 57209
subst 57206 2 1 34645 57210
mulS 1 0
law 57212
subst 57203 57204 1 57211 57213
gen 57214
mp 54 57202 57215
intro 57216
* 0 208
= 57218 0
imp 49 57219
all 57220
* 0 0
= 57222 0
ind 49
mul0 0
law 57225
mp 57223 57224 57226
* 0 6
= 57228 1
+ 48 0
+ 29029 0
= 57231 1
add0 48
law 57233
subst 57232 48 0 5557 57234
mulS 0 1
law 57236
subst 57229 57230 0 57235 57237
intro 57238
gen 57239
mp 57221 57227 57240
mp 50 57217 57241
intro 57242
= 128 25
imp 57244 25375
= 143 8
imp 57246 27823
all 57247
spec 40 17 5557
spec 57248 5 57249
spec 57245 1 57250
= 150 1
spec 14 5 16573
subst 9376 13 8 57253 5557
subst 57252 42 8 57254 35985
mp 36 57251 57255
intro 57256
gen 57257
gen 57258
gen 57259
mp 47 57243 57260
intro 57261
+ 17 208
= 57263 55902
imp 57264 37
imp 38 57265
all 57266
= 16580 16578
imp 57268 119
ind 38
subst 56811 16578 1 16584 5557
subst 3095 16580 1 57271 56132
intro 57272
mp 57269 57270 57273
= 56164 9
inj 25 8
law 57276
+ 127 6
= 57278 1
subst 57279 55902 9 55919 5557
= 1 57278
addS 17 1
law 57282
refl 57263
law 57284
subst 57281 57263 56164 57283 57285
subst 56166 57263 9 57280 57286
mp 57275 57277 57287
mp 36 5557 57288
intro 57289
intro 57290
gen 57291
mp 57267 57274 57292
gen 57293
gen 57294
mp 41 57262 57295
intro 57296
+ 127 18
= 57298 1
+ 3404 5
= 57300 1
spec 16804 1 16805
= 57300 13
refl 19
law 57304
subst 57303 18 6025 9414 57305
subst 57301 14974 31 57302 57306
= 1 57300
= 11731 50800
spec 23330 5 23331
spec 57309 1 57310
subst 57308 19 20 57311 57305
subst 57299 19 31 57307 57312
gen 57313
gen 57314
gen 57315
mp 35 57297 57316
intro 57317
+ 17 13
+ 150 17
= 1 57320
spec 23330 1 23331
spec 9428 5 57322
refl 26
law 57324
subst 57321 26 57319 57323 57325
= 57298 128
refl 20
law 57328
subst 57327 8 13 14989 57329
subst 57299 57319 26 57326 57330
subst 57301 20 26 57331 57311
gen 57332
gen 57333
gen 57334
mp 30 57318 57335
intro 57336
+ 18 208
+ 17 55902
= 57338 57339
imp 21 57340
all 57341
+ 8 0
+ 5 16578
= 57343 57344
ind 21
+ 18 0
= 57347 1
= 18 25
subst 57349 1 16578 20489 31662
add0 8
law 57351
subst 57348 8 57344 57350 57352
mp 57345 57346 57353
+ 3404 6
= 57355 1
s 19
s 57300
= 57358 1
s 20
s 57298
= 57361 1
+ 17 9
+ 127 16491
= 57364 128
refl 57363
law 57366
subst 57365 9 55902 55922 57367
= 1 57364
addS 17 8
law 57370
subst 57369 57363 57360 57371 57367
subst 57362 57363 57339 57368 57372
= 57358 208
refl 57357
law 57375
subst 57374 19 20 5557 57376
subst 57359 57360 57339 57373 57377
addS 18 1
law 57379
subst 57356 57357 57339 57378 57380
intro 57381
gen 57382
mp 57342 57354 57383
gen 57384
gen 57385
mp 24 57337 57386
intro 57387
= 55902 52452
imp 14 57389
all 57390
= 16578 2
ind 14
= 1 9301
refl 2
law 57395
subst 57394 2 1 34645 57396
subst 56809 1 2 57397 16584
mp 57392 57393 57398
s 13
= 1 52455
spec 11 1 5557
spec 10 5 57402
subst 57401 52452 57400 57403 52484
= 16491 208
refl 9
law 57406
subst 57405 8 13 5557 57407
subst 55915 57400 52452 57404 57408
subst 56128 9 52452 57409 55919
intro 57410
gen 57411
mp 57391 57399 57412
gen 57413
mp 16 57388 57414
intro 57415
+ 6 208
s 55902
= 57417 57418
imp 10 57419
all 57420
+ 208 0
= 57422 16579
ind 10
+ 6 0
= 57425 1
subst 56075 1 16578 20489 56094
add0 208
law 57428
subst 57426 208 16579 57427 57429
mp 57423 57424 57430
+ 183 6
= 57432 1
s 7
s 52458
= 57435 1
s 9
= 16527 208
refl 57437
law 57439
subst 57438 9 55902 55922 57440
= 57435 208
refl 57434
law 57443
subst 57442 7 9 5557 57444
subst 57436 57437 57418 57441 57445
addS 6 1
law 57447
subst 57433 57434 57418 57446 57448
intro 57449
gen 57450
mp 57421 57431 57451
gen 57452
mp 12 57416 57453
intro 57454
+ 0 208
= 57456 208
imp 3 57457
all 57458
= 14209 0
ind 3
mp 57460 57461 14212
+ 0 6
= 57463 1
s 2
s 9301
= 57466 208
refl 57465
law 57468
subst 57467 2 1 5557 57469
addS 0 1
law 57471
subst 57464 57465 208 57470 57472
intro 57473
gen 57474
mp 57459 57462 57475
mp 4 57455 57476"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 11
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 17
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 7
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 3
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 9
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 1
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
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 11 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 3 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 17 result21
    (link Peanis.Theory.pa target part21.rest 7 result22
    (link Peanis.Theory.pa target part22.rest 3 result23
    (link Peanis.Theory.pa target part23.rest 9 result24
    (link Peanis.Theory.pa target part24.rest 1 result25
    (link Peanis.Theory.pa target part25.rest 1 result26
    (link Peanis.Theory.pa target part26.rest 1 result27 bodyOk))))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n7 : Nat, (((n2 + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 + n7) = n3) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n4) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n4) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → ((n5 + n6) = n1))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))) → (((n2 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)))))))) → ((((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n3)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n2 + n7) = n3) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n4) = n8))))))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n4))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n4 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → False) → (n5 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n0))))) → False) → (n6 = 0))) → ((n5 + n6) = n1))))))))))))))) :=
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
