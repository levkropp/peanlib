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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
+ 83 2
v n10
= 84 85
imp 86 10
all 87
imp 88 10
v n9
s 90
+ 91 2
* 83 26
s 93
= 92 94
imp 95 10
all 96
imp 97 10
* 2 94
+ 99 90
= 33 100
imp 101 10
all 102
imp 103 10
imp 104 10
imp 98 105
imp 106 10
v n11
= 3 108
imp 109 10
all 110
imp 111 10
* 1 90
s 113
= 25 114
imp 115 10
all 116
imp 117 10
* 2 114
+ 119 14
= 85 120
imp 121 10
all 122
imp 123 10
imp 124 10
imp 118 125
imp 126 10
s 1
* 128 90
s 129
= 32 130
imp 131 10
all 132
imp 133 10
* 2 130
+ 135 6
= 85 136
imp 137 10
all 138
imp 139 10
imp 140 10
imp 134 141
imp 142 10
v n12
= 144 82
= 2 82
imp 145 146
v n13
= 84 148
imp 149 10
all 150
imp 151 10
v n14
= 32 153
imp 154 10
all 155
imp 156 10
* 148 6
+ 158 2
= 159 14
imp 160 10
imp 157 161
imp 162 10
imp 163 10
all 164
imp 165 10
imp 152 166
imp 167 10
imp 147 168
imp 169 10
imp 143 170
imp 127 171
imp 112 172
all 173
all 174
all 175
v n5
s 177
+ 178 2
s 40
* 180 26
s 181
= 179 182
imp 183 10
all 184
imp 185 10
* 2 182
+ 187 177
= 33 188
imp 189 10
all 190
imp 191 10
imp 192 10
imp 186 193
imp 194 10
= 90 82
= 0 4
imp 196 197
+ 5 2
= 199 85
imp 200 10
all 201
imp 202 10
* 85 2
+ 204 4
= 205 177
imp 206 10
all 207
imp 208 10
imp 209 10
imp 203 210
imp 211 10
imp 89 212
imp 213 10
imp 198 214
imp 215 10
s 83
+ 217 2
* 83 6
s 219
= 218 220
imp 221 10
all 222
imp 223 10
* 2 220
+ 225 83
= 14 226
imp 227 10
all 228
imp 229 10
imp 230 10
imp 224 231
imp 232 10
= 25 144
imp 234 10
all 235
imp 236 10
* 6 153
s 238
+ 239 2
s 24
* 241 0
s 242
= 240 243
imp 244 10
all 245
imp 246 10
* 2 243
+ 248 238
= 4 249
imp 250 10
all 251
imp 252 10
imp 253 10
imp 247 254
imp 255 10
imp 64 256
imp 237 257
all 258
all 259
s 85
* 261 6
s 262
= 179 263
imp 264 10
all 265
imp 266 10
* 2 263
+ 268 177
= 14 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 267 274
imp 275 10
imp 276 10
imp 260 277
imp 278 10
imp 279 10
imp 233 280
imp 281 10
imp 282 10
all 283
imp 284 10
imp 285 10
all 286
imp 287 10
= 14 82
= 6 82
imp 289 290
= 84 0
imp 292 10
all 293
imp 294 10
= 32 4
imp 296 10
all 297
imp 298 10
* 0 14
+ 300 2
= 301 90
imp 302 10
imp 299 303
imp 304 10
imp 305 10
all 306
imp 307 10
imp 295 308
imp 309 10
imp 291 310
imp 311 10
= 2 6
imp 196 313
= 32 85
imp 315 10
all 316
imp 317 10
+ 204 6
= 319 14
imp 320 10
all 321
imp 322 10
imp 323 10
imp 318 324
imp 325 10
imp 89 326
imp 327 10
imp 314 328
imp 329 10
= 0 2
imp 330 331
imp 312 332
imp 288 333
imp 216 334
imp 195 335
imp 176 336
imp 107 337
imp 89 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
imp 349 10
imp 81 350
imp 351 10"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 169 0
imp 734 89
all 735
imp 736 89
* 5 512
s 738
+ 739 1
s 168
* 741 112
s 742
= 740 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 738
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 325 756
imp 737 757
all 758
all 759
= 665 720
imp 761 89
all 762
imp 763 89
+ 725 112
= 17 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 772 89
imp 760 773
imp 774 89
imp 775 89
imp 733 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
= 1 51
imp 784 785
all 786
all 787
+ 69 1
= 789 112
imp 790 89
imp 423 791
imp 792 89
= 17 0
= 5 0
imp 794 795
= 7 127
imp 797 89
all 798
imp 799 89
+ 348 1
= 801 127
imp 802 89
imp 800 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 493 808
imp 809 89
imp 796 810
imp 811 89
imp 793 812
all 813
all 814
all 815
all 816
* 5 364
s 818
+ 819 1
= 820 743
imp 821 89
all 822
imp 823 89
+ 748 818
= 127 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 824 830
imp 831 89
imp 325 832
imp 737 833
all 834
all 835
imp 733 89
imp 836 837
imp 838 89
imp 839 89
imp 733 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
all 848
* 168 690
s 850
= 7 851
imp 852 89
all 853
imp 854 89
v n9
* 1 851
+ 857 5
= 856 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 855 863
imp 864 89
imp 865 528
imp 511 866
all 867
all 868
= 169 112
imp 870 89
all 871
imp 872 89
= 364 643
imp 874 89
all 875
imp 876 89
imp 877 89
imp 641 878
imp 879 89
imp 880 528
imp 873 881
imp 869 882
all 883
all 884
all 885
all 886
all 887
all 888
all 889
* 5 519
s 891
+ 892 1
= 893 743
imp 894 89
all 895
imp 896 89
+ 748 891
= 127 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 325 905
imp 683 906
all 907
all 908
imp 679 89
imp 909 910
imp 911 89
imp 912 89
imp 733 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
s 512
= 169 922
imp 923 89
all 924
imp 925 89
imp 926 906
all 927
all 928
* 112 364
s 930
+ 931 1
s 561
* 933 5
s 934
= 932 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 930
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 89
imp 929 949
imp 950 89
imp 951 89
imp 733 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 921 960
all 961
all 962
all 963
imp 921 89
all 965
imp 966 89
all 967
all 968
= 665 935
imp 970 89
all 971
imp 972 89
+ 940 112
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 973 979
imp 980 89
imp 981 89
imp 929 982
imp 983 89
imp 984 89
imp 733 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 169 519
imp 994 89
all 995
imp 996 89
* 5 690
s 998
+ 999 1
= 1000 743
imp 1001 89
all 1002
imp 1003 89
+ 748 998
= 127 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1004 1010
imp 1011 89
imp 325 1012
imp 997 1013
all 1014
all 1015
* 563 5
s 1017
= 665 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 112
= 17 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
imp 1031 89
imp 1016 1032
imp 1033 89
imp 1034 89
imp 733 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
* 1 112
= 5 1044
imp 1045 89
imp 1043 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 993 1051
all 1052
all 1053
all 1054
= 562 1018
imp 1056 89
all 1057
imp 1058 89
+ 1023 127
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 1016 1068
imp 1069 89
imp 1070 89
imp 733 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1043 104
imp 1079 1080
all 1081
all 1082
all 1083
all 1084
s 519
= 169 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 1013
all 1091
all 1092
s 563
* 1094 5
s 1095
= 665 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 112
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
imp 1109 89
imp 1093 1110
imp 1111 89
imp 1112 89
imp 733 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
* 5 112
= 1 1122
imp 1121 1123
imp 1079 1124
all 1125
all 1126
all 1127
all 1128
= 112 0
imp 1130 795
= 7 364
imp 1132 89
all 1133
imp 1134 89
= 147 364
imp 1136 89
imp 1135 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 359 1142
imp 1143 89
imp 1131 1144
imp 1145 89
imp 794 191
+ 148 1
= 1148 17
imp 1149 89
imp 800 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 493 1155
imp 1156 89
imp 1147 1157
imp 1158 89
= 348 0
imp 1160 191
* 127 112
= 216 1162
imp 1163 89
all 1164
imp 1165 89
* 364 127
= 7 1167
imp 1168 89
all 1169
imp 1170 89
* 1162 5
+ 1172 1
= 1173 364
imp 1174 89
imp 1171 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1166 1180
imp 1181 89
imp 1161 1182
imp 1183 89
imp 1159 1184
imp 1146 1185
imp 493 1186
imp 359 1187
all 1188
all 1189
all 1190
all 1191
all 1192
imp 921 229
all 1194
all 1195
imp 229 1196
all 1197
= 665 364
imp 1199 89
all 1200
imp 1201 89
+ 1162 17
= 1203 364
imp 1204 89
imp 1202 1205
imp 1206 89
* 127 5
+ 1208 1
= 1209 364
imp 1210 89
imp 1135 1211
imp 1212 89
= 112 5
= 17 1
imp 1215 89
imp 1214 1216
imp 1217 89
imp 1213 1218
imp 1207 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 5 112
imp 794 1227
+ 238 17
= 1229 127
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 873 1234
imp 1235 89
imp 493 1236
imp 1237 89
imp 1228 1238
imp 1239 89
= 1 112
imp 794 1241
+ 238 5
= 1243 127
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 423 1248
imp 1249 89
imp 493 1250
imp 1251 89
imp 1242 1252
imp 1253 89
imp 1254 104
imp 1240 1255
all 1256
all 1257
all 1258
all 1259
= 1148 127
imp 1261 89
imp 800 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 493 1267
imp 1268 89
imp 1147 1269
imp 1270 89
imp 1271 104
imp 812 1272
all 1273
all 1274
all 1275
all 1276
v n10
= 216 1278
imp 1279 89
all 1280
imp 1281 89
s 856
+ 1283 1
* 51 512
s 1285
= 1284 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 856
= 519 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
v n11
= 665 1300
imp 1301 89
all 1302
imp 1303 89
* 283 856
s 1305
= 169 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 17
= 1278 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
s 283
* 1320 856
s 1321
= 7 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 5
= 1278 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
v n12
= 1336 0
imp 1337 191
v n13
= 216 1339
imp 1340 89
all 1341
imp 1342 89
v n14
= 7 1344
imp 1345 89
all 1346
imp 1347 89
* 1339 5
+ 1349 1
= 1350 17
imp 1351 89
imp 1348 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1343 1357
imp 1358 89
imp 1338 1359
imp 1360 89
imp 1335 1361
imp 1319 1362
imp 1304 1363
all 1364
all 1365
all 1366
+ 563 1
s 690
* 1369 512
s 1370
= 1368 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 364
= 519 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
= 856 0
= 112 127
imp 1385 1386
= 562 1278
imp 1388 89
all 1389
imp 1390 89
* 1278 1
+ 1392 127
= 1393 364
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1282 1400
imp 1401 89
imp 1387 1402
imp 1403 89
= 169 1336
imp 1405 89
all 1406
imp 1407 89
* 5 1344
s 1409
+ 1410 1
= 1411 743
imp 1412 89
all 1413
imp 1414 89
+ 748 1409
= 127 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1415 1421
imp 1422 89
imp 325 1423
imp 1408 1424
all 1425
all 1426
s 1278
* 1428 5
s 1429
= 1368 1430
imp 1431 89
all 1432
imp 1433 89
* 1 1430
+ 1435 364
= 17 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1434 1441
imp 1442 89
imp 1443 89
imp 1427 1444
imp 1445 89
imp 1446 89
imp 733 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
= 801 856
imp 1456 89
imp 800 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 493 1462
imp 1463 89
imp 796 1464
imp 1465 89
= 1 5
imp 1385 1467
= 7 1278
imp 1469 89
all 1470
imp 1471 89
+ 1392 5
= 1473 17
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 1282 1480
imp 1481 89
imp 1468 1482
imp 1483 89
= 112 1
imp 1484 1485
imp 1466 1486
imp 1455 1487
imp 1404 1488
imp 1384 1489
imp 1367 1490
imp 1299 1491
imp 1282 1492
all 1493
all 1494
all 1495
all 1496
all 1497
all 1498
all 1499
all 1500
all 1501
all 1502
hyp
mp 716 1504 1504
mp 1503 1505 1504
intro 1506
intro 1507
= 8 856
imp 1509 89
all 1510
imp 1511 89
v n17
* 5 1513
s 1514
+ 1515 1
= 1516 743
imp 1517 89
all 1518
imp 1519 89
+ 748 1514
= 127 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 325 1528
imp 997 1529
all 1530
all 1531
imp 1532 1068
imp 1533 89
imp 1534 89
imp 733 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 7 1306
imp 1544 89
all 1545
imp 1546 89
+ 1311 5
= 1278 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 795 191
= 789 1336
imp 1557 89
imp 423 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 225 1563
imp 1564 89
imp 1556 1565
imp 1566 89
imp 1555 1567
imp 1543 1568
all 1569
all 1570
imp 1512 1571
all 1572
imp 1385 1214
= 1393 17
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1391 1579
imp 1580 89
imp 1282 1581
imp 1582 89
imp 1574 1583
imp 1584 89
= 1278 0
= 127 17
imp 1586 1587
= 216 1300
imp 1589 89
all 1590
imp 1591 89
= 1368 1300
imp 1593 89
all 1594
imp 1595 89
* 1300 1
+ 1597 364
= 1598 112
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1592 1605
imp 1606 89
imp 1588 1607
imp 1608 89
= 1 17
imp 1586 1610
= 7 1300
imp 1612 89
all 1613
imp 1614 89
+ 1597 5
= 1616 112
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
imp 1592 1623
imp 1624 89
imp 1611 1625
imp 1626 89
= 127 1
imp 1627 1628
imp 1609 1629
= 1300 0
imp 1631 1227
= 216 1336
imp 1633 89
all 1634
imp 1635 89
* 1336 1
+ 1637 17
= 1638 127
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1408 1643
imp 1644 89
imp 1636 1645
imp 1646 89
imp 1632 1647
imp 1648 89
imp 1631 1241
= 7 1336
imp 1651 89
all 1652
imp 1653 89
+ 1637 5
= 1655 127
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 1636 1662
imp 1663 89
imp 1650 1664
imp 1665 89
imp 1666 104
imp 1649 1667
all 1668
= 5 127
imp 794 1670
= 1229 364
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 873 1676
imp 1677 89
imp 493 1678
imp 1679 89
imp 1671 1680
imp 1681 89
= 1 127
imp 794 1683
= 1243 364
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 423 1689
imp 1690 89
imp 493 1691
imp 1692 89
imp 1684 1693
imp 1694 89
imp 1695 104
imp 1682 1696
all 1697
all 1698
spec 1259 5 1504
spec 1699 856 1700
spec 1669 112 1701
spec 1630 1 1702
imp 1586 1628
= 1598 5
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1596 1709
imp 1710 89
imp 1592 1711
imp 1712 89
imp 1704 1713
imp 1714 89
= 127 0
imp 794 1716
+ 930 1
= 1718 856
imp 1719 89
imp 800 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 493 1725
imp 1726 89
imp 1717 1727
imp 1728 89
imp 1130 794
+ 1162 1
= 1731 1278
imp 1732 89
imp 1135 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 359 1738
imp 1739 89
imp 1730 1740
imp 1741 89
imp 1130 191
= 1209 1278
imp 1744 89
imp 1135 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 359 1750
imp 1751 89
imp 1743 1752
imp 1753 89
imp 1754 1215
imp 1742 1755
imp 1716 795
= 216 364
imp 1758 89
all 1759
imp 1760 89
= 7 512
imp 1762 89
all 1763
imp 1764 89
* 364 17
+ 1766 1
= 1767 1300
imp 1768 89
imp 1765 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1761 1774
imp 1775 89
imp 1757 1776
imp 1777 89
imp 1716 191
* 364 5
+ 1780 1
= 1781 1300
imp 1782 89
imp 1765 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1761 1788
imp 1789 89
imp 1779 1790
imp 1791 89
imp 1792 104
imp 1778 1793
all 1794
= 801 1336
imp 1796 89
imp 800 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 493 1802
imp 1803 89
imp 796 1804
imp 1805 89
= 1148 1336
imp 1807 89
imp 800 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 493 1813
imp 1814 89
imp 1147 1815
imp 1816 89
imp 1817 104
imp 1806 1818
all 1819
all 1820
spec 1276 690 1504
spec 1821 17 1822
spec 1795 5 1823
spec 1756 127 1824
mp 1466 1825 1504
= 169 1339
imp 1827 89
all 1828
imp 1829 89
v n15
* 5 1831
s 1832
+ 1833 1
= 1834 743
imp 1835 89
all 1836
imp 1837 89
+ 748 1832
= 127 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 325 1846
imp 1830 1847
all 1848
all 1849
+ 922 1
s 1300
* 1852 5
s 1853
= 1851 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 512
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
imp 1867 89
imp 1850 1868
imp 1869 89
imp 1870 89
imp 733 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
* 1283 519
s 1880
= 7 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 5
= 690 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
imp 1894 1754
imp 1879 1895
= 169 1344
imp 1897 89
all 1898
imp 1899 89
v n16
* 5 1901
s 1902
+ 1903 1
= 1904 743
imp 1905 89
all 1906
imp 1907 89
+ 748 1902
= 127 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 325 1916
imp 1900 1917
all 1918
all 1919
s 1336
* 1921 5
s 1922
= 562 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 733 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
* 1428 690
s 1949
= 7 1950
imp 1951 89
all 1952
imp 1953 89
* 1 1950
+ 1955 5
= 856 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1954 1961
imp 1962 89
= 789 1300
imp 1964 89
imp 423 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 225 1970
imp 1971 89
imp 1556 1972
imp 1973 89
imp 1963 1974
imp 1948 1975
all 1976
+ 690 1
= 1978 690
imp 1979 89
all 1980
imp 1981 89
spec 1572 519 1504
spec 92 519 1504
mp 1982 1983 1984
spec 1977 17 1985
spec 1896 127 1986
mp 1455 1987 1504
mp 1384 1988 1504
mp 1729 1826 1989
refl 5
law 1991
subst 1610 5 127 1990 1992
subst 1715 127 5 1993 1504
mp 1585 1703 1994
mp 1484 1995 1504
intro 1996
= 7 856
imp 1998 89
all 1999
imp 2000 89
imp 1090 1529
all 2002
all 2003
= 562 1096
imp 2005 89
all 2006
imp 2007 89
+ 1101 127
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
imp 2016 89
imp 2004 2017
imp 2018 89
imp 2019 89
imp 733 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1335 1567
imp 2028 2029
all 2030
all 2031
imp 2001 2032
imp 1572 2033
all 2034
= 2 690
imp 2036 89
all 2037
imp 2038 89
imp 737 1917
all 2040
all 2041
= 562 720
imp 2043 89
all 2044
imp 2045 89
+ 725 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 2042 2055
imp 2056 89
imp 2057 89
imp 733 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
* 51 690
s 2067
= 7 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 5
= 856 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 1974
imp 2066 2082
all 2083
all 2084
imp 2039 2085
ind 1572
+ 1852 1
= 2088 2068
imp 2089 89
all 2090
imp 2091 89
+ 2073 1300
= 856 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
* 51 856
s 2101
= 169 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 17
= 1278 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
= 7 2102
imp 2116 89
all 2117
imp 2118 89
+ 2107 5
= 1278 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
imp 2127 104
imp 2115 2128
* 51 1278
s 2130
= 169 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 17
= 1300 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
= 7 2131
imp 2145 89
all 2146
imp 2147 89
+ 2136 5
= 1300 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 104
imp 2144 2157
all 2158
* 283 1300
s 2160
= 169 2161
imp 2162 89
all 2163
imp 2164 89
* 1 2161
+ 2166 17
= 1336 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2165 2172
imp 2173 89
= 7 2161
imp 2175 89
all 2176
imp 2177 89
+ 2166 5
= 1336 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2178 2184
imp 2185 89
imp 2186 104
imp 2174 2187
all 2188
all 2189
= 1339 462
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 460 2195
imp 2196 89
= 1339 617
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 616 2202
imp 2203 89
imp 2204 104
imp 2197 2205
all 2206
all 2207
all 2208
spec 630 690 1504
spec 2209 519 2210
spec 2190 0 2211
spec 2159 1 2212
spec 2129 1278 2213
mp 2081 2214 1504
mp 2100 2215 1504
refl 1
law 2217
subst 1467 1 1278 2216 2218
imp 191 1631
* 5 1336
+ 2221 1
= 2222 1336
imp 2223 89
imp 379 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 229 2229
imp 2230 89
imp 2220 2231
imp 2232 89
imp 737 1529
all 2234
all 2235
imp 2236 773
imp 2237 89
imp 2238 89
imp 733 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 785
spec 787 1300 1504
spec 2248 5 2249
mp 2066 2250 1504
subst 1610 5 51 2251 1992
= 216 51
imp 2253 89
all 2254
imp 2255 89
+ 2130 0
= 2257 1278
imp 2258 89
imp 2256 2259
imp 2260 89
= 7 51
imp 2262 89
all 2263
imp 2264 89
* 51 1300
+ 2266 1
= 2267 1300
imp 2268 89
imp 2265 2269
imp 2270 89
= 51 0
imp 2272 1631
* 51 1336
+ 2274 1
= 2275 1336
imp 2276 89
imp 2265 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2256 2282
imp 2283 89
imp 2273 2284
imp 2285 89
imp 2271 2286
+ 719 1
= 2288 1336
imp 2289 89
imp 2265 2290
imp 2291 89
imp 2272 795
* 51 17
+ 2294 1
= 2295 1339
imp 2296 89
imp 2265 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2256 2302
imp 2303 89
imp 2293 2304
imp 2305 89
imp 2292 2306
all 2307
= 789 1339
imp 2309 89
imp 423 2310
imp 2311 89
= 801 1344
imp 2313 89
imp 800 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 493 2319
imp 2320 89
imp 796 2321
imp 2322 89
imp 2312 2323
all 2324
all 2325
spec 816 1278 1504
spec 2326 51 2327
spec 2308 1278 2328
spec 2287 0 2329
spec 220 0 1504
mp 2256 1504 2331
+ 2266 0
= 2333 1
+ 1278 0
add0 1278
law 2336
+ 1 0
= 2333 2338
spec 56 1278 1504
refl 2257
law 2341
subst 2339 2130 1278 2340 2342
subst 2334 2335 1278 2337 2343
mp 2258 2332 2344
intro 2345
mp 2261 2330 2346
subst 2233 51 5 2252 2347
subst 1817 1278 1 2219 2348
intro 2349
intro 2350
gen 2351
gen 2352
intro 2353
mp 2086 2087 2354
= 169 690
imp 2356 89
all 2357
imp 2358 89
v n18
* 5 2360
s 2361
+ 2362 1
= 2363 743
imp 2364 89
all 2365
imp 2366 89
+ 748 2361
= 127 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 325 2375
imp 2359 2376
all 2377
all 2378
* 922 5
s 2380
= 665 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 112
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 2394 89
imp 2379 2395
imp 2396 89
imp 2397 89
imp 733 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
v n19
* 5 2409
s 2410
+ 2411 1
= 2412 743
imp 2413 89
all 2414
imp 2415 89
+ 748 2410
= 127 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
imp 325 2424
imp 683 2425
all 2426
all 2427
imp 2428 910
imp 2429 89
imp 2430 89
imp 733 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
spec 968 1336 1504
spec 2442 17 2443
= 801 1339
imp 2445 89
imp 800 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 493 2451
imp 2452 89
imp 796 2453
imp 2454 89
* 563 1300
s 2456
= 7 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 5
= 1336 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
imp 2470 89
all 2471
* 168 1336
s 2473
= 7 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 5
= 1339 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
= 1344 318
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 307 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
all 2500
spec 335 1278 1504
spec 2501 856 2502
spec 2490 112 2503
= 1731 1344
imp 2505 89
imp 1135 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 359 2511
imp 2512 89
imp 1730 2513
imp 2514 89
imp 191 1130
* 5 127
+ 2517 1
= 2518 1831
imp 2519 89
imp 379 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 229 2525
imp 2526 89
imp 2516 2527
imp 2528 89
= 169 1283
imp 2530 89
all 2531
imp 2532 89
imp 2533 2425
all 2534
all 2535
s 1086
* 2537 5
s 2538
= 1851 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 512
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
imp 2552 89
imp 2536 2553
imp 2554 89
imp 2555 89
imp 733 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
= 169 856
imp 2565 89
all 2566
imp 2567 89
imp 2568 2425
all 2569
all 2570
* 1086 5
s 2572
= 562 2573
imp 2574 89
all 2575
imp 2576 89
* 1 2573
+ 2578 127
= 17 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
imp 2586 89
imp 2571 2587
imp 2588 89
imp 2589 89
imp 733 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
= 169 1278
imp 2599 89
all 2600
imp 2601 89
v n20
* 5 2603
s 2604
+ 2605 1
= 2606 743
imp 2607 89
all 2608
imp 2609 89
+ 748 2604
= 127 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 325 2618
imp 2602 2619
all 2620
all 2621
* 1369 5
s 2623
= 1368 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 364
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
imp 2637 89
imp 2622 2638
imp 2639 89
imp 2640 89
imp 733 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
= 169 1428
imp 2650 89
all 2651
imp 2652 89
imp 2653 2619
all 2654
all 2655
s 1369
* 2657 5
s 2658
= 665 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 112
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2656 2673
imp 2674 89
imp 2675 89
imp 733 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
* 17 1831
= 1 2685
imp 2684 2686
imp 2649 2687
= 169 1300
imp 2689 89
all 2690
imp 2691 89
v n21
* 5 2693
s 2694
+ 2695 1
= 2696 743
imp 2697 89
all 2698
imp 2699 89
+ 748 2694
= 127 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 325 2708
imp 2692 2709
all 2710
all 2711
* 1283 5
s 2713
= 562 2714
imp 2715 89
all 2716
imp 2717 89
* 1 2714
+ 2719 127
= 17 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2718 2725
imp 2726 89
imp 2727 89
imp 2712 2728
imp 2729 89
imp 2730 89
imp 733 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
= 169 1852
imp 2740 89
all 2741
imp 2742 89
imp 2743 2709
all 2744
all 2745
s 1283
* 2747 5
s 2748
= 665 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 112
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
imp 2762 89
imp 2746 2763
imp 2764 89
imp 2765 89
imp 733 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
= 1 1902
imp 2774 2775
imp 2739 2776
all 2777
v n22
* 5 2779
s 2780
+ 2781 1
= 2782 743
imp 2783 89
all 2784
imp 2785 89
+ 748 2780
= 127 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
imp 325 2794
imp 997 2795
all 2796
all 2797
imp 2798 1068
imp 2799 89
imp 2800 89
imp 733 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 1090 2795
all 2810
all 2811
imp 2812 1110
imp 2813 89
imp 2814 89
imp 733 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 1 1514
imp 2823 2824
imp 2809 2825
all 2826
all 2827
spec 1128 1344 1504
spec 2828 127 2829
spec 2778 5 2830
spec 2688 112 2831
mp 2598 2832 1504
mp 2564 2833 1504
refl 112
law 2835
subst 1683 112 1409 2834 2836
= 1344 0
imp 2838 794
= 216 1831
imp 2840 89
all 2841
imp 2842 89
= 7 1901
imp 2844 89
all 2845
imp 2846 89
* 1831 112
+ 2848 1
= 2849 5
imp 2850 89
imp 2847 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2843 2856
imp 2857 89
imp 2839 2858
imp 2859 89
= 789 1344
imp 2861 89
imp 423 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 225 2867
imp 2868 89
imp 1556 2869
imp 2870 89
= 216 1901
imp 2872 89
all 2873
imp 2874 89
= 801 1831
imp 2876 89
imp 800 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 493 2882
imp 2883 89
imp 796 2884
imp 2885 89
= 1831 0
imp 2887 191
= 7 1513
imp 2889 89
all 2890
imp 2891 89
* 1901 5
+ 2893 1
= 2894 17
imp 2895 89
imp 2892 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2875 2901
imp 2902 89
imp 2888 2903
imp 2904 89
= 2685 0
imp 2906 191
* 112 1901
= 216 2908
imp 2909 89
all 2910
imp 2911 89
* 127 1513
= 7 2913
imp 2914 89
all 2915
imp 2916 89
* 2908 5
+ 2918 1
= 2919 1831
imp 2920 89
imp 2917 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2912 2926
imp 2927 89
imp 2907 2928
imp 2929 89
imp 2905 2930
imp 2886 2931
imp 2875 2932
imp 493 2933
= 216 1513
imp 2935 89
all 2936
imp 2937 89
= 147 1901
imp 2939 89
imp 1135 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 359 2945
imp 2946 89
imp 1131 2947
imp 2948 89
= 1901 0
imp 2950 191
= 7 2360
imp 2952 89
all 2953
imp 2954 89
* 1513 5
+ 2956 1
= 2957 17
imp 2958 89
imp 2955 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2938 2964
imp 2965 89
imp 2951 2966
imp 2967 89
= 2908 0
imp 2969 191
= 216 2913
imp 2971 89
all 2972
imp 2973 89
* 364 2360
= 7 2975
imp 2976 89
all 2977
imp 2978 89
* 2913 5
+ 2980 1
= 2981 1901
imp 2982 89
imp 2979 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2974 2988
imp 2989 89
imp 2970 2990
imp 2991 89
imp 2968 2992
imp 2949 2993
imp 2938 2994
imp 359 2995
all 2996
= 1767 1513
imp 2998 89
imp 1765 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 1761 3004
imp 3005 89
imp 1757 3006
imp 3007 89
= 146 0
imp 3009 191
* 364 112
= 216 3011
imp 3012 89
all 3013
imp 3014 89
* 512 127
= 7 3016
imp 3017 89
all 3018
imp 3019 89
* 3011 5
+ 3021 1
= 3022 1513
imp 3023 89
imp 3020 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3015 3029
imp 3030 89
imp 3010 3031
imp 3032 89
imp 1159 3033
imp 3008 3034
imp 493 3035
imp 1761 3036
all 3037
all 3038
= 147 2360
imp 3040 89
imp 1135 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 359 3046
imp 3047 89
imp 1131 3048
imp 3049 89
= 1173 2360
imp 3051 89
imp 1171 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 1166 3057
imp 3058 89
imp 1161 3059
imp 3060 89
imp 1159 3061
imp 3050 3062
imp 493 3063
imp 359 3064
all 3065
all 3066
all 3067
spec 1192 1339 1504
spec 3068 5 3069
spec 3039 1344 3070
spec 2997 1 3071
spec 2934 17 3072
= 665 2624
imp 3074 89
all 3075
imp 3076 89
+ 2629 112
= 17 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3084 89
imp 3085 89
imp 2622 3086
imp 3087 89
imp 3088 89
imp 733 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 229
imp 683 2709
all 3099
all 3100
imp 3101 910
imp 3102 89
imp 3103 89
imp 733 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 229
all 3113
spec 1197 1344 1504
mp 2843 3115 1504
spec 3114 127 3116
spec 3098 5 3117
mp 2598 3118 1504
mp 225 3073 3119
mp 2843 3120 1504
* 922 1336
s 3122
= 7 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 5
= 1339 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
= 1148 1831
imp 3137 89
imp 800 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 493 3143
imp 3144 89
imp 1147 3145
imp 3146 89
imp 3136 3147
imp 2649 3148
* 1086 1339
s 3150
= 7 3151
imp 3152 89
all 3153
imp 3154 89
* 1 3151
+ 3156 5
= 1344 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3155 3162
imp 3163 89
= 789 1901
imp 3165 89
imp 423 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 225 3171
imp 3172 89
imp 1556 3173
imp 3174 89
imp 3164 3175
imp 2739 3176
all 3177
+ 364 1
= 3179 1339
imp 3180 89
all 3181
imp 3182 89
= 1368 1339
imp 3184 89
all 3185
imp 3186 89
= 3179 563
imp 3188 89
all 3189
imp 3190 89
+ 512 1
= 3192 922
imp 3193 89
all 3194
imp 3195 89
= 1851 5
imp 3197 89
all 3198
imp 3199 89
= 3192 5
imp 3201 89
all 3202
imp 3203 89
imp 3200 3204
imp 3196 3205
+ 519 1
= 3207 17
imp 3208 89
all 3209
imp 3210 89
= 3207 5
imp 3212 89
all 3213
imp 3214 89
imp 108 3215
imp 3211 3216
all 3217
spec 125 127 1504
spec 3218 561 3219
spec 3206 1336 3220
spec 102 127 1504
mp 3191 3221 3222
mp 3187 3223 1504
mp 3183 1504 3224
spec 3178 5 3225
spec 3149 1 3226
mp 2598 3227 1504
mp 2470 3228 1504
mp 2871 3121 3229
* 1094 1300
s 3231
= 665 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 112
= 1336 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
= 1851 1344
imp 3246 89
all 3247
imp 3248 89
= 169 3123
imp 3250 89
all 3251
imp 3252 89
+ 3128 17
= 1339 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3253 3259
imp 3260 89
s 922
* 3262 1336
s 3263
= 7 3264
imp 3265 89
all 3266
imp 3267 89
* 1 3264
+ 3269 5
= 1339 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3268 3275
imp 3276 89
imp 3277 2905
imp 3261 3278
imp 3249 3279
+ 1086 1
= 3281 1831
imp 3282 89
all 3283
imp 3284 89
= 169 3151
imp 3286 89
all 3287
imp 3288 89
+ 3156 17
= 1344 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
* 2537 1339
s 3298
= 7 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 5
= 1344 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 2968
imp 3297 3313
imp 3285 3314
all 3315
= 665 1901
imp 3317 89
all 3318
imp 3319 89
* 283 1344
s 3321
= 169 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 17
= 1831 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
* 1320 1344
s 3336
= 7 3337
imp 3338 89
all 3339
imp 3340 89
* 1 3337
+ 3342 5
= 1831 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3341 3348
imp 3349 89
= 1513 0
imp 3351 191
= 216 2360
imp 3353 89
all 3354
imp 3355 89
= 7 2409
imp 3357 89
all 3358
imp 3359 89
* 2360 5
+ 3361 1
= 3362 17
imp 3363 89
imp 3360 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3356 3369
imp 3370 89
imp 3352 3371
imp 3372 89
imp 3350 3373
imp 3335 3374
imp 3320 3375
all 3376
all 3377
spec 3378 127 1504
spec 3316 1 3379
spec 3280 17 3380
mp 3187 3381 1504
mp 2470 3382 1504
mp 3245 3383 1504
mp 2860 3230 3384
subst 2529 1409 112 2837 3385
mp 2515 1504 3386
intro 3387
gen 3388
mp 2472 2504 3389
intro 3390
dne 3391
mp 2455 1504 3392
intro 3393
gen 3394
mp 2408 2444 3395
intro 3396
dne 3397
intro 3398
intro 3399
gen 3400
gen 3401
intro 3402
intro 3403
gen 3404
mp 2035 2355 3405
mp 1573 1997 3406
intro 3407
intro 3408
intro 3409
intro 3410
intro 3411
intro 3412
intro 3413
intro 3414
gen 3415
gen 3416
gen 3417
gen 3418
gen 3419
gen 3420
gen 3421
gen 3422
gen 3423
gen 3424
mp 1503 1508 3425
intro 3426
imp 794 89
mp 809 1504 1504
intro 3429
intro 3430
mp 811 1504 3431
intro 3432
dne 3433
= 0 17
imp 3435 89
= 2 112
imp 3437 89
all 3438
imp 3439 89
= 0 1
imp 3441 89
imp 3442 229
imp 97 3443
spec 210 0 1504
spec 3444 17 3445
spec 97 17 1504
mp 3440 3446 3447
refl 0
law 3449
subst 191 0 17 1504 3450
mp 794 1504 3451
intro 3452
mp 3436 3448 3453
mp 493 3434 3454
mp 1143 1504 1504
intro 3456
intro 3457
mp 1145 1504 3458
intro 3459
dne 3460
= 0 112
imp 3462 89
= 2 127
imp 3464 89
all 3465
imp 3466 89
spec 3444 112 3445
spec 97 112 1504
mp 3467 3468 3469
subst 191 0 112 1504 3450
mp 1130 1504 3471
intro 3472
mp 3463 3470 3473
mp 359 3461 3474
= 112 17
imp 3476 187
+ 1162 5
= 3478 364
imp 3479 89
imp 511 3480
imp 3481 89
= 665 512
imp 3483 89
all 3484
imp 3485 89
+ 1167 17
= 3487 512
imp 3488 89
imp 3486 3489
imp 3490 89
+ 3011 1
= 3492 512
imp 3493 89
imp 1765 3494
imp 3495 89
= 127 112
imp 3497 1216
imp 3498 89
imp 3496 3499
imp 3491 3500
= 562 519
imp 3502 89
all 3503
imp 3504 89
* 512 364
+ 3506 112
= 3507 519
imp 3508 89
imp 3505 3509
imp 3510 89
= 7 519
imp 3512 89
all 3513
imp 3514 89
* 512 5
+ 3516 1
= 3517 519
imp 3518 89
imp 3515 3519
imp 3520 89
= 364 5
imp 1485 89
imp 3522 3523
imp 3524 89
imp 3521 3525
imp 3511 3526
all 3527
= 665 690
imp 3529 89
all 3530
imp 3531 89
* 519 512
+ 3533 17
= 3534 690
imp 3535 89
imp 3532 3536
imp 3537 89
= 7 690
imp 3539 89
all 3540
imp 3541 89
* 519 5
+ 3543 1
= 3544 690
imp 3545 89
imp 3542 3546
imp 3547 89
= 512 5
imp 3549 1216
imp 3550 89
imp 3548 3551
imp 3538 3552
all 3553
all 3554
= 665 856
imp 3556 89
all 3557
imp 3558 89
* 690 112
+ 3560 17
= 3561 856
imp 3562 89
imp 3559 3563
imp 3564 89
* 690 5
+ 3566 1
= 3567 856
imp 3568 89
imp 2001 3569
imp 3570 89
imp 3571 1218
imp 3565 3572
all 3573
all 3574
all 3575
= 1203 1278
imp 3577 89
imp 1202 3578
imp 3579 89
imp 1747 1218
imp 3580 3581
all 3582
all 3583
all 3584
all 3585
spec 1225 364 1504
spec 3586 127 3587
spec 3576 112 3588
spec 3555 5 3589
spec 3528 17 3590
spec 3501 1 3591
mp 3482 3592 1504
mp 1139 3593 1504
mp 3476 1504 1504
intro 3595
intro 3596
mp 3477 3594 3597
intro 3598
dne 3599
intro 3600
mp 1136 1504 1504
intro 3602
intro 3603
mp 1138 1504 3604
intro 3605
dne 3606
mp 1136 3601 3607
intro 3608
mp 1135 1504 1504
intro 3610
intro 3611
mp 1138 1504 3612
intro 3613
dne 3614
mp 1135 3609 3615
intro 3616
mp 1139 3617 1504
mp 3476 1504 3618
intro 3619
gen 3620
mp 1141 3475 3621
intro 3622
dne 3623
intro 3624
mp 802 1504 1504
intro 3626
intro 3627
mp 804 1504 3628
intro 3629
dne 3630
mp 802 3625 3631
intro 3632
mp 800 1504 1504
intro 3634
intro 3635
mp 804 1504 3636
intro 3637
dne 3638
mp 800 3633 3639
intro 3640
mp 805 3641 1504
mp 37 1504 3642
intro 3643
gen 3644
mp 807 3455 3645
intro 3646
dne 3647
mp 104 1504 3648
intro 3649
mp 1147 1504 1504
intro 3651
intro 3652
mp 1270 1504 3653
intro 3654
dne 3655
mp 794 3656 1504
subst 1467 1 0 3657 2218
mp 796 1504 1504
intro 3659
intro 3660
mp 811 1504 3661
intro 3662
dne 3663
mp 794 3664 1504
subst 1215 0 1 3658 3665
mp 104 1504 3666
intro 3667
mp 3428 3650 3668
intro 3669
dne 3670
intro 3671
intro 3672
gen 3673
gen 3674
gen 3675
gen 3676
mp 1277 3427 3677
intro 3678
= 665 127
imp 3680 89
all 3681
imp 3682 89
imp 3683 1231
imp 3684 89
= 169 127
imp 3686 89
all 3687
imp 3688 89
* 127 1
+ 3690 17
= 3691 364
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 1202 3693
imp 3699 89
imp 3476 89
imp 104 3701
= 562 364
imp 3703 89
all 3704
imp 3705 89
+ 1208 112
= 3707 364
imp 3708 89
imp 3706 3709
imp 3710 89
= 1368 512
imp 3712 89
all 3713
imp 3714 89
+ 1766 127
= 3716 512
imp 3717 89
imp 3715 3718
imp 3719 89
= 1781 512
imp 3721 89
imp 1765 3722
imp 3723 89
imp 1628 89
imp 37 3725
imp 3726 89
imp 3724 3727
imp 3720 3728
= 1851 519
imp 3730 89
all 3731
imp 3732 89
* 512 112
+ 3734 364
= 3735 519
imp 3736 89
imp 3733 3737
imp 3738 89
= 364 1
imp 3740 89
imp 1214 3741
imp 3742 89
imp 3521 3743
imp 3739 3744
all 3745
* 519 127
+ 3747 17
= 3748 690
imp 3749 89
imp 3532 3750
imp 3751 89
= 127 5
imp 3753 1216
imp 3754 89
imp 3548 3755
imp 3752 3756
all 3757
all 3758
spec 3576 5 3588
spec 3759 112 3760
spec 3746 1 3761
spec 3729 17 3762
mp 3711 3763 1504
mp 3700 3764 1504
mp 3702 3765 3597
intro 3766
dne 3767
intro 3768
mp 1202 1504 1504
mp 3692 3770 1504
intro 3771
mp 3700 3769 3772
mp 3476 1504 3773
intro 3774
gen 3775
mp 3694 1504 3776
intro 3777
dne 3778
intro 3779
mp 3695 1504 1504
intro 3781
intro 3782
mp 3697 1504 3783
intro 3784
dne 3785
mp 3695 3780 3786
intro 3787
mp 3689 1504 1504
intro 3789
intro 3790
mp 3697 1504 3791
intro 3792
dne 3793
mp 3689 3788 3794
intro 3795
imp 1130 1670
imp 359 3698
imp 3798 89
imp 3797 3799
mp 3798 1504 1504
intro 3801
intro 3802
mp 3800 1504 3803
intro 3804
dne 3805
mp 359 3806 3474
mp 3698 3796 3807
intro 3808
mp 3683 1504 1504
mp 1230 3810 1504
intro 3811
mp 3685 3809 3812
mp 37 1504 3813
intro 3814
gen 3815
mp 1232 1504 3816
intro 3817
dne 3818
intro 3819
mp 1233 1504 1504
intro 3821
intro 3822
mp 1235 1504 3823
intro 3824
dne 3825
mp 1233 3820 3826
intro 3827
mp 873 1504 1504
intro 3829
intro 3830
mp 1235 1504 3831
intro 3832
dne 3833
mp 873 3828 3834
intro 3835
mp 1237 1504 1504
intro 3837
intro 3838
mp 1239 1504 3839
intro 3840
dne 3841
mp 493 3842 3454
mp 1236 3836 3843
mp 104 1504 3844
intro 3845
mp 1242 1504 1504
intro 3847
intro 3848
mp 1253 1504 3849
intro 3850
dne 3851
mp 794 3852 1504
subst 1467 1 112 3853 2218
mp 1228 1504 1504
intro 3855
intro 3856
mp 1239 1504 3857
intro 3858
dne 3859
mp 794 3860 1504
subst 1215 112 1 3854 3861
mp 104 1504 3862
intro 3863
mp 3428 3846 3864
intro 3865
dne 3866
intro 3867
intro 3868
gen 3869
gen 3870
gen 3871
gen 3872
mp 1260 3679 3873
intro 3874
= 364 193
imp 3876 89
all 3877
spec 337 127 1504
= 216 283
imp 3880 89
all 3881
imp 3882 89
= 216 561
imp 3884 89
all 3885
imp 3886 89
= 562 5
imp 3888 89
all 3889
imp 3890 89
imp 3891 229
imp 3887 3892
imp 108 229
imp 225 3894
all 3895
spec 125 51 1504
spec 3896 168 3897
spec 3893 127 3898
imp 97 220
spec 175 0 1504
spec 3900 17 3901
mp 3440 3902 3447
mp 3883 3899 3903
intro 3770
intro 3905
mp 1206 1504 3906
intro 3907
dne 3908
mp 1202 3904 3909
mp 1761 3879 3910
imp 1214 89
imp 1587 3912
imp 3913 89
= 562 6
imp 3915 89
all 3916
imp 3917 89
* 193 127
+ 3919 112
= 3920 512
imp 3921 89
imp 3918 3922
imp 3923 89
* 193 17
+ 3925 5
= 3926 512
imp 3927 89
imp 173 3928
imp 3929 89
= 113 364
imp 3931 89
all 3932
imp 3933 89
= 3179 112
imp 3935 89
all 3936
imp 3937 89
= 8 512
imp 3939 89
all 3940
imp 3941 89
imp 3942 3740
imp 3204 3943
spec 214 127 1504
spec 3944 17 3945
= 665 168
imp 3947 89
all 3948
imp 3949 89
* 6 112
+ 3951 17
= 3952 519
+ 58 127
= 3954 519
imp 3955 363
imp 3953 3956
imp 3950 3957
= 562 283
imp 3959 89
all 3960
imp 3961 89
* 168 5
+ 3963 112
= 3964 690
* 168 1
+ 3966 364
= 3967 690
imp 3968 204
imp 3965 3969
imp 3962 3970
all 3971
= 1368 561
imp 3973 89
all 3974
imp 3975 89
* 283 5
+ 3977 127
= 3978 856
= 587 856
imp 3980 204
imp 3979 3981
imp 3976 3982
all 3983
all 3984
= 569 1278
= 572 1278
imp 3987 204
imp 3986 3988
imp 567 3989
all 3990
all 3991
all 3992
= 569 1300
= 572 1300
imp 3995 204
imp 3994 3996
imp 567 3997
all 3998
all 3999
all 4000
all 4001
spec 581 512 1504
spec 4002 1 4003
spec 3993 5 4004
spec 3985 112 4005
spec 3972 17 4006
spec 3958 127 4007
mp 173 4008 1504
mp 3927 4009 1504
mp 3921 4010 1504
mp 3938 3946 4011
= 1368 168
imp 4013 89
all 4014
imp 4015 89
* 6 364
+ 4017 127
= 4018 519
+ 58 17
= 4020 519
imp 4021 3942
imp 4019 4022
imp 4016 4023
= 1851 283
imp 4025 89
all 4026
imp 4027 89
+ 3963 364
= 4029 690
+ 3966 112
= 4031 690
imp 4032 204
imp 4030 4033
imp 4028 4034
all 4035
= 3281 561
imp 4037 89
all 4038
imp 4039 89
+ 3977 512
= 4041 856
imp 4042 3981
imp 4040 4043
all 4044
all 4045
spec 3993 112 4004
spec 4046 5 4047
spec 4036 127 4048
spec 4024 17 4049
mp 3918 4050 1504
mp 3921 4051 1504
mp 3927 4052 1504
mp 3934 4012 4053
mp 1587 1504 4054
+ 3919 5
= 3920 4056
+ 1 127
= 4058 42
imp 4059 1587
+ 1 364
= 4061 13
imp 4062 3522
all 4063
spec 46 112 1504
spec 4064 5 4065
spec 4060 3919 4066
= 4018 1
= 519 1
= 3952 4020
= 1 364
refl 127
law 4072
subst 4071 127 17 4054 4073
refl 3926
law 4075
subst 4070 17 127 4074 4076
= 1 3952
subst 4078 3926 512 1504 4076
subst 4069 3926 4056 4077 4079
subst 4068 512 4056 4080 1504
mp 4057 4067 4081
mp 1214 4055 4082
intro 4083
intro 4084
mp 3927 1504 1504
intro 4086
intro 4087
mp 3929 1504 4088
intro 4089
dne 4090
mp 3927 4085 4091
intro 4092
mp 173 1504 1504
intro 4094
intro 4095
mp 3929 1504 4096
intro 4097
dne 4098
mp 173 4093 4099
intro 4100
= 665 5
imp 4102 89
all 4103
imp 4104 89
+ 1044 17
= 4106 519
imp 4107 89
imp 4105 4108
imp 4109 89
subst 4110 364 193 1504 1504
mp 3930 4101 4111
intro 4112
mp 3921 1504 1504
intro 4114
intro 4115
mp 3923 1504 4116
intro 4117
dne 4118
mp 3921 4113 4119
intro 4120
mp 3918 1504 1504
intro 4122
intro 4123
mp 3923 1504 4124
intro 4125
dne 4126
mp 3918 4121 4127
intro 4128
= 1368 5
imp 4130 89
all 4131
imp 4132 89
* 1 364
+ 4134 127
= 4135 519
imp 4136 89
imp 4133 4137
imp 4138 89
subst 4139 364 193 1504 1504
mp 3924 4129 4140
mp 3914 1504 4141
intro 4142
gen 4143
mp 3878 3911 4144
intro 4145
dne 4146
intro 4147
intro 4148
gen 4149
gen 4150
gen 4151
gen 4152
gen 4153
gen 4154
mp 1226 3875 4155
intro 4156
imp 993 229
all 4158
imp 1195 4159
all 4160
imp 784 229
all 4162
ind 1195
imp 737 906
all 4165
all 4166
imp 4167 773
imp 4168 89
imp 4169 89
imp 733 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 785
spec 787 5 1504
spec 4179 1 4180
mp 784 4181 1504
subst 1467 1 51 4182 2218
spec 92 51 1504
subst 229 51 1 4183 4184
intro 4185
gen 4186
mp 4163 4164 4187
* 5 856
s 4189
+ 4190 1
= 4191 743
imp 4192 89
all 4193
imp 4194 89
+ 748 4189
= 127 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 325 4203
imp 2359 4204
all 4205
all 4206
imp 4207 2395
imp 4208 89
imp 4209 89
imp 733 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
* 1 127
= 5 4219
imp 4220 89
imp 4218 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 1121 4226
imp 926 4204
all 4228
all 4229
imp 4230 982
imp 4231 89
imp 4232 89
imp 733 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
* 5 1278
s 4242
+ 4243 1
= 4244 743
imp 4245 89
all 4246
imp 4247 89
+ 748 4242
= 127 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
imp 325 4256
imp 997 4257
all 4258
all 4259
imp 4260 1032
imp 4261 89
imp 4262 89
imp 733 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
= 5 4134
imp 4272 89
imp 4271 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4241 4278
all 4279
spec 1054 17 1504
spec 4280 5 4281
spec 4227 1 4282
mp 993 4283 1504
mp 1045 1504 1504
intro 4285
intro 4286
mp 1047 1504 4287
intro 4288
dne 4289
subst 1610 5 1044 4290 1992
spec 236 1 1504
spec 235 112 4292
imp 4218 229
spec 4294 1 1504
mp 1043 1504 1504
intro 4296
intro 4297
mp 1047 1504 4298
intro 4299
dne 4300
mp 1043 4295 4301
mp 229 4293 4302
mp 359 4303 1504
subst 229 1044 5 4291 4304
mp 225 1504 4305
intro 4306
gen 4307
mp 1050 4284 4308
intro 4309
dne 4310
intro 4311
gen 4312
intro 4313
gen 4314
mp 4161 4188 4315
intro 4316
gen 4317
mp 1198 4157 4318
intro 4319
mp 359 3461 1504
= 1162 0
imp 4322 795
= 216 1167
imp 4324 89
all 4325
imp 4326 89
= 7 3506
imp 4328 89
all 4329
imp 4330 89
* 1167 17
+ 4332 1
= 4333 512
imp 4334 89
imp 4331 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4327 4340
imp 4341 89
imp 4323 4342
imp 4343 89
= 147 112
imp 4345 89
imp 1135 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 359 4351
imp 4352 89
imp 1131 4353
mp 4352 1504 1504
intro 4355
intro 4356
mp 4354 1504 4357
intro 4358
dne 4359
mp 359 4360 1504
= 1167 0
imp 4362 794
= 216 3506
imp 4364 89
all 4365
imp 4366 89
= 7 3533
imp 4368 89
all 4369
imp 4370 89
* 3506 112
+ 4372 1
= 4373 519
imp 4374 89
imp 4371 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4367 4380
imp 4381 89
imp 4363 4382
imp 4383 89
+ 3516 17
s 4385
+ 4386 1
= 4387 3506
imp 4388 89
all 4389
imp 4390 89
* 364 1
+ 4392 5
+ 4332 4393
= 4394 512
imp 4395 89
imp 4391 4396
imp 4397 89
= 3506 0
imp 4399 1130
= 216 3533
imp 4401 89
all 4402
imp 4403 89
* 690 519
= 7 4405
imp 4406 89
all 4407
imp 4408 89
* 3533 127
+ 4410 1
= 4411 690
imp 4412 89
imp 4409 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4404 4418
imp 4419 89
imp 4400 4420
imp 4421 89
imp 4377 4422
* 3533 5
+ 4424 1
= 4425 690
imp 4426 89
imp 4409 4427
imp 4428 89
= 3533 0
imp 4430 795
= 216 4405
imp 4432 89
all 4433
imp 4434 89
* 856 690
= 7 4436
imp 4437 89
all 4438
imp 4439 89
* 4405 17
+ 4441 1
= 4442 856
imp 4443 89
imp 4440 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4435 4449
imp 4450 89
imp 4431 4451
imp 4452 89
imp 4429 4453
all 4454
= 789 856
imp 4456 89
imp 423 4457
imp 4458 89
= 801 1278
imp 4460 89
imp 800 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 493 4466
imp 4467 89
imp 796 4468
imp 4469 89
imp 4459 4470
all 4471
all 4472
spec 816 512 1504
spec 4473 1167 4474
spec 4455 17 4475
spec 4423 4393 4476
* 512 6
+ 4478 1
= 4479 3506
imp 4480 89
all 4481
imp 4482 89
= 4387 4478
imp 4484 89
all 4485
imp 4486 89
* 519 17
+ 4488 112
s 4489
+ 4490 1
* 519 168
= 4491 4492
imp 4493 89
all 4494
imp 4495 89
+ 4492 1
= 4497 5
imp 4498 89
all 4499
imp 4500 89
= 4491 5
imp 4502 89
all 4503
imp 4504 89
imp 4501 4505
imp 4496 4506
+ 3560 127
s 4508
+ 4509 1
= 4510 17
imp 4511 89
all 4512
imp 4513 89
= 4510 5
imp 4515 89
all 4516
imp 4517 89
imp 108 4518
imp 4514 4519
all 4520
* 364 193
s 4393
spec 125 4523 1504
spec 4521 4522 4524
spec 4507 1167 4525
+ 3516 168
+ 4527 1
= 4528 4478
imp 4529 89
all 4530
imp 4531 89
= 4387 4527
imp 4533 89
all 4534
imp 4535 89
+ 4488 283
= 4491 4537
imp 4538 89
all 4539
imp 4540 89
+ 4537 1
= 4542 5
imp 4543 89
all 4544
imp 4545 89
imp 4546 4505
imp 4541 4547
+ 4392 6
spec 4521 4549 4524
spec 4548 4522 4550
= 4523 4549
= 4386 1
imp 4553 4505
spec 110 4523 1504
spec 4554 4549 4555
+ 4134 5
+ 51 4557
= 1 4527
= 4527 1
+ 51 5
+ 4134 4561
+ 738 216
+ 738 1
+ 51 4564
= 4563 4565
* 17 519
+ 4567 8
+ 4567 1
+ 5 4569
= 4568 4570
all 4571
spec 34 4134 1504
spec 4572 51 4573
spec 4566 5 4574
+ 4134 6
+ 738 168
= 4577 4564
= 168 1
+ 5 51
= 25 42
spec 15 5 1504
spec 4581 51 4582
+ 17 51
= 1 4584
= 4584 1
+ 5 0
s 4587
+ 17 0
s 4589
= 4590 193
add0 5
law 4592
refl 4588
law 4594
subst 4591 4587 5 4593 4595
addS 5 0
law 4597
subst 4586 4588 6 4596 4598
refl 4580
law 4600
subst 4585 4580 6 4599 4601
subst 4579 4580 4561 4583 4602
refl 4576
law 4604
subst 4578 6 4561 4603 4605
+ 1 168
= 4527 4607
* 512 1
* 1 512
= 4609 4610
spec 66 364 1504
spec 4611 1 4612
refl 4549
law 4614
subst 4608 4392 4134 4613 4615
subst 4560 4576 4562 4606 4616
subst 4560 4562 4558 4575 4617
subst 4559 4549 4558 4618 4615
+ 4557 51
+ 738 17
+ 4621 51
= 4622 1
+ 4134 4580
+ 738 4584
= 4625 4564
refl 4624
law 4627
subst 4626 4580 4561 4583 4628
+ 4621 1
+ 738 25
= 4630 4631
+ 4567 5
+ 4633 1
= 4634 4568
all 4635
spec 23 4134 1504
spec 4636 5 4637
spec 4632 51 4638
subst 4623 4624 4562 4629 4639
subst 4623 4562 4558 4575 4640
s 4557
= 1 4622
+ 4557 0
s 4644
+ 4621 0
s 4646
= 4647 193
add0 4557
law 4649
refl 4645
law 4651
subst 4648 4644 4557 4650 4652
addS 4557 0
law 4654
subst 4623 4645 4642 4653 4655
refl 4620
law 4657
subst 4643 4620 4642 4656 4658
= 4386 193
= 4385 42
refl 4393
law 4662
subst 4661 4392 4134 4613 4663
refl 4523
law 4665
subst 4660 4393 4557 4664 4666
subst 4553 4642 4620 4659 4667
subst 4553 4620 4558 4641 4668
subst 4553 4558 4549 4619 4669
mp 4552 4556 4670
mp 4536 4551 4671
+ 3516 512
+ 4673 1
= 4674 4478
imp 4675 89
all 4676
imp 4677 89
= 4528 4673
imp 4679 89
all 4680
imp 4681 89
+ 4488 519
= 4542 4683
imp 4684 89
all 4685
imp 4686 89
+ 4683 1
= 4688 5
imp 4689 89
all 4690
imp 4691 89
imp 4692 4546
imp 4687 4693
+ 3560 561
+ 4695 1
= 4696 17
imp 4697 89
all 4698
imp 4699 89
= 4696 5
imp 4701 89
all 4702
imp 4703 89
imp 108 4704
imp 4700 4705
all 4706
+ 4392 364
spec 125 4549 1504
spec 4707 4708 4709
spec 4694 4522 4710
= 3517 3516
imp 4712 89
all 4713
imp 4714 89
+ 4488 1
= 4716 4488
imp 4717 89
all 4718
imp 4719 89
+ 4488 5
= 4542 4721
imp 4722 89
all 4723
imp 4724 89
imp 4105 4725
imp 4720 4726
+ 3560 1
= 4728 3560
imp 4729 89
all 4730
imp 4731 89
+ 3561 1
+ 3560 5
= 4733 4734
imp 4735 89
all 4736
imp 4737 89
imp 108 4738
imp 4732 4739
all 4740
* 856 127
+ 4742 1
= 4743 112
imp 4744 89
all 4745
imp 4746 89
+ 4742 17
+ 4748 1
= 4749 135
imp 4750 89
all 4751
imp 4752 89
imp 108 4753
imp 4747 4754
all 4755
all 4756
spec 144 4392 1504
spec 4757 4392 4758
spec 4741 6 4759
spec 4727 364 4760
spec 92 4392 1504
mp 4715 4761 4762
mp 683 4763 1504
mp 4682 4711 4764
= 4708 4522
= 4673 1
imp 4767 4692
spec 110 4708 1504
spec 4768 4522 4769
+ 4134 364
= 1 4478
= 4478 1
* 364 216
* 512 4561
= 4775 1
+ 364 4134
+ 1 512
= 3192 4778
spec 15 364 1504
spec 4779 4134 4780
* 364 51
+ 4782 4392
* 512 51
+ 4784 3516
= 4785 1
+ 364 4392
+ 512 3516
= 4788 3192
refl 4787
law 4790
subst 4789 4392 4134 4613 4791
+ 1 3516
= 4785 4793
spec 53 364 1504
refl 4783
law 4796
subst 4794 4782 364 4795 4797
subst 4786 4787 4777 4792 4798
* 512 216
+ 4784 4609
= 4800 4801
* 519 8
* 519 1
+ 3543 4804
= 4803 4805
all 4806
spec 74 364 1504
spec 4807 51 4808
spec 4802 1 4809
subst 4776 4783 4777 4799 4810
subst 4776 4777 4771 4781 4811
= 4478 4609
= 6 1
+ 1 51
spec 15 1 1504
spec 14 51 4816
= 1 4580
= 4580 1
s 2338
= 4588 193
add0 1
law 4822
refl 4820
law 4824
subst 4821 2338 1 4823 4825
addS 1 0
law 4827
subst 4819 4820 193 4826 4828
refl 4815
law 4830
subst 4818 4815 193 4829 4831
subst 4814 4815 216 4817 4832
refl 4522
law 4834
subst 4813 193 216 4833 4835
subst 4773 4774 4771 4812 4836
subst 4772 4522 4771 4837 4835
= 4673 4778
refl 4708
law 4840
subst 4839 4392 4134 4613 4841
subst 4767 4771 4522 4838 4842
mp 4766 4770 4843
mp 4678 4765 4844
mp 4532 4672 4845
mp 4487 4526 4846
= 3192 512
imp 4848 89
all 4849
imp 4850 89
= 3207 519
imp 4852 89
all 4853
imp 4854 89
= 4497 3543
imp 4856 89
all 4857
imp 4858 89
imp 186 4859
imp 4855 4860
* 690 17
+ 4862 1
= 4863 3566
imp 4864 89
all 4865
imp 4866 89
imp 108 4867
imp 1982 4868
all 4869
+ 856 1
= 4871 112
imp 4872 89
all 4873
imp 4874 89
* 856 17
+ 4876 1
= 4877 148
imp 4878 89
all 4879
imp 4880 89
imp 108 4881
imp 4875 4882
all 4883
all 4884
spec 157 364 1504
spec 4885 364 4886
spec 4870 193 4887
spec 4861 127 4888
spec 92 364 1504
mp 4851 4889 4890
mp 1135 4891 1504
mp 4483 4847 4892
mp 4391 1504 4893
+ 4372 4385
= 4895 1
* 364 147
+ 4897 5
+ 3011 5
* 512 4899
+ 4900 17
= 4901 1
+ 4609 17
= 4901 4903
refl 4898
law 4905
subst 4904 147 112 1504 4906
subst 4902 4899 512 1504 4907
* 127 364
* 17 4909
+ 5 4910
+ 4134 4911
= 1 4901
+ 4134 4910
+ 4914 5
* 364 512
* 112 4916
+ 738 4917
+ 4918 17
= 4919 1
+ 4910 5
+ 4134 4921
+ 4917 17
+ 738 4923
= 4924 4564
+ 4917 1
+ 1 4917
= 4926 4927
spec 15 4910 1504
spec 4928 5 4929
refl 4922
law 4931
subst 4925 4921 4911 4930 4932
+ 4918 1
+ 738 4926
= 4934 4935
spec 4636 4910 4637
spec 4936 5 4937
subst 4920 4922 4912 4933 4938
= 4901 42
= 4900 1
* 17 127
+ 1 4942
* 364 4943
+ 5 930
* 512 4945
= 4946 1
* 364 4942
+ 4392 4948
* 512 930
+ 3516 4950
= 4951 1
+ 4134 4948
+ 738 4950
= 4954 4564
= 4950 1
* 17 1167
* 112 3506
= 4958 238
spec 4611 127 4612
refl 4957
law 4961
subst 4959 1167 4909 4960 4962
* 17 364
* 4964 127
* 112 512
* 4966 1
* 112 4609
= 4967 4968
* 1208 1
* 127 59
= 4970 4971
all 4972
spec 86 17 1504
spec 4973 364 4974
spec 4969 127 4975
* 1766 127
* 3734 364
= 4978 4134
spec 4611 17 4612
refl 4977
law 4981
subst 4979 1766 4964 4980 4982
= 1 4978
* 3734 1
* 512 238
= 4985 4986
* 3543 1
* 519 59
= 4988 4989
all 4990
spec 86 364 1504
spec 4991 17 4992
spec 4987 127 4993
subst 4984 4977 4948 4994 4982
subst 4956 4977 4965 4983 4995
subst 4956 4965 4957 4976 4996
subst 4956 4957 4910 4963 4997
refl 4953
law 4999
subst 4955 4948 4910 4998 5000
+ 1 4950
= 4951 5002
refl 4949
law 5004
subst 5003 4392 4134 4613 5005
subst 4952 4953 4914 5001 5006
* 512 8
+ 3516 4609
= 5008 5009
spec 4807 1 4808
spec 5010 4942 5011
subst 4947 4949 4914 5007 5012
= 4900 4609
= 4899 1
+ 4942 1
+ 1 930
= 1718 5017
spec 15 4942 1504
spec 5018 1 5019
= 4899 13
= 4392 4134
spec 66 127 1504
spec 5022 17 5023
refl 147
law 5025
subst 5021 146 4942 5024 5026
subst 5015 5016 4943 5020 5027
refl 4897
law 5029
subst 5014 147 4943 5028 5030
subst 4941 4944 4914 5013 5031
subst 4940 4897 4914 5032 4906
subst 4902 4915 4912 4939 5033
subst 4913 4898 4912 5034 4906
+ 4910 4557
+ 4917 4621
= 5037 1
+ 4917 4564
= 5039 4935
* 512 519
* 127 5041
+ 5042 8
+ 5042 1
+ 5 5044
= 5043 5045
all 5046
spec 34 4910 1504
spec 5047 4134 5048
spec 5040 5 5049
subst 5038 4922 4912 4933 5050
+ 4910 4393
+ 4917 4385
= 5053 4926
refl 5052
law 5055
subst 5054 4393 4557 4664 5056
+ 1 4385
= 4895 5058
= 4372 1
* 4909 17
* 4916 112
= 5062 1
* 127 4964
* 364 4966
= 5065 1
* 4942 364
* 930 1
* 112 4392
= 5068 5069
spec 4973 127 4974
spec 5070 364 5071
* 146 364
* 3011 512
= 5074 4610
refl 5073
law 5076
subst 5075 146 4942 5024 5077
= 1 5074
* 3011 1
* 364 238
= 5080 5081
* 3516 1
* 512 59
= 5083 5084
all 5085
spec 86 127 1504
spec 5086 17 5087
spec 5082 364 5088
subst 5079 5073 5064 5089 5077
subst 5066 5073 5067 5078 5090
subst 5066 5067 4910 5072 5091
* 127 1766
* 364 3734
= 5094 4392
refl 5093
law 5096
subst 5095 1766 4964 4980 5097
* 4916 1
* 364 4609
= 5099 5100
spec 5086 364 5087
spec 5101 17 5102
subst 5063 5093 5064 5098 5103
subst 5063 5064 4910 5092 5104
= 4372 1044
refl 4332
law 5107
subst 5106 1167 4909 4960 5108
subst 5060 5061 4910 5105 5109
refl 4394
law 5111
subst 5059 4332 4910 5110 5112
subst 4896 5052 5036 5057 5113
subst 4896 5036 4912 5051 5114
subst 4896 4912 4898 5035 5115
subst 4896 4898 512 4908 5116
mp 4395 4894 5117
intro 5118
mp 4398 4477 5119
intro 5120
mp 4345 1504 1504
intro 5122
intro 5123
mp 4347 1504 5124
intro 5125
dne 5126
mp 4345 5121 5127
intro 5128
mp 4347 1504 3612
intro 5130
dne 5131
mp 1135 5129 5132
intro 5133
mp 4348 5134 1504
mp 4384 1504 5135
intro 5136
gen 5137
mp 4350 4361 5138
intro 5139
dne 5140
intro 5141
mp 1136 5142 3607
intro 5143
mp 1135 5144 3615
intro 5145
mp 1139 5146 1504
mp 4344 1504 5147
intro 5148
gen 5149
mp 1141 4321 5150
intro 5151
dne 5152
intro 5153
intro 5154
intro 5155
intro 5156
gen 5157
gen 5158
gen 5159
gen 5160
gen 5161
mp 1193 4320 5162
intro 5163
* 127 512
s 5165
+ 5166 1
= 5167 1096
imp 5168 89
all 5169
imp 5170 89
+ 1101 5165
= 17 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5171 5177
imp 5178 89
imp 5179 89
imp 1093 5180
imp 5181 89
imp 5182 89
imp 733 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
= 169 1369
imp 5192 89
all 5193
imp 5194 89
imp 5195 4204
all 5196
all 5197
* 3262 5
s 5199
= 562 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 127
= 17 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
imp 5213 89
imp 5198 5214
imp 5215 89
imp 5216 89
imp 733 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
= 665 5200
imp 5226 89
all 5227
imp 5228 89
+ 5205 112
= 17 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5229 5235
imp 5236 89
imp 5237 89
imp 5198 5238
imp 5239 89
imp 5240 89
imp 733 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 104
imp 5225 5250
imp 2533 4257
all 5252
all 5253
= 562 2539
imp 5255 89
all 5256
imp 5257 89
+ 2544 127
= 17 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5258 5264
imp 5265 89
imp 5266 89
imp 5254 5267
imp 5268 89
imp 5269 89
imp 733 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
= 665 2539
imp 5279 89
all 5280
imp 5281 89
+ 2544 112
= 17 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5282 5288
imp 5289 89
imp 5290 89
imp 5254 5291
imp 5292 89
imp 5293 89
imp 733 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 104
imp 5278 5303
all 5304
* 5 1300
s 5306
+ 5307 1
= 5308 743
imp 5309 89
all 5310
imp 5311 89
+ 748 5306
= 127 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
imp 325 5320
imp 997 5321
all 5322
all 5323
imp 5324 1068
imp 5325 89
imp 5326 89
imp 733 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5324 1032
imp 5336 89
imp 5337 89
imp 733 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 104
imp 5335 5347
all 5348
all 5349
spec 1084 112 1504
spec 5350 168 5351
spec 5305 1 5352
spec 5251 1122 5353
mp 1121 5354 1504
* 112 519
s 5356
+ 5357 1
= 5358 5200
imp 5359 89
all 5360
imp 5361 89
+ 5205 5356
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 89
imp 5198 5371
imp 5372 89
imp 5373 89
imp 733 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 4218 5382
imp 683 4257
all 5384
all 5385
imp 5386 910
imp 5387 89
imp 5388 89
imp 733 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 926 4257
all 5398
all 5399
* 112 690
s 5401
+ 5402 1
= 5403 935
imp 5404 89
all 5405
imp 5406 89
+ 940 5401
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
imp 5400 5416
imp 5417 89
imp 5418 89
imp 733 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5397 5427
all 5428
spec 963 112 1504
spec 5429 17 5430
spec 5383 5 5431
mp 1079 5432 1504
mp 5191 5355 5433
intro 5434
intro 5435
gen 5436
gen 5437
gen 5438
gen 5439
mp 1129 5164 5440
intro 5441
imp 1093 2017
imp 5443 89
imp 5444 89
imp 733 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 1121 104
imp 5453 5454
all 5455
all 5456
imp 1083 5457
all 5458
imp 4167 2055
imp 5460 89
imp 5461 89
imp 733 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 4178 104
imp 5470 5471
all 5472
all 5473
ind 1083
imp 737 1013
all 5476
all 5477
imp 5478 773
imp 5479 89
imp 5480 89
imp 733 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 785
spec 787 17 1504
spec 5490 1 5491
mp 4178 5492 1504
subst 1467 1 51 5493 2218
spec 5490 5 5491
mp 5470 5495 1504
subst 1215 51 1 5494 5496
intro 5497
intro 5498
gen 5499
gen 5500
mp 5474 5475 5501
= 17 4219
imp 5503 89
imp 4218 5504
imp 5505 89
imp 5506 89
all 5507
imp 2568 4257
all 5509
all 5510
= 665 2573
imp 5512 89
all 5513
imp 5514 89
+ 2578 112
= 17 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5515 5521
imp 5522 89
imp 5523 89
imp 5511 5524
imp 5525 89
imp 5526 89
imp 733 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 4273
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5249 5540
imp 5400 982
imp 5542 89
imp 5543 89
imp 733 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
= 5 4610
imp 5553 89
imp 5346 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5552 5559
all 5560
spec 1054 112 1504
spec 5561 17 5562
spec 5541 5 5563
mp 5453 5564 1504
= 17 4134
imp 5566 89
imp 5535 5567
imp 5568 89
imp 5569 89
all 5570
imp 2602 5321
all 5572
all 5573
imp 5574 3086
imp 5575 89
imp 5576 89
imp 733 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 5554
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5302 5590
imp 926 5321
all 5592
all 5593
imp 5594 982
imp 5595 89
imp 5596 89
imp 733 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
s 2221
+ 5606 1
= 5607 743
imp 5608 89
all 5609
imp 5610 89
+ 748 2221
= 127 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
imp 325 5619
imp 997 5620
all 5621
all 5622
imp 5623 1032
imp 5624 89
imp 5625 89
imp 733 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
* 1 519
= 5 5635
imp 5636 89
imp 5634 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5605 5642
all 5643
spec 1054 127 1504
spec 5644 112 5645
spec 5591 5 5646
mp 5225 5647 1504
* 17 512
= 5649 1
mp 5566 1504 1504
intro 5651
intro 5652
mp 5568 1504 5653
intro 5654
dne 5655
refl 17
law 5657
subst 1241 17 4134 5656 5658
= 5649 4610
imp 5511 2587
imp 5661 89
imp 5662 89
imp 733 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5574 2638
imp 5672 89
imp 5673 89
imp 733 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5585 1215
imp 5682 5683
imp 2692 5620
all 5685
all 5686
imp 5687 2728
imp 5688 89
imp 5689 89
imp 733 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
= 665 2714
imp 5699 89
all 5700
imp 5701 89
+ 2719 112
= 17 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5702 5708
imp 5709 89
imp 5710 89
imp 5687 5711
imp 5712 89
imp 5713 89
imp 733 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 104
imp 5698 5723
all 5724
spec 5725 5 1504
spec 5684 1 5726
= 112 818
imp 5728 89
imp 5671 5729
mp 5671 1504 1504
intro 5731
intro 5732
mp 5730 1504 5733
intro 5734
dne 5735
mp 5671 5727 5736
mp 5535 1504 1504
intro 5738
intro 5739
mp 5568 1504 5740
intro 5741
dne 5742
mp 5535 5737 5743
refl 818
law 5745
subst 5660 5 1 5744 5746
subst 5650 4134 17 5659 5747
mp 5728 1504 1504
intro 5749
intro 5750
mp 5730 1504 5751
intro 5752
dne 5753
subst 1628 818 17 5748 5754
mp 3476 1504 5755
intro 5756
gen 5757
mp 5571 5648 5758
intro 5759
dne 5760
mp 37 1504 5761
intro 5762
gen 5763
mp 5508 5565 5764
intro 5765
dne 5766
intro 5767
intro 5768
gen 5769
gen 5770
intro 5771
gen 5772
mp 5459 5502 5773
gen 5774
mp 1085 5442 5775
intro 5776
imp 5508 89
= 112 4134
imp 5779 89
imp 5535 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
* 563 17
s 5786
= 7 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 5
= 112 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
imp 5800 89
all 5801
= 364 318
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 307 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
all 5812
spec 335 5 1504
spec 5813 1 5814
spec 333 112 5815
= 127 4610
imp 5817 89
imp 5585 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
spec 5821 1 1504
= 127 726
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 724 5829
imp 5830 89
= 512 318
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 307 5836
imp 5837 89
= 512 4196
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 4195 5843
imp 5844 89
imp 5838 5845
imp 2359 5846
all 5847
all 5848
= 169 2381
imp 5850 89
all 5851
imp 5852 89
+ 2386 17
= 127 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 89
imp 5849 5862
imp 5863 89
imp 5864 89
imp 5831 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
spec 5533 17 1504
s 2294
= 718 5872
imp 5873 89
all 5874
imp 5875 89
* 1 5872
+ 5877 51
= 112 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5876 5883
imp 5884 89
* 741 127
s 5886
= 1000 5887
imp 5888 89
all 5889
imp 5890 89
* 1 5887
+ 5892 998
= 364 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5891 5898
imp 5899 89
imp 880 5900
imp 997 5901
all 5902
all 5903
imp 5904 5801
imp 5905 89
imp 5906 89
imp 5885 5907
imp 5908 89
spec 5868 5 1504
mp 5885 1504 1504
= 665 1369
imp 5912 89
all 5913
imp 5914 89
= 7 384
imp 5916 89
all 5917
imp 5918 89
* 1 384
+ 5920 5
= 512 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
* 1320 364
s 5929
= 4191 5930
imp 5931 89
all 5932
imp 5933 89
* 1 5930
+ 5935 4189
= 512 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5934 5941
imp 5942 89
imp 5928 5943
imp 5915 5944
* 741 512
s 5946
= 4244 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 4242
= 519 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
imp 528 5960
imp 2533 5961
all 5962
spec 5963 5 1504
spec 5945 1 5964
= 3207 1086
imp 5966 89
all 5967
imp 5968 89
= 1978 5
imp 5970 89
all 5971
imp 5972 89
imp 5973 4105
imp 3532 5974
= 562 17
imp 5976 89
all 5977
imp 5978 89
imp 108 3891
imp 5979 5980
all 5981
spec 125 6 1504
spec 5982 512 5983
spec 5975 922 5984
mp 997 5985 1504
spec 102 512 1504
mp 5969 5986 5987
mp 1090 5965 5988
mp 880 5989 1504
intro 5990
intro 5991
gen 5992
gen 5993
mp 5904 1504 5994
mp 5800 5995 1504
intro 5996
mp 5906 5911 5997
intro 5998
mp 5909 5910 5999
intro 6000
mp 5870 5871 6001
intro 6002
mp 5535 1504 6003
* 1094 17
s 6005
= 740 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 738
= 112 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
= 562 6006
imp 6020 89
all 6021
imp 6022 89
+ 6011 127
= 112 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
* 3262 112
s 6032
= 1368 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 364
= 127 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
= 7 6033
imp 6047 89
all 6048
imp 6049 89
+ 6038 5
= 127 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 1628
imp 6046 6059
* 2537 127
s 6061
= 169 6062
imp 6063 89
all 6064
imp 6065 89
* 1 6062
+ 6067 17
= 364 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
= 7 6062
imp 6076 89
all 6077
imp 6078 89
+ 6067 5
= 364 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 104
imp 6075 6088
all 6089
= 169 384
imp 6091 89
all 6092
imp 6093 89
+ 5920 17
= 512 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 5928 104
imp 6102 6103
all 6104
all 6105
= 519 462
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 460 6111
imp 6112 89
= 519 617
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 616 6118
imp 6119 89
imp 6120 104
imp 6113 6121
all 6122
all 6123
all 6124
spec 630 17 1504
spec 6125 5 6126
spec 6106 561 6127
spec 6090 112 6128
spec 6060 4134 6129
mp 6031 6130 1504
= 1368 563
imp 6132 89
all 6133
imp 6134 89
= 1851 922
imp 6136 89
all 6137
imp 6138 89
* 922 112
s 6140
= 7 6141
imp 6142 89
all 6143
imp 6144 89
* 1 6141
+ 6146 5
= 127 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6145 6152
imp 6153 89
= 893 6033
imp 6155 89
all 6156
imp 6157 89
+ 6038 891
= 127 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 6154 6166
imp 6139 6167
imp 1090 5901
all 6169
spec 6170 127 1504
spec 6168 1 6171
spec 92 561 1504
mp 6135 6172 6173
mp 5800 6174 1504
mp 6019 6131 6175
mp 5779 6004 6176
intro 6177
mp 5782 5824 6178
intro 6179
mp 5823 1504 6180
intro 6181
gen 6182
mp 5802 5816 6183
intro 6184
dne 6185
intro 6186
mp 981 1504 1504
intro 6188
intro 6189
mp 983 1504 6190
intro 6191
dne 6192
mp 981 6187 6193
intro 6194
mp 929 1504 1504
intro 6196
intro 6197
mp 983 1504 6198
intro 6199
dne 6200
mp 929 6195 6201
intro 6202
mp 984 1504 1504
intro 6204
intro 6205
mp 986 1504 6206
intro 6207
dne 6208
mp 984 6203 6209
intro 6210
mp 733 1504 1504
intro 6212
intro 6213
mp 986 1504 6214
intro 6215
dne 6216
mp 733 6211 6217
intro 6218
mp 987 6219 1504
mp 5785 1504 6220
intro 6221
gen 6222
mp 989 1504 6223
intro 6224
dne 6225
mp 5778 1504 6226
intro 6227
gen 6228
mp 992 1504 6229
intro 6230
dne 6231
intro 6232
gen 6233
gen 6234
gen 6235
mp 1055 5777 6236
intro 6237
imp 993 89
all 6239
imp 6240 89
imp 967 6241
all 6242
imp 784 89
all 6244
imp 6245 89
ind 967
spec 6244 51 1504
spec 848 1 1504
mp 848 6248 6249
intro 6250
mp 6246 6247 6251
imp 1121 89
all 6253
imp 6254 89
* 1 17
spec 6253 6256 1504
s 4966
+ 6258 1
= 6259 1096
imp 6260 89
all 6261
imp 6262 89
+ 1101 4966
= 17 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6263 6269
imp 6270 89
imp 6271 89
imp 1093 6272
imp 6273 89
imp 6274 89
imp 733 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 1043 6283
imp 683 4204
all 6285
all 6286
imp 6287 910
imp 6288 89
imp 6289 89
imp 733 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
= 5358 935
imp 6299 89
all 6300
imp 6301 89
+ 940 5356
= 17 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
imp 6310 89
imp 4230 6311
imp 6312 89
imp 6313 89
imp 733 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6298 6322
all 6323
spec 963 17 1504
spec 6324 5 6325
spec 6284 1 6326
mp 921 6327 1504
mp 960 6257 6328
intro 6329
mp 6255 1504 6330
intro 6331
gen 6332
mp 966 1504 6333
intro 6334
dne 6335
intro 6336
gen 6337
mp 6243 6252 6338
gen 6339
mp 969 6238 6340
intro 6341
* 364 519
s 6343
+ 6344 1
= 6345 5200
imp 6346 89
all 6347
imp 6348 89
+ 5205 6343
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 6357 89
imp 5198 6358
imp 6359 89
imp 6360 89
imp 733 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
= 7 381
imp 6370 89
all 6371
imp 6372 89
* 1 381
+ 6374 5
= 512 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 325
imp 5195 6383
all 6384
all 6385
imp 6386 89
imp 6357 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 528 325
imp 2533 6395
all 6396
all 6397
imp 6398 89
imp 5290 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
= 856 692
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 689 6412
imp 6413 89
imp 6414 325
imp 683 6415
all 6416
all 6417
imp 6418 89
imp 679 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
all 6427
all 6428
spec 715 5 1504
spec 6429 1 6430
spec 713 283 6431
spec 6407 4942 6432
* 512 690
s 6434
+ 6435 1
= 6436 2539
imp 6437 89
all 6438
imp 6439 89
+ 2544 6434
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 89
imp 5254 6449
imp 6450 89
imp 6451 89
imp 733 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 2653 5321
all 6461
all 6462
* 519 856
s 6464
+ 6465 1
= 6466 2659
imp 6467 89
all 6468
imp 6469 89
+ 2664 6464
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
imp 6478 89
imp 6463 6479
imp 6480 89
imp 6481 89
imp 733 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
= 112 726
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 724 6495
imp 6496 89
= 364 4249
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 4248 6502
imp 6503 89
imp 5809 6504
imp 2533 6505
all 6506
all 6507
= 112 6441
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6440 6513
imp 6514 89
imp 6515 89
imp 6508 6516
imp 6517 89
imp 6518 89
imp 6497 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
spec 6488 5 1504
spec 6522 1 1504
* 51 112
s 6527
= 718 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 51
= 127 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
= 216 922
imp 6542 89
all 6543
imp 6544 89
= 216 1086
imp 6546 89
all 6547
imp 6548 89
* 51 127
s 6550
= 7 6551
imp 6552 89
all 6553
imp 6554 89
* 1 6551
+ 6556 5
= 364 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6555 6562
imp 6563 89
= 7 5872
imp 6565 89
all 6566
imp 6567 89
+ 5877 5
= 112 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 6564 6576
imp 6549 6577
spec 6385 0 1504
spec 6578 51 6579
spec 220 364 1504
mp 6545 6580 6581
mp 6541 6582 1504
mp 733 1504 6583
= 5 519
imp 6585 89
* 741 364
s 6587
= 4191 6588
imp 6589 89
all 6590
imp 6591 89
* 1 6588
+ 6593 4189
= 512 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6592 6599
imp 6600 89
+ 741 1
= 6602 1369
imp 6603 89
all 6604
imp 6605 89
+ 1320 1
= 6607 1283
imp 6608 89
all 6609
imp 6610 89
* 1320 512
s 6612
= 7 6613
imp 6614 89
all 6615
imp 6616 89
* 1 6613
+ 6618 5
= 519 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6617 6624
imp 6625 89
* 1320 127
s 6627
= 7 6628
imp 6629 89
all 6630
imp 6631 89
* 1 6628
+ 6633 5
= 364 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6632 6639
imp 6640 89
imp 6626 6641
imp 6611 6642
* 1 690
imp 699 6382
imp 2653 6645
all 6646
spec 6647 6 1504
spec 6643 6644 6648
= 6607 6
imp 6650 89
all 6651
imp 6652 89
imp 4105 6653
spec 175 6 1504
spec 6654 519 6655
mp 2359 6656 1504
mp 6606 6649 6657
* 283 512
s 6659
= 7 6660
imp 6661 89
all 6662
imp 6663 89
* 1 6660
+ 6665 5
= 519 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6664 6671
imp 6672 89
= 4244 6613
imp 6674 89
all 6675
imp 6676 89
+ 6618 4242
= 519 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6673 6685
imp 3559 6686
* 741 519
s 6688
= 5308 6689
imp 6690 89
all 6691
imp 6692 89
* 1 6689
+ 6694 5306
= 690 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
imp 699 6702
imp 2602 6703
all 6704
spec 6705 5 1504
spec 6687 1 6706
mp 2359 6707 1504
all 6647
imp 2743 866
all 6710
all 6711
= 665 1283
imp 6713 89
all 6714
imp 6715 89
imp 624 6673
imp 6716 6717
imp 6712 6718
= 169 1921
imp 6720 89
all 6721
imp 6722 89
* 168 856
s 6724
= 7 6725
imp 6726 89
all 6727
imp 6728 89
* 1 6725
+ 6730 5
= 1278 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6738 699
imp 6723 6739
all 6740
all 6741
imp 6382 699
imp 2653 6743
imp 6742 6744
all 6745
* 168 1278
s 6747
= 7 6748
imp 6749 89
all 6750
imp 6751 89
* 1 6748
+ 6753 5
= 1300 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 6752 6759
imp 6760 89
imp 6761 865
imp 511 6762
all 6763
all 6764
imp 528 865
imp 873 6766
imp 6765 6767
all 6768
all 6769
* 168 1300
s 6771
= 7 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 5
= 1336 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
= 1278 521
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 518 6790
imp 6791 89
imp 6785 6792
imp 511 6793
all 6794
all 6795
= 690 643
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 641 6801
imp 6802 89
imp 6803 6738
imp 873 6804
imp 6796 6805
all 6806
all 6807
all 6808
imp 2487 528
imp 511 6810
all 6811
all 6812
imp 880 6761
imp 873 6814
imp 6813 6815
all 6816
all 6817
all 6818
all 6819
= 1344 858
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 855 6825
imp 6826 89
imp 6827 528
imp 511 6828
all 6829
all 6830
= 1336 521
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 518 6836
imp 6837 89
imp 880 6838
imp 873 6839
imp 6831 6840
all 6841
all 6842
all 6843
all 6844
all 6845
spec 889 364 1504
spec 6846 127 6847
spec 6820 112 6848
spec 6809 17 6849
spec 6770 1086 6850
spec 6746 5 6851
spec 6719 1 6852
mp 6709 6853 1504
mp 5195 6854 1504
mp 325 6855 1504
mp 6382 6708 6856
mp 6601 6658 6857
intro 6858
= 25 690
imp 6860 89
all 6861
imp 6862 89
imp 1216 4105
imp 121 6864
spec 210 5 1504
spec 6865 519 6866
= 665 6
imp 6868 89
all 6869
imp 6870 89
imp 6871 121
spec 252 5 1504
spec 6872 519 6873
mp 5195 6874 1504
mp 6863 6867 6875
mp 6586 6876 1504
mp 2359 6859 6877
mp 4203 1504 6878
intro 6879
* 17 1278
s 6881
+ 6882 1
s 6
* 6884 127
s 6885
= 6883 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 6881
= 364 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
subst 1610 5 519 1504 1992
* 2747 127
s 6901
= 4244 6902
imp 6903 89
all 6904
imp 6905 89
* 1 6902
+ 6907 4242
= 364 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6906 6913
imp 6914 89
* 1369 112
s 6916
= 7 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 5
= 127 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
= 3281 6917
imp 6931 89
all 6932
imp 6933 89
+ 6922 519
= 127 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
+ 1369 1
* 1283 127
s 6944
= 6943 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 690
= 364 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
= 7 6945
imp 6959 89
all 6960
imp 6961 89
+ 6950 5
= 364 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6962 6968
imp 6969 89
imp 6970 4069
imp 6958 6971
* 1428 364
s 6973
= 169 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 17
= 512 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
= 7 6974
imp 6988 89
all 6989
imp 6990 89
+ 6979 5
= 512 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 104
imp 6987 7000
all 7001
= 169 6660
imp 7003 89
all 7004
imp 7005 89
+ 6665 17
= 519 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
imp 6673 104
imp 7014 7015
all 7016
all 7017
= 690 462
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 460 7023
imp 7024 89
= 690 617
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 616 7030
imp 7031 89
imp 7032 104
imp 7025 7033
all 7034
all 7035
all 7036
spec 630 112 1504
spec 7037 17 7038
spec 7018 519 7039
spec 7002 512 7040
spec 6972 1 7041
* 1369 364
s 7043
= 3281 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 519
= 512 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
= 6943 1369
imp 7058 89
all 7059
imp 7060 89
= 1284 1283
imp 7062 89
all 7063
imp 7064 89
* 1283 512
s 7066
= 7 7067
imp 7068 89
all 7069
imp 7070 89
* 1 7067
+ 7072 5
= 519 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7071 7078
imp 7079 89
imp 7080 6970
imp 7065 7081
spec 6647 519 1504
spec 7082 512 7083
spec 92 1086 1504
mp 7061 7084 7085
mp 7057 7086 1504
mp 6942 7042 7087
= 169 425
imp 7089 89
all 7090
imp 7091 89
* 1 425
+ 7093 17
= 364 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
subst 7101 5 519 1504 1504
mp 6930 7088 7102
subst 6915 512 1 7103 1504
subst 6899 519 5 6900 7104
mp 4203 1504 7105
intro 7106
mp 6586 6880 7107
intro 7108
dne 7109
intro 7110
intro 7111
gen 7112
gen 7113
mp 5198 1504 7114
mp 6357 7115 1504
intro 7116
mp 6360 6584 7117
intro 7118
mp 6363 6526 7119
intro 7120
mp 6524 6525 7121
intro 7122
intro 7123
mp 6386 1504 1504
intro 7125
intro 7126
mp 6388 1504 7127
intro 7128
dne 7129
mp 6386 7124 7130
intro 7131
mp 6357 1504 1504
intro 7133
intro 7134
mp 6388 1504 7135
intro 7136
dne 7137
mp 6357 7132 7138
intro 7139
mp 6389 7140 1504
mp 6490 1504 7141
intro 7142
gen 7143
mp 6391 1504 7144
intro 7145
dne 7146
mp 6460 1504 7147
intro 7148
gen 7149
mp 6394 6433 7150
intro 7151
dne 7152
intro 7153
mp 679 1504 1504
intro 7155
intro 7156
mp 911 1504 7157
intro 7158
dne 7159
mp 679 7154 7160
intro 7161
mp 909 1504 1504
intro 7163
intro 7164
mp 911 1504 7165
intro 7166
dne 7167
mp 909 7162 7168
intro 7169
mp 912 1504 1504
intro 7171
intro 7172
mp 914 1504 7173
intro 7174
dne 7175
mp 912 7170 7176
intro 7177
mp 914 1504 6214
intro 7179
dne 7180
mp 733 7178 7181
intro 7182
mp 915 7183 1504
mp 6369 1504 7184
intro 7185
gen 7186
mp 917 1504 7187
intro 7188
dne 7189
mp 5191 1504 7190
intro 7191
gen 7192
mp 920 1504 7193
intro 7194
dne 7195
intro 7196
gen 7197
gen 7198
gen 7199
mp 964 6342 7200
intro 7201
* 283 519
s 7203
= 7 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 5
= 690 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
imp 7217 89
all 7218
imp 865 89
all 7220
imp 7221 89
= 1278 318
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 307 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
all 7232
spec 335 512 1504
spec 7233 364 7234
spec 7222 5 7235
= 169 7204
imp 7237 89
all 7238
imp 7239 89
+ 7209 17
= 690 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
* 561 690
s 7249
= 7 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 5
= 856 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
* 561 512
s 7264
= 169 7265
imp 7266 89
all 7267
imp 7268 89
* 1 7265
+ 7270 17
= 519 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7269 7276
imp 7277 89
= 7 7265
imp 7279 89
all 7280
imp 7281 89
+ 7270 5
= 519 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7282 7288
imp 7289 89
imp 7290 104
imp 7278 7291
* 563 519
s 7293
= 169 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 17
= 690 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
= 7 7294
imp 7308 89
all 7309
imp 7310 89
+ 7299 5
= 690 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7311 7317
imp 7318 89
imp 7319 104
imp 7307 7320
all 7321
* 283 690
s 7323
= 169 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 17
= 856 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
= 7 7324
imp 7338 89
all 7339
imp 7340 89
+ 7329 5
= 856 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
imp 7349 104
imp 7337 7350
all 7351
all 7352
= 1278 462
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 460 7358
imp 7359 89
= 1278 617
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 616 7365
imp 7366 89
imp 7367 104
imp 7360 7368
all 7369
all 7370
all 7371
spec 630 364 1504
spec 7372 127 7373
spec 7353 17 7374
spec 7322 1 7375
spec 7292 5 7376
imp 7263 7290
imp 3706 7378
imp 683 6739
all 7380
spec 7381 17 1504
spec 7379 1 7382
mp 3683 7383 1504
mp 7217 7384 1504
mp 5928 7377 7385
mp 6102 7386 1504
subst 7263 1 5 7387 1504
mp 7248 1504 7388
intro 7389
gen 7390
mp 7219 7236 7391
intro 7392
dne 7393
intro 7394
intro 7395
intro 7396
gen 7397
gen 7398
gen 7399
gen 7400
gen 7401
gen 7402
gen 7403
mp 890 7202 7404
intro 7405
= 51 726
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
imp 724 7411
imp 7412 89
= 51 318
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 307 7418
imp 7419 89
s 2517
+ 7421 1
= 7422 743
imp 7423 89
all 7424
imp 7425 89
+ 748 2517
= 51 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7420 7434
imp 737 7435
all 7436
all 7437
imp 7413 89
imp 7438 7439
imp 7440 89
imp 7441 89
imp 7413 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
spec 846 51 1504
* 51 51
s 7449
= 718 7450
imp 7451 89
all 7452
imp 7453 89
* 1 7450
+ 7455 51
= 51 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7454 7461
imp 7462 89
* 168 51
s 7464
= 7 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 5
= 51 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
s 1122
+ 7479 1
* 741 51
s 7481
= 7480 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 1122
= 51 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
imp 7478 7495
imp 737 7496
all 7497
all 7498
imp 7463 89
imp 7499 7500
imp 7501 89
imp 7502 89
imp 7463 7503
imp 7504 89
spec 7445 51 1504
+ 717 0
= 7507 7450
spec 7452 0 1504
= 7507 1
+ 51 51
= 1 7450
= 7450 1
= 1 7511
= 7511 1
+ 51 0
s 7516
= 7517 193
add0 51
law 7519
refl 7517
law 7521
subst 7518 7516 51 7520 7522
addS 51 0
law 7524
subst 7515 7517 717 7523 7525
refl 7511
law 7527
subst 7514 7511 717 7526 7528
= 7450 193
spec 56 51 1504
refl 7450
law 7532
subst 7530 7449 51 7531 7533
subst 7513 717 7511 7529 7534
subst 7512 7450 7511 7535 7533
+ 7511 0
add0 7511
law 7538
= 7507 2338
refl 7507
law 7541
subst 7540 717 7511 7529 7542
subst 7510 7537 7511 7539 7543
subst 7510 7511 7450 7536 7544
mp 7508 7509 7545
intro 7546
mp 7454 1504 7547
* 0 7450
+ 7549 51
= 51 7550
spec 7458 0 1504
= 1 7550
= 7550 1
+ 0 51
spec 3 51 1504
= 7550 4815
= 7549 1
* 0 7511
spec 49 7511 1504
= 7549 48
refl 7549
law 7562
subst 7561 7450 7511 7535 7563
subst 7558 7559 0 7560 7564
refl 7550
law 7566
subst 7557 7549 0 7565 7567
subst 7554 7555 51 7556 7568
subst 7553 7550 51 7569 7567
mp 7551 7552 7570
intro 7571
mp 7460 7548 7572
intro 7573
mp 7463 1504 7574
= 169 17
imp 7576 89
all 7577
imp 7578 89
spec 181 5 1504
= 2 17
imp 7581 89
all 7582
imp 7583 89
= 665 0
imp 7585 89
all 7586
imp 7587 89
imp 97 4105
imp 7588 7589
spec 5982 0 5983
spec 7590 5 7591
mp 737 7592 1504
spec 97 5 1504
mp 7584 7593 7594
mp 7579 7580 7595
intro 7596
dne 7597
intro 7598
intro 7599
gen 7600
gen 7601
mp 7499 1504 7602
mp 7463 7603 7574
intro 7604
mp 7502 7575 7605
intro 7606
mp 7505 7506 7607
intro 7608
mp 7447 7448 7609
intro 7610
gen 7611
mp 849 7406 7612
intro 7613
imp 229 3442
spec 189 0 1504
spec 7615 17 7616
= 216 168
imp 7618 89
all 7619
imp 7620 89
imp 186 229
imp 7621 7622
spec 3896 193 3897
spec 7623 17 7624
spec 3900 1 3901
spec 97 1 1504
mp 97 7626 7627
mp 220 7625 7628
mp 423 1504 1504
intro 7630
intro 7631
mp 792 1504 7632
intro 7633
dne 7634
mp 423 7629 7635
mp 493 7617 7636
subst 1241 17 0 1504 5658
mp 3435 7637 7638
intro 7639
dne 7640
intro 7641
mp 796 1504 7642
spec 806 1 1504
mp 793 7644 1504
intro 7645
intro 7646
mp 809 7643 7647
intro 7648
intro 7649
gen 7650
gen 7651
gen 7652
gen 7653
mp 817 7614 7654
intro 7655
= 5 51
= 17 51
= 562 5872
imp 7659 89
all 7660
imp 7661 89
+ 5877 127
= 112 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7662 7668
imp 7669 89
imp 6576 1485
imp 7670 7671
= 169 6528
imp 7673 89
all 7674
imp 7675 89
+ 6533 17
= 127 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
= 7 6528
imp 7685 89
all 7686
imp 7687 89
+ 6533 5
= 127 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7688 7694
imp 7695 89
imp 7696 104
imp 7684 7697
all 7698
= 512 462
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 460 7704
imp 7705 89
= 512 617
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 616 7711
imp 7712 89
imp 7713 104
imp 7706 7714
all 7715
all 7716
all 7717
spec 630 5 1504
spec 7718 1 7719
spec 628 0 7720
spec 7699 17 7721
spec 7672 51 7722
mp 772 7723 1504
mp 733 7724 1504
intro 7725
mp 772 1504 1504
intro 7727
intro 7728
mp 774 1504 7729
intro 7730
dne 7731
mp 772 7726 7732
intro 7733
mp 760 1504 1504
intro 7735
intro 7736
mp 774 1504 7737
intro 7738
dne 7739
mp 760 7734 7740
intro 7741
mp 775 1504 1504
intro 7743
intro 7744
mp 777 1504 7745
intro 7746
dne 7747
mp 775 7742 7748
intro 7749
mp 777 1504 6214
intro 7751
dne 7752
mp 733 7750 7753
intro 7754
mp 778 7755 1504
mp 7658 1504 7756
intro 7757
gen 7758
mp 780 1504 7759
intro 7760
dne 7761
mp 7657 1504 7762
intro 7763
gen 7764
mp 783 1504 7765
intro 7766
dne 7767
intro 7768
gen 7769
gen 7770
mp 788 7656 7771
intro 7772
imp 363 268
imp 229 7774
all 7775
+ 364 17
+ 7777 1
= 7778 5
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
imp 7785 89
imp 229 7786
imp 7787 89
imp 7788 89
all 7789
+ 512 112
+ 7791 1
= 7792 5
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 271 7797
imp 7798 89
imp 7799 89
imp 229 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
spec 281 113 1504
spec 7805 5 7806
imp 865 325
imp 997 7808
all 7809
all 7810
imp 7811 89
imp 1067 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 699 650
imp 683 7821
all 7822
all 7823
imp 7824 89
all 7825
= 3179 5
imp 7827 89
all 7828
imp 7829 89
= 8 364
imp 7831 89
all 7832
imp 7833 89
imp 7834 268
imp 229 7835
all 7836
imp 865 650
imp 997 7838
all 7839
all 7840
imp 7841 89
all 7842
imp 7843 89
imp 3204 7844
imp 7837 7845
imp 229 7846
imp 6738 650
imp 511 7848
all 7849
all 7850
imp 7851 89
all 7852
imp 7853 89
imp 3215 7854
imp 271 7855
imp 229 7856
all 7857
= 1300 521
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 518 7863
imp 7864 89
imp 7865 650
imp 511 7866
all 7867
all 7868
imp 7869 89
all 7870
imp 7871 89
imp 5973 7872
imp 271 7873
imp 229 7874
all 7875
all 7876
spec 663 127 1504
spec 7877 112 7878
spec 7858 17 7879
spec 7847 1 7880
mp 229 7881 1504
mp 7776 7882 1504
= 3179 7777
imp 7884 89
all 7885
imp 7886 89
= 3192 7791
imp 7888 89
all 7889
imp 7890 89
imp 7796 3204
imp 7891 7892
+ 127 5
spec 3218 7894 3219
spec 7893 1 7895
= 7894 7894
spec 7885 5 1504
refl 7894
law 7899
mp 7897 7898 7900
intro 7901
mp 7887 7896 7902
mp 7782 7903 1504
mp 7830 7883 7904
= 1368 2381
imp 7906 89
all 7907
imp 7908 89
+ 2386 364
= 17 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7909 7915
imp 7916 89
imp 6738 325
imp 2359 7918
all 7919
all 7920
imp 7921 89
imp 7917 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
* 563 112
s 7931
= 562 7932
imp 7933 89
all 7934
imp 7935 89
* 1 7932
+ 7937 127
= 5 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7936 7943
imp 7944 89
= 127 6375
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 6373 7950
imp 7951 89
= 112 6375
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 6373 7957
imp 7958 89
imp 7952 7959
imp 997 7960
all 7961
all 7962
imp 7963 89
imp 7945 7964
imp 7965 89
imp 7966 89
all 7967
imp 7834 416
imp 229 7969
all 7970
imp 3942 497
imp 229 7972
all 7973
* 922 127
s 7975
= 169 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 17
= 5 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
= 364 521
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 518 7994
imp 7995 89
imp 7996 535
imp 2359 7997
all 7998
all 7999
imp 8000 89
imp 7989 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 264 8006
imp 7974 8007
imp 493 8008
imp 264 368
imp 229 8010
all 8011
= 5 6095
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 6094 8017
imp 8018 89
= 512 692
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 689 8024
imp 8025 89
= 112 692
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 689 8031
imp 8032 89
imp 8026 8033
imp 511 8034
all 8035
all 8036
imp 8037 89
imp 8019 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 363 8043
imp 8012 8044
imp 359 8045
all 8046
spec 551 1 1504
spec 550 5 8048
spec 8047 112 8049
spec 8009 17 8050
mp 225 8051 1504
mp 7971 8052 1504
= 7792 17
imp 8054 89
all 8055
imp 8056 89
= 113 7791
imp 8058 89
all 8059
imp 8060 89
+ 519 127
= 128 8062
imp 8063 89
all 8064
imp 8065 89
+ 8062 1
= 8067 5
imp 8068 89
all 8069
imp 8070 89
imp 8071 635
imp 8066 8072
= 3179 17
imp 8074 89
all 8075
imp 8076 89
imp 108 7830
imp 8077 8078
all 8079
spec 125 17 1504
spec 8080 7777 8081
spec 8073 5 8082
+ 17 364
= 8084 7777
spec 8059 364 1504
+ 1 112
= 113 8087
spec 15 17 1504
spec 8088 364 8089
mp 8085 8086 8090
intro 8091
mp 8061 8083 8092
mp 8057 8093 1504
mp 117 8053 8094
= 1851 2573
imp 8096 89
all 8097
imp 8098 89
+ 2578 512
= 17 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
imp 6761 325
imp 2568 8108
all 8109
all 8110
imp 8111 89
imp 8107 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
spec 8118 1 1504
imp 865 7959
imp 997 8122
all 8123
all 8124
imp 8125 89
imp 7945 8126
imp 8127 89
spec 7925 17 1504
mp 7945 1504 1504
= 364 6666
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 6664 8135
imp 8136 89
= 127 6666
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 6664 8142
imp 8143 89
imp 8137 8144
imp 3532 8145
= 364 692
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 689 8151
imp 8152 89
imp 8026 8153
imp 2568 8154
all 8155
spec 8156 5 1504
spec 8146 1 8157
mp 997 8158 1504
imp 1555 8137
imp 3532 8160
imp 6761 8026
imp 2568 8162
all 8163
spec 8164 5 1504
spec 8161 1 8165
mp 997 8166 1504
mp 865 8167 1504
mp 7952 8159 8168
intro 8169
intro 8170
gen 8171
gen 8172
mp 8125 8130 8173
intro 8174
mp 8128 8129 8175
intro 8176
mp 7927 8121 8177
intro 8178
intro 8179
mp 7963 1504 1504
intro 8181
intro 8182
mp 7965 1504 8183
intro 8184
dne 8185
mp 7963 8180 8186
intro 8187
intro 8130
intro 8189
mp 7965 1504 8190
intro 8191
dne 8192
mp 7945 8188 8193
intro 8194
mp 7966 8195 1504
mp 8120 1504 8196
intro 8197
gen 8198
mp 7968 8095 8199
intro 8200
dne 8201
mp 7930 1504 8202
intro 8203
gen 8204
mp 7826 7905 8205
intro 8206
dne 8207
intro 8208
mp 7782 1504 1504
intro 8210
intro 8211
mp 7784 1504 8212
intro 8213
dne 8214
mp 7782 8209 8215
intro 8216
mp 7776 1504 1504
intro 8218
intro 8219
mp 7784 1504 8220
intro 8221
dne 8222
mp 7776 8217 8223
intro 8224
mp 7785 1504 1504
intro 8226
intro 8227
mp 7787 1504 8228
intro 8229
dne 8230
mp 7785 8225 8231
intro 8232
mp 229 1504 1504
intro 8234
intro 8235
mp 7787 1504 8236
intro 8237
dne 8238
mp 229 8233 8239
intro 8240
mp 7788 8241 1504
mp 7820 1504 8242
intro 8243
gen 8244
mp 7790 7807 8245
intro 8246
dne 8247
gen 8248
gen 8249
gen 8250
gen 8251
mp 716 7773 8252
intro 8253
imp 699 7959
imp 3689 8255
all 8256
all 8257
imp 8258 89
all 8259
imp 8260 89
imp 264 8261
all 8262
= 25 17
imp 8264 89
all 8265
imp 8266 89
spec 8262 5 1504
spec 92 5 1504
mp 8267 8268 8269
intro 8270
= 169 561
imp 8272 89
all 8273
imp 8274 89
imp 8275 8255
all 8276
all 8277
imp 8278 89
all 8279
imp 8280 89
imp 423 8281
imp 8262 8282
all 8283
imp 737 651
all 8285
all 8286
imp 8287 89
all 8288
imp 8289 89
imp 7584 8290
ind 8262
= 0 318
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 307 8297
imp 8298 89
imp 6382 8299
imp 737 8300
all 8301
all 8302
spec 8288 0 1504
mp 8303 8304 7602
intro 8305
intro 8306
mp 8291 8292 8307
mp 264 1504 1504
= 169 563
imp 8310 89
all 8311
imp 8312 89
imp 865 535
imp 8313 8314
all 8315
all 8316
imp 8317 89
all 8318
imp 8319 89
imp 6673 89
all 8321
imp 699 89
all 8323
imp 8324 89
= 856 318
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 307 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
all 8335
spec 335 364 1504
spec 8336 127 8337
spec 8325 5 8338
imp 6738 8033
imp 926 8340
all 8341
all 8342
imp 8343 89
all 8344
imp 8345 89
* 561 364
s 8347
= 169 8348
imp 8349 89
all 8350
imp 8351 89
* 1 8348
+ 8353 17
= 5 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8352 8359
imp 8360 89
imp 8153 8033
imp 683 8362
all 8363
all 8364
imp 8365 89
imp 8361 8366
imp 8367 89
imp 8368 89
all 8369
= 59 512
imp 8371 89
all 8372
imp 8373 89
imp 7834 8374
imp 229 8375
all 8376
* 563 512
s 8378
= 169 8379
imp 8380 89
all 8381
imp 8382 89
* 1 8379
+ 8384 17
= 5 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8383 8390
imp 8391 89
= 512 858
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 855 8397
imp 8398 89
= 112 858
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 855 8404
imp 8405 89
imp 8399 8406
imp 997 8407
all 8408
all 8409
imp 8410 89
imp 8392 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 7834 8416
imp 8377 8417
imp 1761 8418
= 216 512
imp 8420 89
all 8421
imp 8422 89
= 59 519
imp 8424 89
all 8425
imp 8426 89
imp 264 8427
imp 229 8428
all 8429
= 5 7241
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 7240 8435
imp 8436 89
= 519 6731
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 6729 8442
imp 8443 89
= 112 6731
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 6729 8449
imp 8450 89
imp 8444 8451
imp 511 8452
all 8453
all 8454
imp 8455 89
imp 8437 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 3942 8461
imp 8430 8462
imp 8423 8463
all 8464
= 690 521
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 518 8470
imp 8471 89
imp 8472 535
imp 511 8473
all 8474
all 8475
imp 8476 89
imp 507 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 264 8482
imp 500 8483
imp 493 8484
all 8485
all 8486
spec 551 5 1504
spec 8487 112 8488
spec 8465 17 8489
spec 8419 1 8490
mp 359 8491 1504
= 8 519
imp 8493 89
all 8494
imp 8495 89
imp 8496 8374
imp 229 8497
spec 8498 1 1504
mp 229 8499 1504
= 128 512
imp 8501 89
all 8502
imp 8503 89
= 25 364
imp 8505 89
all 8506
imp 8507 89
imp 7830 108
imp 8508 8509
spec 125 1 1504
spec 124 112 8511
spec 8510 364 8512
mp 363 8513 1504
mp 8504 8514 1504
mp 3942 8500 8515
intro 8516
intro 8517
gen 8518
mp 371 8492 8519
= 3207 127
imp 8521 89
all 8522
imp 8523 89
imp 5973 108
imp 6863 8525
spec 124 512 8511
spec 8526 112 8527
* 561 519
s 8529
= 7 8530
imp 8531 89
all 8532
imp 8533 89
* 1 8530
+ 8535 5
= 690 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8534 8541
imp 8542 89
= 8 690
imp 8544 89
all 8545
imp 8546 89
imp 8543 8547
imp 865 1512
all 8549
= 8 1278
imp 8551 89
all 8552
imp 8553 89
imp 7229 8554
all 8555
all 8556
spec 556 512 1504
spec 8557 364 8558
spec 8550 17 8559
spec 8548 1 8560
mp 6673 8561 1504
mp 8496 8528 8562
mp 8524 8563 1504
mp 363 8520 8564
imp 6761 8406
imp 1090 8566
all 8567
all 8568
imp 8569 89
all 8570
imp 8571 89
spec 8570 1 1504
= 5 364
imp 8574 89
= 665 519
imp 8576 89
all 8577
imp 8578 89
= 512 7342
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 7341 8584
imp 8585 89
= 127 7342
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 7341 8591
imp 8592 89
imp 8586 8593
imp 8579 8594
= 364 6731
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 6729 8600
imp 8601 89
imp 8444 8602
imp 2359 8603
all 8604
spec 8605 5 1504
spec 8595 1 8606
mp 683 8607 1504
* 283 1278
s 8609
= 7 8610
imp 8611 89
all 8612
imp 8613 89
* 1 8610
+ 8615 5
= 1300 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8614 8621
imp 8622 89
imp 8623 8586
imp 8579 8624
imp 6785 8444
imp 2359 8626
all 8627
spec 8628 5 1504
spec 8625 1 8629
mp 683 8630 1504
mp 6738 8631 1504
mp 8153 8608 8632
intro 8633
= 25 512
imp 8635 89
all 8636
imp 8637 89
spec 6865 364 6866
spec 6872 364 6873
mp 926 8640 1504
mp 8638 8639 8641
mp 8575 8642 1504
mp 683 8634 8643
mp 8033 1504 8644
intro 8645
* 6 690
s 8647
= 169 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 17
= 127 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
subst 1610 5 364 1504 1992
* 922 856
s 8663
= 7 8664
imp 8665 89
all 8666
imp 8667 89
* 1 8664
+ 8669 5
= 1278 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8668 8675
imp 8676 89
* 1086 690
s 8678
= 7 8679
imp 8680 89
all 8681
imp 8682 89
* 1 8679
+ 8684 5
= 127 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8683 8690
imp 8691 89
= 562 8664
imp 8693 89
all 8694
imp 8695 89
+ 8669 127
= 1278 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
* 1086 1278
s 8705
= 1368 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 364
= 1300 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
= 7 8706
imp 8720 89
all 8721
imp 8722 89
+ 8711 5
= 1300 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
imp 8731 1628
imp 8719 8732
* 1369 1300
s 8734
= 169 8735
imp 8736 89
all 8737
imp 8738 89
* 1 8735
+ 8740 17
= 1336 8741
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 8739 8746
imp 8747 89
= 7 8735
imp 8749 89
all 8750
imp 8751 89
+ 8740 5
= 1336 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8752 8758
imp 8759 89
imp 8760 104
imp 8748 8761
all 8762
* 283 1336
s 8764
= 169 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 17
= 1339 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
= 7 8765
imp 8779 89
all 8780
imp 8781 89
+ 8770 5
= 1339 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 104
imp 8778 8791
all 8792
all 8793
= 1344 462
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 460 8799
imp 8800 89
= 1344 617
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 616 8806
imp 8807 89
imp 8808 104
imp 8801 8809
all 8810
all 8811
all 8812
spec 630 856 1504
spec 8813 690 8814
spec 8794 364 8815
spec 8763 112 8816
spec 8733 1 8817
mp 8704 8818 1504
mp 8677 8819 1504
subst 8692 112 1 8820 1504
intro 8821
* 6 1278
s 8823
= 169 8824
imp 8825 89
all 8826
imp 8827 89
* 1 8824
+ 8829 17
= 1300 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8828 8835
imp 8836 89
= 1 512
refl 364
law 8839
subst 8838 364 5 8662 8840
subst 8837 5 364 8841 1504
mp 8677 8822 8842
subst 8661 364 5 8662 8843
mp 8033 1504 8844
intro 8845
mp 8575 8646 8846
intro 8847
dne 8848
intro 8849
intro 8850
gen 8851
gen 8852
mp 8343 8573 8853
intro 8854
intro 8855
mp 8365 1504 1504
intro 8857
intro 8858
mp 8367 1504 8859
intro 8860
dne 8861
mp 8365 8856 8862
intro 8863
mp 8361 1504 1504
intro 8865
intro 8866
mp 8367 1504 8867
intro 8868
dne 8869
mp 8361 8864 8870
intro 8871
mp 8368 8872 1504
mp 8572 1504 8873
intro 8874
gen 8875
mp 8370 8565 8876
intro 8877
dne 8878
mp 8346 1504 8879
intro 8880
gen 8881
mp 8322 8339 8882
intro 8883
dne 8884
mp 8320 1504 8885
intro 8886
gen 8887
mp 8260 8309 8888
intro 8889
dne 8890
intro 8891
= 25 168
imp 8893 89
all 8894
imp 8895 89
imp 186 108
imp 8896 8897
spec 124 193 8511
spec 8898 17 8899
spec 102 1 1504
mp 102 8900 8901
mp 423 8902 1504
mp 264 8892 8903
intro 8904
intro 8905
gen 8906
mp 8284 8308 8907
mp 8263 8271 8908
intro 8909
intro 8910
intro 8911
gen 8912
gen 8913
gen 8914
gen 8915
mp 664 8254 8916
intro 8917
+ 470 5
= 8919 364
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 616 8924
imp 8925 89
+ 470 17
= 8927 364
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 460 8932
imp 8933 89
= 665 8348
imp 8935 89
all 8936
imp 8937 89
* 8348 1
+ 8939 112
= 8940 512
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8938 8945
imp 8946 89
= 7 8348
imp 8948 89
all 8949
imp 8950 89
+ 8939 5
= 8952 512
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8951 8957
imp 8958 89
imp 8959 1215
imp 8947 8960
* 8379 1
+ 8962 17
= 8963 519
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8383 8968
imp 8969 89
= 7 8379
imp 8971 89
all 8972
imp 8973 89
+ 8962 5
= 8975 519
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8974 8980
imp 8981 89
imp 8982 104
imp 8970 8983
all 8984
= 587 690
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 586 8990
imp 8991 89
= 289 690
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 287 8997
imp 8998 89
imp 8999 104
imp 8992 9000
all 9001
all 9002
spec 606 127 1504
spec 9003 302 9004
spec 8985 5 9005
spec 8961 1 9006
+ 8353 5
= 512 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 8951 9013
imp 9014 89
imp 9015 8959
* 514 1
+ 9017 5
= 9018 519
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 518 9023
imp 9024 89
imp 528 9025
all 9026
= 690 318
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 307 9032
imp 9033 89
= 309 690
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 307 9039
imp 9040 89
imp 9034 9041
all 9042
all 9043
spec 611 127 1504
spec 9044 112 9045
spec 9027 17 9046
spec 9016 5 9047
mp 469 9048 1504
mp 8934 9007 9049
spec 9016 1 9047
mp 624 9051 1504
mp 8926 9050 9052
intro 9053
intro 9054
gen 9055
gen 9056
gen 9057
gen 9058
gen 9059
mp 631 8918 9060
intro 9061
mp 307 1504 1504
intro 9063
intro 9064
mp 324 1504 9065
intro 9066
dne 9067
mp 307 1504 9068
mp 322 1504 1504
intro 9070
intro 9071
mp 324 1504 9072
intro 9073
dne 9074
spec 8929 1 1504
* 428 5
+ 9077 17
= 9078 1
subst 4071 127 318 1504 4073
= 9078 42
= 470 461
spec 66 303 1504
spec 9082 1 9083
refl 309
law 9085
subst 9081 308 317 9084 9086
subst 9079 318 127 9080 9087
mp 310 9076 9088
intro 9089
mp 8931 1504 9090
intro 9091
gen 9092
mp 321 9075 9093
intro 9094
dne 9095
mp 313 9069 9096
intro 9097
intro 9098
gen 9099
gen 9100
gen 9101
gen 9102
mp 612 9062 9103
intro 9104
imp 573 89
all 9106
+ 568 17
= 569 9108
= 4058 8087
imp 9110 3497
spec 4064 17 4065
spec 9111 568 9112
+ 5786 127
= 9114 1
= 512 1
* 563 1
+ 9117 112
+ 5786 112
= 9118 9119
imp 264 1215
imp 121 9121
spec 214 5 1504
spec 9122 1 9123
= 665 563
imp 9125 89
all 9126
imp 9127 89
= 562 922
imp 9129 89
all 9130
imp 9131 89
+ 1017 112
= 9133 512
+ 9117 127
= 9135 512
imp 9136 204
imp 9134 9137
imp 9132 9138
= 1368 1086
imp 9140 89
all 9141
imp 9142 89
+ 2380 127
= 9144 519
* 922 1
+ 9146 364
= 9147 519
imp 9148 204
imp 9145 9149
imp 9143 9150
all 9151
= 1851 1369
imp 9153 89
all 9154
imp 9155 89
+ 2572 364
= 9157 690
* 1086 1
+ 9159 17
= 9160 690
imp 9161 204
imp 9158 9162
imp 9156 9163
all 9164
all 9165
= 562 1283
imp 9167 89
all 9168
imp 9169 89
+ 2623 112
= 9171 856
* 1369 1
+ 9173 17
= 9174 856
imp 9175 204
imp 9172 9176
imp 9170 9177
all 9178
all 9179
all 9180
all 3993
spec 581 364 1504
spec 9182 127 9183
spec 9181 17 9184
spec 9166 112 9185
spec 9152 1 9186
spec 9139 5 9187
mp 9128 9188 1504
mp 573 9189 1504
mp 570 9190 1504
mp 108 9124 9191
= 1368 922
imp 9193 89
all 9194
imp 9195 89
= 9114 512
= 9118 512
imp 9198 264
imp 9197 9199
imp 9196 9200
= 1851 1086
imp 9202 89
all 9203
imp 9204 89
+ 2380 364
= 9206 519
+ 9146 127
= 9208 519
imp 9209 204
imp 9207 9210
imp 9205 9211
all 9212
= 3281 1369
imp 9214 89
all 9215
imp 9216 89
+ 2572 512
= 9218 690
imp 9219 9162
imp 9217 9220
all 9221
all 9222
spec 9181 112 9184
spec 9223 17 9224
spec 9213 5 9225
spec 9201 1 9226
mp 567 9227 1504
mp 570 9228 1504
mp 573 9229 1504
mp 204 9192 9230
subst 1610 5 1 9231 1992
subst 1467 1 5 9232 2218
refl 9108
law 9234
subst 9120 5 1 9233 9235
= 1 9133
refl 572
law 9238
subst 9237 572 364 1504 9239
subst 9116 572 9108 9236 9240
subst 9115 364 9108 9241 1504
mp 9109 9113 9242
mp 3476 1504 9243
intro 9244
gen 9245
mp 9107 1504 9246
intro 9247
dne 9248
mp 37 1504 9249
intro 9250
gen 9251
mp 590 1504 9252
intro 9253
dne 9254
intro 9255
mp 598 1504 1504
intro 9257
intro 9258
mp 600 1504 9259
intro 9260
dne 9261
mp 598 9256 9262
intro 9263
mp 287 1504 1504
intro 9265
intro 9266
mp 600 1504 9267
intro 9268
dne 9269
mp 287 9264 9270
intro 9271
mp 601 9272 1504
intro 9273
mp 591 1504 1504
intro 9275
intro 9276
mp 593 1504 9277
intro 9278
dne 9279
mp 591 9274 9280
intro 9281
mp 586 1504 1504
intro 9283
intro 9284
mp 593 1504 9285
intro 9286
dne 9287
mp 586 9282 9288
intro 9289
mp 594 9290 1504
intro 9291
intro 9292
gen 9293
gen 9294
gen 9295
gen 9296
mp 607 9105 9297
intro 9298
s 9114
+ 9300 1
= 9301 9114
imp 9302 89
all 9303
imp 9304 89
spec 181 569 1504
+ 9133 1
= 9307 9114
imp 9308 89
all 9309
imp 9310 89
= 9301 9133
imp 9312 89
all 9313
imp 9314 89
+ 6140 364
s 9316
+ 9317 1
* 922 17
+ 9319 127
= 9318 9320
imp 9321 89
all 9322
imp 9323 89
+ 9320 1
= 9325 5
imp 9326 89
all 9327
imp 9328 89
= 9318 5
imp 9330 89
all 9331
imp 9332 89
imp 9329 9333
imp 9324 9334
* 1086 127
+ 9336 512
s 9337
+ 9338 1
= 9339 17
imp 9340 89
all 9341
imp 9342 89
= 9339 5
imp 9344 89
all 9345
imp 9346 89
imp 108 9347
imp 9343 9348
all 9349
s 569
spec 125 9351 1504
spec 9350 572 9352
spec 9335 569 9353
+ 5786 563
+ 9355 1
= 9356 9133
imp 9357 89
all 9358
imp 9359 89
= 9301 9355
imp 9361 89
all 9362
imp 9363 89
+ 6140 922
= 9318 9365
imp 9366 89
all 9367
imp 9368 89
+ 9365 1
= 9370 5
imp 9371 89
all 9372
imp 9373 89
imp 9374 9333
imp 9369 9375
+ 568 561
spec 9350 9377 9352
spec 9376 572 9378
+ 5786 561
+ 9380 1
= 9381 9355
imp 9382 89
all 9383
imp 9384 89
= 9301 9380
imp 9386 89
all 9387
imp 9388 89
+ 6140 563
= 9318 9390
imp 9391 89
all 9392
imp 9393 89
+ 9390 1
= 9395 5
imp 9396 89
all 9397
imp 9398 89
imp 9399 9333
imp 9394 9400
+ 568 283
spec 9350 9402 9352
spec 9401 9377 9403
= 9351 9402
= 9300 1
imp 9406 9333
spec 110 9351 1504
spec 9407 9402 9408
= 1 9380
addS 568 112
law 9411
refl 9402
law 9413
subst 9410 9402 9351 9412 9414
mp 9405 9409 9415
mp 9389 9404 9416
+ 5786 1
= 9418 5786
imp 9419 89
all 9420
imp 9421 89
+ 6140 1
= 9423 6140
imp 9424 89
all 9425
imp 9426 89
+ 6140 5
= 9395 9428
imp 9429 89
all 9430
imp 9431 89
imp 4133 9432
imp 9427 9433
+ 9336 1
= 9435 9336
imp 9436 89
all 9437
imp 9438 89
+ 9336 17
+ 9440 1
+ 9336 5
= 9441 9442
imp 9443 89
all 9444
imp 9445 89
imp 108 9446
imp 9439 9447
all 9448
+ 7043 1
= 9450 112
imp 9451 89
all 9452
imp 9453 89
+ 7043 17
+ 9455 1
= 9456 135
imp 9457 89
all 9458
imp 9459 89
imp 108 9460
imp 9454 9461
all 9462
all 9463
spec 144 568 1504
spec 9464 568 9465
spec 9449 283 9466
spec 9434 561 9467
spec 92 568 1504
mp 9422 9468 9469
mp 567 9470 1504
mp 9385 9417 9471
mp 9364 9379 9472
+ 1017 1
= 9474 9133
imp 9475 89
all 9476
imp 9477 89
= 9356 1017
imp 9479 89
all 9480
imp 9481 89
= 9370 9319
imp 9483 89
all 9484
imp 9485 89
+ 9319 1
= 9487 5
imp 9488 89
all 9489
imp 9490 89
imp 9491 9374
imp 9486 9492
+ 9336 1086
+ 9494 1
= 9495 17
imp 9496 89
all 9497
imp 9498 89
= 9495 5
imp 9500 89
all 9501
imp 9502 89
imp 108 9503
imp 9499 9504
all 9505
spec 125 9377 1504
spec 9506 571 9507
spec 9493 572 9508
* 563 168
+ 9510 1
= 9511 1017
imp 9512 89
all 9513
imp 9514 89
= 9356 9510
imp 9516 89
all 9517
imp 9518 89
* 922 283
= 9370 9520
imp 9521 89
all 9522
imp 9523 89
+ 9520 1
= 9525 5
imp 9526 89
all 9527
imp 9528 89
imp 9529 9374
imp 9524 9530
* 561 6
spec 9506 9532 9507
spec 9531 571 9533
= 9377 9532
= 9355 1
imp 9536 9374
spec 110 9377 1504
spec 9537 9532 9538
= 1 9510
mulS 561 5
law 9541
refl 9532
law 9543
subst 9540 9532 9377 9542 9544
mp 9535 9539 9545
mp 9519 9534 9546
= 9525 2380
imp 9548 89
all 9549
imp 9550 89
imp 4105 9551
imp 6139 9552
= 3281 1086
imp 9554 89
all 9555
imp 9556 89
* 1086 17
+ 9558 1
= 9559 2572
imp 9560 89
all 9561
imp 9562 89
imp 108 9563
imp 9557 9564
all 9565
= 6943 112
imp 9567 89
all 9568
imp 9569 89
* 1369 17
+ 9571 1
= 9572 148
imp 9573 89
all 9574
imp 9575 89
imp 108 9576
imp 9570 9577
all 9578
all 9579
spec 157 561 1504
spec 9580 561 9581
spec 9566 6 9582
spec 9553 1 9583
mp 6135 9584 6173
mp 186 9585 1504
mp 9515 9547 9586
mp 9482 9509 9587
= 572 572
spec 9476 17 1504
mp 9589 9590 9239
intro 9591
mp 9478 9588 9592
mp 9360 9473 9593
mp 9315 9354 9594
= 572 569
= 9133 1
imp 9597 9329
spec 110 572 1504
spec 9598 569 9599
= 1 9114
refl 569
law 9602
subst 9601 569 364 1504 9603
subst 9597 364 569 9604 1504
mp 9596 9600 9605
mp 9311 9595 9606
mp 9305 9306 9607
intro 9608
imp 204 89
spec 559 1 1504
spec 558 5 9611
mp 9610 9612 1504
mp 186 9609 9613
intro 9614
dne 9615
intro 9616
intro 9617
intro 9618
gen 9619
gen 9620
gen 9621
gen 9622
gen 9623
gen 9624
mp 582 9299 9625
intro 9626
imp 1467 89
spec 210 1 1504
spec 209 5 9629
imp 272 264
spec 206 5 1504
spec 9631 1 9632
mp 200 9633 1504
mp 204 9630 9634
imp 1215 121
spec 110 5 1504
spec 9636 1 9637
subst 1467 1 5 1504 2218
mp 104 9638 9639
mp 108 1504 9640
intro 9641
mp 9628 9635 9642
intro 9643
gen 9644
gen 9645
mp 560 9627 9646
intro 9647
+ 5 317
= 9649 127
spec 8506 317 1504
* 5 428
+ 17 9652
= 9653 1
spec 4581 317 4582
subst 9654 318 127 9080 9655
mp 9650 9651 9656
intro 9657
mp 8508 1504 9658
intro 9659
gen 9660
mp 321 9075 9661
intro 9662
dne 9663
intro 9664
gen 9665
gen 9666
gen 9667
gen 9668
mp 557 9648 9669
intro 9670
s 4017
* 9672 1
* 8348 17
s 9674
= 9673 9675
imp 9676 89
all 9677
imp 9678 89
imp 800 9679
all 9680
imp 9681 89
all 9682
imp 204 368
imp 229 9684
all 9685
* 6 512
s 9687
* 9688 1
* 6660 17
s 9690
= 9689 9691
imp 9692 89
all 9693
imp 9694 89
imp 423 9695
all 9696
imp 9697 89
all 9698
imp 9699 89
imp 9686 9700
imp 359 9701
spec 442 17 1504
spec 9702 5 9703
mp 493 9704 1504
mp 500 9705 1504
+ 8353 112
= 5 9707
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
imp 8938 9712
imp 9713 89
imp 699 8033
imp 683 9715
all 9716
all 9717
imp 9718 89
imp 9714 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
s 9077
* 427 364
+ 9726 17
* 9725 9727
+ 364 9728
= 9729 462
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 460 9734
imp 9735 89
* 8379 112
s 9737
* 8378 519
+ 9739 127
* 9738 9740
+ 519 9741
= 9742 521
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 518 9747
imp 9748 89
imp 528 9749
imp 511 9750
all 9751
all 9752
imp 9753 89
imp 9736 9754
imp 9755 89
s 308
* 302 127
+ 9758 5
* 9757 9759
+ 127 9760
spec 9722 9761 1504
= 25 427
imp 9763 89
all 9764
imp 9765 89
imp 121 6871
spec 175 5 1504
spec 9767 302 9768
= 128 427
imp 9770 89
all 9771
imp 9772 89
= 25 127
imp 9774 89
all 9775
imp 9776 89
imp 7830 121
imp 3934 9778
= 128 17
imp 9780 89
all 9781
imp 9782 89
imp 108 635
imp 9783 9784
all 9785
spec 125 5 1504
spec 9786 112 9787
spec 9779 302 9788
mp 9777 9789 1504
+ 6550 1
= 9791 427
imp 9792 89
all 9793
imp 9794 89
= 128 6550
imp 9796 89
all 9797
imp 9798 89
* 51 364
= 3179 9800
imp 9801 89
all 9802
imp 9803 89
+ 9800 1
= 9805 5
imp 9806 89
all 9807
imp 9808 89
imp 9809 7830
imp 9804 9810
= 3192 17
imp 9812 89
all 9813
imp 9814 89
imp 108 3204
imp 9815 9816
all 9817
spec 125 112 1504
spec 9818 6527 9819
spec 9811 302 9820
= 112 6527
imp 1628 7830
spec 110 112 1504
spec 9823 6527 9824
= 1 6550
spec 56 112 1504
refl 6527
law 9828
subst 9826 6527 112 9827 9829
mp 9822 9825 9830
mp 9799 9821 9831
= 128 127
imp 9833 89
all 9834
imp 9835 89
= 9805 568
imp 9837 89
all 9838
imp 9839 89
imp 7830 9840
imp 3887 9841
= 216 563
imp 9843 89
all 9844
imp 9845 89
= 2295 1017
imp 9847 89
all 9848
imp 9849 89
imp 108 9850
imp 9846 9851
all 9852
= 2295 148
imp 9854 89
all 9855
imp 9856 89
imp 108 9857
imp 493 9858
all 9859
all 9860
spec 157 51 1504
spec 9861 168 9862
spec 9853 112 9863
spec 9842 112 9864
spec 220 17 1504
mp 3883 9865 9866
spec 92 112 1504
mp 9836 9867 9868
mp 9795 9832 9869
mp 9773 9790 9870
mp 9766 9769 9871
mp 460 1504 9872
* 1 9759
+ 9874 127
* 9875 303
+ 9876 5
= 9761 9877
spec 9731 9875 1504
s 470
* 9880 9727
+ 364 9881
* 1 9727
+ 9883 364
* 9884 428
+ 9885 17
= 9882 9886
s 8939
* 8347 512
+ 9889 5
* 9888 9890
+ 512 9891
* 1 9890
+ 9893 512
* 9894 8348
+ 9895 5
= 9892 9896
all 9897
s 8962
* 8378 17
+ 9900 5
* 9899 9901
+ 17 9902
* 1 9901
+ 9904 17
* 9905 8379
+ 9906 5
= 9903 9907
all 9908
all 9909
spec 455 302 1504
spec 9910 127 9911
spec 9898 5 9912
spec 9887 1 9913
mp 9878 9879 9914
intro 9915
mp 9733 9873 9916
intro 9917
mp 9736 1504 9918
= 9017 9741
imp 9920 89
all 9921
imp 9922 89
* 7204 1
= 9924 5
imp 9925 89
all 9926
imp 9927 89
+ 690 5
= 9929 7241
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 7240 9934
imp 9935 89
imp 9928 9936
imp 7248 9937
+ 9889 112
* 9675 9939
= 169 7250
imp 9941 89
all 9942
imp 9943 89
+ 7255 17
= 856 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9944 9950
imp 9951 89
* 7250 1
= 9953 5
imp 9954 89
all 9955
imp 9956 89
+ 856 5
= 9958 9945
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9944 9963
imp 9964 89
imp 9957 9965
imp 9952 9966
all 9967
* 1306 1
= 9969 5
imp 9970 89
all 9971
imp 9972 89
+ 1278 5
= 9974 1312
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 1310 9979
imp 9980 89
imp 9973 9981
imp 1319 9982
all 9983
all 9984
= 1300 462
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
imp 460 9990
imp 9991 89
+ 1300 5
= 9993 462
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 460 9998
imp 9999 89
imp 474 10000
imp 9992 10001
all 10002
all 10003
all 10004
spec 488 512 1504
spec 10005 364 10006
spec 9985 5 10007
spec 9968 1 10008
spec 9938 9940 10009
mp 528 10010 1504
= 9017 9738
imp 10012 89
all 10013
imp 10014 89
* 922 519
s 10016
* 10017 127
s 10018
= 9924 10019
imp 10020 89
all 10021
imp 10022 89
* 10019 5
= 9924 10024
imp 10025 89
all 10026
imp 10027 89
imp 10023 10028
= 9953 17
imp 10030 89
all 10031
imp 10032 89
= 9953 69
imp 10034 89
all 10035
imp 10036 89
imp 10033 10037
all 10038
spec 249 9672 1504
spec 10039 9675 10040
spec 10029 9939 10041
* 6 519
s 10043
* 10044 1
= 10045 10019
imp 10046 89
all 10047
imp 10048 89
imp 1765 10049
spec 10050 5 1504
mp 511 10051 1504
mp 10015 10042 10052
mp 9923 10011 10053
intro 10054
intro 10055
gen 10056
gen 10057
mp 9753 9919 10058
intro 10059
mp 9756 9762 10060
intro 10061
mp 9724 1504 10062
intro 10063
gen 10064
mp 9683 9706 10065
intro 10066
dne 10067
intro 10068
intro 10069
intro 10070
gen 10071
gen 10072
gen 10073
gen 10074
mp 552 9671 10075
intro 10076
mp 460 1504 1504
intro 10078
intro 10079
mp 468 1504 10080
intro 10081
dne 10082
mp 460 1504 10083
mp 466 1504 1504
intro 10085
intro 10086
mp 468 1504 10087
intro 10088
dne 10089
+ 512 17
= 10091 9707
imp 10092 89
all 10093
imp 10094 89
= 8939 17
imp 10096 89
all 10097
+ 519 112
+ 8384 127
= 10099 10100
imp 10101 89
all 10102
imp 10103 89
* 8 8348
+ 10105 112
= 10091 10106
spec 10102 8 1504
* 18 8379
+ 10109 127
= 8087 10110
* 5 8348
+ 10112 112
= 1 519
refl 512
law 10115
subst 10114 512 10113 1504 10116
* 17 8379
+ 10118 127
+ 10119 1
= 10120 10110
* 8379 5
= 1 10122
refl 8939
law 10124
subst 10123 8939 17 1504 10125
subst 1241 17 8939 10126 5658
+ 10119 10122
= 10128 1
* 1 4909
* 5 4909
+ 818 112
+ 10131 10132
+ 5 10133
+ 4134 10134
+ 10130 10135
+ 1 10136
= 1 10110
= 10110 1
+ 10131 818
+ 5 10140
+ 4134 10141
+ 10130 10142
+ 1 10143
+ 10144 112
* 5 4916
* 17 4916
+ 10147 5649
+ 17 10148
+ 738 10149
+ 10146 10150
+ 5 10151
+ 10152 127
= 10153 1
+ 10143 112
+ 1 10155
+ 10151 127
+ 5 10157
= 10158 8
= 10157 1
+ 10142 112
+ 10130 10161
+ 10150 127
+ 10146 10163
+ 10146 1
= 10164 10165
= 10163 1
+ 10141 112
+ 4134 10168
+ 10149 127
+ 738 10170
= 10171 4564
= 10170 1
+ 10140 112
+ 5 10174
+ 10148 127
+ 17 10176
= 10177 25
+ 10148 1
+ 5649 1
+ 10147 10180
= 10179 10181
* 112 5041
+ 10183 5
+ 10184 1
+ 10183 8
= 10185 10186
all 10187
spec 23 10131 1504
spec 10188 818 10189
spec 10182 112 10190
refl 10175
law 10192
subst 10178 10174 10133 10191 10193
+ 10149 1
+ 17 10179
= 10195 10196
+ 112 8
= 159 10198
all 10199
spec 23 5 1504
spec 10200 10140 10201
spec 10197 112 10202
subst 10173 10175 10134 10194 10203
refl 10169
law 10205
subst 10172 10168 10134 10204 10206
+ 10150 1
+ 738 10195
= 10208 10209
spec 4636 10141 4637
spec 10210 112 10211
subst 10167 10169 10135 10207 10212
refl 10162
law 10214
subst 10166 10161 10135 10213 10215
+ 10151 1
+ 10146 10208
= 10217 10218
* 17 5041
+ 10220 5
+ 10221 1
+ 10220 8
= 10222 10223
all 10224
spec 23 10130 1504
spec 10225 10142 10226
spec 10219 112 10227
subst 10160 10162 10136 10216 10228
refl 10156
law 10230
subst 10159 10155 10136 10229 10231
+ 10152 1
+ 5 10217
= 10233 10234
spec 23 1 1504
spec 22 10143 10236
spec 10235 112 10237
subst 10154 10156 10137 10232 10238
= 10110 4058
= 10109 1
+ 4909 364
+ 51 10242
* 13 10243
+ 5 17
+ 4916 512
+ 51 10246
* 10245 10247
= 10248 1
+ 10130 4134
+ 1 10250
+ 10251 10141
+ 10146 738
+ 5 10253
+ 10254 10149
= 10255 1
+ 10250 10141
+ 1 10257
+ 10253 10149
+ 5 10259
= 10260 8
+ 10253 1
+ 10146 4564
= 10262 10263
spec 10225 4134 10226
spec 10264 10141 10265
refl 10258
law 10267
subst 10261 10257 10143 10266 10268
+ 10254 1
+ 5 10262
= 10270 10271
spec 22 10250 10236
spec 10272 10141 10273
subst 10256 10258 10144 10269 10274
* 1 10243
* 5 10243
+ 10276 10277
* 5 10247
* 17 10247
+ 10279 10280
= 10281 1
+ 10251 10277
+ 10254 10280
= 10284 10270
= 10280 1
* 5 51
* 5 10242
+ 10287 10288
* 17 51
* 17 10246
+ 10290 10291
= 10292 1
+ 5 10288
+ 17 10291
= 10295 25
+ 4916 1
* 17 10297
+ 10147 70
= 10298 10299
* 112 8
+ 148 238
= 10301 10302
all 10303
spec 74 5 1504
spec 10304 4909 10305
spec 10300 364 10306
refl 10294
law 10308
subst 10296 10288 10140 10307 10309
+ 1 10291
= 10292 10311
spec 53 5 1504
refl 10289
law 10314
subst 10312 10287 5 10313 10315
subst 10293 10294 10141 10310 10316
* 17 216
+ 10290 70
= 10318 10319
spec 10304 51 10305
spec 10320 10242 10321
subst 10286 10289 10141 10317 10322
refl 10283
law 10324
subst 10285 10277 10141 10323 10325
+ 1 10280
= 10281 10327
= 10279 1
* 1 10242
+ 52 10330
* 5 10246
+ 10287 10332
= 10333 1
+ 1 10330
+ 5 10332
= 10336 8
* 5 10297
+ 10146 59
= 10338 10339
spec 74 1 1504
spec 73 4909 10341
spec 10340 364 10342
refl 10335
law 10344
subst 10337 10330 10250 10343 10345
+ 1 10332
= 10333 10347
spec 53 1 1504
refl 10331
law 10350
subst 10348 52 1 10349 10351
subst 10334 10335 10251 10346 10352
* 5 216
+ 10287 59
= 10354 10355
spec 73 51 10341
spec 10356 10242 10357
subst 10329 10331 10251 10353 10358
refl 10278
law 10360
subst 10328 10276 10251 10359 10361
subst 10282 10283 10252 10326 10362
* 10245 1
+ 59 70
= 10364 10365
spec 80 1 1504
spec 79 5 10367
spec 10366 10243 10368
subst 10249 10278 10252 10363 10369
subst 10249 10252 10144 10275 10370
* 13 8348
* 10245 8379
= 10373 10364
= 8379 1
+ 10242 51
+ 10246 51
= 10377 1
+ 51 364
+ 4909 10379
+ 4916 216
+ 51 10297
= 10381 10382
+ 5041 8
+ 5041 1
+ 5 10385
= 10384 10386
all 10387
spec 34 4909 1504
spec 10388 51 10389
spec 10383 364 10390
+ 364 51
+ 4909 10392
+ 512 51
+ 4916 10394
= 10395 10297
spec 4779 51 4780
refl 10393
law 10398
subst 10396 10392 10379 10397 10399
+ 10246 1
+ 4916 3192
= 10401 10402
+ 5041 5
+ 10404 1
= 10405 10384
all 10406
spec 23 4909 1504
spec 10407 364 10408
spec 10403 51 10409
subst 10378 10393 10380 10400 10410
subst 10378 10380 10243 10391 10411
s 10242
= 1 10377
+ 10242 0
s 10415
+ 10246 0
s 10417
= 10418 193
add0 10242
law 10420
refl 10416
law 10422
subst 10419 10415 10242 10421 10423
addS 10242 0
law 10425
subst 10378 10416 10413 10424 10426
refl 10376
law 10428
subst 10414 10376 10413 10427 10429
= 8379 193
= 8378 1
+ 51 127
* 10433 364
* 10379 512
= 10435 1
+ 364 4909
spec 4779 4909 4780
+ 9800 4909
+ 1285 4916
+ 1 4916
= 10440 10441
spec 56 364 1504
refl 10439
law 10444
subst 10442 9800 364 10443 10445
* 10379 1
+ 55 4392
= 10447 10448
* 4561 1
+ 55 59
= 10450 10451
all 10452
spec 80 51 1504
spec 10453 127 10454
spec 10449 364 10455
subst 10436 10439 10437 10446 10456
subst 10436 10437 10242 10438 10457
= 8378 4610
= 563 1
+ 127 51
= 3179 4061
spec 15 127 1504
spec 10462 51 10463
= 1 10392
= 10392 1
+ 127 0
s 10467
+ 364 0
s 10469
= 10470 193
add0 127
law 10472
refl 10468
law 10474
subst 10471 10467 127 10473 10475
addS 127 0
law 10477
subst 10466 10468 561 10476 10478
refl 10461
law 10480
subst 10465 10461 561 10479 10481
subst 10460 10461 10433 10464 10482
refl 8347
law 10484
subst 10459 561 10433 10483 10485
subst 10432 10434 10242 10458 10486
refl 8348
law 10488
subst 10431 8347 10242 10487 10489
subst 10375 10413 10376 10430 10490
subst 10375 10376 10243 10412 10491
refl 10372
law 10493
subst 10374 8348 10243 10492 10494
= 10109 8384
spec 4581 1 4582
refl 10105
law 10498
subst 10496 8 13 10497 10499
subst 10241 10372 10244 10495 10500
subst 10241 10244 10144 10371 10501
refl 10106
law 10503
subst 10240 10105 10144 10502 10504
subst 10139 10145 10137 10239 10505
subst 10138 10106 10137 10506 10504
+ 10134 10251
+ 5649 127
+ 10147 10509
+ 17 10510
+ 10511 10254
= 10512 1
+ 4134 10133
+ 10130 10514
+ 1 10515
+ 5 10516
+ 738 10510
+ 10146 10518
+ 5 10519
+ 17 10520
= 10521 1
+ 5 10515
+ 1 10523
+ 17 10519
+ 5 10525
= 10526 8
= 10525 1
+ 5 10514
+ 10130 10529
+ 17 10518
+ 10146 10531
= 10532 10165
+ 17 4564
= 10534 4631
+ 5 113
= 10198 10536
all 10537
spec 34 5 1504
spec 10538 4134 10539
spec 10535 10133 10540
refl 10530
law 10542
subst 10533 10529 10135 10541 10543
+ 17 10165
+ 10146 25
= 10545 10546
spec 10538 10130 10539
spec 10547 10514 10548
subst 10528 10530 10136 10544 10549
refl 10524
law 10551
subst 10527 10523 10136 10550 10552
spec 10538 1 10539
spec 32 10515 10554
subst 10522 10524 10137 10553 10555
+ 10133 10251
+ 5 10557
+ 10510 10254
+ 17 10559
= 10560 25
= 10559 1
+ 4134 10132
+ 10130 10563
+ 1 10564
+ 10131 10565
+ 738 10509
+ 10146 10567
+ 5 10568
+ 10147 10569
= 10570 1
+ 10131 10564
+ 1 10572
+ 10147 10568
+ 5 10574
= 10575 8
= 10574 1
+ 10131 10563
+ 10130 10578
+ 10147 10567
+ 10146 10580
= 10581 10165
+ 10147 4564
+ 10147 1
+ 738 10584
= 10583 10585
+ 10183 1
+ 5 10587
= 10186 10588
all 10589
spec 34 10131 1504
spec 10590 4134 10591
spec 10586 10132 10592
refl 10579
law 10594
subst 10582 10578 10514 10593 10595
+ 10147 10165
+ 10146 10584
= 10597 10598
spec 10590 10130 10591
spec 10599 10563 10600
subst 10577 10579 10515 10596 10601
refl 10573
law 10603
subst 10576 10572 10515 10602 10604
+ 10147 8
+ 5 10584
= 10606 10607
spec 10590 1 10591
spec 10608 10564 10609
subst 10571 10573 10516 10605 10610
+ 10132 10251
+ 10131 10612
+ 10509 10254
+ 10147 10614
= 10615 10584
= 10614 1
+ 4134 112
+ 10130 10618
+ 1 10619
+ 818 10620
+ 738 127
+ 10146 10622
+ 5 10623
+ 5649 10624
= 10625 1
+ 818 10619
+ 1 10627
+ 5649 10623
+ 5 10629
= 10630 8
= 10629 1
+ 818 10618
+ 10130 10633
+ 5649 10622
+ 10146 10635
= 10636 10165
+ 5649 4564
+ 738 10180
= 10638 10639
+ 5356 8
+ 5356 1
+ 5 10642
= 10641 10643
all 10644
spec 34 818 1504
spec 10645 4134 10646
spec 10640 112 10647
refl 10634
law 10649
subst 10637 10633 10563 10648 10650
+ 5649 10165
+ 10146 10180
= 10652 10653
spec 10645 10130 10646
spec 10654 10618 10655
subst 10632 10634 10564 10651 10656
refl 10628
law 10658
subst 10631 10627 10564 10657 10659
+ 5649 8
+ 5 10180
= 10661 10662
spec 10645 1 10646
spec 10663 10619 10664
subst 10626 10628 10565 10660 10665
+ 112 10251
+ 818 10667
+ 127 10254
+ 5649 10669
= 10670 10180
= 10669 1
+ 112 10250
+ 1 10673
+ 127 10253
+ 5 10675
= 10676 8
= 10675 1
+ 112 4134
+ 10130 10679
+ 127 738
+ 10146 10681
= 10682 10165
= 128 4058
spec 15 112 1504
spec 10684 4134 10685
refl 10680
law 10687
subst 10683 10679 10618 10686 10688
+ 127 10165
+ 10146 128
= 10690 10691
+ 364 8
+ 5 3179
= 10693 10694
all 10695
spec 34 112 1504
spec 10696 10130 10697
spec 10692 4134 10698
subst 10678 10680 10619 10689 10699
refl 10674
law 10701
subst 10677 10673 10619 10700 10702
+ 127 8
+ 5 128
= 10704 10705
spec 10696 1 10697
spec 10706 10250 10707
subst 10672 10674 10620 10703 10708
refl 10668
law 10710
subst 10671 10667 10620 10709 10711
+ 10509 1
+ 5649 128
= 10713 10714
+ 5356 5
+ 10716 1
= 10717 10641
all 10718
spec 23 818 1504
spec 10719 112 10720
spec 10715 10251 10721
subst 10617 10668 10621 10712 10722
subst 10617 10621 10565 10666 10723
refl 10613
law 10725
subst 10616 10612 10565 10724 10726
+ 10510 1
+ 10147 10713
= 10728 10729
spec 10188 10132 10189
spec 10730 10251 10731
subst 10562 10613 10566 10727 10732
subst 10562 10566 10516 10611 10733
refl 10558
law 10735
subst 10561 10557 10516 10734 10736
+ 10511 1
+ 17 10728
= 10738 10739
spec 10200 10133 10201
spec 10740 10251 10741
subst 10513 10558 10517 10737 10742
subst 10513 10517 10137 10556 10743
+ 10134 8939
+ 10511 10122
= 10746 10738
= 10122 1
* 10243 1
* 10247 5
= 10750 1
* 10242 1
+ 55 10752
* 10246 5
+ 719 10754
= 10755 1
+ 1 10752
+ 5 10754
= 10758 8
= 10754 1
* 4909 1
+ 10761 4392
* 4916 5
+ 10763 3516
= 10764 1
+ 10130 4392
+ 10146 3516
= 10767 10165
refl 10766
law 10769
subst 10768 4392 4134 4613 10770
= 10764 4793
= 10763 1
* 127 4134
* 364 738
= 10775 1
* 4219 364
* 818 1
* 5 4392
= 10778 10779
spec 86 1 1504
spec 85 127 10781
spec 10780 364 10782
* 3690 364
* 1780 512
= 10785 4610
spec 5022 1 5023
refl 10784
law 10788
subst 10786 3690 4219 10787 10789
= 1 10785
* 1780 1
* 364 59
= 10792 10793
spec 5086 1 5087
spec 10794 364 10795
subst 10791 10784 10774 10796 10789
subst 10776 10784 10777 10790 10797
subst 10776 10777 10130 10783 10798
* 127 4392
* 364 3516
= 10801 4392
refl 10800
law 10803
subst 10802 4392 4134 4613 10804
spec 5101 1 5102
subst 10773 10800 10774 10805 10806
subst 10773 10774 10130 10799 10807
refl 10762
law 10809
subst 10772 10761 10130 10808 10810
subst 10765 10766 10250 10771 10811
* 10246 1
+ 5099 4609
= 10813 10814
* 10404 1
* 5041 1
+ 10817 59
= 10816 10818
all 10819
spec 80 4909 1504
spec 10820 364 10821
spec 10815 1 10822
subst 10760 10762 10250 10812 10823
refl 10757
law 10825
subst 10759 10752 10250 10824 10826
+ 1 10754
= 10755 10828
spec 56 1 1504
refl 10753
law 10831
subst 10829 55 1 10830 10832
subst 10756 10757 10251 10827 10833
* 10247 1
+ 55 10813
= 10835 10836
spec 10453 10242 10454
spec 10837 1 10838
subst 10751 10753 10251 10834 10839
= 10122 64
subst 10841 8348 10243 10492 10125
subst 10748 10749 10251 10840 10842
refl 10745
law 10844
subst 10747 8939 10251 10843 10845
+ 1 10122
= 10128 10847
= 10119 1
= 10119 4058
= 10118 1
= 10118 70
refl 10112
law 10853
subst 10852 8348 10243 10492 10854
subst 10851 10277 10141 10323 10855
refl 10113
law 10857
subst 10850 10112 10141 10856 10858
subst 10849 10168 10134 10204 10859
+ 10113 8939
refl 10861
law 10862
subst 10848 10113 10134 10860 10863
subst 10129 10745 10508 10846 10864
subst 10129 10508 10137 10744 10865
subst 10129 10137 10106 10507 10866
subst 10121 8939 17 10127 10867
subst 10111 10113 512 10117 10868
mp 10107 10108 10869
intro 10870
mp 10104 1504 10871
intro 10872
gen 10873
mp 10098 1504 10874
intro 10875
dne 10876
mp 10095 1504 10877
intro 10878
gen 10879
mp 465 10090 10880
intro 10881
dne 10882
mp 479 10084 10883
intro 10884
intro 10885
intro 10886
gen 10887
gen 10888
gen 10889
gen 10890
gen 10891
mp 489 10077 10892
intro 10893
* 666 1203
+ 112 10895
= 10896 1
* 1 1122
* 17 112
* 1 10899
* 112 112
* 17 10901
* 1 10902
+ 17 10899
+ 5 10904
+ 10903 10905
+ 10900 10906
+ 10898 10907
+ 64 10908
* 5 1203
+ 10910 112
* 10911 561
+ 10912 17
= 1 10913
= 10913 1
+ 10903 10904
+ 10900 10916
+ 10898 10917
+ 64 10918
+ 10919 5
* 5 17
* 5 4942
* 112 127
* 5 10923
* 127 127
* 112 10925
* 5 10926
+ 112 10923
+ 10927 10928
+ 10924 10929
+ 10922 10930
+ 10921 10931
+ 10932 17
= 10933 1
+ 10918 5
+ 64 10935
+ 10931 17
+ 10921 10937
+ 10921 1
= 10938 10939
= 10937 1
+ 10917 5
+ 10898 10942
+ 10930 17
+ 10922 10944
+ 10922 1
= 10945 10946
= 10944 1
+ 10916 5
+ 10900 10949
+ 10929 17
+ 10924 10951
+ 10924 1
= 10952 10953
= 10951 1
+ 10904 5
+ 10903 10956
+ 10928 17
+ 10927 10958
+ 10927 1
= 10959 10960
= 10958 1
+ 5 10899
+ 17 10963
+ 112 25
+ 17 113
= 10965 10966
all 10706
spec 34 17 1504
spec 10968 5 10969
spec 10967 10899 10970
+ 10899 5
+ 17 10972
+ 10923 17
+ 112 10974
= 10975 113
+ 10923 1
+ 1 10923
= 10977 10978
spec 15 10899 1504
spec 10979 5 10980
refl 10973
law 10982
subst 10976 10972 10963 10981 10983
+ 10928 1
+ 112 10977
= 10985 10986
+ 7894 1
= 10988 10704
all 10989
spec 23 17 1504
spec 10990 10899 10991
spec 10987 5 10992
subst 10962 10973 10964 10984 10993
subst 10962 10964 10905 10971 10994
refl 10957
law 10996
subst 10961 10956 10905 10995 10997
+ 10929 1
+ 10927 10985
= 10999 11000
* 364 364
* 127 11002
* 17 11003
+ 11004 5
+ 11005 1
+ 11004 8
= 11006 11007
all 11008
spec 23 10903 1504
spec 11009 10904 11010
spec 11001 5 11011
subst 10955 10957 10906 10998 11012
refl 10950
law 11014
subst 10954 10949 10906 11013 11015
+ 10930 1
+ 10924 10999
= 11017 11018
+ 4921 1
+ 4910 8
= 11020 11021
all 11022
spec 23 10900 1504
spec 11023 10916 11024
spec 11019 5 11025
subst 10948 10950 10907 11016 11026
refl 10943
law 11028
subst 10947 10942 10907 11027 11029
+ 10931 1
+ 10922 11017
= 11031 11032
* 17 930
+ 11034 5
+ 11035 1
+ 11034 8
= 11036 11037
all 11038
spec 23 10898 1504
spec 11039 10917 11040
spec 11033 5 11041
subst 10941 10943 10908 11030 11042
refl 10936
law 11044
subst 10940 10935 10908 11043 11045
+ 10932 1
+ 10921 11031
= 11047 11048
+ 10972 1
+ 10899 8
= 11050 11051
all 11052
spec 23 64 1504
spec 11053 10918 11054
spec 11049 5 11055
subst 10934 10936 10909 11046 11056
= 10913 42
= 10912 1
+ 10900 17
+ 64 11060
+ 51 112
* 11061 11062
+ 10924 112
+ 10921 11064
* 11065 10433
= 11066 1
+ 64 10898
+ 11068 10917
+ 10921 10922
+ 11070 1
+ 10921 10946
= 11071 11072
spec 11053 10898 11054
spec 11073 10917 11074
* 64 11062
* 11060 11062
+ 11076 11077
* 10921 10433
* 11064 10433
+ 11079 11080
= 11081 1
+ 11068 11077
+ 11070 11080
= 11084 11071
= 11080 1
+ 10900 10903
+ 11087 10904
+ 10924 10927
+ 11089 1
+ 10924 10960
= 11090 11091
spec 11023 10903 11024
spec 11092 10904 11093
* 10900 11062
* 17 11062
+ 11095 11096
* 10924 10433
* 112 10433
+ 11098 11099
= 11100 1
+ 11087 11096
+ 11089 11099
= 11103 11090
= 11099 1
+ 10290 10899
* 112 51
+ 11107 10923
= 11108 10978
spec 53 17 1504
refl 11106
law 11111
subst 11109 10290 17 11110 11112
* 112 216
+ 11107 238
= 11114 11115
* 127 8
+ 1208 3690
= 11117 11118
all 11119
spec 74 17 1504
spec 11120 51 11121
spec 11116 112 11122
subst 11105 11106 10904 11113 11123
refl 11102
law 11125
subst 11104 11096 10904 11124 11126
+ 1 11099
= 11100 11128
= 11098 1
* 10900 51
* 10900 112
+ 11131 11132
* 10924 51
* 10924 127
+ 11134 11135
= 11136 1
+ 10900 11132
+ 10924 11135
= 11139 10953
= 11135 1
* 10899 112
* 1 11142
* 10923 127
* 5 11144
= 11145 59
* 10923 1
* 112 3690
= 11147 11148
spec 4973 112 4974
spec 11149 112 11150
refl 11143
law 11152
subst 11146 11142 10902 11151 11153
* 10924 1
* 5 11147
= 11155 11156
spec 85 10899 10781
spec 11157 112 11158
subst 11141 11143 10903 11154 11159
refl 11138
law 11161
subst 11140 11132 10903 11160 11162
+ 1 11135
= 11136 11164
spec 53 10900 1504
refl 11133
law 11167
subst 11165 11131 10900 11166 11168
subst 11137 11138 11087 11163 11169
* 10924 216
+ 11134 11155
= 11171 11172
* 4910 8
* 4910 5
* 4910 1
+ 11175 11176
= 11174 11177
all 11178
spec 74 10900 1504
spec 11179 51 11180
spec 11173 112 11181
subst 11130 11133 11087 11170 11182
refl 11097
law 11184
subst 11129 11095 11087 11183 11185
subst 11101 11102 11088 11127 11186
* 11064 1
+ 11155 238
= 11188 11189
* 4921 1
+ 11176 59
= 11191 11192
all 11193
spec 80 10900 1504
spec 11194 17 11195
spec 11190 11062 11196
subst 11086 11097 11088 11187 11197
subst 11086 11088 10917 11094 11198
refl 11083
law 11200
subst 11085 11077 10917 11199 11201
+ 1 11080
= 11081 11203
= 11079 1
* 64 51
* 64 112
+ 11206 11207
* 10921 51
* 10921 127
+ 11209 11210
= 11211 1
+ 64 11207
+ 10921 11210
= 11214 10939
* 10921 1
* 5 70
= 11216 11217
spec 85 5 10781
spec 11218 112 11219
refl 11213
law 11221
subst 11215 11207 10898 11220 11222
+ 1 11210
= 11211 11224
spec 53 64 1504
refl 11208
law 11227
subst 11225 11206 64 11226 11228
subst 11212 11213 11068 11223 11229
* 10921 216
+ 11209 11216
= 11231 11232
* 10899 8
* 10899 5
* 10899 1
+ 11235 11236
= 11234 11237
all 11238
spec 74 64 1504
spec 11239 51 11240
spec 11233 112 11241
subst 11205 11208 11068 11230 11242
refl 11078
law 11244
subst 11204 11076 11068 11243 11245
subst 11082 11083 11069 11202 11246
* 11065 1
+ 11216 11188
= 11248 11249
* 10972 1
+ 11236 59
= 11251 11252
all 11253
spec 80 64 1504
spec 11254 11060 11255
spec 11250 11062 11256
subst 11067 11078 11069 11247 11257
subst 11067 11069 10919 11075 11258
* 11061 283
* 11065 561
= 11261 11248
= 561 1
+ 112 51
spec 10684 51 10685
= 1 10461
= 10461 1
+ 112 0
s 11268
= 10468 193
add0 112
law 11271
refl 11269
law 11273
subst 11270 11268 112 11272 11274
addS 112 0
law 11276
subst 11267 11269 283 11275 11277
refl 11264
law 11279
subst 11266 11264 283 11278 11280
subst 11263 11264 11062 11265 11281
refl 11260
law 11283
subst 11262 283 11062 11282 11284
* 1 561
= 10912 11286
= 10911 1
+ 64 10900
+ 11289 17
+ 10921 10924
+ 11291 1
+ 10921 10953
= 11292 11293
spec 11053 10900 11054
spec 11294 17 11295
= 10911 8087
= 10910 1
* 1 10963
* 5 25
+ 10921 59
= 11300 11301
spec 73 5 10341
spec 11302 10899 11303
= 10910 59
= 1203 1
= 1203 42
= 3690 4219
spec 66 112 1504
spec 11308 17 11309
refl 445
law 11311
subst 11307 348 10899 11310 11312
subst 11306 10972 10963 10981 11313
refl 448
law 11315
subst 11305 445 10963 11314 11316
subst 11298 11299 11289 11304 11317
refl 449
law 11319
subst 11297 448 11289 11318 11320
subst 11288 11290 11061 11296 11321
refl 450
law 11323
subst 11287 449 11061 11322 11324
subst 11059 11260 11063 11285 11325
subst 11059 11063 10919 11259 11326
refl 451
law 11328
subst 11058 450 10919 11327 11329
subst 10915 10920 10909 11057 11330
subst 10914 451 10909 11331 11329
+ 10903 10963
+ 10900 11333
+ 10898 11334
+ 64 11335
+ 17 11336
+ 17 10923
+ 10927 11338
+ 10924 11339
+ 10922 11340
+ 10921 11341
+ 112 11342
= 11343 1
+ 17 11335
+ 64 11345
+ 112 11341
+ 10921 11347
= 11348 10939
= 11347 1
+ 17 11334
+ 10898 11351
+ 112 11340
+ 10922 11353
= 11354 10946
= 11353 1
+ 17 11333
+ 10900 11357
+ 112 11339
+ 10924 11359
= 11360 10953
= 11359 1
+ 10903 10964
+ 112 11338
+ 10927 11364
= 11365 10960
refl 11363
law 11367
subst 11366 10964 10905 10971 11368
+ 112 10960
+ 10927 113
= 11370 11371
spec 10968 10903 10969
spec 11372 10963 11373
subst 11362 11363 10906 11369 11374
refl 11358
law 11376
subst 11361 11357 10906 11375 11377
+ 112 10953
+ 10924 113
= 11379 11380
spec 10968 10900 10969
spec 11381 11333 11382
subst 11356 11358 10907 11378 11383
refl 11352
law 11385
subst 11355 11351 10907 11384 11386
+ 112 10946
+ 10922 113
= 11388 11389
spec 10968 10898 10969
spec 11390 11334 11391
subst 11350 11352 10908 11387 11392
refl 11346
law 11394
subst 11349 11345 10908 11393 11395
+ 112 10939
+ 10921 113
= 11397 11398
spec 10968 64 10969
spec 11399 11335 11400
subst 11344 11346 10909 11396 11401
= 10896 113
= 10895 1
+ 1 1044
+ 51 11405
* 11406 10963
+ 5 2517
+ 51 11408
* 11409 11338
= 11410 1
+ 10898 11087
+ 64 11412
+ 10963 11413
+ 10922 11089
+ 10921 11415
+ 11338 11416
= 11417 1
+ 10903 10899
+ 10900 11419
+ 10898 11420
+ 64 11421
+ 5 11422
+ 10927 10923
+ 10924 11424
+ 10922 11425
+ 10921 11426
+ 17 11427
= 11428 1
+ 5 11421
+ 64 11430
+ 17 11426
+ 10921 11432
= 11433 10939
= 11432 1
+ 5 11420
+ 10898 11436
+ 17 11425
+ 10922 11438
= 11439 10946
= 11438 1
+ 5 11419
+ 10900 11442
+ 17 11424
+ 10924 11444
= 11445 10953
+ 17 10960
+ 10927 25
= 11447 11448
spec 10538 10903 10539
spec 11449 10899 11450
refl 11443
law 11452
subst 11446 11442 11333 11451 11453
+ 17 10953
+ 10924 25
= 11455 11456
spec 10538 10900 10539
spec 11457 11419 11458
subst 11441 11443 11334 11454 11459
refl 11437
law 11461
subst 11440 11436 11334 11460 11462
+ 17 10946
+ 10922 25
= 11464 11465
spec 10538 10898 10539
spec 11466 11420 11467
subst 11435 11437 11335 11463 11468
refl 11431
law 11470
subst 11434 11430 11335 11469 11471
+ 17 10939
+ 10921 25
= 11473 11474
spec 10538 64 10539
spec 11475 11421 11476
subst 11429 11431 11336 11472 11477
+ 10899 11413
+ 5 11479
+ 10923 11416
+ 17 11481
= 11482 25
= 11481 1
+ 10899 11412
+ 64 11485
+ 10923 11415
+ 10921 11487
= 11488 10939
= 11487 1
+ 10899 11087
+ 10898 11491
+ 10923 11089
+ 10922 11493
= 11494 10946
= 11493 1
+ 10899 10903
+ 10900 11497
+ 10923 10927
+ 10924 11499
= 11500 10953
spec 10979 10903 10980
refl 11498
law 11503
subst 11501 11497 11419 11502 11504
+ 10923 10953
+ 10924 10977
= 11506 11507
+ 4909 8
+ 4909 1
+ 5 11510
= 11509 11511
all 11512
spec 34 10899 1504
spec 11513 10900 11514
spec 11508 10903 11515
subst 11496 11498 11420 11505 11516
refl 11492
law 11518
subst 11495 11491 11420 11517 11519
+ 10923 10946
+ 10922 10977
= 11521 11522
spec 11513 10898 11514
spec 11523 11087 11524
subst 11490 11492 11421 11520 11525
refl 11486
law 11527
subst 11489 11485 11421 11526 11528
+ 10923 10939
+ 10921 10977
= 11530 11531
spec 11513 64 11514
spec 11532 11412 11533
subst 11484 11486 11422 11529 11534
refl 11480
law 11536
subst 11483 11479 11422 11535 11537
+ 11338 1
+ 17 10977
= 11539 11540
spec 10200 10899 10201
spec 11541 11413 11542
subst 11418 11480 11423 11538 11543
subst 11418 11423 11336 11478 11544
* 51 10963
* 11405 10963
+ 11546 11547
* 51 11338
* 11408 11338
+ 11549 11550
= 11551 1
+ 10963 11547
+ 11338 11550
= 11554 11539
= 11550 1
+ 10898 10903
+ 11289 11557
+ 10922 10927
+ 11291 11559
= 11560 1
+ 10900 11557
+ 64 11562
+ 10924 11559
+ 10921 11564
= 11565 10939
+ 10924 10946
+ 10922 10953
= 11567 11568
+ 4910 1
+ 5 11570
= 11021 11571
all 11572
spec 34 10900 1504
spec 11573 10898 11574
spec 11569 10903 11575
refl 11563
law 11577
subst 11566 11562 11412 11576 11578
spec 11294 11557 11295
subst 11561 11563 11413 11579 11580
* 1044 10963
+ 11299 11582
* 5 11338
* 2517 11338
+ 11584 11585
= 11586 1
+ 11289 11582
+ 11291 11585
= 11589 11292
= 11585 1
* 1044 5
* 1044 10899
+ 11592 11593
* 2517 17
* 2517 10923
+ 11595 11596
= 11597 1
+ 10898 11593
+ 10922 11596
= 11600 10946
= 11596 1
* 112 10899
* 1 11603
* 127 10923
* 5 11605
= 11606 59
= 11605 1
* 348 112
* 1162 127
= 11610 4219
refl 11609
law 11612
subst 11611 348 10899 11310 11613
= 1 11610
* 1162 1
* 127 238
= 11616 11617
all 10794
spec 86 112 1504
spec 11619 17 11620
spec 11618 112 11621
subst 11615 11609 11603 11622 11613
subst 11608 11609 11142 11614 11623
subst 11608 11142 10902 11151 11624
refl 11604
law 11626
subst 11607 11603 10902 11625 11627
* 2517 1
* 5 3690
= 11629 11630
spec 85 112 10781
spec 11631 10899 11632
subst 11602 11604 10903 11628 11633
refl 11599
law 11635
subst 11601 11593 10903 11634 11636
+ 1 11596
= 11597 11638
= 11595 1
* 1 148
* 5 146
= 11642 59
spec 11308 5 11309
refl 11641
law 11645
subst 11643 148 1122 11644 11646
spec 11631 5 11632
subst 11640 11641 10898 11647 11648
refl 11594
law 11650
subst 11639 11592 10898 11649 11651
subst 11598 11599 11557 11637 11652
* 2517 25
+ 11595 11629
= 11654 11655
* 4964 8
* 4964 5
* 4964 1
+ 11658 11659
= 11657 11660
all 11661
spec 74 1044 1504
spec 11662 5 11663
spec 11656 10899 11664
subst 11591 11594 11557 11653 11665
refl 11588
law 11667
subst 11590 11582 11557 11666 11668
+ 1 11585
= 11586 11670
refl 11583
law 11672
subst 11671 11299 11289 11304 11673
subst 11587 11588 11558 11669 11674
* 11408 1
+ 59 11629
= 11676 11677
spec 79 1044 10367
spec 11678 10963 11679
subst 11556 11583 11558 11675 11680
subst 11556 11558 11413 11581 11681
refl 11553
law 11683
subst 11555 11547 11413 11682 11684
+ 1 11550
= 11551 11686
= 11549 1
* 51 10899
+ 719 11689
* 51 10923
+ 2294 11691
= 11692 1
+ 5 11689
+ 17 11691
= 11695 25
spec 56 10899 1504
refl 11694
law 11698
subst 11696 11689 10899 11697 11699
+ 1 11691
= 11692 11701
spec 56 5 1504
refl 11690
law 11704
subst 11702 719 5 11703 11705
subst 11693 11694 10963 11700 11706
* 51 25
+ 2294 55
= 11708 11709
* 51 8
+ 719 55
= 11711 11712
all 11713
spec 74 51 1504
spec 11714 5 11715
spec 11710 10899 11716
subst 11688 11690 10963 11707 11717
refl 11548
law 11719
subst 11687 11546 10963 11718 11720
subst 11552 11553 11414 11685 11721
* 11409 1
+ 55 11676
= 11723 11724
spec 10453 11405 10454
spec 11725 10963 11726
subst 11411 11548 11414 11722 11727
subst 11411 11414 11336 11545 11728
* 11406 445
* 11409 1203
= 11731 11723
refl 11730
law 11733
subst 11732 445 10963 11314 11734
* 1 1203
= 10895 11736
= 666 1
+ 11405 51
+ 11408 51
= 11740 1
+ 51 1044
+ 1 11742
+ 5 216
+ 51 8
= 11744 11745
spec 34 1 1504
spec 33 51 11747
spec 11746 1044 11748
+ 1044 51
+ 1 11750
+ 2517 51
+ 5 11752
= 11753 8
+ 1 2517
= 2518 11755
spec 15 1044 1504
spec 11756 51 11757
refl 11751
law 11759
subst 11754 11750 11742 11758 11760
+ 11408 1
+ 5 2518
= 11762 11763
spec 22 1044 10236
spec 11764 51 11765
subst 11741 11751 11743 11761 11766
subst 11741 11743 11406 11749 11767
s 11405
= 1 11740
+ 11405 0
s 11771
+ 11408 0
s 11773
= 11774 193
add0 11405
law 11776
refl 11772
law 11778
subst 11775 11771 11405 11777 11779
addS 11405 0
law 11781
subst 11741 11772 11769 11780 11782
refl 11739
law 11784
subst 11770 11739 11769 11783 11785
= 666 193
= 568 1
* 11062 1
* 10433 5
= 11790 1
+ 55 238
+ 719 1208
= 11793 1
+ 1 238
+ 5 1208
= 11796 8
spec 11308 1 11309
refl 11795
law 11799
subst 11797 238 1044 11798 11800
+ 1 1208
= 11793 11802
refl 11792
law 11804
subst 11803 55 1 10830 11805
subst 11794 11795 11405 11801 11806
* 10433 1
+ 55 3690
= 11808 11809
spec 10453 112 10454
spec 11810 1 11811
subst 11791 11792 11405 11807 11812
= 568 64
refl 288
law 11815
subst 11814 283 11062 11282 11816
subst 11788 11789 11405 11813 11817
refl 444
law 11819
subst 11787 288 11405 11818 11820
subst 11738 11769 11739 11786 11821
subst 11738 11739 11406 11768 11822
refl 446
law 11824
subst 11737 444 11406 11823 11825
subst 11404 11730 11407 11735 11826
subst 11404 11407 11336 11729 11827
refl 447
law 11829
subst 11403 446 11336 11828 11830
subst 10897 11337 10909 11402 11831
subst 10897 10909 451 11332 11832
gen 11833
gen 11834
gen 11835
gen 11836
mp 456 10894 11837
intro 11838
imp 423 9679
all 11840
imp 11841 89
all 11842
imp 11843 89
imp 204 11844
all 11845
spec 11845 1 1504
spec 92 1 1504
mp 92 11847 11848
intro 11849
imp 287 9679
all 11851
imp 11852 89
all 11853
imp 11854 89
imp 379 11855
imp 11845 11856
all 11857
= 7 0
imp 11859 89
all 11860
imp 11861 89
imp 11862 434
all 11863
imp 11864 89
all 11865
imp 11866 89
imp 97 11867
ind 11845
s 3951
* 11870 1
* 303 0
s 11872
= 11871 11873
imp 11874 89
all 11875
imp 11876 89
imp 11862 11877
all 11878
spec 11865 0 1504
spec 181 1 1504
imp 97 186
imp 737 11882
= 665 17
imp 11884 89
all 11885
imp 11886 89
imp 108 4105
imp 11887 11888
all 11889
spec 125 193 1504
spec 11890 0 11891
spec 11883 1 11892
mp 11862 11893 1504
mp 97 11894 7627
mp 180 11881 11895
intro 11896
dne 11897
intro 11898
gen 11899
mp 11879 11880 11900
intro 11901
intro 11902
mp 11868 11869 11903
spec 8898 5 8899
mp 102 11905 8901
mp 379 11906 1504
mp 204 1504 11907
= 7 561
imp 11909 89
all 11910
imp 11911 89
* 8379 17
s 11913
= 9689 11914
imp 11915 89
all 11916
imp 11917 89
imp 11912 11918
all 11919
imp 11920 89
all 11921
imp 11922 89
* 384 5
= 11924 9888
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
= 113 112
imp 11931 89
all 11932
imp 11933 89
* 514 5
= 11935 9899
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 800 11942
imp 9836 11943
imp 8377 11944
imp 1761 11945
imp 3942 8427
imp 229 11947
all 11948
* 685 5
s 9924
= 11950 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 379 11958
imp 8508 11959
imp 11949 11960
imp 8423 11961
all 11962
= 216 519
imp 11964 89
all 11965
imp 11966 89
= 59 690
imp 11968 89
all 11969
imp 11970 89
imp 363 11971
imp 229 11972
all 11973
* 851 5
* 7324 1
s 11976
= 11975 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 379 11984
imp 375 11985
imp 11974 11986
imp 11967 11987
all 11988
all 11989
spec 400 112 1504
spec 11990 17 11991
spec 11963 17 11992
spec 11946 5 11993
mp 359 11994 1504
mp 371 11995 1504
spec 92 17 1504
mp 11934 11996 11997
mp 873 11998 1504
= 7 563
imp 12000 89
all 12001
imp 12002 89
* 10017 17
s 12004
= 10045 12005
imp 12006 89
all 12007
imp 12008 89
imp 12003 12009
all 12010
imp 12011 89
all 12012
imp 12013 89
= 7 922
imp 12015 89
all 12016
imp 12017 89
* 8648 1
* 8679 17
s 12020
= 12019 12021
imp 12022 89
all 12023
imp 12024 89
imp 12018 12025
all 12026
imp 12027 89
all 12028
imp 12029 89
* 127 12005
+ 12031 17
* 10017 12032
s 12033
= 10045 12034
imp 12035 89
all 12036
imp 12037 89
imp 12003 12038
all 12039
* 17 9888
+ 12041 1
spec 12028 12042 1504
* 851 1
= 12044 5
imp 12045 89
all 12046
imp 12047 89
s 10122
* 9738 12049
* 112 12049
+ 12051 5
* 8379 12052
s 12053
= 1 12034
* 10017 1
s 12056
* 127 12057
+ 12058 1
* 10017 12059
s 12060
* 10019 12057
= 12061 12062
* 8679 1
s 12064
* 5 12065
+ 12066 1
* 8679 12067
s 12068
* 8679 5
s 12070
* 12071 12065
= 12069 12072
all 12073
spec 411 8379 1504
spec 12074 112 12075
spec 12063 5 12076
refl 12054
law 12078
subst 12055 12054 12050 12077 12079
imp 1683 89
* 10019 12005
= 10045 12082
imp 12083 89
all 12084
imp 12085 89
* 8679 364
s 12087
= 12044 12088
imp 12089 89
all 12090
imp 12091 89
* 12088 5
= 12044 12093
imp 12094 89
all 12095
imp 12096 89
imp 12092 12097
= 9969 17
imp 12099 89
all 12100
imp 12101 89
= 9969 69
imp 12103 89
all 12104
imp 12105 89
imp 12102 12106
all 12107
* 193 512
s 12109
spec 249 12110 1504
spec 12108 9738 12111
spec 12098 12049 12112
= 12019 12088
imp 12114 89
all 12115
imp 12116 89
imp 1765 12117
spec 12118 1 1504
spec 209 127 9629
spec 252 1 1504
spec 251 127 12121
mp 12003 12122 1504
mp 7834 12120 12123
mp 12081 12124 1504
mp 1135 12119 12125
mp 10049 12113 12126
mp 12086 1504 12127
intro 12128
* 8679 112
s 12130
* 12088 12131
= 12019 12132
imp 12133 89
all 12134
imp 12135 89
subst 1467 1 127 1504 2218
* 922 690
s 12138
* 12139 1
= 12140 5
imp 12141 89
all 12142
imp 12143 89
* 12049 9738
= 1 12082
* 10019 1
* 1 10019
= 12147 12148
spec 66 9738 1504
spec 12149 12049 12150
refl 12050
law 12152
subst 12146 12050 12145 12151 12153
* 7294 1
= 12155 12005
imp 12156 89
all 12157
imp 12158 89
= 12140 12131
imp 12160 89
all 12161
imp 12162 89
* 12131 5
= 12140 12164
imp 12165 89
all 12166
imp 12167 89
imp 12163 12168
* 1086 856
s 12170
* 12171 1
= 12172 17
imp 12173 89
all 12174
imp 12175 89
= 12172 69
imp 12177 89
all 12178
imp 12179 89
imp 12176 12180
all 12181
spec 249 7265 1504
spec 12182 12049 12183
spec 12169 9738 12184
* 7265 17
= 12186 12049
spec 12157 17 1504
mp 12187 12188 1504
intro 12189
mp 12159 12185 12190
subst 12144 12145 12050 12154 12191
subst 12136 127 1 12137 12192
mp 12086 1504 12193
intro 12194
mp 12081 12129 12195
intro 12196
dne 12197
subst 12048 12050 12054 12080 12198
intro 12199
gen 12200
mp 12040 12043 12201
intro 12202
mp 12030 1504 12203
intro 12204
gen 12205
mp 11927 1504 12206
intro 12207
dne 12208
mp 12014 1504 12209
intro 12210
gen 12211
mp 11930 11999 12212
intro 12213
dne 12214
mp 11923 1504 12215
intro 12216
gen 12217
mp 11843 11908 12218
intro 12219
dne 12220
intro 12221
intro 12222
gen 12223
mp 11858 11904 12224
mp 11846 11850 12225
intro 12226
intro 12227
gen 12228
gen 12229
mp 443 11839 12230
intro 12231
s 148
* 17 12233
+ 12234 5
* 112 12235
s 12236
= 12237 1
* 17 17
* 5 12239
* 1 12240
+ 6256 10921
+ 12241 12242
+ 51 12243
s 348
* 12245 12233
= 1 12246
= 12246 1
+ 51 10921
+ 51 6256
* 12249 12250
+ 51 10899
+ 51 1122
* 12252 12253
= 12254 1
+ 12241 10921
+ 12250 12256
* 5 10902
+ 12258 10899
+ 12253 12259
= 12260 1
+ 6256 12256
+ 51 12262
+ 1122 12259
+ 51 12264
= 12265 216
+ 12258 1
+ 1122 12267
+ 1122 1
+ 12258 12269
= 12268 12270
+ 4942 8
+ 5 5016
= 12272 12273
all 12274
spec 34 6256 1504
spec 12275 12241 12276
spec 12271 10921 12277
refl 12263
law 12279
subst 12266 12262 12243 12278 12280
+ 12253 1
+ 51 12269
= 12282 12283
+ 4561 1
= 12285 11745
all 12286
spec 23 51 1504
spec 12287 6256 12288
spec 12284 12256 12289
subst 12261 12263 12244 12281 12290
* 51 12250
* 10921 12250
+ 12292 12293
* 51 12253
* 10899 12253
+ 12295 12296
= 12297 1
+ 12250 12293
+ 12253 12296
= 12300 12282
= 12296 1
+ 10921 12241
+ 10899 1
+ 1 10899
= 12304 12305
spec 15 10921 1504
spec 12306 12241 12307
* 10921 6256
+ 11209 12309
* 10899 51
* 10899 1122
+ 12311 12312
= 12313 1
+ 10921 12309
+ 10899 12312
= 12316 12304
= 12312 1
* 1 12239
* 5 12319
* 5 10901
* 17 12321
= 12322 1
* 64 12239
spec 11218 12239 11219
* 59 12239
* 69 10901
* 1 10901
= 12327 12328
= 70 6256
spec 66 5 1504
spec 12330 1 12331
refl 12326
law 12333
subst 12329 59 64 12332 12334
= 1 12327
* 148 1
* 112 59
= 12337 12338
all 12339
spec 86 5 1504
spec 12340 1 12341
spec 84 12239 12342
subst 12336 12326 12320 12343 12334
subst 12323 12326 12324 12335 12344
subst 12323 12324 12241 12325 12345
* 17 6256
* 5 12347
* 112 1122
* 17 12349
= 12350 70
= 12349 1
* 6256 17
* 1122 1
* 5 238
= 12354 12355
spec 85 17 10781
spec 12356 17 12357
* 70 17
* 148 112
= 12360 1044
= 238 1044
spec 66 17 1504
spec 12362 1 12363
refl 12359
law 12365
subst 12361 70 6256 12364 12366
= 1 12360
spec 4973 1 4974
spec 12339 17 12369
subst 12368 12359 12347 12370 12366
subst 12352 12359 12353 12367 12371
subst 12352 12353 12319 12358 12372
refl 12348
law 12374
subst 12351 12347 12319 12373 12375
* 17 238
= 11236 12377
spec 12340 17 12341
spec 12378 6256 12379
subst 12318 12348 12320 12376 12380
subst 12318 12320 12241 12346 12381
refl 12315
law 12383
subst 12317 12309 12241 12382 12384
+ 1 12312
= 12313 12386
spec 53 10921 1504
refl 12310
law 12389
subst 12387 11209 10921 12388 12390
subst 12314 12315 12303 12385 12391
* 10899 216
+ 12311 11236
= 12393 12394
* 10923 8
* 10923 5
+ 12397 11147
= 12396 12398
all 12399
spec 74 10921 1504
spec 12400 51 12401
spec 12395 6256 12402
subst 12302 12310 12303 12392 12403
subst 12302 12303 12256 12308 12404
refl 12299
law 12406
subst 12301 12293 12256 12405 12407
+ 1 12296
= 12297 12409
= 12295 1
* 51 6256
+ 7449 12412
* 51 1122
+ 7449 12414
= 12415 1
+ 51 12412
+ 51 12414
= 12418 216
spec 56 6256 1504
refl 12417
law 12421
subst 12419 12412 6256 12420 12422
+ 1 12414
= 12415 12424
refl 12413
law 12426
subst 12425 7449 51 7531 12427
subst 12416 12417 12250 12423 12428
* 51 216
+ 7449 55
= 12430 12431
spec 11714 51 11715
spec 12432 6256 12433
subst 12411 12413 12250 12429 12434
refl 12294
law 12436
subst 12410 12292 12250 12435 12437
subst 12298 12299 12257 12408 12438
* 12252 1
+ 55 11236
= 12440 12441
spec 10453 10921 10454
spec 12442 12250 12443
subst 12255 12294 12257 12439 12444
subst 12255 12257 12244 12291 12445
* 12249 402
* 12252 12233
= 12448 12440
= 12233 1
+ 6256 51
+ 1 1122
= 12269 12452
spec 15 6256 1504
spec 12453 51 12454
s 6256
+ 1122 51
= 1 12457
= 12457 1
+ 6256 0
s 12460
+ 1122 0
s 12462
= 12463 193
add0 6256
law 12465
refl 12461
law 12467
subst 12464 12460 6256 12466 12468
addS 6256 0
law 12470
subst 12459 12461 12456 12469 12471
refl 12451
law 12473
subst 12458 12451 12456 12472 12474
= 12233 193
refl 402
law 12477
subst 12476 70 6256 12364 12478
subst 12450 12456 12451 12475 12479
subst 12450 12451 12250 12455 12480
refl 12447
law 12482
subst 12449 402 12250 12481 12483
* 1 12233
= 12246 12485
= 12245 1
+ 10921 51
spec 12306 51 12307
s 10921
+ 10899 51
= 1 12491
= 12491 1
+ 10921 0
s 12494
+ 10899 0
s 12496
= 12497 193
add0 10921
law 12499
refl 12495
law 12501
subst 12498 12494 10921 12500 12502
addS 10921 0
law 12504
subst 12493 12495 12490 12503 12505
refl 12488
law 12507
subst 12492 12488 12490 12506 12508
= 12245 193
spec 12362 5 12363
refl 407
law 12512
subst 12510 69 10921 12511 12513
subst 12487 12490 12488 12509 12514
subst 12487 12488 12249 12489 12515
refl 408
law 12517
subst 12486 407 12249 12516 12518
subst 12248 12447 12251 12484 12519
subst 12248 12251 12244 12446 12520
subst 12247 408 12244 12521 12518
+ 12243 51
+ 1122 10899
+ 12258 12524
+ 12525 51
= 12526 1
+ 51 12242
+ 12241 12528
+ 12258 216
+ 51 12267
= 12530 12531
* 17 10926
+ 12533 8
+ 12533 1
+ 5 12535
= 12534 12536
all 12537
spec 34 12241 1504
spec 12538 51 12539
spec 12532 12242 12540
+ 12242 51
+ 12241 12542
+ 12524 51
+ 12258 12544
= 12545 12267
= 12544 1
+ 6256 12249
+ 1122 216
= 12549 12283
spec 12275 51 12276
spec 12550 10921 12551
+ 6256 12488
+ 1122 12491
= 12554 12269
refl 12553
law 12556
subst 12555 12488 12249 12489 12557
+ 12524 1
+ 1122 12304
= 12559 12560
+ 4942 5
+ 12562 1
= 12563 12272
all 12564
spec 23 6256 1504
spec 12565 10921 12566
spec 12561 51 12567
subst 12547 12553 12548 12558 12568
subst 12547 12548 12528 12552 12569
refl 12543
law 12571
subst 12546 12542 12528 12570 12572
+ 12525 1
+ 12258 12559
= 12574 12575
+ 12533 5
+ 12577 1
= 12578 12534
all 12579
spec 23 12241 1504
spec 12580 12242 12581
spec 12576 51 12582
subst 12527 12543 12529 12573 12583
subst 12527 12529 12244 12541 12584
s 12243
= 1 12526
+ 12243 0
s 12588
+ 12525 0
s 12590
= 12591 193
add0 12243
law 12593
refl 12589
law 12595
subst 12592 12588 12243 12594 12596
addS 12243 0
law 12598
subst 12527 12589 12586 12597 12599
refl 12523
law 12601
subst 12587 12523 12586 12600 12602
= 12237 193
= 12236 1
* 1 10921
+ 12606 5
+ 1 12607
* 17 12608
* 5 10899
+ 12610 17
+ 5 12611
* 112 12612
= 12613 1
* 17 12607
+ 70 12615
* 112 12611
+ 148 12617
= 12618 1
+ 6256 12615
+ 1122 12617
= 12621 12269
= 12617 1
* 17 12606
+ 12624 69
* 112 12610
+ 12626 348
= 12627 1
+ 12241 69
+ 12258 348
= 12630 12267
refl 12629
law 12632
subst 12631 69 10921 12511 12633
+ 1 348
= 12627 12635
= 12626 1
* 17 10921
* 1 12638
* 5 11603
= 12640 59
= 11603 1
* 10921 17
spec 12378 17 12379
* 69 17
= 11609 1044
refl 12645
law 12647
subst 12646 69 10921 12511 12648
= 1 11609
* 348 1
* 112 70
= 12651 12652
spec 4973 5 4974
spec 12653 17 12654
subst 12650 12645 12638 12655 12648
subst 12642 12645 12643 12649 12656
subst 12642 12643 12240 12644 12657
refl 12639
law 12659
subst 12641 12638 12240 12658 12660
* 6256 10921
spec 12356 10921 12357
* 70 10921
* 148 10899
= 12665 10900
refl 12664
law 12667
subst 12666 70 6256 12364 12668
= 1 12665
spec 12339 10921 12369
subst 12670 12664 12624 12671 12668
subst 12637 12664 12662 12669 12672
subst 12637 12662 12639 12663 12673
subst 12637 12639 12241 12661 12674
refl 12625
law 12676
subst 12636 12624 12241 12675 12677
subst 12628 12629 12256 12634 12678
+ 12610 1
* 112 12680
+ 12626 238
= 12681 12682
spec 11120 12606 11121
spec 12683 5 12684
subst 12623 12625 12256 12679 12685
refl 12620
law 12687
subst 12622 12615 12256 12686 12688
+ 1 12617
= 12618 12690
refl 12616
law 12692
subst 12691 70 6256 12364 12693
subst 12619 12620 12262 12689 12694
spec 11120 1 11121
spec 10303 12607 12696
subst 12614 12616 12262 12695 12697
subst 12614 12262 12243 12278 12698
= 12236 238
= 12235 1
+ 12607 1
+ 12611 5
= 12703 1
+ 12606 13
+ 12610 8
+ 5 12680
= 12706 12707
* 17 10923
+ 12709 8
+ 12709 1
+ 5 12711
= 12710 12712
all 12713
spec 34 12606 1504
spec 12714 1 12715
spec 12708 5 12716
+ 12606 8
+ 12610 18
= 12719 12680
refl 12718
law 12721
subst 12720 8 13 10497 12722
+ 12611 1
+ 12610 25
= 12724 12725
+ 12709 5
+ 12727 1
= 12728 12710
all 12729
spec 23 12606 1504
spec 12730 5 12731
spec 12726 1 12732
subst 12704 12718 12705 12723 12733
subst 12704 12705 12608 12717 12734
= 12235 13
= 12234 1
* 5 12250
* 17 12253
= 12739 1
+ 5 12606
spec 4581 12606 4582
* 5 6256
+ 10287 12743
* 17 1122
+ 10290 12745
= 12746 1
+ 5 12743
+ 17 12745
= 12749 25
= 12745 1
* 64 17
spec 11218 17 11219
* 59 17
* 69 112
= 12755 1044
refl 12754
law 12757
subst 12756 59 64 12332 12758
= 1 12755
spec 84 17 12342
subst 12760 12754 12743 12761 12758
subst 12751 12754 12752 12759 12762
subst 12751 12752 12606 12753 12763
refl 12748
law 12765
subst 12750 12743 12606 12764 12766
+ 1 12745
= 12746 12768
refl 12744
law 12770
subst 12769 10287 5 10313 12771
subst 12747 12748 12741 12767 12772
spec 10320 6256 10321
subst 12740 12744 12741 12773 12774
subst 12740 12741 12607 12742 12775
= 12234 70
refl 403
law 12778
subst 12777 402 12250 12481 12779
subst 12737 12738 12607 12776 12780
refl 404
law 12782
subst 12736 403 12607 12781 12783
subst 12701 12702 12608 12735 12784
refl 405
law 12786
subst 12700 404 12608 12785 12787
subst 12605 12609 12243 12699 12788
refl 406
law 12790
subst 12604 405 12243 12789 12791
subst 12238 12586 12523 12603 12792
subst 12238 12523 12244 12585 12793
subst 12238 12244 408 12522 12794
gen 12795
gen 12796
gen 12797
mp 412 12232 12798
intro 12799
* 6660 5
* 7265 1
s 12802
= 12801 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
= 58 364
imp 12811 89
all 12812
spec 8376 193 1504
spec 220 1 1504
mp 220 12814 12815
= 113 127
imp 12817 89
all 12818
imp 12819 89
imp 635 186
imp 3689 12821
spec 11890 17 11891
spec 12822 112 12823
+ 193 5
= 12825 17
spec 421 5 1504
+ 6 17
= 12828 1
+ 51 13
+ 168 5
= 1 12831
= 12831 1
+ 51 17
+ 12834 5
= 12835 1
+ 51 18
= 12837 216
refl 11745
law 12839
subst 12838 8 13 10497 12840
+ 12834 1
+ 51 25
= 12842 12843
spec 12287 5 12288
spec 12844 1 12845
subst 12836 11745 12830 12841 12846
= 12831 13
refl 7
law 12849
subst 12848 6 4561 4603 12850
subst 12833 12285 12830 12847 12851
subst 12832 7 12830 12852 12850
+ 216 5
spec 12287 1 12288
spec 12286 5 12855
= 12828 42
refl 12825
law 12858
subst 12857 193 216 4833 12859
subst 12829 12854 12830 12856 12860
subst 12829 12830 7 12853 12861
subst 12829 7 17 1504 12862
mp 12826 12827 12863
intro 12864
mp 423 12824 12865
mp 12820 12866 1504
mp 800 12816 12867
* 8530 5
s 12155
= 12869 12870
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
* 6660 1
* 6659 6659
* 6659 12879
s 12880
= 12878 12881
imp 12882 89
all 12883
= 216 6659
imp 12885 89
all 12886
imp 12887 89
spec 346 380 1504
= 216 568
imp 12890 89
all 12891
imp 12892 89
imp 229 12893
imp 3887 12894
spec 236 168 1504
spec 12895 364 12896
mp 3883 12897 9866
mp 8423 12898 1504
mp 12888 12889 12899
* 563 690
s 12901
* 12902 5
s 12140
= 12903 12904
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
* 561 17
* 561 8529
* 12912 12913
+ 12914 5
* 8530 12915
= 12916 12870
imp 12917 89
all 12918
imp 12919 89
* 283 6659
* 3977 12921
+ 12922 1
spec 12909 12923 1504
* 6660 12923
* 7265 12922
s 12926
= 12925 12927
spec 12918 12922 1504
= 12916 1
* 6660 12922
+ 12931 12878
* 8530 12914
+ 12933 12869
= 12934 1
+ 12931 12881
* 8529 8529
* 8529 12937
s 12938
+ 12933 12939
= 12940 1
* 513 12922
s 12942
+ 12931 12943
* 7203 12914
s 12945
+ 12933 12946
= 12947 1
+ 6660 513
* 12949 12922
s 12950
+ 8530 7203
* 12952 12914
s 12953
* 1 12914
s 12955
= 12954 12956
= 1 7294
= 7294 1
+ 283 168
* 12960 512
s 12961
+ 561 283
* 12963 519
s 12964
= 12965 1
+ 6659 513
s 12967
= 1 12952
+ 8530 1
+ 8529 1
s 12971
= 12970 12972
spec 11 6659 1504
spec 12973 513 12974
refl 12949
law 12976
subst 12969 12949 12968 12975 12977
= 12965 193
* 12963 1
+ 571 288
= 12980 12981
+ 563 5
* 12983 1
+ 9117 59
= 12984 12985
all 12986
spec 80 283 1504
spec 12987 168 12988
spec 12982 512 12989
refl 12962
law 12991
subst 12979 12961 12967 12990 12992
subst 12966 12968 12949 12978 12993
s 5635
= 7294 12995
+ 283 17
s 12997
= 1 12963
addS 283 17
law 13000
refl 12960
law 13002
subst 12999 12960 12998 13001 13003
= 563 193
+ 561 112
= 1 13006
refl 12997
law 13008
subst 13007 12997 127 1504 13009
refl 561
law 13011
subst 13005 127 12997 13010 13012
subst 10460 12998 12960 13004 13013
refl 7265
law 13015
subst 12996 561 12960 13014 13016
subst 12959 12962 12949 12994 13017
subst 12958 7265 12949 13018 13016
refl 12951
law 13020
subst 12957 12949 7265 13019 13021
+ 12931 12942
s 13023
+ 12933 12945
s 13025
= 13026 193
= 1 12953
* 12952 1
* 8530 1
* 7203 1
+ 13030 13031
= 13029 13032
+ 12902 5
* 13034 1
* 12902 1
+ 13036 59
= 13035 13037
all 13038
spec 80 6660 1504
spec 13039 513 13040
spec 13033 12922 13041
refl 12950
law 13043
subst 13028 12950 13023 13042 13044
refl 13024
law 13046
subst 13027 13023 12950 13045 13047
addS 12931 12942
law 13049
subst 12948 13024 12951 13048 13050
subst 12948 12951 12927 13022 13051
+ 12933 193
= 12940 13053
= 1 12945
= 12945 1
* 168 3977
* 512 12921
* 13057 13058
* 519 12913
* 1 13060
= 13061 12938
* 283 12912
= 1 13063
= 13063 1
* 283 3963
* 283 17
* 561 13067
= 13068 571
refl 13066
law 13070
subst 13069 3963 512 1504 13071
+ 12610 1122
+ 10921 13073
+ 5 13074
= 1 13068
= 13068 1
+ 5 10921
* 11062 13078
* 10433 10904
= 13080 1
+ 13078 13073
+ 10904 1
+ 17 12304
= 13083 13084
spec 10200 10921 10201
spec 13085 13073 13086
* 51 13078
* 112 13078
+ 13088 13089
* 51 10904
* 127 10904
+ 13091 13092
= 13093 1
+ 13078 13089
+ 10904 13092
= 13096 13083
= 13092 1
+ 1122 12610
= 5016 4943
spec 15 1122 1504
spec 13100 12610 13101
* 112 10921
+ 148 13103
* 127 10899
+ 146 13105
= 13106 1
+ 1122 13103
+ 4942 13105
= 13109 5016
= 13105 1
* 5 348
* 17 1162
= 13113 70
refl 13112
law 13115
subst 13114 348 10899 11310 13116
* 1122 17
* 4942 1
* 17 3690
= 13119 13120
spec 12340 112 12341
spec 13121 17 13122
* 148 17
* 146 112
= 13125 1044
refl 13124
law 13127
subst 13126 148 1122 11644 13128
= 1 13125
* 146 1
* 127 70
= 13131 13132
spec 11619 5 11620
spec 13133 17 13134
subst 13130 13124 13103 13135 13128
subst 13111 13124 13118 13129 13136
subst 13111 13118 13112 13123 13137
subst 13111 13112 12610 13117 13138
refl 13108
law 13140
subst 13110 13103 12610 13139 13141
+ 1 13105
= 13106 13143
refl 13104
law 13145
subst 13144 148 1122 11644 13146
subst 13107 13108 13099 13142 13147
* 127 25
+ 146 3690
= 13149 13150
* 364 8
+ 1780 4392
= 13152 13153
all 13154
spec 74 112 1504
spec 13155 5 13156
spec 13151 10921 13157
subst 13098 13104 13099 13148 13158
subst 13098 13099 13073 13102 13159
refl 13095
law 13161
subst 13097 13089 13073 13160 13162
+ 1 13092
= 13093 13164
= 13091 1
* 51 10921
+ 719 13167
+ 2294 11689
= 13169 1
+ 5 13167
+ 17 11689
= 13172 25
spec 56 10921 1504
refl 13171
law 13175
subst 13173 13167 10921 13174 13176
+ 1 11689
= 13169 13178
refl 13168
law 13180
subst 13179 719 5 11703 13181
subst 13170 13171 13078 13177 13182
spec 11710 10921 11716
subst 13166 13168 13078 13183 13184
refl 13090
law 13186
subst 13165 13088 13078 13185 13187
subst 13094 13095 13082 13163 13188
spec 11810 13078 11811
subst 13081 13090 13082 13189 13190
subst 13081 13082 13075 13087 13191
* 11062 3963
* 10433 13067
= 13194 11808
= 13067 1
* 12834 5
* 11062 17
= 13198 1
+ 719 69
+ 2294 348
= 13201 1
+ 5 69
+ 17 348
= 13204 25
refl 13203
law 13206
subst 13205 69 10921 12511 13207
= 13201 12635
refl 13200
law 13210
subst 13209 719 5 11703 13211
subst 13202 13203 13078 13208 13212
= 11789 11792
spec 10453 17 10454
spec 13214 5 13215
subst 13199 13200 13078 13213 13216
= 13067 6256
= 283 1
spec 8088 51 8089
= 1 11264
= 11264 1
= 11269 193
add0 17
law 13224
refl 4590
law 13226
subst 13223 4589 17 13225 13227
addS 17 0
law 13229
subst 13222 4590 168 13228 13230
refl 4584
law 13232
subst 13221 4584 168 13231 13233
subst 13219 4584 12834 13220 13234
refl 3963
law 13236
subst 13218 168 12834 13235 13237
subst 13196 13197 13078 13217 13238
refl 13193
law 13240
subst 13195 3963 13078 13239 13241
* 1 13067
= 13068 13243
subst 13244 283 11062 11282 13071
subst 13077 13193 13079 13242 13245
subst 13077 13079 13075 13192 13246
subst 13076 13066 13075 13247 13071
+ 5 1122
* 12834 13249
+ 17 4942
* 11062 13251
= 13252 1
+ 10921 12610
+ 13249 13254
+ 10899 12709
+ 13251 13256
= 13257 1
+ 1122 13254
+ 5 13259
+ 4942 13256
+ 17 13261
= 13262 25
= 13261 1
+ 10921 13099
+ 4942 12709
+ 10899 13266
= 13267 12304
refl 13265
law 13269
subst 13268 13099 13073 13102 13270
+ 4942 12304
+ 10899 5016
= 13272 13273
+ 930 8
+ 5 1718
= 13275 13276
all 13277
spec 34 1122 1504
spec 13278 10921 13279
spec 13274 12610 13280
subst 13264 13265 13074 13271 13281
refl 13260
law 13283
subst 13263 13259 13074 13282 13284
+ 13251 1
+ 17 5016
= 13286 13287
spec 10200 1122 10201
spec 13288 13254 13289
subst 13258 13260 13075 13285 13290
* 51 13249
* 17 13249
+ 13292 13293
* 51 13251
* 112 13251
+ 13295 13296
= 13297 1
+ 13249 13293
+ 13251 13296
= 13300 13286
= 13296 1
+ 69 12745
* 112 4942
+ 348 13304
= 13305 1
+ 10921 12745
+ 10899 13304
= 13308 12304
= 13304 1
* 10921 112
spec 12378 112 12379
* 348 127
= 13313 4219
refl 12755
law 13315
subst 13314 69 10921 12511 13316
= 1 13313
spec 12653 112 12654
subst 13318 12755 12745 13319 13316
subst 13310 12755 13311 13317 13320
subst 13310 13311 12610 13312 13321
refl 13307
law 13323
subst 13309 12745 12610 13322 13324
+ 1 13304
= 13305 13326
refl 13303
law 13328
subst 13327 69 10921 12511 13329
subst 13306 13307 13254 13325 13330
* 112 25
+ 348 238
= 13332 13333
spec 11120 5 11121
spec 13334 1122 13335
subst 13302 13303 13254 13331 13336
refl 13299
law 13338
subst 13301 13293 13254 13337 13339
+ 1 13296
= 13297 13341
= 13295 1
+ 719 12414
* 51 4942
+ 2294 13345
= 13346 1
+ 5 12414
+ 17 13345
= 13349 25
spec 56 1122 1504
refl 13348
law 13352
subst 13350 12414 1122 13351 13353
+ 1 13345
= 13346 13355
refl 13344
law 13357
subst 13356 719 5 11703 13358
subst 13347 13348 13249 13354 13359
spec 11710 1122 11716
subst 13343 13344 13249 13360 13361
refl 13294
law 13363
subst 13342 13292 13249 13362 13364
subst 13298 13299 13255 13340 13365
spec 13214 13249 13215
subst 13253 13294 13255 13366 13367
subst 13253 13255 13075 13291 13368
* 12834 3977
* 11062 12912
= 13371 11789
= 12912 1
* 11062 5
* 10433 17
= 13375 1
+ 719 148
+ 2294 146
= 13378 1
+ 5 148
+ 17 146
= 13381 25
refl 13380
law 13383
subst 13382 148 1122 11644 13384
+ 1 146
= 13378 13386
refl 13377
law 13388
subst 13387 719 5 11703 13389
subst 13379 13380 13249 13385 13390
spec 11810 5 11811
subst 13376 13377 13249 13391 13392
= 12912 6256
refl 3977
law 13395
subst 13394 283 11062 11282 13396
subst 13373 13374 13249 13393 13397
refl 13370
law 13399
subst 13372 3977 13249 13398 13400
* 1 12912
= 13063 13402
refl 13057
law 13404
subst 13403 168 12834 13235 13405
subst 13065 13370 13250 13401 13406
subst 13065 13250 13075 13369 13407
subst 13065 13075 13066 13248 13408
subst 13065 13066 6659 13072 13409
subst 13064 13057 6659 13410 13405
* 8529 1
= 13412 12938
= 1 13060
= 13060 1
* 512 283
* 13416 6659
* 519 561
* 13418 8529
* 1 8529
= 13419 13420
= 4804 5635
spec 66 512 1504
spec 13422 283 13423
refl 13417
law 13425
subst 13421 13416 6659 13424 13426
= 1 13419
* 13418 1
* 519 571
= 13429 13430
* 3566 1
* 690 59
= 13432 13433
all 13434
spec 86 512 1504
spec 13435 283 13436
spec 13431 6659 13437
subst 13428 13417 13058 13438 13426
subst 13415 13417 12879 13427 13439
refl 13058
law 13441
subst 13414 13058 12879 13440 13442
refl 12880
law 13444
subst 13413 12879 13058 13443 13445
subst 13062 6659 13057 13411 13446
* 12912 1
* 7203 13448
* 13063 4804
= 13449 13450
* 7249 59
* 690 1
* 568 13453
= 13452 13454
all 13455
* 5786 59
* 1017 70
= 13457 13458
all 13459
all 13460
spec 354 168 1504
spec 13461 512 13462
spec 13456 3977 13463
spec 13451 12921 13464
subst 13056 13059 12880 13447 13465
refl 12942
law 13467
subst 13055 12942 12880 13466 13468
refl 12936
law 13470
subst 13054 12880 12942 13469 13471
subst 12941 12944 12927 13052 13472
+ 12933 1
= 12934 13474
refl 12932
law 13476
subst 13475 12878 12881 1504 13477
subst 12935 12936 12927 13473 13478
+ 12914 1
* 8530 13480
+ 12933 13030
= 13481 13482
* 12902 8
+ 12903 13036
= 13484 13485
all 13486
spec 74 6660 1504
spec 13487 12922 13488
spec 13483 1 13489
subst 12930 12932 12927 13479 13490
mp 12928 12929 13491
intro 13492
mp 12920 12924 13493
intro 13494
mp 12911 1504 13495
intro 13496
gen 13497
mp 12884 12900 13498
intro 13499
dne 13500
mp 12877 1504 13501
intro 13502
gen 13503
mp 12813 12868 13504
intro 13505
dne 13506
mp 12810 1504 13507
intro 13508
gen 13509
mp 378 1504 13510
intro 13511
dne 13512
intro 13513
intro 13514
intro 13515
intro 13516
gen 13517
gen 13518
gen 13519
gen 13520
mp 401 12800 13521
intro 13522
* 1162 69
= 13524 1
* 112 83
* 112 69
* 127 13527
= 13528 1
* 112 11217
* 146 148
= 1 13531
spec 13133 70 13134
refl 350
law 13534
subst 13532 350 13530 13533 13535
= 13528 3690
= 13527 1
* 17 148
= 1 13539
= 13539 1
= 13539 70
refl 11217
law 13543
subst 13542 70 6256 12364 13544
subst 13541 12743 12606 12764 13545
subst 13540 11217 12606 13546 13544
* 17 64
= 13103 1
* 1 69
= 13112 59
refl 13550
law 13552
subst 13551 69 10921 12511 13553
* 6256 5
spec 12356 5 12357
* 70 5
= 13124 6256
refl 13557
law 13559
subst 13558 70 6256 12364 13560
= 1 13124
spec 12339 5 12369
subst 13562 13557 13548 13563 13560
subst 13549 13557 13555 13561 13564
subst 13549 13555 13550 13556 13565
subst 13549 13550 12606 13554 13566
= 13527 238
refl 83
law 13569
subst 13568 59 64 12332 13570
subst 13538 13548 12606 13567 13571
subst 13538 12606 11217 13547 13572
refl 13526
law 13574
subst 13537 83 11217 13573 13575
subst 13529 13530 350 13536 13576
spec 11618 59 11621
subst 13525 13526 350 13577 13578
gen 13579
gen 13580
gen 13581
gen 13582
mp 355 13523 13583
intro 13584
spec 337 1 1504
mp 229 13586 1504
* 17 12239
s 13588
= 3966 13589
imp 13590 89
all 13591
imp 13592 89
s 59
* 6 13594
= 13595 341
spec 13591 13594 1504
s 64
* 193 13598
* 1 1
* 1 13600
s 13601
= 13599 13602
subst 1610 5 193 1504 1992
* 6 5
s 13605
* 6884 13606
= 13607 1
+ 13600 13601
+ 13600 13609
+ 13600 13610
+ 1 13611
+ 1 13612
+ 1 13613
+ 51 13614
+ 51 13615
* 193 193
* 193 13617
s 13618
* 6 6
* 6 13620
s 13621
= 1 13622
= 13622 1
+ 13615 51
+ 339 340
+ 339 13626
+ 339 13627
+ 5 13628
+ 5 13629
+ 5 13630
+ 51 13631
+ 13632 51
= 13633 1
+ 13614 51
+ 51 13635
+ 13631 51
+ 51 13637
= 13638 216
= 13637 1
+ 51 13613
+ 1 13641
spec 11746 13613 11748
+ 13613 51
+ 1 13644
+ 13630 51
+ 5 13646
= 13647 8
= 13646 1
+ 51 13612
+ 1 13650
spec 11746 13612 11748
+ 13612 51
+ 1 13653
+ 13629 51
+ 5 13655
= 13656 8
= 13655 1
+ 51 13611
+ 1 13659
spec 11746 13611 11748
+ 13611 51
+ 1 13662
+ 13628 51
+ 5 13664
= 13665 8
= 13664 1
+ 51 13610
+ 13600 13668
+ 339 216
+ 339 1
+ 51 13671
= 13670 13672
+ 12239 8
+ 12239 1
+ 5 13675
= 13674 13676
all 13677
spec 34 13600 1504
spec 13678 51 13679
spec 13673 13610 13680
+ 13610 51
+ 13600 13682
+ 13627 51
+ 339 13684
= 13685 13671
= 13684 1
+ 51 13609
+ 13600 13688
spec 13673 13609 13680
+ 13609 51
+ 13600 13691
+ 13626 51
+ 339 13693
= 13694 13671
= 13693 1
+ 51 13601
+ 13600 13697
spec 13673 13601 13680
+ 13601 51
+ 13600 13700
+ 340 51
+ 339 13702
= 13703 13671
+ 340 1
+ 1 340
= 13705 13706
spec 15 13601 1504
spec 13707 51 13708
refl 13701
law 13710
subst 13704 13700 13697 13709 13711
+ 13626 1
+ 339 13705
= 13713 13714
+ 12239 5
+ 13716 1
= 13717 13674
all 13718
spec 23 13600 1504
spec 13719 13601 13720
spec 13715 51 13721
subst 13696 13701 13698 13712 13722
subst 13696 13698 13688 13699 13723
refl 13692
law 13725
subst 13695 13691 13688 13724 13726
+ 13627 1
+ 339 13713
= 13728 13729
spec 13719 13609 13720
spec 13730 51 13731
subst 13687 13692 13689 13727 13732
subst 13687 13689 13668 13690 13733
refl 13683
law 13735
subst 13686 13682 13668 13734 13736
+ 13628 1
+ 339 13728
= 13738 13739
spec 13719 13610 13720
spec 13740 51 13741
subst 13667 13683 13669 13737 13742
subst 13667 13669 13659 13681 13743
refl 13663
law 13745
subst 13666 13662 13659 13744 13746
+ 13629 1
+ 5 13738
= 13748 13749
spec 22 13611 10236
spec 13750 51 13751
subst 13658 13663 13660 13747 13752
subst 13658 13660 13650 13661 13753
refl 13654
law 13755
subst 13657 13653 13650 13754 13756
+ 13630 1
+ 5 13748
= 13758 13759
spec 22 13612 10236
spec 13760 51 13761
subst 13649 13654 13651 13757 13762
subst 13649 13651 13641 13652 13763
refl 13645
law 13765
subst 13648 13644 13641 13764 13766
+ 13631 1
+ 5 13758
= 13768 13769
spec 22 13613 10236
spec 13770 51 13771
subst 13640 13645 13642 13767 13772
subst 13640 13642 13615 13643 13773
refl 13636
law 13775
subst 13639 13635 13615 13774 13776
+ 13632 1
+ 51 13768
= 13778 13779
spec 12287 13614 12288
spec 13780 51 13781
subst 13634 13636 13616 13777 13782
s 13615
= 1 13633
+ 13615 0
s 13786
+ 13632 0
s 13788
= 13789 193
add0 13615
law 13791
refl 13787
law 13793
subst 13790 13786 13615 13792 13794
addS 13615 0
law 13796
subst 13634 13787 13784 13795 13797
refl 13625
law 13799
subst 13785 13625 13784 13798 13800
= 13622 193
= 13621 1
+ 1 13600
+ 1 13804
+ 51 13805
* 216 13806
+ 5 339
+ 5 13808
+ 51 13809
* 4561 13810
= 13811 1
+ 1 13610
+ 13806 13813
+ 5 13627
+ 13810 13815
= 13816 1
+ 13805 13813
+ 51 13818
+ 13809 13815
+ 51 13820
= 13821 216
= 13820 1
+ 13804 13813
+ 1 13824
+ 13808 13815
+ 5 13826
= 13827 8
= 13826 1
+ 13600 13813
+ 1 13830
+ 339 13815
+ 5 13832
= 13833 8
+ 339 8
+ 5 13671
= 13835 13836
spec 13678 1 13679
spec 13837 13610 13838
refl 13831
law 13840
subst 13834 13830 13612 13839 13841
+ 13808 1
= 13843 13836
spec 22 13600 10236
spec 13844 13813 13845
subst 13829 13831 13613 13842 13846
refl 13825
law 13848
subst 13828 13824 13613 13847 13849
+ 13809 1
+ 5 13843
= 13851 13852
spec 22 13804 10236
spec 13853 13813 13854
subst 13823 13825 13614 13850 13855
refl 13819
law 13857
subst 13822 13818 13614 13856 13858
+ 13810 1
+ 51 13851
= 13860 13861
spec 12287 13805 12288
spec 13862 13813 13863
subst 13817 13819 13615 13859 13864
* 51 13806
* 1 13806
+ 13866 13867
* 51 13810
* 5 13810
+ 13869 13870
= 13871 1
+ 13806 13867
+ 13810 13870
= 13874 13860
= 13870 1
* 1 13805
+ 52 13877
* 5 13809
+ 10287 13879
= 13880 1
+ 1 13877
+ 5 13879
= 13883 8
= 13879 1
* 1 13804
+ 13600 13886
* 5 13808
+ 339 13888
= 13889 13671
* 5 8
+ 339 59
= 13891 13892
spec 73 1 10341
spec 13893 13600 13894
refl 13887
law 13896
subst 13890 13886 13609 13895 13897
spec 13893 13804 13894
subst 13885 13887 13610 13898 13899
refl 13882
law 13901
subst 13884 13877 13610 13900 13902
+ 1 13879
= 13880 13904
refl 13878
law 13906
subst 13905 52 1 10349 13907
subst 13881 13882 13813 13903 13908
spec 10356 13805 10357
subst 13876 13878 13813 13909 13910
refl 13873
law 13912
subst 13875 13867 13813 13911 13913
+ 1 13870
= 13871 13915
= 13869 1
* 51 13805
+ 7449 13918
* 51 13809
+ 7449 13920
= 13921 1
+ 51 13918
+ 51 13920
= 13924 216
= 13920 1
* 51 13804
+ 55 13927
* 51 13808
+ 719 13929
= 13930 1
+ 1 13927
+ 5 13929
= 13933 8
= 13929 1
* 51 13600
+ 55 13936
* 51 339
+ 719 13938
= 13939 1
+ 1 13936
+ 5 13938
= 13942 8
spec 56 13600 1504
refl 13941
law 13945
subst 13943 13936 13600 13944 13946
+ 1 13938
= 13939 13948
refl 13937
law 13950
subst 13949 55 1 10830 13951
subst 13940 13941 13804 13947 13952
spec 11714 1 11715
spec 11713 13600 13954
subst 13935 13937 13804 13953 13955
refl 13932
law 13957
subst 13934 13927 13804 13956 13958
+ 1 13929
= 13930 13960
refl 13928
law 13962
subst 13961 55 1 10830 13963
subst 13931 13932 13805 13959 13964
spec 11713 13804 13954
subst 13926 13928 13805 13965 13966
refl 13923
law 13968
subst 13925 13918 13805 13967 13969
+ 1 13920
= 13921 13971
refl 13919
law 13973
subst 13972 7449 51 7531 13974
subst 13922 13923 13806 13970 13975
spec 12432 13805 12433
subst 13917 13919 13806 13976 13977
refl 13868
law 13979
subst 13916 13866 13806 13978 13980
subst 13872 13873 13814 13914 13981
spec 10453 1 10454
spec 10452 13806 13983
subst 13812 13868 13814 13982 13984
subst 13812 13814 13615 13865 13985
* 216 13617
* 4561 13620
= 13988 10450
= 13620 1
* 216 216
* 4561 4561
= 13992 1
+ 216 13804
spec 12286 13804 12855
* 1 216
+ 12430 13996
* 51 4561
* 5 4561
+ 13998 13999
= 14000 1
+ 216 13996
+ 4561 13999
= 14003 12285
= 13999 1
+ 52 13600
+ 10287 339
+ 1 339
= 14007 14008
refl 14006
law 14010
subst 14009 52 1 10349 14011
spec 10356 1 10357
subst 14005 14006 13804 14012 14013
refl 14002
law 14015
subst 14004 13996 13804 14014 14016
+ 1 13999
= 14000 14018
= 13998 1
+ 7449 719
= 14021 1
+ 51 55
+ 51 719
= 14024 216
refl 14023
law 14026
subst 14025 55 1 10830 14027
+ 1 719
= 14021 14029
refl 12431
law 14031
subst 14030 7449 51 7531 14032
subst 14022 14023 216 14028 14033
spec 12432 1 12433
subst 14020 12431 216 14034 14035
refl 13997
law 14037
subst 14019 12430 216 14036 14038
subst 14001 14002 13994 14017 14039
spec 10452 216 13983
subst 13993 13997 13994 14040 14041
subst 13993 13994 13806 13995 14042
* 216 193
* 4561 6
= 14045 10450
refl 14044
law 14047
subst 14046 193 216 4833 14048
* 1 6
= 13620 14050
refl 13617
law 14052
subst 14051 193 216 4833 14053
subst 13990 14044 13991 14049 14054
subst 13990 13991 13806 14043 14055
refl 13987
law 14057
subst 13989 13617 13806 14056 14058
* 1 13620
= 13621 14060
refl 13618
law 14062
subst 14061 193 216 4833 14063
subst 13803 13987 13807 14059 14064
subst 13803 13807 13615 13986 14065
refl 13619
law 14067
subst 13802 13618 13615 14066 14068
subst 13624 13784 13625 13801 14069
subst 13624 13625 13616 13783 14070
subst 13623 13619 13616 14071 14068
+ 51 216
+ 51 13804
* 14073 14074
+ 51 4561
+ 51 13808
* 14076 14077
= 14078 1
+ 1 13813
+ 51 14080
+ 14074 14081
+ 5 13815
+ 51 14083
+ 14077 14084
= 14085 1
+ 13804 14081
+ 51 14087
+ 13808 14084
+ 51 14089
= 14090 216
= 14089 1
+ 13600 14081
+ 1 14093
+ 339 14084
+ 5 14095
= 14096 8
= 14095 1
+ 13600 14080
+ 51 14099
+ 339 14083
+ 51 14101
= 14102 216
= 14101 1
spec 13837 13813 13838
subst 14104 13831 13613 13842 14105
refl 14100
law 14107
subst 14103 14099 13613 14106 14108
spec 13673 14080 13680
subst 14098 14100 13641 14109 14110
refl 14094
law 14112
subst 14097 14093 13641 14111 14113
spec 13844 14081 13845
subst 14092 14094 13642 14114 14115
subst 14092 13642 13615 13643 14116
refl 14088
law 14118
subst 14091 14087 13615 14117 14119
+ 14077 1
+ 51 13843
= 14121 14122
spec 12287 13804 12288
spec 14123 14081 14124
subst 14086 14088 13616 14120 14125
* 51 14074
* 216 14074
+ 14127 14128
* 51 14077
* 4561 14077
+ 14130 14131
= 14132 1
+ 14074 14128
+ 14077 14131
= 14135 14121
= 14131 1
+ 1 13609
+ 14074 14138
+ 5 13626
+ 14077 14140
= 14141 1
+ 13804 14138
+ 51 14143
+ 13808 14140
+ 51 14145
= 14146 216
= 14145 1
+ 13600 14138
+ 1 14149
+ 339 14140
+ 5 14151
= 14152 8
spec 13837 13609 13838
refl 14150
law 14155
subst 14153 14149 13813 14154 14156
spec 13844 14138 13845
subst 14148 14150 14080 14157 14158
refl 14144
law 14160
subst 14147 14143 14080 14159 14161
spec 14123 14138 14124
subst 14142 14144 14081 14162 14163
* 1 14074
+ 14127 14165
* 5 14077
+ 14130 14167
= 14168 1
+ 14074 14165
+ 14077 14167
= 14171 14121
= 14167 1
+ 52 13886
+ 10287 13888
= 14175 1
+ 1 13886
+ 5 13888
= 14178 8
refl 14177
law 14180
subst 14179 13886 13609 13895 14181
+ 1 13888
= 14175 14183
refl 14174
law 14185
subst 14184 52 1 10349 14186
subst 14176 14177 14138 14182 14187
spec 10356 13804 10357
subst 14173 14174 14138 14188 14189
refl 14170
law 14191
subst 14172 14165 14138 14190 14192
+ 1 14167
= 14168 14194
= 14130 1
+ 7449 13927
+ 7449 13929
= 14198 1
+ 51 13927
+ 51 13929
= 14201 216
refl 14200
law 14203
subst 14202 13927 13804 13956 14204
= 14198 13960
refl 14197
law 14207
subst 14206 7449 51 7531 14208
subst 14199 14200 14074 14205 14209
spec 12432 13804 12433
subst 14196 14197 14074 14210 14211
refl 14166
law 14213
subst 14195 14127 14074 14212 14214
subst 14169 14170 14139 14193 14215
spec 10452 14074 13983
subst 14137 14166 14139 14216 14217
subst 14137 14139 14081 14164 14218
refl 14134
law 14220
subst 14136 14128 14081 14219 14221
+ 1 14131
= 14132 14223
refl 14129
law 14225
subst 14224 14127 14074 14212 14226
subst 14133 14134 14082 14222 14227
* 14076 1
+ 55 10450
= 14229 14230
spec 10453 216 10454
spec 14231 14074 14232
subst 14079 14129 14082 14228 14233
subst 14079 14082 13616 14126 14234
* 193 1
s 14236
* 14073 14237
* 14076 13606
= 14239 14229
= 13606 1
+ 13804 51
+ 13808 51
= 14243 1
+ 51 13600
+ 1 14245
spec 11746 13600 11748
+ 13600 51
+ 1 14248
+ 339 51
+ 5 14250
= 14251 8
= 13671 14008
spec 15 13600 1504
spec 14253 51 14254
refl 14249
law 14256
subst 14252 14248 14245 14255 14257
spec 13844 51 13845
subst 14244 14249 14246 14258 14259
subst 14244 14246 14074 14247 14260
s 13804
= 1 14243
+ 13804 0
s 14264
+ 13808 0
s 14266
= 14267 193
add0 13804
law 14269
refl 14265
law 14271
subst 14268 14264 13804 14270 14272
addS 13804 0
law 14274
subst 14244 14265 14262 14273 14275
refl 14242
law 14277
subst 14263 14242 14262 14276 14278
= 13606 193
= 13605 1
* 216 1
* 4561 5
= 14283 1
+ 55 13600
+ 719 339
= 14286 14008
refl 14285
law 14288
subst 14287 55 1 10830 14289
spec 10452 1 13983
subst 14284 14285 13804 14290 14291
= 13605 64
refl 14236
law 14294
subst 14293 193 216 4833 14295
subst 14281 14282 13804 14292 14296
refl 14237
law 14298
subst 14280 14236 13804 14297 14299
subst 14241 14262 14242 14279 14300
subst 14241 14242 14074 14261 14301
refl 14238
law 14303
subst 14240 14237 14074 14302 14304
* 1 13606
= 13607 14306
s 193
= 6884 1
+ 216 51
+ 4561 51
= 14311 1
+ 51 4815
+ 51 4580
= 14314 216
refl 14313
law 14316
subst 14315 4815 216 4817 14317
spec 12286 51 12855
subst 14312 14313 14073 14318 14319
s 216
= 1 14311
+ 216 0
s 14323
+ 4561 0
s 14325
= 14326 193
add0 216
law 14328
refl 14324
law 14330
subst 14327 14323 216 14329 14331
addS 216 0
law 14333
subst 14312 14324 14321 14332 14334
refl 14310
law 14336
subst 14322 14310 14321 14335 14337
= 6884 193
refl 14308
law 14340
subst 14339 193 216 4833 14341
subst 14309 14321 14310 14338 14342
subst 14309 14310 14073 14320 14343
* 14308 14237
refl 14345
law 14346
subst 14307 14308 14073 14344 14347
subst 13608 14238 14075 14305 14348
subst 13608 14075 13616 14235 14349
subst 13608 13616 13619 14072 14350
subst 13603 193 5 13604 14351
mp 13596 13597 14352
intro 14353
mp 13593 1504 14354
intro 14355
gen 14356
mp 196 13587 14357
intro 14358
dne 14359
intro 14360
gen 14361
mp 347 13585 14362
intro 14363
spec 198 1 1504
spec 7615 1 7616
mp 229 14366 1504
subst 1467 1 0 1504 2218
mp 3441 14367 14368
intro 14369
mp 192 14365 14370
intro 14371
gen 14372
mp 338 14364 14373
intro 14374
imp 316 89
all 14376
= 8919 17
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 616 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
* 193 5
spec 300 14388 1504
spec 14387 17 14389
imp 624 89
all 14391
imp 14392 89
spec 14391 1 1504
imp 8926 624
* 381 1
+ 14396 5
= 14397 512
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 6373 14402
imp 14403 89
imp 14404 6382
all 14405
= 309 519
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 307 14411
imp 14412 89
= 519 318
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 307 14418
imp 14419 89
imp 14413 14420
all 14421
all 14422
spec 329 112 1504
spec 14423 17 14424
spec 14406 5 14425
spec 14395 1 14426
mp 316 14427 1504
mp 325 14394 14428
intro 14429
mp 14393 1504 14430
intro 14431
gen 14432
mp 14377 14390 14433
intro 14434
dne 14435
gen 14436
gen 14437
gen 14438
mp 336 14375 14439
intro 14440
mp 315 1504 9065
intro 14442
dne 14443
mp 307 1504 14444
mp 313 1504 1504
intro 14446
intro 14447
mp 315 1504 14448
intro 14449
dne 14450
spec 464 1 1504
= 1 9078
subst 14453 309 127 1504 9086
subst 3740 309 318 9087 14454
mp 319 14452 14455
intro 14456
mp 466 1504 14457
intro 14458
gen 14459
mp 312 14451 14460
intro 14461
dne 14462
mp 322 14445 14463
intro 14464
intro 14465
gen 14466
gen 14467
gen 14468
gen 14469
mp 330 14441 14470
intro 14471
= 289 168
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 287 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 299 14482
all 14483
= 7 168
imp 14485 89
all 14486
imp 14487 89
+ 3966 5
= 14489 0
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 14488 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
ind 299
+ 58 0
= 14501 0
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 220 14506
imp 14507 89
spec 14497 0 1504
mp 220 1504 12815
* 193 0
+ 14511 0
= 14512 0
spec 14503 0 1504
* 6 0
+ 14515 0
= 14516 1
mul0 193
law 14518
add0 14511
law 14520
subst 14517 14511 0 14519 14521
mp 14513 14514 14522
intro 14523
mp 14505 14510 14524
intro 14525
mp 14508 14509 14526
intro 14527
mp 14499 14500 14528
+ 571 5
= 14530 283
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 11912 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
mp 293 1504 1504
intro 14541
intro 14542
mp 295 1504 14543
intro 14544
dne 14545
+ 9117 5
= 14547 561
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 12003 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
= 6 283
imp 14558 89
= 6602 561
imp 14560 89
all 14561
imp 14562 89
+ 571 168
= 14564 283
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14563 14569
imp 14570 89
spec 14555 6 1504
imp 4579 89
= 6607 5
imp 14574 89
all 14575
imp 14576 89
imp 14573 14577
imp 4105 14578
spec 210 6 1504
spec 14579 283 14580
mp 8275 14581 1504
mp 14559 14582 1504
mp 14563 1504 14583
+ 288 6
= 14585 168
spec 14566 1 1504
+ 568 168
= 14588 1
s 289
s 9108
= 14591 193
refl 14590
law 14593
subst 14592 289 17 1504 14594
addS 288 5
law 14596
subst 14589 14590 168 14595 14597
mp 14586 14587 14598
intro 14599
mp 14568 14584 14600
intro 14601
mp 14571 14572 14602
intro 14603
mp 14557 1504 14604
intro 14605
+ 571 0
= 14607 283
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 3887 14612
imp 14613 89
spec 14555 0 1504
spec 220 112 1504
mp 3887 1504 14616
* 283 193
+ 14618 0
= 14619 168
spec 14609 193 1504
+ 9532 0
= 14622 1
+ 288 283
= 9377 1
+ 64 1
+ 64 168
= 14626 14627
= 1 561
= 1 168
refl 6
law 14631
subst 14630 6 283 1504 14632
refl 283
law 14634
subst 14629 283 6 14633 14635
+ 58 6
refl 14637
law 14638
subst 14628 6 283 14636 14639
subst 14625 14585 168 14598 14640
mulS 283 1
law 14642
add0 14618
law 14644
subst 14623 14618 14624 14643 14645
subst 14623 14624 168 14641 14646
mp 14620 14621 14647
intro 14648
mp 14611 14617 14649
intro 14650
mp 14614 14615 14651
intro 14652
mp 14557 1504 14653
intro 14654
mp 14559 14606 14655
intro 14656
dne 14657
mp 14557 1504 14658
intro 14659
gen 14660
mp 292 14546 14661
intro 14662
dne 14663
intro 14664
mp 295 1504 9267
intro 14666
dne 14667
mp 287 14665 14668
mp 14540 1504 14669
intro 14670
gen 14671
mp 298 1504 14672
intro 14673
dne 14674
intro 14675
gen 14676
mp 14484 14529 14677
gen 14678
mp 301 14472 14679
intro 14680
= 8 283
imp 14682 89
all 14683
imp 14684 89
imp 14685 268
imp 229 14686
all 14687
imp 14688 272
imp 14689 89
imp 14690 89
imp 229 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 280 14696
all 14697
= 8 0
imp 14699 89
all 14700
imp 14701 89
imp 14702 268
imp 229 14703
all 14704
imp 14705 200
imp 14706 89
imp 14707 89
imp 229 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
ind 280
= 59 168
imp 14715 89
all 14716
imp 14717 89
imp 14702 14718
imp 229 14719
all 14720
imp 102 89
imp 14721 14722
imp 14723 89
imp 14724 89
imp 220 14725
imp 14726 89
spec 14711 193 1504
= 216 0
imp 14729 89
all 14730
imp 14731 89
spec 181 0 1504
spec 3896 1 3897
spec 3895 0 14734
mp 229 14735 1504
mp 14702 14736 1504
mp 14732 14733 14737
intro 14738
dne 14739
intro 14740
intro 14741
gen 14742
mp 14721 1504 14743
mp 102 14744 8901
intro 14745
mp 14724 14510 14746
intro 14747
mp 14727 14728 14748
intro 14749
mp 14713 14714 14750
= 8 561
imp 14752 89
all 14753
imp 14754 89
imp 14755 268
imp 229 14756
all 14757
imp 635 89
imp 14758 14759
imp 14760 89
imp 14761 89
imp 229 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
* 5 168
= 216 14768
imp 14769 89
all 14770
imp 14771 89
* 17 283
= 59 14773
imp 14774 89
all 14775
imp 14776 89
imp 14685 14777
imp 229 14778
all 14779
= 113 14768
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14780 14785
imp 14786 89
imp 14787 89
imp 14772 14788
imp 14789 89
spec 14765 14050 1504
spec 235 6 4292
mp 229 14792 1504
spec 220 5 1504
mp 7621 14793 14794
mp 14772 1504 14795
imp 14630 89
= 70 112
imp 14798 89
all 14799
imp 14800 89
= 70 148
imp 14802 89
all 14803
imp 14804 89
imp 14801 14805
spec 249 1 1504
spec 248 5 14807
spec 14806 168 14808
imp 363 416
imp 229 14810
spec 14811 1 1504
mp 229 14812 1504
spec 251 17 12121
spec 209 168 9629
mp 14685 14815 1504
mp 14797 14816 1504
mp 287 14814 14817
mp 264 14813 14818
mp 268 14809 14819
mp 14777 1504 14820
intro 14821
= 64 14768
spec 14775 5 1504
= 6256 14773
subst 1467 1 168 1504 2218
* 1 283
= 288 14827
spec 66 168 1504
spec 14828 5 14829
subst 14825 168 1 14826 14830
mp 14823 14824 14831
intro 14832
mp 14777 1504 14833
intro 14834
mp 14797 14822 14835
intro 14836
dne 14837
intro 14838
intro 14839
gen 14840
mp 14780 1504 14841
= 8 14768
imp 14843 89
all 14844
imp 14845 89
spec 8080 1 8081
spec 9785 14050 14847
mp 121 14848 1504
spec 259 1 1504
spec 258 6 14850
mp 7621 14851 14794
mp 14846 14849 14852
mp 14784 14842 14853
intro 14854
mp 14787 14796 14855
intro 14856
mp 14790 14791 14857
intro 14858
intro 14859
mp 121 1504 1504
intro 14861
intro 14862
mp 273 1504 14863
intro 14864
dne 14865
mp 121 14860 14866
intro 14867
mp 271 1504 1504
intro 14869
intro 14870
mp 273 1504 14871
intro 14872
dne 14873
mp 271 14868 14874
intro 14875
mp 274 1504 1504
intro 14877
intro 14878
mp 276 1504 14879
intro 14880
dne 14881
mp 274 14876 14882
intro 14883
mp 276 1504 8236
intro 14885
dne 14886
mp 229 14884 14887
intro 14888
mp 277 14889 1504
mp 14767 1504 14890
intro 14891
gen 14892
mp 279 1504 14893
intro 14894
dne 14895
intro 14896
gen 14897
mp 14698 14751 14898
gen 14899
mp 282 14681 14900
intro 14901
+ 10290 1
= 14903 69
imp 14904 89
all 14905
imp 14906 89
= 25 10290
imp 14908 89
all 14909
imp 14910 89
= 113 11107
imp 14912 89
all 14913
imp 14914 89
+ 11107 1
= 14916 5
imp 14917 89
all 14918
imp 14919 89
imp 14920 121
imp 14915 14921
spec 9786 10287 9787
spec 14922 59 14923
= 5 10287
spec 9636 10287 9637
= 1 10290
refl 10287
law 14928
subst 14927 10287 5 10313 14929
mp 14925 14926 14930
mp 14911 14924 14931
= 14916 148
imp 14933 89
all 14934
imp 14935 89
imp 229 14936
imp 11934 14937
= 147 1208
imp 14939 89
all 14940
imp 14941 89
imp 108 14942
imp 9836 14943
all 14944
= 1767 148
imp 14946 89
all 14947
imp 14948 89
imp 108 14949
imp 3938 14950
all 14951
all 14952
spec 157 5 1504
spec 14953 5 14954
spec 14945 51 14955
spec 14938 1 14956
mp 8267 14957 8269
mp 229 14958 1504
mp 14907 14932 14959
intro 14960
gen 14961
gen 14962
mp 260 14902 14963
intro 14964
+ 4584 1
= 14966 4580
imp 14967 89
all 14968
imp 14969 89
= 10988 18
imp 14971 89
all 14972
imp 14973 89
imp 14974 9783
all 14975
spec 166 5 1504
spec 14976 1 14977
spec 164 51 14978
= 169 4580
imp 14980 89
all 14981
imp 14982 89
= 14966 168
imp 14984 89
all 14985
imp 14986 89
+ 11264 1
= 14988 283
imp 14989 89
all 14990
imp 14991 89
= 14988 5
imp 14993 89
all 14994
imp 14995 89
imp 4105 14996
imp 14992 14997
+ 10461 1
= 14999 17
imp 15000 89
all 15001
imp 15002 89
= 14999 5
imp 15004 89
all 15005
imp 15006 89
imp 108 15007
imp 15003 15008
all 15009
spec 125 4580 1504
spec 15010 6 15011
spec 14998 4815 15012
= 4580 6
imp 4586 14996
spec 110 4580 1504
spec 15015 6 15016
subst 14630 6 4561 4603 14632
subst 4586 4561 6 15018 4583
mp 15014 15017 15019
mp 14987 15013 15020
= 7 4580
imp 15022 89
all 15023
imp 15024 89
imp 186 4105
imp 3950 15026
spec 5982 193 5983
spec 15027 4815 15028
mp 173 15029 1504
= 193 4815
imp 4814 186
spec 110 193 1504
spec 15032 4815 15033
subst 4818 4815 216 4817 4831
subst 4814 216 4815 15035 4833
mp 15031 15034 15036
mp 15025 15030 15037
mp 14983 15021 15038
mp 14970 14979 15039
intro 15040
gen 15041
gen 15042
mp 253 14965 15043
intro 15044
= 3690 348
imp 15046 89
all 15047
imp 15048 89
* 112 64
= 15050 69
spec 15047 64 1504
* 127 10921
= 15053 1
* 238 5
* 1208 17
= 15056 6256
refl 15055
law 15058
subst 15057 238 17 1504 15059
= 1 15056
spec 11619 1 11620
spec 4972 5 15062
subst 15061 15055 15050 15063 15059
subst 15054 15055 69 15060 15064
mp 15051 15052 15065
intro 15066
mp 15049 1504 15067
intro 15068
gen 15069
mp 241 1504 15070
intro 15071
dne 15072
intro 15073
gen 15074
gen 15075
gen 15076
mp 250 15045 15077
intro 15078
+ 7449 1
= 15080 69
imp 15081 89
all 15082
imp 15083 89
= 216 7449
imp 15085 89
all 15086
imp 15087 89
= 15080 5
imp 15089 89
all 15090
imp 15091 89
imp 15092 229
imp 15088 15093
spec 3896 7449 3897
spec 15094 59 15095
= 51 7449
= 51 1
imp 15098 229
spec 110 51 1504
spec 15099 7449 15100
= 1 7449
refl 7449
law 15103
subst 15102 7449 51 7531 15104
mp 15097 15101 15105
mp 15088 15096 15106
= 15080 148
imp 15108 89
all 15109
imp 15110 89
imp 229 15111
imp 493 15112
= 2295 1208
imp 15114 89
all 15115
imp 15116 89
imp 108 15117
imp 359 15118
all 15119
spec 9861 5 9862
spec 15120 51 15121
spec 15113 1 15122
mp 225 15123 1504
mp 229 15124 1504
mp 15084 15107 15125
intro 15126
intro 15127
gen 15128
gen 15129
mp 237 15079 15130
intro 15131
gen 7628
mp 221 15132 15133
intro 15134
spec 5982 1 5983
spec 11889 5 15136
spec 6865 1 6866
mp 108 15138 1504
mp 187 15139 1504
mp 186 15137 15140
mp 204 15141 1504
mp 7579 7580 15142
intro 15143
dne 15144
intro 15145
intro 15146
gen 15147
gen 15148
mp 215 15135 15149
intro 15150
mp 192 14365 1504
= 562 112
imp 15153 89
all 15154
imp 15155 89
spec 15154 1 1504
+ 561 5
= 15158 1
= 1 133
refl 135
law 15161
subst 15160 135 17 1504 15162
subst 1241 17 135 15163 5658
= 15158 128
+ 51 8087
+ 112 193
+ 127 6
= 1 15168
= 15168 1
+ 112 216
+ 127 4561
= 15172 1
+ 51 113
+ 51 7894
= 15175 216
spec 10684 1 10685
refl 15174
law 15178
subst 15176 113 8087 15177 15179
+ 127 216
+ 51 128
= 15181 15182
spec 10696 51 10697
spec 15183 1 15184
subst 15173 15174 15166 15180 15185
= 15168 128
refl 15167
law 15188
subst 15187 193 216 4833 15189
subst 15170 15171 15166 15186 15190
subst 15169 15167 15166 15191 15189
+ 11062 1
+ 10433 5
= 15194 1
+ 10433 1
= 15196 15182
spec 12287 112 12288
spec 15197 1 15198
subst 15195 15174 15166 15180 15199
= 15158 13
refl 665
law 15202
subst 15201 283 11062 11282 15203
subst 15159 15193 15166 15200 15204
subst 15159 15166 15167 15192 15205
subst 15165 193 5 13604 15206
subst 15159 135 17 15164 15207
mp 11884 15157 15208
intro 15209
mp 15156 1504 15210
intro 15211
gen 15212
mp 196 15152 15213
intro 15214
dne 15215
mp 11887 1504 15216
intro 15217
= 112 113
= 1 11268
refl 4589
law 15221
subst 15220 4589 17 13225 15222
subst 15219 0 1 14368 15223
subst 1485 25 5 1504 15224
mp 37 1504 15225
intro 15226
dne 15227
mp 11887 1504 15228
intro 15229
mp 192 15218 15230
intro 15231
dne 15232
mp 11887 1504 15233
intro 15234
gen 15235
mp 107 1504 15236
intro 15237
dne 15238
intro 15239
intro 15240
gen 15241
gen 15242
mp 211 15151 15243
intro 15244
imp 186 89
= 8 168
imp 15247 89
all 15248
imp 15249 89
imp 15246 15250
all 15251
imp 206 15252
all 15253
imp 97 89
imp 15255 14702
all 15256
ind 206
mp 97 1504 7627
intro 15259
dne 15260
intro 15261
gen 15262
mp 15257 15258 15263
= 25 283
imp 15265 89
all 15266
imp 15267 89
spec 175 1 1504
spec 174 17 15269
imp 14759 363
spec 15271 1 1504
imp 635 3918
spec 175 17 1504
spec 15273 1 15274
mp 121 15275 1504
subst 3891 193 5 13604 15276
mp 11887 1504 15277
intro 15278
mp 272 15272 15279
mp 264 15270 15280
subst 14755 193 5 13604 15281
mp 15268 1504 15282
intro 15283
gen 15284
mp 196 15152 15285
intro 15286
dne 15287
mp 15250 1504 15288
intro 15289
spec 97 6 1504
subst 14685 0 1 14368 15291
mp 15250 1504 15292
intro 15293
mp 192 15290 15294
intro 15295
dne 15296
intro 15297
gen 15298
intro 15299
gen 15300
mp 15254 15264 15301
mp 207 15245 15302
intro 15303
= 193 0
imp 15305 89
= 6 193
imp 15307 89
all 15308
imp 15309 89
imp 15306 15310
imp 198 15311
all 15312
= 0 0
imp 15314 89
= 0 193
imp 15316 89
all 15317
imp 15318 89
imp 15315 15319
ind 198
mp 15314 1504 3450
intro 15322
dne 15323
intro 15324
mp 15320 15321 15325
= 193 193
spec 15308 1 1504
refl 193
law 15329
mp 15327 15328 15330
intro 15331
intro 15332
intro 15333
gen 15334
mp 15313 15326 15335
mp 199 15304 15336
intro 15337
mp 186 15137 1504
spec 110 1 1504
spec 109 5 15340
subst 1610 5 1 1504 1992
mp 1467 15341 15342
mp 204 15339 15343
mp 7579 7580 15344
intro 15345
intro 15346
gen 15347
gen 15348
mp 190 15338 15349
intro 15350
nz 1
law 15352
+ 5 193
= 15354 4587
+ 1 6
= 15356 2338
= 6 0
imp 15357 15358
= 4607 13
= 168 5
imp 15360 15361
all 15362
spec 46 193 1504
spec 15363 0 15364
spec 15359 5 15365
+ 17 6
= 15367 1
= 1 4589
refl 4587
law 15370
subst 15369 4587 5 4593 15371
subst 12833 5 4587 15372 1504
+ 17 4561
= 15374 1
+ 17 216
= 15376 12843
spec 10538 51 10539
spec 15377 1 15378
subst 15375 11745 12830 12841 15379
= 15367 25
refl 15354
law 15382
subst 15381 193 216 4833 15383
subst 15368 11744 12830 15380 15384
subst 15368 12830 7 12853 15385
subst 15368 7 4587 15373 15386
mp 15355 15366 15387
mp 15305 15353 15388
mp 89 1504 15389
intro 15390
gen 15391
mp 179 1504 15392
intro 15393
dne 15394
intro 15395
gen 15396
mp 182 15351 15397
intro 15398
spec 3948 1 1504
+ 283 5
= 15401 193
= 1 135
refl 25
law 15404
subst 15403 25 5 1504 15405
subst 1610 5 25 15406 1992
= 15401 1
+ 51 42
s 25
s 135
= 1 15411
= 15411 1
+ 42 51
+ 5 112
+ 15415 51
= 15416 1
+ 1 12834
spec 11746 17 11748
+ 1 4584
+ 5 11264
= 15421 8
refl 15420
law 15423
subst 15422 4584 12834 13220 15424
+ 15415 1
= 15426 10536
spec 22 17 10236
spec 15427 51 15428
subst 15417 15420 15418 15425 15429
subst 15417 15418 15409 15419 15430
s 42
= 1 15416
+ 42 0
s 15434
+ 15415 0
s 15436
= 15437 193
add0 42
law 15439
refl 15435
law 15441
subst 15438 15434 42 15440 15442
addS 42 0
law 15444
subst 15417 15435 15432 15443 15445
refl 15414
law 15447
subst 15433 15414 15432 15446 15448
= 15411 193
spec 8088 1 8089
refl 15410
law 15452
subst 15450 25 42 15451 15453
subst 15413 15432 15414 15449 15454
subst 15413 15414 15409 15431 15455
subst 15412 15410 15409 15456 15453
+ 11062 5
= 15458 1
+ 51 135
= 15460 216
refl 12843
law 15462
subst 15461 25 42 15451 15463
= 15193 15174
spec 12287 17 12288
spec 15465 1 15466
subst 15459 12843 15409 15464 15467
= 15401 13
refl 169
law 15470
subst 15469 168 12834 13235 15471
subst 15408 12842 15409 15468 15472
subst 15408 15409 15410 15457 15473
subst 15402 25 5 15407 15474
mp 170 15400 15475
intro 15476
mp 3950 1504 15477
intro 15478
gen 15479
mp 107 1504 15480
intro 15481
dne 15482
intro 15483
gen 15484
gen 15485
mp 176 15399 15486
intro 15487
spec 130 1 1504
+ 113 5
= 15490 18
= 10988 113
= 7894 112
imp 15492 15493
= 7778 8
= 7777 5
imp 15495 15496
all 15497
spec 40 113 1504
spec 15498 17 15499
spec 15494 5 15500
+ 7894 17
= 15502 1
+ 1 15415
+ 133 5
= 1 15505
= 15505 1
+ 17 127
+ 15508 5
= 15509 1
+ 5 8087
spec 32 112 10554
+ 17 7894
= 15513 25
refl 10536
law 15515
subst 15514 113 8087 15177 15516
+ 15508 1
+ 17 128
= 15518 15519
spec 10200 112 10201
spec 15520 1 15521
subst 15510 10536 15511 15517 15522
subst 15510 15511 15504 15512 15523
= 15505 13
spec 10684 5 10685
refl 159
law 15527
subst 15525 135 15415 15526 15528
subst 15507 15426 15504 15524 15529
subst 15506 159 15504 15530 15528
+ 8087 5
+ 5 127
+ 15533 17
= 15534 1
+ 1 135
+ 5 133
= 15537 8
refl 15536
law 15539
subst 15538 135 15415 15526 15540
+ 15533 1
= 15542 10705
spec 22 112 10236
spec 15543 5 15544
subst 15535 15536 15504 15541 15545
= 15502 42
refl 15490
law 15548
subst 15547 113 8087 15177 15549
subst 15503 15532 15504 15546 15550
subst 15503 15504 159 15531 15551
subst 15503 159 18 1504 15552
mp 15491 15501 15553
mp 114 15489 15554
intro 15555
mp 132 1504 15556
intro 15557
gen 15558
mp 162 1504 15559
intro 15560
dne 15561
intro 15562
gen 15563
gen 15564
gen 15565
mp 167 15488 15566
intro 15567
= 3492 146
imp 15569 89
all 15570
imp 15571 89
+ 3016 1
= 15573 3011
imp 15574 89
all 15575
imp 15576 89
+ 1122 3690
+ 3011 15578
= 15579 146
spec 15575 15578 1504
+ 4942 64
+ 3016 15582
= 15583 1044
= 1 10091
refl 475
law 15586
subst 15585 475 127 1504 15587
subst 4071 127 475 15588 4073
* 10091 5
+ 4942 15590
+ 3016 15591
* 10091 1
= 15592 15593
= 1 7894
refl 113
law 15596
subst 15595 113 17 1504 15597
subst 1241 17 113 15598 5658
= 15592 1
+ 1122 930
+ 4134 15601
+ 64 15602
* 475 113
* 10091 7894
= 1 15605
= 15605 1
+ 5 364
* 15608 8087
+ 17 512
* 15610 15533
= 15611 1
+ 64 1122
+ 4134 930
+ 15613 15614
+ 10921 4942
+ 738 5165
+ 15616 15617
= 15618 1
+ 1122 15614
+ 64 15620
+ 4942 15617
+ 10921 15622
= 15623 10939
+ 4942 4564
+ 738 5016
= 15625 15626
spec 13278 4134 13279
spec 15627 930 15628
refl 15621
law 15630
subst 15624 15620 15602 15629 15631
+ 15616 1
+ 10921 5016
= 15633 15634
spec 11053 1122 11054
spec 15635 15614 15636
subst 15619 15621 15603 15632 15637
* 5 8087
* 364 8087
+ 15639 15640
* 17 15533
* 512 15533
+ 15642 15643
= 15644 1
+ 15613 15640
+ 15616 15643
= 15647 15633
= 15643 1
+ 4392 3011
+ 3516 3016
= 15651 1
+ 4134 3011
+ 738 3016
= 15654 4564
spec 4611 112 4612
refl 15653
law 15657
subst 15655 3011 930 15656 15658
+ 1 3016
= 15651 15660
refl 15650
law 15662
subst 15661 4392 4134 4613 15663
subst 15652 15653 15614 15659 15664
spec 5010 112 5011
subst 15649 15650 15614 15665 15666
refl 15646
law 15668
subst 15648 15640 15614 15667 15669
+ 1 15643
= 15644 15671
= 15642 1
+ 59 1122
+ 69 4942
= 15675 4943
refl 15674
law 15677
subst 15676 59 64 12332 15678
spec 10304 1 10305
spec 72 112 15680
subst 15673 15674 15613 15679 15681
refl 15641
law 15683
subst 15672 15639 15613 15682 15684
subst 15645 15646 15615 15670 15685
* 15610 1
+ 70 4609
= 15687 15688
* 135 1
+ 238 59
= 15690 15691
all 15692
spec 80 5 1504
spec 15693 364 15694
spec 15689 8087 15695
subst 15612 15641 15615 15686 15696
subst 15612 15615 15603 15638 15697
* 15608 113
* 15610 7894
= 15700 15687
refl 15699
law 15702
subst 15701 113 8087 15177 15703
* 1 7894
= 15605 15705
spec 4779 5 4780
refl 15604
law 15708
subst 15706 475 15608 15707 15709
subst 15607 15699 15609 15704 15710
subst 15607 15609 15603 15698 15711
subst 15606 15604 15603 15712 15709
+ 4134 1122
+ 64 15714
+ 930 15715
+ 738 4942
+ 10921 15717
+ 5165 15718
= 15719 1
+ 930 15714
+ 64 15721
+ 5165 15717
+ 10921 15723
= 15724 10939
= 15723 1
+ 930 1122
+ 4134 15727
+ 5165 4942
+ 738 15729
= 15730 4564
+ 5165 1
+ 1 5165
= 15732 15733
spec 15 930 1504
spec 15734 1122 15735
refl 15728
law 15737
subst 15731 15727 15601 15736 15738
+ 5165 4564
+ 738 15732
= 15740 15741
+ 6343 8
+ 6343 1
+ 5 15744
= 15743 15745
all 15746
spec 34 930 1504
spec 15747 4134 15748
spec 15742 1122 15749
subst 15726 15728 15602 15739 15750
refl 15722
law 15752
subst 15725 15721 15602 15751 15753
+ 5165 10939
+ 10921 15732
= 15755 15756
spec 15747 64 15748
spec 15757 15714 15758
subst 15720 15722 15603 15754 15759
* 475 1
+ 1122 15761
+ 930 15762
+ 5165 15591
= 15764 15732
= 15591 1
+ 64 4134
+ 1122 15767
+ 10921 738
+ 4942 15769
= 15770 1
+ 1122 4134
+ 64 15772
+ 4942 738
+ 10921 15774
= 15775 10939
spec 13100 4134 13101
refl 15773
law 15778
subst 15776 15772 15714 15777 15779
+ 4942 10939
= 15781 15634
spec 13278 64 13279
spec 15782 4134 15783
subst 15771 15773 15715 15780 15784
= 15591 5016
= 15590 1
* 15608 1
* 15610 5
= 15789 1
+ 59 4392
+ 69 3516
= 15792 1
+ 64 4392
+ 10921 3516
= 15795 10939
refl 15794
law 15797
subst 15796 4392 4134 4613 15798
= 15792 4793
refl 15791
law 15801
subst 15800 59 64 12332 15802
subst 15793 15794 15767 15799 15803
spec 15689 1 15695
subst 15790 15791 15767 15804 15805
= 15590 64
refl 15761
law 15808
subst 15807 475 15608 15707 15809
subst 15787 15788 15767 15806 15810
refl 15762
law 15812
subst 15786 15761 15767 15811 15813
subst 15766 15768 15715 15785 15814
refl 15763
law 15816
subst 15765 15762 15715 15815 15817
+ 1 15591
= 15592 15819
+ 3011 15762
refl 15821
law 15822
subst 15820 3011 930 15656 15823
subst 15600 15763 15716 15818 15824
subst 15600 15716 15603 15760 15825
subst 15600 15603 15604 15713 15826
subst 15594 113 17 15599 15827
subst 15584 475 127 15589 15828
mp 15580 15581 15829
intro 15830
mp 15577 1504 15831
intro 15832
gen 15833
mp 116 1504 15834
intro 15835
dne 15836
mp 15572 1504 15837
intro 15838
gen 15839
mp 131 1504 15840
intro 15841
dne 15842
intro 15843
intro 15844
gen 15845
gen 15846
gen 15847
gen 15848
mp 158 15568 15849
intro 15850
+ 364 112
+ 15852 1
= 15853 133
imp 15854 89
all 15855
imp 15856 89
+ 512 127
+ 15858 1
= 15859 15852
imp 15860 89
all 15861
imp 15862 89
+ 15852 8
= 15864 133
spec 15861 8 1504
+ 15858 18
= 15867 8087
+ 10091 1
= 15867 15869
= 15867 1
+ 112 364
+ 5 15872
+ 1 15873
+ 475 113
+ 10091 7894
= 1 15876
= 15876 1
+ 15608 8087
+ 15610 15533
= 15880 1
+ 1 15872
+ 5 15882
spec 32 15872 10554
+ 364 8087
+ 5 15885
+ 512 15533
+ 17 15887
= 15888 25
= 15887 1
+ 1 15852
+ 5 15858
= 15892 8
spec 4779 112 4780
refl 15891
law 15895
subst 15893 15852 15872 15894 15896
+ 512 8
+ 5 3192
= 15898 15899
+ 519 8
+ 5 3207
= 15901 15902
all 15903
spec 34 364 1504
spec 15904 1 15905
spec 15900 112 15906
subst 15890 15891 15882 15897 15907
refl 15886
law 15909
subst 15889 15885 15882 15908 15910
+ 15610 1
+ 17 3192
= 15912 15913
spec 10200 364 10201
spec 15914 8087 15915
subst 15881 15886 15883 15911 15916
subst 15881 15883 15874 15884 15917
+ 15608 113
+ 15610 7894
= 15920 15912
refl 15919
law 15922
subst 15921 113 8087 15177 15923
+ 1 7894
= 15876 15925
refl 15875
law 15927
subst 15926 475 15608 15707 15928
subst 15878 15919 15879 15924 15929
subst 15878 15879 15874 15918 15930
subst 15877 15875 15874 15931 15928
+ 15872 13
+ 127 512
+ 15934 10245
= 15935 1
+ 1 15608
+ 112 15937
+ 5 15610
+ 127 15939
= 15940 1
+ 112 15608
+ 1 15942
+ 127 15610
+ 5 15944
= 15945 8
+ 127 25
= 15947 15519
spec 10696 5 10697
spec 15948 364 15949
refl 15943
law 15951
subst 15946 15942 15873 15950 15952
spec 10706 15608 10707
subst 15941 15943 15874 15953 15954
+ 364 13
+ 112 15956
+ 512 10245
+ 127 15958
= 15959 128
= 15958 1
+ 1 475
+ 5 10091
= 15963 8
refl 15962
law 15965
subst 15964 475 15608 15707 15966
spec 15900 5 15906
subst 15961 15962 15937 15967 15968
refl 15957
law 15970
subst 15960 15956 15937 15969 15971
+ 15934 1
+ 127 3192
= 15973 15974
+ 475 1
= 15976 10693
all 15977
spec 23 112 1504
spec 15978 364 15979
spec 15975 13 15980
subst 15936 15957 15938 15972 15981
subst 15936 15938 15874 15955 15982
+ 15872 8
+ 15934 18
= 15985 15973
refl 15984
law 15987
subst 15986 8 13 10497 15988
+ 1 18
= 15867 15990
refl 15864
law 15992
subst 15991 15852 15872 15894 15993
subst 15871 15984 15933 15989 15994
subst 15871 15933 15874 15983 15995
subst 15871 15874 15875 15932 15996
subst 15870 113 17 15599 15997
subst 15868 475 127 15589 15998
mp 15865 15866 15999
intro 16000
mp 15863 1504 16001
intro 16002
gen 16003
mp 116 1504 16004
intro 16005
dne 16006
mp 15857 1504 16007
intro 16008
gen 16009
mp 131 1504 16010
intro 16011
dne 16012
intro 16013
intro 16014
gen 16015
gen 16016
gen 16017
gen 16018
mp 145 15851 16019
intro 16020
= 10704 17
spec 3936 8 1504
+ 364 18
= 16024 1
= 16024 13
= 1 7777
subst 16027 7894 112 1504 7900
subst 1683 112 7894 16028 2836
+ 1 15533
+ 7777 5
= 1 16031
= 16031 1
+ 8084 5
= 16034 1
+ 5 4058
spec 32 127 10554
+ 17 475
= 16038 25
spec 10462 1 10463
refl 10705
law 16041
subst 16039 128 4058 16040 16042
+ 8084 1
+ 17 3179
= 16044 16045
spec 10200 127 10201
spec 16046 1 16047
subst 16035 10705 16036 16043 16048
subst 16035 16036 16030 16037 16049
= 16031 13
spec 10462 5 10463
refl 10988
law 16053
subst 16051 7894 15533 16052 16054
subst 16033 15542 16030 16050 16055
subst 16032 10988 16030 16056 16054
+ 127 13
+ 364 10245
= 16059 1
+ 5 7777
= 16061 8
refl 15925
law 16063
subst 16062 7894 15533 16052 16064
all 15900
spec 34 127 1504
spec 16066 1 16067
spec 10695 5 16068
subst 16060 15925 16030 16065 16069
= 16024 3179
refl 10704
law 16072
subst 16071 8 13 10497 16073
subst 16025 16058 16030 16070 16074
subst 16025 16030 10988 16057 16075
subst 16026 7894 112 16029 16076
subst 16025 113 17 15599 16077
mp 16022 16023 16078
intro 16079
mp 3938 1504 16080
intro 16081
gen 16082
mp 116 1504 16083
intro 16084
dne 16085
mp 9783 1504 16086
intro 16087
gen 16088
mp 116 1504 16089
intro 16090
dne 16091
intro 16092
intro 16093
gen 16094
gen 16095
gen 16096
mp 126 16021 16097
intro 16098
= 4587 1
spec 106 0 1504
= 4589 1
subst 16102 5 1 1504 4593
mp 16100 16101 16103
intro 16104
intro 16105
gen 16106
gen 16107
mp 111 16099 16108
intro 16109
= 4815 193
spec 100 51 1504
= 1 6
subst 16113 193 216 4833 15330
subst 4819 216 193 16114 4817
mp 16111 16112 16115
intro 16116
gen 16117
mp 103 16110 16118
intro 16119
spec 95 1 1504
spec 3 1 1504
mp 3 16121 16122
intro 16123
gen 16124
mp 98 16120 16125
intro 16126
= 2338 1
spec 90 0 1504
mp 16128 16129 4823
intro 16130
gen 16131
mp 93 16127 16132
intro 16133
* 69 193
* 5 193
* 17 16136
= 16135 16137
imp 84 16138
all 16139
* 59 0
* 1 0
* 5 16142
= 16141 16143
ind 84
* 69 0
= 16146 1
* 5 0
* 17 0
= 16149 70
= 1 16148
mul0 1
law 16152
refl 16142
law 16154
subst 16151 16142 0 16153 16155
refl 16148
law 16157
subst 16150 0 16142 16156 16158
= 1 16149
mul0 5
law 16161
subst 16160 16148 0 16162 16158
subst 3441 16148 16143 16159 16163
mul0 59
law 16165
subst 16147 0 16143 16164 16166
mp 16144 16145 16167
* 348 6
= 16169 1
+ 82 69
* 348 5
+ 16172 348
= 16173 1
+ 83 69
+ 13527 348
= 16176 1
+ 59 5
* 17 16178
+ 69 17
* 112 16180
= 16181 238
* 17 6
= 1 16183
mulS 5 1
law 16185
refl 16136
law 16187
subst 16184 16136 16178 16186 16188
refl 16179
law 16190
subst 16182 16178 16136 16189 16191
= 1 16181
* 112 789
+ 13527 238
= 16194 16195
spec 11120 59 11121
spec 16196 5 16197
subst 16193 16179 16175 16198 16191
subst 16177 16179 16137 16192 16199
= 16173 12635
refl 16171
law 16202
subst 16201 82 83 1504 16203
subst 16174 16175 16137 16200 16204
mulS 69 1
law 16206
subst 16170 16171 16137 16205 16207
intro 16208
gen 16209
mp 16140 16168 16210
gen 16211
gen 16212
mp 87 16134 16213
intro 16214
+ 112 17
* 16216 5
= 16217 1
* 1 18
* 5 16216
= 16220 1
+ 6256 64
+ 1122 10921
= 16223 1
+ 70 64
+ 148 10921
= 16226 1148
spec 66 1 1504
spec 65 5 16228
refl 16225
law 16230
subst 16227 64 59 16229 16231
+ 1 10921
= 16223 16233
spec 65 17 16228
refl 16222
law 16236
subst 16234 6256 70 16235 16237
subst 16224 16225 77 16232 16238
* 5 113
+ 1122 59
= 16240 16241
spec 73 17 10341
spec 16242 5 16243
subst 16221 16222 77 16239 16244
* 16216 1
* 1 16216
= 16246 16247
spec 66 18 1504
spec 16248 1 16249
subst 16218 16219 77 16245 16250
gen 16251
gen 16252
gen 16253
mp 81 16215 16254
intro 16255
* 17 15354
* 17 193
+ 69 16258
= 16257 16259
imp 72 16260
all 16261
* 5 2338
+ 59 16148
= 16263 16264
ind 72
* 17 4587
= 16267 1
= 69 1
+ 59 0
+ 69 0
= 16271 789
refl 16270
law 16273
subst 16272 0 16148 16163 16274
= 1 16271
add0 59
law 16277
subst 16276 16270 59 16278 16274
subst 16269 16270 16264 16275 16279
= 16267 70
refl 16263
law 16282
subst 16281 2338 1 4823 16283
subst 16268 59 16264 16280 16284
mp 16265 16266 16285
* 112 15367
= 16287 1
* 17 9
s 18
* 112 16290
= 16291 1
+ 68 17
* 112 18
+ 16294 112
= 16295 1
+ 71 17
+ 348 148
+ 16298 112
= 16299 1
+ 70 17
+ 69 16301
+ 148 112
+ 348 16303
= 16304 801
* 112 6
= 1 16306
mulS 17 1
law 16308
refl 16258
law 16310
subst 16307 16258 16301 16309 16311
refl 16302
law 16313
subst 16305 16301 16258 16312 16314
+ 16298 1
+ 348 1148
= 16316 16317
+ 3478 1
+ 1162 8
= 16319 16320
all 16321
spec 23 69 1504
spec 16322 70 16323
spec 16318 17 16324
subst 16300 16302 16259 16315 16325
= 16295 8087
refl 16293
law 16328
subst 16327 68 71 1504 16329
subst 16296 16297 16259 16326 16330
mulS 17 8
law 16332
subst 16292 16293 16259 16331 16333
= 16287 238
addS 5 1
law 16336
refl 16257
law 16338
subst 16335 15354 9 16337 16339
subst 16288 16289 16259 16334 16340
intro 16341
gen 16342
mp 16262 16286 16343
gen 16344
gen 16345
mp 75 16256 16346
intro 16347
= 16136 14388
imp 65 16349
all 16350
= 16142 48
ind 65
= 16148 1
* 0 5
= 1 16355
spec 49 1 1504
refl 48
law 16358
subst 16356 48 0 16357 16359
subst 16354 0 48 16360 16153
mp 16352 16353 16361
= 16183 1
= 16180 1
+ 64 5
* 6 17
= 1 16366
spec 62 1 1504
spec 61 5 16368
refl 14388
law 16370
subst 16367 14388 16365 16369 16371
= 16180 42
refl 16178
law 16374
subst 16373 59 64 1504 16375
subst 16364 16365 14388 16372 16376
subst 16363 16178 14388 16377 16186
intro 16378
gen 16379
mp 16351 16362 16380
gen 16381
mp 67 16348 16382
intro 16383
* 6 193
+ 16136 193
= 16385 16386
imp 61 16387
all 16388
+ 16142 0
= 14511 16390
ind 61
= 14515 1
+ 16148 0
= 1 16394
add0 16142
law 16396
refl 16390
law 16398
subst 16395 16390 16142 16397 16399
subst 3441 16142 16390 16400 16156
subst 16393 0 16390 16401 14519
mp 16391 16392 16402
* 168 6
= 16404 1
+ 3963 168
= 16406 1
+ 60 6
+ 69 5
+ 16409 168
= 16410 1
+ 60 5
s 16412
+ 16409 17
s 16414
= 16415 1
+ 16178 1
s 16417
+ 16180 5
s 16419
= 16420 1
+ 16178 193
+ 16180 6
= 16423 15356
refl 16422
law 16425
subst 16424 16178 16136 16189 16426
= 1 16423
addS 16178 1
law 16429
subst 16428 16422 16418 16430 16426
subst 16421 16422 16386 16427 16431
= 16415 193
+ 16409 1
+ 789 5
= 16434 16435
+ 445 1
+ 801 5
= 16437 16438
all 16439
spec 29 59 1504
spec 16440 1 16441
spec 16436 5 16442
refl 16413
law 16444
subst 16433 16412 16417 16443 16445
subst 16416 16418 16386 16432 16446
addS 60 5
law 16448
subst 16411 16413 16386 16447 16449
= 16406 4607
subst 16451 58 60 1504 14639
subst 16407 16408 16386 16450 16452
mulS 6 1
law 16454
subst 16405 14637 16386 16453 16455
intro 16456
gen 16457
mp 16389 16403 16458
gen 16459
mp 63 16384 16460
intro 16461
* 51 193
= 16463 193
imp 56 16464
all 16465
* 51 0
= 16467 0
ind 56
mul0 51
law 16470
mp 16468 16469 16471
* 51 6
= 16473 1
+ 55 51
+ 719 51
= 16476 1
+ 55 0
s 16478
+ 719 0
s 16480
= 16481 1
s 55
= 720 193
refl 16483
law 16485
subst 16484 55 1 1504 16486
= 16481 193
add0 55
law 16489
refl 16479
law 16491
subst 16488 16478 55 16490 16492
subst 16482 16483 193 16487 16493
addS 55 0
law 16495
subst 16477 16479 193 16494 16496
mulS 51 1
law 16498
subst 16474 16475 193 16497 16499
intro 16500
gen 16501
mp 16466 16472 16502
mp 57 16462 16503
intro 16504
= 10287 1
+ 16142 1
+ 16148 5
= 16508 1
= 16508 13
refl 16507
law 16511
subst 16510 16142 0 16153 16512
subst 16509 2 1 16122 16513
mulS 1 0
law 16515
subst 16506 16507 1 16514 16516
gen 16517
mp 54 16505 16518
intro 16519
* 0 193
= 16521 0
imp 49 16522
all 16523
* 0 0
= 16525 0
ind 49
mul0 0
law 16528
mp 16526 16527 16529
* 0 6
= 16531 1
+ 48 0
+ 16355 0
= 16534 1
add0 48
law 16536
subst 16535 48 0 1504 16537
mulS 0 1
law 16539
subst 16532 16533 0 16538 16540
intro 16541
gen 16542
mp 16524 16530 16543
mp 50 16520 16544
intro 16545
= 113 25
imp 16547 3476
= 128 8
imp 16549 3753
all 16550
spec 40 17 1504
spec 16551 5 16552
spec 16548 1 16553
= 135 1
= 15415 1
spec 14 5 4816
subst 16556 13 8 16557 1504
subst 16555 42 8 16558 15451
mp 36 16554 16559
intro 16560
gen 16561
gen 16562
gen 16563
mp 47 16546 16564
intro 16565
+ 17 193
= 16567 15354
imp 16568 37
imp 38 16569
all 16570
= 4587 2338
imp 16572 104
ind 38
subst 16102 2338 1 4823 1504
subst 1215 4587 1 16575 15372
intro 16576
mp 16573 16574 16577
= 15410 9
inj 25 8
law 16580
+ 112 6
= 16582 1
subst 16583 15354 9 16337 1504
= 1 16582
addS 17 1
law 16586
refl 16567
law 16588
subst 16585 16567 15410 16587 16589
subst 15413 16567 9 16584 16590
mp 16579 16581 16591
mp 36 1504 16592
intro 16593
intro 16594
gen 16595
mp 16571 16578 16596
gen 16597
gen 16598
mp 41 16566 16599
intro 16600
+ 112 18
= 16602 1
+ 16216 5
= 16604 1
+ 10245 1
+ 17 112
+ 16607 1
= 16608 10966
spec 10200 17 10201
spec 16609 1 16610
= 16604 13
spec 8088 5 8089
refl 19
law 16614
subst 16612 18 10245 16613 16615
subst 16605 16606 31 16611 16616
= 1 16604
+ 16216 1
= 16619 10965
spec 10990 5 10991
spec 16620 1 16621
subst 16618 19 20 16622 16615
subst 16603 19 31 16617 16623
gen 16624
gen 16625
gen 16626
mp 35 16601 16627
intro 16628
+ 17 13
+ 135 17
= 1 16631
spec 10990 1 10991
spec 10199 5 16633
refl 26
law 16635
subst 16632 26 16630 16634 16636
= 16602 113
refl 20
law 16639
subst 16638 8 13 10497 16640
subst 16603 16630 26 16637 16641
subst 16605 20 26 16642 16622
gen 16643
gen 16644
gen 16645
mp 30 16629 16646
intro 16647
+ 18 193
+ 17 15354
= 16649 16650
imp 21 16651
all 16652
+ 8 0
+ 5 2338
= 16654 16655
ind 21
+ 18 0
= 16658 1
= 18 25
= 1 4587
refl 2338
law 16662
subst 16661 2338 1 4823 16663
refl 8
law 16665
subst 16660 1 2338 16664 16666
add0 8
law 16668
subst 16659 8 16655 16667 16669
mp 16656 16657 16670
+ 16216 6
= 16672 1
s 19
s 16604
= 16675 1
s 20
s 16602
= 16678 1
+ 17 9
+ 112 16290
= 16681 113
= 1 15367
subst 16683 15354 9 16337 15383
refl 16680
law 16685
subst 16682 9 15354 16684 16686
= 1 16681
addS 17 8
law 16689
subst 16688 16680 16677 16690 16686
subst 16679 16680 16650 16687 16691
= 16675 193
refl 16674
law 16694
subst 16693 19 20 1504 16695
subst 16676 16677 16650 16692 16696
addS 18 1
law 16698
subst 16673 16674 16650 16697 16699
intro 16700
gen 16701
mp 16653 16671 16702
gen 16703
gen 16704
mp 24 16648 16705
intro 16706
= 15354 12825
imp 14 16708
all 16709
= 2338 2
ind 14
+ 0 5
= 1 16713
refl 2
law 16715
subst 16714 2 1 16122 16716
subst 16100 1 2 16717 4823
mp 16711 16712 16718
= 16290 1
s 13
= 1 12828
spec 11 1 1504
spec 10 5 16723
subst 16722 12825 16721 16724 12859
= 16290 193
refl 9
law 16727
subst 16726 8 13 1504 16728
subst 16720 16721 12825 16725 16729
subst 15368 9 12825 16730 16337
intro 16731
gen 16732
mp 16710 16719 16733
gen 16734
mp 16 16707 16735
intro 16736
+ 6 193
s 15354
= 16738 16739
imp 10 16740
all 16741
+ 193 0
= 16743 4820
ind 10
+ 6 0
= 16746 1
subst 15307 1 2338 16664 15330
add0 193
law 16749
subst 16747 193 4820 16748 16750
mp 16744 16745 16751
+ 168 6
= 16753 1
s 7
s 12831
= 16756 1
s 9
s 16290
= 16759 193
refl 16758
law 16761
subst 16760 9 15354 16684 16762
= 16756 193
refl 16755
law 16765
subst 16764 7 9 1504 16766
subst 16757 16758 16739 16763 16767
addS 6 1
law 16769
subst 16754 16755 16739 16768 16770
intro 16771
gen 16772
mp 16742 16752 16773
gen 16774
mp 12 16737 16775
intro 16776
+ 0 193
= 16778 193
imp 3 16779
all 16780
+ 0 0
= 16782 0
ind 3
add0 0
law 16785
mp 16783 16784 16786
+ 0 6
= 16788 1
s 2
s 16713
= 16791 193
refl 16790
law 16793
subst 16792 2 1 1504 16794
addS 0 1
law 16796
subst 16789 16790 193 16795 16797
intro 16798
gen 16799
mp 16781 16787 16800
mp 4 16777 16801"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n1)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)) → False)) → False) → False)) → False) → ((((n0 = 0) → (n12 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → ((((n0 * n12) + n13) = n11) → False)) → False) → False)) → False)) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n5)) → False)) → False) → False)) → False) → (((((n0 = 0) → (n6 = n5)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n6) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 = 0) → (n8 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n7) → False)) → False) → ((((n7 * n8) + n10) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n9 = n8)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n9) = n8) → False)) → False) → False)) → False)) → False)) → False) → (n6 = n9))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n1) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n1)))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)))) → (((n0 = 0) → (n12 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n0)) ∧ (((n0 * n12) + n13) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n5)))) → ((((n0 = 0) → (n6 = n5)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n6) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n6) = n5))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n7)))))))) → ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n7)) ∧ (((n7 * n8) + n10) = n1))))) → ((((n0 = 0) → (n9 = n8)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n9) = n8))))) → (n6 = n9)))))))))))))))))))) :=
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
